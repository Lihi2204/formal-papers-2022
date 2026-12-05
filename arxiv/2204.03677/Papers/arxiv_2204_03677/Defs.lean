module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Martin Vrabec, "Bispectrality
   of $AG_2$ Calogero-Moser-Sutherland system", arXiv:2204.03677 (v1),
   https://arxiv.org/abs/2204.03677, DOI: https://doi.org/10.1007/s11040-022-09440-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.FischerInner.Discriminant
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.Complex.PartialDeriv
public import TauCeti.RingTheory.MvPolynomial.Harmonic
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Complex-Bilinear Geometry, Multiplicity Configurations, and Baker–Akhiezer Functions

This module establishes, under standard Lean axioms, the foundational complex-bilinear geometry on
`Fin n → ℂ`, affine hyperplane divisibility in `MvPolynomial (Fin n) ℂ`, analytic hyperplane
division of entire functions on `ℂⁿ`, non-isotropic root/vector multiplicity configurations
`RootConfig`, quasi-invariant polynomial and entire-analytic subrings, and the modified
multi-dimensional Baker–Akhiezer function predicate.

## Main declarations

* `bilinPair`, `coroot`, `orthoReflect`, `orthoReflectEquiv`, `symmDiffVec`, `shiftOp`:
  complex-bilinear inner product $\langle z, x \rangle = \sum_i z_i x_i$, coroots, complex
  orthogonal reflections, symmetric difference operators $\delta_\gamma$, and shift operators
  $T_\tau$.
* `affineLinearForm`, `affineLinearForm_dvd_iff_forall_eval_eq_zero`, `prime_affineLinearForm`,
  `finset_prod_pow_dvd_of_pairwise`: irreducibility and Nullstellensatz divisibility for affine
  hyperplane forms $\langle \alpha, z \rangle - a$ in `MvPolynomial (Fin n) ℂ`.
* `hypDiv`, `analyticOnNhd_hypDiv`, `mul_hypDiv_eq_of_vanish`, `hypDiv_eq_of_mul_eq`,
  `existsUnique_analyticOnNhd_mul_hyperplane`, `dense_compl_finset_hyperplanes`: canonical
  junk-free analytic division of an entire function on `ℂⁿ` vanishing along a hyperplane
  $\langle \alpha, z \rangle = a$ and density of hyperplane-arrangement complements.
* `RootConfig`, `quasiInvariantPolySubring`, `normSq_mem_quasiInvariantPolySubring`,
  `quasiInvariantAnalyticSubring`, `IsBakerAkhiezerAt`, `IsBakerAkhiezer`: non-isotropic
  multiplicity configurations $(R, R_+, m)$, quasi-invariant rings $\mathcal{R}$ and
  $\mathcal{R}^a$, regular CMS locus, and modified Baker–Akhiezer functions.

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`):

*  (lines 102–116): `bilinPair`, `RootConfig.couplingConst`.
*  (lines 184–200): `RootConfig`, `IsBakerAkhiezerAt`,
  `IsBakerAkhiezer`.
* Section 2 & Section 3 quasi-invariant rings (lines 362–368, 540–552): `coroot`, `orthoReflect`,
  `quasiInvariantPolySubring`, `normSq_mem_quasiInvariantPolySubring`,
  `quasiInvariantAnalyticSubring`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology

namespace Papers.arxiv_2204_03677

/-! ### 1. Complex-Bilinear Pairing, Coroots, Reflections, and Shifts -/

section BilinearGeometry

/-- The symmetric complex-bilinear pairing $\langle z, x \rangle = \sum_{i=1}^n z_i x_i$ on
`Fin n → ℂ` extending the standard Euclidean dot product on `ℝⁿ`. -/
def bilinPair {n : ℕ} (z x : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, z i * x i

/-- Definitional expansion of `bilinPair`. -/
theorem bilinPair_def {n : ℕ} (z x : Fin n → ℂ) :
    bilinPair z x = ∑ i : Fin n, z i * x i := rfl

/-- Symmetry of `bilinPair`. -/
theorem bilinPair_comm {n : ℕ} (z x : Fin n → ℂ) :
    bilinPair z x = bilinPair x z := by
  simp only [bilinPair_def, mul_comm]

@[simp, grind =]
theorem bilinPair_zero_left {n : ℕ} (x : Fin n → ℂ) : bilinPair 0 x = 0 := by
  simp [bilinPair_def]

@[simp, grind =]
theorem bilinPair_zero_right {n : ℕ} (z : Fin n → ℂ) : bilinPair z 0 = 0 := by
  simp [bilinPair_def]

@[simp, grind =]
theorem bilinPair_add_left {n : ℕ} (u v x : Fin n → ℂ) :
    bilinPair (u + v) x = bilinPair u x + bilinPair v x := by
  simp [bilinPair_def, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem bilinPair_add_right {n : ℕ} (z u v : Fin n → ℂ) :
    bilinPair z (u + v) = bilinPair z u + bilinPair z v := by
  simp [bilinPair_def, mul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem bilinPair_neg_left {n : ℕ} (z x : Fin n → ℂ) :
    bilinPair (-z) x = -bilinPair z x := by
  simp [bilinPair_def]

@[simp, grind =]
theorem bilinPair_neg_right {n : ℕ} (z x : Fin n → ℂ) :
    bilinPair z (-x) = -bilinPair z x := by
  simp [bilinPair_def]

@[simp, grind =]
theorem bilinPair_sub_left {n : ℕ} (u v x : Fin n → ℂ) :
    bilinPair (u - v) x = bilinPair u x - bilinPair v x := by
  simp [sub_eq_add_neg]

@[simp, grind =]
theorem bilinPair_sub_right {n : ℕ} (z u v : Fin n → ℂ) :
    bilinPair z (u - v) = bilinPair z u - bilinPair z v := by
  simp [sub_eq_add_neg]

@[simp, grind =]
theorem bilinPair_smul_left {n : ℕ} (c : ℂ) (z x : Fin n → ℂ) :
    bilinPair (c • z) x = c * bilinPair z x := by
  simp [bilinPair_def, mul_assoc, Finset.mul_sum]

@[simp, grind =]
theorem bilinPair_smul_right {n : ℕ} (c : ℂ) (z x : Fin n → ℂ) :
    bilinPair z (c • x) = c * bilinPair z x := by
  simp only [bilinPair_def, Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]

@[simp, grind =]
theorem bilinPair_single_left {n : ℕ} (i : Fin n) (c : ℂ) (x : Fin n → ℂ) :
    bilinPair (Pi.single i c) x = c * x i := by
  rw [bilinPair_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

@[simp, grind =]
theorem bilinPair_single_right {n : ℕ} (z : Fin n → ℂ) (i : Fin n) (c : ℂ) :
    bilinPair z (Pi.single i c) = z i * c := by
  rw [bilinPair_comm, bilinPair_single_left, mul_comm]

/-- Evaluating `MvPolynomial.dotLinearForm α` at `z` yields `bilinPair α z`. -/
@[grind =]
theorem eval_dotLinearForm_eq_bilinPair {n : ℕ} (α z : Fin n → ℂ) :
    MvPolynomial.eval z (MvPolynomial.dotLinearForm α) = bilinPair α z := by
  rw [MvPolynomial.eval_dotLinearForm, bilinPair_def]

/-- Evaluating `MvPolynomial.normSq (Fin n) ℂ` at `z` yields `bilinPair z z`. -/
@[grind =]
theorem eval_normSq_eq_bilinPair {n : ℕ} (z : Fin n → ℂ) :
    MvPolynomial.eval z (MvPolynomial.normSq (Fin n) ℂ) = bilinPair z z := by
  rw [MvPolynomial.eval_normSq, bilinPair_def]
  exact Finset.sum_congr rfl fun i _ ↦ sq (z i)

/-- A vector `α` is non-zero whenever `bilinPair α α ≠ 0`. -/
theorem ne_zero_of_bilinPair_self_ne_zero {n : ℕ} {α : Fin n → ℂ} (hα : bilinPair α α ≠ 0) :
    α ≠ 0 := by
  rintro rfl
  exact hα (bilinPair_zero_left 0)

/-- Non-degeneracy of `bilinPair`: if `bilinPair α z = 0` for all `z`, then `α = 0`. -/
theorem eq_zero_of_forall_bilinPair_eq_zero {n : ℕ} {α : Fin n → ℂ}
    (h : ∀ z : Fin n → ℂ, bilinPair α z = 0) : α = 0 := by
  ext i
  simpa using h (Pi.single i 1)

/-- `z ↦ bilinPair z x` as a continuous `ℂ`-linear functional on `Fin n → ℂ`. -/
noncomputable def bilinPairLeftCLM {n : ℕ} (x : Fin n → ℂ) : (Fin n → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ bilinPair z x
      map_add' := fun u v ↦ bilinPair_add_left u v x
      map_smul' := fun c u ↦ by simp }

@[simp, grind =]
theorem bilinPairLeftCLM_apply {n : ℕ} (x z : Fin n → ℂ) :
    bilinPairLeftCLM x z = bilinPair z x := rfl

/-- `z ↦ bilinPair α z` is entire on `Fin n → ℂ`. -/
theorem analyticOnNhd_bilinPair_right {n : ℕ} (α : Fin n → ℂ) :
    AnalyticOnNhd ℂ (fun z ↦ bilinPair α z) univ := by
  have h : (fun z ↦ bilinPair α z) = ⇑(bilinPairLeftCLM α) := by
    ext z; simp [bilinPair_comm]
  rw [h]
  exact fun z _ ↦ (bilinPairLeftCLM α).analyticAt z

/-- `x ↦ bilinPair z x` is complex-differentiable everywhere. -/
theorem differentiable_bilinPair_right {n : ℕ} (z : Fin n → ℂ) :
    Differentiable ℂ (fun x ↦ bilinPair z x) :=
  fun x ↦ (analyticOnNhd_bilinPair_right z x (mem_univ x)).differentiableAt

/-- Partial derivative in coordinate `j` of `x ↦ exp (bilinPair z x)`. -/
theorem partialDeriv_exp_bilinPair {n : ℕ} (z : Fin n → ℂ) (j : Fin n) :
    TauCeti.partialDeriv j (fun x ↦ Complex.exp (bilinPair z x)) =
      fun x ↦ z j * Complex.exp (bilinPair z x) := by
  ext x
  have hclm : HasFDerivAt (fun y : Fin n → ℂ ↦ bilinPair z y) (bilinPairLeftCLM z) x := by
    have heq : (fun y : Fin n → ℂ ↦ bilinPair z y) = ⇑(bilinPairLeftCLM z) := by
      ext y; simp [bilinPair_comm]
    rw [heq]
    exact (bilinPairLeftCLM z).hasFDerivAt
  have hexp : HasFDerivAt (fun y : Fin n → ℂ ↦ Complex.exp (bilinPair z y))
      (Complex.exp (bilinPair z x) • bilinPairLeftCLM z) x :=
    (Complex.hasDerivAt_exp (bilinPair z x)).comp_hasFDerivAt x hclm
  rw [TauCeti.partialDeriv_apply, hexp.fderiv]
  simp [bilinPair_comm, mul_comm]

/-- The coroot $u^\vee = \frac{2}{\langle u, u \rangle} u$ of a non-isotropic vector `u`. -/
noncomputable def coroot {n : ℕ} (u : Fin n → ℂ) : Fin n → ℂ :=
  (2 / bilinPair u u) • u

/-- Definitional expansion of `coroot`. -/
theorem coroot_def {n : ℕ} (u : Fin n → ℂ) :
    coroot u = (2 / bilinPair u u) • u := rfl

@[simp]
theorem bilinPair_self_coroot {n : ℕ} {u : Fin n → ℂ} (hu : bilinPair u u ≠ 0) :
    bilinPair u (coroot u) = 2 := by
  rw [coroot_def, bilinPair_smul_right, div_mul_cancel₀ _ hu]

/-- Pairing with `(2 • γ)^∨` equals `⟨τ, γ⟩ / ⟨γ, γ⟩`. -/
theorem bilinPair_coroot_two_smul {n : ℕ} (τ γ : Fin n → ℂ) :
    bilinPair τ (coroot ((2 : ℂ) • γ)) = bilinPair τ γ / bilinPair γ γ := by
  simp only [coroot_def, bilinPair_smul_left, bilinPair_smul_right]
  by_cases hγ : bilinPair γ γ = 0
  · simp [hγ]
  · field_simp [hγ]

/-- Complex orthogonal reflection $s_\alpha(z) = z - \langle z, \alpha^\vee \rangle \alpha$ across
the hyperplane $\langle \alpha, z \rangle = 0$. -/
noncomputable def orthoReflect {n : ℕ} (α z : Fin n → ℂ) : Fin n → ℂ :=
  z - bilinPair z (coroot α) • α

/-- Definitional expansion of `orthoReflect`. -/
theorem orthoReflect_def {n : ℕ} (α z : Fin n → ℂ) :
    orthoReflect α z = z - bilinPair z (coroot α) • α := rfl

theorem orthoReflect_apply_eq {n : ℕ} (α z : Fin n → ℂ) :
    orthoReflect α z = z - (2 * bilinPair α z / bilinPair α α) • α := by
  rw [orthoReflect_def, coroot_def, bilinPair_smul_right, bilinPair_comm z α]
  ring_nf

@[simp]
theorem orthoReflect_self {n : ℕ} {α : Fin n → ℂ} (hα : bilinPair α α ≠ 0) :
    orthoReflect α α = -α := by
  rw [orthoReflect_def, bilinPair_self_coroot hα, two_smul, sub_add_cancel_left]

@[simp]
theorem orthoReflect_neg_left {n : ℕ} (α z : Fin n → ℂ) :
    orthoReflect (-α) z = orthoReflect α z := by
  simp [orthoReflect_def, coroot_def]

theorem orthoReflect_of_bilinPair_eq_zero {n : ℕ} {α z : Fin n → ℂ} (hz : bilinPair α z = 0) :
    orthoReflect α z = z := by
  rw [orthoReflect_apply_eq, hz]; simp

@[simp]
theorem orthoReflect_add {n : ℕ} (α u v : Fin n → ℂ) :
    orthoReflect α (u + v) = orthoReflect α u + orthoReflect α v := by
  simp only [orthoReflect_def, bilinPair_add_left, add_smul]
  abel

@[simp]
theorem orthoReflect_smul {n : ℕ} (α : Fin n → ℂ) (c : ℂ) (z : Fin n → ℂ) :
    orthoReflect α (c • z) = c • orthoReflect α z := by
  simp only [orthoReflect_def, bilinPair_smul_left, smul_sub, mul_smul]

@[simp]
theorem orthoReflect_neg {n : ℕ} (α z : Fin n → ℂ) :
    orthoReflect α (-z) = -orthoReflect α z := by
  simpa using orthoReflect_smul α (-1) z

@[simp]
theorem orthoReflect_sub {n : ℕ} (α u v : Fin n → ℂ) :
    orthoReflect α (u - v) = orthoReflect α u - orthoReflect α v := by
  simp [sub_eq_add_neg]

@[simp]
theorem orthoReflect_orthoReflect {n : ℕ} {α : Fin n → ℂ} (hα : bilinPair α α ≠ 0)
    (z : Fin n → ℂ) : orthoReflect α (orthoReflect α z) = z := by
  conv_lhs => arg 2; rw [orthoReflect_def]
  rw [orthoReflect_sub, orthoReflect_smul, orthoReflect_self hα, smul_neg, sub_neg_eq_add,
    orthoReflect_def, sub_add_cancel]

/-- Complex orthogonal reflections preserve `bilinPair`. -/
@[simp]
theorem bilinPair_orthoReflect {n : ℕ} {α : Fin n → ℂ} (hα : bilinPair α α ≠ 0)
    (u v : Fin n → ℂ) : bilinPair (orthoReflect α u) (orthoReflect α v) = bilinPair u v := by
  simp only [orthoReflect_apply_eq, bilinPair_sub_left, bilinPair_sub_right,
    bilinPair_smul_left, bilinPair_smul_right]
  have hcomm1 : bilinPair u α = bilinPair α u := bilinPair_comm u α
  rw [hcomm1]
  field_simp [hα]
  ring

@[simp]
theorem bilinPair_orthoReflect_self_left {n : ℕ} {α : Fin n → ℂ} (hα : bilinPair α α ≠ 0)
    (z : Fin n → ℂ) : bilinPair α (orthoReflect α z) = -bilinPair α z := by
  have h := bilinPair_orthoReflect hα α z
  rwa [orthoReflect_self hα, bilinPair_neg_left, neg_eq_iff_eq_neg] at h

/-- Bundled `ℂ`-linear equivalence given by complex orthogonal reflection across `⟨α, z⟩ = 0`. -/
noncomputable def orthoReflectEquiv {n : ℕ} (α : Fin n → ℂ) (hα : bilinPair α α ≠ 0) :
    (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) where
  toFun := orthoReflect α
  map_add' := orthoReflect_add α
  map_smul' := orthoReflect_smul α
  invFun := orthoReflect α
  left_inv := orthoReflect_orthoReflect hα
  right_inv := orthoReflect_orthoReflect hα

@[simp]
theorem orthoReflectEquiv_apply {n : ℕ} (α : Fin n → ℂ) (hα : bilinPair α α ≠ 0)
    (z : Fin n → ℂ) : orthoReflectEquiv α hα z = orthoReflect α z := rfl

@[simp]
theorem orthoReflectEquiv_symm {n : ℕ} (α : Fin n → ℂ) (hα : bilinPair α α ≠ 0) :
    (orthoReflectEquiv α hα).symm = orthoReflectEquiv α hα := rfl

/-- The symmetric difference operator $\delta_\gamma f(z) = f(z + \gamma) - f(z - \gamma)$. -/
def symmDiffVec {n : ℕ} (γ : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ) : (Fin n → ℂ) → ℂ :=
  fun z ↦ f (z + γ) - f (z - γ)

/-- Definitional expansion of `symmDiffVec`. -/
theorem symmDiffVec_def {n : ℕ} (γ : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ) :
    symmDiffVec γ f = fun z ↦ f (z + γ) - f (z - γ) := rfl

@[simp, grind =]
theorem symmDiffVec_apply {n : ℕ} (γ : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    symmDiffVec γ f z = f (z + γ) - f (z - γ) := rfl

/-- The translation shift operator $T_\tau f(z) = f(z + \tau)$. -/
def shiftOp {n : ℕ} (τ : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ) : (Fin n → ℂ) → ℂ :=
  fun z ↦ f (z + τ)

/-- Definitional expansion of `shiftOp`. -/
theorem shiftOp_def {n : ℕ} (τ : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ) :
    shiftOp τ f = fun z ↦ f (z + τ) := rfl

@[simp, grind =]
theorem shiftOp_apply {n : ℕ} (τ : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    shiftOp τ f z = f (z + τ) := rfl

end BilinearGeometry

/-! ### 2. Affine Hyperplane Forms and Divisibility in `MvPolynomial (Fin n) ℂ` -/

section AffineHyperplanePoly

/-- The affine linear polynomial $\langle \alpha, z \rangle - a \in \mathbb{C}[z_1, \dots, z_n]$. -/
noncomputable def affineLinearForm {n : ℕ} (α : Fin n → ℂ) (a : ℂ) : MvPolynomial (Fin n) ℂ :=
  MvPolynomial.dotLinearForm α - MvPolynomial.C a

/-- Definitional expansion of `affineLinearForm`. -/
theorem affineLinearForm_def {n : ℕ} (α : Fin n → ℂ) (a : ℂ) :
    affineLinearForm α a = MvPolynomial.dotLinearForm α - MvPolynomial.C a := rfl

@[simp, grind =]
theorem affineLinearForm_zero_shift {n : ℕ} (α : Fin n → ℂ) :
    affineLinearForm α 0 = MvPolynomial.dotLinearForm α := by
  simp [affineLinearForm_def]

@[simp, grind =]
theorem eval_affineLinearForm {n : ℕ} (α : Fin n → ℂ) (a : ℂ) (z : Fin n → ℂ) :
    MvPolynomial.eval z (affineLinearForm α a) = bilinPair α z - a := by
  rw [affineLinearForm_def, map_sub, eval_dotLinearForm_eq_bilinPair, MvPolynomial.eval_C]

theorem affineLinearForm_ne_zero {n : ℕ} {α : Fin n → ℂ} (hα : α ≠ 0) (a : ℂ) :
    affineLinearForm α a ≠ 0 := by
  intro h
  obtain ⟨i, hi⟩ : ∃ i : Fin n, α i ≠ 0 := by
    by_contra hc; push Not at hc; exact hα (funext hc)
  have h1 := congrArg (MvPolynomial.eval (Pi.single i ((a + 1) / α i))) h
  simp only [eval_affineLinearForm, bilinPair_single_right, map_zero] at h1
  rw [mul_div_cancel₀ _ hi] at h1
  ring_nf at h1
  exact one_ne_zero h1

private lemma X_dvd_of_eval_zero_coord_complex {n : ℕ} (i₀ : Fin n) {f : MvPolynomial (Fin n) ℂ}
    (hf : ∀ y : Fin n → ℂ, y i₀ = 0 → MvPolynomial.eval y f = 0) : MvPolynomial.X i₀ ∣ f := by
  classical
  rw [MvPolynomial.X_dvd_iff_modMonomial_eq_zero]
  refine MvPolynomial.funext fun y ↦ ?_
  rw [map_zero]
  have hrem : MvPolynomial.eval y (f.modMonomial (Finsupp.single i₀ 1)) =
      MvPolynomial.eval (Function.update y i₀ 0) (f.modMonomial (Finsupp.single i₀ 1)) := by
    rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm0 : m i₀ = 0 := by
      have hnot : ¬ Finsupp.single i₀ 1 ≤ m := fun hle ↦
        (MvPolynomial.mem_support_iff.mp hm) (MvPolynomial.coeff_modMonomial_of_le f hle)
      rw [Finsupp.single_le_iff] at hnot
      omega
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i₀ := fun h ↦ Finsupp.mem_support_iff.mp hj (h ▸ hm0)
    rw [Function.update_of_ne hji]
  have hdiv := congrArg (MvPolynomial.eval (Function.update y i₀ 0))
    (MvPolynomial.divMonomial_add_modMonomial_single f i₀)
  simp only [map_add, map_mul, MvPolynomial.eval_X, Function.update_self, zero_mul,
    zero_add] at hdiv
  rw [hrem, hdiv, hf _ (Function.update_self i₀ 0 y)]

private noncomputable def affineLinearEquiv {n : ℕ} {α : Fin n → ℂ} {i₀ : Fin n}
    (hi₀ : α i₀ ≠ 0) (a : ℂ) : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  let φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
    MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℂ) i₀
      (affineLinearForm α a))
  let ψ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
    MvPolynomial.aeval (Function.update (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℂ) i₀
      (MvPolynomial.C (α i₀)⁻¹ *
        (MvPolynomial.X i₀ + MvPolynomial.C a -
          ∑ j ∈ Finset.univ.erase i₀, MvPolynomial.C (α j) * MvPolynomial.X j)))
  have hdot : MvPolynomial.dotLinearForm α =
      MvPolynomial.C (α i₀) * MvPolynomial.X i₀ +
        ∑ j ∈ Finset.univ.erase i₀, MvPolynomial.C (α j) * MvPolynomial.X j := by
    rw [MvPolynomial.dotLinearForm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hφψ : φ.comp ψ = AlgHom.id ℂ _ := MvPolynomial.algHom_ext fun i ↦ by
    by_cases hi : i = i₀
    · subst hi
      have hsum : ∑ j ∈ Finset.univ.erase i, MvPolynomial.C (α j) * φ (MvPolynomial.X j) =
          ∑ j ∈ Finset.univ.erase i, MvPolynomial.C (α j) * MvPolynomial.X j :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp [φ, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      simp only [AlgHom.comp_apply, AlgHom.id_apply, ψ, MvPolynomial.aeval_X, Function.update_self,
        map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, map_sub, map_add, map_sum, hsum]
      simp only [φ, MvPolynomial.aeval_X, Function.update_self, affineLinearForm_def, hdot]
      have hinv : MvPolynomial.C (α i)⁻¹ * MvPolynomial.C (α i) =
          (1 : MvPolynomial (Fin n) ℂ) := by
        rw [← map_mul, inv_mul_cancel₀ hi₀, map_one]
      calc MvPolynomial.C (α i)⁻¹ *
            ((MvPolynomial.C (α i) * MvPolynomial.X i +
              ∑ j ∈ Finset.univ.erase i, MvPolynomial.C (α j) * MvPolynomial.X j -
              MvPolynomial.C a) + MvPolynomial.C a -
              ∑ j ∈ Finset.univ.erase i, MvPolynomial.C (α j) * MvPolynomial.X j)
          = (MvPolynomial.C (α i)⁻¹ * MvPolynomial.C (α i)) * MvPolynomial.X i := by ring
        _ = MvPolynomial.X i := by rw [hinv, one_mul]
    · simp [ψ, φ, Function.update_of_ne hi]
  have hψφ : ψ.comp φ = AlgHom.id ℂ _ := MvPolynomial.algHom_ext fun i ↦ by
    by_cases hi : i = i₀
    · subst hi
      have hsum : ∑ j ∈ Finset.univ.erase i, MvPolynomial.C (α j) * ψ (MvPolynomial.X j) =
          ∑ j ∈ Finset.univ.erase i, MvPolynomial.C (α j) * MvPolynomial.X j :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp [ψ, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, MvPolynomial.aeval_X, Function.update_self,
        affineLinearForm_def, hdot, map_sub, map_add, map_mul, MvPolynomial.algHom_C,
        MvPolynomial.algebraMap_eq, map_sum, hsum]
      simp only [ψ, MvPolynomial.aeval_X, Function.update_self]
      have hmul : MvPolynomial.C (α i) * MvPolynomial.C (α i)⁻¹ =
          (1 : MvPolynomial (Fin n) ℂ) := by
        rw [← map_mul, mul_inv_cancel₀ hi₀, map_one]
      calc MvPolynomial.C (α i) *
            (MvPolynomial.C (α i)⁻¹ *
              (MvPolynomial.X i + MvPolynomial.C a -
                ∑ j ∈ Finset.univ.erase i, MvPolynomial.C (α j) * MvPolynomial.X j)) +
            ∑ j ∈ Finset.univ.erase i, MvPolynomial.C (α j) * MvPolynomial.X j -
            MvPolynomial.C a
          = (MvPolynomial.C (α i) * MvPolynomial.C (α i)⁻¹) *
              (MvPolynomial.X i + MvPolynomial.C a -
                ∑ j ∈ Finset.univ.erase i, MvPolynomial.C (α j) * MvPolynomial.X j) +
            ∑ j ∈ Finset.univ.erase i, MvPolynomial.C (α j) * MvPolynomial.X j -
            MvPolynomial.C a := by ring
        _ = MvPolynomial.X i := by rw [hmul, one_mul]; ring
    · simp [φ, ψ, Function.update_of_ne hi]
  AlgEquiv.ofAlgHom φ ψ hφψ hψφ

/-- Nullstellensatz for an affine hyperplane over `ℂ`: `affineLinearForm α a ∣ f` if and only if
`f` vanishes at every `z ∈ ℂⁿ` satisfying `bilinPair α z = a`. -/
theorem affineLinearForm_dvd_iff_forall_eval_eq_zero {n : ℕ} {α : Fin n → ℂ} (hα : α ≠ 0)
    (a : ℂ) {f : MvPolynomial (Fin n) ℂ} :
    affineLinearForm α a ∣ f ↔
      ∀ z : Fin n → ℂ, bilinPair α z = a → MvPolynomial.eval z f = 0 := by
  constructor
  · rintro ⟨q, rfl⟩ z hz
    simp [hz]
  · intro hf
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, α i ≠ 0 := by
      by_contra hc; push Not at hc; exact hα (funext hc)
    let e := affineLinearEquiv hi₀ a
    have heX : e (MvPolynomial.X i₀) = affineLinearForm α a := by
      change MvPolynomial.aeval _ (MvPolynomial.X i₀) = _
      rw [MvPolynomial.aeval_X, Function.update_self]
    rw [← heX, ← e.apply_symm_apply f]
    refine map_dvd e (X_dvd_of_eval_zero_coord_complex i₀ fun y hy ↦ ?_)
    let z : Fin n → ℂ :=
      Function.update y i₀ ((α i₀)⁻¹ * (a - ∑ j ∈ Finset.univ.erase i₀, α j * y j))
    have hz : bilinPair α z = a := by
      rw [bilinPair_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      simp only [z, Function.update_self]
      have hs : ∑ j ∈ Finset.univ.erase i₀,
          α j * Function.update y i₀
            ((α i₀)⁻¹ * (a - ∑ k ∈ Finset.univ.erase i₀, α k * y k)) j =
          ∑ j ∈ Finset.univ.erase i₀, α j * y j :=
        Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hs, ← mul_assoc, mul_inv_cancel₀ hi₀, one_mul]
      ring
    have haeval_eq : ∀ (w : Fin n → ℂ) (p : MvPolynomial (Fin n) ℂ),
        MvPolynomial.aeval w p = MvPolynomial.eval w p := fun _ _ ↦ by simp
    have heval : MvPolynomial.eval y (e.symm f) = MvPolynomial.eval z f := by
      conv_rhs => rw [← e.apply_symm_apply f]
      change MvPolynomial.eval y (e.symm f) =
        MvPolynomial.eval z (MvPolynomial.aeval
          (Function.update MvPolynomial.X i₀ (affineLinearForm α a)) (e.symm f))
      rw [← haeval_eq y, ← haeval_eq z, ← AlgHom.comp_apply]
      congr 1
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
      by_cases hj : j = i₀
      · subst hj
        rw [hy, Function.update_self, haeval_eq, eval_affineLinearForm, hz, sub_self]
      · rw [Function.update_of_ne hj, MvPolynomial.aeval_X]
        dsimp [z]
        rw [Function.update_of_ne hj]
    rw [heval, hf z hz]

/-- Homogeneous hyperplane divisibility: `dotLinearForm α ∣ f` (`α ≠ 0`) if and only if `f`
vanishes on `bilinPair α z = 0`. -/
theorem dotLinearForm_dvd_iff_forall_eval_eq_zero {n : ℕ} {α : Fin n → ℂ} (hα : α ≠ 0)
    {f : MvPolynomial (Fin n) ℂ} :
    MvPolynomial.dotLinearForm α ∣ f ↔
      ∀ z : Fin n → ℂ, bilinPair α z = 0 → MvPolynomial.eval z f = 0 := by
  simpa using affineLinearForm_dvd_iff_forall_eval_eq_zero hα 0 (f := f)

/-- Every non-constant affine linear form $\langle \alpha, z \rangle - a$ ($\alpha \neq 0$) is a
prime element in `MvPolynomial (Fin n) ℂ`. -/
theorem prime_affineLinearForm {n : ℕ} {α : Fin n → ℂ} (hα : α ≠ 0) (a : ℂ) :
    Prime (affineLinearForm α a) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, α i ≠ 0 := by
    by_contra hc; push Not at hc; exact hα (funext hc)
  let e := affineLinearEquiv hi₀ a
  have heX : e (MvPolynomial.X i₀) = affineLinearForm α a := by
    change MvPolynomial.aeval _ (MvPolynomial.X i₀) = _
    rw [MvPolynomial.aeval_X, Function.update_self]
  rw [← heX]
  exact (MulEquiv.prime_iff e.toMulEquiv).mpr MvPolynomial.prime_X

/-- Every non-zero homogeneous linear form `dotLinearForm α` is prime in
`MvPolynomial (Fin n) ℂ`. -/
theorem prime_dotLinearForm_complex {n : ℕ} {α : Fin n → ℂ} (hα : α ≠ 0) :
    Prime (MvPolynomial.dotLinearForm α) := by
  simpa using prime_affineLinearForm hα 0

/-- Two non-constant affine linear forms $\langle \alpha_1, z \rangle - a_1$ and
$\langle \alpha_2, z \rangle - a_2$ are associated in `MvPolynomial (Fin n) ℂ` if and only if
there is a non-zero scalar `c : ℂ` with `α₂ = c • α₁` and `a₂ = c * a₁`. -/
theorem associated_affineLinearForm_iff {n : ℕ} {α₁ α₂ : Fin n → ℂ} (hα₁ : α₁ ≠ 0)
    (hα₂ : α₂ ≠ 0) {a₁ a₂ : ℂ} :
    Associated (affineLinearForm α₁ a₁) (affineLinearForm α₂ a₂) ↔
      ∃ c : ℂ, c ≠ 0 ∧ α₂ = c • α₁ ∧ a₂ = c * a₁ := by
  constructor
  · rintro ⟨u, hu⟩
    have hu_deg : ((u : MvPolynomial (Fin n) ℂ)).totalDegree = 0 := by
      have hmul := MvPolynomial.totalDegree_mul_of_isDomain
        (affineLinearForm_ne_zero hα₁ a₁) u.ne_zero
      have hdeg2 : (affineLinearForm α₂ a₂).totalDegree ≤ 1 := by
        rw [affineLinearForm_def]
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · rw [MvPolynomial.totalDegree_dotLinearForm hα₂]
        · simp
      have hd1_pos : 1 ≤ (affineLinearForm α₁ a₁).totalDegree := by
        obtain ⟨i, hi⟩ : ∃ i, α₁ i ≠ 0 := by
          by_contra hc; push Not at hc; exact hα₁ (funext hc)
        by_contra hlt
        have h0 : (affineLinearForm α₁ a₁).totalDegree = 0 := by omega
        rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
        have he1 := congrArg (MvPolynomial.eval (Pi.single i 1)) h0
        have he0 := congrArg (MvPolynomial.eval (0 : Fin n → ℂ)) h0
        simp only [eval_affineLinearForm, bilinPair_single_right, mul_one, bilinPair_zero_right,
          MvPolynomial.eval_C] at he1 he0
        apply hi
        linear_combination he1 - he0
      rw [hu] at hmul
      omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hu_deg
    set c : ℂ := ((u : MvPolynomial (Fin n) ℂ)).coeff 0
    have hc0 : c ≠ 0 := by
      intro hc
      apply u.ne_zero
      rw [hu_deg, hc, map_zero]
    have ha : a₂ = c * a₁ := by
      have he0 := congrArg (MvPolynomial.eval (0 : Fin n → ℂ)) hu
      rw [hu_deg] at he0
      simp only [map_mul, eval_affineLinearForm, bilinPair_zero_right, zero_sub,
        MvPolynomial.eval_C] at he0
      linear_combination he0
    refine ⟨c, hc0, ?_, ha⟩
    have hlin : MvPolynomial.dotLinearForm α₂ = MvPolynomial.dotLinearForm (c • α₁) := by
      apply MvPolynomial.funext
      intro z
      have hez := congrArg (MvPolynomial.eval z) hu
      rw [hu_deg] at hez
      simp only [map_mul, eval_affineLinearForm, MvPolynomial.eval_C,
        eval_dotLinearForm_eq_bilinPair, bilinPair_smul_left] at hez ⊢
      linear_combination -hez + ha
    have hzero : MvPolynomial.dotLinearForm (α₂ + (-c) • α₁) = 0 := by
      rw [MvPolynomial.dotLinearForm_add, hlin, MvPolynomial.dotLinearForm_smul,
        MvPolynomial.dotLinearForm_smul]
      module
    have hvec := MvPolynomial.dotLinearForm_eq_zero_iff.mp hzero
    ext i
    have hi := congrFun hvec i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    linear_combination hi
  · rintro ⟨c, hc, rfl, rfl⟩
    refine ⟨Units.map MvPolynomial.C.toMonoidHom (Units.mk0 c hc), ?_⟩
    change affineLinearForm α₁ a₁ * MvPolynomial.C c = affineLinearForm (c • α₁) (c * a₁)
    rw [affineLinearForm_def, affineLinearForm_def, MvPolynomial.dotLinearForm_smul,
      MvPolynomial.smul_eq_C_mul, sub_mul, ← map_mul, mul_comm a₁ c]
    ring

/-- Two non-zero homogeneous linear forms are associated iff they are `ℂˣ`-multiples. -/
theorem associated_dotLinearForm_iff {n : ℕ} {α₁ α₂ : Fin n → ℂ} (hα₁ : α₁ ≠ 0)
    (hα₂ : α₂ ≠ 0) :
    Associated (MvPolynomial.dotLinearForm α₁) (MvPolynomial.dotLinearForm α₂) ↔
      ∃ c : ℂ, c ≠ 0 ∧ α₂ = c • α₁ := by
  simpa using associated_affineLinearForm_iff hα₁ hα₂ (a₁ := 0) (a₂ := 0)

private lemma prime_dvd_finset_prod_pow {ι R : Type*} [CommRing R]
    {p : R} (hp : Prime p) {t : Finset ι} {g : ι → R} {e : ι → ℕ}
    (hd : p ∣ ∏ i ∈ t, g i ^ e i) : ∃ b ∈ t, p ∣ g b ^ e b := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hd
    exact (hp.not_isUnit (isUnit_of_dvd_one hd)).elim
  | insert b u hb ih =>
    rw [Finset.prod_insert hb] at hd
    rcases hp.dvd_or_dvd hd with h1 | h2
    · exact ⟨b, Finset.mem_insert_self b u, h1⟩
    · obtain ⟨c, hc, hdc⟩ := ih h2
      exact ⟨c, Finset.mem_insert_of_mem hc, hdc⟩

/-- In a UFD, if pairwise non-associated primes `g i` satisfy `g i ^ e i ∣ P` for each `i ∈ s`,
then `∏ i ∈ s, g i ^ e i ∣ P`. -/
theorem finset_prod_pow_dvd_of_pairwise {ι R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {s : Finset ι} {g : ι → R} {e : ι → ℕ} {P : R}
    (hprime : ∀ i ∈ s, Prime (g i))
    (hpair : (s : Set ι).Pairwise fun i j ↦ ¬ Associated (g i) (g j))
    (hdvd : ∀ i ∈ s, g i ^ e i ∣ P) :
    (∏ i ∈ s, g i ^ e i) ∣ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hps : (s : Set ι).Pairwise fun i j ↦ ¬ Associated (g i) (g j) :=
      hpair.mono (Finset.subset_insert a s)
    have hrest : (∏ i ∈ s, g i ^ e i) ∣ P :=
      ih (fun i hi ↦ hprime i (Finset.mem_insert_of_mem hi)) hps
        (fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi))
    have hrel : IsRelPrime (g a ^ e a) (∏ i ∈ s, g i ^ e i) := by
      refine IsRelPrime.pow_left ?_
      have hpa := hprime a (Finset.mem_insert_self a s)
      refine fun d hda hdp ↦ ?_
      by_contra hnu
      rcases hpa.irreducible.dvd_iff.mp hda with hd_unit | hd_assoc
      · exact hnu hd_unit
      · obtain ⟨b, hb, hgab⟩ := prime_dvd_finset_prod_pow hpa (hd_assoc.dvd.trans hdp)
        have hgb : g a ∣ g b := hpa.dvd_of_dvd_pow hgab
        have hpb := hprime b (Finset.mem_insert_of_mem hb)
        have hassoc : Associated (g a) (g b) :=
          hpa.irreducible.associated_of_dvd hpb.irreducible hgb
        exact hpair (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb)
          (fun heq ↦ ha (heq ▸ hb)) hassoc
    exact hrel.mul_dvd (hdvd a (Finset.mem_insert_self a s)) hrest

end AffineHyperplanePoly

/-! ### 3. Canonical Analytic Hyperplane Division and Dense Complements -/

section AnalyticHyperplaneDiv

/-- Choice of dual coordinate vector `v` satisfying `bilinPair α v = 1` when `α ≠ 0`
(and `0` when `α = 0`). -/
noncomputable def dualBasisVec {n : ℕ} (α : Fin n → ℂ) : Fin n → ℂ :=
  if h : ∃ i : Fin n, α i ≠ 0 then Pi.single (Classical.choose h) (α (Classical.choose h))⁻¹
  else 0

theorem bilinPair_dualBasisVec {n : ℕ} {α : Fin n → ℂ} (hα : α ≠ 0) :
    bilinPair α (dualBasisVec α) = 1 := by
  have hex : ∃ i : Fin n, α i ≠ 0 := by
    by_contra hc; push Not at hc; exact hα (funext hc)
  simp only [dualBasisVec, hex, ↓reduceDIte, bilinPair_single_right]
  exact mul_inv_cancel₀ (Classical.choose_spec hex)

/-- Canonical analytic hyperplane quotient of an entire function `F : (Fin n → ℂ) → ℂ` across the
hyperplane $\langle \alpha, z \rangle = a$, given by the integral of the directional derivative
along the segment from the hyperplane projection to `z`. -/
noncomputable def hypDiv {n : ℕ} (α : Fin n → ℂ) (a : ℂ)
    (F : (Fin n → ℂ) → ℂ) : (Fin n → ℂ) → ℂ :=
  let v := dualBasisVec α
  fun z ↦ ∫ t in (0 : ℝ)..1,
    fderiv ℂ F (z - (bilinPair α z - a) • v + ((t : ℂ) * (bilinPair α z - a)) • v) v

/-- Definitional expansion of `hypDiv`. -/
theorem hypDiv_def {n : ℕ} (α : Fin n → ℂ) (a : ℂ) (F : (Fin n → ℂ) → ℂ) :
    hypDiv α a F =
      let v := dualBasisVec α
      fun z ↦ ∫ t in (0 : ℝ)..1,
        fderiv ℂ F (z - (bilinPair α z - a) • v + ((t : ℂ) * (bilinPair α z - a)) • v) v := rfl

/-- Pointwise evaluation formula for `hypDiv`. -/
theorem hypDiv_apply {n : ℕ} (α : Fin n → ℂ) (a : ℂ) (F : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    hypDiv α a F z = ∫ t in (0 : ℝ)..1,
      fderiv ℂ F (z - (bilinPair α z - a) • dualBasisVec α +
        ((t : ℂ) * (bilinPair α z - a)) • dualBasisVec α) (dualBasisVec α) := rfl

/-- If `F` is entire on `Fin n → ℂ`, then `hypDiv α a F` is entire on `Fin n → ℂ`. -/
theorem analyticOnNhd_hypDiv {n : ℕ} (α : Fin n → ℂ) (a : ℂ) {F : (Fin n → ℂ) → ℂ}
    (hF : AnalyticOnNhd ℂ F univ) : AnalyticOnNhd ℂ (hypDiv α a F) univ := by
  intro z₀ _
  let v := dualBasisVec α
  let seg : (Fin n → ℂ) × ℂ → (Fin n → ℂ) :=
    fun qw ↦ qw.1 - (bilinPair α qw.1 - a) • v + (qw.2 * (bilinPair α qw.1 - a)) • v
  have hseg_diff : Differentiable ℂ seg := by
    have hbil_fn : Differentiable ℂ (fun z : Fin n → ℂ ↦ bilinPair α z) :=
      fun z ↦ (analyticOnNhd_bilinPair_right α z (mem_univ z)).differentiableAt
    have hbil : Differentiable ℂ (fun qw : (Fin n → ℂ) × ℂ ↦ bilinPair α qw.1 - a) :=
      (hbil_fn.comp differentiable_fst).sub (differentiable_const a)
    exact (differentiable_fst.sub (hbil.smul_const v)).add
      ((differentiable_snd.mul hbil).smul_const v)
  have hseg_anal : AnalyticOnNhd ℂ seg univ :=
    hseg_diff.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ
  have hfderiv_anal : AnalyticOnNhd ℂ (fun y : Fin n → ℂ ↦ fderiv ℂ F y v) univ := by
    have hdiff : Differentiable ℂ (fun y : Fin n → ℂ ↦ fderiv ℂ F y v) := by
      have hF_diff : Differentiable ℂ F := fun y ↦ (hF y (mem_univ y)).differentiableAt
      have hfd : Differentiable ℂ (fderiv ℂ F) := hF_diff.fderiv_of_finiteDimensional
      exact (ContinuousLinearMap.apply ℂ ℂ v).differentiable.comp hfd
    exact hdiff.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ
  let integrand : (Fin n → ℂ) × ℂ → ℂ := fun qw ↦ fderiv ℂ F (seg qw) v
  let K : Set ℂ := Complex.ofReal '' Icc (0 : ℝ) 1
  let φ : ℝ → ℂ := fun t ↦ ((max (0 : ℝ) (min 1 t) : ℝ) : ℂ)
  have hφ_cont : Continuous φ :=
    Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min continuous_id))
  have hφK : ∀ t : ℝ, φ t ∈ K := fun t ↦
    ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, rfl⟩
  have hint_anal : ∀ w ∈ K, AnalyticAt ℂ integrand (z₀, w) :=
    fun w _ ↦ (hfderiv_anal _ (mem_univ _)).comp (hseg_anal (z₀, w) (mem_univ _))
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hμ : Integrable (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    simp
  have hparam := TauCeti.analyticAt_integral_smul (V := Fin n → ℂ) (E := ℂ)
    (μ := volume.restrict (Ioc (0 : ℝ) 1)) (φ := φ) (g := fun _ : ℝ ↦ (1 : ℂ))
    (f := integrand) (p := z₀) hK hφ_cont hφK hint_anal hμ
  refine hparam.congr (Eventually.of_forall fun z ↦ ?_)
  change (∫ a_1 in Ioc (0 : ℝ) 1, (1 : ℂ) • integrand (z, φ a_1)) = hypDiv α a F z
  rw [hypDiv_apply, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  have ht_clamp : max (0 : ℝ) (min 1 t) = t := by
    rw [min_eq_right ht.2, max_eq_right ht.1.le]
  simp [φ, integrand, seg, v, ht_clamp]

/-- When an entire function `F` vanishes on the hyperplane `bilinPair α z = a` (`α ≠ 0`),
`F z = (bilinPair α z - a) * hypDiv α a F z` holds at every `z ∈ ℂⁿ`. -/
theorem mul_hypDiv_eq_of_vanish {n : ℕ} {α : Fin n → ℂ} (hα : α ≠ 0) (a : ℂ)
    {F : (Fin n → ℂ) → ℂ} (hF : AnalyticOnNhd ℂ F univ)
    (hvan : ∀ z : Fin n → ℂ, bilinPair α z = a → F z = 0) (z : Fin n → ℂ) :
    (bilinPair α z - a) * hypDiv α a F z = F z := by
  let v := dualBasisVec α
  let s : ℂ := bilinPair α z - a
  let z₀ : Fin n → ℂ := z - s • v
  have hz₀ : bilinPair α z₀ = a := by
    simp only [z₀, s, v, bilinPair_sub_right, bilinPair_smul_right, bilinPair_dualBasisVec hα,
      mul_one]
    ring
  have hF_diff : Differentiable ℂ F := fun y ↦ (hF y (mem_univ y)).differentiableAt
  let g : ℝ → ℂ := fun t ↦ F (z₀ + ((t : ℂ) * s) • v)
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g (s * fderiv ℂ F (z₀ + ((t : ℂ) * s) • v) v) t := by
    intro t
    have ht : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * s) s t := by
      simpa [one_mul] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const s
    have hvec : HasDerivAt (fun r : ℝ ↦ z₀ + ((r : ℂ) * s) • v) (s • v) t := by
      simpa using (ht.smul_const v).const_add z₀
    have hF_at : HasFDerivAt F (fderiv ℂ F (z₀ + ((t : ℂ) * s) • v)) (z₀ + ((t : ℂ) * s) • v) :=
      (hF_diff (z₀ + ((t : ℂ) * s) • v)).hasFDerivAt
    have hcomp : HasDerivAt g (((fderiv ℂ F (z₀ + ((t : ℂ) * s) • v)).restrictScalars ℝ) (s • v))
        t := HasFDerivAt.comp_hasDerivAt t (hF_at.restrictScalars ℝ) hvec
    simpa [map_smul, smul_eq_mul] using hcomp
  have hint_cont : Continuous fun t : ℝ ↦ s * fderiv ℂ F (z₀ + ((t : ℂ) * s) • v) v := by
    have hfd_cont : Continuous (fderiv ℂ F) :=
      hF_diff.fderiv_of_finiteDimensional.continuous
    have hpath : Continuous fun t : ℝ ↦ z₀ + ((t : ℂ) * s) • v :=
      continuous_const.add
        ((Complex.continuous_ofReal.mul continuous_const).smul continuous_const)
    exact continuous_const.mul ((ContinuousLinearMap.apply ℂ ℂ v).continuous.comp
      (hfd_cont.comp hpath))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hg_deriv t) (hint_cont.intervalIntegrable 0 1)
  have hg0 : g 0 = 0 := by
    simpa [g] using hvan z₀ hz₀
  have hg1 : g 1 = F z := by
    simp [g, z₀]
  have hyp_eq : hypDiv α a F z = ∫ t in (0 : ℝ)..1, fderiv ℂ F (z₀ + ((t : ℂ) * s) • v) v := rfl
  rw [hyp_eq, ← intervalIntegral.integral_const_mul]
  simpa [s, hg0, hg1] using hftc

/-- Off the hyperplane `bilinPair α z = a`, `hypDiv α a F z = F z / (bilinPair α z - a)` whenever
`F` vanishes on the hyperplane. -/
theorem hypDiv_eq_div_of_ne {n : ℕ} {α : Fin n → ℂ} (hα : α ≠ 0) (a : ℂ)
    {F : (Fin n → ℂ) → ℂ} (hF : AnalyticOnNhd ℂ F univ)
    (hvan : ∀ z : Fin n → ℂ, bilinPair α z = a → F z = 0) {z : Fin n → ℂ}
    (hz : bilinPair α z ≠ a) :
    hypDiv α a F z = F z / (bilinPair α z - a) := by
  rw [eq_div_iff (sub_ne_zero.mpr hz), mul_comm]
  exact mul_hypDiv_eq_of_vanish hα a hF hvan z

/-- The complement of a finite union of proper affine hyperplanes
$\langle \alpha_i, z \rangle = a_i$ ($\alpha_i \neq 0$) is dense in `Fin n → ℂ`. -/
theorem dense_compl_finset_hyperplanes {n : ℕ} {ι : Type*} (s : Finset ι)
    (α : ι → Fin n → ℂ) (a : ι → ℂ) (hα : ∀ i ∈ s, α i ≠ 0) :
    Dense {z : Fin n → ℂ | ∀ i ∈ s, bilinPair (α i) z ≠ a i} := by
  rw [dense_iff_inter_open]
  intro U hU ⟨z₀, hz₀⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  by_cases hs : s.Nonempty
  · have hprod_ne : (∏ i ∈ s, MvPolynomial.dotLinearForm (α i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦
        mt MvPolynomial.dotLinearForm_eq_zero_iff.mp (hα i hi)
    obtain ⟨w, hw⟩ : ∃ w : Fin n → ℂ,
        MvPolynomial.eval w (∏ i ∈ s, MvPolynomial.dotLinearForm (α i)) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hprod_ne (MvPolynomial.funext fun w ↦ by simpa using hall w)
    rw [map_prod] at hw
    have hw_ne : ∀ i ∈ s, bilinPair (α i) w ≠ 0 := fun i hi hc ↦
      hw (Finset.prod_eq_zero hi (by rw [eval_dotLinearForm_eq_bilinPair, hc]))
    classical
    let bad : Finset ℂ := s.image fun i ↦ (a i - bilinPair (α i) z₀) / bilinPair (α i) w
    let δ : ℝ := r / (2 * (‖w‖ + 1))
    have hδ_pos : 0 < δ := div_pos hr (by positivity)
    let fstep : ℕ → ℂ := fun k ↦ ((δ / (k + 1 : ℝ) : ℝ) : ℂ)
    have hfstep_inj : Function.Injective fstep := fun k₁ k₂ heq ↦ by
      have hreal : δ / (k₁ + 1 : ℝ) = δ / (k₂ + 1 : ℝ) := Complex.ofReal_injective heq
      have hk1 : (0 : ℝ) < k₁ + 1 := by positivity
      have hk2 : (0 : ℝ) < k₂ + 1 := by positivity
      have hdiv := (div_eq_div_iff hk1.ne' hk2.ne').mp hreal
      have hmul := mul_left_cancel₀ hδ_pos.ne' hdiv
      exact Nat.cast_injective (by linarith : (k₁ : ℝ) = k₂)
    have hnot_sub : ¬ (Finset.range (bad.card + 1)).image fstep ⊆ bad := by
      intro hsub
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hfstep_inj, Finset.card_range] at hcard
      omega
    obtain ⟨t, ht_mem, ht_not_bad⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht_mem
    refine ⟨z₀ + fstep k • w, hball ?_, fun i hi heq ↦ ht_not_bad ?_⟩
    · rw [mem_ball, dist_self_add_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg
        (div_nonneg hδ_pos.le (by positivity))]
      have hk_ge : (1 : ℝ) ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      have h1 : δ / (k + 1 : ℝ) ≤ δ := div_le_self hδ_pos.le hk_ge
      have h2 : δ * ‖w‖ ≤ r / 2 := by
        dsimp [δ]
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [norm_nonneg w, hr]
      calc (δ / (k + 1 : ℝ)) * ‖w‖ ≤ δ * ‖w‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg w)
        _ ≤ r / 2 := h2
        _ < r := by linarith
    · refine Finset.mem_image.mpr ⟨i, hi, ?_⟩
      have hlin : bilinPair (α i) z₀ + fstep k * bilinPair (α i) w = a i := by
        simpa [bilinPair_add_right, bilinPair_smul_right] using heq
      rw [div_eq_iff (hw_ne i hi)]
      linear_combination -hlin
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    exact ⟨z₀, hz₀, by simp [hs]⟩

/-- Unique entire hyperplane division: if `F` is entire and vanishes on `bilinPair α z = a`
(`α ≠ 0`), there exists a unique entire function `G` such that `F z = (bilinPair α z - a) * G z`
for all `z`. -/
theorem existsUnique_analyticOnNhd_mul_hyperplane {n : ℕ} {α : Fin n → ℂ} (hα : α ≠ 0) (a : ℂ)
    {F : (Fin n → ℂ) → ℂ} (hF : AnalyticOnNhd ℂ F univ)
    (hvan : ∀ z : Fin n → ℂ, bilinPair α z = a → F z = 0) :
    ∃! G : (Fin n → ℂ) → ℂ, AnalyticOnNhd ℂ G univ ∧
      ∀ z : Fin n → ℂ, F z = (bilinPair α z - a) * G z := by
  refine ⟨hypDiv α a F, ⟨analyticOnNhd_hypDiv α a hF,
    fun z ↦ (mul_hypDiv_eq_of_vanish hα a hF hvan z).symm⟩, ?_⟩
  rintro G ⟨hG, hFG⟩
  have hd : Dense {z : Fin n → ℂ | ∀ i ∈ ({()} : Finset Unit), bilinPair α z ≠ a} :=
    dense_compl_finset_hyperplanes {()} (fun _ ↦ α) (fun _ ↦ a) (fun _ _ ↦ hα)
  have hon : ∀ z ∈ {z : Fin n → ℂ | ∀ i ∈ ({()} : Finset Unit), bilinPair α z ≠ a},
      G z = hypDiv α a F z := by
    intro z hz
    have hne : bilinPair α z - a ≠ 0 := sub_ne_zero.mpr (hz () (Finset.mem_singleton_self ()))
    apply mul_left_cancel₀ hne
    rw [← hFG z, mul_hypDiv_eq_of_vanish hα a hF hvan z]
  have hG_cont : Continuous G :=
    continuous_iff_continuousAt.mpr fun y ↦ (hG y (mem_univ y)).continuousAt
  have hH_cont : Continuous (hypDiv α a F) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (analyticOnNhd_hypDiv α a hF y (mem_univ y)).continuousAt
  exact Continuous.ext_on hd hG_cont hH_cont (fun z hz ↦ hon z hz)

/-- Uniqueness characterization of `hypDiv`: if `G` is entire and
`F z = (bilinPair α z - a) * G z` everywhere (`α ≠ 0`), then `hypDiv α a F = G`. -/
theorem hypDiv_eq_of_mul_eq {n : ℕ} {α : Fin n → ℂ} (hα : α ≠ 0) (a : ℂ)
    {F G : (Fin n → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G univ)
    (hFG : ∀ z : Fin n → ℂ, F z = (bilinPair α z - a) * G z) :
    hypDiv α a F = G := by
  have hF : AnalyticOnNhd ℂ F univ := by
    have hlin : AnalyticOnNhd ℂ (fun z ↦ bilinPair α z - a) univ :=
      (analyticOnNhd_bilinPair_right α).sub (fun _ _ ↦ analyticAt_const)
    simpa [funext hFG] using hlin.mul hG
  have hvan : ∀ z : Fin n → ℂ, bilinPair α z = a → F z = 0 := fun z hz ↦ by
    rw [hFG z, hz, sub_self, zero_mul]
  exact ((existsUnique_analyticOnNhd_mul_hyperplane hα a hF hvan).unique
    ⟨analyticOnNhd_hypDiv α a hF, fun z ↦ (mul_hypDiv_eq_of_vanish hα a hF hvan z).symm⟩
    ⟨hG, hFG⟩)

end AnalyticHyperplaneDiv

/-! ### 4. Multiplicity Configurations, Quasi-Invariants, and Baker–Akhiezer Functions -/

section RootConfigurations

/-- A finite non-isotropic vector configuration $(R, R_+, m)$ in `ℂⁿ` admitting proportional
vectors only of ratio `2` in `R_+`, with non-negative integer multiplicities `m` extended by `0`
outside `R` and strictly positive on reduced vectors `α ∈ R` with `(1/2) • α ∉ R`. -/
@[ext]
structure RootConfig (n : ℕ) where
  /-- Full finite set $R \subset \mathbb{C}^n$ of configuration vectors. -/
  roots : Finset (Fin n → ℂ)
  /-- Positive half $R_+ \subset R$ satisfying $R = R_+ \sqcup (-R_+)$. -/
  posRoots : Finset (Fin n → ℂ)
  /-- Multiplicity map $m : \mathbb{C}^n \to \mathbb{Z}_{\ge 0}$, vanishing outside $R$. -/
  mult : (Fin n → ℂ) → ℕ
  /-- Every vector in $R$ is non-isotropic ($\langle \alpha, \alpha \rangle \neq 0$). -/
  nonisotropic : ∀ α ∈ roots, bilinPair α α ≠ 0
  /-- Decomposition $R = R_+ \cup (-R_+)$. -/
  roots_eq_union : roots = posRoots ∪ posRoots.image Neg.neg
  /-- Disjointness $R_+ \cap (-R_+) = \emptyset$. -/
  disjoint_pos_neg : Disjoint posRoots (posRoots.image Neg.neg)
  /-- Any two distinct collinear vectors in $R_+$ are of the form $\alpha, 2\alpha$. -/
  collinear_pos : ∀ α ∈ posRoots, ∀ β ∈ posRoots, α ≠ β →
    (∃ c : ℂ, β = c • α) → β = (2 : ℂ) • α ∨ α = (2 : ℂ) • β
  /-- Convention $m_v = 0$ for $v \notin R$ (so $m_{2\alpha} = 0$ if $2\alpha \notin R$). -/
  mult_eq_zero_of_notMem : ∀ v, v ∉ roots → mult v = 0
  /-- Reduced vectors $\alpha \in R$ ($\frac{1}{2}\alpha \notin R$) have $m_\alpha \ge 1$. -/
  one_le_mult_reduced : ∀ α ∈ roots, (1 / 2 : ℂ) • α ∉ roots → 1 ≤ mult α

namespace RootConfig

variable {n : ℕ} (cfg : RootConfig n)

theorem posRoots_subset_roots : cfg.posRoots ⊆ cfg.roots := by
  rw [cfg.roots_eq_union]; exact Finset.subset_union_left

theorem neg_mem_roots_of_mem_posRoots {α : Fin n → ℂ} (hα : α ∈ cfg.posRoots) :
    -α ∈ cfg.roots := by
  rw [cfg.roots_eq_union]
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hα)

theorem notMem_posRoots_neg {α : Fin n → ℂ} (hα : α ∈ cfg.posRoots) :
    -α ∉ cfg.posRoots := by
  intro hneg
  exact Finset.disjoint_left.mp cfg.disjoint_pos_neg hneg (Finset.mem_image_of_mem _ hα)

theorem ne_zero_of_mem_roots {α : Fin n → ℂ} (hα : α ∈ cfg.roots) : α ≠ 0 :=
  ne_zero_of_bilinPair_self_ne_zero (cfg.nonisotropic α hα)

theorem ne_zero_of_mem_posRoots {α : Fin n → ℂ} (hα : α ∈ cfg.posRoots) : α ≠ 0 :=
  cfg.ne_zero_of_mem_roots (cfg.posRoots_subset_roots hα)

private lemma eq_zero_of_smul_eq {c : ℂ} {v : Fin n → ℂ} (hc : c ≠ 1) (hv : v = c • v) :
    v = 0 := by
  have hc0 : (1 - c : ℂ) ≠ 0 := sub_ne_zero.mpr hc.symm
  ext i
  have hi := congrFun hv i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
  apply mul_left_cancel₀ hc0
  linear_combination hi

/-- The subset $R^r = \{\alpha \in R : \frac{1}{2}\alpha \notin R\}$ of reduced vectors. -/
noncomputable def reducedRoots : Finset (Fin n → ℂ) := by
  classical
  exact cfg.roots.filter fun α ↦ (1 / 2 : ℂ) • α ∉ cfg.roots

theorem mem_reducedRoots {α : Fin n → ℂ} :
    α ∈ cfg.reducedRoots ↔ α ∈ cfg.roots ∧ (1 / 2 : ℂ) • α ∉ cfg.roots := by
  classical
  simp [reducedRoots]

/-- The positive reduced subset $R^r_+ = R^r \cap R_+$. -/
noncomputable def reducedPosRoots : Finset (Fin n → ℂ) := by
  classical
  exact cfg.posRoots.filter fun α ↦ (1 / 2 : ℂ) • α ∉ cfg.roots

theorem mem_reducedPosRoots {α : Fin n → ℂ} :
    α ∈ cfg.reducedPosRoots ↔ α ∈ cfg.posRoots ∧ (1 / 2 : ℂ) • α ∉ cfg.roots := by
  classical
  simp [reducedPosRoots]

theorem reducedPosRoots_subset_posRoots : cfg.reducedPosRoots ⊆ cfg.posRoots := by
  intro α hα; exact (cfg.mem_reducedPosRoots.mp hα).1

theorem one_le_mult_of_mem_reducedPosRoots {α : Fin n → ℂ} (hα : α ∈ cfg.reducedPosRoots) :
    1 ≤ cfg.mult α := by
  obtain ⟨hpos, hnhalf⟩ := cfg.mem_reducedPosRoots.mp hα
  exact cfg.one_le_mult_reduced α (cfg.posRoots_subset_roots hpos) hnhalf

/-- Checking `(1/2) • α ∉ R_+` suffices for `α ∈ R_+` to lie in `R^r_+`. -/
theorem mem_reducedPosRoots_iff_posRoots {α : Fin n → ℂ} :
    α ∈ cfg.reducedPosRoots ↔ α ∈ cfg.posRoots ∧ (1 / 2 : ℂ) • α ∉ cfg.posRoots := by
  rw [cfg.mem_reducedPosRoots]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hp ↦ h2 (cfg.posRoots_subset_roots hp)⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
  rw [cfg.roots_eq_union, Finset.mem_union]
  rintro (hp | hn)
  · exact h2 hp
  · rw [Finset.mem_image] at hn
    obtain ⟨β, hβ, hβα⟩ := hn
    have hα_eq : α = (-2 : ℂ) • β := by
      ext i
      have hi := congrFun hβα i
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linear_combination -2 * hi
    have hne : β ≠ α := by
      rintro rfl
      exact cfg.ne_zero_of_mem_posRoots hβ (eq_zero_of_smul_eq (by norm_num) hα_eq)
    rcases cfg.collinear_pos β hβ α h1 hne ⟨-2, hα_eq⟩ with h2β | hβ2
    · exact cfg.ne_zero_of_mem_posRoots hβ
        (eq_zero_of_smul_eq (c := -1) (by norm_num) (by
          ext i
          have hi1 := congrFun hα_eq i
          have hi2 := congrFun h2β i
          simp only [Pi.smul_apply, smul_eq_mul] at hi1 hi2 ⊢
          linear_combination (hi1 - hi2) / 2))
    · exact cfg.ne_zero_of_mem_posRoots hβ
        (eq_zero_of_smul_eq (c := -4) (by norm_num) (by
          calc β = (2 : ℂ) • α := hβ2
            _ = (2 : ℂ) • (-2 : ℂ) • β := by rw [hα_eq]
            _ = (-4 : ℂ) • β := by rw [smul_smul]; norm_num))

/-- If `α ∈ R_+` and `m_{2α} ≠ 0`, then `2 • α ∈ R_+`. -/
theorem two_smul_mem_posRoots_of_mult_ne_zero {α : Fin n → ℂ} (hα : α ∈ cfg.posRoots)
    (hm : cfg.mult ((2 : ℂ) • α) ≠ 0) : (2 : ℂ) • α ∈ cfg.posRoots := by
  have hmem : (2 : ℂ) • α ∈ cfg.roots := by
    by_contra hnot
    exact hm (cfg.mult_eq_zero_of_notMem _ hnot)
  rw [cfg.roots_eq_union, Finset.mem_union] at hmem
  rcases hmem with hp | hn
  · exact hp
  · rw [Finset.mem_image] at hn
    obtain ⟨β, hβ, hβα⟩ := hn
    have hβ_eq : β = (-2 : ℂ) • α := by
      ext i
      have hi := congrFun hβα i
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linear_combination -hi
    have hne : α ≠ β := by
      rintro rfl
      exact cfg.ne_zero_of_mem_posRoots hα (eq_zero_of_smul_eq (by norm_num) hβ_eq)
    rcases cfg.collinear_pos α hα β hβ hne ⟨-2, hβ_eq⟩ with h2α | hα2
    · exact (cfg.ne_zero_of_mem_posRoots hα
        (eq_zero_of_smul_eq (c := -1) (by norm_num) (by
          ext i
          have hi1 := congrFun hβ_eq i
          have hi2 := congrFun h2α i
          simp only [Pi.smul_apply, smul_eq_mul] at hi1 hi2 ⊢
          linear_combination (hi1 - hi2) / 2))).elim
    · exact (cfg.ne_zero_of_mem_posRoots hα
        (eq_zero_of_smul_eq (c := -4) (by norm_num) (by
          calc α = (2 : ℂ) • β := hα2
            _ = (2 : ℂ) • (-2 : ℂ) • α := by rw [hβ_eq]
            _ = (-4 : ℂ) • α := by rw [smul_smul]; norm_num))).elim

/-- Distinct vectors in $R^r_+$ are never collinear over `ℂ`. -/
theorem not_collinear_of_mem_reducedPosRoots {α β : Fin n → ℂ}
    (hα : α ∈ cfg.reducedPosRoots) (hβ : β ∈ cfg.reducedPosRoots) (hne : α ≠ β) (c : ℂ) :
    β ≠ c • α := by
  intro hcol
  obtain ⟨hαp, hαr⟩ := cfg.mem_reducedPosRoots_iff_posRoots.mp hα
  obtain ⟨hβp, hβr⟩ := cfg.mem_reducedPosRoots_iff_posRoots.mp hβ
  rcases cfg.collinear_pos α hαp β hβp hne ⟨c, hcol⟩ with h1 | h2
  · refine hβr ?_
    have heq : (1 / 2 : ℂ) • β = α := by rw [h1, smul_smul]; norm_num
    rwa [heq]
  · refine hαr ?_
    have heq : (1 / 2 : ℂ) • α = β := by rw [h2, smul_smul]; norm_num
    rwa [heq]

/-- Every vector in $R_+$ is either $\alpha \in R^r_+$ or $2\alpha$ for $\alpha \in R^r_+$. -/
theorem mem_posRoots_iff_reduced {γ : Fin n → ℂ} :
    γ ∈ cfg.posRoots ↔
      γ ∈ cfg.reducedPosRoots ∨
        (∃ α ∈ cfg.reducedPosRoots, γ = (2 : ℂ) • α ∧ (2 : ℂ) • α ∈ cfg.posRoots) := by
  constructor
  · intro hγ
    by_cases hred : (1 / 2 : ℂ) • γ ∉ cfg.posRoots
    · exact Or.inl (cfg.mem_reducedPosRoots_iff_posRoots.mpr ⟨hγ, hred⟩)
    · push Not at hred
      let α := (1 / 2 : ℂ) • γ
      have hγ2 : γ = (2 : ℂ) • α := by
        dsimp [α]; rw [smul_smul]; norm_num
      refine Or.inr ⟨α, cfg.mem_reducedPosRoots_iff_posRoots.mpr ⟨hred, ?_⟩, hγ2, hγ2 ▸ hγ⟩
      intro hquarter
      let q := (1 / 2 : ℂ) • α
      have hγ4 : γ = (4 : ℂ) • q := by
        calc γ = (2 : ℂ) • α := hγ2
          _ = (2 : ℂ) • ((2 : ℂ) • q) := by
            congr 1; dsimp [q]; rw [smul_smul]; norm_num
          _ = (4 : ℂ) • q := by rw [smul_smul]; norm_num
      have hne : q ≠ γ := by
        intro heq
        exact cfg.ne_zero_of_mem_posRoots hquarter
          (eq_zero_of_smul_eq (c := 4) (by norm_num) (heq.trans hγ4))
      rcases cfg.collinear_pos q hquarter γ hγ hne ⟨4, hγ4⟩ with h1 | h2
      · exact cfg.ne_zero_of_mem_posRoots hquarter
          (eq_zero_of_smul_eq (c := 1 / 2) (by norm_num) (by
            calc q = (1 / 4 : ℂ) • γ := by rw [hγ4, smul_smul]; norm_num
              _ = (1 / 4 : ℂ) • ((2 : ℂ) • q) := by rw [h1]
              _ = (1 / 2 : ℂ) • q := by rw [smul_smul]; norm_num))
      · exact cfg.ne_zero_of_mem_posRoots hquarter
          (eq_zero_of_smul_eq (c := 8) (by norm_num) (by
            calc q = (2 : ℂ) • γ := h2
              _ = (2 : ℂ) • (4 : ℂ) • q := by rw [hγ4]
              _ = (8 : ℂ) • q := by rw [smul_smul]; norm_num))
  · rintro (h | ⟨α, _, rfl, h2⟩)
    · exact cfg.reducedPosRoots_subset_posRoots h
    · exact h2

/-- The quasi-invariance shift set
$A_\alpha = \{1, 2, \dots, m_\alpha, m_\alpha + 2, \dots, m_\alpha + 2m_{2\alpha}\}$. -/
def axiomShifts (α : Fin n → ℂ) : Finset ℕ :=
  Finset.Icc 1 (cfg.mult α) ∪
    (Finset.Icc 1 (cfg.mult ((2 : ℂ) • α))).image (fun t ↦ cfg.mult α + 2 * t)

theorem mem_axiomShifts {α : Fin n → ℂ} {s : ℕ} :
    s ∈ cfg.axiomShifts α ↔
      (1 ≤ s ∧ s ≤ cfg.mult α) ∨
        (∃ t : ℕ, 1 ≤ t ∧ t ≤ cfg.mult ((2 : ℂ) • α) ∧ s = cfg.mult α + 2 * t) := by
  simp only [axiomShifts, Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
  tauto

theorem card_axiomShifts (α : Fin n → ℂ) :
    (cfg.axiomShifts α).card = cfg.mult α + cfg.mult ((2 : ℂ) • α) := by
  rw [axiomShifts, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective]
    · simp
    · intro t₁ t₂ h; dsimp only at h; omega
  · rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    rw [Finset.mem_Icc] at hs₁
    rw [Finset.mem_image] at hs₂
    obtain ⟨t, ht, rfl⟩ := hs₂
    rw [Finset.mem_Icc] at ht
    omega

/-- Total multiplicity degree $N = \sum_{\gamma \in R_+} m_\gamma$. -/
def degSum : ℕ :=
  ∑ γ ∈ cfg.posRoots, cfg.mult γ

theorem degSum_def : cfg.degSum = ∑ γ ∈ cfg.posRoots, cfg.mult γ := rfl

/-- Total degree rewritten over $R^r_+$: $\sum_{\gamma \in R_+} m_\gamma =
\sum_{\alpha \in R^r_+} (m_\alpha + m_{2\alpha})$. -/
theorem degSum_eq_sum_reducedPosRoots :
    cfg.degSum = ∑ α ∈ cfg.reducedPosRoots, (cfg.mult α + cfg.mult ((2 : ℂ) • α)) := by
  classical
  let s₂ := cfg.reducedPosRoots.filter fun α ↦ (2 : ℂ) • α ∈ cfg.posRoots
  have hpart : cfg.posRoots = cfg.reducedPosRoots ∪ s₂.image (fun α ↦ (2 : ℂ) • α) := by
    ext γ
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, s₂]
    rw [cfg.mem_posRoots_iff_reduced]
    constructor
    · rintro (h | ⟨α, hα, rfl, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨α, ⟨hα, h2⟩, rfl⟩
    · rintro (h | ⟨α, ⟨hα, h2⟩, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨α, hα, rfl, h2⟩
  have hdisj : Disjoint cfg.reducedPosRoots (s₂.image (fun α ↦ (2 : ℂ) • α)) := by
    rw [Finset.disjoint_left]
    intro γ hγ himg
    rw [Finset.mem_image] at himg
    obtain ⟨α, hαs, rfl⟩ := himg
    have hαp : α ∈ cfg.posRoots := cfg.reducedPosRoots_subset_posRoots (Finset.mem_filter.mp hαs).1
    have hhalf : (1 / 2 : ℂ) • ((2 : ℂ) • α) ∈ cfg.posRoots := by
      simpa [smul_smul] using hαp
    exact (cfg.mem_reducedPosRoots_iff_posRoots.mp hγ).2 hhalf
  have hinj : Set.InjOn (fun α : Fin n → ℂ ↦ (2 : ℂ) • α) s₂ := fun α₁ _ α₂ _ heq ↦ by
    ext i
    have hi := congrFun heq i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    exact mul_left_cancel₀ two_ne_zero hi
  rw [degSum_def, hpart, Finset.sum_union hdisj, Finset.sum_image hinj, Finset.sum_add_distrib]
  congr 1
  have hs₂_sub : s₂ ⊆ cfg.reducedPosRoots :=
    Finset.filter_subset (fun α ↦ (2 : ℂ) • α ∈ cfg.posRoots) cfg.reducedPosRoots
  rw [← Finset.sum_subset hs₂_sub]
  intro α hα hnot
  rw [Finset.mem_filter] at hnot
  push Not at hnot
  by_contra hne
  exact hnot hα (cfg.two_smul_mem_posRoots_of_mult_ne_zero
    (cfg.reducedPosRoots_subset_posRoots hα) hne)

/-- Canonical leading homogeneous polynomial
$P_0(z) = \prod_{\gamma \in R_+} \langle \gamma, z \rangle^{m_\gamma}$. -/
noncomputable def topHomogeneous : MvPolynomial (Fin n) ℂ :=
  ∏ γ ∈ cfg.posRoots, (MvPolynomial.dotLinearForm γ) ^ cfg.mult γ

theorem topHomogeneous_def :
    cfg.topHomogeneous = ∏ γ ∈ cfg.posRoots, (MvPolynomial.dotLinearForm γ) ^ cfg.mult γ := rfl

@[simp]
theorem eval_topHomogeneous (z : Fin n → ℂ) :
    MvPolynomial.eval z cfg.topHomogeneous =
      ∏ γ ∈ cfg.posRoots, bilinPair γ z ^ cfg.mult γ := by
  rw [topHomogeneous_def, map_prod]
  exact Finset.prod_congr rfl fun γ _ ↦ by simp [bilinPair_def]

theorem topHomogeneous_ne_zero : cfg.topHomogeneous ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hγ ↦
    pow_ne_zero _ (mt MvPolynomial.dotLinearForm_eq_zero_iff.mp (cfg.ne_zero_of_mem_posRoots hγ))

theorem isHomogeneous_topHomogeneous : cfg.topHomogeneous.IsHomogeneous cfg.degSum := by
  rw [topHomogeneous_def, degSum_def]
  have h : ∀ (s : Finset (Fin n → ℂ)),
      (∏ γ ∈ s, (MvPolynomial.dotLinearForm γ) ^ cfg.mult γ).IsHomogeneous
        (∑ γ ∈ s, cfg.mult γ) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [MvPolynomial.isHomogeneous_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hpow : ((MvPolynomial.dotLinearForm a) ^ cfg.mult a).IsHomogeneous (cfg.mult a) := by
        simpa using (MvPolynomial.isHomogeneous_dotLinearForm a).pow (cfg.mult a)
      exact hpow.mul ih
  exact h cfg.posRoots

theorem totalDegree_topHomogeneous : cfg.topHomogeneous.totalDegree = cfg.degSum :=
  cfg.isHomogeneous_topHomogeneous.totalDegree cfg.topHomogeneous_ne_zero

/-- If `⟨α, z⟩^{m_α + m_{2α}}` divides `P` for every reduced positive vector `α ∈ R^r_+`, then
`cfg.topHomogeneous` divides `P` in `MvPolynomial (Fin n) ℂ`. -/
theorem topHomogeneous_dvd_of_forall_reducedPosRoots_dvd {P : MvPolynomial (Fin n) ℂ}
    (hdvd : ∀ α ∈ cfg.reducedPosRoots,
      (MvPolynomial.dotLinearForm α) ^ (cfg.mult α + cfg.mult ((2 : ℂ) • α)) ∣ P) :
    cfg.topHomogeneous ∣ P := by
  classical
  have hprod_dvd :
      (∏ α ∈ cfg.reducedPosRoots,
        (MvPolynomial.dotLinearForm α) ^ (cfg.mult α + cfg.mult ((2 : ℂ) • α))) ∣ P := by
    refine finset_prod_pow_dvd_of_pairwise
      (fun α hα ↦ prime_dotLinearForm_complex
        (cfg.ne_zero_of_mem_posRoots (cfg.reducedPosRoots_subset_posRoots hα)))
      (fun α hα β hβ hne hassoc ↦ ?_) hdvd
    obtain ⟨c, _, hc⟩ := (associated_dotLinearForm_iff
      (cfg.ne_zero_of_mem_posRoots (cfg.reducedPosRoots_subset_posRoots hα))
      (cfg.ne_zero_of_mem_posRoots (cfg.reducedPosRoots_subset_posRoots hβ))).mp hassoc
    exact cfg.not_collinear_of_mem_reducedPosRoots hα hβ hne c hc
  suffices hassoc : Associated cfg.topHomogeneous
      (∏ α ∈ cfg.reducedPosRoots,
        (MvPolynomial.dotLinearForm α) ^ (cfg.mult α + cfg.mult ((2 : ℂ) • α))) from
    hassoc.dvd.trans hprod_dvd
  let s₂ := cfg.reducedPosRoots.filter fun α ↦ (2 : ℂ) • α ∈ cfg.posRoots
  have hpart : cfg.posRoots = cfg.reducedPosRoots ∪ s₂.image (fun α ↦ (2 : ℂ) • α) := by
    ext γ
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, s₂]
    rw [cfg.mem_posRoots_iff_reduced]
    constructor
    · rintro (h | ⟨α, hα, rfl, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨α, ⟨hα, h2⟩, rfl⟩
    · rintro (h | ⟨α, ⟨hα, h2⟩, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨α, hα, rfl, h2⟩
  have hdisj : Disjoint cfg.reducedPosRoots (s₂.image (fun α ↦ (2 : ℂ) • α)) := by
    rw [Finset.disjoint_left]
    intro γ hγ himg
    rw [Finset.mem_image] at himg
    obtain ⟨α, hαs, rfl⟩ := himg
    have hαp : α ∈ cfg.posRoots := cfg.reducedPosRoots_subset_posRoots (Finset.mem_filter.mp hαs).1
    have hhalf : (1 / 2 : ℂ) • ((2 : ℂ) • α) ∈ cfg.posRoots := by
      simpa [smul_smul] using hαp
    exact (cfg.mem_reducedPosRoots_iff_posRoots.mp hγ).2 hhalf
  have hinj : Set.InjOn (fun α : Fin n → ℂ ↦ (2 : ℂ) • α) s₂ := fun α₁ _ α₂ _ heq ↦ by
    ext i
    have hi := congrFun heq i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    exact mul_left_cancel₀ two_ne_zero hi
  rw [topHomogeneous_def, hpart, Finset.prod_union hdisj, Finset.prod_image hinj]
  have hs₂_sub : s₂ ⊆ cfg.reducedPosRoots :=
    Finset.filter_subset (fun α ↦ (2 : ℂ) • α ∈ cfg.posRoots) cfg.reducedPosRoots
  have hprod2 :
      (∏ x ∈ s₂, MvPolynomial.dotLinearForm ((2 : ℂ) • x) ^ cfg.mult ((2 : ℂ) • x)) =
        ∏ x ∈ cfg.reducedPosRoots,
          MvPolynomial.dotLinearForm ((2 : ℂ) • x) ^ cfg.mult ((2 : ℂ) • x) := by
    refine Finset.prod_subset hs₂_sub fun α hα hnot ↦ ?_
    rw [Finset.mem_filter] at hnot
    push Not at hnot
    have hm0 : cfg.mult ((2 : ℂ) • α) = 0 := by
      by_contra hne
      exact hnot hα (cfg.two_smul_mem_posRoots_of_mult_ne_zero
        (cfg.reducedPosRoots_subset_posRoots hα) hne)
    simp [hm0]
  rw [hprod2, ← Finset.prod_mul_distrib]
  refine Associated.prod _ _ _ fun α _ ↦ ?_
  rw [pow_add]
  refine Associated.mul_left _ ?_
  have h2 : Associated (MvPolynomial.dotLinearForm ((2 : ℂ) • α))
      (MvPolynomial.dotLinearForm α) := by
    refine ⟨Units.map MvPolynomial.C.toMonoidHom (Units.mk0 (2⁻¹ : ℂ) (by norm_num)), ?_⟩
    change MvPolynomial.dotLinearForm ((2 : ℂ) • α) * MvPolynomial.C (2⁻¹ : ℂ) =
      MvPolynomial.dotLinearForm α
    rw [MvPolynomial.dotLinearForm_smul, MvPolynomial.smul_eq_C_mul, mul_right_comm,
      ← map_mul]
    norm_num
  rcases h2 with ⟨u, hu⟩
  refine ⟨u ^ cfg.mult ((2 : ℂ) • α), ?_⟩
  rw [Units.val_pow_eq_pow_val, ← mul_pow, hu]

/-- Coupling constant
$g_\gamma = m_\gamma (m_\gamma + 2m_{2\gamma} + 1) \langle \gamma, \gamma \rangle$. -/
def couplingConst (γ : Fin n → ℂ) : ℂ :=
  (cfg.mult γ : ℂ) * ((cfg.mult γ + 2 * cfg.mult ((2 : ℂ) • γ) + 1 : ℕ) : ℂ) * bilinPair γ γ

theorem couplingConst_def (γ : Fin n → ℂ) :
    cfg.couplingConst γ =
      (cfg.mult γ : ℂ) * ((cfg.mult γ + 2 * cfg.mult ((2 : ℂ) • γ) + 1 : ℕ) : ℂ) *
        bilinPair γ γ := rfl

/-- Regular CMS domain $U_{\mathrm{reg}} = \{x \in \mathbb{C}^n : \forall \gamma \in R_+,\;
\sinh\langle \gamma, x \rangle \neq 0\}$ away from the singular root hyperplanes. -/
def regularLocus : Set (Fin n → ℂ) :=
  {x : Fin n → ℂ | ∀ γ ∈ cfg.posRoots, Complex.sinh (bilinPair γ x) ≠ 0}

@[simp, grind =]
theorem mem_regularLocus {x : Fin n → ℂ} :
    x ∈ cfg.regularLocus ↔ ∀ γ ∈ cfg.posRoots, Complex.sinh (bilinPair γ x) ≠ 0 := Iff.rfl

/-- The regular CMS domain `regularLocus` is open in `Fin n → ℂ`. -/
theorem isOpen_regularLocus : IsOpen cfg.regularLocus := by
  have heq : cfg.regularLocus =
      ⋂ γ ∈ cfg.posRoots, {x : Fin n → ℂ | Complex.sinh (bilinPair γ x) ≠ 0} := by
    ext x; simp [regularLocus]
  rw [heq]
  refine isOpen_biInter_finset fun γ _ ↦ isOpen_ne_fun ?_ continuous_const
  exact Complex.continuous_sinh.comp
    (continuous_iff_continuousAt.mpr fun y ↦
      (analyticOnNhd_bilinPair_right γ y (mem_univ y)).continuousAt)

end RootConfig

/-- General hyperplane quasi-invariance predicate: `f(z + s • α) = f(z - s • α)` whenever
`bilinPair α z = 0`, for all `α ∈ S` and `s ∈ A α`. -/
def IsQuasiInvariant {n : ℕ} (S : Finset (Fin n → ℂ)) (A : (Fin n → ℂ) → Finset ℕ)
    (f : (Fin n → ℂ) → ℂ) : Prop :=
  ∀ α ∈ S, ∀ s ∈ A α, ∀ z : Fin n → ℂ,
    bilinPair α z = 0 → f (z + (s : ℂ) • α) = f (z - (s : ℂ) • α)

theorem isQuasiInvariant_iff {n : ℕ} (S : Finset (Fin n → ℂ)) (A : (Fin n → ℂ) → Finset ℕ)
    (f : (Fin n → ℂ) → ℂ) :
    IsQuasiInvariant S A f ↔
      ∀ α ∈ S, ∀ s ∈ A α, ∀ z : Fin n → ℂ,
        bilinPair α z = 0 → f (z + (s : ℂ) • α) = f (z - (s : ℂ) • α) := Iff.rfl

/-- The subring $\mathcal{R} \subseteq \mathbb{C}[z_1, \dots, z_n]$ of quasi-invariant polynomials
associated to `cfg : RootConfig n`. -/
def quasiInvariantPolySubring {n : ℕ} (cfg : RootConfig n) : Subring (MvPolynomial (Fin n) ℂ) where
  carrier :=
    {p | IsQuasiInvariant cfg.reducedPosRoots cfg.axiomShifts (fun z ↦ MvPolynomial.eval z p)}
  mul_mem' {p q} hp hq α hα s hs z hz := by
    simp only [map_mul]
    exact congrArg₂ (· * ·) (hp α hα s hs z hz) (hq α hα s hs z hz)
  one_mem' _ _ _ _ _ _ := by simp
  add_mem' {p q} hp hq α hα s hs z hz := by
    simp only [map_add]
    exact congrArg₂ (· + ·) (hp α hα s hs z hz) (hq α hα s hs z hz)
  zero_mem' _ _ _ _ _ _ := by simp
  neg_mem' {p} hp α hα s hs z hz := by
    simp only [map_neg]
    exact congrArg Neg.neg (hp α hα s hs z hz)

@[simp, grind =]
theorem mem_quasiInvariantPolySubring {n : ℕ} {cfg : RootConfig n}
    {p : MvPolynomial (Fin n) ℂ} :
    p ∈ quasiInvariantPolySubring cfg ↔
      IsQuasiInvariant cfg.reducedPosRoots cfg.axiomShifts (fun z ↦ MvPolynomial.eval z p) :=
  Iff.rfl

/-- The quadratic polynomial $z^2 = \sum_{i=1}^n z_i^2$ (`MvPolynomial.normSq (Fin n) ℂ`) belongs
to the quasi-invariant polynomial ring $\mathcal{R}$ for every configuration `cfg`. -/
theorem normSq_mem_quasiInvariantPolySubring {n : ℕ} (cfg : RootConfig n) :
    MvPolynomial.normSq (Fin n) ℂ ∈ quasiInvariantPolySubring cfg := by
  intro α _ s _ z hz
  dsimp only
  rw [eval_normSq_eq_bilinPair, eval_normSq_eq_bilinPair]
  simp only [bilinPair_add_left, bilinPair_add_right, bilinPair_sub_left, bilinPair_sub_right,
    bilinPair_smul_left, bilinPair_smul_right]
  rw [bilinPair_comm z α, hz]
  ring

/-- The subring $\mathcal{R}^a$ of entire complex-analytic functions `p : (Fin n → ℂ) → ℂ`
satisfying the quasi-invariance conditions specified by `(S, A)`. -/
def quasiInvariantAnalyticSubring {n : ℕ} (S : Finset (Fin n → ℂ))
    (A : (Fin n → ℂ) → Finset ℕ) : Subring ((Fin n → ℂ) → ℂ) where
  carrier := {p | AnalyticOnNhd ℂ p univ ∧ IsQuasiInvariant S A p}
  mul_mem' {p q} hp hq := ⟨hp.1.mul hq.1, fun α hα s hs z hz ↦ by
    simp only [Pi.mul_apply]; rw [hp.2 α hα s hs z hz, hq.2 α hα s hs z hz]⟩
  one_mem' := ⟨fun _ _ ↦ analyticAt_const, fun _ _ _ _ _ _ ↦ rfl⟩
  add_mem' {p q} hp hq := ⟨hp.1.add hq.1, fun α hα s hs z hz ↦ by
    simp only [Pi.add_apply]; rw [hp.2 α hα s hs z hz, hq.2 α hα s hs z hz]⟩
  zero_mem' := ⟨fun _ _ ↦ analyticAt_const, fun _ _ _ _ _ _ ↦ rfl⟩
  neg_mem' {p} hp := ⟨hp.1.neg, fun α hα s hs z hz ↦ by
    simp only [Pi.neg_apply]; rw [hp.2 α hα s hs z hz]⟩

@[simp, grind =]
theorem mem_quasiInvariantAnalyticSubring {n : ℕ} {S : Finset (Fin n → ℂ)}
    {A : (Fin n → ℂ) → Finset ℕ} {p : (Fin n → ℂ) → ℂ} :
    p ∈ quasiInvariantAnalyticSubring S A ↔
      AnalyticOnNhd ℂ p univ ∧ IsQuasiInvariant S A p := Iff.rfl

/-- Modified Baker–Akhiezer function predicate at a fixed point `x ∈ ℂⁿ`:
`ψ(z) = P(z) exp⟨z, x⟩` for a polynomial `P` in `z` of total degree `≤ ∑_{γ ∈ R_+} m_γ` whose
degree-`N` homogeneous component is `∏_{γ ∈ R_+} ⟨γ, z⟩^{m_γ}`, satisfying the quasi-invariance
conditions `ψ(z + s • α) = ψ(z - s • α)` at `⟨α, z⟩ = 0` for all `α ∈ R^r_+` and
`s ∈ A_α`. -/
def IsBakerAkhiezerAt {n : ℕ} (cfg : RootConfig n) (x : Fin n → ℂ)
    (ψ : (Fin n → ℂ) → ℂ) : Prop :=
  (∃ P : MvPolynomial (Fin n) ℂ,
    P.totalDegree ≤ cfg.degSum ∧
    P.homogeneousComponent cfg.degSum = cfg.topHomogeneous ∧
    ∀ z : Fin n → ℂ, ψ z = MvPolynomial.eval z P * Complex.exp (bilinPair z x)) ∧
  IsQuasiInvariant cfg.reducedPosRoots cfg.axiomShifts ψ

theorem isBakerAkhiezerAt_iff {n : ℕ} (cfg : RootConfig n) (x : Fin n → ℂ)
    (ψ : (Fin n → ℂ) → ℂ) :
    IsBakerAkhiezerAt cfg x ψ ↔
      (∃ P : MvPolynomial (Fin n) ℂ,
        P.totalDegree ≤ cfg.degSum ∧
        P.homogeneousComponent cfg.degSum = cfg.topHomogeneous ∧
        ∀ z : Fin n → ℂ, ψ z = MvPolynomial.eval z P * Complex.exp (bilinPair z x)) ∧
      IsQuasiInvariant cfg.reducedPosRoots cfg.axiomShifts ψ := Iff.rfl

/-- Modified multi-dimensional Baker–Akhiezer function `ψ(z, x)` for `(R, m)` on the regular
Calogero–Moser–Sutherland domain `cfg.regularLocus`. -/
def IsBakerAkhiezer {n : ℕ} (cfg : RootConfig n)
    (ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ) : Prop :=
  ∀ x ∈ cfg.regularLocus, IsBakerAkhiezerAt cfg x (fun z ↦ ψ z x)

theorem isBakerAkhiezer_iff {n : ℕ} (cfg : RootConfig n)
    (ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ) :
    IsBakerAkhiezer cfg ψ ↔
      ∀ x ∈ cfg.regularLocus, IsBakerAkhiezerAt cfg x (fun z ↦ ψ z x) := Iff.rfl

end RootConfigurations

end Papers.arxiv_2204_03677
