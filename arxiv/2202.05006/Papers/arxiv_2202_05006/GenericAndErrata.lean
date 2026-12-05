module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Hörnedal, Nicoletta Carabba,
   Apollonas S. Matsoukas-Roubeas, Adolfo del Campo, "Ultimate Speed Limits to the Growth of
   Operator Complexity", arXiv:2202.05006 (v1), https://arxiv.org/abs/2202.05006, DOI:
   https://doi.org/10.1038/s42005-022-00985-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05006.ComplexityAlgebra
public import Papers.arxiv_2202_05006.DispersionBound
public import Papers.arxiv_2202_05006.Equivalence
public import Papers.arxiv_2202_05006.Geometry
public import Papers.arxiv_2202_05006.KrylovDefs
public import Papers.arxiv_2202_05006.KrylovInfDefs
public import Papers.arxiv_2202_05006.ModelsFin
public import Papers.arxiv_2202_05006.ModelsInf

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Thermal Gibbs Inner Product, Generic Systems, and Case-1 Errata Witnesses

Formalization of:
1. Thermal Gibbs inner product (`KCbound.tex:304–310`) and symmetry/orthogonality of
   `liouvillianMap`.
2. Generic-system Taylor expansion of `krylovComplexityFin` through order 6 (`KCbound.tex:384–389`),
   third-order dispersion-bound saturation (`dispersion_gap_vanishes_through_order_five`), the
   $b_3$ obstruction, and the repaired deviation time `repairedDeviationTime`.
3. Explicit zero-`sorry`, standard-Lean-axioms counterexamples and sharp repairs for all 11
   Case-1 source discrepancies in `KCbound.tex` (`L376`, `L385/L388`, `L487`, `L506/L531`,
   `L521/L523`, `L541`, `L815`, `L824`, `L863`, `L896`, and `L921/L928`).
-/

noncomputable section

open Filter
open scoped ComplexConjugate InnerProductSpace LinearPMap Matrix

namespace Papers.arxiv_2202_05006

public section

/-! ### 1. Thermal Gibbs Inner Product (`KCbound.tex:304–310`) -/

/-- Thermal Gibbs inner product
$\langle A | B \rangle_\beta = Z_\beta^{-1} \mathrm{Tr}(e^{-\beta H / 2} A^\dagger
e^{-\beta H / 2} B)$ with $Z_\beta = \mathrm{Tr}(e^{-\beta H})$ (`KCbound.tex:304–310`). -/
def gibbsInner {N : Type*} [Fintype N] [DecidableEq N]
    (H : Matrix N N ℂ) (β : ℝ) (A B : Matrix N N ℂ) : ℂ :=
  (NormedSpace.exp ((-β) • H)).trace⁻¹ *
    (NormedSpace.exp ((-(β / 2)) • H) * Aᴴ * NormedSpace.exp ((-(β / 2)) • H) * B).trace

lemma gibbsInner_def {N : Type*} [Fintype N] [DecidableEq N]
    (H : Matrix N N ℂ) (β : ℝ) (A B : Matrix N N ℂ) :
    gibbsInner H β A B =
      (NormedSpace.exp ((-β) • H)).trace⁻¹ *
        (NormedSpace.exp ((-(β / 2)) • H) * Aᴴ *
          NormedSpace.exp ((-(β / 2)) • H) * B).trace := by
  unfold gibbsInner
  rfl

@[simp]
lemma gibbsInner_apply {N : Type*} [Fintype N] [DecidableEq N]
    (H : Matrix N N ℂ) (β : ℝ) (A B : Matrix N N ℂ) :
    gibbsInner H β A B =
      (NormedSpace.exp ((-β) • H)).trace⁻¹ *
        (NormedSpace.exp ((-(β / 2)) • H) * Aᴴ *
          NormedSpace.exp ((-(β / 2)) • H) * B).trace := by
  unfold gibbsInner
  rfl

/-- Thermal expectation form of `gibbsInner` (`KCbound.tex:304`):
$\langle A | B \rangle_\beta = \langle e^{\beta H / 2} A^\dagger
e^{-\beta H / 2} B \rangle_\beta$. -/
theorem gibbsInner_eq_thermal_expect {N : Type*} [Fintype N] [DecidableEq N]
    (H : Matrix N N ℂ) (β : ℝ) (A B : Matrix N N ℂ) :
    gibbsInner H β A B =
      (NormedSpace.exp ((-β) • H)).trace⁻¹ *
        (NormedSpace.exp ((-β) • H) *
          (NormedSpace.exp ((β / 2) • H) * Aᴴ *
            NormedSpace.exp ((-(β / 2)) • H) * B)).trace := by
  have hcomm : Commute ((-β) • H) ((β / 2) • H) :=
    ((Commute.refl H).smul_left (-β)).smul_right (β / 2)
  have hexp : NormedSpace.exp ((-β) • H) * NormedSpace.exp ((β / 2) • H) =
      NormedSpace.exp ((-(β / 2)) • H) := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
    congr 2
    ring
  rw [gibbsInner_apply, ← hexp]
  simp only [Matrix.mul_assoc]

/-- Infinite-temperature ($\beta = 0$) specialization: `gibbsInner` reduces to the normalized
Hilbert–Schmidt inner product $N^{-1}\mathrm{Tr}(A^\dagger B)$ (`KCbound.tex:310`). -/
theorem gibbsInner_zero {N : Type*} [Fintype N] [DecidableEq N]
    (H A B : Matrix N N ℂ) :
    gibbsInner H 0 A B = ((Fintype.card N : ℂ))⁻¹ * traceInner A B := by
  simp only [gibbsInner_apply, neg_zero, zero_smul, zero_div, NormedSpace.exp_zero,
    Matrix.one_mul, Matrix.mul_one, Matrix.trace_one, traceInner_apply]

/-- Property (1) (`KCbound.tex:307`): for Hermitian $H$, $\mathcal{L} = [H, \cdot]$ is
symmetric with respect to `gibbsInner H β`. -/
theorem gibbsInner_liouvillianMap {N : Type*} [Fintype N] [DecidableEq N]
    {H : Matrix N N ℂ} (hH : H.IsHermitian) (β : ℝ) (A B : Matrix N N ℂ) :
    gibbsInner H β A (liouvillianMap H B) = gibbsInner H β (liouvillianMap H A) B := by
  let E : Matrix N N ℂ := NormedSpace.exp ((-(β / 2)) • H)
  have hcomm : H * E = E * H :=
    (((Commute.refl H).smul_right (-(β / 2))).exp_right).eq
  rw [gibbsInner_apply, gibbsInner_apply]
  congr 1
  simp only [liouvillianMap_apply, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hH.eq,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
  change (E * Aᴴ * E * (H * B)).trace - (E * Aᴴ * E * (B * H)).trace =
    (E * (Aᴴ * H) * E * B).trace - (E * (H * Aᴴ) * E * B).trace
  have h1 : (E * Aᴴ * E * (H * B)).trace = (E * (Aᴴ * H) * E * B).trace := by
    rw [Matrix.mul_assoc (E * Aᴴ) E (H * B), ← Matrix.mul_assoc E H B, ← hcomm,
      Matrix.mul_assoc H E B]
    simp only [Matrix.mul_assoc]
  have h2 : (E * Aᴴ * E * (B * H)).trace = (E * (H * Aᴴ) * E * B).trace := by
    rw [← Matrix.mul_assoc (E * Aᴴ * E) B H, Matrix.trace_mul_comm (E * Aᴴ * E * B) H,
      ← Matrix.mul_assoc H (E * Aᴴ * E) B, ← Matrix.mul_assoc H (E * Aᴴ) E,
      ← Matrix.mul_assoc H E Aᴴ, hcomm]
    simp only [Matrix.mul_assoc]
  rw [h1, h2]

/-- Property (2) (`KCbound.tex:308`): for Hermitian $H$ and $A$,
$\langle A | \mathcal{L} A \rangle_\beta = 0$. -/
theorem gibbsInner_liouvillianMap_self {N : Type*} [Fintype N] [DecidableEq N]
    {H : Matrix N N ℂ} (hH : H.IsHermitian) (β : ℝ) {A : Matrix N N ℂ} (hA : A.IsHermitian) :
    gibbsInner H β A (liouvillianMap H A) = 0 := by
  let E : Matrix N N ℂ := NormedSpace.exp ((-(β / 2)) • H)
  have hcomm : E * H = H * E :=
    (((Commute.refl H).smul_right (-(β / 2))).exp_right).eq.symm
  have _ : Hᴴ = H := hH.eq
  rw [gibbsInner_apply, liouvillianMap_apply]
  change (NormedSpace.exp ((-β) • H)).trace⁻¹ *
    (E * Aᴴ * E * (H * A - A * H)).trace = 0
  rw [hA.eq, Matrix.mul_sub, Matrix.trace_sub]
  have hcyc : (E * A * E * (H * A)).trace = (E * A * E * (A * H)).trace := by
    calc (E * A * E * (H * A)).trace
        = (E * A * (E * H) * A).trace := by simp only [Matrix.mul_assoc]
      _ = ((E * A) * (H * E * A)).trace := by rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = ((H * E * A) * (E * A)).trace := Matrix.trace_mul_comm _ _
      _ = (H * (E * A * E * A)).trace := by simp only [Matrix.mul_assoc]
      _ = (E * A * E * A * H).trace := Matrix.trace_mul_comm _ _
      _ = (E * A * E * (A * H)).trace := by simp only [Matrix.mul_assoc]
  rw [hcyc, sub_self, mul_zero]

/-! ### 2. Generic-System 4th & 6th-Order Expansion and Saturation (`KCbound.tex:382–389`) -/

private def backExpC (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D)
    (T : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D) (t : ℝ) : ℂ :=
  ⟪ketFin D ⟨0, hD⟩, evolveFin D b (-t) (T (evolveFin D b t (ketFin D ⟨0, hD⟩)))⟫_ℂ

private lemma backExpC_eq_inner {D : ℕ} {b : ℕ → ℝ} {hD : 0 < D}
    (T : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D) (t : ℝ) :
    backExpC D b hD T t = ⟪krylovStateFin D b hD t, T (krylovStateFin D b hD t)⟫_ℂ := by
  rw [backExpC, krylovStateFin_def]
  have hunit := inner_evolveFin D b t (ketFin D ⟨0, hD⟩)
    (evolveFin D b (-t) (T (evolveFin D b t (ketFin D ⟨0, hD⟩))))
  have hmul : evolveFin D b t (evolveFin D b (-t) (T (evolveFin D b t (ketFin D ⟨0, hD⟩)))) =
      T (evolveFin D b t (ketFin D ⟨0, hD⟩)) := by
    have := congrArg (fun g : KrylovSpaceFin D →L[ℂ] KrylovSpaceFin D ↦
      g (T (evolveFin D b t (ketFin D ⟨0, hD⟩)))) (evolveFin_mul_neg D b t)
    simpa [mul_apply_eq_comp] using this
  rw [hmul] at hunit
  exact hunit.symm

private lemma adPow_succ_linearMap_loc {H : Type*} [AddCommGroup H] [Module ℂ H]
    (L T : H →ₗ[ℂ] H) (k : ℕ) :
    adPow L (k + 1) T = QuantumInformation.commutatorOp L (adPow L k T) := by
  rw [adPow_succ]
  ext x
  simp [QuantumInformation.commutatorOp_apply, mul_apply_eq_comp]

private lemma adPow_add_loc {V : Type*} [Ring V] (L : V) (m n : ℕ) (A : V) :
    adPow L (m + n) A = adPow L m (adPow L n A) := by
  induction m with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, adPow_succ, adPow_succ, ih]

private lemma adPow_commutator_self {H : Type*} [AddCommGroup H] [Module ℂ H]
    (L T : H →ₗ[ℂ] H) (m : ℕ) :
    adPow L m (QuantumInformation.commutatorOp L T) =
      QuantumInformation.commutatorOp L (adPow L m T) := by
  induction m with
  | zero => simp
  | succ k ih => rw [adPow_succ_linearMap_loc, ih, adPow_succ_linearMap_loc]

private lemma adPow_smul_right_loc {H : Type*} [AddCommGroup H] [Module ℂ H]
    (L T : H →ₗ[ℂ] H) (c : ℂ) (m : ℕ) :
    adPow L m (c • T) = c • adPow L m T := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [adPow_succ_linearMap_loc, ih, QuantumInformation.commutatorOp_smul_right,
      ← adPow_succ_linearMap_loc]

private lemma hasDerivAt_backExpC (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D)
    (T : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D) (t : ℝ) :
    HasDerivAt (backExpC D b hD T)
      (backExpC D b hD ((-Complex.I) •
        QuantumInformation.commutatorOp (liouvillianFin D b) T) t) t := by
  let ψ₀ := ketFin D ⟨0, hD⟩
  let resCLM : (KrylovSpaceFin D →L[ℂ] KrylovSpaceFin D) →L[ℝ]
      (KrylovSpaceFin D →L[ℝ] KrylovSpaceFin D) :=
    LinearMap.mkContinuous
      { toFun := ContinuousLinearMap.restrictScalars ℝ
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1
      fun f ↦ by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x ↦ f.le_opNorm x
  have he_neg : HasDerivAt (fun s : ℝ ↦ evolveFin D b (-s))
      (-(evolveFin D b (-t) * (Complex.I • (liouvillianFin D b).toContinuousLinearMap))) t := by
    simpa [Function.comp_def] using (hasDerivAt_evolveFin_clm D b (-t)).scomp t (hasDerivAt_neg t)
  have he_op : HasDerivAt (fun s : ℝ ↦ (evolveFin D b (-s)).restrictScalars ℝ)
      ((-(evolveFin D b (-t) *
        (Complex.I • (liouvillianFin D b).toContinuousLinearMap))).restrictScalars ℝ) t :=
    resCLM.hasFDerivAt.comp_hasDerivAt t he_neg
  have he_vec : HasDerivAt (fun s : ℝ ↦ T (evolveFin D b s ψ₀))
      (T (Complex.I • liouvillianFin D b (evolveFin D b t ψ₀))) t :=
    (T.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_evolveFin D b ψ₀ t)
  have hback : HasDerivAt (fun s : ℝ ↦ evolveFin D b (-s) (T (evolveFin D b s ψ₀)))
      ((-Complex.I) • evolveFin D b (-t)
        (QuantumInformation.commutatorOp (liouvillianFin D b) T (evolveFin D b t ψ₀))) t := by
    refine (he_op.clm_apply he_vec).congr_deriv ?_
    simp only [ContinuousLinearMap.coe_restrictScalars', neg_apply, mul_apply_eq_comp, smul_apply,
      LinearMap.coe_toContinuousLinearMap', map_smul, QuantumInformation.commutatorOp_apply,
      map_sub]
    rw [smul_sub, neg_smul, neg_smul, sub_neg_eq_add]
  have hd := (hasDerivAt_const t ψ₀).inner ℂ hback
  refine hd.congr_deriv ?_
  simp only [backExpC, ψ₀, inner_zero_left, add_zero, LinearMap.smul_apply, map_smul,
    inner_smul_right]

private lemma hasDerivAt_backExpC_re (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D)
    (T : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D) (t : ℝ) :
    HasDerivAt (fun s ↦ (backExpC D b hD T s).re)
      ((backExpC D b hD ((-Complex.I) •
        QuantumInformation.commutatorOp (liouvillianFin D b) T) t).re) t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_backExpC D b hD T t)

private lemma contDiff_backExpC_re (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) :
    ∀ (n : ℕ) (T : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D),
      ContDiff ℝ n (fun s ↦ (backExpC D b hD T s).re) := by
  intro n
  induction n with
  | zero =>
    intro T
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_backExpC_re D b hD T t).continuousAt)
  | succ k ih =>
    intro T
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = ((k : ℕ) : WithTop ℕ∞) + 1 by rfl,
      contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_backExpC_re D b hD T t).differentiableAt,
      fun htop ↦ absurd htop (by simp), ?_⟩
    have hder : deriv (fun s ↦ (backExpC D b hD T s).re) =
        fun s ↦ (backExpC D b hD ((-Complex.I) •
          QuantumInformation.commutatorOp (liouvillianFin D b) T) s).re :=
      funext fun s ↦ (hasDerivAt_backExpC_re D b hD T s).deriv
    rw [hder]
    exact ih _

private lemma iteratedDeriv_backExpC_re (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) :
    ∀ (m : ℕ) (T : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D) (t : ℝ),
      iteratedDeriv m (fun s ↦ (backExpC D b hD T s).re) t =
        ((-Complex.I) ^ m *
          backExpC D b hD (adPow (liouvillianFin D b) m T) t).re := by
  intro m
  induction m with
  | zero =>
    intro T t
    rw [iteratedDeriv_zero, pow_zero, one_mul, adPow_zero]
  | succ k ih =>
    intro T t
    rw [iteratedDeriv_succ']
    have hder : deriv (fun s ↦ (backExpC D b hD T s).re) =
        fun s ↦ (backExpC D b hD ((-Complex.I) •
          QuantumInformation.commutatorOp (liouvillianFin D b) T) s).re :=
      funext fun s ↦ (hasDerivAt_backExpC_re D b hD T s).deriv
    rw [hder, ih _ t, adPow_smul_right_loc, adPow_commutator_self, ← adPow_succ_linearMap_loc]
    simp only [backExpC, LinearMap.smul_apply, map_smul, inner_smul_right]
    congr 1
    rw [pow_succ']
    ring

private lemma iteratedDeriv_backExpC_re_zero (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (m : ℕ)
    (T : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D) :
    iteratedDeriv m (fun s ↦ (backExpC D b hD T s).re) 0 =
      ((-Complex.I) ^ m *
        ⟪ketFin D ⟨0, hD⟩, adPow (liouvillianFin D b) m T (ketFin D ⟨0, hD⟩)⟫_ℂ).re := by
  rw [iteratedDeriv_backExpC_re]
  simp [backExpC]

private lemma krylovComplexityFin_eq_backExpC_re (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) :
    krylovComplexityFin D b hD = fun s ↦ (backExpC D b hD (complexityOpFin D) s).re := by
  ext s
  rw [krylovComplexityFin_eq_expectationValue, QuantumInformation.expectationValue_apply,
    backExpC_eq_inner]

private lemma deriv_krylovComplexityFin_eq_backExpC_re (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) :
    deriv (krylovComplexityFin D b hD) =
      fun s ↦ (backExpC D b hD ((-Complex.I) •
        QuantumInformation.commutatorOp (liouvillianFin D b) (complexityOpFin D)) s).re := by
  ext s
  rw [krylovComplexityFin_eq_backExpC_re,
    (hasDerivAt_backExpC_re D b hD (complexityOpFin D) s).deriv]

private lemma iteratedDeriv_odd_of_even {f : ℝ → ℝ} (heven : ∀ t : ℝ, f (-t) = f t)
    {k : ℕ} (hk : Odd k) :
    iteratedDeriv k f 0 = 0 := by
  have hneg := iteratedDeriv_comp_neg k f 0
  have hfun : (fun x ↦ f (-x)) = f := funext heven
  rw [hfun, neg_zero, hk.neg_one_pow, neg_one_smul] at hneg
  linarith

private lemma inner_commutatorOp_liouvillianFin (D : ℕ) (b : ℕ → ℝ)
    (T : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D) (x y : KrylovSpaceFin D) :
    ⟪x, QuantumInformation.commutatorOp (liouvillianFin D b) T y⟫_ℂ =
      ⟪liouvillianFin D b x, T y⟫_ℂ - ⟪x, T (liouvillianFin D b y)⟫_ℂ := by
  rw [QuantumInformation.commutatorOp_apply, inner_sub_right,
    isSymmetric_liouvillianFin D b x (T y)]

private lemma inner_adPow_two_liouvillianFin (D : ℕ) (b : ℕ → ℝ)
    (T : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D) (x y : KrylovSpaceFin D) :
    ⟪x, adPow (liouvillianFin D b) 2 T y⟫_ℂ =
      ⟪liouvillianFin D b (liouvillianFin D b x), T y⟫_ℂ -
        2 * ⟪liouvillianFin D b x, T (liouvillianFin D b y)⟫_ℂ +
        ⟪x, T (liouvillianFin D b (liouvillianFin D b y))⟫_ℂ := by
  have h2 : adPow (liouvillianFin D b) 2 T =
      QuantumInformation.commutatorOp (liouvillianFin D b) (adPow (liouvillianFin D b) 1 T) :=
    adPow_succ_linearMap_loc (liouvillianFin D b) T 1
  have h1 : adPow (liouvillianFin D b) 1 T =
      QuantumInformation.commutatorOp (liouvillianFin D b) T := by
    simpa [adPow_zero] using adPow_succ_linearMap_loc (liouvillianFin D b) T 0
  rw [h2, inner_commutatorOp_liouvillianFin, h1, inner_commutatorOp_liouvillianFin,
    inner_commutatorOp_liouvillianFin]
  ring

private lemma inner_adPow_three_liouvillianFin (D : ℕ) (b : ℕ → ℝ)
    (T : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D) (x y : KrylovSpaceFin D) :
    ⟪x, adPow (liouvillianFin D b) 3 T y⟫_ℂ =
      ⟪liouvillianFin D b (liouvillianFin D b (liouvillianFin D b x)), T y⟫_ℂ -
        3 * ⟪liouvillianFin D b (liouvillianFin D b x), T (liouvillianFin D b y)⟫_ℂ +
        3 * ⟪liouvillianFin D b x, T (liouvillianFin D b (liouvillianFin D b y))⟫_ℂ -
        ⟪x, T (liouvillianFin D b (liouvillianFin D b (liouvillianFin D b y)))⟫_ℂ := by
  have h3 : adPow (liouvillianFin D b) 3 T =
      QuantumInformation.commutatorOp (liouvillianFin D b) (adPow (liouvillianFin D b) 2 T) :=
    adPow_succ_linearMap_loc (liouvillianFin D b) T 2
  rw [h3, inner_commutatorOp_liouvillianFin, inner_adPow_two_liouvillianFin,
    inner_adPow_two_liouvillianFin]
  ring

private lemma inner_adPow_four_liouvillianFin (D : ℕ) (b : ℕ → ℝ)
    (T : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D) (x y : KrylovSpaceFin D) :
    ⟪x, adPow (liouvillianFin D b) 4 T y⟫_ℂ =
      ⟪liouvillianFin D b (liouvillianFin D b (liouvillianFin D b (liouvillianFin D b x))),
        T y⟫_ℂ -
      4 * ⟪liouvillianFin D b (liouvillianFin D b (liouvillianFin D b x)),
        T (liouvillianFin D b y)⟫_ℂ +
      6 * ⟪liouvillianFin D b (liouvillianFin D b x),
        T (liouvillianFin D b (liouvillianFin D b y))⟫_ℂ -
      4 * ⟪liouvillianFin D b x,
        T (liouvillianFin D b (liouvillianFin D b (liouvillianFin D b y)))⟫_ℂ +
      ⟪x, T (liouvillianFin D b (liouvillianFin D b
        (liouvillianFin D b (liouvillianFin D b y))))⟫_ℂ := by
  have h4 : adPow (liouvillianFin D b) 4 T =
      QuantumInformation.commutatorOp (liouvillianFin D b) (adPow (liouvillianFin D b) 3 T) :=
    adPow_succ_linearMap_loc (liouvillianFin D b) T 3
  rw [h4, inner_commutatorOp_liouvillianFin, inner_adPow_three_liouvillianFin,
    inner_adPow_three_liouvillianFin]
  ring

private def k0 (D n : ℕ) : KrylovSpaceFin D :=
  if h : n < D then ketFin D ⟨n, h⟩ else 0

private lemma k0_zero {D : ℕ} (hD : 0 < D) : k0 D 0 = ketFin D ⟨0, hD⟩ :=
  dite_eq_left hD

private lemma b_smul_k0_eq {D : ℕ} {b : ℕ → ℝ} (hb : IsLanczosSeq (D : ℕ∞) b) (n : ℕ) :
    (b n : ℂ) • k0 D n = if h : n < D then (b n : ℂ) • ketFin D ⟨n, h⟩ else 0 := by
  by_cases h : n < D
  · simp [k0, h]
  · have hb0 : b n = 0 := hb.b_ge_dim (by exact_mod_cast Nat.le_of_not_lt h)
    simp [k0, h, hb0]

private lemma liouvillianFin_k0 {D : ℕ} {b : ℕ → ℝ} (hb : IsLanczosSeq (D : ℕ∞) b) (n : ℕ) :
    liouvillianFin D b (k0 D n) =
      (b (n + 1) : ℂ) • k0 D (n + 1) + (b n : ℂ) • k0 D (n - 1) := by
  by_cases hn : n < D
  · rw [k0, dite_eq_left hn, liouvillianFin_ketFin, b_smul_k0_eq hb (n + 1)]
    congr 1
    by_cases h0 : 0 < n
    · have hm : n - 1 < D := by omega
      simp [k0, h0, hm]
    · have hn0 : n = 0 := by omega
      subst hn0; simp [hb.b_zero]
  · rw [k0, dite_eq_right hn, map_zero]
    have h1 : b (n + 1) = 0 := hb.b_ge_dim (by exact_mod_cast (by omega : D ≤ n + 1))
    have h2 : b n = 0 := hb.b_ge_dim (by exact_mod_cast (by omega : D ≤ n))
    simp [h1, h2]

private lemma complexityOpFin_k0 (D n : ℕ) :
    complexityOpFin D (k0 D n) = (n : ℂ) • k0 D n := by
  by_cases h : n < D
  · simp [k0, h, complexityOpFin_ketFin]
  · simp [k0, h]

private lemma complexityOpFinSq_k0 (D n : ℕ) :
    (complexityOpFin D ∘ₗ complexityOpFin D) (k0 D n) = ((n : ℂ) ^ 2) • k0 D n := by
  rw [LinearMap.comp_apply, complexityOpFin_k0, map_smul, complexityOpFin_k0, smul_smul, sq]

private lemma adKFin_three_k0 {D : ℕ} {b : ℕ → ℝ} (hb : IsLanczosSeq (D : ℕ∞) b) (n : ℕ) :
    adKFin D b 3 (k0 D n) =
      ((2 * b (n + 1) * lanczosSecondDiff b n : ℝ) : ℂ) • k0 D (n + 1) +
        ((-2 * b n * lanczosSecondDiff b (n - 1) : ℝ) : ℂ) • k0 D (n - 1) := by
  by_cases hn : n < D
  · rw [k0, dite_eq_left hn, adKFin_three_ketFin hb ⟨n, hn⟩]
    congr 1
    · by_cases h1 : n + 1 < D
      · simp [k0, h1]
      · have hb0 : b (n + 1) = 0 := hb.b_ge_dim (by exact_mod_cast (by omega : D ≤ n + 1))
        simp [k0, h1, hb0]
    · by_cases h0 : 0 < n
      · have hm : n - 1 < D := by omega
        simp [k0, h0, hm]
      · have hn0 : n = 0 := by omega
        subst hn0; simp [hb.b_zero]
  · rw [k0, dite_eq_right hn, map_zero]
    have h1 : b (n + 1) = 0 := hb.b_ge_dim (by exact_mod_cast (by omega : D ≤ n + 1))
    have h2 : b n = 0 := hb.b_ge_dim (by exact_mod_cast (by omega : D ≤ n))
    simp [h1, h2]

private lemma b_mul_inner_k0 {D : ℕ} {b : ℕ → ℝ} (hb : IsLanczosSeq (D : ℕ∞) b) (m n : ℕ) :
    (b m : ℂ) * ⟪k0 D m, k0 D n⟫_ℂ = if m = n then (b m : ℂ) else 0 := by
  by_cases hm : m < D
  · by_cases hn : n < D
    · simp only [k0, hm, hn, ↓reduceDIte, inner_ketFin, Fin.ext_iff]
      split_ifs <;> simp [*]
    · have hne : m ≠ n := by omega
      simp [k0, hm, hn, hne]
  · have hbm : b m = 0 := hb.b_ge_dim (by exact_mod_cast (by omega : D ≤ m))
    simp [hbm]

private lemma inner_k0_zero_left {D : ℕ} (hD : 0 < D) (n : ℕ) :
    ⟪k0 D 0, k0 D n⟫_ℂ = if n = 0 then 1 else 0 := by
  by_cases hn : n < D
  · simp [k0, hD, hn, inner_ketFin, Fin.ext_iff, eq_comm]
  · have hne : n ≠ 0 := by omega
    simp [k0, hD, hn, hne]

private lemma inner_k0_zero_right {D : ℕ} (hD : 0 < D) (m : ℕ) :
    ⟪k0 D m, k0 D 0⟫_ℂ = if m = 0 then 1 else 0 := by
  by_cases hm : m < D
  · simp [k0, hD, hm, inner_ketFin, Fin.ext_iff]
  · have hne : m ≠ 0 := by omega
    simp [k0, hD, hm, hne]

private lemma liouvillianFin_ket0 {D : ℕ} {b : ℕ → ℝ} (hb : IsLanczosSeq (D : ℕ∞) b) :
    liouvillianFin D b (k0 D 0) = (b 1 : ℂ) • k0 D 1 := by
  rw [liouvillianFin_k0 hb 0, hb.b_zero]; simp

private lemma liouvillianFin_sq_ket0 {D : ℕ} {b : ℕ → ℝ} (hb : IsLanczosSeq (D : ℕ∞) b) :
    liouvillianFin D b (liouvillianFin D b (k0 D 0)) =
      ((b 1 * b 2 : ℝ) : ℂ) • k0 D 2 + ((b 1 ^ 2 : ℝ) : ℂ) • k0 D 0 := by
  rw [liouvillianFin_ket0 hb, map_smul, liouvillianFin_k0 hb 1, Nat.sub_self, smul_add,
    smul_smul, smul_smul]
  push_cast; ring_nf

private lemma liouvillianFin_cube_ket0 {D : ℕ} {b : ℕ → ℝ} (hb : IsLanczosSeq (D : ℕ∞) b) :
    liouvillianFin D b (liouvillianFin D b (liouvillianFin D b (k0 D 0))) =
      ((b 1 * b 2 * b 3 : ℝ) : ℂ) • k0 D 3 +
        ((b 1 * (b 1 ^ 2 + b 2 ^ 2) : ℝ) : ℂ) • k0 D 1 := by
  rw [liouvillianFin_sq_ket0 hb, map_add, map_smul, map_smul, liouvillianFin_k0 hb 2,
    liouvillianFin_ket0 hb]
  simp only [show (2 : ℕ) - 1 = 1 by rfl, smul_add, smul_smul]
  push_cast
  rw [show ((b 1 : ℂ) * (b 2 : ℂ) * (b 3 : ℂ)) • k0 D 3 +
        ((b 1 : ℂ) * (b 2 : ℂ) * (b 2 : ℂ)) • k0 D 1 +
        ((b 1 : ℂ) ^ 2 * (b 1 : ℂ)) • k0 D 1 =
      ((b 1 : ℂ) * (b 2 : ℂ) * (b 3 : ℂ)) • k0 D 3 +
        ((b 1 : ℂ) * ((b 1 : ℂ) ^ 2 + (b 2 : ℂ) ^ 2)) • k0 D 1 by
    rw [add_assoc, ← add_smul]; congr 2; ring]

private lemma inner_L_sq_ket0 {D : ℕ} {b : ℕ → ℝ} (hb : IsLanczosSeq (D : ℕ∞) b) (hD : 0 < D) :
    ⟪liouvillianFin D b (liouvillianFin D b (k0 D 0)),
        liouvillianFin D b (liouvillianFin D b (k0 D 0))⟫_ℂ =
      ((b 1 ^ 2 * b 2 ^ 2 + b 1 ^ 4 : ℝ) : ℂ) := by
  rw [liouvillianFin_sq_ket0 hb]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, inner_k0_zero_left hD, inner_k0_zero_right hD, ↓reduceIte,
    show (2 : ℕ) ≠ 0 by omega, mul_one, mul_zero, add_zero, zero_add]
  have h22 : (b 2 : ℂ) * ⟪k0 D 2, k0 D 2⟫_ℂ = (b 2 : ℂ) := by
    rw [b_mul_inner_k0 hb 2 2, ite_eq_left rfl]
  calc ((b 1 * b 2 : ℝ) : ℂ) * (((b 1 * b 2 : ℝ) : ℂ) * ⟪k0 D 2, k0 D 2⟫_ℂ) +
        ((b 1 ^ 2 : ℝ) : ℂ) * ((b 1 ^ 2 : ℝ) : ℂ)
      = ((b 1 : ℂ) ^ 2 * (b 2 : ℂ)) * ((b 2 : ℂ) * ⟪k0 D 2, k0 D 2⟫_ℂ) +
          ((b 1 : ℂ) ^ 4) := by push_cast; ring
    _ = ((b 1 ^ 2 * b 2 ^ 2 + b 1 ^ 4 : ℝ) : ℂ) := by rw [h22]; push_cast; ring

private lemma inner_L_sq_K_L_sq_ket0 {D : ℕ} {b : ℕ → ℝ} (hb : IsLanczosSeq (D : ℕ∞) b)
    (hD : 0 < D) :
    ⟪liouvillianFin D b (liouvillianFin D b (k0 D 0)),
        complexityOpFin D (liouvillianFin D b (liouvillianFin D b (k0 D 0)))⟫_ℂ =
      ((2 * b 1 ^ 2 * b 2 ^ 2 : ℝ) : ℂ) := by
  rw [liouvillianFin_sq_ket0 hb]
  simp only [map_add, map_smul, complexityOpFin_k0, Nat.cast_ofNat, Nat.cast_zero, zero_smul,
    smul_zero, add_zero, inner_add_left, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_k0_zero_left hD, show (2 : ℕ) ≠ 0 by omega, ↓reduceIte, mul_zero, add_zero]
  have h22 : (b 2 : ℂ) * ⟪k0 D 2, k0 D 2⟫_ℂ = (b 2 : ℂ) := by
    rw [b_mul_inner_k0 hb 2 2, ite_eq_left rfl]
  calc ((b 1 * b 2 : ℝ) : ℂ) * (2 * (((b 1 * b 2 : ℝ) : ℂ) * ⟪k0 D 2, k0 D 2⟫_ℂ))
      = 2 * ((b 1 : ℂ) ^ 2 * (b 2 : ℂ)) * ((b 2 : ℂ) * ⟪k0 D 2, k0 D 2⟫_ℂ) := by
        push_cast; ring
    _ = ((2 * b 1 ^ 2 * b 2 ^ 2 : ℝ) : ℂ) := by rw [h22]; push_cast; ring

private lemma inner_L_sq_KSq_L_sq_ket0 {D : ℕ} {b : ℕ → ℝ} (hb : IsLanczosSeq (D : ℕ∞) b)
    (hD : 0 < D) :
    ⟪liouvillianFin D b (liouvillianFin D b (k0 D 0)),
        (complexityOpFin D ∘ₗ complexityOpFin D)
          (liouvillianFin D b (liouvillianFin D b (k0 D 0)))⟫_ℂ =
      ((4 * b 1 ^ 2 * b 2 ^ 2 : ℝ) : ℂ) := by
  rw [liouvillianFin_sq_ket0 hb]
  simp only [map_add, map_smul, complexityOpFinSq_k0, Nat.cast_ofNat, Nat.cast_zero,
    ne_eq, not_false_eq_true, zero_pow, zero_smul, smul_zero, add_zero,
    inner_add_left, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_k0_zero_left hD, show (2 : ℕ) ≠ 0 by omega, ↓reduceIte, mul_zero, add_zero]
  have h22 : (b 2 : ℂ) * ⟪k0 D 2, k0 D 2⟫_ℂ = (b 2 : ℂ) := by
    rw [b_mul_inner_k0 hb 2 2, ite_eq_left rfl]
  calc ((b 1 * b 2 : ℝ) : ℂ) * ((2 : ℂ) ^ 2 * (((b 1 * b 2 : ℝ) : ℂ) * ⟪k0 D 2, k0 D 2⟫_ℂ))
      = 4 * ((b 1 : ℂ) ^ 2 * (b 2 : ℂ)) * ((b 2 : ℂ) * ⟪k0 D 2, k0 D 2⟫_ℂ) := by
        push_cast; ring
    _ = ((4 * b 1 ^ 2 * b 2 ^ 2 : ℝ) : ℂ) := by rw [h22]; push_cast; ring

private lemma inner_L_ket0_self {D : ℕ} {b : ℕ → ℝ} (hb : IsLanczosSeq (D : ℕ∞) b) :
    ⟪liouvillianFin D b (k0 D 0), liouvillianFin D b (k0 D 0)⟫_ℂ = ((b 1 ^ 2 : ℝ) : ℂ) := by
  rw [liouvillianFin_ket0 hb, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    show (b 1 : ℂ) * (b 1 : ℂ) * ⟪k0 D 1, k0 D 1⟫_ℂ =
      (b 1 : ℂ) * ((b 1 : ℂ) * ⟪k0 D 1, k0 D 1⟫_ℂ) by ring,
    b_mul_inner_k0 hb 1 1, ite_eq_left rfl]
  push_cast; ring

/-- Zeroth derivative of `krylovComplexityFin` at $t = 0$: $K(0) = 0$. -/
theorem iteratedDeriv_zero_krylovComplexityFin {D : ℕ} (b : ℕ → ℝ) (hD : 0 < D) :
    iteratedDeriv 0 (krylovComplexityFin D b hD) 0 = 0 := by
  simp [iteratedDeriv_zero]

/-- First derivative of `krylovComplexityFin` at $t = 0$: $K'(0) = 0$. -/
theorem iteratedDeriv_one_krylovComplexityFin {D : ℕ} (b : ℕ → ℝ) (hD : 0 < D) :
    iteratedDeriv 1 (krylovComplexityFin D b hD) 0 = 0 :=
  iteratedDeriv_odd_of_even (fun t ↦ krylovComplexityFin_neg D b hD t) odd_one

/-- Second derivative of `krylovComplexityFin` at $t = 0$: $K''(0) = 2 b_1^2$. -/
theorem iteratedDeriv_two_krylovComplexityFin {D : ℕ} {b : ℕ → ℝ} (hb : IsLanczosSeq (D : ℕ∞) b)
    (hD : 0 < D) :
    iteratedDeriv 2 (krylovComplexityFin D b hD) 0 = 2 * b 1 ^ 2 := by
  rw [krylovComplexityFin_eq_backExpC_re, iteratedDeriv_backExpC_re_zero,
    ← k0_zero hD, inner_adPow_two_liouvillianFin]
  have hK0 : complexityOpFin D (k0 D 0) = 0 := by rw [complexityOpFin_k0]; simp
  have hKL1 : complexityOpFin D (liouvillianFin D b (k0 D 0)) = liouvillianFin D b (k0 D 0) := by
    rw [liouvillianFin_ket0 hb, map_smul, complexityOpFin_k0, Nat.cast_one, one_smul]
  rw [hK0, inner_zero_right, zero_sub,
    ← isSymmetric_complexityOpFin D (k0 D 0) (liouvillianFin D b (liouvillianFin D b (k0 D 0))),
    hK0, inner_zero_left, add_zero, hKL1, inner_L_ket0_self hb]
  rw [show (-Complex.I) ^ 2 = (-1 : ℂ) by rw [neg_sq, Complex.I_sq]]
  simp [sq]

/-- Third derivative of `krylovComplexityFin` at $t = 0$: $K^{(3)}(0) = 0$. -/
theorem iteratedDeriv_three_krylovComplexityFin {D : ℕ} (b : ℕ → ℝ) (hD : 0 < D) :
    iteratedDeriv 3 (krylovComplexityFin D b hD) 0 = 0 :=
  iteratedDeriv_odd_of_even (fun t ↦ krylovComplexityFin_neg D b hD t) (by decide : Odd 3)

/-- Fourth derivative of `krylovComplexityFin` at $t = 0$ (`KCbound.tex:385`, repaired):
$K^{(4)}(0) = 4 b_1^2 (b_2^2 - 2 b_1^2)$ (so $[t^4] K = \frac{1}{6} b_1^2 (b_2^2 - 2 b_1^2)$). -/
theorem iteratedDeriv_four_krylovComplexityFin {D : ℕ} {b : ℕ → ℝ} (hb : IsLanczosSeq (D : ℕ∞) b)
    (hD : 0 < D) :
    iteratedDeriv 4 (krylovComplexityFin D b hD) 0 = 4 * b 1 ^ 2 * (b 2 ^ 2 - 2 * b 1 ^ 2) := by
  rw [krylovComplexityFin_eq_backExpC_re, iteratedDeriv_backExpC_re_zero,
    ← k0_zero hD, inner_adPow_four_liouvillianFin]
  have hK0 : complexityOpFin D (k0 D 0) = 0 := by rw [complexityOpFin_k0]; simp
  have hKL1 : complexityOpFin D (liouvillianFin D b (k0 D 0)) = liouvillianFin D b (k0 D 0) := by
    rw [liouvillianFin_ket0 hb, map_smul, complexityOpFin_k0, Nat.cast_one, one_smul]
  have hL31 : ⟪liouvillianFin D b (liouvillianFin D b (liouvillianFin D b (k0 D 0))),
      liouvillianFin D b (k0 D 0)⟫_ℂ = ((b 1 ^ 2 * b 2 ^ 2 + b 1 ^ 4 : ℝ) : ℂ) := by
    rw [isSymmetric_liouvillianFin D b, inner_L_sq_ket0 hb hD]
  have h13 : ⟪liouvillianFin D b (k0 D 0),
      complexityOpFin D (liouvillianFin D b (liouvillianFin D b (liouvillianFin D b (k0 D 0))))⟫_ℂ =
      ((b 1 ^ 2 * b 2 ^ 2 + b 1 ^ 4 : ℝ) : ℂ) := by
    rw [← isSymmetric_complexityOpFin D, hKL1, ← isSymmetric_liouvillianFin D b,
      inner_L_sq_ket0 hb hD]
  rw [hK0, inner_zero_right, zero_sub, hKL1, hL31, inner_L_sq_K_L_sq_ket0 hb hD, h13,
    ← isSymmetric_complexityOpFin D (k0 D 0), hK0, inner_zero_left, add_zero]
  rw [show (-Complex.I) ^ 4 = (1 : ℂ) by
    calc (-Complex.I) ^ 4 = ((-Complex.I) ^ 2) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by rw [neg_sq, Complex.I_sq]
      _ = 1 := by norm_num]
  simp only [one_mul, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- Fifth derivative of `krylovComplexityFin` at $t = 0$: $K^{(5)}(0) = 0$. -/
theorem iteratedDeriv_five_krylovComplexityFin {D : ℕ} (b : ℕ → ℝ) (hD : 0 < D) :
    iteratedDeriv 5 (krylovComplexityFin D b hD) 0 = 0 :=
  iteratedDeriv_odd_of_even (fun t ↦ krylovComplexityFin_neg D b hD t) (by decide : Odd 5)

/-- Sixth derivative of `krylovComplexityFin` at $t = 0$ (`KCbound.tex:388`, repaired):
$K^{(6)}(0) = b_1^2 (32 b_1^4 + 4 b_1^2 b_2^2 - 28 b_2^4 + 12 b_2^2 b_3^2)$. -/
theorem iteratedDeriv_six_krylovComplexityFin {D : ℕ} {b : ℕ → ℝ} (hb : IsLanczosSeq (D : ℕ∞) b)
    (hD : 0 < D) :
    iteratedDeriv 6 (krylovComplexityFin D b hD) 0 =
      b 1 ^ 2 *
        (32 * b 1 ^ 4 + 4 * b 1 ^ 2 * b 2 ^ 2 - 28 * b 2 ^ 4 + 12 * b 2 ^ 2 * b 3 ^ 2) := by
  rw [krylovComplexityFin_eq_backExpC_re, iteratedDeriv_backExpC_re_zero]
  have had6 : adPow (liouvillianFin D b) 6 (complexityOpFin D) =
      adPow (liouvillianFin D b) 3 (adKFin D b 3) := by
    rw [adKFin_def]
    exact adPow_add_loc (liouvillianFin D b) 3 3 (complexityOpFin D)
  rw [had6, ← k0_zero hD, inner_adPow_three_liouvillianFin]
  set f0 := lanczosSecondDiff b 0
  set f1 := lanczosSecondDiff b 1
  have h00 : 0 - 1 = 0 := rfl
  have ht1 : ⟪liouvillianFin D b (liouvillianFin D b (liouvillianFin D b (k0 D 0))),
      adKFin D b 3 (k0 D 0)⟫_ℂ = ((2 * b 1 ^ 2 * (b 1 ^ 2 + b 2 ^ 2) * f0 : ℝ) : ℂ) := by
    rw [liouvillianFin_cube_ket0 hb, adKFin_three_k0 hb 0, hb.b_zero, h00]
    simp only [zero_add, Complex.ofReal_zero, mul_zero, zero_mul, zero_smul, add_zero,
      inner_add_left, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have h31 : (b 3 : ℂ) * ⟪k0 D 3, k0 D 1⟫_ℂ = 0 := by rw [b_mul_inner_k0 hb 3 1]; simp
    have h11 : (b 1 : ℂ) * ⟪k0 D 1, k0 D 1⟫_ℂ = (b 1 : ℂ) := by rw [b_mul_inner_k0 hb 1 1]; simp
    calc ((2 * b 1 * f0 : ℝ) : ℂ) *
          (((b 1 * b 2 * b 3 : ℝ) : ℂ) * ⟪k0 D 3, k0 D 1⟫_ℂ +
            ((b 1 * (b 1 ^ 2 + b 2 ^ 2) : ℝ) : ℂ) * ⟪k0 D 1, k0 D 1⟫_ℂ)
        = ((b 1 * b 2 : ℝ) : ℂ) * ((2 * b 1 * f0 : ℝ) : ℂ) * ((b 3 : ℂ) * ⟪k0 D 3, k0 D 1⟫_ℂ) +
          ((b 1 ^ 2 + b 2 ^ 2 : ℝ) : ℂ) * ((2 * b 1 * f0 : ℝ) : ℂ) *
            ((b 1 : ℂ) * ⟪k0 D 1, k0 D 1⟫_ℂ) := by push_cast; ring
      _ = ((2 * b 1 ^ 2 * (b 1 ^ 2 + b 2 ^ 2) * f0 : ℝ) : ℂ) := by
        rw [h31, h11]; push_cast; ring
  have ht2 : ⟪liouvillianFin D b (liouvillianFin D b (k0 D 0)),
      adKFin D b 3 (liouvillianFin D b (k0 D 0))⟫_ℂ =
      ((2 * b 1 ^ 2 * b 2 ^ 2 * f1 - 2 * b 1 ^ 4 * f0 : ℝ) : ℂ) := by
    rw [liouvillianFin_sq_ket0 hb, liouvillianFin_ket0 hb, map_smul, adKFin_three_k0 hb 1]
    simp only [Nat.sub_self, show (1 : ℕ) + 1 = 2 by rfl, smul_add, smul_smul,
      inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_k0_zero_left hD,
      inner_k0_zero_right hD, ↓reduceIte, show (2 : ℕ) ≠ 0 by omega, mul_one, mul_zero,
      add_zero, zero_add]
    have h22 : (b 2 : ℂ) * ⟪k0 D 2, k0 D 2⟫_ℂ = (b 2 : ℂ) := by rw [b_mul_inner_k0 hb 2 2]; simp
    calc (b 1 : ℂ) * ((2 * b 2 * f1 : ℝ) : ℂ) *
          (((b 1 * b 2 : ℝ) : ℂ) * ⟪k0 D 2, k0 D 2⟫_ℂ) +
        (b 1 : ℂ) * ((-2 * b 1 * f0 : ℝ) : ℂ) * ((b 1 ^ 2 : ℝ) : ℂ)
        = (2 * (b 1 : ℂ) ^ 2 * (b 2 : ℂ) * (f1 : ℂ)) * ((b 2 : ℂ) * ⟪k0 D 2, k0 D 2⟫_ℂ) +
          ((b 1 ^ 2 : ℝ) : ℂ) * ((b 1 : ℂ) * ((-2 * b 1 * f0 : ℝ) : ℂ)) := by
          push_cast; ring
      _ = ((2 * b 1 ^ 2 * b 2 ^ 2 * f1 - 2 * b 1 ^ 4 * f0 : ℝ) : ℂ) := by
        rw [h22]; push_cast; ring
  have ht3 : ⟪liouvillianFin D b (k0 D 0),
      adKFin D b 3 (liouvillianFin D b (liouvillianFin D b (k0 D 0)))⟫_ℂ =
      ((-2 * b 1 ^ 2 * b 2 ^ 2 * f1 + 2 * b 1 ^ 4 * f0 : ℝ) : ℂ) := by
    rw [liouvillianFin_sq_ket0 hb, liouvillianFin_ket0 hb, map_add, map_smul, map_smul,
      adKFin_three_k0 hb 2, adKFin_three_k0 hb 0, hb.b_zero, h00]
    simp only [show (2 : ℕ) - 1 = 1 by rfl, zero_add, mul_zero, zero_mul,
      Complex.ofReal_zero, zero_smul, add_zero, smul_add, smul_smul,
      inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have h13 : (b 1 : ℂ) * ⟪k0 D 1, k0 D 3⟫_ℂ = 0 := by rw [b_mul_inner_k0 hb 1 3]; simp
    have h11 : (b 1 : ℂ) * ⟪k0 D 1, k0 D 1⟫_ℂ = (b 1 : ℂ) := by rw [b_mul_inner_k0 hb 1 1]; simp
    calc ((b 1 * b 2 : ℝ) : ℂ) * ((2 * b (2 + 1) * lanczosSecondDiff b 2 : ℝ) : ℂ) *
            ((b 1 : ℂ) * ⟪k0 D 1, k0 D (2 + 1)⟫_ℂ) +
          ((b 1 * b 2 : ℝ) : ℂ) * ((-2 * b 2 * lanczosSecondDiff b 1 : ℝ) : ℂ) *
            ((b 1 : ℂ) * ⟪k0 D 1, k0 D 1⟫_ℂ) +
          ((b 1 ^ 2 : ℝ) : ℂ) * ((2 * b 1 * lanczosSecondDiff b 0 : ℝ) : ℂ) *
            ((b 1 : ℂ) * ⟪k0 D 1, k0 D 1⟫_ℂ)
        = ((b 1 * b 2 : ℝ) : ℂ) * ((2 * b 3 * lanczosSecondDiff b 2 : ℝ) : ℂ) *
            ((b 1 : ℂ) * ⟪k0 D 1, k0 D 3⟫_ℂ) +
          (((b 1 * b 2 : ℝ) : ℂ) * ((-2 * b 2 * f1 : ℝ) : ℂ) +
            ((b 1 ^ 2 : ℝ) : ℂ) * ((2 * b 1 * f0 : ℝ) : ℂ)) *
            ((b 1 : ℂ) * ⟪k0 D 1, k0 D 1⟫_ℂ) := by ring
      _ = ((-2 * b 1 ^ 2 * b 2 ^ 2 * f1 + 2 * b 1 ^ 4 * f0 : ℝ) : ℂ) := by
        rw [h13, h11]; push_cast; ring
  have ht4 : ⟪k0 D 0, adKFin D b 3
      (liouvillianFin D b (liouvillianFin D b (liouvillianFin D b (k0 D 0))))⟫_ℂ =
      ((-2 * b 1 ^ 2 * (b 1 ^ 2 + b 2 ^ 2) * f0 : ℝ) : ℂ) := by
    rw [liouvillianFin_cube_ket0 hb, map_add, map_smul, map_smul, adKFin_three_k0 hb 3,
      adKFin_three_k0 hb 1]
    simp only [Nat.sub_self, show (3 : ℕ) - 1 = 2 by rfl, smul_add, smul_smul, inner_add_right,
      inner_smul_right, inner_k0_zero_left hD, ↓reduceIte,
      show (4 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, mul_zero, add_zero, zero_add,
      mul_one]
    push_cast
    dsimp only [f0]; ring
  rw [ht1, ht2, ht3, ht4]
  rw [show (-Complex.I) ^ 6 = (-1 : ℂ) by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, neg_sq, Complex.I_sq]; norm_num]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat]
  simp only [f0, f1, lanczosSecondDiff_apply, hb.b_zero]
  ring

/-- 3rd-order matching (`KCbound.tex:385`): for any $b$ with $b_0 = 0$, there exist
$\alpha, \gamma \in \mathbb{R}$ matching $b_0, b_1, b_2$ in the quadratic Lanczos growth law. -/
theorem exists_alpha_gamma_matching_b1_b2 (b : ℕ → ℝ) (hb0 : b 0 = 0) :
    ∃ α γ : ℝ, ∀ n ∈ ({0, 1, 2} : Finset ℕ),
      (1 / 4 : ℝ) * α * (n : ℝ) * ((n : ℝ) - 1) + (1 / 2 : ℝ) * γ * (n : ℝ) = b n ^ 2 := by
  refine ⟨2 * (b 2 ^ 2 - 2 * b 1 ^ 2), 2 * b 1 ^ 2, fun n hn ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · simp [hb0]
  · simp
  · norm_num; ring

/-- The squared dispersion-bound gap
$(2 b_1 \Delta\mathcal{K}(t))^2 - (\partial_t K(t))^2$ on `KrylovSpaceFin D`. -/
def dispersionGapFin (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) : ℝ :=
  (2 * b 1 * QuantumInformation.stdDev (complexityOpFin D) (krylovStateFin D b hD t)) ^ 2 -
    deriv (krylovComplexityFin D b hD) t ^ 2

lemma dispersionGapFin_def (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) :
    dispersionGapFin D b hD = fun t ↦
      (2 * b 1 * QuantumInformation.stdDev (complexityOpFin D) (krylovStateFin D b hD t)) ^ 2 -
        deriv (krylovComplexityFin D b hD) t ^ 2 := by
  unfold dispersionGapFin; rfl

@[simp]
lemma dispersionGapFin_apply (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) :
    dispersionGapFin D b hD t =
      (2 * b 1 * QuantumInformation.stdDev (complexityOpFin D) (krylovStateFin D b hD t)) ^ 2 -
        deriv (krylovComplexityFin D b hD) t ^ 2 := by
  unfold dispersionGapFin; rfl

private lemma expectationValue_complexityOpFin_comp_self_eq_sum (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D)
    (t : ℝ) :
    QuantumInformation.expectationValue (complexityOpFin D ∘ₗ complexityOpFin D)
        (krylovStateFin D b hD t) =
      ∑ n : Fin D, ((n : ℕ) : ℝ) ^ 2 * amplitudeFin D b hD n t ^ 2 := by
  rw [QuantumInformation.expectationValue_apply, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [RCLike.inner_apply, LinearMap.comp_apply, complexityOpFin_ofLp,
    krylovStateFin_ofLp_eq, map_mul, Complex.conj_ofReal]
  have hIc : Complex.I ^ (n : ℕ) * (starRingEnd ℂ) (Complex.I ^ (n : ℕ)) = 1 := by
    rw [Complex.mul_conj, map_pow, Complex.normSq_I, one_pow, Complex.ofReal_one]
  rw [show ((n : ℕ) : ℂ) * (((n : ℕ) : ℂ) *
        (Complex.I ^ (n : ℕ) * (amplitudeFin D b hD n t : ℂ))) *
        ((starRingEnd ℂ) (Complex.I ^ (n : ℕ)) * (amplitudeFin D b hD n t : ℂ)) =
      (Complex.I ^ (n : ℕ) * (starRingEnd ℂ) (Complex.I ^ (n : ℕ))) *
        (((n : ℕ) : ℂ) ^ 2 * (amplitudeFin D b hD n t : ℂ) ^ 2) by ring, hIc, one_mul]
  norm_cast

private lemma dispersionGapFin_neg (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) :
    dispersionGapFin D b hD (-t) = dispersionGapFin D b hD t := by
  have hvar : QuantumInformation.variance (complexityOpFin D) (krylovStateFin D b hD (-t)) =
      QuantumInformation.variance (complexityOpFin D) (krylovStateFin D b hD t) := by
    rw [variance_complexityOpFin_eq_sum, variance_complexityOpFin_eq_sum, krylovComplexityFin_neg]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [amplitudeFin_neg, mul_pow, ← pow_mul, mul_comm (n : ℕ) 2, pow_mul]
    norm_num
  have hder : deriv (krylovComplexityFin D b hD) (-t) = -deriv (krylovComplexityFin D b hD) t := by
    have hcomp := iteratedDeriv_comp_neg 1 (krylovComplexityFin D b hD) t
    have hfun : (fun x ↦ krylovComplexityFin D b hD (-x)) = krylovComplexityFin D b hD :=
      funext (krylovComplexityFin_neg D b hD)
    rw [hfun] at hcomp
    simp only [pow_one, neg_one_smul, iteratedDeriv_one] at hcomp
    linarith
  simp only [dispersionGapFin_apply, mul_pow, QuantumInformation.stdDev_sq, hvar, hder, neg_sq]

private lemma iteratedDeriv_two_K2 {D : ℕ} {b : ℕ → ℝ} (hb : IsLanczosSeq (D : ℕ∞) b)
    (hD : 0 < D) :
    iteratedDeriv 2 (fun s ↦
        (backExpC D b hD (complexityOpFin D ∘ₗ complexityOpFin D) s).re) 0 =
      2 * b 1 ^ 2 := by
  rw [iteratedDeriv_backExpC_re_zero, ← k0_zero hD, inner_adPow_two_liouvillianFin]
  have hK0 : (complexityOpFin D ∘ₗ complexityOpFin D) (k0 D 0) = 0 := by
    rw [complexityOpFinSq_k0]; simp
  have hKL1 : (complexityOpFin D ∘ₗ complexityOpFin D) (liouvillianFin D b (k0 D 0)) =
      liouvillianFin D b (k0 D 0) := by
    rw [liouvillianFin_ket0 hb, map_smul, complexityOpFinSq_k0, Nat.cast_one, one_pow, one_smul]
  have hsym : (complexityOpFin D ∘ₗ complexityOpFin D).IsSymmetric := fun x y ↦ by
    simp only [LinearMap.comp_apply]
    rw [isSymmetric_complexityOpFin D, isSymmetric_complexityOpFin D]
  rw [hK0, inner_zero_right, zero_sub,
    ← hsym (k0 D 0) (liouvillianFin D b (liouvillianFin D b (k0 D 0))),
    hK0, inner_zero_left, add_zero, hKL1, inner_L_ket0_self hb]
  rw [show (-Complex.I) ^ 2 = (-1 : ℂ) by rw [neg_sq, Complex.I_sq]]
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
    Complex.re_ofNat, Complex.im_ofNat, sq, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma iteratedDeriv_four_K2 {D : ℕ} {b : ℕ → ℝ} (hb : IsLanczosSeq (D : ℕ∞) b)
    (hD : 0 < D) :
    iteratedDeriv 4 (fun s ↦
        (backExpC D b hD (complexityOpFin D ∘ₗ complexityOpFin D) s).re) 0 =
      8 * b 1 ^ 2 * (2 * b 2 ^ 2 - b 1 ^ 2) := by
  rw [iteratedDeriv_backExpC_re_zero, ← k0_zero hD, inner_adPow_four_liouvillianFin]
  have hK0 : (complexityOpFin D ∘ₗ complexityOpFin D) (k0 D 0) = 0 := by
    rw [complexityOpFinSq_k0]; simp
  have hKL1 : (complexityOpFin D ∘ₗ complexityOpFin D) (liouvillianFin D b (k0 D 0)) =
      liouvillianFin D b (k0 D 0) := by
    rw [liouvillianFin_ket0 hb, map_smul, complexityOpFinSq_k0, Nat.cast_one, one_pow, one_smul]
  have hsym : (complexityOpFin D ∘ₗ complexityOpFin D).IsSymmetric := fun x y ↦ by
    simp only [LinearMap.comp_apply]
    rw [isSymmetric_complexityOpFin D, isSymmetric_complexityOpFin D]
  have hL31 : ⟪liouvillianFin D b (liouvillianFin D b (liouvillianFin D b (k0 D 0))),
      liouvillianFin D b (k0 D 0)⟫_ℂ = ((b 1 ^ 2 * b 2 ^ 2 + b 1 ^ 4 : ℝ) : ℂ) := by
    rw [isSymmetric_liouvillianFin D b, inner_L_sq_ket0 hb hD]
  have h13 : ⟪liouvillianFin D b (k0 D 0),
      (complexityOpFin D ∘ₗ complexityOpFin D)
        (liouvillianFin D b (liouvillianFin D b (liouvillianFin D b (k0 D 0))))⟫_ℂ =
      ((b 1 ^ 2 * b 2 ^ 2 + b 1 ^ 4 : ℝ) : ℂ) := by
    rw [← hsym, hKL1, ← isSymmetric_liouvillianFin D b, inner_L_sq_ket0 hb hD]
  rw [hK0, inner_zero_right, zero_sub, hKL1, hL31, inner_L_sq_KSq_L_sq_ket0 hb hD, h13,
    ← hsym (k0 D 0), hK0, inner_zero_left, add_zero]
  rw [show (-Complex.I) ^ 4 = (1 : ℂ) by
    calc (-Complex.I) ^ 4 = ((-Complex.I) ^ 2) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by rw [neg_sq, Complex.I_sq]
      _ = 1 := by norm_num]
  simp only [one_mul, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

private lemma iteratedDeriv_gap_eq {D : ℕ} (b : ℕ → ℝ) (hD : 0 < D) (k : ℕ) :
    let K1 := krylovComplexityFin D b hD
    let K2 : ℝ → ℝ := fun s ↦ (backExpC D b hD (complexityOpFin D ∘ₗ complexityOpFin D) s).re
    let dK := deriv K1
    iteratedDeriv k (dispersionGapFin D b hD) 0 =
      4 * b 1 ^ 2 * iteratedDeriv k K2 0 -
        4 * b 1 ^ 2 * iteratedDeriv k (K1 * K1) 0 -
        iteratedDeriv k (dK * dK) 0 := by
  dsimp only
  let K1 := krylovComplexityFin D b hD
  let K2 : ℝ → ℝ := fun s ↦ (backExpC D b hD (complexityOpFin D ∘ₗ complexityOpFin D) s).re
  let dK := deriv K1
  let F2 : ℝ → ℝ := fun s ↦ 4 * b 1 ^ 2 * K2 s
  let F1 : ℝ → ℝ := fun s ↦ 4 * b 1 ^ 2 * (K1 s * K1 s)
  let Fd : ℝ → ℝ := fun s ↦ dK s * dK s
  have hgap : dispersionGapFin D b hD = (F2 - F1) - Fd := by
    ext s
    simp only [F2, F1, Fd, Pi.sub_apply, dispersionGapFin_apply, mul_pow,
      QuantumInformation.stdDev_sq,
      (isNormalizedState_krylovStateFin D b hD s).variance_eq_expectationValue_comp_self_sub_sq
        (isSymmetric_complexityOpFin D),
      QuantumInformation.expectationValue_apply, ← backExpC_eq_inner]
    dsimp [K1, K2, dK]
    rw [krylovComplexityFin_eq_backExpC_re]
    ring
  have hc1 : ContDiff ℝ (k : ℕ) K1 := by
    rw [show K1 = fun s ↦ (backExpC D b hD (complexityOpFin D) s).re from
      krylovComplexityFin_eq_backExpC_re D b hD]
    exact contDiff_backExpC_re D b hD k _
  have hc2 : ContDiff ℝ (k : ℕ) K2 := contDiff_backExpC_re D b hD k _
  have hcd : ContDiff ℝ (k : ℕ) dK := by
    rw [show dK = fun s ↦ (backExpC D b hD ((-Complex.I) •
      QuantumInformation.commutatorOp (liouvillianFin D b) (complexityOpFin D)) s).re from
      deriv_krylovComplexityFin_eq_backExpC_re D b hD]
    exact contDiff_backExpC_re D b hD k _
  have hm2 : ContDiff ℝ (k : ℕ) F2 := contDiff_const.mul hc2
  have hm1 : ContDiff ℝ (k : ℕ) F1 := contDiff_const.mul (hc1.mul hc1)
  have hmd : ContDiff ℝ (k : ℕ) Fd := hcd.mul hcd
  have h12 : iteratedDeriv k ((F2 - F1) - Fd) 0 =
      iteratedDeriv k (F2 - F1) 0 - iteratedDeriv k Fd 0 :=
    iteratedDeriv_sub (hm2.sub hm1).contDiffAt hmd.contDiffAt
  have h12' : iteratedDeriv k (F2 - F1) 0 =
      iteratedDeriv k F2 0 - iteratedDeriv k F1 0 :=
    iteratedDeriv_sub hm2.contDiffAt hm1.contDiffAt
  rw [hgap, h12, h12']
  change iteratedDeriv k (fun s ↦ 4 * b 1 ^ 2 * K2 s) 0 -
      iteratedDeriv k (fun s ↦ 4 * b 1 ^ 2 * (K1 s * K1 s)) 0 -
      iteratedDeriv k (fun s ↦ dK s * dK s) 0 = _
  rw [iteratedDeriv_const_mul (4 * b 1 ^ 2) hc2.contDiffAt,
    iteratedDeriv_const_mul (4 * b 1 ^ 2) (hc1.mul hc1).contDiffAt]
  rfl

/-- Third-order saturation of the dispersion bound (`KCbound.tex:385`): for any valid Lanczos
sequence, the squared dispersion-bound gap `(2 b_1 ΔK)^2 - (∂_t K)^2` vanishes through
5th derivative order at $t = 0$ (so $|\partial_t K|$ and $2 b_1 \Delta\mathcal{K}$ match
through 3rd order in $t$). -/
theorem dispersion_gap_vanishes_through_order_five {D : ℕ} {b : ℕ → ℝ}
    (hb : IsLanczosSeq (D : ℕ∞) b) (hD : 0 < D) {k : ℕ} (hk : k ≤ 5) :
    iteratedDeriv k (dispersionGapFin D b hD) 0 = 0 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · rw [iteratedDeriv_zero, dispersionGapFin_apply, mul_pow, QuantumInformation.stdDev_sq,
      (isNormalizedState_krylovStateFin D b hD 0).variance_eq_expectationValue_comp_self_sub_sq
        (isSymmetric_complexityOpFin D),
      expectationValue_complexityOpFin_comp_self_eq_sum, deriv_krylovComplexityFin_zero,
      krylovStateFin_zero]
    have hsum0 : (∑ n : Fin D, ((n : ℕ) : ℝ) ^ 2 * amplitudeFin D b hD n 0 ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      by_cases hn : n = ⟨0, hD⟩
      · subst hn; simp
      · simp [amplitudeFin_zero_init, hn]
    have hexp0 :
        QuantumInformation.expectationValue (complexityOpFin D) (ketFin D ⟨0, hD⟩) = 0 := by
      rw [QuantumInformation.expectationValue_apply, complexityOpFin_ketFin, Fin.val_mk,
        Nat.cast_zero, zero_smul, inner_zero_right, Complex.zero_re]
    rw [hsum0, hexp0]; ring
  · exact iteratedDeriv_odd_of_even (dispersionGapFin_neg D b hD) odd_one
  · let K1 := krylovComplexityFin D b hD
    let dK := deriv K1
    have hc1 : ContDiff ℝ (2 : ℕ) K1 := by
      rw [show K1 = fun s ↦ (backExpC D b hD (complexityOpFin D) s).re from
        krylovComplexityFin_eq_backExpC_re D b hD]
      exact contDiff_backExpC_re D b hD 2 _
    have hcd : ContDiff ℝ (2 : ℕ) dK := by
      rw [show dK = fun s ↦ (backExpC D b hD ((-Complex.I) •
        QuantumInformation.commutatorOp (liouvillianFin D b) (complexityOpFin D)) s).re from
        deriv_krylovComplexityFin_eq_backExpC_re D b hD]
      exact contDiff_backExpC_re D b hD 2 _
    rw [iteratedDeriv_gap_eq b hD 2, iteratedDeriv_mul hc1.contDiffAt hc1.contDiffAt,
      iteratedDeriv_mul hcd.contDiffAt hcd.contDiffAt, iteratedDeriv_two_K2 hb hD]
    have hK0 : iteratedDeriv 0 K1 0 = 0 := iteratedDeriv_zero_krylovComplexityFin b hD
    have hK1 : iteratedDeriv 1 K1 0 = 0 := iteratedDeriv_one_krylovComplexityFin b hD
    have hK2 : iteratedDeriv 2 K1 0 = 2 * b 1 ^ 2 := iteratedDeriv_two_krylovComplexityFin hb hD
    have hK3 : iteratedDeriv 3 K1 0 = 0 := iteratedDeriv_three_krylovComplexityFin b hD
    have hd0 : iteratedDeriv 0 dK 0 = 0 := by rw [← iteratedDeriv_succ']; exact hK1
    have hd1 : iteratedDeriv 1 dK 0 = 2 * b 1 ^ 2 := by rw [← iteratedDeriv_succ']; exact hK2
    have hd2 : iteratedDeriv 2 dK 0 = 0 := by rw [← iteratedDeriv_succ']; exact hK3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [hK0, hK1, hK2, hd0, hd1, hd2]; ring
  · exact iteratedDeriv_odd_of_even (dispersionGapFin_neg D b hD) (by decide : Odd 3)
  · let K1 := krylovComplexityFin D b hD
    let dK := deriv K1
    have hc1 : ContDiff ℝ (4 : ℕ) K1 := by
      rw [show K1 = fun s ↦ (backExpC D b hD (complexityOpFin D) s).re from
        krylovComplexityFin_eq_backExpC_re D b hD]
      exact contDiff_backExpC_re D b hD 4 _
    have hcd : ContDiff ℝ (4 : ℕ) dK := by
      rw [show dK = fun s ↦ (backExpC D b hD ((-Complex.I) •
        QuantumInformation.commutatorOp (liouvillianFin D b) (complexityOpFin D)) s).re from
        deriv_krylovComplexityFin_eq_backExpC_re D b hD]
      exact contDiff_backExpC_re D b hD 4 _
    rw [iteratedDeriv_gap_eq b hD 4, iteratedDeriv_mul hc1.contDiffAt hc1.contDiffAt,
      iteratedDeriv_mul hcd.contDiffAt hcd.contDiffAt, iteratedDeriv_four_K2 hb hD]
    have hK0 : iteratedDeriv 0 K1 0 = 0 := iteratedDeriv_zero_krylovComplexityFin b hD
    have hK1 : iteratedDeriv 1 K1 0 = 0 := iteratedDeriv_one_krylovComplexityFin b hD
    have hK2 : iteratedDeriv 2 K1 0 = 2 * b 1 ^ 2 := iteratedDeriv_two_krylovComplexityFin hb hD
    have hK3 : iteratedDeriv 3 K1 0 = 0 := iteratedDeriv_three_krylovComplexityFin b hD
    have hK4 : iteratedDeriv 4 K1 0 = 4 * b 1 ^ 2 * (b 2 ^ 2 - 2 * b 1 ^ 2) :=
      iteratedDeriv_four_krylovComplexityFin hb hD
    have hK5 : iteratedDeriv 5 K1 0 = 0 := iteratedDeriv_five_krylovComplexityFin b hD
    have hd0 : iteratedDeriv 0 dK 0 = 0 := by rw [← iteratedDeriv_succ']; exact hK1
    have hd1 : iteratedDeriv 1 dK 0 = 2 * b 1 ^ 2 := by rw [← iteratedDeriv_succ']; exact hK2
    have hd2 : iteratedDeriv 2 dK 0 = 0 := by rw [← iteratedDeriv_succ']; exact hK3
    have hd3 : iteratedDeriv 3 dK 0 = 4 * b 1 ^ 2 * (b 2 ^ 2 - 2 * b 1 ^ 2) := by
      rw [← iteratedDeriv_succ']; exact hK4
    have hd4 : iteratedDeriv 4 dK 0 = 0 := by rw [← iteratedDeriv_succ']; exact hK5
    have hch : Nat.choose 4 2 = 6 := by decide
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hch]
    norm_num [hK0, hK1, hK2, hK3, hK4, hd0, hd1, hd2, hd3, hd4]; ring
  · exact iteratedDeriv_odd_of_even (dispersionGapFin_neg D b hD) (by decide : Odd 5)

/-- $b_3$ obstruction (`KCbound.tex:385`): there exists a valid Lanczos sequence with
$b_0 = 0, b_1 = 1, b_2 = 1, b_3 = 2$ for which no $(\alpha, \gamma)$ can match the quadratic
Lanczos growth formula at $n = 1, 2, 3$. -/
theorem exists_b_no_quadratic_match_through_three :
    ∃ b : ℕ → ℝ, b 0 = 0 ∧ b 1 = 1 ∧ b 2 = 1 ∧ b 3 = 2 ∧
      ¬ ∃ α γ : ℝ, ∀ n ∈ ({1, 2, 3} : Finset ℕ),
        (1 / 4 : ℝ) * α * (n : ℝ) * ((n : ℝ) - 1) + (1 / 2 : ℝ) * γ * (n : ℝ) = b n ^ 2 := by
  let b : ℕ → ℝ := fun n ↦ if n = 1 then 1 else if n = 2 then 1 else if n = 3 then 2 else 0
  refine ⟨b, by simp [b], by simp [b], by simp [b], by simp [b], ?_⟩
  rintro ⟨α, γ, h⟩
  have h1 := h 1 (by simp)
  have h2 := h 2 (by simp)
  have h3 := h 3 (by simp)
  simp only [b, Nat.cast_one, Nat.cast_ofNat, ↓reduceIte,
    show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 1 by decide,
    show (3 : ℕ) ≠ 2 by decide] at h1 h2 h3
  linarith

/-- Repaired deviation time $\tau_{\mathrm{d}}$ balancing the 3rd-order and 5th-order Taylor
terms of $\partial_t K(t)$ (`KCbound.tex:388`). -/
def repairedDeviationTime (b : ℕ → ℝ) : ℝ :=
  Real.sqrt
    (|((2 / 3 : ℝ) * b 1 ^ 2 * (b 2 ^ 2 - 2 * b 1 ^ 2))| /
      |((b 1 ^ 2 / 30 : ℝ) *
        (8 * b 1 ^ 4 + b 1 ^ 2 * b 2 ^ 2 - 7 * b 2 ^ 4 + 3 * b 2 ^ 2 * b 3 ^ 2))|)

lemma repairedDeviationTime_def (b : ℕ → ℝ) :
    repairedDeviationTime b =
      Real.sqrt
        (|((2 / 3 : ℝ) * b 1 ^ 2 * (b 2 ^ 2 - 2 * b 1 ^ 2))| /
          |((b 1 ^ 2 / 30 : ℝ) *
            (8 * b 1 ^ 4 + b 1 ^ 2 * b 2 ^ 2 - 7 * b 2 ^ 4 + 3 * b 2 ^ 2 * b 3 ^ 2))|) := by
  unfold repairedDeviationTime; rfl

@[simp]
lemma repairedDeviationTime_apply (b : ℕ → ℝ) :
    repairedDeviationTime b =
      Real.sqrt
        (|((2 / 3 : ℝ) * b 1 ^ 2 * (b 2 ^ 2 - 2 * b 1 ^ 2))| /
          |((b 1 ^ 2 / 30 : ℝ) *
            (8 * b 1 ^ 4 + b 1 ^ 2 * b 2 ^ 2 - 7 * b 2 ^ 4 + 3 * b 2 ^ 2 * b 3 ^ 2))|) := by
  unfold repairedDeviationTime; rfl

/-- When the 5th-order Taylor coefficient of $\partial_t K$ is nonzero, `repairedDeviationTime b`
satisfies the balance $\tau_{\mathrm{d}}^2 |c_5| = |c_3|$ (`KCbound.tex:388`). -/
theorem repairedDeviationTime_sq_eq (b : ℕ → ℝ)
    (hc5 : (b 1 ^ 2 / 30 : ℝ) *
      (8 * b 1 ^ 4 + b 1 ^ 2 * b 2 ^ 2 - 7 * b 2 ^ 4 + 3 * b 2 ^ 2 * b 3 ^ 2) ≠ 0) :
    repairedDeviationTime b ^ 2 *
        |(b 1 ^ 2 / 30 : ℝ) *
          (8 * b 1 ^ 4 + b 1 ^ 2 * b 2 ^ 2 - 7 * b 2 ^ 4 + 3 * b 2 ^ 2 * b 3 ^ 2)| =
      |(2 / 3 : ℝ) * b 1 ^ 2 * (b 2 ^ 2 - 2 * b 1 ^ 2)| := by
  rw [repairedDeviationTime_apply, Real.sq_sqrt (div_nonneg (abs_nonneg _) (abs_nonneg _))]
  exact div_mul_cancel₀ _ (abs_ne_zero.mpr hc5)

/-! ### 3. Explicit Standard-Lean-Axioms Counterexamples for All 11 Case-1 Discrepancies -/

/-- Discrepancy 1 (`KCbound.tex:376`): the asymptotic slope of
$b_n = \sqrt{\frac{1}{4}\alpha n(n-1) + \frac{1}{2}\gamma n}$ is $\frac{\sqrt{\alpha}}{2}$,
not $\sqrt{\alpha}$ (a factor of $1/2$). -/
theorem erratum_asymptotic_slope_L376 {α γ : ℝ} (hα : 0 < α) (hγ : 0 ≤ γ) :
    Filter.Tendsto (fun n : ℕ ↦
        Real.sqrt ((1 / 4 : ℝ) * α * n * ((n : ℝ) - 1) + (1 / 2 : ℝ) * γ * n) / n)
      Filter.atTop (nhds (Real.sqrt α / 2)) ∧
      Real.sqrt α / 2 ≠ Real.sqrt α := by
  let g : ℕ → ℝ := fun n ↦ (1 / 4 : ℝ) * α * (1 - 1 / (n : ℝ)) + (1 / 2 : ℝ) * γ * (1 / (n : ℝ))
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hg : Filter.Tendsto g Filter.atTop (nhds ((1 / 4 : ℝ) * α)) := by
    have hlim : (1 / 4 : ℝ) * α * (1 - 0) + (1 / 2 : ℝ) * γ * 0 = (1 / 4 : ℝ) * α := by ring
    simpa [g, hlim] using
      ((((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).const_mul ((1 / 4 : ℝ) * α)).add
        (hinv.const_mul ((1 / 2 : ℝ) * γ)))
  have hsqrt : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (g n)) Filter.atTop
      (nhds (Real.sqrt α / 2)) := by
    have hval : Real.sqrt ((1 / 4 : ℝ) * α) = Real.sqrt α / 2 := by
      rw [Real.sqrt_mul (by norm_num), show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      ring
    rw [← hval]
    exact (Real.continuous_sqrt.continuousAt.tendsto).comp hg
  refine ⟨hsqrt.congr' ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hgn : 0 ≤ g n := by
      have h1 : (1 : ℝ) / (n : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hn)]; exact_mod_cast hn
      have hinv0 : 0 ≤ (1 : ℝ) / (n : ℝ) := by positivity
      dsimp [g]
      nlinarith
    have hid : (1 / 4 : ℝ) * α * (n : ℝ) * ((n : ℝ) - 1) + (1 / 2 : ℝ) * γ * (n : ℝ) =
        (n : ℝ) ^ 2 * g n := by
      dsimp [g]; field_simp [hn0]
    rw [hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg n),
      mul_div_cancel_left₀ _ hn0]
  · have hpos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
    linarith

/-- Discrepancy 2 (`KCbound.tex:385, 388`):
1. On $D = 2$ (`su2Lanczos 1 1`), the true $t^4$ coefficient of $K(t)$ is $-1/3 \ne -1/6$
   (the value of the paper's formula $\frac{1}{6} b_1^2 (2 b_2^2 - b_1^2)$).
2. On Heisenberg–Weyl (`hwLanczos 1`, $K(t) = t^2$), the paper's $t^4$ coefficient gives
   $1/2 \ne 0$, the paper's `tbreak` denominator evaluates to $3/4 \ne 0$, while the true
   $t^5$ coefficient of $\partial_t K(t)$ and `iteratedDeriv 6 K 0` are $0$. -/
theorem erratum_t4_coeff_and_tbreak_L385_L388 :
    (let b2 := su2Lanczos 1 1
     (1 / 24 : ℝ) * iteratedDeriv 4 (krylovComplexityFin 2 b2 (by omega)) 0 = -1 / 3 ∧
     (1 / 6 : ℝ) * b2 1 ^ 2 * (2 * b2 2 ^ 2 - b2 1 ^ 2) = -1 / 6 ∧
     (-1 / 3 : ℝ) ≠ -1 / 6) ∧
    (let bHW := hwLanczos 1
     iteratedDeriv 4 (krylovComplexityInf (hwAmp 1)) 0 = 0 ∧
     (1 / 6 : ℝ) * bHW 1 ^ 2 * (2 * bHW 2 ^ 2 - bHW 1 ^ 2) = 1 / 2 ∧
     (1 / 2 : ℝ) ≠ 0 ∧
     iteratedDeriv 6 (krylovComplexityInf (hwAmp 1)) 0 = 0 ∧
     ((bHW 1 ^ 2 / 30 : ℝ) * (8 * bHW 1 ^ 4 + bHW 1 ^ 2 * bHW 2 ^ 2 - 7 * bHW 2 ^ 4 +
       3 * bHW 2 ^ 2 * bHW 3 ^ 2)) = 0 ∧
     ((1 / 20 : ℝ) * bHW 1 ^ 2 * (bHW 1 ^ 2 + bHW 2 ^ 2) -
       (1 / 5 : ℝ) * bHW 2 ^ 2 * (bHW 1 ^ 2 + bHW 2 ^ 2 + bHW 3 ^ 2) +
       (1 / 2 : ℝ) * bHW 2 ^ 2 * bHW 3 ^ 2) = 3 / 4 ∧
     (3 / 4 : ℝ) ≠ 0) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    have hb : IsLanczosSeq ((2 : ℕ) : ℕ∞) (su2Lanczos 1 1) :=
      isLanczosSeq_su2Lanczos 1 zero_le_one
    have h4 := iteratedDeriv_four_krylovComplexityFin hb (by omega)
    have hb1 : su2Lanczos 1 1 1 = 1 := by simp [su2Lanczos_apply]
    have hb2 : su2Lanczos 1 1 2 = 0 := su2Lanczos_of_gt 1 (by decide)
    rw [hb1, hb2] at h4 ⊢
    refine ⟨by rw [h4]; norm_num, by norm_num, by norm_num⟩
  · dsimp only
    have hK : krylovComplexityInf (hwAmp 1) = fun t : ℝ ↦ t ^ 2 := by
      ext t; rw [hw_complexity_eq]; ring
    have hd1 : deriv (fun t : ℝ ↦ t ^ 2) = fun t ↦ 2 * t := by ext t; simp
    have hd2 : deriv (fun t : ℝ ↦ 2 * t) = fun _ ↦ 2 := by ext t; simp
    have hd3 : deriv (fun _ : ℝ ↦ (2 : ℝ)) = 0 := by ext t; simp
    have h4 : iteratedDeriv 4 (krylovComplexityInf (hwAmp 1)) 0 = 0 := by
      rw [hK, iteratedDeriv_succ', hd1, iteratedDeriv_succ', hd2, iteratedDeriv_succ', hd3,
        iteratedDeriv_succ']
      simp
    have h6 : iteratedDeriv 6 (krylovComplexityInf (hwAmp 1)) 0 = 0 := by
      rw [hK, iteratedDeriv_succ', hd1, iteratedDeriv_succ', hd2, iteratedDeriv_succ', hd3,
        iteratedDeriv_succ']
      simp
    have hb1sq : hwLanczos 1 1 ^ 2 = 1 := by rw [hwLanczos_sq]; norm_num
    have hb2sq : hwLanczos 1 2 ^ 2 = 2 := by rw [hwLanczos_sq]; norm_num
    have hb3sq : hwLanczos 1 3 ^ 2 = 3 := by rw [hwLanczos_sq]; norm_num
    refine ⟨h4, ?_, by norm_num, h6, ?_, ?_, by norm_num⟩
    · rw [hb1sq, hb2sq]; norm_num
    · rw [show hwLanczos 1 1 ^ 4 = (hwLanczos 1 1 ^ 2) ^ 2 by ring,
        show hwLanczos 1 2 ^ 4 = (hwLanczos 1 2 ^ 2) ^ 2 by ring, hb1sq, hb2sq, hb3sq]
      norm_num
    · rw [hb1sq, hb2sq, hb3sq]; norm_num

/-- Discrepancy 3 (`KCbound.tex:487`): the printed differential `paperTypoDiffFin` omits
$\mathcal{K}$ and vanishes on $T_A S$, whereas the repaired differential `complexityDiffFin`
is $1 \ne 0$ on a concrete unit-sphere point and tangent vector in `KrylovSpaceFin 2`. -/
theorem erratum_diff_missing_K_L487 :
    ∃ (A v : KrylovSpaceFin 2), A ∈ unitSphereFin 2 ∧ v ∈ tangentSpaceFin 2 A ∧
      paperTypoDiffFin A v = 0 ∧ complexityDiffFin A v = 1 ∧
      paperTypoDiffFin A v ≠ complexityDiffFin A v := by
  obtain ⟨A, v, hA, hv, h0, h1⟩ := exists_paperTypoDiffFin_ne_complexityDiffFin
  exact ⟨A, v, hA, hv, h0, h1, by rw [h0, h1]; norm_num⟩

/-- Discrepancy 4 (`KCbound.tex:506, 531`):
1. $\tilde{\mathcal{K}} = -2[\mathcal{L}_+, \mathcal{L}_-] \ne 2[\mathcal{L}_+, \mathcal{L}_-]$
   on `D = 2` (`su2Lanczos 1 1`).
2. For Heisenberg–Weyl (`hwLanczos 1`, $\alpha = 0, \gamma = 2$), $[\mathcal{L}_+, \mathcal{L}_-]
   |\mathcal{O}_0\rangle = -(\gamma/2)|\mathcal{O}_0\rangle = -|\mathcal{O}_0\rangle \ne
   \gamma |\mathcal{O}_0\rangle$. -/
theorem erratum_Ktilde_sign_L506_and_HW_scalar_L531 :
    (tildeKFin 2 (su2Lanczos 1 1) =
        -(2 : ℂ) • QuantumInformation.commutatorOp (raisingOpFin 2 (su2Lanczos 1 1))
          (loweringOpFin 2 (su2Lanczos 1 1)) ∧
      tildeKFin 2 (su2Lanczos 1 1) ≠
        (2 : ℂ) • QuantumInformation.commutatorOp (raisingOpFin 2 (su2Lanczos 1 1))
          (loweringOpFin 2 (su2Lanczos 1 1))) ∧
    (IsQuadraticLanczos ⊤ (hwLanczos 1) 0 2 ∧
      ∃ (hL0 : ketInf 0 ∈ (loweringOpInf (hwLanczos 1)).domain)
        (hR0 : ketInf 0 ∈ (raisingOpInf (hwLanczos 1)).domain)
        (hRL : (loweringOpInf (hwLanczos 1) ⟨ketInf 0, hL0⟩ : KrylovSpaceInf) ∈
          (raisingOpInf (hwLanczos 1)).domain)
        (hLR : (raisingOpInf (hwLanczos 1) ⟨ketInf 0, hR0⟩ : KrylovSpaceInf) ∈
          (loweringOpInf (hwLanczos 1)).domain),
        raisingOpInf (hwLanczos 1) ⟨_, hRL⟩ - loweringOpInf (hwLanczos 1) ⟨_, hLR⟩ =
          (-(2 / 2 : ℝ) : ℂ) • ketInf 0 ∧
        (-(2 / 2 : ℝ) : ℂ) • ketInf 0 ≠ (2 : ℂ) • ketInf 0) := by
  refine ⟨⟨tildeKFin_eq_neg_two_comm_raising_lowering 2 (su2Lanczos 1 1), ?_⟩,
    by simpa using isQuadraticLanczos_hwLanczos 1, ?_⟩
  · intro heq
    have h0 := congrArg (fun T : KrylovSpaceFin 2 →ₗ[ℂ] KrylovSpaceFin 2 ↦
      (T (ketFin 2 0)).ofLp 0) heq
    have hneg := congrArg (fun T : KrylovSpaceFin 2 →ₗ[ℂ] KrylovSpaceFin 2 ↦
      (T (ketFin 2 0)).ofLp 0) (tildeKFin_eq_neg_two_comm_raising_lowering 2 (su2Lanczos 1 1))
    simp only [LinearMap.smul_apply, PiLp.smul_apply,
      smul_eq_mul, tildeKFin_ofLp, Fin.val_zero, zero_add, Nat.one_lt_ofNat, ↓reduceIte,
      lt_self_iff_false, su2Lanczos_one, Nat.cast_one, Real.sqrt_one, mul_one, one_pow,
      sub_zero, ketFin_ofLp] at h0 hneg
    have hzero : (2 : ℂ) * (QuantumInformation.commutatorOp (raisingOpFin 2 (su2Lanczos 1 1))
        (loweringOpFin 2 (su2Lanczos 1 1)) (ketFin 2 0)).ofLp 0 = 0 := by
      have hrel := h0.symm.trans hneg
      linear_combination hrel / 2
    have h2zero : ((2 : ℕ) : ℂ) = 0 := h0.trans hzero
    norm_num at h2zero
  · have hL0 := ketInf_mem_loweringOpInf_domain (hwLanczos 1) 0
    have hR0 := ketInf_mem_raisingOpInf_domain (hwLanczos 1) 0
    have hLval : (loweringOpInf (hwLanczos 1) ⟨ketInf 0, hL0⟩ : KrylovSpaceInf) = 0 := by
      rw [loweringOpInf_ketInf]; simp
    have hRL : (loweringOpInf (hwLanczos 1) ⟨ketInf 0, hL0⟩ : KrylovSpaceInf) ∈
        (raisingOpInf (hwLanczos 1)).domain := by
      rw [hLval]; exact (raisingOpInf (hwLanczos 1)).domain.zero_mem
    have hRval : (raisingOpInf (hwLanczos 1) ⟨ketInf 0, hR0⟩ : KrylovSpaceInf) =
        (hwLanczos 1 1 : ℂ) • ketInf 1 := raisingOpInf_ketInf (hwLanczos 1) 0
    have hLR : (raisingOpInf (hwLanczos 1) ⟨ketInf 0, hR0⟩ : KrylovSpaceInf) ∈
        (loweringOpInf (hwLanczos 1)).domain := by
      rw [hRval]
      exact (loweringOpInf (hwLanczos 1)).domain.smul_mem _
        (ketInf_mem_loweringOpInf_domain (hwLanczos 1) 1)
    refine ⟨hL0, hR0, hRL, hLR, ?_, ?_⟩
    · have h1 : (raisingOpInf (hwLanczos 1) ⟨_, hRL⟩ : KrylovSpaceInf) = 0 := by
        have hsub : (⟨(loweringOpInf (hwLanczos 1) ⟨ketInf 0, hL0⟩ : KrylovSpaceInf), hRL⟩ :
            (raisingOpInf (hwLanczos 1)).domain) = 0 := Subtype.ext hLval
        have happ := congrArg (raisingOpInf (hwLanczos 1)) hsub
        simpa [LinearPMap.map_zero] using happ
      have h2 : (loweringOpInf (hwLanczos 1) ⟨_, hLR⟩ : KrylovSpaceInf) = (1 : ℂ) • ketInf 0 := by
        have hsub : (⟨(raisingOpInf (hwLanczos 1) ⟨ketInf 0, hR0⟩ : KrylovSpaceInf), hLR⟩ :
            (loweringOpInf (hwLanczos 1)).domain) =
            (hwLanczos 1 1 : ℂ) • ⟨ketInf 1, ketInf_mem_loweringOpInf_domain (hwLanczos 1) 1⟩ :=
          Subtype.ext hRval
        have happ := congrArg (loweringOpInf (hwLanczos 1)) hsub
        simpa [loweringOpInf_ketInf, hwLanczos_apply] using happ
      rw [h1, h2, zero_sub]
      norm_num
    · intro heq
      have hc := congrArg (fun ψ : KrylovSpaceInf ↦ ψ 0) heq
      simp only [lp.coeFn_smul, Pi.smul_apply, ketInf_apply, ↓reduceIte, smul_eq_mul,
        mul_one] at hc
      norm_num at hc

/-- Discrepancy 5 (`KCbound.tex:521, 523`): on $D = 4$ (`su2Lanczos 3 1`, $\alpha = -4,
\gamma = 6$), closure $\tilde{\mathcal{K}} = \alpha\mathcal{K} + \gamma\mathbb{1}$ holds, while
BOTH printed relations $2 b_1^2 = \alpha + 2\gamma$ (`L523`) and
$2(b_{n+1}^2 - b_n^2) = \alpha n + 2\gamma$ (`L521` at $n = 1$) fail. -/
theorem erratum_closure_const_L521_L523 :
    let b := su2Lanczos 3 1
    let α : ℝ := -4
    let γ : ℝ := 6
    IsComplexityAlgebraClosedFin 4 b α γ ∧
    IsQuadraticLanczos (4 : ℕ∞) b α γ ∧
    2 * (b 1 ^ 2 - b 0 ^ 2) = α * 0 + γ ∧
    2 * (b 2 ^ 2 - b 1 ^ 2) = α * 1 + γ ∧
    2 * b 1 ^ 2 ≠ α + 2 * γ ∧
    2 * (b 2 ^ 2 - b 1 ^ 2) ≠ α * 1 + 2 * γ := by
  dsimp only
  have hcl : IsComplexityAlgebraClosedFin 4 (su2Lanczos 3 1) (-4) 6 := by
    convert isComplexityAlgebraClosedFin_su2Lanczos 3 1 using 2 <;> norm_num
  have hq : IsQuadraticLanczos (4 : ℕ∞) (su2Lanczos 3 1) (-4) 6 := by
    convert isQuadraticLanczos_su2Lanczos 3 1 using 2 <;> norm_num
  have hb0 : su2Lanczos 3 1 0 = 0 := su2Lanczos_zero 3 1
  have hb1sq : su2Lanczos 3 1 1 ^ 2 = 3 := by
    rw [su2Lanczos_sq 3 1 (by decide)]; norm_num
  have hb2sq : su2Lanczos 3 1 2 ^ 2 = 4 := by
    rw [su2Lanczos_sq 3 1 (by decide)]; norm_num
  refine ⟨hcl, hq, ?_, ?_, ?_, ?_⟩ <;> [rw [hb0, hb1sq]; rw [hb1sq, hb2sq]; rw [hb1sq];
    rw [hb1sq, hb2sq]] <;> norm_num

/-- Discrepancy 6 (`KCbound.tex:541`): when $\alpha < 0$, $2\nu^2 = \alpha$ has no real
solution $\nu$, whereas the repaired scaling $2\nu^2 = |\alpha|$ always admits $\nu > 0$. -/
theorem erratum_nu_sq_sign_L541 {α : ℝ} (hα : α < 0) :
    (¬ ∃ ν : ℝ, 2 * ν ^ 2 = α) ∧ (∃ ν : ℝ, 0 < ν ∧ 2 * ν ^ 2 = |α|) := by
  refine ⟨?_, Real.sqrt (|α| / 2), Real.sqrt_pos.mpr (div_pos (abs_pos.mpr hα.ne) two_pos), ?_⟩
  · rintro ⟨ν, hν⟩
    nlinarith [sq_nonneg ν]
  · rw [Real.sq_sqrt (div_nonneg (abs_nonneg α) two_pos.le)]; ring

/-- Discrepancy 7 (`KCbound.tex:815`): on $D = 3$ with $b_1 = 1, b_2 = 2$,
$\langle \mathcal{O}_1 | \mathbb{L}^3(\mathcal{K}) | \mathcal{O}_0 \rangle =
+2 b_1 f(0) = 4 \ne -4$. -/
theorem erratum_L3_sign_L815 :
    let b : ℕ → ℝ := fun n ↦ if n = 1 then 1 else if n = 2 then 2 else 0
    IsStrictLanczosSeq (3 : ℕ∞) b ∧
    lanczosSecondDiff b 0 = 2 ∧
    ⟪ketFin 3 1, adKFin 3 b 3 (ketFin 3 0)⟫_ℂ = ((2 * b 1 * lanczosSecondDiff b 0 : ℝ) : ℂ) ∧
    ⟪ketFin 3 1, adKFin 3 b 3 (ketFin 3 0)⟫_ℂ = (4 : ℂ) ∧
    ⟪ketFin 3 1, adKFin 3 b 3 (ketFin 3 0)⟫_ℂ ≠ -((2 * b 1 * lanczosSecondDiff b 0 : ℝ) : ℂ) := by
  dsimp only
  let b : ℕ → ℝ := fun n ↦ if n = 1 then 1 else if n = 2 then 2 else 0
  have hb : IsStrictLanczosSeq (3 : ℕ∞) b := by
    rw [isStrictLanczosSeq_iff, isLanczosSeq_iff]
    refine ⟨⟨by simp [b], fun n ↦ ?_, fun n hn ↦ ?_⟩, fun n hn1 hnD ↦ ?_⟩
    · dsimp [b]; split_ifs <;> norm_num
    · have hge : 3 ≤ n := by exact_mod_cast hn
      simp [b, show n ≠ 1 by omega, show n ≠ 2 by omega]
    · have hlt : n < 3 := by exact_mod_cast hnD
      rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl <;> simp [b]
  have hf0 : lanczosSecondDiff b 0 = 2 := by simp [lanczosSecondDiff_apply, b]; norm_num
  have hin := adKFin_three_inner hb.toIsLanczosSeq (n := 0) (by decide)
  have h1 : (⟨0 + 1, by decide⟩ : Fin 3) = 1 := rfl
  have h0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  rw [h1, h0] at hin
  refine ⟨hb, hf0, hin, ?_, ?_⟩
  · rw [hin, hf0]; simp [b]; norm_num
  · rw [hin, hf0]; simp [b]; norm_num

/-- Discrepancy 8 (`KCbound.tex:824`): at $D = 4, n = 1, m = 2$, $n \le D - 3$ and
$m \le D - 1$ hold while $n + m + 2 = 5 \ge D$ exceeds the matrix dimension of `adKFin D b`;
under the sharp condition $n + m + 3 \le D$, `adKFin_eq_LRec` identifies the matrix entry with
`LRec b n m`. -/
theorem erratum_lemma_index_bound_L824 :
    (1 : ℕ) ≤ 4 - 3 ∧ (2 : ℕ) ≤ 4 - 1 ∧ ¬ (1 + 2 + 2 < 4) ∧
      ∀ (D n m : ℕ) {b : ℕ → ℝ} (_hb : IsLanczosSeq (D : ℕ∞) b) (h : n + m + 3 ≤ D),
        ⟪ketFin D ⟨n + m + 2, by omega⟩, adKFin D b (n + 4) (ketFin D ⟨m, by omega⟩)⟫_ℂ =
          (LRec b n m : ℂ) := by
  exact ⟨by decide, by decide, by decide, fun _ n m _ hb h ↦ adKFin_eq_LRec hb n m (by omega)⟩

/-- Discrepancy 9 (`KCbound.tex:863`, `871`): without strict positivity $b_j > 0$,
$L(n, 0) = 0$ for all $n + 3 \le D$ can hold while $g(0) \ne 0$ and quadratic growth fails. -/
theorem erratum_prop2_zero_bn_L863 :
    let b : ℕ → ℝ := fun n ↦ if n = 2 then 1 else if n = 3 then 2 else 0
    IsLanczosSeq (4 : ℕ∞) b ∧
    (∀ n : ℕ, n + 3 ≤ 4 → LRec b n 0 = 0) ∧
    gSeq b 0 ≠ 0 ∧
    ¬ ∃ α γ : ℝ, IsQuadraticLanczos (4 : ℕ∞) b α γ := by
  dsimp only
  let b : ℕ → ℝ := fun n ↦ if n = 2 then 1 else if n = 3 then 2 else 0
  have hb : IsLanczosSeq (4 : ℕ∞) b := by
    rw [isLanczosSeq_iff]
    refine ⟨by simp [b], fun n ↦ ?_, fun n hn ↦ ?_⟩
    · dsimp [b]; split_ifs <;> norm_num
    · have hge : 4 ≤ n := by exact_mod_cast hn
      simp [b, show n ≠ 2 by omega, show n ≠ 3 by omega]
  have hL : ∀ n : ℕ, n + 3 ≤ 4 → LRec b n 0 = 0 := fun n hn ↦ by
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · simp [LRec_zero, b]
    · simp [LRec_succ, LRec_zero, b]
  have hg0 : gSeq b 0 ≠ 0 := by simp [gSeq_apply, lanczosSecondDiff_apply, b]; norm_num
  have hno : ¬ ∃ α γ : ℝ, IsQuadraticLanczos (4 : ℕ∞) b α γ := by
    rintro ⟨α, γ, hq⟩
    rw [isQuadraticLanczos_iff] at hq
    have h0 := hq 0 (by norm_num)
    have h1 := hq 1 (by norm_num)
    have h2 := hq 2 (by norm_num)
    simp only [b, Nat.zero_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, ↓reduceIte,
      show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 3 by decide,
      show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 3 by decide,
      show (3 : ℕ) ≠ 2 by decide] at h0 h1 h2
    linarith
  exact ⟨hb, hL, hg0, hno⟩

/-- Discrepancy 10 (`KCbound.tex:896`): `lemma 2` for even powers fails at $n = 0$ whenever
$\gamma \ne 0$, witnessed on $D = 2$ (`su2Lanczos 1 1`, $\alpha = -4, \gamma = 2$). -/
theorem erratum_lemma2_n_eq_zero_L896 :
    let b := su2Lanczos 1 1
    IsComplexityAlgebraClosedFin 2 b (-4) 2 ∧
    adKFin 2 b 0 ≠ ((-4 : ℝ)⁻¹ : ℂ) • ((-4 : ℂ) • complexityOpFin 2 + (2 : ℂ) • LinearMap.id) := by
  dsimp only
  have hcl : IsComplexityAlgebraClosedFin 2 (su2Lanczos 1 1) (-4) 2 := by
    simpa using isComplexityAlgebraClosedFin_su2Lanczos 1 1
  refine ⟨hcl, ?_⟩
  intro heq
  have h0 := congrArg (fun T : KrylovSpaceFin 2 →ₗ[ℂ] KrylovSpaceFin 2 ↦
    (T (ketFin 2 0)).ofLp 0) heq
  simp only [adKFin_zero, complexityOpFin_ketFin, Fin.val_zero, Nat.cast_zero, zero_smul,
    PiLp.zero_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
    PiLp.smul_apply, PiLp.add_apply, ketFin_ofLp, ↓reduceIte, smul_eq_mul, mul_zero,
    mul_one, zero_add] at h0
  norm_num at h0

/-- Discrepancy 11 (`KCbound.tex:921, 928`):
1. Missing $i$ in Eq. (921): on $D = 2$ (`su2Lanczos 1 1`, $\alpha = -4, \gamma = 2$) at
   $t = \pi / 4$, the back-evolved deviation vector equals
   $i \frac{\sin(2t)}{2}|\mathcal{O}_1\rangle = \frac{i}{2}|\mathcal{O}_1\rangle \ne
   \frac{\sin(2t)}{2}|\mathcal{O}_1\rangle$.
2. Missing $t$ in Eq. (928): at $t = 0$, the repaired $\alpha = 0$ deviation expansion vanishes,
   whereas the missing-$t$ expression $i b_1 |\mathcal{O}_1\rangle$ is nonzero when $b_1 \ne 0$. -/
theorem erratum_eq921_eq928_L921_L928 :
    (let b := su2Lanczos 1 1
     let t := Real.pi / 4
     evolveFin 2 b (-t) (complexityOpFin 2 (krylovStateFin 2 b (by omega) t) -
       (krylovComplexityFin 2 b (by omega) t : ℂ) • krylovStateFin 2 b (by omega) t) =
       (Complex.I * ((Real.sin (2 * t) / 2 : ℝ) : ℂ)) • ketFin 2 1 ∧
     (Complex.I * ((Real.sin (2 * t) / 2 : ℝ) : ℂ)) • ketFin 2 1 =
       (Complex.I / 2) • ketFin 2 1 ∧
     (Complex.I * ((Real.sin (2 * t) / 2 : ℝ) : ℂ)) • ketFin 2 1 ≠
       ((Real.sin (2 * t) / 2 : ℝ) : ℂ) • ketFin 2 1) ∧
    (∀ (D : ℕ) (hD : 2 ≤ D) (b : ℕ → ℝ), b 1 ≠ 0 →
      let γ : ℝ := 2 * b 1 ^ 2
      let t : ℝ := 0
      ((-(γ / 2) * t ^ 2 + (γ / 2) * t ^ 2 : ℝ) : ℂ) • ketFin D ⟨0, by omega⟩ +
        (Complex.I * (t : ℂ)) • conjugateOpFin D b (ketFin D ⟨0, by omega⟩) = 0 ∧
      (0 : KrylovSpaceFin D) ≠ Complex.I • ((b 1 : ℂ) • ketFin D ⟨1, by omega⟩)) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    have hcl : IsComplexityAlgebraClosedFin 2 (su2Lanczos 1 1) (-4) 2 := by
      simpa using isComplexityAlgebraClosedFin_su2Lanczos 1 1
    have hback := backEvolved_closed_fin (by omega : 0 < 2) hcl (Real.pi / 4)
    have hker : closedKernelScalar (-4) (Real.pi / 4) = Real.sin (2 * (Real.pi / 4)) / 2 := by
      rw [closedKernelScalar_def, ite_eq_left (by norm_num : (-4 : ℝ) < 0)]
      have hsq : Real.sqrt (-(-4 : ℝ)) = 2 := by
        rw [neg_neg, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq]
    have hB : conjugateOpFin 2 (su2Lanczos 1 1) (ketFin 2 0) = ketFin 2 1 := by
      rw [conjugateOpFin_ketFin]
      simp
    have hsin : Real.sin (2 * (Real.pi / 4)) / 2 = 1 / 2 := by
      rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have h0 : (⟨0, (by omega : 0 < 2)⟩ : Fin 2) = 0 := rfl
    rw [hker, h0, hB] at hback
    refine ⟨hback, ?_, ?_⟩
    · rw [hsin]; push_cast; ring_nf
    · intro heq
      have h1 := congrArg (fun ψ : KrylovSpaceFin 2 ↦ ψ.ofLp 1) heq
      simp only [PiLp.smul_apply, ketFin_ofLp, ↓reduceIte, smul_eq_mul, mul_one, hsin] at h1
      have him := congrArg Complex.im h1
      norm_num at him
  · intro D hD b hb1
    dsimp only
    refine ⟨by simp, fun hzero ↦ ?_⟩
    have h1 := congrArg (fun ψ : KrylovSpaceFin D ↦ ψ.ofLp ⟨1, by omega⟩) hzero
    simp only [PiLp.zero_apply, PiLp.smul_apply, ketFin_ofLp, ↓reduceIte, smul_eq_mul,
      mul_one] at h1
    have hprod : (b 1 : ℂ) = 0 := (mul_eq_zero.mp h1.symm).resolve_left Complex.I_ne_zero
    exact hb1 (Complex.ofReal_eq_zero.mp hprod)

end

end Papers.arxiv_2202_05006
