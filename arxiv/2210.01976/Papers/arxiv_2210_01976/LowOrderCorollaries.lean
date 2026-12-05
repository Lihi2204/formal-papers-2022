module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flank D. M. Bezerra, Lucas A. Santos, "An
   extended version of the Cayley-Hamilton-Ziebur Theorem", arXiv:2210.01976,
   https://arxiv.org/abs/2210.01976. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_01976.ExtendedZiebur

import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton

/-!
# Low-Order Semilinear Corollaries ($n = 2, 3$) of the Extended Cayley–Hamilton–Ziebur Theorem

This module formalizes the two-dimensional and three-dimensional structured-forcing corollaries of
the extended Cayley–Hamilton–Ziebur theorem from Flank D. M. Bezerra and Lucas A. Santos,
*"An extended version of the Cayley-Hamilton-Ziebur Theorem"* (`arXiv:2210.01976v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_01976.secondRowForcing2`, `Papers.arxiv_2210_01976.secondRowForcing2Real`,
  `Papers.arxiv_2210_01976.thirdRowForcing3`, `Papers.arxiv_2210_01976.thirdRowForcing3Real`
* `Papers.arxiv_2210_01976.corol1_vector_fin_two`,
  `Papers.arxiv_2210_01976.IsScalarSecondOrderCauchySol`,
  `Papers.arxiv_2210_01976.corol1_scalar_first_component`,
  `Papers.arxiv_2210_01976.eqOn_Ici_of_isScalarSecondOrderCauchySol`,
  `Papers.arxiv_2210_01976.corol1_real_vector_and_scalar`
* `Papers.arxiv_2210_01976.corol2_vector_fin_three`,
  `Papers.arxiv_2210_01976.corol2InitSecondDeriv`,
  `Papers.arxiv_2210_01976.IsScalarThirdOrderCauchySol`,
  `Papers.arxiv_2210_01976.corol2_scalar_first_component`,
  `Papers.arxiv_2210_01976.eqOn_Ici_of_isScalarThirdOrderCauchySol`,
  `Papers.arxiv_2210_01976.corol2_real_vector_and_scalar`
* `Papers.arxiv_2210_01976.corol2_printed_p1_vector_counterexample`,
  `Papers.arxiv_2210_01976.corol2_printed_init_x02_coeff_counterexample`,
  `Papers.arxiv_2210_01976.corol2_printed_init_tau_zero_counterexample`

## Source correspondence

* `main.tex`, Corollary 2.5 (`\label{Corol1}`, lines 256–296):
  `secondRowForcing2`, `secondRowForcing2Real`, `corol1_vector_fin_two`,
  `IsScalarSecondOrderCauchySol`, `corol1_scalar_first_component`,
  `eqOn_Ici_of_isScalarSecondOrderCauchySol`, `corol1_real_vector_and_scalar`.
* `main.tex`, Corollary 2.6 (`\label{Co3}`, lines 300–345):
  `thirdRowForcing3`, `thirdRowForcing3Real`, `corol2_vector_fin_three`, `corol2InitSecondDeriv`,
  `IsScalarThirdOrderCauchySol`, `corol2_scalar_first_component`,
  `eqOn_Ici_of_isScalarThirdOrderCauchySol`, `corol2_real_vector_and_scalar`.

## Formalization Notes

* Corollary 2.6 (`\label{Co3}`, line 301) assumes $F \in C^1$, whereas $t \mapsto F(t, X(t))$ is
  differentiated twice and $X$ three times; `corol2_vector_fin_three` and
  `corol2_scalar_first_component` use sharp `ContDiff ℝ 2 f` (while uniqueness
  `eqOn_Ici_of_isScalarThirdOrderCauchySol_of_contDiff_one` holds under `ContDiff ℝ 1 f`).
* Corollary 2.6 (lines 313, 335, 341) prints $p_{1, A}(A)$ as
  $A + \frac{1}{2}[\mathrm{tr}(A)^2 - \mathrm{tr}(A^2)] I$ instead of $A - \mathrm{tr}(A) I$;
  refuted by `corol2_printed_p1_vector_counterexample` and repaired in `corol2_vector_fin_three`.
* Corollary 2.6 (line 325) prints $\alpha_{11}\alpha_{22}$ instead of $\alpha_{11}\alpha_{12}$ in
  $x''(\tau)$; refuted by `corol2_printed_init_x02_coeff_counterexample`.
* Corollary 2.6 (line 326) prints $+\alpha_{13} f(0, x_{01})$ instead of
  $+\alpha_{13} f(\tau, x_{01})$ in $x''(\tau)$; refuted by
  `corol2_printed_init_tau_zero_counterexample`.
-/

public section

open scoped ContDiff Matrix Topology

namespace Papers.arxiv_2210_01976

private lemma charpoly_coeff_self_fin {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (A : Matrix (Fin n) (Fin n) R) : A.charpoly.coeff n = 1 := by
  have hlc : A.charpoly.coeff A.charpoly.natDegree = 1 := A.charpoly_monic
  rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hlc

private lemma charpoly_coeff_sub_eq_charpolyRev {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) {k : ℕ} (hk : k ≤ n) :
    A.charpoly.coeff (n - k) = A.charpolyRev.coeff k := by
  have hk' : k ≤ Fintype.card (Fin n) := by simpa using hk
  rw [A.charpolyRev_eq_reflect, Polynomial.coeff_reflect, Polynomial.revAt_le hk', Fintype.card_fin]

private lemma charpolyRev_coeff_one {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) : A.charpolyRev.coeff 1 = -A.trace := by
  simpa only [Nat.cast_one, one_mul, Finset.sum_range_one, Nat.sub_self,
    Matrix.coeff_charpolyRev_zero, zero_add, pow_one] using A.mul_coeff_charpolyRev_eq_neg_sum 1

private lemma charpolyRev_coeff_two {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (A : Matrix (Fin n) (Fin n) K) :
    A.charpolyRev.coeff 2 = (1 / 2 : K) * (A.trace ^ 2 - (A ^ 2).trace) := by
  have h := A.mul_coeff_charpolyRev_eq_neg_sum 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  change (2 : K) * A.charpolyRev.coeff 2 =
      -(A.charpolyRev.coeff 1 * (A ^ 1).trace + A.charpolyRev.coeff 0 * (A ^ 2).trace) at h
  rw [charpolyRev_coeff_one, Matrix.coeff_charpolyRev_zero, pow_one, one_mul] at h
  linear_combination (1 / 2 : K) * h

private lemma charpoly_coeffs_fin_two (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A.charpoly.coeff 2 = 1 ∧ A.charpoly.coeff 1 = -A.trace ∧ A.charpoly.coeff 0 = A.det := by
  refine ⟨charpoly_coeff_self_fin A,
    by rw [charpoly_coeff_sub_eq_charpolyRev A (k := 1) (by decide), charpolyRev_coeff_one], ?_⟩
  have hd := Matrix.det_eq_sign_charpoly_coeff A; rw [Fintype.card_fin] at hd
  linear_combination -hd

private lemma charpoly_coeffs_fin_three (A : Matrix (Fin 3) (Fin 3) ℂ) :
    A.charpoly.coeff 3 = 1 ∧ A.charpoly.coeff 2 = -A.trace ∧
      A.charpoly.coeff 1 = (1 / 2 : ℂ) * (A.trace ^ 2 - (A ^ 2).trace) ∧
      A.charpoly.coeff 0 = -A.det := by
  refine ⟨charpoly_coeff_self_fin A,
    by rw [charpoly_coeff_sub_eq_charpolyRev A (k := 1) (by decide), charpolyRev_coeff_one],
    by rw [charpoly_coeff_sub_eq_charpolyRev A (k := 2) (by decide), charpolyRev_coeff_two], ?_⟩
  have hd := Matrix.det_eq_sign_charpoly_coeff A; rw [Fintype.card_fin] at hd
  linear_combination hd

private noncomputable def rowZeroMulVecCLM {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℂ) : (Fin n → ℂ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) (0 : Fin n)).comp
    (LinearMap.toContinuousLinearMap ((Matrix.mulVecLin A).restrictScalars ℝ))

@[simp] private lemma rowZeroMulVecCLM_apply {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) : rowZeroMulVecCLM A v = (A *ᵥ v) 0 := rfl

private noncomputable def complexifyVecCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i ↦
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)

@[simp] private lemma complexifyVecCLM_apply (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    complexifyVecCLM n v i = (v i : ℂ) := rfl

private noncomputable def reVecCLM (n : ℕ) : (Fin n → ℂ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) i)

@[simp] private lemma reVecCLM_apply (n : ℕ) (v : Fin n → ℂ) (i : Fin n) :
    reVecCLM n v i = (v i).re := rfl

@[simp] private lemma reVecCLM_complexifyVecCLM (n : ℕ) (v : Fin n → ℝ) :
    reVecCLM n (complexifyVecCLM n v) = v := by ext i; simp

private lemma complexifyVecCLM_injective (n : ℕ) : Function.Injective (complexifyVecCLM n) :=
  fun _ _ h ↦ by simpa using congr_arg (reVecCLM n) h

private lemma ofReal_smul_complexifyVec {n : ℕ} (c : ℝ) (v : Fin n → ℝ) :
    (c : ℂ) • complexifyVecCLM n v = complexifyVecCLM n (c • v) := by ext i; simp

private def liftRealScalar (f : ℝ × ℝ → ℝ) (p : ℝ × ℂ) : ℂ := (f (p.1, p.2.re) : ℂ)

@[simp] private lemma liftRealScalar_ofReal (f : ℝ × ℝ → ℝ) (t x : ℝ) :
    liftRealScalar f (t, (x : ℂ)) = (f (t, x) : ℂ) := by simp [liftRealScalar]

private lemma contDiff_liftRealScalar {m : ℕ∞ω} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ m f) :
    ContDiff ℝ m (liftRealScalar f) :=
  Complex.ofRealCLM.contDiff.comp
    (hf.comp (contDiff_fst.prodMk (Complex.reCLM.contDiff.comp contDiff_snd)))

private lemma contDiff_snd_apply {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ∞ω} (i : Fin n) : ContDiff ℝ m (fun p : ℝ × (Fin n → E) ↦ p.2 i) := by
  let proj : (Fin n → E) →L[ℝ] E := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i
  simpa only [Function.comp_def, proj, ContinuousLinearMap.proj_apply] using
    proj.contDiff.comp (contDiff_snd (n := m))

private lemma hasDerivWithinAt_pi_apply {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Y : ℝ → Fin n → E} {V : Fin n → E} {S : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt Y V S t) (i : Fin n) :
    HasDerivWithinAt (fun s ↦ Y s i) (V i) S t := by
  let proj : (Fin n → E) →L[ℝ] E := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i
  simpa only [Function.comp_def, proj, ContinuousLinearMap.proj_apply] using
    proj.hasFDerivAt.comp_hasDerivWithinAt t h

private lemma contDiffOn_pi_apply {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ∞ω} {Y : ℝ → Fin n → E} {S : Set ℝ} (h : ContDiffOn ℝ m Y S) (i : Fin n) :
    ContDiffOn ℝ m (fun s ↦ Y s i) S := by
  let proj : (Fin n → E) →L[ℝ] E := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i
  simpa only [Function.comp_def, proj, ContinuousLinearMap.proj_apply] using
    proj.contDiff.comp_contDiffOn h

private lemma hasDerivAt_fin_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : ℝ → Fin 2 → E} {V : Fin 2 → E} {t : ℝ}
    (h0 : HasDerivAt (fun s ↦ Y s 0) (V 0) t) (h1 : HasDerivAt (fun s ↦ Y s 1) (V 1) t) :
    HasDerivAt Y V t := by
  rw [hasDerivAt_pi]; intro i; fin_cases i; exacts [h0, h1]

private lemma hasDerivAt_fin_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : ℝ → Fin 3 → E} {V : Fin 3 → E} {t : ℝ}
    (h0 : HasDerivAt (fun s ↦ Y s 0) (V 0) t) (h1 : HasDerivAt (fun s ↦ Y s 1) (V 1) t)
    (h2 : HasDerivAt (fun s ↦ Y s 2) (V 2) t) : HasDerivAt Y V t := by
  rw [hasDerivAt_pi]; intro i; fin_cases i; exacts [h0, h1, h2]

private lemma iteratedDeriv_clm_comp_of_contDiffAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {g : ℝ → E}
    {m : ℕ∞ω} {t : ℝ} (hg : ContDiffAt ℝ m g t) {k : ℕ} (hk : (k : ℕ∞ω) ≤ m) :
    iteratedDeriv k (fun s ↦ L (g s)) t = L (iteratedDeriv k g t) := by
  change iteratedDeriv k (L ∘ g) t = L (iteratedDeriv k g t)
  simp only [iteratedDeriv, L.iteratedFDeriv_comp_left hg hk,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]

private lemma iteratedDeriv_ofReal_comp {g : ℝ → ℝ} {m : ℕ∞ω} {t : ℝ}
    (hg : ContDiffAt ℝ m g t) {k : ℕ} (hk : (k : ℕ∞ω) ≤ m) :
    iteratedDeriv k (fun s ↦ (g s : ℂ)) t = Complex.ofReal (iteratedDeriv k g t) :=
  iteratedDeriv_clm_comp_of_contDiffAt Complex.ofRealCLM hg hk

private lemma deriv_ofReal_comp {g : ℝ → ℝ} {m : ℕ∞ω} {t : ℝ}
    (hg : ContDiffAt ℝ m g t) (hk : (1 : ℕ∞ω) ≤ m) :
    deriv (fun s ↦ (g s : ℂ)) t = Complex.ofReal (deriv g t) := by
  simpa only [iteratedDeriv_one] using iteratedDeriv_ofReal_comp hg (k := 1) hk

private lemma deriv_complexifyVec {n : ℕ} {Y : ℝ → Fin n → ℝ} {m : ℕ∞ω} {t : ℝ}
    (hY : ContDiffAt ℝ m Y t) (hk : (1 : ℕ∞ω) ≤ m) :
    deriv (fun s ↦ complexifyVecCLM n (Y s)) t = complexifyVecCLM n (deriv Y t) := by
  simpa only [iteratedDeriv_one] using
    iteratedDeriv_clm_comp_of_contDiffAt (complexifyVecCLM n) hY (k := 1) hk

private lemma map_ofReal_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    A.map Complex.ofReal *ᵥ complexifyVecCLM n v = complexifyVecCLM n (A *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct]

private lemma map_ofReal_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (A.map Complex.ofReal).trace = (A.trace : ℂ) := by simp [Matrix.trace]

private lemma map_ofReal_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (A.map Complex.ofReal).det = (A.det : ℂ) := by
  simpa using (RingHom.map_det (algebraMap ℝ ℂ) A).symm

private lemma map_ofReal_sq_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ((A.map Complex.ofReal) ^ 2).trace = ((A ^ 2).trace : ℂ) := by
  have hpow : (A.map Complex.ofReal) ^ 2 = (A ^ 2).map Complex.ofReal := by
    ext i j; simp [sq, Matrix.mul_apply]
  rw [hpow, map_ofReal_trace]

private lemma hasDerivWithinAt_Ici_of_cont_derivWithin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {τ : ℝ} {g : ℝ → E} (hg_cont : ContinuousOn g (Set.Ici τ))
    (hdg_cont : ContinuousOn (derivWithin g (Set.Ici τ)) (Set.Ici τ))
    (hg_diff : ∀ t > τ, DifferentiableAt ℝ g t) :
    ∀ t ∈ Set.Ici τ, HasDerivWithinAt g (derivWithin g (Set.Ici τ) t) (Set.Ici τ) t := by
  intro t ht
  rcases lt_or_eq_of_le (Set.mem_Ici.mp ht) with hlt | rfl
  · rw [derivWithin_of_mem_nhds (Ici_mem_nhds hlt)]
    exact (hg_diff t hlt).hasDerivAt.hasDerivWithinAt
  · have hlim_d : Filter.Tendsto (deriv g) (𝓝[>] τ) (𝓝 (derivWithin g (Set.Ici τ) τ)) :=
      ((hdg_cont τ (Set.mem_Ici.mpr le_rfl)).mono Set.Ioi_subset_Ici_self).congr'
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦
          derivWithin_of_mem_nhds (Ici_mem_nhds hs))
    exact hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun s hs ↦ (hg_diff s hs).differentiableWithinAt)
      ((hg_cont τ (Set.mem_Ici.mpr le_rfl)).mono Set.Ioi_subset_Ici_self)
      self_mem_nhdsWithin hlim_d

private lemma derivWithin_ofReal_eq_on_Ici {τ : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ici τ))
    (hdg_cont : ContinuousOn (derivWithin g (Set.Ici τ)) (Set.Ici τ))
    (hg_diff : ∀ t > τ, DifferentiableAt ℝ g t) :
    ∀ t ∈ Set.Ici τ, derivWithin (fun s ↦ (g s : ℂ)) (Set.Ici τ) t =
      Complex.ofReal (derivWithin g (Set.Ici τ) t) := fun t ht ↦ by
  have hcomp : HasDerivWithinAt (fun s ↦ (g s : ℂ))
      (Complex.ofReal (derivWithin g (Set.Ici τ) t)) (Set.Ici τ) t := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t
        (hasDerivWithinAt_Ici_of_cont_derivWithin hg_cont hdg_cont hg_diff t ht)
  exact hcomp.derivWithin (uniqueDiffOn_Ici τ t ht)

private lemma derivWithin_re_eq_on_Ici {τ : ℝ} {g : ℝ → ℂ}
    (hg_cont : ContinuousOn g (Set.Ici τ))
    (hdg_cont : ContinuousOn (derivWithin g (Set.Ici τ)) (Set.Ici τ))
    (hg_diff : ∀ t > τ, DifferentiableAt ℝ g t) :
    ∀ t ∈ Set.Ici τ, derivWithin (fun s ↦ (g s).re) (Set.Ici τ) t =
      (derivWithin g (Set.Ici τ) t).re := fun t ht ↦ by
  have hcomp : HasDerivWithinAt (fun s ↦ (g s).re)
      (derivWithin g (Set.Ici τ) t).re (Set.Ici τ) t := by
    simpa only [Function.comp_def, Complex.reCLM_apply] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t
        (hasDerivWithinAt_Ici_of_cont_derivWithin hg_cont hdg_cont hg_diff t ht)
  exact hcomp.derivWithin (uniqueDiffOn_Ici τ t ht)

/-! ### 1. Structured Low-Order Nonlinearities -/

/-- Structured two-component complex forcing map $F(t, X) = [0, f(t, X_0)]^\top$. -/
def secondRowForcing2 (f : ℝ × ℂ → ℂ) (p : ℝ × (Fin 2 → ℂ)) : Fin 2 → ℂ := ![0, f (p.1, p.2 0)]

/-- Function-level defining identity for `secondRowForcing2`. -/
theorem secondRowForcing2_def (f : ℝ × ℂ → ℂ) :
    secondRowForcing2 f = fun p ↦ ![0, f (p.1, p.2 0)] := by rfl

/-- First coordinate of `secondRowForcing2` vanishes identically. -/
@[simp, grind =] theorem secondRowForcing2_zero (f : ℝ × ℂ → ℂ) (p : ℝ × (Fin 2 → ℂ)) :
    secondRowForcing2 f p 0 = 0 := by rfl

/-- Second coordinate of `secondRowForcing2` evaluates `f` at `(p.1, p.2 0)`. -/
@[simp, grind =] theorem secondRowForcing2_one (f : ℝ × ℂ → ℂ) (p : ℝ × (Fin 2 → ℂ)) :
    secondRowForcing2 f p 1 = f (p.1, p.2 0) := by rfl

/-- `ContDiff` regularity transfers from scalar `f` to `secondRowForcing2 f`. -/
theorem contDiff_secondRowForcing2 {m : ℕ∞ω} {f : ℝ × ℂ → ℂ} (hf : ContDiff ℝ m f) :
    ContDiff ℝ m (secondRowForcing2 f) := by
  rw [contDiff_pi]; intro i; fin_cases i
  exacts [contDiff_const, hf.comp (contDiff_fst.prodMk (contDiff_snd_apply 0))]

/-- Structured two-component real forcing map $F(t, X) = [0, f(t, X_0)]^\top$. -/
def secondRowForcing2Real (f : ℝ × ℝ → ℝ) (p : ℝ × (Fin 2 → ℝ)) : Fin 2 → ℝ := ![0, f (p.1, p.2 0)]

/-- Function-level defining identity for `secondRowForcing2Real`. -/
theorem secondRowForcing2Real_def (f : ℝ × ℝ → ℝ) :
    secondRowForcing2Real f = fun p ↦ ![0, f (p.1, p.2 0)] := by rfl

/-- First coordinate of `secondRowForcing2Real` vanishes identically. -/
@[simp, grind =] theorem secondRowForcing2Real_zero (f : ℝ × ℝ → ℝ) (p : ℝ × (Fin 2 → ℝ)) :
    secondRowForcing2Real f p 0 = 0 := by rfl

/-- Second coordinate of `secondRowForcing2Real` evaluates `f` at `(p.1, p.2 0)`. -/
@[simp, grind =] theorem secondRowForcing2Real_one (f : ℝ × ℝ → ℝ) (p : ℝ × (Fin 2 → ℝ)) :
    secondRowForcing2Real f p 1 = f (p.1, p.2 0) := by rfl

/-- `ContDiff` regularity transfers from real scalar `f` to `secondRowForcing2Real f`. -/
theorem contDiff_secondRowForcing2Real {m : ℕ∞ω} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ m f) :
    ContDiff ℝ m (secondRowForcing2Real f) := by
  rw [contDiff_pi]; intro i; fin_cases i
  exacts [contDiff_const, hf.comp (contDiff_fst.prodMk (contDiff_snd_apply 0))]

/-- Structured three-component complex forcing map $F(t, X) = [0, 0, f(t, X_0)]^\top$. -/
def thirdRowForcing3 (f : ℝ × ℂ → ℂ) (p : ℝ × (Fin 3 → ℂ)) : Fin 3 → ℂ := ![0, 0, f (p.1, p.2 0)]

/-- Function-level defining identity for `thirdRowForcing3`. -/
theorem thirdRowForcing3_def (f : ℝ × ℂ → ℂ) :
    thirdRowForcing3 f = fun p ↦ ![0, 0, f (p.1, p.2 0)] := by rfl

/-- First coordinate of `thirdRowForcing3` vanishes identically. -/
@[simp, grind =] theorem thirdRowForcing3_zero (f : ℝ × ℂ → ℂ) (p : ℝ × (Fin 3 → ℂ)) :
    thirdRowForcing3 f p 0 = 0 := by rfl

/-- Second coordinate of `thirdRowForcing3` vanishes identically. -/
@[simp, grind =] theorem thirdRowForcing3_one (f : ℝ × ℂ → ℂ) (p : ℝ × (Fin 3 → ℂ)) :
    thirdRowForcing3 f p 1 = 0 := by rfl

/-- Third coordinate (`2 : Fin 3`) of `thirdRowForcing3` evaluates `f` at `(p.1, p.2 0)`. -/
@[simp, grind =] theorem thirdRowForcing3_two (f : ℝ × ℂ → ℂ) (p : ℝ × (Fin 3 → ℂ)) :
    thirdRowForcing3 f p 2 = f (p.1, p.2 0) := by rfl

/-- `ContDiff` regularity transfers from scalar `f` to `thirdRowForcing3 f`. -/
theorem contDiff_thirdRowForcing3 {m : ℕ∞ω} {f : ℝ × ℂ → ℂ} (hf : ContDiff ℝ m f) :
    ContDiff ℝ m (thirdRowForcing3 f) := by
  rw [contDiff_pi]; intro i; fin_cases i
  exacts [contDiff_const, contDiff_const, hf.comp (contDiff_fst.prodMk (contDiff_snd_apply 0))]

/-- Structured three-component real forcing map $F(t, X) = [0, 0, f(t, X_0)]^\top$. -/
def thirdRowForcing3Real (f : ℝ × ℝ → ℝ) (p : ℝ × (Fin 3 → ℝ)) : Fin 3 → ℝ :=
  ![0, 0, f (p.1, p.2 0)]

/-- Function-level defining identity for `thirdRowForcing3Real`. -/
theorem thirdRowForcing3Real_def (f : ℝ × ℝ → ℝ) :
    thirdRowForcing3Real f = fun p ↦ ![0, 0, f (p.1, p.2 0)] := by rfl

/-- First coordinate of `thirdRowForcing3Real` vanishes identically. -/
@[simp, grind =] theorem thirdRowForcing3Real_zero (f : ℝ × ℝ → ℝ) (p : ℝ × (Fin 3 → ℝ)) :
    thirdRowForcing3Real f p 0 = 0 := by rfl

/-- Second coordinate of `thirdRowForcing3Real` vanishes identically. -/
@[simp, grind =] theorem thirdRowForcing3Real_one (f : ℝ × ℝ → ℝ) (p : ℝ × (Fin 3 → ℝ)) :
    thirdRowForcing3Real f p 1 = 0 := by rfl

/-- Third coordinate (`2 : Fin 3`) of `thirdRowForcing3Real` evaluates `f` at `(p.1, p.2 0)`. -/
@[simp, grind =] theorem thirdRowForcing3Real_two (f : ℝ × ℝ → ℝ) (p : ℝ × (Fin 3 → ℝ)) :
    thirdRowForcing3Real f p 2 = f (p.1, p.2 0) := by rfl

/-- `ContDiff` regularity transfers from real scalar `f` to `thirdRowForcing3Real f`. -/
theorem contDiff_thirdRowForcing3Real {m : ℕ∞ω} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ m f) :
    ContDiff ℝ m (thirdRowForcing3Real f) := by
  rw [contDiff_pi]; intro i; fin_cases i
  exacts [contDiff_const, contDiff_const, hf.comp (contDiff_fst.prodMk (contDiff_snd_apply 0))]

/-! ### 2. Second-Order Semilinear Reduction and Uniqueness ($n = 2$) -/

/-- **Vector second-order reduction ($n = 2$)**: if $f : \mathbb{R} \times \mathbb{C} \to
\mathbb{C}$ is $C^1$ and $X$ solves `IsSemilinearCauchySol A (secondRowForcing2 f) τ X₀ X`, then
$X$ is $C^2$ on $(\tau, \infty)$ and satisfies
$X''(t) - \mathrm{tr}(A) X'(t) + \det(A) X(t) - \partial_t F(t, X(t)) =
(-\mathrm{tr}(A) I + A) F(t, X(t))$ on $(\tau, \infty)$ with $X(\tau) = X_0$. -/
theorem corol1_vector_fin_two {A : Matrix (Fin 2) (Fin 2) ℂ} {f : ℝ × ℂ → ℂ} {τ : ℝ}
    {X₀ : Fin 2 → ℂ} {X : ℝ → Fin 2 → ℂ} (hf : ContDiff ℝ 1 f)
    (hX : IsSemilinearCauchySol A (secondRowForcing2 f) τ X₀ X) :
    ContDiffOn ℝ 2 X (Set.Ioi τ) ∧
      ContDiffOn ℝ 1 (fun s ↦ secondRowForcing2 f (s, X s)) (Set.Ioi τ) ∧
      (∀ t > τ,
        iteratedDeriv 2 X t - A.trace • deriv X t + A.det • X t -
            deriv (fun s ↦ secondRowForcing2 f (s, X s)) t =
          (-A.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) + A) *ᵥ
            secondRowForcing2 f (t, X t)) ∧
      X τ = X₀ := by
  obtain ⟨hX_cd, hFX_cd, heq, hinit⟩ :=
    extended_cayley_hamilton_ziebur_of_le_two (by decide) le_rfl (contDiff_secondRowForcing2 hf) hX
  obtain ⟨hc2, hc1, hc0⟩ := charpoly_coeffs_fin_two A
  refine ⟨hX_cd, hFX_cd, fun t ht ↦ ?_, hinit⟩
  have ht_eq := heq t ht
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_one,
    hc0, hc1, hc2, iteratedDeriv_zero, iteratedDeriv_one, Nat.sub_zero,
    aeval_self_hornerCharpoly_zero, Matrix.one_mulVec, iteratedDeriv_one,
    aeval_self_hornerCharpoly_fin_two_one, one_smul, neg_smul] at ht_eq
  rw [← ht_eq]; abel

/-- Explicit action of $-\mathrm{tr}(A) I + A$ on `secondRowForcing2 f (t, v)`. -/
theorem neg_trace_smul_one_add_mulVec_secondRowForcing2 (A : Matrix (Fin 2) (Fin 2) ℂ)
    (f : ℝ × ℂ → ℂ) (t : ℝ) (v : Fin 2 → ℂ) :
    (-A.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) + A) *ᵥ secondRowForcing2 f (t, v) =
      ![A 0 1 * f (t, v 0), -A 0 0 * f (t, v 0)] := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply]

/-- Predicate asserting that $x : \mathbb{R} \to \mathbb{C}$ solves the scalar second-order
semilinear Cauchy problem $x''(t) - \mathrm{tr}(A) x'(t) + \det(A) x(t) = A_{0, 1} f(t, x(t))$
($t > \tau$) with $C^1$ regularity on $[\tau, \infty)$ and initial data at $\tau$. -/
def IsScalarSecondOrderCauchySol (A : Matrix (Fin 2) (Fin 2) ℂ) (f : ℝ × ℂ → ℂ)
    (τ : ℝ) (X₀ : Fin 2 → ℂ) (x : ℝ → ℂ) : Prop :=
  ContinuousOn x (Set.Ici τ) ∧ ContinuousOn (derivWithin x (Set.Ici τ)) (Set.Ici τ) ∧
    (∀ t > τ, DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ (deriv x) t ∧
      iteratedDeriv 2 x t - A.trace * deriv x t + A.det * x t = A 0 1 * f (t, x t)) ∧
    x τ = X₀ 0 ∧ derivWithin x (Set.Ici τ) τ = A 0 0 * X₀ 0 + A 0 1 * X₀ 1

/-- Definitional expansion of `IsScalarSecondOrderCauchySol`. -/
theorem isScalarSecondOrderCauchySol_def (A : Matrix (Fin 2) (Fin 2) ℂ) (f : ℝ × ℂ → ℂ)
    (τ : ℝ) (X₀ : Fin 2 → ℂ) (x : ℝ → ℂ) :
    IsScalarSecondOrderCauchySol A f τ X₀ x =
      (ContinuousOn x (Set.Ici τ) ∧ ContinuousOn (derivWithin x (Set.Ici τ)) (Set.Ici τ) ∧
        (∀ t > τ, DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ (deriv x) t ∧
          iteratedDeriv 2 x t - A.trace * deriv x t + A.det * x t = A 0 1 * f (t, x t)) ∧
        x τ = X₀ 0 ∧ derivWithin x (Set.Ici τ) τ = A 0 0 * X₀ 0 + A 0 1 * X₀ 1) := by rfl

/-- Pointwise characterization of `IsScalarSecondOrderCauchySol`. -/
@[simp, grind =] theorem isScalarSecondOrderCauchySol_iff {A : Matrix (Fin 2) (Fin 2) ℂ}
    {f : ℝ × ℂ → ℂ} {τ : ℝ} {X₀ : Fin 2 → ℂ} {x : ℝ → ℂ} :
    IsScalarSecondOrderCauchySol A f τ X₀ x ↔
      ContinuousOn x (Set.Ici τ) ∧ ContinuousOn (derivWithin x (Set.Ici τ)) (Set.Ici τ) ∧
        (∀ t > τ, DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ (deriv x) t ∧
          iteratedDeriv 2 x t - A.trace * deriv x t + A.det * x t = A 0 1 * f (t, x t)) ∧
        x τ = X₀ 0 ∧ derivWithin x (Set.Ici τ) τ = A 0 0 * X₀ 0 + A 0 1 * X₀ 1 := by rfl

/-- **First-component scalar reduction ($n = 2$)**: if $f$ is $C^1$ and $X$ solves
`IsSemilinearCauchySol A (secondRowForcing2 f) τ X₀ X`, then $x_1(t) = X_0(t)$ satisfies
`IsScalarSecondOrderCauchySol A f τ X₀ x₁`. -/
theorem corol1_scalar_first_component {A : Matrix (Fin 2) (Fin 2) ℂ} {f : ℝ × ℂ → ℂ}
    {τ : ℝ} {X₀ : Fin 2 → ℂ} {X : ℝ → Fin 2 → ℂ} (hf : ContDiff ℝ 1 f)
    (hX : IsSemilinearCauchySol A (secondRowForcing2 f) τ X₀ X) :
    IsScalarSecondOrderCauchySol A f τ X₀ (fun t ↦ X t 0) := by
  have hF : ContDiff ℝ 1 (secondRowForcing2 f) := contDiff_secondRowForcing2 hf
  obtain ⟨hX_cont, _, hX_init⟩ := isSemilinearCauchySol_iff.mp hX
  obtain ⟨hX_cd2, hFX_cd1, hvec, _⟩ := corol1_vector_fin_two hf hX
  let x₁ : ℝ → ℂ := fun t ↦ X t 0
  have hx₁_dw : ∀ t ∈ Set.Ici τ, derivWithin x₁ (Set.Ici τ) t = A 0 0 * X t 0 + A 0 1 * X t 1 :=
    fun t ht ↦ by
      rw [(hasDerivWithinAt_pi_apply
        (hasDerivWithinAt_Ici_of_isSemilinearCauchySol hF.continuous hX t ht) 0).derivWithin
        (uniqueDiffOn_Ici τ t ht)]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hdx₁_cont : ContinuousOn (derivWithin x₁ (Set.Ici τ)) (Set.Ici τ) :=
    ((continuousOn_const.mul ((continuous_apply (0 : Fin 2)).comp_continuousOn hX_cont)).add
      (continuousOn_const.mul ((continuous_apply (1 : Fin 2)).comp_continuousOn hX_cont))).congr
      hx₁_dw
  have hx₁_cd2 : ContDiffOn ℝ 2 x₁ (Set.Ioi τ) := contDiffOn_pi_apply hX_cd2 0
  refine ⟨(continuous_apply (0 : Fin 2)).comp_continuousOn hX_cont, hdx₁_cont, fun t ht ↦ ?_,
    congr_fun hX_init 0, by rw [hx₁_dw τ (Set.mem_Ici.mpr le_rfl), hX_init]⟩
  have hca2 : ContDiffAt ℝ 2 x₁ t := hx₁_cd2.contDiffAt (isOpen_Ioi.mem_nhds ht)
  refine ⟨(hca2.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).differentiableAt one_ne_zero,
    (hca2.derivWithin le_rfl).differentiableAt one_ne_zero, ?_⟩
  have hv0 := congr_fun (hvec t ht) 0
  have hdF0 : deriv (fun s ↦ secondRowForcing2 f (s, X s)) t 0 = 0 := by
    have hp := iteratedDeriv_pi_apply_of_contDiffOn isOpen_Ioi hFX_cd1 (k := 1) le_rfl ht 0
    rw [iteratedDeriv_one, iteratedDeriv_one] at hp; simpa using hp
  rw [neg_trace_smul_one_add_mulVec_secondRowForcing2] at hv0
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    hdF0, sub_zero] at hv0
  have hi2 := iteratedDeriv_pi_apply_of_contDiffOn isOpen_Ioi hX_cd2 (k := 2) le_rfl ht 0
  have hi1 := iteratedDeriv_pi_apply_of_contDiffOn isOpen_Ioi hX_cd2 (k := 1) (by decide) ht 0
  rw [iteratedDeriv_one, iteratedDeriv_one] at hi1; rwa [hi2, hi1] at hv0

/-- For a global two-sided solution $X'(t) = A X(t) + F(t, X(t))$ on $\mathbb{R}$ with
$F = \mathrm{secondRowForcing2}\, f$ and $X(\tau) = X_0$, $x_1'(\tau) = A_{0, 0} X_{0, 0} +
A_{0, 1} X_{0, 1}$. -/
theorem corol1_deriv_first_component_at_init {A : Matrix (Fin 2) (Fin 2) ℂ}
    {f : ℝ × ℂ → ℂ} {τ : ℝ} {X₀ : Fin 2 → ℂ} {X : ℝ → Fin 2 → ℂ}
    (hderiv : ∀ t : ℝ, HasDerivAt X (A *ᵥ X t + secondRowForcing2 f (t, X t)) t)
    (hinit : X τ = X₀) : deriv (fun t ↦ X t 0) τ = A 0 0 * X₀ 0 + A 0 1 * X₀ 1 := by
  rw [((hasDerivAt_pi.mp (hderiv τ)) 0).deriv, hinit]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Uniqueness for the scalar second-order Cauchy problem ($n = 2$)**: when $f$ is $C^1$, any two
solutions of `IsScalarSecondOrderCauchySol A f τ X₀` agree on $[\tau, \infty)$. -/
theorem eqOn_Ici_of_isScalarSecondOrderCauchySol {A : Matrix (Fin 2) (Fin 2) ℂ}
    {f : ℝ × ℂ → ℂ} {τ : ℝ} {X₀ : Fin 2 → ℂ} {x y : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hx : IsScalarSecondOrderCauchySol A f τ X₀ x)
    (hy : IsScalarSecondOrderCauchySol A f τ X₀ y) : Set.EqOn x y (Set.Ici τ) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![-A.det, A.trace]]
  let G : ℝ × (Fin 2 → ℂ) → (Fin 2 → ℂ) := secondRowForcing2 (fun q ↦ A 0 1 * f q)
  let Z₀ : Fin 2 → ℂ := ![X₀ 0, A 0 0 * X₀ 0 + A 0 1 * X₀ 1]
  let liftSol : (ℝ → ℂ) → ℝ → Fin 2 → ℂ := fun u t ↦ ![u t, derivWithin u (Set.Ici τ) t]
  have hG_cd : ContDiff ℝ 1 G := contDiff_secondRowForcing2 (contDiff_const.mul hf)
  have hlift : ∀ {u : ℝ → ℂ}, IsScalarSecondOrderCauchySol A f τ X₀ u →
      IsSemilinearCauchySol M G τ Z₀ (liftSol u) := by
    intro u hu
    obtain ⟨hu_cont, hdu_cont, hu_ode, hu_init0, hu_init1⟩ :=
      isScalarSecondOrderCauchySol_iff.mp hu
    rw [isSemilinearCauchySol_iff]; refine ⟨?_, ?_, ?_⟩
    · rw [continuousOn_pi]; intro i; fin_cases i; exacts [hu_cont, hdu_cont]
    · intro t ht
      obtain ⟨hd1, hd2, hode⟩ := hu_ode t ht
      have hdw_eq : derivWithin u (Set.Ici τ) =ᶠ[𝓝 t] deriv u :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦
          derivWithin_of_mem_nhds (Ici_mem_nhds hs)
      have hdt_eq : derivWithin u (Set.Ici τ) t = deriv u t :=
        derivWithin_of_mem_nhds (Ici_mem_nhds ht)
      refine hasDerivAt_fin_two ?_ ?_
      · have hrhs0 : (M *ᵥ liftSol u t + G (t, liftSol u t)) 0 = deriv u t := by
          simp [M, G, liftSol, hdt_eq]
        rw [hrhs0]; exact hd1.hasDerivAt
      · have hrhs1 : (M *ᵥ liftSol u t + G (t, liftSol u t)) 1 = deriv (deriv u) t := by
          simp only [M, G, liftSol, Pi.add_apply, secondRowForcing2_one, Matrix.mulVec, dotProduct,
            Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hdt_eq]
          rw [iteratedDeriv_succ, iteratedDeriv_one] at hode; linear_combination -hode
        rw [hrhs1]; exact hd2.hasDerivAt.congr_of_eventuallyEq hdw_eq
    · ext i; fin_cases i; exacts [hu_init0, hu_init1]
  intro t ht
  exact congr_fun (eqOn_Ici_of_isSemilinearCauchySol hG_cd (hlift hx) (hlift hy) ht) 0

/-- Real scalar second-order semilinear Cauchy predicate for $A \in M_2(\mathbb{R})$. -/
def IsRealScalarSecondOrderCauchySol (A : Matrix (Fin 2) (Fin 2) ℝ) (f : ℝ × ℝ → ℝ)
    (τ : ℝ) (X₀ : Fin 2 → ℝ) (x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Set.Ici τ) ∧ ContinuousOn (derivWithin x (Set.Ici τ)) (Set.Ici τ) ∧
    (∀ t > τ, DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ (deriv x) t ∧
      iteratedDeriv 2 x t - A.trace * deriv x t + A.det * x t = A 0 1 * f (t, x t)) ∧
    x τ = X₀ 0 ∧ derivWithin x (Set.Ici τ) τ = A 0 0 * X₀ 0 + A 0 1 * X₀ 1

/-- Definitional expansion of `IsRealScalarSecondOrderCauchySol`. -/
theorem isRealScalarSecondOrderCauchySol_def (A : Matrix (Fin 2) (Fin 2) ℝ) (f : ℝ × ℝ → ℝ)
    (τ : ℝ) (X₀ : Fin 2 → ℝ) (x : ℝ → ℝ) :
    IsRealScalarSecondOrderCauchySol A f τ X₀ x =
      (ContinuousOn x (Set.Ici τ) ∧ ContinuousOn (derivWithin x (Set.Ici τ)) (Set.Ici τ) ∧
        (∀ t > τ, DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ (deriv x) t ∧
          iteratedDeriv 2 x t - A.trace * deriv x t + A.det * x t = A 0 1 * f (t, x t)) ∧
        x τ = X₀ 0 ∧ derivWithin x (Set.Ici τ) τ = A 0 0 * X₀ 0 + A 0 1 * X₀ 1) := by rfl

/-- Pointwise characterization of `IsRealScalarSecondOrderCauchySol`. -/
@[simp, grind =] theorem isRealScalarSecondOrderCauchySol_iff {A : Matrix (Fin 2) (Fin 2) ℝ}
    {f : ℝ × ℝ → ℝ} {τ : ℝ} {X₀ : Fin 2 → ℝ} {x : ℝ → ℝ} :
    IsRealScalarSecondOrderCauchySol A f τ X₀ x ↔
      ContinuousOn x (Set.Ici τ) ∧ ContinuousOn (derivWithin x (Set.Ici τ)) (Set.Ici τ) ∧
        (∀ t > τ, DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ (deriv x) t ∧
          iteratedDeriv 2 x t - A.trace * deriv x t + A.det * x t = A 0 1 * f (t, x t)) ∧
        x τ = X₀ 0 ∧ derivWithin x (Set.Ici τ) τ = A 0 0 * X₀ 0 + A 0 1 * X₀ 1 := by rfl

private lemma isScalarSecondOrderCauchySol_ofReal {A : Matrix (Fin 2) (Fin 2) ℝ}
    {f : ℝ × ℝ → ℝ} {τ : ℝ} {X₀ : Fin 2 → ℝ} {x : ℝ → ℝ}
    (hx : IsRealScalarSecondOrderCauchySol A f τ X₀ x) :
    IsScalarSecondOrderCauchySol (A.map Complex.ofReal) (liftRealScalar f) τ
      (complexifyVecCLM 2 X₀) (fun s ↦ (x s : ℂ)) := by
  obtain ⟨hx_cont, hdx_cont, hx_ode, hx_init0, hx_init1⟩ :=
    isRealScalarSecondOrderCauchySol_iff.mp hx
  have hdw_eq := derivWithin_ofReal_eq_on_Ici hx_cont hdx_cont (fun t ht ↦ (hx_ode t ht).1)
  refine ⟨Complex.continuous_ofReal.comp_continuousOn hx_cont,
    (Complex.continuous_ofReal.comp_continuousOn hdx_cont).congr
      (fun t ht ↦ by simpa using hdw_eq t ht),
    ?_, by simp [hx_init0], by rw [hdw_eq τ (Set.mem_Ici.mpr le_rfl), hx_init1]; simp⟩
  intro t ht
  obtain ⟨hd1, hd2, hode⟩ := hx_ode t ht
  have hd_ev : deriv (fun s ↦ (x s : ℂ)) =ᶠ[𝓝 t] fun s ↦ Complex.ofReal (deriv x s) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ by
      have hc : HasDerivAt (fun u ↦ (x u : ℂ)) (Complex.ofReal (deriv x s)) s := by
        simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hx_ode s hs).1.hasDerivAt
      exact hc.deriv
  have hd1C : DifferentiableAt ℝ (fun s ↦ (x s : ℂ)) t := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd1.hasDerivAt).differentiableAt
  have hd2_has : HasDerivAt (fun s ↦ Complex.ofReal (deriv x s))
      (Complex.ofReal (deriv (deriv x) t)) t := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd2.hasDerivAt
  have hd2_congr := hd2_has.congr_of_eventuallyEq hd_ev
  have hi2 : iteratedDeriv 2 (fun s ↦ (x s : ℂ)) t = Complex.ofReal (iteratedDeriv 2 x t) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2_congr.deriv, iteratedDeriv_succ,
      iteratedDeriv_one]
  refine ⟨hd1C, hd2_congr.differentiableAt, ?_⟩
  rw [hi2, hd_ev.eq_of_nhds, map_ofReal_trace, map_ofReal_det, Matrix.map_apply,
    liftRealScalar_ofReal]
  have hcast := congr_arg Complex.ofReal hode; push_cast at hcast; exact hcast

/-- Uniqueness on $[\tau, \infty)$ for the real scalar second-order semilinear Cauchy problem. -/
theorem eqOn_Ici_of_isRealScalarSecondOrderCauchySol {A : Matrix (Fin 2) (Fin 2) ℝ}
    {f : ℝ × ℝ → ℝ} {τ : ℝ} {X₀ : Fin 2 → ℝ} {x y : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hx : IsRealScalarSecondOrderCauchySol A f τ X₀ x)
    (hy : IsRealScalarSecondOrderCauchySol A f τ X₀ y) : Set.EqOn x y (Set.Ici τ) := by
  intro t ht
  exact Complex.ofReal_inj.mp (eqOn_Ici_of_isScalarSecondOrderCauchySol
    (contDiff_liftRealScalar hf) (isScalarSecondOrderCauchySol_ofReal hx)
    (isScalarSecondOrderCauchySol_ofReal hy) ht)

/-- **Real-valued vector and scalar second-order reduction ($n = 2$)**: for $A \in M_2(\mathbb{R})$,
$f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ of class $C^1$, and $X : \mathbb{R} \to
\mathbb{R}^2$ solving $X'(t) = A X(t) + [0, f(t, X_0(t))]^\top$ on $(\tau, \infty)$ with
continuity on $[\tau, \infty)$ and $X(\tau) = X_0$, $X$ satisfies the real vector second-order
equation and $t \mapsto X_0(t)$ is the unique solution of `IsRealScalarSecondOrderCauchySol`. -/
theorem corol1_real_vector_and_scalar {A : Matrix (Fin 2) (Fin 2) ℝ} {f : ℝ × ℝ → ℝ} {τ : ℝ}
    {X₀ : Fin 2 → ℝ} {X : ℝ → Fin 2 → ℝ} (hf : ContDiff ℝ 1 f)
    (hX : ContinuousOn X (Set.Ici τ) ∧
      (∀ t > τ, HasDerivAt X (A *ᵥ X t + ![0, f (t, X t 0)]) t) ∧ X τ = X₀) :
    ContDiffOn ℝ 2 X (Set.Ioi τ) ∧
      ContDiffOn ℝ 1 (fun s ↦ secondRowForcing2Real f (s, X s)) (Set.Ioi τ) ∧
      (∀ t > τ,
        iteratedDeriv 2 X t - A.trace • deriv X t + A.det • X t -
            deriv (fun s ↦ secondRowForcing2Real f (s, X s)) t =
          (-A.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) + A) *ᵥ
            secondRowForcing2Real f (t, X t)) ∧
      (∀ t > τ,
        iteratedDeriv 2 (fun s ↦ X s 0) t - A.trace * deriv (fun s ↦ X s 0) t +
            A.det * X t 0 = A 0 1 * f (t, X t 0)) ∧
      IsRealScalarSecondOrderCauchySol A f τ X₀ (fun s ↦ X s 0) ∧
      (∀ y : ℝ → ℝ, IsRealScalarSecondOrderCauchySol A f τ X₀ y →
        Set.EqOn y (fun s ↦ X s 0) (Set.Ici τ)) := by
  let AC : Matrix (Fin 2) (Fin 2) ℂ := A.map Complex.ofReal; let fC : ℝ × ℂ → ℂ := liftRealScalar f
  let XC : ℝ → Fin 2 → ℂ := fun t ↦ complexifyVecCLM 2 (X t)
  have hfC : ContDiff ℝ 1 fC := contDiff_liftRealScalar hf
  have hF_eq : ∀ s : ℝ, secondRowForcing2 fC (s, XC s) =
      complexifyVecCLM 2 (secondRowForcing2Real f (s, X s)) := fun s ↦ by
    ext i; fin_cases i <;> simp [XC, fC]
  have hXC : IsSemilinearCauchySol AC (secondRowForcing2 fC) τ (complexifyVecCLM 2 X₀) XC := by
    rw [isSemilinearCauchySol_iff]
    refine ⟨(complexifyVecCLM 2).continuous.comp_continuousOn hX.1, fun t ht ↦ ?_,
      by simp [XC, hX.2.2]⟩
    have hd : HasDerivAt XC (complexifyVecCLM 2 (A *ᵥ X t + ![0, f (t, X t 0)])) t := by
      simpa only [Function.comp_def] using
        (complexifyVecCLM 2).hasFDerivAt.comp_hasDerivAt t (hX.2.1 t ht)
    refine hd.congr_deriv ?_
    change complexifyVecCLM 2 (A *ᵥ X t + secondRowForcing2Real f (t, X t)) =
      AC *ᵥ XC t + secondRowForcing2 fC (t, XC t)
    rw [map_add, ← map_ofReal_mulVec, ← hF_eq t]
  obtain ⟨hXC_cd2, hFXC_cd1, hvecC, _⟩ := corol1_vector_fin_two hfC hXC
  have hX_cd2 : ContDiffOn ℝ 2 X (Set.Ioi τ) :=
    ((reVecCLM 2).contDiff.comp_contDiffOn hXC_cd2).congr
      fun s _ ↦ (reVecCLM_complexifyVecCLM 2 (X s)).symm
  have hFX_cd1 : ContDiffOn ℝ 1 (fun s ↦ secondRowForcing2Real f (s, X s)) (Set.Ioi τ) :=
    ((reVecCLM 2).contDiff.comp_contDiffOn hFXC_cd1).congr fun s _ ↦ by
      simp only [Function.comp_apply, hF_eq s, reVecCLM_complexifyVecCLM]
  have hvecR : ∀ t > τ,
      iteratedDeriv 2 X t - A.trace • deriv X t + A.det • X t -
          deriv (fun s ↦ secondRowForcing2Real f (s, X s)) t =
        (-A.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) + A) *ᵥ secondRowForcing2Real f (t, X t) := by
    intro t ht
    have hcaX := hX_cd2.contDiffAt (isOpen_Ioi.mem_nhds ht)
    have hcaFX := hFX_cd1.contDiffAt (isOpen_Ioi.mem_nhds ht)
    have hiF1 : deriv (fun s ↦ secondRowForcing2 fC (s, XC s)) t =
        complexifyVecCLM 2 (deriv (fun s ↦ secondRowForcing2Real f (s, X s)) t) := by
      rw [funext hF_eq]; exact deriv_complexifyVec hcaFX le_rfl
    have hvC := hvecC t ht
    rw [iteratedDeriv_clm_comp_of_contDiffAt (complexifyVecCLM 2) hcaX le_rfl,
      deriv_complexifyVec hcaX (by decide), hiF1, hF_eq t, map_ofReal_trace, map_ofReal_det,
      ofReal_smul_complexifyVec, ofReal_smul_complexifyVec] at hvC
    have hm : (-((A.trace : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + AC) =
        (-A.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) + A).map Complex.ofReal := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [AC]
    rw [hm, map_ofReal_mulVec, ← map_sub, ← map_add, ← map_sub] at hvC
    exact complexifyVecCLM_injective 2 hvC
  obtain ⟨hxC_cont, hdxC_cont, hscal_odeC, _, hinit1C⟩ :=
    isScalarSecondOrderCauchySol_iff.mp (corol1_scalar_first_component hfC hXC)
  have hdw_re := derivWithin_re_eq_on_Ici hxC_cont hdxC_cont (fun t ht ↦ (hscal_odeC t ht).1)
  have hx0_eq : (fun s ↦ (XC s 0).re) = fun s ↦ X s 0 := by ext s; simp [XC]
  have hx0_cd2 : ContDiffOn ℝ 2 (fun s ↦ X s 0) (Set.Ioi τ) := contDiffOn_pi_apply hX_cd2 0
  have hscal_odeR : ∀ t > τ,
      DifferentiableAt ℝ (fun s ↦ X s 0) t ∧ DifferentiableAt ℝ (deriv (fun s ↦ X s 0)) t ∧
        iteratedDeriv 2 (fun s ↦ X s 0) t - A.trace * deriv (fun s ↦ X s 0) t +
            A.det * X t 0 = A 0 1 * f (t, X t 0) := fun t ht ↦ by
    have hca2 := hx0_cd2.contDiffAt (isOpen_Ioi.mem_nhds ht)
    refine ⟨(hca2.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).differentiableAt one_ne_zero,
      (hca2.derivWithin le_rfl).differentiableAt one_ne_zero, ?_⟩
    have hC0 := (hscal_odeC t ht).2.2
    have hXC0 : (fun s ↦ XC s 0) = fun s ↦ (X s 0 : ℂ) := rfl
    rw [hXC0, iteratedDeriv_ofReal_comp hca2 le_rfl, deriv_ofReal_comp hca2 (by decide)] at hC0
    simp only [AC, XC, fC, map_ofReal_trace, map_ofReal_det, Matrix.map_apply,
      complexifyVecCLM_apply, liftRealScalar_ofReal] at hC0
    exact Complex.ofReal_inj.mp (by push_cast; exact hC0)
  have hscalR : IsRealScalarSecondOrderCauchySol A f τ X₀ (fun s ↦ X s 0) := by
    refine ⟨(continuous_apply (0 : Fin 2)).comp_continuousOn hX.1, ?_, hscal_odeR,
      congr_fun hX.2.2 0, by rw [← hx0_eq, hdw_re τ (Set.mem_Ici.mpr le_rfl), hinit1C]; simp [AC]⟩
    rw [← hx0_eq]
    exact (Complex.continuous_re.comp_continuousOn hdxC_cont).congr
      fun s hs ↦ by simpa using hdw_re s hs
  exact ⟨hX_cd2, hFX_cd1, hvecR, fun t ht ↦ (hscal_odeR t ht).2.2, hscalR,
    fun y hy ↦ eqOn_Ici_of_isRealScalarSecondOrderCauchySol hf hy hscalR⟩

/-! ### 3. Third-Order Semilinear Reduction and Uniqueness ($n = 3$) -/

/-- **Repaired vector third-order reduction ($n = 3$)**: if $f : \mathbb{R} \times \mathbb{C} \to
\mathbb{C}$ is $C^2$ and $X$ solves `IsSemilinearCauchySol A (thirdRowForcing3 f) τ X₀ X`, then $X$
is $C^3$ on $(\tau, \infty)$ and satisfies the repaired third-order vector differential equation
with $p_{1, A}(A) = A - \mathrm{tr}(A) I$ on $(\tau, \infty)$ and $X(\tau) = X_0$. -/
theorem corol2_vector_fin_three {A : Matrix (Fin 3) (Fin 3) ℂ} {f : ℝ × ℂ → ℂ} {τ : ℝ}
    {X₀ : Fin 3 → ℂ} {X : ℝ → Fin 3 → ℂ} (hf : ContDiff ℝ 2 f)
    (hX : IsSemilinearCauchySol A (thirdRowForcing3 f) τ X₀ X) :
    ContDiffOn ℝ 3 X (Set.Ioi τ) ∧
      ContDiffOn ℝ 2 (fun s ↦ thirdRowForcing3 f (s, X s)) (Set.Ioi τ) ∧
      (∀ t > τ,
        iteratedDeriv 3 X t - A.trace • iteratedDeriv 2 X t +
            ((1 / 2 : ℂ) * (A.trace ^ 2 - (A ^ 2).trace)) • deriv X t - A.det • X t -
            iteratedDeriv 2 (fun s ↦ thirdRowForcing3 f (s, X s)) t -
            (A - A.trace • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ
              deriv (fun s ↦ thirdRowForcing3 f (s, X s)) t =
          (A ^ 2 - A.trace • A + ((1 / 2 : ℂ) * (A.trace ^ 2 - (A ^ 2).trace)) •
              (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ thirdRowForcing3 f (t, X t)) ∧
      X τ = X₀ := by
  obtain ⟨hX_cd, hFX_cd, heq, hinit⟩ :=
    extended_cayley_hamilton_ziebur (by decide : 1 ≤ 3) (contDiff_thirdRowForcing3 hf) hX
  obtain ⟨hc3, hc2, hc1, hc0⟩ := charpoly_coeffs_fin_three A
  refine ⟨hX_cd, hFX_cd, fun t ht ↦ ?_, hinit⟩
  have ht_eq := heq t ht
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    at ht_eq
  have hsub3 : 3 - 1 = 2 := rfl; have h20 : 3 - 0 - 1 = 2 := rfl; have h21 : 3 - 1 - 1 = 1 := rfl
  rw [hsub3, Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1, hc2, hc3, iteratedDeriv_zero,
    iteratedDeriv_one, h20, h21, aeval_self_hornerCharpoly_zero, Matrix.one_mulVec,
    aeval_self_hornerCharpoly_fin_three_one, iteratedDeriv_one,
    aeval_self_hornerCharpoly_fin_three_two, one_smul, neg_smul, neg_smul] at ht_eq
  rw [← ht_eq]; abel

/-- First coordinate of $(A^2 - \mathrm{tr}(A) A + \frac{1}{2}(\mathrm{tr}(A)^2 - \mathrm{tr}(A^2))
I) [0, 0, z]^\top$ simplifies to $(A_{0, 1} A_{1, 2} - A_{1, 1} A_{0, 2}) z$. -/
theorem faddeevTwo_mulVec_thirdRowForcing3_zero (A : Matrix (Fin 3) (Fin 3) ℂ)
    (f : ℝ × ℂ → ℂ) (t : ℝ) (v : Fin 3 → ℂ) :
    ((A ^ 2 - A.trace • A + ((1 / 2 : ℂ) * (A.trace ^ 2 - (A ^ 2).trace)) •
        (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ thirdRowForcing3 f (t, v)) 0 =
      (A 0 1 * A 1 2 - A 1 1 * A 0 2) * f (t, v 0) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, thirdRowForcing3_zero,
    thirdRowForcing3_one, thirdRowForcing3_two, mul_zero, zero_add, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Fin.reduceEq, ite_false,
    add_zero, sq, Matrix.mul_apply, Matrix.trace, Matrix.diag_apply, smul_eq_mul]; ring

/-- Repaired initial second derivative $x_1''(\tau) = (A^2 X_0)_0 + A_{0, 2} f(\tau, X_{0, 0})$. -/
def corol2InitSecondDeriv (A : Matrix (Fin 3) (Fin 3) ℂ) (f : ℝ × ℂ → ℂ) (τ : ℝ)
    (X₀ : Fin 3 → ℂ) : ℂ :=
  (A 0 0 ^ 2 + A 0 1 * A 1 0 + A 0 2 * A 2 0) * X₀ 0 +
    (A 0 0 * A 0 1 + A 0 1 * A 1 1 + A 0 2 * A 2 1) * X₀ 1 +
    (A 0 0 * A 0 2 + A 0 1 * A 1 2 + A 0 2 * A 2 2) * X₀ 2 + A 0 2 * f (τ, X₀ 0)

/-- Definitional expansion of `corol2InitSecondDeriv`. -/
theorem corol2InitSecondDeriv_def (A : Matrix (Fin 3) (Fin 3) ℂ) (f : ℝ × ℂ → ℂ) (τ : ℝ)
    (X₀ : Fin 3 → ℂ) :
    corol2InitSecondDeriv A f τ X₀ =
      (A 0 0 ^ 2 + A 0 1 * A 1 0 + A 0 2 * A 2 0) * X₀ 0 +
        (A 0 0 * A 0 1 + A 0 1 * A 1 1 + A 0 2 * A 2 1) * X₀ 1 +
        (A 0 0 * A 0 2 + A 0 1 * A 1 2 + A 0 2 * A 2 2) * X₀ 2 + A 0 2 * f (τ, X₀ 0) := by rfl

private lemma corol2InitSecondDeriv_eq_mulVec (A : Matrix (Fin 3) (Fin 3) ℂ) (f : ℝ × ℂ → ℂ)
    (τ : ℝ) (X₀ : Fin 3 → ℂ) :
    corol2InitSecondDeriv A f τ X₀ = (A *ᵥ (A *ᵥ X₀ + thirdRowForcing3 f (τ, X₀))) 0 := by
  rw [corol2InitSecondDeriv_def]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply, thirdRowForcing3_zero,
    thirdRowForcing3_one, thirdRowForcing3_two, add_zero]; ring

/-- Predicate asserting that $x : \mathbb{R} \to \mathbb{C}$ solves the repaired scalar third-order
semilinear Cauchy problem on $[\tau, \infty)$ associated with $A \in M_3(\mathbb{C})$. -/
def IsScalarThirdOrderCauchySol (A : Matrix (Fin 3) (Fin 3) ℂ) (f : ℝ × ℂ → ℂ)
    (τ : ℝ) (X₀ : Fin 3 → ℂ) (x : ℝ → ℂ) : Prop :=
  ContinuousOn x (Set.Ici τ) ∧ ContinuousOn (derivWithin x (Set.Ici τ)) (Set.Ici τ) ∧
    ContinuousOn (derivWithin (derivWithin x (Set.Ici τ)) (Set.Ici τ)) (Set.Ici τ) ∧
    (∀ t > τ, ContDiffAt ℝ 3 x t ∧
      iteratedDeriv 3 x t - A.trace * iteratedDeriv 2 x t +
          (1 / 2 : ℂ) * (A.trace ^ 2 - (A ^ 2).trace) * deriv x t - A.det * x t -
          A 0 2 * deriv (fun s ↦ f (s, x s)) t =
        (A 0 1 * A 1 2 - A 1 1 * A 0 2) * f (t, x t)) ∧
    x τ = X₀ 0 ∧ derivWithin x (Set.Ici τ) τ = A 0 0 * X₀ 0 + A 0 1 * X₀ 1 + A 0 2 * X₀ 2 ∧
    derivWithin (derivWithin x (Set.Ici τ)) (Set.Ici τ) τ = corol2InitSecondDeriv A f τ X₀

/-- Definitional expansion of `IsScalarThirdOrderCauchySol`. -/
theorem isScalarThirdOrderCauchySol_def (A : Matrix (Fin 3) (Fin 3) ℂ) (f : ℝ × ℂ → ℂ)
    (τ : ℝ) (X₀ : Fin 3 → ℂ) (x : ℝ → ℂ) :
    IsScalarThirdOrderCauchySol A f τ X₀ x =
      (ContinuousOn x (Set.Ici τ) ∧ ContinuousOn (derivWithin x (Set.Ici τ)) (Set.Ici τ) ∧
        ContinuousOn (derivWithin (derivWithin x (Set.Ici τ)) (Set.Ici τ)) (Set.Ici τ) ∧
        (∀ t > τ, ContDiffAt ℝ 3 x t ∧
          iteratedDeriv 3 x t - A.trace * iteratedDeriv 2 x t +
              (1 / 2 : ℂ) * (A.trace ^ 2 - (A ^ 2).trace) * deriv x t - A.det * x t -
              A 0 2 * deriv (fun s ↦ f (s, x s)) t =
            (A 0 1 * A 1 2 - A 1 1 * A 0 2) * f (t, x t)) ∧
        x τ = X₀ 0 ∧ derivWithin x (Set.Ici τ) τ = A 0 0 * X₀ 0 + A 0 1 * X₀ 1 + A 0 2 * X₀ 2 ∧
        derivWithin (derivWithin x (Set.Ici τ)) (Set.Ici τ) τ =
          corol2InitSecondDeriv A f τ X₀) := by rfl

/-- Pointwise characterization of `IsScalarThirdOrderCauchySol`. -/
@[simp, grind =] theorem isScalarThirdOrderCauchySol_iff {A : Matrix (Fin 3) (Fin 3) ℂ}
    {f : ℝ × ℂ → ℂ} {τ : ℝ} {X₀ : Fin 3 → ℂ} {x : ℝ → ℂ} :
    IsScalarThirdOrderCauchySol A f τ X₀ x ↔
      ContinuousOn x (Set.Ici τ) ∧ ContinuousOn (derivWithin x (Set.Ici τ)) (Set.Ici τ) ∧
        ContinuousOn (derivWithin (derivWithin x (Set.Ici τ)) (Set.Ici τ)) (Set.Ici τ) ∧
        (∀ t > τ, ContDiffAt ℝ 3 x t ∧
          iteratedDeriv 3 x t - A.trace * iteratedDeriv 2 x t +
              (1 / 2 : ℂ) * (A.trace ^ 2 - (A ^ 2).trace) * deriv x t - A.det * x t -
              A 0 2 * deriv (fun s ↦ f (s, x s)) t =
            (A 0 1 * A 1 2 - A 1 1 * A 0 2) * f (t, x t)) ∧
        x τ = X₀ 0 ∧ derivWithin x (Set.Ici τ) τ = A 0 0 * X₀ 0 + A 0 1 * X₀ 1 + A 0 2 * X₀ 2 ∧
        derivWithin (derivWithin x (Set.Ici τ)) (Set.Ici τ) τ =
          corol2InitSecondDeriv A f τ X₀ := by rfl

/-- **First-component scalar reduction ($n = 3$)**: if $f$ is $C^2$ and $X$ solves
`IsSemilinearCauchySol A (thirdRowForcing3 f) τ X₀ X`, then $x_1(t) = X_0(t)$ satisfies
`IsScalarThirdOrderCauchySol A f τ X₀ x₁`. -/
theorem corol2_scalar_first_component {A : Matrix (Fin 3) (Fin 3) ℂ} {f : ℝ × ℂ → ℂ}
    {τ : ℝ} {X₀ : Fin 3 → ℂ} {X : ℝ → Fin 3 → ℂ} (hf : ContDiff ℝ 2 f)
    (hX : IsSemilinearCauchySol A (thirdRowForcing3 f) τ X₀ X) :
    IsScalarThirdOrderCauchySol A f τ X₀ (fun t ↦ X t 0) := by
  have hF : ContDiff ℝ 2 (thirdRowForcing3 f) := contDiff_thirdRowForcing3 hf
  obtain ⟨hX_cont, _, hX_init⟩ := isSemilinearCauchySol_iff.mp hX
  obtain ⟨hX_cd3, hFX_cd2, hvec, _⟩ := corol2_vector_fin_three hf hX
  let x₁ : ℝ → ℂ := fun t ↦ X t 0
  have hdwX := hasDerivWithinAt_Ici_of_isSemilinearCauchySol hF.continuous hX
  have hx₁_dw1 : ∀ t ∈ Set.Ici τ, derivWithin x₁ (Set.Ici τ) t = rowZeroMulVecCLM A (X t) :=
    fun t ht ↦ by
      rw [(hasDerivWithinAt_pi_apply (hdwX t ht) 0).derivWithin (uniqueDiffOn_Ici τ t ht)]; simp
  have hx₁_dw2 : ∀ t ∈ Set.Ici τ,
      derivWithin (derivWithin x₁ (Set.Ici τ)) (Set.Ici τ) t =
        corol2InitSecondDeriv A f t (X t) := fun t ht ↦ by
    have hφ : HasDerivWithinAt (fun s ↦ rowZeroMulVecCLM A (X s))
        (rowZeroMulVecCLM A (A *ᵥ X t + thirdRowForcing3 f (t, X t))) (Set.Ici τ) t := by
      simpa only [Function.comp_def] using
        (rowZeroMulVecCLM A).hasFDerivAt.comp_hasDerivWithinAt t (hdwX t ht)
    exact ((hφ.congr (fun s hs ↦ hx₁_dw1 s hs) (hx₁_dw1 t ht)).congr_deriv
      (by rw [rowZeroMulVecCLM_apply, corol2InitSecondDeriv_eq_mulVec])).derivWithin
      (uniqueDiffOn_Ici τ t ht)
  have hddx₁_cont : ContinuousOn (derivWithin (derivWithin x₁ (Set.Ici τ)) (Set.Ici τ))
      (Set.Ici τ) := by
    let mulA := LinearMap.toContinuousLinearMap ((Matrix.mulVecLin A).restrictScalars ℝ)
    have hinner : ContinuousOn (fun t ↦ A *ᵥ X t + thirdRowForcing3 f (t, X t)) (Set.Ici τ) :=
      (mulA.continuous.comp_continuousOn hX_cont).add
        (hF.continuous.comp_continuousOn (continuousOn_id.prodMk hX_cont))
    exact ((rowZeroMulVecCLM A).continuous.comp_continuousOn hinner).congr fun t ht ↦ by
      simp only [Function.comp_apply, rowZeroMulVecCLM_apply, hx₁_dw2 t ht,
        corol2InitSecondDeriv_eq_mulVec]
  have hx₁_cd3 : ContDiffOn ℝ 3 x₁ (Set.Ioi τ) := contDiffOn_pi_apply hX_cd3 0
  refine ⟨(continuous_apply (0 : Fin 3)).comp_continuousOn hX_cont,
    ((rowZeroMulVecCLM A).continuous.comp_continuousOn hX_cont).congr hx₁_dw1,
    hddx₁_cont, fun t ht ↦ ?_, congr_fun hX_init 0, ?_, ?_⟩
  · refine ⟨hx₁_cd3.contDiffAt (isOpen_Ioi.mem_nhds ht), ?_⟩
    have hv0 := congr_fun (hvec t ht) 0
    rw [faddeevTwo_mulVec_thirdRowForcing3_zero] at hv0
    have hi3 := iteratedDeriv_pi_apply_of_contDiffOn isOpen_Ioi hX_cd3 (k := 3) le_rfl ht 0
    have hi2 := iteratedDeriv_pi_apply_of_contDiffOn isOpen_Ioi hX_cd3 (k := 2) (by decide) ht 0
    have hi1 := iteratedDeriv_pi_apply_of_contDiffOn isOpen_Ioi hX_cd3 (k := 1) (by decide) ht 0
    rw [iteratedDeriv_one, iteratedDeriv_one] at hi1
    have hF2_zero : iteratedDeriv 2 (fun s ↦ thirdRowForcing3 f (s, X s)) t 0 = 0 := by
      rw [iteratedDeriv_pi_apply_of_contDiffOn isOpen_Ioi hFX_cd2 (k := 2) le_rfl ht 0]; simp
    have hF1_zero : ((A - A.trace • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ
        deriv (fun s ↦ thirdRowForcing3 f (s, X s)) t) 0 =
        A 0 2 * deriv (fun s ↦ f (s, x₁ s)) t := by
      have hd0 := iteratedDeriv_pi_apply_of_contDiffOn isOpen_Ioi hFX_cd2 (k := 1) (by decide) ht 0
      have hd1 := iteratedDeriv_pi_apply_of_contDiffOn isOpen_Ioi hFX_cd2 (k := 1) (by decide) ht 1
      have hd2 := iteratedDeriv_pi_apply_of_contDiffOn isOpen_Ioi hFX_cd2 (k := 1) (by decide) ht 2
      rw [iteratedDeriv_one, iteratedDeriv_one] at hd0 hd1 hd2
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hd0, hd1, hd2,
        thirdRowForcing3_zero, thirdRowForcing3_one, thirdRowForcing3_two, deriv_const, mul_zero,
        zero_add, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Fin.reduceEq, ite_false,
        smul_zero, sub_zero, x₁]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv0
    rw [hi3, hi2, hi1, hF2_zero, hF1_zero, sub_zero] at hv0
    linear_combination hv0
  · rw [hx₁_dw1 τ (Set.mem_Ici.mpr le_rfl), hX_init, rowZeroMulVecCLM_apply]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [hx₁_dw2 τ (Set.mem_Ici.mpr le_rfl), hX_init]

/-- For a global two-sided solution $X'(t) = A X(t) + F(t, X(t))$ on $\mathbb{R}$ with
$F = \mathrm{thirdRowForcing3}\, f$ and $X(\tau) = X_0$, the two-sided first and second derivatives
of $t \mapsto X_0(t)$ at $\tau$ match `IsScalarThirdOrderCauchySol`. -/
theorem corol2_init_derivs_first_component {A : Matrix (Fin 3) (Fin 3) ℂ}
    {f : ℝ × ℂ → ℂ} {τ : ℝ} {X₀ : Fin 3 → ℂ} {X : ℝ → Fin 3 → ℂ}
    (hderiv : ∀ t : ℝ, HasDerivAt X (A *ᵥ X t + thirdRowForcing3 f (t, X t)) t)
    (hinit : X τ = X₀) :
    deriv (fun t ↦ X t 0) τ = A 0 0 * X₀ 0 + A 0 1 * X₀ 1 + A 0 2 * X₀ 2 ∧
      iteratedDeriv 2 (fun t ↦ X t 0) τ = corol2InitSecondDeriv A f τ X₀ := by
  have hd1_all : ∀ s : ℝ, HasDerivAt (fun u ↦ X u 0) (rowZeroMulVecCLM A (X s)) s :=
    fun s ↦ ((hasDerivAt_pi.mp (hderiv s)) 0).congr_deriv (by simp)
  refine ⟨by rw [(hd1_all τ).deriv, hinit, rowZeroMulVecCLM_apply]
             simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three], ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun s ↦ (hd1_all s).deriv]
  have hd2 : HasDerivAt (fun s ↦ rowZeroMulVecCLM A (X s))
      (rowZeroMulVecCLM A (A *ᵥ X τ + thirdRowForcing3 f (τ, X τ))) τ := by
    simpa only [Function.comp_def] using
      (rowZeroMulVecCLM A).hasFDerivAt.comp_hasDerivAt τ (hderiv τ)
  rw [hd2.deriv, hinit, rowZeroMulVecCLM_apply, corol2InitSecondDeriv_eq_mulVec]

/-- **Sharp $C^1$-uniqueness for the scalar third-order Cauchy problem ($n = 3$)**: when $f$ is
$C^1$, the change of variables $z_0 = x$, $z_1 = x'$, $z_2 = x'' - A_{0, 2} f(t, x)$ eliminates
$\partial_t f$ from the companion system, so any two solutions coincide on $[\tau, \infty)$. -/
theorem eqOn_Ici_of_isScalarThirdOrderCauchySol_of_contDiff_one {A : Matrix (Fin 3) (Fin 3) ℂ}
    {f : ℝ × ℂ → ℂ} {τ : ℝ} {X₀ : Fin 3 → ℂ} {x y : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hx : IsScalarThirdOrderCauchySol A f τ X₀ x)
    (hy : IsScalarThirdOrderCauchySol A f τ X₀ y) : Set.EqOn x y (Set.Ici τ) := by
  let c₁ : ℂ := (1 / 2 : ℂ) * (A.trace ^ 2 - (A ^ 2).trace)
  let d₀ : ℂ := A 0 1 * A 1 2 - A 1 1 * A 0 2
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![A.det, -c₁, A.trace]]
  let G : ℝ × (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun p ↦
    ![0, A 0 2 * f (p.1, p.2 0), (A.trace * A 0 2 + d₀) * f (p.1, p.2 0)]
  let Z₀ : Fin 3 → ℂ := ![X₀ 0, A 0 0 * X₀ 0 + A 0 1 * X₀ 1 + A 0 2 * X₀ 2,
    corol2InitSecondDeriv A f τ X₀ - A 0 2 * f (τ, X₀ 0)]
  let liftSol : (ℝ → ℂ) → ℝ → Fin 3 → ℂ := fun u t ↦
    ![u t, derivWithin u (Set.Ici τ) t,
      derivWithin (derivWithin u (Set.Ici τ)) (Set.Ici τ) t - A 0 2 * f (t, u t)]
  have hf_proj : ContDiff ℝ 1 (fun p : ℝ × (Fin 3 → ℂ) ↦ f (p.1, p.2 0)) :=
    hf.comp (contDiff_fst.prodMk (contDiff_snd_apply 0))
  have hG_cd : ContDiff ℝ 1 G := by
    rw [contDiff_pi]; intro i; fin_cases i
    exacts [contDiff_const, contDiff_const.mul hf_proj, contDiff_const.mul hf_proj]
  have hlift : ∀ {u : ℝ → ℂ}, IsScalarThirdOrderCauchySol A f τ X₀ u →
      IsSemilinearCauchySol M G τ Z₀ (liftSol u) := by
    intro u hu
    obtain ⟨hu_cont, hdu_cont, hddu_cont, hu_ode, hu_i0, hu_i1, hu_i2⟩ :=
      isScalarThirdOrderCauchySol_iff.mp hu
    rw [isSemilinearCauchySol_iff]; refine ⟨?_, ?_, ?_⟩
    · rw [continuousOn_pi]; intro i; fin_cases i
      exacts [hu_cont, hdu_cont,
        hddu_cont.sub (continuousOn_const.mul
          (hf.continuous.comp_continuousOn (continuousOn_id.prodMk hu_cont)))]
    · intro t ht
      obtain ⟨hcd3, hode⟩ := hu_ode t ht
      have hcd2 : ContDiffAt ℝ 2 (deriv u) t := hcd3.derivWithin le_rfl
      have hdiff0 := (hcd3.of_le (by decide : (1 : ℕ∞ω) ≤ 3)).differentiableAt one_ne_zero
      have hdiff1 := (hcd2.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).differentiableAt one_ne_zero
      have hdiff2 := (hcd2.derivWithin le_rfl).differentiableAt one_ne_zero
      have hdw1_eq : derivWithin u (Set.Ici τ) =ᶠ[𝓝 t] deriv u :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦
          derivWithin_of_mem_nhds (Ici_mem_nhds hs)
      have hdw1_pt : derivWithin u (Set.Ici τ) t = deriv u t :=
        derivWithin_of_mem_nhds (Ici_mem_nhds ht)
      have hdw2_all : ∀ s ∈ Set.Ioi τ,
          derivWithin (derivWithin u (Set.Ici τ)) (Set.Ici τ) s = deriv (deriv u) s :=
        fun s hs ↦ by
          rw [derivWithin_of_mem_nhds (Ici_mem_nhds hs)]
          exact (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs) fun r hr ↦
            derivWithin_of_mem_nhds (Ici_mem_nhds hr)).deriv_eq
      have hdw2_pt : derivWithin (derivWithin u (Set.Ici τ)) (Set.Ici τ) t =
          iteratedDeriv 2 u t := by rw [hdw2_all t ht, iteratedDeriv_succ, iteratedDeriv_one]
      have hf_diff : DifferentiableAt ℝ (fun s ↦ f (s, u s)) t :=
        (hf.contDiffAt.differentiableAt one_ne_zero).comp t (differentiableAt_id.prodMk hdiff0)
      refine hasDerivAt_fin_three ?_ ?_ ?_
      · have hrhs0 : (M *ᵥ liftSol u t + G (t, liftSol u t)) 0 = deriv u t := by
          simp [M, G, liftSol, hdw1_pt]
        rw [hrhs0]; exact hdiff0.hasDerivAt
      · have hrhs1 : (M *ᵥ liftSol u t + G (t, liftSol u t)) 1 = deriv (deriv u) t := by
          simp [M, G, liftSol, hdw2_pt, iteratedDeriv_succ]
        rw [hrhs1]; exact hdiff1.hasDerivAt.congr_of_eventuallyEq hdw1_eq
      · have heq_z2 :
            (fun s ↦ derivWithin (derivWithin u (Set.Ici τ)) (Set.Ici τ) s - A 0 2 * f (s, u s))
              =ᶠ[𝓝 t] fun s ↦ deriv (deriv u) s - A 0 2 * f (s, u s) :=
          Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦ by rw [hdw2_all s hs]
        have h3 : deriv (deriv (deriv u)) t = iteratedDeriv 3 u t := by
          rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
        refine (((hdiff2.hasDerivAt.congr_deriv h3).sub
          (hf_diff.hasDerivAt.const_mul (A 0 2))).congr_of_eventuallyEq heq_z2).congr_deriv ?_
        have hrhs2 : (M *ᵥ liftSol u t + G (t, liftSol u t)) 2 =
            A.det * u t + -c₁ * deriv u t + A.trace * (iteratedDeriv 2 u t - A 0 2 * f (t, u t)) +
              (A.trace * A 0 2 + d₀) * f (t, u t) := by simp [M, G, liftSol, hdw1_pt, hdw2_pt]; ring
        rw [hrhs2]; dsimp only [c₁, d₀]; linear_combination hode
    · ext i; fin_cases i; exacts [hu_i0, hu_i1, by simp [liftSol, Z₀, hu_i0, hu_i2]]
  intro t ht
  exact congr_fun (eqOn_Ici_of_isSemilinearCauchySol hG_cd (hlift hx) (hlift hy) ht) 0

/-- **Uniqueness for the scalar third-order Cauchy problem ($n = 3$)**: when $f$ is $C^2$, any two
solutions of `IsScalarThirdOrderCauchySol A f τ X₀` agree on $[\tau, \infty)$. -/
theorem eqOn_Ici_of_isScalarThirdOrderCauchySol {A : Matrix (Fin 3) (Fin 3) ℂ}
    {f : ℝ × ℂ → ℂ} {τ : ℝ} {X₀ : Fin 3 → ℂ} {x y : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hx : IsScalarThirdOrderCauchySol A f τ X₀ x)
    (hy : IsScalarThirdOrderCauchySol A f τ X₀ y) : Set.EqOn x y (Set.Ici τ) :=
  eqOn_Ici_of_isScalarThirdOrderCauchySol_of_contDiff_one
    (hf.of_le (by decide : (1 : ℕ∞ω) ≤ 2)) hx hy

/-- Real counterpart of `corol2InitSecondDeriv` for $A \in M_3(\mathbb{R})$. -/
def corol2InitSecondDerivReal (A : Matrix (Fin 3) (Fin 3) ℝ) (f : ℝ × ℝ → ℝ) (τ : ℝ)
    (X₀ : Fin 3 → ℝ) : ℝ :=
  (A 0 0 ^ 2 + A 0 1 * A 1 0 + A 0 2 * A 2 0) * X₀ 0 +
    (A 0 0 * A 0 1 + A 0 1 * A 1 1 + A 0 2 * A 2 1) * X₀ 1 +
    (A 0 0 * A 0 2 + A 0 1 * A 1 2 + A 0 2 * A 2 2) * X₀ 2 + A 0 2 * f (τ, X₀ 0)

/-- Definitional expansion of `corol2InitSecondDerivReal`. -/
theorem corol2InitSecondDerivReal_def (A : Matrix (Fin 3) (Fin 3) ℝ) (f : ℝ × ℝ → ℝ) (τ : ℝ)
    (X₀ : Fin 3 → ℝ) :
    corol2InitSecondDerivReal A f τ X₀ =
      (A 0 0 ^ 2 + A 0 1 * A 1 0 + A 0 2 * A 2 0) * X₀ 0 +
        (A 0 0 * A 0 1 + A 0 1 * A 1 1 + A 0 2 * A 2 1) * X₀ 1 +
        (A 0 0 * A 0 2 + A 0 1 * A 1 2 + A 0 2 * A 2 2) * X₀ 2 + A 0 2 * f (τ, X₀ 0) := by rfl

/-- Real scalar third-order semilinear Cauchy predicate for $A \in M_3(\mathbb{R})$. -/
def IsRealScalarThirdOrderCauchySol (A : Matrix (Fin 3) (Fin 3) ℝ) (f : ℝ × ℝ → ℝ)
    (τ : ℝ) (X₀ : Fin 3 → ℝ) (x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Set.Ici τ) ∧ ContinuousOn (derivWithin x (Set.Ici τ)) (Set.Ici τ) ∧
    ContinuousOn (derivWithin (derivWithin x (Set.Ici τ)) (Set.Ici τ)) (Set.Ici τ) ∧
    (∀ t > τ, ContDiffAt ℝ 3 x t ∧
      iteratedDeriv 3 x t - A.trace * iteratedDeriv 2 x t +
          (1 / 2 : ℝ) * (A.trace ^ 2 - (A ^ 2).trace) * deriv x t - A.det * x t -
          A 0 2 * deriv (fun s ↦ f (s, x s)) t =
        (A 0 1 * A 1 2 - A 1 1 * A 0 2) * f (t, x t)) ∧
    x τ = X₀ 0 ∧ derivWithin x (Set.Ici τ) τ = A 0 0 * X₀ 0 + A 0 1 * X₀ 1 + A 0 2 * X₀ 2 ∧
    derivWithin (derivWithin x (Set.Ici τ)) (Set.Ici τ) τ = corol2InitSecondDerivReal A f τ X₀

/-- Definitional expansion of `IsRealScalarThirdOrderCauchySol`. -/
theorem isRealScalarThirdOrderCauchySol_def (A : Matrix (Fin 3) (Fin 3) ℝ) (f : ℝ × ℝ → ℝ)
    (τ : ℝ) (X₀ : Fin 3 → ℝ) (x : ℝ → ℝ) :
    IsRealScalarThirdOrderCauchySol A f τ X₀ x =
      (ContinuousOn x (Set.Ici τ) ∧ ContinuousOn (derivWithin x (Set.Ici τ)) (Set.Ici τ) ∧
        ContinuousOn (derivWithin (derivWithin x (Set.Ici τ)) (Set.Ici τ)) (Set.Ici τ) ∧
        (∀ t > τ, ContDiffAt ℝ 3 x t ∧
          iteratedDeriv 3 x t - A.trace * iteratedDeriv 2 x t +
              (1 / 2 : ℝ) * (A.trace ^ 2 - (A ^ 2).trace) * deriv x t - A.det * x t -
              A 0 2 * deriv (fun s ↦ f (s, x s)) t =
            (A 0 1 * A 1 2 - A 1 1 * A 0 2) * f (t, x t)) ∧
        x τ = X₀ 0 ∧ derivWithin x (Set.Ici τ) τ = A 0 0 * X₀ 0 + A 0 1 * X₀ 1 + A 0 2 * X₀ 2 ∧
        derivWithin (derivWithin x (Set.Ici τ)) (Set.Ici τ) τ =
          corol2InitSecondDerivReal A f τ X₀) := by rfl

/-- Pointwise characterization of `IsRealScalarThirdOrderCauchySol`. -/
@[simp, grind =]
theorem isRealScalarThirdOrderCauchySol_iff {A : Matrix (Fin 3) (Fin 3) ℝ} {f : ℝ × ℝ → ℝ}
    {τ : ℝ} {X₀ : Fin 3 → ℝ} {x : ℝ → ℝ} :
    IsRealScalarThirdOrderCauchySol A f τ X₀ x ↔
      ContinuousOn x (Set.Ici τ) ∧ ContinuousOn (derivWithin x (Set.Ici τ)) (Set.Ici τ) ∧
        ContinuousOn (derivWithin (derivWithin x (Set.Ici τ)) (Set.Ici τ)) (Set.Ici τ) ∧
        (∀ t > τ, ContDiffAt ℝ 3 x t ∧
          iteratedDeriv 3 x t - A.trace * iteratedDeriv 2 x t +
              (1 / 2 : ℝ) * (A.trace ^ 2 - (A ^ 2).trace) * deriv x t - A.det * x t -
              A 0 2 * deriv (fun s ↦ f (s, x s)) t =
            (A 0 1 * A 1 2 - A 1 1 * A 0 2) * f (t, x t)) ∧
        x τ = X₀ 0 ∧ derivWithin x (Set.Ici τ) τ = A 0 0 * X₀ 0 + A 0 1 * X₀ 1 + A 0 2 * X₀ 2 ∧
        derivWithin (derivWithin x (Set.Ici τ)) (Set.Ici τ) τ =
          corol2InitSecondDerivReal A f τ X₀ := by rfl

private lemma isScalarThirdOrderCauchySol_ofReal {A : Matrix (Fin 3) (Fin 3) ℝ}
    {f : ℝ × ℝ → ℝ} {τ : ℝ} {X₀ : Fin 3 → ℝ} {x : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hx : IsRealScalarThirdOrderCauchySol A f τ X₀ x) :
    IsScalarThirdOrderCauchySol (A.map Complex.ofReal) (liftRealScalar f) τ
      (complexifyVecCLM 3 X₀) (fun s ↦ (x s : ℂ)) := by
  obtain ⟨hx_cont, hdx_cont, hddx_cont, hx_ode, hx_i0, hx_i1, hx_i2⟩ :=
    isRealScalarThirdOrderCauchySol_iff.mp hx
  have hx_diff1 : ∀ t > τ, DifferentiableAt ℝ x t :=
    fun t ht ↦ ((hx_ode t ht).1.of_le (by decide : (1 : ℕ∞ω) ≤ 3)).differentiableAt one_ne_zero
  have hdw1_eq := derivWithin_ofReal_eq_on_Ici hx_cont hdx_cont hx_diff1
  have hdx_diff : ∀ t > τ, DifferentiableAt ℝ (derivWithin x (Set.Ici τ)) t := fun t ht ↦
    ((((hx_ode t ht).1.derivWithin le_rfl).of_le
      (by decide : (1 : ℕ∞ω) ≤ 2)).differentiableAt one_ne_zero).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦
        derivWithin_of_mem_nhds (Ici_mem_nhds hs))
  have hdw2_inter := derivWithin_ofReal_eq_on_Ici hdx_cont hddx_cont hdx_diff
  have hdw2_eq : ∀ t ∈ Set.Ici τ,
      derivWithin (derivWithin (fun s ↦ (x s : ℂ)) (Set.Ici τ)) (Set.Ici τ) t =
        Complex.ofReal (derivWithin (derivWithin x (Set.Ici τ)) (Set.Ici τ) t) :=
    fun t ht ↦ by rw [derivWithin_congr hdw1_eq (hdw1_eq t ht), hdw2_inter t ht]
  refine ⟨Complex.continuous_ofReal.comp_continuousOn hx_cont,
    (Complex.continuous_ofReal.comp_continuousOn hdx_cont).congr
      (fun t ht ↦ by simpa using hdw1_eq t ht),
    (Complex.continuous_ofReal.comp_continuousOn hddx_cont).congr
      (fun t ht ↦ by simpa using hdw2_eq t ht),
    ?_, by simp [hx_i0], ?_, ?_⟩
  · intro t ht
    obtain ⟨hcd3, hode⟩ := hx_ode t ht
    have hcd3C : ContDiffAt ℝ 3 (fun s ↦ (x s : ℂ)) t := by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.contDiff.contDiffAt.comp t hcd3
    have hf_cd1 : ContDiffAt ℝ 1 (fun s ↦ f (s, x s)) t :=
      hf.contDiffAt.comp t (contDiffAt_id.prodMk (hcd3.of_le (by decide : (1 : ℕ∞ω) ≤ 3)))
    have hif1 : deriv (fun s ↦ liftRealScalar f (s, (x s : ℂ))) t =
        Complex.ofReal (deriv (fun s ↦ f (s, x s)) t) := by
      have heq_f : (fun s ↦ liftRealScalar f (s, (x s : ℂ))) =
          fun s ↦ ((f (s, x s) : ℝ) : ℂ) := by ext s; simp
      rw [heq_f]; exact deriv_ofReal_comp hf_cd1 le_rfl
    refine ⟨hcd3C, ?_⟩
    rw [iteratedDeriv_ofReal_comp hcd3 le_rfl, iteratedDeriv_ofReal_comp hcd3 (by decide),
      deriv_ofReal_comp hcd3 (by decide), hif1, map_ofReal_trace, map_ofReal_sq_trace,
      map_ofReal_det, liftRealScalar_ofReal]; simp only [Matrix.map_apply]
    have hcast := congr_arg Complex.ofReal hode; push_cast at hcast; exact hcast
  · rw [hdw1_eq τ (Set.mem_Ici.mpr le_rfl), hx_i1]; simp
  · rw [hdw2_eq τ (Set.mem_Ici.mpr le_rfl), hx_i2, corol2InitSecondDeriv_def,
      corol2InitSecondDerivReal_def]; simp

/-- Uniqueness on $[\tau, \infty)$ for the real scalar third-order semilinear Cauchy problem. -/
theorem eqOn_Ici_of_isRealScalarThirdOrderCauchySol {A : Matrix (Fin 3) (Fin 3) ℝ}
    {f : ℝ × ℝ → ℝ} {τ : ℝ} {X₀ : Fin 3 → ℝ} {x y : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hx : IsRealScalarThirdOrderCauchySol A f τ X₀ x)
    (hy : IsRealScalarThirdOrderCauchySol A f τ X₀ y) : Set.EqOn x y (Set.Ici τ) := by
  intro t ht
  exact Complex.ofReal_inj.mp (eqOn_Ici_of_isScalarThirdOrderCauchySol_of_contDiff_one
    (contDiff_liftRealScalar hf) (isScalarThirdOrderCauchySol_ofReal hf hx)
    (isScalarThirdOrderCauchySol_ofReal hf hy) ht)

/-- **Real-valued vector and scalar third-order reduction ($n = 3$)**: for $A \in M_3(\mathbb{R})$,
$f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ of class $C^2$, and $X : \mathbb{R} \to
\mathbb{R}^3$ solving $X'(t) = A X(t) + [0, 0, f(t, X_0(t))]^\top$ on $(\tau, \infty)$ with
continuity on $[\tau, \infty)$ and $X(\tau) = X_0$, $X$ satisfies the repaired real vector
third-order equation and $t \mapsto X_0(t)$ is the unique solution of
`IsRealScalarThirdOrderCauchySol`. -/
theorem corol2_real_vector_and_scalar {A : Matrix (Fin 3) (Fin 3) ℝ} {f : ℝ × ℝ → ℝ} {τ : ℝ}
    {X₀ : Fin 3 → ℝ} {X : ℝ → Fin 3 → ℝ} (hf : ContDiff ℝ 2 f)
    (hX : ContinuousOn X (Set.Ici τ) ∧
      (∀ t > τ, HasDerivAt X (A *ᵥ X t + ![0, 0, f (t, X t 0)]) t) ∧ X τ = X₀) :
    ContDiffOn ℝ 3 X (Set.Ioi τ) ∧
      ContDiffOn ℝ 2 (fun s ↦ thirdRowForcing3Real f (s, X s)) (Set.Ioi τ) ∧
      (∀ t > τ,
        iteratedDeriv 3 X t - A.trace • iteratedDeriv 2 X t +
            ((1 / 2 : ℝ) * (A.trace ^ 2 - (A ^ 2).trace)) • deriv X t - A.det • X t -
            iteratedDeriv 2 (fun s ↦ thirdRowForcing3Real f (s, X s)) t -
            (A - A.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
              deriv (fun s ↦ thirdRowForcing3Real f (s, X s)) t =
          (A ^ 2 - A.trace • A +
              ((1 / 2 : ℝ) * (A.trace ^ 2 - (A ^ 2).trace)) •
                (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
            thirdRowForcing3Real f (t, X t)) ∧
      (∀ t > τ,
        iteratedDeriv 3 (fun s ↦ X s 0) t - A.trace * iteratedDeriv 2 (fun s ↦ X s 0) t +
            (1 / 2 : ℝ) * (A.trace ^ 2 - (A ^ 2).trace) * deriv (fun s ↦ X s 0) t -
            A.det * X t 0 - A 0 2 * deriv (fun s ↦ f (s, X s 0)) t =
          (A 0 1 * A 1 2 - A 1 1 * A 0 2) * f (t, X t 0)) ∧
      IsRealScalarThirdOrderCauchySol A f τ X₀ (fun s ↦ X s 0) ∧
      (∀ y : ℝ → ℝ, IsRealScalarThirdOrderCauchySol A f τ X₀ y →
        Set.EqOn y (fun s ↦ X s 0) (Set.Ici τ)) := by
  let AC : Matrix (Fin 3) (Fin 3) ℂ := A.map Complex.ofReal
  let fC : ℝ × ℂ → ℂ := liftRealScalar f
  let XC : ℝ → Fin 3 → ℂ := fun t ↦ complexifyVecCLM 3 (X t)
  have hfC : ContDiff ℝ 2 fC := contDiff_liftRealScalar hf
  have hF_eq : ∀ s : ℝ, thirdRowForcing3 fC (s, XC s) =
      complexifyVecCLM 3 (thirdRowForcing3Real f (s, X s)) := by
    intro s; ext i; fin_cases i <;> simp [XC, fC]
  have hXC : IsSemilinearCauchySol AC (thirdRowForcing3 fC) τ (complexifyVecCLM 3 X₀) XC := by
    rw [isSemilinearCauchySol_iff]
    refine ⟨(complexifyVecCLM 3).continuous.comp_continuousOn hX.1, ?_, by simp [XC, hX.2.2]⟩
    intro t ht
    have hd : HasDerivAt XC (complexifyVecCLM 3 (A *ᵥ X t + ![0, 0, f (t, X t 0)])) t := by
      simpa only [Function.comp_def] using
        (complexifyVecCLM 3).hasFDerivAt.comp_hasDerivAt t (hX.2.1 t ht)
    refine hd.congr_deriv ?_
    change complexifyVecCLM 3 (A *ᵥ X t + thirdRowForcing3Real f (t, X t)) =
      AC *ᵥ XC t + thirdRowForcing3 fC (t, XC t)
    rw [map_add, ← map_ofReal_mulVec, ← hF_eq t]
  obtain ⟨hXC_cd3, hFXC_cd2, hvecC, _⟩ := corol2_vector_fin_three hfC hXC
  have hX_cd3 : ContDiffOn ℝ 3 X (Set.Ioi τ) :=
    ((reVecCLM 3).contDiff.comp_contDiffOn hXC_cd3).congr
      fun s _ ↦ (reVecCLM_complexifyVecCLM 3 (X s)).symm
  have hFX_cd2 : ContDiffOn ℝ 2 (fun s ↦ thirdRowForcing3Real f (s, X s)) (Set.Ioi τ) :=
    ((reVecCLM 3).contDiff.comp_contDiffOn hFXC_cd2).congr fun s _ ↦ by
      simp only [Function.comp_apply, hF_eq s, reVecCLM_complexifyVecCLM]
  have hvecR : ∀ t > τ,
      iteratedDeriv 3 X t - A.trace • iteratedDeriv 2 X t +
          ((1 / 2 : ℝ) * (A.trace ^ 2 - (A ^ 2).trace)) • deriv X t - A.det • X t -
          iteratedDeriv 2 (fun s ↦ thirdRowForcing3Real f (s, X s)) t -
          (A - A.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
            deriv (fun s ↦ thirdRowForcing3Real f (s, X s)) t =
        (A ^ 2 - A.trace • A + ((1 / 2 : ℝ) * (A.trace ^ 2 - (A ^ 2).trace)) •
            (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ thirdRowForcing3Real f (t, X t) := by
    intro t ht
    have hcaX := hX_cd3.contDiffAt (isOpen_Ioi.mem_nhds ht)
    have hcaFX := hFX_cd2.contDiffAt (isOpen_Ioi.mem_nhds ht)
    have hiF2 : iteratedDeriv 2 (fun s ↦ thirdRowForcing3 fC (s, XC s)) t =
        complexifyVecCLM 3 (iteratedDeriv 2 (fun s ↦ thirdRowForcing3Real f (s, X s)) t) := by
      rw [funext hF_eq]
      exact iteratedDeriv_clm_comp_of_contDiffAt (complexifyVecCLM 3) hcaFX le_rfl
    have hiF1 : deriv (fun s ↦ thirdRowForcing3 fC (s, XC s)) t =
        complexifyVecCLM 3 (deriv (fun s ↦ thirdRowForcing3Real f (s, X s)) t) := by
      rw [funext hF_eq]; exact deriv_complexifyVec hcaFX (by decide)
    have hvC := hvecC t ht
    have hc1_cast : ((1 / 2 : ℂ) * (AC.trace ^ 2 - (AC ^ 2).trace)) =
        (((1 / 2 : ℝ) * (A.trace ^ 2 - (A ^ 2).trace) : ℝ) : ℂ) := by
      rw [map_ofReal_trace, map_ofReal_sq_trace]; push_cast; rfl
    have hm1 : AC - AC.trace • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
        (A - A.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ)).map Complex.ofReal := by
      rw [map_ofReal_trace]; ext r c; fin_cases r <;> fin_cases c <;> simp [AC]
    have hm2 : AC ^ 2 - AC.trace • AC +
          ((1 / 2 : ℂ) * (AC.trace ^ 2 - (AC ^ 2).trace)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
        (A ^ 2 - A.trace • A + ((1 / 2 : ℝ) * (A.trace ^ 2 - (A ^ 2).trace)) •
          (1 : Matrix (Fin 3) (Fin 3) ℝ)).map Complex.ofReal := by
      rw [hc1_cast, map_ofReal_trace]
      ext r c; fin_cases r <;> fin_cases c <;> simp [AC, sq, Matrix.mul_apply, Fin.sum_univ_three]
    rw [iteratedDeriv_clm_comp_of_contDiffAt (complexifyVecCLM 3) hcaX le_rfl,
      iteratedDeriv_clm_comp_of_contDiffAt (complexifyVecCLM 3) hcaX (by decide),
      deriv_complexifyVec hcaX (by decide), hiF2, hiF1, hF_eq t, hm1, hm2, hc1_cast,
      map_ofReal_trace, map_ofReal_det, ofReal_smul_complexifyVec, ofReal_smul_complexifyVec,
      ofReal_smul_complexifyVec, map_ofReal_mulVec, map_ofReal_mulVec] at hvC
    repeat rw [← map_sub] at hvC
    repeat rw [← map_add] at hvC
    repeat rw [← map_sub] at hvC
    exact complexifyVecCLM_injective 3 hvC
  obtain ⟨hxC_cont, hdxC_cont, hddxC_cont, hscal_odeC, _, hi1C, hi2C⟩ :=
    isScalarThirdOrderCauchySol_iff.mp (corol2_scalar_first_component hfC hXC)
  have hxC_diff1 : ∀ t > τ, DifferentiableAt ℝ (fun s ↦ XC s 0) t :=
    fun t ht ↦ ((hscal_odeC t ht).1.of_le (by decide : (1 : ℕ∞ω) ≤ 3)).differentiableAt one_ne_zero
  have hdxC_diff : ∀ t > τ, DifferentiableAt ℝ (derivWithin (fun s ↦ XC s 0) (Set.Ici τ)) t :=
    fun t ht ↦ ((((hscal_odeC t ht).1.derivWithin le_rfl).of_le
      (by decide : (1 : ℕ∞ω) ≤ 2)).differentiableAt one_ne_zero).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs ↦
        derivWithin_of_mem_nhds (Ici_mem_nhds hs))
  have hdw1_re := derivWithin_re_eq_on_Ici hxC_cont hdxC_cont hxC_diff1
  have hdw2_re_inter := derivWithin_re_eq_on_Ici hdxC_cont hddxC_cont hdxC_diff
  have hx0_eq : (fun s ↦ (XC s 0).re) = fun s ↦ X s 0 := by ext s; simp [XC]
  have hdw1_eqR : ∀ s ∈ Set.Ici τ, derivWithin (fun u ↦ X u 0) (Set.Ici τ) s =
      (derivWithin (fun u ↦ XC u 0) (Set.Ici τ) s).re :=
    fun s hs ↦ by rw [← hx0_eq]; exact hdw1_re s hs
  have hdw2_eqR : ∀ s ∈ Set.Ici τ,
      derivWithin (derivWithin (fun u ↦ X u 0) (Set.Ici τ)) (Set.Ici τ) s =
        (derivWithin (derivWithin (fun u ↦ XC u 0) (Set.Ici τ)) (Set.Ici τ) s).re :=
    fun s hs ↦ by rw [derivWithin_congr hdw1_eqR (hdw1_eqR s hs), hdw2_re_inter s hs]
  have hx0_cd3 : ContDiffOn ℝ 3 (fun s ↦ X s 0) (Set.Ioi τ) := contDiffOn_pi_apply hX_cd3 0
  have hscal_odeR : ∀ t > τ, ContDiffAt ℝ 3 (fun s ↦ X s 0) t ∧
      iteratedDeriv 3 (fun s ↦ X s 0) t - A.trace * iteratedDeriv 2 (fun s ↦ X s 0) t +
          (1 / 2 : ℝ) * (A.trace ^ 2 - (A ^ 2).trace) * deriv (fun s ↦ X s 0) t -
          A.det * X t 0 - A 0 2 * deriv (fun s ↦ f (s, X s 0)) t =
        (A 0 1 * A 1 2 - A 1 1 * A 0 2) * f (t, X t 0) := fun t ht ↦ by
    have hca3 := hx0_cd3.contDiffAt (isOpen_Ioi.mem_nhds ht)
    refine ⟨hca3, ?_⟩
    have hC0 := (hscal_odeC t ht).2
    have hf_cd1 : ContDiffAt ℝ 1 (fun s ↦ f (s, X s 0)) t :=
      (hf.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).contDiffAt.comp t
        (contDiffAt_id.prodMk (hca3.of_le (by decide : (1 : ℕ∞ω) ≤ 3)))
    have hif1 : deriv (fun s ↦ fC (s, XC s 0)) t =
        Complex.ofReal (deriv (fun s ↦ f (s, X s 0)) t) := by
      have heq_f : (fun s ↦ fC (s, XC s 0)) = fun s ↦ ((f (s, X s 0) : ℝ) : ℂ) := by
        ext s; simp [XC, fC]
      rw [heq_f]; exact deriv_ofReal_comp hf_cd1 le_rfl
    have hXC0 : (fun s ↦ XC s 0) = fun s ↦ (X s 0 : ℂ) := rfl
    rw [hXC0, iteratedDeriv_ofReal_comp hca3 le_rfl, iteratedDeriv_ofReal_comp hca3 (by decide),
      deriv_ofReal_comp hca3 (by decide), hif1] at hC0
    simp only [AC, XC, fC, map_ofReal_trace, map_ofReal_sq_trace, map_ofReal_det,
      Matrix.map_apply, complexifyVecCLM_apply, liftRealScalar_ofReal] at hC0
    exact Complex.ofReal_inj.mp (by push_cast; exact hC0)
  have hscalR : IsRealScalarThirdOrderCauchySol A f τ X₀ (fun s ↦ X s 0) := by
    refine ⟨(continuous_apply (0 : Fin 3)).comp_continuousOn hX.1,
      (Complex.continuous_re.comp_continuousOn hdxC_cont).congr
        (fun s hs ↦ by simpa using hdw1_eqR s hs),
      (Complex.continuous_re.comp_continuousOn hddxC_cont).congr
        (fun s hs ↦ by simpa using hdw2_eqR s hs),
      hscal_odeR, congr_fun hX.2.2 0,
      by rw [hdw1_eqR τ (Set.mem_Ici.mpr le_rfl), hi1C]; simp [AC], ?_⟩
    have hinitC_eq : corol2InitSecondDeriv AC fC τ (complexifyVecCLM 3 X₀) =
        Complex.ofReal (corol2InitSecondDerivReal A f τ X₀) := by
      rw [corol2InitSecondDeriv_def, corol2InitSecondDerivReal_def]; simp [AC, fC]
    rw [hdw2_eqR τ (Set.mem_Ici.mpr le_rfl), hi2C, hinitC_eq, Complex.ofReal_re]
  exact ⟨hX_cd3, hFX_cd2, hvecR, fun t ht ↦ (hscal_odeR t ht).2, hscalR,
    fun y hy ↦ eqOn_Ici_of_isRealScalarThirdOrderCauchySol
      (hf.of_le (by decide : (1 : ℕ∞ω) ≤ 2)) hy hscalR⟩

/-! ### 4. Counterexamples to Printed $n = 3$ Formulas and Non-Degenerate Benchmarks -/

/-- **Counterexample to the printed $p_{1, A}(A)$ vector coefficient**: for smooth real forcing
$f(t, x) = t$ (lifted to $\mathbb{C}$), $A = \mathrm{diag}(1, 0, 0) \in M_3(\mathbb{C})$,
$\tau = 0$, $X_0 = 0$, and $X(t) = [0, 0, t^2 / 2]^\top$, at $t = 1 > \tau$ the printed vector
equation using $A + \frac{1}{2}(\mathrm{tr}(A)^2 - \mathrm{tr}(A^2)) I$ fails. -/
theorem corol2_printed_p1_vector_counterexample :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (fR : ℝ × ℝ → ℝ) (f : ℝ × ℂ → ℂ)
      (τ : ℝ) (X₀ : Fin 3 → ℂ) (X : ℝ → Fin 3 → ℂ) (t : ℝ),
      ContDiff ℝ ⊤ fR ∧ (∀ p : ℝ × ℂ, f p = (fR (p.1, p.2.re) : ℂ)) ∧
      ContDiff ℝ ⊤ f ∧ ContDiff ℝ ⊤ X ∧
      (∀ s : ℝ, HasDerivAt X (A *ᵥ X s + thirdRowForcing3 f (s, X s)) s) ∧
      IsSemilinearCauchySol A (thirdRowForcing3 f) τ X₀ X ∧ t > τ ∧
      iteratedDeriv 3 X t - A.trace • iteratedDeriv 2 X t +
          ((1 / 2 : ℂ) * (A.trace ^ 2 - (A ^ 2).trace)) • deriv X t - A.det • X t -
          iteratedDeriv 2 (fun s ↦ thirdRowForcing3 f (s, X s)) t -
          (A + ((1 / 2 : ℂ) * (A.trace ^ 2 - (A ^ 2).trace)) •
              (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ
            deriv (fun s ↦ thirdRowForcing3 f (s, X s)) t ≠
        (A ^ 2 - A.trace • A + ((1 / 2 : ℂ) * (A.trace ^ 2 - (A ^ 2).trace)) •
            (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ thirdRowForcing3 f (t, X t) := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]
  let f : ℝ × ℂ → ℂ := fun p ↦ (p.1 : ℂ)
  let X : ℝ → Fin 3 → ℂ := fun s ↦ ![0, 0, ((s ^ 2 / 2 : ℝ) : ℂ)]
  have hf_cd : ContDiff ℝ ⊤ f := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hX_cd : ContDiff ℝ ⊤ X := by
    rw [contDiff_pi]; intro i; fin_cases i
    exacts [contDiff_const, contDiff_const,
      Complex.ofRealCLM.contDiff.comp ((contDiff_id.pow 2).div_const 2)]
  have hX_deriv : ∀ s : ℝ, HasDerivAt X (A *ᵥ X s + thirdRowForcing3 f (s, X s)) s := by
    intro s; refine hasDerivAt_fin_three ?_ ?_ ?_
    · have hrhs : (A *ᵥ X s + thirdRowForcing3 f (s, X s)) 0 = 0 := by simp [X, A, f]
      rw [hrhs]; exact hasDerivAt_const s (0 : ℂ)
    · have hrhs : (A *ᵥ X s + thirdRowForcing3 f (s, X s)) 1 = 0 := by simp [X, A, f]
      rw [hrhs]; exact hasDerivAt_const s (0 : ℂ)
    · have hrhs : (A *ᵥ X s + thirdRowForcing3 f (s, X s)) 2 = (s : ℂ) := by simp [X, A, f]
      rw [hrhs]
      have hdR : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := by
        simpa [mul_div_cancel_left₀] using (hasDerivAt_pow 2 s).div_const (2 : ℝ)
      simpa only [X, Function.comp_def, Complex.ofRealCLM_apply, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hdR
  have hX_init : X 0 = 0 := by ext i; fin_cases i <;> simp [X]
  have hX_sol := IsSemilinearCauchySol.of_forall_hasDerivAt hX_deriv hX_init
  refine ⟨A, Prod.fst, f, 0, 0, X, 1, contDiff_fst, fun _ ↦ rfl, hf_cd, hX_cd, hX_deriv, hX_sol,
    by norm_num, fun hbad ↦ ?_⟩
  have hcor := corol2_vector_fin_three (hf_cd.of_le le_top) hX_sol
  have hdiff := congr_fun (hbad.trans (hcor.2.2.1 1 (by norm_num)).symm) 2
  have hdF : ∀ i : Fin 3, deriv (fun s ↦ thirdRowForcing3 f (s, X s)) 1 i =
      deriv (fun s ↦ thirdRowForcing3 f (s, X s) i) 1 := fun i ↦ by
    have hp := iteratedDeriv_pi_apply_of_contDiffOn isOpen_Ioi hcor.2.1 (k := 1) (by decide)
      (t := 1) (by norm_num) i
    rwa [iteratedDeriv_one, iteratedDeriv_one] at hp
  have hdF2 : deriv (fun s ↦ thirdRowForcing3 f (s, X s)) 1 2 = 1 := by
    rw [hdF 2]; simpa using deriv_ofReal_comp (contDiffAt_id (x := (1 : ℝ)) (n := (1 : ℕ∞ω))) le_rfl
  have hdF0 : deriv (fun s ↦ thirdRowForcing3 f (s, X s)) 1 0 = 0 := by rw [hdF 0]; simp
  have hdF1 : deriv (fun s ↦ thirdRowForcing3 f (s, X s)) 1 1 = 0 := by rw [hdF 1]; simp
  have htr : A.trace = 1 := by simp [A, Matrix.trace, Fin.sum_univ_three]
  have htr2 : (A ^ 2).trace = 1 := by simp [A, sq, Matrix.trace, Fin.sum_univ_three]
  simp only [Pi.sub_apply] at hdiff
  have heval1 : ((A + ((1 / 2 : ℂ) * (A.trace ^ 2 - (A ^ 2).trace)) •
      (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ deriv (fun s ↦ thirdRowForcing3 f (s, X s)) 1) 2 = 0 := by
    rw [htr, htr2]; simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hdF0, hdF1, hdF2]
  have heval2 : ((A - A.trace • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ
      deriv (fun s ↦ thirdRowForcing3 f (s, X s)) 1) 2 = -1 := by
    rw [htr]; simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hdF0, hdF1, hdF2]
  rw [heval1, heval2, sub_zero] at hdiff; norm_num at hdiff

/-- **Counterexample to the printed $x_{02}$ coefficient in $x''(\tau)$**: for
$A = \mathrm{diag}(1, 1, 0) \in M_3(\mathbb{C})$, $f = 0$, $\tau = 0$, $X_0 = [0, 1, 0]^\top$, and
$X(t) = [0, e^t, 0]^\top$, $x_1''(0) = 0$, whereas the printed coefficient gives $1 \ne 0$. -/
theorem corol2_printed_init_x02_coeff_counterexample :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (f : ℝ × ℂ → ℂ) (τ : ℝ) (X₀ : Fin 3 → ℂ) (X : ℝ → Fin 3 → ℂ),
      ContDiff ℝ ⊤ f ∧ ContDiff ℝ ⊤ X ∧
      (∀ t : ℝ, HasDerivAt X (A *ᵥ X t + thirdRowForcing3 f (t, X t)) t) ∧
      IsSemilinearCauchySol A (thirdRowForcing3 f) τ X₀ X ∧
      iteratedDeriv 2 (fun s ↦ X s 0) τ = 0 ∧
      derivWithin (derivWithin (fun s ↦ X s 0) (Set.Ici τ)) (Set.Ici τ) τ = 0 ∧
      iteratedDeriv 2 (fun s ↦ X s 0) τ ≠
        (A 0 0 ^ 2 + A 0 1 * A 1 0 + A 0 2 * A 2 0) * X₀ 0 +
          (A 0 0 * A 1 1 + A 0 1 * A 1 1 + A 0 2 * A 2 1) * X₀ 1 +
          (A 0 0 * A 0 2 + A 0 1 * A 1 2 + A 0 2 * A 2 2) * X₀ 2 + A 0 2 * f (0, X₀ 0) := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]
  let f : ℝ × ℂ → ℂ := 0; let X₀ : Fin 3 → ℂ := ![0, 1, 0]
  let X : ℝ → Fin 3 → ℂ := fun t ↦ ![0, Complex.exp t, 0]
  have hf_cd : ContDiff ℝ ⊤ f := contDiff_const
  have hX_cd : ContDiff ℝ ⊤ X := by
    rw [contDiff_pi]; intro i; fin_cases i
    exacts [contDiff_const, Complex.contDiff_exp.comp Complex.ofRealCLM.contDiff, contDiff_const]
  have hX_deriv : ∀ t : ℝ, HasDerivAt X (A *ᵥ X t + thirdRowForcing3 f (t, X t)) t := by
    intro t; refine hasDerivAt_fin_three ?_ ?_ ?_
    · have hrhs : (A *ᵥ X t + thirdRowForcing3 f (t, X t)) 0 = 0 := by simp [X, A, f]
      rw [hrhs]; exact hasDerivAt_const t (0 : ℂ)
    · have hrhs : (A *ᵥ X t + thirdRowForcing3 f (t, X t)) 1 = Complex.exp t := by simp [X, A, f]
      rw [hrhs]; simpa [X] using (Complex.hasDerivAt_exp (t : ℂ)).comp_ofReal
    · have hrhs : (A *ᵥ X t + thirdRowForcing3 f (t, X t)) 2 = 0 := by simp [X, A, f]
      rw [hrhs]; exact hasDerivAt_const t (0 : ℂ)
  have hX_init : X 0 = X₀ := by ext i; fin_cases i <;> simp [X, X₀]
  have hX_sol := IsSemilinearCauchySol.of_forall_hasDerivAt hX_deriv hX_init
  have hi2 : iteratedDeriv 2 (fun s ↦ X s 0) 0 = 0 := by simp [X]
  have hdw2 : derivWithin (derivWithin (fun s ↦ X s 0) (Set.Ici 0)) (Set.Ici 0) 0 = 0 := by
    have h := (isScalarThirdOrderCauchySol_iff.mp
      (corol2_scalar_first_component (hf_cd.of_le le_top) hX_sol)).2.2.2.2.2.2
    rw [h, corol2InitSecondDeriv_def]; simp [A, X₀, f]
  refine ⟨A, f, 0, X₀, X, hf_cd, hX_cd, hX_deriv, hX_sol, hi2, hdw2, by rw [hi2]; simp [A, X₀, f]⟩

/-- **Counterexample to the printed $+\alpha_{13} f(0, x_{01})$ term in $x''(\tau)$**: for
$A = E_{13} \in M_3(\mathbb{C})$, smooth forcing $f(t, x) = t$, $\tau = 1$, $X_0 = 0$, and
$X(t) = [(t - 1)^3 / 6 + (t - 1)^2 / 2,\; 0,\; (t^2 - 1) / 2]^\top$, $x_1''(1) = 1 \ne 0$. -/
theorem corol2_printed_init_tau_zero_counterexample :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (fR : ℝ × ℝ → ℝ) (f : ℝ × ℂ → ℂ)
      (τ : ℝ) (X₀ : Fin 3 → ℂ) (X : ℝ → Fin 3 → ℂ),
      ContDiff ℝ ⊤ fR ∧ (∀ p : ℝ × ℂ, f p = (fR (p.1, p.2.re) : ℂ)) ∧
      ContDiff ℝ ⊤ f ∧ ContDiff ℝ ⊤ X ∧
      (∀ t : ℝ, HasDerivAt X (A *ᵥ X t + thirdRowForcing3 f (t, X t)) t) ∧
      IsSemilinearCauchySol A (thirdRowForcing3 f) τ X₀ X ∧
      iteratedDeriv 2 (fun s ↦ X s 0) τ = 1 ∧
      derivWithin (derivWithin (fun s ↦ X s 0) (Set.Ici τ)) (Set.Ici τ) τ = 1 ∧
      iteratedDeriv 2 (fun s ↦ X s 0) τ ≠
        (A 0 0 ^ 2 + A 0 1 * A 1 0 + A 0 2 * A 2 0) * X₀ 0 +
          (A 0 0 * A 0 1 + A 0 1 * A 1 1 + A 0 2 * A 2 1) * X₀ 1 +
          (A 0 0 * A 0 2 + A 0 1 * A 1 2 + A 0 2 * A 2 2) * X₀ 2 + A 0 2 * f (0, X₀ 0) := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]]
  let f : ℝ × ℂ → ℂ := fun p ↦ (p.1 : ℂ)
  let X : ℝ → Fin 3 → ℂ := fun t ↦
    ![(((t - 1) ^ 3 / 6 + (t - 1) ^ 2 / 2 : ℝ) : ℂ), 0, (((t ^ 2 - 1) / 2 : ℝ) : ℂ)]
  have hf_cd : ContDiff ℝ ⊤ f := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hX_cd : ContDiff ℝ ⊤ X := by
    rw [contDiff_pi]; intro i; fin_cases i
    exacts [Complex.ofRealCLM.contDiff.comp
        ((((contDiff_id.sub contDiff_const).pow 3).div_const 6).add
          (((contDiff_id.sub contDiff_const).pow 2).div_const 2)),
      contDiff_const,
      Complex.ofRealCLM.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const 2)]
  have hX_deriv : ∀ t : ℝ, HasDerivAt X (A *ᵥ X t + thirdRowForcing3 f (t, X t)) t := by
    intro t; refine hasDerivAt_fin_three ?_ ?_ ?_
    · have hrhs : (A *ᵥ X t + thirdRowForcing3 f (t, X t)) 0 = (((t ^ 2 - 1) / 2 : ℝ) : ℂ) := by
        simp [X, A, f]
      rw [hrhs]
      have hsub : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
      have hd1 : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 3 / 6 + (s - 1) ^ 2 / 2)
          ((t ^ 2 - 1) / 2) t :=
        ((((hasDerivAt_pow 3 (t - 1)).scomp t hsub).div_const (6 : ℝ)).add
          (((hasDerivAt_pow 2 (t - 1)).scomp t hsub).div_const (2 : ℝ))).congr_deriv
          (by simp only [smul_eq_mul]; ring)
      simpa only [X, Function.comp_def, Complex.ofRealCLM_apply, Matrix.cons_val_zero] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd1
    · have hrhs : (A *ᵥ X t + thirdRowForcing3 f (t, X t)) 1 = 0 := by simp [X, A, f]
      rw [hrhs]; exact hasDerivAt_const t (0 : ℂ)
    · have hrhs : (A *ᵥ X t + thirdRowForcing3 f (t, X t)) 2 = (t : ℂ) := by simp [X, A, f]
      rw [hrhs]
      have hd3 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 - 1) / 2) t t :=
        (((hasDerivAt_pow 2 t).sub_const 1).div_const (2 : ℝ)).congr_deriv (by ring)
      simpa only [X, Function.comp_def, Complex.ofRealCLM_apply, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd3
  have hX_init : X 1 = 0 := by ext i; fin_cases i <;> simp [X]
  have hX_sol := IsSemilinearCauchySol.of_forall_hasDerivAt hX_deriv hX_init
  have hi2 : iteratedDeriv 2 (fun s ↦ X s 0) 1 = 1 := by
    rw [(corol2_init_derivs_first_component hX_deriv hX_init).2, corol2InitSecondDeriv_def]
    simp [A, f]
  have hdw2 : derivWithin (derivWithin (fun s ↦ X s 0) (Set.Ici 1)) (Set.Ici 1) 1 = 1 := by
    have h := (isScalarThirdOrderCauchySol_iff.mp
      (corol2_scalar_first_component (hf_cd.of_le le_top) hX_sol)).2.2.2.2.2.2
    rw [h, corol2InitSecondDeriv_def]; simp [A, f]
  refine ⟨A, Prod.fst, f, 1, 0, X, contDiff_fst, fun _ ↦ rfl, hf_cd, hX_cd, hX_deriv, hX_sol, hi2,
    hdw2, by rw [hi2]; simp [A, f]⟩

/-- Non-degenerate forced $2 \times 2$ benchmark witness inhabiting `IsScalarSecondOrderCauchySol`
with nonzero trace, nonzero determinant, and nonzero coupling entry $A_{0, 1} = 1 \ne 0$. -/
theorem exists_nondegenerate_corol1_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (f : ℝ × ℂ → ℂ) (X₀ : Fin 2 → ℂ) (X : ℝ → Fin 2 → ℂ),
      A.trace ≠ 0 ∧ A.det ≠ 0 ∧ A 0 1 ≠ 0 ∧ f (1, X 1 0) ≠ 0 ∧
      ContDiff ℝ 1 f ∧ IsSemilinearCauchySol A (secondRowForcing2 f) 0 X₀ X ∧
      IsScalarSecondOrderCauchySol A f 0 X₀ (fun t ↦ X t 0) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![-1, -1]]
  let f : ℝ × ℂ → ℂ := fun p ↦ (1 : ℂ) + p.2
  let X₀ : Fin 2 → ℂ := ![0, 1]; let X : ℝ → Fin 2 → ℂ := fun t ↦ ![(t : ℂ), 1]
  have hf_cd : ContDiff ℝ 1 f := contDiff_const.add contDiff_snd
  have hX_deriv : ∀ t : ℝ, HasDerivAt X (A *ᵥ X t + secondRowForcing2 f (t, X t)) t := by
    intro t; refine hasDerivAt_fin_two ?_ ?_
    · have hrhs : (A *ᵥ X t + secondRowForcing2 f (t, X t)) 0 = 1 := by simp [X, A, f]
      rw [hrhs]
      simpa only [X, Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one,
        Matrix.cons_val_zero] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)
    · have hrhs : (A *ᵥ X t + secondRowForcing2 f (t, X t)) 1 = 0 := by simp [X, A, f]
      rw [hrhs]; exact hasDerivAt_const t (1 : ℂ)
  have hX_init : X 0 = X₀ := by ext i; fin_cases i <;> simp [X, X₀]
  have hX_sol := IsSemilinearCauchySol.of_forall_hasDerivAt hX_deriv hX_init
  refine ⟨A, f, X₀, X, by simp [A, Matrix.trace, Fin.sum_univ_two],
    by simp [A, Matrix.det_fin_two], by simp [A], by simp [X, f], hf_cd, hX_sol,
    corol1_scalar_first_component hf_cd hX_sol⟩

/-- Non-degenerate forced $3 \times 3$ benchmark witness inhabiting `IsScalarThirdOrderCauchySol`
where both scalar forcing coefficients $A_{0, 2} = 1 \ne 0$ and
$A_{0, 1} A_{1, 2} - A_{1, 1} A_{0, 2} = 1 \ne 0$ are simultaneously active. -/
theorem exists_nondegenerate_corol2_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (f : ℝ × ℂ → ℂ) (X₀ : Fin 3 → ℂ) (X : ℝ → Fin 3 → ℂ),
      A 0 2 ≠ 0 ∧ (A 0 1 * A 1 2 - A 1 1 * A 0 2) ≠ 0 ∧ f (1, X 1 0) ≠ 0 ∧
      ContDiff ℝ 2 f ∧ IsSemilinearCauchySol A (thirdRowForcing3 f) 0 X₀ X ∧
      IsScalarThirdOrderCauchySol A f 0 X₀ (fun t ↦ X t 0) := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 1, 1], ![0, 1, 2], ![0, 0, 0]]
  let f : ℝ × ℂ → ℂ := fun p ↦ (p.1 : ℂ); let X₀ : Fin 3 → ℂ := ![0, -2, 0]
  let X : ℝ → Fin 3 → ℂ := fun t ↦
    ![((-(t ^ 3) / 6 - t ^ 2 - 2 * t : ℝ) : ℂ), ((-(t ^ 2) - 2 * t - 2 : ℝ) : ℂ),
      ((t ^ 2 / 2 : ℝ) : ℂ)]
  have hf_cd : ContDiff ℝ 2 f := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hX_deriv : ∀ t : ℝ, HasDerivAt X (A *ᵥ X t + thirdRowForcing3 f (t, X t)) t := by
    intro t; refine hasDerivAt_fin_three ?_ ?_ ?_
    · have hd0 : HasDerivAt (fun s : ℝ ↦ -(s ^ 3) / 6 - s ^ 2 - 2 * s)
          ((-(t ^ 2) - 2 * t - 2) + t ^ 2 / 2) t :=
        (((((hasDerivAt_pow 3 t).neg).div_const (6 : ℝ)).sub (hasDerivAt_pow 2 t)).sub
          ((hasDerivAt_id t).const_mul (2 : ℝ))).congr_deriv (by ring)
      have hrhs : (A *ᵥ X t + thirdRowForcing3 f (t, X t)) 0 =
          (((-(t ^ 2) - 2 * t - 2) + t ^ 2 / 2 : ℝ) : ℂ) := by simp [X, A, f]
      rw [hrhs]
      simpa only [X, Function.comp_def, Complex.ofRealCLM_apply, Matrix.cons_val_zero] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd0
    · have hd1 : HasDerivAt (fun s : ℝ ↦ -(s ^ 2) - 2 * s - 2)
          ((-(t ^ 2) - 2 * t - 2) + 2 * (t ^ 2 / 2)) t :=
        ((((hasDerivAt_pow 2 t).neg).sub ((hasDerivAt_id t).const_mul (2 : ℝ))).sub_const
          2).congr_deriv (by ring)
      have hrhs : (A *ᵥ X t + thirdRowForcing3 f (t, X t)) 1 =
          (((-(t ^ 2) - 2 * t - 2) + 2 * (t ^ 2 / 2) : ℝ) : ℂ) := by simp [X, A, f]; ring
      rw [hrhs]
      simpa only [X, Function.comp_def, Complex.ofRealCLM_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd1
    · have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        simpa [mul_div_cancel_left₀] using (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      have hrhs : (A *ᵥ X t + thirdRowForcing3 f (t, X t)) 2 = (t : ℂ) := by simp [X, A, f]
      rw [hrhs]
      simpa only [X, Function.comp_def, Complex.ofRealCLM_apply, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd2
  have hX_init : X 0 = X₀ := by ext i; fin_cases i <;> simp [X, X₀]
  have hX_sol := IsSemilinearCauchySol.of_forall_hasDerivAt hX_deriv hX_init
  refine ⟨A, f, X₀, X, by simp [A], by simp [A]; norm_num, by simp [f], hf_cd, hX_sol,
    corol2_scalar_first_component hf_cd hX_sol⟩

end Papers.arxiv_2210_01976
