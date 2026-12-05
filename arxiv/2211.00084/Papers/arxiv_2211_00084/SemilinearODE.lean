module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando V. Ravelo, Pedro S. Peixoto,
   Martin Schreiber, "An explicit exponential time integrator based on Faber polynomials and its
   application to seismic wave modelling", arXiv:2211.00084, https://arxiv.org/abs/2211.00084.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.PhiSeries
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Complex Semilinear ODEs and Variation-of-Constants Formula (Section 2.1)

Formalization of the first-order complex semilinear ordinary differential equation framework from
Section 2.1 of Ravelo, Peixoto, and Schreiber (`arXiv:2211.00084`), verified under standard Lean
axioms:

1. The classical solution predicate `IsComplexSemilinearODESolution` for
   $u'(t) = H u(t) + f(t, u(t))$ on $\mathbb{R} \to \mathbb{C}^n$.
2. Exact two-way Duhamel variation-of-constants equivalence
   `isComplexSemilinearODESolution_iff_duhamel`.
3. Closed-form Duhamel evaluation for monomial and Taylor-polynomial forcing in terms of the
   entire matrix $\varphi$-functions `NumericalAnalysis.phiSeries`.
4. Positive and negative non-vacuity witnesses on $\mathbb{C}^2$.

## Main declarations

- `Papers.arxiv_2211_00084.IsComplexSemilinearODESolution`,
  `Papers.arxiv_2211_00084.isComplexSemilinearODESolution_def`,
  `Papers.arxiv_2211_00084.isComplexSemilinearODESolution_iff`,
  `Papers.arxiv_2211_00084.IsComplexSemilinearODESolution.continuous`.
- `Papers.arxiv_2211_00084.isComplexSemilinearODESolution_iff_duhamel`.
- `Papers.arxiv_2211_00084.duhamelComplexMonomialIntegral_eq`,
  `Papers.arxiv_2211_00084.duhamelComplexPolyForcing_eq`.
- `Papers.arxiv_2211_00084.exists_isComplexSemilinearODESolution_fin2`,
  `Papers.arxiv_2211_00084.exists_not_isComplexSemilinearODESolution_fin2`.

## Source correspondence

- `manuscript_Faber_polynomials.tex` (Section 2.1, ll. 125–137):
  - `\label{eq_1st_ord}`: `IsComplexSemilinearODESolution`,
    `isComplexSemilinearODESolution_iff`, `IsComplexSemilinearODESolution.continuous`.
  - `\label{eq_const_var}`: `isComplexSemilinearODESolution_iff_duhamel`,
    `duhamelComplexMonomialIntegral_eq`, `duhamelComplexPolyForcing_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory NormedSpace
open scoped Matrix Topology

namespace Papers.arxiv_2211_00084

/-! ### Complex Semilinear ODEs and Duhamel Variation-of-Constants Formula -/

section ComplexSemilinearODE

variable {n : Type*} [Fintype n]

/-- Classical solution predicate for the first-order complex semilinear ordinary differential
equation $u'(t) = H u(t) + f(t, u(t))$ on $\mathbb{R}$ with state space $\mathbb{C}^n$. -/
def IsComplexSemilinearODESolution (H : Matrix n n ℂ) (f : ℝ → (n → ℂ) → (n → ℂ))
    (u : ℝ → n → ℂ) : Prop :=
  ∀ t : ℝ, HasDerivAt u (H *ᵥ u t + f t (u t)) t

/-- Definitional unfolding of `IsComplexSemilinearODESolution`. -/
theorem isComplexSemilinearODESolution_def (H : Matrix n n ℂ) (f : ℝ → (n → ℂ) → (n → ℂ))
    (u : ℝ → n → ℂ) :
    IsComplexSemilinearODESolution H f u =
      ∀ t : ℝ, HasDerivAt u (H *ᵥ u t + f t (u t)) t := rfl

/-- Characterization of `IsComplexSemilinearODESolution` via pointwise time derivatives. -/
@[simp, grind =]
theorem isComplexSemilinearODESolution_iff {H : Matrix n n ℂ} {f : ℝ → (n → ℂ) → (n → ℂ)}
    {u : ℝ → n → ℂ} :
    IsComplexSemilinearODESolution H f u ↔ ∀ t : ℝ, HasDerivAt u (H *ᵥ u t + f t (u t)) t :=
  Iff.rfl

/-- Every classical solution of `IsComplexSemilinearODESolution` is continuous on $\mathbb{R}$. -/
theorem IsComplexSemilinearODESolution.continuous {H : Matrix n n ℂ} {f : ℝ → (n → ℂ) → (n → ℂ)}
    {u : ℝ → n → ℂ} (hu : IsComplexSemilinearODESolution H f u) : Continuous u :=
  Differentiable.continuous fun t ↦ (hu t).differentiableAt

variable [DecidableEq n]

private theorem continuous_exp_smul_mulVec (H : Matrix n n ℂ) {g : ℝ → n → ℂ}
    (hg : Continuous g) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • H) *ᵥ g s := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  have hexp : Continuous fun s : ℝ ↦ NormedSpace.exp (s • H) :=
    (differentiable_exp_smul_const ℝ H).continuous
  exact continuous_pi fun i ↦
    continuous_finsetSum _ fun l _ ↦ (hexp.matrix_elem i l).mul ((continuous_apply l).comp hg)

private theorem hasDerivAt_exp_smul_mulVec_apply (H : Matrix n n ℂ) {g : ℝ → n → ℂ}
    {g' : n → ℂ} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • H) *ᵥ g s)
      (H *ᵥ (NormedSpace.exp (t • H) *ᵥ g t) + NormedSpace.exp (t • H) *ᵥ g') t := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  have hA : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • H)) (H * NormedSpace.exp (t • H)) t :=
    hasDerivAt_exp_smul_const' H t
  rw [hasDerivAt_pi] at hg ⊢
  intro i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
  have hsum : HasDerivAt (fun s : ℝ ↦ ∑ j : n, NormedSpace.exp (s • H) i j * g s j)
      (∑ j : n, ((H * NormedSpace.exp (t • H)) i j * g t j +
        NormedSpace.exp (t • H) i j * g' j)) t := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hij : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • H) i j)
        ((H * NormedSpace.exp (t • H)) i j) t := by
      let e : Matrix n n ℂ →L[ℝ] ℂ :=
        { toLinearMap :=
            { toFun := fun M ↦ M i j
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun r M ↦ by
                change (r • M) i j = r • M i j
                simp [Matrix.smul_apply] }
          cont := continuous_id.matrix_elem i j }
      exact e.hasFDerivAt.comp_hasDerivAt t hA
    exact hij.mul (hg j)
  refine hsum.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  congr 1
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem hasDerivAt_exp_neg_smul_mulVec_apply (H : Matrix n n ℂ) {g : ℝ → n → ℂ}
    {g' : n → ℂ} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • H) *ᵥ g s)
      (NormedSpace.exp ((-t) • H) *ᵥ (g' - H *ᵥ g t)) t := by
  have heq : (fun s : ℝ ↦ NormedSpace.exp ((-s) • H) *ᵥ g s) =
      fun s : ℝ ↦ NormedSpace.exp (s • (-H)) *ᵥ g s := by ext s i; simp [neg_smul, smul_neg]
  rw [heq]
  refine (hasDerivAt_exp_smul_mulVec_apply (-H) hg).congr_deriv ?_
  have hcomm : (-H) * NormedSpace.exp (t • (-H)) = NormedSpace.exp (t • (-H)) * (-H) :=
    ((Commute.refl (-H)).smul_right t).exp_right
  rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, Matrix.neg_mulVec, smul_neg,
    ← neg_smul, Matrix.mulVec_sub, Matrix.mulVec_neg]
  abel

private theorem exp_smul_mul_exp_smul (H : Matrix n n ℂ) (a b : ℝ) :
    NormedSpace.exp (a • H) * NormedSpace.exp (b • H) = NormedSpace.exp ((a + b) • H) := by
  rw [add_smul]
  exact (Matrix.exp_add_of_commute (a • H) (b • H)
    (((Commute.refl H).smul_left a).smul_right b)).symm

private theorem exp_smul_mulVec_intervalIntegral (H : Matrix n n ℂ) (c a b : ℝ)
    {g : ℝ → n → ℂ} (hg : IntervalIntegrable g volume a b) :
    NormedSpace.exp (c • H) *ᵥ (∫ s in a..b, g s) =
      ∫ s in a..b, NormedSpace.exp (c • H) *ᵥ g s := by
  let T : (n → ℂ) →L[ℝ] (n → ℂ) :=
    { toLinearMap :=
        { toFun := fun v ↦ NormedSpace.exp (c • H) *ᵥ v
          map_add' := fun u v ↦ Matrix.mulVec_add _ u v
          map_smul' := fun r v ↦ by
            simp only [RingHom.id_apply, Matrix.mulVec_smul] }
      cont := continuous_pi fun i ↦
        continuous_finsetSum _ fun l _ ↦ continuous_const.mul (continuous_apply l) }
  exact (T.intervalIntegral_comp_comm hg).symm

/-- Exact two-way Duhamel variation-of-constants characterization for complex matrix semilinear
ODEs: when $s \mapsto f(s, u(s))$ is continuous on $\mathbb{R}$, $u$ solves
$u'(t) = H u(t) + f(t, u(t))$ everywhere iff $u$ is continuous and satisfies
$u(t) = \exp((t - t_0) H) u(t_0) + \int_{t_0}^{t} \exp((t - \tau) H) f(\tau, u(\tau))\,d\tau$
for all $t_0, t \in \mathbb{R}$. -/
theorem isComplexSemilinearODESolution_iff_duhamel {H : Matrix n n ℂ}
    {f : ℝ → (n → ℂ) → (n → ℂ)} {u : ℝ → n → ℂ} (hf : Continuous fun s ↦ f s (u s)) :
    IsComplexSemilinearODESolution H f u ↔
      (Continuous u ∧ ∀ t₀ t : ℝ,
        u t = NormedSpace.exp ((t - t₀) • H) *ᵥ u t₀ +
          ∫ τ in t₀..t, NormedSpace.exp ((t - τ) • H) *ᵥ f τ (u τ)) := by
  constructor
  · intro hu
    refine ⟨hu.continuous, fun t₀ t ↦ ?_⟩
    let F : ℝ → n → ℂ := fun τ ↦ NormedSpace.exp ((-τ) • H) *ᵥ u τ
    let g : ℝ → n → ℂ := fun τ ↦ NormedSpace.exp ((-τ) • H) *ᵥ f τ (u τ)
    have hF_deriv : ∀ τ ∈ Set.uIcc t₀ t, HasDerivAt F (g τ) τ := fun τ _ ↦ by
      refine (hasDerivAt_exp_neg_smul_mulVec_apply H (hu τ)).congr_deriv ?_
      simp [g]
    have hg_cont : Continuous g := by
      simpa only [g, neg_smul, ← smul_neg] using continuous_exp_smul_mulVec (-H) hf
    have hg_int : IntervalIntegrable g volume t₀ t := hg_cont.intervalIntegrable t₀ t
    have hmul := congrArg (fun v : n → ℂ ↦ NormedSpace.exp (t • H) *ᵥ v)
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hg_int)
    rw [exp_smul_mulVec_intervalIntegral H t t₀ t hg_int, Matrix.mulVec_sub] at hmul
    have hFt : NormedSpace.exp (t • H) *ᵥ F t = u t := by
      dsimp only [F]
      rw [Matrix.mulVec_mulVec, exp_smul_mul_exp_smul, add_neg_cancel, zero_smul,
        NormedSpace.exp_zero, Matrix.one_mulVec]
    have hFt₀ : NormedSpace.exp (t • H) *ᵥ F t₀ = NormedSpace.exp ((t - t₀) • H) *ᵥ u t₀ := by
      dsimp only [F]
      rw [Matrix.mulVec_mulVec, exp_smul_mul_exp_smul, ← sub_eq_add_neg]
    have hint_eq : ∫ τ in t₀..t, NormedSpace.exp (t • H) *ᵥ g τ =
        ∫ τ in t₀..t, NormedSpace.exp ((t - τ) • H) *ᵥ f τ (u τ) :=
      intervalIntegral.integral_congr fun τ _ ↦ by
        dsimp only [g]; rw [Matrix.mulVec_mulVec, exp_smul_mul_exp_smul, ← sub_eq_add_neg]
    rw [hFt, hFt₀, hint_eq] at hmul
    exact eq_add_of_sub_eq' hmul.symm
  · rintro ⟨_, hduh⟩ t
    let g : ℝ → n → ℂ := fun τ ↦ NormedSpace.exp ((-τ) • H) *ᵥ f τ (u τ)
    have hg_cont : Continuous g := by
      simpa only [g, neg_smul, ← smul_neg] using continuous_exp_smul_mulVec (-H) hf
    let G : ℝ → n → ℂ := fun r ↦ u 0 + ∫ τ in (0 : ℝ)..r, g τ
    have hG_deriv : HasDerivAt G (g t) t := by
      simpa only [G] using (intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable 0 t)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt).const_add (u 0)
    have hu_eq : u = fun r : ℝ ↦ NormedSpace.exp (r • H) *ᵥ G r := by
      ext r i
      have hr := hduh 0 r
      simp only [sub_zero] at hr
      rw [hr]
      dsimp only [G]
      rw [Matrix.mulVec_add,
        exp_smul_mulVec_intervalIntegral H r 0 r (hg_cont.intervalIntegrable 0 r)]
      have hcongr : ∫ τ in (0 : ℝ)..r, NormedSpace.exp ((r - τ) • H) *ᵥ f τ (u τ) =
          ∫ τ in (0 : ℝ)..r, NormedSpace.exp (r • H) *ᵥ g τ :=
        intervalIntegral.integral_congr fun τ _ ↦ by
          dsimp only [g]; rw [Matrix.mulVec_mulVec, exp_smul_mul_exp_smul, ← sub_eq_add_neg]
      rw [hcongr]
    rw [hu_eq]
    refine (hasDerivAt_exp_smul_mulVec_apply H hG_deriv).congr_deriv ?_
    dsimp only [g]
    rw [← congr_fun hu_eq t, Matrix.mulVec_mulVec, exp_smul_mul_exp_smul, add_neg_cancel,
      zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]

end ComplexSemilinearODE

/-! ### Exact Duhamel Integrals for Monomial and Polynomial Forcing -/

section PolynomialDuhamel

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Exact Duhamel integral response of a complex matrix $H$ to monomial forcing
$\tau \mapsto \frac{(\tau - t_0)^j}{j!} v$ over $[t_0, t]$ for every $t_0, t \in \mathbb{R}$:
$\int_{t_0}^t \exp((t - \tau) H) \left(\frac{(\tau - t_0)^j}{j!} v\right)\,d\tau =
(t - t_0)^{j+1} \varphi_{j+1}((t - t_0) H) v$. -/
theorem duhamelComplexMonomialIntegral_eq (H : Matrix n n ℂ) (j : ℕ) (t₀ t : ℝ) (v : n → ℂ) :
    ∫ τ in t₀..t,
        NormedSpace.exp ((t - τ) • H) *ᵥ (((τ - t₀) ^ j / (j.factorial : ℝ)) • v) =
      ((t - t₀) ^ (j + 1)) • (NumericalAnalysis.phiSeries (j + 1) ((t - t₀) • H) *ᵥ v) := by
  have hshift := intervalIntegral.integral_comp_add_right
    (fun s : ℝ ↦ NormedSpace.exp ((t - s) • H) *ᵥ
      (((s - t₀) ^ j / (j.factorial : ℝ)) • v)) t₀ (a := 0) (b := t - t₀)
  simp only [zero_add, sub_add_cancel] at hshift
  have hrew : (∫ s in (0 : ℝ)..t - t₀,
        NormedSpace.exp ((t - (s + t₀)) • H) *ᵥ (((s + t₀ - t₀) ^ j / (j.factorial : ℝ)) • v)) =
      ∫ s in (0 : ℝ)..t - t₀,
        NormedSpace.exp (((t - t₀) - s) • H) *ᵥ ((s ^ j / (j.factorial : ℝ)) • v) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [add_sub_cancel_right, show t - (s + t₀) = (t - t₀) - s by ring]
  rw [← hshift, hrew]
  generalize hdt_eq : t - t₀ = dt
  by_cases hdt : dt = 0
  · subst hdt; simp [zero_pow (Nat.succ_ne_zero j)]
  · have hcomp := intervalIntegral.integral_comp_mul_left
      (fun s : ℝ ↦ NormedSpace.exp ((dt - s) • H) *ᵥ ((s ^ j / (j.factorial : ℝ)) • v))
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := dt) hdt
    simp only [mul_zero, mul_one] at hcomp
    have hsubst : ∫ s in (0 : ℝ)..dt,
          NormedSpace.exp ((dt - s) • H) *ᵥ ((s ^ j / (j.factorial : ℝ)) • v) =
        dt • ∫ θ in (0 : ℝ)..1,
          NormedSpace.exp ((dt - dt * θ) • H) *ᵥ (((dt * θ) ^ j / (j.factorial : ℝ)) • v) := by
      rw [hcomp, smul_inv_smul₀ hdt]
    rw [hsubst, NumericalAnalysis.matrix_phiSeries_succ_mulVec_eq_integral,
      ← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Matrix.mulVec_smul, smul_smul, smul_smul]
    congr 1
    · rw [mul_pow, pow_succ']; ring
    · rw [show dt - dt * θ = (1 - θ) * dt by ring, mul_smul]

/-- Exact Duhamel integral response of a complex matrix $H$ to Taylor-polynomial forcing
$\tau \mapsto \sum_{j=0}^{p-1} \frac{(\tau - t_0)^j}{j!} c_j$ over $[t_0, t]$:
$\int_{t_0}^t \exp((t - \tau) H) \left(\sum_{j=0}^{p-1} \frac{(\tau - t_0)^j}{j!} c_j\right) d\tau
= \sum_{j=0}^{p-1} (t - t_0)^{j+1} \varphi_{j+1}((t - t_0) H) c_j$. -/
theorem duhamelComplexPolyForcing_eq (H : Matrix n n ℂ) (p : ℕ) (t₀ t : ℝ)
    (c : Fin p → n → ℂ) :
    ∫ τ in t₀..t,
        NormedSpace.exp ((t - τ) • H) *ᵥ
          (∑ j : Fin p, ((τ - t₀) ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) • c j) =
      ∑ j : Fin p,
        ((t - t₀) ^ ((j : ℕ) + 1)) •
          (NumericalAnalysis.phiSeries ((j : ℕ) + 1) ((t - t₀) • H) *ᵥ c j) := by
  have hrew : (fun τ : ℝ ↦ NormedSpace.exp ((t - τ) • H) *ᵥ
        (∑ j : Fin p, ((τ - t₀) ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) • c j)) =
      fun τ : ℝ ↦ ∑ j : Fin p,
        NormedSpace.exp ((t - τ) • H) *ᵥ
          (((τ - t₀) ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) • c j) := by
    ext τ i; simp [Matrix.mulVec_sum]
  rw [hrew, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ duhamelComplexMonomialIntegral_eq H j t₀ t (c j)
  · intro j _
    have hexp : Continuous fun τ : ℝ ↦ NormedSpace.exp ((t - τ) • H) := by
      open scoped Matrix.Norms.L2Operator in
      let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
      exact (differentiable_exp_smul_const ℝ H).continuous.comp
        (continuous_const.sub continuous_id)
    exact (continuous_pi fun i ↦ continuous_finsetSum _ fun l _ ↦
      (hexp.matrix_elem i l).mul
        (((((continuous_id.sub continuous_const).pow (j : ℕ)).div_const _).smul
          continuous_const).comp (continuous_id : Continuous fun x : ℝ ↦ x))).intervalIntegrable
      t₀ t

end PolynomialDuhamel

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Positive non-vacuity witness on $\mathbb{C}^2$ (`Fin 2`): there exist a nonzero matrix
$H \in \mathbb{C}^{2 \times 2}$, nonzero forcing $f$, and non-constant trajectory $u$ satisfying
`IsComplexSemilinearODESolution H f u`. -/
theorem exists_isComplexSemilinearODESolution_fin2 :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℂ) (f : ℝ → (Fin 2 → ℂ) → (Fin 2 → ℂ))
      (u : ℝ → Fin 2 → ℂ),
      H ≠ 0 ∧ u 1 ≠ u 0 ∧ IsComplexSemilinearODESolution H f u := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let f : ℝ → (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun _ _ i ↦ if i = 1 then 1 else 0
  let u : ℝ → Fin 2 → ℂ := fun t i ↦ if i = 0 then ((t ^ 2 / 2 : ℝ) : ℂ) else (t : ℂ)
  refine ⟨H, f, u, ?_, ?_, fun t ↦ ?_⟩
  · intro h0
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h0
    simp [H] at h01
  · intro hu
    have hu1 := congrFun hu 1
    simp [u] at hu1
  · rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have hd : HasDerivAt (fun s : ℝ ↦ ((s ^ 2 / 2 : ℝ) : ℂ)) (t : ℂ) t := by
        have hre : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
          simpa using ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
        exact hre.ofReal_comp
      refine hd.congr_deriv ?_
      simp [H, f, u, Matrix.mulVec, dotProduct]
    · have hd : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := by
        simpa using (hasDerivAt_id t).ofReal_comp
      refine hd.congr_deriv ?_
      simp [H, f, u, Matrix.mulVec, dotProduct]

/-- Negative witness on $\mathbb{C}^2$ (`Fin 2`): there exist $H$, $f$, and a continuous
trajectory $u$ failing `IsComplexSemilinearODESolution H f u`. -/
theorem exists_not_isComplexSemilinearODESolution_fin2 :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℂ) (f : ℝ → (Fin 2 → ℂ) → (Fin 2 → ℂ))
      (u : ℝ → Fin 2 → ℂ),
      Continuous u ∧ ¬ IsComplexSemilinearODESolution H f u := by
  refine ⟨0, fun _ _ _ ↦ 1, fun _ _ ↦ 0, continuous_const, fun h ↦ ?_⟩
  have h0 := (hasDerivAt_pi.mp (h 0)) 0
  simp only [Matrix.zero_mulVec, zero_add] at h0
  exact one_ne_zero (h0.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ)))

end Witnesses

end Papers.arxiv_2211_00084
