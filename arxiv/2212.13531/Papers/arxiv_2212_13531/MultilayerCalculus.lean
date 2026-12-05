module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2212_13531.MultilayerDefs
public import Papers.arxiv_2212_13531.NtkMatrixAndGradientFlow
public import Papers.arxiv_2212_13531.PinnLossesAndOperator

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gangal, Luis Kim, Sean P. Carney,
   "Physics informed neural networks for elliptic equations with oscillatory differential
   operators", arXiv:2212.13531, https://arxiv.org/abs/2212.13531. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Multilayer Neural Network Spatial/Parameter Calculus and Uniform $C^2$ Bounds

This module formalizes the recursive first and second spatial derivatives of `mlHiddenEval`,
uniform `C^2` bounds across parameter families (`exists_uniform_c2_bound_mlHiddenEval`),
parameter differentiability and `C^1` smoothness (`differentiable_ellipticOp1D_mlRealize_param`,
`contDiff_mlRealize_param`), and readout-weight linearity of `ellipticOp1D`
(`coordDeriv_ellipticOp1D_mlOutWeight`) from Section 3 / Appendix B (`second_thm_proof.tex`) of
Arnav Gangal, Luis Kim, and Sean P. Carney, *Physics informed neural networks for elliptic
equations with oscillatory differential operators*, `arXiv:2212.13531v2` (2023). All results are
proved under standard Lean axioms.

## Main declarations

- **Spatial derivatives & uniform $C^2$ bounds**:
  `Papers.arxiv_2212_13531.differentiable_mlHiddenEval`,
  `hasDerivAt_mlHiddenEval_succ`, `deriv_mlHiddenEval_succ`, `deriv_deriv_mlHiddenEval_succ`,
  `exists_uniform_c2_bound_mlHiddenEval`.
- **Parameter differentiability & $C^1$ smoothness**:
  `differentiable_mlHiddenEval_param`, `differentiable_mlRealize_param`,
  `differentiable_deriv_mlHiddenEval_param`, `differentiable_deriv_deriv_mlHiddenEval_param`,
  `differentiable_ellipticOp1D_mlRealize_param`, `contDiff_mlHiddenEval_param`,
  `contDiff_mlRealize_param`.
- **Readout-weight linearity**: `coordDeriv_ellipticOp1D_mlOutWeight`.

## Source correspondence

- `second_thm_proof.tex:27–31, 63–129`: `coordDeriv_ellipticOp1D_mlOutWeight`,
  `deriv_mlHiddenEval_succ`, `deriv_deriv_mlHiddenEval_succ`,
  `exists_uniform_c2_bound_mlHiddenEval`.
-/

@[expose] public section

namespace Papers.arxiv_2212_13531

open Filter Topology

/-! ### Chain Rule, Uniform `C^2` Bounds, Parameter Smoothness, and Readout Linearity -/

section CalculusAndBounds

/-- Spatial differentiability of hidden neuron evaluations for differentiable `sigma`. -/
theorem differentiable_mlHiddenEval {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    {sigma : ℝ → ℝ} (hsigma : Differentiable ℝ sigma) (th : MultiLayerParam Λ d → ℝ)
    (l : ℕ) (hl : l ≤ Λ) (i : Fin (d ⟨l, Nat.lt_succ_of_le hl⟩)) :
    Differentiable ℝ (fun x ↦ mlHiddenEval sigma th l hl x i) := by
  induction l with
  | zero => exact differentiable_id
  | succ l ih =>
    let l' : Fin Λ := ⟨l, hl⟩
    change Differentiable ℝ (fun x ↦ sigma ((∑ j : Fin (d l'.castSucc), mlWeight th l' i j *
      mlHiddenEval sigma th l (Nat.le_of_lt hl) x j) + mlBias th l' i))
    exact hsigma.comp ((Differentiable.fun_sum fun j _ ↦
      (ih (Nat.le_of_lt hl) j).const_mul _).add_const _)

/-- One-step spatial derivative `HasDerivAt` for hidden layer `l + 1`. -/
theorem hasDerivAt_mlHiddenEval_succ {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    {sigma : ℝ → ℝ} (hsigma : ContDiff ℝ 1 sigma) (th : MultiLayerParam Λ d → ℝ)
    {l : ℕ} (hl : l + 1 ≤ Λ) (i : Fin (d ⟨l + 1, Nat.lt_succ_of_le hl⟩)) (x : ℝ) :
    let l' : Fin Λ := ⟨l, hl⟩
    HasDerivAt (fun y ↦ mlHiddenEval sigma th (l + 1) hl y i) (deriv sigma
        ((∑ j : Fin (d l'.castSucc), mlWeight th l' i j * mlHiddenEval sigma th l
          (Nat.le_of_lt hl) x j) + mlBias th l' i) *
        ∑ j : Fin (d l'.castSucc), mlWeight th l' i j *
          deriv (fun y ↦ mlHiddenEval sigma th l (Nat.le_of_lt hl) y j) x) x := by
  intro l'; have hdiff_sig : Differentiable ℝ sigma := hsigma.differentiable one_ne_zero
  exact (hdiff_sig _).hasDerivAt.comp x ((HasDerivAt.fun_sum fun j _ ↦
    ((differentiable_mlHiddenEval hdiff_sig th l _ j x).hasDerivAt).const_mul _).add_const _)

/-- One-step spatial derivative formula for hidden layer `l + 1`. -/
theorem deriv_mlHiddenEval_succ {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    {sigma : ℝ → ℝ} (hsigma : ContDiff ℝ 1 sigma) (th : MultiLayerParam Λ d → ℝ)
    {l : ℕ} (hl : l + 1 ≤ Λ) (i : Fin (d ⟨l + 1, Nat.lt_succ_of_le hl⟩)) (x : ℝ) :
    let l' : Fin Λ := ⟨l, hl⟩
    deriv (fun y ↦ mlHiddenEval sigma th (l + 1) hl y i) x = deriv sigma
        ((∑ j : Fin (d l'.castSucc), mlWeight th l' i j * mlHiddenEval sigma th l
          (Nat.le_of_lt hl) x j) + mlBias th l' i) *
        ∑ j : Fin (d l'.castSucc), mlWeight th l' i j *
          deriv (fun y ↦ mlHiddenEval sigma th l (Nat.le_of_lt hl) y j) x :=
  (hasDerivAt_mlHiddenEval_succ hsigma th hl i x).deriv

/-- Second spatial derivative formula for hidden layer `l + 1` when `ContDiff ℝ 2 sigma`. -/
theorem deriv_deriv_mlHiddenEval_succ {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    {sigma : ℝ → ℝ} (hsigma : ContDiff ℝ 2 sigma) (th : MultiLayerParam Λ d → ℝ)
    {l : ℕ} (hl : l + 1 ≤ Λ) (i : Fin (d ⟨l + 1, Nat.lt_succ_of_le hl⟩)) (x : ℝ) :
    let l' : Fin Λ := ⟨l, hl⟩
    let z := (∑ j : Fin (d l'.castSucc),
      mlWeight th l' i j * mlHiddenEval sigma th l (Nat.le_of_lt hl) x j) + mlBias th l' i
    let z' := ∑ j : Fin (d l'.castSucc),
      mlWeight th l' i j * deriv (fun y ↦ mlHiddenEval sigma th l (Nat.le_of_lt hl) y j) x
    let z'' := ∑ j : Fin (d l'.castSucc), mlWeight th l' i j *
      deriv (deriv (fun y ↦ mlHiddenEval sigma th l (Nat.le_of_lt hl) y j)) x
    deriv (deriv (fun y ↦ mlHiddenEval sigma th (l + 1) hl y i)) x =
      deriv (deriv sigma) z * z' * z' + deriv sigma z * z'' := by
  intro l' z z' z''; have hsigma1 : ContDiff ℝ 1 sigma := hsigma.of_le (by norm_num)
  have hz : HasDerivAt (fun y ↦ (∑ j : Fin (d l'.castSucc), mlWeight th l' i j *
      mlHiddenEval sigma th l (Nat.le_of_lt hl) y j) + mlBias th l' i) z' x :=
    (HasDerivAt.fun_sum fun j _ ↦ ((differentiable_mlHiddenEval
      (hsigma1.differentiable one_ne_zero) th l _ j x).hasDerivAt).const_mul _).add_const _
  have hs' : HasDerivAt (fun y ↦ deriv sigma ((∑ j : Fin (d l'.castSucc), mlWeight th l' i j *
      mlHiddenEval sigma th l (Nat.le_of_lt hl) y j) + mlBias th l' i))
      (deriv (deriv sigma) z * z') x := by
    simpa [Function.comp_def] using (hsigma.differentiable_deriv_two z).hasDerivAt.comp x hz
  have hz' : HasDerivAt (fun y ↦ ∑ j : Fin (d l'.castSucc), mlWeight th l' i j *
      deriv (fun w ↦ mlHiddenEval sigma th l (Nat.le_of_lt hl) w j) y) z'' x :=
    HasDerivAt.fun_sum fun j _ ↦
      (((contDiff_mlHiddenEval hsigma th l _ j).differentiable_deriv_two x).hasDerivAt).const_mul _
  rw [show deriv (fun y ↦ mlHiddenEval sigma th (l + 1) hl y i) = fun y ↦ deriv sigma
      ((∑ j : Fin (d l'.castSucc), mlWeight th l' i j * mlHiddenEval sigma th l
        (Nat.le_of_lt hl) y j) + mlBias th l' i) * ∑ j : Fin (d l'.castSucc), mlWeight th l' i j *
        deriv (fun w ↦ mlHiddenEval sigma th l (Nat.le_of_lt hl) w j) y from
    funext fun y ↦ deriv_mlHiddenEval_succ hsigma1 th hl i y]
  exact (hs'.mul hz').deriv

private lemma abs_sum_mul_le {ι : Type*} [Fintype ι] (w u : ι → ℝ) {C M : ℝ}
    (hC : 0 ≤ C) (hw : ∀ j, |w j| ≤ C) (hu : ∀ j, |u j| ≤ M) :
    |∑ j : ι, w j * u j| ≤ (Fintype.card ι : ℝ) * C * M :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun j _ ↦ (abs_mul _ _).le).trans
    <| (Finset.sum_le_sum fun j _ ↦ mul_le_mul (hw j) (hu j) (abs_nonneg _) hC).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc])

private lemma exists_abs_bound_on_symmIcc {f : ℝ → ℝ} (hf : Continuous f) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ Set.Icc (-R) R, |f z| ≤ K := by
  obtain ⟨z₀, _, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by linarith : -R ≤ R)) hf.abs.continuousOn
  exact ⟨|f z₀|, abs_nonneg _, fun _ hz ↦ hmax hz⟩

private lemma exists_uniform_c2_bound_upto {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    {sigma : ℝ → ℝ} (hsigma : ContDiff ℝ 2 sigma) {eps0 T C xL xR : ℝ}
    {th : ℝ → ℝ → MultiLayerParam Λ d → ℝ} (hbd : ∀ eps ∈ Set.Ioo 0 eps0, ∀ t ∈ Set.Icc 0 T,
      ∀ p : MultiLayerParam Λ d, |th eps t p| ≤ C) :
    ∀ k : ℕ, ∃ M₀ M₁ M₂ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      ∀ (l : ℕ), l ≤ k → ∀ (hl : l ≤ Λ), ∀ eps ∈ Set.Ioo 0 eps0, ∀ t ∈ Set.Icc 0 T,
        ∀ x ∈ Set.Icc xL xR, ∀ i : Fin (d ⟨l, Nat.lt_succ_of_le hl⟩),
          |mlHiddenEval sigma (th eps t) l hl x i| ≤ M₀ ∧
          |deriv (fun y ↦ mlHiddenEval sigma (th eps t) l hl y i) x| ≤ M₁ ∧
          |deriv (deriv (fun y ↦ mlHiddenEval sigma (th eps t) l hl y i)) x| ≤ M₂
  | 0 => by
    refine ⟨max |xL| |xR|, 1, 0, le_max_of_le_left (abs_nonneg _), zero_le_one, le_rfl, ?_⟩
    intro l hlk hl eps _ t _ x hx i; obtain rfl : l = 0 := Nat.eq_zero_of_le_zero hlk
    have hfun : (fun y ↦ mlHiddenEval sigma (th eps t) 0 hl y i) = fun y ↦ y := rfl
    have hx_bd : |mlHiddenEval sigma (th eps t) 0 hl x i| ≤ max |xL| |xR| := by
      change |x| ≤ max |xL| |xR|
      exact abs_le.mpr ⟨by linarith [neg_abs_le xL, le_max_left |xL| |xR|, hx.1],
        by linarith [le_abs_self xR, le_max_right |xL| |xR|, hx.2]⟩
    exact ⟨hx_bd, by rw [hfun, deriv_id'']; simp, by rw [hfun, deriv_id'', deriv_const]; simp⟩
  | k + 1 => by
    obtain ⟨M₀, M₁, M₂, hM₀, hM₁, hM₂, ih⟩ := exists_uniform_c2_bound_upto hsigma hbd k
    by_cases hk1 : k + 1 ≤ Λ
    · let k' : Fin Λ := ⟨k, hk1⟩; let C' : ℝ := max C 0; have hC' : 0 ≤ C' := le_max_right C 0
      let Rz : ℝ := (d k'.castSucc : ℝ) * C' * M₀ + C'
      obtain ⟨K₀, _, hb₀⟩ := exists_abs_bound_on_symmIcc hsigma.continuous (by positivity : 0 ≤ Rz)
      obtain ⟨K₁, hK₁, hb₁⟩ := exists_abs_bound_on_symmIcc
        (hsigma.continuous_deriv (by norm_num)) (by positivity : 0 ≤ Rz)
      obtain ⟨K₂, hK₂, hb₂⟩ := exists_abs_bound_on_symmIcc
        ((hsigma.deriv' (n := 1)).continuous_deriv le_rfl) (by positivity : 0 ≤ Rz)
      let B₁ : ℝ := (d k'.castSucc : ℝ) * C' * M₁; let B₂ : ℝ := (d k'.castSucc : ℝ) * C' * M₂
      refine ⟨max M₀ K₀, max M₁ (K₁ * B₁), max M₂ (K₂ * B₁ * B₁ + K₁ * B₂),
        le_max_of_le_left hM₀, le_max_of_le_left hM₁, le_max_of_le_left hM₂,
        fun l hlk hl eps heps t ht x hx i ↦ ?_⟩
      rcases lt_or_eq_of_le hlk with hlt | rfl
      · have ih_l := ih l (Nat.lt_succ_iff.mp hlt) hl eps heps t ht x hx i
        exact ⟨ih_l.1.trans (le_max_left _ _), ih_l.2.1.trans (le_max_left _ _),
          ih_l.2.2.trans (le_max_left _ _)⟩
      · have hW : ∀ j, |mlWeight (th eps t) k' i j| ≤ C' := fun j ↦
          (hbd eps heps t ht (.weight k' i j)).trans (le_max_left C 0)
        have hz_mem : (∑ j : Fin (d k'.castSucc), mlWeight (th eps t) k' i j *
            mlHiddenEval sigma (th eps t) k (Nat.le_of_lt hk1) x j) + mlBias (th eps t) k' i ∈
            Set.Icc (-Rz) Rz := by
          have hsum := abs_sum_mul_le (mlWeight (th eps t) k' i)
            (fun j ↦ mlHiddenEval sigma (th eps t) k (Nat.le_of_lt hk1) x j) hC' hW
            fun j ↦ (ih k le_rfl (Nat.le_of_lt hk1) eps heps t ht x hx j).1
          simp only [Fintype.card_fin] at hsum
          have htot := add_le_add hsum ((hbd eps heps t ht (.bias k' i)).trans (le_max_left C 0))
          exact abs_le.mp <| (abs_add_le _ _).trans (by dsimp only [Rz, C'] at htot ⊢; exact htot)
        have hz'_bd : |∑ j : Fin (d k'.castSucc), mlWeight (th eps t) k' i j *
            deriv (fun y ↦ mlHiddenEval sigma (th eps t) k (Nat.le_of_lt hk1) y j) x| ≤ B₁ := by
          simpa [B₁, Fintype.card_fin] using abs_sum_mul_le (mlWeight (th eps t) k' i)
            (fun j ↦ deriv (fun y ↦ mlHiddenEval sigma (th eps t) k (Nat.le_of_lt hk1) y j) x)
            hC' hW fun j ↦ (ih k le_rfl (Nat.le_of_lt hk1) eps heps t ht x hx j).2.1
        have hz''_bd : |∑ j : Fin (d k'.castSucc), mlWeight (th eps t) k' i j * deriv (deriv
            (fun y ↦ mlHiddenEval sigma (th eps t) k (Nat.le_of_lt hk1) y j)) x| ≤ B₂ := by
          simpa [B₂, Fintype.card_fin] using abs_sum_mul_le (mlWeight (th eps t) k' i)
            (fun j ↦ deriv (deriv (fun y ↦
              mlHiddenEval sigma (th eps t) k (Nat.le_of_lt hk1) y j)) x)
            hC' hW fun j ↦ (ih k le_rfl (Nat.le_of_lt hk1) eps heps t ht x hx j).2.2
        refine ⟨(hb₀ _ hz_mem).trans (le_max_right _ _), ?_, ?_⟩
        · rw [deriv_mlHiddenEval_succ (hsigma.of_le (by norm_num)) (th eps t) hl i x, abs_mul]
          exact (mul_le_mul (hb₁ _ hz_mem) hz'_bd (abs_nonneg _) hK₁).trans (le_max_right _ _)
        · rw [deriv_deriv_mlHiddenEval_succ hsigma (th eps t) hl i x]
          refine ((abs_add_le _ _).trans ?_).trans (le_max_right _ _)
          rw [abs_mul, abs_mul, abs_mul]; have hB₁ : 0 ≤ B₁ := by positivity
          exact add_le_add (mul_le_mul (mul_le_mul (hb₂ _ hz_mem) hz'_bd (abs_nonneg _) hK₂)
            hz'_bd (abs_nonneg _) (mul_nonneg hK₂ hB₁))
            (mul_le_mul (hb₁ _ hz_mem) hz''_bd (abs_nonneg _) hK₁)
    · exact ⟨M₀, M₁, M₂, hM₀, hM₁, hM₂, fun l hlk hl ↦ ih l (by omega) hl⟩

/-- Uniform `C^2` bounds for `mlHiddenEval` and its first two spatial derivatives across all
layers `0 ≤ l ≤ Λ`, `eps ∈ Set.Ioo 0 eps0`, `t ∈ Set.Icc 0 T`, and `x ∈ Set.Icc xL xR`,
independently of `eps` and `t`. -/
theorem exists_uniform_c2_bound_mlHiddenEval {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    {sigma : ℝ → ℝ} (hsigma : ContDiff ℝ 2 sigma)
    {eps0 T C : ℝ} {th : ℝ → ℝ → MultiLayerParam Λ d → ℝ}
    (hbd : ∀ eps ∈ Set.Ioo 0 eps0, ∀ t ∈ Set.Icc 0 T,
      ∀ p : MultiLayerParam Λ d, |th eps t p| ≤ C) (xL xR : ℝ) :
    ∃ M₀ M₁ M₂ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      ∀ (l : ℕ) (hl : l ≤ Λ), ∀ eps ∈ Set.Ioo 0 eps0, ∀ t ∈ Set.Icc 0 T,
        ∀ x ∈ Set.Icc xL xR, ∀ i : Fin (d ⟨l, Nat.lt_succ_of_le hl⟩),
          |mlHiddenEval sigma (th eps t) l hl x i| ≤ M₀ ∧
          |deriv (fun y ↦ mlHiddenEval sigma (th eps t) l hl y i) x| ≤ M₁ ∧
          |deriv (deriv (fun y ↦ mlHiddenEval sigma (th eps t) l hl y i)) x| ≤ M₂ := by
  obtain ⟨M₀, M₁, M₂, hM₀, hM₁, hM₂, h⟩ := exists_uniform_c2_bound_upto hsigma hbd Λ
  exact ⟨M₀, M₁, M₂, hM₀, hM₁, hM₂, fun l hl ↦ h l hl hl⟩

private lemma differentiable_paramProj {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (p : MultiLayerParam Λ d) :
    Differentiable ℝ (fun w : MultiLayerParam Λ d → ℝ ↦ w p) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) p).differentiable

/-- Parameter differentiability of hidden neuron evaluations when `sigma` is differentiable. -/
theorem differentiable_mlHiddenEval_param {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    {sigma : ℝ → ℝ} (hsigma : Differentiable ℝ sigma)
    (l : ℕ) (hl : l ≤ Λ) (x : ℝ) (i : Fin (d ⟨l, Nat.lt_succ_of_le hl⟩)) :
    Differentiable ℝ (fun w : MultiLayerParam Λ d → ℝ ↦ mlHiddenEval sigma w l hl x i) := by
  induction l with
  | zero => exact differentiable_const x
  | succ l ih =>
    let l' : Fin Λ := ⟨l, hl⟩
    change Differentiable ℝ (fun w ↦ sigma ((∑ j : Fin (d l'.castSucc),
      w (.weight l' i j) * mlHiddenEval sigma w l (Nat.le_of_lt hl) x j) + w (.bias l' i)))
    exact hsigma.comp ((Differentiable.fun_sum fun j _ ↦
      (differentiable_paramProj (.weight l' i j)).mul (ih _ j)).add
      (differentiable_paramProj (.bias l' i)))

/-- Parameter differentiability of `w ↦ mlRealize sigma hd0 w x`. -/
theorem differentiable_mlRealize_param {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (hd0 : d 0 = 1)
    {sigma : ℝ → ℝ} (hsigma : Differentiable ℝ sigma) (x : ℝ) :
    Differentiable ℝ (fun w : MultiLayerParam Λ d → ℝ ↦ mlRealize sigma hd0 w x) := by
  rw [show (fun w : MultiLayerParam Λ d → ℝ ↦ mlRealize sigma hd0 w x) = fun w ↦
      ∑ γ : Fin (d (Fin.last Λ)), w (.outWeight γ) * mlHiddenEval sigma w Λ le_rfl x γ +
        w .outBias from funext fun w ↦ mlRealize_eq sigma hd0 w x]
  exact (Differentiable.fun_sum fun γ _ ↦ (differentiable_paramProj (.outWeight γ)).mul
    (differentiable_mlHiddenEval_param hsigma Λ le_rfl x γ)).add (differentiable_paramProj .outBias)

/-- Parameter differentiability of first spatial derivative of `mlHiddenEval` (`ContDiff ℝ 2`). -/
theorem differentiable_deriv_mlHiddenEval_param {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    {sigma : ℝ → ℝ} (hsigma : ContDiff ℝ 2 sigma)
    (l : ℕ) (hl : l ≤ Λ) (x : ℝ) (i : Fin (d ⟨l, Nat.lt_succ_of_le hl⟩)) :
    Differentiable ℝ (fun w : MultiLayerParam Λ d → ℝ ↦
      deriv (fun y ↦ mlHiddenEval sigma w l hl y i) x) := by
  induction l with
  | zero =>
    rw [show (fun w : MultiLayerParam Λ d → ℝ ↦ deriv (fun y ↦
        mlHiddenEval sigma w 0 hl y i) x) = fun _ ↦ 1 from
      funext fun w ↦ by change deriv (fun y : ℝ ↦ y) x = 1; rw [deriv_id'']]
    exact differentiable_const 1
  | succ l ih =>
    have hsigma1 : ContDiff ℝ 1 sigma := hsigma.of_le (by norm_num); let l' : Fin Λ := ⟨l, hl⟩
    rw [show (fun w : MultiLayerParam Λ d → ℝ ↦
        deriv (fun y ↦ mlHiddenEval sigma w (l + 1) hl y i) x) = fun w ↦ deriv sigma
          ((∑ j : Fin (d l'.castSucc), w (.weight l' i j) * mlHiddenEval sigma w l
            (Nat.le_of_lt hl) x j) + w (.bias l' i)) * ∑ j : Fin (d l'.castSucc),
            w (.weight l' i j) * deriv (fun y ↦ mlHiddenEval sigma w l (Nat.le_of_lt hl) y j) x
      from funext fun w ↦ deriv_mlHiddenEval_succ hsigma1 w hl i x]
    exact (hsigma.differentiable_deriv_two.comp ((Differentiable.fun_sum fun j _ ↦
        (differentiable_paramProj (.weight l' i j)).mul (differentiable_mlHiddenEval_param
          (hsigma1.differentiable one_ne_zero) l _ x j)).add
        (differentiable_paramProj (.bias l' i)))).mul
      (Differentiable.fun_sum fun j _ ↦ (differentiable_paramProj (.weight l' i j)).mul (ih _ j))

/-- Parameter differentiability of second spatial derivative of `mlHiddenEval` (`ContDiff ℝ 3`). -/
theorem differentiable_deriv_deriv_mlHiddenEval_param {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    {sigma : ℝ → ℝ} (hsigma : ContDiff ℝ 3 sigma)
    (l : ℕ) (hl : l ≤ Λ) (x : ℝ) (i : Fin (d ⟨l, Nat.lt_succ_of_le hl⟩)) :
    Differentiable ℝ (fun w : MultiLayerParam Λ d → ℝ ↦
      deriv (deriv (fun y ↦ mlHiddenEval sigma w l hl y i)) x) := by
  have hsigma2 : ContDiff ℝ 2 sigma := hsigma.of_le (by norm_num)
  have hsigma1 : ContDiff ℝ 1 sigma := hsigma.of_le (by norm_num)
  induction l with
  | zero =>
    rw [show (fun w : MultiLayerParam Λ d → ℝ ↦ deriv (deriv (fun y ↦
        mlHiddenEval sigma w 0 hl y i)) x) = fun _ ↦ 0 from funext fun w ↦ by
      change deriv (deriv (fun y : ℝ ↦ y)) x = 0; rw [deriv_id'', deriv_const]]
    exact differentiable_const 0
  | succ l ih =>
    let l' : Fin Λ := ⟨l, hl⟩
    rw [show (fun w : MultiLayerParam Λ d → ℝ ↦ deriv (deriv (fun y ↦
        mlHiddenEval sigma w (l + 1) hl y i)) x) = fun w ↦
          let z := (∑ j : Fin (d l'.castSucc), w (.weight l' i j) *
              mlHiddenEval sigma w l (Nat.le_of_lt hl) x j) + w (.bias l' i)
          let z' := ∑ j : Fin (d l'.castSucc), w (.weight l' i j) *
              deriv (fun y ↦ mlHiddenEval sigma w l (Nat.le_of_lt hl) y j) x
          let z'' := ∑ j : Fin (d l'.castSucc), w (.weight l' i j) *
              deriv (deriv (fun y ↦ mlHiddenEval sigma w l (Nat.le_of_lt hl) y j)) x
          deriv (deriv sigma) z * z' * z' + deriv sigma z * z'' from
      funext fun w ↦ deriv_deriv_mlHiddenEval_succ hsigma2 w hl i x]
    have hz : Differentiable ℝ (fun w : MultiLayerParam Λ d → ℝ ↦ (∑ j : Fin (d l'.castSucc),
        w (.weight l' i j) * mlHiddenEval sigma w l (Nat.le_of_lt hl) x j) + w (.bias l' i)) :=
      (Differentiable.fun_sum fun (j : Fin (d l'.castSucc)) _ ↦
        (differentiable_paramProj (.weight l' i j)).mul (differentiable_mlHiddenEval_param
          (hsigma1.differentiable one_ne_zero) l (Nat.le_of_lt hl) x j)).add
        (differentiable_paramProj (.bias l' i))
    have hz' : Differentiable ℝ (fun w : MultiLayerParam Λ d → ℝ ↦ ∑ j : Fin (d l'.castSucc),
        w (.weight l' i j) * deriv (fun y ↦ mlHiddenEval sigma w l (Nat.le_of_lt hl) y j) x) :=
      Differentiable.fun_sum fun (j : Fin (d l'.castSucc)) _ ↦
        (differentiable_paramProj (.weight l' i j)).mul
          (differentiable_deriv_mlHiddenEval_param hsigma2 l (Nat.le_of_lt hl) x j)
    have hz'' : Differentiable ℝ (fun w : MultiLayerParam Λ d → ℝ ↦ ∑ j : Fin (d l'.castSucc),
        w (.weight l' i j) * deriv (deriv (fun y ↦
          mlHiddenEval sigma w l (Nat.le_of_lt hl) y j)) x) :=
      Differentiable.fun_sum fun (j : Fin (d l'.castSucc)) _ ↦
        (differentiable_paramProj (.weight l' i j)).mul (ih (Nat.le_of_lt hl) j)
    exact ((((hsigma.deriv' (n := 2)).differentiable_deriv_two.comp hz).mul hz').mul hz').add
      ((hsigma2.differentiable_deriv_two.comp hz).mul hz'')

/-- Parameter differentiability of `w ↦ ellipticOp1D a eps (mlRealize sigma hd0 w) x` when
`ContDiff ℝ 3 sigma` and `DifferentiableAt ℝ a (x / eps)`. -/
theorem differentiable_ellipticOp1D_mlRealize_param {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    (hd0 : d 0 = 1) {sigma a : ℝ → ℝ} (hsigma : ContDiff ℝ 3 sigma) {eps x : ℝ}
    (ha : DifferentiableAt ℝ a (x / eps)) :
    Differentiable ℝ
      (fun w : MultiLayerParam Λ d → ℝ ↦ ellipticOp1D a eps (mlRealize sigma hd0 w) x) := by
  have hsigma2 : ContDiff ℝ 2 sigma := hsigma.of_le (by norm_num)
  rw [show (fun w : MultiLayerParam Λ d → ℝ ↦ ellipticOp1D a eps (mlRealize sigma hd0 w) x) =
      fun w ↦ -(a (x / eps) * deriv (deriv (mlRealize sigma hd0 w)) x +
        (1 / eps) * deriv a (x / eps) * deriv (mlRealize sigma hd0 w) x) from
    funext fun w ↦ ellipticOp1D_expanded ha
      ((contDiff_mlRealize hd0 hsigma2 w).differentiable_deriv_two x)]
  have hd1_eq : ∀ w y, deriv (mlRealize sigma hd0 w) y = ∑ γ : Fin (d (Fin.last Λ)),
      w (.outWeight γ) * deriv (fun z ↦ mlHiddenEval sigma w Λ le_rfl z γ) y := fun w y ↦ by
    rw [show mlRealize sigma hd0 w = fun z ↦ ∑ γ : Fin (d (Fin.last Λ)),
        w (.outWeight γ) * mlHiddenEval sigma w Λ le_rfl z γ + w .outBias from
      funext fun z ↦ mlRealize_eq sigma hd0 w z, deriv_add_const]
    exact (HasDerivAt.fun_sum fun γ _ ↦ (((contDiff_mlHiddenEval hsigma2 w Λ le_rfl
      γ).differentiable (by norm_num) y).hasDerivAt).const_mul (w (.outWeight γ))).deriv
  have hd2_eq : ∀ w, deriv (deriv (mlRealize sigma hd0 w)) x = ∑ γ : Fin (d (Fin.last Λ)),
      w (.outWeight γ) * deriv (deriv (fun z ↦ mlHiddenEval sigma w Λ le_rfl z γ)) x :=
    fun w ↦ by
      rw [show deriv (mlRealize sigma hd0 w) = fun y ↦ ∑ γ : Fin (d (Fin.last Λ)),
          w (.outWeight γ) * deriv (fun z ↦ mlHiddenEval sigma w Λ le_rfl z γ) y from
        funext (hd1_eq w)]
      exact (HasDerivAt.fun_sum fun γ _ ↦ (((contDiff_mlHiddenEval hsigma2 w Λ le_rfl
        γ).differentiable_deriv_two x).hasDerivAt).const_mul (w (.outWeight γ))).deriv
  have hd1_diff : Differentiable ℝ (fun w : MultiLayerParam Λ d → ℝ ↦
      deriv (mlRealize sigma hd0 w) x) := by
    rw [show (fun w : MultiLayerParam Λ d → ℝ ↦ deriv (mlRealize sigma hd0 w) x) = fun w ↦
        ∑ γ : Fin (d (Fin.last Λ)), w (.outWeight γ) * deriv (fun z ↦ mlHiddenEval sigma w Λ
          le_rfl z γ) x from funext fun w ↦ hd1_eq w x]
    exact Differentiable.fun_sum fun γ _ ↦ (differentiable_paramProj (.outWeight γ)).mul
      (differentiable_deriv_mlHiddenEval_param hsigma2 Λ le_rfl x γ)
  have hd2_diff : Differentiable ℝ (fun w : MultiLayerParam Λ d → ℝ ↦
      deriv (deriv (mlRealize sigma hd0 w)) x) := by
    rw [show (fun w : MultiLayerParam Λ d → ℝ ↦ deriv (deriv (mlRealize sigma hd0 w)) x) =
        fun w ↦ ∑ γ : Fin (d (Fin.last Λ)), w (.outWeight γ) * deriv (deriv (fun z ↦
          mlHiddenEval sigma w Λ le_rfl z γ)) x from funext hd2_eq]
    exact Differentiable.fun_sum fun γ _ ↦ (differentiable_paramProj (.outWeight γ)).mul
      (differentiable_deriv_deriv_mlHiddenEval_param hsigma Λ le_rfl x γ)
  exact ((hd2_diff.const_mul _).add (hd1_diff.const_mul _)).neg

/-- Parameter `C^1` smoothness of `w ↦ mlHiddenEval sigma w l hl x i` when `sigma` is `C^1`. -/
theorem contDiff_mlHiddenEval_param {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    {sigma : ℝ → ℝ} (hσ : ContDiff ℝ 1 sigma) :
    ∀ (l : ℕ) (hl : l ≤ Λ) (x : ℝ) (i : Fin (d ⟨l, Nat.lt_succ_of_le hl⟩)),
      ContDiff ℝ 1 (fun w : MultiLayerParam Λ d → ℝ ↦ mlHiddenEval sigma w l hl x i)
  | 0, _, x, _ => contDiff_const
  | l + 1, hl, x, i => by
    let l' : Fin Λ := ⟨l, hl⟩
    change ContDiff ℝ 1 (fun w : MultiLayerParam Λ d → ℝ ↦ sigma ((∑ j : Fin (d l'.castSucc),
      mlWeight w l' i j * mlHiddenEval sigma w l (Nat.le_of_lt hl) x j) + mlBias w l' i))
    have hp : ∀ p : MultiLayerParam Λ d, ContDiff ℝ 1 (fun w : MultiLayerParam Λ d → ℝ ↦ w p) :=
      fun p ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) p).contDiff
    exact hσ.comp ((ContDiff.sum fun j _ ↦
      (hp (.weight l' i j)).mul
        (contDiff_mlHiddenEval_param hσ l (Nat.le_of_lt hl) x j)).add (hp (.bias l' i)))

/-- Parameter `C^1` smoothness of `w ↦ mlRealize sigma hd0 w x` when `sigma` is `C^1`. -/
theorem contDiff_mlRealize_param {Λ : ℕ} {d : Fin (Λ + 1) → ℕ} (hd0 : d 0 = 1)
    {sigma : ℝ → ℝ} (hσ : ContDiff ℝ 1 sigma) (x : ℝ) :
    ContDiff ℝ 1 (fun w : MultiLayerParam Λ d → ℝ ↦ mlRealize sigma hd0 w x) := by
  rw [show (fun w : MultiLayerParam Λ d → ℝ ↦ mlRealize sigma hd0 w x) = fun w ↦
      ∑ γ : Fin (d (Fin.last Λ)), w (.outWeight γ) * mlHiddenEval sigma w Λ le_rfl x γ +
        w .outBias from funext fun w ↦ mlRealize_eq sigma hd0 w x]
  have hp : ∀ p : MultiLayerParam Λ d, ContDiff ℝ 1 (fun w : MultiLayerParam Λ d → ℝ ↦ w p) :=
    fun p ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) p).contDiff
  exact (ContDiff.sum fun γ _ ↦ (hp _).mul
    (contDiff_mlHiddenEval_param hσ Λ le_rfl x γ)).add (hp _)

/-- Readout-weight linearity: differentiating `ellipticOp1D a eps (u w) x`
with respect to the readout weight `W^{(Λ+1)}_γ` produces `ellipticOp1D a eps (u^{(Λ)}_γ) x`. -/
theorem coordDeriv_ellipticOp1D_mlOutWeight {Λ : ℕ} {d : Fin (Λ + 1) → ℕ}
    (hd0 : d 0 = 1) {sigma a : ℝ → ℝ} (hsigma : ContDiff ℝ 2 sigma) {eps x : ℝ}
    (ha : DifferentiableAt ℝ a (x / eps)) (th : MultiLayerParam Λ d → ℝ)
    (γ : Fin (d (Fin.last Λ))) :
    coordDeriv (fun w ↦ ellipticOp1D a eps (mlRealize sigma hd0 w) x) th (mlOutWeightParam γ) =
      ellipticOp1D a eps (fun y ↦ mlHiddenEval sigma th Λ le_rfl y γ) x := by
  let uγ : ℝ → ℝ := fun y ↦ mlHiddenEval sigma th Λ le_rfl y γ
  have hrealize : ∀ s : ℝ, mlRealize sigma hd0 (Function.update th (mlOutWeightParam γ) s) =
      ((s - mlOutWeight th γ) • uγ) + mlRealize sigma hd0 th := fun s ↦ by
    ext y; rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mlRealize_eq, mlRealize_eq,
      mlOutBias_update_outWeight]
    simp only [mlOutWeight_update_outWeight, mlHiddenEval_update_outWeight]
    have hsum : (∑ γ' : Fin (d (Fin.last Λ)),
        (if γ' = γ then s else mlOutWeight th γ') * mlHiddenEval sigma th Λ le_rfl y γ') =
        (s - mlOutWeight th γ) * mlHiddenEval sigma th Λ le_rfl y γ +
          ∑ γ' : Fin (d (Fin.last Λ)), mlOutWeight th γ' * mlHiddenEval sigma th Λ le_rfl y γ' := by
      rw [← Finset.add_sum_erase Finset.univ (fun γ' ↦
          (if γ' = γ then s else mlOutWeight th γ') * mlHiddenEval sigma th Λ le_rfl y γ')
          (Finset.mem_univ γ), ← Finset.add_sum_erase Finset.univ (fun γ' ↦
          mlOutWeight th γ' * mlHiddenEval sigma th Λ le_rfl y γ') (Finset.mem_univ γ)]
      have hcongr : Finset.sum (Finset.univ.erase γ) (fun γ' ↦
            (if γ' = γ then s else mlOutWeight th γ') * mlHiddenEval sigma th Λ le_rfl y γ') =
          Finset.sum (Finset.univ.erase γ) (fun γ' ↦
            mlOutWeight th γ' * mlHiddenEval sigma th Λ le_rfl y γ') :=
        Finset.sum_congr rfl fun γ' hγ' ↦ congrArg (· * mlHiddenEval sigma th Λ le_rfl y γ')
          (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hγ'))
      rw [hcongr]; simp; ring
    rw [hsum]; dsimp only [uγ]; ring
  have huγ_c2 : ContDiff ℝ 2 uγ := contDiff_mlHiddenEval hsigma th Λ le_rfl γ
  have hreal_c2 : ContDiff ℝ 2 (mlRealize sigma hd0 th) := contDiff_mlRealize hd0 hsigma th
  have hline : ∀ s : ℝ,
      ellipticOp1D a eps (mlRealize sigma hd0 (Function.update th (mlOutWeightParam γ) s)) x =
        (s - mlOutWeight th γ) * ellipticOp1D a eps uγ x +
          ellipticOp1D a eps (mlRealize sigma hd0 th) x := fun s ↦ by
    rw [hrealize s, ellipticOp1D_add
      (Eventually.of_forall fun y ↦ (huγ_c2.differentiable (by norm_num) y).const_smul _)
      (Eventually.of_forall fun y ↦ hreal_c2.differentiable (by norm_num) y)
      (differentiableAt_ellipticFlux ha ((contDiff_const.smul huγ_c2).differentiable_deriv_two x))
      (differentiableAt_ellipticFlux ha (hreal_c2.differentiable_deriv_two x)), ellipticOp1D_smul]
  rw [coordDeriv_def, show (fun w ↦ ellipticOp1D a eps
      (mlRealize sigma hd0 (Function.update th (mlOutWeightParam γ) w)) x) =
      fun w ↦ (w - mlOutWeight th γ) * ellipticOp1D a eps uγ x +
        ellipticOp1D a eps (mlRealize sigma hd0 th) x from funext hline,
    show th (mlOutWeightParam γ) = mlOutWeight th γ from rfl]
  exact ((((hasDerivAt_id (mlOutWeight th γ)).sub_const _).mul_const _).add_const _).congr_deriv
    (by simp [uγ]) |>.deriv

end CalculusAndBounds

end Papers.arxiv_2212_13531
