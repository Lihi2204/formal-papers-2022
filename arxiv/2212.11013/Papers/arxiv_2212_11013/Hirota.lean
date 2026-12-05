module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Kryński, "Deformations of
   dispersionless Lax systems", arXiv:2212.11013 (v1), https://arxiv.org/abs/2212.11013.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11013.CoordCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Dispersionless Hirota Equation and Lax Representations

This module formalizes the dispersionless Hirota equation and its two Lax representations
from Section 3.1 of Wojciech Kryński, *Deformations of dispersionless Lax systems*
(`arXiv:2212.11013v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_11013.hirotaResidual`,
  `Papers.arxiv_2212_11013.IsHirotaSolutionOn`: residual and solution predicate for the
  dispersionless Hirota equation $a u_1 u_{23} + b u_2 u_{13} + c u_3 u_{12} = 0$.
* `Papers.arxiv_2212_11013.hirotaLaxPair1`,
  `Papers.arxiv_2212_11013.hirotaLaxOperator1`,
  `Papers.arxiv_2212_11013.isLocalLaxOperator_hirotaLaxOperator1`,
  `Papers.arxiv_2212_11013.lieBracket_hirotaLaxPair1`,
  `Papers.arxiv_2212_11013.isHirotaSolutionOn_iff_lieBracket_mem_span`,
  `Papers.arxiv_2212_11013.isHirotaSolutionOn_iff_isLaxSolutionOn`: first Lax pair, locality,
  exact Lie-bracket formula, and Lax integrability equivalence.
* `Papers.arxiv_2212_11013.hirotaLaxPair2`,
  `Papers.arxiv_2212_11013.hirotaLaxOperator2`,
  `Papers.arxiv_2212_11013.isLocalLaxOperator_hirotaLaxOperator2`,
  `Papers.arxiv_2212_11013.lieBracket_hirotaLaxPair2`,
  `Papers.arxiv_2212_11013.isHirotaSolutionOn_iff_isLaxSolutionOn_pair2`:
  polynomial-in-$\lambda$ Lax pair, locality, global Lie-bracket formula (valid for all
  $\lambda \in \mathbb{R}$), and Lax integrability equivalence.
* `Papers.arxiv_2212_11013.hirotaLaxPair2_eq_smul`,
  `Papers.arxiv_2212_11013.hirotaLaxPair2_span_eq`,
  `Papers.arxiv_2212_11013.printed_moebius_span_ne`,
  `Papers.arxiv_2212_11013.hirotaLaxPair2_span_at_spectral`: repaired Möbius equivalence,
  printed-sign counterexample, and foliation tangency at the spectral values $\lambda = \mu_k$.

## Source correspondence

* `deformations.tex`, lines 201–224 (Section 3.1 dispersionless
  Hirota equation, both Lax pairs, Möbius transformation, and spectral foliation tangency).

## Formalization notes

* `deformations.tex`, line 213: the printed Möbius transformation $\lambda \mapsto
  \frac{1}{\lambda_1 - \lambda}$ has a sign discrepancy; the repaired transformation
  $\lambda \mapsto \frac{1}{\lambda - \lambda_1}$ is proved in `hirotaLaxPair2_eq_smul` and
  `hirotaLaxPair2_span_eq`, while `printed_moebius_span_ne` exhibits an explicit counterexample
  to the printed sign. See `Papers/arxiv_2212_11013/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2212_11013

open Filter Set
open scoped ContDiff Manifold Topology

/-! ### Dispersionless Hirota equation and first Lax pair -/

section HirotaPair1

/-- Residual `a u_1 u_{23} + b u_2 u_{13} + c u_3 u_{12}` of the dispersionless Hirota equation on
`ℝ^3` (`Fin 3 → ℝ` with 0-indexed coordinates). -/
noncomputable def hirotaResidual (a b c : ℝ) (u : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  a * coordDeriv 0 u x * coordDeriv2 1 2 u x +
    b * coordDeriv 1 u x * coordDeriv2 0 2 u x +
    c * coordDeriv 2 u x * coordDeriv2 0 1 u x

theorem hirotaResidual_def (a b c : ℝ) (u : (Fin 3 → ℝ) → ℝ) :
    hirotaResidual a b c u = fun x ↦
      a * coordDeriv 0 u x * coordDeriv2 1 2 u x +
        b * coordDeriv 1 u x * coordDeriv2 0 2 u x +
        c * coordDeriv 2 u x * coordDeriv2 0 1 u x := by
  rfl

@[simp]
theorem hirotaResidual_apply (a b c : ℝ) (u : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    hirotaResidual a b c u x =
      a * coordDeriv 0 u x * coordDeriv2 1 2 u x +
        b * coordDeriv 1 u x * coordDeriv2 0 2 u x +
        c * coordDeriv 2 u x * coordDeriv2 0 1 u x := by
  rfl

/-- `u` solves the dispersionless Hirota equation with parameters `(a, b, c)` on `U ⊆ ℝ^3`. -/
def IsHirotaSolutionOn (a b c : ℝ) (U : Set (Fin 3 → ℝ)) (u : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ x ∈ U, hirotaResidual a b c u x = 0

theorem isHirotaSolutionOn_def (a b c : ℝ) (U : Set (Fin 3 → ℝ)) (u : (Fin 3 → ℝ) → ℝ) :
    IsHirotaSolutionOn a b c U u ↔ ∀ x ∈ U, hirotaResidual a b c u x = 0 := by
  rfl

@[simp]
theorem isHirotaSolutionOn_iff (a b c : ℝ) (U : Set (Fin 3 → ℝ)) (u : (Fin 3 → ℝ) → ℝ) :
    IsHirotaSolutionOn a b c U u ↔ ∀ x ∈ U, hirotaResidual a b c u x = 0 := by
  rfl

/-- First Lax pair `(L_0, L_1)` for the dispersionless Hirota equation on `(Fin 3 → ℝ) × ℝ`:
`L_0 = (1 - λ b) ∂_3 - (u_3 / u_1) ∂_1` and `L_1 = (1 + λ c) ∂_2 - (u_2 / u_1) ∂_1`. -/
noncomputable def hirotaLaxPair1 (b c : ℝ) (u : (Fin 3 → ℝ) → ℝ) :
    Fin 2 → ((Fin 3 → ℝ) × ℝ) → ((Fin 3 → ℝ) × ℝ)
  | 0 => fun p ↦
      ((1 - p.2 * b) • stdBasisVec 2 -
        (coordDeriv 2 u p.1 / coordDeriv 0 u p.1) • stdBasisVec 0, 0)
  | 1 => fun p ↦
      ((1 + p.2 * c) • stdBasisVec 1 -
        (coordDeriv 1 u p.1 / coordDeriv 0 u p.1) • stdBasisVec 0, 0)

theorem hirotaLaxPair1_def (b c : ℝ) (u : (Fin 3 → ℝ) → ℝ) :
    hirotaLaxPair1 b c u = fun i p ↦
      if i = 0 then
        ((1 - p.2 * b) • stdBasisVec 2 -
          (coordDeriv 2 u p.1 / coordDeriv 0 u p.1) • stdBasisVec 0, 0)
      else
        ((1 + p.2 * c) • stdBasisVec 1 -
          (coordDeriv 1 u p.1 / coordDeriv 0 u p.1) • stdBasisVec 0, 0) := by
  ext i p : 2
  fin_cases i <;> rfl

@[simp]
theorem hirotaLaxPair1_zero (b c : ℝ) (u : (Fin 3 → ℝ) → ℝ) (p : (Fin 3 → ℝ) × ℝ) :
    hirotaLaxPair1 b c u 0 p =
      ((1 - p.2 * b) • stdBasisVec 2 -
        (coordDeriv 2 u p.1 / coordDeriv 0 u p.1) • stdBasisVec 0, 0) := by
  rfl

@[simp]
theorem hirotaLaxPair1_one (b c : ℝ) (u : (Fin 3 → ℝ) → ℝ) (p : (Fin 3 → ℝ) × ℝ) :
    hirotaLaxPair1 b c u 1 p =
      ((1 + p.2 * c) • stdBasisVec 1 -
        (coordDeriv 1 u p.1 / coordDeriv 0 u p.1) • stdBasisVec 0, 0) := by
  rfl

@[simp]
theorem hirotaLaxPair1_snd (b c : ℝ) (u : (Fin 3 → ℝ) → ℝ) (i : Fin 2)
    (p : (Fin 3 → ℝ) × ℝ) :
    (hirotaLaxPair1 b c u i p).2 = 0 := by
  fin_cases i <;> rfl

/-- Bundle-section Lax operator lifting `hirotaLaxPair1` to sections on `B = (Fin 3 → ℝ) × ℝ`. -/
noncomputable def hirotaLaxOperator1 (b c : ℝ) (i : Fin 2) (s : ((Fin 3 → ℝ) × ℝ) → ℝ) :
    ∀ p : (Fin 3 → ℝ) × ℝ, TangentSpace 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) p :=
  fun p ↦ hirotaLaxPair1 b c (fun y ↦ s (y, p.2)) i p

theorem hirotaLaxOperator1_def (b c : ℝ) (i : Fin 2) (s : ((Fin 3 → ℝ) × ℝ) → ℝ) :
    hirotaLaxOperator1 b c i s = fun p ↦ hirotaLaxPair1 b c (fun y ↦ s (y, p.2)) i p := by
  rfl

@[simp]
theorem hirotaLaxOperator1_apply (b c : ℝ) (i : Fin 2) (s : ((Fin 3 → ℝ) × ℝ) → ℝ)
    (p : (Fin 3 → ℝ) × ℝ) :
    hirotaLaxOperator1 b c i s p = hirotaLaxPair1 b c (fun y ↦ s (y, p.2)) i p := by
  rfl

@[simp]
theorem hirotaLaxOperator1_pullback (b c : ℝ) (i : Fin 2) (u : (Fin 3 → ℝ) → ℝ) :
    hirotaLaxOperator1 b c i (pullbackBundleSection Prod.fst u) = hirotaLaxPair1 b c u i := by
  funext p
  simp only [hirotaLaxOperator1, pullbackBundleSection_apply]
  rfl

/-- Each generator of `hirotaLaxOperator1` is a local differential operator on bundle sections. -/
theorem isLocalLaxOperator_hirotaLaxOperator1 (b c : ℝ) (i : Fin 2) :
    IsLocalLaxOperator (IB := 𝓘(ℝ, (Fin 3 → ℝ) × ℝ)) (hirotaLaxOperator1 b c i) := by
  rw [isLocalLaxOperator_def]
  intro s₁ s₂ p hs
  have hslice : (fun y ↦ s₁ (y, p.2)) =ᶠ[𝓝 p.1] (fun y ↦ s₂ (y, p.2)) :=
    (Continuous.continuousAt
      (by fun_prop : Continuous fun y : Fin 3 → ℝ ↦ (y, p.2))).eventually hs
  fin_cases i
  · dsimp only
    simp only [Fin.zero_eta, hirotaLaxOperator1_apply, hirotaLaxPair1_zero,
      coordDeriv_congr_nhds 0 hslice, coordDeriv_congr_nhds 2 hslice]
    rfl
  · dsimp only
    simp only [Fin.mk_one, hirotaLaxOperator1_apply, hirotaLaxPair1_one,
      coordDeriv_congr_nhds 0 hslice, coordDeriv_congr_nhds 1 hslice]
    rfl

/-- Exact Lie bracket formula `[L_0(u), L_1(u)](x, λ) = -(λ / u_1^2) * Hirota(u) ∂_1` for `C^2`
functions `u` with `u_1(x) ≠ 0` and `a + b + c = 0`. -/
theorem lieBracket_hirotaLaxPair1 {a b c : ℝ} (habc : a + b + c = 0)
    {u : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (hu : ContDiffAt ℝ 2 u x)
    (hu0 : coordDeriv 0 u x ≠ 0) (μ : ℝ) :
    VectorField.lieBracket ℝ (hirotaLaxPair1 b c u 0) (hirotaLaxPair1 b c u 1) (x, μ) =
      ((-((μ / (coordDeriv 0 u x) ^ 2) * hirotaResidual a b c u x)) • stdBasisVec 0, 0) := by
  have hd : ∀ k, DifferentiableAt ℝ (coordDeriv k u) x := fun k ↦ differentiableAt_coordDeriv k hu
  have hdp : ∀ k, DifferentiableAt ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦ coordDeriv k u p.1) (x, μ) :=
    fun k ↦ (hd k).comp (x, μ) differentiableAt_fst
  have hv : DifferentiableAt ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦
      (1 - p.2 * b) • stdBasisVec (n := 3) 2 -
        (coordDeriv 2 u p.1 / coordDeriv 0 u p.1) • stdBasisVec 0) (x, μ) :=
    (((differentiableAt_const (1 : ℝ)).sub
      (differentiableAt_snd.mul (differentiableAt_const b))).smul_const _).sub
      ((differentiableAt_div_real (hdp 2) (hdp 0) hu0).smul_const _)
  have hw : DifferentiableAt ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦
      (1 + p.2 * c) • stdBasisVec (n := 3) 1 -
        (coordDeriv 1 u p.1 / coordDeriv 0 u p.1) • stdBasisVec 0) (x, μ) :=
    (((differentiableAt_const (1 : ℝ)).add
      (differentiableAt_snd.mul (differentiableAt_const c))).smul_const _).sub
      ((differentiableAt_div_real (hdp 1) (hdp 0) hu0).smul_const _)
  change VectorField.lieBracket ℝ
    (fun p : (Fin 3 → ℝ) × ℝ ↦ ((1 - p.2 * b) • stdBasisVec 2 -
      (coordDeriv 2 u p.1 / coordDeriv 0 u p.1) • stdBasisVec 0, (0 : ℝ)))
    (fun p : (Fin 3 → ℝ) × ℝ ↦ ((1 + p.2 * c) • stdBasisVec 1 -
      (coordDeriv 1 u p.1 / coordDeriv 0 u p.1) • stdBasisVec 0, (0 : ℝ))) (x, μ) = _
  rw [lieBracket_spatial_prod hv hw]
  congr 1
  have hV0 : HasFDerivAt
      (fun y : Fin 3 → ℝ ↦ (1 - μ * b) • stdBasisVec (n := 3) 2 -
        (coordDeriv 2 u y / coordDeriv 0 u y) • stdBasisVec 0)
      (-(fderiv ℝ (fun y ↦ coordDeriv 2 u y / coordDeriv 0 u y) x).smulRight
        (stdBasisVec 0)) x := by
    simpa using (hasFDerivAt_const ((1 - μ * b) • stdBasisVec (n := 3) 2) x).sub
      ((differentiableAt_div_real (hd 2) (hd 0) hu0).hasFDerivAt.smul_const (stdBasisVec 0))
  have hW0 : HasFDerivAt
      (fun y : Fin 3 → ℝ ↦ (1 + μ * c) • stdBasisVec (n := 3) 1 -
        (coordDeriv 1 u y / coordDeriv 0 u y) • stdBasisVec 0)
      (-(fderiv ℝ (fun y ↦ coordDeriv 1 u y / coordDeriv 0 u y) x).smulRight
        (stdBasisVec 0)) x := by
    simpa using (hasFDerivAt_const ((1 + μ * c) • stdBasisVec (n := 3) 1) x).sub
      ((differentiableAt_div_real (hd 1) (hd 0) hu0).hasFDerivAt.smul_const (stdBasisVec 0))
  simp only [VectorField.lieBracket, hV0.fderiv, hW0.fderiv, neg_apply,
    ContinuousLinearMap.smulRight_apply, neg_sub_neg]
  rw [← sub_smul]
  congr 1
  rw [fderiv_eq_sum_coordDeriv, fderiv_eq_sum_coordDeriv, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasisVec_def, Pi.single_apply,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, sub_zero, zero_sub]
  rw [coordDeriv_div 0 (hd 2) (hd 0) hu0, coordDeriv_div 1 (hd 2) (hd 0) hu0,
    coordDeriv_div 0 (hd 1) (hd 0) hu0, coordDeriv_div 2 (hd 1) (hd 0) hu0]
  simp only [← coordDeriv2_def]
  rw [coordDeriv2_comm 1 0 hu (le_refl 2), coordDeriv2_comm 2 0 hu (le_refl 2),
    coordDeriv2_comm 2 1 hu (le_refl 2), hirotaResidual_apply, show a = -(b + c) by linarith]
  field_simp [hu0]
  ring

private theorem e0_mem_hirotaLaxPair1_span_eq_zero {b c r : ℝ} {u : (Fin 3 → ℝ) → ℝ}
    {x : Fin 3 → ℝ} {μ : ℝ} (h1b : 1 - μ * b ≠ 0) (h1c : 1 + μ * c ≠ 0)
    (hmem : (r • stdBasisVec (n := 3) 0, (0 : ℝ)) ∈
      Submodule.span ℝ (Set.range fun i ↦ hirotaLaxPair1 b c u i (x, μ))) : r = 0 := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  rcases hmem with ⟨α, hα⟩
  rw [Fin.sum_univ_two] at hα
  have hc2 := congr_arg (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 2) hα
  have hc1 := congr_arg (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 1) hα
  have hc0 := congr_arg (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 0) hα
  simp only [hirotaLaxPair1_zero, hirotaLaxPair1_one, Prod.smul_mk, Prod.mk_add_mk,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasisVec_def, Pi.single_apply,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, sub_zero, add_zero,
    zero_add] at hc2 hc1 hc0
  rw [(mul_eq_zero.mp hc2).resolve_right h1b, (mul_eq_zero.mp hc1).resolve_right h1c] at hc0
  linarith

private theorem exists_hirota_regular_param (b c : ℝ) :
    ∃ μ : ℝ, μ ≠ 0 ∧ 1 - μ * b ≠ 0 ∧ 1 + μ * c ≠ 0 := by
  let d : ℝ := |b| + |c| + 1
  have hd_pos : 0 < d := by positivity
  refine ⟨1 / d, one_div_ne_zero hd_pos.ne', ?_, ?_⟩
  · have hlt : (1 / d) * b < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one hd_pos]
      linarith [le_abs_self b, abs_nonneg c]
    linarith
  · have hgt : -1 < (1 / d) * c := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hd_pos]
      linarith [neg_abs_le c, abs_nonneg b]
    linarith

/-- On any set `U ⊆ ℝ^3` where `u` is `C^2` with `u_1 ≠ 0` and `a + b + c = 0`, `u` solves the
Hirota equation iff `[L_0(u), L_1(u)]` lies in `span {L_0(u), L_1(u)}` on `U × ℝ`. -/
theorem isHirotaSolutionOn_iff_lieBracket_mem_span {a b c : ℝ} (habc : a + b + c = 0)
    {U : Set (Fin 3 → ℝ)} {u : (Fin 3 → ℝ) → ℝ}
    (hu : ∀ x ∈ U, ContDiffAt ℝ 2 u x) (hu0 : ∀ x ∈ U, coordDeriv 0 u x ≠ 0) :
    IsHirotaSolutionOn a b c U u ↔
      ∀ x ∈ U, ∀ μ : ℝ,
        VectorField.lieBracket ℝ (hirotaLaxPair1 b c u 0) (hirotaLaxPair1 b c u 1) (x, μ) ∈
          Submodule.span ℝ (Set.range fun i ↦ hirotaLaxPair1 b c u i (x, μ)) := by
  constructor
  · intro hsol x hx μ
    rw [lieBracket_hirotaLaxPair1 habc (hu x hx) (hu0 x hx) μ, hsol x hx]
    simp only [mul_zero, neg_zero, zero_smul]
    exact Submodule.zero_mem _
  · intro hbr x hx
    rcases exists_hirota_regular_param b c with ⟨μ, hμ_ne, h1b, h1c⟩
    have hmem := hbr x hx μ
    rw [lieBracket_hirotaLaxPair1 habc (hu x hx) (hu0 x hx) μ] at hmem
    have hr := e0_mem_hirotaLaxPair1_span_eq_zero h1b h1c hmem
    exact (mul_eq_zero.mp (neg_eq_zero.mp hr)).resolve_left
      (div_ne_zero hμ_ne (pow_ne_zero 2 (hu0 x hx)))

/-- Equivalence between the dispersionless Hirota equation on an open set `U` and
`IsLaxSolutionOn` for `hirotaLaxOperator1` away from the spectral poles `1 - λ b = 0` and
`1 + λ c = 0`. -/
theorem isHirotaSolutionOn_iff_isLaxSolutionOn {a b c : ℝ} (habc : a + b + c = 0)
    {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) {u : (Fin 3 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hu0 : ∀ x ∈ U, coordDeriv 0 u x ≠ 0) :
    IsHirotaSolutionOn a b c U u ↔
      IsLaxSolutionOn 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
        (fun i s ↦ hirotaLaxOperator1 b c i s) u
        {p : (Fin 3 → ℝ) × ℝ | p.1 ∈ U ∧ 1 - p.2 * b ≠ 0 ∧ 1 + p.2 * c ≠ 0} := by
  let S : Set ((Fin 3 → ℝ) × ℝ) :=
    {p : (Fin 3 → ℝ) × ℝ | p.1 ∈ U ∧ 1 - p.2 * b ≠ 0 ∧ 1 + p.2 * c ≠ 0}
  have hS_open : IsOpen S := (hU.preimage continuous_fst).inter
    ((isOpen_ne_fun (continuous_const.sub (continuous_snd.mul continuous_const))
      continuous_const).inter
      (isOpen_ne_fun (continuous_const.add (continuous_snd.mul continuous_const))
        continuous_const))
  let coord : Fin 2 → (((Fin 3 → ℝ) × ℝ) →L[ℝ] ℝ)
    | 0 => (coordProj 2).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ)
    | 1 => (coordProj 1).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ)
  let denom : Fin 2 → ((Fin 3 → ℝ) × ℝ) → ℝ
    | 0 => fun p ↦ 1 - p.2 * b
    | 1 => fun p ↦ 1 + p.2 * c
  have hiff := isInvolutiveDistributionOn_of_decomp
    (D := laxDistribution 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
      (fun i s ↦ hirotaLaxOperator1 b c i s) u)
    (X := hirotaLaxPair1 b c u) (coord := coord) (denom := denom) hS_open
    (fun i p hp ↦ by
      have hd : ∀ k, DifferentiableAt ℝ (fun q : (Fin 3 → ℝ) × ℝ ↦ coordDeriv k u q.1) p :=
        fun k ↦ (differentiableAt_coordDeriv k (hu.contDiffAt (hU.mem_nhds hp.1))).comp p
          differentiableAt_fst
      fin_cases i
      · exact ((((differentiableAt_const (1 : ℝ)).sub
          (differentiableAt_snd.mul (differentiableAt_const b))).smul_const _).sub
          ((differentiableAt_div_real (hd 2) (hd 0) (hu0 p.1 hp.1)).smul_const _)).prodMk
          (differentiableAt_const 0)
      · exact ((((differentiableAt_const (1 : ℝ)).add
          (differentiableAt_snd.mul (differentiableAt_const c))).smul_const _).sub
          ((differentiableAt_div_real (hd 1) (hd 0) (hu0 p.1 hp.1)).smul_const _)).prodMk
          (differentiableAt_const 0))
    (fun p _ ↦ by
      rw [TauCeti.distributionModelFiber_eq, laxDistribution_def]
      simp
      rfl)
    (fun i p _ ↦ by
      fin_cases i
      · exact (differentiableAt_const 1).sub (differentiableAt_snd.mul (differentiableAt_const b))
      · exact (differentiableAt_const 1).add
          (differentiableAt_snd.mul (differentiableAt_const c)))
    (fun i p hp ↦ by fin_cases i; exacts [hp.2.1, hp.2.2])
    (fun p hp v hv ↦ by
      rw [Submodule.mem_span_range_iff_exists_fun] at hv
      rcases hv with ⟨α, hα⟩
      rw [Fin.sum_univ_two] at hα ⊢
      have hc2 := congr_arg (fun r : (Fin 3 → ℝ) × ℝ ↦ r.1 2) hα
      have hc1 := congr_arg (fun r : (Fin 3 → ℝ) × ℝ ↦ r.1 1) hα
      simp only [hirotaLaxPair1_zero, hirotaLaxPair1_one, Prod.smul_mk, Prod.mk_add_mk,
        Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasisVec_def, Pi.single_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, sub_zero, add_zero,
        zero_add] at hc2 hc1
      have hα0 : α 0 = v.1 2 / (1 - p.2 * b) := by
        rw [← hc2, mul_div_cancel_right₀ _ hp.2.1]
      have hα1 : α 1 = v.1 1 / (1 + p.2 * c) := by
        rw [← hc1, mul_div_cancel_right₀ _ hp.2.2]
      change v = (v.1 2 / (1 - p.2 * b)) • hirotaLaxPair1 b c u 0 p +
        (v.1 1 / (1 + p.2 * c)) • hirotaLaxPair1 b c u 1 p
      rw [← hα0, ← hα1, hα])
  refine Iff.trans ?_ (isLaxSolutionOn_def 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
    (fun i s ↦ hirotaLaxOperator1 b c i s) u S).symm
  rw [hiff]
  constructor
  · intro hsol i j p hp
    fin_cases i <;> fin_cases j <;> dsimp only
    · simp [VectorField.lieBracket_self]
    · change VectorField.lieBracket ℝ (hirotaLaxPair1 b c u 0) (hirotaLaxPair1 b c u 1) p ∈ _
      rw [← Prod.eta p, lieBracket_hirotaLaxPair1 habc (hu.contDiffAt (hU.mem_nhds hp.1))
        (hu0 p.1 hp.1) p.2, hsol p.1 hp.1]
      simp only [mul_zero, neg_zero, zero_smul]
      exact Submodule.zero_mem _
    · change VectorField.lieBracket ℝ (hirotaLaxPair1 b c u 1) (hirotaLaxPair1 b c u 0) p ∈ _
      rw [VectorField.lieBracket_swap, ← Prod.eta p,
        lieBracket_hirotaLaxPair1 habc (hu.contDiffAt (hU.mem_nhds hp.1))
          (hu0 p.1 hp.1) p.2, hsol p.1 hp.1]
      simp only [mul_zero, neg_zero, zero_smul, Prod.neg_mk, neg_zero]
      exact Submodule.zero_mem _
    · simp [VectorField.lieBracket_self]
  · intro hbr x hx
    rcases exists_hirota_regular_param b c with ⟨μ, hμ_ne, h1b, h1c⟩
    have hmem := hbr 0 1 (x, μ) ⟨hx, h1b, h1c⟩
    rw [lieBracket_hirotaLaxPair1 habc (hu.contDiffAt (hU.mem_nhds hx)) (hu0 x hx) μ] at hmem
    have hr := e0_mem_hirotaLaxPair1_span_eq_zero h1b h1c hmem
    exact (mul_eq_zero.mp (neg_eq_zero.mp hr)).resolve_left
      (div_ne_zero hμ_ne (pow_ne_zero 2 (hu0 x hx)))

end HirotaPair1

/-! ### Polynomial Lax pair, Möbius equivalence, and spectral foliations -/

section HirotaPair2

/-- Polynomial-in-`λ` Lax pair `(L_0, L_1)` for the Hirota equation with spectral values
`(μ₁, μ₂, μ₃)` (`a = μ₂ - μ₃`, `b = μ₃ - μ₁`, `c = μ₁ - μ₂`). -/
noncomputable def hirotaLaxPair2 (μ₁ μ₂ μ₃ : ℝ) (u : (Fin 3 → ℝ) → ℝ) :
    Fin 2 → ((Fin 3 → ℝ) × ℝ) → ((Fin 3 → ℝ) × ℝ)
  | 0 => fun p ↦
      (((p.2 - μ₁) * (coordDeriv 2 u p.1 / coordDeriv 0 u p.1)) • stdBasisVec 0 -
        (p.2 - μ₃) • stdBasisVec 2, 0)
  | 1 => fun p ↦
      (((p.2 - μ₁) * (coordDeriv 1 u p.1 / coordDeriv 0 u p.1)) • stdBasisVec 0 -
        (p.2 - μ₂) • stdBasisVec 1, 0)

theorem hirotaLaxPair2_def (μ₁ μ₂ μ₃ : ℝ) (u : (Fin 3 → ℝ) → ℝ) :
    hirotaLaxPair2 μ₁ μ₂ μ₃ u = fun i p ↦
      if i = 0 then
        (((p.2 - μ₁) * (coordDeriv 2 u p.1 / coordDeriv 0 u p.1)) • stdBasisVec 0 -
          (p.2 - μ₃) • stdBasisVec 2, 0)
      else
        (((p.2 - μ₁) * (coordDeriv 1 u p.1 / coordDeriv 0 u p.1)) • stdBasisVec 0 -
          (p.2 - μ₂) • stdBasisVec 1, 0) := by
  ext i p : 2
  fin_cases i <;> rfl

@[simp]
theorem hirotaLaxPair2_zero (μ₁ μ₂ μ₃ : ℝ) (u : (Fin 3 → ℝ) → ℝ) (p : (Fin 3 → ℝ) × ℝ) :
    hirotaLaxPair2 μ₁ μ₂ μ₃ u 0 p =
      (((p.2 - μ₁) * (coordDeriv 2 u p.1 / coordDeriv 0 u p.1)) • stdBasisVec 0 -
        (p.2 - μ₃) • stdBasisVec 2, 0) := by
  rfl

@[simp]
theorem hirotaLaxPair2_one (μ₁ μ₂ μ₃ : ℝ) (u : (Fin 3 → ℝ) → ℝ) (p : (Fin 3 → ℝ) × ℝ) :
    hirotaLaxPair2 μ₁ μ₂ μ₃ u 1 p =
      (((p.2 - μ₁) * (coordDeriv 1 u p.1 / coordDeriv 0 u p.1)) • stdBasisVec 0 -
        (p.2 - μ₂) • stdBasisVec 1, 0) := by
  rfl

@[simp]
theorem hirotaLaxPair2_snd (μ₁ μ₂ μ₃ : ℝ) (u : (Fin 3 → ℝ) → ℝ) (i : Fin 2)
    (p : (Fin 3 → ℝ) × ℝ) :
    (hirotaLaxPair2 μ₁ μ₂ μ₃ u i p).2 = 0 := by
  fin_cases i <;> rfl

/-- Bundle-section Lax operator lifting `hirotaLaxPair2` to sections on `B = (Fin 3 → ℝ) × ℝ`. -/
noncomputable def hirotaLaxOperator2 (μ₁ μ₂ μ₃ : ℝ) (i : Fin 2)
    (s : ((Fin 3 → ℝ) × ℝ) → ℝ) :
    ∀ p : (Fin 3 → ℝ) × ℝ, TangentSpace 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) p :=
  fun p ↦ hirotaLaxPair2 μ₁ μ₂ μ₃ (fun y ↦ s (y, p.2)) i p

theorem hirotaLaxOperator2_def (μ₁ μ₂ μ₃ : ℝ) (i : Fin 2) (s : ((Fin 3 → ℝ) × ℝ) → ℝ) :
    hirotaLaxOperator2 μ₁ μ₂ μ₃ i s =
      fun p ↦ hirotaLaxPair2 μ₁ μ₂ μ₃ (fun y ↦ s (y, p.2)) i p := by
  rfl

@[simp]
theorem hirotaLaxOperator2_apply (μ₁ μ₂ μ₃ : ℝ) (i : Fin 2) (s : ((Fin 3 → ℝ) × ℝ) → ℝ)
    (p : (Fin 3 → ℝ) × ℝ) :
    hirotaLaxOperator2 μ₁ μ₂ μ₃ i s p =
      hirotaLaxPair2 μ₁ μ₂ μ₃ (fun y ↦ s (y, p.2)) i p := by
  rfl

@[simp]
theorem hirotaLaxOperator2_pullback (μ₁ μ₂ μ₃ : ℝ) (i : Fin 2) (u : (Fin 3 → ℝ) → ℝ) :
    hirotaLaxOperator2 μ₁ μ₂ μ₃ i (pullbackBundleSection Prod.fst u) =
      hirotaLaxPair2 μ₁ μ₂ μ₃ u i := by
  funext p
  simp only [hirotaLaxOperator2, pullbackBundleSection_apply]
  rfl

/-- Each generator of `hirotaLaxOperator2` is a local differential operator on bundle sections. -/
theorem isLocalLaxOperator_hirotaLaxOperator2 (μ₁ μ₂ μ₃ : ℝ) (i : Fin 2) :
    IsLocalLaxOperator (IB := 𝓘(ℝ, (Fin 3 → ℝ) × ℝ)) (hirotaLaxOperator2 μ₁ μ₂ μ₃ i) := by
  rw [isLocalLaxOperator_def]
  intro s₁ s₂ p hs
  have hslice : (fun y ↦ s₁ (y, p.2)) =ᶠ[𝓝 p.1] (fun y ↦ s₂ (y, p.2)) :=
    (Continuous.continuousAt
      (by fun_prop : Continuous fun y : Fin 3 → ℝ ↦ (y, p.2))).eventually hs
  fin_cases i
  · dsimp only
    simp only [Fin.zero_eta, hirotaLaxOperator2_apply, hirotaLaxPair2_zero,
      coordDeriv_congr_nhds 0 hslice, coordDeriv_congr_nhds 2 hslice]
    rfl
  · dsimp only
    simp only [Fin.mk_one, hirotaLaxOperator2_apply, hirotaLaxPair2_one,
      coordDeriv_congr_nhds 0 hslice, coordDeriv_congr_nhds 1 hslice]
    rfl

/-- Exact Lie bracket formula for `hirotaLaxPair2`, valid for all `μ : ℝ` including `μ = μ₁`. -/
theorem lieBracket_hirotaLaxPair2 (μ₁ μ₂ μ₃ : ℝ) {u : (Fin 3 → ℝ) → ℝ}
    {x : Fin 3 → ℝ} (hu : ContDiffAt ℝ 2 u x) (hu0 : coordDeriv 0 u x ≠ 0) (μ : ℝ) :
    VectorField.lieBracket ℝ (hirotaLaxPair2 μ₁ μ₂ μ₃ u 0)
        (hirotaLaxPair2 μ₁ μ₂ μ₃ u 1) (x, μ) =
      ((-(((μ - μ₁) / (coordDeriv 0 u x) ^ 2) *
        hirotaResidual (μ₂ - μ₃) (μ₃ - μ₁) (μ₁ - μ₂) u x)) • stdBasisVec 0, 0) := by
  have hd : ∀ k, DifferentiableAt ℝ (coordDeriv k u) x := fun k ↦ differentiableAt_coordDeriv k hu
  have hdp : ∀ k, DifferentiableAt ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦ coordDeriv k u p.1) (x, μ) :=
    fun k ↦ (hd k).comp (x, μ) differentiableAt_fst
  have hv : DifferentiableAt ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦
      ((p.2 - μ₁) * (coordDeriv 2 u p.1 / coordDeriv 0 u p.1)) • stdBasisVec (n := 3) 0 -
        (p.2 - μ₃) • stdBasisVec 2) (x, μ) :=
    (((differentiableAt_snd.sub (differentiableAt_const μ₁)).mul
      (differentiableAt_div_real (hdp 2) (hdp 0) hu0)).smul_const _).sub
      ((differentiableAt_snd.sub (differentiableAt_const μ₃)).smul_const _)
  have hw : DifferentiableAt ℝ (fun p : (Fin 3 → ℝ) × ℝ ↦
      ((p.2 - μ₁) * (coordDeriv 1 u p.1 / coordDeriv 0 u p.1)) • stdBasisVec (n := 3) 0 -
        (p.2 - μ₂) • stdBasisVec 1) (x, μ) :=
    (((differentiableAt_snd.sub (differentiableAt_const μ₁)).mul
      (differentiableAt_div_real (hdp 1) (hdp 0) hu0)).smul_const _).sub
      ((differentiableAt_snd.sub (differentiableAt_const μ₂)).smul_const _)
  change VectorField.lieBracket ℝ
    (fun p : (Fin 3 → ℝ) × ℝ ↦
      (((p.2 - μ₁) * (coordDeriv 2 u p.1 / coordDeriv 0 u p.1)) • stdBasisVec 0 -
        (p.2 - μ₃) • stdBasisVec 2, (0 : ℝ)))
    (fun p : (Fin 3 → ℝ) × ℝ ↦
      (((p.2 - μ₁) * (coordDeriv 1 u p.1 / coordDeriv 0 u p.1)) • stdBasisVec 0 -
        (p.2 - μ₂) • stdBasisVec 1, (0 : ℝ))) (x, μ) = _
  rw [lieBracket_spatial_prod hv hw]
  congr 1
  have hV0 : HasFDerivAt
      (fun y : Fin 3 → ℝ ↦
        ((μ - μ₁) * (coordDeriv 2 u y / coordDeriv 0 u y)) • stdBasisVec (n := 3) 0 -
          (μ - μ₃) • stdBasisVec 2)
      ((fderiv ℝ (fun y ↦ (μ - μ₁) * (coordDeriv 2 u y / coordDeriv 0 u y)) x).smulRight
        (stdBasisVec 0)) x := by
    simpa using (((differentiableAt_div_real (hd 2) (hd 0) hu0).const_mul
      (μ - μ₁)).hasFDerivAt.smul_const (stdBasisVec 0)).sub
      (hasFDerivAt_const ((μ - μ₃) • stdBasisVec (n := 3) 2) x)
  have hW0 : HasFDerivAt
      (fun y : Fin 3 → ℝ ↦
        ((μ - μ₁) * (coordDeriv 1 u y / coordDeriv 0 u y)) • stdBasisVec (n := 3) 0 -
          (μ - μ₂) • stdBasisVec 1)
      ((fderiv ℝ (fun y ↦ (μ - μ₁) * (coordDeriv 1 u y / coordDeriv 0 u y)) x).smulRight
        (stdBasisVec 0)) x := by
    simpa using (((differentiableAt_div_real (hd 1) (hd 0) hu0).const_mul
      (μ - μ₁)).hasFDerivAt.smul_const (stdBasisVec 0)).sub
      (hasFDerivAt_const ((μ - μ₂) • stdBasisVec (n := 3) 1) x)
  simp only [VectorField.lieBracket, hV0.fderiv, hW0.fderiv, ContinuousLinearMap.smulRight_apply]
  rw [← sub_smul]
  congr 1
  rw [fderiv_eq_sum_coordDeriv, fderiv_eq_sum_coordDeriv, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasisVec_def, Pi.single_apply,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, sub_zero, zero_sub]
  rw [coordDeriv_const_mul 0 (μ - μ₁) (differentiableAt_div_real (hd 1) (hd 0) hu0),
    coordDeriv_const_mul 2 (μ - μ₁) (differentiableAt_div_real (hd 1) (hd 0) hu0),
    coordDeriv_const_mul 0 (μ - μ₁) (differentiableAt_div_real (hd 2) (hd 0) hu0),
    coordDeriv_const_mul 1 (μ - μ₁) (differentiableAt_div_real (hd 2) (hd 0) hu0),
    coordDeriv_div 0 (hd 1) (hd 0) hu0, coordDeriv_div 2 (hd 1) (hd 0) hu0,
    coordDeriv_div 0 (hd 2) (hd 0) hu0, coordDeriv_div 1 (hd 2) (hd 0) hu0]
  simp only [← coordDeriv2_def]
  rw [coordDeriv2_comm 1 0 hu (le_refl 2), coordDeriv2_comm 2 0 hu (le_refl 2),
    coordDeriv2_comm 2 1 hu (le_refl 2), hirotaResidual_apply]
  field_simp [hu0]
  ring

private theorem e0_mem_hirotaLaxPair2_span_eq_zero {μ₁ μ₂ μ₃ r : ℝ} {u : (Fin 3 → ℝ) → ℝ}
    {x : Fin 3 → ℝ} {μ : ℝ} (hμ2 : μ ≠ μ₂) (hμ3 : μ ≠ μ₃)
    (hmem : (r • stdBasisVec (n := 3) 0, (0 : ℝ)) ∈
      Submodule.span ℝ (Set.range fun i ↦ hirotaLaxPair2 μ₁ μ₂ μ₃ u i (x, μ))) : r = 0 := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  rcases hmem with ⟨α, hα⟩
  rw [Fin.sum_univ_two] at hα
  have hc2 := congr_arg (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 2) hα
  have hc1 := congr_arg (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 1) hα
  have hc0 := congr_arg (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 0) hα
  simp only [hirotaLaxPair2_zero, hirotaLaxPair2_one, Prod.smul_mk, Prod.mk_add_mk,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasisVec_def, Pi.single_apply,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, sub_zero, add_zero,
    zero_add] at hc2 hc1 hc0
  have hsub3 : -(μ - μ₃) ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr hμ3)
  have hsub2 : -(μ - μ₂) ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr hμ2)
  have hα0 : α 0 = 0 := by
    have hmul : α 0 * -(μ - μ₃) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right hsub3
  have hα1 : α 1 = 0 := by
    have hmul : α 1 * -(μ - μ₂) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right hsub2
  rw [hα0, hα1] at hc0
  linarith

/-- Equivalence between the dispersionless Hirota equation with parameters
`(μ₂ - μ₃, μ₃ - μ₁, μ₁ - μ₂)` on an open set `U` and `IsLaxSolutionOn` for
`hirotaLaxOperator2` away from the spectral values `μ₂` and `μ₃`. -/
theorem isHirotaSolutionOn_iff_isLaxSolutionOn_pair2 (μ₁ μ₂ μ₃ : ℝ)
    {U : Set (Fin 3 → ℝ)} (hU : IsOpen U) {u : (Fin 3 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hu0 : ∀ x ∈ U, coordDeriv 0 u x ≠ 0) :
    IsHirotaSolutionOn (μ₂ - μ₃) (μ₃ - μ₁) (μ₁ - μ₂) U u ↔
      IsLaxSolutionOn 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
        (fun i s ↦ hirotaLaxOperator2 μ₁ μ₂ μ₃ i s) u
        {p : (Fin 3 → ℝ) × ℝ | p.1 ∈ U ∧ p.2 ≠ μ₂ ∧ p.2 ≠ μ₃} := by
  let S : Set ((Fin 3 → ℝ) × ℝ) := {p : (Fin 3 → ℝ) × ℝ | p.1 ∈ U ∧ p.2 ≠ μ₂ ∧ p.2 ≠ μ₃}
  have hS_open : IsOpen S := (hU.preimage continuous_fst).inter
    ((isOpen_ne_fun continuous_snd continuous_const).inter
      (isOpen_ne_fun continuous_snd continuous_const))
  let coord : Fin 2 → (((Fin 3 → ℝ) × ℝ) →L[ℝ] ℝ)
    | 0 => (coordProj 2).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ)
    | 1 => (coordProj 1).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ)
  let denom : Fin 2 → ((Fin 3 → ℝ) × ℝ) → ℝ
    | 0 => fun p ↦ -(p.2 - μ₃)
    | 1 => fun p ↦ -(p.2 - μ₂)
  have hiff := isInvolutiveDistributionOn_of_decomp
    (D := laxDistribution 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
      (fun i s ↦ hirotaLaxOperator2 μ₁ μ₂ μ₃ i s) u)
    (X := hirotaLaxPair2 μ₁ μ₂ μ₃ u) (coord := coord) (denom := denom) hS_open
    (fun i p hp ↦ by
      have hd : ∀ k, DifferentiableAt ℝ (fun q : (Fin 3 → ℝ) × ℝ ↦ coordDeriv k u q.1) p :=
        fun k ↦ (differentiableAt_coordDeriv k (hu.contDiffAt (hU.mem_nhds hp.1))).comp p
          differentiableAt_fst
      fin_cases i
      · exact (((differentiableAt_snd.sub (differentiableAt_const μ₁)).mul
          (differentiableAt_div_real (hd 2) (hd 0) (hu0 p.1 hp.1))).smul_const _ |>.sub
          ((differentiableAt_snd.sub (differentiableAt_const μ₃)).smul_const _)).prodMk
          (differentiableAt_const 0)
      · exact (((differentiableAt_snd.sub (differentiableAt_const μ₁)).mul
          (differentiableAt_div_real (hd 1) (hd 0) (hu0 p.1 hp.1))).smul_const _ |>.sub
          ((differentiableAt_snd.sub (differentiableAt_const μ₂)).smul_const _)).prodMk
          (differentiableAt_const 0))
    (fun p _ ↦ by
      rw [TauCeti.distributionModelFiber_eq, laxDistribution_def]
      simp
      rfl)
    (fun i p _ ↦ by
      fin_cases i
      · exact (differentiableAt_snd.sub (differentiableAt_const μ₃)).neg
      · exact (differentiableAt_snd.sub (differentiableAt_const μ₂)).neg)
    (fun i p hp ↦ by
      fin_cases i
      · exact neg_ne_zero.mpr (sub_ne_zero.mpr hp.2.2)
      · exact neg_ne_zero.mpr (sub_ne_zero.mpr hp.2.1))
    (fun p hp v hv ↦ by
      rw [Submodule.mem_span_range_iff_exists_fun] at hv
      rcases hv with ⟨α, hα⟩
      rw [Fin.sum_univ_two] at hα ⊢
      have hc2 := congr_arg (fun r : (Fin 3 → ℝ) × ℝ ↦ r.1 2) hα
      have hc1 := congr_arg (fun r : (Fin 3 → ℝ) × ℝ ↦ r.1 1) hα
      simp only [hirotaLaxPair2_zero, hirotaLaxPair2_one, Prod.smul_mk, Prod.mk_add_mk,
        Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasisVec_def, Pi.single_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, sub_zero, add_zero,
        zero_add] at hc2 hc1
      have hsub3 : -(p.2 - μ₃) ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr hp.2.2)
      have hsub2 : -(p.2 - μ₂) ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr hp.2.1)
      have hα0 : α 0 = v.1 2 / -(p.2 - μ₃) := by
        have hmul : α 0 * -(p.2 - μ₃) = v.1 2 := by linarith
        rw [← hmul, mul_div_cancel_right₀ _ hsub3]
      have hα1 : α 1 = v.1 1 / -(p.2 - μ₂) := by
        have hmul : α 1 * -(p.2 - μ₂) = v.1 1 := by linarith
        rw [← hmul, mul_div_cancel_right₀ _ hsub2]
      change v = (v.1 2 / -(p.2 - μ₃)) • hirotaLaxPair2 μ₁ μ₂ μ₃ u 0 p +
        (v.1 1 / -(p.2 - μ₂)) • hirotaLaxPair2 μ₁ μ₂ μ₃ u 1 p
      rw [← hα0, ← hα1, hα])
  refine Iff.trans ?_ (isLaxSolutionOn_def 𝓘(ℝ, (Fin 3 → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
    (fun i s ↦ hirotaLaxOperator2 μ₁ μ₂ μ₃ i s) u S).symm
  rw [hiff]
  constructor
  · intro hsol i j p hp
    fin_cases i <;> fin_cases j <;> dsimp only
    · simp [VectorField.lieBracket_self]
    · change VectorField.lieBracket ℝ
        (hirotaLaxPair2 μ₁ μ₂ μ₃ u 0) (hirotaLaxPair2 μ₁ μ₂ μ₃ u 1) p ∈ _
      rw [← Prod.eta p, lieBracket_hirotaLaxPair2 μ₁ μ₂ μ₃ (hu.contDiffAt (hU.mem_nhds hp.1))
        (hu0 p.1 hp.1) p.2, hsol p.1 hp.1]
      simp only [mul_zero, neg_zero, zero_smul]
      exact Submodule.zero_mem _
    · change VectorField.lieBracket ℝ
        (hirotaLaxPair2 μ₁ μ₂ μ₃ u 1) (hirotaLaxPair2 μ₁ μ₂ μ₃ u 0) p ∈ _
      rw [VectorField.lieBracket_swap, ← Prod.eta p,
        lieBracket_hirotaLaxPair2 μ₁ μ₂ μ₃ (hu.contDiffAt (hU.mem_nhds hp.1))
          (hu0 p.1 hp.1) p.2, hsol p.1 hp.1]
      simp only [mul_zero, neg_zero, zero_smul, Prod.neg_mk, neg_zero]
      exact Submodule.zero_mem _
    · simp [VectorField.lieBracket_self]
  · intro hbr x hx
    let μ : ℝ := |μ₁| + |μ₂| + |μ₃| + 1
    have hμ1 : μ - μ₁ ≠ 0 := by
      have : 0 < μ - μ₁ := by linarith [le_abs_self μ₁, abs_nonneg μ₂, abs_nonneg μ₃]
      exact this.ne'
    have hμ2 : μ ≠ μ₂ := by
      intro heq
      linarith [le_abs_self μ₂, abs_nonneg μ₁, abs_nonneg μ₃]
    have hμ3 : μ ≠ μ₃ := by
      intro heq
      linarith [le_abs_self μ₃, abs_nonneg μ₁, abs_nonneg μ₂]
    have hmem := hbr 0 1 (x, μ) ⟨hx, hμ2, hμ3⟩
    rw [lieBracket_hirotaLaxPair2 μ₁ μ₂ μ₃ (hu.contDiffAt (hU.mem_nhds hx)) (hu0 x hx) μ]
      at hmem
    have hr := e0_mem_hirotaLaxPair2_span_eq_zero hμ2 hμ3 hmem
    exact (mul_eq_zero.mp (neg_eq_zero.mp hr)).resolve_left
      (div_ne_zero hμ1 (pow_ne_zero 2 (hu0 x hx)))

/-- Repaired Möbius transformation `μ' = 1 / (λ - μ₁)` (`λ ≠ μ₁`) relating `hirotaLaxPair1` (with
`b = μ₃ - μ₁`, `c = μ₁ - μ₂`) and `hirotaLaxPair2`: each generator is rescaled by `-(λ - μ₁)`. -/
theorem hirotaLaxPair2_eq_smul (μ₁ μ₂ μ₃ : ℝ) (u : (Fin 3 → ℝ) → ℝ) (i : Fin 2)
    (x : Fin 3 → ℝ) {μ : ℝ} (hμ : μ ≠ μ₁) :
    hirotaLaxPair2 μ₁ μ₂ μ₃ u i (x, μ) =
      -(μ - μ₁) • hirotaLaxPair1 (μ₃ - μ₁) (μ₁ - μ₂) u i (x, 1 / (μ - μ₁)) := by
  have hsub : μ - μ₁ ≠ 0 := sub_ne_zero.mpr hμ
  fin_cases i
  · ext j : 2
    · simp only [Fin.zero_eta, hirotaLaxPair2_zero, hirotaLaxPair1_zero, Prod.smul_mk,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [hsub]
      ring
    · simp [hirotaLaxPair2_zero, hirotaLaxPair1_zero]
  · ext j : 2
    · simp only [Fin.mk_one, hirotaLaxPair2_one, hirotaLaxPair1_one, Prod.smul_mk,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [hsub]
      ring
    · simp [hirotaLaxPair2_one, hirotaLaxPair1_one]

/-- Under the repaired Möbius map `μ' = 1 / (λ - μ₁)` (`λ ≠ μ₁`), the Lax distributions spanned by
`hirotaLaxPair2` at `(x, λ)` and `hirotaLaxPair1` at `(x, 1 / (λ - μ₁))` coincide. -/
theorem hirotaLaxPair2_span_eq (μ₁ μ₂ μ₃ : ℝ) (u : (Fin 3 → ℝ) → ℝ)
    (x : Fin 3 → ℝ) {μ : ℝ} (hμ : μ ≠ μ₁) :
    Submodule.span ℝ (Set.range fun i ↦ hirotaLaxPair2 μ₁ μ₂ μ₃ u i (x, μ)) =
      Submodule.span ℝ
        (Set.range fun i ↦ hirotaLaxPair1 (μ₃ - μ₁) (μ₁ - μ₂) u i (x, 1 / (μ - μ₁))) := by
  have hsub : -(μ - μ₁) ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr hμ)
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [hirotaLaxPair2_eq_smul μ₁ μ₂ μ₃ u i x hμ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [show hirotaLaxPair1 (μ₃ - μ₁) (μ₁ - μ₂) u i (x, 1 / (μ - μ₁)) =
        (-(μ - μ₁))⁻¹ • hirotaLaxPair2 μ₁ μ₂ μ₃ u i (x, μ) by
      rw [hirotaLaxPair2_eq_smul μ₁ μ₂ μ₃ u i x hμ, inv_smul_smul₀ hsub]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Counterexample to the printed Möbius sign `λ ↦ 1 / (λ₁ - λ)`: at `(λ₁, λ₂, λ₃) = (0, -1, 1)`
(`a = -2`, `b = 1`, `c = 1`, all nonzero with `a + b + c = 0`), the smooth Hirota solution
`u(x) = x 0 + x 1 + x 2` has `u_i = 1 ≠ 0` everywhere, yet at `λ = 2` the span of `hirotaLaxPair1`
at `1 / (λ₁ - λ)` does not equal the span of `hirotaLaxPair2` at `λ`. -/
theorem printed_moebius_span_ne :
    let u : (Fin 3 → ℝ) → ℝ := fun x ↦ x 0 + x 1 + x 2
    ContDiff ℝ ∞ u ∧
      (∀ x : Fin 3 → ℝ, ∀ i : Fin 3, coordDeriv i u x = 1) ∧
      IsHirotaSolutionOn (-1 - 1) (1 - 0) (0 - (-1)) Set.univ u ∧
      ∀ x : Fin 3 → ℝ,
        Submodule.span ℝ
            (Set.range fun i ↦ hirotaLaxPair1 (1 - 0) (0 - (-1)) u i (x, 1 / (0 - 2))) ≠
          Submodule.span ℝ (Set.range fun i ↦ hirotaLaxPair2 0 (-1) 1 u i (x, 2)) := by
  intro u
  have hderiv : ∀ x : Fin 3 → ℝ, ∀ i : Fin 3, coordDeriv i u x = 1 := fun x i ↦ by
    have hfd : HasFDerivAt u ((coordProj 0 + coordProj 1) + coordProj 2) x :=
      ((coordProj 0).hasFDerivAt.add (coordProj 1).hasFDerivAt).add (coordProj 2).hasFDerivAt
    rw [coordDeriv_of_hasFDerivAt i hfd]
    fin_cases i <;> simp [stdBasisVec_def]
  refine ⟨by fun_prop, hderiv, fun x _ ↦ ?_, fun x hspan ↦ ?_⟩
  · have h2 : ∀ i j : Fin 3, coordDeriv2 i j u x = 0 := fun i j ↦ by
      rw [coordDeriv2_def,
        show coordDeriv i u = fun _ ↦ (1 : ℝ) from funext fun y ↦ hderiv y i, coordDeriv_const]
    simp [hirotaResidual_apply, h2]
  · have hmem : hirotaLaxPair2 0 (-1) 1 u 0 (x, 2) ∈
        Submodule.span ℝ
          (Set.range fun i ↦ hirotaLaxPair1 (1 - 0) (0 - (-1)) u i (x, 1 / (0 - 2))) := by
      rw [hspan]
      exact Submodule.subset_span ⟨0, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    rcases hmem with ⟨α, hα⟩
    rw [Fin.sum_univ_two] at hα
    have hc0 := congr_arg (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 0) hα
    have hc1 := congr_arg (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 1) hα
    have hc2 := congr_arg (fun q : (Fin 3 → ℝ) × ℝ ↦ q.1 2) hα
    simp only [hirotaLaxPair1_zero, hirotaLaxPair1_one, hirotaLaxPair2_zero,
      hderiv x 0, hderiv x 1, hderiv x 2, Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasisVec_def, Pi.single_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] at hc0 hc1 hc2
    norm_num at hc0 hc1 hc2
    linarith

/-- Foliation tangency of `hirotaLaxPair2` at the three spectral values `λ = μ_k`: when
`μ₁, μ₂, μ₃` are pairwise distinct and `u_i(x) ≠ 0` for all `i`, the spatial span of `{L_0, L_1}`
at `(x, (![μ₁, μ₂, μ₃]) k)` equals `ker(dx^k) = {v : Fin 3 → ℝ | v k = 0}`. -/
theorem hirotaLaxPair2_span_at_spectral {μ₁ μ₂ μ₃ : ℝ}
    (h12 : μ₁ ≠ μ₂) (h13 : μ₁ ≠ μ₃) (h23 : μ₂ ≠ μ₃)
    {u : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (hu : ∀ i : Fin 3, coordDeriv i u x ≠ 0) (k : Fin 3) :
    Submodule.span ℝ
      (Set.range fun i ↦ (hirotaLaxPair2 μ₁ μ₂ μ₃ u i (x, (![μ₁, μ₂, μ₃]) k)).1) =
      LinearMap.ker (LinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) k) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases k <;> fin_cases i <;>
      simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, LinearMap.mem_ker,
        hirotaLaxPair2_zero, hirotaLaxPair2_one, stdBasisVec_def]
  · intro v hv
    rw [LinearMap.mem_ker, LinearMap.proj_apply] at hv
    rw [Submodule.mem_span_range_iff_exists_fun]
    have h21' : μ₂ - μ₁ ≠ 0 := sub_ne_zero.mpr h12.symm
    have h31' : μ₃ - μ₁ ≠ 0 := sub_ne_zero.mpr h13.symm
    have h23' : μ₂ - μ₃ ≠ 0 := sub_ne_zero.mpr h23
    have h32' : μ₃ - μ₂ ≠ 0 := sub_ne_zero.mpr h23.symm
    have h12' : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr h12
    have h13' : μ₁ - μ₃ ≠ 0 := sub_ne_zero.mpr h13
    let q2 : ℝ := coordDeriv 2 u x / coordDeriv 0 u x
    let q1 : ℝ := coordDeriv 1 u x / coordDeriv 0 u x
    have hq1 : q1 ≠ 0 := div_ne_zero (hu 1) (hu 0)
    have hq2 : q2 ≠ 0 := div_ne_zero (hu 2) (hu 0)
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue] at hv ⊢
      refine ⟨![-(v 2 / (μ₁ - μ₃)), -(v 1 / (μ₁ - μ₂))], ?_⟩
      rw [Fin.sum_univ_two]
      ext j
      fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          Matrix.cons_val_zero, Matrix.cons_val_one, hirotaLaxPair2_zero, hirotaLaxPair2_one,
          Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasisVec_def,
          Pi.single_apply, ↓reduceIte]
      · linarith
      · field_simp [h12']
        ring
      · field_simp [h13']
        ring
    · simp only [Fin.mk_one, Fin.isValue] at hv ⊢
      let c0 : ℝ := -(v 2 / (μ₂ - μ₃))
      refine ⟨![c0, (v 0 - c0 * (μ₂ - μ₁) * q2) / ((μ₂ - μ₁) * q1)], ?_⟩
      rw [Fin.sum_univ_two]
      ext j
      fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          Matrix.cons_val_zero, Matrix.cons_val_one, hirotaLaxPair2_zero, hirotaLaxPair2_one,
          Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasisVec_def,
          Pi.single_apply, ↓reduceIte]
      · change c0 * ((μ₂ - μ₁) * q2 * 1 - (μ₂ - μ₃) * 0) +
          (v 0 - c0 * (μ₂ - μ₁) * q2) / ((μ₂ - μ₁) * q1) *
            ((μ₂ - μ₁) * q1 * 1 - (μ₂ - μ₂) * 0) = v 0
        field_simp [h21', hq1]
        ring
      · linarith
      · dsimp only [c0]
        field_simp [h23']
        ring
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] at hv ⊢
      let c1 : ℝ := -(v 1 / (μ₃ - μ₂))
      refine ⟨![(v 0 - c1 * (μ₃ - μ₁) * q1) / ((μ₃ - μ₁) * q2), c1], ?_⟩
      rw [Fin.sum_univ_two]
      ext j
      fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          Matrix.cons_val_zero, Matrix.cons_val_one, hirotaLaxPair2_zero, hirotaLaxPair2_one,
          Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasisVec_def,
          Pi.single_apply, ↓reduceIte]
      · change (v 0 - c1 * (μ₃ - μ₁) * q1) / ((μ₃ - μ₁) * q2) *
          ((μ₃ - μ₁) * q2 * 1 - (μ₃ - μ₃) * 0) +
          c1 * ((μ₃ - μ₁) * q1 * 1 - (μ₃ - μ₂) * 0) = v 0
        field_simp [h31', hq2]
        ring
      · dsimp only [c1]
        field_simp [h32']
        ring
      · linarith

end HirotaPair2

end Papers.arxiv_2212_11013
