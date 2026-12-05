/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jemal Rogava, Mikheil Tsiklauri, Zurab
   Vashakidze, "On stability and convergence of a three-layer semi-discrete scheme for an
   abstract analogue of the Ball integro-differential equation", arXiv:2201.12345 (v1),
   https://arxiv.org/abs/2201.12345, DOI: https://doi.org/10.1016/j.jmaa.2022.126664. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.BivariateChebyshev
public import Papers.arxiv_2201_12345.Defs

/-!
# High-Order A Priori Estimates for the Linear Three-Layer Difference Scheme

Operator-theoretic functional-calculus representation and sharp fractional-power *a priori*
estimates for the linear three-layer semi-discrete evolution scheme in Rogava, Tsiklauri, and
Vashakidze (`arXiv:2201.12345v1`,
`Rogava_Tsiklauri_Vashakidze_-_Article_Ball_Eq._2022-Updt.tex`,
Sections 3–4), proved under standard Lean axioms.

## Main declarations

* **Scheme:** `IsLinearThreeLayerSolution`, `isLinearThreeLayerSolution_def`,
  `IsLinearThreeLayerSolution.{mem_domain_B, step_eq, mk_of_mem_domain_B}`.
* **Functional-calculus operators & Chebyshev formulas:** `linearSchemeOpL`, `linearSchemeOpL_def`,
  `linearSchemeOpS`, `linearSchemeOpS_def`, `isSelfAdjoint_linearSchemeOpL`,
  `isSelfAdjoint_linearSchemeOpS`, `commute_linearSchemeOpL_linearSchemeOpS`, `linearSchemeOpS_eq`,
  `linearSchemeOpL_sub_linearSchemeOpS_sub_one`, `linearSchemeOpL_eq_smul_posInv_mul_one_sub`,
  `linearSchemeOpL_mem_domain`, `one_sub_linearSchemeOpS_apply_eq_smul_apply_linearSchemeOpL`,
  `one_eq_half_linearSchemeOpL_add_one_sub_linearSchemeOpS`,
  `IsLinearThreeLayerSolution.{step_rec_eq, eq_bivariateU_rec, eq_bivariateU_sub_init,
  forwardDiff_eq_bivariateU}`, `bivariateU_linearSchemeOpL_mem_posRpow_domain`,
  `posRpow_bivariateU_linearSchemeOpL_apply`, `bivariateU_linearSchemeOp_mem_posRpow_domain`,
  `posRpow_bivariateU_apply`.
* **Spectral & norm bounds:** `spectrum_linearSchemeOpL_subset`, `spectrum_linearSchemeOpS_subset`,
  `norm_linearSchemeOpL_le`, `norm_bivariateU_mul_one_sub_linearSchemeOpS_le`,
  `norm_bivariateU_mul_one_sub_linearSchemeOpS_le_one_of_nonneg`,
  `norm_bivariateU_sub_linearSchemeOpS_mul_prev_le`, `norm_bivariateU_sub_prev_le`.
* **A priori estimates:** `forwardDiff_mem_posRpow_sub_one`,
  `IsLinearThreeLayerSolution.{mem_posRpow_domain, forwardDiff_mem_posRpow_domain}`,
  `linear_scheme_apriori_posRpow`, `linear_scheme_apriori_posRpow_le`,
  `linear_scheme_apriori_posRpow_half`, `linear_scheme_apriori_posRpow_of_nonneg`,
  `linear_scheme_apriori_posRpow_forwardDiff`, `linear_scheme_apriori_posRpow_forwardDiff_le`,
  `linear_scheme_apriori_posRpow_forwardDiff_of_nonneg`, `linear_scheme_apriori_forwardDiff`,
  `linear_scheme_apriori_forwardDiff_le`, `linear_scheme_apriori_forwardDiff_of_nonneg`.
* **Counterexamples & sharpness on `ℓ²(ℕ, ℝ)`:** `linear_scheme_literal_posRpow_counterexample`,
  `linear_scheme_literal_forwardDiff_counterexample`,
  `linear_scheme_posRpow_constant_sharp_on_natSqShiftDiag`,
  `linear_scheme_forwardDiff_constant_sharp_on_natSqShiftDiag`.

## Source correspondence

* Section 3 (`sec:section3`, `CH1`–`CH17`): scalar bivariate Chebyshev bounds imported from
  `PaperLib.Analysis.OrthogonalPolynomials.BivariateChebyshev` and lifted to `H →L[ℝ] H`.
* Section 4 (`sec:section4`, `uklin`, `eq:three-layer_equation`, `rek`, `uk+1`, `uk.1`,
  `E3.1`–`E3.4`, `ELS`, `u15.1`, `u17`–`u20`, `u30`–`u32`, `lemma4.1`, `u1`, `u2`, `remark4.2`,
  `remark4.3`, `remark4.4`, `u2.1`) and Errata 1–2 (`README.md#formalization-notes`): sharp
  universal factor `2 / (1 + τ (a₂ / a₁)) < 2` on unbounded coercive `B`, literal unit factor on
  `0 ≤ linearSchemeOpS B a₁ a₂ τ`, counterexamples at `k = 1`, and asymptotic sharpness on
  `natSqShiftDiag`.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_12345

open Filter LinearPMap Polynomial.Chebyshev Set Topology
open scoped InnerProductSpace LinearPMap NNReal ENNReal

private lemma clm_mul_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T S : H →L[ℝ] H) (x : H) : (T * S) x = T (S x) := rfl
private lemma toLinearMap_bivariateU {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L S : H →L[ℝ] H) (k : ℕ) :
    (bivariateU k L S).toLinearMap = bivariateU k L.toLinearMap S.toLinearMap :=
  map_bivariateU ContinuousLinearMap.toLinearMapRingHom k L S
private lemma toLinearMap_bivariateUPrev {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L S : H →L[ℝ] H) (k : ℕ) :
    (bivariateUPrev k L S).toLinearMap = bivariateUPrev k L.toLinearMap S.toLinearMap :=
  map_bivariateUPrev ContinuousLinearMap.toLinearMapRingHom k L S
private lemma mul_norm_clm_apply_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T : H →L[ℝ] H} {c M : ℝ} (hc : 0 ≤ c) (hT : ‖T‖ ≤ M) (x : H) :
    c * ‖T x‖ ≤ (c * M) * ‖x‖ :=
  (mul_le_mul_of_nonneg_left (T.le_opNorm x) hc).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT (norm_nonneg x)) hc).trans_eq
      (mul_assoc c M ‖x‖).symm)

private lemma pmap_sum_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E →ₗ.[ℝ] E) {ι : Type*} (s : Finset ι) (g : ι → E) (hg : ∀ i ∈ s, g i ∈ T.domain) :
    T ⟨∑ i ∈ s, g i, T.domain.sum_mem hg⟩ = ∑ i ∈ s.attach, T ⟨g i.1, hg i.1 i.2⟩ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [show (⟨0, T.domain.zero_mem⟩ : T.domain) = 0 from rfl, T.map_zero]
  | @insert a t hat ih =>
    have ht : ∀ i ∈ t, g i ∈ T.domain := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsplit : (⟨∑ i ∈ insert a t, g i, T.domain.sum_mem hg⟩ : T.domain) =
        ⟨g a, hg a (Finset.mem_insert_self a t)⟩ + ⟨∑ i ∈ t, g i, T.domain.sum_mem ht⟩ :=
      Subtype.ext (Finset.sum_insert hat)
    rw [hsplit, T.map_add, ih ht, Finset.attach_insert, Finset.sum_insert (by simp [hat]),
      Finset.sum_image fun _ _ _ _ hxy ↦ Subtype.ext (by simpa using congrArg Subtype.val hxy)]

/-! ### 1. Linear Three-Layer Difference Scheme -/

section LinearThreeLayerDef

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Solution predicate for the abstract linear three-layer semi-discrete evolution equation on
steps $1 \le k \le n - 1$, requiring $u_k \in D(B)$ for all $k \le n$ and
$\tau^{-2}(u_{k+1} - 2 u_k + u_{k-1}) + a_1 B(\delta u_k) + a_2 B(\hat{u}_k) = f_k$. -/
def IsLinearThreeLayerSolution (B : H →ₗ.[ℝ] H) (a₁ a₂ τ : ℝ) (n : ℕ) (u f : ℕ → H) : Prop :=
  ∃ (huB : ∀ k ≤ n, u k ∈ B.domain), ∀ (k : ℕ) (_hk₁ : 1 ≤ k) (_hk₂ : k ≤ n - 1),
    secondDiff τ u k + a₁ • B ⟨centralDiff τ u k,
        centralDiff_mem (huB (k + 1) (by omega)) (huB (k - 1) (by omega))⟩ +
      a₂ • B ⟨symAvg u k, symAvg_mem (huB (k + 1) (by omega)) (huB (k - 1) (by omega))⟩ = f k

/-- Definitional unfolding of `IsLinearThreeLayerSolution`. -/
theorem isLinearThreeLayerSolution_def (B : H →ₗ.[ℝ] H) (a₁ a₂ τ : ℝ) (n : ℕ) (u f : ℕ → H) :
    IsLinearThreeLayerSolution B a₁ a₂ τ n u f ↔
      ∃ (huB : ∀ k ≤ n, u k ∈ B.domain), ∀ (k : ℕ) (_hk₁ : 1 ≤ k) (_hk₂ : k ≤ n - 1),
        secondDiff τ u k + a₁ • B ⟨centralDiff τ u k,
            centralDiff_mem (huB (k + 1) (by omega)) (huB (k - 1) (by omega))⟩ +
          a₂ • B ⟨symAvg u k, symAvg_mem (huB (k + 1) (by omega)) (huB (k - 1) (by omega))⟩ =
            f k := by rfl

namespace IsLinearThreeLayerSolution

variable {B : H →ₗ.[ℝ] H} {a₁ a₂ τ : ℝ} {n : ℕ} {u f : ℕ → H}

/-- Domain membership $u_k \in D(B)$ for $k \le n$. -/
theorem mem_domain_B (h : IsLinearThreeLayerSolution B a₁ a₂ τ n u f) {k : ℕ} (hk : k ≤ n) :
    u k ∈ B.domain := h.1 k hk

/-- Three-layer difference equation at step $1 \le k \le n - 1$. -/
theorem step_eq (h : IsLinearThreeLayerSolution B a₁ a₂ τ n u f) (huB : ∀ j ≤ n, u j ∈ B.domain)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ n - 1) :
    secondDiff τ u k + a₁ • B ⟨centralDiff τ u k,
        centralDiff_mem (huB (k + 1) (by omega)) (huB (k - 1) (by omega))⟩ +
      a₂ • B ⟨symAvg u k, symAvg_mem (huB (k + 1) (by omega)) (huB (k - 1) (by omega))⟩ = f k :=
  h.2 k hk₁ hk₂

/-- Constructor for `IsLinearThreeLayerSolution` from explicit `B.domain` membership. -/
theorem mk_of_mem_domain_B (huB : ∀ k ≤ n, u k ∈ B.domain)
    (hstep : ∀ (k : ℕ) (_hk₁ : 1 ≤ k) (_hk₂ : k ≤ n - 1),
      secondDiff τ u k +
        a₁ • B ⟨centralDiff τ u k,
          centralDiff_mem (huB (k + 1) (by omega)) (huB (k - 1) (by omega))⟩ +
        a₂ • B ⟨symAvg u k, symAvg_mem (huB (k + 1) (by omega)) (huB (k - 1) (by omega))⟩ = f k) :
    IsLinearThreeLayerSolution B a₁ a₂ τ n u f := ⟨huB, hstep⟩

end IsLinearThreeLayerSolution

end LinearThreeLayerDef

/-! ### 2. Functional-Calculus Transition Operators and Exact Chebyshev Representation -/

section FunctionalCalculusOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private def stepDenom (a₁ a₂ τ : ℝ) : ℝ := (τ / 2) * (a₁ + τ * a₂)
private def stepNum (a₁ a₂ τ : ℝ) : ℝ := (τ / 2) * (a₁ - τ * a₂)
private def stepFunL (a₁ a₂ τ : ℝ) (z : ℝ) : ℝ := 2 * z / (z + stepDenom a₁ a₂ τ)
private def stepFunS (a₁ a₂ τ : ℝ) (z : ℝ) : ℝ :=
  (z - stepNum a₁ a₂ τ) / (z + stepDenom a₁ a₂ τ)

/-- Bounded self-adjoint transition operator $L = 2 B_0^{-1}$ of the linear three-layer scheme,
realized via real continuous functional calculus on `B.posInv` by
$z \mapsto 2z / (z + \frac{\tau}{2}(a_1 + \tau a_2))$. -/
def linearSchemeOpL (B : H →ₗ.[ℝ] H) (a₁ a₂ τ : ℝ) : H →L[ℝ] H :=
  cfc (fun z : ℝ ↦ 2 * z / (z + (τ / 2) * (a₁ + τ * a₂))) B.posInv

/-- Definitional unfolding of `linearSchemeOpL`. -/
theorem linearSchemeOpL_def (B : H →ₗ.[ℝ] H) (a₁ a₂ τ : ℝ) :
    linearSchemeOpL B a₁ a₂ τ =
      cfc (fun z : ℝ ↦ 2 * z / (z + (τ / 2) * (a₁ + τ * a₂))) B.posInv := by rfl

/-- Bounded self-adjoint damping operator $S = B_1 B_0^{-1}$ of the linear three-layer scheme,
realized via real continuous functional calculus on `B.posInv` by
$z \mapsto (z - \frac{\tau}{2}(a_1 - \tau a_2)) / (z + \frac{\tau}{2}(a_1 + \tau a_2))$. -/
def linearSchemeOpS (B : H →ₗ.[ℝ] H) (a₁ a₂ τ : ℝ) : H →L[ℝ] H :=
  cfc (fun z : ℝ ↦ (z - (τ / 2) * (a₁ - τ * a₂)) / (z + (τ / 2) * (a₁ + τ * a₂))) B.posInv

/-- Definitional unfolding of `linearSchemeOpS`. -/
theorem linearSchemeOpS_def (B : H →ₗ.[ℝ] H) (a₁ a₂ τ : ℝ) :
    linearSchemeOpS B a₁ a₂ τ =
      cfc (fun z : ℝ ↦ (z - (τ / 2) * (a₁ - τ * a₂)) / (z + (τ / 2) * (a₁ + τ * a₂))) B.posInv :=
  by rfl

/-- `linearSchemeOpL` is self-adjoint in `H →L[ℝ] H`. -/
theorem isSelfAdjoint_linearSchemeOpL (B : H →ₗ.[ℝ] H) (a₁ a₂ τ : ℝ) :
    IsSelfAdjoint (linearSchemeOpL B a₁ a₂ τ) := IsSelfAdjoint.cfc

/-- `linearSchemeOpS` is self-adjoint in `H →L[ℝ] H`. -/
theorem isSelfAdjoint_linearSchemeOpS (B : H →ₗ.[ℝ] H) (a₁ a₂ τ : ℝ) :
    IsSelfAdjoint (linearSchemeOpS B a₁ a₂ τ) := IsSelfAdjoint.cfc

/-- `linearSchemeOpL` and `linearSchemeOpS` commute as bounded linear operators on `H`. -/
theorem commute_linearSchemeOpL_linearSchemeOpS (B : H →ₗ.[ℝ] H) (a₁ a₂ τ : ℝ) :
    Commute (linearSchemeOpL B a₁ a₂ τ) (linearSchemeOpS B a₁ a₂ τ) :=
  cfc_commute_cfc _ _ B.posInv

private def IsCfc (B : H →ₗ.[ℝ] H) (T : H →L[ℝ] H) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (_root_.spectrum ℝ B.posInv) ∧ T = cfc f B.posInv
private lemma IsCfc.cont {B : H →ₗ.[ℝ] H} {T : H →L[ℝ] H} {f : ℝ → ℝ} (h : IsCfc B T f) :
    ContinuousOn f (_root_.spectrum ℝ B.posInv) := h.1
private lemma IsCfc.eq_cfc {B : H →ₗ.[ℝ] H} {T : H →L[ℝ] H} {f : ℝ → ℝ} (h : IsCfc B T f) :
    T = cfc f B.posInv := h.2

private lemma isCfc_id {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) : IsCfc B B.posInv (fun z ↦ z) :=
  ⟨continuous_id.continuousOn, (cfc_id' ℝ B.posInv (B.isSelfAdjoint_posInv hB hmB_pos hmB)).symm⟩
private lemma isCfc_const {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) (r : ℝ) :
    IsCfc B (r • (1 : H →L[ℝ] H)) (fun _ ↦ r) :=
  ⟨continuousOn_const, by rw [cfc_const r B.posInv (B.isSelfAdjoint_posInv hB hmB_pos hmB),
    Algebra.algebraMap_eq_smul_one]⟩
private lemma isCfc_one {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) : IsCfc B (1 : H →L[ℝ] H) (fun _ ↦ 1) := by
  simpa using isCfc_const hB hmB_pos hmB 1
private lemma IsCfc.add {B : H →ₗ.[ℝ] H} {T₁ T₂ : H →L[ℝ] H} {f g : ℝ → ℝ}
    (h₁ : IsCfc B T₁ f) (h₂ : IsCfc B T₂ g) : IsCfc B (T₁ + T₂) (fun z ↦ f z + g z) :=
  ⟨h₁.cont.add h₂.cont, by
    rw [h₁.eq_cfc, h₂.eq_cfc]; exact (cfc_add B.posInv f g h₁.cont h₂.cont).symm⟩
private lemma IsCfc.sub {B : H →ₗ.[ℝ] H} {T₁ T₂ : H →L[ℝ] H} {f g : ℝ → ℝ}
    (h₁ : IsCfc B T₁ f) (h₂ : IsCfc B T₂ g) : IsCfc B (T₁ - T₂) (fun z ↦ f z - g z) :=
  ⟨h₁.cont.sub h₂.cont, by
    rw [h₁.eq_cfc, h₂.eq_cfc]; exact (cfc_sub f g B.posInv h₁.cont h₂.cont).symm⟩
private lemma IsCfc.mul {B : H →ₗ.[ℝ] H} {T₁ T₂ : H →L[ℝ] H} {f g : ℝ → ℝ}
    (h₁ : IsCfc B T₁ f) (h₂ : IsCfc B T₂ g) : IsCfc B (T₁ * T₂) (fun z ↦ f z * g z) :=
  ⟨h₁.cont.mul h₂.cont, by
    rw [h₁.eq_cfc, h₂.eq_cfc]; exact (cfc_mul f g B.posInv h₁.cont h₂.cont).symm⟩
private lemma IsCfc.smul {B : H →ₗ.[ℝ] H} {T : H →L[ℝ] H} {f : ℝ → ℝ} (r : ℝ) (h : IsCfc B T f) :
    IsCfc B (r • T) (fun z ↦ r * f z) :=
  ⟨continuousOn_const.mul h.cont, by rw [h.eq_cfc]; exact (cfc_smul r f B.posInv h.cont).symm⟩

private lemma IsCfc.bivariateU {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {T₁ T₂ : H →L[ℝ] H} {f g : ℝ → ℝ}
    (h₁ : IsCfc B T₁ f) (h₂ : IsCfc B T₂ g) (k : ℕ) :
    IsCfc B (Polynomial.Chebyshev.bivariateU k T₁ T₂)
      (fun z ↦ Polynomial.Chebyshev.bivariateU k (f z) (g z)) := by
  induction k using Nat.twoStepInduction with
  | zero => simpa only [bivariateU_zero] using isCfc_one hB hmB_pos hmB
  | one => simpa only [bivariateU_one] using h₁
  | more m ih1 ih2 => simpa only [bivariateU_add_two] using (h₁.mul ih2).sub (h₂.mul ih1)
private lemma IsCfc.bivariateUPrev {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {T₁ T₂ : H →L[ℝ] H} {f g : ℝ → ℝ}
    (h₁ : IsCfc B T₁ f) (h₂ : IsCfc B T₂ g) (k : ℕ) :
    IsCfc B (Polynomial.Chebyshev.bivariateUPrev k T₁ T₂)
      (fun z ↦ Polynomial.Chebyshev.bivariateUPrev k (f z) (g z)) := by
  cases k with
  | zero => simpa only [bivariateUPrev_zero, zero_smul] using isCfc_const hB hmB_pos hmB 0
  | succ m => exact h₁.bivariateU hB hmB_pos hmB h₂ m
private lemma IsCfc.eq_of_congr {B : H →ₗ.[ℝ] H} {T₁ T₂ : H →L[ℝ] H} {f g : ℝ → ℝ}
    (h₁ : IsCfc B T₁ f) (h₂ : IsCfc B T₂ g)
    (hfg : ∀ z ∈ _root_.spectrum ℝ B.posInv, f z = g z) : T₁ = T₂ :=
  h₁.eq_cfc.trans ((cfc_congr hfg).trans h₂.eq_cfc.symm)
private lemma IsCfc.norm_le {B : H →ₗ.[ℝ] H} {T : H →L[ℝ] H} {f : ℝ → ℝ} (h : IsCfc B T f)
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ z ∈ _root_.spectrum ℝ B.posInv, |f z| ≤ M) : ‖T‖ ≤ M := by
  rw [h.eq_cfc]; exact norm_cfc_le hM fun z hz ↦ (Real.norm_eq_abs (f z)).trans_le (hf z hz)
private lemma IsCfc.mem_posRpow {B : H →ₗ.[ℝ] H} {T : H →L[ℝ] H} {f : ℝ → ℝ} (h : IsCfc B T f)
    {s : ℝ} (u : (B.posRpow s).domain) : T (u : H) ∈ (B.posRpow s).domain :=
  h.eq_cfc ▸ B.cfc_posInv_mem_posRpow_domain f u
private lemma IsCfc.posRpow_apply {B : H →ₗ.[ℝ] H} {T : H →L[ℝ] H} {f : ℝ → ℝ} (h : IsCfc B T f)
    {s : ℝ} (u : (B.posRpow s).domain) (hm : T (u : H) ∈ (B.posRpow s).domain) :
    B.posRpow s ⟨T (u : H), hm⟩ = T (B.posRpow s u) := by
  rcases h with ⟨_, rfl⟩; exact B.posRpow_cfc_posInv_apply f u

private lemma stepDenom_pos {a₁ a₂ τ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) :
    0 < stepDenom a₁ a₂ τ := by dsimp [stepDenom]; positivity
private lemma add_stepDenom_pos_of_mem_spectrum {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) {z : ℝ} (hz : z ∈ _root_.spectrum ℝ B.posInv) :
    0 < z + stepDenom a₁ a₂ τ := by
  linarith [(B.spectrum_posInv_subset hB hmB_pos hmB hz).1, stepDenom_pos ha₁ ha₂ hτ]
private lemma isCfc_L {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) :
    IsCfc B (linearSchemeOpL B a₁ a₂ τ) (stepFunL a₁ a₂ τ) :=
  ⟨(continuous_const.mul continuous_id).continuousOn.div
      (continuous_id.add continuous_const).continuousOn
      fun _ hz ↦ (add_stepDenom_pos_of_mem_spectrum hB hmB_pos hmB ha₁ ha₂ hτ hz).ne', rfl⟩
private lemma isCfc_S {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) :
    IsCfc B (linearSchemeOpS B a₁ a₂ τ) (stepFunS a₁ a₂ τ) :=
  ⟨(continuous_id.sub continuous_const).continuousOn.div
      (continuous_id.add continuous_const).continuousOn
      fun _ hz ↦ (add_stepDenom_pos_of_mem_spectrum hB hmB_pos hmB ha₁ ha₂ hτ hz).ne', rfl⟩

/-- Affine operator relation
$S = \frac{1}{1 + \tau (a_2 / a_1)} L - \frac{1 - \tau (a_2 / a_1)}{1 + \tau (a_2 / a_1)} I$. -/
theorem linearSchemeOpS_eq {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) :
    linearSchemeOpS B a₁ a₂ τ =
      (1 / (1 + τ * (a₂ / a₁))) • linearSchemeOpL B a₁ a₂ τ -
        ((1 - τ * (a₂ / a₁)) / (1 + τ * (a₂ / a₁))) • (1 : H →L[ℝ] H) := by
  refine (isCfc_S hB hmB_pos hmB ha₁ ha₂ hτ).eq_of_congr
    (((isCfc_L hB hmB_pos hmB ha₁ ha₂ hτ).smul _).sub (isCfc_const hB hmB_pos hmB _)) fun z hz ↦ ?_
  have hden := (add_stepDenom_pos_of_mem_spectrum hB hmB_pos hmB ha₁ ha₂ hτ hz).ne'
  have h1a : 1 + τ * (a₂ / a₁) ≠ 0 := by positivity
  dsimp [stepFunS, stepFunL]; field_simp [hden, ha₁.ne', h1a]; dsimp [stepDenom, stepNum]; ring

/-- Operator difference identity $L - S - I = -\tau (a_2 / a_1) (I - S)$. -/
theorem linearSchemeOpL_sub_linearSchemeOpS_sub_one {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) :
    linearSchemeOpL B a₁ a₂ τ - linearSchemeOpS B a₁ a₂ τ - 1 =
      -(τ * (a₂ / a₁)) • (1 - linearSchemeOpS B a₁ a₂ τ) := by
  have h1a : 1 + τ * (a₂ / a₁) ≠ 0 := by positivity
  have hL : linearSchemeOpL B a₁ a₂ τ =
      (1 + τ * (a₂ / a₁)) • linearSchemeOpS B a₁ a₂ τ + (1 - τ * (a₂ / a₁)) • 1 := by
    rw [linearSchemeOpS_eq hB hmB_pos hmB ha₁ ha₂ hτ, smul_sub, smul_smul, smul_smul,
      mul_one_div_cancel h1a, mul_div_cancel₀ _ h1a, one_smul]; abel
  rw [hL, add_smul, sub_smul, one_smul, one_smul]; module

/-- Bounded resolvent factorization $L = \frac{2}{\tau a_1} B^{-1} (I - S)$ in `H →L[ℝ] H`. -/
theorem linearSchemeOpL_eq_smul_posInv_mul_one_sub {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) :
    linearSchemeOpL B a₁ a₂ τ =
      (2 / (τ * a₁)) • (B.posInv * (1 - linearSchemeOpS B a₁ a₂ τ)) := by
  have h1S := (isCfc_one hB hmB_pos hmB).sub (isCfc_S hB hmB_pos hmB ha₁ ha₂ hτ)
  refine (isCfc_L hB hmB_pos hmB ha₁ ha₂ hτ).eq_of_congr
    (((isCfc_id hB hmB_pos hmB).mul h1S).smul _) fun z hz ↦ ?_
  have hden := (add_stepDenom_pos_of_mem_spectrum hB hmB_pos hmB ha₁ ha₂ hτ hz).ne'
  dsimp [stepFunL, stepFunS]; field_simp [hden, hτ.ne', ha₁.ne']; dsimp [stepDenom, stepNum]; ring

/-- `linearSchemeOpL` maps every vector of `H` into `B.domain`. -/
theorem linearSchemeOpL_mem_domain {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) (x : H) :
    linearSchemeOpL B a₁ a₂ τ x ∈ B.domain := by
  rw [linearSchemeOpL_eq_smul_posInv_mul_one_sub hB hmB_pos hmB ha₁ ha₂ hτ]
  exact B.domain.smul_mem _ (B.posInv_mem_domain hB hmB_pos hmB ((1 - linearSchemeOpS B a₁ a₂ τ) x))

/-- Exact unbounded-operator identity $(I - S) x = \frac{\tau a_1}{2} B (L x)$ for all $x \in H$. -/
theorem one_sub_linearSchemeOpS_apply_eq_smul_apply_linearSchemeOpL {B : H →ₗ.[ℝ] H}
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    {a₁ a₂ τ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) (x : H) :
    (1 - linearSchemeOpS B a₁ a₂ τ) x =
      (τ * a₁ / 2) • B ⟨linearSchemeOpL B a₁ a₂ τ x,
        linearSchemeOpL_mem_domain hB hmB_pos hmB ha₁ ha₂ hτ x⟩ := by
  let w := (1 - linearSchemeOpS B a₁ a₂ τ) x
  have hsub : (⟨linearSchemeOpL B a₁ a₂ τ x,
      linearSchemeOpL_mem_domain hB hmB_pos hmB ha₁ ha₂ hτ x⟩ : B.domain) =
      (2 / (τ * a₁)) • ⟨B.posInv w, B.posInv_mem_domain hB hmB_pos hmB w⟩ :=
    Subtype.ext (by
      dsimp; rw [linearSchemeOpL_eq_smul_posInv_mul_one_sub hB hmB_pos hmB ha₁ ha₂ hτ]; rfl)
  rw [hsub, B.map_smul, B.apply_posInv hB hmB_pos hmB w, smul_smul,
    show (τ * a₁ / 2) * (2 / (τ * a₁)) = 1 by field_simp [hτ.ne', ha₁.ne'], one_smul]

/-- Partition-of-unity identity $I = \frac{1}{2} L + \frac{1 + \tau (a_2 / a_1)}{2} (I - S)$ in
`H →L[ℝ] H`. -/
theorem one_eq_half_linearSchemeOpL_add_one_sub_linearSchemeOpS {B : H →ₗ.[ℝ] H}
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    {a₁ a₂ τ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) :
    (1 : H →L[ℝ] H) =
      (1 / 2 : ℝ) • linearSchemeOpL B a₁ a₂ τ +
        ((1 + τ * (a₂ / a₁)) / 2) • (1 - linearSchemeOpS B a₁ a₂ τ) := by
  have h1a : 1 + τ * (a₂ / a₁) ≠ 0 := by positivity
  have h1S : (1 + τ * (a₂ / a₁)) • (1 - linearSchemeOpS B a₁ a₂ τ) =
      (2 : ℝ) • (1 : H →L[ℝ] H) - linearSchemeOpL B a₁ a₂ τ := by
    rw [linearSchemeOpS_eq hB hmB_pos hmB ha₁ ha₂ hτ, smul_sub, smul_sub, smul_smul, smul_smul,
      mul_one_div_cancel h1a, mul_div_cancel₀ _ h1a, one_smul]; module
  rw [show ((1 + τ * (a₂ / a₁)) / 2) • (1 - linearSchemeOpS B a₁ a₂ τ) =
      (1 / 2 : ℝ) • ((1 + τ * (a₂ / a₁)) • (1 - linearSchemeOpS B a₁ a₂ τ)) by
      rw [smul_smul]; congr 1; ring, h1S, smul_sub, smul_smul]
  module

private lemma linearSchemeOpL_apply_add_stepDenom {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) (v : B.domain) :
    linearSchemeOpL B a₁ a₂ τ ((v : H) + stepDenom a₁ a₂ τ • B v) = (2 : ℝ) • (v : H) := by
  have hid := isCfc_id hB hmB_pos hmB
  have hmul : linearSchemeOpL B a₁ a₂ τ * (B.posInv + stepDenom a₁ a₂ τ • 1) = (2 : ℝ) • B.posInv :=
    ((isCfc_L hB hmB_pos hmB ha₁ ha₂ hτ).mul
      (hid.add (isCfc_const hB hmB_pos hmB _))).eq_of_congr (hid.smul 2) fun z hz ↦
        div_mul_cancel₀ (2 * z) (add_stepDenom_pos_of_mem_spectrum hB hmB_pos hmB ha₁ ha₂ hτ hz).ne'
  calc linearSchemeOpL B a₁ a₂ τ ((v : H) + stepDenom a₁ a₂ τ • B v)
      = (linearSchemeOpL B a₁ a₂ τ * (B.posInv + stepDenom a₁ a₂ τ • 1)) (B v) := by
          simp [(B.posInv_apply hB hmB_pos hmB v).symm]
    _ = (2 : ℝ) • (v : H) := by rw [hmul, _root_.smul_apply, B.posInv_apply hB hmB_pos hmB v]

private lemma linearSchemeOpL_apply_sub_stepNum {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) (v : B.domain) :
    linearSchemeOpL B a₁ a₂ τ ((v : H) - stepNum a₁ a₂ τ • B v) =
      (2 : ℝ) • linearSchemeOpS B a₁ a₂ τ (v : H) := by
  have hid := isCfc_id hB hmB_pos hmB
  have hmul : linearSchemeOpL B a₁ a₂ τ * (B.posInv - stepNum a₁ a₂ τ • 1) =
      (2 : ℝ) • (linearSchemeOpS B a₁ a₂ τ * B.posInv) :=
    ((isCfc_L hB hmB_pos hmB ha₁ ha₂ hτ).mul
      (hid.sub (isCfc_const hB hmB_pos hmB _))).eq_of_congr
      (((isCfc_S hB hmB_pos hmB ha₁ ha₂ hτ).mul hid).smul 2) fun _ _ ↦ by
        dsimp [stepFunL, stepFunS]; ring
  calc linearSchemeOpL B a₁ a₂ τ ((v : H) - stepNum a₁ a₂ τ • B v)
      = (linearSchemeOpL B a₁ a₂ τ * (B.posInv - stepNum a₁ a₂ τ • 1)) (B v) := by
          simp [(B.posInv_apply hB hmB_pos hmB v).symm]
    _ = (2 : ℝ) • linearSchemeOpS B a₁ a₂ τ (v : H) := by
          rw [hmul, _root_.smul_apply, clm_mul_apply, B.posInv_apply hB hmB_pos hmB v]

/-- Exact two-step bounded-operator recurrence
$u_{k+1} = L u_k - S u_{k-1} + \frac{\tau^2}{2} L f_k$ for $1 \le k \le n - 1$. -/
theorem IsLinearThreeLayerSolution.step_rec_eq {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ)
    {n : ℕ} {u f : ℕ → H} (hu : IsLinearThreeLayerSolution B a₁ a₂ τ n u f)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ n - 1) :
    u (k + 1) =
      linearSchemeOpL B a₁ a₂ τ (u k) - linearSchemeOpS B a₁ a₂ τ (u (k - 1)) +
        (τ ^ 2 / 2) • linearSchemeOpL B a₁ a₂ τ (f k) := by
  have huB : ∀ j ≤ n, u j ∈ B.domain := fun _ hj ↦ hu.mem_domain_B hj
  let up : B.domain := ⟨u (k + 1), huB (k + 1) (by omega)⟩
  let um : B.domain := ⟨u (k - 1), huB (k - 1) (by omega)⟩
  have hcd : B ⟨centralDiff τ u k,
      centralDiff_mem (huB (k + 1) (by omega)) (huB (k - 1) (by omega))⟩ =
      (2 * τ)⁻¹ • (B up - B um) := by
    rw [show (⟨centralDiff τ u k, _⟩ : B.domain) = (2 * τ)⁻¹ • (up - um) from
      Subtype.ext (centralDiff_def τ u k), B.map_smul, B.map_sub]
  have hsa : B ⟨symAvg u k, symAvg_mem (huB (k + 1) (by omega)) (huB (k - 1) (by omega))⟩ =
      (2 : ℝ)⁻¹ • (B up + B um) := by
    rw [show (⟨symAvg u k, _⟩ : B.domain) = (2 : ℝ)⁻¹ • (up + um) from
      Subtype.ext (symAvg_def u k), B.map_smul, B.map_add]
  have hm := congrArg ((τ ^ 2) • ·) (hu.step_eq huB hk₁ hk₂)
  rw [smul_add, smul_add, secondDiff_def, smul_inv_smul₀ (pow_ne_zero 2 hτ.ne'), hcd, hsa,
    smul_smul, smul_smul, smul_smul, smul_smul, two_nsmul,
    show τ ^ 2 * a₁ * (2 * τ)⁻¹ = (τ / 2) * a₁ by field_simp [hτ.ne'],
    show τ ^ 2 * a₂ * (2 : ℝ)⁻¹ = (τ ^ 2 / 2) * a₂ by ring] at hm
  have hscaled : ((up : H) + stepDenom a₁ a₂ τ • B up) =
      (2 : ℝ) • u k - ((um : H) - stepNum a₁ a₂ τ • B um) + τ ^ 2 • f k := by
    have h_rearr : ((up : H) + stepDenom a₁ a₂ τ • B up) -
        ((2 : ℝ) • u k - ((um : H) - stepNum a₁ a₂ τ • B um) + τ ^ 2 • f k) =
        (u (k + 1) - (u k + u k) + u (k - 1) + ((τ / 2) * a₁) • (B up - B um) +
          ((τ ^ 2 / 2) * a₂) • (B up + B um)) - τ ^ 2 • f k := by
      dsimp [up, um, stepDenom, stepNum]; module
    exact sub_eq_zero.mp (h_rearr.trans (sub_eq_zero.mpr hm))
  have hL := congrArg (fun w ↦ (1 / 2 : ℝ) • linearSchemeOpL B a₁ a₂ τ w) hscaled
  rw [linearSchemeOpL_apply_add_stepDenom hB hmB_pos hmB ha₁ ha₂ hτ up,
    _root_.map_add, _root_.map_sub, _root_.map_smul, _root_.map_smul,
    linearSchemeOpL_apply_sub_stepNum hB hmB_pos hmB ha₁ ha₂ hτ um] at hL
  dsimp [up, um] at hL
  calc u (k + 1) = (1 / 2 : ℝ) • ((2 : ℝ) • u (k + 1)) := by module
    _ = _ := hL
    _ = _ := by module

private def recSeq (L S : H →L[ℝ] H) (τ : ℝ) (u0 u1 : H) (f : ℕ → H) : ℕ → H
  | 0 => u0
  | 1 => u1
  | i + 2 => L (recSeq L S τ u0 u1 f (i + 1)) - S (recSeq L S τ u0 u1 f i) +
      (τ ^ 2 / 2) • L (f (i + 1))

private lemma eq_recSeq_of_le {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ)
    {n : ℕ} {u f : ℕ → H} (hu : IsLinearThreeLayerSolution B a₁ a₂ τ n u f) :
    ∀ j ≤ n, u j =
      recSeq (linearSchemeOpL B a₁ a₂ τ) (linearSchemeOpS B a₁ a₂ τ) τ (u 0) (u 1) f j := by
  intro j
  induction j using Nat.twoStepInduction with
  | zero => intro _; rfl
  | one => intro _; rfl
  | more i ih1 ih2 =>
    intro hij
    rw [recSeq, ← ih2 (by omega), ← ih1 (by omega)]
    exact hu.step_rec_eq hB hmB_pos hmB ha₁ ha₂ hτ (k := i + 1) (by omega) (by omega)

/-- Exact bivariate Chebyshev representation of $u_{k+1}$ in terms of $u_1$, $u_0$, and
$f_1, \ldots, f_k$ for all $k + 1 \le n$. -/
theorem IsLinearThreeLayerSolution.eq_bivariateU_rec {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ)
    {n : ℕ} {u f : ℕ → H} (hu : IsLinearThreeLayerSolution B a₁ a₂ τ n u f)
    {k : ℕ} (hk : k + 1 ≤ n) :
    let L := linearSchemeOpL B a₁ a₂ τ
    let S := linearSchemeOpS B a₁ a₂ τ
    u (k + 1) = bivariateU k L S (u 1) - (S * bivariateUPrev k L S) (u 0) +
      (τ ^ 2 / 2) • ∑ i ∈ Finset.Icc 1 k, (bivariateU (k - i) L S * L) (f i) := by
  intro L S
  let v := recSeq L S τ (u 0) (u 1) f
  have hLS : Commute L.toLinearMap S.toLinearMap :=
    (commute_linearSchemeOpL_linearSchemeOpS B a₁ a₂ τ).map ContinuousLinearMap.toLinearMapRingHom
  rw [eq_recSeq_of_le hB hmB_pos hmB ha₁ ha₂ hτ hu (k + 1) hk]
  change v (k + 1) = _
  rw [bivariateU_three_term_rec_eq_of_commute hLS (u := v) (g := fun j ↦ (τ ^ 2 / 2) • L (f j))
    (fun _ ↦ rfl) k]
  have h1 : bivariateU k L.toLinearMap S.toLinearMap • v 1 = bivariateU k L S (u 1) := by
    rw [← toLinearMap_bivariateU]; rfl
  have h0 : (S.toLinearMap * bivariateUPrev k L.toLinearMap S.toLinearMap) • v 0 =
      (S * bivariateUPrev k L S) (u 0) := by
    rw [← toLinearMap_bivariateUPrev]; rfl
  have hsum : (∑ i ∈ Finset.Icc 1 k,
      bivariateU (k - i) L.toLinearMap S.toLinearMap • ((τ ^ 2 / 2) • L (f i))) =
      (τ ^ 2 / 2) • ∑ i ∈ Finset.Icc 1 k, (bivariateU (k - i) L S * L) (f i) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← toLinearMap_bivariateU]
    exact _root_.map_smul (bivariateU (k - i) L S) (τ ^ 2 / 2) (L (f i))
  rw [h1, h0, hsum]

/-- Initial-increment bivariate Chebyshev representation
$u_{k+1} = \tau U_k(L, S)(\Delta u_0 / \tau) + (U_k(L, S) - S U_{k-1}(L, S)) u_0 +
\frac{\tau^2}{2} \sum_{i=1}^k U_{k-i}(L, S) L f_i$ for $k + 1 \le n$. -/
theorem IsLinearThreeLayerSolution.eq_bivariateU_sub_init {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ)
    {n : ℕ} {u f : ℕ → H} (hu : IsLinearThreeLayerSolution B a₁ a₂ τ n u f)
    {k : ℕ} (hk : k + 1 ≤ n) :
    let L := linearSchemeOpL B a₁ a₂ τ
    let S := linearSchemeOpS B a₁ a₂ τ
    u (k + 1) = τ • bivariateU k L S (forwardDiff τ u 0) +
      (bivariateU k L S - S * bivariateUPrev k L S) (u 0) +
      (τ ^ 2 / 2) • ∑ i ∈ Finset.Icc 1 k, (bivariateU (k - i) L S * L) (f i) := by
  intro L S
  rw [hu.eq_bivariateU_rec hB hmB_pos hmB ha₁ ha₂ hτ hk, ← _root_.map_smul (bivariateU k L S),
    ← sub_eq_smul_forwardDiff hτ.ne' u 0, _root_.map_sub, _root_.sub_apply]
  abel

/-- First-difference bivariate Chebyshev representation of $\Delta u_k / \tau$ for $k + 1 \le n$. -/
theorem IsLinearThreeLayerSolution.forwardDiff_eq_bivariateU {B : H →ₗ.[ℝ] H}
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    {a₁ a₂ τ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ)
    {n : ℕ} {u f : ℕ → H} (hu : IsLinearThreeLayerSolution B a₁ a₂ τ n u f)
    {k : ℕ} (hk : k + 1 ≤ n) :
    let L := linearSchemeOpL B a₁ a₂ τ
    let S := linearSchemeOpS B a₁ a₂ τ
    forwardDiff τ u k = τ⁻¹ • ((L - S - 1) * bivariateUPrev k L S) (u 0) +
      (bivariateU k L S - bivariateUPrev k L S) (forwardDiff τ u 0) +
      (τ / 2) • ∑ i ∈ Finset.Icc 1 k,
        ((bivariateU (k - i) L S - bivariateUPrev (k - i) L S) * L) (f i) := by
  intro L S
  let v := recSeq L S τ (u 0) (u 1) f
  have hLS : Commute L.toLinearMap S.toLinearMap :=
    (commute_linearSchemeOpL_linearSchemeOpS B a₁ a₂ τ).map ContinuousLinearMap.toLinearMapRingHom
  rw [forwardDiff_def, eq_recSeq_of_le hB hmB_pos hmB ha₁ ha₂ hτ hu (k + 1) hk,
    eq_recSeq_of_le hB hmB_pos hmB ha₁ ha₂ hτ hu k (by omega)]
  change τ⁻¹ • (v (k + 1) - v k) = _
  rw [bivariateU_three_term_rec_sub_eq_of_commute hLS (u := v)
    (g := fun j ↦ (τ ^ 2 / 2) • L (f j)) (fun _ ↦ rfl) k, smul_add, smul_add]
  have h1 : τ⁻¹ • ((bivariateU k L.toLinearMap S.toLinearMap -
      bivariateUPrev k L.toLinearMap S.toLinearMap) • (v 1 - v 0)) =
      (bivariateU k L S - bivariateUPrev k L S) (forwardDiff τ u 0) := by
    rw [← toLinearMap_bivariateU, ← toLinearMap_bivariateUPrev]
    change τ⁻¹ • (bivariateU k L S - bivariateUPrev k L S) (u 1 - u 0) = _
    rw [← _root_.map_smul, ← forwardDiff_def]
  have h0 : τ⁻¹ • (((L.toLinearMap - S.toLinearMap - 1) *
      bivariateUPrev k L.toLinearMap S.toLinearMap) • v 0) =
      τ⁻¹ • ((L - S - 1) * bivariateUPrev k L S) (u 0) := by
    rw [← toLinearMap_bivariateUPrev]; rfl
  have hsum : τ⁻¹ • (∑ i ∈ Finset.Icc 1 k, (bivariateU (k - i) L.toLinearMap S.toLinearMap -
      bivariateUPrev (k - i) L.toLinearMap S.toLinearMap) • ((τ ^ 2 / 2) • L (f i))) =
      (τ / 2) • ∑ i ∈ Finset.Icc 1 k,
        ((bivariateU (k - i) L S - bivariateUPrev (k - i) L S) * L) (f i) := by
    rw [Finset.smul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← toLinearMap_bivariateU, ← toLinearMap_bivariateUPrev]
    change τ⁻¹ • (bivariateU (k - i) L S - bivariateUPrev (k - i) L S) ((τ ^ 2 / 2) • L (f i)) = _
    rw [_root_.map_smul, smul_smul, clm_mul_apply]; congr 1; field_simp [hτ.ne']
  rw [h1, h0, hsum]; abel

private lemma bivariateU_mul_L_eq_smul_posInv {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) (k : ℕ) :
    bivariateU k (linearSchemeOpL B a₁ a₂ τ) (linearSchemeOpS B a₁ a₂ τ) *
        linearSchemeOpL B a₁ a₂ τ =
      (2 / (τ * a₁)) • (B.posInv *
        (bivariateU k (linearSchemeOpL B a₁ a₂ τ) (linearSchemeOpS B a₁ a₂ τ) *
          (1 - linearSchemeOpS B a₁ a₂ τ))) := by
  have hU := (isCfc_L hB hmB_pos hmB ha₁ ha₂ hτ).bivariateU hB hmB_pos hmB
    (isCfc_S hB hmB_pos hmB ha₁ ha₂ hτ) k
  have hcomm : Commute (bivariateU k (linearSchemeOpL B a₁ a₂ τ) (linearSchemeOpS B a₁ a₂ τ))
      B.posInv := by
    rw [hU.eq_cfc]; nth_rw 2 [(isCfc_id hB hmB_pos hmB).eq_cfc]; exact cfc_commute_cfc _ _ B.posInv
  nth_rw 2 [linearSchemeOpL_eq_smul_posInv_mul_one_sub hB hmB_pos hmB ha₁ ha₂ hτ]
  rw [mul_smul_comm, ← mul_assoc, hcomm.eq, mul_assoc]

/-- Domain-shift membership: for every $s \in \mathbb{R}$ and $w \in D(B^{s-1})$,
$(U_k(L, S) L) w \in D(B^s)$. -/
theorem bivariateU_linearSchemeOpL_mem_posRpow_domain {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) (k : ℕ) (s : ℝ)
    (w : (B.posRpow (s - 1)).domain) :
    (bivariateU k (linearSchemeOpL B a₁ a₂ τ) (linearSchemeOpS B a₁ a₂ τ) *
      linearSchemeOpL B a₁ a₂ τ) (w : H) ∈ (B.posRpow s).domain := by
  have hS := isCfc_S hB hmB_pos hmB ha₁ ha₂ hτ
  have hc := ((isCfc_L hB hmB_pos hmB ha₁ ha₂ hτ).bivariateU hB hmB_pos hmB hS k).mul
    ((isCfc_one hB hmB_pos hmB).sub hS)
  rw [bivariateU_mul_L_eq_smul_posInv hB hmB_pos hmB ha₁ ha₂ hτ k]
  exact (B.posRpow s).domain.smul_mem _
    (B.posInv_mem_posRpow_domain hB hmB_pos hmB s ⟨_, hc.mem_posRpow w⟩)

/-- Fractional-power smoothing identity
$\tau B^s(U_k(L, S) L w) = \frac{2}{a_1} U_k(L, S)(I - S)(B^{s-1} w)$ for every $s \in \mathbb{R}$
and $w \in D(B^{s-1})$. -/
theorem posRpow_bivariateU_linearSchemeOpL_apply {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) (k : ℕ) (s : ℝ)
    (w : (B.posRpow (s - 1)).domain) :
    let L := linearSchemeOpL B a₁ a₂ τ
    let S := linearSchemeOpS B a₁ a₂ τ
    τ • B.posRpow s ⟨(bivariateU k L S * L) (w : H),
        bivariateU_linearSchemeOpL_mem_posRpow_domain hB hmB_pos hmB ha₁ ha₂ hτ k s w⟩ =
      (2 / a₁) • ((bivariateU k L S * (1 - S)) (B.posRpow (s - 1) w)) := by
  intro L S
  have hS := isCfc_S hB hmB_pos hmB ha₁ ha₂ hτ
  have hc := ((isCfc_L hB hmB_pos hmB ha₁ ha₂ hτ).bivariateU hB hmB_pos hmB hS k).mul
    ((isCfc_one hB hmB_pos hmB).sub hS)
  let u1 : (B.posRpow (s - 1)).domain := ⟨(bivariateU k L S * (1 - S)) (w : H), hc.mem_posRpow w⟩
  have hsub : (⟨(bivariateU k L S * L) (w : H),
      bivariateU_linearSchemeOpL_mem_posRpow_domain hB hmB_pos hmB ha₁ ha₂ hτ k s w⟩ :
      (B.posRpow s).domain) =
      (2 / (τ * a₁)) • ⟨B.posInv (u1 : H), B.posInv_mem_posRpow_domain hB hmB_pos hmB s u1⟩ :=
    Subtype.ext (by
      change (bivariateU k L S * L) (w : H) = (2 / (τ * a₁)) • B.posInv (u1 : H)
      rw [bivariateU_mul_L_eq_smul_posInv hB hmB_pos hmB ha₁ ha₂ hτ k]; rfl)
  rw [hsub, (B.posRpow s).map_smul, B.posRpow_posInv_eq_sub_one hB hmB_pos hmB s u1,
    hc.posRpow_apply w u1.2, smul_smul]; congr 1; field_simp [hτ.ne', ha₁.ne']

/-- Domain invariance of `bivariateU k L S` on `(B.posRpow s).domain`. -/
theorem bivariateU_linearSchemeOp_mem_posRpow_domain {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) (k : ℕ) {s : ℝ} (w : (B.posRpow s).domain) :
    bivariateU k (linearSchemeOpL B a₁ a₂ τ) (linearSchemeOpS B a₁ a₂ τ) (w : H) ∈
      (B.posRpow s).domain :=
  ((isCfc_L hB hmB_pos hmB ha₁ ha₂ hτ).bivariateU hB hmB_pos hmB
    (isCfc_S hB hmB_pos hmB ha₁ ha₂ hτ) k).mem_posRpow w

/-- Exact fractional-power decomposition of $\tau B^s(U_k(L, S) w)$ for $w \in D(B^s)$:
$\tau B^s(U_k(L, S) w) = \frac{1}{a_1} U_k(L, S)(I - S)(B^{s-1} w) +
\frac{\tau(1 + \tau(a_2 / a_1))}{2} U_k(L, S)(I - S)(B^s w)$. -/
theorem posRpow_bivariateU_apply {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) (k : ℕ) {s : ℝ} (w : (B.posRpow s).domain) :
    let L := linearSchemeOpL B a₁ a₂ τ
    let S := linearSchemeOpS B a₁ a₂ τ
    let w_prev : (B.posRpow (s - 1)).domain :=
      ⟨(w : H), B.posRpow_domain_le hB hmB_pos hmB (by linarith) w.2⟩
    τ • B.posRpow s ⟨bivariateU k L S (w : H),
        bivariateU_linearSchemeOp_mem_posRpow_domain hB hmB_pos hmB ha₁ ha₂ hτ k w⟩ =
      (1 / a₁) • ((bivariateU k L S * (1 - S)) (B.posRpow (s - 1) w_prev)) +
        (τ * (1 + τ * (a₂ / a₁)) / 2) • ((bivariateU k L S * (1 - S)) (B.posRpow s w)) := by
  intro L S w_prev
  have hS := isCfc_S hB hmB_pos hmB ha₁ ha₂ hτ
  have hc := ((isCfc_L hB hmB_pos hmB ha₁ ha₂ hτ).bivariateU hB hmB_pos hmB hS k).mul
    ((isCfc_one hB hmB_pos hmB).sub hS)
  have hsplit : bivariateU k L S (w : H) =
      (1 / 2 : ℝ) • ((bivariateU k L S * L) (w_prev : H)) +
        ((1 + τ * (a₂ / a₁)) / 2) • ((bivariateU k L S * (1 - S)) (w : H)) := by
    have hm := congrArg (fun T : H →L[ℝ] H ↦ (bivariateU k L S * T) (w : H))
      (one_eq_half_linearSchemeOpL_add_one_sub_linearSchemeOpS hB hmB_pos hmB ha₁ ha₂ hτ)
    simpa only [mul_one, mul_add, mul_smul_comm, _root_.add_apply, _root_.smul_apply] using hm
  have hsub : (⟨bivariateU k L S (w : H),
      bivariateU_linearSchemeOp_mem_posRpow_domain hB hmB_pos hmB ha₁ ha₂ hτ k w⟩ :
      (B.posRpow s).domain) =
      (1 / 2 : ℝ) • ⟨(bivariateU k L S * L) (w_prev : H),
        bivariateU_linearSchemeOpL_mem_posRpow_domain hB hmB_pos hmB ha₁ ha₂ hτ k s w_prev⟩ +
      ((1 + τ * (a₂ / a₁)) / 2) • ⟨(bivariateU k L S * (1 - S)) (w : H), hc.mem_posRpow w⟩ :=
    Subtype.ext hsplit
  rw [hsub, (B.posRpow s).map_add, (B.posRpow s).map_smul, (B.posRpow s).map_smul,
    smul_add, smul_comm τ (1 / 2 : ℝ),
    posRpow_bivariateU_linearSchemeOpL_apply hB hmB_pos hmB ha₁ ha₂ hτ k s w_prev,
    hc.posRpow_apply w (hc.mem_posRpow w), smul_smul, smul_smul,
    show (1 / 2 : ℝ) * (2 / a₁) = 1 / a₁ by ring,
    show τ * ((1 + τ * (a₂ / a₁)) / 2) = τ * (1 + τ * (a₂ / a₁)) / 2 by ring]

end FunctionalCalculusOperators

/-! ### 3. Spectral Inclusion and Isometric Functional-Calculus Norm Bounds -/

section SpectralAndNormBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma stepFun_bounds_of_mem_spectrum {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) (hstab : 0 < 1 - τ * (a₂ / a₁))
    {z : ℝ} (hz : z ∈ _root_.spectrum ℝ B.posInv) :
    let a := a₂ / a₁
    0 ≤ stepFunL a₁ a₂ τ z ∧ stepFunL a₁ a₂ τ z ≤ 2 ∧
      -(1 - τ * a) / (1 + τ * a) ≤ stepFunS a₁ a₂ τ z ∧
      stepFunS a₁ a₂ τ z ≤ 1 ∧ stepFunL a₁ a₂ τ z ≤ 1 + stepFunS a₁ a₂ τ z := by
  intro a
  have hz0 : 0 ≤ z := (B.spectrum_posInv_subset hB hmB_pos hmB hz).1
  have hc0 : 0 < stepDenom a₁ a₂ τ := stepDenom_pos ha₁ ha₂ hτ
  have hden : 0 < z + stepDenom a₁ a₂ τ := by linarith
  have h1a : 0 < 1 + τ * a := by dsimp [a]; positivity
  have hc1_pos : 0 < stepNum a₁ a₂ τ := by
    rw [show stepNum a₁ a₂ τ = (τ / 2) * a₁ * (1 - τ * a) by
      dsimp [stepNum, a]; field_simp [ha₁.ne']]; positivity
  refine ⟨div_nonneg (by linarith) hden.le, (div_le_iff₀ hden).mpr (by linarith), ?_,
    (div_le_one hden).mpr (by linarith), ?_⟩
  · dsimp [stepFunS]; rw [div_le_div_iff₀ h1a hden]
    have hrel : stepNum a₁ a₂ τ * (1 + τ * a) = stepDenom a₁ a₂ τ * (1 - τ * a) := by
      dsimp [stepNum, stepDenom, a]; field_simp [ha₁.ne']
    nlinarith [mul_nonneg hz0 h1a.le, mul_nonneg hz0 hstab.le]
  · dsimp [stepFunL, stepFunS]; rw [one_add_div hden.ne', div_le_div_iff_of_pos_right hden]
    have hdiff : stepDenom a₁ a₂ τ - stepNum a₁ a₂ τ = τ ^ 2 * a₂ := by
      dsimp [stepDenom, stepNum]; ring
    nlinarith [hdiff, mul_pos (sq_pos_of_pos hτ) ha₂]

/-- The real spectrum of `linearSchemeOpL` lies in $[0, 2]$. -/
theorem spectrum_linearSchemeOpL_subset {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) :
    _root_.spectrum ℝ (linearSchemeOpL B a₁ a₂ τ) ⊆ Icc 0 2 := by
  rw [(isCfc_L hB hmB_pos hmB ha₁ ha₂ hτ).eq_cfc, cfc_map_spectrum (stepFunL a₁ a₂ τ) B.posInv
    (B.isSelfAdjoint_posInv hB hmB_pos hmB) (isCfc_L hB hmB_pos hmB ha₁ ha₂ hτ).cont]
  rintro _ ⟨z, hz, rfl⟩
  have hz0 : 0 ≤ z := (B.spectrum_posInv_subset hB hmB_pos hmB hz).1
  have hden := add_stepDenom_pos_of_mem_spectrum hB hmB_pos hmB ha₁ ha₂ hτ hz
  exact ⟨div_nonneg (by linarith) hden.le,
    (div_le_iff₀ hden).mpr (by linarith [stepDenom_pos ha₁ ha₂ hτ])⟩

/-- Sharp spectral inclusion for `linearSchemeOpS` under $1 - \tau (a_2 / a_1) > 0$:
$\sigma_{\mathbb{R}}(S) \subseteq
\bigl[-\frac{1 - \tau (a_2 / a_1)}{1 + \tau (a_2 / a_1)},\, 1\bigr] \subseteq [-1, 1]$. -/
theorem spectrum_linearSchemeOpS_subset {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) (hstab : 0 < 1 - τ * (a₂ / a₁)) :
    _root_.spectrum ℝ (linearSchemeOpS B a₁ a₂ τ) ⊆
      Icc (-(1 - τ * (a₂ / a₁)) / (1 + τ * (a₂ / a₁))) 1 := by
  rw [(isCfc_S hB hmB_pos hmB ha₁ ha₂ hτ).eq_cfc, cfc_map_spectrum (stepFunS a₁ a₂ τ) B.posInv
    (B.isSelfAdjoint_posInv hB hmB_pos hmB) (isCfc_S hB hmB_pos hmB ha₁ ha₂ hτ).cont]
  rintro _ ⟨z, hz, rfl⟩
  have hb := stepFun_bounds_of_mem_spectrum hB hmB_pos hmB ha₁ ha₂ hτ hstab hz
  exact ⟨hb.2.2.1, hb.2.2.2.1⟩

/-- Operator-norm bound $\|L\| \le 2$. -/
theorem norm_linearSchemeOpL_le {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) : ‖linearSchemeOpL B a₁ a₂ τ‖ ≤ 2 :=
  (isCfc_L hB hmB_pos hmB ha₁ ha₂ hτ).norm_le (by norm_num) fun z hz ↦ by
    have hz0 : 0 ≤ z := (B.spectrum_posInv_subset hB hmB_pos hmB hz).1
    have hden := add_stepDenom_pos_of_mem_spectrum hB hmB_pos hmB ha₁ ha₂ hτ hz
    dsimp [stepFunL]; rw [abs_of_nonneg (div_nonneg (by linarith) hden.le)]
    exact (div_le_iff₀ hden).mpr (by linarith [stepDenom_pos ha₁ ha₂ hτ])

/-- Sharp universal operator-norm bound
$\|U_k(L, S)(I - S)\| \le \frac{2}{1 + \tau (a_2 / a_1)} < 2$ valid for every coercive self-adjoint
operator $B$ with $1 - \tau (a_2 / a_1) > 0$. -/
theorem norm_bivariateU_mul_one_sub_linearSchemeOpS_le {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) (hstab : 0 < 1 - τ * (a₂ / a₁)) (k : ℕ) :
    ‖bivariateU k (linearSchemeOpL B a₁ a₂ τ) (linearSchemeOpS B a₁ a₂ τ) *
      (1 - linearSchemeOpS B a₁ a₂ τ)‖ ≤ 2 / (1 + τ * (a₂ / a₁)) := by
  let a := a₂ / a₁
  have h1a : 0 < 1 + τ * a := by dsimp [a]; positivity
  have hS := isCfc_S hB hmB_pos hmB ha₁ ha₂ hτ
  refine (((isCfc_L hB hmB_pos hmB ha₁ ha₂ hτ).bivariateU hB hmB_pos hmB hS k).mul
    ((isCfc_one hB hmB_pos hmB).sub hS)).norm_le (by positivity) fun z hz ↦ ?_
  obtain ⟨hx0, _, hy_lo, hy1, hxy⟩ :=
    stepFun_bounds_of_mem_spectrum hB hmB_pos hmB ha₁ ha₂ hτ hstab hz
  exact (abs_bivariateU_mul_one_sub_le_sub_lower k
    (div_nonpos_of_nonpos_of_nonneg (by linarith) h1a.le) hy_lo hy1
    (by rwa [abs_of_nonneg hx0])).trans_eq
    (by dsimp [a] at h1a ⊢; field_simp [ha₁.ne', h1a.ne']; ring)

/-- In the nonnegative-damping regime $0 \le S$, the unit operator-norm bound
$\|U_k(L, S)(I - S)\| \le 1$ holds verbatim. -/
theorem norm_bivariateU_mul_one_sub_linearSchemeOpS_le_one_of_nonneg {B : H →ₗ.[ℝ] H}
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    {a₁ a₂ τ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ)
    (hstab : 0 < 1 - τ * (a₂ / a₁)) (hS_nn : 0 ≤ linearSchemeOpS B a₁ a₂ τ) (k : ℕ) :
    ‖bivariateU k (linearSchemeOpL B a₁ a₂ τ) (linearSchemeOpS B a₁ a₂ τ) *
      (1 - linearSchemeOpS B a₁ a₂ τ)‖ ≤ 1 := by
  have hS := isCfc_S hB hmB_pos hmB ha₁ ha₂ hτ
  refine (((isCfc_L hB hmB_pos hmB ha₁ ha₂ hτ).bivariateU hB hmB_pos hmB hS k).mul
    ((isCfc_one hB hmB_pos hmB).sub hS)).norm_le zero_le_one fun z hz ↦ ?_
  have hy0 : 0 ≤ stepFunS a₁ a₂ τ z := by
    refine spectrum_nonneg_of_nonneg hS_nn ?_
    rw [hS.eq_cfc, cfc_map_spectrum _ _ (B.isSelfAdjoint_posInv hB hmB_pos hmB) hS.cont]
    exact ⟨z, hz, rfl⟩
  obtain ⟨hx0, _, _, hy1, hxy⟩ :=
    stepFun_bounds_of_mem_spectrum hB hmB_pos hmB ha₁ ha₂ hτ hstab hz
  exact abs_bivariateU_mul_one_sub_le_one k hy0 hy1 (by rwa [abs_of_nonneg hx0])

/-- Unconditional operator-norm bound $\|U_k(L, S) - S U_{k-1}(L, S)\| \le \sqrt{2}$. -/
theorem norm_bivariateU_sub_linearSchemeOpS_mul_prev_le {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) (hstab : 0 < 1 - τ * (a₂ / a₁)) (k : ℕ) :
    ‖bivariateU k (linearSchemeOpL B a₁ a₂ τ) (linearSchemeOpS B a₁ a₂ τ) -
      linearSchemeOpS B a₁ a₂ τ *
        bivariateUPrev k (linearSchemeOpL B a₁ a₂ τ) (linearSchemeOpS B a₁ a₂ τ)‖ ≤
      Real.sqrt 2 := by
  have hL := isCfc_L hB hmB_pos hmB ha₁ ha₂ hτ
  have hS := isCfc_S hB hmB_pos hmB ha₁ ha₂ hτ
  refine ((hL.bivariateU hB hmB_pos hmB hS k).sub
    (hS.mul (hL.bivariateUPrev hB hmB_pos hmB hS k))).norm_le (Real.sqrt_nonneg 2) fun z hz ↦ ?_
  obtain ⟨hx0, _, _, hy1, hxy⟩ :=
    stepFun_bounds_of_mem_spectrum hB hmB_pos hmB ha₁ ha₂ hτ hstab hz
  exact abs_bivariateU_sub_mul_prev_le_sqrt_two k hy1 hx0 hxy

/-- Unconditional operator-norm bound $\|U_k(L, S) - U_{k-1}(L, S)\| \le \sqrt{2}$. -/
theorem norm_bivariateU_sub_prev_le {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) (hstab : 0 < 1 - τ * (a₂ / a₁)) (k : ℕ) :
    ‖bivariateU k (linearSchemeOpL B a₁ a₂ τ) (linearSchemeOpS B a₁ a₂ τ) -
      bivariateUPrev k (linearSchemeOpL B a₁ a₂ τ) (linearSchemeOpS B a₁ a₂ τ)‖ ≤ Real.sqrt 2 := by
  have hL := isCfc_L hB hmB_pos hmB ha₁ ha₂ hτ
  have hS := isCfc_S hB hmB_pos hmB ha₁ ha₂ hτ
  refine ((hL.bivariateU hB hmB_pos hmB hS k).sub
    (hL.bivariateUPrev hB hmB_pos hmB hS k)).norm_le (Real.sqrt_nonneg 2) fun z hz ↦ ?_
  obtain ⟨hx0, _, _, hy1, hxy⟩ :=
    stepFun_bounds_of_mem_spectrum hB hmB_pos hmB ha₁ ha₂ hτ hstab hz
  exact abs_bivariateU_sub_prev_le_sqrt_two k hy1 hx0 hxy

end SpectralAndNormBounds

/-! ### 4. High-Order Fractional-Power and Forward-Difference A Priori Estimates -/

section APrioriEstimates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Initial forward-difference membership in `(B.posRpow (s - 1)).domain` from `D(B^s)` data. -/
theorem forwardDiff_mem_posRpow_sub_one {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {τ : ℝ} {u : ℕ → H} {s : ℝ}
    (hu0 : u 0 ∈ (B.posRpow s).domain) (hu1 : u 1 ∈ (B.posRpow s).domain) :
    forwardDiff τ u 0 ∈ (B.posRpow (s - 1)).domain :=
  B.posRpow_domain_le hB hmB_pos hmB (by linarith) (forwardDiff_mem hu1 hu0)

/-- Fractional-power regularity propagation: if $u_0, u_1 \in D(B^s)$ and
$f_1, \ldots, f_k \in D(B^{s-1})$, then $u_{k+1} \in D(B^s)$ for every $s \in \mathbb{R}$ and
$k + 1 \le n$. -/
theorem IsLinearThreeLayerSolution.mem_posRpow_domain {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ)
    {n : ℕ} {u f : ℕ → H} (hu : IsLinearThreeLayerSolution B a₁ a₂ τ n u f)
    {s : ℝ} (hu0 : u 0 ∈ (B.posRpow s).domain) (hu1 : u 1 ∈ (B.posRpow s).domain)
    {k : ℕ} (hk : k + 1 ≤ n) (hf : ∀ i ∈ Finset.Icc 1 k, f i ∈ (B.posRpow (s - 1)).domain) :
    u (k + 1) ∈ (B.posRpow s).domain := by
  rw [hu.eq_bivariateU_sub_init hB hmB_pos hmB ha₁ ha₂ hτ hk]
  have hL := isCfc_L hB hmB_pos hmB ha₁ ha₂ hτ
  have hS := isCfc_S hB hmB_pos hmB ha₁ ha₂ hτ
  refine (B.posRpow s).domain.add_mem ((B.posRpow s).domain.add_mem ?_ ?_) ?_
  · exact (B.posRpow s).domain.smul_mem τ
      (bivariateU_linearSchemeOp_mem_posRpow_domain hB hmB_pos hmB ha₁ ha₂ hτ k
        ⟨forwardDiff τ u 0, forwardDiff_mem hu1 hu0⟩)
  · exact ((hL.bivariateU hB hmB_pos hmB hS k).sub
      (hS.mul (hL.bivariateUPrev hB hmB_pos hmB hS k))).mem_posRpow ⟨u 0, hu0⟩
  · exact (B.posRpow s).domain.smul_mem (τ ^ 2 / 2) <|
      (B.posRpow s).domain.sum_mem fun i hi ↦
        bivariateU_linearSchemeOpL_mem_posRpow_domain hB hmB_pos hmB ha₁ ha₂ hτ (k - i) s
          ⟨f i, hf i hi⟩

/-- Fractional-power regularity of the forward difference: if $u_0, u_1 \in D(B^s)$ and
$f_1, \ldots, f_k \in D(B^s)$, then $\Delta u_k / \tau \in D(B^s)$ for all $s \in \mathbb{R}$ and
$k + 1 \le n$. -/
theorem IsLinearThreeLayerSolution.forwardDiff_mem_posRpow_domain {B : H →ₗ.[ℝ] H}
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    {a₁ a₂ τ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ)
    {n : ℕ} {u f : ℕ → H} (hu : IsLinearThreeLayerSolution B a₁ a₂ τ n u f)
    {s : ℝ} (hu0 : u 0 ∈ (B.posRpow s).domain) (hu1 : u 1 ∈ (B.posRpow s).domain)
    {k : ℕ} (hk : k + 1 ≤ n) (hf : ∀ i ∈ Finset.Icc 1 k, f i ∈ (B.posRpow s).domain) :
    forwardDiff τ u k ∈ (B.posRpow s).domain := by
  have hf_sub : ∀ i ∈ Finset.Icc 1 k, f i ∈ (B.posRpow (s - 1)).domain := fun i hi ↦
    B.posRpow_domain_le hB hmB_pos hmB (by linarith) (hf i hi)
  have hk0 : u k ∈ (B.posRpow s).domain := by
    cases k with
    | zero => exact hu0
    | succ m =>
      exact hu.mem_posRpow_domain hB hmB_pos hmB ha₁ ha₂ hτ hu0 hu1 (by omega) fun i hi ↦
        hf_sub i (Finset.Icc_subset_Icc_right (by omega) hi)
  exact forwardDiff_mem (hu.mem_posRpow_domain hB hmB_pos hmB ha₁ ha₂ hτ hu0 hu1 hk hf_sub) hk0

private lemma posRpow_bound_of_opNorm_le {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) (hstab : 0 < 1 - τ * (a₂ / a₁))
    {C : ℝ} (hC : ∀ j : ℕ, ‖bivariateU j (linearSchemeOpL B a₁ a₂ τ) (linearSchemeOpS B a₁ a₂ τ) *
      (1 - linearSchemeOpS B a₁ a₂ τ)‖ ≤ C)
    {n : ℕ} {u f : ℕ → H} (hu : IsLinearThreeLayerSolution B a₁ a₂ τ n u f)
    {s : ℝ} (hu0 : u 0 ∈ (B.posRpow s).domain) (hu1 : u 1 ∈ (B.posRpow s).domain)
    {k : ℕ} (hk : k + 1 ≤ n) (hf : ∀ i ∈ Finset.Icc 1 k, f i ∈ (B.posRpow (s - 1)).domain) :
    ‖B.posRpow s ⟨u (k + 1), hu.mem_posRpow_domain hB hmB_pos hmB ha₁ ha₂ hτ hu0 hu1 hk hf⟩‖ ≤
      Real.sqrt 2 * ‖B.posRpow s ⟨u 0, hu0⟩‖ +
        (C / a₁) * ‖B.posRpow (s - 1)
          ⟨forwardDiff τ u 0, forwardDiff_mem_posRpow_sub_one hB hmB_pos hmB hu0 hu1⟩‖ +
        (τ * (1 + τ * (a₂ / a₁)) * C / 2) *
          ‖B.posRpow s ⟨forwardDiff τ u 0, forwardDiff_mem hu1 hu0⟩‖ +
        (C * τ / a₁) * ∑ i ∈ (Finset.Icc 1 k).attach,
          ‖B.posRpow (s - 1) ⟨f i.1, hf i.1 i.2⟩‖ := by
  let L := linearSchemeOpL B a₁ a₂ τ
  let S := linearSchemeOpS B a₁ a₂ τ
  let d0 : (B.posRpow s).domain := ⟨forwardDiff τ u 0, forwardDiff_mem hu1 hu0⟩
  have hL := isCfc_L hB hmB_pos hmB ha₁ ha₂ hτ
  have hS := isCfc_S hB hmB_pos hmB ha₁ ha₂ hτ
  have hd_mem := bivariateU_linearSchemeOp_mem_posRpow_domain hB hmB_pos hmB ha₁ ha₂ hτ k d0
  have hc0 := (hL.bivariateU hB hmB_pos hmB hS k).sub
    (hS.mul (hL.bivariateUPrev hB hmB_pos hmB hS k))
  have hf_mem : ∀ i ∈ Finset.Icc 1 k, (bivariateU (k - i) L S * L) (f i) ∈ (B.posRpow s).domain :=
    fun i hi ↦ bivariateU_linearSchemeOpL_mem_posRpow_domain hB hmB_pos hmB ha₁ ha₂ hτ (k - i) s
      ⟨f i, hf i hi⟩
  have hsub : (⟨u (k + 1),
      hu.mem_posRpow_domain hB hmB_pos hmB ha₁ ha₂ hτ hu0 hu1 hk hf⟩ : (B.posRpow s).domain) =
      τ • ⟨bivariateU k L S (d0 : H), hd_mem⟩ +
        ⟨(bivariateU k L S - S * bivariateUPrev k L S) (u 0), hc0.mem_posRpow ⟨u 0, hu0⟩⟩ +
        (τ ^ 2 / 2) • ⟨∑ i ∈ Finset.Icc 1 k, (bivariateU (k - i) L S * L) (f i),
          (B.posRpow s).domain.sum_mem hf_mem⟩ :=
    Subtype.ext (hu.eq_bivariateU_sub_init hB hmB_pos hmB ha₁ ha₂ hτ hk)
  rw [hsub, (B.posRpow s).map_add, (B.posRpow s).map_add, (B.posRpow s).map_smul,
    (B.posRpow s).map_smul, pmap_sum_apply (B.posRpow s) (Finset.Icc 1 k) _ hf_mem]
  have hb_d0 : ‖τ • B.posRpow s ⟨bivariateU k L S (d0 : H), hd_mem⟩‖ ≤
      (C / a₁) * ‖B.posRpow (s - 1)
        ⟨forwardDiff τ u 0, forwardDiff_mem_posRpow_sub_one hB hmB_pos hmB hu0 hu1⟩‖ +
        (τ * (1 + τ * (a₂ / a₁)) * C / 2) * ‖B.posRpow s d0‖ := by
    rw [posRpow_bivariateU_apply hB hmB_pos hmB ha₁ ha₂ hτ k d0]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one ha₁)]
      exact (mul_norm_clm_apply_le (by positivity) (hC k) _).trans_eq (by ring)
    · have hc_pos : 0 < τ * (1 + τ * (a₂ / a₁)) / 2 := by positivity
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
      exact (mul_norm_clm_apply_le hc_pos.le (hC k) _).trans_eq (by ring)
  have hb_u0 : ‖B.posRpow s ⟨(bivariateU k L S - S * bivariateUPrev k L S) (u 0),
      hc0.mem_posRpow ⟨u 0, hu0⟩⟩‖ ≤ Real.sqrt 2 * ‖B.posRpow s ⟨u 0, hu0⟩‖ := by
    rw [hc0.posRpow_apply ⟨u 0, hu0⟩ (hc0.mem_posRpow ⟨u 0, hu0⟩)]
    simpa only [one_mul] using mul_norm_clm_apply_le zero_le_one
      (norm_bivariateU_sub_linearSchemeOpS_mul_prev_le hB hmB_pos hmB ha₁ ha₂ hτ hstab k) _
  have hb_sum : ‖(τ ^ 2 / 2) • ∑ i ∈ (Finset.Icc 1 k).attach,
      B.posRpow s ⟨(bivariateU (k - i.1) L S * L) (f i.1), hf_mem i.1 i.2⟩‖ ≤
      (C * τ / a₁) * ∑ i ∈ (Finset.Icc 1 k).attach, ‖B.posRpow (s - 1) ⟨f i.1, hf i.1 i.2⟩‖ := by
    have hsum_eq : (τ ^ 2 / 2) • ∑ i ∈ (Finset.Icc 1 k).attach,
        B.posRpow s ⟨(bivariateU (k - i.1) L S * L) (f i.1), hf_mem i.1 i.2⟩ =
        ∑ i ∈ (Finset.Icc 1 k).attach, (τ / a₁) • ((bivariateU (k - i.1) L S * (1 - S))
          (B.posRpow (s - 1) ⟨f i.1, hf i.1 i.2⟩)) := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (τ ^ 2 / 2 : ℝ) • B.posRpow s ⟨(bivariateU (k - i.1) L S * L) (f i.1), _⟩ =
          (τ / 2) • (τ • B.posRpow s ⟨(bivariateU (k - i.1) L S * L) (f i.1), _⟩) by
          rw [smul_smul]; congr 1; ring,
        posRpow_bivariateU_linearSchemeOpL_apply hB hmB_pos hmB ha₁ ha₂ hτ (k - i.1) s
          ⟨f i.1, hf i.1 i.2⟩, smul_smul]
      congr 1; ring
    rw [hsum_eq]; refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hτ ha₁)]
    exact (mul_norm_clm_apply_le (by positivity) (hC (k - i.1)) _).trans_eq (by ring)
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans <|
    (add_le_add (add_le_add hb_d0 hb_u0) hb_sum).trans_eq (by ring)

/-- Sharp universal fractional-power *a priori* estimate for the linear three-layer scheme valid for
all coercive self-adjoint $B$, all $s \in \mathbb{R}$, and all $k + 1 \le n$ under
$1 - \tau (a_2 / a_1) > 0$. -/
theorem linear_scheme_apriori_posRpow {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) (hstab : 0 < 1 - τ * (a₂ / a₁))
    {n : ℕ} {u f : ℕ → H} (hu : IsLinearThreeLayerSolution B a₁ a₂ τ n u f)
    {s : ℝ} (hu0 : u 0 ∈ (B.posRpow s).domain) (hu1 : u 1 ∈ (B.posRpow s).domain)
    {k : ℕ} (hk : k + 1 ≤ n) (hf : ∀ i ∈ Finset.Icc 1 k, f i ∈ (B.posRpow (s - 1)).domain) :
    let a := a₂ / a₁
    ‖B.posRpow s ⟨u (k + 1), hu.mem_posRpow_domain hB hmB_pos hmB ha₁ ha₂ hτ hu0 hu1 hk hf⟩‖ ≤
      Real.sqrt 2 * ‖B.posRpow s ⟨u 0, hu0⟩‖ +
        (2 / (a₁ * (1 + τ * a))) * ‖B.posRpow (s - 1)
          ⟨forwardDiff τ u 0, forwardDiff_mem_posRpow_sub_one hB hmB_pos hmB hu0 hu1⟩‖ +
        τ * ‖B.posRpow s ⟨forwardDiff τ u 0, forwardDiff_mem hu1 hu0⟩‖ +
        (2 * τ / (a₁ * (1 + τ * a))) * ∑ i ∈ (Finset.Icc 1 k).attach,
          ‖B.posRpow (s - 1) ⟨f i.1, hf i.1 i.2⟩‖ := by
  intro a
  have h1a : 0 < 1 + τ * a := by dsimp [a]; positivity
  refine (posRpow_bound_of_opNorm_le hB hmB_pos hmB ha₁ ha₂ hτ hstab
    (norm_bivariateU_mul_one_sub_linearSchemeOpS_le hB hmB_pos hmB ha₁ ha₂ hτ hstab)
    hu hu0 hu1 hk hf).trans_eq ?_
  have hc1 : (2 / (1 + τ * a)) / a₁ = 2 / (a₁ * (1 + τ * a)) := by field_simp [ha₁.ne', h1a.ne']
  have hc2 : τ * (1 + τ * a) * (2 / (1 + τ * a)) / 2 = τ := by field_simp [h1a.ne']
  have hc3 : (2 / (1 + τ * a)) * τ / a₁ = 2 * τ / (a₁ * (1 + τ * a)) := by
    field_simp [ha₁.ne', h1a.ne']
  dsimp [a] at hc1 hc2 hc3 ⊢; rw [hc1, hc2, hc3]

/-- Simplified-constant corollary of `linear_scheme_apriori_posRpow` with uniform $\tau$-independent
denominators $2 / a_1$, $\tau(1 + \tau(a_2 / a_1))$, and $2\tau / a_1$. -/
theorem linear_scheme_apriori_posRpow_le {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) (hstab : 0 < 1 - τ * (a₂ / a₁))
    {n : ℕ} {u f : ℕ → H} (hu : IsLinearThreeLayerSolution B a₁ a₂ τ n u f)
    {s : ℝ} (hu0 : u 0 ∈ (B.posRpow s).domain) (hu1 : u 1 ∈ (B.posRpow s).domain)
    {k : ℕ} (hk : k + 1 ≤ n) (hf : ∀ i ∈ Finset.Icc 1 k, f i ∈ (B.posRpow (s - 1)).domain) :
    ‖B.posRpow s ⟨u (k + 1), hu.mem_posRpow_domain hB hmB_pos hmB ha₁ ha₂ hτ hu0 hu1 hk hf⟩‖ ≤
      Real.sqrt 2 * ‖B.posRpow s ⟨u 0, hu0⟩‖ +
        (2 / a₁) * ‖B.posRpow (s - 1)
          ⟨forwardDiff τ u 0, forwardDiff_mem_posRpow_sub_one hB hmB_pos hmB hu0 hu1⟩‖ +
        τ * (1 + τ * (a₂ / a₁)) * ‖B.posRpow s ⟨forwardDiff τ u 0, forwardDiff_mem hu1 hu0⟩‖ +
        (2 * τ / a₁) * ∑ i ∈ (Finset.Icc 1 k).attach,
          ‖B.posRpow (s - 1) ⟨f i.1, hf i.1 i.2⟩‖ := by
  let a := a₂ / a₁
  have h1a : 1 ≤ 1 + τ * a := by linarith [mul_pos hτ (div_pos ha₂ ha₁)]
  have hc1 : 2 / (a₁ * (1 + τ * a)) ≤ 2 / a₁ :=
    div_le_div_of_nonneg_left zero_le_two ha₁ (le_mul_of_one_le_right ha₁.le h1a)
  have hc3 : 2 * τ / (a₁ * (1 + τ * a)) ≤ 2 * τ / a₁ :=
    div_le_div_of_nonneg_left (by positivity) ha₁ (le_mul_of_one_le_right ha₁.le h1a)
  exact (linear_scheme_apriori_posRpow hB hmB_pos hmB ha₁ ha₂ hτ hstab hu hu0 hu1 hk hf).trans <|
    add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)))
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hτ.le h1a) (norm_nonneg _)))
      (mul_le_mul_of_nonneg_right hc3 (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))

/-- Energy-norm ($s = 1 / 2$) specialization of `linear_scheme_apriori_posRpow`: requires no
domain restriction on $f_i \in H$ and bounds $B^{-1/2}$ by $m_B^{-1/2}$ on $H$. -/
theorem linear_scheme_apriori_posRpow_half {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) (hstab : 0 < 1 - τ * (a₂ / a₁))
    {n : ℕ} {u f : ℕ → H} (hu : IsLinearThreeLayerSolution B a₁ a₂ τ n u f)
    {k : ℕ} (hk : k + 1 ≤ n) :
    let hu0 := B.domain_le_posRpow_half hB hmB_pos hmB (hu.mem_domain_B (by omega : 0 ≤ n))
    let hu1 := B.domain_le_posRpow_half hB hmB_pos hmB (hu.mem_domain_B (by omega : 1 ≤ n))
    let huk := B.domain_le_posRpow_half hB hmB_pos hmB (hu.mem_domain_B hk)
    ‖B.posRpow (1 / 2) ⟨u (k + 1), huk⟩‖ ≤
      Real.sqrt 2 * ‖B.posRpow (1 / 2) ⟨u 0, hu0⟩‖ +
        (2 / (a₁ * (1 + τ * (a₂ / a₁)) * Real.sqrt mB)) * ‖forwardDiff τ u 0‖ +
        τ * ‖B.posRpow (1 / 2) ⟨forwardDiff τ u 0, forwardDiff_mem hu1 hu0⟩‖ +
        (2 * τ / (a₁ * (1 + τ * (a₂ / a₁)) * Real.sqrt mB)) * ∑ i ∈ Finset.Icc 1 k, ‖f i‖ := by
  intro hu0 hu1 huk
  let a := a₂ / a₁
  have hle0 : (1 / 2 : ℝ) - 1 ≤ 0 := by norm_num
  have hf_mem : ∀ i ∈ Finset.Icc 1 k, f i ∈ (B.posRpow ((1 / 2 : ℝ) - 1)).domain :=
    fun i _ ↦ B.mem_posRpow_domain_of_nonpos hle0 (f i)
  have hneg_le : ∀ w : (B.posRpow ((1 / 2 : ℝ) - 1)).domain,
      ‖B.posRpow ((1 / 2 : ℝ) - 1) w‖ ≤ (Real.sqrt mB)⁻¹ * ‖(w : H)‖ := fun w ↦ by
    rw [show (Real.sqrt mB)⁻¹ = mB ^ ((1 / 2 : ℝ) - 1) by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hmB_pos.le,
        ← Real.sqrt_eq_rpow]]
    exact B.norm_posRpow_apply_le_of_nonpos hB hmB_pos hmB hle0 w
  have hsum_le : ∑ i ∈ (Finset.Icc 1 k).attach,
      ‖B.posRpow ((1 / 2 : ℝ) - 1) ⟨f i.1, hf_mem i.1 i.2⟩‖ ≤
      (Real.sqrt mB)⁻¹ * ∑ i ∈ Finset.Icc 1 k, ‖f i‖ :=
    (Finset.sum_le_sum fun i _ ↦ hneg_le ⟨f i.1, hf_mem i.1 i.2⟩).trans_eq <|
      (Finset.sum_attach (Finset.Icc 1 k) (fun i ↦ (Real.sqrt mB)⁻¹ * ‖f i‖)).trans
        (Finset.mul_sum _ _ _).symm
  have h1a : 0 < 1 + τ * a := by dsimp [a]; positivity
  have hsmB : Real.sqrt mB ≠ 0 := (Real.sqrt_pos.mpr hmB_pos).ne'
  exact (linear_scheme_apriori_posRpow hB hmB_pos hmB ha₁ ha₂ hτ hstab hu hu0 hu1 hk hf_mem).trans
    (add_le_add (add_le_add (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left (hneg_le _) (by positivity)).trans_eq
        (by field_simp [ha₁.ne', h1a.ne', hsmB]))) le_rfl)
      ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
        (by field_simp [ha₁.ne', h1a.ne', hsmB])))

/-- Nonnegative-damping specialization ($0 \le S$): the unscaled fractional-power constants
$1 / a_1$, $\frac{\tau}{2}(1 + \tau(a_2 / a_1))$, and $\tau / a_1$ hold verbatim. -/
theorem linear_scheme_apriori_posRpow_of_nonneg {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ)
    (hstab : 0 < 1 - τ * (a₂ / a₁)) (hS_nn : 0 ≤ linearSchemeOpS B a₁ a₂ τ)
    {n : ℕ} {u f : ℕ → H} (hu : IsLinearThreeLayerSolution B a₁ a₂ τ n u f)
    {s : ℝ} (hu0 : u 0 ∈ (B.posRpow s).domain) (hu1 : u 1 ∈ (B.posRpow s).domain)
    {k : ℕ} (hk : k + 1 ≤ n) (hf : ∀ i ∈ Finset.Icc 1 k, f i ∈ (B.posRpow (s - 1)).domain) :
    ‖B.posRpow s ⟨u (k + 1), hu.mem_posRpow_domain hB hmB_pos hmB ha₁ ha₂ hτ hu0 hu1 hk hf⟩‖ ≤
      Real.sqrt 2 * ‖B.posRpow s ⟨u 0, hu0⟩‖ +
        (1 / a₁) * ‖B.posRpow (s - 1)
          ⟨forwardDiff τ u 0, forwardDiff_mem_posRpow_sub_one hB hmB_pos hmB hu0 hu1⟩‖ +
        (τ / 2) * (1 + τ * (a₂ / a₁)) *
          ‖B.posRpow s ⟨forwardDiff τ u 0, forwardDiff_mem hu1 hu0⟩‖ +
        (τ / a₁) * ∑ i ∈ (Finset.Icc 1 k).attach,
          ‖B.posRpow (s - 1) ⟨f i.1, hf i.1 i.2⟩‖ :=
  (posRpow_bound_of_opNorm_le hB hmB_pos hmB ha₁ ha₂ hτ hstab
    (norm_bivariateU_mul_one_sub_linearSchemeOpS_le_one_of_nonneg
      hB hmB_pos hmB ha₁ ha₂ hτ hstab hS_nn)
    hu hu0 hu1 hk hf).trans_eq (by ring)

private lemma posRpow_forwardDiff_bound_of_opNorm_le {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) (hstab : 0 < 1 - τ * (a₂ / a₁))
    {C : ℝ} (hC_nn : 0 ≤ C)
    (hC : ∀ j : ℕ, ‖bivariateU j (linearSchemeOpL B a₁ a₂ τ) (linearSchemeOpS B a₁ a₂ τ) *
      (1 - linearSchemeOpS B a₁ a₂ τ)‖ ≤ C)
    {n : ℕ} {u f : ℕ → H} (hu : IsLinearThreeLayerSolution B a₁ a₂ τ n u f)
    {s : ℝ} (hu0 : u 0 ∈ (B.posRpow s).domain) (hu1 : u 1 ∈ (B.posRpow s).domain)
    {k : ℕ} (hk : k + 1 ≤ n) (hf : ∀ i ∈ Finset.Icc 1 k, f i ∈ (B.posRpow s).domain) :
    ‖B.posRpow s ⟨forwardDiff τ u k,
        hu.forwardDiff_mem_posRpow_domain hB hmB_pos hmB ha₁ ha₂ hτ hu0 hu1 hk hf⟩‖ ≤
      ((a₂ / a₁) * C) * ‖B.posRpow s ⟨u 0, hu0⟩‖ +
        Real.sqrt 2 * ‖B.posRpow s ⟨forwardDiff τ u 0, forwardDiff_mem hu1 hu0⟩‖ +
        Real.sqrt 2 * τ * ∑ i ∈ (Finset.Icc 1 k).attach, ‖B.posRpow s ⟨f i.1, hf i.1 i.2⟩‖ := by
  let L := linearSchemeOpL B a₁ a₂ τ
  let S := linearSchemeOpS B a₁ a₂ τ
  let d0 : (B.posRpow s).domain := ⟨forwardDiff τ u 0, forwardDiff_mem hu1 hu0⟩
  have hL := isCfc_L hB hmB_pos hmB ha₁ ha₂ hτ
  have hS := isCfc_S hB hmB_pos hmB ha₁ ha₂ hτ
  have hc0 := ((hL.sub hS).sub (isCfc_one hB hmB_pos hmB)).mul
    (hL.bivariateUPrev hB hmB_pos hmB hS k)
  have hcd := (hL.bivariateU hB hmB_pos hmB hS k).sub (hL.bivariateUPrev hB hmB_pos hmB hS k)
  have hcF : ∀ j, IsCfc B ((bivariateU j L S - bivariateUPrev j L S) * L) _ := fun j ↦
    ((hL.bivariateU hB hmB_pos hmB hS j).sub (hL.bivariateUPrev hB hmB_pos hmB hS j)).mul hL
  have hf_mem : ∀ i ∈ Finset.Icc 1 k,
      ((bivariateU (k - i) L S - bivariateUPrev (k - i) L S) * L) (f i) ∈ (B.posRpow s).domain :=
    fun i hi ↦ (hcF (k - i)).mem_posRpow ⟨f i, hf i hi⟩
  have hsub : (⟨forwardDiff τ u k,
      hu.forwardDiff_mem_posRpow_domain hB hmB_pos hmB ha₁ ha₂ hτ hu0 hu1 hk hf⟩ :
      (B.posRpow s).domain) =
      τ⁻¹ • ⟨((L - S - 1) * bivariateUPrev k L S) (u 0), hc0.mem_posRpow ⟨u 0, hu0⟩⟩ +
        ⟨(bivariateU k L S - bivariateUPrev k L S) (d0 : H), hcd.mem_posRpow d0⟩ +
        (τ / 2) • ⟨∑ i ∈ Finset.Icc 1 k,
            ((bivariateU (k - i) L S - bivariateUPrev (k - i) L S) * L) (f i),
          (B.posRpow s).domain.sum_mem hf_mem⟩ :=
    Subtype.ext (hu.forwardDiff_eq_bivariateU hB hmB_pos hmB ha₁ ha₂ hτ hk)
  rw [hsub, (B.posRpow s).map_add, (B.posRpow s).map_add, (B.posRpow s).map_smul,
    (B.posRpow s).map_smul, pmap_sum_apply (B.posRpow s) (Finset.Icc 1 k) _ hf_mem]
  have hb_u0 : ‖τ⁻¹ • B.posRpow s ⟨((L - S - 1) * bivariateUPrev k L S) (u 0),
      hc0.mem_posRpow ⟨u 0, hu0⟩⟩‖ ≤ ((a₂ / a₁) * C) * ‖B.posRpow s ⟨u 0, hu0⟩‖ := by
    rw [hc0.posRpow_apply ⟨u 0, hu0⟩ (hc0.mem_posRpow ⟨u 0, hu0⟩), ← _root_.smul_apply]
    have hop : ‖τ⁻¹ • ((L - S - 1) * bivariateUPrev k L S)‖ ≤ (a₂ / a₁) * C := by
      cases k with
      | zero =>
        rw [bivariateUPrev_zero, mul_zero, smul_zero, norm_zero]
        exact mul_nonneg (div_pos ha₂ ha₁).le hC_nn
      | succ m =>
        have hLS := commute_linearSchemeOpL_linearSchemeOpS B a₁ a₂ τ
        have hc1S : Commute (1 - S) (bivariateU m L S) :=
          commute_bivariateU_right ((Commute.one_left L).sub_left hLS.symm)
            ((Commute.one_left S).sub_left (Commute.refl S)) m
        rw [bivariateUPrev_succ,
          linearSchemeOpL_sub_linearSchemeOpS_sub_one hB hmB_pos hmB ha₁ ha₂ hτ,
          neg_smul, neg_mul, smul_mul_assoc, hc1S.eq, smul_neg, norm_neg, smul_smul,
          inv_mul_cancel_left₀ hτ.ne', norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ha₂ ha₁)]
        exact mul_le_mul_of_nonneg_left (hC m) (div_pos ha₂ ha₁).le
    simpa only [one_mul] using mul_norm_clm_apply_le zero_le_one hop (B.posRpow s ⟨u 0, hu0⟩)
  have hb_d0 : ‖B.posRpow s ⟨(bivariateU k L S - bivariateUPrev k L S) (d0 : H),
      hcd.mem_posRpow d0⟩‖ ≤ Real.sqrt 2 * ‖B.posRpow s d0‖ := by
    rw [hcd.posRpow_apply d0 (hcd.mem_posRpow d0)]
    simpa only [one_mul] using mul_norm_clm_apply_le zero_le_one
      (norm_bivariateU_sub_prev_le hB hmB_pos hmB ha₁ ha₂ hτ hstab k) (B.posRpow s d0)
  have hb_sum : ‖(τ / 2) • ∑ i ∈ (Finset.Icc 1 k).attach,
      B.posRpow s ⟨((bivariateU (k - i.1) L S - bivariateUPrev (k - i.1) L S) * L) (f i.1),
        hf_mem i.1 i.2⟩‖ ≤
      Real.sqrt 2 * τ * ∑ i ∈ (Finset.Icc 1 k).attach, ‖B.posRpow s ⟨f i.1, hf i.1 i.2⟩‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hτ)]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    have hterm : ∀ i ∈ (Finset.Icc 1 k).attach,
        ‖B.posRpow s ⟨((bivariateU (k - i.1) L S - bivariateUPrev (k - i.1) L S) * L) (f i.1),
          hf_mem i.1 i.2⟩‖ ≤ (Real.sqrt 2 * 2) * ‖B.posRpow s ⟨f i.1, hf i.1 i.2⟩‖ := fun i _ ↦ by
      rw [(hcF (k - i.1)).posRpow_apply ⟨f i.1, hf i.1 i.2⟩ (hf_mem i.1 i.2)]
      have hmul_op : ‖(bivariateU (k - i.1) L S - bivariateUPrev (k - i.1) L S) * L‖ ≤
          Real.sqrt 2 * 2 :=
        (norm_mul_le _ _).trans (mul_le_mul
          (norm_bivariateU_sub_prev_le hB hmB_pos hmB ha₁ ha₂ hτ hstab (k - i.1))
          (norm_linearSchemeOpL_le hB hmB_pos hmB ha₁ ha₂ hτ) (norm_nonneg L) (Real.sqrt_nonneg 2))
      simpa only [one_mul] using mul_norm_clm_apply_le zero_le_one hmul_op _
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)).trans_eq
      (by rw [← Finset.mul_sum]; ring)
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add hb_u0 hb_d0) hb_sum)

/-- Sharp fractional-power forward-difference *a priori* estimate for all $s \in \mathbb{R}$ and
$k + 1 \le n$ under $1 - \tau (a_2 / a_1) > 0$. -/
theorem linear_scheme_apriori_posRpow_forwardDiff {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) (hstab : 0 < 1 - τ * (a₂ / a₁))
    {n : ℕ} {u f : ℕ → H} (hu : IsLinearThreeLayerSolution B a₁ a₂ τ n u f)
    {s : ℝ} (hu0 : u 0 ∈ (B.posRpow s).domain) (hu1 : u 1 ∈ (B.posRpow s).domain)
    {k : ℕ} (hk : k + 1 ≤ n) (hf : ∀ i ∈ Finset.Icc 1 k, f i ∈ (B.posRpow s).domain) :
    let a := a₂ / a₁
    ‖B.posRpow s ⟨forwardDiff τ u k,
        hu.forwardDiff_mem_posRpow_domain hB hmB_pos hmB ha₁ ha₂ hτ hu0 hu1 hk hf⟩‖ ≤
      (2 * a / (1 + τ * a)) * ‖B.posRpow s ⟨u 0, hu0⟩‖ +
        Real.sqrt 2 * ‖B.posRpow s ⟨forwardDiff τ u 0, forwardDiff_mem hu1 hu0⟩‖ +
        Real.sqrt 2 * τ * ∑ i ∈ (Finset.Icc 1 k).attach, ‖B.posRpow s ⟨f i.1, hf i.1 i.2⟩‖ := by
  intro a
  exact (posRpow_forwardDiff_bound_of_opNorm_le hB hmB_pos hmB ha₁ ha₂ hτ hstab
    (C := 2 / (1 + τ * a)) (by dsimp [a]; positivity)
    (norm_bivariateU_mul_one_sub_linearSchemeOpS_le hB hmB_pos hmB ha₁ ha₂ hτ hstab)
    hu hu0 hu1 hk hf).trans_eq (by dsimp [a]; ring)

/-- Simplified-constant corollary of `linear_scheme_apriori_posRpow_forwardDiff` with leading
coefficient $2(a_2 / a_1)$. -/
theorem linear_scheme_apriori_posRpow_forwardDiff_le {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) (hstab : 0 < 1 - τ * (a₂ / a₁))
    {n : ℕ} {u f : ℕ → H} (hu : IsLinearThreeLayerSolution B a₁ a₂ τ n u f)
    {s : ℝ} (hu0 : u 0 ∈ (B.posRpow s).domain) (hu1 : u 1 ∈ (B.posRpow s).domain)
    {k : ℕ} (hk : k + 1 ≤ n) (hf : ∀ i ∈ Finset.Icc 1 k, f i ∈ (B.posRpow s).domain) :
    ‖B.posRpow s ⟨forwardDiff τ u k,
        hu.forwardDiff_mem_posRpow_domain hB hmB_pos hmB ha₁ ha₂ hτ hu0 hu1 hk hf⟩‖ ≤
      (2 * (a₂ / a₁)) * ‖B.posRpow s ⟨u 0, hu0⟩‖ +
        Real.sqrt 2 * ‖B.posRpow s ⟨forwardDiff τ u 0, forwardDiff_mem hu1 hu0⟩‖ +
        Real.sqrt 2 * τ * ∑ i ∈ (Finset.Icc 1 k).attach, ‖B.posRpow s ⟨f i.1, hf i.1 i.2⟩‖ := by
  have hc : 2 * (a₂ / a₁) / (1 + τ * (a₂ / a₁)) ≤ 2 * (a₂ / a₁) :=
    div_le_self (by positivity) (by linarith [mul_pos hτ (div_pos ha₂ ha₁)])
  exact (linear_scheme_apriori_posRpow_forwardDiff hB hmB_pos hmB ha₁ ha₂ hτ hstab
    hu hu0 hu1 hk hf).trans <|
    add_le_add (add_le_add (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) le_rfl) le_rfl

/-- Nonnegative-damping specialization ($0 \le S$) of the fractional-power forward-difference
estimate with literal leading constant $a_2 / a_1$. -/
theorem linear_scheme_apriori_posRpow_forwardDiff_of_nonneg {B : H →ₗ.[ℝ] H}
    (hB : IsSelfAdjoint B) {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB)
    {a₁ a₂ τ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ)
    (hstab : 0 < 1 - τ * (a₂ / a₁)) (hS_nn : 0 ≤ linearSchemeOpS B a₁ a₂ τ)
    {n : ℕ} {u f : ℕ → H} (hu : IsLinearThreeLayerSolution B a₁ a₂ τ n u f)
    {s : ℝ} (hu0 : u 0 ∈ (B.posRpow s).domain) (hu1 : u 1 ∈ (B.posRpow s).domain)
    {k : ℕ} (hk : k + 1 ≤ n) (hf : ∀ i ∈ Finset.Icc 1 k, f i ∈ (B.posRpow s).domain) :
    ‖B.posRpow s ⟨forwardDiff τ u k,
        hu.forwardDiff_mem_posRpow_domain hB hmB_pos hmB ha₁ ha₂ hτ hu0 hu1 hk hf⟩‖ ≤
      (a₂ / a₁) * ‖B.posRpow s ⟨u 0, hu0⟩‖ +
        Real.sqrt 2 * ‖B.posRpow s ⟨forwardDiff τ u 0, forwardDiff_mem hu1 hu0⟩‖ +
        Real.sqrt 2 * τ * ∑ i ∈ (Finset.Icc 1 k).attach, ‖B.posRpow s ⟨f i.1, hf i.1 i.2⟩‖ := by
  simpa using posRpow_forwardDiff_bound_of_opNorm_le hB hmB_pos hmB ha₁ ha₂ hτ hstab zero_le_one
    (norm_bivariateU_mul_one_sub_linearSchemeOpS_le_one_of_nonneg
      hB hmB_pos hmB ha₁ ha₂ hτ hstab hS_nn)
    hu hu0 hu1 hk hf

/-- Sharp universal forward-difference *a priori* estimate
$\|\Delta u_k / \tau\| \le \frac{2(a_2 / a_1)}{1 + \tau(a_2 / a_1)} \|u_0\| +
\sqrt{2}\|\Delta u_0 / \tau\| + \sqrt{2}\tau \sum_{i=1}^k \|f_i\|$ for all $k + 1 \le n$. -/
theorem linear_scheme_apriori_forwardDiff {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) (hstab : 0 < 1 - τ * (a₂ / a₁))
    {n : ℕ} {u f : ℕ → H} (hu : IsLinearThreeLayerSolution B a₁ a₂ τ n u f)
    {k : ℕ} (hk : k + 1 ≤ n) :
    let a := a₂ / a₁
    ‖forwardDiff τ u k‖ ≤ (2 * a / (1 + τ * a)) * ‖u 0‖ +
      Real.sqrt 2 * ‖forwardDiff τ u 0‖ + Real.sqrt 2 * τ * ∑ i ∈ Finset.Icc 1 k, ‖f i‖ := by
  intro a
  have h0_mem : ∀ x : H, x ∈ (B.posRpow 0).domain := B.mem_posRpow_domain_of_nonpos le_rfl
  have hbase := linear_scheme_apriori_posRpow_forwardDiff hB hmB_pos hmB ha₁ ha₂ hτ hstab hu
    (h0_mem (u 0)) (h0_mem (u 1)) hk (fun i _ ↦ h0_mem (f i))
  simp only [B.posRpow_zero_apply] at hbase
  rwa [Finset.sum_attach (Finset.Icc 1 k) (fun i ↦ ‖f i‖)] at hbase

/-- Simplified-constant corollary of `linear_scheme_apriori_forwardDiff` with leading coefficient
$2(a_2 / a_1)$. -/
theorem linear_scheme_apriori_forwardDiff_le {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B) {mB : ℝ}
    (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) (hstab : 0 < 1 - τ * (a₂ / a₁))
    {n : ℕ} {u f : ℕ → H} (hu : IsLinearThreeLayerSolution B a₁ a₂ τ n u f)
    {k : ℕ} (hk : k + 1 ≤ n) :
    ‖forwardDiff τ u k‖ ≤ (2 * (a₂ / a₁)) * ‖u 0‖ +
      Real.sqrt 2 * ‖forwardDiff τ u 0‖ + Real.sqrt 2 * τ * ∑ i ∈ Finset.Icc 1 k, ‖f i‖ := by
  have hc : 2 * (a₂ / a₁) / (1 + τ * (a₂ / a₁)) ≤ 2 * (a₂ / a₁) :=
    div_le_self (by positivity) (by linarith [mul_pos hτ (div_pos ha₂ ha₁)])
  exact (linear_scheme_apriori_forwardDiff hB hmB_pos hmB ha₁ ha₂ hτ hstab hu hk).trans <|
    add_le_add (add_le_add (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) le_rfl) le_rfl

/-- Nonnegative-damping specialization ($0 \le S$) of the forward-difference estimate with literal
leading constant $a_2 / a_1$. -/
theorem linear_scheme_apriori_forwardDiff_of_nonneg {B : H →ₗ.[ℝ] H} (hB : IsSelfAdjoint B)
    {mB : ℝ} (hmB_pos : 0 < mB) (hmB : B.HasLowerBound mB) {a₁ a₂ τ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ)
    (hstab : 0 < 1 - τ * (a₂ / a₁)) (hS_nn : 0 ≤ linearSchemeOpS B a₁ a₂ τ)
    {n : ℕ} {u f : ℕ → H} (hu : IsLinearThreeLayerSolution B a₁ a₂ τ n u f)
    {k : ℕ} (hk : k + 1 ≤ n) :
    ‖forwardDiff τ u k‖ ≤ (a₂ / a₁) * ‖u 0‖ +
      Real.sqrt 2 * ‖forwardDiff τ u 0‖ + Real.sqrt 2 * τ * ∑ i ∈ Finset.Icc 1 k, ‖f i‖ := by
  have h0_mem : ∀ x : H, x ∈ (B.posRpow 0).domain := B.mem_posRpow_domain_of_nonpos le_rfl
  have hbase := linear_scheme_apriori_posRpow_forwardDiff_of_nonneg hB hmB_pos hmB ha₁ ha₂ hτ
    hstab hS_nn hu (h0_mem (u 0)) (h0_mem (u 1)) hk (fun i _ ↦ h0_mem (f i))
  simp only [B.posRpow_zero_apply] at hbase
  rwa [Finset.sum_attach (Finset.Icc 1 k) (fun i ↦ ‖f i‖)] at hbase

end APrioriEstimates

/-! ### 5. Infinite-Dimensional Counterexamples and Asymptotic Sharpness on `ℓ²(ℕ, ℝ)` -/

section CounterexamplesAndSharpness

private abbrev l2Seq := lp (fun _ : ℕ ↦ ℝ) 2
private def modeVec (m : ℕ) : l2Seq := lp.single (E := fun _ : ℕ ↦ ℝ) 2 m 1
private lemma norm_modeVec (m : ℕ) : ‖modeVec m‖ = 1 := by
  rw [modeVec, lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < 2) m (1 : ℝ)]
  norm_num
private lemma modeVec_mem_domain (m : ℕ) : modeVec m ∈ natSqShiftDiag.domain :=
  single_mem_natSqShiftDiag_domain m
private lemma natSqShiftDiag_smul_modeVec (m : ℕ) (c : ℝ) :
    natSqShiftDiag ⟨c • modeVec m, natSqShiftDiag.domain.smul_mem c (modeVec_mem_domain m)⟩ =
      (c * ((m + 1 : ℝ) ^ 2)) • modeVec m := by
  have hsub : (⟨c • modeVec m,
      natSqShiftDiag.domain.smul_mem c (modeVec_mem_domain m)⟩ : natSqShiftDiag.domain) =
      c • ⟨lp.single (E := fun _ : ℕ ↦ ℝ) 2 m 1, single_mem_natSqShiftDiag_domain m⟩ := rfl
  rw [hsub, natSqShiftDiag.map_smul, natSqShiftDiag_single m, smul_smul]; rfl

private lemma isLinearThreeLayerSolution_modeVec {a₁ a₂ τ : ℝ} (m : ℕ) (α φ : ℕ → ℝ)
    (hstep : (τ ^ 2)⁻¹ * (α 2 - 2 * α 1 + α 0) +
      a₁ * ((2 * τ)⁻¹ * (α 2 - α 0) * ((m + 1 : ℝ) ^ 2)) +
      a₂ * ((2 : ℝ)⁻¹ * (α 2 + α 0) * ((m + 1 : ℝ) ^ 2)) = φ 1) :
    IsLinearThreeLayerSolution natSqShiftDiag a₁ a₂ τ 2
      (fun k ↦ α k • modeVec m) (fun k ↦ φ k • modeVec m) := by
  let u : ℕ → l2Seq := fun k ↦ α k • modeVec m
  have huB : ∀ k ≤ 2, u k ∈ natSqShiftDiag.domain :=
    fun k _ ↦ natSqShiftDiag.domain.smul_mem (α k) (modeVec_mem_domain m)
  refine IsLinearThreeLayerSolution.mk_of_mem_domain_B huB fun k hk₁ hk₂ ↦ ?_
  obtain rfl : k = 1 := by omega
  have hsec : secondDiff τ u 1 = ((τ ^ 2)⁻¹ * (α 2 - 2 * α 1 + α 0)) • modeVec m := by
    dsimp [u]; rw [secondDiff_def, two_nsmul]; module
  have hcd : natSqShiftDiag ⟨centralDiff τ u 1,
      centralDiff_mem (huB 2 (by omega)) (huB 0 (by omega))⟩ =
      ((2 * τ)⁻¹ * (α 2 - α 0) * ((m + 1 : ℝ) ^ 2)) • modeVec m := by
    have hs : (⟨centralDiff τ u 1,
        centralDiff_mem (huB 2 (by omega)) (huB 0 (by omega))⟩ : natSqShiftDiag.domain) =
        ⟨((2 * τ)⁻¹ * (α 2 - α 0)) • modeVec m,
          natSqShiftDiag.domain.smul_mem _ (modeVec_mem_domain m)⟩ :=
      Subtype.ext (by dsimp [u]; rw [centralDiff_def]; module)
    rw [hs, natSqShiftDiag_smul_modeVec]
  have hsa : natSqShiftDiag ⟨symAvg u 1, symAvg_mem (huB 2 (by omega)) (huB 0 (by omega))⟩ =
      ((2 : ℝ)⁻¹ * (α 2 + α 0) * ((m + 1 : ℝ) ^ 2)) • modeVec m := by
    have hs : (⟨symAvg u 1,
        symAvg_mem (huB 2 (by omega)) (huB 0 (by omega))⟩ : natSqShiftDiag.domain) =
        ⟨((2 : ℝ)⁻¹ * (α 2 + α 0)) • modeVec m,
          natSqShiftDiag.domain.smul_mem _ (modeVec_mem_domain m)⟩ :=
      Subtype.ext (by dsimp [u]; rw [symAvg_def]; module)
    rw [hs, natSqShiftDiag_smul_modeVec]
  rw [hsec, hcd, hsa, smul_smul, smul_smul, ← add_smul, ← add_smul, hstep]

private lemma tendsto_mul_sq_div_one_add {C D : ℝ} (hD : 0 < D) :
    Tendsto (fun m : ℕ ↦ C * ((m + 1 : ℝ) ^ 2) / (1 + D * ((m + 1 : ℝ) ^ 2)))
      atTop (𝓝 (C / D)) := by
  have hlin : Tendsto (fun m : ℕ ↦ (m + 1 : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hden_top : Tendsto (fun m : ℕ ↦ 1 + D * ((m + 1 : ℝ) ^ 2)) atTop atTop :=
    tendsto_const_nhds.add_atTop (Tendsto.const_mul_atTop hD
      (by simpa only [sq] using hlin.atTop_mul_atTop₀ hlin))
  have hlim : Tendsto (fun m : ℕ ↦ C / D - (C / D) * (1 + D * ((m + 1 : ℝ) ^ 2))⁻¹)
      atTop (𝓝 (C / D - (C / D) * 0)) :=
    tendsto_const_nhds.sub ((tendsto_inv_atTop_zero.comp hden_top).const_mul (C / D))
  rw [mul_zero, sub_zero] at hlim
  refine hlim.congr fun m ↦ ?_
  have hden_pos : 0 < 1 + D * ((m + 1 : ℝ) ^ 2) := by positivity
  field_simp [hD.ne', hden_pos.ne']; ring

/-- Infinite-dimensional counterexample on `lp (fun _ : ℕ ↦ ℝ) 2` with the unbounded coercive
self-adjoint operator `natSqShiftDiag`: at $a_1 = 2$, $a_2 = 1$, $\tau = 1$
($1 - \tau (a_2 / a_1) = 1 / 2 > 0$), $n = 2$, $k = 1$, $s = 1$, and $u_0 = u_1 = 0$, the unscaled
forcing coefficient $\tau / a_1 = 1 / 2$ fails ($\|B^1 u_2\| = 18 / 29 > 1 / 2$). -/
theorem linear_scheme_literal_posRpow_counterexample :
    ∃ u f : ℕ → lp (fun _ : ℕ ↦ ℝ) 2,
      IsLinearThreeLayerSolution natSqShiftDiag 2 1 1 2 u f ∧ u 0 = 0 ∧ u 1 = 0 ∧
      ∃ (hu0 : u 0 ∈ (natSqShiftDiag.posRpow 1).domain)
        (hu1 : u 1 ∈ (natSqShiftDiag.posRpow 1).domain)
        (hu2 : u 2 ∈ (natSqShiftDiag.posRpow 1).domain),
        let h0_mem : ∀ w : lp (fun _ : ℕ ↦ ℝ) 2, w ∈ (natSqShiftDiag.posRpow 0).domain :=
          natSqShiftDiag.mem_posRpow_domain_of_nonpos le_rfl
        Real.sqrt 2 * ‖natSqShiftDiag.posRpow 1 ⟨u 0, hu0⟩‖ +
          (1 / (2 : ℝ)) * ‖natSqShiftDiag.posRpow 0 ⟨forwardDiff 1 u 0, h0_mem _⟩‖ +
          ((1 : ℝ) / 2) * (1 + 1 * ((1 : ℝ) / 2)) *
            ‖natSqShiftDiag.posRpow 1 ⟨forwardDiff 1 u 0, forwardDiff_mem hu1 hu0⟩‖ +
          (1 / (2 : ℝ)) * ∑ i ∈ Finset.Icc 1 1,
            ‖natSqShiftDiag.posRpow 0 ⟨f i, h0_mem (f i)⟩‖ <
        ‖natSqShiftDiag.posRpow 1 ⟨u 2, hu2⟩‖ := by
  let α : ℕ → ℝ := fun k ↦ if k = 2 then (2 / 29 : ℝ) else 0
  let φ : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 0
  let u : ℕ → l2Seq := fun k ↦ α k • modeVec 2
  let f : ℕ → l2Seq := fun k ↦ φ k • modeVec 2
  have hsol : IsLinearThreeLayerSolution natSqShiftDiag 2 1 1 2 u f :=
    isLinearThreeLayerSolution_modeVec 2 α φ (by dsimp [α, φ]; norm_num)
  have hu0_eq : u 0 = 0 := by simp [u, α]
  have hu1_eq : u 1 = 0 := by simp [u, α]
  have heq1 := natSqShiftDiag.posRpow_one_eq_self isSelfAdjoint_natSqShiftDiag zero_lt_one
    hasLowerBound_natSqShiftDiag
  have hdom1 := natSqShiftDiag.posRpow_one_domain isSelfAdjoint_natSqShiftDiag zero_lt_one
    hasLowerBound_natSqShiftDiag
  have hu0_mem : u 0 ∈ (natSqShiftDiag.posRpow 1).domain :=
    hu0_eq ▸ (natSqShiftDiag.posRpow 1).domain.zero_mem
  have hu1_mem : u 1 ∈ (natSqShiftDiag.posRpow 1).domain :=
    hu1_eq ▸ (natSqShiftDiag.posRpow 1).domain.zero_mem
  have hu2_B : u 2 ∈ natSqShiftDiag.domain := hsol.mem_domain_B le_rfl
  have hu2_mem : u 2 ∈ (natSqShiftDiag.posRpow 1).domain := hdom1.symm ▸ hu2_B
  refine ⟨u, f, hsol, hu0_eq, hu1_eq, hu0_mem, hu1_mem, hu2_mem, ?_⟩
  intro h0_mem
  have hd0 : forwardDiff 1 u 0 = 0 := by simp [forwardDiff_def, hu0_eq, hu1_eq]
  have hu0_norm : ‖natSqShiftDiag.posRpow 1 ⟨u 0, hu0_mem⟩‖ = 0 := by
    rw [show (⟨u 0, hu0_mem⟩ : (natSqShiftDiag.posRpow 1).domain) = 0 from Subtype.ext hu0_eq,
      (natSqShiftDiag.posRpow 1).map_zero, norm_zero]
  have hd0_norm1 : ‖natSqShiftDiag.posRpow 1
      ⟨forwardDiff 1 u 0, forwardDiff_mem hu1_mem hu0_mem⟩‖ = 0 := by
    rw [show (⟨forwardDiff 1 u 0, _⟩ : (natSqShiftDiag.posRpow 1).domain) = 0 from Subtype.ext hd0,
      (natSqShiftDiag.posRpow 1).map_zero, norm_zero]
  have hu2_norm : ‖natSqShiftDiag.posRpow 1 ⟨u 2, hu2_mem⟩‖ = 18 / 29 := by
    have hc : natSqShiftDiag.posRpow 1 ⟨u 2, hu2_mem⟩ = natSqShiftDiag ⟨u 2, hu2_B⟩ := by
      revert hu2_mem; rw [heq1]; intro _; rfl
    rw [hc, show (⟨u 2, hu2_B⟩ : natSqShiftDiag.domain) =
        ⟨(2 / 29 : ℝ) • modeVec 2, natSqShiftDiag.domain.smul_mem _ (modeVec_mem_domain 2)⟩ from
        Subtype.ext (by simp [u, α]),
      natSqShiftDiag_smul_modeVec, norm_smul, norm_modeVec, mul_one, Real.norm_eq_abs]; norm_num
  have hf1_norm : ‖f 1‖ = 1 := by dsimp [f, φ]; rw [one_smul, norm_modeVec]
  rw [show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton,
    natSqShiftDiag.posRpow_zero_apply, natSqShiftDiag.posRpow_zero_apply,
    hu0_norm, hd0_norm1, hd0, norm_zero, hf1_norm, hu2_norm]; norm_num

/-- Infinite-dimensional counterexample on `lp (fun _ : ℕ ↦ ℝ) 2` with `natSqShiftDiag`: at
$a_1 = 2$, $a_2 = 1$, $\tau = 1$ ($1 - \tau (a_2 / a_1) = 1 / 2 > 0$), $n = 2$, $k = 1$,
$\Delta u_0 / \tau = 0$, and $f = 0$, the unscaled leading constant $a_2 / a_1 = 1 / 2$ fails
($\|\Delta u_1 / \tau\| = 18 / 29 > 1 / 2 = (a_2 / a_1)\|u_0\|$). -/
theorem linear_scheme_literal_forwardDiff_counterexample :
    ∃ u f : ℕ → lp (fun _ : ℕ ↦ ℝ) 2,
      IsLinearThreeLayerSolution natSqShiftDiag 2 1 1 2 u f ∧ forwardDiff 1 u 0 = 0 ∧ f = 0 ∧
      ((1 : ℝ) / 2) * ‖u 0‖ + Real.sqrt 2 * ‖forwardDiff 1 u 0‖ +
        Real.sqrt 2 * 1 * ∑ i ∈ Finset.Icc 1 1, ‖f i‖ < ‖forwardDiff 1 u 1‖ := by
  let α : ℕ → ℝ := fun k ↦ if k = 2 then (11 / 29 : ℝ) else 1
  let u : ℕ → l2Seq := fun k ↦ α k • modeVec 2
  let f : ℕ → l2Seq := fun _ ↦ (0 : ℝ) • modeVec 2
  have hsol : IsLinearThreeLayerSolution natSqShiftDiag 2 1 1 2 u f :=
    isLinearThreeLayerSolution_modeVec 2 α (fun _ ↦ 0) (by dsimp [α]; norm_num)
  have hd0 : forwardDiff 1 u 0 = 0 := by simp [forwardDiff_def, u, α]
  have hf0 : f = 0 := by ext k n; simp [f]
  have hu0 : ‖u 0‖ = 1 := by dsimp [u, α]; rw [one_smul, norm_modeVec]
  have hd1 : ‖forwardDiff 1 u 1‖ = 18 / 29 := by
    rw [show forwardDiff 1 u 1 = (-18 / 29 : ℝ) • modeVec 2 by
        rw [forwardDiff_def]; dsimp [u, α]; norm_num; module,
      norm_smul, norm_modeVec, mul_one, Real.norm_eq_abs]; norm_num
  refine ⟨u, f, hsol, hd0, hf0, ?_⟩
  rw [show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton, hf0, Pi.zero_apply, norm_zero,
    hd0, norm_zero, hu0, hd1]; norm_num

/-- Asymptotic optimality of the repaired forcing constant
$\frac{2\tau}{a_1(1 + \tau(a_2 / a_1))}$ on `natSqShiftDiag`: for all $a_1, a_2, \tau > 0$,
exciting the $m$-th eigenmode with $u_0 = u_1 = 0$ and $\|f_1\| = 1$ yields
$\lim_{m \to \infty} \|B u_2^{(m)}\| = \frac{2\tau}{a_1(1 + \tau(a_2 / a_1))}$. -/
theorem linear_scheme_posRpow_constant_sharp_on_natSqShiftDiag
    {a₁ a₂ τ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) :
    ∃ (u_seq f_seq : ℕ → ℕ → lp (fun _ : ℕ ↦ ℝ) 2)
      (hu2 : ∀ m, u_seq m 2 ∈ natSqShiftDiag.domain),
      (∀ m, IsLinearThreeLayerSolution natSqShiftDiag a₁ a₂ τ 2 (u_seq m) (f_seq m) ∧
        u_seq m 0 = 0 ∧ u_seq m 1 = 0 ∧ ‖f_seq m 1‖ = 1) ∧
      Tendsto (fun m ↦ ‖natSqShiftDiag ⟨u_seq m 2, hu2 m⟩‖)
        atTop (𝓝 (2 * τ / (a₁ * (1 + τ * (a₂ / a₁))))) := by
  let D := (τ / 2) * (a₁ + τ * a₂)
  have hD : 0 < D := by dsimp [D]; positivity
  let c : ℕ → ℝ := fun m ↦ τ ^ 2 / (1 + D * ((m + 1 : ℝ) ^ 2))
  let α : ℕ → ℕ → ℝ := fun m k ↦ if k = 2 then c m else 0
  let φ : ℕ → ℝ := fun k ↦ if k = 1 then 1 else 0
  let u_seq : ℕ → ℕ → l2Seq := fun m k ↦ α m k • modeVec m
  have hu2 : ∀ m, u_seq m 2 ∈ natSqShiftDiag.domain :=
    fun m ↦ natSqShiftDiag.domain.smul_mem (α m 2) (modeVec_mem_domain m)
  refine ⟨u_seq, fun m k ↦ φ k • modeVec m, hu2, fun m ↦ ?_, ?_⟩
  · refine ⟨isLinearThreeLayerSolution_modeVec m (α m) φ ?_,
      by simp [u_seq, α], by simp [u_seq, α], by dsimp [φ]; rw [one_smul, norm_modeVec]⟩
    have hden_pos : 0 < 1 + D * ((m + 1 : ℝ) ^ 2) := by positivity
    dsimp [α, φ, c, D]; field_simp [hτ.ne', hden_pos.ne']; ring
  · have hnorm_eq : (fun m : ℕ ↦ ‖natSqShiftDiag ⟨u_seq m 2, hu2 m⟩‖) =
        fun m : ℕ ↦ τ ^ 2 * ((m + 1 : ℝ) ^ 2) / (1 + D * ((m + 1 : ℝ) ^ 2)) := by
      ext m
      have hc_nn : 0 ≤ c m * ((m + 1 : ℝ) ^ 2) := by dsimp [c]; positivity
      rw [show (⟨u_seq m 2, hu2 m⟩ : natSqShiftDiag.domain) =
          ⟨c m • modeVec m, natSqShiftDiag.domain.smul_mem _ (modeVec_mem_domain m)⟩ from
          Subtype.ext (by simp [u_seq, α]),
        natSqShiftDiag_smul_modeVec, norm_smul, norm_modeVec, mul_one, Real.norm_eq_abs,
        abs_of_nonneg hc_nn]; dsimp [c]; ring
    have hlim_val : τ ^ 2 / D = 2 * τ / (a₁ * (1 + τ * (a₂ / a₁))) := by
      dsimp [D]
      have h1a : 1 + τ * (a₂ / a₁) ≠ 0 := by positivity
      have ha1_add : a₁ + τ * a₂ ≠ 0 := by positivity
      field_simp [ha₁.ne', hτ.ne', h1a, ha1_add]
    rw [hnorm_eq, ← hlim_val]; exact tendsto_mul_sq_div_one_add hD

/-- Asymptotic optimality of the repaired forward-difference constant
$\frac{2(a_2 / a_1)}{1 + \tau(a_2 / a_1)}$ on `natSqShiftDiag`: for all $a_1, a_2, \tau > 0$,
initializing the $m$-th eigenmode with $\|u_0^{(m)}\| = 1$, $\Delta u_0^{(m)} / \tau = 0$, and
$f = 0$ yields $\lim_{m \to \infty} \|\Delta u_1^{(m)} / \tau\| =
\frac{2(a_2 / a_1)}{1 + \tau(a_2 / a_1)}$. -/
theorem linear_scheme_forwardDiff_constant_sharp_on_natSqShiftDiag
    {a₁ a₂ τ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 < τ) :
    ∃ u_seq : ℕ → ℕ → lp (fun _ : ℕ ↦ ℝ) 2,
      (∀ m, IsLinearThreeLayerSolution natSqShiftDiag a₁ a₂ τ 2 (u_seq m) 0 ∧
        ‖u_seq m 0‖ = 1 ∧ forwardDiff τ (u_seq m) 0 = 0) ∧
      Tendsto (fun m ↦ ‖forwardDiff τ (u_seq m) 1‖)
        atTop (𝓝 (2 * (a₂ / a₁) / (1 + τ * (a₂ / a₁)))) := by
  let D := (τ / 2) * (a₁ + τ * a₂)
  have hD : 0 < D := by dsimp [D]; positivity
  let α : ℕ → ℕ → ℝ := fun m k ↦
    if k = 2 then 1 - τ ^ 2 * a₂ * ((m + 1 : ℝ) ^ 2) / (1 + D * ((m + 1 : ℝ) ^ 2)) else 1
  let u_seq : ℕ → ℕ → l2Seq := fun m k ↦ α m k • modeVec m
  refine ⟨u_seq, fun m ↦ ?_, ?_⟩
  · have hsol0 : IsLinearThreeLayerSolution natSqShiftDiag a₁ a₂ τ 2 (u_seq m)
        (fun _ ↦ (0 : ℝ) • modeVec m) := by
      refine isLinearThreeLayerSolution_modeVec m (α m) (fun _ ↦ 0) ?_
      have hden_pos : 0 < 1 + D * ((m + 1 : ℝ) ^ 2) := by positivity
      dsimp [α, D]; field_simp [hτ.ne', hden_pos.ne']; ring
    rw [show (fun _ : ℕ ↦ (0 : ℝ) • modeVec m) = (0 : ℕ → l2Seq) by ext k n; simp] at hsol0
    exact ⟨hsol0, by dsimp [u_seq, α]; rw [one_smul, norm_modeVec],
      by simp [forwardDiff_def, u_seq, α]⟩
  · have hnorm_eq : (fun m : ℕ ↦ ‖forwardDiff τ (u_seq m) 1‖) =
        fun m : ℕ ↦ (τ * a₂) * ((m + 1 : ℝ) ^ 2) / (1 + D * ((m + 1 : ℝ) ^ 2)) := by
      ext m
      have hden_pos : 0 < 1 + D * ((m + 1 : ℝ) ^ 2) := by positivity
      have hfd : forwardDiff τ (u_seq m) 1 =
          (-(τ * a₂ * ((m + 1 : ℝ) ^ 2) / (1 + D * ((m + 1 : ℝ) ^ 2)))) • modeVec m := by
        rw [forwardDiff_def]; dsimp [u_seq, α]; rw [← sub_smul, smul_smul]
        congr 1; field_simp [hτ.ne', hden_pos.ne']; ring
      have hpos : 0 ≤ τ * a₂ * ((m + 1 : ℝ) ^ 2) / (1 + D * ((m + 1 : ℝ) ^ 2)) := by positivity
      rw [hfd, norm_smul, norm_modeVec, mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg hpos]
    have hlim_val : (τ * a₂) / D = 2 * (a₂ / a₁) / (1 + τ * (a₂ / a₁)) := by
      dsimp [D]
      have h1a : 1 + τ * (a₂ / a₁) ≠ 0 := by positivity
      have ha1_add : a₁ + τ * a₂ ≠ 0 := by positivity
      field_simp [ha₁.ne', hτ.ne', h1a, ha1_add]
    rw [hnorm_eq, ← hlim_val]; exact tendsto_mul_sq_div_one_add hD

end CounterexamplesAndSharpness

end Papers.arxiv_2201_12345

end
