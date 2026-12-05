/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Mao, L. -C. Zhao, "Exact analytical
   soliton solutions of $N$-component coupled nonlinear Schr\"{o}dinger equations with arbitrary
   nonlinear parameters", arXiv:2208.05696 (v1), https://arxiv.org/abs/2208.05696. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05696.Defs
public import Papers.arxiv_2208_05696.ExactSoliton
public import Papers.arxiv_2208_05696.HyperbolicIntegrals
public import Papers.arxiv_2208_05696.VariationalAction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Euler–Lagrange Equations and Stationarity for $N$-Component CNLSE Solitons

Formalizes counterexamples on `printedIntegratedLagrangian`, exact partial derivatives
(`HasDerivAt`) of `integratedLagrangian` wrt `φ`, `w`, `f`, `ξ'`, `b'`, and `b`, equivalence of
the Euler–Lagrange equations with Eq. (`\label{solution}`), derivation of `IsSolitonParamValid`
and `IsCNLSESolution` from `deriv` stationarity, and a non-degenerate joint-hypothesis witness.

## Source correspondence

Read against `vectorletter.tex` (`arXiv:2208.05696v1`, lines 50–95)
and `Supplementalmeterial.tex` (Sec. 1, lines 51–129).

## Formalization notes

In `vectorletter.tex` (`arXiv:2208.05696v1`, lines 57 and 70), Eq. (`\label{int}`) prints
`-\sum_{j(j\neq i)}^N g_{ij} f_i^2(t) f_j^2(t) G_{ij}` without the symmetric factor `1/2`
inherited from `-\sum_{j=1}^N (g_{ij}/2)(|\tilde{\psi}_j|^2 - a_j^2 \delta_{D,j})
(|\tilde{\psi}_i|^2 - a_i^2 \delta_{D,i})` in $\mathcal{L}$ (line 57). Both
`printedIntegratedLagrangian` and the repaired `integratedLagrangian` are analyzed here,
with counterexamples `printedIntegratedLagrangian_ne_integral_action` and
`printedIntegratedLagrangian_deriv_w_ne`; see `Papers/arxiv-2208.05696/README.md` for details.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2208_05696

/-! ### 1. Double-Sum Derivative Helpers and Counterexamples on Printed Eq. (`\label{int}`) -/

private noncomputable def singleTerm (g_ii a_i f_i w_i φ_i ξ_i' b' : ℝ) (k : SolitonKind) : ℝ :=
  (2 * f_i ^ 2 * φ_i * (b' / w_i) - 2 * f_i ^ 2 * (ξ_i' / w_i) - (1 / 3) * f_i ^ 2 * w_i -
      f_i ^ 2 * (φ_i ^ 2 / w_i) - (2 / 3) * g_ii * (f_i ^ 4 / w_i)) * (1 - k.darkIndicator) +
    (-2 * f_i * Real.sqrt (a_i ^ 2 - f_i ^ 2) * b' + 2 * a_i ^ 2 * Real.arcsin (f_i / a_i) * b' -
      (2 / 3) * f_i ^ 2 * w_i - (2 / 3) * g_ii * (f_i ^ 4 / w_i)) * k.darkIndicator

private theorem integratedLagrangian_sum {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f a w φ ξ' : Fin N → ℝ) (b' : ℝ) (G : Fin N → Fin N → ℝ) :
    integratedLagrangian g kind f a w φ ξ' b' G =
      ∑ i : Fin N, (singleTerm (g i i) (a i) (f i) (w i) (φ i) (ξ' i) b' (kind i) -
        (1 / 2) * ∑ j ∈ Finset.univ.erase i, g i j * f i ^ 2 * f j ^ 2 * G i j) := by
  rw [integratedLagrangian_def]; rfl

private theorem symm_apply {N : ℕ} {g : Matrix (Fin N) (Fin N) ℝ} (hg : g.IsSymm) (i j : Fin N) :
    g i j = g j i := by simpa [Matrix.transpose_apply] using (congrArg (fun m ↦ m i j) hg).symm

private theorem hasDerivAt_lin_const (a b x₀ : ℝ) : HasDerivAt (fun u ↦ a * u + b) a x₀ := by
  convert ((hasDerivAt_id' x₀).const_mul a).add (hasDerivAt_const x₀ b) using 1; simp

private theorem hasDerivAt_singleTerm_w (g_ii a_i f_i w_i φ_i ξ_i' b' : ℝ)
    (k : SolitonKind) (hw : 0 < w_i) :
    HasDerivAt (fun u ↦ singleTerm g_ii a_i f_i u φ_i ξ_i' b' k)
      (((-2 * f_i ^ 2 * φ_i * b' + 2 * f_i ^ 2 * ξ_i' + f_i ^ 2 * φ_i ^ 2 +
          (2 / 3) * g_ii * f_i ^ 4) / w_i ^ 2 - (1 / 3) * f_i ^ 2) * (1 - k.darkIndicator) +
        ((2 / 3) * g_ii * f_i ^ 4 / w_i ^ 2 - (2 / 3) * f_i ^ 2) * k.darkIndicator) w_i := by
  have hinv : HasDerivAt (fun u : ℝ ↦ 1 / u) (-1 / w_i ^ 2) w_i :=
    ((hasDerivAt_const w_i (1 : ℝ)).div (hasDerivAt_id' w_i) hw.ne').congr_deriv (by ring)
  convert ((hinv.const_mul ((2 * f_i ^ 2 * φ_i * b' - 2 * f_i ^ 2 * ξ_i' - f_i ^ 2 * φ_i ^ 2 -
      (2 / 3) * g_ii * f_i ^ 4) * (1 - k.darkIndicator) -
      (2 / 3) * g_ii * f_i ^ 4 * k.darkIndicator)).add ((hasDerivAt_id' w_i).const_mul
    (-(1 / 3) * f_i ^ 2 * (1 - k.darkIndicator) - (2 / 3) * f_i ^ 2 * k.darkIndicator))).add
    (hasDerivAt_const w_i ((-2 * f_i * Real.sqrt (a_i ^ 2 - f_i ^ 2) * b' +
      2 * a_i ^ 2 * Real.arcsin (f_i / a_i) * b') * k.darkIndicator)) using 1
  · ext u; unfold singleTerm; simp only [Pi.add_apply]; ring
  · ring

private theorem hasDerivAt_sum_update {N : ℕ} (F : Fin N → ℝ → ℝ) (x : Fin N → ℝ)
    (k : Fin N) (dF : ℝ) (h : HasDerivAt (F k) dF (x k)) :
    HasDerivAt (fun u ↦ ∑ i : Fin N, F i (Function.update x k u i)) dF (x k) := by
  have hterm : ∀ i : Fin N, HasDerivAt (fun u ↦ F i (Function.update x k u i))
      (if i = k then dF else 0) (x k) := fun i ↦ by
    by_cases hik : i = k
    · subst hik; simpa [ite_true] using h
    · simp only [hik, ite_false]
      exact (show (fun u ↦ F i (Function.update x k u i)) = fun _ ↦ F i (x i) from
        funext fun u ↦ by rw [Function.update_of_ne hik]).symm ▸ hasDerivAt_const (x k) _
  simpa using HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i

private theorem hasDerivAt_offdiag_sum {N : ℕ} (H : Fin N → Fin N → ℝ → ℝ)
    (dH_l dH_r : Fin N → ℝ) (k : Fin N) (u₀ : ℝ)
    (h_l : ∀ j ∈ Finset.univ.erase k, HasDerivAt (H k j) (dH_l j) u₀)
    (h_r : ∀ i ∈ Finset.univ.erase k, HasDerivAt (H i k) (dH_r i) u₀)
    (h_c : ∀ i : Fin N, i ≠ k → ∀ j ∈ Finset.univ.erase i, j ≠ k → ∀ u : ℝ, H i j u = H i j u₀) :
    HasDerivAt (fun u ↦ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, H i j u)
      ((∑ j ∈ Finset.univ.erase k, dH_l j) + (∑ i ∈ Finset.univ.erase k, dH_r i)) u₀ := by
  have hrow : ∀ i : Fin N, HasDerivAt (fun u ↦ ∑ j ∈ Finset.univ.erase i, H i j u)
      (if i = k then ∑ j ∈ Finset.univ.erase k, dH_l j else dH_r i) u₀ := fun i ↦ by
    by_cases hik : i = k
    · subst hik; simp only [ite_true]; exact HasDerivAt.fun_sum h_l
    · simp only [hik, ite_false]
      have hconst : HasDerivAt (fun u ↦ ∑ j ∈ (Finset.univ.erase i).erase k, H i j u) 0 u₀ :=
        (show (fun u ↦ ∑ j ∈ (Finset.univ.erase i).erase k, H i j u) =
            fun _ ↦ ∑ j ∈ (Finset.univ.erase i).erase k, H i j u₀ from
          funext fun u ↦ Finset.sum_congr rfl fun j hj ↦
            h_c i hik j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1 u).symm ▸
          hasDerivAt_const u₀ _
      convert (h_r i (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)).add hconst using 1
      · ext u; exact (Finset.add_sum_erase _ (fun j ↦ H i j u)
          (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩)).symm
      · ring
  convert HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hrow i using 1
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun i ↦ if i = k then ∑ j ∈ Finset.univ.erase k, dH_l j else dH_r i)
    (Finset.mem_univ k)).symm
  simp only [ite_true] at hsplit; rw [hsplit]; congr 1
  exact Finset.sum_congr rfl fun i hi ↦
    (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hi).1).symm

/-- Counterexample: the literal printed Eq. (`\label{int}`) without `1/2` on the
off-diagonal sum fails to equal `∫ x : ℝ, (modifiedLagrangianDensity ...).re` (`-14/3 ≠ -10/3`). -/
theorem printedIntegratedLagrangian_ne_integral_action :
    let g : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
    let kind : Fin 2 → SolitonKind := ![.bright, .bright]
    let f : Fin 2 → ℝ := ![1, 1]; let a : Fin 2 → ℝ := ![0, 0]
    let w : Fin 2 → ℝ := ![1, 1]; let φ : Fin 2 → ℝ := ![0, 0]; let ξ' : Fin 2 → ℝ := ![0, 0]
    let ψt : Fin 2 → ℝ → ℝ → ℂ := fun i x s ↦ trialShiftedSolitonComponent (kind i) (a i)
      (fun _ ↦ f i) (fun _ ↦ w i) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ φ i) x s
    printedIntegratedLagrangian g kind f a w φ ξ' 0
      (fun i j ↦ overlapG (kind i) (kind j) (w i) (w j) 0) ≠
      ∫ x : ℝ, (modifiedLagrangianDensity g kind a ψt x 0).re := by
  intro g kind f a w φ ξ' ψt
  rw [integral_modifiedLagrangianDensity_eq g kind a (fun i _ ↦ f i) (fun i _ ↦ w i)
    (fun _ _ ↦ 0) (fun i _ ↦ φ i) (fun _ ↦ 0) (fun _ ↦ hasDerivAt_const 0 _)
    (fun _ ↦ hasDerivAt_const 0 _) (fun _ ↦ hasDerivAt_const 0 0) (fun _ ↦ hasDerivAt_const 0 _)
    (hasDerivAt_const 0 0) (fun i ↦ by fin_cases i <;> exact zero_lt_one)
    (fun i hi ↦ by fin_cases i <;> simp [kind] at hi)]
  have hG : ∀ i j : Fin 2, overlapG (kind i) (kind j) (w i) (w j) 0 = 4 / 3 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      · dsimp [kind, w]; rw [overlapG_equal_width _ _ zero_lt_one,
        SolitonKind.sign_bright]; norm_num
  rw [printedIntegratedLagrangian_def, integratedLagrangian_def]; simp_rw [hG, Fin.sum_univ_two]
  simp [g, kind, f, a, w, φ, ξ', show (Finset.univ.erase (0 : Fin 2)) = {1} by decide,
    show (Finset.univ.erase (1 : Fin 2)) = {0} by decide]; norm_num

private theorem hasDerivAt_printedIntegratedLagrangian_w
    (g : Matrix (Fin 2) (Fin 2) ℝ) (hg : g.IsSymm) (kind : Fin 2 → SolitonKind)
    (f a φ ξ' : Fin 2 → ℝ) {w : ℝ} (b' b : ℝ) (hw : 0 < w) :
    HasDerivAt (fun u ↦ printedIntegratedLagrangian g kind f a ![u, w] φ ξ' b'
        (fun i j ↦ overlapG (kind i) (kind j) (![u, w] i) (![u, w] j) b))
      (((-2 * f 0 ^ 2 * φ 0 * b' + 2 * f 0 ^ 2 * ξ' 0 + f 0 ^ 2 * φ 0 ^ 2 +
          (2 / 3) * g 0 0 * f 0 ^ 4) / w ^ 2 - (1 / 3) * f 0 ^ 2) * (1 - (kind 0).darkIndicator) +
        ((2 / 3) * g 0 0 * f 0 ^ 4 / w ^ 2 - (2 / 3) * f 0 ^ 2) * (kind 0).darkIndicator -
        2 * (g 0 1 * f 0 ^ 2 * f 1 ^ 2 * partialOverlapG (kind 0) (kind 1) w w b)) w := by
  have hs0 := hasDerivAt_singleTerm_w (g 0 0) (a 0) (f 0) w (φ 0) (ξ' 0) b' (kind 0) hw
  have hG01 := (hasDerivAt_overlapG_left (kind 0) (kind 1) hw hw b).const_mul
    (g 0 1 * f 0 ^ 2 * f 1 ^ 2)
  have hG10 : HasDerivAt (fun u ↦ g 1 0 * f 1 ^ 2 * f 0 ^ 2 * overlapG (kind 1) (kind 0) w u b)
      (g 0 1 * f 0 ^ 2 * f 1 ^ 2 * partialOverlapG (kind 0) (kind 1) w w b) w := by
    rw [symm_apply hg 1 0]; convert (hasDerivAt_overlapG_right (kind 1) (kind 0) hw hw b).const_mul
      (g 0 1 * f 1 ^ 2 * f 0 ^ 2) using 1; ring
  convert ((hs0.add (hasDerivAt_const w (singleTerm (g 1 1) (a 1) (f 1) w (φ 1) (ξ' 1) b'
    (kind 1)))).sub (hG01.add hG10)) using 1
  · ext u; rw [printedIntegratedLagrangian_def, Fin.sum_univ_two]
    simp [singleTerm, show (Finset.univ.erase (0 : Fin 2)) = {1} by decide,
      show (Finset.univ.erase (1 : Fin 2)) = {0} by decide]; ring
  · ring

/-- Counterexample: differentiating `printedIntegratedLagrangian` with respect to `w_0`
produces a spurious factor of `2` on `g 0 1`, failing to equal the Euler–Lagrange width
derivative whenever `g 0 1 ≠ 0`, `f 0 ≠ 0`, and `f 1 ≠ 0`. -/
theorem printedIntegratedLagrangian_deriv_w_ne
    (g : Matrix (Fin 2) (Fin 2) ℝ) (hg : g.IsSymm) (kind : Fin 2 → SolitonKind)
    (f a : Fin 2 → ℝ) {w v b : ℝ} (hw : 0 < w) (hf0 : f 0 ≠ 0) (hf1 : f 1 ≠ 0) (hg01 : g 0 1 ≠ 0) :
    deriv (fun u ↦ printedIntegratedLagrangian g kind f a ![u, w]
      (fun _ ↦ v) (fun _ ↦ (1 / 2) * (w ^ 2 + v ^ 2)) v
      (fun i j ↦ overlapG (kind i) (kind j) (![u, w] i) (![u, w] j) b)) w ≠
    (kind 0).sign * (2 * f 0 ^ 2 / (3 * w ^ 2)) *
      ((∑ j : Fin 2, g 0 j * ((kind j).sign * f j ^ 2)) + w ^ 2) := by
  rw [(hasDerivAt_printedIntegratedLagrangian_w g hg kind f a
    (fun _ ↦ v) (fun _ ↦ (1 / 2) * (w ^ 2 + v ^ 2)) v b hw).deriv,
    partialOverlapG_equal_width (kind 0) (kind 1) hw b, Fin.sum_univ_two]
  intro heq
  have hdiff : g 0 1 * (kind 1).sign * f 1 ^ 2 = 0 := by
    have heq' := congrArg (fun z ↦ z * (3 * w ^ 2)) heq
    cases hk0 : kind 0 <;>
      · simp only [hk0, SolitonKind.darkIndicator_bright, SolitonKind.sign_bright,
          SolitonKind.darkIndicator_dark, SolitonKind.sign_dark,
          sub_zero, sub_self, mul_one, mul_zero, add_zero, zero_add, one_mul] at heq'
        field_simp [hw.ne', hf0] at heq'; linarith
  exact mul_ne_zero (mul_ne_zero hg01 (SolitonKind.sign_ne_zero _)) (pow_ne_zero 2 hf1) hdiff

/-- Specialization of `printedIntegratedLagrangian_deriv_w_ne` when component `0` is bright. -/
theorem printedIntegratedLagrangian_deriv_w_bright_ne
    (g : Matrix (Fin 2) (Fin 2) ℝ) (hg : g.IsSymm) (kind : Fin 2 → SolitonKind)
    (hk0 : kind 0 = .bright) (f a : Fin 2 → ℝ) {w v b : ℝ} (hw : 0 < w)
    (hf0 : f 0 ≠ 0) (hf1 : f 1 ≠ 0) (hg01 : g 0 1 ≠ 0) :
    deriv (fun u ↦ printedIntegratedLagrangian g kind f a ![u, w]
      (fun _ ↦ v) (fun _ ↦ (1 / 2) * (w ^ 2 + v ^ 2)) v
      (fun i j ↦ overlapG (kind i) (kind j) (![u, w] i) (![u, w] j) b)) w ≠
    (2 * f 0 ^ 2 / (3 * w ^ 2)) *
      ((∑ j : Fin 2, g 0 j * ((kind j).sign * f j ^ 2)) + w ^ 2) := by
  have h := printedIntegratedLagrangian_deriv_w_ne g hg kind f a hw hf0 hf1 hg01 (v := v) (b := b)
  rwa [hk0, SolitonKind.sign_bright, one_mul] at h

/-! ### 2. Partial Derivatives of `integratedLagrangian` and Euler–Lagrange Equivalence -/

/-- Partial derivative $\partial L / \partial \phi_i$ of `integratedLagrangian` for a bright
component (`kind i = .bright`): `2 f_i^2 (b' - φ_i) / w_i`. -/
noncomputable def dL_dphi (f_i w_i φ_i b' : ℝ) : ℝ := 2 * f_i ^ 2 * (b' - φ_i) / w_i

/-- Definitional unfolding of `dL_dphi`. -/
theorem dL_dphi_def (f_i w_i φ_i b' : ℝ) :
    dL_dphi f_i w_i φ_i b' = 2 * f_i ^ 2 * (b' - φ_i) / w_i := by
  unfold dL_dphi; rfl

/-- Actual `HasDerivAt` of `integratedLagrangian` with respect to `φ k` when `kind k = .bright`. -/
theorem hasDerivAt_integratedLagrangian_phi {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f a w φ ξ' : Fin N → ℝ) (b' : ℝ)
    (G : Fin N → Fin N → ℝ) (k : Fin N) (hk : kind k = .bright) :
    HasDerivAt (fun u ↦ integratedLagrangian g kind f a w (Function.update φ k u) ξ' b' G)
      (dL_dphi (f k) (w k) (φ k) b') (φ k) := by
  simp_rw [integratedLagrangian_sum]
  refine hasDerivAt_sum_update (fun i u ↦ singleTerm (g i i) (a i) (f i) (w i) u (ξ' i) b'
    (kind i) - (1 / 2) * ∑ j ∈ Finset.univ.erase i, g i j * f i ^ 2 * f j ^ 2 * G i j) φ k _ ?_
  convert (((hasDerivAt_id' (φ k)).const_mul (2 * f k ^ 2 * (b' / w k))).add
    (((hasDerivAt_id' (φ k)).pow 2).const_mul (-(f k ^ 2 / w k)))).add
    (hasDerivAt_const (φ k) ((-2 * f k ^ 2 * (ξ' k / w k) - (1 / 3) * f k ^ 2 * w k -
      (2 / 3) * g k k * (f k ^ 4 / w k)) -
      (1 / 2) * ∑ j ∈ Finset.univ.erase k, g k j * f k ^ 2 * f j ^ 2 * G k j)) using 1
  · ext u; simp [singleTerm, hk]; ring
  · rw [dL_dphi]; ring

/-- Exact partial derivative $\partial L / \partial \xi_k'$ of `integratedLagrangian`
(independent of $\xi_k$ and $b$, so $\frac{d}{dt}(\partial L / \partial \xi_k') = 0 =
\partial L / \partial \xi_k$ along stationary parameters). -/
theorem hasDerivAt_integratedLagrangian_xi' {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f a w φ ξ' : Fin N → ℝ) (b' : ℝ)
    (G : Fin N → Fin N → ℝ) (k : Fin N) :
    HasDerivAt (fun u ↦ integratedLagrangian g kind f a w φ (Function.update ξ' k u) b' G)
      ((-2 * f k ^ 2 / w k) * (1 - (kind k).darkIndicator)) (ξ' k) := by
  simp_rw [integratedLagrangian_sum]
  refine hasDerivAt_sum_update (fun i u ↦ singleTerm (g i i) (a i) (f i) (w i) (φ i) u b'
    (kind i) - (1 / 2) * ∑ j ∈ Finset.univ.erase i, g i j * f i ^ 2 * f j ^ 2 * G i j) ξ' k _ ?_
  convert hasDerivAt_lin_const ((-2 * f k ^ 2 / w k) * (1 - (kind k).darkIndicator))
    (singleTerm (g k k) (a k) (f k) (w k) (φ k) 0 b' (kind k) -
      (1 / 2) * ∑ j ∈ Finset.univ.erase k, g k j * f k ^ 2 * f j ^ 2 * G k j) (ξ' k) using 1
  ext u; unfold singleTerm; ring

/-- Exact partial derivative $\partial L / \partial b'$ of `integratedLagrangian`
(independent of $\xi_k$ and $b$, so $\frac{d}{dt}(\partial L / \partial b') = 0 =
\partial L / \partial b$ along stationary parameters). -/
theorem hasDerivAt_integratedLagrangian_b' {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f a w φ ξ' : Fin N → ℝ) (b' : ℝ)
    (G : Fin N → Fin N → ℝ) :
    HasDerivAt (fun u ↦ integratedLagrangian g kind f a w φ ξ' u G)
      (∑ i : Fin N, ((2 * f i ^ 2 * φ i / w i) * (1 - (kind i).darkIndicator) +
        (-2 * f i * Real.sqrt (a i ^ 2 - f i ^ 2) + 2 * a i ^ 2 * Real.arcsin (f i / a i)) *
          (kind i).darkIndicator)) b' := by
  simp_rw [integratedLagrangian_sum]; refine HasDerivAt.fun_sum fun i _ ↦ ?_
  convert hasDerivAt_lin_const ((2 * f i ^ 2 * φ i / w i) * (1 - (kind i).darkIndicator) +
      (-2 * f i * Real.sqrt (a i ^ 2 - f i ^ 2) + 2 * a i ^ 2 * Real.arcsin (f i / a i)) *
        (kind i).darkIndicator) (singleTerm (g i i) (a i) (f i) (w i) (φ i) (ξ' i) 0 (kind i) -
      (1 / 2) * ∑ j ∈ Finset.univ.erase i, g i j * f i ^ 2 * f j ^ 2 * G i j) b' using 1
  ext u; unfold singleTerm; ring

/-- Translation invariance of `overlapG` implies $\partial L / \partial b = 0$. -/
theorem hasDerivAt_integratedLagrangian_b {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f a w φ ξ' : Fin N → ℝ) (b' b : ℝ) :
    HasDerivAt (fun u ↦ integratedLagrangian g kind f a w φ ξ' b'
      (fun i j ↦ overlapG (kind i) (kind j) (w i) (w j) u)) 0 b := by
  rw [show (fun u ↦ integratedLagrangian g kind f a w φ ξ' b'
      (fun i j ↦ overlapG (kind i) (kind j) (w i) (w j) u)) =
      fun _ ↦ integratedLagrangian g kind f a w φ ξ' b'
        (fun i j ↦ overlapG (kind i) (kind j) (w i) (w j) 0) from funext fun u ↦ by
    congr 1; ext i j; exact overlapG_eq_shift_zero (kind i) (kind j) (w i) (w j) u]
  exact hasDerivAt_const b _

/-- Stationarity `dL_dphi f_i w_i φ_i b' = 0` fixes `φ_i = b'` whenever `f_i ≠ 0` and `w_i > 0`. -/
theorem eulerLagrange_phi_eq_zero_iff {f_i w_i : ℝ} (hf : f_i ≠ 0) (hw : 0 < w_i)
    (φ_i b' : ℝ) : dL_dphi f_i w_i φ_i b' = 0 ↔ φ_i = b' := by
  unfold dL_dphi; rw [div_eq_zero_iff]
  refine ⟨fun h ↦ h.elim (fun h0 ↦ by
    have := (mul_eq_zero.mp h0).resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero 2 hf))
    linarith) (fun h0 ↦ by linarith), fun h ↦ Or.inl (by subst h; ring)⟩

/-- Partial derivative $\partial L / \partial w_i$ of `integratedLagrangian`. -/
noncomputable def dL_dw {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f w φ ξ' : Fin N → ℝ) (b' : ℝ)
    (dG_dw : Fin N → Fin N → ℝ) (i : Fin N) : ℝ :=
  ((-2 * f i ^ 2 * φ i * b' + 2 * f i ^ 2 * ξ' i + f i ^ 2 * φ i ^ 2 +
      (2 / 3) * g i i * f i ^ 4) / w i ^ 2 - (1 / 3) * f i ^ 2) * (1 - (kind i).darkIndicator) +
  ((2 / 3) * g i i * f i ^ 4 / w i ^ 2 - (2 / 3) * f i ^ 2) * (kind i).darkIndicator -
  ∑ j ∈ Finset.univ.erase i, g i j * f i ^ 2 * f j ^ 2 * dG_dw i j

/-- Definitional unfolding of `dL_dw`. -/
theorem dL_dw_def {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f w φ ξ' : Fin N → ℝ) (b' : ℝ)
    (dG_dw : Fin N → Fin N → ℝ) (i : Fin N) :
    dL_dw g kind f w φ ξ' b' dG_dw i =
      ((-2 * f i ^ 2 * φ i * b' + 2 * f i ^ 2 * ξ' i + f i ^ 2 * φ i ^ 2 +
          (2 / 3) * g i i * f i ^ 4) / w i ^ 2 - (1 / 3) * f i ^ 2) *
        (1 - (kind i).darkIndicator) +
      ((2 / 3) * g i i * f i ^ 4 / w i ^ 2 - (2 / 3) * f i ^ 2) * (kind i).darkIndicator -
      ∑ j ∈ Finset.univ.erase i, g i j * f i ^ 2 * f j ^ 2 * dG_dw i j := by
  unfold dL_dw; rfl

/-- Actual `HasDerivAt` of `integratedLagrangian` with respect to `w k` for symmetric `g` and
positive widths `∀ j, 0 < w j`. -/
theorem hasDerivAt_integratedLagrangian_w {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (hg : g.IsSymm) (kind : Fin N → SolitonKind) (f a w φ ξ' : Fin N → ℝ) (b' b : ℝ)
    (hw : ∀ j : Fin N, 0 < w j) (k : Fin N) :
    HasDerivAt
      (fun u ↦ integratedLagrangian g kind f a (Function.update w k u) φ ξ' b'
        (fun i j ↦ overlapG (kind i) (kind j)
          (Function.update w k u i) (Function.update w k u j) b))
      (dL_dw g kind f w φ ξ' b'
        (fun i j ↦ partialOverlapG (kind i) (kind j) (w i) (w j) b) k) (w k) := by
  let single : Fin N → ℝ → ℝ := fun i wi ↦
    singleTerm (g i i) (a i) (f i) wi (φ i) (ξ' i) b' (kind i)
  let H : Fin N → Fin N → ℝ → ℝ := fun i j u ↦ g i j * f i ^ 2 * f j ^ 2 *
    overlapG (kind i) (kind j) (Function.update w k u i) (Function.update w k u j) b
  let dH : Fin N → ℝ := fun j ↦
    g k j * f k ^ 2 * f j ^ 2 * partialOverlapG (kind k) (kind j) (w k) (w j) b
  have hsingle := hasDerivAt_sum_update single w k _
    (hasDerivAt_singleTerm_w (g k k) (a k) (f k) (w k) (φ k) (ξ' k) b' (kind k) (hw k))
  have hH_l : ∀ j ∈ Finset.univ.erase k, HasDerivAt (H k j) (dH j) (w k) := fun j hj ↦ by
    rw [show H k j = fun u ↦ g k j * f k ^ 2 * f j ^ 2 * overlapG (kind k) (kind j) u (w j) b from
      funext fun u ↦ by dsimp [H]; rw [Function.update_self,
        Function.update_of_ne (Finset.mem_erase.mp hj).1]]
    exact (hasDerivAt_overlapG_left (kind k) (kind j) (hw k) (hw j) b).const_mul _
  have hH_r : ∀ i ∈ Finset.univ.erase k, HasDerivAt (H i k) (dH i) (w k) := fun i hi ↦ by
    rw [show H i k = fun u ↦ g i k * f i ^ 2 * f k ^ 2 * overlapG (kind i) (kind k) (w i) u b from
      funext fun u ↦ by dsimp [H]; rw [Function.update_of_ne (Finset.mem_erase.mp hi).1,
        Function.update_self], symm_apply hg i k]
    convert (hasDerivAt_overlapG_right (kind i) (kind k) (hw i) (hw k) b).const_mul _ using 1
    dsimp [dH]; ring
  have hH_c : ∀ i : Fin N, i ≠ k → ∀ j ∈ Finset.univ.erase i, j ≠ k →
      ∀ u : ℝ, H i j u = H i j (w k) := fun i hik j _ hjk u ↦ by
    dsimp [H]; rw [Function.update_of_ne hik, Function.update_of_ne hjk, Function.update_eq_self]
  convert (hsingle.sub ((hasDerivAt_offdiag_sum H dH dH k (w k)
    hH_l hH_r hH_c).const_mul (1 / 2 : ℝ))) using 1
  · ext u; rw [integratedLagrangian_sum]
    simp only [Pi.sub_apply, single, H, Finset.sum_sub_distrib, ← Finset.mul_sum]
  · unfold dL_dw; dsimp [dH]; ring

/-- Scaled width Euler–Lagrange residual at equal widths `w_i = w`, `φ_i = b' = v`, and
`ξ_i' = (1/2)(w^2 + v^2)`. -/
theorem eulerLagrange_width_equal_eq {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f : Fin N → ℝ) {w v b : ℝ} (hw : 0 < w)
    (hf : ∀ i : Fin N, f i ≠ 0) (i : Fin N) :
    (kind i).sign * (3 * w ^ 2 / (2 * f i ^ 2)) *
      dL_dw g kind f (fun _ ↦ w) (fun _ ↦ v) (fun _ ↦ (1 / 2) * (w ^ 2 + v ^ 2)) v
        (fun i j ↦ partialOverlapG (kind i) (kind j) w w b) i =
      (∑ j : Fin N, g i j * ((kind j).sign * f j ^ 2)) + w ^ 2 := by
  have hdG : ∀ j : Fin N, partialOverlapG (kind i) (kind j) w w b =
      -((kind i).sign * (kind j).sign) * (2 / (3 * w ^ 2)) :=
    fun j ↦ partialOverlapG_equal_width (kind i) (kind j) hw b
  unfold dL_dw; simp_rw [hdG]
  rw [(Finset.add_sum_erase Finset.univ (fun j ↦ g i j * ((kind j).sign * f j ^ 2))
    (Finset.mem_univ i)).symm]
  rw [show (∑ j ∈ Finset.univ.erase i,
      g i j * f i ^ 2 * f j ^ 2 * (-((kind i).sign * (kind j).sign) * (2 / (3 * w ^ 2)))) =
      -((kind i).sign * (2 / (3 * w ^ 2)) * f i ^ 2) *
        ∑ j ∈ Finset.univ.erase i, g i j * ((kind j).sign * f j ^ 2) from by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
  cases hk : kind i <;>
    · simp only [SolitonKind.darkIndicator_bright, SolitonKind.sign_bright,
        SolitonKind.darkIndicator_dark, SolitonKind.sign_dark, sub_zero, sub_self,
        mul_one, mul_zero, add_zero, zero_add, one_mul, neg_mul, neg_neg]
      field_simp [hw.ne', hf i]; ring

/-- Equivalence of the `N` width Euler–Lagrange equations `∂L / ∂w_i = 0` at equal widths
`w_i = w` with Eq. (`\label{solution}`). -/
theorem eulerLagrange_widths_iff_linear_system {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f : Fin N → ℝ) {w v b : ℝ} (hw : 0 < w)
    (hf : ∀ i : Fin N, f i ≠ 0) :
    (∀ i : Fin N,
      dL_dw g kind f (fun _ ↦ w) (fun _ ↦ v) (fun _ ↦ (1 / 2) * (w ^ 2 + v ^ 2)) v
        (fun i j ↦ partialOverlapG (kind i) (kind j) w w b) i = 0) ↔
    (∀ i : Fin N, (∑ j : Fin N, g i j * ((kind j).sign * f j ^ 2)) + w ^ 2 = 0) := by
  refine forall_congr' fun i ↦ ?_
  rw [← eulerLagrange_width_equal_eq g kind f (v := v) (b := b) hw hf i]
  have hscale : (kind i).sign * (3 * w ^ 2 / (2 * f i ^ 2)) ≠ 0 :=
    mul_ne_zero (SolitonKind.sign_ne_zero _) (div_ne_zero
      (mul_ne_zero three_ne_zero (pow_ne_zero 2 hw.ne'))
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 (hf i))))
  exact ⟨fun h ↦ by rw [h, mul_zero], fun h ↦ (mul_eq_zero.mp h).resolve_left hscale⟩

private theorem hasDerivAt_cross_amp_sum {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (hg : g.IsSymm) (kind : Fin N → SolitonKind) (f : Fin N → ℝ) (w b : ℝ) (k : Fin N) :
    HasDerivAt (fun u ↦ (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        g i j * Function.update f k u i ^ 2 * Function.update f k u j ^ 2 *
          overlapG (kind i) (kind j) w w b)
      (2 * f k * ∑ j ∈ Finset.univ.erase k,
        g k j * f j ^ 2 * overlapG (kind k) (kind j) w w b) (f k) := by
  let H : Fin N → Fin N → ℝ → ℝ := fun i j u ↦ g i j * Function.update f k u i ^ 2 *
    Function.update f k u j ^ 2 * overlapG (kind i) (kind j) w w b
  let dH : Fin N → ℝ := fun j ↦ 2 * f k * g k j * f j ^ 2 * overlapG (kind k) (kind j) w w b
  have hH_l : ∀ j ∈ Finset.univ.erase k, HasDerivAt (H k j) (dH j) (f k) := fun j hj ↦ by
    rw [show H k j = fun u ↦ (g k j * f j ^ 2 * overlapG (kind k) (kind j) w w b) * u ^ 2 from
      funext fun u ↦ by dsimp [H]; rw [Function.update_self,
        Function.update_of_ne (Finset.mem_erase.mp hj).1]; ring]
    convert ((hasDerivAt_id' (f k)).pow 2).const_mul _ using 1; dsimp [dH]; ring
  have hH_r : ∀ i ∈ Finset.univ.erase k, HasDerivAt (H i k) (dH i) (f k) := fun i hi ↦ by
    rw [show H i k = fun u ↦ (g i k * f i ^ 2 * overlapG (kind i) (kind k) w w b) * u ^ 2 from
      funext fun u ↦ by dsimp [H]; rw [Function.update_of_ne (Finset.mem_erase.mp hi).1,
        Function.update_self]; ring, symm_apply hg i k]
    convert ((hasDerivAt_id' (f k)).pow 2).const_mul _ using 1
    dsimp [dH]; rw [overlapG_comm (kind i) (kind k) w w b]; ring
  have hH_c : ∀ i : Fin N, i ≠ k → ∀ j ∈ Finset.univ.erase i, j ≠ k →
      ∀ u : ℝ, H i j u = H i j (f k) := fun i hik j _ hjk u ↦ by
    dsimp [H]; rw [Function.update_of_ne hik, Function.update_of_ne hjk, Function.update_eq_self]
  convert (hasDerivAt_offdiag_sum H dH dH k (f k) hH_l hH_r hH_c).const_mul (1 / 2 : ℝ) using 1
  rw [← two_mul, ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by dsimp [dH]; ring

private theorem hasDerivAt_f_of_single {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (hg : g.IsSymm) (kind : Fin N → SolitonKind) (f a φ ξ' : Fin N → ℝ) (w v b : ℝ) (k : Fin N)
    {dsingle_k : ℝ} (hsingle : HasDerivAt (fun u ↦ singleTerm (g k k) (a k) u w (φ k) (ξ' k) v
      (kind k)) dsingle_k (f k)) :
    HasDerivAt (fun u ↦ integratedLagrangian g kind (Function.update f k u) a
        (fun _ ↦ w) φ ξ' v (fun i j ↦ overlapG (kind i) (kind j) w w b))
      (dsingle_k - 2 * f k * ∑ j ∈ Finset.univ.erase k,
        g k j * f j ^ 2 * overlapG (kind k) (kind j) w w b) (f k) := by
  let single : Fin N → ℝ → ℝ := fun i fi ↦ singleTerm (g i i) (a i) fi w (φ i) (ξ' i) v (kind i)
  convert (hasDerivAt_sum_update single f k dsingle_k hsingle).sub
    (hasDerivAt_cross_amp_sum g hg kind f w b k) using 1
  ext u; rw [integratedLagrangian_sum]
  simp only [Pi.sub_apply, single, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Partial derivative $\partial L / \partial f_i$ of `integratedLagrangian` for a bright
component (`kind i = .bright`) at equal widths `w_i = w` and `φ_i = b' = v`. -/
noncomputable def dL_df_bright {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f : Fin N → ℝ) (w v ξ_i' b : ℝ) (i : Fin N) : ℝ :=
  4 * f i * v ^ 2 / w - 4 * f i * ξ_i' / w - (2 / 3) * f i * w - 2 * f i * v ^ 2 / w -
    (8 / 3) * g i i * (f i ^ 3 / w) -
    2 * f i * ∑ j ∈ Finset.univ.erase i, g i j * f j ^ 2 * overlapG (kind i) (kind j) w w b

/-- Definitional unfolding of `dL_df_bright`. -/
theorem dL_df_bright_def {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f : Fin N → ℝ) (w v ξ_i' b : ℝ) (i : Fin N) :
    dL_df_bright g kind f w v ξ_i' b i =
      4 * f i * v ^ 2 / w - 4 * f i * ξ_i' / w - (2 / 3) * f i * w - 2 * f i * v ^ 2 / w -
        (8 / 3) * g i i * (f i ^ 3 / w) -
        2 * f i * ∑ j ∈ Finset.univ.erase i,
          g i j * f j ^ 2 * overlapG (kind i) (kind j) w w b := by
  unfold dL_df_bright; rfl

private theorem hasDerivAt_f_bright_aux {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ) (hg : g.IsSymm)
    (kind : Fin N → SolitonKind) (f a φ ξ' : Fin N → ℝ) (w v b : ℝ) (k : Fin N)
    (hk : kind k = .bright) :
    HasDerivAt (fun u ↦ integratedLagrangian g kind (Function.update f k u) a
        (fun _ ↦ w) φ ξ' v (fun i j ↦ overlapG (kind i) (kind j) w w b))
      (4 * f k * φ k * v / w - 4 * f k * ξ' k / w - (2 / 3) * f k * w - 2 * f k * φ k ^ 2 / w -
        (8 / 3) * g k k * (f k ^ 3 / w) -
        2 * f k * ∑ j ∈ Finset.univ.erase k, g k j * f j ^ 2 * overlapG (kind k) (kind j) w w b)
      (f k) := by
  refine hasDerivAt_f_of_single g hg kind f a φ ξ' w v b k ?_
  convert (((hasDerivAt_id' (f k)).pow 2).const_mul
    (2 * φ k * (v / w) - 2 * (ξ' k / w) - (1 / 3) * w - (φ k ^ 2 / w))).sub
    (((hasDerivAt_id' (f k)).pow 4).const_mul ((2 / 3) * g k k / w)) using 1
  · ext u; simp [singleTerm, hk]; ring
  · ring

/-- Actual `HasDerivAt` of `integratedLagrangian` with respect to bright amplitude `f k`. -/
theorem hasDerivAt_integratedLagrangian_f_bright {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (hg : g.IsSymm) (kind : Fin N → SolitonKind) (f a : Fin N → ℝ)
    (w v ξ_k' b : ℝ) (k : Fin N) (hk : kind k = .bright) :
    HasDerivAt (fun u ↦ integratedLagrangian g kind (Function.update f k u) a
        (fun _ ↦ w) (fun _ ↦ v) (fun _ ↦ ξ_k') v (fun i j ↦ overlapG (kind i) (kind j) w w b))
      (dL_df_bright g kind f w v ξ_k' b k) (f k) := by
  convert hasDerivAt_f_bright_aux g hg kind f a (fun _ ↦ v) (fun _ ↦ ξ_k') w v b k hk using 1
  unfold dL_df_bright; ring

/-- Combining `dL_df_bright = 0` with `∑_j g_{ij} α_j f_j^2 + w^2 = 0` yields
`ξ_i' = (1/2)(w^2 + v^2)`. -/
theorem eulerLagrange_bright_amp_eq_phase_rate {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f : Fin N → ℝ) {w v ξ_i' b : ℝ} (hw : 0 < w)
    (i : Fin N) (hbright : kind i = .bright) (hfi : f i ≠ 0)
    (hamp : dL_df_bright g kind f w v ξ_i' b i = 0)
    (hlin : (∑ j : Fin N, g i j * ((kind j).sign * f j ^ 2)) + w ^ 2 = 0) :
    ξ_i' = (1 / 2) * (w ^ 2 + v ^ 2) := by
  have hG : ∀ j : Fin N, overlapG (kind i) (kind j) w w b = (kind j).sign * (4 / (3 * w)) :=
    fun j ↦ by rw [overlapG_equal_width (kind i) (kind j) hw b, hbright,
      SolitonKind.sign_bright, one_mul]
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun j ↦ g i j * ((kind j).sign * f j ^ 2)) (Finset.mem_univ i)).symm
  rw [hbright, SolitonKind.sign_bright, one_mul] at hsplit; rw [hsplit] at hlin
  unfold dL_df_bright at hamp; simp_rw [hG] at hamp
  have hsum_s : (∑ j ∈ Finset.univ.erase i, g i j * f j ^ 2 * ((kind j).sign * (4 / (3 * w)))) =
      (4 / (3 * w)) * ∑ j ∈ Finset.univ.erase i, g i j * ((kind j).sign * f j ^ 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_s, show ∑ j ∈ Finset.univ.erase i, g i j * ((kind j).sign * f j ^ 2) =
    -w ^ 2 - g i i * f i ^ 2 by linarith] at hamp
  have hmul := congrArg (fun z ↦ z * (3 * w / 2)) hamp; field_simp [hw.ne'] at hmul
  have hcleared : f i * (v ^ 2 - 2 * ξ_i' + w ^ 2) = 0 := by linear_combination (1 / 6 : ℝ) * hmul
  linarith [(mul_eq_zero.mp hcleared).resolve_left hfi]

/-- Partial derivative $\partial L / \partial f_i$ of `integratedLagrangian` for a dark
component (`kind i = .dark`) at equal widths `w_i = w` and velocity `b' = v`. -/
noncomputable def dL_df_dark {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f a : Fin N → ℝ) (w v b : ℝ) (i : Fin N) : ℝ :=
  4 * f i ^ 2 / Real.sqrt (a i ^ 2 - f i ^ 2) * v - (4 / 3) * f i * w -
    (8 / 3) * g i i * (f i ^ 3 / w) -
    2 * f i * ∑ j ∈ Finset.univ.erase i, g i j * f j ^ 2 * overlapG (kind i) (kind j) w w b

/-- Definitional unfolding of `dL_df_dark`. -/
theorem dL_df_dark_def {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f a : Fin N → ℝ) (w v b : ℝ) (i : Fin N) :
    dL_df_dark g kind f a w v b i =
      4 * f i ^ 2 / Real.sqrt (a i ^ 2 - f i ^ 2) * v - (4 / 3) * f i * w -
        (8 / 3) * g i i * (f i ^ 3 / w) -
        2 * f i * ∑ j ∈ Finset.univ.erase i,
          g i j * f j ^ 2 * overlapG (kind i) (kind j) w w b := by
  unfold dL_df_dark; rfl

private theorem hasDerivAt_f_dark_aux {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ) (hg : g.IsSymm)
    (kind : Fin N → SolitonKind) (f a φ ξ' : Fin N → ℝ) (w v b : ℝ) (hw : 0 < w) (k : Fin N)
    (hk : kind k = .dark) (hak : 0 < a k) (hsub : f k ^ 2 < a k ^ 2) :
    HasDerivAt (fun u ↦ integratedLagrangian g kind (Function.update f k u) a
        (fun _ ↦ w) φ ξ' v (fun i j ↦ overlapG (kind i) (kind j) w w b))
      (dL_df_dark g kind f a w v b k) (f k) := by
  set s := Real.sqrt (a k ^ 2 - f k ^ 2)
  have hdiff_pos : 0 < a k ^ 2 - f k ^ 2 := sub_pos.mpr hsub
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hdiff_pos).ne'
  have hsqrt_d : HasDerivAt (fun u ↦ Real.sqrt (a k ^ 2 - u ^ 2)) (-f k / s) (f k) :=
    ((Real.hasDerivAt_sqrt hdiff_pos.ne').comp (f k)
      ((hasDerivAt_const (f k) (a k ^ 2)).fun_sub ((hasDerivAt_id' (f k)).fun_pow 2))).congr_deriv
      (by change 1 / (2 * s) * (0 - 2 * f k ^ (2 - 1) * 1) = -f k / s; field_simp [hs_ne]; ring)
  have hdiv_lt : (f k / a k) ^ 2 < 1 := by rw [div_pow, div_lt_one (sq_pos_of_pos hak)]; exact hsub
  have harcsin_d : HasDerivAt (fun u ↦ Real.arcsin (u / a k)) (1 / s) (f k) := by
    have hne1 : f k / a k ≠ -1 := fun h ↦ by rw [h] at hdiv_lt; norm_num at hdiv_lt
    have hne2 : f k / a k ≠ 1 := fun h ↦ by rw [h] at hdiv_lt; norm_num at hdiv_lt
    refine ((Real.hasDerivAt_arcsin hne1 hne2).comp (f k)
      ((hasDerivAt_id' (f k)).div_const (a k))).congr_deriv ?_
    have h1sub : 1 - (f k / a k) ^ 2 = (a k ^ 2 - f k ^ 2) / a k ^ 2 := by field_simp [hak.ne']
    rw [h1sub, Real.sqrt_div hdiff_pos.le, Real.sqrt_sq hak.le]
    change 1 / (s / a k) * (1 / a k) = 1 / s; field_simp [hak.ne', hs_ne]
  have hpoly : HasDerivAt (fun u : ℝ ↦ (2 / 3) * w * u ^ 2 + ((2 / 3) * g k k / w) * u ^ 4)
      ((4 / 3) * f k * w + (8 / 3) * g k k * (f k ^ 3 / w)) (f k) := by
    convert (((hasDerivAt_id' (f k)).pow 2).const_mul ((2 / 3) * w)).add
      (((hasDerivAt_id' (f k)).pow 4).const_mul ((2 / 3) * g k k / w)) using 1; ring
  have hsingle : HasDerivAt (fun u ↦ singleTerm (g k k) (a k) u w (φ k) (ξ' k) v (kind k))
      (4 * f k ^ 2 / s * v - (4 / 3) * f k * w - (8 / 3) * g k k * (f k ^ 3 / w)) (f k) := by
    convert ((((hasDerivAt_id' (f k)).mul hsqrt_d).const_mul (-2 * v)).add
      (harcsin_d.const_mul (2 * a k ^ 2 * v))).sub hpoly using 1
    · ext u; simp [singleTerm, hk]; ring
    · field_simp [hs_ne, hw.ne']
      rw [show Real.sqrt (a k ^ 2 - f k ^ 2) = s from rfl, ← sq,
        show s ^ 2 = a k ^ 2 - f k ^ 2 from Real.sq_sqrt hdiff_pos.le]; ring
  exact (hasDerivAt_f_of_single g hg kind f a φ ξ' w v b k hsingle).congr_deriv
    (by unfold dL_df_dark; rfl)

/-- Actual `HasDerivAt` of `integratedLagrangian` with respect to dark amplitude `f k`. -/
theorem hasDerivAt_integratedLagrangian_f_dark {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (hg : g.IsSymm) (kind : Fin N → SolitonKind) (f a : Fin N → ℝ)
    (w v b : ℝ) (hw : 0 < w) (k : Fin N) (hk : kind k = .dark)
    (hak : 0 < a k) (hsub : f k ^ 2 < a k ^ 2) :
    HasDerivAt (fun u ↦ integratedLagrangian g kind (Function.update f k u) a
        (fun _ ↦ w) (fun _ ↦ v) (fun _ ↦ (1 / 2) * (w ^ 2 + v ^ 2)) v
        (fun i j ↦ overlapG (kind i) (kind j) w w b))
      (dL_df_dark g kind f a w v b k) (f k) :=
  hasDerivAt_f_dark_aux g hg kind f a (fun _ ↦ v) (fun _ ↦ (1 / 2) * (w ^ 2 + v ^ 2))
    w v b hw k hk hak hsub

/-- Combining `dL_df_dark = 0` with `∑_j g_{ij} α_j f_j^2 + w^2 = 0` yields
`v f_i = w √(a_i^2 - f_i^2)`. -/
theorem eulerLagrange_dark_amp_eq_velocity {N : ℕ} (g : Matrix (Fin N) (Fin N) ℝ)
    (kind : Fin N → SolitonKind) (f a : Fin N → ℝ) {w v b : ℝ} (hw : 0 < w)
    (i : Fin N) (hdark : kind i = .dark) (hfi : f i ≠ 0) (hsub : f i ^ 2 < a i ^ 2)
    (hamp : dL_df_dark g kind f a w v b i = 0)
    (hlin : (∑ j : Fin N, g i j * ((kind j).sign * f j ^ 2)) + w ^ 2 = 0) :
    v * f i = w * Real.sqrt (a i ^ 2 - f i ^ 2) := by
  have hsqrt_pos : 0 < Real.sqrt (a i ^ 2 - f i ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hsub)
  have hG : ∀ j : Fin N, overlapG (kind i) (kind j) w w b = -(kind j).sign * (4 / (3 * w)) :=
    fun j ↦ by rw [overlapG_equal_width (kind i) (kind j) hw b, hdark, SolitonKind.sign_dark]; ring
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun j ↦ g i j * ((kind j).sign * f j ^ 2)) (Finset.mem_univ i)).symm
  rw [hdark, SolitonKind.sign_dark] at hsplit; rw [hsplit] at hlin
  unfold dL_df_dark at hamp; simp_rw [hG] at hamp
  have hsum_s : (∑ j ∈ Finset.univ.erase i, g i j * f j ^ 2 * (-(kind j).sign * (4 / (3 * w)))) =
      -(4 / (3 * w)) * ∑ j ∈ Finset.univ.erase i, g i j * ((kind j).sign * f j ^ 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_s, show ∑ j ∈ Finset.univ.erase i, g i j * ((kind j).sign * f j ^ 2) =
    g i i * f i ^ 2 - w ^ 2 by linarith] at hamp
  have hmul := congrArg (fun z ↦ z * (w * Real.sqrt (a i ^ 2 - f i ^ 2))) hamp
  field_simp [hw.ne', hsqrt_pos.ne'] at hmul
  have hcleared : f i * (v * f i - w * Real.sqrt (a i ^ 2 - f i ^ 2)) * (3 * w) = 0 := by
    linear_combination (1 / 4 : ℝ) * hmul
  have h0 := (mul_eq_zero.mp hcleared).resolve_right (mul_ne_zero three_ne_zero hw.ne')
  linarith [(mul_eq_zero.mp h0).resolve_left hfi]

/-- Width and dark-amplitude Euler–Lagrange stationarity implies `IsSolitonParamValid`. -/
theorem variational_stationarity_implies_isSolitonParamValid {N : ℕ}
    (g : Matrix (Fin N) (Fin N) ℝ) (kind : Fin N → SolitonKind) (f a : Fin N → ℝ)
    {w v b : ℝ} (hw : 0 < w) (hf : ∀ i : Fin N, f i ≠ 0)
    (hdark_bound : ∀ i : Fin N, kind i = .dark → f i ^ 2 < a i ^ 2)
    (hEL_w : ∀ i : Fin N,
      dL_dw g kind f (fun _ ↦ w) (fun _ ↦ v) (fun _ ↦ (1 / 2) * (w ^ 2 + v ^ 2)) v
        (fun i j ↦ partialOverlapG (kind i) (kind j) w w b) i = 0)
    (hEL_dark : ∀ i : Fin N, kind i = .dark → dL_df_dark g kind f a w v b i = 0) :
    IsSolitonParamValid g kind f a w v := by
  have hlin := (eulerLagrange_widths_iff_linear_system g kind f hw hf).mp hEL_w
  rw [isSolitonParamValid_iff]
  exact ⟨hlin, fun i hdark ↦ ⟨(hdark_bound i hdark).le, eulerLagrange_dark_amp_eq_velocity
    g kind f a hw i hdark (hf i) (hdark_bound i hdark) (hEL_dark i hdark) (hlin i)⟩⟩

/-- Full variational stationarity implies `IsCNLSESolution`: solving all four Euler–Lagrange
systems at `w_i = w > 0` yields `φ_i = v`, `ξ_i' = (1/2)(w^2 + v^2)`, `IsSolitonParamValid`,
and `IsCNLSESolution g (solitonComponent g kind f a w v)`. -/
theorem variational_stationarity_implies_isCNLSESolution {N : ℕ}
    (g : Matrix (Fin N) (Fin N) ℝ) (kind : Fin N → SolitonKind) (f a φ ξ' : Fin N → ℝ)
    {w v b : ℝ} (hw : 0 < w) (hf : ∀ i : Fin N, f i ≠ 0)
    (hdark_bound : ∀ i : Fin N, kind i = .dark → f i ^ 2 < a i ^ 2)
    (hEL_phi : ∀ i : Fin N, kind i = .bright → dL_dphi (f i) w (φ i) v = 0)
    (hEL_w : ∀ i : Fin N,
      dL_dw g kind f (fun _ ↦ w) φ ξ' v
        (fun i j ↦ partialOverlapG (kind i) (kind j) w w b) i = 0)
    (hEL_bright : ∀ i : Fin N, kind i = .bright → dL_df_bright g kind f w v (ξ' i) b i = 0)
    (hEL_dark : ∀ i : Fin N, kind i = .dark → dL_df_dark g kind f a w v b i = 0) :
    (∀ i : Fin N, kind i = .bright → φ i = v ∧ ξ' i = (1 / 2) * (w ^ 2 + v ^ 2)) ∧
      IsSolitonParamValid g kind f a w v ∧
      IsCNLSESolution g (solitonComponent g kind f a w v) := by
  have hphi : ∀ i : Fin N, kind i = .bright → φ i = v := fun i hi ↦
    (eulerLagrange_phi_eq_zero_iff (hf i) hw (φ i) v).mp (hEL_phi i hi)
  have hlin : ∀ i : Fin N, (∑ j : Fin N, g i j * ((kind j).sign * f j ^ 2)) + w ^ 2 = 0 :=
    fun i ↦ by
    cases hk : kind i with
    | dark =>
      have hdw_eq : dL_dw g kind f (fun _ ↦ w) (fun _ ↦ v)
          (fun _ ↦ (1 / 2) * (w ^ 2 + v ^ 2)) v
          (fun i j ↦ partialOverlapG (kind i) (kind j) w w b) i = 0 := by
        have h := hEL_w i; unfold dL_dw at h ⊢; simpa [hk] using h
      have hscaled := eulerLagrange_width_equal_eq g kind f (v := v) (b := b) hw hf i
      rw [hdw_eq, mul_zero] at hscaled; exact hscaled.symm
    | bright =>
      have hwi := hEL_w i; have hbi := hEL_bright i hk
      have hdG : ∀ j : Fin N, partialOverlapG (kind i) (kind j) w w b =
          -(kind j).sign * (2 / (3 * w ^ 2)) := fun j ↦ by
        rw [partialOverlapG_equal_width (kind i) (kind j) hw b, hk, SolitonKind.sign_bright,
          one_mul]
      have hG : ∀ j : Fin N, overlapG (kind i) (kind j) w w b = (kind j).sign * (4 / (3 * w)) :=
        fun j ↦ by rw [overlapG_equal_width (kind i) (kind j) hw b, hk,
          SolitonKind.sign_bright, one_mul]
      unfold dL_dw at hwi; simp_rw [hdG, hphi i hk, hk, SolitonKind.darkIndicator_bright,
        sub_zero, mul_one, mul_zero, add_zero] at hwi
      unfold dL_df_bright at hbi; simp_rw [hG] at hbi
      set S := ∑ j ∈ Finset.univ.erase i, g i j * ((kind j).sign * f j ^ 2)
      rw [show (∑ j ∈ Finset.univ.erase i, g i j * f i ^ 2 * f j ^ 2 *
          (-(kind j).sign * (2 / (3 * w ^ 2)))) = -(2 / (3 * w ^ 2)) * f i ^ 2 * S from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring] at hwi
      rw [show (∑ j ∈ Finset.univ.erase i, g i j * f j ^ 2 * ((kind j).sign * (4 / (3 * w)))) =
          (4 / (3 * w)) * S from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring] at hbi
      have hwi_c := congrArg (fun z ↦ z * (3 * w ^ 2)) hwi
      have hbi_c := congrArg (fun z ↦ z * (3 * w)) hbi; field_simp [hw.ne'] at hwi_c hbi_c
      have hzero : -4 * (f i ^ 2 * (g i i * f i ^ 2 + S + w ^ 2)) = 0 := by
        linear_combination f i * hbi_c + 2 * hwi_c
      have hsum_eq :=
        ((mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (by norm_num))).resolve_left
        (pow_ne_zero 2 (hf i)))
      have hsplit := (Finset.add_sum_erase Finset.univ
        (fun j ↦ g i j * ((kind j).sign * f j ^ 2)) (Finset.mem_univ i)).symm
      rw [hk, SolitonKind.sign_bright, one_mul] at hsplit; linarith
  have hvalid : IsSolitonParamValid g kind f a w v := by
    rw [isSolitonParamValid_iff]
    exact ⟨hlin, fun i hi ↦ ⟨(hdark_bound i hi).le, eulerLagrange_dark_amp_eq_velocity
      g kind f a hw i hi (hf i) (hdark_bound i hi) (hEL_dark i hi) (hlin i)⟩⟩
  exact ⟨fun i hi ↦ ⟨hphi i hi, eulerLagrange_bright_amp_eq_phase_rate g kind f hw i hi (hf i)
    (hEL_bright i hi) (hlin i)⟩, hvalid, solitonComponent_isCNLSESolution g kind f a w v hvalid⟩

/-- Direct `deriv` Euler–Lagrange stationarity implies `IsSolitonParamValid` and
`IsCNLSESolution g (solitonComponent g kind f a w v)`. -/
theorem variational_deriv_stationarity_implies_isCNLSESolution {N : ℕ}
    (g : Matrix (Fin N) (Fin N) ℝ) (hg : g.IsSymm) (kind : Fin N → SolitonKind)
    (f a φ ξ' : Fin N → ℝ) {w v b : ℝ} (hw : 0 < w) (hf : ∀ i : Fin N, f i ≠ 0)
    (hdark_bound : ∀ i : Fin N, kind i = .dark → 0 < a i ∧ f i ^ 2 < a i ^ 2)
    (hEL_phi : ∀ i : Fin N, kind i = .bright →
      deriv (fun u ↦ integratedLagrangian g kind f a (fun _ ↦ w)
        (Function.update φ i u) ξ' v (fun r s ↦ overlapG (kind r) (kind s) w w b)) (φ i) = 0)
    (hEL_w : ∀ i : Fin N,
      deriv (fun u ↦ integratedLagrangian g kind f a (Function.update (fun _ ↦ w) i u) φ ξ' v
        (fun r s ↦ overlapG (kind r) (kind s)
          (Function.update (fun _ ↦ w) i u r) (Function.update (fun _ ↦ w) i u s) b)) w = 0)
    (hEL_bright : ∀ i : Fin N, kind i = .bright →
      deriv (fun u ↦ integratedLagrangian g kind (Function.update f i u) a
        (fun _ ↦ w) φ ξ' v (fun r s ↦ overlapG (kind r) (kind s) w w b)) (f i) = 0)
    (hEL_dark : ∀ i : Fin N, kind i = .dark →
      deriv (fun u ↦ integratedLagrangian g kind (Function.update f i u) a
        (fun _ ↦ w) φ ξ' v (fun r s ↦ overlapG (kind r) (kind s) w w b)) (f i) = 0) :
    (∀ i : Fin N, kind i = .bright → φ i = v ∧ ξ' i = (1 / 2) * (w ^ 2 + v ^ 2)) ∧
      IsSolitonParamValid g kind f a w v ∧
      IsCNLSESolution g (solitonComponent g kind f a w v) := by
  have hEL_phi' : ∀ i : Fin N, kind i = .bright → dL_dphi (f i) w (φ i) v = 0 := fun i hi ↦ by
    rw [← (hasDerivAt_integratedLagrangian_phi g kind f a (fun _ ↦ w) φ ξ' v
      (fun r s ↦ overlapG (kind r) (kind s) w w b) i hi).deriv]; exact hEL_phi i hi
  have hphi : ∀ i : Fin N, kind i = .bright → φ i = v := fun i hi ↦
    (eulerLagrange_phi_eq_zero_iff (hf i) hw (φ i) v).mp (hEL_phi' i hi)
  have hEL_w' : ∀ i : Fin N,
      dL_dw g kind f (fun _ ↦ w) φ ξ' v
        (fun i j ↦ partialOverlapG (kind i) (kind j) w w b) i = 0 := fun i ↦ by
    rw [← (hasDerivAt_integratedLagrangian_w g hg kind f a (fun _ ↦ w) φ ξ' v b
      (fun _ ↦ hw) i).deriv]; exact hEL_w i
  have hEL_bright' : ∀ i : Fin N, kind i = .bright →
      dL_df_bright g kind f w v (ξ' i) b i = 0 := fun i hi ↦ by
    have hd := (hasDerivAt_f_bright_aux g hg kind f a φ ξ' w v b i hi).deriv
    rw [hphi i hi] at hd; have hgoal := hEL_bright i hi; rw [hd] at hgoal
    rw [dL_df_bright]; convert hgoal using 1; ring
  have hEL_dark' : ∀ i : Fin N, kind i = .dark → dL_df_dark g kind f a w v b i = 0 := fun i hi ↦ by
    rw [← (hasDerivAt_f_dark_aux g hg kind f a φ ξ' w v b hw i hi
      (hdark_bound i hi).1 (hdark_bound i hi).2).deriv]; exact hEL_dark i hi
  exact variational_stationarity_implies_isCNLSESolution g kind f a φ ξ' hw hf
    (fun i hi ↦ (hdark_bound i hi).2) hEL_phi' hEL_w' hEL_bright' hEL_dark'

/-- Non-degenerate joint-hypothesis witness for the variational method: a symmetric non-Manakov
two-component bright-dark system where all four actual `deriv` Euler–Lagrange equations vanish,
`IsSolitonParamValid` holds, and `solitonComponent` solves the CNLSE. -/
theorem exists_nondegenerate_variational_solution :
    ∃ (g : Matrix (Fin 2) (Fin 2) ℝ) (kind : Fin 2 → SolitonKind)
      (f a φ ξ' : Fin 2 → ℝ) (w v b : ℝ),
      g 0 0 ≠ g 0 1 ∧ g.IsSymm ∧ 0 < w ∧ v ≠ 0 ∧ f 0 ≠ 0 ∧ f 1 ≠ 0 ∧
      (∀ i : Fin 2, kind i = .dark → 0 < a i ∧ f i ^ 2 < a i ^ 2) ∧
      (∀ i : Fin 2, kind i = .bright →
        deriv (fun u ↦ integratedLagrangian g kind f a (fun _ ↦ w)
          (Function.update φ i u) ξ' v (fun r s ↦ overlapG (kind r) (kind s) w w b)) (φ i) = 0) ∧
      (∀ i : Fin 2, deriv (fun u ↦ integratedLagrangian g kind f a
          (Function.update (fun _ ↦ w) i u) φ ξ' v
          (fun r s ↦ overlapG (kind r) (kind s)
            (Function.update (fun _ ↦ w) i u r) (Function.update (fun _ ↦ w) i u s) b)) w = 0) ∧
      (∀ i : Fin 2, kind i = .bright →
        deriv (fun u ↦ integratedLagrangian g kind (Function.update f i u) a
          (fun _ ↦ w) φ ξ' v (fun r s ↦ overlapG (kind r) (kind s) w w b)) (f i) = 0) ∧
      (∀ i : Fin 2, kind i = .dark →
        deriv (fun u ↦ integratedLagrangian g kind (Function.update f i u) a
          (fun _ ↦ w) φ ξ' v (fun r s ↦ overlapG (kind r) (kind s) w w b)) (f i) = 0) ∧
      IsSolitonParamValid g kind f a w v ∧ IsCNLSESolution g (solitonComponent g kind f a w v) := by
  let g : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1; 1, 5 / 4]
  let kind : Fin 2 → SolitonKind := ![.bright, .dark]
  let f : Fin 2 → ℝ := ![1, Real.sqrt 2]; let a : Fin 2 → ℝ := ![0, 2]
  let w : ℝ := Real.sqrt (3 / 2); let φ : Fin 2 → ℝ := ![w, w]
  let ξ' : Fin 2 → ℝ := ![(1 / 2) * (w ^ 2 + w ^ 2), (1 / 2) * (w ^ 2 + w ^ 2)]
  have hw : 0 < w := Real.sqrt_pos.mpr (by norm_num)
  have hw_sq : w ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have hsymm : g.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hf_ne : ∀ i : Fin 2, f i ≠ 0 := fun i ↦ by fin_cases i <;> simp [f]
  have hdark_bound : ∀ i : Fin 2, kind i = .dark → 0 < a i ∧ f i ^ 2 < a i ^ 2 := fun i hi ↦ by
    fin_cases i; · simp [kind] at hi
    · exact ⟨by norm_num [a], by
        change (Real.sqrt 2) ^ 2 < (2 : ℝ) ^ 2; rw [Real.sq_sqrt (by norm_num)]; norm_num⟩
  have hlin : ∀ i : Fin 2, (∑ j : Fin 2, g i j * ((kind j).sign * f j ^ 2)) + w ^ 2 = 0 :=
    fun i ↦ by
    rw [Fin.sum_univ_two]; fin_cases i <;>
      · dsimp [g, kind, f]; rw [hw_sq, Real.sq_sqrt (by norm_num)]; norm_num
  have hEL_phi : ∀ i : Fin 2, kind i = .bright →
      deriv (fun u ↦ integratedLagrangian g kind f a (fun _ ↦ w)
        (Function.update φ i u) ξ' w (fun r s ↦ overlapG (kind r) (kind s) w w 0)) (φ i) = 0 :=
    fun i hi ↦ by
      rw [(hasDerivAt_integratedLagrangian_phi g kind f a (fun _ ↦ w) φ ξ' w
        (fun r s ↦ overlapG (kind r) (kind s) w w 0) i hi).deriv]
      fin_cases i
      · simp [dL_dphi, φ]
      · simp [kind] at hi
  have hEL_w : ∀ i : Fin 2,
      deriv (fun u ↦ integratedLagrangian g kind f a (Function.update (fun _ ↦ w) i u) φ ξ' w
        (fun r s ↦ overlapG (kind r) (kind s)
          (Function.update (fun _ ↦ w) i u r) (Function.update (fun _ ↦ w) i u s) 0)) w = 0 :=
    fun i ↦ by
      have hd := (hasDerivAt_integratedLagrangian_w g hsymm kind f a (fun _ ↦ w) φ ξ' w 0
        (fun _ ↦ hw) i).deriv
      change deriv _ w = _ at hd
      rw [hd, show φ = fun _ ↦ w from funext fun j ↦ by fin_cases j <;> rfl,
        show ξ' = fun _ ↦ (1 / 2) * (w ^ 2 + w ^ 2) from funext fun j ↦ by fin_cases j <;> rfl]
      have hscaled := eulerLagrange_width_equal_eq g kind f (v := w) (b := 0) hw hf_ne i
      rw [hlin i] at hscaled
      exact (mul_eq_zero.mp hscaled).resolve_left (mul_ne_zero (SolitonKind.sign_ne_zero _)
        (div_ne_zero (mul_ne_zero three_ne_zero (pow_ne_zero 2 hw.ne'))
          (mul_ne_zero two_ne_zero (pow_ne_zero 2 (hf_ne i)))))
  have hEL_bright : ∀ i : Fin 2, kind i = .bright →
      deriv (fun u ↦ integratedLagrangian g kind (Function.update f i u) a
        (fun _ ↦ w) φ ξ' w (fun r s ↦ overlapG (kind r) (kind s) w w 0)) (f i) = 0 :=
    fun i hi ↦ by
      rw [(hasDerivAt_f_bright_aux g hsymm kind f a φ ξ' w w 0 i hi).deriv]
      fin_cases i; swap; · simp [kind] at hi
      dsimp [g, kind, f, φ, ξ']
      rw [show (Finset.univ.erase (0 : Fin 2)) = {1} by decide, Finset.sum_singleton,
        overlapG_equal_width _ _ hw 0]
      simp [SolitonKind.sign_bright, SolitonKind.sign_dark]
      field_simp [hw.ne']; rw [hw_sq]; ring
  have hEL_dark : ∀ i : Fin 2, kind i = .dark →
      deriv (fun u ↦ integratedLagrangian g kind (Function.update f i u) a
        (fun _ ↦ w) φ ξ' w (fun r s ↦ overlapG (kind r) (kind s) w w 0)) (f i) = 0 :=
    fun i hi ↦ by
      rw [(hasDerivAt_f_dark_aux g hsymm kind f a φ ξ' w w 0 hw i hi
        (hdark_bound i hi).1 (hdark_bound i hi).2).deriv]
      fin_cases i; · simp [kind] at hi
      dsimp [g, kind, f, a, dL_df_dark]
      rw [show (Finset.univ.erase (1 : Fin 2)) = {0} by decide, Finset.sum_singleton,
        overlapG_equal_width _ _ hw 0,
        show (2 : ℝ) ^ 2 - (Real.sqrt 2) ^ 2 = 2 by rw [Real.sq_sqrt (by norm_num)]; norm_num]
      simp [SolitonKind.sign_bright, SolitonKind.sign_dark]
      field_simp [hw.ne']; rw [hw_sq]
      rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]; ring
  have hsol := variational_deriv_stationarity_implies_isCNLSESolution g hsymm kind f a φ ξ' hw hf_ne
    hdark_bound hEL_phi hEL_w hEL_bright hEL_dark
  exact ⟨g, kind, f, a, φ, ξ', w, w, 0, by norm_num [g], hsymm, hw, hw.ne', hf_ne 0, hf_ne 1,
    hdark_bound, hEL_phi, hEL_w, hEL_bright, hEL_dark, hsol.2.1, hsol.2.2⟩

end Papers.arxiv_2208_05696
