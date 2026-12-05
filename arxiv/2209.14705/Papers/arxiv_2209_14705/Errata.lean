module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Vassena, "Structural conditions for
   saddle-node bifurcations in chemical reaction networks", arXiv:2209.14705,
   https://arxiv.org/abs/2209.14705v2, DOI: https://doi.org/10.1137/22M1527933. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2209_14705.Unfolding

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Counterexamples and Repaired Characterizations for Source Discrepancies

Formalizes concrete examples on canonical `ChemicalNetwork` and Hill-kinetics carriers, together
with sharp repaired characterizations, for the mathematical discrepancies noted in
`VassenSN_revised.tex` (`arXiv:2209.14705`), under standard Lean axioms.

## Summary of items (`VassenSN_revised.tex`, `arXiv:2209.14705`)
1. **Quadratic `(SN3)` non-vanishing (`\label{sn3noneq0}`, L430–434 & L946–956)**:
   Constructs `sn3CounterexampleNetwork : ChemicalNetwork (Fin 2) (Fin 4)` ($A \to B$,
   $A + B \to 2A$, $B \to 2B$, $B \to \varnothing$), verifies `IsPosEquilibriumRate`, `IsSNPair`,
   and `HasSimpleZeroEigenvalue` at $\mathbf{r}' = \mathbf{1}$, and shows
   $w^T \partial^2_x g[v, v] = 0$ identically for all $\mathbf{r}''$ and all smooth chemical
   realizations on `posOrthant (Fin 2)`, paired with `sn3_quadForm_not_identically_zero_iff`.
2. **Boundary equality in `\eqref{posb1}` vs strict positivity in `\eqref{bconst}` (L476 & L481)**:
   Shows $\bar{r}_j / \bar{r}'_{jm} = \bar{x}_m / s^j_m$ gives $\mathpzc{b}^j_m = 0$, whereas
   $\bar{x}_m / (c^j_m s^j_m) < \bar{r}_j / \bar{r}'_{jm}$ is necessary and sufficient for
   $0 < \mathpzc{b}^j_m$.
3. **Hill parameter calibration `\eqref{bconst}` (L480–482, L496) and diagonal second derivative
   `f''_{jmm}(c)` (L1053)**:
   At $(\bar{x}, c, s, \bar{r}, \bar{r}') = (2, 2, 1, 8, 2)$, `\eqref{bconst}` gives
   $f'(2) = 8 / 3 \neq 2$, while `repairedHillParamB` achieves $f(\bar{x}) = \bar{r}$,
   $f'(\bar{x}) = \bar{r}'$, and $f''(\bar{x}) = -(c + 1)\bar{r}' / \bar{x} +
   (\bar{r}')^2 / \bar{r} (1 + 1 / s) = -2$ (compared with $-3 / 2$ from L1053).
4. **Sign in Example I second-derivative difference (L528–532 & L554)**:
   Computes $f_1''(1) = -3 / 2$, $f_2''(1) = -13 / 8$, and $f_1''(1) - f_2''(1) = 1 / 8 \neq 0$.
-/

public section

namespace Papers.arxiv_2209_14705

open Filter Matrix Set Topology
open scoped ContDiff Matrix

/-! ### Item 1: Quadratic `(SN3)` Non-Vanishing (`\label{sn3noneq0}`, L430–434) -/

section Erratum1SN3Lemma

/-- Two-species, four-reaction network with reactions $A \to B$, $A + B \to 2A$, $B \to 2B$,
and $B \to \varnothing$ on species `0` ($A$) and `1` ($B$). -/
@[expose] def sn3CounterexampleNetwork : ChemicalNetwork (Fin 2) (Fin 4) where
  reactantCoeff := ![![1, 0], ![1, 1], ![0, 1], ![0, 1]]
  productCoeff := ![![0, 1], ![2, 0], ![0, 2], ![0, 0]]
  reactantCoeff_nonneg j m := by fin_cases j <;> fin_cases m <;> norm_num
  productCoeff_nonneg j m := by fin_cases j <;> fin_cases m <;> norm_num

/-- Positive equilibrium flux vector $\bar{\mathbf{r}} = (1, 1, 1, 1)^T$. -/
@[expose] def sn3CounterexampleRate : Fin 4 → ℝ := ![1, 1, 1, 1]

/-- `sn3CounterexampleRate` is a strictly positive equilibrium rate vector of
`sn3CounterexampleNetwork`. -/
theorem sn3Counterexample_isPosEquilibriumRate :
    sn3CounterexampleNetwork.IsPosEquilibriumRate sn3CounterexampleRate := by
  refine ⟨fun j ↦ by fin_cases j <;> norm_num [sn3CounterexampleRate], ?_⟩
  ext m; fin_cases m <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    sn3CounterexampleNetwork, sn3CounterexampleRate] <;> norm_num

/-- First Child Selection $\mathbf{J}_1 = (0, 2)$ on `sn3CounterexampleNetwork`. -/
@[expose] def sn3CounterexampleCS1 : ChildSelection sn3CounterexampleNetwork where
  toFun := ![0, 2]
  injective' a b hab := by fin_cases a <;> fin_cases b <;> simp at hab ⊢
  reactant' m := by fin_cases m <;> simp [sn3CounterexampleNetwork]

/-- Second Child Selection $\mathbf{J}_2 = (0, 3)$ on `sn3CounterexampleNetwork`. -/
@[expose] def sn3CounterexampleCS2 : ChildSelection sn3CounterexampleNetwork where
  toFun := ![0, 3]
  injective' a b hab := by fin_cases a <;> fin_cases b <;> simp at hab ⊢
  reactant' m := by fin_cases m <;> simp [sn3CounterexampleNetwork]

/-- Behavior coefficients $\alpha_{\mathbf{J}_1} = -1$, $\alpha_{\mathbf{J}_2} = 1$, and
Hamming distance $d(\mathbf{J}_1, \mathbf{J}_2) = 1$. -/
theorem sn3Counterexample_cs_coeffs_and_dist :
    behaviorCoeff sn3CounterexampleCS1 = -1 ∧ behaviorCoeff sn3CounterexampleCS2 = 1 ∧
    csDist sn3CounterexampleCS1 sn3CounterexampleCS2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [behaviorCoeff_def, Matrix.det_fin_two]
    change ((0 : ℝ) - 1) * (2 - 1) - (0 - 0) * (1 - 0) = -1; norm_num
  · rw [behaviorCoeff_def, Matrix.det_fin_two]
    change ((0 : ℝ) - 1) * (0 - 1) - (0 - 0) * (1 - 0) = 1; norm_num
  · have hf : (Finset.univ.filter fun m : Fin 2 ↦
        sn3CounterexampleCS1 m ≠ sn3CounterexampleCS2 m) = {1} := by decide
    rw [csDist_def, hf, Finset.card_singleton]

/-- `(sn3CounterexampleCS1, sn3CounterexampleCS2)` forms an SN-pair of
`sn3CounterexampleNetwork`. -/
theorem sn3Counterexample_hasSNPair :
    IsSNPair sn3CounterexampleCS1 sn3CounterexampleCS2 := by
  obtain ⟨hc1, hc2, hd⟩ := sn3Counterexample_cs_coeffs_and_dist
  have h1 : IsNonzeroCS sn3CounterexampleCS1 := by
    change behaviorCoeff _ ≠ 0; rw [hc1]; norm_num
  have h2 : IsNonzeroCS sn3CounterexampleCS2 := by
    change behaviorCoeff _ ≠ 0; rw [hc2]; norm_num
  refine ⟨isMinimalDistance_of_dist_eq_one h1 h2 hd, by rw [hc1, hc2]; norm_num, ?_⟩
  let Jp : PartialChildSelection sn3CounterexampleNetwork 1 :=
    { toFun := fun _ ↦ 0
      injective' := fun ⟨a, ha⟩ ⟨b, hb⟩ _ ↦ by revert ha hb; fin_cases a <;> fin_cases b <;> simp
      reactant' := fun ⟨n, hn⟩ ↦ by revert hn; fin_cases n <;> simp [sn3CounterexampleNetwork] }
  refine ⟨1, Jp, by decide, ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · have : Subsingleton {n : Fin 2 // n ≠ 1} :=
      ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by revert ha hb; fin_cases a <;> fin_cases b <;> simp⟩
    rw [partialBehaviorCoeff_def, Matrix.det_eq_elem_of_subsingleton _ ⟨0, by decide⟩]
    change sn3CounterexampleNetwork.stoichMatrix 0 0 ≠ 0; simp [sn3CounterexampleNetwork]
  · revert hn; fin_cases n <;> [exact fun _ ↦ Or.inl rfl; simp]

/-- `sn3CounterexampleNetwork` possesses a nonzero Child Selection ($P \not\equiv 0$). -/
theorem sn3Counterexample_exists_nonzeroCS :
    ∃ J : ChildSelection sn3CounterexampleNetwork, IsNonzeroCS J :=
  ⟨sn3CounterexampleCS1, sn3Counterexample_hasSNPair.1.2.1⟩

/-- Strictly positive symbolic derivative matrix $\bar{r}'_{jm} = 1$. -/
@[expose] def sn3CounterexampleDeriv : Fin 4 → Fin 2 → ℝ := fun _ _ ↦ 1

/-- Entrywise evaluation of `sn3CounterexampleDeriv`. -/
@[simp, grind =] theorem sn3CounterexampleDeriv_apply (j : Fin 4) (m : Fin 2) :
    sn3CounterexampleDeriv j m = 1 := rfl

/-- Symbolic Jacobian $G(\mathbf{1}) = \begin{pmatrix} 0 & 1 \\ 0 & -1 \end{pmatrix}$ of
`sn3CounterexampleNetwork`. -/
theorem sn3Counterexample_symbolicJacobian_eq :
    sn3CounterexampleNetwork.symbolicJacobian sn3CounterexampleDeriv = !![0, 1; 0, -1] := by
  have hact : ∀ (j : Fin 4) (n : Fin 2),
      sn3CounterexampleNetwork.activeDeriv sn3CounterexampleDeriv j n =
        if sn3CounterexampleNetwork.reactantCoeff j n ≠ 0 then 1 else 0 := fun j n ↦ by
    by_cases hr : sn3CounterexampleNetwork.IsReactant j n
    · rw [sn3CounterexampleNetwork.activeDeriv_of_isReactant _ hr]; simp at hr; simp [hr]
    · rw [sn3CounterexampleNetwork.activeDeriv_of_not_isReactant _ hr]; simp at hr; simp [hr]
  ext m n; fin_cases m <;> fin_cases n <;>
    simp only [ChemicalNetwork.symbolicJacobian_apply, hact, Fin.sum_univ_four] <;>
    simp [sn3CounterexampleNetwork] <;> norm_num

/-- At `sn3CounterexampleDeriv`, `behaviorPoly = 0`, `adjTracePoly = -1 ≠ 0`, and the symbolic
Jacobian has an algebraically simple zero eigenvalue. -/
theorem sn3Counterexample_simpleZero :
    sn3CounterexampleNetwork.behaviorPoly sn3CounterexampleDeriv = 0 ∧
    sn3CounterexampleNetwork.adjTracePoly sn3CounterexampleDeriv = -1 ∧
    sn3CounterexampleNetwork.adjTracePoly sn3CounterexampleDeriv ≠ 0 ∧
    HasSimpleZeroEigenvalue
      (sn3CounterexampleNetwork.symbolicJacobian sn3CounterexampleDeriv) := by
  have hP : sn3CounterexampleNetwork.behaviorPoly sn3CounterexampleDeriv = 0 := by
    rw [ChemicalNetwork.behaviorPoly_def, sn3Counterexample_symbolicJacobian_eq,
      Matrix.det_fin_two]; norm_num
  have hA : sn3CounterexampleNetwork.adjTracePoly sn3CounterexampleDeriv = -1 := by
    rw [ChemicalNetwork.adjTracePoly_def, sn3Counterexample_symbolicJacobian_eq,
      Matrix.adjugate_fin_two, Matrix.trace_fin_two]; norm_num
  have hAne : sn3CounterexampleNetwork.adjTracePoly sn3CounterexampleDeriv ≠ 0 := by
    rw [hA]; norm_num
  exact ⟨hP, hA, hAne,
    (hasSimpleZeroEigenvalue_iff_det_eq_zero_and_adjTrace_ne_zero _).mpr ⟨hP, hAne⟩⟩

/-- Right kernel vector $v = (1, 0)^T$ of $G(\mathbf{1})$. -/
@[expose] def sn3CounterexampleRightVec : Fin 2 → ℝ := ![1, 0]

/-- Left kernel vector $w = (1, 1)^T$ of $G(\mathbf{1})$. -/
@[expose] def sn3CounterexampleLeftVec : Fin 2 → ℝ := ![1, 1]

/-- Nonvanishing right and left kernel equations for `sn3CounterexampleRightVec` and
`sn3CounterexampleLeftVec`. -/
theorem sn3Counterexample_nullvectors :
    sn3CounterexampleRightVec ≠ 0 ∧
    sn3CounterexampleNetwork.symbolicJacobian sn3CounterexampleDeriv *ᵥ
      sn3CounterexampleRightVec = 0 ∧
    sn3CounterexampleLeftVec ≠ 0 ∧
    sn3CounterexampleLeftVec ᵥ*
      sn3CounterexampleNetwork.symbolicJacobian sn3CounterexampleDeriv = 0 := by
  refine ⟨fun h ↦ by have := congrFun h 0; norm_num [sn3CounterexampleRightVec] at this, ?_,
    fun h ↦ by have := congrFun h 0; norm_num [sn3CounterexampleLeftVec] at this, ?_⟩
  · rw [sn3Counterexample_symbolicJacobian_eq]
    ext m; fin_cases m <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      sn3CounterexampleRightVec]
  · rw [sn3Counterexample_symbolicJacobian_eq]
    ext m; fin_cases m <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      sn3CounterexampleLeftVec]

/-- Identical vanishing of the symbolic `(SN3)` quadratic form at `sn3CounterexampleDeriv`: for
every second-derivative array `r''`,
`sn3CounterexampleLeftVec ⬝ᵥ sn3CounterexampleNetwork.symbolicSecondDerivQuadForm r'' v = 0`. -/
theorem sn3Counterexample_quadForm_eq_zero (r'' : Fin 4 → Fin 2 → Fin 2 → ℝ) :
    sn3CounterexampleLeftVec ⬝ᵥ
      sn3CounterexampleNetwork.symbolicSecondDerivQuadForm r'' sn3CounterexampleRightVec = 0 := by
  rw [ChemicalNetwork.dotProduct_symbolicSecondDerivQuadForm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun n₁ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun n₂ _ ↦ ?_
  by_cases hr : sn3CounterexampleNetwork.IsReactant j n₁ ∧ sn3CounterexampleNetwork.IsReactant j n₂
  · rw [sn3CounterexampleNetwork.activeSecondDeriv_of_isReactant r'' hr.1 hr.2]
    have hr1 : sn3CounterexampleNetwork.reactantCoeff j n₁ ≠ 0 := by simpa using hr.1
    revert hr1; fin_cases j <;> fin_cases n₁ <;>
      norm_num [dotProduct, Fin.sum_univ_two, sn3CounterexampleNetwork,
        sn3CounterexampleLeftVec, sn3CounterexampleRightVec]
  · rw [sn3CounterexampleNetwork.activeSecondDeriv_of_not r'' hr]; ring

/-- For every smooth chemical rate family `f` of `sn3CounterexampleNetwork` on `posOrthant` and
every positive state `xbar`, $w^T D^2(S f)(\bar{x})[v, v] = 0$. -/
theorem sn3Counterexample_crnDrift_secondDeriv_eq_zero
    {f : Fin 4 → (Fin 2 → ℝ) → ℝ} (hf : ∀ j, sn3CounterexampleNetwork.IsChemical j (f j))
    {xbar : Fin 2 → ℝ} (hxbar : xbar ∈ posOrthant (Fin 2)) :
    sn3CounterexampleLeftVec ⬝ᵥ
      fderiv ℝ (fderiv ℝ (sn3CounterexampleNetwork.crnDrift f)) xbar
        sn3CounterexampleRightVec sn3CounterexampleRightVec = 0 := by
  rw [sn3CounterexampleNetwork.fderiv_fderiv_crnDrift_eq_symbolicSecondDerivQuadForm
    (isOpen_posOrthant (Fin 2)) hf hxbar]
  exact sn3Counterexample_quadForm_eq_zero _

/-- Concrete Michaelis-Menten rate family on `sn3CounterexampleNetwork` realizing equilibrium at
$\bar{x} = (1, 1)$ with unit reactant partial derivatives. -/
@[expose] noncomputable def sn3CounterexampleMMRates (j : Fin 4) (x : Fin 2 → ℝ) : ℝ :=
  match j with
  | 0 => 4 * (x 0 / (1 + x 0))
  | 1 => 8 * ((x 0 / (1 + x 0)) * (x 1 / (1 + x 1)))
  | 2 => 4 * (x 1 / (1 + x 1))
  | 3 => 4 * (x 1 / (1 + x 1))

private lemma hasFDerivAt_mmUnit (m : Fin 2) {x : Fin 2 → ℝ} (hx : 0 < x m) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ y m / (1 + y m))
      (((1 + x m) ^ 2)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) m) x := by
  have hne : 1 + x m ≠ 0 := by linarith
  have h1d : HasDerivAt (fun t : ℝ ↦ t / (1 + t)) (((1 + x m) ^ 2)⁻¹) (x m) :=
    ((hasDerivAt_id (x m)).div ((hasDerivAt_id (x m)).const_add 1) hne).congr_deriv
      (by dsimp; field_simp [hne]; ring)
  refine (h1d.hasFDerivAt.comp x
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) m).hasFDerivAt).congr_fderiv ?_
  ext v; simp [mul_comm]

/-- Non-vacuity witness on `posOrthant (Fin 2)`: `sn3CounterexampleMMRates` is monotone chemical,
is at equilibrium at $\bar{x} = (1, 1)$, and satisfies $\partial f_j / \partial x_m(\bar{x}) = 1$
on all reactants, while having $w^T D^2(S f)(\bar{x})[v, v] = 0$. -/
theorem sn3CounterexampleMMRates_realizes_equilibrium_with_zero_sn3 :
    (![1, 1] : Fin 2 → ℝ) ∈ posOrthant (Fin 2) ∧
    (∀ j, sn3CounterexampleNetwork.IsMonotoneChemical j (sn3CounterexampleMMRates j)) ∧
    sn3CounterexampleNetwork.crnDrift sn3CounterexampleMMRates ![1, 1] = 0 ∧
    (∀ j m, sn3CounterexampleNetwork.IsReactant j m →
      fderiv ℝ (sn3CounterexampleMMRates j) ![1, 1] (Pi.single m 1) = 1) ∧
    sn3CounterexampleLeftVec ⬝ᵥ
      fderiv ℝ (fderiv ℝ (sn3CounterexampleNetwork.crnDrift sn3CounterexampleMMRates))
        ![1, 1] sn3CounterexampleRightVec sn3CounterexampleRightVec = 0 := by
  have hxbar : (![1, 1] : Fin 2 → ℝ) ∈ posOrthant (Fin 2) := fun m ↦ by fin_cases m <;> norm_num
  have hunit : ∀ m : Fin 2,
      ContDiffOn ℝ ∞ (fun x : Fin 2 → ℝ ↦ x m / (1 + x m)) (posOrthant (Fin 2)) := fun m ↦ by
    have hc : ContDiffOn ℝ ∞ (fun x : Fin 2 → ℝ ↦ x m) (posOrthant (Fin 2)) :=
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) m).contDiffOn
    exact hc.div (contDiffOn_const.add hc) fun x hx ↦ by linarith [hx m]
  have hfd_s : ∀ (m : Fin 2) {x : Fin 2 → ℝ}, x ∈ posOrthant (Fin 2) →
      fderiv ℝ (fun y : Fin 2 → ℝ ↦ 4 * (y m / (1 + y m))) x (Pi.single m 1) =
        4 * ((1 + x m) ^ 2)⁻¹ := fun m _ hx ↦ by
    rw [((hasFDerivAt_mmUnit m (hx m)).const_mul 4).fderiv]; simp
  have hfd1 : ∀ {x : Fin 2 → ℝ}, x ∈ posOrthant (Fin 2) →
      fderiv ℝ (sn3CounterexampleMMRates 1) x (Pi.single 0 1) =
        8 * (((1 + x 0) ^ 2)⁻¹ * (x 1 / (1 + x 1))) ∧
      fderiv ℝ (sn3CounterexampleMMRates 1) x (Pi.single 1 1) =
        8 * ((x 0 / (1 + x 0)) * ((1 + x 1) ^ 2)⁻¹) := fun hx ↦ by
    have hmul : HasFDerivAt (sn3CounterexampleMMRates 1) _ _ :=
      ((hasFDerivAt_mmUnit 0 (hx 0)).mul (hasFDerivAt_mmUnit 1 (hx 1))).const_mul 8
    rw [hmul.fderiv]; constructor <;> simp; ring
  have hreact_fd : ∀ {x : Fin 2 → ℝ}, x ∈ posOrthant (Fin 2) → ∀ j m,
      sn3CounterexampleNetwork.IsReactant j m →
      0 < fderiv ℝ (sn3CounterexampleMMRates j) x (Pi.single m 1) ∧
      (x = ![1, 1] → fderiv ℝ (sn3CounterexampleMMRates j) x (Pi.single m 1) = 1) := by
    intro x hx j m hm
    have := hx 0; have := hx 1
    fin_cases j <;> fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hm ⊢
    · rw [show fderiv ℝ (sn3CounterexampleMMRates 0) x (Pi.single 0 1) = _ from hfd_s 0 hx]
      exact ⟨by positivity, fun h ↦ by subst h; norm_num⟩
    · exfalso; simp [sn3CounterexampleNetwork] at hm
    · rw [(hfd1 hx).1]; exact ⟨by positivity, fun h ↦ by subst h; norm_num⟩
    · rw [(hfd1 hx).2]; exact ⟨by positivity, fun h ↦ by subst h; norm_num⟩
    · exfalso; simp [sn3CounterexampleNetwork] at hm
    · rw [show fderiv ℝ (sn3CounterexampleMMRates 2) x (Pi.single 1 1) = _ from hfd_s 1 hx]
      exact ⟨by positivity, fun h ↦ by subst h; norm_num⟩
    · exfalso; simp [sn3CounterexampleNetwork] at hm
    · rw [show fderiv ℝ (sn3CounterexampleMMRates 3) x (Pi.single 1 1) = _ from hfd_s 1 hx]
      exact ⟨by positivity, fun h ↦ by subst h; norm_num⟩
  have hchem : ∀ j, sn3CounterexampleNetwork.IsChemical j (sn3CounterexampleMMRates j) := by
    refine fun j ↦ ⟨Subset.rfl, ?_, fun x hx ↦ ?_, fun x _ y _ hxy ↦ ?_⟩
    · fin_cases j <;> [exact contDiffOn_const.mul (hunit 0);
        exact contDiffOn_const.mul ((hunit 0).mul (hunit 1));
        exact contDiffOn_const.mul (hunit 1); exact contDiffOn_const.mul (hunit 1)]
    · have := hx 0; have := hx 1; fin_cases j <;> dsimp [sn3CounterexampleMMRates] <;> positivity
    · fin_cases j
      · simp [sn3CounterexampleMMRates, hxy 0 (by simp [sn3CounterexampleNetwork])]
      · simp [sn3CounterexampleMMRates, hxy 0 (by simp [sn3CounterexampleNetwork]),
          hxy 1 (by simp [sn3CounterexampleNetwork])]
      · simp [sn3CounterexampleMMRates, hxy 1 (by simp [sn3CounterexampleNetwork])]
      · simp [sn3CounterexampleMMRates, hxy 1 (by simp [sn3CounterexampleNetwork])]
  refine ⟨hxbar, fun j ↦ ⟨hchem j, fun x hx m hm ↦ (hreact_fd hx j m hm).1⟩, ?_,
    fun j m hm ↦ (hreact_fd hxbar j m hm).2 rfl,
    sn3Counterexample_crnDrift_secondDeriv_eq_zero hchem hxbar⟩
  ext m; fin_cases m <;> simp [ChemicalNetwork.crnDrift_apply, Fin.sum_univ_four,
    sn3CounterexampleNetwork, sn3CounterexampleMMRates] <;> norm_num

/-- Summary pairing the `sn3CounterexampleNetwork` witness with the sharp equivalence
`sn3_quadForm_not_identically_zero_iff`. -/
theorem sn3_unrestricted_claim_false_and_repaired :
    (sn3CounterexampleNetwork.IsPosEquilibriumRate sn3CounterexampleRate ∧
      IsSNPair sn3CounterexampleCS1 sn3CounterexampleCS2 ∧
      (∀ j m, 0 < sn3CounterexampleDeriv j m) ∧
      HasSimpleZeroEigenvalue
        (sn3CounterexampleNetwork.symbolicJacobian sn3CounterexampleDeriv) ∧
      ¬ ∃ r'' : Fin 4 → Fin 2 → Fin 2 → ℝ,
          IsSymmetricSecondDeriv r'' ∧
          sn3CounterexampleLeftVec ⬝ᵥ
            sn3CounterexampleNetwork.symbolicSecondDerivQuadForm r''
              sn3CounterexampleRightVec ≠ 0) ∧
    (∀ {M E : Type*} [Fintype M] [Fintype E] (Γ : ChemicalNetwork M E) (v w : M → ℝ),
      (∃ r'' : E → M → M → ℝ,
          IsSymmetricSecondDeriv r'' ∧ w ⬝ᵥ Γ.symbolicSecondDerivQuadForm r'' v ≠ 0) ↔
        ∃ (mStar : M) (η : E),
          Γ.IsReactant η mStar ∧ (w ⬝ᵥ Γ.stoichCol η) * v mStar ≠ 0) :=
  ⟨⟨sn3Counterexample_isPosEquilibriumRate, sn3Counterexample_hasSNPair, fun _ _ ↦ by simp,
    sn3Counterexample_simpleZero.2.2.2, fun ⟨r'', _, hne⟩ ↦
      hne (sn3Counterexample_quadForm_eq_zero r'')⟩,
    fun _ _ _ ↦ sn3_quadForm_not_identically_zero_iff⟩

end Erratum1SN3Lemma

/-! ### Item 2: Boundary Equality in `\eqref{posb1}` vs Strict Positivity in `\eqref{bconst}` -/

section Erratum2BoundaryConstraint

/-- Saturation parameter formula `((rbar / r') * (s / xbar) - 1) / xbar`. -/
@[expose] noncomputable def paperHillParamB (rbar r' s xbar : ℝ) : ℝ :=
  ((rbar / r') * (s / xbar) - 1) / xbar

/-- Evaluation of `paperHillParamB`. -/
@[simp, grind =] theorem paperHillParamB_apply (rbar r' s xbar : ℝ) :
    paperHillParamB rbar r' s xbar = ((rbar / r') * (s / xbar) - 1) / xbar := rfl

/-- Repaired general Hill parameter formula `(c * (rbar / r') * (s / xbar) - 1) / xbar ^ c`. -/
@[expose] noncomputable def repairedHillParamB (c rbar r' s xbar : ℝ) : ℝ :=
  (c * (rbar / r') * (s / xbar) - 1) / xbar ^ c

/-- Evaluation of `repairedHillParamB`. -/
@[simp, grind =] theorem repairedHillParamB_apply (c rbar r' s xbar : ℝ) :
    repairedHillParamB c rbar r' s xbar = (c * (rbar / r') * (s / xbar) - 1) / xbar ^ c := rfl

/-- At boundary equality `rbar / r' = xbar / s`, `paperHillParamB rbar r' s xbar = 0` (so strict
positivity `0 < b^j_m` fails), and `repairedHillParamB 1 rbar r' s xbar = 0`. -/
theorem paperHillParamB_eq_zero_of_boundary_eq
    {rbar r' s xbar : ℝ} (hs : 0 < s) (hxbar : 0 < xbar) (heq : rbar / r' = xbar / s) :
    paperHillParamB rbar r' s xbar = 0 ∧ ¬ (0 < paperHillParamB rbar r' s xbar) ∧
    repairedHillParamB 1 rbar r' s xbar = 0 := by
  have hb0 : paperHillParamB rbar r' s xbar = 0 := by
    rw [paperHillParamB_apply, heq]; field_simp [hs.ne', hxbar.ne']; ring
  exact ⟨hb0, by rw [hb0]; exact lt_irrefl 0,
    by rw [repairedHillParamB_apply, one_mul, Real.rpow_one]; exact hb0⟩

/-- Strict inequality `xbar / s < rbar / r'` is necessary and sufficient for
`0 < paperHillParamB rbar r' s xbar` on positive parameters. -/
theorem paperHillParamB_pos_iff
    {r' s xbar : ℝ} (rbar : ℝ) (hr' : 0 < r') (hs : 0 < s) (hxbar : 0 < xbar) :
    0 < paperHillParamB rbar r' s xbar ↔ xbar / s < rbar / r' := by
  have heq : paperHillParamB rbar r' s xbar =
      (rbar * s - xbar * r') / (r' * xbar * xbar) := by
    rw [paperHillParamB_apply]; field_simp [hr'.ne', hxbar.ne']
  rw [heq, div_pos_iff_of_pos_right (by positivity), sub_pos, div_lt_div_iff₀ hs hr']

/-- For Hill exponent `0 < c`, strict inequality `xbar / (c * s) < rbar / r'` is necessary and
sufficient for `0 < repairedHillParamB c rbar r' s xbar`. -/
theorem repairedHillParamB_pos_iff
    {c r' s xbar : ℝ} (rbar : ℝ) (hc : 0 < c) (hr' : 0 < r') (hs : 0 < s) (hxbar : 0 < xbar) :
    0 < repairedHillParamB c rbar r' s xbar ↔ xbar / (c * s) < rbar / r' := by
  have hxc : 0 < xbar ^ c := Real.rpow_pos_of_pos hxbar c
  have hnum : c * (rbar / r') * (s / xbar) - 1 = (rbar * (c * s) - xbar * r') / (r' * xbar) := by
    field_simp [hr'.ne', hxbar.ne']
  rw [repairedHillParamB_apply, div_pos_iff_of_pos_right hxc, hnum,
    div_pos_iff_of_pos_right (mul_pos hr' hxbar), sub_pos, div_lt_div_iff₀ (mul_pos hc hs) hr']

end Erratum2BoundaryConstraint

/-! ### Item 3: Hill Parameter Calibration `\eqref{bconst}` and Second Derivative (L1053) -/

section Erratum3HillCalibrationAndSecondDeriv

/-- Single-reactant Hill rate function $f(x) = a (x^c / (1 + b x^c))^s$. -/
@[expose] noncomputable def errataHill1D (a b c s x : ℝ) : ℝ :=
  a * (x ^ c / (1 + b * x ^ c)) ^ s

/-- Evaluation of `errataHill1D`. -/
@[simp, grind =] theorem errataHill1D_apply (a b c s x : ℝ) :
    errataHill1D a b c s x = a * (x ^ c / (1 + b * x ^ c)) ^ s := rfl

/-- Single-reactant Hill scaling parameter
$\mathpzc{a} = \bar{r} (\bar{x}^c / (1 + b \bar{x}^c))^{-s}$. -/
@[expose] noncomputable def errataHillParamA (rbar b c s xbar : ℝ) : ℝ :=
  rbar * (xbar ^ c / (1 + b * xbar ^ c)) ^ (-s)

/-- Evaluation of `errataHillParamA`. -/
@[simp, grind =] theorem errataHillParamA_apply (rbar b c s xbar : ℝ) :
    errataHillParamA rbar b c s xbar = rbar * (xbar ^ c / (1 + b * xbar ^ c)) ^ (-s) := rfl

/-- Diagonal Hill second-derivative expression
$-2 c r' / \bar{x} + (r')^2 / \bar{r} (1 + c \bar{x}^{c - 1} / s)$ from the source proof. -/
@[expose] noncomputable def paperHillSecondDerivFormula (c rbar r' s xbar : ℝ) : ℝ :=
  -2 * c * r' / xbar + r' ^ 2 / rbar * (1 + c * xbar ^ (c - 1) / s)

/-- Evaluation of `paperHillSecondDerivFormula`. -/
@[simp, grind =] theorem paperHillSecondDerivFormula_apply (c rbar r' s xbar : ℝ) :
    paperHillSecondDerivFormula c rbar r' s xbar =
      -2 * c * r' / xbar + r' ^ 2 / rbar * (1 + c * xbar ^ (c - 1) / s) := rfl

/-- Repaired diagonal Hill second-derivative expression
$-(c + 1) r' / \bar{x} + (r')^2 / \bar{r} (1 + 1 / s)$. -/
@[expose] noncomputable def repairedHillSecondDerivFormula (c rbar r' s xbar : ℝ) : ℝ :=
  -(c + 1) * r' / xbar + r' ^ 2 / rbar * (1 + 1 / s)

/-- Evaluation of `repairedHillSecondDerivFormula`. -/
@[simp, grind =] theorem repairedHillSecondDerivFormula_apply (c rbar r' s xbar : ℝ) :
    repairedHillSecondDerivFormula c rbar r' s xbar =
      -(c + 1) * r' / xbar + r' ^ 2 / rbar * (1 + 1 / s) := rfl

/-- First derivative of `errataHill1D a b c s` on `(0, ∞)` for `0 ≤ b`:
$f'(x) = f(x) \cdot \frac{c s}{x (1 + b x^c)}$. -/
theorem hasDerivAt_errataHill1D (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (c s : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (errataHill1D a b c s)
      (errataHill1D a b c s x * (c * s / (x * (1 + b * x ^ c)))) x := by
  have hxc_pos : 0 < x ^ c := Real.rpow_pos_of_pos hx c
  have hden_pos : 0 < 1 + b * x ^ c := by positivity
  have hu_pos : 0 < x ^ c / (1 + b * x ^ c) := div_pos hxc_pos hden_pos
  have hd_xc : HasDerivAt (fun y : ℝ ↦ y ^ c) (c * x ^ (c - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hd_u : HasDerivAt (fun y : ℝ ↦ y ^ c / (1 + b * y ^ c))
      (c * x ^ (c - 1) / (1 + b * x ^ c) ^ 2) x :=
    (hd_xc.div ((hd_xc.const_mul b).const_add 1) hden_pos.ne').congr_deriv
      (by field_simp [hden_pos.ne']; ring)
  refine ((hd_u.rpow_const (p := s) (Or.inl hu_pos.ne')).const_mul a).congr_deriv ?_
  have hxc_eq : x ^ (c - 1) = x ^ c / x := (eq_div_iff hx.ne').mpr <| by
    rw [← Real.rpow_add_one hx.ne' (c - 1)]; congr 1; ring
  have hus_eq : (x ^ c / (1 + b * x ^ c)) ^ (s - 1) =
      (x ^ c / (1 + b * x ^ c)) ^ s / (x ^ c / (1 + b * x ^ c)) :=
    (eq_div_iff hu_pos.ne').mpr <| by rw [← Real.rpow_add_one hu_pos.ne' (s - 1)]; congr 1; ring
  rw [errataHill1D_apply, hxc_eq, hus_eq]
  field_simp [hx.ne', hxc_pos.ne', hden_pos.ne', hu_pos.ne']

/-- Second derivative of `errataHill1D a b c s` on `(0, ∞)` for `0 ≤ b`. -/
theorem hasDerivAt_deriv_errataHill1D (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (c s : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (errataHill1D a b c s))
      (errataHill1D a b c s x * (c * s / (x * (1 + b * x ^ c))) ^ 2 -
        errataHill1D a b c s x * (c * s) * (1 + (c + 1) * b * x ^ c) /
          (x * (1 + b * x ^ c)) ^ 2) x := by
  have hev : deriv (errataHill1D a b c s) =ᶠ[𝓝 x]
      fun y ↦ errataHill1D a b c s y * (c * s * (y * (1 + b * y ^ c))⁻¹) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    simpa [div_eq_mul_inv] using (hasDerivAt_errataHill1D a hb c s hy).deriv
  have hxc_pos : 0 < x ^ c := Real.rpow_pos_of_pos hx c
  have hq_pos : 0 < x * (1 + b * x ^ c) := mul_pos hx (by positivity)
  have hd_xc : HasDerivAt (fun y : ℝ ↦ y ^ c) (c * x ^ (c - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hd_q : HasDerivAt (fun y : ℝ ↦ y * (1 + b * y ^ c)) (1 + (c + 1) * b * x ^ c) x := by
    refine ((hasDerivAt_id x).mul ((hd_xc.const_mul b).const_add 1)).congr_deriv ?_
    have hpow_x : x * x ^ (c - 1) = x ^ c := by
      rw [mul_comm, ← Real.rpow_add_one hx.ne' (c - 1)]; congr 1; ring
    calc 1 * (1 + b * x ^ c) + id x * (b * (c * x ^ (c - 1)))
      _ = 1 + b * x ^ c + b * c * (x * x ^ (c - 1)) := by dsimp; ring
      _ = 1 + (c + 1) * b * x ^ c := by rw [hpow_x]; ring
  have hd_inv : HasDerivAt (fun y : ℝ ↦ c * s * (y * (1 + b * y ^ c))⁻¹)
      (c * s * (-(1 + (c + 1) * b * x ^ c) / (x * (1 + b * x ^ c)) ^ 2)) x :=
    (hd_q.inv hq_pos.ne').const_mul (c * s)
  refine (((hasDerivAt_errataHill1D a hb c s hx).mul hd_inv).congr_of_eventuallyEq
    hev).congr_deriv ?_
  field_simp [hq_pos.ne']; ring

/-- General 1D Hill calibration and diagonal second derivative: for positive parameters satisfying
`xbar / (c * s) < rbar / r'`, `repairedHillParamB` and `errataHillParamA` give `0 < b`, `0 < a`,
`f(xbar) = rbar`, `deriv f xbar = r'`, and
`deriv (deriv f) xbar = repairedHillSecondDerivFormula c rbar r' s xbar`. -/
theorem repairedHill1D_calibration_and_secondDeriv
    {c rbar r' s xbar : ℝ} (hc : 0 < c) (hrbar : 0 < rbar) (hr' : 0 < r')
    (hs : 0 < s) (hxbar : 0 < xbar) (hstrict : xbar / (c * s) < rbar / r') :
    let b := repairedHillParamB c rbar r' s xbar
    let a := errataHillParamA rbar b c s xbar
    0 < b ∧ 0 < a ∧ errataHill1D a b c s xbar = rbar ∧
    deriv (errataHill1D a b c s) xbar = r' ∧
    deriv (deriv (errataHill1D a b c s)) xbar =
      repairedHillSecondDerivFormula c rbar r' s xbar := by
  intro b a
  have hb : 0 < b := (repairedHillParamB_pos_iff rbar hc hr' hs hxbar).mpr hstrict
  have hxc_pos : 0 < xbar ^ c := Real.rpow_pos_of_pos hxbar c
  have hden_eq : 1 + b * xbar ^ c = c * s * rbar / (r' * xbar) := by
    rw [show b = repairedHillParamB c rbar r' s xbar from rfl, repairedHillParamB_apply,
      div_mul_cancel₀ _ hxc_pos.ne']
    field_simp [hr'.ne', hxbar.ne']; ring
  have hu_pos : 0 < xbar ^ c / (1 + b * xbar ^ c) := div_pos hxc_pos (by positivity)
  have hf_val : errataHill1D a b c s xbar = rbar := by
    rw [errataHill1D_apply, show a = errataHillParamA rbar b c s xbar from rfl,
      errataHillParamA_apply, mul_assoc, ← Real.rpow_add hu_pos (-s) s,
      neg_add_cancel, Real.rpow_zero, mul_one]
  have hcs_div : c * s / (xbar * (1 + b * xbar ^ c)) = r' / rbar := by
    rw [hden_eq]; field_simp [hc.ne', hs.ne', hrbar.ne', hr'.ne', hxbar.ne']
  refine ⟨hb, mul_pos hrbar (Real.rpow_pos_of_pos hu_pos (-s)), hf_val, ?_, ?_⟩
  · rw [(hasDerivAt_errataHill1D a hb.le c s hxbar).deriv, hf_val, hcs_div,
      mul_div_cancel₀ _ hrbar.ne']
  · rw [(hasDerivAt_deriv_errataHill1D a hb.le c s hxbar).deriv, hf_val, hcs_div]
    have hbx : b * xbar ^ c = c * s * rbar / (r' * xbar) - 1 := by linarith [hden_eq]
    have hnum_eq : 1 + (c + 1) * b * xbar ^ c = (c + 1) * (c * s * rbar / (r' * xbar)) - c := by
      calc 1 + (c + 1) * b * xbar ^ c = 1 + (c + 1) * (b * xbar ^ c) := by ring
        _ = (c + 1) * (c * s * rbar / (r' * xbar)) - c := by rw [hbx]; ring
    rw [hnum_eq, hden_eq, repairedHillSecondDerivFormula_apply]
    field_simp [hc.ne', hs.ne', hrbar.ne', hr'.ne', hxbar.ne']; ring

/-- Evaluation of the unexponentiated saturation parameter at
$(\bar{x}, c, s, \bar{r}, \bar{r}') = (2, 2, 1, 8, 2)$: `paperHillParamB` gives $b = 1 / 2$ and
$a = 6$, yielding `deriv f 2 = 8 / 3 ≠ 2 = r'`. -/
theorem paperHillCalibration_counterexample_c_eq_two :
    let bPaper := paperHillParamB 8 2 1 2
    let aPaper := errataHillParamA 8 bPaper 2 1 2
    bPaper = 1 / 2 ∧ aPaper = 6 ∧ errataHill1D aPaper bPaper 2 1 2 = 8 ∧
    deriv (errataHill1D aPaper bPaper 2 1) 2 = 8 / 3 ∧
    deriv (errataHill1D aPaper bPaper 2 1) 2 ≠ 2 := by
  intro bPaper aPaper
  have hb : bPaper = 1 / 2 := by norm_num [bPaper, paperHillParamB]
  have ha : aPaper = 6 := by
    rw [show aPaper = errataHillParamA 8 bPaper 2 1 2 from rfl, hb, errataHillParamA_apply,
      Real.rpow_two, Real.rpow_neg_one]; norm_num
  have hf : errataHill1D aPaper bPaper 2 1 2 = 8 := by
    rw [hb, ha, errataHill1D_apply, Real.rpow_two, Real.rpow_one]; norm_num
  have hd : deriv (errataHill1D aPaper bPaper 2 1) 2 = 8 / 3 := by
    rw [(hasDerivAt_errataHill1D aPaper (by rw [hb]; norm_num) 2 1 (by norm_num)).deriv,
      hf, hb, Real.rpow_two]; norm_num
  exact ⟨hb, ha, hf, hd, by rw [hd]; norm_num⟩

/-- Evaluation of `repairedHillParamB` and second derivatives at
$(\bar{x}, c, s, \bar{r}, \bar{r}') = (2, 2, 1, 8, 2)$: $b = 3 / 4$ and $a = 8$ give $f(2) = 8$,
$f'(2) = 2$, and $f''(2) = -2 = \text{repairedHillSecondDerivFormula}$, whereas
`paperHillSecondDerivFormula` evaluates to $-3 / 2$. -/
theorem repairedHillCalibration_and_secondDeriv_c_eq_two :
    let bRep := repairedHillParamB 2 8 2 1 2
    let aRep := errataHillParamA 8 bRep 2 1 2
    bRep = 3 / 4 ∧ aRep = 8 ∧ errataHill1D aRep bRep 2 1 2 = 8 ∧
    deriv (errataHill1D aRep bRep 2 1) 2 = 2 ∧
    deriv (deriv (errataHill1D aRep bRep 2 1)) 2 = -2 ∧
    repairedHillSecondDerivFormula 2 8 2 1 2 = -2 ∧
    paperHillSecondDerivFormula 2 8 2 1 2 = -3 / 2 ∧
    deriv (deriv (errataHill1D aRep bRep 2 1)) 2 ≠ paperHillSecondDerivFormula 2 8 2 1 2 := by
  intro bRep aRep
  obtain ⟨_, _, hf, hd1, hd2⟩ := repairedHill1D_calibration_and_secondDeriv
    (c := 2) (rbar := 8) (r' := 2) (s := 1) (xbar := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb : bRep = 3 / 4 := by
    rw [show bRep = repairedHillParamB 2 8 2 1 2 from rfl, repairedHillParamB_apply,
      Real.rpow_two]; norm_num
  have ha : aRep = 8 := by
    rw [show aRep = errataHillParamA 8 bRep 2 1 2 from rfl, hb, errataHillParamA_apply,
      Real.rpow_two, Real.rpow_neg_one]; norm_num
  have hrep_f2 : repairedHillSecondDerivFormula 2 8 2 1 2 = -2 := by
    rw [repairedHillSecondDerivFormula_apply]; norm_num
  have hpap_f2 : paperHillSecondDerivFormula 2 8 2 1 2 = -3 / 2 := by
    rw [paperHillSecondDerivFormula_apply, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    norm_num
  have hd2_val : deriv (deriv (errataHill1D aRep bRep 2 1)) 2 = -2 := hd2.trans hrep_f2
  exact ⟨hb, ha, hf, hd1, hd2_val, hrep_f2, hpap_f2, by rw [hd2_val, hpap_f2]; norm_num⟩

end Erratum3HillCalibrationAndSecondDeriv

/-! ### Item 4: Sign in Example I Second-Derivative Difference (L528–532 & L554) -/

section Erratum4ExampleISign

/-- First Michaelis-Menten rate function $f_1(x) = 16 x / (1 + 3 x)$ (`s = 1`). -/
@[expose] noncomputable def exampleIRate1 (x : ℝ) : ℝ := 16 * x / (1 + 3 * x)

/-- Evaluation of `exampleIRate1`. -/
@[simp, grind =] theorem exampleIRate1_apply (x : ℝ) :
    exampleIRate1 x = 16 * x / (1 + 3 * x) := rfl

/-- Second Michaelis-Menten rate function $f_2(x) = 256 (x / (1 + 7 x))^2$ (`s = 2`). -/
@[expose] noncomputable def exampleIRate2 (x : ℝ) : ℝ := 256 * (x / (1 + 7 * x)) ^ 2

/-- Evaluation of `exampleIRate2`. -/
@[simp, grind =] theorem exampleIRate2_apply (x : ℝ) :
    exampleIRate2 x = 256 * (x / (1 + 7 * x)) ^ 2 := rfl

private lemma eventuallyEq_twice_deriv_at_one {f g : ℝ → ℝ} (h : ∀ x : ℝ, 0 < x → f x = g x) :
    deriv f 1 = deriv g 1 ∧ deriv (deriv f) 1 = deriv (deriv g) 1 := by
  have hev1 : f =ᶠ[𝓝 (1 : ℝ)] g := by
    filter_upwards [isOpen_Ioi.mem_nhds one_pos] with x hx using h x hx
  have hev2 : deriv f =ᶠ[𝓝 (1 : ℝ)] deriv g := by
    filter_upwards [isOpen_Ioi.mem_nhds one_pos] with y hy
    exact (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi 0, isOpen_Ioi.mem_nhds hy, h⟩).deriv_eq
  exact ⟨hev1.deriv_eq, hev2.deriv_eq⟩

/-- Evaluation and first two derivatives of `exampleIRate1` and `exampleIRate2` at $x = 1$,
giving $f_1''(1) = -3 / 2$, $f_2''(1) = -13 / 8$, and $f_1''(1) - f_2''(1) = 1 / 8 \neq 0$. -/
theorem exampleI_secondDeriv_diff_one :
    exampleIRate1 1 = 4 ∧ deriv exampleIRate1 1 = 1 ∧
    exampleIRate2 1 = 4 ∧ deriv exampleIRate2 1 = 1 ∧
    deriv (deriv exampleIRate1) 1 = -3 / 2 ∧ deriv (deriv exampleIRate2) 1 = -13 / 8 ∧
    deriv (deriv exampleIRate1) 1 - deriv (deriv exampleIRate2) 1 = 1 / 8 ∧
    deriv (deriv exampleIRate1) 1 - deriv (deriv exampleIRate2) 1 ≠ 0 ∧
    deriv (deriv exampleIRate1) 1 - deriv (deriv exampleIRate2) 1 ≠ -1 / 8 := by
  obtain ⟨hd1_1, hd1_2⟩ := eventuallyEq_twice_deriv_at_one (f := exampleIRate1)
    (g := errataHill1D 16 3 1 1) fun x _ ↦ by
      simp [exampleIRate1, errataHill1D, Real.rpow_one, mul_div_assoc]
  obtain ⟨hd2_1, hd2_2⟩ := eventuallyEq_twice_deriv_at_one (f := exampleIRate2)
    (g := errataHill1D 256 7 1 2) fun x _ ↦ by
      rw [exampleIRate2_apply, errataHill1D_apply, Real.rpow_one, Real.rpow_two]
  have hcal1 := repairedHill1D_calibration_and_secondDeriv
    (c := 1) (rbar := 4) (r' := 1) (s := 1) (xbar := 1)
    one_pos (by norm_num) one_pos one_pos one_pos (by norm_num)
  have hcal2 := repairedHill1D_calibration_and_secondDeriv
    (c := 1) (rbar := 4) (r' := 1) (s := 2) (xbar := 1)
    one_pos (by norm_num) one_pos (by norm_num) one_pos (by norm_num)
  have hb1 : repairedHillParamB 1 4 1 1 1 = 3 := by
    rw [repairedHillParamB_apply, Real.rpow_one]; norm_num
  have ha1 : errataHillParamA 4 3 1 1 1 = 16 := by
    rw [errataHillParamA_apply, Real.rpow_one, Real.rpow_neg_one]; norm_num
  have hb2 : repairedHillParamB 1 4 1 2 1 = 7 := by
    rw [repairedHillParamB_apply, Real.rpow_one]; norm_num
  have ha2 : errataHillParamA 4 7 1 2 1 = 256 := by
    rw [errataHillParamA_apply, Real.rpow_one, show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
  have hf1_d1 : deriv exampleIRate1 1 = 1 := by rw [hd1_1, ← ha1, ← hb1]; exact hcal1.2.2.2.1
  have hf2_d1 : deriv exampleIRate2 1 = 1 := by rw [hd2_1, ← ha2, ← hb2]; exact hcal2.2.2.2.1
  have hf1_d2 : deriv (deriv exampleIRate1) 1 = -3 / 2 := by
    rw [hd1_2, ← ha1, ← hb1, hcal1.2.2.2.2, repairedHillSecondDerivFormula_apply]; norm_num
  have hf2_d2 : deriv (deriv exampleIRate2) 1 = -13 / 8 := by
    rw [hd2_2, ← ha2, ← hb2, hcal2.2.2.2.2, repairedHillSecondDerivFormula_apply]; norm_num
  exact ⟨by norm_num [exampleIRate1], hf1_d1, by norm_num [exampleIRate2], hf2_d1,
    hf1_d2, hf2_d2, by linarith, by linarith, by linarith⟩

end Erratum4ExampleISign

end Papers.arxiv_2209_14705
