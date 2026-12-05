module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. E. Barnes, A. N. W. Hone, M.
   Senthilvelan, S. Stalin, "Similarity reductions of peakon equations: integrable cubic
   equations", arXiv:2205.14767 (v1), https://arxiv.org/abs/2205.14767v1, DOI:
   https://doi.org/10.1088/1751-8121/ac9653. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14767.NovikovSimilarity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parametric Scaling Similarity Solutions of Novikov's Equation and Tau-Function Symmetries

This module formalizes the second part of Section 3.3 ("Scaling similarity solutions", up to and
including Theorem 3.9) of L. E. Barnes, A. N. W. Hone, M. Senthilvelan, and S. Stalin,
*Similarity reductions of peakon equations: integrable cubic equations* (`arXiv:2205.14767v1`),
under standard Lean axioms:
1. Reduced modified variables $v_\pm(Z)$ and reduced Sawada–Kotera / Kaup–Kupershmidt fields
   $\hat{V}(Z)$, $V_\pm(Z)$, their $T^{1/3}$ and $T^{2/3}$ scaling reductions, Miura invariance
   $\hat{V} = v_+' - v_+^2 = v_-' - v_-^2$, and linear identity
   $V_\pm = \tfrac{1}{4}\hat{V} - \tfrac{3}{4} v_\pm'$.
2. Compact Painlevé III rational-differential formulas for $V_a(Z)$ and $\hat{V}_a(Z)$, exact
   identifications $V_+ = V_a$, $\hat{V} = \hat{V}_a$, $V_- = V_{-a-3} = V_{a+3}$, and discrete
   Bäcklund symmetries $V_{-a} = V_a$ and $\hat{V}_{-a-3} = \hat{V}_a$.
3. Reduced Kaup–Kupershmidt and Sawada–Kotera tau-function relations, local Laurent cancellation
   at movable simple zeros / double poles, modified-field logarithmic-derivative formulas, and the
   hodograph differential $\mathrm{d}z = Q(Z)^{-1}\,\mathrm{d}Z$ in terms of $\tau_a$ and
   $\tau_{a+3}$.
4. Parametric scaling similarity theorem (Theorem 3.9) for all $\alpha \neq 0$, guarded real
   square-root branch bridges for $\alpha > 0$ and $\alpha < 0$, local smooth profile construction
   via the inverse function theorem, and an explicit smooth intended-domain solution witness.

## Main declarations
* `Papers.arxiv_2205_14767.novikovSimReducedModV`,
  `Papers.arxiv_2205_14767.novikovSimReducedSKField`,
  `Papers.arxiv_2205_14767.novikovSimReducedKKField`.
* `Papers.arxiv_2205_14767.novikovSimKKFieldA`,
  `Papers.arxiv_2205_14767.novikovSimSKFieldA`,
  `Papers.arxiv_2205_14767.novikovSimReducedKKField_plus_eq_kkFieldA`,
  `Papers.arxiv_2205_14767.novikovSimReducedSKField_eq_skFieldA`,
  `Papers.arxiv_2205_14767.novikovSimReducedKKField_minus_eq_kkFieldA_shift3`.
* `Papers.arxiv_2205_14767.IsNovikovKKTau`, `Papers.arxiv_2205_14767.IsNovikovSKTau`,
  `Papers.arxiv_2205_14767.novikovSimCoordZFromTau`,
  `Papers.arxiv_2205_14767.inv_q_eq_deriv_novikovSimCoordZFromTau`.
* `Papers.arxiv_2205_14767.novikovSimProfileU`,
  `Papers.arxiv_2205_14767.novikovSimParametric_solves_thirdOrderODE`,
  `Papers.arxiv_2205_14767.novikovSimParametric_localInverse_solves_novikov`,
  `Papers.arxiv_2205_14767.novikovSimParametric_smooth_witness_exists`.

## Source correspondence
* Section 3.3 (`\label{Vhatsk}`–`\label{Vsyms}`) $\leftrightarrow$
  `novikovSimReducedModV`, `skMiuraMap_novikovSimReducedModV_eq`, `novikovSimKKFieldA`,
  `novikovSimSKFieldA`, `novikovSimReducedKKField_plus_eq_kkFieldA`,
  `novikovSimReducedSKField_eq_skFieldA`, `novikovSimReducedKKField_minus_eq_kkFieldA_partner`,
  `novikovSimKKFieldA_neg_eq`, `novikovSimSKFieldA_partner_eq`,
  `novikovSimReducedKKField_minus_eq_kkFieldA_shift3`.
* Section 3.3 (`\label{taukksk}`–`\label{tauids}`) $\leftrightarrow$
  `IsNovikovKKTau`, `IsNovikovSKTau`, `isNovikovKKTau_movableSimpleZero_laurent`,
  `isNovikovSKTau_movableSimpleZero_laurent`, `novikovSimReducedKKField_eq_quarter_skMiuraMap_sub`,
  `deriv_novikovSimReducedModV_eq_log_tau_deriv2`, `isNovikovKKTau_neg_symm`,
  `isNovikovSKTau_partner_symm`.
* Theorem 3.9 $\leftrightarrow$
  `novikovSimProfileU`, `novikovSimProfileU_pos_alpha`, `novikovSimProfileU_neg_alpha`,
  `novikovSimCoordZFromTau`, `inv_q_eq_deriv_novikovSimCoordZFromTau`,
  `novikovSimParametric_solves_thirdOrderODE`, `novikovSimParametric_tau_solves_thirdOrderODE`,
  `novikovSimParametric_localInverse_solves_novikov`,
  `novikovSimParametric_smooth_witness_exists`.

## Formalization Notes
None.
-/

public section

noncomputable section

open Filter Set
open scoped Topology Real ContDiff

namespace Papers.arxiv_2205_14767

private theorem hasDerivAt_fun_add {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y + g y) (f' + g') x := hf.add hg
private theorem hasDerivAt_fun_sub {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y - g y) (f' - g') x := hf.sub hg
private theorem hasDerivAt_fun_mul {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ f y * g y) (f' * g x + f x * g') x := hf.mul hg
private theorem hasDerivAt_fun_inv {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hne : f x ≠ 0) :
    HasDerivAt (fun y ↦ (f y)⁻¹) (-f' / f x ^ 2) x := hf.inv hne
private theorem hasDerivAt_fun_div {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hne : g x ≠ 0) :
    HasDerivAt (fun y ↦ f y / g y) ((f' * g x - f x * g') / g x ^ 2) x := hf.div hg hne
private theorem hasDerivAt_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ f y ^ 2) (2 * f x * f') x := by
  have hfun : (fun y ↦ f y ^ 2) = fun y ↦ f y * f y := by ext y; ring
  rw [hfun]; convert hasDerivAt_fun_mul hf hf using 1; ring
private theorem hasDerivAt_scomp {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' (f x)) :
    HasDerivAt (fun y ↦ g (f y)) (g' * f') x := hg.comp x hf
private theorem diffAt_of_contDiffAt {n : WithTop ℕ∞} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hn : 1 ≤ n) : DifferentiableAt ℝ f x :=
  (hf.of_le hn).differentiableAt one_ne_zero
private theorem diffAt_deriv_of_contDiffAt {n : WithTop ℕ∞} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hn : 2 ≤ n) : DifferentiableAt ℝ (deriv f) x :=
  ((hf.of_le hn).derivWithin (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
private theorem diffAt_deriv2_of_contDiffAt {n : WithTop ℕ∞} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hn : 3 ≤ n) : DifferentiableAt ℝ (deriv (deriv f)) x :=
  (((hf.of_le hn).derivWithin (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).derivWithin
    (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero

/-! ### 1. Reduced Modified Variables and Reduced Sawada–Kotera / Kaup–Kupershmidt Fields -/
/-- Reduced modified Sawada–Kotera / Kaup–Kupershmidt variable
$v_\varepsilon(Z) = -\frac{Q'(Z)}{2 Q(Z)} + \frac{\varepsilon}{Q(Z)}$ with sign branch
$\varepsilon \in \{-1, 1\}$. -/
def novikovSimReducedModV (ε : ℝ) (Q : ℝ → ℝ) (Z : ℝ) : ℝ := negSKModifiedField ε Q Z
/-- Pointwise evaluation of `novikovSimReducedModV`. -/
@[simp, grind =] theorem novikovSimReducedModV_def (ε : ℝ) (Q : ℝ → ℝ) (Z : ℝ) :
    novikovSimReducedModV ε Q Z = -deriv Q Z / (2 * Q Z) + ε / Q Z := by rfl
/-- Unapplied bridge between `novikovSimReducedModV` and `negSKModifiedField`. -/
theorem novikovSimReducedModV_eq_negSKModifiedField (ε : ℝ) (Q : ℝ → ℝ) :
    novikovSimReducedModV ε Q = negSKModifiedField ε Q := by rfl
/-- Positive-branch reduced modified variable $v_+(Z) = -\frac{Q'(Z)}{2 Q(Z)} + \frac{1}{Q(Z)}$. -/
abbrev novikovSimReducedModVPlus (Q : ℝ → ℝ) (Z : ℝ) : ℝ := novikovSimReducedModV 1 Q Z
/-- Negative-branch reduced modified variable $v_-(Z) = -\frac{Q'(Z)}{2 Q(Z)} - \frac{1}{Q(Z)}$. -/
abbrev novikovSimReducedModVMinus (Q : ℝ → ℝ) (Z : ℝ) : ℝ := novikovSimReducedModV (-1) Q Z
/-- Difference identity $\tfrac{1}{2}(v_+(Z) - v_-(Z)) = Q(Z)^{-1}$. -/
theorem novikovSimReducedModV_sub_eq_inv_q (Q : ℝ → ℝ) (Z : ℝ) :
    1 / 2 * (novikovSimReducedModV 1 Q Z - novikovSimReducedModV (-1) Q Z) = (Q Z)⁻¹ := by
  rw [novikovSimReducedModV_def, novikovSimReducedModV_def]; ring
/-- Negating $Q \mapsto -Q$ flips $\varepsilon \mapsto -\varepsilon$ in `novikovSimReducedModV`. -/
theorem novikovSimReducedModV_neg_q (ε : ℝ) (Q : ℝ → ℝ) (Z : ℝ) :
    novikovSimReducedModV ε (fun Y ↦ -Q Y) Z = novikovSimReducedModV (-ε) Q Z := by
  have hd : deriv (fun Y ↦ -Q Y) Z = -deriv Q Z := by
    change deriv (-Q) Z = -deriv Q Z; exact deriv.neg
  rw [novikovSimReducedModV_def, novikovSimReducedModV_def, hd]; ring
/-- Scaling reduction of the modified field: under $q(X, T) = T^{-1/3} Q(X T^{1/3})$ ($T > 0$),
$v_\varepsilon(X, T) = T^{1/3} v_\varepsilon(Z)$ where $Z = X T^{1/3}$. -/
theorem negSKModifiedField_novikovSimSKQAnsatz (ε : ℝ) (Q : ℝ → ℝ) (X : ℝ) {T : ℝ}
    (hT : 0 < T) (hQ : DifferentiableAt ℝ Q (novikovSimSKCoord X T)) :
    negSKModifiedField ε (fun X' ↦ novikovSimSKQAnsatz Q X' T) X =
      T ^ (1 / 3 : ℝ) * novikovSimReducedModV ε Q (novikovSimSKCoord X T) := by
  set Z := novikovSimSKCoord X T
  have hc : HasDerivAt (fun X' ↦ novikovSimSKCoord X' T) (T ^ (1 / 3 : ℝ)) X := by
    simpa [novikovSimSKCoord_def] using (hasDerivAt_id' X).mul_const (T ^ (1 / 3 : ℝ))
  have hmul : T ^ (-1 / 3 : ℝ) * T ^ (1 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hT, show (-1 / 3 + 1 / 3 : ℝ) = 0 by ring, Real.rpow_zero]
  have hdq : deriv (fun X' ↦ novikovSimSKQAnsatz Q X' T) X = deriv Q Z := by
    have hd := (hasDerivAt_scomp hc hQ.hasDerivAt).const_mul (T ^ (-1 / 3 : ℝ))
    change deriv (fun X' ↦ T ^ (-1 / 3 : ℝ) * Q (novikovSimSKCoord X' T)) X = _
    rw [hd.deriv]; linear_combination deriv Q Z * hmul
  have hinv : T ^ (-1 / 3 : ℝ) = (T ^ (1 / 3 : ℝ))⁻¹ := by
    rw [show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by ring, Real.rpow_neg hT.le]
  rw [negSKModifiedField_def, hdq, novikovSimSKQAnsatz_def,
    show novikovSimSKCoord X T = Z from rfl, novikovSimReducedModV_def, hinv]
  field_simp [(Real.rpow_pos_of_pos hT (1 / 3 : ℝ)).ne']
/-- Reduced Sawada–Kotera field $\hat{V}(Z) = -(\sqrt{Q})''(Z) / \sqrt{Q(Z)} - Q(Z)^{-2}$. -/
def novikovSimReducedSKField (Q : ℝ → ℝ) (Z : ℝ) : ℝ := negSKPotentialVHat Q Z
/-- Pointwise evaluation of `novikovSimReducedSKField`. -/
@[simp, grind =] theorem novikovSimReducedSKField_def (Q : ℝ → ℝ) (Z : ℝ) :
    novikovSimReducedSKField Q Z =
      -deriv (deriv (fun Y ↦ Real.sqrt (Q Y))) Z / Real.sqrt (Q Z) - 1 / Q Z ^ 2 := by rfl
/-- Reduced Kaup–Kupershmidt field $V_\varepsilon(Z) = -\tfrac{1}{2} v_\varepsilon'(Z) -
\tfrac{1}{4} v_\varepsilon(Z)^2$. -/
def novikovSimReducedKKField (ε : ℝ) (Q : ℝ → ℝ) (Z : ℝ) : ℝ :=
  kkMiuraMap (novikovSimReducedModV ε Q) Z
/-- Pointwise evaluation of `novikovSimReducedKKField`. -/
@[simp, grind =] theorem novikovSimReducedKKField_def (ε : ℝ) (Q : ℝ → ℝ) (Z : ℝ) :
    novikovSimReducedKKField ε Q Z =
      -(1 / 2 : ℝ) * deriv (novikovSimReducedModV ε Q) Z -
        1 / 4 * novikovSimReducedModV ε Q Z ^ 2 := by rfl
/-- Positive-branch reduced Kaup–Kupershmidt field $V_+(Z)$. -/
abbrev novikovSimReducedKKFieldPlus (Q : ℝ → ℝ) (Z : ℝ) : ℝ := novikovSimReducedKKField 1 Q Z
/-- Negative-branch reduced Kaup–Kupershmidt field $V_-(Z)$. -/
abbrev novikovSimReducedKKFieldMinus (Q : ℝ → ℝ) (Z : ℝ) : ℝ := novikovSimReducedKKField (-1) Q Z
/-- Both reduced modified branches $v_\pm$ ($\varepsilon^2 = 1$) map under `skMiuraMap` to
`novikovSimReducedSKField Q Z`. -/
theorem skMiuraMap_novikovSimReducedModV_eq (ε : ℝ) (Q : ℝ → ℝ) (Z : ℝ) (hε : ε ^ 2 = 1)
    (hQpos : ∀ᶠ Y in 𝓝 Z, 0 < Q Y) (hQ1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ Q Y)
    (hQ2 : DifferentiableAt ℝ (deriv Q) Z) :
    skMiuraMap (novikovSimReducedModV ε Q) Z = novikovSimReducedSKField Q Z := by
  rw [novikovSimReducedModV_eq_negSKModifiedField]
  exact skMiuraMap_negSKModifiedField_eq_negSKPotentialVHat ε Q Z hε hQpos hQ1 hQ2
/-- Positive-branch Sawada–Kotera Miura formula $\hat{V}(Z) = v_+'(Z) - v_+(Z)^2$. -/
theorem skMiuraMap_novikovSimReducedModV_plus (Q : ℝ → ℝ) (Z : ℝ)
    (hQpos : ∀ᶠ Y in 𝓝 Z, 0 < Q Y) (hQ1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ Q Y)
    (hQ2 : DifferentiableAt ℝ (deriv Q) Z) :
    skMiuraMap (novikovSimReducedModV 1 Q) Z = novikovSimReducedSKField Q Z :=
  skMiuraMap_novikovSimReducedModV_eq 1 Q Z (by norm_num) hQpos hQ1 hQ2
/-- Negative-branch Sawada–Kotera Miura formula $\hat{V}(Z) = v_-'(Z) - v_-(Z)^2$. -/
theorem skMiuraMap_novikovSimReducedModV_minus (Q : ℝ → ℝ) (Z : ℝ)
    (hQpos : ∀ᶠ Y in 𝓝 Z, 0 < Q Y) (hQ1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ Q Y)
    (hQ2 : DifferentiableAt ℝ (deriv Q) Z) :
    skMiuraMap (novikovSimReducedModV (-1) Q) Z = novikovSimReducedSKField Q Z :=
  skMiuraMap_novikovSimReducedModV_eq (-1) Q Z (by norm_num) hQpos hQ1 hQ2
/-- Equality $v_+'(Z) - v_+(Z)^2 = v_-'(Z) - v_-(Z)^2$ of the two Sawada–Kotera Miura maps. -/
theorem skMiuraMap_novikovSimReducedModV_plus_eq_minus (Q : ℝ → ℝ) (Z : ℝ)
    (hQpos : ∀ᶠ Y in 𝓝 Z, 0 < Q Y) (hQ1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ Q Y)
    (hQ2 : DifferentiableAt ℝ (deriv Q) Z) :
    skMiuraMap (novikovSimReducedModV 1 Q) Z = skMiuraMap (novikovSimReducedModV (-1) Q) Z := by
  rw [skMiuraMap_novikovSimReducedModV_plus Q Z hQpos hQ1 hQ2,
    skMiuraMap_novikovSimReducedModV_minus Q Z hQpos hQ1 hQ2]
private theorem deriv_negSKModifiedField_novikovSimSKQAnsatz (ε : ℝ) (Q : ℝ → ℝ) (X : ℝ) {T : ℝ}
    (hT : 0 < T) (hQ1 : ∀ᶠ Y in 𝓝 (novikovSimSKCoord X T), DifferentiableAt ℝ Q Y)
    (hQ2 : DifferentiableAt ℝ (deriv Q) (novikovSimSKCoord X T))
    (hQZ : Q (novikovSimSKCoord X T) ≠ 0) :
    deriv (negSKModifiedField ε (fun X' ↦ novikovSimSKQAnsatz Q X' T)) X =
      T ^ (2 / 3 : ℝ) * deriv (novikovSimReducedModV ε Q) (novikovSimSKCoord X T) := by
  set Z := novikovSimSKCoord X T
  have hc_cont : Continuous (fun X' ↦ novikovSimSKCoord X' T) := continuous_id.mul continuous_const
  have hev : negSKModifiedField ε (fun X' ↦ novikovSimSKQAnsatz Q X' T) =ᶠ[𝓝 X]
      fun X' ↦ T ^ (1 / 3 : ℝ) * novikovSimReducedModV ε Q (novikovSimSKCoord X' T) := by
    filter_upwards [hc_cont.continuousAt.eventually hQ1] with X' hX'
      using negSKModifiedField_novikovSimSKQAnsatz ε Q X' hT hX'
  have hv_diff : DifferentiableAt ℝ (novikovSimReducedModV ε Q) Z := by
    have hfun : novikovSimReducedModV ε Q = fun Y ↦ (-deriv Q Y + 2 * ε) / (2 * Q Y) := by
      ext Y; rw [novikovSimReducedModV_def]; ring
    rw [hfun]; exact ((hQ2.neg.add_const (2 * ε)).div (hQ1.self_of_nhds.const_mul 2)
      (mul_ne_zero two_ne_zero hQZ))
  have hc : HasDerivAt (fun X' ↦ novikovSimSKCoord X' T) (T ^ (1 / 3 : ℝ)) X := by
    simpa [novikovSimSKCoord_def] using (hasDerivAt_id' X).mul_const (T ^ (1 / 3 : ℝ))
  have hpow : T ^ (1 / 3 : ℝ) * T ^ (1 / 3 : ℝ) = T ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hT]; congr 1; ring
  rw [hev.deriv_eq]
  have hd := (hasDerivAt_scomp hc hv_diff.hasDerivAt).const_mul (T ^ (1 / 3 : ℝ))
  change deriv (fun X' ↦ T ^ (1 / 3 : ℝ) * novikovSimReducedModV ε Q (novikovSimSKCoord X' T)) X = _
  rw [hd.deriv]; linear_combination deriv (novikovSimReducedModV ε Q) Z * hpow
/-- Under $q(X, T) = T^{-1/3} Q(X T^{1/3})$ ($T > 0$), the Kaup–Kupershmidt field scales as
$V_\varepsilon(X, T) = T^{2/3} V_\varepsilon(Z)$. -/
theorem kkMiuraMap_negSKModifiedField_novikovSimSKQAnsatz (ε : ℝ) (Q : ℝ → ℝ) (X : ℝ) {T : ℝ}
    (hT : 0 < T) (hQ1 : ∀ᶠ Y in 𝓝 (novikovSimSKCoord X T), DifferentiableAt ℝ Q Y)
    (hQ2 : DifferentiableAt ℝ (deriv Q) (novikovSimSKCoord X T))
    (hQZ : Q (novikovSimSKCoord X T) ≠ 0) :
    kkMiuraMap (negSKModifiedField ε (fun X' ↦ novikovSimSKQAnsatz Q X' T)) X =
      T ^ (2 / 3 : ℝ) * novikovSimReducedKKField ε Q (novikovSimSKCoord X T) := by
  have hpow : T ^ (1 / 3 : ℝ) * T ^ (1 / 3 : ℝ) = T ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hT]; congr 1; ring
  rw [kkMiuraMap_def, deriv_negSKModifiedField_novikovSimSKQAnsatz ε Q X hT hQ1 hQ2 hQZ,
    negSKModifiedField_novikovSimSKQAnsatz ε Q X hT hQ1.self_of_nhds, novikovSimReducedKKField_def]
  linear_combination -(1 / 4 : ℝ) * novikovSimReducedModV ε Q (novikovSimSKCoord X T) ^ 2 * hpow
/-- Under $q(X, T) = T^{-1/3} Q(X T^{1/3})$ ($T > 0$), the Sawada–Kotera field scales as
$\hat{V}(X, T) = T^{2/3} \hat{V}(Z)$. -/
theorem negSKPotentialVHat_novikovSimSKQAnsatz (Q : ℝ → ℝ) (X : ℝ) {T : ℝ} (hT : 0 < T)
    (hQpos : ∀ᶠ Y in 𝓝 (novikovSimSKCoord X T), 0 < Q Y)
    (hQ1 : ∀ᶠ Y in 𝓝 (novikovSimSKCoord X T), DifferentiableAt ℝ Q Y)
    (hQ2 : DifferentiableAt ℝ (deriv Q) (novikovSimSKCoord X T)) :
    negSKPotentialVHat (fun X' ↦ novikovSimSKQAnsatz Q X' T) X =
      T ^ (2 / 3 : ℝ) * novikovSimReducedSKField Q (novikovSimSKCoord X T) := by
  set Z := novikovSimSKCoord X T
  have hc_cont : Continuous (fun X' ↦ novikovSimSKCoord X' T) := continuous_id.mul continuous_const
  have hqpos : ∀ᶠ X' in 𝓝 X, 0 < novikovSimSKQAnsatz Q X' T := by
    filter_upwards [hc_cont.continuousAt.eventually hQpos] with X' hX'
    rw [novikovSimSKQAnsatz_def]; exact mul_pos (Real.rpow_pos_of_pos hT _) hX'
  have hq1 : ∀ᶠ X' in 𝓝 X, DifferentiableAt ℝ (fun Y ↦ novikovSimSKQAnsatz Q Y T) X' := by
    filter_upwards [hc_cont.continuousAt.eventually hQ1] with X' hX'
    have hc' : HasDerivAt (fun Y ↦ novikovSimSKCoord Y T) (T ^ (1 / 3 : ℝ)) X' := by
      simpa [novikovSimSKCoord_def] using (hasDerivAt_id' X').mul_const (T ^ (1 / 3 : ℝ))
    exact ((hasDerivAt_scomp hc' hX'.hasDerivAt).const_mul (T ^ (-1 / 3 : ℝ))).differentiableAt
  have hmul : T ^ (-1 / 3 : ℝ) * T ^ (1 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hT, show (-1 / 3 + 1 / 3 : ℝ) = 0 by ring, Real.rpow_zero]
  have hdq_ev : deriv (fun Y ↦ novikovSimSKQAnsatz Q Y T) =ᶠ[𝓝 X]
      fun X' ↦ deriv Q (novikovSimSKCoord X' T) := by
    filter_upwards [hc_cont.continuousAt.eventually hQ1] with X' hX'
    have hc' : HasDerivAt (fun Y ↦ novikovSimSKCoord Y T) (T ^ (1 / 3 : ℝ)) X' := by
      simpa [novikovSimSKCoord_def] using (hasDerivAt_id' X').mul_const (T ^ (1 / 3 : ℝ))
    have hd := (hasDerivAt_scomp hc' hX'.hasDerivAt).const_mul (T ^ (-1 / 3 : ℝ))
    change deriv (fun Y ↦ T ^ (-1 / 3 : ℝ) * Q (novikovSimSKCoord Y T)) X' = _
    rw [hd.deriv]; linear_combination deriv Q (novikovSimSKCoord X' T) * hmul
  have hc : HasDerivAt (fun X' ↦ novikovSimSKCoord X' T) (T ^ (1 / 3 : ℝ)) X := by
    simpa [novikovSimSKCoord_def] using (hasDerivAt_id' X).mul_const (T ^ (1 / 3 : ℝ))
  have hq2 : DifferentiableAt ℝ (deriv (fun Y ↦ novikovSimSKQAnsatz Q Y T)) X :=
    (hasDerivAt_scomp hc hQ2.hasDerivAt).differentiableAt.congr_of_eventuallyEq hdq_ev
  have hpow : T ^ (1 / 3 : ℝ) * T ^ (1 / 3 : ℝ) = T ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hT]; congr 1; ring
  rw [← skMiuraMap_negSKModifiedField_eq_negSKPotentialVHat 1 _ X (by norm_num) hqpos hq1 hq2,
    ← skMiuraMap_novikovSimReducedModV_plus Q Z hQpos hQ1 hQ2, skMiuraMap_def, skMiuraMap_def,
    deriv_negSKModifiedField_novikovSimSKQAnsatz 1 Q X hT hQ1 hQ2 hQpos.self_of_nhds.ne',
    negSKModifiedField_novikovSimSKQAnsatz 1 Q X hT hQ1.self_of_nhds,
    show novikovSimSKCoord X T = Z from rfl]
  linear_combination -novikovSimReducedModV 1 Q Z ^ 2 * hpow
/-- Linear Miura relation $V_\varepsilon = \tfrac{1}{4}(v_\varepsilon' - v_\varepsilon^2) -
\tfrac{3}{4} v_\varepsilon'$. -/
theorem novikovSimReducedKKField_eq_quarter_skMiuraMap_sub (ε : ℝ) (Q : ℝ → ℝ) (Z : ℝ) :
    novikovSimReducedKKField ε Q Z =
      1 / 4 * skMiuraMap (novikovSimReducedModV ε Q) Z -
        3 / 4 * deriv (novikovSimReducedModV ε Q) Z :=
  kkMiuraMap_eq_quarter_skMiuraMap_sub (novikovSimReducedModV ε Q) Z
/-- Reduced Miura identity $V_\pm(Z) = \tfrac{1}{4}\hat{V}(Z) - \tfrac{3}{4} v_\pm'(Z)$ when
$\varepsilon^2 = 1$ and $Q > 0$ near $Z$. -/
theorem novikovSimReducedKKField_eq_quarter_reducedSKField_sub (ε : ℝ) (Q : ℝ → ℝ) (Z : ℝ)
    (hε : ε ^ 2 = 1) (hQpos : ∀ᶠ Y in 𝓝 Z, 0 < Q Y)
    (hQ1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ Q Y) (hQ2 : DifferentiableAt ℝ (deriv Q) Z) :
    novikovSimReducedKKField ε Q Z =
      1 / 4 * novikovSimReducedSKField Q Z - 3 / 4 * deriv (novikovSimReducedModV ε Q) Z := by
  rw [novikovSimReducedKKField_eq_quarter_skMiuraMap_sub,
    skMiuraMap_novikovSimReducedModV_eq ε Q Z hε hQpos hQ1 hQ2]

/-! ### 2. Compact Painlevé III Formulas and Discrete Bäcklund Symmetries -/
/-- Compact Painlevé III expression $V_a(Z) = -\frac{1}{4 P_a^2}(P_{a,Z}^2 - 1) +
\frac{1}{2 Z P_a}(P_{a,Z} - 3 P_a^3 - a)$ for the reduced Kaup–Kupershmidt field. -/
def novikovSimKKFieldA (a : ℝ) (P : ℝ → ℝ) (Z : ℝ) : ℝ :=
  -(1 / (4 * P Z ^ 2)) * (deriv P Z ^ 2 - 1) + 1 / (2 * Z * P Z) * (deriv P Z - 3 * P Z ^ 3 - a)
/-- Pointwise evaluation of `novikovSimKKFieldA`. -/
@[simp, grind =] theorem novikovSimKKFieldA_def (a : ℝ) (P : ℝ → ℝ) (Z : ℝ) :
    novikovSimKKFieldA a P Z = -(1 / (4 * P Z ^ 2)) * (deriv P Z ^ 2 - 1) +
        1 / (2 * Z * P Z) * (deriv P Z - 3 * P Z ^ 3 - a) := by rfl
/-- Compact Painlevé III expression $\hat{V}_a(Z) = -\frac{1}{P_a^2}(P_{a,Z} + 2)(P_{a,Z} + 1) +
\frac{1}{Z P_a}(-P_{a,Z} + 3 P_a^3 + a)$ for the reduced Sawada–Kotera field. -/
def novikovSimSKFieldA (a : ℝ) (P : ℝ → ℝ) (Z : ℝ) : ℝ :=
  -(1 / P Z ^ 2) * (deriv P Z + 2) * (deriv P Z + 1) +
    1 / (Z * P Z) * (-deriv P Z + 3 * P Z ^ 3 + a)
/-- Pointwise evaluation of `novikovSimSKFieldA`. -/
@[simp, grind =] theorem novikovSimSKFieldA_def (a : ℝ) (P : ℝ → ℝ) (Z : ℝ) :
    novikovSimSKFieldA a P Z = -(1 / P Z ^ 2) * (deriv P Z + 2) * (deriv P Z + 1) +
        1 / (Z * P Z) * (-deriv P Z + 3 * P Z ^ 3 + a) := by rfl
private theorem novikovSimQFromR_derivs_of_kkPainleveIII (a : ℝ) (P : ℝ → ℝ) {Z : ℝ}
    (hZ : Z ≠ 0) (hPZ : P Z ≠ 0) (hα : novikovSimAlphaFromA a ≠ 0)
    (hR : 3 * novikovSimRFromKKP a P Z ^ 2 - Z ≠ 0)
    (hP1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ P Y)
    (hP2 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ (deriv P) Y)
    (hode : ∀ᶠ Y in 𝓝 Z, novikovSimKKPainleveIIIODE a P Y) :
    let α := novikovSimAlphaFromA a
    let R := novikovSimRFromKKP a P
    let Q := novikovSimQFromR α R
    Q Z ≠ 0 ∧ (∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ R Y) ∧ DifferentiableAt ℝ (deriv R) Z ∧
      (∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ Q Y) ∧ DifferentiableAt ℝ (deriv Q) Z ∧
      novikovSimSecondOrderRODE α R Z := by
  dsimp only
  set α := novikovSimAlphaFromA a; set R := novikovSimRFromKKP a P; set Q := novikovSimQFromR α R
  have ha : a = -3 / 2 + 3 * α := by dsimp only [α]; rw [novikovSimAlphaFromA_def]; ring
  have hQZ : Q Z ≠ 0 := by
    dsimp only [Q]; rw [novikovSimQFromR_def, show Z / 3 - R Z ^ 2 = -(3 * R Z ^ 2 - Z) / 3 by ring]
    exact div_ne_zero (div_ne_zero (neg_ne_zero.mpr hR) (by norm_num)) hα
  have hPZ_ev := hP1.self_of_nhds.continuousAt.eventually_ne hPZ
  have hR1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ R Y := by
    filter_upwards [hPZ_ev, hP1, hP2] with Y hPY hY1 hY2
      using differentiableAt_novikovSimRFromKKP a P hPY hY1 hY2
  have hevR' : deriv R =ᶠ[𝓝 Z] fun Y ↦ P Y - (3 * P Y * R Y + (a + 1)) / Y * R Y := by
    filter_upwards [eventually_ne_nhds hZ, hPZ_ev, hP1, hP2, hode] with Y hY hPY hY1 hY2 hYode
      using novikovSimDeriv_rFromKKP a P hY hPY hY1 hY2 hYode
  have hR1Z := hR1.self_of_nhds
  have hR2 : DifferentiableAt ℝ (deriv R) Z :=
    (hP1.self_of_nhds.sub (((((hP1.self_of_nhds.const_mul 3).mul hR1Z).add_const (a + 1)).div
      differentiableAt_id hZ).mul hR1Z)).congr_of_eventuallyEq hevR'
  have hQ1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ Q Y := by
    filter_upwards [hR1] with Y hY
      using ((differentiableAt_id.div_const 3).sub (hY.pow 2)).div_const α
  have hevQ' : deriv Q =ᶠ[𝓝 Z] fun Y ↦ (1 / 3 - 2 * R Y * deriv R Y) / α := by
    filter_upwards [hR1] with Y hY using novikovSimDeriv_qFromR α R Y hY
  have hQ2 : DifferentiableAt ℝ (deriv Q) Z :=
    (((differentiableAt_const (1 / 3 : ℝ)).sub
      ((hR1Z.const_mul 2).mul hR2)).div_const α).congr_of_eventuallyEq hevQ'
  exact ⟨hQZ, hR1, hR2, hQ1, hQ2,
    novikovSimRFromKKP_solves_secondOrderRODE a α P (Or.inl ha) hZ hPZ hR hP1 hP2 hode⟩
private theorem novikovSimSK_and_KK_eq_fieldA (a : ℝ) (P : ℝ → ℝ) {Z : ℝ}
    (hZ : Z ≠ 0) (hPZ : P Z ≠ 0) (hα : novikovSimAlphaFromA a ≠ 0)
    (hR : 3 * novikovSimRFromKKP a P Z ^ 2 - Z ≠ 0)
    (hP1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ P Y)
    (hP2 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ (deriv P) Y)
    (hode : ∀ᶠ Y in 𝓝 Z, novikovSimKKPainleveIIIODE a P Y) :
    let Q := novikovSimQFromR (novikovSimAlphaFromA a) (novikovSimRFromKKP a P);
    (-deriv (deriv Q) Z / (2 * Q Z) + deriv Q Z ^ 2 / (4 * Q Z ^ 2) - 1 / Q Z ^ 2 =
      novikovSimSKFieldA a P Z) ∧
      novikovSimReducedKKField 1 Q Z = novikovSimKKFieldA a P Z := by
  dsimp only
  rcases novikovSimQFromR_derivs_of_kkPainleveIII a P hZ hPZ hα hR hP1 hP2 hode with
    ⟨hQZ, hR1, hR2, hQ1, hQ2, hRode⟩
  set α := novikovSimAlphaFromA a; set R := novikovSimRFromKKP a P; set Q := novikovSimQFromR α R
  have hαQ : α * Q Z = Z / 3 - R Z ^ 2 := novikovSimFirstIntegralRel_qFromR hα R Z
  have hαQ' : α * deriv Q Z = 1 / 3 - 2 * R Z * deriv R Z := by
    dsimp only [Q]; rw [novikovSimDeriv_qFromR α R Z hR1.self_of_nhds, mul_div_cancel₀ _ hα]
  have hαQ'' : α * deriv (deriv Q) Z = -2 * (R Z * deriv (deriv R) Z + deriv R Z ^ 2) := by
    dsimp only [Q]; rw [novikovSimDeriv2_qFromR α R Z hR1 hR2, mul_div_cancel₀ _ hα]
  have hR'' : (Z / 3 - R Z ^ 2) * deriv (deriv R) Z =
      -(R Z * deriv R Z ^ 2 - R Z ^ 2 / Z * deriv R Z + 3 / Z * R Z ^ 4 - 2 * R Z ^ 2 +
        (1 / 12 - 3 * α ^ 2) / Z * R Z + 1 / 3 * Z) := by
    have hsub : R Z ^ 2 - 1 / 3 * Z ≠ 0 := fun h0 ↦ hR (by linarith)
    rw [novikovSimSecondOrderRODE_iff, novikovSimSecondOrderRRHS_def] at hRode
    rw [hRode, show Z / 3 - R Z ^ 2 = -(R Z ^ 2 - 1 / 3 * Z) by ring,
      neg_mul, ← mul_assoc, mul_one_div_cancel hsub, one_mul]
  have hdP : deriv P Z = (3 * P Z ^ 2 * R Z - Z + (a + 1) * P Z) / Z := by
    have h1 : 3 * P Z ^ 2 * R Z = Z * (deriv P Z + 1) - (a + 1) * P Z := by
      dsimp only [R]; rw [novikovSimRFromKKP_def]; field_simp [hPZ]
    rw [eq_div_iff hZ]; linarith
  have hR' := novikovSimDeriv_rFromKKP a P hZ hPZ hP1.self_of_nhds hP2.self_of_nhds
    hode.self_of_nhds
  have hsk : -deriv (deriv Q) Z / (2 * Q Z) + deriv Q Z ^ 2 / (4 * Q Z ^ 2) - 1 / Q Z ^ 2 =
      novikovSimSKFieldA a P Z := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero 2 hα))
      (pow_ne_zero 2 hQZ))
    have h1 : 4 * α ^ 2 * Q Z ^ 2 *
        (-deriv (deriv Q) Z / (2 * Q Z) + deriv Q Z ^ 2 / (4 * Q Z ^ 2) - 1 / Q Z ^ 2) =
        -2 * (α * Q Z) * (α * deriv (deriv Q) Z) + (α * deriv Q Z) ^ 2 - 4 * α ^ 2 := by
      field_simp [hQZ]; ring
    have hrhs : 4 * α ^ 2 * Q Z ^ 2 * novikovSimSKFieldA a P Z =
        4 * (Z / 3 - R Z ^ 2) ^ 2 * novikovSimSKFieldA a P Z := by
      rw [show 4 * α ^ 2 * Q Z ^ 2 = 4 * (α * Q Z) ^ 2 by ring, hαQ]
    rw [h1, hrhs, hαQ, hαQ', hαQ'',
      show -2 * (Z / 3 - R Z ^ 2) * (-2 * (R Z * deriv (deriv R) Z + deriv R Z ^ 2)) =
        4 * R Z * ((Z / 3 - R Z ^ 2) * deriv (deriv R) Z) + 4 * (Z / 3 - R Z ^ 2) * deriv R Z ^ 2
        by ring,
      hR'', show deriv R Z = _ from hR', novikovSimSKFieldA_def, hdP,
      show α = _ from novikovSimAlphaFromA_def a]
    field_simp [hZ, hPZ]; ring
  refine ⟨hsk, ?_⟩
  have hfun : novikovSimReducedModV 1 Q = fun Y ↦ (-deriv Q Y + 2) / (2 * Q Y) := by
    ext Y; rw [novikovSimReducedModV_def]; ring
  have hdv : deriv (novikovSimReducedModV 1 Q) Z =
      ((-deriv (deriv Q) Z) * (2 * Q Z) - (-deriv Q Z + 2) * (2 * deriv Q Z)) / (2 * Q Z) ^ 2 := by
    rw [hfun]
    exact (((hQ2.hasDerivAt.neg).add_const 2).div (hQ1.self_of_nhds.hasDerivAt.const_mul 2)
      (mul_ne_zero two_ne_zero hQZ)).deriv
  have hv_id : novikovSimReducedKKField 1 Q Z =
      1 / 4 * (-deriv (deriv Q) Z / (2 * Q Z) + deriv Q Z ^ 2 / (4 * Q Z ^ 2) - 1 / Q Z ^ 2) +
        (3 / 8 * deriv (deriv Q) Z / Q Z - 3 / 8 * (deriv Q Z - 2) * deriv Q Z / Q Z ^ 2) := by
    rw [novikovSimReducedKKField_def, hdv, novikovSimReducedModV_def]; field_simp [hQZ]; ring
  rw [hv_id, hsk]
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (8 : ℝ) ≠ 0) (pow_ne_zero 2 hα))
    (pow_ne_zero 2 hQZ))
  have h1 : 8 * α ^ 2 * Q Z ^ 2 *
      (1 / 4 * novikovSimSKFieldA a P Z +
        (3 / 8 * deriv (deriv Q) Z / Q Z - 3 / 8 * (deriv Q Z - 2) * deriv Q Z / Q Z ^ 2)) =
      2 * (α * Q Z) ^ 2 * novikovSimSKFieldA a P Z +
        3 * (α * Q Z) * (α * deriv (deriv Q) Z) -
        3 * (α * deriv Q Z - 2 * α) * (α * deriv Q Z) := by
    field_simp [hQZ]; ring
  have hrhs : 8 * α ^ 2 * Q Z ^ 2 * novikovSimKKFieldA a P Z =
      8 * (Z / 3 - R Z ^ 2) ^ 2 * novikovSimKKFieldA a P Z := by
    rw [show 8 * α ^ 2 * Q Z ^ 2 = 8 * (α * Q Z) ^ 2 by ring, hαQ]
  rw [h1, hrhs, hαQ, hαQ', hαQ'',
    show 3 * (Z / 3 - R Z ^ 2) * (-2 * (R Z * deriv (deriv R) Z + deriv R Z ^ 2)) =
      -6 * R Z * ((Z / 3 - R Z ^ 2) * deriv (deriv R) Z) - 6 * (Z / 3 - R Z ^ 2) * deriv R Z ^ 2
      by ring,
    hR'', show deriv R Z = _ from hR', novikovSimSKFieldA_def, novikovSimKKFieldA_def, hdP,
    show α = _ from novikovSimAlphaFromA_def a]
  field_simp [hZ, hPZ]; ring
private theorem novikovSimSKExpanded_eq_skFieldA (a : ℝ) (P : ℝ → ℝ) {Z : ℝ}
    (hZ : Z ≠ 0) (hPZ : P Z ≠ 0) (hα : novikovSimAlphaFromA a ≠ 0)
    (hR : 3 * novikovSimRFromKKP a P Z ^ 2 - Z ≠ 0)
    (hP1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ P Y)
    (hP2 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ (deriv P) Y)
    (hode : ∀ᶠ Y in 𝓝 Z, novikovSimKKPainleveIIIODE a P Y) :
    let Q := novikovSimQFromR (novikovSimAlphaFromA a) (novikovSimRFromKKP a P);
    -deriv (deriv Q) Z / (2 * Q Z) + deriv Q Z ^ 2 / (4 * Q Z ^ 2) - 1 / Q Z ^ 2 =
      novikovSimSKFieldA a P Z :=
  (novikovSimSK_and_KK_eq_fieldA a P hZ hPZ hα hR hP1 hP2 hode).1
/-- Identification $V_+(Z) = V_a(Z)$: for a solution $P$ of
`novikovSimKKPainleveIIIODE a P` near $Z \neq 0$, the positive-branch reduced Kaup–Kupershmidt
field equals `novikovSimKKFieldA a P Z`. -/
theorem novikovSimReducedKKField_plus_eq_kkFieldA (a : ℝ) (P : ℝ → ℝ) {Z : ℝ}
    (hZ : Z ≠ 0) (hPZ : P Z ≠ 0) (hα : novikovSimAlphaFromA a ≠ 0)
    (hR : 3 * novikovSimRFromKKP a P Z ^ 2 - Z ≠ 0)
    (hP1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ P Y)
    (hP2 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ (deriv P) Y)
    (hode : ∀ᶠ Y in 𝓝 Z, novikovSimKKPainleveIIIODE a P Y) :
    novikovSimReducedKKField 1
        (novikovSimQFromR (novikovSimAlphaFromA a) (novikovSimRFromKKP a P)) Z =
      novikovSimKKFieldA a P Z :=
  (novikovSimSK_and_KK_eq_fieldA a P hZ hPZ hα hR hP1 hP2 hode).2
/-- Identification $\hat{V}(Z) = \hat{V}_a(Z)$: when $Q > 0$ near $Z$, the reduced Sawada–Kotera
field equals `novikovSimSKFieldA a P Z`. -/
theorem novikovSimReducedSKField_eq_skFieldA (a : ℝ) (P : ℝ → ℝ) {Z : ℝ}
    (hZ : Z ≠ 0) (hPZ : P Z ≠ 0) (hα : novikovSimAlphaFromA a ≠ 0)
    (hQpos : ∀ᶠ Y in 𝓝 Z,
      0 < novikovSimQFromR (novikovSimAlphaFromA a) (novikovSimRFromKKP a P) Y)
    (hP1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ P Y)
    (hP2 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ (deriv P) Y)
    (hode : ∀ᶠ Y in 𝓝 Z, novikovSimKKPainleveIIIODE a P Y) :
    novikovSimReducedSKField
        (novikovSimQFromR (novikovSimAlphaFromA a) (novikovSimRFromKKP a P)) Z =
      novikovSimSKFieldA a P Z := by
  have hR : 3 * novikovSimRFromKKP a P Z ^ 2 - Z ≠ 0 := fun h0 ↦ hQpos.self_of_nhds.ne'
    (by rw [novikovSimQFromR_def, show Z / 3 - novikovSimRFromKKP a P Z ^ 2 =
          -(3 * novikovSimRFromKKP a P Z ^ 2 - Z) / 3 by ring, h0]; ring)
  rcases novikovSimQFromR_derivs_of_kkPainleveIII a P hZ hPZ hα hR hP1 hP2 hode with
    ⟨_, _, _, hQ1, hQ2, _⟩
  have hfn : novikovSimReducedSKField
      (novikovSimQFromR (novikovSimAlphaFromA a) (novikovSimRFromKKP a P)) Z =
      negSKPotentialVHat
        (novikovSimQFromR (novikovSimAlphaFromA a) (novikovSimRFromKKP a P)) Z := by
    rw [novikovSimReducedSKField_def, negSKPotentialVHat_def]
  rw [hfn, negSKPotentialVHat_eq_expanded _ Z hQpos hQ1 hQ2]
  exact novikovSimSKExpanded_eq_skFieldA a P hZ hPZ hα hR hP1 hP2 hode
private theorem partner_kkPainleveIII_nhds (a : ℝ) (P : ℝ → ℝ) {Z : ℝ}
    (hZ : Z ≠ 0) (hPZ : P Z ≠ 0) (hR : 3 * novikovSimRFromKKP a P Z ^ 2 - Z ≠ 0)
    (hPpartner : novikovSimBacklundPartnerNegSubThree a P Z ≠ 0)
    (hP1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ P Y)
    (hP2 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ (deriv P) Y)
    (hode : ∀ᶠ Y in 𝓝 Z, novikovSimKKPainleveIIIODE a P Y) :
    let P_neg := novikovSimBacklundPartnerNegSubThree a P
    (∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ P_neg Y) ∧
      (∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ (deriv P_neg) Y) ∧
      (∀ᶠ Y in 𝓝 Z, novikovSimKKPainleveIIIODE (-a - 3) P_neg Y) ∧
      (∀ᶠ Y in 𝓝 Z, novikovSimRFromKKP (-a - 3) P_neg Y = novikovSimRFromKKP a P Y) := by
  dsimp only
  set α := novikovSimAlphaFromA a; set R := novikovSimRFromKKP a P
  set P_neg := novikovSimBacklundPartnerNegSubThree a P
  have ha1 : a = -3 / 2 + 3 * α := by dsimp only [α]; rw [novikovSimAlphaFromA_def]; ring
  have ha2 : -a - 3 = -3 / 2 - 3 * α := by dsimp only [α]; rw [novikovSimAlphaFromA_def]; ring
  have hPZ_ev := hP1.self_of_nhds.continuousAt.eventually_ne hPZ
  have hR1_ev : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ R Y := by
    filter_upwards [hPZ_ev, hP1, hP2] with Y hPY hY1 hY2
      using differentiableAt_novikovSimRFromKKP a P hPY hY1 hY2
  have hR_ev := (((hR1_ev.self_of_nhds.continuousAt.pow 2).const_mul 3).sub
    continuousAt_id).eventually_ne hR
  have hevR' : deriv R =ᶠ[𝓝 Z] fun Y ↦ P Y - (3 * P Y * R Y + (a + 1)) / Y * R Y := by
    filter_upwards [eventually_ne_nhds hZ, hPZ_ev, hP1, hP2, hode] with Y hY hPY hY1 hY2 hYode
      using novikovSimDeriv_rFromKKP a P hY hPY hY1 hY2 hYode
  have hR2_ev : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ (deriv R) Y := by
    filter_upwards [eventually_ne_nhds hZ, hP1, hR1_ev, hevR'.eventually_nhds] with
      Y hY hY1 hRY1 hYev
    exact (hY1.sub (((((hY1.const_mul 3).mul hRY1).add_const (a + 1)).div
      differentiableAt_id hY).mul hRY1)).congr_of_eventuallyEq hYev
  have hRode_ev : ∀ᶠ Y in 𝓝 Z, novikovSimSecondOrderRODE α R Y := by
    filter_upwards [eventually_ne_nhds hZ, hPZ_ev, hR_ev, hP1.eventually_nhds,
      hP2.eventually_nhds, hode.eventually_nhds] with Y hY hPY hRY hY1 hY2 hYode
      using novikovSimRFromKKP_solves_secondOrderRODE a α P (Or.inl ha1) hY hPY hRY hY1 hY2 hYode
  have hPn_fn : P_neg = novikovSimKKPFromR (-a - 3) R :=
    funext (novikovSimBacklundPartnerNegSubThree_def a P)
  have hPn1_ev : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ P_neg Y := by
    filter_upwards [hR_ev, hR1_ev, hR2_ev] with Y hRY hRY1 hRY2
    rw [hPn_fn, funext (novikovSimKKPFromR_def (-a - 3) R)]
    exact (((differentiableAt_id.mul hRY2).add (hRY1.const_mul (-a - 3 + 1))).neg).div
      (((hRY1.pow 2).const_mul 3).sub differentiableAt_id) hRY
  have hPnZ_ev := hPn1_ev.self_of_nhds.continuousAt.eventually_ne hPpartner
  have hevPn' : deriv P_neg =ᶠ[𝓝 Z]
      fun Y ↦ (3 * P_neg Y ^ 2 * R Y + (-a - 3 + 1) * P_neg Y) / Y - 1 := by
    filter_upwards [eventually_ne_nhds hZ, hR_ev, hR1_ev, hR2_ev, hRode_ev] with
      Y hY hRY hRY1 hRY2 hRYode
    rw [hPn_fn]; exact novikovSimDeriv_kkPFromR (-a - 3) α R (Or.inr ha2) hY hRY hRY1 hRY2 hRYode
  have hPn2_ev : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ (deriv P_neg) Y := by
    filter_upwards [eventually_ne_nhds hZ, hPn1_ev, hR1_ev, hevPn'.eventually_nhds] with
      Y hY hPnY hRY1 hYev
    exact (((((hPnY.pow 2).const_mul 3).mul hRY1).add (hPnY.const_mul (-a - 3 + 1))).div
      differentiableAt_id hY |>.sub_const 1).congr_of_eventuallyEq hYev
  have hPnode_ev : ∀ᶠ Y in 𝓝 Z, novikovSimKKPainleveIIIODE (-a - 3) P_neg Y := by
    filter_upwards [eventually_ne_nhds hZ, hR_ev, hPnZ_ev, hR1_ev.eventually_nhds,
      hR2_ev.eventually_nhds, hRode_ev.eventually_nhds] with Y hY hRY hPnY hRY1 hRY2 hRYode
    rw [hPn_fn]; exact novikovSimKKPFromR_solves_kkPainleveIIIODE (-a - 3) α R (Or.inr ha2) hY hRY
      hPnY hRY1 hRY2 hRYode
  have hR_partner_ev : ∀ᶠ Y in 𝓝 Z, novikovSimRFromKKP (-a - 3) P_neg Y = R Y := by
    filter_upwards [eventually_ne_nhds hZ, hPZ_ev, hR_ev, hPnZ_ev, hP1.eventually_nhds,
      hP2.eventually_nhds, hode.eventually_nhds] with Y hY hPY hRY hPnY hY1 hY2 hYode
      using novikovSimR_neg_sub_three_eq a P hY hPY hRY hPnY hY1 hY2 hYode
  exact ⟨hPn1_ev, hPn2_ev, hPnode_ev, hR_partner_ev⟩
/-- Identification $V_-(Z) = V_{-a-3}(Z)$: the negative-branch reduced Kaup–Kupershmidt field
equals `novikovSimKKFieldA (-a - 3) (novikovSimBacklundPartnerNegSubThree a P) Z`. -/
theorem novikovSimReducedKKField_minus_eq_kkFieldA_partner (a : ℝ) (P : ℝ → ℝ) {Z : ℝ}
    (hZ : Z ≠ 0) (hPZ : P Z ≠ 0) (hα : novikovSimAlphaFromA a ≠ 0)
    (hR : 3 * novikovSimRFromKKP a P Z ^ 2 - Z ≠ 0)
    (hPpartner : novikovSimBacklundPartnerNegSubThree a P Z ≠ 0)
    (hP1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ P Y)
    (hP2 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ (deriv P) Y)
    (hode : ∀ᶠ Y in 𝓝 Z, novikovSimKKPainleveIIIODE a P Y) :
    novikovSimReducedKKField (-1)
        (novikovSimQFromR (novikovSimAlphaFromA a) (novikovSimRFromKKP a P)) Z =
      novikovSimKKFieldA (-a - 3) (novikovSimBacklundPartnerNegSubThree a P) Z := by
  rcases partner_kkPainleveIII_nhds a P hZ hPZ hR hPpartner hP1 hP2 hode with
    ⟨hPn1, hPn2, hPnode, hR_partner⟩
  set P_neg := novikovSimBacklundPartnerNegSubThree a P
  set Q := novikovSimQFromR (novikovSimAlphaFromA a) (novikovSimRFromKKP a P)
  set Q_neg := novikovSimQFromR (novikovSimAlphaFromA (-a - 3)) (novikovSimRFromKKP (-a - 3) P_neg)
  have hα_neg : novikovSimAlphaFromA (-a - 3) ≠ 0 := by
    rw [novikovSimAlphaFromA_neg_sub_three]; exact neg_ne_zero.mpr hα
  have hR_neg : 3 * novikovSimRFromKKP (-a - 3) P_neg Z ^ 2 - Z ≠ 0 :=
    hR_partner.self_of_nhds ▸ hR
  have hQ_neg_ev : Q_neg =ᶠ[𝓝 Z] fun Y ↦ -Q Y := by
    filter_upwards [hR_partner] with Y hRY
    dsimp only [Q_neg, Q]
    rw [novikovSimQFromR_def, novikovSimQFromR_def, novikovSimAlphaFromA_neg_sub_three, hRY]; ring
  have hv_ev : novikovSimReducedModV 1 Q_neg =ᶠ[𝓝 Z] novikovSimReducedModV (-1) Q := by
    filter_upwards [hQ_neg_ev.eventually_nhds] with Y hYev
    rw [novikovSimReducedModV_def, EventuallyEq.deriv_eq hYev, hYev.self_of_nhds,
      ← novikovSimReducedModV_def, novikovSimReducedModV_neg_q]
  have hkk_eq : novikovSimReducedKKField 1 Q_neg Z = novikovSimReducedKKField (-1) Q Z := by
    rw [novikovSimReducedKKField_def, novikovSimReducedKKField_def, hv_ev.deriv_eq,
      hv_ev.self_of_nhds]
  rw [← hkk_eq]
  exact novikovSimReducedKKField_plus_eq_kkFieldA (-a - 3) P_neg hZ hPpartner hα_neg hR_neg
    hPn1 hPn2 hPnode
/-- Sign-reflection symmetry $V_{-a}(Z) = V_a(Z)$ under $P_{-a} = -P_a$. -/
theorem novikovSimKKFieldA_neg_eq (a : ℝ) (P : ℝ → ℝ) {Z : ℝ} (hZ : Z ≠ 0) (hPZ : P Z ≠ 0) :
    novikovSimKKFieldA (-a) (novikovSimBacklundNeg P) Z = novikovSimKKFieldA a P Z := by
  have hd : deriv (novikovSimBacklundNeg P) Z = -deriv P Z := by
    rw [show novikovSimBacklundNeg P = -P from funext (novikovSimBacklundNeg_def P)]
    exact deriv.neg
  rw [novikovSimKKFieldA_def, novikovSimKKFieldA_def, hd, novikovSimBacklundNeg_def]
  field_simp [hZ, hPZ, neg_ne_zero.mpr hPZ]; ring
/-- Discrete symmetry $\hat{V}_{-a-3}(Z) = \hat{V}_a(Z)$ under the partner map
`novikovSimBacklundPartnerNegSubThree`. -/
theorem novikovSimSKFieldA_partner_eq (a : ℝ) (P : ℝ → ℝ) {Z : ℝ}
    (hZ : Z ≠ 0) (hPZ : P Z ≠ 0) (hα : novikovSimAlphaFromA a ≠ 0)
    (hR : 3 * novikovSimRFromKKP a P Z ^ 2 - Z ≠ 0)
    (hPpartner : novikovSimBacklundPartnerNegSubThree a P Z ≠ 0)
    (hP1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ P Y)
    (hP2 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ (deriv P) Y)
    (hode : ∀ᶠ Y in 𝓝 Z, novikovSimKKPainleveIIIODE a P Y) :
    novikovSimSKFieldA (-a - 3) (novikovSimBacklundPartnerNegSubThree a P) Z =
      novikovSimSKFieldA a P Z := by
  rcases partner_kkPainleveIII_nhds a P hZ hPZ hR hPpartner hP1 hP2 hode with
    ⟨hPn1, hPn2, hPnode, hR_partner⟩
  set P_neg := novikovSimBacklundPartnerNegSubThree a P
  set Q := novikovSimQFromR (novikovSimAlphaFromA a) (novikovSimRFromKKP a P)
  set Q_neg := novikovSimQFromR (novikovSimAlphaFromA (-a - 3)) (novikovSimRFromKKP (-a - 3) P_neg)
  have hα_neg : novikovSimAlphaFromA (-a - 3) ≠ 0 := by
    rw [novikovSimAlphaFromA_neg_sub_three]; exact neg_ne_zero.mpr hα
  have hR_neg : 3 * novikovSimRFromKKP (-a - 3) P_neg Z ^ 2 - Z ≠ 0 :=
    hR_partner.self_of_nhds ▸ hR
  have hQ_neg_ev : Q_neg =ᶠ[𝓝 Z] fun Y ↦ -Q Y := by
    filter_upwards [hR_partner] with Y hRY
    dsimp only [Q_neg, Q]
    rw [novikovSimQFromR_def, novikovSimQFromR_def, novikovSimAlphaFromA_neg_sub_three, hRY]; ring
  have hd1 : deriv Q_neg Z = -deriv Q Z := by
    rw [hQ_neg_ev.deriv_eq]; change deriv (-Q) Z = -deriv Q Z; exact deriv.neg
  have hd2 : deriv (deriv Q_neg) Z = -deriv (deriv Q) Z := by
    rw [hQ_neg_ev.deriv.deriv_eq,
      show deriv (fun Y ↦ -Q Y) = -deriv Q from funext fun _ ↦ deriv.neg]
    exact deriv.neg
  have hsk1 : -deriv (deriv Q_neg) Z / (2 * Q_neg Z) + deriv Q_neg Z ^ 2 / (4 * Q_neg Z ^ 2) -
      1 / Q_neg Z ^ 2 = novikovSimSKFieldA (-a - 3) P_neg Z :=
    novikovSimSKExpanded_eq_skFieldA (-a - 3) P_neg hZ hPpartner hα_neg hR_neg hPn1 hPn2 hPnode
  have hsk2 : -deriv (deriv Q) Z / (2 * Q Z) + deriv Q Z ^ 2 / (4 * Q Z ^ 2) -
      1 / Q Z ^ 2 = novikovSimSKFieldA a P Z :=
    novikovSimSKExpanded_eq_skFieldA a P hZ hPZ hα hR hP1 hP2 hode
  rw [← hsk1, ← hsk2, hd2, hd1, hQ_neg_ev.self_of_nhds]
  simp only [neg_neg, mul_neg, div_neg, neg_div, neg_sq]
/-- Identification $V_{a+3}(Z) = V_{-a-3}(Z)$ relating `novikovSimBacklundShift3` and
`novikovSimBacklundPartnerNegSubThree`. -/
theorem novikovSimKKFieldA_shift3_eq_partner (a : ℝ) (P : ℝ → ℝ) {Z : ℝ}
    (hZ : Z ≠ 0) (hPZ : P Z ≠ 0) (hR : 3 * novikovSimRFromKKP a P Z ^ 2 - Z ≠ 0)
    (hPpartner : novikovSimBacklundPartnerNegSubThree a P Z ≠ 0)
    (hP1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ P Y)
    (hP2 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ (deriv P) Y)
    (hode : ∀ᶠ Y in 𝓝 Z, novikovSimKKPainleveIIIODE a P Y) :
    novikovSimKKFieldA (a + 3) (novikovSimBacklundShift3 a P) Z =
      novikovSimKKFieldA (-a - 3) (novikovSimBacklundPartnerNegSubThree a P) Z := by
  have hPZ_ev := hP1.self_of_nhds.continuousAt.eventually_ne hPZ
  have hR1_ev : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ (novikovSimRFromKKP a P) Y := by
    filter_upwards [hPZ_ev, hP1, hP2] with Y hPY hY1 hY2
      using differentiableAt_novikovSimRFromKKP a P hPY hY1 hY2
  have hR_ev := (((hR1_ev.self_of_nhds.continuousAt.pow 2).const_mul 3).sub
    continuousAt_id).eventually_ne hR
  have hev : novikovSimBacklundShift3 a P =ᶠ[𝓝 Z]
      novikovSimBacklundNeg (novikovSimBacklundPartnerNegSubThree a P) := by
    filter_upwards [eventually_ne_nhds hZ, hPZ_ev, hR_ev, hP1, hP2, hode] with
      Y hY hPY hRY hY1 hY2 hYode
    rw [novikovSimBacklundNeg_def]
    exact novikovSimBacklundShift3_eq_neg_partner a P hY hPY hRY hY1 hY2 hYode
  rw [novikovSimKKFieldA_def, hev.deriv_eq, hev.self_of_nhds, ← novikovSimKKFieldA_def,
    show a + 3 = -(-a - 3) by ring]
  exact novikovSimKKFieldA_neg_eq (-a - 3) (novikovSimBacklundPartnerNegSubThree a P) hZ hPpartner
/-- Combined Bäcklund identification $V_-(Z) = V_{a+3}(Z)$ via `novikovSimBacklundShift3`. -/
theorem novikovSimReducedKKField_minus_eq_kkFieldA_shift3 (a : ℝ) (P : ℝ → ℝ) {Z : ℝ}
    (hZ : Z ≠ 0) (hPZ : P Z ≠ 0) (hα : novikovSimAlphaFromA a ≠ 0)
    (hR : 3 * novikovSimRFromKKP a P Z ^ 2 - Z ≠ 0)
    (hPshift : novikovSimBacklundShift3 a P Z ≠ 0)
    (hP1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ P Y)
    (hP2 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ (deriv P) Y)
    (hode : ∀ᶠ Y in 𝓝 Z, novikovSimKKPainleveIIIODE a P Y) :
    novikovSimReducedKKField (-1)
        (novikovSimQFromR (novikovSimAlphaFromA a) (novikovSimRFromKKP a P)) Z =
      novikovSimKKFieldA (a + 3) (novikovSimBacklundShift3 a P) Z := by
  have hPpartner : novikovSimBacklundPartnerNegSubThree a P Z ≠ 0 := fun h0 ↦
    hPshift (by rw [novikovSimBacklundShift3_eq_neg_partner a P hZ hPZ hR hP1.self_of_nhds
      hP2.self_of_nhds hode.self_of_nhds, h0, neg_zero])
  rw [novikovSimKKFieldA_shift3_eq_partner a P hZ hPZ hR hPpartner hP1 hP2 hode]
  exact novikovSimReducedKKField_minus_eq_kkFieldA_partner a P hZ hPZ hα hR hPpartner hP1 hP2 hode

/-! ### 3. Tau-Function Relations, Movable Poles, and Hodograph Coordinate -/
/-- Reduced Kaup–Kupershmidt tau-function relation
$V(Z) = \tfrac{3}{4}\frac{\mathrm{d}^2}{\mathrm{d}Z^2}\log\tau(Z)$. -/
def IsNovikovKKTau (V τ : ℝ → ℝ) (Z : ℝ) : Prop :=
  V Z = 3 / 4 * deriv (deriv (fun Y ↦ Real.log (τ Y))) Z
/-- Pointwise characterization of `IsNovikovKKTau`. -/
@[simp, grind =] theorem isNovikovKKTau_iff (V τ : ℝ → ℝ) (Z : ℝ) :
    IsNovikovKKTau V τ Z ↔ V Z = 3 / 4 * deriv (deriv (fun Y ↦ Real.log (τ Y))) Z := by rfl
/-- Reduced Sawada–Kotera tau-function relation
$\hat{V}(Z) = 6\frac{\mathrm{d}^2}{\mathrm{d}Z^2}\log\hat{\tau}(Z)$. -/
def IsNovikovSKTau (Vhat τhat : ℝ → ℝ) (Z : ℝ) : Prop :=
  Vhat Z = 6 * deriv (deriv (fun Y ↦ Real.log (τhat Y))) Z
/-- Pointwise characterization of `IsNovikovSKTau`. -/
@[simp, grind =] theorem isNovikovSKTau_iff (Vhat τhat : ℝ → ℝ) (Z : ℝ) :
    IsNovikovSKTau Vhat τhat Z ↔ Vhat Z = 6 * deriv (deriv (fun Y ↦ Real.log (τhat Y))) Z := by rfl
private theorem log_deriv2_exp_linear_mul (A B : ℝ) (τ : ℝ → ℝ) {Z : ℝ}
    (hτZ : τ Z ≠ 0) (hτ : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ τ Y) :
    deriv (deriv (fun Y ↦ Real.log (Real.exp (A * Y + B) * τ Y))) Z =
      deriv (deriv (fun Y ↦ Real.log (τ Y))) Z := by
  have hτ_ev := hτ.self_of_nhds.continuousAt.eventually_ne hτZ
  have hd1 : deriv (fun Y ↦ Real.log (Real.exp (A * Y + B) * τ Y)) =ᶠ[𝓝 Z]
      fun Y ↦ deriv (fun W ↦ Real.log (τ W)) Y + A := by
    filter_upwards [hτ_ev.eventually_nhds, hτ] with Y hYne hYdiff
    have hlog : (fun W ↦ Real.log (Real.exp (A * W + B) * τ W)) =ᶠ[𝓝 Y]
        fun W ↦ (A * W + B) + Real.log (τ W) := by
      filter_upwards [hYne] with W hW; rw [Real.log_mul (Real.exp_pos _).ne' hW, Real.log_exp]
    rw [hlog.deriv_eq]
    have hdA : HasDerivAt (fun W ↦ A * W + B) A Y := by
      simpa using ((hasDerivAt_id' Y).const_mul A).add_const B
    have hdτ := hYdiff.hasDerivAt.log hYne.self_of_nhds
    rw [(hasDerivAt_fun_add hdA (hdτ.congr_deriv hdτ.deriv.symm)).deriv]; ring
  rw [hd1.deriv_eq, deriv_add_const]
/-- Gauge invariance of `IsNovikovKKTau` under $\tau(Y) \mapsto \exp(A Y + B)\tau(Y)$. -/
theorem isNovikovKKTau_exp_linear_mul (V τ : ℝ → ℝ) (A B : ℝ) {Z : ℝ}
    (hτZ : τ Z ≠ 0) (hτ : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ τ Y) :
    IsNovikovKKTau V (fun Y ↦ Real.exp (A * Y + B) * τ Y) Z ↔ IsNovikovKKTau V τ Z := by
  rw [isNovikovKKTau_iff, isNovikovKKTau_iff, log_deriv2_exp_linear_mul A B τ hτZ hτ]
/-- Gauge invariance of `IsNovikovSKTau` under
$\hat{\tau}(Y) \mapsto \exp(A Y + B)\hat{\tau}(Y)$. -/
theorem isNovikovSKTau_exp_linear_mul (Vhat τhat : ℝ → ℝ) (A B : ℝ) {Z : ℝ}
    (hτZ : τhat Z ≠ 0) (hτ : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ τhat Y) :
    IsNovikovSKTau Vhat (fun Y ↦ Real.exp (A * Y + B) * τhat Y) Z ↔ IsNovikovSKTau Vhat τhat Z := by
  rw [isNovikovSKTau_iff, isNovikovSKTau_iff, log_deriv2_exp_linear_mul A B τhat hτZ hτ]
/-- Symmetry identification $\tau_{-a} = \tau_a$: any tau function for $V_a$ is
also a tau function for $V_{-a}$ under $P_{-a} = -P_a$. -/
theorem isNovikovKKTau_neg_symm (a : ℝ) (P τ : ℝ → ℝ) {Z : ℝ} (hZ : Z ≠ 0) (hPZ : P Z ≠ 0)
    (hτ : IsNovikovKKTau (novikovSimKKFieldA a P) τ Z) :
    IsNovikovKKTau (novikovSimKKFieldA (-a) (novikovSimBacklundNeg P)) τ Z := by
  rw [isNovikovKKTau_iff, novikovSimKKFieldA_neg_eq a P hZ hPZ, ← isNovikovKKTau_iff]; exact hτ
/-- Symmetry identification $\hat{\tau}_{-a-3} = \hat{\tau}_a$: any tau function
for $\hat{V}_a$ is also a tau function for $\hat{V}_{-a-3}$. -/
theorem isNovikovSKTau_partner_symm (a : ℝ) (P τhat : ℝ → ℝ) {Z : ℝ}
    (hZ : Z ≠ 0) (hPZ : P Z ≠ 0) (hα : novikovSimAlphaFromA a ≠ 0)
    (hR : 3 * novikovSimRFromKKP a P Z ^ 2 - Z ≠ 0)
    (hPpartner : novikovSimBacklundPartnerNegSubThree a P Z ≠ 0)
    (hP1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ P Y)
    (hP2 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ (deriv P) Y)
    (hode : ∀ᶠ Y in 𝓝 Z, novikovSimKKPainleveIIIODE a P Y)
    (hτ : IsNovikovSKTau (novikovSimSKFieldA a P) τhat Z) :
    IsNovikovSKTau (novikovSimSKFieldA (-a - 3) (novikovSimBacklundPartnerNegSubThree a P))
      τhat Z := by
  rw [isNovikovSKTau_iff, novikovSimSKFieldA_partner_eq a P hZ hPZ hα hR hPpartner hP1 hP2 hode,
    ← isNovikovSKTau_iff]
  exact hτ
private theorem log_deriv2_simple_zero_nhdsWithin (τ g : ℝ → ℝ) {Z₀ : ℝ}
    (hfac : ∀ᶠ Z in 𝓝 Z₀, τ Z = (Z - Z₀) * g Z) (hg₀ : g Z₀ ≠ 0)
    (hg : ContDiffAt ℝ 2 g Z₀) :
    (∀ᶠ Z in 𝓝[≠] Z₀,
      deriv (deriv (fun Y ↦ Real.log (τ Y))) Z + 1 / (Z - Z₀) ^ 2 =
        deriv (deriv (fun Y ↦ Real.log (g Y))) Z) ∧
      ContinuousAt (deriv (deriv (fun Y ↦ Real.log (g Y)))) Z₀ := by
  have hg1 : ∀ᶠ Y in 𝓝 Z₀, DifferentiableAt ℝ g Y := by
    filter_upwards [hg.eventually (by simp)] with Y hY using diffAt_of_contDiffAt hY one_le_two
  have hg_ne : ∀ᶠ Y in 𝓝 Z₀, g Y ≠ 0 := hg.continuousAt.eventually_ne hg₀
  have hd2_cont : ContinuousAt (deriv (deriv (fun Y ↦ Real.log (g Y)))) Z₀ :=
    (((hg.log hg₀).derivWithin (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).derivWithin
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt
  refine ⟨?_, hd2_cont⟩
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hfac.eventually_nhds, hg_ne.eventually_nhds, hg1.eventually_nhds,
    hg.eventually (by simp)] with Z hZfac hZne hZdiff hZg hZZ₀
  have hd1_ev : deriv (fun Y ↦ Real.log (τ Y)) =ᶠ[𝓝 Z]
      fun W ↦ (W - Z₀)⁻¹ + deriv (fun Y ↦ Real.log (g Y)) W := by
    filter_upwards [eventually_ne_nhds hZZ₀, hZfac.eventually_nhds, hZne.eventually_nhds,
      hZdiff] with W hWW₀ hWfac hWne hWdiff
    have hlog_ev : (fun Y ↦ Real.log (τ Y)) =ᶠ[𝓝 W]
        fun Y ↦ Real.log (Y - Z₀) + Real.log (g Y) := by
      filter_upwards [eventually_ne_nhds hWW₀, hWfac, hWne] with Y hYY₀ hYf hYg
      rw [hYf, Real.log_mul (sub_ne_zero.mpr hYY₀) hYg]
    rw [hlog_ev.deriv_eq]
    have hd_sub : HasDerivAt (fun Y ↦ Real.log (Y - Z₀)) (W - Z₀)⁻¹ W := by
      simpa using ((hasDerivAt_id' W).sub_const Z₀).log (sub_ne_zero.mpr hWW₀)
    have hd_g := hWdiff.hasDerivAt.log hWne.self_of_nhds
    exact (hasDerivAt_fun_add hd_sub (hd_g.congr_deriv hd_g.deriv.symm)).deriv
  have hd2_g := diffAt_deriv_of_contDiffAt (hZg.log hZne.self_of_nhds) le_rfl
  have hd_inv : HasDerivAt (fun W ↦ (W - Z₀)⁻¹) (-1 / (Z - Z₀) ^ 2) Z := by
    simpa using hasDerivAt_fun_inv ((hasDerivAt_id' Z).sub_const Z₀) (sub_ne_zero.mpr hZZ₀)
  rw [hd1_ev.deriv_eq, (hasDerivAt_fun_add hd_inv hd2_g.hasDerivAt).deriv]; ring
/-- Movable simple zero / double pole Laurent cancellation for `IsNovikovKKTau`: if
$\tau(Z) = (Z - Z_0) g(Z)$ near $Z_0$ with $g(Z_0) \neq 0$ and $g$ $C^2$ at $Z_0$, then
$V(Z) + \tfrac{3}{4}(Z - Z_0)^{-2}$ equals $\tfrac{3}{4}(\log g)''(Z)$ on a punctured neighborhood
of $Z_0$ and has a finite limit as $Z \to Z_0$. -/
theorem isNovikovKKTau_movableSimpleZero_laurent (V τ g : ℝ → ℝ) {Z₀ : ℝ}
    (hfac : ∀ᶠ Z in 𝓝 Z₀, τ Z = (Z - Z₀) * g Z) (hg₀ : g Z₀ ≠ 0) (hg : ContDiffAt ℝ 2 g Z₀)
    (hτ : ∀ᶠ Z in 𝓝[≠] Z₀, IsNovikovKKTau V τ Z) :
    (∀ᶠ Z in 𝓝[≠] Z₀,
      V Z + 3 / (4 * (Z - Z₀) ^ 2) = 3 / 4 * deriv (deriv (fun Y ↦ Real.log (g Y))) Z) ∧
      Tendsto (fun Z ↦ V Z + 3 / (4 * (Z - Z₀) ^ 2)) (𝓝[≠] Z₀)
        (𝓝 (3 / 4 * deriv (deriv (fun Y ↦ Real.log (g Y))) Z₀)) := by
  rcases log_deriv2_simple_zero_nhdsWithin τ g hfac hg₀ hg with ⟨hev, hcont⟩
  have heq : ∀ᶠ Z in 𝓝[≠] Z₀,
      V Z + 3 / (4 * (Z - Z₀) ^ 2) = 3 / 4 * deriv (deriv (fun Y ↦ Real.log (g Y))) Z := by
    filter_upwards [hτ, hev] with Z hVZ hZ
    rw [isNovikovKKTau_iff] at hVZ
    rw [show 3 / (4 * (Z - Z₀) ^ 2) = 3 / 4 * (1 / (Z - Z₀) ^ 2) by
      rw [div_mul_eq_div_div, div_eq_mul_one_div]]
    linear_combination hVZ + 3 / 4 * hZ
  exact ⟨heq, (((hcont.const_mul (3 / 4 : ℝ)).tendsto).mono_left nhdsWithin_le_nhds).congr'
    (EventuallyEq.symm heq)⟩
/-- Movable simple zero / double pole Laurent cancellation for `IsNovikovSKTau`: if
$\hat{\tau}(Z) = (Z - Z_0) g(Z)$ near $Z_0$ with $g(Z_0) \neq 0$ and $g$ $C^2$ at $Z_0$, then
$\hat{V}(Z) + 6(Z - Z_0)^{-2}$ equals $6(\log g)''(Z)$ on a punctured neighborhood of $Z_0$ and
has a finite limit as $Z \to Z_0$. -/
theorem isNovikovSKTau_movableSimpleZero_laurent (Vhat τhat g : ℝ → ℝ) {Z₀ : ℝ}
    (hfac : ∀ᶠ Z in 𝓝 Z₀, τhat Z = (Z - Z₀) * g Z) (hg₀ : g Z₀ ≠ 0) (hg : ContDiffAt ℝ 2 g Z₀)
    (hτ : ∀ᶠ Z in 𝓝[≠] Z₀, IsNovikovSKTau Vhat τhat Z) :
    (∀ᶠ Z in 𝓝[≠] Z₀,
      Vhat Z + 6 / (Z - Z₀) ^ 2 = 6 * deriv (deriv (fun Y ↦ Real.log (g Y))) Z) ∧
      Tendsto (fun Z ↦ Vhat Z + 6 / (Z - Z₀) ^ 2) (𝓝[≠] Z₀)
        (𝓝 (6 * deriv (deriv (fun Y ↦ Real.log (g Y))) Z₀)) := by
  rcases log_deriv2_simple_zero_nhdsWithin τhat g hfac hg₀ hg with ⟨hev, hcont⟩
  have heq : ∀ᶠ Z in 𝓝[≠] Z₀,
      Vhat Z + 6 / (Z - Z₀) ^ 2 = 6 * deriv (deriv (fun Y ↦ Real.log (g Y))) Z := by
    filter_upwards [hτ, hev] with Z hVZ hZ
    rw [isNovikovSKTau_iff] at hVZ
    linear_combination hVZ + 6 * hZ
  exact ⟨heq, (((hcont.const_mul (6 : ℝ)).tendsto).mono_left nhdsWithin_le_nhds).congr'
    (EventuallyEq.symm heq)⟩
/-- Second-derivative tau identity (`\label{vpmtau}` differentiated): when $V_\varepsilon$ and
$\hat{V}$ are given by tau functions $\tau$ and $\hat{\tau}$, $v_\varepsilon'(Z) =
\frac{\mathrm{d}^2}{\mathrm{d}Z^2}\log(\hat{\tau}(Z)^2 / \tau(Z))$. -/
theorem deriv_novikovSimReducedModV_eq_log_tau_deriv2 (ε : ℝ) (Q τ τhat : ℝ → ℝ) {Z : ℝ}
    (hε : ε ^ 2 = 1) (hQpos : ∀ᶠ Y in 𝓝 Z, 0 < Q Y)
    (hQ1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ Q Y) (hQ2 : DifferentiableAt ℝ (deriv Q) Z)
    (hτZ : τ Z ≠ 0) (hτhatZ : τhat Z ≠ 0)
    (hτ1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ τ Y)
    (hτhat1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ τhat Y)
    (hτ2 : DifferentiableAt ℝ (deriv (fun Y ↦ Real.log (τ Y))) Z)
    (hτhat2 : DifferentiableAt ℝ (deriv (fun Y ↦ Real.log (τhat Y))) Z)
    (hkk : IsNovikovKKTau (novikovSimReducedKKField ε Q) τ Z)
    (hsk : IsNovikovSKTau (novikovSimReducedSKField Q) τhat Z) :
    deriv (novikovSimReducedModV ε Q) Z =
      deriv (deriv (fun Y ↦ Real.log (τhat Y ^ 2 / τ Y))) Z := by
  have hrel := novikovSimReducedKKField_eq_quarter_reducedSKField_sub ε Q Z hε hQpos hQ1 hQ2
  rw [isNovikovKKTau_iff] at hkk; rw [isNovikovSKTau_iff] at hsk
  have hτ_ev := hτ1.self_of_nhds.continuousAt.eventually_ne hτZ
  have hτhat_ev := hτhat1.self_of_nhds.continuousAt.eventually_ne hτhatZ
  have hd1 : deriv (fun Y ↦ Real.log (τhat Y ^ 2 / τ Y)) =ᶠ[𝓝 Z]
      fun W ↦ 2 * deriv (fun Y ↦ Real.log (τhat Y)) W - deriv (fun Y ↦ Real.log (τ Y)) W := by
    filter_upwards [hτ_ev.eventually_nhds, hτhat_ev.eventually_nhds, hτ1, hτhat1] with
      W hWτ hWτhat hWdτ hWdτhat
    have hlog_ev : (fun Y ↦ Real.log (τhat Y ^ 2 / τ Y)) =ᶠ[𝓝 W]
        fun Y ↦ 2 * Real.log (τhat Y) - Real.log (τ Y) := by
      filter_upwards [hWτ, hWτhat] with Y hYτ hYτhat
      rw [Real.log_div (pow_ne_zero 2 hYτhat) hYτ, Real.log_pow]; ring
    rw [hlog_ev.deriv_eq]
    have hd_hat := hWdτhat.hasDerivAt.log hWτhat.self_of_nhds
    have hd_t := hWdτ.hasDerivAt.log hWτ.self_of_nhds
    exact (hasDerivAt_fun_sub ((hd_hat.congr_deriv hd_hat.deriv.symm).const_mul 2)
      (hd_t.congr_deriv hd_t.deriv.symm)).deriv
  rw [hd1.deriv_eq, (hasDerivAt_fun_sub (hτhat2.hasDerivAt.const_mul 2) hτ2.hasDerivAt).deriv]
  linarith
/-- Parametric similarity coordinate $z(Z) = \tfrac{1}{2}\log\tau_{a+3}(Z) -
\tfrac{1}{2}\log\tau_a(Z) + c$. -/
def novikovSimCoordZFromTau (τa τa3 : ℝ → ℝ) (c Z : ℝ) : ℝ :=
  1 / 2 * Real.log (τa3 Z) - 1 / 2 * Real.log (τa Z) + c
/-- Pointwise evaluation of `novikovSimCoordZFromTau`. -/
@[simp, grind =] theorem novikovSimCoordZFromTau_def (τa τa3 : ℝ → ℝ) (c Z : ℝ) :
    novikovSimCoordZFromTau τa τa3 c Z =
      1 / 2 * Real.log (τa3 Z) - 1 / 2 * Real.log (τa Z) + c := by rfl
/-- Derivative of `novikovSimCoordZFromTau` where $\tau_a(Z) \neq 0$ and $\tau_{a+3}(Z) \neq 0$. -/
theorem hasDerivAt_novikovSimCoordZFromTau (τa τa3 : ℝ → ℝ) (c : ℝ) {Z : ℝ}
    (hτaZ : τa Z ≠ 0) (hτa3Z : τa3 Z ≠ 0)
    (hτa : DifferentiableAt ℝ τa Z) (hτa3 : DifferentiableAt ℝ τa3 Z) :
    HasDerivAt (novikovSimCoordZFromTau τa τa3 c)
      (1 / 2 * (deriv τa3 Z / τa3 Z - deriv τa Z / τa Z)) Z := by
  rw [show novikovSimCoordZFromTau τa τa3 c = _ from funext (novikovSimCoordZFromTau_def τa τa3 c)]
  refine ((hasDerivAt_fun_sub ((hτa3.hasDerivAt.log hτa3Z).const_mul (1 / 2 : ℝ))
    ((hτa.hasDerivAt.log hτaZ).const_mul (1 / 2 : ℝ))).add_const c).congr_deriv (by ring)
/-- Hodograph differential identity (`\label{vpmtau}` + `\label{zvntaus}`): when
$v_+(Z) = \frac{\mathrm{d}}{\mathrm{d}Z}\log(\hat{\tau}(Z)^2 / \tau_a(Z))$ and
$v_-(Z) = \frac{\mathrm{d}}{\mathrm{d}Z}\log(\hat{\tau}(Z)^2 / \tau_{a+3}(Z))$ (using
$\hat{\tau}_{-a-3} = \hat{\tau}_a$ and $\tau_{-a-3} = \tau_{a+3}$), the hodograph derivative
$z'(Z)$ of `novikovSimCoordZFromTau τa τa3 c` equals $Q(Z)^{-1}$. -/
theorem inv_q_eq_deriv_novikovSimCoordZFromTau (Q τa τa3 τhat : ℝ → ℝ) (c : ℝ) {Z : ℝ}
    (hτaZ : τa Z ≠ 0) (hτa3Z : τa3 Z ≠ 0) (hτhatZ : τhat Z ≠ 0)
    (hτa : DifferentiableAt ℝ τa Z) (hτa3 : DifferentiableAt ℝ τa3 Z)
    (hτhat : DifferentiableAt ℝ τhat Z)
    (hvp : novikovSimReducedModV 1 Q Z = deriv (fun Y ↦ Real.log (τhat Y ^ 2 / τa Y)) Z)
    (hvm : novikovSimReducedModV (-1) Q Z = deriv (fun Y ↦ Real.log (τhat Y ^ 2 / τa3 Y)) Z) :
    HasDerivAt (novikovSimCoordZFromTau τa τa3 c) (Q Z)⁻¹ Z ∧
      deriv (novikovSimCoordZFromTau τa τa3 c) Z = (Q Z)⁻¹ := by
  have hd_ratio : ∀ {τ : ℝ → ℝ}, τ Z ≠ 0 → DifferentiableAt ℝ τ Z →
      deriv (fun Y ↦ Real.log (τhat Y ^ 2 / τ Y)) Z =
        2 * (deriv τhat Z / τhat Z) - deriv τ Z / τ Z := by
    intro τ hτZ hτ
    have hlog_ev : (fun Y ↦ Real.log (τhat Y ^ 2 / τ Y)) =ᶠ[𝓝 Z]
        fun Y ↦ 2 * Real.log (τhat Y) - Real.log (τ Y) := by
      filter_upwards [hτ.continuousAt.eventually_ne hτZ,
        hτhat.continuousAt.eventually_ne hτhatZ] with Y hYτ hYτhat
      rw [Real.log_div (pow_ne_zero 2 hYτhat) hYτ, Real.log_pow]; ring
    rw [hlog_ev.deriv_eq]
    exact (hasDerivAt_fun_sub ((hτhat.hasDerivAt.log hτhatZ).const_mul 2)
      (hτ.hasDerivAt.log hτZ)).deriv
  have hinv := novikovSimReducedModV_sub_eq_inv_q Q Z
  rw [hvp, hvm, hd_ratio hτaZ hτa, hd_ratio hτa3Z hτa3] at hinv
  have hdz : HasDerivAt (novikovSimCoordZFromTau τa τa3 c) (Q Z)⁻¹ Z :=
    (hasDerivAt_novikovSimCoordZFromTau τa τa3 c hτaZ hτa3Z hτa hτa3).congr_deriv (by linarith)
  exact ⟨hdz, hdz.deriv⟩
/-- Direct Wronskian / second-derivative identity between `novikovSimCoordZFromTau` and $Q^{-1}$
from `IsNovikovKKTau` on $V_+$ and $V_-$. -/
theorem deriv2_novikovSimCoordZFromTau_eq_deriv_inv_q (Q τa τa3 : ℝ → ℝ) (c : ℝ) {Z : ℝ}
    (hQpos : ∀ᶠ Y in 𝓝 Z, 0 < Q Y) (hQ1 : ∀ᶠ Y in 𝓝 Z, DifferentiableAt ℝ Q Y)
    (hQ2 : DifferentiableAt ℝ (deriv Q) Z)
    (hτa1 : ∀ᶠ Y in 𝓝 Z, τa Y ≠ 0 ∧ DifferentiableAt ℝ τa Y)
    (hτa31 : ∀ᶠ Y in 𝓝 Z, τa3 Y ≠ 0 ∧ DifferentiableAt ℝ τa3 Y)
    (hτa2 : DifferentiableAt ℝ (deriv (fun Y ↦ Real.log (τa Y))) Z)
    (hτa32 : DifferentiableAt ℝ (deriv (fun Y ↦ Real.log (τa3 Y))) Z)
    (hkka : IsNovikovKKTau (novikovSimReducedKKField 1 Q) τa Z)
    (hkka3 : IsNovikovKKTau (novikovSimReducedKKField (-1) Q) τa3 Z) :
    deriv (deriv (novikovSimCoordZFromTau τa τa3 c)) Z = deriv (fun Y ↦ (Q Y)⁻¹) Z := by
  have hd_coord : deriv (novikovSimCoordZFromTau τa τa3 c) =ᶠ[𝓝 Z]
      fun Y ↦ 1 / 2 * deriv (fun W ↦ Real.log (τa3 W)) Y -
        1 / 2 * deriv (fun W ↦ Real.log (τa W)) Y := by
    filter_upwards [hτa1, hτa31] with Y ⟨hYτa, hYdτa⟩ ⟨hYτa3, hYdτa3⟩
    have hd := hasDerivAt_novikovSimCoordZFromTau τa τa3 c hYτa hYτa3 hYdτa hYdτa3
    rw [hd.deriv, (hYdτa3.hasDerivAt.log hYτa3).deriv, (hYdτa.hasDerivAt.log hYτa).deriv]; ring
  have hd2_coord : deriv (deriv (novikovSimCoordZFromTau τa τa3 c)) Z =
      1 / 2 * deriv (deriv (fun W ↦ Real.log (τa3 W))) Z -
        1 / 2 * deriv (deriv (fun W ↦ Real.log (τa W))) Z := by
    rw [hd_coord.deriv_eq]
    exact (hasDerivAt_fun_sub (hτa32.hasDerivAt.const_mul (1 / 2 : ℝ))
      (hτa2.hasDerivAt.const_mul (1 / 2 : ℝ))).deriv
  have hv_diff : ∀ ε : ℝ, DifferentiableAt ℝ (novikovSimReducedModV ε Q) Z := fun ε ↦ by
    have hfn : novikovSimReducedModV ε Q = fun Y ↦ (-deriv Q Y + 2 * ε) / (2 * Q Y) := by
      ext Y; rw [novikovSimReducedModV_def]; ring
    rw [hfn]; exact ((hQ2.neg.add_const (2 * ε)).div (hQ1.self_of_nhds.const_mul 2)
      (mul_ne_zero two_ne_zero hQpos.self_of_nhds.ne'))
  have hsub_ev : (fun Y ↦ (Q Y)⁻¹) =ᶠ[𝓝 Z]
      fun Y ↦ 1 / 2 * (novikovSimReducedModV 1 Q Y - novikovSimReducedModV (-1) Q Y) :=
    Eventually.of_forall fun Y ↦ (novikovSimReducedModV_sub_eq_inv_q Q Y).symm
  have hd_inv : deriv (fun Y ↦ (Q Y)⁻¹) Z =
      1 / 2 * (deriv (novikovSimReducedModV 1 Q) Z - deriv (novikovSimReducedModV (-1) Q) Z) := by
    rw [hsub_ev.deriv_eq]
    exact ((hasDerivAt_fun_sub (hv_diff 1).hasDerivAt (hv_diff (-1)).hasDerivAt).const_mul
      (1 / 2 : ℝ)).deriv
  have h1 := novikovSimReducedKKField_eq_quarter_reducedSKField_sub 1 Q Z (by norm_num)
    hQpos hQ1 hQ2
  have h2 := novikovSimReducedKKField_eq_quarter_reducedSKField_sub (-1) Q Z (by norm_num)
    hQpos hQ1 hQ2
  rw [isNovikovKKTau_iff] at hkka hkka3
  rw [hd2_coord, hd_inv]; linarith

/-! ### 4. Theorem 3.9: Parametric Scaling Similarity Solutions of Novikov's Equation -/
/-- Parametric scaling similarity velocity profile $U(Z) = \varepsilon R(Z) / \sqrt{Q(Z)}$ with
$Q(Z) = (Z / 3 - R(Z)^2) / \alpha$. -/
def novikovSimProfileU (α ε : ℝ) (R : ℝ → ℝ) (Z : ℝ) : ℝ :=
  ε * R Z / Real.sqrt (novikovSimQFromR α R Z)
/-- Pointwise evaluation of `novikovSimProfileU`. -/
@[simp, grind =] theorem novikovSimProfileU_def (α ε : ℝ) (R : ℝ → ℝ) (Z : ℝ) :
    novikovSimProfileU α ε R Z = ε * R Z / Real.sqrt (novikovSimQFromR α R Z) := by rfl
/-- Positive-$\alpha$ real square-root branch of `\label{UQRPV}`: when $\alpha > 0$ and
$Q(Z) = (Z / 3 - R(Z)^2) / \alpha > 0$,
$U(Z) = \varepsilon \sqrt{\alpha}\, R(Z) / \sqrt{Z / 3 - R(Z)^2}$. -/
theorem novikovSimProfileU_pos_alpha {α : ℝ} (hα : 0 < α) (ε : ℝ) (R : ℝ → ℝ) {Z : ℝ}
    (hQ : 0 < novikovSimQFromR α R Z) :
    novikovSimProfileU α ε R Z = ε * Real.sqrt α * R Z / Real.sqrt (Z / 3 - R Z ^ 2) := by
  have hsub : 0 < Z / 3 - R Z ^ 2 := by
    have h := mul_pos hQ hα; rwa [novikovSimQFromR_def, div_mul_cancel₀ _ hα.ne'] at h
  rw [novikovSimProfileU_def, novikovSimQFromR_def, Real.sqrt_div hsub.le α, div_div_eq_mul_div]
  ring
/-- Negative-$\alpha$ real square-root branch of `\label{UQRPV}`: when $\alpha < 0$ and
$Q(Z) = (Z / 3 - R(Z)^2) / \alpha > 0$,
$U(Z) = \varepsilon \sqrt{-\alpha}\, R(Z) / \sqrt{R(Z)^2 - Z / 3}$. -/
theorem novikovSimProfileU_neg_alpha {α : ℝ} (hα : α < 0) (ε : ℝ) (R : ℝ → ℝ) {Z : ℝ}
    (hQ : 0 < novikovSimQFromR α R Z) :
    novikovSimProfileU α ε R Z = ε * Real.sqrt (-α) * R Z / Real.sqrt (R Z ^ 2 - Z / 3) := by
  have hsub : 0 < R Z ^ 2 - Z / 3 := by
    have h := mul_pos hQ (neg_pos.mpr hα)
    rw [novikovSimQFromR_def, show (Z / 3 - R Z ^ 2) / α * -α = R Z ^ 2 - Z / 3 by
      field_simp [hα.ne]; ring] at h
    exact h
  rw [novikovSimProfileU_def, novikovSimQFromR_def,
    show (Z / 3 - R Z ^ 2) / α = (R Z ^ 2 - Z / 3) / (-α) by
      field_simp [hα.ne, neg_ne_zero.mpr hα.ne]; ring,
    Real.sqrt_div hsub.le (-α), div_div_eq_mul_div]
  ring
private theorem novikovSimParametric_chain_derivs {α ε : ℝ} (hα : α ≠ 0) (hε : ε ^ 2 = 1)
    (R U z_param : ℝ → ℝ) {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) (hQpos : 0 < novikovSimQFromR α R Z₀)
    (hR1 : ∀ᶠ Y in 𝓝 Z₀, DifferentiableAt ℝ R Y)
    (hR2 : ∀ᶠ Y in 𝓝 Z₀, DifferentiableAt ℝ (deriv R) Y)
    (hode : ∀ᶠ Y in 𝓝 Z₀, novikovSimSecondOrderRODE α R Y)
    (hz : ∀ᶠ Y in 𝓝 Z₀, HasDerivAt z_param (novikovSimQFromR α R Y)⁻¹ Y)
    (hU1 : ∀ᶠ Y in 𝓝 Z₀, DifferentiableAt ℝ U (z_param Y))
    (hU2 : ∀ᶠ Y in 𝓝 Z₀, DifferentiableAt ℝ (deriv U) (z_param Y))
    (hU3 : DifferentiableAt ℝ (deriv (deriv U)) (z_param Z₀))
    (hparam : ∀ᶠ Y in 𝓝 Z₀, U (z_param Y) = novikovSimProfileU α ε R Y) :
    let Q := novikovSimQFromR α R
    U (z_param Z₀) ^ 2 + α = Z₀ / (3 * Q Z₀) ∧
      novikovSimProfileM U (z_param Z₀) = ε * Q Z₀ * Real.sqrt (Q Z₀) ∧
      novikovSimThirdOrderODE α U (z_param Z₀) := by
  dsimp only
  set Q := novikovSimQFromR α R; set s := fun Y ↦ Real.sqrt (Q Y)
  have hQ1 : ∀ᶠ Y in 𝓝 Z₀, DifferentiableAt ℝ Q Y := by
    filter_upwards [hR1] with Y hY
      using ((differentiableAt_id.div_const 3).sub (hY.pow 2)).div_const α
  have hQpos_ev : ∀ᶠ Y in 𝓝 Z₀, 0 < Q Y :=
    hQ1.self_of_nhds.continuousAt.eventually (lt_mem_nhds hQpos)
  have hU'_ev : ∀ᶠ Y in 𝓝 Z₀,
      deriv U (z_param Y) = ε * (2 * Q Y * deriv R Y - R Y * deriv Q Y) / (2 * s Y) := by
    filter_upwards [hQpos_ev, hR1, hQ1, hz, hU1, hparam.eventually_nhds] with
      Y hQY hRY hQdY hzY hUY hpY
    have hs_pos : 0 < s Y := Real.sqrt_pos.mpr hQY
    have hsq : s Y ^ 2 = Q Y := Real.sq_sqrt hQY.le
    have hd_lhs := hasDerivAt_scomp hzY hUY.hasDerivAt
    have hd_rhs : HasDerivAt (novikovSimProfileU α ε R)
        ((ε * deriv R Y * s Y - ε * R Y * (deriv Q Y / (2 * s Y))) / s Y ^ 2) Y := by
      rw [show novikovSimProfileU α ε R = _ from funext (novikovSimProfileU_def α ε R)]
      exact hasDerivAt_fun_div (hRY.hasDerivAt.const_mul ε) (hQdY.hasDerivAt.sqrt hQY.ne')
        hs_pos.ne'
    have heq : deriv U (z_param Y) * (Q Y)⁻¹ =
        (ε * deriv R Y * s Y - ε * R Y * (deriv Q Y / (2 * s Y))) / s Y ^ 2 := by
      rw [← hd_lhs.deriv, EventuallyEq.deriv_eq hpY, hd_rhs.deriv]
    apply mul_right_cancel₀ (inv_ne_zero hQY.ne')
    rw [heq]; field_simp [hQY.ne', hs_pos.ne']; rw [hsq]; ring
  have hevQ' : deriv Q =ᶠ[𝓝 Z₀] fun Y ↦ (1 / 3 - 2 * R Y * deriv R Y) / α := by
    filter_upwards [hR1] with Y hY using novikovSimDeriv_qFromR α R Y hY
  have hQ2_ev : ∀ᶠ Y in 𝓝 Z₀, DifferentiableAt ℝ (deriv Q) Y := by
    filter_upwards [hR1, hR2, hevQ'.eventually_nhds] with Y hRY1 hRY2 hYev
    exact (((differentiableAt_const (1 / 3 : ℝ)).sub
      ((hRY1.const_mul 2).mul hRY2)).div_const α).congr_of_eventuallyEq hYev
  have hM_ev : (fun Y ↦ U (z_param Y) - deriv (deriv U) (z_param Y)) =ᶠ[𝓝 Z₀]
      fun Y ↦ ε * Q Y * s Y := by
    filter_upwards [eventually_ne_nhds hZ₀, hQpos_ev, hR1.eventually_nhds, hR2, hQ1, hQ2_ev, hode,
      hz, hU2, hparam, hU'_ev.eventually_nhds] with
      Y hY0 hQY hRY1_nhds hRY2 hQdY hQ2Y hodeY hzY hU2Y hpY hU'Y_ev
    have hRY1 := hRY1_nhds.self_of_nhds
    have hs_pos : 0 < s Y := Real.sqrt_pos.mpr hQY
    have hsq : s Y ^ 2 = Q Y := Real.sq_sqrt hQY.le
    set N : ℝ → ℝ := fun W ↦ 2 * Q W * deriv R W - R W * deriv Q W
    have hdN : HasDerivAt N
        (deriv Q Y * deriv R Y + 2 * Q Y * deriv (deriv R) Y - R Y * deriv (deriv Q) Y) Y := by
      refine (hasDerivAt_fun_sub
        (hasDerivAt_fun_mul (hQdY.hasDerivAt.const_mul 2) hRY2.hasDerivAt)
        (hasDerivAt_fun_mul hRY1.hasDerivAt hQ2Y.hasDerivAt)).congr_deriv (by ring)
    have hd_rhs : HasDerivAt (fun W ↦ ε * N W / (2 * s W))
        ((ε * (deriv Q Y * deriv R Y + 2 * Q Y * deriv (deriv R) Y - R Y * deriv (deriv Q) Y) *
          (2 * s Y) - ε * N Y * (2 * (deriv Q Y / (2 * s Y)))) / (2 * s Y) ^ 2) Y :=
      hasDerivAt_fun_div (hdN.const_mul ε) ((hQdY.hasDerivAt.sqrt hQY.ne').const_mul 2)
        (mul_ne_zero two_ne_zero hs_pos.ne')
    have hd_lhs := hasDerivAt_scomp hzY hU2Y.hasDerivAt
    have heq2 : deriv (deriv U) (z_param Y) * (Q Y)⁻¹ =
        ((ε * (deriv Q Y * deriv R Y + 2 * Q Y * deriv (deriv R) Y - R Y * deriv (deriv Q) Y) *
          (2 * s Y) - ε * N Y * (2 * (deriv Q Y / (2 * s Y)))) / (2 * s Y) ^ 2) := by
      rw [← hd_lhs.deriv, EventuallyEq.deriv_eq hU'Y_ev, hd_rhs.deriv]
    have hU''_eq : deriv (deriv U) (z_param Y) = ε * (R Y - Q Y ^ 2) / s Y := by
      apply mul_right_cancel₀ (inv_ne_zero hQY.ne')
      rw [heq2]; dsimp only [N]
      have hQY_eq : Q Y = -(R Y ^ 2 - 1 / 3 * Y) / α := by
        dsimp only [Q]; rw [novikovSimQFromR_def]; ring
      have hRY_Sub : R Y ^ 2 - 1 / 3 * Y ≠ 0 := fun h0 ↦ hQY.ne' (by rw [hQY_eq, h0]; ring)
      have hQR'' : Q Y * deriv (deriv R) Y =
          -(R Y * deriv R Y ^ 2 - R Y ^ 2 / Y * deriv R Y + 3 / Y * R Y ^ 4 - 2 * R Y ^ 2 +
            (1 / 12 - 3 * α ^ 2) / Y * R Y + 1 / 3 * Y) / α := by
        rw [novikovSimSecondOrderRODE_iff, novikovSimSecondOrderRRHS_def] at hodeY
        rw [hQY_eq, hodeY, div_mul_eq_mul_div, neg_mul, ← mul_assoc,
          mul_one_div_cancel hRY_Sub, one_mul]
      have hnum : 2 * Q Y * (Q Y * deriv (deriv R) Y) - R Y * Q Y * deriv (deriv Q) Y +
          1 / 2 * R Y * deriv Q Y ^ 2 = 2 * R Y - 2 * Q Y ^ 2 := by
        have hcol : 2 * Q Y * (Q Y * deriv (deriv R) Y) - R Y * Q Y * deriv (deriv Q) Y =
            (2 * Q Y + 2 * R Y ^ 2 / α) * (Q Y * deriv (deriv R) Y) +
              2 * R Y * Q Y * deriv R Y ^ 2 / α := by
          dsimp only [Q]; rw [novikovSimDeriv2_qFromR α R Y hRY1_nhds hRY2]; ring
        rw [hcol, hQR'', novikovSimDeriv_qFromR α R Y hRY1, hQY_eq]
        field_simp [hY0, hα]; ring
      have h1 : ((ε * (deriv Q Y * deriv R Y + 2 * Q Y * deriv (deriv R) Y -
            R Y * deriv (deriv Q) Y) * (2 * s Y) -
          ε * (2 * Q Y * deriv R Y - R Y * deriv Q Y) * (2 * (deriv Q Y / (2 * s Y)))) /
          (2 * s Y) ^ 2) =
          ε * (2 * Q Y * (Q Y * deriv (deriv R) Y) - R Y * Q Y * deriv (deriv Q) Y +
            1 / 2 * R Y * deriv Q Y ^ 2) / (2 * Q Y * s Y) := by
        rw [← hsq]; field_simp [hs_pos.ne']; ring
      rw [h1, hnum]; field_simp [hQY.ne', hs_pos.ne']
    rw [hpY, novikovSimProfileU_def, show Real.sqrt (novikovSimQFromR α R Y) = s Y from rfl,
      hU''_eq, ← hsq]
    field_simp [hs_pos.ne']; ring
  have hs0_pos : 0 < s Z₀ := Real.sqrt_pos.mpr hQpos
  have hsq0 : s Z₀ ^ 2 = Q Z₀ := Real.sq_sqrt hQpos.le
  have hU_sq_add : U (z_param Z₀) ^ 2 + α = Z₀ / (3 * Q Z₀) := by
    rw [hparam.self_of_nhds, novikovSimProfileU_def,
      show Real.sqrt (novikovSimQFromR α R Z₀) = s Z₀ from rfl, div_pow, mul_pow, hε, one_mul, hsq0]
    have hQ0_eq : α * Q Z₀ = Z₀ / 3 - R Z₀ ^ 2 := novikovSimFirstIntegralRel_qFromR hα R Z₀
    field_simp [hQpos.ne']; linarith
  refine ⟨hU_sq_add, by rw [novikovSimProfileM_def]; exact hM_ev.self_of_nhds, ?_⟩
  have hd_M_lhs := hasDerivAt_scomp hz.self_of_nhds
    (hasDerivAt_fun_sub hU1.self_of_nhds.hasDerivAt hU3.hasDerivAt)
  have hd_M_rhs : HasDerivAt (fun Y ↦ ε * Q Y * s Y) (3 / 2 * ε * s Z₀ * deriv Q Z₀) Z₀ := by
    refine (hasDerivAt_fun_mul (hQ1.self_of_nhds.hasDerivAt.const_mul ε)
      (hQ1.self_of_nhds.hasDerivAt.sqrt hQpos.ne')).congr_deriv ?_
    change ε * deriv Q Z₀ * s Z₀ + ε * Q Z₀ * (deriv Q Z₀ / (2 * s Z₀)) = _
    rw [← hsq0]; field_simp [hs0_pos.ne']; ring
  have hM'_eq : (deriv U (z_param Z₀) - deriv (deriv (deriv U)) (z_param Z₀)) * (Q Z₀)⁻¹ =
      3 / 2 * ε * s Z₀ * deriv Q Z₀ := by
    rw [← hd_M_lhs.deriv, hM_ev.deriv_eq, hd_M_rhs.deriv]
  have hU'''_sub : deriv (deriv (deriv U)) (z_param Z₀) - deriv U (z_param Z₀) =
      -3 / 2 * ε * Q Z₀ * s Z₀ * deriv Q Z₀ := by
    apply mul_right_cancel₀ (inv_ne_zero hQpos.ne')
    rw [show (deriv (deriv (deriv U)) (z_param Z₀) - deriv U (z_param Z₀)) * (Q Z₀)⁻¹ =
      -((deriv U (z_param Z₀) - deriv (deriv (deriv U)) (z_param Z₀)) * (Q Z₀)⁻¹) by ring, hM'_eq]
    field_simp [hQpos.ne']
  have hUU' : 3 * U (z_param Z₀) * deriv U (z_param Z₀) - 1 / 2 =
      -Z₀ * deriv Q Z₀ / (2 * Q Z₀) := by
    rw [hparam.self_of_nhds, novikovSimProfileU_def,
      show Real.sqrt (novikovSimQFromR α R Z₀) = s Z₀ from rfl, hU'_ev.self_of_nhds]
    have hQ0_rel : R Z₀ ^ 2 = Z₀ / 3 - α * Q Z₀ := by
      have h := novikovSimFirstIntegralRel_qFromR hα R Z₀; rw [novikovSimFirstIntegralRel_iff] at h
      linarith
    have hQ'0_rel : 2 * R Z₀ * deriv R Z₀ = 1 / 3 - α * deriv Q Z₀ := by
      have h2 : α * deriv Q Z₀ = 1 / 3 - 2 * R Z₀ * deriv R Z₀ := by
        dsimp only [Q]; rw [novikovSimDeriv_qFromR α R Z₀ hR1.self_of_nhds, mul_div_cancel₀ _ hα]
      linarith
    have halg : 3 * (ε * R Z₀ / s Z₀) * (ε * (2 * Q Z₀ * deriv R Z₀ - R Z₀ * deriv Q Z₀) /
        (2 * s Z₀)) - 1 / 2 =
        (3 * ε ^ 2 * (Q Z₀ * (2 * R Z₀ * deriv R Z₀) - R Z₀ ^ 2 * deriv Q Z₀)) / (2 * s Z₀ ^ 2) -
          1 / 2 := by field_simp [hs0_pos.ne']
    rw [halg, hε, hsq0, hQ0_rel, hQ'0_rel]; field_simp [hQpos.ne']; ring
  have hU''_sub : deriv (deriv U) (z_param Z₀) - U (z_param Z₀) = -(ε * Q Z₀ * s Z₀) := by
    linarith [hM_ev.self_of_nhds]
  rw [novikovSimThirdOrderODE_iff, novikovSimThirdOrderResidual_def, hU_sq_add, hU'''_sub, hUU',
    hU''_sub]
  field_simp [hQpos.ne']; ring
/-- Profile momentum and energy identities along $z = z_{\mathrm{param}}(Z)$:
$U(z(Z_0))^2 + \alpha = Z_0 / (3 Q(Z_0))$ and $M(z(Z_0)) = \varepsilon Q(Z_0)^{3/2}$. -/
theorem novikovSimParametric_profile_identities {α ε : ℝ} (hα : α ≠ 0) (hε : ε ^ 2 = 1)
    (R U z_param : ℝ → ℝ) {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) (hQpos : 0 < novikovSimQFromR α R Z₀)
    (hR1 : ∀ᶠ Y in 𝓝 Z₀, DifferentiableAt ℝ R Y)
    (hR2 : ∀ᶠ Y in 𝓝 Z₀, DifferentiableAt ℝ (deriv R) Y)
    (hode : ∀ᶠ Y in 𝓝 Z₀, novikovSimSecondOrderRODE α R Y)
    (hz : ∀ᶠ Y in 𝓝 Z₀, HasDerivAt z_param (novikovSimQFromR α R Y)⁻¹ Y)
    (hU1 : ∀ᶠ Y in 𝓝 Z₀, DifferentiableAt ℝ U (z_param Y))
    (hU2 : ∀ᶠ Y in 𝓝 Z₀, DifferentiableAt ℝ (deriv U) (z_param Y))
    (hU3 : DifferentiableAt ℝ (deriv (deriv U)) (z_param Z₀))
    (hparam : ∀ᶠ Y in 𝓝 Z₀, U (z_param Y) = novikovSimProfileU α ε R Y) :
    U (z_param Z₀) ^ 2 + α = Z₀ / (3 * novikovSimQFromR α R Z₀) ∧
      novikovSimProfileM U (z_param Z₀) =
        ε * novikovSimQFromR α R Z₀ * Real.sqrt (novikovSimQFromR α R Z₀) :=
  let h := novikovSimParametric_chain_derivs hα hε R U z_param hZ₀ hQpos hR1 hR2 hode hz hU1 hU2
    hU3 hparam
  ⟨h.1, h.2.1⟩
/-- Theorem 3.9: for any $\alpha \neq 0$, $\varepsilon^2 = 1$, and local
solution $R$ of `novikovSimSecondOrderRODE α R` near $Z_0 \neq 0$ with $Q(Z_0) > 0$, a profile $U$
parameterized along $\mathrm{d}z = Q(Z)^{-1}\,\mathrm{d}Z$ by
$U(z(Z)) = \mathrm{novikovSimProfileU}(\alpha, \varepsilon, R, Z)$ satisfies the third-order
Novikov similarity ODE `novikovSimThirdOrderODE α U (z(Z_0))`. -/
theorem novikovSimParametric_solves_thirdOrderODE {α ε : ℝ} (hα : α ≠ 0) (hε : ε ^ 2 = 1)
    (R U z_param : ℝ → ℝ) {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) (hQpos : 0 < novikovSimQFromR α R Z₀)
    (hR1 : ∀ᶠ Y in 𝓝 Z₀, DifferentiableAt ℝ R Y)
    (hR2 : ∀ᶠ Y in 𝓝 Z₀, DifferentiableAt ℝ (deriv R) Y)
    (hode : ∀ᶠ Y in 𝓝 Z₀, novikovSimSecondOrderRODE α R Y)
    (hz : ∀ᶠ Y in 𝓝 Z₀, HasDerivAt z_param (novikovSimQFromR α R Y)⁻¹ Y)
    (hU1 : ∀ᶠ Y in 𝓝 Z₀, DifferentiableAt ℝ U (z_param Y))
    (hU2 : ∀ᶠ Y in 𝓝 Z₀, DifferentiableAt ℝ (deriv U) (z_param Y))
    (hU3 : DifferentiableAt ℝ (deriv (deriv U)) (z_param Z₀))
    (hparam : ∀ᶠ Y in 𝓝 Z₀, U (z_param Y) = novikovSimProfileU α ε R Y) :
    novikovSimThirdOrderODE α U (z_param Z₀) :=
  (novikovSimParametric_chain_derivs hα hε R U z_param hZ₀ hQpos hR1 hR2 hode hz hU1 hU2 hU3
    hparam).2.2
/-- Tau-coordinate form of Theorem 3.9: when $a =
3(\alpha - 1 / 2)$, $z(Z) = \tfrac{1}{2}\log\tau_{a+3}(Z) - \tfrac{1}{2}\log\tau_a(Z) + c$, and
$v_\pm$ are given by the tau-function logarithmic derivatives, $U$ solves
`novikovSimThirdOrderODE α U` at $z(Z_0)$. -/
theorem novikovSimParametric_tau_solves_thirdOrderODE {α ε : ℝ} (hα : α ≠ 0) (hε : ε ^ 2 = 1)
    (R U τa τa3 τhat : ℝ → ℝ) (c : ℝ) {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0)
    (hQpos : 0 < novikovSimQFromR α R Z₀)
    (hR1 : ∀ᶠ Y in 𝓝 Z₀, DifferentiableAt ℝ R Y)
    (hR2 : ∀ᶠ Y in 𝓝 Z₀, DifferentiableAt ℝ (deriv R) Y)
    (hode : ∀ᶠ Y in 𝓝 Z₀, novikovSimSecondOrderRODE α R Y)
    (hτ : ∀ᶠ Y in 𝓝 Z₀, τa Y ≠ 0 ∧ τa3 Y ≠ 0 ∧ τhat Y ≠ 0 ∧
      DifferentiableAt ℝ τa Y ∧ DifferentiableAt ℝ τa3 Y ∧ DifferentiableAt ℝ τhat Y ∧
      novikovSimReducedModV 1 (novikovSimQFromR α R) Y =
        deriv (fun W ↦ Real.log (τhat W ^ 2 / τa W)) Y ∧
      novikovSimReducedModV (-1) (novikovSimQFromR α R) Y =
        deriv (fun W ↦ Real.log (τhat W ^ 2 / τa3 W)) Y)
    (hU1 : ∀ᶠ Y in 𝓝 Z₀, DifferentiableAt ℝ U (novikovSimCoordZFromTau τa τa3 c Y))
    (hU2 : ∀ᶠ Y in 𝓝 Z₀, DifferentiableAt ℝ (deriv U) (novikovSimCoordZFromTau τa τa3 c Y))
    (hU3 : DifferentiableAt ℝ (deriv (deriv U)) (novikovSimCoordZFromTau τa τa3 c Z₀))
    (hparam : ∀ᶠ Y in 𝓝 Z₀,
      U (novikovSimCoordZFromTau τa τa3 c Y) = novikovSimProfileU α ε R Y) :
    novikovSimAlphaFromA (3 * (α - 1 / 2)) = α ∧
      novikovSimThirdOrderODE α U (novikovSimCoordZFromTau τa τa3 c Z₀) := by
  have ha : novikovSimAlphaFromA (3 * (α - 1 / 2)) = α := by rw [novikovSimAlphaFromA_def]; ring
  have hz : ∀ᶠ Y in 𝓝 Z₀,
      HasDerivAt (novikovSimCoordZFromTau τa τa3 c) (novikovSimQFromR α R Y)⁻¹ Y := by
    filter_upwards [hτ] with Y ⟨h1, h2, h3, hd1, hd2, hd3, hvp, hvm⟩
    exact (inv_q_eq_deriv_novikovSimCoordZFromTau (novikovSimQFromR α R) τa τa3 τhat c
      h1 h2 h3 hd1 hd2 hd3 hvp hvm).1
  exact ⟨ha, novikovSimParametric_solves_thirdOrderODE hα hε R U
    (novikovSimCoordZFromTau τa τa3 c) hZ₀ hQpos hR1 hR2 hode hz hU1 hU2 hU3 hparam⟩
private theorem contDiffAt_infty_of_hasDerivAt_smooth {f g : ℝ → ℝ} {Z₀ : ℝ}
    (hderiv : ∀ᶠ Y in 𝓝 Z₀, HasDerivAt f (g Y) Y) (hg : ContDiffAt ℝ ∞ g Z₀) :
    ContDiffAt ℝ ∞ f Z₀ := by
  rw [contDiffAt_infty]; intro n
  have hsucc : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) f Z₀ := by
    rw [contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun Y ↦ ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ) (g Y),
      ⟨{Y | HasDerivAt f (g Y) Y}, hderiv, fun Y hY ↦ hY.hasFDerivAt⟩, ?_⟩
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).contDiff.contDiffAt).comp Z₀
      (hg.of_le (by simp))
  exact hsucc.of_le le_self_add
/-- Smooth local-inverse corollary of Theorem 3.9: given a local $C^\infty$ solution $R$ of
`novikovSimSecondOrderRODE α R` near $Z_0 \neq 0$ with $\alpha \neq 0$, $\varepsilon^2 = 1$, and
$Q(Z_0) > 0$, along any hodograph map $z_{\mathrm{param}}$ with
$z_{\mathrm{param}}'(Y) = Q(Y)^{-1}$ near $Z_0$, local coordinate inversion
(`ContDiffAt.to_localInverse`) constructs a genuine $C^\infty$ profile $U : \mathbb{R} \to
\mathbb{R}$ near $z_0 = z_{\mathrm{param}}(Z_0)$ solving `novikovSimThirdOrderODE α U` and
Novikov's PDE in both momentum and expanded forms. -/
theorem novikovSimParametric_localInverse_solves_novikov {α ε : ℝ} (hα : α ≠ 0) (hε : ε ^ 2 = 1)
    (R z_param : ℝ → ℝ) {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) (hR_smooth : ContDiffAt ℝ ∞ R Z₀)
    (hQpos : 0 < novikovSimQFromR α R Z₀)
    (hode : ∀ᶠ Y in 𝓝 Z₀, novikovSimSecondOrderRODE α R Y)
    (hz : ∀ᶠ Y in 𝓝 Z₀, HasDerivAt z_param (novikovSimQFromR α R Y)⁻¹ Y) :
    ∃ (U : ℝ → ℝ) (V : Set ℝ),
      V ∈ 𝓝 (z_param Z₀) ∧
      ContDiffAt ℝ ∞ U (z_param Z₀) ∧
      (∀ᶠ Z in 𝓝 Z₀, U (z_param Z) = novikovSimProfileU α ε R Z) ∧
      (∀ z ∈ V, novikovSimThirdOrderODE α U z) ∧
      (∀ x t : ℝ, 0 < t → novikovSimCoord α x t ∈ V →
        novikovMomentumResidual (novikovSimAnsatz α U) x t = 0 ∧
          novikovExpandedResidual (novikovSimAnsatz α U) x t = 0) := by
  set Q := novikovSimQFromR α R
  have hQ_smooth : ContDiffAt ℝ ∞ Q Z₀ := by
    rw [show Q = _ from funext (novikovSimQFromR_def α R)]
    exact ((contDiffAt_id.div_const 3).sub (hR_smooth.pow 2)).div_const α
  have hz_smooth : ContDiffAt ℝ ∞ z_param Z₀ :=
    contDiffAt_infty_of_hasDerivAt_smooth hz (hQ_smooth.inv hQpos.ne')
  set f' : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (Q Z₀)⁻¹ (inv_ne_zero hQpos.ne'))
  have hf' : HasFDerivAt z_param (f' : ℝ →L[ℝ] ℝ) Z₀ := by
    refine hz.self_of_nhds.hasFDerivAt.congr_fderiv ?_
    ext; simp [f', ContinuousLinearEquiv.unitsEquivAut_apply]
  have hn0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set z_inv := hz_smooth.localInverse hf' hn0
  have hz_inv_smooth : ContDiffAt ℝ ∞ z_inv (z_param Z₀) := hz_smooth.to_localInverse hf' hn0
  have hz_inv_at : z_inv (z_param Z₀) = Z₀ := hz_smooth.localInverse_apply_image hf' hn0
  have hstrict := hz_smooth.hasStrictFDerivAt hf' hn0
  have hU_prof_smooth : ContDiffAt ℝ ∞ (novikovSimProfileU α ε R) Z₀ := by
    rw [show novikovSimProfileU α ε R = _ from funext (novikovSimProfileU_def α ε R)]
    exact (contDiffAt_const.mul hR_smooth).div (hQ_smooth.sqrt hQpos.ne')
      (Real.sqrt_pos.mpr hQpos).ne'
  set U : ℝ → ℝ := fun z ↦ novikovSimProfileU α ε R (z_inv z)
  have hU_smooth : ContDiffAt ℝ ∞ U (z_param Z₀) :=
    (hz_inv_at ▸ hU_prof_smooth).comp (z_param Z₀) hz_inv_smooth
  have hparam : ∀ᶠ Z in 𝓝 Z₀, U (z_param Z) = novikovSimProfileU α ε R Z := by
    filter_upwards [hstrict.eventually_left_inverse] with Z hZ
      using congrArg (novikovSimProfileU α ε R) hZ
  have hU3_nhds : ∀ᶠ z in 𝓝 (z_param Z₀), ContDiffAt ℝ 3 U z :=
    (hU_smooth.of_le (by simp : (3 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  have hU_ev_z : ∀ᶠ z in 𝓝 (z_param Z₀),
      DifferentiableAt ℝ U z ∧ DifferentiableAt ℝ (deriv U) z ∧
        DifferentiableAt ℝ (deriv (deriv U)) z := by
    filter_upwards [hU3_nhds] with z hz_sm
    exact ⟨diffAt_of_contDiffAt hz_sm (by norm_num),
      diffAt_deriv_of_contDiffAt hz_sm (by norm_num),
      diffAt_deriv2_of_contDiffAt hz_sm (by norm_num)⟩
  have hR_ev : ∀ᶠ Y in 𝓝 Z₀, DifferentiableAt ℝ R Y ∧ DifferentiableAt ℝ (deriv R) Y := by
    filter_upwards [(hR_smooth.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)]
      with Y hY_sm
    exact ⟨diffAt_of_contDiffAt hY_sm (by norm_num),
      diffAt_deriv_of_contDiffAt hY_sm (by norm_num)⟩
  have hU_ev_Z := hz.self_of_nhds.continuousAt.eventually hU_ev_z
  have hode_Z : ∀ᶠ Y in 𝓝 Z₀, novikovSimThirdOrderODE α U (z_param Y) := by
    filter_upwards [eventually_ne_nhds hZ₀, hQ_smooth.continuousAt.eventually (lt_mem_nhds hQpos),
      hR_ev.eventually_nhds, hode.eventually_nhds, hz.eventually_nhds, hU_ev_Z.eventually_nhds,
      hparam.eventually_nhds] with Y hY0 hQY hRY hodeY hzY hUY hpY
    exact novikovSimParametric_solves_thirdOrderODE hα hε R U z_param hY0 hQY
      (hRY.mono fun _ h ↦ h.1) (hRY.mono fun _ h ↦ h.2) hodeY hzY
      (hUY.mono fun _ h ↦ h.1) (hUY.mono fun _ h ↦ h.2.1) hUY.self_of_nhds.2.2 hpY
  have hode_z : ∀ᶠ z in 𝓝 (z_param Z₀), novikovSimThirdOrderODE α U z := by
    rw [← hstrict.map_nhds_eq_of_equiv]; exact hode_Z
  set S : Set ℝ := {z | ContDiffAt ℝ 3 U z ∧ novikovSimThirdOrderODE α U z}
  have hV_nhds : interior S ∈ 𝓝 (z_param Z₀) := interior_mem_nhds.mpr (hU3_nhds.and hode_z)
  refine ⟨U, interior S, hV_nhds, hU_smooth, hparam, fun z hzV ↦ (interior_subset hzV).2,
    fun x t ht hmem ↦ ?_⟩
  have hS_xt : ∀ᶠ z in 𝓝 (novikovSimCoord α x t),
      ContDiffAt ℝ 3 U z ∧ novikovSimThirdOrderODE α U z :=
    mem_of_superset (isOpen_interior.mem_nhds hmem) interior_subset
  exact novikovSimAnsatz_solves_novikovPDE α U x ht
    (hS_xt.mono fun _ h ↦ diffAt_of_contDiffAt h.1 (by norm_num))
    (hS_xt.mono fun _ h ↦ diffAt_deriv_of_contDiffAt h.1 (by norm_num))
    (diffAt_deriv2_of_contDiffAt hS_xt.self_of_nhds.1 (by norm_num)) hS_xt.self_of_nhds.2
private def witnessP0 (Z : ℝ) : ℝ := (Z / 3) ^ (1 / 4 : ℝ)
private def witnessR0 (Z : ℝ) : ℝ := (Z / 3) ^ (1 / 2 : ℝ) - 1 / 4 * (Z / 3) ^ (-1 / 4 : ℝ)
private def witnessZParam (Z : ℝ) : ℝ :=
  novikovSimEtaCoord Z + 1 / 2 * Real.log (2 * novikovSimEtaCoord Z - 1)
private theorem witnessP0_solves_and_rFromKKP {Z : ℝ} (hZ : 0 < Z) :
    ContDiffAt ℝ ∞ witnessP0 Z ∧ novikovSimKKPainleveIIIODE 0 witnessP0 Z ∧
      novikovSimRFromKKP 0 witnessP0 Z = witnessR0 Z := by
  have hZ3 : 0 < Z / 3 := by positivity
  have hsm : ContDiffAt ℝ ∞ witnessP0 Z := (contDiffAt_id.div_const 3).rpow_const_of_ne hZ3.ne'
  have hd1_fn : ∀ {Y : ℝ}, 0 < Y → HasDerivAt witnessP0 (1 / 12 * (Y / 3) ^ (-3 / 4 : ℝ)) Y :=
    fun {Y} hY ↦ ((((hasDerivAt_id' Y).div_const 3).rpow_const (p := (1 / 4 : ℝ))
      (Or.inl (by positivity))).congr_deriv (by rw [show (1 / 4 - 1 : ℝ) = -3 / 4 by ring]; ring))
  have hd1_ev : deriv witnessP0 =ᶠ[𝓝 Z] fun Y ↦ 1 / 12 * (Y / 3) ^ (-3 / 4 : ℝ) := by
    filter_upwards [eventually_gt_nhds hZ] with Y hY using (hd1_fn hY).deriv
  have hd2 : deriv (deriv witnessP0) Z = -1 / 48 * (Z / 3) ^ (-7 / 4 : ℝ) := by
    rw [hd1_ev.deriv_eq]
    exact (((((hasDerivAt_id' Z).div_const 3).rpow_const (p := (-3 / 4 : ℝ))
      (Or.inl hZ3.ne')).const_mul (1 / 12 : ℝ)).congr_deriv
      (by rw [show (-3 / 4 - 1 : ℝ) = -7 / 4 by ring]; ring)).deriv
  rcases novikovSimEtaCoord_quarter_powers hZ with ⟨hq_pos, hZ_eq, _, hqm1, hqm3⟩
  set q := (Z / 3) ^ (1 / 4 : ℝ)
  have hq2 : (Z / 3) ^ (1 / 2 : ℝ) = q ^ 2 := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZ3.le,
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num]
  have hqm7 : (Z / 3) ^ (-7 / 4 : ℝ) = (q ^ 7)⁻¹ := by
    dsimp only [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZ3.le,
      show (1 / 4 : ℝ) * (7 : ℕ) = 7 / 4 by norm_num,
      show (-7 / 4 : ℝ) = -(7 / 4 : ℝ) by ring, Real.rpow_neg hZ3.le]
  refine ⟨hsm, ?_, ?_⟩
  · rw [novikovSimKKPainleveIIIODE_iff, hd2, (hd1_fn hZ).deriv, hqm3, hqm7,
      show witnessP0 Z = q from rfl, hZ_eq]
    field_simp [hq_pos.ne']; ring
  · rw [novikovSimRFromKKP_def, (hd1_fn hZ).deriv, hqm3, show witnessP0 Z = q from rfl,
      witnessR0, hq2, hqm1, hZ_eq]
    field_simp [hq_pos.ne']; ring
/-- Concrete smooth intended-domain non-vacuity witness for Theorem 3.9: at $\alpha = 1 / 2$ and
$Z_0 = 3$, the algebraic seed $R_0(Z) = (Z / 3)^{1/2} - \tfrac{1}{4}(Z / 3)^{-1/4}$ satisfies
`novikovSimSecondOrderRODE (1 / 2) R_0` near $3$ with $R_0(3) = 3 / 4$ and $Q_0(3) = 7 / 8 > 0$,
and produces a genuine $C^\infty$, non-constant profile $U$ at $z_0 = 4 + \tfrac{1}{2}\log 7$
solving `novikovSimThirdOrderODE (1 / 2) U` near $z_0$ and Novikov's PDE on an open spacetime
neighborhood of $(z_0, 1)$. -/
theorem novikovSimParametric_smooth_witness_exists :
    ∃ (R z_param U : ℝ → ℝ) (z₀ : ℝ),
      R 3 = 3 / 4 ∧ novikovSimQFromR (1 / 2) R 3 = 7 / 8 ∧ z_param 3 = z₀ ∧
      ContDiffAt ℝ ∞ R 3 ∧ (∀ᶠ Z in 𝓝 (3 : ℝ), novikovSimSecondOrderRODE (1 / 2) R Z) ∧
      (∀ᶠ Z in 𝓝 (3 : ℝ), HasDerivAt z_param (novikovSimQFromR (1 / 2) R Z)⁻¹ Z) ∧
      ContDiffAt ℝ ∞ U z₀ ∧ U z₀ ≠ 0 ∧ novikovSimProfileM U z₀ ≠ 0 ∧
      (∀ᶠ Z in 𝓝 (3 : ℝ), U (z_param Z) = novikovSimProfileU (1 / 2) 1 R Z) ∧
      (∀ᶠ z in 𝓝 z₀, novikovSimThirdOrderODE (1 / 2) U z) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (z₀, (1 : ℝ)),
        0 < p.2 ∧
          novikovMomentumResidual (novikovSimAnsatz (1 / 2) U) p.1 p.2 = 0 ∧
          novikovExpandedResidual (novikovSimAnsatz (1 / 2) U) p.1 p.2 = 0) := by
  have hR3 : witnessR0 3 = 3 / 4 := by
    rw [witnessR0, div_self (by norm_num), Real.one_rpow, Real.one_rpow]; norm_num
  have hQ3 : novikovSimQFromR (1 / 2) witnessR0 3 = 7 / 8 := by
    rw [novikovSimQFromR_def, hR3]; norm_num
  have hR_sm : ContDiffAt ℝ ∞ witnessR0 3 := by
    change ContDiffAt ℝ ∞ (fun Z : ℝ ↦ (Z / 3) ^ (1 / 2 : ℝ) - 1 / 4 * (Z / 3) ^ (-1 / 4 : ℝ)) 3
    exact ((contDiffAt_id.div_const 3).rpow_const_of_ne (by norm_num)).sub
      (contDiffAt_const.mul ((contDiffAt_id.div_const 3).rpow_const_of_ne (by norm_num)))
  have hP0_ev : ∀ᶠ Y in 𝓝 (3 : ℝ),
      0 < Y ∧ DifferentiableAt ℝ witnessP0 Y ∧ DifferentiableAt ℝ (deriv witnessP0) Y ∧
        novikovSimKKPainleveIIIODE 0 witnessP0 Y ∧
        novikovSimRFromKKP 0 witnessP0 Y = witnessR0 Y := by
    filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 3)] with Y hY
    rcases witnessP0_solves_and_rFromKKP hY with ⟨hsmY, hodeY, hRY⟩
    exact ⟨hY, diffAt_of_contDiffAt hsmY (by simp), diffAt_deriv_of_contDiffAt hsmY (by simp),
      hodeY, hRY⟩
  have h3R_ne : ∀ᶠ Y in 𝓝 (3 : ℝ), 3 * novikovSimRFromKKP 0 witnessP0 Y ^ 2 - Y ≠ 0 := by
    have h3_at : 3 * witnessR0 3 ^ 2 - 3 ≠ 0 := by rw [hR3]; norm_num
    filter_upwards [hP0_ev, (((hR_sm.continuousAt.pow 2).const_mul 3).sub
      continuousAt_id).eventually_ne h3_at] with Y hY hne
    rwa [hY.2.2.2.2]
  have hR_ode : ∀ᶠ Z in 𝓝 (3 : ℝ), novikovSimSecondOrderRODE (1 / 2) witnessR0 Z := by
    filter_upwards [hP0_ev.eventually_nhds, h3R_ne] with Z hZev hZ3R
    have hZ0 := hZev.self_of_nhds
    have hode_r := novikovSimRFromKKP_solves_secondOrderRODE 0 (1 / 2) witnessP0
      (Or.inl (by norm_num)) hZ0.1.ne' (Real.rpow_pos_of_pos (by linarith [hZ0.1]) _).ne' hZ3R
      (hZev.mono fun _ h ↦ h.2.1) (hZev.mono fun _ h ↦ h.2.2.1) (hZev.mono fun _ h ↦ h.2.2.2.1)
    have heq_ev : novikovSimRFromKKP 0 witnessP0 =ᶠ[𝓝 Z] witnessR0 :=
      hZev.mono fun _ h ↦ h.2.2.2.2
    rw [novikovSimSecondOrderRODE_iff, novikovSimSecondOrderRRHS_def, ← heq_ev.deriv.deriv_eq,
      ← heq_ev.deriv_eq, ← heq_ev.self_of_nhds, ← novikovSimSecondOrderRRHS_def,
      ← novikovSimSecondOrderRODE_iff]
    exact hode_r
  have hη3 : novikovSimEtaCoord 3 = 4 := by
    rw [novikovSimEtaCoord_def, div_self (by norm_num), Real.one_rpow]; norm_num
  have hη_gt : ∀ᶠ Z in 𝓝 (3 : ℝ), 0 < Z ∧ 1 / 2 < novikovSimEtaCoord Z := by
    have hcont : ContinuousAt novikovSimEtaCoord 3 :=
      (hasDerivAt_novikovSimEtaCoord (by norm_num : (0 : ℝ) < 3)).continuousAt
    exact (eventually_gt_nhds (by norm_num : (0 : ℝ) < 3)).and
      (hcont.eventually (lt_mem_nhds (by rw [hη3]; norm_num)))
  have hz_deriv : ∀ᶠ Z in 𝓝 (3 : ℝ),
      HasDerivAt witnessZParam (novikovSimQFromR (1 / 2) witnessR0 Z)⁻¹ Z := by
    filter_upwards [hη_gt] with Z ⟨hZpos, hηpos⟩
    have h2η : 2 * novikovSimEtaCoord Z - 1 ≠ 0 := by linarith
    have hd_eta := hasDerivAt_novikovSimEtaCoord hZpos
    have hd_log : HasDerivAt (fun Y ↦ 1 / 2 * Real.log (2 * novikovSimEtaCoord Y - 1))
        (1 / (2 * novikovSimEtaCoord Z - 1) * (Z / 3) ^ (-1 / 4 : ℝ)) Z := by
      refine ((((hd_eta.const_mul 2).sub_const 1).log h2η).const_mul
        (1 / 2 : ℝ)).congr_deriv (by field_simp [h2η])
    change HasDerivAt (fun Y ↦ novikovSimEtaCoord Y +
      1 / 2 * Real.log (2 * novikovSimEtaCoord Y - 1)) _ Z
    refine (hasDerivAt_fun_add hd_eta hd_log).congr_deriv ?_
    rcases novikovSimEtaCoord_quarter_powers hZpos with ⟨hq_pos, hZ_eq, hη_eq, hqm1, _⟩
    set q := (Z / 3) ^ (1 / 4 : ℝ)
    have hq2 : (Z / 3) ^ (1 / 2 : ℝ) = q ^ 2 := by
      dsimp only [q]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num]
    have h8q : 8 * q ^ 3 - 1 ≠ 0 := by rw [hη_eq] at h2η; linarith
    rw [novikovSimQFromR_def, witnessR0, hq2, hqm1, hη_eq, hZ_eq,
      show 2 * (4 * q ^ 3) - 1 = 8 * q ^ 3 - 1 by ring]
    have hq_lhs : q⁻¹ + 1 / (8 * q ^ 3 - 1) * q⁻¹ = 8 * q ^ 2 / (8 * q ^ 3 - 1) := by
      rw [eq_div_iff h8q, show (q⁻¹ + 1 / (8 * q ^ 3 - 1) * q⁻¹) * (8 * q ^ 3 - 1) =
        q⁻¹ * (8 * q ^ 3 - 1 + (8 * q ^ 3 - 1) * (1 / (8 * q ^ 3 - 1))) by ring,
        mul_one_div_cancel h8q, sub_add_cancel,
        show q⁻¹ * (8 * q ^ 3) = 8 * q ^ 2 * (q * q⁻¹) by ring,
        mul_inv_cancel₀ hq_pos.ne', mul_one]
    have hq_rhs : ((3 * q ^ 4 / 3 - (q ^ 2 - 1 / 4 * q⁻¹) ^ 2) / (1 / 2))⁻¹ =
        8 * q ^ 2 / (8 * q ^ 3 - 1) := by
      rw [show (3 * q ^ 4 / 3 - (q ^ 2 - 1 / 4 * q⁻¹) ^ 2) / (1 / 2) =
        (8 * q ^ 3 - 1) / (8 * q ^ 2) by field_simp [hq_pos.ne']; ring, inv_div]
    rw [hq_lhs, hq_rhs]
  rcases novikovSimParametric_localInverse_solves_novikov (α := (1 / 2 : ℝ)) (ε := 1)
    (by norm_num) (by norm_num) witnessR0 witnessZParam (by norm_num) hR_sm
    (by rw [hQ3]; norm_num) hR_ode hz_deriv with
    ⟨U, V, hV_nhds, hU_sm, hparam, hode_V, hpde⟩
  set z₀ := witnessZParam 3
  have hUz0 : U z₀ ≠ 0 := by
    rw [hparam.self_of_nhds, novikovSimProfileU_def, hR3, hQ3]
    exact div_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hMz0 : novikovSimProfileM U z₀ ≠ 0 := by
    have hU3_ev : ∀ᶠ z in 𝓝 z₀,
        DifferentiableAt ℝ U z ∧ DifferentiableAt ℝ (deriv U) z ∧
          DifferentiableAt ℝ (deriv (deriv U)) z := by
      filter_upwards [(hU_sm.of_le (by simp : (3 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)]
        with z hz_sm
      exact ⟨diffAt_of_contDiffAt hz_sm (by norm_num),
        diffAt_deriv_of_contDiffAt hz_sm (by norm_num),
        diffAt_deriv2_of_contDiffAt hz_sm (by norm_num)⟩
    have hU_Z := hz_deriv.self_of_nhds.continuousAt.eventually hU3_ev
    have hR_Z : ∀ᶠ Y in 𝓝 (3 : ℝ), DifferentiableAt ℝ witnessR0 Y ∧
        DifferentiableAt ℝ (deriv witnessR0) Y := by
      filter_upwards [(hR_sm.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)]
        with Y hY_sm
      exact ⟨diffAt_of_contDiffAt hY_sm (by norm_num),
        diffAt_deriv_of_contDiffAt hY_sm (by norm_num)⟩
    have hm := (novikovSimParametric_profile_identities (α := (1 / 2 : ℝ)) (ε := 1)
      (by norm_num) (by norm_num) witnessR0 U witnessZParam (by norm_num)
      (by rw [hQ3]; norm_num) (hR_Z.mono fun _ h ↦ h.1) (hR_Z.mono fun _ h ↦ h.2) hR_ode
      hz_deriv (hU_Z.mono fun _ h ↦ h.1) (hU_Z.mono fun _ h ↦ h.2.1) hU_Z.self_of_nhds.2.2
      hparam).2
    rw [hm, hQ3]; positivity
  have hcoord_at : novikovSimCoord (1 / 2) z₀ 1 = z₀ := by simp [novikovSimCoord_def]
  have hcoord_cont : ContinuousAt (fun p : ℝ × ℝ ↦ novikovSimCoord (1 / 2) p.1 p.2)
      (z₀, (1 : ℝ)) := by
    change ContinuousAt (fun p : ℝ × ℝ ↦ p.1 + (1 / 2 : ℝ) * Real.log p.2) (z₀, (1 : ℝ))
    exact continuousAt_fst.add (continuousAt_const.mul (continuousAt_snd.log one_ne_zero))
  have hpde_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (z₀, (1 : ℝ)),
      0 < p.2 ∧
        novikovMomentumResidual (novikovSimAnsatz (1 / 2) U) p.1 p.2 = 0 ∧
        novikovExpandedResidual (novikovSimAnsatz (1 / 2) U) p.1 p.2 = 0 := by
    have hV_coord : V ∈ 𝓝 (novikovSimCoord (1 / 2) z₀ 1) := by rwa [hcoord_at]
    filter_upwards [continuousAt_snd.eventually (lt_mem_nhds zero_lt_one),
      hcoord_cont.eventually hV_coord] with p hp_pos hp_V
    exact ⟨hp_pos, hpde p.1 p.2 hp_pos hp_V⟩
  exact ⟨witnessR0, witnessZParam, U, z₀, hR3, hQ3, rfl, hR_sm, hR_ode, hz_deriv, hU_sm, hUz0,
    hMz0, hparam, mem_of_superset hV_nhds hode_V, hpde_ev⟩

end Papers.arxiv_2205_14767
end
