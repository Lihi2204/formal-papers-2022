module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Nikolay D. Dimitrov, and
   Jagan Mohan Jonnalagadda, "Green's Functions and Existence of Solutions of Nonlinear Fractional
   Implicit Difference Equations with Dirichlet Boundary Conditions", arXiv:2212.08851 (v1),
   https://arxiv.org/abs/2212.08851. Original paper copyright (c) 2022 Alberto Cabada, Nikolay D.
   Dimitrov, and Jagan Mohan Jonnalagadda, licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.DiscreteFractional.DeltaLaplace
public import PaperLib.Analysis.DiscreteFractional.DeltaMittagLeffler
public import PaperLib.Analysis.FixedPoint.GranasDugundji
public import PaperLib.Analysis.FixedPoint.KrasnoselskiiZabreiko

/-!
# Section 1 and Section 3 Preliminary Definitions, Lemmas, and Fixed-Point Theorems

This module provides 1-to-1 recalls inside `namespace Papers.arxiv_2212_08851` of the compiled
Section 1 discrete fractional calculus preliminaries (Definitions 1, 2, 7; Lemmas 3--6; Remark 8)
and the Section 3 fixed-point theorems (Theorem `\ref{KZ}` and Theorem `\ref{LS}`) of Cabada,
Dimitrov, and Jonnalagadda (`arXiv:2212.08851v1`, `main.tex`),
instantiated directly from the canonical `PaperLib` carriers and zero-`sorry` theorems under
standard Lean axioms.

## Main declarations

* `fallingFactorial`, `fractionalSum`, `fractionalDiff`: Definitions 1 and 2 (`main.tex:213--234`).
* `fwdDiff_fallingFactorial`: Lemma 3 (`main.tex:236--241`, Goodrich Lemma 2.3).
* `discreteLaplace_fallingFactorial`: Lemma 4 (`\eqref{lemma2.1_4}`, `main.tex:243--249`).
* `discreteLaplace_fractionalDiff`: repaired Lemma 5 (`\eqref{2.2_4}`, `main.tex:251--259`).
* `discreteConvolution`, `discreteLaplace_convolution`: Lemma 6 (`\eqref{lemma2.4_4}`,
  `\eqref{eq2.4_4}`, `main.tex:261--274`).
* `deltaMittagLeffler`, `deltaMittagLeffler_at_neg_one`, `deltaMittagLeffler_at_zero`,
  `deltaMittagLeffler_at_one`: Definition 7 and its evaluations at `-1`, `0`, `1`
  (`main.tex:276--297`).
* `summable_deltaMittagLeffler`, `not_summable_deltaMittagLeffler_of_one_lt_abs`: Remark 8
  (`\ref{r-convergence}`, `main.tex:298--302`).
* `krasnoselskiiZabreiko_fixedPoint`: Theorem `\ref{KZ}` (`main.tex:458--460`).
* `leraySchauder_nonlinearAlternative`: Theorem `\ref{LS}` (`main.tex:531--537`).

## Source correspondence

* `main.tex` (`arXiv:2212.08851v1`):
  - Section 1 (`main.tex:213--302`): Definitions 1, 2, 7; Lemmas 3--6; Remark 8.
  - Section 3 (`main.tex:458--460`, `main.tex:531--537`): Theorems `\ref{KZ}` and `\ref{LS}`.

## Formalization notes

* Lemma 5 (`\eqref{2.2_4}`, `main.tex:257`) prints the initial-condition operator with exponent
  `-(\mu - m)` instead of `-(m - \mu)`; `discreteLaplace_fractionalDiff` states the repaired
  formula (witnessed in `Laplace.lean` by `not_discreteLaplace_deltaRLDiff_neg_order`).
-/

public section

namespace Papers.arxiv_2212_08851

open DiscreteFractional FixedPoint Filter Set Topology

section DiscreteFractionalPrelims

/-- Definition 1 (`main.tex:213--219`): falling factorial power `t^{(υ)}`. -/
noncomputable abbrev fallingFactorial (t υ : ℝ) : ℝ :=
  Real.fallingPow t υ

/-- Definition 2 (`main.tex:221--228`): `υ`-th delta fractional sum `Δ^{-υ} f(t; a)`. -/
noncomputable abbrev fractionalSum (a υ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  DiscreteFractional.deltaFracSum a υ f t

/-- Definition 2 (`main.tex:230--234`): `υ`-th delta Riemann--Liouville fractional difference
`Δ^υ_a f(t)`. -/
noncomputable abbrev fractionalDiff (a υ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  DiscreteFractional.deltaRLDiff a υ f t

/-- Lemma 3 (`main.tex:236--241`, Goodrich Lemma 2.3): forward difference `Δ t^{(υ)} = υ t^{(υ-1)}`
whenever `t + 1` is not a pole of `Real.Gamma`. -/
theorem fwdDiff_fallingFactorial {t : ℝ} (ht : Real.Gamma (t + 1) ≠ 0) (υ : ℝ) :
    fwdDiff (1 : ℝ) (fun x ↦ fallingFactorial x υ) t = υ * fallingFactorial t (υ - 1) :=
  Real.fwdDiff_fallingPow ht υ

/-- Lemma 4 (`main.tex:243--249`, `\eqref{lemma2.1_4}`): discrete Laplace transform
`R_{υ - 1}(t^{(υ - 1)})(s) = Γ(υ) / s^υ` for `0 < s` and `Γ(υ) ≠ 0`. -/
theorem discreteLaplace_fallingFactorial {υ s : ℝ} (hs : 0 < s) (hυ : Real.Gamma υ ≠ 0) :
    DiscreteFractional.discreteLaplace (υ - 1) (fun t ↦ fallingFactorial t (υ - 1)) s =
      Real.Gamma υ / s ^ υ :=
  DiscreteFractional.discreteLaplace_fallingPow hs hυ

/-- Lemma 5 (`main.tex:251--259`, repaired `\eqref{2.2_4}`): discrete Laplace transform of the
order-`μ` Riemann--Liouville fractional difference for `0 < m` and `m - 1 < μ < m`. -/
theorem discreteLaplace_fractionalDiff {μ s : ℝ} {m : ℕ} (hm : 0 < m)
    (hlo : (m : ℝ) - 1 < μ) (hhi : μ < (m : ℝ)) (hs : 0 < s) {f : ℝ → ℝ}
    (hf : Summable (fun k : ℕ ↦ ‖(1 / (s + 1)) ^ (μ - m + k + 1) * f (μ - m + k)‖)) :
    DiscreteFractional.discreteLaplace 0 (fractionalDiff (μ - m) μ f) s =
      s ^ μ * DiscreteFractional.discreteLaplace (μ - m) f s -
        ∑ k ∈ Finset.range m,
          s ^ (m - 1 - k) * (fwdDiff (1 : ℝ))^[k] (fractionalSum (μ - m) (m - μ) f) 0 :=
  DiscreteFractional.discreteLaplace_deltaRLDiff hm hlo hhi hs hf

/-- Equation `\eqref{eq2.4_4}` (`main.tex:270--274`): discrete convolution product `*_{t₀}` on
`ℕ_{t₀}`. -/
noncomputable abbrev discreteConvolution (t₀ : ℝ) (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  DiscreteFractional.rayConv t₀ f g t

/-- Lemma 6 (`main.tex:261--268`, `\eqref{lemma2.4_4}`): discrete Laplace convolution theorem
`R_{υ - 2}(f *_{υ - 2} g)(s) = (s + 1)^{υ - 1} R_{υ - 2}(f)(s) R_{υ - 2}(g)(s)`. -/
theorem discreteLaplace_convolution {υ s : ℝ} (hs : 0 < s + 1) {f g : ℝ → ℝ}
    (hf : Summable (fun k : ℕ ↦
      ‖(1 / (s + 1)) ^ ((υ - 2) + (k : ℝ) + 1) * f ((υ - 2) + (k : ℝ))‖))
    (hg : Summable (fun k : ℕ ↦
      ‖(1 / (s + 1)) ^ ((υ - 2) + (k : ℝ) + 1) * g ((υ - 2) + (k : ℝ))‖)) :
    DiscreteFractional.discreteLaplace (υ - 2) (discreteConvolution (υ - 2) f g) s =
      (s + 1) ^ (υ - 1) * DiscreteFractional.discreteLaplace (υ - 2) f s *
        DiscreteFractional.discreteLaplace (υ - 2) g s := by
  simpa only [show (υ - 2) + 1 = υ - 1 by ring] using
    DiscreteFractional.discreteLaplace_rayConv hs hf hg

/-- Definition 7 (`main.tex:276--284`): two-parameter delta discrete Mittag-Leffler function
`e_{α, β}(λ, x)`. -/
noncomputable abbrev deltaMittagLeffler (α β lam x : ℝ) : ℝ :=
  Real.discreteDeltaML α β lam x

/-- Evaluation `e_{α, β}(λ, -1) = 0` (`main.tex:286--289`). -/
theorem deltaMittagLeffler_at_neg_one (α β lam : ℝ) :
    deltaMittagLeffler α β lam (-1) = 0 :=
  Real.discreteDeltaML_at_neg_one α β lam

/-- Evaluation `e_{α, β}(λ, 0) = (1 - λ)⁻¹` for `0 ≤ α`, `0 < β`, `|λ| < 1` (`main.tex:290`). -/
theorem deltaMittagLeffler_at_zero {α β lam : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hlam : |lam| < 1) :
    deltaMittagLeffler α β lam 0 = (1 - lam)⁻¹ :=
  Real.discreteDeltaML_at_zero hα hβ hlam

/-- Evaluation `e_{α, β}(λ, 1) = α λ / (1 - λ)^2 + β / (1 - λ)` for `0 ≤ α`, `0 < β`, `|λ| < 1`
(`main.tex:292--297`). -/
theorem deltaMittagLeffler_at_one {α β lam : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hlam : |lam| < 1) :
    deltaMittagLeffler α β lam 1 = α * lam / (1 - lam) ^ 2 + β / (1 - lam) :=
  Real.discreteDeltaML_at_one hα hβ hlam

/-- Remark 8 (`\ref{r-convergence}`, `main.tex:298--302`, convergence half): the defining series of
`e_{α, β}(λ, n)` converges for all `α > 0`, `β ∈ ℝ`, `|λ| < 1`, and `n : ℕ`. -/
theorem summable_deltaMittagLeffler {α : ℝ} (hα : 0 < α) (β : ℝ) {lam : ℝ}
    (hlam : |lam| < 1) (n : ℕ) :
    Summable (fun k : ℕ ↦
      lam ^ k * fallingFactorial ((n : ℝ) + α * k + β - 1) (α * k + β - 1) /
        Real.Gamma (α * k + β)) :=
  Real.summable_discreteDeltaML_term hα β hlam n

/-- Remark 8 (`\ref{r-convergence}`, `main.tex:298--302`, divergence half): the defining series of
`e_{α, β}(λ, n)` diverges for all `α > 0`, `β ∈ ℝ`, `|λ| > 1`, and `n : ℕ`. -/
theorem not_summable_deltaMittagLeffler_of_one_lt_abs {α : ℝ} (hα : 0 < α) (β : ℝ) {lam : ℝ}
    (hlam : 1 < |lam|) (n : ℕ) :
    ¬ Summable (fun k : ℕ ↦
      lam ^ k * fallingFactorial ((n : ℝ) + α * k + β - 1) (α * k + β - 1) /
        Real.Gamma (α * k + β)) :=
  Real.not_summable_discreteDeltaML_of_one_lt_abs hα β hlam n

end DiscreteFractionalPrelims

section FixedPointPrelims

/-- Theorem `\ref{KZ}` (`main.tex:458--460`): Krasnosel'skii--Zabreiko fixed-point theorem on a
real Banach space `E`. -/
theorem krasnoselskiiZabreiko_fixedPoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} (hF_cont : Continuous F)
    (hF_comp : ∀ s, Bornology.IsBounded s → IsCompact (closure (F '' s)))
    {A : E →L[ℝ] E} (hA_eig : ¬ Module.End.HasEigenvalue (A : Module.End ℝ E) (1 : ℝ))
    (hFA : Tendsto (fun y : E ↦ ‖F y - A y‖ / ‖y‖) (Bornology.cobounded E) (𝓝 0)) :
    ∃ y : E, Function.IsFixedPt F y :=
  FixedPoint.exists_fixedPoint_krasnoselskiiZabreiko hF_cont hF_comp hA_eig hFA

/-- Theorem `\ref{LS}` (`main.tex:531--537`): Leray--Schauder nonlinear alternative on a closed
convex subset `K` of a real normed space `E`. -/
theorem leraySchauder_nonlinearAlternative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K U : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hU_sub : U ⊆ K) (hU_open : IsOpen ((Subtype.val : K → E) ⁻¹' U))
    (h0 : (0 : E) ∈ U) {T : E → E} (hTK : MapsTo T (closure U) K)
    (hT_cont : ContinuousOn T (closure U)) (hT_comp : IsCompact (closure (T '' closure U))) :
    (∃ u ∈ closure U, Function.IsFixedPt T u) ∨
      (∃ u ∈ closure U \ U, ∃ lam ∈ Ioo (0 : ℝ) 1, u = lam • T u) :=
  FixedPoint.leraySchauderNonlinearAlternative
    hK_closed hK_conv hU_sub hU_open h0 hTK hT_cont hT_comp

end FixedPointPrelims

end Papers.arxiv_2212_08851
