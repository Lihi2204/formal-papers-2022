module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferenc Cole Thierrin, Fady Alajaji, Tamás
   Linder, "R\'{e}nyi Cross-Entropy Measures for Common Distributions and Processes with
   Memory", arXiv:2208.06983 (v1), https://arxiv.org/abs/2208.06983v1, DOI:
   https://doi.org/10.3390/e24101417. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.InformationTheory.Renyi.Differential
public import PaperLib.InformationTheory.Entropy.Softmax.Majorization
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Rényi and Natural Rényi Cross-Entropies and Exponential Family Master Formulae

Core definitions and general identities from Sections 1 and 2 of Thierrin, Alajaji, and Linder
(`arXiv:2208.06983v1`): discrete and differential Rényi cross-entropy `H_α(p; q)` / `h_α(f₁; f₂)`,
Natural Rényi cross-entropy `H̃_α(p; q)` / `h̃_α(f₁; f₂)`, their reductions to Shannon
cross-entropy as `α → 1` and to Rényi entropy when `p = q`, and the closed-form exponential-family
master formulae for `h_α(f₁; f₂)` and `h̃_α(f₁; f₂)`.

## Main declarations

- `discreteRenyiEntropy`, `discreteShannonCrossEntropy`, `discreteRenyiDiv`,
  `discreteRenyiCrossEntropy`, `discreteNaturalRenyiCrossEntropy`: discrete Rényi and Natural
  Rényi information measures on finite alphabets (`\eqref{rgan-ce}`, `\eqref{alba-ce}`).
- `discreteRenyiCrossEntropy_self`, `discreteNaturalRenyiCrossEntropy_self`,
  `tendsto_discreteRenyiCrossEntropy_one`, `tendsto_discreteNaturalRenyiCrossEntropy_one`:
  identity-distribution and `α → 1` Shannon limits in the discrete case.
- `diffShannonCrossEntropy`, `diffRenyiDiv`, `diffRenyiCrossEntropy`,
  `diffNaturalRenyiCrossEntropy`: differential Rényi and Natural Rényi cross-entropies on
  finite-dimensional real inner product spaces (`\eqref{rgan-ce2}`, `\eqref{renyi-diff-ce}`).
- `diffShannonCrossEntropy_congr_ae`, `diffRenyiDiv_congr_ae`,
  `diffRenyiCrossEntropy_congr_ae`, `diffNaturalRenyiCrossEntropy_congr_ae`: invariance under
  a.e. equality of densities.
- `diffRenyiCrossEntropy_self`, `diffNaturalRenyiCrossEntropy_self`,
  `tendsto_diffRenyiCrossEntropy_one`, `tendsto_diffNaturalRenyiCrossEntropy_one`:
  identity-distribution and `α → 1` differential Shannon limits.
- `ExpFamily`, `expFamilyBaseExpectation`, `expFamily_diffRenyiCrossEntropy`,
  `expFamily_diffNaturalRenyiCrossEntropy`, `exponentialExpFamily`,
  `exponentialExpFamily_diffRenyiCrossEntropy`, `exponentialExpFamily_diffNaturalRenyiCrossEntropy`:
  exponential-family densities (`\eqref{exp-f1}`, `\eqref{exp-f2}`) and master cross-entropy
  theorems (`\eqref{eq:three}`, `\eqref{eq:nat}`), instantiated on the exponential family.

## Source correspondence

- `conference_101719.tex`, Section 1 (`\eqref{rgan-ce}`,
  `\eqref{rgan-ce2}`, `\eqref{alba-ce}`, `\eqref{renyi-diff-ce}`) and Section 2 (`\label{sec2}`,
  `\eqref{exp-f1}`, `\eqref{exp-f2}`, `\eqref{eq:three}`, `\eqref{eq:nat}`).

## Formalization Notes

- None in Sections 1 and 2.
-/

public section

open Filter MeasureTheory Real Set
open scoped RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2208_06983

section Discrete

variable {S : Type*} [Fintype S]

/-- Discrete Rényi entropy `H_α(p) = (1 - α)⁻¹ * log (∑ x, p x ^ α)` for `α ≠ 1`, reducing to
canonical `InformationTheory.finiteShannonEntropy p` at `α = 1`. -/
@[expose] def discreteRenyiEntropy (α : ℝ) (p : S → ℝ) : ℝ :=
  if α = 1 then InformationTheory.finiteShannonEntropy p
  else PaperLib.InformationTheory.discreteRenyiEntropy α p

theorem discreteRenyiEntropy_def (α : ℝ) (p : S → ℝ) :
    discreteRenyiEntropy α p =
      if α = 1 then InformationTheory.finiteShannonEntropy p
      else PaperLib.InformationTheory.discreteRenyiEntropy α p := rfl

@[simp]
theorem discreteRenyiEntropy_one (p : S → ℝ) :
    discreteRenyiEntropy 1 p = InformationTheory.finiteShannonEntropy p :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

theorem discreteRenyiEntropy_eq_of_ne_one {α : ℝ} (hα : α ≠ 1) (p : S → ℝ) :
    discreteRenyiEntropy α p = PaperLib.InformationTheory.discreteRenyiEntropy α p :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hα

theorem discreteRenyiEntropy_of_ne_one {α : ℝ} (hα : α ≠ 1) (p : S → ℝ) :
    discreteRenyiEntropy α p = (1 - α)⁻¹ * Real.log (∑ x : S, (p x) ^ α) := by
  rw [discreteRenyiEntropy_eq_of_ne_one hα, PaperLib.InformationTheory.discreteRenyiEntropy_def]

/-- Discrete Shannon cross-entropy `H(p; q) = -∑ x, p x * log (q x)`. -/
@[expose] def discreteShannonCrossEntropy (p q : S → ℝ) : ℝ :=
  -∑ x : S, p x * Real.log (q x)

theorem discreteShannonCrossEntropy_def (p q : S → ℝ) :
    discreteShannonCrossEntropy p q = -∑ x : S, p x * Real.log (q x) := rfl

/-- Discrete Rényi divergence `D_α(p ‖ q) = (α - 1)⁻¹ * log (∑ x, p x ^ α * q x ^ (1 - α))` for
`α ≠ 1`, reducing to canonical `InformationTheory.discreteKLDiv p q` at `α = 1`. -/
@[expose] def discreteRenyiDiv (α : ℝ) (p q : S → ℝ) : ℝ :=
  if α = 1 then InformationTheory.discreteKLDiv p q
  else (α - 1)⁻¹ * Real.log (∑ x : S, (p x) ^ α * (q x) ^ (1 - α))

theorem discreteRenyiDiv_def (α : ℝ) (p q : S → ℝ) :
    discreteRenyiDiv α p q =
      if α = 1 then InformationTheory.discreteKLDiv p q
      else (α - 1)⁻¹ * Real.log (∑ x : S, (p x) ^ α * (q x) ^ (1 - α)) := rfl

theorem discreteRenyiDiv_one_eq (p q : S → ℝ) :
    discreteRenyiDiv 1 p q = InformationTheory.discreteKLDiv p q :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp]
theorem discreteRenyiDiv_one (p q : S → ℝ) :
    discreteRenyiDiv 1 p q = ∑ x : S, p x * Real.log (p x / q x) := by
  rw [discreteRenyiDiv_one_eq, InformationTheory.discreteKLDiv_eq_sum]

theorem discreteRenyiDiv_of_ne_one {α : ℝ} (hα : α ≠ 1) (p q : S → ℝ) :
    discreteRenyiDiv α p q = (α - 1)⁻¹ * Real.log (∑ x : S, (p x) ^ α * (q x) ^ (1 - α)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hα

/-- Discrete Rényi cross-entropy `H_α(p; q) = (1 - α)⁻¹ * log (∑ x, p x * q x ^ (α - 1))`
(`\eqref{alba-ce}`) for `α ≠ 1`, reducing to `discreteShannonCrossEntropy p q` at `α = 1`. -/
@[expose] def discreteRenyiCrossEntropy (α : ℝ) (p q : S → ℝ) : ℝ :=
  if α = 1 then discreteShannonCrossEntropy p q
  else (1 - α)⁻¹ * Real.log (∑ x : S, p x * (q x) ^ (α - 1))

theorem discreteRenyiCrossEntropy_def (α : ℝ) (p q : S → ℝ) :
    discreteRenyiCrossEntropy α p q =
      if α = 1 then discreteShannonCrossEntropy p q
      else (1 - α)⁻¹ * Real.log (∑ x : S, p x * (q x) ^ (α - 1)) := rfl

@[simp]
theorem discreteRenyiCrossEntropy_one (p q : S → ℝ) :
    discreteRenyiCrossEntropy 1 p q = discreteShannonCrossEntropy p q :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

theorem discreteRenyiCrossEntropy_of_ne_one {α : ℝ} (hα : α ≠ 1) (p q : S → ℝ) :
    discreteRenyiCrossEntropy α p q = (1 - α)⁻¹ * Real.log (∑ x : S, p x * (q x) ^ (α - 1)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hα

/-- Discrete Natural Rényi cross-entropy `H̃_α(p; q) = D_α(p ‖ q) + H_α(p)`
(`\eqref{rgan-ce}`). -/
@[expose] def discreteNaturalRenyiCrossEntropy (α : ℝ) (p q : S → ℝ) : ℝ :=
  discreteRenyiDiv α p q + discreteRenyiEntropy α p

theorem discreteNaturalRenyiCrossEntropy_def (α : ℝ) (p q : S → ℝ) :
    discreteNaturalRenyiCrossEntropy α p q = discreteRenyiDiv α p q + discreteRenyiEntropy α p :=
  rfl

/-- When `p = q` (`0 < α`, `p ≥ 0`), `H_α(p; p) = H_α(p)`. -/
theorem discreteRenyiCrossEntropy_self {α : ℝ} (hα : 0 < α) {p : S → ℝ} (hp : ∀ x, 0 ≤ p x) :
    discreteRenyiCrossEntropy α p p = discreteRenyiEntropy α p := by
  by_cases h1 : α = 1
  · subst h1
    rw [discreteRenyiCrossEntropy_one, discreteRenyiEntropy_one,
      discreteShannonCrossEntropy_def, InformationTheory.finiteShannonEntropy_def]
  · rw [discreteRenyiCrossEntropy_of_ne_one h1, discreteRenyiEntropy_of_ne_one h1]
    congr 2
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hpx : p x = 0
    · simp [hpx, Real.zero_rpow hα.ne']
    · have hpos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hpx)
      calc p x * (p x) ^ (α - 1) = (p x) ^ (1 : ℝ) * (p x) ^ (α - 1) := by rw [Real.rpow_one]
        _ = (p x) ^ (1 + (α - 1)) := (Real.rpow_add hpos 1 (α - 1)).symm
        _ = (p x) ^ α := by ring_nf

/-- When `p = q` (`0 < α`, `p ≥ 0`, `∑ p = 1`), `H̃_α(p; p) = H_α(p)`. -/
theorem discreteNaturalRenyiCrossEntropy_self {α : ℝ} (hα : 0 < α) {p : S → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : S, p x = 1) :
    discreteNaturalRenyiCrossEntropy α p p = discreteRenyiEntropy α p := by
  rw [discreteNaturalRenyiCrossEntropy_def]
  have hdiv : discreteRenyiDiv α p p = 0 := by
    by_cases h1 : α = 1
    · subst h1
      rw [discreteRenyiDiv_one]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hpx : p x = 0 <;> simp [hpx]
    · rw [discreteRenyiDiv_of_ne_one h1]
      have hterm : ∑ x : S, (p x) ^ α * (p x) ^ (1 - α) = 1 := by
        calc ∑ x : S, (p x) ^ α * (p x) ^ (1 - α)
            = ∑ x : S, p x := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              by_cases hpx : p x = 0
              · simp [hpx, Real.zero_rpow hα.ne']
              · have hpos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hpx)
                rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
          _ = 1 := hsum
      rw [hterm, Real.log_one, mul_zero]
  rw [hdiv, zero_add]

private lemma hasDerivAt_sum_mul_rpow_sub_one {p q : S → ℝ}
    (hsupp : ∀ x, p x ≠ 0 → 0 < q x) :
    HasDerivAt (fun α : ℝ ↦ ∑ x : S, p x * (q x) ^ (α - 1))
      (∑ x : S, p x * Real.log (q x)) 1 := by
  have hterm : ∀ x ∈ (Finset.univ : Finset S),
      HasDerivAt (fun α : ℝ ↦ p x * (q x) ^ (α - 1)) (p x * Real.log (q x)) 1 := by
    intro x _
    by_cases hpx : p x = 0
    · simp only [hpx, zero_mul]
      exact hasDerivAt_const 1 0
    · have hqx : 0 < q x := hsupp x hpx
      have h1 : HasDerivAt (fun α : ℝ ↦ α - 1) 1 1 := (hasDerivAt_id (1 : ℝ)).sub_const 1
      have h2 := (HasDerivAt.const_rpow hqx h1).const_mul (p x)
      refine h2.congr_deriv ?_
      simp [mul_comm]
  simpa using HasDerivAt.fun_sum hterm

/-- As `α → 1` (`α ≠ 1`), `H_α(p; q) → H(p; q)` for any probability distribution `p` whose support
is contained in `{x | 0 < q x}`. -/
theorem tendsto_discreteRenyiCrossEntropy_one {p q : S → ℝ}
    (hsum : ∑ x : S, p x = 1) (hsupp : ∀ x, p x ≠ 0 → 0 < q x) :
    Tendsto (fun α : ℝ ↦ discreteRenyiCrossEntropy α p q) (𝓝[≠] 1)
      (𝓝 (discreteShannonCrossEntropy p q)) := by
  have hg1 : (∑ x : S, p x * (q x) ^ ((1 : ℝ) - 1)) = 1 := by simp [hsum]
  have hlog : HasDerivAt (fun α : ℝ ↦ Real.log (∑ x : S, p x * (q x) ^ (α - 1)))
      (∑ x : S, p x * Real.log (q x)) 1 := by
    refine ((hasDerivAt_sum_mul_rpow_sub_one hsupp).log (hg1.symm ▸ one_ne_zero)).congr_deriv ?_
    rw [hg1, div_one]
  have hslope := hlog.tendsto_slope.neg
  rw [← discreteShannonCrossEntropy_def] at hslope
  refine hslope.congr' (eventually_nhdsWithin_of_forall fun α hα ↦ ?_)
  dsimp only
  rw [discreteRenyiCrossEntropy_of_ne_one hα, slope_def_field, hg1, Real.log_one, sub_zero,
    ← div_neg, neg_sub, div_eq_inv_mul]

/-- As `α → 1` (`α ≠ 1`), `H̃_α(p; q) → H(p; q)` for any probability distribution `p` with `p ≥ 0`
and `p x ≠ 0 → 0 < q x`. -/
theorem tendsto_discreteNaturalRenyiCrossEntropy_one {p q : S → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : S, p x = 1) (hsupp : ∀ x, p x ≠ 0 → 0 < q x) :
    Tendsto (fun α : ℝ ↦ discreteNaturalRenyiCrossEntropy α p q) (𝓝[≠] 1)
      (𝓝 (discreteShannonCrossEntropy p q)) := by
  have hD_deriv : HasDerivAt (fun α : ℝ ↦ ∑ x : S, (p x) ^ α * (q x) ^ (1 - α))
      (∑ x : S, p x * Real.log (p x / q x)) 1 := by
    have hterm : ∀ x ∈ (Finset.univ : Finset S),
        HasDerivAt (fun α : ℝ ↦ (p x) ^ α * (q x) ^ (1 - α))
          (p x * Real.log (p x / q x)) 1 := by
      intro x _
      by_cases hpx : p x = 0
      · have hfn : ∀ᶠ α in 𝓝 (1 : ℝ), (p x) ^ α * (q x) ^ (1 - α) = 0 := by
          filter_upwards [eventually_gt_nhds zero_lt_one] with α hα
          simp [hpx, Real.zero_rpow hα.ne']
        have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 1 := hasDerivAt_const 1 0
        simpa [hpx] using h0.congr_of_eventuallyEq hfn
      · have hppos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hpx)
        have hqpos : 0 < q x := hsupp x hpx
        have h1 := HasDerivAt.const_rpow hppos (hasDerivAt_id (1 : ℝ))
        have h2 := HasDerivAt.const_rpow hqpos ((hasDerivAt_const (1 : ℝ) 1).sub (hasDerivAt_id 1))
        refine (h1.mul h2).congr_deriv ?_
        simp only [id_eq, Pi.sub_apply, Real.rpow_one, sub_self, Real.rpow_zero, mul_one,
          zero_sub, mul_neg]
        rw [Real.log_div hppos.ne' hqpos.ne']
        ring
    simpa using HasDerivAt.fun_sum hterm
  have hD_val1 : (∑ x : S, (p x) ^ (1 : ℝ) * (q x) ^ ((1 : ℝ) - 1)) = 1 := by simp [hsum]
  have hD_log : HasDerivAt (fun α : ℝ ↦ Real.log (∑ x : S, (p x) ^ α * (q x) ^ (1 - α)))
      (∑ x : S, p x * Real.log (p x / q x)) 1 := by
    refine (hD_deriv.log (hD_val1.symm ▸ one_ne_zero)).congr_deriv ?_
    rw [hD_val1, div_one]
  have hD_lim : Tendsto (fun α : ℝ ↦ discreteRenyiDiv α p q) (𝓝[≠] 1)
      (𝓝 (∑ x : S, p x * Real.log (p x / q x))) := by
    refine hD_log.tendsto_slope.congr' (eventually_nhdsWithin_of_forall fun α hα ↦ ?_)
    dsimp only
    rw [discreteRenyiDiv_of_ne_one hα, slope_def_field, hD_val1, Real.log_one, sub_zero,
      div_eq_inv_mul]
  have hH_deriv : HasDerivAt (fun α : ℝ ↦ ∑ x : S, (p x) ^ α)
      (∑ x : S, p x * Real.log (p x)) 1 := by
    have hterm : ∀ x ∈ (Finset.univ : Finset S),
        HasDerivAt (fun α : ℝ ↦ (p x) ^ α) (p x * Real.log (p x)) 1 := by
      intro x _
      by_cases hpx : p x = 0
      · have hfn : ∀ᶠ α in 𝓝 (1 : ℝ), (p x) ^ α = 0 := by
          filter_upwards [eventually_gt_nhds zero_lt_one] with α hα
          simp [hpx, Real.zero_rpow hα.ne']
        simpa [hpx] using (hasDerivAt_const (1 : ℝ) 0).congr_of_eventuallyEq hfn
      · have hppos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hpx)
        refine (HasDerivAt.const_rpow hppos (hasDerivAt_id (1 : ℝ))).congr_deriv ?_
        simp [mul_comm]
    simpa using HasDerivAt.fun_sum hterm
  have hH_val1 : (∑ x : S, (p x) ^ (1 : ℝ)) = 1 := by simp [hsum]
  have hH_log : HasDerivAt (fun α : ℝ ↦ Real.log (∑ x : S, (p x) ^ α))
      (∑ x : S, p x * Real.log (p x)) 1 := by
    refine (hH_deriv.log (hH_val1.symm ▸ one_ne_zero)).congr_deriv ?_
    rw [hH_val1, div_one]
  have hH_lim : Tendsto (fun α : ℝ ↦ discreteRenyiEntropy α p) (𝓝[≠] 1)
      (𝓝 (InformationTheory.finiteShannonEntropy p)) := by
    have hslope := hH_log.tendsto_slope.neg
    rw [← InformationTheory.finiteShannonEntropy_def] at hslope
    refine hslope.congr' (eventually_nhdsWithin_of_forall fun α hα ↦ ?_)
    dsimp only
    rw [discreteRenyiEntropy_of_ne_one hα, slope_def_field, hH_val1, Real.log_one, sub_zero,
      ← div_neg, neg_sub, div_eq_inv_mul]
  have hsum_lim :
      (∑ x : S, p x * Real.log (p x / q x)) + InformationTheory.finiteShannonEntropy p =
        discreteShannonCrossEntropy p q := by
    rw [InformationTheory.finiteShannonEntropy_def, discreteShannonCrossEntropy_def,
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hpx : p x = 0
    · simp [hpx]
    · have hppos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hpx)
      have hqpos : 0 < q x := hsupp x hpx
      rw [Real.log_div hppos.ne' hqpos.ne']
      ring
  rw [← hsum_lim]
  exact hD_lim.add hH_lim

end Discrete

section Differential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Differential Shannon cross-entropy `h(f₁; f₂) = -∫ x, f₁ x * log (f₂ x)`. -/
@[expose] def diffShannonCrossEntropy (f₁ f₂ : E → ℝ) : ℝ :=
  -∫ x, f₁ x * Real.log (f₂ x)

theorem diffShannonCrossEntropy_def (f₁ f₂ : E → ℝ) :
    diffShannonCrossEntropy f₁ f₂ = -∫ x, f₁ x * Real.log (f₂ x) := rfl

/-- Differential Rényi divergence `D_α(f₁ ‖ f₂) = (α - 1)⁻¹ * log (∫ x, f₁ x ^ α * f₂ x ^ (1 - α))`
for `α ≠ 1`, reducing to Kullback–Leibler divergence `∫ x, f₁ x * log (f₁ x / f₂ x)` at `α = 1`. -/
@[expose] def diffRenyiDiv (α : ℝ) (f₁ f₂ : E → ℝ) : ℝ :=
  if α = 1 then ∫ x, f₁ x * Real.log (f₁ x / f₂ x)
  else (α - 1)⁻¹ * Real.log (∫ x, (f₁ x) ^ α * (f₂ x) ^ (1 - α))

theorem diffRenyiDiv_def (α : ℝ) (f₁ f₂ : E → ℝ) :
    diffRenyiDiv α f₁ f₂ =
      if α = 1 then ∫ x, f₁ x * Real.log (f₁ x / f₂ x)
      else (α - 1)⁻¹ * Real.log (∫ x, (f₁ x) ^ α * (f₂ x) ^ (1 - α)) := rfl

@[simp]
theorem diffRenyiDiv_one (f₁ f₂ : E → ℝ) :
    diffRenyiDiv 1 f₁ f₂ = ∫ x, f₁ x * Real.log (f₁ x / f₂ x) :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

theorem diffRenyiDiv_of_ne_one {α : ℝ} (hα : α ≠ 1) (f₁ f₂ : E → ℝ) :
    diffRenyiDiv α f₁ f₂ = (α - 1)⁻¹ * Real.log (∫ x, (f₁ x) ^ α * (f₂ x) ^ (1 - α)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hα

/-- Differential Rényi cross-entropy `h_α(f₁; f₂) = (1 - α)⁻¹ * log (∫ x, f₁ x * f₂ x ^ (α - 1))`
(`\eqref{renyi-diff-ce}`) for `α ≠ 1`, reducing to `diffShannonCrossEntropy f₁ f₂` at `α = 1`. -/
@[expose] def diffRenyiCrossEntropy (α : ℝ) (f₁ f₂ : E → ℝ) : ℝ :=
  if α = 1 then diffShannonCrossEntropy f₁ f₂
  else (1 - α)⁻¹ * Real.log (∫ x, f₁ x * (f₂ x) ^ (α - 1))

theorem diffRenyiCrossEntropy_def (α : ℝ) (f₁ f₂ : E → ℝ) :
    diffRenyiCrossEntropy α f₁ f₂ =
      if α = 1 then diffShannonCrossEntropy f₁ f₂
      else (1 - α)⁻¹ * Real.log (∫ x, f₁ x * (f₂ x) ^ (α - 1)) := rfl

@[simp]
theorem diffRenyiCrossEntropy_one (f₁ f₂ : E → ℝ) :
    diffRenyiCrossEntropy 1 f₁ f₂ = diffShannonCrossEntropy f₁ f₂ :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

theorem diffRenyiCrossEntropy_of_ne_one {α : ℝ} (hα : α ≠ 1) (f₁ f₂ : E → ℝ) :
    diffRenyiCrossEntropy α f₁ f₂ = (1 - α)⁻¹ * Real.log (∫ x, f₁ x * (f₂ x) ^ (α - 1)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hα

/-- Natural Rényi differential cross-entropy `h̃_α(f₁; f₂) = D_α(f₁ ‖ f₂) + h_α(f₁)`
(`\eqref{rgan-ce2}`). -/
@[expose] def diffNaturalRenyiCrossEntropy (α : ℝ) (f₁ f₂ : E → ℝ) : ℝ :=
  diffRenyiDiv α f₁ f₂ + InformationTheory.renyiDiffEntropy α f₁

theorem diffNaturalRenyiCrossEntropy_def (α : ℝ) (f₁ f₂ : E → ℝ) :
    diffNaturalRenyiCrossEntropy α f₁ f₂ =
      diffRenyiDiv α f₁ f₂ + InformationTheory.renyiDiffEntropy α f₁ := rfl

/-- `diffShannonCrossEntropy` is invariant under a.e. equality of densities. -/
theorem diffShannonCrossEntropy_congr_ae {f₁ g₁ f₂ g₂ : E → ℝ}
    (h₁ : f₁ =ᵐ[volume] g₁) (h₂ : f₂ =ᵐ[volume] g₂) :
    diffShannonCrossEntropy f₁ f₂ = diffShannonCrossEntropy g₁ g₂ := by
  rw [diffShannonCrossEntropy_def, diffShannonCrossEntropy_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h₁, h₂] with x hx₁ hx₂
  rw [hx₁, hx₂]

/-- `diffRenyiDiv` is invariant under a.e. equality of densities. -/
theorem diffRenyiDiv_congr_ae (α : ℝ) {f₁ g₁ f₂ g₂ : E → ℝ}
    (h₁ : f₁ =ᵐ[volume] g₁) (h₂ : f₂ =ᵐ[volume] g₂) :
    diffRenyiDiv α f₁ f₂ = diffRenyiDiv α g₁ g₂ := by
  by_cases h1 : α = 1
  · subst h1
    rw [diffRenyiDiv_one, diffRenyiDiv_one]
    refine integral_congr_ae ?_
    filter_upwards [h₁, h₂] with x hx₁ hx₂
    rw [hx₁, hx₂]
  · rw [diffRenyiDiv_of_ne_one h1, diffRenyiDiv_of_ne_one h1]
    congr 2
    refine integral_congr_ae ?_
    filter_upwards [h₁, h₂] with x hx₁ hx₂
    rw [hx₁, hx₂]

/-- `diffRenyiCrossEntropy` is invariant under a.e. equality of densities. -/
theorem diffRenyiCrossEntropy_congr_ae (α : ℝ) {f₁ g₁ f₂ g₂ : E → ℝ}
    (h₁ : f₁ =ᵐ[volume] g₁) (h₂ : f₂ =ᵐ[volume] g₂) :
    diffRenyiCrossEntropy α f₁ f₂ = diffRenyiCrossEntropy α g₁ g₂ := by
  by_cases h1 : α = 1
  · subst h1
    rw [diffRenyiCrossEntropy_one, diffRenyiCrossEntropy_one]
    exact diffShannonCrossEntropy_congr_ae h₁ h₂
  · rw [diffRenyiCrossEntropy_of_ne_one h1, diffRenyiCrossEntropy_of_ne_one h1]
    congr 2
    refine integral_congr_ae ?_
    filter_upwards [h₁, h₂] with x hx₁ hx₂
    rw [hx₁, hx₂]

/-- `diffNaturalRenyiCrossEntropy` is invariant under a.e. equality of densities. -/
theorem diffNaturalRenyiCrossEntropy_congr_ae (α : ℝ) {f₁ g₁ f₂ g₂ : E → ℝ}
    (h₁ : f₁ =ᵐ[volume] g₁) (h₂ : f₂ =ᵐ[volume] g₂) :
    diffNaturalRenyiCrossEntropy α f₁ f₂ = diffNaturalRenyiCrossEntropy α g₁ g₂ := by
  rw [diffNaturalRenyiCrossEntropy_def, diffNaturalRenyiCrossEntropy_def,
    diffRenyiDiv_congr_ae α h₁ h₂]
  congr 1
  by_cases h1 : α = 1
  · subst h1
    rw [InformationTheory.renyiDiffEntropy_one, InformationTheory.renyiDiffEntropy_one,
      InformationTheory.shannonDiffEntropy_def, InformationTheory.shannonDiffEntropy_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [h₁] with x hx₁
    rw [hx₁]
  · rw [InformationTheory.renyiDiffEntropy_of_ne_one h1,
      InformationTheory.renyiDiffEntropy_of_ne_one h1]
    congr 2
    refine integral_congr_ae ?_
    filter_upwards [h₁] with x hx₁
    rw [hx₁]

/-- When `f₁ = f₂` (`0 < α`, `f ≥ 0`), `h_α(f; f) = h_α(f)`. -/
theorem diffRenyiCrossEntropy_self {α : ℝ} (hα : 0 < α) {f : E → ℝ} (hf : ∀ x, 0 ≤ f x) :
    diffRenyiCrossEntropy α f f = InformationTheory.renyiDiffEntropy α f := by
  by_cases h1 : α = 1
  · subst h1
    rw [diffRenyiCrossEntropy_one, InformationTheory.renyiDiffEntropy_one,
      diffShannonCrossEntropy_def, InformationTheory.shannonDiffEntropy_def]
  · rw [diffRenyiCrossEntropy_of_ne_one h1, InformationTheory.renyiDiffEntropy_of_ne_one h1]
    congr 2
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hfx : f x = 0
    · simp [hfx, Real.zero_rpow hα.ne']
    · have hpos : 0 < f x := lt_of_le_of_ne (hf x) (Ne.symm hfx)
      calc f x * (f x) ^ (α - 1) = (f x) ^ (1 : ℝ) * (f x) ^ (α - 1) := by rw [Real.rpow_one]
        _ = (f x) ^ (1 + (α - 1)) := (Real.rpow_add hpos 1 (α - 1)).symm
        _ = (f x) ^ α := by ring_nf

/-- When `f₁ = f₂` (`0 < α`, `f ≥ 0`, `∫ f = 1`), `h̃_α(f; f) = h_α(f)`. -/
theorem diffNaturalRenyiCrossEntropy_self {α : ℝ} (hα : 0 < α) {f : E → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hint : ∫ x, f x = 1) :
    diffNaturalRenyiCrossEntropy α f f = InformationTheory.renyiDiffEntropy α f := by
  rw [diffNaturalRenyiCrossEntropy_def]
  have hdiv : diffRenyiDiv α f f = 0 := by
    by_cases h1 : α = 1
    · subst h1
      rw [diffRenyiDiv_one]
      have h0 : (fun x ↦ f x * Real.log (f x / f x)) = fun _ ↦ 0 := funext fun x ↦ by
        by_cases hfx : f x = 0 <;> simp [hfx]
      rw [h0, integral_zero]
    · rw [diffRenyiDiv_of_ne_one h1]
      have heq : (fun x ↦ (f x) ^ α * (f x) ^ (1 - α)) = f := funext fun x ↦ by
        by_cases hfx : f x = 0
        · simp [hfx, Real.zero_rpow hα.ne']
        · have hpos : 0 < f x := lt_of_le_of_ne (hf x) (Ne.symm hfx)
          rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
      rw [heq, hint, Real.log_one, mul_zero]
  rw [hdiv, zero_add]

/-- Limit of differential Rényi cross-entropy as `α → 1` (`α ≠ 1`): under dominated-convergence
regularity in a neighborhood of `1`, `h_α(f₁; f₂) → h(f₁; f₂)`. -/
theorem tendsto_diffRenyiCrossEntropy_one {f₁ f₂ : E → ℝ} (h1 : ∫ x, f₁ x = 1)
    (hf₁ : ∀ x, 0 ≤ f₁ x) (hsupp : ∀ x, f₁ x ≠ 0 → 0 < f₂ x)
    (hf₂_meas : AEStronglyMeasurable f₂ volume)
    {ε : ℝ} (hε : 0 < ε) {bound : E → ℝ} (hbound_int : Integrable bound volume)
    (hbound : ∀ᵐ x ∂volume, ∀ α ∈ Metric.ball (1 : ℝ) ε,
      f₁ x * (f₂ x) ^ (α - 1) * |Real.log (f₂ x)| ≤ bound x) :
    Tendsto (fun α : ℝ ↦ diffRenyiCrossEntropy α f₁ f₂) (𝓝[≠] 1)
      (𝓝 (diffShannonCrossEntropy f₁ f₂)) := by
  have hf₁_int : Integrable f₁ volume :=
    by_contra fun hni ↦ by simp [integral_undef hni] at h1
  let F : ℝ → E → ℝ := fun α x ↦ f₁ x * (f₂ x) ^ (α - 1)
  let F' : ℝ → E → ℝ := fun α x ↦ f₁ x * (f₂ x) ^ (α - 1) * Real.log (f₂ x)
  have hF_meas : ∀ᶠ α in 𝓝 (1 : ℝ), AEStronglyMeasurable (F α) volume :=
    Eventually.of_forall fun α ↦
      (hf₁_int.aemeasurable.mul (hf₂_meas.aemeasurable.pow_const (α - 1))).aestronglyMeasurable
  have hF_int : Integrable (F 1) volume := by
    simpa [F] using hf₁_int
  have hF'_meas : AEStronglyMeasurable (F' 1) volume := by
    have hme : AEMeasurable (F' 1) volume :=
      (hf₁_int.aemeasurable.mul hf₂_meas.aemeasurable.log).congr (ae_of_all _ fun x ↦ by
        simp [F'])
    exact hme.aestronglyMeasurable
  have hF'_bound : ∀ᵐ x ∂volume, ∀ α ∈ Metric.ball (1 : ℝ) ε, ‖F' α x‖ ≤ bound x := by
    filter_upwards [hbound] with x hx α hα
    rw [Real.norm_eq_abs]
    by_cases hfx : f₁ x = 0
    · simpa [F', hfx] using hx α hα
    · have hpos2 : 0 < f₂ x := hsupp x hfx
      have hrpow_nn : 0 ≤ (f₂ x) ^ (α - 1) := Real.rpow_nonneg hpos2.le _
      simpa [F', abs_mul, abs_of_nonneg (hf₁ x), abs_of_nonneg hrpow_nn] using hx α hα
  have hF_diff : ∀ᵐ x ∂volume, ∀ α ∈ Metric.ball (1 : ℝ) ε,
      HasDerivAt (fun s ↦ F s x) (F' α x) α := by
    refine ae_of_all _ fun x α _ ↦ ?_
    by_cases hfx : f₁ x = 0
    · simp only [F, F', hfx, zero_mul]
      exact hasDerivAt_const α 0
    · have hpos2 : 0 < f₂ x := hsupp x hfx
      have hd := (HasDerivAt.const_rpow hpos2 ((hasDerivAt_id α).sub_const 1)).const_mul (f₁ x)
      refine hd.congr_deriv ?_
      dsimp only [F', id_eq]
      ring
  have hderiv : HasDerivAt (fun α : ℝ ↦ ∫ x, f₁ x * (f₂ x) ^ (α - 1))
      (∫ x, f₁ x * Real.log (f₂ x)) 1 := by
    have hI := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds (1 : ℝ) hε)
      hF_meas hF_int hF'_meas hF'_bound hbound_int hF_diff).2
    simpa [F, F'] using hI
  have hg1 : (∫ x, f₁ x * (f₂ x) ^ ((1 : ℝ) - 1)) = 1 := by simp [h1]
  have hlog : HasDerivAt (fun α : ℝ ↦ Real.log (∫ x, f₁ x * (f₂ x) ^ (α - 1)))
      (∫ x, f₁ x * Real.log (f₂ x)) 1 := by
    refine (hderiv.log (hg1.symm ▸ one_ne_zero)).congr_deriv ?_
    rw [hg1, div_one]
  have hslope := hlog.tendsto_slope.neg
  rw [← diffShannonCrossEntropy_def] at hslope
  refine hslope.congr' (eventually_nhdsWithin_of_forall fun α hα ↦ ?_)
  dsimp only
  rw [diffRenyiCrossEntropy_of_ne_one hα, slope_def_field, hg1, Real.log_one, sub_zero,
    ← div_neg, neg_sub, div_eq_inv_mul]

/-- Limit of Natural Rényi differential cross-entropy as `α → 1` (`α ≠ 1`): under
dominated-convergence regularity in a neighborhood of `1`, `h̃_α(f₁; f₂) → h(f₁; f₂)`. -/
theorem tendsto_diffNaturalRenyiCrossEntropy_one {f₁ f₂ : E → ℝ} (h1 : ∫ x, f₁ x = 1)
    (hf₁ : ∀ x, 0 ≤ f₁ x) (hsupp : ∀ x, f₁ x ≠ 0 → 0 < f₂ x)
    (hf₂_meas : AEStronglyMeasurable f₂ volume)
    {ε : ℝ} (hε : 0 < ε) {boundD boundH : E → ℝ}
    (hboundD_int : Integrable boundD volume) (hboundH_int : Integrable boundH volume)
    (hboundD : ∀ᵐ x ∂volume, ∀ α ∈ Metric.ball (1 : ℝ) ε,
      (f₁ x) ^ α * (f₂ x) ^ (1 - α) * |Real.log (f₁ x / f₂ x)| ≤ boundD x)
    (hboundH : ∀ᵐ x ∂volume, ∀ α ∈ Metric.ball (1 : ℝ) ε,
      (f₁ x) ^ α * |Real.log (f₁ x)| ≤ boundH x) :
    Tendsto (fun α : ℝ ↦ diffNaturalRenyiCrossEntropy α f₁ f₂) (𝓝[≠] 1)
      (𝓝 (diffShannonCrossEntropy f₁ f₂)) := by
  have hf₁_int : Integrable f₁ volume :=
    by_contra fun hni ↦ by simp [integral_undef hni] at h1
  set δ : ℝ := min ε (1 / 2)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδ_sub : Metric.ball (1 : ℝ) δ ⊆ Metric.ball (1 : ℝ) ε :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hα_pos : ∀ {α : ℝ}, α ∈ Metric.ball (1 : ℝ) δ → 0 < α := by
    intro α hα
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hα
    have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
    linarith
  let FD : ℝ → E → ℝ := fun α x ↦ (f₁ x) ^ α * (f₂ x) ^ (1 - α)
  let FD' : ℝ → E → ℝ := fun α x ↦ (f₁ x) ^ α * (f₂ x) ^ (1 - α) * Real.log (f₁ x / f₂ x)
  have hFD_meas : ∀ᶠ α in 𝓝 (1 : ℝ), AEStronglyMeasurable (FD α) volume :=
    Eventually.of_forall fun α ↦
      ((hf₁_int.aemeasurable.pow_const α).mul
        (hf₂_meas.aemeasurable.pow_const (1 - α))).aestronglyMeasurable
  have hFD_int : Integrable (FD 1) volume := by
    simpa [FD] using hf₁_int
  have hFD'_meas : AEStronglyMeasurable (FD' 1) volume := by
    have hme : AEMeasurable (FD' 1) volume :=
      (hf₁_int.aemeasurable.mul
        (hf₁_int.aemeasurable.div hf₂_meas.aemeasurable).log).congr (ae_of_all _ fun x ↦ by
          simp [FD'])
    exact hme.aestronglyMeasurable
  have hFD'_bound : ∀ᵐ x ∂volume, ∀ α ∈ Metric.ball (1 : ℝ) δ, ‖FD' α x‖ ≤ boundD x := by
    filter_upwards [hboundD] with x hx α hα
    have hα0 : 0 < α := hα_pos hα
    rw [Real.norm_eq_abs]
    by_cases hfx : f₁ x = 0
    · simpa [FD', hfx, Real.zero_rpow hα0.ne'] using hx α (hδ_sub hα)
    · have hpos1 : 0 < f₁ x := lt_of_le_of_ne (hf₁ x) (Ne.symm hfx)
      have hpos2 : 0 < f₂ x := hsupp x hfx
      have hr1 : 0 ≤ (f₁ x) ^ α := Real.rpow_nonneg hpos1.le _
      have hr2 : 0 ≤ (f₂ x) ^ (1 - α) := Real.rpow_nonneg hpos2.le _
      simpa [FD', abs_mul, abs_of_nonneg hr1, abs_of_nonneg hr2] using hx α (hδ_sub hα)
  have hFD_diff : ∀ᵐ x ∂volume, ∀ α ∈ Metric.ball (1 : ℝ) δ,
      HasDerivAt (fun s ↦ FD s x) (FD' α x) α := by
    refine ae_of_all _ fun x α hα ↦ ?_
    by_cases hfx : f₁ x = 0
    · have hα0 : 0 < α := hα_pos hα
      have hfn : ∀ᶠ s in 𝓝 α, FD s x = 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hα] with s hs
        simp [FD, hfx, Real.zero_rpow (hα_pos hs).ne']
      have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 α := hasDerivAt_const α 0
      simpa [FD', hfx, Real.zero_rpow hα0.ne'] using h0.congr_of_eventuallyEq hfn
    · have hpos1 : 0 < f₁ x := lt_of_le_of_ne (hf₁ x) (Ne.symm hfx)
      have hpos2 : 0 < f₂ x := hsupp x hfx
      have hd1 := HasDerivAt.const_rpow hpos1 (hasDerivAt_id α)
      have hd2 := HasDerivAt.const_rpow hpos2 ((hasDerivAt_const α (1 : ℝ)).sub (hasDerivAt_id α))
      refine (hd1.mul hd2).congr_deriv ?_
      simp only [id_eq, Pi.sub_apply, mul_one, zero_sub, mul_neg, FD']
      rw [Real.log_div hpos1.ne' hpos2.ne']
      ring
  have hD_res := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds (1 : ℝ) hδ)
    hFD_meas hFD_int hFD'_meas hFD'_bound hboundD_int hFD_diff
  have hiD : Integrable (fun x ↦ f₁ x * Real.log (f₁ x / f₂ x)) volume := by
    simpa [FD'] using hD_res.1
  have hD_deriv : HasDerivAt (fun α : ℝ ↦ ∫ x, (f₁ x) ^ α * (f₂ x) ^ (1 - α))
      (∫ x, f₁ x * Real.log (f₁ x / f₂ x)) 1 := by
    simpa [FD, FD'] using hD_res.2
  let FH : ℝ → E → ℝ := fun α x ↦ (f₁ x) ^ α
  let FH' : ℝ → E → ℝ := fun α x ↦ (f₁ x) ^ α * Real.log (f₁ x)
  have hFH_meas : ∀ᶠ α in 𝓝 (1 : ℝ), AEStronglyMeasurable (FH α) volume :=
    Eventually.of_forall fun α ↦ (hf₁_int.aemeasurable.pow_const α).aestronglyMeasurable
  have hFH_int : Integrable (FH 1) volume := by
    simpa [FH] using hf₁_int
  have hFH'_meas : AEStronglyMeasurable (FH' 1) volume := by
    have hme : AEMeasurable (FH' 1) volume :=
      (hf₁_int.aemeasurable.mul hf₁_int.aemeasurable.log).congr (ae_of_all _ fun x ↦ by
        simp [FH'])
    exact hme.aestronglyMeasurable
  have hFH'_bound : ∀ᵐ x ∂volume, ∀ α ∈ Metric.ball (1 : ℝ) δ, ‖FH' α x‖ ≤ boundH x := by
    filter_upwards [hboundH] with x hx α hα
    have hα0 : 0 < α := hα_pos hα
    rw [Real.norm_eq_abs]
    by_cases hfx : f₁ x = 0
    · simpa [FH', hfx, Real.zero_rpow hα0.ne'] using hx α (hδ_sub hα)
    · have hpos1 : 0 < f₁ x := lt_of_le_of_ne (hf₁ x) (Ne.symm hfx)
      have hr1 : 0 ≤ (f₁ x) ^ α := Real.rpow_nonneg hpos1.le _
      simpa [FH', abs_mul, abs_of_nonneg hr1] using hx α (hδ_sub hα)
  have hFH_diff : ∀ᵐ x ∂volume, ∀ α ∈ Metric.ball (1 : ℝ) δ,
      HasDerivAt (fun s ↦ FH s x) (FH' α x) α := by
    refine ae_of_all _ fun x α hα ↦ ?_
    by_cases hfx : f₁ x = 0
    · have hα0 : 0 < α := hα_pos hα
      have hfn : ∀ᶠ s in 𝓝 α, FH s x = 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hα] with s hs
        simp [FH, hfx, Real.zero_rpow (hα_pos hs).ne']
      have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 α := hasDerivAt_const α 0
      simpa [FH', hfx, Real.zero_rpow hα0.ne'] using h0.congr_of_eventuallyEq hfn
    · have hpos1 : 0 < f₁ x := lt_of_le_of_ne (hf₁ x) (Ne.symm hfx)
      refine (HasDerivAt.const_rpow hpos1 (hasDerivAt_id α)).congr_deriv ?_
      dsimp only [FH', id_eq]
      ring
  have hH_res := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds (1 : ℝ) hδ)
    hFH_meas hFH_int hFH'_meas hFH'_bound hboundH_int hFH_diff
  have hi₁ : Integrable (fun x ↦ f₁ x * Real.log (f₁ x)) volume := by
    simpa [FH'] using hH_res.1
  have hH_deriv : HasDerivAt (fun α : ℝ ↦ ∫ x, (f₁ x) ^ α)
      (∫ x, f₁ x * Real.log (f₁ x)) 1 := by
    simpa [FH, FH'] using hH_res.2
  have hi₂ : Integrable (fun x ↦ f₁ x * Real.log (f₂ x)) volume := by
    have hsub : (fun x ↦ f₁ x * Real.log (f₂ x)) =
        fun x ↦ f₁ x * Real.log (f₁ x) - f₁ x * Real.log (f₁ x / f₂ x) := by
      ext x
      by_cases hx : f₁ x = 0
      · simp [hx]
      · have hp1 : 0 < f₁ x := lt_of_le_of_ne (hf₁ x) (Ne.symm hx)
        have hp2 : 0 < f₂ x := hsupp x hx
        rw [Real.log_div hp1.ne' hp2.ne']
        ring
    rw [hsub]
    exact hi₁.sub hiD
  have hD_val1 : (∫ x, (f₁ x) ^ (1 : ℝ) * (f₂ x) ^ ((1 : ℝ) - 1)) = 1 := by simp [h1]
  have hD_log : HasDerivAt (fun α : ℝ ↦ Real.log (∫ x, (f₁ x) ^ α * (f₂ x) ^ (1 - α)))
      (∫ x, f₁ x * Real.log (f₁ x / f₂ x)) 1 := by
    refine (hD_deriv.log (hD_val1.symm ▸ one_ne_zero)).congr_deriv ?_
    rw [hD_val1, div_one]
  have hD_lim : Tendsto (fun α : ℝ ↦ diffRenyiDiv α f₁ f₂) (𝓝[≠] 1)
      (𝓝 (∫ x, f₁ x * Real.log (f₁ x / f₂ x))) := by
    refine hD_log.tendsto_slope.congr' (eventually_nhdsWithin_of_forall fun α hα ↦ ?_)
    dsimp only
    rw [diffRenyiDiv_of_ne_one hα, slope_def_field, hD_val1, Real.log_one, sub_zero,
      div_eq_inv_mul]
  have hH_lim := InformationTheory.tendsto_renyiDiffEntropy_one h1 hH_deriv
  have hkl_decomp :
      (∫ x, f₁ x * Real.log (f₁ x / f₂ x)) + InformationTheory.shannonDiffEntropy f₁ =
        diffShannonCrossEntropy f₁ f₂ := by
    have hpt : (fun x ↦ f₁ x * Real.log (f₁ x / f₂ x)) =
        fun x ↦ f₁ x * Real.log (f₁ x) - f₁ x * Real.log (f₂ x) := by
      ext x
      by_cases hx : f₁ x = 0
      · simp [hx]
      · have hp1 : 0 < f₁ x := lt_of_le_of_ne (hf₁ x) (Ne.symm hx)
        have hp2 : 0 < f₂ x := hsupp x hx
        rw [Real.log_div hp1.ne' hp2.ne']
        ring
    rw [hpt, integral_sub hi₁ hi₂, InformationTheory.shannonDiffEntropy_def,
      diffShannonCrossEntropy_def]
    ring
  rw [← hkl_decomp]
  exact hD_lim.add hH_lim

end Differential

section ExponentialFamily

/-- An exponential family of probability densities on `E` with `m`-dimensional natural parameter
space (`\eqref{exp-f2}`): `f_η(x) = b(x) * exp (⟪η, T(x)⟫ + A(η))` on `supp` (and `0` outside),
normalized so that `∫ x, f_η(x) = 1` for every `η ∈ paramDomain`. -/
@[ext]
structure ExpFamily (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (m : ℕ) where
  /-- Common support `𝕊` of the family. -/
  supp : Set E
  /-- Measurability of the support `𝕊`. -/
  measurableSet_supp : MeasurableSet supp
  /-- Base carrier function `b : E → ℝ`. -/
  baseMeasure : E → ℝ
  /-- Nonnegativity of `b` on `supp`. -/
  baseMeasure_nonneg : ∀ x ∈ supp, 0 ≤ baseMeasure x
  /-- Sufficient statistic `T : E → ℝ^m`. -/
  suffStat : E → EuclideanSpace ℝ (Fin m)
  /-- Log-partition normalization `A(η) = ln c(θ)`. -/
  logNorm : EuclideanSpace ℝ (Fin m) → ℝ
  /-- Natural parameter domain `η(Θ)` on which `f_η` integrates to `1`. -/
  paramDomain : Set (EuclideanSpace ℝ (Fin m))
  /-- Unit normalization of each density `f_η` for `η ∈ paramDomain`. -/
  integral_density : ∀ η ∈ paramDomain,
    ∫ x in supp, baseMeasure x * Real.exp (inner ℝ η (suffStat x) + logNorm η) = 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Density `f_η(x) = b(x) * exp (⟪η, T(x)⟫ + A(η))` on `fam.supp` (`0` off `fam.supp`). -/
@[expose] def ExpFamily.density {m : ℕ} (fam : ExpFamily E m)
    (η : EuclideanSpace ℝ (Fin m)) (x : E) : ℝ := by
  classical
  exact if x ∈ fam.supp then
    fam.baseMeasure x * Real.exp (inner ℝ η (fam.suffStat x) + fam.logNorm η)
  else 0

theorem ExpFamily.density_def {m : ℕ} (fam : ExpFamily E m)
    (η : EuclideanSpace ℝ (Fin m)) (x : E) :
    fam.density η x = by
      classical
      exact if x ∈ fam.supp then
        fam.baseMeasure x * Real.exp (inner ℝ η (fam.suffStat x) + fam.logNorm η)
      else 0 := rfl

@[simp]
theorem ExpFamily.density_of_mem {m : ℕ} (fam : ExpFamily E m)
    (η : EuclideanSpace ℝ (Fin m)) {x : E} (hx : x ∈ fam.supp) :
    fam.density η x =
      fam.baseMeasure x * Real.exp (inner ℝ η (fam.suffStat x) + fam.logNorm η) := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp]
theorem ExpFamily.density_of_notMem {m : ℕ} (fam : ExpFamily E m)
    (η : EuclideanSpace ℝ (Fin m)) {x : E} (hx : x ∉ fam.supp) :
    fam.density η x = 0 := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- Expectation `E_η[b(X)^(α - 1)] = ∫ x, b(x)^(α - 1) * f_η(x)` appearing in `\eqref{eq:three}`
and `\eqref{eq:nat}`. -/
@[expose] def expFamilyBaseExpectation {m : ℕ} (fam : ExpFamily E m) (α : ℝ)
    (η : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ x, (fam.baseMeasure x) ^ (α - 1) * fam.density η x

theorem expFamilyBaseExpectation_def {m : ℕ} (fam : ExpFamily E m) (α : ℝ)
    (η : EuclideanSpace ℝ (Fin m)) :
    expFamilyBaseExpectation fam α η =
      ∫ x, (fam.baseMeasure x) ^ (α - 1) * fam.density η x := rfl

/-- **Section 2 Master Formula for Rényi Differential Cross-Entropy (`\eqref{eq:three}`)**:
for two members of `fam` with natural parameters `η₁, η₂`, setting `η_h = η₁ + (α - 1) • η₂`,
`h_α(f_{η₁}; f_{η₂}) = (A(η₁) - A(η_h) + log E_h) / (1 - α) - A(η₂)`. -/
theorem expFamily_diffRenyiCrossEntropy {m : ℕ} (fam : ExpFamily E m) {α : ℝ} (hα : α ≠ 1)
    {η₁ η₂ : EuclideanSpace ℝ (Fin m)}
    (hEh : 0 < expFamilyBaseExpectation fam α (η₁ + (α - 1) • η₂)) :
    diffRenyiCrossEntropy α (fam.density η₁) (fam.density η₂) =
      (fam.logNorm η₁ - fam.logNorm (η₁ + (α - 1) • η₂) +
        Real.log (expFamilyBaseExpectation fam α (η₁ + (α - 1) • η₂))) / (1 - α) -
        fam.logNorm η₂ := by
  set ηh := η₁ + (α - 1) • η₂
  set c := Real.exp (fam.logNorm η₁ - fam.logNorm ηh + (α - 1) * fam.logNorm η₂)
  have hc_pos : 0 < c := Real.exp_pos _
  have hpoint : ∀ x : E,
      fam.density η₁ x * (fam.density η₂ x) ^ (α - 1) =
        c * ((fam.baseMeasure x) ^ (α - 1) * fam.density ηh x) := by
    intro x
    by_cases hx : x ∈ fam.supp
    · simp only [fam.density_of_mem _ hx]
      have hb : 0 ≤ fam.baseMeasure x := fam.baseMeasure_nonneg x hx
      rw [Real.mul_rpow hb (Real.exp_pos _).le, ← Real.exp_mul]
      have hinner : inner ℝ ηh (fam.suffStat x) =
          inner ℝ η₁ (fam.suffStat x) + (α - 1) * inner ℝ η₂ (fam.suffStat x) := by
        simp [ηh, inner_add_left, inner_smul_left]
      dsimp only [c]
      calc fam.baseMeasure x * Real.exp (inner ℝ η₁ (fam.suffStat x) + fam.logNorm η₁) *
              ((fam.baseMeasure x) ^ (α - 1) *
                Real.exp ((inner ℝ η₂ (fam.suffStat x) + fam.logNorm η₂) * (α - 1)))
          = (fam.baseMeasure x) ^ (α - 1) * fam.baseMeasure x *
              (Real.exp (inner ℝ η₁ (fam.suffStat x) + fam.logNorm η₁) *
                Real.exp ((inner ℝ η₂ (fam.suffStat x) + fam.logNorm η₂) * (α - 1))) := by ring
        _ = (fam.baseMeasure x) ^ (α - 1) * fam.baseMeasure x *
              Real.exp (fam.logNorm η₁ - fam.logNorm ηh + (α - 1) * fam.logNorm η₂ +
                (inner ℝ ηh (fam.suffStat x) + fam.logNorm ηh)) := by
            rw [← Real.exp_add, hinner]; congr 2; ring
        _ = Real.exp (fam.logNorm η₁ - fam.logNorm ηh + (α - 1) * fam.logNorm η₂) *
              ((fam.baseMeasure x) ^ (α - 1) *
                (fam.baseMeasure x *
                  Real.exp (inner ℝ ηh (fam.suffStat x) + fam.logNorm ηh))) := by
            rw [Real.exp_add]; ring
    · simp [fam.density_of_notMem _ hx, Real.zero_rpow (sub_ne_zero.mpr hα)]
  rw [diffRenyiCrossEntropy_of_ne_one hα]
  have hint_eq : (∫ x, fam.density η₁ x * (fam.density η₂ x) ^ (α - 1)) =
      c * expFamilyBaseExpectation fam α ηh := by
    simp_rw [hpoint]
    rw [integral_const_mul, expFamilyBaseExpectation_def]
  rw [hint_eq, Real.log_mul hc_pos.ne' hEh.ne', Real.log_exp]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  field_simp [h1α]
  ring

/-- **Section 2 Master Formula for Natural Rényi Differential Cross-Entropy (`\eqref{eq:nat}`)**:
for `0 < α`, `α ≠ 1`, and two members of `fam` with natural parameters `η₁, η₂`, setting
`η_α = α • η₁ + (1 - α) • η₂`,
`h̃_α(f_{η₁}; f_{η₂}) = (A(η_α) - A(α • η₁) + log E_α) / (1 - α) - A(η₂)`. -/
theorem expFamily_diffNaturalRenyiCrossEntropy {m : ℕ} (fam : ExpFamily E m)
    {α : ℝ} (hα0 : 0 < α) (hα : α ≠ 1) {η₁ η₂ : EuclideanSpace ℝ (Fin m)}
    (hηα : α • η₁ + (1 - α) • η₂ ∈ fam.paramDomain)
    (hEα : 0 < expFamilyBaseExpectation fam α (α • η₁)) :
    diffNaturalRenyiCrossEntropy α (fam.density η₁) (fam.density η₂) =
      (fam.logNorm (α • η₁ + (1 - α) • η₂) - fam.logNorm (α • η₁) +
        Real.log (expFamilyBaseExpectation fam α (α • η₁))) / (1 - α) -
        fam.logNorm η₂ := by
  set ηα := α • η₁ + (1 - α) • η₂
  set cD := Real.exp (α * fam.logNorm η₁ + (1 - α) * fam.logNorm η₂ - fam.logNorm ηα)
  have hcD_pos : 0 < cD := Real.exp_pos _
  have hpointD : ∀ x : E,
      (fam.density η₁ x) ^ α * (fam.density η₂ x) ^ (1 - α) = cD * fam.density ηα x := by
    intro x
    by_cases hx : x ∈ fam.supp
    · simp only [fam.density_of_mem _ hx]
      have hb : 0 ≤ fam.baseMeasure x := fam.baseMeasure_nonneg x hx
      rw [Real.mul_rpow hb (Real.exp_pos _).le, Real.mul_rpow hb (Real.exp_pos _).le,
        ← Real.exp_mul, ← Real.exp_mul]
      have hinner : inner ℝ ηα (fam.suffStat x) =
          α * inner ℝ η₁ (fam.suffStat x) + (1 - α) * inner ℝ η₂ (fam.suffStat x) := by
        simp [ηα, inner_add_left, inner_smul_left]
      by_cases hbx : fam.baseMeasure x = 0
      · simp [hbx, Real.zero_rpow hα0.ne']
      · have hbpos : 0 < fam.baseMeasure x := lt_of_le_of_ne hb (Ne.symm hbx)
        have hbpow : (fam.baseMeasure x) ^ α * (fam.baseMeasure x) ^ (1 - α) =
            fam.baseMeasure x := by
          rw [← Real.rpow_add hbpos, add_sub_cancel, Real.rpow_one]
        dsimp only [cD]
        calc (fam.baseMeasure x) ^ α *
                Real.exp ((inner ℝ η₁ (fam.suffStat x) + fam.logNorm η₁) * α) *
                ((fam.baseMeasure x) ^ (1 - α) *
                  Real.exp ((inner ℝ η₂ (fam.suffStat x) + fam.logNorm η₂) * (1 - α)))
            = ((fam.baseMeasure x) ^ α * (fam.baseMeasure x) ^ (1 - α)) *
                (Real.exp ((inner ℝ η₁ (fam.suffStat x) + fam.logNorm η₁) * α) *
                  Real.exp ((inner ℝ η₂ (fam.suffStat x) + fam.logNorm η₂) * (1 - α))) := by ring
          _ = fam.baseMeasure x *
                Real.exp (α * fam.logNorm η₁ + (1 - α) * fam.logNorm η₂ - fam.logNorm ηα +
                  (inner ℝ ηα (fam.suffStat x) + fam.logNorm ηα)) := by
              rw [hbpow, ← Real.exp_add, hinner]; congr 2; ring
          _ = Real.exp (α * fam.logNorm η₁ + (1 - α) * fam.logNorm η₂ - fam.logNorm ηα) *
                (fam.baseMeasure x *
                  Real.exp (inner ℝ ηα (fam.suffStat x) + fam.logNorm ηα)) := by
              rw [Real.exp_add]; ring
    · simp [fam.density_of_notMem _ hx, Real.zero_rpow hα0.ne']
  have hint_ηα : (∫ x, fam.density ηα x) = 1 := by
    have heq : fam.supp.indicator (fam.density ηα) = fam.density ηα := funext fun x ↦ by
      by_cases hx : x ∈ fam.supp <;> simp [hx]
    rw [← heq, integral_indicator fam.measurableSet_supp,
      setIntegral_congr_fun fam.measurableSet_supp fun x hx ↦ fam.density_of_mem ηα hx]
    exact fam.integral_density ηα hηα
  have hD : diffRenyiDiv α (fam.density η₁) (fam.density η₂) =
      (α * fam.logNorm η₁ + (1 - α) * fam.logNorm η₂ - fam.logNorm ηα) / (α - 1) := by
    rw [diffRenyiDiv_of_ne_one hα]
    have hintD : (∫ x, (fam.density η₁ x) ^ α * (fam.density η₂ x) ^ (1 - α)) = cD := by
      simp_rw [hpointD]
      rw [integral_const_mul, hint_ηα, mul_one]
    rw [hintD, Real.log_exp]
    ring
  set cH := Real.exp (α * fam.logNorm η₁ - fam.logNorm (α • η₁))
  have hcH_pos : 0 < cH := Real.exp_pos _
  have hpointH : ∀ x : E,
      (fam.density η₁ x) ^ α = cH * ((fam.baseMeasure x) ^ (α - 1) * fam.density (α • η₁) x) := by
    intro x
    by_cases hx : x ∈ fam.supp
    · simp only [fam.density_of_mem _ hx]
      have hb : 0 ≤ fam.baseMeasure x := fam.baseMeasure_nonneg x hx
      rw [Real.mul_rpow hb (Real.exp_pos _).le, ← Real.exp_mul]
      have hinner : inner ℝ (α • η₁) (fam.suffStat x) = α * inner ℝ η₁ (fam.suffStat x) := by
        simp [inner_smul_left]
      by_cases hbx : fam.baseMeasure x = 0
      · simp [hbx, Real.zero_rpow hα0.ne']
      · have hbpos : 0 < fam.baseMeasure x := lt_of_le_of_ne hb (Ne.symm hbx)
        have hbpow : (fam.baseMeasure x) ^ α =
            (fam.baseMeasure x) ^ (α - 1) * fam.baseMeasure x := by
          calc (fam.baseMeasure x) ^ α
              = (fam.baseMeasure x) ^ ((α - 1) + 1) := by ring_nf
            _ = (fam.baseMeasure x) ^ (α - 1) * fam.baseMeasure x := by
                rw [Real.rpow_add hbpos, Real.rpow_one]
        dsimp only [cH]
        calc (fam.baseMeasure x) ^ α *
                Real.exp ((inner ℝ η₁ (fam.suffStat x) + fam.logNorm η₁) * α)
            = (fam.baseMeasure x) ^ (α - 1) * fam.baseMeasure x *
                Real.exp (α * fam.logNorm η₁ - fam.logNorm (α • η₁) +
                  (inner ℝ (α • η₁) (fam.suffStat x) + fam.logNorm (α • η₁))) := by
              rw [hbpow, hinner]; congr 2; ring
          _ = Real.exp (α * fam.logNorm η₁ - fam.logNorm (α • η₁)) *
                ((fam.baseMeasure x) ^ (α - 1) *
                  (fam.baseMeasure x *
                    Real.exp (inner ℝ (α • η₁) (fam.suffStat x) + fam.logNorm (α • η₁)))) := by
              rw [Real.exp_add]; ring
    · simp [fam.density_of_notMem _ hx, Real.zero_rpow hα0.ne']
  have hH : InformationTheory.renyiDiffEntropy α (fam.density η₁) =
      (α * fam.logNorm η₁ - fam.logNorm (α • η₁) +
        Real.log (expFamilyBaseExpectation fam α (α • η₁))) / (1 - α) := by
    rw [InformationTheory.renyiDiffEntropy_of_ne_one hα]
    have hintH : (∫ x, (fam.density η₁ x) ^ α) = cH * expFamilyBaseExpectation fam α (α • η₁) := by
      simp_rw [hpointH]
      rw [integral_const_mul, expFamilyBaseExpectation_def]
    rw [hintH, Real.log_mul hcH_pos.ne' hEα.ne', Real.log_exp]
    ring
  rw [diffNaturalRenyiCrossEntropy_def, hD, hH]
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  field_simp [h1α, hα1]
  ring

/-- Concrete instantiation of `ExpFamily` on the exponential family `f(x) = λ exp(-λ x)` on
`Ici 0` with `b(x) = 1`, `T(x) = x`, natural parameter `η = -λ < 0`, and `A(η) = log (-η)`. -/
def exponentialExpFamily : ExpFamily ℝ 1 where
  supp := Ici 0
  measurableSet_supp := measurableSet_Ici
  baseMeasure _ := 1
  baseMeasure_nonneg _ _ := zero_le_one
  suffStat x := WithLp.toLp 2 (fun _ : Fin 1 ↦ x)
  logNorm η := Real.log (-η.ofLp 0)
  paramDomain := {η | η.ofLp 0 < 0}
  integral_density η hη := by
    have hpos : 0 < -η.ofLp 0 := neg_pos.mpr hη
    have hint := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 0) (b := -η.ofLp 0)
      zero_lt_one (by norm_num) hpos
    simp only [Real.rpow_zero, one_mul, Real.rpow_one, zero_add, div_one, Real.Gamma_one,
      mul_one, Real.rpow_neg_one] at hint
    have heq : (fun x : ℝ ↦ (1 : ℝ) *
          Real.exp (inner ℝ η (WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) + Real.log (-η.ofLp 0))) =
        fun x : ℝ ↦ (-η.ofLp 0) * Real.exp (-(-η.ofLp 0) * x) := by
      ext x
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one,
        star_trivial, one_mul]
      rw [Real.exp_add, Real.exp_log hpos]
      ring_nf
    rw [integral_Ici_eq_integral_Ioi, heq, integral_const_mul, hint, mul_inv_cancel₀ hpos.ne']

@[simp]
theorem mem_exponentialExpFamily_supp {x : ℝ} :
    x ∈ exponentialExpFamily.supp ↔ 0 ≤ x := by
  dsimp [exponentialExpFamily]; rfl

@[simp]
theorem exponentialExpFamily_baseMeasure (x : ℝ) :
    exponentialExpFamily.baseMeasure x = 1 := by
  dsimp [exponentialExpFamily]

@[simp]
theorem exponentialExpFamily_suffStat (x : ℝ) :
    exponentialExpFamily.suffStat x = WithLp.toLp 2 (fun _ : Fin 1 ↦ x) := by
  dsimp [exponentialExpFamily]

@[simp]
theorem exponentialExpFamily_logNorm (η : EuclideanSpace ℝ (Fin 1)) :
    exponentialExpFamily.logNorm η = Real.log (-η.ofLp 0) := by
  dsimp [exponentialExpFamily]

@[simp]
theorem mem_exponentialExpFamily_paramDomain {η : EuclideanSpace ℝ (Fin 1)} :
    η ∈ exponentialExpFamily.paramDomain ↔ η.ofLp 0 < 0 := by
  dsimp [exponentialExpFamily]; rfl

/-- For `exponentialExpFamily`, `b(x) = 1` on `supp`, so `E_η[b(X)^(α - 1)] = 1` for every
`η ∈ paramDomain`. -/
theorem exponentialExpFamily_baseExpectation (α : ℝ) {η : EuclideanSpace ℝ (Fin 1)}
    (hη : η ∈ exponentialExpFamily.paramDomain) :
    expFamilyBaseExpectation exponentialExpFamily α η = 1 := by
  rw [expFamilyBaseExpectation_def]
  have hcongr : (fun x : ℝ ↦ (exponentialExpFamily.baseMeasure x) ^ (α - 1) *
        exponentialExpFamily.density η x) =
      (Ici (0 : ℝ)).indicator (fun x : ℝ ↦ exponentialExpFamily.baseMeasure x *
        Real.exp (inner ℝ η (exponentialExpFamily.suffStat x) +
          exponentialExpFamily.logNorm η)) := by
    ext x
    by_cases hx : x ∈ Ici (0 : ℝ)
    · have hx_supp : x ∈ exponentialExpFamily.supp := hx
      rw [Set.indicator_of_mem hx, exponentialExpFamily.density_of_mem η hx_supp]
      change (1 : ℝ) ^ (α - 1) * _ = _
      rw [Real.one_rpow, one_mul]
    · have hx_not : x ∉ exponentialExpFamily.supp := hx
      rw [Set.indicator_of_notMem hx, exponentialExpFamily.density_of_notMem η hx_not, mul_zero]
  rw [hcongr, integral_indicator measurableSet_Ici]
  exact exponentialExpFamily.integral_density η hη

/-- Application of `expFamily_diffRenyiCrossEntropy` (`\eqref{eq:three}`) to
`exponentialExpFamily`. -/
theorem exponentialExpFamily_diffRenyiCrossEntropy {α : ℝ} (hα : α ≠ 1)
    {η₁ η₂ : EuclideanSpace ℝ (Fin 1)}
    (hηh : η₁ + (α - 1) • η₂ ∈ exponentialExpFamily.paramDomain) :
    diffRenyiCrossEntropy α (exponentialExpFamily.density η₁)
        (exponentialExpFamily.density η₂) =
      (exponentialExpFamily.logNorm η₁ - exponentialExpFamily.logNorm (η₁ + (α - 1) • η₂)) /
        (1 - α) - exponentialExpFamily.logNorm η₂ := by
  have hEh := exponentialExpFamily_baseExpectation α hηh
  rw [expFamily_diffRenyiCrossEntropy exponentialExpFamily hα (hEh.symm ▸ zero_lt_one), hEh,
    Real.log_one, add_zero]

/-- Application of `expFamily_diffNaturalRenyiCrossEntropy` (`\eqref{eq:nat}`) to
`exponentialExpFamily`. -/
theorem exponentialExpFamily_diffNaturalRenyiCrossEntropy {α : ℝ} (hα0 : 0 < α) (hα : α ≠ 1)
    {η₁ η₂ : EuclideanSpace ℝ (Fin 1)}
    (hηα : α • η₁ + (1 - α) • η₂ ∈ exponentialExpFamily.paramDomain)
    (hη1 : α • η₁ ∈ exponentialExpFamily.paramDomain) :
    diffNaturalRenyiCrossEntropy α (exponentialExpFamily.density η₁)
        (exponentialExpFamily.density η₂) =
      (exponentialExpFamily.logNorm (α • η₁ + (1 - α) • η₂) -
        exponentialExpFamily.logNorm (α • η₁)) / (1 - α) -
        exponentialExpFamily.logNorm η₂ := by
  have hEα := exponentialExpFamily_baseExpectation α hη1
  rw [expFamily_diffNaturalRenyiCrossEntropy exponentialExpFamily hα0 hα hηα
      (hEα.symm ▸ zero_lt_one), hEα, Real.log_one, add_zero]

end ExponentialFamily

end Papers.arxiv_2208_06983
