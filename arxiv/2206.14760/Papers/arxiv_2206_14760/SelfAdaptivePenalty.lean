module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Kaucic, Filippo Piccotto,
   Gabriele Sbaiz, Giorgio Valentinuz, "A hybrid level-based learning swarm algorithm with
   mutation operator for solving large-scale cardinality-constrained portfolio optimization
   problems", arXiv:2206.14760 (v1), https://arxiv.org/abs/2206.14760. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_14760.Defs

import Mathlib.Algebra.Order.Star.Real

/-!
# Self-Adaptive Turnover Penalty and Global/Swarm Equivalence

Formalization of Section 3.3 (`ArXiv_KPS.tex:541-574`, Eq. (3.20) and Proposition 3.8) of
Kaucic, Piccotto, Sbaiz, and Valentinuz (`arXiv:2206.14760v1`):

1. **Swarm-normalized objective, violation, and self-adaptive penalty (Eq. (3.20))**:
   `swarmMinObj`, `swarmMaxObj`, `normObj` ($\hat{f}$), `swarmMaxViol` ($\psi^{max}$),
   `normViolation` ($\Psi$), `feasibilityRatio` ($R_f$), and `selfAdaptivePenalty` ($F$).
2. **Sharp global and within-swarm equivalence theorems**:
   - `prop_selfAdaptivePenalty_global_equiv`: when `swarmMinObj f pop < swarmMaxObj f pop`,
     `0 < swarmMaxViol x₀ tr pop`, and the swarm contains a turnover-feasible reference member in
     `cardBoxSimplexSet K l u` (`R_f > 0`), minimizing `selfAdaptivePenalty` globally over
     `cardBoxSimplexSet K l u` is strictly equivalent to minimizing `f` over
     `{x ∈ cardBoxSimplexSet K l u | SatisfiesTurnover x₀ tr x}`.
   - `prop_selfAdaptivePenalty_swarm_equiv`: restricted to the swarm `pop` itself, equivalence
     holds under `swarmMinObj f pop < swarmMaxObj f pop` and existence of a feasible swarm member
     even when `swarmMaxViol x₀ tr pop = 0`.
3. **Boundary counterexamples showing necessity of $R_f > 0$ and $\psi^{max} > 0$ globally**:
   - `erratum_selfAdaptivePenalty_zero_Rf`: when no swarm particle is turnover-feasible ($R_f = 0$,
     $f(\check{\vec z}) = f^{max}$), an infeasible swarm particle can globally minimize $F$ over all
     of `cardBoxSimplexSet Kstar l u` while every turnover-feasible portfolio has strictly larger
     $F$.
   - `erratum_selfAdaptivePenalty_zero_psiMax`: when all swarm particles are turnover-feasible
     ($\psi^{max} = 0$, $R_f = 1$), $\Psi(y) = 0$ identically, so an out-of-swarm infeasible
     portfolio $y \in \mathcal{B}$ with $f(y) \le f(\check{\vec z})$ can also globally minimize $F$
     over all of `cardBoxSimplexSet Kstar l u`.

## Main declarations

- `Papers.arxiv_2206_14760.swarmMinObj`, `Papers.arxiv_2206_14760.swarmMaxObj`,
  `Papers.arxiv_2206_14760.normObj`, `Papers.arxiv_2206_14760.swarmMaxViol`,
  `Papers.arxiv_2206_14760.normViolation`, `Papers.arxiv_2206_14760.feasibilityRatio`,
  `Papers.arxiv_2206_14760.selfAdaptivePenalty`
- `Papers.arxiv_2206_14760.prop_selfAdaptivePenalty_global_equiv`,
  `Papers.arxiv_2206_14760.prop_selfAdaptivePenalty_swarm_equiv`
- `Papers.arxiv_2206_14760.erratum_selfAdaptivePenalty_zero_Rf`,
  `Papers.arxiv_2206_14760.erratum_selfAdaptivePenalty_zero_psiMax`

## Source correspondence

- `ArXiv_KPS.tex` (`arXiv:2206.14760v1`), Section 3.3 (ll. 541–574):
  - Normalized objective $\hat{f}$ and violation $\Psi$ (ll. 543–558):
    `Papers.arxiv_2206_14760.swarmMinObj`, `Papers.arxiv_2206_14760.swarmMaxObj`,
    `Papers.arxiv_2206_14760.normObj`, `Papers.arxiv_2206_14760.swarmMaxViol`,
    `Papers.arxiv_2206_14760.normViolation`, `Papers.arxiv_2206_14760.feasibilityRatio`
  - Eq. (3.20) (ll. 560–568): `Papers.arxiv_2206_14760.selfAdaptivePenalty`
  - Unlabelled Proposition 3.8 (ll. 570–574):
    `Papers.arxiv_2206_14760.prop_selfAdaptivePenalty_global_equiv`,
    `Papers.arxiv_2206_14760.prop_selfAdaptivePenalty_swarm_equiv`,
    `Papers.arxiv_2206_14760.erratum_selfAdaptivePenalty_zero_Rf`,
    `Papers.arxiv_2206_14760.erratum_selfAdaptivePenalty_zero_psiMax`

## Formalization Notes

See `README.md#formalization-notes` (Item 4) for boundary discrepancies ($R_f = 0$ and
$\psi^{max} = 0$), compiling counterexamples, and repaired global/swarm equivalence theorems.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2206_14760

section SelfAdaptivePenalty

variable {n m : ℕ}

/-- Minimum objective value $f^{min} = \min_{p} f(\check{x}^p)$ across a finite swarm indexed by
`Fin m` (guarded to `0` when `m = 0`). -/
@[nolint defsWithUnderscore]
noncomputable def swarmMinObj (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (pop : Fin m → EuclideanSpace ℝ (Fin n)) : ℝ :=
  if hm : 0 < m then
    Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun p ↦ f (pop p))
  else 0

lemma swarmMinObj_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (pop : Fin m → EuclideanSpace ℝ (Fin n)) :
    swarmMinObj f pop =
      if hm : 0 < m then
        Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun p ↦ f (pop p))
      else 0 := by rfl

lemma swarmMinObj_le {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {pop : Fin m → EuclideanSpace ℝ (Fin n)} (p : Fin m) :
    swarmMinObj f pop ≤ f (pop p) := by
  have hm : 0 < m := Fin.pos p
  simp only [swarmMinObj_def, hm, ↓reduceDIte]
  exact Finset.inf'_le (fun q ↦ f (pop q)) (Finset.mem_univ p)

/-- Maximum objective value $f^{max} = \max_{p} f(\check{x}^p)$ across a finite swarm indexed by
`Fin m` (guarded to `0` when `m = 0`). -/
@[nolint defsWithUnderscore]
noncomputable def swarmMaxObj (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (pop : Fin m → EuclideanSpace ℝ (Fin n)) : ℝ :=
  if hm : 0 < m then
    Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun p ↦ f (pop p))
  else 0

lemma swarmMaxObj_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (pop : Fin m → EuclideanSpace ℝ (Fin n)) :
    swarmMaxObj f pop =
      if hm : 0 < m then
        Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun p ↦ f (pop p))
      else 0 := by rfl

lemma le_swarmMaxObj {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {pop : Fin m → EuclideanSpace ℝ (Fin n)} (p : Fin m) :
    f (pop p) ≤ swarmMaxObj f pop := by
  have hm : 0 < m := Fin.pos p
  simp only [swarmMaxObj_def, hm, ↓reduceDIte]
  exact Finset.le_sup' (fun q ↦ f (pop q)) (Finset.mem_univ p)

lemma swarmMinObj_le_swarmMaxObj (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (pop : Fin m → EuclideanSpace ℝ (Fin n)) :
    swarmMinObj f pop ≤ swarmMaxObj f pop := by
  by_cases hm : 0 < m
  · let p₀ : Fin m := ⟨0, hm⟩
    exact (swarmMinObj_le p₀).trans (le_swarmMaxObj p₀)
  · simp [swarmMinObj_def, swarmMaxObj_def, hm]

/-- Normalized objective $\hat{f}(x) = (f(x) - f^{min}) / (f^{max} - f^{min})$, guarded to `0`
when `fMax ≤ fMin`. -/
@[nolint defsWithUnderscore]
noncomputable def normObj (fMin fMax fx : ℝ) : ℝ :=
  if fMax ≤ fMin then 0 else (fx - fMin) / (fMax - fMin)

lemma normObj_def (fMin fMax fx : ℝ) :
    normObj fMin fMax fx = if fMax ≤ fMin then 0 else (fx - fMin) / (fMax - fMin) := by rfl

lemma normObj_eq_div {fMin fMax : ℝ} (h : fMin < fMax) (fx : ℝ) :
    normObj fMin fMax fx = (fx - fMin) / (fMax - fMin) := by
  simp [normObj_def, not_le.mpr h]

lemma normObj_mem_Icc {fMin fMax fx : ℝ} (hlo : fMin ≤ fx) (hhi : fx ≤ fMax) :
    normObj fMin fMax fx ∈ Set.Icc 0 1 := by
  by_cases hle : fMax ≤ fMin
  · simp [normObj_def, hle]
  · have hlt : fMin < fMax := not_le.mp hle
    rw [normObj_eq_div hlt]
    refine ⟨div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hlt).le, ?_⟩
    exact (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hhi fMin)

lemma normObj_lt_normObj_iff {fMin fMax : ℝ} (h : fMin < fMax) {fx fy : ℝ} :
    normObj fMin fMax fx < normObj fMin fMax fy ↔ fx < fy := by
  rw [normObj_eq_div h, normObj_eq_div h]
  have hden : 0 < fMax - fMin := sub_pos.mpr h
  rw [div_lt_div_iff_of_pos_right hden]
  constructor <;> intro hxy <;> linarith

lemma normObj_le_normObj_iff {fMin fMax : ℝ} (h : fMin < fMax) {fx fy : ℝ} :
    normObj fMin fMax fx ≤ normObj fMin fMax fy ↔ fx ≤ fy := by
  rw [normObj_eq_div h, normObj_eq_div h]
  have hden : 0 < fMax - fMin := sub_pos.mpr h
  rw [div_le_div_iff_of_pos_right hden]
  constructor <;> intro hxy <;> linarith

/-- Maximum positive turnover violation $\psi^{max} = \max_p \max(\psi(\check{x}^p), 0)$ across a
finite swarm (`0` iff all swarm members satisfy `SatisfiesTurnover`). -/
@[nolint defsWithUnderscore]
noncomputable def swarmMaxViol (x₀ : EuclideanSpace ℝ (Fin n)) (tr : ℝ)
    (pop : Fin m → EuclideanSpace ℝ (Fin n)) : ℝ :=
  if hm : 0 < m then
    Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun p ↦ max (turnoverExcess x₀ tr (pop p)) 0)
  else 0

lemma swarmMaxViol_def (x₀ : EuclideanSpace ℝ (Fin n)) (tr : ℝ)
    (pop : Fin m → EuclideanSpace ℝ (Fin n)) :
    swarmMaxViol x₀ tr pop =
      if hm : 0 < m then
        Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
          (fun p ↦ max (turnoverExcess x₀ tr (pop p)) 0)
      else 0 := by rfl

lemma swarmMaxViol_nonneg (x₀ : EuclideanSpace ℝ (Fin n)) (tr : ℝ)
    (pop : Fin m → EuclideanSpace ℝ (Fin n)) :
    0 ≤ swarmMaxViol x₀ tr pop := by
  by_cases hm : 0 < m
  · let p₀ : Fin m := ⟨0, hm⟩
    simp only [swarmMaxViol_def, hm, ↓reduceDIte]
    exact (le_max_right _ 0).trans (Finset.le_sup' (fun p ↦ max (turnoverExcess x₀ tr (pop p)) 0)
      (Finset.mem_univ p₀))
  · simp [swarmMaxViol_def, hm]

lemma le_swarmMaxViol {x₀ : EuclideanSpace ℝ (Fin n)} {tr : ℝ}
    {pop : Fin m → EuclideanSpace ℝ (Fin n)} (p : Fin m) :
    max (turnoverExcess x₀ tr (pop p)) 0 ≤ swarmMaxViol x₀ tr pop := by
  have hm : 0 < m := Fin.pos p
  simp only [swarmMaxViol_def, hm, ↓reduceDIte]
  exact Finset.le_sup' (fun q ↦ max (turnoverExcess x₀ tr (pop q)) 0) (Finset.mem_univ p)

/-- Normalized turnover violation $\Psi(x) = \max\{\psi(x), 0\} / \psi^{max}$ if `0 < psiMax` and
`0` otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def normViolation (psiMax psiX : ℝ) : ℝ :=
  if 0 < psiMax then max psiX 0 / psiMax else 0

lemma normViolation_def (psiMax psiX : ℝ) :
    normViolation psiMax psiX = if 0 < psiMax then max psiX 0 / psiMax else 0 := by rfl

lemma normViolation_nonneg (psiMax psiX : ℝ) : 0 ≤ normViolation psiMax psiX := by
  by_cases h : 0 < psiMax
  · simp only [normViolation_def, h, ↓reduceIte]
    exact div_nonneg (le_max_right _ _) h.le
  · simp only [normViolation_def, h, ↓reduceIte, le_rfl]

lemma normViolation_pos {psiMax psiX : ℝ} (hmax : 0 < psiMax) (hpsi : 0 < psiX) :
    0 < normViolation psiMax psiX := by
  simp only [normViolation_def, hmax, ↓reduceIte]
  exact div_pos (lt_of_lt_of_le hpsi (le_max_left _ _)) hmax

lemma normViolation_le_one {psiMax psiX : ℝ} (h : max psiX 0 ≤ psiMax) :
    normViolation psiMax psiX ≤ 1 := by
  by_cases hmax : 0 < psiMax
  · simp only [normViolation_def, hmax, ↓reduceIte]
    exact (div_le_one hmax).mpr h
  · simp [normViolation_def, hmax]

/-- Swarm feasibility ratio $R_f \in [0, 1]$ measuring the fraction of swarm members satisfying
`turnoverExcess x₀ tr (pop p) ≤ 0`. -/
@[nolint defsWithUnderscore]
noncomputable def feasibilityRatio (x₀ : EuclideanSpace ℝ (Fin n)) (tr : ℝ)
    (pop : Fin m → EuclideanSpace ℝ (Fin n)) : ℝ :=
  if m = 0 then 0
  else ((Finset.univ.filter fun p : Fin m ↦ turnoverExcess x₀ tr (pop p) ≤ 0).card : ℝ) / m

lemma feasibilityRatio_def (x₀ : EuclideanSpace ℝ (Fin n)) (tr : ℝ)
    (pop : Fin m → EuclideanSpace ℝ (Fin n)) :
    feasibilityRatio x₀ tr pop =
      if m = 0 then 0
      else ((Finset.univ.filter fun p : Fin m ↦ turnoverExcess x₀ tr (pop p) ≤ 0).card : ℝ) / m :=
  by rfl

lemma feasibilityRatio_mem_Icc (x₀ : EuclideanSpace ℝ (Fin n)) (tr : ℝ)
    (pop : Fin m → EuclideanSpace ℝ (Fin n)) :
    feasibilityRatio x₀ tr pop ∈ Set.Icc 0 1 := by
  classical
  by_cases hm : m = 0
  · simp [feasibilityRatio_def, hm]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    simp only [feasibilityRatio_def, hm, ↓reduceIte]
    refine ⟨div_nonneg (Nat.cast_nonneg _) hm_pos.le, (div_le_one hm_pos).mpr ?_⟩
    have hcard : (Finset.univ.filter fun p : Fin m ↦ turnoverExcess x₀ tr (pop p) ≤ 0).card ≤ m :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)
    exact_mod_cast hcard

lemma feasibilityRatio_pos_of_exists_feasible {x₀ : EuclideanSpace ℝ (Fin n)} {tr : ℝ}
    {pop : Fin m → EuclideanSpace ℝ (Fin n)} (hfeas : ∃ p, turnoverExcess x₀ tr (pop p) ≤ 0) :
    0 < feasibilityRatio x₀ tr pop := by
  classical
  obtain ⟨p, hp⟩ := hfeas
  have hm_ne : m ≠ 0 := (Fin.pos p).ne'
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Fin.pos p)
  simp only [feasibilityRatio_def, hm_ne, ↓reduceIte]
  refine div_pos ?_ hm_pos
  exact_mod_cast Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩

/-- Self-adaptive piecewise penalty $F(x)$ combining normalized objective `normObj`, feasibility
ratio `rfRatio`, normalized turnover violation `normViolation`, and incumbent objective `fRef`. -/
@[nolint defsWithUnderscore]
noncomputable def selfAdaptivePenalty (fMin fMax psiMax rfRatio fRef : ℝ)
    (fx psiX : ℝ) : ℝ :=
  if psiX ≤ 0 then normObj fMin fMax fx
  else if fx ≤ fRef then normObj fMin fMax fRef + rfRatio * normViolation psiMax psiX
  else normObj fMin fMax fx + rfRatio * normViolation psiMax psiX

lemma selfAdaptivePenalty_def (fMin fMax psiMax rfRatio fRef fx psiX : ℝ) :
    selfAdaptivePenalty fMin fMax psiMax rfRatio fRef fx psiX =
      if psiX ≤ 0 then normObj fMin fMax fx
      else if fx ≤ fRef then normObj fMin fMax fRef + rfRatio * normViolation psiMax psiX
      else normObj fMin fMax fx + rfRatio * normViolation psiMax psiX := by rfl

lemma selfAdaptivePenalty_feasible_eq_normObj {fMin fMax psiMax rfRatio fRef fx psiX : ℝ}
    (hfeas : psiX ≤ 0) :
    selfAdaptivePenalty fMin fMax psiMax rfRatio fRef fx psiX = normObj fMin fMax fx := by
  simp [selfAdaptivePenalty_def, hfeas]

lemma selfAdaptivePenalty_infeasible_le_eq {fMin fMax psiMax rfRatio fRef fx psiX : ℝ}
    (hinf : 0 < psiX) (hle : fx ≤ fRef) :
    selfAdaptivePenalty fMin fMax psiMax rfRatio fRef fx psiX =
      normObj fMin fMax fRef + rfRatio * normViolation psiMax psiX := by
  simp [selfAdaptivePenalty_def, not_le.mpr hinf, hle]

lemma selfAdaptivePenalty_infeasible_gt_eq {fMin fMax psiMax rfRatio fRef fx psiX : ℝ}
    (hinf : 0 < psiX) (hgt : fRef < fx) :
    selfAdaptivePenalty fMin fMax psiMax rfRatio fRef fx psiX =
      normObj fMin fMax fx + rfRatio * normViolation psiMax psiX := by
  simp [selfAdaptivePenalty_def, not_le.mpr hinf, not_le.mpr hgt]

lemma selfAdaptivePenalty_le_of_feasible_le {fMin fMax psiMax rfRatio fRef fx fy psiX psiY : ℝ}
    (hspan : fMin < fMax) (hx : psiX ≤ 0) (hy : psiY ≤ 0) :
    selfAdaptivePenalty fMin fMax psiMax rfRatio fRef fx psiX ≤
      selfAdaptivePenalty fMin fMax psiMax rfRatio fRef fy psiY ↔ fx ≤ fy := by
  rw [selfAdaptivePenalty_feasible_eq_normObj hx, selfAdaptivePenalty_feasible_eq_normObj hy,
    normObj_le_normObj_iff hspan]

/-- Whenever `fMin < fMax`, `0 < psiMax`, and `0 < rfRatio`, any feasible point (`psiX ≤ 0`) whose
objective is at most `fRef` has strictly smaller `selfAdaptivePenalty` than every infeasible point
(`0 < psiY`). -/
theorem selfAdaptivePenalty_feasible_lt_infeasible_of_incumbent
    {fMin fMax psiMax rfRatio fRef fx fy psiX psiY : ℝ}
    (hspan : fMin < fMax) (hpsiMax : 0 < psiMax) (hrf : 0 < rfRatio)
    (hx_feas : psiX ≤ 0) (hx_ref : fx ≤ fRef) (hy_inf : 0 < psiY) :
    selfAdaptivePenalty fMin fMax psiMax rfRatio fRef fx psiX <
      selfAdaptivePenalty fMin fMax psiMax rfRatio fRef fy psiY := by
  rw [selfAdaptivePenalty_feasible_eq_normObj hx_feas]
  have hviol : 0 < rfRatio * normViolation psiMax psiY :=
    mul_pos hrf (normViolation_pos hpsiMax hy_inf)
  by_cases hle : fy ≤ fRef
  · rw [selfAdaptivePenalty_infeasible_le_eq hy_inf hle]
    have hnorm : normObj fMin fMax fx ≤ normObj fMin fMax fRef :=
      (normObj_le_normObj_iff hspan).mpr hx_ref
    linarith
  · rw [selfAdaptivePenalty_infeasible_gt_eq hy_inf (not_le.mp hle)]
    have hnorm : normObj fMin fMax fx < normObj fMin fMax fy :=
      (normObj_lt_normObj_iff hspan).mpr (hx_ref.trans_lt (not_le.mp hle))
    linarith

/-- Global optimization equivalence over `cardBoxSimplexSet K l u`: when
`swarmMinObj f pop < swarmMaxObj f pop`, `0 < swarmMaxViol x₀ tr pop`, and the swarm contains a
turnover-feasible reference point `pop pRef ∈ cardBoxSimplexSet K l u` with `f (pop pRef) = fRef`,
a portfolio `xStar ∈ cardBoxSimplexSet K l u` globally minimizes `selfAdaptivePenalty` over
`cardBoxSimplexSet K l u` iff `xStar` satisfies `SatisfiesTurnover x₀ tr xStar` and minimizes `f`
over all turnover-feasible portfolios in `cardBoxSimplexSet K l u`. -/
theorem prop_selfAdaptivePenalty_global_equiv
    {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (K : Finset (Fin n)) (l u : Fin n → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (tr : ℝ)
    (pop : Fin m → EuclideanSpace ℝ (Fin n))
    (hspan : swarmMinObj f pop < swarmMaxObj f pop)
    (hpsi : 0 < swarmMaxViol x₀ tr pop)
    (fRef : ℝ)
    (hRef : ∃ pRef : Fin m, pop pRef ∈ cardBoxSimplexSet K l u ∧
      SatisfiesTurnover x₀ tr (pop pRef) ∧ f (pop pRef) = fRef)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    (xStar ∈ cardBoxSimplexSet K l u ∧
      ∀ y ∈ cardBoxSimplexSet K l u,
        selfAdaptivePenalty (swarmMinObj f pop) (swarmMaxObj f pop) (swarmMaxViol x₀ tr pop)
          (feasibilityRatio x₀ tr pop) fRef (f xStar) (turnoverExcess x₀ tr xStar) ≤
        selfAdaptivePenalty (swarmMinObj f pop) (swarmMaxObj f pop) (swarmMaxViol x₀ tr pop)
          (feasibilityRatio x₀ tr pop) fRef (f y) (turnoverExcess x₀ tr y)) ↔
    (xStar ∈ cardBoxSimplexSet K l u ∧ SatisfiesTurnover x₀ tr xStar ∧
      ∀ x ∈ cardBoxSimplexSet K l u, SatisfiesTurnover x₀ tr x → f xStar ≤ f x) := by
  obtain ⟨pRef, hpRef_mem, hpRef_turn, hpRef_eq⟩ := hRef
  have hpRef_le : turnoverExcess x₀ tr (pop pRef) ≤ 0 := by
    rwa [satisfiesTurnover_def] at hpRef_turn
  have hrf : 0 < feasibilityRatio x₀ tr pop :=
    feasibilityRatio_pos_of_exists_feasible ⟨pRef, hpRef_le⟩
  constructor
  · rintro ⟨hxStar, hmin⟩
    by_cases hx_feas : turnoverExcess x₀ tr xStar ≤ 0
    · refine ⟨hxStar, by rwa [satisfiesTurnover_def], fun x hx hx_turn ↦ ?_⟩
      have hx_le : turnoverExcess x₀ tr x ≤ 0 := by
        rwa [satisfiesTurnover_def] at hx_turn
      exact (selfAdaptivePenalty_le_of_feasible_le hspan hx_feas hx_le).mp (hmin x hx)
    · have hx_inf : 0 < turnoverExcess x₀ tr xStar := not_le.mp hx_feas
      have hlt := selfAdaptivePenalty_feasible_lt_infeasible_of_incumbent
        (fMin := swarmMinObj f pop) (fMax := swarmMaxObj f pop) (fy := f xStar)
        hspan hpsi hrf hpRef_le hpRef_eq.le hx_inf
      exact (not_le_of_gt hlt (hmin (pop pRef) hpRef_mem)).elim
  · rintro ⟨hxStar, hx_turn, hx_min⟩
    refine ⟨hxStar, fun y hy ↦ ?_⟩
    have hx_feas : turnoverExcess x₀ tr xStar ≤ 0 := by
      rwa [satisfiesTurnover_def] at hx_turn
    have hx_ref : f xStar ≤ fRef := hpRef_eq ▸ hx_min (pop pRef) hpRef_mem hpRef_turn
    by_cases hy_feas : turnoverExcess x₀ tr y ≤ 0
    · have hy_turn : SatisfiesTurnover x₀ tr y := by
        rwa [satisfiesTurnover_def]
      exact (selfAdaptivePenalty_le_of_feasible_le hspan hx_feas hy_feas).mpr (hx_min y hy hy_turn)
    · exact (selfAdaptivePenalty_feasible_lt_infeasible_of_incumbent hspan hpsi hrf
        hx_feas hx_ref (not_le.mp hy_feas)).le

/-- Within-swarm equivalence for `selfAdaptivePenalty`: when `swarmMinObj f pop < swarmMaxObj f pop`
and `fRef` is the best turnover-feasible swarm objective (`R_f > 0`), a swarm member `pStar`
minimizes `selfAdaptivePenalty` across `pop` iff `pop pStar` satisfies `SatisfiesTurnover` and
minimizes `f` across all turnover-feasible swarm members (holding even when `swarmMaxViol = 0`). -/
theorem prop_selfAdaptivePenalty_swarm_equiv
    {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (tr : ℝ)
    (pop : Fin m → EuclideanSpace ℝ (Fin n))
    (hspan : swarmMinObj f pop < swarmMaxObj f pop)
    (fRef : ℝ)
    (hRef : ∃ pRef : Fin m, turnoverExcess x₀ tr (pop pRef) ≤ 0 ∧
      f (pop pRef) = fRef ∧
      ∀ q : Fin m, turnoverExcess x₀ tr (pop q) ≤ 0 → fRef ≤ f (pop q))
    (pStar : Fin m) :
    (∀ q : Fin m,
      selfAdaptivePenalty (swarmMinObj f pop) (swarmMaxObj f pop) (swarmMaxViol x₀ tr pop)
        (feasibilityRatio x₀ tr pop) fRef (f (pop pStar)) (turnoverExcess x₀ tr (pop pStar)) ≤
      selfAdaptivePenalty (swarmMinObj f pop) (swarmMaxObj f pop) (swarmMaxViol x₀ tr pop)
        (feasibilityRatio x₀ tr pop) fRef (f (pop q)) (turnoverExcess x₀ tr (pop q))) ↔
    (turnoverExcess x₀ tr (pop pStar) ≤ 0 ∧
      ∀ q : Fin m, turnoverExcess x₀ tr (pop q) ≤ 0 → f (pop pStar) ≤ f (pop q)) := by
  obtain ⟨pRef, hpRef_feas, hpRef_eq, _⟩ := hRef
  have hrf : 0 < feasibilityRatio x₀ tr pop :=
    feasibilityRatio_pos_of_exists_feasible ⟨pRef, hpRef_feas⟩
  set fMin := swarmMinObj f pop
  set fMax := swarmMaxObj f pop
  set psiMax := swarmMaxViol x₀ tr pop
  set rfRatio := feasibilityRatio x₀ tr pop
  constructor
  · intro hmin
    by_cases hpStar_feas : turnoverExcess x₀ tr (pop pStar) ≤ 0
    · refine ⟨hpStar_feas, fun q hq ↦ ?_⟩
      exact (selfAdaptivePenalty_le_of_feasible_le hspan hpStar_feas hq).mp (hmin q)
    · have hpStar_inf : 0 < turnoverExcess x₀ tr (pop pStar) := not_le.mp hpStar_feas
      have hpsi_pos : 0 < psiMax := by
        have h1 : turnoverExcess x₀ tr (pop pStar) ≤ max (turnoverExcess x₀ tr (pop pStar)) 0 :=
          le_max_left _ _
        exact lt_of_lt_of_le (hpStar_inf.trans_le h1) (le_swarmMaxViol pStar)
      have hlt : selfAdaptivePenalty fMin fMax psiMax rfRatio fRef (f (pop pRef))
            (turnoverExcess x₀ tr (pop pRef)) <
          selfAdaptivePenalty fMin fMax psiMax rfRatio fRef (f (pop pStar))
            (turnoverExcess x₀ tr (pop pStar)) :=
        selfAdaptivePenalty_feasible_lt_infeasible_of_incumbent hspan hpsi_pos hrf
          hpRef_feas hpRef_eq.le hpStar_inf
      exact (not_le_of_gt hlt (hmin pRef)).elim
  · rintro ⟨hpStar_feas, hpStar_min⟩ q
    by_cases hq_feas : turnoverExcess x₀ tr (pop q) ≤ 0
    · exact (selfAdaptivePenalty_le_of_feasible_le hspan hpStar_feas hq_feas).mpr
        (hpStar_min q hq_feas)
    · have hq_inf : 0 < turnoverExcess x₀ tr (pop q) := not_le.mp hq_feas
      have hpsi_pos : 0 < psiMax := by
        have h1 : turnoverExcess x₀ tr (pop q) ≤ max (turnoverExcess x₀ tr (pop q)) 0 :=
          le_max_left _ _
        exact lt_of_lt_of_le (hq_inf.trans_le h1) (le_swarmMaxViol q)
      have hstar_eq_ref : f (pop pStar) ≤ fRef := by
        have h1 : f (pop pStar) ≤ f (pop pRef) := hpStar_min pRef hpRef_feas
        linarith [hpRef_eq]
      exact (selfAdaptivePenalty_feasible_lt_infeasible_of_incumbent hspan hpsi_pos hrf
        hpStar_feas hstar_eq_ref hq_inf).le

/-- Witness on `EuclideanSpace ℝ (Fin 2)` (`C.PosDef`, `0 < l_i < u_i ≤ 1`, `tr = 1 / 5`) showing
necessity of `0 < feasibilityRatio` for global optimization equivalence: when no swarm particle is
turnover-feasible (`feasibilityRatio = 0`, `fRef = swarmMaxObj`), the turnover-infeasible particle
`pop 0` globally minimizes `selfAdaptivePenalty` over all of `cardBoxSimplexSet Kstar l u` while
every turnover-feasible portfolio in `cardBoxSimplexSet Kstar l u` has strictly larger penalty. -/
theorem erratum_selfAdaptivePenalty_zero_Rf :
    ∃ (mu l u : Fin 2 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (Kstar : Finset (Fin 2))
      (pop : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      C.PosDef ∧
      (∀ i, 0 < l i ∧ l i < u i ∧ u i ≤ 1) ∧
      x₀ ∈ cardBoxSimplexSet Kstar l u ∧
      SatisfiesTurnover x₀ (1 / 5) x₀ ∧
      pop 0 ∈ cardBoxSimplexSet Kstar l u ∧
      pop 1 ∈ cardBoxSimplexSet Kstar l u ∧
      swarmMinObj (portfolioObj mu C 0) pop < swarmMaxObj (portfolioObj mu C 0) pop ∧
      0 < swarmMaxViol x₀ (1 / 5) pop ∧
      feasibilityRatio x₀ (1 / 5) pop = 0 ∧
      ¬ SatisfiesTurnover x₀ (1 / 5) (pop 0) ∧
      (∀ y ∈ cardBoxSimplexSet Kstar l u,
        selfAdaptivePenalty (swarmMinObj (portfolioObj mu C 0) pop)
          (swarmMaxObj (portfolioObj mu C 0) pop) (swarmMaxViol x₀ (1 / 5) pop)
          (feasibilityRatio x₀ (1 / 5) pop) (swarmMaxObj (portfolioObj mu C 0) pop)
          (portfolioObj mu C 0 (pop 0)) (turnoverExcess x₀ (1 / 5) (pop 0)) ≤
        selfAdaptivePenalty (swarmMinObj (portfolioObj mu C 0) pop)
          (swarmMaxObj (portfolioObj mu C 0) pop) (swarmMaxViol x₀ (1 / 5) pop)
          (feasibilityRatio x₀ (1 / 5) pop) (swarmMaxObj (portfolioObj mu C 0) pop)
          (portfolioObj mu C 0 y) (turnoverExcess x₀ (1 / 5) y)) ∧
      (∀ x ∈ cardBoxSimplexSet Kstar l u, SatisfiesTurnover x₀ (1 / 5) x →
        selfAdaptivePenalty (swarmMinObj (portfolioObj mu C 0) pop)
          (swarmMaxObj (portfolioObj mu C 0) pop) (swarmMaxViol x₀ (1 / 5) pop)
          (feasibilityRatio x₀ (1 / 5) pop) (swarmMaxObj (portfolioObj mu C 0) pop)
          (portfolioObj mu C 0 (pop 0)) (turnoverExcess x₀ (1 / 5) (pop 0)) <
        selfAdaptivePenalty (swarmMinObj (portfolioObj mu C 0) pop)
          (swarmMaxObj (portfolioObj mu C 0) pop) (swarmMaxViol x₀ (1 / 5) pop)
          (feasibilityRatio x₀ (1 / 5) pop) (swarmMaxObj (portfolioObj mu C 0) pop)
          (portfolioObj mu C 0 x) (turnoverExcess x₀ (1 / 5) x)) := by
  let mu : Fin 2 → ℝ := ![1, 2]
  let l : Fin 2 → ℝ := ![1 / 10, 1 / 10]
  let u : Fin 2 → ℝ := ![9 / 10, 9 / 10]
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[4 / 5, 1 / 5]
  let Kstar : Finset (Fin 2) := Finset.univ
  let p0 : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]
  let p1 : EuclideanSpace ℝ (Fin 2) := !₂[1 / 10, 9 / 10]
  let pop : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![p0, p1]
  have hC : C.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hlu : ∀ i, 0 < l i ∧ l i < u i ∧ u i ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [l, u]
  have hx₀_mem : x₀ ∈ cardBoxSimplexSet Kstar l u := by
    rw [mem_cardBoxSimplexSet_iff]
    refine ⟨fun i _ ↦ Or.inr ?_, fun i hi ↦ (hi (Finset.mem_univ i)).elim, ?_⟩
    · fin_cases i <;> simp [x₀, l, u] <;> norm_num
    · simp [x₀, Fin.sum_univ_two]; norm_num
  have hx₀_turn : SatisfiesTurnover x₀ (1 / 5) x₀ := by
    rw [satisfiesTurnover_iff]
    simp [x₀]
  have hp0_mem : p0 ∈ cardBoxSimplexSet Kstar l u := by
    rw [mem_cardBoxSimplexSet_iff]
    refine ⟨fun i _ ↦ Or.inr ?_, fun i hi ↦ (hi (Finset.mem_univ i)).elim, ?_⟩
    · fin_cases i <;> simp [p0, l, u] <;> norm_num
    · simp [p0, Fin.sum_univ_two]; norm_num
  have hp1_mem : p1 ∈ cardBoxSimplexSet Kstar l u := by
    rw [mem_cardBoxSimplexSet_iff]
    refine ⟨fun i _ ↦ Or.inr ?_, fun i hi ↦ (hi (Finset.mem_univ i)).elim, ?_⟩
    · fin_cases i <;> simp [p1, l, u] <;> norm_num
    · simp [p1, Fin.sum_univ_two]; norm_num
  have hturn0 : turnoverExcess x₀ (1 / 5) p0 = 2 / 5 := by
    simp [turnoverExcess_apply, x₀, p0, Fin.sum_univ_two]; norm_num
  have hturn1 : turnoverExcess x₀ (1 / 5) p1 = 6 / 5 := by
    simp [turnoverExcess_apply, x₀, p1, Fin.sum_univ_two]; norm_num
  have hobj0 : portfolioObj mu C 0 p0 = -((3 / 2 : ℝ) / Real.sqrt (1 / 2)) := by
    have hret : portfolioReturn mu p0 = 3 / 2 := by
      simp [portfolioReturn_apply, mu, p0, Fin.sum_univ_two]; norm_num
    have hvar : portfolioVariance C p0 = 1 / 2 := by
      simp [portfolioVariance_apply, C, p0, Fin.sum_univ_two]; norm_num
    rw [portfolioObj_def, modifiedSharpeRatio_eq_sharpeRatio_of_nonneg (by linarith),
      sharpeRatio_def, hret, portfolioRisk_def, hvar, sub_zero]
  have hobj1 : portfolioObj mu C 0 p1 = -((19 / 10 : ℝ) / Real.sqrt (41 / 50)) := by
    have hret : portfolioReturn mu p1 = 19 / 10 := by
      simp [portfolioReturn_apply, mu, p1, Fin.sum_univ_two]; norm_num
    have hvar : portfolioVariance C p1 = 41 / 50 := by
      simp [portfolioVariance_apply, C, p1, Fin.sum_univ_two]; norm_num
    rw [portfolioObj_def, modifiedSharpeRatio_eq_sharpeRatio_of_nonneg (by linarith),
      sharpeRatio_def, hret, portfolioRisk_def, hvar, sub_zero]
  have hlt_01 : portfolioObj mu C 0 p0 < portfolioObj mu C 0 p1 := by
    have hsq1 : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
    have hsq41 : 0 < Real.sqrt (41 / 50) := Real.sqrt_pos.mpr (by norm_num)
    have hsq : ((19 / 10 : ℝ) * Real.sqrt (1 / 2)) ^ 2 <
        ((3 / 2 : ℝ) * Real.sqrt (41 / 50)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    have hmul : (19 / 10 : ℝ) * Real.sqrt (1 / 2) < (3 / 2 : ℝ) * Real.sqrt (41 / 50) :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    have h1 : (19 / 10 : ℝ) / Real.sqrt (41 / 50) < (3 / 2 : ℝ) / Real.sqrt (1 / 2) :=
      (div_lt_div_iff₀ hsq41 hsq1).mpr hmul
    rw [hobj0, hobj1]
    linarith
  have hp0 : pop 0 = p0 := rfl
  have hp1 : pop 1 = p1 := rfl
  have hq0 : turnoverExcess x₀ (1 / 5) (pop 0) = 2 / 5 := by simpa [hp0] using hturn0
  have hq1 : turnoverExcess x₀ (1 / 5) (pop 1) = 6 / 5 := by simpa [hp1] using hturn1
  have hmin_eq : swarmMinObj (portfolioObj mu C 0) pop = portfolioObj mu C 0 p0 := by
    simp only [swarmMinObj_def, Nat.zero_lt_succ, ↓reduceDIte]
    refine le_antisymm (Finset.inf'_le (fun q : Fin 2 ↦ portfolioObj mu C 0 (pop q))
        (Finset.mem_univ (0 : Fin 2)))
      (Finset.le_inf' _ _ fun q _ ↦ ?_)
    fin_cases q
    · exact le_rfl
    · exact hlt_01.le
  have hmax_eq : swarmMaxObj (portfolioObj mu C 0) pop = portfolioObj mu C 0 p1 := by
    simp only [swarmMaxObj_def, Nat.zero_lt_succ, ↓reduceDIte]
    refine le_antisymm
      (Finset.sup'_le Finset.univ_nonempty (fun q : Fin 2 ↦ portfolioObj mu C 0 (pop q))
        fun q _ ↦ ?_)
      (Finset.le_sup' (fun q : Fin 2 ↦ portfolioObj mu C 0 (pop q))
        (Finset.mem_univ (1 : Fin 2)))
    fin_cases q
    · exact hlt_01.le
    · exact le_rfl
  have hrf_eq : feasibilityRatio x₀ (1 / 5) pop = 0 := by
    classical
    simp only [feasibilityRatio_def, OfNat.ofNat_ne_zero, ↓reduceIte]
    have hempty : (Finset.univ.filter fun p : Fin 2 ↦
        turnoverExcess x₀ (1 / 5) (pop p) ≤ 0) = ∅ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      fin_cases q
      · change ¬ turnoverExcess x₀ (1 / 5) (pop 0) ≤ 0
        rw [hq0]; norm_num
      · change ¬ turnoverExcess x₀ (1 / 5) (pop 1) ≤ 0
        rw [hq1]; norm_num
    rw [hempty, Finset.card_empty]
    norm_num
  have hq0_pos : 0 < turnoverExcess x₀ (1 / 5) (pop 0) := by rw [hq0]; norm_num
  have hpsi_pos : 0 < swarmMaxViol x₀ (1 / 5) pop :=
    lt_of_lt_of_le (hq0_pos.trans_le (le_max_left _ _)) (le_swarmMaxViol (0 : Fin 2))
  have hp0_eq1 : selfAdaptivePenalty (swarmMinObj (portfolioObj mu C 0) pop)
      (swarmMaxObj (portfolioObj mu C 0) pop) (swarmMaxViol x₀ (1 / 5) pop)
      (feasibilityRatio x₀ (1 / 5) pop) (swarmMaxObj (portfolioObj mu C 0) pop)
      (portfolioObj mu C 0 (pop 0)) (turnoverExcess x₀ (1 / 5) (pop 0)) = 1 := by
    rw [selfAdaptivePenalty_infeasible_le_eq hq0_pos
      (by rw [hmax_eq, hp0]; exact hlt_01.le), hrf_eq, zero_mul, add_zero,
      normObj_eq_div (by rw [hmin_eq, hmax_eq]; exact hlt_01), hmin_eq, hmax_eq,
      div_self (sub_ne_zero.mpr hlt_01.ne')]
  have hfeas_gt1 : ∀ x ∈ cardBoxSimplexSet Kstar l u, SatisfiesTurnover x₀ (1 / 5) x →
      1 < selfAdaptivePenalty (swarmMinObj (portfolioObj mu C 0) pop)
        (swarmMaxObj (portfolioObj mu C 0) pop) (swarmMaxViol x₀ (1 / 5) pop)
        (feasibilityRatio x₀ (1 / 5) pop) (swarmMaxObj (portfolioObj mu C 0) pop)
        (portfolioObj mu C 0 x) (turnoverExcess x₀ (1 / 5) x) := by
    intro x hx hx_turn
    rw [mem_cardBoxSimplexSet_iff] at hx
    have hx_sum : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2.2
    have hx_le : turnoverExcess x₀ (1 / 5) x ≤ 0 := by
      rwa [satisfiesTurnover_def] at hx_turn
    have hx1_le : x 1 ≤ 3 / 10 := by
      have habs : |x 0 - 4 / 5| + |x 1 - 1 / 5| ≤ 1 / 5 := by
        have ht := satisfiesTurnover_iff.mp hx_turn
        simpa [Fin.sum_univ_two, x₀] using ht
      change |x 0 - 4 / 5| + |x 1 - 1 / 5| ≤ 1 / 5 at habs
      have h1 : x 1 - 1 / 5 ≤ |x 1 - 1 / 5| := le_abs_self _
      have h0 : -(x 0 - 4 / 5) ≤ |x 0 - 4 / 5| := neg_le_abs _
      linarith
    have hx0_nn : 0 ≤ x 0 := by
      rcases hx.1 0 (Finset.mem_univ 0) with h0 | hlu'
      · linarith
      · exact (hlu 0).1.le.trans hlu'.1
    have hx1_nn : 0 ≤ x 1 := by
      rcases hx.1 1 (Finset.mem_univ 1) with h0 | hlu'
      · linarith
      · exact (hlu 1).1.le.trans hlu'.1
    have hret_x : portfolioReturn mu x = 1 + x 1 := by
      simp [portfolioReturn_apply, mu, Fin.sum_univ_two]
      linarith
    have hvar_x : portfolioVariance C x = (1 - x 1) ^ 2 + (x 1) ^ 2 := by
      simp [portfolioVariance_apply, C, Fin.sum_univ_two]
      nlinarith
    have hvar_ge : (29 / 50 : ℝ) ≤ portfolioVariance C x := by
      rw [hvar_x]
      have hdiff : 0 ≤ (3 / 10 - x 1) * (7 / 5 - 2 * x 1) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hsig_pos : 0 < portfolioRisk C x := by
      rw [portfolioRisk_def]
      exact Real.sqrt_pos.mpr (by linarith)
    have hsq41 : 0 < Real.sqrt (41 / 50) := Real.sqrt_pos.mpr (by norm_num)
    have hmsr_lt : modifiedSharpeRatio mu C 0 x < (19 / 10 : ℝ) / Real.sqrt (41 / 50) := by
      rw [modifiedSharpeRatio_eq_sharpeRatio_of_nonneg (by linarith), sharpeRatio_def,
        sub_zero, div_lt_div_iff₀ hsig_pos hsq41]
      have hsq : ((portfolioReturn mu x) * Real.sqrt (41 / 50)) ^ 2 <
          ((19 / 10 : ℝ) * portfolioRisk C x) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
          portfolioRisk_sq_of_posSemidef hC.posSemidef, hret_x]
        have hret_le : (1 + x 1) ^ 2 ≤ (13 / 10) ^ 2 := by nlinarith
        nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    have hp1_lt_x : portfolioObj mu C 0 p1 < portfolioObj mu C 0 x := by
      rw [hobj1, portfolioObj_def]
      linarith
    rw [selfAdaptivePenalty_feasible_eq_normObj hx_le,
      normObj_eq_div (by rw [hmin_eq, hmax_eq]; exact hlt_01), hmin_eq, hmax_eq,
      one_lt_div (sub_pos.mpr hlt_01)]
    linarith
  refine ⟨mu, l, u, C, x₀, Kstar, pop, hC, hlu, hx₀_mem, hx₀_turn, hp0_mem, hp1_mem,
    by rw [hmin_eq, hmax_eq]; exact hlt_01, hpsi_pos, hrf_eq, ?_, ?_, ?_⟩
  · rw [satisfiesTurnover_def, hq0]
    norm_num
  · intro y hy
    rw [hp0_eq1]
    by_cases hy_le : turnoverExcess x₀ (1 / 5) y ≤ 0
    · have hy_turn : SatisfiesTurnover x₀ (1 / 5) y := by
        rwa [satisfiesTurnover_def]
      exact (hfeas_gt1 y hy hy_turn).le
    · have hy_pos : 0 < turnoverExcess x₀ (1 / 5) y := not_le.mp hy_le
      by_cases hfy : portfolioObj mu C 0 y ≤ swarmMaxObj (portfolioObj mu C 0) pop
      · rw [selfAdaptivePenalty_infeasible_le_eq hy_pos hfy, hrf_eq, zero_mul, add_zero,
          normObj_eq_div (by rw [hmin_eq, hmax_eq]; exact hlt_01),
          div_self (sub_ne_zero.mpr (by rw [hmin_eq, hmax_eq]; exact hlt_01.ne'))]
      · rw [selfAdaptivePenalty_infeasible_gt_eq hy_pos (not_le.mp hfy), hrf_eq, zero_mul, add_zero,
          normObj_eq_div (by rw [hmin_eq, hmax_eq]; exact hlt_01)]
        exact ((one_lt_div (sub_pos.mpr (by rw [hmin_eq, hmax_eq]; exact hlt_01))).mpr
          (by linarith [not_le.mp hfy])).le
  · intro x hx hx_turn
    rw [hp0_eq1]
    exact hfeas_gt1 x hx hx_turn

/-- Witness on `EuclideanSpace ℝ (Fin 2)` (`C.PosDef`, `0 < l_i < u_i ≤ 1`, `tr = 1 / 5`) showing
necessity of `0 < swarmMaxViol` for global optimization equivalence: when all swarm particles are
turnover-feasible (`feasibilityRatio = 1`, `swarmMaxViol = 0`), `normViolation` vanishes
identically, so an out-of-swarm turnover-infeasible portfolio `yInf ∈ cardBoxSimplexSet Kstar l u`
globally minimizes `selfAdaptivePenalty` over all of `cardBoxSimplexSet Kstar l u`. -/
theorem erratum_selfAdaptivePenalty_zero_psiMax :
    ∃ (mu l u : Fin 2 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (Kstar : Finset (Fin 2))
      (pop : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (yInf : EuclideanSpace ℝ (Fin 2)),
      C.PosDef ∧
      (∀ i, 0 < l i ∧ l i < u i ∧ u i ≤ 1) ∧
      pop 0 ∈ cardBoxSimplexSet Kstar l u ∧
      pop 1 ∈ cardBoxSimplexSet Kstar l u ∧
      yInf ∈ cardBoxSimplexSet Kstar l u ∧
      swarmMinObj (portfolioObj mu C 0) pop < swarmMaxObj (portfolioObj mu C 0) pop ∧
      feasibilityRatio x₀ (1 / 5) pop = 1 ∧
      swarmMaxViol x₀ (1 / 5) pop = 0 ∧
      SatisfiesTurnover x₀ (1 / 5) (pop 0) ∧
      (∀ q : Fin 2, SatisfiesTurnover x₀ (1 / 5) (pop q) →
        portfolioObj mu C 0 (pop 0) ≤ portfolioObj mu C 0 (pop q)) ∧
      ¬ SatisfiesTurnover x₀ (1 / 5) yInf ∧
      (∀ y ∈ cardBoxSimplexSet Kstar l u,
        selfAdaptivePenalty (swarmMinObj (portfolioObj mu C 0) pop)
          (swarmMaxObj (portfolioObj mu C 0) pop) (swarmMaxViol x₀ (1 / 5) pop)
          (feasibilityRatio x₀ (1 / 5) pop) (portfolioObj mu C 0 (pop 0))
          (portfolioObj mu C 0 yInf) (turnoverExcess x₀ (1 / 5) yInf) ≤
        selfAdaptivePenalty (swarmMinObj (portfolioObj mu C 0) pop)
          (swarmMaxObj (portfolioObj mu C 0) pop) (swarmMaxViol x₀ (1 / 5) pop)
          (feasibilityRatio x₀ (1 / 5) pop) (portfolioObj mu C 0 (pop 0))
          (portfolioObj mu C 0 y) (turnoverExcess x₀ (1 / 5) y)) := by
  let mu : Fin 2 → ℝ := ![1, 2]
  let l : Fin 2 → ℝ := ![1 / 10, 1 / 10]
  let u : Fin 2 → ℝ := ![9 / 10, 9 / 10]
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[4 / 5, 1 / 5]
  let Kstar : Finset (Fin 2) := Finset.univ
  let p0 : EuclideanSpace ℝ (Fin 2) := !₂[7 / 10, 3 / 10]
  let p1 : EuclideanSpace ℝ (Fin 2) := !₂[4 / 5, 1 / 5]
  let pop : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![p0, p1]
  let yInf : EuclideanSpace ℝ (Fin 2) := !₂[1 / 10, 9 / 10]
  have hC : C.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hlu : ∀ i, 0 < l i ∧ l i < u i ∧ u i ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [l, u]
  have hp0_mem : p0 ∈ cardBoxSimplexSet Kstar l u := by
    rw [mem_cardBoxSimplexSet_iff]
    refine ⟨fun i _ ↦ Or.inr ?_, fun i hi ↦ (hi (Finset.mem_univ i)).elim, ?_⟩
    · fin_cases i <;> simp [p0, l, u] <;> norm_num
    · simp [p0, Fin.sum_univ_two]; norm_num
  have hp1_mem : p1 ∈ cardBoxSimplexSet Kstar l u := by
    rw [mem_cardBoxSimplexSet_iff]
    refine ⟨fun i _ ↦ Or.inr ?_, fun i hi ↦ (hi (Finset.mem_univ i)).elim, ?_⟩
    · fin_cases i <;> simp [p1, l, u] <;> norm_num
    · simp [p1, Fin.sum_univ_two]; norm_num
  have hy_mem : yInf ∈ cardBoxSimplexSet Kstar l u := by
    rw [mem_cardBoxSimplexSet_iff]
    refine ⟨fun i _ ↦ Or.inr ?_, fun i hi ↦ (hi (Finset.mem_univ i)).elim, ?_⟩
    · fin_cases i <;> simp [yInf, l, u] <;> norm_num
    · simp [yInf, Fin.sum_univ_two]; norm_num
  have hturn0 : turnoverExcess x₀ (1 / 5) p0 = 0 := by
    simp [turnoverExcess_apply, x₀, p0, Fin.sum_univ_two]; norm_num
  have hturn1 : turnoverExcess x₀ (1 / 5) p1 = -(1 / 5) := by
    simp [turnoverExcess_apply, x₀, p1]
  have hturn_y : turnoverExcess x₀ (1 / 5) yInf = 6 / 5 := by
    simp [turnoverExcess_apply, x₀, yInf, Fin.sum_univ_two]; norm_num
  have hobj0 : portfolioObj mu C 0 p0 = -((13 / 10 : ℝ) / Real.sqrt (29 / 50)) := by
    have hret : portfolioReturn mu p0 = 13 / 10 := by
      simp [portfolioReturn_apply, mu, p0, Fin.sum_univ_two]; norm_num
    have hvar : portfolioVariance C p0 = 29 / 50 := by
      simp [portfolioVariance_apply, C, p0, Fin.sum_univ_two]; norm_num
    rw [portfolioObj_def, modifiedSharpeRatio_eq_sharpeRatio_of_nonneg (by linarith),
      sharpeRatio_def, hret, portfolioRisk_def, hvar, sub_zero]
  have hobj1 : portfolioObj mu C 0 p1 = -((6 / 5 : ℝ) / Real.sqrt (17 / 25)) := by
    have hret : portfolioReturn mu p1 = 6 / 5 := by
      simp [portfolioReturn_apply, mu, p1, Fin.sum_univ_two]; norm_num
    have hvar : portfolioVariance C p1 = 17 / 25 := by
      simp [portfolioVariance_apply, C, p1, Fin.sum_univ_two]; norm_num
    rw [portfolioObj_def, modifiedSharpeRatio_eq_sharpeRatio_of_nonneg (by linarith),
      sharpeRatio_def, hret, portfolioRisk_def, hvar, sub_zero]
  have hobj_y : portfolioObj mu C 0 yInf = -((19 / 10 : ℝ) / Real.sqrt (41 / 50)) := by
    have hret : portfolioReturn mu yInf = 19 / 10 := by
      simp [portfolioReturn_apply, mu, yInf, Fin.sum_univ_two]; norm_num
    have hvar : portfolioVariance C yInf = 41 / 50 := by
      simp [portfolioVariance_apply, C, yInf, Fin.sum_univ_two]; norm_num
    rw [portfolioObj_def, modifiedSharpeRatio_eq_sharpeRatio_of_nonneg (by linarith),
      sharpeRatio_def, hret, portfolioRisk_def, hvar, sub_zero]
  have hlt_01 : portfolioObj mu C 0 p0 < portfolioObj mu C 0 p1 := by
    have hsq29 : 0 < Real.sqrt (29 / 50) := Real.sqrt_pos.mpr (by norm_num)
    have hsq17 : 0 < Real.sqrt (17 / 25) := Real.sqrt_pos.mpr (by norm_num)
    have hsq : ((6 / 5 : ℝ) * Real.sqrt (29 / 50)) ^ 2 <
        ((13 / 10 : ℝ) * Real.sqrt (17 / 25)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    have hmul : (6 / 5 : ℝ) * Real.sqrt (29 / 50) < (13 / 10 : ℝ) * Real.sqrt (17 / 25) :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    have h1 : (6 / 5 : ℝ) / Real.sqrt (17 / 25) < (13 / 10 : ℝ) / Real.sqrt (29 / 50) :=
      (div_lt_div_iff₀ hsq17 hsq29).mpr hmul
    rw [hobj0, hobj1]; linarith
  have hlt_y0 : portfolioObj mu C 0 yInf < portfolioObj mu C 0 p0 := by
    have hsq29 : 0 < Real.sqrt (29 / 50) := Real.sqrt_pos.mpr (by norm_num)
    have hsq41 : 0 < Real.sqrt (41 / 50) := Real.sqrt_pos.mpr (by norm_num)
    have hsq : ((13 / 10 : ℝ) * Real.sqrt (41 / 50)) ^ 2 <
        ((19 / 10 : ℝ) * Real.sqrt (29 / 50)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    have hmul : (13 / 10 : ℝ) * Real.sqrt (41 / 50) < (19 / 10 : ℝ) * Real.sqrt (29 / 50) :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    have h1 : (13 / 10 : ℝ) / Real.sqrt (29 / 50) < (19 / 10 : ℝ) / Real.sqrt (41 / 50) :=
      (div_lt_div_iff₀ hsq29 hsq41).mpr hmul
    rw [hobj_y, hobj0]; linarith
  have hp0 : pop 0 = p0 := rfl
  have hp1 : pop 1 = p1 := rfl
  have hq0 : turnoverExcess x₀ (1 / 5) (pop 0) = 0 := by simpa [hp0] using hturn0
  have hq1 : turnoverExcess x₀ (1 / 5) (pop 1) = -(1 / 5) := by simpa [hp1] using hturn1
  have hmin_eq : swarmMinObj (portfolioObj mu C 0) pop = portfolioObj mu C 0 p0 := by
    simp only [swarmMinObj_def, Nat.zero_lt_succ, ↓reduceDIte]
    refine le_antisymm (Finset.inf'_le (fun q : Fin 2 ↦ portfolioObj mu C 0 (pop q))
        (Finset.mem_univ (0 : Fin 2)))
      (Finset.le_inf' _ _ fun q _ ↦ ?_)
    fin_cases q
    · exact le_rfl
    · exact hlt_01.le
  have hmax_eq : swarmMaxObj (portfolioObj mu C 0) pop = portfolioObj mu C 0 p1 := by
    simp only [swarmMaxObj_def, Nat.zero_lt_succ, ↓reduceDIte]
    refine le_antisymm
      (Finset.sup'_le Finset.univ_nonempty (fun q : Fin 2 ↦ portfolioObj mu C 0 (pop q))
        fun q _ ↦ ?_)
      (Finset.le_sup' (fun q : Fin 2 ↦ portfolioObj mu C 0 (pop q))
        (Finset.mem_univ (1 : Fin 2)))
    fin_cases q
    · exact hlt_01.le
    · exact le_rfl
  have hrf_eq : feasibilityRatio x₀ (1 / 5) pop = 1 := by
    classical
    simp only [feasibilityRatio_def, OfNat.ofNat_ne_zero, ↓reduceIte]
    have huniv : (Finset.univ.filter fun q : Fin 2 ↦
        turnoverExcess x₀ (1 / 5) (pop q) ≤ 0) = Finset.univ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      fin_cases q
      · change turnoverExcess x₀ (1 / 5) (pop 0) ≤ 0; rw [hq0]
      · change turnoverExcess x₀ (1 / 5) (pop 1) ≤ 0; rw [hq1]; norm_num
    rw [huniv, Finset.card_fin]
    norm_num
  have hpsi_eq0 : swarmMaxViol x₀ (1 / 5) pop = 0 := by
    simp only [swarmMaxViol_def, Nat.zero_lt_succ, ↓reduceDIte]
    refine le_antisymm
      (Finset.sup'_le Finset.univ_nonempty
        (fun q : Fin 2 ↦ max (turnoverExcess x₀ (1 / 5) (pop q)) 0) fun q _ ↦ ?_) ?_
    · fin_cases q
      · change max (turnoverExcess x₀ (1 / 5) (pop 0)) 0 ≤ 0; rw [hq0]; norm_num
      · change max (turnoverExcess x₀ (1 / 5) (pop 1)) 0 ≤ 0; rw [hq1]; norm_num
    · exact (le_max_right _ 0).trans
        (Finset.le_sup' (fun q : Fin 2 ↦ max (turnoverExcess x₀ (1 / 5) (pop q)) 0)
          (Finset.mem_univ (0 : Fin 2)))
  have hspan_pop : swarmMinObj (portfolioObj mu C 0) pop <
      swarmMaxObj (portfolioObj mu C 0) pop := by
    rw [hmin_eq, hmax_eq]; exact hlt_01
  have hy_val0 : selfAdaptivePenalty (swarmMinObj (portfolioObj mu C 0) pop)
      (swarmMaxObj (portfolioObj mu C 0) pop) (swarmMaxViol x₀ (1 / 5) pop)
      (feasibilityRatio x₀ (1 / 5) pop) (portfolioObj mu C 0 (pop 0))
      (portfolioObj mu C 0 yInf) (turnoverExcess x₀ (1 / 5) yInf) = 0 := by
    rw [selfAdaptivePenalty_infeasible_le_eq (by rw [hturn_y]; norm_num)
      (by rw [hp0]; exact hlt_y0.le), hpsi_eq0, normViolation_def]
    simp only [lt_irrefl, ↓reduceIte, mul_zero, add_zero]
    rw [normObj_eq_div hspan_pop, hp0, hmin_eq, sub_self, zero_div]
  refine ⟨mu, l, u, C, x₀, Kstar, pop, yInf, hC, hlu, hp0_mem, hp1_mem, hy_mem,
    hspan_pop, hrf_eq, hpsi_eq0, ?_, ?_, ?_, ?_⟩
  · rw [satisfiesTurnover_def, hq0]
  · intro q _
    fin_cases q
    · exact le_rfl
    · exact hlt_01.le
  · rw [satisfiesTurnover_def, hturn_y]; norm_num
  · intro y hy
    rw [hy_val0]
    by_cases hy_le : turnoverExcess x₀ (1 / 5) y ≤ 0
    · rw [selfAdaptivePenalty_feasible_eq_normObj hy_le, normObj_eq_div hspan_pop]
      refine div_nonneg (sub_nonneg.mpr ?_) (sub_pos.mpr hspan_pop).le
      rw [hmin_eq]
      rw [mem_cardBoxSimplexSet_iff] at hy
      have hy_sum : y 0 + y 1 = 1 := by simpa [Fin.sum_univ_two] using hy.2.2
      have hy1_le : y 1 ≤ 3 / 10 := by
        have habs : |y 0 - 4 / 5| + |y 1 - 1 / 5| ≤ 1 / 5 := by
          have ht : turnoverExcess x₀ (1 / 5) y ≤ 0 := hy_le
          rw [turnoverExcess_apply, sub_nonpos] at ht
          simpa [Fin.sum_univ_two, x₀] using ht
        change |y 0 - 4 / 5| + |y 1 - 1 / 5| ≤ 1 / 5 at habs
        linarith [le_abs_self (y 1 - 1 / 5), neg_le_abs (y 0 - 4 / 5)]
      have hy1_nn : 0 ≤ y 1 := by
        rcases hy.1 1 (Finset.mem_univ 1) with h0 | hlu'
        · linarith
        · exact (hlu 1).1.le.trans hlu'.1
      have hret_y : portfolioReturn mu y = 1 + y 1 := by
        simp [portfolioReturn_apply, mu, Fin.sum_univ_two]; linarith
      have hvar_y : portfolioVariance C y = (1 - y 1) ^ 2 + (y 1) ^ 2 := by
        simp [portfolioVariance_apply, C, Fin.sum_univ_two]; nlinarith
      have hvar_pos : 0 < portfolioVariance C y := by
        rw [hvar_y]; nlinarith [sq_nonneg (1 - 2 * y 1)]
      have hsig_pos : 0 < portfolioRisk C y := by
        rw [portfolioRisk_def]; exact Real.sqrt_pos.mpr hvar_pos
      have hsq29 : 0 < Real.sqrt (29 / 50) := Real.sqrt_pos.mpr (by norm_num)
      have hmsr_le : modifiedSharpeRatio mu C 0 y ≤ (13 / 10 : ℝ) / Real.sqrt (29 / 50) := by
        rw [modifiedSharpeRatio_eq_sharpeRatio_of_nonneg (by linarith), sharpeRatio_def,
          sub_zero, div_le_div_iff₀ hsig_pos hsq29]
        have hsq : ((portfolioReturn mu y) * Real.sqrt (29 / 50)) ^ 2 ≤
            ((13 / 10 : ℝ) * portfolioRisk C y) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
            portfolioRisk_sq_of_posSemidef hC.posSemidef, hret_y, hvar_y]
          have hfac : 0 ≤ (3 / 10 - y 1) * (37 / 10 - (14 / 5) * y 1) :=
            mul_nonneg (by linarith) (by linarith)
          nlinarith
        exact le_of_sq_le_sq hsq (by positivity)
      rw [hobj0, portfolioObj_def]
      linarith
    · have hy_pos : 0 < turnoverExcess x₀ (1 / 5) y := not_le.mp hy_le
      by_cases hfy : portfolioObj mu C 0 y ≤ portfolioObj mu C 0 (pop 0)
      · rw [selfAdaptivePenalty_infeasible_le_eq hy_pos hfy, hpsi_eq0, normViolation_def]
        simp only [lt_irrefl, ↓reduceIte, mul_zero, add_zero]
        rw [normObj_eq_div hspan_pop, hp0, hmin_eq, sub_self, zero_div]
      · rw [selfAdaptivePenalty_infeasible_gt_eq hy_pos (not_le.mp hfy), hpsi_eq0,
          normViolation_def]
        simp only [lt_irrefl, ↓reduceIte, mul_zero, add_zero]
        rw [normObj_eq_div hspan_pop]
        refine div_nonneg (sub_nonneg.mpr ?_) (sub_pos.mpr hspan_pop).le
        rw [hmin_eq, ← hp0]
        exact (not_le.mp hfy).le

end SelfAdaptivePenalty

end Papers.arxiv_2206_14760
