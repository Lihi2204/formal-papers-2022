module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenhao Gu, Hao Zhang, "Identifying
   Correlation in Stream of Samples", arXiv:2211.10137, https://arxiv.org/abs/2211.10137.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.KWiseIndependent
public import Papers.arxiv_2211_10137.Defs
public import Papers.arxiv_2211_10137.RelatedL2
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1 and Appendix: Moments and Variance of the Counter Matrix Estimator

This module formalizes the expectation and variance analysis of the Counter Matrix estimator
from Section 4.1 and the Appendix of Zhenhao Gu and Hao Zhang,
*"Identifying Correlation in Stream of Samples"* (`arXiv:2211.10137`):

* Exact pairwise and 4-point collision probability identities for $2$-wise and $4$-wise
  independent hash families.
* Unbiasedness of $\|\tilde{\Delta}\|^2 / (1 - 1/A)^2$ and the
  degenerate $A = 1$ remark (`main.tex:423`).
* Exact variance formula and upper bound $\mathrm{Var}[\|\tilde{\Delta}\|^2] \le
  \frac{4}{A}(1 - 1/A)^2 \|\hat{\Delta}\|^4 \le \frac{8}{A} \|\hat{\Delta}\|^4$
  ( and Appendix), together with the variance bound for the rescaled
  estimator $\Upsilon$.

## Main results

* `Papers.arxiv_2211_10137.expect_collision_eq`,
  `Papers.arxiv_2211_10137.expect_collision_pair_eq`: exact 2-point and 4-point collision
  probabilities under $2$-wise and $4$-wise independent hash families.
* `Papers.arxiv_2211_10137.expect_l2DiffSq_compress`,
  `Papers.arxiv_2211_10137.expect_collisionTerm`,
  `Papers.arxiv_2211_10137.expect_counterMatrixEstimator`:
  expectation of $\|\tilde{\Delta}\|^2$, collision term $X$, and unbiasedness of $\Upsilon$.
* `Papers.arxiv_2211_10137.l2DiffSq_compress_one` (Remark at `main.tex:423`):
  vanishing of $\|\tilde{\Delta}\|^2$ when $A = 1$.
* `Papers.arxiv_2211_10137.variance_l2DiffSq_compress_eq`,
  `Papers.arxiv_2211_10137.variance_l2DiffSq_compress_le_sharp`,
  `Papers.arxiv_2211_10137.variance_l2DiffSq_compress_le`,
  `Papers.arxiv_2211_10137.variance_counterMatrixEstimator_le`,
  `Papers.arxiv_2211_10137.variance_counterMatrixEstimator_le_eight_div`:
  exact variance identity and upper bounds.
-/

public section

open Cslib.Probability Finset Fintype
open scoped BigOperators

namespace Papers.arxiv_2211_10137

/-! ### Collision Probabilities for Pairwise and 4-Wise Independent Hash Families -/

section HashCollisions

variable {ι X Y : Type*} [Fintype ι] [Fintype Y] [DecidableEq Y]

private theorem expect_prod_swap_cm {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    𝔼 p : A × B, f p = 𝔼 b : B, 𝔼 a : A, f (a, b) := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul, ← Finset.sum_div, div_div]
  rw [Finset.sum_comm]

/-- Collision probability for a pairwise independent hash family:
$\Pr[h(a) = h(b)] = \frac{1}{|Y|} + \left(1 - \frac{1}{|Y|}\right) \mathbf{1}_{a = b}$. -/
theorem expect_collision_eq [DecidableEq X] [Nonempty Y] {h : ι → X → Y}
    (hh : IsKWiseIndependentHash 2 h) (a b : X) :
    𝔼 i : ι, (if h i a = h i b then (1 : ℝ) else 0) =
      (1 : ℝ) / Fintype.card Y +
        (1 - (1 : ℝ) / Fintype.card Y) * (if a = b then (1 : ℝ) else 0) := by
  have hι := hh.nonempty
  by_cases hab : a = b
  · subst hab
    simp
  · simp only [hab, ↓reduceIte, mul_zero, add_zero]
    have hpw := hh.isPairwiseIndependentHash le_rfl
    have hind : ∀ i : ι, (if h i a = h i b then (1 : ℝ) else 0) =
        ∑ y : Y, if h i a = y ∧ h i b = y then (1 : ℝ) else 0 := by
      intro i
      rw [Finset.sum_eq_single (h i b)]
      · simp
      · intro y _ hy; simp [hy.symm]
      · intro h'; exact absurd (mem_univ _) h'
    simp_rw [hind]
    rw [expect_sum_comm]
    have hterm : ∀ y : Y,
        𝔼 i : ι, (if h i a = y ∧ h i b = y then (1 : ℝ) else 0) =
          ((Fintype.card Y : ℝ) ^ 2)⁻¹ := by
      intro y
      rw [Fintype.expect_boole, hpw.dens_filter_apply_eq_and_apply_eq hab y y]
      simp
    simp_rw [hterm, sum_const, card_univ, nsmul_eq_mul]
    have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hY]

/-- Joint collision probability for three distinct points under a $3$-wise independent hash:
$\Pr[h(x) = h(y) \land h(x) = h(z)] = 1 / |Y|^2$. -/
private theorem expect_triple_collision [Nonempty Y] {h : ι → X → Y}
    (hh : IsKWiseIndependentHash 3 h) {x y z : X} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    𝔼 i : ι, (if h i x = h i y ∧ h i x = h i z then (1 : ℝ) else 0) =
      ((1 : ℝ) / Fintype.card Y) ^ 2 := by
  classical
  let T : Finset X := {x, y, z}
  have hTcard : #T = 3 := by
    simp only [T, card_insert_of_notMem, mem_insert, mem_singleton, hxy, hxz, hyz, or_self,
      not_false_eq_true, card_singleton]
  have hTle : #T ≤ 3 := hTcard.le
  have hxT : x ∈ T := by simp [T]
  have hyT : y ∈ T := by simp [T]
  have hzT : z ∈ T := by simp [T]
  have hind : ∀ i : ι, (if h i x = h i y ∧ h i x = h i z then (1 : ℝ) else 0) =
      ∑ v : Y, if T.restrict (h i) = (fun _ : T ↦ v) then (1 : ℝ) else 0 := by
    intro i
    by_cases hcond : h i x = h i y ∧ h i x = h i z
    · rw [ite_eq_left hcond]
      rw [Finset.sum_eq_single (h i x)]
      · have heq : T.restrict (h i) = fun _ : T ↦ h i x := by
          funext ⟨w, hw⟩
          simp only [T, mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · rfl
          · exact hcond.1.symm
          · exact hcond.2.symm
        simp [heq]
      · intro v _ hv
        have hne : T.restrict (h i) ≠ fun _ : T ↦ v := fun hEq ↦
          hv (congrFun hEq ⟨x, hxT⟩).symm
        simp [hne]
      · intro h'; exact absurd (mem_univ _) h'
    · rw [ite_eq_right hcond]
      refine (Finset.sum_eq_zero fun v _ ↦ ?_).symm
      have hne : T.restrict (h i) ≠ fun _ : T ↦ v := by
        intro hEq
        have hx' : h i x = v := congrFun hEq ⟨x, hxT⟩
        have hy' : h i y = v := congrFun hEq ⟨y, hyT⟩
        have hz' : h i z = v := congrFun hEq ⟨z, hzT⟩
        exact hcond ⟨hx'.trans hy'.symm, hx'.trans hz'.symm⟩
      simp [hne]
  simp_rw [hind]
  rw [expect_sum_comm]
  have hterm : ∀ v : Y,
      𝔼 i : ι, (if T.restrict (h i) = (fun _ : T ↦ v) then (1 : ℝ) else 0) =
        ((Fintype.card Y : ℝ) ^ 3)⁻¹ := by
    intro v
    rw [Fintype.expect_boole, hh.dens_filter_restrict_eq hTle, hTcard]
    simp
  simp_rw [hterm, sum_const, card_univ, nsmul_eq_mul]
  have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hY]

/-- Joint collision probability for two disjoint pairs under a $4$-wise independent hash:
$\Pr[h(a) = h(b) \land h(c) = h(d)] = 1 / |Y|^2$. -/
private theorem expect_disjoint_pair_collision [Nonempty Y] {h : ι → X → Y}
    (hh : IsKWiseIndependentHash 4 h) {a b c d : X}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    𝔼 i : ι, (if h i a = h i b ∧ h i c = h i d then (1 : ℝ) else 0) =
      ((1 : ℝ) / Fintype.card Y) ^ 2 := by
  classical
  let T : Finset X := {a, b, c, d}
  have hTcard : #T = 4 := by
    simp only [T, card_insert_of_notMem, mem_insert, mem_singleton, hab, hac, had, hbc, hbd, hcd,
      or_self, not_false_eq_true, card_singleton]
  have hTle : #T ≤ 4 := hTcard.le
  have haT : a ∈ T := by simp [T]
  have hbT : b ∈ T := by simp [T]
  have hcT : c ∈ T := by simp [T]
  have hdT : d ∈ T := by simp [T]
  let assign (v w : Y) : T → Y := fun u ↦ if u.1 = a ∨ u.1 = b then v else w
  have hind : ∀ i : ι, (if h i a = h i b ∧ h i c = h i d then (1 : ℝ) else 0) =
      ∑ v : Y, ∑ w : Y, if T.restrict (h i) = assign v w then (1 : ℝ) else 0 := by
    intro i
    by_cases hcond : h i a = h i b ∧ h i c = h i d
    · rw [ite_eq_left hcond]
      rw [Finset.sum_eq_single (h i a)]
      · rw [Finset.sum_eq_single (h i c)]
        · have heq : T.restrict (h i) = assign (h i a) (h i c) := by
            funext ⟨u, hu⟩
            simp only [T, mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl
            · simp [assign]
            · simp [assign, hcond.1]
            · simp [assign, hac.symm, hbc.symm]
            · simp [assign, had.symm, hbd.symm, hcond.2]
          simp [heq]
        · intro w _ hw
          have hne : T.restrict (h i) ≠ assign (h i a) w := fun hEq ↦ by
            have hc := congrFun hEq ⟨c, hcT⟩
            simp [assign, hac.symm, hbc.symm] at hc
            exact hw hc.symm
          simp [hne]
        · intro h'; exact absurd (mem_univ _) h'
      · intro v _ hv
        refine sum_eq_zero fun w _ ↦ ?_
        have hne : T.restrict (h i) ≠ assign v w := fun hEq ↦ by
          have ha := congrFun hEq ⟨a, haT⟩
          simp [assign] at ha
          exact hv ha.symm
        simp [hne]
      · intro h'; exact absurd (mem_univ _) h'
    · rw [ite_eq_right hcond]
      refine (sum_eq_zero fun v _ ↦ sum_eq_zero fun w _ ↦ ?_).symm
      have hne : T.restrict (h i) ≠ assign v w := by
        intro hEq
        have ha := congrFun hEq ⟨a, haT⟩
        have hb := congrFun hEq ⟨b, hbT⟩
        have hc := congrFun hEq ⟨c, hcT⟩
        have hd := congrFun hEq ⟨d, hdT⟩
        simp [assign, hac.symm, hbc.symm, had.symm, hbd.symm] at ha hb hc hd
        exact hcond ⟨ha.trans hb.symm, hc.trans hd.symm⟩
      simp [hne]
  simp_rw [hind]
  rw [expect_sum_comm]
  have hinner : ∀ v : Y,
      𝔼 i : ι, ∑ w : Y, (if T.restrict (h i) = assign v w then (1 : ℝ) else 0) =
        (Fintype.card Y : ℝ) * ((Fintype.card Y : ℝ) ^ 4)⁻¹ := by
    intro v
    rw [expect_sum_comm]
    have hterm : ∀ w : Y,
        𝔼 i : ι, (if T.restrict (h i) = assign v w then (1 : ℝ) else 0) =
          ((Fintype.card Y : ℝ) ^ 4)⁻¹ := by
      intro w
      rw [Fintype.expect_boole, hh.dens_filter_restrict_eq hTle, hTcard]
      simp
    simp_rw [hterm, sum_const, card_univ, nsmul_eq_mul]
  simp_rw [hinner, sum_const, card_univ, nsmul_eq_mul]
  have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hY]

/-- Exact 4-point collision probability identity for a $4$-wise independent hash family:
$$\Pr[h(a)=h(b) \land h(c)=h(d)] = p^2 + p(1-p)(\delta_{a,b} + \delta_{c,d})
  + (1-p)^2 \delta_{a,b}\delta_{c,d}
  + p(1-p)(\delta_{a,c}\delta_{b,d} + \delta_{a,d}\delta_{b,c}
    - 2\delta_{a,b}\delta_{c,d}\delta_{a,c})$$
where $p = 1 / |Y|$. -/
theorem expect_collision_pair_eq [DecidableEq X] [Nonempty Y] {h : ι → X → Y}
    (hh : IsKWiseIndependentHash 4 h) (a b c d : X) :
    let p : ℝ := (1 : ℝ) / Fintype.card Y
    𝔼 i : ι, (if h i a = h i b then (1 : ℝ) else 0) * (if h i c = h i d then (1 : ℝ) else 0) =
      p ^ 2 + p * (1 - p) * ((if a = b then 1 else 0) + (if c = d then 1 else 0)) +
        (1 - p) ^ 2 * ((if a = b then 1 else 0) * (if c = d then 1 else 0)) +
        p * (1 - p) *
          ((if a = c then 1 else 0) * (if b = d then 1 else 0) +
            (if a = d then 1 else 0) * (if b = c then 1 else 0) -
            2 * (if a = b then 1 else 0) * (if c = d then 1 else 0) *
              (if a = c then 1 else 0)) := by
  intro p
  have hι := hh.nonempty
  have hh2 : IsKWiseIndependentHash 2 h := hh.mono (by norm_num)
  have hh3 : IsKWiseIndependentHash 3 h := hh.mono (by norm_num)
  have hprod : ∀ i : ι,
      (if h i a = h i b then (1 : ℝ) else 0) * (if h i c = h i d then (1 : ℝ) else 0) =
        if h i a = h i b ∧ h i c = h i d then 1 else 0 := by
    intro i; by_cases h1 : h i a = h i b <;> by_cases h2 : h i c = h i d <;> simp [h1, h2]
  by_cases hab : a = b
  · subst hab
    by_cases hcd : c = d
    · subst hcd
      by_cases hac : a = c
      · subst hac; simp; ring
      · simp [hac]; ring
    · have h1 := expect_collision_eq hh2 c d
      simp only [hcd, ↓reduceIte, mul_zero, add_zero] at h1
      have hlhs :
          𝔼 i : ι, (if h i a = h i a then (1 : ℝ) else 0) * (if h i c = h i d then 1 else 0) =
            p := by
        simpa [p] using h1
      rw [hlhs]
      by_cases hac : a = c
      · subst hac; simp [hcd]; ring
      · by_cases had : a = d
        · subst had; simp [hcd, hac]; ring
        · simp [hcd, hac, had]; ring
  · by_cases hcd : c = d
    · subst hcd
      have h1 := expect_collision_eq hh2 a b
      simp only [hab, ↓reduceIte, mul_zero, add_zero] at h1
      have hlhs :
          𝔼 i : ι, (if h i a = h i b then (1 : ℝ) else 0) * (if h i c = h i c then 1 else 0) =
            p := by
        simpa [p] using h1
      rw [hlhs]
      by_cases hac : a = c
      · subst hac; simp [hab, Ne.symm hab]; ring
      · by_cases hbc : b = c
        · subst hbc; simp [hab]; ring
        · simp [hab, hac, hbc]; ring
    · simp_rw [hprod]
      by_cases hpair : (a = c ∧ b = d) ∨ (a = d ∧ b = c)
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h1 := expect_collision_eq hh2 a b
          simp only [hab, ↓reduceIte, mul_zero, add_zero] at h1
          have hlhs : 𝔼 i : ι, (if h i a = h i b ∧ h i a = h i b then (1 : ℝ) else 0) = p := by
            simpa [p] using h1
          rw [hlhs]
          simp [hab, Ne.symm hab]; ring
        · have h1 := expect_collision_eq hh2 a b
          simp only [hab, ↓reduceIte, mul_zero, add_zero] at h1
          have hlhs : 𝔼 i : ι, (if h i a = h i b ∧ h i b = h i a then (1 : ℝ) else 0) = p := by
            have heq : ∀ i : ι,
                (if h i a = h i b ∧ h i b = h i a then (1 : ℝ) else 0) =
                  if h i a = h i b then 1 else 0 := by
              intro i; by_cases h' : h i a = h i b <;> simp [h', eq_comm]
            simp_rw [heq]
            simpa [p] using h1
          rw [hlhs]
          simp [hab, Ne.symm hab]; ring
      · push Not at hpair
        have hrhs :
            p ^ 2 + p * (1 - p) * ((if a = b then 1 else 0) + (if c = d then 1 else 0)) +
              (1 - p) ^ 2 * ((if a = b then 1 else 0) * (if c = d then 1 else 0)) +
              p * (1 - p) *
                ((if a = c then 1 else 0) * (if b = d then 1 else 0) +
                  (if a = d then 1 else 0) * (if b = c then 1 else 0) -
                  2 * (if a = b then 1 else 0) * (if c = d then 1 else 0) *
                    (if a = c then 1 else 0)) = p ^ 2 := by
          simp only [hab, hcd, ↓reduceIte, mul_zero, zero_mul, add_zero, sub_zero]
          have h1' : (if a = c then (1 : ℝ) else 0) * (if b = d then 1 else 0) = 0 := by
            by_cases hac : a = c <;> by_cases hbd : b = d
            · exact absurd hbd (hpair.1 hac)
            · simp [hac, hbd]
            · simp [hac, hbd]
            · simp [hac, hbd]
          have h2' : (if a = d then (1 : ℝ) else 0) * (if b = c then 1 else 0) = 0 := by
            by_cases had : a = d <;> by_cases hbc : b = c
            · exact absurd hbc (hpair.2 had)
            · simp [had, hbc]
            · simp [had, hbc]
            · simp [had, hbc]
          rw [h1', h2']
          ring
        rw [hrhs]
        by_cases hac : a = c
        · subst hac
          have hbd : b ≠ d := hpair.1 rfl
          simpa [p] using expect_triple_collision hh3 hab hcd hbd
        · by_cases had : a = d
          · subst had
            have hbc : b ≠ c := hpair.2 rfl
            have heq : ∀ i : ι,
                (if h i a = h i b ∧ h i c = h i a then (1 : ℝ) else 0) =
                  if h i a = h i b ∧ h i a = h i c then 1 else 0 := by
              intro i; by_cases h' : h i a = h i b <;> simp [h', eq_comm]
            simp_rw [heq]
            simpa [p] using expect_triple_collision hh3 hab hac hbc
          · by_cases hbc : b = c
            · subst hbc
              have heq : ∀ i : ι,
                  (if h i a = h i b ∧ h i b = h i d then (1 : ℝ) else 0) =
                    if h i b = h i a ∧ h i b = h i d then 1 else 0 := by
                intro i; by_cases h' : h i b = h i d <;> simp [h', eq_comm]
              simp_rw [heq]
              simpa [p] using expect_triple_collision hh3 (Ne.symm hab) hcd had
            · by_cases hbd : b = d
              · subst hbd
                have heq : ∀ i : ι,
                    (if h i a = h i b ∧ h i c = h i b then (1 : ℝ) else 0) =
                      if h i b = h i a ∧ h i b = h i c then 1 else 0 := by
                  intro i; by_cases h' : h i a = h i b <;> simp [h', eq_comm]
                simp_rw [heq]
                simpa [p] using expect_triple_collision hh3 (Ne.symm hab) (Ne.symm hcd) hac
              · simpa [p] using expect_disjoint_pair_collision hh hab hac had hbc hbd hcd

/-- Zero-sum reduction for the 4-point collision kernel: whenever `f₁, f₂, f₃, f₄` each sum
to zero, the terms depending on fewer than all four indices vanish. -/
private theorem sum_four_collision_zeroSum [Fintype X] [Nonempty Y]
    {h : ι → X → Y} (hh : IsKWiseIndependentHash 4 h)
    {f₁ f₂ f₃ f₄ : X → ℝ}
    (hf₁ : ∑ x, f₁ x = 0) (hf₄ : ∑ x, f₄ x = 0) :
    let p : ℝ := (1 : ℝ) / Fintype.card Y
    let αc : ℝ := (1 - p) ^ 2
    let βc : ℝ := p * (1 - p)
    ∑ a, ∑ b, ∑ c, ∑ d,
        (𝔼 i : ι, (if h i a = h i b then (1 : ℝ) else 0) *
          (if h i c = h i d then (1 : ℝ) else 0)) * (f₁ a * f₂ b * f₃ c * f₄ d) =
      αc * (∑ a, f₁ a * f₂ a) * (∑ c, f₃ c * f₄ c) +
        βc * (∑ a, f₁ a * f₃ a) * (∑ b, f₂ b * f₄ b) +
        βc * (∑ a, f₁ a * f₄ a) * (∑ b, f₂ b * f₃ b) -
        2 * βc * ∑ a, f₁ a * f₂ a * f₃ a * f₄ a := by
  classical
  intro p αc βc
  simp_rw [expect_collision_pair_eq hh]
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, p ^ 2 * (f₁ a * f₂ b * f₃ c * f₄ d) = 0 := by
    have hz : ∀ a b c, ∑ d, p ^ 2 * (f₁ a * f₂ b * f₃ c * f₄ d) = 0 := fun a b c ↦ by
      have hr : ∀ d, p ^ 2 * (f₁ a * f₂ b * f₃ c * f₄ d) = (p ^ 2 * f₁ a * f₂ b * f₃ c) * f₄ d :=
        fun _ ↦ by ring
      simp_rw [hr, ← mul_sum, hf₄, mul_zero]
    simp_rw [hz, sum_const_zero]
  have h2 : ∑ a, ∑ b, ∑ c, ∑ d,
      βc * (if a = b then (1 : ℝ) else 0) * (f₁ a * f₂ b * f₃ c * f₄ d) = 0 := by
    have hz : ∀ a b c,
        ∑ d, βc * (if a = b then (1 : ℝ) else 0) * (f₁ a * f₂ b * f₃ c * f₄ d) = 0 :=
      fun a b c ↦ by
        have hr : ∀ d, βc * (if a = b then (1 : ℝ) else 0) * (f₁ a * f₂ b * f₃ c * f₄ d) =
            (βc * (if a = b then (1 : ℝ) else 0) * f₁ a * f₂ b * f₃ c) * f₄ d :=
          fun _ ↦ by ring
        simp_rw [hr, ← mul_sum, hf₄, mul_zero]
    simp_rw [hz, sum_const_zero]
  have h3 : ∑ a, ∑ b, ∑ c, ∑ d,
      βc * (if c = d then (1 : ℝ) else 0) * (f₁ a * f₂ b * f₃ c * f₄ d) = 0 := by
    have hz : ∀ b c d,
        ∑ a, βc * (if c = d then (1 : ℝ) else 0) * (f₁ a * f₂ b * f₃ c * f₄ d) = 0 :=
      fun b c d ↦ by
        have hr : ∀ a, βc * (if c = d then (1 : ℝ) else 0) * (f₁ a * f₂ b * f₃ c * f₄ d) =
            (βc * (if c = d then (1 : ℝ) else 0) * f₂ b * f₃ c * f₄ d) * f₁ a :=
          fun _ ↦ by ring
        simp_rw [hr, ← mul_sum, hf₁, mul_zero]
    calc ∑ a, ∑ b, ∑ c, ∑ d,
          βc * (if c = d then (1 : ℝ) else 0) * (f₁ a * f₂ b * f₃ c * f₄ d)
        = ∑ b, ∑ a, ∑ c, ∑ d,
          βc * (if c = d then (1 : ℝ) else 0) * (f₁ a * f₂ b * f₃ c * f₄ d) := sum_comm
      _ = ∑ b, ∑ c, ∑ a, ∑ d,
          βc * (if c = d then (1 : ℝ) else 0) * (f₁ a * f₂ b * f₃ c * f₄ d) :=
            sum_congr rfl fun _ _ ↦ sum_comm
      _ = ∑ b, ∑ c, ∑ d, ∑ a,
          βc * (if c = d then (1 : ℝ) else 0) * (f₁ a * f₂ b * f₃ c * f₄ d) :=
            sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_comm
      _ = 0 := by simp_rw [hz, sum_const_zero]
  have hP1 : ∑ a, ∑ b, ∑ c, ∑ d,
      αc * ((if a = b then (1 : ℝ) else 0) * (if c = d then (1 : ℝ) else 0)) *
        (f₁ a * f₂ b * f₃ c * f₄ d) =
      αc * (∑ a, f₁ a * f₂ a) * (∑ c, f₃ c * f₄ c) := by
    have hinner : ∀ a b c : X,
        ∑ d, αc * ((if a = b then (1 : ℝ) else 0) * (if c = d then (1 : ℝ) else 0)) *
          (f₁ a * f₂ b * f₃ c * f₄ d) =
        αc * (if a = b then (1 : ℝ) else 0) * (f₁ a * f₂ b) * (f₃ c * f₄ c) := by
      intro a b c
      rw [Finset.sum_eq_single c]
      · simp only [↓reduceIte, mul_one]; ring
      · intro d _ hdc; simp [Ne.symm hdc]
      · intro h'; exact absurd (mem_univ _) h'
    simp_rw [hinner]
    have hinner2 : ∀ a : X,
        ∑ b, ∑ c, αc * (if a = b then (1 : ℝ) else 0) * (f₁ a * f₂ b) * (f₃ c * f₄ c) =
        ∑ c, αc * (f₁ a * f₂ a) * (f₃ c * f₄ c) := by
      intro a
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [Ne.symm hba]
      · intro h'; exact absurd (mem_univ _) h'
    simp_rw [hinner2, ← mul_sum, ← sum_mul, ← mul_sum]
  have hP2 : ∑ a, ∑ b, ∑ c, ∑ d,
      βc * ((if a = c then (1 : ℝ) else 0) * (if b = d then (1 : ℝ) else 0)) *
        (f₁ a * f₂ b * f₃ c * f₄ d) =
      βc * (∑ a, f₁ a * f₃ a) * (∑ b, f₂ b * f₄ b) := by
    have hinner : ∀ a b c : X,
        ∑ d, βc * ((if a = c then (1 : ℝ) else 0) * (if b = d then (1 : ℝ) else 0)) *
          (f₁ a * f₂ b * f₃ c * f₄ d) =
        βc * (if a = c then (1 : ℝ) else 0) * (f₁ a * f₃ c) * (f₂ b * f₄ b) := by
      intro a b c
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte, mul_one]; ring
      · intro d _ hdb; simp [Ne.symm hdb]
      · intro h'; exact absurd (mem_univ _) h'
    simp_rw [hinner]
    have hinner2 : ∀ a b : X,
        ∑ c, βc * (if a = c then (1 : ℝ) else 0) * (f₁ a * f₃ c) * (f₂ b * f₄ b) =
        βc * (f₁ a * f₃ a) * (f₂ b * f₄ b) := by
      intro a b
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca; simp [Ne.symm hca]
      · intro h'; exact absurd (mem_univ _) h'
    simp_rw [hinner2, ← mul_sum, ← sum_mul, ← mul_sum]
  have hP3 : ∑ a, ∑ b, ∑ c, ∑ d,
      βc * ((if a = d then (1 : ℝ) else 0) * (if b = c then (1 : ℝ) else 0)) *
        (f₁ a * f₂ b * f₃ c * f₄ d) =
      βc * (∑ a, f₁ a * f₄ a) * (∑ b, f₂ b * f₃ b) := by
    have hinner : ∀ a b c : X,
        ∑ d, βc * ((if a = d then (1 : ℝ) else 0) * (if b = c then (1 : ℝ) else 0)) *
          (f₁ a * f₂ b * f₃ c * f₄ d) =
        βc * (if b = c then (1 : ℝ) else 0) * (f₁ a * f₄ a) * (f₂ b * f₃ c) := by
      intro a b c
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, one_mul]; ring
      · intro d _ hda; simp [Ne.symm hda]
      · intro h'; exact absurd (mem_univ _) h'
    simp_rw [hinner]
    have hinner2 : ∀ a b : X,
        ∑ c, βc * (if b = c then (1 : ℝ) else 0) * (f₁ a * f₄ a) * (f₂ b * f₃ c) =
        βc * (f₁ a * f₄ a) * (f₂ b * f₃ b) := by
      intro a b
      rw [Finset.sum_eq_single b]
      · simp
      · intro c _ hcb; simp [Ne.symm hcb]
      · intro h'; exact absurd (mem_univ _) h'
    simp_rw [hinner2, ← mul_sum, ← sum_mul, ← mul_sum]
  have hD : ∑ a, ∑ b, ∑ c, ∑ d,
      2 * βc * ((if a = b then (1 : ℝ) else 0) * (if c = d then (1 : ℝ) else 0) *
        (if a = c then (1 : ℝ) else 0)) * (f₁ a * f₂ b * f₃ c * f₄ d) =
      2 * βc * ∑ a, f₁ a * f₂ a * f₃ a * f₄ a := by
    have hinner : ∀ a b c : X,
        ∑ d, 2 * βc * ((if a = b then (1 : ℝ) else 0) * (if c = d then (1 : ℝ) else 0) *
          (if a = c then (1 : ℝ) else 0)) * (f₁ a * f₂ b * f₃ c * f₄ d) =
        2 * βc * ((if a = b then (1 : ℝ) else 0) * (if a = c then (1 : ℝ) else 0)) *
          (f₁ a * f₂ b * f₃ c * f₄ c) := by
      intro a b c
      rw [Finset.sum_eq_single c]
      · simp
      · intro d _ hdc; simp [Ne.symm hdc]
      · intro h'; exact absurd (mem_univ _) h'
    simp_rw [hinner]
    have hinner2 : ∀ a b : X,
        ∑ c, 2 * βc * ((if a = b then (1 : ℝ) else 0) * (if a = c then (1 : ℝ) else 0)) *
          (f₁ a * f₂ b * f₃ c * f₄ c) =
        2 * βc * (if a = b then (1 : ℝ) else 0) * (f₁ a * f₂ b * f₃ a * f₄ a) := by
      intro a b
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca; simp [Ne.symm hca]
      · intro h'; exact absurd (mem_univ _) h'
    simp_rw [hinner2]
    have hinner3 : ∀ a : X,
        ∑ b, 2 * βc * (if a = b then (1 : ℝ) else 0) * (f₁ a * f₂ b * f₃ a * f₄ a) =
        2 * βc * (f₁ a * f₂ a * f₃ a * f₄ a) := by
      intro a
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [Ne.symm hba]
      · intro h'; exact absurd (mem_univ _) h'
    simp_rw [hinner3, ← mul_sum]
  have hsplit : ∀ a b c d : X,
      (((1 : ℝ) / Fintype.card Y) ^ 2 +
          ((1 : ℝ) / Fintype.card Y) * (1 - (1 : ℝ) / Fintype.card Y) *
            ((if a = b then (1 : ℝ) else 0) + (if c = d then 1 else 0)) +
          (1 - (1 : ℝ) / Fintype.card Y) ^ 2 *
            ((if a = b then 1 else 0) * (if c = d then 1 else 0)) +
          ((1 : ℝ) / Fintype.card Y) * (1 - (1 : ℝ) / Fintype.card Y) *
            ((if a = c then 1 else 0) * (if b = d then 1 else 0) +
              (if a = d then 1 else 0) * (if b = c then 1 else 0) -
              2 * (if a = b then 1 else 0) * (if c = d then 1 else 0) *
                (if a = c then 1 else 0))) *
        (f₁ a * f₂ b * f₃ c * f₄ d) =
      p ^ 2 * (f₁ a * f₂ b * f₃ c * f₄ d) +
        βc * (if a = b then 1 else 0) * (f₁ a * f₂ b * f₃ c * f₄ d) +
        βc * (if c = d then 1 else 0) * (f₁ a * f₂ b * f₃ c * f₄ d) +
        αc * ((if a = b then 1 else 0) * (if c = d then 1 else 0)) *
          (f₁ a * f₂ b * f₃ c * f₄ d) +
        βc * ((if a = c then 1 else 0) * (if b = d then 1 else 0)) *
          (f₁ a * f₂ b * f₃ c * f₄ d) +
        βc * ((if a = d then 1 else 0) * (if b = c then 1 else 0)) *
          (f₁ a * f₂ b * f₃ c * f₄ d) -
        2 * βc * ((if a = b then 1 else 0) * (if c = d then 1 else 0) *
          (if a = c then 1 else 0)) * (f₁ a * f₂ b * f₃ c * f₄ d) := by
    intro a b c d
    ring
  simp_rw [hsplit, sum_sub_distrib, sum_add_distrib]
  rw [h1, h2, h3, hP1, hP2, hP3, hD]
  ring

end HashCollisions

/-! ### Unbiased Estimator and Variance -/

section Moments

variable {α β ι₁ ι₂ : Type*} [Fintype α] [Fintype β] [Fintype ι₁] [Fintype ι₂]

/-- **Expectation of the compressed squared $\ell_2$ norm** (Section 4.1):
for independent pairwise independent hashes $h_1, h_2$ into `Fin A` ($A \ge 1$) and any
zero-marginal matrix $\Delta$,
$\mathbb{E}[\|\tilde{\Delta}\|^2] = (1 - 1 / A)^2 \|\Delta\|^2$. -/
theorem expect_l2DiffSq_compress {A : ℕ} (hA : 1 ≤ A)
    {h₁ : ι₁ → α → Fin A} {h₂ : ι₂ → β → Fin A}
    (hh₁ : IsKWiseIndependentHash 2 h₁) (hh₂ : IsKWiseIndependentHash 2 h₂)
    {Δ : α → β → ℝ} (hΔ : HasZeroMarginals Δ) :
    𝔼 p : ι₁ × ι₂, l2DiffSq (compressMatrix (h₁ p.1) (h₂ p.2) Δ) =
      (1 - 1 / (A : ℝ)) ^ 2 * l2DiffSq Δ := by
  classical
  have : Nonempty (Fin A) := ⟨⟨0, by omega⟩⟩
  simp_rw [l2DiffSq_compressMatrix_eq_quad]
  rw [expect_sum_comm]
  have hstep : ∀ i : α,
      𝔼 p : ι₁ × ι₂, ∑ j, ∑ k, ∑ l,
          (if h₁ p.1 i = h₁ p.1 k then (1 : ℝ) else 0) *
            (if h₂ p.2 j = h₂ p.2 l then (1 : ℝ) else 0) * (Δ i j * Δ k l) =
      ∑ j, ∑ k, ∑ l,
        (1 / (A : ℝ) + (1 - 1 / (A : ℝ)) * (if i = k then (1 : ℝ) else 0)) *
          (1 / (A : ℝ) + (1 - 1 / (A : ℝ)) * (if j = l then (1 : ℝ) else 0)) *
          (Δ i j * Δ k l) := by
    intro i
    rw [expect_sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [expect_sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [expect_sum_comm]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [← expect_mul, expect_prod_swap_cm]
    have hfac :
        𝔼 p₂ : ι₂, 𝔼 p₁ : ι₁,
            (if h₁ p₁ i = h₁ p₁ k then (1 : ℝ) else 0) *
              (if h₂ p₂ j = h₂ p₂ l then (1 : ℝ) else 0) =
        (𝔼 p₁ : ι₁, if h₁ p₁ i = h₁ p₁ k then (1 : ℝ) else 0) *
          (𝔼 p₂ : ι₂, if h₂ p₂ j = h₂ p₂ l then (1 : ℝ) else 0) := by
      simp_rw [← expect_mul, ← mul_expect]
    rw [hfac, expect_collision_eq hh₁ i k, expect_collision_eq hh₂ j l, Fintype.card_fin]
  simp_rw [hstep]
  set q : ℝ := 1 / (A : ℝ)
  have hsplit : ∀ i j k l,
      (q + (1 - q) * (if i = k then (1 : ℝ) else 0)) *
        (q + (1 - q) * (if j = l then (1 : ℝ) else 0)) * (Δ i j * Δ k l) =
      q ^ 2 * (Δ i j * Δ k l) +
        q * (1 - q) * (if i = k then (1 : ℝ) else 0) * (Δ i j * Δ k l) +
        q * (1 - q) * (if j = l then (1 : ℝ) else 0) * (Δ i j * Δ k l) +
        (1 - q) ^ 2 * ((if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0)) *
          (Δ i j * Δ k l) := fun _ _ _ _ ↦ by ring
  simp_rw [hsplit, sum_add_distrib]
  have h01 : ∑ i, ∑ j, ∑ k, ∑ l, q ^ 2 * (Δ i j * Δ k l) = 0 := by
    have hz : ∀ i j k, ∑ l, q ^ 2 * (Δ i j * Δ k l) = 0 := fun i j k ↦ by
      have hr : ∀ l, q ^ 2 * (Δ i j * Δ k l) = (q ^ 2 * Δ i j) * Δ k l := fun _ ↦ by ring
      simp_rw [hr, ← mul_sum, hΔ.1 k, mul_zero]
    simp_rw [hz, sum_const_zero]
  have h02 : ∑ i, ∑ j, ∑ k, ∑ l,
      q * (1 - q) * (if i = k then (1 : ℝ) else 0) * (Δ i j * Δ k l) = 0 := by
    have hz : ∀ i j k, ∑ l,
        q * (1 - q) * (if i = k then (1 : ℝ) else 0) * (Δ i j * Δ k l) = 0 := fun i j k ↦ by
      have hr : ∀ l, q * (1 - q) * (if i = k then (1 : ℝ) else 0) * (Δ i j * Δ k l) =
          (q * (1 - q) * (if i = k then (1 : ℝ) else 0) * Δ i j) * Δ k l := fun _ ↦ by ring
      simp_rw [hr, ← mul_sum, hΔ.1 k, mul_zero]
    simp_rw [hz, sum_const_zero]
  have h03 : ∑ i, ∑ j, ∑ k, ∑ l,
      q * (1 - q) * (if j = l then (1 : ℝ) else 0) * (Δ i j * Δ k l) = 0 := by
    have hz : ∀ i j l, ∑ k,
        q * (1 - q) * (if j = l then (1 : ℝ) else 0) * (Δ i j * Δ k l) = 0 := fun i j l ↦ by
      have hr : ∀ k, q * (1 - q) * (if j = l then (1 : ℝ) else 0) * (Δ i j * Δ k l) =
          (q * (1 - q) * (if j = l then (1 : ℝ) else 0) * Δ i j) * Δ k l := fun _ ↦ by ring
      simp_rw [hr, ← mul_sum, hΔ.2 l, mul_zero]
    have hswap : ∀ i j,
        ∑ k, ∑ l, q * (1 - q) * (if j = l then (1 : ℝ) else 0) * (Δ i j * Δ k l) =
        ∑ l, ∑ k, q * (1 - q) * (if j = l then (1 : ℝ) else 0) * (Δ i j * Δ k l) :=
      fun _ _ ↦ sum_comm
    simp_rw [hswap, hz, sum_const_zero]
  have hdiag : ∑ i, ∑ j, ∑ k, ∑ l,
      (1 - q) ^ 2 * ((if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0)) *
        (Δ i j * Δ k l) =
      (1 - q) ^ 2 * l2DiffSq Δ := by
    have hinner : ∀ i j k,
        ∑ l, (1 - q) ^ 2 * ((if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0)) *
          (Δ i j * Δ k l) =
        (1 - q) ^ 2 * (if i = k then (1 : ℝ) else 0) * (Δ i j * Δ k j) := by
      intro i j k
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [Ne.symm hlj]
      · intro h'; exact absurd (mem_univ _) h'
    simp_rw [hinner]
    have hinner2 : ∀ i j,
        ∑ k, (1 - q) ^ 2 * (if i = k then (1 : ℝ) else 0) * (Δ i j * Δ k j) =
        (1 - q) ^ 2 * (Δ i j) ^ 2 := by
      intro i j
      rw [Finset.sum_eq_single i]
      · simp [sq]
      · intro k _ hki; simp [Ne.symm hki]
      · intro h'; exact absurd (mem_univ _) h'
    simp_rw [hinner2]
    exact sum_mul_sq_eq_mul_l2DiffSq ((1 - q) ^ 2) Δ
  rw [h01, h02, h03, hdiag]
  ring

/-- Expectation of the collision cross-term $X$ (Section 4.1):
$\mathbb{E}[X] = -(2 / A - 1 / A^2) \|\Delta\|^2$. -/
theorem expect_collisionTerm [DecidableEq α] [DecidableEq β] {A : ℕ} (hA : 1 ≤ A)
    {h₁ : ι₁ → α → Fin A} {h₂ : ι₂ → β → Fin A}
    (hh₁ : IsKWiseIndependentHash 2 h₁) (hh₂ : IsKWiseIndependentHash 2 h₂)
    {Δ : α → β → ℝ} (hΔ : HasZeroMarginals Δ) :
    𝔼 p : ι₁ × ι₂, collisionTerm (h₁ p.1) (h₂ p.2) Δ =
      -(2 / (A : ℝ) - 1 / (A : ℝ) ^ 2) * l2DiffSq Δ := by
  have : Nonempty (ι₁ × ι₂) := ⟨(Classical.choice hh₁.nonempty, Classical.choice hh₂.nonempty)⟩
  have hdec : ∀ p : ι₁ × ι₂,
      collisionTerm (h₁ p.1) (h₂ p.2) Δ =
        l2DiffSq (compressMatrix (h₁ p.1) (h₂ p.2) Δ) - l2DiffSq Δ := fun p ↦ by
    linarith [l2DiffSq_compressMatrix_eq_add_collision (h₁ p.1) (h₂ p.2) Δ]
  simp_rw [hdec]
  rw [expect_sub_distrib, Fintype.expect_const, expect_l2DiffSq_compress hA hh₁ hh₂ hΔ]
  ring

/-- **Lemma (, Unbiased Estimator)**: For $A \ge 2$, independent pairwise
independent hash families $h_1, h_2$, and any zero-marginal matrix $\Delta$,
$\|\tilde{\Delta}\|^2 / (1 - 1 / A)^2$ is an unbiased estimator of $\|\Delta\|^2$. -/
theorem expect_counterMatrixEstimator {A : ℕ} (hA : 2 ≤ A)
    {h₁ : ι₁ → α → Fin A} {h₂ : ι₂ → β → Fin A}
    (hh₁ : IsKWiseIndependentHash 2 h₁) (hh₂ : IsKWiseIndependentHash 2 h₂)
    {Δ : α → β → ℝ} (hΔ : HasZeroMarginals Δ) :
    𝔼 p : ι₁ × ι₂, counterMatrixEstimator (h₁ p.1) (h₂ p.2) Δ = l2DiffSq Δ := by
  simp only [counterMatrixEstimator_eq_div]
  rw [← expect_div, expect_l2DiffSq_compress (by omega) hh₁ hh₂ hΔ]
  have hApos : (1 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 1 < A)
  have hden : (1 - 1 / (A : ℝ)) ^ 2 ≠ 0 := by
    apply pow_ne_zero
    have : 1 / (A : ℝ) < 1 := (div_lt_one (by linarith)).mpr hApos
    linarith
  exact mul_div_cancel_left₀ (l2DiffSq Δ) hden

/-- **Remark (`main.tex:423`)**: When $A = 1$, the compressed difference matrix vanishes
identically, so $\|\tilde{\Delta}\|^2 = 0$ for every hash pair. -/
theorem l2DiffSq_compress_one (h₁ : α → Fin 1) (h₂ : β → Fin 1)
    {Δ : α → β → ℝ} (hΔ : HasZeroMarginals Δ) :
    l2DiffSq (compressMatrix h₁ h₂ Δ) = 0 := by
  rw [l2DiffSq_eq_zero_iff]
  intro a b
  rw [compressMatrix_fin_one]
  exact hΔ.sum_all

/-- Exact second moment of $\|\tilde{\Delta}\|^2$ under independent $4$-wise independent hashes. -/
theorem expect_l2DiffSq_compress_sq {A : ℕ} (hA : 1 ≤ A)
    {h₁ : ι₁ → α → Fin A} {h₂ : ι₂ → β → Fin A}
    (hh₁ : IsKWiseIndependentHash 4 h₁) (hh₂ : IsKWiseIndependentHash 4 h₂)
    {Δ : α → β → ℝ} (hΔ : HasZeroMarginals Δ) :
    let p : ℝ := 1 / (A : ℝ)
    let αc : ℝ := (1 - p) ^ 2
    let βc : ℝ := p * (1 - p)
    𝔼 q : ι₁ × ι₂, (l2DiffSq (compressMatrix (h₁ q.1) (h₂ q.2) Δ)) ^ 2 =
      (αc ^ 2 + 2 * βc ^ 2) * (l2DiffSq Δ) ^ 2 +
        (4 * αc * βc + 2 * βc ^ 2) * gramNormSq Δ -
        (2 * αc * βc + 4 * βc ^ 2) * (rowSqNormSq Δ + colSqNormSq Δ) +
        4 * βc ^ 2 * entryFourthSum Δ := by
  classical
  intro p αc βc
  have : Nonempty (Fin A) := ⟨⟨0, by omega⟩⟩
  have hp_card : (1 : ℝ) / Fintype.card (Fin A) = p := by simp [p]
  -- Expand the square of the quadratic sum over 4-tuples of indices.
  have hsq : ∀ q : ι₁ × ι₂,
      (l2DiffSq (compressMatrix (h₁ q.1) (h₂ q.2) Δ)) ^ 2 =
      ∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄,
        (if h₂ q.2 j₁ = h₂ q.2 j₂ then (1 : ℝ) else 0) *
          (if h₂ q.2 j₃ = h₂ q.2 j₄ then (1 : ℝ) else 0) *
        (∑ a, ∑ b, ∑ c, ∑ d,
          (if h₁ q.1 a = h₁ q.1 b then (1 : ℝ) else 0) *
            (if h₁ q.1 c = h₁ q.1 d then (1 : ℝ) else 0) *
            (Δ a j₁ * Δ b j₂ * Δ c j₃ * Δ d j₄)) := by
    intro q
    rw [l2DiffSq_compressMatrix_eq_quad, sq]
    have hre :
        (∑ i, ∑ j, ∑ k, ∑ l,
          (if h₁ q.1 i = h₁ q.1 k then (1 : ℝ) else 0) *
            (if h₂ q.2 j = h₂ q.2 l then (1 : ℝ) else 0) * (Δ i j * Δ k l)) =
        ∑ p2 : β × β, (if h₂ q.2 p2.1 = h₂ q.2 p2.2 then (1 : ℝ) else 0) *
          (∑ p1 : α × α, (if h₁ q.1 p1.1 = h₁ q.1 p1.2 then (1 : ℝ) else 0) *
            (Δ p1.1 p2.1 * Δ p1.2 p2.2)) := by
      simp only [Fintype.sum_prod_type, mul_sum]
      calc ∑ i, ∑ j, ∑ k, ∑ l,
            (if h₁ q.1 i = h₁ q.1 k then (1 : ℝ) else 0) *
              (if h₂ q.2 j = h₂ q.2 l then (1 : ℝ) else 0) * (Δ i j * Δ k l)
          = ∑ j, ∑ i, ∑ k, ∑ l,
            (if h₁ q.1 i = h₁ q.1 k then (1 : ℝ) else 0) *
              (if h₂ q.2 j = h₂ q.2 l then (1 : ℝ) else 0) * (Δ i j * Δ k l) := sum_comm
        _ = ∑ j, ∑ i, ∑ l, ∑ k,
            (if h₁ q.1 i = h₁ q.1 k then (1 : ℝ) else 0) *
              (if h₂ q.2 j = h₂ q.2 l then (1 : ℝ) else 0) * (Δ i j * Δ k l) :=
                sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_comm
        _ = ∑ j, ∑ l, ∑ i, ∑ k,
            (if h₁ q.1 i = h₁ q.1 k then (1 : ℝ) else 0) *
              (if h₂ q.2 j = h₂ q.2 l then (1 : ℝ) else 0) * (Δ i j * Δ k l) :=
                sum_congr rfl fun _ _ ↦ sum_comm
        _ = ∑ j, ∑ l, ∑ i, ∑ k,
            (if h₂ q.2 j = h₂ q.2 l then (1 : ℝ) else 0) *
              ((if h₁ q.1 i = h₁ q.1 k then (1 : ℝ) else 0) * (Δ i j * Δ k l)) :=
                sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦
                  sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    rw [hre, Fintype.sum_mul_sum]
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun j₁ _ ↦ sum_congr rfl fun j₂ _ ↦
      sum_congr rfl fun j₃ _ ↦ sum_congr rfl fun j₄ _ ↦ ?_
    have hmul :
        (if h₂ q.2 j₁ = h₂ q.2 j₂ then (1 : ℝ) else 0) *
            (∑ a, ∑ b, (if h₁ q.1 a = h₁ q.1 b then (1 : ℝ) else 0) * (Δ a j₁ * Δ b j₂)) *
          ((if h₂ q.2 j₃ = h₂ q.2 j₄ then (1 : ℝ) else 0) *
            (∑ c, ∑ d, (if h₁ q.1 c = h₁ q.1 d then (1 : ℝ) else 0) * (Δ c j₃ * Δ d j₄))) =
        (if h₂ q.2 j₁ = h₂ q.2 j₂ then (1 : ℝ) else 0) *
          (if h₂ q.2 j₃ = h₂ q.2 j₄ then (1 : ℝ) else 0) *
          ((∑ a, ∑ b, (if h₁ q.1 a = h₁ q.1 b then (1 : ℝ) else 0) * (Δ a j₁ * Δ b j₂)) *
            (∑ c, ∑ d, (if h₁ q.1 c = h₁ q.1 d then (1 : ℝ) else 0) * (Δ c j₃ * Δ d j₄))) := by
      ring
    rw [hmul]
    congr 1
    have hinner :
        (∑ a, ∑ b, (if h₁ q.1 a = h₁ q.1 b then (1 : ℝ) else 0) * (Δ a j₁ * Δ b j₂)) *
          (∑ c, ∑ d, (if h₁ q.1 c = h₁ q.1 d then (1 : ℝ) else 0) * (Δ c j₃ * Δ d j₄)) =
        ∑ p1 : α × α, ∑ p2 : α × α,
          ((if h₁ q.1 p1.1 = h₁ q.1 p1.2 then (1 : ℝ) else 0) * (Δ p1.1 j₁ * Δ p1.2 j₂)) *
          ((if h₁ q.1 p2.1 = h₁ q.1 p2.2 then (1 : ℝ) else 0) * (Δ p2.1 j₃ * Δ p2.2 j₄)) := by
      rw [← Fintype.sum_mul_sum]
      simp only [Fintype.sum_prod_type]
    rw [hinner]
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦
      sum_congr rfl fun c _ ↦ sum_congr rfl fun d _ ↦ by ring
  simp_rw [hsq]
  rw [expect_prod_swap_cm]
  -- Step 1: average over `q₁ : ι₁` using `sum_four_collision_zeroSum` on the columns of `Δ`.
  have havg1 : ∀ q₂ : ι₂,
      𝔼 q₁ : ι₁,
        ∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄,
          (if h₂ q₂ j₁ = h₂ q₂ j₂ then (1 : ℝ) else 0) *
            (if h₂ q₂ j₃ = h₂ q₂ j₄ then (1 : ℝ) else 0) *
          (∑ a, ∑ b, ∑ c, ∑ d,
            (if h₁ q₁ a = h₁ q₁ b then (1 : ℝ) else 0) *
              (if h₁ q₁ c = h₁ q₁ d then (1 : ℝ) else 0) *
              (Δ a j₁ * Δ b j₂ * Δ c j₃ * Δ d j₄)) =
      ∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄,
        (if h₂ q₂ j₁ = h₂ q₂ j₂ then (1 : ℝ) else 0) *
          (if h₂ q₂ j₃ = h₂ q₂ j₄ then (1 : ℝ) else 0) *
        (αc * (∑ a, Δ a j₁ * Δ a j₂) * (∑ c, Δ c j₃ * Δ c j₄) +
          βc * (∑ a, Δ a j₁ * Δ a j₃) * (∑ b, Δ b j₂ * Δ b j₄) +
          βc * (∑ a, Δ a j₁ * Δ a j₄) * (∑ b, Δ b j₂ * Δ b j₃) -
          2 * βc * ∑ a, Δ a j₁ * Δ a j₂ * Δ a j₃ * Δ a j₄) := by
    intro q₂
    rw [expect_sum_comm]
    refine sum_congr rfl fun j₁ _ ↦ ?_
    rw [expect_sum_comm]
    refine sum_congr rfl fun j₂ _ ↦ ?_
    rw [expect_sum_comm]
    refine sum_congr rfl fun j₃ _ ↦ ?_
    rw [expect_sum_comm]
    refine sum_congr rfl fun j₄ _ ↦ ?_
    rw [← mul_expect]
    congr 1
    rw [expect_sum_comm]
    have hpush :
        ∑ a, 𝔼 q₁ : ι₁, ∑ b, ∑ c, ∑ d,
            (if h₁ q₁ a = h₁ q₁ b then (1 : ℝ) else 0) *
              (if h₁ q₁ c = h₁ q₁ d then (1 : ℝ) else 0) *
              (Δ a j₁ * Δ b j₂ * Δ c j₃ * Δ d j₄) =
        ∑ a, ∑ b, ∑ c, ∑ d,
            (𝔼 q₁ : ι₁, (if h₁ q₁ a = h₁ q₁ b then (1 : ℝ) else 0) *
              (if h₁ q₁ c = h₁ q₁ d then (1 : ℝ) else 0)) *
              (Δ a j₁ * Δ b j₂ * Δ c j₃ * Δ d j₄) := by
      refine sum_congr rfl fun a _ ↦ ?_
      rw [expect_sum_comm]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [expect_sum_comm]
      refine sum_congr rfl fun c _ ↦ ?_
      rw [expect_sum_comm]
      refine sum_congr rfl fun d _ ↦ ?_
      rw [← expect_mul]
    rw [hpush]
    have hcol4 := sum_four_collision_zeroSum hh₁ (f₂ := fun a ↦ Δ a j₂) (f₃ := fun a ↦ Δ a j₃)
      (hΔ.2 j₁) (hΔ.2 j₄)
    dsimp only at hcol4
    rw [hp_card] at hcol4
    exact hcol4
  simp_rw [havg1]
  -- Step 2: average over `q₂ : ι₂`, pulling expectation inside the 4-fold sum over `β`.
  have hpull2 :
      𝔼 q₂ : ι₂,
        ∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄,
          (if h₂ q₂ j₁ = h₂ q₂ j₂ then (1 : ℝ) else 0) *
            (if h₂ q₂ j₃ = h₂ q₂ j₄ then (1 : ℝ) else 0) *
          (αc * (∑ a, Δ a j₁ * Δ a j₂) * (∑ c, Δ c j₃ * Δ c j₄) +
            βc * (∑ a, Δ a j₁ * Δ a j₃) * (∑ b, Δ b j₂ * Δ b j₄) +
            βc * (∑ a, Δ a j₁ * Δ a j₄) * (∑ b, Δ b j₂ * Δ b j₃) -
            2 * βc * ∑ a, Δ a j₁ * Δ a j₂ * Δ a j₃ * Δ a j₄) =
      ∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄,
        (𝔼 q₂ : ι₂, (if h₂ q₂ j₁ = h₂ q₂ j₂ then (1 : ℝ) else 0) *
          (if h₂ q₂ j₃ = h₂ q₂ j₄ then (1 : ℝ) else 0)) *
        (αc * (∑ a, Δ a j₁ * Δ a j₂) * (∑ c, Δ c j₃ * Δ c j₄) +
          βc * (∑ a, Δ a j₁ * Δ a j₃) * (∑ b, Δ b j₂ * Δ b j₄) +
          βc * (∑ a, Δ a j₁ * Δ a j₄) * (∑ b, Δ b j₂ * Δ b j₃) -
          2 * βc * ∑ a, Δ a j₁ * Δ a j₂ * Δ a j₃ * Δ a j₄) := by
    rw [expect_sum_comm]
    refine sum_congr rfl fun j₁ _ ↦ ?_
    rw [expect_sum_comm]
    refine sum_congr rfl fun j₂ _ ↦ ?_
    rw [expect_sum_comm]
    refine sum_congr rfl fun j₃ _ ↦ ?_
    rw [expect_sum_comm]
    refine sum_congr rfl fun j₄ _ ↦ ?_
    rw [← expect_mul]
  rw [hpull2]
  set M₂ : β → β → β → β → ℝ := fun j₁ j₂ j₃ j₄ ↦
    𝔼 q₂ : ι₂, (if h₂ q₂ j₁ = h₂ q₂ j₂ then (1 : ℝ) else 0) *
      (if h₂ q₂ j₃ = h₂ q₂ j₄ then (1 : ℝ) else 0)
  have hM₂ : ∀ (f₁ f₂ f₃ f₄ : β → ℝ),
      ∑ j, f₁ j = 0 → ∑ j, f₄ j = 0 →
      ∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄, M₂ j₁ j₂ j₃ j₄ * (f₁ j₁ * f₂ j₂ * f₃ j₃ * f₄ j₄) =
        αc * (∑ j, f₁ j * f₂ j) * (∑ j, f₃ j * f₄ j) +
          βc * (∑ j, f₁ j * f₃ j) * (∑ j, f₂ j * f₄ j) +
          βc * (∑ j, f₁ j * f₄ j) * (∑ j, f₂ j * f₃ j) -
          2 * βc * ∑ j, f₁ j * f₂ j * f₃ j * f₄ j := fun f₁ f₂ f₃ f₄ h1 h4 ↦ by
    have hrow4 := sum_four_collision_zeroSum hh₂ (f₂ := f₂) (f₃ := f₃) h1 h4
    dsimp only at hrow4
    rw [hp_card] at hrow4
    exact hrow4
  -- Split into the 4 terms and evaluate each by `hM₂` on rows of `Δ`.
  have hsplit4 : ∀ j₁ j₂ j₃ j₄,
      M₂ j₁ j₂ j₃ j₄ *
        (αc * (∑ a, Δ a j₁ * Δ a j₂) * (∑ c, Δ c j₃ * Δ c j₄) +
          βc * (∑ a, Δ a j₁ * Δ a j₃) * (∑ b, Δ b j₂ * Δ b j₄) +
          βc * (∑ a, Δ a j₁ * Δ a j₄) * (∑ b, Δ b j₂ * Δ b j₃) -
          2 * βc * ∑ a, Δ a j₁ * Δ a j₂ * Δ a j₃ * Δ a j₄) =
      αc * (∑ p1 : α × α, M₂ j₁ j₂ j₃ j₄ * (Δ p1.1 j₁ * Δ p1.1 j₂ * Δ p1.2 j₃ * Δ p1.2 j₄)) +
        βc * (∑ p1 : α × α, M₂ j₁ j₂ j₃ j₄ * (Δ p1.1 j₁ * Δ p1.2 j₂ * Δ p1.1 j₃ * Δ p1.2 j₄)) +
        βc * (∑ p1 : α × α, M₂ j₁ j₂ j₃ j₄ * (Δ p1.1 j₁ * Δ p1.2 j₂ * Δ p1.2 j₃ * Δ p1.1 j₄)) -
        2 * βc * (∑ a : α, M₂ j₁ j₂ j₃ j₄ * (Δ a j₁ * Δ a j₂ * Δ a j₃ * Δ a j₄)) := by
    intro j₁ j₂ j₃ j₄
    simp only [Fintype.sum_prod_type]
    rw [mul_sub, mul_add, mul_add]
    have hT1 : M₂ j₁ j₂ j₃ j₄ * (αc * (∑ a, Δ a j₁ * Δ a j₂) * ∑ c, Δ c j₃ * Δ c j₄) =
        αc * ∑ a, ∑ c, M₂ j₁ j₂ j₃ j₄ * (Δ a j₁ * Δ a j₂ * Δ c j₃ * Δ c j₄) := by
      rw [mul_assoc αc, mul_left_comm (M₂ j₁ j₂ j₃ j₄) αc]
      congr 1
      rw [Fintype.sum_mul_sum, mul_sum]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun c _ ↦ by ring
    have hT2 : M₂ j₁ j₂ j₃ j₄ * (βc * (∑ a, Δ a j₁ * Δ a j₃) * ∑ b, Δ b j₂ * Δ b j₄) =
        βc * ∑ a, ∑ b, M₂ j₁ j₂ j₃ j₄ * (Δ a j₁ * Δ b j₂ * Δ a j₃ * Δ b j₄) := by
      rw [mul_assoc βc, mul_left_comm (M₂ j₁ j₂ j₃ j₄) βc]
      congr 1
      rw [Fintype.sum_mul_sum, mul_sum]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ ↦ by ring
    have hT3 : M₂ j₁ j₂ j₃ j₄ * (βc * (∑ a, Δ a j₁ * Δ a j₄) * ∑ b, Δ b j₂ * Δ b j₃) =
        βc * ∑ a, ∑ b, M₂ j₁ j₂ j₃ j₄ * (Δ a j₁ * Δ b j₂ * Δ b j₃ * Δ a j₄) := by
      rw [mul_assoc βc, mul_left_comm (M₂ j₁ j₂ j₃ j₄) βc]
      congr 1
      rw [Fintype.sum_mul_sum, mul_sum]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ ↦ by ring
    have hT4 : M₂ j₁ j₂ j₃ j₄ * (2 * βc * ∑ a, Δ a j₁ * Δ a j₂ * Δ a j₃ * Δ a j₄) =
        2 * βc * ∑ a, M₂ j₁ j₂ j₃ j₄ * (Δ a j₁ * Δ a j₂ * Δ a j₃ * Δ a j₄) := by
      rw [mul_left_comm (M₂ j₁ j₂ j₃ j₄) (2 * βc), mul_sum]
    rw [hT1, hT2, hT3, hT4]
  change ∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄, M₂ j₁ j₂ j₃ j₄ * _ = _
  simp_rw [hsplit4, sum_sub_distrib, sum_add_distrib]
  have hcomm_pair : ∀ (κ : ℝ) (F : (α × α) → β → β → β → β → ℝ),
      ∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄, κ * ∑ p1 : α × α, F p1 j₁ j₂ j₃ j₄ =
      κ * ∑ a : α, ∑ c : α, ∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄, F (a, c) j₁ j₂ j₃ j₄ := by
    intro κ F
    simp_rw [← mul_sum]
    congr 1
    have h1 : (∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄, ∑ p1 : α × α, F p1 j₁ j₂ j₃ j₄) =
        ∑ q : (β × β) × (β × β), ∑ p1 : α × α, F p1 q.1.1 q.1.2 q.2.1 q.2.2 := by
      simp only [Fintype.sum_prod_type]
    rw [h1, sum_comm]
    simp only [Fintype.sum_prod_type]
  have hcomm_one : ∀ (κ : ℝ) (F : α → β → β → β → β → ℝ),
      ∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄, κ * ∑ a : α, F a j₁ j₂ j₃ j₄ =
      κ * ∑ a : α, ∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄, F a j₁ j₂ j₃ j₄ := by
    intro κ F
    simp_rw [← mul_sum]
    congr 1
    have h1 : (∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄, ∑ a : α, F a j₁ j₂ j₃ j₄) =
        ∑ q : (β × β) × (β × β), ∑ a : α, F a q.1.1 q.1.2 q.2.1 q.2.2 := by
      simp only [Fintype.sum_prod_type]
    rw [h1, sum_comm]
    simp only [Fintype.sum_prod_type]
  rw [hcomm_pair αc (fun p1 j₁ j₂ j₃ j₄ ↦
        M₂ j₁ j₂ j₃ j₄ * (Δ p1.1 j₁ * Δ p1.1 j₂ * Δ p1.2 j₃ * Δ p1.2 j₄)),
    hcomm_pair βc (fun p1 j₁ j₂ j₃ j₄ ↦
        M₂ j₁ j₂ j₃ j₄ * (Δ p1.1 j₁ * Δ p1.2 j₂ * Δ p1.1 j₃ * Δ p1.2 j₄)),
    hcomm_pair βc (fun p1 j₁ j₂ j₃ j₄ ↦
        M₂ j₁ j₂ j₃ j₄ * (Δ p1.1 j₁ * Δ p1.2 j₂ * Δ p1.2 j₃ * Δ p1.1 j₄)),
    hcomm_one (2 * βc) (fun a j₁ j₂ j₃ j₄ ↦
        M₂ j₁ j₂ j₃ j₄ * (Δ a j₁ * Δ a j₂ * Δ a j₃ * Δ a j₄))]
  have hcol_id : ∑ a, ∑ c, ∑ j, (Δ a j) ^ 2 * (Δ c j) ^ 2 = colSqNormSq Δ := by
    calc ∑ a, ∑ c, ∑ j, (Δ a j) ^ 2 * (Δ c j) ^ 2
        = ∑ a, ∑ j, ∑ c, (Δ a j) ^ 2 * (Δ c j) ^ 2 := sum_congr rfl fun _ _ ↦ sum_comm
      _ = ∑ j, ∑ a, ∑ c, (Δ a j) ^ 2 * (Δ c j) ^ 2 := sum_comm
      _ = ∑ j, (∑ a, (Δ a j) ^ 2) ^ 2 :=
          sum_congr rfl fun j _ ↦ by rw [sq, Fintype.sum_mul_sum]
  have hnorm_id : ∑ a, (∑ j, (Δ a j) ^ 2) * ∑ c, ∑ j, (Δ c j) ^ 2 = (l2DiffSq Δ) ^ 2 := by
    rw [← sum_mul, ← sq]
    rfl
  have hS1 :
      ∑ a, ∑ c, ∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄,
          M₂ j₁ j₂ j₃ j₄ * (Δ a j₁ * Δ a j₂ * Δ c j₃ * Δ c j₄) =
      αc * (l2DiffSq Δ) ^ 2 + 2 * βc * gramNormSq Δ - 2 * βc * colSqNormSq Δ := by
    have hpt : ∀ a c : α,
        ∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄, M₂ j₁ j₂ j₃ j₄ * (Δ a j₁ * Δ a j₂ * Δ c j₃ * Δ c j₄) =
        αc * ((∑ j, (Δ a j) ^ 2) * (∑ j, (Δ c j) ^ 2)) +
          2 * βc * (∑ j, Δ a j * Δ c j) ^ 2 -
          2 * βc * ∑ j, (Δ a j) ^ 2 * (Δ c j) ^ 2 := by
      intro a c
      rw [hM₂ (Δ a) (Δ a) (Δ c) (Δ c) (hΔ.1 a) (hΔ.1 c)]
      have hs1 : ∑ j, Δ a j * Δ a j = ∑ j, (Δ a j) ^ 2 := sum_congr rfl fun _ _ ↦ by ring
      have hs2 : ∑ j, Δ c j * Δ c j = ∑ j, (Δ c j) ^ 2 := sum_congr rfl fun _ _ ↦ by ring
      have hs3 : ∑ j, Δ a j * Δ a j * Δ c j * Δ c j = ∑ j, (Δ a j) ^ 2 * (Δ c j) ^ 2 :=
        sum_congr rfl fun _ _ ↦ by ring
      rw [hs1, hs2, hs3]
      ring
    simp_rw [hpt, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    rw [hnorm_id, hcol_id]
    rfl
  have hS2 :
      ∑ a, ∑ b, ∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄,
          M₂ j₁ j₂ j₃ j₄ * (Δ a j₁ * Δ b j₂ * Δ a j₃ * Δ b j₄) =
      (αc + βc) * gramNormSq Δ + βc * (l2DiffSq Δ) ^ 2 - 2 * βc * colSqNormSq Δ := by
    have hpt : ∀ a b : α,
        ∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄, M₂ j₁ j₂ j₃ j₄ * (Δ a j₁ * Δ b j₂ * Δ a j₃ * Δ b j₄) =
        (αc + βc) * (∑ j, Δ a j * Δ b j) ^ 2 +
          βc * ((∑ j, (Δ a j) ^ 2) * (∑ j, (Δ b j) ^ 2)) -
          2 * βc * ∑ j, (Δ a j) ^ 2 * (Δ b j) ^ 2 := by
      intro a b
      rw [hM₂ (Δ a) (Δ b) (Δ a) (Δ b) (hΔ.1 a) (hΔ.1 b)]
      have hs1 : ∑ j, Δ a j * Δ a j = ∑ j, (Δ a j) ^ 2 := sum_congr rfl fun _ _ ↦ by ring
      have hs2 : ∑ j, Δ b j * Δ b j = ∑ j, (Δ b j) ^ 2 := sum_congr rfl fun _ _ ↦ by ring
      have hs3 : ∑ j, Δ b j * Δ a j = ∑ j, Δ a j * Δ b j := sum_congr rfl fun _ _ ↦ by ring
      have hs4 : ∑ j, Δ a j * Δ b j * Δ a j * Δ b j = ∑ j, (Δ a j) ^ 2 * (Δ b j) ^ 2 :=
        sum_congr rfl fun _ _ ↦ by ring
      rw [hs1, hs2, hs3, hs4]
      ring
    simp_rw [hpt, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    rw [hnorm_id, hcol_id]
    rfl
  have hS3 :
      ∑ a, ∑ b, ∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄,
          M₂ j₁ j₂ j₃ j₄ * (Δ a j₁ * Δ b j₂ * Δ b j₃ * Δ a j₄) =
      (αc + βc) * gramNormSq Δ + βc * (l2DiffSq Δ) ^ 2 - 2 * βc * colSqNormSq Δ := by
    have hpt : ∀ a b : α,
        ∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄, M₂ j₁ j₂ j₃ j₄ * (Δ a j₁ * Δ b j₂ * Δ b j₃ * Δ a j₄) =
        (αc + βc) * (∑ j, Δ a j * Δ b j) ^ 2 +
          βc * ((∑ j, (Δ a j) ^ 2) * (∑ j, (Δ b j) ^ 2)) -
          2 * βc * ∑ j, (Δ a j) ^ 2 * (Δ b j) ^ 2 := by
      intro a b
      rw [hM₂ (Δ a) (Δ b) (Δ b) (Δ a) (hΔ.1 a) (hΔ.1 a)]
      have hs1 : ∑ j, Δ a j * Δ a j = ∑ j, (Δ a j) ^ 2 := sum_congr rfl fun _ _ ↦ by ring
      have hs2 : ∑ j, Δ b j * Δ b j = ∑ j, (Δ b j) ^ 2 := sum_congr rfl fun _ _ ↦ by ring
      have hs3 : ∑ j, Δ b j * Δ a j = ∑ j, Δ a j * Δ b j := sum_congr rfl fun _ _ ↦ by ring
      have hs4 : ∑ j, Δ a j * Δ b j * Δ b j * Δ a j = ∑ j, (Δ a j) ^ 2 * (Δ b j) ^ 2 :=
        sum_congr rfl fun _ _ ↦ by ring
      rw [hs1, hs2, hs3, hs4]
      ring
    simp_rw [hpt, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    rw [hnorm_id, hcol_id]
    rfl
  have hS4 :
      ∑ a, ∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄,
          M₂ j₁ j₂ j₃ j₄ * (Δ a j₁ * Δ a j₂ * Δ a j₃ * Δ a j₄) =
      (αc + 2 * βc) * rowSqNormSq Δ - 2 * βc * entryFourthSum Δ := by
    have hpt : ∀ a : α,
        ∑ j₁, ∑ j₂, ∑ j₃, ∑ j₄, M₂ j₁ j₂ j₃ j₄ * (Δ a j₁ * Δ a j₂ * Δ a j₃ * Δ a j₄) =
        (αc + 2 * βc) * (∑ j, (Δ a j) ^ 2) ^ 2 - 2 * βc * ∑ j, (Δ a j) ^ 4 := by
      intro a
      rw [hM₂ (Δ a) (Δ a) (Δ a) (Δ a) (hΔ.1 a) (hΔ.1 a)]
      have hs1 : ∑ j, Δ a j * Δ a j = ∑ j, (Δ a j) ^ 2 := sum_congr rfl fun _ _ ↦ by ring
      have hs4 : ∑ j, Δ a j * Δ a j * Δ a j * Δ a j = ∑ j, (Δ a j) ^ 4 :=
        sum_congr rfl fun _ _ ↦ by ring
      rw [hs1, hs4]
      ring
    simp_rw [hpt, sum_sub_distrib, ← mul_sum]
    rfl
  rw [hS1, hS2, hS3, hS4]
  ring

/-- **Exact variance formula for the compressed squared $\ell_2$ norm** (Appendix):
under independent $4$-wise independent hash families into `Fin A` ($A \ge 1$) and any
zero-marginal matrix $\Delta$,
$$\mathrm{Var}[\|\tilde{\Delta}\|^2] =
  2\beta^2 \|\Delta\|^4 + (4\alpha\beta + 2\beta^2)\|\Delta\Delta^\top\|_F^2
  - (2\alpha\beta + 4\beta^2)(R + C) + 4\beta^2 Q,$$
where $\alpha = (1 - 1/A)^2$ and $\beta = (1/A)(1 - 1/A)$. -/
theorem variance_l2DiffSq_compress_eq {A : ℕ} (hA : 1 ≤ A)
    {h₁ : ι₁ → α → Fin A} {h₂ : ι₂ → β → Fin A}
    (hh₁ : IsKWiseIndependentHash 4 h₁) (hh₂ : IsKWiseIndependentHash 4 h₂)
    {Δ : α → β → ℝ} (hΔ : HasZeroMarginals Δ) :
    let p : ℝ := 1 / (A : ℝ)
    let αc : ℝ := (1 - p) ^ 2
    let βc : ℝ := p * (1 - p)
    𝔼 q : ι₁ × ι₂,
        (l2DiffSq (compressMatrix (h₁ q.1) (h₂ q.2) Δ) - αc * l2DiffSq Δ) ^ 2 =
      2 * βc ^ 2 * (l2DiffSq Δ) ^ 2 +
        (4 * αc * βc + 2 * βc ^ 2) * gramNormSq Δ -
        (2 * αc * βc + 4 * βc ^ 2) * (rowSqNormSq Δ + colSqNormSq Δ) +
        4 * βc ^ 2 * entryFourthSum Δ := by
  intro p αc βc
  have : Nonempty (ι₁ × ι₂) := ⟨(Classical.choice hh₁.nonempty, Classical.choice hh₂.nonempty)⟩
  have hmean := expect_l2DiffSq_compress hA (hh₁.mono (by norm_num)) (hh₂.mono (by norm_num)) hΔ
  have hsq := expect_l2DiffSq_compress_sq hA hh₁ hh₂ hΔ
  have hexp : ∀ q : ι₁ × ι₂,
      (l2DiffSq (compressMatrix (h₁ q.1) (h₂ q.2) Δ) - αc * l2DiffSq Δ) ^ 2 =
      (l2DiffSq (compressMatrix (h₁ q.1) (h₂ q.2) Δ)) ^ 2 -
        2 * (αc * l2DiffSq Δ) * l2DiffSq (compressMatrix (h₁ q.1) (h₂ q.2) Δ) +
        (αc * l2DiffSq Δ) ^ 2 := fun _ ↦ by ring
  simp_rw [hexp]
  rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const, hsq, hmean]
  simp only [αc, βc, p]
  ring

/-- **Sharp variance bound for $\|\tilde{\Delta}\|^2$**:
$\mathrm{Var}[\|\tilde{\Delta}\|^2] \le \frac{4}{A} (1 - 1 / A)^2 \|\Delta\|^4$. -/
theorem variance_l2DiffSq_compress_le_sharp {A : ℕ} (hA : 1 ≤ A)
    {h₁ : ι₁ → α → Fin A} {h₂ : ι₂ → β → Fin A}
    (hh₁ : IsKWiseIndependentHash 4 h₁) (hh₂ : IsKWiseIndependentHash 4 h₂)
    {Δ : α → β → ℝ} (hΔ : HasZeroMarginals Δ) :
    𝔼 q : ι₁ × ι₂,
        (l2DiffSq (compressMatrix (h₁ q.1) (h₂ q.2) Δ) -
          (1 - 1 / (A : ℝ)) ^ 2 * l2DiffSq Δ) ^ 2 ≤
      4 / (A : ℝ) * (1 - 1 / (A : ℝ)) ^ 2 * (l2DiffSq Δ) ^ 2 := by
  rw [variance_l2DiffSq_compress_eq hA hh₁ hh₂ hΔ]
  set p : ℝ := 1 / (A : ℝ)
  set αc : ℝ := (1 - p) ^ 2
  set βc : ℝ := p * (1 - p)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    exact div_le_one_of_le₀ hA1 (by linarith)
  have hα0 : 0 ≤ αc := sq_nonneg _
  have hβ0 : 0 ≤ βc := mul_nonneg hp0 (by linarith)
  have hG := gramNormSq_le_l2DiffSq_sq Δ
  have hR := entryFourthSum_le_rowSqNormSq Δ
  have hC := entryFourthSum_le_colSqNormSq Δ
  have hQ : 0 ≤ entryFourthSum Δ :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity
  have hterm1 : (4 * αc * βc + 2 * βc ^ 2) * gramNormSq Δ ≤
      (4 * αc * βc + 2 * βc ^ 2) * (l2DiffSq Δ) ^ 2 :=
    mul_le_mul_of_nonneg_left hG (by nlinarith)
  have hterm2 : 4 * βc ^ 2 * entryFourthSum Δ ≤
      (2 * αc * βc + 4 * βc ^ 2) * (rowSqNormSq Δ + colSqNormSq Δ) := by
    have hRC : 2 * entryFourthSum Δ ≤ rowSqNormSq Δ + colSqNormSq Δ := by linarith
    have h1 : 4 * βc ^ 2 * entryFourthSum Δ ≤ 2 * βc ^ 2 * (rowSqNormSq Δ + colSqNormSq Δ) := by
      nlinarith
    have h2 : 0 ≤ (2 * αc * βc + 2 * βc ^ 2) * (rowSqNormSq Δ + colSqNormSq Δ) :=
      mul_nonneg (by nlinarith) (by linarith)
    linarith
  have hid : 2 * βc ^ 2 + (4 * αc * βc + 2 * βc ^ 2) = 4 / (A : ℝ) * (1 - 1 / (A : ℝ)) ^ 2 := by
    simp only [αc, βc, p]
    ring
  nlinarith

/-- **Lemma (, Bounded Variance)**:
$\mathrm{Var}[\|\tilde{\Delta}\|^2] \le 8 \|\Delta\|^4 / A$ for all $A \ge 1$. -/
theorem variance_l2DiffSq_compress_le {A : ℕ} (hA : 1 ≤ A)
    {h₁ : ι₁ → α → Fin A} {h₂ : ι₂ → β → Fin A}
    (hh₁ : IsKWiseIndependentHash 4 h₁) (hh₂ : IsKWiseIndependentHash 4 h₂)
    {Δ : α → β → ℝ} (hΔ : HasZeroMarginals Δ) :
    𝔼 q : ι₁ × ι₂,
        (l2DiffSq (compressMatrix (h₁ q.1) (h₂ q.2) Δ) -
          (1 - 1 / (A : ℝ)) ^ 2 * l2DiffSq Δ) ^ 2 ≤
      8 * (l2DiffSq Δ) ^ 2 / (A : ℝ) := by
  refine (variance_l2DiffSq_compress_le_sharp hA hh₁ hh₂ hΔ).trans ?_
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hp0 : 0 ≤ 1 / (A : ℝ) := by positivity
  have hp1 : 1 / (A : ℝ) ≤ 1 := div_le_one_of_le₀ hA1 (by linarith)
  have hsq1 : (1 - 1 / (A : ℝ)) ^ 2 ≤ 1 := by nlinarith
  have hN : 0 ≤ (l2DiffSq Δ) ^ 2 := sq_nonneg _
  calc 4 / (A : ℝ) * (1 - 1 / (A : ℝ)) ^ 2 * (l2DiffSq Δ) ^ 2
      ≤ 4 / (A : ℝ) * 1 * (l2DiffSq Δ) ^ 2 := by gcongr
    _ ≤ 8 * (l2DiffSq Δ) ^ 2 / (A : ℝ) := by
        rw [mul_one, div_mul_eq_mul_div]
        gcongr
        nlinarith

/-- Variance bound for the rescaled unbiased Counter Matrix estimator
$\Upsilon = \|\tilde{\Delta}\|^2 / (1 - 1/A)^2$ ($A \ge 2$):
$\mathrm{Var}[\Upsilon] \le \frac{4}{A (1 - 1/A)^2} \|\Delta\|^4$. -/
theorem variance_counterMatrixEstimator_le {A : ℕ} (hA : 2 ≤ A)
    {h₁ : ι₁ → α → Fin A} {h₂ : ι₂ → β → Fin A}
    (hh₁ : IsKWiseIndependentHash 4 h₁) (hh₂ : IsKWiseIndependentHash 4 h₂)
    {Δ : α → β → ℝ} (hΔ : HasZeroMarginals Δ) :
    𝔼 q : ι₁ × ι₂, (counterMatrixEstimator (h₁ q.1) (h₂ q.2) Δ - l2DiffSq Δ) ^ 2 ≤
      4 / ((A : ℝ) * (1 - 1 / (A : ℝ)) ^ 2) * (l2DiffSq Δ) ^ 2 := by
  have hA1 : (1 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 1 < A)
  have hαpos : 0 < (1 - 1 / (A : ℝ)) ^ 2 := by
    apply sq_pos_of_pos
    have : 1 / (A : ℝ) < 1 := (div_lt_one (by linarith)).mpr hA1
    linarith
  have hscale : ∀ q : ι₁ × ι₂,
      (counterMatrixEstimator (h₁ q.1) (h₂ q.2) Δ - l2DiffSq Δ) ^ 2 =
      (l2DiffSq (compressMatrix (h₁ q.1) (h₂ q.2) Δ) -
        (1 - 1 / (A : ℝ)) ^ 2 * l2DiffSq Δ) ^ 2 / ((1 - 1 / (A : ℝ)) ^ 2) ^ 2 := by
    intro q
    simp only [counterMatrixEstimator_eq_div]
    field_simp [hαpos.ne']
  simp_rw [hscale]
  rw [← expect_div]
  have hsharp := variance_l2DiffSq_compress_le_sharp (by omega) hh₁ hh₂ hΔ
  have hdiv :
      (𝔼 q : ι₁ × ι₂,
        (l2DiffSq (compressMatrix (h₁ q.1) (h₂ q.2) Δ) -
          (1 - 1 / (A : ℝ)) ^ 2 * l2DiffSq Δ) ^ 2) / ((1 - 1 / (A : ℝ)) ^ 2) ^ 2 ≤
      (4 / (A : ℝ) * (1 - 1 / (A : ℝ)) ^ 2 * (l2DiffSq Δ) ^ 2) / ((1 - 1 / (A : ℝ)) ^ 2) ^ 2 :=
    div_le_div_of_nonneg_right hsharp (sq_nonneg _)
  refine hdiv.trans_eq ?_
  field_simp [hαpos.ne', (by linarith : (A : ℝ) ≠ 0)]

/-- For $A \ge 4$, the rescaled unbiased estimator also satisfies the $8 / A$ bound:
$\mathrm{Var}[\Upsilon] \le 8 \|\Delta\|^4 / A$. -/
theorem variance_counterMatrixEstimator_le_eight_div {A : ℕ} (hA : 4 ≤ A)
    {h₁ : ι₁ → α → Fin A} {h₂ : ι₂ → β → Fin A}
    (hh₁ : IsKWiseIndependentHash 4 h₁) (hh₂ : IsKWiseIndependentHash 4 h₂)
    {Δ : α → β → ℝ} (hΔ : HasZeroMarginals Δ) :
    𝔼 q : ι₁ × ι₂, (counterMatrixEstimator (h₁ q.1) (h₂ q.2) Δ - l2DiffSq Δ) ^ 2 ≤
      8 * (l2DiffSq Δ) ^ 2 / (A : ℝ) := by
  refine (variance_counterMatrixEstimator_le (by omega) hh₁ hh₂ hΔ).trans ?_
  have hA4 : (4 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hApos : (0 : ℝ) < (A : ℝ) := by linarith
  have hinv : 1 / (A : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hApos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hsq : (1 : ℝ) / 2 ≤ (1 - 1 / (A : ℝ)) ^ 2 := by nlinarith
  have hdenom : (A : ℝ) / 2 ≤ (A : ℝ) * (1 - 1 / (A : ℝ)) ^ 2 := by nlinarith
  have hcoeff : 4 / ((A : ℝ) * (1 - 1 / (A : ℝ)) ^ 2) ≤ 8 / (A : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hApos]
    nlinarith
  calc 4 / ((A : ℝ) * (1 - 1 / (A : ℝ)) ^ 2) * (l2DiffSq Δ) ^ 2
      ≤ 8 / (A : ℝ) * (l2DiffSq Δ) ^ 2 := by gcongr
    _ = 8 * (l2DiffSq Δ) ^ 2 / (A : ℝ) := by ring

end Moments

end Papers.arxiv_2211_10137
