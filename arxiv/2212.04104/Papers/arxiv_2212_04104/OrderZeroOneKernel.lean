module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiheng Wei, Linlin Zhao, Kai Cao, Jinde
   Cao, "Some useful inequalities for nabla tempered fractional calculus", arXiv:2212.04104,
   https://arxiv.org/abs/2212.04104. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04104.Preliminaries
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Order-`(0, 1)` Kernels, Boundary Identities, and Synchronous Sequences

This module provides shared order-`(0, 1)` rising-power kernel sign lemmas, summation-by-parts
decompositions, Riemann--Liouville vs Caputo boundary relations, nonpositivity principles, and
synchronous / asynchronous vector sequence predicates for `arXiv:2212.04104v1`.

## Main declarations

* `Papers.arxiv_2212_04104.risingPow_neg_succ_div_Gamma_neg`,
  `Papers.arxiv_2212_04104.risingPow_neg_div_Gamma_pos`,
  `Papers.arxiv_2212_04104.risingPow_neg_succ_add_risingPow_neg_eq`,
  `Papers.arxiv_2212_04104.risingPow_neg_succ_add_risingPow_neg_pos`:
  order-`(0, 1)` kernel sign and Gamma-combination laws.
* `Papers.arxiv_2212_04104.rlNabla_sub_one_eq_add`,
  `Papers.arxiv_2212_04104.temperedRLNabla_sub_one_eq_add`,
  `Papers.arxiv_2212_04104.caputoNabla_add_natCast_eq_self_sub_add_sum`,
  `Papers.arxiv_2212_04104.glNabla_add_natCast_eq_self_add_sum`,
  `Papers.arxiv_2212_04104.rlNabla_eq_caputoNabla_add`,
  `Papers.arxiv_2212_04104.temperedRLNabla_eq_temperedCaputoNabla_add`,
  `Papers.arxiv_2212_04104.glNabla_sub_const`,
  `Papers.arxiv_2212_04104.caputoNabla_nonpos_of_nonneg_of_eq_zero`,
  `Papers.arxiv_2212_04104.glNabla_nonpos_of_sub_nonneg_of_nonpos`:
  basepoint shifts, summation-by-parts decompositions, and nonpositivity principles.
* `Papers.arxiv_2212_04104.IsSynchronousOn`,
  `Papers.arxiv_2212_04104.IsAsynchronousOn`,
  `Papers.arxiv_2212_04104.isAsynchronousOn_iff_isSynchronousOn_neg`,
  `Papers.arxiv_2212_04104.isSynchronousOn_of_monotoneOn`,
  `Papers.arxiv_2212_04104.isSynchronousOn_of_antitoneOn`:
  synchronous and asynchronous inner-product predicates on subsets of `ℝ`.

## Source correspondence

* `tran-l-template.tex` (`arXiv:2212.04104v1`):
  - `\label{Eq3.116}`,
    `\label{Eq3.137}`: `risingPow_neg_succ_div_Gamma_neg`, `risingPow_neg_div_Gamma_pos`,
    `risingPow_neg_succ_add_risingPow_neg_eq`, `risingPow_neg_succ_add_risingPow_neg_pos`,
    `rlNabla_sub_one_eq_add`, `temperedRLNabla_sub_one_eq_add`, `rlNabla_eq_caputoNabla_add`,
    `temperedRLNabla_eq_temperedCaputoNabla_add`, `caputoNabla_add_natCast_eq_self_sub_add_sum`,
    `glNabla_add_natCast_eq_self_add_sum`, `glNabla_sub_const`,
    `caputoNabla_nonpos_of_nonneg_of_eq_zero`, `glNabla_nonpos_of_sub_nonneg_of_nonpos`.
  - `\label{Definition3.4}`: `IsSynchronousOn`, `IsAsynchronousOn`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2212_04104

/-! ### Order-`(0, 1)` Kernel Signs, Boundary Shifts, and Summation by Parts -/

section OrderZeroOneKernels

/-- For `0 < α < 1`, `Γ(-α) < 0`. -/
private lemma Gamma_neg_lt_zero_of_mem_Ioo {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    Real.Gamma (-α) < 0 := by
  have hne : -α ≠ 0 := by linarith
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hid := Real.Gamma_add_one hne
  rw [show -α + 1 = 1 - α by ring] at hid
  by_contra hge; push Not at hge
  have hnonpos : (-α) * Real.Gamma (-α) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hge
  linarith

/-- Negativity of the difference kernel `(k - a + 1)^{\overline{-α - 1}} / Γ(-α)` for `0 < α < 1`
and `k ∈ discreteRay (a + 1)`. -/
theorem risingPow_neg_succ_div_Gamma_neg {a α k : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) :
    Real.risingPow (k - a + 1) (-α - 1) / Real.Gamma (-α) < 0 := by
  have hle : a + 1 ≤ k := DiscreteFractional.le_of_mem_discreteRay hk
  rw [Real.risingPow_def, show (k - a + 1) + (-α - 1) = k - a - α by ring]
  exact div_neg_of_pos_of_neg
    (div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
    (Gamma_neg_lt_zero_of_mem_Ioo h0 h1)

/-- Positivity of the boundary kernel `(k - a)^{\overline{-α}} / Γ(1 - α)` for `α < 1` and
`k ∈ discreteRay (a + 1)`. -/
theorem risingPow_neg_div_Gamma_pos {a α k : ℝ} (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) :
    0 < Real.risingPow (k - a) (-α) / Real.Gamma (1 - α) := by
  have hle : a + 1 ≤ k := DiscreteFractional.le_of_mem_discreteRay hk
  rw [Real.risingPow_def]
  exact div_pos
    (div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
    (Real.Gamma_pos_of_pos (by linarith))

/-- Exact Gamma combination identity for `(k - a + 1)^{\overline{-α - 1}} / Γ(-α)` plus
`(k - a)^{\overline{-α}} / Γ(1 - α)` when `0 < α < 1` and `k ∈ discreteRay (a + 1)`. -/
theorem risingPow_neg_succ_add_risingPow_neg_eq {a α k : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) :
    Real.risingPow (k - a + 1) (-α - 1) / Real.Gamma (-α) +
        Real.risingPow (k - a) (-α) / Real.Gamma (1 - α) =
      Real.Gamma (k - a - α + 1) / (Real.Gamma (1 - α) * Real.Gamma (k - a + 1)) := by
  have hle : a + 1 ≤ k := DiscreteFractional.le_of_mem_discreteRay hk
  have hG_neg_ne : Real.Gamma (-α) ≠ 0 := (Gamma_neg_lt_zero_of_mem_Ioo h0 h1).ne
  have hG1_ne : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGka_ne : Real.Gamma (k - a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGka1_ne : Real.Gamma (k - a + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h1 : Real.Gamma (1 - α) = (-α) * Real.Gamma (-α) := by
    simpa [show -α + 1 = 1 - α by ring] using Real.Gamma_add_one (show -α ≠ 0 by linarith)
  have h2 : Real.Gamma (k - a + 1) = (k - a) * Real.Gamma (k - a) :=
    Real.Gamma_add_one (by linarith)
  have h3 : Real.Gamma (k - a - α + 1) = (k - a - α) * Real.Gamma (k - a - α) :=
    Real.Gamma_add_one (by linarith)
  rw [Real.risingPow_def, Real.risingPow_def, show (k - a + 1) + (-α - 1) = k - a - α by ring,
    show k - a + -α = k - a - α by ring, h3, h2, h1]
  have hα_ne : -α ≠ 0 := by linarith
  have hka_ne : k - a ≠ 0 := by linarith
  field_simp [hG_neg_ne, hGka_ne, hα_ne, hka_ne]
  ring

/-- Positivity of `(k - a + 1)^{\overline{-α - 1}} / Γ(-α) + (k - a)^{\overline{-α}} / Γ(1 - α)`
for `0 < α < 1` and `k ∈ discreteRay (a + 1)`. -/
theorem risingPow_neg_succ_add_risingPow_neg_pos {a α k : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) :
    0 < Real.risingPow (k - a + 1) (-α - 1) / Real.Gamma (-α) +
        Real.risingPow (k - a) (-α) / Real.Gamma (1 - α) := by
  have hle : a + 1 ≤ k := DiscreteFractional.le_of_mem_discreteRay hk
  rw [risingPow_neg_succ_add_risingPow_neg_eq h0 h1 hk]
  exact div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))

end OrderZeroOneKernels

section OrderZeroOneIdentities

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Basepoint-shift identity for `rlNabla` of order `0 < α < 1` along `discreteRay (a + 1)`:
`rlNabla (a - 1) α z k = rlNabla a α z k + ((k - a + 1)^{\overline{-α - 1}} / Γ(-α)) • z a`. -/
theorem rlNabla_sub_one_eq_add {a α k : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (z : ℝ → E) :
    rlNabla (a - 1) α z k =
      rlNabla a α z k + (Real.risingPow (k - a + 1) (-α - 1) / Real.Gamma (-α)) • z a := by
  obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
  have hmem_a1 : a + 1 + (m : ℝ) ∈ DiscreteFractional.discreteRay (a + 1) :=
    DiscreteFractional.add_natCast_mem_discreteRay (a + 1) m
  have hmem_a : a + 1 + (m : ℝ) ∈ DiscreteFractional.discreteRay (a - 1 + 1) :=
    ⟨m + 1, by push_cast; ring⟩
  have hG : Real.Gamma (-α) ≠ 0 := (Gamma_neg_lt_zero_of_mem_Ioo h0 h1).ne
  rw [rlNabla_eq_glNabla (n := 1) le_rfl (by norm_num; exact h0) (by simpa using h1) hmem_a,
    rlNabla_eq_glNabla (n := 1) le_rfl (by norm_num; exact h0) (by simpa using h1) hmem_a1,
    glNabla_eq_sum_risingPow hG hmem_a, glNabla_eq_sum_risingPow hG hmem_a1,
    show a + 1 + (m : ℝ) - (a - 1 + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring,
    add_sub_cancel_left, Nat.floor_natCast, Nat.floor_natCast, Finset.sum_range_succ]
  congr 1
  rw [show ((m + 1 : ℕ) : ℝ) + 1 = a + 1 + (m : ℝ) - a + 1 by push_cast; ring,
    show a + 1 + (m : ℝ) - ((m + 1 : ℕ) : ℝ) = a by push_cast; ring]

/-- Tempered basepoint-shift identity for `temperedRLNabla` of order `0 < α < 1`. -/
theorem temperedRLNabla_sub_one_eq_add {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (x : ℝ → E) :
    temperedRLNabla (a - 1) α w x k =
      temperedRLNabla a α w x k +
        (Real.risingPow (k - a + 1) (-α - 1) / Real.Gamma (-α) * (w a / w k)) • x a := by
  rw [temperedRLNabla_def, temperedRLNabla_def, rlNabla_sub_one_eq_add h0 h1 hk, smul_add,
    smul_smul, smul_smul]
  congr 2; ring

private lemma discreteRay_one_of_pos {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) ∈ DiscreteFractional.discreteRay (0 + 1) := by
  rw [DiscreteFractional.mem_discreteRay_iff]
  refine ⟨d - 1, ?_⟩
  rw [Nat.cast_sub hd]
  ring

private lemma backwardDiff_risingPow_neg {a α j : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (m r : ℕ) (hr : r ≤ m) (hj : j = a + 1 + (r : ℝ)) :
    Real.risingPow (a + 1 + (m : ℝ) - (j - 1)) (-α) / Real.Gamma (1 - α) -
      Real.risingPow (a + 1 + (m : ℝ) - j) (-α) / Real.Gamma (1 - α) =
    if r = m then 1
    else Real.risingPow ((m - r : ℕ) + 1 : ℝ) (-α - 1) / Real.Gamma (-α) := by
  subst hj
  rcases eq_or_lt_of_le hr with rfl | hlt
  · have hG1 : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    simp only [↓reduceIte, sub_self, Real.risingPow_zero_eq_zero, zero_div, sub_zero]
    rw [show a + 1 + (r : ℝ) - (a + 1 + (r : ℝ) - 1) = 1 by ring, Real.risingPow_def,
      show (1 : ℝ) + -α = 1 - α by ring, Real.Gamma_one, div_one, div_self hG1]
  · have hne : r ≠ m := hlt.ne
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    set d : ℕ := m - r
    have hd_pos : 1 ≤ d := by omega
    have harg1 : a + 1 + (m : ℝ) - (a + 1 + (r : ℝ) - 1) = (d : ℝ) + 1 := by
      dsimp [d]; rw [Nat.cast_sub hr]; ring
    have harg2 : a + 1 + (m : ℝ) - (a + 1 + (r : ℝ)) = (d : ℝ) := by
      dsimp [d]; rw [Nat.cast_sub hr]; ring
    rw [harg1, harg2]
    have hid := risingPow_neg_succ_add_risingPow_neg_eq (a := 0) h0 h1
      (discreteRay_one_of_pos hd_pos)
    rw [sub_zero] at hid
    have hrhs : Real.Gamma ((d : ℝ) - α + 1) / (Real.Gamma (1 - α) * Real.Gamma ((d : ℝ) + 1)) =
        Real.risingPow ((d : ℝ) + 1) (-α) / Real.Gamma (1 - α) := by
      rw [Real.risingPow_def, div_div, mul_comm (Real.Gamma ((d : ℝ) + 1)),
        show (d : ℝ) + 1 + -α = (d : ℝ) - α + 1 by ring]
    rw [hrhs] at hid
    linarith

/-- Summation-by-parts decomposition of `caputoNabla a α g (a + 1 + m)` for `0 < α < 1`. -/
theorem caputoNabla_add_natCast_eq_self_sub_add_sum {a α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (g : ℝ → E) (m : ℕ) :
    caputoNabla a α g (a + 1 + (m : ℝ)) =
      g (a + 1 + (m : ℝ)) -
        (Real.risingPow ((m : ℝ) + 1) (-α) / Real.Gamma (1 - α)) • g a +
        ∑ r ∈ Finset.range m,
          (Real.risingPow ((m - r : ℕ) + 1 : ℝ) (-α - 1) / Real.Gamma (-α)) •
            g (a + 1 + (r : ℝ)) := by
  have hmem : a + 1 + (m : ℝ) ∈ DiscreteFractional.discreteRay (a + 1) :=
    DiscreteFractional.add_natCast_mem_discreteRay (a + 1) m
  have hG1 : Real.Gamma (-(α - 1)) ≠ 0 := by
    rw [show -(α - 1) = 1 - α by ring]
    exact (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [caputoNabla_of_lt_one h0.le h1, glNabla_eq_raySum_risingPow hG1 hmem,
    DiscreteFractional.raySum_add_natCast, Finset.smul_sum,
    show -(α - 1) = 1 - α by ring, show (1 - α) - 1 = -α by ring]
  set φ : ℕ → ℝ := fun r ↦ Real.risingPow (a + 1 + (m : ℝ) - (a + (r : ℝ))) (-α) /
    Real.Gamma (1 - α)
  have hterm : ∑ r ∈ Finset.range (m + 1),
      (Real.Gamma (1 - α))⁻¹ •
        (Real.risingPow (a + 1 + (m : ℝ) - (a + 1 + (r : ℝ)) + 1) (-α) •
          nablaDiff 1 g (a + 1 + (r : ℝ))) =
      ∑ r ∈ Finset.range (m + 1),
        (φ r • g (a + ((r + 1 : ℕ) : ℝ)) - φ r • g (a + (r : ℝ))) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [nablaDiff_one, smul_sub, smul_sub, smul_smul, smul_smul]
    have h1_arg : a + 1 + (m : ℝ) - (a + 1 + (r : ℝ)) + 1 = a + 1 + (m : ℝ) - (a + (r : ℝ)) := by
      ring
    have h2_arg : a + 1 + (r : ℝ) = a + ((r + 1 : ℕ) : ℝ) := by push_cast; ring
    have h3_arg : a + ((r + 1 : ℕ) : ℝ) - 1 = a + (r : ℝ) := by push_cast; ring
    rw [h1_arg, h2_arg, h3_arg]
    dsimp [φ]
    rw [div_eq_inv_mul]
  rw [hterm, Finset.sum_sub_distrib]
  have hshift : ∑ r ∈ Finset.range (m + 1), φ r • g (a + ((r + 1 : ℕ) : ℝ)) =
      φ m • g (a + 1 + (m : ℝ)) +
        ∑ r ∈ Finset.range m, φ r • g (a + 1 + (r : ℝ)) := by
    rw [Finset.sum_range_succ, add_comm]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun r _ ↦ ?_)
    · congr 2; push_cast; ring
    · congr 2; push_cast; ring
  have hpeel : ∑ r ∈ Finset.range (m + 1), φ r • g (a + (r : ℝ)) =
      φ 0 • g a + ∑ r ∈ Finset.range m, φ (r + 1) • g (a + 1 + (r : ℝ)) := by
    rw [Finset.sum_range_succ' (fun r ↦ φ r • g (a + (r : ℝ))) m, add_comm]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun r _ ↦ ?_)
    · rw [Nat.cast_zero, add_zero]
    · congr 2; push_cast; ring
  rw [hshift, hpeel]
  have hφm : φ m = 1 := by
    dsimp [φ]
    have hG1' : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [show a + 1 + (m : ℝ) - (a + (m : ℝ)) = 1 by ring, Real.risingPow_def,
      show (1 : ℝ) + -α = 1 - α by ring, Real.Gamma_one, div_one, div_self hG1']
  have hφ0 : φ 0 = Real.risingPow ((m : ℝ) + 1) (-α) / Real.Gamma (1 - α) := by
    dsimp [φ]
    rw [Nat.cast_zero, add_zero, show a + 1 + (m : ℝ) - a = (m : ℝ) + 1 by ring]
  have hdiff_sum : ∑ r ∈ Finset.range m, φ r • g (a + 1 + (r : ℝ)) -
      ∑ r ∈ Finset.range m, φ (r + 1) • g (a + 1 + (r : ℝ)) =
      ∑ r ∈ Finset.range m,
        (Real.risingPow ((m - r : ℕ) + 1 : ℝ) (-α - 1) / Real.Gamma (-α)) •
          g (a + 1 + (r : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [← sub_smul]
    congr 1
    have hrlt : r < m := Finset.mem_range.mp hr
    have hb := backwardDiff_risingPow_neg (a := a) h0 h1 m r hrlt.le rfl
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrlt.ne] at hb
    dsimp [φ]
    have ha1 : a + 1 + (m : ℝ) - (a + (r : ℝ)) = a + 1 + (m : ℝ) - (a + 1 + (r : ℝ) - 1) := by
      ring
    have ha2 : a + 1 + (m : ℝ) - (a + ((r + 1 : ℕ) : ℝ)) = a + 1 + (m : ℝ) - (a + 1 + (r : ℝ)) := by
      push_cast; ring
    rw [ha1, ha2, hb]
  rw [hφm, one_smul, hφ0]
  calc
    (g (a + 1 + (m : ℝ)) + ∑ r ∈ Finset.range m, φ r • g (a + 1 + (r : ℝ))) -
        ((Real.risingPow ((m : ℝ) + 1) (-α) / Real.Gamma (1 - α)) • g a +
          ∑ r ∈ Finset.range m, φ (r + 1) • g (a + 1 + (r : ℝ)))
      = g (a + 1 + (m : ℝ)) -
          (Real.risingPow ((m : ℝ) + 1) (-α) / Real.Gamma (1 - α)) • g a +
          (∑ r ∈ Finset.range m, φ r • g (a + 1 + (r : ℝ)) -
            ∑ r ∈ Finset.range m, φ (r + 1) • g (a + 1 + (r : ℝ))) := by abel
    _ = _ := by rw [hdiff_sum]

/-- Separation of the leading diagonal term `g (a + 1 + m)` in `glNabla a α g (a + 1 + m)` for
`0 < α < 1`. -/
theorem glNabla_add_natCast_eq_self_add_sum {a α : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (g : ℝ → E) (m : ℕ) :
    glNabla a α g (a + 1 + (m : ℝ)) =
      g (a + 1 + (m : ℝ)) +
        ∑ r ∈ Finset.range m,
          (Real.risingPow ((m - r : ℕ) + 1 : ℝ) (-α - 1) / Real.Gamma (-α)) •
            g (a + 1 + (r : ℝ)) := by
  have hmem : a + 1 + (m : ℝ) ∈ DiscreteFractional.discreteRay (a + 1) :=
    DiscreteFractional.add_natCast_mem_discreteRay (a + 1) m
  have hG : Real.Gamma (-α) ≠ 0 := (Gamma_neg_lt_zero_of_mem_Ioo h0 h1).ne
  rw [glNabla_eq_raySum_risingPow hG hmem, DiscreteFractional.raySum_add_natCast, Finset.smul_sum,
    Finset.sum_range_succ, add_comm]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun r hr ↦ ?_)
  · rw [show a + 1 + (m : ℝ) - (a + 1 + (m : ℝ)) + 1 = 1 by ring, Real.risingPow_def,
      show (1 : ℝ) + (-α - 1) = -α by ring, Real.Gamma_one, div_one, inv_smul_smul₀ hG]
  · have hrle : r ≤ m := (Finset.mem_range.mp hr).le
    rw [smul_smul, div_eq_inv_mul]
    congr 3; rw [Nat.cast_sub hrle]; ring

/-- Relation between `rlNabla` and `caputoNabla` for `0 < α < 1` along `discreteRay (a + 1)`:
`rlNabla a α x k = caputoNabla a α x k + ((k - a)^{\overline{-α}} / Γ(1 - α)) • x a`. -/
theorem rlNabla_eq_caputoNabla_add {a α k : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (x : ℝ → E) :
    rlNabla a α x k =
      caputoNabla a α x k + (Real.risingPow (k - a) (-α) / Real.Gamma (1 - α)) • x a := by
  obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
  have hmem : a + 1 + (m : ℝ) ∈ DiscreteFractional.discreteRay (a + 1) :=
    DiscreteFractional.add_natCast_mem_discreteRay (a + 1) m
  rw [rlNabla_eq_glNabla (n := 1) le_rfl (by norm_num; exact h0) (by simpa using h1) hmem,
    glNabla_add_natCast_eq_self_add_sum h0 h1, caputoNabla_add_natCast_eq_self_sub_add_sum h0 h1,
    show a + 1 + (m : ℝ) - a = (m : ℝ) + 1 by ring]
  abel

/-- Tempered relation between `temperedRLNabla` and `temperedCaputoNabla` for `0 < α < 1` along
`discreteRay (a + 1)` when `w k ≠ 0`. -/
theorem temperedRLNabla_eq_temperedCaputoNabla_add {a α k : ℝ} {w : ℝ → ℝ} (h0 : 0 < α)
    (h1 : α < 1) (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (x : ℝ → E) :
    temperedRLNabla a α w x k =
      temperedCaputoNabla a α w x k +
        (Real.risingPow (k - a) (-α) / Real.Gamma (1 - α) * (w a / w k)) • x a := by
  rw [temperedRLNabla_def, temperedCaputoNabla_def, rlNabla_eq_caputoNabla_add h0 h1 hk, smul_add,
    smul_smul, smul_smul]
  congr 2; ring

/-- Subtracting a constant inside `glNabla a α` for `0 < α < 1` and `k ∈ discreteRay (a + 1)`. -/
theorem glNabla_sub_const {a α k : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (g : ℝ → E) (c : E) :
    glNabla a α (fun j ↦ g j - c) k =
      glNabla a α g k - (Real.risingPow (k - a) (-α) / Real.Gamma (1 - α)) • c := by
  rw [glNabla_sub]
  congr 1
  have hrl := rlNabla_eq_caputoNabla_add h0 h1 hk (fun _ : ℝ ↦ c)
  have hcap : caputoNabla a α (fun _ : ℝ ↦ c) k = 0 := by
    rw [caputoNabla_of_lt_one h0.le h1,
      show nablaDiff 1 (fun _ : ℝ ↦ c) = fun _ ↦ (0 : E) from funext (nablaDiff_const le_rfl c),
      glNabla_zero_fun]
  rw [rlNabla_eq_glNabla (n := 1) le_rfl (by norm_num; exact h0) (by simpa using h1) hk, hcap,
    zero_add] at hrl
  exact hrl

/-- Scalar nonpositivity principle for `caputoNabla`: if `g k = 0` and `g ≥ 0` on
`discreteRay a ∩ (-∞, k]`, then `caputoNabla a α g k ≤ 0` for `0 < α < 1` and
`k ∈ discreteRay (a + 1)`. -/
theorem caputoNabla_nonpos_of_nonneg_of_eq_zero {a α k : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) {g : ℝ → ℝ} (hgk : g k = 0)
    (hnonneg : ∀ j ∈ DiscreteFractional.discreteRay a, j ≤ k → 0 ≤ g j) :
    caputoNabla a α g k ≤ 0 := by
  obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
  have hmem_m : a + 1 + (m : ℝ) ∈ DiscreteFractional.discreteRay (a + 1) :=
    DiscreteFractional.add_natCast_mem_discreteRay (a + 1) m
  rw [caputoNabla_add_natCast_eq_self_sub_add_sum h0 h1, hgk, zero_sub]
  have hbnd : 0 ≤ (Real.risingPow ((m : ℝ) + 1) (-α) / Real.Gamma (1 - α)) * g a := by
    have hpos := risingPow_neg_div_Gamma_pos h1 hmem_m
    rw [show a + 1 + (m : ℝ) - a = (m : ℝ) + 1 by ring] at hpos
    exact mul_nonneg hpos.le
      (hnonneg a (DiscreteFractional.self_mem_discreteRay a)
        (by have := Nat.cast_nonneg (α := ℝ) m; linarith))
  have hsum : ∑ r ∈ Finset.range m,
      (Real.risingPow ((m - r : ℕ) + 1 : ℝ) (-α - 1) / Real.Gamma (-α)) •
        g (a + 1 + (r : ℝ)) ≤ 0 := by
    refine Finset.sum_nonpos fun r hr ↦ ?_
    have hrlt : r < m := Finset.mem_range.mp hr
    have hneg := risingPow_neg_succ_div_Gamma_neg (a := 0) h0 h1
      (discreteRay_one_of_pos (show 1 ≤ m - r by omega))
    rw [sub_zero] at hneg
    have hmem_r : a + 1 + (r : ℝ) ∈ DiscreteFractional.discreteRay a :=
      ⟨r + 1, by push_cast; ring⟩
    have hle_r : a + 1 + (r : ℝ) ≤ a + 1 + (m : ℝ) := by
      have : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hrlt.le; linarith
    rw [smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg hneg.le (hnonneg _ hmem_r hle_r)
  rw [smul_eq_mul]
  linarith

/-- Scalar nonpositivity principle for `glNabla`: if `g k ≤ 0` and `g j - g k ≥ 0` on
`discreteRay (a + 1) ∩ (-∞, k]`, then `glNabla a α g k ≤ 0` for `0 < α < 1` and
`k ∈ discreteRay (a + 1)`. -/
theorem glNabla_nonpos_of_sub_nonneg_of_nonpos {a α k : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) {g : ℝ → ℝ} (hgk : g k ≤ 0)
    (hsub : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 ≤ g j - g k) :
    glNabla a α g k ≤ 0 := by
  have hshift := glNabla_sub_const h0 h1 hk g (g k)
  obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
  have hmem_m : a + 1 + (m : ℝ) ∈ DiscreteFractional.discreteRay (a + 1) :=
    DiscreteFractional.add_natCast_mem_discreteRay (a + 1) m
  have hlhs : glNabla a α (fun j ↦ g j - g (a + 1 + (m : ℝ))) (a + 1 + (m : ℝ)) ≤ 0 := by
    rw [glNabla_add_natCast_eq_self_add_sum h0 h1, sub_self, zero_add]
    refine Finset.sum_nonpos fun r hr ↦ ?_
    have hrlt : r < m := Finset.mem_range.mp hr
    have hneg := risingPow_neg_succ_div_Gamma_neg (a := 0) h0 h1
      (discreteRay_one_of_pos (show 1 ≤ m - r by omega))
    rw [sub_zero] at hneg
    have hmem_r : a + 1 + (r : ℝ) ∈ DiscreteFractional.discreteRay (a + 1) :=
      DiscreteFractional.add_natCast_mem_discreteRay (a + 1) r
    have hle_r : a + 1 + (r : ℝ) ≤ a + 1 + (m : ℝ) := by
      have : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hrlt.le; linarith
    rw [smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg hneg.le (hsub _ hmem_r hle_r)
  have hbnd : (Real.risingPow (a + 1 + (m : ℝ) - a) (-α) / Real.Gamma (1 - α)) *
      g (a + 1 + (m : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (risingPow_neg_div_Gamma_pos h1 hmem_m).le hgk
  rw [smul_eq_mul] at hshift
  linarith

end OrderZeroOneIdentities

/-! ### Synchronous and Asynchronous Vector Sequences -/

section Synchronous

/-- Two vector-valued functions `u, v : ℝ → E` into a real inner product space are synchronous on
`s : Set ℝ` if `⟪u j - u k, v j - v k⟫_ℝ ≥ 0` for all `j, k ∈ s`. -/
def IsSynchronousOn {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Set ℝ) (u v : ℝ → E) : Prop :=
  ∀ j ∈ s, ∀ k ∈ s, 0 ≤ inner ℝ (u j - u k) (v j - v k)

/-- Two vector-valued functions `u, v : ℝ → E` into a real inner product space are asynchronous on
`s : Set ℝ` if `⟪u j - u k, v j - v k⟫_ℝ ≤ 0` for all `j, k ∈ s`. -/
def IsAsynchronousOn {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Set ℝ) (u v : ℝ → E) : Prop :=
  ∀ j ∈ s, ∀ k ∈ s, inner ℝ (u j - u k) (v j - v k) ≤ 0

theorem isSynchronousOn_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Set ℝ) (u v : ℝ → E) :
    IsSynchronousOn s u v = (∀ j ∈ s, ∀ k ∈ s, 0 ≤ inner ℝ (u j - u k) (v j - v k)) := by rfl

theorem isAsynchronousOn_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Set ℝ) (u v : ℝ → E) :
    IsAsynchronousOn s u v = (∀ j ∈ s, ∀ k ∈ s, inner ℝ (u j - u k) (v j - v k) ≤ 0) := by rfl

@[simp, grind =]
theorem isSynchronousOn_iff {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Set ℝ} {u v : ℝ → E} :
    IsSynchronousOn s u v ↔ ∀ j ∈ s, ∀ k ∈ s, 0 ≤ inner ℝ (u j - u k) (v j - v k) := by
  rw [isSynchronousOn_def]

@[simp, grind =]
theorem isAsynchronousOn_iff {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Set ℝ} {u v : ℝ → E} :
    IsAsynchronousOn s u v ↔ ∀ j ∈ s, ∀ k ∈ s, inner ℝ (u j - u k) (v j - v k) ≤ 0 := by
  rw [isAsynchronousOn_def]

/-- Symmetry of `IsSynchronousOn`. -/
theorem IsSynchronousOn.symm {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Set ℝ} {u v : ℝ → E} (h : IsSynchronousOn s u v) :
    IsSynchronousOn s v u := by
  rw [isSynchronousOn_iff] at h ⊢
  intro j hj k hk
  rw [real_inner_comm]
  exact h j hj k hk

/-- Symmetry of `IsAsynchronousOn`. -/
theorem IsAsynchronousOn.symm {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Set ℝ} {u v : ℝ → E} (h : IsAsynchronousOn s u v) :
    IsAsynchronousOn s v u := by
  rw [isAsynchronousOn_iff] at h ⊢
  intro j hj k hk
  rw [real_inner_comm]
  exact h j hj k hk

/-- Anti-monotonicity of `IsSynchronousOn` in the domain set `s`. -/
theorem IsSynchronousOn.mono {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s t : Set ℝ} {u v : ℝ → E} (h : IsSynchronousOn t u v) (hst : s ⊆ t) :
    IsSynchronousOn s u v := by
  rw [isSynchronousOn_iff] at h ⊢
  exact fun j hj k hk ↦ h j (hst hj) k (hst hk)

/-- Anti-monotonicity of `IsAsynchronousOn` in the domain set `s`. -/
theorem IsAsynchronousOn.mono {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s t : Set ℝ} {u v : ℝ → E} (h : IsAsynchronousOn t u v) (hst : s ⊆ t) :
    IsAsynchronousOn s u v := by
  rw [isAsynchronousOn_iff] at h ⊢
  exact fun j hj k hk ↦ h j (hst hj) k (hst hk)

/-- `u` and `v` are asynchronous on `s` if and only if `u` and `-v` are synchronous on `s`. -/
theorem isAsynchronousOn_iff_isSynchronousOn_neg {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : Set ℝ} {u v : ℝ → E} :
    IsAsynchronousOn s u v ↔ IsSynchronousOn s u (fun j ↦ -v j) := by
  simp only [isAsynchronousOn_iff, isSynchronousOn_iff]
  constructor
  · intro h j hj k hk
    have hsub : -v j - -v k = -(v j - v k) := by abel
    rw [hsub, inner_neg_right, Left.nonneg_neg_iff]
    exact h j hj k hk
  · intro h j hj k hk
    have hsub : -v j - -v k = -(v j - v k) := by abel
    have hjk := h j hj k hk
    rw [hsub, inner_neg_right, Left.nonneg_neg_iff] at hjk
    exact hjk

/-- Any two `MonotoneOn` scalar functions `ℝ → ℝ` are synchronous on `s`. -/
theorem isSynchronousOn_of_monotoneOn {s : Set ℝ} {u v : ℝ → ℝ}
    (hu : MonotoneOn u s) (hv : MonotoneOn v s) :
    IsSynchronousOn s u v := by
  rw [isSynchronousOn_iff]
  intro j hj k hk
  change 0 ≤ (v j - v k) * (u j - u k)
  rcases le_total j k with hjk | hkj
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hv hj hk hjk))
      (sub_nonpos.mpr (hu hj hk hjk))
  · exact mul_nonneg (sub_nonneg.mpr (hv hk hj hkj)) (sub_nonneg.mpr (hu hk hj hkj))

/-- Any two `AntitoneOn` scalar functions `ℝ → ℝ` are synchronous on `s`. -/
theorem isSynchronousOn_of_antitoneOn {s : Set ℝ} {u v : ℝ → ℝ}
    (hu : AntitoneOn u s) (hv : AntitoneOn v s) :
    IsSynchronousOn s u v := by
  rw [isSynchronousOn_iff]
  intro j hj k hk
  change 0 ≤ (v j - v k) * (u j - u k)
  rcases le_total j k with hjk | hkj
  · exact mul_nonneg (sub_nonneg.mpr (hv hj hk hjk)) (sub_nonneg.mpr (hu hj hk hjk))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hv hk hj hkj))
      (sub_nonpos.mpr (hu hk hj hkj))

end Synchronous

end Papers.arxiv_2212_04104
