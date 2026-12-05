module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliki Bitsouni, Nikolaos Gialelis,
   Dan-Stefan Marinescu, "An inequality for completely monotone functions", arXiv:2204.06602,
   https://arxiv.org/abs/2204.06602. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.HigherOrderMonotone.Popoviciu
public import Papers.arxiv_2204_06602.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.Monotone
import TauCeti.Data.Fin.Tuple.Sort

/-!
# Mean Value Theorem for Divided Differences and the Main Inequality

This module formalizes Theorem 2 and Proposition 1 (, eqs. and) of Bitsouni, Gialelis, and Marinescu
(`arXiv:2204.06602v1`), establishing:
1. The Cauchy--Popoviciu mean-value theorem for divided differences on `[m, M]`
   (`dividedDiff_mean_value`, `dividedDiff_mean_value_of_contDiffOn`).
2. Existence of extended-real (`EReal`) endpoint limits `f^{(n-1)}(0)` and `f^{(n-1)}(∞)` for
   completely increasing and completely decreasing functions
   (`tendsto_iteratedDeriv_ereal_endpoints`).
3. Two-sided non-strict and strict inequalities bounding `altDividedDiffSum x f` by endpoint
   values of `((-1)^{n-1}/(n-1)!) f^{(n-1)}` on `[0, m] × [M, ∞]`
   (`altDividedDiffSum_bounds_of_completelyIncreasing`,
   `altDividedDiffSum_strict_bounds_of_strictlyCompletelyIncreasing`,
   `altDividedDiffSum_bounds_of_completelyDecreasing`,
   `altDividedDiffSum_strict_bounds_of_strictlyCompletelyDecreasing`).

## Main declarations

* `Papers.arxiv_2204_06602.dividedDiff_mean_value`: Theorem 2 for
  `f ∈ C([m, M], ℝ) ∩ C^{n-1}((m, M), ℝ)` when `2 ≤ n`.
* `Papers.arxiv_2204_06602.dividedDiff_mean_value_of_contDiffOn`: specialization to `C^{n-1}`
  functions on open order-connected intervals via
  `Lagrange.exists_dividedDiff_eq_iteratedDeriv_div_factorial`.
* `Papers.arxiv_2204_06602.tendsto_iteratedDeriv_ereal_endpoints`: Proposition 1(1).
* `Papers.arxiv_2204_06602.altDividedDiffSum_bounds_of_completelyIncreasing`,
  `Papers.arxiv_2204_06602.altDividedDiffSum_strict_bounds_of_strictlyCompletelyIncreasing`,
  `Papers.arxiv_2204_06602.altDividedDiffSum_bounds_of_completelyDecreasing`,
  `Papers.arxiv_2204_06602.altDividedDiffSum_strict_bounds_of_strictlyCompletelyDecreasing`:
  Proposition 1(2).

## Source correspondence

* `BG2022_arXiv.tex`:
  - Theorem 2: `dividedDiff_mean_value`,
    `dividedDiff_mean_value_of_contDiffOn`, `dividedDiff_mean_value_fin_one`.
  - Proposition 1(1) (, eq. ):
    `tendsto_iteratedDeriv_ereal_endpoints`.
  - Proposition 1(2) (, eq. ):
    `altDividedDiffSum_bounds_of_completelyIncreasing`,
    `altDividedDiffSum_strict_bounds_of_strictlyCompletelyIncreasing`,
    `altDividedDiffSum_bounds_of_completelyDecreasing`,
    `altDividedDiffSum_strict_bounds_of_strictlyCompletelyDecreasing`.

## Formalization Notes

* For `n = 1` (`m = M = x 0`), `(m, M)` is empty, so Theorem 2 holds with
  `x₀ = x 0 ∈ [m, M]` (`dividedDiff_mean_value_fin_one`), and Proposition 1(2) yields strict
  inequalities whenever `2 ≤ n` (or at `n = 1` when `a < (x 0 : EReal)` and `(x 0 : EReal) < b`).
-/

public section

open Filter Finset Polynomial Set
open scoped ContDiff Topology

namespace Papers.arxiv_2204_06602

/-! ### Mean value theorem for divided differences -/

private lemma rolle_step_strictMono {k : ℕ} {a b : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc a b))
    {z : Fin (k + 2) → ℝ} (hz_mono : StrictMono z)
    (hz_Icc : ∀ i, z i ∈ Icc a b)
    (hz_zero : ∀ i, g (z i) = 0) :
    ∃ w : Fin (k + 1) → ℝ,
      StrictMono w ∧
      (∀ i, w i ∈ Ioo (z 0) (z (Fin.last (k + 1)))) ∧
      (∀ i, w i ∈ Ioo a b) ∧
      ∀ i, deriv g (w i) = 0 := by
  have hex : ∀ i : Fin (k + 1), ∃ c ∈ Ioo (z i.castSucc) (z i.succ), deriv g c = 0 := by
    intro i
    have hlt : z i.castSucc < z i.succ := hz_mono Fin.castSucc_lt_succ
    have hsub_Icc : Icc (z i.castSucc) (z i.succ) ⊆ Icc a b :=
      Icc_subset_Icc (hz_Icc i.castSucc).1 (hz_Icc i.succ).2
    exact exists_deriv_eq_zero hlt (hg_cont.mono hsub_Icc)
      ((hz_zero i.castSucc).trans (hz_zero i.succ).symm)
  choose w hw_mem hw_deriv using hex
  refine ⟨w, fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, hw_deriv⟩
  · have hle : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hij
    exact lt_trans (lt_of_lt_of_le (hw_mem i).2 (hz_mono.monotone hle)) (hw_mem j).1
  · refine ⟨(hz_mono.monotone (Fin.zero_le _)).trans_lt (hw_mem i).1,
      lt_of_lt_of_le (hw_mem i).2 (hz_mono.monotone (Fin.le_last _))⟩
  · exact Ioo_subset_Ioo (hz_Icc i.castSucc).1 (hz_Icc i.succ).2 (hw_mem i)

private lemma rolle_chain_boundary {j r : ℕ} {a b : ℝ} {R : ℝ → ℝ}
    (hR_cont : ContinuousOn R (Icc a b))
    (hR_cd : ContDiffOn ℝ j R (Ioo a b))
    {z : Fin (r + j + 1) → ℝ} (hz_mono : StrictMono z)
    (hz_Icc : ∀ i, z i ∈ Icc a b)
    (hz_zero : ∀ i, R (z i) = 0) :
    ∃ w : Fin (r + 1) → ℝ,
      StrictMono w ∧
      (∀ i, w i ∈ Icc a b) ∧
      (1 ≤ j → ∀ i, w i ∈ Ioo (z 0) (z (Fin.last (r + j)))) ∧
      (1 ≤ j → ∀ i, w i ∈ Ioo a b) ∧
      ∀ i, iteratedDeriv j R (w i) = 0 := by
  induction j generalizing r a b R with
  | zero =>
    refine ⟨z, hz_mono, hz_Icc, fun h ↦ by omega, fun h ↦ by omega, fun i ↦ ?_⟩
    simpa using hz_zero i
  | succ j ih =>
    have hR'_cd : ContDiffOn ℝ j (deriv R) (Ioo a b) := by
      have hcd' : ContDiffOn ℝ ((j + 1 : ℕ) : WithTop ℕ∞) R (Ioo a b) := by
        simpa [Nat.add_comm] using hR_cd
      have hle : (j : WithTop ℕ∞) + 1 ≤ ((j + 1 : ℕ) : WithTop ℕ∞) := by
        norm_cast
      exact hcd'.deriv_of_isOpen isOpen_Ioo hle
    let z' : Fin ((r + j) + 2) → ℝ := z ∘ Fin.cast (by omega)
    have hz'_mono : StrictMono z' := hz_mono.comp (Fin.castOrderIso (by omega)).strictMono
    obtain ⟨w₁, hw₁_mono, hw₁_Ioo_z', hw₁_Ioo_ab, hw₁_deriv⟩ :=
      rolle_step_strictMono hR_cont hz'_mono (fun i ↦ hz_Icc _) (fun i ↦ hz_zero _)
    let a₁ : ℝ := w₁ 0
    let b₁ : ℝ := w₁ (Fin.last (r + j))
    have hsub_Icc : Icc a₁ b₁ ⊆ Ioo a b :=
      Icc_subset_Ioo (hw₁_Ioo_ab 0).1 (hw₁_Ioo_ab (Fin.last (r + j))).2
    have hsub_Ioo : Ioo a₁ b₁ ⊆ Ioo a b := Ioo_subset_Icc_self.trans hsub_Icc
    have hw₁_Icc1 : ∀ i, w₁ i ∈ Icc a₁ b₁ := fun i ↦
      ⟨hw₁_mono.monotone (Fin.zero_le i), hw₁_mono.monotone (Fin.le_last i)⟩
    obtain ⟨w, hw_mono, hw_Icc1, hw_Ioo_w₁, _, hw_iter⟩ :=
      ih (hR'_cd.continuousOn.mono hsub_Icc) (hR'_cd.mono hsub_Ioo) hw₁_mono hw₁_Icc1 hw₁_deriv
    have hw_Ioo_ab : ∀ i, w i ∈ Ioo a b := fun i ↦ hsub_Icc (hw_Icc1 i)
    refine ⟨w, hw_mono, fun i ↦ Ioo_subset_Icc_self (hw_Ioo_ab i), fun _ i ↦ ?_,
      fun _ i ↦ hw_Ioo_ab i, fun i ↦ ?_⟩
    · cases j with
      | zero =>
        have hw_mem := hw_Icc1 i
        have h0 : z' 0 = z 0 := rfl
        have hlast : z' (Fin.last (r + 0 + 1)) = z (Fin.last (r + 1)) := rfl
        have ha₁ : a₁ = w₁ 0 := rfl
        have hb₁ : b₁ = w₁ (Fin.last r) := rfl
        rw [ha₁, hb₁] at hw_mem
        exact ⟨h0 ▸ (hw₁_Ioo_z' 0).1.trans_le hw_mem.1,
          hlast ▸ hw_mem.2.trans_lt (hw₁_Ioo_z' (Fin.last r)).2⟩
      | succ j' =>
        have hw_mem := hw_Ioo_w₁ (Nat.succ_pos j') i
        have h0 : z' 0 = z 0 := rfl
        have hlast : z' (Fin.last (r + (j' + 1) + 1)) = z (Fin.last (r + (j' + 1 + 1))) := rfl
        exact ⟨h0 ▸ (hw₁_Ioo_z' 0).1.trans hw_mem.1,
          hlast ▸ hw_mem.2.trans (hw₁_Ioo_z' (Fin.last (r + (j' + 1)))).2⟩
    · rw [iteratedDeriv_succ']
      exact hw_iter i

/-- **Theorem 2:** for `2 ≤ n`, pairwise distinct nodes `x : Fin n → ℝ` with
minimum `m` and maximum `M`, and `f ∈ C([m, M], ℝ) ∩ C^{n-1}((m, M), ℝ)`, there exists `x₀ ∈ (m, M)`
such that `Lagrange.dividedDiff x f = iteratedDeriv (n - 1) f x₀ / (n - 1)!`. -/
theorem dividedDiff_mean_value {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : Function.Injective x) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f
      (Icc (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) x)
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) x)))
    (hf_cd : ContDiffOn ℝ (n - 1) f
      (Ioo (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) x)
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) x))) :
    ∃ x₀ ∈ Ioo (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) x)
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) x),
      Lagrange.dividedDiff x f = iteratedDeriv (n - 1) f x₀ / ((n - 1).factorial : ℝ) := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hlen : 2 + k = (k + 1) + 1 := by omega
  let e : Fin ((k + 1) + 1) ≃ Fin (2 + k) := finCongr hlen.symm
  let x' : Fin ((k + 1) + 1) → ℝ := x ∘ e
  have hx' : Function.Injective x' := hx.comp e.injective
  let y : Fin ((k + 1) + 1) → ℝ := x' ∘ Tuple.sort x'
  have hy_mono : StrictMono y := Tuple.strictMono_comp_sort hx'
  have hinf : Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) x = y 0 := by
    refine le_antisymm ?_ ?_
    · exact Finset.inf'_le x (Finset.mem_univ (e (Tuple.sort x' 0)))
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      have hi : x i = y ((Tuple.sort x').symm (e.symm i)) := by simp [y, x']
      rw [hi]
      exact hy_mono.monotone (Fin.zero_le _)
  have hsup : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) x =
      y (Fin.last (k + 1)) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have hi : x i = y ((Tuple.sort x').symm (e.symm i)) := by simp [y, x']
      rw [hi]
      exact hy_mono.monotone (Fin.le_last _)
    · exact Finset.le_sup' x (Finset.mem_univ (e (Tuple.sort x' (Fin.last (k + 1)))))
  simp only [hinf, hsup] at hf_cont hf_cd ⊢
  have hf_cd' : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f (Ioo (y 0) (y (Fin.last (k + 1)))) := by
    have hnat : 2 + k - 1 = k + 1 := by omega
    have hcast : ((2 + k : ℕ) : WithTop ℕ∞) - 1 = ((k + 1 : ℕ) : WithTop ℕ∞) := by
      rw [← hnat]
      norm_cast
    rwa [hcast] at hf_cd
  have hvs : Set.InjOn y (Finset.univ : Finset (Fin ((k + 1) + 1))) := hy_mono.injective.injOn
  let P : Polynomial ℝ := Lagrange.interpolate Finset.univ y (f ∘ y)
  have hP_deg_lt : P.degree < ↑(#(Finset.univ : Finset (Fin ((k + 1) + 1)))) :=
    Lagrange.degree_interpolate_lt _ hvs
  have hP_natDeg : P.natDegree ≤ k + 1 := by
    rcases eq_or_ne P 0 with hP0 | hP0
    · simp [hP0]
    · rw [Polynomial.degree_eq_natDegree hP0, Finset.card_univ, Fintype.card_fin,
        Nat.cast_lt] at hP_deg_lt
      exact Nat.le_of_lt_succ hP_deg_lt
  have hP_coeff : P.coeff (k + 1) = Lagrange.dividedDiff y f :=
    (Lagrange.dividedDiff_eq_coeff_interpolate hy_mono.injective f).symm
  let R : ℝ → ℝ := fun t ↦ f t - P.eval t
  have hR_cont : ContinuousOn R (Icc (y 0) (y (Fin.last (k + 1)))) :=
    hf_cont.sub (Lagrange.contDiff_polynomial_eval P 0).continuous.continuousOn
  have hR_cd : ContDiffOn ℝ (k + 1) R (Ioo (y 0) (y (Fin.last (k + 1)))) :=
    hf_cd'.sub (Lagrange.contDiff_polynomial_eval P _).contDiffOn
  have hy_Icc : ∀ i, y i ∈ Icc (y 0) (y (Fin.last (k + 1))) := fun i ↦
    ⟨hy_mono.monotone (Fin.zero_le i), hy_mono.monotone (Fin.le_last i)⟩
  have hR_roots : ∀ i, R (y i) = 0 := fun i ↦ by
    dsimp only [R, P]
    rw [Lagrange.eval_interpolate_at_node (f ∘ y) hvs (Finset.mem_univ i), Function.comp_apply,
      sub_self]
  let z0 : Fin (0 + (k + 1) + 1) → ℝ := y ∘ Fin.cast (by omega)
  have hz0_mono : StrictMono z0 := hy_mono.comp (Fin.castOrderIso (by omega)).strictMono
  obtain ⟨w, _, _, _, hw_Ioo, hw_iter⟩ :=
    rolle_chain_boundary (j := k + 1) (r := 0) hR_cont hR_cd hz0_mono
      (fun i ↦ hy_Icc _) (fun i ↦ hR_roots _)
  refine ⟨w 0, hw_Ioo (Nat.succ_pos k) 0, ?_⟩
  have hdd_eq : Lagrange.dividedDiff x f = Lagrange.dividedDiff y f := by
    rw [← Lagrange.dividedDiff_comp_equiv x e f]
    exact (Lagrange.dividedDiff_comp_equiv x' (Tuple.sort x') f).symm
  have hP_deriv : iteratedDeriv (k + 1) (fun t : ℝ ↦ P.eval t) (w 0) =
      ((k + 1).factorial : ℝ) * P.coeff (k + 1) := by
    rw [congrFun (Lagrange.iteratedDeriv_polynomial_eval P (k + 1)) (w 0)]
    have hdeg_le : (Polynomial.derivative^[k + 1] P).natDegree ≤ 0 := by
      have h1 := (Polynomial.natDegree_iterate_derivative P (k + 1)).trans
        (Nat.sub_le_sub_right hP_natDeg (k + 1))
      simpa using h1
    rw [Polynomial.eq_C_of_natDegree_le_zero hdeg_le, Polynomial.eval_C,
      Polynomial.coeff_iterate_derivative, zero_add, nsmul_eq_mul, Nat.descFactorial_self]
  have hsub_deriv : iteratedDeriv (k + 1) R (w 0) =
      iteratedDeriv (k + 1) f (w 0) - iteratedDeriv (k + 1) (fun t : ℝ ↦ P.eval t) (w 0) := by
    have hcd_f : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f (w 0) :=
      hf_cd'.contDiffAt (isOpen_Ioo.mem_nhds (hw_Ioo (Nat.succ_pos k) 0))
    have hcd_P : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun t : ℝ ↦ P.eval t) (w 0) :=
      (Lagrange.contDiff_polynomial_eval P _).contDiffAt
    exact iteratedDeriv_sub hcd_f hcd_P
  have h0 := hw_iter 0
  rw [hsub_deriv, hP_deriv, hP_coeff, sub_eq_zero] at h0
  have hsub_eq : 2 + k - 1 = k + 1 := by omega
  have hfac_ne : (((k + 1).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
  rw [hsub_eq, hdd_eq, h0, mul_div_cancel_left₀ _ hfac_ne]

/-- Specialization of Theorem 2 for `ContDiffOn ℝ (n - 1) f U` on an open
order-connected set `U` (such as `(0, ∞)`). -/
theorem dividedDiff_mean_value_of_contDiffOn {n : ℕ} (hn : 2 ≤ n) {U : Set ℝ}
    (hU_ord : OrdConnected U) (hU_open : IsOpen U) {x : Fin n → ℝ}
    (hx : Function.Injective x) (hxU : ∀ i, x i ∈ U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (n - 1) f U) :
    ∃ x₀ ∈ Ioo (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) x)
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) x),
      Lagrange.dividedDiff x f = iteratedDeriv (n - 1) f x₀ / ((n - 1).factorial : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hlen : 2 + k = (k + 1) + 1 := by omega
  let e : Fin ((k + 1) + 1) ≃ Fin (2 + k) := finCongr hlen.symm
  let x' : Fin ((k + 1) + 1) → ℝ := x ∘ e
  have hx' : Function.Injective x' := hx.comp e.injective
  have hsub_eq : 2 + k - 1 = k + 1 := by omega
  have hf' : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f U := by
    have hcast : ((2 + k : ℕ) : WithTop ℕ∞) - 1 = ((k + 1 : ℕ) : WithTop ℕ∞) := by
      rw [← hsub_eq]
      norm_cast
    rwa [hcast] at hf
  obtain ⟨ξ, hξ, _, hdd⟩ :=
    PaperLib.Lagrange.exists_dividedDiff_eq_iteratedDeriv_div_factorial
      (Nat.succ_pos k) hU_ord hU_open hx' (fun i ↦ hxU (e i)) hf'
  have hinf_eq : Finset.univ.inf' Finset.univ_nonempty x' =
      Finset.univ.inf' Finset.univ_nonempty x := by
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      have h : x' (e.symm i) = x i := by simp [x']
      exact h ▸ Finset.inf'_le x' (Finset.mem_univ (e.symm i))
    · refine Finset.le_inf' _ _ fun i _ ↦ Finset.inf'_le x (Finset.mem_univ (e i))
  have hsup_eq : Finset.univ.sup' Finset.univ_nonempty x' =
      Finset.univ.sup' Finset.univ_nonempty x := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ Finset.le_sup' x (Finset.mem_univ (e i))
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have h : x' (e.symm i) = x i := by simp [x']
      exact h ▸ Finset.le_sup' x' (Finset.mem_univ (e.symm i))
  rw [hinf_eq, hsup_eq] at hξ
  refine ⟨ξ, hξ, ?_⟩
  rw [hsub_eq, ← Lagrange.dividedDiff_comp_equiv x e f]
  exact hdd

/-- Single-node (`n = 1`) companion to Theorem 2 on `[m, M] = {x 0}`. -/
theorem dividedDiff_mean_value_fin_one (x : Fin 1 → ℝ) (f : ℝ → ℝ) :
    ∃ x₀ ∈ Icc (Finset.univ.inf' Finset.univ_nonempty x)
        (Finset.univ.sup' Finset.univ_nonempty x),
      Lagrange.dividedDiff x f = iteratedDeriv 0 f x₀ / ((0 : ℕ).factorial : ℝ) := by
  refine ⟨x 0, ⟨Finset.inf'_le x (Finset.mem_univ 0), Finset.le_sup' x (Finset.mem_univ 0)⟩, ?_⟩
  simp

/-! ### Monotonicity of signed `(n - 1)`-st derivatives and `EReal` limits -/

private lemma hasDerivAt_iteratedDeriv_of_contDiffOn_Ioi {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  have hcd : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f x :=
    (hf.contDiffAt (isOpen_Ioi.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  have hle : ((1 : ℕ) : WithTop ℕ∞) + (k : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by
    norm_cast; omega
  have hdiff : DifferentiableAt ℝ (iteratedDeriv k f) x :=
    (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.differentiableAt.comp x
      ((hcd.iteratedFDeriv_right hle).differentiableAt one_ne_zero)
  rw [iteratedDeriv_succ]
  exact hdiff.hasDerivAt

private lemma contDiffOn_nat_of_infty {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (m : ℕ) :
    ContDiffOn ℝ m f (Ioi 0) :=
  hf.of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))

private lemma continuousOn_signed_iteratedDeriv {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (k : ℕ) :
    ContinuousOn (fun x ↦ (-1 : ℝ) ^ k * iteratedDeriv k f x) (Ioi 0) := by
  refine continuousOn_const.mul ?_
  have hcd := contDiffOn_nat_of_infty hf k
  exact ((hcd.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Ioi 0)).congr
    fun _ hx ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioi hx).symm)

private lemma hasDerivAt_signed_iteratedDeriv {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y ↦ (-1 : ℝ) ^ (n - 1) * iteratedDeriv (n - 1) f y)
      (-((-1 : ℝ) ^ n * iteratedDeriv n f x)) x := by
  have hd := (hasDerivAt_iteratedDeriv_of_contDiffOn_Ioi hf (n - 1) hx).const_mul
    ((-1 : ℝ) ^ (n - 1))
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hcoeff : (-1 : ℝ) ^ (n - 1) * iteratedDeriv (n - 1 + 1) f x =
      -((-1 : ℝ) ^ n * iteratedDeriv n f x) := by
    rw [hsub]
    conv_rhs => rw [← hsub, pow_succ, hsub]
    ring
  rwa [hcoeff] at hd

private lemma monotoneOn_signed_iteratedDeriv_of_completelyIncreasing {f : ℝ → ℝ}
    (hf : IsCompletelyIncreasingOnIoi f) {n : ℕ} (hn : 1 ≤ n) :
    MonotoneOn (fun x ↦ (-1 : ℝ) ^ (n - 1) * iteratedDeriv (n - 1) f x) (Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (continuousOn_signed_iteratedDeriv hf.1 _)
    (fun x hx ↦ (hasDerivAt_signed_iteratedDeriv hf.1 hn
      (by rwa [interior_Ioi] at hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_signed_iteratedDeriv hf.1 hn hx).deriv]
  linarith [hf.2.2 n hn x hx]

private lemma strictMonoOn_signed_iteratedDeriv_of_strictlyCompletelyIncreasing {f : ℝ → ℝ}
    (hf : IsStrictlyCompletelyIncreasingOnIoi f) {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (fun x ↦ (-1 : ℝ) ^ (n - 1) * iteratedDeriv (n - 1) f x) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_signed_iteratedDeriv hf.1 _)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_signed_iteratedDeriv hf.1 hn hx).deriv]
  linarith [hf.2.2 n hn x hx]

private lemma antitoneOn_signed_iteratedDeriv_of_completelyDecreasing {f : ℝ → ℝ}
    (hf : IsCompletelyDecreasingOnIoi f) {n : ℕ} (hn : 1 ≤ n) :
    AntitoneOn (fun x ↦ (-1 : ℝ) ^ (n - 1) * iteratedDeriv (n - 1) f x) (Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) (continuousOn_signed_iteratedDeriv hf.1 _)
    (fun x hx ↦ (hasDerivAt_signed_iteratedDeriv hf.1 hn
      (by rwa [interior_Ioi] at hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_signed_iteratedDeriv hf.1 hn hx).deriv]
  linarith [hf.2.2 n hn x hx]

private lemma strictAntiOn_signed_iteratedDeriv_of_strictlyCompletelyDecreasing {f : ℝ → ℝ}
    (hf : IsStrictlyCompletelyDecreasingOnIoi f) {n : ℕ} (hn : 1 ≤ n) :
    StrictAntiOn (fun x ↦ (-1 : ℝ) ^ (n - 1) * iteratedDeriv (n - 1) f x) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (continuousOn_signed_iteratedDeriv hf.1 _)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_signed_iteratedDeriv hf.1 hn hx).deriv]
  linarith [hf.2.2 n hn x hx]

private lemma antitoneOn_or_monotoneOn_iteratedDeriv {f : ℝ → ℝ}
    (hf : IsCompletelyMonotonePaper f) {n : ℕ} (hn : 1 ≤ n) :
    AntitoneOn (iteratedDeriv (n - 1) f) (Ioi 0) ∨
      MonotoneOn (iteratedDeriv (n - 1) f) (Ioi 0) := by
  rcases hf with hinc | hdec
  · have hm := monotoneOn_signed_iteratedDeriv_of_completelyIncreasing hinc hn
    rcases neg_one_pow_eq_or ℝ (n - 1) with hp | hp
    · right
      intro x hx y hy hxy
      have h := hm hx hy hxy
      simpa [hp] using h
    · left
      intro x hx y hy hxy
      have h := hm hx hy hxy
      simp only [hp, neg_one_mul] at h
      linarith
  · have ha := antitoneOn_signed_iteratedDeriv_of_completelyDecreasing hdec hn
    rcases neg_one_pow_eq_or ℝ (n - 1) with hp | hp
    · left
      intro x hx y hy hxy
      have h := ha hx hy hxy
      simpa [hp] using h
    · right
      intro x hx y hy hxy
      have h := ha hx hy hxy
      simp only [hp, neg_one_mul] at h
      linarith

private lemma tendsto_ereal_atTop_of_monotoneOn {g : ℝ → EReal} (hg : MonotoneOn g (Ioi 0)) :
    Tendsto g atTop (𝓝 (sSup ((fun x ↦ g x⁻¹) '' Ioi 0))) := by
  have hanti : AntitoneOn (fun x ↦ g x⁻¹) (Ioi 0) := fun x hx y hy hxy ↦
    hg (inv_pos.mpr hy) (inv_pos.mpr hx) (inv_anti₀ hx hxy)
  exact ((hanti.tendsto_nhdsGT (OrderTop.bddAbove _)).comp tendsto_inv_atTop_nhdsGT_zero).congr
    fun r ↦ by simp

private lemma tendsto_ereal_atTop_of_antitoneOn {g : ℝ → EReal} (hg : AntitoneOn g (Ioi 0)) :
    Tendsto g atTop (𝓝 (sInf ((fun x ↦ g x⁻¹) '' Ioi 0))) := by
  have hmono : MonotoneOn (fun x ↦ g x⁻¹) (Ioi 0) := fun x hx y hy hxy ↦
    hg (inv_pos.mpr hy) (inv_pos.mpr hx) (inv_anti₀ hx hxy)
  exact ((hmono.tendsto_nhdsGT (OrderBot.bddBelow _)).comp tendsto_inv_atTop_nhdsGT_zero).congr
    fun r ↦ by simp

/-- **Proposition 1(1) (, eq. ):** for any completely monotone
function `f` on `(0, ∞)` and `1 ≤ n`, the extended-real limits `f^{(n-1)}(0)` as `x → 0^+` and
`f^{(n-1)}(∞)` as `x → ∞` exist in `EReal`. -/
theorem tendsto_iteratedDeriv_ereal_endpoints {f : ℝ → ℝ}
    (hf : IsCompletelyMonotonePaper f) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun x ↦ Real.toEReal (iteratedDeriv (n - 1) f x)) (𝓝[>] (0 : ℝ))
        (𝓝 (derivZeroLim (n - 1) f)) ∧
      Tendsto (fun x ↦ Real.toEReal (iteratedDeriv (n - 1) f x)) atTop
        (𝓝 (derivTopLim (n - 1) f)) := by
  rcases antitoneOn_or_monotoneOn_iteratedDeriv hf hn with hanti | hmono
  · have hantiE : AntitoneOn (fun x ↦ Real.toEReal (iteratedDeriv (n - 1) f x)) (Ioi 0) :=
      fun x hx y hy hxy ↦ EReal.coe_le_coe_iff.mpr (hanti hx hy hxy)
    have ht0 := hantiE.tendsto_nhdsGT (OrderTop.bddAbove _)
    have htTop := tendsto_ereal_atTop_of_antitoneOn hantiE
    have hlim0 : derivZeroLim (n - 1) f = _ := ht0.limUnder_eq
    have hlimTop : derivTopLim (n - 1) f = _ := htTop.limUnder_eq
    rw [hlim0, hlimTop]
    exact ⟨ht0, htTop⟩
  · have hmonoE : MonotoneOn (fun x ↦ Real.toEReal (iteratedDeriv (n - 1) f x)) (Ioi 0) :=
      fun x hx y hy hxy ↦ EReal.coe_le_coe_iff.mpr (hmono hx hy hxy)
    have ht0 := hmonoE.tendsto_nhdsGT (OrderBot.bddBelow _)
    have htTop := tendsto_ereal_atTop_of_monotoneOn hmonoE
    have hlim0 : derivZeroLim (n - 1) f = _ := ht0.limUnder_eq
    have hlimTop : derivTopLim (n - 1) f = _ := htTop.limUnder_eq
    rw [hlim0, hlimTop]
    exact ⟨ht0, htTop⟩

/-- When `iteratedDeriv k f` has a finite right-hand limit `L` as `x → 0^+`, `derivZeroLim k f`
equals `Real.toEReal L`. -/
theorem derivZeroLim_eq_of_tendsto {k : ℕ} {f : ℝ → ℝ} {L : ℝ}
    (h : Tendsto (iteratedDeriv k f) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    derivZeroLim k f = Real.toEReal L :=
  (EReal.continuous_coe_iff.mpr continuous_id |>.tendsto L |>.comp h).limUnder_eq

/-- When `iteratedDeriv k f` has a finite limit `L` as `x → ∞`, `derivTopLim k f`
equals `Real.toEReal L`. -/
theorem derivTopLim_eq_of_tendsto {k : ℕ} {f : ℝ → ℝ} {L : ℝ}
    (h : Tendsto (iteratedDeriv k f) atTop (𝓝 L)) :
    derivTopLim k f = Real.toEReal L :=
  (EReal.continuous_coe_iff.mpr continuous_id |>.tendsto L |>.comp h).limUnder_eq

/-! ### Endpoint comparison lemmas in `EReal` -/

private lemma coe_mul_derivExtVal_le_of_monotoneOn {k : ℕ} {f : ℝ → ℝ} {c : ℝ}
    (hc : c ≠ 0)
    (hmono : MonotoneOn (fun x ↦ c * iteratedDeriv k f x) (Ioi 0))
    {u v : EReal} (hu0 : 0 ≤ u) (huv : u ≤ v) :
    Real.toEReal c * derivExtVal k f u ≤ Real.toEReal c * derivExtVal k f v := by
  let g : ℝ → EReal := fun x ↦ Real.toEReal (c * iteratedDeriv k f x)
  have hg_mono : MonotoneOn g (Ioi 0) := fun x hx y hy hxy ↦
    EReal.coe_le_coe_iff.mpr (hmono hx hy hxy)
  have hg_eq : ∀ x : ℝ, g x = Real.toEReal c * Real.toEReal (iteratedDeriv k f x) := fun x ↦
    EReal.coe_mul c (iteratedDeriv k f x)
  have ht0 : Tendsto (fun x ↦ Real.toEReal (iteratedDeriv k f x)) (𝓝[>] (0 : ℝ))
      (𝓝 (derivZeroLim k f)) := by
    have hg0 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (sInf (g '' Ioi 0))) :=
      hg_mono.tendsto_nhdsGT (OrderBot.bddBelow _)
    have ht_inv := EReal.Tendsto.const_mul (a := Real.toEReal c⁻¹) hg0
      (Or.inl (EReal.coe_ne_bot c⁻¹)) (Or.inl (EReal.coe_ne_top c⁻¹))
    have hsimp : (fun x : ℝ ↦ Real.toEReal c⁻¹ * g x) =
        fun x ↦ Real.toEReal (iteratedDeriv k f x) := by
      ext x
      simp only [hg_eq, ← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [hsimp] at ht_inv
    have hlim : derivZeroLim k f = _ := ht_inv.limUnder_eq
    rwa [hlim]
  have htTop : Tendsto (fun x ↦ Real.toEReal (iteratedDeriv k f x)) atTop
      (𝓝 (derivTopLim k f)) := by
    have hgTop : Tendsto g atTop (𝓝 (sSup ((fun x ↦ g x⁻¹) '' Ioi 0))) :=
      tendsto_ereal_atTop_of_monotoneOn hg_mono
    have ht_inv := EReal.Tendsto.const_mul (a := Real.toEReal c⁻¹) hgTop
      (Or.inl (EReal.coe_ne_bot c⁻¹)) (Or.inl (EReal.coe_ne_top c⁻¹))
    have hsimp : (fun x : ℝ ↦ Real.toEReal c⁻¹ * g x) =
        fun x ↦ Real.toEReal (iteratedDeriv k f x) := by
      ext x
      simp only [hg_eq, ← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [hsimp] at ht_inv
    have hlim : derivTopLim k f = _ := ht_inv.limUnder_eq
    rwa [hlim]
  have hg0' : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (Real.toEReal c * derivZeroLim k f)) := by
    have h := EReal.Tendsto.const_mul (a := Real.toEReal c) ht0
      (Or.inl (EReal.coe_ne_bot c)) (Or.inl (EReal.coe_ne_top c))
    exact h.congr fun x ↦ (hg_eq x).symm
  have hgTop' : Tendsto g atTop (𝓝 (Real.toEReal c * derivTopLim k f)) := by
    have h := EReal.Tendsto.const_mul (a := Real.toEReal c) htTop
      (Or.inl (EReal.coe_ne_bot c)) (Or.inl (EReal.coe_ne_top c))
    exact h.congr fun x ↦ (hg_eq x).symm
  have h0_le : ∀ r : ℝ, 0 < r → Real.toEReal c * derivZeroLim k f ≤ g r := by
    intro r hr
    refine le_of_tendsto (b := g r) hg0' ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with x hx
    exact hg_mono hx.1 hr hx.2.le
  have h_le_Top : ∀ r : ℝ, 0 < r → g r ≤ Real.toEReal c * derivTopLim k f := by
    intro r hr
    refine ge_of_tendsto (b := g r) hgTop' ?_
    filter_upwards [eventually_ge_atTop r] with x hx
    exact hg_mono hr (hr.trans_le hx) hx
  cases u with
  | bot => exact absurd hu0 (by simp)
  | top =>
    have hv_top : v = ⊤ := top_le_iff.mp huv
    subst hv_top; exact le_rfl
  | coe r =>
    cases v with
    | bot => exact absurd (hu0.trans huv) (by simp)
    | top =>
      rcases eq_or_lt_of_le (EReal.coe_nonneg.mp hu0) with rfl | hr
      · simp only [EReal.coe_zero, derivExtVal_zero, derivExtVal_top]
        exact (h0_le 1 zero_lt_one).trans (h_le_Top 1 zero_lt_one)
      · rw [derivExtVal_coe_of_pos k f hr, derivExtVal_top, ← hg_eq]
        exact h_le_Top r hr
    | coe s =>
      have hrs : r ≤ s := EReal.coe_le_coe_iff.mp huv
      rcases eq_or_lt_of_le (EReal.coe_nonneg.mp hu0) with rfl | hr
      · rcases eq_or_lt_of_le hrs with rfl | hs
        · exact le_rfl
        · rw [EReal.coe_zero, derivExtVal_zero, derivExtVal_coe_of_pos k f hs, ← hg_eq]
          exact h0_le s hs
      · have hs : 0 < s := hr.trans_le hrs
        rw [derivExtVal_coe_of_pos k f hr, derivExtVal_coe_of_pos k f hs, ← hg_eq, ← hg_eq]
        exact hg_mono hr hs hrs

private lemma coe_mul_derivExtVal_lt_of_strictMonoOn {k : ℕ} {f : ℝ → ℝ} {c : ℝ}
    (hc : c ≠ 0)
    (hstrict : StrictMonoOn (fun x ↦ c * iteratedDeriv k f x) (Ioi 0))
    {u v : EReal} (hu0 : 0 ≤ u) (huv : u < v) :
    Real.toEReal c * derivExtVal k f u < Real.toEReal c * derivExtVal k f v := by
  have hmono : MonotoneOn (fun x ↦ c * iteratedDeriv k f x) (Ioi 0) := hstrict.monotoneOn
  let g : ℝ → EReal := fun x ↦ Real.toEReal (c * iteratedDeriv k f x)
  have hg_eq : ∀ x : ℝ, g x = Real.toEReal c * Real.toEReal (iteratedDeriv k f x) := fun x ↦
    EReal.coe_mul c (iteratedDeriv k f x)
  cases u with
  | bot => exact absurd hu0 (by simp)
  | top => exact absurd huv (not_lt_of_ge le_top)
  | coe r =>
    cases v with
    | bot => exact absurd huv (not_lt_of_ge bot_le)
    | top =>
      rcases eq_or_lt_of_le (EReal.coe_nonneg.mp hu0) with rfl | hr
      · have h1 := coe_mul_derivExtVal_le_of_monotoneOn hc hmono le_rfl
          (show (0 : EReal) ≤ Real.toEReal 1 from EReal.coe_nonneg.mpr zero_le_one)
        have h2 := coe_mul_derivExtVal_le_of_monotoneOn hc hmono
          (show (0 : EReal) ≤ Real.toEReal 2 from EReal.coe_nonneg.mpr (by norm_num))
          (le_top : Real.toEReal 2 ≤ ⊤)
        rw [derivExtVal_coe_of_pos k f zero_lt_one, ← hg_eq] at h1
        rw [derivExtVal_coe_of_pos k f (by norm_num : (0 : ℝ) < 2), ← hg_eq] at h2
        have h12 : g 1 < g 2 :=
          EReal.coe_lt_coe_iff.mpr (hstrict zero_lt_one (by norm_num) (by norm_num))
        exact h1.trans_lt (h12.trans_le h2)
      · have hr1_pos : 0 < r + 1 := add_pos hr zero_lt_one
        have h2 := coe_mul_derivExtVal_le_of_monotoneOn hc hmono
          (EReal.coe_nonneg.mpr hr1_pos.le) (le_top : Real.toEReal (r + 1) ≤ ⊤)
        rw [derivExtVal_coe_of_pos k f hr, ← hg_eq]
        rw [derivExtVal_coe_of_pos k f hr1_pos, ← hg_eq] at h2
        have h12 : g r < g (r + 1) :=
          EReal.coe_lt_coe_iff.mpr (hstrict hr hr1_pos (lt_add_one r))
        exact h12.trans_le h2
    | coe s =>
      have hrs : r < s := EReal.coe_lt_coe_iff.mp huv
      rcases eq_or_lt_of_le (EReal.coe_nonneg.mp hu0) with rfl | hr
      · let mid : ℝ := s / 2
        have hmid_pos : 0 < mid := half_pos hrs
        have hmid_lt : mid < s := half_lt_self hrs
        have h1 := coe_mul_derivExtVal_le_of_monotoneOn hc hmono le_rfl
          (show (0 : EReal) ≤ Real.toEReal mid from EReal.coe_nonneg.mpr hmid_pos.le)
        rw [derivExtVal_coe_of_pos k f hmid_pos, ← hg_eq] at h1
        rw [derivExtVal_coe_of_pos k f hrs, ← hg_eq]
        exact h1.trans_lt (EReal.coe_lt_coe_iff.mpr (hstrict hmid_pos hrs hmid_lt))
      · have hs : 0 < s := hr.trans hrs
        rw [derivExtVal_coe_of_pos k f hr, derivExtVal_coe_of_pos k f hs, ← hg_eq, ← hg_eq]
        exact EReal.coe_lt_coe_iff.mpr (hstrict hr hs hrs)

private lemma coe_mul_derivExtVal_ge_of_antitoneOn {k : ℕ} {f : ℝ → ℝ} {c : ℝ}
    (hc : c ≠ 0)
    (hanti : AntitoneOn (fun x ↦ c * iteratedDeriv k f x) (Ioi 0))
    {u v : EReal} (hu0 : 0 ≤ u) (huv : u ≤ v) :
    Real.toEReal c * derivExtVal k f v ≤ Real.toEReal c * derivExtVal k f u := by
  have hmono : MonotoneOn (fun x ↦ (-c) * iteratedDeriv k f x) (Ioi 0) := by
    intro x hx y hy hxy
    have h := hanti hx hy hxy
    dsimp only at h ⊢
    linarith
  have h := coe_mul_derivExtVal_le_of_monotoneOn (neg_ne_zero.mpr hc) hmono hu0 huv
  have hneg : ∀ z : EReal, Real.toEReal (-c) * z = -(Real.toEReal c * z) := fun z ↦ by
    rw [EReal.coe_neg, EReal.neg_mul]
  rw [hneg, hneg] at h
  exact EReal.neg_le_neg_iff.mp h

private lemma coe_mul_derivExtVal_gt_of_strictAntiOn {k : ℕ} {f : ℝ → ℝ} {c : ℝ}
    (hc : c ≠ 0)
    (hstrict : StrictAntiOn (fun x ↦ c * iteratedDeriv k f x) (Ioi 0))
    {u v : EReal} (hu0 : 0 ≤ u) (huv : u < v) :
    Real.toEReal c * derivExtVal k f v < Real.toEReal c * derivExtVal k f u := by
  have hmono : StrictMonoOn (fun x ↦ (-c) * iteratedDeriv k f x) (Ioi 0) := by
    intro x hx y hy hxy
    have h := hstrict hx hy hxy
    dsimp only at h ⊢
    linarith
  have h := coe_mul_derivExtVal_lt_of_strictMonoOn (neg_ne_zero.mpr hc) hmono hu0 huv
  have hneg : ∀ z : EReal, Real.toEReal (-c) * z = -(Real.toEReal c * z) := fun z ↦ by
    rw [EReal.coe_neg, EReal.neg_mul]
  rw [hneg, hneg] at h
  exact EReal.neg_lt_neg_iff.mp h

private lemma exists_altDividedDiffSum_eq_coe_mul_derivExtVal {n : ℕ} (hn : 1 ≤ n)
    {x : Fin n → ℝ} (hx : Function.Injective x) (hx_pos : ∀ i, 0 < x i)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    ∃ x₀ : ℝ, 0 < x₀ ∧
      Real.toEReal (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) x) ≤
        Real.toEReal x₀ ∧
      Real.toEReal x₀ ≤
        Real.toEReal (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) x) ∧
      (2 ≤ n →
        Real.toEReal (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) x) <
          Real.toEReal x₀ ∧
        Real.toEReal x₀ <
          Real.toEReal (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) x)) ∧
      Real.toEReal (altDividedDiffSum x f) =
        Real.toEReal ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) *
          derivExtVal (n - 1) f (Real.toEReal x₀) := by
  have hf_cd := contDiffOn_nat_of_infty hf (n - 1)
  rcases eq_or_lt_of_le hn with rfl | hn2
  · obtain ⟨x₀, hx₀, hdd⟩ := dividedDiff_mean_value_fin_one x f
    have hx₀_pos : 0 < x₀ := (hx_pos 0).trans_le ((Finset.le_inf' _ _ fun i _ ↦ by
      rw [Subsingleton.elim i 0]).trans hx₀.1)
    refine ⟨x₀, hx₀_pos, EReal.coe_le_coe_iff.mpr hx₀.1, EReal.coe_le_coe_iff.mpr hx₀.2,
      fun h ↦ absurd h (by omega), ?_⟩
    have h1 : altDividedDiffSum x f = (-1 : ℝ) ^ (1 - 1) * Lagrange.dividedDiff x f :=
      altDividedDiffSum_eq_neg_one_pow_mul_dividedDiff x f
    rw [h1, hdd, derivExtVal_coe_of_pos _ f hx₀_pos, ← EReal.coe_mul]
    congr 1; simp
  · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    obtain ⟨x₀, hx₀, hdd⟩ :=
      dividedDiff_mean_value_of_contDiffOn hn2 (ordConnected_Ioi) isOpen_Ioi hx hx_pos hf_cd
    have hx₀_pos : 0 < x₀ := (Finset.le_inf' _ _ fun i _ ↦ (hx_pos i).le).trans_lt hx₀.1
    refine ⟨x₀, hx₀_pos, EReal.coe_le_coe_iff.mpr hx₀.1.le, EReal.coe_le_coe_iff.mpr hx₀.2.le,
      fun _ ↦ ⟨EReal.coe_lt_coe_iff.mpr hx₀.1, EReal.coe_lt_coe_iff.mpr hx₀.2⟩, ?_⟩
    rw [altDividedDiffSum_eq_neg_one_pow_mul_dividedDiff x f, hdd,
      derivExtVal_coe_of_pos _ f hx₀_pos, ← EReal.coe_mul]
    congr 1; ring

/-! ### Main inequality: Proposition 1(2) (, eq. ) -/

private lemma signed_coeff_ne_zero (n : ℕ) :
    (-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ) ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1)))

private lemma monotoneOn_signed_coeff_iteratedDeriv {f : ℝ → ℝ}
    (hf : IsCompletelyIncreasingOnIoi f) {n : ℕ} (hn : 1 ≤ n) :
    MonotoneOn (fun x ↦ ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) *
      iteratedDeriv (n - 1) f x) (Ioi 0) := by
  have hm := monotoneOn_signed_iteratedDeriv_of_completelyIncreasing hf hn
  have hfac_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (n - 1))
  intro x hx y hy hxy
  have h := hm hx hy hxy
  dsimp only at h ⊢
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h hfac_pos.le

private lemma strictMonoOn_signed_coeff_iteratedDeriv {f : ℝ → ℝ}
    (hf : IsStrictlyCompletelyIncreasingOnIoi f) {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (fun x ↦ ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) *
      iteratedDeriv (n - 1) f x) (Ioi 0) := by
  have hm := strictMonoOn_signed_iteratedDeriv_of_strictlyCompletelyIncreasing hf hn
  have hfac_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (n - 1))
  intro x hx y hy hxy
  have h := hm hx hy hxy
  dsimp only at h ⊢
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact div_lt_div_of_pos_right h hfac_pos

private lemma antitoneOn_signed_coeff_iteratedDeriv {f : ℝ → ℝ}
    (hf : IsCompletelyDecreasingOnIoi f) {n : ℕ} (hn : 1 ≤ n) :
    AntitoneOn (fun x ↦ ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) *
      iteratedDeriv (n - 1) f x) (Ioi 0) := by
  have ha := antitoneOn_signed_iteratedDeriv_of_completelyDecreasing hf hn
  have hfac_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (n - 1))
  intro x hx y hy hxy
  have h := ha hx hy hxy
  dsimp only at h ⊢
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h hfac_pos.le

private lemma strictAntiOn_signed_coeff_iteratedDeriv {f : ℝ → ℝ}
    (hf : IsStrictlyCompletelyDecreasingOnIoi f) {n : ℕ} (hn : 1 ≤ n) :
    StrictAntiOn (fun x ↦ ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) *
      iteratedDeriv (n - 1) f x) (Ioi 0) := by
  have ha := strictAntiOn_signed_iteratedDeriv_of_strictlyCompletelyDecreasing hf hn
  have hfac_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (n - 1))
  intro x hx y hy hxy
  have h := ha hx hy hxy
  dsimp only at h ⊢
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact div_lt_div_of_pos_right h hfac_pos

/-- **Proposition 1(2) (, eq. , completely increasing case):**
for `1 ≤ n`, a completely increasing function `f` on `(0, ∞)`, pairwise distinct nodes
`x : Fin n → ℝ` in `(0, ∞)` with minimum `m` and maximum `M`, and any
`(a, b) ∈ [0, m] × [M, ∞]` in `EReal`,
`((-1)^{n-1}/(n-1)!) f^{(n-1)}(a) ≤ altDividedDiffSum x f ≤ ((-1)^{n-1}/(n-1)!) f^{(n-1)}(b)`. -/
theorem altDividedDiffSum_bounds_of_completelyIncreasing {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf : IsCompletelyIncreasingOnIoi f)
    {x : Fin n → ℝ} (hx : Function.Injective x) (hx_pos : ∀ i, 0 < x i)
    {a b : EReal}
    (ha : a ∈ Icc (0 : EReal)
      (Real.toEReal (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) x)))
    (hb : b ∈ Icc
      (Real.toEReal (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) x)) (⊤ : EReal)) :
    Real.toEReal ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) * derivExtVal (n - 1) f a ≤
        Real.toEReal (altDividedDiffSum x f) ∧
      Real.toEReal (altDividedDiffSum x f) ≤
        Real.toEReal ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) * derivExtVal (n - 1) f b := by
  obtain ⟨x₀, hx₀_pos, hm_x₀, hx₀_M, _, heq⟩ :=
    exists_altDividedDiffSum_eq_coe_mul_derivExtVal hn hx hx_pos hf.1
  have hm := monotoneOn_signed_coeff_iteratedDeriv hf hn
  have hc := signed_coeff_ne_zero n
  rw [heq]
  exact ⟨coe_mul_derivExtVal_le_of_monotoneOn hc hm ha.1 (ha.2.trans hm_x₀),
    coe_mul_derivExtVal_le_of_monotoneOn hc hm (EReal.coe_nonneg.mpr hx₀_pos.le)
      (hx₀_M.trans hb.1)⟩

/-- **Proposition 1(2) (strictly completely increasing case):** for `2 ≤ n` and a strictly
completely increasing function `f` on `(0, ∞)`, both inequalities in eq. are
strict for all `(a, b) ∈ [0, m] × [M, ∞]`. -/
theorem altDividedDiffSum_strict_bounds_of_strictlyCompletelyIncreasing {n : ℕ} (hn : 2 ≤ n)
    {f : ℝ → ℝ} (hf : IsStrictlyCompletelyIncreasingOnIoi f)
    {x : Fin n → ℝ} (hx : Function.Injective x) (hx_pos : ∀ i, 0 < x i)
    {a b : EReal}
    (ha : a ∈ Icc (0 : EReal)
      (Real.toEReal (Finset.univ.inf'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) x)))
    (hb : b ∈ Icc
      (Real.toEReal (Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) x)) (⊤ : EReal)) :
    Real.toEReal ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) * derivExtVal (n - 1) f a <
        Real.toEReal (altDividedDiffSum x f) ∧
      Real.toEReal (altDividedDiffSum x f) <
        Real.toEReal ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) * derivExtVal (n - 1) f b := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨x₀, hx₀_pos, _, _, hstrict_x₀, heq⟩ :=
    exists_altDividedDiffSum_eq_coe_mul_derivExtVal hn1 hx hx_pos hf.1
  obtain ⟨hm_lt, hM_lt⟩ := hstrict_x₀ hn
  have hm := strictMonoOn_signed_coeff_iteratedDeriv hf hn1
  have hc := signed_coeff_ne_zero n
  rw [heq]
  exact ⟨coe_mul_derivExtVal_lt_of_strictMonoOn hc hm ha.1 (lt_of_le_of_lt ha.2 hm_lt),
    coe_mul_derivExtVal_lt_of_strictMonoOn hc hm (EReal.coe_nonneg.mpr hx₀_pos.le)
      (lt_of_lt_of_le hM_lt hb.1)⟩

/-- **Proposition 1(2) (, eq. , completely decreasing case):**
for `1 ≤ n`, a completely decreasing function `f` on `(0, ∞)`, pairwise distinct nodes
`x : Fin n → ℝ` in `(0, ∞)` with minimum `m` and maximum `M`, and any
`(a, b) ∈ [0, m] × [M, ∞]` in `EReal`,
`((-1)^{n-1}/(n-1)!) f^{(n-1)}(b) ≤ altDividedDiffSum x f ≤ ((-1)^{n-1}/(n-1)!) f^{(n-1)}(a)`. -/
theorem altDividedDiffSum_bounds_of_completelyDecreasing {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf : IsCompletelyDecreasingOnIoi f)
    {x : Fin n → ℝ} (hx : Function.Injective x) (hx_pos : ∀ i, 0 < x i)
    {a b : EReal}
    (ha : a ∈ Icc (0 : EReal)
      (Real.toEReal (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) x)))
    (hb : b ∈ Icc
      (Real.toEReal (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) x)) (⊤ : EReal)) :
    Real.toEReal ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) * derivExtVal (n - 1) f b ≤
        Real.toEReal (altDividedDiffSum x f) ∧
      Real.toEReal (altDividedDiffSum x f) ≤
        Real.toEReal ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) * derivExtVal (n - 1) f a := by
  obtain ⟨x₀, hx₀_pos, hm_x₀, hx₀_M, _, heq⟩ :=
    exists_altDividedDiffSum_eq_coe_mul_derivExtVal hn hx hx_pos hf.1
  have ha' := antitoneOn_signed_coeff_iteratedDeriv hf hn
  have hc := signed_coeff_ne_zero n
  rw [heq]
  exact ⟨coe_mul_derivExtVal_ge_of_antitoneOn hc ha' (EReal.coe_nonneg.mpr hx₀_pos.le)
      (hx₀_M.trans hb.1),
    coe_mul_derivExtVal_ge_of_antitoneOn hc ha' ha.1 (ha.2.trans hm_x₀)⟩

/-- **Proposition 1(2) (strictly completely decreasing case):** for `2 ≤ n` and a strictly
completely decreasing function `f` on `(0, ∞)`, both inequalities in eq. are
strict for all `(a, b) ∈ [0, m] × [M, ∞]`. -/
theorem altDividedDiffSum_strict_bounds_of_strictlyCompletelyDecreasing {n : ℕ} (hn : 2 ≤ n)
    {f : ℝ → ℝ} (hf : IsStrictlyCompletelyDecreasingOnIoi f)
    {x : Fin n → ℝ} (hx : Function.Injective x) (hx_pos : ∀ i, 0 < x i)
    {a b : EReal}
    (ha : a ∈ Icc (0 : EReal)
      (Real.toEReal (Finset.univ.inf'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) x)))
    (hb : b ∈ Icc
      (Real.toEReal (Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) x)) (⊤ : EReal)) :
    Real.toEReal ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) * derivExtVal (n - 1) f b <
        Real.toEReal (altDividedDiffSum x f) ∧
      Real.toEReal (altDividedDiffSum x f) <
        Real.toEReal ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) * derivExtVal (n - 1) f a := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨x₀, hx₀_pos, _, _, hstrict_x₀, heq⟩ :=
    exists_altDividedDiffSum_eq_coe_mul_derivExtVal hn1 hx hx_pos hf.1
  obtain ⟨hm_lt, hM_lt⟩ := hstrict_x₀ hn
  have ha' := strictAntiOn_signed_coeff_iteratedDeriv hf hn1
  have hc := signed_coeff_ne_zero n
  rw [heq]
  exact ⟨coe_mul_derivExtVal_gt_of_strictAntiOn hc ha' (EReal.coe_nonneg.mpr hx₀_pos.le)
      (lt_of_lt_of_le hM_lt hb.1),
    coe_mul_derivExtVal_gt_of_strictAntiOn hc ha' ha.1 (lt_of_le_of_lt ha.2 hm_lt)⟩

/-- Real-valued corollary of Proposition 1(2) for strictly completely increasing functions when
`f^{(n-1)}` has finite limits `L₀` at `0^+` and `L_inf` at `∞` (`2 ≤ n`). -/
theorem altDividedDiffSum_real_bounds_of_strictlyCompletelyIncreasing {n : ℕ} (hn : 2 ≤ n)
    {f : ℝ → ℝ} (hf : IsStrictlyCompletelyIncreasingOnIoi f)
    {L₀ L_inf : ℝ}
    (hL₀ : Tendsto (iteratedDeriv (n - 1) f) (𝓝[>] (0 : ℝ)) (𝓝 L₀))
    (hL_inf : Tendsto (iteratedDeriv (n - 1) f) atTop (𝓝 L_inf))
    {x : Fin n → ℝ} (hx : Function.Injective x) (hx_pos : ∀ i, 0 < x i) :
    ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) * L₀ < altDividedDiffSum x f ∧
      altDividedDiffSum x f < ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) * L_inf := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hlow, hhigh⟩ := altDividedDiffSum_strict_bounds_of_strictlyCompletelyIncreasing hn hf hx
    hx_pos (a := 0) (b := ⊤)
    ⟨le_rfl, EReal.coe_le_coe_iff.mpr (Finset.le_inf' _ _ fun i _ ↦ (hx_pos i).le)⟩
    ⟨le_top, le_rfl⟩
  rw [derivExtVal_zero, derivZeroLim_eq_of_tendsto hL₀, ← EReal.coe_mul,
    EReal.coe_lt_coe_iff] at hlow
  rw [derivExtVal_top, derivTopLim_eq_of_tendsto hL_inf, ← EReal.coe_mul,
    EReal.coe_lt_coe_iff] at hhigh
  exact ⟨hlow, hhigh⟩

/-- Real-valued corollary of Proposition 1(2) for strictly completely decreasing functions when
`f^{(n-1)}` has finite limits `L₀` at `0^+` and `L_inf` at `∞` (`2 ≤ n`). -/
theorem altDividedDiffSum_real_bounds_of_strictlyCompletelyDecreasing {n : ℕ} (hn : 2 ≤ n)
    {f : ℝ → ℝ} (hf : IsStrictlyCompletelyDecreasingOnIoi f)
    {L₀ L_inf : ℝ}
    (hL₀ : Tendsto (iteratedDeriv (n - 1) f) (𝓝[>] (0 : ℝ)) (𝓝 L₀))
    (hL_inf : Tendsto (iteratedDeriv (n - 1) f) atTop (𝓝 L_inf))
    {x : Fin n → ℝ} (hx : Function.Injective x) (hx_pos : ∀ i, 0 < x i) :
    ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) * L_inf < altDividedDiffSum x f ∧
      altDividedDiffSum x f < ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) * L₀ := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hlow, hhigh⟩ := altDividedDiffSum_strict_bounds_of_strictlyCompletelyDecreasing hn hf hx
    hx_pos (a := 0) (b := ⊤)
    ⟨le_rfl, EReal.coe_le_coe_iff.mpr (Finset.le_inf' _ _ fun i _ ↦ (hx_pos i).le)⟩
    ⟨le_top, le_rfl⟩
  rw [derivExtVal_top, derivTopLim_eq_of_tendsto hL_inf, ← EReal.coe_mul,
    EReal.coe_lt_coe_iff] at hlow
  rw [derivExtVal_zero, derivZeroLim_eq_of_tendsto hL₀, ← EReal.coe_mul,
    EReal.coe_lt_coe_iff] at hhigh
  exact ⟨hlow, hhigh⟩

end Papers.arxiv_2204_06602
