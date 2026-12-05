/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geanina Maria Lachescu, Ionel Roventa, "The
   Hardy-Littlewood-Polya inequality of majorization in the context of w-m-star-convex
   functions", arXiv:2207.08058, https://arxiv.org/abs/2207.08058. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08058.Majorization

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Topology

/-!
# Hardy–Littlewood–Pólya Majorization Inequality for $\omega$-$m$-Star-Convex Functions

This module formalizes Section 4 (lines 500–580) of Lăchescu–Rovența (`arXiv:2207.08058v1`),
including the main Hardy–Littlewood–Pólya theorem on ordered normed spaces, its Bochner-integral
and classical scalar corollaries, the necessity of operator isotonicity of the differential, the
right-increasing (`mR↑` / `wmR↑`) exercise variant, a counterexample to the unscaled modulus term
in `\eqref{Cons1}`, and a joint non-vacuity witness on a genuine non-scalar ordered Banach space.

## Main declarations

* `Papers.arxiv_2207_08058.IsOperatorMonotoneOn`: isotonicity of an operator-valued map
  `Φ' : E → E →L[ℝ] F` in the positive-operator cone order (`IsPositiveLinearMap (Φ' y - Φ' x)`).
* `Papers.arxiv_2207_08058.abel_sum_clm`: Abel summation by parts for continuous linear operators
  on `Fin (N + 1)`.
* `Papers.arxiv_2207_08058.hlp_mLeftMaj`, `Papers.arxiv_2207_08058.hlp_weakMLeftMaj`:
  repaired Theorem `\ref{thmHLPgen}` (`\eqref{Cons1}` with the exact factor `m` on the modulus sum)
  for strong `MLeftMaj` and weak `WeakMLeftMaj` (with isotone `Φ`).
* `Papers.arxiv_2207_08058.hlp_mLeftMaj_integral`,
  `Papers.arxiv_2207_08058.hlp_weakMLeftMaj_integral`: Bochner-integral formulations over
  `discreteProbMeasure`.
* `Papers.arxiv_2207_08058.hlp_classical_real`,
  `Papers.arxiv_2207_08058.hlp_weak_classical_real`: classical scalar Hardy–Littlewood–Pólya
  inequalities (`m = 1`, `ω = 0`, `E = F = ℝ`) for continuous convex (and nondecreasing continuous
  convex) functions on arbitrary convex subsets `C : Set ℝ` (including compact intervals `[a, b]`).
* `Papers.arxiv_2207_08058.not_hlp_mLeftMaj_without_m_factor`: explicit counterexample showing
  the omitted factor `m` on `ω` in `\eqref{Cons1}` is required.
* `Papers.arxiv_2207_08058.hlp_mLeftMaj_nonvacuous_witness`: joint non-vacuity witness of
  `hlp_mLeftMaj` on `Fin 2 → ℝ` with `m = 1/2`, `ω r = r ^ 2`, `N = 3`, strictly decreasing `x`,
  and non-antitone `y`.
* `Papers.arxiv_2207_08058.hlp_mLeftMaj_implies_isOperatorMonotoneOn_gateauxDeriv`,
  `Papers.arxiv_2207_08058.exists_convex_not_hlp_mLeftMaj`: necessity of isotonicity of `dΦ`
  (Remark 3) and a concrete convex counterexample on `Fin 2 → ℝ`.
* `Papers.arxiv_2207_08058.hlp_mRightMaj_convex_rev`,
  `Papers.arxiv_2207_08058.hlp_weakMRightMaj_convex_rev`,
  `Papers.arxiv_2207_08058.not_hlp_mRightMaj_cons1`,
  `Papers.arxiv_2207_08058.not_hlp_mRightMaj_lt_one`: the `mR↑` / `wmR↑` exercise variant
  (reversing the inequality for `m = 1` with isotone `dΦ`, showing `\eqref{Cons1}` fails under
  `MRightMaj 1`, and showing neither direction holds for `0 < m < 1`).

## Source correspondence

Read against `main.tex` (`arXiv:2207.08058v1`):

* `\ref{thmHLPgen}` and `\eqref{Cons1}` (lines 507–569): `IsOperatorMonotoneOn`, `abel_sum_clm`,
  `hlp_mLeftMaj`, `hlp_weakMLeftMaj`, `hlp_mLeftMaj_integral`, `hlp_weakMLeftMaj_integral`,
  `hlp_classical_real`, `hlp_weak_classical_real`, `not_hlp_mLeftMaj_without_m_factor`,
  `hlp_mLeftMaj_nonvacuous_witness`.
* Remark 3 (lines 571–575): `hlp_mLeftMaj_implies_isOperatorMonotoneOn_gateauxDeriv`,
  `exists_convex_not_hlp_mLeftMaj`.
* Exercise on `\prec_{wmR^\uparrow}` and `\prec_{mR^\uparrow}` (lines 577–579):
  `hlp_mRightMaj_convex_rev`, `hlp_weakMRightMaj_convex_rev`, `not_hlp_mRightMaj_cons1`,
  `not_hlp_mRightMaj_lt_one`.

## Formalization Notes

* In `\eqref{Cons1}` (lines 515–517) and its proof (lines 538–546), the paper omits the factor `m`
  multiplying `∑ k, λ_k ω(‖x_k - y_k‖)` carried over from Lemma `\ref{lem1}` (`\eqref{grad_ineq}`).
  For `m = 1/4`, `Φ(x) = x^2`, `ω(r) = r^2`, `N = 1`, `x_0 = 1/4`, `y_0 = 1`, the literal
  inequality fails (`1/4 < 5/8`); see `not_hlp_mLeftMaj_without_m_factor` and
  `README.md#formalization-notes`.
* In the proof display on lines 549–550, the factor `m` in `λ_k m y_k` is also omitted before
  reappearing on lines 552–554.
-/

public section

namespace Papers.arxiv_2207_08058

open Filter Finset MeasureTheory Set Topology

/-! ### Operator Cone Monotonicity and Abel Summation -/

section AbelAndOperatorOrder

variable {E F : Type*}

/-- An operator-valued map `Φ' : E → E →L[ℝ] F` is isotone on `C ⊆ E` in the positive-operator
cone order if `x ≤ y` in `C` implies `Φ' y - Φ' x` is a positive linear operator
(`∀ v ≥ 0, Φ' x v ≤ Φ' y v`). -/
def IsOperatorMonotoneOn [NormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F]
    (Φ' : E → E →L[ℝ] F) (C : Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → x ≤ y → IsPositiveLinearMap (Φ' y - Φ' x)

@[simp]
theorem isOperatorMonotoneOn_iff [NormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [PartialOrder F] [IsOrderedAddMonoid F]
    (Φ' : E → E →L[ℝ] F) (C : Set E) :
    IsOperatorMonotoneOn Φ' C ↔
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → x ≤ y → ∀ ⦃v : E⦄, 0 ≤ v → Φ' x v ≤ Φ' y v := by
  simp only [IsOperatorMonotoneOn, isPositiveLinearMap_iff, sub_apply, sub_nonneg]

/-- Operator telescoping identity on `Fin (N + 1)`:
`∑ j : Fin N, (f j.castSucc - f j.succ) = f 0 - f (Fin.last N)`. -/
private lemma fin_sum_sub_telescope [AddCommGroup F] {N : ℕ} (f : Fin (N + 1) → F) :
    ∑ j : Fin N, (f j.castSucc - f j.succ) = f 0 - f (Fin.last N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_succ]
    have hrest : ∑ i : Fin N, (f i.succ.castSucc - f i.succ.succ) =
        f (0 : Fin (N + 1)).succ - f (Fin.last (N + 1)) := by
      have hcast : ∀ i : Fin N, f i.succ.castSucc - f i.succ.succ =
          f i.castSucc.succ - f i.succ.succ := fun _ ↦ rfl
      simp_rw [hcast]
      simpa [Fin.succ_last] using ih (fun k ↦ f k.succ)
    rw [hrest]
    have h0 : (0 : Fin (N + 1)).castSucc = (0 : Fin (N + 2)) := rfl
    rw [h0]
    abel

/-- Operator Abel summation by parts on `Fin (N + 1)`:
`∑ k, T k (a k) = ∑ i : Fin N, (T i.castSucc - T i.succ) (∑ k ≤ i.castSucc, a k) +
T (Fin.last N) (∑ k, a k)`. -/
theorem abel_sum_clm [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (N : ℕ) (T : Fin (N + 1) → E →L[ℝ] F) (a : Fin (N + 1) → E) :
    ∑ k : Fin (N + 1), T k (a k) =
      (∑ i : Fin N, (T i.castSucc - T i.succ) (∑ k ∈ Finset.Iic i.castSucc, a k)) +
        T (Fin.last N) (∑ k : Fin (N + 1), a k) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    have hIic_succ : ∀ j : Fin N,
        Finset.Iic j.succ.castSucc =
          insert (0 : Fin (N + 2)) ((Finset.Iic j.castSucc).map (Fin.succEmb (N + 1))) := by
      intro j
      ext k
      simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_map, Fin.coe_succEmb]
      refine Fin.cases ?_ (fun r ↦ ?_) k
      · simp
      · simp only [Fin.succ_ne_zero, false_or]
        exact ⟨fun h ↦ ⟨r, Fin.succ_le_succ_iff.mp h, rfl⟩,
          fun ⟨s, hs, hsr⟩ ↦ Fin.succ_le_succ_iff.mpr (Fin.succ_inj.mp hsr ▸ hs)⟩
    have hIic0 : Finset.Iic (0 : Fin (N + 2)) = {0} := by
      ext k; simp
    have hzero_not_mem : ∀ s : Finset (Fin (N + 1)),
        (0 : Fin (N + 2)) ∉ s.map (Fin.succEmb (N + 1)) := by
      intro s hs
      rcases Finset.mem_map.mp hs with ⟨k, _, hk⟩
      exact Fin.succ_ne_zero k hk
    rw [Fin.sum_univ_succ, ih (fun k ↦ T k.succ) (fun k ↦ a k.succ)]
    rw [Fin.sum_univ_succ (f := fun i : Fin (N + 1) ↦
      (T i.castSucc - T i.succ) (∑ k ∈ Finset.Iic i.castSucc, a k))]
    have hcast0 : (0 : Fin (N + 1)).castSucc = (0 : Fin (N + 2)) := rfl
    rw [hcast0, hIic0, sum_singleton]
    have htail :
        ∑ j : Fin N, (T j.succ.castSucc - T j.succ.succ)
            (∑ k ∈ Finset.Iic j.succ.castSucc, a k) =
          (∑ j : Fin N, (T j.succ.castSucc - T j.succ.succ) (a 0)) +
            ∑ j : Fin N, (T j.succ.castSucc - T j.succ.succ)
              (∑ k ∈ Finset.Iic j.castSucc, a k.succ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [hIic_succ j, sum_insert (hzero_not_mem _), sum_map, map_add]
      rfl
    have htelescope :
        (∑ j : Fin N, (T j.succ.castSucc - T j.succ.succ) (a 0)) =
          T (0 : Fin (N + 1)).succ (a 0) - T (Fin.last (N + 1)) (a 0) := by
      have hterm : ∀ j : Fin N,
          (T j.succ.castSucc - T j.succ.succ) (a 0) =
            T j.castSucc.succ (a 0) - T j.succ.succ (a 0) := fun j ↦ rfl
      simp_rw [hterm]
      simpa [Fin.succ_last] using fin_sum_sub_telescope (fun k : Fin (N + 1) ↦ T k.succ (a 0))
    have hlast :
        T (Fin.last (N + 1)) (∑ k : Fin (N + 2), a k) =
          T (Fin.last (N + 1)) (a 0) + T (Fin.last (N + 1)) (∑ k : Fin (N + 1), a k.succ) := by
      rw [Fin.sum_univ_succ, map_add]
    rw [htail, htelescope, hlast]
    have hsucc_last : (Fin.last N).succ = Fin.last (N + 1) := Fin.succ_last N
    have h0sub : (T 0 - T (0 : Fin (N + 1)).succ) (a 0) =
        T 0 (a 0) - T (0 : Fin (N + 1)).succ (a 0) := rfl
    rw [h0sub, hsucc_last]
    have hcast_succ_eq : ∀ j : Fin N,
        (T j.succ.castSucc - T j.succ.succ) (∑ k ∈ Finset.Iic j.castSucc, a k.succ) =
          (T j.castSucc.succ - T j.succ.succ) (∑ k ∈ Finset.Iic j.castSucc, a k.succ) :=
      fun _ ↦ rfl
    simp_rw [hcast_succ_eq]
    abel

end AbelAndOperatorOrder

/-! ### Main Hardy–Littlewood–Pólya Theorem (`\ref{thmHLPgen}`) -/

section MainHLP

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E]
  [IsOrderedAddMonoid E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [PartialOrder F]
  [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [OrderClosedTopology F]

private lemma hlp_abel_lower_bound {C : Set E} {m : ℝ} {ω : ℝ → F} {Φ : E → F}
    {Φ' : E → E →L[ℝ] F} {N : ℕ} {w : Fin (N + 1) → ℝ} {x y : Fin (N + 1) → E}
    (hΦ : OmegaMStarConvexOn C m ω Φ)
    (hxC : ∀ k, x k ∈ C) (hyC : ∀ k, y k ∈ C)
    (hdiff : ∀ k, HasGateauxDerivAt Φ (Φ' (x k)) (x k))
    (hiso' : IsOperatorMonotoneOn Φ' C)
    (hwm : WeakMLeftMaj m w x y) :
    (∑ k : Fin (N + 1), w k • Φ (x k)) +
        m • (∑ k : Fin (N + 1), w k • ω ‖x k - y k‖) +
        Φ' (x (Fin.last N)) (∑ k : Fin (N + 1), ((w k * m) • y k - w k • x k)) ≤
      m • ∑ k : Fin (N + 1), w k • Φ (y k) := by
  rw [weakMLeftMaj_iff] at hwm
  rcases hwm with ⟨hw, hanti, hpref⟩
  have hw_pos : ∀ k, 0 < w k := ((isProbWeight_iff w).mp hw).1
  have hterm : ∀ k : Fin (N + 1),
      w k • Φ (x k) + Φ' (x k) ((w k * m) • y k - w k • x k) +
        (w k * m) • ω ‖x k - y k‖ ≤ (w k * m) • Φ (y k) := fun k ↦ by
    have hgrad := hΦ.gateauxDeriv_le_sub (hxC k) (hyC k) (hdiff k)
    have hmul := smul_le_smul_of_nonneg_left hgrad (hw_pos k).le
    rw [smul_add, smul_add, smul_smul, smul_smul] at hmul
    have hlin : w k • Φ' (x k) (m • y k - x k) = Φ' (x k) ((w k * m) • y k - w k • x k) := by
      rw [← map_smul, smul_sub, smul_smul]
    rwa [hlin] at hmul
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun k _ ↦ hterm k)
  rw [sum_add_distrib, sum_add_distrib] at hsum
  have hLHS_m : ∑ k : Fin (N + 1), (w k * m) • Φ (y k) =
      m • ∑ k : Fin (N + 1), w k • Φ (y k) := by
    rw [Finset.smul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm, smul_smul]
  have hω_m : ∑ k : Fin (N + 1), (w k * m) • ω ‖x k - y k‖ =
      m • ∑ k : Fin (N + 1), w k • ω ‖x k - y k‖ := by
    rw [Finset.smul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm, smul_smul]
  rw [hLHS_m, hω_m] at hsum
  have habel := abel_sum_clm N (fun k ↦ Φ' (x k)) (fun k ↦ (w k * m) • y k - w k • x k)
  have hmid_nn :
      (0 : F) ≤ ∑ i : Fin N,
        (Φ' (x i.castSucc) - Φ' (x i.succ))
          (∑ k ∈ Finset.Iic i.castSucc, ((w k * m) • y k - w k • x k)) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hx_le : x i.succ ≤ x i.castSucc := hanti (Fin.castSucc_le_succ i)
    have hpos : IsPositiveLinearMap (Φ' (x i.castSucc) - Φ' (x i.succ)) :=
      hiso' (hxC i.succ) (hxC i.castSucc) hx_le
    have hv_nn : 0 ≤ ∑ k ∈ Finset.Iic i.castSucc, ((w k * m) • y k - w k • x k) := by
      rw [sum_sub_distrib, sub_nonneg]
      exact hpref i.castSucc
    exact hpos hv_nn
  have hderiv_le :
      Φ' (x (Fin.last N)) (∑ k : Fin (N + 1), ((w k * m) • y k - w k • x k)) ≤
        ∑ k : Fin (N + 1), Φ' (x k) ((w k * m) • y k - w k • x k) := by
    rw [habel]
    exact le_add_of_nonneg_left hmid_nn
  have hcomb :
      (∑ k : Fin (N + 1), w k • Φ (x k)) +
        Φ' (x (Fin.last N)) (∑ k : Fin (N + 1), ((w k * m) • y k - w k • x k)) +
        m • (∑ k : Fin (N + 1), w k • ω ‖x k - y k‖) ≤
      m • ∑ k : Fin (N + 1), w k • Φ (y k) := by
    refine le_trans ?_ hsum
    exact add_le_add_left (add_le_add_right hderiv_le _) _
  exact (by abel :
    (∑ k : Fin (N + 1), w k • Φ (x k)) +
      m • (∑ k : Fin (N + 1), w k • ω ‖x k - y k‖) +
      Φ' (x (Fin.last N)) (∑ k : Fin (N + 1), ((w k * m) • y k - w k • x k)) =
    (∑ k : Fin (N + 1), w k • Φ (x k)) +
      Φ' (x (Fin.last N)) (∑ k : Fin (N + 1), ((w k * m) • y k - w k • x k)) +
      m • (∑ k : Fin (N + 1), w k • ω ‖x k - y k‖)).trans_le hcomb

/-- Hardy–Littlewood–Pólya majorization inequality for `ω`-`m`-star-convex functions under strong
`mL↓`-majorization: if `Φ : E → F` is `ω`-`m`-star-convex on `C`, Gâteaux differentiable at each
`x k ∈ C` with isotone differential `Φ'` on `C`, and `MLeftMaj m w x y` holds with
`x k, y k ∈ C`, then
`∑ k, w k • Φ (x k) + m • ∑ k, w k • ω ‖x k - y k‖ ≤ m • ∑ k, w k • Φ (y k)`. -/
theorem hlp_mLeftMaj {C : Set E} {m : ℝ} {ω : ℝ → F} {Φ : E → F} {Φ' : E → E →L[ℝ] F}
    {N : ℕ} {w : Fin (N + 1) → ℝ} {x y : Fin (N + 1) → E}
    (hΦ : OmegaMStarConvexOn C m ω Φ)
    (hxC : ∀ k, x k ∈ C) (hyC : ∀ k, y k ∈ C)
    (hdiff : ∀ k, HasGateauxDerivAt Φ (Φ' (x k)) (x k))
    (hiso' : IsOperatorMonotoneOn Φ' C)
    (hmaj : MLeftMaj m w x y) :
    (∑ k : Fin (N + 1), w k • Φ (x k)) +
        m • (∑ k : Fin (N + 1), w k • ω ‖x k - y k‖) ≤
      m • ∑ k : Fin (N + 1), w k • Φ (y k) := by
  rw [mLeftMaj_iff] at hmaj
  have hlb := hlp_abel_lower_bound hΦ hxC hyC hdiff hiso' hmaj.1
  have hzero : ∑ k : Fin (N + 1), ((w k * m) • y k - w k • x k) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    exact hmaj.2.symm
  rw [hzero, map_zero, add_zero] at hlb
  exact hlb

/-- Hardy–Littlewood–Pólya majorization inequality for `ω`-`m`-star-convex functions under weak
`wmL↓`-majorization when `C` is open and `Φ` is isotone (`MonotoneOn Φ C`):
`∑ k, w k • Φ (x k) + m • ∑ k, w k • ω ‖x k - y k‖ ≤ m • ∑ k, w k • Φ (y k)`. -/
theorem hlp_weakMLeftMaj [PosSMulMono ℝ E]
    {C : Set E} {m : ℝ} {ω : ℝ → F} {Φ : E → F} {Φ' : E → E →L[ℝ] F}
    {N : ℕ} {w : Fin (N + 1) → ℝ} {x y : Fin (N + 1) → E}
    (hC_open : IsOpen C)
    (hΦ : OmegaMStarConvexOn C m ω Φ)
    (hmono : MonotoneOn Φ C)
    (hxC : ∀ k, x k ∈ C) (hyC : ∀ k, y k ∈ C)
    (hdiff : ∀ k, HasGateauxDerivAt Φ (Φ' (x k)) (x k))
    (hiso' : IsOperatorMonotoneOn Φ' C)
    (hwm : WeakMLeftMaj m w x y) :
    (∑ k : Fin (N + 1), w k • Φ (x k)) +
        m • (∑ k : Fin (N + 1), w k • ω ‖x k - y k‖) ≤
      m • ∑ k : Fin (N + 1), w k • Φ (y k) := by
  have hlb := hlp_abel_lower_bound hΦ hxC hyC hdiff hiso' hwm
  have hpos_last : IsPositiveLinearMap (Φ' (x (Fin.last N))) := by
    have hgd := hdiff (Fin.last N)
    have hpos := hmono.isPositiveLinearMap_gateauxDeriv
      (by rw [hC_open.interior_eq]; exact hxC (Fin.last N)) hgd.gateauxDifferentiableAt
    rwa [hgd.gateauxDeriv] at hpos
  have htot_nn : 0 ≤ ∑ k : Fin (N + 1), ((w k * m) • y k - w k • x k) := by
    rw [sum_sub_distrib, sub_nonneg]
    have hIic_top : Finset.Iic (Fin.last N) = Finset.univ := by
      ext k; simp [Fin.le_last]
    simpa [hIic_top] using ((weakMLeftMaj_iff m w x y).mp hwm).2.2 (Fin.last N)
  have hlast_nn : 0 ≤ Φ' (x (Fin.last N)) (∑ k : Fin (N + 1), ((w k * m) • y k - w k • x k)) :=
    hpos_last htot_nn
  exact le_trans (le_add_of_nonneg_right hlast_nn) hlb

/-- Bochner-integral formulation of the strong Hardy–Littlewood–Pólya inequality over discrete
Borel probability measures `discreteProbMeasure w x` and `discreteProbMeasure w y`. -/
theorem hlp_mLeftMaj_integral [MeasurableSpace E] [MeasurableSingletonClass E] [CompleteSpace F]
    {C : Set E} {m : ℝ} {ω : ℝ → F} {Φ : E → F} {Φ' : E → E →L[ℝ] F}
    {N : ℕ} {w : Fin (N + 1) → ℝ} {x y : Fin (N + 1) → E}
    (hΦ : OmegaMStarConvexOn C m ω Φ)
    (hxC : ∀ k, x k ∈ C) (hyC : ∀ k, y k ∈ C)
    (hdiff : ∀ k, HasGateauxDerivAt Φ (Φ' (x k)) (x k))
    (hiso' : IsOperatorMonotoneOn Φ' C)
    (hmaj : MLeftMaj m w x y) :
    (∫ z, Φ z ∂discreteProbMeasure w x) +
        m • (∑ k : Fin (N + 1), w k • ω ‖x k - y k‖) ≤
      m • (∫ z, Φ z ∂discreteProbMeasure w y) := by
  have hw : IsProbWeight w := ((weakMLeftMaj_iff m w x y).mp ((mLeftMaj_iff m w x y).mp hmaj).1).1
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ (((isProbWeight_iff w).mp hw).1 k).le
  rw [integral_discreteProbMeasure hw_nn x Φ, integral_discreteProbMeasure hw_nn y Φ]
  exact hlp_mLeftMaj hΦ hxC hyC hdiff hiso' hmaj

/-- Bochner-integral formulation of the weak Hardy–Littlewood–Pólya inequality over discrete
Borel probability measures when `C` is open and `Φ` is isotone on `C`. -/
theorem hlp_weakMLeftMaj_integral [PosSMulMono ℝ E] [MeasurableSpace E] [MeasurableSingletonClass E]
    [CompleteSpace F]
    {C : Set E} {m : ℝ} {ω : ℝ → F} {Φ : E → F} {Φ' : E → E →L[ℝ] F}
    {N : ℕ} {w : Fin (N + 1) → ℝ} {x y : Fin (N + 1) → E}
    (hC_open : IsOpen C)
    (hΦ : OmegaMStarConvexOn C m ω Φ)
    (hmono : MonotoneOn Φ C)
    (hxC : ∀ k, x k ∈ C) (hyC : ∀ k, y k ∈ C)
    (hdiff : ∀ k, HasGateauxDerivAt Φ (Φ' (x k)) (x k))
    (hiso' : IsOperatorMonotoneOn Φ' C)
    (hwm : WeakMLeftMaj m w x y) :
    (∫ z, Φ z ∂discreteProbMeasure w x) +
        m • (∑ k : Fin (N + 1), w k • ω ‖x k - y k‖) ≤
      m • (∫ z, Φ z ∂discreteProbMeasure w y) := by
  have hw : IsProbWeight w := ((weakMLeftMaj_iff m w x y).mp hwm).1
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ (((isProbWeight_iff w).mp hw).1 k).le
  rw [integral_discreteProbMeasure hw_nn x Φ, integral_discreteProbMeasure hw_nn y Φ]
  exact hlp_weakMLeftMaj hC_open hΦ hmono hxC hyC hdiff hiso' hwm

end MainHLP

/-! ### Classical Scalar Specialization, Erratum Counterexample, and Joint Witness -/

section ScalarAndWitnesses

private lemma hasDerivAt_real_line {f : ℝ → ℝ} {a f' v : ℝ} (h : HasDerivAt f f' a) :
    HasDerivAt (fun t : ℝ ↦ f (a + t * v)) (f' * v) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ a + t * v) v 0 := by
    have hmul : HasDerivAt (fun t : ℝ ↦ t * v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const v
    simpa using hmul.const_add a
  have h' : HasDerivAt f f' (a + (0 : ℝ) * v) := by simpa using h
  exact h'.comp (0 : ℝ) hlin

/-- Right-derivative subgradient inequality for a 1D convex function at any interior point `u`. -/
private lemma convexOn_real_rightDeriv_subgrad {C : Set ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ C f) {u v : ℝ} (hu : u ∈ interior C) (hv : v ∈ C) :
    f u + derivWithin f (Ioi u) u * (v - u) ≤ f v := by
  rcases lt_trichotomy u v with huv | rfl | hvu
  · have hle := hf.rightDeriv_le_slope_of_mem_interior hu hv huv
    rw [slope_def_field] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (sub_pos.mpr huv).le
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr huv.ne')] at hmul
    linarith
  · simp
  · have h1 := hf.slope_le_leftDeriv_of_mem_interior hv hu hvu
    have h2 := hf.leftDeriv_le_rightDeriv_of_mem_interior hu
    have hle : slope f v u ≤ derivWithin f (Ioi u) u := h1.trans h2
    rw [slope_def_field] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (sub_pos.mpr hvu).le
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hvu.ne')] at hmul
    linarith

/-- Right derivative of a nondecreasing 1D convex function is nonnegative on `interior C`. -/
private lemma convexOn_real_rightDeriv_nonneg {C : Set ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ C f) (hmono : MonotoneOn f C) {u : ℝ} (hu : u ∈ interior C) :
    0 ≤ derivWithin f (Ioi u) u := by
  rw [hf.rightDeriv_eq_sInf_slope_of_mem_interior hu]
  have hu' := hu
  rw [mem_interior_iff_mem_nhds, mem_nhds_iff_exists_Ioo_subset] at hu'
  obtain ⟨a, b, huab, habC⟩ := hu'
  refine le_csInf ?_ ?_
  · obtain ⟨z, huz, hzb⟩ := exists_between huab.2
    exact ⟨slope f u z, ⟨z, ⟨habC ⟨huab.1.trans huz, hzb⟩, huz⟩, rfl⟩⟩
  · rintro _ ⟨y, ⟨hyC, huy⟩, rfl⟩
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hmono (interior_subset hu) hyC huy.le))
      (sub_pos.mpr huy).le

/-- Interior Abel-summation lower bound for a 1D convex function under `WeakMLeftMaj 1`. -/
private lemma hlp_real_interior_abel_bound {C : Set ℝ} {f : ℝ → ℝ}
    {N : ℕ} {w : Fin (N + 1) → ℝ} {x y : Fin (N + 1) → ℝ}
    (hf : ConvexOn ℝ C f)
    (hxInt : ∀ k, x k ∈ interior C) (hyC : ∀ k, y k ∈ C)
    (hwm : WeakMLeftMaj 1 w x y) :
    (∑ k : Fin (N + 1), w k * f (x k)) +
        derivWithin f (Ioi (x (Fin.last N))) (x (Fin.last N)) *
          (∑ k : Fin (N + 1), (w k * y k - w k * x k)) ≤
      ∑ k : Fin (N + 1), w k * f (y k) := by
  rw [weakMLeftMaj_iff] at hwm
  rcases hwm with ⟨hw, hanti, hpref⟩
  have hw_pos : ∀ k, 0 < w k := ((isProbWeight_iff w).mp hw).1
  let d : ℝ → ℝ := fun u ↦ derivWithin f (Ioi u) u
  have hd_mono : MonotoneOn d (interior C) := hf.monotoneOn_rightDeriv
  have hterm : ∀ k : Fin (N + 1),
      w k * f (x k) + d (x k) * (w k * y k - w k * x k) ≤ w k * f (y k) := fun k ↦ by
    have hsub := convexOn_real_rightDeriv_subgrad hf (hxInt k) (hyC k)
    have hmul := mul_le_mul_of_nonneg_left hsub (hw_pos k).le
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun k _ ↦ hterm k)
  rw [sum_add_distrib] at hsum
  let T : Fin (N + 1) → ℝ →L[ℝ] ℝ := fun k ↦ (d (x k)) • ContinuousLinearMap.id ℝ ℝ
  have habel := abel_sum_clm N T (fun k ↦ w k * y k - w k * x k)
  simp only [T, smul_apply, ContinuousLinearMap.id_apply, sub_apply, smul_eq_mul] at habel
  have hmid_nn :
      (0 : ℝ) ≤ ∑ i : Fin N,
        (d (x i.castSucc) - d (x i.succ)) *
          (∑ k ∈ Finset.Iic i.castSucc, (w k * y k - w k * x k)) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hx_le : x i.succ ≤ x i.castSucc := hanti (Fin.castSucc_le_succ i)
    have hd_nn : 0 ≤ d (x i.castSucc) - d (x i.succ) :=
      sub_nonneg.mpr (hd_mono (hxInt i.succ) (hxInt i.castSucc) hx_le)
    have hv_nn : 0 ≤ ∑ k ∈ Finset.Iic i.castSucc, (w k * y k - w k * x k) := by
      rw [sum_sub_distrib, sub_nonneg]
      simpa [smul_eq_mul, mul_one] using hpref i.castSucc
    exact mul_nonneg hd_nn hv_nn
  have hderiv_le :
      d (x (Fin.last N)) * (∑ k : Fin (N + 1), (w k * y k - w k * x k)) ≤
        ∑ k : Fin (N + 1), d (x k) * (w k * y k - w k * x k) := by
    rw [habel]
    have hsub_eq :
        ∑ i : Fin N,
            (d (x i.castSucc) * ∑ k ∈ Finset.Iic i.castSucc, (w k * y k - w k * x k) -
              d (x i.succ) * ∑ k ∈ Finset.Iic i.castSucc, (w k * y k - w k * x k)) =
          ∑ i : Fin N,
            (d (x i.castSucc) - d (x i.succ)) *
              (∑ k ∈ Finset.Iic i.castSucc, (w k * y k - w k * x k)) :=
      Finset.sum_congr rfl fun i _ ↦ (sub_mul _ _ _).symm
    rw [hsub_eq]
    exact le_add_of_nonneg_left hmid_nn
  linarith

/-- Interior perturbation of `WeakMLeftMaj 1` toward an interior point `z` preserves
`WeakMLeftMaj 1` and `MLeftMaj 1`. -/
private lemma weakMLeftMaj_one_convex_combo {N : ℕ} {w : Fin (N + 1) → ℝ}
    {x y : Fin (N + 1) → ℝ} (hwm : WeakMLeftMaj 1 w x y) (z : ℝ)
    {t : ℝ} (ht1 : t ≤ 1) :
    WeakMLeftMaj 1 w (fun k ↦ (1 - t) * x k + t * z) (fun k ↦ (1 - t) * y k + t * z) := by
  rw [weakMLeftMaj_iff] at hwm ⊢
  rcases hwm with ⟨hw, hanti, hpref⟩
  refine ⟨hw, fun i j hij ↦ ?_, fun n ↦ ?_⟩
  · have hle : x j ≤ x i := hanti hij
    have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    nlinarith
  · simp only [smul_eq_mul, mul_one] at hpref ⊢
    have hL : ∑ k ∈ Finset.Iic n, w k * ((1 - t) * x k + t * z) =
        (1 - t) * (∑ k ∈ Finset.Iic n, w k * x k) + t * z * (∑ k ∈ Finset.Iic n, w k) := by
      have hrew : ∀ k, w k * ((1 - t) * x k + t * z) = (1 - t) * (w k * x k) + t * z * w k :=
        fun k ↦ by ring
      simp_rw [hrew, sum_add_distrib, ← mul_sum]
    have hR : ∑ k ∈ Finset.Iic n, w k * ((1 - t) * y k + t * z) =
        (1 - t) * (∑ k ∈ Finset.Iic n, w k * y k) + t * z * (∑ k ∈ Finset.Iic n, w k) := by
      have hrew : ∀ k, w k * ((1 - t) * y k + t * z) = (1 - t) * (w k * y k) + t * z * w k :=
        fun k ↦ by ring
      simp_rw [hrew, sum_add_distrib, ← mul_sum]
    rw [hL, hR]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (hpref n) (sub_nonneg.mpr ht1)) _

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Classical weighted Hardy–Littlewood–Pólya inequality `\eqref{HLP}` for continuous real convex
functions on any convex set `C : Set ℝ` (including compact intervals `[a, b]`) under strong
majorization (`m = 1`, `ω = 0`): `∑ k, w k * f (x k) ≤ ∑ k, w k * f (y k)`. -/
theorem hlp_classical_real {C : Set ℝ} {f : ℝ → ℝ}
    {N : ℕ} {w : Fin (N + 1) → ℝ} {x y : Fin (N + 1) → ℝ}
    (hf : ConvexOn ℝ C f) (hcont : ContinuousOn f C)
    (hxC : ∀ k, x k ∈ C) (hyC : ∀ k, y k ∈ C)
    (hmaj : MLeftMaj 1 w x y) :
    ∑ k : Fin (N + 1), w k * f (x k) ≤ ∑ k : Fin (N + 1), w k * f (y k) := by
  have hwm := ((mLeftMaj_iff 1 w x y).mp hmaj).1
  have htot : ∑ k : Fin (N + 1), w k * x k = ∑ k : Fin (N + 1), w k * y k := by
    simpa [smul_eq_mul, mul_one] using ((mLeftMaj_iff 1 w x y).mp hmaj).2
  have hw := (isProbWeight_iff w).mp ((weakMLeftMaj_iff 1 w x y).mp hwm).1
  have hanti := ((weakMLeftMaj_iff 1 w x y).mp hwm).2.1
  by_cases hconst : x (Fin.last N) = x 0
  · have hx_eq : ∀ k : Fin (N + 1), x k = x 0 := fun k ↦
      le_antisymm (hanti (Fin.zero_le k)) (hconst ▸ hanti (Fin.le_last k))
    have hsum_y : ∑ k : Fin (N + 1), w k * y k = x 0 := by
      rw [← htot]
      calc ∑ k : Fin (N + 1), w k * x k = ∑ k : Fin (N + 1), w k * x 0 :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hx_eq k]
        _ = (∑ k : Fin (N + 1), w k) * x 0 := (sum_mul _ _ _).symm
        _ = x 0 := by rw [hw.2, one_mul]
    have hjensen := hf.map_sum_le (t := Finset.univ) (w := w) (p := y)
      (fun k _ ↦ (hw.1 k).le) hw.2 (fun k _ ↦ hyC k)
    simp only [smul_eq_mul] at hjensen
    rw [hsum_y] at hjensen
    calc ∑ k : Fin (N + 1), w k * f (x k)
        = ∑ k : Fin (N + 1), w k * f (x 0) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hx_eq k]
      _ = (∑ k : Fin (N + 1), w k) * f (x 0) := (sum_mul _ _ _).symm
      _ = f (x 0) := by rw [hw.2, one_mul]
      _ ≤ ∑ k : Fin (N + 1), w k * f (y k) := hjensen
  · have hlt : x (Fin.last N) < x 0 :=
      lt_of_le_of_ne (hanti (Fin.zero_le (Fin.last N))) hconst
    let z : ℝ := (x (Fin.last N) + x 0) / 2
    have hz_mem_Ioo : z ∈ Ioo (x (Fin.last N)) (x 0) :=
      ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
    have hIoo_sub : Ioo (x (Fin.last N)) (x 0) ⊆ C :=
      Ioo_subset_Icc_self.trans (hf.1.ordConnected.out (hxC (Fin.last N)) (hxC 0))
    have hz_int : z ∈ interior C :=
      interior_maximal hIoo_sub isOpen_Ioo hz_mem_Ioo
    let tSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    have ht_pos : ∀ n : ℕ, 0 < tSeq n := fun n ↦ by positivity
    have ht_lt1 : ∀ n : ℕ, tSeq n < 1 := fun n ↦ by
      dsimp [tSeq]
      rw [div_lt_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have ht_tend : Tendsto tSeq atTop (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hcomp := tendsto_inv_atTop_zero.comp h1
      refine hcomp.congr fun n ↦ ?_
      simp [tSeq, one_div]
    let xSeq : ℕ → Fin (N + 1) → ℝ := fun n k ↦ (1 - tSeq n) * x k + tSeq n * z
    let ySeq : ℕ → Fin (N + 1) → ℝ := fun n k ↦ (1 - tSeq n) * y k + tSeq n * z
    have hxSeq_int : ∀ n k, xSeq n k ∈ interior C := fun n k ↦ by
      have hpt : xSeq n k = x k + tSeq n • (z - x k) := by dsimp [xSeq]; ring
      rw [hpt]
      exact hf.1.add_smul_sub_mem_interior (hxC k) hz_int ⟨ht_pos n, (ht_lt1 n).le⟩
    have hySeq_C : ∀ n k, ySeq n k ∈ C := fun n k ↦ by
      have hpt : ySeq n k = y k + tSeq n • (z - y k) := by dsimp [ySeq]; ring
      rw [hpt]
      exact interior_subset (hf.1.add_smul_sub_mem_interior (hyC k) hz_int
        ⟨ht_pos n, (ht_lt1 n).le⟩)
    have hstep : ∀ n : ℕ,
        ∑ k : Fin (N + 1), w k * f (xSeq n k) ≤ ∑ k : Fin (N + 1), w k * f (ySeq n k) := fun n ↦ by
      have hwm_n := weakMLeftMaj_one_convex_combo hwm z (ht_lt1 n).le
      have hlb := hlp_real_interior_abel_bound hf (hxSeq_int n) (hySeq_C n) hwm_n
      have hzero : ∑ k : Fin (N + 1), (w k * ySeq n k - w k * xSeq n k) = 0 := by
        have hrew : ∀ k, w k * ySeq n k - w k * xSeq n k = (1 - tSeq n) * (w k * y k - w k * x k) :=
          fun k ↦ by dsimp [xSeq, ySeq]; ring
        simp_rw [hrew, ← mul_sum, sum_sub_distrib, htot, sub_self, mul_zero]
      rwa [hzero, mul_zero, add_zero] at hlb
    have htend_x : Tendsto (fun n ↦ ∑ k : Fin (N + 1), w k * f (xSeq n k)) atTop
        (𝓝 (∑ k : Fin (N + 1), w k * f (x k))) := by
      refine tendsto_finset_sum_real Finset.univ fun k _ ↦ ?_
      have harg : Tendsto (fun n ↦ xSeq n k) atTop (𝓝[C] (x k)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦ interior_subset (hxSeq_int n k)⟩
        have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_tend).mul_const (x k) |>.add
          (ht_tend.mul_const z)
        simpa [xSeq] using h1
      exact (hcont (x k) (hxC k)).tendsto.comp harg |>.const_mul (w k)
    have htend_y : Tendsto (fun n ↦ ∑ k : Fin (N + 1), w k * f (ySeq n k)) atTop
        (𝓝 (∑ k : Fin (N + 1), w k * f (y k))) := by
      refine tendsto_finset_sum_real Finset.univ fun k _ ↦ ?_
      have harg : Tendsto (fun n ↦ ySeq n k) atTop (𝓝[C] (y k)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦ hySeq_C n k⟩
        have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_tend).mul_const (y k) |>.add
          (ht_tend.mul_const z)
        simpa [ySeq] using h1
      exact (hcont (y k) (hyC k)).tendsto.comp harg |>.const_mul (w k)
    exact le_of_tendsto_of_tendsto htend_x htend_y (Eventually.of_forall hstep)

/-- Classical weighted Hardy–Littlewood–Pólya inequality `\eqref{HLP}` for continuous nondecreasing
real convex functions on any convex set `C : Set ℝ` (including compact intervals `[a, b]`) under
weak majorization (`m = 1`, `ω = 0`): `∑ k, w k * f (x k) ≤ ∑ k, w k * f (y k)`. -/
theorem hlp_weak_classical_real {C : Set ℝ} {f : ℝ → ℝ}
    {N : ℕ} {w : Fin (N + 1) → ℝ} {x y : Fin (N + 1) → ℝ}
    (hf : ConvexOn ℝ C f) (hcont : ContinuousOn f C) (hmono : MonotoneOn f C)
    (hxC : ∀ k, x k ∈ C) (hyC : ∀ k, y k ∈ C)
    (hwm : WeakMLeftMaj 1 w x y) :
    ∑ k : Fin (N + 1), w k * f (x k) ≤ ∑ k : Fin (N + 1), w k * f (y k) := by
  have hw := (isProbWeight_iff w).mp ((weakMLeftMaj_iff 1 w x y).mp hwm).1
  have hanti := ((weakMLeftMaj_iff 1 w x y).mp hwm).2.1
  have htot_le : ∑ k : Fin (N + 1), w k * x k ≤ ∑ k : Fin (N + 1), w k * y k := by
    have hIic_top : Finset.Iic (Fin.last N) = Finset.univ := by ext k; simp [Fin.le_last]
    simpa [hIic_top, smul_eq_mul, mul_one] using
      ((weakMLeftMaj_iff 1 w x y).mp hwm).2.2 (Fin.last N)
  by_cases hconst : x (Fin.last N) = x 0
  · have hx_eq : ∀ k : Fin (N + 1), x k = x 0 := fun k ↦
      le_antisymm (hanti (Fin.zero_le k)) (hconst ▸ hanti (Fin.le_last k))
    have hx_le_sumy : x 0 ≤ ∑ k : Fin (N + 1), w k * y k := by
      have hsum_x : ∑ k : Fin (N + 1), w k * x k = x 0 := by
        calc ∑ k : Fin (N + 1), w k * x k = ∑ k : Fin (N + 1), w k * x 0 :=
              Finset.sum_congr rfl fun k _ ↦ by rw [hx_eq k]
          _ = (∑ k : Fin (N + 1), w k) * x 0 := (sum_mul _ _ _).symm
          _ = x 0 := by rw [hw.2, one_mul]
      linarith
    have hsumy_C : ∑ k : Fin (N + 1), w k * y k ∈ C := by
      simpa [smul_eq_mul] using hf.1.sum_mem (t := Finset.univ) (w := w) (z := y)
        (fun k _ ↦ (hw.1 k).le) hw.2 (fun k _ ↦ hyC k)
    have hjensen := hf.map_sum_le (t := Finset.univ) (w := w) (p := y)
      (fun k _ ↦ (hw.1 k).le) hw.2 (fun k _ ↦ hyC k)
    simp only [smul_eq_mul] at hjensen
    calc ∑ k : Fin (N + 1), w k * f (x k)
        = ∑ k : Fin (N + 1), w k * f (x 0) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hx_eq k]
      _ = (∑ k : Fin (N + 1), w k) * f (x 0) := (sum_mul _ _ _).symm
      _ = f (x 0) := by rw [hw.2, one_mul]
      _ ≤ f (∑ k : Fin (N + 1), w k * y k) := hmono (hxC 0) hsumy_C hx_le_sumy
      _ ≤ ∑ k : Fin (N + 1), w k * f (y k) := hjensen
  · have hlt : x (Fin.last N) < x 0 :=
      lt_of_le_of_ne (hanti (Fin.zero_le (Fin.last N))) hconst
    let z : ℝ := (x (Fin.last N) + x 0) / 2
    have hz_mem_Ioo : z ∈ Ioo (x (Fin.last N)) (x 0) :=
      ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
    have hIoo_sub : Ioo (x (Fin.last N)) (x 0) ⊆ C :=
      Ioo_subset_Icc_self.trans (hf.1.ordConnected.out (hxC (Fin.last N)) (hxC 0))
    have hz_int : z ∈ interior C :=
      interior_maximal hIoo_sub isOpen_Ioo hz_mem_Ioo
    let tSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    have ht_pos : ∀ n : ℕ, 0 < tSeq n := fun n ↦ by positivity
    have ht_lt1 : ∀ n : ℕ, tSeq n < 1 := fun n ↦ by
      dsimp [tSeq]
      rw [div_lt_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have ht_tend : Tendsto tSeq atTop (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hcomp := tendsto_inv_atTop_zero.comp h1
      refine hcomp.congr fun n ↦ ?_
      simp [tSeq, one_div]
    let xSeq : ℕ → Fin (N + 1) → ℝ := fun n k ↦ (1 - tSeq n) * x k + tSeq n * z
    let ySeq : ℕ → Fin (N + 1) → ℝ := fun n k ↦ (1 - tSeq n) * y k + tSeq n * z
    have hxSeq_int : ∀ n k, xSeq n k ∈ interior C := fun n k ↦ by
      have hpt : xSeq n k = x k + tSeq n • (z - x k) := by dsimp [xSeq]; ring
      rw [hpt]
      exact hf.1.add_smul_sub_mem_interior (hxC k) hz_int ⟨ht_pos n, (ht_lt1 n).le⟩
    have hySeq_C : ∀ n k, ySeq n k ∈ C := fun n k ↦ by
      have hpt : ySeq n k = y k + tSeq n • (z - y k) := by dsimp [ySeq]; ring
      rw [hpt]
      exact interior_subset (hf.1.add_smul_sub_mem_interior (hyC k) hz_int
        ⟨ht_pos n, (ht_lt1 n).le⟩)
    have hstep : ∀ n : ℕ,
        ∑ k : Fin (N + 1), w k * f (xSeq n k) ≤ ∑ k : Fin (N + 1), w k * f (ySeq n k) := fun n ↦ by
      have hwm_n := weakMLeftMaj_one_convex_combo hwm z (ht_lt1 n).le
      have hlb := hlp_real_interior_abel_bound hf (hxSeq_int n) (hySeq_C n) hwm_n
      have hd_nn : 0 ≤ derivWithin f (Ioi (xSeq n (Fin.last N))) (xSeq n (Fin.last N)) :=
        convexOn_real_rightDeriv_nonneg hf hmono (hxSeq_int n (Fin.last N))
      have htot_nn : 0 ≤ ∑ k : Fin (N + 1), (w k * ySeq n k - w k * xSeq n k) := by
        have hrew : ∀ k, w k * ySeq n k - w k * xSeq n k = (1 - tSeq n) * (w k * y k - w k * x k) :=
          fun k ↦ by dsimp [xSeq, ySeq]; ring
        simp_rw [hrew, ← mul_sum, sum_sub_distrib]
        exact mul_nonneg (sub_nonneg.mpr (ht_lt1 n).le) (sub_nonneg.mpr htot_le)
      have hprod_nn := mul_nonneg hd_nn htot_nn
      linarith
    have htend_x : Tendsto (fun n ↦ ∑ k : Fin (N + 1), w k * f (xSeq n k)) atTop
        (𝓝 (∑ k : Fin (N + 1), w k * f (x k))) := by
      refine tendsto_finset_sum_real Finset.univ fun k _ ↦ ?_
      have harg : Tendsto (fun n ↦ xSeq n k) atTop (𝓝[C] (x k)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦ interior_subset (hxSeq_int n k)⟩
        have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_tend).mul_const (x k) |>.add
          (ht_tend.mul_const z)
        simpa [xSeq] using h1
      exact (hcont (x k) (hxC k)).tendsto.comp harg |>.const_mul (w k)
    have htend_y : Tendsto (fun n ↦ ∑ k : Fin (N + 1), w k * f (ySeq n k)) atTop
        (𝓝 (∑ k : Fin (N + 1), w k * f (y k))) := by
      refine tendsto_finset_sum_real Finset.univ fun k _ ↦ ?_
      have harg : Tendsto (fun n ↦ ySeq n k) atTop (𝓝[C] (y k)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦ hySeq_C n k⟩
        have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_tend).mul_const (y k) |>.add
          (ht_tend.mul_const z)
        simpa [ySeq] using h1
      exact (hcont (y k) (hyC k)).tendsto.comp harg |>.const_mul (w k)
    exact le_of_tendsto_of_tendsto htend_x htend_y (Eventually.of_forall hstep)

private lemma sq_omegaMStarConvexOn {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    OmegaMStarConvexOn (Set.univ : Set ℝ) m (fun r : ℝ ↦ r ^ 2) (fun x : ℝ ↦ x ^ 2) := by
  rw [omegaMStarConvexOn_iff]
  refine ⟨(mStarClosed_iff (C := Set.univ) (m := m)).mpr (fun _ _ _ _ _ _ _ ↦ trivial),
    fun x _ y _ t ht0 ht1 ↦ ?_⟩
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hid :
      (1 - t) * x ^ 2 + t * m * y ^ 2 - t * (1 - t) * m * (x - y) ^ 2 -
          ((1 - t) * x + t * m * y) ^ 2 =
        t * (1 - m) * ((1 - t) * x ^ 2 + t * m * y ^ 2) := by ring
  have hnn : 0 ≤ t * (1 - m) * ((1 - t) * x ^ 2 + t * m * y ^ 2) := by
    refine mul_nonneg (mul_nonneg ht0.le (sub_nonneg.mpr hm1)) ?_
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1.le) (sq_nonneg x))
      (mul_nonneg (mul_nonneg ht0.le hm0) (sq_nonneg y))
  linarith

/-- Counterexample showing the factor `m` on the modulus sum in the Hardy–Littlewood–Pólya
inequality cannot be omitted: for `m = 1/4`, `Φ(x) = x^2`, `ω(r) = r^2` on `ℝ`, `Φ` is
`ω`-`m`-star-convex with isotone derivative `Φ'(x) = 2x`, and `MLeftMaj (1/4) ![1] ![1/4] ![1]`
holds, yet `m * Φ(1) = 1/4 < 5/8 = Φ(1/4) + ω(|1/4 - 1|)`. -/
theorem not_hlp_mLeftMaj_without_m_factor :
    let m : ℝ := 1 / 4
    let ω : ℝ → ℝ := fun r ↦ r ^ 2
    let Φ : ℝ → ℝ := fun x ↦ x ^ 2
    let Φ' : ℝ → ℝ →L[ℝ] ℝ := fun x ↦ (2 * x) • ContinuousLinearMap.id ℝ ℝ
    let w : Fin 1 → ℝ := fun _ ↦ 1
    let x : Fin 1 → ℝ := fun _ ↦ 1 / 4
    let y : Fin 1 → ℝ := fun _ ↦ 1
    OmegaMStarConvexOn (Set.univ : Set ℝ) m ω Φ ∧
      (∀ k, HasGateauxDerivAt Φ (Φ' (x k)) (x k)) ∧
      IsOperatorMonotoneOn Φ' Set.univ ∧
      MLeftMaj m w x y ∧
      m * (∑ k : Fin 1, w k * Φ (y k)) <
        (∑ k : Fin 1, w k * Φ (x k)) + ∑ k : Fin 1, w k * ω ‖x k - y k‖ := by
  dsimp only
  refine ⟨sq_omegaMStarConvexOn (by norm_num) (by norm_num), ?_, ?_, ?_, ?_⟩
  · intro _ v
    have h := hasDerivAt_real_line (hasDerivAt_pow 2 (1 / 4 : ℝ)) (v := v)
    simpa [HasLineDerivAt, smul_eq_mul, mul_assoc] using h
  · rw [isOperatorMonotoneOn_iff]
    intro a _ b _ hab v hv
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    nlinarith
  · rw [mLeftMaj_iff, weakMLeftMaj_iff, isProbWeight_iff]
    refine ⟨⟨⟨fun _ ↦ by norm_num, by simp⟩, fun _ _ _ ↦ le_rfl, fun n ↦ ?_⟩, ?_⟩
    · fin_cases n
      simp [Finset.Iic]
    · simp
  · simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    norm_num

/-- Joint non-vacuity witness of `hlp_mLeftMaj` on the ordered Banach space `Fin 2 → ℝ` with
`m = 1/2`, `Φ(u) = (u 0)^2 + (u 1)^2`, `ω(r) = r^2`, `N = 3`, strictly decreasing `x`, and
non-antitone `y`, verifying all hypotheses simultaneously and confirming the conclusion. -/
theorem hlp_mLeftMaj_nonvacuous_witness :
    let m : ℝ := 1 / 2
    let ω : ℝ → ℝ := fun r ↦ r ^ 2
    let Φ : (Fin 2 → ℝ) → ℝ := fun u ↦ (u 0) ^ 2 + (u 1) ^ 2
    let Φ' : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ := fun u ↦
      (2 * u 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        (2 * u 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    let w : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let x : Fin 3 → Fin 2 → ℝ := ![![2, 2], ![1, 1], ![0, 0]]
    let y : Fin 3 → Fin 2 → ℝ := ![![4, 4], ![6, 6], ![-4, -4]]
    OmegaMStarConvexOn (Set.univ : Set (Fin 2 → ℝ)) m ω Φ ∧
      (∀ k, HasGateauxDerivAt Φ (Φ' (x k)) (x k)) ∧
      IsOperatorMonotoneOn Φ' Set.univ ∧
      MLeftMaj m w x y ∧
      ¬ Antitone y ∧
      (∑ k : Fin 3, w k * Φ (x k)) + m * (∑ k : Fin 3, w k * ω ‖x k - y k‖) ≤
        m * ∑ k : Fin 3, w k * Φ (y k) := by
  dsimp only
  have hΦ : OmegaMStarConvexOn (Set.univ : Set (Fin 2 → ℝ)) (1 / 2)
      (fun r : ℝ ↦ r ^ 2) (fun u : Fin 2 → ℝ ↦ (u 0) ^ 2 + (u 1) ^ 2) := by
    rw [omegaMStarConvexOn_iff]
    refine ⟨(mStarClosed_iff (C := Set.univ) (m := 1 / 2)).mpr (fun _ _ _ _ _ _ _ ↦ trivial),
      fun u _ v _ t ht0 ht1 ↦ ?_⟩
    have hsq := (omegaMStarConvexOn_iff (C := (Set.univ : Set ℝ)) (m := 1 / 2)
      (ω := fun r : ℝ ↦ r ^ 2) (Φ := fun z : ℝ ↦ z ^ 2)).mp
      (sq_omegaMStarConvexOn (m := 1 / 2) (by norm_num) (by norm_num))
    have h0 := hsq.2 (x := u 0) (y := v 0) trivial trivial ht0 ht1
    have h1 := hsq.2 (x := u 1) (y := v 1) trivial trivial ht0 ht1
    have hnorm : ‖u - v‖ ^ 2 ≤ (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
      have hle : ‖u - v‖ ≤ max |u 0 - v 0| |u 1 - v 1| := by
        rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))]
        intro i
        fin_cases i
        · simp [Real.norm_eq_abs]
        · simp [Real.norm_eq_abs]
      have hsq' : ‖u - v‖ ^ 2 ≤ (max |u 0 - v 0| |u 1 - v 1|) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hmax : (max |u 0 - v 0| |u 1 - v 1|) ^ 2 ≤ (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
        rcases le_total |u 0 - v 0| |u 1 - v 1| with h | h
        · rw [max_eq_right h, sq_abs]
          linarith [sq_nonneg (u 0 - v 0)]
        · rw [max_eq_left h, sq_abs]
          linarith [sq_nonneg (u 1 - v 1)]
      exact hsq'.trans hmax
    have hcoeff : 0 ≤ t * (1 - t) * (1 / 2 : ℝ) := by nlinarith
    have hmod := mul_le_mul_of_nonneg_left hnorm hcoeff
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs] at h0 h1 ⊢
    linarith
  have hgat : ∀ u : Fin 2 → ℝ, HasGateauxDerivAt (fun z : Fin 2 → ℝ ↦ (z 0) ^ 2 + (z 1) ^ 2)
      ((2 * u 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        (2 * u 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) u := fun u v ↦ by
    have h0 : HasDerivAt (fun t : ℝ ↦ (u 0 + t * v 0) ^ 2) (2 * u 0 * v 0) 0 := by
      simpa [mul_assoc] using hasDerivAt_real_line (hasDerivAt_pow 2 (u 0)) (v := v 0)
    have h1 : HasDerivAt (fun t : ℝ ↦ (u 1 + t * v 1) ^ 2) (2 * u 1 * v 1) 0 := by
      simpa [mul_assoc] using hasDerivAt_real_line (hasDerivAt_pow 2 (u 1)) (v := v 1)
    have hadd : HasDerivAt (fun t : ℝ ↦ (u 0 + t * v 0) ^ 2 + (u 1 + t * v 1) ^ 2)
        (2 * u 0 * v 0 + 2 * u 1 * v 1) 0 := h0.add h1
    simpa [HasLineDerivAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hadd
  have hiso' : IsOperatorMonotoneOn
      (fun u : Fin 2 → ℝ ↦
        (2 * u 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
          (2 * u 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) Set.univ := by
    rw [isOperatorMonotoneOn_iff]
    intro u _ v _ huv z hz
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have h0 : u 0 ≤ v 0 := huv 0
    have h1 : u 1 ≤ v 1 := huv 1
    have hz0 : 0 ≤ z 0 := hz 0
    have hz1 : 0 ≤ z 1 := hz 1
    nlinarith
  have hmaj : MLeftMaj (1 / 2 : ℝ) (fun _ : Fin 3 ↦ (1 / 3 : ℝ))
      (![![2, 2], ![1, 1], ![0, 0]] : Fin 3 → Fin 2 → ℝ)
      (![![4, 4], ![6, 6], ![-4, -4]] : Fin 3 → Fin 2 → ℝ) := by
    have htot :
        ∑ k : Fin 3, (1 / 3 : ℝ) • (![![2, 2], ![1, 1], ![0, 0]] : Fin 3 → Fin 2 → ℝ) k =
          ∑ k : Fin 3, ((1 / 3 : ℝ) * (1 / 2)) •
            (![![4, 4], ![6, 6], ![-4, -4]] : Fin 3 → Fin 2 → ℝ) k := by
      funext j
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      fin_cases j <;> norm_num
    rw [mLeftMaj_iff, weakMLeftMaj_iff, isProbWeight_iff]
    refine ⟨⟨⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_three]; norm_num⟩, ?_, ?_⟩, htot⟩
    · intro i j hij r
      fin_cases i <;> fin_cases j <;> fin_cases r <;> simp at hij ⊢
    · intro n r
      fin_cases n
      · have hIic : Finset.Iic (0 : Fin 3) = {0} := by decide
        have hgoal : (∑ k ∈ Finset.Iic (0 : Fin 3),
            (1 / 3 : ℝ) • (![![2, 2], ![1, 1], ![0, 0]] : Fin 3 → Fin 2 → ℝ) k) r ≤
            (∑ k ∈ Finset.Iic (0 : Fin 3),
              ((1 / 3 : ℝ) * (1 / 2)) •
                (![![4, 4], ![6, 6], ![-4, -4]] : Fin 3 → Fin 2 → ℝ) k) r := by
          rw [hIic]; fin_cases r <;> norm_num
        exact hgoal
      · have hIic : Finset.Iic (1 : Fin 3) = {0, 1} := by decide
        have hgoal : (∑ k ∈ Finset.Iic (1 : Fin 3),
            (1 / 3 : ℝ) • (![![2, 2], ![1, 1], ![0, 0]] : Fin 3 → Fin 2 → ℝ) k) r ≤
            (∑ k ∈ Finset.Iic (1 : Fin 3),
              ((1 / 3 : ℝ) * (1 / 2)) •
                (![![4, 4], ![6, 6], ![-4, -4]] : Fin 3 → Fin 2 → ℝ) k) r := by
          rw [hIic]
          simp only [sum_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))), sum_singleton,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          fin_cases r <;> norm_num
        exact hgoal
      · have hIic : Finset.Iic (2 : Fin 3) = Finset.univ := by decide
        have hgoal : (∑ k ∈ Finset.Iic (2 : Fin 3),
            (1 / 3 : ℝ) • (![![2, 2], ![1, 1], ![0, 0]] : Fin 3 → Fin 2 → ℝ) k) r ≤
            (∑ k ∈ Finset.Iic (2 : Fin 3),
              ((1 / 3 : ℝ) * (1 / 2)) •
                (![![4, 4], ![6, 6], ![-4, -4]] : Fin 3 → Fin 2 → ℝ) k) r := by
          rw [hIic, htot]
        exact hgoal
  have hnot_anti : ¬ Antitone (![![4, 4], ![6, 6], ![-4, -4]] : Fin 3 → Fin 2 → ℝ) := by
    intro hanti
    have h01 := hanti (by decide : (0 : Fin 3) ≤ 1) (0 : Fin 2)
    norm_num at h01
  have hconc := hlp_mLeftMaj hΦ (fun _ ↦ trivial) (fun _ ↦ trivial) (fun k ↦ hgat _) hiso' hmaj
  refine ⟨hΦ, fun k ↦ hgat _, hiso', hmaj, hnot_anti, ?_⟩
  simpa [smul_eq_mul] using hconc

end ScalarAndWitnesses

/-! ### Necessity of Isotonicity of the Differential (Remark 3) -/

section NecessityRemark

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [PartialOrder F]
  [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [OrderClosedTopology F]

/-- Necessity of operator isotonicity of the differential (Remark 3): if `C ⊆ E` is open,
`Φ : E → F` has Gâteaux derivative `Φ' x` at every `x ∈ C`, and the `m = 1, ω = 0`
Hardy–Littlewood–Pólya inequality holds for every 2-point strong majorization `MLeftMaj 1 w x y`
supported in `C`, then `Φ'` is isotone (`IsOperatorMonotoneOn Φ' C`). -/
theorem hlp_mLeftMaj_implies_isOperatorMonotoneOn_gateauxDeriv
    {C : Set E} {Φ : E → F} {Φ' : E → E →L[ℝ] F}
    (hC_open : IsOpen C)
    (hdiff : ∀ x ∈ C, HasGateauxDerivAt Φ (Φ' x) x)
    (hhlp : ∀ ⦃w : Fin 2 → ℝ⦄ ⦃x y : Fin 2 → E⦄,
      (∀ k, x k ∈ C) → (∀ k, y k ∈ C) → MLeftMaj 1 w x y →
        ∑ k : Fin 2, w k • Φ (x k) ≤ ∑ k : Fin 2, w k • Φ (y k)) :
    IsOperatorMonotoneOn Φ' C := by
  rw [isOperatorMonotoneOn_iff]
  intro x₂ hx₂ x₁ hx₁ hx₂₁ v hv
  have hline1 : HasLineDerivAt ℝ Φ (Φ' x₁ v) x₁ v := hdiff x₁ hx₁ v
  have hline2 : HasLineDerivAt ℝ Φ (Φ' x₂ (-v)) x₂ (-v) := hdiff x₂ hx₂ (-v)
  have htend1 : Tendsto (fun t : ℝ ↦ t⁻¹ • (Φ (x₁ + t • v) - Φ x₁)) (𝓝[>] 0) (𝓝 (Φ' x₁ v)) := by
    have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hline1).2
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [slope_def_module, sub_zero]
  have htend2 : Tendsto (fun t : ℝ ↦ t⁻¹ • (Φ x₂ - Φ (x₂ - t • v))) (𝓝[>] 0) (𝓝 (Φ' x₂ v)) := by
    have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hline2).2
    have hneg := hs.neg
    rw [map_neg, neg_neg] at hneg
    refine hneg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hpt : x₂ + t • (-v) = x₂ - t • v := by rw [smul_neg, sub_eq_add_neg]
    simp only [slope_def_module, sub_zero, zero_smul, add_zero, hpt, ← smul_neg, neg_sub]
  have hmem1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x₁ + t • v ∈ C := by
    have hcont : Continuous (fun t : ℝ ↦ x₁ + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact nhdsWithin_le_nhds
      (hcont.continuousAt.preimage_mem_nhds (by simpa using hC_open.mem_nhds hx₁))
  have hmem2 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x₂ - t • v ∈ C := by
    have hcont : Continuous (fun t : ℝ ↦ x₂ - t • v) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    exact nhdsWithin_le_nhds
      (hcont.continuousAt.preimage_mem_nhds (by simpa using hC_open.mem_nhds hx₂))
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ • (Φ x₂ - Φ (x₂ - t • v)) ≤ t⁻¹ • (Φ (x₁ + t • v) - Φ x₁) := by
    filter_upwards [self_mem_nhdsWithin, hmem1, hmem2] with t ht h1 h2
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let xVec : Fin 2 → E := ![x₁, x₂]
    let yVec : Fin 2 → E := ![x₁ + t • v, x₂ - t • v]
    have htot : ∑ k : Fin 2, w k • xVec k = ∑ k : Fin 2, (w k * 1) • yVec k := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [w, xVec, yVec, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
        smul_add, smul_sub]
      abel
    have hmaj : MLeftMaj 1 w xVec yVec := by
      rw [mLeftMaj_iff, weakMLeftMaj_iff, isProbWeight_iff]
      refine ⟨⟨⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩, ?_, ?_⟩, htot⟩
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact le_rfl
        · exact hx₂₁
        · exact absurd hij (by decide)
        · exact le_rfl
      · intro n
        fin_cases n
        · have hIic : Finset.Iic (0 : Fin 2) = {0} := by decide
          change ∑ k ∈ Finset.Iic (0 : Fin 2), _ ≤ ∑ k ∈ Finset.Iic (0 : Fin 2), _
          rw [hIic, sum_singleton, sum_singleton]
          simp only [w, xVec, yVec, Matrix.cons_val_zero, mul_one]
          exact smul_le_smul_of_nonneg_left (le_add_of_nonneg_right (smul_nonneg ht.le hv))
            (by norm_num)
        · have hIic : Finset.Iic (1 : Fin 2) = Finset.univ := by decide
          change ∑ k ∈ Finset.Iic (1 : Fin 2), _ ≤ ∑ k ∈ Finset.Iic (1 : Fin 2), _
          rw [hIic]
          exact htot.le
    have hstep := hhlp (w := w) (x := xVec) (y := yVec)
      (fun k ↦ by fin_cases k <;> simp [xVec, hx₁, hx₂])
      (fun k ↦ by fin_cases k <;> simp [yVec, h1, h2]) hmaj
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hstep
    simp only [w, xVec, yVec, Matrix.cons_val_zero, Matrix.cons_val_one] at hstep
    have hstep2 := smul_le_smul_of_nonneg_left hstep (by norm_num : (0 : ℝ) ≤ 2)
    simp only [smul_add, smul_smul] at hstep2
    norm_num at hstep2
    have hdiff_le : Φ x₂ - Φ (x₂ - t • v) ≤ Φ (x₁ + t • v) - Φ x₁ := by
      rw [sub_le_sub_iff]
      simpa [add_comm] using hstep2
    exact smul_le_smul_of_nonneg_left hdiff_le (inv_nonneg.mpr ht.le)
  exact le_of_tendsto_of_tendsto htend2 htend1 hev

/-- Explicit smooth convex counterexample on `Fin 2 → ℝ` showing isotonicity of the differential
cannot be dropped from the Hardy–Littlewood–Pólya theorem: `Φ(u) = (u 0 - u 1)^2` is convex on
`Set.univ`, yet violates the `m = 1` HLP inequality on `x = ![![1, 0], ![0, 0]]`,
`y = ![![1, 1/2], ![0, -1/2]]` with equal weights `1/2`, and its differential is not isotone. -/
theorem exists_convex_not_hlp_mLeftMaj :
    let Φ : (Fin 2 → ℝ) → ℝ := fun u ↦ (u 0 - u 1) ^ 2
    let Φ' : (Fin 2 → ℝ) → (Fin 2 → ℝ) →L[ℝ] ℝ := fun u ↦
      (2 * (u 0 - u 1)) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let x : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 0]]
    let y : Fin 2 → Fin 2 → ℝ := ![![1, 1 / 2], ![0, -(1 / 2)]]
    ConvexOn ℝ (Set.univ : Set (Fin 2 → ℝ)) Φ ∧
      (∀ u, HasGateauxDerivAt Φ (Φ' u) u) ∧
      ¬ IsOperatorMonotoneOn Φ' Set.univ ∧
      MLeftMaj 1 w x y ∧
      ∑ k : Fin 2, w k * Φ (y k) < ∑ k : Fin 2, w k * Φ (x k) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hlin : (a * u 0 + b * v 0) - (a * u 1 + b * v 1) =
        a * (u 0 - u 1) + b * (v 0 - v 1) := by ring
    rw [hlin]
    have hid : a * (u 0 - u 1) ^ 2 + b * (v 0 - v 1) ^ 2 -
        (a * (u 0 - u 1) + b * (v 0 - v 1)) ^ 2 =
        a * b * ((u 0 - u 1) - (v 0 - v 1)) ^ 2 := by
      have ha' : a = 1 - b := by linarith
      rw [ha']; ring
    have hnn : 0 ≤ a * b * ((u 0 - u 1) - (v 0 - v 1)) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  · intro u v
    have hfun : (fun t : ℝ ↦ (u 0 + t * v 0 - (u 1 + t * v 1)) ^ 2) =
        (fun t : ℝ ↦ ((u 0 - u 1) + t * (v 0 - v 1)) ^ 2) := by
      funext t; ring
    have hc := hasDerivAt_real_line (hasDerivAt_pow 2 (u 0 - u 1)) (v := v 0 - v 1)
    rw [← hfun] at hc
    simpa [HasLineDerivAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] using hc
  · intro hiso
    rw [isOperatorMonotoneOn_iff] at hiso
    have h := hiso (x := (![0, 0] : Fin 2 → ℝ)) trivial (y := (![0, 1] : Fin 2 → ℝ)) trivial
      (fun i ↦ by fin_cases i <;> norm_num) (v := (![1, 0] : Fin 2 → ℝ))
      (fun i ↦ by fin_cases i <;> norm_num)
    simp only [smul_apply, sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] at h
    norm_num at h
  · have htot :
        ∑ k : Fin 2, (1 / 2 : ℝ) • (![![1, 0], ![0, 0]] : Fin 2 → Fin 2 → ℝ) k =
          ∑ k : Fin 2, ((1 / 2 : ℝ) * 1) •
            (![![1, 1 / 2], ![0, -(1 / 2)]] : Fin 2 → Fin 2 → ℝ) k := by
      funext r
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases r <;> norm_num
    rw [mLeftMaj_iff, weakMLeftMaj_iff, isProbWeight_iff]
    refine ⟨⟨⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩, ?_, ?_⟩, htot⟩
    · intro i j hij r
      fin_cases i <;> fin_cases j <;> fin_cases r <;> simp at hij ⊢
    · intro n r
      fin_cases n
      · have hIic : Finset.Iic (0 : Fin 2) = {0} := by decide
        have hgoal : (∑ k ∈ Finset.Iic (0 : Fin 2),
            (1 / 2 : ℝ) • (![![1, 0], ![0, 0]] : Fin 2 → Fin 2 → ℝ) k) r ≤
            (∑ k ∈ Finset.Iic (0 : Fin 2),
              ((1 / 2 : ℝ) * 1) • (![![1, 1 / 2], ![0, -(1 / 2)]] : Fin 2 → Fin 2 → ℝ) k) r := by
          rw [hIic]; fin_cases r <;> norm_num
        exact hgoal
      · have hIic : Finset.Iic (1 : Fin 2) = Finset.univ := by decide
        have hgoal : (∑ k ∈ Finset.Iic (1 : Fin 2),
            (1 / 2 : ℝ) • (![![1, 0], ![0, 0]] : Fin 2 → Fin 2 → ℝ) k) r ≤
            (∑ k ∈ Finset.Iic (1 : Fin 2),
              ((1 / 2 : ℝ) * 1) • (![![1, 1 / 2], ![0, -(1 / 2)]] : Fin 2 → Fin 2 → ℝ) k) r := by
          rw [hIic, htot]
        exact hgoal
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num

end NecessityRemark

/-! ### Right-Increasing Majorization (`mR↑` / `wmR↑`) Variant -/

section RightMajorizationExercise

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E]
  [IsOrderedAddMonoid E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [PartialOrder F]
  [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [OrderClosedTopology F]

private lemma hlp_mRightMaj_abel_bound {C : Set E} {ω : ℝ → F} {Φ : E → F}
    {Φ' : E → E →L[ℝ] F} {N : ℕ} {w : Fin (N + 1) → ℝ} {x y : Fin (N + 1) → E}
    (hΦ : OmegaMStarConvexOn C 1 ω Φ)
    (hxC : ∀ k, x k ∈ C) (hyC : ∀ k, y k ∈ C)
    (hdiff : ∀ k, HasGateauxDerivAt Φ (Φ' (y k)) (y k))
    (hiso' : IsOperatorMonotoneOn Φ' C)
    (hwm : WeakMRightMaj 1 w x y) :
    (∑ k : Fin (N + 1), w k • Φ (y k)) +
        (∑ k : Fin (N + 1), w k • ω ‖y k - x k‖) +
        Φ' (y (Fin.last N)) (∑ k : Fin (N + 1), (w k • x k - w k • y k)) ≤
      ∑ k : Fin (N + 1), w k • Φ (x k) := by
  rw [weakMRightMaj_iff] at hwm
  rcases hwm with ⟨hw, hmono_y, hpref⟩
  have hw_pos : ∀ k, 0 < w k := ((isProbWeight_iff w).mp hw).1
  have hterm : ∀ k : Fin (N + 1),
      w k • Φ (y k) + Φ' (y k) (w k • x k - w k • y k) + w k • ω ‖y k - x k‖ ≤
        w k • Φ (x k) := fun k ↦ by
    have hgrad := hΦ.gateauxDeriv_le_sub (hyC k) (hxC k) (hdiff k)
    simp only [one_smul] at hgrad
    have hmul := smul_le_smul_of_nonneg_left hgrad (hw_pos k).le
    rw [smul_add, smul_add] at hmul
    have hlin : w k • Φ' (y k) (x k - y k) = Φ' (y k) (w k • x k - w k • y k) := by
      rw [← map_smul, smul_sub]
    rwa [hlin] at hmul
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun k _ ↦ hterm k)
  rw [sum_add_distrib, sum_add_distrib] at hsum
  have habel := abel_sum_clm N (fun k ↦ Φ' (y k)) (fun k ↦ w k • x k - w k • y k)
  have hmid_nn :
      (0 : F) ≤ ∑ i : Fin N,
        (Φ' (y i.castSucc) - Φ' (y i.succ))
          (∑ k ∈ Finset.Iic i.castSucc, (w k • x k - w k • y k)) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hy_le : y i.castSucc ≤ y i.succ := hmono_y (Fin.castSucc_le_succ i)
    have hpos : IsPositiveLinearMap (Φ' (y i.succ) - Φ' (y i.castSucc)) :=
      hiso' (hyC i.castSucc) (hyC i.succ) hy_le
    have hv_nn : 0 ≤ ∑ k ∈ Finset.Iic i.castSucc, (w k • y k - w k • x k) := by
      rw [sum_sub_distrib, sub_nonneg]
      simpa [mul_one] using hpref i.castSucc
    have hneg_eq :
        (Φ' (y i.castSucc) - Φ' (y i.succ))
            (∑ k ∈ Finset.Iic i.castSucc, (w k • x k - w k • y k)) =
          (Φ' (y i.succ) - Φ' (y i.castSucc))
            (∑ k ∈ Finset.Iic i.castSucc, (w k • y k - w k • x k)) := by
      have hv : ∑ k ∈ Finset.Iic i.castSucc, (w k • x k - w k • y k) =
          -(∑ k ∈ Finset.Iic i.castSucc, (w k • y k - w k • x k)) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun k _ ↦ (neg_sub _ _).symm
      rw [hv, map_neg, sub_apply, sub_apply, neg_sub]
    rw [hneg_eq]
    exact hpos hv_nn
  have hderiv_le :
      Φ' (y (Fin.last N)) (∑ k : Fin (N + 1), (w k • x k - w k • y k)) ≤
        ∑ k : Fin (N + 1), Φ' (y k) (w k • x k - w k • y k) := by
    rw [habel]
    exact le_add_of_nonneg_left hmid_nn
  have hcomb :
      (∑ k : Fin (N + 1), w k • Φ (y k)) +
        Φ' (y (Fin.last N)) (∑ k : Fin (N + 1), (w k • x k - w k • y k)) +
        ∑ k : Fin (N + 1), w k • ω ‖y k - x k‖ ≤
      ∑ k : Fin (N + 1), w k • Φ (x k) := by
    refine le_trans ?_ hsum
    exact add_le_add_left (add_le_add_right hderiv_le _) _
  exact (by abel :
    (∑ k : Fin (N + 1), w k • Φ (y k)) +
      (∑ k : Fin (N + 1), w k • ω ‖y k - x k‖) +
      Φ' (y (Fin.last N)) (∑ k : Fin (N + 1), (w k • x k - w k • y k)) =
    (∑ k : Fin (N + 1), w k • Φ (y k)) +
      Φ' (y (Fin.last N)) (∑ k : Fin (N + 1), (w k • x k - w k • y k)) +
      ∑ k : Fin (N + 1), w k • ω ‖y k - x k‖).trans_le hcomb

/-- Right-increasing (`mR↑`) variant of the Hardy–Littlewood–Pólya inequality for `m = 1`: when
`MRightMaj 1 w x y` holds (`y` increasing, prefix sums `∑ w_k x_k ≤ ∑ w_k y_k`, equal totals) and
`Φ` is `ω`-`1`-star-convex with isotone differential `Φ'`, the majorization inequality reverses:
`∑ k, w k • Φ (y k) + ∑ k, w k • ω ‖y k - x k‖ ≤ ∑ k, w k • Φ (x k)`. -/
theorem hlp_mRightMaj_convex_rev {C : Set E} {ω : ℝ → F} {Φ : E → F} {Φ' : E → E →L[ℝ] F}
    {N : ℕ} {w : Fin (N + 1) → ℝ} {x y : Fin (N + 1) → E}
    (hΦ : OmegaMStarConvexOn C 1 ω Φ)
    (hxC : ∀ k, x k ∈ C) (hyC : ∀ k, y k ∈ C)
    (hdiff : ∀ k, HasGateauxDerivAt Φ (Φ' (y k)) (y k))
    (hiso' : IsOperatorMonotoneOn Φ' C)
    (hmaj : MRightMaj 1 w x y) :
    (∑ k : Fin (N + 1), w k • Φ (y k)) + (∑ k : Fin (N + 1), w k • ω ‖y k - x k‖) ≤
      ∑ k : Fin (N + 1), w k • Φ (x k) := by
  rw [mRightMaj_iff] at hmaj
  have hlb := hlp_mRightMaj_abel_bound hΦ hxC hyC hdiff hiso' hmaj.1
  have hzero : ∑ k : Fin (N + 1), (w k • x k - w k • y k) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    simpa [mul_one] using hmaj.2
  rw [hzero, map_zero, add_zero] at hlb
  exact hlb

/-- Weak right-increasing (`wmR↑`) variant of the Hardy–Littlewood–Pólya inequality for `m = 1`:
when `WeakMRightMaj 1 w x y` holds and `Φ` is `ω`-`1`-star-convex, antitone on the open set `C`,
with isotone differential `Φ'`, then
`∑ k, w k • Φ (y k) + ∑ k, w k • ω ‖y k - x k‖ ≤ ∑ k, w k • Φ (x k)`. -/
theorem hlp_weakMRightMaj_convex_rev [PosSMulMono ℝ E]
    {C : Set E} {ω : ℝ → F} {Φ : E → F} {Φ' : E → E →L[ℝ] F}
    {N : ℕ} {w : Fin (N + 1) → ℝ} {x y : Fin (N + 1) → E}
    (hC_open : IsOpen C)
    (hΦ : OmegaMStarConvexOn C 1 ω Φ)
    (hanti : AntitoneOn Φ C)
    (hxC : ∀ k, x k ∈ C) (hyC : ∀ k, y k ∈ C)
    (hdiff : ∀ k, HasGateauxDerivAt Φ (Φ' (y k)) (y k))
    (hiso' : IsOperatorMonotoneOn Φ' C)
    (hwm : WeakMRightMaj 1 w x y) :
    (∑ k : Fin (N + 1), w k • Φ (y k)) + (∑ k : Fin (N + 1), w k • ω ‖y k - x k‖) ≤
      ∑ k : Fin (N + 1), w k • Φ (x k) := by
  have hlb := hlp_mRightMaj_abel_bound hΦ hxC hyC hdiff hiso' hwm
  have hneg_mono : MonotoneOn (-Φ) C := fun a ha b hb hab ↦ neg_le_neg (hanti ha hb hab)
  have hneg_diff : HasGateauxDerivAt (-Φ) (-Φ' (y (Fin.last N))) (y (Fin.last N)) := fun v ↦
    (hdiff (Fin.last N) v).neg
  have hpos_neg : IsPositiveLinearMap (-Φ' (y (Fin.last N))) := by
    have hpos := hneg_mono.isPositiveLinearMap_gateauxDeriv
      (by rw [hC_open.interior_eq]; exact hyC (Fin.last N)) hneg_diff.gateauxDifferentiableAt
    rwa [hneg_diff.gateauxDeriv] at hpos
  have htot_nn : 0 ≤ ∑ k : Fin (N + 1), (w k • y k - w k • x k) := by
    rw [sum_sub_distrib, sub_nonneg]
    have hIic_top : Finset.Iic (Fin.last N) = Finset.univ := by
      ext k; simp [Fin.le_last]
    simpa [hIic_top, mul_one] using ((weakMRightMaj_iff 1 w x y).mp hwm).2.2 (Fin.last N)
  have hlast_nn : 0 ≤ Φ' (y (Fin.last N)) (∑ k : Fin (N + 1), (w k • x k - w k • y k)) := by
    have hneg_v : ∑ k : Fin (N + 1), (w k • x k - w k • y k) =
        -(∑ k : Fin (N + 1), (w k • y k - w k • x k)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun k _ ↦ (neg_sub _ _).symm
    have h := hpos_neg htot_nn
    simpa [hneg_v, map_neg, neg_apply] using h
  exact le_trans (le_add_of_nonneg_right hlast_nn) hlb

/-- Witness showing that under `MRightMaj 1`, the direction of the HLP inequality is strictly
reversed relative to `MLeftMaj 1`: for `Φ(t) = t^2`, `y = ![0, 1]`, `x = ![-1, 2]`, and equal
weights `1/2`, `MRightMaj 1 w x y` holds yet `∑ w k * Φ(y k) = 1/2 < 5/2 = ∑ w k * Φ(x k)`. -/
theorem not_hlp_mRightMaj_cons1 :
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let x : Fin 2 → ℝ := ![-1, 2]
    let y : Fin 2 → ℝ := ![0, 1]
    MRightMaj 1 w x y ∧
      ∑ k : Fin 2, w k * (y k) ^ 2 < ∑ k : Fin 2, w k * (x k) ^ 2 := by
  dsimp only
  have htot : ∑ k : Fin 2, (1 / 2 : ℝ) • (![-1, 2] : Fin 2 → ℝ) k =
      ∑ k : Fin 2, ((1 / 2 : ℝ) * 1) • (![0, 1] : Fin 2 → ℝ) k := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; norm_num
  refine ⟨?_, ?_⟩
  · rw [mRightMaj_iff, weakMRightMaj_iff, isProbWeight_iff]
    refine ⟨⟨⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩, ?_, ?_⟩, htot⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · intro n
      fin_cases n
      · have hIic : Finset.Iic (0 : Fin 2) = {0} := by decide
        change ∑ k ∈ Finset.Iic (0 : Fin 2), _ ≤ ∑ k ∈ Finset.Iic (0 : Fin 2), _
        rw [hIic]; norm_num
      · have hIic : Finset.Iic (1 : Fin 2) = Finset.univ := by decide
        change ∑ k ∈ Finset.Iic (1 : Fin 2), _ ≤ ∑ k ∈ Finset.Iic (1 : Fin 2), _
        rw [hIic, htot]
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]; norm_num

/-- Counterexample showing that for `0 < m < 1` (here `m = 1/2`), no Hardy–Littlewood–Pólya
inequality holds in either direction under `MRightMaj m`, even for the smooth `(1/2)`-star-convex
function `Φ(t) = t ^ 2` with isotone derivative `Φ'(t) = 2t` and equal weights `w = ![1/2, 1/2]`:
* `x₁ = ![1/2, 1/2]`, `y₁ = ![1, 1]` satisfies `MRightMaj (1/2) w x₁ y₁`, yet
  `∑ w k * Φ(x₁ k) = 1/4 < 1/2 = m * ∑ w k * Φ(y₁ k) < 1 = ∑ w k * Φ(y₁ k)` (refuting reversed
  bounds `m * ∑ w Φ(y) ≤ ∑ w Φ(x)` and `∑ w Φ(y) ≤ ∑ w Φ(x)`).
* `x₂ = ![-4, 5]`, `y₂ = ![0, 2]` satisfies `MRightMaj (1/2) w x₂ y₂`, yet
  `∑ w k * Φ(x₂ k) = 41/2 > 2 = ∑ w k * Φ(y₂ k) > 1 = m * ∑ w k * Φ(y₂ k)` (refuting forward
  bounds `∑ w Φ(x) ≤ ∑ w Φ(y)` and `∑ w Φ(x) ≤ m * ∑ w Φ(y)`). -/
theorem not_hlp_mRightMaj_lt_one :
    let m : ℝ := 1 / 2
    let Φ : ℝ → ℝ := fun t ↦ t ^ 2
    let Φ' : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ (2 * t) • ContinuousLinearMap.id ℝ ℝ
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let x₁ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let y₁ : Fin 2 → ℝ := ![1, 1]
    let x₂ : Fin 2 → ℝ := ![-4, 5]
    let y₂ : Fin 2 → ℝ := ![0, 2]
    MStarConvexOn (Set.univ : Set ℝ) m Φ ∧
      (∀ t, HasGateauxDerivAt Φ (Φ' t) t) ∧
      IsOperatorMonotoneOn Φ' Set.univ ∧
      MRightMaj m w x₁ y₁ ∧
      (∑ k : Fin 2, w k * Φ (x₁ k) < m * ∑ k : Fin 2, w k * Φ (y₁ k)) ∧
      (∑ k : Fin 2, w k * Φ (x₁ k) < ∑ k : Fin 2, w k * Φ (y₁ k)) ∧
      MRightMaj m w x₂ y₂ ∧
      (m * ∑ k : Fin 2, w k * Φ (y₂ k) < ∑ k : Fin 2, w k * Φ (x₂ k)) ∧
      (∑ k : Fin 2, w k * Φ (y₂ k) < ∑ k : Fin 2, w k * Φ (x₂ k)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (sq_omegaMStarConvexOn (m := 1 / 2) (by norm_num) (by norm_num)).mStarConvexOn_of_nonneg
      (by norm_num) (fun r _ ↦ sq_nonneg r)
  · intro t v
    have h := hasDerivAt_real_line (hasDerivAt_pow 2 t) (v := v)
    simpa [HasLineDerivAt, smul_eq_mul, mul_assoc] using h
  · rw [isOperatorMonotoneOn_iff]
    intro a _ b _ hab v hv
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    nlinarith
  · have htot : ∑ k : Fin 2, (1 / 2 : ℝ) • (![1 / 2, 1 / 2] : Fin 2 → ℝ) k =
        ∑ k : Fin 2, ((1 / 2 : ℝ) * (1 / 2)) • (![1, 1] : Fin 2 → ℝ) k := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two]; norm_num
    rw [mRightMaj_iff, weakMRightMaj_iff, isProbWeight_iff]
    refine ⟨⟨⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩, ?_, ?_⟩, htot⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · intro n
      fin_cases n
      · have hIic : Finset.Iic (0 : Fin 2) = {0} := by decide
        change ∑ k ∈ Finset.Iic (0 : Fin 2), _ ≤ ∑ k ∈ Finset.Iic (0 : Fin 2), _
        rw [hIic]; norm_num
      · have hIic : Finset.Iic (1 : Fin 2) = Finset.univ := by decide
        change ∑ k ∈ Finset.Iic (1 : Fin 2), _ ≤ ∑ k ∈ Finset.Iic (1 : Fin 2), _
        rw [hIic, htot]
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]; norm_num
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]; norm_num
  · have htot : ∑ k : Fin 2, (1 / 2 : ℝ) • (![-4, 5] : Fin 2 → ℝ) k =
        ∑ k : Fin 2, ((1 / 2 : ℝ) * (1 / 2)) • (![0, 2] : Fin 2 → ℝ) k := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two]; norm_num
    rw [mRightMaj_iff, weakMRightMaj_iff, isProbWeight_iff]
    refine ⟨⟨⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩, ?_, ?_⟩, htot⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · intro n
      fin_cases n
      · have hIic : Finset.Iic (0 : Fin 2) = {0} := by decide
        change ∑ k ∈ Finset.Iic (0 : Fin 2), _ ≤ ∑ k ∈ Finset.Iic (0 : Fin 2), _
        rw [hIic]; norm_num
      · have hIic : Finset.Iic (1 : Fin 2) = Finset.univ := by decide
        change ∑ k ∈ Finset.Iic (1 : Fin 2), _ ≤ ∑ k ∈ Finset.Iic (1 : Fin 2), _
        rw [hIic, htot]
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]; norm_num
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]; norm_num

end RightMajorizationExercise

end Papers.arxiv_2207_08058
