module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gayatri Čaklović,
   "The infinity norm bounds and characteristic polynomial for high order RK matrices",
   arXiv:2203.04086 (v1), https://arxiv.org/abs/2203.04086.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Gauss–Lobatto Quadrature Remainder and Leading-Term $L^2$ Bound

Formalization of the smooth $C^{2M}([0, 1])$ Gauss–Lobatto quadrature remainder theorem and the
resulting $L^2$ norm bound $\int_0^1 p(s)^2\,ds \le 1$ for polynomials $p$ of degree at most $M$
bounded by $1$ on the $(M + 1)$ Gauss–Lobatto nodes on $[0, 1]$ ($M \ge 1$, i.e. $m = M + 1 \ge 2$
stages), following Section 2.2 of Gayatri Čaklović,
*The infinity norm bounds and characteristic polynomial for high order RK matrices*
(`arXiv:2203.04086v1`).

## Main declarations

* `gaussLobattoInteriorPoly`, `gaussLobattoNodalPoly`: the monic interior
  and full nodal polynomials of the `(M + 1)`-point Gauss–Lobatto–Legendre nodes on `[0, 1]`,
  together with `monic_gaussLobattoInteriorPoly`, `natDegree_gaussLobattoInteriorPoly`,
  `monic_gaussLobattoNodalPoly`, `natDegree_gaussLobattoNodalPoly`, and
  `gaussLobattoNodalPoly_eq`.
* `gaussLobattoErrorConst`: the positive Peano/Hermite error constant
  `(\int_0^1 s(1 - s) q_{M-1}(s)^2 ds) / (2M)!`, with `gaussLobattoErrorConst_nonneg`,
  `gaussLobattoErrorConst_pos`, `gaussLobattoErrorConst_one` (`1 / 12`), and
  `gaussLobattoErrorConst_two` (`1 / 2880`).
* `integral_poly_eq_gaussLobattoUnitRule_sub`,
  `integral_pow_two_mul_eq_gaussLobattoUnitRule`: exact polynomial remainder formula up
  to degree `2M` for `gaussLobattoUnitRule M`.
* `HasLobattoRemainder`,
  `hasLobattoRemainder_isExactOfDegree`,
  `hasLobattoRemainder_integral_pow_two_mul`,
  `hasLobattoRemainder_gaussLobattoUnitRule`: abstract `C^{2M}` Lobatto remainder
  predicate and its instantiation on `(M + 1)`-point Gauss–Lobatto quadrature for all `1 ≤ M`.
* `lobatto_integral_sq_eq_sum_add_integral`,
  `lobatto_integral_sq_le_sub_sum_add_integral`,
  `lobatto_integral_sq_le_one_sub_error`, `lobatto_integral_sq_le_one`,
  `integral_sq_le_one_of_gaussLobattoUnitNodes`: leading-term splitting identity and
  `L^2([0, 1])` bound `\int_0^1 p(s)^2 ds ≤ 1`.

## Source correspondence

* `main.tex` (–,
  Section 2.2):
  * `HasLobattoRemainder`,
    `hasLobattoRemainder_gaussLobattoUnitRule`, `gaussLobattoErrorConst`,
    `gaussLobattoErrorConst_pos`: .
  * `lobatto_integral_sq_eq_sum_add_integral`,
    `lobatto_integral_sq_le_sub_sum_add_integral`,
    `lobatto_integral_sq_le_one_sub_error`,
    `lobatto_integral_sq_le_one`,
    `integral_sq_le_one_of_gaussLobattoUnitNodes`:  and the
    subsequent `L^2` bound `∫_0^1 p(s)^2 ds ≤ 1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_04086

open scoped Polynomial
open Quadrature

/-! ### Private polynomial, derivative, and Rolle helpers -/

private theorem poly_eval_continuous (p : ℝ[X]) : Continuous fun x : ℝ ↦ p.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

private theorem poly_eval_contDiff (p : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ ↦ p.eval x) := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using p.contDiff_aeval (𝕜 := ℝ) n

private theorem exists_iteratedDerivWithin_eq_zero_of_strictMono_zeros {a b : ℝ} (hab : a < b) :
    ∀ {k : ℕ} {g : ℝ → ℝ}, ContDiffOn ℝ k g (Set.Icc a b) →
      ∀ (x : Fin (k + 1) → ℝ), StrictMono x → (∀ i, x i ∈ Set.Icc a b) → (∀ i, g (x i) = 0) →
        ∃ c ∈ Set.Icc a b, iteratedDerivWithin k g (Set.Icc a b) c = 0
  | 0, _, _, x, _, hx_mem, hx_zero => ⟨x 0, hx_mem 0, by simp [hx_zero 0]⟩
  | k + 1, g, hg, x, hx_mono, hx_mem, hx_zero => by
      have hrolle : ∀ i : Fin (k + 1),
          ∃ y ∈ Set.Ioo (x i.castSucc) (x i.succ), deriv g y = 0 := fun i ↦
        exists_deriv_eq_zero (hx_mono Fin.castSucc_lt_succ)
          (hg.continuousOn.mono (Set.Icc_subset_Icc (hx_mem i.castSucc).1 (hx_mem i.succ).2))
          ((hx_zero i.castSucc).trans (hx_zero i.succ).symm)
      choose y hy_mem hy_deriv using hrolle
      have hy_mono : StrictMono y := fun i j hij ↦
        (hy_mem i).2.trans
          ((hx_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans_lt (hy_mem j).1)
      have hy_Ioo : ∀ i, y i ∈ Set.Ioo a b := fun i ↦
        ⟨lt_of_le_of_lt (hx_mem i.castSucc).1 (hy_mem i).1,
         lt_of_lt_of_le (hy_mem i).2 (hx_mem i.succ).2⟩
      have hy_zero : ∀ i, derivWithin g (Set.Icc a b) (y i) = 0 := fun i ↦ by
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds (hy_Ioo i).1 (hy_Ioo i).2), hy_deriv i]
      obtain ⟨c, hc_mem, hc_zero⟩ := exists_iteratedDerivWithin_eq_zero_of_strictMono_zeros hab
        (hg.derivWithin (uniqueDiffOn_Icc hab) (by norm_cast)) y hy_mono
        (fun i ↦ Set.Ioo_subset_Icc_self (hy_Ioo i)) hy_zero
      exact ⟨c, hc_mem, by rwa [iteratedDerivWithin_succ']⟩

private theorem iteratedDerivWithin_poly_eval {a b : ℝ} (hab : a < b) (k : ℕ) (p : ℝ[X])
    {c : ℝ} (hc : c ∈ Set.Icc a b) :
    iteratedDerivWithin k (fun s ↦ p.eval s) (Set.Icc a b) c =
      (Polynomial.derivative^[k] p).eval c := by
  induction k generalizing p c with
  | zero => simp
  | succ k ih =>
      rw [iteratedDerivWithin_succ']
      have hcongr : Set.EqOn (derivWithin (fun s ↦ p.eval s) (Set.Icc a b))
          (fun s ↦ p.derivative.eval s) (Set.Icc a b) := fun s hs ↦
        ((Polynomial.hasDerivAt p s).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hab s hs)
      rw [iteratedDerivWithin_congr hcongr hc, ih p.derivative hc, Function.iterate_succ_apply]

private theorem eval_iterate_derivative_of_monic {n : ℕ} {W : ℝ[X]}
    (hW : W.Monic) (hdeg : W.natDegree = n) (c : ℝ) :
    (Polynomial.derivative^[n] W).eval c = (n.factorial : ℝ) := by
  have hconst : (Polynomial.derivative^[n] W).natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((Polynomial.natDegree_iterate_derivative W n).trans (by omega))
  rw [Polynomial.eq_C_of_natDegree_eq_zero hconst, Polynomial.eval_C,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    ← hdeg, Polynomial.coeff_natDegree, hW.leadingCoeff, nsmul_eq_mul, mul_one]

/-! ### Gauss–Lobatto nodal polynomials and positive error constant -/

/-- The monic interior nodal polynomial of the `(M + 1)`-point Gauss–Lobatto–Legendre nodes on
`[0, 1]`, given by the product of `X - C (gaussLobattoUnitNodes M j)` over interior indices
`j ∉ {0, Fin.last M}`. -/
noncomputable def gaussLobattoInteriorPoly (M : ℕ) : ℝ[X] :=
  ∏ j ∈ (Finset.univ.erase (0 : Fin (M + 1))).erase (Fin.last M),
    (Polynomial.X - Polynomial.C (gaussLobattoUnitNodes M j))

/-- Definitional equation for `gaussLobattoInteriorPoly`. -/
theorem gaussLobattoInteriorPoly_def (M : ℕ) :
    gaussLobattoInteriorPoly M =
      ∏ j ∈ (Finset.univ.erase (0 : Fin (M + 1))).erase (Fin.last M),
        (Polynomial.X - Polynomial.C (gaussLobattoUnitNodes M j)) := by rfl

/-- The full monic nodal polynomial `∏ j : Fin (M + 1), (X - C (gaussLobattoUnitNodes M j))` of
the `(M + 1)`-point Gauss–Lobatto–Legendre nodes on `[0, 1]`. -/
noncomputable def gaussLobattoNodalPoly (M : ℕ) : ℝ[X] :=
  ∏ j : Fin (M + 1), (Polynomial.X - Polynomial.C (gaussLobattoUnitNodes M j))

/-- Definitional equation for `gaussLobattoNodalPoly`. -/
theorem gaussLobattoNodalPoly_def (M : ℕ) :
    gaussLobattoNodalPoly M =
      ∏ j : Fin (M + 1), (Polynomial.X - Polynomial.C (gaussLobattoUnitNodes M j)) := by rfl

/-- `gaussLobattoInteriorPoly M` is monic for every `M : ℕ`. -/
theorem monic_gaussLobattoInteriorPoly (M : ℕ) : (gaussLobattoInteriorPoly M).Monic := by
  rw [gaussLobattoInteriorPoly_def]
  exact Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _

/-- The degree of `gaussLobattoInteriorPoly M` is `M - 1`. -/
theorem natDegree_gaussLobattoInteriorPoly (M : ℕ) :
    (gaussLobattoInteriorPoly M).natDegree = M - 1 := by
  rw [gaussLobattoInteriorPoly_def,
    Polynomial.natDegree_prod_of_monic _ _ (fun j _ ↦ Polynomial.monic_X_sub_C _)]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  cases M with
  | zero =>
      have hempty : (Finset.univ.erase (0 : Fin 1)).erase (Fin.last 0) = ∅ := by
        ext j; fin_cases j; simp
      rw [hempty, Finset.card_empty]
  | succ m =>
      have h0_ne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := fun h ↦ by
        have hv := congrArg Fin.val h; simp at hv
      have hmem : Fin.last (m + 1) ∈ Finset.univ.erase (0 : Fin (m + 2)) :=
        Finset.mem_erase.mpr ⟨h0_ne.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega

/-- `gaussLobattoNodalPoly M` is monic for every `M : ℕ`. -/
theorem monic_gaussLobattoNodalPoly (M : ℕ) : (gaussLobattoNodalPoly M).Monic := by
  rw [gaussLobattoNodalPoly_def]
  exact Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _

/-- The degree of `gaussLobattoNodalPoly M` is `M + 1`. -/
theorem natDegree_gaussLobattoNodalPoly (M : ℕ) :
    (gaussLobattoNodalPoly M).natDegree = M + 1 := by
  rw [gaussLobattoNodalPoly_def,
    Polynomial.natDegree_prod_of_monic _ _ (fun j _ ↦ Polynomial.monic_X_sub_C _)]
  simp

/-- Factorization of `gaussLobattoNodalPoly M` for `1 ≤ M` into endpoints `0`, `1` and the
interior nodal polynomial `gaussLobattoInteriorPoly M`. -/
theorem gaussLobattoNodalPoly_eq {M : ℕ} (hM : 1 ≤ M) :
    gaussLobattoNodalPoly M =
      Polynomial.X * (Polynomial.X - 1) * gaussLobattoInteriorPoly M := by
  have h0_ne : (0 : Fin (M + 1)) ≠ Fin.last M := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; omega
  have hmem : Fin.last M ∈ Finset.univ.erase (0 : Fin (M + 1)) :=
    Finset.mem_erase.mpr ⟨h0_ne.symm, Finset.mem_univ _⟩
  rw [gaussLobattoNodalPoly_def, gaussLobattoInteriorPoly_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (M + 1))),
    ← Finset.mul_prod_erase (Finset.univ.erase 0) _ hmem,
    gaussLobattoUnitNodes_zero M, gaussLobattoUnitNodes_last hM]
  simp [mul_assoc]

/-- The positive Gauss–Lobatto quadrature error constant on `[0, 1]`:
`(\int_0^1 s (1 - s) (gaussLobattoInteriorPoly M).eval s ^ 2 ds) / (2M)!`. -/
noncomputable def gaussLobattoErrorConst (M : ℕ) : ℝ :=
  (∫ s in (0 : ℝ)..1, s * (1 - s) * (gaussLobattoInteriorPoly M).eval s ^ 2) /
    ((2 * M).factorial : ℝ)

/-- Definitional equation for `gaussLobattoErrorConst`. -/
theorem gaussLobattoErrorConst_def (M : ℕ) :
    gaussLobattoErrorConst M =
      (∫ s in (0 : ℝ)..1, s * (1 - s) * (gaussLobattoInteriorPoly M).eval s ^ 2) /
        ((2 * M).factorial : ℝ) := by rfl

/-- The Gauss–Lobatto quadrature error constant is nonnegative for all `M : ℕ`. -/
theorem gaussLobattoErrorConst_nonneg (M : ℕ) : 0 ≤ gaussLobattoErrorConst M := by
  rw [gaussLobattoErrorConst_def]
  refine div_nonneg (intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ ?_) (by positivity)
  exact mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) (sq_nonneg _)

/-- For `1 ≤ M`, the Gauss–Lobatto quadrature error constant `gaussLobattoErrorConst M` is
strictly positive. -/
theorem gaussLobattoErrorConst_pos {M : ℕ} (hM : 1 ≤ M) : 0 < gaussLobattoErrorConst M := by
  rw [gaussLobattoErrorConst_def]
  refine div_pos ?_ (Nat.cast_pos.mpr (Nat.factorial_pos _))
  let q : ℝ[X] := Polynomial.X * (1 - Polynomial.X) * gaussLobattoInteriorPoly M ^ 2
  have hq_eval : ∀ s : ℝ,
      q.eval s = s * (1 - s) * (gaussLobattoInteriorPoly M).eval s ^ 2 := fun s ↦ by
    simp [q]
  simp_rw [← hq_eval]
  let j₁ : Fin (M + 1) := ⟨1, by omega⟩
  let c : ℝ := (gaussLobattoUnitNodes M 0 + gaussLobattoUnitNodes M j₁) / 2
  have hmono : StrictMono (gaussLobattoUnitNodes M) := strictMono_gaussLobattoUnitNodes hM
  have hj0_lt : (0 : Fin (M + 1)) < j₁ := by simp [Fin.lt_def, j₁]
  have hj1_le : j₁ ≤ Fin.last M := Fin.le_last j₁
  have hc0 : 0 < c := by
    have h01 : gaussLobattoUnitNodes M 0 < gaussLobattoUnitNodes M j₁ := hmono hj0_lt
    rw [gaussLobattoUnitNodes_zero M] at h01
    dsimp [c]; rw [gaussLobattoUnitNodes_zero M]; linarith
  have hcj1 : c < gaussLobattoUnitNodes M j₁ := by
    have h01 : gaussLobattoUnitNodes M 0 < gaussLobattoUnitNodes M j₁ := hmono hj0_lt
    dsimp [c]; linarith
  have hc1 : c < 1 := by
    have hj1_one : gaussLobattoUnitNodes M j₁ ≤ 1 := by
      rw [← gaussLobattoUnitNodes_last hM]; exact hmono.monotone hj1_le
    linarith
  have hq_c : 0 < q.eval c := by
    rw [hq_eval]
    refine mul_pos (mul_pos hc0 (sub_pos.mpr hc1)) (sq_pos_of_ne_zero ?_)
    rw [gaussLobattoInteriorPoly_def, Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hj1j : j₁ ≤ j := by
      change 1 ≤ j.val
      have : j.val ≠ 0 := fun hv ↦ hj0 (Fin.ext hv)
      omega
    have hc_lt_j : c < gaussLobattoUnitNodes M j := hcj1.trans_le (hmono.monotone hj1j)
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr hc_lt_j.ne
  simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one continuousOn_const (poly_eval_continuous q).continuousOn
    (fun s hs ↦ by
      rw [hq_eval]
      exact mul_nonneg (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2)) (sq_nonneg _))
    ⟨c, ⟨hc0.le, hc1.le⟩, hq_c⟩

/-- Explicit value of the Gauss–Lobatto error constant at `M = 1` (2-point trapezoidal rule):
`gaussLobattoErrorConst 1 = 1 / 12`. -/
theorem gaussLobattoErrorConst_one : gaussLobattoErrorConst 1 = 1 / 12 := by
  have hint_empty :
      (Finset.univ.erase (0 : Fin 2)).erase (Fin.last 1) = ∅ := by
    ext j; fin_cases j <;> simp
  have hpoly : gaussLobattoInteriorPoly 1 = 1 := by
    rw [gaussLobattoInteriorPoly_def, hint_empty, Finset.prod_empty]
  have hint_eq :
      ∫ s in (0 : ℝ)..1, s * (1 - s) * (gaussLobattoInteriorPoly 1).eval s ^ 2 = 1 / 6 := by
    simp_rw [hpoly, Polynomial.eval_one, one_pow, mul_one]
    let F : ℝ → ℝ := fun s ↦ s ^ 2 / 2 - s ^ 3 / 3
    have hF : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (s * (1 - s)) s := fun s _ ↦ by
      have hd := ((hasDerivAt_pow 2 s).div_const 2).sub ((hasDerivAt_pow 3 s).div_const 3)
      convert hd using 1; ring
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun s : ℝ ↦ s * (1 - s)).intervalIntegrable 0 1)
    rw [hint]
    dsimp [F]
    norm_num
  rw [gaussLobattoErrorConst_def, hint_eq]
  norm_num

private theorem gaussLobattoUnitNodes_two_one : gaussLobattoUnitNodes 2 1 = 1 / 2 := by
  have hmono : StrictMono (gaussLobattoUnitNodes 2) := strictMono_gaussLobattoUnitNodes (by omega)
  have ht0 : 0 < gaussLobattoUnitNodes 2 1 := by
    rw [← gaussLobattoUnitNodes_zero 2]; exact hmono (by decide)
  have ht1 : gaussLobattoUnitNodes 2 1 < 1 := by
    rw [← gaussLobattoUnitNodes_last (by omega : 1 ≤ 2)]; exact hmono (by decide)
  have hroot := eval_lobattoPoly_gaussLobattoUnitNodes (by omega : 1 ≤ 2) 1
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    at hroot
  have hderiv_root : (shiftedLegendreReal 2).derivative.eval (gaussLobattoUnitNodes 2 1) = 0 :=
    (mul_eq_zero.mp hroot).resolve_left (mul_pos ht0 (sub_pos.mpr ht1)).ne'
  have h2 : shiftedLegendreReal 2 = 1 - 6 * Polynomial.X + 6 * Polynomial.X ^ 2 := by
    have hc42 : Nat.choose 4 2 = 6 := by decide
    rw [shiftedLegendreReal_def]
    simp only [Polynomial.shiftedLegendre, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, map_mul, map_pow]
    norm_num [hc42]
    ring
  rw [h2] at hderiv_root
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_one,
    Polynomial.derivative_mul, Polynomial.derivative_ofNat, Polynomial.derivative_X,
    Polynomial.derivative_X_sq, zero_sub, zero_mul, mul_one, zero_add,
    Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_C, Polynomial.eval_X] at hderiv_root
  linarith

/-- Explicit value of the Gauss–Lobatto error constant at `M = 2` (3-point Simpson rule):
`gaussLobattoErrorConst 2 = 1 / 2880`. -/
theorem gaussLobattoErrorConst_two : gaussLobattoErrorConst 2 = 1 / 2880 := by
  have hint_singleton :
      (Finset.univ.erase (0 : Fin 3)).erase (Fin.last 2) = {1} := by decide
  have hpoly : gaussLobattoInteriorPoly 2 = Polynomial.X - Polynomial.C (1 / 2 : ℝ) := by
    rw [gaussLobattoInteriorPoly_def, hint_singleton, Finset.prod_singleton,
      gaussLobattoUnitNodes_two_one]
  have hint_eq :
      ∫ s in (0 : ℝ)..1, s * (1 - s) * (gaussLobattoInteriorPoly 2).eval s ^ 2 = 1 / 120 := by
    simp_rw [hpoly, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    let F : ℝ → ℝ := fun s ↦ -(s ^ 5 / 5) + s ^ 4 / 2 - 5 * s ^ 3 / 12 + s ^ 2 / 8
    have hF : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (s * (1 - s) * (s - 1 / 2) ^ 2) s := fun s _ ↦ by
      have hd := (((((hasDerivAt_pow 5 s).div_const 5).neg).add
        ((hasDerivAt_pow 4 s).div_const 2)).sub
        (((hasDerivAt_pow 3 s).const_mul 5).div_const 12)).add
        ((hasDerivAt_pow 2 s).div_const 8)
      convert hd using 1; ring
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((by fun_prop : Continuous fun s : ℝ ↦ s * (1 - s) * (s - 1 / 2) ^ 2).intervalIntegrable
        0 1)
    rw [hint]
    dsimp [F]
    norm_num
  rw [gaussLobattoErrorConst_def, hint_eq]
  norm_num

/-! ### Exact polynomial remainder formula up to degree `2M` -/

private noncomputable def lobattoWeightPoly (M : ℕ) : ℝ[X] :=
  Polynomial.X * (Polynomial.X - 1) * gaussLobattoInteriorPoly M ^ 2

private theorem monic_lobattoWeightPoly (M : ℕ) : (lobattoWeightPoly M).Monic := by
  unfold lobattoWeightPoly
  exact ((Polynomial.monic_X.mul (Polynomial.monic_X_sub_C 1)).mul
    ((monic_gaussLobattoInteriorPoly M).pow 2))

private theorem natDegree_lobattoWeightPoly {M : ℕ} (hM : 1 ≤ M) :
    (lobattoWeightPoly M).natDegree = 2 * M := by
  have h1 : (Polynomial.X - 1 : ℝ[X]).Monic := Polynomial.monic_X_sub_C 1
  have h2 : (gaussLobattoInteriorPoly M ^ 2).Monic := (monic_gaussLobattoInteriorPoly M).pow 2
  have h1_deg : (Polynomial.X - 1 : ℝ[X]).natDegree = 1 := Polynomial.natDegree_X_sub_C 1
  have h2_deg : (gaussLobattoInteriorPoly M ^ 2).natDegree = 2 * (M - 1) := by
    rw [Polynomial.natDegree_pow' (by
      rw [(monic_gaussLobattoInteriorPoly M).leadingCoeff]; norm_num),
      natDegree_gaussLobattoInteriorPoly M]
  rw [lobattoWeightPoly,
    Polynomial.natDegree_mul' (by
      rw [(Polynomial.monic_X.mul h1).leadingCoeff, h2.leadingCoeff]; norm_num),
    Polynomial.natDegree_mul' (by
      rw [Polynomial.monic_X.leadingCoeff, h1.leadingCoeff]; norm_num),
    Polynomial.natDegree_X, h1_deg, h2_deg]
  omega

private theorem eval_lobattoWeightPoly_node {M : ℕ} (hM : 1 ≤ M) (j : Fin (M + 1)) :
    (lobattoWeightPoly M).eval (gaussLobattoUnitNodes M j) = 0 := by
  have hnod : (gaussLobattoNodalPoly M).eval (gaussLobattoUnitNodes M j) = 0 := by
    rw [gaussLobattoNodalPoly_def, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  rw [gaussLobattoNodalPoly_eq hM] at hnod
  have hW : lobattoWeightPoly M =
      (Polynomial.X * (Polynomial.X - 1) * gaussLobattoInteriorPoly M) *
        gaussLobattoInteriorPoly M := by
    simp only [lobattoWeightPoly, sq, mul_assoc]
  rw [hW, Polynomial.eval_mul, hnod, zero_mul]

private theorem integral_lobattoWeightPoly (M : ℕ) :
    ∫ s in (0 : ℝ)..1, (lobattoWeightPoly M).eval s =
      -(gaussLobattoErrorConst M * ((2 * M).factorial : ℝ)) := by
  have hfun : ∀ s : ℝ, (lobattoWeightPoly M).eval s =
      -(s * (1 - s) * (gaussLobattoInteriorPoly M).eval s ^ 2) := fun s ↦ by
    simp only [lobattoWeightPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one]
    ring
  simp_rw [hfun, intervalIntegral.integral_neg]
  rw [gaussLobattoErrorConst_def]
  have hfac_ne : ((2 * M).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hfac_ne]

/-- **Exact polynomial remainder formula for Gauss–Lobatto quadrature**: for `1 ≤ M` and any
polynomial `p : ℝ[X]` of degree at most `2 * M`,
`∫ s in 0..1, p.eval s = (gaussLobattoUnitRule M).eval (fun s ↦ p.eval s) -
gaussLobattoErrorConst M * (2 * M)! * p.coeff (2 * M)`. -/
theorem integral_poly_eq_gaussLobattoUnitRule_sub {M : ℕ} (hM : 1 ≤ M) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * M) :
    ∫ s in (0 : ℝ)..1, p.eval s =
      (gaussLobattoUnitRule M).eval (fun s ↦ p.eval s) -
        gaussLobattoErrorConst M * ((2 * M).factorial : ℝ) * p.coeff (2 * M) := by
  let W : ℝ[X] := lobattoWeightPoly M
  let a : ℝ := p.coeff (2 * M)
  let q : ℝ[X] := p - Polynomial.C a * W
  have hW_monic : W.Monic := monic_lobattoWeightPoly M
  have hW_deg : W.natDegree = 2 * M := natDegree_lobattoWeightPoly hM
  have hq_deg : q.natDegree ≤ 2 * M - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    have hk_ge : 2 * M ≤ k := by omega
    rcases eq_or_lt_of_le hk_ge with rfl | hk_gt
    · have hW_coeff : W.coeff (2 * M) = 1 := by
        rw [← hW_deg, Polynomial.coeff_natDegree, hW_monic.leadingCoeff]
      simp [q, a, hW_coeff]
    · have hp_k : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hk_gt)
      have hW_k : W.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (hW_deg.le.trans_lt hk_gt)
      simp [q, hp_k, hW_k]
  have hq_exact : (gaussLobattoUnitRule M).eval (fun s ↦ q.eval s) =
      ∫ s in (0 : ℝ)..1, q.eval s :=
    isExactOfDegree_gaussLobattoUnitRule hM q hq_deg
  have hq_quad : (gaussLobattoUnitRule M).eval (fun s ↦ q.eval s) =
      (gaussLobattoUnitRule M).eval (fun s ↦ p.eval s) :=
    (gaussLobattoUnitRule M).eval_congr fun j ↦ by
      simp [q, W, gaussLobattoUnitRule_nodes, eval_lobattoWeightPoly_node hM j]
  have hp_int : ∫ s in (0 : ℝ)..1, p.eval s =
      ∫ s in (0 : ℝ)..1, (q.eval s + a * W.eval s) :=
    intervalIntegral.integral_congr fun s _ ↦ by simp [q]
  rw [hp_int, intervalIntegral.integral_add ((poly_eval_continuous q).intervalIntegrable _ _)
      (((poly_eval_continuous W).const_mul a).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, ← hq_exact, hq_quad, integral_lobattoWeightPoly M]
  ring

/-- **Specialization of the exact Gauss–Lobatto polynomial remainder formula to `s ^ (2 * M)`**:
for `1 ≤ M`, `∫ s in 0..1, s ^ (2 * M) = ∑ i, w_i * t_i ^ (2 * M) - gaussLobattoErrorConst M *
(2 * M)!`. -/
theorem integral_pow_two_mul_eq_gaussLobattoUnitRule {M : ℕ} (hM : 1 ≤ M) :
    ∫ s in (0 : ℝ)..1, s ^ (2 * M) =
      (∑ i : Fin (M + 1),
          (gaussLobattoUnitRule M).weights i * (gaussLobattoUnitNodes M i) ^ (2 * M)) -
        gaussLobattoErrorConst M * ((2 * M).factorial : ℝ) := by
  have hp := integral_poly_eq_gaussLobattoUnitRule_sub hM
    (p := (Polynomial.X : ℝ[X]) ^ (2 * M)) (by simp)
  simpa [UnitRule.eval_apply, smul_eq_mul, gaussLobattoUnitRule_nodes] using hp

/-! ### Smooth $C^{2M}([0, 1])$ Gauss–Lobatto remainder theorem -/

/-- An `(M + 1)`-point unit quadrature rule `Q` has a Gauss–Lobatto remainder with constant
`c ≥ 0` if every `C^{2M}([0, 1])` function `f` satisfies
`∫ s in 0..1, f s = Q.eval f - c * iteratedDerivWithin (2 * M) f (Set.Icc 0 1) ξ`
for some `ξ ∈ [0, 1]`. -/
def HasLobattoRemainder {M : ℕ} (Q : UnitRule (M + 1)) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ f : ℝ → ℝ, ContDiffOn ℝ (2 * M) f (Set.Icc 0 1) →
    ∃ ξ ∈ Set.Icc (0 : ℝ) 1,
      ∫ s in (0 : ℝ)..1, f s = Q.eval f - c * iteratedDerivWithin (2 * M) f (Set.Icc 0 1) ξ

theorem hasLobattoRemainder_def {M : ℕ} (Q : UnitRule (M + 1)) (c : ℝ) :
    HasLobattoRemainder Q c =
      (0 ≤ c ∧ ∀ f : ℝ → ℝ, ContDiffOn ℝ (2 * M) f (Set.Icc 0 1) →
        ∃ ξ ∈ Set.Icc (0 : ℝ) 1,
          ∫ s in (0 : ℝ)..1, f s =
            Q.eval f - c * iteratedDerivWithin (2 * M) f (Set.Icc 0 1) ξ) := by rfl

@[simp, grind =]
theorem hasLobattoRemainder_iff {M : ℕ} (Q : UnitRule (M + 1)) (c : ℝ) :
    HasLobattoRemainder Q c ↔
      0 ≤ c ∧ ∀ f : ℝ → ℝ, ContDiffOn ℝ (2 * M) f (Set.Icc 0 1) →
        ∃ ξ ∈ Set.Icc (0 : ℝ) 1,
          ∫ s in (0 : ℝ)..1, f s =
            Q.eval f - c * iteratedDerivWithin (2 * M) f (Set.Icc 0 1) ξ := Iff.rfl

/-- Any rule satisfying `HasLobattoRemainder` with `1 ≤ M` integrates polynomials of degree at most
`2 * M - 1` exactly. -/
theorem hasLobattoRemainder_isExactOfDegree {M : ℕ} {Q : UnitRule (M + 1)} {c : ℝ}
    (hM : 1 ≤ M) (hR : HasLobattoRemainder Q c) : Q.IsExactOfDegree (2 * M - 1) := by
  intro p hp
  have hp_lt : p.natDegree < 2 * M := by omega
  obtain ⟨ξ, hξ, heq⟩ :=
    ((hasLobattoRemainder_iff Q c).mp hR).2 (fun s ↦ p.eval s) (poly_eval_contDiff p _).contDiffOn
  rw [iteratedDerivWithin_poly_eval zero_lt_one (2 * M) p hξ,
    Polynomial.iterate_derivative_eq_zero hp_lt, Polynomial.eval_zero, mul_zero, sub_zero] at heq
  exact heq.symm

/-- Any rule satisfying `HasLobattoRemainder c` satisfies
`∫ s in 0..1, s ^ (2 * M) = ∑ i, Q.weights i * Q.nodes i ^ (2 * M) - c * (2 * M)!`. -/
theorem hasLobattoRemainder_integral_pow_two_mul {M : ℕ} {Q : UnitRule (M + 1)} {c : ℝ}
    (hR : HasLobattoRemainder Q c) :
    ∫ s in (0 : ℝ)..1, s ^ (2 * M) =
      (∑ i : Fin (M + 1), Q.weights i * Q.nodes i ^ (2 * M)) - c * ((2 * M).factorial : ℝ) := by
  let p : ℝ[X] := (Polynomial.X : ℝ[X]) ^ (2 * M)
  obtain ⟨ξ, hξ, heq⟩ :=
    ((hasLobattoRemainder_iff Q c).mp hR).2 (fun s ↦ p.eval s) (poly_eval_contDiff p _).contDiffOn
  have hderiv : iteratedDerivWithin (2 * M) (fun s ↦ p.eval s) (Set.Icc 0 1) ξ =
      ((2 * M).factorial : ℝ) := by
    rw [iteratedDerivWithin_poly_eval zero_lt_one (2 * M) p hξ]
    exact eval_iterate_derivative_of_monic (Polynomial.monic_X_pow (2 * M)) (by simp) ξ
  have hp_eval : (fun s : ℝ ↦ p.eval s) = fun s ↦ s ^ (2 * M) := funext fun s ↦ by simp [p]
  rw [hderiv, hp_eval, UnitRule.eval_apply] at heq
  simpa only [smul_eq_mul] using heq

private theorem eval_derivative_gaussLobattoNodalPoly_ne_zero {M : ℕ} (j : Fin (M + 1)) :
    (gaussLobattoNodalPoly M).derivative.eval (gaussLobattoUnitNodes M j) ≠ 0 := by
  classical
  let ξ := gaussLobattoUnitNodes M
  have hξ_inj : Function.Injective ξ := injective_gaussLobattoUnitNodes M
  rw [gaussLobattoNodalPoly_def, Polynomial.derivative_prod_finset]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
    mul_one, Polynomial.eval_finsetSum, Polynomial.eval_prod]
  rw [Finset.sum_eq_single j]
  · refine Finset.prod_ne_zero_iff.mpr fun b hb ↦ ?_
    have hbj : b ≠ j := (Finset.mem_erase.mp hb).1
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr fun heq ↦ hbj (hξ_inj heq).symm
  · intro a _ haj
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨haj.symm, Finset.mem_univ j⟩) ?_
    simp
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private theorem eval_derivative_gaussLobattoInteriorPoly_sq_eq_zero {M : ℕ}
    (j : Fin (M + 1)) (hj0 : j ≠ 0) (hj_last : j ≠ Fin.last M) :
    (gaussLobattoInteriorPoly M ^ 2).derivative.eval (gaussLobattoUnitNodes M j) = 0 := by
  have hj_mem : j ∈ (Finset.univ.erase (0 : Fin (M + 1))).erase (Fin.last M) :=
    Finset.mem_erase.mpr ⟨hj_last, Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩⟩
  have hq0 : (gaussLobattoInteriorPoly M).eval (gaussLobattoUnitNodes M j) = 0 := by
    rw [gaussLobattoInteriorPoly_def, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hj_mem (by simp)
  simp only [sq, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, hq0,
    mul_zero, zero_mul, add_zero]

private theorem exists_pointwise_lobatto_remainder {M : ℕ} (hM : 1 ≤ M) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (2 * M) f (Set.Icc 0 1)) (H : ℝ[X])
    (hH_deg : H.natDegree ≤ 2 * M - 1)
    (hH_node : ∀ j : Fin (M + 1),
      H.eval (gaussLobattoUnitNodes M j) = f (gaussLobattoUnitNodes M j))
    (hH_deriv : ∀ k : Fin (M - 1),
      H.derivative.eval (gaussLobattoUnitNodes M ⟨k.1 + 1, by omega⟩) =
        derivWithin f (Set.Icc 0 1) (gaussLobattoUnitNodes M ⟨k.1 + 1, by omega⟩))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ht_ne : ∀ j : Fin (M + 1), t ≠ gaussLobattoUnitNodes M j) :
    ∃ η ∈ Set.Icc (0 : ℝ) 1,
      f t - H.eval t =
        iteratedDerivWithin (2 * M) f (Set.Icc 0 1) η / ((2 * M).factorial : ℝ) *
          (lobattoWeightPoly M).eval t := by
  classical
  let ξ := gaussLobattoUnitNodes M
  let ζ : Fin (M - 1) → ℝ := fun k ↦ ξ ⟨k.1 + 1, by omega⟩
  let W : ℝ[X] := lobattoWeightPoly M
  let g : ℝ → ℝ := fun s ↦ (f s - H.eval s) * W.eval t - (f t - H.eval t) * W.eval s
  have hξ_mono : StrictMono ξ := strictMono_gaussLobattoUnitNodes hM
  have hξ_inj : Function.Injective ξ := hξ_mono.injective
  have hξ_mem : ∀ j, ξ j ∈ Set.Icc (0 : ℝ) 1 := gaussLobattoUnitNodes_mem_Icc M
  let pts : Finset ℝ := insert t (Finset.univ.image ξ)
  have ht_nm : t ∉ Finset.univ.image ξ := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun j hj ↦ ht_ne j hj.symm
  have hcard : pts.card = M + 2 := by
    rw [Finset.card_insert_of_notMem ht_nm, Finset.card_image_of_injective _ hξ_inj,
      Finset.card_univ, Fintype.card_fin]
  let xEmb := pts.orderEmbOfFin hcard
  let x : Fin (M + 2) → ℝ := xEmb
  have hx_pts : ∀ i, x i ∈ pts := fun i ↦ pts.orderEmbOfFin_mem hcard i
  have hx_mem : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    rcases Finset.mem_insert.mp (hx_pts i) with hEq | hIm
    · exact hEq ▸ ht
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hIm; exact hj ▸ hξ_mem j
  have hx_zero : ∀ i, g (x i) = 0 := fun i ↦ by
    rcases Finset.mem_insert.mp (hx_pts i) with hEq | hIm
    · simp [g, hEq]
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hIm
      rw [← hj]
      simp [g, ξ, W, hH_node j, eval_lobattoWeightPoly_node hM j]
  have hg_smooth : ContDiffOn ℝ (2 * M) g (Set.Icc 0 1) :=
    ((hf.sub (poly_eval_contDiff H _).contDiffOn).mul contDiffOn_const).sub
      (contDiffOn_const.mul (poly_eval_contDiff W _).contDiffOn)
  have hrolle : ∀ i : Fin (M + 1),
      ∃ y ∈ Set.Ioo (x i.castSucc) (x i.succ), deriv g y = 0 := fun i ↦
    exists_deriv_eq_zero (xEmb.strictMono Fin.castSucc_lt_succ)
      (hg_smooth.continuousOn.mono
        (Set.Icc_subset_Icc (hx_mem i.castSucc).1 (hx_mem i.succ).2))
      ((hx_zero i.castSucc).trans (hx_zero i.succ).symm)
  choose y hy_mem hy_deriv using hrolle
  have hy_mono : StrictMono y := fun i j hij ↦
    (hy_mem i).2.trans
      ((xEmb.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans_lt (hy_mem j).1)
  have hy_Ioo : ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦
    ⟨lt_of_le_of_lt (hx_mem i.castSucc).1 (hy_mem i).1,
     lt_of_lt_of_le (hy_mem i).2 (hx_mem i.succ).2⟩
  have hx_surj : Finset.univ.image x = pts :=
    Finset.eq_of_subset_of_card_le
      (fun z hz ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz; exact hx_pts i)
      (by rw [Finset.card_image_of_injective _ xEmb.injective, Finset.card_univ, Fintype.card_fin,
        hcard])
  have hy_nm_pts : ∀ i, y i ∉ pts := fun i hy_in ↦ by
    rw [← hx_surj, Finset.mem_image] at hy_in
    obtain ⟨m, -, hm⟩ := hy_in
    have h1 : i.castSucc < m :=
      xEmb.strictMono.lt_iff_lt.mp (by simpa [x, hm] using (hy_mem i).1)
    have h2 : m < i.succ :=
      xEmb.strictMono.lt_iff_lt.mp (by simpa [x, hm] using (hy_mem i).2)
    change i.val < m.val at h1
    change m.val < i.val + 1 at h2
    omega
  have hζ_Ioo : ∀ k : Fin (M - 1), ζ k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ by
    have hlt0 : (0 : Fin (M + 1)) < ⟨k.1 + 1, by omega⟩ := by simp [Fin.lt_def]
    have hlt1 : (⟨k.1 + 1, by omega⟩ : Fin (M + 1)) < Fin.last M := by
      simp [Fin.lt_def]; omega
    exact ⟨by rw [← gaussLobattoUnitNodes_zero M]; exact hξ_mono hlt0,
      by rw [← gaussLobattoUnitNodes_last hM]; exact hξ_mono hlt1⟩
  have hζ_inj : Function.Injective ζ := fun k₁ k₂ hk ↦ by
    have := hξ_inj hk
    exact Fin.ext (by have hv := congrArg Fin.val this; dsimp at hv; omega)
  have hζ_deriv : ∀ k : Fin (M - 1), derivWithin g (Set.Icc 0 1) (ζ k) = 0 := fun k ↦ by
    have hk_Ioo := hζ_Ioo k
    have hnhds : Set.Icc (0 : ℝ) 1 ∈ nhds (ζ k) := Icc_mem_nhds hk_Ioo.1 hk_Ioo.2
    have hf_diffOn : DifferentiableOn ℝ f (Set.Icc 0 1) :=
      hf.differentiableOn (by norm_cast; omega)
    have hf_diffAt : DifferentiableAt ℝ f (ζ k) :=
      (hf_diffOn (ζ k) (Set.Ioo_subset_Icc_self hk_Ioo)).differentiableAt hnhds
    have hf_hasDeriv : HasDerivAt f (derivWithin f (Set.Icc 0 1) (ζ k)) (ζ k) := by
      rw [derivWithin_of_mem_nhds hnhds]
      exact hf_diffAt.hasDerivAt
    have hg_hasDeriv :
        HasDerivAt g ((derivWithin f (Set.Icc 0 1) (ζ k) - H.derivative.eval (ζ k)) * W.eval t -
          (f t - H.eval t) * W.derivative.eval (ζ k)) (ζ k) :=
      ((hf_hasDeriv.sub (H.hasDerivAt (ζ k))).mul_const _).sub
        ((W.hasDerivAt (ζ k)).const_mul _)
    have hW_deriv : W.derivative.eval (ζ k) = 0 := by
      have hj0 : (⟨k.1 + 1, by omega⟩ : Fin (M + 1)) ≠ 0 := fun h ↦ by
        have hv := congrArg Fin.val h; simp at hv
      have hj_last : (⟨k.1 + 1, by omega⟩ : Fin (M + 1)) ≠ Fin.last M := fun h ↦ by
        have hv := congrArg Fin.val h; simp at hv; omega
      have hq2_zero : (gaussLobattoInteriorPoly M ^ 2).eval (ζ k) = 0 := by
        have hj_mem : (⟨k.1 + 1, by omega⟩ : Fin (M + 1)) ∈
            (Finset.univ.erase (0 : Fin (M + 1))).erase (Fin.last M) :=
          Finset.mem_erase.mpr ⟨hj_last, Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ _⟩⟩
        have hq0 : (gaussLobattoInteriorPoly M).eval (ζ k) = 0 := by
          rw [gaussLobattoInteriorPoly_def, Polynomial.eval_prod]
          exact Finset.prod_eq_zero hj_mem (by simp [ζ, ξ])
        simp [hq0]
      have hq2_deriv : (gaussLobattoInteriorPoly M ^ 2).derivative.eval (ζ k) = 0 :=
        eval_derivative_gaussLobattoInteriorPoly_sq_eq_zero ⟨k.1 + 1, by omega⟩ hj0 hj_last
      simp only [W, lobattoWeightPoly, Polynomial.derivative_mul, Polynomial.eval_add,
        Polynomial.eval_mul, hq2_zero, hq2_deriv, mul_zero, add_zero]
    rw [hH_deriv k, hW_deriv, sub_self, zero_mul, mul_zero, sub_zero] at hg_hasDeriv
    rw [derivWithin_of_mem_nhds hnhds, hg_hasDeriv.deriv]
  let S₂ : Finset ℝ := Finset.univ.image y ∪ Finset.univ.image ζ
  have hdisj : Disjoint (Finset.univ.image y) (Finset.univ.image ζ) := by
    rw [Finset.disjoint_left]
    intro z hzy hzζ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hzy
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hzζ
    have hmem_pts : y i ∈ pts := by
      rw [← hk]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem ξ (Finset.mem_univ _))
    exact hy_nm_pts i hmem_pts
  have hcard₂ : S₂.card = (2 * M - 1) + 1 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hy_mono.injective,
      Finset.card_image_of_injective _ hζ_inj, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    omega
  let zEmb := S₂.orderEmbOfFin hcard₂
  let z : Fin ((2 * M - 1) + 1) → ℝ := zEmb
  have hz_mem : ∀ r, z r ∈ Set.Icc (0 : ℝ) 1 := fun r ↦ by
    have hz_in : z r ∈ S₂ := S₂.orderEmbOfFin_mem hcard₂ r
    rcases Finset.mem_union.mp hz_in with hz_y | hz_ζ
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hz_y
      exact hi ▸ Set.Ioo_subset_Icc_self (hy_Ioo i)
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hz_ζ
      exact hk ▸ Set.Ioo_subset_Icc_self (hζ_Ioo k)
  have hz_zero : ∀ r, derivWithin g (Set.Icc 0 1) (z r) = 0 := fun r ↦ by
    have hz_in : z r ∈ S₂ := S₂.orderEmbOfFin_mem hcard₂ r
    rcases Finset.mem_union.mp hz_in with hz_y | hz_ζ
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hz_y
      rw [← hi, derivWithin_of_mem_nhds (Icc_mem_nhds (hy_Ioo i).1 (hy_Ioo i).2), hy_deriv i]
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hz_ζ
      rw [← hk]; exact hζ_deriv k
  have hg_smooth_succ : ContDiffOn ℝ ((2 * M - 1 : ℕ) + 1 : ℕ) g (Set.Icc 0 1) := by
    rw [show (2 * M - 1 : ℕ) + 1 = 2 * M by omega]; exact hg_smooth
  obtain ⟨η, hη_mem, hη_zero⟩ := exists_iteratedDerivWithin_eq_zero_of_strictMono_zeros zero_lt_one
    (hg_smooth_succ.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_cast)) z zEmb.strictMono
    hz_mem hz_zero
  rw [← iteratedDerivWithin_succ', show (2 * M - 1 : ℕ) + 1 = 2 * M by omega] at hη_zero
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hH_cd : ContDiffWithinAt ℝ (2 * M) (fun s ↦ H.eval s) (Set.Icc 0 1) η :=
    (poly_eval_contDiff H _).contDiffWithinAt
  have hW_cd : ContDiffWithinAt ℝ (2 * M) (fun s ↦ W.eval s) (Set.Icc 0 1) η :=
    (poly_eval_contDiff W _).contDiffWithinAt
  have hg_split : iteratedDerivWithin (2 * M) g (Set.Icc 0 1) η =
      iteratedDerivWithin (2 * M) (fun s ↦ (f s - H.eval s) * W.eval t) (Set.Icc 0 1) η -
      iteratedDerivWithin (2 * M) (fun s ↦ (f t - H.eval t) * W.eval s) (Set.Icc 0 1) η :=
    iteratedDerivWithin_sub hη_mem hu (((hf η hη_mem).sub hH_cd).mul contDiffWithinAt_const)
      (contDiffWithinAt_const.mul hW_cd)
  have hfp_sub : iteratedDerivWithin (2 * M) (fun s ↦ f s - H.eval s) (Set.Icc 0 1) η =
      iteratedDerivWithin (2 * M) f (Set.Icc 0 1) η -
        iteratedDerivWithin (2 * M) (fun s ↦ H.eval s) (Set.Icc 0 1) η :=
    iteratedDerivWithin_sub hη_mem hu (hf η hη_mem) hH_cd
  have hH_lt : H.natDegree < 2 * M := by omega
  rw [hg_split, iteratedDerivWithin_mul_const_field, iteratedDerivWithin_const_mul_field, hfp_sub,
    iteratedDerivWithin_poly_eval zero_lt_one (2 * M) H hη_mem,
    iteratedDerivWithin_poly_eval zero_lt_one (2 * M) W hη_mem,
    Polynomial.iterate_derivative_eq_zero hH_lt, Polynomial.eval_zero, sub_zero,
    eval_iterate_derivative_of_monic (monic_lobattoWeightPoly M) (natDegree_lobattoWeightPoly hM),
    sub_eq_zero] at hη_zero
  have hfac_pos : (0 : ℝ) < ((2 * M).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  refine ⟨η, hη_mem, ?_⟩
  field_simp [hfac_pos.ne']
  linarith

/-- **Smooth $C^{2M}([0, 1])$ Gauss–Lobatto quadrature remainder theorem**: for every `1 ≤ M` and
every `f : ℝ → ℝ` with `ContDiffOn ℝ (2 * M) f (Set.Icc 0 1)`, there exists `ξ ∈ [0, 1]` such that
`∫ s in 0..1, f s = (gaussLobattoUnitRule M).eval f - gaussLobattoErrorConst M *
iteratedDerivWithin (2 * M) f (Set.Icc 0 1) ξ`. -/
theorem hasLobattoRemainder_gaussLobattoUnitRule {M : ℕ} (hM : 1 ≤ M) :
    HasLobattoRemainder (gaussLobattoUnitRule M) (gaussLobattoErrorConst M) := by
  classical
  refine ⟨gaussLobattoErrorConst_nonneg M, fun f hf ↦ ?_⟩
  let ξₙ := gaussLobattoUnitNodes M
  let ζ : Fin (M - 1) → ℝ := fun k ↦ ξₙ ⟨k.1 + 1, by omega⟩
  let ω : ℝ[X] := gaussLobattoNodalPoly M
  let L : ℝ[X] := Lagrange.interpolate Finset.univ ξₙ (fun j ↦ f (ξₙ j))
  let u : ℝ[X] := Lagrange.interpolate Finset.univ ζ
    (fun k ↦ (derivWithin f (Set.Icc 0 1) (ζ k) - L.derivative.eval (ζ k)) /
      ω.derivative.eval (ζ k))
  let H : ℝ[X] := L + ω * u
  have hξ_inj : Function.Injective ξₙ := injective_gaussLobattoUnitNodes M
  have hζ_inj : Function.Injective ζ := fun k₁ k₂ hk ↦ by
    have := hξ_inj hk
    exact Fin.ext (by have hv := congrArg Fin.val this; dsimp at hv; omega)
  have hL_deg : L.natDegree ≤ M := by
    have hlt := Lagrange.degree_interpolate_lt (s := Finset.univ) (r := fun j ↦ f (ξₙ j))
      hξ_inj.injOn
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    rcases eq_or_ne L 0 with h0 | hne
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree hne] at hlt
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
  have hωu_deg : (ω * u).natDegree ≤ 2 * M - 1 := by
    rcases eq_or_ne u 0 with hu0 | hu_ne
    · simp [hu0]
    · have hu_lt := Lagrange.degree_interpolate_lt (s := Finset.univ)
        (r := fun k ↦ (derivWithin f (Set.Icc 0 1) (ζ k) - L.derivative.eval (ζ k)) /
          ω.derivative.eval (ζ k)) hζ_inj.injOn
      rw [Finset.card_univ, Fintype.card_fin, Polynomial.degree_eq_natDegree hu_ne] at hu_lt
      have hu_deg : u.natDegree ≤ M - 2 := by
        have : u.natDegree < M - 1 := WithBot.coe_lt_coe.mp hu_lt
        omega
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [natDegree_gaussLobattoNodalPoly M]
      have hM2 : 2 ≤ M := by
        by_contra hlt
        have hM1 : M = 1 := by omega
        subst hM1
        have hu0 : u = 0 := by simp [u, Finset.univ_eq_empty]
        exact hu_ne hu0
      omega
  have hH_deg : H.natDegree ≤ 2 * M - 1 :=
    (Polynomial.natDegree_add_le L (ω * u)).trans (max_le (by omega) hωu_deg)
  have hω_root : ∀ j : Fin (M + 1), ω.eval (ξₙ j) = 0 := fun j ↦ by
    dsimp only [ω]
    rw [gaussLobattoNodalPoly_def, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [ξₙ])
  have hH_node : ∀ j : Fin (M + 1), H.eval (ξₙ j) = f (ξₙ j) := fun j ↦ by
    simp only [H, Polynomial.eval_add, Polynomial.eval_mul, hω_root j, zero_mul, add_zero]
    exact Lagrange.eval_interpolate_at_node _ hξ_inj.injOn (Finset.mem_univ j)
  have hH_deriv : ∀ k : Fin (M - 1),
      H.derivative.eval (ζ k) = derivWithin f (Set.Icc 0 1) (ζ k) := fun k ↦ by
    have hω_deriv_ne : ω.derivative.eval (ζ k) ≠ 0 :=
      eval_derivative_gaussLobattoNodalPoly_ne_zero ⟨k.1 + 1, by omega⟩
    have hω_k : ω.eval (ζ k) = 0 := hω_root ⟨k.1 + 1, by omega⟩
    have hu_eval : u.eval (ζ k) =
        (derivWithin f (Set.Icc 0 1) (ζ k) - L.derivative.eval (ζ k)) /
          ω.derivative.eval (ζ k) :=
      Lagrange.eval_interpolate_at_node _ hζ_inj.injOn (Finset.mem_univ k)
    simp only [H, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.eval_add,
      Polynomial.eval_mul, hω_k, zero_mul, add_zero, hu_eval]
    field_simp [hω_deriv_ne]
    ring
  let h2M : ℝ → ℝ := iteratedDerivWithin (2 * M) f (Set.Icc 0 1)
  have h2M_cont : ContinuousOn h2M (Set.Icc 0 1) :=
    hf.continuousOn_iteratedDerivWithin rfl.le (uniqueDiffOn_Icc zero_lt_one)
  have hIcc_ne : (Set.Icc (0 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr zero_le_one
  obtain ⟨x_min, hx_min, h_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne h2M_cont
  obtain ⟨x_max, hx_max, h_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne h2M_cont
  let φ : ℝ → ℝ := fun s ↦ s * (1 - s) * (gaussLobattoInteriorPoly M).eval s ^ 2
  have hφ_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ s := fun s hs ↦
    mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) (sq_nonneg _)
  have hW_neg : ∀ s : ℝ, (lobattoWeightPoly M).eval s = -φ s := fun s ↦ by
    simp only [lobattoWeightPoly, φ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one]
    ring
  have hfac_pos : (0 : ℝ) < ((2 * M).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpt_bounds : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      -(h2M x_max / ((2 * M).factorial : ℝ)) * φ t ≤ f t - H.eval t ∧
        f t - H.eval t ≤ -(h2M x_min / ((2 * M).factorial : ℝ)) * φ t := fun t ht ↦ by
    by_cases hhit : ∃ j : Fin (M + 1), t = ξₙ j
    · obtain ⟨j, rfl⟩ := hhit
      have hW0 : (lobattoWeightPoly M).eval (ξₙ j) = 0 := eval_lobattoWeightPoly_node hM j
      have hφ0 : φ (ξₙ j) = 0 := by linarith [hW_neg (ξₙ j)]
      rw [hH_node j, sub_self, hφ0, mul_zero, mul_zero]
      exact ⟨le_rfl, le_rfl⟩
    · push Not at hhit
      obtain ⟨η, hη_mem, hη_eq⟩ :=
        exists_pointwise_lobatto_remainder hM hf H hH_deg hH_node hH_deriv ht hhit
      rw [hW_neg t] at hη_eq
      have h_le : h2M x_min ≤ h2M η := h_min hη_mem
      have h_ge : h2M η ≤ h2M x_max := h_max hη_mem
      have hφt := hφ_nonneg t ht
      constructor
      · rw [hη_eq]
        nlinarith [div_le_div_of_nonneg_right h_ge hfac_pos.le]
      · rw [hη_eq]
        nlinarith [div_le_div_of_nonneg_right h_le hfac_pos.le]
  have hf_int : IntervalIntegrable f MeasureTheory.volume 0 1 :=
    hf.continuousOn.intervalIntegrable_of_Icc zero_le_one
  have hH_int : IntervalIntegrable (fun s ↦ H.eval s) MeasureTheory.volume 0 1 :=
    (poly_eval_continuous H).intervalIntegrable 0 1
  have hφ_int : IntervalIntegrable φ MeasureTheory.volume 0 1 := by
    have hcont : Continuous φ := by
      rw [show φ = fun s ↦ -(lobattoWeightPoly M).eval s from funext fun s ↦ by linarith [hW_neg s]]
      exact (poly_eval_continuous (lobattoWeightPoly M)).neg
    exact hcont.intervalIntegrable 0 1
  have hint_lower : -(h2M x_max * gaussLobattoErrorConst M) ≤
      (∫ s in (0 : ℝ)..1, f s) - (gaussLobattoUnitRule M).eval f := by
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      (hφ_int.const_mul (-(h2M x_max / ((2 * M).factorial : ℝ)))) (hf_int.sub hH_int)
      fun t ht ↦ (hpt_bounds t ht).1
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hf_int hH_int,
      ← isExactOfDegree_gaussLobattoUnitRule hM H hH_deg,
      (gaussLobattoUnitRule M).eval_congr hH_node] at hmono
    have hconst_eq : -(h2M x_max / ((2 * M).factorial : ℝ)) * ∫ s in (0 : ℝ)..1, φ s =
        -(h2M x_max * gaussLobattoErrorConst M) := by
      rw [gaussLobattoErrorConst_def]
      change -(h2M x_max / ((2 * M).factorial : ℝ)) * ∫ s in (0 : ℝ)..1, φ s =
        -(h2M x_max * ((∫ s in (0 : ℝ)..1, φ s) / ((2 * M).factorial : ℝ)))
      ring
    linarith
  have hint_upper : (∫ s in (0 : ℝ)..1, f s) - (gaussLobattoUnitRule M).eval f ≤
      -(h2M x_min * gaussLobattoErrorConst M) := by
    have hmono := intervalIntegral.integral_mono_on zero_le_one (hf_int.sub hH_int)
      (hφ_int.const_mul (-(h2M x_min / ((2 * M).factorial : ℝ))))
      fun t ht ↦ (hpt_bounds t ht).2
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hf_int hH_int,
      ← isExactOfDegree_gaussLobattoUnitRule hM H hH_deg,
      (gaussLobattoUnitRule M).eval_congr hH_node] at hmono
    have hconst_eq : -(h2M x_min / ((2 * M).factorial : ℝ)) * ∫ s in (0 : ℝ)..1, φ s =
        -(h2M x_min * gaussLobattoErrorConst M) := by
      rw [gaussLobattoErrorConst_def]
      change -(h2M x_min / ((2 * M).factorial : ℝ)) * ∫ s in (0 : ℝ)..1, φ s =
        -(h2M x_min * ((∫ s in (0 : ℝ)..1, φ s) / ((2 * M).factorial : ℝ)))
      ring
    linarith
  let c := gaussLobattoErrorConst M
  have hc_pos : 0 < c := gaussLobattoErrorConst_pos hM
  let target : ℝ := ((gaussLobattoUnitRule M).eval f - ∫ s in (0 : ℝ)..1, f s) / c
  have htarget_mem : target ∈ Set.uIcc (h2M x_min) (h2M x_max) := by
    refine Set.Icc_subset_uIcc ⟨?_, ?_⟩
    · rw [le_div_iff₀ hc_pos]; linarith
    · rw [div_le_iff₀ hc_pos]; linarith
  have hivt := intermediate_value_uIcc (h2M_cont.mono (Set.uIcc_subset_Icc hx_min hx_max))
    htarget_mem
  obtain ⟨ξ, hξ_uIcc, hξ_eq⟩ := hivt
  refine ⟨ξ, Set.uIcc_subset_Icc hx_min hx_max hξ_uIcc, ?_⟩
  change h2M ξ = target at hξ_eq
  have hc_eq : c * h2M ξ = (gaussLobattoUnitRule M).eval f - ∫ s in (0 : ℝ)..1, f s := by
    rw [hξ_eq]
    dsimp [target]
    field_simp [hc_pos.ne']
  change c * iteratedDerivWithin (2 * M) f (Set.Icc 0 1) ξ =
    (gaussLobattoUnitRule M).eval f - ∫ s in (0 : ℝ)..1, f s at hc_eq
  linarith

/-! ### Leading-term splitting and $L^2([0, 1])$ bound -/

private theorem coeff_sq_two_mul_of_mem_degreeLT {M : ℕ} {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLT ℝ (M + 1)) :
    (p ^ 2).coeff (2 * M) = p.coeff M ^ 2 := by
  have hp_deg : p.natDegree ≤ M := by
    rw [Polynomial.mem_degreeLT] at hp
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · rw [Polynomial.degree_eq_natDegree hp0] at hp
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hp)
  rw [sq, Polynomial.coeff_mul, Finset.sum_eq_single (M, M)]
  · rw [sq]
  · intro x hx hx_ne
    rw [Finset.mem_antidiagonal] at hx
    have hgt : M < x.1 ∨ M < x.2 := by
      by_contra hle
      push Not at hle
      apply hx_ne
      ext <;> omega
    rcases hgt with h1 | h2
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp_deg.trans_lt h1), zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp_deg.trans_lt h2), mul_zero]
  · intro hm; exact (hm (Finset.mem_antidiagonal.mpr (two_mul M).symm)).elim

/-- **Leading-term splitting identity for $L^2$ polynomial integration**: for `1 ≤ M`, any rule `Q`
with `HasLobattoRemainder Q c`, and any polynomial `p` of degree at most `M`,
`∫ s in 0..1, p.eval s ^ 2 = ∑ i, Q.weights i * (p.eval (Q.nodes i) ^ 2 -
p.coeff M ^ 2 * Q.nodes i ^ (2 * M)) + ∫ s in 0..1, p.coeff M ^ 2 * s ^ (2 * M)`. -/
theorem lobatto_integral_sq_eq_sum_add_integral {M : ℕ} (hM : 1 ≤ M) {Q : UnitRule (M + 1)}
    {c : ℝ} (hR : HasLobattoRemainder Q c) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLT ℝ (M + 1)) :
    ∫ s in (0 : ℝ)..1, p.eval s ^ 2 =
      (∑ i : Fin (M + 1),
          Q.weights i * (p.eval (Q.nodes i) ^ 2 - p.coeff M ^ 2 * Q.nodes i ^ (2 * M))) +
        ∫ s in (0 : ℝ)..1, p.coeff M ^ 2 * s ^ (2 * M) := by
  have hp_deg : p.natDegree ≤ M := by
    rw [Polynomial.mem_degreeLT] at hp
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · rw [Polynomial.degree_eq_natDegree hp0] at hp
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hp)
  let q : ℝ[X] := p ^ 2 - Polynomial.C (p.coeff M ^ 2) * Polynomial.X ^ (2 * M)
  have hq_deg : q.natDegree ≤ 2 * M - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    have hk_ge : 2 * M ≤ k := by omega
    rcases eq_or_lt_of_le hk_ge with rfl | hk_gt
    · simp only [q, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, ↓reduceIte,
        coeff_sq_two_mul_of_mem_degreeLT hp, sub_self]
    · have hp2_deg : (p ^ 2).natDegree ≤ 2 * M :=
        Polynomial.natDegree_pow_le.trans (by omega)
      have hp2_k : (p ^ 2).coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (hp2_deg.trans_lt hk_gt)
      simp only [q, Polynomial.coeff_sub, hp2_k, Polynomial.coeff_C_mul_X_pow, hk_gt.ne',
        ↓reduceIte, sub_zero]
  have hq_exact : Q.eval (fun s ↦ q.eval s) = ∫ s in (0 : ℝ)..1, q.eval s :=
    (hasLobattoRemainder_isExactOfDegree hM hR) q hq_deg
  have hp_split : ∀ s : ℝ, p.eval s ^ 2 = q.eval s + p.coeff M ^ 2 * s ^ (2 * M) := fun s ↦ by
    simp [q]
  simp_rw [hp_split]
  rw [intervalIntegral.integral_add (poly_eval_continuous q |>.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s : ℝ ↦ p.coeff M ^ 2 * s ^ (2 * M)).intervalIntegrable _ _),
    ← hq_exact]
  congr 1
  simp [q, UnitRule.eval_apply, smul_eq_mul]

/-- **Gauss–Lobatto $L^2$ error splitting inequality**: for `1 ≤ M`, under `Q.IsPositive`,
`HasLobattoRemainder Q c`, and `|p(Q.nodes i)| ≤ 1`,
`∫ s in 0..1, p.eval s ^ 2 ≤ 1 - p.coeff M ^ 2 * ∑ i, Q.weights i * Q.nodes i ^ (2 * M) +
∫ s in 0..1, p.coeff M ^ 2 * s ^ (2 * M)`. -/
theorem lobatto_integral_sq_le_sub_sum_add_integral {M : ℕ} (hM : 1 ≤ M) {Q : UnitRule (M + 1)}
    {c : ℝ} (hpos : Q.IsPositive) (hR : HasLobattoRemainder Q c) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLT ℝ (M + 1)) (hmax : ∀ i : Fin (M + 1), |p.eval (Q.nodes i)| ≤ 1) :
    ∫ s in (0 : ℝ)..1, p.eval s ^ 2 ≤
      1 - p.coeff M ^ 2 * (∑ i : Fin (M + 1), Q.weights i * Q.nodes i ^ (2 * M)) +
        ∫ s in (0 : ℝ)..1, p.coeff M ^ 2 * s ^ (2 * M) := by
  rw [lobatto_integral_sq_eq_sum_add_integral hM hR hp]
  have hsum_split :
      ∑ i : Fin (M + 1),
          Q.weights i * (p.eval (Q.nodes i) ^ 2 - p.coeff M ^ 2 * Q.nodes i ^ (2 * M)) =
        (∑ i : Fin (M + 1), Q.weights i * p.eval (Q.nodes i) ^ 2) -
          p.coeff M ^ 2 * (∑ i : Fin (M + 1), Q.weights i * Q.nodes i ^ (2 * M)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    refine congrArg (_ - ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hsum_le : ∑ i : Fin (M + 1), Q.weights i * p.eval (Q.nodes i) ^ 2 ≤ 1 := by
    calc ∑ i : Fin (M + 1), Q.weights i * p.eval (Q.nodes i) ^ 2
        ≤ ∑ i : Fin (M + 1), Q.weights i * 1 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hsq : p.eval (Q.nodes i) ^ 2 ≤ 1 := by
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hmax i) 2
          exact mul_le_mul_of_nonneg_left hsq (hpos i).le
      _ = 1 := by
          simp_rw [mul_one]
          exact (hasLobattoRemainder_isExactOfDegree hM hR).sum_weights
  linarith

/-- **Explicit Gauss–Lobatto $L^2$ error bound**: for `1 ≤ M`, under `Q.IsPositive`,
`HasLobattoRemainder Q c`, and `|p(Q.nodes i)| ≤ 1`,
`∫ s in 0..1, p.eval s ^ 2 ≤ 1 - p.coeff M ^ 2 * c * (2 * M)!`. -/
theorem lobatto_integral_sq_le_one_sub_error {M : ℕ} (hM : 1 ≤ M) {Q : UnitRule (M + 1)}
    {c : ℝ} (hpos : Q.IsPositive) (hR : HasLobattoRemainder Q c) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLT ℝ (M + 1)) (hmax : ∀ i : Fin (M + 1), |p.eval (Q.nodes i)| ≤ 1) :
    ∫ s in (0 : ℝ)..1, p.eval s ^ 2 ≤ 1 - p.coeff M ^ 2 * c * ((2 * M).factorial : ℝ) := by
  have hle := lobatto_integral_sq_le_sub_sum_add_integral hM hpos hR hp hmax
  have hpow := hasLobattoRemainder_integral_pow_two_mul hR
  rw [intervalIntegral.integral_const_mul, hpow] at hle
  linarith

/-- **Abstract $L^2([0, 1])$ bound from Lobatto remainder**: for `1 ≤ M`, under `Q.IsPositive`,
`HasLobattoRemainder Q c`, and `|p(Q.nodes i)| ≤ 1` for `p ∈ Polynomial.degreeLT ℝ (M + 1)`,
`∫ s in 0..1, p.eval s ^ 2 ≤ 1`. -/
theorem lobatto_integral_sq_le_one {M : ℕ} (hM : 1 ≤ M) {Q : UnitRule (M + 1)}
    {c : ℝ} (hpos : Q.IsPositive) (hR : HasLobattoRemainder Q c) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLT ℝ (M + 1)) (hmax : ∀ i : Fin (M + 1), |p.eval (Q.nodes i)| ≤ 1) :
    ∫ s in (0 : ℝ)..1, p.eval s ^ 2 ≤ 1 := by
  have hle := lobatto_integral_sq_le_one_sub_error hM hpos hR hp hmax
  have hc : 0 ≤ c := ((hasLobattoRemainder_iff Q c).mp hR).1
  have hnonneg : 0 ≤ p.coeff M ^ 2 * c * ((2 * M).factorial : ℝ) := by positivity
  linarith

/-- **Unconditional $L^2([0, 1])$ bound on Gauss–Lobatto–Legendre nodes**: for `1 ≤ M` and any
polynomial `p` of degree at most `M` satisfying `|p(t_i)| ≤ 1` at all `M + 1` Gauss–Lobatto nodes
`t_i = gaussLobattoUnitNodes M i`, `∫ s in 0..1, p.eval s ^ 2 ≤ 1`. -/
theorem integral_sq_le_one_of_gaussLobattoUnitNodes {M : ℕ} (hM : 1 ≤ M) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLT ℝ (M + 1))
    (hmax : ∀ i : Fin (M + 1), |p.eval (gaussLobattoUnitNodes M i)| ≤ 1) :
    ∫ s in (0 : ℝ)..1, p.eval s ^ 2 ≤ 1 :=
  lobatto_integral_sq_le_one hM (isPositive_gaussLobattoUnitRule hM)
    (hasLobattoRemainder_gaussLobattoUnitRule hM) hp
    (fun i ↦ by simpa [gaussLobattoUnitRule_nodes] using hmax i)

end Papers.arxiv_2203_04086
