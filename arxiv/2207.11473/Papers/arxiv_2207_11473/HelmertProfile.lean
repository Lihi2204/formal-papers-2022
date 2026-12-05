module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gwo Dong Lin, Jordan M. Stoyanov, "New
   Characterizations of the Gamma Distribution via Independence of Two Statistics by Using
   Anosov's Theorem", arXiv:2207.11473, https://arxiv.org/abs/2207.11473v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11473.AnosovRamifications

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Helmert Contrast Matrix and Studentized Order-Statistic Profile

This module formalizes in Lean with standard axioms the orthogonal Helmert contrast matrix and
the Studentized order-statistic profile $\tilde{\lambda}(t)$ from Section 4 of Gwo Dong Lin and
Jordan M. Stoyanov, *New Characterizations of the Gamma Distribution via Independence of Two
Statistics by Using Anosov's Theorem* (`arXiv:2207.11473`), including orthogonality of the Helmert
matrix, continuity, zero-sum and unit-sphere identities, monotonicity on $\mathbf{B}_{n-2}$, and
the strict-monotonicity characterization on the open interior $\mathbf{B}_{n-2}^\circ$.

## Main declarations
* `Papers.arxiv_2207_11473.helmertMatrix`: the $n \times n$ orthogonal Helmert contrast matrix.
* `Papers.arxiv_2207_11473.helmertPreimage`: the padded vector $(t_0, \dots, t_{n-3},
  -\sqrt{g_{n-2}(t)}, 0)$ in $\mathbb{R}^n$ lifting $t$ to the Helmert coordinates.
* `Papers.arxiv_2207_11473.lambdaTilde`: the Studentized profile $\tilde{\lambda}(t)$ of
  Eq. (13).
* `Papers.arxiv_2207_11473.monotone_lambdaTilde`,
  `Papers.arxiv_2207_11473.strictMono_lambdaTilde_iff`: monotonicity on $\mathbf{B}_{n-2}$ and
  strict-monotonicity characterization on `studentizedStrictDomain`.

## Source correspondence
`main.tex`:
* Section 4, Eq. (13) and lines 490--498: `helmertMatrix`, `helmertPreimage`, `lambdaTilde`,
  `lambdaTilde_eq_sqrt_mul_transpose_mulVec`, `helmertMatrix_mulVec_eq_forward`.
* Section 5, Eq. (18) and lines 572--578: `sum_lambdaTilde_eq_zero`, `sum_sq_lambdaTilde_eq`,
  `monotone_lambdaTilde`, `studentizedStrictDomain`, `strictMono_lambdaTilde_iff`.

## Formalization Notes
None.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology BigOperators Matrix

namespace Papers.arxiv_2207_11473

/-! ### Helmert Contrast Matrix and Orthogonality -/

/-- The `n × n` Helmert contrast matrix whose first `n - 1` rows form an orthonormal basis of the
zero-sum hyperplane in `ℝ^n` and whose final row is `n^{-1/2} (1, ..., 1)`. -/
def helmertMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (r c : Fin n) ↦
    if (r : ℕ) + 1 = n then 1 / Real.sqrt n
    else if (c : ℕ) < (r : ℕ) then 0
    else if (c : ℕ) = (r : ℕ) then
      Real.sqrt (((n : ℝ) - ((r : ℕ) + 1 : ℕ)) / ((n : ℝ) - (r : ℕ)))
    else -1 / Real.sqrt (((n : ℝ) - ((r : ℕ) + 1 : ℕ)) * ((n : ℝ) - (r : ℕ)))

/-- Definitional unfolding of `helmertMatrix`. -/
theorem helmertMatrix_def (n : ℕ) :
    helmertMatrix n = Matrix.of fun (r c : Fin n) ↦
      if (r : ℕ) + 1 = n then 1 / Real.sqrt n
      else if (c : ℕ) < (r : ℕ) then 0
      else if (c : ℕ) = (r : ℕ) then
        Real.sqrt (((n : ℝ) - ((r : ℕ) + 1 : ℕ)) / ((n : ℝ) - (r : ℕ)))
      else -1 / Real.sqrt (((n : ℝ) - ((r : ℕ) + 1 : ℕ)) * ((n : ℝ) - (r : ℕ))) := by
  unfold helmertMatrix; rfl

private lemma card_fin_gt (n r : ℕ) :
    (Finset.univ.filter fun c : Fin n ↦ r < (c : ℕ)).card = n - (r + 1) := by
  have heq : Finset.univ.filter (fun c : Fin n ↦ r < (c : ℕ)) =
      (Finset.Ico (r + 1) n).attach.map
        ⟨fun x ↦ ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩,
          fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
    exact ⟨fun h ↦ ⟨c.val, ⟨h, c.isLt⟩, Fin.ext rfl⟩, fun ⟨_, ha, h⟩ ↦ h ▸ ha.1⟩
  rw [heq, Finset.card_map, Finset.card_attach, Nat.card_Ico]

/-- Every non-final row of `helmertMatrix n` sums to zero. -/
theorem sum_helmertMatrix_row {n : ℕ} {r : Fin n} (hr : (r : ℕ) + 1 < n) :
    ∑ c : Fin n, helmertMatrix n r c = 0 := by
  have hm_pos : (0 : ℝ) < (n : ℝ) - ((r : ℕ) + 1 : ℕ) := by
    have : (((r : ℕ) + 1 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hr; linarith
  have hd_pos : (0 : ℝ) < (n : ℝ) - (r : ℕ) := by
    have : ((r : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr r.isLt; linarith
  set m : ℝ := (n : ℝ) - ((r : ℕ) + 1 : ℕ)
  set d : ℝ := (n : ℝ) - (r : ℕ)
  have hdiag : Real.sqrt (m / d) = m / Real.sqrt (m * d) := by
    rw [Real.sqrt_div hm_pos.le, Real.sqrt_mul hm_pos.le]
    have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have hsd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    rw [div_eq_div_iff hsd (mul_ne_zero hsm hsd), ← mul_assoc, Real.mul_self_sqrt hm_pos.le]
  have hsplit : ∀ c : Fin n, helmertMatrix n r c =
      (if c = r then Real.sqrt (m / d) else 0) +
        (if (r : ℕ) < (c : ℕ) then -1 / Real.sqrt (m * d) else 0) := fun c ↦ by
    rw [helmertMatrix_def, Matrix.of_apply, ite_eq_right hr.ne]
    rcases lt_trichotomy (c : ℕ) (r : ℕ) with hlt | heq | hgt
    · rw [ite_eq_left hlt, ite_eq_right (Fin.ne_of_val_ne hlt.ne),
        ite_eq_right (not_lt.mpr hlt.le), add_zero]
    · rw [ite_eq_right (by omega : ¬ (c : ℕ) < (r : ℕ)), ite_eq_left heq,
        ite_eq_left (Fin.ext heq), ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right (by omega), ite_eq_right hgt.ne',
        ite_eq_right (Fin.ne_of_val_ne hgt.ne'), ite_eq_left hgt, zero_add]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_fin_gt n r.val]
  rw [show ((n - ((r : ℕ) + 1) : ℕ) : ℝ) = m by
    rw [Nat.cast_sub (by omega : (r : ℕ) + 1 ≤ n)], hdiag]
  ring

/-- The final row of `helmertMatrix n` sums to `√n`. -/
theorem sum_helmertMatrix_last {n : ℕ} {r : Fin n} (hr : (r : ℕ) + 1 = n) :
    ∑ c : Fin n, helmertMatrix n r c = Real.sqrt n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrow : ∀ c : Fin n, helmertMatrix n r c = 1 / Real.sqrt n := fun c ↦ by
    rw [helmertMatrix_def, Matrix.of_apply, ite_eq_left hr]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div, div_eq_iff (Real.sqrt_pos.mpr hn_pos).ne', Real.mul_self_sqrt hn_pos.le]

/-- `helmertMatrix n` has orthonormal rows: `helmertMatrix n * (helmertMatrix n)ᵀ = 1`. -/
theorem helmertMatrix_mul_transpose (n : ℕ) :
    helmertMatrix n * (helmertMatrix n)ᵀ = 1 := by
  ext r s
  rw [Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply]
  by_cases hrs : r = s
  · subst hrs
    rw [Matrix.one_apply_eq]
    by_cases hlast : (r : ℕ) + 1 = n
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrow : ∀ c : Fin n, helmertMatrix n r c * helmertMatrix n r c =
          (1 / Real.sqrt n) ^ 2 := fun c ↦ by
        rw [helmertMatrix_def, Matrix.of_apply, ite_eq_left hlast, sq]
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        div_pow, one_pow, Real.sq_sqrt hn_pos.le]
      field_simp [hn_pos.ne']
    · have hm_pos : (0 : ℝ) < (n : ℝ) - ((r : ℕ) + 1 : ℕ) := by
        have : (((r : ℕ) + 1 : ℕ) : ℝ) < (n : ℝ) :=
          Nat.cast_lt.mpr (Nat.lt_of_le_of_ne r.isLt hlast)
        linarith
      have hd_pos : (0 : ℝ) < (n : ℝ) - (r : ℕ) := by
        have : ((r : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr r.isLt; linarith
      set m : ℝ := (n : ℝ) - ((r : ℕ) + 1 : ℕ)
      set d : ℝ := (n : ℝ) - (r : ℕ)
      have hterm : ∀ c : Fin n, helmertMatrix n r c * helmertMatrix n r c =
          (if c = r then m / d else 0) +
            (if (r : ℕ) < (c : ℕ) then 1 / (m * d) else 0) := fun c ↦ by
        rw [helmertMatrix_def, Matrix.of_apply, ite_eq_right hlast]
        rcases lt_trichotomy (c : ℕ) (r : ℕ) with hlt | heq | hgt
        · rw [ite_eq_left hlt, mul_zero, ite_eq_right (Fin.ne_of_val_ne hlt.ne),
            ite_eq_right (not_lt.mpr hlt.le), add_zero]
        · rw [ite_eq_right (by omega : ¬ (c : ℕ) < (r : ℕ)), ite_eq_left heq, ← sq,
            Real.sq_sqrt (div_nonneg hm_pos.le hd_pos.le), ite_eq_left (Fin.ext heq),
            ite_eq_right (by omega), add_zero]
        · rw [ite_eq_right (by omega), ite_eq_right hgt.ne',
            ite_eq_right (Fin.ne_of_val_ne hgt.ne'), ite_eq_left hgt, zero_add, ← sq, div_pow,
            neg_one_sq, Real.sq_sqrt (mul_nonneg hm_pos.le hd_pos.le)]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        card_fin_gt n r.val]
      rw [show ((n - ((r : ℕ) + 1) : ℕ) : ℝ) = m by
        rw [Nat.cast_sub (by omega : (r : ℕ) + 1 ≤ n)]]
      have hdm : d - m = 1 := by simp only [d, m]; push_cast; ring
      field_simp [hm_pos.ne', hd_pos.ne']; linarith
  · rw [Matrix.one_apply_ne hrs]
    have horth : ∀ {a b : Fin n}, (a : ℕ) < (b : ℕ) →
        ∑ c : Fin n, helmertMatrix n a c * helmertMatrix n b c = 0 := by
      intro a b hab
      have halt : (a : ℕ) + 1 < n := Nat.lt_of_le_of_lt hab b.isLt
      by_cases hblast : (b : ℕ) + 1 = n
      · have hconst : ∀ c : Fin n, helmertMatrix n a c * helmertMatrix n b c =
            (1 / Real.sqrt n) * helmertMatrix n a c := fun c ↦ by
          rw [show helmertMatrix n b c = 1 / Real.sqrt n by
            rw [helmertMatrix_def, Matrix.of_apply, ite_eq_left hblast], mul_comm]
        simp_rw [hconst, ← Finset.mul_sum, sum_helmertMatrix_row halt, mul_zero]
      · set K : ℝ := -1 / Real.sqrt (((n : ℝ) - ((a : ℕ) + 1 : ℕ)) * ((n : ℝ) - (a : ℕ)))
        have hconst : ∀ c : Fin n, helmertMatrix n a c * helmertMatrix n b c =
            K * helmertMatrix n b c := fun c ↦ by
          by_cases hcb : (c : ℕ) < (b : ℕ)
          · rw [show helmertMatrix n b c = 0 by
              rw [helmertMatrix_def, Matrix.of_apply, ite_eq_right hblast, ite_eq_left hcb],
              mul_zero, mul_zero]
          · have hca : (a : ℕ) < (c : ℕ) := lt_of_lt_of_le hab (not_lt.mp hcb)
            rw [show helmertMatrix n a c = K by
              rw [helmertMatrix_def, Matrix.of_apply, ite_eq_right halt.ne,
                ite_eq_right (by omega), ite_eq_right hca.ne'], mul_comm]
        simp_rw [hconst, ← Finset.mul_sum,
          sum_helmertMatrix_row (Nat.lt_of_le_of_ne b.isLt hblast), mul_zero]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hrs) with hlt | hgt
    · exact horth hlt
    · simpa only [mul_comm] using horth hgt

/-- `(helmertMatrix n)ᵀ * helmertMatrix n = 1` for all `n : ℕ`. -/
theorem transpose_mul_helmertMatrix (n : ℕ) :
    (helmertMatrix n)ᵀ * helmertMatrix n = 1 :=
  mul_eq_one_comm.mp (helmertMatrix_mul_transpose n)

/-- The Helmert matrix has unit absolute determinant: `|(helmertMatrix n).det| = 1`. -/
theorem abs_det_helmertMatrix (n : ℕ) : |(helmertMatrix n).det| = 1 := by
  have hsq : (helmertMatrix n).det ^ 2 = 1 := by
    calc (helmertMatrix n).det ^ 2
        = (helmertMatrix n).det * (helmertMatrix n)ᵀ.det := by rw [Matrix.det_transpose, sq]
      _ = (helmertMatrix n * (helmertMatrix n)ᵀ).det := (Matrix.det_mul _ _).symm
      _ = 1 := by rw [helmertMatrix_mul_transpose, Matrix.det_one]
  rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]

/-! ### Studentized Profile `lambdaTilde` -/

/-- The Helmert--Studentized profile $\tilde{\lambda}(t) \in \mathbb{R}^n$ parametrized by
$t \in \mathbb{R}^{n-2}$. -/
def lambdaTilde {n : ℕ} (t : Fin (n - 2) → ℝ) : Fin n → ℝ := fun (idx : Fin n) ↦
  if hlt : (idx : ℕ) < n - 2 then
    Real.sqrt ((n : ℝ) - 1) *
      (Real.sqrt (((n : ℝ) - ((idx : ℕ) + 1 : ℕ)) / ((n : ℝ) - (idx : ℕ))) * t ⟨idx.val, hlt⟩ -
        ∑ k : Fin (n - 2), if (k : ℕ) < (idx : ℕ) then
          t k / Real.sqrt (((n : ℝ) - ((k : ℕ) + 1 : ℕ)) * ((n : ℝ) - (k : ℕ)))
        else 0)
  else if (idx : ℕ) = n - 2 then
    Real.sqrt ((n : ℝ) - 1) *
      (-∑ k : Fin (n - 2),
          t k / Real.sqrt (((n : ℝ) - ((k : ℕ) + 1 : ℕ)) * ((n : ℝ) - (k : ℕ))) -
        Real.sqrt (sphereResidual (n - 2) t / 2))
  else
    Real.sqrt ((n : ℝ) - 1) *
      (-∑ k : Fin (n - 2),
          t k / Real.sqrt (((n : ℝ) - ((k : ℕ) + 1 : ℕ)) * ((n : ℝ) - (k : ℕ))) +
        Real.sqrt (sphereResidual (n - 2) t / 2))

/-- Definitional unfolding of `lambdaTilde`. -/
theorem lambdaTilde_def {n : ℕ} (t : Fin (n - 2) → ℝ) :
    lambdaTilde t = fun (idx : Fin n) ↦
      if hlt : (idx : ℕ) < n - 2 then
        Real.sqrt ((n : ℝ) - 1) *
          (Real.sqrt (((n : ℝ) - ((idx : ℕ) + 1 : ℕ)) / ((n : ℝ) - (idx : ℕ))) *
              t ⟨idx.val, hlt⟩ -
            ∑ k : Fin (n - 2), if (k : ℕ) < (idx : ℕ) then
              t k / Real.sqrt (((n : ℝ) - ((k : ℕ) + 1 : ℕ)) * ((n : ℝ) - (k : ℕ)))
            else 0)
      else if (idx : ℕ) = n - 2 then
        Real.sqrt ((n : ℝ) - 1) *
          (-∑ k : Fin (n - 2),
              t k / Real.sqrt (((n : ℝ) - ((k : ℕ) + 1 : ℕ)) * ((n : ℝ) - (k : ℕ))) -
            Real.sqrt (sphereResidual (n - 2) t / 2))
      else
        Real.sqrt ((n : ℝ) - 1) *
          (-∑ k : Fin (n - 2),
              t k / Real.sqrt (((n : ℝ) - ((k : ℕ) + 1 : ℕ)) * ((n : ℝ) - (k : ℕ))) +
            Real.sqrt (sphereResidual (n - 2) t / 2)) := by
  unfold lambdaTilde; rfl

/-- Padded Helmert preimage vector
$(t_0, \dots, t_{n-3}, -\sqrt{g_{n-2}(t)}, 0) \in \mathbb{R}^n$. -/
def helmertPreimage {n : ℕ} (t : Fin (n - 2) → ℝ) : Fin n → ℝ := fun r ↦
  if hlt : (r : ℕ) < n - 2 then t ⟨r.val, hlt⟩
  else if (r : ℕ) = n - 2 then -Real.sqrt (sphereResidual (n - 2) t)
  else 0

/-- Value of `helmertPreimage t r` for `r < n - 2`. -/
theorem helmertPreimage_lt {n : ℕ} (t : Fin (n - 2) → ℝ) {r : Fin n} (hr : (r : ℕ) < n - 2) :
    helmertPreimage t r = t ⟨r.val, hr⟩ := by
  dsimp only [helmertPreimage]; exact dite_eq_left hr

/-- Value of `helmertPreimage t r` at index `r = n - 2`. -/
theorem helmertPreimage_eq_sub_two {n : ℕ} (t : Fin (n - 2) → ℝ) {r : Fin n}
    (hr : (r : ℕ) = n - 2) :
    helmertPreimage t r = -Real.sqrt (sphereResidual (n - 2) t) := by
  dsimp only [helmertPreimage]
  rw [dite_eq_right (by omega), ite_eq_left hr]

/-- Value of `helmertPreimage t r` at the final index `r = n - 1`. -/
theorem helmertPreimage_last {n : ℕ} (hn : 3 ≤ n) (t : Fin (n - 2) → ℝ) {r : Fin n}
    (hr : (r : ℕ) + 1 = n) : helmertPreimage t r = 0 := by
  dsimp only [helmertPreimage]
  rw [dite_eq_right (by omega), ite_eq_right (by omega)]

private lemma sqrt_div_two_eq (x : ℝ) :
    Real.sqrt (x / 2) = Real.sqrt (1 / 2) * Real.sqrt x := by
  by_cases hx : 0 ≤ x
  · rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), one_div_mul_eq_div]
  · have hx' : x < 0 := not_le.mp hx
    rw [Real.sqrt_eq_zero_of_nonpos hx'.le, Real.sqrt_eq_zero_of_nonpos (by linarith), mul_zero]

/-- Split a `Fin n` sum into the first `n - 2` terms plus index `n - 2` when index `n - 1`
vanishes. -/
theorem sum_fin_split_head {n : ℕ} (hn : 3 ≤ n) (f : Fin n → ℝ)
    (hlast : f ⟨n - 1, by omega⟩ = 0) :
    ∑ r : Fin n, f r = (∑ k : Fin (n - 2), f ⟨k.val, by omega⟩) + f ⟨n - 2, by omega⟩ := by
  have h1 : ∀ r : Fin n, f r =
      (if (r : ℕ) < n - 2 then f r else 0) + (if r = ⟨n - 2, by omega⟩ then f r else 0) :=
    fun r ↦ by
      rcases lt_trichotomy (r : ℕ) (n - 2) with hlt | heq | hgt
      · rw [ite_eq_left hlt, ite_eq_right (Fin.ne_of_val_ne hlt.ne), add_zero]
      · rw [ite_eq_right (by omega : ¬ (r : ℕ) < n - 2), ite_eq_left (Fin.ext heq), zero_add]
      · have hreq : r = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [ite_eq_right (by omega), ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)),
          add_zero, hreq, hlast]
  calc ∑ r : Fin n, f r
      = ∑ r : Fin n, ((if (r : ℕ) < n - 2 then f r else 0) +
          (if r = ⟨n - 2, by omega⟩ then f r else 0)) := Finset.sum_congr rfl fun r _ ↦ h1 r
    _ = (∑ r : Fin n, if (r : ℕ) < n - 2 then f r else 0) + f ⟨n - 2, by omega⟩ := by
        simp [Finset.sum_add_distrib, Finset.sum_ite_eq']
    _ = (∑ k : Fin (n - 2), f ⟨k.val, by omega⟩) + f ⟨n - 2, by omega⟩ := by
        congr 1; rw [← Finset.sum_filter]; symm
        refine Finset.sum_bij (fun (k : Fin (n - 2)) _ ↦ ⟨k.val, by omega⟩)
          (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun r hr ↦ ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)

/-- Explicit entries of row `n - 2` of `helmertMatrix n` (`3 ≤ n`). -/
theorem helmertMatrix_sub_two_apply {n : ℕ} (hn : 3 ≤ n) (idx : Fin n) :
    helmertMatrix n ⟨n - 2, by omega⟩ idx =
      if (idx : ℕ) < n - 2 then 0
      else if (idx : ℕ) = n - 2 then Real.sqrt (1 / 2)
      else -Real.sqrt (1 / 2) := by
  rw [helmertMatrix_def, Matrix.of_apply, ite_eq_right (by simp; omega)]
  have hcast1 : (n : ℝ) - ((n - 2 + 1 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_add, Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring
  have hcast2 : (n : ℝ) - ((n - 2 : ℕ) : ℝ) = 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring
  simp only at *; rw [hcast1, hcast2]
  split_ifs
  · rfl
  · rfl
  · rw [one_mul, Real.sqrt_div zero_le_one, Real.sqrt_one]; ring

/-- Matrix-vector factorization
`lambdaTilde t = √(n - 1) * (helmertMatrix n)ᵀ *ᵥ helmertPreimage t`. -/
theorem lambdaTilde_eq_sqrt_mul_transpose_mulVec {n : ℕ} (hn : 3 ≤ n)
    (t : Fin (n - 2) → ℝ) (idx : Fin n) :
    lambdaTilde t idx =
      Real.sqrt ((n : ℝ) - 1) * ((helmertMatrix n)ᵀ.mulVec (helmertPreimage t) idx) := by
  rw [Matrix.mulVec, dotProduct]; simp_rw [Matrix.transpose_apply]
  have hlast : helmertMatrix n ⟨n - 1, by omega⟩ idx * helmertPreimage t ⟨n - 1, by omega⟩ = 0 := by
    rw [helmertPreimage_last hn t (by simp; omega), mul_zero]
  rw [sum_fin_split_head hn _ hlast]
  have hpre_lt : ∀ k : Fin (n - 2), helmertPreimage t ⟨k.val, by omega⟩ = t k := fun k ↦
    helmertPreimage_lt t k.isLt
  have hpre_eq : helmertPreimage t ⟨n - 2, by omega⟩ = -Real.sqrt (sphereResidual (n - 2) t) :=
    helmertPreimage_eq_sub_two t rfl
  simp_rw [hpre_lt, hpre_eq]
  have hk_term : ∀ k : Fin (n - 2),
      helmertMatrix n ⟨k.val, by omega⟩ idx * t k =
        (if (k : ℕ) = (idx : ℕ) then
          Real.sqrt (((n : ℝ) - ((k : ℕ) + 1 : ℕ)) / ((n : ℝ) - (k : ℕ))) * t k
        else 0) -
          (if (k : ℕ) < (idx : ℕ) then
            t k / Real.sqrt (((n : ℝ) - ((k : ℕ) + 1 : ℕ)) * ((n : ℝ) - (k : ℕ)))
          else 0) := fun k ↦ by
    rw [helmertMatrix_def, Matrix.of_apply, ite_eq_right (by have := k.isLt; simp; omega)]
    simp only
    rcases lt_trichotomy (idx : ℕ) (k : ℕ) with hlt | heq | hgt
    · rw [ite_eq_left hlt, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul, sub_zero]
    · rw [ite_eq_right (by omega : ¬ (idx : ℕ) < (k : ℕ)), ite_eq_left heq,
        ite_eq_left heq.symm, ite_eq_right (by omega), sub_zero]
    · rw [ite_eq_right (by omega), ite_eq_right hgt.ne, ite_eq_right hgt.ne',
        ite_eq_left hgt, zero_sub]; ring
  simp_rw [hk_term, Finset.sum_sub_distrib]
  rw [lambdaTilde_def, helmertMatrix_sub_two_apply hn idx]
  dsimp only
  by_cases hlt : (idx : ℕ) < n - 2
  · have hdiag : ∑ k : Fin (n - 2), (if (k : ℕ) = (idx : ℕ) then
        Real.sqrt (((n : ℝ) - ((k : ℕ) + 1 : ℕ)) / ((n : ℝ) - (k : ℕ))) * t k else 0) =
        Real.sqrt (((n : ℝ) - ((idx : ℕ) + 1 : ℕ)) / ((n : ℝ) - (idx : ℕ))) *
          t ⟨idx.val, hlt⟩ := by
      simp_rw [show ∀ k : Fin (n - 2), ((k : ℕ) = (idx : ℕ)) ↔ k = ⟨idx.val, hlt⟩ from
        fun k ↦ by simp [Fin.ext_iff], Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [dite_eq_left hlt, ite_eq_left hlt, hdiag, zero_mul, add_zero]
  · have hdiag : ∑ k : Fin (n - 2), (if (k : ℕ) = (idx : ℕ) then
        Real.sqrt (((n : ℝ) - ((k : ℕ) + 1 : ℕ)) / ((n : ℝ) - (k : ℕ))) * t k else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by have := k.isLt; omega)
    have hlt_all : ∀ k : Fin (n - 2), (k : ℕ) < (idx : ℕ) := fun k ↦ by have := k.isLt; omega
    simp_rw [dite_eq_right hlt, ite_eq_right hlt, hdiag, zero_sub, hlt_all, ite_true]
    by_cases heq : (idx : ℕ) = n - 2
    · rw [ite_eq_left heq, ite_eq_left heq, sqrt_div_two_eq]; ring
    · rw [ite_eq_right heq, ite_eq_right heq, sqrt_div_two_eq]; ring

private lemma continuous_sum_univ {α ι : Type*} [TopologicalSpace α]
    {f : ι → α → ℝ} (s : Finset ι) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Every coordinate `i : Fin n` of `lambdaTilde t i` is globally continuous (`3 ≤ n`). -/
theorem continuous_lambdaTilde {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    Continuous (fun t : Fin (n - 2) → ℝ ↦ lambdaTilde t i) := by
  have hfn : (fun t : Fin (n - 2) → ℝ ↦ lambdaTilde t i) =
      fun t ↦ Real.sqrt ((n : ℝ) - 1) *
        ∑ r : Fin n, helmertMatrix n r i * helmertPreimage t r := by
    ext t; exact lambdaTilde_eq_sqrt_mul_transpose_mulVec hn t i
  rw [hfn]
  refine continuous_const.mul (continuous_sum_univ Finset.univ fun r _ ↦ continuous_const.mul ?_)
  by_cases hr : (r : ℕ) < n - 2
  · simp_rw [helmertPreimage_lt _ hr]; exact continuous_apply _
  · by_cases heq : (r : ℕ) = n - 2
    · simp_rw [helmertPreimage_eq_sub_two _ heq]
      exact (Real.continuous_sqrt.comp (continuous_sphereResidual (n - 2))).neg
    · have hlast : (r : ℕ) + 1 = n := by omega
      simp_rw [helmertPreimage_last hn _ hlast]; exact continuous_const

/-- Continuity of `t ↦ lambdaTilde t i` on `studentizedDomain n` (`3 ≤ n`). -/
theorem continuousOn_lambdaTilde {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ContinuousOn (fun t : Fin (n - 2) → ℝ ↦ lambdaTilde t i) (studentizedDomain n) :=
  (continuous_lambdaTilde hn i).continuousOn

/-- Borel measurability of `lambdaTilde` (`3 ≤ n`). -/
@[fun_prop]
theorem measurable_lambdaTilde {n : ℕ} (hn : 3 ≤ n) :
    Measurable (lambdaTilde (n := n)) :=
  measurable_pi_iff.mpr fun i ↦ (continuous_lambdaTilde hn i).measurable

/-- The Studentized profile coordinates sum unconditionally to zero (`3 ≤ n`). -/
theorem sum_lambdaTilde_eq_zero {n : ℕ} (hn : 3 ≤ n) (t : Fin (n - 2) → ℝ) :
    ∑ i : Fin n, lambdaTilde t i = 0 := by
  simp_rw [lambdaTilde_eq_sqrt_mul_transpose_mulVec hn t, ← Finset.mul_sum]
  have hsum : ∑ i : Fin n, (helmertMatrix n)ᵀ.mulVec (helmertPreimage t) i = 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [← Finset.sum_mul]
    by_cases hlast : (r : ℕ) + 1 = n
    · rw [helmertPreimage_last hn t hlast, mul_zero]
    · rw [sum_helmertMatrix_row (Nat.lt_of_le_of_ne r.isLt hlast), zero_mul]
  rw [hsum, mul_zero]

/-- Whenever `0 ≤ sphereResidual (n - 2) t`, `∑ i, lambdaTilde t i ^ 2 = n - 1` (`3 ≤ n`). -/
theorem sum_sq_lambdaTilde_eq_of_nonneg {n : ℕ} (hn : 3 ≤ n) {t : Fin (n - 2) → ℝ}
    (hres : 0 ≤ sphereResidual (n - 2) t) :
    ∑ i : Fin n, lambdaTilde t i ^ 2 = (n : ℝ) - 1 := by
  simp_rw [lambdaTilde_eq_sqrt_mul_transpose_mulVec hn t, mul_pow, ← Finset.mul_sum]
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  rw [Real.sq_sqrt hn1]
  have hdot : ∑ i : Fin n, ((helmertMatrix n)ᵀ.mulVec (helmertPreimage t) i) ^ 2 =
      ∑ r : Fin n, (helmertPreimage t r) ^ 2 := by
    have hsq : ∀ v : Fin n → ℝ, ∑ i : Fin n, v i ^ 2 = v ⬝ᵥ v := fun v ↦ by
      simp only [dotProduct, sq]
    rw [hsq, hsq]
    calc (helmertMatrix n)ᵀ *ᵥ helmertPreimage t ⬝ᵥ
          (helmertMatrix n)ᵀ *ᵥ helmertPreimage t
        = ((helmertMatrix n)ᵀ *ᵥ helmertPreimage t) ᵥ* (helmertMatrix n)ᵀ ⬝ᵥ
            helmertPreimage t := Matrix.dotProduct_mulVec _ _ _
      _ = (helmertMatrix n *ᵥ ((helmertMatrix n)ᵀ *ᵥ helmertPreimage t)) ⬝ᵥ
            helmertPreimage t := by rw [Matrix.vecMul_transpose]
      _ = ((helmertMatrix n * (helmertMatrix n)ᵀ) *ᵥ helmertPreimage t) ⬝ᵥ
            helmertPreimage t := by rw [Matrix.mulVec_mulVec]
      _ = helmertPreimage t ⬝ᵥ helmertPreimage t := by
          rw [helmertMatrix_mul_transpose, Matrix.one_mulVec]
  rw [hdot, sum_fin_split_head hn _ (by rw [helmertPreimage_last hn t (by simp; omega),
    zero_pow two_ne_zero])]
  have hpre_lt : ∀ k : Fin (n - 2), (helmertPreimage t ⟨k.val, by omega⟩) ^ 2 = t k ^ 2 :=
    fun k ↦ by rw [helmertPreimage_lt t k.isLt]
  have hpre_eq : (helmertPreimage t ⟨n - 2, by omega⟩) ^ 2 = sphereResidual (n - 2) t := by
    rw [helmertPreimage_eq_sub_two t rfl, neg_sq, Real.sq_sqrt hres]
  simp_rw [hpre_lt, hpre_eq, sphereResidual_full]; ring

/-- For every `t ∈ studentizedDomain n`, `∑ i, (lambdaTilde t i)^2 = n - 1` (`3 ≤ n`). -/
theorem sum_sq_lambdaTilde_eq {n : ℕ} (hn : 3 ≤ n) {t : Fin (n - 2) → ℝ}
    (ht : t ∈ studentizedDomain n) :
    ∑ i : Fin n, lambdaTilde t i ^ 2 = (n : ℝ) - 1 :=
  sum_sq_lambdaTilde_eq_of_nonneg hn (sphereResidual_nonneg_of_mem_studentizedDomain ht le_rfl)

/-- Closed-form expression for the zeroth coordinate `lambdaTilde t ⟨0, _⟩`. -/
theorem lambdaTilde_zero_apply {n : ℕ} (hn : 3 ≤ n) (t : Fin (n - 2) → ℝ) :
    lambdaTilde t ⟨0, by omega⟩ = ((n : ℝ) - 1) / Real.sqrt n * t ⟨0, by omega⟩ := by
  have hlt : (0 : ℕ) < n - 2 := by omega
  rw [lambdaTilde_def]; dsimp only; rw [dite_eq_left hlt]
  have hsum0 : ∑ k : Fin (n - 2), (if (k : ℕ) < 0 then
      t k / Real.sqrt (((n : ℝ) - ((k : ℕ) + 1 : ℕ)) * ((n : ℝ) - (k : ℕ))) else 0) = 0 := by
    simp
  simp only [Nat.cast_zero, sub_zero, zero_add, Nat.cast_one, hsum0, sub_zero]
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  rw [Real.sqrt_div hn1.le, ← mul_assoc, mul_div_assoc', ← Real.sqrt_mul hn1.le,
    Real.sqrt_mul_self hn1.le]

private lemma lambdaTilde_succ_diff_lt {n : ℕ} (hn : 3 ≤ n) {m : ℕ} (hm : m + 1 < n - 2)
    (t : Fin (n - 2) → ℝ) :
    lambdaTilde t ⟨m + 1, by omega⟩ - lambdaTilde t ⟨m, by omega⟩ =
      Real.sqrt ((n : ℝ) - 1) *
        Real.sqrt (((n : ℝ) - ((m + 2 : ℕ) : ℝ)) / ((n : ℝ) - ((m + 1 : ℕ) : ℝ))) *
          (t ⟨m + 1, hm⟩ -
            Real.sqrt (((n : ℝ) - ((m + 2 : ℕ) : ℝ) + 2) / ((n : ℝ) - ((m + 2 : ℕ) : ℝ))) *
              t ⟨m, by omega⟩) := by
  have hlt0 : m < n - 2 := by omega
  rw [lambdaTilde_def]; dsimp only; rw [dite_eq_left hm, dite_eq_left hlt0]
  have hsplit_sum :
      (∑ k : Fin (n - 2), if (k : ℕ) < m + 1 then
          t k / Real.sqrt (((n : ℝ) - ((k : ℕ) + 1 : ℕ)) * ((n : ℝ) - (k : ℕ))) else 0) =
        (∑ k : Fin (n - 2), if (k : ℕ) < m then
            t k / Real.sqrt (((n : ℝ) - ((k : ℕ) + 1 : ℕ)) * ((n : ℝ) - (k : ℕ))) else 0) +
          t ⟨m, hlt0⟩ / Real.sqrt (((n : ℝ) - (m + 1 : ℕ)) * ((n : ℝ) - (m : ℕ))) := by
    have hterm : ∀ k : Fin (n - 2),
        (if (k : ℕ) < m + 1 then
          t k / Real.sqrt (((n : ℝ) - ((k : ℕ) + 1 : ℕ)) * ((n : ℝ) - (k : ℕ))) else 0) =
        (if (k : ℕ) < m then
          t k / Real.sqrt (((n : ℝ) - ((k : ℕ) + 1 : ℕ)) * ((n : ℝ) - (k : ℕ))) else 0) +
          (if k = ⟨m, hlt0⟩ then
            t k / Real.sqrt (((n : ℝ) - ((k : ℕ) + 1 : ℕ)) * ((n : ℝ) - (k : ℕ))) else 0) :=
      fun k ↦ by
        rcases lt_trichotomy (k : ℕ) m with hklt | hkeq | hkgt
        · rw [ite_eq_left (Nat.lt_succ_of_lt hklt), ite_eq_left hklt,
            ite_eq_right (Fin.ne_of_val_ne hklt.ne), add_zero]
        · rw [ite_eq_left (by omega), ite_eq_right (by omega : ¬ (k : ℕ) < m),
            ite_eq_left (Fin.ext hkeq), zero_add]
        · rw [ite_eq_right (by omega), ite_eq_right hkgt.le.not_gt,
            ite_eq_right (Fin.ne_of_val_ne hkgt.ne'), add_zero]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  set a : ℝ := (n : ℝ) - ((m + 2 : ℕ) : ℝ)
  have ha_pos : 0 < a := by
    have : ((m + 2 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega)
    dsimp only [a]; linarith
  have hcoef : Real.sqrt ((a + 1) / (a + 2)) + 1 / Real.sqrt ((a + 1) * (a + 2)) =
      Real.sqrt (a / (a + 1)) * Real.sqrt ((a + 2) / a) := by
    have hs1 : Real.sqrt (a + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs2 : Real.sqrt (a + 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h1 : Real.sqrt ((a + 1) / (a + 2)) = (a + 1) / Real.sqrt ((a + 1) * (a + 2)) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        div_eq_div_iff hs2 (mul_ne_zero hs1 hs2), ← mul_assoc, Real.mul_self_sqrt (by positivity)]
    have h2 : (a + 2) / Real.sqrt ((a + 1) * (a + 2)) =
        Real.sqrt (a / (a + 1)) * Real.sqrt ((a + 2) / a) := by
      rw [← Real.sqrt_mul (by positivity),
        show a / (a + 1) * ((a + 2) / a) = (a + 2) / (a + 1) by field_simp [ha_pos.ne'],
        Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        div_eq_div_iff (mul_ne_zero hs1 hs2) hs1, mul_comm (Real.sqrt (a + 1)) (Real.sqrt (a + 2)),
        ← mul_assoc, Real.mul_self_sqrt (by positivity)]
    rw [h1, ← add_div, show (a + 1) + 1 = a + 2 by ring, h2]
  rw [hsplit_sum]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [show (n : ℝ) - ((m : ℝ) + 1) = a + 1 by dsimp only [a]; push_cast; ring,
    show (n : ℝ) - (m : ℝ) = a + 2 by dsimp only [a]; push_cast; ring]
  calc Real.sqrt ((n : ℝ) - 1) * (Real.sqrt (a / (a + 1)) * t ⟨m + 1, hm⟩ -
        ((∑ k : Fin (n - 2), if (k : ℕ) < m then
            t k / Real.sqrt (((n : ℝ) - ((k : ℝ) + 1)) * ((n : ℝ) - (k : ℝ))) else 0) +
          t ⟨m, hlt0⟩ / Real.sqrt ((a + 1) * (a + 2)))) -
        Real.sqrt ((n : ℝ) - 1) * (Real.sqrt ((a + 1) / (a + 2)) * t ⟨m, hlt0⟩ -
          ∑ k : Fin (n - 2), if (k : ℕ) < m then
            t k / Real.sqrt (((n : ℝ) - ((k : ℝ) + 1)) * ((n : ℝ) - (k : ℝ))) else 0)
      = Real.sqrt ((n : ℝ) - 1) * (Real.sqrt (a / (a + 1)) * t ⟨m + 1, hm⟩ -
          (Real.sqrt ((a + 1) / (a + 2)) + 1 / Real.sqrt ((a + 1) * (a + 2))) * t ⟨m, hlt0⟩) := by
        ring
    _ = Real.sqrt ((n : ℝ) - 1) * Real.sqrt (a / (a + 1)) *
          (t ⟨m + 1, hm⟩ - Real.sqrt ((a + 2) / a) * t ⟨m, hlt0⟩) := by
        rw [hcoef]; ring

private lemma lambdaTilde_penultimate_diff {n : ℕ} (hn : 3 ≤ n) (t : Fin (n - 2) → ℝ) :
    lambdaTilde t ⟨n - 2, by omega⟩ - lambdaTilde t ⟨n - 3, by omega⟩ =
      Real.sqrt ((n : ℝ) - 1) *
        (-Real.sqrt (3 / 2) * t ⟨n - 3, by omega⟩ -
          Real.sqrt (sphereResidual (n - 2) t / 2)) := by
  have hlt : n - 3 < n - 2 := by omega
  rw [lambdaTilde_def]; dsimp only
  rw [dite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl, dite_eq_left hlt]
  have hsplit : (∑ k : Fin (n - 2),
        t k / Real.sqrt (((n : ℝ) - ((k : ℕ) + 1 : ℕ)) * ((n : ℝ) - (k : ℕ)))) =
      (∑ k : Fin (n - 2), if (k : ℕ) < n - 3 then
          t k / Real.sqrt (((n : ℝ) - ((k : ℕ) + 1 : ℕ)) * ((n : ℝ) - (k : ℕ))) else 0) +
        t ⟨n - 3, hlt⟩ / Real.sqrt (((n : ℝ) - ((n - 3 : ℕ) + 1 : ℕ)) *
          ((n : ℝ) - ((n - 3 : ℕ) : ℝ))) := by
    have hterm : ∀ k : Fin (n - 2),
        t k / Real.sqrt (((n : ℝ) - ((k : ℕ) + 1 : ℕ)) * ((n : ℝ) - (k : ℕ))) =
        (if (k : ℕ) < n - 3 then
          t k / Real.sqrt (((n : ℝ) - ((k : ℕ) + 1 : ℕ)) * ((n : ℝ) - (k : ℕ))) else 0) +
          (if k = ⟨n - 3, hlt⟩ then
            t k / Real.sqrt (((n : ℝ) - ((k : ℕ) + 1 : ℕ)) * ((n : ℝ) - (k : ℕ))) else 0) :=
      fun k ↦ by
        rcases lt_trichotomy (k : ℕ) (n - 3) with hklt | hkeq | hkgt
        · rw [ite_eq_left hklt, ite_eq_right (Fin.ne_of_val_ne hklt.ne), add_zero]
        · rw [ite_eq_right (by omega : ¬ (k : ℕ) < n - 3), ite_eq_left (Fin.ext hkeq), zero_add]
        · exfalso; have := k.isLt; omega
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hcoef : Real.sqrt (2 / 3) + 1 / Real.sqrt (2 * 3) = Real.sqrt (3 / 2) := by
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    rw [Real.sqrt_div zero_le_two, Real.sqrt_div (by norm_num), Real.sqrt_mul zero_le_two]
    have hnum : Real.sqrt 2 / Real.sqrt 3 = 2 / (Real.sqrt 2 * Real.sqrt 3) := by
      rw [div_eq_div_iff hs3 (mul_ne_zero hs2 hs3), ← mul_assoc, Real.mul_self_sqrt zero_le_two]
    rw [hnum, ← add_div, show (2 : ℝ) + 1 = 3 by norm_num,
      div_eq_div_iff (mul_ne_zero hs2 hs3) hs2, mul_comm (Real.sqrt 2) (Real.sqrt 3),
      ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
  rw [hsplit, show (n : ℝ) - ((n - 3 : ℕ) + 1 : ℕ) = 2 by
    rw [Nat.cast_add, Nat.cast_sub (by omega : 3 ≤ n)]; push_cast; ring,
    show (n : ℝ) - ((n - 3 : ℕ) : ℝ) = 3 by
      rw [Nat.cast_sub (by omega : 3 ≤ n)]; push_cast; ring]
  calc Real.sqrt ((n : ℝ) - 1) * (-(
        (∑ k : Fin (n - 2), if (k : ℕ) < n - 3 then
          t k / Real.sqrt (((n : ℝ) - ((k : ℕ) + 1 : ℕ)) * ((n : ℝ) - (k : ℕ))) else 0) +
          t ⟨n - 3, hlt⟩ / Real.sqrt (2 * 3)) - Real.sqrt (sphereResidual (n - 2) t / 2)) -
        Real.sqrt ((n : ℝ) - 1) * (Real.sqrt (2 / 3) * t ⟨n - 3, hlt⟩ -
          ∑ k : Fin (n - 2), if (k : ℕ) < n - 3 then
            t k / Real.sqrt (((n : ℝ) - ((k : ℕ) + 1 : ℕ)) * ((n : ℝ) - (k : ℕ))) else 0)
      = Real.sqrt ((n : ℝ) - 1) * (-(Real.sqrt (2 / 3) + 1 / Real.sqrt (2 * 3)) *
          t ⟨n - 3, hlt⟩ - Real.sqrt (sphereResidual (n - 2) t / 2)) := by ring
    _ = Real.sqrt ((n : ℝ) - 1) * (-Real.sqrt (3 / 2) * t ⟨n - 3, hlt⟩ -
          Real.sqrt (sphereResidual (n - 2) t / 2)) := by rw [hcoef]

private lemma lambdaTilde_last_diff {n : ℕ} (hn : 3 ≤ n) (t : Fin (n - 2) → ℝ) :
    lambdaTilde t ⟨n - 1, by omega⟩ - lambdaTilde t ⟨n - 2, by omega⟩ =
      2 * Real.sqrt ((n : ℝ) - 1) * Real.sqrt (sphereResidual (n - 2) t / 2) := by
  rw [lambdaTilde_def]; dsimp only
  rw [dite_eq_right (by omega), ite_eq_right (by omega),
    dite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
  ring

private lemma monotone_of_succ_le {n : ℕ} {f : Fin n → ℝ}
    (hstep : ∀ m : ℕ, ∀ hm : m + 1 < n, f ⟨m, by omega⟩ ≤ f ⟨m + 1, hm⟩) : Monotone f := by
  intro a b hab
  have hnat : ∀ d : ℕ, ∀ ha : (a : ℕ) + d < n, f a ≤ f ⟨(a : ℕ) + d, ha⟩ := by
    intro d
    induction d with
    | zero => intro ha; simp
    | succ d ih => intro ha; exact (ih (by omega)).trans (hstep ((a : ℕ) + d) ha)
  have hsub : (a : ℕ) + ((b : ℕ) - (a : ℕ)) < n := by omega
  have heq : (⟨(a : ℕ) + ((b : ℕ) - (a : ℕ)), hsub⟩ : Fin n) = b := Fin.ext (by dsimp; omega)
  simpa only [heq] using hnat ((b : ℕ) - (a : ℕ)) hsub

private lemma strictMono_of_succ_lt {n : ℕ} {f : Fin n → ℝ}
    (hstep : ∀ m : ℕ, ∀ hm : m + 1 < n, f ⟨m, by omega⟩ < f ⟨m + 1, hm⟩) : StrictMono f := by
  intro a b hab
  have hnat : ∀ d : ℕ, 0 < d → ∀ ha : (a : ℕ) + d < n, f a < f ⟨(a : ℕ) + d, ha⟩ := by
    intro d
    induction d with
    | zero => intro hd; exact (Nat.lt_irrefl 0 hd).elim
    | succ d ih =>
      intro _ ha
      rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hdpos
      · simpa using hstep (a : ℕ) ha
      · exact (ih hdpos (by omega)).trans (hstep ((a : ℕ) + d) ha)
  have hsub : (a : ℕ) + ((b : ℕ) - (a : ℕ)) < n := by omega
  have heq : (⟨(a : ℕ) + ((b : ℕ) - (a : ℕ)), hsub⟩ : Fin n) = b := Fin.ext (by dsimp; omega)
  simpa only [heq] using hnat ((b : ℕ) - (a : ℕ)) (Nat.sub_pos_of_lt hab) hsub

private lemma sphereResidual_le_of_le {m : ℕ} {j k : ℕ} (hjk : j ≤ k) (t : Fin m → ℝ) :
    sphereResidual k t ≤ sphereResidual j t := by
  rw [sphereResidual_def, sphereResidual_def]
  refine sub_le_sub_left (Finset.sum_le_sum fun i _ ↦ ?_) 1
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact sq_nonneg (t i)
  · exact le_rfl

private lemma sphereResidual_sub_two_add_tail {n : ℕ} (r : Fin (n - 2)) (t : Fin (n - 2) → ℝ) :
    sphereResidual (n - 2) t +
        (∑ p : Fin (n - 2), if (r : ℕ) ≤ (p : ℕ) then t p ^ 2 else 0) =
      sphereResidual (r : ℕ) t := by
  rw [sphereResidual_full, sphereResidual_def]
  have hsplit : (∑ p : Fin (n - 2), t p ^ 2) =
      (∑ p : Fin (n - 2), if (p : ℕ) < (r : ℕ) then t p ^ 2 else 0) +
        (∑ p : Fin (n - 2), if (r : ℕ) ≤ (p : ℕ) then t p ^ 2 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : (p : ℕ) < (r : ℕ)
    · rw [ite_eq_left hp, ite_eq_right (not_le.mpr hp), add_zero]
    · rw [ite_eq_right hp, ite_eq_left (not_lt.mp hp), zero_add]
  linarith

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) (b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 ≤ b i) : ∑ i ∈ s, b i ^ 2 ≤ (∑ i ∈ s, b i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 := hb a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ b i := fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    nlinarith [ih hs0, mul_nonneg ha0 (Finset.sum_nonneg hs0)]

private lemma sum_sq_lt_sq_sum_of_pos {ι : Type*} (s : Finset ι) (b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 ≤ b i) {i₁ i₂ : ι} (hi₁ : i₁ ∈ s) (hi₂ : i₂ ∈ s) (hne : i₁ ≠ i₂)
    (h1 : 0 < b i₁) (h2 : 0 < b i₂) : ∑ i ∈ s, b i ^ 2 < (∑ i ∈ s, b i) ^ 2 := by
  classical
  let t : Finset ι := (s.erase i₁).erase i₂
  have hi₂' : i₂ ∈ s.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, hi₂⟩
  have hsum : ∑ i ∈ s, b i = b i₁ + b i₂ + ∑ i ∈ t, b i := by
    rw [← Finset.add_sum_erase s b hi₁, ← Finset.add_sum_erase (s.erase i₁) b hi₂']; ring
  have hsq : ∑ i ∈ s, b i ^ 2 = b i₁ ^ 2 + b i₂ ^ 2 + ∑ i ∈ t, b i ^ 2 := by
    rw [← Finset.add_sum_erase s (fun i ↦ b i ^ 2) hi₁,
      ← Finset.add_sum_erase (s.erase i₁) (fun i ↦ b i ^ 2) hi₂']; ring
  have ht_nn : ∀ i ∈ t, 0 ≤ b i := fun i hi ↦
    hb i (Finset.erase_subset _ _ (Finset.erase_subset _ _ hi))
  have htle := sum_sq_le_sq_sum_of_nonneg t b ht_nn
  rw [hsum, hsq]
  nlinarith [mul_pos h1 h2, mul_nonneg (add_pos h1 h2).le (Finset.sum_nonneg ht_nn)]

private lemma card_fin_ge {n : ℕ} (r : Fin (n - 2)) (hn : 3 ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ (r : ℕ) ≤ (j : ℕ)).card = n - (r : ℕ) := by
  have hcompl : (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (r : ℕ)).card = (r : ℕ) := by
    have heq : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (r : ℕ)) =
        (Finset.range (r : ℕ)).attach.map
          ⟨fun x ↦ ⟨x.1, lt_trans (Finset.mem_range.mp x.2) (by omega)⟩,
            fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
      exact ⟨fun hj ↦ ⟨j.val, hj, Fin.ext rfl⟩, fun ⟨_, ha, h⟩ ↦ h ▸ ha⟩
    rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun j : Fin n ↦ (j : ℕ) < (r : ℕ))
  simp_rw [not_lt] at hpart
  rw [Finset.card_univ, Fintype.card_fin, hcompl] at hpart
  omega

private lemma tail_scalar_ineq {G m wr t : ℝ} (hm : 3 ≤ m)
    (hwr_eq : wr = Real.sqrt ((m - 1) / m) * t) (hnn : 0 ≤ -m * wr)
    (hle : G + m * wr ^ 2 ≤ (-m * wr) ^ 2) :
    t ≤ -Real.sqrt G / (m - 1) := by
  have hm1_pos : 0 < m - 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt ((m - 1) / m) := Real.sqrt_pos.mpr (div_pos hm1_pos (by linarith))
  have hm_sq_eq : m * (m - 1) * wr ^ 2 = (m - 1) ^ 2 * t ^ 2 := by
    rw [hwr_eq, mul_pow, Real.sq_sqrt (div_nonneg hm1_pos.le (by linarith))]
    field_simp [show m ≠ 0 by linarith]
  have hw_nonpos : wr ≤ 0 := by
    rcases le_or_gt wr 0 with h | h
    · exact h
    · exfalso; linarith [mul_pos (by linarith : 0 < m) h]
  have htr_nonpos : t ≤ 0 := by
    rcases le_or_gt t 0 with h | h
    · exact h
    · exfalso; rw [hwr_eq] at hw_nonpos; linarith [mul_pos hsqrt_pos h]
  have hres_le : G ≤ (m - 1) ^ 2 * t ^ 2 := by
    have hdiff : (-m * wr) ^ 2 - m * wr ^ 2 = m * (m - 1) * wr ^ 2 := by ring
    linarith [hm_sq_eq]
  have hsq : Real.sqrt G ≤ (m - 1) * (-t) := by
    rw [Real.sqrt_le_iff]
    refine ⟨mul_nonneg hm1_pos.le (neg_nonneg.mpr htr_nonpos), ?_⟩
    linarith [show ((m - 1) * (-t)) ^ 2 = (m - 1) ^ 2 * t ^ 2 by ring]
  rw [le_div_iff₀ hm1_pos]; linarith

private lemma tail_scalar_ineq_lt {G m wr t : ℝ} (hm : 3 ≤ m)
    (hwr_eq : wr = Real.sqrt ((m - 1) / m) * t) (hpos : 0 < -m * wr)
    (hlt : G + m * wr ^ 2 < (-m * wr) ^ 2) :
    t < -Real.sqrt G / (m - 1) := by
  have hm1_pos : 0 < m - 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt ((m - 1) / m) := Real.sqrt_pos.mpr (div_pos hm1_pos (by linarith))
  have hm_sq_eq : m * (m - 1) * wr ^ 2 = (m - 1) ^ 2 * t ^ 2 := by
    rw [hwr_eq, mul_pow, Real.sq_sqrt (div_nonneg hm1_pos.le (by linarith))]
    field_simp [show m ≠ 0 by linarith]
  have hw_neg : wr < 0 := by
    rcases lt_or_ge wr 0 with h | h
    · exact h
    · exfalso; linarith [mul_nonneg (by linarith : 0 ≤ m) h]
  have htr_neg : t < 0 := by
    rcases lt_or_ge t 0 with h | h
    · exact h
    · exfalso; rw [hwr_eq] at hw_neg; linarith [mul_nonneg hsqrt_pos.le h]
  have hres_lt : G < (m - 1) ^ 2 * t ^ 2 := by
    have hdiff : (-m * wr) ^ 2 - m * wr ^ 2 = m * (m - 1) * wr ^ 2 := by ring
    linarith [hm_sq_eq]
  have hsqrt_lt : Real.sqrt G < (m - 1) * (-t) := by
    rw [Real.sqrt_lt' (mul_pos hm1_pos (neg_pos.mpr htr_neg))]
    linarith [show ((m - 1) * (-t)) ^ 2 = (m - 1) ^ 2 * t ^ 2 by ring]
  rw [lt_div_iff₀ hm1_pos]; linarith

private lemma tail_helmert_upper_bound_aux {n : ℕ} (hn : 3 ≤ n) {t : Fin (n - 2) → ℝ}
    (hres : 0 ≤ sphereResidual (n - 2) t) (hmono : Monotone (lambdaTilde t))
    (r : Fin (n - 2)) :
    t r ≤ -Real.sqrt (sphereResidual (r : ℕ) t) / ((n : ℝ) - ((r : ℕ) + 1 : ℕ)) ∧
      (StrictMono (lambdaTilde t) →
        t r < -Real.sqrt (sphereResidual (r : ℕ) t) / ((n : ℝ) - ((r : ℕ) + 1 : ℕ))) := by
  let u : Fin n → ℝ := fun p ↦ if (r : ℕ) ≤ (p : ℕ) then helmertPreimage t p else 0
  let w : Fin n → ℝ := (helmertMatrix n)ᵀ.mulVec u
  have hu_last : u ⟨n - 1, by omega⟩ = 0 := by
    dsimp only [u]
    rw [ite_eq_left (by have := r.isLt; omega),
      helmertPreimage_last hn t (by dsimp; omega)]
  let S : ℝ := ∑ p : Fin (n - 2), if (p : ℕ) < (r : ℕ) then
    t p / Real.sqrt (((n : ℝ) - ((p : ℕ) + 1 : ℕ)) * ((n : ℝ) - (p : ℕ))) else 0
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hw_ge : ∀ j : Fin n, (r : ℕ) ≤ (j : ℕ) →
      w j = lambdaTilde t j / Real.sqrt ((n : ℝ) - 1) + S := by
    intro j hj
    rw [show lambdaTilde t j / Real.sqrt ((n : ℝ) - 1) =
        (helmertMatrix n)ᵀ.mulVec (helmertPreimage t) j by
      rw [lambdaTilde_eq_sqrt_mul_transpose_mulVec hn t j,
        mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hn1).ne']]
    dsimp only [w]; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hdiff : ∑ p : Fin n, helmertMatrix n p j * helmertPreimage t p -
        ∑ p : Fin n, helmertMatrix n p j * u p = -S := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ p : Fin n,
          helmertMatrix n p j * helmertPreimage t p - helmertMatrix n p j * u p =
            if (p : ℕ) < (r : ℕ) then helmertMatrix n p j * helmertPreimage t p else 0 :=
        fun p ↦ by
          by_cases hp : (p : ℕ) < (r : ℕ)
          · rw [ite_eq_left hp, show u p = 0 from ite_eq_right (not_le.mpr hp), mul_zero, sub_zero]
          · rw [ite_eq_right hp, show u p = helmertPreimage t p from ite_eq_left (not_lt.mp hp),
              sub_self]
      simp_rw [hterm, ← Finset.sum_filter]
      have hmap : ∑ p ∈ Finset.univ.filter (fun p : Fin n ↦ (p : ℕ) < (r : ℕ)),
            helmertMatrix n p j * helmertPreimage t p =
          ∑ p ∈ Finset.univ.filter (fun p : Fin (n - 2) ↦ (p : ℕ) < (r : ℕ)),
            (-t p / Real.sqrt (((n : ℝ) - ((p : ℕ) + 1 : ℕ)) * ((n : ℝ) - (p : ℕ)))) := by
        refine Finset.sum_bij (fun p hp ↦
            ⟨p.val, lt_trans (Finset.mem_filter.mp hp).2 r.isLt⟩)
          (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun k hk ↦ ⟨⟨k.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩, rfl⟩)
          (fun p hp ↦ ?_)
        have hpr : (p : ℕ) < (r : ℕ) := (Finset.mem_filter.mp hp).2
        have hmat : helmertMatrix n p j =
            -1 / Real.sqrt (((n : ℝ) - ((p : ℕ) + 1 : ℕ)) * ((n : ℝ) - (p : ℕ))) := by
          rw [helmertMatrix_def, Matrix.of_apply, ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [helmertPreimage_lt t (lt_trans hpr r.isLt), hmat]; ring
      rw [hmap, Finset.sum_filter, show S = _ from rfl, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    linarith
  have hw_lt : ∀ j : Fin n, (j : ℕ) < (r : ℕ) → w j = 0 := fun j hj ↦ by
    dsimp only [w]; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hp : (r : ℕ) ≤ (p : ℕ)
    · by_cases hlast : (p : ℕ) + 1 = n
      · rw [show p = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega), hu_last, mul_zero]
      · rw [show helmertMatrix n p j = 0 by
          rw [helmertMatrix_def, Matrix.of_apply, ite_eq_right hlast, ite_eq_left (by omega)],
          zero_mul]
    · rw [show u p = 0 from ite_eq_right hp, mul_zero]
  have hw_r : w ⟨r.val, by omega⟩ =
      Real.sqrt (((n : ℝ) - ((r : ℕ) + 1 : ℕ)) / ((n : ℝ) - (r : ℕ))) * t r := by
    dsimp only [w]; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hterm : ∀ p : Fin n, helmertMatrix n p ⟨r.val, by omega⟩ * u p =
        if p = ⟨r.val, by omega⟩ then
          Real.sqrt (((n : ℝ) - ((r : ℕ) + 1 : ℕ)) / ((n : ℝ) - (r : ℕ))) * t r
        else 0 := fun p ↦ by
      rcases lt_trichotomy (p : ℕ) (r : ℕ) with hlt | heq | hgt
      · rw [ite_eq_right (Fin.ne_of_val_ne hlt.ne),
          show u p = 0 from ite_eq_right (not_le.mpr hlt), mul_zero]
      · have hpeq : p = ⟨r.val, by omega⟩ := Fin.ext heq
        have hmat : helmertMatrix n p ⟨r.val, by omega⟩ =
            Real.sqrt (((n : ℝ) - ((r : ℕ) + 1 : ℕ)) / ((n : ℝ) - (r : ℕ))) := by
          rw [helmertMatrix_def, Matrix.of_apply, ite_eq_right (by have := r.isLt; omega),
            ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; exact heq.symm), heq]
        have hu1 : u p = t r := by
          dsimp only [u]; rw [ite_eq_left heq.symm.le, helmertPreimage_lt t (heq ▸ r.isLt),
            show (⟨p.val, heq ▸ r.isLt⟩ : Fin (n - 2)) = r from Fin.ext heq]
        rw [ite_eq_left hpeq, hmat, hu1]
      · rw [ite_eq_right (Fin.ne_of_val_ne hgt.ne')]
        by_cases hlast : (p : ℕ) + 1 = n
        · rw [show p = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega), hu_last, mul_zero]
        · rw [show helmertMatrix n p ⟨r.val, by omega⟩ = 0 by
            rw [helmertMatrix_def, Matrix.of_apply, ite_eq_right hlast,
              ite_eq_left (by dsimp; exact hgt)], zero_mul]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hw_sum : ∑ j : Fin n, w j = 0 := by
    simp only [w, Matrix.mulVec, dotProduct, Matrix.transpose_apply]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [← Finset.sum_mul]
    by_cases hlast : (p : ℕ) + 1 = n
    · rw [show p = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega), hu_last, mul_zero]
    · rw [sum_helmertMatrix_row (Nat.lt_of_le_of_ne p.isLt hlast), zero_mul]
  have hw_sq_sum : ∑ j : Fin n, w j ^ 2 = sphereResidual (r : ℕ) t := by
    have hdot : ∑ j : Fin n, w j ^ 2 = ∑ p : Fin n, u p ^ 2 := by
      have hsq : ∀ v : Fin n → ℝ, ∑ j : Fin n, v j ^ 2 = v ⬝ᵥ v := fun v ↦ by
        simp only [dotProduct, sq]
      rw [hsq, hsq]
      calc (helmertMatrix n)ᵀ *ᵥ u ⬝ᵥ (helmertMatrix n)ᵀ *ᵥ u
          = ((helmertMatrix n)ᵀ *ᵥ u) ᵥ* (helmertMatrix n)ᵀ ⬝ᵥ u :=
            Matrix.dotProduct_mulVec _ _ _
        _ = (helmertMatrix n *ᵥ ((helmertMatrix n)ᵀ *ᵥ u)) ⬝ᵥ u := by
            rw [Matrix.vecMul_transpose]
        _ = ((helmertMatrix n * (helmertMatrix n)ᵀ) *ᵥ u) ⬝ᵥ u := by
            rw [Matrix.mulVec_mulVec]
        _ = u ⬝ᵥ u := by rw [helmertMatrix_mul_transpose, Matrix.one_mulVec]
    rw [hdot, sum_fin_split_head hn _ (by rw [hu_last, zero_pow two_ne_zero])]
    have hu_lt : ∀ k : Fin (n - 2), u ⟨k.val, by omega⟩ ^ 2 =
        if (r : ℕ) ≤ (k : ℕ) then t k ^ 2 else 0 := fun k ↦ by
      dsimp only [u]; change (if (r : ℕ) ≤ (k : ℕ) then helmertPreimage t ⟨k.val, by omega⟩
        else 0) ^ 2 = _
      by_cases hk : (r : ℕ) ≤ (k : ℕ)
      · rw [ite_eq_left hk, ite_eq_left hk, helmertPreimage_lt t k.isLt]
      · rw [ite_eq_right hk, ite_eq_right hk, zero_pow two_ne_zero]
    have hu_eq : u ⟨n - 2, by omega⟩ ^ 2 = sphereResidual (n - 2) t := by
      have hrn : (r : ℕ) ≤ (⟨n - 2, by omega⟩ : Fin n).val := by dsimp; exact r.isLt.le
      rw [show u ⟨n - 2, by omega⟩ = -Real.sqrt (sphereResidual (n - 2) t) by
        dsimp only [u]; rw [ite_eq_left hrn, helmertPreimage_eq_sub_two t rfl],
        neg_sq, Real.sq_sqrt hres]
    simp_rw [hu_lt, hu_eq]; linarith [sphereResidual_sub_two_add_tail r t]
  let idx_r : Fin n := ⟨r.val, by omega⟩
  let m : ℝ := (n : ℝ) - (r : ℕ)
  have hm_ge3 : 3 ≤ m := by
    have hr3 : (r : ℕ) + 3 ≤ n := by have := r.isLt; omega
    have hr3' : ((r : ℕ) : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast hr3
    dsimp only [m]; linarith
  let F : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ (r : ℕ) ≤ (j : ℕ))
  have hm_cast : (F.card : ℝ) = m := by
    dsimp only [F]; rw [card_fin_ge r hn, Nat.cast_sub (by have := r.isLt; omega)]
  have hw_tail_sum : ∑ j ∈ F, w j = 0 := by
    have hs : ∑ j ∈ F, w j = ∑ j : Fin n, if (r : ℕ) ≤ (j : ℕ) then w j else 0 := by
      dsimp only [F]; rw [Finset.sum_filter]
    rw [hs]; refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hw_sum
    by_cases hj : (r : ℕ) ≤ (j : ℕ)
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj, hw_lt j (not_le.mp hj)]
  have hw_tail_sq : ∑ j ∈ F, w j ^ 2 = sphereResidual (r : ℕ) t := by
    have hs : ∑ j ∈ F, w j ^ 2 = ∑ j : Fin n, if (r : ℕ) ≤ (j : ℕ) then w j ^ 2 else 0 := by
      dsimp only [F]; rw [Finset.sum_filter]
    rw [hs]; refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hw_sq_sum
    by_cases hj : (r : ℕ) ≤ (j : ℕ)
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj, hw_lt j (not_le.mp hj), zero_pow two_ne_zero]
  let b : Fin n → ℝ := fun j ↦ w j - w idx_r
  have hb_nn : ∀ j ∈ F, 0 ≤ b j := fun j hj ↦ by
    have hjr : (r : ℕ) ≤ (j : ℕ) := (Finset.mem_filter.mp hj).2
    dsimp only [b]; rw [hw_ge j hjr, hw_ge idx_r le_rfl]
    linarith [div_le_div_of_nonneg_right (hmono (show idx_r ≤ j from hjr))
      (Real.sqrt_nonneg ((n : ℝ) - 1))]
  have hb_sum : ∑ j ∈ F, b j = -m * w idx_r := by
    have h1 : ∑ j ∈ F, b j = (∑ j ∈ F, w j) - (F.card : ℝ) * w idx_r := by
      simp [b, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [h1, hw_tail_sum, hm_cast]; ring
  have hb_sq_sum : ∑ j ∈ F, b j ^ 2 = sphereResidual (r : ℕ) t + m * w idx_r ^ 2 := by
    have hexp : ∀ j : Fin n, b j ^ 2 = w j ^ 2 - 2 * w idx_r * w j + w idx_r ^ 2 :=
      fun _ ↦ by dsimp only [b]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hw_tail_sum, hw_tail_sq, Finset.sum_const, nsmul_eq_mul, hm_cast]
    ring
  have hm_cast2 : (n : ℝ) - ((r : ℕ) + 1 : ℕ) = m - 1 := by dsimp only [m]; push_cast; ring
  have hwr_eq : w idx_r = Real.sqrt ((m - 1) / m) * t r := by
    simpa only [hm_cast2, show (n : ℝ) - (r : ℕ) = m from rfl] using hw_r
  have hsum_sq_le := sum_sq_le_sq_sum_of_nonneg F b hb_nn
  rw [hb_sum, hb_sq_sum] at hsum_sq_le
  refine ⟨?_, fun hstrict ↦ ?_⟩
  · rw [hm_cast2]
    exact tail_scalar_ineq hm_ge3 hwr_eq (hb_sum ▸ Finset.sum_nonneg hb_nn) hsum_sq_le
  · let j₁ : Fin n := ⟨n - 2, by omega⟩
    let j₂ : Fin n := ⟨n - 1, by omega⟩
    have hj₁_le : (r : ℕ) ≤ (j₁ : ℕ) := by change (r : ℕ) ≤ n - 2; exact r.isLt.le
    have hj₂_le : (r : ℕ) ≤ (j₂ : ℕ) := by change (r : ℕ) ≤ n - 1; have := r.isLt; omega
    have hj₁ : j₁ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁_le⟩
    have hj₂ : j₂ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₂_le⟩
    have hj₁₂ : j₁ ≠ j₂ := Fin.ne_of_val_ne (by change n - 2 ≠ n - 1; omega)
    have hb_j₁ : 0 < b j₁ := by
      have hlt1 : idx_r < j₁ := by change (r : ℕ) < n - 2; exact r.isLt
      have hdiv := div_lt_div_of_pos_right (hstrict hlt1) (Real.sqrt_pos.mpr hn1)
      dsimp only [b]; rw [hw_ge j₁ hj₁_le, hw_ge idx_r le_rfl]; linarith
    have hb_j₂ : 0 < b j₂ := by
      have hlt2 : idx_r < j₂ := by change (r : ℕ) < n - 1; have := r.isLt; omega
      have hdiv := div_lt_div_of_pos_right (hstrict hlt2) (Real.sqrt_pos.mpr hn1)
      dsimp only [b]; rw [hw_ge j₂ hj₂_le, hw_ge idx_r le_rfl]; linarith
    have hsum_sq_lt := sum_sq_lt_sq_sum_of_pos F b hb_nn hj₁ hj₂ hj₁₂ hb_j₁ hb_j₂
    rw [hb_sum, hb_sq_sum] at hsum_sq_lt
    rw [hm_cast2]
    exact tail_scalar_ineq_lt hm_ge3 hwr_eq
      (hb_sum ▸ lt_of_lt_of_le hb_j₂ (Finset.single_le_sum hb_nn hj₂)) hsum_sq_lt

/-- The Studentized profile `lambdaTilde t` is monotonically increasing on `Fin n` whenever
`t ∈ studentizedDomain n` (`3 ≤ n`). -/
theorem monotone_lambdaTilde {n : ℕ} (hn : 3 ≤ n) {t : Fin (n - 2) → ℝ}
    (ht : t ∈ studentizedDomain n) : Monotone (lambdaTilde t) := by
  have ht_mem := ht
  rw [studentizedDomain_def] at ht
  refine monotone_of_succ_le fun m hm ↦ ?_
  rcases lt_trichotomy (m + 1) (n - 2) with hlt | heq | hgt
  · rw [← sub_nonneg, lambdaTilde_succ_diff_lt hn hlt t]
    have hidx := ht ⟨m + 1, hlt⟩
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hidx
    have hlow : Real.sqrt (((n : ℝ) - ((m + 2 : ℕ) : ℝ) + 2) /
        ((n : ℝ) - ((m + 2 : ℕ) : ℝ))) * t ⟨m, by omega⟩ ≤ t ⟨m + 1, hlt⟩ := by
      have hcast : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
      simpa only [hcast, Nat.add_sub_cancel] using (le_max_left _ _).trans hidx.1
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (sub_nonneg.mpr hlow)
  · have hm_eq : m = n - 3 := by omega
    subst hm_eq
    rw [← sub_nonneg,
      show (⟨(n - 3) + 1, hm⟩ : Fin n) = ⟨n - 2, by omega⟩ from Fin.ext (by dsimp; omega),
      lambdaTilde_penultimate_diff hn t]
    have hres3_nn := sphereResidual_nonneg_of_mem_studentizedDomain ht_mem (k := n - 3) (by omega)
    have hrec : sphereResidual (n - 2) t = sphereResidual (n - 3) t - t ⟨n - 3, by omega⟩ ^ 2 := by
      simpa only [show (n - 3 : ℕ) + 1 = n - 2 by omega] using
        sphereResidual_succ (n - 3) (by omega) t
    have hup : t ⟨n - 3, by omega⟩ ≤ -Real.sqrt (sphereResidual (n - 3) t) / 2 := by
      have hidx := ht ⟨n - 3, by omega⟩
      by_cases h0 : n - 3 = 0
      · have hn3 : n = 3 := by omega
        subst hn3
        simp only [h0, ↓reduceIte, sphereResidual_zero, Real.sqrt_one] at hidx ⊢
        simpa [show (3 : ℝ) - 1 = 2 by norm_num] using hidx.2
      · simp only [ite_eq_right h0] at hidx
        have hcast : (n : ℝ) - ((n - 3 + 1 : ℕ) : ℝ) = 2 := by
          rw [Nat.cast_add, Nat.cast_sub (by omega : 3 ≤ n)]; push_cast; ring
        simpa only [show n - 3 + 1 - 1 = n - 3 by omega, hcast] using hidx.2
    have ht_nonpos : t ⟨n - 3, by omega⟩ ≤ 0 :=
      hup.trans (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) zero_le_two)
    have hsq_le : sphereResidual (n - 2) t / 2 ≤
        (-Real.sqrt (3 / 2) * t ⟨n - 3, by omega⟩) ^ 2 := by
      rw [mul_pow, neg_sq, Real.sq_sqrt (by norm_num), hrec]
      have h1 : Real.sqrt (sphereResidual (n - 3) t) ≤ 2 * (-t ⟨n - 3, by omega⟩) := by linarith
      have h2 : sphereResidual (n - 3) t ≤ (2 * (-t ⟨n - 3, by omega⟩)) ^ 2 := by
        rw [← Real.sq_sqrt hres3_nn]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      linarith
    have hsqrt_le : Real.sqrt (sphereResidual (n - 2) t / 2) ≤
        -Real.sqrt (3 / 2) * t ⟨n - 3, by omega⟩ := by
      rw [Real.sqrt_le_iff]
      exact ⟨mul_nonneg_of_nonpos_of_nonpos
        (neg_nonpos.mpr (Real.sqrt_nonneg (3 / 2))) ht_nonpos, hsq_le⟩
    exact mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hsqrt_le)
  · rw [← sub_nonneg,
      show (⟨m, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ from Fin.ext (by dsimp; omega),
      show (⟨m + 1, hm⟩ : Fin n) = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega),
      lambdaTilde_last_diff hn t]
    exact mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

/-- The open interior of `studentizedDomain n` in `ℝ^{n-2}` with strict inequalities. -/
def studentizedStrictDomain (n : ℕ) : Set (Fin (n - 2) → ℝ) :=
  {t | ∀ idx : Fin (n - 2),
    if (idx : ℕ) = 0 then
      -1 < t idx ∧ t idx < -1 / ((n : ℝ) - 1)
    else
      let k : ℕ := (idx : ℕ) + 1
      let prev : Fin (n - 2) := ⟨(idx : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.isLt⟩
      max (Real.sqrt (((n : ℝ) - (k : ℝ) + 2) / ((n : ℝ) - (k : ℝ))) * t prev)
          (-Real.sqrt (sphereResidual (k - 1) t)) < t idx ∧
        t idx < -Real.sqrt (sphereResidual (k - 1) t) / ((n : ℝ) - (k : ℝ))}

/-- Definitional unfolding of `studentizedStrictDomain`. -/
theorem studentizedStrictDomain_def (n : ℕ) :
    studentizedStrictDomain n =
      {t | ∀ idx : Fin (n - 2),
        if (idx : ℕ) = 0 then
          -1 < t idx ∧ t idx < -1 / ((n : ℝ) - 1)
        else
          let k : ℕ := (idx : ℕ) + 1
          let prev : Fin (n - 2) :=
            ⟨(idx : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.isLt⟩
          max (Real.sqrt (((n : ℝ) - (k : ℝ) + 2) / ((n : ℝ) - (k : ℝ))) * t prev)
              (-Real.sqrt (sphereResidual (k - 1) t)) < t idx ∧
            t idx < -Real.sqrt (sphereResidual (k - 1) t) / ((n : ℝ) - (k : ℝ))} := by
  unfold studentizedStrictDomain; rfl

/-- Every point of `studentizedStrictDomain n` lies in `studentizedDomain n`. -/
theorem studentizedStrictDomain_subset_studentizedDomain (n : ℕ) :
    studentizedStrictDomain n ⊆ studentizedDomain n := by
  intro t ht
  rw [studentizedStrictDomain_def] at ht; rw [studentizedDomain_def]
  intro idx; have h := ht idx
  split_ifs with h0
  · simp only [ite_eq_left h0] at h; exact ⟨h.1.le, h.2.le⟩
  · simp only [ite_eq_right h0] at h; exact ⟨h.1.le, h.2.le⟩

/-- Along `studentizedStrictDomain n`, every partial residual `sphereResidual k t` (`k ≤ n - 2`)
is strictly positive. -/
theorem sphereResidual_pos_of_mem_studentizedStrictDomain {n : ℕ} {t : Fin (n - 2) → ℝ}
    (ht : t ∈ studentizedStrictDomain n) :
    ∀ k : ℕ, k ≤ n - 2 → 0 < sphereResidual k t
  | 0, _ => by simp
  | m + 1, hm => by
      have hprev := sphereResidual_pos_of_mem_studentizedStrictDomain ht m (Nat.le_of_lt hm)
      have hn3 : 3 ≤ n := by omega
      have ht' := ht; rw [studentizedStrictDomain_def] at ht'
      have hidx := ht' ⟨m, hm⟩
      rw [sphereResidual_succ m hm t]
      by_cases hm0 : m = 0
      · subst hm0; simp only [↓reduceIte, sphereResidual_zero] at hidx ⊢
        have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        have hup : t ⟨0, hm⟩ < 0 :=
          hidx.2.trans_le (div_nonpos_of_nonpos_of_nonneg (by norm_num) hn1.le)
        nlinarith [hidx.1, hup]
      · simp only [ite_eq_right hm0, Nat.add_sub_cancel] at hidx
        have hnk_pos : (0 : ℝ) < (n : ℝ) - ((m + 1 : ℕ) : ℝ) := by
          have : ((m + 3 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
          push_cast at this ⊢; linarith
        have hlow : -Real.sqrt (sphereResidual m t) < t ⟨m, hm⟩ :=
          (le_max_right _ _).trans_lt hidx.1
        have hup : t ⟨m, hm⟩ < 0 := hidx.2.trans_le
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) hnk_pos.le)
        have habs : |t ⟨m, hm⟩| < Real.sqrt (sphereResidual m t) :=
          abs_lt.mpr ⟨hlow, hup.trans_le (Real.sqrt_nonneg _)⟩
        have hsq : t ⟨m, hm⟩ ^ 2 < Real.sqrt (sphereResidual m t) ^ 2 := by
          simpa only [sq_abs] using pow_lt_pow_left₀ habs (abs_nonneg _) two_ne_zero
        rw [Real.sq_sqrt hprev.le] at hsq; linarith

/-- Whenever `0 ≤ sphereResidual (n - 2) t`, `lambdaTilde t` is strictly increasing on `Fin n`
if and only if `t ∈ studentizedStrictDomain n` (`3 ≤ n`). -/
theorem strictMono_lambdaTilde_iff {n : ℕ} (hn : 3 ≤ n) {t : Fin (n - 2) → ℝ}
    (hres : 0 ≤ sphereResidual (n - 2) t) :
    StrictMono (lambdaTilde t) ↔ t ∈ studentizedStrictDomain n := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  constructor
  · intro hstrict
    rw [studentizedStrictDomain_def]; intro idx
    have hlast_lt : lambdaTilde t ⟨n - 2, by omega⟩ < lambdaTilde t ⟨n - 1, by omega⟩ :=
      hstrict (by simp only [Fin.lt_def]; omega)
    have hres_pos : 0 < sphereResidual (n - 2) t := by
      rw [← sub_pos, lambdaTilde_last_diff hn t] at hlast_lt
      by_contra hle; push Not at hle
      rw [le_antisymm hle hres, zero_div, Real.sqrt_zero, mul_zero] at hlast_lt
      exact lt_irrefl 0 hlast_lt
    have hup_all := (tail_helmert_upper_bound_aux hn hres hstrict.monotone idx).2 hstrict
    have hres_k_pos : ∀ k : ℕ, k ≤ n - 2 → 0 < sphereResidual k t := fun k hk ↦
      hres_pos.trans_le (sphereResidual_le_of_le hk t)
    by_cases h0 : (idx : ℕ) = 0
    · simp only [ite_eq_left h0]
      have hidx0 : idx = ⟨0, by omega⟩ := Fin.ext h0
      have hup0 : t ⟨0, by omega⟩ < -1 / ((n : ℝ) - 1) := by
        have h := hup_all; rw [hidx0] at h
        simpa only [Nat.cast_zero, sphereResidual_zero, Real.sqrt_one, zero_add, Nat.cast_one]
          using h
      have hneg0 : t ⟨0, by omega⟩ < 0 :=
        hup0.trans_le (div_nonpos_of_nonpos_of_nonneg (by norm_num) hn1_pos.le)
      have hres1_eq : sphereResidual 1 t = 1 - t ⟨0, by omega⟩ ^ 2 := by
        simpa only [sphereResidual_zero] using sphereResidual_succ 0 (by omega) t
      have hlow0 : -1 < t ⟨0, by omega⟩ := by
        nlinarith [hres_k_pos 1 (by omega), hres1_eq, hneg0]
      rw [hidx0]; exact ⟨hlow0, hup0⟩
    · simp only [ite_eq_right h0]
      let m : ℕ := (idx : ℕ) - 1
      have hm_lt : m + 1 < n - 2 := by have := idx.isLt; omega
      have hidx_eq : idx = ⟨m + 1, hm_lt⟩ := Fin.ext (by dsimp [m]; omega)
      have hlt_step : lambdaTilde t ⟨m, by omega⟩ < lambdaTilde t ⟨m + 1, by omega⟩ :=
        hstrict (by simp only [Fin.lt_def]; omega)
      rw [← sub_pos, lambdaTilde_succ_diff_lt hn hm_lt t] at hlt_step
      have ha_pos : (0 : ℝ) < (n : ℝ) - ((m + 2 : ℕ) : ℝ) := by
        have : ((m + 2 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega); linarith
      have ha1_pos : (0 : ℝ) < (n : ℝ) - ((m + 1 : ℕ) : ℝ) := by
        have : ((m + 1 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega); linarith
      have hdiff_pos := pos_of_mul_pos_right hlt_step (mul_pos (Real.sqrt_pos.mpr hn1_pos)
        (Real.sqrt_pos.mpr (div_pos ha_pos ha1_pos))).le
      have hlow1 : Real.sqrt (((n : ℝ) - ((idx : ℕ) + 1 : ℝ) + 2) /
            ((n : ℝ) - ((idx : ℕ) + 1 : ℝ))) *
          t ⟨(idx : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.isLt⟩ < t idx := by
        have hcast : ((idx : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) := by
          exact_mod_cast (show (idx : ℕ) + 1 = m + 2 by dsimp [m]; omega)
        rw [hcast, show (⟨(idx : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.isLt⟩ :
          Fin (n - 2)) = ⟨m, by omega⟩ from Fin.ext rfl]
        linarith [congrArg t hidx_eq]
      have hres_next : 0 < sphereResidual (idx : ℕ) t - t idx ^ 2 := by
        have hs := sphereResidual_succ (idx : ℕ) idx.isLt t
        have hpos := hres_k_pos ((idx : ℕ) + 1) idx.isLt; linarith
      have hlow2 : -Real.sqrt (sphereResidual (idx : ℕ) t) < t idx := by
        have hnn : 0 ≤ sphereResidual (idx : ℕ) t := (hres_k_pos (idx : ℕ) idx.isLt.le).le
        have habs : |t idx| < Real.sqrt (sphereResidual (idx : ℕ) t) := by
          rw [← Real.sqrt_sq (abs_nonneg (t idx)), Real.sqrt_lt_sqrt_iff (sq_nonneg _), sq_abs]
          linarith
        exact (abs_lt.mp habs).1
      have hup_cur : t idx < -Real.sqrt (sphereResidual (idx : ℕ) t) /
          ((n : ℝ) - ((idx : ℕ) + 1 : ℝ)) := by
        simpa only [Nat.cast_add, Nat.cast_one] using hup_all
      simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
        ⟨max_lt hlow1 hlow2, hup_cur⟩
  · intro ht; refine strictMono_of_succ_lt fun m hm ↦ ?_
    rcases lt_trichotomy (m + 1) (n - 2) with hlt | heq | hgt
    · rw [← sub_pos, lambdaTilde_succ_diff_lt hn hlt t]
      have ht' := ht; rw [studentizedStrictDomain_def] at ht'
      have hidx := ht' ⟨m + 1, hlt⟩
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hidx
      have hlow : Real.sqrt (((n : ℝ) - ((m + 2 : ℕ) : ℝ) + 2) /
          ((n : ℝ) - ((m + 2 : ℕ) : ℝ))) * t ⟨m, by omega⟩ < t ⟨m + 1, hlt⟩ := by
        have hcast : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
        simpa only [hcast, Nat.add_sub_cancel] using (le_max_left _ _).trans_lt hidx.1
      have ha_pos : (0 : ℝ) < (n : ℝ) - ((m + 2 : ℕ) : ℝ) := by
        have : ((m + 2 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega); linarith
      have ha1_pos : (0 : ℝ) < (n : ℝ) - ((m + 1 : ℕ) : ℝ) := by
        have : ((m + 1 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega); linarith
      exact mul_pos (mul_pos (Real.sqrt_pos.mpr hn1_pos)
        (Real.sqrt_pos.mpr (div_pos ha_pos ha1_pos))) (sub_pos.mpr hlow)
    · have hm_eq : m = n - 3 := by omega
      subst hm_eq
      rw [← sub_pos,
        show (⟨(n - 3) + 1, hm⟩ : Fin n) = ⟨n - 2, by omega⟩ from Fin.ext (by dsimp; omega),
        lambdaTilde_penultimate_diff hn t]
      have hres3_pos := sphereResidual_pos_of_mem_studentizedStrictDomain ht (n - 3) (by omega)
      have hrec : sphereResidual (n - 2) t =
          sphereResidual (n - 3) t - t ⟨n - 3, by omega⟩ ^ 2 := by
        simpa only [show (n - 3 : ℕ) + 1 = n - 2 by omega] using
          sphereResidual_succ (n - 3) (by omega) t
      have ht' := ht; rw [studentizedStrictDomain_def] at ht'
      have hup : t ⟨n - 3, by omega⟩ < -Real.sqrt (sphereResidual (n - 3) t) / 2 := by
        have hidx := ht' ⟨n - 3, by omega⟩
        by_cases h0 : n - 3 = 0
        · have hn3 : n = 3 := by omega
          subst hn3; simp only [h0, ↓reduceIte, sphereResidual_zero, Real.sqrt_one] at hidx ⊢
          simpa [show (3 : ℝ) - 1 = 2 by norm_num] using hidx.2
        · simp only [ite_eq_right h0] at hidx
          have hcast : (n : ℝ) - ((n - 3 + 1 : ℕ) : ℝ) = 2 := by
            rw [Nat.cast_add, Nat.cast_sub (by omega : 3 ≤ n)]; push_cast; ring
          simpa only [show n - 3 + 1 - 1 = n - 3 by omega, hcast] using hidx.2
      have ht_neg : t ⟨n - 3, by omega⟩ < 0 :=
        hup.trans_le (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _))
          zero_le_two)
      have hsq_lt : sphereResidual (n - 2) t / 2 <
          (-Real.sqrt (3 / 2) * t ⟨n - 3, by omega⟩) ^ 2 := by
        rw [mul_pow, neg_sq, Real.sq_sqrt (by norm_num), hrec]
        have h1 : Real.sqrt (sphereResidual (n - 3) t) < 2 * (-t ⟨n - 3, by omega⟩) := by linarith
        have h2 : sphereResidual (n - 3) t < (2 * (-t ⟨n - 3, by omega⟩)) ^ 2 := by
          rw [← Real.sq_sqrt hres3_pos.le]
          exact pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
        linarith
      have hrhs_pos : 0 < -Real.sqrt (3 / 2) * t ⟨n - 3, by omega⟩ :=
        mul_pos_of_neg_of_neg (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3 / 2)))
          ht_neg
      exact mul_pos (Real.sqrt_pos.mpr hn1_pos)
        (sub_pos.mpr ((Real.sqrt_lt' hrhs_pos).mpr hsq_lt))
    · rw [← sub_pos,
        show (⟨m, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ from Fin.ext (by dsimp; omega),
        show (⟨m + 1, hm⟩ : Fin n) = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega),
        lambdaTilde_last_diff hn t]
      have hres_pos := sphereResidual_pos_of_mem_studentizedStrictDomain ht (n - 2) le_rfl
      exact mul_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr hn1_pos))
        (Real.sqrt_pos.mpr (div_pos hres_pos zero_lt_two))

/-- Definitional unfolding of `helmertPreimage`. -/
theorem helmertPreimage_def {n : ℕ} (t : Fin (n - 2) → ℝ) :
    helmertPreimage t = fun (r : Fin n) ↦
      if hlt : (r : ℕ) < n - 2 then t ⟨r.val, hlt⟩
      else if (r : ℕ) = n - 2 then -Real.sqrt (sphereResidual (n - 2) t)
      else 0 := by
  unfold helmertPreimage; rfl

/-- For a zero-sum vector `z : Fin n → ℝ` (`∑ j, z j = 0`) and `(k : ℕ) + 1 < n`,
`(helmertMatrix n *ᵥ z) k` matches the forward Helmert contrast expression. -/
theorem helmertMatrix_mulVec_eq_forward {n : ℕ} {z : Fin n → ℝ} (hz : ∑ j : Fin n, z j = 0)
    {k : Fin n} (hk : (k : ℕ) + 1 < n) :
    (helmertMatrix n *ᵥ z) k =
      Real.sqrt (((n : ℝ) - (k : ℕ)) / ((n : ℝ) - ((k : ℕ) + 1 : ℕ))) *
        (z k + (1 / ((n : ℝ) - (k : ℕ))) *
          ∑ j : Fin n, if (j : ℕ) < (k : ℕ) then z j else 0) := by
  have hm_pos : (0 : ℝ) < (n : ℝ) - ((k : ℕ) + 1 : ℕ) := by
    have : (((k : ℕ) + 1 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hk; linarith
  have hd_pos : (0 : ℝ) < (n : ℝ) - (k : ℕ) := by
    have : ((k : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr k.isLt; linarith
  set m : ℝ := (n : ℝ) - ((k : ℕ) + 1 : ℕ)
  set d : ℝ := (n : ℝ) - (k : ℕ)
  have hdm : m + 1 = d := by simp only [m, d]; push_cast; ring
  have hpart : ∀ j : Fin n, z j =
      (if (j : ℕ) < (k : ℕ) then z j else 0) + (if j = k then z j else 0) +
        (if (k : ℕ) < (j : ℕ) then z j else 0) := fun j ↦ by
    rcases lt_trichotomy (j : ℕ) (k : ℕ) with hlt | heq | hgt
    · rw [ite_eq_left hlt, ite_eq_right (Fin.ne_of_val_ne hlt.ne),
        ite_eq_right (not_lt.mpr hlt.le), add_zero, add_zero]
    · rw [ite_eq_right (by omega : ¬ (j : ℕ) < (k : ℕ)), ite_eq_left (Fin.ext heq),
        ite_eq_right (by omega : ¬ (k : ℕ) < (j : ℕ)), zero_add, add_zero]
    · rw [ite_eq_right (by omega : ¬ (j : ℕ) < (k : ℕ)), ite_eq_right (Fin.ne_of_val_ne hgt.ne'),
        ite_eq_left hgt, zero_add, zero_add]
  have hsplit : 0 = (∑ j : Fin n, if (j : ℕ) < (k : ℕ) then z j else 0) + z k +
      (∑ j : Fin n, if (k : ℕ) < (j : ℕ) then z j else 0) := by
    calc 0 = ∑ j : Fin n, z j := hz.symm
      _ = ∑ j : Fin n, ((if (j : ℕ) < (k : ℕ) then z j else 0) + (if j = k then z j else 0) +
            (if (k : ℕ) < (j : ℕ) then z j else 0)) := Finset.sum_congr rfl fun j _ ↦ hpart j
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_ite_eq']
  have hgt_sum : (∑ j : Fin n, if (k : ℕ) < (j : ℕ) then z j else 0) =
      -(z k + ∑ j : Fin n, if (j : ℕ) < (k : ℕ) then z j else 0) := by linarith
  have hterm : ∀ j : Fin n, helmertMatrix n k j * z j =
      (if j = k then Real.sqrt (m / d) * z j else 0) +
        (if (k : ℕ) < (j : ℕ) then (-1 / Real.sqrt (m * d)) * z j else 0) := fun j ↦ by
    rw [helmertMatrix_def, Matrix.of_apply, ite_eq_right hk.ne]
    rcases lt_trichotomy (j : ℕ) (k : ℕ) with hlt | heq | hgt
    · rw [ite_eq_left hlt, zero_mul, ite_eq_right (Fin.ne_of_val_ne hlt.ne),
        ite_eq_right (not_lt.mpr hlt.le), add_zero]
    · rw [ite_eq_right (by omega : ¬ (j : ℕ) < (k : ℕ)), ite_eq_left heq,
        ite_eq_left (Fin.ext heq), ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right (by omega), ite_eq_right hgt.ne',
        ite_eq_right (Fin.ne_of_val_ne hgt.ne'), ite_eq_left hgt, zero_add]
  have hmulvec : (helmertMatrix n *ᵥ z) k =
      Real.sqrt (m / d) * z k +
        (-1 / Real.sqrt (m * d)) * (∑ j : Fin n, if (k : ℕ) < (j : ℕ) then z j else 0) := by
    rw [Matrix.mulVec, dotProduct]
    calc ∑ j : Fin n, helmertMatrix n k j * z j
        = ∑ j : Fin n, ((if j = k then Real.sqrt (m / d) * z j else 0) +
            (if (k : ℕ) < (j : ℕ) then (-1 / Real.sqrt (m * d)) * z j else 0)) :=
          Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = Real.sqrt (m / d) * z k +
            (-1 / Real.sqrt (m * d)) * (∑ j : Fin n, if (k : ℕ) < (j : ℕ) then z j else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ite_true, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  have hsd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  have hc1 : Real.sqrt (m / d) + 1 / Real.sqrt (m * d) = Real.sqrt (d / m) := by
    have hmd : Real.sqrt (m / d) = m / Real.sqrt (m * d) := by
      rw [Real.sqrt_div hm_pos.le, Real.sqrt_mul hm_pos.le,
        div_eq_div_iff hsd (mul_ne_zero hsm hsd), ← mul_assoc, Real.mul_self_sqrt hm_pos.le]
    rw [hmd, ← add_div, hdm, Real.sqrt_div hd_pos.le, Real.sqrt_mul hm_pos.le,
      div_eq_div_iff (mul_ne_zero hsm hsd) hsm, mul_comm (Real.sqrt m) (Real.sqrt d),
      ← mul_assoc, Real.mul_self_sqrt hd_pos.le]
  have hc2 : 1 / Real.sqrt (m * d) = Real.sqrt (d / m) * (1 / d) := by
    rw [Real.sqrt_div hd_pos.le, Real.sqrt_mul hm_pos.le, mul_one_div, div_div,
      div_eq_div_iff (mul_ne_zero hsm hsd) (mul_ne_zero hsm hd_pos.ne'),
      one_mul, ← mul_assoc, mul_comm (Real.sqrt d) (Real.sqrt m), mul_assoc,
      Real.mul_self_sqrt hd_pos.le]
  rw [hmulvec, hgt_sum]
  calc Real.sqrt (m / d) * z k + (-1 / Real.sqrt (m * d)) *
        (-(z k + ∑ j : Fin n, if (j : ℕ) < (k : ℕ) then z j else 0))
      = (Real.sqrt (m / d) + 1 / Real.sqrt (m * d)) * z k +
          (1 / Real.sqrt (m * d)) * (∑ j : Fin n, if (j : ℕ) < (k : ℕ) then z j else 0) := by
        ring
    _ = Real.sqrt (d / m) * (z k + (1 / d) *
          ∑ j : Fin n, if (j : ℕ) < (k : ℕ) then z j else 0) := by
        rw [hc1, hc2]; ring

/-- Row `n - 2` of `helmertMatrix n *ᵥ z` equals `√(1 / 2) * (z (n - 2) - z (n - 1))` (`3 ≤ n`). -/
theorem helmertMatrix_sub_two_mulVec {n : ℕ} (hn : 3 ≤ n) (z : Fin n → ℝ) :
    (helmertMatrix n *ᵥ z) ⟨n - 2, by omega⟩ =
      Real.sqrt (1 / 2) * (z ⟨n - 2, by omega⟩ - z ⟨n - 1, by omega⟩) := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ j : Fin n, helmertMatrix n ⟨n - 2, by omega⟩ j * z j =
      (if j = ⟨n - 2, by omega⟩ then Real.sqrt (1 / 2) * z j else 0) -
        (if j = ⟨n - 1, by omega⟩ then Real.sqrt (1 / 2) * z j else 0) := fun j ↦ by
    rw [helmertMatrix_sub_two_apply hn j]
    rcases lt_trichotomy (j : ℕ) (n - 2) with hlt | heq | hgt
    · rw [ite_eq_left hlt, zero_mul, ite_eq_right (Fin.ne_of_val_ne hlt.ne),
        ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)), sub_zero]
    · rw [ite_eq_right (by omega : ¬ (j : ℕ) < n - 2), ite_eq_left heq,
        ite_eq_left (Fin.ext heq), ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)), sub_zero]
    · have hj1 : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [ite_eq_right (by omega : ¬ (j : ℕ) < n - 2),
        ite_eq_right (by omega : ¬ (j : ℕ) = n - 2),
        ite_eq_right (Fin.ne_of_val_ne hgt.ne'), ite_eq_left hj1, zero_sub]
      ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]; ring

/-- Final row `n - 1` of `helmertMatrix n *ᵥ z` equals `(1 / √n) * ∑ j, z j` (`1 ≤ n`). -/
theorem helmertMatrix_last_mulVec {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℝ) :
    (helmertMatrix n *ᵥ z) ⟨n - 1, by omega⟩ = (1 / Real.sqrt n) * ∑ j : Fin n, z j := by
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [helmertMatrix_def, Matrix.of_apply, ite_eq_left (by dsimp; omega)]

/-- `studentizedStrictDomain n` is open in `Fin (n - 2) → ℝ`. -/
theorem isOpen_studentizedStrictDomain (n : ℕ) : IsOpen (studentizedStrictDomain n) := by
  rw [studentizedStrictDomain_def, Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun idx ↦ ?_
  by_cases h0 : (idx : ℕ) = 0
  · simp only [ite_eq_left h0]
    exact (isOpen_lt continuous_const (continuous_apply idx)).inter
      (isOpen_lt (continuous_apply idx) continuous_const)
  · simp only [ite_eq_right h0]
    let k : ℕ := (idx : ℕ) + 1
    let prev : Fin (n - 2) := ⟨(idx : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) idx.isLt⟩
    have hsqrt : Continuous (fun t : Fin (n - 2) → ℝ ↦ Real.sqrt (sphereResidual (k - 1) t)) :=
      Real.continuous_sqrt.comp (continuous_sphereResidual (k - 1))
    exact (isOpen_lt ((continuous_const.mul (continuous_apply prev)).max hsqrt.neg)
      (continuous_apply idx)).inter
      (isOpen_lt (continuous_apply idx) (hsqrt.neg.div_const _))

/-- `studentizedStrictDomain n` is Borel measurable in `Fin (n - 2) → ℝ`. -/
theorem measurableSet_studentizedStrictDomain (n : ℕ) :
    MeasurableSet (studentizedStrictDomain n) :=
  (isOpen_studentizedStrictDomain n).measurableSet

end Papers.arxiv_2207_11473
