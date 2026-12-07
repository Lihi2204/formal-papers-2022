module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huangjun Zhu, Yunting Li, Tianyi Chen,
   "Efficient Verification of Ground States of Frustration-Free Hamiltonians", arXiv:2206.15292
   (v1), https://arxiv.org/abs/2206.15292, DOI: https://doi.org/10.22331/q-2024-01-10-1221.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2206_15292.Preliminaries

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Quantum Union Bound and Spectral Gap of Averaged Projectors

This module formalizes the spectral gap lower bound for an average of `m` orthogonal projectors
in terms of the norm of their ordered product (`arXiv:2206.15292v3`), proved under standard Lean
axioms via the symmetric quantum union bound of O'Donnell and Venkateswaran, together with the
exact two-projector formula and the two-dimensional saturation witness.

## Main declarations

- `prodListOp`: ordered product of a list of bounded linear operators on a complex Hilbert space,
  with `@[simp]` lemmas for `[]`, `::`, `++`, and adjoints, plus singleton and operator-norm `≤ 1`
  lemmas on orthogonal projectors.
- `one_sub_prodListOp_ofFn_apply`, `sum_norm_one_sub_mul_prefix_sq`: operator telescoping identity
  and Pythagorean prefix-norm sum identity for `m` orthogonal projectors.
- `inner_prodListOp_sub_sq_le`, `quantumUnionBound_sqrt`, `quantumUnionBound_div_apply`,
  `quantumUnionBound_symm`, `quantumUnionBound_list_symm`: symmetric quantum union bound
  `1 ≤ x + √(1 - x²) √y` and `(1 - s) / (1 + s) ≤ y` for unit vectors.
- `one_sub_norm_avg_proj_ge`, `one_sub_norm_avg_proj_list_ge`: lower bound
  `(1 - ‖P₁ ⋯ P_m‖) / (m (1 + ‖P₁ ⋯ P_m‖)) ≤ 1 - ‖(1 / m) ∑_j P_j‖` for `m ≥ 1` orthogonal
  projectors.
- `one_sub_norm_avg_two_proj_ge`, `one_sub_norm_avg_two_proj`, `one_sub_norm_avg_two_proj_eq_iff`:
  two-projector lower bound and exact identity
  `1 - ‖(P₁ + P₂) / 2‖ = (1 - ‖P₁ P₂‖) / 2 ↔ P₁ ≠ 0 ∨ P₂ ≠ 0`.
- `exists_proj_saturation_gapSumProd`: explicit rank-one orthogonal projectors on `ℂ²` saturating
  the `m`-projector spectral gap bound for all `m ≥ 2`.
- `exists_zero_proj_two_proj_gap_counterexample`: genuine counterexample on `ℂ²` (`P₁ = P₂ = 0`)
  showing why `P₁ ≠ 0 ∨ P₂ ≠ 0` is required for the exact two-projector equality in
  `one_sub_norm_avg_two_proj`.

## Source correspondence

- Lemma 5 (`EVGS.tex:988-992`):
  `one_sub_norm_avg_proj_ge`, `one_sub_norm_avg_proj_list_ge`.
- Lemma 5, two-projector identity (`EVGS.tex:993-996`):
  `one_sub_norm_avg_two_proj_ge`, `one_sub_norm_avg_two_proj`, `one_sub_norm_avg_two_proj_eq_iff`,
  `exists_zero_proj_two_proj_gap_counterexample`.
- Lemma 5 post-lemma saturation remark (`EVGS.tex:997-1002`):
  `exists_proj_saturation_gapSumProd`.
- Appendix B (`EVGS.tex:1976-2005`):
  `quantumUnionBound_sqrt`, `quantumUnionBound_div_apply`, `quantumUnionBound_symm`.

## Formalization Notes

In Lemma 5 (`EVGS.tex:988-997, 1978` of `arXiv:2206.15292v3`), the two-projector identity
`1 - ‖(P₁ + P₂) / 2‖ = (1 - ‖P₁ P₂‖) / 2` is stated for arbitrary orthogonal projectors `P₁, P₂`
without excluding `P₁ = P₂ = 0`. When `P₁ = P₂ = 0`, the left-hand side equals `1` while the
right-hand side equals `1 / 2` (`exists_zero_proj_two_proj_gap_counterexample`). The lower bound
`1 - ‖(P₁ + P₂) / 2‖ ≥ (1 - ‖P₁ P₂‖) / 2` (`one_sub_norm_avg_two_proj_ge`) holds unconditionally,
and exact equality holds if and only if `P₁ ≠ 0 ∨ P₂ ≠ 0` (`one_sub_norm_avg_two_proj_eq_iff`).
-/

public section

namespace Papers.arxiv_2206_15292

section ProdListOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Ordered product `P₁ P₂ ⋯ P_m` of a list of bounded linear operators on a complex inner product
space. -/
@[expose]
def prodListOp (Ps : List (H →L[ℂ] H)) : H →L[ℂ] H :=
  Ps.prod

lemma prodListOp_def (Ps : List (H →L[ℂ] H)) : prodListOp Ps = Ps.prod := rfl

@[simp]
theorem prodListOp_nil : prodListOp ([] : List (H →L[ℂ] H)) = 1 := rfl

@[simp]
theorem prodListOp_cons (P : H →L[ℂ] H) (Ps : List (H →L[ℂ] H)) :
    prodListOp (P :: Ps) = P * prodListOp Ps := rfl

theorem prodListOp_singleton (P : H →L[ℂ] H) : prodListOp [P] = P :=
  mul_one P

@[simp]
theorem prodListOp_append (Ps Qs : List (H →L[ℂ] H)) :
    prodListOp (Ps ++ Qs) = prodListOp Ps * prodListOp Qs :=
  List.prod_append

/-- Operator telescoping identity for a finite family `P : Fin m → (H →L[ℂ] H)`:
`(1 - P_0 ⋯ P_{m-1}) ψ = ∑_j (P_0 ⋯ P_{j-1}) ((1 - P_j) ψ)`. -/
theorem one_sub_prodListOp_ofFn_apply {m : ℕ} (P : Fin m → (H →L[ℂ] H)) (ψ : H) :
    (1 - prodListOp (List.ofFn P)) ψ =
      ∑ j : Fin m,
        prodListOp (List.ofFn (fun i : Fin j.val ↦ P (Fin.castLE j.isLt.le i))) ((1 - P j) ψ) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [List.ofFn_succ', List.concat_eq_append, prodListOp_append, prodListOp_singleton]
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ j : Fin m,
        (fun i : Fin (Fin.castSucc j).val ↦ P (Fin.castLE (Fin.castSucc j).isLt.le i)) =
          fun i : Fin j.val ↦ P (Fin.castSucc (Fin.castLE j.isLt.le i)) := by
      intro j
      rfl
    have hlast :
        List.ofFn (fun i : Fin (Fin.last m).val ↦ P (Fin.castLE (Fin.last m).isLt.le i)) =
          List.ofFn (fun i : Fin m ↦ P i.castSucc) :=
      rfl
    simp only [hcast, hlast]
    rw [← ih (fun i ↦ P i.castSucc)]
    simp only [sub_apply, one_apply_eq_self, mul_apply_eq_comp, map_sub]
    abel

section Complete

variable [CompleteSpace H]

@[simp]
theorem star_prodListOp (Ps : List (H →L[ℂ] H)) :
    star (prodListOp Ps) = prodListOp (Ps.reverse.map star) := by
  induction Ps with
  | nil => simp
  | cons P Ps ih =>
    rw [prodListOp_cons, star_mul, ih, List.reverse_cons, List.map_append, List.map_singleton,
      prodListOp_append, prodListOp_singleton]

private lemma list_map_star_eq_self {Qs : List (H →L[ℂ] H)}
    (hQs : ∀ Q ∈ Qs, IsOrthProj Q) :
    Qs.map star = Qs := by
  induction Qs with
  | nil => rfl
  | cons Q Qs ih =>
    simp only [List.map_cons, (hQs Q List.mem_cons_self).1.star_eq,
      ih fun R hR ↦ hQs R (List.mem_cons_of_mem Q hR)]

/-- For a list of orthogonal projectors, the adjoint of their ordered product is the product in
reverse order. -/
theorem star_prodListOp_of_isOrthProj {Ps : List (H →L[ℂ] H)}
    (hPs : ∀ P ∈ Ps, IsOrthProj P) :
    star (prodListOp Ps) = prodListOp Ps.reverse := by
  rw [star_prodListOp, list_map_star_eq_self (fun P hP ↦ hPs P (List.mem_reverse.mp hP))]

/-- Reversing a list of orthogonal projectors preserves the operator norm of their product. -/
theorem norm_prodListOp_reverse_of_isOrthProj {Ps : List (H →L[ℂ] H)}
    (hPs : ∀ P ∈ Ps, IsOrthProj P) :
    ‖prodListOp Ps.reverse‖ = ‖prodListOp Ps‖ := by
  rw [← star_prodListOp_of_isOrthProj hPs, norm_star]

/-- The ordered product of any list of orthogonal projectors has operator norm at most `1`. -/
theorem norm_prodListOp_le_one {Ps : List (H →L[ℂ] H)}
    (hPs : ∀ P ∈ Ps, IsOrthProj P) :
    ‖prodListOp Ps‖ ≤ 1 := by
  induction Ps with
  | nil =>
    exact isOrthProj_one.norm_le_one
  | cons P Ps ih =>
    have hP : IsOrthProj P := hPs P List.mem_cons_self
    have hPs' : ∀ Q ∈ Ps, IsOrthProj Q := fun Q hQ ↦ hPs Q (List.mem_cons_of_mem P hQ)
    calc
      ‖prodListOp (P :: Ps)‖ = ‖P * prodListOp Ps‖ := rfl
      _ ≤ ‖P‖ * ‖prodListOp Ps‖ := norm_mul_le P (prodListOp Ps)
      _ ≤ 1 * 1 := mul_le_mul hP.norm_le_one (ih hPs') (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- The ordered product of an indexed family of orthogonal projectors has operator norm at most
`1`. -/
theorem norm_prodListOp_ofFn_le_one {m : ℕ} {P : Fin m → (H →L[ℂ] H)}
    (hP : ∀ j, IsOrthProj (P j)) :
    ‖prodListOp (List.ofFn P)‖ ≤ 1 :=
  norm_prodListOp_le_one (List.forall_mem_ofFn_iff.mpr hP)

/-- Applying `prodListOp Ps` for orthogonal projectors `Ps` never increases vector norms. -/
theorem norm_prodListOp_apply_le {Ps : List (H →L[ℂ] H)}
    (hPs : ∀ P ∈ Ps, IsOrthProj P) (ψ : H) :
    ‖prodListOp Ps ψ‖ ≤ ‖ψ‖ := by
  calc
    ‖prodListOp Ps ψ‖ ≤ ‖prodListOp Ps‖ * ‖ψ‖ := (prodListOp Ps).le_opNorm ψ
    _ ≤ 1 * ‖ψ‖ := mul_le_mul_of_nonneg_right (norm_prodListOp_le_one hPs) (norm_nonneg ψ)
    _ = ‖ψ‖ := one_mul ‖ψ‖

private lemma reverse_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).reverse = List.ofFn (fun i : Fin n ↦ f (Fin.rev i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.reverse_cons, ih (fun i ↦ f i.succ)]
    rw [List.ofFn_succ', List.concat_eq_append]
    simp [Fin.rev_castSucc, Fin.rev_last]

/-- Pythagorean norm-sum identity for sequentially applied orthogonal projectors:
`∑_j ‖(1 - P_j) (P_{j-1} ⋯ P_0 ψ)‖² = ‖ψ‖² - ‖P_{m-1} ⋯ P_0 ψ‖²`. -/
theorem sum_norm_one_sub_mul_prefix_sq {m : ℕ} {P : Fin m → (H →L[ℂ] H)}
    (hP : ∀ j, IsOrthProj (P j)) (ψ : H) :
    ∑ j : Fin m,
      ‖(1 - P j)
        (prodListOp ((List.ofFn (fun i : Fin j.val ↦ P (Fin.castLE j.isLt.le i))).reverse) ψ)‖ ^ 2 =
      ‖ψ‖ ^ 2 - ‖prodListOp (List.ofFn (fun i : Fin m ↦ P (Fin.rev i))) ψ‖ ^ 2 := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ j : Fin m,
        (fun i : Fin (Fin.castSucc j).val ↦ P (Fin.castLE (Fin.castSucc j).isLt.le i)) =
          fun i : Fin j.val ↦ P (Fin.castSucc (Fin.castLE j.isLt.le i)) := by
      intro j
      rfl
    have hlast :
        List.ofFn (fun i : Fin (Fin.last m).val ↦ P (Fin.castLE (Fin.last m).isLt.le i)) =
          List.ofFn (fun i : Fin m ↦ P i.castSucc) :=
      rfl
    have hrev_ofFn :
        (List.ofFn (fun i : Fin m ↦ P i.castSucc)).reverse =
          List.ofFn (fun i : Fin m ↦ P (Fin.castSucc (Fin.rev i))) :=
      reverse_ofFn (fun i : Fin m ↦ P i.castSucc)
    have hrev_succ :
        List.ofFn (fun i : Fin (m + 1) ↦ P (Fin.rev i)) =
          P (Fin.last m) :: List.ofFn (fun i : Fin m ↦ P (Fin.castSucc (Fin.rev i))) := by
      rw [List.ofFn_succ]
      simp [Fin.rev_zero, Fin.rev_succ]
    simp only [hcast, hlast]
    rw [ih (fun j ↦ hP (Fin.castSucc j)), hrev_ofFn, hrev_succ, prodListOp_cons]
    set u := prodListOp (List.ofFn (fun i : Fin m ↦ P (Fin.castSucc (Fin.rev i)))) ψ
    have hpyth := (hP (Fin.last m)).norm_sq_add_norm_sq_one_sub u
    change (‖ψ‖ ^ 2 - ‖u‖ ^ 2) + ‖(1 - P (Fin.last m)) u‖ ^ 2 =
      ‖ψ‖ ^ 2 - ‖P (Fin.last m) u‖ ^ 2
    linarith

/-- Cauchy–Schwarz telescoping bound for a list of orthogonal projectors `Ps`:
`‖⟨prodListOp Ps ψ - ψ, φ⟩‖² ≤ (‖ψ‖² - ‖prodListOp Ps ψ‖²) ∑_{P ∈ Ps} ‖(1 - P) φ‖²`. -/
theorem inner_prodListOp_sub_sq_le {Ps : List (H →L[ℂ] H)}
    (hPs : ∀ P ∈ Ps, IsOrthProj P) (ψ φ : H) :
    ‖inner ℂ (prodListOp Ps ψ - ψ) φ‖ ^ 2 ≤
      (‖ψ‖ ^ 2 - ‖prodListOp Ps ψ‖ ^ 2) * (Ps.map fun P ↦ ‖(1 - P) φ‖ ^ 2).sum := by
  induction Ps with
  | nil =>
    simp
  | cons P Ps ih =>
    have hP : IsOrthProj P := hPs P List.mem_cons_self
    have hPs' : ∀ Q ∈ Ps, IsOrthProj Q := fun Q hQ ↦ hPs Q (List.mem_cons_of_mem P hQ)
    set B := prodListOp Ps
    have hdecomp : P (B ψ) - ψ = -((1 - P) (B ψ)) + (B ψ - ψ) := by
      simp only [sub_apply, one_apply_eq_self]
      abel
    have hproj_inner : inner ℂ ((1 - P) (B ψ)) φ = inner ℂ ((1 - P) (B ψ)) ((1 - P) φ) := by
      have hadj : (1 - P).adjoint = 1 - P := hP.one_sub.1.adjoint_eq
      have hidem : (1 - P) ((1 - P) (B ψ)) = (1 - P) (B ψ) := by
        change ((1 - P) * (1 - P)) (B ψ) = (1 - P) (B ψ)
        rw [hP.one_sub.2]
      calc
        inner ℂ ((1 - P) (B ψ)) φ = inner ℂ ((1 - P) ((1 - P) (B ψ))) φ := by rw [hidem]
        _ = inner ℂ ((1 - P).adjoint ((1 - P) (B ψ))) φ := by rw [hadj]
        _ = inner ℂ ((1 - P) (B ψ)) ((1 - P) φ) :=
          ContinuousLinearMap.adjoint_inner_left (1 - P) φ ((1 - P) (B ψ))
    set u := ‖inner ℂ (P (B ψ) - ψ) φ‖
    set a₁ := ‖(1 - P) (B ψ)‖
    set b₁ := ‖(1 - P) φ‖
    set w := ‖inner ℂ (B ψ - ψ) φ‖
    set A₂ := ‖ψ‖ ^ 2 - ‖B ψ‖ ^ 2
    set B₂ := (Ps.map fun Q ↦ ‖(1 - Q) φ‖ ^ 2).sum
    have hu_le : u ≤ a₁ * b₁ + w := by
      calc
        u = ‖-inner ℂ ((1 - P) (B ψ)) φ + inner ℂ (B ψ - ψ) φ‖ := by
          rw [← inner_neg_left, ← inner_add_left, ← hdecomp]
        _ ≤ ‖-inner ℂ ((1 - P) (B ψ)) φ‖ + w := norm_add_le _ _
        _ = ‖inner ℂ ((1 - P) (B ψ)) ((1 - P) φ)‖ + w := by rw [norm_neg, hproj_inner]
        _ ≤ a₁ * b₁ + w := add_le_add_left (norm_inner_le_norm _ _) w
    have hA₂_nn : 0 ≤ A₂ := by
      have hle := norm_prodListOp_apply_le hPs' ψ
      nlinarith [norm_nonneg (B ψ), norm_nonneg ψ]
    have hB₂_nn : 0 ≤ B₂ := by
      refine List.sum_nonneg ?_
      intro r hr
      rcases List.mem_map.mp hr with ⟨Q, _, rfl⟩
      exact sq_nonneg _
    have hw_sq : w ^ 2 ≤ A₂ * B₂ := ih hPs'
    set sA := Real.sqrt A₂
    set sB := Real.sqrt B₂
    have hsA_sq : sA ^ 2 = A₂ := Real.sq_sqrt hA₂_nn
    have hsB_sq : sB ^ 2 = B₂ := Real.sq_sqrt hB₂_nn
    have hw_le : w ≤ sA * sB := by
      have hsq : w ^ 2 ≤ (sA * sB) ^ 2 := by
        rw [mul_pow, hsA_sq, hsB_sq]
        exact hw_sq
      nlinarith [norm_nonneg (inner ℂ (B ψ - ψ) φ), mul_nonneg (Real.sqrt_nonneg A₂)
        (Real.sqrt_nonneg B₂), sq_nonneg (w - sA * sB)]
    have hpyth := hP.norm_sq_add_norm_sq_one_sub (B ψ)
    have hsum_A : a₁ ^ 2 + A₂ = ‖ψ‖ ^ 2 - ‖P (B ψ)‖ ^ 2 := by linarith
    change u ^ 2 ≤ (‖ψ‖ ^ 2 - ‖P (B ψ)‖ ^ 2) * (b₁ ^ 2 + B₂)
    rw [← hsum_A, ← hsA_sq, ← hsB_sq]
    have hab_nn : 0 ≤ a₁ * b₁ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hw_nn : 0 ≤ w := norm_nonneg _
    have hu_nn : 0 ≤ u := norm_nonneg _
    nlinarith [sq_nonneg (a₁ * sB - b₁ * sA)]

/-- Symmetric quantum union bound in square-root form for a list of orthogonal projectors `Ps` and
any unit vector `ψ`:
`1 ≤ ‖prodListOp Ps ψ‖ + √(1 - ‖prodListOp Ps ψ‖²) √(∑_{P ∈ Ps} ‖(1 - P) ψ‖²)`. -/
theorem quantumUnionBound_list_sqrt {Ps : List (H →L[ℂ] H)}
    (hPs : ∀ P ∈ Ps, IsOrthProj P) {ψ : H} (hψ : ‖ψ‖ = 1) :
    1 ≤ ‖prodListOp Ps ψ‖ +
      Real.sqrt (1 - ‖prodListOp Ps ψ‖ ^ 2) *
        Real.sqrt ((Ps.map fun P ↦ ‖(1 - P) ψ‖ ^ 2).sum) := by
  set x := ‖prodListOp Ps ψ‖
  set y := (Ps.map fun P ↦ ‖(1 - P) ψ‖ ^ 2).sum
  have hx_le : x ≤ 1 := by simpa [x, hψ] using norm_prodListOp_apply_le hPs ψ
  have hx_nn : 0 ≤ x := norm_nonneg _
  have h1x_nn : 0 ≤ 1 - x := sub_nonneg.mpr hx_le
  have h1x2_nn : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hy_nn : 0 ≤ y := by
    refine List.sum_nonneg ?_
    intro r hr
    rcases List.mem_map.mp hr with ⟨P, _, rfl⟩
    exact sq_nonneg _
  have hre_le : 1 - x ≤ ‖inner ℂ (prodListOp Ps ψ - ψ) ψ‖ := by
    have hself : Complex.re (inner ℂ ψ ψ) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hψ]
      norm_num
    have hcs : Complex.re (inner ℂ (prodListOp Ps ψ) ψ) ≤ x := by
      calc
        Complex.re (inner ℂ (prodListOp Ps ψ) ψ) ≤ ‖inner ℂ (prodListOp Ps ψ) ψ‖ :=
          Complex.re_le_norm _
        _ ≤ x * ‖ψ‖ := norm_inner_le_norm _ _
        _ = x := by rw [hψ, mul_one]
    have hsub : 1 - Complex.re (inner ℂ (prodListOp Ps ψ) ψ) =
        -Complex.re (inner ℂ (prodListOp Ps ψ - ψ) ψ) := by
      rw [inner_sub_left, Complex.sub_re, hself]
      ring
    calc
      1 - x ≤ 1 - Complex.re (inner ℂ (prodListOp Ps ψ) ψ) := by linarith
      _ = -Complex.re (inner ℂ (prodListOp Ps ψ - ψ) ψ) := hsub
      _ = Complex.re (-(inner ℂ (prodListOp Ps ψ - ψ) ψ)) := (Complex.neg_re _).symm
      _ ≤ ‖-(inner ℂ (prodListOp Ps ψ - ψ) ψ)‖ := Complex.re_le_norm _
      _ = ‖inner ℂ (prodListOp Ps ψ - ψ) ψ‖ := norm_neg _
  have hsq : (1 - x) ^ 2 ≤ (1 - x ^ 2) * y := by
    calc
      (1 - x) ^ 2 ≤ ‖inner ℂ (prodListOp Ps ψ - ψ) ψ‖ ^ 2 :=
        pow_le_pow_left₀ h1x_nn hre_le 2
      _ ≤ (1 - x ^ 2) * y := by
        simpa [x, y, hψ] using inner_prodListOp_sub_sq_le hPs ψ ψ
  have hsqrt_le : 1 - x ≤ Real.sqrt (1 - x ^ 2) * Real.sqrt y := by
    rw [← Real.sqrt_mul h1x2_nn, ← Real.sqrt_sq h1x_nn]
    exact Real.sqrt_le_sqrt hsq
  linarith

/-- Symmetric quantum union bound in square-root form for an `m`-tuple of orthogonal projectors
and a unit vector `ψ`:
`1 ≤ ‖(P_0 ⋯ P_{m-1}) ψ‖ + √(1 - ‖(P_0 ⋯ P_{m-1}) ψ‖²) √(∑_j ‖(1 - P_j) ψ‖²)`. -/
theorem quantumUnionBound_sqrt {m : ℕ} {P : Fin m → (H →L[ℂ] H)}
    (hP : ∀ j, IsOrthProj (P j)) {ψ : H} (hψ : ‖ψ‖ = 1) :
    1 ≤ ‖prodListOp (List.ofFn P) ψ‖ +
      Real.sqrt (1 - ‖prodListOp (List.ofFn P) ψ‖ ^ 2) *
        Real.sqrt (∑ j : Fin m, ‖(1 - P j) ψ‖ ^ 2) := by
  have h := quantumUnionBound_list_sqrt (List.forall_mem_ofFn_iff.mpr hP) hψ
  have hmap : ((List.ofFn P).map fun Q ↦ ‖(1 - Q) ψ‖ ^ 2).sum =
      ∑ j : Fin m, ‖(1 - P j) ψ‖ ^ 2 := by
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  rwa [hmap] at h

/-- Rational-form quantum union bound for a list of orthogonal projectors `Ps` and a unit vector
`ψ`: `(1 - ‖prodListOp Ps ψ‖) / (1 + ‖prodListOp Ps ψ‖) ≤ ∑_{P ∈ Ps} ‖(1 - P) ψ‖²`. -/
theorem quantumUnionBound_list_div_apply {Ps : List (H →L[ℂ] H)}
    (hPs : ∀ P ∈ Ps, IsOrthProj P) {ψ : H} (hψ : ‖ψ‖ = 1) :
    (1 - ‖prodListOp Ps ψ‖) / (1 + ‖prodListOp Ps ψ‖) ≤
      (Ps.map fun P ↦ ‖(1 - P) ψ‖ ^ 2).sum := by
  set x := ‖prodListOp Ps ψ‖
  set y := (Ps.map fun P ↦ ‖(1 - P) ψ‖ ^ 2).sum
  have hx_le : x ≤ 1 := by simpa [x, hψ] using norm_prodListOp_apply_le hPs ψ
  have hx_nn : 0 ≤ x := norm_nonneg _
  have hy_nn : 0 ≤ y := by
    refine List.sum_nonneg ?_
    intro r hr
    rcases List.mem_map.mp hr with ⟨P, _, rfl⟩
    exact sq_nonneg _
  by_cases hx1 : x = 1
  · rw [hx1, sub_self, zero_div]
    exact hy_nn
  · have hx_lt : x < 1 := lt_of_le_of_ne hx_le hx1
    have hpos_sub : 0 < 1 - x := sub_pos.mpr hx_lt
    have hpos_add : 0 < 1 + x := by linarith
    have hsqrt := quantumUnionBound_list_sqrt hPs hψ
    change 1 ≤ x + Real.sqrt (1 - x ^ 2) * Real.sqrt y at hsqrt
    have hle : 1 - x ≤ Real.sqrt (1 - x ^ 2) * Real.sqrt y := by linarith
    have h1x2_nn : 0 ≤ 1 - x ^ 2 := by nlinarith
    have hsq : (1 - x) ^ 2 ≤ (1 - x ^ 2) * y := by
      have hpow := pow_le_pow_left₀ hpos_sub.le hle 2
      rwa [mul_pow, Real.sq_sqrt h1x2_nn, Real.sq_sqrt hy_nn] at hpow
    have hfac : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
    rw [hfac] at hsq
    have hmul : 1 - x ≤ (1 + x) * y := by nlinarith
    exact (div_le_iff₀ hpos_add).mpr (by linarith)

/-- Rational-form quantum union bound for a list of orthogonal projectors `Ps` in terms of the
operator norm `s = ‖prodListOp Ps‖`:
`(1 - ‖prodListOp Ps‖) / (1 + ‖prodListOp Ps‖) ≤ ∑_{P ∈ Ps} ‖(1 - P) ψ‖²` for unit `ψ`. -/
theorem quantumUnionBound_list_symm {Ps : List (H →L[ℂ] H)}
    (hPs : ∀ P ∈ Ps, IsOrthProj P) {ψ : H} (hψ : ‖ψ‖ = 1) :
    (1 - ‖prodListOp Ps‖) / (1 + ‖prodListOp Ps‖) ≤
      (Ps.map fun P ↦ ‖(1 - P) ψ‖ ^ 2).sum := by
  have hx_le_s : ‖prodListOp Ps ψ‖ ≤ ‖prodListOp Ps‖ := by
    simpa [hψ] using (prodListOp Ps).le_opNorm ψ
  have hx_nn : 0 ≤ ‖prodListOp Ps ψ‖ := norm_nonneg _
  have hs_nn : 0 ≤ ‖prodListOp Ps‖ := norm_nonneg _
  have hmono : (1 - ‖prodListOp Ps‖) / (1 + ‖prodListOp Ps‖) ≤
      (1 - ‖prodListOp Ps ψ‖) / (1 + ‖prodListOp Ps ψ‖) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  exact hmono.trans (quantumUnionBound_list_div_apply hPs hψ)

/-- Rational-form quantum union bound for an `m`-tuple of orthogonal projectors at a unit vector
`ψ`: `(1 - ‖(P_0 ⋯ P_{m-1}) ψ‖) / (1 + ‖(P_0 ⋯ P_{m-1}) ψ‖) ≤ ∑_j ‖(1 - P_j) ψ‖²`. -/
theorem quantumUnionBound_div_apply {m : ℕ} {P : Fin m → (H →L[ℂ] H)}
    (hP : ∀ j, IsOrthProj (P j)) {ψ : H} (hψ : ‖ψ‖ = 1) :
    (1 - ‖prodListOp (List.ofFn P) ψ‖) / (1 + ‖prodListOp (List.ofFn P) ψ‖) ≤
      ∑ j : Fin m, ‖(1 - P j) ψ‖ ^ 2 := by
  have h := quantumUnionBound_list_div_apply (List.forall_mem_ofFn_iff.mpr hP) hψ
  have hmap : ((List.ofFn P).map fun Q ↦ ‖(1 - Q) ψ‖ ^ 2).sum =
      ∑ j : Fin m, ‖(1 - P j) ψ‖ ^ 2 := by
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  rwa [hmap] at h

/-- Symmetric quantum union bound for an `m`-tuple of orthogonal projectors in terms of
`s = ‖prodListOp (List.ofFn P)‖`:
`(1 - s) / (1 + s) ≤ ∑_j ‖(1 - P_j) ψ‖²` for every unit vector `ψ`. -/
theorem quantumUnionBound_symm {m : ℕ} {P : Fin m → (H →L[ℂ] H)}
    (hP : ∀ j, IsOrthProj (P j)) {ψ : H} (hψ : ‖ψ‖ = 1) :
    (1 - ‖prodListOp (List.ofFn P)‖) / (1 + ‖prodListOp (List.ofFn P)‖) ≤
      ∑ j : Fin m, ‖(1 - P j) ψ‖ ^ 2 := by
  have h := quantumUnionBound_list_symm (List.forall_mem_ofFn_iff.mpr hP) hψ
  have hmap : ((List.ofFn P).map fun Q ↦ ‖(1 - Q) ψ‖ ^ 2).sum =
      ∑ j : Fin m, ‖(1 - P j) ψ‖ ^ 2 := by
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  rwa [hmap] at h

private lemma isSelfAdjoint_list_sum {Ps : List (H →L[ℂ] H)}
    (hPs : ∀ P ∈ Ps, IsOrthProj P) :
    IsSelfAdjoint Ps.sum := by
  induction Ps with
  | nil => exact IsSelfAdjoint.zero _
  | cons P Ps ih =>
    rw [List.sum_cons]
    exact (hPs P List.mem_cons_self).1.add
      (ih fun Q hQ ↦ hPs Q (List.mem_cons_of_mem P hQ))

private lemma re_inner_list_sum_eq {Ps : List (H →L[ℂ] H)}
    (hPs : ∀ P ∈ Ps, IsOrthProj P) (x : H) :
    Complex.re (inner ℂ x (Ps.sum x)) = (Ps.map fun P ↦ ‖P x‖ ^ 2).sum := by
  induction Ps with
  | nil => simp
  | cons P Ps ih =>
    rw [List.sum_cons, add_apply, inner_add_right, Complex.add_re, List.map_cons, List.sum_cons,
      ← (hPs P List.mem_cons_self).norm_sq_eq_re_inner,
      ih fun Q hQ ↦ hPs Q (List.mem_cons_of_mem P hQ)]

private lemma list_sum_norm_sq_add_one_sub {Ps : List (H →L[ℂ] H)}
    (hPs : ∀ P ∈ Ps, IsOrthProj P) {ψ : H} (hψ : ‖ψ‖ = 1) :
    (Ps.map fun P ↦ ‖P ψ‖ ^ 2).sum + (Ps.map fun P ↦ ‖(1 - P) ψ‖ ^ 2).sum =
      (Ps.length : ℝ) := by
  induction Ps with
  | nil => simp
  | cons P Ps ih =>
    have hP : IsOrthProj P := hPs P List.mem_cons_self
    have hPs' : ∀ Q ∈ Ps, IsOrthProj Q := fun Q hQ ↦ hPs Q (List.mem_cons_of_mem P hQ)
    have hpyth := hP.norm_sq_add_norm_sq_one_sub ψ
    rw [hψ, one_pow] at hpyth
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [ih hPs']

/-- Spectral gap lower bound for the uniform average of a nonempty list of orthogonal projectors
`Ps`:
`(1 - ‖prodListOp Ps‖) / (Ps.length * (1 + ‖prodListOp Ps‖)) ≤ 1 - ‖(1 / Ps.length) • Ps.sum‖`. -/
theorem one_sub_norm_avg_proj_list_ge {Ps : List (H →L[ℂ] H)} (hPs_len : 1 ≤ Ps.length)
    (hPs : ∀ P ∈ Ps, IsOrthProj P) :
    (1 - ‖prodListOp Ps‖) / ((Ps.length : ℝ) * (1 + ‖prodListOp Ps‖)) ≤
      1 - ‖((1 / (Ps.length : ℝ) : ℂ)) • Ps.sum‖ := by
  set m : ℝ := (Ps.length : ℝ)
  set s : ℝ := ‖prodListOp Ps‖
  set O : H →L[ℂ] H := (((1 / m) : ℝ) : ℂ) • Ps.sum
  have hO_eq : ((1 / (Ps.length : ℝ) : ℂ)) • Ps.sum = O := by
    simp only [O, m, Complex.ofReal_div, Complex.ofReal_one]
  rw [hO_eq]
  have hm1 : 1 ≤ m := Nat.one_le_cast.mpr hPs_len
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  have hs_nn : 0 ≤ s := norm_nonneg _
  have hsa : IsSelfAdjoint O := by
    change star O = O
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, (isSelfAdjoint_list_sum hPs).star_eq]
  have hO_le : ‖O‖ ≤ 1 - (1 - s) / (m * (1 + s)) := by
    rw [O.norm_eq_iSup_rayleighQuotient hsa.isSymmetric]
    apply ciSup_le
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · have h0 : |O.rayleighQuotient 0| = 0 := by simp [ContinuousLinearMap.rayleighQuotient]
      have hdiv_le : (1 - s) / (m * (1 + s)) ≤ 1 := by
        rw [div_le_one (mul_pos hm_pos (by linarith))]
        nlinarith
      linarith
    · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      set ψ : H := ((‖x‖⁻¹ : ℝ) : ℂ) • x
      have hψ : ‖ψ‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnx_pos.le),
          inv_mul_cancel₀ hnx_pos.ne']
      have hx_eq : x = ((‖x‖ : ℝ) : ℂ) • ψ := by
        simp only [ψ, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hnx_pos.ne',
          Complex.ofReal_one, one_smul]
      have hsym_x : Complex.re (inner ℂ (O x) x) = Complex.re (inner ℂ x (O x)) := by
        rw [← inner_conj_symm, Complex.conj_re]
      have hO_x : Complex.re (inner ℂ x (O x)) = ‖x‖ ^ 2 * Complex.re (inner ℂ ψ (O ψ)) := by
        conv_lhs => rw [hx_eq]
        rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
          ← Complex.ofReal_mul, Complex.re_ofReal_mul]
        ring
      have hO_ψ_nn : 0 ≤ Complex.re (inner ℂ ψ (O ψ)) := by
        simp only [O, smul_apply, inner_smul_right, Complex.re_ofReal_mul,
          re_inner_list_sum_eq hPs ψ]
        refine mul_nonneg (by positivity) (List.sum_nonneg ?_)
        intro r hr
        rcases List.mem_map.mp hr with ⟨P, _, rfl⟩
        exact sq_nonneg _
      have hO_ψ_eq :
          Complex.re (inner ℂ ψ (O ψ)) = 1 - (Ps.map fun P ↦ ‖(1 - P) ψ‖ ^ 2).sum / m := by
        simp only [O, smul_apply, inner_smul_right, Complex.re_ofReal_mul,
          re_inner_list_sum_eq hPs ψ]
        have hpyth := list_sum_norm_sq_add_one_sub hPs hψ
        field_simp [hm_pos.ne']
        linarith
      have hqub := quantumUnionBound_list_symm hPs hψ
      have hdiv : (1 - s) / (m * (1 + s)) ≤ (Ps.map fun P ↦ ‖(1 - P) ψ‖ ^ 2).sum / m := by
        have heq : (1 - s) / (m * (1 + s)) = ((1 - s) / (1 + s)) / m := by
          rw [div_div, mul_comm m (1 + s)]
        rw [heq]
        exact div_le_div_of_nonneg_right hqub hm_pos.le
      rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
      change |Complex.re (inner ℂ (O x) x) / ‖x‖ ^ 2| ≤ 1 - (1 - s) / (m * (1 + s))
      have hquot : Complex.re (inner ℂ (O x) x) / ‖x‖ ^ 2 = Complex.re (inner ℂ ψ (O ψ)) := by
        rw [hsym_x, hO_x, mul_div_cancel_left₀ _ (pow_pos hnx_pos 2).ne']
      rw [hquot, abs_of_nonneg hO_ψ_nn, hO_ψ_eq]
      linarith
  linarith

/-- Spectral gap lower bound for the uniform average `O = (1 / m) ∑_j P_j` of `m ≥ 1` orthogonal
projectors `P : Fin m → (H →L[ℂ] H)`:
`(1 - ‖P_0 ⋯ P_{m-1}‖) / (m (1 + ‖P_0 ⋯ P_{m-1}‖)) ≤ 1 - ‖O‖`. -/
theorem one_sub_norm_avg_proj_ge {m : ℕ} (hm : 1 ≤ m)
    {P : Fin m → (H →L[ℂ] H)} (hP : ∀ j, IsOrthProj (P j)) :
    (1 - ‖prodListOp (List.ofFn P)‖) / ((m : ℝ) * (1 + ‖prodListOp (List.ofFn P)‖)) ≤
      1 - ‖((1 / (m : ℝ) : ℂ)) • ∑ j : Fin m, P j‖ := by
  have h := one_sub_norm_avg_proj_list_ge (Ps := List.ofFn P)
    (by simpa using hm) (List.forall_mem_ofFn_iff.mpr hP)
  simpa [List.length_ofFn, List.sum_ofFn] using h

/-- For any two orthogonal projectors `P₁, P₂`, the operator norm of `(P₁ + P₂) / 2` satisfies
`(1 - ‖P₁ * P₂‖) / 2 ≤ 1 - ‖(1 / 2) • (P₁ + P₂)‖`. -/
theorem one_sub_norm_avg_two_proj_ge {P₁ P₂ : H →L[ℂ] H}
    (hP₁ : IsOrthProj P₁) (hP₂ : IsOrthProj P₂) :
    (1 - ‖P₁ * P₂‖) / 2 ≤ 1 - ‖((1 / (2 : ℝ) : ℂ)) • (P₁ + P₂)‖ := by
  set s := ‖P₁ * P₂‖
  set O : H →L[ℂ] H := (((1 / 2) : ℝ) : ℂ) • (P₁ + P₂)
  have hO_eq : ((1 / (2 : ℝ) : ℂ)) • (P₁ + P₂) = O := by
    norm_num [O]
  rw [hO_eq]
  have hs_nn : 0 ≤ s := norm_nonneg _
  have hsa_sum : IsSelfAdjoint (P₁ + P₂) := hP₁.1.add hP₂.1
  have hsa : IsSelfAdjoint O := by
    change star O = O
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, hsa_sum.star_eq]
  have hquad : ∀ ψ : H, ‖ψ‖ = 1 → ‖P₁ ψ‖ ^ 2 + ‖P₂ ψ‖ ^ 2 ≤ 1 + s := by
    intro ψ hψ
    set q := ‖P₁ ψ‖ ^ 2 + ‖P₂ ψ‖ ^ 2
    have hq_nn : 0 ≤ q := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hq_re : q = Complex.re (inner ℂ ψ ((P₁ + P₂) ψ)) := by
      rw [add_apply, inner_add_right, Complex.add_re, ← hP₁.norm_sq_eq_re_inner,
        ← hP₂.norm_sq_eq_re_inner]
    have hq_le_norm : q ≤ ‖(P₁ + P₂) ψ‖ := by
      calc
        q = Complex.re (inner ℂ ψ ((P₁ + P₂) ψ)) := hq_re
        _ ≤ ‖inner ℂ ψ ((P₁ + P₂) ψ)‖ := Complex.re_le_norm _
        _ ≤ ‖ψ‖ * ‖(P₁ + P₂) ψ‖ := norm_inner_le_norm _ _
        _ = ‖(P₁ + P₂) ψ‖ := by rw [hψ, one_mul]
    have hcross : inner ℂ (P₁ ψ) (P₂ ψ) = inner ℂ (P₁ ψ) ((P₁ * P₂) (P₂ ψ)) := by
      have hidem₁ : P₁ (P₁ ψ) = P₁ ψ := by
        change (P₁ * P₁) ψ = P₁ ψ
        rw [hP₁.2]
      have hidem₂ : P₂ (P₂ ψ) = P₂ ψ := by
        change (P₂ * P₂) ψ = P₂ ψ
        rw [hP₂.2]
      calc
        inner ℂ (P₁ ψ) (P₂ ψ) = inner ℂ (P₁ (P₁ ψ)) (P₂ (P₂ ψ)) := by rw [hidem₁, hidem₂]
        _ = inner ℂ (P₁.adjoint (P₁ ψ)) (P₂ (P₂ ψ)) := by rw [hP₁.1.adjoint_eq]
        _ = inner ℂ (P₁ ψ) (P₁ (P₂ (P₂ ψ))) :=
          ContinuousLinearMap.adjoint_inner_left P₁ (P₂ (P₂ ψ)) (P₁ ψ)
        _ = inner ℂ (P₁ ψ) ((P₁ * P₂) (P₂ ψ)) := rfl
    have hcross_re : 2 * Complex.re (inner ℂ (P₁ ψ) (P₂ ψ)) ≤ s * q := by
      have h1 : Complex.re (inner ℂ (P₁ ψ) (P₂ ψ)) ≤ s * ‖P₁ ψ‖ * ‖P₂ ψ‖ := by
        calc
          Complex.re (inner ℂ (P₁ ψ) (P₂ ψ)) ≤ ‖inner ℂ (P₁ ψ) (P₂ ψ)‖ := Complex.re_le_norm _
          _ = ‖inner ℂ (P₁ ψ) ((P₁ * P₂) (P₂ ψ))‖ := by rw [hcross]
          _ ≤ ‖P₁ ψ‖ * ‖(P₁ * P₂) (P₂ ψ)‖ := norm_inner_le_norm _ _
          _ ≤ ‖P₁ ψ‖ * (s * ‖P₂ ψ‖) :=
            mul_le_mul_of_nonneg_left ((P₁ * P₂).le_opNorm (P₂ ψ)) (norm_nonneg _)
          _ = s * ‖P₁ ψ‖ * ‖P₂ ψ‖ := by ring
      nlinarith [sq_nonneg (‖P₁ ψ‖ - ‖P₂ ψ‖)]
    have hnorm_sq : ‖(P₁ + P₂) ψ‖ ^ 2 = q + 2 * Complex.re (inner ℂ (P₁ ψ) (P₂ ψ)) := by
      rw [add_apply, norm_add_sq (𝕜 := ℂ)]
      change ‖P₁ ψ‖ ^ 2 + 2 * Complex.re (inner ℂ (P₁ ψ) (P₂ ψ)) + ‖P₂ ψ‖ ^ 2 =
        q + 2 * Complex.re (inner ℂ (P₁ ψ) (P₂ ψ))
      dsimp [q]
      ring
    have hq_sq : q ^ 2 ≤ (1 + s) * q := by
      have h1 : q ^ 2 ≤ ‖(P₁ + P₂) ψ‖ ^ 2 := pow_le_pow_left₀ hq_nn hq_le_norm 2
      linarith
    nlinarith
  have hO_le : ‖O‖ ≤ (1 + s) / 2 := by
    rw [O.norm_eq_iSup_rayleighQuotient hsa.isSymmetric]
    apply ciSup_le
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · have h0 : |O.rayleighQuotient 0| = 0 := by simp [ContinuousLinearMap.rayleighQuotient]
      linarith
    · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      set ψ : H := ((‖x‖⁻¹ : ℝ) : ℂ) • x
      have hψ : ‖ψ‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnx_pos.le),
          inv_mul_cancel₀ hnx_pos.ne']
      have hx_eq : x = ((‖x‖ : ℝ) : ℂ) • ψ := by
        simp only [ψ, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hnx_pos.ne',
          Complex.ofReal_one, one_smul]
      have hsym_x : Complex.re (inner ℂ (O x) x) = Complex.re (inner ℂ x (O x)) := by
        rw [← inner_conj_symm, Complex.conj_re]
      have hO_x : Complex.re (inner ℂ x (O x)) = ‖x‖ ^ 2 * Complex.re (inner ℂ ψ (O ψ)) := by
        conv_lhs => rw [hx_eq]
        rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
          ← Complex.ofReal_mul, Complex.re_ofReal_mul]
        ring
      have hO_ψ : Complex.re (inner ℂ ψ (O ψ)) = (‖P₁ ψ‖ ^ 2 + ‖P₂ ψ‖ ^ 2) / 2 := by
        simp only [O, smul_apply, add_apply, inner_smul_right, inner_add_right,
          Complex.re_ofReal_mul, Complex.add_re, ← hP₁.norm_sq_eq_re_inner,
          ← hP₂.norm_sq_eq_re_inner]
        ring
      have hO_ψ_nn : 0 ≤ Complex.re (inner ℂ ψ (O ψ)) := by
        rw [hO_ψ]
        positivity
      rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
      change |Complex.re (inner ℂ (O x) x) / ‖x‖ ^ 2| ≤ (1 + s) / 2
      have hquot : Complex.re (inner ℂ (O x) x) / ‖x‖ ^ 2 = Complex.re (inner ℂ ψ (O ψ)) := by
        rw [hsym_x, hO_x, mul_div_cancel_left₀ _ (pow_pos hnx_pos 2).ne']
      rw [hquot, abs_of_nonneg hO_ψ_nn, hO_ψ]
      linarith [hquad ψ hψ]
  linarith

/-- Exact spectral gap identity for the average of two orthogonal projectors `P₁, P₂` that do not
both vanish: `1 - ‖(1 / 2) • (P₁ + P₂)‖ = (1 - ‖P₁ * P₂‖) / 2`. -/
theorem one_sub_norm_avg_two_proj {P₁ P₂ : H →L[ℂ] H}
    (hP₁ : IsOrthProj P₁) (hP₂ : IsOrthProj P₂) (hne : P₁ ≠ 0 ∨ P₂ ≠ 0) :
    1 - ‖((1 / (2 : ℝ) : ℂ)) • (P₁ + P₂)‖ = (1 - ‖P₁ * P₂‖) / 2 := by
  apply le_antisymm _ (one_sub_norm_avg_two_proj_ge hP₁ hP₂)
  set O : H →L[ℂ] H := ((1 / (2 : ℝ) : ℂ)) • (P₁ + P₂)
  have hnorm_O : ‖P₁ + P₂‖ = 2 * ‖O‖ := by
    have hO2 : P₁ + P₂ = (2 : ℂ) • O := by
      simp [O, smul_smul]
    rw [hO2, norm_smul, Complex.norm_ofNat]
  have hnorm_sum_ge_one : 1 ≤ ‖P₁ + P₂‖ := by
    rcases hne with h1 | h2
    · obtain ⟨v, hv⟩ : ∃ v : H, P₁ v ≠ 0 := by
        by_contra hall
        push Not at hall
        exact h1 (ContinuousLinearMap.ext hall)
      set u : H := ((‖P₁ v‖⁻¹ : ℝ) : ℂ) • P₁ v
      have hnpos : 0 < ‖P₁ v‖ := norm_pos_iff.mpr hv
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le),
          inv_mul_cancel₀ hnpos.ne']
      have hP₁u : P₁ u = u := by
        simp only [u, map_smul]
        congr 1
        change (P₁ * P₁) v = P₁ v
        rw [hP₁.2]
      have hre : 1 ≤ Complex.re (inner ℂ u ((P₁ + P₂) u)) := by
        rw [add_apply, inner_add_right, Complex.add_re, ← hP₁.norm_sq_eq_re_inner,
          ← hP₂.norm_sq_eq_re_inner, hP₁u, hu_norm, one_pow]
        linarith [sq_nonneg ‖P₂ u‖]
      calc
        1 ≤ Complex.re (inner ℂ u ((P₁ + P₂) u)) := hre
        _ ≤ ‖inner ℂ u ((P₁ + P₂) u)‖ := Complex.re_le_norm _
        _ ≤ ‖u‖ * ‖(P₁ + P₂) u‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (‖P₁ + P₂‖ * 1) := by
          rw [hu_norm]
          exact mul_le_mul_of_nonneg_left
            (by simpa [hu_norm] using (P₁ + P₂).le_opNorm u) zero_le_one
        _ = ‖P₁ + P₂‖ := by ring
    · obtain ⟨v, hv⟩ : ∃ v : H, P₂ v ≠ 0 := by
        by_contra hall
        push Not at hall
        exact h2 (ContinuousLinearMap.ext hall)
      set u : H := ((‖P₂ v‖⁻¹ : ℝ) : ℂ) • P₂ v
      have hnpos : 0 < ‖P₂ v‖ := norm_pos_iff.mpr hv
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le),
          inv_mul_cancel₀ hnpos.ne']
      have hP₂u : P₂ u = u := by
        simp only [u, map_smul]
        congr 1
        change (P₂ * P₂) v = P₂ v
        rw [hP₂.2]
      have hre : 1 ≤ Complex.re (inner ℂ u ((P₁ + P₂) u)) := by
        rw [add_apply, inner_add_right, Complex.add_re, ← hP₁.norm_sq_eq_re_inner,
          ← hP₂.norm_sq_eq_re_inner, hP₂u, hu_norm, one_pow]
        linarith [sq_nonneg ‖P₁ u‖]
      calc
        1 ≤ Complex.re (inner ℂ u ((P₁ + P₂) u)) := hre
        _ ≤ ‖inner ℂ u ((P₁ + P₂) u)‖ := Complex.re_le_norm _
        _ ≤ ‖u‖ * ‖(P₁ + P₂) u‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (‖P₁ + P₂‖ * 1) := by
          rw [hu_norm]
          exact mul_le_mul_of_nonneg_left
            (by simpa [hu_norm] using (P₁ + P₂).le_opNorm u) zero_le_one
        _ = ‖P₁ + P₂‖ := by ring
  have hprod_le : ‖P₁ * P₂‖ ≤ ‖P₁ + P₂‖ - 1 := by
    refine ContinuousLinearMap.opNorm_le_bound (P₁ * P₂) (sub_nonneg.mpr hnorm_sum_ge_one) ?_
    intro x
    by_cases h12 : (P₁ * P₂) x = 0
    · rw [h12, norm_zero]
      exact mul_nonneg (sub_nonneg.mpr hnorm_sum_ge_one) (norm_nonneg x)
    · have h2 : P₂ x ≠ 0 := by
        intro h0
        apply h12
        change P₁ (P₂ x) = 0
        rw [h0, map_zero]
      have hn12 : 0 < ‖(P₁ * P₂) x‖ := norm_pos_iff.mpr h12
      have hn2 : 0 < ‖P₂ x‖ := norm_pos_iff.mpr h2
      set c : ℝ := ‖(P₁ * P₂) x‖ / ‖P₂ x‖
      have hc_pos : 0 < c := div_pos hn12 hn2
      set u : H := ((‖(P₁ * P₂) x‖⁻¹ : ℝ) : ℂ) • (P₁ * P₂) x
      set v : H := ((‖P₂ x‖⁻¹ : ℝ) : ℂ) • P₂ x
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn12.le),
          inv_mul_cancel₀ hn12.ne']
      have hv_norm : ‖v‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn2.le),
          inv_mul_cancel₀ hn2.ne']
      have hP₁u : P₁ u = u := by
        simp only [u, map_smul]
        congr 1
        change (P₁ * P₁) (P₂ x) = P₁ (P₂ x)
        rw [hP₁.2]
      have hP₂v : P₂ v = v := by
        simp only [v, map_smul]
        congr 1
        change (P₂ * P₂) x = P₂ x
        rw [hP₂.2]
      have hinner_uv : inner ℂ u v = (c : ℂ) := by
        simp only [u, v, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        have hself : inner ℂ ((P₁ * P₂) x) (P₂ x) = ((‖(P₁ * P₂) x‖ ^ 2 : ℝ) : ℂ) := by
          calc
            inner ℂ ((P₁ * P₂) x) (P₂ x) = inner ℂ (P₁ (P₁ (P₂ x))) (P₂ x) := by
              have hidem : P₁ (P₁ (P₂ x)) = P₁ (P₂ x) := by
                change (P₁ * P₁) (P₂ x) = P₁ (P₂ x)
                rw [hP₁.2]
              rw [hidem]
              rfl
            _ = inner ℂ (P₁.adjoint (P₁ (P₂ x))) (P₂ x) := by rw [hP₁.1.adjoint_eq]
            _ = inner ℂ ((P₁ * P₂) x) ((P₁ * P₂) x) :=
              ContinuousLinearMap.adjoint_inner_left P₁ (P₂ x) (P₁ (P₂ x))
            _ = ((‖(P₁ * P₂) x‖ ^ 2 : ℝ) : ℂ) := by
              rw [inner_self_eq_norm_sq_to_K]
              push_cast
              rfl
        rw [hself]
        push_cast [c]
        field_simp [hn12.ne', hn2.ne']
      set w : H := u + v
      have hw_sq : ‖w‖ ^ 2 = 2 * (1 + c) := by
        rw [norm_add_sq (𝕜 := ℂ), hu_norm, hv_norm, hinner_uv]
        change 1 ^ 2 + 2 * Complex.re (c : ℂ) + 1 ^ 2 = 2 * (1 + c)
        rw [Complex.ofReal_re]
        ring
      have hP₁w_ge : 1 + c ≤ ‖P₁ w‖ := by
        have h1 : Complex.re (inner ℂ u (P₁ w)) = 1 + c := by
          calc
            Complex.re (inner ℂ u (P₁ w)) = Complex.re (inner ℂ (P₁.adjoint u) w) := by
              rw [← ContinuousLinearMap.adjoint_inner_left]
            _ = Complex.re (inner ℂ u (u + v)) := by rw [hP₁.1.adjoint_eq, hP₁u]
            _ = Complex.re (inner ℂ u u) + Complex.re (inner ℂ u v) := by
              rw [inner_add_right, Complex.add_re]
            _ = 1 + c := by
              rw [inner_self_eq_norm_sq_to_K, hu_norm, hinner_uv, Complex.ofReal_re]
              norm_num
        calc
          1 + c = Complex.re (inner ℂ u (P₁ w)) := h1.symm
          _ ≤ ‖inner ℂ u (P₁ w)‖ := Complex.re_le_norm _
          _ ≤ ‖u‖ * ‖P₁ w‖ := norm_inner_le_norm _ _
          _ = ‖P₁ w‖ := by rw [hu_norm, one_mul]
      have hP₂w_ge : 1 + c ≤ ‖P₂ w‖ := by
        have hinner_vu : inner ℂ v u = (c : ℂ) := by
          rw [← inner_conj_symm, hinner_uv, Complex.conj_ofReal]
        have h1 : Complex.re (inner ℂ v (P₂ w)) = 1 + c := by
          calc
            Complex.re (inner ℂ v (P₂ w)) = Complex.re (inner ℂ (P₂.adjoint v) w) := by
              rw [← ContinuousLinearMap.adjoint_inner_left]
            _ = Complex.re (inner ℂ v (u + v)) := by rw [hP₂.1.adjoint_eq, hP₂v]
            _ = Complex.re (inner ℂ v u) + Complex.re (inner ℂ v v) := by
              rw [inner_add_right, Complex.add_re]
            _ = 1 + c := by
              rw [inner_self_eq_norm_sq_to_K, hv_norm, hinner_vu, Complex.ofReal_re]
              norm_num
              ring
        calc
          1 + c = Complex.re (inner ℂ v (P₂ w)) := h1.symm
          _ ≤ ‖inner ℂ v (P₂ w)‖ := Complex.re_le_norm _
          _ ≤ ‖v‖ * ‖P₂ w‖ := norm_inner_le_norm _ _
          _ = ‖P₂ w‖ := by rw [hv_norm, one_mul]
      have hre_w : 2 * (1 + c) ^ 2 ≤ Complex.re (inner ℂ w ((P₁ + P₂) w)) := by
        rw [add_apply, inner_add_right, Complex.add_re, ← hP₁.norm_sq_eq_re_inner,
          ← hP₂.norm_sq_eq_re_inner]
        have hsq1 : (1 + c) ^ 2 ≤ ‖P₁ w‖ ^ 2 := pow_le_pow_left₀ (by linarith) hP₁w_ge 2
        have hsq2 : (1 + c) ^ 2 ≤ ‖P₂ w‖ ^ 2 := pow_le_pow_left₀ (by linarith) hP₂w_ge 2
        linarith
      have hcs_w : Complex.re (inner ℂ w ((P₁ + P₂) w)) ≤ ‖P₁ + P₂‖ * ‖w‖ ^ 2 := by
        calc
          Complex.re (inner ℂ w ((P₁ + P₂) w)) ≤ ‖inner ℂ w ((P₁ + P₂) w)‖ :=
            Complex.re_le_norm _
          _ ≤ ‖w‖ * ‖(P₁ + P₂) w‖ := norm_inner_le_norm _ _
          _ ≤ ‖w‖ * (‖P₁ + P₂‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left ((P₁ + P₂).le_opNorm w) (norm_nonneg w)
          _ = ‖P₁ + P₂‖ * ‖w‖ ^ 2 := by ring
      have hc_le : 1 + c ≤ ‖P₁ + P₂‖ := by
        rw [hw_sq] at hcs_w
        have hpos : 0 < 2 * (1 + c) := by linarith
        nlinarith
      have hP₂x_le : ‖P₂ x‖ ≤ ‖x‖ := hP₂.norm_apply_le x
      calc
        ‖(P₁ * P₂) x‖ = c * ‖P₂ x‖ := by
          dsimp [c]
          exact (div_mul_cancel₀ _ hn2.ne').symm
        _ ≤ c * ‖x‖ := mul_le_mul_of_nonneg_left hP₂x_le hc_pos.le
        _ ≤ (‖P₁ + P₂‖ - 1) * ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)
  linarith

/-- Exact characterization of equality in the two-projector spectral gap identity (Eq. (58)):
`1 - ‖(1 / 2) • (P₁ + P₂)‖ = (1 - ‖P₁ * P₂‖) / 2 ↔ P₁ ≠ 0 ∨ P₂ ≠ 0`. -/
theorem one_sub_norm_avg_two_proj_eq_iff {P₁ P₂ : H →L[ℂ] H}
    (hP₁ : IsOrthProj P₁) (hP₂ : IsOrthProj P₂) :
    1 - ‖((1 / (2 : ℝ) : ℂ)) • (P₁ + P₂)‖ = (1 - ‖P₁ * P₂‖) / 2 ↔ P₁ ≠ 0 ∨ P₂ ≠ 0 := by
  refine ⟨fun heq ↦ ?_, one_sub_norm_avg_two_proj hP₁ hP₂⟩
  by_contra h
  push Not at h
  rcases h with ⟨rfl, rfl⟩
  norm_num at heq

end Complete

end ProdListOp

section Saturation

/-- For every `m ≥ 2`, there exist `m` orthogonal projectors on `ℂ²` (`P_0 = |0⟩⟨0|` and
`P_j = |1⟩⟨1|` for `j ≠ 0`) whose ordered product has norm `0` and whose average `O` saturates the
`m`-projector spectral gap lower bound with `1 - ‖O‖ = 1 / m`. -/
theorem exists_proj_saturation_gapSumProd (m : ℕ) (hm : 2 ≤ m) :
    ∃ P : Fin m → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      (∀ j, IsOrthProj (P j)) ∧
      ‖prodListOp (List.ofFn P)‖ = 0 ∧
      1 - ‖((1 / (m : ℝ) : ℂ)) • ∑ j : Fin m, P j‖ =
        (1 - ‖prodListOp (List.ofFn P)‖) / ((m : ℝ) * (1 + ‖prodListOp (List.ofFn P)‖)) := by
  let E2 := EuclideanSpace ℂ (Fin 2)
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let e₀ : E2 := b 0
  let e₁ : E2 := b 1
  let U : Submodule ℂ E2 := Submodule.span ℂ {e₀}
  let Q₀ : E2 →L[ℂ] E2 := U.starProjection
  let Q₁ : E2 →L[ℂ] E2 := 1 - Q₀
  have hQ₀ : IsOrthProj Q₀ := isOrthProj_starProjection U
  have hQ₁ : IsOrthProj Q₁ := hQ₀.one_sub
  have hmul01 : Q₀ * Q₁ = 0 := by
    change Q₀ * (1 - Q₀) = 0
    calc
      Q₀ * (1 - Q₀) = Q₀ - Q₀ * Q₀ := by noncomm_ring
      _ = 0 := by rw [hQ₀.2, sub_self]
  let P : Fin m → (E2 →L[ℂ] E2) := fun j ↦ if j.val = 0 then Q₀ else Q₁
  have hP : ∀ j : Fin m, IsOrthProj (P j) := by
    intro j
    dsimp [P]
    split_ifs
    · exact hQ₀
    · exact hQ₁
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hprod_zero : prodListOp (List.ofFn P) = 0 := by
    rw [List.ofFn_succ, List.ofFn_succ, prodListOp_cons, prodListOp_cons, ← mul_assoc]
    have h0 : P 0 = Q₀ := rfl
    have h1 : P (Fin.succ 0) = Q₁ := rfl
    rw [h0, h1, hmul01, zero_mul]
  have hnorm_prod : ‖prodListOp (List.ofFn P)‖ = 0 := by
    rw [hprod_zero, norm_zero]
  have he₁_orth : e₁ ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact b.inner_eq_zero (by decide)
  have hQ₀_e₁ : Q₀ e₁ = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff U).mpr he₁_orth
  have hQ₁_e₁ : Q₁ e₁ = e₁ := by
    simp [Q₁, hQ₀_e₁]
  have he₁_norm : ‖e₁‖ = 1 := b.norm_eq_one 1
  set O : E2 →L[ℂ] E2 := ((1 / ((k + 2 : ℕ) : ℝ) : ℂ)) • ∑ j : Fin (k + 2), P j
  have hsum_e₁ : (∑ j : Fin (k + 2), P j) e₁ = ((k + 1 : ℕ) : ℂ) • e₁ := by
    rw [FunLike.coe_sum, Finset.sum_apply, Fin.sum_univ_succ]
    have h0 : P 0 e₁ = 0 := hQ₀_e₁
    have hsucc : ∀ i : Fin (k + 1), P i.succ e₁ = e₁ := fun _ ↦ hQ₁_e₁
    simp [h0, hsucc, ← Nat.cast_smul_eq_nsmul ℂ]
  have hO_e₁ : O e₁ = ((((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) • e₁ := by
    simp only [O, smul_apply, hsum_e₁, smul_smul]
    congr 1
    push_cast
    ring
  have hm_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hO_ge : (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) ≤ ‖O‖ := by
    have hnn : 0 ≤ (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) := by positivity
    calc
      (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) = ‖O e₁‖ := by
        rw [hO_e₁, norm_smul, Complex.norm_real, Real.norm_of_nonneg hnn, he₁_norm, mul_one]
      _ ≤ ‖O‖ * ‖e₁‖ := O.le_opNorm e₁
      _ = ‖O‖ := by rw [he₁_norm, mul_one]
  have hgap_ge := one_sub_norm_avg_proj_ge (by omega : 1 ≤ k + 2) hP
  refine ⟨P, hP, hnorm_prod, ?_⟩
  apply le_antisymm _ hgap_ge
  rw [hnorm_prod]
  have h1 : (1 - (0 : ℝ)) / (((k + 2 : ℕ) : ℝ) * (1 + 0)) = 1 / ((k + 2 : ℕ) : ℝ) := by ring
  rw [h1]
  have h2 : 1 - (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) = 1 / ((k + 2 : ℕ) : ℝ) := by
    push_cast
    field_simp [hm_pos.ne']
    ring
  linarith

/-- On `ℂ²`, the orthogonal projectors `P₁ = 0` and `P₂ = 0` witness that the hypothesis
`P₁ ≠ 0 ∨ P₂ ≠ 0` in `one_sub_norm_avg_two_proj` cannot be omitted: the left-hand side equals `1`
whereas `(1 - ‖P₁ * P₂‖) / 2 = 1 / 2`. -/
theorem exists_zero_proj_two_proj_gap_counterexample :
    ∃ P₁ P₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsOrthProj P₁ ∧ IsOrthProj P₂ ∧
      1 - ‖((1 / (2 : ℝ) : ℂ)) • (P₁ + P₂)‖ ≠ (1 - ‖P₁ * P₂‖) / 2 := by
  refine ⟨0, 0, isOrthProj_zero, isOrthProj_zero, ?_⟩
  norm_num

end Saturation

end Papers.arxiv_2206_15292
