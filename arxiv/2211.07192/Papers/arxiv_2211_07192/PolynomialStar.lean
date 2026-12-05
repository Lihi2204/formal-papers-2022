module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Hasibul Hassan Chowdhury, Talal Ahmed
   Chowdhury, "On a charged spinless point particle minimally coupled to a constant magnetic
   field in a noncommutative plane", arXiv:2211.07192 (v1), https://arxiv.org/abs/2211.07192, DOI:
   https://doi.org/10.1016/j.aop.2023.169308. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07192.StarProduct

import Mathlib.Tactic.Ring

/-!
# Polynomial Star Product Algebra and Bayen–Flato Equivalence

This module formalizes the finite-order polynomial deformed star product `*_{r,ϑ}` on bivariate
complex polynomials `MvPolynomial (Fin 2) ℂ`, the bundled associative `ℂ`-algebra `PlaneStarPoly`,
and the Bayen–Flato `c`-equivalence `polyStarTransition` / `polyStarTransitionAlgEquiv` of
Chowdhury and Chowdhury (`arXiv:2211.07192`, Section 3):

- vanishing of `ncStarCoeffs (pderiv 0) (pderiv 1) r m F G` past `F.totalDegree` and
  `G.totalDegree`, together with the total-degree bound `totalDegree_ncStarCoeffs_le`;
- the finite polynomial star product `polyStarMul r ϑ F G`, associativity (`polyStarMul_assoc`),
  unitality, left coordinate multiplication (`polyStarMul_X_zero`, `polyStarMul_X_one`),
  canonical star commutator `[X 0, X 1]_{*^r} = i ϑ C 1` (`polyStarComm_X_zero_X_one`), and the
  bundled algebra `PlaneStarPoly r ϑ`;
- the finite Bayen–Flato transition operator `polyStarTransition r r' ϑ` implementing
  `exp(i(r - r') ϑ ∂_x ∂_y)`, its composition law (`polyStarTransition_comp`), multiplicativity
  `(3.8)` (`polyStarTransition_polyStarMul`) derived from
  `FormalStarSeries.expBidiffTransition_mul`, and the `ℂ`-algebra isomorphism
  `polyStarTransitionAlgEquiv`.

## Main declarations

* `Papers.arxiv_2211_07192.ncStarCoeffs_eq_zero_of_totalDegree_lt_left`,
  `Papers.arxiv_2211_07192.ncStarCoeffs_eq_zero_of_totalDegree_lt_right`,
  `Papers.arxiv_2211_07192.totalDegree_ncStarCoeffs_le`: degree bounds for `ncStarCoeffs` on
  `MvPolynomial (Fin 2) ℂ`.
* `Papers.arxiv_2211_07192.polyStarMul`, `Papers.arxiv_2211_07192.polyStarMul_assoc`,
  `Papers.arxiv_2211_07192.polyStarMul_X_zero`, `Papers.arxiv_2211_07192.polyStarMul_X_one`,
  `Papers.arxiv_2211_07192.polyStarComm_X_zero_X_one`: deformed polynomial star multiplication.
* `Papers.arxiv_2211_07192.PlaneStarPoly`: bundled associative unital `ℂ`-algebra
  `(ℂ[x, y], *_{r,ϑ})`.
* `Papers.arxiv_2211_07192.polyStar_induction`: structural induction principle for
  `MvPolynomial (Fin 2) ℂ` generated under `+`, `•`, and `polyStarMul r ϑ`.
* `Papers.arxiv_2211_07192.polyStarTransition`,
  `Papers.arxiv_2211_07192.polyStarTransition_comp`,
  `Papers.arxiv_2211_07192.polyStarTransition_polyStarMul`,
  `Papers.arxiv_2211_07192.polyStarTransitionAlgEquiv`: polynomial Bayen–Flato `c`-equivalence
  `(3.8)–(3.9)`.

## Source correspondence

From `main.tex`:
* `(3.1)`, `(3.5)–(3.9)`.

## Formalization Notes

None for the polynomial star-algebra identities in this module.
-/

@[expose] public section

namespace Papers.arxiv_2211_07192

open MvPolynomial

section DegreeBounds

private lemma totalDegree_pderiv_le (a : Fin 2) (F : MvPolynomial (Fin 2) ℂ) :
    (pderiv (R := ℂ) a F).totalDegree ≤ F.totalDegree - 1 := by
  refine Finset.sup_le fun d hd ↦ ?_
  rw [mem_support_iff, coeff_pderiv] at hd
  have hle := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hd))
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_single_index rfl] at hle
  omega

private lemma pderiv_eq_zero_of_totalDegree_eq_zero (a : Fin 2) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.totalDegree = 0) : pderiv (R := ℂ) a F = 0 := by
  ext d
  rw [coeff_pderiv]
  simp only [AddMonoidAlgebra.coeff_zero]
  by_cases hc : F.coeff (d + Finsupp.single a 1) = 0
  · simp [hc]
  · have hle := le_totalDegree (mem_support_iff.mpr hc)
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, hF] at hle
    omega

private lemma iterate_pderiv_zero (a : Fin 2) (k : ℕ) : (pderiv (R := ℂ) a)^[k] 0 = 0 := by
  induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma iterate_pderiv_add (a : Fin 2) (k : ℕ) (P Q : MvPolynomial (Fin 2) ℂ) :
    (pderiv (R := ℂ) a)^[k] (P + Q) =
      (pderiv (R := ℂ) a)^[k] P + (pderiv (R := ℂ) a)^[k] Q := by
  induction k generalizing P Q with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, map_add, ih]

private lemma iterate_pderiv_smul (a : Fin 2) (k : ℕ) (c : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    (pderiv (R := ℂ) a)^[k] (c • P) = c • (pderiv (R := ℂ) a)^[k] P := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, Derivation.map_smul, ih]

private lemma totalDegree_iterate_pderiv_le (a : Fin 2) (k : ℕ) (F : MvPolynomial (Fin 2) ℂ) :
    ((pderiv (R := ℂ) a)^[k] F).totalDegree ≤ F.totalDegree - k := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (pderiv a F)).trans (by have := totalDegree_pderiv_le a F; omega)

private lemma iterate_pderiv_eq_zero_of_lt (a : Fin 2) {k : ℕ} {F : MvPolynomial (Fin 2) ℂ}
    (hk : F.totalDegree < k) : (pderiv (R := ℂ) a)^[k] F = 0 := by
  induction k generalizing F with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases h0 : F.totalDegree = 0
    · rw [pderiv_eq_zero_of_totalDegree_eq_zero a h0, iterate_pderiv_zero]
    · exact ih (by have := totalDegree_pderiv_le a F; omega)

private lemma iterate_pderiv_two_eq_zero_of_lt {i j : ℕ} {F : MvPolynomial (Fin 2) ℂ}
    (hij : F.totalDegree < i + j) :
    (pderiv (R := ℂ) 0)^[i] ((pderiv (R := ℂ) 1)^[j] F) = 0 := by
  by_cases hj : F.totalDegree < j
  · rw [iterate_pderiv_eq_zero_of_lt 1 hj, iterate_pderiv_zero]
  · exact iterate_pderiv_eq_zero_of_lt 0 (by have := totalDegree_iterate_pderiv_le 1 j F; omega)

private lemma totalDegree_iterate_pderiv_two_le (i j : ℕ) (F : MvPolynomial (Fin 2) ℂ) :
    ((pderiv (R := ℂ) 0)^[i] ((pderiv (R := ℂ) 1)^[j] F)).totalDegree ≤
      F.totalDegree - (i + j) :=
  (totalDegree_iterate_pderiv_le 0 i _).trans
    (by have := totalDegree_iterate_pderiv_le 1 j F; omega)

private lemma pderiv_iterate_comm (i j : ℕ) (F : MvPolynomial (Fin 2) ℂ) :
    (pderiv (R := ℂ) 0)^[i] ((pderiv (R := ℂ) 1)^[j] F) =
      (pderiv (R := ℂ) 1)^[j] ((pderiv (R := ℂ) 0)^[i] F) :=
  (MvPolynomial.commute_pderiv 0 1).iterate_iterate i j F

private lemma sum_range_antidiagonal_eq {M : Type*} [AddCommMonoid M]
    (A B L : ℕ) (hL : A + B ≤ L) (Φ : ℕ → ℕ → M)
    (hΦ : ∀ i j, A ≤ i ∨ B ≤ j → Φ i j = 0) :
    ∑ n ∈ Finset.range L, ∑ ij ∈ Finset.antidiagonal n, Φ ij.1 ij.2 =
      ∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B, Φ a b := by
  classical
  have h1 : (∑ n ∈ Finset.range L, ∑ ij ∈ Finset.antidiagonal n, Φ ij.1 ij.2) =
      ∑ x ∈ (Finset.range L).sigma Finset.antidiagonal, Φ x.2.1 x.2.2 :=
    (Finset.sum_sigma (Finset.range L) Finset.antidiagonal (fun x ↦ Φ x.2.1 x.2.2)).symm
  have h2 : (∑ a ∈ Finset.range A, ∑ b ∈ Finset.range B, Φ a b) =
      ∑ p ∈ Finset.range A ×ˢ Finset.range B, Φ p.1 p.2 :=
    (Finset.sum_product (Finset.range A) (Finset.range B) (fun p ↦ Φ p.1 p.2)).symm
  rw [h1, h2]
  let S := (Finset.range L).sigma Finset.antidiagonal
  have hzero : ∀ x ∈ S, Φ x.2.1 x.2.2 ≠ 0 → x.2.1 < A ∧ x.2.2 < B := by
    intro x _ hne
    by_contra hnt
    simp only [not_and, not_lt] at hnt
    exact hne (hΦ x.2.1 x.2.2
      (if ha : A ≤ x.2.1 then Or.inl ha else Or.inr (hnt (lt_of_not_ge ha))))
  rw [← Finset.sum_filter_of_ne hzero]
  exact Finset.sum_nbij' (fun x ↦ (x.2.1, x.2.2)) (fun p ↦ ⟨p.1 + p.2, p⟩)
    (fun _ hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢
      exact hx.2)
    (fun p hp ↦ by
      simp only [S, Finset.mem_product, Finset.mem_range, Finset.mem_filter,
        Finset.mem_sigma, Finset.mem_antidiagonal] at hp ⊢
      exact ⟨⟨by omega, trivial⟩, hp.1, hp.2⟩)
    (fun x hx ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_antidiagonal] at hx
      exact Sigma.ext hx.1.2 (heq_of_eq rfl))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Vanishing of `ncStarCoeffs` on polynomials beyond the left total degree. -/
theorem ncStarCoeffs_eq_zero_of_totalDegree_lt_left (r : ℝ) {m : ℕ}
    {F G : MvPolynomial (Fin 2) ℂ} (hm : F.totalDegree < m) :
    ncStarCoeffs (pderiv (R := ℂ) 0) (pderiv (R := ℂ) 1) r m F G = 0 := by
  rw [ncStarCoeffs_def, LinearMap.expBidiffCoeffs_apply_apply]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [iterate_pderiv_two_eq_zero_of_lt (F := F) (by omega), zero_mul, smul_zero]

/-- Vanishing of `ncStarCoeffs` on polynomials beyond the right total degree. -/
theorem ncStarCoeffs_eq_zero_of_totalDegree_lt_right (r : ℝ) {m : ℕ}
    {F G : MvPolynomial (Fin 2) ℂ} (hm : G.totalDegree < m) :
    ncStarCoeffs (pderiv (R := ℂ) 0) (pderiv (R := ℂ) 1) r m F G = 0 := by
  rw [ncStarCoeffs_def, LinearMap.expBidiffCoeffs_apply_apply]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [← pderiv_iterate_comm ij.2 ij.1 G, iterate_pderiv_two_eq_zero_of_lt (F := G) (by omega),
    mul_zero, smul_zero]

/-- Total degree bound for `ncStarCoeffs` on polynomials. -/
theorem totalDegree_ncStarCoeffs_le (r : ℝ) (m : ℕ) (F G : MvPolynomial (Fin 2) ℂ) :
    (ncStarCoeffs (pderiv (R := ℂ) 0) (pderiv (R := ℂ) 1) r m F G).totalDegree ≤
      F.totalDegree + G.totalDegree - m := by
  rw [ncStarCoeffs_def, LinearMap.expBidiffCoeffs_apply_apply]
  refine totalDegree_finsetSum_le fun ij hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases hm : F.totalDegree < m
  · rw [iterate_pderiv_two_eq_zero_of_lt (F := F) (by omega), zero_mul, smul_zero, totalDegree_zero]
    exact Nat.zero_le _
  · refine (totalDegree_smul_le _ _).trans ((totalDegree_mul _ _).trans ?_)
    have h1 := totalDegree_iterate_pderiv_two_le ij.1 ij.2 F
    have h2 : ((pderiv (R := ℂ) 1)^[ij.1] ((pderiv (R := ℂ) 0)^[ij.2] G)).totalDegree ≤
        G.totalDegree - m := by
      rw [← pderiv_iterate_comm ij.2 ij.1 G]
      exact (totalDegree_iterate_pderiv_two_le ij.2 ij.1 G).trans (by omega)
    omega

end DegreeBounds

section PolyStarMul

/-- Finite polynomial star product `*_{r,ϑ}` on `MvPolynomial (Fin 2) ℂ` from `(3.7)`. -/
noncomputable def polyStarMul (r ϑ : ℝ) (F G : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  ∑ m ∈ Finset.range (F.totalDegree + 1),
    ((ϑ : ℂ) ^ m) • ncStarCoeffs (pderiv (R := ℂ) 0) (pderiv (R := ℂ) 1) r m F G

theorem polyStarMul_def (r ϑ : ℝ) (F G : MvPolynomial (Fin 2) ℂ) :
    polyStarMul r ϑ F G =
      ∑ m ∈ Finset.range (F.totalDegree + 1),
        ((ϑ : ℂ) ^ m) • ncStarCoeffs (pderiv (R := ℂ) 0) (pderiv (R := ℂ) 1) r m F G := rfl

/-- Evaluating `polyStarMul` up to any truncation `N > F.totalDegree`. -/
theorem polyStarMul_eq_sum_range_left (r ϑ : ℝ) {F G : MvPolynomial (Fin 2) ℂ}
    {N : ℕ} (hN : F.totalDegree < N) :
    polyStarMul r ϑ F G =
      ∑ m ∈ Finset.range N,
        ((ϑ : ℂ) ^ m) • ncStarCoeffs (pderiv (R := ℂ) 0) (pderiv (R := ℂ) 1) r m F G := by
  rw [polyStarMul_def]
  refine Finset.sum_subset (Finset.range_mono hN) fun m _ hnot ↦ ?_
  rw [Finset.mem_range, not_lt] at hnot
  rw [ncStarCoeffs_eq_zero_of_totalDegree_lt_left r hnot, smul_zero]

/-- Evaluating `polyStarMul` up to any truncation `N > G.totalDegree`. -/
theorem polyStarMul_eq_sum_range_right (r ϑ : ℝ) {F G : MvPolynomial (Fin 2) ℂ}
    {N : ℕ} (hN : G.totalDegree < N) :
    polyStarMul r ϑ F G =
      ∑ m ∈ Finset.range N,
        ((ϑ : ℂ) ^ m) • ncStarCoeffs (pderiv (R := ℂ) 0) (pderiv (R := ℂ) 1) r m F G := by
  have hsub : ∀ {M : ℕ}, G.totalDegree < M →
      (∑ m ∈ Finset.range (G.totalDegree + 1),
        ((ϑ : ℂ) ^ m) • ncStarCoeffs (pderiv (R := ℂ) 0) (pderiv (R := ℂ) 1) r m F G) =
        ∑ m ∈ Finset.range M,
          ((ϑ : ℂ) ^ m) • ncStarCoeffs (pderiv (R := ℂ) 0) (pderiv (R := ℂ) 1) r m F G :=
    fun {M} hM ↦ Finset.sum_subset (Finset.range_mono hM) fun m _ hnot ↦ by
      rw [Finset.mem_range, not_lt] at hnot
      rw [ncStarCoeffs_eq_zero_of_totalDegree_lt_right r hnot, smul_zero]
  rw [polyStarMul_eq_sum_range_left r ϑ (N := max F.totalDegree G.totalDegree + 1)
    (Nat.lt_succ_of_le (le_max_left _ _)),
    ← hsub (Nat.lt_succ_of_le (le_max_right _ _)), hsub hN]

/-- Degree bound `(F *_{r,ϑ} G).totalDegree ≤ F.totalDegree + G.totalDegree`. -/
theorem totalDegree_polyStarMul_le (r ϑ : ℝ) (F G : MvPolynomial (Fin 2) ℂ) :
    (polyStarMul r ϑ F G).totalDegree ≤ F.totalDegree + G.totalDegree := by
  rw [polyStarMul_def]
  refine totalDegree_finsetSum_le fun m _ ↦ (totalDegree_smul_le _ _).trans ?_
  exact (totalDegree_ncStarCoeffs_le r m F G).trans (Nat.sub_le _ _)

theorem polyStarMul_add_left (r ϑ : ℝ) (F₁ F₂ G : MvPolynomial (Fin 2) ℂ) :
    polyStarMul r ϑ (F₁ + F₂) G = polyStarMul r ϑ F₁ G + polyStarMul r ϑ F₂ G := by
  let N := max (max F₁.totalDegree F₂.totalDegree) (F₁ + F₂).totalDegree + 1
  rw [polyStarMul_eq_sum_range_left r ϑ (N := N) (by omega),
    polyStarMul_eq_sum_range_left r ϑ (N := N) (by omega),
    polyStarMul_eq_sum_range_left r ϑ (N := N) (by omega), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [map_add, LinearMap.add_apply, smul_add]

theorem polyStarMul_add_right (r ϑ : ℝ) (F G₁ G₂ : MvPolynomial (Fin 2) ℂ) :
    polyStarMul r ϑ F (G₁ + G₂) = polyStarMul r ϑ F G₁ + polyStarMul r ϑ F G₂ := by
  rw [polyStarMul_def, polyStarMul_def, polyStarMul_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [map_add, smul_add]

theorem polyStarMul_smul_left (r ϑ : ℝ) (c : ℂ) (F G : MvPolynomial (Fin 2) ℂ) :
    polyStarMul r ϑ (c • F) G = c • polyStarMul r ϑ F G := by
  let N := max F.totalDegree (c • F).totalDegree + 1
  rw [polyStarMul_eq_sum_range_left r ϑ (N := N) (by omega),
    polyStarMul_eq_sum_range_left r ϑ (N := N) (by omega), Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [map_smul, LinearMap.smul_apply]
  rw [smul_comm]

theorem polyStarMul_smul_right (r ϑ : ℝ) (c : ℂ) (F G : MvPolynomial (Fin 2) ℂ) :
    polyStarMul r ϑ F (c • G) = c • polyStarMul r ϑ F G := by
  rw [polyStarMul_def, polyStarMul_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, smul_comm]

@[simp] theorem polyStarMul_zero (r ϑ : ℝ) (F : MvPolynomial (Fin 2) ℂ) :
    polyStarMul r ϑ F 0 = 0 := by
  rw [polyStarMul_def]
  exact Finset.sum_eq_zero fun m _ ↦ by rw [map_zero, smul_zero]

@[simp] theorem zero_polyStarMul (r ϑ : ℝ) (G : MvPolynomial (Fin 2) ℂ) :
    polyStarMul r ϑ 0 G = 0 := by
  rw [polyStarMul_def]
  exact Finset.sum_eq_zero fun m _ ↦ by rw [map_zero, LinearMap.zero_apply, smul_zero]

@[simp] theorem polyStarMul_C_left (r ϑ : ℝ) (c : ℂ) (G : MvPolynomial (Fin 2) ℂ) :
    polyStarMul r ϑ (C c) G = C c * G := by
  rw [polyStarMul_def, totalDegree_C, zero_add, Finset.sum_range_one, pow_zero, one_smul,
    ncStarCoeffs_def, LinearMap.expBidiffCoeffs_zero, LinearMap.mul_apply']

@[simp] theorem polyStarMul_C_right (r ϑ : ℝ) (F : MvPolynomial (Fin 2) ℂ) (c : ℂ) :
    polyStarMul r ϑ F (C c) = F * C c := by
  rw [polyStarMul_eq_sum_range_right r ϑ (N := 1) (by simp), Finset.sum_range_one, pow_zero,
    one_smul, ncStarCoeffs_def, LinearMap.expBidiffCoeffs_zero, LinearMap.mul_apply']

@[simp] theorem polyStarMul_one (r ϑ : ℝ) (F : MvPolynomial (Fin 2) ℂ) :
    polyStarMul r ϑ F 1 = F := by simpa using polyStarMul_C_right r ϑ F 1

@[simp] theorem one_polyStarMul (r ϑ : ℝ) (G : MvPolynomial (Fin 2) ℂ) :
    polyStarMul r ϑ 1 G = G := by simpa using polyStarMul_C_left r ϑ 1 G

/-- Associativity of the finite polynomial star product `polyStarMul r ϑ`. -/
theorem polyStarMul_assoc (r ϑ : ℝ) (F G H : MvPolynomial (Fin 2) ℂ) :
    polyStarMul r ϑ (polyStarMul r ϑ F G) H = polyStarMul r ϑ F (polyStarMul r ϑ G H) := by
  let c := ncStarCoeffs (pderiv (R := ℂ) (0 : Fin 2)) (pderiv (R := ℂ) (1 : Fin 2)) r
  have hc := isStarProductCoeffs_ncStarCoeffs (pderiv (R := ℂ) (0 : Fin 2))
    (pderiv (R := ℂ) (1 : Fin 2)) (MvPolynomial.pderiv_comm 0 1) r
  let N := F.totalDegree + G.totalDegree + H.totalDegree + 1
  have hsum_antidiag (Φ : ℕ → ℕ → MvPolynomial (Fin 2) ℂ)
      (hvan : ∀ i j, N ≤ i + j → Φ i j = 0) :
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ((ϑ : ℂ) ^ i * (ϑ : ℂ) ^ j) • Φ i j) =
        ∑ n ∈ Finset.range N, ((ϑ : ℂ) ^ n) • ∑ ij ∈ Finset.antidiagonal n, Φ ij.1 ij.2 := by
    have h0 : ∀ i j, N ≤ i ∨ N ≤ j → ((ϑ : ℂ) ^ i * (ϑ : ℂ) ^ j) • Φ i j = 0 := fun i j hij ↦ by
      have hle : N ≤ i + j := by rcases hij with hi | hj <;> omega
      rw [hvan i j hle, smul_zero]
    rw [← sum_range_antidiagonal_eq N N (2 * N) (Nat.two_mul N ▸ le_rfl) _ h0]
    refine (Finset.sum_subset (Finset.range_mono (Nat.le_mul_of_pos_left N two_pos))
        fun n _ hn ↦ ?_).symm.trans ?_
    · rw [Finset.mem_range, not_lt] at hn
      refine Finset.sum_eq_zero fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      rw [hvan ij.1 ij.2 (by omega), smul_zero]
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [← pow_add, Finset.mem_antidiagonal.mp hij]
  have hN_fg : (polyStarMul r ϑ F G).totalDegree < N :=
    (totalDegree_polyStarMul_le r ϑ F G).trans_lt (by dsimp only [N]; omega)
  have hN_gh : (polyStarMul r ϑ G H).totalDegree < N :=
    (totalDegree_polyStarMul_le r ϑ G H).trans_lt (by dsimp only [N]; omega)
  have hLHS : polyStarMul r ϑ (polyStarMul r ϑ F G) H =
      ∑ n ∈ Finset.range N, ((ϑ : ℂ) ^ n) •
        ∑ ij ∈ Finset.antidiagonal n, c ij.1 (c ij.2 F G) H := by
    rw [polyStarMul_eq_sum_range_left r ϑ hN_fg]
    simp_rw [polyStarMul_eq_sum_range_left r ϑ (F := F) (G := G) (N := N)
        (by dsimp only [N]; omega),
      map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
    simp_rw [← Finset.smul_sum]
    exact hsum_antidiag (fun i j ↦ c i (c j F G) H) fun i j hij ↦ by
      by_cases hj : F.totalDegree < j
      · rw [ncStarCoeffs_eq_zero_of_totalDegree_lt_left r hj, map_zero, LinearMap.zero_apply]
      · have hdeg : (c j F G).totalDegree < i :=
          (totalDegree_ncStarCoeffs_le r j F G).trans_lt (by dsimp only [N] at hij; omega)
        exact ncStarCoeffs_eq_zero_of_totalDegree_lt_left r hdeg
  have hRHS : polyStarMul r ϑ F (polyStarMul r ϑ G H) =
      ∑ n ∈ Finset.range N, ((ϑ : ℂ) ^ n) •
        ∑ ij ∈ Finset.antidiagonal n, c ij.1 F (c ij.2 G H) := by
    rw [polyStarMul_eq_sum_range_right r ϑ hN_gh]
    simp_rw [polyStarMul_eq_sum_range_left r ϑ (F := G) (G := H) (N := N)
        (by dsimp only [N]; omega),
      map_sum, map_smul, Finset.smul_sum, smul_smul]
    simp_rw [← Finset.smul_sum]
    exact hsum_antidiag (fun i j ↦ c i F (c j G H)) fun i j hij ↦ by
      by_cases hj : G.totalDegree < j
      · rw [ncStarCoeffs_eq_zero_of_totalDegree_lt_left r hj, map_zero]
      · have hdeg : (c j G H).totalDegree < i :=
          (totalDegree_ncStarCoeffs_le r j G H).trans_lt (by dsimp only [N] at hij; omega)
        exact ncStarCoeffs_eq_zero_of_totalDegree_lt_right r hdeg
  rw [hLHS, hRHS]
  exact Finset.sum_congr rfl fun n _ ↦ congrArg _ (hc.assoc n F G H)

/-- Left star-multiplication by `X 0` (`(3.1)`). -/
theorem polyStarMul_X_zero (r ϑ : ℝ) (G : MvPolynomial (Fin 2) ℂ) :
    polyStarMul r ϑ (X 0) G = X 0 * G + (ϑ : ℂ) • ncStarWeightLeft r • pderiv 1 G := by
  rw [polyStarMul_def, totalDegree_X, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, one_smul, pow_one, ncStarCoeffs_def, LinearMap.expBidiffCoeffs_zero,
    LinearMap.mul_apply', LinearMap.expBidiffCoeffs_one_apply_apply, pderiv_X_self,
    pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), one_mul, zero_mul, smul_zero, add_zero]

/-- Left star-multiplication by `X 1` (`(3.1)`). -/
theorem polyStarMul_X_one (r ϑ : ℝ) (G : MvPolynomial (Fin 2) ℂ) :
    polyStarMul r ϑ (X 1) G = X 1 * G + (ϑ : ℂ) • ncStarWeightRight r • pderiv 0 G := by
  rw [polyStarMul_def, totalDegree_X, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, one_smul, pow_one, ncStarCoeffs_def, LinearMap.expBidiffCoeffs_zero,
    LinearMap.mul_apply', LinearMap.expBidiffCoeffs_one_apply_apply, pderiv_X_self,
    pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), one_mul, zero_mul, smul_zero, zero_add]

/-- Canonical star commutator `[X 0, X 1]_{*^r} = i ϑ C 1` `(3.5)` on polynomials. -/
theorem polyStarComm_X_zero_X_one (r ϑ : ℝ) :
    polyStarMul r ϑ (X 0) (X 1) - polyStarMul r ϑ (X 1) (X 0) =
      (Complex.I * (ϑ : ℂ)) • C 1 := by
  rw [polyStarMul_X_zero, polyStarMul_X_one, pderiv_X_self, pderiv_X_self,
    mul_comm (X (1 : Fin 2)) (X 0), add_sub_add_left_eq_sub, smul_smul, smul_smul,
    ← sub_smul, ← mul_sub, ncStarWeightLeft_sub_ncStarWeightRight, mul_comm (ϑ : ℂ) Complex.I]
  rfl

/-- Structural induction principle for `MvPolynomial (Fin 2) ℂ` generated under `0`, `1`, `+`, `•`,
and left star multiplication by `X 0` and `X 1` with respect to `polyStarMul r ϑ`. -/
theorem polyStar_induction (r ϑ : ℝ) (P : MvPolynomial (Fin 2) ℂ → Prop)
    (hzero : P 0) (hone : P 1) (hadd : ∀ A B, P A → P B → P (A + B))
    (hsmul : ∀ (c : ℂ) A, P A → P (c • A))
    (hmulX0 : ∀ A, P A → P (polyStarMul r ϑ (X 0) A))
    (hmulX1 : ∀ A, P A → P (polyStarMul r ϑ (X 1) A)) (F : MvPolynomial (Fin 2) ℂ) : P F := by
  have hmono : ∀ a b : ℕ, P (X 0 ^ a * X 1 ^ b) := by
    intro a
    induction a with
    | zero =>
      intro b
      induction b with
      | zero => simpa using hone
      | succ b ihb =>
        have hX1 : X (1 : Fin 2) ^ (b + 1) = polyStarMul r ϑ (X 1) (X 1 ^ b) := by
          rw [polyStarMul_X_one, pow_succ', pderiv_pow,
            pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, smul_zero, smul_zero, add_zero]
        rw [pow_zero, one_mul] at ihb ⊢
        exact hX1 ▸ hmulX1 _ ihb
    | succ a iha =>
      intro b
      let M : MvPolynomial (Fin 2) ℂ := X 0 ^ a * X 1 ^ b
      have hM : X (0 : Fin 2) ^ (a + 1) * X 1 ^ b =
          polyStarMul r ϑ (X 0) M +
            (-((ϑ : ℂ) * ncStarWeightLeft r * (b : ℂ))) • (X 0 ^ a * X 1 ^ (b - 1)) := by
        have hd1 : pderiv (R := ℂ) 1 M = (b : ℂ) • (X 0 ^ a * X 1 ^ (b - 1)) := by
          simp [M, Algebra.smul_def, mul_left_comm]
        rw [polyStarMul_X_zero, hd1, smul_smul, smul_smul, neg_smul, add_neg_cancel_right,
          pow_succ', mul_assoc]
      exact hM ▸ hadd _ _ (hmulX0 _ (iha b)) (hsmul _ _ (iha (b - 1)))
  have hF : F = ∑ s ∈ F.support, (F.coeff s) • (X 0 ^ s 0 * X 1 ^ s 1) := by
    conv_lhs => rw [F.as_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, C_mul']
  rw [hF]
  induction F.support using Finset.induction_on with
  | empty => simpa using hzero
  | @insert s S hs ih =>
    rw [Finset.sum_insert hs]
    exact hadd _ _ (hsmul _ _ (hmono (s 0) (s 1))) ih

/-- Bundled associative unital `ℂ`-algebra `(ℂ[x, y], *_{r,ϑ})` of bivariate polynomials equipped
with the deformed product `polyStarMul r ϑ`. -/
@[ext]
structure PlaneStarPoly (r ϑ : ℝ) where
  /-- The underlying bivariate polynomial in `MvPolynomial (Fin 2) ℂ`. -/
  toPoly : MvPolynomial (Fin 2) ℂ

namespace PlaneStarPoly

variable {r ϑ : ℝ}

noncomputable instance : Zero (PlaneStarPoly r ϑ) := ⟨⟨0⟩⟩
noncomputable instance : One (PlaneStarPoly r ϑ) := ⟨⟨1⟩⟩
noncomputable instance : Add (PlaneStarPoly r ϑ) := ⟨fun a b ↦ ⟨a.toPoly + b.toPoly⟩⟩
noncomputable instance : Neg (PlaneStarPoly r ϑ) := ⟨fun a ↦ ⟨-a.toPoly⟩⟩
noncomputable instance : Sub (PlaneStarPoly r ϑ) := ⟨fun a b ↦ ⟨a.toPoly - b.toPoly⟩⟩
noncomputable instance : SMul ℕ (PlaneStarPoly r ϑ) := ⟨fun n a ↦ ⟨n • a.toPoly⟩⟩
noncomputable instance : SMul ℤ (PlaneStarPoly r ϑ) := ⟨fun z a ↦ ⟨z • a.toPoly⟩⟩
noncomputable instance : SMul ℂ (PlaneStarPoly r ϑ) := ⟨fun c a ↦ ⟨c • a.toPoly⟩⟩
noncomputable instance : Mul (PlaneStarPoly r ϑ) := ⟨fun a b ↦ ⟨polyStarMul r ϑ a.toPoly b.toPoly⟩⟩

@[simp] theorem toPoly_zero : (0 : PlaneStarPoly r ϑ).toPoly = 0 := rfl
@[simp] theorem toPoly_one : (1 : PlaneStarPoly r ϑ).toPoly = 1 := rfl
@[simp] theorem toPoly_add (a b : PlaneStarPoly r ϑ) :
    (a + b).toPoly = a.toPoly + b.toPoly := rfl
@[simp] theorem toPoly_neg (a : PlaneStarPoly r ϑ) : (-a).toPoly = -a.toPoly := rfl
@[simp] theorem toPoly_sub (a b : PlaneStarPoly r ϑ) :
    (a - b).toPoly = a.toPoly - b.toPoly := rfl
@[simp] theorem toPoly_smul (c : ℂ) (a : PlaneStarPoly r ϑ) :
    (c • a).toPoly = c • a.toPoly := rfl
@[simp] theorem toPoly_mul (a b : PlaneStarPoly r ϑ) :
    (a * b).toPoly = polyStarMul r ϑ a.toPoly b.toPoly := rfl

noncomputable instance instRing : Ring (PlaneStarPoly r ϑ) where
  add_assoc a b c := PlaneStarPoly.ext (add_assoc _ _ _)
  zero_add a := PlaneStarPoly.ext (zero_add _)
  add_zero a := PlaneStarPoly.ext (add_zero _)
  nsmul := (· • ·)
  nsmul_zero a := PlaneStarPoly.ext (zero_nsmul _)
  nsmul_succ n a := PlaneStarPoly.ext (succ_nsmul _ _)
  zsmul := (· • ·)
  zsmul_zero' a := PlaneStarPoly.ext (SubNegMonoid.zsmul_zero' _)
  zsmul_succ' n a := PlaneStarPoly.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' n a := PlaneStarPoly.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel a := PlaneStarPoly.ext (neg_add_cancel _)
  add_comm a b := PlaneStarPoly.ext (add_comm _ _)
  sub_eq_add_neg a b := PlaneStarPoly.ext (sub_eq_add_neg _ _)
  left_distrib a b c := PlaneStarPoly.ext (polyStarMul_add_right r ϑ a.toPoly b.toPoly c.toPoly)
  right_distrib a b c := PlaneStarPoly.ext (polyStarMul_add_left r ϑ a.toPoly b.toPoly c.toPoly)
  zero_mul a := PlaneStarPoly.ext (zero_polyStarMul r ϑ a.toPoly)
  mul_zero a := PlaneStarPoly.ext (polyStarMul_zero r ϑ a.toPoly)
  mul_assoc a b c := PlaneStarPoly.ext (polyStarMul_assoc r ϑ a.toPoly b.toPoly c.toPoly)
  one_mul a := PlaneStarPoly.ext (one_polyStarMul r ϑ a.toPoly)
  mul_one a := PlaneStarPoly.ext (polyStarMul_one r ϑ a.toPoly)

noncomputable instance instAlgebra : Algebra ℂ (PlaneStarPoly r ϑ) where
  algebraMap :=
    { toFun := fun c ↦ ⟨C c⟩
      map_one' := PlaneStarPoly.ext C_1
      map_mul' := fun c₁ c₂ ↦ PlaneStarPoly.ext (by simp [C_mul])
      map_zero' := PlaneStarPoly.ext C_0
      map_add' := fun c₁ c₂ ↦ PlaneStarPoly.ext C_add }
  commutes' c a := PlaneStarPoly.ext (by simp [mul_comm])
  smul_def' c a := PlaneStarPoly.ext (by simp [MvPolynomial.C_mul'])

@[simp] theorem toPoly_algebraMap (c : ℂ) :
    (algebraMap ℂ (PlaneStarPoly r ϑ) c).toPoly = C c := rfl

/-- Canonical commutator `[⟨X 0⟩, ⟨X 1⟩] = (i ϑ) • 1` inside `PlaneStarPoly r ϑ`. -/
theorem lie_X_zero_X_one :
    ⁅(⟨X 0⟩ : PlaneStarPoly r ϑ), (⟨X 1⟩ : PlaneStarPoly r ϑ)⁆ =
      (Complex.I * (ϑ : ℂ)) • 1 :=
  PlaneStarPoly.ext (by simp [Ring.lie_def, polyStarComm_X_zero_X_one])

end PlaneStarPoly

end PolyStarMul

section PolyStarTransition

/-- Finite Bayen–Flato transition operator `exp(i(r - r') ϑ ∂_x ∂_y)` on `MvPolynomial (Fin 2) ℂ`
from `(3.8)–(3.9)`. -/
noncomputable def polyStarTransition (r r' ϑ : ℝ) :
    MvPolynomial (Fin 2) ℂ →ₗ[ℂ] MvPolynomial (Fin 2) ℂ where
  toFun F :=
    ∑ k ∈ Finset.range (F.totalDegree + 1),
      (((Complex.I * (((r - r') * ϑ : ℝ) : ℂ)) ^ k) / (k.factorial : ℂ)) •
        ((pderiv (R := ℂ) 0)^[k] ((pderiv (R := ℂ) 1)^[k] F))
  map_add' F G := by
    have hsub : ∀ {P : MvPolynomial (Fin 2) ℂ} {N : ℕ}, P.totalDegree < N →
        (∑ k ∈ Finset.range (P.totalDegree + 1),
          (((Complex.I * (((r - r') * ϑ : ℝ) : ℂ)) ^ k) / (k.factorial : ℂ)) •
            ((pderiv (R := ℂ) 0)^[k] ((pderiv (R := ℂ) 1)^[k] P))) =
          ∑ k ∈ Finset.range N,
            (((Complex.I * (((r - r') * ϑ : ℝ) : ℂ)) ^ k) / (k.factorial : ℂ)) •
              ((pderiv (R := ℂ) 0)^[k] ((pderiv (R := ℂ) 1)^[k] P)) := fun hPN ↦
      Finset.sum_subset (Finset.range_mono hPN) fun k _ hnot ↦ by
        rw [Finset.mem_range, not_lt] at hnot
        rw [iterate_pderiv_two_eq_zero_of_lt (by omega), smul_zero]
    let N := max (max F.totalDegree G.totalDegree) (F + G).totalDegree + 1
    rw [hsub (N := N) (by dsimp only [N]; omega), hsub (N := N) (by dsimp only [N]; omega),
      hsub (N := N) (by dsimp only [N]; omega), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iterate_pderiv_add, iterate_pderiv_add, smul_add]
  map_smul' c F := by
    have hsub : ∀ {P : MvPolynomial (Fin 2) ℂ} {N : ℕ}, P.totalDegree < N →
        (∑ k ∈ Finset.range (P.totalDegree + 1),
          (((Complex.I * (((r - r') * ϑ : ℝ) : ℂ)) ^ k) / (k.factorial : ℂ)) •
            ((pderiv (R := ℂ) 0)^[k] ((pderiv (R := ℂ) 1)^[k] P))) =
          ∑ k ∈ Finset.range N,
            (((Complex.I * (((r - r') * ϑ : ℝ) : ℂ)) ^ k) / (k.factorial : ℂ)) •
              ((pderiv (R := ℂ) 0)^[k] ((pderiv (R := ℂ) 1)^[k] P)) := fun hPN ↦
      Finset.sum_subset (Finset.range_mono hPN) fun k _ hnot ↦ by
        rw [Finset.mem_range, not_lt] at hnot
        rw [iterate_pderiv_two_eq_zero_of_lt (by omega), smul_zero]
    let N := max F.totalDegree (c • F).totalDegree + 1
    rw [RingHom.id_apply, hsub (N := N) (by dsimp only [N]; omega),
      hsub (N := N) (by dsimp only [N]; omega), Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iterate_pderiv_smul, iterate_pderiv_smul, smul_comm]

theorem polyStarTransition_eq_sum_range (r r' ϑ : ℝ) {F : MvPolynomial (Fin 2) ℂ}
    {N : ℕ} (hN : F.totalDegree < N) :
    polyStarTransition r r' ϑ F =
      ∑ k ∈ Finset.range N,
        (((Complex.I * (((r - r') * ϑ : ℝ) : ℂ)) ^ k) / (k.factorial : ℂ)) •
          ((pderiv (R := ℂ) 0)^[k] ((pderiv (R := ℂ) 1)^[k] F)) := by
  change (∑ k ∈ Finset.range (F.totalDegree + 1), _) = _
  refine Finset.sum_subset (Finset.range_mono hN) fun k _ hnot ↦ ?_
  rw [Finset.mem_range, not_lt] at hnot
  rw [iterate_pderiv_two_eq_zero_of_lt (by omega), smul_zero]

theorem totalDegree_polyStarTransition_le (r r' ϑ : ℝ) (F : MvPolynomial (Fin 2) ℂ) :
    (polyStarTransition r r' ϑ F).totalDegree ≤ F.totalDegree := by
  rw [polyStarTransition_eq_sum_range r r' ϑ (Nat.lt_succ_self _)]
  refine totalDegree_finsetSum_le fun k _ ↦ (totalDegree_smul_le _ _).trans ?_
  exact (totalDegree_iterate_pderiv_two_le k k F).trans (Nat.sub_le _ _)

@[simp] theorem polyStarTransition_C (r r' ϑ : ℝ) (c : ℂ) :
    polyStarTransition r r' ϑ (C c) = C c := by
  rw [polyStarTransition_eq_sum_range r r' ϑ (N := 1) (by simp)]; simp

@[simp] theorem polyStarTransition_one (r r' ϑ : ℝ) : polyStarTransition r r' ϑ 1 = 1 := by
  simpa using polyStarTransition_C r r' ϑ 1

@[simp] theorem polyStarTransition_X_zero (r r' ϑ : ℝ) :
    polyStarTransition r r' ϑ (X 0) = X 0 := by
  rw [polyStarTransition_eq_sum_range r r' ϑ (N := 2) (by simp), Finset.sum_range_succ,
    Finset.sum_range_one]
  simp

@[simp] theorem polyStarTransition_X_one (r r' ϑ : ℝ) :
    polyStarTransition r r' ϑ (X 1) = X 1 := by
  rw [polyStarTransition_eq_sum_range r r' ϑ (N := 2) (by simp), Finset.sum_range_succ,
    Finset.sum_range_one]
  simp

@[simp]
theorem polyStarTransition_self (r ϑ : ℝ) (F : MvPolynomial (Fin 2) ℂ) :
    polyStarTransition r r ϑ F = F := by
  rw [polyStarTransition_eq_sum_range r r ϑ (Nat.lt_succ_self _), Finset.sum_range_succ']
  simp

private noncomputable def evalFormalSeries (ϑ : ℝ) (N : ℕ) {α β : ℂ}
    (f : FormalStarSeries (LinearMap.expBidiffCoeffs
      (pderiv (R := ℂ) (0 : Fin 2)) (pderiv (1 : Fin 2)) α β)) : MvPolynomial (Fin 2) ℂ :=
  ∑ n ∈ Finset.range N, ((ϑ : ℂ) ^ n) • f.coeff n

private lemma coeff_transition_constLinear (r r' : ℝ) (α β α' β' : ℂ)
    (F : MvPolynomial (Fin 2) ℂ) (m : ℕ) :
    (FormalStarSeries.expBidiffTransition (pderiv (R := ℂ) (0 : Fin 2)) (pderiv (1 : Fin 2))
        α β α' β' (Complex.I * ((r - r' : ℝ) : ℂ))
        (FormalStarSeries.constLinear (LinearMap.expBidiffCoeffs
          (pderiv (R := ℂ) (0 : Fin 2)) (pderiv (1 : Fin 2)) α β) F)).coeff m =
      ((m.factorial : ℂ)⁻¹ * (Complex.I * ((r - r' : ℝ) : ℂ)) ^ m) •
        ((pderiv (R := ℂ) 0)^[m] ((pderiv (R := ℂ) 1)^[m] F)) := by
  rw [FormalStarSeries.coeff_expBidiffTransition, Finset.sum_eq_single (m, 0)]
  · simp [FormalStarSeries.coeff_zero_constLinear]
  · rintro ⟨k, _ | j⟩ hk hne
    · exact (hne (Prod.ext (by rw [Finset.mem_antidiagonal, add_zero] at hk; exact hk) rfl)).elim
    · simp
  · exact fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (add_zero m))).elim

private lemma coeff_constLinear_mul_poly (α β : ℂ) (F G : MvPolynomial (Fin 2) ℂ) (m : ℕ) :
    (FormalStarSeries.constLinear (LinearMap.expBidiffCoeffs
        (pderiv (R := ℂ) (0 : Fin 2)) (pderiv (1 : Fin 2)) α β) F *
      FormalStarSeries.constLinear (LinearMap.expBidiffCoeffs
        (pderiv (R := ℂ) (0 : Fin 2)) (pderiv (1 : Fin 2)) α β) G).coeff m =
      LinearMap.expBidiffCoeffs (pderiv (R := ℂ) (0 : Fin 2)) (pderiv (1 : Fin 2)) α β m F G := by
  rw [FormalStarSeries.coeff_mul, Finset.sum_eq_single (m, 0)]
  · rw [Finset.sum_eq_single (0, 0)]
    · simp
    · rintro ⟨_ | a, _ | b⟩ _ hne <;> simp_all
    · exact fun h ↦ (h (Finset.mem_antidiagonal.mpr rfl)).elim
  · rintro ⟨k, l⟩ hkl hne
    rw [Finset.mem_antidiagonal] at hkl
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    rcases ab with ⟨_ | a, _ | b⟩
    · exact (hne (Prod.ext (by omega) (by omega))).elim
    · simp
    · simp
    · simp
  · exact fun h ↦ (h (Finset.mem_antidiagonal.mpr (add_zero m))).elim

private lemma evalFormalSeries_transition_constLinear (r r' ϑ : ℝ) (α β α' β' : ℂ)
    (F : MvPolynomial (Fin 2) ℂ) {N : ℕ} (hN : F.totalDegree < N) :
    evalFormalSeries ϑ N
      (FormalStarSeries.expBidiffTransition (pderiv (R := ℂ) (0 : Fin 2)) (pderiv (1 : Fin 2))
        α β α' β' (Complex.I * ((r - r' : ℝ) : ℂ))
        (FormalStarSeries.constLinear (LinearMap.expBidiffCoeffs
          (pderiv (R := ℂ) (0 : Fin 2)) (pderiv (1 : Fin 2)) α β) F)) =
      polyStarTransition r r' ϑ F := by
  rw [evalFormalSeries, polyStarTransition_eq_sum_range r r' ϑ hN]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [coeff_transition_constLinear, smul_smul]
  congr 1
  rw [show Complex.I * (((r - r') * ϑ : ℝ) : ℂ) = (ϑ : ℂ) * (Complex.I * ((r - r' : ℝ) : ℂ)) by
      push_cast; ring,
    mul_pow, div_eq_mul_inv]
  ring

private lemma evalFormalSeries_transition_self (r r' ϑ : ℝ) (α β α' β' : ℂ) {D K L : ℕ}
    (hL : D + 1 + K ≤ L)
    (f : FormalStarSeries (LinearMap.expBidiffCoeffs
      (pderiv (R := ℂ) (0 : Fin 2)) (pderiv (1 : Fin 2)) α β))
    (hvan : ∀ m, K ≤ m → f.coeff m = 0) (hdeg : ∀ m, (f.coeff m).totalDegree ≤ D) :
    evalFormalSeries ϑ L
      (FormalStarSeries.expBidiffTransition (pderiv (R := ℂ) (0 : Fin 2)) (pderiv (1 : Fin 2))
        α β α' β' (Complex.I * ((r - r' : ℝ) : ℂ)) f) =
      polyStarTransition r r' ϑ (evalFormalSeries ϑ K f) := by
  rw [evalFormalSeries]
  simp_rw [FormalStarSeries.coeff_expBidiffTransition, Finset.smul_sum]
  have hzero : ∀ k m, D + 1 ≤ k ∨ K ≤ m →
      ((ϑ : ℂ) ^ (k + m)) • (((algebraMap ℚ ℂ (k.factorial : ℚ)⁻¹) *
        (Complex.I * ((r - r' : ℝ) : ℂ)) ^ k) •
        ((pderiv (R := ℂ) 0)^[k] ((pderiv (R := ℂ) 1)^[k] (f.coeff m)))) = 0 := by
    intro k m hkm
    rcases hkm with hk | hm
    · rw [iterate_pderiv_two_eq_zero_of_lt ((hdeg m).trans_lt (by omega)), smul_zero, smul_zero]
    · rw [hvan m hm, iterate_pderiv_zero 1 k, iterate_pderiv_zero 0 k, smul_zero, smul_zero]
  have h1 : (∑ n ∈ Finset.range L, ∑ km ∈ Finset.antidiagonal n,
      ((ϑ : ℂ) ^ n) • (((algebraMap ℚ ℂ (km.1.factorial : ℚ)⁻¹) *
        (Complex.I * ((r - r' : ℝ) : ℂ)) ^ km.1) •
        ((pderiv (R := ℂ) 0)^[km.1] ((pderiv (R := ℂ) 1)^[km.1] (f.coeff km.2))))) =
      ∑ k ∈ Finset.range (D + 1), ∑ m ∈ Finset.range K,
        ((ϑ : ℂ) ^ (k + m)) • (((algebraMap ℚ ℂ (k.factorial : ℚ)⁻¹) *
          (Complex.I * ((r - r' : ℝ) : ℂ)) ^ k) •
          ((pderiv (R := ℂ) 0)^[k] ((pderiv (R := ℂ) 1)^[k] (f.coeff m)))) := by
    rw [← sum_range_antidiagonal_eq (D + 1) K L hL _ hzero]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun km hkm ↦ ?_
    rw [Finset.mem_antidiagonal.mp hkm]
  rw [h1, Finset.sum_comm, evalFormalSeries, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, polyStarTransition_eq_sum_range r r' ϑ ((hdeg m).trans_lt (Nat.lt_succ_self _)),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [smul_smul]
  congr 1
  simp only [map_inv₀, map_natCast, div_eq_mul_inv, pow_add]
  rw [show Complex.I * (((r - r') * ϑ : ℝ) : ℂ) = (ϑ : ℂ) * (Complex.I * ((r - r' : ℝ) : ℂ)) by
      push_cast; ring,
    mul_pow]
  ring

private lemma evalFormalSeries_mul (r' ϑ : ℝ) {D NF NG L : ℕ} (hL : D + 1 + (NF + NG) ≤ L)
    (f g : FormalStarSeries (LinearMap.expBidiffCoeffs
      (pderiv (R := ℂ) (0 : Fin 2)) (pderiv (1 : Fin 2))
      (ncStarWeightLeft r') (ncStarWeightRight r')))
    (hfv : ∀ a, NF ≤ a → f.coeff a = 0) (hgv : ∀ b, NG ≤ b → g.coeff b = 0)
    (hfd : ∀ a, (f.coeff a).totalDegree ≤ D) :
    evalFormalSeries ϑ L (f * g) =
      polyStarMul r' ϑ (evalFormalSeries ϑ NF f) (evalFormalSeries ϑ NG g) := by
  rw [evalFormalSeries]
  simp_rw [FormalStarSeries.coeff_mul, Finset.smul_sum]
  have houter := sum_range_antidiagonal_eq (D + 1) (NF + NG) L hL
    (fun i1 i2 ↦ ∑ j ∈ Finset.antidiagonal i2,
      ((ϑ : ℂ) ^ (i1 + i2)) • LinearMap.expBidiffCoeffs (pderiv (R := ℂ) (0 : Fin 2))
        (pderiv (1 : Fin 2)) (ncStarWeightLeft r') (ncStarWeightRight r') i1
        (f.coeff j.1) (g.coeff j.2))
    (fun i1 i2 hi ↦ by
      rcases hi with h1 | h2
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hlt : (f.coeff j.1).totalDegree < i1 := (hfd j.1).trans_lt (Nat.lt_of_succ_le h1)
        have hz := ncStarCoeffs_eq_zero_of_totalDegree_lt_left r'
          (F := f.coeff j.1) (G := g.coeff j.2) hlt
        rw [ncStarCoeffs_def] at hz
        rw [hz, smul_zero]
      · refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_antidiagonal] at hj
        by_cases ha : NF ≤ j.1
        · rw [hfv j.1 ha, map_zero, LinearMap.zero_apply, smul_zero]
        · rw [hgv j.2 (by omega), map_zero, smul_zero])
  have houter' : (∑ n ∈ Finset.range L, ∑ i ∈ Finset.antidiagonal n,
      ∑ j ∈ Finset.antidiagonal i.2,
        ((ϑ : ℂ) ^ n) • LinearMap.expBidiffCoeffs (pderiv (R := ℂ) (0 : Fin 2))
          (pderiv (1 : Fin 2)) (ncStarWeightLeft r') (ncStarWeightRight r') i.1
          (f.coeff j.1) (g.coeff j.2)) =
      ∑ i1 ∈ Finset.range (D + 1), ∑ i2 ∈ Finset.range (NF + NG),
        ∑ j ∈ Finset.antidiagonal i2, ((ϑ : ℂ) ^ (i1 + i2)) •
          LinearMap.expBidiffCoeffs (pderiv (R := ℂ) (0 : Fin 2)) (pderiv (1 : Fin 2))
            (ncStarWeightLeft r') (ncStarWeightRight r') i1 (f.coeff j.1) (g.coeff j.2) := by
    rw [← houter]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun i hi ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mem_antidiagonal.mp hi]
  rw [houter']
  have hdeg_eval : (evalFormalSeries ϑ NF f).totalDegree ≤ D :=
    totalDegree_finsetSum_le fun a _ ↦ (totalDegree_smul_le _ _).trans (hfd a)
  rw [polyStarMul_eq_sum_range_left r' ϑ (hdeg_eval.trans_lt (Nat.lt_succ_self _))]
  refine Finset.sum_congr rfl fun i1 _ ↦ ?_
  have hinner := sum_range_antidiagonal_eq NF NG (NF + NG) (le_refl _)
    (fun a b ↦ ((ϑ : ℂ) ^ (i1 + (a + b))) •
      LinearMap.expBidiffCoeffs (pderiv (R := ℂ) (0 : Fin 2)) (pderiv (1 : Fin 2))
        (ncStarWeightLeft r') (ncStarWeightRight r') i1 (f.coeff a) (g.coeff b))
    (fun a b hab ↦ by
      rcases hab with ha | hb
      · rw [hfv a ha, map_zero, LinearMap.zero_apply, smul_zero]
      · rw [hgv b hb, map_zero, smul_zero])
  have hinner' : (∑ i2 ∈ Finset.range (NF + NG), ∑ j ∈ Finset.antidiagonal i2,
      ((ϑ : ℂ) ^ (i1 + i2)) • LinearMap.expBidiffCoeffs (pderiv (R := ℂ) (0 : Fin 2))
        (pderiv (1 : Fin 2)) (ncStarWeightLeft r') (ncStarWeightRight r') i1
        (f.coeff j.1) (g.coeff j.2)) =
      ∑ a ∈ Finset.range NF, ∑ b ∈ Finset.range NG,
        ((ϑ : ℂ) ^ (i1 + (a + b))) •
          LinearMap.expBidiffCoeffs (pderiv (R := ℂ) (0 : Fin 2)) (pderiv (1 : Fin 2))
            (ncStarWeightLeft r') (ncStarWeightRight r') i1 (f.coeff a) (g.coeff b) := by
    rw [← hinner]
    refine Finset.sum_congr rfl fun i2 _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_antidiagonal.mp hj]
  rw [hinner', ncStarCoeffs_def, evalFormalSeries, evalFormalSeries]
  simp_rw [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [smul_smul, pow_add]
  congr 1; ring

/-- Composition law `polyStarTransition r' r'' ϑ (polyStarTransition r r' ϑ F) =
polyStarTransition r r'' ϑ F`. -/
theorem polyStarTransition_comp (r r' r'' ϑ : ℝ) (F : MvPolynomial (Fin 2) ℂ) :
    polyStarTransition r' r'' ϑ (polyStarTransition r r' ϑ F) =
      polyStarTransition r r'' ϑ F := by
  let dx : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) := pderiv (0 : Fin 2)
  let dy : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) := pderiv (1 : Fin 2)
  let f := FormalStarSeries.constLinear (LinearMap.expBidiffCoeffs dx dy
    (ncStarWeightLeft r) (ncStarWeightRight r)) F
  let γ₁ : ℂ := Complex.I * ((r - r' : ℝ) : ℂ)
  let γ₂ : ℂ := Complex.I * ((r' - r'' : ℝ) : ℂ)
  let T₁ := FormalStarSeries.expBidiffTransition dx dy
    (ncStarWeightLeft r) (ncStarWeightRight r) (ncStarWeightLeft r') (ncStarWeightRight r') γ₁ f
  have hcomp := FormalStarSeries.expBidiffTransition_comp dx dy (MvPolynomial.pderiv_comm 0 1)
    (ncStarWeightLeft r) (ncStarWeightRight r) (ncStarWeightLeft r') (ncStarWeightRight r')
    (ncStarWeightLeft r'') (ncStarWeightRight r'') γ₁ γ₂ f
  have hγ : γ₁ + γ₂ = Complex.I * ((r - r'' : ℝ) : ℂ) := by dsimp only [γ₁, γ₂]; push_cast; ring
  rw [hγ] at hcomp
  let N := F.totalDegree + 1
  have hvan : ∀ m, N ≤ m → T₁.coeff m = 0 := fun m hm ↦ by
    rw [coeff_transition_constLinear, iterate_pderiv_two_eq_zero_of_lt (by omega), smul_zero]
  have hdeg : ∀ m, (T₁.coeff m).totalDegree ≤ F.totalDegree := fun m ↦ by
    rw [coeff_transition_constLinear]
    exact (totalDegree_smul_le _ _).trans
      ((totalDegree_iterate_pderiv_two_le m m F).trans (Nat.sub_le _ _))
  have hL := evalFormalSeries_transition_self r' r'' ϑ
    (ncStarWeightLeft r') (ncStarWeightRight r') (ncStarWeightLeft r'') (ncStarWeightRight r'')
    (D := F.totalDegree) (K := N) (L := 2 * N) (by dsimp only [N]; omega) T₁ hvan hdeg
  rw [evalFormalSeries_transition_constLinear r r' ϑ _ _ _ _ F (Nat.lt_succ_self _), hcomp,
    evalFormalSeries_transition_constLinear r r'' ϑ _ _ _ _ F (by dsimp only [N]; omega)] at hL
  exact hL.symm

/-- Bayen–Flato multiplicativity `(3.8)` on polynomials:
`polyStarTransition r r' ϑ (polyStarMul r ϑ F G) =
polyStarMul r' ϑ (polyStarTransition r r' ϑ F) (polyStarTransition r r' ϑ G)`. -/
theorem polyStarTransition_polyStarMul (r r' ϑ : ℝ) (F G : MvPolynomial (Fin 2) ℂ) :
    polyStarTransition r r' ϑ (polyStarMul r ϑ F G) =
      polyStarMul r' ϑ (polyStarTransition r r' ϑ F) (polyStarTransition r r' ϑ G) := by
  let dx : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) := pderiv (0 : Fin 2)
  let dy : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) := pderiv (1 : Fin 2)
  let α := ncStarWeightLeft r; let β := ncStarWeightRight r
  let γ : ℂ := Complex.I * ((r - r' : ℝ) : ℂ)
  have hα : α + γ = ncStarWeightLeft r' := by
    dsimp only [α, γ]; rw [ncStarWeightLeft_def, ncStarWeightLeft_def]; push_cast; ring
  have hβ : β + γ = ncStarWeightRight r' := by
    dsimp only [β, γ]; rw [ncStarWeightRight_def, ncStarWeightRight_def]; push_cast; ring
  let f := FormalStarSeries.constLinear (LinearMap.expBidiffCoeffs dx dy α β) F
  let g := FormalStarSeries.constLinear (LinearMap.expBidiffCoeffs dx dy α β) G
  have hmul := FormalStarSeries.expBidiffTransition_mul dx dy
    (MvPolynomial.pderiv_comm 0 1) α β γ f g
  rw [hα, hβ] at hmul
  let TF := FormalStarSeries.expBidiffTransition dx dy α β
    (ncStarWeightLeft r') (ncStarWeightRight r') γ f
  let TG := FormalStarSeries.expBidiffTransition dx dy α β
    (ncStarWeightLeft r') (ncStarWeightRight r') γ g
  let D := F.totalDegree + G.totalDegree
  let L := D + 1 + (F.totalDegree + 1 + (G.totalDegree + 1)) + D
  have hLHS := evalFormalSeries_transition_self r r' ϑ α β
    (ncStarWeightLeft r') (ncStarWeightRight r') (D := D) (K := D + 1) (L := L)
    (by dsimp only [D, L]; omega) (f * g)
    (fun m hm ↦ by
      rw [coeff_constLinear_mul_poly, ← ncStarCoeffs_def]
      exact ncStarCoeffs_eq_zero_of_totalDegree_lt_left r (by dsimp only [D] at hm; omega))
    (fun m ↦ by
      rw [coeff_constLinear_mul_poly, ← ncStarCoeffs_def]
      exact (totalDegree_ncStarCoeffs_le r m F G).trans (Nat.sub_le _ _))
  have heval_fg : evalFormalSeries ϑ (D + 1) (f * g) = polyStarMul r ϑ F G := by
    rw [evalFormalSeries,
      polyStarMul_eq_sum_range_left r ϑ (N := D + 1) (by dsimp only [D]; omega)]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [coeff_constLinear_mul_poly, ncStarCoeffs_def]
  have hRHS := evalFormalSeries_mul r' ϑ (D := F.totalDegree) (NF := F.totalDegree + 1)
    (NG := G.totalDegree + 1) (L := L) (by dsimp only [D, L]; omega) TF TG
    (fun a ha ↦ by rw [coeff_transition_constLinear, iterate_pderiv_two_eq_zero_of_lt (by omega),
      smul_zero])
    (fun b hb ↦ by rw [coeff_transition_constLinear, iterate_pderiv_two_eq_zero_of_lt (by omega),
      smul_zero])
    (fun a ↦ by
      rw [coeff_transition_constLinear]
      exact (totalDegree_smul_le _ _).trans
        ((totalDegree_iterate_pderiv_two_le a a F).trans (Nat.sub_le _ _)))
  have hTF := evalFormalSeries_transition_constLinear r r' ϑ α β
    (ncStarWeightLeft r') (ncStarWeightRight r') F (Nat.lt_succ_self _)
  have hTG := evalFormalSeries_transition_constLinear r r' ϑ α β
    (ncStarWeightLeft r') (ncStarWeightRight r') G (Nat.lt_succ_self _)
  rw [hTF, hTG] at hRHS
  rw [heval_fg] at hLHS
  exact hLHS.symm.trans ((congrArg (evalFormalSeries ϑ L) hmul).trans hRHS)

/-- Bayen–Flato `ℂ`-algebra isomorphism `PlaneStarPoly r ϑ ≃ₐ[ℂ] PlaneStarPoly r' ϑ`
`(3.8)–(3.9)`. -/
noncomputable def polyStarTransitionAlgEquiv (r r' ϑ : ℝ) :
    PlaneStarPoly r ϑ ≃ₐ[ℂ] PlaneStarPoly r' ϑ where
  toFun a := ⟨polyStarTransition r r' ϑ a.toPoly⟩
  invFun b := ⟨polyStarTransition r' r ϑ b.toPoly⟩
  left_inv a := PlaneStarPoly.ext (by
    change polyStarTransition r' r ϑ (polyStarTransition r r' ϑ a.toPoly) = a.toPoly
    rw [polyStarTransition_comp, polyStarTransition_self])
  right_inv b := PlaneStarPoly.ext (by
    change polyStarTransition r r' ϑ (polyStarTransition r' r ϑ b.toPoly) = b.toPoly
    rw [polyStarTransition_comp, polyStarTransition_self])
  map_mul' a b := PlaneStarPoly.ext (polyStarTransition_polyStarMul r r' ϑ a.toPoly b.toPoly)
  map_add' a b := PlaneStarPoly.ext (map_add _ a.toPoly b.toPoly)
  commutes' c := PlaneStarPoly.ext (by simp)

@[simp]
theorem polyStarTransitionAlgEquiv_apply (r r' ϑ : ℝ) (a : PlaneStarPoly r ϑ) :
    (polyStarTransitionAlgEquiv r r' ϑ a).toPoly = polyStarTransition r r' ϑ a.toPoly := rfl

@[simp]
theorem polyStarTransitionAlgEquiv_symm_apply (r r' ϑ : ℝ) (b : PlaneStarPoly r' ϑ) :
    ((polyStarTransitionAlgEquiv r r' ϑ).symm b).toPoly = polyStarTransition r' r ϑ b.toPoly := rfl

end PolyStarTransition

end Papers.arxiv_2211_07192
