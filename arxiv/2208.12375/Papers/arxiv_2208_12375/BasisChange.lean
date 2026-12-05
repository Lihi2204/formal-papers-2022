module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Galvin, Yufei Zhang, "Totally
   non-negativity of a family of change-of-basis matrices", arXiv:2208.12375,
   https://arxiv.org/abs/2208.12375, DOI: https://doi.org/10.1016/j.laa.2023.07.009. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.DegreeLT

import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# Falling-Product Polynomial Bases and Change-of-Basis Matrices

This module develops the falling-product polynomial bases $\mathcal{B}_{\mathbf{a}}$ and
the change-of-basis matrices $M_{\mathbf{e} \to \mathbf{a}}$ over an arbitrary commutative ring
`R`, following Section 1 of Galvin and Zhang (`main.tex`).

Given sequences `a, e : Fin n → R` (encoding $(a_1, \dots, a_n)$ and $(e_1, \dots, e_n)$ in
$0$-based indexing) and indices `m, k : Fin (n + 1)`, the $(m, k)$ entry of
`Papers.arxiv_2208_12375.basisChangeMatrix R a e` is the coefficient of
$\prod_{j = 0}^{k - 1} (X - a_j)$ in the expansion of $\prod_{i = 0}^{m - 1} (X - e_i)$ in
the basis `fallingBasis R a` of `R[X]_(n + 1)`.

## Main declarations

- `Papers.arxiv_2208_12375.fallingBasisPoly`, `Papers.arxiv_2208_12375.fallingBasisPoly_def`,
  `Papers.arxiv_2208_12375.fallingBasisPoly_zero`,
  `Papers.arxiv_2208_12375.fallingBasisPoly_succ`,
  `Papers.arxiv_2208_12375.fallingBasisPoly_succ_head`,
  `Papers.arxiv_2208_12375.monic_fallingBasisPoly`,
  `Papers.arxiv_2208_12375.natDegree_fallingBasisPoly`,
  `Papers.arxiv_2208_12375.degree_fallingBasisPoly_le`,
  `Papers.arxiv_2208_12375.fallingBasisPoly_mem_degreeLT`,
  `Papers.arxiv_2208_12375.fallingBasisPoly_sub_mem_degreeLT`:
  falling-product polynomials $\prod_{j < k} (X - a_j)$, their monicity, degrees, and membership
  in `R[X]_(n + 1)`.
- `Papers.arxiv_2208_12375.fallingBasis`, `Papers.arxiv_2208_12375.fallingBasis_apply`,
  `Papers.arxiv_2208_12375.fallingBasisPoly_linearIndependent`,
  `Papers.arxiv_2208_12375.fallingBasisPoly_span`,
  `Papers.arxiv_2208_12375.fallingBasis_sum_repr`,
  `Papers.arxiv_2208_12375.eq_sum_C_mul_fallingBasisPoly_iff`,
  `Papers.arxiv_2208_12375.fallingBasis_expansion_unique`:
  the module basis $\mathcal{B}_{\mathbf{a}}$ of `R[X]_(n + 1)` and expansion uniqueness.
- `Papers.arxiv_2208_12375.basisChangeMatrix`, `Papers.arxiv_2208_12375.basisChangeMatrix_def`,
  `Papers.arxiv_2208_12375.basisChangeMatrix_apply`,
  `Papers.arxiv_2208_12375.fallingBasisPoly_eq_sum_basisChangeMatrix`,
  `Papers.arxiv_2208_12375.basisChangeMatrix_eq_iff`,
  `Papers.arxiv_2208_12375.basisChangeMatrix_eq_zero_of_lt`,
  `Papers.arxiv_2208_12375.basisChangeMatrix_diag`,
  `Papers.arxiv_2208_12375.basisChangeMatrix_zero_zero`,
  `Papers.arxiv_2208_12375.basisChangeMatrix_zero_of_pos`,
  `Papers.arxiv_2208_12375.basisChangeMatrix_col_zero`,
  `Papers.arxiv_2208_12375.basisChangeMatrix_col_zero_of_pos`,
  `Papers.arxiv_2208_12375.basisChangeMatrix_succ_zero`,
  `Papers.arxiv_2208_12375.basisChangeMatrix_succ_succ`,
  `Papers.arxiv_2208_12375.basisChangeMatrix_succ_succ_of_lt`,
  `Papers.arxiv_2208_12375.basisChangeMatrix_succ_last`:
  the change-of-basis matrix $M_{\mathbf{e} \to \mathbf{a}}$, lower-triangularity,
  boundary formulas, and fundamental recurrence.

## Source correspondence

Source file: `main.tex`, Section 1:

- Falling-product bases $\mathcal{B}_{\mathbf{a}}$ and change-of-basis matrix
  $M_{\mathbf{e} \to \mathbf{a}}$ (`main.tex:89-97`):
  `fallingBasisPoly`, `fallingBasis`, `basisChangeMatrix`, `basisChangeMatrix_eq_zero_of_lt`,
  `basisChangeMatrix_diag`.
- Recurrence `\label{Mae-rec}` and initial conditions (`main.tex:230-237`):
  `basisChangeMatrix_zero_zero`, `basisChangeMatrix_zero_of_pos`, `basisChangeMatrix_col_zero`,
  `basisChangeMatrix_col_zero_of_pos`, `basisChangeMatrix_succ_zero`,
  `basisChangeMatrix_succ_succ`, `basisChangeMatrix_succ_succ_of_lt`,
  `basisChangeMatrix_succ_last`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_12375

open Finset Module Polynomial
open scoped Polynomial

section FallingBasisPoly

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The `k`-th falling-product polynomial $\prod_{j = 0}^{k - 1} (X - a_j)$ associated to a
sequence `a : Fin n → R` and index `k : Fin (n + 1)`. -/
noncomputable def fallingBasisPoly (a : Fin n → R) (k : Fin (n + 1)) : R[X] :=
  ∏ j : Fin k.1, (X - C (a ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt_succ k.2)⟩))

/-- Unfolding identity for `fallingBasisPoly`. -/
theorem fallingBasisPoly_def (a : Fin n → R) (k : Fin (n + 1)) :
    fallingBasisPoly a k =
      ∏ j : Fin k.1, (X - C (a ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt_succ k.2)⟩)) :=
  rfl

/-- The `0`-th falling-product polynomial is `1`. -/
@[simp]
theorem fallingBasisPoly_zero (a : Fin n → R) : fallingBasisPoly a 0 = 1 := by
  rw [fallingBasisPoly_def,
    Finset.univ_eq_empty_iff.mpr ⟨fun j ↦ Nat.not_lt_zero j.1 j.2⟩, Finset.prod_empty]

/-- Successor recurrence `fallingBasisPoly a k.succ = fallingBasisPoly a k.castSucc * (X - C (a k))`
for `k : Fin n`. -/
theorem fallingBasisPoly_succ (a : Fin n → R) (k : Fin n) :
    fallingBasisPoly a k.succ = fallingBasisPoly a k.castSucc * (X - C (a k)) := by
  simp only [fallingBasisPoly_def, Fin.val_succ, Fin.val_castSucc]
  rw [Fin.prod_univ_castSucc]
  rfl

/-- Head-peeling recurrence `fallingBasisPoly a k.succ = (X - C (a 0)) * fallingBasisPoly
(a ∘ Fin.succ) k` for `a : Fin (n + 1) → R`. -/
theorem fallingBasisPoly_succ_head (a : Fin (n + 1) → R) (k : Fin (n + 1)) :
    fallingBasisPoly a k.succ = (X - C (a 0)) * fallingBasisPoly (a ∘ Fin.succ) k := by
  simp only [fallingBasisPoly_def, Fin.val_succ]
  rw [Fin.prod_univ_succ]
  rfl

/-- Every falling-product polynomial is monic. -/
theorem monic_fallingBasisPoly (a : Fin n → R) (k : Fin (n + 1)) :
    (fallingBasisPoly a k).Monic := by
  refine Fin.induction ?_ ?_ k
  · simp [monic_one]
  · intro i hi
    rw [fallingBasisPoly_succ]
    exact hi.mul (monic_X_sub_C (a i))

/-- Over a nontrivial commutative ring, `fallingBasisPoly a k` has `natDegree` equal to `k.1`. -/
theorem natDegree_fallingBasisPoly [Nontrivial R] (a : Fin n → R) (k : Fin (n + 1)) :
    (fallingBasisPoly a k).natDegree = k.1 := by
  refine Fin.induction ?_ ?_ k
  · simp
  · intro i hi
    rw [fallingBasisPoly_succ,
      (monic_fallingBasisPoly a i.castSucc).natDegree_mul' (monic_X_sub_C (a i)).ne_zero,
      natDegree_X_sub_C, hi]
    simp

/-- Upper bound `(fallingBasisPoly a k).degree ≤ k.1` over any commutative ring. -/
theorem degree_fallingBasisPoly_le (a : Fin n → R) (k : Fin (n + 1)) :
    (fallingBasisPoly a k).degree ≤ k.1 := by
  refine Fin.induction ?_ ?_ k
  · simp
  · intro i hi
    rw [fallingBasisPoly_succ]
    refine (degree_mul_le _ _).trans ?_
    have h1 : (X - C (a i)).degree ≤ ((1 : ℕ) : WithBot ℕ) := degree_X_sub_C_le (a i)
    have h2 : (fallingBasisPoly a i.castSucc).degree + (X - C (a i)).degree ≤
        (i.1 : WithBot ℕ) + 1 := add_le_add hi h1
    simpa [Fin.val_castSucc, Fin.val_succ, Nat.cast_add] using h2

/-- Over a nontrivial commutative ring, `(fallingBasisPoly a k).degree = k.1`. -/
theorem degree_fallingBasisPoly [Nontrivial R] (a : Fin n → R) (k : Fin (n + 1)) :
    (fallingBasisPoly a k).degree = k.1 := by
  rw [degree_eq_natDegree (monic_fallingBasisPoly a k).ne_zero, natDegree_fallingBasisPoly]

/-- Every falling-product polynomial belongs to `R[X]_(n + 1)`. -/
@[simp]
theorem fallingBasisPoly_mem_degreeLT (a : Fin n → R) (k : Fin (n + 1)) :
    fallingBasisPoly a k ∈ R[X]_(n + 1) :=
  mem_degreeLT.mpr ((degree_fallingBasisPoly_le a k).trans_lt (Nat.cast_lt.mpr k.2))

/-- The difference of two equal-index falling-product polynomials belongs to `R[X]_(m.1)`. -/
theorem fallingBasisPoly_sub_mem_degreeLT (a e : Fin n → R) (m : Fin (n + 1)) :
    fallingBasisPoly e m - fallingBasisPoly a m ∈ R[X]_(m.1) := by
  nontriviality R
  simpa [natDegree_fallingBasisPoly] using
    (monic_fallingBasisPoly e m).sub_mem_degreeLT (monic_fallingBasisPoly a m)
      (by simp [natDegree_fallingBasisPoly])

/-- The coefficient of `X ^ k.1` in `fallingBasisPoly a k` is `1`. -/
theorem coeff_fallingBasisPoly_self (a : Fin n → R) (k : Fin (n + 1)) :
    (fallingBasisPoly a k).coeff k.1 = 1 := by
  refine Fin.induction ?_ ?_ k
  · simp
  · intro i hi
    rw [fallingBasisPoly_succ, Fin.val_succ, mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C]
    have hzero : (fallingBasisPoly a i.castSucc).coeff (i.1 + 1) = 0 :=
      coeff_eq_zero_of_degree_lt ((degree_fallingBasisPoly_le a i.castSucc).trans_lt
        (Nat.cast_lt.mpr (by simp)))
    rw [hzero, zero_mul, sub_zero]
    simpa using hi

/-- The coefficient of `X ^ d` in `fallingBasisPoly a k` vanishes whenever `k.1 < d`. -/
theorem coeff_fallingBasisPoly_of_lt (a : Fin n → R) {k : Fin (n + 1)} {d : ℕ} (hkd : k.1 < d) :
    (fallingBasisPoly a k).coeff d = 0 :=
  coeff_eq_zero_of_degree_lt ((degree_fallingBasisPoly_le a k).trans_lt (Nat.cast_lt.mpr hkd))

end FallingBasisPoly

section FallingBasis

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Linear independence of the falling-product basis polynomials in `R[X]_(n + 1)`. -/
theorem fallingBasisPoly_linearIndependent (a : Fin n → R) :
    LinearIndependent R
      (fun k : Fin (n + 1) ↦
        (⟨fallingBasisPoly a k, fallingBasisPoly_mem_degreeLT a k⟩ : R[X]_(n + 1))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push Not at hne
  let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun k ↦ c k ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨k, hk⟩ := hne
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let m : Fin (n + 1) := S.max' hS
  have hm_mem : m ∈ S := S.max'_mem hS
  have hm_ne : c m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
  have hpoly : (∑ k : Fin (n + 1), C (c k) * fallingBasisPoly a k) = 0 := by
    have hcoe := congrArg (Subtype.val : R[X]_(n + 1) → R[X]) hc
    simpa [Submodule.coe_sum, SetLike.val_smul, smul_eq_C_mul] using hcoe
  have hcoeff := congrArg (fun p : R[X] ↦ p.coeff m.1) hpoly
  rw [coeff_zero, finsetSum_coeff, Finset.sum_eq_single m] at hcoeff
  · simp only [coeff_C_mul, coeff_fallingBasisPoly_self, mul_one] at hcoeff
    exact hm_ne hcoeff
  · intro k _ hkm
    by_cases hck : c k = 0
    · simp [hck]
    · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck⟩
      have hkm_lt : k.1 < m.1 := lt_of_le_of_ne (Finset.le_max' S k hkS) (Fin.val_ne_of_ne hkm)
      simp [coeff_C_mul, coeff_fallingBasisPoly_of_lt a hkm_lt]
  · intro hm_univ
    exact absurd (Finset.mem_univ m) hm_univ

/-- Spanning property of the falling-product basis polynomials in `R[X]_(n + 1)`. -/
theorem fallingBasisPoly_span (a : Fin n → R) :
    ⊤ ≤ Submodule.span R (Set.range fun k : Fin (n + 1) ↦
      (⟨fallingBasisPoly a k, fallingBasisPoly_mem_degreeLT a k⟩ : R[X]_(n + 1))) := by
  have hdeg : ∀ d : ℕ, d ≤ n + 1 → ∀ p : R[X], p ∈ R[X]_d →
      ∀ hp : p ∈ R[X]_(n + 1),
        (⟨p, hp⟩ : R[X]_(n + 1)) ∈ Submodule.span R (Set.range fun k : Fin (n + 1) ↦
          (⟨fallingBasisPoly a k, fallingBasisPoly_mem_degreeLT a k⟩ : R[X]_(n + 1))) := by
    intro d
    induction d with
    | zero =>
      intro _ p hp hp'
      have hp0 : p = 0 := by
        rw [mem_degreeLT] at hp
        by_contra hne
        have hle : (0 : WithBot ℕ) ≤ p.degree := by
          rw [degree_eq_natDegree hne]
          exact Nat.cast_nonneg _
        exact absurd (hle.trans_lt hp) (by simp)
      subst hp0
      exact Submodule.zero_mem _
    | succ d ih =>
      intro hd p hp hp'
      let k : Fin (n + 1) := ⟨d, hd⟩
      let c : R := p.coeff d
      let q : R[X] := p - C c * fallingBasisPoly a k
      have hq_deg : q ∈ R[X]_d := by
        rw [mem_degreeLT] at hp ⊢
        have hck_deg : (C c * fallingBasisPoly a k).degree ≤ (d : WithBot ℕ) := by
          refine (degree_mul_le _ _).trans ?_
          have hC := degree_C_le (a := c)
          have hfb := degree_fallingBasisPoly_le a k
          simpa using add_le_add hC hfb
        have hlt_succ : (d : WithBot ℕ) < ((d + 1 : ℕ) : WithBot ℕ) :=
          Nat.cast_lt.mpr (Nat.lt_succ_self d)
        have hq_lt : q.degree < ((d + 1 : ℕ) : WithBot ℕ) :=
          (degree_sub_le p _).trans_lt (max_lt hp (hck_deg.trans_lt hlt_succ))
        by_cases hq0 : q = 0
        · simp [hq0]
        · rw [degree_eq_natDegree hq0] at hq_lt ⊢
          have hq_nat : q.natDegree < d + 1 := Nat.cast_lt.mp hq_lt
          have hq_coeff : q.coeff d = 0 := by
            have hk_coeff := coeff_fallingBasisPoly_self a k
            simp only [q, c, coeff_sub, coeff_C_mul]
            rw [show d = k.1 from rfl, hk_coeff, mul_one, sub_self]
          have hq_ne_d : q.natDegree ≠ d := by
            intro hnd
            exact leadingCoeff_ne_zero.mpr hq0 (by rw [leadingCoeff, hnd, hq_coeff])
          exact Nat.cast_lt.mpr (lt_of_le_of_ne (Nat.lt_succ_iff.mp hq_nat) hq_ne_d)
      have hq' : q ∈ R[X]_(n + 1) :=
        mem_degreeLT.mpr ((mem_degreeLT.mp hq_deg).trans_le (Nat.cast_le.mpr (by omega)))
      have hq_mem := ih (by omega) q hq_deg hq'
      have hk_mem : (⟨fallingBasisPoly a k, fallingBasisPoly_mem_degreeLT a k⟩ : R[X]_(n + 1)) ∈
          Submodule.span R (Set.range fun j : Fin (n + 1) ↦
            (⟨fallingBasisPoly a j, fallingBasisPoly_mem_degreeLT a j⟩ : R[X]_(n + 1))) :=
        Submodule.subset_span ⟨k, rfl⟩
      have hdecomp : (⟨p, hp'⟩ : R[X]_(n + 1)) =
          c • ⟨fallingBasisPoly a k, fallingBasisPoly_mem_degreeLT a k⟩ + ⟨q, hq'⟩ := by
        ext1
        simp [q, smul_eq_C_mul]
      rw [hdecomp]
      exact Submodule.add_mem _ (Submodule.smul_mem _ c hk_mem) hq_mem
  intro p _
  exact hdeg (n + 1) le_rfl p.1 (mem_degreeLT.mpr (mem_degreeLT.mp p.2)) p.2

variable (R) in
/-- The falling-product basis $\mathcal{B}_{\mathbf{a}} = \bigl\{\prod_{j < k} (X - a_j) :
0 \le k \le n\bigr\}$ of `R[X]_(n + 1)` as a `Module.Basis`. -/
noncomputable def fallingBasis (a : Fin n → R) : Module.Basis (Fin (n + 1)) R R[X]_(n + 1) :=
  Module.Basis.mk (fallingBasisPoly_linearIndependent a) (fallingBasisPoly_span a)

/-- Evaluation of `fallingBasis` at `k` in `R[X]`. -/
@[simp]
theorem fallingBasis_apply (a : Fin n → R) (k : Fin (n + 1)) :
    (fallingBasis R a k : R[X]) = fallingBasisPoly a k := by
  rw [fallingBasis, Module.Basis.mk_apply]

/-- Expansion of any element of `R[X]_(n + 1)` in the falling-product basis. -/
theorem fallingBasis_sum_repr (a : Fin n → R) (p : R[X]_(n + 1)) :
    (p : R[X]) = ∑ k : Fin (n + 1), C ((fallingBasis R a).repr p k) * fallingBasisPoly a k := by
  have h := congrArg (Submodule.subtype (R[X]_(n + 1))) ((fallingBasis R a).sum_repr p)
  rw [map_sum] at h
  simpa [smul_eq_C_mul] using h.symm

/-- Characterization of the coordinates of `p : R[X]_(n + 1)` in `fallingBasis R a`. -/
theorem eq_sum_C_mul_fallingBasisPoly_iff (a : Fin n → R) (p : R[X]_(n + 1))
    (c : Fin (n + 1) → R) :
    (p : R[X]) = ∑ k : Fin (n + 1), C (c k) * fallingBasisPoly a k ↔
      ∀ k : Fin (n + 1), (fallingBasis R a).repr p k = c k := by
  constructor
  · intro hp k
    have hsum : ∑ j : Fin (n + 1), (fallingBasis R a).repr p j • fallingBasis R a j =
        ∑ j : Fin (n + 1), c j • fallingBasis R a j := by
      ext1
      simp only [Submodule.coe_sum, SetLike.val_smul, smul_eq_C_mul, fallingBasis_apply]
      rw [← fallingBasis_sum_repr a p, hp]
    have huniq := Fintype.linearIndependent_iff.mp (fallingBasis R a).linearIndependent
      (fun j ↦ (fallingBasis R a).repr p j - c j)
      (by simp_rw [sub_smul, Finset.sum_sub_distrib, hsum, sub_self])
    exact sub_eq_zero.mp (huniq k)
  · intro hrepr
    rw [fallingBasis_sum_repr a p]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hrepr k]

/-- Uniqueness of coefficients in an expansion over `fallingBasisPoly`. -/
theorem fallingBasis_expansion_unique (a : Fin n → R) {c₁ c₂ : Fin (n + 1) → R}
    (h : ∑ k : Fin (n + 1), C (c₁ k) * fallingBasisPoly a k =
      ∑ k : Fin (n + 1), C (c₂ k) * fallingBasisPoly a k) :
    c₁ = c₂ := by
  have hmem : ∑ k : Fin (n + 1), C (c₁ k) * fallingBasisPoly a k ∈ R[X]_(n + 1) :=
    Submodule.sum_mem _ fun k _ ↦ by
      rw [← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (fallingBasisPoly_mem_degreeLT a k)
  let p : R[X]_(n + 1) := ⟨∑ k : Fin (n + 1), C (c₁ k) * fallingBasisPoly a k, hmem⟩
  have h1 := (eq_sum_C_mul_fallingBasisPoly_iff a p c₁).mp rfl
  have h2 := (eq_sum_C_mul_fallingBasisPoly_iff a p c₂).mp h
  ext k
  exact (h1 k).symm.trans (h2 k)

end FallingBasis

section BasisChangeMatrix

variable (R : Type*) [CommRing R] {n : ℕ}

/-- The $(n + 1) \times (n + 1)$ change-of-basis matrix $M_{\mathbf{e} \to \mathbf{a}}$ whose
`(m, k)` entry is the coefficient of `fallingBasisPoly a k` in the expansion of
`fallingBasisPoly e m` in `fallingBasis R a`. -/
noncomputable def basisChangeMatrix (a e : Fin n → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun m k ↦
    (fallingBasis R a).repr ⟨fallingBasisPoly e m, fallingBasisPoly_mem_degreeLT e m⟩ k

variable {R}

/-- Unfolding identity for `basisChangeMatrix`. -/
theorem basisChangeMatrix_def (a e : Fin n → R) :
    basisChangeMatrix R a e = Matrix.of fun m k ↦
      (fallingBasis R a).repr ⟨fallingBasisPoly e m, fallingBasisPoly_mem_degreeLT e m⟩ k :=
  rfl

/-- Evaluation of an entry of `basisChangeMatrix`. -/
theorem basisChangeMatrix_apply (a e : Fin n → R) (m k : Fin (n + 1)) :
    basisChangeMatrix R a e m k =
      (fallingBasis R a).repr ⟨fallingBasisPoly e m, fallingBasisPoly_mem_degreeLT e m⟩ k :=
  rfl

/-- Expansion of `fallingBasisPoly e m` in the `a`-basis with coefficients from row `m` of
`basisChangeMatrix R a e`. -/
theorem fallingBasisPoly_eq_sum_basisChangeMatrix (a e : Fin n → R) (m : Fin (n + 1)) :
    fallingBasisPoly e m =
      ∑ k : Fin (n + 1), C (basisChangeMatrix R a e m k) * fallingBasisPoly a k :=
  fallingBasis_sum_repr a ⟨fallingBasisPoly e m, fallingBasisPoly_mem_degreeLT e m⟩

/-- A tuple `c : Fin (n + 1) → R` equals row `m` of `basisChangeMatrix R a e` if and
only if `fallingBasisPoly e m = ∑ k, C (c k) * fallingBasisPoly a k`. -/
theorem basisChangeMatrix_eq_iff (a e : Fin n → R) (m : Fin (n + 1)) (c : Fin (n + 1) → R) :
    basisChangeMatrix R a e m = c ↔
      fallingBasisPoly e m = ∑ k : Fin (n + 1), C (c k) * fallingBasisPoly a k := by
  have hiff := eq_sum_C_mul_fallingBasisPoly_iff a
    ⟨fallingBasisPoly e m, fallingBasisPoly_mem_degreeLT e m⟩ c
  constructor
  · intro h
    rw [← h]
    exact fallingBasisPoly_eq_sum_basisChangeMatrix a e m
  · intro h
    ext k
    exact hiff.mp h k

/-- The change-of-basis matrix is lower-triangular: entries with `m < k` vanish. -/
theorem basisChangeMatrix_eq_zero_of_lt (a e : Fin n → R) {m k : Fin (n + 1)} (hmk : m < k) :
    basisChangeMatrix R a e m k = 0 := by
  classical
  by_contra hk0
  let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun j ↦ basisChangeMatrix R a e m j ≠ 0)
  have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0⟩
  let j₀ : Fin (n + 1) := S.max' ⟨k, hkS⟩
  have hj₀_ne : basisChangeMatrix R a e m j₀ ≠ 0 :=
    (Finset.mem_filter.mp (S.max'_mem ⟨k, hkS⟩)).2
  have hmj₀ : m.1 < j₀.1 := lt_of_lt_of_le hmk (Finset.le_max' S k hkS)
  have hcoeff := congrArg (fun p : R[X] ↦ p.coeff j₀.1)
    (fallingBasisPoly_eq_sum_basisChangeMatrix a e m)
  rw [coeff_fallingBasisPoly_of_lt e hmj₀, finsetSum_coeff, Finset.sum_eq_single j₀] at hcoeff
  · simp only [coeff_C_mul, coeff_fallingBasisPoly_self, mul_one] at hcoeff
    exact hj₀_ne hcoeff.symm
  · intro j _ hjj₀
    by_cases hmj : basisChangeMatrix R a e m j = 0
    · rw [hmj, C_0, zero_mul, coeff_zero]
    · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmj⟩
      have hj_lt : j.1 < j₀.1 :=
        lt_of_le_of_ne (Finset.le_max' S j hjS) (Fin.val_ne_of_ne hjj₀)
      simp [coeff_C_mul, coeff_fallingBasisPoly_of_lt a hj_lt]
  · intro hj₀_univ
    exact absurd (Finset.mem_univ j₀) hj₀_univ

/-- Main-diagonal entries of `basisChangeMatrix R a e` are `1`. -/
@[simp]
theorem basisChangeMatrix_diag (a e : Fin n → R) (m : Fin (n + 1)) :
    basisChangeMatrix R a e m m = 1 := by
  have hcoeff := congrArg (fun p : R[X] ↦ p.coeff m.1)
    (fallingBasisPoly_eq_sum_basisChangeMatrix a e m)
  rw [coeff_fallingBasisPoly_self, finsetSum_coeff, Finset.sum_eq_single m] at hcoeff
  · simp only [coeff_C_mul, coeff_fallingBasisPoly_self, mul_one] at hcoeff
    exact hcoeff.symm
  · intro k _ hkm
    rcases lt_trichotomy k m with hlt | rfl | hgt
    · simp [coeff_C_mul, coeff_fallingBasisPoly_of_lt a hlt]
    · exact absurd rfl hkm
    · rw [basisChangeMatrix_eq_zero_of_lt a e hgt, C_0, zero_mul, coeff_zero]
  · intro hm_univ
    exact absurd (Finset.mem_univ m) hm_univ

/-- Top-left entry `(0, 0)` of `basisChangeMatrix R a e` is `1` (specializing
`basisChangeMatrix_diag`). -/
theorem basisChangeMatrix_zero_zero (a e : Fin n → R) :
    basisChangeMatrix R a e 0 0 = 1 :=
  basisChangeMatrix_diag a e 0

/-- Entries in row `0` strictly right of the diagonal vanish. -/
theorem basisChangeMatrix_zero_of_pos (a e : Fin n → R) {k : Fin (n + 1)} (hk : 0 < k) :
    basisChangeMatrix R a e 0 k = 0 :=
  basisChangeMatrix_eq_zero_of_lt a e hk

private lemma basisChangeMatrix_succ_eq_sum (a e : Fin n → R) (m : Fin n) :
    fallingBasisPoly e m.succ =
      ∑ j : Fin n,
        C (basisChangeMatrix R a e m.castSucc j.castSucc) * fallingBasisPoly a j.succ +
      ∑ j : Fin n,
        C ((a j - e m) * basisChangeMatrix R a e m.castSucc j.castSucc) *
          fallingBasisPoly a j.castSucc := by
  rw [fallingBasisPoly_succ, fallingBasisPoly_eq_sum_basisChangeMatrix a e m.castSucc,
    Finset.sum_mul, Fin.sum_univ_castSucc]
  have hlast : basisChangeMatrix R a e m.castSucc (Fin.last n) = 0 :=
    basisChangeMatrix_eq_zero_of_lt a e (Fin.castSucc_lt_last m)
  rw [hlast, C_0, zero_mul, zero_mul, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsplit : fallingBasisPoly a j.castSucc * (X - C (e m)) =
      fallingBasisPoly a j.succ + C (a j - e m) * fallingBasisPoly a j.castSucc := by
    rw [fallingBasisPoly_succ]
    simp only [map_sub]
    ring
  rw [mul_assoc, hsplit, mul_add, ← mul_assoc, ← C_mul, mul_comm (basisChangeMatrix R a e _ _) _]

private lemma basisChangeMatrix_succ_row (a e : Fin n → R) (m : Fin n) :
    basisChangeMatrix R a e m.succ =
      Fin.cons ((a ⟨0, m.pos⟩ - e m) * basisChangeMatrix R a e m.castSucc 0)
        (fun k : Fin n ↦ basisChangeMatrix R a e m.castSucc k.castSucc +
          (if hk : k.1 + 1 < n then (a ⟨k.1 + 1, hk⟩ - e m) else 0) *
            basisChangeMatrix R a e m.castSucc k.succ) := by
  let c : Fin (n + 1) → R := Fin.cons ((a ⟨0, m.pos⟩ - e m) * basisChangeMatrix R a e m.castSucc 0)
    (fun k : Fin n ↦ basisChangeMatrix R a e m.castSucc k.castSucc +
      (if hk : k.1 + 1 < n then (a ⟨k.1 + 1, hk⟩ - e m) else 0) *
        basisChangeMatrix R a e m.castSucc k.succ)
  refine (basisChangeMatrix_eq_iff a e m.succ c).mpr ?_
  rw [basisChangeMatrix_succ_eq_sum a e m, Fin.sum_univ_succ]
  have hsplit2 : ∑ j : Fin n,
      C ((a j - e m) * basisChangeMatrix R a e m.castSucc j.castSucc) *
        fallingBasisPoly a j.castSucc =
      C ((a ⟨0, m.pos⟩ - e m) * basisChangeMatrix R a e m.castSucc 0) * fallingBasisPoly a 0 +
      ∑ j : Fin (n - 1),
        C ((a ⟨j.1 + 1, by omega⟩ - e m) *
          basisChangeMatrix R a e m.castSucc ⟨j.1 + 1, by omega⟩) *
          fallingBasisPoly a ⟨j.1 + 1, by omega⟩ := by
    cases n with
    | zero => exact Fin.elim0 m
    | succ n' =>
      rw [Fin.sum_univ_succ]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ ↦ ?_)
      have h1 : j.succ = ⟨j.1 + 1, by omega⟩ := Fin.ext rfl
      have h2 : j.succ.castSucc = ⟨j.1 + 1, by omega⟩ := Fin.ext rfl
      rw [h2, h1]
  have htail : ∑ k : Fin n,
      C (c k.succ) * fallingBasisPoly a k.succ =
      ∑ j : Fin n,
        C (basisChangeMatrix R a e m.castSucc j.castSucc) * fallingBasisPoly a j.succ +
      ∑ j : Fin (n - 1),
        C ((a ⟨j.1 + 1, by omega⟩ - e m) *
          basisChangeMatrix R a e m.castSucc ⟨j.1 + 1, by omega⟩) *
          fallingBasisPoly a ⟨j.1 + 1, by omega⟩ := by
    simp_rw [c, Fin.cons_succ, C_add, add_mul, Finset.sum_add_distrib]
    congr 1
    cases n with
    | zero => exact Fin.elim0 m
    | succ n' =>
      rw [Fin.sum_univ_castSucc]
      have hlast : (if hk : (Fin.last n').1 + 1 < n' + 1 then
          (a ⟨(Fin.last n').1 + 1, hk⟩ - e m) else 0) *
          basisChangeMatrix R a e m.castSucc (Fin.last n').succ = 0 := by
        simp
      rw [hlast, C_0, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlt : j.1 + 1 < n' + 1 := by omega
      have hidx : j.castSucc.succ = ⟨j.1 + 1, by omega⟩ := Fin.ext rfl
      simp only [Fin.val_castSucc, hidx]
      rw [dite_eq_left_of_eq_true (eq_true hlt)]
  rw [hsplit2, htail]
  simp only [c, Fin.cons_zero]
  ring

/-- Column-`0` recurrence for `basisChangeMatrix R a e`. -/
theorem basisChangeMatrix_succ_zero (a e : Fin n → R) (m : Fin n) :
    basisChangeMatrix R a e m.succ 0 =
      (a ⟨0, m.pos⟩ - e m) * basisChangeMatrix R a e m.castSucc 0 := by
  simpa using congrFun (basisChangeMatrix_succ_row a e m) 0

/-- Total triangular recurrence `\eqref{Mae-rec}` for `basisChangeMatrix R a e`. -/
theorem basisChangeMatrix_succ_succ (a e : Fin n → R) (m k : Fin n) :
    basisChangeMatrix R a e m.succ k.succ =
      basisChangeMatrix R a e m.castSucc k.castSucc +
        (if hk : k.1 + 1 < n then (a ⟨k.1 + 1, hk⟩ - e m) else 0) *
          basisChangeMatrix R a e m.castSucc k.succ := by
  simpa using congrFun (basisChangeMatrix_succ_row a e m) k.succ

/-- Interior form of the recurrence `\eqref{Mae-rec}` when `k.1 + 1 < n`. -/
theorem basisChangeMatrix_succ_succ_of_lt (a e : Fin n → R) (m k : Fin n) (hk : k.1 + 1 < n) :
    basisChangeMatrix R a e m.succ k.succ =
      basisChangeMatrix R a e m.castSucc k.castSucc +
        (a ⟨k.1 + 1, hk⟩ - e m) * basisChangeMatrix R a e m.castSucc k.succ := by
  rw [basisChangeMatrix_succ_succ]
  simp [hk]

/-- Boundary recurrence at the rightmost column `Fin.last (n + 1)`. -/
theorem basisChangeMatrix_succ_last (a e : Fin (n + 1) → R) (m : Fin (n + 1)) :
    basisChangeMatrix R a e m.succ (Fin.last (n + 1)) =
      basisChangeMatrix R a e m.castSucc (Fin.last n).castSucc := by
  rw [← Fin.succ_last, basisChangeMatrix_succ_succ]
  simp

/-- Explicit product formula for column `0` of `basisChangeMatrix R a e` when `0 < n`. -/
theorem basisChangeMatrix_col_zero (a e : Fin n → R) (m : Fin (n + 1)) (hn : 0 < n) :
    basisChangeMatrix R a e m 0 =
      ∏ i : Fin m.1, (a ⟨0, hn⟩ - e ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ m.2)⟩) := by
  refine Fin.induction ?_ ?_ m
  · rw [basisChangeMatrix_zero_zero,
      Finset.univ_eq_empty_iff.mpr ⟨fun i ↦ Nat.not_lt_zero i.1 i.2⟩, Finset.prod_empty]
  · intro i ih
    rw [basisChangeMatrix_succ_zero, ih]
    simp only [Fin.val_succ, Fin.val_castSucc]
    rw [Fin.prod_univ_castSucc, mul_comm]
    rfl

/-- Explicit product formula for column `0` of `basisChangeMatrix R a e` when `0 < m.1`. -/
theorem basisChangeMatrix_col_zero_of_pos (a e : Fin n → R) {m : Fin (n + 1)} (hm : 0 < m.1) :
    basisChangeMatrix R a e m 0 =
      ∏ i : Fin m.1,
        (a ⟨0, lt_of_lt_of_le hm (Nat.le_of_lt_succ m.2)⟩ -
          e ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ m.2)⟩) :=
  basisChangeMatrix_col_zero a e m (lt_of_lt_of_le hm (Nat.le_of_lt_succ m.2))

end BasisChangeMatrix

end Papers.arxiv_2208_12375
