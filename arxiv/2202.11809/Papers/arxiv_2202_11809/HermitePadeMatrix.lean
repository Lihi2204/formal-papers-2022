module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey P. Suetin, "On Some Algebraic
   Properties of Hermite--Pad\'e Polynomials", arXiv:2202.11809 (v1),
   https://arxiv.org/abs/2202.11809. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2202_11809.SeriesAtInfinity

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Type I / Type II Hermite--Padé Polynomials and Matrix Inversion (`m ≥ 1`)

Formalizes the general `m ≥ 1` theory of algebraic relations between Type I and Type II
Hermite--Padé polynomials at $z = \infty$: existence and normalization at $z = 0$ of the Type I
row family `Q^{(k)}_j` (`IsSuetinTypeIRow`) and Type II column family `P^{(s)}_j`
(`IsSuetinTypeIICol`), the exact degree `m * n` of `P^{(s)}_s` under shifted Type I normality,
the polynomial matrices `M₁(z), M₂(z) ∈ GL(m + 1, K[z])`, the matrix inversion identity
`M₁(z) M₂(z) = 1` and `det M₁ = det M₂ = 1`, the general-position existential packaging, and
the `m = 1` identification with the two-function Padé inverse matrix.

## Main declarations

* `Papers.«arxiv-2202.11809».IsSuetinTypeIRow`, `Papers.«arxiv-2202.11809».suetinTypeIRow`:
  Type I Hermite--Padé row condition, existence, nonvanishing at `0` under uniform Type I
  normality, and normalized choice `Q^{(k)}_k(0) = 1`.
* `Papers.«arxiv-2202.11809».IsSuetinTypeIICol`, `Papers.«arxiv-2202.11809».suetinTypeIICol`:
  Type II Hermite--Padé column condition, existence, nonvanishing at `0`, exact degree `m * n`
  under shifted Type I normality, and normalized choice `P^{(s)}_s(0) = 1`.
* `Papers.«arxiv-2202.11809».suetinMatrix1`, `Papers.«arxiv-2202.11809».suetinMatrix2`,
  `Papers.«arxiv-2202.11809».suetinMatrix1GL`, `Papers.«arxiv-2202.11809».suetinMatrix2GL`:
  polynomial matrices `M₁(z)` and `M₂(z)` and their `GL(m + 1, K[z])` lifts.
* `Papers.«arxiv-2202.11809».suetinMatrix1_mul_suetinMatrix2_eq_one`,
  `Papers.«arxiv-2202.11809».suetinMatrix2_mul_suetinMatrix1_eq_one`,
  `Papers.«arxiv-2202.11809».suetinMatrix1_det_eq_one`,
  `Papers.«arxiv-2202.11809».suetinMatrix2_det_eq_one`,
  `Papers.«arxiv-2202.11809».suetin_theorem1_of_isGeneralPosition`,
  `Papers.«arxiv-2202.11809».suetin_m1_typeII_from_pade`: matrix inversion, unit determinants,
  general-position existential packaging, and the `m = 1` Padé specialization.

## Source correspondence

`main.tex` (`arXiv:2202.11809v1`):
* Section 3, Type I construction (`main.tex:304-316`): multi-index `n_k`, relation `(5)`,
  nonvanishing `Q^{(k)}_k(0) ≠ 0`, and normalization `Q^{(k)}_k(0) = 1`.
* Section 3, Type II construction (`main.tex:318-325`): multi-index `d_s`, relation `(6)`,
  nonvanishing `P^{(s)}_s(0) ≠ 0`, exact degree `m * n`, and normalization `P^{(s)}_s(0) = 1`.
* Theorem 1 (`\label{the1}`, `main.tex:328-369`): matrices `M₁(z), M₂(z)`, relation `(7)`,
  evaluation at `z = 0`, `M₁(z) M₂(z) = I_{m+1}`, and `M₁, M₂ ∈ GL(m + 1, K[z])`.
* Section 2 comparison (`main.tex:285-302`): `m = 1` recovery of `M⁻¹(z)` from `(1)` and `(3)`.
-/

public section

namespace Papers.arxiv_2202_11809

open scoped PowerSeries Polynomial Matrix

/-! ### Private algebraic helpers -/

section Helpers

private lemma mem_degreeLT_iff_natDegree_le {R : Type*} [Semiring R] {d : ℕ} (hd : 1 ≤ d)
    {p : R[X]} : p ∈ Polynomial.degreeLT R d ↔ p.natDegree ≤ d - 1 := by
  rw [Polynomial.mem_degreeLT]
  by_cases hp : p = 0
  · subst hp
    simp
  · rw [← Polynomial.natDegree_lt_iff_degree_lt hp]
    omega

private lemma natDegree_X_mul_le {R : Type*} [Semiring R] {p : R[X]} {n : ℕ} (hn : 1 ≤ n)
    (hp : p.natDegree ≤ n - 1) : (Polynomial.X * p).natDegree ≤ n := by
  refine Polynomial.natDegree_mul_le.trans ?_
  have hX : (Polynomial.X : R[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le
  omega

private lemma natDegree_le_of_eq_X_mul {R : Type*} [Semiring R] [Nontrivial R] {p q : R[X]}
    {N : ℕ} (hN : 1 ≤ N) (hp : p.natDegree ≤ N) (hq : p = Polynomial.X * q) :
    q.natDegree ≤ N - 1 := by
  by_cases hq0 : q = 0
  · simp [hq0]
  · have hdeg := Polynomial.natDegree_X_mul hq0
    rw [← hq] at hdeg
    omega

private lemma natDegree_reflect_le_of_le {R : Type*} [Semiring R] {p : R[X]} {N : ℕ}
    (hp : p.natDegree ≤ N) : (p.reflect N).natDegree ≤ N :=
  Polynomial.natDegree_reflect_le.trans (max_le le_rfl hp)

private lemma single_zInfty_mul_single_neg {R : Type*} [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    zInfty R * HahnSeries.single (-((n - 1 : ℕ) : ℤ)) (1 : R) =
      HahnSeries.single (-(n : ℤ)) 1 := by
  rw [zInfty_def, HahnSeries.single_mul_single, one_mul]
  exact congrArg (fun k : ℤ ↦ HahnSeries.single k (1 : R))
    (by rw [Int.ofNat_sub hn]; push_cast; ring)

private lemma single_pos_mul_zInfty {R : Type*} [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    HahnSeries.single (n : ℤ) (1 : R) * zInfty R =
      HahnSeries.single ((n - 1 : ℕ) : ℤ) 1 := by
  rw [zInfty_def, HahnSeries.single_mul_single, one_mul, Int.ofNat_sub hn]
  exact congrArg (fun k : ℤ ↦ HahnSeries.single k (1 : R)) (by push_cast; ring)

private lemma polyAtInfty_eq_zero_of_isBigOInfty_one {R : Type*} [CommRing R] {P : R[X]}
    (h : IsBigOInfty (polyAtInfty R P) 1) : P = 0 := by
  have h0 : IsBigOInfty (polyAtInfty R P) 0 := isBigOInfty_mono (by omega) h
  have hC : P = Polynomial.C (P.eval 0) := eq_C_of_polyAtInfty_isBigOInfty_zero h0
  have hc0 : (polyAtInfty R P).coeff 0 = 0 := (isBigOInfty_iff _ _).mp h 0 (by omega)
  rw [coeff_polyAtInfty, ite_eq_left_iff.mpr (by omega)] at hc0
  have hev : P.eval 0 = 0 := by simpa [Polynomial.coeff_zero_eq_eval_zero] using hc0
  rw [hC, hev, Polynomial.C_0]

private lemma exists_X_mul_of_eval_zero {R : Type*} [CommRing R] {P : R[X]}
    (h : P.eval 0 = 0) : ∃ Q : R[X], P = Polynomial.X * Q := by
  have hdvd : Polynomial.X ∣ P := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    exact h
  exact hdvd

private noncomputable def truncSeries {R : Type*} [CommRing R] (G : R⟦X⟧) (b : ℕ) : R[X] :=
  ∑ t ∈ Finset.range b, Polynomial.monomial t (G.coeff t)

private lemma truncSeries_mem_degreeLT {R : Type*} [CommRing R] (G : R⟦X⟧) (b : ℕ) :
    truncSeries G b ∈ Polynomial.degreeLT R b := by
  refine (Polynomial.degreeLT R b).sum_mem fun t ht ↦ ?_
  rw [Finset.mem_range] at ht
  exact Polynomial.monomial_coe_mem_degreeLT ⟨t, ht⟩ (G.coeff t)

private lemma coeff_truncSeries {R : Type*} [CommRing R] (G : R⟦X⟧) (b t : ℕ) :
    (truncSeries G b).coeff t = if t < b then G.coeff t else 0 := by
  rw [truncSeries, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases ht : t < b
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h), Finset.sum_eq_single t]
    · simp
    · intro k _ hk
      simp [hk]
    · intro hmem
      exact absurd (Finset.mem_range.mpr ht) hmem
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]
    exact Finset.sum_eq_zero fun k hk ↦ by
      have hk' := Finset.mem_range.mp hk
      simp [show k ≠ t by omega]

private lemma powerSeries_mul_coeff_lt_eq_zero {R : Type*} [CommRing R] {M : ℕ}
    {G H : R⟦X⟧} (hG : ∀ t < M, G.coeff t = 0) : ∀ t < M, (G * H).coeff t = 0 := by
  have h1 : IsBigOInfty (G : LaurentSeries R) M := (isBigOInfty_powerSeries_iff G M).mpr hG
  have h2 : IsBigOInfty (H : LaurentSeries R) 0 := isBigOInfty_powerSeries H
  have h3 : IsBigOInfty ((G * H : R⟦X⟧) : LaurentSeries R) M := by
    simpa [map_mul, add_zero] using isBigOInfty_mul h1 h2
  exact (isBigOInfty_powerSeries_iff (G * H) M).mp h3

private lemma coe_powerSeries_smul_poly {R : Type*} [CommRing R] (c : R) (p : R[X]) :
    ((c • p : R[X]) : R⟦X⟧) = c • (p : R⟦X⟧) := by
  rw [Polynomial.smul_eq_C_mul, Polynomial.coe_mul, Polynomial.coe_C, PowerSeries.smul_eq_C_mul]

private lemma isUnit_powerSeries_of_coeff_zero_ne_zero {K : Type*} [Field K] {f : K⟦X⟧}
    (hf : f.coeff 0 ≠ 0) : f * f⁻¹ = 1 ∧ f⁻¹ * f = 1 := by
  have hf' : PowerSeries.constantCoeff f ≠ 0 := by
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff]
  exact ⟨PowerSeries.mul_inv_cancel f hf', PowerSeries.inv_mul_cancel f hf'⟩

private lemma poly_eq_C_of_mul_eq_one {K : Type*} [Field K] {p q : K[X]} (hpq : p * q = 1) :
    p = Polynomial.C (p.eval 0) := by
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hpq
  have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hpq
  have hdeg := Polynomial.natDegree_mul hp0 hq0
  rw [hpq, Polynomial.natDegree_one] at hdeg
  have hp_deg : p.natDegree = 0 := by omega
  conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hp_deg, Polynomial.coeff_zero_eq_eval_zero]

end Helpers

/-! ### 1. Type I Hermite--Padé polynomials -/

section TypeI

/-- Type I Hermite--Padé row condition for index `k : Fin (m + 1)` and degree parameter `n`:
`deg Q_j ≤ n - 1` for `j ≠ k`, `deg Q_k ≤ n`, and
`Q_k f_k + ∑_{j ≠ k} z Q_j f_j = O(z^{-mn})` at `z = ∞`. -/
def IsSuetinTypeIRow {K : Type*} [CommRing K] {m : ℕ} (f : Fin (m + 1) → K⟦X⟧) (n : ℕ)
    (k : Fin (m + 1)) (Q : Fin (m + 1) → K[X]) : Prop :=
  (∀ j, j ≠ k → (Q j).natDegree ≤ n - 1) ∧
    (Q k).natDegree ≤ n ∧
    IsBigOInfty
      (∑ j : Fin (m + 1),
        (if j = k then polyAtInfty K (Q j) else zInfty K * polyAtInfty K (Q j)) *
          (f j : LaurentSeries K))
      (m * n)

theorem isSuetinTypeIRow_def {K : Type*} [CommRing K] {m : ℕ} (f : Fin (m + 1) → K⟦X⟧)
    (n : ℕ) (k : Fin (m + 1)) (Q : Fin (m + 1) → K[X]) :
    IsSuetinTypeIRow f n k Q =
      ((∀ j, j ≠ k → (Q j).natDegree ≤ n - 1) ∧
        (Q k).natDegree ≤ n ∧
        IsBigOInfty
          (∑ j : Fin (m + 1),
            (if j = k then polyAtInfty K (Q j) else zInfty K * polyAtInfty K (Q j)) *
              (f j : LaurentSeries K))
          (m * n)) := by rfl

@[simp, grind =]
theorem isSuetinTypeIRow_iff {K : Type*} [CommRing K] {m : ℕ} (f : Fin (m + 1) → K⟦X⟧)
    (n : ℕ) (k : Fin (m + 1)) (Q : Fin (m + 1) → K[X]) :
    IsSuetinTypeIRow f n k Q ↔
      (∀ j, j ≠ k → (Q j).natDegree ≤ n - 1) ∧
        (Q k).natDegree ≤ n ∧
        IsBigOInfty
          (∑ j : Fin (m + 1),
            (if j = k then polyAtInfty K (Q j) else zInfty K * polyAtInfty K (Q j)) *
              (f j : LaurentSeries K))
          (m * n) := by
  exact Iff.rfl

/-- Scaling a Type I Hermite--Padé row tuple by a scalar `c : K` preserves `IsSuetinTypeIRow`. -/
theorem isSuetinTypeIRow_smul {K : Type*} [CommRing K] {m n : ℕ} {f : Fin (m + 1) → K⟦X⟧}
    {k : Fin (m + 1)} {Q : Fin (m + 1) → K[X]} (c : K) (hQ : IsSuetinTypeIRow f n k Q) :
    IsSuetinTypeIRow f n k (fun j ↦ c • Q j) := by
  rcases (isSuetinTypeIRow_iff f n k Q).mp hQ with ⟨hdeg_off, hdeg_self, hbig⟩
  refine (isSuetinTypeIRow_iff f n k _).mpr ⟨?_, ?_, ?_⟩
  · intro j hj
    exact (Polynomial.natDegree_smul_le c (Q j)).trans (hdeg_off j hj)
  · exact (Polynomial.natDegree_smul_le c (Q k)).trans hdeg_self
  · have hsum :
        (∑ j : Fin (m + 1),
          (if j = k then polyAtInfty K (c • Q j) else zInfty K * polyAtInfty K (c • Q j)) *
            (f j : LaurentSeries K)) =
          HahnSeries.C c *
            ∑ j : Fin (m + 1),
              (if j = k then polyAtInfty K (Q j) else zInfty K * polyAtInfty K (Q j)) *
                (f j : LaurentSeries K) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = k
      · simp only [hj, ↓reduceIte, polyAtInfty_smul]
        ring
      · simp only [hj, ↓reduceIte, polyAtInfty_smul]
        ring
    rw [hsum]
    have hC : IsBigOInfty (HahnSeries.C c : LaurentSeries K) 0 := by
      simpa [polyAtInfty_C] using isBigOInfty_polyAtInfty (R := K) (P := Polynomial.C c) (N := 0)
        (by simp)
    simpa [zero_add] using isBigOInfty_mul hC hbig

/-- Existence of a nonzero Type I Hermite--Padé row tuple `Q` satisfying `IsSuetinTypeIRow f n k Q`
for any `1 ≤ n` and any formal power-series tuple `f`. -/
theorem exists_suetinTypeIRow_ne_zero {K : Type*} [Field K] {m n : ℕ} (hn : 1 ≤ n)
    (f : Fin (m + 1) → K⟦X⟧) (k : Fin (m + 1)) :
    ∃ Q : Fin (m + 1) → K[X], Q ≠ 0 ∧ IsSuetinTypeIRow f n k Q := by
  let V := (j : Fin (m + 1)) → Polynomial.degreeLT K (if j = k then n + 1 else n)
  let W := Fin ((m + 1) * n) → K
  let T : V →ₗ[K] W :=
    { toFun := fun A t ↦ (∑ j : Fin (m + 1), ((A j : K[X]) : K⟦X⟧) * f j).coeff t.1
      map_add' := fun A B ↦ by
        funext t
        have hsum :
            (∑ j : Fin (m + 1), (((A + B) j : K[X]) : K⟦X⟧) * f j) =
              (∑ j : Fin (m + 1), ((A j : K[X]) : K⟦X⟧) * f j) +
                ∑ j : Fin (m + 1), ((B j : K[X]) : K⟦X⟧) * f j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change (((A j : K[X]) + (B j : K[X]) : K[X]) : K⟦X⟧) * f j = _
          rw [Polynomial.coe_add, add_mul]
        rw [hsum, map_add]
        rfl
      map_smul' := fun c A ↦ by
        funext t
        have hsum :
            (∑ j : Fin (m + 1), (((c • A) j : K[X]) : K⟦X⟧) * f j) =
              c • ∑ j : Fin (m + 1), ((A j : K[X]) : K⟦X⟧) * f j := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change ((c • (A j : K[X]) : K[X]) : K⟦X⟧) * f j = c • (((A j : K[X]) : K⟦X⟧) * f j)
          rw [coe_powerSeries_smul_poly, smul_mul_assoc]
        dsimp only [RingHom.id_apply, Pi.smul_apply]
        rw [hsum, PowerSeries.coeff_smul, smul_eq_mul]
        rfl }
  have hfin_deg : ∀ d : ℕ, Module.finrank K (Polynomial.degreeLT K d) = d := fun d ↦ by
    rw [(Polynomial.degreeLTEquiv K d).finrank_eq, Module.finrank_fin_fun]
  have hfinV : Module.finrank K V = (m + 1) * n + 1 := by
    rw [Module.finrank_pi_fintype]
    simp_rw [hfin_deg]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hrest :
        (∑ j ∈ Finset.univ.erase k, (if j = k then n + 1 else n)) = m * n := by
      have hconst :
          (∑ j ∈ Finset.univ.erase k, (if j = k then n + 1 else n)) =
            ∑ _j ∈ Finset.univ.erase k, n :=
        Finset.sum_congr rfl fun j hj ↦
          ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.ne_of_mem_erase hj))
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      simp
    rw [hrest]
    ring
  have hfinW : Module.finrank K W = (m + 1) * n := Module.finrank_fin_fun K
  have hdim : Module.finrank K W < Module.finrank K V := by omega
  obtain ⟨A, hA0, hTA⟩ := exists_ne_zero_ker_of_finrank_lt T hdim
  let Q : Fin (m + 1) → K[X] := fun j ↦
    if j = k then (A j : K[X]).reflect n else (A j : K[X]).reflect (n - 1)
  have hAdeg_self : (A k : K[X]).natDegree ≤ n := by
    have hmem : (A k : K[X]) ∈ Polynomial.degreeLT K (n + 1) := by
      simpa using (A k).property
    exact (mem_degreeLT_iff_natDegree_le (by omega)).mp hmem
  have hAdeg_off : ∀ j, j ≠ k → (A j : K[X]).natDegree ≤ n - 1 := fun j hj ↦ by
    have hmem : (A j : K[X]) ∈ Polynomial.degreeLT K n := by
      simpa [hj] using (A j).property
    exact (mem_degreeLT_iff_natDegree_le hn).mp hmem
  refine ⟨Q, ?_, (isSuetinTypeIRow_iff f n k Q).mpr ⟨?_, ?_, ?_⟩⟩
  · intro hQ0
    apply hA0
    funext j
    apply Subtype.ext
    have hQj : Q j = 0 := congrFun hQ0 j
    by_cases hj : j = k
    · subst hj
      simp only [Q, ↓reduceIte, Polynomial.reflect_eq_zero_iff] at hQj
      exact hQj
    · simp only [Q, hj, ↓reduceIte, Polynomial.reflect_eq_zero_iff] at hQj
      exact hQj
  · intro j hj
    simp only [Q, hj, ↓reduceIte]
    exact natDegree_reflect_le_of_le (hAdeg_off j hj)
  · simp only [Q, ↓reduceIte]
    exact natDegree_reflect_le_of_le hAdeg_self
  · let S : K⟦X⟧ := ∑ j : Fin (m + 1), ((A j : K[X]) : K⟦X⟧) * f j
    have hS_coeff : ∀ t < (m + 1) * n, S.coeff t = 0 := fun t ht ↦
      congrFun hTA ⟨t, ht⟩
    have hS_bigO : IsBigOInfty (S : LaurentSeries K) ((m + 1) * n) :=
      (isBigOInfty_powerSeries_iff S ((m + 1) * n)).mpr hS_coeff
    have hsum_eq :
        (∑ j : Fin (m + 1),
          (if j = k then polyAtInfty K (Q j) else zInfty K * polyAtInfty K (Q j)) *
            (f j : LaurentSeries K)) =
          HahnSeries.single (-(n : ℤ)) 1 * (S : LaurentSeries K) := by
      have hS_laurent :
          (S : LaurentSeries K) =
            ∑ j : Fin (m + 1),
              (((A j : K[X]) : K⟦X⟧) : LaurentSeries K) * (f j : LaurentSeries K) := by
        simp [S, map_sum, map_mul]
      rw [hS_laurent, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = k
      · subst hj
        simp only [Q, ↓reduceIte]
        rw [polyAtInfty_reflect_eq_single_mul hAdeg_self, mul_assoc]
      · simp only [Q, hj, ↓reduceIte]
        rw [polyAtInfty_reflect_eq_single_mul (hAdeg_off j hj), ← mul_assoc,
          single_zInfty_mul_single_neg hn, mul_assoc]
    rw [hsum_eq]
    exact isBigOInfty_mono (le_of_eq (by ring))
      (isBigOInfty_single_mul (1 : K) (-(n : ℤ)) hS_bigO)

/-- Under uniform Type I normality `IsTypeINormal f (fun _ ↦ n)`, every nonzero Type I row
tuple `Q` satisfies `(Q k).eval 0 ≠ 0`. -/
theorem eval_zero_self_ne_zero_of_isSuetinTypeIRow {K : Type*} [CommRing K] {m n : ℕ}
    (hn : 1 ≤ n) {f : Fin (m + 1) → K⟦X⟧} (hN : IsTypeINormal f (fun _ ↦ n))
    {k : Fin (m + 1)} {Q : Fin (m + 1) → K[X]} (hQ0 : Q ≠ 0)
    (hQ : IsSuetinTypeIRow f n k Q) : (Q k).eval 0 ≠ 0 := by
  rcases subsingleton_or_nontrivial K with hsub | _
  · exfalso
    apply hQ0
    funext j
    exact Subsingleton.elim _ _
  intro heval
  rcases (isSuetinTypeIRow_iff f n k Q).mp hQ with ⟨hdeg_off, hdeg_self, hbig⟩
  obtain ⟨Qtilde, hQtilde⟩ := exists_X_mul_of_eval_zero heval
  have hQtilde_deg : Qtilde.natDegree ≤ n - 1 :=
    natDegree_le_of_eq_X_mul hn hdeg_self hQtilde
  let Q' : Fin (m + 1) → K[X] := fun j ↦ if j = k then Qtilde else Q j
  have hQ'_deg : ∀ j, (Q' j).natDegree ≤ n - 1 := fun j ↦ by
    by_cases hj : j = k
    · simpa [Q', hj] using hQtilde_deg
    · simpa [Q', hj] using hdeg_off j hj
  let A : Fin (m + 1) → K[X] := fun j ↦ (Q' j).reflect (n - 1)
  have hA_deg : ∀ j, A j ∈ Polynomial.degreeLT K n := fun j ↦
    (mem_degreeLT_iff_natDegree_le hn).mpr (natDegree_reflect_le_of_le (hQ'_deg j))
  let S : K⟦X⟧ := ∑ j : Fin (m + 1), ((A j : K[X]) : K⟦X⟧) * f j
  have hsum_eq :
      (S : LaurentSeries K) =
        HahnSeries.single (n : ℤ) 1 *
          ∑ j : Fin (m + 1),
            (if j = k then polyAtInfty K (Q j) else zInfty K * polyAtInfty K (Q j)) *
              (f j : LaurentSeries K) := by
    have hS_laurent :
        (S : LaurentSeries K) =
          ∑ j : Fin (m + 1),
            (((A j : K[X]) : K⟦X⟧) : LaurentSeries K) * (f j : LaurentSeries K) := by
      simp [S, map_sum, map_mul]
    rw [hS_laurent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hAj : (((A j : K[X]) : K⟦X⟧) : LaurentSeries K) =
        HahnSeries.single (n : ℤ) 1 * (zInfty K * polyAtInfty K (Q' j)) := by
      rw [← mul_assoc, single_pos_mul_zInfty hn,
        single_mul_polyAtInfty_eq_reflect (hQ'_deg j)]
    rw [hAj, mul_assoc]
    congr 1
    by_cases hj : j = k
    · subst hj
      simp only [Q', ↓reduceIte, hQtilde, map_mul, polyAtInfty_X]
    · simp [Q', hj]
  have hS_bigO : IsBigOInfty (S : LaurentSeries K) ((m + 1) * n) := by
    have hmul := isBigOInfty_single_mul (1 : K) (n : ℤ) hbig
    rw [← hsum_eq] at hmul
    exact isBigOInfty_mono (le_of_eq (by ring)) hmul
  have hS_coeff : ∀ t < ∑ j : Fin (m + 1), n, S.coeff t = 0 := by
    have hsum_n : (∑ _j : Fin (m + 1), n) = (m + 1) * n := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hsum_n]
    exact (isBigOInfty_powerSeries_iff S ((m + 1) * n)).mp hS_bigO
  have hA0 : ∀ j, A j = 0 := (isTypeINormal_iff f (fun _ ↦ n)).mp hN A hA_deg hS_coeff
  apply hQ0
  funext j
  have hQ'j : Q' j = 0 := Polynomial.reflect_eq_zero_iff.mp (hA0 j)
  by_cases hj : j = k
  · subst hj
    have hQt0 : Qtilde = 0 := by simpa [Q'] using hQ'j
    simp [hQtilde, hQt0]
  · simpa [Q', hj] using hQ'j

/-- Existence of a normalized Type I Hermite--Padé row tuple `Q` with `Q_k(0) = 1`. -/
theorem exists_suetinTypeIRow_normalized {K : Type*} [Field K] {m n : ℕ} (hn : 1 ≤ n)
    {f : Fin (m + 1) → K⟦X⟧} (hN : IsTypeINormal f (fun _ ↦ n)) (k : Fin (m + 1)) :
    ∃ Q : Fin (m + 1) → K[X], IsSuetinTypeIRow f n k Q ∧ (Q k).eval 0 = 1 := by
  obtain ⟨Q₀, hQ₀0, hQ₀⟩ := exists_suetinTypeIRow_ne_zero hn f k
  have hev : (Q₀ k).eval 0 ≠ 0 := eval_zero_self_ne_zero_of_isSuetinTypeIRow hn hN hQ₀0 hQ₀
  refine ⟨fun j ↦ ((Q₀ k).eval 0)⁻¹ • Q₀ j, isSuetinTypeIRow_smul _ hQ₀, ?_⟩
  simp [Polynomial.eval_smul, smul_eq_mul, inv_mul_cancel₀ hev]

/-- Canonical normalized Type I Hermite--Padé row family `(Q^{(k)}_0, ..., Q^{(k)}_m)` for
index `k : Fin (m + 1)`, satisfying `IsSuetinTypeIRow f n k` and `Q^{(k)}_k(0) = 1`. -/
noncomputable def suetinTypeIRow {K : Type*} [Field K] {m : ℕ} (f : Fin (m + 1) → K⟦X⟧)
    (n : ℕ) (hn : 1 ≤ n) (hN : IsTypeINormal f (fun _ ↦ n)) (k : Fin (m + 1)) :
    Fin (m + 1) → K[X] :=
  (exists_suetinTypeIRow_normalized hn hN k).choose

/-- Specification theorem for `suetinTypeIRow`: satisfies `IsSuetinTypeIRow` and normalization
at `0`. -/
theorem suetinTypeIRow_spec {K : Type*} [Field K] {m : ℕ} (f : Fin (m + 1) → K⟦X⟧)
    (n : ℕ) (hn : 1 ≤ n) (hN : IsTypeINormal f (fun _ ↦ n)) (k : Fin (m + 1)) :
    IsSuetinTypeIRow f n k (suetinTypeIRow f n hn hN k) ∧
      (suetinTypeIRow f n hn hN k k).eval 0 = 1 :=
  (exists_suetinTypeIRow_normalized hn hN k).choose_spec

/-- The canonical row `suetinTypeIRow f n hn hN k` satisfies `IsSuetinTypeIRow f n k`. -/
theorem isSuetinTypeIRow_suetinTypeIRow {K : Type*} [Field K] {m : ℕ} (f : Fin (m + 1) → K⟦X⟧)
    (n : ℕ) (hn : 1 ≤ n) (hN : IsTypeINormal f (fun _ ↦ n)) (k : Fin (m + 1)) :
    IsSuetinTypeIRow f n k (suetinTypeIRow f n hn hN k) :=
  (suetinTypeIRow_spec f n hn hN k).1

/-- Normalization at zero for `suetinTypeIRow`: `(suetinTypeIRow f n hn hN k k).eval 0 = 1`. -/
theorem eval_zero_suetinTypeIRow {K : Type*} [Field K] {m : ℕ} (f : Fin (m + 1) → K⟦X⟧)
    (n : ℕ) (hn : 1 ≤ n) (hN : IsTypeINormal f (fun _ ↦ n)) (k : Fin (m + 1)) :
    (suetinTypeIRow f n hn hN k k).eval 0 = 1 :=
  (suetinTypeIRow_spec f n hn hN k).2

end TypeI

/-! ### 2. Type II Hermite--Padé polynomials -/

section TypeII

/-- Type II Hermite--Padé column condition for index `s : Fin (m + 1)` and parameter `n`:
`deg P_j ≤ m * n - 1` for `j ≠ s`, `deg P_s ≤ m * n`, and
`z f_s P_j - f_j P_s = O(z^{-n})` at `z = ∞` for every `j ≠ s`. -/
def IsSuetinTypeIICol {K : Type*} [CommRing K] {m : ℕ} (f : Fin (m + 1) → K⟦X⟧) (n : ℕ)
    (s : Fin (m + 1)) (P : Fin (m + 1) → K[X]) : Prop :=
  (∀ j, j ≠ s → (P j).natDegree ≤ m * n - 1) ∧
    (P s).natDegree ≤ m * n ∧
    ∀ j, j ≠ s →
      IsBigOInfty
        (zInfty K * (f s : LaurentSeries K) * polyAtInfty K (P j) -
          (f j : LaurentSeries K) * polyAtInfty K (P s))
        n

theorem isSuetinTypeIICol_def {K : Type*} [CommRing K] {m : ℕ} (f : Fin (m + 1) → K⟦X⟧)
    (n : ℕ) (s : Fin (m + 1)) (P : Fin (m + 1) → K[X]) :
    IsSuetinTypeIICol f n s P =
      ((∀ j, j ≠ s → (P j).natDegree ≤ m * n - 1) ∧
        (P s).natDegree ≤ m * n ∧
        ∀ j, j ≠ s →
          IsBigOInfty
            (zInfty K * (f s : LaurentSeries K) * polyAtInfty K (P j) -
              (f j : LaurentSeries K) * polyAtInfty K (P s))
            n) := by rfl

@[simp, grind =]
theorem isSuetinTypeIICol_iff {K : Type*} [CommRing K] {m : ℕ} (f : Fin (m + 1) → K⟦X⟧)
    (n : ℕ) (s : Fin (m + 1)) (P : Fin (m + 1) → K[X]) :
    IsSuetinTypeIICol f n s P ↔
      (∀ j, j ≠ s → (P j).natDegree ≤ m * n - 1) ∧
        (P s).natDegree ≤ m * n ∧
        ∀ j, j ≠ s →
          IsBigOInfty
            (zInfty K * (f s : LaurentSeries K) * polyAtInfty K (P j) -
              (f j : LaurentSeries K) * polyAtInfty K (P s))
            n := by
  exact Iff.rfl

/-- Scaling a Type II Hermite--Padé column tuple by `c : K` preserves `IsSuetinTypeIICol`. -/
theorem isSuetinTypeIICol_smul {K : Type*} [CommRing K] {m n : ℕ} {f : Fin (m + 1) → K⟦X⟧}
    {s : Fin (m + 1)} {P : Fin (m + 1) → K[X]} (c : K) (hP : IsSuetinTypeIICol f n s P) :
    IsSuetinTypeIICol f n s (fun j ↦ c • P j) := by
  rcases (isSuetinTypeIICol_iff f n s P).mp hP with ⟨hdeg_off, hdeg_self, hbig⟩
  refine (isSuetinTypeIICol_iff f n s _).mpr ⟨?_, ?_, ?_⟩
  · intro j hj
    exact (Polynomial.natDegree_smul_le c (P j)).trans (hdeg_off j hj)
  · exact (Polynomial.natDegree_smul_le c (P s)).trans hdeg_self
  · intro j hj
    have hdiff :
        zInfty K * (f s : LaurentSeries K) * polyAtInfty K (c • P j) -
            (f j : LaurentSeries K) * polyAtInfty K (c • P s) =
          HahnSeries.C c *
            (zInfty K * (f s : LaurentSeries K) * polyAtInfty K (P j) -
              (f j : LaurentSeries K) * polyAtInfty K (P s)) := by
      simp only [polyAtInfty_smul]
      ring
    rw [hdiff]
    have hC : IsBigOInfty (HahnSeries.C c : LaurentSeries K) 0 := by
      simpa [polyAtInfty_C] using isBigOInfty_polyAtInfty (R := K) (P := Polynomial.C c) (N := 0)
        (by simp)
    simpa [zero_add] using isBigOInfty_mul hC (hbig j hj)

/-- Existence of a nonzero Type II Hermite--Padé column tuple `P` satisfying
`IsSuetinTypeIICol f n s P` whenever `1 ≤ m`, `1 ≤ n`, and `(f s).coeff 0 ≠ 0`. -/
theorem exists_suetinTypeIICol_ne_zero {K : Type*} [Field K] {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {f : Fin (m + 1) → K⟦X⟧} (s : Fin (m + 1)) (hfs : (f s).coeff 0 ≠ 0) :
    ∃ P : Fin (m + 1) → K[X], P ≠ 0 ∧ IsSuetinTypeIICol f n s P := by
  have hmn : 1 ≤ m * n := Nat.mul_pos hm hn
  let g : Fin (m + 1) → K⟦X⟧ := fun j ↦ f j * (f s)⁻¹
  let V := Polynomial.degreeLT K (m * n + 1)
  let ι := {j : Fin (m + 1) // j ≠ s} × Fin n
  let W := ι → K
  let T : V →ₗ[K] W :=
    { toFun := fun R x ↦ (((R : K[X]) : K⟦X⟧) * g x.1.1).coeff (m * n + x.2.1)
      map_add' := fun R₁ R₂ ↦ by
        funext x
        change ((((R₁ : K[X]) + (R₂ : K[X]) : K[X]) : K⟦X⟧) * g x.1.1).coeff (m * n + x.2.1) = _
        rw [Polynomial.coe_add, add_mul, map_add]
        rfl
      map_smul' := fun c R ↦ by
        funext x
        have hsm : ((c • (R : K[X]) : K[X]) : K⟦X⟧) * g x.1.1 =
            c • (((R : K[X]) : K⟦X⟧) * g x.1.1) := by
          rw [coe_powerSeries_smul_poly, smul_mul_assoc]
        dsimp only [RingHom.id_apply, Pi.smul_apply]
        change (((c • (R : K[X]) : K[X]) : K⟦X⟧) * g x.1.1).coeff (m * n + x.2.1) =
          c * (((R : K[X]) : K⟦X⟧) * g x.1.1).coeff (m * n + x.2.1)
        rw [hsm, PowerSeries.coeff_smul, smul_eq_mul] }
  have hcard_ne : Fintype.card {j : Fin (m + 1) // j ≠ s} = m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have hcard_eq : Fintype.card {j : Fin (m + 1) // j = s} = 1 := Fintype.card_unique
    omega
  have hcard_W : Fintype.card ι = m * n := by
    rw [Fintype.card_prod, hcard_ne, Fintype.card_fin]
  have hfinV : Module.finrank K V = m * n + 1 := by
    rw [(Polynomial.degreeLTEquiv K (m * n + 1)).finrank_eq, Module.finrank_fin_fun]
  have hfinW : Module.finrank K W = m * n := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, hcard_W,
      Module.finrank_self, smul_eq_mul, mul_one]
  have hdim : Module.finrank K W < Module.finrank K V := by omega
  obtain ⟨R, hR0, hTR⟩ := exists_ne_zero_ker_of_finrank_lt T hdim
  have hR_deg : (R : K[X]).natDegree ≤ m * n :=
    (mem_degreeLT_iff_natDegree_le (by omega)).mp R.property
  let B : Fin (m + 1) → K[X] := fun j ↦ truncSeries (((R : K[X]) : K⟦X⟧) * g j) (m * n)
  have hB_deg : ∀ j, (B j).natDegree ≤ m * n - 1 := fun j ↦
    (mem_degreeLT_iff_natDegree_le hmn).mp (truncSeries_mem_degreeLT _ (m * n))
  let P : Fin (m + 1) → K[X] := fun j ↦
    if j = s then (R : K[X]).reflect (m * n) else (B j).reflect (m * n - 1)
  refine ⟨P, ?_, (isSuetinTypeIICol_iff f n s P).mpr ⟨?_, ?_, ?_⟩⟩
  · intro hP0
    apply hR0
    apply Subtype.ext
    have hPs : P s = 0 := congrFun hP0 s
    simp only [P, ↓reduceIte, Polynomial.reflect_eq_zero_iff] at hPs
    exact hPs
  · intro j hj
    simp only [P, hj, ↓reduceIte]
    exact natDegree_reflect_le_of_le (hB_deg j)
  · simp only [P, ↓reduceIte]
    exact natDegree_reflect_le_of_le hR_deg
  · intro j hj
    have hvan_ratio : ∀ t < (m + 1) * n,
        (((B j : K[X]) : K⟦X⟧) - ((R : K[X]) : K⟦X⟧) * g j).coeff t = 0 := by
      intro t ht
      rw [map_sub, Polynomial.coeff_coe, coeff_truncSeries]
      by_cases htmn : t < m * n
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd htmn h), sub_self]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htmn), zero_sub, neg_eq_zero]
        have hq_lt : t - m * n < n := by
          have : (m + 1) * n = m * n + n := by ring
          omega
        have h0 : T R (⟨j, hj⟩, ⟨t - m * n, hq_lt⟩) = 0 := congrFun hTR _
        have hadd : m * n + (t - m * n) = t := by omega
        simpa [T, hadd] using h0
    have hfs_inv := (isUnit_powerSeries_of_coeff_zero_ne_zero hfs).2
    have hmul_eq :
        (((B j : K[X]) : K⟦X⟧) - ((R : K[X]) : K⟦X⟧) * g j) * f s =
          ((B j : K[X]) : K⟦X⟧) * f s - ((R : K[X]) : K⟦X⟧) * f j := by
      rw [sub_mul, mul_assoc]
      have hgj : g j * f s = f j := by
        simp only [g, mul_assoc, hfs_inv, mul_one]
      rw [hgj]
    have hvan_f : ∀ t < (m + 1) * n,
        (((B j : K[X]) : K⟦X⟧) * f s - ((R : K[X]) : K⟦X⟧) * f j).coeff t = 0 := by
      rw [← hmul_eq]
      exact powerSeries_mul_coeff_lt_eq_zero hvan_ratio
    have hdiff_eq :
        zInfty K * (f s : LaurentSeries K) * polyAtInfty K (P j) -
            (f j : LaurentSeries K) * polyAtInfty K (P s) =
          HahnSeries.single (-((m * n : ℕ) : ℤ)) 1 *
            ((((B j : K[X]) : K⟦X⟧) * f s - ((R : K[X]) : K⟦X⟧) * f j : K⟦X⟧) :
              LaurentSeries K) := by
      simp only [P, hj, ↓reduceIte]
      rw [polyAtInfty_reflect_eq_single_mul (hB_deg j),
        polyAtInfty_reflect_eq_single_mul hR_deg]
      have h1 :
          zInfty K * (f s : LaurentSeries K) *
              (HahnSeries.single (-((m * n - 1 : ℕ) : ℤ)) 1 *
                (((B j : K[X]) : K⟦X⟧) : LaurentSeries K)) =
            HahnSeries.single (-((m * n : ℕ) : ℤ)) 1 *
              ((((B j : K[X]) : K⟦X⟧) : LaurentSeries K) * (f s : LaurentSeries K)) := by
        calc
          zInfty K * (f s : LaurentSeries K) *
              (HahnSeries.single (-((m * n - 1 : ℕ) : ℤ)) 1 *
                (((B j : K[X]) : K⟦X⟧) : LaurentSeries K))
            = (zInfty K * HahnSeries.single (-((m * n - 1 : ℕ) : ℤ)) 1) *
                ((((B j : K[X]) : K⟦X⟧) : LaurentSeries K) * (f s : LaurentSeries K)) := by ring
          _ = HahnSeries.single (-((m * n : ℕ) : ℤ)) 1 *
                ((((B j : K[X]) : K⟦X⟧) : LaurentSeries K) * (f s : LaurentSeries K)) := by
              rw [single_zInfty_mul_single_neg hmn]
      rw [h1]
      simp only [map_sub, map_mul]
      ring
    rw [hdiff_eq]
    have hbig_pow :
        IsBigOInfty
          ((((B j : K[X]) : K⟦X⟧) * f s - ((R : K[X]) : K⟦X⟧) * f j : K⟦X⟧) : LaurentSeries K)
          ((m + 1) * n) :=
      (isBigOInfty_powerSeries_iff _ ((m + 1) * n)).mpr hvan_f
    exact isBigOInfty_mono (le_of_eq (by push_cast; ring))
      (isBigOInfty_single_mul (1 : K) (-((m * n : ℕ) : ℤ)) hbig_pow)

/-- Under uniform Type I normality `IsTypeINormal f (fun _ ↦ n)`, every nonzero Type II column
tuple `P` satisfies `(P s).eval 0 ≠ 0`. -/
theorem eval_zero_self_ne_zero_of_isSuetinTypeIICol {K : Type*} [Field K] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) {f : Fin (m + 1) → K⟦X⟧} {s : Fin (m + 1)}
    (hfs : (f s).coeff 0 ≠ 0) (hN : IsTypeINormal f (fun _ ↦ n))
    {P : Fin (m + 1) → K[X]} (hP0 : P ≠ 0) (hP : IsSuetinTypeIICol f n s P) :
    (P s).eval 0 ≠ 0 := by
  intro heval
  have hmn : 1 ≤ m * n := Nat.mul_pos hm hn
  rcases (isSuetinTypeIICol_iff f n s P).mp hP with ⟨hdeg_off, hdeg_self, hbig⟩
  obtain ⟨Ptilde, hPtilde⟩ := exists_X_mul_of_eval_zero heval
  have hPtilde_deg : Ptilde.natDegree ≤ m * n - 1 :=
    natDegree_le_of_eq_X_mul hmn hdeg_self hPtilde
  let P' : Fin (m + 1) → K[X] := fun j ↦ if j = s then Ptilde else P j
  have hP'_deg : ∀ j, (P' j).natDegree ≤ m * n - 1 := fun j ↦ by
    by_cases hj : j = s
    · simpa [P', hj] using hPtilde_deg
    · simpa [P', hj] using hdeg_off j hj
  let Q : Fin (m + 1) → K[X] := fun j ↦ (P' j).reflect (m * n - 1)
  have hQ_deg : ∀ j, (Q j).natDegree ≤ m * n - 1 := fun j ↦
    natDegree_reflect_le_of_le (hP'_deg j)
  have hQ_van : ∀ j, j ≠ s → ∀ t < (m + 1) * n,
      ((Q j : K⟦X⟧) * f s - (Q s : K⟦X⟧) * f j).coeff t = 0 := by
    intro j hj
    have hQj : ((Q j : K⟦X⟧) : LaurentSeries K) =
        HahnSeries.single ((m * n : ℕ) : ℤ) 1 * (zInfty K * polyAtInfty K (P j)) := by
      rw [← mul_assoc, single_pos_mul_zInfty hmn, single_mul_polyAtInfty_eq_reflect (hdeg_off j hj)]
      simp [Q, P', hj]
    have hQs : ((Q s : K⟦X⟧) : LaurentSeries K) =
        HahnSeries.single ((m * n : ℕ) : ℤ) 1 * polyAtInfty K (P s) := by
      have hPs_laur : polyAtInfty K (P s) = zInfty K * polyAtInfty K Ptilde := by
        simp [hPtilde, map_mul, polyAtInfty_X]
      rw [hPs_laur, ← mul_assoc, single_pos_mul_zInfty hmn,
        single_mul_polyAtInfty_eq_reflect hPtilde_deg]
      simp [Q, P']
    have hprod_eq :
        (((Q j : K⟦X⟧) * f s - (Q s : K⟦X⟧) * f j : K⟦X⟧) : LaurentSeries K) =
          HahnSeries.single ((m * n : ℕ) : ℤ) 1 *
            (zInfty K * (f s : LaurentSeries K) * polyAtInfty K (P j) -
              (f j : LaurentSeries K) * polyAtInfty K (P s)) := by
      simp only [map_sub, map_mul, hQj, hQs]
      ring
    have hbig_prod :
        IsBigOInfty
          (((Q j : K⟦X⟧) * f s - (Q s : K⟦X⟧) * f j : K⟦X⟧) : LaurentSeries K)
          ((m + 1) * n) := by
      rw [hprod_eq]
      exact isBigOInfty_mono (le_of_eq (by push_cast; ring))
        (isBigOInfty_single_mul (1 : K) ((m * n : ℕ) : ℤ) (hbig j hj))
    exact (isBigOInfty_powerSeries_iff _ ((m + 1) * n)).mp hbig_prod
  have hIINorm : IsTypeIINormal f s (m * n - 1) ((m + 1) * n) :=
    isTypeIINormal_of_isTypeINormal_const hm hn s hfs hN
  have hQs0 : Q s = 0 := (isTypeIINormal_iff f s (m * n - 1) ((m + 1) * n)).mp hIINorm
    Q hQ_deg hQ_van
  have hPtilde0 : Ptilde = 0 := by
    have hP's0 : P' s = 0 := Polynomial.reflect_eq_zero_iff.mp hQs0
    simpa [P'] using hP's0
  have hPs0 : P s = 0 := by simp [hPtilde, hPtilde0]
  apply hP0
  funext j
  by_cases hj : j = s
  · simpa [hj] using hPs0
  · have hPj_bigO := hbig j hj
    rw [hPs0, map_zero, mul_zero, sub_zero] at hPj_bigO
    have hXinv : IsBigOInfty (((PowerSeries.X : K⟦X⟧) * (f s)⁻¹ : K⟦X⟧) : LaurentSeries K) 1 := by
      refine isBigOInfty_mono le_rfl ((isBigOInfty_powerSeries_iff _ 1).mpr fun k hk ↦ ?_)
      have hk0 : k = 0 := by omega
      subst hk0
      simp [PowerSeries.coeff_zero_X_mul]
    have hmul_eq :
        polyAtInfty K (P j) =
          (((PowerSeries.X : K⟦X⟧) * (f s)⁻¹ : K⟦X⟧) : LaurentSeries K) *
            (zInfty K * (f s : LaurentSeries K) * polyAtInfty K (P j)) := by
      have hfs_inv : (f s : LaurentSeries K) * (((f s)⁻¹ : K⟦X⟧) : LaurentSeries K) = 1 :=
        powerSeries_mul_inv_laurent hfs
      calc
        polyAtInfty K (P j)
          = ((PowerSeries.X : K⟦X⟧) : LaurentSeries K) * zInfty K *
              ((f s : LaurentSeries K) * (((f s)⁻¹ : K⟦X⟧) : LaurentSeries K)) *
              polyAtInfty K (P j) := by
            rw [powerSeries_X_mul_zInfty, hfs_inv, mul_one, one_mul]
        _ = (((PowerSeries.X : K⟦X⟧) * (f s)⁻¹ : K⟦X⟧) : LaurentSeries K) *
              (zInfty K * (f s : LaurentSeries K) * polyAtInfty K (P j)) := by
            rw [map_mul]
            ring
    have hPj1 : IsBigOInfty (polyAtInfty K (P j)) 1 := by
      rw [hmul_eq]
      exact isBigOInfty_mono (by omega) (isBigOInfty_mul hXinv hPj_bigO)
    exact polyAtInfty_eq_zero_of_isBigOInfty_one hPj1

/-- Under shifted Type I normality `IsTypeINormal f (fun j ↦ if j = s then n - 1 else n)` and
`P_s(0) ≠ 0`, any Type II column tuple `P` satisfying `IsSuetinTypeIICol f n s P` has exact degree
`(P s).natDegree = m * n`. -/
theorem natDegree_self_eq_of_isSuetinTypeIICol {K : Type*} [Field K] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) {f : Fin (m + 1) → K⟦X⟧} {s : Fin (m + 1)}
    (hfs : (f s).coeff 0 ≠ 0) (hN : IsTypeINormal f (fun j ↦ if j = s then n - 1 else n))
    {P : Fin (m + 1) → K[X]} (hP_eval : (P s).eval 0 ≠ 0) (hP : IsSuetinTypeIICol f n s P) :
    (P s).natDegree = m * n := by
  have hmn : 1 ≤ m * n := Nat.mul_pos hm hn
  rcases (isSuetinTypeIICol_iff f n s P).mp hP with ⟨hdeg_off, hdeg_self, hbig⟩
  by_contra hne
  have hPs_deg : (P s).natDegree ≤ m * n - 1 := by omega
  have hPj_deg : ∀ j, j ≠ s → (P j).natDegree + 2 ≤ m * n ∨ P j = 0 := by
    intro j hj
    have hbigj := hbig j hj
    have hcoeff0 :
        (zInfty K * (f s : LaurentSeries K) * polyAtInfty K (P j) -
          (f j : LaurentSeries K) * polyAtInfty K (P s)).coeff (-(m * n : ℤ)) = 0 :=
      (isBigOInfty_iff _ _).mp hbigj (-(m * n : ℤ)) (by omega)
    have hPs_term : ((f j : LaurentSeries K) * polyAtInfty K (P s)).coeff (-(m * n : ℤ)) = 0 := by
      have h1 := isBigOInfty_mul (isBigOInfty_powerSeries (f j)) (isBigOInfty_polyAtInfty hPs_deg)
      rw [zero_add] at h1
      exact (isBigOInfty_iff _ _).mp h1 (-(m * n : ℤ)) (by omega)
    have hfs_split : (f s : LaurentSeries K) =
        HahnSeries.C ((f s).coeff 0) +
          ((f s - PowerSeries.C ((f s).coeff 0) : K⟦X⟧) : LaurentSeries K) := by
      rw [map_sub, PowerSeries.coe_C]
      ring
    have hrest_bigO :
        IsBigOInfty ((f s - PowerSeries.C ((f s).coeff 0) : K⟦X⟧) : LaurentSeries K) 1 := by
      refine isBigOInfty_mono le_rfl ((isBigOInfty_powerSeries_iff _ 1).mpr fun k hk ↦ ?_)
      have hk0 : k = 0 := by omega
      subst hk0
      simp
    have hPj_bigO : IsBigOInfty (zInfty K * polyAtInfty K (P j)) (-(m * n : ℤ)) := by
      have hz := isBigOInfty_zInfty_mul (isBigOInfty_polyAtInfty (hdeg_off j hj))
      have hshift : -((m * n - 1 : ℕ) : ℤ) - 1 = -(m * n : ℤ) := by omega
      rwa [hshift] at hz
    have hrest_term :
        (zInfty K * ((f s - PowerSeries.C ((f s).coeff 0) : K⟦X⟧) : LaurentSeries K) *
          polyAtInfty K (P j)).coeff (-(m * n : ℤ)) = 0 := by
      have hmul :
          zInfty K * ((f s - PowerSeries.C ((f s).coeff 0) : K⟦X⟧) : LaurentSeries K) *
              polyAtInfty K (P j) =
            (zInfty K * polyAtInfty K (P j)) *
              ((f s - PowerSeries.C ((f s).coeff 0) : K⟦X⟧) : LaurentSeries K) := by ring
      rw [hmul]
      exact (isBigOInfty_iff _ _).mp (isBigOInfty_mul hPj_bigO hrest_bigO) (-(m * n : ℤ)) (by omega)
    have hconst_term :
        (zInfty K * (HahnSeries.C ((f s).coeff 0) : LaurentSeries K) *
          polyAtInfty K (P j)).coeff (-(m * n : ℤ)) =
          (f s).coeff 0 * (P j).coeff (m * n - 1) := by
      have hmul :
          zInfty K * (HahnSeries.C ((f s).coeff 0) : LaurentSeries K) * polyAtInfty K (P j) =
            HahnSeries.C ((f s).coeff 0) * (zInfty K * polyAtInfty K (P j)) := by ring
      rw [hmul, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero, zInfty_def,
        HahnSeries.coeff_single_mul, one_mul, coeff_polyAtInfty, ite_eq_left_iff.mpr (by omega)]
      congr 2
      omega
    rw [HahnSeries.coeff_sub, hPs_term, sub_zero, hfs_split, mul_add, add_mul,
      HahnSeries.coeff_add, hconst_term, hrest_term, add_zero] at hcoeff0
    have hlead0 : (P j).coeff (m * n - 1) = 0 := (mul_eq_zero.mp hcoeff0).resolve_left hfs
    by_cases hmn1 : m * n = 1
    · right
      have hdeg0 : (P j).natDegree ≤ 0 := by
        have h := hdeg_off j hj
        omega
      rw [Polynomial.eq_C_of_natDegree_le_zero hdeg0]
      have hc0 : (P j).coeff 0 = 0 := by
        rw [hmn1, Nat.sub_self] at hlead0
        exact hlead0
      simp [hc0]
    · by_cases hPj0 : P j = 0
      · exact Or.inr hPj0
      · left
        have hlt : (P j).natDegree < m * n - 1 := by
          have hle := hdeg_off j hj
          have hne_deg : (P j).natDegree ≠ m * n - 1 := by
            intro heq
            apply Polynomial.leadingCoeff_ne_zero.mpr hPj0
            rw [Polynomial.leadingCoeff, heq]
            exact hlead0
          omega
        omega
  let Q : Fin (m + 1) → K[X] := fun j ↦
    if j = s then (P s).reflect (m * n - 1) else (P j).reflect (m * n - 2)
  have hQ_s : (Q s).natDegree ≤ m * n - 1 := by
    simp only [Q, ↓reduceIte]
    exact natDegree_reflect_le_of_le hPs_deg
  have hQ_j : ∀ j, j ≠ s → (Q j).natDegree + 2 ≤ m * n ∨ Q j = 0 := fun j hj ↦ by
    simp only [Q, hj, ↓reduceIte]
    rcases hPj_deg j hj with hdeg | h0
    · left
      have hle : (P j).natDegree ≤ m * n - 2 := by omega
      have href := natDegree_reflect_le_of_le hle
      omega
    · right
      simp [h0]
  have hQ_van : ∀ j, j ≠ s → ∀ t < (m + 1) * n - 1,
      ((Q j : K⟦X⟧) * f s - (Q s : K⟦X⟧) * f j).coeff t = 0 := by
    intro j hj
    have hQs : ((Q s : K⟦X⟧) : LaurentSeries K) =
        HahnSeries.single ((m * n - 1 : ℕ) : ℤ) 1 * polyAtInfty K (P s) := by
      simp only [Q, ↓reduceIte]
      exact (single_mul_polyAtInfty_eq_reflect hPs_deg).symm
    have hQj : ((Q j : K⟦X⟧) : LaurentSeries K) =
        HahnSeries.single ((m * n - 1 : ℕ) : ℤ) 1 * (zInfty K * polyAtInfty K (P j)) := by
      simp only [Q, hj, ↓reduceIte]
      rcases hPj_deg j hj with hdeg | h0
      · have hm2 : 2 ≤ m * n := by omega
        have hle : (P j).natDegree ≤ m * n - 2 := by omega
        rw [← mul_assoc, single_pos_mul_zInfty (by omega : 1 ≤ m * n - 1),
          show (m * n - 1 : ℕ) - 1 = m * n - 2 by omega,
          single_mul_polyAtInfty_eq_reflect hle]
      · simp [h0]
    have hprod_eq :
        (((Q j : K⟦X⟧) * f s - (Q s : K⟦X⟧) * f j : K⟦X⟧) : LaurentSeries K) =
          HahnSeries.single ((m * n - 1 : ℕ) : ℤ) 1 *
            (zInfty K * (f s : LaurentSeries K) * polyAtInfty K (P j) -
              (f j : LaurentSeries K) * polyAtInfty K (P s)) := by
      simp only [map_sub, map_mul, hQj, hQs]
      ring
    have hbig_prod :
        IsBigOInfty
          (((Q j : K⟦X⟧) * f s - (Q s : K⟦X⟧) * f j : K⟦X⟧) : LaurentSeries K)
          ((m + 1) * n - 1 : ℕ) := by
      rw [hprod_eq]
      have hshift : ((m * n - 1 : ℕ) : ℤ) + (n : ℤ) = (((m + 1) * n - 1 : ℕ) : ℤ) := by
        have hm1 : (m + 1) * n = m * n + n := by ring
        omega
      exact isBigOInfty_mono (le_of_eq hshift.symm)
        (isBigOInfty_single_mul (1 : K) ((m * n - 1 : ℕ) : ℤ) (hbig j hj))
    exact (isBigOInfty_powerSeries_iff _ ((m + 1) * n - 1)).mp hbig_prod
  have hQs0 : Q s = 0 :=
    eq_zero_of_typeII_drop_of_isTypeINormal hm hn s hfs hN hQ_s hQ_j hQ_van
  have hPs0 : P s = 0 := by
    simp only [Q, ↓reduceIte, Polynomial.reflect_eq_zero_iff] at hQs0
    exact hQs0
  apply hP_eval
  simp [hPs0]

/-- Existence of a normalized Type II Hermite--Padé column tuple `P` with `P_s(0) = 1`. -/
theorem exists_suetinTypeIICol_normalized {K : Type*} [Field K] {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) {f : Fin (m + 1) → K⟦X⟧} (s : Fin (m + 1)) (hfs : (f s).coeff 0 ≠ 0)
    (hN : IsTypeINormal f (fun _ ↦ n)) :
    ∃ P : Fin (m + 1) → K[X], IsSuetinTypeIICol f n s P ∧ (P s).eval 0 = 1 := by
  obtain ⟨P₀, hP₀0, hP₀⟩ := exists_suetinTypeIICol_ne_zero hm hn s hfs
  have hev : (P₀ s).eval 0 ≠ 0 :=
    eval_zero_self_ne_zero_of_isSuetinTypeIICol hm hn hfs hN hP₀0 hP₀
  refine ⟨fun j ↦ ((P₀ s).eval 0)⁻¹ • P₀ j, isSuetinTypeIICol_smul _ hP₀, ?_⟩
  simp [Polynomial.eval_smul, smul_eq_mul, inv_mul_cancel₀ hev]

/-- Canonical normalized Type II Hermite--Padé column family `(P^{(s)}_0, ..., P^{(s)}_m)` for
index `s : Fin (m + 1)`, satisfying `IsSuetinTypeIICol f n s` and `P^{(s)}_s(0) = 1`. -/
noncomputable def suetinTypeIICol {K : Type*} [Field K] {m : ℕ} (f : Fin (m + 1) → K⟦X⟧)
    (n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (s : Fin (m + 1)) (hfs : (f s).coeff 0 ≠ 0)
    (hN : IsTypeINormal f (fun _ ↦ n)) : Fin (m + 1) → K[X] :=
  (exists_suetinTypeIICol_normalized hm hn s hfs hN).choose

/-- Specification theorem for `suetinTypeIICol`: satisfies `IsSuetinTypeIICol` and
normalization at `0`. -/
theorem suetinTypeIICol_spec {K : Type*} [Field K] {m : ℕ} (f : Fin (m + 1) → K⟦X⟧)
    (n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (s : Fin (m + 1)) (hfs : (f s).coeff 0 ≠ 0)
    (hN : IsTypeINormal f (fun _ ↦ n)) :
    IsSuetinTypeIICol f n s (suetinTypeIICol f n hm hn s hfs hN) ∧
      (suetinTypeIICol f n hm hn s hfs hN s).eval 0 = 1 :=
  (exists_suetinTypeIICol_normalized hm hn s hfs hN).choose_spec

/-- The canonical column `suetinTypeIICol f n hm hn s hfs hN` satisfies `IsSuetinTypeIICol`. -/
theorem isSuetinTypeIICol_suetinTypeIICol {K : Type*} [Field K] {m : ℕ}
    (f : Fin (m + 1) → K⟦X⟧) (n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (s : Fin (m + 1))
    (hfs : (f s).coeff 0 ≠ 0) (hN : IsTypeINormal f (fun _ ↦ n)) :
    IsSuetinTypeIICol f n s (suetinTypeIICol f n hm hn s hfs hN) :=
  (suetinTypeIICol_spec f n hm hn s hfs hN).1

/-- Normalization at zero for `suetinTypeIICol`:
`(suetinTypeIICol f n hm hn s hfs hN s).eval 0 = 1`. -/
theorem eval_zero_suetinTypeIICol {K : Type*} [Field K] {m : ℕ} (f : Fin (m + 1) → K⟦X⟧)
    (n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (s : Fin (m + 1)) (hfs : (f s).coeff 0 ≠ 0)
    (hN : IsTypeINormal f (fun _ ↦ n)) :
    (suetinTypeIICol f n hm hn s hfs hN s).eval 0 = 1 :=
  (suetinTypeIICol_spec f n hm hn s hfs hN).2

/-- Under general position `IsGeneralPosition f`, the diagonal Type II polynomial
`(suetinTypeIICol f n hm hn s hfs (hGP (fun _ ↦ n)) s)` has exact degree `m * n`. -/
theorem natDegree_suetinTypeIICol {K : Type*} [Field K] {m : ℕ} (f : Fin (m + 1) → K⟦X⟧)
    (n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (s : Fin (m + 1)) (hfs : (f s).coeff 0 ≠ 0)
    (hGP : IsGeneralPosition f) :
    (suetinTypeIICol f n hm hn s hfs ((isGeneralPosition_iff f).mp hGP (fun _ ↦ n)) s).natDegree =
      m * n := by
  have hN : IsTypeINormal f (fun _ ↦ n) := (isGeneralPosition_iff f).mp hGP (fun _ ↦ n)
  have hN' : IsTypeINormal f (fun j ↦ if j = s then n - 1 else n) :=
    (isGeneralPosition_iff f).mp hGP _
  have heval : (suetinTypeIICol f n hm hn s hfs hN s).eval 0 ≠ 0 := by
    rw [eval_zero_suetinTypeIICol f n hm hn s hfs hN]
    exact one_ne_zero
  exact natDegree_self_eq_of_isSuetinTypeIICol hm hn hfs hN' heval
    (isSuetinTypeIICol_suetinTypeIICol f n hm hn s hfs hN)

end TypeII

/-! ### 3. Polynomial matrices `M₁(z)` and `M₂(z)` and matrix inversion -/

section MatrixInversion

/-- The `(m + 1) × (m + 1)` polynomial matrix `M₁(z)` generated by Type I rows `Q`:
row `k` is `(z Q^{(k)}_0, ..., Q^{(k)}_k, ..., z Q^{(k)}_m)`. -/
noncomputable def suetinMatrix1 {R : Type*} [Semiring R] {m : ℕ}
    (Q : Fin (m + 1) → Fin (m + 1) → R[X]) : Matrix (Fin (m + 1)) (Fin (m + 1)) R[X] :=
  Matrix.of fun k j ↦ if j = k then Q k k else Polynomial.X * Q k j

theorem suetinMatrix1_def {R : Type*} [Semiring R] {m : ℕ}
    (Q : Fin (m + 1) → Fin (m + 1) → R[X]) :
    suetinMatrix1 Q = Matrix.of fun k j ↦ if j = k then Q k k else Polynomial.X * Q k j := by
  rfl

@[simp, grind =]
theorem suetinMatrix1_apply {R : Type*} [Semiring R] {m : ℕ}
    (Q : Fin (m + 1) → Fin (m + 1) → R[X]) (k j : Fin (m + 1)) :
    suetinMatrix1 Q k j = if j = k then Q k k else Polynomial.X * Q k j := by
  rfl

/-- The `(m + 1) × (m + 1)` polynomial matrix `M₂(z)` generated by Type II columns `P`:
column `s` is `v_s(z)ᵀ = (z P^{(s)}_0, ..., P^{(s)}_s, ..., z P^{(s)}_m)ᵀ`. -/
noncomputable def suetinMatrix2 {R : Type*} [Semiring R] {m : ℕ}
    (P : Fin (m + 1) → Fin (m + 1) → R[X]) : Matrix (Fin (m + 1)) (Fin (m + 1)) R[X] :=
  Matrix.of fun j s ↦ if j = s then P s s else Polynomial.X * P s j

theorem suetinMatrix2_def {R : Type*} [Semiring R] {m : ℕ}
    (P : Fin (m + 1) → Fin (m + 1) → R[X]) :
    suetinMatrix2 P = Matrix.of fun j s ↦ if j = s then P s s else Polynomial.X * P s j := by
  rfl

@[simp, grind =]
theorem suetinMatrix2_apply {R : Type*} [Semiring R] {m : ℕ}
    (P : Fin (m + 1) → Fin (m + 1) → R[X]) (j s : Fin (m + 1)) :
    suetinMatrix2 P j s = if j = s then P s s else Polynomial.X * P s j := by
  rfl

/-- Matrix inversion identity: if `Q` satisfies `IsSuetinTypeIRow` with `Q^{(k)}_k(0) = 1` and `P`
satisfies `IsSuetinTypeIICol` with `P^{(s)}_s(0) = 1`, and `(f s).coeff 0 ≠ 0` for all `s`, then
`M₁(z) * M₂(z) = 1`. -/
theorem suetinMatrix1_mul_suetinMatrix2_eq_one {K : Type*} [Field K] {m n : ℕ} (hn : 1 ≤ n)
    {f : Fin (m + 1) → K⟦X⟧} (hfs : ∀ s, (f s).coeff 0 ≠ 0)
    {Q P : Fin (m + 1) → Fin (m + 1) → K[X]}
    (hQ : ∀ k, IsSuetinTypeIRow f n k (Q k) ∧ (Q k k).eval 0 = 1)
    (hP : ∀ s, IsSuetinTypeIICol f n s (P s) ∧ (P s s).eval 0 = 1) :
    suetinMatrix1 Q * suetinMatrix2 P = 1 := by
  refine Matrix.ext fun k s ↦ ?_
  rw [Matrix.mul_apply, Matrix.one_apply]
  rcases (isSuetinTypeIRow_iff f n k (Q k)).mp (hQ k).1 with ⟨hQk_off, hQk_self, hQk_bigO⟩
  rcases (isSuetinTypeIICol_iff f n s (P s)).mp (hP s).1 with ⟨_, hPs_self, hPs_bigO⟩
  let u : Fin (m + 1) → K[X] := fun j ↦ suetinMatrix1 Q k j
  let v : Fin (m + 1) → K[X] := fun j ↦ suetinMatrix2 P j s
  let Pks : K[X] := ∑ j : Fin (m + 1), u j * v j
  change Pks = if k = s then 1 else 0
  let E : Fin (m + 1) → LaurentSeries K := fun j ↦
    if j = s then 0
    else zInfty K * (f s : LaurentSeries K) * polyAtInfty K (P s j) -
      (f j : LaurentSeries K) * polyAtInfty K (P s s)
  have hPks_mul :
      polyAtInfty K Pks * (f s : LaurentSeries K) =
        polyAtInfty K (P s s) *
          (∑ j : Fin (m + 1), polyAtInfty K (u j) * (f j : LaurentSeries K)) +
          ∑ j : Fin (m + 1), polyAtInfty K (u j) * E j := by
    have hleft :
        polyAtInfty K Pks * (f s : LaurentSeries K) =
          ∑ j : Fin (m + 1),
            polyAtInfty K (u j) * ((f s : LaurentSeries K) * polyAtInfty K (v j)) := by
      simp only [Pks, map_sum, map_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hright :
        polyAtInfty K (P s s) *
            (∑ j : Fin (m + 1), polyAtInfty K (u j) * (f j : LaurentSeries K)) +
            ∑ j : Fin (m + 1), polyAtInfty K (u j) * E j =
          ∑ j : Fin (m + 1),
            polyAtInfty K (u j) * ((f j : LaurentSeries K) * polyAtInfty K (P s s) + E j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hleft, hright]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    by_cases hj : j = s
    · subst hj
      simp [v, E]
    · simp only [v, suetinMatrix2_apply, hj, ↓reduceIte, map_mul, polyAtInfty_X, E]
      ring
  have hu_deg : ∀ j, (u j).natDegree ≤ n := fun j ↦ by
    by_cases hj : j = k
    · subst hj
      simpa [u] using hQk_self
    · simpa [u, hj] using natDegree_X_mul_le hn (hQk_off j hj)
  have hterm1 :
      IsBigOInfty
        (polyAtInfty K (P s s) *
          (∑ j : Fin (m + 1), polyAtInfty K (u j) * (f j : LaurentSeries K)))
        0 := by
    have hPs_big : IsBigOInfty (polyAtInfty K (P s s)) (-((m * n : ℕ) : ℤ)) :=
      isBigOInfty_polyAtInfty hPs_self
    have hu_big :
        IsBigOInfty (∑ j : Fin (m + 1), polyAtInfty K (u j) * (f j : LaurentSeries K)) (m * n) := by
      have hsum_eq :
          (∑ j : Fin (m + 1), polyAtInfty K (u j) * (f j : LaurentSeries K)) =
            ∑ j : Fin (m + 1),
              (if j = k then polyAtInfty K (Q k j) else zInfty K * polyAtInfty K (Q k j)) *
                (f j : LaurentSeries K) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j = k
        · subst hj
          simp [u]
        · simp [u, hj, polyAtInfty_X]
      rw [hsum_eq]
      exact hQk_bigO
    exact isBigOInfty_mono (le_of_eq (by push_cast; ring)) (isBigOInfty_mul hPs_big hu_big)
  have hterm2 : IsBigOInfty (∑ j : Fin (m + 1), polyAtInfty K (u j) * E j) 0 := by
    refine isBigOInfty_sum Finset.univ (fun j ↦ polyAtInfty K (u j) * E j) fun j _ ↦ ?_
    have hu_big : IsBigOInfty (polyAtInfty K (u j)) (-(n : ℤ)) :=
      isBigOInfty_polyAtInfty (hu_deg j)
    have hEj_big : IsBigOInfty (E j) n := by
      by_cases hj : j = s
      · simp [E, hj]
      · simp only [E, hj, ↓reduceIte]
        exact hPs_bigO j hj
    simpa [neg_add_cancel] using isBigOInfty_mul hu_big hEj_big
  have hPks_f_bigO : IsBigOInfty (polyAtInfty K Pks * (f s : LaurentSeries K)) 0 := by
    rw [hPks_mul]
    exact isBigOInfty_add hterm1 hterm2
  have hPks_bigO : IsBigOInfty (polyAtInfty K Pks) 0 := by
    have hinv :
        polyAtInfty K Pks =
          (polyAtInfty K Pks * (f s : LaurentSeries K)) *
            (((f s)⁻¹ : K⟦X⟧) : LaurentSeries K) := by
      rw [mul_assoc, powerSeries_mul_inv_laurent (hfs s), mul_one]
    rw [hinv]
    simpa [add_zero] using isBigOInfty_mul hPks_f_bigO (isBigOInfty_powerSeries (f s)⁻¹)
  have hPks_C : Pks = Polynomial.C (Pks.eval 0) :=
    eq_C_of_polyAtInfty_isBigOInfty_zero hPks_bigO
  have heval_u : ∀ j, (u j).eval 0 = if j = k then 1 else 0 := fun j ↦ by
    by_cases hj : j = k
    · subst hj
      simp [u, (hQ j).2]
    · simp [u, hj]
  have heval_v : ∀ j, (v j).eval 0 = if j = s then 1 else 0 := fun j ↦ by
    by_cases hj : j = s
    · subst hj
      simp [v, (hP j).2]
    · simp [v, hj]
  have hPks_eval : Pks.eval 0 = if k = s then 1 else 0 := by
    have hsum_eval : Pks.eval 0 = ∑ j : Fin (m + 1), (u j).eval 0 * (v j).eval 0 := by
      simp only [Pks, ← Polynomial.coe_evalRingHom, map_sum, map_mul]
    rw [hsum_eval]
    simp_rw [heval_u, heval_v]
    by_cases hks : k = s
    · subst hks
      simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hks)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk
        simp [hks]
      · simp [hjk]
  rw [hPks_C, hPks_eval]
  split_ifs <;> simp

/-- Reverse multiplication identity for normalized Type I and Type II Hermite--Padé matrices:
`M₂(z) * M₁(z) = 1`. -/
theorem suetinMatrix2_mul_suetinMatrix1_eq_one {K : Type*} [Field K] {m n : ℕ} (hn : 1 ≤ n)
    {f : Fin (m + 1) → K⟦X⟧} (hfs : ∀ s, (f s).coeff 0 ≠ 0)
    {Q P : Fin (m + 1) → Fin (m + 1) → K[X]}
    (hQ : ∀ k, IsSuetinTypeIRow f n k (Q k) ∧ (Q k k).eval 0 = 1)
    (hP : ∀ s, IsSuetinTypeIICol f n s (P s) ∧ (P s s).eval 0 = 1) :
    suetinMatrix2 P * suetinMatrix1 Q = 1 :=
  mul_eq_one_comm.mp (suetinMatrix1_mul_suetinMatrix2_eq_one hn hfs hQ hP)

/-- Unit determinant of `M₁(z)`: `det (suetinMatrix1 Q) = 1`. -/
theorem suetinMatrix1_det_eq_one {K : Type*} [Field K] {m n : ℕ} (hn : 1 ≤ n)
    {f : Fin (m + 1) → K⟦X⟧} (hfs : ∀ s, (f s).coeff 0 ≠ 0)
    {Q P : Fin (m + 1) → Fin (m + 1) → K[X]}
    (hQ : ∀ k, IsSuetinTypeIRow f n k (Q k) ∧ (Q k k).eval 0 = 1)
    (hP : ∀ s, IsSuetinTypeIICol f n s (P s) ∧ (P s s).eval 0 = 1) :
    (suetinMatrix1 Q).det = 1 := by
  have hmul : (suetinMatrix1 Q).det * (suetinMatrix2 P).det = 1 := by
    rw [← Matrix.det_mul, suetinMatrix1_mul_suetinMatrix2_eq_one hn hfs hQ hP, Matrix.det_one]
  have hC : (suetinMatrix1 Q).det = Polynomial.C ((suetinMatrix1 Q).det.eval 0) :=
    poly_eq_C_of_mul_eq_one hmul
  have heval_mat : (suetinMatrix1 Q).map (Polynomial.evalRingHom 0) = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply, Polynomial.coe_evalRingHom, suetinMatrix1_apply,
      Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp [(hQ i).2]
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  have hdet0 : (suetinMatrix1 Q).det.eval 0 = 1 := by
    calc
      (suetinMatrix1 Q).det.eval 0 = Polynomial.evalRingHom 0 (suetinMatrix1 Q).det := rfl
      _ = ((Polynomial.evalRingHom 0).mapMatrix (suetinMatrix1 Q)).det :=
          RingHom.map_det (Polynomial.evalRingHom 0) (suetinMatrix1 Q)
      _ = ((suetinMatrix1 Q).map (Polynomial.evalRingHom 0)).det := rfl
      _ = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K).det := by rw [heval_mat]
      _ = 1 := Matrix.det_one
  rw [hC, hdet0, Polynomial.C_1]

/-- Unit determinant of `M₂(z)`: `det (suetinMatrix2 P) = 1`. -/
theorem suetinMatrix2_det_eq_one {K : Type*} [Field K] {m n : ℕ} (hn : 1 ≤ n)
    {f : Fin (m + 1) → K⟦X⟧} (hfs : ∀ s, (f s).coeff 0 ≠ 0)
    {Q P : Fin (m + 1) → Fin (m + 1) → K[X]}
    (hQ : ∀ k, IsSuetinTypeIRow f n k (Q k) ∧ (Q k k).eval 0 = 1)
    (hP : ∀ s, IsSuetinTypeIICol f n s (P s) ∧ (P s s).eval 0 = 1) :
    (suetinMatrix2 P).det = 1 := by
  have hmul : (suetinMatrix1 Q).det * (suetinMatrix2 P).det = 1 := by
    rw [← Matrix.det_mul, suetinMatrix1_mul_suetinMatrix2_eq_one hn hfs hQ hP, Matrix.det_one]
  rw [suetinMatrix1_det_eq_one hn hfs hQ hP, one_mul] at hmul
  exact hmul

/-- Lift of `M₁(z)` to `GL(m + 1, K[z])`, with explicit inverse `M₂(z)`. -/
noncomputable def suetinMatrix1GL {K : Type*} [Field K] {m n : ℕ} (hn : 1 ≤ n)
    {f : Fin (m + 1) → K⟦X⟧} (hfs : ∀ s, (f s).coeff 0 ≠ 0)
    {Q P : Fin (m + 1) → Fin (m + 1) → K[X]}
    (hQ : ∀ k, IsSuetinTypeIRow f n k (Q k) ∧ (Q k k).eval 0 = 1)
    (hP : ∀ s, IsSuetinTypeIICol f n s (P s) ∧ (P s s).eval 0 = 1) :
    Matrix.GeneralLinearGroup (Fin (m + 1)) K[X] where
  val := suetinMatrix1 Q
  inv := suetinMatrix2 P
  val_inv := suetinMatrix1_mul_suetinMatrix2_eq_one hn hfs hQ hP
  inv_val := suetinMatrix2_mul_suetinMatrix1_eq_one hn hfs hQ hP

/-- Lift of `M₂(z)` to `GL(m + 1, K[z])`, with explicit inverse `M₁(z)`. -/
noncomputable def suetinMatrix2GL {K : Type*} [Field K] {m n : ℕ} (hn : 1 ≤ n)
    {f : Fin (m + 1) → K⟦X⟧} (hfs : ∀ s, (f s).coeff 0 ≠ 0)
    {Q P : Fin (m + 1) → Fin (m + 1) → K[X]}
    (hQ : ∀ k, IsSuetinTypeIRow f n k (Q k) ∧ (Q k k).eval 0 = 1)
    (hP : ∀ s, IsSuetinTypeIICol f n s (P s) ∧ (P s s).eval 0 = 1) :
    Matrix.GeneralLinearGroup (Fin (m + 1)) K[X] where
  val := suetinMatrix2 P
  inv := suetinMatrix1 Q
  val_inv := suetinMatrix2_mul_suetinMatrix1_eq_one hn hfs hQ hP
  inv_val := suetinMatrix1_mul_suetinMatrix2_eq_one hn hfs hQ hP

@[simp]
theorem coe_suetinMatrix1GL {K : Type*} [Field K] {m n : ℕ} (hn : 1 ≤ n)
    {f : Fin (m + 1) → K⟦X⟧} (hfs : ∀ s, (f s).coeff 0 ≠ 0)
    {Q P : Fin (m + 1) → Fin (m + 1) → K[X]}
    (hQ : ∀ k, IsSuetinTypeIRow f n k (Q k) ∧ (Q k k).eval 0 = 1)
    (hP : ∀ s, IsSuetinTypeIICol f n s (P s) ∧ (P s s).eval 0 = 1) :
    (suetinMatrix1GL hn hfs hQ hP : Matrix (Fin (m + 1)) (Fin (m + 1)) K[X]) =
      suetinMatrix1 Q := by
  rfl

@[simp]
theorem coe_suetinMatrix2GL {K : Type*} [Field K] {m n : ℕ} (hn : 1 ≤ n)
    {f : Fin (m + 1) → K⟦X⟧} (hfs : ∀ s, (f s).coeff 0 ≠ 0)
    {Q P : Fin (m + 1) → Fin (m + 1) → K[X]}
    (hQ : ∀ k, IsSuetinTypeIRow f n k (Q k) ∧ (Q k k).eval 0 = 1)
    (hP : ∀ s, IsSuetinTypeIICol f n s (P s) ∧ (P s s).eval 0 = 1) :
    (suetinMatrix2GL hn hfs hQ hP : Matrix (Fin (m + 1)) (Fin (m + 1)) K[X]) =
      suetinMatrix2 P := by
  rfl

/-- Product identity in `GL(m + 1, K[z])`: `suetinMatrix1GL * suetinMatrix2GL = 1`. -/
@[simp]
theorem suetinMatrix1GL_mul_suetinMatrix2GL_eq_one {K : Type*} [Field K] {m n : ℕ} (hn : 1 ≤ n)
    {f : Fin (m + 1) → K⟦X⟧} (hfs : ∀ s, (f s).coeff 0 ≠ 0)
    {Q P : Fin (m + 1) → Fin (m + 1) → K[X]}
    (hQ : ∀ k, IsSuetinTypeIRow f n k (Q k) ∧ (Q k k).eval 0 = 1)
    (hP : ∀ s, IsSuetinTypeIICol f n s (P s) ∧ (P s s).eval 0 = 1) :
    suetinMatrix1GL hn hfs hQ hP * suetinMatrix2GL hn hfs hQ hP = 1 := by
  refine Matrix.GeneralLinearGroup.ext fun i j ↦ ?_
  change (suetinMatrix1 Q * suetinMatrix2 P) i j = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) K[X]) i j
  rw [suetinMatrix1_mul_suetinMatrix2_eq_one hn hfs hQ hP]

/-- Existential matrix inversion packaging under general position: constructs the normalized Type I
and Type II families `Q, P` with `deg P^{(s)}_s = m * n`, `M₁(z) * M₂(z) = 1`,
`M₂(z) * M₁(z) = 1`, `det M₁ = det M₂ = 1`, and `GL(m + 1, K[z])` lifts. -/
theorem suetin_theorem1_of_isGeneralPosition {K : Type*} [Field K] {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) {f : Fin (m + 1) → K⟦X⟧} (hfs : ∀ s, (f s).coeff 0 ≠ 0)
    (hGP : IsGeneralPosition f) :
    ∃ Q P : Fin (m + 1) → Fin (m + 1) → K[X],
      (∀ k, IsSuetinTypeIRow f n k (Q k) ∧ (Q k k).eval 0 = 1) ∧
        (∀ s, IsSuetinTypeIICol f n s (P s) ∧ (P s s).eval 0 = 1 ∧
          (P s s).natDegree = m * n) ∧
        suetinMatrix1 Q * suetinMatrix2 P = 1 ∧
        suetinMatrix2 P * suetinMatrix1 Q = 1 ∧
        (suetinMatrix1 Q).det = 1 ∧
        (suetinMatrix2 P).det = 1 ∧
        ∃ M₁ M₂ : Matrix.GeneralLinearGroup (Fin (m + 1)) K[X],
          (M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) K[X]) = suetinMatrix1 Q ∧
          (M₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) K[X]) = suetinMatrix2 P ∧
          M₁ * M₂ = 1 := by
  have hN : IsTypeINormal f (fun _ ↦ n) := (isGeneralPosition_iff f).mp hGP (fun _ ↦ n)
  let Q : Fin (m + 1) → Fin (m + 1) → K[X] := fun k ↦ suetinTypeIRow f n hn hN k
  let P : Fin (m + 1) → Fin (m + 1) → K[X] := fun s ↦ suetinTypeIICol f n hm hn s (hfs s) hN
  have hQ : ∀ k, IsSuetinTypeIRow f n k (Q k) ∧ (Q k k).eval 0 = 1 :=
    fun k ↦ suetinTypeIRow_spec f n hn hN k
  have hP : ∀ s, IsSuetinTypeIICol f n s (P s) ∧ (P s s).eval 0 = 1 :=
    fun s ↦ suetinTypeIICol_spec f n hm hn s (hfs s) hN
  refine ⟨Q, P, hQ, fun s ↦ ?_, suetinMatrix1_mul_suetinMatrix2_eq_one hn hfs hQ hP,
    suetinMatrix2_mul_suetinMatrix1_eq_one hn hfs hQ hP,
    suetinMatrix1_det_eq_one hn hfs hQ hP, suetinMatrix2_det_eq_one hn hfs hQ hP,
    suetinMatrix1GL hn hfs hQ hP, suetinMatrix2GL hn hfs hQ hP, rfl, rfl,
    suetinMatrix1GL_mul_suetinMatrix2GL_eq_one hn hfs hQ hP⟩
  exact ⟨(hP s).1, (hP s).2, natDegree_suetinTypeIICol f n hm hn s (hfs s) hGP⟩

/-- Specialization to `m = 1` (`Fin 2`): given normalized Padé pairs `(Q00, Q01)` and `(Q10, Q11)`
satisfying the two-function Padé approximation conditions, the swapped-sign columns
`P 0 = (Q11, -Q10)` and `P 1 = (-Q01, Q00)` satisfy `IsSuetinTypeIICol` and yield the Padé
inverse matrix. -/
theorem suetin_m1_typeII_from_pade {K : Type*} [CommRing K] {n : ℕ} {f : Fin 2 → K⟦X⟧}
    {Q00 Q01 Q10 Q11 : K[X]} (h0_deg0 : Q00.natDegree ≤ n) (h0_deg1 : Q01.natDegree ≤ n - 1)
    (h0_eval : Q00.eval 0 = 1)
    (h0_bigO : IsBigOInfty (polyAtInfty K Q00 * (f 0 : LaurentSeries K) +
      zInfty K * polyAtInfty K Q01 * (f 1 : LaurentSeries K)) n)
    (h1_deg0 : Q10.natDegree ≤ n - 1) (h1_deg1 : Q11.natDegree ≤ n)
    (h1_eval : Q11.eval 0 = 1)
    (h1_bigO : IsBigOInfty (zInfty K * polyAtInfty K Q10 * (f 0 : LaurentSeries K) +
      polyAtInfty K Q11 * (f 1 : LaurentSeries K)) n) :
    let P : Fin 2 → Fin 2 → K[X] := fun s j ↦
      if s = 0 then (if j = 0 then Q11 else -Q10) else (if j = 0 then -Q01 else Q00)
    (∀ s : Fin 2, IsSuetinTypeIICol (m := 1) f n s (P s) ∧ (P s s).eval 0 = 1) ∧
      suetinMatrix2 (m := 1) P = Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then Q11 else -(Polynomial.X * Q01))
        else (if j = 0 then -(Polynomial.X * Q10) else Q00) := by
  intro P
  constructor
  · intro s
    fin_cases s
    · refine ⟨(isSuetinTypeIICol_iff (m := 1) f n 0 (P 0)).mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · intro j hj
        fin_cases j
        · exact absurd rfl hj
        · simpa [P] using h1_deg0
      · simpa [P] using h1_deg1
      · intro j hj
        fin_cases j
        · exact absurd rfl hj
        · change IsBigOInfty
            (zInfty K * (f 0 : LaurentSeries K) * polyAtInfty K (P 0 1) -
              (f 1 : LaurentSeries K) * polyAtInfty K (P 0 0)) n
          have hneg :
              zInfty K * (f 0 : LaurentSeries K) * polyAtInfty K (P 0 1) -
                  (f 1 : LaurentSeries K) * polyAtInfty K (P 0 0) =
                -(zInfty K * polyAtInfty K Q10 * (f 0 : LaurentSeries K) +
                  polyAtInfty K Q11 * (f 1 : LaurentSeries K)) := by
            simp only [P, ↓reduceIte, Fin.isValue, Fin.reduceEq, map_neg]
            ring
          rw [hneg]
          exact isBigOInfty_neg h1_bigO
      · simpa [P] using h1_eval
    · refine ⟨(isSuetinTypeIICol_iff (m := 1) f n 1 (P 1)).mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · intro j hj
        fin_cases j
        · simpa [P] using h0_deg1
        · exact absurd rfl hj
      · simpa [P] using h0_deg0
      · intro j hj
        fin_cases j
        · change IsBigOInfty
            (zInfty K * (f 1 : LaurentSeries K) * polyAtInfty K (P 1 0) -
              (f 0 : LaurentSeries K) * polyAtInfty K (P 1 1)) n
          have hneg :
              zInfty K * (f 1 : LaurentSeries K) * polyAtInfty K (P 1 0) -
                  (f 0 : LaurentSeries K) * polyAtInfty K (P 1 1) =
                -(polyAtInfty K Q00 * (f 0 : LaurentSeries K) +
                  zInfty K * polyAtInfty K Q01 * (f 1 : LaurentSeries K)) := by
            simp only [P, Fin.isValue, Fin.reduceEq, ↓reduceIte, map_neg]
            ring
          rw [hneg]
          exact isBigOInfty_neg h0_bigO
        · exact absurd rfl hj
      · simpa [P] using h0_eval
  · refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [P, suetinMatrix2_apply]

end MatrixInversion

end Papers.arxiv_2202_11809
