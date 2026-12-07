module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr O. Smirnov, Aleksandra A.
   Caplieva, "The vector form of Kundu-Eckhaus equation and its simplest solutions",
   arXiv:2211.12895 (v2), https://arxiv.org/abs/2211.12895, DOI:
   https://doi.org/10.13108/2023-15-3-148. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2211_12895.DressingRecurrence
public import Papers.arxiv_2211_12895.Monodromy
public import Papers.arxiv_2211_12895.OrthogonalElliptic
public import Papers.arxiv_2211_12895.OrthogonalGauge
public import Papers.arxiv_2211_12895.SpectralCurve

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_12895.OnePhaseReduction

/-!
# Cubic Discriminant and Shifted Curve Coefficients

Formalizes the cubic discriminant bound `\deg \Delta \le 4n + 4` and sharp leading coefficient
`(c_{n+1} - c_{n+2})^2 + 4 c_{n+3} c_{n+4}` for all `n \ge 1` via formal polynomial dressing
conjugation, together with the `\lambda^{n+1}` asymptotics of the shifted cubic coefficients used
in the Riemann–Hurwitz analysis and a non-degenerate rotated elliptic witness where `c_4 c_5 \neq 0`
in `arXiv:2211.12895v2`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.12895».monodromyDisc`, `monodromyDisc_eq`,
  `monodromyLeadingPoly`, `monodromyShiftedCubic_coeffs`,
  `monodromyDisc_natDegree_le_and_coeff`, `monodromyDisc_printed_offdiag_counterexample`: cubic
  discriminant degree `\le 4n + 4`, sharp leading coefficient `(c_{n+1} - c_{n+2})^2 +
  4 c_{n+3} c_{n+4}` for all `n \ge 1`, and non-degenerate rotated elliptic witness where
  `c_4 c_5 \neq 0`.

## Source correspondence

* `manres.tex` (`arXiv:2211.12895v2`), Discussions & conclusions
  (`\label{eq.curve.mu}`–`\label{eq.disc}`, lines 1062–1068):
  `monodromyDisc`, `monodromyDisc_eq`, `monodromyLeadingPoly`, `monodromyShiftedCubic_coeffs`,
  `monodromyDisc_natDegree_le_and_coeff`, `monodromyDisc_printed_offdiag_counterexample`.

## Formalization notes

* In `arXiv:2211.12895v2` (Discussions & conclusions, `\label{eq.disc}`, line 1065), the leading
  `\lambda^{4n+4}` coefficient of `\Delta(\lambda)` is printed as `(c_{n+1} - c_{n+2})^2`
  assuming diagonal `C_n` (`c_{n+3} c_{n+4} = 0`); for general `J_n` it equals
  `(c_{n+1} - c_{n+2})^2 + 4 c_{n+3} c_{n+4}` for all `n \ge 1`
  (`monodromyDisc_natDegree_le_and_coeff`, `monodromyDisc_printed_offdiag_counterexample`).
-/

public section

namespace Papers.arxiv_2211_12895

open Complex Matrix Polynomial

/-! ### Private Fin, matrix-map, and polynomial-degree helpers -/

private lemma fin3_cases_zero {α : Fin 3 → Sort*} (a : α 0) (f : ∀ i : Fin 2, α i.succ) :
    @Fin.cases 2 α a f (0 : Fin 3) = a := rfl
private lemma fin3_cases_one {α : Fin 3 → Sort*} (a : α 0) (f : ∀ i : Fin 2, α i.succ) :
    @Fin.cases 2 α a f (1 : Fin 3) = f 0 := rfl
private lemma fin3_cases_two {α : Fin 3 → Sort*} (a : α 0) (f : ∀ i : Fin 2, α i.succ) :
    @Fin.cases 2 α a f (2 : Fin 3) = f 1 := rfl
private lemma fin2_cases_one {α : Fin 2 → Sort*} (a : α 0) (f : ∀ i : Fin 1, α i.succ) :
    @Fin.cases 1 α a f (1 : Fin 2) = f 0 := rfl

private lemma mat_map_mul {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (A B : Matrix (Fin 3) (Fin 3) R) : A.map φ * B.map φ = (A * B).map φ :=
  Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, map_sum, map_mul]

private lemma mat_map_sum {R S ι : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (s : Finset ι) (f : ι → Matrix (Fin 3) (Fin 3) R) :
    ∑ x ∈ s, (f x).map φ = (∑ x ∈ s, f x).map φ :=
  Matrix.ext fun i j ↦ by simp [Matrix.sum_apply, map_sum]

private lemma natDeg_C_le {R : Type*} [CommRing R] (a : R) : (Polynomial.C a).natDegree ≤ 0 :=
  (Polynomial.natDegree_C a).le
private lemma natDeg_C_mul_le {R : Type*} [CommRing R] (c : R) {f : R[X]} {d : ℕ}
    (hf : f.natDegree ≤ d) : (Polynomial.C c * f).natDegree ≤ d :=
  (Polynomial.natDegree_C_mul_le c f).trans hf
private lemma natDeg_C_X_pow_le {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    (Polynomial.C a * Polynomial.X ^ k).natDegree ≤ k :=
  natDeg_C_mul_le a (Polynomial.natDegree_X_pow_le k)
private lemma natDeg_add {R : Type*} [CommRing R] {f g : R[X]} {d : ℕ}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) : (f + g).natDegree ≤ d :=
  (Polynomial.natDegree_add_le _ _).trans (max_le hf hg)
private lemma natDeg_sub {R : Type*} [CommRing R] {f g : R[X]} {d : ℕ}
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) : (f - g).natDegree ≤ d :=
  (Polynomial.natDegree_sub_le _ _).trans (max_le hf hg)
private lemma natDeg_mul {R : Type*} [CommRing R] {f g : R[X]} {df dg : ℕ}
    (hf : f.natDegree ≤ df) (hg : g.natDegree ≤ dg) : (f * g).natDegree ≤ df + dg :=
  Polynomial.natDegree_mul_le.trans (Nat.add_le_add hf hg)
private lemma natDeg_mul3 {R : Type*} [CommRing R] {a b c : R[X]} {da db dc : ℕ}
    (ha : a.natDegree ≤ da) (hb : b.natDegree ≤ db) (hc : c.natDegree ≤ dc) :
    (a * b * c).natDegree ≤ da + db + dc := natDeg_mul (natDeg_mul ha hb) hc
private lemma natDeg_ofNat_mul {R : Type*} [CommRing R] (k : ℕ) [k.AtLeastTwo] {f : R[X]}
    {d : ℕ} (hf : f.natDegree ≤ d) : (OfNat.ofNat k * f).natDegree ≤ d :=
  (natDeg_mul (Polynomial.natDegree_ofNat k).le hf).trans_eq (zero_add d)

private lemma natDeg_sum {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → R[X]) (d : ℕ)
    (h : ∀ x ∈ s, (f x).natDegree ≤ d) : (∑ x ∈ s, f x).natDegree ≤ d := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact natDeg_add (h a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx))

private lemma coeff_eq_of_sub_natDeg {R : Type*} [CommRing R] {f g : R[X]} {d k : ℕ}
    (h : (f - g).natDegree ≤ d) (hdk : d < k) : f.coeff k = g.coeff k :=
  sub_eq_zero.mp <| by
    rw [← Polynomial.coeff_sub]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h hdk)

private lemma coeff_mul_of_natDeg {R : Type*} [CommRing R] {f g : R[X]} {df dg : ℕ}
    (hf : f.natDegree ≤ df) (hg : g.natDegree ≤ dg) :
    (f * g).coeff (df + dg) = f.coeff df * g.coeff dg := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single (df, dg) (fun ⟨a, b⟩ hab hne ↦ ?_)
    fun hnot ↦ False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))
  rw [Finset.mem_antidiagonal] at hab
  by_cases ha : df < a
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf ha), zero_mul]
  · have hb : dg < b := by by_contra hle; apply hne; ext <;> omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg hb), mul_zero]

private lemma laxVkPoly_entry_deg' (p q : ℝ → Fin 2 → ℂ) (H G : ℕ → ℝ → Fin 2 → ℂ)
    (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) (t : ℝ) :
    (∀ i, (laxVkPoly p q H G F k t i i - Polynomial.C (-matrixJ i i) *
        Polynomial.X ^ (k + 1)).natDegree ≤ k - 1) ∧
      (∀ i j, i ≠ j → (laxVkPoly p q H G F k t i j).natDegree ≤ k) := by
  have hQd : ∀ i : Fin 3, matrixQ (p t) (q t) i i = 0 := fun i ↦ by
    fin_cases i <;> simp [matrixQ_apply, fin3_cases_one, fin3_cases_two]
  induction k with
  | zero =>
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hz : laxVkPoly p q H G F 0 t i i -
          Polynomial.C (-matrixJ i i) * Polynomial.X ^ 1 = 0 := by
        rw [laxVkPoly_zero]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hQd i,
          map_zero, add_zero, map_neg]
        ring
      rw [hz, Polynomial.natDegree_zero]
    · have hJ : matrixJ i j = 0 := by simp [matrixJ_apply, hij]
      rw [laxVkPoly_zero]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hJ,
        map_zero, mul_zero, zero_add]
      exact natDeg_C_le _
  | succ k ih =>
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rcases eq_or_ne k 0 with rfl | hk
      · have heq : laxVkPoly p q H G F 1 t i i - Polynomial.C (-matrixJ i i) * Polynomial.X ^ 2 =
            Polynomial.C (blockV0 (Matrix.trace (F 1 t)) (H 1 t) (G 1 t) (F 1 t) i i) := by
          simp only [laxVkPoly_succ, laxVkPoly_zero, Matrix.add_apply, Matrix.smul_apply,
            Matrix.map_apply, smul_eq_mul, hQd i, map_zero, add_zero, map_neg]
          ring
        rw [heq]; exact natDeg_C_le _
      · have hdec : laxVkPoly p q H G F (k + 1) t i i -
            Polynomial.C (-matrixJ i i) * Polynomial.X ^ (k + 2) =
            Polynomial.X * (laxVkPoly p q H G F k t i i -
              Polynomial.C (-matrixJ i i) * Polynomial.X ^ (k + 1)) +
              Polynomial.C (blockV0 (Matrix.trace (F (k + 1) t)) (H (k + 1) t) (G (k + 1) t)
                (F (k + 1) t) i i) := by
          simp only [laxVkPoly_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
            smul_eq_mul]; ring
        rw [hdec]
        exact natDeg_add ((natDeg_mul Polynomial.natDegree_X_le (ih.1 i)).trans (by omega))
          ((natDeg_C_le _).trans (Nat.zero_le _))
    · simp only [laxVkPoly_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      exact natDeg_add ((natDeg_mul Polynomial.natDegree_X_le (ih.2 i j hij)).trans (by omega))
        ((natDeg_C_le _).trans (Nat.zero_le _))

/-! ### Cubic discriminant degree and sharp leading coefficient -/

/-- Discriminant `\Delta(\lambda)` of the characteristic polynomial of the canonical
polynomial monodromy matrix `monodromyPoly`. -/
noncomputable def monodromyDisc (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (n : ℕ)
    (c : ℕ → ℂ) (t : ℝ) : ℂ[X] :=
  (monodromyPoly p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t).charpoly.discr

theorem monodromyDisc_def (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (n : ℕ) (c : ℕ → ℂ) :
    monodromyDisc p q r n c = fun t ↦
      (monodromyPoly p q (canonicalH p q r) (canonicalG p q r)
        (canonicalF p q r) n c t).charpoly.discr := by rfl

@[simp, grind =]
theorem monodromyDisc_apply (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (n : ℕ) (c : ℕ → ℂ) (t : ℝ) :
    monodromyDisc p q r n c t =
      (monodromyPoly p q (canonicalH p q r) (canonicalG p q r)
        (canonicalF p q r) n c t).charpoly.discr := by rfl

/-- Depressed-cubic discriminant `\Delta = -4\mathcal{A}^3 - 27\mathcal{B}^2`. -/
theorem monodromyDisc_eq (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (n : ℕ) (c : ℕ → ℂ) (t : ℝ) :
    monodromyDisc p q r n c t =
      -4 * monodromyCurveA p q (canonicalH p q r) (canonicalG p q r)
          (canonicalF p q r) n c t ^ 3 -
        27 * monodromyCurveB p q (canonicalH p q r) (canonicalG p q r)
          (canonicalF p q r) n c t ^ 2 := by
  rw [monodromyDisc_apply]
  let M := monodromyPoly p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t
  have hdeg : M.charpoly.degree = 3 := by simp [Matrix.charpoly_degree_eq_dim M]
  rw [Polynomial.discr_of_degree_eq_three hdeg, charpoly_monodromyPoly_eq]
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C]
  norm_num

private noncomputable def dressingWPoly (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (M : ℕ) (t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ[X] :=
  ∑ b ∈ Finset.range (M + 1),
    (Polynomial.X : ℂ[X]) ^ (M - b) • (dressingW p q r b t).map Polynomial.C

private noncomputable def dressingWInvPoly (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (M : ℕ) (t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ[X] :=
  ∑ a ∈ Finset.range (M + 1),
    (Polynomial.X : ℂ[X]) ^ (M - a) • (dressingWInv p q r a t).map Polynomial.C

/-- Leading diagonal polynomial `\lambda^{n+1} + \sum_{k=1}^n c_k \lambda^{n+1-k}` of the
monodromy matrix. -/
noncomputable def monodromyLeadingPoly (n : ℕ) (c : ℕ → ℂ) : ℂ[X] :=
  Polynomial.X ^ (n + 1) +
    ∑ k ∈ Finset.Icc 1 n, Polynomial.C (c k) * Polynomial.X ^ (n + 1 - k)

theorem monodromyLeadingPoly_def (n : ℕ) (c : ℕ → ℂ) :
    monodromyLeadingPoly n c = Polynomial.X ^ (n + 1) +
      ∑ k ∈ Finset.Icc 1 n, Polynomial.C (c k) * Polynomial.X ^ (n + 1 - k) := by rfl

private lemma smul_map_C_mul_smul_map_C {R : Type*} [CommRing R] (f g : R[X])
    (A B : Matrix (Fin 3) (Fin 3) R) :
    (f • A.map Polynomial.C) * (g • B.map Polynomial.C) = (f * g) • (A * B).map Polynomial.C := by
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_assoc, smul_eq_mul, mat_map_mul]

private lemma laxVkPoly_canonical_eq_sum (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (k : ℕ) (t : ℝ) :
    laxVkPoly p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) k t =
      ∑ u ∈ Finset.range (k + 2),
        (Polynomial.X : ℂ[X]) ^ (k + 1 - u) • (canonicalV0Coeff p q r u t).map Polynomial.C := by
  induction k with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_self, Nat.sub_zero, pow_zero,
      pow_one, one_smul, canonicalV0Coeff_zero, canonicalV0Coeff_one, laxVkPoly_zero]
    refine Matrix.ext fun i j ↦ ?_; simp [Matrix.neg_apply]
  | succ k ih =>
    rw [laxVkPoly_succ, ih, Finset.smul_sum, Finset.sum_range_succ (n := k + 2)]
    simp only [Nat.sub_self, pow_zero, one_smul, ← smul_assoc, smul_eq_mul]
    rw [canonicalV0Coeff_succ_eq_blockV0 p q r (Nat.succ_pos k) t]; congr 1
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [← pow_succ', Nat.sub_add_comm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu))]

private lemma prod_sum_split_range (A B K : ℕ) (hKA : K ≤ A) (hKB : K ≤ B)
    (f : ℕ → ℕ → Matrix (Fin 3) (Fin 3) ℂ[X]) :
    ∑ a ∈ Finset.range (A + 1), ∑ b ∈ Finset.range (B + 1), f a b =
      (∑ m ∈ Finset.range (K + 1), ∑ a ∈ Finset.range (m + 1), f a (m - a)) +
        ∑ p ∈ (Finset.range (A + 1) ×ˢ Finset.range (B + 1)).filter (fun p ↦ K < p.1 + p.2),
          f p.1 p.2 := by
  rw [← Finset.sum_product' (f := fun a b ↦ f a b)]
  have hpart := Finset.sum_filter_add_sum_filter_not
    (Finset.range (A + 1) ×ˢ Finset.range (B + 1)) (fun p ↦ p.1 + p.2 ≤ K) (fun p ↦ f p.1 p.2)
  have hnot : (Finset.range (A + 1) ×ˢ Finset.range (B + 1)).filter (fun p ↦ ¬p.1 + p.2 ≤ K) =
      (Finset.range (A + 1) ×ˢ Finset.range (B + 1)).filter (fun p ↦ K < p.1 + p.2) := by
    ext p; simp only [Finset.mem_filter, not_le]
  rw [hnot] at hpart; rw [← hpart]; congr 1
  rw [Finset.sum_sigma' (Finset.range (K + 1)) (fun m ↦ Finset.range (m + 1))
    (fun m a ↦ f a (m - a))]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
    (fun ⟨m, a⟩ hma ↦ ?_) (fun p _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp.2),
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_right _ _))⟩
  · cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; ext <;> omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at hma
    exact ⟨(a, m - a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩,
      by simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]; omega⟩
  · simp only [Nat.add_sub_cancel_left]

private lemma dressingWInvPoly_mul_dressingWPoly_deg (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ)
    {M : ℕ} (hM : M ≥ 1) (t : ℝ) (i j : Fin 3) :
    ((dressingWInvPoly p q r M t * dressingWPoly p q r M t -
      (Polynomial.X : ℂ[X]) ^ (2 * M) • (1 : Matrix (Fin 3) (Fin 3) ℂ[X])) i j).natDegree ≤
      M - 1 := by
  have hUV : dressingWInvPoly p q r M t * dressingWPoly p q r M t =
      ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
        (Polynomial.X : ℂ[X]) ^ ((M - a) + (M - b)) •
          (dressingWInv p q r a t * dressingW p q r b t).map Polynomial.C := by
    dsimp only [dressingWInvPoly, dressingWPoly]
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_map_C_mul_smul_map_C, ← pow_add]
  rw [hUV, prod_sum_split_range M M M le_rfl le_rfl]
  have hmain : (∑ m ∈ Finset.range (M + 1), ∑ a ∈ Finset.range (m + 1),
      (Polynomial.X : ℂ[X]) ^ (M - a + (M - (m - a))) •
        (dressingWInv p q r a t * dressingW p q r (m - a) t).map Polynomial.C) =
      (Polynomial.X : ℂ[X]) ^ (2 * M) • (1 : Matrix (Fin 3) (Fin 3) ℂ[X]) := by
    have hcongr : ∀ m ∈ Finset.range (M + 1),
        (∑ a ∈ Finset.range (m + 1), (Polynomial.X : ℂ[X]) ^ (M - a + (M - (m - a))) •
          (dressingWInv p q r a t * dressingW p q r (m - a) t).map Polynomial.C) =
        if m = 0 then (Polynomial.X : ℂ[X]) ^ (2 * M) • (1 : Matrix (Fin 3) (Fin 3) ℂ[X])
        else 0 := fun m hm ↦ by
      have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hterm : ∀ a ∈ Finset.range (m + 1),
          (Polynomial.X : ℂ[X]) ^ (M - a + (M - (m - a))) •
            (dressingWInv p q r a t * dressingW p q r (m - a) t).map Polynomial.C =
          (Polynomial.X : ℂ[X]) ^ (2 * M - m) •
            (dressingWInv p q r a t * dressingW p q r (m - a) t).map Polynomial.C := fun a ha ↦ by
        have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha); congr 2; omega
      rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, mat_map_sum, dressingWInv_mul_dressingW]
      split_ifs with hz
      · subst hz; simp [two_mul]
      · simp
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' (Finset.range (M + 1)) 0]; simp
  rw [hmain, add_sub_cancel_left]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  refine natDeg_sum _ _ (M - 1) fun ⟨a, b⟩ hab ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
  rw [mul_comm]; exact (natDeg_C_X_pow_le _ _).trans (by omega)

private lemma laxVkPoly_mul_dressingWPoly_deg (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ)
    {n k : ℕ} (hk : k ≤ n) (t : ℝ) (i j : Fin 3) :
    ((laxVkPoly p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) k t *
        dressingWPoly p q r (n + 2) t -
      (Polynomial.X : ℂ[X]) ^ (k + 1) •
        (dressingWPoly p q r (n + 2) t * (-matrixJ).map Polynomial.C)) i j).natDegree ≤ n + 1 := by
  let M := n + 2
  rw [laxVkPoly_canonical_eq_sum]
  have hLV : (∑ u ∈ Finset.range (k + 2), (Polynomial.X : ℂ[X]) ^ (k + 1 - u) •
        (canonicalV0Coeff p q r u t).map Polynomial.C) * dressingWPoly p q r M t =
      ∑ u ∈ Finset.range (k + 2), ∑ b ∈ Finset.range (M + 1),
        (Polynomial.X : ℂ[X]) ^ ((k + 1 - u) + (M - b)) •
          (canonicalV0Coeff p q r u t * dressingW p q r b t).map Polynomial.C := by
    dsimp only [dressingWPoly]
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_map_C_mul_smul_map_C, ← pow_add]
  have hVJ : (Polynomial.X : ℂ[X]) ^ (k + 1) •
        (dressingWPoly p q r M t * (-matrixJ).map Polynomial.C) =
      ∑ m ∈ Finset.range (M + 1), (Polynomial.X : ℂ[X]) ^ (k + 1 + (M - m)) •
        (dressingW p q r m t * (-matrixJ)).map Polynomial.C := by
    dsimp only [dressingWPoly]; rw [Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.smul_mul, ← smul_assoc, smul_eq_mul, mat_map_mul, ← pow_add]
  rw [hLV, prod_sum_split_range (k + 1) M (k + 1) le_rfl (by omega), hVJ]
  have hVJ_split : ∑ m ∈ Finset.range (M + 1), (Polynomial.X : ℂ[X]) ^ (k + 1 + (M - m)) •
        (dressingW p q r m t * (-matrixJ)).map Polynomial.C =
      (∑ m ∈ Finset.range (k + 2), (Polynomial.X : ℂ[X]) ^ (k + 1 + (M - m)) •
        (dressingW p q r m t * (-matrixJ)).map Polynomial.C) +
      (∑ m ∈ (Finset.range (M + 1)).filter (fun m ↦ k + 1 < m),
        (Polynomial.X : ℂ[X]) ^ (k + 1 + (M - m)) •
          (dressingW p q r m t * (-matrixJ)).map Polynomial.C) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (M + 1)) (fun m ↦ m ≤ k + 1)]
    congr 1
    · congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
    · congr 1; ext m; simp only [Finset.mem_filter, not_le]
  have hmatch : (∑ m ∈ Finset.range (k + 2), ∑ u ∈ Finset.range (m + 1),
        (Polynomial.X : ℂ[X]) ^ (k + 1 - u + (M - (m - u))) •
          (canonicalV0Coeff p q r u t * dressingW p q r (m - u) t).map Polynomial.C) =
      ∑ m ∈ Finset.range (k + 2), (Polynomial.X : ℂ[X]) ^ (k + 1 + (M - m)) •
        (dressingW p q r m t * (-matrixJ)).map Polynomial.C := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hterm : ∀ u ∈ Finset.range (m + 1),
        (Polynomial.X : ℂ[X]) ^ (k + 1 - u + (M - (m - u))) •
          (canonicalV0Coeff p q r u t * dressingW p q r (m - u) t).map Polynomial.C =
        (Polynomial.X : ℂ[X]) ^ (k + 1 + (M - m)) •
          (canonicalV0Coeff p q r u t * dressingW p q r (m - u) t).map Polynomial.C := fun u hu ↦ by
      have hum : u ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu); congr 2; omega
    rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, mat_map_sum, canonicalV0Coeff_mul_dressingW]
  rw [hVJ_split, hmatch, add_sub_add_left_eq_sub]
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  refine natDeg_sub (natDeg_sum _ _ (n + 1) fun ⟨u, b⟩ hub ↦ ?_)
    (natDeg_sum _ _ (n + 1) fun m hm ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hub
    rw [mul_comm]; exact (natDeg_C_X_pow_le _ _).trans (by omega)
  · simp only [Finset.mem_filter, Finset.mem_range] at hm
    rw [mul_comm]; exact (natDeg_C_X_pow_le _ _).trans (by omega)

private lemma monodromyPoly_shifted_conj_deg (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ)
    {n : ℕ} (hn : n ≥ 1) (c : ℕ → ℂ) (t : ℝ) (i j : Fin 3) :
    let M := n + 2
    let P := monodromyLeadingPoly n c
    let M' : Matrix (Fin 3) (Fin 3) ℂ[X] :=
      monodromyPoly p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t -
        (Polynomial.C (1 / 3 : ℂ) * P) • 1
    let D₀ : Matrix (Fin 3) (Fin 3) ℂ[X] :=
      P • (-matrixJ).map Polynomial.C + (matrixJn n c).map Polynomial.C -
        (Polynomial.C (1 / 3 : ℂ) * P) • 1
    ((dressingWInvPoly p q r M t * M' * dressingWPoly p q r M t -
      (Polynomial.X : ℂ[X]) ^ (2 * M) • D₀) i j).natDegree ≤ 2 * M - 1 := by
  intro M P M' D₀
  have hM_eq : monodromyPoly p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t =
      laxVkPoly p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n t +
        (∑ k ∈ Finset.Icc 1 n, Polynomial.C (c k) •
          laxVkPoly p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) (n - k) t) +
        (matrixJn n c).map Polynomial.C := by
    rw [monodromyPoly_def]
    have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp; omega), Nat.sub_self]; abel
  let V := dressingWPoly p q r M t
  let U := dressingWInvPoly p q r M t
  have hMV_deg : ∀ r' s' : Fin 3,
      ((monodromyPoly p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t * V -
        (P • (V * (-matrixJ).map Polynomial.C) +
          (Polynomial.X : ℂ[X]) ^ M • (matrixJn n c).map Polynomial.C)) r' s').natDegree ≤
        M - 1 := fun r' s' ↦ by
    have hP_Icc : P = Polynomial.X ^ (n + 1) +
        ∑ k ∈ Finset.Icc 1 n, Polynomial.C (c k) * Polynomial.X ^ (n - k + 1) := by
      dsimp only [P, monodromyLeadingPoly]; congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      rw [show n + 1 - k = n - k + 1 by omega]
    have hsplit : monodromyPoly p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t *
        V - (P • (V * (-matrixJ).map Polynomial.C) +
          (Polynomial.X : ℂ[X]) ^ M • (matrixJn n c).map Polynomial.C) =
        (laxVkPoly p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n t * V -
          (Polynomial.X : ℂ[X]) ^ (n + 1) • (V * (-matrixJ).map Polynomial.C)) +
        (∑ k ∈ Finset.Icc 1 n, Polynomial.C (c k) •
          (laxVkPoly p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) (n - k) t * V -
            (Polynomial.X : ℂ[X]) ^ (n - k + 1) • (V * (-matrixJ).map Polynomial.C))) +
        ((matrixJn n c).map Polynomial.C * V -
          (Polynomial.X : ℂ[X]) ^ M • (matrixJn n c).map Polynomial.C) := by
      rw [hM_eq, hP_Icc, Matrix.add_mul, Matrix.add_mul, Finset.sum_mul, add_smul, Finset.sum_smul]
      simp only [Matrix.smul_mul, mul_smul, smul_sub, Finset.sum_sub_distrib]
      abel
    have hJV : (matrixJn n c).map Polynomial.C * V -
        (Polynomial.X : ℂ[X]) ^ M • (matrixJn n c).map Polynomial.C =
        ∑ b ∈ Finset.range M, (Polynomial.X : ℂ[X]) ^ (M - (b + 1)) •
          (matrixJn n c * dressingW p q r (b + 1) t).map Polynomial.C := by
      dsimp only [V, dressingWPoly]
      rw [Finset.mul_sum, Finset.sum_range_succ', Nat.sub_zero, dressingW_zero, Matrix.mul_smul,
        Matrix.map_one Polynomial.C (by simp) (by simp), Matrix.mul_one, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.mul_smul, mat_map_mul]
    rw [hsplit, hJV]
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    refine natDeg_add (natDeg_add
      ((laxVkPoly_mul_dressingWPoly_deg p q r le_rfl t r' s').trans (by omega))
      (natDeg_sum _ _ (M - 1) fun k _ ↦ natDeg_C_mul_le _
        ((laxVkPoly_mul_dressingWPoly_deg p q r (Nat.sub_le n k) t r' s').trans (by omega))))
      (natDeg_sum _ _ (M - 1) fun b hb ↦ by
        rw [Finset.mem_range] at hb; rw [mul_comm]; exact (natDeg_C_X_pow_le _ _).trans (by omega))
  have hU_deg : ∀ r' s' : Fin 3, (U r' s').natDegree ≤ M := fun r' s' ↦ by
    dsimp only [U, dressingWInvPoly]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    exact natDeg_sum _ _ M fun a _ ↦
      by rw [mul_comm]; exact (natDeg_C_X_pow_le _ _).trans (Nat.sub_le M a)
  have hUsub_deg : ∀ r' s' : Fin 3,
      ((U - (Polynomial.X : ℂ[X]) ^ M • (1 : Matrix (Fin 3) (Fin 3) ℂ[X])) r' s').natDegree ≤
        M - 1 := fun r' s' ↦ by
    have hU0 : U - (Polynomial.X : ℂ[X]) ^ M • (1 : Matrix (Fin 3) (Fin 3) ℂ[X]) =
        ∑ a ∈ Finset.range M, (Polynomial.X : ℂ[X]) ^ (M - (a + 1)) •
          (dressingWInv p q r (a + 1) t).map Polynomial.C := by
      dsimp only [U, dressingWInvPoly]
      rw [Finset.sum_range_succ', Nat.sub_zero, dressingWInv_zero,
        Matrix.map_one Polynomial.C (by simp) (by simp), add_sub_cancel_right]
    rw [hU0]; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    exact natDeg_sum _ _ (M - 1) fun a ha ↦ by
      rw [Finset.mem_range] at ha; rw [mul_comm]; exact (natDeg_C_X_pow_le _ _).trans (by omega)
  have hP_deg : P.natDegree ≤ n + 1 := by
    dsimp only [P, monodromyLeadingPoly]
    exact natDeg_add (Polynomial.natDegree_X_pow_le _)
      (natDeg_sum _ _ (n + 1) fun k _ ↦ (natDeg_C_X_pow_le _ _).trans (Nat.sub_le _ _))
  have hR1_deg := dressingWInvPoly_mul_dressingWPoly_deg p q r (by omega : M ≥ 1) t
  let Mpoly := monodromyPoly p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t
  let E1 := Mpoly * V - (P • (V * (-matrixJ).map Polynomial.C) +
      (Polynomial.X : ℂ[X]) ^ M • (matrixJn n c).map Polynomial.C)
  let R1 := U * V - (Polynomial.X : ℂ[X]) ^ (2 * M) • (1 : Matrix (Fin 3) (Fin 3) ℂ[X])
  let E2 := U - (Polynomial.X : ℂ[X]) ^ M • (1 : Matrix (Fin 3) (Fin 3) ℂ[X])
  have hdecomp : U * M' * V - (Polynomial.X : ℂ[X]) ^ (2 * M) • D₀ =
      U * E1 + P • (R1 * (-matrixJ).map Polynomial.C) +
        (Polynomial.X : ℂ[X]) ^ M • (E2 * (matrixJn n c).map Polynomial.C) -
        (Polynomial.C (1 / 3 : ℂ) * P) • R1 := by
    have hX : (Polynomial.X : ℂ[X]) ^ (2 * M) = Polynomial.X ^ M * Polynomial.X ^ M := by
      rw [← pow_add]; congr 1; omega
    have hMV : Mpoly * V = P • (V * (-matrixJ).map Polynomial.C) +
        (Polynomial.X : ℂ[X]) ^ M • (matrixJn n c).map Polynomial.C + E1 := by
      dsimp only [E1]; abel
    have hUV : U * V = (Polynomial.X : ℂ[X]) ^ (2 * M) •
        (1 : Matrix (Fin 3) (Fin 3) ℂ[X]) + R1 := by
      dsimp only [R1]; abel
    have hU : U = (Polynomial.X : ℂ[X]) ^ M • (1 : Matrix (Fin 3) (Fin 3) ℂ[X]) + E2 := by
      dsimp only [E2]; abel
    have h1 : U * (P • (V * (-matrixJ).map Polynomial.C)) =
        (Polynomial.X : ℂ[X]) ^ (2 * M) • (P • (-matrixJ).map Polynomial.C) +
          P • (R1 * (-matrixJ).map Polynomial.C) := by
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, hUV, Matrix.add_mul, Matrix.smul_mul,
        Matrix.one_mul, smul_add, smul_comm P ((Polynomial.X : ℂ[X]) ^ (2 * M))]
    have h2 : U * ((Polynomial.X : ℂ[X]) ^ M • (matrixJn n c).map Polynomial.C) =
        (Polynomial.X : ℂ[X]) ^ (2 * M) • (matrixJn n c).map Polynomial.C +
          (Polynomial.X : ℂ[X]) ^ M • (E2 * (matrixJn n c).map Polynomial.C) := by
      calc U * ((Polynomial.X : ℂ[X]) ^ M • (matrixJn n c).map Polynomial.C)
          = (Polynomial.X : ℂ[X]) ^ M • (U * (matrixJn n c).map Polynomial.C) :=
            Matrix.mul_smul _ _ _
        _ = (Polynomial.X : ℂ[X]) ^ M • (((Polynomial.X : ℂ[X]) ^ M • 1 + E2) *
              (matrixJn n c).map Polynomial.C) := by rw [← hU]
        _ = (Polynomial.X : ℂ[X]) ^ M • ((Polynomial.X : ℂ[X]) ^ M •
              (matrixJn n c).map Polynomial.C + E2 * (matrixJn n c).map Polynomial.C) := by
            rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
        _ = _ := by rw [smul_add, smul_smul, ← hX]
    have h3 : U * ((Polynomial.C (1 / 3 : ℂ) * P) • (1 : Matrix (Fin 3) (Fin 3) ℂ[X])) * V =
        (Polynomial.X : ℂ[X]) ^ (2 * M) • ((Polynomial.C (1 / 3 : ℂ) * P) • 1) +
          (Polynomial.C (1 / 3 : ℂ) * P) • R1 := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUV, smul_add,
        smul_comm (Polynomial.C (1 / 3 : ℂ) * P) ((Polynomial.X : ℂ[X]) ^ (2 * M))]
    have hD₀_smul : (Polynomial.X : ℂ[X]) ^ (2 * M) • D₀ =
        (Polynomial.X : ℂ[X]) ^ (2 * M) • (P • (-matrixJ).map Polynomial.C) +
          (Polynomial.X : ℂ[X]) ^ (2 * M) • (matrixJn n c).map Polynomial.C -
          (Polynomial.X : ℂ[X]) ^ (2 * M) • ((Polynomial.C (1 / 3 : ℂ) * P) •
            (1 : Matrix (Fin 3) (Fin 3) ℂ[X])) := by
      dsimp only [D₀]; rw [smul_sub, smul_add]
    dsimp only [M']
    change U * (Mpoly - (Polynomial.C (1 / 3 : ℂ) * P) • 1) * V - _ = _
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc U Mpoly V, hMV,
      Matrix.mul_add, Matrix.mul_add, h1, h2, h3, hD₀_smul]
    abel
  rw [hdecomp]; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.map_apply, smul_eq_mul]
  refine natDeg_sub (natDeg_add (natDeg_add
    (natDeg_sum _ _ (2 * M - 1) fun k _ ↦
      (natDeg_mul (hU_deg i k) (hMV_deg k j)).trans (by omega))
    ((natDeg_mul hP_deg (natDeg_sum _ _ (M - 1) fun k _ ↦
      (natDeg_mul (hR1_deg i k) (natDeg_C_le _)).trans (by omega))).trans (by omega)))
    ((natDeg_mul (Polynomial.natDegree_X_pow_le M) (natDeg_sum _ _ (M - 1) fun k _ ↦
      (natDeg_mul (hUsub_deg i k) (natDeg_C_le _)).trans (by omega))).trans (by omega)))
    ((natDeg_mul (natDeg_C_mul_le _ hP_deg) (hR1_deg i j)).trans (by omega))

private lemma poly_coeff_deg_bound_from_det {M n : ℕ} (hM : M = n + 2) {G g a b : ℂ[X]}
    (hG : G = Polynomial.X ^ (6 * M) + g) (hg : g.natDegree ≤ 5 * M - 1)
    (hb : b.natDegree ≤ n + 1) (hr : (G * a - Polynomial.X ^ (6 * M) * b).natDegree ≤ 6 * M + n) :
    (a - b).natDegree ≤ n := by
  have hrew : Polynomial.X ^ (6 * M) * (a - b) = (G * a - Polynomial.X ^ (6 * M) * b) - g * a := by
    rw [hG]; ring
  have ha_le : a.natDegree ≤ n + 1 := by
    by_contra hgt
    have hlt : n + 1 < a.natDegree := Nat.lt_of_not_le hgt
    have hblt : b.natDegree < a.natDegree := lt_of_le_of_lt hb hlt
    have hab_deg : (a - b).natDegree = a.natDegree := by
      refine le_antisymm (natDeg_sub le_rfl (le_of_lt hblt)) ?_
      by_contra hlt2
      have hbad : a.natDegree < a.natDegree := by
        conv_lhs => rw [← sub_add_cancel a b]
        exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt (Nat.lt_of_not_le hlt2) hblt)
      exact Nat.lt_irrefl _ hbad
    have hne : a - b ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hab_deg; omega
    have hlhs : (Polynomial.X ^ (6 * M) * (a - b)).natDegree = 6 * M + a.natDegree := by
      rw [(Polynomial.monic_X_pow (6 * M)).natDegree_mul' hne, Polynomial.natDegree_X_pow, hab_deg]
    have hrhs : ((G * a - Polynomial.X ^ (6 * M) * b) - g * a).natDegree < 6 * M + a.natDegree :=
      (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt (lt_of_le_of_lt hr (by omega))
        ((natDeg_mul hg le_rfl).trans_lt (by omega)))
    rw [← hrew, hlhs] at hrhs; exact Nat.lt_irrefl _ hrhs
  have hprod : (Polynomial.X ^ (6 * M) * (a - b)).natDegree ≤ 6 * M + n := by
    rw [hrew]; exact natDeg_sub hr ((natDeg_mul hg ha_le).trans (by omega))
  by_cases h0 : a - b = 0
  · simp [h0]
  · rw [(Polynomial.monic_X_pow (6 * M)).natDegree_mul' h0, Polynomial.natDegree_X_pow] at hprod
    omega

private lemma coeff_linear_natDeg_le {l c : ℂ[X]} {dl dc : ℕ}
    (hl : l.natDegree ≤ dl) (hc : c.natDegree ≤ dc) (e : ℕ) :
    ((Polynomial.C l * Polynomial.X + Polynomial.C c).coeff e).natDegree ≤ max dl dc := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  split_ifs
  · exact natDeg_add (hl.trans (le_max_left dl dc)) (hc.trans (le_max_right dl dc))
  · rw [add_zero]; exact hl.trans (le_max_left dl dc)
  · rw [zero_add]; exact hc.trans (le_max_right dl dc)
  · simp

private lemma coeff_mul3_natDeg_le {p q r : (ℂ[X])[X]} {dp dq dr : ℕ}
    (hp : ∀ e, (p.coeff e).natDegree ≤ dp) (hq : ∀ e, (q.coeff e).natDegree ≤ dq)
    (hr : ∀ e, (r.coeff e).natDegree ≤ dr) (d : ℕ) :
    ((p * q * r).coeff d).natDegree ≤ dp + dq + dr := by
  rw [Polynomial.coeff_mul]
  refine natDeg_sum _ _ (dp + dq + dr) fun x _ ↦ ?_
  rw [Polynomial.coeff_mul, Finset.sum_mul]
  exact natDeg_sum _ _ (dp + dq + dr) fun y _ ↦ natDeg_mul3 (hp y.1) (hq y.2) (hr x.2)

private lemma det_add_pert_coeff_sub_natDeg_le {M n : ℕ} (hM : M = n + 2)
    (L₀ ΔL C₀ ΔC : Fin 3 → Fin 3 → ℂ[X])
    (hL₀ : ∀ i j, (L₀ i j).natDegree ≤ 2 * M)
    (hC₀_0 : ∀ j, (C₀ 0 j).natDegree ≤ 2 * M + n + 1)
    (hC₀_1 : ∀ j, (C₀ 1 j).natDegree ≤ 2 * M) (hC₀_2 : ∀ j, (C₀ 2 j).natDegree ≤ 2 * M)
    (hΔL : ∀ i j, (ΔL i j).natDegree ≤ M - 1) (hΔC : ∀ i j, (ΔC i j).natDegree ≤ 2 * M - 1) :
    let H : Matrix (Fin 3) (Fin 3) (ℂ[X])[X] :=
      Matrix.of fun i j ↦ Polynomial.C (L₀ i j + ΔL i j) * Polynomial.X +
        Polynomial.C (C₀ i j + ΔC i j)
    let K : Matrix (Fin 3) (Fin 3) (ℂ[X])[X] :=
      Matrix.of fun i j ↦ Polynomial.C (L₀ i j) * Polynomial.X + Polynomial.C (C₀ i j)
    ∀ d : ℕ, (H.det.coeff d - K.det.coeff d).natDegree ≤ 6 * M + n := by
  intro H K d
  have hL : ∀ i j, (L₀ i j + ΔL i j).natDegree ≤ 2 * M := fun i j ↦
    natDeg_add (hL₀ i j) ((hΔL i j).trans (by omega))
  have hH0 : ∀ j e, ((H 0 j).coeff e).natDegree ≤ 2 * M + n + 1 := fun j e ↦
    (coeff_linear_natDeg_le (hL 0 j) (natDeg_add (hC₀_0 j)
      ((hΔC 0 j).trans (by omega))) e).trans (by simp; omega)
  have hH1 : ∀ j e, ((H 1 j).coeff e).natDegree ≤ 2 * M := fun j e ↦
    (coeff_linear_natDeg_le (hL 1 j) (natDeg_add (hC₀_1 j)
      ((hΔC 1 j).trans (by omega))) e).trans (by simp)
  have hH2 : ∀ j e, ((H 2 j).coeff e).natDegree ≤ 2 * M := fun j e ↦
    (coeff_linear_natDeg_le (hL 2 j) (natDeg_add (hC₀_2 j)
      ((hΔC 2 j).trans (by omega))) e).trans (by simp)
  have hK0 : ∀ j e, ((K 0 j).coeff e).natDegree ≤ 2 * M + n + 1 := fun j e ↦
    (coeff_linear_natDeg_le (hL₀ 0 j) (hC₀_0 j) e).trans (by simp; omega)
  have hK1 : ∀ j e, ((K 1 j).coeff e).natDegree ≤ 2 * M := fun j e ↦
    (coeff_linear_natDeg_le (hL₀ 1 j) (hC₀_1 j) e).trans (by simp)
  have hD : ∀ i j e, ((H i j - K i j).coeff e).natDegree ≤ 2 * M - 1 := fun i j e ↦ by
    have hsub : H i j - K i j = Polynomial.C (ΔL i j) * Polynomial.X + Polynomial.C (ΔC i j) := by
      dsimp only [H, K]; simp [map_add]; ring
    rw [hsub]
    exact (coeff_linear_natDeg_le (hΔL i j) (hΔC i j) e).trans (by simp; omega)
  have htrp : ∀ j₀ j₁ j₂ : Fin 3,
      ((H 0 j₀ * H 1 j₁ * H 2 j₂).coeff d - (K 0 j₀ * K 1 j₁ * K 2 j₂).coeff d).natDegree ≤
        6 * M + n := fun j₀ j₁ j₂ ↦ by
    have hsplit : H 0 j₀ * H 1 j₁ * H 2 j₂ - K 0 j₀ * K 1 j₁ * K 2 j₂ =
        (H 0 j₀ - K 0 j₀) * H 1 j₁ * H 2 j₂ + K 0 j₀ * (H 1 j₁ - K 1 j₁) * H 2 j₂ +
          K 0 j₀ * K 1 j₁ * (H 2 j₂ - K 2 j₂) := by ring
    rw [← Polynomial.coeff_sub, hsplit, Polynomial.coeff_add, Polynomial.coeff_add]
    exact natDeg_add (natDeg_add
      ((coeff_mul3_natDeg_le (hD 0 j₀) (hH1 j₁) (hH2 j₂) d).trans (by omega))
      ((coeff_mul3_natDeg_le (hK0 j₀) (hD 1 j₁) (hH2 j₂) d).trans (by omega)))
      ((coeff_mul3_natDeg_le (hK0 j₀) (hK1 j₁) (hD 2 j₂) d).trans (by omega))
  rw [Matrix.det_fin_three H, Matrix.det_fin_three K]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub]
  rw [show ∀ a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : ℂ[X],
      (a1 - a2 - a3 + a4 + a5 - a6) - (b1 - b2 - b3 + b4 + b5 - b6) =
      (a1 - b1) - (a2 - b2) - (a3 - b3) + (a4 - b4) + (a5 - b5) - (a6 - b6) from
    fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ by ring]
  exact natDeg_sub (natDeg_add (natDeg_add (natDeg_sub (natDeg_sub (htrp 0 1 2) (htrp 0 2 1))
    (htrp 1 0 2)) (htrp 1 2 0)) (htrp 2 0 1)) (htrp 2 1 0)

private lemma cubic_coeff {R : Type*} [CommRing R] (b c d : R) :
    let f : R[X] := Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X ^ 2 +
      Polynomial.C c * Polynomial.X + Polynomial.C d
    f.coeff 3 = 1 ∧ f.coeff 2 = b ∧ f.coeff 1 = c ∧ f.coeff 0 = d := by
  intro f; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [f, Polynomial.coeff_X_pow]

/-- Exact `\lambda^{n+1}` asymptotics of the shifted cubic coefficients `a_2, a_1, a_0` of
`(monodromyPoly ...).charpoly.comp (X + C shift)`, where `shift = (1/3) monodromyLeadingPoly`. -/
theorem monodromyShiftedCubic_coeffs (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ)
    {n : ℕ} (hn : n ≥ 1) (c : ℕ → ℂ) (t : ℝ) :
    let P := monodromyLeadingPoly n c
    let shift := Polynomial.C (1 / 3 : ℂ) * P
    let A := monodromyCurveA p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t
    let B := monodromyCurveB p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t
    let a2 := 3 * shift
    let a1 := 3 * shift ^ 2 + A
    let a0 := shift ^ 3 + A * shift + B
    let s := c (n + 1) + c (n + 2)
    let d := c (n + 1) * c (n + 2) - c (n + 3) * c (n + 4)
    (a2 - Polynomial.X ^ (n + 1)).natDegree ≤ n ∧
      (a1 - Polynomial.C (-s) * Polynomial.X ^ (n + 1)).natDegree ≤ n ∧
      (a0 - Polynomial.C d * Polynomial.X ^ (n + 1)).natDegree ≤ n := by
  let M := n + 2
  let P := monodromyLeadingPoly n c
  let shift := Polynomial.C (1 / 3 : ℂ) * P
  let Mpoly := monodromyPoly p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t
  let M' : Matrix (Fin 3) (Fin 3) ℂ[X] := Mpoly - shift • 1
  let D₀ : Matrix (Fin 3) (Fin 3) ℂ[X] :=
    P • (-matrixJ).map Polynomial.C + (matrixJn n c).map Polynomial.C - shift • 1
  let U := dressingWInvPoly p q r M t
  let V := dressingWPoly p q r M t
  have hM'_ch : M'.charpoly =
      Polynomial.X ^ 3 + Polynomial.C (3 * shift) * Polynomial.X ^ 2 +
        Polynomial.C (3 * shift ^ 2 + monodromyCurveA p q (canonicalH p q r)
          (canonicalG p q r) (canonicalF p q r) n c t) * Polynomial.X +
        Polynomial.C (shift ^ 3 + monodromyCurveA p q (canonicalH p q r)
          (canonicalG p q r) (canonicalF p q r) n c t * shift +
          monodromyCurveB p q (canonicalH p q r) (canonicalG p q r)
            (canonicalF p q r) n c t) := by
    have hch : M'.charpoly = Mpoly.charpoly.comp (Polynomial.X + Polynomial.C shift) := by
      have hsc : M' = Mpoly - Matrix.scalar (Fin 3) shift := by
        dsimp only [M']; rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
      rw [hsc]; exact Matrix.charpoly_sub_scalar Mpoly shift
    rw [hch, charpoly_monodromyPoly_eq]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.C_comp, map_add, map_mul, map_pow, map_ofNat]
    ring
  have hM'_c : M'.charpoly.coeff 2 = 3 * shift ∧
      M'.charpoly.coeff 1 = 3 * shift ^ 2 + monodromyCurveA p q (canonicalH p q r)
        (canonicalG p q r) (canonicalF p q r) n c t ∧
      M'.charpoly.coeff 0 = shift ^ 3 + monodromyCurveA p q (canonicalH p q r)
        (canonicalG p q r) (canonicalF p q r) n c t * shift +
        monodromyCurveB p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t := by
    rw [hM'_ch]
    have hc := cubic_coeff (3 * shift)
      (3 * shift ^ 2 + monodromyCurveA p q (canonicalH p q r) (canonicalG p q r)
        (canonicalF p q r) n c t)
      (shift ^ 3 + monodromyCurveA p q (canonicalH p q r) (canonicalG p q r)
        (canonicalF p q r) n c t * shift + monodromyCurveB p q (canonicalH p q r)
        (canonicalG p q r) (canonicalF p q r) n c t)
    exact ⟨hc.2.1, hc.2.2.1, hc.2.2.2⟩
  let R1 := U * V - (Polynomial.X : ℂ[X]) ^ (2 * M) • (1 : Matrix (Fin 3) (Fin 3) ℂ[X])
  let E' := U * M' * V - (Polynomial.X : ℂ[X]) ^ (2 * M) • D₀
  have hR1_deg := dressingWInvPoly_mul_dressingWPoly_deg p q r (by omega : M ≥ 1) t
  have hE'_deg := monodromyPoly_shifted_conj_deg p q r hn c t
  let G : ℂ[X] := (U * V).det
  have hg_deg : (G - Polynomial.X ^ (6 * M)).natDegree ≤ 5 * M - 1 := by
    have hUV : U * V = (Polynomial.X : ℂ[X]) ^ (2 * M) •
        (1 : Matrix (Fin 3) (Fin 3) ℂ[X]) + R1 := by
      simp [R1]
    have hd : ∀ k, (Polynomial.X ^ (2 * M) + R1 k k).natDegree ≤ 2 * M := fun k ↦
      natDeg_add (Polynomial.natDegree_X_pow_le _) ((hR1_deg k k).trans (by omega))
    have hX6 : (Polynomial.X : ℂ[X]) ^ (6 * M) = Polynomial.X ^ (2 * M) * Polynomial.X ^ (2 * M) *
        Polynomial.X ^ (2 * M) := by rw [← pow_add, ← pow_add]; congr 1; omega
    have hdiag_sub : ((Polynomial.X ^ (2 * M) + R1 0 0) * (Polynomial.X ^ (2 * M) + R1 1 1) *
        (Polynomial.X ^ (2 * M) + R1 2 2) - Polynomial.X ^ (6 * M)).natDegree ≤ 5 * M - 1 := by
      rw [show (Polynomial.X ^ (2 * M) + R1 0 0) * (Polynomial.X ^ (2 * M) + R1 1 1) *
            (Polynomial.X ^ (2 * M) + R1 2 2) - Polynomial.X ^ (6 * M) =
          R1 0 0 * (Polynomial.X ^ (2 * M) + R1 1 1) * (Polynomial.X ^ (2 * M) + R1 2 2) +
            Polynomial.X ^ (2 * M) * R1 1 1 * (Polynomial.X ^ (2 * M) + R1 2 2) +
            Polynomial.X ^ (2 * M) * Polynomial.X ^ (2 * M) * R1 2 2 by rw [hX6]; ring]
      exact natDeg_add (natDeg_add ((natDeg_mul3 (hR1_deg 0 0) (hd 1) (hd 2)).trans (by omega))
        ((natDeg_mul3 (Polynomial.natDegree_X_pow_le _) (hR1_deg 1 1) (hd 2)).trans (by omega)))
        ((natDeg_mul3 (Polynomial.natDegree_X_pow_le _) (Polynomial.natDegree_X_pow_le _)
          (hR1_deg 2 2)).trans (by omega))
    have hdet : G - Polynomial.X ^ (6 * M) =
        ((Polynomial.X ^ (2 * M) + R1 0 0) * (Polynomial.X ^ (2 * M) + R1 1 1) *
          (Polynomial.X ^ (2 * M) + R1 2 2) - Polynomial.X ^ (6 * M)) -
        (Polynomial.X ^ (2 * M) + R1 0 0) * R1 1 2 * R1 2 1 -
        R1 0 1 * R1 1 0 * (Polynomial.X ^ (2 * M) + R1 2 2) + R1 0 1 * R1 1 2 * R1 2 0 +
        R1 0 2 * R1 1 0 * R1 2 1 - R1 0 2 * (Polynomial.X ^ (2 * M) + R1 1 1) * R1 2 0 := by
      dsimp only [G]; rw [hUV, Matrix.det_fin_three]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ite_true,
        Fin.isValue, Fin.reduceEq, ite_false, mul_one, mul_zero]; ring
    rw [hdet]
    exact natDeg_sub (natDeg_add (natDeg_add (natDeg_sub (natDeg_sub hdiag_sub
      ((natDeg_mul3 (hd 0) (hR1_deg 1 2) (hR1_deg 2 1)).trans (by omega)))
      ((natDeg_mul3 (hR1_deg 0 1) (hR1_deg 1 0) (hd 2)).trans (by omega)))
      ((natDeg_mul3 (hR1_deg 0 1) (hR1_deg 1 2) (hR1_deg 2 0)).trans (by omega)))
      ((natDeg_mul3 (hR1_deg 0 2) (hR1_deg 1 0) (hR1_deg 2 1)).trans (by omega)))
      ((natDeg_mul3 (hR1_deg 0 2) (hd 1) (hR1_deg 2 0)).trans (by omega))
  have hP_deg : P.natDegree ≤ n + 1 := by
    dsimp only [P, monodromyLeadingPoly]
    exact natDeg_add (Polynomial.natDegree_X_pow_le _)
      (natDeg_sum _ _ (n + 1) fun k _ ↦ (natDeg_C_X_pow_le _ _).trans (Nat.sub_le _ _))
  have hP_sub : (P - Polynomial.X ^ (n + 1)).natDegree ≤ n := by
    dsimp only [P, monodromyLeadingPoly]; rw [add_sub_cancel_left]
    exact natDeg_sum _ _ n fun k hk ↦
      (natDeg_C_X_pow_le _ _).trans (by have := (Finset.mem_Icc.mp hk).1; omega)
  have h23 : Polynomial.C (2 / 3 : ℂ) + Polynomial.C (1 / 3 : ℂ) = 1 := by
    rw [← map_add]; norm_num
  have hD₀_00 : D₀ 0 0 = -P - Polynomial.C (c (n + 1) + c (n + 2)) := by
    dsimp only [D₀, shift]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.neg_apply, Matrix.one_apply, smul_eq_mul, matrixJ_apply, matrixJn_apply,
      fin3_cases_zero, ite_true, map_add, map_sub, map_neg]
    linear_combination -P * h23
  have hD₀_off : D₀ 0 1 = 0 ∧ D₀ 0 2 = 0 ∧ D₀ 1 0 = 0 ∧ D₀ 2 0 = 0 := by
    dsimp only [D₀, shift]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [matrixJ_apply, matrixJn_apply, fin3_cases_one, fin3_cases_two]
  have hD₀_22 : D₀ 1 1 = Polynomial.C (c (n + 1)) ∧ D₀ 1 2 = Polynomial.C (c (n + 3)) ∧
      D₀ 2 1 = Polynomial.C (c (n + 4)) ∧ D₀ 2 2 = Polynomial.C (c (n + 2)) := by
    dsimp only [D₀, shift]
    have hC13 : (-Polynomial.C (-1 / 3 : ℂ) - Polynomial.C (1 / 3 : ℂ)) = 0 := by
      rw [← map_neg, ← map_sub]; norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.neg_apply, Matrix.one_apply, smul_eq_mul, matrixJ_apply, matrixJn_apply,
        fin3_cases_one, Fin.cases_zero, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
        mul_one, map_neg]
      linear_combination P * hC13
    · simp [matrixJ_apply, matrixJn_apply, fin3_cases_one, fin3_cases_two, fin2_cases_one]
    · simp [matrixJ_apply, matrixJn_apply, fin3_cases_one, fin3_cases_two, fin2_cases_one]
    · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.neg_apply, Matrix.one_apply, smul_eq_mul, matrixJ_apply, matrixJn_apply,
        fin3_cases_two, fin2_cases_one, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
        mul_one, map_neg]
      linear_combination P * hC13
  let L₀ : Fin 3 → Fin 3 → ℂ[X] := fun i j ↦ if i = j then Polynomial.X ^ (2 * M) else 0
  let C₀ : Fin 3 → Fin 3 → ℂ[X] := fun i j ↦ -(Polynomial.X ^ (2 * M) * D₀ i j)
  let Hmat : Matrix (Fin 3) (Fin 3) (ℂ[X])[X] :=
    U.map Polynomial.C * Matrix.charmatrix M' * V.map Polynomial.C
  let Kmat : Matrix (Fin 3) (Fin 3) (ℂ[X])[X] :=
    Matrix.of fun i j ↦ Polynomial.C (L₀ i j) * Polynomial.X + Polynomial.C (C₀ i j)
  have hH_eq : Hmat = Matrix.of fun i j ↦
      Polynomial.C (L₀ i j + R1 i j) * Polynomial.X + Polynomial.C (C₀ i j + (-E' i j)) := by
    have hUV_eq : ∀ i j, L₀ i j + R1 i j = (U * V) i j := fun i j ↦ by
      simp [L₀, R1, Matrix.one_apply, mul_ite]
    have hUMV_eq : ∀ i j, -(C₀ i j + (-E' i j)) = (U * M' * V) i j := fun i j ↦ by
      simp [C₀, E']
    have hch_eq : Matrix.charmatrix M' =
        (Polynomial.X : (ℂ[X])[X]) • (1 : Matrix (Fin 3) (Fin 3) (ℂ[X])[X]) -
          M'.map Polynomial.C := Matrix.ext fun r' s' ↦ by
      simp [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.one_apply]
    have hH_rew : Hmat = (Polynomial.X : (ℂ[X])[X]) • (U * V).map Polynomial.C -
        (U * M' * V).map Polynomial.C := by
      dsimp only [Hmat]
      rw [hch_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        mat_map_mul, mat_map_mul, mat_map_mul]
    refine Matrix.ext fun i j ↦ ?_
    rw [hH_rew]; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.of_apply, smul_eq_mul, ← hUV_eq i j, ← hUMV_eq i j, map_add, map_neg]; ring
  have hdetH : Hmat.det = Polynomial.C G * M'.charpoly := by
    dsimp only [Hmat, G]
    rw [Matrix.det_mul, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_mul, map_mul, Matrix.charpoly]; ring
  have hdetK : Kmat.det = Polynomial.C (Polynomial.X ^ (6 * M)) * D₀.charpoly := by
    have hK_eq : Kmat = Polynomial.C ((Polynomial.X : ℂ[X]) ^ (2 * M)) • Matrix.charmatrix D₀ :=
      Matrix.ext fun i j ↦ by
        simp only [Kmat, Matrix.of_apply, Matrix.smul_apply, Matrix.charmatrix_apply,
          Matrix.diagonal_apply, L₀, C₀, smul_eq_mul]
        split_ifs with hij
        · simp [mul_sub, hij]; ring
        · simp
    have hpow : ((Polynomial.X : ℂ[X]) ^ (2 * M)) ^ 3 = Polynomial.X ^ (6 * M) := by
      rw [← pow_mul]; congr 1; omega
    rw [hK_eq, Matrix.det_smul, Fintype.card_fin, ← map_pow, hpow, Matrix.charpoly]
  have hpert := det_add_pert_coeff_sub_natDeg_le (M := M) (n := n) rfl L₀ R1 C₀ (fun i j ↦ -E' i j)
    (fun i j ↦ by dsimp only [L₀]; split_ifs <;> simp)
    (fun j ↦ by
      have hD : (D₀ 0 j).natDegree ≤ n + 1 := by
        fin_cases j
        · change (D₀ 0 0).natDegree ≤ n + 1; rw [hD₀_00]
          exact natDeg_sub (by rw [Polynomial.natDegree_neg]; exact hP_deg)
            ((natDeg_C_le _).trans (by omega))
        · simp [hD₀_off.1]
        · simp [hD₀_off.2.1]
      dsimp only [C₀]; rw [Polynomial.natDegree_neg]
      exact (natDeg_mul (Polynomial.natDegree_X_pow_le _) hD).trans (by omega))
    (fun j ↦ by
      have hD : (D₀ 1 j).natDegree ≤ 0 := by
        fin_cases j <;> simp [hD₀_off.2.2.1, hD₀_22.1, hD₀_22.2.1]
      dsimp only [C₀]; rw [Polynomial.natDegree_neg]
      exact (natDeg_mul (Polynomial.natDegree_X_pow_le _) hD).trans (by omega))
    (fun j ↦ by
      have hD : (D₀ 2 j).natDegree ≤ 0 := by
        fin_cases j <;> simp [hD₀_off.2.2.2, hD₀_22.2.2.1, hD₀_22.2.2.2]
      dsimp only [C₀]; rw [Polynomial.natDegree_neg]
      exact (natDeg_mul (Polynomial.natDegree_X_pow_le _) hD).trans (by omega))
    hR1_deg (fun i j ↦ by rw [Polynomial.natDegree_neg]; exact hE'_deg i j)
  let s := c (n + 1) + c (n + 2)
  let d := c (n + 1) * c (n + 2) - c (n + 3) * c (n + 4)
  have hD₀_ch : D₀.charpoly =
      Polynomial.X ^ 3 + Polynomial.C P * Polynomial.X ^ 2 +
        Polynomial.C (Polynomial.C (-s) * P + Polynomial.C (d - s ^ 2)) * Polynomial.X +
        Polynomial.C (Polynomial.C d * P + Polynomial.C (s * d)) := by
    rw [charpoly_fin_three D₀]
    have htr : Matrix.trace D₀ = -P := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Fin.isValue, hD₀_00,
        hD₀_22.1, hD₀_22.2.2.2, map_add]; ring
    have hA_D : spectralCurveA D₀ = Polynomial.C (-s) * P + Polynomial.C (d - s ^ 2) := by
      rw [spectralCurveA_apply, hD₀_00, hD₀_off.1, hD₀_off.2.1, hD₀_off.2.2.1, hD₀_off.2.2.2,
        hD₀_22.1, hD₀_22.2.1, hD₀_22.2.2.1, hD₀_22.2.2.2]
      simp only [s, d, map_neg, map_add, map_sub, map_mul, map_pow]; ring
    have hB_D : spectralCurveB D₀ = Polynomial.C d * P + Polynomial.C (s * d) := by
      rw [spectralCurveB_apply, Matrix.det_fin_three, hD₀_00, hD₀_off.1, hD₀_off.2.1,
        hD₀_off.2.2.1, hD₀_off.2.2.2, hD₀_22.1, hD₀_22.2.1, hD₀_22.2.2.1, hD₀_22.2.2.2]
      simp only [s, d, map_add, map_sub, map_mul]; ring
    rw [htr, hA_D, hB_D]; simp
  have hDc : D₀.charpoly.coeff 2 = P ∧
      D₀.charpoly.coeff 1 = Polynomial.C (-s) * P + Polynomial.C (d - s ^ 2) ∧
      D₀.charpoly.coeff 0 = Polynomial.C d * P + Polynomial.C (s * d) := by
    rw [hD₀_ch]; have hc := cubic_coeff P (Polynomial.C (-s) * P + Polynomial.C (d - s ^ 2))
      (Polynomial.C d * P + Polynomial.C (s * d))
    exact ⟨hc.2.1, hc.2.2.1, hc.2.2.2⟩
  have hG_eq : G = Polynomial.X ^ (6 * M) + (G - Polynomial.X ^ (6 * M)) := by ring
  have hdiff_deg : ∀ k ≤ 2,
      (M'.charpoly.coeff k - D₀.charpoly.coeff k).natDegree ≤ n := fun k hk ↦ by
    have hpert_k := hpert k
    rw [← hH_eq, hdetH, hdetK, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul] at hpert_k
    refine poly_coeff_deg_bound_from_det (M := M) (n := n) rfl hG_eq hg_deg ?_ hpert_k
    interval_cases k
    · rw [hDc.2.2]; exact natDeg_add (natDeg_C_mul_le _ hP_deg) ((natDeg_C_le _).trans (by omega))
    · rw [hDc.2.1]; exact natDeg_add (natDeg_C_mul_le _ hP_deg) ((natDeg_C_le _).trans (by omega))
    · rw [hDc.1]; exact hP_deg
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [show 3 * shift - Polynomial.X ^ (n + 1) =
        (M'.charpoly.coeff 2 - D₀.charpoly.coeff 2) + (P - Polynomial.X ^ (n + 1)) by
      rw [hM'_c.1, hDc.1]; ring]
    exact natDeg_add (hdiff_deg 2 le_rfl) hP_sub
  · rw [show 3 * shift ^ 2 + monodromyCurveA p q (canonicalH p q r) (canonicalG p q r)
          (canonicalF p q r) n c t - Polynomial.C (-s) * Polynomial.X ^ (n + 1) =
        (M'.charpoly.coeff 1 - D₀.charpoly.coeff 1) +
          (Polynomial.C (-s) * (P - Polynomial.X ^ (n + 1)) + Polynomial.C (d - s ^ 2)) by
      rw [hM'_c.2.1, hDc.2.1]; ring]
    exact natDeg_add (hdiff_deg 1 (by decide))
      (natDeg_add (natDeg_C_mul_le _ hP_sub) ((natDeg_C_le _).trans (by omega)))
  · rw [show shift ^ 3 + monodromyCurveA p q (canonicalH p q r) (canonicalG p q r)
          (canonicalF p q r) n c t * shift + monodromyCurveB p q (canonicalH p q r)
          (canonicalG p q r) (canonicalF p q r) n c t - Polynomial.C d * Polynomial.X ^ (n + 1) =
        (M'.charpoly.coeff 0 - D₀.charpoly.coeff 0) +
          (Polynomial.C d * (P - Polynomial.X ^ (n + 1)) + Polynomial.C (s * d)) by
      rw [hM'_c.2.2, hDc.2.2]; ring]
    exact natDeg_add (hdiff_deg 0 (by decide))
      (natDeg_add (natDeg_C_mul_le _ hP_sub) ((natDeg_C_le _).trans (by omega)))

/-- Sharp degree bound `\deg \Delta(\lambda) \le 4n + 4` and exact `\lambda^{4n+4}` coefficient
`(c_{n+1} - c_{n+2})^2 + 4 c_{n+3} c_{n+4}` for all `n \ge 1`. -/
theorem monodromyDisc_natDegree_le_and_coeff (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ)
    {n : ℕ} (hn : n ≥ 1) (c : ℕ → ℂ) (t : ℝ) :
    (monodromyDisc p q r n c t).natDegree ≤ 4 * n + 4 ∧
      (monodromyDisc p q r n c t).coeff (4 * n + 4) =
        (c (n + 1) - c (n + 2)) ^ 2 + 4 * c (n + 3) * c (n + 4) ∧
      (c (n + 3) * c (n + 4) = 0 →
        (monodromyDisc p q r n c t).coeff (4 * n + 4) = (c (n + 1) - c (n + 2)) ^ 2) ∧
      ((c (n + 1) - c (n + 2)) ^ 2 + 4 * c (n + 3) * c (n + 4) ≠ 0 →
        (monodromyDisc p q r n c t).natDegree = 4 * n + 4) := by
  let P := monodromyLeadingPoly n c
  let shift := Polynomial.C (1 / 3 : ℂ) * P
  let A := monodromyCurveA p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t
  let B := monodromyCurveB p q (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) n c t
  let a2 := 3 * shift
  let a1 := 3 * shift ^ 2 + A
  let a0 := shift ^ 3 + A * shift + B
  let s := c (n + 1) + c (n + 2)
  let d := c (n + 1) * c (n + 2) - c (n + 3) * c (n + 4)
  obtain ⟨ha2_sub, ha1_sub, ha0_sub⟩ := monodromyShiftedCubic_coeffs p q r hn c t
  have ha2_deg : a2.natDegree ≤ n + 1 := by
    rw [← sub_add_cancel a2 (Polynomial.X ^ (n + 1))]
    exact natDeg_add (ha2_sub.trans (by omega)) (Polynomial.natDegree_X_pow_le _)
  have ha1_deg : a1.natDegree ≤ n + 1 := by
    rw [← sub_add_cancel a1 (Polynomial.C (-s) * Polynomial.X ^ (n + 1))]
    exact natDeg_add (ha1_sub.trans (by omega)) (natDeg_C_X_pow_le _ _)
  have ha0_deg : a0.natDegree ≤ n + 1 := by
    rw [← sub_add_cancel a0 (Polynomial.C d * Polynomial.X ^ (n + 1))]
    exact natDeg_add (ha0_sub.trans (by omega)) (natDeg_C_X_pow_le _ _)
  have ha2_c : a2.coeff (n + 1) = 1 := by
    rw [coeff_eq_of_sub_natDeg ha2_sub (by omega), Polynomial.coeff_X_pow_self]
  have ha1_c : a1.coeff (n + 1) = -s := by
    rw [coeff_eq_of_sub_natDeg ha1_sub (by omega), Polynomial.coeff_C_mul_X_pow]
    simp [s]
  have ha0_c : a0.coeff (n + 1) = d := by
    rw [coeff_eq_of_sub_natDeg ha0_sub (by omega), Polynomial.coeff_C_mul_X_pow]
    simp [d]
  have hdisc_formula : monodromyDisc p q r n c t =
      a2 ^ 2 * a1 ^ 2 - 4 * a1 ^ 3 - 4 * a2 ^ 3 * a0 - 27 * a0 ^ 2 + 18 * a2 * a1 * a0 := by
    rw [monodromyDisc_eq]; dsimp only [a2, a1, a0]; ring
  have ha2_2 : (a2 ^ 2).natDegree ≤ 2 * n + 2 := by
    rw [sq]; exact (natDeg_mul ha2_deg ha2_deg).trans (by omega)
  have ha1_2 : (a1 ^ 2).natDegree ≤ 2 * n + 2 := by
    rw [sq]; exact (natDeg_mul ha1_deg ha1_deg).trans (by omega)
  have ha2_3 : (a2 ^ 3).natDegree ≤ 3 * n + 3 := by
    rw [pow_succ, sq]; exact (natDeg_mul3 ha2_deg ha2_deg ha2_deg).trans (by omega)
  have ha1_3 : (a1 ^ 3).natDegree ≤ 3 * n + 3 := by
    rw [pow_succ, sq]; exact (natDeg_mul3 ha1_deg ha1_deg ha1_deg).trans (by omega)
  have ha0_2 : (a0 ^ 2).natDegree ≤ 2 * n + 2 := by
    rw [sq]; exact (natDeg_mul ha0_deg ha0_deg).trans (by omega)
  have hdeg_le : (monodromyDisc p q r n c t).natDegree ≤ 4 * n + 4 := by
    rw [hdisc_formula]
    exact natDeg_add (natDeg_sub (natDeg_sub (natDeg_sub
      ((natDeg_mul ha2_2 ha1_2).trans (by omega))
      ((natDeg_ofNat_mul 4 ha1_3).trans (by omega)))
      ((natDeg_mul (natDeg_ofNat_mul 4 ha2_3) ha0_deg).trans (by omega)))
      ((natDeg_ofNat_mul 27 ha0_2).trans (by omega)))
      ((natDeg_mul3 (natDeg_ofNat_mul 18 ha2_deg) ha1_deg ha0_deg).trans (by omega))
  have hcoeff_eq : (monodromyDisc p q r n c t).coeff (4 * n + 4) =
      (c (n + 1) - c (n + 2)) ^ 2 + 4 * c (n + 3) * c (n + 4) := by
    have h4a1 : (4 * a1 ^ 3).natDegree < 4 * n + 4 := (natDeg_ofNat_mul 4 ha1_3).trans_lt (by omega)
    have h27a0 : (27 * a0 ^ 2).natDegree < 4 * n + 4 :=
      (natDeg_ofNat_mul 27 ha0_2).trans_lt (by omega)
    have h18a : (18 * a2 * a1 * a0).natDegree < 4 * n + 4 :=
      (natDeg_mul3 (natDeg_ofNat_mul 18 ha2_deg) ha1_deg ha0_deg).trans_lt (by omega)
    rw [hdisc_formula]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_eq_zero_of_natDegree_lt h4a1,
      Polynomial.coeff_eq_zero_of_natDegree_lt h27a0,
      Polynomial.coeff_eq_zero_of_natDegree_lt h18a, sub_zero, add_zero]
    rw [show 4 * n + 4 = (2 * n + 2) + (2 * n + 2) by omega, coeff_mul_of_natDeg ha2_2 ha1_2]
    rw [show 2 * n + 2 + (2 * n + 2) = (3 * n + 3) + (n + 1) by omega, mul_assoc (4 : ℂ[X]),
      Polynomial.coeff_ofNat_mul, coeff_mul_of_natDeg ha2_3 ha0_deg]
    rw [show 2 * n + 2 = (n + 1) + (n + 1) by omega, sq a2, sq a1,
      coeff_mul_of_natDeg ha2_deg ha2_deg, coeff_mul_of_natDeg ha1_deg ha1_deg]
    rw [show 3 * n + 3 = (n + 1 + (n + 1)) + (n + 1) by omega, pow_succ a2 2, sq a2,
      coeff_mul_of_natDeg (natDeg_mul ha2_deg ha2_deg) ha2_deg,
      coeff_mul_of_natDeg ha2_deg ha2_deg, ha2_c, ha1_c, ha0_c]
    dsimp only [s, d]; ring
  refine ⟨hdeg_le, hcoeff_eq, fun h0 ↦ by rw [hcoeff_eq, mul_assoc, h0, mul_zero]; ring, fun hne ↦
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_eq]; exact hne))⟩

/-- Genuine non-degenerate witness at `n = 1` (the `\varphi = \pi / 4` rotated elliptic `(dn, cn)`
stationary solution at `k = 7 / 10, c_1 = 1, \alpha = 0`) where `p` is `C^\infty`, nowhere
vanishing, and has `ℂ`-linearly independent components, `c 4 * c 5 \neq 0`, and the `\lambda^8`
discriminant coefficient equals `4 c 4 c 5 = 2601 / 10000 \neq (c 2 - c 3)^2 = 0`. -/
theorem monodromyDisc_printed_offdiag_counterexample :
    let p : ℝ → Fin 2 → ℂ := fun t ↦ orthoEllipticSol1P (7 / 10) 1 0 (Real.pi / 4) t 0
    let q : ℝ → Fin 2 → ℂ := fun t ↦ orthoEllipticSol1Q (7 / 10) 1 0 (Real.pi / 4) t 0
    let r : ℝ → ℂ := 0
    let c₀ : ℕ → ℂ := fun k ↦
      if k = 1 then 1
      else if k = 2 then ellipticSol1C2 (7 / 10) 1
      else if k = 3 then ellipticSol1C3 (7 / 10) 1
      else 0
    let c := orthoTransformC 1 (orthoRotMat (Real.pi / 4)) c₀
    ContDiff ℝ (⊤ : ℕ∞) p ∧ ContDiff ℝ (⊤ : ℕ∞) q ∧ (∀ t, p t ≠ 0) ∧
      (∀ a b : ℂ, (∀ t : ℝ, a * p t 0 + b * p t 1 = 0) → a = 0 ∧ b = 0) ∧
      IsStationaryEquation p q (canonicalH p q r) (canonicalG p q r) 1 c ∧
      (monodromyDisc p q r 1 c 0).natDegree = 8 ∧
      (monodromyDisc p q r 1 c 0).coeff 8 = 2601 / 10000 ∧
      (c 2 - c 3) ^ 2 = 0 ∧
      4 * c 4 * c 5 = 2601 / 10000 ∧
      (monodromyDisc p q r 1 c 0).coeff 8 ≠ (c 2 - c 3) ^ 2 := by
  intro p q r c₀ c
  have hk : ((7 / 10 : ℝ)) ^ 2 < 1 := by norm_num
  have hk0 : (7 / 10 : ℝ) ≠ 0 := by norm_num
  let p₀ : ℝ → Fin 2 → ℂ := fun t ↦ ellipticSol1P (7 / 10) 1 0 t 0
  let q₀ : ℝ → Fin 2 → ℂ := fun t ↦ ellipticSol1Q (7 / 10) 1 0 t 0
  have hph1 : ∀ t, (ellipticSol1Phase1 (7 / 10) 1 0 t 0 : ℂ) = (1 / 2 : ℂ) * (t : ℂ) := fun t ↦ by
    simp [ellipticSol1Phase1_apply]
  have hph2 : ∀ t, (ellipticSol1Phase2 (7 / 10) 1 0 t 0 : ℂ) = (1 / 2 : ℂ) * (t : ℂ) := fun t ↦ by
    simp [ellipticSol1Phase2_apply]
  have hp₀_cd : ContDiff ℝ (⊤ : ℕ∞) p₀ := by
    refine contDiff_infty.mpr fun m ↦ contDiff_pi.mpr fun j ↦ ?_
    obtain ⟨_, hcn, hdn⟩ := contDiff_jacobiElliptic hk m
    have hdn_c : ContDiff ℝ m (fun t ↦ (TauCeti.Real.jacobiDn (7 / 10) t : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hdn
    have hcn_c : ContDiff ℝ m (fun t ↦ (TauCeti.Real.jacobiCn (7 / 10) t : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hcn
    have hid_c : ContDiff ℝ m (fun t : ℝ ↦ (t : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_id
    have hexp_arg : ContDiff ℝ m (fun t : ℝ ↦ Complex.I * ((1 / 2 : ℂ) * (t : ℂ))) :=
      contDiff_const.mul (contDiff_const.mul hid_c)
    have hexp : ContDiff ℝ m (fun t : ℝ ↦ Complex.exp (Complex.I * ((1 / 2 : ℂ) * (t : ℂ)))) :=
      hexp_arg.cexp
    fin_cases j
    · change ContDiff ℝ m (fun t ↦ p₀ t 0)
      rw [show (fun t ↦ p₀ t 0) = fun t ↦ (Complex.I / (Real.sqrt 2 : ℂ)) *
          (TauCeti.Real.jacobiDn (7 / 10) t : ℂ) *
          Complex.exp (Complex.I * ((1 / 2 : ℂ) * (t : ℂ))) from funext fun t ↦ by
        simp only [p₀, ellipticSol1P_apply, ↓reduceIte, mul_zero, sub_zero, ellipticAmpDn_apply,
          hph1 t]]
      exact (contDiff_const.mul hdn_c).mul hexp
    · change ContDiff ℝ m (fun t ↦ p₀ t 1)
      rw [show (fun t ↦ p₀ t 1) = fun t ↦ (Complex.I * ((7 / 10 : ℝ) : ℂ) / (Real.sqrt 2 : ℂ)) *
          (TauCeti.Real.jacobiCn (7 / 10) t : ℂ) *
          Complex.exp (Complex.I * ((1 / 2 : ℂ) * (t : ℂ))) from funext fun t ↦ by
        simp only [p₀, ellipticSol1P_apply, Fin.reduceEq, ↓reduceIte, mul_zero, sub_zero,
          ellipticAmpCn_apply, hph2 t]]
      exact (contDiff_const.mul hcn_c).mul hexp
  have hq₀_cd : ContDiff ℝ (⊤ : ℕ∞) q₀ := by
    refine contDiff_infty.mpr fun m ↦ contDiff_pi.mpr fun j ↦ ?_
    have hp₀_j : ContDiff ℝ m (fun t ↦ p₀ t j) := contDiff_pi.mp (contDiff_infty.mp hp₀_cd m) j
    have hconj : ContDiff ℝ m (fun t ↦ star (p₀ t j)) := Complex.conjCLE.contDiff.comp hp₀_j
    have hq_def : (fun t ↦ q₀ t j) = fun t ↦ -star (p₀ t j) :=
      funext fun t ↦ by simp only [q₀, ellipticSol1Q_apply]; rfl
    rw [hq_def]
    exact hconj.neg
  have hp_eq : ∀ t, p t = orthoTransformP (orthoRotMat (Real.pi / 4)) (p₀ t) := fun t ↦
    (orthoEllipticSol1_eq_orthoTransform (7 / 10) 1 0 (Real.pi / 4) t 0).1
  have hq_eq : ∀ t, q t = orthoTransformQ (orthoRotMat (Real.pi / 4)) (q₀ t) := fun t ↦
    (orthoEllipticSol1_eq_orthoTransform (7 / 10) 1 0 (Real.pi / 4) t 0).2
  have hp_cd : ContDiff ℝ (⊤ : ℕ∞) p := by
    refine contDiff_infty.mpr fun m ↦ contDiff_pi.mpr fun j ↦ ?_
    have hp₀_0 := contDiff_pi.mp (contDiff_infty.mp hp₀_cd m) 0
    have hp₀_1 := contDiff_pi.mp (contDiff_infty.mp hp₀_cd m) 1
    have hpe : ∀ t, p t j = orthoRotMat (Real.pi / 4) j 0 * p₀ t 0 +
        orthoRotMat (Real.pi / 4) j 1 * p₀ t 1 := fun t ↦ by
      rw [hp_eq t, orthoTransformP_orthoRotMat]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [funext hpe]
    exact (contDiff_const.mul hp₀_0).add (contDiff_const.mul hp₀_1)
  have hq_cd : ContDiff ℝ (⊤ : ℕ∞) q := by
    refine contDiff_infty.mpr fun m ↦ contDiff_pi.mpr fun j ↦ ?_
    have hp_j : ContDiff ℝ m (fun t ↦ p t j) := contDiff_pi.mp (contDiff_infty.mp hp_cd m) j
    have hq_def : (fun t ↦ q t j) = fun t ↦ -star (p t j) :=
      funext fun t ↦ by simp only [q, orthoEllipticSol1Q_apply]; rfl
    rw [hq_def]
    exact (Complex.conjCLE.contDiff.comp hp_j).neg
  have hp_ne : ∀ t, p t ≠ 0 := fun t hp0 ↦ by
    have hmul : orthoRotMat (Real.pi / 4) *ᵥ p₀ t = 0 := by
      simpa [← orthoTransformP_orthoRotMat, ← hp_eq t] using hp0
    have hp₀0 : p₀ t 0 = 0 := by
      have h := congr_fun (congr_arg ((orthoRotMat (Real.pi / 4))⁻¹ *ᵥ ·) hmul) 0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
        (isUnit_iff_ne_zero.mpr (orthoRotMat_det_ne_zero (Real.pi / 4))),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h
      exact h
    have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hdn_pos : (TauCeti.Real.jacobiDn (7 / 10) t : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (TauCeti.Real.jacobiDn_pos hk t).ne'
    have hne : p₀ t 0 ≠ 0 := by
      simp only [p₀, ellipticSol1P_apply, ↓reduceIte, mul_zero, sub_zero, ellipticAmpDn_apply,
        mul_ne_zero_iff]
      exact ⟨⟨div_ne_zero Complex.I_ne_zero hsqrt2, hdn_pos⟩, Complex.exp_ne_zero _⟩
    exact hne hp₀0
  have hlin : ∀ a b : ℂ, (∀ t : ℝ, a * p t 0 + b * p t 1 = 0) → a = 0 ∧ b = 0 :=
    fun a b h ↦ orthoEllipticSol1_linear_independent hk0 hk 1 0 (Real.pi / 4) 0 a b h
  have hstat₀ : IsStationaryEquation p₀ q₀ (canonicalH p₀ q₀ r) (canonicalG p₀ q₀ r) 1 c₀ := by
    have hred := stationary_one_of_isReducedLinearODE 1 (ellipticSol1C2 (7 / 10) 1)
      (ellipticSol1C3 (7 / 10) 1) 0 (ellipticAmpDn (7 / 10)) (ellipticAmpCn (7 / 10))
      (ellipticAmpDn (7 / 10)) (ellipticAmpCn (7 / 10)) (isReducedLinearODE_ellipticSol1 hk 1)
    dsimp only at hred
    have hθ_eq : ∀ t : ℝ,
        (∫ τ in (0 : ℝ)..t, ((1 : ℂ) / 2 + 0 * (ellipticAmpDn (7 / 10) τ *
          ellipticAmpDn (7 / 10) τ + ellipticAmpCn (7 / 10) τ * ellipticAmpCn (7 / 10) τ))) =
          (1 / 2 : ℂ) * (t : ℂ) := fun t ↦ by
      simp [Complex.real_smul]; ring
    have hstar_dn : ∀ t,
        -star (ellipticAmpDn (7 / 10) t) = ellipticAmpDn (7 / 10) t := fun t ↦ by
      rw [ellipticAmpDn_apply]
      simp only [star_mul, star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      ring
    have hstar_cn : ∀ t,
        -star (ellipticAmpCn (7 / 10) t) = ellipticAmpCn (7 / 10) t := fun t ↦ by
      rw [ellipticAmpCn_apply]
      simp only [star_mul, star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      norm_num; ring
    have hp_match : (fun t ↦ ![ellipticAmpDn (7 / 10) t * Complex.exp (Complex.I *
          (∫ τ in (0 : ℝ)..t, (1 / 2 + 0 * (ellipticAmpDn (7 / 10) τ *
            ellipticAmpDn (7 / 10) τ + ellipticAmpCn (7 / 10) τ * ellipticAmpCn (7 / 10) τ)))),
        ellipticAmpCn (7 / 10) t * Complex.exp (Complex.I *
          (∫ τ in (0 : ℝ)..t, (1 / 2 + 0 * (ellipticAmpDn (7 / 10) τ *
            ellipticAmpDn (7 / 10) τ + ellipticAmpCn (7 / 10) τ * ellipticAmpCn (7 / 10) τ))))]) =
        p₀ := by
      ext t j; fin_cases j
      · simp only [p₀, ellipticSol1P_apply, mul_zero, sub_zero, hph1 t, hθ_eq t]; rfl
      · simp only [p₀, ellipticSol1P_apply, mul_zero, sub_zero, hph2 t, hθ_eq t]; rfl
    have hq_match : (fun t ↦ ![ellipticAmpDn (7 / 10) t * Complex.exp (-Complex.I *
          (∫ τ in (0 : ℝ)..t, (1 / 2 + 0 * (ellipticAmpDn (7 / 10) τ *
            ellipticAmpDn (7 / 10) τ + ellipticAmpCn (7 / 10) τ * ellipticAmpCn (7 / 10) τ)))),
        ellipticAmpCn (7 / 10) t * Complex.exp (-Complex.I *
          (∫ τ in (0 : ℝ)..t, (1 / 2 + 0 * (ellipticAmpDn (7 / 10) τ *
            ellipticAmpDn (7 / 10) τ + ellipticAmpCn (7 / 10) τ * ellipticAmpCn (7 / 10) τ))))]) =
        q₀ := by
      have hexp_conj : ∀ t : ℝ,
          Complex.exp (-Complex.I * ((1 / 2 : ℂ) * (t : ℂ))) =
            star (Complex.exp (Complex.I * ((1 / 2 : ℂ) * (t : ℂ)))) := fun t ↦ by
        simp only [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
          Complex.conj_ofReal, map_div₀, map_one, map_ofNat]
      ext t j; fin_cases j
      · calc ellipticAmpDn (7 / 10) t * Complex.exp (-Complex.I * ∫ τ in (0 : ℝ)..t, _)
            = (-star (ellipticAmpDn (7 / 10) t)) *
                star (Complex.exp (Complex.I * ((1 / 2 : ℂ) * (t : ℂ)))) := by
              rw [hθ_eq t, hexp_conj t, hstar_dn t]
          _ = -star (p₀ t 0) := by
              dsimp only [p₀]; rw [ellipticSol1P_apply]
              simp only [↓reduceIte, mul_zero, sub_zero, hph1 t, star_mul]; ring
          _ = q₀ t 0 := by dsimp only [q₀]; rw [ellipticSol1Q_apply]
      · calc ellipticAmpCn (7 / 10) t * Complex.exp (-Complex.I * ∫ τ in (0 : ℝ)..t, _)
            = (-star (ellipticAmpCn (7 / 10) t)) *
                star (Complex.exp (Complex.I * ((1 / 2 : ℂ) * (t : ℂ)))) := by
              rw [hθ_eq t, hexp_conj t, hstar_cn t]
          _ = -star (p₀ t 1) := by
              dsimp only [p₀]; rw [ellipticSol1P_apply]
              simp only [Fin.reduceEq, ↓reduceIte, mul_zero, sub_zero, hph2 t, star_mul]; ring
          _ = q₀ t 1 := by dsimp only [q₀]; rw [ellipticSol1Q_apply]
    have hp_pt : ∀ t, ![ellipticAmpDn (7 / 10) t * Complex.exp (Complex.I *
          (∫ τ in (0 : ℝ)..t, (1 / 2 + 0 * (ellipticAmpDn (7 / 10) τ *
            ellipticAmpDn (7 / 10) τ + ellipticAmpCn (7 / 10) τ * ellipticAmpCn (7 / 10) τ)))),
        ellipticAmpCn (7 / 10) t * Complex.exp (Complex.I *
          (∫ τ in (0 : ℝ)..t, (1 / 2 + 0 * (ellipticAmpDn (7 / 10) τ *
            ellipticAmpDn (7 / 10) τ + ellipticAmpCn (7 / 10) τ * ellipticAmpCn (7 / 10) τ))))] =
        p₀ t := fun t ↦ congr_fun hp_match t
    have hq_pt : ∀ t, ![ellipticAmpDn (7 / 10) t * Complex.exp (-Complex.I *
          (∫ τ in (0 : ℝ)..t, (1 / 2 + 0 * (ellipticAmpDn (7 / 10) τ *
            ellipticAmpDn (7 / 10) τ + ellipticAmpCn (7 / 10) τ * ellipticAmpCn (7 / 10) τ)))),
        ellipticAmpCn (7 / 10) t * Complex.exp (-Complex.I *
          (∫ τ in (0 : ℝ)..t, (1 / 2 + 0 * (ellipticAmpDn (7 / 10) τ *
            ellipticAmpDn (7 / 10) τ + ellipticAmpCn (7 / 10) τ * ellipticAmpCn (7 / 10) τ))))] =
        q₀ t := fun t ↦ congr_fun hq_match t
    have hode := hred.2.2.2
    rw [hp_match, hq_match] at hode
    simp_rw [hp_pt, hq_pt] at hode
    refine (isStationaryEquation_one_iff p₀ q₀ r (canonicalH p₀ q₀ r) (canonicalG p₀ q₀ r)
      (canonicalF p₀ q₀ r) (isLaxRecurrence_canonical hp₀_cd hq₀_cd contDiff_const) c₀ 0
      (by simp [c₀]) (by simp [c₀]) (fun _ ↦ by simp [r]) (contDiff_infty.mp hp₀_cd 2)
      (contDiff_infty.mp hq₀_cd 2)).mpr fun t ↦ ?_
    simpa only [c₀, Nat.reduceEqDiff, ↓reduceIte] using hode t
  have hstat : IsStationaryEquation p q (canonicalH p q r) (canonicalG p q r) 1 c := by
    have hT := orthoRotMat_det_ne_zero (Real.pi / 4)
    have htr := (isStationaryEquation_orthoTransform hT p₀ q₀
      (canonicalH p₀ q₀ r) (canonicalG p₀ q₀ r) 1 c₀).mpr hstat₀
    have hp_fun : p = fun t ↦ orthoTransformP (orthoRotMat (Real.pi / 4)) (p₀ t) := funext hp_eq
    have hq_fun : q = fun t ↦ orthoTransformQ (orthoRotMat (Real.pi / 4)) (q₀ t) := funext hq_eq
    have hH : canonicalH p q r =
        fun k t ↦ orthoTransformP (orthoRotMat (Real.pi / 4)) (canonicalH p₀ q₀ r k t) := by
      ext k t j; rw [hp_fun, hq_fun, canonicalH_orthoTransform hT]
    have hG : canonicalG p q r =
        fun k t ↦ orthoTransformQ (orthoRotMat (Real.pi / 4)) (canonicalG p₀ q₀ r k t) := by
      ext k t j; rw [hp_fun, hq_fun, canonicalG_orthoTransform hT]
    rw [← hp_fun, ← hq_fun, ← hH, ← hG] at htr
    exact htr
  have hc_eval := orthoTransformC_orthoRotMat_eq (Real.pi / 4) (c := c₀)
    (by simp [c₀]) (by simp [c₀])
  have hcos : Real.cos (2 * (Real.pi / 4)) = 0 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring]; exact Real.cos_pi_div_two
  have hsin : Real.sin (2 * (Real.pi / 4)) = 1 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring]; exact Real.sin_pi_div_two
  have hc2 : c 2 = 199 / 600 := by
    change orthoTransformC 1 (orthoRotMat (Real.pi / 4)) c₀ 2 = 199 / 600
    rw [hc_eval.1, hcos]; simp [c₀, ellipticSol1C2_apply, ellipticSol1C3_apply]; norm_num
  have hc3 : c 3 = 199 / 600 := by
    change orthoTransformC 1 (orthoRotMat (Real.pi / 4)) c₀ 3 = 199 / 600
    rw [hc_eval.2.1, hcos]; simp [c₀, ellipticSol1C2_apply, ellipticSol1C3_apply]; norm_num
  have hc4 : c 4 = -51 / 200 := by
    change orthoTransformC 1 (orthoRotMat (Real.pi / 4)) c₀ 4 = -51 / 200
    rw [hc_eval.2.2.1, hsin]; simp [c₀, ellipticSol1C2_apply, ellipticSol1C3_apply]; norm_num
  have hc5 : c 5 = -51 / 200 := by
    change orthoTransformC 1 (orthoRotMat (Real.pi / 4)) c₀ 5 = -51 / 200
    rw [hc_eval.2.2.2, hsin]; simp [c₀, ellipticSol1C2_apply, ellipticSol1C3_apply]; norm_num
  have h4c4c5 : 4 * c 4 * c 5 = 2601 / 10000 := by rw [hc4, hc5]; norm_num
  have hc23 : (c 2 - c 3) ^ 2 = 0 := by rw [hc2, hc3]; norm_num
  have hval : (c (1 + 1) - c (1 + 2)) ^ 2 + 4 * c (1 + 3) * c (1 + 4) = 2601 / 10000 := by
    simp only [Nat.reduceAdd, hc2, hc3, hc4, hc5]; norm_num
  obtain ⟨_, hcoeff, _, hdeg⟩ := monodromyDisc_natDegree_le_and_coeff p q r (n := 1) le_rfl c 0
  refine ⟨hp_cd, hq_cd, hp_ne, hlin, hstat, ?_, ?_, hc23, h4c4c5, ?_⟩
  · simpa using hdeg (by rw [hval]; norm_num)
  · simpa using hcoeff.trans hval
  · rw [hcoeff.trans hval, hc23]; norm_num

end Papers.arxiv_2211_12895
