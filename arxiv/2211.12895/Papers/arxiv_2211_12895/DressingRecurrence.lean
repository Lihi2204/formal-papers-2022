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

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2211_12895.Equations

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Formal Dressing Series and Canonical Lax Differential Recurrence

Constructs the canonical differential-polynomial realization of `IsLaxRecurrence` for arbitrary
smooth potentials `(p, q, r)` via recursive formal dressing series `W(λ⁻¹)` and Laurent resolvent
coefficients `C_m(t) = (W(λ⁻¹) (-J) W(λ⁻¹)⁻¹)_m`, proving tracelessness, formal series inversion,
smoothness, and non-degenerate inhabitation for `arXiv:2211.12895v2` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.12895».projDiag`, `invAdJOff`: block-diagonal projection and off-diagonal
  right-inverse of `ad_J` on $3 \times 3$ matrices.
* `Papers.«arxiv-2211.12895».dressingW`, `dressingD`, `dressingWInv`: recursive formal dressing
  gauge series and its two-sided formal inverse (`dressingW_mul_dressingWInv`,
  `dressingWInv_mul_dressingW`).
* `Papers.«arxiv-2211.12895».canonicalV0Coeff`, `canonicalH`, `canonicalG`, `canonicalF`:
  differential-polynomial Laurent coefficients and canonical sequences `(H_k, G_k, F_k)`.
* `Papers.«arxiv-2211.12895».canonicalV0Coeff_mul_dressingW`: formal intertwining identity
  `∑_{u=0}^m C_u W_{m-u} = W_m (-J)`.
* `Papers.«arxiv-2211.12895».isLaxRecurrence_canonical`,
  `Papers.«arxiv-2211.12895».exists_isLaxRecurrence_nondegenerate`: instantiation of
  `IsLaxRecurrence` on arbitrary smooth `(p, q, r)` and concrete linearly independent witness.

## Source correspondence

* `manres.tex` (`arXiv:2211.12895v2`):
  * Section 1 (`\label{lax.1}`–`\label{eq.rec}`, lines 210–278): `dressingW`, `dressingD`,
    `dressingWInv`, `canonicalV0Coeff`, `canonicalH`, `canonicalG`, `canonicalF`,
    `isLaxRecurrence_canonical`, `exists_isLaxRecurrence_nondegenerate`.
-/

public section

namespace Papers.arxiv_2211_12895

open Complex Matrix
open scoped Matrix.Norms.Elementwise

/-! ### Private Fin, calculus, matrix-entry, and convolution helpers -/

private lemma fin3_cases_zero {α : Fin 3 → Sort*} (a : α 0) (f : ∀ i : Fin 2, α i.succ) :
    @Fin.cases 2 α a f (0 : Fin 3) = a := rfl
private lemma fin3_cases_one {α : Fin 3 → Sort*} (a : α 0) (f : ∀ i : Fin 2, α i.succ) :
    @Fin.cases 2 α a f (1 : Fin 3) = f 0 := rfl
private lemma fin3_cases_two {α : Fin 3 → Sort*} (a : α 0) (f : ∀ i : Fin 2, α i.succ) :
    @Fin.cases 2 α a f (2 : Fin 3) = f 1 := rfl
private lemma fin3_val0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
private lemma fin3_val1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
private lemma fin3_val2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
private lemma fin2_val0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
private lemma fin2_val1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
private lemma fin3_succ_zero : Fin.succ (0 : Fin 2) = (1 : Fin 3) := rfl
private lemma fin3_succ_one : Fin.succ (1 : Fin 2) = (2 : Fin 3) := rfl
private lemma infty_ne_zero : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp

private lemma contDiff_infty_of_le_nat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) : ContDiff ℝ n f :=
  hf.of_le (WithTop.coe_le_coe.mpr le_top)

private lemma contDiff_infty_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ (⊤ : ℕ∞) (deriv f) :=
  contDiff_infty.mpr fun n ↦ (contDiff_infty_of_le_nat hf (n + 1)).deriv'

private lemma hasDerivAt_entry {m n : Type*} [Finite m] [Finite n]
    {A : ℝ → Matrix m n ℂ} {A' : Matrix m n ℂ} {t : ℝ}
    (hA : HasDerivAt A A' t) (i : m) (j : n) : HasDerivAt (fun τ ↦ A τ i j) (A' i j) t := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) j

private lemma deriv_entry {m n : Type*} [Finite m] [Finite n]
    {A : ℝ → Matrix m n ℂ} {t : ℝ} (hA : DifferentiableAt ℝ A t) (i : m) (j : n) :
    deriv (fun τ ↦ A τ i j) t = (deriv A t) i j := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  exact (hasDerivAt_entry hA.hasDerivAt i j).deriv

private lemma hasDerivAt_matrix_mul {l m n : Type*} [Finite l] [Fintype m] [Finite n]
    {A : ℝ → Matrix l m ℂ} {B : ℝ → Matrix m n ℂ} {A' : Matrix l m ℂ} {B' : Matrix m n ℂ}
    {t : ℝ} (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun τ ↦ A τ * B τ) (A' * B t + A t * B') t := by
  have := Fintype.ofFinite l; have := Fintype.ofFinite n
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  have hsum : HasDerivAt (fun τ ↦ ∑ k : m, A τ i k * B τ k j)
      (∑ k : m, (A' i k * B t k j + A t i k * B' k j)) t :=
    HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_entry hA i k).mul (hasDerivAt_entry hB k j)
  convert hsum using 1
  · ext τ; exact Matrix.mul_apply
  · rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_add_distrib]

private lemma contDiff_matrix_iff {m n : Type*} [Fintype m] [Fintype n]
    {A : ℝ → Matrix m n ℂ} {k : WithTop ℕ∞} :
    ContDiff ℝ k A ↔ ∀ i j, ContDiff ℝ k (fun t ↦ A t i j) :=
  ⟨fun hA i j ↦ (contDiff_pi.mp ((contDiff_pi.mp hA) i)) j,
   fun hA ↦ contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ hA i j⟩

private lemma contDiff_matrix_mul {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    {A : ℝ → Matrix l m ℂ} {B : ℝ → Matrix m n ℂ} {k : WithTop ℕ∞}
    (hA : ContDiff ℝ k A) (hB : ContDiff ℝ k B) : ContDiff ℝ k (fun t ↦ A t * B t) := by
  rw [contDiff_matrix_iff] at hA hB ⊢; intro i j
  rw [show (fun t ↦ (A t * B t) i j) = fun t ↦ ∑ s : m, A t i s * B t s j from
    funext fun _ ↦ Matrix.mul_apply]
  exact ContDiff.sum fun s _ ↦ (hA i s).mul (hB s j)

private lemma cauchy_assoc {R : Type*} [Semiring R] (A B C : ℕ → R) (m : ℕ) :
    ∑ u ∈ Finset.range (m + 1), (∑ a ∈ Finset.range (u + 1), A a * B (u - a)) * C (m - u) =
      ∑ a ∈ Finset.range (m + 1), A a * ∑ b ∈ Finset.range (m - a + 1), B b * C (m - a - b) := by
  induction m generalizing C with
  | zero => simp [mul_assoc]
  | succ m ih =>
    rw [Finset.sum_range_succ (f := fun u ↦ (∑ a ∈ Finset.range (u + 1), A a * B (u - a)) *
        C (m + 1 - u)) (m + 1),
      Finset.sum_range_succ (f := fun a ↦ A a * ∑ b ∈ Finset.range (m + 1 - a + 1),
        B b * C (m + 1 - a - b)) (m + 1),
      Nat.sub_self, Finset.sum_range_one, Nat.sub_self]
    have hsplit : ∀ u ∈ Finset.range (m + 1),
        (∑ a ∈ Finset.range (u + 1), A a * B (u - a)) * C (m + 1 - u) =
          (∑ a ∈ Finset.range (u + 1), A a * B (u - a)) * (fun k ↦ C (k + 1)) (m - u) :=
      fun u hu ↦ by rw [Nat.sub_add_comm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu))]
    rw [Finset.sum_congr rfl hsplit, ih (fun k ↦ C (k + 1))]
    have hrhs : ∀ a ∈ Finset.range (m + 1),
        A a * ∑ b ∈ Finset.range (m + 1 - a + 1), B b * C (m + 1 - a - b) =
          A a * (∑ b ∈ Finset.range (m - a + 1), B b * (fun k ↦ C (k + 1)) (m - a - b)) +
            A a * (B (m + 1 - a) * C 0) := fun a ha ↦ by
      rw [Nat.sub_add_comm (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)), Finset.sum_range_succ,
        Nat.sub_self, mul_add]
      congr 2; refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [Nat.sub_add_comm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))]
    rw [Finset.sum_congr rfl hrhs, Finset.sum_add_distrib,
      Finset.sum_range_succ (f := fun a ↦ A a * B (m + 1 - a)) (m + 1),
      Nat.sub_self, add_mul, Finset.sum_mul]
    simp only [mul_assoc]; abel

/-! ### Block-diagonal decomposition and formal dressing series -/

/-- Block-diagonal projection on $3 \times 3$ matrices preserving the `(0, 0)` scalar block and
the bottom-right $2 \times 2$ block, zeroing the off-diagonal row and column blocks. -/
def projDiag (M : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ if (i = 0 ↔ j = 0) then M i j else 0

theorem projDiag_def (M : Matrix (Fin 3) (Fin 3) ℂ) :
    projDiag M = Matrix.of fun i j ↦ if (i = 0 ↔ j = 0) then M i j else 0 := by rfl

@[simp, grind =]
theorem projDiag_apply (M : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    projDiag M i j = if (i = 0 ↔ j = 0) then M i j else 0 := by rfl

/-- Right-inverse of `ad_J(X) = J X - X J` on off-block-diagonal $3 \times 3$ matrices:
maps `(0, j)` (`j = 1, 2`) to `M 0 j` and `(i, 0)` (`i = 1, 2`) to `-M i 0`. -/
def invAdJOff (M : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else M 0 j) else (if j = 0 then -M i 0 else 0)

theorem invAdJOff_def (M : Matrix (Fin 3) (Fin 3) ℂ) :
    invAdJOff M = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else M 0 j) else (if j = 0 then -M i 0 else 0) := by rfl

@[simp, grind =]
theorem invAdJOff_apply (M : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    invAdJOff M i j =
      if i = 0 then (if j = 0 then 0 else M 0 j) else (if j = 0 then -M i 0 else 0) := by rfl

private def IsOffBlockDiag (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop := projDiag M = 0
private def IsBlockDiag (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∀ i j : Fin 3, ¬(i = 0 ↔ j = 0) → M i j = 0

private lemma isOffBlockDiag_iff {M : Matrix (Fin 3) (Fin 3) ℂ} :
    IsOffBlockDiag M ↔ ∀ i j : Fin 3, (i = 0 ↔ j = 0) → M i j = 0 := by
  refine ⟨fun h i j hij ↦ by
    simpa [projDiag_apply, hij] using congr_fun (congr_fun h i) j, fun h ↦ ?_⟩
  ext i j; simp only [projDiag_apply, Matrix.zero_apply]; split_ifs with hij
  · exact h i j hij
  · rfl

private lemma invAdJOff_isOffBlockDiag (M : Matrix (Fin 3) (Fin 3) ℂ) :
    IsOffBlockDiag (invAdJOff M) :=
  isOffBlockDiag_iff.mpr fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all

private lemma projDiag_isBlockDiag (M : Matrix (Fin 3) (Fin 3) ℂ) : IsBlockDiag (projDiag M) :=
  fun i j hij ↦ by simp [projDiag_apply, hij]

private lemma commutator_matrixJ_invAdJOff {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : IsOffBlockDiag M) :
    matrixJ * invAdJOff M - invAdJOff M * matrixJ = M := by
  rw [isOffBlockDiag_iff] at hM; ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [fin3_val0, fin3_val1, fin3_val2, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_three, matrixJ_apply, invAdJOff_apply, Fin.isValue]; norm_num)
  · exact (hM 0 0 (by decide)).symm
  · ring
  · ring
  · ring
  · exact (hM 1 1 (by decide)).symm
  · exact (hM 1 2 (by decide)).symm
  · ring
  · exact (hM 2 1 (by decide)).symm
  · exact (hM 2 2 (by decide)).symm

private lemma commutator_matrixJ_of_isBlockDiag {D : Matrix (Fin 3) (Fin 3) ℂ}
    (hD : IsBlockDiag D) : matrixJ * D = D * matrixJ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [fin3_val0, fin3_val1, fin3_val2, Matrix.mul_apply, Fin.sum_univ_three,
      matrixJ_apply, Fin.isValue]; norm_num)
  · ring
  · rw [hD 0 1 (by decide)]; ring
  · rw [hD 0 2 (by decide)]; ring
  · rw [hD 1 0 (by decide)]; ring
  · ring
  · ring
  · rw [hD 2 0 (by decide)]; ring
  · ring
  · ring

private lemma isOffBlockDiag_add {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : IsOffBlockDiag A) (hB : IsOffBlockDiag B) : IsOffBlockDiag (A + B) :=
  isOffBlockDiag_iff.mpr fun i j hij ↦ by
    simp [isOffBlockDiag_iff.mp hA i j hij, isOffBlockDiag_iff.mp hB i j hij]

private lemma isOffBlockDiag_sub {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : IsOffBlockDiag A) (hB : IsOffBlockDiag B) : IsOffBlockDiag (A - B) :=
  isOffBlockDiag_iff.mpr fun i j hij ↦ by
    simp [isOffBlockDiag_iff.mp hA i j hij, isOffBlockDiag_iff.mp hB i j hij]

private lemma isOffBlockDiag_smul (c : ℂ) {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : IsOffBlockDiag A) :
    IsOffBlockDiag (c • A) :=
  isOffBlockDiag_iff.mpr fun i j hij ↦ by simp [isOffBlockDiag_iff.mp hA i j hij]

private lemma isOffBlockDiag_sum {ι : Type*} (s : Finset ι) {f : ι → Matrix (Fin 3) (Fin 3) ℂ}
    (hf : ∀ x ∈ s, IsOffBlockDiag (f x)) : IsOffBlockDiag (∑ x ∈ s, f x) :=
  isOffBlockDiag_iff.mpr fun i j hij ↦ by
    simp only [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun x hx ↦ isOffBlockDiag_iff.mp (hf x hx) i j hij

private lemma isOffBlockDiag_deriv {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    (hA : ∀ t, IsOffBlockDiag (A t)) (t : ℝ) : IsOffBlockDiag (deriv A t) := by
  by_cases hd : DifferentiableAt ℝ A t
  · refine isOffBlockDiag_iff.mpr fun i j hij ↦ ?_
    rw [← deriv_entry hd i j, show (fun τ ↦ A τ i j) = fun _ ↦ 0 from
      funext fun τ ↦ isOffBlockDiag_iff.mp (hA τ) i j hij, deriv_const]
  · rw [deriv_zero_of_not_differentiableAt hd]; exact isOffBlockDiag_iff.mpr fun _ _ _ ↦ rfl

private lemma isOffBlockDiag_mul_isBlockDiag {A D : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : IsOffBlockDiag A) (hD : IsBlockDiag D) : IsOffBlockDiag (A * D) := by
  rw [isOffBlockDiag_iff] at hA ⊢; intro i j hij; rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : i = 0 ↔ k = 0
  · rw [hA i k hk, zero_mul]
  · rw [hD k j (fun hkj ↦ hk (hij.trans hkj.symm)), mul_zero]

private lemma isBlockDiag_mul_isOffBlockDiag {D A : Matrix (Fin 3) (Fin 3) ℂ}
    (hD : IsBlockDiag D) (hA : IsOffBlockDiag A) : IsOffBlockDiag (D * A) := by
  rw [isOffBlockDiag_iff] at hA ⊢; intro i j hij; rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : k = 0 ↔ j = 0
  · rw [hA k j hk, mul_zero]
  · rw [hD i k (fun hik ↦ hk (hik.symm.trans hij)), zero_mul]

private lemma matrixJ_isBlockDiag : IsBlockDiag matrixJ := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all [matrixJ_apply]

private lemma matrixQ_isOffBlockDiag (p q : Fin 2 → ℂ) : IsOffBlockDiag (matrixQ p q) :=
  isOffBlockDiag_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      simp_all [matrixQ_apply, fin3_val2, fin3_cases_one, fin3_cases_two]

/-- Recursive formal dressing coefficients `W_m(t)` (`W_0 = I`, `W_{m+1}` off-block-diagonal)
for smooth `(p, q, r)`. -/
noncomputable def dressingW (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) :
    ℕ → ℝ → Matrix (Fin 3) (Fin 3) ℂ
  | 0, _ => 1
  | m + 1, t =>
      invAdJOff (Complex.I • deriv (dressingW p q r m) t +
        (matrixQ (p t) (q t) + r t • matrixJ) * dressingW p q r m t -
        (dressingW p q r m t * (r t • matrixJ) +
          ∑ j : Fin m, dressingW p q r j.1 t *
            projDiag (matrixQ (p t) (q t) * dressingW p q r (m - j.1) t)))

/-- Recursive formal diagonal gauge coefficients `D_m(t)` (`D_0 = r J`,
`D_{m+1} = projDiag(Q W_{m+1})`). -/
noncomputable def dressingD (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (m : ℕ) (t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  match m with
  | 0 => r t • matrixJ
  | k + 1 => projDiag (matrixQ (p t) (q t) * dressingW p q r (k + 1) t)

@[simp, grind =]
theorem dressingW_zero (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (t : ℝ) :
    dressingW p q r 0 t = 1 := by simp [dressingW]

/-- Recursive formula for the formal dressing coefficient `W_{m+1}(t)`. -/
theorem dressingW_succ (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (m : ℕ) (t : ℝ) :
    dressingW p q r (m + 1) t =
      invAdJOff (Complex.I • deriv (dressingW p q r m) t +
        (matrixQ (p t) (q t) + r t • matrixJ) * dressingW p q r m t -
        (dressingW p q r m t * (r t • matrixJ) +
          ∑ j : Fin m, dressingW p q r j.1 t *
            projDiag (matrixQ (p t) (q t) * dressingW p q r (m - j.1) t))) := by
  rw [dressingW]

@[simp, grind =]
theorem dressingD_zero (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (t : ℝ) :
    dressingD p q r 0 t = r t • matrixJ := by rfl

/-- Recursive formula for `dressingD` at positive indices `k + 1`. -/
theorem dressingD_succ (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (k : ℕ) (t : ℝ) :
    dressingD p q r (k + 1) t = projDiag (matrixQ (p t) (q t) * dressingW p q r (k + 1) t) := by
  rfl

private noncomputable def dressingRhs (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ)
    (m : ℕ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Complex.I • deriv (dressingW p q r m) t +
    (matrixQ (p t) (q t) + r t • matrixJ) * dressingW p q r m t -
    ∑ j ∈ Finset.range (m + 1), dressingW p q r j t * dressingD p q r (m - j) t

private lemma deriv_dressingW_zero (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (t : ℝ) :
    deriv (dressingW p q r 0) t = 0 := by
  rw [show dressingW p q r 0 = fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℂ) from
    funext fun _ ↦ dressingW_zero p q r _]
  exact deriv_const t (1 : Matrix (Fin 3) (Fin 3) ℂ)

private lemma dressingW_succ_eq_invAdJOff_rhs (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (m : ℕ) (t : ℝ) :
    dressingW p q r (m + 1) t = invAdJOff (dressingRhs p q r m t) := by
  rw [dressingW]; dsimp only [dressingRhs]; congr 2
  rw [Finset.sum_range_succ, Nat.sub_self, dressingD_zero, add_comm]; congr 1
  rw [Fin.sum_univ_eq_sum_range (fun j ↦
    dressingW p q r j t * projDiag (matrixQ (p t) (q t) * dressingW p q r (m - j) t))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hlt : j < m := Finset.mem_range.mp hj
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show m - j ≠ 0 by omega)
  rw [hk, dressingD_succ]

private lemma dressingW_succ_isOffBlockDiag (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (k : ℕ) (t : ℝ) :
    IsOffBlockDiag (dressingW p q r (k + 1) t) := by
  rw [dressingW]; exact invAdJOff_isOffBlockDiag _

/-- Every positive-index formal dressing coefficient `W_{m+1}(t)` vanishes on the `(0, 0)` entry
and on the bottom-right $2 \times 2$ block. -/
theorem dressingW_succ_diag_zero (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (m : ℕ) (t : ℝ)
    {i j : Fin 3} (hij : i = 0 ↔ j = 0) : dressingW p q r (m + 1) t i j = 0 :=
  isOffBlockDiag_iff.mp (dressingW_succ_isOffBlockDiag p q r m t) i j hij

/-- Explicit first formal dressing coefficient `W_1(t) = invAdJOff(Q(t))`. -/
theorem dressingW_one_eq (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (t : ℝ) :
    dressingW p q r 1 t = invAdJOff (matrixQ (p t) (q t)) := by
  rw [dressingW_succ_eq_invAdJOff_rhs]; dsimp only [dressingRhs]
  rw [deriv_dressingW_zero, smul_zero, zero_add, dressingW_zero, mul_one, Finset.sum_range_one,
    Nat.sub_zero, dressingW_zero, dressingD_zero, one_mul, add_sub_cancel_right]

private lemma dressingD_isBlockDiag (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (m : ℕ) (t : ℝ) :
    IsBlockDiag (dressingD p q r m t) := by
  cases m with
  | zero =>
    intro i j hij
    rw [dressingD_zero, Matrix.smul_apply, matrixJ_isBlockDiag i j hij, smul_zero]
  | succ k => rw [dressingD_succ]; exact projDiag_isBlockDiag _

private lemma dressingRhs_isOffBlockDiag (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (m : ℕ) (t : ℝ) :
    IsOffBlockDiag (dressingRhs p q r m t) := by
  dsimp only [dressingRhs]
  cases m with
  | zero =>
    rw [deriv_dressingW_zero, smul_zero, zero_add, dressingW_zero, mul_one, Finset.sum_range_one,
      Nat.sub_zero, dressingW_zero, dressingD_zero, one_mul, add_sub_cancel_right]
    exact matrixQ_isOffBlockDiag (p t) (q t)
  | succ k =>
    have hWoff := dressingW_succ_isOffBlockDiag p q r k
    have h1 := isOffBlockDiag_smul Complex.I (isOffBlockDiag_deriv hWoff t)
    have h2 : IsOffBlockDiag ((r t • matrixJ) * dressingW p q r (k + 1) t) :=
      isBlockDiag_mul_isOffBlockDiag (fun i j hij ↦ by
        rw [Matrix.smul_apply, matrixJ_isBlockDiag i j hij, smul_zero]) (hWoff t)
    have hqsub : IsOffBlockDiag (matrixQ (p t) (q t) * dressingW p q r (k + 1) t -
        projDiag (matrixQ (p t) (q t) * dressingW p q r (k + 1) t)) :=
      isOffBlockDiag_iff.mpr fun i j hij ↦ by
        simp only [Matrix.sub_apply, projDiag_apply, hij, ite_true, sub_self]
    rw [Finset.sum_range_succ', Nat.sub_zero, dressingW_zero, one_mul, dressingD_succ]
    have hsum_off := isOffBlockDiag_sum (Finset.range (k + 1)) fun j _ ↦
      isOffBlockDiag_mul_isBlockDiag (dressingW_succ_isOffBlockDiag p q r j t)
        (dressingD_isBlockDiag p q r (k + 1 - (j + 1)) t)
    rw [show Complex.I • deriv (dressingW p q r (k + 1)) t +
        (matrixQ (p t) (q t) + r t • matrixJ) * dressingW p q r (k + 1) t -
        (∑ j ∈ Finset.range (k + 1),
            dressingW p q r (j + 1) t * dressingD p q r (k + 1 - (j + 1)) t +
          projDiag (matrixQ (p t) (q t) * dressingW p q r (k + 1) t)) =
      Complex.I • deriv (dressingW p q r (k + 1)) t +
        (matrixQ (p t) (q t) * dressingW p q r (k + 1) t -
          projDiag (matrixQ (p t) (q t) * dressingW p q r (k + 1) t)) +
        (r t • matrixJ) * dressingW p q r (k + 1) t -
        ∑ j ∈ Finset.range (k + 1),
          dressingW p q r (j + 1) t * dressingD p q r (k + 1 - (j + 1)) t by rw [add_mul]; abel]
    exact isOffBlockDiag_sub (isOffBlockDiag_add (isOffBlockDiag_add h1 hqsub) h2) hsum_off

private lemma commutator_matrixJ_dressingW_succ (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ)
    (m : ℕ) (t : ℝ) :
    matrixJ * dressingW p q r (m + 1) t - dressingW p q r (m + 1) t * matrixJ =
      Complex.I • deriv (dressingW p q r m) t +
        (matrixQ (p t) (q t) + r t • matrixJ) * dressingW p q r m t -
        ∑ j ∈ Finset.range (m + 1), dressingW p q r j t * dressingD p q r (m - j) t := by
  rw [dressingW_succ_eq_invAdJOff_rhs,
    commutator_matrixJ_invAdJOff (dressingRhs_isOffBlockDiag p q r m t)]; rfl

/-- Formal series inverse `W⁻¹_m(t)` of the dressing series `W_m(t)`. -/
noncomputable def dressingWInv (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) :
    ℕ → ℝ → Matrix (Fin 3) (Fin 3) ℂ
  | 0, _ => 1
  | m + 1, t =>
      -∑ j : Fin (m + 1), dressingW p q r (j.1 + 1) t * dressingWInv p q r (m - j.1) t

@[simp, grind =]
theorem dressingWInv_zero (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (t : ℝ) :
    dressingWInv p q r 0 t = 1 := by simp [dressingWInv]

/-- Recursive formula for the formal inverse series `W⁻¹_{m+1}(t)`. -/
theorem dressingWInv_succ (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (m : ℕ) (t : ℝ) :
    dressingWInv p q r (m + 1) t =
      -∑ j ∈ Finset.range (m + 1), dressingW p q r (j + 1) t * dressingWInv p q r (m - j) t := by
  rw [dressingWInv,
    Fin.sum_univ_eq_sum_range (fun j ↦ dressingW p q r (j + 1) t * dressingWInv p q r (m - j) t)]

/-- Right formal series inverse identity `∑_{a+b=m} W_a(t) W⁻¹_b(t) = δ_{m,0} I`. -/
theorem dressingW_mul_dressingWInv (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (m : ℕ) (t : ℝ) :
    ∑ a ∈ Finset.range (m + 1), dressingW p q r a t * dressingWInv p q r (m - a) t =
      if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp
  | succ k =>
    rw [Finset.sum_range_succ', Nat.sub_zero, dressingW_zero, one_mul, dressingWInv_succ]; simp

/-- Left formal series inverse identity `∑_{a+b=m} W⁻¹_a(t) W_b(t) = δ_{m,0} I`. -/
theorem dressingWInv_mul_dressingW (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) :
    ∀ (m : ℕ) (t : ℝ),
      ∑ a ∈ Finset.range (m + 1), dressingWInv p q r a t * dressingW p q r (m - a) t =
        if m = 0 then 1 else 0 := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t; cases m with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ite_false]
      let Z : ℕ → Matrix (Fin 3) (Fin 3) ℂ := fun u ↦
        ∑ a ∈ Finset.range (u + 1), dressingWInv p q r a t * dressingW p q r (u - a) t
      have hconv := cauchy_assoc (fun a ↦ dressingWInv p q r a t)
        (fun b ↦ dressingW p q r b t) (fun c ↦ dressingWInv p q r c t) (k + 1)
      have hlhs : ∑ u ∈ Finset.range (k + 2), Z u * dressingWInv p q r (k + 1 - u) t =
          dressingWInv p q r (k + 1) t + Z (k + 1) := by
        rw [Finset.sum_range_succ, Nat.sub_self, dressingWInv_zero, mul_one]
        have hzero : ∑ u ∈ Finset.range (k + 1), Z u * dressingWInv p q r (k + 1 - u) t =
            Z 0 * dressingWInv p q r (k + 1) t :=
          Finset.sum_eq_single 0
            (fun u hu hu0 ↦ by dsimp only [Z]; rw [ih u (Finset.mem_range.mp hu) t]; simp [hu0])
            (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0)
        rw [hzero, show Z 0 = 1 by simp [Z], one_mul]
      have hrhs : ∑ a ∈ Finset.range (k + 2), dressingWInv p q r a t *
          (∑ b ∈ Finset.range (k + 1 - a + 1),
            dressingW p q r b t * dressingWInv p q r (k + 1 - a - b) t) =
          dressingWInv p q r (k + 1) t := by
        rw [Finset.sum_range_succ, Nat.sub_self]
        have hzero : ∑ a ∈ Finset.range (k + 1), dressingWInv p q r a t *
            (∑ b ∈ Finset.range (k + 1 - a + 1),
              dressingW p q r b t * dressingWInv p q r (k + 1 - a - b) t) = 0 :=
          Finset.sum_eq_zero fun a ha ↦ by
            have hle : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            rw [dressingW_mul_dressingWInv]; simp [show k + 1 - a ≠ 0 by omega]
        rw [hzero, zero_add]; simp
      have heq : dressingWInv p q r (k + 1) t + Z (k + 1) = dressingWInv p q r (k + 1) t := by
        rw [← hlhs, hconv, hrhs]
      simpa using congr_arg (fun X ↦ X - dressingWInv p q r (k + 1) t) heq

/-- Laurent resolvent coefficients `C_m(t) = ∑_{a+b=m} W_a(t) (-J) W⁻¹_b(t)`. -/
noncomputable def canonicalV0Coeff (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ)
    (m : ℕ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ∑ a ∈ Finset.range (m + 1), dressingW p q r a t * (-matrixJ) * dressingWInv p q r (m - a) t

theorem canonicalV0Coeff_def (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (m : ℕ) (t : ℝ) :
    canonicalV0Coeff p q r m t =
      ∑ a ∈ Finset.range (m + 1),
        dressingW p q r a t * (-matrixJ) * dressingWInv p q r (m - a) t := by rfl

@[simp, grind =]
theorem canonicalV0Coeff_zero (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (t : ℝ) :
    canonicalV0Coeff p q r 0 t = -matrixJ := by simp [canonicalV0Coeff_def]

@[simp, grind =]
theorem canonicalV0Coeff_one (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (t : ℝ) :
    canonicalV0Coeff p q r 1 t = matrixQ (p t) (q t) := by
  rw [canonicalV0Coeff_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_self, Nat.sub_zero, dressingW_zero, dressingWInv_zero, one_mul, mul_one]
  rw [dressingWInv_succ, Finset.sum_range_one, Nat.sub_zero, dressingWInv_zero, mul_one, zero_add]
  have hcomm : matrixJ * dressingW p q r 1 t - dressingW p q r 1 t * matrixJ =
      matrixQ (p t) (q t) := by
    have hc := commutator_matrixJ_dressingW_succ p q r 0 t
    rw [deriv_dressingW_zero, smul_zero, Finset.sum_range_one, Nat.sub_zero,
      dressingW_zero, dressingD_zero, mul_one, one_mul] at hc
    exact hc.trans (by abel)
  rw [← hcomm]; simp only [neg_mul, mul_neg]; abel

/-- Every coefficient `C_m(t)` is traceless: `\mathrm{Tr}(C_m(t)) = 0`. -/
theorem trace_canonicalV0Coeff (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (m : ℕ) (t : ℝ) :
    Matrix.trace (canonicalV0Coeff p q r m t) = 0 := by
  rw [canonicalV0Coeff_def, Matrix.trace_sum]
  have hcyc : ∀ a ∈ Finset.range (m + 1),
      Matrix.trace (dressingW p q r a t * (-matrixJ) * dressingWInv p q r (m - a) t) =
        Matrix.trace ((-matrixJ) * (dressingWInv p q r (m - a) t * dressingW p q r a t)) :=
    fun a _ ↦ by rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [Finset.sum_congr rfl hcyc, ← Matrix.trace_sum, ← Matrix.mul_sum]
  have hrefl : ∑ a ∈ Finset.range (m + 1), dressingWInv p q r (m - a) t * dressingW p q r a t =
      ∑ b ∈ Finset.range (m + 1), dressingWInv p q r b t * dressingW p q r (m - b) t := by
    rw [← Finset.sum_range_reflect (fun b ↦ dressingWInv p q r b t * dressingW p q r (m - b) t)
      (m + 1)]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Nat.add_sub_cancel, Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]
  rw [hrefl, dressingWInv_mul_dressingW]; split_ifs
  · simp only [mul_one, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Fin.isValue]
    norm_num
  · simp

/-- Formal intertwining identity `∑_{u=0}^m C_u(t) W_{m-u}(t) = W_m(t) (-J)`. -/
theorem canonicalV0Coeff_mul_dressingW (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (m : ℕ) (t : ℝ) :
    ∑ u ∈ Finset.range (m + 1), canonicalV0Coeff p q r u t * dressingW p q r (m - u) t =
      dressingW p q r m t * (-matrixJ) := by
  simp_rw [canonicalV0Coeff_def]
  rw [cauchy_assoc (fun a ↦ dressingW p q r a t * (-matrixJ))
    (fun b ↦ dressingWInv p q r b t) (fun c ↦ dressingW p q r c t) m]
  have hinner : ∀ a ∈ Finset.range (m + 1),
      dressingW p q r a t * (-matrixJ) *
          (∑ b ∈ Finset.range (m - a + 1),
            dressingWInv p q r b t * dressingW p q r (m - a - b) t) =
        if a = m then dressingW p q r m t * (-matrixJ) else 0 := by
    intro a ha; have hle : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [dressingWInv_mul_dressingW]; split_ifs with h1 h2
    · subst h2; simp
    · omega
    · omega
    · simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range (m + 1)) m]; simp

private lemma contDiff_projDiag {M : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    (hM : ContDiff ℝ (⊤ : ℕ∞) M) : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ projDiag (M t)) := by
  rw [contDiff_matrix_iff] at hM ⊢; intro i j; simp only [projDiag_apply]; split_ifs
  · exact hM i j
  · exact contDiff_const

private lemma contDiff_invAdJOff {M : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    (hM : ContDiff ℝ (⊤ : ℕ∞) M) : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ invAdJOff (M t)) := by
  rw [contDiff_matrix_iff] at hM ⊢; intro i j; simp only [invAdJOff_apply]; split_ifs
  · exact contDiff_const
  · exact hM 0 j
  · exact (hM i 0).neg
  · exact contDiff_const

private lemma contDiff_matrixQ_fn {p q : ℝ → Fin 2 → ℂ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hq : ContDiff ℝ (⊤ : ℕ∞) q) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ matrixQ (p t) (q t)) := by
  rw [contDiff_matrix_iff]; intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [fin3_val0, fin3_val1, fin3_val2, matrixQ_apply,
      fin3_cases_zero, fin3_cases_one, fin3_cases_two]
  all_goals first | exact contDiff_const | exact (contDiff_pi.mp hp) _ |
    exact ((contDiff_pi.mp hq) _).neg

private lemma contDiff_dressingW {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hr : ContDiff ℝ (⊤ : ℕ∞) r) :
    ∀ m, ContDiff ℝ (⊤ : ℕ∞) (dressingW p q r m)
  | 0 => by
    rw [show dressingW p q r 0 = fun _ ↦ 1 from funext fun _ ↦ dressingW_zero p q r _]
    exact contDiff_const
  | m + 1 => by
    have ih := contDiff_dressingW hp hq hr m; have hQ := contDiff_matrixQ_fn hp hq
    have hrJ : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ r t • matrixJ) := hr.smul contDiff_const
    rw [show dressingW p q r (m + 1) = fun t ↦ invAdJOff (Complex.I • deriv (dressingW p q r m) t +
        (matrixQ (p t) (q t) + r t • matrixJ) * dressingW p q r m t -
        (dressingW p q r m t * (r t • matrixJ) +
          ∑ j : Fin m, dressingW p q r j.1 t *
            projDiag (matrixQ (p t) (q t) * dressingW p q r (m - j.1) t))) from
      funext fun _ ↦ by rw [dressingW]]
    refine contDiff_invAdJOff (((contDiff_const (c := Complex.I).smul
      (contDiff_infty_deriv ih)).add (contDiff_matrix_mul (hQ.add hrJ) ih)).sub
        ((contDiff_matrix_mul ih hrJ).add (ContDiff.sum fun j _ ↦ ?_)))
    have hj_lt : j.1 < m + 1 := Nat.lt_succ_of_lt j.2
    have hm_lt : m - j.1 < m + 1 := Nat.lt_succ_of_le (Nat.sub_le m j.1)
    exact contDiff_matrix_mul (contDiff_dressingW hp hq hr j.1)
      (contDiff_projDiag (contDiff_matrix_mul hQ (contDiff_dressingW hp hq hr (m - j.1))))

private lemma contDiff_dressingWInv {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hr : ContDiff ℝ (⊤ : ℕ∞) r) :
    ∀ m, ContDiff ℝ (⊤ : ℕ∞) (dressingWInv p q r m)
  | 0 => by
    rw [show dressingWInv p q r 0 = fun _ ↦ 1 from funext fun _ ↦ dressingWInv_zero p q r _]
    exact contDiff_const
  | m + 1 => by
    rw [show dressingWInv p q r (m + 1) = fun t ↦
        -∑ j : Fin (m + 1), dressingW p q r (j.1 + 1) t * dressingWInv p q r (m - j.1) t from
      funext fun _ ↦ by rw [dressingWInv]]
    refine ContDiff.neg (ContDiff.sum fun j _ ↦ ?_)
    have hm_lt : m - j.1 < m + 1 := Nat.lt_succ_of_le (Nat.sub_le m j.1)
    exact contDiff_matrix_mul (contDiff_dressingW hp hq hr (j.1 + 1))
      (contDiff_dressingWInv hp hq hr (m - j.1))

private lemma contDiff_canonicalV0Coeff {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hr : ContDiff ℝ (⊤ : ℕ∞) r)
    (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (canonicalV0Coeff p q r m) := by
  rw [show canonicalV0Coeff p q r m = fun t ↦ ∑ a ∈ Finset.range (m + 1),
      dressingW p q r a t * (-matrixJ) * dressingWInv p q r (m - a) t from
    funext fun _ ↦ canonicalV0Coeff_def p q r m _]
  exact ContDiff.sum fun a _ ↦ contDiff_matrix_mul
    (contDiff_matrix_mul (contDiff_dressingW hp hq hr a) contDiff_const)
    (contDiff_dressingWInv hp hq hr (m - a))

private noncomputable def laurentResidual (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ)
    (m : ℕ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Complex.I • deriv (canonicalV0Coeff p q r m) t +
    ((matrixQ (p t) (q t) + r t • matrixJ) * canonicalV0Coeff p q r m t -
      canonicalV0Coeff p q r m t * (matrixQ (p t) (q t) + r t • matrixJ)) -
    (matrixJ * canonicalV0Coeff p q r (m + 1) t -
      canonicalV0Coeff p q r (m + 1) t * matrixJ)

private lemma laurentResidual_mul_dressingW_eq_zero {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hr : ContDiff ℝ (⊤ : ℕ∞) r)
    (m : ℕ) (t : ℝ) :
    ∑ u ∈ Finset.range (m + 1), laurentResidual p q r u t * dressingW p q r (m - u) t = 0 := by
  have hdiffW : ∀ k, Differentiable ℝ (dressingW p q r k) :=
    fun k ↦ (contDiff_dressingW hp hq hr k).differentiable infty_ne_zero
  have hdiffC : ∀ k, Differentiable ℝ (canonicalV0Coeff p q r k) :=
    fun k ↦ (contDiff_canonicalV0Coeff hp hq hr k).differentiable infty_ne_zero
  let A : ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun τ ↦ matrixQ (p τ) (q τ) + r τ • matrixJ
  have hprod_deriv :
      ∑ u ∈ Finset.range (m + 1),
          (Complex.I • deriv (canonicalV0Coeff p q r u) t) * dressingW p q r (m - u) t =
        (Complex.I • deriv (dressingW p q r m) t) * (-matrixJ) -
          ∑ u ∈ Finset.range (m + 1),
            canonicalV0Coeff p q r u t * (Complex.I • deriv (dressingW p q r (m - u)) t) := by
    have hfun : (fun τ ↦ ∑ u ∈ Finset.range (m + 1),
          canonicalV0Coeff p q r u τ * dressingW p q r (m - u) τ) =
        fun τ ↦ dressingW p q r m τ * (-matrixJ) :=
      funext fun τ ↦ canonicalV0Coeff_mul_dressingW p q r m τ
    have hd_lhs : deriv (fun τ ↦ ∑ u ∈ Finset.range (m + 1),
          canonicalV0Coeff p q r u τ * dressingW p q r (m - u) τ) t =
        ∑ u ∈ Finset.range (m + 1),
          (deriv (canonicalV0Coeff p q r u) t * dressingW p q r (m - u) t +
            canonicalV0Coeff p q r u t * deriv (dressingW p q r (m - u)) t) :=
      (HasDerivAt.fun_sum fun u _ ↦
        hasDerivAt_matrix_mul (hdiffC u t).hasDerivAt (hdiffW (m - u) t).hasDerivAt).deriv
    have hd_rhs : deriv (fun τ ↦ dressingW p q r m τ * (-matrixJ)) t =
        deriv (dressingW p q r m) t * (-matrixJ) := by
      have h := (hasDerivAt_matrix_mul (hdiffW m t).hasDerivAt
        (hasDerivAt_const t (-matrixJ))).deriv
      exact h.trans (by rw [Matrix.mul_zero, add_zero]; rfl)
    have hd_eq : ∑ u ∈ Finset.range (m + 1),
          (deriv (canonicalV0Coeff p q r u) t * dressingW p q r (m - u) t +
            canonicalV0Coeff p q r u t * deriv (dressingW p q r (m - u)) t) =
        deriv (dressingW p q r m) t * (-matrixJ) :=
      hd_lhs.symm.trans ((congr_arg (fun f ↦ deriv f t) hfun).trans hd_rhs)
    have hd_smul := congr_arg (fun X ↦ Complex.I • X) hd_eq
    have hterm_smul : ∀ u ∈ Finset.range (m + 1),
        Complex.I • (deriv (canonicalV0Coeff p q r u) t * dressingW p q r (m - u) t +
          canonicalV0Coeff p q r u t * deriv (dressingW p q r (m - u)) t) =
        (Complex.I • deriv (canonicalV0Coeff p q r u) t) * dressingW p q r (m - u) t +
          canonicalV0Coeff p q r u t * (Complex.I • deriv (dressingW p q r (m - u)) t) :=
      fun _ _ ↦ by rw [smul_add, Matrix.smul_mul, Matrix.mul_smul]
    rw [Finset.smul_sum, Finset.sum_congr rfl hterm_smul, Finset.sum_add_distrib,
      ← Matrix.smul_mul] at hd_smul
    exact eq_sub_of_add_eq hd_smul
  have hcommA : ∑ u ∈ Finset.range (m + 1),
        (A t * canonicalV0Coeff p q r u t - canonicalV0Coeff p q r u t * A t) *
          dressingW p q r (m - u) t =
      (A t * dressingW p q r m t) * (-matrixJ) -
        ∑ u ∈ Finset.range (m + 1),
          canonicalV0Coeff p q r u t * (A t * dressingW p q r (m - u) t) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, Matrix.mul_assoc, ← Finset.mul_sum]
    rw [canonicalV0Coeff_mul_dressingW]
  have hstep12 :
      ∑ u ∈ Finset.range (m + 1),
        (Complex.I • deriv (canonicalV0Coeff p q r u) t +
          (A t * canonicalV0Coeff p q r u t - canonicalV0Coeff p q r u t * A t)) *
          dressingW p q r (m - u) t =
      ((matrixJ * dressingW p q r (m + 1) t - dressingW p q r (m + 1) t * matrixJ) +
          ∑ j ∈ Finset.range (m + 1), dressingW p q r j t * dressingD p q r (m - j) t) *
            (-matrixJ) -
        ∑ u ∈ Finset.range (m + 1),
          canonicalV0Coeff p q r u t *
            ((matrixJ * dressingW p q r (m + 1 - u) t -
                dressingW p q r (m + 1 - u) t * matrixJ) +
              ∑ j ∈ Finset.range (m - u + 1),
                dressingW p q r j t * dressingD p q r (m - u - j) t) := by
    simp_rw [add_mul, Finset.sum_add_distrib]; rw [hprod_deriv, hcommA]
    have hlhs_rec : Complex.I • deriv (dressingW p q r m) t + A t * dressingW p q r m t =
        (matrixJ * dressingW p q r (m + 1) t - dressingW p q r (m + 1) t * matrixJ) +
          ∑ j ∈ Finset.range (m + 1), dressingW p q r j t * dressingD p q r (m - j) t :=
      eq_add_of_sub_eq (commutator_matrixJ_dressingW_succ p q r m t).symm
    have hrhs_sum :
        ∑ u ∈ Finset.range (m + 1), canonicalV0Coeff p q r u t *
          (Complex.I • deriv (dressingW p q r (m - u)) t + A t * dressingW p q r (m - u) t) =
        ∑ u ∈ Finset.range (m + 1), canonicalV0Coeff p q r u t *
          ((matrixJ * dressingW p q r (m + 1 - u) t - dressingW p q r (m + 1 - u) t * matrixJ) +
            ∑ j ∈ Finset.range (m - u + 1),
              dressingW p q r j t * dressingD p q r (m - u - j) t) :=
      Finset.sum_congr rfl fun u hu ↦ by
        have hidx : m - u + 1 = m + 1 - u := by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu); omega
        have hc := eq_add_of_sub_eq (commutator_matrixJ_dressingW_succ p q r (m - u) t).symm
        rw [show dressingW p q r (m - u + 1) t = dressingW p q r (m + 1 - u) t by rw [hidx]] at hc
        rw [hc]
    calc (Complex.I • deriv (dressingW p q r m) t) * (-matrixJ) -
          (∑ u ∈ Finset.range (m + 1),
            canonicalV0Coeff p q r u t * (Complex.I • deriv (dressingW p q r (m - u)) t)) +
          ((A t * dressingW p q r m t) * (-matrixJ) -
            ∑ u ∈ Finset.range (m + 1),
              canonicalV0Coeff p q r u t * (A t * dressingW p q r (m - u) t))
        = (Complex.I • deriv (dressingW p q r m) t + A t * dressingW p q r m t) * (-matrixJ) -
          ∑ u ∈ Finset.range (m + 1), canonicalV0Coeff p q r u t *
            (Complex.I • deriv (dressingW p q r (m - u)) t + A t * dressingW p q r (m - u) t) := by
          simp_rw [mul_add, Finset.sum_add_distrib, add_mul]; abel
      _ = _ := by rw [hlhs_rec, hrhs_sum, add_mul]
  have hD_cancel :
      (∑ j ∈ Finset.range (m + 1), dressingW p q r j t * dressingD p q r (m - j) t) * (-matrixJ) =
      ∑ u ∈ Finset.range (m + 1), canonicalV0Coeff p q r u t *
        ∑ j ∈ Finset.range (m - u + 1), dressingW p q r j t * dressingD p q r (m - u - j) t := by
    rw [← cauchy_assoc (fun u ↦ canonicalV0Coeff p q r u t)
      (fun j ↦ dressingW p q r j t) (fun k ↦ dressingD p q r k t) m, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [canonicalV0Coeff_mul_dressingW]
    calc (dressingW p q r k t * dressingD p q r (m - k) t) * (-matrixJ)
        = dressingW p q r k t * (-(dressingD p q r (m - k) t * matrixJ)) := by
            simp only [Matrix.mul_assoc, Matrix.mul_neg]
      _ = dressingW p q r k t * (-(matrixJ * dressingD p q r (m - k) t)) := by
            rw [commutator_matrixJ_of_isBlockDiag (dressingD_isBlockDiag p q r (m - k) t)]
      _ = dressingW p q r k t * (-matrixJ) * dressingD p q r (m - k) t := by
            simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]
  have hJ_cancel :
      (matrixJ * dressingW p q r (m + 1) t - dressingW p q r (m + 1) t * matrixJ) * (-matrixJ) -
        ∑ u ∈ Finset.range (m + 1), canonicalV0Coeff p q r u t *
          (matrixJ * dressingW p q r (m + 1 - u) t - dressingW p q r (m + 1 - u) t * matrixJ) =
      ∑ u ∈ Finset.range (m + 1),
        (matrixJ * canonicalV0Coeff p q r (u + 1) t - canonicalV0Coeff p q r (u + 1) t * matrixJ) *
          dressingW p q r (m - u) t := by
    have hCW_m1 := canonicalV0Coeff_mul_dressingW p q r (m + 1) t
    have hCW_lo : ∑ u ∈ Finset.range (m + 1),
          canonicalV0Coeff p q r u t * dressingW p q r (m + 1 - u) t =
        dressingW p q r (m + 1) t * (-matrixJ) - canonicalV0Coeff p q r (m + 1) t := by
      have h := hCW_m1
      rw [Finset.sum_range_succ, Nat.sub_self, dressingW_zero, mul_one] at h
      exact eq_sub_of_add_eq h
    have hCW_hi : ∑ u ∈ Finset.range (m + 1),
          canonicalV0Coeff p q r (u + 1) t * dressingW p q r (m - u) t =
        matrixJ * dressingW p q r (m + 1) t - dressingW p q r (m + 1) t * matrixJ := by
      have h := hCW_m1
      rw [Finset.sum_range_succ', Nat.sub_zero, canonicalV0Coeff_zero] at h
      have h1 := eq_sub_of_add_eq h
      simp only [Nat.add_sub_add_right] at h1
      rw [h1]; simp only [neg_mul, mul_neg]; abel
    have hshift : ∑ u ∈ Finset.range (m + 1),
          canonicalV0Coeff p q r (u + 1) t * (matrixJ * dressingW p q r (m - u) t) =
        matrixJ * (matrixJ * dressingW p q r (m + 1) t) +
          (∑ u ∈ Finset.range (m + 1),
            canonicalV0Coeff p q r u t * (matrixJ * dressingW p q r (m + 1 - u) t)) +
          canonicalV0Coeff p q r (m + 1) t * matrixJ := by
      have hs1 : ∑ v ∈ Finset.range (m + 2),
            canonicalV0Coeff p q r v t * (matrixJ * dressingW p q r (m + 1 - v) t) =
          (∑ u ∈ Finset.range (m + 1),
            canonicalV0Coeff p q r u t * (matrixJ * dressingW p q r (m + 1 - u) t)) +
          canonicalV0Coeff p q r (m + 1) t * matrixJ := by
        rw [Finset.sum_range_succ, Nat.sub_self, dressingW_zero, mul_one]
      rw [Finset.sum_range_succ', Nat.sub_zero, canonicalV0Coeff_zero] at hs1
      have hs2 := eq_sub_of_add_eq hs1
      simp only [Nat.add_sub_add_right] at hs2
      rw [hs2]; simp only [neg_mul, sub_neg_eq_add]; abel
    have hsum_J : ∑ x ∈ Finset.range (m + 1),
          canonicalV0Coeff p q r x t * (dressingW p q r (m + 1 - x) t * matrixJ) =
        (∑ u ∈ Finset.range (m + 1),
          canonicalV0Coeff p q r u t * dressingW p q r (m + 1 - u) t) * matrixJ := by
      simp_rw [← Matrix.mul_assoc, ← Finset.sum_mul]
    simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, Matrix.mul_assoc, ← Finset.mul_sum]
    rw [hsum_J, hCW_lo, hCW_hi, hshift]
    simp only [mul_neg, neg_mul, sub_mul, mul_sub, Matrix.mul_assoc]; abel
  have hres_def : ∀ u, laurentResidual p q r u t * dressingW p q r (m - u) t =
      (Complex.I • deriv (canonicalV0Coeff p q r u) t +
        (A t * canonicalV0Coeff p q r u t - canonicalV0Coeff p q r u t * A t)) *
        dressingW p q r (m - u) t -
      (matrixJ * canonicalV0Coeff p q r (u + 1) t - canonicalV0Coeff p q r (u + 1) t * matrixJ) *
        dressingW p q r (m - u) t :=
    fun u ↦ by dsimp only [laurentResidual, A]; rw [sub_mul]
  simp_rw [hres_def, Finset.sum_sub_distrib]; rw [hstep12, add_mul]
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hD_cancel, add_sub_add_right_eq_sub, hJ_cancel, sub_self]

private lemma canonicalV0Coeff_laurent_commutator {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hr : ContDiff ℝ (⊤ : ℕ∞) r) :
    ∀ (m : ℕ) (t : ℝ), laurentResidual p q r m t = 0 := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t; have hsum := laurentResidual_mul_dressingW_eq_zero hp hq hr m t
    rw [Finset.sum_range_succ, Nat.sub_self, dressingW_zero, mul_one] at hsum
    have hprev : ∑ u ∈ Finset.range m, laurentResidual p q r u t * dressingW p q r (m - u) t = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by rw [ih u (Finset.mem_range.mp hu) t, zero_mul]
    rwa [hprev, zero_add] at hsum

/-- Canonical vector field `H_k(t)` (`k ≥ 1`) extracted from the top-right entries of
`canonicalV0Coeff p q r (k + 1) t`. -/
noncomputable def canonicalH (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (k : ℕ) (t : ℝ) : Fin 2 → ℂ :=
  if k = 0 then 0 else fun j : Fin 2 ↦ canonicalV0Coeff p q r (k + 1) t 0 (Fin.succ j)

/-- Canonical vector field `G_k(t)` (`k ≥ 1`) extracted from the bottom-left entries of
`canonicalV0Coeff p q r (k + 1) t`. -/
noncomputable def canonicalG (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (k : ℕ) (t : ℝ) : Fin 2 → ℂ :=
  if k = 0 then 0 else fun i : Fin 2 ↦ canonicalV0Coeff p q r (k + 1) t (Fin.succ i) 0

/-- Canonical $2 \times 2$ matrix field `F_k(t)` (`k ≥ 1`) extracted from the bottom-right block
of `canonicalV0Coeff p q r (k + 1) t`. -/
noncomputable def canonicalF (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (k : ℕ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if k = 0 then 0 else
    Matrix.of fun i j : Fin 2 ↦ canonicalV0Coeff p q r (k + 1) t (Fin.succ i) (Fin.succ j)

theorem canonicalH_def (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (k : ℕ) (t : ℝ) :
    canonicalH p q r k t =
      if k = 0 then 0 else fun j : Fin 2 ↦ canonicalV0Coeff p q r (k + 1) t 0 (Fin.succ j) := by
  rfl

@[simp, grind =]
theorem canonicalH_apply (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) {k : ℕ} (hk : k ≥ 1)
    (t : ℝ) (j : Fin 2) :
    canonicalH p q r k t j = canonicalV0Coeff p q r (k + 1) t 0 (Fin.succ j) := by
  simp [canonicalH_def, show k ≠ 0 by omega]

theorem canonicalG_def (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (k : ℕ) (t : ℝ) :
    canonicalG p q r k t =
      if k = 0 then 0 else fun i : Fin 2 ↦ canonicalV0Coeff p q r (k + 1) t (Fin.succ i) 0 := by
  rfl

@[simp, grind =]
theorem canonicalG_apply (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) {k : ℕ} (hk : k ≥ 1)
    (t : ℝ) (i : Fin 2) :
    canonicalG p q r k t i = canonicalV0Coeff p q r (k + 1) t (Fin.succ i) 0 := by
  simp [canonicalG_def, show k ≠ 0 by omega]

theorem canonicalF_def (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) (k : ℕ) (t : ℝ) :
    canonicalF p q r k t =
      if k = 0 then 0 else
        Matrix.of fun i j : Fin 2 ↦
          canonicalV0Coeff p q r (k + 1) t (Fin.succ i) (Fin.succ j) := by rfl

@[simp, grind =]
theorem canonicalF_apply (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ) {k : ℕ} (hk : k ≥ 1)
    (t : ℝ) (i j : Fin 2) :
    canonicalF p q r k t i j = canonicalV0Coeff p q r (k + 1) t (Fin.succ i) (Fin.succ j) := by
  simp [canonicalF_def, show k ≠ 0 by omega]

/-- For every `k ≥ 1`, `canonicalV0Coeff p q r (k + 1) t` equals `blockV0` of
`(\mathrm{Tr}\, F_k, \mathbf{H}_k, \mathbf{G}_k, F_k)`. -/
theorem canonicalV0Coeff_succ_eq_blockV0 (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ)
    {k : ℕ} (hk : k ≥ 1) (t : ℝ) :
    canonicalV0Coeff p q r (k + 1) t =
      blockV0 (Matrix.trace (canonicalF p q r k t))
        (canonicalH p q r k t) (canonicalG p q r k t) (canonicalF p q r k t) := by
  have htr := trace_canonicalV0Coeff p q r (k + 1) t
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Fin.isValue] at htr
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [fin3_val0, fin3_val1, fin3_val2, blockV0_apply, fin3_cases_zero, fin3_cases_one,
      fin3_cases_two, canonicalH_apply p q r hk, canonicalG_apply p q r hk,
      canonicalF_apply p q r hk, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
      fin3_succ_zero, fin3_succ_one]
  · linear_combination htr

/-- Smoothness of `canonicalH p q r k` for smooth `(p, q, r)`. -/
theorem contDiff_canonicalH {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hr : ContDiff ℝ (⊤ : ℕ∞) r)
    (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (canonicalH p q r k) := by
  cases k with
  | zero =>
    rw [show canonicalH p q r 0 = fun _ ↦ 0 from funext fun _ ↦ by simp [canonicalH_def]]
    exact contDiff_const
  | succ k =>
    refine contDiff_pi.mpr fun j ↦ ?_
    rw [show (fun t ↦ canonicalH p q r (k + 1) t j) = fun t ↦
        canonicalV0Coeff p q r (k + 2) t 0 (Fin.succ j) from
      funext fun t ↦ canonicalH_apply p q r (Nat.succ_pos k) t j]
    exact (contDiff_matrix_iff.mp (contDiff_canonicalV0Coeff hp hq hr (k + 2))) 0 (Fin.succ j)

/-- Smoothness of `canonicalG p q r k` for smooth `(p, q, r)`. -/
theorem contDiff_canonicalG {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hr : ContDiff ℝ (⊤ : ℕ∞) r)
    (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (canonicalG p q r k) := by
  cases k with
  | zero =>
    rw [show canonicalG p q r 0 = fun _ ↦ 0 from funext fun _ ↦ by simp [canonicalG_def]]
    exact contDiff_const
  | succ k =>
    refine contDiff_pi.mpr fun i ↦ ?_
    rw [show (fun t ↦ canonicalG p q r (k + 1) t i) = fun t ↦
        canonicalV0Coeff p q r (k + 2) t (Fin.succ i) 0 from
      funext fun t ↦ canonicalG_apply p q r (Nat.succ_pos k) t i]
    exact (contDiff_matrix_iff.mp (contDiff_canonicalV0Coeff hp hq hr (k + 2))) (Fin.succ i) 0

/-- Smoothness of `canonicalF p q r k` for smooth `(p, q, r)`. -/
theorem contDiff_canonicalF {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hr : ContDiff ℝ (⊤ : ℕ∞) r)
    (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (canonicalF p q r k) := by
  cases k with
  | zero =>
    rw [show canonicalF p q r 0 = fun _ ↦ 0 from funext fun _ ↦ by simp [canonicalF_def]]
    exact contDiff_const
  | succ k =>
    refine contDiff_matrix_iff.mpr fun i j ↦ ?_
    rw [show (fun t ↦ canonicalF p q r (k + 1) t i j) = fun t ↦
        canonicalV0Coeff p q r (k + 2) t (Fin.succ i) (Fin.succ j) from
      funext fun t ↦ canonicalF_apply p q r (Nat.succ_pos k) t i j]
    exact (contDiff_matrix_iff.mp (contDiff_canonicalV0Coeff hp hq hr (k + 2)))
      (Fin.succ i) (Fin.succ j)

private lemma matrixQ_eq_blockV0 (p q : Fin 2 → ℂ) : matrixQ p q = blockV0 0 p (-q) 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [fin3_val2, matrixQ_apply, blockV0_apply, fin3_cases_one, fin3_cases_two]

private lemma hasDerivAt_blockV0 {Ff : ℝ → ℂ} {H G : ℝ → Fin 2 → ℂ}
    {F : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {Ff' : ℂ} {H' G' : Fin 2 → ℂ}
    {F' : Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (hFf : HasDerivAt Ff Ff' t) (hH : HasDerivAt H H' t)
    (hG : HasDerivAt G G' t) (hF : HasDerivAt F F' t) :
    HasDerivAt (fun τ ↦ blockV0 (Ff τ) (H τ) (G τ) (F τ)) (blockV0 Ff' H' G' F') t := by
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [fin3_val0, fin3_val1, fin3_val2, blockV0_apply,
      fin3_cases_zero, fin3_cases_one, fin3_cases_two]
  · exact hFf.neg
  · exact hasDerivAt_pi.mp hH 0
  · exact hasDerivAt_pi.mp hH 1
  · exact hasDerivAt_pi.mp hG 0
  · exact hasDerivAt_entry hF 0 0
  · exact hasDerivAt_entry hF 0 1
  · exact hasDerivAt_pi.mp hG 1
  · exact hasDerivAt_entry hF 1 0
  · exact hasDerivAt_entry hF 1 1

private lemma hasDerivAt_trace2 {F : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {t : ℝ}
    (hF : DifferentiableAt ℝ F t) :
    HasDerivAt (fun τ ↦ Matrix.trace (F τ)) (Matrix.trace (deriv F t)) t := by
  have heq : (fun τ ↦ Matrix.trace (F τ)) = fun τ ↦ F τ 0 0 + F τ 1 1 :=
    funext fun _ ↦ by simp [Matrix.trace, Fin.sum_univ_two]
  rw [heq]; rw [show Matrix.trace (deriv F t) = deriv F t 0 0 + deriv F t 1 1 by
    simp [Matrix.trace, Fin.sum_univ_two]]
  exact (hasDerivAt_entry hF.hasDerivAt 0 0).add (hasDerivAt_entry hF.hasDerivAt 1 1)

private lemma laurent_one_block {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hr : ContDiff ℝ (⊤ : ℕ∞) r)
    (t : ℝ) :
    Complex.I • blockV0 0 (deriv p t) (-deriv q t) 0 +
      ((matrixQ (p t) (q t) + r t • matrixJ) * matrixQ (p t) (q t) -
        matrixQ (p t) (q t) * (matrixQ (p t) (q t) + r t • matrixJ)) -
      (matrixJ * blockV0 (Matrix.trace (canonicalF p q r 1 t))
          (canonicalH p q r 1 t) (canonicalG p q r 1 t) (canonicalF p q r 1 t) -
        blockV0 (Matrix.trace (canonicalF p q r 1 t))
          (canonicalH p q r 1 t) (canonicalG p q r 1 t) (canonicalF p q r 1 t) * matrixJ) = 0 := by
  have hres := canonicalV0Coeff_laurent_commutator hp hq hr 1 t
  dsimp only [laurentResidual] at hres
  have hd1 : deriv (canonicalV0Coeff p q r 1) t = blockV0 0 (deriv p t) (-deriv q t) 0 := by
    have hC1 : canonicalV0Coeff p q r 1 = fun τ ↦ blockV0 0 (p τ) ((-q) τ) 0 :=
      funext fun τ ↦ by rw [canonicalV0Coeff_one, matrixQ_eq_blockV0]; rfl
    rw [hC1]
    exact (hasDerivAt_blockV0 (hasDerivAt_const t (0 : ℂ))
      (hp.differentiable infty_ne_zero t).hasDerivAt
      (hq.differentiable infty_ne_zero t).hasDerivAt.neg
      (hasDerivAt_const t (0 : Matrix (Fin 2) (Fin 2) ℂ))).deriv
  rwa [hd1, canonicalV0Coeff_one, canonicalV0Coeff_succ_eq_blockV0 p q r (k := 1) le_rfl t] at hres

private lemma laurent_succ_block {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hr : ContDiff ℝ (⊤ : ℕ∞) r)
    {k : ℕ} (hk : k ≥ 1) (t : ℝ) :
    let Bk := blockV0 (Matrix.trace (canonicalF p q r k t))
      (canonicalH p q r k t) (canonicalG p q r k t) (canonicalF p q r k t)
    let Bk1 := blockV0 (Matrix.trace (canonicalF p q r (k + 1) t))
      (canonicalH p q r (k + 1) t) (canonicalG p q r (k + 1) t) (canonicalF p q r (k + 1) t)
    Complex.I • blockV0 (Matrix.trace (deriv (canonicalF p q r k) t))
        (deriv (canonicalH p q r k) t) (deriv (canonicalG p q r k) t)
        (deriv (canonicalF p q r k) t) +
      ((matrixQ (p t) (q t) + r t • matrixJ) * Bk - Bk * (matrixQ (p t) (q t) + r t • matrixJ)) -
      (matrixJ * Bk1 - Bk1 * matrixJ) = 0 := by
  have hres := canonicalV0Coeff_laurent_commutator hp hq hr (k + 1) t
  dsimp only [laurentResidual] at hres
  have hdiffF := (contDiff_canonicalF hp hq hr k).differentiable infty_ne_zero t
  have hd : deriv (canonicalV0Coeff p q r (k + 1)) t =
      blockV0 (Matrix.trace (deriv (canonicalF p q r k) t))
        (deriv (canonicalH p q r k) t) (deriv (canonicalG p q r k) t)
        (deriv (canonicalF p q r k) t) := by
    have hCk : canonicalV0Coeff p q r (k + 1) = fun τ ↦
        blockV0 (Matrix.trace (canonicalF p q r k τ))
          (canonicalH p q r k τ) (canonicalG p q r k τ) (canonicalF p q r k τ) :=
      funext fun τ ↦ canonicalV0Coeff_succ_eq_blockV0 p q r hk τ
    rw [hCk]
    exact (hasDerivAt_blockV0 (hasDerivAt_trace2 hdiffF)
      ((contDiff_canonicalH hp hq hr k).differentiable infty_ne_zero t).hasDerivAt
      ((contDiff_canonicalG hp hq hr k).differentiable infty_ne_zero t).hasDerivAt
      hdiffF.hasDerivAt).deriv
  rwa [hd, canonicalV0Coeff_succ_eq_blockV0 p q r hk t,
    canonicalV0Coeff_succ_eq_blockV0 p q r (Nat.le_succ_of_le hk) t] at hres

/-- The canonical formal dressing sequences `(canonicalH, canonicalG, canonicalF)` satisfy
`IsLaxRecurrence p q r` for any smooth potentials `p, q, r`. -/
theorem isLaxRecurrence_canonical {p q : ℝ → Fin 2 → ℂ} {r : ℝ → ℂ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hr : ContDiff ℝ (⊤ : ℕ∞) r) :
    IsLaxRecurrence p q r (canonicalH p q r) (canonicalG p q r) (canonicalF p q r) where
  diff_p := hp.differentiable infty_ne_zero
  diff_q := hq.differentiable infty_ne_zero
  diff_H k _ := (contDiff_canonicalH hp hq hr k).differentiable infty_ne_zero
  diff_G k _ := (contDiff_canonicalG hp hq hr k).differentiable infty_ne_zero
  diff_F k _ := (contDiff_canonicalF hp hq hr k).differentiable infty_ne_zero
  h_one t := by
    have hres := laurent_one_block hp hq hr t; ext j
    have he := congr_fun (congr_fun hres 0) (Fin.succ j)
    fin_cases j <;>
      (simp only [fin2_val0, fin2_val1, fin3_succ_zero, fin3_succ_one, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, matrixQ_apply,
        matrixJ_apply, blockV0_apply, Matrix.zero_apply, fin3_cases_zero, fin3_cases_one,
        fin3_cases_two, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at he ⊢
       norm_num at he ⊢; linear_combination -he)
  g_one t := by
    have hres := laurent_one_block hp hq hr t; ext i
    have he := congr_fun (congr_fun hres (Fin.succ i)) 0
    fin_cases i <;>
      (simp only [fin2_val0, fin2_val1, fin3_succ_zero, fin3_succ_one, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, matrixQ_apply,
        matrixJ_apply, blockV0_apply, Matrix.zero_apply, fin3_cases_zero, fin3_cases_one,
        fin3_cases_two, smul_eq_mul, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply] at he ⊢
       norm_num at he ⊢; linear_combination he)
  f_one t := by
    have hCW2 := canonicalV0Coeff_mul_dressingW p q r 2 t
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hCW2
    simp only [Nat.sub_self, Nat.sub_zero, dressingW_zero, mul_one,
      canonicalV0Coeff_zero, canonicalV0Coeff_one] at hCW2
    ext i j; have hij := congr_fun (congr_fun hCW2 (Fin.succ i)) (Fin.succ j)
    rw [canonicalV0Coeff_succ_eq_blockV0 p q r (k := 1) le_rfl t, dressingW_one_eq] at hij
    fin_cases i <;> fin_cases j <;>
      (simp only [fin2_val0, fin2_val1, fin3_succ_zero, fin3_succ_one, Matrix.add_apply,
        Matrix.mul_apply, Fin.sum_univ_three, matrixQ_apply, blockV0_apply, invAdJOff_apply,
        Matrix.vecMulVec_apply, fin3_cases_zero, fin3_cases_one, fin3_cases_two] at hij ⊢
       norm_num at hij ⊢; linear_combination hij)
  f_deriv k hk t := by
    have hres := laurent_succ_block hp hq hr hk t; ext i j
    have he := congr_fun (congr_fun hres (Fin.succ i)) (Fin.succ j)
    fin_cases i <;> fin_cases j <;>
      (simp only [fin2_val0, fin2_val1, fin3_succ_zero, fin3_succ_one, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, matrixQ_apply,
        matrixJ_apply, blockV0_apply, Matrix.zero_apply, Matrix.vecMulVec_apply, fin3_cases_zero,
        fin3_cases_one, fin3_cases_two, smul_eq_mul] at he ⊢
       norm_num at he ⊢; linear_combination he)
  h_succ k hk t := by
    have hres := laurent_succ_block hp hq hr hk t; ext j
    have he := congr_fun (congr_fun hres 0) (Fin.succ j)
    fin_cases j <;>
      (simp only [fin2_val0, fin2_val1, fin3_succ_zero, fin3_succ_one, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, matrixQ_apply,
        matrixJ_apply, blockV0_apply, Matrix.zero_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.one_apply, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
        fin3_cases_zero, fin3_cases_one, fin3_cases_two, smul_eq_mul, Pi.add_apply,
        Pi.smul_apply] at he ⊢
       norm_num at he ⊢; linear_combination -he)
  g_succ k hk t := by
    have hres := laurent_succ_block hp hq hr hk t; ext i
    have he := congr_fun (congr_fun hres (Fin.succ i)) 0
    fin_cases i <;>
      (simp only [fin2_val0, fin2_val1, fin3_succ_zero, fin3_succ_one, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, matrixQ_apply,
        matrixJ_apply, blockV0_apply, Matrix.zero_apply, Matrix.mulVec, dotProduct,
        Matrix.one_apply, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, fin3_cases_zero,
        fin3_cases_one, fin3_cases_two, smul_eq_mul, Pi.sub_apply] at he ⊢
       norm_num at he ⊢; linear_combination he)

private lemma linearIndependent_cexp_one {c : ℂ} (hc : Complex.exp (c * (Real.pi : ℂ)) = -1) :
    LinearIndependent ℂ
      (fun i : Fin 2 ↦ fun t : ℝ ↦ (![Complex.exp (c * (t : ℂ)), (1 : ℂ)] : Fin 2 → ℂ) i) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have h0 := congr_fun hg 0; have hpi := congr_fun hg Real.pi
  simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one, hc] at h0 hpi
  intro i; fin_cases i
  · simp only [fin2_val0]; linear_combination (1 / 2 : ℂ) * h0 - (1 / 2 : ℂ) * hpi
  · simp only [fin2_val1]; linear_combination (1 / 2 : ℂ) * h0 + (1 / 2 : ℂ) * hpi

/-- Non-degenerate witness showing that `IsLaxRecurrence` is inhabited on smooth potentials
`p, q` with linearly independent component functions over `ℂ` and nontrivial `r`. -/
theorem exists_isLaxRecurrence_nondegenerate :
    ∃ (p q : ℝ → Fin 2 → ℂ) (r : ℝ → ℂ)
      (H G : ℕ → ℝ → Fin 2 → ℂ) (F : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      ContDiff ℝ (⊤ : ℕ∞) p ∧ ContDiff ℝ (⊤ : ℕ∞) q ∧ ContDiff ℝ (⊤ : ℕ∞) r ∧
      LinearIndependent ℂ (fun i : Fin 2 ↦ fun t : ℝ ↦ p t i) ∧
      LinearIndependent ℂ (fun i : Fin 2 ↦ fun t : ℝ ↦ q t i) ∧
      IsLaxRecurrence p q r H G F := by
  let p : ℝ → Fin 2 → ℂ := fun t ↦ ![Complex.exp (Complex.I * (t : ℂ)), 1]
  let q : ℝ → Fin 2 → ℂ := fun t ↦ ![Complex.exp (-Complex.I * (t : ℂ)), 1]
  let r : ℝ → ℂ := fun _ ↦ 1
  have hp : ContDiff ℝ (⊤ : ℕ∞) p := contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
    · exact contDiff_const
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
    · exact contDiff_const
  refine ⟨p, q, r, canonicalH p q r, canonicalG p q r, canonicalF p q r, hp, hq, contDiff_const,
    linearIndependent_cexp_one (by rw [mul_comm]; exact Complex.exp_pi_mul_I),
    linearIndependent_cexp_one (by
      rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num),
    isLaxRecurrence_canonical hp hq contDiff_const⟩

end Papers.arxiv_2211_12895
