module
/-
Source paper attribution (adapted work):
- Authors: Habibul Islam, Anna-Lena Horlemann
- Title: Galois Hull Dimensions of Gabidulin Codes
- Source: arXiv:2211.05068 (v1), https://arxiv.org/abs/2211.05068
- Copyright: Copyright (c) 2022 Habibul Islam, Anna-Lena Horlemann. Retained under License.
- License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ ;
  legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
- Disclaimer of warranties: Provided "as-is" without representations or warranties of any kind
  (see Section 5 of the CC BY 4.0 License).
- Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
  from the mathematical content of the source preprint above.
- Non-endorsement: The original authors and licensors do not endorse this adaptation.
-/

public import PaperLib.InformationTheory.Coding.Hull
public import PaperLib.InformationTheory.Coding.LCD
public import Papers.arxiv_2211_05068.GabidulinCode

/-!
# Galois Hull Dimensions of Gabidulin Codes (Section 3, Main Theorems and Errata)

This module formalizes the general theorems, corollaries, and errata counterexamples of Section 3
of Habibul Islam and Anna-Lena Horlemann, *"Galois Hull Dimensions of Gabidulin Codes"*
(`arXiv:2211.05068v1`), built on `PaperLib`'s canonical `RankMetric.gabidulinCode` and
`TauCeti`'s `RingEquiv.galoisDual`:

1. **$e$-Galois hulls, LCD codes, self-orthogonal codes, and self-dual codes** (Section 3,
   line 121):
   * `galoisHull`, `galoisHullDim`, `IsGaloisLCD`, `IsGaloisSelfOrthogonal`, `IsGaloisSelfDual`:
     defined via `galoisDual` (specializing `RingEquiv.galoisDual` to `qFrobeniusEquiv`).
   * `isGaloisLCD_iff_galoisHullDim_eq_zero`, `isGaloisSelfOrthogonal_iff_galoisHullDim_eq_finrank`,
     `galoisHullDim_eq_sub_finrank_sup`, `galoisHullDim_eq_sub_rank_fromRows`: characterizations
     of $e$-Galois LCD and self-orthogonal codes via hull dimension, and the stacked generator
     matrix rank formula $\dim(\mathrm{Hull}_e(C)) = m - \mathrm{rk}\begin{pmatrix} G \\ G^{\perp_e}
     \end{pmatrix}$.
2. **Theorem 3.1 (`\label{theorem hull1}`)** (Section 3, lines 123–175):
   * `rank_fromRows_gabidulin_galoisDual_of_le`, `rank_fromRows_gabidulin_galoisDual_of_gt`,
     `galoisHullDim_gabidulinCode_of_le`, `galoisHullDim_gabidulinCode_of_gt`,
     `galoisHullDim_gabidulinCode_of_isSelfDualBasis`.
3. **Corollaries 3.1, 3.2, and 3.3, and Hermitian self-dual existence** (Section 3,
   lines 176–209; Abstract, line 41; Section 1, line 54; Section 5, line 369):
   * `isGaloisLCD_gabidulinCode_iff` (Corollary 3.1, `\label{cor lcd}`).
   * `isGaloisSelfOrthogonal_gabidulinCode_iff`,
     `isGaloisSelfOrthogonal_gabidulinCode_iff_between` (Corollary 3.2,
     `\label{cor self-orth0-one}`).
   * `isGaloisSelfDual_gabidulinCode_half_iff` (Corollary 3.3, `\label{cor herr}`).
   * `exists_hermitianSelfDual_gabidulinCode_of_even`: existence of $(m / 2)$-Galois (Hermitian)
     self-dual Gabidulin codes of even length $m$ for even $q$.
4. **Lemma 3.2 (`\label{lemm known}`)** and **Errata Counterexamples** (Section 3, lines 211–217):
   * `isLCD_iff_isUnit_mul_transpose_of_isGeneratorMatrix` (Lemma 3.2(1)).
   * `isGaloisSelfOrthogonal_iff_matrixGaloisMul_eq_zero`,
     `isGaloisSelfDual_iff_two_mul_card_eq_and_matrixGaloisMul_eq_zero`, and
     `isHermitianSelfDual_iff_two_mul_card_eq_and_matrixGaloisMul_eq_zero` (Lemma 3.2(2) with
     the required half-length dimension condition $2k = |\iota|$ and true Hermitian exponent
     $[L : K] / 2$).
   * `counterexample_lemma3_2_part2_without_dim_eq_half` and
     `leftGaloisDual_ne_galoisDual_example3_1`.
-/

public section

namespace Papers.arxiv_2211_05068

open Module Matrix RankMetric TauCeti
open scoped Matrix

noncomputable section

/-! ### 1. $e$-Galois Hull, LCD, Self-Orthogonal, and Self-Dual Characterizations -/

section GaloisHullDefinitions

variable (K : Type*) [Field K] [Finite K]
variable {L ι : Type*} [Field L] [Finite L] [Algebra K L] [Fintype ι]

/-- The **$e$-Galois hull** $\mathrm{Hull}_e(C) = C \cap C^{\perp_e}$ of a linear code
$C \le (\iota \to L)$ (Section 2, line 75 and Section 3, line 121). -/
def galoisHull (e : ℕ) (C : LinearCode L ι) : LinearCode L ι :=
  C ⊓ galoisDual K e C

theorem galoisHull_def (e : ℕ) (C : LinearCode L ι) :
    galoisHull K e C = C ⊓ galoisDual K e C := by
  rfl

/-- At $e = 0$, the $0$-Galois hull coincides with the Euclidean hull `Submodule.euclideanHull`. -/
@[simp]
theorem galoisHull_zero_eq_euclideanHull (C : LinearCode L ι) :
    galoisHull K 0 C = C.euclideanHull := by
  rw [galoisHull_def, galoisDual_zero_eq_euclideanDual, Submodule.euclideanHull_def]

/-- The **$e$-Galois hull dimension** $\dim_L(\mathrm{Hull}_e(C))$ of a linear code
$C \le (\iota \to L)$ (Section 3, line 121). -/
def galoisHullDim (e : ℕ) (C : LinearCode L ι) : ℕ :=
  Module.finrank L (galoisHull K e C)

theorem galoisHullDim_def (e : ℕ) (C : LinearCode L ι) :
    galoisHullDim K e C = Module.finrank L (galoisHull K e C) := by
  rfl

/-- At $e = 0$, the $0$-Galois hull dimension coincides with `Submodule.hullDim`. -/
@[simp]
theorem galoisHullDim_zero_eq_hullDim (C : LinearCode L ι) :
    galoisHullDim K 0 C = C.hullDim := by
  rw [galoisHullDim_def, galoisHull_zero_eq_euclideanHull, Submodule.hullDim_def]

/-- A linear code $C \le (\iota \to L)$ is **$e$-Galois LCD** (linear complementary dual) if
$\mathrm{Hull}_e(C) = C \cap C^{\perp_e} = \{0\}$ (Section 2, line 75 and Section 3, line 121). -/
def IsGaloisLCD (e : ℕ) (C : LinearCode L ι) : Prop :=
  galoisHull K e C = ⊥

@[simp]
theorem isGaloisLCD_zero_iff_isLCD (C : LinearCode L ι) :
    IsGaloisLCD K 0 C ↔ C.IsLCD := by
  rw [IsGaloisLCD, galoisHull_def, galoisDual_zero_eq_euclideanDual, Submodule.isLCD_iff_inf_eq_bot]

/-- A linear code $C \le (\iota \to L)$ is **$e$-Galois self-orthogonal** if
$C \subseteq C^{\perp_e}$ (Section 2, line 75 and Section 3, line 121). -/
def IsGaloisSelfOrthogonal (e : ℕ) (C : LinearCode L ι) : Prop :=
  C ≤ galoisDual K e C

theorem isGaloisSelfOrthogonal_def (e : ℕ) (C : LinearCode L ι) :
    IsGaloisSelfOrthogonal K e C ↔ C ≤ galoisDual K e C :=
  Iff.rfl

@[simp]
theorem isGaloisSelfOrthogonal_zero_iff_isSelfOrthogonal (C : LinearCode L ι) :
    IsGaloisSelfOrthogonal K 0 C ↔ C.IsSelfOrthogonal := by
  rw [isGaloisSelfOrthogonal_def, galoisDual_zero_eq_euclideanDual,
    Submodule.isSelfOrthogonal_iff_le]

/-- A linear code $C \le (\iota \to L)$ is **$e$-Galois self-dual** if $C = C^{\perp_e}$
(Section 2, line 75 and Section 3, line 205). -/
def IsGaloisSelfDual (e : ℕ) (C : LinearCode L ι) : Prop :=
  C = galoisDual K e C

@[simp]
theorem isGaloisSelfDual_zero_iff_isSelfDual (C : LinearCode L ι) :
    IsGaloisSelfDual K 0 C ↔ C.IsSelfDual := by
  rw [IsGaloisSelfDual, galoisDual_zero_eq_euclideanDual, Submodule.isSelfDual_iff]

/-- **Section 3, line 121**: A linear code $C$ is $e$-Galois LCD if and only if
$\dim_L(\mathrm{Hull}_e(C)) = 0$. -/
theorem isGaloisLCD_iff_galoisHullDim_eq_zero (e : ℕ) (C : LinearCode L ι) :
    IsGaloisLCD K e C ↔ galoisHullDim K e C = 0 := by
  rw [IsGaloisLCD, galoisHullDim_def, Submodule.finrank_eq_zero]

/-- **Section 3, line 121**: A linear code $C$ is $e$-Galois self-orthogonal if and only if
$\mathrm{Hull}_e(C) = C$. -/
theorem isGaloisSelfOrthogonal_iff_galoisHull_eq_self (e : ℕ) (C : LinearCode L ι) :
    IsGaloisSelfOrthogonal K e C ↔ galoisHull K e C = C := by
  rw [isGaloisSelfOrthogonal_def, galoisHull_def, inf_eq_left]

/-- **Section 3, line 121**: A linear code $C$ is $e$-Galois self-orthogonal if and only if
$\dim_L(\mathrm{Hull}_e(C)) = \dim_L(C)$. -/
theorem isGaloisSelfOrthogonal_iff_galoisHullDim_eq_finrank (e : ℕ) (C : LinearCode L ι) :
    IsGaloisSelfOrthogonal K e C ↔ galoisHullDim K e C = Module.finrank L C := by
  rw [isGaloisSelfOrthogonal_iff_galoisHull_eq_self, galoisHullDim_def]
  exact ⟨fun h ↦ by rw [h],
    fun h ↦ Submodule.eq_of_le_of_finrank_eq (by rw [galoisHull_def]; exact inf_le_left) h⟩

/-- A linear code $C$ is $e$-Galois self-dual if and only if it is $e$-Galois self-orthogonal and
$2 \dim_L(C) = |\iota|$. -/
theorem isGaloisSelfDual_iff_isGaloisSelfOrthogonal_and_two_mul_finrank_eq
    (e : ℕ) (C : LinearCode L ι) :
    IsGaloisSelfDual K e C ↔
      IsGaloisSelfOrthogonal K e C ∧ 2 * Module.finrank L C = Fintype.card ι := by
  have hsum := finrank_add_finrank_galoisDual K e C
  constructor
  · intro hsd
    refine ⟨(isGaloisSelfOrthogonal_def K e C).mpr (le_of_eq hsd), ?_⟩
    have hdim : Module.finrank L C = Module.finrank L (galoisDual K e C) := by
      rw [← hsd]
    omega
  · rintro ⟨hso, hdim⟩
    refine Submodule.eq_of_le_of_finrank_eq ((isGaloisSelfOrthogonal_def K e C).mp hso) ?_
    omega

/-- Grassmann dimension identity for the $e$-Galois hull:
$\dim_L(\mathrm{Hull}_e(C)) = |\iota| - \dim_L(C \sqcup C^{\perp_e})$. -/
theorem galoisHullDim_eq_sub_finrank_sup (e : ℕ) (C : LinearCode L ι) :
    galoisHullDim K e C =
      Fintype.card ι - Module.finrank L ↥(C ⊔ galoisDual K e C) := by
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq C (galoisDual K e C)
  have hdual := finrank_add_finrank_galoisDual K e C
  rw [galoisHullDim_def, galoisHull_def]
  omega

/-- **Stacked generator-matrix rank formula for the $e$-Galois hull dimension** (Section 3,
lines 135–156 and 160–174): if $G$ generates $C$ and $G^{\perp_e}$ generates $C^{\perp_e}$, then
$\dim_L(\mathrm{Hull}_e(C)) = |\iota| - \mathrm{rk}(G.\text{fromRows } G^{\perp_e})$. -/
theorem galoisHullDim_eq_sub_rank_fromRows {κ μ : Type*} [Fintype κ] [Fintype μ]
    (e : ℕ) {C : LinearCode L ι} {G : Matrix κ ι L} {G_dual : Matrix μ ι L}
    (hG : G.generatedBy = C) (hG_dual : G_dual.generatedBy = galoisDual K e C) :
    galoisHullDim K e C = Fintype.card ι - (Matrix.fromRows G G_dual).rank := by
  rw [galoisHullDim_eq_sub_finrank_sup, ← Matrix.finrank_generatedBy,
    Matrix.generatedBy_fromRows, hG, hG_dual]

end GaloisHullDefinitions

/-! ### 2. Stacked Frobenius Moore Row Sets and Proof of Theorem 3.1 -/

section Theorem3_1

variable {K L ι : Type*} [Field K] [Field L] [Finite L] [Algebra K L]

/-- Periodicity of `frobeniusZVec` modulo $m = [L : K]$: shifting the Frobenius exponent by $m$
leaves $\boldsymbol{\alpha}^{q^z}$ unchanged. -/
theorem frobeniusZVec_add_finrank [Finite K] (z : ℤ) (α : ι → L) :
    frobeniusZVec K (z + (Module.finrank K L : ℤ)) α = frobeniusZVec K z α := by
  ext j
  rw [frobeniusZVec_apply, frobeniusZVec_apply, qFrobeniusEquiv_add]
  have h1 := qFrobeniusEquiv_finrank_mul K L 1
  rw [mul_one] at h1; simp [h1]

/-- For a $K$-basis $\boldsymbol{\alpha}$ of $L$ and any subset $J \subseteq \mathrm{Fin}\ m$ of row
indices of the square Frobenius Moore matrix $S$, the $L$-span of the rows indexed by $J$ has
dimension $|J|$. -/
theorem finrank_span_image_row_squareFrobeniusMooreMatrix [Finite K] [Finite ι]
    (α : Module.Basis ι K L) (J : Finset (Fin (Module.finrank K L))) :
    Module.finrank L (Submodule.span L
      ((squareFrobeniusMooreMatrix K α).row '' (J : Set (Fin (Module.finrank K L))))) = J.card := by
  have hli := (linearIndependent_row_squareFrobeniusMooreMatrix α).comp
    (Subtype.val : J → Fin (Module.finrank K L)) Subtype.val_injective
  have himg : (squareFrobeniusMooreMatrix K α).row '' (J : Set (Fin (Module.finrank K L))) =
      Set.range
        ((squareFrobeniusMooreMatrix K α).row ∘ (Subtype.val : J → Fin (Module.finrank K L))) := by
    rw [Set.range_comp, Subtype.range_coe]
  rw [himg, finrank_span_eq_card hli, Fintype.card_coe]

/-- When $0 \le e \le k$, the row-stacked matrix
$\begin{pmatrix} G \\ G^{\perp_e} \end{pmatrix}$ of
$G = \text{gabidulinGeneratorMatrix } K\ \alpha\ k$ and
$G^{\perp_e} = \text{gabidulinGaloisDualMatrix } K\ \alpha\ k\ e$ generates the same code as
`RankMetric.gabidulinCode K α (max k (Module.finrank K L - e))` (Section 3, lines 134–152). -/
theorem generatedBy_fromRows_gabidulin_galoisDual_of_le [Fintype K]
    (α : Module.Basis ι K L) {k e : ℕ} (he : e ≤ k) :
    (Matrix.fromRows (gabidulinGeneratorMatrix K α k)
      (gabidulinGaloisDualMatrix K α k e)).generatedBy =
        RankMetric.gabidulinCode K α (max k (Module.finrank K L - e)) := by
  classical
  let m := Module.finrank K L
  let M := max k (m - e)
  rw [← generatedBy_gabidulinGeneratorMatrix]
  simp only [Matrix.generatedBy_eq_span_rows]
  congr 1; ext v; simp only [Set.mem_range]
  constructor
  · rintro ⟨r | s, rfl⟩
    · refine ⟨⟨(r : ℕ), lt_of_lt_of_le r.isLt (le_max_left k (m - e))⟩, ?_⟩
      ext j; simp
    · have hs : k - e + (s : ℕ) < M := lt_of_lt_of_le (by omega) (le_max_right k (m - e))
      refine ⟨⟨k - e + (s : ℕ), hs⟩, ?_⟩
      change (gabidulinGeneratorMatrix K α M).row ⟨k - e + (s : ℕ), hs⟩ =
        (gabidulinGaloisDualMatrix K α k e).row s
      have hz : ((k + (s : ℕ) : ℕ) : ℤ) - (e : ℤ) = ((k - e + (s : ℕ) : ℕ) : ℤ) := by omega
      rw [row_gabidulinGeneratorMatrix, row_gabidulinGaloisDualMatrix, hz, frobeniusZVec_natCast]
  · rintro ⟨i, rfl⟩
    by_cases hik : (i : ℕ) < k
    · refine ⟨Sum.inl ⟨(i : ℕ), hik⟩, ?_⟩
      ext j; simp
    · have his : (i : ℕ) - (k - e) < m - k := by omega
      refine ⟨Sum.inr ⟨(i : ℕ) - (k - e), his⟩, ?_⟩
      change (gabidulinGaloisDualMatrix K α k e).row ⟨(i : ℕ) - (k - e), his⟩ =
        (gabidulinGeneratorMatrix K α M).row i
      have hz : ((k + ((i : ℕ) - (k - e)) : ℕ) : ℤ) - (e : ℤ) = ((i : ℕ) : ℤ) := by omega
      rw [row_gabidulinGaloisDualMatrix, row_gabidulinGeneratorMatrix]
      dsimp only; rw [hz, frobeniusZVec_natCast]

/-- **Proof of Theorem 3.1, Case 1 ($0 \le e \le k$)** (Section 3, lines 133–154):
For a $K$-basis $\boldsymbol{\alpha}$ of $L$ and $0 \le e \le k \le m = [L : K]$,
$$\mathrm{rk}\begin{pmatrix} G \\ G^{\perp_e} \end{pmatrix} = \max(k, m - e).$$ -/
theorem rank_fromRows_gabidulin_galoisDual_of_le [Finite K] [Fintype ι]
    (α : Module.Basis ι K L) {k e : ℕ} (hk : k ≤ Module.finrank K L) (he : e ≤ k) :
    (Matrix.fromRows (gabidulinGeneratorMatrix K α k)
      (gabidulinGaloisDualMatrix K α k e)).rank = max k (Module.finrank K L - e) := by
  let _ := Fintype.ofFinite K
  rw [← Matrix.finrank_generatedBy, generatedBy_fromRows_gabidulin_galoisDual_of_le α he,
    finrank_gabidulinCode α (max_le hk (Nat.sub_le _ _))]

/-- When $k < e < m = [L : K]$, the row-stacked matrix
$\begin{pmatrix} G \\ G^{\perp_e} \end{pmatrix}$ spans the same $L$-subspace as the rows of
`squareFrobeniusMooreMatrix K α` indexed by
$J = \{i \in \mathrm{Fin}\ m \mid i < \max(k, m - e) \lor m - (e - k) \le i\}$
(Section 3, lines 158–171). -/
theorem generatedBy_fromRows_gabidulin_galoisDual_of_gt [Finite K]
    (α : Module.Basis ι K L) {k e : ℕ} (hk : k < e) (he : e < Module.finrank K L) :
    (Matrix.fromRows (gabidulinGeneratorMatrix K α k)
      (gabidulinGaloisDualMatrix K α k e)).generatedBy =
        Submodule.span L
          ((squareFrobeniusMooreMatrix K α).row ''
            ((Finset.univ.filter fun i : Fin (Module.finrank K L) ↦
              (i : ℕ) < max k (Module.finrank K L - e) ∨
                Module.finrank K L - (e - k) ≤ (i : ℕ)) :
              Set (Fin (Module.finrank K L)))) := by
  classical
  let m := Module.finrank K L
  let S := squareFrobeniusMooreMatrix K α
  rw [Matrix.generatedBy_eq_span_rows]; congr 1; ext v
  simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r | s, rfl⟩
    · refine ⟨⟨(r : ℕ), lt_trans r.isLt (lt_trans hk he)⟩,
        Or.inl (lt_of_lt_of_le r.isLt (le_max_left k (m - e))), ?_⟩
      ext j; simp
    · by_cases hs : (s : ℕ) < e - k
      · have hi : m - (e - k) + (s : ℕ) < m := by omega
        refine ⟨⟨m - (e - k) + (s : ℕ), hi⟩, Or.inr (Nat.le_add_right _ _), ?_⟩
        change S.row ⟨m - (e - k) + (s : ℕ), hi⟩ = (gabidulinGaloisDualMatrix K α k e).row s
        have hz : (((k + (s : ℕ) : ℕ) : ℤ) - (e : ℤ)) + (m : ℤ) =
            ((m - (e - k) + (s : ℕ) : ℕ) : ℤ) := by omega
        rw [row_gabidulinGaloisDualMatrix, ← frobeniusZVec_add_finrank, hz, frobeniusZVec_natCast,
          row_squareFrobeniusMooreMatrix]
      · have hi : (s : ℕ) - (e - k) < m := by omega
        have hi_lt : (s : ℕ) - (e - k) < max k (m - e) :=
          lt_of_lt_of_le (by omega) (le_max_right k (m - e))
        refine ⟨⟨(s : ℕ) - (e - k), hi⟩, Or.inl hi_lt, ?_⟩
        change S.row ⟨(s : ℕ) - (e - k), hi⟩ = (gabidulinGaloisDualMatrix K α k e).row s
        have hz : ((k + (s : ℕ) : ℕ) : ℤ) - (e : ℤ) = (((s : ℕ) - (e - k) : ℕ) : ℤ) := by omega
        rw [row_gabidulinGaloisDualMatrix, hz, frobeniusZVec_natCast,
          row_squareFrobeniusMooreMatrix]
  · rintro ⟨i, hi_low | hi_high, rfl⟩
    · by_cases hik : (i : ℕ) < k
      · refine ⟨Sum.inl ⟨(i : ℕ), hik⟩, ?_⟩
        ext j; simp
      · have hs : (i : ℕ) + (e - k) < m - k := by omega
        refine ⟨Sum.inr ⟨(i : ℕ) + (e - k), hs⟩, ?_⟩
        change (gabidulinGaloisDualMatrix K α k e).row ⟨(i : ℕ) + (e - k), hs⟩ = S.row i
        have hz : ((k + ((i : ℕ) + (e - k)) : ℕ) : ℤ) - (e : ℤ) = ((i : ℕ) : ℤ) := by omega
        rw [row_gabidulinGaloisDualMatrix]; dsimp only
        rw [hz, frobeniusZVec_natCast, row_squareFrobeniusMooreMatrix]
    · have hs : (i : ℕ) - (m - (e - k)) < m - k := by omega
      refine ⟨Sum.inr ⟨(i : ℕ) - (m - (e - k)), hs⟩, ?_⟩
      change (gabidulinGaloisDualMatrix K α k e).row ⟨(i : ℕ) - (m - (e - k)), hs⟩ = S.row i
      have hz : (((k + ((i : ℕ) - (m - (e - k))) : ℕ) : ℤ) - (e : ℤ)) + (m : ℤ) =
          ((i : ℕ) : ℤ) := by omega
      rw [row_gabidulinGaloisDualMatrix, ← frobeniusZVec_add_finrank]
      dsimp only; rw [hz, frobeniusZVec_natCast, row_squareFrobeniusMooreMatrix]

/-- For $k < e < m$, the subset
$J = \{i \in \mathrm{Fin}\ m \mid i < \max(k, m - e) \lor m - (e - k) \le i\}$
has cardinality $\max(e, m - k)$. -/
theorem card_rowFilter_of_gt {m k e : ℕ} (hk : k < e) (he : e < m) :
    (Finset.univ.filter fun i : Fin m ↦
      (i : ℕ) < max k (m - e) ∨ m - (e - k) ≤ (i : ℕ)).card = max e (m - k) := by
  classical
  let J₁ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < max k (m - e)
  let J₂ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ m - (e - k) ≤ (i : ℕ)
  have hunion : (Finset.univ.filter fun i : Fin m ↦
      (i : ℕ) < max k (m - e) ∨ m - (e - k) ≤ (i : ℕ)) = J₁ ∪ J₂ := by ext i; simp [J₁, J₂]
  have hdisj : Disjoint J₁ J₂ := by rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hM : max k (m - e) ≤ m := by omega
  have hJ₁ : J₁ = Finset.univ.image (Fin.castLE hM) := by
    ext i; simp only [J₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hi ↦ ⟨⟨(i : ℕ), hi⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.isLt⟩
  have hcard₁ : J₁.card = max k (m - e) := by
    rw [hJ₁, Finset.card_image_of_injective _ (Fin.strictMono_castLE hM).injective,
      Finset.card_univ, Fintype.card_fin]
  let shift : Fin (e - k) → Fin m := fun t ↦ ⟨m - (e - k) + (t : ℕ), by omega⟩
  have hshift_inj : Function.Injective shift := fun a b hab ↦ Fin.ext (by
    have hval : m - (e - k) + (a : ℕ) = m - (e - k) + (b : ℕ) := congrArg Fin.val hab; omega)
  have hJ₂ : J₂ = Finset.univ.image shift := by
    ext i; simp only [J₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      refine ⟨⟨(i : ℕ) - (m - (e - k)), by omega⟩, Fin.ext ?_⟩
      change m - (e - k) + ((i : ℕ) - (m - (e - k))) = (i : ℕ); omega
    · rintro ⟨t, rfl⟩; exact Nat.le_add_right _ _
  have hcard₂ : J₂.card = e - k := by
    rw [hJ₂, Finset.card_image_of_injective _ hshift_inj, Finset.card_univ, Fintype.card_fin]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard₁, hcard₂]; omega

/-- **Proof of Theorem 3.1, Case 2 ($k + 1 \le e \le m - 1$)** (Section 3, lines 158–172):
For a $K$-basis $\boldsymbol{\alpha}$ of $L$ and $k < e < m = [L : K]$,
$$\mathrm{rk}\begin{pmatrix} G \\ G^{\perp_e} \end{pmatrix} = \max(e, m - k).$$ -/
theorem rank_fromRows_gabidulin_galoisDual_of_gt [Finite K] [Fintype ι]
    (α : Module.Basis ι K L) {k e : ℕ} (hk : k < e) (he : e < Module.finrank K L) :
    (Matrix.fromRows (gabidulinGeneratorMatrix K α k)
      (gabidulinGaloisDualMatrix K α k e)).rank = max e (Module.finrank K L - k) := by
  rw [← Matrix.finrank_generatedBy, generatedBy_fromRows_gabidulin_galoisDual_of_gt α hk he,
    finrank_span_image_row_squareFrobeniusMooreMatrix α, card_rowFilter_of_gt hk he]

/-- **Theorem 3.1 of `arXiv:2211.05068v1` (Case 1: $0 \le e \le k$)** (Section 3, lines 123–157):
Let $\boldsymbol{\alpha}$ be a self-dual basis of $L$ over $K$, and let
$G_k(\boldsymbol{\alpha})$ be a Gabidulin code of length $m = [L : K]$ and dimension $k \le m$.
For $0 \le e \le k$,
$$\dim_L\big(\mathrm{Hull}_e(G_k(\boldsymbol{\alpha}))\big) = \min(m - k, e).$$ -/
theorem galoisHullDim_gabidulinCode_of_le [Fintype K] [Fintype ι] [DecidableEq ι]
    {α : Module.Basis ι K L} (hα : IsSelfDualBasis α) {k e : ℕ}
    (hk : k ≤ Module.finrank K L) (he : e ≤ k) :
    galoisHullDim K e (RankMetric.gabidulinCode K α k) = min (Module.finrank K L - k) e := by
  have : FiniteDimensional K L := Module.Finite.of_finite
  rw [galoisHullDim_eq_sub_rank_fromRows K e (generatedBy_gabidulinGeneratorMatrix K α k)
      (generatedBy_gabidulinGaloisDualMatrix hα.isDualBasis hk e),
    ← Module.finrank_eq_card_basis α, rank_fromRows_gabidulin_galoisDual_of_le α hk he]
  omega

/-- **Theorem 3.1 of `arXiv:2211.05068v1` (Case 2: $k + 1 \le e \le m - 1$)** (Section 3,
lines 123–175): Let $\boldsymbol{\alpha}$ be a self-dual basis of $L$ over $K$, and let
$G_k(\boldsymbol{\alpha})$ be a Gabidulin code of length $m = [L : K]$ and dimension $k$.
For $k + 1 \le e \le m - 1$,
$$\dim_L\big(\mathrm{Hull}_e(G_k(\boldsymbol{\alpha}))\big) = \min(m - e, k).$$ -/
theorem galoisHullDim_gabidulinCode_of_gt [Fintype K] [Fintype ι] [DecidableEq ι]
    {α : Module.Basis ι K L} (hα : IsSelfDualBasis α) {k e : ℕ}
    (hk : k < e) (he : e < Module.finrank K L) :
    galoisHullDim K e (RankMetric.gabidulinCode K α k) = min (Module.finrank K L - e) k := by
  have : FiniteDimensional K L := Module.Finite.of_finite
  have hkm : k ≤ Module.finrank K L := le_of_lt (lt_trans hk he)
  rw [galoisHullDim_eq_sub_rank_fromRows K e (generatedBy_gabidulinGeneratorMatrix K α k)
      (generatedBy_gabidulinGaloisDualMatrix hα.isDualBasis hkm e),
    ← Module.finrank_eq_card_basis α, rank_fromRows_gabidulin_galoisDual_of_gt α hk he]
  omega

/-- **Theorem 3.1 of `arXiv:2211.05068v1` (`\label{theorem hull1}`, unified piecewise formula)**
(Section 3, lines 123–131): Let $\boldsymbol{\alpha}$ be a self-dual basis of $L$ over $K$, and
let $G_k(\boldsymbol{\alpha})$ be a Gabidulin code of length $m = [L : K]$ and dimension $k \le m$.
Then for every $0 \le e < m$,
$$\dim_L\big(\mathrm{Hull}_e(G_k(\boldsymbol{\alpha}))\big) = \begin{cases}
  \min(m - k, e) & \text{if } 0 \le e \le k, \\
  \min(m - e, k) & \text{if } k + 1 \le e \le m - 1.
\end{cases}$$ -/
theorem galoisHullDim_gabidulinCode_of_isSelfDualBasis [Fintype K] [Fintype ι] [DecidableEq ι]
    {α : Module.Basis ι K L} (hα : IsSelfDualBasis α) {k e : ℕ}
    (hk : k ≤ Module.finrank K L) (he : e < Module.finrank K L) :
    galoisHullDim K e (RankMetric.gabidulinCode K α k) =
      if e ≤ k then min (Module.finrank K L - k) e else min (Module.finrank K L - e) k := by
  split_ifs with hek
  · exact galoisHullDim_gabidulinCode_of_le hα hk hek
  · exact galoisHullDim_gabidulinCode_of_gt hα (not_le.mp hek) he

end Theorem3_1

/-! ### 3. Corollaries 3.1, 3.2, and 3.3 (LCD, Self-Orthogonal, and Self-Dual Gabidulin Codes) -/

section Corollaries

variable {K L ι : Type*} [Field K] [Fintype K] [Field L] [Finite L] [Algebra K L]
  [Fintype ι] [DecidableEq ι]

/-- **Corollary 3.1 of `arXiv:2211.05068v1` (`\label{cor lcd}`)** (Section 3, lines 176–185):
Let $\boldsymbol{\alpha}$ be a self-dual basis of $L$ over $K$, and let
$G_k(\boldsymbol{\alpha})$ be a Gabidulin code of length $m = [L : K]$ and dimension
$1 \le k \le m - 1$. Then for $0 \le e < m$, $G_k(\boldsymbol{\alpha})$ is $e$-Galois LCD if and
only if $e = 0$. -/
theorem isGaloisLCD_gabidulinCode_iff
    {α : Module.Basis ι K L} (hα : IsSelfDualBasis α) {k e : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ Module.finrank K L - 1) (he : e < Module.finrank K L) :
    IsGaloisLCD K e (RankMetric.gabidulinCode K α k) ↔ e = 0 := by
  have hkm : k ≤ Module.finrank K L := by omega
  rw [isGaloisLCD_iff_galoisHullDim_eq_zero,
    galoisHullDim_gabidulinCode_of_isSelfDualBasis hα hkm he]
  split_ifs with hek <;> omega

/-- **Corollary 3.2 of `arXiv:2211.05068v1` (`\label{cor self-orth0-one}`)** (Section 3,
lines 188–202): Let $\boldsymbol{\alpha}$ be a self-dual basis of $L$ over $K$, and let
$G_k(\boldsymbol{\alpha})$ be a Gabidulin code of length $m = [L : K]$ and dimension
$k \le m - k$. Then for $0 \le e < m$, $G_k(\boldsymbol{\alpha})$ is $e$-Galois self-orthogonal if
and only if either $e = k$ or $k + 1 \le e \le m - k$. -/
theorem isGaloisSelfOrthogonal_gabidulinCode_iff
    {α : Module.Basis ι K L} (hα : IsSelfDualBasis α) {k e : ℕ}
    (hk : k ≤ Module.finrank K L - k) (he : e < Module.finrank K L) :
    IsGaloisSelfOrthogonal K e (RankMetric.gabidulinCode K α k) ↔
      e = k ∨ (k + 1 ≤ e ∧ e ≤ Module.finrank K L - k) := by
  have hkm : k ≤ Module.finrank K L := by omega
  rw [isGaloisSelfOrthogonal_iff_galoisHullDim_eq_finrank,
    galoisHullDim_gabidulinCode_of_isSelfDualBasis hα hkm he, finrank_gabidulinCode α hkm]
  split_ifs with hek <;> omega

/-- Equivalent interval form of Corollary 3.2 (`\label{cor self-orth0-one}`): for $k \le m - k$ and
$0 \le e < m$, $G_k(\boldsymbol{\alpha})$ is $e$-Galois self-orthogonal if and only if
$k \le e \le m - k$. -/
theorem isGaloisSelfOrthogonal_gabidulinCode_iff_between
    {α : Module.Basis ι K L} (hα : IsSelfDualBasis α) {k e : ℕ}
    (hk : k ≤ Module.finrank K L - k) (he : e < Module.finrank K L) :
    IsGaloisSelfOrthogonal K e (RankMetric.gabidulinCode K α k) ↔
      k ≤ e ∧ e ≤ Module.finrank K L - k := by
  rw [isGaloisSelfOrthogonal_gabidulinCode_iff hα hk he]; omega

/-- **Corollary 3.3 of `arXiv:2211.05068v1` (`\label{cor herr}`)** (Section 3, lines 204–209):
Let $m = [L : K]$ be even, let $\boldsymbol{\alpha}$ be a self-dual basis of $L$ over $K$, and let
$G_k(\boldsymbol{\alpha})$ be a Gabidulin code of length $m$ and dimension $k = m / 2$. Then for
$0 \le e < m$, $G_k(\boldsymbol{\alpha})$ is $e$-Galois self-dual if and only if $e = m / 2$. -/
theorem isGaloisSelfDual_gabidulinCode_half_iff
    {α : Module.Basis ι K L} (hα : IsSelfDualBasis α)
    (hm_even : Even (Module.finrank K L)) {k e : ℕ}
    (hk : k = Module.finrank K L / 2) (he : e < Module.finrank K L) :
    IsGaloisSelfDual K e (RankMetric.gabidulinCode K α k) ↔ e = Module.finrank K L / 2 := by
  have : FiniteDimensional K L := Module.Finite.of_finite
  obtain ⟨r, hr⟩ := hm_even
  have hkm : k ≤ Module.finrank K L := by omega
  have hkhalf : k ≤ Module.finrank K L - k := by omega
  have h2k : 2 * Module.finrank L (RankMetric.gabidulinCode K α k) = Fintype.card ι := by
    rw [finrank_gabidulinCode α hkm, ← Module.finrank_eq_card_basis α]; omega
  rw [isGaloisSelfDual_iff_isGaloisSelfOrthogonal_and_two_mul_finrank_eq,
    and_iff_left h2k, isGaloisSelfOrthogonal_gabidulinCode_iff_between hα hkhalf he]
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- **Existence of $(m / 2)$-Galois (Hermitian) self-dual Gabidulin codes for even $q$**
(Abstract, line 41; Section 1, line 54; Section 5, line 369): combining Lemma 2.1 and Corollary 3.3,
whenever $q = |K|$ is even and $m = [L : K]$ is even, there exists a self-dual basis
$\boldsymbol{\alpha}$ of $L$ over $K$ whose half-rate Gabidulin code $G_{m/2}(\boldsymbol{\alpha})$
is $(m / 2)$-Galois (Hermitian) self-dual. -/
theorem exists_hermitianSelfDual_gabidulinCode_of_even
    (hq_even : Even (Nat.card K)) (hm_even : Even (Module.finrank K L)) :
    ∃ α : Module.Basis (Fin (Module.finrank K L)) K L,
      IsSelfDualBasis α ∧
      IsGaloisSelfDual K (Module.finrank K L / 2)
        (RankMetric.gabidulinCode K α (Module.finrank K L / 2)) := by
  have : FiniteDimensional K L := Module.Finite.of_finite
  have hm_pos : 0 < Module.finrank K L := Module.finrank_pos
  obtain ⟨α, hα⟩ := exists_isSelfDualBasis_of_even_natCard K L hq_even
  refine ⟨α, hα, ?_⟩
  exact (isGaloisSelfDual_gabidulinCode_half_iff hα hm_even rfl (by omega)).mpr rfl

end Corollaries

/-! ### 4. Lemma 3.2 (Massey LCD and Hermitian Self-Duality Criteria) and Errata Counterexamples -/

section Lemma3_2AndErrata

variable {K L ι : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
  [Fintype ι] [DecidableEq ι]

omit [Field K] [Finite L] [Algebra K L] [DecidableEq ι] in
/-- **Lemma 3.2(1) of `arXiv:2211.05068v1` (`\label{lemm known}`)** (Section 3, line 214, citing
Massey 1992 and Carlet et al. 2018): For a linear code $C \le (\iota \to L)$ with a full-row-rank
generator matrix $G$, $C$ is Euclidean LCD if and only if $G G^\top$ is non-singular (`IsUnit`). -/
theorem isLCD_iff_isUnit_mul_transpose_of_isGeneratorMatrix
    {κ : Type*} [Fintype κ] [DecidableEq κ] {C : LinearCode L ι} {G : Matrix κ ι L}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent L G.row) :
    C.IsLCD ↔ IsUnit (G * Gᵀ) :=
  LinearCode.isLCD_iff_isUnit_mul_transpose hG hli

omit [DecidableEq ι] in
/-- **Matrix Gram criterion for $e$-Galois self-orthogonality** (Section 3, line 215):
For a linear code $C \le (\iota \to L)$ with generator matrix $G$, $C$ is $e$-Galois
self-orthogonal ($C \subseteq C^{\perp_e}$) if and only if $G (G^{q^e})^\top = 0$
(`matrixGaloisMul K e G G = 0`). -/
theorem isGaloisSelfOrthogonal_iff_matrixGaloisMul_eq_zero [Finite K]
    {κ : Type*} [Fintype κ] {C : LinearCode L ι} {G : Matrix κ ι L}
    (hG : C.IsGeneratorMatrix G) (e : ℕ) :
    IsGaloisSelfOrthogonal K e C ↔ matrixGaloisMul K e G G = 0 := by
  rw [isGaloisSelfOrthogonal_def, ← (LinearCode.isGeneratorMatrix_def C G).mp hG,
    Matrix.generatedBy_le_iff]
  constructor
  · intro h; ext r s; rw [matrixGaloisMul_apply, Matrix.zero_apply]
    exact (mem_galoisDual_iff (K := K)).mp (h s) (G.row r) (Matrix.row_mem_generatedBy G r)
  · intro hzero s; rw [mem_galoisDual_iff]; intro x hx
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
    calc galoisInner K e (a ᵥ* G) (G.row s)
        = ∑ r : κ, a r * matrixGaloisMul K e G G r s := by
          simp only [galoisInner_def, Matrix.vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum,
            matrixGaloisMul_apply, Matrix.row_apply, mul_assoc]
          exact Finset.sum_comm
      _ = 0 := by rw [hzero]; simp

omit [DecidableEq ι] in
/-- **General $e$-Galois self-duality Gram criterion**: for a linear code $C \le (\iota \to L)$
with a full-row-rank $k \times |\iota|$ generator matrix $G$, $C$ is $e$-Galois self-dual if and
only if $2 k = |\iota|$ and $G (G^{q^e})^\top = 0$. -/
theorem isGaloisSelfDual_iff_two_mul_card_eq_and_matrixGaloisMul_eq_zero [Finite K]
    {κ : Type*} [Fintype κ] {C : LinearCode L ι} {G : Matrix κ ι L}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent L G.row) (e : ℕ) :
    IsGaloisSelfDual K e C ↔
      2 * Fintype.card κ = Fintype.card ι ∧ matrixGaloisMul K e G G = 0 := by
  have hdim : Module.finrank L C = Fintype.card κ := by
    rw [← (LinearCode.isGeneratorMatrix_def C G).mp hG, Matrix.generatedBy_eq_span_rows,
      finrank_span_eq_card hli]
  rw [isGaloisSelfDual_iff_isGaloisSelfOrthogonal_and_two_mul_finrank_eq, hdim,
    isGaloisSelfOrthogonal_iff_matrixGaloisMul_eq_zero hG, and_comm]

omit [DecidableEq ι] in
/-- **Lemma 3.2(2) of `arXiv:2211.05068v1` (`\label{lemm known}`, sharp repaired statement)**
(Section 3, line 215): For a linear code $C \le (\iota \to L)$ over $L / K$ of degree
$m = [L : K]$ with a full-row-rank $k \times |\iota|$ generator matrix $G$, $C$ is Hermitian
self-dual (i.e. $(m / 2)$-Galois self-dual, where $\overline{G} = G^{q^{m/2}}$) if and only if
$2 k = |\iota|$ and $G \overline{G}^\top = 0$. (In Example 3.1, line 274, this is applied with
$|\iota| = m = 4$ and $k = 2$, where $2 k = 4$ holds.) -/
theorem isHermitianSelfDual_iff_two_mul_card_eq_and_matrixGaloisMul_eq_zero [Finite K]
    {κ : Type*} [Fintype κ] {C : LinearCode L ι} {G : Matrix κ ι L}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent L G.row) :
    IsGaloisSelfDual K (Module.finrank K L / 2) C ↔
      2 * Fintype.card κ = Fintype.card ι ∧
        matrixGaloisMul K (Module.finrank K L / 2) G G = 0 :=
  isGaloisSelfDual_iff_two_mul_card_eq_and_matrixGaloisMul_eq_zero hG hli (Module.finrank K L / 2)

/-- **Counterexample to Lemma 3.2(2) without the half-length dimension condition $2k = m$**
(`README.md#formalization-notes`, Item 2): Let $[L : K] = 4$ (even) and let $\boldsymbol{\alpha}$ be
a self-dual basis
of $L$ over $K$ (for example $K = \mathbb{F}_2, L = \mathbb{F}_{2^4}$ as in Example 3.1). For the
$1$-dimensional Gabidulin code $C = G_1(\boldsymbol{\alpha})$ with full-row-rank generator matrix
$G = \text{gabidulinGeneratorMatrix } K\ \alpha\ 1$, the length $m = 4$ is even and
$G \overline{G}^\top = 0$ (where $\overline{G} = G^{q^2}$), yet $C$ has dimension $1 \ne 3 =
\dim_L(C^{\perp_2})$ and is therefore **not** Hermitian self-dual. -/
theorem counterexample_lemma3_2_part2_without_dim_eq_half [Fintype K]
    {α : Module.Basis ι K L} (hα : IsSelfDualBasis α) (hm : Module.finrank K L = 4) :
    Even (Fintype.card ι) ∧
      LinearIndependent L (gabidulinGeneratorMatrix K α 1).row ∧
      matrixGaloisMul K (Module.finrank K L / 2)
        (gabidulinGeneratorMatrix K α 1) (gabidulinGeneratorMatrix K α 1) = 0 ∧
      ¬ IsGaloisSelfDual K (Module.finrank K L / 2) (RankMetric.gabidulinCode K α 1) := by
  have : FiniteDimensional K L := Module.Finite.of_finite
  have hcard : Fintype.card ι = 4 := by rw [← Module.finrank_eq_card_basis α, hm]
  refine ⟨by rw [hcard]; decide, linearIndependent_row_gabidulinGeneratorMatrix α (by omega),
    ?_, ?_⟩
  · rw [← isGaloisSelfOrthogonal_iff_matrixGaloisMul_eq_zero
      (isGeneratorMatrix_gabidulinGeneratorMatrix K α 1),
      isGaloisSelfOrthogonal_gabidulinCode_iff_between hα (by omega) (by omega)]
    omega
  · rw [isGaloisSelfDual_iff_isGaloisSelfOrthogonal_and_two_mul_finrank_eq,
      finrank_gabidulinCode α (by omega), hcard]
    omega

omit [DecidableEq ι] in
/-- The **left-orthogonal Galois dual** $\{x \in L^\iota \mid \forall y \in C,\ x \cdot_e y = 0\}$
corresponding to the literal right-hand side of the unnumbered $e$-Galois dual display in Section 2,
lines 72–74 ($\boldsymbol{x} \cdot_e \boldsymbol{y} = 0$ instead of
$\boldsymbol{y} \cdot_e \boldsymbol{x} = 0$). Since
$\boldsymbol{x} \cdot_e \boldsymbol{y} = (\boldsymbol{y} \cdot_{m-e} \boldsymbol{x})^{q^e}$
for $0 \le e \le m$, the left-orthogonal dual with parameter $e$ equals the true $(m - e)$-Galois
dual `galoisDual K (m - e) C`. -/
theorem mem_galoisDual_sub_iff_left_galoisInner_eq_zero [Finite K]
    {e : ℕ} (he : e ≤ Module.finrank K L) (C : LinearCode L ι) (x : ι → L) :
    x ∈ galoisDual K (Module.finrank K L - e) C ↔ ∀ y ∈ C, galoisInner K e x y = 0 := by
  have : FiniteDimensional K L := Module.Finite.of_finite
  rw [mem_galoisDual_iff]
  have hiff : ∀ y : ι → L,
      (galoisInner K (Module.finrank K L - e) y x = 0 ↔ galoisInner K e x y = 0) := fun y ↦ by
    have hpow : (galoisInner K (Module.finrank K L - e) y x) ^ (Nat.card K ^ e) =
        galoisInner K e x y := by
      rw [galoisInner_def, galoisInner_def]
      calc (∑ i : ι, y i * x i ^ (Nat.card K ^ (Module.finrank K L - e))) ^ (Nat.card K ^ e)
          = qFrobeniusEquiv K L (e : ℤ)
              (∑ i : ι, y i * x i ^ (Nat.card K ^ (Module.finrank K L - e))) := by
            rw [qFrobeniusEquiv_natCast_apply]
        _ = ∑ i : ι, qFrobeniusEquiv K L (e : ℤ) (y i) *
              qFrobeniusEquiv K L (e : ℤ) (x i ^ (Nat.card K ^ (Module.finrank K L - e))) := by
            simp [map_sum, map_mul]
        _ = ∑ i : ι, x i * y i ^ (Nat.card K ^ e) := Finset.sum_congr rfl fun i _ ↦ by
            rw [qFrobeniusEquiv_natCast_apply, qFrobeniusEquiv_natCast_apply, ← pow_mul, ← pow_add,
              Nat.sub_add_cancel he, pow_natCard_pow_finrank K L, mul_comm]
    rw [← hpow, pow_eq_zero_iff (Nat.pos_iff_ne_zero.mp (Nat.pow_pos Finite.card_pos))]
  exact ⟨fun h y hy ↦ (hiff y).mp (h y hy), fun h y hy ↦ (hiff y).mpr (h y hy)⟩

/-- **Counterexample to the left-orthogonal typo in the unnumbered $e$-Galois dual display
(Section 2, lines 72–74)** (`README.md#formalization-notes`, Item 1): In the setting of Example 3.1
($m = 4, k = 2, e = 1$) with a self-dual basis $\boldsymbol{\alpha}$, the left-orthogonal dual
$\{x \mid \forall y \in G_2(\boldsymbol{\alpha}),\ x \cdot_1 y = 0\} =
G_2(\boldsymbol{\alpha})^{\perp_3}$ does **not** coincide with the true right-orthogonal $1$-Galois
dual $G_2(\boldsymbol{\alpha})^{\perp_1}$ (`galoisDual K 1`). -/
theorem leftGaloisDual_ne_galoisDual_example3_1 [Fintype K]
    {α : Module.Basis ι K L} (hα : IsSelfDualBasis α) (hm : Module.finrank K L = 4) :
    galoisDual K (Module.finrank K L - 1) (RankMetric.gabidulinCode K α 2) ≠
      galoisDual K 1 (RankMetric.gabidulinCode K α 2) := by
  have : FiniteDimensional K L := Module.Finite.of_finite
  intro heq
  have hle3 : galoisDual K 1 (RankMetric.gabidulinCode K α 2) ≤
      RankMetric.gabidulinCode K α 3 := by
    have hsup := generatedBy_fromRows_gabidulin_galoisDual_of_le α (k := 2) (e := 1) (by decide)
    rw [Matrix.generatedBy_fromRows, generatedBy_gabidulinGeneratorMatrix,
      generatedBy_gabidulinGaloisDualMatrix hα.isDualBasis (by omega) 1,
      show max 2 (Module.finrank K L - 1) = 3 by omega] at hsup
    exact le_sup_right.trans hsup.le
  have hrow3_mem : (gabidulinGeneratorMatrix K α 4).row ⟨3, by decide⟩ ∈
      RankMetric.gabidulinCode K α 3 := by
    apply hle3
    rw [← heq, show Module.finrank K L - 1 = 3 by omega,
      ← generatedBy_gabidulinGaloisDualMatrix hα.isDualBasis (by omega) 3]
    have hrow_eq : (gabidulinGeneratorMatrix K α 4).row ⟨3, by decide⟩ =
        (gabidulinGaloisDualMatrix K α 2 3).row ⟨0, by omega⟩ := by
      have hz : (((2 + 0 : ℕ) : ℤ) - ((3 : ℕ) : ℤ)) + (Module.finrank K L : ℤ) =
          ((3 : ℕ) : ℤ) := by omega
      rw [row_gabidulinGeneratorMatrix, row_gabidulinGaloisDualMatrix, ← frobeniusZVec_add_finrank]
      dsimp only; rw [hz, frobeniusZVec_natCast]
    rw [hrow_eq]; exact Matrix.row_mem_generatedBy _ _
  have h4_le_3 : RankMetric.gabidulinCode K α 4 ≤ RankMetric.gabidulinCode K α 3 := by
    rw [← generatedBy_gabidulinGeneratorMatrix, ← generatedBy_gabidulinGeneratorMatrix,
      Matrix.generatedBy_le_iff]
    intro r
    fin_cases r
    · have h0 : (gabidulinGeneratorMatrix K α 4).row ⟨0, by decide⟩ =
          (gabidulinGeneratorMatrix K α 3).row ⟨0, by decide⟩ := by simp
      simpa [h0] using Matrix.row_mem_generatedBy (gabidulinGeneratorMatrix K α 3) ⟨0, by decide⟩
    · have h1 : (gabidulinGeneratorMatrix K α 4).row ⟨1, by decide⟩ =
          (gabidulinGeneratorMatrix K α 3).row ⟨1, by decide⟩ := by simp
      simpa [h1] using Matrix.row_mem_generatedBy (gabidulinGeneratorMatrix K α 3) ⟨1, by decide⟩
    · have h2 : (gabidulinGeneratorMatrix K α 4).row ⟨2, by decide⟩ =
          (gabidulinGeneratorMatrix K α 3).row ⟨2, by decide⟩ := by simp
      simpa [h2] using Matrix.row_mem_generatedBy (gabidulinGeneratorMatrix K α 3) ⟨2, by decide⟩
    · rwa [generatedBy_gabidulinGeneratorMatrix]
  have hdim := Submodule.finrank_mono h4_le_3
  rw [finrank_gabidulinCode α (by omega), finrank_gabidulinCode α (by omega)] at hdim
  omega

end Lemma3_2AndErrata

end

end Papers.arxiv_2211_05068
