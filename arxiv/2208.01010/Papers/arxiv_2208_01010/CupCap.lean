module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihan Jin, István Tomon, "Ramsey numbers
   of semi-algebraic and semi-linear hypergraphs", arXiv:2208.01010,
   https://arxiv.org/abs/2208.01010, DOI: https://doi.org/10.1016/j.jctb.2023.07.002. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Monotone.RowMonotone
public import PaperLib.Combinatorics.Hypergraph.SemiAlgebraicMulticolor
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Streamlining Matrices: Burkill–Mirsky and Cup–Cap Submatrices

This module formalizes Section 3.2's matrix streamlining results from `main.tex` (lines 334–418)
in `namespace Papers.arxiv_2208_01010` under standard Lean axioms:

1. **Burkill–Mirsky–Kalmanson theorem and sharpness** (`lemma:monotone` and following Remark):
   `rowMonotone_submatrix`, `burkillMirsky_ceil`, and `burkillMirsky_sharpness`, bridging
   `Matrix.IsRowIncreasing`, `Matrix.IsRowDecreasing`, `Matrix.IsRowMonotone`, and
   `Matrix.burkillMirskyExtremalMatrix` from `PaperLib.Order.Monotone.RowMonotone`.
2. **Cup, cap, and cupcap matrices** (`IsCup`, `IsCap`, `IsCupCapMatrix`): definitions and closure
   under negation, positive affine row scaling/shifting, column order embeddings, and
   `Matrix.negRows`.
3. **Multicolor 3-uniform semi-algebraic Ramsey and weak Lemma 11** (`lemma:multicolor`,
   `multicolorThreeRamsey_rpow_log`, `exists_cupCap_submatrix_weak`): deriving the
   `(log N)^δ` cupcap bound from `SemiAlgebraicMulticolor.lean`.
4. **Quantitative Lemma 11** (`lemma:convex`, `exists_cupCap_submatrix`): via `cupCapThreshold`
   with `cupCapThreshold_one_le`, the dyadic band step `cupCapThreshold_step`, the `t = 2` base
   case `cupCapThreshold_two_right`, and `cupCapThreshold_le_two_pow`, yielding `c > 0` and
   `N' ≥ c * (Real.log N)^(1/q)`.
5. **`q = 1` sharpness and non-vacuity witness** (`cupCap_one_sharpness`, `cupCapWitnessMatrix`).
-/

public section

namespace Papers.arxiv_2208_01010

open Finset MvPolynomial SignType TauCeti TauCeti.UniformHypergraph

/-! ### 1. Burkill–Mirsky–Kalmanson Row-Monotone Theorem and Sharpness -/

section Lemma10

/-- Real-exponent Burkill–Mirsky row-monotone submatrix bound (floor form). -/
theorem rowMonotone_submatrix {q N : ℕ} (hN : 1 ≤ N) {M : Matrix (Fin q) (Fin N) ℝ}
    (hinj : ∀ i : Fin q, Function.Injective (M i)) :
    1 ≤ ⌊(N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))⌋₊ ∧
      (N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ)) - 1 <
        (⌊(N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))⌋₊ : ℝ) ∧
      ∃ ι : Fin ⌊(N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))⌋₊ ↪o Fin N,
        (M.submatrix id ι).IsRowMonotone :=
  Matrix.exists_isRowMonotone_submatrix_of_injective_rpow hN hinj

/-- Exact ceiling form of the Burkill–Mirsky row-monotone submatrix bound: for any `q, N : ℕ`
and any `q × N` real matrix with injective rows, there exists a `q × ⌈N^(1/2^q)⌉₊`
row-monotone column submatrix. -/
theorem burkillMirsky_ceil (q N : ℕ) {M : Matrix (Fin q) (Fin N) ℝ}
    (hinj : ∀ i : Fin q, Function.Injective (M i)) :
    (N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ)) ≤ (⌈(N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))⌉₊ : ℝ) ∧
      ∃ ι : Fin ⌈(N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))⌉₊ ↪o Fin N,
        (M.submatrix id ι).IsRowMonotone := by
  refine ⟨Nat.le_ceil _, ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hQ_ne : ((1 : ℝ) / (2 ^ q : ℝ)) ≠ 0 := by positivity
    have hc0 : ⌈((0 : ℕ) : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))⌉₊ = 0 := by
      rw [Nat.cast_zero, Real.zero_rpow hQ_ne, Nat.ceil_zero]
    let ι : Fin ⌈((0 : ℕ) : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))⌉₊ ↪o Fin 0 :=
      (Fin.castOrderIso hc0).toOrderEmbedding
    exact ⟨ι, fun _ ↦ Or.inl fun a ↦ Fin.elim0 (ι a)⟩
  · set k : ℕ := ⌈(N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))⌉₊
    have hpow : (k - 1) ^ (2 ^ q) + 1 ≤ N := by
      by_cases hk1 : k ≤ 1
      · have hsub : k - 1 = 0 := by omega
        rw [hsub, zero_pow (pow_ne_zero q two_ne_zero), zero_add]
        exact hNpos
      · have hk2 : 2 ≤ k := by omega
        have hlt : ((k - 1 : ℕ) : ℝ) < (N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ)) := by
          have h := Nat.ceil_lt_add_one
            (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ)))
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          change (k : ℝ) < (N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ)) + 1 at h
          linarith
        have hQ_ne : (2 ^ q : ℕ) ≠ 0 := pow_ne_zero q two_ne_zero
        have hlt_pow : (((k - 1) ^ (2 ^ q) : ℕ) : ℝ) < (N : ℝ) := by
          calc
            (((k - 1) ^ (2 ^ q) : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) ^ (2 ^ q) := by push_cast; rfl
            _ < ((N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))) ^ (2 ^ q) :=
              pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) hQ_ne
            _ = (N : ℝ) := by
              rw [one_div, ← Nat.cast_ofNat (n := 2), ← Nat.cast_pow]
              exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg N) hQ_ne
        have hlt_nat : (k - 1) ^ (2 ^ q) < N := by exact_mod_cast hlt_pow
        omega
    exact Matrix.exists_isRowMonotone_submatrix_of_injective_of_le hpow hinj

/-- Sharpness of the Burkill–Mirsky exponent `N^(1/2^q)`: for every `q : ℕ` and `1 ≤ n`,
`Matrix.burkillMirskyExtremalMatrix q n` (`N = n^(2^q)`) has injective rows and every
row-monotone submatrix has at most `n` columns. -/
theorem burkillMirsky_sharpness {q n : ℕ} (hn : 1 ≤ n) :
    (∀ i : Fin q, Function.Injective (Matrix.burkillMirskyExtremalMatrix q n i)) ∧
      ∀ (m : ℕ) (ι : Fin m ↪o Fin (n ^ (2 ^ q))),
        ((Matrix.burkillMirskyExtremalMatrix q n).submatrix id ι).IsRowMonotone → m ≤ n := by
  refine ⟨Matrix.injective_burkillMirskyExtremalMatrix hn, fun m ι hι ↦ ?_⟩
  by_contra! hm
  have hle : n + 1 ≤ m := hm
  exact Matrix.not_exists_isRowMonotone_burkillMirskyExtremalMatrix hn
    ⟨(Fin.castLEOrderEmb hle).trans ι, hι.submatrix_id_orderEmbedding (Fin.castLEOrderEmb hle)⟩

end Lemma10

/-! ### 2. Cup, Cap, and Cup–Cap Matrices -/

section CupCapDefs

/-- A sequence `x : J → ℝ` over a preorder `J` is a **cup** if `2 * x j ≤ x i + x ℓ` for all
`i < j < ℓ`. -/
def IsCup {J : Type*} [Preorder J] (x : J → ℝ) : Prop :=
  ∀ ⦃i j ℓ : J⦄, i < j → j < ℓ → 2 * x j ≤ x i + x ℓ

theorem isCup_def {J : Type*} [Preorder J] (x : J → ℝ) :
    IsCup x = (∀ ⦃i j ℓ : J⦄, i < j → j < ℓ → 2 * x j ≤ x i + x ℓ) := by rfl

@[simp, grind =]
theorem isCup_iff {J : Type*} [Preorder J] {x : J → ℝ} :
    IsCup x ↔ ∀ ⦃i j ℓ : J⦄, i < j → j < ℓ → 2 * x j ≤ x i + x ℓ := Iff.rfl

/-- A sequence `x : J → ℝ` over a preorder `J` is a **cap** if `x i + x ℓ ≤ 2 * x j` for all
`i < j < ℓ`. -/
def IsCap {J : Type*} [Preorder J] (x : J → ℝ) : Prop :=
  ∀ ⦃i j ℓ : J⦄, i < j → j < ℓ → x i + x ℓ ≤ 2 * x j

theorem isCap_def {J : Type*} [Preorder J] (x : J → ℝ) :
    IsCap x = (∀ ⦃i j ℓ : J⦄, i < j → j < ℓ → x i + x ℓ ≤ 2 * x j) := by rfl

@[simp, grind =]
theorem isCap_iff {J : Type*} [Preorder J] {x : J → ℝ} :
    IsCap x ↔ ∀ ⦃i j ℓ : J⦄, i < j → j < ℓ → x i + x ℓ ≤ 2 * x j := Iff.rfl

/-- A matrix `M : Matrix I J ℝ` is **cupcap** if it is row-monotone and every row is either a cup
or a cap. -/
def IsCupCapMatrix {I J : Type*} [Preorder J] (M : Matrix I J ℝ) : Prop :=
  M.IsRowMonotone ∧ ∀ i : I, IsCup (M i) ∨ IsCap (M i)

theorem isCupCapMatrix_def {I J : Type*} [Preorder J] (M : Matrix I J ℝ) :
    IsCupCapMatrix M = (M.IsRowMonotone ∧ ∀ i : I, IsCup (M i) ∨ IsCap (M i)) := by rfl

@[simp, grind =]
theorem isCupCapMatrix_iff {I J : Type*} [Preorder J] {M : Matrix I J ℝ} :
    IsCupCapMatrix M ↔ M.IsRowMonotone ∧ ∀ i : I, IsCup (M i) ∨ IsCap (M i) := Iff.rfl

theorem isCup_neg_iff {J : Type*} [Preorder J] {x : J → ℝ} :
    IsCup (fun j ↦ -x j) ↔ IsCap x := by
  simp only [isCup_iff, isCap_iff]
  exact ⟨fun h i j ℓ hij hjℓ ↦ by linarith [h hij hjℓ],
    fun h i j ℓ hij hjℓ ↦ by linarith [h hij hjℓ]⟩

theorem isCap_neg_iff {J : Type*} [Preorder J] {x : J → ℝ} :
    IsCap (fun j ↦ -x j) ↔ IsCup x := by
  simp only [isCup_iff, isCap_iff]
  exact ⟨fun h i j ℓ hij hjℓ ↦ by linarith [h hij hjℓ],
    fun h i j ℓ hij hjℓ ↦ by linarith [h hij hjℓ]⟩

theorem IsCup.neg {J : Type*} [Preorder J] {x : J → ℝ} (h : IsCup x) :
    IsCap (fun j ↦ -x j) :=
  isCap_neg_iff.mpr h

theorem IsCap.neg {J : Type*} [Preorder J] {x : J → ℝ} (h : IsCap x) :
    IsCup (fun j ↦ -x j) :=
  isCup_neg_iff.mpr h

theorem IsCup.affine {J : Type*} [Preorder J] {x : J → ℝ} {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (h : IsCup x) : IsCup (fun j ↦ a * x j + b) := fun i j ↦ by
  intro ℓ hij hjℓ
  have h0 : 0 ≤ a * (x i + x ℓ - 2 * x j) := mul_nonneg ha (sub_nonneg.mpr (h hij hjℓ))
  linarith

theorem IsCap.affine {J : Type*} [Preorder J] {x : J → ℝ} {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (h : IsCap x) : IsCap (fun j ↦ a * x j + b) := fun i j ↦ by
  intro ℓ hij hjℓ
  have h0 : 0 ≤ a * (2 * x j - (x i + x ℓ)) := mul_nonneg ha (sub_nonneg.mpr (h hij hjℓ))
  linarith

theorem isCup_affine_iff {J : Type*} [Preorder J] {x : J → ℝ} {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsCup (fun j ↦ a * x j + b) ↔ IsCup x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.affine ha.le b⟩
  have heq : (fun j ↦ (1 / a) * (a * x j + b) + (-b / a)) = x := by
    ext j; field_simp [ha.ne']; ring
  exact heq ▸ h.affine (by positivity) (-b / a)

theorem isCap_affine_iff {J : Type*} [Preorder J] {x : J → ℝ} {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsCap (fun j ↦ a * x j + b) ↔ IsCap x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.affine ha.le b⟩
  have heq : (fun j ↦ (1 / a) * (a * x j + b) + (-b / a)) = x := by
    ext j; field_simp [ha.ne']; ring
  exact heq ▸ h.affine (by positivity) (-b / a)

theorem IsCup.comp_strictMono {J J' : Type*} [Preorder J] [Preorder J'] {x : J → ℝ}
    (h : IsCup x) {ι : J' → J} (hι : StrictMono ι) : IsCup (x ∘ ι) :=
  fun _ _ _ hij hjℓ ↦ h (hι hij) (hι hjℓ)

theorem IsCap.comp_strictMono {J J' : Type*} [Preorder J] [Preorder J'] {x : J → ℝ}
    (h : IsCap x) {ι : J' → J} (hι : StrictMono ι) : IsCap (x ∘ ι) :=
  fun _ _ _ hij hjℓ ↦ h (hι hij) (hι hjℓ)

theorem isCup_of_le_two {N : ℕ} (hN : N ≤ 2) (x : Fin N → ℝ) : IsCup x :=
  fun i j ℓ hij hjℓ ↦ by omega

theorem isCap_of_le_two {N : ℕ} (hN : N ≤ 2) (x : Fin N → ℝ) : IsCap x :=
  fun i j ℓ hij hjℓ ↦ by omega

theorem IsCupCapMatrix.submatrix_id_strictMono {I J J' : Type*} [Preorder J] [Preorder J']
    {M : Matrix I J ℝ} (hM : IsCupCapMatrix M) {ι : J' → J} (hι : StrictMono ι) :
    IsCupCapMatrix (M.submatrix id ι) :=
  ⟨hM.1.submatrix_id_strictMono hι,
    fun i ↦ (hM.2 i).imp (fun h ↦ h.comp_strictMono hι) (fun h ↦ h.comp_strictMono hι)⟩

theorem IsCupCapMatrix.submatrix_id_orderEmbedding {I J J' : Type*} [Preorder J] [Preorder J']
    {M : Matrix I J ℝ} (hM : IsCupCapMatrix M) (ι : J' ↪o J) :
    IsCupCapMatrix (M.submatrix id ι) :=
  hM.submatrix_id_strictMono ι.strictMono

theorem IsCupCapMatrix.submatrix_id_right {I I' J : Type*} [Preorder J]
    {M : Matrix I J ℝ} (hM : IsCupCapMatrix M) (σ : I' → I) :
    IsCupCapMatrix (M.submatrix σ id) :=
  ⟨hM.1.submatrix_id_right σ, fun i' ↦ hM.2 (σ i')⟩

theorem isCupCapMatrix_negRows_iff {I J : Type*} [Preorder J] (p : I → Prop)
    [DecidablePred p] {M : Matrix I J ℝ} :
    IsCupCapMatrix (M.negRows p) ↔ IsCupCapMatrix M := by
  simp only [isCupCapMatrix_iff, Matrix.isRowMonotone_negRows_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  by_cases hi : p i
  · rw [Matrix.negRows_row_of_pos M hi, isCup_neg_iff, isCap_neg_iff, or_comm]
  · rw [Matrix.negRows_row_of_neg M hi]

theorem isRowMonotone_of_le_two {I : Type*} {N : ℕ} (hN : N ≤ 2) {M : Matrix I (Fin N) ℝ}
    (hinj : ∀ i : I, Function.Injective (M i)) : M.IsRowMonotone := by
  intro i
  rcases lt_or_ge N 2 with hlt | hge
  · have : Subsingleton (Fin N) := Fin.subsingleton_iff_le_one.mpr (by omega)
    exact Matrix.isRowMonotone_of_subsingleton M i
  · have hN2 : N = 2 := by omega
    subst hN2
    rcases lt_trichotomy (M i 0) (M i 1) with hlt | heq | hgt
    · left; intro a b hab; fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | exact hlt
    · exact absurd (hinj i heq) (by decide)
    · right; intro a b hab; fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | exact hgt

theorem isCupCapMatrix_of_isRowMonotone_of_le_two {I : Type*} {N : ℕ} (hN : N ≤ 2)
    {M : Matrix I (Fin N) ℝ} (hM : M.IsRowMonotone) : IsCupCapMatrix M :=
  ⟨hM, fun i ↦ Or.inl (isCup_of_le_two hN (M i))⟩

end CupCapDefs

/-! ### 3. Multicolor 3-Uniform Semi-Algebraic Ramsey and Weak Lemma 11 -/

section Lemma12AndWeak

/-- **3-uniform multicolor semi-algebraic Ramsey theorem**: for every complexity `(d, D, m)` and
number of colors `1 ≤ s`, there exists `δ > 0` such that every covering `s`-coloring of `Fin N`
whose color classes are semi-algebraic of complexity `(d, D, m)` contains a monochromatic clique
of size at least `(Real.log N)^δ`. -/
theorem multicolorThreeRamsey_rpow_log (d D m s : ℕ) (hs : 1 ≤ s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) (F : Fin s → UniformHypergraph 3 (Fin N)),
      IsSemiAlgCoveringColoring d D m F →
      ∃ c : Fin s, (Real.log (N : ℝ)) ^ δ ≤ ((F c).cliqueNum : ℝ) :=
  exists_multicolor_three_clique_rpow_log d D m s hs

private noncomputable def secDiffPoly (q : ℕ) (i : Fin q) : MvPolynomial (Fin 3 × Fin q) ℝ :=
  MvPolynomial.X (0, i) - MvPolynomial.C 2 * MvPolynomial.X (1, i) + MvPolynomial.X (2, i)

private lemma secDiffPoly_totalDegree_le_one (q : ℕ) (i : Fin q) :
    (secDiffPoly q i).totalDegree ≤ 1 := by
  have hx0 : (MvPolynomial.X (0, i) : MvPolynomial (Fin 3 × Fin q) ℝ).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_X _).le
  have hx1 : (MvPolynomial.C (2 : ℝ) * MvPolynomial.X (1, i) :
      MvPolynomial (Fin 3 × Fin q) ℝ).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    calc (MvPolynomial.C (2 : ℝ) : MvPolynomial (Fin 3 × Fin q) ℝ).totalDegree +
          (MvPolynomial.X (1, i) : MvPolynomial (Fin 3 × Fin q) ℝ).totalDegree
        ≤ 0 + 1 := add_le_add (by simp) (MvPolynomial.totalDegree_X _).le
      _ = 1 := by norm_num
  have hx2 : (MvPolynomial.X (2, i) : MvPolynomial (Fin 3 × Fin q) ℝ).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_X _).le
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le ((TauCeti.UniformHypergraph.totalDegree_sub_le _ _).trans (max_le hx0 hx1)) hx2)

private lemma semiAlgEval_secDiffPoly {q N : ℕ} (P : Fin N → Fin q → ℝ) (i : Fin q)
    (a b c : Fin N) :
    semiAlgEval P (secDiffPoly q i) ![a, b, c] = P a i - 2 * P b i + P c i := by
  have h0 : ![a, b, c] 0 = a := rfl
  have h1 : ![a, b, c] 1 = b := rfl
  have h2 : ![a, b, c] 2 = c := rfl
  simp only [secDiffPoly, semiAlgEval_def, map_add, map_sub, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, h0, h1, h2]

private lemma nat_pow_le_rpow_inv {a q N : ℕ} (h : a ^ (2 ^ q) ≤ N) :
    (a : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ)) := by
  have hR : (a : ℝ) ^ ((2 ^ q : ℕ) : ℝ) ≤ (N : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast h
  calc (a : ℝ) = ((a : ℝ) ^ ((2 ^ q : ℕ) : ℝ)) ^ ((1 : ℝ) / (2 ^ q : ℝ)) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_pow, Nat.cast_ofNat,
          one_div, mul_inv_cancel₀ (by positivity), Real.rpow_one]
    _ ≤ (N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hR (by positivity)

/-- **Weak quantitative cupcap submatrix lemma**: for every `q : ℕ`, there exists `δ > 0` such
that every `q × N` real matrix with injective rows contains a `q × N'` cupcap submatrix with
`(Real.log N)^δ ≤ N'`. -/
theorem exists_cupCap_submatrix_weak (q : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) (M : Matrix (Fin q) (Fin N) ℝ),
      (∀ i : Fin q, Function.Injective (M i)) →
      ∃ (N' : ℕ) (ι : Fin N' ↪o Fin N),
        (Real.log (N : ℝ)) ^ δ ≤ (N' : ℝ) ∧ IsCupCapMatrix (M.submatrix id ι) := by
  let p : ℕ := Fintype.card (Fin q → SignType)
  have hp : 1 ≤ p := Fintype.card_pos
  obtain ⟨β, hβ, hcf⟩ := multicolorThreeRamsey_rpow_log q 1 q p hp
  let A : ℝ := 1 / (2 * (2 ^ q : ℝ))
  have hApos : 0 < A := by positivity
  let Kcut : ℕ := Nat.ceil (4 / A ^ 2) + 1
  let Mcut : ℕ := max (4 ^ (2 ^ q)) (2 ^ Kcut)
  have hMcut4 : 4 ≤ Mcut := le_trans
    (Nat.le_self_pow (pow_ne_zero q two_ne_zero) 4) (le_max_left _ _)
  let L : ℝ := Real.log (Mcut : ℝ)
  have h1L : 1 < L := (Real.lt_log_iff_exp_lt (by positivity)).mpr
    (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : _ < (4 : ℝ)))
      (by exact_mod_cast hMcut4))
  have hlogL : 0 < Real.log L := Real.log_pos h1L
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δ : ℝ := min (β / 2) (Real.log 2 / Real.log L)
  have hδpos : 0 < δ := lt_min (half_pos hβ) (div_pos hlog2 hlogL)
  refine ⟨δ, hδpos, fun N M hinj ↦ ?_⟩
  rcases lt_trichotomy N 1 with hN0 | rfl | hN2
  · obtain rfl : N = 0 := by omega
    exact ⟨0, Fin.castLEOrderEmb le_rfl, by simp [hδpos.ne'],
      isCupCapMatrix_of_isRowMonotone_of_le_two (by decide)
        (Matrix.isRowMonotone_of_subsingleton _)⟩
  · exact ⟨1, Fin.castLEOrderEmb le_rfl, by simp [hδpos.ne'],
      isCupCapMatrix_of_isRowMonotone_of_le_two (by decide)
        (Matrix.isRowMonotone_of_subsingleton _)⟩
  · by_cases hsmall : N ≤ Mcut
    · refine ⟨2, Fin.castLEOrderEmb hN2, ?_,
        isCupCapMatrix_of_isRowMonotone_of_le_two le_rfl
          (isRowMonotone_of_le_two le_rfl fun i ↦
            (hinj i).comp (Fin.castLEOrderEmb hN2).injective)⟩
      have hlog_le : Real.log (N : ℝ) ≤ L :=
        Real.log_le_log (by positivity) (by exact_mod_cast hsmall)
      by_cases hlog1 : Real.log (N : ℝ) ≤ 1
      · exact (Real.rpow_le_one (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
          hlog1 hδpos.le).trans (by norm_num)
      · push Not at hlog1
        calc (Real.log (N : ℝ)) ^ δ
            ≤ L ^ δ := Real.rpow_le_rpow (by linarith) hlog_le hδpos.le
          _ ≤ L ^ (Real.log 2 / Real.log L) :=
              Real.rpow_le_rpow_of_exponent_le h1L.le (min_le_right _ _)
          _ = 2 := by
              rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ hlogL.ne',
                Real.exp_log zero_lt_two]
    · push Not at hsmall
      set N₀ : ℕ := ⌊(N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))⌋₊
      obtain ⟨_, _, ι₀, hι₀⟩ := rowMonotone_submatrix (by omega : 1 ≤ N) hinj
      let M₀ : Matrix (Fin q) (Fin N₀) ℝ := M.submatrix id ι₀
      let P : Fin N₀ → Fin q → ℝ := fun a i ↦ M₀ i a
      let eCol : (Fin q → SignType) ≃ Fin p := Fintype.equivFin _
      let F : Fin p → UniformHypergraph 3 (Fin N₀) := fun c ↦
        semiAlgHypergraph P (secDiffPoly q) (fun s ↦ decide (s = eCol.symm c))
      have hcov : IsSemiAlgCoveringColoring q 1 q F := by
        refine ⟨fun e he ↦ ?_, fun c ↦ IsSemiAlgOrder.isSemiAlg
          ⟨P, secDiffPoly q, fun s ↦ decide (s = eCol.symm c),
            secDiffPoly_totalDegree_le_one q, rfl⟩⟩
        exact ⟨eCol (semiAlgSignVec P (secDiffPoly q) (e.orderEmbOfFin he)),
          (mem_semiAlgHypergraph_edges_of_card he).mpr (by simp)⟩
      obtain ⟨c, hc⟩ := hcf N₀ F hcov
      obtain ⟨C, hC⟩ := (F c).exists_isNClique_cliqueNum (by decide : 1 ≤ 3)
      let k : ℕ := (F c).cliqueNum
      let ιC : Fin k ↪o Fin N₀ := C.orderEmbOfFin hC.2
      have hcupcap : IsCupCapMatrix (M.submatrix id (ιC.trans ι₀)) := by
        change IsCupCapMatrix (M₀.submatrix id ιC)
        refine ⟨hι₀.submatrix_id_orderEmbedding ιC, fun i ↦ ?_⟩
        let f := eCol.symm c
        have hsign : ∀ {a b d : Fin k}, a < b → b < d →
            SignType.sign (M₀ i (ιC a) - 2 * M₀ i (ιC b) + M₀ i (ιC d)) = f i := by
          intro a b d hab hbd
          let t : Fin 3 → Fin N₀ := ![ιC a, ιC b, ιC d]
          have ht : StrictMono t := fun x y hxy ↦ by
            fin_cases x <;> fin_cases y <;>
              first | exact absurd hxy (by decide) | exact ιC.strictMono hab |
                exact ιC.strictMono hbd | exact ιC.strictMono (hab.trans hbd)
          have hmem : Finset.univ.image t ∈ (F c).edges := by
            refine hC.1 (by rw [Finset.card_image_of_injective _ ht.injective, Finset.card_fin])
              fun x hx ↦ ?_
            rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
            fin_cases r <;> exact Finset.orderEmbOfFin_mem C hC.2 _
          have hsvec := (image_mem_semiAlgHypergraph_edges_of_strictMono ht).mp hmem
          simp only [decide_eq_true_eq] at hsvec
          simpa [semiAlgSignVec_apply, semiAlgEval_secDiffPoly, P, t] using congrFun hsvec i
        cases hfi : f i with
        | zero =>
          left; intro a b d hab hbd
          have hs := (hsign hab hbd).trans hfi
          rcases lt_trichotomy (M₀ i (ιC a) - 2 * M₀ i (ιC b) + M₀ i (ιC d)) 0 with h | h | h
          · rw [sign_neg h] at hs; cases hs
          · change 2 * M₀ i (ιC b) ≤ M₀ i (ιC a) + M₀ i (ιC d); linarith
          · rw [sign_pos h] at hs; cases hs
        | pos =>
          left; intro a b d hab hbd
          have hs := (hsign hab hbd).trans hfi
          rcases lt_trichotomy (M₀ i (ιC a) - 2 * M₀ i (ιC b) + M₀ i (ιC d)) 0 with h | h | h
          · rw [sign_neg h] at hs; cases hs
          · rw [h, sign_zero] at hs; cases hs
          · change 2 * M₀ i (ιC b) ≤ M₀ i (ιC a) + M₀ i (ιC d); linarith
        | neg =>
          right; intro a b d hab hbd
          have hs := (hsign hab hbd).trans hfi
          rcases lt_trichotomy (M₀ i (ιC a) - 2 * M₀ i (ιC b) + M₀ i (ιC d)) 0 with h | h | h
          · change M₀ i (ιC a) + M₀ i (ιC d) ≤ 2 * M₀ i (ιC b); linarith
          · rw [h, sign_zero] at hs; cases hs
          · rw [sign_pos h] at hs; cases hs
      refine ⟨k, ιC.trans ι₀, ?_, hcupcap⟩
      have hN4q : 4 ^ (2 ^ q) ≤ N := (le_max_left _ _).trans hsmall.le
      have hNK : 2 ^ Kcut ≤ N := (le_max_right _ _).trans hsmall.le
      have h4_rpow : (4 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ)) := nat_pow_le_rpow_inv hN4q
      have hN₀_ge : (N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ)) / 2 ≤ (N₀ : ℝ) := by
        linarith [Nat.lt_floor_add_one ((N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ)))]
      have hlogN₀_pos : 0 < Real.log (N₀ : ℝ) := Real.log_pos (by linarith)
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have hlog_cmp : A * Real.log (N : ℝ) ≤ Real.log (N₀ : ℝ) := by
        have hhalf : (1 / (2 ^ q : ℝ)) * Real.log (N : ℝ) - Real.log 2 ≤ Real.log (N₀ : ℝ) := by
          calc (1 / (2 ^ q : ℝ)) * Real.log (N : ℝ) - Real.log 2
              = Real.log ((N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))) - Real.log 2 := by
                rw [Real.log_rpow hNpos]
            _ = Real.log ((N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ)) / 2) :=
                (Real.log_div (Real.rpow_pos_of_pos hNpos _).ne' two_ne_zero).symm
            _ ≤ Real.log (N₀ : ℝ) := Real.log_le_log (by positivity) hN₀_ge
        have hK2 : 2 * 2 ^ q ≤ Kcut := by
          have hA2_real : ((2 * 2 ^ q : ℕ) : ℝ) ≤ 4 / A ^ 2 := by
            have h2q : (1 : ℝ) ≤ (2 ^ q : ℝ) := by exact_mod_cast Nat.one_le_two_pow
            have hdiv : 4 / A ^ 2 = 16 * (2 ^ q : ℝ) ^ 2 := by
              dsimp [A]; rw [div_pow, one_pow, div_div_eq_mul_div, div_one]; ring
            rw [hdiv]; push_cast; nlinarith
          have hA2 : 2 * 2 ^ q ≤ Nat.ceil (4 / A ^ 2) := by
            exact_mod_cast hA2_real.trans (Nat.le_ceil _)
          omega
        have h2_ge : (2 : ℝ) ^ ((2 * 2 ^ q : ℕ) : ℝ) ≤ (N : ℝ) := by
          rw [Real.rpow_natCast]
          exact_mod_cast (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hK2 |>.trans hNK)
        have hlogN_ge : 2 * (2 ^ q : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
          calc 2 * (2 ^ q : ℝ) * Real.log 2
              = ((2 * 2 ^ q : ℕ) : ℝ) * Real.log 2 := by push_cast; ring
            _ = Real.log ((2 : ℝ) ^ ((2 * 2 ^ q : ℕ) : ℝ)) :=
                (Real.log_rpow zero_lt_two _).symm
            _ ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) h2_ge
        have hAeq : A * Real.log (N : ℝ) = (1 / (2 ^ q : ℝ)) * Real.log (N : ℝ) -
            (1 / (2 * (2 ^ q : ℝ))) * Real.log (N : ℝ) := by dsimp [A]; ring
        have hsub : Real.log 2 ≤ (1 / (2 * (2 ^ q : ℝ))) * Real.log (N : ℝ) := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
        linarith
      have hA2log : 1 ≤ A ^ 2 * Real.log (N : ℝ) := by
        have hK_le : 4 / A ^ 2 ≤ (Kcut : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
        have hN_pow : (2 : ℝ) ^ (Kcut : ℝ) ≤ (N : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast hNK
        have hlogN : (Kcut : ℝ) * (1 / 2 : ℝ) ≤ Real.log (N : ℝ) := by
          calc (Kcut : ℝ) * (1 / 2 : ℝ)
              ≤ (Kcut : ℝ) * Real.log 2 :=
                mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg _)
            _ = Real.log ((2 : ℝ) ^ (Kcut : ℝ)) := (Real.log_rpow zero_lt_two _).symm
            _ ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) hN_pow
        have hhalf : (4 / A ^ 2) * (1 / 2 : ℝ) = 2 / A ^ 2 := by ring
        have h2_le : 2 / A ^ 2 ≤ Real.log (N : ℝ) := by linarith
        rw [div_le_iff₀ (by positivity)] at h2_le
        linarith
      have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := (Real.le_log_iff_exp_le hNpos).mpr
        ((lt_trans Real.exp_one_lt_d9 (by norm_num : (4 : ℝ) > _)).le.trans (by
          exact_mod_cast (le_trans (Nat.le_self_pow (pow_ne_zero q two_ne_zero) 4) hN4q)))
      have hpow_step : (Real.log (N : ℝ)) ^ (β / 2) ≤ (Real.log (N₀ : ℝ)) ^ β := by
        calc (Real.log (N : ℝ)) ^ (β / 2)
            = (1 : ℝ) ^ (β / 2) * (Real.log (N : ℝ)) ^ (β / 2) := by simp
          _ ≤ (A ^ 2 * Real.log (N : ℝ)) ^ (β / 2) * (Real.log (N : ℝ)) ^ (β / 2) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow zero_le_one hA2log (half_pos hβ).le) (by positivity)
          _ = (A ^ 2 * Real.log (N : ℝ) * Real.log (N : ℝ)) ^ (β / 2) := by
              rw [← Real.mul_rpow (by positivity) (by positivity)]
          _ = ((A * Real.log (N : ℝ)) ^ (2 : ℕ)) ^ (β / 2) := by congr 1; ring
          _ = (A * Real.log (N : ℝ)) ^ β := by
              rw [← Real.rpow_natCast (A * Real.log (N : ℝ)) 2,
                ← Real.rpow_mul (by positivity)]
              congr 1; ring
          _ ≤ (Real.log (N₀ : ℝ)) ^ β := Real.rpow_le_rpow (by positivity) hlog_cmp hβ.le
      calc (Real.log (N : ℝ)) ^ δ
          ≤ (Real.log (N : ℝ)) ^ (β / 2) :=
            Real.rpow_le_rpow_of_exponent_le hlogN_ge1 (min_le_left _ _)
        _ ≤ (Real.log (N₀ : ℝ)) ^ β := hpow_step
        _ ≤ (k : ℝ) := hc

end Lemma12AndWeak

/-! ### 4. Full Quantitative Lemma 11 -/

section FullLemma11

/-- Witness property for the `cupCapThreshold` recursion: `M : Matrix (Fin q) (Fin N) ℝ`
contains either a `q × s` all-cap submatrix or a `q × t` cupcap submatrix with a cup row. -/
def IsCupCapWitness {q N : ℕ} (M : Matrix (Fin q) (Fin N) ℝ) (s t : ℕ) : Prop :=
  (∃ ι : Fin s ↪o Fin N,
      IsCupCapMatrix (M.submatrix id ι) ∧ ∀ i : Fin q, IsCap (M.submatrix id ι i)) ∨
    (∃ ι : Fin t ↪o Fin N,
      IsCupCapMatrix (M.submatrix id ι) ∧ ∃ i : Fin q, IsCup (M.submatrix id ι i))

theorem isCupCapWitness_def {q N : ℕ} (M : Matrix (Fin q) (Fin N) ℝ) (s t : ℕ) :
    IsCupCapWitness M s t =
      ((∃ ι : Fin s ↪o Fin N,
          IsCupCapMatrix (M.submatrix id ι) ∧ ∀ i : Fin q, IsCap (M.submatrix id ι i)) ∨
        (∃ ι : Fin t ↪o Fin N,
          IsCupCapMatrix (M.submatrix id ι) ∧ ∃ i : Fin q, IsCup (M.submatrix id ι i))) := by
  rfl

/-- Threshold predicate: every `q × N` row-increasing real matrix satisfies
`IsCupCapWitness M s t`. -/
def IsCupCapThreshold (q s t N : ℕ) : Prop :=
  ∀ M : Matrix (Fin q) (Fin N) ℝ, M.IsRowIncreasing → IsCupCapWitness M s t

theorem isCupCapThreshold_def (q s t N : ℕ) :
    IsCupCapThreshold q s t N =
      (∀ M : Matrix (Fin q) (Fin N) ℝ, M.IsRowIncreasing → IsCupCapWitness M s t) := by rfl

/-- Smallest `N` such that every `q × N` row-increasing real matrix contains either a `q × s`
all-cap submatrix or a `q × t` cupcap submatrix with at least one cup row. -/
noncomputable def cupCapThreshold (q s t : ℕ) : ℕ :=
  sInf {N : ℕ | IsCupCapThreshold q s t N}

theorem cupCapThreshold_def (q s t : ℕ) :
    cupCapThreshold q s t = sInf {N : ℕ | IsCupCapThreshold q s t N} := by rfl

private lemma isCupCapWitness_of_submatrix {q N N' s t : ℕ} {M : Matrix (Fin q) (Fin N') ℝ}
    {ι₀ : Fin N ↪o Fin N'} (h : IsCupCapWitness (M.submatrix id ι₀) s t) :
    IsCupCapWitness M s t := by
  rcases h with ⟨ι, hcc, hcap⟩ | ⟨ι, hcc, i, hcup⟩
  · exact Or.inl ⟨ι.trans ι₀, hcc, hcap⟩
  · exact Or.inr ⟨ι.trans ι₀, hcc, i, hcup⟩

theorem IsCupCapThreshold.of_le {q s t N N' : ℕ} (hNN' : N ≤ N')
    (h : IsCupCapThreshold q s t N) : IsCupCapThreshold q s t N' := fun M hM ↦
  isCupCapWitness_of_submatrix
    (h (M.submatrix id (Fin.castLEOrderEmb hNN'))
      (hM.submatrix_id_strictMono (Fin.castLEOrderEmb hNN').strictMono))

private lemma le_of_isCupCapThreshold {q s t N : ℕ} (h : IsCupCapThreshold q s t N) :
    min s t ≤ N := by
  let M : Matrix (Fin q) (Fin N) ℝ := Matrix.of fun _ j ↦ (j.1 : ℝ)
  have hM : M.IsRowIncreasing := fun _ _ _ hab ↦ Nat.cast_lt.mpr hab
  rcases h M hM with ⟨ι, _, _⟩ | ⟨ι, _, _⟩
  · exact (min_le_left s t).trans (by simpa using Fintype.card_le_of_injective ι ι.injective)
  · exact (min_le_right s t).trans (by simpa using Fintype.card_le_of_injective ι ι.injective)

private def prependEmb {N m : ℕ} (j₀ : Fin N) (ι : Fin m ↪o Fin N)
    (hpos : ∀ r : Fin m, j₀ < ι r) : Fin (m + 1) ↪o Fin N :=
  OrderEmbedding.ofStrictMono (Fin.cons j₀ ι) fun a b hab ↦ by
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => exact absurd hab (lt_irrefl _)
      | succ b => simpa using hpos b
    | succ a =>
      induction b using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ b => simpa using ι.strictMono (Fin.succ_lt_succ_iff.mp hab)

private def appendEmb {N m : ℕ} (ι : Fin m ↪o Fin N) (jN : Fin N)
    (hlt : ∀ r : Fin m, ι r < jN) : Fin (m + 1) ↪o Fin N :=
  OrderEmbedding.ofStrictMono (Fin.snoc ι jN) fun a b hab ↦ by
    induction a using Fin.lastCases with
    | last => exact absurd hab (not_lt_of_ge (Fin.le_last _))
    | cast a =>
      induction b using Fin.lastCases with
      | last => simpa using hlt a
      | cast b => simpa using ι.strictMono (Fin.castSucc_lt_castSucc_iff.mp hab)

private lemma isCupCapThreshold_of_le_two_left {q s t : ℕ} (hs : s ≤ 2) :
    IsCupCapThreshold q s t s := fun M hM ↦
  Or.inl ⟨Fin.castLEOrderEmb le_rfl,
    isCupCapMatrix_of_isRowMonotone_of_le_two hs hM.isRowMonotone,
    fun i ↦ isCap_of_le_two hs (M i)⟩

private lemma isCupCapThreshold_of_le_two_right {q s t : ℕ} (hq : 1 ≤ q) (ht : t ≤ 2) :
    IsCupCapThreshold q s t t := fun M hM ↦
  Or.inr ⟨Fin.castLEOrderEmb le_rfl,
    isCupCapMatrix_of_isRowMonotone_of_le_two ht hM.isRowMonotone,
    ⟨0, hq⟩, isCup_of_le_two ht (M ⟨0, hq⟩)⟩

private lemma isCupCapThreshold_one_step {s t A B : ℕ} (hs : 3 ≤ s) (ht : 3 ≤ t)
    (hA : 1 ≤ A) (hB : 1 ≤ B)
    (htA : IsCupCapThreshold 1 (s - 1) t A) (htB : IsCupCapThreshold 1 s (t - 1) B) :
    IsCupCapThreshold 1 s t (A + B) := fun M hM ↦ by
  let N := A + B
  have hN2 : 2 ≤ N := by omega
  let x : Fin N → ℝ := M 0
  have hx : StrictMono x := hM 0
  let j₀ : Fin N := ⟨0, by omega⟩
  let jN : Fin N := ⟨N - 1, by omega⟩
  have hj₀N : j₀ < jN := Fin.mk_lt_mk.mpr (by omega)
  let mid : ℝ := (x j₀ + x jN) / 2
  let Shi : Finset (Fin N) := Finset.univ.filter fun j ↦ mid ≤ x j
  let Slo : Finset (Fin N) := Finset.univ.filter fun j ↦ x j < mid
  have hpart : #Shi + #Slo = N := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := fun j ↦ mid ≤ x j)
    simpa [Shi, Slo, not_le] using h
  rcases le_or_gt A #Shi with hhi | hlo_lt
  · let ιS : Fin A ↪o Fin N := (Fin.castLEOrderEmb hhi).trans (Shi.orderEmbOfFin rfl)
    have hS_mem : ∀ r : Fin A, mid ≤ x (ιS r) := fun r ↦
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Shi rfl _)).2
    have hS_pos : ∀ r : Fin A, j₀ < ιS r := fun r ↦ by
      by_contra! hle
      have hle' : ιS r = j₀ := le_antisymm hle (Fin.mk_le_mk.mpr (Nat.zero_le _))
      have hlt : x j₀ < mid := by dsimp [mid]; linarith [hx hj₀N]
      have hge : mid ≤ x j₀ := hle' ▸ hS_mem r
      linarith
    rcases htA (M.submatrix id ιS) (hM.submatrix_id_strictMono ιS.strictMono) with
      ⟨κ, _, hcap⟩ | ⟨κ, hcc, i, hcup⟩
    · rcases s with _ | s; · omega
      let ι : Fin (s + 1) ↪o Fin N := prependEmb j₀ (κ.trans ιS) fun r ↦ hS_pos (κ r)
      have hcap' : ∀ i : Fin 1, IsCap (M.submatrix id ι i) := fun i a b c hab hbc ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        change x (ι a) + x (ι c) ≤ 2 * x (ι b)
        induction b using Fin.cases with
        | zero => exact absurd hab (Fin.not_lt_zero _)
        | succ b' =>
          induction c using Fin.cases with
          | zero => exact absurd hbc (Fin.not_lt_zero _)
          | succ c' =>
            have hbc' : b' < c' := Fin.succ_lt_succ_iff.mp hbc
            induction a using Fin.cases with
            | zero =>
              have hxb : mid ≤ x (ι b'.succ) := by
                simpa [ι, prependEmb] using hS_mem (κ b')
              have hxc : x (ι c'.succ) ≤ x jN :=
                hx.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt (ι c'.succ).isLt))
              have hxa : ι 0 = j₀ := rfl
              rw [hxa]; dsimp [mid] at hxb; linarith
            | succ a' =>
              have hab' : a' < b' := Fin.succ_lt_succ_iff.mp hab
              simpa [ι, prependEmb] using hcap 0 hab' hbc'
      exact Or.inl ⟨ι, ⟨(hM.submatrix_id_strictMono ι.strictMono).isRowMonotone,
        fun i ↦ Or.inr (hcap' i)⟩, hcap'⟩
    · exact Or.inr ⟨κ.trans ιS, hcc, i, hcup⟩
  · have hlo : B ≤ #Slo := by omega
    let ιS : Fin B ↪o Fin N := (Fin.castLEOrderEmb hlo).trans (Slo.orderEmbOfFin rfl)
    have hS_mem : ∀ r : Fin B, x (ιS r) < mid := fun r ↦
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Slo rfl _)).2
    have hS_lt : ∀ r : Fin B, ιS r < jN := fun r ↦ by
      by_contra! hge
      have hge' : ιS r = jN := le_antisymm
        (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt (ιS r).isLt)) hge
      have hlt : mid < x jN := by dsimp [mid]; linarith [hx hj₀N]
      have hmem : x jN < mid := hge' ▸ hS_mem r
      linarith
    rcases htB (M.submatrix id ιS) (hM.submatrix_id_strictMono ιS.strictMono) with
      ⟨κ, hcc, hcap⟩ | ⟨κ, _, i, hcup⟩
    · exact Or.inl ⟨κ.trans ιS, hcc, hcap⟩
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      rcases t with _ | t; · omega
      let ι : Fin (t + 1) ↪o Fin N := appendEmb (κ.trans ιS) jN fun r ↦ hS_lt (κ r)
      have hcup' : IsCup (M.submatrix id ι 0) := fun a b c hab hbc ↦ by
        change 2 * x (ι b) ≤ x (ι a) + x (ι c)
        induction a using Fin.lastCases with
        | last => exact absurd hab (not_lt_of_ge (Fin.le_last _))
        | cast a' =>
          induction b using Fin.lastCases with
          | last => exact absurd hbc (not_lt_of_ge (Fin.le_last _))
          | cast b' =>
            have hab' : a' < b' := Fin.castSucc_lt_castSucc_iff.mp hab
            induction c using Fin.lastCases with
            | last =>
              have hxb : x (ι b'.castSucc) < mid := by
                simpa [ι, appendEmb] using hS_mem (κ b')
              have hxa : x j₀ ≤ x (ι a'.castSucc) :=
                hx.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
              have hxc : ι (Fin.last t) = jN := by simp [ι, appendEmb]
              rw [hxc]; dsimp [mid] at hxb; linarith
            | cast c' =>
              have hbc' : b' < c' := Fin.castSucc_lt_castSucc_iff.mp hbc
              simpa [ι, appendEmb] using hcup hab' hbc'
      exact Or.inr ⟨ι, ⟨(hM.submatrix_id_strictMono ι.strictMono).isRowMonotone, fun j ↦ by
        obtain rfl : j = 0 := Subsingleton.elim j 0; exact Or.inl hcup'⟩, 0, hcup'⟩

private lemma isCupCapThreshold_one_pow :
    ∀ k s t : ℕ, s + t = k → IsCupCapThreshold 1 s t (2 ^ (s + t)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s t hst
    by_cases hbase : s ≤ 2 ∨ t ≤ 2
    · rcases hbase with hs | ht
      · have hle : s ≤ 2 ^ (s + t) := by
          rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
          · exact Nat.zero_le _
          · exact Nat.one_le_two_pow
          · exact le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
        exact (isCupCapThreshold_of_le_two_left hs).of_le hle
      · have hle : t ≤ 2 ^ (s + t) := by
          rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
          · exact Nat.zero_le _
          · exact Nat.one_le_two_pow
          · exact le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
        exact (isCupCapThreshold_of_le_two_right (by decide) ht).of_le hle
    · push Not at hbase
      have hA := ih (s - 1 + t) (by omega) (s - 1) t rfl
      have hB := ih (s + (t - 1)) (by omega) s (t - 1) rfl
      have hpow : 2 ^ (s - 1 + t) + 2 ^ (s + (t - 1)) = 2 ^ (s + t) := by
        rw [show s - 1 + t = s + t - 1 by omega, show s + (t - 1) = s + t - 1 by omega,
          ← two_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [← hpow]
      exact isCupCapThreshold_one_step hbase.1 hbase.2 Nat.one_le_two_pow Nat.one_le_two_pow hA hB

private lemma exists_half_pow_lt {x : ℝ} (hx : 0 < x) : ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) < x := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hx (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨k, lt_of_le_of_lt
    (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ k)) hk⟩

private noncomputable def dyadicBand (x : ℝ) : ℕ :=
  if hx : 0 < x then @Nat.find (fun k ↦ (1 / 2 : ℝ) ^ (k + 1) < x) (Classical.decPred _)
    (exists_half_pow_lt hx) else 0

private lemma dyadicBand_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (1 / 2 : ℝ) ^ (dyadicBand x + 1) < x ∧ x ≤ (1 / 2 : ℝ) ^ (dyadicBand x) := by
  classical
  have hdef : dyadicBand x = Nat.find (exists_half_pow_lt hx0) := by
    simp [dyadicBand, hx0]
  rw [hdef]
  refine ⟨Nat.find_spec (exists_half_pow_lt hx0), ?_⟩
  cases hk : Nat.find (exists_half_pow_lt hx0) with
  | zero => simpa using hx1
  | succ k =>
    exact le_of_not_gt
      (Nat.find_min (exists_half_pow_lt hx0) (m := k) (by rw [hk]; exact Nat.lt_succ_self k))

private lemma dyadicBand_antitone {x y : ℝ} (hx0 : 0 < x) (hy1 : y ≤ 1) (hxy : x ≤ y) :
    dyadicBand y ≤ dyadicBand x := by
  by_contra! hlt
  have h1 := (dyadicBand_bounds hx0 (hxy.trans hy1)).1
  have h2 := (dyadicBand_bounds (lt_of_lt_of_le hx0 hxy) hy1).2
  have hpow : (1 / 2 : ℝ) ^ (dyadicBand y) ≤ (1 / 2 : ℝ) ^ (dyadicBand x + 1) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
  linarith

private lemma orderEmb_le_add_sub {n : ℕ} (f : Fin n ↪o ℕ) :
    ∀ (d : ℕ) {a b : Fin n}, a.1 + d = b.1 → f a + d ≤ f b := by
  intro d
  induction d with
  | zero => intro a b h; obtain rfl : a = b := Fin.ext (by omega); simp
  | succ d ih =>
    intro a b h
    have hlt : (⟨a.1 + d, by omega⟩ : Fin n) < b := Fin.mk_lt_mk.mpr (by omega)
    have ih' := ih (a := a) (b := ⟨a.1 + d, by omega⟩) rfl
    have hlt' := f.strictMono hlt
    omega

private lemma isCupCapThreshold_step {q s t A B : ℕ} (hq : 2 ≤ q) (hs : 3 ≤ s) (ht : 2 ≤ t)
    (htA : IsCupCapThreshold q (s - 1) t A) (htB : IsCupCapThreshold (q - 1) t t B) :
    IsCupCapThreshold q s t (4 * q * A * B) := fun M hM ↦ by
  classical
  have hA2 : 2 ≤ A := le_trans (by omega) (le_of_isCupCapThreshold htA)
  have hB2 : 2 ≤ B := le_trans (by omega) (le_of_isCupCapThreshold htB)
  let N := 4 * q * A * B
  have hqAB : 1 ≤ q * A * B := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hN_mul : N = 4 * (q * A * B) := by dsimp only [N]; ring
  have hN4 : 4 ≤ N := by omega
  let j₀ : Fin N := ⟨0, by omega⟩
  let jN : Fin N := ⟨N - 1, by omega⟩
  have hj₀N : j₀ < jN := Fin.mk_lt_mk.mpr (by omega)
  let M' : Matrix (Fin q) (Fin N) ℝ :=
    Matrix.of fun ℓ j ↦ (M ℓ j - M ℓ j₀) / (M ℓ jN - M ℓ j₀)
  have hden_pos : ∀ ℓ : Fin q, 0 < M ℓ jN - M ℓ j₀ := fun ℓ ↦ sub_pos.mpr (hM ℓ hj₀N)
  have hM'_inc : M'.IsRowIncreasing := fun ℓ a b hab ↦
    div_lt_div_of_pos_right (sub_lt_sub_right (hM ℓ hab) _) (hden_pos ℓ)
  have hM'_zero : ∀ ℓ : Fin q, M' ℓ j₀ = 0 := fun ℓ ↦ by simp [M']
  have hM'_one : ∀ ℓ : Fin q, M' ℓ jN = 1 := fun ℓ ↦ by
    simp only [M', Matrix.of_apply]; exact div_self (hden_pos ℓ).ne'
  have hM'_row_eq : ∀ {m : ℕ} (ι : Fin m ↪o Fin N) (ℓ : Fin q),
      M'.submatrix id ι ℓ =
        fun r ↦ (1 / (M ℓ jN - M ℓ j₀)) * M.submatrix id ι ℓ r +
          (-(M ℓ j₀) / (M ℓ jN - M ℓ j₀)) := fun ι ℓ ↦ funext fun r ↦ by
    simp only [Matrix.submatrix_apply, id_eq, M', Matrix.of_apply]; ring
  suffices h : IsCupCapWitness M' s t by
    rcases h with ⟨ι, _, hcap⟩ | ⟨ι, hcc, ℓ, hcup⟩
    · have hcap' : ∀ i : Fin q, IsCap (M.submatrix id ι i) := fun i ↦ by
        have h := hcap i
        rwa [hM'_row_eq ι i, isCap_affine_iff (one_div_pos.mpr (hden_pos i))] at h
      exact Or.inl ⟨ι, ⟨(hM.submatrix_id_strictMono ι.strictMono).isRowMonotone,
        fun i ↦ Or.inr (hcap' i)⟩, hcap'⟩
    · refine Or.inr ⟨ι, ⟨(hM.submatrix_id_strictMono ι.strictMono).isRowMonotone, fun i ↦ ?_⟩,
        ℓ, ?_⟩
      · rcases hcc.2 i with h | h
        · left; rwa [hM'_row_eq ι i, isCup_affine_iff (one_div_pos.mpr (hden_pos i))] at h
        · right; rwa [hM'_row_eq ι i, isCap_affine_iff (one_div_pos.mpr (hden_pos i))] at h
      · rwa [hM'_row_eq ι ℓ, isCup_affine_iff (one_div_pos.mpr (hden_pos ℓ))] at hcup
  by_contra hnot
  let Pset : Finset (Fin N) := Finset.univ.filter fun j ↦ 0 < j.1
  have hPset_eq : Pset = Finset.univ.erase j₀ := by
    ext j
    simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      ne_eq, Fin.ext_iff, and_true]
    exact Nat.pos_iff_ne_zero
  have hPset_card : #Pset = N - 1 := by
    rw [hPset_eq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have hM'_pos : ∀ ℓ : Fin q, ∀ j ∈ Pset, 0 < M' ℓ j := fun ℓ j hj ↦ by
    have hj0 : j₀ < j := Fin.mk_lt_mk.mpr (Finset.mem_filter.mp hj).2
    simpa only [hM'_zero ℓ] using hM'_inc ℓ hj0
  have hM'_le : ∀ ℓ : Fin q, ∀ j : Fin N, M' ℓ j ≤ 1 := fun ℓ j ↦ by
    have hjN : j ≤ jN := Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.isLt)
    simpa only [hM'_one ℓ] using (hM'_inc ℓ).monotone hjN
  let b : Fin q → Fin N → ℕ := fun ℓ j ↦ dyadicBand (M' ℓ j)
  have hb_anti : ∀ (ℓ : Fin q) {j₁ j₂ : Fin N}, j₁ ∈ Pset → j₁ ≤ j₂ → b ℓ j₂ ≤ b ℓ j₁ :=
    fun ℓ j₁ j₂ hj₁ hj₁₂ ↦
      dyadicBand_antitone (hM'_pos ℓ j₁ hj₁) (hM'_le ℓ j₂) ((hM'_inc ℓ).monotone hj₁₂)
  let K : Fin q → Finset ℕ := fun ℓ ↦ Pset.image (b ℓ)
  let p : Fin q → ℕ := fun ℓ ↦ #(K ℓ)
  have hp_lt : ∀ ℓ : Fin q, p ℓ < 2 * B := fun ℓ₀ ↦ by
    by_contra! hp_ge
    let ιK : Fin (p ℓ₀) ↪o ℕ := (K ℓ₀).orderEmbOfFin rfl
    let kPick : Fin B → ℕ := fun r ↦ ιK ⟨2 * (B - 1 - r.1), by omega⟩
    have hkPick_mem : ∀ r : Fin B, kPick r ∈ K ℓ₀ :=
      fun r ↦ Finset.orderEmbOfFin_mem (K ℓ₀) rfl _
    choose col hcol_mem hcol_eq using fun r : Fin B ↦ Finset.mem_image.mp (hkPick_mem r)
    have hcol_strict : StrictMono col := fun r₁ r₂ hr ↦ by
      by_contra! hle
      have hb_le : b ℓ₀ (col r₁) ≤ b ℓ₀ (col r₂) := hb_anti ℓ₀ (hcol_mem r₂) hle
      rw [hcol_eq r₁, hcol_eq r₂] at hb_le
      have hlt : kPick r₂ < kPick r₁ :=
        ιK.strictMono (Fin.mk_lt_mk.mpr (by omega : 2 * (B - 1 - r₂.1) < 2 * (B - 1 - r₁.1)))
      omega
    let ι₀ : Fin B ↪o Fin N := OrderEmbedding.ofStrictMono col hcol_strict
    have hcup_ℓ₀ : IsCup (M'.submatrix id ι₀ ℓ₀) := fun a c d hac hcd ↦ by
      change 2 * M' ℓ₀ (ι₀ c) ≤ M' ℓ₀ (ι₀ a) + M' ℓ₀ (ι₀ d)
      have hk_step : kPick d + 2 ≤ kPick c := by
        have h := orderEmb_le_add_sub ιK (2 * (B - 1 - c.1) - 2 * (B - 1 - d.1))
          (a := ⟨2 * (B - 1 - d.1), by omega⟩) (b := ⟨2 * (B - 1 - c.1), by omega⟩)
          (by dsimp only; omega)
        change kPick d + (2 * (B - 1 - c.1) - 2 * (B - 1 - d.1)) ≤ kPick c at h
        omega
      have ha_pos : 0 < M' ℓ₀ (ι₀ a) := hM'_pos ℓ₀ (col a) (hcol_mem a)
      have hc_le : M' ℓ₀ (ι₀ c) ≤ (1 / 2 : ℝ) ^ (kPick c) := by
        simpa [b, ι₀, hcol_eq c] using
          (dyadicBand_bounds (hM'_pos ℓ₀ (col c) (hcol_mem c)) (hM'_le ℓ₀ (col c))).2
      have hd_gt : (1 / 2 : ℝ) ^ (kPick d + 1) < M' ℓ₀ (ι₀ d) := by
        simpa [b, ι₀, hcol_eq d] using
          (dyadicBand_bounds (hM'_pos ℓ₀ (col d) (hcol_mem d)) (hM'_le ℓ₀ (col d))).1
      have hpow : (1 / 2 : ℝ) ^ (kPick c) ≤ (1 / 2 : ℝ) ^ (kPick d + 2) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hk_step
      have hpow2 : 2 * (1 / 2 : ℝ) ^ (kPick d + 2) = (1 / 2 : ℝ) ^ (kPick d + 1) := by
        rw [pow_succ']; ring
      linarith
    have hq_eq : (q - 1) + 1 = q := by omega
    let ℓ₀' : Fin ((q - 1) + 1) := Fin.cast hq_eq.symm ℓ₀
    let M₁ : Matrix (Fin (q - 1)) (Fin B) ℝ :=
      (M'.submatrix id ι₀).submatrix (fun r ↦ Fin.cast hq_eq (ℓ₀'.succAbove r)) id
    have hM₁_inc : M₁.IsRowIncreasing := fun r a c hac ↦ hM'_inc _ (ι₀.strictMono hac)
    obtain ⟨κ, hccκ⟩ : ∃ κ : Fin t ↪o Fin B, IsCupCapMatrix (M₁.submatrix id κ) := by
      rcases htB M₁ hM₁_inc with ⟨κ, h, _⟩ | ⟨κ, h, _⟩ <;> exact ⟨κ, h⟩
    let ι' : Fin t ↪o Fin N := κ.trans ι₀
    refine hnot (Or.inr ⟨ι', ⟨(hM'_inc.submatrix_id_strictMono ι'.strictMono).isRowMonotone,
      fun ℓ ↦ ?_⟩, ℓ₀, hcup_ℓ₀.comp_strictMono κ.strictMono⟩)
    by_cases hℓ : ℓ = ℓ₀
    · subst hℓ; exact Or.inl (hcup_ℓ₀.comp_strictMono κ.strictMono)
    · have hne : Fin.cast hq_eq.symm ℓ ≠ ℓ₀' := fun h ↦ hℓ (Fin.cast_injective hq_eq.symm h)
      obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne
      have hr' : Fin.cast hq_eq (ℓ₀'.succAbove r) = ℓ := by rw [hr]; simp
      simpa [M₁, hr', ι'] using hccκ.2 r
  let vec : Fin N → (Fin q → ℕ) := fun j ℓ ↦ b ℓ j
  let V : Finset (Fin q → ℕ) := Pset.image vec
  have hV_le : #V ≤ 2 * q * B := by
    let Pk : ℕ → Finset (Fin N) := fun k ↦ Pset.filter fun j ↦ j.1 ≤ k
    have hind : ∀ k : ℕ, 1 ≤ k → k < N →
        #(Pk k |>.image vec) ≤ 1 + ∑ ℓ : Fin q, #(Pk k |>.image (b ℓ)) := by
      intro k hk1 hkN
      induction k with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le hk1 with h1 | hkgt
        · obtain rfl : k = 0 := by omega
          have hP1 : Pk 1 = {⟨1, hkN⟩} := by
            ext j
            simp only [Pk, Pset, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, Fin.ext_iff]
            omega
          rw [hP1, Finset.image_singleton, Finset.card_singleton]
          omega
        · have hk1' : 1 ≤ k := by omega
          have ih' := ih hk1' (by omega)
          let j : Fin N := ⟨k + 1, hkN⟩
          let j' : Fin N := ⟨k, by omega⟩
          have hj_mem : j ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [j]; omega⟩
          have hj'_mem : j' ∈ Pk k :=
            Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [j']; omega⟩,
                by dsimp [j']; omega⟩
          have hP_ins : Pk (k + 1) = insert j (Pk k) := by
            ext u
            simp only [Pk, Pset, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
              true_and, Fin.ext_iff, j]
            omega
          by_cases heq : vec j = vec j'
          · have hmem : vec j ∈ (Pk k).image vec := by
              rw [heq]; exact Finset.mem_image_of_mem vec hj'_mem
            rw [hP_ins, Finset.image_insert, Finset.insert_eq_of_mem hmem]
            refine ih'.trans (Nat.add_le_add_left (Finset.sum_le_sum fun ℓ _ ↦ ?_) 1)
            exact Finset.card_le_card (Finset.image_subset_image (Finset.subset_insert _ _))
          · have hex : ∃ ℓ₀ : Fin q, b ℓ₀ j < b ℓ₀ j' := by
              by_contra! hge
              apply heq; funext ℓ
              change b ℓ j = b ℓ j'
              exact le_antisymm
                (hb_anti ℓ (Finset.mem_filter.mp hj'_mem).1 (Fin.mk_le_mk.mpr (by omega)))
                (hge ℓ)
            obtain ⟨ℓ₀, hlt₀⟩ := hex
            have hnot_mem : b ℓ₀ j ∉ (Pk k).image (b ℓ₀) := by
              intro hmem
              rcases Finset.mem_image.mp hmem with ⟨u, hu, hu_eq⟩
              have hu_le : u ≤ j' := Fin.mk_le_mk.mpr (Finset.mem_filter.mp hu).2
              have := hb_anti ℓ₀ (Finset.mem_filter.mp hu).1 hu_le
              omega
            have hsum_step :
                (∑ ℓ : Fin q, #(Pk k |>.image (b ℓ))) + 1 ≤
                  ∑ ℓ : Fin q, #(Pk (k + 1) |>.image (b ℓ)) := by
              have hℓ₀ : #(Pk k |>.image (b ℓ₀)) + 1 = #(Pk (k + 1) |>.image (b ℓ₀)) := by
                rw [hP_ins, Finset.image_insert, Finset.card_insert_of_notMem hnot_mem]
              have hrest : ∀ ℓ : Fin q, #(Pk k |>.image (b ℓ)) ≤ #(Pk (k + 1) |>.image (b ℓ)) :=
                fun ℓ ↦ Finset.card_le_card (Finset.image_subset_image
                  (by rw [hP_ins]; exact Finset.subset_insert _ _))
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ₀),
                ← Finset.add_sum_erase Finset.univ (fun ℓ ↦ #(Pk (k + 1) |>.image (b ℓ)))
                  (Finset.mem_univ ℓ₀)]
              have hs_er : ∑ ℓ ∈ Finset.univ.erase ℓ₀, #(Pk k |>.image (b ℓ)) ≤
                  ∑ ℓ ∈ Finset.univ.erase ℓ₀, #(Pk (k + 1) |>.image (b ℓ)) :=
                Finset.sum_le_sum fun ℓ _ ↦ hrest ℓ
              linarith
            have hV_step : #(Pk (k + 1) |>.image vec) ≤ #(Pk k |>.image vec) + 1 := by
              rw [hP_ins, Finset.image_insert]; exact Finset.card_insert_le _ _
            omega
    have hPN : Pk (N - 1) = Pset := by
      ext u; simp only [Pk, Finset.mem_filter, and_iff_left_iff_imp]
      intro _; exact Nat.le_sub_one_of_lt u.isLt
    have h1 := hind (N - 1) (by omega) (by omega)
    rw [hPN] at h1
    have hsum_le : ∑ ℓ : Fin q, p ℓ ≤ q * (2 * B - 1) := by
      have h_each : ∀ ℓ ∈ (Finset.univ : Finset (Fin q)), p ℓ ≤ 2 * B - 1 := fun ℓ _ ↦ by
        have := hp_lt ℓ; omega
      simpa using Finset.sum_le_card_nsmul Finset.univ p (2 * B - 1) h_each
    have hq_step : 1 + q * (2 * B - 1) ≤ 2 * q * B := by
      have hmul : q * (2 * B - 1) + q = 2 * q * B := by
        calc q * (2 * B - 1) + q = q * (2 * B - 1 + 1) := by ring
          _ = 2 * q * B := by rw [Nat.sub_add_cancel (by omega)]; ring
      omega
    exact h1.trans (Nat.add_le_add_left hsum_le 1) |>.trans hq_step
  have hpig : ∃ v ∈ V, A ≤ #(Pset.filter fun j ↦ vec j = v) := by
    by_contra! hlt
    have hsum : #Pset = ∑ v ∈ V, #(Pset.filter fun j ↦ vec j = v) := by
      simpa using Finset.card_eq_sum_card_fiberwise (s := Pset) (t := V) (f := vec)
        (fun j hj ↦ Finset.mem_image_of_mem vec hj)
    have hle_sum : ∑ v ∈ V, #(Pset.filter fun j ↦ vec j = v) ≤ #V * (A - 1) := by
      have h1 : ∀ v ∈ V, #(Pset.filter fun j ↦ vec j = v) ≤ A - 1 := fun v hv ↦ by
        have := hlt v hv; omega
      simpa [smul_eq_mul] using Finset.sum_le_card_nsmul V _ (A - 1) h1
    have hmul_eq : 2 * q * B * (A - 1) + 2 * q * B = 2 * q * A * B := by
      calc 2 * q * B * (A - 1) + 2 * q * B = (2 * q * B) * (A - 1 + 1) := by ring
        _ = 2 * q * A * B := by rw [Nat.sub_add_cancel (by omega)]; ring
    have h2qB : 0 < 2 * q * B := by positivity
    have h2qAB : 1 ≤ 2 * q * A * B := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
      (by omega)) (by omega)) (by omega)
    have h4q : 2 * q * A * B + 2 * q * A * B = N := by dsimp only [N]; ring
    have hmul_le : #V * (A - 1) ≤ (2 * q * B) * (A - 1) := Nat.mul_le_mul_right (A - 1) hV_le
    omega
  obtain ⟨v, _, hJ_card⟩ := hpig
  let J := Pset.filter fun j ↦ vec j = v
  let ιJ : Fin A ↪o Fin N := (Fin.castLEOrderEmb hJ_card).trans (J.orderEmbOfFin rfl)
  have hJ_mem : ∀ r : Fin A, ιJ r ∈ J := fun r ↦ Finset.orderEmbOfFin_mem J rfl _
  have hJ_pos : ∀ r : Fin A, j₀ < ιJ r := fun r ↦
    Fin.mk_lt_mk.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp (hJ_mem r)).1).2
  have hJ_band : ∀ (r : Fin A) (ℓ : Fin q), b ℓ (ιJ r) = v ℓ := fun r ℓ ↦
    congrFun (Finset.mem_filter.mp (hJ_mem r)).2 ℓ
  rcases htA (M'.submatrix id ιJ) (hM'_inc.submatrix_id_strictMono ιJ.strictMono) with
    ⟨κ, _, hcap⟩ | ⟨κ, hcc, ℓ, hcup⟩
  · rcases s with _ | s; · omega
    let ι : Fin (s + 1) ↪o Fin N := prependEmb j₀ (κ.trans ιJ) fun r ↦ hJ_pos (κ r)
    have hcap' : ∀ ℓ : Fin q, IsCap (M'.submatrix id ι ℓ) := fun ℓ a c₁ c₂ hac hc₁₂ ↦ by
      change M' ℓ (ι a) + M' ℓ (ι c₂) ≤ 2 * M' ℓ (ι c₁)
      induction c₁ using Fin.cases with
      | zero => exact absurd hac (Fin.not_lt_zero _)
      | succ c₁' =>
        induction c₂ using Fin.cases with
        | zero => exact absurd hc₁₂ (Fin.not_lt_zero _)
        | succ c₂' =>
          have hc₁₂' : c₁' < c₂' := Fin.succ_lt_succ_iff.mp hc₁₂
          induction a using Fin.cases with
          | zero =>
            have hc₁_mem : ι c₁'.succ ∈ Pset := by
              simpa [ι, prependEmb] using (Finset.mem_filter.mp (hJ_mem (κ c₁'))).1
            have hc₂_mem : ι c₂'.succ ∈ Pset := by
              simpa [ι, prependEmb] using (Finset.mem_filter.mp (hJ_mem (κ c₂'))).1
            have hc₁_b : b ℓ (ι c₁'.succ) = v ℓ := by
              simpa [ι, prependEmb] using hJ_band (κ c₁') ℓ
            have hc₂_b : b ℓ (ι c₂'.succ) = v ℓ := by
              simpa [ι, prependEmb] using hJ_band (κ c₂') ℓ
            have hb₁ := (dyadicBand_bounds (hM'_pos ℓ _ hc₁_mem) (hM'_le ℓ _)).1
            have hb₂ := (dyadicBand_bounds (hM'_pos ℓ _ hc₂_mem) (hM'_le ℓ _)).2
            change (1 / 2 : ℝ) ^ (b ℓ (ι c₁'.succ) + 1) < M' ℓ (ι c₁'.succ) at hb₁
            change M' ℓ (ι c₂'.succ) ≤ (1 / 2 : ℝ) ^ (b ℓ (ι c₂'.succ)) at hb₂
            rw [hc₁_b] at hb₁; rw [hc₂_b] at hb₂
            have hpow : (1 / 2 : ℝ) ^ (v ℓ) = 2 * (1 / 2 : ℝ) ^ (v ℓ + 1) := by
              rw [pow_succ']; ring
            have hxa : ι 0 = j₀ := rfl
            rw [hxa, hM'_zero ℓ]; linarith
          | succ a' =>
            have hac' : a' < c₁' := Fin.succ_lt_succ_iff.mp hac
            simpa [ι, prependEmb] using hcap ℓ hac' hc₁₂'
    exact hnot (Or.inl ⟨ι, ⟨(hM'_inc.submatrix_id_strictMono ι.strictMono).isRowMonotone,
      fun ℓ ↦ Or.inr (hcap' ℓ)⟩, hcap'⟩)
  · exact hnot (Or.inr ⟨κ.trans ιJ, hcc, ℓ, hcup⟩)

private lemma four_mul_le_two_pow_two_pow {q : ℕ} (hq : 3 ≤ q) : 4 * q ≤ 2 ^ (2 ^ (q - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
  induction k with
  | zero => decide
  | succ k ih =>
    have ih' := ih (by omega)
    have hsq : 2 ^ (2 ^ (k + 3 - 1)) * 2 ≤ (2 ^ (2 ^ (k + 3 - 1))) ^ 2 := by
      have h2 : 2 ≤ 2 ^ (2 ^ (k + 3 - 1)) :=
        Nat.le_self_pow (pow_ne_zero _ two_ne_zero) 2
      rw [sq]; exact Nat.mul_le_mul_left _ h2
    calc 4 * (k + 1 + 3) ≤ 2 * (4 * (k + 3)) := by omega
      _ ≤ 2 * 2 ^ (2 ^ (k + 3 - 1)) := Nat.mul_le_mul_left 2 ih'
      _ = 2 ^ (2 ^ (k + 3 - 1)) * 2 := by ring
      _ ≤ (2 ^ (2 ^ (k + 3 - 1))) ^ 2 := hsq
      _ = 2 ^ (2 ^ (k + 3 - 1) * 2) := (pow_mul 2 _ 2).symm
      _ = 2 ^ (2 ^ (k + 1 + 3 - 1)) := by
          rw [show k + 1 + 3 - 1 = (k + 3 - 1) + 1 by omega, pow_succ]

private lemma four_mul_le_two_pow_pow {q t : ℕ} (hq : 2 ≤ q) (ht : 3 ≤ t) :
    4 * q ≤ 2 ^ (t ^ (q - 1)) := by
  by_cases hq2 : q = 2
  · subst hq2
    simpa using le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) ht)
  · exact (four_mul_le_two_pow_two_pow (by omega)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (by omega : 2 ≤ t) _))

private lemma exists_isCupCapThreshold_bound :
    ∀ q s t : ℕ, 1 ≤ q → 2 ≤ s → 2 ≤ t → (q = 1 → s = t) →
      IsCupCapThreshold q s t (2 ^ ((q + 1) * s * t ^ (q - 1))) := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro s t hq hs ht hq1
    rcases (by omega : q = 1 ∨ 2 ≤ q) with rfl | hq2
    · obtain rfl := hq1 rfl
      rw [show (1 + 1) * s * s ^ (1 - 1) = s + s by simp; ring]
      exact isCupCapThreshold_one_pow (s + s) s s rfl
    · clear hq1
      by_cases ht2 : t = 2
      · subst ht2
        have hpos : 1 ≤ (q + 1) * s * 2 ^ (q - 1) :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) Nat.one_le_two_pow
        exact (isCupCapThreshold_of_le_two_right hq (by decide)).of_le
          (Nat.le_self_pow (by omega) 2)
      · have ht3 : 3 ≤ t := by omega
        induction s using Nat.strong_induction_on with
        | ind s ihs =>
          by_cases hs2 : s = 2
          · subst hs2
            have hpos : 2 ≤ (q + 1) * 2 * t ^ (q - 1) := by
              have : 1 ≤ t ^ (q - 1) := Nat.one_le_pow _ _ (by omega); nlinarith
            exact (isCupCapThreshold_of_le_two_left le_rfl).of_le
              (le_trans (by decide) (Nat.pow_le_pow_right (by decide) hpos))
          · have hs3 : 3 ≤ s := by omega
            have hstep := isCupCapThreshold_step hq2 hs3 ht
              (ihs (s - 1) (by omega) (by omega))
              (ih (q - 1) (by omega) t t (by omega) (by omega) ht (fun _ ↦ rfl))
            have hq_exp : ((q - 1 + 1) * t * t ^ (q - 1 - 1)) = q * t ^ (q - 1) := by
              have : q - 1 - 1 + 1 = q - 1 := by omega
              calc (q - 1 + 1) * t * t ^ (q - 1 - 1)
                  = q * (t ^ (q - 1 - 1) * t) := by rw [show q - 1 + 1 = q by omega]; ring
                _ = q * t ^ (q - 1 - 1 + 1) := by rw [pow_succ]
                _ = q * t ^ (q - 1) := by rw [this]
            have h4q := four_mul_le_two_pow_pow hq2 ht3
            have hbound : 4 * q * 2 ^ ((q + 1) * (s - 1) * t ^ (q - 1)) *
                2 ^ ((q - 1 + 1) * t * t ^ (q - 1 - 1)) ≤ 2 ^ ((q + 1) * s * t ^ (q - 1)) := by
              rw [hq_exp]
              calc 4 * q * 2 ^ ((q + 1) * (s - 1) * t ^ (q - 1)) * 2 ^ (q * t ^ (q - 1))
                  ≤ 2 ^ (t ^ (q - 1)) * 2 ^ ((q + 1) * (s - 1) * t ^ (q - 1)) *
                      2 ^ (q * t ^ (q - 1)) := by gcongr
                _ = 2 ^ (t ^ (q - 1) + (q + 1) * (s - 1) * t ^ (q - 1) + q * t ^ (q - 1)) := by
                    rw [pow_add, pow_add]
                _ = 2 ^ ((q + 1) * s * t ^ (q - 1)) := by
                    congr 1; conv_rhs => rw [show s = (s - 1) + 1 by omega]
                    ring
            exact hstep.of_le hbound

private lemma exists_isCupCapThreshold (q s t : ℕ) (hq : 1 ≤ q) :
    {N : ℕ | IsCupCapThreshold q s t N}.Nonempty := by
  by_cases hs : s ≤ 2
  · exact ⟨s, isCupCapThreshold_of_le_two_left hs⟩
  · by_cases ht : t ≤ 2
    · exact ⟨t, isCupCapThreshold_of_le_two_right hq ht⟩
    · have hm := le_max_left s t
      have hm2 := le_max_right s t
      have hmax := exists_isCupCapThreshold_bound q (max s t) (max s t) hq
        (by omega) (by omega) (fun _ ↦ rfl)
      refine ⟨2 ^ ((q + 1) * max s t * (max s t) ^ (q - 1)), fun M hM ↦ ?_⟩
      rcases hmax M hM with ⟨ι, hcc, hcap⟩ | ⟨ι, hcc, i, hcup⟩
      · exact Or.inl ⟨(Fin.castLEOrderEmb hm).trans ι,
          hcc.submatrix_id_orderEmbedding (Fin.castLEOrderEmb hm),
          fun i ↦ (hcap i).comp_strictMono (Fin.castLEOrderEmb hm).strictMono⟩
      · exact Or.inr ⟨(Fin.castLEOrderEmb hm2).trans ι,
          hcc.submatrix_id_orderEmbedding (Fin.castLEOrderEmb hm2),
          i, hcup.comp_strictMono (Fin.castLEOrderEmb hm2).strictMono⟩

theorem isCupCapThreshold_cupCapThreshold {q s t : ℕ} (hq : 1 ≤ q) :
    IsCupCapThreshold q s t (cupCapThreshold q s t) :=
  Nat.sInf_mem (exists_isCupCapThreshold q s t hq)

theorem cupCapThreshold_le_iff {q s t N : ℕ} (hq : 1 ≤ q) :
    cupCapThreshold q s t ≤ N ↔ IsCupCapThreshold q s t N :=
  ⟨fun h ↦ (isCupCapThreshold_cupCapThreshold hq).of_le h, fun h ↦ Nat.sInf_le h⟩

theorem cupCapThreshold_one_le (s t : ℕ) : cupCapThreshold 1 s t ≤ 2 ^ (s + t) :=
  (cupCapThreshold_le_iff (by decide : 1 ≤ 1)).mpr (isCupCapThreshold_one_pow (s + t) s t rfl)

theorem cupCapThreshold_two_right {q s : ℕ} (hq : 1 ≤ q) : cupCapThreshold q s 2 ≤ 2 :=
  (cupCapThreshold_le_iff hq).mpr (isCupCapThreshold_of_le_two_right hq le_rfl)

theorem cupCapThreshold_step {q s t : ℕ} (hq : 2 ≤ q) (hs : 3 ≤ s) (ht : 2 ≤ t) :
    cupCapThreshold q s t ≤ 4 * q * cupCapThreshold q (s - 1) t * cupCapThreshold (q - 1) t t :=
  (cupCapThreshold_le_iff (by omega)).mpr
    (isCupCapThreshold_step hq hs ht
      (isCupCapThreshold_cupCapThreshold (by omega))
      (isCupCapThreshold_cupCapThreshold (by omega)))

theorem cupCapThreshold_le_two_pow {q s t : ℕ} (hq : 1 ≤ q) (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hq1 : q = 1 → s = t) : cupCapThreshold q s t ≤ 2 ^ ((q + 1) * s * t ^ (q - 1)) :=
  (cupCapThreshold_le_iff hq).mpr (exists_isCupCapThreshold_bound q s t hq hs ht hq1)

/-- **Full quantitative cupcap submatrix lemma**: for every `1 ≤ q`, there exists `c > 0` such
that every `q × N` (`1 ≤ N`) real matrix with injective rows contains a `q × N'` cupcap
submatrix with `c * (Real.log N)^(1/q) ≤ N'`. -/
theorem exists_cupCap_submatrix (q : ℕ) (hq : 1 ≤ q) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 1 ≤ N → ∀ M : Matrix (Fin q) (Fin N) ℝ,
      (∀ i : Fin q, Function.Injective (M i)) →
      ∃ (N' : ℕ) (ι : Fin N' ↪o Fin N),
        c * (Real.log (N : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) ≤ (N' : ℝ) ∧
          IsCupCapMatrix (M.submatrix id ι) := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let L₀ : ℝ := (2 ^ q : ℝ) * (((q : ℝ) + 1) * (2 : ℝ) ^ q + 1) * Real.log 2
  have hL₀_pos : 0 < L₀ := by positivity
  let c₁ : ℝ := 1 / (L₀ ^ ((1 : ℝ) / (q : ℝ)))
  let c₂ : ℝ := 1 / (2 * ((2 : ℝ) ^ (q + 1) * ((q : ℝ) + 1) * Real.log 2) ^ ((1 : ℝ) / (q : ℝ)))
  let c : ℝ := min c₁ c₂
  refine ⟨c, lt_min (by positivity) (by positivity), fun N hN M hinj ↦ ?_⟩
  set N₀ : ℕ := ⌈(N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))⌉₊
  obtain ⟨hN₀_ge, ι₀, hι₀⟩ := burkillMirsky_ceil q N hinj
  have hN₀_pos : 1 ≤ N₀ :=
    Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hN) _)
  let L : ℕ := Nat.log 2 N₀
  have hL_pow : 2 ^ L ≤ N₀ := Nat.pow_log_le_self 2 (by omega)
  have hL_lt : N₀ < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N₀
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlogN_le_L : Real.log (N : ℝ) ≤ (2 ^ q : ℝ) * (((L : ℝ) + 1) * Real.log 2) := by
    have hN₀_ltR : (N₀ : ℝ) < (2 : ℝ) ^ ((L + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hL_lt
    have hlogN₀ : Real.log (N₀ : ℝ) ≤ ((L : ℝ) + 1) * Real.log 2 := by
      calc Real.log (N₀ : ℝ)
          ≤ Real.log ((2 : ℝ) ^ ((L + 1 : ℕ) : ℝ)) :=
            Real.log_le_log (by exact_mod_cast hN₀_pos) hN₀_ltR.le
        _ = ((L : ℝ) + 1) * Real.log 2 := by
            rw [Real.log_rpow zero_lt_two]; push_cast; ring
    have hlogN_N₀ : Real.log (N : ℝ) ≤ (2 ^ q : ℝ) * Real.log (N₀ : ℝ) := by
      calc Real.log (N : ℝ)
          = (2 ^ q : ℝ) * ((1 / (2 ^ q : ℝ)) * Real.log (N : ℝ)) := by
            field_simp [(by positivity : (2 ^ q : ℝ) ≠ 0)]
        _ = (2 ^ q : ℝ) * Real.log ((N : ℝ) ^ ((1 : ℝ) / (2 ^ q : ℝ))) := by
            rw [Real.log_rpow hNpos]
        _ ≤ (2 ^ q : ℝ) * Real.log (N₀ : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hN₀_ge) (by positivity)
    exact hlogN_N₀.trans (mul_le_mul_of_nonneg_left hlogN₀ (by positivity))
  let n : ℕ := ⌊((L : ℝ) / ((q : ℝ) + 1)) ^ ((1 : ℝ) / (q : ℝ))⌋₊
  have hnonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  by_cases hn2 : n < 2
  · refine ⟨1, (Fin.castLEOrderEmb hN₀_pos).trans ι₀, ?_,
      isCupCapMatrix_of_isRowMonotone_of_le_two (by decide)
        (hι₀.submatrix_id_orderEmbedding (Fin.castLEOrderEmb hN₀_pos))⟩
    have hLt_r : ((L : ℝ) / ((q : ℝ) + 1)) ^ ((1 : ℝ) / (q : ℝ)) < 2 := by
      have hn1 : (n : ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
      linarith [Nat.lt_floor_add_one (((L : ℝ) / ((q : ℝ) + 1)) ^ ((1 : ℝ) / (q : ℝ)))]
    have hq_ne : q ≠ 0 := by omega
    have hLq : (L : ℝ) / ((q : ℝ) + 1) < (2 : ℝ) ^ q := by
      calc (L : ℝ) / ((q : ℝ) + 1)
          = (((L : ℝ) / ((q : ℝ) + 1)) ^ ((1 : ℝ) / (q : ℝ))) ^ q := by
            rw [one_div]; exact (Real.rpow_inv_natCast_pow (by positivity) hq_ne).symm
        _ < (2 : ℝ) ^ q := pow_lt_pow_left₀ hLt_r (by positivity) hq_ne
    have hL_bound : (L : ℝ) + 1 ≤ ((q : ℝ) + 1) * (2 : ℝ) ^ q + 1 := by
      have hLmul : (L : ℝ) < (2 : ℝ) ^ q * ((q : ℝ) + 1) :=
        (div_lt_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) + 1)).mp hLq
      linarith
    have hlogN_le : Real.log (N : ℝ) ≤ L₀ := by
      calc Real.log (N : ℝ)
          ≤ (2 ^ q : ℝ) * (((L : ℝ) + 1) * Real.log 2) := hlogN_le_L
        _ ≤ (2 ^ q : ℝ) * ((((q : ℝ) + 1) * (2 : ℝ) ^ q + 1) * Real.log 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hL_bound hlog2.le) (by positivity)
        _ = L₀ := by dsimp [L₀]; ring
    calc c * (Real.log (N : ℝ)) ^ ((1 : ℝ) / (q : ℝ))
        ≤ c₁ * L₀ ^ ((1 : ℝ) / (q : ℝ)) :=
          mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow hnonneg hlogN_le (by positivity))
            (by positivity) (by positivity)
      _ = ((1 : ℕ) : ℝ) := by
          dsimp [c₁]
          rw [Nat.cast_one, one_div_mul_cancel (Real.rpow_pos_of_pos hL₀_pos _).ne']
  · push Not at hn2
    let M₀ : Matrix (Fin q) (Fin N₀) ℝ := M.submatrix id ι₀
    let negP : Fin q → Prop := fun i ↦ ¬ StrictMono (M₀ i)
    let M₁ : Matrix (Fin q) (Fin N₀) ℝ := M₀.negRows negP
    have hM₁_inc : M₁.IsRowIncreasing := hι₀.isRowIncreasing_negRows fun _ ↦ ⟨id, not_not.mp⟩
    have hq_ne : q ≠ 0 := by omega
    have hn_pow : (q + 1) * n ^ q ≤ L := by
      have hn_le : (n : ℝ) ≤ ((L : ℝ) / ((q : ℝ) + 1)) ^ ((1 : ℝ) / (q : ℝ)) :=
        Nat.floor_le (by positivity)
      have hnpow_le : (n : ℝ) ^ q ≤ (L : ℝ) / ((q : ℝ) + 1) := by
        calc (n : ℝ) ^ q
            ≤ (((L : ℝ) / ((q : ℝ) + 1)) ^ ((1 : ℝ) / (q : ℝ))) ^ q :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le q
          _ = (L : ℝ) / ((q : ℝ) + 1) := by
              rw [one_div]; exact Real.rpow_inv_natCast_pow (by positivity) hq_ne
      have hmul : (((q + 1) * n ^ q : ℕ) : ℝ) ≤ (L : ℝ) := by
        have h := (le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) + 1)).mp hnpow_le
        push_cast; linarith
      exact_mod_cast hmul
    have hN₀_bound : 2 ^ ((q + 1) * n * n ^ (q - 1)) ≤ N₀ := by
      have hpow_eq : (q + 1) * n * n ^ (q - 1) = (q + 1) * n ^ q := by
        calc (q + 1) * n * n ^ (q - 1) = (q + 1) * (n ^ (q - 1) * n) := by ring
          _ = (q + 1) * n ^ q := by rw [← pow_succ, Nat.sub_add_cancel hq]
      rw [hpow_eq]
      exact (Nat.pow_le_pow_right (by decide) hn_pow).trans hL_pow
    have hthresh := (cupCapThreshold_le_iff hq).mp
      ((cupCapThreshold_le_two_pow hq hn2 hn2 (fun _ ↦ rfl)).trans hN₀_bound) M₁ hM₁_inc
    obtain ⟨κ, hccκ⟩ : ∃ κ : Fin n ↪o Fin N₀, IsCupCapMatrix (M₁.submatrix id κ) := by
      rcases hthresh with ⟨κ, hcc, _⟩ | ⟨κ, hcc, _⟩ <;> exact ⟨κ, hcc⟩
    have hcc_orig : IsCupCapMatrix (M.submatrix id (κ.trans ι₀)) := by
      have hsub : M₁.submatrix id κ = (M₀.submatrix id κ).negRows negP := by
        ext i j; simp [M₁]
      rw [hsub, isCupCapMatrix_negRows_iff] at hccκ
      exact hccκ
    refine ⟨n, κ.trans ι₀, ?_, hcc_orig⟩
    have hL4 : 4 ≤ L := by
      have h2_le : (2 : ℝ) ^ q ≤ (L : ℝ) / ((q : ℝ) + 1) := by
        have hn_le : (2 : ℝ) ≤ ((L : ℝ) / ((q : ℝ) + 1)) ^ ((1 : ℝ) / (q : ℝ)) :=
          (by exact_mod_cast hn2 : (2 : ℝ) ≤ (n : ℝ)).trans (Nat.floor_le (by positivity))
        calc (2 : ℝ) ^ q
            ≤ (((L : ℝ) / ((q : ℝ) + 1)) ^ ((1 : ℝ) / (q : ℝ))) ^ q :=
              pow_le_pow_left₀ (by norm_num) hn_le q
          _ = (L : ℝ) / ((q : ℝ) + 1) := by
              rw [one_div]; exact Real.rpow_inv_natCast_pow (by positivity) hq_ne
      have : (2 : ℝ) ^ q * ((q : ℝ) + 1) ≤ (L : ℝ) :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) + 1)).mp h2_le
      have h2q : (2 : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast Nat.le_self_pow hq_ne 2
      have hqp : (2 : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ q + 1)
      exact_mod_cast (by nlinarith : (4 : ℝ) ≤ (L : ℝ))
    have hL_ge : Real.log (N : ℝ) / ((2 : ℝ) ^ (q + 1) * Real.log 2) ≤ (L : ℝ) := by
      have hL1 : (L : ℝ) + 1 ≤ 2 * (L : ℝ) := by
        have : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL4
        linarith
      have h2L : Real.log (N : ℝ) ≤ (2 : ℝ) ^ (q + 1) * (L : ℝ) * Real.log 2 := by
        calc Real.log (N : ℝ)
            ≤ (2 ^ q : ℝ) * (((L : ℝ) + 1) * Real.log 2) := hlogN_le_L
          _ ≤ (2 ^ q : ℝ) * ((2 * (L : ℝ)) * Real.log 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL1 hlog2.le) (by positivity)
          _ = (2 : ℝ) ^ (q + 1) * (L : ℝ) * Real.log 2 := by rw [pow_succ]; ring
      rw [div_le_iff₀ (by positivity)]; linarith
    have hn_half : (1 / 2 : ℝ) * ((L : ℝ) / ((q : ℝ) + 1)) ^ ((1 : ℝ) / (q : ℝ)) ≤ (n : ℝ) := by
      have hlt : ((L : ℝ) / ((q : ℝ) + 1)) ^ ((1 : ℝ) / (q : ℝ)) < (n : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (q + 1) * ((q : ℝ) + 1) * Real.log 2 := by positivity
    calc c * (Real.log (N : ℝ)) ^ ((1 : ℝ) / (q : ℝ))
        ≤ c₂ * (Real.log (N : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = (1 / 2 : ℝ) *
            (Real.log (N : ℝ) / ((2 : ℝ) ^ (q + 1) * ((q : ℝ) + 1) * Real.log 2)) ^
              ((1 : ℝ) / (q : ℝ)) := by
          dsimp [c₂]; rw [Real.div_rpow hnonneg hden_pos.le]; ring
      _ ≤ (1 / 2 : ℝ) * ((L : ℝ) / ((q : ℝ) + 1)) ^ ((1 : ℝ) / (q : ℝ)) := by
          refine mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) ?_ (by positivity)) (by norm_num)
          have hdiv : Real.log (N : ℝ) / ((2 : ℝ) ^ (q + 1) * ((q : ℝ) + 1) * Real.log 2) =
              (Real.log (N : ℝ) / ((2 : ℝ) ^ (q + 1) * Real.log 2)) / ((q : ℝ) + 1) := by
            rw [div_div]; congr 1; ring
          rw [hdiv]
          exact div_le_div_of_nonneg_right hL_ge (by positivity)
      _ ≤ (n : ℝ) := hn_half

end FullLemma11

/-! ### 5. Sharpness at `q = 1` and Non-Vacuity Witness -/

section SharpnessAndWitness

private lemma cup_nat_exp_lower {k : ℕ} (y : Fin k → ℕ) (hy : StrictMono y)
    (hcup : IsCup fun u : Fin k ↦ (y u : ℝ) + 1) :
    ∀ m (hm : 1 ≤ m) (hmk : m < k), 2 ^ (m - 1) ≤ y ⟨m, hmk⟩ - y ⟨0, by omega⟩ := by
  intro m hm hmk
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hm with h1 | hm1
    · obtain rfl : m = 0 := by omega
      have hlt : y ⟨0, by omega⟩ < y ⟨0 + 1, hmk⟩ := hy (Fin.mk_lt_mk.mpr (by decide))
      rw [Nat.add_sub_cancel, pow_zero]; omega
    · have hm_ge : 1 ≤ m := by omega
      have ih' := ih hm_ge (by omega)
      have h3 := hcup
        (show (⟨0, by omega⟩ : Fin k) < ⟨m, by omega⟩ by exact Fin.mk_lt_mk.mpr (by omega))
        (show (⟨m, by omega⟩ : Fin k) < ⟨m + 1, hmk⟩ by exact Fin.mk_lt_mk.mpr (by omega))
      have h3_nat : 2 * y ⟨m, by omega⟩ ≤ y ⟨0, by omega⟩ + y ⟨m + 1, hmk⟩ := by
        have h3' : ((2 * y ⟨m, by omega⟩ : ℕ) : ℝ) ≤
            ((y ⟨0, by omega⟩ + y ⟨m + 1, hmk⟩ : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast h3'
      have hy0m : y ⟨0, by omega⟩ ≤ y ⟨m, by omega⟩ :=
        hy.monotone (Fin.mk_le_mk.mpr (Nat.zero_le m))
      have hstep : 2 * (y ⟨m, by omega⟩ - y ⟨0, by omega⟩) ≤
          y ⟨m + 1, hmk⟩ - y ⟨0, by omega⟩ := by omega
      have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel hm_ge]
      rw [Nat.add_sub_cancel, hpow]
      exact (Nat.mul_le_mul_left 2 ih').trans hstep

private lemma cap_nat_exp_lower {k : ℕ} (y : Fin k → ℕ) (hy : StrictMono y)
    (hcap : IsCap fun u : Fin k ↦ (y u : ℝ) + 1) :
    ∀ r (hrk : r + 2 ≤ k), 2 ^ r ≤ y ⟨k - 1, by omega⟩ - y ⟨k - 2 - r, by omega⟩ := by
  intro r hrk
  induction r with
  | zero =>
    have hlt : y ⟨k - 2, by omega⟩ < y ⟨k - 1, by omega⟩ := hy (Fin.mk_lt_mk.mpr (by omega))
    simp only [pow_zero, Nat.sub_zero]; omega
  | succ r ih =>
    have ih' := ih (by omega)
    have h3 := hcap
      (show (⟨k - 2 - (r + 1), by omega⟩ : Fin k) < ⟨k - 2 - r, by omega⟩ by
        exact Fin.mk_lt_mk.mpr (by omega))
      (show (⟨k - 2 - r, by omega⟩ : Fin k) < ⟨k - 1, by omega⟩ by
        exact Fin.mk_lt_mk.mpr (by omega))
    have h3_nat : y ⟨k - 2 - (r + 1), by omega⟩ + y ⟨k - 1, by omega⟩ ≤
        2 * y ⟨k - 2 - r, by omega⟩ := by
      have h3' : ((y ⟨k - 2 - (r + 1), by omega⟩ + y ⟨k - 1, by omega⟩ : ℕ) : ℝ) ≤
          ((2 * y ⟨k - 2 - r, by omega⟩ : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast h3'
    have hyle : y ⟨k - 2 - r, by omega⟩ ≤ y ⟨k - 1, by omega⟩ :=
      hy.monotone (Fin.mk_le_mk.mpr (by omega))
    have hstep : 2 * (y ⟨k - 1, by omega⟩ - y ⟨k - 2 - r, by omega⟩) ≤
        y ⟨k - 1, by omega⟩ - y ⟨k - 2 - (r + 1), by omega⟩ := by omega
    rw [pow_succ']
    exact (Nat.mul_le_mul_left 2 ih').trans hstep

/-- **Sharpness at `q = 1`**: the `1 × N` matrix `M = (1, 2, …, N)` has injective row and every
`1 × k` cupcap submatrix satisfies `k ≤ Nat.log 2 N + 2`. -/
theorem cupCap_one_sharpness (N : ℕ) :
    let M : Matrix (Fin 1) (Fin N) ℝ := Matrix.of fun _ j ↦ (j.1 : ℝ) + 1
    (∀ i : Fin 1, Function.Injective (M i)) ∧
      ∀ (k : ℕ) (ι : Fin k ↪o Fin N),
        IsCupCapMatrix (M.submatrix id ι) → k ≤ Nat.log 2 N + 2 := by
  intro M
  refine ⟨fun i a b hab ↦ Fin.ext (by
    have h' : (a.1 : ℝ) + 1 = (b.1 : ℝ) + 1 := hab
    exact_mod_cast (by linarith : (a.1 : ℝ) = (b.1 : ℝ))), fun k ι hcc ↦ ?_⟩
  by_cases hk2 : k ≤ 2
  · omega
  · have hk3 : 3 ≤ k := by omega
    have hN_pos : 1 ≤ N := by
      by_contra! hN0
      obtain rfl : N = 0 := by omega
      exact (ι ⟨0, by omega⟩).elim0
    let y : Fin k → ℕ := fun u ↦ (ι u).1
    have hy : StrictMono y := fun a b hab ↦ ι.strictMono hab
    have hrow : IsCup (fun u ↦ (y u : ℝ) + 1) ∨ IsCap (fun u ↦ (y u : ℝ) + 1) := by
      simpa [M, y] using hcc.2 0
    have h2pow : 2 ^ (k - 2) ≤ N := by
      rcases hrow with hcup | hcap
      · have h := cup_nat_exp_lower y hy hcup (k - 1) (by omega) (by omega)
        have hlt : y ⟨k - 1, by omega⟩ < N := (ι ⟨k - 1, by omega⟩).isLt
        rw [show k - 1 - 1 = k - 2 by omega] at h; omega
      · have h := cap_nat_exp_lower y hy hcap (k - 2) (by omega)
        have hlt : y ⟨k - 1, by omega⟩ < N := (ι ⟨k - 1, by omega⟩).isLt
        omega
    have hlog : k - 2 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide : 1 < 2) h2pow
    omega

/-- Concrete `2 × 4` cupcap witness matrix with row 0 increasing cup `(1, 2, 4, 8)` and row 1
decreasing cap `(8, 7, 5, 1)`. -/
def cupCapWitnessMatrix : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![1, 2, 4, 8], ![8, 7, 5, 1]]

theorem cupCapWitnessMatrix_def :
    cupCapWitnessMatrix = Matrix.of ![![1, 2, 4, 8], ![8, 7, 5, 1]] := by rfl

theorem isCupCapMatrix_cupCapWitnessMatrix : IsCupCapMatrix cupCapWitnessMatrix := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    · left; intro a b hab
      fin_cases a <;> fin_cases b <;> revert hab <;> norm_num [cupCapWitnessMatrix]
    · right; intro a b hab
      fin_cases a <;> fin_cases b <;> revert hab <;> norm_num [cupCapWitnessMatrix]
  · fin_cases i
    · left; intro a b c hab hbc
      fin_cases a <;> fin_cases b <;> fin_cases c <;> revert hab hbc <;>
        norm_num [cupCapWitnessMatrix]
    · right; intro a b c hab hbc
      fin_cases a <;> fin_cases b <;> fin_cases c <;> revert hab hbc <;>
        norm_num [cupCapWitnessMatrix]

end SharpnessAndWitness

end Papers.arxiv_2208_01010
