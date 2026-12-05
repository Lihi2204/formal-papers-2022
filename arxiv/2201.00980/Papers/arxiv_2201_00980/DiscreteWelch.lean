module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Discrete and Continuous
   Welch Bounds for Banach Spaces with Applications", Journal of Classical Analysis, Vol. 22,
   No. 2 (2023), 81-111, arXiv:2201.00980 (https://arxiv.org/abs/2201.00980),
   DOI: https://doi.org/10.7153/jca-2023-22-07. Original paper copyright (c) 2022 the author(s),
   licensed under CC-BY-4.0 (http://creativecommons.org/licenses/by/4.0/), provided without
   warranties (https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2201_00980.Defs
public import Papers.arxiv_2201_00980.SymmetricTensor

/-!
# Discrete Welch Bounds for Banach Spaces and Gram-Matrix Refinements

First-order and higher-order discrete Welch bounds for finite-dimensional Banach spaces, classical
Hilbert-space Welch bounds via symmetric tensor powers, real-power spectral trace bounds, `p`-th
power cross-correlation bounds, Banach Gram matrices, and rank-refined Gram/Hadamard Welch bounds
for K. Mahesh Krishna, *Discrete and Continuous Welch Bounds for Banach Spaces with Applications*
(`arXiv:2201.00980`), proved under standard Lean axioms.

## Main declarations

- First-order Banach Welch bounds & equality: `firstWelchBanach_sum_bound`,
  `firstWelchBanach_offDiag_bound`, `firstWelchBanach_normalized_bound`,
  `firstWelchBanach_eq_iff_scalar`, `firstWelchBanach_eq_iff_tight`,
  `firstWelchBanach_equality_counterexample`.
- Higher-order & Hilbert Welch bounds: `welchBanach_sum_bound`, `welchBanach_normalized_bound`,
  `welchBanach_eq_iff_tight_symPow`, `hilbertWelch_higher_sum_bound`,
  `hilbertWelch_higher_offDiag_bound`, `welchTheorem_complexEuclidean`.
- Real-power, Gram & Hadamard bounds: `discreteArbitrary1_ge`, `discreteArbitrary1_le`,
  `discreteArbitrary2_bound`, `discreteArbitrary2_counterexample_unnormalized`,
  `discreteArbitrary2_counterexample_lt_finrank`, `banachGramMatrix`,
  `isDiagNonnegSpecMatrix_banachGramMatrix_innerSL`, `gramFirst_normalized_bound`, `hadamardPow`,
  `isDiagNonnegSpecMatrix_hadamardPow_innerSL`, `hadamardGram_normalized_bound`.

## Source correspondence & errata

- `WELCH.tex` Theorem 1.1, Theorem 2.5,
  Theorem 2.7, Corollary 2.8, Theorem 2.9,
  Theorem 2.10, Definition 2.11, Theorem 2.12, and Theorem 2.13.
- Errata: in Theorems 2.5 & 2.7, equality holds iff the frame operator is `a • I` (`a ≥ 0`);
  tightness (`a ≠ 0`) requires `∑ j, f_j(τ_j) ≠ 0` (`firstWelchBanach_equality_counterexample`).
  Theorem 2.10 omits `f_j(τ_j) = 1` (`discreteArbitrary2_counterexample_unnormalized`) and `d ≤ n`
  (`discreteArbitrary2_counterexample_lt_finrank`).
-/

public section
open scoped InnerProductSpace BigOperators Matrix

namespace Papers.arxiv_2201_00980

section OffDiagHelpers
private lemma choose_add_sub_one_pos {d : ℕ} (hd : 0 < d) (m : ℕ) :
    0 < Nat.choose (d + m - 1) m := Nat.choose_pos (by omega)

private lemma discreteOffDiagMax_nonneg {n : ℕ} (hn : 1 < n) {g : Fin n → Fin n → ℝ}
    (hg : ∀ j k, j ≠ k → 0 ≤ g j k) : 0 ≤ discreteOffDiagMax hn g := by
  let j₀ : Fin n := ⟨0, by omega⟩; let j₁ : Fin n := ⟨1, by omega⟩
  have hne : j₀ ≠ j₁ := fun h ↦ by simpa [j₀, j₁] using congrArg Fin.val h
  exact (hg j₀ j₁ hne).trans (le_discreteOffDiagMax hn g hne)

private lemma discreteOffDiagMax_mul_swap_le_sq {n : ℕ} (hn : 1 < n) {g : Fin n → Fin n → ℝ}
    (hg : ∀ j k, j ≠ k → 0 ≤ g j k) :
    discreteOffDiagMax hn (fun j k ↦ g j k * g k j) ≤ (discreteOffDiagMax hn g) ^ 2 := by
  rw [discreteOffDiagMax_le_iff]; intro j k hjk
  have h2 : g k j ≤ discreteOffDiagMax hn g := by
    rw [← discreteOffDiagMax_swap hn g]; exact le_discreteOffDiagMax hn (fun a b ↦ g b a) hjk
  rw [sq]; exact mul_le_mul (le_discreteOffDiagMax hn g hjk) h2 (hg k j hjk.symm)
    (discreteOffDiagMax_nonneg hn hg)

private lemma sum_univ_eq_diag_add_offDiag {α : Type*} [AddCommMonoid α] {n : ℕ}
    (F : Fin n → Fin n → α) : ∑ j : Fin n, ∑ k : Fin n, F j k =
      (∑ j : Fin n, F j j) + ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, F p.1 p.2 := by
  rw [← Finset.sum_product', ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag Finset.univ), Finset.sum_diag]

private lemma card_offDiag_univ_fin {n : ℕ} :
    ((Finset.univ : Finset (Fin n)).offDiag.card : ℝ) = (n : ℝ) ^ 2 - (n : ℝ) := by
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub (Nat.le_mul_self n), Nat.cast_mul, sq]

private lemma double_sum_re_le_diag_add_offDiag {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Fin n → Fin n → 𝕜) : ∑ j : Fin n, ∑ k : Fin n, RCLike.re (A j k * A k j) ≤
      (∑ j : Fin n, ‖A j j‖ ^ 2) +
        ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, ‖A p.1 p.2 * A p.2 p.1‖ := by
  refine (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ RCLike.re_le_norm _).trans ?_
  rw [sum_univ_eq_diag_add_offDiag fun j k ↦ ‖A j k * A k j‖]; gcongr with j; rw [norm_mul, sq]

private lemma pow_offDiag_prod_bound {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 < n)
    (A : Fin n → Fin n → 𝕜) (m : ℕ) {B : ℝ}
    (hsum : B ≤ ∑ j : Fin n, ∑ k : Fin n, RCLike.re (A j k ^ m * A k j ^ m)) :
    (B - ∑ j : Fin n, ‖A j j‖ ^ (2 * m)) / ((n : ℝ) ^ 2 - (n : ℝ)) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖A j k * A k j‖ ^ m) := by
  have hn1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
  have hdenom_pos : 0 < (n : ℝ) ^ 2 - (n : ℝ) := by nlinarith
  have hoff_le : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, ‖A p.1 p.2 * A p.2 p.1‖ ^ m ≤
      ((n : ℝ) ^ 2 - (n : ℝ)) * discreteOffDiagMax hn (fun j k ↦ ‖A j k * A k j‖ ^ m) := by
    refine (Finset.sum_le_sum fun p hp ↦ le_discreteOffDiagMax hn (fun j k ↦ ‖A j k * A k j‖ ^ m)
      (Finset.mem_offDiag.mp hp).2.2).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, card_offDiag_univ_fin]
  have hsplit := double_sum_re_le_diag_add_offDiag fun j k ↦ A j k ^ m
  have hdiag : (∑ j : Fin n, ‖A j j ^ m‖ ^ 2) = ∑ j : Fin n, ‖A j j‖ ^ (2 * m) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [norm_pow, ← pow_mul, mul_comm]
  have hoff : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, ‖A p.1 p.2 ^ m * A p.2 p.1 ^ m‖ =
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, ‖A p.1 p.2 * A p.2 p.1‖ ^ m :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_pow, norm_pow]
  rw [hdiag, hoff] at hsplit; rw [div_le_iff₀ hdenom_pos]; linarith

private lemma pow_offDiag_bound {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 < n)
    (A : Fin n → Fin n → 𝕜) (m : ℕ) {B : ℝ}
    (hsum : B ≤ ∑ j : Fin n, ∑ k : Fin n, RCLike.re (A j k ^ m * A k j ^ m)) :
    Real.sqrt ((B - ∑ j : Fin n, ‖A j j‖ ^ (2 * m)) / ((n : ℝ) ^ 2 - (n : ℝ))) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖A j k‖ ^ m) := by
  rw [Real.sqrt_le_left (discreteOffDiagMax_nonneg hn fun _ _ _ ↦ pow_nonneg (norm_nonneg _) m)]
  refine (pow_offDiag_prod_bound hn A m hsum).trans ?_
  have hmul : (fun j k : Fin n ↦ ‖A j k * A k j‖ ^ m) = fun j k ↦ ‖A j k‖ ^ m * ‖A k j‖ ^ m := by
    ext j k; rw [norm_mul, mul_pow]
  rw [hmul]; exact discreteOffDiagMax_mul_swap_le_sq hn fun _ _ _ ↦ pow_nonneg (norm_nonneg _) m

private lemma pow_normalized_prod_bound {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 < n)
    (A : Fin n → Fin n → 𝕜) (m : ℕ) {D : ℝ} (hD : 0 < D)
    (hsum : (∑ j : Fin n, RCLike.re (A j j ^ m)) ^ 2 / D ≤
      ∑ j : Fin n, ∑ k : Fin n, RCLike.re (A j k ^ m * A k j ^ m))
    (hdiag : ∀ j : Fin n, A j j = 1) :
    ((n : ℝ) - D) / (D * ((n : ℝ) - 1)) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖A j k * A k j‖ ^ m) := by
  have h := pow_offDiag_prod_bound hn A m hsum
  simp only [hdiag, one_pow, RCLike.one_re, norm_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  have hn1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
  have hD_ne : D ≠ 0 := hD.ne'; have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hnsq_ne : (n : ℝ) ^ 2 - (n : ℝ) ≠ 0 := by nlinarith
  have hquot : (((n : ℝ) ^ 2 / D) - (n : ℝ)) / ((n : ℝ) ^ 2 - (n : ℝ)) =
      ((n : ℝ) - D) / (D * ((n : ℝ) - 1)) := by field_simp
  rwa [hquot] at h

private lemma pow_normalized_bound {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 < n)
    (A : Fin n → Fin n → 𝕜) (m : ℕ) {D : ℝ} (hD : 0 < D) (hDn : D ≤ n)
    (hsum : (∑ j : Fin n, RCLike.re (A j j ^ m)) ^ 2 / D ≤
      ∑ j : Fin n, ∑ k : Fin n, RCLike.re (A j k ^ m * A k j ^ m))
    (hdiag : ∀ j : Fin n, A j j = 1) :
    Real.sqrt (((n : ℝ) - D) / (D * ((n : ℝ) - 1))) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖A j k‖ ^ m) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hn)
  have hrad : 0 ≤ ((n : ℝ) - D) / (D * ((n : ℝ) - 1)) :=
    div_nonneg (sub_nonneg.mpr hDn) (mul_nonneg hD.le hn1_pos.le)
  have hy : 0 ≤ discreteOffDiagMax hn (fun j k ↦ ‖A j k‖ ^ m) :=
    discreteOffDiagMax_nonneg hn fun _ _ _ ↦ pow_nonneg (norm_nonneg _) m
  have hsq : ((n : ℝ) - D) / (D * ((n : ℝ) - 1)) ≤
      (discreteOffDiagMax hn (fun j k ↦ ‖A j k‖ ^ m)) ^ 2 := by
    refine (pow_normalized_prod_bound hn A m hD hsum hdiag).trans ?_
    have hmul : (fun j k : Fin n ↦ ‖A j k * A k j‖ ^ m) =
        fun j k ↦ ‖A j k‖ ^ m * ‖A k j‖ ^ m := by ext j k; rw [norm_mul, mul_pow]
    rw [hmul]; exact discreteOffDiagMax_mul_swap_le_sq hn fun _ _ _ ↦ pow_nonneg (norm_nonneg _) m
  exact (abs_le_of_sq_le_sq' (by rwa [Real.sq_sqrt hrad]) hy).2

end OffDiagHelpers

/-! ### First-order discrete Welch bounds for Banach spaces -/

section FirstOrderBanachWelch

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [FiniteDimensional 𝕜 X] {n : ℕ} {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X}

/-- Under `IsDiagNonnegSpec (discreteFrameOp f τ)`, `∑ j, f_j(τ_j)` has zero imaginary part. -/
theorem firstWelchBanach_im_sum_eq_zero (hspec : IsDiagNonnegSpec (discreteFrameOp f τ)) :
    RCLike.im (∑ j : Fin n, f j (τ j)) = 0 := by
  rw [← trace_discreteFrameOp, ← ofReal_re_trace_eq_of_isDiagNonnegSpec hspec, RCLike.ofReal_im]

/-- Under `IsDiagNonnegSpec (discreteFrameOp f τ)`, `∑ j, ∑ k, f_j(τ_k) * f_k(τ_j)` has zero
imaginary part. -/
theorem firstWelchBanach_im_double_sum_eq_zero (hspec : IsDiagNonnegSpec (discreteFrameOp f τ)) :
    RCLike.im (∑ j : Fin n, ∑ k : Fin n, f j (τ k) * f k (τ j)) = 0 := by
  rw [← trace_discreteFrameOp_sq, ← ofReal_re_trace_sq_eq_of_isDiagNonnegSpec hspec,
    RCLike.ofReal_im]

/-- First-order Banach Welch trace-square sum bound on a `d`-dimensional Banach space (`0 < d`). -/
theorem firstWelchBanach_sum_bound (hd : 0 < Module.finrank 𝕜 X)
    (hspec : IsDiagNonnegSpec (discreteFrameOp f τ)) :
    (∑ j : Fin n, RCLike.re (f j (τ j))) ^ 2 / (Module.finrank 𝕜 X : ℝ) ≤
      ∑ j : Fin n, ∑ k : Fin n, RCLike.re (f j (τ k) * f k (τ j)) := by
  rw [div_le_iff₀' (Nat.cast_pos.mpr hd)]; have hcs := trace_sq_le_finrank_mul_trace_sq hspec
  rw [trace_discreteFrameOp, trace_discreteFrameOp_sq, map_sum] at hcs
  simpa only [map_sum] using hcs

/-- Unnormalized off-diagonal cross-product lower bound for `discreteFrameOp f τ`. -/
theorem firstWelchBanach_offDiag_prod_bound (hd : 0 < Module.finrank 𝕜 X) (hn : 1 < n)
    (hspec : IsDiagNonnegSpec (discreteFrameOp f τ)) :
    (((∑ j : Fin n, RCLike.re (f j (τ j))) ^ 2 / (Module.finrank 𝕜 X : ℝ)) -
        ∑ j : Fin n, ‖f j (τ j)‖ ^ 2) / ((n : ℝ) ^ 2 - (n : ℝ)) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖f j (τ k) * f k (τ j)‖) := by
  simpa using pow_offDiag_prod_bound hn (fun j k ↦ f j (τ k)) 1
    (by simpa using firstWelchBanach_sum_bound hd hspec)

/-- Unnormalized off-diagonal magnitude lower bound for `discreteFrameOp f τ`. -/
theorem firstWelchBanach_offDiag_bound (hd : 0 < Module.finrank 𝕜 X) (hn : 1 < n)
    (hspec : IsDiagNonnegSpec (discreteFrameOp f τ)) :
    Real.sqrt ((((∑ j : Fin n, RCLike.re (f j (τ j))) ^ 2 / (Module.finrank 𝕜 X : ℝ)) -
        ∑ j : Fin n, ‖f j (τ j)‖ ^ 2) / ((n : ℝ) ^ 2 - (n : ℝ))) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖f j (τ k)‖) := by
  simpa using pow_offDiag_bound hn (fun j k ↦ f j (τ k)) 1
    (by simpa using firstWelchBanach_sum_bound hd hspec)

/-- Normalized first-order Banach Welch off-diagonal product bound when `f_j(τ_j) = 1`. -/
theorem firstWelchBanach_normalized_prod_bound (hd : 0 < Module.finrank 𝕜 X) (hn : 1 < n)
    (hspec : IsDiagNonnegSpec (discreteFrameOp f τ)) (hnorm : ∀ j : Fin n, f j (τ j) = 1) :
    ((n : ℝ) - Module.finrank 𝕜 X) / ((Module.finrank 𝕜 X : ℝ) * ((n : ℝ) - 1)) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖f j (τ k) * f k (τ j)‖) := by
  simpa using pow_normalized_prod_bound hn (fun j k ↦ f j (τ k)) 1 (Nat.cast_pos.mpr hd)
    (by simpa using firstWelchBanach_sum_bound hd hspec) hnorm

/-- Normalized first-order discrete Welch bound for Banach spaces (`f_j(τ_j) = 1`, `d ≤ n`). -/
theorem firstWelchBanach_normalized_bound (hd : 0 < Module.finrank 𝕜 X)
    (hdn : Module.finrank 𝕜 X ≤ n) (hn : 1 < n) (hspec : IsDiagNonnegSpec (discreteFrameOp f τ))
    (hnorm : ∀ j : Fin n, f j (τ j) = 1) :
    Real.sqrt (((n : ℝ) - Module.finrank 𝕜 X) / ((Module.finrank 𝕜 X : ℝ) * ((n : ℝ) - 1))) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖f j (τ k)‖) := by
  simpa using pow_normalized_bound hn (fun j k ↦ f j (τ k)) 1 (Nat.cast_pos.mpr hd)
    (Nat.cast_le.mpr hdn) (by simpa using firstWelchBanach_sum_bound hd hspec) hnorm

/-- Equality holds in `firstWelchBanach_sum_bound` iff `S_{f,τ} = a • I_X` for some `a ≥ 0`. -/
theorem firstWelchBanach_eq_iff_scalar (hd : 0 < Module.finrank 𝕜 X)
    (hspec : IsDiagNonnegSpec (discreteFrameOp f τ)) :
    (∑ j : Fin n, RCLike.re (f j (τ j))) ^ 2 / (Module.finrank 𝕜 X : ℝ) =
        ∑ j : Fin n, ∑ k : Fin n, RCLike.re (f j (τ k) * f k (τ j)) ↔
      ∃ a : ℝ, 0 ≤ a ∧ discreteFrameOp f τ = (a : 𝕜) • LinearMap.id := by
  rw [div_eq_iff (Nat.cast_ne_zero.mpr hd.ne'), mul_comm _ (Module.finrank 𝕜 X : ℝ)]
  have hiff := trace_sq_eq_iff_scalar hspec
  rw [trace_discreteFrameOp, trace_discreteFrameOp_sq, map_sum] at hiff
  simpa only [map_sum] using hiff

/-- Under `∑ j, f_j(τ_j) ≠ 0`, equality holds in `firstWelchBanach_sum_bound` iff `(f, τ)` is a
tight discrete approximate Schauder frame. -/
theorem firstWelchBanach_eq_iff_tight (hd : 0 < Module.finrank 𝕜 X)
    (hspec : IsDiagNonnegSpec (discreteFrameOp f τ)) (htr : ∑ j : Fin n, f j (τ j) ≠ 0) :
    (∑ j : Fin n, RCLike.re (f j (τ j))) ^ 2 / (Module.finrank 𝕜 X : ℝ) =
        ∑ j : Fin n, ∑ k : Fin n, RCLike.re (f j (τ k) * f k (τ j)) ↔ IsTightDiscreteASF f τ := by
  rw [firstWelchBanach_eq_iff_scalar hd hspec, isTightDiscreteASF_iff]
  refine ⟨fun ⟨a, _, heq⟩ ↦ ⟨(a : 𝕜), fun ha0 ↦ htr ?_, heq⟩, fun ⟨lam, _, heq⟩ ↦ ?_⟩
  · rw [← trace_discreteFrameOp, heq, ha0, zero_smul, map_zero]
  · obtain ⟨b, ev, hev0, hevb⟩ := isDiagNonnegSpec_iff.mp hspec
    let i₀ : Fin (Module.finrank 𝕜 X) := ⟨0, hd⟩
    have h1 := hevb i₀; rw [heq, LinearMap.smul_apply, LinearMap.id_apply] at h1
    exact ⟨ev i₀, hev0 i₀, (smul_left_injective 𝕜 (b.ne_zero i₀) h1) ▸ heq⟩

/-- Normalized equality characterization (`f_j(τ_j) = 1`, `0 < n`, `0 < dim(X)`). -/
theorem firstWelchBanach_normalized_eq_iff_tight (hd : 0 < Module.finrank 𝕜 X) (hn : 0 < n)
    (hspec : IsDiagNonnegSpec (discreteFrameOp f τ)) (hnorm : ∀ j : Fin n, f j (τ j) = 1) :
    (∑ j : Fin n, RCLike.re (f j (τ j))) ^ 2 / (Module.finrank 𝕜 X : ℝ) =
        ∑ j : Fin n, ∑ k : Fin n, RCLike.re (f j (τ k) * f k (τ j)) ↔ IsTightDiscreteASF f τ := by
  refine firstWelchBanach_eq_iff_tight hd hspec ?_
  simp only [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact Nat.cast_ne_zero.mpr hn.ne'

end FirstOrderBanachWelch

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` (`d = 2, n = 2 ≥ d`) with unit vectors/functionals
whose frame operator vanishes (`IsDiagNonnegSpec`), attaining `0 = 0` in
`firstWelchBanach_sum_bound` while failing `IsTightDiscreteASF`. -/
theorem firstWelchBanach_equality_counterexample :
    ∃ (f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (τ : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (∀ j, ‖τ j‖ = 1) ∧ (∀ j, ‖f j‖ = 1) ∧ IsDiagNonnegSpec (discreteFrameOp f τ) ∧
      (∑ j : Fin 2, RCLike.re (f j (τ j))) ^ 2 /
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) =
        ∑ j : Fin 2, ∑ k : Fin 2, RCLike.re (f j (τ k) * f k (τ j)) ∧ ¬ IsTightDiscreteASF f τ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ innerSL ℝ e₀
  let τ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀]
  have hop_zero : discreteFrameOp f τ = 0 := by ext x i; simp [f, τ, Fin.sum_univ_two]
  refine ⟨f, τ, fun j ↦ by fin_cases j <;> simp [τ, he₀_norm], fun _ ↦ ?_,
    hop_zero ▸ isDiagNonnegSpec_zero, ?_, ?_⟩
  · change ‖InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e₀‖ = 1
    rw [LinearIsometryEquiv.norm_map, he₀_norm]
  · have hp : ∀ k : Fin 2, f 0 (τ k) = if k = 0 then (1 : ℝ) else -1 := fun k ↦ by
      fin_cases k <;> simp [f, τ, e₀]
    simp [Fin.sum_univ_two, show f 1 = f 0 from rfl, hp]
  · rw [isTightDiscreteASF_iff, hop_zero]; rintro ⟨lam, hlam, heq⟩
    have happ := congrArg (fun L : _ →ₗ[ℝ] _ ↦ (L e₀) 0) heq; simp [e₀] at happ
    exact hlam happ.symm

/-! ### Higher-order discrete Welch bounds on symmetric tensor powers -/

section HigherOrderBanachWelch
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [FiniteDimensional 𝕜 X] {n : ℕ} {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X} {m : ℕ}

/-- Higher-order Banach Welch sum bound on `Sym^m(X)` when `0 < dim(X)`. -/
theorem welchBanach_sum_bound (hd : 0 < Module.finrank 𝕜 X) (hspec : IsDiagNonnegSpec
    (linFrameOp (fun j ↦ symDualPow (f j) m) (fun j ↦ symTensorPow (τ j) m))) :
    (∑ j : Fin n, RCLike.re (f j (τ j) ^ m)) ^ 2 /
        (Nat.choose (Module.finrank 𝕜 X + m - 1) m : ℝ) ≤
      ∑ j : Fin n, ∑ k : Fin n, RCLike.re (f j (τ k) ^ m * f k (τ j) ^ m) := by
  rw [div_le_iff₀' (Nat.cast_pos.mpr (choose_add_sub_one_pos hd m))]
  have hcs := trace_sq_le_finrank_mul_trace_sq hspec
  rw [finrank_symPow, trace_linFrameOp, trace_linFrameOp_sq] at hcs
  simpa only [symDualPow_apply_symTensorPow, map_sum] using hcs

/-- Higher-order unnormalized off-diagonal cross-product lower bound for Banach spaces. -/
theorem welchBanach_offDiag_prod_bound (hd : 0 < Module.finrank 𝕜 X) (hn : 1 < n)
    (hspec : IsDiagNonnegSpec
      (linFrameOp (fun j ↦ symDualPow (f j) m) (fun j ↦ symTensorPow (τ j) m))) :
    (((∑ j : Fin n, RCLike.re (f j (τ j) ^ m)) ^ 2 /
        (Nat.choose (Module.finrank 𝕜 X + m - 1) m : ℝ)) - ∑ j : Fin n, ‖f j (τ j)‖ ^ (2 * m)) /
        ((n : ℝ) ^ 2 - (n : ℝ)) ≤ discreteOffDiagMax hn (fun j k ↦ ‖f j (τ k) * f k (τ j)‖ ^ m) :=
  pow_offDiag_prod_bound hn (fun j k ↦ f j (τ k)) m (welchBanach_sum_bound hd hspec)

/-- Higher-order unnormalized off-diagonal magnitude lower bound for Banach spaces. -/
theorem welchBanach_offDiag_bound (hd : 0 < Module.finrank 𝕜 X) (hn : 1 < n)
    (hspec : IsDiagNonnegSpec
      (linFrameOp (fun j ↦ symDualPow (f j) m) (fun j ↦ symTensorPow (τ j) m))) :
    Real.sqrt ((((∑ j : Fin n, RCLike.re (f j (τ j) ^ m)) ^ 2 /
        (Nat.choose (Module.finrank 𝕜 X + m - 1) m : ℝ)) - ∑ j : Fin n, ‖f j (τ j)‖ ^ (2 * m)) /
        ((n : ℝ) ^ 2 - (n : ℝ))) ≤ discreteOffDiagMax hn (fun j k ↦ ‖f j (τ k)‖ ^ m) :=
  pow_offDiag_bound hn (fun j k ↦ f j (τ k)) m (welchBanach_sum_bound hd hspec)

/-- Normalized higher-order Banach Welch off-diagonal product bound when `f_j(τ_j) = 1`. -/
theorem welchBanach_normalized_prod_bound (hd : 0 < Module.finrank 𝕜 X) (hn : 1 < n) (hspec :
    IsDiagNonnegSpec (linFrameOp (fun j ↦ symDualPow (f j) m) (fun j ↦ symTensorPow (τ j) m)))
    (hnorm : ∀ j : Fin n, f j (τ j) = 1) :
    ((n : ℝ) - Nat.choose (Module.finrank 𝕜 X + m - 1) m) /
        ((Nat.choose (Module.finrank 𝕜 X + m - 1) m : ℝ) * ((n : ℝ) - 1)) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖f j (τ k) * f k (τ j)‖ ^ m) :=
  pow_normalized_prod_bound hn (fun j k ↦ f j (τ k)) m
    (Nat.cast_pos.mpr (choose_add_sub_one_pos hd m)) (welchBanach_sum_bound hd hspec) hnorm

/-- Normalized higher-order discrete Welch bound (`f_j(τ_j) = 1`, `choose(d + m - 1, m) ≤ n`). -/
theorem welchBanach_normalized_bound (hd : 0 < Module.finrank 𝕜 X) (hn : 1 < n)
    (hmn : Nat.choose (Module.finrank 𝕜 X + m - 1) m ≤ n) (hspec : IsDiagNonnegSpec
      (linFrameOp (fun j ↦ symDualPow (f j) m) (fun j ↦ symTensorPow (τ j) m)))
    (hnorm : ∀ j : Fin n, f j (τ j) = 1) :
    Real.sqrt (((n : ℝ) - Nat.choose (Module.finrank 𝕜 X + m - 1) m) /
        ((Nat.choose (Module.finrank 𝕜 X + m - 1) m : ℝ) * ((n : ℝ) - 1))) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖f j (τ k)‖ ^ m) :=
  pow_normalized_bound hn (fun j k ↦ f j (τ k)) m (Nat.cast_pos.mpr (choose_add_sub_one_pos hd m))
    (Nat.cast_le.mpr hmn) (welchBanach_sum_bound hd hspec) hnorm

/-- Equality holds in `welchBanach_sum_bound` iff the lifted operator is `a • id` (`a ≥ 0`). -/
theorem welchBanach_eq_iff_scalar (hd : 0 < Module.finrank 𝕜 X) (hspec : IsDiagNonnegSpec
    (linFrameOp (fun j ↦ symDualPow (f j) m) (fun j ↦ symTensorPow (τ j) m))) :
    (∑ j : Fin n, RCLike.re (f j (τ j) ^ m)) ^ 2 /
        (Nat.choose (Module.finrank 𝕜 X + m - 1) m : ℝ) =
      ∑ j : Fin n, ∑ k : Fin n, RCLike.re (f j (τ k) ^ m * f k (τ j) ^ m) ↔
      ∃ a : ℝ, 0 ≤ a ∧ linFrameOp (fun j ↦ symDualPow (f j) m) (fun j ↦ symTensorPow (τ j) m) =
        (a : 𝕜) • LinearMap.id := by
  have hdim_ne : (Nat.choose (Module.finrank 𝕜 X + m - 1) m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (choose_add_sub_one_pos hd m).ne'
  rw [div_eq_iff hdim_ne, mul_comm _ (Nat.choose (Module.finrank 𝕜 X + m - 1) m : ℝ)]
  have hiff := trace_sq_eq_iff_scalar hspec
  rw [finrank_symPow, trace_linFrameOp, trace_linFrameOp_sq] at hiff
  simpa only [symDualPow_apply_symTensorPow, map_sum] using hiff

/-- Under `∑ j, f_j(τ_j)^m ≠ 0`, equality holds in `welchBanach_sum_bound` iff the lifted
symmetric-power frame operator is a nonzero scalar multiple of `LinearMap.id` on `Sym^m(X)`. -/
theorem welchBanach_eq_iff_tight_symPow (hd : 0 < Module.finrank 𝕜 X) (hspec : IsDiagNonnegSpec
    (linFrameOp (fun j ↦ symDualPow (f j) m) (fun j ↦ symTensorPow (τ j) m)))
    (htr : ∑ j : Fin n, f j (τ j) ^ m ≠ 0) :
    (∑ j : Fin n, RCLike.re (f j (τ j) ^ m)) ^ 2 /
        (Nat.choose (Module.finrank 𝕜 X + m - 1) m : ℝ) =
      ∑ j : Fin n, ∑ k : Fin n, RCLike.re (f j (τ k) ^ m * f k (τ j) ^ m) ↔
      ∃ lam : 𝕜, lam ≠ 0 ∧ linFrameOp (fun j ↦ symDualPow (f j) m) (fun j ↦ symTensorPow (τ j) m) =
        lam • LinearMap.id := by
  rw [welchBanach_eq_iff_scalar hd hspec]
  refine ⟨fun ⟨a, _, heq⟩ ↦ ⟨(a : 𝕜), fun ha0 ↦ htr ?_, heq⟩, fun ⟨lam, _, heq⟩ ↦ ?_⟩
  · have htr_op : LinearMap.trace 𝕜 (SymPow 𝕜 X m)
        (linFrameOp (fun j ↦ symDualPow (f j) m) (fun j ↦ symTensorPow (τ j) m)) =
        ∑ j : Fin n, f j (τ j) ^ m := by rw [trace_linFrameOp]; simp
    rw [← htr_op, heq, ha0, zero_smul, map_zero]
  · obtain ⟨b, ev, hev0, hevb⟩ := isDiagNonnegSpec_iff.mp hspec
    have hdim_pos : 0 < Module.finrank 𝕜 (SymPow 𝕜 X m) := by
      rw [finrank_symPow]; exact choose_add_sub_one_pos hd m
    let i₀ : Fin (Module.finrank 𝕜 (SymPow 𝕜 X m)) := ⟨0, hdim_pos⟩
    have h1 := hevb i₀; rw [heq, LinearMap.smul_apply, LinearMap.id_apply] at h1
    exact ⟨ev i₀, hev0 i₀, (smul_left_injective 𝕜 (b.ne_zero i₀) h1) ▸ heq⟩

end HigherOrderBanachWelch

/-! ### Classical Hilbert-space Welch bounds deduced as a corollary -/

section HilbertWelchCorollary
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [FiniteDimensional 𝕜 H] {n : ℕ} {τ : Fin n → H}

/-- Classical higher-order Hilbert-space Welch sum bound deduced from `welchBanach_sum_bound`. -/
theorem hilbertWelch_higher_sum_bound (hd : 0 < Module.finrank 𝕜 H)
    (hunit : ∀ j : Fin n, ‖τ j‖ = 1) (m : ℕ) :
    ((n : ℝ) ^ 2) / (Nat.choose (Module.finrank 𝕜 H + m - 1) m : ℝ) ≤
      ∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_𝕜‖ ^ (2 * m) := by
  let f : Fin n → StrongDual 𝕜 H := fun j ↦ innerSL 𝕜 (τ j)
  have hdiag : ∀ j : Fin n, f j (τ j) = 1 := fun j ↦ by
    change ⟪τ j, τ j⟫_𝕜 = 1; rw [inner_self_eq_norm_sq_to_K, hunit j, RCLike.ofReal_one, one_pow]
  have hterm : ∀ j k : Fin n,
      RCLike.re (f j (τ k) ^ m * f k (τ j) ^ m) = ‖⟪τ j, τ k⟫_𝕜‖ ^ (2 * m) := fun j k ↦ by
    change RCLike.re (⟪τ j, τ k⟫_𝕜 ^ m * ⟪τ k, τ j⟫_𝕜 ^ m) = ‖⟪τ j, τ k⟫_𝕜‖ ^ (2 * m)
    rw [← inner_conj_symm (τ k) (τ j), ← mul_pow, RCLike.mul_conj, ← pow_mul,
      ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have h := welchBanach_sum_bound hd (f := f) (τ := τ)
    (hilbert_symPow_linFrameOp_isDiagNonnegSpec (𝕜 := 𝕜) τ m)
  simpa only [hdiag, one_pow, RCLike.one_re, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, hterm] using h

/-- Classical first-order Hilbert-space Welch sum bound (`m = 1` specialization). -/
theorem hilbertWelch_first_sum_bound (hd : 0 < Module.finrank 𝕜 H)
    (hunit : ∀ j : Fin n, ‖τ j‖ = 1) :
    ((n : ℝ) ^ 2) / (Module.finrank 𝕜 H : ℝ) ≤ ∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_𝕜‖ ^ 2 := by
  simpa [Nat.add_sub_cancel, Nat.choose_one_right] using hilbertWelch_higher_sum_bound hd hunit 1

/-- Classical higher-order Hilbert-space Welch off-diagonal bound. -/
theorem hilbertWelch_higher_offDiag_bound (hd : 0 < Module.finrank 𝕜 H) (hn : 1 < n)
    (hunit : ∀ j : Fin n, ‖τ j‖ = 1) (m : ℕ) :
    (((n : ℝ) / (Nat.choose (Module.finrank 𝕜 H + m - 1) m : ℝ)) - 1) / ((n : ℝ) - 1) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖⟪τ j, τ k⟫_𝕜‖ ^ (2 * m)) := by
  let f : Fin n → StrongDual 𝕜 H := fun j ↦ innerSL 𝕜 (τ j)
  have hdiag : ∀ j : Fin n, f j (τ j) = 1 := fun j ↦ by
    change ⟪τ j, τ j⟫_𝕜 = 1; rw [inner_self_eq_norm_sq_to_K, hunit j, RCLike.ofReal_one, one_pow]
  have h := welchBanach_normalized_prod_bound hd hn (f := f) (τ := τ)
    (hilbert_symPow_linFrameOp_isDiagNonnegSpec (𝕜 := 𝕜) τ m) hdiag
  have hoff : (fun j k : Fin n ↦ ‖f j (τ k) * f k (τ j)‖ ^ m) =
      fun j k ↦ ‖⟪τ j, τ k⟫_𝕜‖ ^ (2 * m) := by
    ext j k; change ‖⟪τ j, τ k⟫_𝕜 * ⟪τ k, τ j⟫_𝕜‖ ^ m = ‖⟪τ j, τ k⟫_𝕜‖ ^ (2 * m)
    rw [norm_mul, norm_inner_symm (τ k) (τ j), ← sq, ← pow_mul]
  have hD_ne : (Nat.choose (Module.finrank 𝕜 H + m - 1) m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (choose_add_sub_one_pos hd m).ne'
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.one_lt_cast.mpr hn).ne'
  have hlhs : (((n : ℝ) / (Nat.choose (Module.finrank 𝕜 H + m - 1) m : ℝ)) - 1) / ((n : ℝ) - 1) =
      ((n : ℝ) - Nat.choose (Module.finrank 𝕜 H + m - 1) m) /
        ((Nat.choose (Module.finrank 𝕜 H + m - 1) m : ℝ) * ((n : ℝ) - 1)) := by field_simp
  rwa [hoff, ← hlhs] at h

/-- Classical first-order Hilbert-space Welch off-diagonal bound (`m = 1` specialization). -/
theorem hilbertWelch_first_offDiag_bound (hd : 0 < Module.finrank 𝕜 H) (hn : 1 < n)
    (hunit : ∀ j : Fin n, ‖τ j‖ = 1) :
    ((n : ℝ) - Module.finrank 𝕜 H) / ((Module.finrank 𝕜 H : ℝ) * ((n : ℝ) - 1)) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖⟪τ j, τ k⟫_𝕜‖ ^ 2) := by
  have h := hilbertWelch_higher_offDiag_bound hd hn hunit 1
  rw [Nat.add_sub_cancel, Nat.choose_one_right, show 2 * 1 = 2 from rfl] at h
  have hd_ne : (Module.finrank 𝕜 H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.one_lt_cast.mpr hn).ne'
  have hlhs : (((n : ℝ) / (Module.finrank 𝕜 H : ℝ)) - 1) / ((n : ℝ) - 1) =
      ((n : ℝ) - Module.finrank 𝕜 H) / ((Module.finrank 𝕜 H : ℝ) * ((n : ℝ) - 1)) := by field_simp
  rwa [hlhs] at h

end HilbertWelchCorollary

/-- Classical Welch bounds for unit vectors in `EuclideanSpace ℂ (Fin d)` (`0 < d`, `1 < n`). -/
theorem welchTheorem_complexEuclidean {d n : ℕ} (hd : 0 < d) (hn : 1 < n)
    {τ : Fin n → EuclideanSpace ℂ (Fin d)} (hunit : ∀ j : Fin n, ‖τ j‖ = 1) :
    (∀ m : ℕ, ((n : ℝ) ^ 2) / (Nat.choose (d + m - 1) m : ℝ) ≤
        ∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_ℂ‖ ^ (2 * m)) ∧
    (((n : ℝ) ^ 2) / (d : ℝ) ≤ ∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_ℂ‖ ^ 2) ∧
    (∀ m : ℕ, (((n : ℝ) / (Nat.choose (d + m - 1) m : ℝ)) - 1) / ((n : ℝ) - 1) ≤
        discreteOffDiagMax hn (fun j k ↦ ‖⟪τ j, τ k⟫_ℂ‖ ^ (2 * m))) ∧
    (((n : ℝ) - d) / ((d : ℝ) * ((n : ℝ) - 1)) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖⟪τ j, τ k⟫_ℂ‖ ^ 2)) := by
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) = d := by simp
  have hd' : 0 < Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) := by rwa [hfin]
  exact ⟨fun m ↦ by simpa [hfin] using hilbertWelch_higher_sum_bound hd' hunit m,
    by simpa [hfin] using hilbertWelch_first_sum_bound hd' hunit,
    fun m ↦ by simpa [hfin] using hilbertWelch_higher_offDiag_bound hd' hn hunit m,
    by simpa [hfin] using hilbertWelch_first_offDiag_bound hd' hn hunit⟩

/-! ### Real-power spectral trace bounds and `p`-th power cross-correlation bounds -/

section RealPowerWelch
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [FiniteDimensional 𝕜 X] {n : ℕ} {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X}

/-- Real-power spectral trace lower bound (`1 ≤ r`). -/
theorem discreteArbitrary1_ge (hd : 0 < Module.finrank 𝕜 X)
    (hspec : IsDiagNonnegSpec (discreteFrameOp f τ)) {r : ℝ} (hr : 1 ≤ r) :
    (∑ j : Fin n, RCLike.re (f j (τ j))) ^ r / (Module.finrank 𝕜 X : ℝ) ^ (r - 1) ≤
      rpowTrace (discreteFrameOp f τ) hspec r := by
  rw [div_le_iff₀' (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd) (r - 1))]
  have h := trace_rpow_le_mul_rpowTrace hspec hd hr; rwa [trace_discreteFrameOp, map_sum] at h

/-- Real-power spectral trace upper bound (`0 < r < 1`). -/
theorem discreteArbitrary1_le (hd : 0 < Module.finrank 𝕜 X)
    (hspec : IsDiagNonnegSpec (discreteFrameOp f τ)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    rpowTrace (discreteFrameOp f τ) hspec r ≤
      (∑ j : Fin n, RCLike.re (f j (τ j))) ^ r / (Module.finrank 𝕜 X : ℝ) ^ (r - 1) := by
  rw [le_div_iff₀' (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd) (r - 1))]
  have h := mul_rpowTrace_le_trace_rpow hspec hd hr0 hr1; rwa [trace_discreteFrameOp, map_sum] at h

/-- Normalized real-power spectral trace lower bound (`1 ≤ r`, `f_j(τ_j) = 1`). -/
theorem discreteArbitrary1_normalized_ge (hd : 0 < Module.finrank 𝕜 X)
    (hspec : IsDiagNonnegSpec (discreteFrameOp f τ)) (hnorm : ∀ j : Fin n, f j (τ j) = 1)
    {r : ℝ} (hr : 1 ≤ r) :
    (n : ℝ) ^ r / (Module.finrank 𝕜 X : ℝ) ^ (r - 1) ≤ rpowTrace (discreteFrameOp f τ) hspec r := by
  simpa [hnorm] using discreteArbitrary1_ge hd hspec hr

/-- Normalized real-power spectral trace upper bound (`0 < r < 1`, `f_j(τ_j) = 1`). -/
theorem discreteArbitrary1_normalized_le (hd : 0 < Module.finrank 𝕜 X)
    (hspec : IsDiagNonnegSpec (discreteFrameOp f τ)) (hnorm : ∀ j : Fin n, f j (τ j) = 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    rpowTrace (discreteFrameOp f τ) hspec r ≤ (n : ℝ) ^ r / (Module.finrank 𝕜 X : ℝ) ^ (r - 1) := by
  simpa [hnorm] using discreteArbitrary1_le hd hspec hr0 hr1

/-- Normalized `p`-th power discrete Welch bound (`2 < p`, `d ≤ n`, `1 < n`, `f_j(τ_j) = 1`). -/
theorem discreteArbitrary2_bound (hd : 0 < Module.finrank 𝕜 X)
    (hdn : Module.finrank 𝕜 X ≤ n) (hn : 1 < n) {p : ℝ} (hp : 2 < p)
    (hspec : IsDiagNonnegSpec (discreteFrameOp f τ)) (hnorm : ∀ j : Fin n, f j (τ j) = 1) :
    (n : ℝ) * ((n : ℝ) - 1) *
        (((n : ℝ) - Module.finrank 𝕜 X) / ((Module.finrank 𝕜 X : ℝ) * ((n : ℝ) - 1))) ^ (p / 2) +
        (n : ℝ) ≤ ∑ j : Fin n, ∑ k : Fin n, ‖f j (τ k) * f k (τ j)‖ ^ (p / 2) := by
  set d := Module.finrank 𝕜 X; set S_off := (Finset.univ : Finset (Fin n)).offDiag
  set g : Fin n × Fin n → ℝ := fun x ↦ ‖f x.1 (τ x.2) * f x.2 (τ x.1)‖
  set u : ℝ := p / 2; set q : ℝ := p / (p - 2); set M : ℝ := (n : ℝ) * ((n : ℝ) - 1)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
  have hM_pos : 0 < M := mul_pos (by linarith) (by linarith)
  have hp2_pos : 0 < p - 2 := sub_pos.mpr hp
  have hu_pos : 0 < u := div_pos (by linarith) zero_lt_two
  have huq : u.HolderConjugate q :=
    Real.holderConjugate_iff.mpr ⟨by dsimp [u]; linarith, by dsimp [u, q]; field_simp; ring⟩
  have hcard_M : (S_off.card : ℝ) = M := by rw [card_offDiag_univ_fin]; dsimp [M]; ring
  have hl1_bound : (n : ℝ) ^ 2 / (d : ℝ) - (n : ℝ) ≤ ∑ x ∈ S_off, g x := by
    have hcomb := (firstWelchBanach_sum_bound hd hspec).trans
      (double_sum_re_le_diag_add_offDiag fun j k ↦ f j (τ k))
    simp only [hnorm, RCLike.one_re, norm_one, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at hcomb; linarith
  have hholder : ∑ x ∈ S_off, g x ≤ (∑ x ∈ S_off, g x ^ u) ^ (1 / u) * M ^ (1 / q) := by
    have hh := Real.inner_le_Lp_mul_Lq_of_nonneg S_off huq (f := g) (g := fun _ ↦ (1 : ℝ))
      (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ zero_le_one)
    have h1sum : (∑ _x ∈ S_off, (1 : ℝ) ^ q) = M := by
      rw [Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_M]
    simpa only [mul_one, h1sum] using hh
  set A : ℝ := ∑ x ∈ S_off, g x ^ u
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) u
  have hlhs_nonneg : 0 ≤ (n : ℝ) ^ 2 / (d : ℝ) - (n : ℝ) := by
    rw [show (n : ℝ) ^ 2 / (d : ℝ) - (n : ℝ) = (n : ℝ) * ((n : ℝ) - d) / (d : ℝ) by field_simp]
    exact div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr (Nat.cast_le.mpr hdn))) hd_pos.le
  have hrpow := Real.rpow_le_rpow hlhs_nonneg (hl1_bound.trans hholder) hu_pos.le
  have hrhs_simp : (A ^ (1 / u) * M ^ (1 / q)) ^ u = A * M ^ (u - 1) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hA_nonneg _) (Real.rpow_nonneg hM_pos.le _),
      ← Real.rpow_mul hA_nonneg, one_div_mul_cancel hu_pos.ne', Real.rpow_one,
      ← Real.rpow_mul hM_pos.le]
    congr 2; change 1 / (p / (p - 2)) * (p / 2) = p / 2 - 1; field_simp
  rw [hrhs_simp] at hrpow
  have hoff_bound : M * (((n : ℝ) - d) / ((d : ℝ) * ((n : ℝ) - 1))) ^ u ≤ A := by
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
    have hquot : ((n : ℝ) - d) / ((d : ℝ) * ((n : ℝ) - 1)) =
        ((n : ℝ) ^ 2 / (d : ℝ) - (n : ℝ)) / M := by
      change ((n : ℝ) - d) / ((d : ℝ) * ((n : ℝ) - 1)) =
        ((n : ℝ) ^ 2 / (d : ℝ) - (n : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1)); field_simp
    have hMu : M ^ u = M * M ^ (u - 1) := by
      conv_lhs => rw [show u = 1 + (u - 1) by ring, Real.rpow_add hM_pos, Real.rpow_one]
    have hM_u1_pos : 0 < M ^ (u - 1) := Real.rpow_pos_of_pos hM_pos (u - 1)
    rw [← le_div_iff₀' hM_pos, hquot, Real.div_rpow hlhs_nonneg hM_pos.le, hMu]
    exact (div_le_div_of_nonneg_right hrpow (mul_pos hM_pos hM_u1_pos).le).trans_eq
      (mul_div_mul_right A M hM_u1_pos.ne')
  have hfull_split : ∑ j : Fin n, ∑ k : Fin n, ‖f j (τ k) * f k (τ j)‖ ^ u = (n : ℝ) + A := by
    rw [sum_univ_eq_diag_add_offDiag fun j k ↦ ‖f j (τ k) * f k (τ j)‖ ^ u]; congr 1; simp [hnorm]
  rw [hfull_split]; linarith

end RealPowerWelch

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` (`d = 2, n = 3 ≥ d, p = 4 > 2`) showing that the
unnormalized `p`-th power cross-correlation lower bound fails without `f_j(τ_j) = 1`, even for a
bijective discrete ASF with positive diagonalizable spectrum and nonzero vectors/functionals. -/
theorem discreteArbitrary2_counterexample_unnormalized :
    ∃ (f : Fin 3 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (τ : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      (∀ j, τ j ≠ 0) ∧ (∀ j, f j ≠ 0) ∧ IsDiscreteASF f τ ∧
      IsDiagNonnegSpec (discreteFrameOp f τ) ∧
      ¬ ((3 : ℝ) * ((3 : ℝ) - 1) * (((3 : ℝ) -
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)) /
          ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) * ((3 : ℝ) - 1))) ^ ((4 : ℝ) / 2) +
          (3 : ℝ) ≤ ∑ j : Fin 3, ∑ k : Fin 3, ‖f j (τ k) * f k (τ j)‖ ^ ((4 : ℝ) / 2)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let τ : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![(1 / 2 : ℝ) • e₀, (1 / 2 : ℝ) • e₁, (1 / 2 : ℝ) • e₀]
  let f : Fin 3 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := fun j ↦ innerSL ℝ (τ j)
  have hτ_norm : ∀ j : Fin 3, ‖τ j‖ = 1 / 2 := fun j ↦ by
    fin_cases j <;> simp [τ, e₀, e₁, norm_smul]
  have hop_apply : ∀ x : EuclideanSpace ℝ (Fin 2),
      discreteFrameOp f τ x = (1 / 2 : ℝ) • (x 0 • e₀) + (1 / 4 : ℝ) • (x 1 • e₁) := fun x ↦ by
    ext i; have hx0 : ⟪e₀, x⟫_ℝ = x 0 := by simp [e₀, EuclideanSpace.inner_single_left]
    have hx1 : ⟪e₁, x⟫_ℝ = x 1 := by simp [e₁, EuclideanSpace.inner_single_left]
    fin_cases i <;> simp [f, τ, Fin.sum_univ_three, inner_smul_left, hx0, hx1, e₀, e₁] <;> ring
  refine ⟨f, τ, fun j hz ↦ by have h := hτ_norm j; rw [hz, norm_zero] at h; norm_num at h, ?_, ?_,
    ?_, ?_⟩
  · intro j hzero
    have h := (LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ _) (τ j)).trans (hτ_norm j)
    rw [show InnerProductSpace.toDual ℝ _ (τ j) = f j from rfl, hzero, norm_zero] at h
    norm_num at h
  · rw [isDiscreteASF_iff, Function.bijective_iff_has_inverse]
    exact ⟨fun y ↦ (2 * y 0) • e₀ + (4 * y 1) • e₁,
      fun x ↦ by ext i; rw [hop_apply]; fin_cases i <;> simp [e₀, e₁],
      fun y ↦ by ext i; rw [hop_apply]; fin_cases i <;> simp [e₀, e₁]⟩
  · have heq : discreteFrameOp f τ = TauCeti.frameOperator ℝ τ := by
      ext x i; simp [TauCeti.frameOperator_apply, f]
    rw [heq]; exact isDiagNonnegSpec_of_isPositive (TauCeti.isPositive_frameOperator τ)
  · rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 by simp,
      show (4 : ℝ) / 2 = (2 : ℝ) by norm_num]
    simp only [Real.rpow_two]
    have h00 : f 0 (τ 0) = 1 / 4 := by simp [f, τ, e₀]; norm_num
    have h01 : f 0 (τ 1) = 0 := by simp [f, τ, e₀, e₁, EuclideanSpace.inner_single_left]
    have h10 : f 1 (τ 0) = 0 := by simp [f, τ, e₀, e₁, EuclideanSpace.inner_single_left]
    have h11 : f 1 (τ 1) = 1 / 4 := by simp [f, τ, e₁]; norm_num
    simp only [Fin.sum_univ_three, show f 2 = f 0 from rfl, show τ 2 = τ 0 from rfl,
      h00, h01, h10, h11]; norm_num

/-- Counterexample on `EuclideanSpace ℝ (Fin 3)` (`d = 3, n = 2 < d, p = 4 > 2`) showing that
Theorem 2.10 also fails when `d ≤ n` is omitted, even when
`f_j(τ_j) = 1`, `‖τ_j‖ = 1`, `‖f_j‖ = 1`, and `IsDiagNonnegSpec` all hold (`2 < 20 / 9`). -/
theorem discreteArbitrary2_counterexample_lt_finrank :
    ∃ (f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))
      (τ : Fin 2 → EuclideanSpace ℝ (Fin 3)),
      (∀ j, ‖τ j‖ = 1) ∧ (∀ j, ‖f j‖ = 1) ∧ (∀ j, f j (τ j) = 1) ∧
      IsDiagNonnegSpec (discreteFrameOp f τ) ∧
      ¬ ((2 : ℝ) * ((2 : ℝ) - 1) * (((2 : ℝ) -
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ)) /
          ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) * ((2 : ℝ) - 1))) ^ ((4 : ℝ) / 2) +
          (2 : ℝ) ≤ ∑ j : Fin 2, ∑ k : Fin 2, ‖f j (τ k) * f k (τ j)‖ ^ ((4 : ℝ) / 2)) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let τ : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![e₀, e₁]
  let f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := fun j ↦ innerSL ℝ (τ j)
  have hτ_unit : ∀ j : Fin 2, ‖τ j‖ = 1 := fun j ↦ by fin_cases j <;> simp [τ, e₀, e₁]
  refine ⟨f, τ, hτ_unit, fun j ↦ ?_, fun j ↦ ?_, ?_, ?_⟩
  · change ‖InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (τ j)‖ = 1
    rw [LinearIsometryEquiv.norm_map, hτ_unit j]
  · fin_cases j <;> simp [f, τ, e₀, e₁]
  · have heq : discreteFrameOp f τ = TauCeti.frameOperator ℝ τ := by
      ext x i; simp [TauCeti.frameOperator_apply, f]
    rw [heq]; exact isDiagNonnegSpec_of_isPositive (TauCeti.isPositive_frameOperator τ)
  · rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 by simp,
      show (4 : ℝ) / 2 = (2 : ℝ) by norm_num]
    simp only [Real.rpow_two]
    have h00 : f 0 (τ 0) = 1 := by simp [f, τ, e₀]
    have h01 : f 0 (τ 1) = 0 := by simp [f, τ, e₀, e₁, EuclideanSpace.inner_single_left]
    have h10 : f 1 (τ 0) = 0 := by simp [f, τ, e₀, e₁, EuclideanSpace.inner_single_left]
    have h11 : f 1 (τ 1) = 1 := by simp [f, τ, e₁]
    simp only [Fin.sum_univ_two, h00, h01, h10, h11]; norm_num

/-! ### Banach Gram matrices, Hadamard powers, and rank-refined Welch bounds -/

private lemma matrix_rank_sum_bound {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {M : Matrix (Fin n) (Fin n) 𝕜}
    (hM : IsDiagNonnegSpecMatrix M) (hrank : 0 < M.rank) :
    (∑ j : Fin n, RCLike.re (M j j)) ^ 2 / (M.rank : ℝ) ≤
      ∑ j : Fin n, ∑ k : Fin n, RCLike.re (M j k * M k j) := by
  rw [div_le_iff₀' (Nat.cast_pos.mpr hrank)]; have h := hM.rank_bound
  have htr1 : RCLike.re (Matrix.trace M) = ∑ j : Fin n, RCLike.re (M j j) := by simp [Matrix.trace]
  have htr2 : RCLike.re (Matrix.trace (M * M)) =
      ∑ j : Fin n, ∑ k : Fin n, RCLike.re (M j k * M k j) := by
    simp [Matrix.trace, Matrix.mul_apply]
  rwa [htr1, htr2] at h

section BanachGramMatrix
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {n : ℕ}

/-- The Banach-space Gram matrix `G_{f,τ} = [f_j(τ_k)]_{1 ≤ j, k ≤ n}` of `(f, τ)`. -/
def banachGramMatrix (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun j k ↦ f j (τ k)

/-- Unapplied matrix-constructor expansion of `banachGramMatrix`. -/
theorem banachGramMatrix_def (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) :
    banachGramMatrix f τ = Matrix.of fun j k ↦ f j (τ k) := by rfl

@[simp, grind =] theorem banachGramMatrix_apply (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X)
    (j k : Fin n) : banachGramMatrix f τ j k = f j (τ k) := by rfl

/-- Factorization `θ_f ∘ θ_τ = G_{f,τ}` of the discrete analysis and synthesis operators. -/
theorem discreteAnalysisOp_comp_discreteSynthesisOp (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) :
    discreteAnalysisOp f ∘ₗ discreteSynthesisOp τ = Matrix.toLin' (banachGramMatrix f τ) := by
  apply LinearMap.ext; intro a; ext j
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Hilbert specialization `banachGramMatrix (fun j ↦ innerSL 𝕜 (τ j)) τ = Matrix.gram 𝕜 τ`. -/
theorem banachGramMatrix_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (τ : Fin n → H) : banachGramMatrix (fun j ↦ innerSL 𝕜 (τ j)) τ = Matrix.gram 𝕜 τ := by
  ext j k; simp [Matrix.gram_apply]

/-- In any inner product space `H`, the Hilbert Gram matrix `banachGramMatrix (innerSL ∘ τ) τ`
is diagonalizable with nonnegative real eigenvalues (`IsDiagNonnegSpecMatrix`). -/
theorem isDiagNonnegSpecMatrix_banachGramMatrix_innerSL {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (τ : Fin n → H) :
    IsDiagNonnegSpecMatrix (banachGramMatrix (fun j ↦ innerSL 𝕜 (τ j)) τ) := by
  let e : (Fin n → 𝕜) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) :=
    (WithLp.linearEquiv 2 𝕜 (Fin n → 𝕜)).symm
  let M : Matrix (Fin n) (Fin n) 𝕜 := banachGramMatrix (fun j ↦ innerSL 𝕜 (τ j)) τ
  let T : EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) := e.conj (Matrix.toLin' M)
  have hinner : ∀ x y : EuclideanSpace 𝕜 (Fin n),
      ⟪x, T y⟫_𝕜 = ⟪∑ j : Fin n, x j • τ j, ∑ k : Fin n, y k • τ k⟫_𝕜 := fun x y ↦ by
    rw [PiLp.inner_apply, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hTy : (T y) j = ∑ k : Fin n, ⟪τ j, τ k⟫_𝕜 * y k := by
      simp [T, e, M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    rw [RCLike.inner_apply, hTy, inner_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_left, inner_smul_right]
    ring
  have hsym : T.IsSymmetric := fun x y ↦ by
    rw [← inner_conj_symm (T x) y, hinner y x, inner_conj_symm, hinner x y]
  have hpos : T.IsPositive := ⟨hsym, fun x ↦ by
    rw [hsym x x, hinner x x]
    exact inner_self_nonneg⟩
  have hT : IsDiagNonnegSpec T := isDiagNonnegSpec_of_isPositive hpos
  simpa [isDiagNonnegSpecMatrix_iff, T, M] using hT.conj e.symm

/-- The rank of `banachGramMatrix f τ` is bounded above by `n`. -/
theorem banachGramMatrix_rank_le (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) :
    (banachGramMatrix f τ).rank ≤ n := Matrix.rank_le_height _

section GramBounds
variable {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X}

/-- Rank-refined Gram-matrix Welch sum bound on any Banach space `X`. -/
theorem gramFirst_sum_bound (hG : IsDiagNonnegSpecMatrix (banachGramMatrix f τ))
    (hrank : 0 < (banachGramMatrix f τ).rank) :
    (∑ j : Fin n, RCLike.re (f j (τ j))) ^ 2 / ((banachGramMatrix f τ).rank : ℝ) ≤
      ∑ j : Fin n, ∑ k : Fin n, RCLike.re (f j (τ k) * f k (τ j)) := matrix_rank_sum_bound hG hrank

/-- Rank-refined unnormalized Gram-matrix off-diagonal product bound. -/
theorem gramFirst_offDiag_prod_bound (hn : 1 < n)
    (hG : IsDiagNonnegSpecMatrix (banachGramMatrix f τ)) (hrank : 0 < (banachGramMatrix f τ).rank) :
    (((∑ j : Fin n, RCLike.re (f j (τ j))) ^ 2 / ((banachGramMatrix f τ).rank : ℝ)) -
        ∑ j : Fin n, ‖f j (τ j)‖ ^ 2) / ((n : ℝ) ^ 2 - (n : ℝ)) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖f j (τ k) * f k (τ j)‖) := by
  simpa using pow_offDiag_prod_bound hn (fun j k ↦ f j (τ k)) 1
    (by simpa using gramFirst_sum_bound hG hrank)

/-- Rank-refined unnormalized Gram-matrix off-diagonal magnitude bound. -/
theorem gramFirst_offDiag_bound (hn : 1 < n)
    (hG : IsDiagNonnegSpecMatrix (banachGramMatrix f τ)) (hrank : 0 < (banachGramMatrix f τ).rank) :
    Real.sqrt ((((∑ j : Fin n, RCLike.re (f j (τ j))) ^ 2 / ((banachGramMatrix f τ).rank : ℝ)) -
        ∑ j : Fin n, ‖f j (τ j)‖ ^ 2) / ((n : ℝ) ^ 2 - (n : ℝ))) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖f j (τ k)‖) := by
  simpa using pow_offDiag_bound hn (fun j k ↦ f j (τ k)) 1
    (by simpa using gramFirst_sum_bound hG hrank)

/-- Rank-refined normalized Gram-matrix off-diagonal product bound when `f_j(τ_j) = 1`. -/
theorem gramFirst_normalized_prod_bound (hn : 1 < n)
    (hG : IsDiagNonnegSpecMatrix (banachGramMatrix f τ)) (hrank : 0 < (banachGramMatrix f τ).rank)
    (hnorm : ∀ j : Fin n, f j (τ j) = 1) :
    ((n : ℝ) - (banachGramMatrix f τ).rank) /
        (((banachGramMatrix f τ).rank : ℝ) * ((n : ℝ) - 1)) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖f j (τ k) * f k (τ j)‖) := by
  simpa using pow_normalized_prod_bound hn (fun j k ↦ f j (τ k)) 1 (Nat.cast_pos.mpr hrank)
    (by simpa using gramFirst_sum_bound hG hrank) hnorm

/-- Rank-refined normalized Gram-matrix Welch bound when `f_j(τ_j) = 1`. -/
theorem gramFirst_normalized_bound (hn : 1 < n)
    (hG : IsDiagNonnegSpecMatrix (banachGramMatrix f τ)) (hrank : 0 < (banachGramMatrix f τ).rank)
    (hnorm : ∀ j : Fin n, f j (τ j) = 1) :
    Real.sqrt (((n : ℝ) - (banachGramMatrix f τ).rank) /
        (((banachGramMatrix f τ).rank : ℝ) * ((n : ℝ) - 1))) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖f j (τ k)‖) := by
  simpa using pow_normalized_bound hn (fun j k ↦ f j (τ k)) 1 (Nat.cast_pos.mpr hrank)
    (Nat.cast_le.mpr (banachGramMatrix_rank_le f τ)) (by simpa using gramFirst_sum_bound hG hrank)
    hnorm

end GramBounds
end BanachGramMatrix

section HadamardGramWelch
/-- Iterated Hadamard (Schur/entrywise) `m`-th power `M^{\circ m}` of a matrix `M`. -/
def hadamardPow {ι₁ ι₂ α : Type*} [Monoid α] (M : Matrix ι₁ ι₂ α) : ℕ → Matrix ι₁ ι₂ α
  | 0 => Matrix.of fun _ _ ↦ 1
  | k + 1 => hadamardPow M k ⊙ M

/-- Base case `hadamardPow M 0 = Matrix.of fun _ _ ↦ 1`. -/
theorem hadamardPow_zero {ι₁ ι₂ α : Type*} [Monoid α] (M : Matrix ι₁ ι₂ α) :
    hadamardPow M 0 = Matrix.of fun _ _ ↦ 1 := by rfl

/-- Recursive step `hadamardPow M (k + 1) = hadamardPow M k ⊙ M`. -/
theorem hadamardPow_succ {ι₁ ι₂ α : Type*} [Monoid α] (M : Matrix ι₁ ι₂ α) (k : ℕ) :
    hadamardPow M (k + 1) = hadamardPow M k ⊙ M := by rfl

@[simp, grind =] theorem hadamardPow_apply {ι₁ ι₂ α : Type*} [Monoid α] (M : Matrix ι₁ ι₂ α)
    (k : ℕ) (i : ι₁) (j : ι₂) : hadamardPow M k i j = M i j ^ k := by
  induction k with
  | zero => simp [hadamardPow_zero]
  | succ k ih => rw [hadamardPow_succ, Matrix.hadamard_apply, ih, pow_succ]

/-- First Hadamard power `hadamardPow M 1 = M`. -/
theorem hadamardPow_one {ι₁ ι₂ α : Type*} [Monoid α] (M : Matrix ι₁ ι₂ α) :
    hadamardPow M 1 = M := by ext i j; simp

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {n : ℕ}

/-- Identity `G_{f,τ}^{\circ m} = [f_j^{\otimes m}(τ_k^{\otimes m})]` on symmetric tensor powers. -/
theorem hadamardPow_banachGramMatrix_eq_symPow (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X)
    (m : ℕ) : hadamardPow (banachGramMatrix f τ) m =
      Matrix.of fun j k ↦ symDualPow (f j) m (symTensorPow (τ k) m) := by ext j k; simp

/-- Every Hadamard power `hadamardPow (banachGramMatrix (innerSL ∘ τ) τ) m` on a finite-dimensional
inner product space `H` satisfies `IsDiagNonnegSpecMatrix`. -/
theorem isDiagNonnegSpecMatrix_hadamardPow_innerSL {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H] (τ : Fin n → H) (m : ℕ) :
    IsDiagNonnegSpecMatrix (hadamardPow (banachGramMatrix (fun j ↦ innerSL 𝕜 (τ j)) τ) m) := by
  let w : Fin n → EuclideanSpace 𝕜 (Sym (Fin (Module.finrank 𝕜 H)) m) :=
    fun j ↦ symPowEuclideanEquiv 𝕜 H m (symTensorPow (τ j) m)
  have heq : hadamardPow (banachGramMatrix (fun j ↦ innerSL 𝕜 (τ j)) τ) m =
      banachGramMatrix (fun j ↦ innerSL 𝕜 (w j)) w := by
    ext j k
    rw [hadamardPow_banachGramMatrix_eq_symPow, Matrix.of_apply, banachGramMatrix_apply,
      innerSL_apply_apply]
    exact (inner_symPowEuclideanEquiv_symTensorPow (𝕜 := 𝕜) m (τ j) (symTensorPow (τ k) m)).symm
  rw [heq]
  exact isDiagNonnegSpecMatrix_banachGramMatrix_innerSL w

/-- The rank of `hadamardPow M m` on `Fin n × Fin n` is bounded above by `n`. -/
theorem hadamardPow_rank_le (M : Matrix (Fin n) (Fin n) 𝕜) (m : ℕ) :
    (hadamardPow M m).rank ≤ n := Matrix.rank_le_height _

section HadamardBounds
variable {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X} {m : ℕ}

/-- Rank-refined Hadamard-power Gram Welch sum bound on any Banach space `X`. -/
theorem hadamardGram_sum_bound (hM : IsDiagNonnegSpecMatrix (hadamardPow (banachGramMatrix f τ) m))
    (hrank : 0 < (hadamardPow (banachGramMatrix f τ) m).rank) :
    (∑ j : Fin n, RCLike.re (f j (τ j) ^ m)) ^ 2 /
        ((hadamardPow (banachGramMatrix f τ) m).rank : ℝ) ≤
      ∑ j : Fin n, ∑ k : Fin n, RCLike.re (f j (τ k) ^ m * f k (τ j) ^ m) := by
  simpa using matrix_rank_sum_bound hM hrank

/-- Rank-refined unnormalized Hadamard-power Gram off-diagonal product bound. -/
theorem hadamardGram_offDiag_prod_bound (hn : 1 < n)
    (hM : IsDiagNonnegSpecMatrix (hadamardPow (banachGramMatrix f τ) m))
    (hrank : 0 < (hadamardPow (banachGramMatrix f τ) m).rank) :
    (((∑ j : Fin n, RCLike.re (f j (τ j) ^ m)) ^ 2 /
        ((hadamardPow (banachGramMatrix f τ) m).rank : ℝ)) - ∑ j : Fin n, ‖f j (τ j)‖ ^ (2 * m)) /
        ((n : ℝ) ^ 2 - (n : ℝ)) ≤ discreteOffDiagMax hn (fun j k ↦ ‖f j (τ k) * f k (τ j)‖ ^ m) :=
  pow_offDiag_prod_bound hn (fun j k ↦ f j (τ k)) m (hadamardGram_sum_bound hM hrank)

/-- Rank-refined unnormalized Hadamard-power Gram off-diagonal magnitude bound. -/
theorem hadamardGram_offDiag_bound (hn : 1 < n)
    (hM : IsDiagNonnegSpecMatrix (hadamardPow (banachGramMatrix f τ) m))
    (hrank : 0 < (hadamardPow (banachGramMatrix f τ) m).rank) :
    Real.sqrt ((((∑ j : Fin n, RCLike.re (f j (τ j) ^ m)) ^ 2 /
        ((hadamardPow (banachGramMatrix f τ) m).rank : ℝ)) - ∑ j : Fin n, ‖f j (τ j)‖ ^ (2 * m)) /
        ((n : ℝ) ^ 2 - (n : ℝ))) ≤ discreteOffDiagMax hn (fun j k ↦ ‖f j (τ k)‖ ^ m) :=
  pow_offDiag_bound hn (fun j k ↦ f j (τ k)) m (hadamardGram_sum_bound hM hrank)

/-- Rank-refined normalized Hadamard-power Gram off-diagonal product bound when `f_j(τ_j) = 1`. -/
theorem hadamardGram_normalized_prod_bound (hn : 1 < n)
    (hM : IsDiagNonnegSpecMatrix (hadamardPow (banachGramMatrix f τ) m))
    (hrank : 0 < (hadamardPow (banachGramMatrix f τ) m).rank) (hnorm : ∀ j : Fin n, f j (τ j) = 1) :
    ((n : ℝ) - (hadamardPow (banachGramMatrix f τ) m).rank) /
        (((hadamardPow (banachGramMatrix f τ) m).rank : ℝ) * ((n : ℝ) - 1)) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖f j (τ k) * f k (τ j)‖ ^ m) :=
  pow_normalized_prod_bound hn (fun j k ↦ f j (τ k)) m (Nat.cast_pos.mpr hrank)
    (hadamardGram_sum_bound hM hrank) hnorm

/-- Rank-refined normalized Hadamard-power Gram Welch bound when `f_j(τ_j) = 1`. -/
theorem hadamardGram_normalized_bound (hn : 1 < n)
    (hM : IsDiagNonnegSpecMatrix (hadamardPow (banachGramMatrix f τ) m))
    (hrank : 0 < (hadamardPow (banachGramMatrix f τ) m).rank) (hnorm : ∀ j : Fin n, f j (τ j) = 1) :
    Real.sqrt (((n : ℝ) - (hadamardPow (banachGramMatrix f τ) m).rank) /
        (((hadamardPow (banachGramMatrix f τ) m).rank : ℝ) * ((n : ℝ) - 1))) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖f j (τ k)‖ ^ m) :=
  pow_normalized_bound hn (fun j k ↦ f j (τ k)) m (Nat.cast_pos.mpr hrank)
    (Nat.cast_le.mpr (hadamardPow_rank_le _ m)) (hadamardGram_sum_bound hM hrank) hnorm

end HadamardBounds
end HadamardGramWelch
end Papers.arxiv_2201_00980
