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

public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.CStarAlgebra.Module.Defs
public import PaperLib.Analysis.HilbertCStarModule.L2
public import Papers.arxiv_2201_00980.ContinuousWelch
public import Papers.arxiv_2201_00980.DiscreteWelch

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Modular and Continuous Modular Welch Bounds in Hilbert C*-Modules

Section 1 Theorems 1.4, 1.5, and 1.6 ("Modular Welch bounds" and "Continuous modular Welch bounds")
of K. Mahesh Krishna, *Discrete and Continuous Welch Bounds for Banach Spaces with Applications*
(`arXiv:2201.00980`), proved under standard Lean axioms via Gelfand duality and character-space
reduction to Euclidean Welch bounds.

## Main declarations

- `IsCStarOrthonormalBasis`, `isCStarOrthonormalBasis_l2_single`,
  `IsContinuousModularBesselFamily`, `isContinuousModularBesselFamily_l2_count`.
- Theorem 1.5: `modularWelch_higher_order_sum_bound`, `modularWelch_higher_sum_bound`,
  `modularWelch_first_order_sum_bound`, `modularWelch_first_sum_bound`,
  `modularWelch_higher_offDiag_bound`, `modularWelch_first_offDiag_bound`,
  `wstarModularWelch_bounds`.
- Theorem 1.4: `standardModularWelch_higher_order_sum_bound`,
  `standardModularWelch_higher_sum_bound`, `standardModularWelch_first_order_sum_bound`,
  `standardModularWelch_first_sum_bound`, `standardModularWelch_higher_offDiag_bound`,
  `standardModularWelch_first_offDiag_bound`, `standardModularWelch_bounds`.
- Theorem 1.6: `continuousModularWelch_higher_integral_bound`,
  `continuousModularWelch_first_integral_bound`, `continuousModularWelch_higher_offDiag_bound`,
  `continuousModularWelch_first_offDiag_bound`, `wstarContinuousModularWelch_bounds`.

## Source correspondence

- `WELCH.tex` Section 1, Theorems 1.4, 1.5, and 1.6 (lines 163–225).
-/

public section

open MeasureTheory WeakDual
open scoped InnerProductSpace BigOperators ENNReal ComplexOrder

namespace Papers.arxiv_2201_00980

/-! ### Orthonormal bases and continuous modular Bessel families in Hilbert C*-modules -/

section ModularDefs

/-- A finite `A`-orthonormal basis `e : Fin d → E` for a rank-`d` Hilbert `A`-module `E`. -/
def IsCStarOrthonormalBasis (A : Type*) {E : Type*} [CommCStarAlgebra A] [PartialOrder A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
    {d : ℕ} (e : Fin d → E) : Prop :=
  (∀ i j : Fin d, ⟪e i, e j⟫_A = if i = j then 1 else 0) ∧
    (∀ x : E, x = ∑ i : Fin d, ⟪e i, x⟫_A • e i)

theorem isCStarOrthonormalBasis_def (A : Type*) {E : Type*} [CommCStarAlgebra A] [PartialOrder A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
    {d : ℕ} (e : Fin d → E) :
    IsCStarOrthonormalBasis A e =
      ((∀ i j : Fin d, ⟪e i, e j⟫_A = if i = j then 1 else 0) ∧
        (∀ x : E, x = ∑ i : Fin d, ⟪e i, x⟫_A • e i)) := by rfl

@[simp, grind =]
theorem isCStarOrthonormalBasis_iff {A E : Type*} [CommCStarAlgebra A] [PartialOrder A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
    {d : ℕ} {e : Fin d → E} :
    IsCStarOrthonormalBasis A e ↔
      (∀ i j : Fin d, ⟪e i, e j⟫_A = if i = j then 1 else 0) ∧
        (∀ x : E, x = ∑ i : Fin d, ⟪e i, x⟫_A • e i) := by rfl

private lemma l2_finset_sum_apply {I A : Type*} [CommCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {ι : Type*} (s : Finset ι) (f : ι → CStarModule.L2 I A A) (j : I) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, (f i) j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [CStarModule.L2.zero_apply]
  | insert a t ha ih => simp only [Finset.sum_insert ha, CStarModule.L2.add_apply, ih]

/-- The canonical `A`-orthonormal basis `i ↦ single i 1` of `CStarModule.L2 (Fin d) A A`. -/
theorem isCStarOrthonormalBasis_l2_single (A : Type*) [CommCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (d : ℕ) :
    IsCStarOrthonormalBasis A (fun i : Fin d ↦ CStarModule.L2.single (A := A) i (1 : A)) := by
  refine ⟨fun i j ↦ ?_, fun x ↦ ?_⟩
  · rw [CStarModule.L2.inner_single_right]
    by_cases hij : i = j
    · subst hij; simp [CStarModule.L2.single_apply_self, WithCStarModule.inner_def]
    · simp [hij, CStarModule.L2.single_apply_of_ne (Ne.symm hij)]
  · ext j; rw [l2_finset_sum_apply]
    have hterm : ∀ i : Fin d,
        (⟪CStarModule.L2.single (A := A) i (1 : A), x⟫_A •
          CStarModule.L2.single (A := A) i (1 : A)) j = if i = j then x j else 0 := fun i ↦ by
      rw [CStarModule.L2.smul_op_apply, CStarModule.L2.inner_single_left, WithCStarModule.inner_def,
        star_one, mul_one]
      by_cases hij : i = j
      · subst hij; simp [CStarModule.L2.single_apply_self]
      · simp [hij, CStarModule.L2.single_apply_of_ne (Ne.symm hij)]
    simp_rw [hterm]; simp

/-- Continuous modular Bessel family `τ : G → E` on a measurable space `(G, μ)` for a Hilbert
`A`-module `E`. -/
def IsContinuousModularBesselFamily (A : Type*) {E G : Type*} [CommCStarAlgebra A]
    [PartialOrder A] [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E]
    [CStarModule A E] [MeasurableSpace G] (μ : Measure G) (τ : G → E) : Prop :=
  (∀ x y : E, Integrable (fun g ↦ ⟪τ g, x⟫_A * ⟪y, τ g⟫_A) μ) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : E, ∫ g, ⟪τ g, x⟫_A * ⟪x, τ g⟫_A ∂μ ≤ (B : ℂ) • ⟪x, x⟫_A

theorem isContinuousModularBesselFamily_def (A : Type*) {E G : Type*} [CommCStarAlgebra A]
    [PartialOrder A] [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E]
    [CStarModule A E] [MeasurableSpace G] (μ : Measure G) (τ : G → E) :
    IsContinuousModularBesselFamily A μ τ =
      ((∀ x y : E, Integrable (fun g ↦ ⟪τ g, x⟫_A * ⟪y, τ g⟫_A) μ) ∧
        ∃ B : ℝ, 0 ≤ B ∧ ∀ x : E, ∫ g, ⟪τ g, x⟫_A * ⟪x, τ g⟫_A ∂μ ≤ (B : ℂ) • ⟪x, x⟫_A) := by
  rfl

@[simp, grind =]
theorem isContinuousModularBesselFamily_iff {A E G : Type*} [CommCStarAlgebra A]
    [PartialOrder A] [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E]
    [CStarModule A E] [MeasurableSpace G] {μ : Measure G} {τ : G → E} :
    IsContinuousModularBesselFamily A μ τ ↔
      (∀ x y : E, Integrable (fun g ↦ ⟪τ g, x⟫_A * ⟪y, τ g⟫_A) μ) ∧
        ∃ B : ℝ, 0 ≤ B ∧ ∀ x : E, ∫ g, ⟪τ g, x⟫_A * ⟪x, τ g⟫_A ∂μ ≤ (B : ℂ) • ⟪x, x⟫_A := by
  rfl

/-- The canonical orthonormal basis `i ↦ single i 1` on `(Fin d, Measure.count)` forms a Parseval
continuous modular Bessel family for `CStarModule.L2 (Fin d) A A` (`B = 1`). -/
theorem isContinuousModularBesselFamily_l2_count (A : Type*) [CommCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (d : ℕ) :
    IsContinuousModularBesselFamily A (Measure.count : Measure (Fin d))
      (fun i : Fin d ↦ CStarModule.L2.single (A := A) i (1 : A)) := by
  let e : Fin d → CStarModule.L2 (Fin d) A A := fun i ↦ CStarModule.L2.single (A := A) i (1 : A)
  have he : IsCStarOrthonormalBasis A e := isCStarOrthonormalBasis_l2_single A d
  refine ⟨fun _ _ ↦ Integrable.of_finite, 1, zero_le_one, fun x ↦ ?_⟩
  rw [integral_fintype Integrable.of_finite]
  simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
    Complex.ofReal_one]
  have hparseval : ⟪x, x⟫_A = ∑ g : Fin d, ⟪e g, x⟫_A * ⟪x, e g⟫_A := by
    conv_lhs => rw [he.2 x]
    simp only [CStarModule.inner_sum_right, CStarModule.inner_op_smul_right]
    rw [← he.2 x]
  rw [hparseval]

end ModularDefs

/-! ### Private Gelfand-duality and character-space coordinate helpers -/

section PrivateHelpers

private lemma choose_add_sub_one_pos {d : ℕ} (hd : 0 < d) (m : ℕ) :
    0 < Nat.choose (d + m - 1) m := Nat.choose_pos (by omega)

private lemma norm_one_le_cstar {A : Type*} [CStarAlgebra A] : ‖(1 : A)‖ ≤ 1 := by
  have hsq : ‖(1 : A)‖ = ‖(1 : A)‖ * ‖(1 : A)‖ := by
    simpa [star_one, mul_one] using CStarRing.norm_star_mul_self (x := (1 : A))
  nlinarith [norm_nonneg (1 : A)]

private lemma norm_one_cstar {A : Type*} [CStarAlgebra A] [Nontrivial A] : ‖(1 : A)‖ = 1 := by
  have hsq : ‖(1 : A)‖ = ‖(1 : A)‖ * ‖(1 : A)‖ := by
    have h := CStarRing.norm_star_mul_self (x := (1 : A))
    simp only [star_one, mul_one] at h; exact h
  have hpos : 0 < ‖(1 : A)‖ := norm_pos_iff.mpr one_ne_zero
  nlinarith

private lemma norm_pow_cstar_le {A : Type*} [CStarAlgebra A] (x : A) (m : ℕ) :
    ‖x ^ m‖ ≤ ‖x‖ ^ m := by
  induction m with
  | zero => simpa using norm_one_le_cstar
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg x))

private lemma isSelfAdjoint_of_forall_characterSpace_im_eq_zero {A : Type*} [CommCStarAlgebra A]
    {x : A} (him : ∀ χ : characterSpace ℂ A, (χ x).im = 0) : IsSelfAdjoint x := by
  apply (gelfandStarTransform A).injective; ext χ
  change χ (star x) = χ x
  rw [map_star, RCLike.star_def, Complex.ext_iff, Complex.conj_re, Complex.conj_im]
  exact ⟨rfl, neg_eq_self.mpr (him χ)⟩

private lemma nonneg_of_forall_characterSpace {A : Type*} [CommCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {x : A} (hχ : ∀ χ : characterSpace ℂ A, (0 : ℂ) ≤ χ x) : 0 ≤ x := by
  have hsa : IsSelfAdjoint x :=
    isSelfAdjoint_of_forall_characterSpace_im_eq_zero fun χ ↦ ((Complex.le_def.mp (hχ χ)).2).symm
  rw [StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℂ) x]
  rintro z hz; obtain ⟨χ, rfl⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp hz; exact hχ χ

private lemma le_of_forall_characterSpace {A : Type*} [CommCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a b : A} (hχ : ∀ χ : characterSpace ℂ A, χ a ≤ χ b) : a ≤ b := by
  rw [← sub_nonneg]; refine nonneg_of_forall_characterSpace fun χ ↦ ?_
  rw [map_sub]; exact sub_nonneg.mpr (hχ χ)

private noncomputable def charCoord {A E : Type*} [CommCStarAlgebra A] [PartialOrder A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
    {d : ℕ} (e : Fin d → E) (χ : characterSpace ℂ A) (x : E) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ χ ⟪e i, x⟫_A

private lemma inner_charCoord {A E : Type*} [CommCStarAlgebra A] [PartialOrder A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
    {d : ℕ} {e : Fin d → E} (he : IsCStarOrthonormalBasis A e) (χ : characterSpace ℂ A)
    (x y : E) : ⟪charCoord e χ x, charCoord e χ y⟫_ℂ = χ ⟪x, y⟫_A := by
  have hexp : ⟪x, y⟫_A = ∑ i : Fin d, ⟪e i, y⟫_A * star ⟪e i, x⟫_A := by
    conv_lhs => rw [he.2 x, he.2 y]
    simp only [CStarModule.inner_sum_left, CStarModule.inner_sum_right,
      CStarModule.inner_op_smul_left, CStarModule.inner_op_smul_right, he.1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hexp, map_sum, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [charCoord, RCLike.inner_apply, map_mul, map_star, RCLike.star_def]

private lemma norm_charCoord_eq_one {A E : Type*} [CommCStarAlgebra A] [PartialOrder A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
    {d : ℕ} {e : Fin d → E} (he : IsCStarOrthonormalBasis A e) (χ : characterSpace ℂ A)
    {x : E} (hx : ⟪x, x⟫_A = 1) : ‖charCoord e χ x‖ = 1 := by
  have h1 : (‖charCoord e χ x‖ : ℂ) ^ 2 = 1 := by
    have hs := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (charCoord e χ x)
    rw [inner_charCoord he χ x x, hx, map_one] at hs; exact hs.symm
  have hsq : ‖charCoord e χ x‖ ^ 2 = 1 := by exact_mod_cast h1
  nlinarith [norm_nonneg (charCoord e χ x)]

private lemma charCoord_surjective {A E : Type*} [CommCStarAlgebra A] [PartialOrder A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
    {d : ℕ} {e : Fin d → E} (he : IsCStarOrthonormalBasis A e) (χ : characterSpace ℂ A)
    (u : EuclideanSpace ℂ (Fin d)) : charCoord e χ (∑ j : Fin d, (u j : ℂ) • e j) = u := by
  ext i
  simp only [charCoord, CStarModule.inner_sum_right, CStarModule.inner_smul_right_complex, he.1]
  rw [Finset.sum_eq_single i]
  · simp [smul_eq_mul]
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma inner_self_eq_one_norm {A E : Type*} [CommCStarAlgebra A] [PartialOrder A]
    [Nontrivial A] [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E]
    [CStarModule A E] {x : E} (hx : ⟪x, x⟫_A = 1) : ‖x‖ = 1 := by
  have hsq : ‖x‖ ^ 2 = 1 := by rw [CStarModule.norm_sq_eq (A := A), hx, norm_one_cstar]
  nlinarith [norm_nonneg x]

private lemma norm_inner_le_one_of_inner_self_eq_one {A E : Type*} [CommCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [Nontrivial A] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul A E] [CStarModule A E] {x y : E} (hx : ⟪x, x⟫_A = 1) (hy : ⟪y, y⟫_A = 1) :
    ‖⟪x, y⟫_A‖ ≤ 1 := by
  calc ‖⟪x, y⟫_A‖ ≤ ‖x‖ * ‖y‖ := CStarModule.norm_inner_le (x := x) (y := y)
    _ = 1 := by rw [inner_self_eq_one_norm hx, inner_self_eq_one_norm hy, mul_one]

private lemma norm_pow_inner_mul_swap_le {A E : Type*} [CommCStarAlgebra A] [PartialOrder A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
    (x y : E) (m : ℕ) : ‖⟪x, y⟫_A ^ m * ⟪y, x⟫_A ^ m‖ ≤ ‖⟪x, y⟫_A‖ ^ (2 * m) := by
  calc ‖⟪x, y⟫_A ^ m * ⟪y, x⟫_A ^ m‖ ≤ ‖⟪x, y⟫_A ^ m‖ * ‖⟪y, x⟫_A ^ m‖ := norm_mul_le _ _
    _ ≤ ‖⟪x, y⟫_A‖ ^ m * ‖⟪y, x⟫_A‖ ^ m :=
        mul_le_mul (norm_pow_cstar_le _ m) (norm_pow_cstar_le _ m) (norm_nonneg _)
          (pow_nonneg (norm_nonneg _) m)
    _ = ‖⟪x, y⟫_A‖ ^ (2 * m) := by
        rw [← CStarModule.star_inner x y, norm_star, ← pow_add, two_mul]

private lemma norm_sum_inner_pow_mul_swap_le {A E : Type*} [CommCStarAlgebra A] [PartialOrder A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
    {n : ℕ} (τ : Fin n → E) (m : ℕ) :
    ‖∑ j : Fin n, ∑ k : Fin n, ⟪τ j, τ k⟫_A ^ m * ⟪τ k, τ j⟫_A ^ m‖ ≤
      ∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_A‖ ^ (2 * m) :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_pow_inner_mul_swap_le _ _ m))

private lemma sum_univ_eq_diag_add_offDiag_mod {α : Type*} [AddCommMonoid α] {n : ℕ}
    (F : Fin n → Fin n → α) : ∑ j : Fin n, ∑ k : Fin n, F j k =
      (∑ j : Fin n, F j j) + ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, F p.1 p.2 := by
  rw [← Finset.sum_product', ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag Finset.univ), Finset.sum_diag]

private lemma card_offDiag_univ_fin_mod {n : ℕ} :
    ((Finset.univ : Finset (Fin n)).offDiag.card : ℝ) = (n : ℝ) ^ 2 - (n : ℝ) := by
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub (Nat.le_mul_self n), Nat.cast_mul, sq]

private lemma offDiag_from_sum_bound {n : ℕ} (hn : 1 < n) {D : ℝ} (hD : 0 < D)
    {g : Fin n → Fin n → ℝ} (hdiag : ∀ j : Fin n, g j j = 1)
    (hsum : (n : ℝ) ^ 2 / D ≤ ∑ j : Fin n, ∑ k : Fin n, g j k) :
    1 / ((n : ℝ) - 1) * ((n : ℝ) / D - 1) ≤ discreteOffDiagMax hn g := by
  have hn1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr hn1
  have hdenom_pos : (0 : ℝ) < (n : ℝ) ^ 2 - (n : ℝ) := by nlinarith
  have hoff_le : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, g p.1 p.2 ≤
      ((n : ℝ) ^ 2 - (n : ℝ)) * discreteOffDiagMax hn g := by
    refine (Finset.sum_le_sum fun p hp ↦
      le_discreteOffDiagMax hn g (Finset.mem_offDiag.mp hp).2.2).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, card_offDiag_univ_fin_mod]
  rw [sum_univ_eq_diag_add_offDiag_mod] at hsum
  simp only [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hsum
  have hstep : ((n : ℝ) ^ 2 / D - (n : ℝ)) / ((n : ℝ) ^ 2 - (n : ℝ)) ≤ discreteOffDiagMax hn g := by
    rw [div_le_iff₀ hdenom_pos]; linarith
  have hD_ne : D ≠ 0 := hD.ne'; have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn1_pos.ne'
  have hnsq_ne : (n : ℝ) ^ 2 - (n : ℝ) ≠ 0 := hdenom_pos.ne'
  have hquot : 1 / ((n : ℝ) - 1) * ((n : ℝ) / D - 1) =
      ((n : ℝ) ^ 2 / D - (n : ℝ)) / ((n : ℝ) ^ 2 - (n : ℝ)) := by field_simp
  rwa [hquot]

end PrivateHelpers

/-! ### Theorem 1.5: Modular Welch bounds for rank-`d` Hilbert C*-modules and W*-algebras -/

section RankDModularWelch

variable {A E : Type*} [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- **Theorem 1.5 (C*-order higher-order sum bound)**: for `n` unit inner-product vectors in a
rank-`d` Hilbert `A`-module (`0 < d`), `(n^2 / choose(d + m - 1, m)) • 1_A` is bounded above in
the C*-algebra order by `∑ j, ∑ k, ⟪τ j, τ k⟫_A ^ m * ⟪τ k, τ j⟫_A ^ m`. -/
theorem modularWelch_higher_order_sum_bound {d n : ℕ} (hd : 0 < d) {e : Fin d → E}
    (he : IsCStarOrthonormalBasis A e) {τ : Fin n → E} (hunit : ∀ j : Fin n, ⟪τ j, τ j⟫_A = 1)
    (m : ℕ) :
    ((n : ℝ) ^ 2 / (Nat.choose (d + m - 1) m : ℝ) : ℂ) • (1 : A) ≤
      ∑ j : Fin n, ∑ k : Fin n, ⟪τ j, τ k⟫_A ^ m * ⟪τ k, τ j⟫_A ^ m := by
  set r : ℝ := (n : ℝ) ^ 2 / (Nat.choose (d + m - 1) m : ℝ)
  have hrc : ((n : ℝ) ^ 2 / (Nat.choose (d + m - 1) m : ℝ) : ℂ) = (r : ℂ) := by
    simp only [r, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [hrc]
  refine le_of_forall_characterSpace fun χ ↦ ?_
  rw [map_smul, map_one, smul_eq_mul, mul_one, map_sum]
  simp_rw [map_sum, map_mul, map_pow]
  have hterm : ∀ j k : Fin n,
      χ ⟪τ j, τ k⟫_A ^ m * χ ⟪τ k, τ j⟫_A ^ m =
        ((‖⟪charCoord e χ (τ j), charCoord e χ (τ k)⟫_ℂ‖ ^ (2 * m) : ℝ) : ℂ) := by
    intro j k
    rw [← inner_charCoord he χ (τ j) (τ k), ← inner_charCoord he χ (τ k) (τ j),
      ← mul_pow, ← inner_conj_symm (charCoord e χ (τ k)) (charCoord e χ (τ j)),
      RCLike.mul_conj, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow, ← pow_mul]
    rfl
  simp_rw [hterm, ← Complex.ofReal_sum, Complex.real_le_real]
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) = d := by simp
  have hd' : 0 < Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) := by rwa [hfin]
  have h := hilbertWelch_higher_sum_bound hd'
    (fun j ↦ norm_charCoord_eq_one he χ (hunit j)) m
  simpa only [r, hfin] using h

/-- **Theorem 1.5 (Higher-order norm sum bounds)**: for `n` unit inner-product vectors in a
rank-`d` Hilbert `A`-module (`0 < d`) over a nontrivial unital commutative C*-algebra `A`,
`n^2 / choose(d + m - 1, m) ≤ ‖∑ j, ∑ k, ⟪τ j, τ k⟫_A ^ m * ⟪τ k, τ j⟫_A ^ m‖` and
`‖∑ j, ∑ k, ⟪τ j, τ k⟫_A ^ m * ⟪τ k, τ j⟫_A ^ m‖ ≤ ∑ j, ∑ k, ‖⟪τ j, τ k⟫_A‖ ^ (2 * m)`. -/
theorem modularWelch_higher_sum_bound [Nontrivial A] {d n : ℕ} (hd : 0 < d) {e : Fin d → E}
    (he : IsCStarOrthonormalBasis A e) {τ : Fin n → E} (hunit : ∀ j : Fin n, ⟪τ j, τ j⟫_A = 1)
    (m : ℕ) :
    ((n : ℝ) ^ 2 / (Nat.choose (d + m - 1) m : ℝ) ≤
        ‖∑ j : Fin n, ∑ k : Fin n, ⟪τ j, τ k⟫_A ^ m * ⟪τ k, τ j⟫_A ^ m‖) ∧
      (‖∑ j : Fin n, ∑ k : Fin n, ⟪τ j, τ k⟫_A ^ m * ⟪τ k, τ j⟫_A ^ m‖ ≤
        ∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_A‖ ^ (2 * m)) := by
  set r : ℝ := (n : ℝ) ^ 2 / (Nat.choose (d + m - 1) m : ℝ)
  have hrc : ((n : ℝ) ^ 2 / (Nat.choose (d + m - 1) m : ℝ) : ℂ) = (r : ℂ) := by
    simp only [r, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  have hord : (r : ℂ) • (1 : A) ≤
      ∑ j : Fin n, ∑ k : Fin n, ⟪τ j, τ k⟫_A ^ m * ⟪τ k, τ j⟫_A ^ m :=
    hrc ▸ modularWelch_higher_order_sum_bound hd he hunit m
  have hc_nonneg : 0 ≤ r := by positivity
  have h0 : (0 : A) ≤ (r : ℂ) • (1 : A) := by
    refine nonneg_of_forall_characterSpace fun χ ↦ ?_
    rw [map_smul, map_one, smul_eq_mul, mul_one, Complex.zero_le_real]
    exact hc_nonneg
  have hnorm_lhs : ‖(r : ℂ) • (1 : A)‖ = r := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_nonneg, norm_one_cstar, mul_one]
  exact ⟨hnorm_lhs ▸ CStarAlgebra.norm_le_norm_of_le_of_nonneg hord h0,
    norm_sum_inner_pow_mul_swap_le τ m⟩

/-- **Theorem 1.5 (C*-order first-order sum bound, `m = 1`)**. -/
theorem modularWelch_first_order_sum_bound {d n : ℕ} (hd : 0 < d) {e : Fin d → E}
    (he : IsCStarOrthonormalBasis A e) {τ : Fin n → E} (hunit : ∀ j : Fin n, ⟪τ j, τ j⟫_A = 1) :
    ((n : ℝ) ^ 2 / (d : ℝ) : ℂ) • (1 : A) ≤
      ∑ j : Fin n, ∑ k : Fin n, ⟪τ j, τ k⟫_A * ⟪τ k, τ j⟫_A := by
  simpa [Nat.add_sub_cancel, Nat.choose_one_right] using
    modularWelch_higher_order_sum_bound hd he hunit 1

/-- **Theorem 1.5 (First-order norm sum bounds, `m = 1`)**. -/
theorem modularWelch_first_sum_bound [Nontrivial A] {d n : ℕ} (hd : 0 < d) {e : Fin d → E}
    (he : IsCStarOrthonormalBasis A e) {τ : Fin n → E} (hunit : ∀ j : Fin n, ⟪τ j, τ j⟫_A = 1) :
    ((n : ℝ) ^ 2 / (d : ℝ) ≤ ‖∑ j : Fin n, ∑ k : Fin n, ⟪τ j, τ k⟫_A * ⟪τ k, τ j⟫_A‖) ∧
      (‖∑ j : Fin n, ∑ k : Fin n, ⟪τ j, τ k⟫_A * ⟪τ k, τ j⟫_A‖ ≤
        ∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_A‖ ^ 2) := by
  simpa [Nat.add_sub_cancel, Nat.choose_one_right] using
    modularWelch_higher_sum_bound hd he hunit 1

/-- **Theorem 1.5 (Higher-order modular Welch bound)**: for `1 < n` unit inner-product vectors
in a rank-`d` Hilbert `A`-module (`0 < d`),
`(1 / (n - 1)) * (n / choose(d + m - 1, m) - 1) ≤ max_{j ≠ k} ‖⟪τ j, τ k⟫_A‖ ^ (2 * m)`. -/
theorem modularWelch_higher_offDiag_bound [Nontrivial A] {d n : ℕ} (hd : 0 < d) (hn : 1 < n)
    {e : Fin d → E} (he : IsCStarOrthonormalBasis A e) {τ : Fin n → E}
    (hunit : ∀ j : Fin n, ⟪τ j, τ j⟫_A = 1) (m : ℕ) :
    1 / ((n : ℝ) - 1) * ((n : ℝ) / (Nat.choose (d + m - 1) m : ℝ) - 1) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖⟪τ j, τ k⟫_A‖ ^ (2 * m)) := by
  obtain ⟨h1, h2⟩ := modularWelch_higher_sum_bound hd he hunit m
  exact offDiag_from_sum_bound hn (Nat.cast_pos.mpr (choose_add_sub_one_pos hd m))
    (fun j ↦ by simp [hunit j]) (h1.trans h2)

/-- **Theorem 1.5 (First-order modular Welch bound)**: for `1 < n` unit inner-product vectors
in a rank-`d` Hilbert `A`-module (`0 < d`),
`(n - d) / (d * (n - 1)) ≤ max_{j ≠ k} ‖⟪τ j, τ k⟫_A‖ ^ 2`. -/
theorem modularWelch_first_offDiag_bound [Nontrivial A] {d n : ℕ} (hd : 0 < d) (hn : 1 < n)
    {e : Fin d → E} (he : IsCStarOrthonormalBasis A e) {τ : Fin n → E}
    (hunit : ∀ j : Fin n, ⟪τ j, τ j⟫_A = 1) :
    ((n : ℝ) - d) / ((d : ℝ) * ((n : ℝ) - 1)) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖⟪τ j, τ k⟫_A‖ ^ 2) := by
  have h := modularWelch_higher_offDiag_bound hd hn he hunit 1
  rw [Nat.add_sub_cancel, Nat.choose_one_right, show 2 * 1 = 2 from rfl] at h
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.one_lt_cast.mpr hn).ne'
  have hlhs : 1 / ((n : ℝ) - 1) * ((n : ℝ) / (d : ℝ) - 1) =
      ((n : ℝ) - d) / ((d : ℝ) * ((n : ℝ) - 1)) := by
    field_simp
  rwa [hlhs] at h

/-- **Theorem 1.5 (Bundled discrete modular Welch bounds)**: complete discrete modular Welch
bounds for unit inner-product vectors in a rank-`d` Hilbert C*-module over a nontrivial commutative
C*-algebra (`0 < d ≤ n`, `1 < n`, including every nontrivial commutative W*-algebra). -/
theorem wstarModularWelch_bounds [Nontrivial A] {d n : ℕ} (hd : 0 < d)
    (_hdn : d ≤ n) (hn : 1 < n) {e : Fin d → E} (he : IsCStarOrthonormalBasis A e) {τ : Fin n → E}
    (hunit : ∀ j : Fin n, ⟪τ j, τ j⟫_A = 1) :
    (∀ m : ℕ,
      (((n : ℝ) ^ 2 / (Nat.choose (d + m - 1) m : ℝ) : ℂ) • (1 : A) ≤
          ∑ j : Fin n, ∑ k : Fin n, ⟪τ j, τ k⟫_A ^ m * ⟪τ k, τ j⟫_A ^ m) ∧
        ((n : ℝ) ^ 2 / (Nat.choose (d + m - 1) m : ℝ) ≤
          ‖∑ j : Fin n, ∑ k : Fin n, ⟪τ j, τ k⟫_A ^ m * ⟪τ k, τ j⟫_A ^ m‖) ∧
        (‖∑ j : Fin n, ∑ k : Fin n, ⟪τ j, τ k⟫_A ^ m * ⟪τ k, τ j⟫_A ^ m‖ ≤
          ∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_A‖ ^ (2 * m))) ∧
    ((((n : ℝ) ^ 2 / (d : ℝ) : ℂ) • (1 : A) ≤
        ∑ j : Fin n, ∑ k : Fin n, ⟪τ j, τ k⟫_A * ⟪τ k, τ j⟫_A) ∧
      ((n : ℝ) ^ 2 / (d : ℝ) ≤ ‖∑ j : Fin n, ∑ k : Fin n, ⟪τ j, τ k⟫_A * ⟪τ k, τ j⟫_A‖) ∧
      (‖∑ j : Fin n, ∑ k : Fin n, ⟪τ j, τ k⟫_A * ⟪τ k, τ j⟫_A‖ ≤
        ∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_A‖ ^ 2)) ∧
    (∀ m : ℕ, 1 / ((n : ℝ) - 1) * ((n : ℝ) / (Nat.choose (d + m - 1) m : ℝ) - 1) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖⟪τ j, τ k⟫_A‖ ^ (2 * m))) ∧
    (((n : ℝ) - d) / ((d : ℝ) * ((n : ℝ) - 1)) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖⟪τ j, τ k⟫_A‖ ^ 2)) :=
  ⟨fun m ↦ ⟨modularWelch_higher_order_sum_bound hd he hunit m,
      modularWelch_higher_sum_bound hd he hunit m⟩,
    ⟨modularWelch_first_order_sum_bound hd he hunit,
      modularWelch_first_sum_bound hd he hunit⟩,
    fun m ↦ modularWelch_higher_offDiag_bound hd hn he hunit m,
    modularWelch_first_offDiag_bound hd hn he hunit⟩

end RankDModularWelch

/-! ### Theorem 1.4: Modular Welch bounds in the standard Hilbert C*-module `A^d` -/

section StandardModularWelch

variable {A : Type*} [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Theorem 1.4 (C*-order higher-order sum bound on `A^d`)**. -/
theorem standardModularWelch_higher_order_sum_bound {d n : ℕ} (hd : 0 < d)
    {τ : Fin n → CStarModule.L2 (Fin d) A A} (hunit : ∀ j : Fin n, ⟪τ j, τ j⟫_A = 1) (m : ℕ) :
    ((n : ℝ) ^ 2 / (Nat.choose (d + m - 1) m : ℝ) : ℂ) • (1 : A) ≤
      ∑ j : Fin n, ∑ k : Fin n, ⟪τ j, τ k⟫_A ^ m * ⟪τ k, τ j⟫_A ^ m :=
  modularWelch_higher_order_sum_bound hd (isCStarOrthonormalBasis_l2_single A d) hunit m

/-- **Theorem 1.4 (Higher-order norm sum bounds on `A^d`)**. -/
theorem standardModularWelch_higher_sum_bound [Nontrivial A] {d n : ℕ} (hd : 0 < d)
    {τ : Fin n → CStarModule.L2 (Fin d) A A} (hunit : ∀ j : Fin n, ⟪τ j, τ j⟫_A = 1) (m : ℕ) :
    ((n : ℝ) ^ 2 / (Nat.choose (d + m - 1) m : ℝ) ≤
        ‖∑ j : Fin n, ∑ k : Fin n, ⟪τ j, τ k⟫_A ^ m * ⟪τ k, τ j⟫_A ^ m‖) ∧
      (‖∑ j : Fin n, ∑ k : Fin n, ⟪τ j, τ k⟫_A ^ m * ⟪τ k, τ j⟫_A ^ m‖ ≤
        ∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_A‖ ^ (2 * m)) :=
  modularWelch_higher_sum_bound hd (isCStarOrthonormalBasis_l2_single A d) hunit m

/-- **Theorem 1.4 (C*-order first-order sum bound on `A^d`, `m = 1`)**. -/
theorem standardModularWelch_first_order_sum_bound {d n : ℕ} (hd : 0 < d)
    {τ : Fin n → CStarModule.L2 (Fin d) A A} (hunit : ∀ j : Fin n, ⟪τ j, τ j⟫_A = 1) :
    ((n : ℝ) ^ 2 / (d : ℝ) : ℂ) • (1 : A) ≤
      ∑ j : Fin n, ∑ k : Fin n, ⟪τ j, τ k⟫_A * ⟪τ k, τ j⟫_A :=
  modularWelch_first_order_sum_bound hd (isCStarOrthonormalBasis_l2_single A d) hunit

/-- **Theorem 1.4 (First-order norm sum bounds on `A^d`, `m = 1`)**. -/
theorem standardModularWelch_first_sum_bound [Nontrivial A] {d n : ℕ} (hd : 0 < d)
    {τ : Fin n → CStarModule.L2 (Fin d) A A} (hunit : ∀ j : Fin n, ⟪τ j, τ j⟫_A = 1) :
    ((n : ℝ) ^ 2 / (d : ℝ) ≤ ‖∑ j : Fin n, ∑ k : Fin n, ⟪τ j, τ k⟫_A * ⟪τ k, τ j⟫_A‖) ∧
      (‖∑ j : Fin n, ∑ k : Fin n, ⟪τ j, τ k⟫_A * ⟪τ k, τ j⟫_A‖ ≤
        ∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_A‖ ^ 2) :=
  modularWelch_first_sum_bound hd (isCStarOrthonormalBasis_l2_single A d) hunit

/-- **Theorem 1.4 (Higher-order modular Welch bound on `A^d`)**. -/
theorem standardModularWelch_higher_offDiag_bound [Nontrivial A] {d n : ℕ} (hd : 0 < d) (hn : 1 < n)
    {τ : Fin n → CStarModule.L2 (Fin d) A A} (hunit : ∀ j : Fin n, ⟪τ j, τ j⟫_A = 1) (m : ℕ) :
    1 / ((n : ℝ) - 1) * ((n : ℝ) / (Nat.choose (d + m - 1) m : ℝ) - 1) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖⟪τ j, τ k⟫_A‖ ^ (2 * m)) :=
  modularWelch_higher_offDiag_bound hd hn (isCStarOrthonormalBasis_l2_single A d) hunit m

/-- **Theorem 1.4 (First-order modular Welch bound on `A^d`)**. -/
theorem standardModularWelch_first_offDiag_bound [Nontrivial A] {d n : ℕ} (hd : 0 < d) (hn : 1 < n)
    {τ : Fin n → CStarModule.L2 (Fin d) A A} (hunit : ∀ j : Fin n, ⟪τ j, τ j⟫_A = 1) :
    ((n : ℝ) - d) / ((d : ℝ) * ((n : ℝ) - 1)) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖⟪τ j, τ k⟫_A‖ ^ 2) :=
  modularWelch_first_offDiag_bound hd hn (isCStarOrthonormalBasis_l2_single A d) hunit

/-- **Theorem 1.4 (Complete modular Welch bounds on `CStarModule.L2 (Fin d) A A`)** (`0 < d ≤ n`,
`1 < n`). -/
theorem standardModularWelch_bounds [Nontrivial A] {d n : ℕ} (hd : 0 < d) (_hdn : d ≤ n)
    (hn : 1 < n) {τ : Fin n → CStarModule.L2 (Fin d) A A}
    (hunit : ∀ j : Fin n, ⟪τ j, τ j⟫_A = 1) :
    (∀ m : ℕ,
      (((n : ℝ) ^ 2 / (Nat.choose (d + m - 1) m : ℝ) : ℂ) • (1 : A) ≤
          ∑ j : Fin n, ∑ k : Fin n, ⟪τ j, τ k⟫_A ^ m * ⟪τ k, τ j⟫_A ^ m) ∧
        ((n : ℝ) ^ 2 / (Nat.choose (d + m - 1) m : ℝ) ≤
          ‖∑ j : Fin n, ∑ k : Fin n, ⟪τ j, τ k⟫_A ^ m * ⟪τ k, τ j⟫_A ^ m‖) ∧
        (‖∑ j : Fin n, ∑ k : Fin n, ⟪τ j, τ k⟫_A ^ m * ⟪τ k, τ j⟫_A ^ m‖ ≤
          ∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_A‖ ^ (2 * m))) ∧
    ((((n : ℝ) ^ 2 / (d : ℝ) : ℂ) • (1 : A) ≤
        ∑ j : Fin n, ∑ k : Fin n, ⟪τ j, τ k⟫_A * ⟪τ k, τ j⟫_A) ∧
      ((n : ℝ) ^ 2 / (d : ℝ) ≤ ‖∑ j : Fin n, ∑ k : Fin n, ⟪τ j, τ k⟫_A * ⟪τ k, τ j⟫_A‖) ∧
      (‖∑ j : Fin n, ∑ k : Fin n, ⟪τ j, τ k⟫_A * ⟪τ k, τ j⟫_A‖ ≤
        ∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_A‖ ^ 2)) ∧
    (∀ m : ℕ, 1 / ((n : ℝ) - 1) * ((n : ℝ) / (Nat.choose (d + m - 1) m : ℝ) - 1) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖⟪τ j, τ k⟫_A‖ ^ (2 * m))) ∧
    (((n : ℝ) - d) / ((d : ℝ) * ((n : ℝ) - 1)) ≤
      discreteOffDiagMax hn (fun j k ↦ ‖⟪τ j, τ k⟫_A‖ ^ 2)) :=
  ⟨fun m ↦ ⟨standardModularWelch_higher_order_sum_bound hd hunit m,
      standardModularWelch_higher_sum_bound hd hunit m⟩,
    ⟨standardModularWelch_first_order_sum_bound hd hunit,
      standardModularWelch_first_sum_bound hd hunit⟩,
    fun m ↦ standardModularWelch_higher_offDiag_bound hd hn hunit m,
    standardModularWelch_first_offDiag_bound hd hn hunit⟩

end StandardModularWelch

/-! ### Theorem 1.6: Continuous modular Welch bounds -/

section ContinuousModularWelch

variable {A E G : Type*} [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [MeasurableSpace G]

private lemma integrable_finset_sum_mod {ι Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] {μ : Measure Ω} (s : Finset ι) {g : ι → Ω → F}
    (hg : ∀ i ∈ s, Integrable (g i) μ) : Integrable (fun ω ↦ ∑ i ∈ s, g i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i t)).add (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma aestronglyMeasurable_finset_sum_mod {ι Ω F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup F] {μ : Measure Ω} (s : Finset ι) {g : ι → Ω → F}
    (hg : ∀ i ∈ s, AEStronglyMeasurable (g i) μ) :
    AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s, g i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aestronglyMeasurable_const
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i t)).add (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma modular_isFiniteMeasure_and_integrable [Nontrivial A] {d : ℕ} {e : Fin d → E}
    (he : IsCStarOrthonormalBasis A e) {μ_G : Measure G} {τ : G → E}
    (hB : IsContinuousModularBesselFamily A μ_G τ) (hnorm : ∀ g : G, ⟪τ g, τ g⟫_A = 1) (m : ℕ) :
    IsFiniteMeasure μ_G ∧
      Integrable (fun p : G × G ↦ ⟪τ p.1, τ p.2⟫_A ^ m * ⟪τ p.2, τ p.1⟫_A ^ m) (μ_G.prod μ_G) ∧
      Integrable (fun p : G × G ↦ ‖⟪τ p.1, τ p.2⟫_A‖ ^ (2 * m)) (μ_G.prod μ_G) := by
  have hdiag_expand : ∀ g : G, (1 : A) = ∑ i : Fin d, ⟪τ g, e i⟫_A * ⟪e i, τ g⟫_A := fun g ↦ by
    have h1 : ⟪τ g, τ g⟫_A = ⟪τ g, ∑ i : Fin d, ⟪e i, τ g⟫_A • e i⟫_A :=
      congrArg (⟪τ g, ·⟫_A) (he.2 (τ g))
    rw [← hnorm g, h1]
    simp only [CStarModule.inner_sum_right, CStarModule.inner_op_smul_right]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
  have hint1 : Integrable (fun _ : G ↦ (1 : A)) μ_G := by
    rw [show (fun _ : G ↦ (1 : A)) = fun g ↦ ∑ i : Fin d, ⟪τ g, e i⟫_A * ⟪e i, τ g⟫_A from
      funext hdiag_expand]
    exact integrable_finset_sum_mod Finset.univ fun i _ ↦ hB.1 (e i) (e i)
  have hfin : IsFiniteMeasure μ_G := (integrable_const_iff_isFiniteMeasure one_ne_zero).mp hint1
  have : IsFiniteMeasure μ_G := hfin
  have hexp : ∀ x y : E, ⟪x, y⟫_A = ∑ i : Fin d, ⟪x, e i⟫_A * ⟪e i, y⟫_A := fun x y ↦ by
    have h1 : ⟪x, y⟫_A = ⟪x, ∑ i : Fin d, ⟪e i, y⟫_A • e i⟫_A := congrArg (⟪x, ·⟫_A) (he.2 y)
    rw [h1]
    simp only [CStarModule.inner_sum_right, CStarModule.inner_op_smul_right]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hbase_eq : (fun p : G × G ↦ ⟪τ p.1, τ p.2⟫_A * ⟪τ p.2, τ p.1⟫_A) = fun p ↦
      ∑ i : Fin d, ∑ j : Fin d,
        (⟪τ p.1, e i⟫_A * ⟪e j, τ p.1⟫_A) * (⟪τ p.2, e j⟫_A * ⟪e i, τ p.2⟫_A) := by
    ext ⟨g, h⟩
    rw [hexp (τ g) (τ h), hexp (τ h) (τ g), Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hbase_meas : AEStronglyMeasurable
      (fun p : G × G ↦ ⟪τ p.1, τ p.2⟫_A * ⟪τ p.2, τ p.1⟫_A) (μ_G.prod μ_G) := by
    rw [hbase_eq]
    exact aestronglyMeasurable_finset_sum_mod Finset.univ fun i _ ↦
      aestronglyMeasurable_finset_sum_mod Finset.univ fun j _ ↦
        ((hB.1 (e i) (e j)).aestronglyMeasurable.comp_fst).mul
          ((hB.1 (e j) (e i)).aestronglyMeasurable.comp_snd)
  have hpow_eq : (fun p : G × G ↦ ⟪τ p.1, τ p.2⟫_A ^ m * ⟪τ p.2, τ p.1⟫_A ^ m) =
      (fun p : G × G ↦ ⟪τ p.1, τ p.2⟫_A * ⟪τ p.2, τ p.1⟫_A) ^ m := by ext p; simp [mul_pow]
  have hpow_meas : AEStronglyMeasurable
      (fun p : G × G ↦ ⟪τ p.1, τ p.2⟫_A ^ m * ⟪τ p.2, τ p.1⟫_A ^ m) (μ_G.prod μ_G) :=
    hpow_eq ▸ hbase_meas.pow m
  have hint_prod :
      Integrable (fun p : G × G ↦ ⟪τ p.1, τ p.2⟫_A ^ m * ⟪τ p.2, τ p.1⟫_A ^ m) (μ_G.prod μ_G) := by
    refine (integrable_const (1 : ℝ)).mono' hpow_meas (Filter.Eventually.of_forall fun p ↦ ?_)
    exact (norm_pow_inner_mul_swap_le (τ p.1) (τ p.2) m).trans (pow_le_one₀ (norm_nonneg _)
      (norm_inner_le_one_of_inner_self_eq_one (hnorm p.1) (hnorm p.2)))
  have hnorm_eq : (fun p : G × G ↦ ‖⟪τ p.1, τ p.2⟫_A‖ ^ (2 * m)) =
      fun p : G × G ↦ ‖⟪τ p.1, τ p.2⟫_A * ⟪τ p.2, τ p.1⟫_A‖ ^ m := by
    ext p
    rw [← CStarModule.star_inner (τ p.1) (τ p.2), CStarRing.norm_self_mul_star, ← sq, ← pow_mul,
      mul_comm 2 m]
  have hint_norm :
      Integrable (fun p : G × G ↦ ‖⟪τ p.1, τ p.2⟫_A‖ ^ (2 * m)) (μ_G.prod μ_G) := by
    rw [hnorm_eq]
    refine (integrable_const (1 : ℝ)).mono' (hbase_meas.norm.pow m)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) m)]
    refine pow_le_one₀ (norm_nonneg _) ?_
    rw [← CStarModule.star_inner (τ p.1) (τ p.2), CStarRing.norm_self_mul_star]
    have hle := norm_inner_le_one_of_inner_self_eq_one (hnorm p.1) (hnorm p.2)
    nlinarith [norm_nonneg ⟪τ p.1, τ p.2⟫_A]
  exact ⟨hfin, hint_prod, hint_norm⟩

/-- **Theorem 1.6 (Continuous higher-order modular integral bounds)**: Fubini identities, C*-order
lower bound, and norm sandwich for a normalized continuous modular Bessel family `τ : G → E`
over a rank-`d` Hilbert `A`-module (`0 < d`, `∀ g, ⟪τ g, τ g⟫_A = 1`). -/
theorem continuousModularWelch_higher_integral_bound [Nontrivial A] {d : ℕ} (hd : 0 < d)
    {e : Fin d → E} (he : IsCStarOrthonormalBasis A e) {μ_G : Measure G} {τ : G → E}
    (hB : IsContinuousModularBesselFamily A μ_G τ) (hnorm : ∀ g : G, ⟪τ g, τ g⟫_A = 1) (m : ℕ) :
    (∫ p : G × G, ⟪τ p.1, τ p.2⟫_A ^ m * ⟪τ p.2, τ p.1⟫_A ^ m ∂(μ_G.prod μ_G) =
        ∫ h, (∫ g, ⟪τ g, τ h⟫_A ^ m * ⟪τ h, τ g⟫_A ^ m ∂μ_G) ∂μ_G) ∧
      (∫ p : G × G, ‖⟪τ p.1, τ p.2⟫_A‖ ^ (2 * m) ∂(μ_G.prod μ_G) =
        ∫ h, (∫ g, ‖⟪τ g, τ h⟫_A‖ ^ (2 * m) ∂μ_G) ∂μ_G) ∧
      (((μ_G.real Set.univ) ^ 2 / (Nat.choose (d + m - 1) m : ℝ) : ℂ) • (1 : A) ≤
        ∫ p : G × G, ⟪τ p.1, τ p.2⟫_A ^ m * ⟪τ p.2, τ p.1⟫_A ^ m ∂(μ_G.prod μ_G)) ∧
      ((μ_G.real Set.univ) ^ 2 / (Nat.choose (d + m - 1) m : ℝ) ≤
        ‖∫ p : G × G, ⟪τ p.1, τ p.2⟫_A ^ m * ⟪τ p.2, τ p.1⟫_A ^ m ∂(μ_G.prod μ_G)‖) ∧
      (‖∫ p : G × G, ⟪τ p.1, τ p.2⟫_A ^ m * ⟪τ p.2, τ p.1⟫_A ^ m ∂(μ_G.prod μ_G)‖ ≤
        ∫ p : G × G, ‖⟪τ p.1, τ p.2⟫_A‖ ^ (2 * m) ∂(μ_G.prod μ_G)) := by
  obtain ⟨hfin, hint_prod, hint_norm⟩ := modular_isFiniteMeasure_and_integrable he hB hnorm m
  have : IsFiniteMeasure μ_G := hfin
  have hfubA : (∫ p : G × G, ⟪τ p.1, τ p.2⟫_A ^ m * ⟪τ p.2, τ p.1⟫_A ^ m ∂(μ_G.prod μ_G)) =
      ∫ h, (∫ g, ⟪τ g, τ h⟫_A ^ m * ⟪τ h, τ g⟫_A ^ m ∂μ_G) ∂μ_G :=
    MeasureTheory.integral_prod_symm _ hint_prod
  have hfubR : (∫ p : G × G, ‖⟪τ p.1, τ p.2⟫_A‖ ^ (2 * m) ∂(μ_G.prod μ_G)) =
      ∫ h, (∫ g, ‖⟪τ g, τ h⟫_A‖ ^ (2 * m) ∂μ_G) ∂μ_G :=
    MeasureTheory.integral_prod_symm _ hint_norm
  set r : ℝ := (μ_G.real Set.univ) ^ 2 / (Nat.choose (d + m - 1) m : ℝ)
  have hrc : ((μ_G.real Set.univ) ^ 2 / (Nat.choose (d + m - 1) m : ℝ) : ℂ) = (r : ℂ) := by
    simp only [r, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  have hord : (r : ℂ) • (1 : A) ≤
      ∫ p : G × G, ⟪τ p.1, τ p.2⟫_A ^ m * ⟪τ p.2, τ p.1⟫_A ^ m ∂(μ_G.prod μ_G) := by
    refine le_of_forall_characterSpace fun χ ↦ ?_
    rw [map_smul, map_one, smul_eq_mul, mul_one]
    have hcomm : χ (∫ p : G × G, ⟪τ p.1, τ p.2⟫_A ^ m * ⟪τ p.2, τ p.1⟫_A ^ m ∂(μ_G.prod μ_G)) =
        ((∫ p : G × G, ‖⟪charCoord e χ (τ p.1), charCoord e χ (τ p.2)⟫_ℂ‖ ^ (2 * m)
          ∂(μ_G.prod μ_G) : ℝ) : ℂ) := by
      have h1 := ((WeakDual.CharacterSpace.toCLM χ).integral_comp_comm hint_prod).symm
      rw [WeakDual.CharacterSpace.coe_toCLM] at h1
      rw [h1]
      refine (integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)).trans
        (integral_ofReal (𝕜 := ℂ))
      rw [map_mul, map_pow, map_pow, ← inner_charCoord he χ (τ p.1) (τ p.2),
        ← inner_charCoord he χ (τ p.2) (τ p.1), ← mul_pow,
        ← inner_conj_symm (charCoord e χ (τ p.2)) (charCoord e χ (τ p.1)),
        RCLike.mul_conj, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow, ← pow_mul]
    rw [hcomm, Complex.real_le_real]
    have hB_eucl : IsContinuousBesselFamily μ_G
        (fun g ↦ innerSL ℂ (charCoord e χ (τ g))) (fun g ↦ charCoord e χ (τ g)) := by
      refine isContinuousBesselFamily_of_integrable fun x φ ↦ ?_
      let vφ : EuclideanSpace ℂ (Fin d) :=
        (InnerProductSpace.toDual ℂ (EuclideanSpace ℂ (Fin d))).symm φ
      let u : E := ∑ i : Fin d, (x i : ℂ) • e i
      let v : E := ∑ i : Fin d, (vφ i : ℂ) • e i
      have hpt : (fun g ↦ innerSL ℂ (charCoord e χ (τ g)) x * φ (charCoord e χ (τ g))) =
          fun g ↦ χ (⟪τ g, u⟫_A * ⟪v, τ g⟫_A) := by
        ext g
        have hvφ : φ (charCoord e χ (τ g)) = ⟪vφ, charCoord e χ (τ g)⟫_ℂ := by simp [vφ]
        rw [innerSL_apply_apply, hvφ, ← charCoord_surjective he χ x,
          ← charCoord_surjective he χ vφ, inner_charCoord he χ (τ g) u,
          inner_charCoord he χ v (τ g), map_mul]
      rw [hpt]
      exact (WeakDual.CharacterSpace.toCLM χ).integrable_comp (hB.1 u v)
    have hfin_dim : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) = d := by simp
    have hd' : 0 < Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) := by rwa [hfin_dim]
    have h := (continuous_hilbert_welch_integral_bound m hd' hB_eucl
      fun g ↦ norm_charCoord_eq_one he χ (hnorm g)).2
    simpa only [r, hfin_dim] using h
  have hc_nonneg : 0 ≤ r := by positivity
  have h0 : (0 : A) ≤ (r : ℂ) • (1 : A) := by
    refine nonneg_of_forall_characterSpace fun χ ↦ ?_
    rw [map_smul, map_one, smul_eq_mul, mul_one, Complex.zero_le_real]
    exact hc_nonneg
  have hnorm_lhs : ‖(r : ℂ) • (1 : A)‖ = r := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_nonneg, norm_one_cstar, mul_one]
  have hnorm_upper :
      ‖∫ p : G × G, ⟪τ p.1, τ p.2⟫_A ^ m * ⟪τ p.2, τ p.1⟫_A ^ m ∂(μ_G.prod μ_G)‖ ≤
        ∫ p : G × G, ‖⟪τ p.1, τ p.2⟫_A‖ ^ (2 * m) ∂(μ_G.prod μ_G) :=
    (norm_integral_le_integral_norm _).trans
      (integral_mono hint_prod.norm hint_norm fun p ↦ norm_pow_inner_mul_swap_le (τ p.1) (τ p.2) m)
  exact ⟨hfubA, hfubR, hrc.symm ▸ hord,
    hnorm_lhs ▸ CStarAlgebra.norm_le_norm_of_le_of_nonneg hord h0, hnorm_upper⟩

/-- **Theorem 1.6 (Continuous first-order modular integral bounds, `m = 1`)**. -/
theorem continuousModularWelch_first_integral_bound [Nontrivial A] {d : ℕ} (hd : 0 < d)
    {e : Fin d → E} (he : IsCStarOrthonormalBasis A e) {μ_G : Measure G} {τ : G → E}
    (hB : IsContinuousModularBesselFamily A μ_G τ) (hnorm : ∀ g : G, ⟪τ g, τ g⟫_A = 1) :
    (∫ p : G × G, ⟪τ p.1, τ p.2⟫_A * ⟪τ p.2, τ p.1⟫_A ∂(μ_G.prod μ_G) =
        ∫ h, (∫ g, ⟪τ g, τ h⟫_A * ⟪τ h, τ g⟫_A ∂μ_G) ∂μ_G) ∧
      (∫ p : G × G, ‖⟪τ p.1, τ p.2⟫_A‖ ^ 2 ∂(μ_G.prod μ_G) =
        ∫ h, (∫ g, ‖⟪τ g, τ h⟫_A‖ ^ 2 ∂μ_G) ∂μ_G) ∧
      (((μ_G.real Set.univ) ^ 2 / (d : ℝ) : ℂ) • (1 : A) ≤
        ∫ p : G × G, ⟪τ p.1, τ p.2⟫_A * ⟪τ p.2, τ p.1⟫_A ∂(μ_G.prod μ_G)) ∧
      ((μ_G.real Set.univ) ^ 2 / (d : ℝ) ≤
        ‖∫ p : G × G, ⟪τ p.1, τ p.2⟫_A * ⟪τ p.2, τ p.1⟫_A ∂(μ_G.prod μ_G)‖) ∧
      (‖∫ p : G × G, ⟪τ p.1, τ p.2⟫_A * ⟪τ p.2, τ p.1⟫_A ∂(μ_G.prod μ_G)‖ ≤
        ∫ p : G × G, ‖⟪τ p.1, τ p.2⟫_A‖ ^ 2 ∂(μ_G.prod μ_G)) := by
  simpa [Nat.add_sub_cancel, Nat.choose_one_right] using
    continuousModularWelch_higher_integral_bound hd he hB hnorm 1

/-- **Theorem 1.6 (Higher-order continuous modular Welch bound)** on `(G × G) \ Δ`. -/
theorem continuousModularWelch_higher_offDiag_bound [Nontrivial A] {d : ℕ} (hd : 0 < d)
    {e : Fin d → E} (he : IsCStarOrthonormalBasis A e) {μ_G : Measure G} {τ : G → E}
    (hΔ : MeasurableSet (Set.diagonal G)) (hcompl : 0 < (μ_G.prod μ_G) (Set.diagonal G)ᶜ)
    (hB : IsContinuousModularBesselFamily A μ_G τ) (hnorm : ∀ g : G, ⟪τ g, τ g⟫_A = 1) (m : ℕ) :
    1 / (μ_G.prod μ_G).real (Set.diagonal G)ᶜ *
        ((μ_G.real Set.univ) ^ 2 / (Nat.choose (d + m - 1) m : ℝ) -
          (μ_G.prod μ_G).real (Set.diagonal G)) ≤
      continuousOffDiagSup (fun g h ↦ ‖⟪τ g, τ h⟫_A‖ ^ (2 * m)) := by
  obtain ⟨hfin, -, hint_norm⟩ := modular_isFiniteMeasure_and_integrable he hB hnorm m
  have : IsFiniteMeasure μ_G := hfin
  obtain ⟨-, -, -, hlow, hup⟩ := continuousModularWelch_higher_integral_bound hd he hB hnorm m
  have htot : (μ_G.real Set.univ) ^ 2 / (Nat.choose (d + m - 1) m : ℝ) ≤
      ∫ p : G × G, ‖⟪τ p.1, τ p.2⟫_A‖ ^ (2 * m) ∂(μ_G.prod μ_G) := hlow.trans hup
  rw [← integral_add_compl hΔ hint_norm] at htot
  have hdiag : (∫ p in Set.diagonal G, ‖⟪τ p.1, τ p.2⟫_A‖ ^ (2 * m) ∂(μ_G.prod μ_G)) =
      (μ_G.prod μ_G).real (Set.diagonal G) := by
    rw [setIntegral_congr_fun hΔ (g := fun _ ↦ (1 : ℝ)) fun p hp ↦ by
      simp [Set.mem_diagonal_iff.mp hp, hnorm], setIntegral_const, smul_eq_mul, mul_one]
  have hbdd : BddAbove (Function.uncurry (fun g h ↦ ‖⟪τ g, τ h⟫_A‖ ^ (2 * m)) ''
      {p : G × G | p.1 ≠ p.2}) := ⟨1, fun _ ⟨⟨g, h⟩, _, hr⟩ ↦ hr ▸
    pow_le_one₀ (norm_nonneg _) (norm_inner_le_one_of_inner_self_eq_one (hnorm g) (hnorm h))⟩
  have hoff : (∫ p in (Set.diagonal G)ᶜ, ‖⟪τ p.1, τ p.2⟫_A‖ ^ (2 * m) ∂(μ_G.prod μ_G)) ≤
      (μ_G.prod μ_G).real (Set.diagonal G)ᶜ *
        continuousOffDiagSup (fun g h ↦ ‖⟪τ g, τ h⟫_A‖ ^ (2 * m)) := by
    simpa [setIntegral_const, smul_eq_mul] using setIntegral_mono_on hint_norm.integrableOn
      (integrableOn_const (measure_ne_top _ _)) hΔ.compl fun _ hp ↦ le_continuousOffDiagSup hbdd hp
  have hc_pos : 0 < (μ_G.prod μ_G).real (Set.diagonal G)ᶜ :=
    ENNReal.toReal_pos hcompl.ne' (measure_ne_top _ _)
  rw [one_div_mul_eq_div, div_le_iff₀ hc_pos]; linarith

/-- **Theorem 1.6 (First-order continuous modular Welch bound, `m = 1`)** on `(G × G) \ Δ`. -/
theorem continuousModularWelch_first_offDiag_bound [Nontrivial A] {d : ℕ} (hd : 0 < d)
    {e : Fin d → E} (he : IsCStarOrthonormalBasis A e) {μ_G : Measure G} {τ : G → E}
    (hΔ : MeasurableSet (Set.diagonal G)) (hcompl : 0 < (μ_G.prod μ_G) (Set.diagonal G)ᶜ)
    (hB : IsContinuousModularBesselFamily A μ_G τ) (hnorm : ∀ g : G, ⟪τ g, τ g⟫_A = 1) :
    1 / (μ_G.prod μ_G).real (Set.diagonal G)ᶜ *
        ((μ_G.real Set.univ) ^ 2 / (d : ℝ) - (μ_G.prod μ_G).real (Set.diagonal G)) ≤
      continuousOffDiagSup (fun g h ↦ ‖⟪τ g, τ h⟫_A‖ ^ 2) := by
  simpa [Nat.add_sub_cancel, Nat.choose_one_right] using
    continuousModularWelch_higher_offDiag_bound hd he hΔ hcompl hB hnorm 1

/-- **Theorem 1.6 (Bundled continuous modular Welch bounds)**: complete continuous modular Welch
bounds for a normalized continuous modular Bessel family `τ : G → E` over a rank-`d` Hilbert
C*-module on a measurable space `G` and nontrivial commutative C*-algebra `A` (including every
measurable group and commutative W*-algebra). -/
theorem wstarContinuousModularWelch_bounds [Nontrivial A] {d : ℕ}
    (hd : 0 < d) {e : Fin d → E} (he : IsCStarOrthonormalBasis A e) {μ_G : Measure G} {τ : G → E}
    (hΔ : MeasurableSet (Set.diagonal G)) (hcompl : 0 < (μ_G.prod μ_G) (Set.diagonal G)ᶜ)
    (hB : IsContinuousModularBesselFamily A μ_G τ) (hnorm : ∀ g : G, ⟪τ g, τ g⟫_A = 1) :
    (∀ m : ℕ,
      (∫ p : G × G, ⟪τ p.1, τ p.2⟫_A ^ m * ⟪τ p.2, τ p.1⟫_A ^ m ∂(μ_G.prod μ_G) =
          ∫ h, (∫ g, ⟪τ g, τ h⟫_A ^ m * ⟪τ h, τ g⟫_A ^ m ∂μ_G) ∂μ_G) ∧
        (∫ p : G × G, ‖⟪τ p.1, τ p.2⟫_A‖ ^ (2 * m) ∂(μ_G.prod μ_G) =
          ∫ h, (∫ g, ‖⟪τ g, τ h⟫_A‖ ^ (2 * m) ∂μ_G) ∂μ_G) ∧
        (((μ_G.real Set.univ) ^ 2 / (Nat.choose (d + m - 1) m : ℝ) : ℂ) • (1 : A) ≤
          ∫ p : G × G, ⟪τ p.1, τ p.2⟫_A ^ m * ⟪τ p.2, τ p.1⟫_A ^ m ∂(μ_G.prod μ_G)) ∧
        ((μ_G.real Set.univ) ^ 2 / (Nat.choose (d + m - 1) m : ℝ) ≤
          ‖∫ p : G × G, ⟪τ p.1, τ p.2⟫_A ^ m * ⟪τ p.2, τ p.1⟫_A ^ m ∂(μ_G.prod μ_G)‖) ∧
        (‖∫ p : G × G, ⟪τ p.1, τ p.2⟫_A ^ m * ⟪τ p.2, τ p.1⟫_A ^ m ∂(μ_G.prod μ_G)‖ ≤
          ∫ p : G × G, ‖⟪τ p.1, τ p.2⟫_A‖ ^ (2 * m) ∂(μ_G.prod μ_G))) ∧
    ((∫ p : G × G, ⟪τ p.1, τ p.2⟫_A * ⟪τ p.2, τ p.1⟫_A ∂(μ_G.prod μ_G) =
        ∫ h, (∫ g, ⟪τ g, τ h⟫_A * ⟪τ h, τ g⟫_A ∂μ_G) ∂μ_G) ∧
      (∫ p : G × G, ‖⟪τ p.1, τ p.2⟫_A‖ ^ 2 ∂(μ_G.prod μ_G) =
        ∫ h, (∫ g, ‖⟪τ g, τ h⟫_A‖ ^ 2 ∂μ_G) ∂μ_G) ∧
      (((μ_G.real Set.univ) ^ 2 / (d : ℝ) : ℂ) • (1 : A) ≤
        ∫ p : G × G, ⟪τ p.1, τ p.2⟫_A * ⟪τ p.2, τ p.1⟫_A ∂(μ_G.prod μ_G)) ∧
      ((μ_G.real Set.univ) ^ 2 / (d : ℝ) ≤
        ‖∫ p : G × G, ⟪τ p.1, τ p.2⟫_A * ⟪τ p.2, τ p.1⟫_A ∂(μ_G.prod μ_G)‖) ∧
      (‖∫ p : G × G, ⟪τ p.1, τ p.2⟫_A * ⟪τ p.2, τ p.1⟫_A ∂(μ_G.prod μ_G)‖ ≤
        ∫ p : G × G, ‖⟪τ p.1, τ p.2⟫_A‖ ^ 2 ∂(μ_G.prod μ_G))) ∧
    (∀ m : ℕ, 1 / (μ_G.prod μ_G).real (Set.diagonal G)ᶜ *
        ((μ_G.real Set.univ) ^ 2 / (Nat.choose (d + m - 1) m : ℝ) -
          (μ_G.prod μ_G).real (Set.diagonal G)) ≤
      continuousOffDiagSup (fun g h ↦ ‖⟪τ g, τ h⟫_A‖ ^ (2 * m))) ∧
    (1 / (μ_G.prod μ_G).real (Set.diagonal G)ᶜ *
        ((μ_G.real Set.univ) ^ 2 / (d : ℝ) - (μ_G.prod μ_G).real (Set.diagonal G)) ≤
      continuousOffDiagSup (fun g h ↦ ‖⟪τ g, τ h⟫_A‖ ^ 2)) :=
  ⟨fun m ↦ continuousModularWelch_higher_integral_bound hd he hB hnorm m,
    continuousModularWelch_first_integral_bound hd he hB hnorm,
    fun m ↦ continuousModularWelch_higher_offDiag_bound hd he hΔ hcompl hB hnorm m,
    continuousModularWelch_first_offDiag_bound hd he hΔ hcompl hB hnorm⟩

end ContinuousModularWelch

end Papers.arxiv_2201_00980
