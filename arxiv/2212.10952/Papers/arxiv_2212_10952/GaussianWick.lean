module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Alexandrov, "On W-operators and
   superintegrability for dessins d'enfant", arXiv:2212.10952 (v1),
   https://arxiv.org/abs/2212.10952, DOI: https://doi.org/10.1140/epjc/s10052-023-11308-1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Partition.Pairing
public import PaperLib.Probability.Moments.Isserlis
public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import PaperLib.Probability.RandomMatrixUniversality.UnitaryInvariance

import Mathlib.Data.Nat.Factorial.DoubleFactorial
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Wick Theorems: Real, GUE Hermitian, and Proper Complex

Establishes the real standard normal moments and Stein integration by parts, the combinatorial
equivalence between fixed-point-free involutions `FPFI d` and pair partitions
`Finpartition.IsPairing`,
the multivariate real Isserlis--Wick theorem on `Measure.pi (fun _ ↦ gaussianReal 0 1)`, the
exact Wick contraction theorem for GUE Hermitian matrices `gueMat` under `gaussianMatrixMeasure N`,
and the complex bipartite Wick theorem on `properComplexGaussianMeasure 0 1` and
`stdComplexGaussianMatrix M N`.

## Main declarations

* `Papers.arxiv_2212_10952.integrable_pow_of_hasLaw_gaussianReal`,
  `Papers.arxiv_2212_10952.integral_pow_two_mul_of_hasLaw_gaussianReal`,
  `Papers.arxiv_2212_10952.integral_pow_two_mul_add_one_of_hasLaw_gaussianReal`,
  `Papers.arxiv_2212_10952.stein_identity_of_hasLaw_gaussianReal`:
  1D standard real Gaussian moments and Stein's identity.
* `Papers.arxiv_2212_10952.FPFI`, `Papers.arxiv_2212_10952.fpfiEquivIsPairing`,
  `Papers.arxiv_2212_10952.card_fpfi`: fixed-point-free involutions and pair partitions.
* `Papers.arxiv_2212_10952.integrable_prod_pi_gaussianReal`,
  `Papers.arxiv_2212_10952.integral_prod_pi_gaussianReal`: multivariate real Wick formula.
* `Papers.arxiv_2212_10952.integrable_prod_gueMat`,
  `Papers.arxiv_2212_10952.integral_gueMat_mul_gueMat`,
  `Papers.arxiv_2212_10952.integral_prod_gueMat`: GUE matrix Wick contraction theorem.
* `Papers.arxiv_2212_10952.integral_prod_mul_prod_star_properComplexGaussianMeasure`,
  `Papers.arxiv_2212_10952.integral_prod_mul_prod_star_stdComplexGaussianMatrix`:
  proper complex Gaussian and complex Ginibre matrix Wick theorems.

## Source correspondence

`MM.tex` (`arXiv:2212.10952v1`), Section 3: Gaussian matrix-model
Wick contractions underlying Eq. (17).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_10952

open Complex Finset MeasureTheory Matrix ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder Nat Real

private lemma continuous_finset_sum' {α ι M : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) (f : ι → α → M)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod' {α ι M : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [CommMonoid M] [ContinuousMul M] (s : Finset ι) (f : ι → α → M)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Real standard normal moments and Stein's identity -/

section RealGaussianMoments

/-- Every natural-number power of a standard real Gaussian random variable is integrable. -/
theorem integrable_pow_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) (k : ℕ) :
    Integrable (fun ω ↦ X ω ^ k) P := by
  have hint : Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 1) := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hmem := memLp_id_gaussianReal' (μ := 0) (v := 1) (k : ENNReal) (by simp)
      have hpow := hmem.integrable_norm_pow hk
      refine hpow.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      simp [Real.norm_eq_abs]
  simpa [Function.comp_def] using hX.integrable_comp hint

/-- Even raw moments of a standard real Gaussian equal `(2 * k - 1)‼`. -/
theorem integral_pow_two_mul_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) (k : ℕ) :
    ∫ ω, X ω ^ (2 * k) ∂P = ((2 * k - 1 : ℕ)‼ : ℝ) := by
  have hcomp : ∫ ω, X ω ^ (2 * k) ∂P = ∫ x : ℝ, x ^ (2 * k) ∂(gaussianReal 0 1) := by
    simpa [Function.comp_def] using
      hX.integral_comp (f := fun x : ℝ ↦ x ^ (2 * k)) (by fun_prop)
  have hm := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 k
  simpa [hcomp] using hm

/-- Odd raw moments of a standard real Gaussian vanish. -/
theorem integral_pow_two_mul_add_one_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) (k : ℕ) :
    ∫ ω, X ω ^ (2 * k + 1) ∂P = 0 := by
  have hcomp : ∫ ω, X ω ^ (2 * k + 1) ∂P =
      ∫ x : ℝ, x ^ (2 * k + 1) ∂(gaussianReal 0 1) := by
    simpa [Function.comp_def] using
      hX.integral_comp (f := fun x : ℝ ↦ x ^ (2 * k + 1)) (by fun_prop)
  have hm := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 k
  simpa [centralMoment, hcomp] using hm

/-- **Stein's identity** for a standard real Gaussian random variable. -/
theorem stein_identity_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hxf : Integrable (fun x : ℝ ↦ x * f x) (gaussianReal 0 1))
    (hdf : Integrable (deriv f) (gaussianReal 0 1)) :
    ∫ ω, X ω * f (X ω) ∂P = ∫ ω, deriv f (X ω) ∂P := by
  have h1 : ∫ ω, X ω * f (X ω) ∂P = ∫ x : ℝ, x * f x ∂(gaussianReal 0 1) := by
    simpa [Function.comp_def] using
      hX.integral_comp (f := fun x : ℝ ↦ x * f x) hxf.aestronglyMeasurable
  have h2 : ∫ ω, deriv f (X ω) ∂P = ∫ x : ℝ, deriv f x ∂(gaussianReal 0 1) := by
    simpa [Function.comp_def] using
      hX.integral_comp (f := deriv f) hdf.aestronglyMeasurable
  rw [h1, h2]
  exact TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal f hf hxf hdf

end RealGaussianMoments

/-! ### 2. Fixed-point-free involutions and pair partitions -/

section FixedPointFreeInvolutions

/-- Fixed-point-free involutions on `Fin d`, indexing Wick pair contractions. -/
abbrev FPFI (d : ℕ) := {τ : Equiv.Perm (Fin d) // τ * τ = 1 ∧ ∀ r : Fin d, τ r ≠ r}

@[simp] theorem fpfi_apply_apply {d : ℕ} (τ : FPFI d) (r : Fin d) : τ.1 (τ.1 r) = r := by
  have h := congrArg (fun (σ : Equiv.Perm (Fin d)) ↦ σ r) τ.2.1
  simpa [Equiv.Perm.mul_apply] using h

theorem fpfi_ne_self {d : ℕ} (τ : FPFI d) (r : Fin d) : τ.1 r ≠ r :=
  τ.2.2 r

private lemma mem_pair_fpfi_iff {d : ℕ} (τ : FPFI d) (r x : Fin d) :
    x ∈ ({r, τ.1 r} : Finset (Fin d)) ↔
      ({x, τ.1 x} : Finset (Fin d)) = ({r, τ.1 r} : Finset (Fin d)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · rfl
    · rw [fpfi_apply_apply, Finset.pair_comm]
  · intro h
    have hx : x ∈ ({x, τ.1 x} : Finset (Fin d)) := Finset.mem_insert_self _ _
    rw [h] at hx
    simpa using hx

private noncomputable def finpartitionOfFPFI {d : ℕ} (τ : FPFI d) :
    Finpartition (Finset.univ : Finset (Fin d)) where
  parts := Finset.univ.image fun r : Fin d ↦ ({r, τ.1 r} : Finset (Fin d))
  supIndep := by
    classical
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro B₁ hB₁ B₂ hB₂ hne
    dsimp only [Function.onFun, id_eq]
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp hB₂
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have h1 := (mem_pair_fpfi_iff τ r₁ z).mp hz₁
    have h2 := (mem_pair_fpfi_iff τ r₂ z).mp hz₂
    exact hne (h1.symm.trans h2)
  sup_parts := by
    ext x
    simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
    exact ⟨{x, τ.1 x}, ⟨x, rfl⟩, by simp⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro r h
    exact Finset.insert_ne_empty r {τ.1 r} h

private lemma isPairing_finpartitionOfFPFI {d : ℕ} (τ : FPFI d) :
    (finpartitionOfFPFI τ).IsPairing := by
  rw [Finpartition.isPairing_iff]
  intro B hB
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hB
  exact Finset.card_pair (fpfi_ne_self τ r).symm

private noncomputable def fpfiOfIsPairing {d : ℕ}
    (P : {P : Finpartition (Finset.univ : Finset (Fin d)) // P.IsPairing}) : FPFI d :=
  let partner : Fin d → Fin d := fun r ↦
    (P.2.existsUnique_partner (Finset.mem_univ r)).choose
  have hpartner : ∀ r : Fin d,
      partner r ∈ (Finset.univ : Finset (Fin d)).erase r ∧ {r, partner r} ∈ P.1.parts :=
    fun r ↦ (P.2.existsUnique_partner (Finset.mem_univ r)).choose_spec.1
  have hinv : Function.Involutive partner := fun r ↦ by
    have hr_ne : r ≠ partner r := (Finset.mem_erase.mp (hpartner r).1).1.symm
    have hmem : r ∈ (Finset.univ : Finset (Fin d)).erase (partner r) ∧
        {partner r, r} ∈ P.1.parts :=
      ⟨Finset.mem_erase.mpr ⟨hr_ne, Finset.mem_univ r⟩,
        by simpa [Finset.pair_comm] using (hpartner r).2⟩
    exact ((P.2.existsUnique_partner (Finset.mem_univ (partner r))).choose_spec.2 r hmem).symm
  ⟨hinv.toPerm, Equiv.ext fun r ↦ by
    simp [Equiv.Perm.mul_apply, Function.Involutive.coe_toPerm, hinv r],
    fun r ↦ (Finset.mem_erase.mp (hpartner r).1).1⟩

/-- Canonical bijection between fixed-point-free involutions `FPFI d` and pair partitions of
`Fin d`. -/
def fpfiEquivIsPairing (d : ℕ) :
    FPFI d ≃ {P : Finpartition (Finset.univ : Finset (Fin d)) // P.IsPairing} where
  toFun τ := ⟨finpartitionOfFPFI τ, isPairing_finpartitionOfFPFI τ⟩
  invFun P := fpfiOfIsPairing P
  left_inv τ := by
    refine Subtype.ext (Equiv.Perm.ext fun r ↦ ?_)
    dsimp only
    have hval : (fpfiOfIsPairing ⟨finpartitionOfFPFI τ,
        isPairing_finpartitionOfFPFI τ⟩).1 r =
        ((isPairing_finpartitionOfFPFI τ).existsUnique_partner (Finset.mem_univ r)).choose := rfl
    have hspec :=
      ((isPairing_finpartitionOfFPFI τ).existsUnique_partner (Finset.mem_univ r)).choose_spec
    have hmem : τ.1 r ∈ (Finset.univ : Finset (Fin d)).erase r ∧
        {r, τ.1 r} ∈ (finpartitionOfFPFI τ).parts :=
      ⟨Finset.mem_erase.mpr ⟨fpfi_ne_self τ r, Finset.mem_univ _⟩,
        Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩
    exact hval.trans (hspec.2 (τ.1 r) hmem).symm
  right_inv P := by
    refine Subtype.ext (Finpartition.ext (Finset.ext fun B ↦ ?_))
    simp only [finpartitionOfFPFI, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, rfl⟩
      exact (P.2.existsUnique_partner (Finset.mem_univ r)).choose_spec.1.2
    · intro hB
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finpartition.isPairing_iff.mp P.2 B hB)
      refine ⟨x, ?_⟩
      have hy_mem : y ∈ (Finset.univ : Finset (Fin d)).erase x ∧ {x, y} ∈ P.1.parts :=
        ⟨Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩, hB⟩
      have heq := (P.2.existsUnique_partner (Finset.mem_univ x)).choose_spec.2 y hy_mem
      change ({x, (fpfiOfIsPairing P).1 x} : Finset (Fin d)) = {x, y}
      have hval : (fpfiOfIsPairing P).1 x =
          (P.2.existsUnique_partner (Finset.mem_univ x)).choose := rfl
      rw [hval, heq]

/-- There are `(d - 1)‼` fixed-point-free involutions on `Fin d` when `d` is even, and `0` when
`d` is odd. -/
theorem card_fpfi (d : ℕ) : Fintype.card (FPFI d) = if Even d then (d - 1)‼ else 0 := by
  classical
  rw [Fintype.card_congr (fpfiEquivIsPairing d), Fintype.card_subtype,
    Finpartition.card_filter_isPairing_fin]

/-- For odd `d`, `FPFI d` is empty. -/
theorem isEmpty_fpfi_of_odd {d : ℕ} (hd : Odd d) : IsEmpty (FPFI d) := by
  rw [← Fintype.card_eq_zero_iff, card_fpfi, ite_eq_right_iff.mpr fun h ↦
    absurd h (Nat.not_even_iff_odd.mpr hd)]

private lemma prod_parts_fpfiEquivIsPairing {d : ℕ} {𝕂 : Type*} [Field 𝕂] [CharZero 𝕂]
    (K : Fin d → Fin d → 𝕂) (hK : ∀ r s, K r s = K s r) (τ : FPFI d) :
    (∏ B ∈ (fpfiEquivIsPairing d τ).1.parts, pairBlockWeight K B) =
      ∏ r : Fin d, if r < τ.1 r then K r (τ.1 r) else 1 := by
  classical
  let S : Finset (Fin d) := Finset.univ.filter fun r : Fin d ↦ r < τ.1 r
  have hite : (∏ r : Fin d, if r < τ.1 r then K r (τ.1 r) else 1) = ∏ r ∈ S, K r (τ.1 r) := by
    rw [Finset.prod_filter]
  rw [hite]
  symm
  refine Finset.prod_bij (fun r _ ↦ ({r, τ.1 r} : Finset (Fin d))) ?_ ?_ ?_ ?_
  · intro r _
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
  · intro r₁ hr₁ r₂ hr₂ hEq
    have hr₁_lt : r₁ < τ.1 r₁ := (Finset.mem_filter.mp hr₁).2
    have hr₂_lt : r₂ < τ.1 r₂ := (Finset.mem_filter.mp hr₂).2
    have hmem : r₁ ∈ ({r₂, τ.1 r₂} : Finset (Fin d)) := hEq ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | h12
    · rfl
    · have hmem2 : r₂ ∈ ({r₁, τ.1 r₁} : Finset (Fin d)) := hEq.symm ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
      rcases hmem2 with rfl | h21
      · rfl
      · exact (lt_asymm (h21 ▸ hr₁_lt) (h12 ▸ hr₂_lt)).elim
  · intro B hB
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hB
    rcases lt_trichotomy x (τ.1 x) with hlt | heq | hgt
    · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    · exact (fpfi_ne_self τ x heq.symm).elim
    · refine ⟨τ.1 x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa only [fpfi_apply_apply] using hgt
      · simp only [fpfi_apply_apply, Finset.pair_comm]
  · intro r _
    exact (pairBlockWeight_pair (fpfi_ne_self τ r).symm (hK r (τ.1 r))).symm

end FixedPointFreeInvolutions

/-! ### 3. Multivariate real Isserlis / Wick theorem -/

section RealWick

private lemma map_equivFin_stdRealGaussianPi (ι : Type*) [Fintype ι] :
    (stdRealGaussianPi (Fintype.card ι)).map
        (fun g : Fin (Fintype.card ι) → ℝ ↦ fun i : ι ↦ g (Fintype.equivFin ι i)) =
      Measure.pi (fun _ : ι ↦ gaussianReal 0 1) := by
  let e := Fintype.equivFin ι
  have hpi := Measure.pi_map_piCongrLeft e.symm (μ := fun _ : ι ↦ gaussianReal 0 1)
  have hfn : (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e.symm :
      (Fin (Fintype.card ι) → ℝ) → (ι → ℝ)) = fun g i ↦ g (e i) := by
    ext g i; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [← hpi, stdRealGaussianPi_def, hfn]

/-- Every finite coordinate product of i.i.d. standard real Gaussians is integrable under
`Measure.pi (fun _ : ι ↦ gaussianReal 0 1)`. -/
theorem integrable_prod_pi_gaussianReal {ι : Type*} [Fintype ι] {d : ℕ} (a : Fin d → ι) :
    Integrable (fun g : ι → ℝ ↦ ∏ r : Fin d, g (a r))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  classical
  let e := Fintype.equivFin ι
  let c : Fin d → Fin (Fintype.card ι) → ℂ := fun r b ↦ if b = e (a r) then 1 else 0
  have hintC := integrable_prod_finset_linForm_stdRealGaussianPi Finset.univ c
  have hrew : (fun g : Fin (Fintype.card ι) → ℝ ↦
      ((∏ r : Fin d, g (e (a r)) : ℝ) : ℂ)) =
      fun g ↦ ∏ r ∈ (Finset.univ : Finset (Fin d)),
        ∑ b : Fin (Fintype.card ι), c r b * (g b : ℂ) := by
    ext g; simp [c, Complex.ofReal_prod]
  have hintR : Integrable (fun g : Fin (Fintype.card ι) → ℝ ↦ ∏ r : Fin d, g (e (a r)))
      (stdRealGaussianPi (Fintype.card ι)) := by
    have hre := (hintC.congr (ae_of_all _ fun g ↦ (congrFun hrew g).symm)).re
    refine hre.congr (ae_of_all _ fun g ↦ ?_)
    simp only [RCLike.re_eq_complex_re, Complex.ofReal_re]
  have hf_meas : AEStronglyMeasurable (fun g : ι → ℝ ↦ ∏ r : Fin d, g (a r))
      ((stdRealGaussianPi (Fintype.card ι)).map
        (fun g : Fin (Fintype.card ι) → ℝ ↦ fun i : ι ↦ g (Fintype.equivFin ι i))) :=
    (continuous_finset_prod' Finset.univ _ fun r _ ↦ continuous_apply (a r)).aestronglyMeasurable
  have hg_meas : AEMeasurable
      (fun g : Fin (Fintype.card ι) → ℝ ↦ fun i : ι ↦ g (Fintype.equivFin ι i))
      (stdRealGaussianPi (Fintype.card ι)) :=
    (continuous_pi fun i ↦ continuous_apply (Fintype.equivFin ι i)).measurable.aemeasurable
  rw [← map_equivFin_stdRealGaussianPi ι, integrable_map_measure hf_meas hg_meas]
  simpa [Function.comp_def] using hintR

/-- **Real Multivariate Isserlis--Wick Theorem**: for any finite index type `ι` and `a : Fin d → ι`,
the expectation of `∏ r : Fin d, g (a r)` under `Measure.pi (fun _ : ι ↦ gaussianReal 0 1)` equals
the sum over fixed-point-free involutions `τ : FPFI d` of the pairing indicators. -/
theorem integral_prod_pi_gaussianReal {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (a : Fin d → ι) :
    ∫ g : ι → ℝ, (∏ r : Fin d, g (a r)) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∑ τ : FPFI d, ∏ r : Fin d, if r < τ.1 r then (if a r = a (τ.1 r) then (1 : ℝ) else 0)
        else 1 := by
  classical
  apply Complex.ofReal_injective
  let e := Fintype.equivFin ι
  let c : Fin d → Fin (Fintype.card ι) → ℂ := fun r b ↦ if b = e (a r) then 1 else 0
  have hf_meas : AEStronglyMeasurable (fun g : ι → ℝ ↦ ((∏ r : Fin d, g (a r) : ℝ) : ℂ))
      ((stdRealGaussianPi (Fintype.card ι)).map
        (fun g : Fin (Fintype.card ι) → ℝ ↦ fun i : ι ↦ g (Fintype.equivFin ι i))) :=
    (Complex.continuous_ofReal.comp
      (continuous_finset_prod' Finset.univ _ fun r _ ↦ continuous_apply (a r))).aestronglyMeasurable
  have hg_meas : AEMeasurable
      (fun g : Fin (Fintype.card ι) → ℝ ↦ fun i : ι ↦ g (Fintype.equivFin ι i))
      (stdRealGaussianPi (Fintype.card ι)) :=
    (continuous_pi fun i ↦ continuous_apply (Fintype.equivFin ι i)).measurable.aemeasurable
  have hlhs : ((∫ g : ι → ℝ, (∏ r : Fin d, g (a r))
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) : ℝ) : ℂ) =
      ∫ g : Fin (Fintype.card ι) → ℝ,
        (∏ r ∈ (Finset.univ : Finset (Fin d)), ∑ b : Fin (Fintype.card ι), c r b * (g b : ℂ))
        ∂(stdRealGaussianPi (Fintype.card ι)) := by
    rw [show ((∫ g : ι → ℝ, (∏ r : Fin d, g (a r))
          ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) : ℝ) : ℂ) =
        ∫ g : ι → ℝ, ((∏ r : Fin d, g (a r) : ℝ) : ℂ)
          ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) from (integral_ofReal).symm,
      ← map_equivFin_stdRealGaussianPi ι, integral_map hg_meas hf_meas]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    simp [c, e, Complex.ofReal_prod]
  rw [hlhs, integral_prod_finset_linForm_stdRealGaussianPi Finset.univ c]
  have hcov : ∀ r s : Fin d, pairCov c r s = if a r = a s then (1 : ℂ) else 0 := fun r s ↦ by
    simp only [pairCov_apply, c, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, e.injective.eq_iff, eq_comm]
  have hrhs : ((∑ τ : FPFI d, ∏ r : Fin d,
      if r < τ.1 r then (if a r = a (τ.1 r) then (1 : ℝ) else 0) else 1 : ℝ) : ℂ) =
      ∑ τ : FPFI d, ∏ B ∈ (fpfiEquivIsPairing d τ).1.parts, pairBlockWeight (pairCov c) B := by
    push_cast
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [prod_parts_fpfiEquivIsPairing (pairCov c) (pairCov_comm c) τ]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    by_cases hlt : r < τ.1 r
    · simp only [hlt, ↓reduceIte, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
        hcov]
    · simp only [hlt, ↓reduceIte, Complex.ofReal_one]
  rw [hrhs]
  refine Finset.sum_bij (fun P hP ↦ (fpfiEquivIsPairing d).symm ⟨P, (Finset.mem_filter.mp hP).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun P₁ hP₁ P₂ hP₂ h ↦ congrArg Subtype.val ((fpfiEquivIsPairing d).symm.injective h))
    (fun τ _ ↦ ⟨(fpfiEquivIsPairing d τ).1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (fpfiEquivIsPairing d τ).2⟩, by simp⟩)
    (fun P hP ↦ ?_)
  rw [(fpfiEquivIsPairing d).apply_symm_apply ⟨P, (Finset.mem_filter.mp hP).2⟩]

/-- Odd-order products of i.i.d. standard real Gaussians have expectation zero. -/
theorem integral_prod_pi_gaussianReal_of_odd {ι : Type*} [Fintype ι] {d : ℕ}
    (hd : Odd d) (a : Fin d → ι) :
    ∫ g : ι → ℝ, (∏ r : Fin d, g (a r)) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = 0 := by
  classical
  have : IsEmpty (FPFI d) := isEmpty_fpfi_of_odd hd
  rw [integral_prod_pi_gaussianReal, @Finset.univ_eq_empty (FPFI d) _ this, Finset.sum_empty]

end RealWick

/-! ### 4. GUE matrix Wick theorem (`gueMat` under `gaussianMatrixMeasure N`) -/

section GUEWick

private def gueCoeff {N : ℕ} (i j : Fin N) (p : Fin N × Fin N) : ℂ :=
  if i = j then (if p = (i, i) then 1 else 0)
  else if i < j then
    (if p = (i, j) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
     else if p = (j, i) then Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0)
  else
    (if p = (j, i) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
     else if p = (i, j) then -Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0)

private lemma gueMat_eq_sum_gueCoeff {N : ℕ} (g : Fin N × Fin N → ℝ) (i j : Fin N) :
    gueMat g i j = ∑ p : Fin N × Fin N, gueCoeff i j p * (g p : ℂ) := by
  rw [gueMat_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hne : i ≠ j := hij.ne
    have hpair : (j, i) ≠ (i, j) := fun h ↦ hne (Prod.mk.inj h).2
    simp only [hne, hij, ↓reduceIte, gueCoeff, ite_mul, zero_mul]
    rw [Finset.sum_eq_add (i, j) (j, i) hpair.symm]
    · simp only [↓reduceIte, hpair, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
      ring
    · intro p _ ⟨hne1, hne2⟩
      simp [hne1, hne2]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [↓reduceIte, gueCoeff, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ]
  · have hne : i ≠ j := hji.ne'
    have hnlt : ¬ i < j := hji.not_gt
    have hpair : (i, j) ≠ (j, i) := fun h ↦ hne (Prod.mk.inj h).1
    simp only [hne, hnlt, ↓reduceIte, gueCoeff, ite_mul, zero_mul]
    rw [Finset.sum_eq_add (j, i) (i, j) hpair.symm]
    · simp only [↓reduceIte, hpair, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
      ring
    · intro p _ ⟨hne1, hne2⟩
      simp [hne1, hne2]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_gueCoeff_mul_gueCoeff {N : ℕ} (i j k l : Fin N) :
    (∑ p : Fin N × Fin N, gueCoeff i j p * gueCoeff k l p) =
      if i = l ∧ j = k then (1 : ℂ) else 0 := by
  have hs2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hne1 : i ≠ j := hij.ne
    have hpair : (j, i) ≠ (i, j) := fun h ↦ hne1 (Prod.mk.inj h).2
    have hsum : (∑ p : Fin N × Fin N, gueCoeff i j p * gueCoeff k l p) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * gueCoeff k l (i, j) +
          (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * gueCoeff k l (j, i) := by
      rw [Finset.sum_eq_add (i, j) (j, i) hpair.symm]
      · simp [gueCoeff, hne1, hij, hpair]
      · intro p _ ⟨hp1, hp2⟩
        simp [gueCoeff, hne1, hij, hp1, hp2]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · have hne2 : k ≠ l := hkl.ne
      have himp : ¬ (i = l ∧ j = k) := by rintro ⟨rfl, rfl⟩; exact lt_asymm hij hkl
      simp only [gueCoeff, hne2, hkl, ↓reduceIte, ite_eq_right_iff.mpr (fun h ↦ absurd h himp)]
      by_cases hk1 : (i, j) = (k, l)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk1
        simp only [↓reduceIte, hpair]
        calc _ = (1 + Complex.I ^ 2) * ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) := by ring
          _ = 0 := by rw [Complex.I_sq]; norm_num
      · have hk2 : (j, i) ≠ (k, l) := fun h ↦ by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact lt_asymm hij hkl
        have hk3 : (i, j) ≠ (l, k) := fun h ↦ by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact lt_asymm hij hkl
        have hk4 : (j, i) ≠ (l, k) := fun h ↦ hk1 (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
        simp [hk1, hk2, hk3, hk4]
    · have himp : ¬ (i = k ∧ j = k) := by rintro ⟨rfl, rfl⟩; exact hij.false
      have hne_ij : (i, j) ≠ (k, k) := fun h ↦ by
        have h' := Prod.mk.inj h; exact hne1 (h'.1.trans h'.2.symm)
      have hne_ji : (j, i) ≠ (k, k) := fun h ↦ by
        have h' := Prod.mk.inj h; exact hne1 (h'.2.trans h'.1.symm)
      simp [gueCoeff, himp, hne_ij, hne_ji]
    · have hne2 : k ≠ l := hlk.ne'
      have hnlt : ¬ k < l := hlk.not_gt
      simp only [gueCoeff, hne2, hnlt, ↓reduceIte]
      by_cases hmatch : i = l ∧ j = k
      · obtain ⟨rfl, rfl⟩ := hmatch
        simp only [↓reduceIte, hpair, and_self]
        calc _ = (1 - Complex.I ^ 2) * ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) := by ring
          _ = 1 := by rw [Complex.I_sq, hs2]; norm_num
      · have hk1 : (i, j) ≠ (l, k) := fun h ↦ hmatch (Prod.mk.inj h)
        have hk2 : (i, j) ≠ (k, l) := fun h ↦ by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact lt_asymm hij hlk
        have hk3 : (j, i) ≠ (l, k) := fun h ↦ by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact lt_asymm hij hlk
        have hk4 : (j, i) ≠ (k, l) := fun h ↦ hmatch ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩
        simp [hmatch, hk1, hk2, hk3, hk4]
  · have hsum : (∑ p : Fin N × Fin N, gueCoeff i i p * gueCoeff k l p) = gueCoeff k l (i, i) := by
      rw [Finset.sum_eq_single (i, i)]
      · simp [gueCoeff]
      · intro p _ hp; simp [gueCoeff, hp]
      · simp
    rw [hsum]
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · have hne : k ≠ l := hkl.ne
      have himp : ¬ (i = l ∧ i = k) := by rintro ⟨rfl, rfl⟩; exact hne rfl
      have h1 : (i, i) ≠ (k, l) := fun h ↦ hne ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2)
      have h2 : (i, i) ≠ (l, k) := fun h ↦ hne ((Prod.mk.inj h).2.symm.trans (Prod.mk.inj h).1)
      simp [gueCoeff, hne, hkl, h1, h2, himp]
    · simp only [gueCoeff, ↓reduceIte, Prod.mk.injEq, and_self]
    · have hne : k ≠ l := hlk.ne'
      have hnlt : ¬ k < l := hlk.not_gt
      have himp : ¬ (i = l ∧ i = k) := by rintro ⟨rfl, rfl⟩; exact hne rfl
      have h1 : (i, i) ≠ (l, k) := fun h ↦ hne ((Prod.mk.inj h).2.symm.trans (Prod.mk.inj h).1)
      have h2 : (i, i) ≠ (k, l) := fun h ↦ hne ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2)
      simp [gueCoeff, hne, hnlt, h1, h2, himp]
  · have hne1 : i ≠ j := hji.ne'
    have hnlt1 : ¬ i < j := hji.not_gt
    have hpair : (i, j) ≠ (j, i) := fun h ↦ hne1 (Prod.mk.inj h).1
    have hsum : (∑ p : Fin N × Fin N, gueCoeff i j p * gueCoeff k l p) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * gueCoeff k l (j, i) +
          (-Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * gueCoeff k l (i, j) := by
      rw [Finset.sum_eq_add (j, i) (i, j) hpair.symm]
      · simp [gueCoeff, hne1, hnlt1, hpair]
      · intro p _ ⟨hp1, hp2⟩
        simp [gueCoeff, hne1, hnlt1, hp1, hp2]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · have hne2 : k ≠ l := hkl.ne
      simp only [gueCoeff, hne2, hkl, ↓reduceIte]
      by_cases hmatch : i = l ∧ j = k
      · obtain ⟨rfl, rfl⟩ := hmatch
        simp only [↓reduceIte, and_self, ite_eq_right_iff.mpr fun h ↦ absurd h hpair]
        calc _ = (1 - Complex.I ^ 2) * ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) := by ring
          _ = 1 := by rw [Complex.I_sq, hs2]; norm_num
      · have hk1 : (j, i) ≠ (k, l) := fun h ↦ hmatch ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩
        have hk2 : (j, i) ≠ (l, k) := fun h ↦ by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact lt_asymm hji hkl
        have hk3 : (i, j) ≠ (k, l) := fun h ↦ by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact lt_asymm hji hkl
        have hk4 : (i, j) ≠ (l, k) := fun h ↦ hmatch (Prod.mk.inj h)
        simp [hmatch, hk1, hk2, hk3, hk4]
    · have himp : ¬ (i = k ∧ j = k) := by rintro ⟨rfl, rfl⟩; exact hji.false
      have hne_ji : (j, i) ≠ (k, k) := fun h ↦ hne1 ((Prod.mk.inj h).2.trans (Prod.mk.inj h).1.symm)
      have hne_ij : (i, j) ≠ (k, k) := fun h ↦ hne1 ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm)
      simp [gueCoeff, himp, hne_ji, hne_ij]
    · have hne2 : k ≠ l := hlk.ne'
      have hnlt2 : ¬ k < l := hlk.not_gt
      have himp : ¬ (i = l ∧ j = k) := by rintro ⟨rfl, rfl⟩; exact lt_asymm hji hlk
      simp only [gueCoeff, hne2, hnlt2, ↓reduceIte, ite_eq_right_iff.mpr (fun h ↦ absurd h himp)]
      by_cases hk1 : (j, i) = (l, k)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk1
        simp only [↓reduceIte, ite_eq_right_iff.mpr fun h ↦ absurd h hpair]
        calc _ = (1 + Complex.I ^ 2) * ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) := by ring
          _ = 0 := by rw [Complex.I_sq]; norm_num
      · have hk2 : (j, i) ≠ (k, l) := fun h ↦ by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact lt_asymm hji hlk
        have hk3 : (i, j) ≠ (l, k) := fun h ↦ by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact lt_asymm hji hlk
        have hk4 : (i, j) ≠ (k, l) := fun h ↦ hk1 (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
        simp [hk1, hk2, hk3, hk4]

private lemma continuous_gueMat_apply {N : ℕ} (i j : Fin N) :
    Continuous (fun g : Fin N × Fin N → ℝ ↦ gueMat g i j) := by
  simp_rw [gueMat_eq_sum_gueCoeff]
  exact continuous_finset_sum' Finset.univ _ fun p _ ↦
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply p))

/-- Any finite product of `gueMat` entries is integrable under `gaussianMatrixMeasure N`. -/
theorem integrable_prod_gueMat {N d : ℕ} (a b : Fin d → Fin N) :
    Integrable (fun g : Fin N × Fin N → ℝ ↦ ∏ r : Fin d, gueMat g (a r) (b r))
      (gaussianMatrixMeasure N) := by
  classical
  let e := Fintype.equivFin (Fin N × Fin N)
  let c : Fin d → Fin (Fintype.card (Fin N × Fin N)) → ℂ :=
    fun r q ↦ gueCoeff (a r) (b r) (e.symm q)
  have hf_meas : AEStronglyMeasurable
      (fun g : Fin N × Fin N → ℝ ↦ ∏ r : Fin d, gueMat g (a r) (b r))
      ((stdRealGaussianPi (Fintype.card (Fin N × Fin N))).map
        (fun g ↦ fun p ↦ g (Fintype.equivFin (Fin N × Fin N) p))) :=
    (continuous_finset_prod' Finset.univ _ fun r _ ↦
      continuous_gueMat_apply (a r) (b r)).aestronglyMeasurable
  have hg_meas : AEMeasurable
      (fun g : Fin (Fintype.card (Fin N × Fin N)) → ℝ ↦
        fun p ↦ g (Fintype.equivFin (Fin N × Fin N) p))
      (stdRealGaussianPi (Fintype.card (Fin N × Fin N))) :=
    (continuous_pi fun p ↦
      continuous_apply (Fintype.equivFin (Fin N × Fin N) p)).measurable.aemeasurable
  rw [gaussianMatrixMeasure_def, ← map_equivFin_stdRealGaussianPi (Fin N × Fin N),
    integrable_map_measure hf_meas hg_meas]
  refine (integrable_prod_finset_linForm_stdRealGaussianPi Finset.univ c).congr
    (ae_of_all _ fun g ↦ ?_)
  dsimp only [Function.comp_def]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [gueMat_eq_sum_gueCoeff]
  exact (Fintype.sum_equiv e _ (fun q ↦ c r q * (g q : ℂ)) fun p ↦ by simp [c, e]).symm

/-- **GUE Wick contraction theorem**: for all `N, d : ℕ` and index tuples `a, b : Fin d → Fin N`,
the expectation of `∏ r : Fin d, gueMat g (a r) (b r)` under `gaussianMatrixMeasure N` equals
the sum over fixed-point-free involutions `τ : FPFI d` of the ribbon-contraction indicators
`a r = b (τ r) ∧ b r = a (τ r)`. -/
theorem integral_prod_gueMat {N d : ℕ} (a b : Fin d → Fin N) :
    ∫ g : Fin N × Fin N → ℝ, (∏ r : Fin d, gueMat g (a r) (b r))
        ∂(gaussianMatrixMeasure N) =
      ∑ τ : FPFI d, ∏ r : Fin d,
        if r < τ.1 r then (if a r = b (τ.1 r) ∧ b r = a (τ.1 r) then (1 : ℂ) else 0) else 1 := by
  classical
  let e := Fintype.equivFin (Fin N × Fin N)
  let c : Fin d → Fin (Fintype.card (Fin N × Fin N)) → ℂ :=
    fun r q ↦ gueCoeff (a r) (b r) (e.symm q)
  have hf_meas : AEStronglyMeasurable
      (fun g : Fin N × Fin N → ℝ ↦ ∏ r : Fin d, gueMat g (a r) (b r))
      ((stdRealGaussianPi (Fintype.card (Fin N × Fin N))).map
        (fun g ↦ fun p ↦ g (Fintype.equivFin (Fin N × Fin N) p))) :=
    (continuous_finset_prod' Finset.univ _ fun r _ ↦
      continuous_gueMat_apply (a r) (b r)).aestronglyMeasurable
  have hg_meas : AEMeasurable
      (fun g : Fin (Fintype.card (Fin N × Fin N)) → ℝ ↦
        fun p ↦ g (Fintype.equivFin (Fin N × Fin N) p))
      (stdRealGaussianPi (Fintype.card (Fin N × Fin N))) :=
    (continuous_pi fun p ↦
      continuous_apply (Fintype.equivFin (Fin N × Fin N) p)).measurable.aemeasurable
  have hlhs :
      ∫ g : Fin N × Fin N → ℝ, (∏ r : Fin d, gueMat g (a r) (b r))
          ∂(gaussianMatrixMeasure N) =
        ∫ g : Fin (Fintype.card (Fin N × Fin N)) → ℝ,
          (∏ r ∈ (Finset.univ : Finset (Fin d)),
            ∑ q : Fin (Fintype.card (Fin N × Fin N)), c r q * (g q : ℂ))
          ∂(stdRealGaussianPi (Fintype.card (Fin N × Fin N))) := by
    rw [gaussianMatrixMeasure_def, ← map_equivFin_stdRealGaussianPi (Fin N × Fin N),
      integral_map hg_meas hf_meas]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [gueMat_eq_sum_gueCoeff]
    exact Fintype.sum_equiv e _ (fun q ↦ c r q * (g q : ℂ)) fun p ↦ by simp [c, e]
  rw [hlhs, integral_prod_finset_linForm_stdRealGaussianPi Finset.univ c]
  have hcov : ∀ r s : Fin d,
      pairCov c r s = if a r = b s ∧ b r = a s then (1 : ℂ) else 0 := fun r s ↦ by
    rw [pairCov_apply]
    have hsum := Fintype.sum_equiv e.symm (fun q ↦ c r q * c s q)
      (fun p ↦ gueCoeff (a r) (b r) p * gueCoeff (a s) (b s) p) fun _ ↦ rfl
    rw [hsum, sum_gueCoeff_mul_gueCoeff]
  have hrhs : (∑ τ : FPFI d, ∏ r : Fin d,
      if r < τ.1 r then (if a r = b (τ.1 r) ∧ b r = a (τ.1 r) then (1 : ℂ) else 0) else 1) =
      ∑ τ : FPFI d, ∏ B ∈ (fpfiEquivIsPairing d τ).1.parts, pairBlockWeight (pairCov c) B := by
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [prod_parts_fpfiEquivIsPairing (pairCov c) (pairCov_comm c) τ]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    by_cases hlt : r < τ.1 r
    · simp only [hlt, ↓reduceIte, hcov]
    · simp only [hlt, ↓reduceIte]
  rw [hrhs]
  refine Finset.sum_bij (fun P hP ↦ (fpfiEquivIsPairing d).symm ⟨P, (Finset.mem_filter.mp hP).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun P₁ hP₁ P₂ hP₂ h ↦ congrArg Subtype.val ((fpfiEquivIsPairing d).symm.injective h))
    (fun τ _ ↦ ⟨(fpfiEquivIsPairing d τ).1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (fpfiEquivIsPairing d τ).2⟩, by simp⟩)
    (fun P hP ↦ ?_)
  rw [(fpfiEquivIsPairing d).apply_symm_apply ⟨P, (Finset.mem_filter.mp hP).2⟩]

/-- Odd-order products of `gueMat` entries have expectation zero under
`gaussianMatrixMeasure N`. -/
theorem integral_prod_gueMat_of_odd {N d : ℕ} (hd : Odd d) (a b : Fin d → Fin N) :
    ∫ g : Fin N × Fin N → ℝ, (∏ r : Fin d, gueMat g (a r) (b r))
        ∂(gaussianMatrixMeasure N) = 0 := by
  have : IsEmpty (FPFI d) := isEmpty_fpfi_of_odd hd
  rw [integral_prod_gueMat, @Finset.univ_eq_empty (FPFI d) _ this, Finset.sum_empty]

/-- Exact 2-point GUE covariance: `𝔼[gueMat g i j * gueMat g k l] = δ_{il} δ_{jk}`. -/
@[simp] theorem integral_gueMat_mul_gueMat (N : ℕ) (i j k l : Fin N) :
    ∫ g : Fin N × Fin N → ℝ, gueMat g i j * gueMat g k l ∂(gaussianMatrixMeasure N) =
      if i = l ∧ j = k then (1 : ℂ) else 0 := by
  let a : Fin 2 → Fin N := ![i, k]
  let b : Fin 2 → Fin N := ![j, l]
  have hprod : (fun g : Fin N × Fin N → ℝ ↦ gueMat g i j * gueMat g k l) =
      fun g ↦ ∏ r : Fin 2, gueMat g (a r) (b r) := by
    ext g; simp [a, b, Fin.prod_univ_two]
  rw [hprod, integral_prod_gueMat]
  let τ₀ : FPFI 2 := ⟨Equiv.swap 0 1, by ext r; fin_cases r <;> simp, by
    intro r; fin_cases r <;> decide⟩
  have huniq : (Finset.univ : Finset (FPFI 2)) = {τ₀} := by
    ext τ
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext r
    have h0 : τ.1 0 = 1 := by
      have hne := fpfi_ne_self τ 0
      rcases Fin.exists_fin_two.mp ⟨τ.1 0, rfl⟩ with h | h
      · exact absurd h hne
      · exact h
    have h1 : τ.1 1 = 0 := by
      have hne := fpfi_ne_self τ 1
      rcases Fin.exists_fin_two.mp ⟨τ.1 1, rfl⟩ with h | h
      · exact h
      · exact absurd h hne
    fin_cases r <;> simp [τ₀, h0, h1]
  rw [huniq, Finset.sum_singleton, Fin.prod_univ_two]
  have hlt : (0 : Fin 2) < τ₀.1 0 := by simp [τ₀]
  have hnlt : ¬ (1 : Fin 2) < τ₀.1 1 := by simp [τ₀]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnlt), mul_one]
  simp [τ₀, a, b]

end GUEWick

/-! ### 5. Proper complex Gaussian and complex Ginibre matrix Wick theorems -/

section ComplexWick

private def cpxZWeight {ι : Type*} [DecidableEq ι] (i : ι) : ι ⊕ ι → ℂ
  | Sum.inl k => if k = i then 1 else 0
  | Sum.inr k => if k = i then Complex.I else 0

private def cpxStarWeight {ι : Type*} [DecidableEq ι] (j : ι) : ι ⊕ ι → ℂ
  | Sum.inl k => if k = j then 1 else 0
  | Sum.inr k => if k = j then -Complex.I else 0

private lemma sum_cpxZWeight_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    (∑ a : ι ⊕ ι, cpxZWeight i a * (x a : ℂ)) =
      ((x (Sum.inl i) : ℝ) : ℂ) + Complex.I * ((x (Sum.inr i) : ℝ) : ℂ) := by
  simp [cpxZWeight, Fintype.sum_sum_type, mul_comm Complex.I]

private lemma sum_cpxStarWeight_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι)
    (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    (∑ a : ι ⊕ ι, cpxStarWeight j a * (x a : ℂ)) =
      ((x (Sum.inl j) : ℝ) : ℂ) - Complex.I * ((x (Sum.inr j) : ℝ) : ℂ) := by
  simp [cpxStarWeight, Fintype.sum_sum_type, sub_eq_add_neg, mul_comm Complex.I]

private lemma complexGaussianRealCovariance_one_inl_inl {ι : Type*} [DecidableEq ι]
    (i j : ι) :
    (TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix ι ι ℂ) (Sum.inl i) (Sum.inl j) :
        ℂ) = if i = j then (1 / 2 : ℂ) else 0 := by
  rw [TauCeti.Probability.complexGaussianRealCovariance_inl_inl, Matrix.one_apply]
  by_cases h : i = j <;> simp [h]

private lemma complexGaussianRealCovariance_one_inl_inr {ι : Type*} [DecidableEq ι]
    (i j : ι) :
    (TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix ι ι ℂ) (Sum.inl i) (Sum.inr j) :
        ℂ) = 0 := by
  rw [TauCeti.Probability.complexGaussianRealCovariance_inl_inr, Matrix.one_apply]
  by_cases h : i = j <;> simp [h]

private lemma complexGaussianRealCovariance_one_inr_inl {ι : Type*} [DecidableEq ι]
    (i j : ι) :
    (TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix ι ι ℂ) (Sum.inr i) (Sum.inl j) :
        ℂ) = 0 := by
  rw [TauCeti.Probability.complexGaussianRealCovariance_inr_inl, Matrix.one_apply]
  by_cases h : i = j <;> simp [h]

private lemma complexGaussianRealCovariance_one_inr_inr {ι : Type*} [DecidableEq ι]
    (i j : ι) :
    (TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix ι ι ℂ) (Sum.inr i) (Sum.inr j) :
        ℂ) = if i = j then (1 / 2 : ℂ) else 0 := by
  rw [TauCeti.Probability.complexGaussianRealCovariance_inr_inr, Matrix.one_apply]
  by_cases h : i = j <;> simp [h]

private lemma cov_cpxZ_cpxZ {ι : Type*} [Fintype ι] [DecidableEq ι] (i₁ i₂ : ι) :
    (∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, cpxZWeight i₁ a *
        (TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix ι ι ℂ) a b : ℂ) *
        cpxZWeight i₂ b) = 0 := by
  simp only [Fintype.sum_sum_type, complexGaussianRealCovariance_one_inl_inl,
    complexGaussianRealCovariance_one_inl_inr, complexGaussianRealCovariance_one_inr_inl,
    complexGaussianRealCovariance_one_inr_inr, cpxZWeight]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, add_zero, zero_add,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
  by_cases h : i₁ = i₂
  · subst h
    simp only [↓reduceIte]
    calc _ = (1 + Complex.I ^ 2) / 2 := by ring
      _ = 0 := by rw [Complex.I_sq]; ring
  · simp [Ne.symm h]

private lemma cov_cpxStar_cpxStar {ι : Type*} [Fintype ι] [DecidableEq ι] (j₁ j₂ : ι) :
    (∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, cpxStarWeight j₁ a *
        (TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix ι ι ℂ) a b : ℂ) *
        cpxStarWeight j₂ b) = 0 := by
  simp only [Fintype.sum_sum_type, complexGaussianRealCovariance_one_inl_inl,
    complexGaussianRealCovariance_one_inl_inr, complexGaussianRealCovariance_one_inr_inl,
    complexGaussianRealCovariance_one_inr_inr, cpxStarWeight]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, add_zero, zero_add,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
  by_cases h : j₁ = j₂
  · subst h
    simp only [↓reduceIte]
    calc _ = (1 + Complex.I ^ 2) / 2 := by ring
      _ = 0 := by rw [Complex.I_sq]; ring
  · simp [Ne.symm h]

private lemma cov_cpxZ_cpxStar {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, cpxZWeight i a *
        (TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix ι ι ℂ) a b : ℂ) *
        cpxStarWeight j b) = if i = j then 1 else 0 := by
  simp only [Fintype.sum_sum_type, complexGaussianRealCovariance_one_inl_inl,
    complexGaussianRealCovariance_one_inl_inr, complexGaussianRealCovariance_one_inr_inl,
    complexGaussianRealCovariance_one_inr_inr, cpxZWeight, cpxStarWeight]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, add_zero, zero_add,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte]
    calc _ = (1 - Complex.I ^ 2) / 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  · simp [h, Ne.symm h]

private lemma prod_pairBlockWeight_bipartite_eq_zero {d₁ d₂ : ℕ}
    (M : Fin d₁ → Fin d₂ → ℂ) {P : Finpartition (Finset.univ : Finset (Fin d₁ ⊕ Fin d₂))}
    (hP : P.IsPairing)
    (hnot : ¬ ∀ B ∈ P.parts, ∃ r : Fin d₁, ∃ s : Fin d₂, B = {Sum.inl r, Sum.inr s}) :
    let K : (Fin d₁ ⊕ Fin d₂) → (Fin d₁ ⊕ Fin d₂) → ℂ := Sum.elim
      (fun r ↦ Sum.elim (fun _ ↦ 0) (fun s ↦ M r s))
      (fun s ↦ Sum.elim (fun r ↦ M r s) (fun _ ↦ 0))
    ∏ B ∈ P.parts, pairBlockWeight K B = 0 := by
  classical
  intro K
  have hKsym : ∀ x y : Fin d₁ ⊕ Fin d₂, K x y = K y x := fun x y ↦ by
    rcases x with r | s <;> rcases y with r' | s' <;> simp [K]
  push Not at hnot
  obtain ⟨B, hB, hBnot⟩ := hnot
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finpartition.isPairing_iff.mp hP B hB)
  refine Finset.prod_eq_zero hB ?_
  rw [pairBlockWeight_pair huv (hKsym u v)]
  cases u with
  | inl r =>
    cases v with
    | inl r' => simp [K]
    | inr s => exact (hBnot r s rfl).elim
  | inr s =>
    cases v with
    | inl r => exact (hBnot r s (Finset.pair_comm _ _)).elim
    | inr s' => simp [K]

private lemma bipartite_cross_existsUnique_partner {d₁ d₂ : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin d₁ ⊕ Fin d₂))}
    (hcross : ∀ B ∈ P.parts, ∃ r : Fin d₁, ∃ s : Fin d₂, B = {Sum.inl r, Sum.inr s})
    (r : Fin d₁) :
    ∃! s : Fin d₂, ({Sum.inl r, Sum.inr s} : Finset (Fin d₁ ⊕ Fin d₂)) ∈ P.parts := by
  obtain ⟨B, hB, hrB⟩ := P.exists_mem (Finset.mem_univ (Sum.inl r))
  obtain ⟨r', s, rfl⟩ := hcross B hB
  have hrr' : r = r' := by simpa using hrB
  refine ⟨s, by simpa [hrr'] using hB, fun s' hs' ↦ ?_⟩
  have heq := P.eq_of_mem_parts hs' (by simpa [hrr'] using hB)
    (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
  have hs'_mem : (Sum.inr s' : Fin d₁ ⊕ Fin d₂) ∈
      ({Sum.inl r, Sum.inr s} : Finset (Fin d₁ ⊕ Fin d₂)) := heq ▸ by simp
  simpa using hs'_mem

private lemma bipartite_cross_bijective {d₁ d₂ : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin d₁ ⊕ Fin d₂))}
    (hcross : ∀ B ∈ P.parts, ∃ r : Fin d₁, ∃ s : Fin d₂, B = {Sum.inl r, Sum.inr s}) :
    Function.Bijective
      (fun r : Fin d₁ ↦ (bipartite_cross_existsUnique_partner hcross r).choose) := by
  refine ⟨fun r₁ r₂ hEq ↦ ?_, fun s ↦ ?_⟩
  · have h1 := (bipartite_cross_existsUnique_partner hcross r₁).choose_spec.1
    have h2 := (bipartite_cross_existsUnique_partner hcross r₂).choose_spec.1
    dsimp only at hEq
    rw [← hEq] at h2
    have heq := P.eq_of_mem_parts h1 h2
      (a := Sum.inr (bipartite_cross_existsUnique_partner hcross r₁).choose) (by simp) (by simp)
    have hr1 : (Sum.inl r₁ : Fin d₁ ⊕ Fin d₂) ∈
        ({Sum.inl r₂, Sum.inr (bipartite_cross_existsUnique_partner hcross r₁).choose} :
          Finset (Fin d₁ ⊕ Fin d₂)) := heq ▸ by simp
    simpa using hr1
  · obtain ⟨B, hB, hsB⟩ := P.exists_mem (Finset.mem_univ (Sum.inr s))
    obtain ⟨r, s', rfl⟩ := hcross B hB
    have hss' : s = s' := by simpa using hsB
    exact ⟨r, ((bipartite_cross_existsUnique_partner hcross r).choose_spec.2
      s (by simpa [hss'] using hB)).symm⟩

private def finpartitionOfPermBipartite {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    Finpartition (Finset.univ : Finset (Fin d ⊕ Fin d)) where
  parts := Finset.univ.image fun r : Fin d ↦ ({Sum.inl r, Sum.inr (σ r)} : Finset (Fin d ⊕ Fin d))
  supIndep := by
    classical
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro B₁ hB₁ B₂ hB₂ hne
    dsimp only [Function.onFun, id_eq]
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp hB₂
    have hr : r₁ ≠ r₂ := fun h ↦ hne (by subst h; rfl)
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
    rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h
    · exact hr (Sum.inl.inj h)
    · exact Sum.inl_ne_inr h
    · exact Sum.inr_ne_inl h
    · exact hr (σ.injective (Sum.inr.inj h))
  sup_parts := by
    ext z
    simp only [Finset.mem_sup, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
    cases z with
    | inl r => exact ⟨_, ⟨r, rfl⟩, by simp⟩
    | inr s => exact ⟨_, ⟨σ.symm s, rfl⟩, by simp⟩
  bot_notMem := by simp [Finset.bot_eq_empty]

private lemma integral_prod_mul_prod_star_properComplexGaussianMeasure_aux {ι : Type*}
    [Fintype ι] [DecidableEq ι] {d₁ d₂ : ℕ} (u : Fin d₁ → ι) (v : Fin d₂ → ι) :
    let S := TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix ι ι ℂ)
    let w : Fin d₁ ⊕ Fin d₂ → ι ⊕ ι → ℂ := Sum.elim (fun r ↦ cpxZWeight (u r))
      (fun s ↦ cpxStarWeight (v s))
    ∫ z : ι → ℂ, (∏ r : Fin d₁, z (u r)) * (∏ s : Fin d₂, star (z (v s)))
        ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) =
      ∫ x : EuclideanSpace ℝ (ι ⊕ ι),
        (∏ k ∈ (Finset.univ : Finset (Fin d₁ ⊕ Fin d₂)), ∑ a : ι ⊕ ι, w k a * (x a : ℂ))
        ∂(multivariateGaussian 0 S) := by
  intro S w
  rw [TauCeti.Probability.properComplexGaussianMeasure_def, map_zero,
    integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [Function.comp_apply]
  change (∏ r : Fin d₁, (complexToRealEuclidean ι).symm x (u r)) *
      (∏ s : Fin d₂, star ((complexToRealEuclidean ι).symm x (v s))) =
    ∏ k : Fin d₁ ⊕ Fin d₂, ∑ a : ι ⊕ ι, w k a * (x a : ℂ)
  rw [Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hzx : ((complexToRealEuclidean ι).symm x) (u r) =
        ((x (Sum.inl (u r)) : ℝ) : ℂ) + Complex.I * ((x (Sum.inr (u r)) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [hzx, ← sum_cpxZWeight_apply]
    rfl
  · refine Finset.prod_congr rfl fun s _ ↦ ?_
    have hzx : star (((complexToRealEuclidean ι).symm x) (v s)) =
        ((x (Sum.inl (v s)) : ℝ) : ℂ) - Complex.I * ((x (Sum.inr (v s)) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [hzx, ← sum_cpxStarWeight_apply]
    rfl

/-- Any bipartite product of `z (u r)` and `star (z (v s))` is integrable under
`properComplexGaussianMeasure (0 : ι → ℂ) 1`. -/
theorem integrable_prod_mul_prod_star_properComplexGaussianMeasure {ι : Type*} [Fintype ι]
    [DecidableEq ι] {d₁ d₂ : ℕ} (u : Fin d₁ → ι) (v : Fin d₂ → ι) :
    Integrable (fun z : ι → ℂ ↦ (∏ r : Fin d₁, z (u r)) * (∏ s : Fin d₂, star (z (v s))))
      (properComplexGaussianMeasure (0 : ι → ℂ) 1) := by
  let S := TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix ι ι ℂ)
  let w : Fin d₁ ⊕ Fin d₂ → ι ⊕ ι → ℂ := Sum.elim (fun r ↦ cpxZWeight (u r))
    (fun s ↦ cpxStarWeight (v s))
  rw [TauCeti.Probability.properComplexGaussianMeasure_def, map_zero,
    integrable_map_measure (by fun_prop) (by fun_prop)]
  refine (integrable_prod_linear_multivariateGaussian_zero S Finset.univ w).congr
    (ae_of_all _ fun x ↦ ?_)
  dsimp only [Function.comp_def]
  change (∏ k : Fin d₁ ⊕ Fin d₂, ∑ a : ι ⊕ ι, w k a * (x a : ℂ)) =
    (∏ r : Fin d₁, (complexToRealEuclidean ι).symm x (u r)) *
      (∏ s : Fin d₂, star ((complexToRealEuclidean ι).symm x (v s)))
  rw [Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hzx : ((complexToRealEuclidean ι).symm x) (u r) =
        ((x (Sum.inl (u r)) : ℝ) : ℂ) + Complex.I * ((x (Sum.inr (u r)) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [hzx, ← sum_cpxZWeight_apply]
    rfl
  · refine Finset.prod_congr rfl fun s _ ↦ ?_
    have hzx : star (((complexToRealEuclidean ι).symm x) (v s)) =
        ((x (Sum.inl (v s)) : ℝ) : ℂ) - Complex.I * ((x (Sum.inr (v s)) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [hzx, ← sum_cpxStarWeight_apply]
    rfl

/-- Bipartite complex Gaussian Wick vanishing when the counts of `z` and `star z` factors
differ. -/
theorem integral_prod_mul_prod_star_properComplexGaussianMeasure_of_ne {ι : Type*} [Fintype ι]
    [DecidableEq ι] {d₁ d₂ : ℕ} (hne : d₁ ≠ d₂) (u : Fin d₁ → ι) (v : Fin d₂ → ι) :
    ∫ z : ι → ℂ, (∏ r : Fin d₁, z (u r)) * (∏ s : Fin d₂, star (z (v s)))
        ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) = 0 := by
  classical
  let S := TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix ι ι ℂ)
  have hS : S.PosSemidef :=
    (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff _).mpr
      Matrix.PosDef.one.posSemidef
  let w : Fin d₁ ⊕ Fin d₂ → ι ⊕ ι → ℂ := Sum.elim (fun r ↦ cpxZWeight (u r))
    (fun s ↦ cpxStarWeight (v s))
  let M : Fin d₁ → Fin d₂ → ℂ := fun r s ↦ if u r = v s then 1 else 0
  let K : (Fin d₁ ⊕ Fin d₂) → (Fin d₁ ⊕ Fin d₂) → ℂ := Sum.elim
    (fun r ↦ Sum.elim (fun _ ↦ 0) (fun s ↦ M r s))
    (fun s ↦ Sum.elim (fun r ↦ M r s) (fun _ ↦ 0))
  rw [integral_prod_mul_prod_star_properComplexGaussianMeasure_aux u v,
    integral_prod_linear_multivariateGaussian_zero hS Finset.univ w]
  refine Finset.sum_eq_zero fun P hP ↦ ?_
  have hP' : P.IsPairing := (Finset.mem_filter.mp hP).2
  have hKeq : ∀ x y : Fin d₁ ⊕ Fin d₂,
      (∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, w x a * (S a b : ℂ) * w y b) = K x y := fun x y ↦ by
    rcases x with r | s <;> rcases y with r' | s'
    · exact cov_cpxZ_cpxZ (u r) (u r')
    · exact cov_cpxZ_cpxStar (u r) (v s')
    · have hcomm : (∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι,
          cpxStarWeight (v s) a * (S a b : ℂ) * cpxZWeight (u r') b) =
          ∑ b : ι ⊕ ι, ∑ a : ι ⊕ ι,
          cpxZWeight (u r') b * (S b a : ℂ) * cpxStarWeight (v s) a := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        have hSsym := hS.isHermitian.apply a b
        simp only [star_trivial] at hSsym
        rw [hSsym]; ring
      rw [show w (Sum.inr s) = cpxStarWeight (v s) from rfl,
        show w (Sum.inl r') = cpxZWeight (u r') from rfl, hcomm, cov_cpxZ_cpxStar]
      simp [K, M]
    · exact cov_cpxStar_cpxStar (v s) (v s')
  rw [prod_pairBlockWeight_congr (K₂ := K) fun x _ y _ _ ↦ hKeq x y]
  by_cases hcross : ∀ B ∈ P.parts, ∃ r : Fin d₁, ∃ s : Fin d₂, B = {Sum.inl r, Sum.inr s}
  · exact (hne (by simpa using Fintype.card_of_bijective (bipartite_cross_bijective hcross))).elim
  · exact prod_pairBlockWeight_bipartite_eq_zero M hP' hcross

/-- **Complex Gaussian Wick Theorem**: for `properComplexGaussianMeasure (0 : ι → ℂ) 1`,
`𝔼[∏ r, z (u r) * ∏ r, star (z (v r))] = ∑ σ : Perm (Fin d), ∏ r, δ_{u r, v (σ r)}`. -/
theorem integral_prod_mul_prod_star_properComplexGaussianMeasure {ι : Type*} [Fintype ι]
    [DecidableEq ι] {d : ℕ} (u v : Fin d → ι) :
    ∫ z : ι → ℂ, (∏ r : Fin d, z (u r)) * (∏ r : Fin d, star (z (v r)))
        ∂(properComplexGaussianMeasure (0 : ι → ℂ) 1) =
      ∑ σ : Equiv.Perm (Fin d), ∏ r : Fin d, if u r = v (σ r) then (1 : ℂ) else 0 := by
  classical
  let S := TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix ι ι ℂ)
  have hS : S.PosSemidef :=
    (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff _).mpr
      Matrix.PosDef.one.posSemidef
  let w : Fin d ⊕ Fin d → ι ⊕ ι → ℂ := Sum.elim (fun r ↦ cpxZWeight (u r))
    (fun s ↦ cpxStarWeight (v s))
  let M : Fin d → Fin d → ℂ := fun r s ↦ if u r = v s then 1 else 0
  let K : (Fin d ⊕ Fin d) → (Fin d ⊕ Fin d) → ℂ := Sum.elim
    (fun r ↦ Sum.elim (fun _ ↦ 0) (fun s ↦ M r s))
    (fun s ↦ Sum.elim (fun r ↦ M r s) (fun _ ↦ 0))
  have hKsym : ∀ x y : Fin d ⊕ Fin d, K x y = K y x := fun x y ↦ by
    rcases x with r | s <;> rcases y with r' | s' <;> simp [K]
  rw [integral_prod_mul_prod_star_properComplexGaussianMeasure_aux u v,
    integral_prod_linear_multivariateGaussian_zero hS Finset.univ w]
  let S_cross : Finset (Finpartition (Finset.univ : Finset (Fin d ⊕ Fin d))) :=
    Finset.univ.filter fun P ↦
      P.IsPairing ∧ ∀ B ∈ P.parts, ∃ r : Fin d, ∃ s : Fin d, B = {Sum.inl r, Sum.inr s}
  have hK_rew :
      (∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin d ⊕ Fin d)) ↦
          P.IsPairing),
        ∏ B ∈ P.parts, pairBlockWeight
          (fun x y ↦ ∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι, w x a * (S a b : ℂ) * w y b) B) =
      ∑ P ∈ S_cross, ∏ B ∈ P.parts, pairBlockWeight K B := by
    trans ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin d ⊕ Fin d)) ↦
        P.IsPairing), ∏ B ∈ P.parts, pairBlockWeight K B
    · refine Finset.sum_congr rfl fun P _ ↦ prod_pairBlockWeight_congr fun x _ y _ _ ↦ ?_
      rcases x with r | s <;> rcases y with r' | s'
      · exact cov_cpxZ_cpxZ (u r) (u r')
      · exact cov_cpxZ_cpxStar (u r) (v s')
      · have hcomm : (∑ a : ι ⊕ ι, ∑ b : ι ⊕ ι,
            cpxStarWeight (v s) a * (S a b : ℂ) * cpxZWeight (u r') b) =
            ∑ b : ι ⊕ ι, ∑ a : ι ⊕ ι,
            cpxZWeight (u r') b * (S b a : ℂ) * cpxStarWeight (v s) a := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          have hSsym := hS.isHermitian.apply a b
          simp only [star_trivial] at hSsym
          rw [hSsym]; ring
        rw [show w (Sum.inr s) = cpxStarWeight (v s) from rfl,
          show w (Sum.inl r') = cpxZWeight (u r') from rfl, hcomm, cov_cpxZ_cpxStar]
        simp [K, M]
      · exact cov_cpxStar_cpxStar (v s) (v s')
    · exact (Finset.sum_subset (fun P hP ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hP).2.1⟩)
        fun P hP hnot ↦ prod_pairBlockWeight_bipartite_eq_zero M (Finset.mem_filter.mp hP).2
          fun hc ↦ hnot (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hP).2, hc⟩)).symm
  rw [hK_rew]
  symm
  refine Finset.sum_bij (fun σ _ ↦ finpartitionOfPermBipartite σ) ?_ ?_ ?_ ?_
  · intro σ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finpartition.isPairing_iff.mpr fun B hB ↦ ?_,
      fun B hB ↦ ?_⟩
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hB; exact Finset.card_pair Sum.inl_ne_inr
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hB; exact ⟨r, σ r, rfl⟩
  · intro σ₁ _ σ₂ _ hEq
    ext r
    have hmem : ({Sum.inl r, Sum.inr (σ₁ r)} : Finset (Fin d ⊕ Fin d)) ∈
        (finpartitionOfPermBipartite σ₂).parts :=
      hEq ▸ Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
    obtain ⟨r', _, hpair⟩ := Finset.mem_image.mp hmem
    have hrr' : r' = r := by
      simpa using (hpair ▸ Finset.mem_insert_self _ _ :
        (Sum.inl r' : Fin d ⊕ Fin d) ∈ ({Sum.inl r, Sum.inr (σ₁ r)} : Finset (Fin d ⊕ Fin d)))
    rw [hrr'] at hpair
    have hs : (Sum.inr (σ₂ r) : Fin d ⊕ Fin d) ∈
        ({Sum.inl r, Sum.inr (σ₁ r)} : Finset (Fin d ⊕ Fin d)) := hpair ▸ by simp
    have hval : σ₂ r = σ₁ r := by simpa using hs
    exact congrArg Fin.val hval.symm
  · intro P hP
    obtain ⟨_, _, hcross⟩ := Finset.mem_filter.mp hP
    let f : Fin d → Fin d := fun r ↦ (bipartite_cross_existsUnique_partner hcross r).choose
    have hf_spec : ∀ r : Fin d,
        ({Sum.inl r, Sum.inr (f r)} : Finset (Fin d ⊕ Fin d)) ∈ P.parts :=
      fun r ↦ (bipartite_cross_existsUnique_partner hcross r).choose_spec.1
    let σ : Equiv.Perm (Fin d) := Equiv.ofBijective f (bipartite_cross_bijective hcross)
    refine ⟨σ, Finset.mem_univ _, Finpartition.ext (Finset.ext fun B ↦ ?_)⟩
    simp only [finpartitionOfPermBipartite, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨by rintro ⟨r, rfl⟩; exact hf_spec r, fun hB ↦ ?_⟩
    obtain ⟨r, s, rfl⟩ := hcross B hB
    have hfeq : f r = s := ((bipartite_cross_existsUnique_partner hcross r).choose_spec.2 s hB).symm
    exact ⟨r, by simp [σ, hfeq]⟩
  · intro σ _
    have hinj : Set.InjOn (fun r : Fin d ↦
        ({Sum.inl r, Sum.inr (σ r)} : Finset (Fin d ⊕ Fin d))) (Finset.univ : Finset (Fin d)) :=
      fun r₁ _ r₂ _ hpair ↦ by
        dsimp only at hpair
        simpa using (hpair ▸ Finset.mem_insert_self _ _ :
          (Sum.inl r₁ : Fin d ⊕ Fin d) ∈ ({Sum.inl r₂, Sum.inr (σ r₂)} : Finset (Fin d ⊕ Fin d)))
    change (∏ r : Fin d, M r (σ r)) =
      ∏ B ∈ Finset.univ.image (fun r : Fin d ↦
        ({Sum.inl r, Sum.inr (σ r)} : Finset (Fin d ⊕ Fin d))), pairBlockWeight K B
    rw [Finset.prod_image hinj]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [pairBlockWeight_pair Sum.inl_ne_inr (hKsym _ _)]
    simp [K, M]

/-- Integrability of any bipartite entry monomial under `stdComplexGaussianMatrix M N`. -/
theorem integrable_prod_mul_prod_star_stdComplexGaussianMatrix {M N d₁ d₂ : ℕ}
    (a : Fin d₁ → Fin M) (b : Fin d₁ → Fin N) (c : Fin d₂ → Fin M) (e : Fin d₂ → Fin N) :
    Integrable (fun X : Matrix (Fin M) (Fin N) ℂ ↦
        (∏ r : Fin d₁, X (a r) (b r)) * (∏ s : Fin d₂, star (X (c s) (e s))))
      (stdComplexGaussianMatrix M N) := by
  have hmeas : Measurable (fun X : Matrix (Fin M) (Fin N) ℂ ↦ (Xᴴ).vec) :=
    Measurable.of_eval fun _ ↦ continuous_star.measurable.comp Matrix.measurable_apply
  have hrew : (fun X : Matrix (Fin M) (Fin N) ℂ ↦
      (∏ r : Fin d₁, X (a r) (b r)) * (∏ s : Fin d₂, star (X (c s) (e s)))) =
      (fun z : Fin M × Fin N → ℂ ↦
        (∏ s : Fin d₂, z (c s, e s)) * (∏ r : Fin d₁, star (z (a r, b r)))) ∘
        (fun X : Matrix (Fin M) (Fin N) ℂ ↦ (Xᴴ).vec) := by
    ext X
    dsimp only [Function.comp_apply, Matrix.vec]
    simp only [Matrix.conjTranspose_apply, star_star]
    rw [mul_comm]
  rw [hrew, ← integrable_map_measure (by fun_prop) hmeas.aemeasurable,
    map_vec_conjTranspose_stdComplexGaussianMatrix M N]
  exact integrable_prod_mul_prod_star_properComplexGaussianMeasure
    (fun s ↦ (c s, e s)) (fun r ↦ (a r, b r))

/-- Vanishing of unbalanced bipartite entry expectations under `stdComplexGaussianMatrix M N`. -/
theorem integral_prod_mul_prod_star_stdComplexGaussianMatrix_of_ne {M N d₁ d₂ : ℕ}
    (hne : d₁ ≠ d₂) (a : Fin d₁ → Fin M) (b : Fin d₁ → Fin N)
    (c : Fin d₂ → Fin M) (e : Fin d₂ → Fin N) :
    ∫ X : Matrix (Fin M) (Fin N) ℂ,
        (∏ r : Fin d₁, X (a r) (b r)) * (∏ s : Fin d₂, star (X (c s) (e s)))
        ∂(stdComplexGaussianMatrix M N) = 0 := by
  have hmeas : Measurable (fun X : Matrix (Fin M) (Fin N) ℂ ↦ (Xᴴ).vec) :=
    Measurable.of_eval fun _ ↦ continuous_star.measurable.comp Matrix.measurable_apply
  have hrew : (fun X : Matrix (Fin M) (Fin N) ℂ ↦
      (∏ r : Fin d₁, X (a r) (b r)) * (∏ s : Fin d₂, star (X (c s) (e s)))) =
      (fun z : Fin M × Fin N → ℂ ↦
        (∏ s : Fin d₂, z (c s, e s)) * (∏ r : Fin d₁, star (z (a r, b r)))) ∘
        (fun X : Matrix (Fin M) (Fin N) ℂ ↦ (Xᴴ).vec) := by
    ext X
    dsimp only [Function.comp_apply, Matrix.vec]
    simp only [Matrix.conjTranspose_apply, star_star]
    rw [mul_comm]
  have hf_meas : AEStronglyMeasurable (fun z : Fin M × Fin N → ℂ ↦
      (∏ s : Fin d₂, z (c s, e s)) * (∏ r : Fin d₁, star (z (a r, b r))))
      ((stdComplexGaussianMatrix M N).map (fun X : Matrix (Fin M) (Fin N) ℂ ↦ (Xᴴ).vec)) :=
    ((continuous_finset_prod' Finset.univ _ fun s _ ↦ continuous_apply (c s, e s)).mul
      (continuous_finset_prod' Finset.univ _ fun r _ ↦
        continuous_star.comp (continuous_apply (a r, b r)))).aestronglyMeasurable
  rw [hrew]
  change ∫ x : Matrix (Fin M) (Fin N) ℂ,
      (fun z : Fin M × Fin N → ℂ ↦
        (∏ s : Fin d₂, z (c s, e s)) * (∏ r : Fin d₁, star (z (a r, b r)))) ((xᴴ).vec)
      ∂(stdComplexGaussianMatrix M N) = 0
  rw [← integral_map hmeas.aemeasurable hf_meas, map_vec_conjTranspose_stdComplexGaussianMatrix M N]
  exact integral_prod_mul_prod_star_properComplexGaussianMeasure_of_ne hne.symm
    (fun s ↦ (c s, e s)) (fun r ↦ (a r, b r))

/-- **Complex Ginibre Wick Theorem**: for `stdComplexGaussianMatrix M N`,
`𝔼[∏ r, X (a r) (b r) * ∏ r, star (X (c r) (e r))]` equals
`∑ σ : Perm (Fin d), ∏ r, δ_{a r, c (σ r)} δ_{b r, e (σ r)}`. -/
theorem integral_prod_mul_prod_star_stdComplexGaussianMatrix {M N d : ℕ}
    (a c : Fin d → Fin M) (b e : Fin d → Fin N) :
    ∫ X : Matrix (Fin M) (Fin N) ℂ,
        (∏ r : Fin d, X (a r) (b r)) * (∏ r : Fin d, star (X (c r) (e r)))
        ∂(stdComplexGaussianMatrix M N) =
      ∑ σ : Equiv.Perm (Fin d), ∏ r : Fin d,
        if a r = c (σ r) ∧ b r = e (σ r) then (1 : ℂ) else 0 := by
  have hmeas : Measurable (fun X : Matrix (Fin M) (Fin N) ℂ ↦ (Xᴴ).vec) :=
    Measurable.of_eval fun _ ↦ continuous_star.measurable.comp Matrix.measurable_apply
  have hrew : (fun X : Matrix (Fin M) (Fin N) ℂ ↦
      (∏ r : Fin d, X (a r) (b r)) * (∏ r : Fin d, star (X (c r) (e r)))) =
      (fun z : Fin M × Fin N → ℂ ↦
        (∏ r : Fin d, z (c r, e r)) * (∏ r : Fin d, star (z (a r, b r)))) ∘
        (fun X : Matrix (Fin M) (Fin N) ℂ ↦ (Xᴴ).vec) := by
    ext X
    dsimp only [Function.comp_apply, Matrix.vec]
    simp only [Matrix.conjTranspose_apply, star_star]
    rw [mul_comm]
  have hf_meas : AEStronglyMeasurable (fun z : Fin M × Fin N → ℂ ↦
      (∏ r : Fin d, z (c r, e r)) * (∏ r : Fin d, star (z (a r, b r))))
      ((stdComplexGaussianMatrix M N).map (fun X : Matrix (Fin M) (Fin N) ℂ ↦ (Xᴴ).vec)) :=
    ((continuous_finset_prod' Finset.univ _ fun r _ ↦ continuous_apply (c r, e r)).mul
      (continuous_finset_prod' Finset.univ _ fun r _ ↦
        continuous_star.comp (continuous_apply (a r, b r)))).aestronglyMeasurable
  rw [hrew]
  change ∫ x : Matrix (Fin M) (Fin N) ℂ,
      (fun z : Fin M × Fin N → ℂ ↦
        (∏ r : Fin d, z (c r, e r)) * (∏ r : Fin d, star (z (a r, b r)))) ((xᴴ).vec)
      ∂(stdComplexGaussianMatrix M N) = _
  rw [← integral_map hmeas.aemeasurable hf_meas, map_vec_conjTranspose_stdComplexGaussianMatrix M N,
    integral_prod_mul_prod_star_properComplexGaussianMeasure
      (fun r ↦ (c r, e r)) (fun r ↦ (a r, b r))]
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin d))) (fun σ : Equiv.Perm (Fin d) ↦
    ∏ r : Fin d, if a r = c (σ r) ∧ b r = e (σ r) then (1 : ℂ) else 0)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  refine Fintype.prod_equiv σ
    (fun s : Fin d ↦ if (c s, e s) = (a (σ s), b (σ s)) then (1 : ℂ) else 0)
    (fun r : Fin d ↦ if a r = c (σ⁻¹ r) ∧ b r = e (σ⁻¹ r) then (1 : ℂ) else 0)
    fun s ↦ ?_
  simp [Prod.mk.injEq, eq_comm]

end ComplexWick

end Papers.arxiv_2212_10952
