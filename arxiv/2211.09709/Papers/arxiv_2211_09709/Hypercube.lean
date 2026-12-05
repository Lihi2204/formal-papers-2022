module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyeong Min Kim, "Toy model of particle
   scattering theory", arXiv:2211.09709 (v1), https://arxiv.org/abs/2211.09709. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Unit Hypercube Representation of Scattering Probabilities

This module formalizes Section 3 of Kyeong Min Kim, *"Toy model of particle scattering theory"*
(`arXiv:2211.09709v1`), representing the winning probability of `m` type-A particles with speeds
`(a₁, ..., a_m)` against `n` type-B particles with speeds `(b₁, ..., b_n)` as the Lebesgue
hypervolume of the subset of the `(m + n)`-dimensional unit hypercube `[0, 1]^m × [0, 1]^n`
defined by `x₁^{a₁} ... x_m^{a_m} < y₁^{b₁} ... y_n^{b_n}`.

All results are proved under standard Lean axioms.

## Main declarations

- `hypercubeWinRegion`, `hypercubeWinVolume`: the winning subset of `[0, 1]^m × [0, 1]^n` and its
  Lebesgue volume, together with measurability, bounds `[0, 1]`, and Bochner integral equivalence.
- `squareWinSet`, `intervalLeftSet`, `intervalRightSet`, `squareWinLeftSet`, `squareWinRightSet`:
  the 2D unit-square and 1D unit-interval sets appearing in Lemma 3.1.
- `lemma_3_1_square_volume`, `volume_squareWinSet`: the 2D unit-square volume identity (Eq. 3.3).
- `hypercubeWinVolume_empty_right`, `hypercubeWinVolume_empty_left`: boundary values (Eq. 3.8).
- `hypercubeWinVolume_rec`, `hypercubeWinVolume_rec_succAbove`: the hypervolume recurrence
  relations (Eq. 3.6 and general-index recurrence).
- `hypercubeWinVolume_one_left`, `hypercubeWinVolume_one_right`: closed-form base cases for
  `m = 1` and `n = 1` (Eq. 3.7 base cases).
- `hypercubeWinVolume_perm`: invariance of the hypervolume under permutations of particle speeds.

## Source correspondence

- Eqs. (3.1)–(3.2): `hypercubeWinRegion`, `hypercubeWinVolume`, `hypercubeWinVolume_eq_integral`.
- Lemma 3.1 / Eq. (3.3): `lemma_3_1_square_volume`, `volume_squareWinSet`,
  `volume_squareWinLeftSet`, `volume_squareWinRightSet`.
- Eqs. (3.4)–(3.6): `hypercubeWinVolume_rec`, `hypercubeWinVolume_rec_succAbove`.
- Eq. (3.7) base cases: `hypercubeWinVolume_one_left`, `hypercubeWinVolume_one_right`.
- Eq. (3.8): `hypercubeWinVolume_empty_right`, `hypercubeWinVolume_empty_left`.
- Section 3, p. 5 symmetry: `hypercubeWinVolume_perm`.

## Formalization Notes

None in Section 3 (note that the Section 2 typographical exponent `a₁²` in the `m = 1` formula
appears in its corrected form `a₁^{n'}` in Section 3).
-/

@[expose] public section

namespace Papers.arxiv_2211_09709

open ENNReal MeasureTheory Set

private lemma measurable_rpow_const_real (c : ℝ) : Measurable (fun x : ℝ => x ^ c) :=
  measurable_of_measurable_on_compl_singleton 0 <|
    Continuous.measurable <| continuous_subtype_val.rpow_const fun x => Or.inl x.2

private lemma volume_pi_Icc_unit (k : ℕ) :
    volume (Set.pi Set.univ fun _ : Fin k => Icc (0 : ℝ) 1) = 1 := by
  change (Measure.pi fun _ : Fin k => (volume : Measure ℝ))
    (Set.pi Set.univ fun _ => Icc (0 : ℝ) 1) = 1
  rw [Measure.pi_pi]
  simp

private lemma volume_pi_Icc_coord_eq_zero {k : ℕ} (i₀ : Fin k) (c : ℝ) :
    volume (Set.pi Set.univ fun i : Fin k => if i = i₀ then ({c} : Set ℝ) else Icc 0 1) = 0 := by
  change (Measure.pi fun _ : Fin k => (volume : Measure ℝ))
    (Set.pi Set.univ fun i => if i = i₀ then ({c} : Set ℝ) else Icc 0 1) = 0
  rw [Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp)

private lemma volume_image_const_mul_pos {c : ℝ} (hc : 0 < c) (s : Set ℝ) :
    volume ((fun x => c * x) '' s) = ENNReal.ofReal c * volume s := by
  have hpre : (fun x => c * x) '' s = (fun x => c⁻¹ * x) ⁻¹' s := by
    ext x
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [inv_mul_cancel_left₀ hc.ne']
    · intro hx
      exact ⟨c⁻¹ * x, hx, mul_inv_cancel_left₀ hc.ne' x⟩
  rw [hpre, Real.volume_preimage_mul_left (inv_ne_zero hc.ne'), inv_inv, abs_of_pos hc]

private lemma lintegral_Ioo_ofReal_rpow {r : ℝ} (hr : 0 < r) :
    ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ r) = ENNReal.ofReal (1 / (r + 1)) := by
  have h_neg1 : -1 < r := by linarith
  have hint : IntegrableOn (fun t : ℝ => t ^ r) (Ioc 0 1) volume :=
    (intervalIntegral.intervalIntegrable_rpow' h_neg1).1
  have h_ae_nn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun t : ℝ => t ^ r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le r
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hint h_ae_nn,
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl h_neg1)]
  simp [Real.zero_rpow (by linarith : r + 1 ≠ 0)]

private lemma lintegral_eq_setLIntegral_Ioo {f : ℝ → ℝ≥0∞}
    (hf : ∀ t, t ∉ Icc (0 : ℝ) 1 → f t = 0) :
    ∫⁻ t, f t = ∫⁻ t in Ioo (0 : ℝ) 1, f t := by
  have hind : f = (Icc (0 : ℝ) 1).indicator f := by
    ext t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · simp [ht]
    · simp [ht, hf t ht]
  conv_lhs =>
    rw [hind, lintegral_indicator measurableSet_Icc,
      Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]

/-! ### Unit Hypercube and Scattering Region (Eqs. 3.1–3.2) -/

/-- The subset `R` of `[0, 1]^m × [0, 1]^n` where `∏ i, x i ^ a i < ∏ j, y j ^ b j`. -/
def hypercubeWinRegion {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
  {p | (∀ i, p.1 i ∈ Icc (0 : ℝ) 1) ∧ (∀ j, p.2 j ∈ Icc (0 : ℝ) 1) ∧
    (∏ i, (p.1 i) ^ (a i)) < (∏ j, (p.2 j) ^ (b j))}

theorem hypercubeWinRegion_def {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    hypercubeWinRegion a b =
      {p | (∀ i, p.1 i ∈ Icc (0 : ℝ) 1) ∧ (∀ j, p.2 j ∈ Icc (0 : ℝ) 1) ∧
        (∏ i, (p.1 i) ^ (a i)) < (∏ j, (p.2 j) ^ (b j))} :=
  rfl

@[simp]
theorem mem_hypercubeWinRegion {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ)
    (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    p ∈ hypercubeWinRegion a b ↔
      (∀ i, p.1 i ∈ Icc (0 : ℝ) 1) ∧ (∀ j, p.2 j ∈ Icc (0 : ℝ) 1) ∧
        (∏ i, (p.1 i) ^ (a i)) < (∏ j, (p.2 j) ^ (b j)) :=
  Iff.rfl

/-- The Lebesgue hypervolume of `hypercubeWinRegion a b` in `[0, 1]^m × [0, 1]^n`. -/
noncomputable def hypercubeWinVolume {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) : ℝ :=
  (volume (hypercubeWinRegion a b)).toReal

theorem hypercubeWinVolume_def {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    hypercubeWinVolume a b = (volume (hypercubeWinRegion a b)).toReal :=
  rfl

theorem measurableSet_hypercubeWinRegion {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    MeasurableSet (hypercubeWinRegion a b) := by
  have h1 : MeasurableSet ((Set.pi Set.univ fun _ : Fin m => Icc (0 : ℝ) 1) ×ˢ
      (Set.univ : Set (Fin n → ℝ))) :=
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).prod MeasurableSet.univ
  have h2 : MeasurableSet ((Set.univ : Set (Fin m → ℝ)) ×ˢ
      (Set.pi Set.univ fun _ : Fin n => Icc (0 : ℝ) 1)) :=
    MeasurableSet.univ.prod (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
  have hf : Measurable fun p : (Fin m → ℝ) × (Fin n → ℝ) => ∏ i, (p.1 i) ^ (a i) :=
    Finset.measurable_prod Finset.univ fun i _ =>
      (measurable_rpow_const_real (a i)).comp ((measurable_pi_apply i).comp measurable_fst)
  have hg : Measurable fun p : (Fin m → ℝ) × (Fin n → ℝ) => ∏ j, (p.2 j) ^ (b j) :=
    Finset.measurable_prod Finset.univ fun j _ =>
      (measurable_rpow_const_real (b j)).comp ((measurable_pi_apply j).comp measurable_snd)
  have heq : hypercubeWinRegion a b =
      ((Set.pi Set.univ fun _ : Fin m => Icc (0 : ℝ) 1) ×ˢ Set.univ) ∩
        ((Set.univ ×ˢ (Set.pi Set.univ fun _ : Fin n => Icc (0 : ℝ) 1)) ∩
          {p : (Fin m → ℝ) × (Fin n → ℝ) |
            (∏ i, (p.1 i) ^ (a i)) < (∏ j, (p.2 j) ^ (b j))}) := by
    ext p
    simp only [mem_hypercubeWinRegion, mem_inter_iff, mem_prod, mem_univ_pi, mem_univ,
      mem_ofPred_eq, and_true, true_and]
  exact heq ▸ h1.inter (h2.inter (measurableSet_lt hf hg))

private lemma volume_hypercubeWinRegion_le_one {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    volume (hypercubeWinRegion a b) ≤ 1 := by
  have hsub : hypercubeWinRegion a b ⊆
      (Set.pi Set.univ fun _ : Fin m => Icc (0 : ℝ) 1) ×ˢ
        (Set.pi Set.univ fun _ : Fin n => Icc (0 : ℝ) 1) := by
    intro p hp
    simp only [mem_hypercubeWinRegion] at hp
    exact ⟨fun i _ => hp.1 i, fun j _ => hp.2.1 j⟩
  calc
    volume (hypercubeWinRegion a b) ≤
        volume ((Set.pi Set.univ fun _ : Fin m => Icc (0 : ℝ) 1) ×ˢ
          (Set.pi Set.univ fun _ : Fin n => Icc (0 : ℝ) 1)) :=
      measure_mono hsub
    _ = 1 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, volume_pi_Icc_unit, volume_pi_Icc_unit,
        mul_one]

theorem hypercubeWinVolume_nonneg {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    0 ≤ hypercubeWinVolume a b :=
  ENNReal.toReal_nonneg

theorem hypercubeWinVolume_le_one {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    hypercubeWinVolume a b ≤ 1 := by
  rw [hypercubeWinVolume_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (volume_hypercubeWinRegion_le_one a b)

theorem hypercubeWinVolume_eq_integral {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    hypercubeWinVolume a b = ∫ _ in hypercubeWinRegion a b, (1 : ℝ) := by
  simp [hypercubeWinVolume_def, Measure.real]

/-! ### Lemma 3.1: 2D Unit Square Volume Identity (Eq. 3.3) -/

/-- The subset `R` of `[0, 1]^2` where `p * x ^ a < q * y ^ b`. -/
def squareWinSet (p q a b : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc (0 : ℝ) 1 ∧ p * z.1 ^ a < q * z.2 ^ b}

theorem squareWinSet_def (p q a b : ℝ) :
    squareWinSet p q a b =
      {z | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc (0 : ℝ) 1 ∧ p * z.1 ^ a < q * z.2 ^ b} :=
  rfl

@[simp]
theorem mem_squareWinSet (p q a b : ℝ) (z : ℝ × ℝ) :
    z ∈ squareWinSet p q a b ↔
      z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc (0 : ℝ) 1 ∧ p * z.1 ^ a < q * z.2 ^ b :=
  Iff.rfl

/-- The subset `S` of `[0, 1]` where `p * ξ ^ a < q`. -/
def intervalLeftSet (p q a : ℝ) : Set ℝ :=
  {ξ | ξ ∈ Icc (0 : ℝ) 1 ∧ p * ξ ^ a < q}

theorem intervalLeftSet_def (p q a : ℝ) :
    intervalLeftSet p q a = {ξ | ξ ∈ Icc (0 : ℝ) 1 ∧ p * ξ ^ a < q} :=
  rfl

@[simp]
theorem mem_intervalLeftSet (p q a : ℝ) (ξ : ℝ) :
    ξ ∈ intervalLeftSet p q a ↔ ξ ∈ Icc (0 : ℝ) 1 ∧ p * ξ ^ a < q :=
  Iff.rfl

/-- The subset `T` of `[0, 1]` where `p < q * η ^ b`. -/
def intervalRightSet (p q b : ℝ) : Set ℝ :=
  {η | η ∈ Icc (0 : ℝ) 1 ∧ p < q * η ^ b}

theorem intervalRightSet_def (p q b : ℝ) :
    intervalRightSet p q b = {η | η ∈ Icc (0 : ℝ) 1 ∧ p < q * η ^ b} :=
  rfl

@[simp]
theorem mem_intervalRightSet (p q b : ℝ) (η : ℝ) :
    η ∈ intervalRightSet p q b ↔ η ∈ Icc (0 : ℝ) 1 ∧ p < q * η ^ b :=
  Iff.rfl

/-- The subregion `R₁` of `squareWinSet p q a b` where `z.1 ^ a < z.2 ^ b`. -/
def squareWinLeftSet (p q a b : ℝ) : Set (ℝ × ℝ) :=
  squareWinSet p q a b ∩ {z | z.1 ^ a < z.2 ^ b}

theorem squareWinLeftSet_def (p q a b : ℝ) :
    squareWinLeftSet p q a b = squareWinSet p q a b ∩ {z | z.1 ^ a < z.2 ^ b} :=
  rfl

@[simp]
theorem mem_squareWinLeftSet (p q a b : ℝ) (z : ℝ × ℝ) :
    z ∈ squareWinLeftSet p q a b ↔
      z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc (0 : ℝ) 1 ∧
        p * z.1 ^ a < q * z.2 ^ b ∧ z.1 ^ a < z.2 ^ b := by
  simp [squareWinLeftSet, and_assoc]

/-- The subregion `R₂` of `squareWinSet p q a b` where `z.2 ^ b ≤ z.1 ^ a`. -/
def squareWinRightSet (p q a b : ℝ) : Set (ℝ × ℝ) :=
  squareWinSet p q a b ∩ {z | z.2 ^ b ≤ z.1 ^ a}

theorem squareWinRightSet_def (p q a b : ℝ) :
    squareWinRightSet p q a b = squareWinSet p q a b ∩ {z | z.2 ^ b ≤ z.1 ^ a} :=
  rfl

@[simp]
theorem mem_squareWinRightSet (p q a b : ℝ) (z : ℝ × ℝ) :
    z ∈ squareWinRightSet p q a b ↔
      z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc (0 : ℝ) 1 ∧
        p * z.1 ^ a < q * z.2 ^ b ∧ z.2 ^ b ≤ z.1 ^ a := by
  simp [squareWinRightSet, and_assoc]

theorem measurableSet_squareWinSet (p q a b : ℝ) :
    MeasurableSet (squareWinSet p q a b) := by
  have heq : squareWinSet p q a b =
      ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Icc (0 : ℝ) 1) ∩
        (((Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Icc (0 : ℝ) 1) ∩
          {z : ℝ × ℝ | p * z.1 ^ a < q * z.2 ^ b}) := by
    ext z; simp only [mem_squareWinSet, mem_inter_iff, mem_preimage, mem_ofPred_eq]
  exact heq ▸ (measurableSet_Icc.preimage measurable_fst).inter
    ((measurableSet_Icc.preimage measurable_snd).inter (measurableSet_lt
      (measurable_const.mul ((measurable_rpow_const_real a).comp measurable_fst))
      (measurable_const.mul ((measurable_rpow_const_real b).comp measurable_snd))))

theorem measurableSet_intervalLeftSet (p q a : ℝ) : MeasurableSet (intervalLeftSet p q a) :=
  measurableSet_Icc.inter <|
    measurableSet_lt (measurable_const.mul (measurable_rpow_const_real a)) measurable_const

theorem measurableSet_intervalRightSet (p q b : ℝ) : MeasurableSet (intervalRightSet p q b) :=
  measurableSet_Icc.inter <|
    measurableSet_lt measurable_const (measurable_const.mul (measurable_rpow_const_real b))

theorem measurableSet_squareWinLeftSet (p q a b : ℝ) :
    MeasurableSet (squareWinLeftSet p q a b) :=
  (measurableSet_squareWinSet p q a b).inter <| measurableSet_lt
    ((measurable_rpow_const_real a).comp measurable_fst)
    ((measurable_rpow_const_real b).comp measurable_snd)

theorem measurableSet_squareWinRightSet (p q a b : ℝ) :
    MeasurableSet (squareWinRightSet p q a b) :=
  (measurableSet_squareWinSet p q a b).inter <| measurableSet_le
    ((measurable_rpow_const_real b).comp measurable_snd)
    ((measurable_rpow_const_real a).comp measurable_fst)

theorem squareWinSet_eq_union (p q a b : ℝ) :
    squareWinSet p q a b = squareWinLeftSet p q a b ∪ squareWinRightSet p q a b := by
  ext z; simp only [mem_union, mem_squareWinLeftSet, mem_squareWinRightSet, mem_squareWinSet]
  rcases lt_or_ge (z.1 ^ a) (z.2 ^ b) with hlt | hle <;> tauto

theorem disjoint_squareWinLeftSet_squareWinRightSet (p q a b : ℝ) :
    Disjoint (squareWinLeftSet p q a b) (squareWinRightSet p q a b) := by
  rw [disjoint_left]; intro z hz1 hz2
  simp only [mem_squareWinLeftSet] at hz1; simp only [mem_squareWinRightSet] at hz2
  exact not_le_of_gt hz1.2.2.2 hz2.2.2.2

private lemma volume_squareWinLeftSet_slice {p q a b y : ℝ}
    (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) (hy : y ∈ Ioo (0 : ℝ) 1) :
    volume ((fun x : ℝ => (x, y)) ⁻¹' squareWinLeftSet p q a b) =
      ENNReal.ofReal (y ^ (b / a)) * volume (intervalLeftSet p q a) := by
  set slice : Set ℝ := (fun x : ℝ => (x, y)) ⁻¹' squareWinLeftSet p q a b
  set scaled : Set ℝ := (fun ξ : ℝ => y ^ (b / a) * ξ) '' intervalLeftSet p q a
  have hy_pow_pos : 0 < y ^ (b / a) := Real.rpow_pos_of_pos hy.1 (b / a)
  have hyb_pos : 0 < y ^ b := Real.rpow_pos_of_pos hy.1 b
  have hpow_mul : (y ^ (b / a)) ^ a = y ^ b := by
    rw [← Real.rpow_mul hy.1.le (b / a) a, div_mul_cancel₀ b ha.ne']
  have hsub : slice ⊆ scaled := by
    intro x hx
    simp only [slice, mem_preimage, mem_squareWinLeftSet] at hx
    rcases hx with ⟨hx01, _, hpxq, hxayb⟩
    refine ⟨x / y ^ (b / a), ⟨⟨div_nonneg hx01.1 hy_pow_pos.le, ?_⟩, ?_⟩,
      mul_div_cancel₀ x hy_pow_pos.ne'⟩
    · by_contra! hgt
      have h1 : (1 : ℝ) ≤ (x / y ^ (b / a)) ^ a := Real.one_le_rpow hgt.le ha.le
      rw [Real.div_rpow hx01.1 hy_pow_pos.le a, hpow_mul, one_le_div hyb_pos] at h1
      exact not_lt_of_ge h1 hxayb
    · rw [← lt_div_iff₀' hp] at hpxq ⊢
      rwa [Real.div_rpow hx01.1 hy_pow_pos.le a, hpow_mul, div_lt_iff₀ hyb_pos,
        div_mul_eq_mul_div]
  have hdiff : scaled \ slice ⊆ {y ^ (b / a)} := by
    rintro x ⟨⟨ξ, hξ, rfl⟩, hxnot⟩
    simp only [mem_intervalLeftSet] at hξ
    simp only [slice, mem_preimage, mem_squareWinLeftSet, mem_singleton_iff] at hxnot ⊢
    by_contra hne
    have hξ_lt : ξ < 1 := lt_of_le_of_ne hξ.1.2 fun h => hne (by rw [h, mul_one])
    have hx_le : y ^ (b / a) * ξ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Real.rpow_le_one hy.1.le hy.2.le (div_nonneg hb.le ha.le))
        hξ.1.1).trans ((one_mul ξ).symm ▸ hξ.1.2)
    have hxa_eq : (y ^ (b / a) * ξ) ^ a = y ^ b * ξ ^ a := by
      rw [Real.mul_rpow hy_pow_pos.le hξ.1.1, hpow_mul]
    apply hxnot
    refine ⟨⟨mul_nonneg hy_pow_pos.le hξ.1.1, hx_le⟩, ⟨hy.1.le, hy.2.le⟩, ?_, ?_⟩
    · rw [hxa_eq]
      calc
        p * (y ^ b * ξ ^ a) = y ^ b * (p * ξ ^ a) := by ring
        _ < y ^ b * q := mul_lt_mul_of_pos_left hξ.2 hyb_pos
        _ = q * y ^ b := mul_comm _ _
    · rw [hxa_eq]
      simpa using mul_lt_mul_of_pos_left (Real.rpow_lt_one hξ.1.1 hξ_lt ha) hyb_pos
  have hvol_eq : volume slice = volume scaled :=
    le_antisymm (measure_mono hsub) <|
      (measure_mono fun x hx => by by_cases hxs : x ∈ slice <;> simp [hxs, hx]).trans
        ((measure_union_le slice (scaled \ slice)).trans
          (by rw [measure_mono_null hdiff (measure_singleton _), add_zero]))
  rw [hvol_eq, volume_image_const_mul_pos hy_pow_pos]

theorem volume_squareWinLeftSet {p q a b : ℝ} (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) :
    volume (squareWinLeftSet p q a b) =
      ENNReal.ofReal (a / (a + b)) * volume (intervalLeftSet p q a) := by
  rw [Measure.volume_eq_prod ℝ ℝ,
    Measure.prod_apply_symm (measurableSet_squareWinLeftSet p q a b)]
  have hsupp : ∀ y : ℝ, y ∉ Icc (0 : ℝ) 1 →
      volume ((fun x : ℝ => (x, y)) ⁻¹' squareWinLeftSet p q a b) = 0 := by
    intro y hy
    suffices (fun x : ℝ => (x, y)) ⁻¹' squareWinLeftSet p q a b = ∅ by rw [this, measure_empty]
    ext x; simp only [mem_preimage, mem_squareWinLeftSet, mem_empty_iff_false, iff_false]; tauto
  rw [lintegral_eq_setLIntegral_Ioo hsupp]
  have hcongr : ∫⁻ y in Ioo (0 : ℝ) 1,
      volume ((fun x : ℝ => (x, y)) ⁻¹' squareWinLeftSet p q a b) =
      ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (y ^ (b / a)) * volume (intervalLeftSet p q a) :=
    setLIntegral_congr_fun measurableSet_Ioo fun y hy =>
      volume_squareWinLeftSet_slice hp ha hb hy
  rw [hcongr, lintegral_mul_const _ (measurable_rpow_const_real (b / a)).ennreal_ofReal,
    lintegral_Ioo_ofReal_rpow (div_pos hb ha)]
  congr 2; field_simp; rw [add_comm]

private lemma volume_squareWinRightSet_slice {p q a b x : ℝ}
    (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (hx : x ∈ Ioo (0 : ℝ) 1) :
    volume (Prod.mk x ⁻¹' squareWinRightSet p q a b) =
      ENNReal.ofReal (x ^ (a / b)) * volume (intervalRightSet p q b) := by
  have hx_pow_pos : 0 < x ^ (a / b) := Real.rpow_pos_of_pos hx.1 (a / b)
  have hxa_pos : 0 < x ^ a := Real.rpow_pos_of_pos hx.1 a
  have hpow_mul : (x ^ (a / b)) ^ b = x ^ a := by
    rw [← Real.rpow_mul hx.1.le (a / b) b, div_mul_cancel₀ a hb.ne']
  have hslice_eq : Prod.mk x ⁻¹' squareWinRightSet p q a b =
      (fun η : ℝ => x ^ (a / b) * η) '' intervalRightSet p q b := by
    ext y
    simp only [mem_preimage, mem_squareWinRightSet, mem_image, mem_intervalRightSet]
    constructor
    · rintro ⟨_, hy01, hpxq, hybxa⟩
      refine ⟨y / x ^ (a / b), ⟨⟨div_nonneg hy01.1 hx_pow_pos.le, ?_⟩, ?_⟩,
        mul_div_cancel₀ y hx_pow_pos.ne'⟩
      · by_contra! hgt
        have h1 : (1 : ℝ) < (y / x ^ (a / b)) ^ b := Real.one_lt_rpow hgt hb
        rw [Real.div_rpow hy01.1 hx_pow_pos.le b, hpow_mul, one_lt_div hxa_pos] at h1
        exact not_le_of_gt h1 hybxa
      · rw [← div_lt_iff₀' hq] at hpxq ⊢
        rw [Real.div_rpow hy01.1 hx_pow_pos.le b, hpow_mul, lt_div_iff₀ hxa_pos,
          div_mul_eq_mul_div]
        exact hpxq
    · rintro ⟨η, ⟨hη01, hpqη⟩, rfl⟩
      have hy_le : x ^ (a / b) * η ≤ 1 :=
        (mul_le_mul_of_nonneg_right (Real.rpow_le_one hx.1.le hx.2.le (div_nonneg ha.le hb.le))
          hη01.1).trans ((one_mul η).symm ▸ hη01.2)
      have hyb_eq : (x ^ (a / b) * η) ^ b = x ^ a * η ^ b := by
        rw [Real.mul_rpow hx_pow_pos.le hη01.1, hpow_mul]
      refine ⟨⟨hx.1.le, hx.2.le⟩, ⟨mul_nonneg hx_pow_pos.le hη01.1, hy_le⟩, ?_, ?_⟩
      · rw [hyb_eq]
        calc
          p * x ^ a < (q * η ^ b) * x ^ a := mul_lt_mul_of_pos_right hpqη hxa_pos
          _ = q * (x ^ a * η ^ b) := by ring
      · rw [hyb_eq]
        simpa using mul_le_mul_of_nonneg_left (Real.rpow_le_one hη01.1 hη01.2 hb.le) hxa_pos.le
  rw [hslice_eq, volume_image_const_mul_pos hx_pow_pos]

theorem volume_squareWinRightSet {p q a b : ℝ} (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    volume (squareWinRightSet p q a b) =
      ENNReal.ofReal (b / (a + b)) * volume (intervalRightSet p q b) := by
  rw [Measure.volume_eq_prod ℝ ℝ,
    Measure.prod_apply (measurableSet_squareWinRightSet p q a b)]
  have hsupp : ∀ x : ℝ, x ∉ Icc (0 : ℝ) 1 →
      volume (Prod.mk x ⁻¹' squareWinRightSet p q a b) = 0 := by
    intro x hx
    suffices Prod.mk x ⁻¹' squareWinRightSet p q a b = ∅ by rw [this, measure_empty]
    ext y; simp only [mem_preimage, mem_squareWinRightSet, mem_empty_iff_false, iff_false]; tauto
  rw [lintegral_eq_setLIntegral_Ioo hsupp]
  have hcongr : ∫⁻ x in Ioo (0 : ℝ) 1, volume (Prod.mk x ⁻¹' squareWinRightSet p q a b) =
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (a / b)) * volume (intervalRightSet p q b) :=
    setLIntegral_congr_fun measurableSet_Ioo fun x hx =>
      volume_squareWinRightSet_slice hq ha hb hx
  rw [hcongr, lintegral_mul_const _ (measurable_rpow_const_real (a / b)).ennreal_ofReal,
    lintegral_Ioo_ofReal_rpow (div_pos ha hb)]
  congr 2; field_simp

theorem volume_squareWinSet {p q a b : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    volume (squareWinSet p q a b) =
      ENNReal.ofReal (a / (a + b)) * volume (intervalLeftSet p q a) +
        ENNReal.ofReal (b / (a + b)) * volume (intervalRightSet p q b) := by
  rw [squareWinSet_eq_union, measure_union (disjoint_squareWinLeftSet_squareWinRightSet p q a b)
    (measurableSet_squareWinRightSet p q a b),
    volume_squareWinLeftSet hp ha hb, volume_squareWinRightSet hq ha hb]

theorem lemma_3_1_square_volume {p q a b : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) :
    (volume (squareWinSet p q a b)).toReal =
      (a / (a + b)) * (volume (intervalLeftSet p q a)).toReal +
        (b / (a + b)) * (volume (intervalRightSet p q b)).toReal := by
  have hS_ne_top : volume (intervalLeftSet p q a) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono fun _ h => ((mem_intervalLeftSet p q a _).mp h).1)
      (by simp)).ne
  have hT_ne_top : volume (intervalRightSet p q b) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono fun _ h => ((mem_intervalRightSet p q b _).mp h).1)
      (by simp)).ne
  rw [volume_squareWinSet hp hq ha hb,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hT_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg ha.le (add_pos ha hb).le),
    ENNReal.toReal_ofReal (div_nonneg hb.le (add_pos ha hb).le)]

/-! ### Boundary Values and Recurrence (Eqs. 3.6 & 3.8) -/

theorem hypercubeWinVolume_empty_left {n : ℕ} (b : Fin n → ℝ) (hb : ∀ j, 0 < b j) :
    hypercubeWinVolume finZeroElim b = 0 := by
  have hempty : hypercubeWinRegion finZeroElim b = ∅ := by
    ext p
    simp only [mem_hypercubeWinRegion, Finset.univ_eq_empty, Finset.prod_empty,
      mem_empty_iff_false, iff_false, not_and, not_lt]
    intro _ hp2
    exact Finset.prod_le_one₀ (fun j _ => Real.rpow_nonneg (hp2 j).1 (b j))
      fun j _ => Real.rpow_le_one (hp2 j).1 (hp2 j).2 (hb j).le
  rw [hypercubeWinVolume_def, hempty, measure_empty, ENNReal.toReal_zero]

theorem hypercubeWinVolume_empty_right {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ)
    (ha : ∀ i, 0 < a i) :
    hypercubeWinVolume a finZeroElim = 1 := by
  set cube : Set ((Fin m → ℝ) × (Fin 0 → ℝ)) :=
    (Set.pi Set.univ fun _ : Fin m => Icc (0 : ℝ) 1) ×ˢ Set.univ
  have hcube_vol : volume cube = 1 := by
    have huniv : (Set.univ : Set (Fin 0 → ℝ)) =
        Set.pi Set.univ fun _ : Fin 0 => Icc (0 : ℝ) 1 := by
      ext x; simp only [mem_univ, mem_univ_pi, true_iff]; exact fun i => i.elim0
    rw [Measure.volume_eq_prod, Measure.prod_prod, huniv, volume_pi_Icc_unit, volume_pi_Icc_unit,
      mul_one]
  set i₀ : Fin m := ⟨0, hm⟩
  set face : Set ((Fin m → ℝ) × (Fin 0 → ℝ)) :=
    (Set.pi Set.univ fun i : Fin m => if i = i₀ then ({1} : Set ℝ) else Icc (0 : ℝ) 1) ×ˢ
      Set.univ
  have hdiff : cube \ hypercubeWinRegion a finZeroElim ⊆ face := by
    rintro ⟨x, y⟩ ⟨⟨hx, _⟩, hnot⟩
    simp only [mem_hypercubeWinRegion, Finset.univ_eq_empty, Finset.prod_empty,
      not_and, not_lt] at hnot
    have hprod_le : ∏ i : Fin m, (x i) ^ (a i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => Real.rpow_nonneg (hx i (mem_univ i)).1 (a i))
        fun i _ => Real.rpow_le_one (hx i (mem_univ i)).1 (hx i (mem_univ i)).2 (ha i).le
    have hprod_eq : ∏ i : Fin m, (x i) ^ (a i) = 1 :=
      le_antisymm hprod_le (hnot (fun i => hx i (mem_univ i)) (fun j => j.elim0))
    have hi₀_eq : x i₀ = 1 := by
      by_contra hne
      have hpow_lt : (x i₀) ^ (a i₀) < 1 :=
        Real.rpow_lt_one (hx i₀ (mem_univ i₀)).1
          (lt_of_le_of_ne (hx i₀ (mem_univ i₀)).2 hne) (ha i₀)
      have herase_le : ∏ i ∈ Finset.univ.erase i₀, (x i) ^ (a i) ≤ 1 :=
        Finset.prod_le_one₀ (fun i _ => Real.rpow_nonneg (hx i (mem_univ i)).1 (a i))
          fun i _ => Real.rpow_le_one (hx i (mem_univ i)).1 (hx i (mem_univ i)).2 (ha i).le
      have hprod_lt : ∏ i : Fin m, (x i) ^ (a i) < 1 := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i => (x i) ^ (a i)) (Finset.mem_univ i₀)]
        exact (mul_le_mul_of_nonneg_left herase_le
          (Real.rpow_nonneg (hx i₀ (mem_univ i₀)).1 (a i₀))).trans_lt
          ((mul_one ((x i₀) ^ (a i₀))).symm ▸ hpow_lt)
      exact hprod_lt.ne hprod_eq
    refine ⟨fun i _ => ?_, mem_univ _⟩
    dsimp only; split_ifs with h
    · exact h ▸ mem_singleton_iff.mpr hi₀_eq
    · exact hx i (mem_univ i)
  have hface_vol : volume face = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_pi_Icc_coord_eq_zero i₀ 1, zero_mul]
  have hvol_eq : volume (hypercubeWinRegion a finZeroElim) = 1 :=
    le_antisymm (volume_hypercubeWinRegion_le_one a finZeroElim) <|
      hcube_vol ▸ (measure_mono
        (t := hypercubeWinRegion a finZeroElim ∪ (cube \ hypercubeWinRegion a finZeroElim))
        fun p hp => by
          by_cases hpr : p ∈ hypercubeWinRegion a finZeroElim
          · exact Or.inl hpr
          · exact Or.inr ⟨hp, hpr⟩).trans
        ((measure_union_le _ _).trans (by rw [measure_mono_null hdiff hface_vol, add_zero]))
  rw [hypercubeWinVolume_def, hvol_eq, ENNReal.toReal_one]

private def splitHeadEquiv (m n : ℕ) :
    (ℝ × ℝ) × ((Fin m → ℝ) × (Fin n → ℝ)) ≃ᵐ (Fin (m + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
  let e₁ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  let e₂ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  let swapMiddle : (ℝ × ℝ) × ((Fin m → ℝ) × (Fin n → ℝ)) ≃ᵐ
      (ℝ × (Fin m → ℝ)) × (ℝ × (Fin n → ℝ)) :=
    (MeasurableEquiv.prodAssoc).trans <|
      ((MeasurableEquiv.refl ℝ).prodCongr
        ((MeasurableEquiv.prodAssoc.symm).trans
          (((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl (Fin n → ℝ))).trans
            MeasurableEquiv.prodAssoc))).trans
      MeasurableEquiv.prodAssoc.symm
  swapMiddle.trans (e₁.prodCongr e₂)

private lemma splitHeadEquiv_apply (m n : ℕ) (x₀ y₀ : ℝ) (x' : Fin m → ℝ) (y' : Fin n → ℝ) :
    splitHeadEquiv m n ((x₀, y₀), (x', y')) = (Fin.cons x₀ x', Fin.cons y₀ y') := by
  change ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm (x₀, x'),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (y₀, y')) = _
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

private lemma measurePreserving_splitHeadEquiv (m n : ℕ) :
    MeasurePreserving (splitHeadEquiv m n) volume volume := by
  unfold splitHeadEquiv
  refine MeasurePreserving.trans ?_
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm.prod
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm)
  exact (volume_preserving_prodAssoc).trans <|
    ((MeasurePreserving.id volume).prod
      ((volume_preserving_prodAssoc).symm.trans
        ((Measure.measurePreserving_swap.prod (MeasurePreserving.id volume)).trans
          volume_preserving_prodAssoc))).trans (volume_preserving_prodAssoc).symm

private def leftSliceEquiv (m n : ℕ) :
    ((Fin m → ℝ) × (Fin n → ℝ)) × ℝ ≃ᵐ (Fin (m + 1) → ℝ) × (Fin n → ℝ) :=
  ((MeasurableEquiv.prodComm).trans MeasurableEquiv.prodAssoc.symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm.prodCongr
      (MeasurableEquiv.refl (Fin n → ℝ)))

private lemma leftSliceEquiv_apply (m n : ℕ) (x' : Fin m → ℝ) (y' : Fin n → ℝ) (x₀ : ℝ) :
    leftSliceEquiv m n ((x', y'), x₀) = (Fin.cons x₀ x', y') := by
  change ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm (x₀, x'), y') = _
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

private lemma measurePreserving_leftSliceEquiv (m n : ℕ) :
    MeasurePreserving (leftSliceEquiv m n) volume volume := by
  unfold leftSliceEquiv
  exact (Measure.measurePreserving_swap.trans (volume_preserving_prodAssoc).symm).trans
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm.prod
      (MeasurePreserving.id volume))

private def rightSliceEquiv (m n : ℕ) :
    ((Fin m → ℝ) × (Fin n → ℝ)) × ℝ ≃ᵐ (Fin m → ℝ) × (Fin (n + 1) → ℝ) :=
  MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.refl (Fin m → ℝ)).prodCongr
      (MeasurableEquiv.prodComm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm))

private lemma rightSliceEquiv_apply (m n : ℕ) (x' : Fin m → ℝ) (y' : Fin n → ℝ) (y₀ : ℝ) :
    rightSliceEquiv m n ((x', y'), y₀) = (x', Fin.cons y₀ y') := by
  change (x', (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (y₀, y')) = _
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

private lemma measurePreserving_rightSliceEquiv (m n : ℕ) :
    MeasurePreserving (rightSliceEquiv m n) volume volume := by
  unfold rightSliceEquiv
  exact (volume_preserving_prodAssoc).trans
    ((MeasurePreserving.id volume).prod
      (Measure.measurePreserving_swap.trans
        (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm))

private lemma mem_pi_Icc_update_zero {k : ℕ} {x : Fin k → ℝ}
    (hx : x ∈ Set.pi Set.univ fun _ : Fin k => Icc (0 : ℝ) 1)
    {i₀ : Fin k} (hi₀ : x i₀ ∉ Ioc (0 : ℝ) 1) :
    x ∈ Set.pi Set.univ fun i : Fin k => if i = i₀ then ({0} : Set ℝ) else Icc 0 1 := by
  have hzero : x i₀ = 0 :=
    le_antisymm (not_lt.mp fun hlt => hi₀ ⟨hlt, (hx i₀ (mem_univ i₀)).2⟩)
      (hx i₀ (mem_univ i₀)).1
  intro i _; dsimp only; split_ifs with h
  · exact h ▸ mem_singleton_iff.mpr hzero
  · exact hx i (mem_univ i)

private lemma volume_openUnitCube_sdiff_null (m n : ℕ) :
    volume (((Set.pi Set.univ fun _ : Fin m => Icc (0 : ℝ) 1) ×ˢ
        (Set.pi Set.univ fun _ : Fin n => Icc (0 : ℝ) 1)) \
      ((Set.pi Set.univ fun _ : Fin m => Ioc (0 : ℝ) 1) ×ˢ
        (Set.pi Set.univ fun _ : Fin n => Ioc (0 : ℝ) 1))) = 0 := by
  set C := (Set.pi Set.univ fun _ : Fin m => Icc (0 : ℝ) 1) ×ˢ
    (Set.pi Set.univ fun _ : Fin n => Icc (0 : ℝ) 1)
  set C₀ := (Set.pi Set.univ fun _ : Fin m => Ioc (0 : ℝ) 1) ×ˢ
    (Set.pi Set.univ fun _ : Fin n => Ioc (0 : ℝ) 1)
  set L : Fin m → Set ((Fin m → ℝ) × (Fin n → ℝ)) := fun i₀ =>
    (Set.pi Set.univ fun i => if i = i₀ then ({0} : Set ℝ) else Icc (0 : ℝ) 1) ×ˢ
      (Set.pi Set.univ fun _ => Icc (0 : ℝ) 1)
  set R : Fin n → Set ((Fin m → ℝ) × (Fin n → ℝ)) := fun j₀ =>
    (Set.pi Set.univ fun _ => Icc (0 : ℝ) 1) ×ˢ
      (Set.pi Set.univ fun j => if j = j₀ then ({0} : Set ℝ) else Icc (0 : ℝ) 1)
  have hsub : C \ C₀ ⊆ (⋃ i₀, L i₀) ∪ (⋃ j₀, R j₀) := by
    rintro ⟨x, y⟩ ⟨hx, hnot⟩
    rw [mem_prod] at hx
    simp only [C₀, mem_prod, mem_univ_pi, not_and, not_forall] at hnot
    by_cases hx_oc : ∀ i, x i ∈ Ioc (0 : ℝ) 1
    · obtain ⟨j₀, hj₀⟩ := hnot hx_oc
      exact Or.inr (mem_iUnion.mpr ⟨j₀, ⟨hx.1, mem_pi_Icc_update_zero hx.2 hj₀⟩⟩)
    · push Not at hx_oc
      obtain ⟨i₀, hi₀⟩ := hx_oc
      exact Or.inl (mem_iUnion.mpr ⟨i₀, ⟨mem_pi_Icc_update_zero hx.1 hi₀, hx.2⟩⟩)
  have hL : ∀ i₀, volume (L i₀) = 0 := fun i₀ => by
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_pi_Icc_coord_eq_zero i₀ 0, zero_mul]
  have hR : ∀ j₀, volume (R j₀) = 0 := fun j₀ => by
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_pi_Icc_coord_eq_zero j₀ 0, mul_zero]
  exact measure_mono_null hsub
    (measure_union_null (measure_iUnion_null hL) (measure_iUnion_null hR))

private lemma lintegral_eq_setLIntegral_openUnitCube {m n : ℕ}
    (f g : (Fin m → ℝ) × (Fin n → ℝ) → ℝ≥0∞)
    (hsupp : ∀ u, u ∉ (Set.pi Set.univ fun _ : Fin m => Icc (0 : ℝ) 1) ×ˢ
      (Set.pi Set.univ fun _ : Fin n => Icc (0 : ℝ) 1) → f u = 0)
    (hcongr : ∀ u ∈ (Set.pi Set.univ fun _ : Fin m => Ioc (0 : ℝ) 1) ×ˢ
      (Set.pi Set.univ fun _ : Fin n => Ioc (0 : ℝ) 1), f u = g u) :
    ∫⁻ u, f u =
      ∫⁻ u in (Set.pi Set.univ fun _ : Fin m => Ioc (0 : ℝ) 1) ×ˢ
        (Set.pi Set.univ fun _ : Fin n => Ioc (0 : ℝ) 1), g u := by
  set C := (Set.pi Set.univ fun _ : Fin m => Icc (0 : ℝ) 1) ×ˢ
    (Set.pi Set.univ fun _ : Fin n => Icc (0 : ℝ) 1)
  set C₀ := (Set.pi Set.univ fun _ : Fin m => Ioc (0 : ℝ) 1) ×ˢ
    (Set.pi Set.univ fun _ : Fin n => Ioc (0 : ℝ) 1)
  have hC : MeasurableSet C :=
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).prod
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
  have hC₀ : MeasurableSet C₀ :=
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
  have hsub : C₀ ⊆ C := fun u hu => ⟨fun i _ => Ioc_subset_Icc_self (hu.1 i (mem_univ i)),
    fun j _ => Ioc_subset_Icc_self (hu.2 j (mem_univ j))⟩
  have hC_eq : ∫⁻ u, f u = ∫⁻ u in C₀, f u := by
    conv_lhs =>
      rw [show f = C.indicator f from by ext u; by_cases hu : u ∈ C <;> simp [hu, hsupp],
        lintegral_indicator hC, ← union_sdiff_cancel hsub,
        lintegral_union (hC.diff hC₀) disjoint_sdiff_self_right,
        setLIntegral_measure_zero (C \ C₀) f (volume_openUnitCube_sdiff_null m n), add_zero]
  exact hC_eq ▸ setLIntegral_congr_fun hC₀ hcongr

private lemma preimage_prod_mem_empty {α β : Type*} {s : Set α} {p : β × α → Prop}
    {u : α} (hu : u ∉ s) :
    (fun z : β => (z, u)) ⁻¹' {w : β × α | w.2 ∈ s ∧ p w} = ∅ := by
  ext z; simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  exact fun h => absurd h hu

private lemma preimage_mk_mem_empty {α β : Type*} {s : Set α} {p : α × β → Prop}
    {u : α} (hu : u ∉ s) :
    Prod.mk u ⁻¹' {w : α × β | w.1 ∈ s ∧ p w} = ∅ := by
  ext z; simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  exact fun h => absurd h hu

private lemma volume_hypercubeWinRegion_rec {m n : ℕ}
    (a : Fin (m + 1) → ℝ) (b : Fin (n + 1) → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    volume (hypercubeWinRegion a b) =
      ENNReal.ofReal (a 0 / (a 0 + b 0)) * volume (hypercubeWinRegion a (b ∘ Fin.succ)) +
        ENNReal.ofReal (b 0 / (a 0 + b 0)) * volume (hypercubeWinRegion (a ∘ Fin.succ) b) := by
  set C := (Set.pi Set.univ fun _ : Fin m => Icc (0 : ℝ) 1) ×ˢ
    (Set.pi Set.univ fun _ : Fin n => Icc (0 : ℝ) 1)
  set C₀ := (Set.pi Set.univ fun _ : Fin m => Ioc (0 : ℝ) 1) ×ˢ
    (Set.pi Set.univ fun _ : Fin n => Ioc (0 : ℝ) 1)
  set P : (Fin m → ℝ) × (Fin n → ℝ) → ℝ := fun u => ∏ i : Fin m, (u.1 i) ^ (a (Fin.succ i))
  set Q : (Fin m → ℝ) × (Fin n → ℝ) → ℝ := fun u => ∏ j : Fin n, (u.2 j) ^ (b (Fin.succ j))
  have hC₀_sub : ∀ {u}, u ∈ C₀ → u ∈ C := fun hu =>
    ⟨fun i _ => Ioc_subset_Icc_self (hu.1 i (mem_univ i)),
      fun j _ => Ioc_subset_Icc_self (hu.2 j (mem_univ j))⟩
  have hmain_pre : splitHeadEquiv m n ⁻¹' hypercubeWinRegion a b =
      {w : (ℝ × ℝ) × ((Fin m → ℝ) × (Fin n → ℝ)) |
        w.2 ∈ C ∧ w.1 ∈ squareWinSet (P w.2) (Q w.2) (a 0) (b 0)} := by
    ext ⟨⟨x₀, y₀⟩, ⟨x', y'⟩⟩
    simp only [mem_preimage, splitHeadEquiv_apply, mem_hypercubeWinRegion, Fin.forall_fin_succ,
      Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_succ, mem_ofPred_eq, C, mem_prod, mem_univ_pi,
      mem_squareWinSet, P, Q]
    rw [mul_comm (x₀ ^ a 0), mul_comm (y₀ ^ b 0)]; tauto
  have hmain_vol : volume (hypercubeWinRegion a b) =
      ∫⁻ u in C₀, volume (squareWinSet (P u) (Q u) (a 0) (b 0)) := by
    have hm_pre : MeasurableSet (splitHeadEquiv m n ⁻¹' hypercubeWinRegion a b) :=
      (splitHeadEquiv m n).measurable (measurableSet_hypercubeWinRegion a b)
    rw [← (measurePreserving_splitHeadEquiv m n).measure_preimage
        (measurableSet_hypercubeWinRegion a b).nullMeasurableSet,
      Measure.volume_eq_prod (ℝ × ℝ) ((Fin m → ℝ) × (Fin n → ℝ)), Measure.prod_apply_symm hm_pre]
    exact lintegral_eq_setLIntegral_openUnitCube _ _
      (fun u hu => by rw [hmain_pre, preimage_prod_mem_empty (s := C) hu, measure_empty])
      (fun u hu => by congr 1; ext z; simp [hmain_pre, hC₀_sub hu])
  have hleft_pre : leftSliceEquiv m n ⁻¹' hypercubeWinRegion a (b ∘ Fin.succ) =
      {w : ((Fin m → ℝ) × (Fin n → ℝ)) × ℝ |
        w.1 ∈ C ∧ w.2 ∈ intervalLeftSet (P w.1) (Q w.1) (a 0)} := by
    ext ⟨⟨x', y'⟩, x₀⟩
    simp only [mem_preimage, leftSliceEquiv_apply, mem_hypercubeWinRegion, Fin.forall_fin_succ,
      Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_succ, Function.comp_apply, mem_ofPred_eq,
      C, mem_prod, mem_univ_pi, mem_intervalLeftSet, P, Q]
    rw [mul_comm (x₀ ^ a 0)]; tauto
  have hm_left : MeasurableSet (leftSliceEquiv m n ⁻¹' hypercubeWinRegion a (b ∘ Fin.succ)) :=
    (leftSliceEquiv m n).measurable (measurableSet_hypercubeWinRegion a (b ∘ Fin.succ))
  have hleft_meas : Measurable fun u : (Fin m → ℝ) × (Fin n → ℝ) =>
      volume (Prod.mk u ⁻¹' (leftSliceEquiv m n ⁻¹' hypercubeWinRegion a (b ∘ Fin.succ))) :=
    measurable_measure_prodMk_left hm_left
  have hleft_vol : volume (hypercubeWinRegion a (b ∘ Fin.succ)) =
      ∫⁻ u in C₀,
        volume (Prod.mk u ⁻¹' (leftSliceEquiv m n ⁻¹' hypercubeWinRegion a (b ∘ Fin.succ))) := by
    rw [← (measurePreserving_leftSliceEquiv m n).measure_preimage
        (measurableSet_hypercubeWinRegion a (b ∘ Fin.succ)).nullMeasurableSet,
      Measure.volume_eq_prod ((Fin m → ℝ) × (Fin n → ℝ)) ℝ, Measure.prod_apply hm_left]
    exact lintegral_eq_setLIntegral_openUnitCube _ _
      (fun u hu => by rw [hleft_pre, preimage_mk_mem_empty (s := C) hu, measure_empty])
      (fun _ _ => rfl)
  have hright_pre : rightSliceEquiv m n ⁻¹' hypercubeWinRegion (a ∘ Fin.succ) b =
      {w : ((Fin m → ℝ) × (Fin n → ℝ)) × ℝ |
        w.1 ∈ C ∧ w.2 ∈ intervalRightSet (P w.1) (Q w.1) (b 0)} := by
    ext ⟨⟨x', y'⟩, y₀⟩
    simp only [mem_preimage, rightSliceEquiv_apply, mem_hypercubeWinRegion, Fin.forall_fin_succ,
      Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_succ, Function.comp_apply, mem_ofPred_eq,
      C, mem_prod, mem_univ_pi, mem_intervalRightSet, P, Q]
    rw [mul_comm (y₀ ^ b 0)]; tauto
  have hm_right : MeasurableSet (rightSliceEquiv m n ⁻¹' hypercubeWinRegion (a ∘ Fin.succ) b) :=
    (rightSliceEquiv m n).measurable (measurableSet_hypercubeWinRegion (a ∘ Fin.succ) b)
  have hright_meas : Measurable fun u : (Fin m → ℝ) × (Fin n → ℝ) =>
      volume (Prod.mk u ⁻¹' (rightSliceEquiv m n ⁻¹' hypercubeWinRegion (a ∘ Fin.succ) b)) :=
    measurable_measure_prodMk_left hm_right
  have hright_vol : volume (hypercubeWinRegion (a ∘ Fin.succ) b) =
      ∫⁻ u in C₀,
        volume (Prod.mk u ⁻¹' (rightSliceEquiv m n ⁻¹' hypercubeWinRegion (a ∘ Fin.succ) b)) := by
    rw [← (measurePreserving_rightSliceEquiv m n).measure_preimage
        (measurableSet_hypercubeWinRegion (a ∘ Fin.succ) b).nullMeasurableSet,
      Measure.volume_eq_prod ((Fin m → ℝ) × (Fin n → ℝ)) ℝ, Measure.prod_apply hm_right]
    exact lintegral_eq_setLIntegral_openUnitCube _ _
      (fun u hu => by rw [hright_pre, preimage_mk_mem_empty (s := C) hu, measure_empty])
      (fun _ _ => rfl)
  have hpointwise : ∀ u ∈ C₀,
      volume (squareWinSet (P u) (Q u) (a 0) (b 0)) =
        ENNReal.ofReal (a 0 / (a 0 + b 0)) *
          volume (Prod.mk u ⁻¹' (leftSliceEquiv m n ⁻¹' hypercubeWinRegion a (b ∘ Fin.succ))) +
        ENNReal.ofReal (b 0 / (a 0 + b 0)) *
          volume (Prod.mk u ⁻¹' (rightSliceEquiv m n ⁻¹' hypercubeWinRegion (a ∘ Fin.succ) b)) := by
    rintro ⟨x', y'⟩ hu
    have hP_pos : 0 < P (x', y') :=
      Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hu.1 i (mem_univ i)).1 (a (Fin.succ i))
    have hQ_pos : 0 < Q (x', y') :=
      Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hu.2 j (mem_univ j)).1 (b (Fin.succ j))
    have hL_eq : Prod.mk (x', y') ⁻¹'
        (leftSliceEquiv m n ⁻¹' hypercubeWinRegion a (b ∘ Fin.succ)) =
        intervalLeftSet (P (x', y')) (Q (x', y')) (a 0) := by ext x₀; simp [hleft_pre, hC₀_sub hu]
    have hR_eq : Prod.mk (x', y') ⁻¹'
        (rightSliceEquiv m n ⁻¹' hypercubeWinRegion (a ∘ Fin.succ) b) =
        intervalRightSet (P (x', y')) (Q (x', y')) (b 0) := by ext y₀; simp [hright_pre, hC₀_sub hu]
    rw [hL_eq, hR_eq]
    exact volume_squareWinSet hP_pos hQ_pos (ha 0) (hb 0)
  rw [hmain_vol, setLIntegral_congr_fun ((MeasurableSet.univ_pi fun _ => measurableSet_Ioc).prod
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)) hpointwise,
    lintegral_add_left (hleft_meas.const_mul _),
    lintegral_const_mul _ hleft_meas, lintegral_const_mul _ hright_meas, hleft_vol, hright_vol]

theorem hypercubeWinVolume_rec {m n : ℕ}
    (a : Fin (m + 1) → ℝ) (b : Fin (n + 1) → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    hypercubeWinVolume a b =
      (a 0 / (a 0 + b 0)) * hypercubeWinVolume a (b ∘ Fin.succ) +
        (b 0 / (a 0 + b 0)) * hypercubeWinVolume (a ∘ Fin.succ) b := by
  have h1_ne_top : volume (hypercubeWinRegion a (b ∘ Fin.succ)) ≠ ⊤ :=
    (lt_of_le_of_lt (volume_hypercubeWinRegion_le_one a (b ∘ Fin.succ)) ENNReal.one_lt_top).ne
  have h2_ne_top : volume (hypercubeWinRegion (a ∘ Fin.succ) b) ≠ ⊤ :=
    (lt_of_le_of_lt (volume_hypercubeWinRegion_le_one (a ∘ Fin.succ) b) ENNReal.one_lt_top).ne
  simp only [hypercubeWinVolume_def]
  rw [volume_hypercubeWinRegion_rec a b ha hb,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg (ha 0).le (add_pos (ha 0) (hb 0)).le),
    ENNReal.toReal_ofReal (div_nonneg (hb 0).le (add_pos (ha 0) (hb 0)).le)]

/-! ### Base Cases (`m = 1` and `n = 1`) & Permutation Invariance -/

theorem hypercubeWinVolume_one_left {n : ℕ} (a₁ : ℝ) (b : Fin n → ℝ)
    (ha₁ : 0 < a₁) (hb : ∀ j, 0 < b j) :
    hypercubeWinVolume (fun _ : Fin 1 => a₁) b = a₁ ^ n / ∏ j, (a₁ + b j) := by
  induction n with
  | zero =>
    rw [Subsingleton.elim b finZeroElim,
      hypercubeWinVolume_empty_right zero_lt_one (fun _ : Fin 1 => a₁) (fun _ => ha₁)]
    simp
  | succ n ih =>
    rw [hypercubeWinVolume_rec (fun _ : Fin 1 => a₁) b (fun _ => ha₁) hb,
      Subsingleton.elim ((fun _ : Fin 1 => a₁) ∘ Fin.succ) finZeroElim,
      hypercubeWinVolume_empty_left b hb, mul_zero, add_zero,
      ih (b ∘ Fin.succ) (fun j => hb (Fin.succ j))]
    simp only [Function.comp_apply]
    rw [div_mul_div_comm, ← pow_succ', ← Fin.prod_univ_succ (fun j => a₁ + b j)]

private lemma hypercubeWinVolume_add_symm_aux :
    ∀ (k m n : ℕ), m + n = k → 0 < m → 0 < n →
      ∀ (a : Fin m → ℝ) (b : Fin n → ℝ), (∀ i, 0 < a i) → (∀ j, 0 < b j) →
        hypercubeWinVolume a b + hypercubeWinVolume b a = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rintro m n hsum hm hn a b ha hb
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [hypercubeWinVolume_rec a b ha hb, hypercubeWinVolume_rec b a hb ha]
    have h1 : hypercubeWinVolume a (b ∘ Fin.succ) + hypercubeWinVolume (b ∘ Fin.succ) a = 1 := by
      rcases eq_or_ne n' 0 with rfl | hn'
      · rw [Subsingleton.elim (b ∘ Fin.succ) finZeroElim,
          hypercubeWinVolume_empty_right (Nat.succ_pos m') a ha,
          hypercubeWinVolume_empty_left a ha, add_zero]
      · exact ih (m' + 1 + n') (by omega) (m' + 1) n' rfl (Nat.succ_pos m')
          (Nat.pos_of_ne_zero hn') a (b ∘ Fin.succ) ha (fun j => hb (Fin.succ j))
    have h2 : hypercubeWinVolume (a ∘ Fin.succ) b + hypercubeWinVolume b (a ∘ Fin.succ) = 1 := by
      rcases eq_or_ne m' 0 with rfl | hm'
      · rw [Subsingleton.elim (a ∘ Fin.succ) finZeroElim,
          hypercubeWinVolume_empty_left b hb,
          hypercubeWinVolume_empty_right (Nat.succ_pos n') b hb, zero_add]
      · exact ih (m' + (n' + 1)) (by omega) m' (n' + 1) rfl (Nat.pos_of_ne_zero hm')
          (Nat.succ_pos n') (a ∘ Fin.succ) b (fun i => ha (Fin.succ i)) hb
    have hab_ne : a 0 + b 0 ≠ 0 := (add_pos (ha 0) (hb 0)).ne'
    calc
      (a 0 / (a 0 + b 0) * hypercubeWinVolume a (b ∘ Fin.succ) +
          b 0 / (a 0 + b 0) * hypercubeWinVolume (a ∘ Fin.succ) b) +
        (b 0 / (b 0 + a 0) * hypercubeWinVolume b (a ∘ Fin.succ) +
          a 0 / (b 0 + a 0) * hypercubeWinVolume (b ∘ Fin.succ) a)
        = (a 0 / (a 0 + b 0)) *
            (hypercubeWinVolume a (b ∘ Fin.succ) + hypercubeWinVolume (b ∘ Fin.succ) a) +
          (b 0 / (a 0 + b 0)) *
            (hypercubeWinVolume (a ∘ Fin.succ) b + hypercubeWinVolume b (a ∘ Fin.succ)) := by
          rw [add_comm (b 0) (a 0)]; ring
      _ = 1 := by rw [h1, h2, mul_one, mul_one, ← add_div, div_self hab_ne]

theorem hypercubeWinVolume_add_symm {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    hypercubeWinVolume a b + hypercubeWinVolume b a = 1 :=
  hypercubeWinVolume_add_symm_aux (m + n) m n rfl hm hn a b ha hb

theorem hypercubeWinVolume_one_right {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ) (b₁ : ℝ)
    (ha : ∀ i, 0 < a i) (hb₁ : 0 < b₁) :
    hypercubeWinVolume a (fun _ : Fin 1 => b₁) = 1 - b₁ ^ m / ∏ i, (b₁ + a i) := by
  have hsum := hypercubeWinVolume_add_symm hm zero_lt_one a (fun _ : Fin 1 => b₁) ha (fun _ => hb₁)
  rw [hypercubeWinVolume_one_left b₁ a hb₁ ha] at hsum
  linarith

theorem hypercubeWinVolume_perm {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    hypercubeWinVolume (a ∘ σ) (b ∘ τ) = hypercubeWinVolume a b := by
  set e₁ := MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ
  set e₂ := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) τ
  have hmp : MeasurePreserving (e₁.prodCongr e₂) volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin m => ℝ) σ).prod
      (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) τ)
  have he₁ : ∀ x i, e₁ x i = x (σ.symm i) := fun x i => by
    simpa using MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Fin m => ℝ) (σ : Fin m ≃ Fin m) x (σ.symm i)
  have he₂ : ∀ y j, e₂ y j = y (τ.symm j) := fun y j => by
    simpa using MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Fin n => ℝ) (τ : Fin n ≃ Fin n) y (τ.symm j)
  have hpre : (e₁.prodCongr e₂) ⁻¹' hypercubeWinRegion a b =
      hypercubeWinRegion (a ∘ σ) (b ∘ τ) := by
    ext ⟨x, y⟩
    change (e₁ x, e₂ y) ∈ hypercubeWinRegion a b ↔ (x, y) ∈ hypercubeWinRegion (a ∘ σ) (b ∘ τ)
    simp only [mem_hypercubeWinRegion, he₁, he₂, Function.comp_apply]
    rw [(σ.forall_congr_left (p := fun i => x i ∈ Icc (0 : ℝ) 1)).symm,
      (τ.forall_congr_left (p := fun j => y j ∈ Icc (0 : ℝ) 1)).symm,
      Fintype.prod_equiv σ.symm (fun i => x (σ.symm i) ^ a i) (fun i => x i ^ a (σ i))
        (fun i => by simp),
      Fintype.prod_equiv τ.symm (fun j => y (τ.symm j) ^ b j) (fun j => y j ^ b (τ j))
        (fun j => by simp)]
  rw [hypercubeWinVolume_def, hypercubeWinVolume_def,
    ← hmp.measure_preimage (measurableSet_hypercubeWinRegion a b).nullMeasurableSet, hpre]

private lemma cycleRange_symm_succ {k : ℕ} (i : Fin (k + 1)) (j : Fin k) :
    (Fin.cycleRange i).symm j.succ = i.succAbove j := by
  rw [Equiv.symm_apply_eq]
  rcases lt_or_ge j.castSucc i with hlt | hle
  · rw [Fin.succAbove_of_castSucc_lt i j hlt, Fin.cycleRange_of_lt hlt]
    exact Fin.ext (by simp)
  · rw [Fin.succAbove_of_le_castSucc i j hle, Fin.cycleRange_of_gt (Nat.lt_succ_of_le hle)]

theorem hypercubeWinVolume_rec_succAbove {m n : ℕ}
    (a : Fin (m + 1) → ℝ) (b : Fin (n + 1) → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    hypercubeWinVolume a b =
      (a i / (a i + b j)) * hypercubeWinVolume a (b ∘ j.succAbove) +
        (b j / (a i + b j)) * hypercubeWinVolume (a ∘ i.succAbove) b := by
  set σ := (Fin.cycleRange i).symm
  set τ := (Fin.cycleRange j).symm
  have haσ0 : (a ∘ σ) 0 = a i := by simp [σ]
  have hbτ0 : (b ∘ τ) 0 = b j := by simp [τ]
  have haσs : (a ∘ σ) ∘ Fin.succ = a ∘ i.succAbove :=
    funext fun k => congrArg a (cycleRange_symm_succ i k)
  have hbτs : (b ∘ τ) ∘ Fin.succ = b ∘ j.succAbove :=
    funext fun k => congrArg b (cycleRange_symm_succ j k)
  have hpermL : hypercubeWinVolume (a ∘ σ) (b ∘ j.succAbove) =
      hypercubeWinVolume a (b ∘ j.succAbove) := by
    simpa using hypercubeWinVolume_perm a (b ∘ j.succAbove) σ 1
  have hpermR : hypercubeWinVolume (a ∘ i.succAbove) (b ∘ τ) =
      hypercubeWinVolume (a ∘ i.succAbove) b := by
    simpa using hypercubeWinVolume_perm (a ∘ i.succAbove) b 1 τ
  rw [← hypercubeWinVolume_perm a b σ τ, hypercubeWinVolume_rec (a ∘ σ) (b ∘ τ)
    (fun k => ha (σ k)) (fun k => hb (τ k)), haσ0, hbτ0, haσs, hbτs, hpermL, hpermR]

end Papers.arxiv_2211_09709
