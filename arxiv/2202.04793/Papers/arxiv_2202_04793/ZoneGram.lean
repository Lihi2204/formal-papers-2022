module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhifan Ye, Zhengchun Zhou, Pingzhi Fan,
   Zilong Liu, Xianfu Lei, Xiaohu Tang, "Low Ambiguity Zone: Theoretical Bounds and
   Doppler-Resilient Sequence Design in Integrated Sensing and Communication Systems",
   arXiv:2202.04793 (v1), https://arxiv.org/abs/2202.04793. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04793.AmbiguityZone

/-!
# Triangular Zone Weights, Frobenius Gram Identities, and Diagonal Cauchy–Schwarz Bounds

This module develops the combinatorial and matrix-analytic Frobenius/Gram infrastructure used to
derive periodic and aperiodic ambiguity lower bounds in `arXiv:2202.04793v1` (Section IV-A, IV-B,
IV-C, and Appendix B), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_04793.rectZoneWeight` and `Papers.arxiv_2202_04793.rectZoneWeight_def`:
  the two-dimensional triangular multiplicity weight $(Z_x - |\tau|)(Z_y - |\nu|)$ on
  `rectZone Zx Zy`.
* `Papers.arxiv_2202_04793.sum_range_sum_range_sub`,
  `Papers.arxiv_2202_04793.sum_Ioo_sub_abs`,
  `Papers.arxiv_2202_04793.sum_range_prod_sub`, and
  `Papers.arxiv_2202_04793.sum_rectZone_weights`: difference-grouping and weight-sum identities
  over `Finset.range Z` and `rectZone Zx Zy`.
* `Papers.arxiv_2202_04793.weighted_sum_rectZone_le_of_zero_left_vanish` and
  `Papers.arxiv_2202_04793.weighted_sum_rectZone_le_of_origin_peak`: general upper bounds on
  triangularly weighted ambiguity energy sums over `rectZone Zx Zy`.
* `Papers.arxiv_2202_04793.sum_periodicCrossAmbiguity_norm_sq_gram_identity`,
  `Papers.arxiv_2202_04793.weighted_sum_periodicCrossAmbiguity_eq_gram`,
  `Papers.arxiv_2202_04793.unimodular_gram_eq_diag_add_offDiag`, and
  `Papers.arxiv_2202_04793.unimodular_weighted_sum_periodicCrossAmbiguity_ge`: Frobenius/Gram
  matrix identities for periodic cross-ambiguity sums and unimodular row-Gram lower bounds.
* `Papers.arxiv_2202_04793.sum_diag_sq_le_sum_inner_sq`,
  `Papers.arxiv_2202_04793.sq_sum_norm_sq_le_card_mul_sum_inner_sq`, and
  `Papers.arxiv_2202_04793.sum_prod_three_reorder`: general finite Gram-diagonal and
  Cauchy–Schwarz inequalities used for SCS and aperiodic ambiguity bounds.

## Source correspondence

* Section IV-A (, , , , Eqs. 23–26):
  `sum_range_sum_range_sub`, `sum_range_prod_sub`, `sum_rectZone_weights`,
  `sum_periodicCrossAmbiguity_norm_sq_gram_identity`,
  `weighted_sum_periodicCrossAmbiguity_eq_gram`, `unimodular_gram_eq_diag_add_offDiag`,
  `unimodular_weighted_sum_periodicCrossAmbiguity_ge`.
* Section IV-B and IV-C: `sum_diag_sq_le_sum_inner_sq`,
  `sq_sum_norm_sq_le_card_mul_sum_inner_sq`, `sum_prod_three_reorder`,
  `weighted_sum_rectZone_le_of_zero_left_vanish`, `weighted_sum_rectZone_le_of_origin_peak`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_04793

open Complex BigOperators

/-! ### 1. Triangular Weight Sums and Difference Grouping on Rectangular Zones -/

/-- The two-dimensional triangular multiplicity weight $(Z_x - |\tau|)(Z_y - |\nu|)$ at an integer
delay-Doppler shift $p = (\tau, \nu)$. -/
def rectZoneWeight (Zx Zy : ℕ) (p : ℤ × ℤ) : ℝ :=
  ((Zx : ℝ) - |(p.1 : ℝ)|) * ((Zy : ℝ) - |(p.2 : ℝ)|)

/-- Unfolding lemma for `rectZoneWeight`. -/
theorem rectZoneWeight_def (Zx Zy : ℕ) (p : ℤ × ℤ) :
    rectZoneWeight Zx Zy p = ((Zx : ℝ) - |(p.1 : ℝ)|) * ((Zy : ℝ) - |(p.2 : ℝ)|) := rfl

private lemma sum_range_sub_left (Z : ℕ) (g : ℤ → ℝ) :
    ∑ x ∈ Finset.range Z, g ((x : ℤ) - (Z : ℤ)) = ∑ d ∈ Finset.Ico (-(Z : ℤ)) 0, g d := by
  refine Finset.sum_bij (fun x _ ↦ (x : ℤ) - (Z : ℤ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x hx; rw [Finset.mem_range] at hx; rw [Finset.mem_Ico]; omega
  · intro x₁ _ x₂ _ h; exact Nat.cast_injective (sub_left_inj.mp h)
  · intro d hd; rw [Finset.mem_Ico] at hd
    exact ⟨(d + (Z : ℤ)).toNat, Finset.mem_range.mpr (by omega), by omega⟩

private lemma sum_range_sub_right (Z : ℕ) (g : ℤ → ℝ) :
    ∑ y ∈ Finset.range Z, g ((Z : ℤ) - (y : ℤ)) = ∑ d ∈ Finset.Ioc 0 (Z : ℤ), g d := by
  refine Finset.sum_bij (fun y _ ↦ (Z : ℤ) - (y : ℤ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro y hy; rw [Finset.mem_range] at hy; rw [Finset.mem_Ioc]; omega
  · intro y₁ _ y₂ _ h; exact Nat.cast_injective (sub_right_inj.mp h)
  · intro d hd; rw [Finset.mem_Ioc] at hd
    exact ⟨((Z : ℤ) - d).toNat, Finset.mem_range.mpr (by omega), by omega⟩

private lemma sum_Ico_add_sum_Ioc_add_zero (Z : ℕ) (g : ℤ → ℝ) :
    (∑ d ∈ Finset.Ico (-(Z : ℤ)) 0, g d) + (∑ d ∈ Finset.Ioc 0 (Z : ℤ), g d) + g 0 =
      ∑ d ∈ Finset.Ioo (-((Z + 1 : ℕ) : ℤ)) ((Z + 1 : ℕ) : ℤ), g d := by
  have hdisj1 : Disjoint (Finset.Ico (-(Z : ℤ)) 0) ({0} : Finset ℤ) := by
    rw [Finset.disjoint_singleton_right, Finset.mem_Ico]; omega
  have hdisj2 :
      Disjoint (Finset.Ico (-(Z : ℤ)) 0 ∪ ({0} : Finset ℤ)) (Finset.Ioc 0 (Z : ℤ)) := by
    rw [Finset.disjoint_left]; intro d hd1 hd2
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton, Finset.mem_Ioc] at hd1 hd2
    omega
  have hunion :
      (Finset.Ico (-(Z : ℤ)) 0 ∪ ({0} : Finset ℤ)) ∪ Finset.Ioc 0 (Z : ℤ) =
        Finset.Ioo (-((Z + 1 : ℕ) : ℤ)) ((Z + 1 : ℕ) : ℤ) := by
    ext d
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton, Finset.mem_Ioc,
      Finset.mem_Ioo]; omega
  rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]; ring

private lemma sum_Ioo_extend_zero_boundary (Z : ℕ) (g : ℤ → ℝ) :
    ∑ d ∈ Finset.Ioo (-(Z : ℤ)) (Z : ℤ), ((Z : ℝ) - |(d : ℝ)|) * g d =
      ∑ d ∈ Finset.Ioo (-((Z + 1 : ℕ) : ℤ)) ((Z + 1 : ℕ) : ℤ),
        ((Z : ℝ) - |(d : ℝ)|) * g d := by
  refine Finset.sum_subset (fun d hd ↦ ?_) (fun d hd hnot ↦ ?_)
  · simp only [Finset.mem_Ioo] at hd ⊢; omega
  · simp only [Finset.mem_Ioo] at hd hnot
    have habs : |d| = (Z : ℤ) := by
      rcases le_total 0 d with hd0 | hd0
      · rw [abs_of_nonneg hd0]; omega
      · rw [abs_of_nonpos hd0]; omega
    have habsR : |(d : ℝ)| = (Z : ℝ) := by exact_mod_cast habs
    rw [habsR, sub_self, zero_mul]

/-- Grouping a double sum over `Finset.range Z` by the integer difference $d = x - y \in (-Z, Z)$
weights each difference $d$ by the triangular multiplicity $Z - |d|$. -/
theorem sum_range_sum_range_sub (Z : ℕ) (g : ℤ → ℝ) :
    ∑ x ∈ Finset.range Z, ∑ y ∈ Finset.range Z, g ((x : ℤ) - (y : ℤ)) =
      ∑ d ∈ Finset.Ioo (-(Z : ℤ)) (Z : ℤ), ((Z : ℝ) - |(d : ℝ)|) * g d := by
  induction Z with
  | zero => simp
  | succ Z ih =>
    rw [Finset.sum_range_succ]
    simp_rw [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib, ih, sub_self, sum_range_sub_left, sum_range_sub_right,
      sum_Ioo_extend_zero_boundary]
    have hcomb :
        (∑ d ∈ Finset.Ioo (-((Z + 1 : ℕ) : ℤ)) ((Z + 1 : ℕ) : ℤ),
            ((Z : ℝ) - |(d : ℝ)|) * g d) +
          ((∑ d ∈ Finset.Ico (-(Z : ℤ)) 0, g d) + (∑ d ∈ Finset.Ioc 0 (Z : ℤ), g d) + g 0) =
        ∑ d ∈ Finset.Ioo (-((Z + 1 : ℕ) : ℤ)) ((Z + 1 : ℕ) : ℤ),
          (((Z + 1 : ℕ) : ℝ) - |(d : ℝ)|) * g d := by
      rw [sum_Ico_add_sum_Ioc_add_zero, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
    linarith

/-- One-dimensional triangular weight sum identity:
$\sum_{d \in (-Z, Z)} (Z - |d|) = Z^2$. -/
theorem sum_Ioo_sub_abs (Z : ℕ) :
    ∑ d ∈ Finset.Ioo (-(Z : ℤ)) (Z : ℤ), ((Z : ℝ) - |(d : ℝ)|) = (Z : ℝ) ^ 2 := by
  have h := sum_range_sum_range_sub Z (fun _ ↦ (1 : ℝ))
  simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  linarith [sq (Z : ℝ)]

/-- Two-dimensional difference-grouping identity over `rectZone Zx Zy`. -/
theorem sum_range_prod_sub (Zx Zy : ℕ) (G : ℤ → ℤ → ℝ) :
    ∑ τ₁ ∈ Finset.range Zx, ∑ τ₂ ∈ Finset.range Zx,
      ∑ ν₁ ∈ Finset.range Zy, ∑ ν₂ ∈ Finset.range Zy,
        G ((τ₁ : ℤ) - (τ₂ : ℤ)) ((ν₁ : ℤ) - (ν₂ : ℤ)) =
    ∑ p ∈ rectZone Zx Zy,
      ((Zx : ℝ) - |(p.1 : ℝ)|) * ((Zy : ℝ) - |(p.2 : ℝ)|) * G p.1 p.2 := by
  have hinner : ∀ τ₁ τ₂ : ℕ,
      (∑ ν₁ ∈ Finset.range Zy, ∑ ν₂ ∈ Finset.range Zy,
        G ((τ₁ : ℤ) - (τ₂ : ℤ)) ((ν₁ : ℤ) - (ν₂ : ℤ))) =
      ∑ ν ∈ Finset.Ioo (-(Zy : ℤ)) (Zy : ℤ),
        ((Zy : ℝ) - |(ν : ℝ)|) * G ((τ₁ : ℤ) - (τ₂ : ℤ)) ν :=
    fun τ₁ τ₂ ↦ sum_range_sum_range_sub Zy (fun ν ↦ G ((τ₁ : ℤ) - (τ₂ : ℤ)) ν)
  simp_rw [hinner]
  rw [sum_range_sum_range_sub Zx
    (fun τ ↦ ∑ ν ∈ Finset.Ioo (-(Zy : ℤ)) (Zy : ℤ), ((Zy : ℝ) - |(ν : ℝ)|) * G τ ν),
    rectZone_def, Finset.sum_product]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Two-dimensional triangular weight sum identity over `rectZone Zx Zy`:
$\sum_{(\tau, \nu) \in \mathrm{rectZone}\, Z_x\, Z_y} (Z_x - |\tau|)(Z_y - |\nu|) = Z_x^2 Z_y^2$. -/
theorem sum_rectZone_weights (Zx Zy : ℕ) :
    ∑ p ∈ rectZone Zx Zy, ((Zx : ℝ) - |(p.1 : ℝ)|) * ((Zy : ℝ) - |(p.2 : ℝ)|) =
      (Zx : ℝ) ^ 2 * (Zy : ℝ) ^ 2 := by
  have h := sum_range_prod_sub Zx Zy (fun _ _ ↦ (1 : ℝ))
  simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  linarith [sq (Zx : ℝ), sq (Zy : ℝ)]

/-- Every triangular weight on `rectZone Zx Zy` is nonnegative. -/
theorem rectZone_weight_nonneg {Zx Zy : ℕ} {p : ℤ × ℤ} (hp : p ∈ rectZone Zx Zy) :
    0 ≤ ((Zx : ℝ) - |(p.1 : ℝ)|) * ((Zy : ℝ) - |(p.2 : ℝ)|) := by
  rw [mem_rectZone] at hp
  have h1 : |(p.1 : ℝ)| ≤ (Zx : ℝ) :=
    abs_le.mpr ⟨by exact_mod_cast le_of_lt hp.1, by exact_mod_cast le_of_lt hp.2.1⟩
  have h2 : |(p.2 : ℝ)| ≤ (Zy : ℝ) :=
    abs_le.mpr ⟨by exact_mod_cast le_of_lt hp.2.2.1, by exact_mod_cast le_of_lt hp.2.2.2⟩
  exact mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)

/-- Nonnegativity of `rectZoneWeight Zx Zy p` on `rectZone Zx Zy`. -/
theorem rectZoneWeight_nonneg {Zx Zy : ℕ} {p : ℤ × ℤ} (hp : p ∈ rectZone Zx Zy) :
    0 ≤ rectZoneWeight Zx Zy p :=
  rectZone_weight_nonneg hp

/-- An integer $d \in (-Z, Z)$ with $Z \le N$ and $d \ne 0$ remains nonzero modulo $N$. -/
theorem intCast_zmod_ne_zero_of_mem_Ioo {N Z : ℕ} (hZN : Z ≤ N) {d : ℤ}
    (hd : d ∈ Finset.Ioo (-(Z : ℤ)) (Z : ℤ)) (hd0 : d ≠ 0) :
    (d : ZMod N) ≠ 0 := by
  rw [Finset.mem_Ioo] at hd
  intro hzero
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
  exact hd0 (Int.eq_zero_of_abs_lt_dvd hzero (abs_lt.mpr ⟨by omega, by omega⟩))

private lemma sum_rectZone_zero_left_weights {Zx Zy : ℕ} (hZx : 1 ≤ Zx) :
    (∑ p ∈ rectZone Zx Zy, if p.1 = 0 then rectZoneWeight Zx Zy p else 0) =
      (Zx : ℝ) * (Zy : ℝ) ^ 2 := by
  rw [rectZone_def, Finset.sum_product]
  have h0 : (0 : ℤ) ∈ Finset.Ioo (-(Zx : ℤ)) (Zx : ℤ) := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
  have hinner : ∀ τ : ℤ,
      (∑ ν ∈ Finset.Ioo (-(Zy : ℤ)) (Zy : ℤ),
        if τ = 0 then rectZoneWeight Zx Zy (τ, ν) else 0) =
      if τ = 0 then (Zx : ℝ) * (Zy : ℝ) ^ 2 else 0 := by
    intro τ
    split_ifs with hτ
    · subst hτ
      simp only [rectZoneWeight_def, Int.cast_zero, abs_zero, sub_zero, ← Finset.mul_sum,
        sum_Ioo_sub_abs]
    · simp
  simp_rw [hinner]; simp [h0]

private lemma sum_rectZone_origin_weight {Zx Zy : ℕ} (hZx : 1 ≤ Zx) (hZy : 1 ≤ Zy) (c : ℝ) :
    (∑ p ∈ rectZone Zx Zy, if p = (0, 0) then rectZoneWeight Zx Zy p * c else 0) =
      (Zx : ℝ) * (Zy : ℝ) * c := by
  have h0 : ((0 : ℤ), (0 : ℤ)) ∈ rectZone Zx Zy := zero_mem_rectZone hZx hZy
  simp [h0, rectZoneWeight_def]

private lemma sum_fin_pair_ite {M : ℕ} (a b : ℝ) :
    (∑ j : Fin M, ∑ k : Fin M, if j = k then a else b) =
      (M : ℝ) * a + (M : ℝ) * ((M : ℝ) - 1) * b := by
  have h : ∀ j k : Fin M, (if j = k then a else b) = b + if j = k then a - b else 0 := by
    intro j k; split_ifs <;> ring
  simp_rw [h, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; ring

/-- General upper bound for a triangularly weighted sum of squared magnitudes on `rectZone Zx Zy`
when the diagonal zero-delay sidelobes vanish (`‖F j j 0 ν‖ = 0` for `ν ≠ 0`). -/
theorem weighted_sum_rectZone_le_of_zero_left_vanish {N M Zx Zy : ℕ}
    {F : Fin M → Fin M → ℤ → ℤ → ℂ} {θA θC : ℝ}
    (hZx : 1 ≤ Zx) (hZy : 1 ≤ Zy) (hθA : 0 ≤ θA) (hθC : 0 ≤ θC)
    (horigin : ∀ j : Fin M, ‖F j j 0 0‖ = (N : ℝ))
    (hzero_left : ∀ (j : Fin M) (p : ℤ × ℤ), p ∈ rectZone Zx Zy → p.1 = 0 → p.2 ≠ 0 →
      ‖F j j p.1 p.2‖ = 0)
    (hauto : ∀ (j : Fin M) (p : ℤ × ℤ), p ∈ rectZone Zx Zy → p.1 ≠ 0 → ‖F j j p.1 p.2‖ ≤ θA)
    (hcross : ∀ (j k : Fin M), j ≠ k → ∀ p ∈ rectZone Zx Zy, ‖F j k p.1 p.2‖ ≤ θC) :
    (∑ j : Fin M, ∑ k : Fin M, ∑ p ∈ rectZone Zx Zy,
        ((Zx : ℝ) - |(p.1 : ℝ)|) * ((Zy : ℝ) - |(p.2 : ℝ)|) * ‖F j k p.1 p.2‖ ^ 2) ≤
    (M : ℝ) * (Zx : ℝ) * (Zy : ℝ) * (N : ℝ) ^ 2 +
      (M : ℝ) * ((Zx : ℝ) ^ 2 * (Zy : ℝ) ^ 2 - (Zx : ℝ) * (Zy : ℝ) ^ 2) * θA ^ 2 +
      (M : ℝ) * ((M : ℝ) - 1) * (Zx : ℝ) ^ 2 * (Zy : ℝ) ^ 2 * θC ^ 2 := by
  simp_rw [← rectZoneWeight_def]
  have hjk_le : ∀ j k : Fin M,
      (∑ p ∈ rectZone Zx Zy, rectZoneWeight Zx Zy p * ‖F j k p.1 p.2‖ ^ 2) ≤
        if j = k then
          (Zx : ℝ) * (Zy : ℝ) * (N : ℝ) ^ 2 +
            ((Zx : ℝ) ^ 2 * (Zy : ℝ) ^ 2 - (Zx : ℝ) * (Zy : ℝ) ^ 2) * θA ^ 2
        else (Zx : ℝ) ^ 2 * (Zy : ℝ) ^ 2 * θC ^ 2 := by
    intro j k; by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte]
      have hpt : ∀ p ∈ rectZone Zx Zy,
          rectZoneWeight Zx Zy p * ‖F j j p.1 p.2‖ ^ 2 ≤
            (if p = (0, 0) then rectZoneWeight Zx Zy p * (N : ℝ) ^ 2 else 0) +
              (rectZoneWeight Zx Zy p -
                if p.1 = 0 then rectZoneWeight Zx Zy p else 0) * θA ^ 2 := by
        intro p hp; have hw : 0 ≤ rectZoneWeight Zx Zy p := rectZoneWeight_nonneg hp
        by_cases hp1 : p.1 = 0
        · by_cases hp2 : p.2 = 0
          · have hp0 : p = (0, 0) := Prod.ext hp1 hp2; subst hp0; simp [horigin j]
          · have hp0 : p ≠ (0, 0) := fun h ↦ hp2 (congrArg Prod.snd h)
            rw [hzero_left j p hp hp1 hp2]; simp [hp0, hp1]
        · have hp0 : p ≠ (0, 0) := fun h ↦ hp1 (congrArg Prod.fst h)
          simp only [hp0, hp1, ↓reduceIte, sub_zero, zero_add]
          have hsq : ‖F j j p.1 p.2‖ ^ 2 ≤ θA ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hθA]; exact hauto j p hp hp1)
          exact mul_le_mul_of_nonneg_left hsq hw
      calc (∑ p ∈ rectZone Zx Zy, rectZoneWeight Zx Zy p * ‖F j j p.1 p.2‖ ^ 2)
        _ ≤ ∑ p ∈ rectZone Zx Zy,
              ((if p = (0, 0) then rectZoneWeight Zx Zy p * (N : ℝ) ^ 2 else 0) +
                (rectZoneWeight Zx Zy p -
                  if p.1 = 0 then rectZoneWeight Zx Zy p else 0) * θA ^ 2) :=
            Finset.sum_le_sum hpt
        _ = (Zx : ℝ) * (Zy : ℝ) * (N : ℝ) ^ 2 +
              ((Zx : ℝ) ^ 2 * (Zy : ℝ) ^ 2 - (Zx : ℝ) * (Zy : ℝ) ^ 2) * θA ^ 2 := by
            rw [Finset.sum_add_distrib, sum_rectZone_origin_weight hZx hZy ((N : ℝ) ^ 2),
              ← Finset.sum_mul, Finset.sum_sub_distrib]
            simp_rw [rectZoneWeight_def]
            rw [sum_rectZone_weights]
            simp_rw [← rectZoneWeight_def]
            rw [sum_rectZone_zero_left_weights hZx]
    · simp only [hjk, ↓reduceIte]
      calc (∑ p ∈ rectZone Zx Zy, rectZoneWeight Zx Zy p * ‖F j k p.1 p.2‖ ^ 2)
        _ ≤ ∑ p ∈ rectZone Zx Zy, rectZoneWeight Zx Zy p * θC ^ 2 := Finset.sum_le_sum fun p hp ↦
            mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hθC]; exact hcross j k hjk p hp))
              (rectZoneWeight_nonneg hp)
        _ = (Zx : ℝ) ^ 2 * (Zy : ℝ) ^ 2 * θC ^ 2 := by
            rw [← Finset.sum_mul]
            simp_rw [rectZoneWeight_def]
            rw [sum_rectZone_weights]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin M))) ↦
    Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin M))) ↦ hjk_le j k
  rw [sum_fin_pair_ite] at hsum; linarith

/-- General upper bound for a triangularly weighted sum of squared magnitudes on `rectZone Zx Zy`
using only the origin peak `‖F j j 0 0‖ = N` and uniform sidelobe bound `θ`. -/
theorem weighted_sum_rectZone_le_of_origin_peak {N M Zx Zy : ℕ}
    {F : Fin M → Fin M → ℤ → ℤ → ℂ} {θ : ℝ}
    (hZx : 1 ≤ Zx) (hZy : 1 ≤ Zy) (hθ : 0 ≤ θ)
    (horigin : ∀ j : Fin M, ‖F j j 0 0‖ = (N : ℝ))
    (hauto : ∀ (j : Fin M) (p : ℤ × ℤ), p ∈ rectZone Zx Zy → p ≠ (0, 0) → ‖F j j p.1 p.2‖ ≤ θ)
    (hcross : ∀ (j k : Fin M), j ≠ k → ∀ p ∈ rectZone Zx Zy, ‖F j k p.1 p.2‖ ≤ θ) :
    (∑ j : Fin M, ∑ k : Fin M, ∑ p ∈ rectZone Zx Zy,
        ((Zx : ℝ) - |(p.1 : ℝ)|) * ((Zy : ℝ) - |(p.2 : ℝ)|) * ‖F j k p.1 p.2‖ ^ 2) ≤
    (M : ℝ) * (Zx : ℝ) * (Zy : ℝ) * (N : ℝ) ^ 2 +
      (M : ℝ) * (Zx : ℝ) * (Zy : ℝ) * ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) - 1) * θ ^ 2 := by
  simp_rw [← rectZoneWeight_def]
  have hjk_le : ∀ j k : Fin M,
      (∑ p ∈ rectZone Zx Zy, rectZoneWeight Zx Zy p * ‖F j k p.1 p.2‖ ^ 2) ≤
        if j = k then
          (Zx : ℝ) * (Zy : ℝ) * (N : ℝ) ^ 2 +
            ((Zx : ℝ) ^ 2 * (Zy : ℝ) ^ 2 - (Zx : ℝ) * (Zy : ℝ) * 1) * θ ^ 2
        else (Zx : ℝ) ^ 2 * (Zy : ℝ) ^ 2 * θ ^ 2 := by
    intro j k; by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte]
      have hpt : ∀ p ∈ rectZone Zx Zy,
          rectZoneWeight Zx Zy p * ‖F j j p.1 p.2‖ ^ 2 ≤
            (if p = (0, 0) then rectZoneWeight Zx Zy p * (N : ℝ) ^ 2 else 0) +
              (rectZoneWeight Zx Zy p -
                if p = (0, 0) then rectZoneWeight Zx Zy p * 1 else 0) * θ ^ 2 := by
        intro p hp; have hw : 0 ≤ rectZoneWeight Zx Zy p := rectZoneWeight_nonneg hp
        by_cases hp0 : p = (0, 0)
        · subst hp0; simp [horigin j]
        · simp only [hp0, ↓reduceIte, sub_zero, zero_add]
          have hsq : ‖F j j p.1 p.2‖ ^ 2 ≤ θ ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hθ]; exact hauto j p hp hp0)
          exact mul_le_mul_of_nonneg_left hsq hw
      calc (∑ p ∈ rectZone Zx Zy, rectZoneWeight Zx Zy p * ‖F j j p.1 p.2‖ ^ 2)
        _ ≤ ∑ p ∈ rectZone Zx Zy,
              ((if p = (0, 0) then rectZoneWeight Zx Zy p * (N : ℝ) ^ 2 else 0) +
                (rectZoneWeight Zx Zy p -
                  if p = (0, 0) then rectZoneWeight Zx Zy p * 1 else 0) * θ ^ 2) :=
            Finset.sum_le_sum hpt
        _ = (Zx : ℝ) * (Zy : ℝ) * (N : ℝ) ^ 2 +
              ((Zx : ℝ) ^ 2 * (Zy : ℝ) ^ 2 - (Zx : ℝ) * (Zy : ℝ) * 1) * θ ^ 2 := by
            rw [Finset.sum_add_distrib, sum_rectZone_origin_weight hZx hZy ((N : ℝ) ^ 2),
              ← Finset.sum_mul, Finset.sum_sub_distrib]
            simp_rw [rectZoneWeight_def]
            rw [sum_rectZone_weights]
            simp_rw [← rectZoneWeight_def]
            rw [sum_rectZone_origin_weight hZx hZy 1]
    · simp only [hjk, ↓reduceIte]
      calc (∑ p ∈ rectZone Zx Zy, rectZoneWeight Zx Zy p * ‖F j k p.1 p.2‖ ^ 2)
        _ ≤ ∑ p ∈ rectZone Zx Zy, rectZoneWeight Zx Zy p * θ ^ 2 := Finset.sum_le_sum fun p hp ↦
            mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hθ]; exact hcross j k hjk p hp))
              (rectZoneWeight_nonneg hp)
        _ = (Zx : ℝ) ^ 2 * (Zy : ℝ) ^ 2 * θ ^ 2 := by
            rw [← Finset.sum_mul]
            simp_rw [rectZoneWeight_def]
            rw [sum_rectZone_weights]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin M))) ↦
    Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin M))) ↦ hjk_le j k
  rw [sum_fin_pair_ite] at hsum; linarith

/-! ### 2. Frobenius / Gram Matrix Identities (Section IV-A, Eqs. 23–26) -/

private lemma star_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    star (ZMod.stdAddChar (N := N) x : ℂ) = ZMod.stdAddChar (N := N) (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj, Complex.star_def]

private lemma mul_star_self_eq_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma periodicCrossAmbiguity_sub_norm_sq_eq {N : ℕ} [NeZero N]
    (a b : ZMod N → ℂ) (τ₁ τ₂ ν₁ ν₂ : ZMod N) :
    (((‖periodicCrossAmbiguity a b (τ₂ - τ₁) (ν₁ - ν₂)‖ ^ 2 : ℝ) : ℂ)) =
      ∑ t : ZMod N, ∑ s : ZMod N,
        (a (t + τ₁) * star (a (s + τ₁)) * (ZMod.stdAddChar (N := N) (ν₁ * (t - s)) : ℂ)) *
          star (b (t + τ₂) * star (b (s + τ₂)) *
            (ZMod.stdAddChar (N := N) (ν₂ * (t - s)) : ℂ)) := by
  rw [← mul_star_self_eq_norm_sq]
  have hshift :
      periodicCrossAmbiguity a b (τ₂ - τ₁) (ν₁ - ν₂) =
        ∑ t : ZMod N, a (t + τ₁) * star (b (t + τ₂)) *
          (ZMod.stdAddChar (N := N) ((ν₁ - ν₂) * (t + τ₁)) : ℂ) := by
    rw [periodicCrossAmbiguity_def]
    refine (Fintype.sum_equiv (Equiv.addRight τ₁) _ _ fun t ↦ ?_).symm
    change a (t + τ₁) * star (b (t + τ₂)) *
        (ZMod.stdAddChar (N := N) ((ν₁ - ν₂) * (t + τ₁)) : ℂ) =
      a (t + τ₁) * star (b (t + τ₁ + (τ₂ - τ₁))) *
        (ZMod.stdAddChar (N := N) ((ν₁ - ν₂) * (t + τ₁)) : ℂ)
    have hadd : t + τ₁ + (τ₂ - τ₁) = t + τ₂ := by ring
    rw [hadd]
  rw [hshift, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [star_mul', star_star, star_stdAddChar]
  have hchar :
      (ZMod.stdAddChar (N := N) ((ν₁ - ν₂) * (t + τ₁)) : ℂ) *
        (ZMod.stdAddChar (N := N) (-((ν₁ - ν₂) * (s + τ₁))) : ℂ) =
      (ZMod.stdAddChar (N := N) (ν₁ * (t - s)) : ℂ) *
        (ZMod.stdAddChar (N := N) (-(ν₂ * (t - s))) : ℂ) := by
    simp_rw [← AddChar.map_add_eq_mul]; congr 1; ring
  calc
    a (t + τ₁) * star (b (t + τ₂)) *
        (ZMod.stdAddChar (N := N) ((ν₁ - ν₂) * (t + τ₁)) : ℂ) *
        (star (a (s + τ₁)) * b (s + τ₂) *
          (ZMod.stdAddChar (N := N) (-((ν₁ - ν₂) * (s + τ₁))) : ℂ))
      = a (t + τ₁) * star (b (t + τ₂)) * star (a (s + τ₁)) * b (s + τ₂) *
          ((ZMod.stdAddChar (N := N) ((ν₁ - ν₂) * (t + τ₁)) : ℂ) *
            (ZMod.stdAddChar (N := N) (-((ν₁ - ν₂) * (s + τ₁))) : ℂ)) := by ring
    _ = (a (t + τ₁) * star (a (s + τ₁)) * (ZMod.stdAddChar (N := N) (ν₁ * (t - s)) : ℂ)) *
          (star (b (t + τ₂)) * b (s + τ₂) *
            (ZMod.stdAddChar (N := N) (-(ν₂ * (t - s))) : ℂ)) := by rw [hchar]; ring

private lemma sum_comm_zmod2 {N : ℕ} [NeZero N] {ι : Type*} (s : Finset ι)
    (f : ι → ZMod N → ZMod N → ℂ) :
    ∑ i ∈ s, ∑ t : ZMod N, ∑ u : ZMod N, f i t u =
      ∑ t : ZMod N, ∑ u : ZMod N, ∑ i ∈ s, f i t u := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_mul_star_factor {M Zx Zy : ℕ} (A : Fin M → ℕ → ℕ → ℂ) :
    (∑ j : Fin M, ∑ k : Fin M,
      ∑ τ₁ ∈ Finset.range Zx, ∑ τ₂ ∈ Finset.range Zx,
      ∑ ν₁ ∈ Finset.range Zy, ∑ ν₂ ∈ Finset.range Zy,
        A j ν₁ τ₁ * star (A k ν₂ τ₂)) =
    (∑ j : Fin M, ∑ ν₁ ∈ Finset.range Zy, ∑ τ₁ ∈ Finset.range Zx, A j ν₁ τ₁) *
      star (∑ k : Fin M, ∑ ν₂ ∈ Finset.range Zy, ∑ τ₂ ∈ Finset.range Zx, A k ν₂ τ₂) := by
  have hν : ∀ (j k : Fin M) (τ₁ τ₂ : ℕ),
      (∑ ν₁ ∈ Finset.range Zy, ∑ ν₂ ∈ Finset.range Zy, A j ν₁ τ₁ * star (A k ν₂ τ₂)) =
      (∑ ν₁ ∈ Finset.range Zy, A j ν₁ τ₁) * star (∑ ν₂ ∈ Finset.range Zy, A k ν₂ τ₂) := by
    intro j k τ₁ τ₂
    rw [star_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ν₁ _ ↦ (Finset.mul_sum _ _ _).symm
  simp_rw [hν]
  have hτ : ∀ j k : Fin M,
      (∑ τ₁ ∈ Finset.range Zx, ∑ τ₂ ∈ Finset.range Zx,
        (∑ ν₁ ∈ Finset.range Zy, A j ν₁ τ₁) * star (∑ ν₂ ∈ Finset.range Zy, A k ν₂ τ₂)) =
      (∑ ν₁ ∈ Finset.range Zy, ∑ τ₁ ∈ Finset.range Zx, A j ν₁ τ₁) *
        star (∑ ν₂ ∈ Finset.range Zy, ∑ τ₂ ∈ Finset.range Zx, A k ν₂ τ₂) := by
    intro j k
    rw [Finset.sum_comm (s := Finset.range Zy),
      Finset.sum_comm (s := Finset.range Zy) (t := Finset.range Zx), star_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun τ₁ _ ↦ (Finset.mul_sum _ _ _).symm
  simp_rw [hτ]
  rw [star_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm

/-- Frobenius/Gram matrix identity for periodic cross-ambiguity sums: the sum of squared periodic
cross-ambiguity magnitudes over all sequence pairs and shift pairs in
`Finset.range Zx × Finset.range Zy` equals the row-Gram energy sum over
$t, s \in \mathrm{ZMod}\, N$. -/
theorem sum_periodicCrossAmbiguity_norm_sq_gram_identity {N M Zx Zy : ℕ} [NeZero N]
    (u : Fin M → ZMod N → ℂ) :
    ∑ j : Fin M, ∑ k : Fin M,
      ∑ τ₁ ∈ Finset.range Zx, ∑ τ₂ ∈ Finset.range Zx,
      ∑ ν₁ ∈ Finset.range Zy, ∑ ν₂ ∈ Finset.range Zy,
        ‖periodicCrossAmbiguity (u j) (u k) ((τ₁ : ZMod N) - (τ₂ : ZMod N))
          ((ν₁ : ZMod N) - (ν₂ : ZMod N))‖ ^ 2 =
    ∑ t : ZMod N, ∑ s : ZMod N,
      ‖∑ j : Fin M, ∑ ν ∈ Finset.range Zy, ∑ τ ∈ Finset.range Zx,
        u j (t + (τ : ZMod N)) * star (u j (s + (τ : ZMod N))) *
          (ZMod.stdAddChar (N := N) ((ν : ZMod N) * (t - s)) : ℂ)‖ ^ 2 := by
  have hswap :
      (∑ j : Fin M, ∑ k : Fin M,
        ∑ τ₁ ∈ Finset.range Zx, ∑ τ₂ ∈ Finset.range Zx,
        ∑ ν₁ ∈ Finset.range Zy, ∑ ν₂ ∈ Finset.range Zy,
          ‖periodicCrossAmbiguity (u j) (u k) ((τ₁ : ZMod N) - (τ₂ : ZMod N))
            ((ν₁ : ZMod N) - (ν₂ : ZMod N))‖ ^ 2) =
      ∑ j : Fin M, ∑ k : Fin M,
        ∑ τ₁ ∈ Finset.range Zx, ∑ τ₂ ∈ Finset.range Zx,
        ∑ ν₁ ∈ Finset.range Zy, ∑ ν₂ ∈ Finset.range Zy,
          ‖periodicCrossAmbiguity (u j) (u k) ((τ₂ : ZMod N) - (τ₁ : ZMod N))
            ((ν₁ : ZMod N) - (ν₂ : ZMod N))‖ ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum]
  simp_rw [periodicCrossAmbiguity_sub_norm_sq_eq, ← mul_star_self_eq_norm_sq, sum_comm_zmod2]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  exact sum_mul_star_factor (fun j ν τ ↦
    u j (t + (τ : ZMod N)) * star (u j (s + (τ : ZMod N))) *
      (ZMod.stdAddChar (N := N) ((ν : ZMod N) * (t - s)) : ℂ))

/-- Weighted rectangular-zone Gram identity: the triangularly weighted sum of squared periodic
cross-ambiguity magnitudes over `rectZone Zx Zy` equals the row-Gram energy sum. -/
theorem weighted_sum_periodicCrossAmbiguity_eq_gram {N M Zx Zy : ℕ} [NeZero N]
    (u : Fin M → ZMod N → ℂ) :
    ∑ j : Fin M, ∑ k : Fin M, ∑ p ∈ rectZone Zx Zy,
      ((Zx : ℝ) - |(p.1 : ℝ)|) * ((Zy : ℝ) - |(p.2 : ℝ)|) *
        ‖periodicCrossAmbiguity (u j) (u k) (p.1 : ZMod N) (p.2 : ZMod N)‖ ^ 2 =
    ∑ t : ZMod N, ∑ s : ZMod N,
      ‖∑ j : Fin M, ∑ ν ∈ Finset.range Zy, ∑ τ ∈ Finset.range Zx,
        u j (t + (τ : ZMod N)) * star (u j (s + (τ : ZMod N))) *
          (ZMod.stdAddChar (N := N) ((ν : ZMod N) * (t - s)) : ℂ)‖ ^ 2 := by
  rw [← sum_periodicCrossAmbiguity_norm_sq_gram_identity]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have h := sum_range_prod_sub Zx Zy (fun τ ν ↦
    ‖periodicCrossAmbiguity (u j) (u k) (τ : ZMod N) (ν : ZMod N)‖ ^ 2)
  simpa only [Int.cast_sub, Int.cast_natCast] using h.symm

/-- For a unimodular sequence family $u$, the row-Gram energy sum decomposes into the diagonal
contribution $N (M Z_x Z_y)^2$ at $t = s$ plus the off-diagonal energy sum over $s \ne t$. -/
theorem unimodular_gram_eq_diag_add_offDiag {N M Zx Zy : ℕ} [NeZero N]
    {u : Fin M → ZMod N → ℂ} (hu : IsUnimodularFamily u) :
    (∑ t : ZMod N, ∑ s : ZMod N,
      ‖∑ j : Fin M, ∑ ν ∈ Finset.range Zy, ∑ τ ∈ Finset.range Zx,
        u j (t + (τ : ZMod N)) * star (u j (s + (τ : ZMod N))) *
          (ZMod.stdAddChar (N := N) ((ν : ZMod N) * (t - s)) : ℂ)‖ ^ 2) =
    (N : ℝ) * ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ)) ^ 2 +
      ∑ t : ZMod N, ∑ s ∈ Finset.univ.erase t,
        ‖∑ j : Fin M, ∑ ν ∈ Finset.range Zy, ∑ τ ∈ Finset.range Zx,
          u j (t + (τ : ZMod N)) * star (u j (s + (τ : ZMod N))) *
            (ZMod.stdAddChar (N := N) ((ν : ZMod N) * (t - s)) : ℂ)‖ ^ 2 := by
  have hsplit : ∀ t : ZMod N,
      (∑ s : ZMod N,
        ‖∑ j : Fin M, ∑ ν ∈ Finset.range Zy, ∑ τ ∈ Finset.range Zx,
          u j (t + (τ : ZMod N)) * star (u j (s + (τ : ZMod N))) *
            (ZMod.stdAddChar (N := N) ((ν : ZMod N) * (t - s)) : ℂ)‖ ^ 2) =
      ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ)) ^ 2 +
        ∑ s ∈ Finset.univ.erase t,
          ‖∑ j : Fin M, ∑ ν ∈ Finset.range Zy, ∑ τ ∈ Finset.range Zx,
            u j (t + (τ : ZMod N)) * star (u j (s + (τ : ZMod N))) *
              (ZMod.stdAddChar (N := N) ((ν : ZMod N) * (t - s)) : ℂ)‖ ^ 2 := by
    intro t
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)]
    congr 1
    have hdiag :
        (∑ j : Fin M, ∑ ν ∈ Finset.range Zy, ∑ τ ∈ Finset.range Zx,
          u j (t + (τ : ZMod N)) * star (u j (t + (τ : ZMod N))) *
            (ZMod.stdAddChar (N := N) ((ν : ZMod N) * (t - t)) : ℂ)) =
        (((M : ℝ) * (Zx : ℝ) * (Zy : ℝ) : ℝ) : ℂ) := by
      simp only [sub_self, mul_zero, AddChar.map_zero_eq_one, mul_one]
      simp_rw [(hu _).mul_star_self]
      simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      push_cast; ring
    rw [hdiag, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

/-- Lower bound on the triangularly weighted periodic cross-ambiguity sum over `rectZone Zx Zy` for
any unimodular sequence family $u$: the weighted sum is at least $N (M Z_x Z_y)^2$. -/
theorem unimodular_weighted_sum_periodicCrossAmbiguity_ge {N M Zx Zy : ℕ} [NeZero N]
    {u : Fin M → ZMod N → ℂ} (hu : IsUnimodularFamily u) :
    (N : ℝ) * ((M : ℝ) * (Zx : ℝ) * (Zy : ℝ)) ^ 2 ≤
      ∑ j : Fin M, ∑ k : Fin M, ∑ p ∈ rectZone Zx Zy,
        ((Zx : ℝ) - |(p.1 : ℝ)|) * ((Zy : ℝ) - |(p.2 : ℝ)|) *
          ‖periodicCrossAmbiguity (u j) (u k) (p.1 : ZMod N) (p.2 : ZMod N)‖ ^ 2 := by
  rw [weighted_sum_periodicCrossAmbiguity_eq_gram, unimodular_gram_eq_diag_add_offDiag hu]
  have hnonneg :
      0 ≤ ∑ t : ZMod N, ∑ s ∈ Finset.univ.erase t,
        ‖∑ j : Fin M, ∑ ν ∈ Finset.range Zy, ∑ τ ∈ Finset.range Zx,
          u j (t + (τ : ZMod N)) * star (u j (s + (τ : ZMod N))) *
            (ZMod.stdAddChar (N := N) ((ν : ZMod N) * (t - s)) : ℂ)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-! ### 3. General Finite Gram-Diagonal Inequality and Cauchy–Schwarz Bound -/

/-- General Frobenius Gram inequality: for a matrix $W : \iota \times \rho \to \mathbb{C}$,
the sum of squared row-norms $\sum_{r \in s_R} (\sum_{i \in s_I} \|W_{i,r}\|^2)^2$ is at most
the Gram-matrix Frobenius norm
$\sum_{i, j \in s_I} \|\sum_{r \in s_R} W_{i,r} \overline{W_{j,r}}\|^2$. -/
theorem sum_diag_sq_le_sum_inner_sq {ι ρ : Type*}
    (sI : Finset ι) (sR : Finset ρ) (W : ι → ρ → ℂ) :
    ∑ r ∈ sR, (∑ i ∈ sI, ‖W i r‖ ^ 2) ^ 2 ≤
      ∑ i ∈ sI, ∑ j ∈ sI, ‖∑ r ∈ sR, W i r * star (W j r)‖ ^ 2 := by
  have hgram :
      (∑ i ∈ sI, ∑ j ∈ sI, ‖∑ r ∈ sR, W i r * star (W j r)‖ ^ 2) =
        ∑ r ∈ sR, ∑ s ∈ sR, ‖∑ i ∈ sI, W i r * star (W i s)‖ ^ 2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum]
    simp_rw [← mul_star_self_eq_norm_sq]
    have h1 : ∀ i j : ι,
        (∑ r ∈ sR, W i r * star (W j r)) * star (∑ s ∈ sR, W i s * star (W j s)) =
          ∑ r ∈ sR, ∑ s ∈ sR,
            (W i r * star (W i s)) * star (W j r * star (W j s)) := by
      intro i j
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by simp only [star_mul', star_star]; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [star_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hgram]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  have hle :
      ‖∑ i ∈ sI, W i r * star (W i r)‖ ^ 2 ≤
        ∑ s ∈ sR, ‖∑ i ∈ sI, W i r * star (W i s)‖ ^ 2 :=
    Finset.single_le_sum (f := fun s ↦ ‖∑ i ∈ sI, W i r * star (W i s)‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) hr
  have hdiag :
      ‖∑ i ∈ sI, W i r * star (W i r)‖ ^ 2 = (∑ i ∈ sI, ‖W i r‖ ^ 2) ^ 2 := by
    simp_rw [mul_star_self_eq_norm_sq]
    rw [← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rwa [hdiag] at hle

/-- Cauchy–Schwarz bound on the squared total energy of a complex matrix $W : \iota \times \rho \to
\mathbb{C}$ in terms of $|s_R|$ and its Gram-matrix Frobenius norm. -/
theorem sq_sum_norm_sq_le_card_mul_sum_inner_sq {ι ρ : Type*}
    (sI : Finset ι) (sR : Finset ρ) (W : ι → ρ → ℂ) :
    (∑ i ∈ sI, ∑ r ∈ sR, ‖W i r‖ ^ 2) ^ 2 ≤
      (sR.card : ℝ) *
        ∑ i ∈ sI, ∑ j ∈ sI, ‖∑ r ∈ sR, W i r * star (W j r)‖ ^ 2 := by
  rw [Finset.sum_comm (s := sI) (t := sR)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq sR (fun _ ↦ (1 : ℝ))
    (fun r ↦ ∑ i ∈ sI, ‖W i r‖ ^ 2)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  exact le_trans hcs (mul_le_mul_of_nonneg_left (sum_diag_sq_le_sum_inner_sq sI sR W)
    (Nat.cast_nonneg _))

/-- Index-reordering identity for double sums over `Fin M × Finset.range Zx × Finset.range Zy`. -/
theorem sum_prod_three_reorder {M Zx Zy : ℕ}
    (f : Fin M → ℕ → ℕ → Fin M → ℕ → ℕ → ℝ) :
    (∑ x ∈ (Finset.univ : Finset (Fin M)) ×ˢ (Finset.range Zx ×ˢ Finset.range Zy),
      ∑ y ∈ (Finset.univ : Finset (Fin M)) ×ˢ (Finset.range Zx ×ˢ Finset.range Zy),
        f x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2) =
    ∑ j : Fin M, ∑ k : Fin M,
      ∑ τ₁ ∈ Finset.range Zx, ∑ τ₂ ∈ Finset.range Zx,
      ∑ ν₁ ∈ Finset.range Zy, ∑ ν₂ ∈ Finset.range Zy,
        f j τ₁ ν₁ k τ₂ ν₂ := by
  simp only [Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine (Finset.sum_congr rfl fun τ₁ _ ↦ Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun τ₁ _ ↦ Finset.sum_comm

end Papers.arxiv_2202_04793
