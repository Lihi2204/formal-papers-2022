module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alessandro Podo and Filippo Revello, "Integer solutions to the anomaly equations for a class of
chiral gauge theories", arXiv:2205.03428 (v3), https://arxiv.org/abs/2205.03428. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2205_03428.AnomalySystem

/-!
# Complete Classification of Integer Anomaly Solutions for `n_f = 2`

Formalizes Section 3.1 (`\label{eq:lin}`–`\label{eq:gn2}`) of Podo and Revello
(`arXiv:2205.03428v3`) under standard Lean axioms, completely classifying all integer solutions
`(p₁, p₂, q₁, q₂)` to the `n_f = 2` gauge anomaly cancellation system:

1. Explicit two-flavor expansion `isAnomalyCancelled_two_iff`, linear compatibility
   `twoFlavor_linear_compat` (`T₁ * d₂ = d₁ * T₂` when `p₁ + q₁ ≠ 0` and `d₂ ≠ 0`), and
   incompatible vectorlike reduction `twoFlavor_incompat_vectorlike` (`T₁ * d₂ ≠ d₁ * T₂`).
2. Equal-dimension (`d₁ = d₂ ≠ 0`, `T₁ = T₂`) classification `twoFlavor_equal_dim_classification`
   into the three vectorlike pairings `(q₁ = -p₁ ∧ q₂ = -p₂)`, `(p₂ = -p₁ ∧ q₂ = -q₁)`, and
   `(p₂ = -q₁ ∧ q₂ = -p₁)`.
3. Distinct-dimension (`d₂ > d₁ > 0`) conic reduction `twoFlavor_conic_reduction` to
   `twoFlavorConicForm d₁ d₂ (p₁ + q₁) (p₁ - q₁) (p₂ - q₂) = 0` with `p₂ - q₂ ≠ 0`.
4. Rational secant parametrization (`twoFlavorRawP₁`, `twoFlavorRawQ₁`, `twoFlavorRawP₂`,
   `twoFlavorRawQ₂`) and `gcd`-normalized integer parametrization (`twoFlavorMu₂`,
   `twoFlavorSolP₁`, `twoFlavorSolQ₁`, `twoFlavorSolP₂`, `twoFlavorSolQ₂`), with bidirectional
   soundness (`isAnomalyCancelled_twoFlavorRaw`, `isAnomalyCancelled_twoFlavorSol`, chirality),
   completeness (`twoFlavor_chiral_completeness`, `twoFlavor_classification`), and the genuine
   `𝔰𝔲(3)` witness `twoFlavor_classification_chiral_witness`.

## Source correspondence

- `integers.tex`, Section 3.1 (lines 134–198):
  `\label{eq:lin}`,
  `\label{eq:gn2}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_03428

open scoped BigOperators

/-! ### Explicit two-flavor system and linear compatibility -/

/-- Explicit polynomial form of `IsAnomalyCancelled` for `n_f = 2` flavors. -/
theorem isAnomalyCancelled_two_iff (d₁ d₂ T₁ T₂ p₁ p₂ q₁ q₂ : ℤ) :
    IsAnomalyCancelled ![d₁, d₂] ![T₁, T₂] ![p₁, p₂] ![q₁, q₂] ↔
      (p₁ + q₁) * T₁ + (p₂ + q₂) * T₂ = 0 ∧
      (p₁ + q₁) * d₁ + (p₂ + q₂) * d₂ = 0 ∧
      (p₁ ^ 3 + q₁ ^ 3) * d₁ + (p₂ ^ 3 + q₂ ^ 3) * d₂ = 0 := by
  rw [isAnomalyCancelled_def]
  simp [Fin.sum_univ_two]

/-- Linear compatibility: when `d₂ ≠ 0` and `p₁ + q₁ ≠ 0`, the two linear
anomaly equations imply `T₁ * d₂ = d₁ * T₂`. -/
theorem twoFlavor_linear_compat {d₁ d₂ T₁ T₂ p₁ p₂ q₁ q₂ : ℤ}
    (hT : (p₁ + q₁) * T₁ + (p₂ + q₂) * T₂ = 0)
    (hd : (p₁ + q₁) * d₁ + (p₂ + q₂) * d₂ = 0)
    (hd₂ : d₂ ≠ 0) (hpq₁ : p₁ + q₁ ≠ 0) :
    T₁ * d₂ = d₁ * T₂ := by
  have hid : (p₁ + q₁) * (d₂ * (T₁ * d₂) - d₂ * (d₁ * T₂)) =
      ((p₁ + q₁) * T₁ + (p₂ + q₂) * T₂) * d₂ ^ 2 -
      ((p₁ + q₁) * d₁ + (p₂ + q₂) * d₂) * (T₂ * d₂) := by
    ring
  rw [hT, hd, zero_mul, zero_mul, sub_self, mul_eq_zero] at hid
  rcases hid with h0 | h0
  · exact absurd h0 hpq₁
  · exact mul_left_cancel₀ hd₂ (sub_eq_zero.mp h0)

/-- When `d₂ ≠ 0`, `T₂ ≠ 0`, and `T₁ * d₂ = d₁ * T₂`, the two linear anomaly equations are
equivalent. -/
theorem twoFlavor_linear_equiv {d₁ d₂ T₁ T₂ p₁ p₂ q₁ q₂ : ℤ}
    (hd₂ : d₂ ≠ 0) (hT₂ : T₂ ≠ 0) (hcompat : T₁ * d₂ = d₁ * T₂) :
    (p₁ + q₁) * T₁ + (p₂ + q₂) * T₂ = 0 ↔
      (p₁ + q₁) * d₁ + (p₂ + q₂) * d₂ = 0 := by
  have hid : ((p₁ + q₁) * T₁ + (p₂ + q₂) * T₂) * d₂ -
      ((p₁ + q₁) * d₁ + (p₂ + q₂) * d₂) * T₂ =
      (p₁ + q₁) * (T₁ * d₂ - d₁ * T₂) := by
    ring
  rw [hcompat, sub_self, mul_zero, sub_eq_zero] at hid
  constructor
  · intro hT
    rw [hT, zero_mul] at hid
    exact (mul_eq_zero.mp hid.symm).resolve_right hT₂
  · intro hd
    rw [hd, zero_mul] at hid
    exact (mul_eq_zero.mp hid).resolve_right hd₂

/-- Incompatible linear determinants (`\label{eq:lin}`, line 139): if `T₁ * d₂ ≠ d₁ * T₂`, then
every solution of `IsAnomalyCancelled ![d₁, d₂] ![T₁, T₂] ![p₁, p₂] ![q₁, q₂]` is vectorlike
(`q₁ = -p₁ ∧ q₂ = -p₂`). -/
theorem twoFlavor_incompat_vectorlike {d₁ d₂ T₁ T₂ p₁ p₂ q₁ q₂ : ℤ}
    (hT : T₁ * d₂ ≠ d₁ * T₂) :
    IsAnomalyCancelled ![d₁, d₂] ![T₁, T₂] ![p₁, p₂] ![q₁, q₂] ↔
      q₁ = -p₁ ∧ q₂ = -p₂ := by
  rw [isAnomalyCancelled_two_iff]
  constructor
  · rintro ⟨hT_eq, hd_eq, _⟩
    have hdet : T₁ * d₂ - d₁ * T₂ ≠ 0 := sub_ne_zero.mpr hT
    have hpq₁_mul : (p₁ + q₁) * (T₁ * d₂ - d₁ * T₂) = 0 := by
      calc
        (p₁ + q₁) * (T₁ * d₂ - d₁ * T₂) =
            ((p₁ + q₁) * T₁ + (p₂ + q₂) * T₂) * d₂ -
            ((p₁ + q₁) * d₁ + (p₂ + q₂) * d₂) * T₂ := by ring
        _ = 0 := by rw [hT_eq, hd_eq]; ring
    have hpq₂_mul : (p₂ + q₂) * (T₁ * d₂ - d₁ * T₂) = 0 := by
      calc
        (p₂ + q₂) * (T₁ * d₂ - d₁ * T₂) =
            ((p₁ + q₁) * d₁ + (p₂ + q₂) * d₂) * T₁ -
            ((p₁ + q₁) * T₁ + (p₂ + q₂) * T₂) * d₁ := by ring
        _ = 0 := by rw [hd_eq, hT_eq]; ring
    have hpq₁ : p₁ + q₁ = 0 := (mul_eq_zero.mp hpq₁_mul).resolve_right hdet
    have hpq₂ : p₂ + q₂ = 0 := (mul_eq_zero.mp hpq₂_mul).resolve_right hdet
    exact ⟨eq_neg_of_add_eq_zero_right hpq₁, eq_neg_of_add_eq_zero_right hpq₂⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨by ring, by ring, by ring⟩

/-! ### Equal-dimension classification (`d₁ = d₂`) -/

/-- Equal-dimension classification: when `d₁ = d₂`, `d₁ ≠ 0`, and `T₁ = T₂`,
every integer solution falls into one of the three vectorlike pairings of the four `U(1)`
charges. -/
theorem twoFlavor_equal_dim_classification {d₁ T₁ p₁ p₂ q₁ q₂ : ℤ}
    (hd₁ : d₁ ≠ 0) :
    IsAnomalyCancelled ![d₁, d₁] ![T₁, T₁] ![p₁, p₂] ![q₁, q₂] ↔
      (q₁ = -p₁ ∧ q₂ = -p₂) ∨ (p₂ = -p₁ ∧ q₂ = -q₁) ∨ (p₂ = -q₁ ∧ q₂ = -p₁) := by
  rw [isAnomalyCancelled_two_iff]
  constructor
  · rintro ⟨_, hd, hcub⟩
    have hsum : p₁ + q₁ + p₂ + q₂ = 0 := by
      have hmul : (p₁ + q₁ + p₂ + q₂) * d₁ = 0 := by
        calc
          (p₁ + q₁ + p₂ + q₂) * d₁ = (p₁ + q₁) * d₁ + (p₂ + q₂) * d₁ := by ring
          _ = 0 := hd
      exact (mul_eq_zero.mp hmul).resolve_right hd₁
    have hcub0 : p₁ ^ 3 + q₁ ^ 3 + p₂ ^ 3 + q₂ ^ 3 = 0 := by
      have hmul : (p₁ ^ 3 + q₁ ^ 3 + p₂ ^ 3 + q₂ ^ 3) * d₁ = 0 := by
        calc
          (p₁ ^ 3 + q₁ ^ 3 + p₂ ^ 3 + q₂ ^ 3) * d₁ =
              (p₁ ^ 3 + q₁ ^ 3) * d₁ + (p₂ ^ 3 + q₂ ^ 3) * d₁ := by ring
          _ = 0 := hcub
      exact (mul_eq_zero.mp hmul).resolve_right hd₁
    have hq₂ : q₂ = -(p₁ + q₁ + p₂) := by linarith
    have hfac : -3 * (p₁ + q₁) * (p₁ + p₂) * (q₁ + p₂) = 0 := by
      calc
        -3 * (p₁ + q₁) * (p₁ + p₂) * (q₁ + p₂) =
            p₁ ^ 3 + q₁ ^ 3 + p₂ ^ 3 + (-(p₁ + q₁ + p₂)) ^ 3 := by ring
        _ = p₁ ^ 3 + q₁ ^ 3 + p₂ ^ 3 + q₂ ^ 3 := by rw [← hq₂]
        _ = 0 := hcub0
    rcases mul_eq_zero.mp hfac with h12 | hq₁p₂
    · rcases mul_eq_zero.mp h12 with h1 | hp₁p₂
      · rcases mul_eq_zero.mp h1 with h3 | hp₁q₁
        · norm_num at h3
        · left
          refine ⟨by linarith, by linarith⟩
      · right; left
        refine ⟨by linarith, by linarith⟩
    · right; right
      refine ⟨by linarith, by linarith⟩
  · rintro (⟨hq₁, hq₂⟩ | ⟨hp₂, hq₂⟩ | ⟨hp₂, hq₂⟩) <;>
      subst_vars <;>
      refine ⟨by ring, by ring, by ring⟩

/-- Corollary of `twoFlavor_equal_dim_classification` formulated with explicit `d₁ = d₂` and
`T₁ = T₂` hypotheses. -/
theorem twoFlavor_equal_dim_classification_of_eq {d₁ d₂ T₁ T₂ p₁ p₂ q₁ q₂ : ℤ}
    (hd : d₁ = d₂) (hd₁ : d₁ ≠ 0) (hT : T₁ = T₂) :
    IsAnomalyCancelled ![d₁, d₂] ![T₁, T₂] ![p₁, p₂] ![q₁, q₂] ↔
      (q₁ = -p₁ ∧ q₂ = -p₂) ∨ (p₂ = -p₁ ∧ q₂ = -q₁) ∨ (p₂ = -q₁ ∧ q₂ = -p₁) := by
  subst hd hT
  exact twoFlavor_equal_dim_classification hd₁

/-! ### Conic reduction for distinct dimensions (`d₂ > d₁ > 0`) -/

/-- The homogeneous ternary quadratic form `Q(X, Y, Z) = (d₂² - d₁²) X² + 3 d₂² Y² - 3 d₂² Z²`
defining the conic in `\label{eq:nf2}` with `X = p₁ + q₁`, `Y = p₁ - q₁`, `Z = p₂ - q₂`. -/
def twoFlavorConicForm (d₁ d₂ X Y Z : ℤ) : ℤ :=
  (d₂ ^ 2 - d₁ ^ 2) * X ^ 2 + 3 * d₂ ^ 2 * Y ^ 2 - 3 * d₂ ^ 2 * Z ^ 2

@[simp, grind =]
theorem twoFlavorConicForm_apply (d₁ d₂ X Y Z : ℤ) :
    twoFlavorConicForm d₁ d₂ X Y Z =
      (d₂ ^ 2 - d₁ ^ 2) * X ^ 2 + 3 * d₂ ^ 2 * Y ^ 2 - 3 * d₂ ^ 2 * Z ^ 2 := by
  rw [twoFlavorConicForm]

/-- Reduction of the `n_f = 2` chiral anomaly system (`p₁ + q₁ ≠ 0`) to the linear dimension
relation and the homogeneous conic equation `\label{eq:nf2}` in homogeneous coordinates
`\label{eq:homogeneous_coord}`. -/
theorem twoFlavor_conic_reduction {d₁ d₂ T₁ T₂ p₁ p₂ q₁ q₂ : ℤ}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hT : T₁ * d₂ = d₁ * T₂) (hpq₁ : p₁ + q₁ ≠ 0) :
    IsAnomalyCancelled ![d₁, d₂] ![T₁, T₂] ![p₁, p₂] ![q₁, q₂] ↔
      (p₁ + q₁) * d₁ + (p₂ + q₂) * d₂ = 0 ∧
      twoFlavorConicForm d₁ d₂ (p₁ + q₁) (p₁ - q₁) (p₂ - q₂) = 0 := by
  rw [isAnomalyCancelled_two_iff]
  constructor
  · rintro ⟨_, hd, hcub⟩
    refine ⟨hd, ?_⟩
    have hlin2 : (p₂ + q₂) * d₂ = -(p₁ + q₁) * d₁ := by linarith
    have hid : d₁ * (p₁ + q₁) *
        twoFlavorConicForm d₁ d₂ (p₁ + q₁) (p₁ - q₁) (p₂ - q₂) = 0 := by
      calc
        d₁ * (p₁ + q₁) * twoFlavorConicForm d₁ d₂ (p₁ + q₁) (p₁ - q₁) (p₂ - q₂) =
            d₂ ^ 2 * d₁ * (p₁ + q₁) * ((p₁ + q₁) ^ 2 + 3 * (p₁ - q₁) ^ 2) +
            (-(p₁ + q₁) * d₁) * ((-(p₁ + q₁) * d₁) ^ 2 + 3 * d₂ ^ 2 * (p₂ - q₂) ^ 2) := by
          simp only [twoFlavorConicForm_apply]
          ring
        _ = d₂ ^ 2 * d₁ * (p₁ + q₁) * ((p₁ + q₁) ^ 2 + 3 * (p₁ - q₁) ^ 2) +
            ((p₂ + q₂) * d₂) * (((p₂ + q₂) * d₂) ^ 2 + 3 * d₂ ^ 2 * (p₂ - q₂) ^ 2) := by
          rw [← hlin2]
        _ = 4 * d₂ ^ 2 * ((p₁ ^ 3 + q₁ ^ 3) * d₁ + (p₂ ^ 3 + q₂ ^ 3) * d₂) := by ring
        _ = 0 := by rw [hcub, mul_zero]
    rcases mul_eq_zero.mp hid with h12 | hQ
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact absurd h1 hd₁
      · exact absurd h2 hpq₁
    · exact hQ
  · rintro ⟨hd, hQ⟩
    have hlin2 : (p₂ + q₂) * d₂ = -(p₁ + q₁) * d₁ := by linarith
    have hT_eq : (p₁ + q₁) * T₁ + (p₂ + q₂) * T₂ = 0 := by
      have hmul : ((p₁ + q₁) * T₁ + (p₂ + q₂) * T₂) * d₂ = 0 := by
        calc
          ((p₁ + q₁) * T₁ + (p₂ + q₂) * T₂) * d₂ =
              (p₁ + q₁) * (T₁ * d₂) + ((p₂ + q₂) * d₂) * T₂ := by ring
          _ = (p₁ + q₁) * (d₁ * T₂) + (-(p₁ + q₁) * d₁) * T₂ := by rw [hT, hlin2]
          _ = 0 := by ring
      exact (mul_eq_zero.mp hmul).resolve_right hd₂
    have hcub : (p₁ ^ 3 + q₁ ^ 3) * d₁ + (p₂ ^ 3 + q₂ ^ 3) * d₂ = 0 := by
      have hmul : 4 * d₂ ^ 2 * ((p₁ ^ 3 + q₁ ^ 3) * d₁ + (p₂ ^ 3 + q₂ ^ 3) * d₂) = 0 := by
        calc
          4 * d₂ ^ 2 * ((p₁ ^ 3 + q₁ ^ 3) * d₁ + (p₂ ^ 3 + q₂ ^ 3) * d₂) =
              d₂ ^ 2 * d₁ * (p₁ + q₁) * ((p₁ + q₁) ^ 2 + 3 * (p₁ - q₁) ^ 2) +
              ((p₂ + q₂) * d₂) * (((p₂ + q₂) * d₂) ^ 2 + 3 * d₂ ^ 2 * (p₂ - q₂) ^ 2) := by
            ring
          _ = d₂ ^ 2 * d₁ * (p₁ + q₁) * ((p₁ + q₁) ^ 2 + 3 * (p₁ - q₁) ^ 2) +
              (-(p₁ + q₁) * d₁) * ((-(p₁ + q₁) * d₁) ^ 2 + 3 * d₂ ^ 2 * (p₂ - q₂) ^ 2) := by
            rw [hlin2]
          _ = d₁ * (p₁ + q₁) *
                twoFlavorConicForm d₁ d₂ (p₁ + q₁) (p₁ - q₁) (p₂ - q₂) := by
            simp only [twoFlavorConicForm_apply]
            ring
          _ = 0 := by rw [hQ, mul_zero]
      rcases mul_eq_zero.mp hmul with hpre | hres
      · rcases mul_eq_zero.mp hpre with h4 | hd₂sq
        · norm_num at h4
        · exact absurd (sq_eq_zero_iff.mp hd₂sq) hd₂
      · exact hres
    exact ⟨hT_eq, hd, hcub⟩

/-- When `d₂ > d₁ > 0` and `X ≠ 0`, every solution to `twoFlavorConicForm d₁ d₂ X Y Z = 0`
has `Z ≠ 0` (justifying the affine chart `x = X / Z`, `y = Y / Z`). -/
theorem twoFlavorConicForm_third_ne_zero {d₁ d₂ X Y Z : ℤ}
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂) (hX : X ≠ 0)
    (hQ : twoFlavorConicForm d₁ d₂ X Y Z = 0) : Z ≠ 0 := by
  intro hZ
  simp only [twoFlavorConicForm_apply, hZ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, sub_zero] at hQ
  have hdiff : 0 < d₂ ^ 2 - d₁ ^ 2 := by nlinarith [hd₁, hd₁₂]
  have hXsq : 0 < X ^ 2 := sq_pos_of_ne_zero hX
  have hYsq : 0 ≤ 3 * d₂ ^ 2 * Y ^ 2 := by positivity
  nlinarith

/-- Conic reduction for `d₂ > d₁ > 0` and `p₁ + q₁ ≠ 0`, including `p₂ - q₂ ≠ 0`. -/
theorem twoFlavor_conic_reduction_of_lt {d₁ d₂ T₁ T₂ p₁ p₂ q₁ q₂ : ℤ}
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂) (hT : T₁ * d₂ = d₁ * T₂) (hpq₁ : p₁ + q₁ ≠ 0) :
    IsAnomalyCancelled ![d₁, d₂] ![T₁, T₂] ![p₁, p₂] ![q₁, q₂] ↔
      (p₁ + q₁) * d₁ + (p₂ + q₂) * d₂ = 0 ∧
      twoFlavorConicForm d₁ d₂ (p₁ + q₁) (p₁ - q₁) (p₂ - q₂) = 0 ∧
      p₂ - q₂ ≠ 0 := by
  have hd₁_ne : d₁ ≠ 0 := ne_of_gt hd₁
  have hd₂_ne : d₂ ≠ 0 := ne_of_gt (lt_trans hd₁ hd₁₂)
  rw [twoFlavor_conic_reduction hd₁_ne hd₂_ne hT hpq₁]
  refine ⟨fun ⟨hd, hQ⟩ ↦ ⟨hd, hQ, twoFlavorConicForm_third_ne_zero hd₁ hd₁₂ hpq₁ hQ⟩, ?_⟩
  exact fun ⟨hd, hQ, _⟩ ↦ ⟨hd, hQ⟩

/-! ### Rational secant parametrization and `gcd`-normalized general solution -/

/-- Unnormalized charge `p̃₁` in `\label{eq:gn2}`. -/
def twoFlavorRawP₁ (d₁ d₂ k l : ℤ) : ℤ :=
  d₁ ^ 2 * l ^ 2 + d₂ ^ 2 * (3 * k ^ 2 + 6 * k * l - l ^ 2)

/-- Unnormalized charge `q̃₁` in `\label{eq:gn2}`. -/
def twoFlavorRawQ₁ (d₁ d₂ k l : ℤ) : ℤ :=
  -d₁ ^ 2 * l ^ 2 + d₂ ^ 2 * (l ^ 2 + 6 * k * l - 3 * k ^ 2)

/-- Unnormalized charge `p̃₂` in `\label{eq:gn2}`. -/
def twoFlavorRawP₂ (d₁ d₂ k l : ℤ) : ℤ :=
  d₁ ^ 2 * l ^ 2 - 6 * d₁ * d₂ * k * l - d₂ ^ 2 * (3 * k ^ 2 + l ^ 2)

/-- Unnormalized charge `q̃₂` in `\label{eq:gn2}`. -/
def twoFlavorRawQ₂ (d₁ d₂ k l : ℤ) : ℤ :=
  -d₁ ^ 2 * l ^ 2 - 6 * d₁ * d₂ * k * l + d₂ ^ 2 * (3 * k ^ 2 + l ^ 2)

@[simp, grind =]
theorem twoFlavorRawP₁_apply (d₁ d₂ k l : ℤ) :
    twoFlavorRawP₁ d₁ d₂ k l =
      d₁ ^ 2 * l ^ 2 + d₂ ^ 2 * (3 * k ^ 2 + 6 * k * l - l ^ 2) := by
  rw [twoFlavorRawP₁]

@[simp, grind =]
theorem twoFlavorRawQ₁_apply (d₁ d₂ k l : ℤ) :
    twoFlavorRawQ₁ d₁ d₂ k l =
      -d₁ ^ 2 * l ^ 2 + d₂ ^ 2 * (l ^ 2 + 6 * k * l - 3 * k ^ 2) := by
  rw [twoFlavorRawQ₁]

@[simp, grind =]
theorem twoFlavorRawP₂_apply (d₁ d₂ k l : ℤ) :
    twoFlavorRawP₂ d₁ d₂ k l =
      d₁ ^ 2 * l ^ 2 - 6 * d₁ * d₂ * k * l - d₂ ^ 2 * (3 * k ^ 2 + l ^ 2) := by
  rw [twoFlavorRawP₂]

@[simp, grind =]
theorem twoFlavorRawQ₂_apply (d₁ d₂ k l : ℤ) :
    twoFlavorRawQ₂ d₁ d₂ k l =
      -d₁ ^ 2 * l ^ 2 - 6 * d₁ * d₂ * k * l + d₂ ^ 2 * (3 * k ^ 2 + l ^ 2) := by
  rw [twoFlavorRawQ₂]

/-- Sum `p̃₁ + q̃₁ = 12 d₂² k l`. -/
theorem twoFlavorRawP₁_add_rawQ₁ (d₁ d₂ k l : ℤ) :
    twoFlavorRawP₁ d₁ d₂ k l + twoFlavorRawQ₁ d₁ d₂ k l = 12 * d₂ ^ 2 * k * l := by
  simp only [twoFlavorRawP₁_apply, twoFlavorRawQ₁_apply]
  ring

/-- Difference `p̃₁ - q̃₁ = 2 (d₁² l² + d₂² (3 k² - l²))`. -/
theorem twoFlavorRawP₁_sub_rawQ₁ (d₁ d₂ k l : ℤ) :
    twoFlavorRawP₁ d₁ d₂ k l - twoFlavorRawQ₁ d₁ d₂ k l =
      2 * (d₁ ^ 2 * l ^ 2 + d₂ ^ 2 * (3 * k ^ 2 - l ^ 2)) := by
  simp only [twoFlavorRawP₁_apply, twoFlavorRawQ₁_apply]
  ring

/-- Sum `p̃₂ + q̃₂ = -12 d₁ d₂ k l`. -/
theorem twoFlavorRawP₂_add_rawQ₂ (d₁ d₂ k l : ℤ) :
    twoFlavorRawP₂ d₁ d₂ k l + twoFlavorRawQ₂ d₁ d₂ k l = -12 * d₁ * d₂ * k * l := by
  simp only [twoFlavorRawP₂_apply, twoFlavorRawQ₂_apply]
  ring

/-- Difference `p̃₂ - q̃₂ = 2 (d₁² l² - d₂² (3 k² + l²))`. -/
theorem twoFlavorRawP₂_sub_rawQ₂ (d₁ d₂ k l : ℤ) :
    twoFlavorRawP₂ d₁ d₂ k l - twoFlavorRawQ₂ d₁ d₂ k l =
      2 * (d₁ ^ 2 * l ^ 2 - d₂ ^ 2 * (3 * k ^ 2 + l ^ 2)) := by
  simp only [twoFlavorRawP₂_apply, twoFlavorRawQ₂_apply]
  ring

/-- Normalization factor `μ₂ = gcd(p̃₁, p̃₂, q̃₁, q̃₂)` in `\label{eq:gn2}`. -/
def twoFlavorMu₂ (d₁ d₂ k l : ℤ) : ℤ :=
  (Int.gcd (twoFlavorRawP₁ d₁ d₂ k l)
    (Int.gcd (twoFlavorRawP₂ d₁ d₂ k l)
      (Int.gcd (twoFlavorRawQ₁ d₁ d₂ k l) (twoFlavorRawQ₂ d₁ d₂ k l))) : ℤ)

@[simp, grind =]
theorem twoFlavorMu₂_apply (d₁ d₂ k l : ℤ) :
    twoFlavorMu₂ d₁ d₂ k l =
      (Int.gcd (twoFlavorRawP₁ d₁ d₂ k l)
        (Int.gcd (twoFlavorRawP₂ d₁ d₂ k l)
          (Int.gcd (twoFlavorRawQ₁ d₁ d₂ k l) (twoFlavorRawQ₂ d₁ d₂ k l))) : ℤ) := by
  rw [twoFlavorMu₂]

theorem twoFlavorMu₂_nonneg (d₁ d₂ k l : ℤ) : 0 ≤ twoFlavorMu₂ d₁ d₂ k l := by
  rw [twoFlavorMu₂_apply]
  exact Int.natCast_nonneg _

theorem twoFlavorMu₂_dvd_rawP₁ (d₁ d₂ k l : ℤ) :
    twoFlavorMu₂ d₁ d₂ k l ∣ twoFlavorRawP₁ d₁ d₂ k l := by
  rw [twoFlavorMu₂_apply]
  exact Int.gcd_dvd_left _ _

theorem twoFlavorMu₂_dvd_rawP₂ (d₁ d₂ k l : ℤ) :
    twoFlavorMu₂ d₁ d₂ k l ∣ twoFlavorRawP₂ d₁ d₂ k l := by
  rw [twoFlavorMu₂_apply]
  exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)

theorem twoFlavorMu₂_dvd_rawQ₁ (d₁ d₂ k l : ℤ) :
    twoFlavorMu₂ d₁ d₂ k l ∣ twoFlavorRawQ₁ d₁ d₂ k l := by
  rw [twoFlavorMu₂_apply]
  exact dvd_trans (Int.gcd_dvd_right _ _)
    (dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _))

theorem twoFlavorMu₂_dvd_rawQ₂ (d₁ d₂ k l : ℤ) :
    twoFlavorMu₂ d₁ d₂ k l ∣ twoFlavorRawQ₂ d₁ d₂ k l := by
  rw [twoFlavorMu₂_apply]
  exact dvd_trans (Int.gcd_dvd_right _ _)
    (dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _))

theorem twoFlavorMu₂_ne_zero {d₁ d₂ k l : ℤ} (hd₂ : d₂ ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0) :
    twoFlavorMu₂ d₁ d₂ k l ≠ 0 := by
  intro hμ
  have hp₁ : twoFlavorRawP₁ d₁ d₂ k l = 0 :=
    zero_dvd_iff.mp (hμ ▸ twoFlavorMu₂_dvd_rawP₁ d₁ d₂ k l)
  have hq₁ : twoFlavorRawQ₁ d₁ d₂ k l = 0 :=
    zero_dvd_iff.mp (hμ ▸ twoFlavorMu₂_dvd_rawQ₁ d₁ d₂ k l)
  have hsum := twoFlavorRawP₁_add_rawQ₁ d₁ d₂ k l
  rw [hp₁, hq₁, add_zero] at hsum
  have h12 : (12 : ℤ) ≠ 0 := by norm_num
  have hd₂sq : d₂ ^ 2 ≠ 0 := pow_ne_zero 2 hd₂
  have hprod : 12 * d₂ ^ 2 * k * l ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h12 hd₂sq) hk) hl
  exact hprod hsum.symm

theorem twoFlavorMu₂_pos {d₁ d₂ k l : ℤ} (hd₂ : d₂ ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0) :
    0 < twoFlavorMu₂ d₁ d₂ k l :=
  lt_of_le_of_ne (twoFlavorMu₂_nonneg d₁ d₂ k l) (Ne.symm (twoFlavorMu₂_ne_zero hd₂ hk hl))

/-- Normalized integer charge `p₁ = (n / μ₂) p̃₁` in `\label{eq:gn2}`. -/
def twoFlavorSolP₁ (d₁ d₂ n k l : ℤ) : ℤ :=
  n * (twoFlavorRawP₁ d₁ d₂ k l / twoFlavorMu₂ d₁ d₂ k l)

/-- Normalized integer charge `q₁ = (n / μ₂) q̃₁` in `\label{eq:gn2}`. -/
def twoFlavorSolQ₁ (d₁ d₂ n k l : ℤ) : ℤ :=
  n * (twoFlavorRawQ₁ d₁ d₂ k l / twoFlavorMu₂ d₁ d₂ k l)

/-- Normalized integer charge `p₂ = (n / μ₂) p̃₂` in `\label{eq:gn2}`. -/
def twoFlavorSolP₂ (d₁ d₂ n k l : ℤ) : ℤ :=
  n * (twoFlavorRawP₂ d₁ d₂ k l / twoFlavorMu₂ d₁ d₂ k l)

/-- Normalized integer charge `q₂ = (n / μ₂) q̃₂` in `\label{eq:gn2}`. -/
def twoFlavorSolQ₂ (d₁ d₂ n k l : ℤ) : ℤ :=
  n * (twoFlavorRawQ₂ d₁ d₂ k l / twoFlavorMu₂ d₁ d₂ k l)

@[simp, grind =]
theorem twoFlavorSolP₁_apply (d₁ d₂ n k l : ℤ) :
    twoFlavorSolP₁ d₁ d₂ n k l =
      n * (twoFlavorRawP₁ d₁ d₂ k l / twoFlavorMu₂ d₁ d₂ k l) := by
  rw [twoFlavorSolP₁]

@[simp, grind =]
theorem twoFlavorSolQ₁_apply (d₁ d₂ n k l : ℤ) :
    twoFlavorSolQ₁ d₁ d₂ n k l =
      n * (twoFlavorRawQ₁ d₁ d₂ k l / twoFlavorMu₂ d₁ d₂ k l) := by
  rw [twoFlavorSolQ₁]

@[simp, grind =]
theorem twoFlavorSolP₂_apply (d₁ d₂ n k l : ℤ) :
    twoFlavorSolP₂ d₁ d₂ n k l =
      n * (twoFlavorRawP₂ d₁ d₂ k l / twoFlavorMu₂ d₁ d₂ k l) := by
  rw [twoFlavorSolP₂]

@[simp, grind =]
theorem twoFlavorSolQ₂_apply (d₁ d₂ n k l : ℤ) :
    twoFlavorSolQ₂ d₁ d₂ n k l =
      n * (twoFlavorRawQ₂ d₁ d₂ k l / twoFlavorMu₂ d₁ d₂ k l) := by
  rw [twoFlavorSolQ₂]

theorem twoFlavorMu₂_mul_solP₁ (d₁ d₂ n k l : ℤ) :
    twoFlavorMu₂ d₁ d₂ k l * twoFlavorSolP₁ d₁ d₂ n k l =
      n * twoFlavorRawP₁ d₁ d₂ k l := by
  rw [twoFlavorSolP₁_apply, mul_left_comm,
    Int.mul_ediv_cancel' (twoFlavorMu₂_dvd_rawP₁ d₁ d₂ k l)]

theorem twoFlavorMu₂_mul_solQ₁ (d₁ d₂ n k l : ℤ) :
    twoFlavorMu₂ d₁ d₂ k l * twoFlavorSolQ₁ d₁ d₂ n k l =
      n * twoFlavorRawQ₁ d₁ d₂ k l := by
  rw [twoFlavorSolQ₁_apply, mul_left_comm,
    Int.mul_ediv_cancel' (twoFlavorMu₂_dvd_rawQ₁ d₁ d₂ k l)]

theorem twoFlavorMu₂_mul_solP₂ (d₁ d₂ n k l : ℤ) :
    twoFlavorMu₂ d₁ d₂ k l * twoFlavorSolP₂ d₁ d₂ n k l =
      n * twoFlavorRawP₂ d₁ d₂ k l := by
  rw [twoFlavorSolP₂_apply, mul_left_comm,
    Int.mul_ediv_cancel' (twoFlavorMu₂_dvd_rawP₂ d₁ d₂ k l)]

theorem twoFlavorMu₂_mul_solQ₂ (d₁ d₂ n k l : ℤ) :
    twoFlavorMu₂ d₁ d₂ k l * twoFlavorSolQ₂ d₁ d₂ n k l =
      n * twoFlavorRawQ₂ d₁ d₂ k l := by
  rw [twoFlavorSolQ₂_apply, mul_left_comm,
    Int.mul_ediv_cancel' (twoFlavorMu₂_dvd_rawQ₂ d₁ d₂ k l)]

/-! ### Soundness of the parametrization -/

/-- Soundness of the raw secant parametrization `(p̃₁, p̃₂, q̃₁, q̃₂)` whenever
`T₁ * d₂ = d₁ * T₂`. -/
theorem isAnomalyCancelled_twoFlavorRaw {d₁ d₂ T₁ T₂ : ℤ}
    (hT : T₁ * d₂ = d₁ * T₂) (k l : ℤ) :
    IsAnomalyCancelled ![d₁, d₂] ![T₁, T₂]
      ![twoFlavorRawP₁ d₁ d₂ k l, twoFlavorRawP₂ d₁ d₂ k l]
      ![twoFlavorRawQ₁ d₁ d₂ k l, twoFlavorRawQ₂ d₁ d₂ k l] := by
  rw [isAnomalyCancelled_two_iff]
  refine ⟨?_, ?_, ?_⟩
  · calc
      (twoFlavorRawP₁ d₁ d₂ k l + twoFlavorRawQ₁ d₁ d₂ k l) * T₁ +
          (twoFlavorRawP₂ d₁ d₂ k l + twoFlavorRawQ₂ d₁ d₂ k l) * T₂ =
          12 * d₂ * k * l * (T₁ * d₂ - d₁ * T₂) := by
        simp only [twoFlavorRawP₁_apply, twoFlavorRawQ₁_apply,
          twoFlavorRawP₂_apply, twoFlavorRawQ₂_apply]
        ring
      _ = 0 := by rw [hT, sub_self, mul_zero]
  · simp only [twoFlavorRawP₁_apply, twoFlavorRawQ₁_apply,
      twoFlavorRawP₂_apply, twoFlavorRawQ₂_apply]
    ring
  · simp only [twoFlavorRawP₁_apply, twoFlavorRawQ₁_apply,
      twoFlavorRawP₂_apply, twoFlavorRawQ₂_apply]
    ring

/-- Soundness of the `gcd`-normalized parametrization `\label{eq:gn2}` for all `n, k, l : ℤ`
whenever `T₁ * d₂ = d₁ * T₂`. -/
theorem isAnomalyCancelled_twoFlavorSol {d₁ d₂ T₁ T₂ : ℤ}
    (hT : T₁ * d₂ = d₁ * T₂) (n k l : ℤ) :
    IsAnomalyCancelled ![d₁, d₂] ![T₁, T₂]
      ![twoFlavorSolP₁ d₁ d₂ n k l, twoFlavorSolP₂ d₁ d₂ n k l]
      ![twoFlavorSolQ₁ d₁ d₂ n k l, twoFlavorSolQ₂ d₁ d₂ n k l] := by
  by_cases hμ : twoFlavorMu₂ d₁ d₂ k l = 0
  · rw [isAnomalyCancelled_two_iff]
    simp only [twoFlavorSolP₁_apply, twoFlavorSolP₂_apply,
      twoFlavorSolQ₁_apply, twoFlavorSolQ₂_apply, hμ, Int.ediv_zero]
    refine ⟨by ring, by ring, by ring⟩
  · have hscaled := isAnomalyCancelled_smul (isAnomalyCancelled_twoFlavorRaw hT k l) n
    rw [isAnomalyCancelled_def] at hscaled
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hscaled
    rw [isAnomalyCancelled_two_iff]
    rcases hscaled with ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · apply mul_left_cancel₀ hμ
      calc
        twoFlavorMu₂ d₁ d₂ k l *
            ((twoFlavorSolP₁ d₁ d₂ n k l + twoFlavorSolQ₁ d₁ d₂ n k l) * T₁ +
              (twoFlavorSolP₂ d₁ d₂ n k l + twoFlavorSolQ₂ d₁ d₂ n k l) * T₂) =
            (n * twoFlavorRawP₁ d₁ d₂ k l + n * twoFlavorRawQ₁ d₁ d₂ k l) * T₁ +
              (n * twoFlavorRawP₂ d₁ d₂ k l + n * twoFlavorRawQ₂ d₁ d₂ k l) * T₂ := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, mul_add, mul_add,
            twoFlavorMu₂_mul_solP₁, twoFlavorMu₂_mul_solQ₁,
            twoFlavorMu₂_mul_solP₂, twoFlavorMu₂_mul_solQ₂]
        _ = 0 := by simpa using h1
        _ = twoFlavorMu₂ d₁ d₂ k l * 0 := (mul_zero _).symm
    · apply mul_left_cancel₀ hμ
      calc
        twoFlavorMu₂ d₁ d₂ k l *
            ((twoFlavorSolP₁ d₁ d₂ n k l + twoFlavorSolQ₁ d₁ d₂ n k l) * d₁ +
              (twoFlavorSolP₂ d₁ d₂ n k l + twoFlavorSolQ₂ d₁ d₂ n k l) * d₂) =
            (n * twoFlavorRawP₁ d₁ d₂ k l + n * twoFlavorRawQ₁ d₁ d₂ k l) * d₁ +
              (n * twoFlavorRawP₂ d₁ d₂ k l + n * twoFlavorRawQ₂ d₁ d₂ k l) * d₂ := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, mul_add, mul_add,
            twoFlavorMu₂_mul_solP₁, twoFlavorMu₂_mul_solQ₁,
            twoFlavorMu₂_mul_solP₂, twoFlavorMu₂_mul_solQ₂]
        _ = 0 := by simpa using h2
        _ = twoFlavorMu₂ d₁ d₂ k l * 0 := (mul_zero _).symm
    · apply mul_left_cancel₀ (pow_ne_zero 3 hμ)
      calc
        twoFlavorMu₂ d₁ d₂ k l ^ 3 *
            ((twoFlavorSolP₁ d₁ d₂ n k l ^ 3 + twoFlavorSolQ₁ d₁ d₂ n k l ^ 3) * d₁ +
              (twoFlavorSolP₂ d₁ d₂ n k l ^ 3 + twoFlavorSolQ₂ d₁ d₂ n k l ^ 3) * d₂) =
            ((twoFlavorMu₂ d₁ d₂ k l * twoFlavorSolP₁ d₁ d₂ n k l) ^ 3 +
              (twoFlavorMu₂ d₁ d₂ k l * twoFlavorSolQ₁ d₁ d₂ n k l) ^ 3) * d₁ +
            ((twoFlavorMu₂ d₁ d₂ k l * twoFlavorSolP₂ d₁ d₂ n k l) ^ 3 +
              (twoFlavorMu₂ d₁ d₂ k l * twoFlavorSolQ₂ d₁ d₂ n k l) ^ 3) * d₂ := by
          ring
        _ = ((n * twoFlavorRawP₁ d₁ d₂ k l) ^ 3 + (n * twoFlavorRawQ₁ d₁ d₂ k l) ^ 3) * d₁ +
            ((n * twoFlavorRawP₂ d₁ d₂ k l) ^ 3 + (n * twoFlavorRawQ₂ d₁ d₂ k l) ^ 3) * d₂ := by
          rw [twoFlavorMu₂_mul_solP₁, twoFlavorMu₂_mul_solQ₁,
            twoFlavorMu₂_mul_solP₂, twoFlavorMu₂_mul_solQ₂]
        _ = 0 := by simpa using h3
        _ = twoFlavorMu₂ d₁ d₂ k l ^ 3 * 0 := (mul_zero _).symm

/-- Non-vanishing of `p₁ + q₁` (chirality of flavor `1`) for `twoFlavorSol` when `d₂ ≠ 0`,
`n ≠ 0`, `k ≠ 0`, `l ≠ 0`. -/
theorem twoFlavorSol_chiral {d₁ d₂ n k l : ℤ}
    (hd₂ : d₂ ≠ 0) (hn : n ≠ 0) (hk : k ≠ 0) (hl : l ≠ 0) :
    twoFlavorSolP₁ d₁ d₂ n k l + twoFlavorSolQ₁ d₁ d₂ n k l ≠ 0 := by
  intro hzero
  have hmul : twoFlavorMu₂ d₁ d₂ k l *
      (twoFlavorSolP₁ d₁ d₂ n k l + twoFlavorSolQ₁ d₁ d₂ n k l) = 0 := by
    rw [hzero, mul_zero]
  rw [mul_add, twoFlavorMu₂_mul_solP₁, twoFlavorMu₂_mul_solQ₁, ← mul_add,
    twoFlavorRawP₁_add_rawQ₁] at hmul
  have h12 : (12 : ℤ) ≠ 0 := by norm_num
  have hprod : n * (12 * d₂ ^ 2 * k * l) ≠ 0 :=
    mul_ne_zero hn (mul_ne_zero (mul_ne_zero (mul_ne_zero h12 (pow_ne_zero 2 hd₂)) hk) hl)
  exact hprod hmul

/-! ### Completeness of the parametrization -/

/-- Completeness of `\label{eq:gn2}` for chiral solutions (`p₁ + q₁ ≠ 0`) when `d₂ > d₁ > 0`
and `T₁ * d₂ = d₁ * T₂`: every integer solution is realized by `twoFlavorSol*` for some
`n, k, l ∈ ℤ \ {0}`. -/
theorem twoFlavor_chiral_completeness {d₁ d₂ T₁ T₂ p₁ p₂ q₁ q₂ : ℤ}
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂) (hT : T₁ * d₂ = d₁ * T₂)
    (h : IsAnomalyCancelled ![d₁, d₂] ![T₁, T₂] ![p₁, p₂] ![q₁, q₂])
    (hpq₁ : p₁ + q₁ ≠ 0) :
    ∃ n k l : ℤ, n ≠ 0 ∧ k ≠ 0 ∧ l ≠ 0 ∧
      p₁ = twoFlavorSolP₁ d₁ d₂ n k l ∧
      q₁ = twoFlavorSolQ₁ d₁ d₂ n k l ∧
      p₂ = twoFlavorSolP₂ d₁ d₂ n k l ∧
      q₂ = twoFlavorSolQ₂ d₁ d₂ n k l := by
  have hd₂ : 0 < d₂ := lt_trans hd₁ hd₁₂
  have hd₂_ne : d₂ ≠ 0 := ne_of_gt hd₂
  obtain ⟨hd, hQ, _⟩ := (twoFlavor_conic_reduction_of_lt hd₁ hd₁₂ hT hpq₁).mp h
  let k : ℤ := (p₁ - q₁) - (p₂ - q₂)
  let l : ℤ := p₁ + q₁
  have hl : l ≠ 0 := hpq₁
  have hk : k ≠ 0 := by
    intro hk0
    have hdiff_eq : p₁ - q₁ = p₂ - q₂ := sub_eq_zero.mp hk0
    have hQ' := hQ
    simp only [twoFlavorConicForm_apply, hdiff_eq] at hQ'
    have hpos : 0 < (d₂ ^ 2 - d₁ ^ 2) * (p₁ + q₁) ^ 2 :=
      mul_pos (by nlinarith) (sq_pos_of_ne_zero hpq₁)
    linarith
  let C : ℤ := 12 * d₂ ^ 2 * k
  have hC : C ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd₂_ne)) hk
  let gNat : ℕ := Int.gcd p₁ (Int.gcd p₂ (Int.gcd q₁ q₂))
  let g : ℤ := (gNat : ℤ)
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hnat0 : gNat = 0 := Nat.cast_eq_zero.mp hg0
    simp only [gNat, Int.gcd_eq_zero_iff, Nat.cast_eq_zero] at hnat0
    rcases hnat0 with ⟨hp₁0, _, hq₁0, _⟩
    exact hpq₁ (by simp [hp₁0, hq₁0])
  have hsign_ne : Int.sign C ≠ 0 := by
    intro hs0
    have habs0 : (C.natAbs : ℤ) = 0 := by
      rw [← Int.sign_mul_self C, hs0, zero_mul]
    exact hC (Int.natAbs_eq_zero.mp (Nat.cast_eq_zero.mp habs0))
  let n : ℤ := Int.sign C * g
  have hn : n ≠ 0 := mul_ne_zero hsign_ne hg_ne
  have hd1l2 : d₁ ^ 2 * l ^ 2 = d₂ ^ 2 * (l ^ 2 + 3 * k * ((p₁ - q₁) + (p₂ - q₂))) := by
    have hQ'' : (d₂ ^ 2 - d₁ ^ 2) * l ^ 2 + 3 * d₂ ^ 2 * (p₁ - q₁) ^ 2 -
        3 * d₂ ^ 2 * (p₂ - q₂) ^ 2 = 0 := hQ
    calc
      d₁ ^ 2 * l ^ 2 =
          d₂ ^ 2 * (l ^ 2 + 3 * ((p₁ - q₁) - (p₂ - q₂)) * ((p₁ - q₁) + (p₂ - q₂))) -
          ((d₂ ^ 2 - d₁ ^ 2) * l ^ 2 + 3 * d₂ ^ 2 * (p₁ - q₁) ^ 2 -
            3 * d₂ ^ 2 * (p₂ - q₂) ^ 2) := by ring
      _ = d₂ ^ 2 * (l ^ 2 + 3 * k * ((p₁ - q₁) + (p₂ - q₂))) := by
          rw [hQ'', sub_zero]
  have hrawP₁ : twoFlavorRawP₁ d₁ d₂ k l = C * p₁ := by
    apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
    calc
      2 * twoFlavorRawP₁ d₁ d₂ k l =
          2 * (d₁ ^ 2 * l ^ 2) + 2 * d₂ ^ 2 * (3 * k ^ 2 + 6 * k * l - l ^ 2) := by
        simp only [twoFlavorRawP₁_apply]
        ring
      _ = 2 * (d₂ ^ 2 * (l ^ 2 + 3 * k * ((p₁ - q₁) + (p₂ - q₂)))) +
          2 * d₂ ^ 2 * (3 * k ^ 2 + 6 * k * l - l ^ 2) := by
        rw [hd1l2]
      _ = 2 * (C * p₁) := by
        dsimp only [C, k, l]
        ring
  have hrawQ₁ : twoFlavorRawQ₁ d₁ d₂ k l = C * q₁ := by
    apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
    calc
      2 * twoFlavorRawQ₁ d₁ d₂ k l =
          -2 * (d₁ ^ 2 * l ^ 2) + 2 * d₂ ^ 2 * (l ^ 2 + 6 * k * l - 3 * k ^ 2) := by
        simp only [twoFlavorRawQ₁_apply]
        ring
      _ = -2 * (d₂ ^ 2 * (l ^ 2 + 3 * k * ((p₁ - q₁) + (p₂ - q₂)))) +
          2 * d₂ ^ 2 * (l ^ 2 + 6 * k * l - 3 * k ^ 2) := by
        rw [hd1l2]
      _ = 2 * (C * q₁) := by
        dsimp only [C, k, l]
        ring
  have hd1l : d₁ * l = -(p₂ + q₂) * d₂ := by
    have hd' : l * d₁ + (p₂ + q₂) * d₂ = 0 := hd
    linarith [mul_comm d₁ l]
  have hrawP₂ : twoFlavorRawP₂ d₁ d₂ k l = C * p₂ := by
    apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero (α := ℤ)) hd₂_ne)
    calc
      2 * d₂ * twoFlavorRawP₂ d₁ d₂ k l =
          2 * d₂ * (d₁ ^ 2 * l ^ 2) - 12 * d₂ ^ 2 * k * (d₁ * l) -
          2 * d₂ ^ 3 * (3 * k ^ 2 + l ^ 2) := by
        simp only [twoFlavorRawP₂_apply]
        ring
      _ = 2 * d₂ * (d₂ ^ 2 * (l ^ 2 + 3 * k * ((p₁ - q₁) + (p₂ - q₂)))) -
          12 * d₂ ^ 2 * k * (-(p₂ + q₂) * d₂) -
          2 * d₂ ^ 3 * (3 * k ^ 2 + l ^ 2) := by
        rw [hd1l2, hd1l]
      _ = 2 * d₂ * (C * p₂) := by
        dsimp only [C, k, l]
        ring
  have hrawQ₂ : twoFlavorRawQ₂ d₁ d₂ k l = C * q₂ := by
    apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero (α := ℤ)) hd₂_ne)
    calc
      2 * d₂ * twoFlavorRawQ₂ d₁ d₂ k l =
          -2 * d₂ * (d₁ ^ 2 * l ^ 2) - 12 * d₂ ^ 2 * k * (d₁ * l) +
          2 * d₂ ^ 3 * (3 * k ^ 2 + l ^ 2) := by
        simp only [twoFlavorRawQ₂_apply]
        ring
      _ = -2 * d₂ * (d₂ ^ 2 * (l ^ 2 + 3 * k * ((p₁ - q₁) + (p₂ - q₂)))) -
          12 * d₂ ^ 2 * k * (-(p₂ + q₂) * d₂) +
          2 * d₂ ^ 3 * (3 * k ^ 2 + l ^ 2) := by
        rw [hd1l2, hd1l]
      _ = 2 * d₂ * (C * q₂) := by
        dsimp only [C, k, l]
        ring
  have hμ_eq : twoFlavorMu₂ d₁ d₂ k l = (C.natAbs : ℤ) * g := by
    rw [twoFlavorMu₂_apply, hrawP₁, hrawP₂, hrawQ₁, hrawQ₂]
    simp only [g, gNat, Int.gcd_def, Int.natAbs_natCast, Int.natAbs_mul]
    rw [Nat.gcd_mul_left, Nat.gcd_mul_left, Nat.gcd_mul_left, Nat.cast_mul]
  have hμ_ne : twoFlavorMu₂ d₁ d₂ k l ≠ 0 := twoFlavorMu₂_ne_zero hd₂_ne hk hl
  have hgdvd_1 : g ∣ (Int.gcd p₂ (Int.gcd q₁ q₂) : ℤ) := Int.gcd_dvd_right _ _
  have hgdvd_2 : g ∣ (Int.gcd q₁ q₂ : ℤ) := dvd_trans hgdvd_1 (Int.gcd_dvd_right _ _)
  have hgdvd_p₁ : g ∣ p₁ := Int.gcd_dvd_left _ _
  have hgdvd_p₂ : g ∣ p₂ := dvd_trans hgdvd_1 (Int.gcd_dvd_left _ _)
  have hgdvd_q₁ : g ∣ q₁ := dvd_trans hgdvd_2 (Int.gcd_dvd_left _ _)
  have hgdvd_q₂ : g ∣ q₂ := dvd_trans hgdvd_2 (Int.gcd_dvd_right _ _)
  rcases hgdvd_p₁ with ⟨p₁', hp₁'⟩
  rcases hgdvd_q₁ with ⟨q₁', hq₁'⟩
  rcases hgdvd_p₂ with ⟨p₂', hp₂'⟩
  rcases hgdvd_q₂ with ⟨q₂', hq₂'⟩
  refine ⟨n, k, l, hn, hk, hl, ?_, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hμ_ne
    calc
      twoFlavorMu₂ d₁ d₂ k l * p₁ = ((C.natAbs : ℤ) * g) * (g * p₁') := by rw [hμ_eq, hp₁']
      _ = ((Int.sign C * C) * g) * (g * p₁') := by rw [Int.sign_mul_self]
      _ = (Int.sign C * g) * (C * (g * p₁')) := by ring
      _ = n * twoFlavorRawP₁ d₁ d₂ k l := by rw [← hp₁', ← hrawP₁]
      _ = twoFlavorMu₂ d₁ d₂ k l * twoFlavorSolP₁ d₁ d₂ n k l :=
          (twoFlavorMu₂_mul_solP₁ d₁ d₂ n k l).symm
  · apply mul_left_cancel₀ hμ_ne
    calc
      twoFlavorMu₂ d₁ d₂ k l * q₁ = ((C.natAbs : ℤ) * g) * (g * q₁') := by rw [hμ_eq, hq₁']
      _ = ((Int.sign C * C) * g) * (g * q₁') := by rw [Int.sign_mul_self]
      _ = (Int.sign C * g) * (C * (g * q₁')) := by ring
      _ = n * twoFlavorRawQ₁ d₁ d₂ k l := by rw [← hq₁', ← hrawQ₁]
      _ = twoFlavorMu₂ d₁ d₂ k l * twoFlavorSolQ₁ d₁ d₂ n k l :=
          (twoFlavorMu₂_mul_solQ₁ d₁ d₂ n k l).symm
  · apply mul_left_cancel₀ hμ_ne
    calc
      twoFlavorMu₂ d₁ d₂ k l * p₂ = ((C.natAbs : ℤ) * g) * (g * p₂') := by rw [hμ_eq, hp₂']
      _ = ((Int.sign C * C) * g) * (g * p₂') := by rw [Int.sign_mul_self]
      _ = (Int.sign C * g) * (C * (g * p₂')) := by ring
      _ = n * twoFlavorRawP₂ d₁ d₂ k l := by rw [← hp₂', ← hrawP₂]
      _ = twoFlavorMu₂ d₁ d₂ k l * twoFlavorSolP₂ d₁ d₂ n k l :=
          (twoFlavorMu₂_mul_solP₂ d₁ d₂ n k l).symm
  · apply mul_left_cancel₀ hμ_ne
    calc
      twoFlavorMu₂ d₁ d₂ k l * q₂ = ((C.natAbs : ℤ) * g) * (g * q₂') := by rw [hμ_eq, hq₂']
      _ = ((Int.sign C * C) * g) * (g * q₂') := by rw [Int.sign_mul_self]
      _ = (Int.sign C * g) * (C * (g * q₂')) := by ring
      _ = n * twoFlavorRawQ₂ d₁ d₂ k l := by rw [← hq₂', ← hrawQ₂]
      _ = twoFlavorMu₂ d₁ d₂ k l * twoFlavorSolQ₂ d₁ d₂ n k l :=
          (twoFlavorMu₂_mul_solQ₂ d₁ d₂ n k l).symm

/-- Complete classification of integer solutions for distinct dimensions `d₂ > d₁ > 0` with
`T₁ * d₂ = d₁ * T₂`: either vectorlike (`q₁ = -p₁ ∧ q₂ = -p₂`) or given by `\label{eq:gn2}`
with `n, k, l ∈ ℤ \ {0}`. -/
theorem twoFlavor_distinct_dim_classification {d₁ d₂ T₁ T₂ p₁ p₂ q₁ q₂ : ℤ}
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂) (hT : T₁ * d₂ = d₁ * T₂) :
    IsAnomalyCancelled ![d₁, d₂] ![T₁, T₂] ![p₁, p₂] ![q₁, q₂] ↔
      (q₁ = -p₁ ∧ q₂ = -p₂) ∨
      (∃ n k l : ℤ, n ≠ 0 ∧ k ≠ 0 ∧ l ≠ 0 ∧
        p₁ = twoFlavorSolP₁ d₁ d₂ n k l ∧
        q₁ = twoFlavorSolQ₁ d₁ d₂ n k l ∧
        p₂ = twoFlavorSolP₂ d₁ d₂ n k l ∧
        q₂ = twoFlavorSolQ₂ d₁ d₂ n k l) := by
  have hd₂ : 0 < d₂ := lt_trans hd₁ hd₁₂
  have hd₂_ne : d₂ ≠ 0 := ne_of_gt hd₂
  constructor
  · intro h
    by_cases hpq₁ : p₁ + q₁ = 0
    · left
      have hq₁ : q₁ = -p₁ := eq_neg_of_add_eq_zero_right hpq₁
      have hd : (p₁ + q₁) * d₁ + (p₂ + q₂) * d₂ = 0 :=
        (isAnomalyCancelled_two_iff d₁ d₂ T₁ T₂ p₁ p₂ q₁ q₂).mp h |>.2.1
      rw [hpq₁, zero_mul, zero_add, mul_eq_zero] at hd
      have hpq₂ : p₂ + q₂ = 0 := hd.resolve_right hd₂_ne
      exact ⟨hq₁, eq_neg_of_add_eq_zero_right hpq₂⟩
    · right
      exact twoFlavor_chiral_completeness hd₁ hd₁₂ hT h hpq₁
  · rintro (⟨hq₁, hq₂⟩ | ⟨n, k, l, _, _, _, hp₁, hq₁, hp₂, hq₂⟩)
    · rw [isAnomalyCancelled_two_iff, hq₁, hq₂]
      refine ⟨by ring, by ring, by ring⟩
    · rw [hp₁, hq₁, hp₂, hq₂]
      exact isAnomalyCancelled_twoFlavorSol hT n k l

/-- Unified classification of all integer solutions for `n_f = 2` with `0 < d₁ ≤ d₂` and
`T₁ * d₂ = d₁ * T₂` (combining the equal-dimension vectorlike branch `\label{eq:vl}` and the
distinct-dimension chiral parametrization `\label{eq:gn2}`). -/
theorem twoFlavor_classification {d₁ d₂ T₁ T₂ p₁ p₂ q₁ q₂ : ℤ}
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂) (hT : T₁ * d₂ = d₁ * T₂) :
    IsAnomalyCancelled ![d₁, d₂] ![T₁, T₂] ![p₁, p₂] ![q₁, q₂] ↔
      (d₁ = d₂ ∧ T₁ = T₂ ∧
        ((q₁ = -p₁ ∧ q₂ = -p₂) ∨ (p₂ = -p₁ ∧ q₂ = -q₁) ∨ (p₂ = -q₁ ∧ q₂ = -p₁))) ∨
      (d₁ < d₂ ∧
        ((q₁ = -p₁ ∧ q₂ = -p₂) ∨
          (∃ n k l : ℤ, n ≠ 0 ∧ k ≠ 0 ∧ l ≠ 0 ∧
            p₁ = twoFlavorSolP₁ d₁ d₂ n k l ∧
            q₁ = twoFlavorSolQ₁ d₁ d₂ n k l ∧
            p₂ = twoFlavorSolP₂ d₁ d₂ n k l ∧
            q₂ = twoFlavorSolQ₂ d₁ d₂ n k l))) := by
  rcases eq_or_lt_of_le hd₁₂ with heq | hlt
  · subst heq
    have hTeq : T₁ = T₂ := mul_left_cancel₀ (ne_of_gt hd₁) ((mul_comm d₁ T₁).trans hT)
    subst hTeq
    rw [twoFlavor_equal_dim_classification (ne_of_gt hd₁)]
    simp
  · rw [twoFlavor_distinct_dim_classification hd₁ hlt hT]
    simp [hlt, ne_of_lt hlt]

/-- Non-degenerate chiral witness instantiating `twoFlavor_classification` on genuine `𝔰𝔲(3)`
unitary representations `r₁ = 3 ⊕ 1` (`d₁ = 4`, `T₁ = 1`) and `r₂ = 2(3 ⊕ 1)` (`d₂ = 8`, `T₂ = 2`),
satisfying `T₁ * d₂ = 8 = d₁ * T₂` and `0 < d₁ < d₂`, realized by the chiral charges
`p = ![11, -9]`, `q = ![5, 1]` at `(n, k, l) = (1, 1, 1)`. -/
theorem twoFlavor_classification_chiral_witness :
    let r₁ := directSumRep (suFundRep 3) (suTrivialRep 3)
    let r₂ := replicateRep 2 (directSumRep (suFundRep 3) (suTrivialRep 3))
    let ρSM := repPair r₁ r₂
    let d : Fin 2 → ℤ := fun i ↦ (repDim (ρSM i) : ℤ)
    let T : Fin 2 → ℤ := ![1, 2]
    let p : Fin 2 → ℤ := ![11, -9]
    let q : Fin 2 → ℤ := ![5, 1]
    d = ![4, 8] ∧
    (∀ i : Fin 2, HasDynkinIndex (ρSM i) (suFundTraceForm 3) (T i)) ∧
    T 0 * d 1 = d 0 * T 1 ∧
    0 < d 0 ∧ d 0 < d 1 ∧
    p 0 + q 0 ≠ 0 ∧ p 1 + q 1 ≠ 0 ∧
    IsGaugeAnomalyFree (chiralMultipletOfReps (suFundRep 3) 1 ρSM T p q) ∧
    (∃ n k l : ℤ, n ≠ 0 ∧ k ≠ 0 ∧ l ≠ 0 ∧
      p 0 = twoFlavorSolP₁ (d 0) (d 1) n k l ∧
      q 0 = twoFlavorSolQ₁ (d 0) (d 1) n k l ∧
      p 1 = twoFlavorSolP₂ (d 0) (d 1) n k l ∧
      q 1 = twoFlavorSolQ₂ (d 0) (d 1) n k l) ∧
    (twoFlavorSolP₁ 4 8 1 1 1 = 11 ∧ twoFlavorSolQ₁ 4 8 1 1 1 = 5 ∧
      twoFlavorSolP₂ 4 8 1 1 1 = -9 ∧ twoFlavorSolQ₂ 4 8 1 1 1 = 1) := by
  intro r₁ r₂ ρSM d T p q
  have hd_r₁ : (repDim r₁ : ℤ) = 4 := by
    simp only [r₁, repDim_directSumRep, repDim_suFundRep, repDim_suTrivialRep]
    norm_num
  have hd_r₂ : (repDim r₂ : ℤ) = 8 := by
    simp only [r₂, repDim_replicateRep, repDim_directSumRep, repDim_suFundRep,
      repDim_suTrivialRep]
    norm_num
  have hd_eq : d = ![4, 8] := by
    ext i
    match i with
    | ⟨0, _⟩ => exact hd_r₁
    | ⟨1, _⟩ => exact hd_r₂
  have hT_r₁ : HasDynkinIndex r₁ (suFundTraceForm 3) 1 := by
    have h := (hasDynkinIndex_suFundRep 3).directSum (hasDynkinIndex_suTrivialRep 3)
    simpa only [add_zero] using h
  have hT_r₂ : HasDynkinIndex r₂ (suFundTraceForm 3) 2 := by
    have h := ((hasDynkinIndex_suFundRep 3).directSum
      (hasDynkinIndex_suTrivialRep 3)).replicate 2
    simpa only [add_zero, Nat.cast_ofNat, mul_one] using h
  have hT_vec : ∀ i : Fin 2, HasDynkinIndex (ρSM i) (suFundTraceForm 3) (T i)
    | ⟨0, _⟩ => hT_r₁
    | ⟨1, _⟩ => hT_r₂
  have hcan_48 : IsAnomalyCancelled ![4, 8] ![1, 2] ![11, -9] ![5, 1] := by
    rw [isAnomalyCancelled_two_iff]
    norm_num
  have hcan : IsAnomalyCancelled d T p q := by
    rw [hd_eq]
    exact hcan_48
  have hphys := isGaugeAnomalyFree_and_mixedTraces_of_reps (suFundRep 3)
    (hasDynkinIndex_suFundRep 3) ρSM hT_vec hcan
  have hclass := (twoFlavor_classification (d₁ := 4) (d₂ := 8) (T₁ := 1) (T₂ := 2)
    (p₁ := 11) (p₂ := -9) (q₁ := 5) (q₂ := 1)
    (by norm_num) (by norm_num) (by norm_num)).mp hcan_48
  have hsol_ex : ∃ n k l : ℤ, n ≠ 0 ∧ k ≠ 0 ∧ l ≠ 0 ∧
      p 0 = twoFlavorSolP₁ (d 0) (d 1) n k l ∧
      q 0 = twoFlavorSolQ₁ (d 0) (d 1) n k l ∧
      p 1 = twoFlavorSolP₂ (d 0) (d 1) n k l ∧
      q 1 = twoFlavorSolQ₂ (d 0) (d 1) n k l := by
    have hd0 : d 0 = 4 := by rw [hd_eq]; rfl
    have hd1 : d 1 = 8 := by rw [hd_eq]; rfl
    rw [hd0, hd1]
    rcases hclass with ⟨h48, _⟩ | ⟨_, ⟨hq1, _⟩ | hex⟩
    · exfalso; norm_num at h48
    · exfalso; norm_num at hq1
    · exact hex
  refine ⟨hd_eq, hT_vec, ?_, ?_, ?_, by decide, by decide, hphys.1, hsol_ex, ?_⟩
  · rw [hd_eq]; decide
  · rw [hd_eq]; decide
  · rw [hd_eq]; decide
  · simp only [twoFlavorSolP₁_apply, twoFlavorSolQ₁_apply, twoFlavorSolP₂_apply,
      twoFlavorSolQ₂_apply, twoFlavorRawP₁_apply, twoFlavorRawQ₁_apply,
      twoFlavorRawP₂_apply, twoFlavorRawQ₂_apply, twoFlavorMu₂_apply]
    decide

end Papers.arxiv_2205_03428
