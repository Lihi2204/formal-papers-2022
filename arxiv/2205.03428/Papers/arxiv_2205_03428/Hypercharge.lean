module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alessandro Podo and Filippo Revello, "Integer solutions to the anomaly equations for a class of
chiral gauge theories", arXiv:2205.03428 (v1), https://arxiv.org/abs/2205.03428. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2205_03428.TwoFlavor
public import Papers.arxiv_2205_03428.ThreeFlavor

/-!
# Inclusion of Hypercharge and Mixed Anomaly Cancellation

Formalizes Section 4 (`\label{sec:hypercharge}`, lines 392–477) of Podo and Revello
(`arXiv:2205.03428v1`) under standard Lean axioms, treating mixed gauge anomalies for
`G_SM = SU(3)_QCD × SU(2)_EW × U(1)_Y`:
1. **General mixed hypercharge anomaly cancellation (`\label{eq:general_y}`, lines 399–404)**:
   `IsHyperchargeAnomalyFree`, automatic satisfaction for vectorlike charges
   (`isHyperchargeAnomalyFree_of_vectorlike`), and reduction to `IsFlavorHyperchargeCancelled`
   for flavor-uniform hypercharges (`isHyperchargeAnomalyFree_uniform_iff`).
2. **Models with `n_f = 2` (`\label{sec:hyper_nf2}`, lines 410–434)**:
   `isFlavorHyperchargeCancelled_two_iff`, equal-dimension classification
   `hypercharge_twoFlavor_equal_dim_iff` and `hypercharge_twoFlavor_equal_dim` (eq. (422)) with
   standing-hypothesis witness `hypercharge_twoFlavor_equal_dim_witness`, secant evaluations of
   `hyperchargeQPlus` and `hyperchargeQMinus`, and vanishing of uniform
   hypercharges for `0 < d₁ < d₂` (`hypercharge_twoFlavor_distinct_dim_vanishing`).
3. **Models with `n_f = 3` and irreducible representations (lines 435–477)**:
   `isFlavorHyperchargeCancelled_three_iff` (`\label{eq:ny3}`–`\label{eq:ny3b}`), determinant
   vanishing `hypercharge_threeFlavor_det`, linear relation
   `hypercharge_threeFlavor_linear_y` (eq. (461)), pure-sum non-existence characterization
   `hypercharge_threeFlavor_no_equal_pq_iff` (Footnote 6), quadratic reduction
   `hypercharge_threeFlavor_quadratic_reduction` and `hypercharge_threeFlavor_nontrivial_iff`
   (eqs. (467)–(469)), and reduced discriminant criteria `hypercharge_threeFlavor_disc_iff` and
   `hypercharge_threeFlavor_cancelled_disc_iff` with explicit nontrivial reconstruction
   `hypercharge_threeFlavor_explicit_nontrivial_solution` and standing-hypothesis witness
   `hypercharge_threeFlavor_witness`.

## Source correspondence

- `integers.tex`, Section 4 (`\label{sec:hypercharge}`,
  lines 392–477).
- Note on source formulas: `\label{eq:ny3}` (line 439) prints `(p_3 + q_2)` for `(p_3 + q_3)`;
  Footnote 6 (line 464) prints `p_i + q_i = 0` for the pure-sum condition `p_i - q_i = 0`;
  eq. (46) (line 474) prints `(p_3 - q_3)` and `(p_i - q_i)` without squares and `d_1 D_{23}`
  instead of `d_3 D_{12}` in the final bracketed term (`hyperchargeThreeFlavorReducedDisc`
  records the exact reduced discriminant `B^2 - A C`; see `Papers/arxiv_2205_03428/README.md`,
  `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2205_03428

open Matrix
open scoped BigOperators

/-! ### General hypercharge anomaly cancellation -/

section GeneralHypercharge

/-- Mixed `U(1)_Y × [U(1)]²` and `U(1) × [U(1)_Y]²` gauge anomaly cancellation equations
(`\label{eq:general_y}`, lines 399–404) for `ν = n_f` chiral fermion pairs decomposed into
`m i` irreducible `SU(3)_QCD × SU(2)_EW` fragments of dimensions `d i α` and hypercharges
`y i α`. -/
def IsHyperchargeAnomalyFree {ν : ℕ} (m : Fin ν → ℕ)
    (d y : ∀ i : Fin ν, Fin (m i) → ℤ) (p q : Fin ν → ℤ) : Prop :=
  (∑ i : Fin ν, (p i + q i) * ∑ α : Fin (m i), d i α * y i α ^ 2 = 0) ∧
  (∑ i : Fin ν, (p i ^ 2 - q i ^ 2) * ∑ α : Fin (m i), d i α * y i α = 0)

@[simp] theorem isHyperchargeAnomalyFree_def {ν : ℕ} (m : Fin ν → ℕ)
    (d y : ∀ i : Fin ν, Fin (m i) → ℤ) (p q : Fin ν → ℤ) :
    IsHyperchargeAnomalyFree m d y p q ↔
      (∑ i : Fin ν, (p i + q i) * ∑ α : Fin (m i), d i α * y i α ^ 2 = 0) ∧
      (∑ i : Fin ν, (p i ^ 2 - q i ^ 2) * ∑ α : Fin (m i), d i α * y i α = 0) := Iff.rfl

/-- Vectorlike `U(1)` charge assignments (`q_i = -p_i`) automatically satisfy the mixed
hypercharge anomaly equations `\label{eq:general_y}` for arbitrary hypercharges `y`. -/
theorem isHyperchargeAnomalyFree_of_vectorlike {ν : ℕ} (m : Fin ν → ℕ)
    (d y : ∀ i : Fin ν, Fin (m i) → ℤ) (p q : Fin ν → ℤ) (hvl : ∀ i, p i + q i = 0) :
    IsHyperchargeAnomalyFree m d y p q := by
  rw [isHyperchargeAnomalyFree_def]
  refine ⟨Finset.sum_eq_zero fun i _ ↦ by rw [hvl i, zero_mul], Finset.sum_eq_zero fun i _ ↦ ?_⟩
  have hfac : p i ^ 2 - q i ^ 2 = (p i + q i) * (p i - q i) := by ring
  rw [hfac, hvl i, zero_mul, zero_mul]

/-- Mixed hypercharge anomaly cancellation when each flavor `i` carries a single flavor-level
hypercharge `y i` and total `SU(3)_QCD × SU(2)_EW` dimension `d i`. -/
def IsFlavorHyperchargeCancelled {ν : ℕ} (d y p q : Fin ν → ℤ) : Prop :=
  (∑ i : Fin ν, (p i + q i) * d i * y i ^ 2 = 0) ∧
  (∑ i : Fin ν, (p i ^ 2 - q i ^ 2) * d i * y i = 0)

@[simp] theorem isFlavorHyperchargeCancelled_def {ν : ℕ} (d y p q : Fin ν → ℤ) :
    IsFlavorHyperchargeCancelled d y p q ↔
      (∑ i : Fin ν, (p i + q i) * d i * y i ^ 2 = 0) ∧
      (∑ i : Fin ν, (p i ^ 2 - q i ^ 2) * d i * y i = 0) := Iff.rfl

/-- Vectorlike `U(1)` charge assignments (`q_i = -p_i`) automatically satisfy
`IsFlavorHyperchargeCancelled` for arbitrary hypercharges `y`. -/
theorem isFlavorHyperchargeCancelled_of_vectorlike {ν : ℕ} (d y p q : Fin ν → ℤ)
    (hvl : ∀ i, p i + q i = 0) : IsFlavorHyperchargeCancelled d y p q := by
  rw [isFlavorHyperchargeCancelled_def]
  refine ⟨Finset.sum_eq_zero fun i _ ↦ by rw [hvl i, zero_mul, zero_mul],
    Finset.sum_eq_zero fun i _ ↦ ?_⟩
  have hfac : p i ^ 2 - q i ^ 2 = (p i + q i) * (p i - q i) := by ring
  rw [hfac, hvl i, zero_mul, zero_mul, zero_mul]

/-- When all fragments within each flavor `i` share the same hypercharge `yFrag i α = y i` and
have total dimension `∑ α, dFrag i α = d i`, `IsHyperchargeAnomalyFree` reduces to
`IsFlavorHyperchargeCancelled`. -/
theorem isHyperchargeAnomalyFree_uniform_iff {ν : ℕ} (m : Fin ν → ℕ)
    (dFrag yFrag : ∀ i : Fin ν, Fin (m i) → ℤ) (d y p q : Fin ν → ℤ)
    (hy : ∀ i α, yFrag i α = y i) (hd : ∀ i, (∑ α : Fin (m i), dFrag i α) = d i) :
    IsHyperchargeAnomalyFree m dFrag yFrag p q ↔ IsFlavorHyperchargeCancelled d y p q := by
  simp_rw [isHyperchargeAnomalyFree_def, isFlavorHyperchargeCancelled_def, hy, ← Finset.sum_mul,
    hd, ← mul_assoc]

end GeneralHypercharge

/-! ### Models with `n_f = 2` (`\label{sec:hyper_nf2}`, lines 410–434) -/

section TwoFlavorHypercharge

/-- Expanded `n_f = 2` hypercharge anomaly system (`\label{eq:ny}`, lines 415–416). -/
theorem isFlavorHyperchargeCancelled_two_iff (d₁ d₂ y₁ y₂ p₁ p₂ q₁ q₂ : ℤ) :
    IsFlavorHyperchargeCancelled ![d₁, d₂] ![y₁, y₂] ![p₁, p₂] ![q₁, q₂] ↔
      (p₁ + q₁) * d₁ * y₁ ^ 2 + (p₂ + q₂) * d₂ * y₂ ^ 2 = 0 ∧
      (p₁ ^ 2 - q₁ ^ 2) * d₁ * y₁ + (p₂ ^ 2 - q₂ ^ 2) * d₂ * y₂ = 0 := by
  rw [isFlavorHyperchargeCancelled_def]
  simp [Fin.sum_univ_two]

private lemma equal_dim_branch {d₁ y₁ y₂ p₁ q₁ : ℤ}
    (hd₁ : d₁ ≠ 0) (hpq₁ : p₁ + q₁ ≠ 0)
    (hquad : (p₁ + q₁) * d₁ * y₁ ^ 2 + (-p₁ + -q₁) * d₁ * y₂ ^ 2 = 0)
    (hlin : (p₁ ^ 2 - q₁ ^ 2) * d₁ * y₁ + ((-p₁) ^ 2 - (-q₁) ^ 2) * d₁ * y₂ = 0) :
    y₂ = -y₁ ∨ (p₁ = q₁ ∧ y₂ = y₁) := by
  have hysq : y₁ ^ 2 - y₂ ^ 2 = 0 := by
    have hmul : (p₁ + q₁) * d₁ * (y₁ ^ 2 - y₂ ^ 2) = 0 := by linarith [hquad]
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hpq₁ hd₁)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hysq) with hy | hy
  · have hlin' : (p₁ + q₁) * (p₁ - q₁) * d₁ * (2 * y₁) = 0 := by
      calc
        _ = (p₁ ^ 2 - q₁ ^ 2) * d₁ * y₁ + ((-p₁) ^ 2 - (-q₁) ^ 2) * d₁ * y₂ := by
          rw [← hy]; ring
        _ = 0 := hlin
    rcases mul_eq_zero.mp hlin' with h12 | hy2
    · rcases mul_eq_zero.mp h12 with h1 | hd1_0
      · rcases mul_eq_zero.mp h1 with hpq1_0 | hpq_diff
        · exact absurd hpq1_0 hpq₁
        · exact Or.inr ⟨sub_eq_zero.mp hpq_diff, hy.symm⟩
      · exact absurd hd1_0 hd₁
    · exact Or.inl (by linarith [(mul_eq_zero.mp hy2).resolve_left (by norm_num : (2 : ℤ) ≠ 0)])
  · exact Or.inl (by linarith)

/-- Equal-dimension (`d₁ = d₂ ≠ 0`, `T₁ = T₂`) classification equivalence for `n_f = 2` with
`p₁ + q₁ ≠ 0` (eq. (422)): a charge and uniform-hypercharge assignment cancels all gauge and
mixed hypercharge anomalies if and only if `(p₂ = -p₁, q₂ = -q₁, y₂ = -y₁)` or
`(p₂ = -q₁, q₂ = -p₁, y₂ = y₁)`. -/
theorem hypercharge_twoFlavor_equal_dim_iff {d₁ d₂ T₁ T₂ y₁ y₂ p₁ p₂ q₁ q₂ : ℤ}
    (hd : d₁ = d₂) (hd₁ : d₁ ≠ 0) (hT : T₁ = T₂) (hpq₁ : p₁ + q₁ ≠ 0) :
    (IsAnomalyCancelled ![d₁, d₂] ![T₁, T₂] ![p₁, p₂] ![q₁, q₂] ∧
      IsFlavorHyperchargeCancelled ![d₁, d₂] ![y₁, y₂] ![p₁, p₂] ![q₁, q₂]) ↔
      (p₂ = -p₁ ∧ q₂ = -q₁ ∧ y₂ = -y₁) ∨ (p₂ = -q₁ ∧ q₂ = -p₁ ∧ y₂ = y₁) := by
  constructor
  · rintro ⟨hanom, hyc⟩
    have hclass := (twoFlavor_equal_dim_classification_of_eq hd hd₁ hT).mp hanom
    rw [isFlavorHyperchargeCancelled_two_iff] at hyc
    rcases hyc with ⟨hquad, hlin⟩
    subst hd hT
    rcases hclass with ⟨hq₁, hq₂⟩ | ⟨hp₂, hq₂⟩ | ⟨hp₂, hq₂⟩
    · exact absurd (by linarith) hpq₁
    · subst hp₂ hq₂
      rcases equal_dim_branch hd₁ hpq₁ hquad hlin with hy | ⟨hpq, hy⟩
      · exact Or.inl ⟨rfl, rfl, hy⟩
      · exact Or.inr ⟨by linarith, by linarith, hy⟩
    · subst hp₂ hq₂
      have hquad' : (p₁ + q₁) * d₁ * y₁ ^ 2 + (-p₁ + -q₁) * d₁ * (-y₂) ^ 2 = 0 := by
        linarith [hquad]
      have hlin' : (p₁ ^ 2 - q₁ ^ 2) * d₁ * y₁ + ((-p₁) ^ 2 - (-q₁) ^ 2) * d₁ * (-y₂) = 0 := by
        calc
          _ = (p₁ ^ 2 - q₁ ^ 2) * d₁ * y₁ + ((-q₁) ^ 2 - (-p₁) ^ 2) * d₁ * y₂ := by ring
          _ = 0 := hlin
      rcases equal_dim_branch hd₁ hpq₁ hquad' hlin' with hy | ⟨hpq, hy⟩
      · exact Or.inr ⟨rfl, rfl, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith, by linarith⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
      subst hd hT <;>
      rw [isAnomalyCancelled_two_iff, isFlavorHyperchargeCancelled_two_iff] <;>
      exact ⟨⟨by ring, by ring, by ring⟩, ⟨by ring, by ring⟩⟩

/-- Equal-dimension (`d₁ = d₂ ≠ 0`, `T₁ = T₂`) classification for `n_f = 2` with `p₁ + q₁ ≠ 0`
(eq. (422)): every solution satisfies either `(p₂ = -p₁, q₂ = -q₁, y₂ = -y₁)` or
`(p₂ = -q₁, q₂ = -p₁, y₂ = y₁)`. -/
theorem hypercharge_twoFlavor_equal_dim {d₁ d₂ T₁ T₂ y₁ y₂ p₁ p₂ q₁ q₂ : ℤ}
    (hd : d₁ = d₂) (hd₁ : d₁ ≠ 0) (hT : T₁ = T₂)
    (hanom : IsAnomalyCancelled ![d₁, d₂] ![T₁, T₂] ![p₁, p₂] ![q₁, q₂])
    (hpq₁ : p₁ + q₁ ≠ 0)
    (hyc : IsFlavorHyperchargeCancelled ![d₁, d₂] ![y₁, y₂] ![p₁, p₂] ![q₁, q₂]) :
    (p₂ = -p₁ ∧ q₂ = -q₁ ∧ y₂ = -y₁) ∨ (p₂ = -q₁ ∧ q₂ = -p₁ ∧ y₂ = y₁) :=
  (hypercharge_twoFlavor_equal_dim_iff hd hd₁ hT hpq₁).mp ⟨hanom, hyc⟩

/-- Standing-hypothesis non-vacuity witness for `hypercharge_twoFlavor_equal_dim_iff` with
`d₁ = d₂ = 4 ≠ 0`, `T₁ = T₂ = 1`, `p₁ + q₁ ≠ 0`, and `y₁ ≠ 0`. -/
theorem hypercharge_twoFlavor_equal_dim_witness :
    (4 : ℤ) = 4 ∧ (4 : ℤ) ≠ 0 ∧ (1 : ℤ) = 1 ∧ (1 : ℤ) + 0 ≠ 0 ∧ (1 : ℤ) ≠ 0 ∧
      IsAnomalyCancelled ![4, 4] ![1, 1] ![1, -1] ![0, 0] ∧
      IsFlavorHyperchargeCancelled ![4, 4] ![1, -1] ![1, -1] ![0, 0] := by
  refine ⟨rfl, by decide, rfl, by decide, by decide, ?_⟩
  exact (hypercharge_twoFlavor_equal_dim_iff
    (d₁ := 4) (d₂ := 4) (T₁ := 1) (T₂ := 1) (y₁ := 1) (y₂ := -1)
    (p₁ := 1) (p₂ := -1) (q₁ := 0) (q₂ := 0)
    rfl (by decide) rfl (by decide)).mpr (Or.inl ⟨rfl, rfl, rfl⟩)

/-- Auxiliary charge polynomial `Q⁺ ≡ (p₁² - q₁²) d₁ + (p₂² - q₂²) d₂`. -/
def hyperchargeQPlus (d₁ d₂ p₁ p₂ q₁ q₂ : ℤ) : ℤ :=
  (p₁ ^ 2 - q₁ ^ 2) * d₁ + (p₂ ^ 2 - q₂ ^ 2) * d₂

/-- Auxiliary charge polynomial `Q⁻ ≡ (p₁² - q₁²) d₁ - (p₂² - q₂²) d₂`. -/
def hyperchargeQMinus (d₁ d₂ p₁ p₂ q₁ q₂ : ℤ) : ℤ :=
  (p₁ ^ 2 - q₁ ^ 2) * d₁ - (p₂ ^ 2 - q₂ ^ 2) * d₂

@[simp, grind =] theorem hyperchargeQPlus_apply (d₁ d₂ p₁ p₂ q₁ q₂ : ℤ) :
    hyperchargeQPlus d₁ d₂ p₁ p₂ q₁ q₂ =
      (p₁ ^ 2 - q₁ ^ 2) * d₁ + (p₂ ^ 2 - q₂ ^ 2) * d₂ := by rw [hyperchargeQPlus]

@[simp, grind =] theorem hyperchargeQMinus_apply (d₁ d₂ p₁ p₂ q₁ q₂ : ℤ) :
    hyperchargeQMinus d₁ d₂ p₁ p₂ q₁ q₂ =
      (p₁ ^ 2 - q₁ ^ 2) * d₁ - (p₂ ^ 2 - q₂ ^ 2) * d₂ := by rw [hyperchargeQMinus]

/-- Evaluation of `Q⁺` on the raw `n_f = 2` secant parametrization (`\label{eq:gn2}`, line 431). -/
theorem hyperchargeQPlus_twoFlavorRaw (d₁ d₂ k l : ℤ) :
    hyperchargeQPlus d₁ d₂ (twoFlavorRawP₁ d₁ d₂ k l) (twoFlavorRawP₂ d₁ d₂ k l)
        (twoFlavorRawQ₁ d₁ d₂ k l) (twoFlavorRawQ₂ d₁ d₂ k l) =
      144 * d₁ * d₂ ^ 4 * k ^ 3 * l := by
  simp only [hyperchargeQPlus_apply, twoFlavorRawP₁_apply, twoFlavorRawQ₁_apply,
    twoFlavorRawP₂_apply, twoFlavorRawQ₂_apply]; ring

/-- Evaluation of `Q⁻` on the raw `n_f = 2` secant parametrization (`\label{eq:gn2}`, line 431). -/
theorem hyperchargeQMinus_twoFlavorRaw (d₁ d₂ k l : ℤ) :
    hyperchargeQMinus d₁ d₂ (twoFlavorRawP₁ d₁ d₂ k l) (twoFlavorRawP₂ d₁ d₂ k l)
        (twoFlavorRawQ₁ d₁ d₂ k l) (twoFlavorRawQ₂ d₁ d₂ k l) =
      48 * d₁ * (d₁ ^ 2 - d₂ ^ 2) * d₂ ^ 2 * k * l ^ 3 := by
  simp only [hyperchargeQMinus_apply, twoFlavorRawP₁_apply, twoFlavorRawQ₁_apply,
    twoFlavorRawP₂_apply, twoFlavorRawQ₂_apply]; ring

private lemma twoFlavor_sol_sq_diff_scale (d₁ d₂ n k l : ℤ) :
    ((twoFlavorMu₂ d₁ d₂ k l * twoFlavorSolP₁ d₁ d₂ n k l) ^ 2 -
      (twoFlavorMu₂ d₁ d₂ k l * twoFlavorSolQ₁ d₁ d₂ n k l) ^ 2) =
      n ^ 2 * (twoFlavorRawP₁ d₁ d₂ k l ^ 2 - twoFlavorRawQ₁ d₁ d₂ k l ^ 2) ∧
    ((twoFlavorMu₂ d₁ d₂ k l * twoFlavorSolP₂ d₁ d₂ n k l) ^ 2 -
      (twoFlavorMu₂ d₁ d₂ k l * twoFlavorSolQ₂ d₁ d₂ n k l) ^ 2) =
      n ^ 2 * (twoFlavorRawP₂ d₁ d₂ k l ^ 2 - twoFlavorRawQ₂ d₁ d₂ k l ^ 2) := by
  rw [twoFlavorMu₂_mul_solP₁, twoFlavorMu₂_mul_solQ₁,
    twoFlavorMu₂_mul_solP₂, twoFlavorMu₂_mul_solQ₂]
  exact ⟨by ring, by ring⟩

/-- Vanishing of uniform hypercharges for `n_f = 2` with distinct dimensions `0 < d₁ < d₂` and
`T₁ * d₂ = d₁ * T₂` (line 433): no chiral `U(1)` solution (`p₁ + q₁ ≠ 0`) admits nonzero
flavor-uniform hypercharges. -/
theorem hypercharge_twoFlavor_distinct_dim_vanishing {d₁ d₂ T₁ T₂ y₁ y₂ p₁ p₂ q₁ q₂ : ℤ}
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ < d₂) (hT : T₁ * d₂ = d₁ * T₂)
    (hanom : IsAnomalyCancelled ![d₁, d₂] ![T₁, T₂] ![p₁, p₂] ![q₁, q₂])
    (hpq₁ : p₁ + q₁ ≠ 0)
    (hyc : IsFlavorHyperchargeCancelled ![d₁, d₂] ![y₁, y₂] ![p₁, p₂] ![q₁, q₂]) :
    y₁ = 0 ∧ y₂ = 0 := by
  have hd₂ : 0 < d₂ := lt_trans hd₁ hd₁₂
  have hd_lin : (p₁ + q₁) * d₁ + (p₂ + q₂) * d₂ = 0 :=
    (isAnomalyCancelled_two_iff d₁ d₂ T₁ T₂ p₁ p₂ q₁ q₂).mp hanom |>.2.1
  rcases (isFlavorHyperchargeCancelled_two_iff d₁ d₂ y₁ y₂ p₁ p₂ q₁ q₂).mp hyc with ⟨hquad, hlin⟩
  have hysq : y₁ ^ 2 = y₂ ^ 2 := by
    have hmul : (p₁ + q₁) * d₁ * (y₁ ^ 2 - y₂ ^ 2) = 0 := by
      calc
        _ = ((p₁ + q₁) * d₁ * y₁ ^ 2 + (p₂ + q₂) * d₂ * y₂ ^ 2) -
            ((p₁ + q₁) * d₁ + (p₂ + q₂) * d₂) * y₂ ^ 2 := by ring
        _ = 0 := by rw [hquad, hd_lin, zero_mul, sub_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hpq₁ hd₁.ne'))
  obtain ⟨n, k, l, hn, hk, hl, hp₁, hq₁, hp₂, hq₂⟩ :=
    twoFlavor_chiral_completeness hd₁ hd₁₂ hT hanom hpq₁
  set μ := twoFlavorMu₂ d₁ d₂ k l
  obtain ⟨hs1, hs2⟩ := twoFlavor_sol_sq_diff_scale d₁ d₂ n k l
  have hmulP : μ ^ 2 * hyperchargeQPlus d₁ d₂ p₁ p₂ q₁ q₂ =
      n ^ 2 * (144 * d₁ * d₂ ^ 4 * k ^ 3 * l) := by
    rw [← hyperchargeQPlus_twoFlavorRaw d₁ d₂ k l, hyperchargeQPlus_apply, hyperchargeQPlus_apply,
      hp₁, hq₁, hp₂, hq₂]
    calc
      μ ^ 2 * _ = ((μ * twoFlavorSolP₁ d₁ d₂ n k l) ^ 2 -
            (μ * twoFlavorSolQ₁ d₁ d₂ n k l) ^ 2) * d₁ +
          ((μ * twoFlavorSolP₂ d₁ d₂ n k l) ^ 2 -
            (μ * twoFlavorSolQ₂ d₁ d₂ n k l) ^ 2) * d₂ := by ring
      _ = _ := by dsimp only [μ]; rw [hs1, hs2]; ring
  have hmulM : μ ^ 2 * hyperchargeQMinus d₁ d₂ p₁ p₂ q₁ q₂ =
      n ^ 2 * (48 * d₁ * (d₁ ^ 2 - d₂ ^ 2) * d₂ ^ 2 * k * l ^ 3) := by
    rw [← hyperchargeQMinus_twoFlavorRaw d₁ d₂ k l, hyperchargeQMinus_apply,
      hyperchargeQMinus_apply, hp₁, hq₁, hp₂, hq₂]
    calc
      μ ^ 2 * _ = ((μ * twoFlavorSolP₁ d₁ d₂ n k l) ^ 2 -
            (μ * twoFlavorSolQ₁ d₁ d₂ n k l) ^ 2) * d₁ -
          ((μ * twoFlavorSolP₂ d₁ d₂ n k l) ^ 2 -
            (μ * twoFlavorSolQ₂ d₁ d₂ n k l) ^ 2) * d₂ := by ring
      _ = _ := by dsimp only [μ]; rw [hs1, hs2]; ring
  have hQPlus_ne : hyperchargeQPlus d₁ d₂ p₁ p₂ q₁ q₂ ≠ 0 := fun hQ0 ↦ by
    rw [hQ0, mul_zero] at hmulP
    exact mul_ne_zero (pow_ne_zero 2 hn)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd₁.ne')
        (pow_ne_zero 4 hd₂.ne')) (pow_ne_zero 3 hk)) hl) hmulP.symm
  have hQMinus_ne : hyperchargeQMinus d₁ d₂ p₁ p₂ q₁ q₂ ≠ 0 := fun hQ0 ↦ by
    rw [hQ0, mul_zero] at hmulM
    exact mul_ne_zero (pow_ne_zero 2 hn)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hd₁.ne')
        (by nlinarith : d₁ ^ 2 - d₂ ^ 2 ≠ 0)) (pow_ne_zero 2 hd₂.ne')) hk)
        (pow_ne_zero 3 hl)) hmulM.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hy | hy
  · have hQ1 : hyperchargeQPlus d₁ d₂ p₁ p₂ q₁ q₂ * y₁ = 0 := by
      calc
        _ = (p₁ ^ 2 - q₁ ^ 2) * d₁ * y₁ + (p₂ ^ 2 - q₂ ^ 2) * d₂ * y₂ := by
          rw [hyperchargeQPlus_apply, ← hy]; ring
        _ = 0 := hlin
    exact ⟨(mul_eq_zero.mp hQ1).resolve_left hQPlus_ne,
      by linarith [(mul_eq_zero.mp hQ1).resolve_left hQPlus_ne]⟩
  · have hQ2 : hyperchargeQMinus d₁ d₂ p₁ p₂ q₁ q₂ * y₁ = 0 := by
      calc
        _ = (p₁ ^ 2 - q₁ ^ 2) * d₁ * y₁ + (p₂ ^ 2 - q₂ ^ 2) * d₂ * y₂ := by
          rw [hyperchargeQMinus_apply, hy]; ring
        _ = 0 := hlin
    exact ⟨(mul_eq_zero.mp hQ2).resolve_left hQMinus_ne,
      by linarith [(mul_eq_zero.mp hQ2).resolve_left hQMinus_ne]⟩

end TwoFlavorHypercharge

/-! ### Models with `n_f = 3` and irreducible representations (lines 435–477) -/

section ThreeFlavorHypercharge

/-- Expanded `n_f = 3` hypercharge anomaly system (`\label{eq:ny3}` and `\label{eq:ny3b}`). -/
theorem isFlavorHyperchargeCancelled_three_iff (d₁ d₂ d₃ y₁ y₂ y₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℤ) :
    IsFlavorHyperchargeCancelled ![d₁, d₂, d₃] ![y₁, y₂, y₃] ![p₁, p₂, p₃] ![q₁, q₂, q₃] ↔
      (p₁ + q₁) * d₁ * y₁ ^ 2 + (p₂ + q₂) * d₂ * y₂ ^ 2 + (p₃ + q₃) * d₃ * y₃ ^ 2 = 0 ∧
      (p₁ ^ 2 - q₁ ^ 2) * d₁ * y₁ + (p₂ ^ 2 - q₂ ^ 2) * d₂ * y₂ +
        (p₃ ^ 2 - q₃ ^ 2) * d₃ * y₃ = 0 := by
  rw [isFlavorHyperchargeCancelled_def]; simp [Fin.sum_univ_three, add_assoc]

/-- The `3 × 3` matrix determinant in eq. (447) governing the `n_f = 3` quadratic hypercharge
constraint. -/
def hyperchargeThreeFlavorDet (d₁ d₂ d₃ T₁ T₂ T₃ y₁ y₂ y₃ : ℤ) : ℤ :=
  Matrix.det ![![d₁, d₂, d₃], ![T₁, T₂, T₃], ![d₁ * y₁ ^ 2, d₂ * y₂ ^ 2, d₃ * y₃ ^ 2]]

/-- Expansion of `hyperchargeThreeFlavorDet` in terms of `D_{ij} = d_i T_j - d_j T_i`
(`\label{eq:det}`, eq. (455)). -/
@[simp, grind =] theorem hyperchargeThreeFlavorDet_eq (d₁ d₂ d₃ T₁ T₂ T₃ y₁ y₂ y₃ : ℤ) :
    hyperchargeThreeFlavorDet d₁ d₂ d₃ T₁ T₂ T₃ y₁ y₂ y₃ =
      y₁ ^ 2 * d₁ * dynkinDet d₂ T₂ d₃ T₃ + y₂ ^ 2 * d₂ * dynkinDet d₃ T₃ d₁ T₁ +
      y₃ ^ 2 * d₃ * dynkinDet d₁ T₁ d₂ T₂ := by
  have h := Matrix.det_fin_three
    (![![d₁, d₂, d₃], ![T₁, T₂, T₃], ![d₁ * y₁ ^ 2, d₂ * y₂ ^ 2, d₃ * y₃ ^ 2]] :
      Matrix (Fin 3) (Fin 3) ℤ)
  rw [hyperchargeThreeFlavorDet, h]; simp [dynkinDet_apply]; ring

private lemma threeFlavor_elim_mul_identity (d₁ d₂ d₃ T₁ T₂ T₃ s₁ s₂ s₃ z₁ z₂ z₃ : ℤ) :
    s₁ * (z₁ * dynkinDet d₂ T₂ d₃ T₃ + z₂ * dynkinDet d₃ T₃ d₁ T₁ +
        z₃ * dynkinDet d₁ T₁ d₂ T₂) =
      dynkinDet d₂ T₂ d₃ T₃ * (s₁ * z₁ + s₂ * z₂ + s₃ * z₃) +
      z₂ * ((s₁ * T₁ + s₂ * T₂ + s₃ * T₃) * d₃ - (s₁ * d₁ + s₂ * d₂ + s₃ * d₃) * T₃) +
      z₃ * ((s₁ * d₁ + s₂ * d₂ + s₃ * d₃) * T₂ - (s₁ * T₁ + s₂ * T₂ + s₃ * T₃) * d₂) := by
  simp only [dynkinDet_apply]; ring

/-- Vanishing of `hyperchargeThreeFlavorDet` (`\label{eq:det}`, eqs. (447)–(455)) for any
`n_f = 3` solution with `p₁ + q₁ ≠ 0`. -/
theorem hypercharge_threeFlavor_det {d₁ d₂ d₃ T₁ T₂ T₃ y₁ y₂ y₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℤ}
    (hanom : IsAnomalyCancelled ![d₁, d₂, d₃] ![T₁, T₂, T₃] ![p₁, p₂, p₃] ![q₁, q₂, q₃])
    (hpq₁ : p₁ + q₁ ≠ 0)
    (hquad : (p₁ + q₁) * d₁ * y₁ ^ 2 + (p₂ + q₂) * d₂ * y₂ ^ 2 +
      (p₃ + q₃) * d₃ * y₃ ^ 2 = 0) :
    hyperchargeThreeFlavorDet d₁ d₂ d₃ T₁ T₂ T₃ y₁ y₂ y₃ = 0 := by
  obtain ⟨hlinT, hlind, _⟩ :=
    (isAnomalyCancelled_three_iff d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃).mp hanom
  have hid := threeFlavor_elim_mul_identity d₁ d₂ d₃ T₁ T₂ T₃
    (p₁ + q₁) (p₂ + q₂) (p₃ + q₃) (y₁ ^ 2 * d₁) (y₂ ^ 2 * d₂) (y₃ ^ 2 * d₃)
  have hquad' : (p₁ + q₁) * (y₁ ^ 2 * d₁) + (p₂ + q₂) * (y₂ ^ 2 * d₂) +
      (p₃ + q₃) * (y₃ ^ 2 * d₃) = 0 := by linarith [hquad]
  rw [← hyperchargeThreeFlavorDet_eq, hquad', hlinT, hlind] at hid
  exact (mul_eq_zero.mp (by linarith [hid])).resolve_left hpq₁

/-- Equivalence between `\label{eq:ny3}` and `hyperchargeThreeFlavorDet = 0` when `D₂₃ ≠ 0` and
`p₁ + q₁ ≠ 0`. -/
theorem hypercharge_threeFlavor_det_iff {d₁ d₂ d₃ T₁ T₂ T₃ y₁ y₂ y₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℤ}
    (hanom : IsAnomalyCancelled ![d₁, d₂, d₃] ![T₁, T₂, T₃] ![p₁, p₂, p₃] ![q₁, q₂, q₃])
    (hD23 : dynkinDet d₂ T₂ d₃ T₃ ≠ 0) (hpq₁ : p₁ + q₁ ≠ 0) :
    (p₁ + q₁) * d₁ * y₁ ^ 2 + (p₂ + q₂) * d₂ * y₂ ^ 2 + (p₃ + q₃) * d₃ * y₃ ^ 2 = 0 ↔
      hyperchargeThreeFlavorDet d₁ d₂ d₃ T₁ T₂ T₃ y₁ y₂ y₃ = 0 := by
  refine ⟨hypercharge_threeFlavor_det hanom hpq₁, fun hdet ↦ ?_⟩
  obtain ⟨hlinT, hlind, _⟩ :=
    (isAnomalyCancelled_three_iff d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃).mp hanom
  have hid := threeFlavor_elim_mul_identity d₁ d₂ d₃ T₁ T₂ T₃
    (p₁ + q₁) (p₂ + q₂) (p₃ + q₃) (y₁ ^ 2 * d₁) (y₂ ^ 2 * d₂) (y₃ ^ 2 * d₃)
  rw [← hyperchargeThreeFlavorDet_eq, hdet, hlinT, hlind] at hid
  have hmul : dynkinDet d₂ T₂ d₃ T₃ *
      ((p₁ + q₁) * d₁ * y₁ ^ 2 + (p₂ + q₂) * d₂ * y₂ ^ 2 + (p₃ + q₃) * d₃ * y₃ ^ 2) = 0 := by
    calc
      _ = dynkinDet d₂ T₂ d₃ T₃ * ((p₁ + q₁) * (y₁ ^ 2 * d₁) + (p₂ + q₂) * (y₂ ^ 2 * d₂) +
            (p₃ + q₃) * (y₃ ^ 2 * d₃)) := by ring
      _ = 0 := by linarith [hid]
  exact (mul_eq_zero.mp hmul).resolve_left hD23

/-- Equivalence between `\label{eq:ny3b}` and the reduced linear hypercharge relation (eq. (461))
when `D₂₃ ≠ 0` and `p₁ + q₁ ≠ 0`. -/
theorem hypercharge_threeFlavor_linear_y_iff {d₁ d₂ d₃ T₁ T₂ T₃ y₁ y₂ y₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℤ}
    (hanom : IsAnomalyCancelled ![d₁, d₂, d₃] ![T₁, T₂, T₃] ![p₁, p₂, p₃] ![q₁, q₂, q₃])
    (hD23 : dynkinDet d₂ T₂ d₃ T₃ ≠ 0) (hpq₁ : p₁ + q₁ ≠ 0) :
    (p₁ ^ 2 - q₁ ^ 2) * d₁ * y₁ + (p₂ ^ 2 - q₂ ^ 2) * d₂ * y₂ +
        (p₃ ^ 2 - q₃ ^ 2) * d₃ * y₃ = 0 ↔
      (p₁ - q₁) * d₁ * y₁ * dynkinDet d₂ T₂ d₃ T₃ +
        (p₂ - q₂) * d₂ * y₂ * dynkinDet d₃ T₃ d₁ T₁ +
        (p₃ - q₃) * d₃ * y₃ * dynkinDet d₁ T₁ d₂ T₂ = 0 := by
  obtain ⟨hlinT, hlind, _⟩ :=
    (isAnomalyCancelled_three_iff d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃).mp hanom
  have hid := threeFlavor_elim_mul_identity d₁ d₂ d₃ T₁ T₂ T₃ (p₁ + q₁) (p₂ + q₂) (p₃ + q₃)
    ((p₁ - q₁) * d₁ * y₁) ((p₂ - q₂) * d₂ * y₂) ((p₃ - q₃) * d₃ * y₃)
  have hlin_eq : (p₁ + q₁) * ((p₁ - q₁) * d₁ * y₁) + (p₂ + q₂) * ((p₂ - q₂) * d₂ * y₂) +
      (p₃ + q₃) * ((p₃ - q₃) * d₃ * y₃) =
      (p₁ ^ 2 - q₁ ^ 2) * d₁ * y₁ + (p₂ ^ 2 - q₂ ^ 2) * d₂ * y₂ +
        (p₃ ^ 2 - q₃ ^ 2) * d₃ * y₃ := by ring
  rw [hlinT, hlind, hlin_eq] at hid
  exact ⟨fun hlin ↦ (mul_eq_zero.mp (by rw [hlin] at hid; linarith [hid])).resolve_left hpq₁,
    fun hred ↦ (mul_eq_zero.mp (by rw [hred] at hid; linarith [hid])).resolve_left hD23⟩

/-- Reduced linear hypercharge relation (eq. (461)): under `IsAnomalyCancelled`, `D₂₃ ≠ 0`,
`p₁ + q₁ ≠ 0`, and `\label{eq:ny3b}`, `(p₁ - q₁) d₁ y₁ D₂₃ + (p₂ - q₂) d₂ y₂ D₃₁ +
(p₃ - q₃) d₃ y₃ D₁₂ = 0`. -/
theorem hypercharge_threeFlavor_linear_y {d₁ d₂ d₃ T₁ T₂ T₃ y₁ y₂ y₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℤ}
    (hanom : IsAnomalyCancelled ![d₁, d₂, d₃] ![T₁, T₂, T₃] ![p₁, p₂, p₃] ![q₁, q₂, q₃])
    (hD23 : dynkinDet d₂ T₂ d₃ T₃ ≠ 0) (hpq₁ : p₁ + q₁ ≠ 0)
    (hlin : (p₁ ^ 2 - q₁ ^ 2) * d₁ * y₁ + (p₂ ^ 2 - q₂ ^ 2) * d₂ * y₂ +
      (p₃ ^ 2 - q₃ ^ 2) * d₃ * y₃ = 0) :
    (p₁ - q₁) * d₁ * y₁ * dynkinDet d₂ T₂ d₃ T₃ +
      (p₂ - q₂) * d₂ * y₂ * dynkinDet d₃ T₃ d₁ T₁ +
      (p₃ - q₃) * d₃ * y₃ * dynkinDet d₁ T₁ d₂ T₂ = 0 :=
  (hypercharge_threeFlavor_linear_y_iff hanom hD23 hpq₁).mp hlin

/-- Footnote 6 characterization (`integers.tex:464`, where
`p_i + q_i = 0` is printed for the pure-sum condition `p_i - q_i = 0`): when `d₁ ≠ 0` and
`D₂₃ ≠ 0`, there is no nontrivial anomaly-cancelled assignment with `q_i = p_i` for all
`i = 1, 2, 3` if and only if `d₁ D₂₃³ + d₂ D₃₁³ + d₃ D₁₂³ ≠ 0`. -/
theorem hypercharge_threeFlavor_no_equal_pq_iff {d₁ d₂ d₃ T₁ T₂ T₃ : ℤ}
    (hd₁ : d₁ ≠ 0) (hD23 : dynkinDet d₂ T₂ d₃ T₃ ≠ 0) :
    (¬ ∃ p₁ p₂ p₃ : ℤ, (p₁ ≠ 0 ∨ p₂ ≠ 0 ∨ p₃ ≠ 0) ∧
      IsAnomalyCancelled ![d₁, d₂, d₃] ![T₁, T₂, T₃] ![p₁, p₂, p₃] ![p₁, p₂, p₃]) ↔
      d₁ * dynkinDet d₂ T₂ d₃ T₃ ^ 3 + d₂ * dynkinDet d₃ T₃ d₁ T₁ ^ 3 +
        d₃ * dynkinDet d₁ T₁ d₂ T₂ ^ 3 ≠ 0 := by
  set D₁₂ := dynkinDet d₁ T₁ d₂ T₂
  set D₂₃ := dynkinDet d₂ T₂ d₃ T₃
  set D₃₁ := dynkinDet d₃ T₃ d₁ T₁
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨p₁, p₂, p₃, hne, hanom⟩
    obtain ⟨h1, h2, h3⟩ :=
      (isAnomalyCancelled_three_iff d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ p₁ p₂ p₃).mp hanom
    have hp1d1 : p₂ * d₂ + p₃ * d₃ = -p₁ * d₁ := by linarith
    have hp23 : p₂ * D₁₂ = p₃ * D₃₁ := by
      have hid : 2 * (p₂ * D₁₂ - p₃ * D₃₁) =
          d₁ * ((p₁ + p₁) * T₁ + (p₂ + p₂) * T₂ + (p₃ + p₃) * T₃) -
          T₁ * ((p₁ + p₁) * d₁ + (p₂ + p₂) * d₂ + (p₃ + p₃) * d₃) := by
        simp only [D₁₂, D₃₁, dynkinDet_apply]; ring
      rw [h1, h2, mul_zero, mul_zero, sub_self] at hid
      exact sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_left (by norm_num))
    have hp2 : p₂ * D₂₃ = D₃₁ * p₁ := by
      apply mul_left_cancel₀ hd₁
      have hcyc : d₁ * D₂₃ + d₂ * D₃₁ + d₃ * D₁₂ = 0 := dynkinDet_cyclic d₁ d₂ d₃ T₁ T₂ T₃
      calc
        d₁ * (p₂ * D₂₃) = p₂ * (d₁ * D₂₃) := by ring
        _ = p₂ * (-d₂ * D₃₁ - d₃ * D₁₂) := by
          rw [show d₁ * D₂₃ = -d₂ * D₃₁ - d₃ * D₁₂ by linarith]
        _ = -p₂ * d₂ * D₃₁ - d₃ * (p₂ * D₁₂) := by ring
        _ = -p₂ * d₂ * D₃₁ - d₃ * (p₃ * D₃₁) := by rw [hp23]
        _ = -(p₂ * d₂ + p₃ * d₃) * D₃₁ := by ring
        _ = (p₁ * d₁) * D₃₁ := by rw [hp1d1]; ring
        _ = d₁ * (D₃₁ * p₁) := by ring
    have hp3 : p₃ * D₂₃ = D₁₂ * p₁ := by
      apply mul_left_cancel₀ hd₁
      have hcyc : d₁ * D₂₃ + d₂ * D₃₁ + d₃ * D₁₂ = 0 := dynkinDet_cyclic d₁ d₂ d₃ T₁ T₂ T₃
      calc
        d₁ * (p₃ * D₂₃) = p₃ * (d₁ * D₂₃) := by ring
        _ = p₃ * (-d₂ * D₃₁ - d₃ * D₁₂) := by
          rw [show d₁ * D₂₃ = -d₂ * D₃₁ - d₃ * D₁₂ by linarith]
        _ = -d₂ * (p₃ * D₃₁) - p₃ * d₃ * D₁₂ := by ring
        _ = -d₂ * (p₂ * D₁₂) - p₃ * d₃ * D₁₂ := by rw [← hp23]
        _ = -(p₂ * d₂ + p₃ * d₃) * D₁₂ := by ring
        _ = (p₁ * d₁) * D₁₂ := by rw [hp1d1]; ring
        _ = d₁ * (D₁₂ * p₁) := by ring
    have hp₁ : p₁ ≠ 0 := by
      intro hp1_0
      have hp2_0 : p₂ = 0 := (mul_eq_zero.mp (by rw [hp2, hp1_0, mul_zero])).resolve_right hD23
      have hp3_0 : p₃ = 0 := (mul_eq_zero.mp (by rw [hp3, hp1_0, mul_zero])).resolve_right hD23
      exact hne.elim (· hp1_0) (·.elim (· hp2_0) (· hp3_0))
    have hcub : 2 * p₁ ^ 3 * (d₁ * D₂₃ ^ 3 + d₂ * D₃₁ ^ 3 + d₃ * D₁₂ ^ 3) = 0 := by
      calc
        2 * p₁ ^ 3 * (d₁ * D₂₃ ^ 3 + d₂ * D₃₁ ^ 3 + d₃ * D₁₂ ^ 3) =
            D₂₃ ^ 3 * ((p₁ ^ 3 + p₁ ^ 3) * d₁) +
            2 * (D₃₁ * p₁) ^ 3 * d₂ + 2 * (D₁₂ * p₁) ^ 3 * d₃ := by ring
        _ = D₂₃ ^ 3 * ((p₁ ^ 3 + p₁ ^ 3) * d₁) +
            2 * (p₂ * D₂₃) ^ 3 * d₂ + 2 * (p₃ * D₂₃) ^ 3 * d₃ := by rw [← hp2, ← hp3]
        _ = D₂₃ ^ 3 * ((p₁ ^ 3 + p₁ ^ 3) * d₁ + (p₂ ^ 3 + p₂ ^ 3) * d₂ +
              (p₃ ^ 3 + p₃ ^ 3) * d₃) := by ring
        _ = 0 := by rw [h3, mul_zero]
    exact (mul_eq_zero.mp hcub).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hp₁))
  · intro hsum
    refine ⟨D₂₃, D₃₁, D₁₂, Or.inl hD23, ?_⟩
    rw [isAnomalyCancelled_three_iff]
    have hcycT : T₁ * D₂₃ + T₂ * D₃₁ + T₃ * D₁₂ = 0 := dynkinDet_cyclic_T d₁ d₂ d₃ T₁ T₂ T₃
    have hcycd : d₁ * D₂₃ + d₂ * D₃₁ + d₃ * D₁₂ = 0 := dynkinDet_cyclic d₁ d₂ d₃ T₁ T₂ T₃
    refine ⟨by linarith, by linarith, ?_⟩
    calc
      (D₂₃ ^ 3 + D₂₃ ^ 3) * d₁ + (D₃₁ ^ 3 + D₃₁ ^ 3) * d₂ + (D₁₂ ^ 3 + D₁₂ ^ 3) * d₃ =
          2 * (d₁ * D₂₃ ^ 3 + d₂ * D₃₁ ^ 3 + d₃ * D₁₂ ^ 3) := by ring
      _ = 0 := by rw [hsum, mul_zero]

/-- Homogeneous binary quadratic form in `(y₁, y₂)` (eqs. (467)–(469)) obtained by eliminating
`y₃` between `\label{eq:det}` and eq. (461). -/
def hyperchargeThreeFlavorQuadratic (d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ y₁ y₂ : ℤ) : ℤ :=
  y₁ ^ 2 * d₁ * dynkinDet d₂ T₂ d₃ T₃ *
      (d₃ * dynkinDet d₁ T₁ d₂ T₂ * (p₃ - q₃) ^ 2 + d₁ * dynkinDet d₂ T₂ d₃ T₃ * (p₁ - q₁) ^ 2) +
    y₂ ^ 2 * d₂ * dynkinDet d₃ T₃ d₁ T₁ *
      (d₃ * dynkinDet d₁ T₁ d₂ T₂ * (p₃ - q₃) ^ 2 + d₂ * dynkinDet d₃ T₃ d₁ T₁ * (p₂ - q₂) ^ 2) +
    2 * y₁ * y₂ * d₁ * d₂ * dynkinDet d₂ T₂ d₃ T₃ * dynkinDet d₃ T₃ d₁ T₁ * (p₁ - q₁) * (p₂ - q₂)

@[simp, grind =] theorem hyperchargeThreeFlavorQuadratic_apply
    (d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ y₁ y₂ : ℤ) :
    hyperchargeThreeFlavorQuadratic d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ y₁ y₂ =
      y₁ ^ 2 * d₁ * dynkinDet d₂ T₂ d₃ T₃ *
          (d₃ * dynkinDet d₁ T₁ d₂ T₂ * (p₃ - q₃) ^ 2 +
            d₁ * dynkinDet d₂ T₂ d₃ T₃ * (p₁ - q₁) ^ 2) +
        y₂ ^ 2 * d₂ * dynkinDet d₃ T₃ d₁ T₁ *
          (d₃ * dynkinDet d₁ T₁ d₂ T₂ * (p₃ - q₃) ^ 2 +
            d₂ * dynkinDet d₃ T₃ d₁ T₁ * (p₂ - q₂) ^ 2) +
        2 * y₁ * y₂ * d₁ * d₂ * dynkinDet d₂ T₂ d₃ T₃ * dynkinDet d₃ T₃ d₁ T₁ *
          (p₁ - q₁) * (p₂ - q₂) := by rw [hyperchargeThreeFlavorQuadratic]

private lemma quadratic_elim_poly (d₁ d₂ d₃ D₁₂ D₂₃ D₃₁ w₁ w₂ w₃ y₁ y₂ y₃ : ℤ) :
    y₁ ^ 2 * d₁ * D₂₃ * (d₃ * D₁₂ * w₃ ^ 2 + d₁ * D₂₃ * w₁ ^ 2) +
      y₂ ^ 2 * d₂ * D₃₁ * (d₃ * D₁₂ * w₃ ^ 2 + d₂ * D₃₁ * w₂ ^ 2) +
      2 * y₁ * y₂ * d₁ * d₂ * D₂₃ * D₃₁ * w₁ * w₂ =
    d₃ * D₁₂ * w₃ ^ 2 * (y₁ ^ 2 * d₁ * D₂₃ + y₂ ^ 2 * d₂ * D₃₁ + y₃ ^ 2 * d₃ * D₁₂) +
      (w₁ * d₁ * y₁ * D₂₃ + w₂ * d₂ * y₂ * D₃₁ + w₃ * d₃ * y₃ * D₁₂) *
      (w₁ * d₁ * y₁ * D₂₃ + w₂ * d₂ * y₂ * D₃₁ - w₃ * d₃ * y₃ * D₁₂) := by ring

/-- Reduction of `∃ y₃ : ℤ, IsFlavorHyperchargeCancelled ...` for fixed `(y₁, y₂)` to
`hyperchargeThreeFlavorQuadratic ... y₁ y₂ = 0` together with divisibility by
`(p₃ - q₃) * d₃ * D₁₂`. -/
theorem hypercharge_threeFlavor_quadratic_reduction
    {d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ y₁ y₂ : ℤ}
    (hanom : IsAnomalyCancelled ![d₁, d₂, d₃] ![T₁, T₂, T₃] ![p₁, p₂, p₃] ![q₁, q₂, q₃])
    (hD12 : dynkinDet d₁ T₁ d₂ T₂ ≠ 0) (hD23 : dynkinDet d₂ T₂ d₃ T₃ ≠ 0)
    (hd₃ : d₃ ≠ 0) (hpq₃ : p₃ ≠ q₃) (hpq₁ : p₁ + q₁ ≠ 0) :
    (∃ y₃ : ℤ,
      IsFlavorHyperchargeCancelled ![d₁, d₂, d₃] ![y₁, y₂, y₃] ![p₁, p₂, p₃] ![q₁, q₂, q₃]) ↔
      hyperchargeThreeFlavorQuadratic d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ y₁ y₂ = 0 ∧
      ((p₃ - q₃) * d₃ * dynkinDet d₁ T₁ d₂ T₂) ∣
        ((p₁ - q₁) * d₁ * y₁ * dynkinDet d₂ T₂ d₃ T₃ +
          (p₂ - q₂) * d₂ * y₂ * dynkinDet d₃ T₃ d₁ T₁) := by
  set c₃ := (p₃ - q₃) * d₃ * dynkinDet d₁ T₁ d₂ T₂
  set L₁₂ := (p₁ - q₁) * d₁ * y₁ * dynkinDet d₂ T₂ d₃ T₃ +
    (p₂ - q₂) * d₂ * y₂ * dynkinDet d₃ T₃ d₁ T₁
  constructor
  · rintro ⟨y₃, hyc⟩
    rcases (isFlavorHyperchargeCancelled_three_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hyc with
      ⟨hquad, hlin⟩
    have hdet := hypercharge_threeFlavor_det hanom hpq₁ hquad
    have hred := hypercharge_threeFlavor_linear_y hanom hD23 hpq₁ hlin
    have hid := quadratic_elim_poly d₁ d₂ d₃
      (dynkinDet d₁ T₁ d₂ T₂) (dynkinDet d₂ T₂ d₃ T₃) (dynkinDet d₃ T₃ d₁ T₁)
      (p₁ - q₁) (p₂ - q₂) (p₃ - q₃) y₁ y₂ y₃
    rw [← hyperchargeThreeFlavorQuadratic_apply, ← hyperchargeThreeFlavorDet_eq] at hid
    exact ⟨by rw [hid, hdet, hred]; ring, ⟨-y₃, by dsimp only [L₁₂, c₃]; linarith [hred]⟩⟩
  · rintro ⟨hQ, hdvd⟩
    refine ⟨-L₁₂ / c₃, ?_⟩
    have hdiv : c₃ * (-L₁₂ / c₃) = -L₁₂ := Int.mul_ediv_cancel' (dvd_neg.mpr hdvd)
    have hL' : (p₁ - q₁) * d₁ * y₁ * dynkinDet d₂ T₂ d₃ T₃ +
        (p₂ - q₂) * d₂ * y₂ * dynkinDet d₃ T₃ d₁ T₁ +
        (p₃ - q₃) * d₃ * (-L₁₂ / c₃) * dynkinDet d₁ T₁ d₂ T₂ = 0 := by
      dsimp only [L₁₂, c₃] at hdiv; linarith [hdiv]
    have hid := quadratic_elim_poly d₁ d₂ d₃
      (dynkinDet d₁ T₁ d₂ T₂) (dynkinDet d₂ T₂ d₃ T₃) (dynkinDet d₃ T₃ d₁ T₁)
      (p₁ - q₁) (p₂ - q₂) (p₃ - q₃) y₁ y₂ (-L₁₂ / c₃)
    rw [← hyperchargeThreeFlavorQuadratic_apply, ← hyperchargeThreeFlavorDet_eq,
      hQ, hL', zero_mul, add_zero] at hid
    have hpre : d₃ * dynkinDet d₁ T₁ d₂ T₂ * (p₃ - q₃) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hd₃ hD12) (pow_ne_zero 2 (sub_ne_zero.mpr hpq₃))
    rw [isFlavorHyperchargeCancelled_three_iff]
    exact ⟨(hypercharge_threeFlavor_det_iff hanom hD23 hpq₁).mpr
        ((mul_eq_zero.mp hid.symm).resolve_left hpre),
      (hypercharge_threeFlavor_linear_y_iff hanom hD23 hpq₁).mpr hL'⟩

/-- Equivalence between nontrivial integer hypercharge solutions `(y₁, y₂, y₃) ≠ (0, 0, 0)` and
nontrivial integer solutions `(y₁, y₂) ≠ (0, 0)` to `hyperchargeThreeFlavorQuadratic = 0` when
`D₁₂ ≠ 0`, `D₂₃ ≠ 0`, `d₃ ≠ 0`, `p₃ ≠ q₃`, and `p₁ + q₁ ≠ 0`. -/
theorem hypercharge_threeFlavor_nontrivial_iff {d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℤ}
    (hanom : IsAnomalyCancelled ![d₁, d₂, d₃] ![T₁, T₂, T₃] ![p₁, p₂, p₃] ![q₁, q₂, q₃])
    (hD12 : dynkinDet d₁ T₁ d₂ T₂ ≠ 0) (hD23 : dynkinDet d₂ T₂ d₃ T₃ ≠ 0)
    (hd₃ : d₃ ≠ 0) (hpq₃ : p₃ ≠ q₃) (hpq₁ : p₁ + q₁ ≠ 0) :
    (∃ y₁ y₂ y₃ : ℤ, (y₁ ≠ 0 ∨ y₂ ≠ 0 ∨ y₃ ≠ 0) ∧
      IsFlavorHyperchargeCancelled ![d₁, d₂, d₃] ![y₁, y₂, y₃] ![p₁, p₂, p₃] ![q₁, q₂, q₃]) ↔
      ∃ y₁ y₂ : ℤ, (y₁ ≠ 0 ∨ y₂ ≠ 0) ∧
        hyperchargeThreeFlavorQuadratic d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ y₁ y₂ = 0 := by
  set c₃ := (p₃ - q₃) * d₃ * dynkinDet d₁ T₁ d₂ T₂
  have hc₃ : c₃ ≠ 0 := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hpq₃) hd₃) hD12
  constructor
  · rintro ⟨y₁, y₂, y₃, hne, hyc⟩
    refine ⟨y₁, y₂, ?_, (hypercharge_threeFlavor_quadratic_reduction
      hanom hD12 hD23 hd₃ hpq₃ hpq₁).mp ⟨y₃, hyc⟩ |>.1⟩
    by_contra hzero; push Not at hzero; rcases hzero with ⟨rfl, rfl⟩
    have hred := hypercharge_threeFlavor_linear_y hanom hD23 hpq₁
      ((isFlavorHyperchargeCancelled_three_iff _ _ _ _ _ _ _ _ _ _ _ _).mp hyc |>.2)
    have hy₃ : y₃ = 0 := (mul_eq_zero.mp (by dsimp only [c₃]; linarith [hred])).resolve_left hc₃
    exact hne.elim (· rfl) (·.elim (· rfl) (· hy₃))
  · rintro ⟨y₁, y₂, hne, hQ⟩
    have hQ_scaled : hyperchargeThreeFlavorQuadratic d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃
        (c₃ * y₁) (c₃ * y₂) = 0 := by
      have hhom : hyperchargeThreeFlavorQuadratic d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃
          (c₃ * y₁) (c₃ * y₂) =
          c₃ ^ 2 * hyperchargeThreeFlavorQuadratic d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ y₁ y₂ := by
        simp only [hyperchargeThreeFlavorQuadratic_apply]; ring
      rw [hhom, hQ, mul_zero]
    have hdvd : c₃ ∣ ((p₁ - q₁) * d₁ * (c₃ * y₁) * dynkinDet d₂ T₂ d₃ T₃ +
        (p₂ - q₂) * d₂ * (c₃ * y₂) * dynkinDet d₃ T₃ d₁ T₁) :=
      ⟨(p₁ - q₁) * d₁ * y₁ * dynkinDet d₂ T₂ d₃ T₃ +
        (p₂ - q₂) * d₂ * y₂ * dynkinDet d₃ T₃ d₁ T₁, by ring⟩
    obtain ⟨y₃, hyc⟩ := (hypercharge_threeFlavor_quadratic_reduction
      hanom hD12 hD23 hd₃ hpq₃ hpq₁).mpr ⟨hQ_scaled, hdvd⟩
    refine ⟨c₃ * y₁, c₃ * y₂, y₃, ?_, hyc⟩
    rcases hne with hy₁ | hy₂
    · exact Or.inl (mul_ne_zero hc₃ hy₁)
    · exact Or.inr (Or.inl (mul_ne_zero hc₃ hy₂))

/-- Reduced discriminant `B² - A C` of `hyperchargeThreeFlavorQuadratic` (eqs. (467)–(469)). -/
def hyperchargeThreeFlavorReducedDisc (d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℤ) : ℤ :=
  -d₁ * d₂ * d₃ * dynkinDet d₁ T₁ d₂ T₂ * dynkinDet d₂ T₂ d₃ T₃ *
    dynkinDet d₃ T₃ d₁ T₁ * (p₃ - q₃) ^ 2 *
    (d₁ * dynkinDet d₂ T₂ d₃ T₃ * (p₁ - q₁) ^ 2 + d₂ * dynkinDet d₃ T₃ d₁ T₁ * (p₂ - q₂) ^ 2 +
      d₃ * dynkinDet d₁ T₁ d₂ T₂ * (p₃ - q₃) ^ 2)

@[simp, grind =] theorem hyperchargeThreeFlavorReducedDisc_apply
    (d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℤ) :
    hyperchargeThreeFlavorReducedDisc d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ =
      -d₁ * d₂ * d₃ * dynkinDet d₁ T₁ d₂ T₂ * dynkinDet d₂ T₂ d₃ T₃ *
        dynkinDet d₃ T₃ d₁ T₁ * (p₃ - q₃) ^ 2 *
        (d₁ * dynkinDet d₂ T₂ d₃ T₃ * (p₁ - q₁) ^ 2 + d₂ * dynkinDet d₃ T₃ d₁ T₁ * (p₂ - q₂) ^ 2 +
          d₃ * dynkinDet d₁ T₁ d₂ T₂ * (p₃ - q₃) ^ 2) := by rw [hyperchargeThreeFlavorReducedDisc]

private lemma binary_quad_root_poly (A B C δ : ℤ) :
    A * (δ - B) ^ 2 + 2 * B * (δ - B) * A + C * A ^ 2 = A * (δ ^ 2 - (B ^ 2 - A * C)) := by ring

private lemma reduced_disc_poly (d₁ d₂ d₃ D₁₂ D₂₃ D₃₁ w₁ w₂ w₃ : ℤ) :
    (d₁ * d₂ * D₂₃ * D₃₁ * w₁ * w₂) ^ 2 -
      (d₁ * D₂₃ * (d₃ * D₁₂ * w₃ ^ 2 + d₁ * D₂₃ * w₁ ^ 2)) *
        (d₂ * D₃₁ * (d₃ * D₁₂ * w₃ ^ 2 + d₂ * D₃₁ * w₂ ^ 2)) =
    -d₁ * d₂ * d₃ * D₁₂ * D₂₃ * D₃₁ * w₃ ^ 2 *
      (d₁ * D₂₃ * w₁ ^ 2 + d₂ * D₃₁ * w₂ ^ 2 + d₃ * D₁₂ * w₃ ^ 2) := by ring

/-- Completing-the-square discriminant identity `A · Q(y₁, y₂) = (A y₁ + B y₂)² - Δ² y₂²`
relating `hyperchargeThreeFlavorQuadratic` to `hyperchargeThreeFlavorReducedDisc`. -/
theorem hyperchargeThreeFlavorQuadratic_disc_identity
    (d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ y₁ y₂ : ℤ) :
    let D₁₂ := dynkinDet d₁ T₁ d₂ T₂
    let D₂₃ := dynkinDet d₂ T₂ d₃ T₃
    let D₃₁ := dynkinDet d₃ T₃ d₁ T₁
    let A := d₁ * D₂₃ * (d₃ * D₁₂ * (p₃ - q₃) ^ 2 + d₁ * D₂₃ * (p₁ - q₁) ^ 2)
    let B := d₁ * d₂ * D₂₃ * D₃₁ * (p₁ - q₁) * (p₂ - q₂)
    A * hyperchargeThreeFlavorQuadratic d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ y₁ y₂ =
      (A * y₁ + B * y₂) ^ 2 -
        hyperchargeThreeFlavorReducedDisc d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ * y₂ ^ 2 := by
  dsimp only
  rw [hyperchargeThreeFlavorQuadratic_apply, hyperchargeThreeFlavorReducedDisc_apply,
    ← reduced_disc_poly]; ring

private lemma int_dvd_of_sq_dvd_sq {a b : ℤ} (h : a ^ 2 ∣ b ^ 2) : a ∣ b := by
  have hdvd2 : a.natAbs ^ 2 ∣ b.natAbs ^ 2 := by
    rw [← Int.natAbs_pow, ← Int.natAbs_pow]; apply Int.ofNat_dvd.mp
    rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_sq, abs_sq]; exact h
  exact Int.natAbs_dvd.mp (Int.ofNat_dvd_left.mpr
    ((Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdvd2))

/-- Discriminant criterion (eq. (46), line 474): when `d₁, d₂, d₃ ≠ 0`, `D₁₂, D₂₃, D₃₁ ≠ 0`, and
`p₃ ≠ q₃`, `hyperchargeThreeFlavorQuadratic` admits a nontrivial integer solution
`(y₁, y₂) ≠ (0, 0)` if and only if `hyperchargeThreeFlavorReducedDisc` is a square `Δ²` in `ℤ`. -/
theorem hypercharge_threeFlavor_disc_iff {d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℤ}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hd₃ : d₃ ≠ 0)
    (hD12 : dynkinDet d₁ T₁ d₂ T₂ ≠ 0) (hD23 : dynkinDet d₂ T₂ d₃ T₃ ≠ 0)
    (hD31 : dynkinDet d₃ T₃ d₁ T₁ ≠ 0) (hpq₃ : p₃ ≠ q₃) :
    (∃ y₁ y₂ : ℤ, (y₁ ≠ 0 ∨ y₂ ≠ 0) ∧
      hyperchargeThreeFlavorQuadratic d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ y₁ y₂ = 0) ↔
      ∃ Δ : ℤ,
        Δ ^ 2 = hyperchargeThreeFlavorReducedDisc d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ := by
  set D₁₂ := dynkinDet d₁ T₁ d₂ T₂; set D₂₃ := dynkinDet d₂ T₂ d₃ T₃
  set D₃₁ := dynkinDet d₃ T₃ d₁ T₁
  set A := d₁ * D₂₃ * (d₃ * D₁₂ * (p₃ - q₃) ^ 2 + d₁ * D₂₃ * (p₁ - q₁) ^ 2)
  set B := d₁ * d₂ * D₂₃ * D₃₁ * (p₁ - q₁) * (p₂ - q₂)
  set C := d₂ * D₃₁ * (d₃ * D₁₂ * (p₃ - q₃) ^ 2 + d₂ * D₃₁ * (p₂ - q₂) ^ 2)
  set disc := hyperchargeThreeFlavorReducedDisc d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃
  have hdisc_eq : disc = B ^ 2 - A * C := by
    dsimp only [disc, A, B, C]; rw [hyperchargeThreeFlavorReducedDisc_apply]
    exact (reduced_disc_poly d₁ d₂ d₃ D₁₂ D₂₃ D₃₁ (p₁ - q₁) (p₂ - q₂) (p₃ - q₃)).symm
  have hQ_abc : ∀ u v : ℤ,
      hyperchargeThreeFlavorQuadratic d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ u v =
        A * u ^ 2 + 2 * B * u * v + C * v ^ 2 := fun u v ↦ by
    rw [hyperchargeThreeFlavorQuadratic_apply]; dsimp only [A, B, C]; ring
  constructor
  · rintro ⟨y₁, y₂, hne, hQ⟩
    have hid := hyperchargeThreeFlavorQuadratic_disc_identity
      d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ y₁ y₂
    dsimp only at hid
    change A * hyperchargeThreeFlavorQuadratic d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ y₁ y₂ =
      (A * y₁ + B * y₂) ^ 2 - disc * y₂ ^ 2 at hid
    rw [hQ, mul_zero] at hid
    by_cases hy₂ : y₂ = 0
    · subst hy₂; rw [hQ_abc] at hQ
      have hA : A = 0 := (mul_eq_zero.mp (by linarith [hQ])).resolve_right
        (pow_ne_zero 2 (hne.resolve_right (not_not.mpr rfl)))
      exact ⟨B, by rw [hdisc_eq, hA, zero_mul, sub_zero]⟩
    · obtain ⟨Δ, hΔ⟩ := int_dvd_of_sq_dvd_sq (a := y₂) (b := A * y₁ + B * y₂)
        ⟨disc, by linarith [hid]⟩
      refine ⟨Δ, mul_left_cancel₀ (pow_ne_zero 2 hy₂) ?_⟩
      calc
        y₂ ^ 2 * Δ ^ 2 = (y₂ * Δ) ^ 2 := by ring
        _ = (A * y₁ + B * y₂) ^ 2 := by rw [← hΔ]
        _ = y₂ ^ 2 * disc := by linarith [hid]
  · rintro ⟨Δ, hΔ⟩
    have hQ_root : ∀ δ : ℤ, δ ^ 2 = disc →
        hyperchargeThreeFlavorQuadratic d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ (δ - B) A = 0 :=
      fun δ hδ ↦ by rw [hQ_abc, binary_quad_root_poly, ← hdisc_eq, hδ, sub_self, mul_zero]
    by_cases hA : A ≠ 0
    · exact ⟨Δ - B, A, Or.inr hA, hQ_root Δ hΔ⟩
    · push Not at hA
      by_cases hB : B ≠ 0
      · by_cases hΔB : Δ - B ≠ 0
        · exact ⟨Δ - B, A, Or.inl hΔB, hQ_root Δ hΔ⟩
        · push Not at hΔB
          exact ⟨-Δ - B, A, Or.inl (fun h0 ↦ hB (by linarith)),
            hQ_root (-Δ) (by rw [neg_sq, hΔ])⟩
      · push Not at hB
        have hpq12 : p₁ - q₁ = 0 ∨ p₂ - q₂ = 0 := by
          dsimp only [B] at hB
          rcases mul_eq_zero.mp hB with h1 | hpq2
          · exact Or.inl ((mul_eq_zero.mp h1).resolve_left
              (mul_ne_zero (mul_ne_zero (mul_ne_zero hd₁ hd₂) hD23) hD31))
          · exact Or.inr hpq2
        rcases hpq12 with hpq1 | hpq2
        · refine absurd hA ?_; dsimp only [A]; rw [hpq1]
          have hA_simp : d₁ * D₂₃ * (d₃ * D₁₂ * (p₃ - q₃) ^ 2 + d₁ * D₂₃ * 0 ^ 2) =
              d₁ * d₃ * D₁₂ * D₂₃ * (p₃ - q₃) ^ 2 := by ring
          rw [hA_simp]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd₁ hd₃) hD12) hD23)
            (pow_ne_zero 2 (sub_ne_zero.mpr hpq₃))
        · exact ⟨1, 0, Or.inl one_ne_zero, by rw [hQ_abc, hA]; ring⟩

/-- Explicit integer hypercharge reconstruction (line 476): given `Δ : ℤ` with
`Δ² = hyperchargeThreeFlavorReducedDisc ...`, the triple
`y₁ = c₃ (Δ - B)`, `y₂ = c₃ A`, `y₃ = -((p₁ - q₁) d₁ (Δ - B) D₂₃ + (p₂ - q₂) d₂ A D₃₁)`
(where `c₃ = (p₃ - q₃) d₃ D₁₂`) satisfies `IsFlavorHyperchargeCancelled`. -/
theorem hypercharge_threeFlavor_explicit_solution {d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ Δ : ℤ}
    (hanom : IsAnomalyCancelled ![d₁, d₂, d₃] ![T₁, T₂, T₃] ![p₁, p₂, p₃] ![q₁, q₂, q₃])
    (hD23 : dynkinDet d₂ T₂ d₃ T₃ ≠ 0) (hpq₁ : p₁ + q₁ ≠ 0)
    (hΔ : Δ ^ 2 = hyperchargeThreeFlavorReducedDisc d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃) :
    let D₁₂ := dynkinDet d₁ T₁ d₂ T₂
    let D₂₃ := dynkinDet d₂ T₂ d₃ T₃
    let D₃₁ := dynkinDet d₃ T₃ d₁ T₁
    let A := d₁ * D₂₃ * (d₃ * D₁₂ * (p₃ - q₃) ^ 2 + d₁ * D₂₃ * (p₁ - q₁) ^ 2)
    let B := d₁ * d₂ * D₂₃ * D₃₁ * (p₁ - q₁) * (p₂ - q₂)
    let c₃ := (p₃ - q₃) * d₃ * D₁₂
    IsFlavorHyperchargeCancelled ![d₁, d₂, d₃]
      ![c₃ * (Δ - B), c₃ * A,
        -((p₁ - q₁) * d₁ * (Δ - B) * D₂₃ + (p₂ - q₂) * d₂ * A * D₃₁)]
      ![p₁, p₂, p₃] ![q₁, q₂, q₃] := by
  intro D₁₂ D₂₃ D₃₁ A B c₃
  set C := d₂ * D₃₁ * (d₃ * D₁₂ * (p₃ - q₃) ^ 2 + d₂ * D₃₁ * (p₂ - q₂) ^ 2)
  have hdisc_eq : hyperchargeThreeFlavorReducedDisc d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ =
      B ^ 2 - A * C := by
    dsimp only [A, B, C, D₁₂, D₂₃, D₃₁]; rw [hyperchargeThreeFlavorReducedDisc_apply]
    exact (reduced_disc_poly d₁ d₂ d₃ _ _ _ (p₁ - q₁) (p₂ - q₂) (p₃ - q₃)).symm
  have hQ_root : A * (Δ - B) ^ 2 + 2 * B * (Δ - B) * A + C * A ^ 2 = 0 := by
    rw [binary_quad_root_poly, ← hdisc_eq, hΔ, sub_self, mul_zero]
  have hdet : hyperchargeThreeFlavorDet d₁ d₂ d₃ T₁ T₂ T₃ (c₃ * (Δ - B)) (c₃ * A)
      (-((p₁ - q₁) * d₁ * (Δ - B) * D₂₃ + (p₂ - q₂) * d₂ * A * D₃₁)) = 0 := by
    rw [hyperchargeThreeFlavorDet_eq]
    have hid :
        (c₃ * (Δ - B)) ^ 2 * d₁ * dynkinDet d₂ T₂ d₃ T₃ +
        (c₃ * A) ^ 2 * d₂ * dynkinDet d₃ T₃ d₁ T₁ +
        (-((p₁ - q₁) * d₁ * (Δ - B) * D₂₃ + (p₂ - q₂) * d₂ * A * D₃₁)) ^ 2 *
          d₃ * dynkinDet d₁ T₁ d₂ T₂ =
        d₃ * D₁₂ * (A * (Δ - B) ^ 2 + 2 * B * (Δ - B) * A + C * A ^ 2) := by
      dsimp only [A, B, C, c₃, D₁₂, D₂₃, D₃₁]; ring
    rw [hid, hQ_root, mul_zero]
  have hlin_red :
      (p₁ - q₁) * d₁ * (c₃ * (Δ - B)) * dynkinDet d₂ T₂ d₃ T₃ +
      (p₂ - q₂) * d₂ * (c₃ * A) * dynkinDet d₃ T₃ d₁ T₁ +
      (p₃ - q₃) * d₃ * (-((p₁ - q₁) * d₁ * (Δ - B) * D₂₃ + (p₂ - q₂) * d₂ * A * D₃₁)) *
        dynkinDet d₁ T₁ d₂ T₂ = 0 := by dsimp only [c₃, D₁₂, D₂₃, D₃₁]; ring
  rw [isFlavorHyperchargeCancelled_three_iff]
  exact ⟨(hypercharge_threeFlavor_det_iff hanom hD23 hpq₁).mpr hdet,
    (hypercharge_threeFlavor_linear_y_iff hanom hD23 hpq₁).mpr hlin_red⟩

/-- Direct discriminant criterion for nontrivial `n_f = 3` hypercharge cancellation: when
`IsAnomalyCancelled` holds with `d₁, d₂, d₃ ≠ 0`, `D₁₂, D₂₃, D₃₁ ≠ 0`, `p₃ ≠ q₃`, and
`p₁ + q₁ ≠ 0`, there exist nontrivial integer hypercharges `(y₁, y₂, y₃) ≠ (0, 0, 0)`
satisfying `IsFlavorHyperchargeCancelled` if and only if
`hyperchargeThreeFlavorReducedDisc` is a square `Δ²` in `ℤ`. -/
theorem hypercharge_threeFlavor_cancelled_disc_iff {d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℤ}
    (hanom : IsAnomalyCancelled ![d₁, d₂, d₃] ![T₁, T₂, T₃] ![p₁, p₂, p₃] ![q₁, q₂, q₃])
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hd₃ : d₃ ≠ 0)
    (hD12 : dynkinDet d₁ T₁ d₂ T₂ ≠ 0) (hD23 : dynkinDet d₂ T₂ d₃ T₃ ≠ 0)
    (hD31 : dynkinDet d₃ T₃ d₁ T₁ ≠ 0) (hpq₃ : p₃ ≠ q₃) (hpq₁ : p₁ + q₁ ≠ 0) :
    (∃ y₁ y₂ y₃ : ℤ, (y₁ ≠ 0 ∨ y₂ ≠ 0 ∨ y₃ ≠ 0) ∧
      IsFlavorHyperchargeCancelled ![d₁, d₂, d₃] ![y₁, y₂, y₃] ![p₁, p₂, p₃] ![q₁, q₂, q₃]) ↔
      ∃ Δ : ℤ, Δ ^ 2 = hyperchargeThreeFlavorReducedDisc d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ :=
  (hypercharge_threeFlavor_nontrivial_iff hanom hD12 hD23 hd₃ hpq₃ hpq₁).trans
    (hypercharge_threeFlavor_disc_iff hd₁ hd₂ hd₃ hD12 hD23 hD31 hpq₃)

/-- Explicit nontrivial integer hypercharge construction (line 476): given `IsAnomalyCancelled`,
`d₁, d₂, d₃ ≠ 0`, `D₁₂, D₂₃, D₃₁ ≠ 0`, `p₃ ≠ q₃`, `p₁ + q₁ ≠ 0`, and
`Δ² = hyperchargeThreeFlavorReducedDisc ...`, constructs explicit `(y₁, y₂, y₃) ≠ (0, 0, 0)`
satisfying `IsFlavorHyperchargeCancelled`. -/
theorem hypercharge_threeFlavor_explicit_nontrivial_solution
    {d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ Δ : ℤ}
    (hanom : IsAnomalyCancelled ![d₁, d₂, d₃] ![T₁, T₂, T₃] ![p₁, p₂, p₃] ![q₁, q₂, q₃])
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hd₃ : d₃ ≠ 0)
    (hD12 : dynkinDet d₁ T₁ d₂ T₂ ≠ 0) (hD23 : dynkinDet d₂ T₂ d₃ T₃ ≠ 0)
    (hD31 : dynkinDet d₃ T₃ d₁ T₁ ≠ 0) (hpq₃ : p₃ ≠ q₃) (hpq₁ : p₁ + q₁ ≠ 0)
    (hΔ : Δ ^ 2 = hyperchargeThreeFlavorReducedDisc d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃) :
    ∃ y₁ y₂ y₃ : ℤ, (y₁ ≠ 0 ∨ y₂ ≠ 0 ∨ y₃ ≠ 0) ∧
      IsFlavorHyperchargeCancelled ![d₁, d₂, d₃] ![y₁, y₂, y₃] ![p₁, p₂, p₃] ![q₁, q₂, q₃] := by
  set D₁₂ := dynkinDet d₁ T₁ d₂ T₂
  set D₂₃ := dynkinDet d₂ T₂ d₃ T₃
  set D₃₁ := dynkinDet d₃ T₃ d₁ T₁
  set A := d₁ * D₂₃ * (d₃ * D₁₂ * (p₃ - q₃) ^ 2 + d₁ * D₂₃ * (p₁ - q₁) ^ 2)
  set B := d₁ * d₂ * D₂₃ * D₃₁ * (p₁ - q₁) * (p₂ - q₂)
  set c₃ := (p₃ - q₃) * d₃ * D₁₂
  have hc₃ : c₃ ≠ 0 := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hpq₃) hd₃) hD12
  by_cases hA : A ≠ 0
  · refine ⟨c₃ * (Δ - B), c₃ * A,
      -((p₁ - q₁) * d₁ * (Δ - B) * D₂₃ + (p₂ - q₂) * d₂ * A * D₃₁),
      Or.inr (Or.inl (mul_ne_zero hc₃ hA)), ?_⟩
    exact hypercharge_threeFlavor_explicit_solution hanom hD23 hpq₁ hΔ
  · push Not at hA
    by_cases hB : B ≠ 0
    · by_cases hΔB : Δ - B ≠ 0
      · refine ⟨c₃ * (Δ - B), c₃ * A,
          -((p₁ - q₁) * d₁ * (Δ - B) * D₂₃ + (p₂ - q₂) * d₂ * A * D₃₁),
          Or.inl (mul_ne_zero hc₃ hΔB), ?_⟩
        exact hypercharge_threeFlavor_explicit_solution hanom hD23 hpq₁ hΔ
      · push Not at hΔB
        have hnegΔB : -Δ - B ≠ 0 := fun h0 ↦ hB (by linarith)
        refine ⟨c₃ * (-Δ - B), c₃ * A,
          -((p₁ - q₁) * d₁ * (-Δ - B) * D₂₃ + (p₂ - q₂) * d₂ * A * D₃₁),
          Or.inl (mul_ne_zero hc₃ hnegΔB), ?_⟩
        exact hypercharge_threeFlavor_explicit_solution hanom hD23 hpq₁ (by rw [neg_sq, hΔ])
    · push Not at hB
      have hpq12 : p₁ - q₁ = 0 ∨ p₂ - q₂ = 0 := by
        dsimp only [B] at hB
        rcases mul_eq_zero.mp hB with h1 | hpq2
        · exact Or.inl ((mul_eq_zero.mp h1).resolve_left
            (mul_ne_zero (mul_ne_zero (mul_ne_zero hd₁ hd₂) hD23) hD31))
        · exact Or.inr hpq2
      rcases hpq12 with hpq1 | hpq2
      · refine absurd hA ?_; dsimp only [A]; rw [hpq1]
        have hA_simp : d₁ * D₂₃ * (d₃ * D₁₂ * (p₃ - q₃) ^ 2 + d₁ * D₂₃ * 0 ^ 2) =
            d₁ * d₃ * D₁₂ * D₂₃ * (p₃ - q₃) ^ 2 := by ring
        rw [hA_simp]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd₁ hd₃) hD12) hD23)
          (pow_ne_zero 2 (sub_ne_zero.mpr hpq₃))
      · refine ⟨c₃, 0, -(p₁ - q₁) * d₁ * D₂₃, Or.inl hc₃, ?_⟩
        have hdet : hyperchargeThreeFlavorDet d₁ d₂ d₃ T₁ T₂ T₃
            c₃ 0 (-(p₁ - q₁) * d₁ * D₂₃) = 0 := by
          rw [hyperchargeThreeFlavorDet_eq]
          have hid : c₃ ^ 2 * d₁ * dynkinDet d₂ T₂ d₃ T₃ +
              (0 : ℤ) ^ 2 * d₂ * dynkinDet d₃ T₃ d₁ T₁ +
              (-(p₁ - q₁) * d₁ * D₂₃) ^ 2 * d₃ * dynkinDet d₁ T₁ d₂ T₂ =
              d₃ * D₁₂ * A := by
            dsimp only [A, c₃, D₁₂, D₂₃]; ring
          rw [hid, hA, mul_zero]
        have hlin_red : (p₁ - q₁) * d₁ * c₃ * dynkinDet d₂ T₂ d₃ T₃ +
            (p₂ - q₂) * d₂ * 0 * dynkinDet d₃ T₃ d₁ T₁ +
            (p₃ - q₃) * d₃ * (-(p₁ - q₁) * d₁ * D₂₃) * dynkinDet d₁ T₁ d₂ T₂ = 0 := by
          dsimp only [c₃, D₁₂, D₂₃]; ring
        rw [isFlavorHyperchargeCancelled_three_iff]
        exact ⟨(hypercharge_threeFlavor_det_iff hanom hD23 hpq₁).mpr hdet,
          (hypercharge_threeFlavor_linear_y_iff hanom hD23 hpq₁).mpr hlin_red⟩

/-- Standing-hypothesis non-vacuity witness for `hypercharge_threeFlavor_cancelled_disc_iff` and
`hypercharge_threeFlavor_explicit_nontrivial_solution` on `d = ![4, 6, 1]`, `T = ![1, 2, 0]`,
`p = ![2, -1, 1]`, `q = ![0, 0, -3]`, and `y = ![1, 0, 2]` (with reduced discriminant
`96² = 9216`). -/
theorem hypercharge_threeFlavor_witness :
    let d : Fin 3 → ℤ := ![4, 6, 1]
    let T : Fin 3 → ℤ := ![1, 2, 0]
    let p : Fin 3 → ℤ := ![2, -1, 1]
    let q : Fin 3 → ℤ := ![0, 0, -3]
    let y : Fin 3 → ℤ := ![1, 0, 2]
    IsAnomalyCancelled d T p q ∧
      (d 0 ≠ 0 ∧ d 1 ≠ 0 ∧ d 2 ≠ 0) ∧
      (dynkinDet (d 0) (T 0) (d 1) (T 1) ≠ 0 ∧
       dynkinDet (d 1) (T 1) (d 2) (T 2) ≠ 0 ∧
       dynkinDet (d 2) (T 2) (d 0) (T 0) ≠ 0) ∧
      (p 2 ≠ q 2 ∧ p 0 + q 0 ≠ 0) ∧
      d 0 * dynkinDet (d 1) (T 1) (d 2) (T 2) ^ 3 +
        d 1 * dynkinDet (d 2) (T 2) (d 0) (T 0) ^ 3 +
        d 2 * dynkinDet (d 0) (T 0) (d 1) (T 1) ^ 3 ≠ 0 ∧
      (y 0 ≠ 0 ∨ y 1 ≠ 0 ∨ y 2 ≠ 0) ∧
      IsFlavorHyperchargeCancelled d y p q ∧
      (96 : ℤ) ^ 2 = hyperchargeThreeFlavorReducedDisc
        (d 0) (d 1) (d 2) (T 0) (T 1) (T 2) (p 0) (p 1) (p 2) (q 0) (q 1) (q 2) := by
  intro d T p q y
  have hanom : IsAnomalyCancelled d T p q := by
    rw [isAnomalyCancelled_three_iff]
    decide
  have hyc : IsFlavorHyperchargeCancelled d y p q := by
    rw [isFlavorHyperchargeCancelled_three_iff]
    decide
  refine ⟨hanom, ⟨by decide, by decide, by decide⟩, ?_, ⟨by decide, by decide⟩, ?_,
    Or.inl (by decide), hyc, ?_⟩
  · simp only [d, T, dynkinDet_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    decide
  · simp only [d, T, dynkinDet_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    decide
  · rw [hyperchargeThreeFlavorReducedDisc_apply]
    simp only [d, T, p, q, dynkinDet_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    decide

end ThreeFlavorHypercharge

end Papers.arxiv_2205_03428
