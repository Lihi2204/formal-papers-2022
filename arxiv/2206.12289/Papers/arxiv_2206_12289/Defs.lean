module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Zagour, "Mathematical modeling of
   multilane vehicular traffic by discrete kinetic theory approach", arXiv:2206.12289 (v1),
   https://arxiv.org/abs/2206.12289, DOI: https://doi.org/10.1142/S0218202523500252. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Discrete Kinetic Multilane Traffic Definitions and Macroscopic Quantities

This module formalizes the foundational mathematical objects, discrete state spaces, macroscopic
traffic observables, perceived density operator, and kinetic interaction operators for the
multilane vehicular traffic model of Mohamed Zagour (`arXiv:2206.12289v1`, Sections 2–3).

## Main declarations

- `IsValidVelocityGrid`: monotonicity and endpoint normalization `0 = v_0 < v_1 < ... < v_{n-1} = 1`
  for the discrete velocity grid, witnessed by `uniformVelocityGrid` and
  `isValidVelocityGrid_uniform`.
- `StateSpace`: the finite-dimensional Banach space `PiLp 1 (fun _ : Fin L × Fin n ↦ ℝ)` endowed
  with the `ℓ¹` norm `‖f‖ = ∑ ℓ, ∑ i, |f (ℓ, i)|`.
- `IsNonneg`: entrywise non-negativity predicate on `StateSpace L n`.
- `laneDensity`, `laneFlux`, `laneAvgVelocity`, `laneVelocityVariance`, `globalDensity`,
  `globalFlux`, `globalAvgVelocity`, `globalVelocityVariance`: per-lane and global macroscopic
  observables.
- `admissibleLanes`: adjacent-lane transition neighborhood `I_r`.
- `heaviside`, `perceivedDensity`: perceived lane density `ρ*_ℓ` incorporating spatial density
  gradients, together with its bounds `0 ≤ ρ*_ℓ ≤ 1 / L` and asymptotic limits as `∂_x ρ_ℓ → ±∞`.
- `encounterRate`, `externalIntensity`, `inhomogGain`, `inhomogLoss`, `inhomogExternalAction`,
  `inhomogCollision`: model rate functions and spatially inhomogeneous kinetic operators.

## Source correspondence

- `sn-article.tex`, Section 2.1 (Eq. (1) and macroscopic quantities, lines 158–179)
- `sn-article.tex`, Section 2.2 (Eqs. (2)–(4), lines 189–218)
- `sn-article.tex`, Section 3.1 (Eq. (5) and asymptotic limits, lines 225–231)
- `sn-article.tex`, Sections 3.2 and 3.4 (Eq. `\label{mu}`, lines 234–237 and 577)
-/

@[expose] public section

namespace Papers.arxiv_2206_12289

open Filter Topology MeasureTheory intervalIntegral

/-- Discrete velocity grid `0 = v_0 < v_1 < ... < v_{n-1} = 1` with at least two velocity
classes (`sn-article.tex`, Eq. (1)). -/
structure IsValidVelocityGrid {n : ℕ} (v : Fin n → ℝ) : Prop where
  /-- At least two distinct velocity classes exist (`v_0 = 0 < 1 = v_{n-1}`). -/
  two_le : 2 ≤ n
  /-- The slowest velocity class corresponds to stopped vehicles (`v_0 = 0`). -/
  zero_eq : v ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two two_le⟩ = 0
  /-- The fastest velocity class corresponds to normalized maximum speed (`v_{n-1} = 1`). -/
  last_eq : v ⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two two_le) Nat.zero_lt_one⟩ = 1
  /-- The velocity grid is strictly increasing. -/
  strictMono : StrictMono v

lemma IsValidVelocityGrid.nonneg {n : ℕ} {v : Fin n → ℝ} (hv : IsValidVelocityGrid v)
    (i : Fin n) : 0 ≤ v i := by
  have h2 := hv.two_le
  have h0 : (⟨0, by omega⟩ : Fin n) ≤ i := Fin.le_iff_val_le_val.mpr (Nat.zero_le i.val)
  rw [← hv.zero_eq]
  exact hv.strictMono.monotone h0

lemma IsValidVelocityGrid.le_one {n : ℕ} {v : Fin n → ℝ} (hv : IsValidVelocityGrid v)
    (i : Fin n) : v i ≤ 1 := by
  have h2 := hv.two_le
  have hlast : i ≤ ⟨n - 1, by omega⟩ := Nat.le_pred_of_lt i.isLt
  rw [← hv.last_eq]
  exact hv.strictMono.monotone hlast

/-- Uniform discrete velocity grid `v_i = i / (n - 1)` on `[0, 1]`. -/
noncomputable def uniformVelocityGrid (n : ℕ) (i : Fin n) : ℝ :=
  (i : ℝ) / ((n - 1 : ℕ) : ℝ)

@[simp]
lemma uniformVelocityGrid_apply (n : ℕ) (i : Fin n) :
    uniformVelocityGrid n i = (i : ℝ) / ((n - 1 : ℕ) : ℝ) :=
  rfl

/-- Every uniform velocity grid with `n ≥ 2` classes satisfies `IsValidVelocityGrid`. -/
theorem isValidVelocityGrid_uniform {n : ℕ} (hn : 2 ≤ n) :
    IsValidVelocityGrid (uniformVelocityGrid n) where
  two_le := hn
  zero_eq := by
    simp only [uniformVelocityGrid_apply, CharP.cast_eq_zero, zero_div]
  last_eq := by
    have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [uniformVelocityGrid_apply, div_self hpos.ne']
  strictMono := by
    intro i j hij
    have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    exact div_lt_div_of_pos_right hlt hpos

/-- The six-class uniform velocity grid satisfies `IsValidVelocityGrid`. -/
theorem isValidVelocityGrid_six : IsValidVelocityGrid (uniformVelocityGrid 6) :=
  isValidVelocityGrid_uniform (by omega)

/-- Canonical `ℓ¹` Banach space `𝕄_{Ln}` of discrete multilane vehicle distributions
`f : Fin L × Fin n → ℝ` with norm `‖f‖ = ∑ p, |f p|` (`sn-article.tex`, Section 4.1). -/
abbrev StateSpace (L n : ℕ) := PiLp 1 (fun _ : Fin L × Fin n ↦ ℝ)

/-- Entrywise non-negativity of a discrete kinetic distribution `f ∈ StateSpace L n`. -/
def IsNonneg {L n : ℕ} (f : StateSpace L n) : Prop :=
  ∀ ℓ : Fin L, ∀ i : Fin n, 0 ≤ f (ℓ, i)

@[simp]
lemma isNonneg_iff {L n : ℕ} (f : StateSpace L n) :
    IsNonneg f ↔ ∀ ℓ : Fin L, ∀ i : Fin n, 0 ≤ f (ℓ, i) :=
  Iff.rfl

lemma isNonneg_zero (L n : ℕ) : IsNonneg (0 : StateSpace L n) := by
  intro _ _; simp

lemma stateSpace_norm_eq_sum {L n : ℕ} (f : StateSpace L n) :
    ‖f‖ = ∑ ℓ : Fin L, ∑ i : Fin n, |f (ℓ, i)| := by
  rw [PiLp.norm_eq_of_L1]
  simp [Fintype.sum_prod_type]

lemma stateSpace_abs_entry_le_norm {L n : ℕ} (f : StateSpace L n) (ℓ : Fin L) (i : Fin n) :
    |f (ℓ, i)| ≤ ‖f‖ := by
  rw [stateSpace_norm_eq_sum]
  have h1 : |f (ℓ, i)| ≤ ∑ j : Fin n, |f (ℓ, j)| :=
    Finset.single_le_sum (f := fun j ↦ |f (ℓ, j)|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have h2 : ∑ j : Fin n, |f (ℓ, j)| ≤ ∑ r : Fin L, ∑ j : Fin n, |f (r, j)| :=
    Finset.single_le_sum (f := fun r ↦ ∑ j : Fin n, |f (r, j)|)
      (fun r _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ ℓ)
  exact h1.trans h2

/-- Macroscopic vehicle density `ρ_ℓ(f) = ∑_{i=1}^n f_i^ℓ` in lane `ℓ`
(`sn-article.tex`, Section 2.1). -/
def laneDensity {L n : ℕ} (f : StateSpace L n) (ℓ : Fin L) : ℝ :=
  ∑ i : Fin n, f (ℓ, i)

lemma laneDensity_def {L n : ℕ} (f : StateSpace L n) (ℓ : Fin L) :
    laneDensity f ℓ = ∑ i : Fin n, f (ℓ, i) :=
  rfl

lemma laneDensity_nonneg {L n : ℕ} {f : StateSpace L n} (hf : IsNonneg f) (ℓ : Fin L) :
    0 ≤ laneDensity f ℓ :=
  Finset.sum_nonneg fun i _ ↦ hf ℓ i

lemma abs_laneDensity_le_norm {L n : ℕ} (f : StateSpace L n) (ℓ : Fin L) :
    |laneDensity f ℓ| ≤ ‖f‖ := by
  rw [laneDensity_def, stateSpace_norm_eq_sum]
  calc |∑ i : Fin n, f (ℓ, i)|
      ≤ ∑ i : Fin n, |f (ℓ, i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin L, ∑ i : Fin n, |f (r, i)| :=
        Finset.single_le_sum (f := fun r ↦ ∑ i : Fin n, |f (r, i)|)
          (fun r _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _) (Finset.mem_univ ℓ)

lemma abs_laneDensity_sub_le_norm {L n : ℕ} (f g : StateSpace L n) (ℓ : Fin L) :
    |laneDensity f ℓ - laneDensity g ℓ| ≤ ‖f - g‖ := by
  have hsub : laneDensity f ℓ - laneDensity g ℓ = laneDensity (f - g) ℓ := by
    simp [laneDensity_def, Finset.sum_sub_distrib]
  rw [hsub]
  exact abs_laneDensity_le_norm (f - g) ℓ

/-- Macroscopic traffic flux `q^ℓ(f) = ∑_{i=1}^n v_i f_i^ℓ` in lane `ℓ`
(`sn-article.tex`, Section 2.1). -/
def laneFlux {L n : ℕ} (v : Fin n → ℝ) (f : StateSpace L n) (ℓ : Fin L) : ℝ :=
  ∑ i : Fin n, v i * f (ℓ, i)

lemma laneFlux_def {L n : ℕ} (v : Fin n → ℝ) (f : StateSpace L n) (ℓ : Fin L) :
    laneFlux v f ℓ = ∑ i : Fin n, v i * f (ℓ, i) :=
  rfl

lemma laneFlux_nonneg {L n : ℕ} {v : Fin n → ℝ} (hv : IsValidVelocityGrid v)
    {f : StateSpace L n} (hf : IsNonneg f) (ℓ : Fin L) :
    0 ≤ laneFlux v f ℓ :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv.nonneg i) (hf ℓ i)

lemma laneFlux_le_laneDensity {L n : ℕ} {v : Fin n → ℝ} (hv : IsValidVelocityGrid v)
    {f : StateSpace L n} (hf : IsNonneg f) (ℓ : Fin L) :
    laneFlux v f ℓ ≤ laneDensity f ℓ := by
  rw [laneFlux_def, laneDensity_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc v i * f (ℓ, i) ≤ 1 * f (ℓ, i) :=
        mul_le_mul_of_nonneg_right (hv.le_one i) (hf ℓ i)
    _ = f (ℓ, i) := one_mul _

/-- Macroscopic average velocity `U^ℓ(f) = q^ℓ(f) / ρ_ℓ(f)` in lane `ℓ`
(`sn-article.tex`, Section 2.1). Requires `0 < laneDensity f ℓ` to avoid division by zero. -/
noncomputable def laneAvgVelocity {L n : ℕ} (v : Fin n → ℝ) (f : StateSpace L n) (ℓ : Fin L) : ℝ :=
  laneFlux v f ℓ / laneDensity f ℓ

lemma laneAvgVelocity_bounds {L n : ℕ} {v : Fin n → ℝ} (hv : IsValidVelocityGrid v)
    {f : StateSpace L n} (hf : IsNonneg f) {ℓ : Fin L} (hρ : 0 < laneDensity f ℓ) :
    0 ≤ laneAvgVelocity v f ℓ ∧ laneAvgVelocity v f ℓ ≤ 1 := by
  unfold laneAvgVelocity
  exact ⟨div_nonneg (laneFlux_nonneg hv hf ℓ) hρ.le,
    (div_le_one hρ).mpr (laneFlux_le_laneDensity hv hf ℓ)⟩

/-- Macroscopic velocity variance `Θ^ℓ(f) = (1 / ρ_ℓ(f)) ∑_{i=1}^n (v_i - U^ℓ(f))² f_i^ℓ`
in lane `ℓ` (`sn-article.tex`, Section 2.1). -/
noncomputable def laneVelocityVariance {L n : ℕ} (v : Fin n → ℝ) (f : StateSpace L n)
    (ℓ : Fin L) : ℝ :=
  (∑ i : Fin n, (v i - laneAvgVelocity v f ℓ) ^ 2 * f (ℓ, i)) / laneDensity f ℓ

lemma laneVelocityVariance_nonneg {L n : ℕ} (v : Fin n → ℝ)
    {f : StateSpace L n} (hf : IsNonneg f) (ℓ : Fin L) :
    0 ≤ laneVelocityVariance v f ℓ := by
  unfold laneVelocityVariance
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (laneDensity_nonneg hf ℓ)
  exact mul_nonneg (sq_nonneg _) (hf ℓ i)

/-- Global vehicle density `ρ(f) = ∑_{ℓ=1}^L ρ_ℓ(f)` across all lanes
(`sn-article.tex`, Section 2.1). -/
def globalDensity {L n : ℕ} (f : StateSpace L n) : ℝ :=
  ∑ ℓ : Fin L, laneDensity f ℓ

lemma globalDensity_def {L n : ℕ} (f : StateSpace L n) :
    globalDensity f = ∑ ℓ : Fin L, laneDensity f ℓ :=
  rfl

lemma globalDensity_eq_norm_of_nonneg {L n : ℕ} {f : StateSpace L n} (hf : IsNonneg f) :
    globalDensity f = ‖f‖ := by
  rw [globalDensity_def, stateSpace_norm_eq_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [laneDensity_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (abs_of_nonneg (hf ℓ i)).symm

/-- Global traffic flux `q(f) = ∑_{ℓ=1}^L q^ℓ(f)` across all lanes
(`sn-article.tex`, Section 2.1). -/
def globalFlux {L n : ℕ} (v : Fin n → ℝ) (f : StateSpace L n) : ℝ :=
  ∑ ℓ : Fin L, laneFlux v f ℓ

/-- Global average velocity `U(f) = (1 / L) ∑_{ℓ=1}^L U^ℓ(f)` across all lanes
(`sn-article.tex`, Section 2.1). -/
noncomputable def globalAvgVelocity {L n : ℕ} (v : Fin n → ℝ) (f : StateSpace L n) : ℝ :=
  (∑ ℓ : Fin L, laneAvgVelocity v f ℓ) / (L : ℝ)

/-- Global velocity variance `Θ(f) = ∑_{ℓ=1}^L Θ^ℓ(f)` across all lanes
(`sn-article.tex`, Section 2.1). -/
noncomputable def globalVelocityVariance {L n : ℕ} (v : Fin n → ℝ) (f : StateSpace L n) : ℝ :=
  ∑ ℓ : Fin L, laneVelocityVariance v f ℓ

/-- Set of admissible lane transitions `I_r` from lane `r`: adjacent lanes `|ℓ - r| ≤ 1`
(`sn-article.tex`, Eq. (4)). -/
def admissibleLanes (L : ℕ) (r : Fin L) : Finset (Fin L) :=
  Finset.univ.filter fun ℓ : Fin L ↦ Int.natAbs ((ℓ : ℤ) - (r : ℤ)) ≤ 1

lemma mem_admissibleLanes_iff {L : ℕ} (r ℓ : Fin L) :
    ℓ ∈ admissibleLanes L r ↔ Int.natAbs ((ℓ : ℤ) - (r : ℤ)) ≤ 1 := by
  simp [admissibleLanes]

lemma mem_admissibleLanes_self {L : ℕ} (r : Fin L) : r ∈ admissibleLanes L r := by
  simp [admissibleLanes]

/-- Heaviside step function `H(y) = 1` for `y ≥ 0` and `0` for `y < 0`
(`sn-article.tex`, Section 3.1). -/
noncomputable def heaviside (y : ℝ) : ℝ :=
  if 0 ≤ y then 1 else 0

@[simp]
lemma heaviside_of_nonneg {y : ℝ} (hy : 0 ≤ y) : heaviside y = 1 := by
  simp [heaviside, hy]

@[simp]
lemma heaviside_of_neg {y : ℝ} (hy : y < 0) : heaviside y = 0 := by
  simp [heaviside, not_le.mpr hy]

/-- Perceived lane density `ρ*_ℓ` incorporating the spatial density gradient `∂_x ρ_ℓ`
(`sn-article.tex`, Eq. (5)). -/
noncomputable def perceivedDensity (L : ℕ) (ρ_l grad_ρ : ℝ) : ℝ :=
  ρ_l + (grad_ρ / Real.sqrt (1 + grad_ρ ^ 2)) *
    (((1 / (L : ℝ) - ρ_l) * heaviside grad_ρ) + ρ_l * heaviside (-grad_ρ))

lemma perceivedDensity_zero_grad (L : ℕ) (ρ_l : ℝ) :
    perceivedDensity L ρ_l 0 = ρ_l := by
  simp [perceivedDensity]

lemma perceivedDensity_mem_Icc (L : ℕ) {ρ_l : ℝ}
    (hρ0 : 0 ≤ ρ_l) (hρL : ρ_l ≤ 1 / (L : ℝ)) (grad_ρ : ℝ) :
    0 ≤ perceivedDensity L ρ_l grad_ρ ∧ perceivedDensity L ρ_l grad_ρ ≤ 1 / (L : ℝ) := by
  have hsqrt_pos : 0 < Real.sqrt (1 + grad_ρ ^ 2) := by
    positivity
  have habs_le : |grad_ρ| ≤ Real.sqrt (1 + grad_ρ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hquot_bounds : -1 ≤ grad_ρ / Real.sqrt (1 + grad_ρ ^ 2) ∧
      grad_ρ / Real.sqrt (1 + grad_ρ ^ 2) ≤ 1 := by
    rw [← abs_le, abs_div, abs_of_pos hsqrt_pos]
    exact (div_le_one hsqrt_pos).mpr habs_le
  by_cases hg : 0 ≤ grad_ρ
  · have hq0 : 0 ≤ grad_ρ / Real.sqrt (1 + grad_ρ ^ 2) := div_nonneg hg hsqrt_pos.le
    rcases eq_or_lt_of_le hg with rfl | hg_pos
    · rw [perceivedDensity_zero_grad]
      exact ⟨hρ0, hρL⟩
    · have hneg : -grad_ρ < 0 := neg_lt_zero.mpr hg_pos
      unfold perceivedDensity
      rw [heaviside_of_nonneg hg, heaviside_of_neg hneg]
      simp only [mul_one, mul_zero, add_zero]
      have hdiff : 0 ≤ 1 / (L : ℝ) - ρ_l := sub_nonneg.mpr hρL
      exact ⟨by nlinarith, by nlinarith⟩
  · push Not at hg
    have hq0 : grad_ρ / Real.sqrt (1 + grad_ρ ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hg.le hsqrt_pos.le
    have hneg : 0 ≤ -grad_ρ := neg_nonneg.mpr hg.le
    unfold perceivedDensity
    rw [heaviside_of_neg hg, heaviside_of_nonneg hneg]
    simp only [mul_zero, mul_one, zero_add]
    exact ⟨by nlinarith, by nlinarith⟩

lemma perceivedDensity_tendsto_top (L : ℕ) (ρ_l : ℝ) :
    Tendsto (fun grad_ρ ↦ perceivedDensity L ρ_l grad_ρ) atTop (𝓝 (1 / (L : ℝ))) := by
  have h1 : Tendsto (fun g : ℝ ↦ g / Real.sqrt (1 + g ^ 2)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun g : ℝ ↦ Real.sqrt (1 / g ^ 2 + 1)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun g : ℝ ↦ 1 / g ^ 2 + 1) atTop (𝓝 (0 + 1)) :=
        Tendsto.add (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num)))
          tendsto_const_nhds
      simpa using h0.sqrt
    have hev : ∀ᶠ g : ℝ in atTop,
        g / Real.sqrt (1 + g ^ 2) = (Real.sqrt (1 / g ^ 2 + 1))⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with g hg
      have hsq : 1 + g ^ 2 = g ^ 2 * (1 / g ^ 2 + 1) := by
        field_simp [hg.ne']
      rw [hsq, Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq hg.le]
      field_simp [hg.ne']
    rw [tendsto_congr' hev]
    simpa using hinv.inv₀ one_ne_zero
  have hev2 : ∀ᶠ g : ℝ in atTop,
      perceivedDensity L ρ_l g = ρ_l + (g / Real.sqrt (1 + g ^ 2)) * (1 / (L : ℝ) - ρ_l) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with g hg
    unfold perceivedDensity
    rw [heaviside_of_nonneg hg.le, heaviside_of_neg (neg_lt_zero.mpr hg)]
    ring
  rw [tendsto_congr' hev2]
  have hlim : Tendsto (fun g : ℝ ↦ ρ_l + (g / Real.sqrt (1 + g ^ 2)) * (1 / (L : ℝ) - ρ_l))
      atTop (𝓝 (ρ_l + 1 * (1 / (L : ℝ) - ρ_l))) :=
    tendsto_const_nhds.add (h1.mul tendsto_const_nhds)
  convert hlim using 2
  ring

lemma perceivedDensity_tendsto_bot (L : ℕ) (ρ_l : ℝ) :
    Tendsto (fun grad_ρ ↦ perceivedDensity L ρ_l grad_ρ) atBot (𝓝 0) := by
  have h1 : Tendsto (fun g : ℝ ↦ g / Real.sqrt (1 + g ^ 2)) atBot (𝓝 (-1)) := by
    have hinv : Tendsto (fun g : ℝ ↦ Real.sqrt (1 / g ^ 2 + 1)) atBot (𝓝 1) := by
      have hsq_atBot : Tendsto (fun g : ℝ ↦ g ^ 2) atBot atTop := by
        simpa [Function.comp_def, sq_abs] using
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_abs_atBot_atTop (G := ℝ))
      have h0 : Tendsto (fun g : ℝ ↦ 1 / g ^ 2 + 1) atBot (𝓝 (0 + 1)) :=
        Tendsto.add (tendsto_const_nhds.div_atTop hsq_atBot) tendsto_const_nhds
      simpa using h0.sqrt
    have hev : ∀ᶠ g : ℝ in atBot,
        g / Real.sqrt (1 + g ^ 2) = -(Real.sqrt (1 / g ^ 2 + 1))⁻¹ := by
      filter_upwards [eventually_lt_atBot (0 : ℝ)] with g hg
      have hneg : 0 ≤ -g := neg_nonneg.mpr hg.le
      have hsq : 1 + g ^ 2 = (-g) ^ 2 * (1 / g ^ 2 + 1) := by
        field_simp [hg.ne]
      rw [hsq, Real.sqrt_mul (sq_nonneg (-g)), Real.sqrt_sq hneg]
      field_simp [hg.ne]
    rw [tendsto_congr' hev]
    simpa using (hinv.inv₀ one_ne_zero).neg
  have hev2 : ∀ᶠ g : ℝ in atBot,
      perceivedDensity L ρ_l g = ρ_l + (g / Real.sqrt (1 + g ^ 2)) * ρ_l := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with g hg
    unfold perceivedDensity
    rw [heaviside_of_neg hg, heaviside_of_nonneg (neg_nonneg.mpr hg.le)]
    ring
  rw [tendsto_congr' hev2]
  have hlim : Tendsto (fun g : ℝ ↦ ρ_l + (g / Real.sqrt (1 + g ^ 2)) * ρ_l)
      atBot (𝓝 (ρ_l + (-1) * ρ_l)) :=
    tendsto_const_nhds.add (h1.mul tendsto_const_nhds)
  convert hlim using 2
  ring

/-- Linear encounter rate `η^ℓ[ρ*_ℓ] = η^0 (1 + γ_η^ℓ L ρ*_ℓ)` (`sn-article.tex`, Section 3.2). -/
def encounterRate (η₀ γ L ρStar : ℝ) : ℝ :=
  η₀ * (1 + γ * L * ρStar)

lemma encounterRate_bounds {η₀ γ ρStar : ℝ} {L : ℕ}
    (hη : 0 < η₀) (hγ : 0 ≤ γ) (hL : 0 < L)
    (hρ0 : 0 ≤ ρStar) (hρL : ρStar ≤ 1 / (L : ℝ)) :
    0 < encounterRate η₀ γ (L : ℝ) ρStar ∧
      encounterRate η₀ γ (L : ℝ) ρStar ≤ η₀ * (1 + γ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hprod0 : 0 ≤ γ * (L : ℝ) * ρStar := by positivity
  have hprod1 : γ * (L : ℝ) * ρStar ≤ γ := by
    calc γ * (L : ℝ) * ρStar ≤ γ * (L : ℝ) * (1 / (L : ℝ)) :=
          mul_le_mul_of_nonneg_left hρL (by positivity)
      _ = γ := by field_simp [hLpos.ne']
  unfold encounterRate
  exact ⟨mul_pos hη (by linarith), mul_le_mul_of_nonneg_left (by linarith) hη.le⟩

/-- Intensity `μ^ℓ[ρ*_ℓ] = η^0 (1 + γ_μ^ℓ L ρ*_ℓ)` of the external control action
(`sn-article.tex`, Eq. `\label{mu}`). -/
def externalIntensity (η₀ γ_μ L ρStar : ℝ) : ℝ :=
  η₀ * (1 + γ_μ * L * ρStar)

/-- Spatially inhomogeneous gain operator `𝒢_i^ℓ[f, f](t, x)` integrated over the visibility
zone `Ω_v = [x, x + ξ_v]` (`sn-article.tex`, Eq. (3)). -/
noncomputable def inhomogGain {L n : ℕ}
    (η : Fin L → ℝ → ℝ)
    (table : Fin L → Fin n → Fin n → Fin L → Fin n → (Fin L → ℝ) → ℝ)
    (ω : Fin L → ℝ → ℝ → ℝ)
    (ξ : ℝ → ℝ)
    (ρStar : ℝ → ℝ → Fin L → ℝ)
    (f : ℝ → ℝ → StateSpace L n)
    (t x : ℝ) (ℓ : Fin L) (i : Fin n) : ℝ :=
  ∑ r : Fin L, ∑ h : Fin n, ∑ p : Fin n,
    ∫ xStar in x..(x + ξ x),
      η r (ρStar t xStar r) * table r h p ℓ i (ρStar t xStar) *
        f t x (r, h) * f t xStar (r, p) * ω r x xStar

lemma inhomogGain_def {L n : ℕ}
    (η : Fin L → ℝ → ℝ)
    (table : Fin L → Fin n → Fin n → Fin L → Fin n → (Fin L → ℝ) → ℝ)
    (ω : Fin L → ℝ → ℝ → ℝ)
    (ξ : ℝ → ℝ)
    (ρStar : ℝ → ℝ → Fin L → ℝ)
    (f : ℝ → ℝ → StateSpace L n)
    (t x : ℝ) (ℓ : Fin L) (i : Fin n) :
    inhomogGain η table ω ξ ρStar f t x ℓ i =
      ∑ r : Fin L, ∑ h : Fin n, ∑ p : Fin n,
        ∫ xStar in x..(x + ξ x),
          η r (ρStar t xStar r) * table r h p ℓ i (ρStar t xStar) *
            f t x (r, h) * f t xStar (r, p) * ω r x xStar :=
  rfl

/-- Spatially inhomogeneous loss rate `ℒ^ℓ[f](t, x)` integrated over `Ω_v = [x, x + ξ_v]`
(`sn-article.tex`, Eq. (3)). -/
noncomputable def inhomogLoss {L n : ℕ}
    (η : Fin L → ℝ → ℝ)
    (ω : Fin L → ℝ → ℝ → ℝ)
    (ξ : ℝ → ℝ)
    (ρStar : ℝ → ℝ → Fin L → ℝ)
    (f : ℝ → ℝ → StateSpace L n)
    (t x : ℝ) (ℓ : Fin L) : ℝ :=
  ∫ xStar in x..(x + ξ x),
    η ℓ (ρStar t xStar ℓ) * laneDensity (f t xStar) ℓ * ω ℓ x xStar

lemma inhomogLoss_def {L n : ℕ}
    (η : Fin L → ℝ → ℝ)
    (ω : Fin L → ℝ → ℝ → ℝ)
    (ξ : ℝ → ℝ)
    (ρStar : ℝ → ℝ → Fin L → ℝ)
    (f : ℝ → ℝ → StateSpace L n)
    (t x : ℝ) (ℓ : Fin L) :
    inhomogLoss η ω ξ ρStar f t x ℓ =
      ∫ xStar in x..(x + ξ x),
        η ℓ (ρStar t xStar ℓ) * laneDensity (f t xStar) ℓ * ω ℓ x xStar :=
  rfl

/-- External action relaxation term `𝒯_i^ℓ[f](t, x) = μ^ℓ[ρ*_ℓ](f_e^ℓ(x) - f_i^ℓ(t, x))`
(`sn-article.tex`, Eq. (3)). -/
def inhomogExternalAction {L n : ℕ}
    (μ : Fin L → ℝ → ℝ)
    (f_e : ℝ → StateSpace L n)
    (ρStar : ℝ → ℝ → Fin L → ℝ)
    (f : ℝ → ℝ → StateSpace L n)
    (t x : ℝ) (ℓ : Fin L) (i : Fin n) : ℝ :=
  μ ℓ (ρStar t x ℓ) * (f_e x (ℓ, i) - f t x (ℓ, i))

lemma inhomogExternalAction_def {L n : ℕ}
    (μ : Fin L → ℝ → ℝ)
    (f_e : ℝ → StateSpace L n)
    (ρStar : ℝ → ℝ → Fin L → ℝ)
    (f : ℝ → ℝ → StateSpace L n)
    (t x : ℝ) (ℓ : Fin L) (i : Fin n) :
    inhomogExternalAction μ f_e ρStar f t x ℓ i =
      μ ℓ (ρStar t x ℓ) * (f_e x (ℓ, i) - f t x (ℓ, i)) :=
  rfl

/-- Full right-hand side `𝒢_i^ℓ - f_i^ℓ ℒ^ℓ + 𝒯_i^ℓ` of the inhomogeneous discrete kinetic
equation (`sn-article.tex`, Eq. `\label{Struct}`). -/
noncomputable def inhomogCollision {L n : ℕ}
    (η : Fin L → ℝ → ℝ)
    (table : Fin L → Fin n → Fin n → Fin L → Fin n → (Fin L → ℝ) → ℝ)
    (ω : Fin L → ℝ → ℝ → ℝ)
    (ξ : ℝ → ℝ)
    (μ : Fin L → ℝ → ℝ)
    (f_e : ℝ → StateSpace L n)
    (ρStar : ℝ → ℝ → Fin L → ℝ)
    (f : ℝ → ℝ → StateSpace L n)
    (t x : ℝ) (ℓ : Fin L) (i : Fin n) : ℝ :=
  inhomogGain η table ω ξ ρStar f t x ℓ i -
    f t x (ℓ, i) * inhomogLoss η ω ξ ρStar f t x ℓ +
    inhomogExternalAction μ f_e ρStar f t x ℓ i

lemma inhomogCollision_def {L n : ℕ}
    (η : Fin L → ℝ → ℝ)
    (table : Fin L → Fin n → Fin n → Fin L → Fin n → (Fin L → ℝ) → ℝ)
    (ω : Fin L → ℝ → ℝ → ℝ)
    (ξ : ℝ → ℝ)
    (μ : Fin L → ℝ → ℝ)
    (f_e : ℝ → StateSpace L n)
    (ρStar : ℝ → ℝ → Fin L → ℝ)
    (f : ℝ → ℝ → StateSpace L n)
    (t x : ℝ) (ℓ : Fin L) (i : Fin n) :
    inhomogCollision η table ω ξ μ f_e ρStar f t x ℓ i =
      inhomogGain η table ω ξ ρStar f t x ℓ i -
        f t x (ℓ, i) * inhomogLoss η ω ξ ρStar f t x ℓ +
        inhomogExternalAction μ f_e ρStar f t x ℓ i :=
  rfl

end Papers.arxiv_2206_12289
