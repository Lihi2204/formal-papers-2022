module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Chopin, Mathieu Gerber,
   "Higher-order stochastic integration through cubic stratification", arXiv:2210.01554 (v2),
   https://arxiv.org/abs/2210.01554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01554.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Moments.Variance

/-!
# Cubic Stratification, Uniform Cell Measure, Moments, and Haber's Estimators

Stratification hypercubes, index grids, product probability spaces, uniform moments, and Haber's
first and second stratified estimators for Chopin & Gerber (2022),
*Higher-order stochastic integration through cubic stratification* (`arXiv:2210.01554v2`), under
standard Lean axioms:

- Closed hypercubes $B_k(c) = \prod_{i=1}^s [c_i - 1/(2k), c_i + 1/(2k)]$ and centred cube
  $[-1/(2k), 1/(2k)]^s$.
- Integer index grids $\{-m, \dots, k + m - 1\}^s$ and centre grids $\mathfrak{C}_{m,k}$
  (`eq:def_Cmk`), with $\mathfrak{C}_k = \mathfrak{C}_{0,k}$.
- Product uniform probability measure $\bigotimes_{c \in \mathfrak{C}_{m,k}}
  \mathcal{U}([-1/(2k), 1/(2k)]^s)$ and cell expectation identities.
- Even-moment constants $d_k(i)$ (`paper.tex:804-811`), target integral $\mathcal{I}(f)$, and
  Haber's first and second stratified estimators (`eq:Haber`, `eq:HaberII`).

## Main declarations

- `Papers.«arxiv-2210.01554».cubeCell`, `Papers.«arxiv-2210.01554».localCube`,
  `Papers.«arxiv-2210.01554».gridIndexFinset`, `Papers.«arxiv-2210.01554».gridPoint`,
  `Papers.«arxiv-2210.01554».gridFinset`, `Papers.«arxiv-2210.01554».cellUniformMeasure`,
  `Papers.«arxiv-2210.01554».StratSample`, `Papers.«arxiv-2210.01554».stratMeasure`,
  `Papers.«arxiv-2210.01554».momentD`, `Papers.«arxiv-2210.01554».cubeIntegral`,
  `Papers.«arxiv-2210.01554».cellUniformMeasure_eq_smul_restrict`,
  `Papers.«arxiv-2210.01554».integral_add_cellUniformMeasure`,
  `Papers.«arxiv-2210.01554».sum_setIntegral_cubeCell_eq_cubeIntegral`,
  `Papers.«arxiv-2210.01554».haberI`, `Papers.«arxiv-2210.01554».haberII`.

## Source correspondence

- `paper.tex:495-565` (`\label{eq:def_Cmk}`, `\label{sub:haber}`, `\label{eq:Haber}`,
  `\label{eq:HaberII}`) and `paper.tex:803-812` ($d_k(i)$).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff Topology Nat Pointwise

namespace Papers.arxiv_2210_01554

/-! ### Cubic Stratification, Uniform Product Measure, Moments, and Haber's Estimators -/

section StratificationAndHaber

/-- Closed hypercube $B_k(c) := \prod_{i=1}^s [c_i - 1/(2k), c_i + 1/(2k)]$ of radius $1/(2k)$
around $c \in \mathbb{R}^s$ (`paper.tex:495-498`). -/
def cubeCell {s : ℕ} (k : ℕ) (c : Fin s → ℝ) : Set (Fin s → ℝ) :=
  Set.pi Set.univ fun i ↦ Icc (c i - 1 / (2 * (k : ℝ))) (c i + 1 / (2 * (k : ℝ)))

theorem cubeCell_def {s : ℕ} (k : ℕ) (c : Fin s → ℝ) :
    cubeCell k c =
      Set.pi Set.univ fun i ↦ Icc (c i - 1 / (2 * (k : ℝ))) (c i + 1 / (2 * (k : ℝ))) := by
  rw [cubeCell]

@[simp, grind =]
theorem mem_cubeCell_iff {s : ℕ} {k : ℕ} {c u : Fin s → ℝ} :
    u ∈ cubeCell k c ↔
      ∀ i : Fin s, c i - 1 / (2 * (k : ℝ)) ≤ u i ∧ u i ≤ c i + 1 / (2 * (k : ℝ)) := by
  rw [cubeCell, Set.mem_univ_pi]
  rfl

/-- Centred perturbation hypercube $[-1/(2k), 1/(2k)]^s = B_k(0)$. -/
def localCube (s k : ℕ) : Set (Fin s → ℝ) :=
  cubeCell k 0

theorem localCube_def (s k : ℕ) : localCube s k = cubeCell k 0 := by
  rw [localCube]

@[simp, grind =]
theorem mem_localCube_iff {s k : ℕ} {u : Fin s → ℝ} :
    u ∈ localCube s k ↔
      ∀ i : Fin s, -(1 / (2 * (k : ℝ))) ≤ u i ∧ u i ≤ 1 / (2 * (k : ℝ)) := by
  simp [localCube, mem_cubeCell_iff]

/-- Integer multi-index box $\{-m, \dots, k + m - 1\}^s$ parameterizing the centres in
$\mathfrak{C}_{m,k}$ (`eq:def_Cmk`, `paper.tex:501-505`). -/
def gridIndexFinset (s m k : ℕ) : Finset (Fin s → ℤ) :=
  Fintype.piFinset fun _ : Fin s ↦ Finset.Ico (-(m : ℤ)) ((k : ℤ) + (m : ℤ))

@[simp, grind =]
theorem mem_gridIndexFinset_iff {s m k : ℕ} {j : Fin s → ℤ} :
    j ∈ gridIndexFinset s m k ↔
      ∀ i : Fin s, -(m : ℤ) ≤ j i ∧ j i < (k : ℤ) + (m : ℤ) := by
  simp [gridIndexFinset, Fintype.mem_piFinset]

@[simp, grind =]
theorem card_gridIndexFinset (s m k : ℕ) :
    (gridIndexFinset s m k).card = (k + 2 * m) ^ s := by
  simp only [gridIndexFinset, Fintype.card_piFinset, Int.card_Ico, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

/-- Centre point $c(j) = ((2j_1 + 1)/(2k), \dots, (2j_s + 1)/(2k)) \in \mathbb{R}^s$ associated to
an integer index tuple $j \in \mathbb{Z}^s$ (`eq:def_Cmk`, `paper.tex:501-505`). -/
def gridPoint {s : ℕ} (k : ℕ) (j : Fin s → ℤ) : Fin s → ℝ :=
  fun i ↦ (2 * (j i : ℝ) + 1) / (2 * (k : ℝ))

@[simp, grind =]
theorem gridPoint_apply {s : ℕ} (k : ℕ) (j : Fin s → ℤ) (i : Fin s) :
    gridPoint k j i = (2 * (j i : ℝ) + 1) / (2 * (k : ℝ)) := by
  rw [gridPoint]

theorem gridPoint_injective {s k : ℕ} (hk : 0 < k) :
    Function.Injective (gridPoint (s := s) k) := by
  intro j₁ j₂ h
  ext i
  have hi := congrFun h i
  simp only [gridPoint_apply] at hi
  have h2k : (2 * (k : ℝ)) ≠ 0 := by positivity
  have hmul : (2 * (j₁ i : ℝ) + 1) * (2 * (k : ℝ)) = (2 * (j₂ i : ℝ) + 1) * (2 * (k : ℝ)) :=
    (div_eq_div_iff h2k h2k).mp hi
  have hlin : (2 : ℝ) * (j₁ i : ℝ) + 1 = 2 * (j₂ i : ℝ) + 1 :=
    mul_right_cancel₀ h2k hmul
  have hreal : (j₁ i : ℝ) = (j₂ i : ℝ) := by linarith
  exact_mod_cast hreal

/-- The finite set $\mathfrak{C}_{m,k} \subset \mathbb{R}^s$ of $(k + 2m)^s$ hypercube centres
(`eq:def_Cmk`, `paper.tex:501-505`). For $m = 0$, $\mathfrak{C}_{0,k} = \mathfrak{C}_k$. -/
def gridFinset (s m k : ℕ) : Finset (Fin s → ℝ) :=
  (gridIndexFinset s m k).image (gridPoint k)

theorem gridFinset_def (s m k : ℕ) :
    gridFinset s m k = (gridIndexFinset s m k).image (gridPoint k) := by
  rw [gridFinset]

theorem mem_gridFinset_iff {s m k : ℕ} {c : Fin s → ℝ} :
    c ∈ gridFinset s m k ↔
      ∃ j ∈ gridIndexFinset s m k, gridPoint k j = c := by
  simp [gridFinset]

@[simp, grind =]
theorem card_gridFinset {s m k : ℕ} (hk : 0 < k) :
    (gridFinset s m k).card = (k + 2 * m) ^ s := by
  rw [gridFinset, Finset.card_image_of_injective _ (gridPoint_injective hk), card_gridIndexFinset]

/-- Every cell $B_k(c)$ for $c \in \mathfrak{C}_{0,k}$ is contained in $[0, 1]^s$. -/
theorem cubeCell_subset_unitCube {s k : ℕ} (hk : 0 < k) {c : Fin s → ℝ}
    (hc : c ∈ gridFinset s 0 k) :
    cubeCell k c ⊆ QMC.unitCube s := by
  rcases mem_gridFinset_iff.mp hc with ⟨j, hj, rfl⟩
  intro u hu
  rw [QMC.unitCube_def]
  intro i _
  have hji := (mem_gridIndexFinset_iff.mp hj) i
  have hui := (mem_cubeCell_iff.mp hu) i
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hj0 : (0 : ℝ) ≤ (j i : ℝ) := by exact_mod_cast hji.1
  have hjk : (j i : ℝ) + 1 ≤ (k : ℝ) := by
    have : j i + 1 ≤ (k : ℤ) := by omega
    exact_mod_cast this
  rw [gridPoint_apply] at hui
  constructor
  · have hleft : (2 * (j i : ℝ) + 1) / (2 * (k : ℝ)) - 1 / (2 * (k : ℝ)) =
        (j i : ℝ) / (k : ℝ) := by
      field_simp
      ring
    linarith [hui.1, div_nonneg hj0 hk_pos.le]
  · have hright : (2 * (j i : ℝ) + 1) / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ)) =
        ((j i : ℝ) + 1) / (k : ℝ) := by
      field_simp
      ring
    have hle1 : ((j i : ℝ) + 1) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hjk
    linarith [hui.2]

/-- Every centre $c \in \mathfrak{C}_{0,k}$ lies in $[0, 1]^s$. -/
theorem mem_unitCube_of_mem_gridFinset {s k : ℕ} (hk : 0 < k) {c : Fin s → ℝ}
    (hc : c ∈ gridFinset s 0 k) :
    c ∈ QMC.unitCube s := by
  refine cubeCell_subset_unitCube hk hc ?_
  rw [mem_cubeCell_iff]
  intro i
  have h0 : (0 : ℝ) ≤ 1 / (2 * (k : ℝ)) := by positivity
  exact ⟨by linarith, by linarith⟩

/-- Uniform probability distribution $\mathcal{U}([-1/(2k), 1/(2k)]^s)$ on a single cell's
perturbation vector $U_c \in \mathbb{R}^s$ (`paper.tex:515-518`). -/
def cellUniformMeasure (s k : ℕ) : Measure (Fin s → ℝ) :=
  Measure.pi fun _ : Fin s ↦
    TauCeti.Probability.uniformMeasure (-(1 / (2 * (k : ℝ)))) (1 / (2 * (k : ℝ)))

theorem isProbabilityMeasure_cellUniformMeasure {s k : ℕ} (hk : 0 < k) :
    IsProbabilityMeasure (cellUniformMeasure s k) := by
  rw [cellUniformMeasure]
  have ha : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
  have hab : -(1 / (2 * (k : ℝ))) < 1 / (2 * (k : ℝ)) := by linarith
  have : ∀ _ : Fin s, IsProbabilityMeasure
      (TauCeti.Probability.uniformMeasure (-(1 / (2 * (k : ℝ)))) (1 / (2 * (k : ℝ)))) :=
    fun _ ↦ TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  infer_instance

/-- Sample space $\Omega_{s,m,k} := \mathfrak{C}_{m,k} \to (\mathrm{Fin}\, s \to \mathbb{R})$ of
independent uniform random perturbations $(U_c)_{c \in \mathfrak{C}_{m,k}}$. -/
abbrev StratSample (s m k : ℕ) : Type :=
  gridFinset s m k → (Fin s → ℝ)

/-- Product probability law $\mathbb{P} = \bigotimes_{c \in \mathfrak{C}_{m,k}}
\mathcal{U}([-1/(2k), 1/(2k)]^s)$ of the stratified perturbations $(U_c)_{c \in \mathfrak{C}_{m,k}}$
(`paper.tex:513-520`). -/
def stratMeasure (s m k : ℕ) : Measure (StratSample s m k) :=
  Measure.pi fun _ : gridFinset s m k ↦ cellUniformMeasure s k

theorem stratMeasure_def (s m k : ℕ) :
    stratMeasure s m k = Measure.pi fun _ : gridFinset s m k ↦ cellUniformMeasure s k := by
  rw [stratMeasure]

theorem isProbabilityMeasure_stratMeasure {s m k : ℕ} (hk : 0 < k) :
    IsProbabilityMeasure (stratMeasure s m k) := by
  rw [stratMeasure]
  have : IsProbabilityMeasure (cellUniformMeasure s k) :=
    isProbabilityMeasure_cellUniformMeasure hk
  infer_instance

/-- Coordinate projection $\eta \mapsto \eta_c$ is measure-preserving from `stratMeasure s m k`
to `cellUniformMeasure s k`. -/
theorem measurePreserving_eval_stratMeasure {s m k : ℕ} (hk : 0 < k)
    (c : gridFinset s m k) :
    MeasurePreserving (Function.eval c) (stratMeasure s m k) (cellUniformMeasure s k) := by
  have : IsProbabilityMeasure (cellUniformMeasure s k) :=
    isProbabilityMeasure_cellUniformMeasure hk
  rw [stratMeasure]
  exact MeasureTheory.measurePreserving_eval _ c

/-- Marginal expectation identity $\mathbb{E}[g(U_c)] = \int g(u)\,\mathrm{d}\mathcal{U}_k(u)$. -/
theorem integral_eval_stratMeasure {s m k : ℕ} (hk : 0 < k)
    (c : gridFinset s m k) {g : (Fin s → ℝ) → ℝ}
    (hg : AEStronglyMeasurable g (cellUniformMeasure s k)) :
    (∫ η, g (η c) ∂stratMeasure s m k) = ∫ u, g u ∂cellUniformMeasure s k := by
  have hm := (measurePreserving_eval_stratMeasure hk c).map_eq
  rw [← hm, integral_map (measurable_pi_apply c).aemeasurable (hm ▸ hg)]

/-- Independence across cells $c \in \mathfrak{C}_{m,k}$ of the coordinate projections
$\eta \mapsto \eta_c$ under `stratMeasure s m k`. -/
theorem iIndepFun_stratSample (s m k : ℕ) (hk : 0 < k) :
    iIndepFun (fun (c : gridFinset s m k) (η : StratSample s m k) ↦ η c)
      (stratMeasure s m k) := by
  have : IsProbabilityMeasure (cellUniformMeasure s k) :=
    isProbabilityMeasure_cellUniformMeasure hk
  rw [stratMeasure]
  exact iIndepFun_pi (μ := fun _ : gridFinset s m k ↦ cellUniformMeasure s k)
    (X := fun _ (u : Fin s → ℝ) ↦ u) (fun _ ↦ aemeasurable_id)

/-- Almost-sure half-open interval membership $U_{c,i} \in (-1/(2k), 1/(2k)]$ under
`cellUniformMeasure s k`. -/
theorem ae_forall_mem_Ioc_cellUniformMeasure {s k : ℕ} (hk : 0 < k) :
    ∀ᵐ u ∂cellUniformMeasure s k,
      ∀ i : Fin s, u i ∈ Ioc (-(1 / (2 * (k : ℝ)))) (1 / (2 * (k : ℝ))) := by
  have ha : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
  have hab : -(1 / (2 * (k : ℝ))) < 1 / (2 * (k : ℝ)) := by linarith
  have : IsProbabilityMeasure
      (TauCeti.Probability.uniformMeasure (-(1 / (2 * (k : ℝ)))) (1 / (2 * (k : ℝ)))) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  rw [ae_all_iff]
  intro i
  rw [cellUniformMeasure]
  have hm : MeasurePreserving (Function.eval i)
      (Measure.pi fun _ : Fin s ↦
        TauCeti.Probability.uniformMeasure (-(1 / (2 * (k : ℝ)))) (1 / (2 * (k : ℝ))))
      (TauCeti.Probability.uniformMeasure (-(1 / (2 * (k : ℝ)))) (1 / (2 * (k : ℝ)))) :=
    MeasureTheory.measurePreserving_eval _ i
  exact hm.quasiMeasurePreserving.ae TauCeti.Probability.ae_mem_Ioc_uniformMeasure

/-- Almost-sure membership $U_c \in [-1/(2k), 1/(2k)]^s$ under `cellUniformMeasure s k`. -/
theorem ae_mem_localCube_cellUniformMeasure {s k : ℕ} (hk : 0 < k) :
    ∀ᵐ u ∂cellUniformMeasure s k, u ∈ localCube s k := by
  filter_upwards [ae_forall_mem_Ioc_cellUniformMeasure hk] with u hu
  rw [mem_localCube_iff]
  exact fun i ↦ ⟨(hu i).1.le, (hu i).2⟩

/-- Almost-sure half-open membership $U_{c,i}(\eta) \in (-1/(2k), 1/(2k)]$ simultaneously for
all $c \in \mathfrak{C}_{m,k}$ and $i \in \mathrm{Fin}\, s$ under `stratMeasure s m k`. -/
theorem ae_forall_mem_Ioc_stratMeasure {s m k : ℕ} (hk : 0 < k) :
    ∀ᵐ η ∂stratMeasure s m k,
      ∀ (c : gridFinset s m k) (i : Fin s),
        η c i ∈ Ioc (-(1 / (2 * (k : ℝ)))) (1 / (2 * (k : ℝ))) := by
  rw [ae_all_iff]
  intro c
  exact (measurePreserving_eval_stratMeasure hk c).quasiMeasurePreserving.ae
    (ae_forall_mem_Ioc_cellUniformMeasure hk)

/-- Almost-sure membership $U_c(\eta) \in [-1/(2k), 1/(2k)]^s$ simultaneously for all
$c \in \mathfrak{C}_{m,k}$ under `stratMeasure s m k`. -/
theorem ae_forall_mem_localCube_stratMeasure {s m k : ℕ} (hk : 0 < k) :
    ∀ᵐ η ∂stratMeasure s m k, ∀ c : gridFinset s m k, η c ∈ localCube s k := by
  rw [ae_all_iff]
  intro c
  exact (measurePreserving_eval_stratMeasure hk c).quasiMeasurePreserving.ae
    (ae_mem_localCube_cellUniformMeasure hk)

/-- One-dimensional uniform moment $d_k(i) = \mathbb{E}[V^i]$ for
$V \sim \mathcal{U}([-1/(2k), 1/(2k)])$ (`paper.tex:804-811`). -/
def momentD (k i : ℕ) : ℝ :=
  if Even i then 1 / (((i : ℝ) + 1) * (2 * (k : ℝ)) ^ i) else 0

theorem momentD_def (k i : ℕ) :
    momentD k i = if Even i then 1 / (((i : ℝ) + 1) * (2 * (k : ℝ)) ^ i) else 0 := by
  rw [momentD]

@[simp, grind =]
theorem momentD_zero (k : ℕ) : momentD k 0 = 1 := by
  simp [momentD]

theorem momentD_of_odd (k : ℕ) {i : ℕ} (hi : Odd i) : momentD k i = 0 := by
  rw [momentD, ite_eq_right_iff.mpr fun he ↦ absurd he (Nat.not_even_iff_odd.mpr hi)]

theorem momentD_nonneg (k i : ℕ) : 0 ≤ momentD k i := by
  rw [momentD]
  split_ifs
  · positivity
  · exact le_rfl

/-- Bound $d_k(j) \le k^{-j}$ for $k \ge 1$ (`paper.tex:1450`, `2123`). -/
theorem momentD_le_inv_pow {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    momentD k j ≤ ((k : ℝ) ^ j)⁻¹ := by
  rw [momentD]
  split_ifs with hj
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    rw [one_div]
    refine inv_anti₀ (pow_pos hk_pos j) ?_
    have h1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have h2 : (k : ℝ) ^ j ≤ (2 * (k : ℝ)) ^ j := by
      gcongr
      linarith
    nlinarith [pow_nonneg hk_pos.le j]
  · positivity

/-- Exact expectation $\mathbb{E}[V^i] = d_k(i)$ for $V \sim \mathcal{U}([-1/(2k), 1/(2k)])$
(`paper.tex:804-811`). -/
theorem integral_pow_uniformMeasure_eq_momentD {k : ℕ} (hk : 0 < k) (i : ℕ) :
    (∫ v : ℝ, v ^ i ∂TauCeti.Probability.uniformMeasure
      (-(1 / (2 * (k : ℝ)))) (1 / (2 * (k : ℝ)))) = momentD k i := by
  set a : ℝ := 1 / (2 * (k : ℝ))
  have ha : 0 < a := by positivity
  have hab : -a ≤ a := by linarith
  rw [TauCeti.Probability.integral_uniformMeasure hab]
  rw [integral_pow, smul_eq_mul, sub_neg_eq_add]
  have h2a : a + a = (k : ℝ)⁻¹ := by
    simp only [a]
    field_simp
    ring
  rw [h2a, inv_inv, momentD]
  by_cases hi : Even i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    rcases hi with ⟨m, rfl⟩
    have heven : (-a) ^ (m + m + 1) = -(a ^ (m + m + 1)) := by
      rw [show m + m + 1 = 2 * m + 1 by omega]
      exact Odd.neg_pow ⟨m, rfl⟩ a
    rw [heven, sub_neg_eq_add]
    have ha_pow : a ^ (m + m + 1) + a ^ (m + m + 1) = 2 * a ^ (m + m) * a := by
      rw [pow_succ]; ring
    rw [ha_pow]
    have h2ka : (k : ℝ) * (2 * a) = 1 := by
      simp only [a]
      field_simp
    have hpow : a ^ (m + m) = ((2 * (k : ℝ)) ^ (m + m))⁻¹ := by
      simp only [a, one_div, inv_pow]
    calc
      (k : ℝ) * (2 * a ^ (m + m) * a / (↑(m + m) + 1))
        = ((k : ℝ) * (2 * a)) * a ^ (m + m) / (↑(m + m) + 1) := by ring
      _ = 1 / ((↑(m + m) + 1) * (2 * (k : ℝ)) ^ (m + m)) := by
        rw [h2ka, one_mul, hpow]
        field_simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    have hodd : Odd i := Nat.not_even_iff_odd.mp hi
    rcases hodd with ⟨m, rfl⟩
    have heven : (-a) ^ (2 * m + 1 + 1) = a ^ (2 * m + 1 + 1) := by
      rw [show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega]
      exact Even.neg_pow ⟨m + 1, rfl⟩ a
    rw [heven, sub_self, zero_div, mul_zero]

/-- Expectation of a coordinate monomial $\mathbb{E}[U^\alpha] = \prod_{j=1}^s d_k(\alpha_j)$
under $U \sim \mathcal{U}([-1/(2k), 1/(2k)]^s)$. -/
theorem integral_monomial_cellUniformMeasure {s k : ℕ} (hk : 0 < k) (α : MultiIndex s) :
    (∫ u, MultiIndex.monomial u α ∂cellUniformMeasure s k) =
      ∏ j : Fin s, momentD k (α j) := by
  have ha : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
  have hab : -(1 / (2 * (k : ℝ))) < 1 / (2 * (k : ℝ)) := by linarith
  have : IsProbabilityMeasure
      (TauCeti.Probability.uniformMeasure (-(1 / (2 * (k : ℝ)))) (1 / (2 * (k : ℝ)))) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  simp only [MultiIndex.monomial_def, cellUniformMeasure]
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun j (x : ℝ) ↦ x ^ α j)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact integral_pow_uniformMeasure_eq_momentD hk (α j)

/-- Target integral $\mathcal{I}(f) := \int_{[0, 1]^s} f(u)\, \mathrm{d}u$ (`paper.tex:306`). -/
def cubeIntegral {s : ℕ} (f : (Fin s → ℝ) → ℝ) : ℝ :=
  ∫ u in QMC.unitCube s, f u

theorem cubeIntegral_def {s : ℕ} (f : (Fin s → ℝ) → ℝ) :
    cubeIntegral f = ∫ u in QMC.unitCube s, f u := by
  rw [cubeIntegral]

/-- `cellUniformMeasure s k` equals `(k^s) • volume.restrict (localCube s k)`. -/
theorem cellUniformMeasure_eq_smul_restrict {s k : ℕ} (hk : 0 < k) :
    cellUniformMeasure s k = ENNReal.ofReal ((k : ℝ) ^ s) • volume.restrict (localCube s k) := by
  set a : ℝ := 1 / (2 * (k : ℝ))
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have ha : 0 < a := by positivity
  have hlen : a - -a = (k : ℝ)⁻¹ := by
    simp only [a]; field_simp; ring
  have hcoef : ((ENNReal.ofReal (a - -a))⁻¹) ^ s = ENNReal.ofReal ((k : ℝ) ^ s) := by
    rw [hlen, ENNReal.ofReal_inv_of_pos hk_pos, inv_inv, ← ENNReal.ofReal_pow hk_pos.le]
  have hpi : cellUniformMeasure s k =
      ENNReal.ofReal ((k : ℝ) ^ s) •
        volume.restrict (Set.pi Set.univ fun _ : Fin s ↦ Ioc (-a) a) := by
    refine Measure.pi_eq fun A hA ↦ ?_
    simp only [TauCeti.Probability.uniformMeasure_apply, smul_apply, smul_eq_mul,
      Measure.restrict_apply (MeasurableSet.univ_pi hA)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcoef]
    congr 1
    have hinter : Set.pi Set.univ A ∩ Set.pi Set.univ (fun _ : Fin s ↦ Ioc (-a) a) =
        Set.pi Set.univ fun i : Fin s ↦ A i ∩ Ioc (-a) a := by
      ext x
      simp only [mem_inter_iff, Set.mem_pi, mem_univ, true_implies]
      exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
    rw [hinter, MeasureTheory.volume_pi_pi]
  have hae : (Set.pi Set.univ fun _ : Fin s ↦ Ioc (-a) a) =ᵐ[volume] localCube s k := by
    rw [MeasureTheory.volume_pi]
    simpa [localCube, cubeCell, a] using
      (Measure.pi_Ioc_ae_eq_pi_Icc (μ := fun _ : Fin s ↦ (volume : Measure ℝ))
        (s := Set.univ) (f := fun _ : Fin s ↦ -a) (g := fun _ : Fin s ↦ a))
  rw [hpi, Measure.restrict_congr_set hae]

/-- Uniform cell expectation equals `k^s` times the Lebesgue integral over `B_k(c)`
(`paper.tex:532`). -/
theorem integral_add_cellUniformMeasure {s k : ℕ} (hk : 0 < k) (c : Fin s → ℝ)
    {g : (Fin s → ℝ) → ℝ} (hg : AEStronglyMeasurable g (volume.restrict (cubeCell k c))) :
    (∫ u, g (c + u) ∂cellUniformMeasure s k) = (k : ℝ) ^ s * ∫ x in cubeCell k c, g x := by
  rw [cellUniformMeasure_eq_smul_restrict hk, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  congr 1
  have hmap : Measure.map (fun u : Fin s → ℝ ↦ c + u) (volume.restrict (localCube s k)) =
      volume.restrict (cubeCell k c) := by
    have hpre : (fun u : Fin s → ℝ ↦ c + u) ⁻¹' cubeCell k c = localCube s k := by
      ext u
      simp only [mem_preimage, mem_cubeCell_iff, mem_localCube_iff, Pi.add_apply]
      refine forall_congr' fun i ↦ ?_
      constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hmeas : MeasurableSet (cubeCell k c) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    rw [← hpre, ← Measure.restrict_map (measurable_const_add c) hmeas,
      MeasureTheory.map_add_left_eq_self]
  rw [← hmap, integral_map (measurable_const_add c).aemeasurable (hmap ▸ hg)]

/-- Partition of `[0, 1]^s` into the `k^s` almost-everywhere disjoint cells `B_k(c)` for
`c ∈ C_{0,k}` (`paper.tex:506`). -/
theorem sum_setIntegral_cubeCell_eq_cubeIntegral {s k : ℕ} (hk : 0 < k)
    {f : (Fin s → ℝ) → ℝ} (hf : IntegrableOn f (QMC.unitCube s)) :
    ∑ c ∈ gridFinset s 0 k, ∫ x in cubeCell k c, f x = cubeIntegral f := by
  set a : ℝ := 1 / (2 * (k : ℝ))
  let openCell (c : Fin s → ℝ) : Set (Fin s → ℝ) :=
    Set.pi Set.univ fun i ↦ Ioo (c i - a) (c i + a)
  have hae_cell : ∀ c : Fin s → ℝ, openCell c =ᵐ[volume] cubeCell k c := fun c ↦ by
    rw [MeasureTheory.volume_pi]
    simpa [openCell, cubeCell, a] using
      (Measure.pi_Ioo_ae_eq_pi_Icc (μ := fun _ : Fin s ↦ (volume : Measure ℝ))
        (s := Set.univ) (f := fun i ↦ c i - a) (g := fun i ↦ c i + a))
  have hmeas_open : ∀ c : Fin s → ℝ, MeasurableSet (openCell c) := fun _ ↦
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hdisj :
      Set.Pairwise (↑(gridFinset s 0 k)) fun c₁ c₂ ↦ Disjoint (openCell c₁) (openCell c₂) := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    rcases mem_gridFinset_iff.mp hc₁ with ⟨j₁, _, rfl⟩
    rcases mem_gridFinset_iff.mp hc₂ with ⟨j₂, _, rfl⟩
    congr 1
    ext i
    have h1 := hx₁ i (mem_univ i)
    have h2 := hx₂ i (mem_univ i)
    simp only [mem_Ioo, gridPoint_apply, a] at h1 h2
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h2a : 1 / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ)) = 1 / (k : ℝ) := by
      field_simp; ring
    have hdiff : |(2 * (j₁ i : ℝ) + 1) / (2 * (k : ℝ)) -
        (2 * (j₂ i : ℝ) + 1) / (2 * (k : ℝ))| < 1 / (k : ℝ) := by
      rw [abs_lt]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h2a]
    have hsub : (2 * (j₁ i : ℝ) + 1) / (2 * (k : ℝ)) -
        (2 * (j₂ i : ℝ) + 1) / (2 * (k : ℝ)) =
        ((j₁ i : ℝ) - (j₂ i : ℝ)) / (k : ℝ) := by
      field_simp; ring
    rw [hsub, abs_div, abs_of_pos hk_pos, div_lt_div_iff_of_pos_right hk_pos, abs_lt] at hdiff
    have hj12 : j₁ i - j₂ i < 1 := by exact_mod_cast hdiff.2
    have hj21 : -1 < j₁ i - j₂ i := by exact_mod_cast hdiff.1
    omega
  have hunion_ae : (⋃ c ∈ gridFinset s 0 k, openCell c) =ᵐ[volume] QMC.unitCube s := by
    have hbi : (⋃ c ∈ gridFinset s 0 k, openCell c) =ᵐ[volume]
        (⋃ c ∈ gridFinset s 0 k, cubeCell k c) :=
      EventuallyEqSet.biUnion (gridFinset s 0 k).finite_toSet fun c _ ↦ hae_cell c
    have h_eq : (⋃ c ∈ gridFinset s 0 k, cubeCell k c) = QMC.unitCube s := by
      ext x
      simp only [mem_iUnion, exists_prop]
      constructor
      · rintro ⟨c, hc, hx⟩
        exact cubeCell_subset_unitCube hk hc hx
      · rw [QMC.unitCube_def, Set.mem_pi]
        intro hx
        let j : Fin s → ℤ := fun i ↦ min (⌊x i * (k : ℝ)⌋) ((k : ℤ) - 1)
        have hj_mem : j ∈ gridIndexFinset s 0 k := by
          rw [mem_gridIndexFinset_iff]
          intro i
          have hxi := hx i (mem_univ i)
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
          have h0 : (0 : ℤ) ≤ ⌊x i * (k : ℝ)⌋ := Int.floor_nonneg.mpr (mul_nonneg hxi.1 hk_pos.le)
          have hk1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
          dsimp only [j]
          omega
        refine ⟨gridPoint k j, mem_gridFinset_iff.mpr ⟨j, hj_mem, rfl⟩, ?_⟩
        rw [mem_cubeCell_iff]
        intro i
        have hxi := hx i (mem_univ i)
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
        have hleft_eq : gridPoint k j i - 1 / (2 * (k : ℝ)) = (j i : ℝ) / (k : ℝ) := by
          simp only [gridPoint_apply]; field_simp; ring
        have hright_eq : gridPoint k j i + 1 / (2 * (k : ℝ)) = ((j i : ℝ) + 1) / (k : ℝ) := by
          simp only [gridPoint_apply]; field_simp; ring
        rw [hleft_eq, hright_eq, div_le_iff₀ hk_pos, le_div_iff₀ hk_pos]
        dsimp only [j]
        by_cases htop : ⌊x i * (k : ℝ)⌋ ≤ (k : ℤ) - 1
        · rw [min_eq_left htop]
          constructor
          · exact Int.floor_le (x i * (k : ℝ))
          · exact_mod_cast (Int.lt_floor_add_one (x i * (k : ℝ))).le
        · push Not at htop
          rw [min_eq_right (by omega)]
          have hk_sub : (((k : ℤ) - 1 : ℤ) : ℝ) = (k : ℝ) - 1 := by push_cast; ring
          rw [hk_sub]
          have h1 : (k : ℝ) ≤ x i * (k : ℝ) := by
            have : ((k : ℤ) : ℝ) ≤ x i * (k : ℝ) := by
              have hk_le_fl : (k : ℤ) ≤ ⌊x i * (k : ℝ)⌋ := by omega
              exact (Int.cast_le.mpr hk_le_fl).trans (Int.floor_le _)
            exact_mod_cast this
          constructor
          · linarith
          · nlinarith [hxi.2]
    rwa [← h_eq]
  have h_open_eq : ∀ c ∈ gridFinset s 0 k,
      ∫ x in cubeCell k c, f x = ∫ x in openCell c, f x := fun c _ ↦
    setIntegral_congr_set (hae_cell c).symm
  rw [Finset.sum_congr rfl h_open_eq,
    ← MeasureTheory.integral_biUnion_finset (gridFinset s 0 k) (fun c _ ↦ hmeas_open c) hdisj
      (fun c hc ↦ hf.mono_set ((Set.pi_mono fun _ _ ↦ Ioo_subset_Icc_self).trans
        (cubeCell_subset_unitCube hk hc)))]
  rw [cubeIntegral, setIntegral_congr_set hunion_ae]

/-- Haber's first stratified estimator (`eq:Haber`, `paper.tex:529-532`):
$\widehat{\mathcal{I}}_{1,k}(f) := k^{-s} \sum_{c \in \mathfrak{C}_k} f(c + U_c)$. -/
def haberI {s : ℕ} (k : ℕ) (f : (Fin s → ℝ) → ℝ) (η : StratSample s 0 k) : ℝ :=
  ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k, f (c.1 + η c)

theorem haberI_apply {s : ℕ} (k : ℕ) (f : (Fin s → ℝ) → ℝ) (η : StratSample s 0 k) :
    haberI k f η = ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k, f (c.1 + η c) := by
  rw [haberI]

/-- Antithetic symmetrized cell integrand $g_c(u) := (f(c + u) + f(c - u)) / 2$
(`paper.tex:555`). -/
def symCell {s : ℕ} (f : (Fin s → ℝ) → ℝ) (c u : Fin s → ℝ) : ℝ :=
  (f (c + u) + f (c - u)) / 2

@[simp, grind =]
theorem symCell_apply {s : ℕ} (f : (Fin s → ℝ) → ℝ) (c u : Fin s → ℝ) :
    symCell f c u = (f (c + u) + f (c - u)) / 2 := by
  rw [symCell]

/-- Haber's second (antithetic) stratified estimator (`eq:HaberII`, `paper.tex:551-555`):
$\widehat{\mathcal{I}}_{2,k}(f) :=
  k^{-s} \sum_{c \in \mathfrak{C}_k} (f(c + U_c) + f(c - U_c)) / 2$. -/
def haberII {s : ℕ} (k : ℕ) (f : (Fin s → ℝ) → ℝ) (η : StratSample s 0 k) : ℝ :=
  ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k, symCell f c.1 (η c)

theorem haberII_apply {s : ℕ} (k : ℕ) (f : (Fin s → ℝ) → ℝ) (η : StratSample s 0 k) :
    haberII k f η = ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k, symCell f c.1 (η c) := by
  rw [haberII]

end StratificationAndHaber

end Papers.arxiv_2210_01554
