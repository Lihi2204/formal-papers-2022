module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Pal, Swarup Poria, "Effect of
   Non-local Grazing on Dry-land Vegetation Dynamics", arXiv:2206.06691 (v2),
   https://arxiv.org/abs/2206.06691. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06691.Model
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Homogeneous Steady States of the Non-local Klausmeier Model

Formalizes the existence and classification of homogeneous steady states (HSSs) from Section
II.B.1 of Pal and Poria (`arXiv:2206.06691v2`) across all three herbivore grazing response types:

- General dichotomy between the bare-soil steady state $\mathcal{B} = (a, 0)$ and homogeneously
  vegetated steady states $\mathcal{V} = (a / (1 + n_*^2), n_*)$ with $n_* > 0$.
- Type I (local grazing): exact saddle $(w_S, n_S)$ and node $(w_N, n_N)$ branches for
  $a \ge 2(m_0 + m_{loc})$, ordering $0 < n_S < 1 < n_N$ and $n_S n_N = 1$ for
  $a > 2(m_0 + m_{loc})$, and uniqueness of $\mathcal{B}$ for $a < 2(m_0 + m_{loc})$.
- Type II (sustained Holling type II grazing): reduction to the cubic polynomial
  $m_0 n_*^3 + (m_0 K_{sus} - a + m_{sus}) n_*^2 + (m_0 - a K_{sus}) n_* + (m_0 K_{sus} + m_{sus})$,
  absence of positive roots when $a < \min(m_0 K_{sus} + m_{sus}, m_0 / K_{sus})$, and existence
  of at least two vegetated HSSs $0 < n_1 < 1 < n_2$ for sufficiently large $a$.
- Type III (natural Holling type III grazing): reduction to the quartic polynomial
  $m_0 n_*^4 + (m_{nat} - a) n_*^3 + (K_{nat}^2 + 1) m_0 n_*^2 + (m_{nat} - a K_{nat}^2) n_* +
  m_0 K_{nat}^2$, absence of positive roots when $a < \min(m_{nat}, m_{nat} / K_{nat}^2)$, and
  existence of at least two vegetated HSSs $0 < n_1 < 1 < n_2$ for sufficiently large $a$.

## Main declarations

- `isHomogeneousSteadyState_iff_bare_or_vegetated`: dichotomy between $\mathcal{B}$ and
  $\mathcal{V}$ for any grazing response type.
- `localSaddleDensity`, `localSaddleWater`, `localNodeDensity`, `localNodeWater`,
  `localSaddleState_isHSS`, `localNodeState_isHSS`, `localSaddle_lt_one_lt_localNode`,
  `isVegetatedHSS_typeI_iff`, `unique_HSS_typeI_of_low_precip`: complete Type I HSS classification.
- `sustainedCubicEval`, `sustainedCubicPoly`, `isVegetatedHSS_typeII_iff`,
  `no_vegetatedHSS_typeII_of_low_precip`, `exists_two_vegetatedHSS_typeII_of_large_precip`:
  Type II HSS polynomial characterization and existence/non-existence regimes.
- `naturalQuarticEval`, `naturalQuarticPoly`, `isVegetatedHSS_typeIII_iff`,
  `no_vegetatedHSS_typeIII_of_low_precip`, `exists_two_vegetatedHSS_typeIII_of_large_precip`:
  Type III HSS polynomial characterization and existence/non-existence regimes.

## Source correspondence

- `Vegetation_PRE_Revision.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_06691

open scoped Polynomial

/-! ### General Homogeneous Steady-State Dichotomy -/

/-- The bare-soil state $(w, n) = (a, 0)$ is always a homogeneous steady state. -/
theorem bareState_isHomogeneousSteadyState (p : DimensionlessParams) (g : GrazingType) :
    IsHomogeneousSteadyState p g p.a 0 := by
  rw [isHomogeneousSteadyState_iff]
  constructor <;> ring

/-- For $n \ge 0$, $(w, n)$ is a homogeneous steady state if and only if either
$(w, n) = (a, 0)$ (bare state $\mathcal{B}$) or $n > 0$, $w = a / (1 + n^2)$, and
$w n - m_0 - G(n) = 0$ (vegetated state $\mathcal{V}$). -/
theorem isHomogeneousSteadyState_iff_bare_or_vegetated
    (p : DimensionlessParams) (g : GrazingType) {w n : ℝ} (hn : 0 ≤ n) :
    IsHomogeneousSteadyState p g w n ↔
      (w = p.a ∧ n = 0) ∨
        (0 < n ∧ w = p.a / (1 + n ^ 2) ∧ w * n - p.m0 - grazingResponse p g n = 0) := by
  rw [isHomogeneousSteadyState_iff]
  have hden : 1 + n ^ 2 ≠ 0 := by positivity
  constructor
  · rintro ⟨hw, hgn⟩
    have hw_eq : w = p.a / (1 + n ^ 2) := by
      rw [eq_div_iff hden]
      linarith
    rcases eq_or_lt_of_le hn with rfl | hn_pos
    · left
      refine ⟨?_, rfl⟩
      rw [hw_eq]
      norm_num
    · right
      rcases mul_eq_zero.mp hgn with hn0 | hveg
      · exact absurd hn0 (ne_of_gt hn_pos)
      · exact ⟨hn_pos, hw_eq, hveg⟩
  · rintro (⟨rfl, rfl⟩ | ⟨_, hw_eq, hveg⟩)
    · constructor <;> ring
    · have hw_mul : w * (1 + n ^ 2) = p.a := (eq_div_iff hden).mp hw_eq
      refine ⟨?_, ?_⟩
      · linarith
      · rw [hveg, mul_zero]

/-! ### Type I: Local Grazing -/

/-- Lower-branch (saddle) vegetated steady-state biomass density
$n_S = \frac{a - \sqrt{a^2 - 4(m_0 + m_{loc})^2}}{2(m_0 + m_{loc})}$ for Type I grazing. -/
noncomputable def localSaddleDensity (p : DimensionlessParams) : ℝ :=
  (p.a - Real.sqrt (p.a ^ 2 - 4 * (p.m0 + p.mLoc) ^ 2)) / (2 * (p.m0 + p.mLoc))

/-- Definitional equation for `localSaddleDensity`. -/
theorem localSaddleDensity_def (p : DimensionlessParams) :
    localSaddleDensity p =
      (p.a - Real.sqrt (p.a ^ 2 - 4 * (p.m0 + p.mLoc) ^ 2)) / (2 * (p.m0 + p.mLoc)) := by
  unfold localSaddleDensity; rfl

/-- Lower-branch (saddle) vegetated steady-state water density
$w_S = \frac{2(m_0 + m_{loc})^2}{a - \sqrt{a^2 - 4(m_0 + m_{loc})^2}}$ for Type I grazing. -/
noncomputable def localSaddleWater (p : DimensionlessParams) : ℝ :=
  2 * (p.m0 + p.mLoc) ^ 2 / (p.a - Real.sqrt (p.a ^ 2 - 4 * (p.m0 + p.mLoc) ^ 2))

/-- Definitional equation for `localSaddleWater`. -/
theorem localSaddleWater_def (p : DimensionlessParams) :
    localSaddleWater p =
      2 * (p.m0 + p.mLoc) ^ 2 / (p.a - Real.sqrt (p.a ^ 2 - 4 * (p.m0 + p.mLoc) ^ 2)) := by
  unfold localSaddleWater; rfl

/-- Upper-branch (node) vegetated steady-state biomass density
$n_N = \frac{a + \sqrt{a^2 - 4(m_0 + m_{loc})^2}}{2(m_0 + m_{loc})}$ for Type I grazing. -/
noncomputable def localNodeDensity (p : DimensionlessParams) : ℝ :=
  (p.a + Real.sqrt (p.a ^ 2 - 4 * (p.m0 + p.mLoc) ^ 2)) / (2 * (p.m0 + p.mLoc))

/-- Definitional equation for `localNodeDensity`. -/
theorem localNodeDensity_def (p : DimensionlessParams) :
    localNodeDensity p =
      (p.a + Real.sqrt (p.a ^ 2 - 4 * (p.m0 + p.mLoc) ^ 2)) / (2 * (p.m0 + p.mLoc)) := by
  unfold localNodeDensity; rfl

/-- Upper-branch (node) vegetated steady-state water density
$w_N = \frac{2(m_0 + m_{loc})^2}{a + \sqrt{a^2 - 4(m_0 + m_{loc})^2}}$ for Type I grazing. -/
noncomputable def localNodeWater (p : DimensionlessParams) : ℝ :=
  2 * (p.m0 + p.mLoc) ^ 2 / (p.a + Real.sqrt (p.a ^ 2 - 4 * (p.m0 + p.mLoc) ^ 2))

/-- Definitional equation for `localNodeWater`. -/
theorem localNodeWater_def (p : DimensionlessParams) :
    localNodeWater p =
      2 * (p.m0 + p.mLoc) ^ 2 / (p.a + Real.sqrt (p.a ^ 2 - 4 * (p.m0 + p.mLoc) ^ 2)) := by
  unfold localNodeWater; rfl

private lemma local_discriminant_props {p : DimensionlessParams} (hp : p.IsPos)
    (ha : 2 * (p.m0 + p.mLoc) ≤ p.a) :
    0 < p.m0 + p.mLoc ∧
      0 ≤ p.a ^ 2 - 4 * (p.m0 + p.mLoc) ^ 2 ∧
      Real.sqrt (p.a ^ 2 - 4 * (p.m0 + p.mLoc) ^ 2) < p.a ∧
      0 < p.a - Real.sqrt (p.a ^ 2 - 4 * (p.m0 + p.mLoc) ^ 2) ∧
      0 < p.a + Real.sqrt (p.a ^ 2 - 4 * (p.m0 + p.mLoc) ^ 2) := by
  rw [DimensionlessParams.isPos_iff] at hp
  rcases hp with ⟨_, haPos, hm0, hmLoc, _, _, _, _⟩
  have hm : 0 < p.m0 + p.mLoc := by linarith
  have hdisc : 0 ≤ p.a ^ 2 - 4 * (p.m0 + p.mLoc) ^ 2 := by nlinarith
  set D := Real.sqrt (p.a ^ 2 - 4 * (p.m0 + p.mLoc) ^ 2)
  have hD_nonneg : 0 ≤ D := Real.sqrt_nonneg _
  have hD_sq : D ^ 2 = p.a ^ 2 - 4 * (p.m0 + p.mLoc) ^ 2 := Real.sq_sqrt hdisc
  have hD_lt : D < p.a := by
    by_contra hle
    push Not at hle
    nlinarith [sq_pos_of_pos hm]
  exact ⟨hm, hdisc, hD_lt, by linarith, by linarith⟩

/-- Positivity of the saddle branch $(w_S, n_S)$ when $a \ge 2(m_0 + m_{loc})$. -/
theorem localSaddle_pos {p : DimensionlessParams} (hp : p.IsPos)
    (ha : 2 * (p.m0 + p.mLoc) ≤ p.a) :
    0 < localSaddleWater p ∧ 0 < localSaddleDensity p := by
  obtain ⟨hm, _, _, hsub, _⟩ := local_discriminant_props hp ha
  rw [localSaddleWater_def, localSaddleDensity_def]
  exact ⟨div_pos (by positivity) hsub, div_pos hsub (by linarith)⟩

/-- Positivity of the node branch $(w_N, n_N)$ when $a \ge 2(m_0 + m_{loc})$. -/
theorem localNode_pos {p : DimensionlessParams} (hp : p.IsPos)
    (ha : 2 * (p.m0 + p.mLoc) ≤ p.a) :
    0 < localNodeWater p ∧ 0 < localNodeDensity p := by
  obtain ⟨hm, _, _, _, hadd⟩ := local_discriminant_props hp ha
  rw [localNodeWater_def, localNodeDensity_def]
  exact ⟨div_pos (by positivity) hadd, div_pos hadd (by linarith)⟩

/-- Product relation $n_S n_N = 1$ for Type I vegetated steady-state densities when
$a \ge 2(m_0 + m_{loc})$. -/
theorem localSaddleDensity_mul_localNodeDensity {p : DimensionlessParams} (hp : p.IsPos)
    (ha : 2 * (p.m0 + p.mLoc) ≤ p.a) :
    localSaddleDensity p * localNodeDensity p = 1 := by
  obtain ⟨hm, hdisc, _, _, _⟩ := local_discriminant_props hp ha
  set D := Real.sqrt (p.a ^ 2 - 4 * (p.m0 + p.mLoc) ^ 2)
  have hD_sq : D ^ 2 = p.a ^ 2 - 4 * (p.m0 + p.mLoc) ^ 2 := Real.sq_sqrt hdisc
  rw [localSaddleDensity_def, localNodeDensity_def]
  have hm_ne : p.m0 + p.mLoc ≠ 0 := ne_of_gt hm
  calc
    (p.a - D) / (2 * (p.m0 + p.mLoc)) * ((p.a + D) / (2 * (p.m0 + p.mLoc)))
        = (p.a ^ 2 - D ^ 2) / (4 * (p.m0 + p.mLoc) ^ 2) := by field_simp [hm_ne]; ring
    _ = (4 * (p.m0 + p.mLoc) ^ 2) / (4 * (p.m0 + p.mLoc) ^ 2) := by rw [hD_sq]; ring
    _ = 1 := div_self (by positivity)

/-- Strict ordering $0 < n_S < 1 < n_N$ and $n_S n_N = 1$ for Type I grazing when
$a > 2(m_0 + m_{loc})$. -/
theorem localSaddle_lt_one_lt_localNode {p : DimensionlessParams} (hp : p.IsPos)
    (ha : 2 * (p.m0 + p.mLoc) < p.a) :
    0 < localSaddleDensity p ∧ localSaddleDensity p < 1 ∧
      1 < localNodeDensity p ∧ localSaddleDensity p * localNodeDensity p = 1 := by
  have ha_le : 2 * (p.m0 + p.mLoc) ≤ p.a := le_of_lt ha
  obtain ⟨hm, _, _, _, _⟩ := local_discriminant_props hp ha_le
  have hnS_pos : 0 < localSaddleDensity p := (localSaddle_pos hp ha_le).2
  have hprod : localSaddleDensity p * localNodeDensity p = 1 :=
    localSaddleDensity_mul_localNodeDensity hp ha_le
  have hD_pos : 0 < Real.sqrt (p.a ^ 2 - 4 * (p.m0 + p.mLoc) ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith)
  have hn_lt : localSaddleDensity p < localNodeDensity p := by
    rw [localSaddleDensity_def, localNodeDensity_def]
    exact div_lt_div_of_pos_right (by linarith) (by linarith)
  have hnS_lt_one : localSaddleDensity p < 1 := by
    by_contra hge
    push Not at hge
    nlinarith
  have hone_lt_nN : 1 < localNodeDensity p := by
    by_contra hle
    push Not at hle
    nlinarith
  exact ⟨hnS_pos, hnS_lt_one, hone_lt_nN, hprod⟩

/-- The saddle branch $(w_S, n_S)$ is a homogeneous steady state for Type I grazing whenever
$a \ge 2(m_0 + m_{loc})$. -/
theorem localSaddleState_isHSS {p : DimensionlessParams} (hp : p.IsPos)
    (ha : 2 * (p.m0 + p.mLoc) ≤ p.a) :
    IsHomogeneousSteadyState p .localGrazing (localSaddleWater p) (localSaddleDensity p) := by
  obtain ⟨hm, hdisc, _, hsub, _⟩ := local_discriminant_props hp ha
  set D := Real.sqrt (p.a ^ 2 - 4 * (p.m0 + p.mLoc) ^ 2)
  have hD_sq : D ^ 2 = p.a ^ 2 - 4 * (p.m0 + p.mLoc) ^ 2 := Real.sq_sqrt hdisc
  have hsub_ne : p.a - D ≠ 0 := ne_of_gt hsub
  have hm_ne : p.m0 + p.mLoc ≠ 0 := ne_of_gt hm
  rw [isHomogeneousSteadyState_iff, grazingResponse_local, localSaddleWater_def,
    localSaddleDensity_def]
  refine ⟨?_, ?_⟩
  · have h1 :
        p.a - 2 * (p.m0 + p.mLoc) ^ 2 / (p.a - D) -
          2 * (p.m0 + p.mLoc) ^ 2 / (p.a - D) * ((p.a - D) / (2 * (p.m0 + p.mLoc))) ^ 2 =
        ((p.a ^ 2 - D ^ 2 - 4 * (p.m0 + p.mLoc) ^ 2)) / (2 * (p.a - D)) := by
      field_simp [hsub_ne, hm_ne]
      ring
    rw [h1, hD_sq]
    ring
  · have h2 :
        2 * (p.m0 + p.mLoc) ^ 2 / (p.a - D) * ((p.a - D) / (2 * (p.m0 + p.mLoc))) -
          p.m0 - p.mLoc = 0 := by
      field_simp [hsub_ne, hm_ne]
      ring
    rw [h2, mul_zero]

/-- The node branch $(w_N, n_N)$ is a homogeneous steady state for Type I grazing whenever
$a \ge 2(m_0 + m_{loc})$. -/
theorem localNodeState_isHSS {p : DimensionlessParams} (hp : p.IsPos)
    (ha : 2 * (p.m0 + p.mLoc) ≤ p.a) :
    IsHomogeneousSteadyState p .localGrazing (localNodeWater p) (localNodeDensity p) := by
  obtain ⟨hm, hdisc, _, _, hadd⟩ := local_discriminant_props hp ha
  set D := Real.sqrt (p.a ^ 2 - 4 * (p.m0 + p.mLoc) ^ 2)
  have hD_sq : D ^ 2 = p.a ^ 2 - 4 * (p.m0 + p.mLoc) ^ 2 := Real.sq_sqrt hdisc
  have hadd_ne : p.a + D ≠ 0 := ne_of_gt hadd
  have hm_ne : p.m0 + p.mLoc ≠ 0 := ne_of_gt hm
  rw [isHomogeneousSteadyState_iff, grazingResponse_local, localNodeWater_def,
    localNodeDensity_def]
  refine ⟨?_, ?_⟩
  · have h1 :
        p.a - 2 * (p.m0 + p.mLoc) ^ 2 / (p.a + D) -
          2 * (p.m0 + p.mLoc) ^ 2 / (p.a + D) * ((p.a + D) / (2 * (p.m0 + p.mLoc))) ^ 2 =
        ((p.a ^ 2 - D ^ 2 - 4 * (p.m0 + p.mLoc) ^ 2)) / (2 * (p.a + D)) := by
      field_simp [hadd_ne, hm_ne]
      ring
    rw [h1, hD_sq]
    ring
  · have h2 :
        2 * (p.m0 + p.mLoc) ^ 2 / (p.a + D) * ((p.a + D) / (2 * (p.m0 + p.mLoc))) -
          p.m0 - p.mLoc = 0 := by
      field_simp [hadd_ne, hm_ne]
      ring
    rw [h2, mul_zero]

/-- Complete classification of vegetated homogeneous steady states ($n > 0$) under Type I
(local) grazing: they exist if and only if $a \ge 2(m_0 + m_{loc})$, in which case $(w, n)$ equals
either $(w_S, n_S)$ or $(w_N, n_N)$. -/
theorem isVegetatedHSS_typeI_iff {p : DimensionlessParams} (hp : p.IsPos)
    {w n : ℝ} (hn : 0 < n) :
    IsHomogeneousSteadyState p .localGrazing w n ↔
      2 * (p.m0 + p.mLoc) ≤ p.a ∧
        ((w = localSaddleWater p ∧ n = localSaddleDensity p) ∨
          (w = localNodeWater p ∧ n = localNodeDensity p)) := by
  have hp' := hp
  rw [DimensionlessParams.isPos_iff] at hp'
  rcases hp' with ⟨_, haPos, hm0, hmLoc, _, _, _, _⟩
  have hm : 0 < p.m0 + p.mLoc := by linarith
  have hm_ne : p.m0 + p.mLoc ≠ 0 := ne_of_gt hm
  have hden : 1 + n ^ 2 ≠ 0 := by positivity
  constructor
  · intro hss
    rw [isHomogeneousSteadyState_iff_bare_or_vegetated p .localGrazing (le_of_lt hn)] at hss
    rcases hss with ⟨_, hn0⟩ | ⟨_, hw_eq, hveg⟩
    · exact absurd hn0 (ne_of_gt hn)
    · rw [grazingResponse_local, hw_eq] at hveg
      have hquad : (p.m0 + p.mLoc) * (1 + n ^ 2) = p.a * n := by
        have hclear :
            (p.a / (1 + n ^ 2) * n - p.m0 - p.mLoc) * (1 + n ^ 2) = 0 := by
          rw [hveg, zero_mul]
        field_simp [hden] at hclear
        linarith
      have hsq_eq : (2 * (p.m0 + p.mLoc) * n - p.a) ^ 2 = p.a ^ 2 - 4 * (p.m0 + p.mLoc) ^ 2 := by
        nlinarith
      have hdisc : 0 ≤ p.a ^ 2 - 4 * (p.m0 + p.mLoc) ^ 2 := by
        rw [← hsq_eq]
        exact sq_nonneg _
      have ha_ge : 2 * (p.m0 + p.mLoc) ≤ p.a := by
        by_contra hlt
        push Not at hlt
        nlinarith
      set D := Real.sqrt (p.a ^ 2 - 4 * (p.m0 + p.mLoc) ^ 2)
      have hD_sq : D ^ 2 = p.a ^ 2 - 4 * (p.m0 + p.mLoc) ^ 2 := Real.sq_sqrt hdisc
      have hfactor :
          (2 * (p.m0 + p.mLoc) * n - p.a - D) * (2 * (p.m0 + p.mLoc) * n - p.a + D) = 0 := by
        calc
          (2 * (p.m0 + p.mLoc) * n - p.a - D) * (2 * (p.m0 + p.mLoc) * n - p.a + D)
              = (2 * (p.m0 + p.mLoc) * n - p.a) ^ 2 - D ^ 2 := by ring
          _ = 0 := by rw [hsq_eq, hD_sq, sub_self]
      refine ⟨ha_ge, ?_⟩
      rcases mul_eq_zero.mp hfactor with hplus | hminus
      · right
        have hn_eq : n = localNodeDensity p := by
          rw [localNodeDensity_def, eq_div_iff (by linarith)]
          linarith
        have hwN_hss := localNodeState_isHSS hp ha_ge
        rw [isHomogeneousSteadyState_iff_bare_or_vegetated p .localGrazing
          (le_of_lt (localNode_pos hp ha_ge).2)] at hwN_hss
        rcases hwN_hss with ⟨_, h0⟩ | ⟨_, hwN_eq, _⟩
        · exact absurd h0 (ne_of_gt (localNode_pos hp ha_ge).2)
        · refine ⟨?_, hn_eq⟩
          rw [hw_eq, hn_eq, hwN_eq]
      · left
        have hn_eq : n = localSaddleDensity p := by
          rw [localSaddleDensity_def, eq_div_iff (by linarith)]
          linarith
        have hwS_hss := localSaddleState_isHSS hp ha_ge
        rw [isHomogeneousSteadyState_iff_bare_or_vegetated p .localGrazing
          (le_of_lt (localSaddle_pos hp ha_ge).2)] at hwS_hss
        rcases hwS_hss with ⟨_, h0⟩ | ⟨_, hwS_eq, _⟩
        · exact absurd h0 (ne_of_gt (localSaddle_pos hp ha_ge).2)
        · refine ⟨?_, hn_eq⟩
          rw [hw_eq, hn_eq, hwS_eq]
  · rintro ⟨ha_ge, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact localSaddleState_isHSS hp ha_ge
    · exact localNodeState_isHSS hp ha_ge

/-- Under Type I grazing, when $a < 2(m_0 + m_{loc})$, no vegetated homogeneous steady state
exists and $(a, 0)$ is the unique non-negative homogeneous steady state. -/
theorem unique_HSS_typeI_of_low_precip {p : DimensionlessParams} (hp : p.IsPos)
    (ha : p.a < 2 * (p.m0 + p.mLoc)) {w n : ℝ} (hn : 0 ≤ n) :
    IsHomogeneousSteadyState p .localGrazing w n ↔ w = p.a ∧ n = 0 := by
  rw [isHomogeneousSteadyState_iff_bare_or_vegetated p .localGrazing hn]
  constructor
  · rintro (hb | ⟨hn_pos, hw_eq, hveg⟩)
    · exact hb
    · exfalso
      have hss : IsHomogeneousSteadyState p .localGrazing w n := by
        rw [isHomogeneousSteadyState_iff_bare_or_vegetated p .localGrazing hn]
        exact Or.inr ⟨hn_pos, hw_eq, hveg⟩
      have hge := ((isVegetatedHSS_typeI_iff hp hn_pos).mp hss).1
      linarith
  · exact Or.inl

/-! ### Type II: Sustained Holling Type II Grazing -/

/-- Evaluation of the Type II steady-state cubic polynomial
$P_{\mathrm{II}}(n) = m_0 n^3 + (m_0 K_{sus} - a + m_{sus}) n^2 + (m_0 - a K_{sus}) n +
(m_0 K_{sus} + m_{sus})$. -/
def sustainedCubicEval (p : DimensionlessParams) (n : ℝ) : ℝ :=
  p.m0 * n ^ 3 + (p.m0 * p.kSus - p.a + p.mSus) * n ^ 2 +
    (p.m0 - p.a * p.kSus) * n + (p.m0 * p.kSus + p.mSus)

/-- Definitional equation for `sustainedCubicEval`. -/
theorem sustainedCubicEval_def (p : DimensionlessParams) (n : ℝ) :
    sustainedCubicEval p n =
      p.m0 * n ^ 3 + (p.m0 * p.kSus - p.a + p.mSus) * n ^ 2 +
        (p.m0 - p.a * p.kSus) * n + (p.m0 * p.kSus + p.mSus) := by
  unfold sustainedCubicEval; rfl

/-- The Type II steady-state cubic polynomial in `ℝ[X]`. -/
noncomputable def sustainedCubicPoly (p : DimensionlessParams) : ℝ[X] :=
  Polynomial.C p.m0 * Polynomial.X ^ 3 +
    Polynomial.C (p.m0 * p.kSus - p.a + p.mSus) * Polynomial.X ^ 2 +
    Polynomial.C (p.m0 - p.a * p.kSus) * Polynomial.X +
    Polynomial.C (p.m0 * p.kSus + p.mSus)

/-- Definitional equation for `sustainedCubicPoly`. -/
theorem sustainedCubicPoly_def (p : DimensionlessParams) :
    sustainedCubicPoly p =
      Polynomial.C p.m0 * Polynomial.X ^ 3 +
        Polynomial.C (p.m0 * p.kSus - p.a + p.mSus) * Polynomial.X ^ 2 +
        Polynomial.C (p.m0 - p.a * p.kSus) * Polynomial.X +
        Polynomial.C (p.m0 * p.kSus + p.mSus) := by
  unfold sustainedCubicPoly; rfl

/-- Evaluating `sustainedCubicPoly p` at `n` agrees with `sustainedCubicEval p n`. -/
@[simp]
theorem sustainedCubicPoly_eval (p : DimensionlessParams) (n : ℝ) :
    Polynomial.eval n (sustainedCubicPoly p) = sustainedCubicEval p n := by
  simp [sustainedCubicPoly_def, sustainedCubicEval_def]

/-- Characterization of vegetated homogeneous steady states ($n > 0$) under Type II grazing:
$w = a / (1 + n^2)$ and $n$ is a root of the cubic polynomial `sustainedCubicEval p`. -/
theorem isVegetatedHSS_typeII_iff {p : DimensionlessParams} (hp : p.IsPos)
    {w n : ℝ} (hn : 0 < n) :
    IsHomogeneousSteadyState p .sustainedGrazing w n ↔
      w = p.a / (1 + n ^ 2) ∧ sustainedCubicEval p n = 0 := by
  have hp' := hp
  rw [DimensionlessParams.isPos_iff] at hp'
  rcases hp' with ⟨_, _, _, _, _, hkSus, _, _⟩
  have hden1 : 1 + n ^ 2 ≠ 0 := by positivity
  have hden2 : p.kSus + n ≠ 0 := by linarith
  have hprod_ne : (1 + n ^ 2) * (p.kSus + n) ≠ 0 := mul_ne_zero hden1 hden2
  rw [isHomogeneousSteadyState_iff_bare_or_vegetated p .sustainedGrazing (le_of_lt hn)]
  constructor
  · rintro (⟨_, hn0⟩ | ⟨_, hw_eq, hveg⟩)
    · exact absurd hn0 (ne_of_gt hn)
    · rw [grazingResponse_sustained, hw_eq] at hveg
      have hrel :
          (p.a / (1 + n ^ 2) * n - p.m0 - p.mSus / (p.kSus + n)) * ((1 + n ^ 2) * (p.kSus + n)) =
            -sustainedCubicEval p n := by
        rw [sustainedCubicEval_def]
        field_simp [hden1, hden2]
        ring
      rw [hveg, zero_mul] at hrel
      exact ⟨hw_eq, by linarith⟩
  · rintro ⟨hw_eq, hcub⟩
    right
    refine ⟨hn, hw_eq, ?_⟩
    rw [grazingResponse_sustained, hw_eq]
    have hrel :
        (p.a / (1 + n ^ 2) * n - p.m0 - p.mSus / (p.kSus + n)) * ((1 + n ^ 2) * (p.kSus + n)) =
          -sustainedCubicEval p n := by
      rw [sustainedCubicEval_def]
      field_simp [hden1, hden2]
      ring
    rw [hcub, neg_zero] at hrel
    exact (mul_eq_zero.mp hrel).resolve_right hprod_ne

/-- Under Type II grazing, when $a < \min(m_0 K_{sus} + m_{sus}, m_0 / K_{sus})$, all four
coefficients of `sustainedCubicPoly p` are strictly positive, `sustainedCubicEval p n > 0` for
all $n \ge 0$, and $(a, 0)$ is the unique non-negative homogeneous steady state. -/
theorem no_vegetatedHSS_typeII_of_low_precip {p : DimensionlessParams} (hp : p.IsPos)
    (ha : p.a < min (p.m0 * p.kSus + p.mSus) (p.m0 / p.kSus)) :
    (0 < p.m0 ∧ 0 < p.m0 * p.kSus - p.a + p.mSus ∧
      0 < p.m0 - p.a * p.kSus ∧ 0 < p.m0 * p.kSus + p.mSus) ∧
      (∀ n : ℝ, 0 ≤ n → 0 < sustainedCubicEval p n) ∧
      (∀ w n : ℝ, 0 ≤ n →
        (IsHomogeneousSteadyState p .sustainedGrazing w n ↔ w = p.a ∧ n = 0)) := by
  have hp' := hp
  rw [DimensionlessParams.isPos_iff] at hp'
  rcases hp' with ⟨_, _, hm0, _, hmSus, hkSus, _, _⟩
  obtain ⟨ha1, ha2⟩ := lt_min_iff.mp ha
  have hc2 : 0 < p.m0 * p.kSus - p.a + p.mSus := by linarith
  have hc3 : 0 < p.m0 - p.a * p.kSus := by
    have hmul : p.a * p.kSus < p.m0 := (lt_div_iff₀ hkSus).mp ha2
    linarith
  have hc4 : 0 < p.m0 * p.kSus + p.mSus := by positivity
  have heval_pos : ∀ n : ℝ, 0 ≤ n → 0 < sustainedCubicEval p n := by
    intro n hn
    rw [sustainedCubicEval_def]
    have ht1 : 0 ≤ p.m0 * n ^ 3 := by positivity
    have ht2 : 0 ≤ (p.m0 * p.kSus - p.a + p.mSus) * n ^ 2 := by positivity
    have ht3 : 0 ≤ (p.m0 - p.a * p.kSus) * n := by positivity
    linarith
  refine ⟨⟨hm0, hc2, hc3, hc4⟩, heval_pos, ?_⟩
  intro w n hn
  rw [isHomogeneousSteadyState_iff_bare_or_vegetated p .sustainedGrazing hn]
  constructor
  · rintro (hb | ⟨hn_pos, hw_eq, hveg⟩)
    · exact hb
    · exfalso
      have hss : IsHomogeneousSteadyState p .sustainedGrazing w n := by
        rw [isHomogeneousSteadyState_iff_bare_or_vegetated p .sustainedGrazing hn]
        exact Or.inr ⟨hn_pos, hw_eq, hveg⟩
      have hzero := ((isVegetatedHSS_typeII_iff hp hn_pos).mp hss).2
      linarith [heval_pos n hn]
  · exact Or.inl

/-- Under Type II grazing, for sufficiently large precipitation $a > 2(m_0 + m_{sus} / K_{sus})$,
there exist at least two distinct vegetated homogeneous steady states $(w_1, n_1)$ and $(w_2, n_2)$
with $0 < n_1 < 1 < n_2$. -/
theorem exists_two_vegetatedHSS_typeII_of_large_precip {p : DimensionlessParams} (hp : p.IsPos)
    (ha : 2 * (p.m0 + p.mSus / p.kSus) < p.a) :
    ∃ w₁ n₁ w₂ n₂ : ℝ,
      0 < n₁ ∧ n₁ < 1 ∧ 1 < n₂ ∧
      IsHomogeneousSteadyState p .sustainedGrazing w₁ n₁ ∧
      IsHomogeneousSteadyState p .sustainedGrazing w₂ n₂ := by
  have hp' := hp
  rw [DimensionlessParams.isPos_iff] at hp'
  rcases hp' with ⟨_, haPos, hm0, _, hmSus, hkSus, _, _⟩
  have h0_pos : 0 < sustainedCubicEval p 0 := by
    rw [sustainedCubicEval_def]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    positivity
  have h1_neg : sustainedCubicEval p 1 < 0 := by
    rw [sustainedCubicEval_def]
    simp only [one_pow, mul_one]
    have ha2m0 : 2 * p.m0 < p.a := by
      have : 0 < p.mSus / p.kSus := div_pos hmSus hkSus
      linarith
    have hmul : 2 * (p.m0 + p.mSus / p.kSus) * p.kSus < p.a * p.kSus :=
      mul_lt_mul_of_pos_right ha hkSus
    have hcancel : 2 * (p.m0 + p.mSus / p.kSus) * p.kSus = 2 * p.m0 * p.kSus + 2 * p.mSus := by
      field_simp [ne_of_gt hkSus]
    linarith
  set N : ℝ := p.a / p.m0 + 1
  have hN_gt_one : 1 < N := by
    have : 0 < p.a / p.m0 := div_pos haPos hm0
    linarith
  have hm0N : p.m0 * N = p.a + p.m0 := by
    dsimp [N]
    field_simp [ne_of_gt hm0]
  have hN_pos : 0 < sustainedCubicEval p N := by
    rw [sustainedCubicEval_def]
    have hid :
        p.m0 * N ^ 3 + (p.m0 * p.kSus - p.a + p.mSus) * N ^ 2 +
          (p.m0 - p.a * p.kSus) * N + (p.m0 * p.kSus + p.mSus) =
        (p.m0 * N - p.a) * N ^ 2 + p.mSus * N ^ 2 +
          p.kSus * (p.m0 * N - p.a) * N + p.m0 * N + p.m0 * p.kSus + p.mSus := by
      ring
    rw [hid, hm0N]
    have hsub : p.a + p.m0 - p.a = p.m0 := by ring
    rw [hsub]
    positivity
  have hcont : Continuous (sustainedCubicEval p) := by
    have heq : sustainedCubicEval p = fun x ↦ Polynomial.eval x (sustainedCubicPoly p) := by
      ext x; simp
    rw [heq]
    exact (sustainedCubicPoly p).continuous
  obtain ⟨n₁, hn₁_mem, hn₁_zero⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn
      ⟨le_of_lt h1_neg, le_of_lt h0_pos⟩
  obtain ⟨n₂, hn₂_mem, hn₂_zero⟩ :=
    intermediate_value_Icc (le_of_lt hN_gt_one) hcont.continuousOn
      ⟨le_of_lt h1_neg, le_of_lt hN_pos⟩
  have hn₁_pos : 0 < n₁ := by
    rcases eq_or_lt_of_le hn₁_mem.1 with rfl | hgt
    · linarith
    · exact hgt
  have hn₁_lt_one : n₁ < 1 := by
    rcases lt_or_eq_of_le hn₁_mem.2 with hlt | rfl
    · exact hlt
    · linarith
  have hone_lt_n₂ : 1 < n₂ := by
    rcases eq_or_lt_of_le hn₂_mem.1 with h1 | hgt
    · rw [← h1] at hn₂_zero
      linarith
    · exact hgt
  refine ⟨p.a / (1 + n₁ ^ 2), n₁, p.a / (1 + n₂ ^ 2), n₂, hn₁_pos, hn₁_lt_one, hone_lt_n₂, ?_, ?_⟩
  · exact (isVegetatedHSS_typeII_iff hp hn₁_pos).mpr ⟨rfl, hn₁_zero⟩
  · exact (isVegetatedHSS_typeII_iff hp (by linarith)).mpr ⟨rfl, hn₂_zero⟩

/-! ### Type III: Natural Holling Type III Grazing -/

/-- Evaluation of the Type III steady-state quartic polynomial
$P_{\mathrm{III}}(n) = m_0 n^4 + (m_{nat} - a) n^3 + (K_{nat}^2 + 1) m_0 n^2 +
(m_{nat} - a K_{nat}^2) n + m_0 K_{nat}^2$. -/
def naturalQuarticEval (p : DimensionlessParams) (n : ℝ) : ℝ :=
  p.m0 * n ^ 4 + (p.mNat - p.a) * n ^ 3 + (p.kNat ^ 2 + 1) * p.m0 * n ^ 2 +
    (p.mNat - p.a * p.kNat ^ 2) * n + p.m0 * p.kNat ^ 2

/-- Definitional equation for `naturalQuarticEval`. -/
theorem naturalQuarticEval_def (p : DimensionlessParams) (n : ℝ) :
    naturalQuarticEval p n =
      p.m0 * n ^ 4 + (p.mNat - p.a) * n ^ 3 + (p.kNat ^ 2 + 1) * p.m0 * n ^ 2 +
        (p.mNat - p.a * p.kNat ^ 2) * n + p.m0 * p.kNat ^ 2 := by
  unfold naturalQuarticEval; rfl

/-- The Type III steady-state quartic polynomial in `ℝ[X]`. -/
noncomputable def naturalQuarticPoly (p : DimensionlessParams) : ℝ[X] :=
  Polynomial.C p.m0 * Polynomial.X ^ 4 +
    Polynomial.C (p.mNat - p.a) * Polynomial.X ^ 3 +
    Polynomial.C ((p.kNat ^ 2 + 1) * p.m0) * Polynomial.X ^ 2 +
    Polynomial.C (p.mNat - p.a * p.kNat ^ 2) * Polynomial.X +
    Polynomial.C (p.m0 * p.kNat ^ 2)

/-- Definitional equation for `naturalQuarticPoly`. -/
theorem naturalQuarticPoly_def (p : DimensionlessParams) :
    naturalQuarticPoly p =
      Polynomial.C p.m0 * Polynomial.X ^ 4 +
        Polynomial.C (p.mNat - p.a) * Polynomial.X ^ 3 +
        Polynomial.C ((p.kNat ^ 2 + 1) * p.m0) * Polynomial.X ^ 2 +
        Polynomial.C (p.mNat - p.a * p.kNat ^ 2) * Polynomial.X +
        Polynomial.C (p.m0 * p.kNat ^ 2) := by
  unfold naturalQuarticPoly; rfl

/-- Evaluating `naturalQuarticPoly p` at `n` agrees with `naturalQuarticEval p n`. -/
@[simp]
theorem naturalQuarticPoly_eval (p : DimensionlessParams) (n : ℝ) :
    Polynomial.eval n (naturalQuarticPoly p) = naturalQuarticEval p n := by
  simp [naturalQuarticPoly_def, naturalQuarticEval_def]

/-- Characterization of vegetated homogeneous steady states ($n > 0$) under Type III grazing:
$w = a / (1 + n^2)$ and $n$ is a root of the quartic polynomial `naturalQuarticEval p`. -/
theorem isVegetatedHSS_typeIII_iff (p : DimensionlessParams) {w n : ℝ} (hn : 0 < n) :
    IsHomogeneousSteadyState p .naturalGrazing w n ↔
      w = p.a / (1 + n ^ 2) ∧ naturalQuarticEval p n = 0 := by
  have hden1 : 1 + n ^ 2 ≠ 0 := by positivity
  have hden2 : p.kNat ^ 2 + n ^ 2 ≠ 0 := by positivity
  have hprod_ne : (1 + n ^ 2) * (p.kNat ^ 2 + n ^ 2) ≠ 0 := mul_ne_zero hden1 hden2
  rw [isHomogeneousSteadyState_iff_bare_or_vegetated p .naturalGrazing (le_of_lt hn)]
  constructor
  · rintro (⟨_, hn0⟩ | ⟨_, hw_eq, hveg⟩)
    · exact absurd hn0 (ne_of_gt hn)
    · rw [grazingResponse_natural, hw_eq] at hveg
      have hrel :
          (p.a / (1 + n ^ 2) * n - p.m0 - p.mNat * n / (p.kNat ^ 2 + n ^ 2)) *
              ((1 + n ^ 2) * (p.kNat ^ 2 + n ^ 2)) =
            -naturalQuarticEval p n := by
        rw [naturalQuarticEval_def]
        field_simp [hden1, hden2]
        ring
      rw [hveg, zero_mul] at hrel
      exact ⟨hw_eq, by linarith⟩
  · rintro ⟨hw_eq, hquart⟩
    right
    refine ⟨hn, hw_eq, ?_⟩
    rw [grazingResponse_natural, hw_eq]
    have hrel :
        (p.a / (1 + n ^ 2) * n - p.m0 - p.mNat * n / (p.kNat ^ 2 + n ^ 2)) *
            ((1 + n ^ 2) * (p.kNat ^ 2 + n ^ 2)) =
          -naturalQuarticEval p n := by
      rw [naturalQuarticEval_def]
      field_simp [hden1, hden2]
      ring
    rw [hquart, neg_zero] at hrel
    exact (mul_eq_zero.mp hrel).resolve_right hprod_ne

/-- Under Type III grazing, when $a < \min(m_{nat}, m_{nat} / K_{nat}^2)$, all five coefficients
of `naturalQuarticPoly p` are strictly positive, `naturalQuarticEval p n > 0` for all $n \ge 0$,
and $(a, 0)$ is the unique non-negative homogeneous steady state. -/
theorem no_vegetatedHSS_typeIII_of_low_precip {p : DimensionlessParams} (hp : p.IsPos)
    (ha : p.a < min p.mNat (p.mNat / p.kNat ^ 2)) :
    (0 < p.m0 ∧ 0 < p.mNat - p.a ∧ 0 < (p.kNat ^ 2 + 1) * p.m0 ∧
      0 < p.mNat - p.a * p.kNat ^ 2 ∧ 0 < p.m0 * p.kNat ^ 2) ∧
      (∀ n : ℝ, 0 ≤ n → 0 < naturalQuarticEval p n) ∧
      (∀ w n : ℝ, 0 ≤ n →
        (IsHomogeneousSteadyState p .naturalGrazing w n ↔ w = p.a ∧ n = 0)) := by
  have hp' := hp
  rw [DimensionlessParams.isPos_iff] at hp'
  rcases hp' with ⟨_, _, hm0, _, _, _, hmNat, hkNat⟩
  obtain ⟨ha1, ha2⟩ := lt_min_iff.mp ha
  have hkNat_sq : 0 < p.kNat ^ 2 := sq_pos_of_pos hkNat
  have hc2 : 0 < p.mNat - p.a := sub_pos.mpr ha1
  have hc3 : 0 < (p.kNat ^ 2 + 1) * p.m0 := by positivity
  have hc4 : 0 < p.mNat - p.a * p.kNat ^ 2 := by
    have hmul : p.a * p.kNat ^ 2 < p.mNat := (lt_div_iff₀ hkNat_sq).mp ha2
    linarith
  have hc5 : 0 < p.m0 * p.kNat ^ 2 := by positivity
  have heval_pos : ∀ n : ℝ, 0 ≤ n → 0 < naturalQuarticEval p n := by
    intro n hn
    rw [naturalQuarticEval_def]
    have ht1 : 0 ≤ p.m0 * n ^ 4 := by positivity
    have ht2 : 0 ≤ (p.mNat - p.a) * n ^ 3 := by positivity
    have ht3 : 0 ≤ (p.kNat ^ 2 + 1) * p.m0 * n ^ 2 := by positivity
    have ht4 : 0 ≤ (p.mNat - p.a * p.kNat ^ 2) * n := by positivity
    linarith
  refine ⟨⟨hm0, hc2, hc3, hc4, hc5⟩, heval_pos, ?_⟩
  intro w n hn
  rw [isHomogeneousSteadyState_iff_bare_or_vegetated p .naturalGrazing hn]
  constructor
  · rintro (hb | ⟨hn_pos, hw_eq, hveg⟩)
    · exact hb
    · exfalso
      have hss : IsHomogeneousSteadyState p .naturalGrazing w n := by
        rw [isHomogeneousSteadyState_iff_bare_or_vegetated p .naturalGrazing hn]
        exact Or.inr ⟨hn_pos, hw_eq, hveg⟩
      have hzero := ((isVegetatedHSS_typeIII_iff p hn_pos).mp hss).2
      linarith [heval_pos n hn]
  · exact Or.inl

/-- Under Type III grazing, for sufficiently large precipitation $a > 2(m_0 + m_{nat})$, there
exist at least two distinct vegetated homogeneous steady states $(w_1, n_1)$ and $(w_2, n_2)$
with $0 < n_1 < 1 < n_2$. -/
theorem exists_two_vegetatedHSS_typeIII_of_large_precip {p : DimensionlessParams} (hp : p.IsPos)
    (ha : 2 * (p.m0 + p.mNat) < p.a) :
    ∃ w₁ n₁ w₂ n₂ : ℝ,
      0 < n₁ ∧ n₁ < 1 ∧ 1 < n₂ ∧
      IsHomogeneousSteadyState p .naturalGrazing w₁ n₁ ∧
      IsHomogeneousSteadyState p .naturalGrazing w₂ n₂ := by
  have hp' := hp
  rw [DimensionlessParams.isPos_iff] at hp'
  rcases hp' with ⟨_, haPos, hm0, _, _, _, hmNat, hkNat⟩
  have h0_pos : 0 < naturalQuarticEval p 0 := by
    rw [naturalQuarticEval_def]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    positivity
  have h1_neg : naturalQuarticEval p 1 < 0 := by
    rw [naturalQuarticEval_def]
    have hk_sq : 0 ≤ p.kNat ^ 2 := sq_nonneg _
    nlinarith
  set N : ℝ := p.a / p.m0 + 1
  have hN_gt_one : 1 < N := by
    have : 0 < p.a / p.m0 := div_pos haPos hm0
    linarith
  have hm0N : p.m0 * N = p.a + p.m0 := by
    dsimp [N]
    field_simp [ne_of_gt hm0]
  have hN_pos : 0 < naturalQuarticEval p N := by
    rw [naturalQuarticEval_def]
    have hid :
        p.m0 * N ^ 4 + (p.mNat - p.a) * N ^ 3 + (p.kNat ^ 2 + 1) * p.m0 * N ^ 2 +
          (p.mNat - p.a * p.kNat ^ 2) * N + p.m0 * p.kNat ^ 2 =
        (p.m0 * N - p.a) * N ^ 3 + p.mNat * N ^ 3 + p.m0 * N ^ 2 +
          p.kNat ^ 2 * (p.m0 * N - p.a) * N + p.mNat * N + p.m0 * p.kNat ^ 2 := by
      ring
    rw [hid, hm0N]
    have hsub : p.a + p.m0 - p.a = p.m0 := by ring
    rw [hsub]
    positivity
  have hcont : Continuous (naturalQuarticEval p) := by
    have heq : naturalQuarticEval p = fun x ↦ Polynomial.eval x (naturalQuarticPoly p) := by
      ext x; simp
    rw [heq]
    exact (naturalQuarticPoly p).continuous
  obtain ⟨n₁, hn₁_mem, hn₁_zero⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn
      ⟨le_of_lt h1_neg, le_of_lt h0_pos⟩
  obtain ⟨n₂, hn₂_mem, hn₂_zero⟩ :=
    intermediate_value_Icc (le_of_lt hN_gt_one) hcont.continuousOn
      ⟨le_of_lt h1_neg, le_of_lt hN_pos⟩
  have hn₁_pos : 0 < n₁ := by
    rcases eq_or_lt_of_le hn₁_mem.1 with rfl | hgt
    · linarith
    · exact hgt
  have hn₁_lt_one : n₁ < 1 := by
    rcases lt_or_eq_of_le hn₁_mem.2 with hlt | rfl
    · exact hlt
    · linarith
  have hone_lt_n₂ : 1 < n₂ := by
    rcases eq_or_lt_of_le hn₂_mem.1 with h1 | hgt
    · rw [← h1] at hn₂_zero
      linarith
    · exact hgt
  refine ⟨p.a / (1 + n₁ ^ 2), n₁, p.a / (1 + n₂ ^ 2), n₂, hn₁_pos, hn₁_lt_one, hone_lt_n₂, ?_, ?_⟩
  · exact (isVegetatedHSS_typeIII_iff p hn₁_pos).mpr ⟨rfl, hn₁_zero⟩
  · exact (isVegetatedHSS_typeIII_iff p (by linarith)).mpr ⟨rfl, hn₂_zero⟩

end Papers.arxiv_2206_06691
