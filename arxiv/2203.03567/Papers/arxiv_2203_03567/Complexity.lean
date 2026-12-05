module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Flores-Velazco, "Improved Search
   of Relevant Points for Nearest-Neighbor Classification", arXiv:2203.03567,
   https://arxiv.org/abs/2203.03567. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2203_03567.Algorithm
public import Papers.arxiv_2203_03567.Connectivity
public import Papers.arxiv_2203_03567.Defs
public import Papers.arxiv_2203_03567.Inversion

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Complexity Analysis: Theorems 1 and 2 (`thm:main`, `thm:main:best`)

Establishes the unconditional per-call size bounds, the deterministic worst-case `𝒪(n k^2)`
complexity bound of **Theorem 1** (`thm:main`, `main.tex:414-423`), the randomized Las Vegas
expected-time bounds of **Theorem 2** (`thm:main:best`, `main.tex:425-435`) for $d = 3$ and
constant $d > 3$, and an explicit asymptotic family proving that the literal $d > 3$ formula in
Theorem 2 requires the additive linear-per-call scan term when $k = O(1)$ and $n \to \infty$:

* `Papers.arxiv_2203_03567.card_borderSearchVisited_le`,
  `Papers.arxiv_2203_03567.card_invertedSet_le`,
  `Papers.arxiv_2203_03567.card_extremePoints_invertedSet_le`,
  `Papers.arxiv_2203_03567.two_le_card_borderPoints_of_nonMonochromatic`: unconditional call
  count `≤ k + 1`, per-call input size `≤ n`, and per-call output size `≤ k + 1`.
* `Papers.arxiv_2203_03567.borderSearchCost`: deterministic total work of Algorithm 2 given an
  extreme-point subroutine cost function `extCost : ℕ → ℕ → ℝ`.
* `Papers.arxiv_2203_03567.thm_main`: **Theorem 1** (`thm:main`): exact border-point recovery
  plus $\mathcal{O}(n k^2)$ total time when each extreme-point call runs in $\mathcal{O}(m h)$ time.
* `Papers.arxiv_2203_03567.thm_main_best_dim3`: **Theorem 2 ($d = 3$)** (`thm:main:best`):
  exact border-point recovery plus $\mathcal{O}(n k \log k)$ randomized expected time leveraging
  Chan's $\mathcal{O}(m \log h)$ 3D extreme-point subroutine.
* `Papers.arxiv_2203_03567.thm_main_best_highDim`,
  `Papers.arxiv_2203_03567.thm_main_best_highDim_largeK`: **Theorem 2 ($d > 3$)**
  (`thm:main:best`): sharp repaired $\mathcal{O}(k (n + (n k)^{1 - 1/(\lfloor d/2 \rfloor + 1)})
  (\log n)^c)$ expected time for all non-monochromatic instances, and the paper's exact
  $\mathcal{O}(k (n k)^{1 - 1/(\lfloor d/2 \rfloor + 1)} (\log n)^c)$ bound in the regime
  $n \le k^{\lfloor d/2 \rfloor}$.
* `Papers.arxiv_2203_03567.thm_main_best_requires_linear_term`: compiling asymptotic witness in
  every dimension $d > 3$ with $|P_n| = n$, $k = 2$, and at least $n$ inversions performed by
  Algorithm 2, showing that $k (n k)^{1 - 1/(\lfloor d/2 \rfloor + 1)} (\log n)^c = o(n)$ as
  $n \to \infty$.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace Papers.arxiv_2203_03567

section StructuralSizeBounds

variable {d : ℕ} {C : Type*}

/-- Algorithm 2 invokes the inversion method on at most `k + 1` points (the seed `s` plus every
border point in `K = borderPoints P l`). -/
theorem card_borderSearchVisited_le {P : Finset (Point d)} {l : Point d → C}
    {s : Point d} (hsP : s ∈ P) :
    (borderSearchVisited P l s).card ≤ (borderPoints P l).card + 1 := by
  classical
  rw [borderSearchVisited_eq, thm_main_correctness hsP]
  exact Finset.card_insert_le s (borderPoints P l)

/-- When the seed `s` is already a border point, Algorithm 2 calls the inversion method exactly
`k = (borderPoints P l).card` times. -/
theorem card_borderSearchVisited_eq_of_mem {P : Finset (Point d)} {l : Point d → C}
    {s : Point d} (hsK : s ∈ borderPoints P l) :
    (borderSearchVisited P l s).card = (borderPoints P l).card := by
  classical
  have hsP : s ∈ P := borderPoints_subset hsK
  rw [borderSearchVisited_eq, thm_main_correctness hsP, Finset.insert_eq_of_mem hsK]

/-- For every `p ∈ P`, the inverted point set `S_p` has cardinality at least `1` and at most
`n = P.card`. -/
theorem one_le_card_invertedSet (P : Finset (Point d)) (l : Point d → C) (p : Point d) (R : ℝ) :
    1 ≤ (invertedSet P l p R).card := by
  exact Finset.card_pos.mpr ⟨p, mem_invertedSet_iff.mpr (Or.inl rfl)⟩

/-- For every `p ∈ P`, the inverted point set `S_p` has cardinality at most `n = P.card`. -/
theorem card_invertedSet_le {P : Finset (Point d)} {l : Point d → C}
    {p : Point d} (hpP : p ∈ P) (R : ℝ) :
    (invertedSet P l p R).card ≤ P.card := by
  classical
  have hsub : otherClassSubset P l p ⊆ P.erase p := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨ne_of_mem_otherClassSubset hx, (mem_otherClassSubset_iff.mp hx).1⟩
  have h1 : (invertedSet P l p R).card ≤
      ((otherClassSubset P l p).image (EuclideanGeometry.inversion p R)).card + 1 := by
    have heq : invertedSet P l p R =
        insert p ((otherClassSubset P l p).image (EuclideanGeometry.inversion p R)) := by
      ext z
      rw [mem_invertedSet_iff, Finset.mem_insert, Finset.mem_image]
    rw [heq]
    exact Finset.card_insert_le _ _
  have h2 : ((otherClassSubset P l p).image (EuclideanGeometry.inversion p R)).card ≤
      (otherClassSubset P l p).card := Finset.card_image_le
  have h3 : (otherClassSubset P l p).card ≤ (P.erase p).card := Finset.card_le_card hsub
  have h4 : (P.erase p).card + 1 = P.card := Finset.card_erase_add_one hpP
  omega

/-- By Lemma 1, for every `p ∈ P` and `R ≠ 0`, the number of extreme points of `S_p` is at most
`k + 1` (at most `k` border points in `E_p` plus possibly `p` itself). -/
theorem card_extremePoints_invertedSet_le {P : Finset (Point d)} {l : Point d → C}
    {p : Point d} (hpP : p ∈ P) {R : ℝ} (hR : R ≠ 0) :
    (extremePointsFinset (invertedSet P l p R)).card ≤ (borderPoints P l).card + 1 := by
  classical
  have hsub : extremePointsFinset (invertedSet P l p R) ⊆
      insert p ((borderPoints P l).image (EuclideanGeometry.inversion p R)) := by
    intro z hz
    have hzExt : z ∈ (convexHull ℝ (invertedSet P l p R : Set (Point d))).extremePoints ℝ :=
      mem_extremePointsFinset_iff.mp hz
    have hzS : z ∈ invertedSet P l p R :=
      Finset.mem_coe.mp (extremePoints_convexHull_subset hzExt)
    rcases mem_invertedSet_iff.mp hzS with rfl | ⟨q, hqO, rfl⟩
    · exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_image_of_mem
      have hqE : q ∈ inversionNeighbors P l p R :=
        mem_inversionNeighbors_iff_extreme.mpr ⟨hqO, hzExt⟩
      exact mem_borderPoints_iff.mpr (lemma_seed hpP hR hqE)
  calc
    (extremePointsFinset (invertedSet P l p R)).card
        ≤ (insert p ((borderPoints P l).image (EuclideanGeometry.inversion p R))).card :=
      Finset.card_le_card hsub
    _ ≤ ((borderPoints P l).image (EuclideanGeometry.inversion p R)).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ (borderPoints P l).card + 1 := Nat.add_le_add_right Finset.card_image_le 1

/-- Every inverted set `S_p` has at least one extreme point. -/
theorem one_le_card_extremePoints_invertedSet (P : Finset (Point d)) (l : Point d → C)
    (p : Point d) {R : ℝ} (hR : R ≠ 0) :
    1 ≤ (extremePointsFinset (invertedSet P l p R)).card := by
  by_cases hO : (otherClassSubset P l p).Nonempty
  · obtain ⟨q, hqO, hqmin⟩ := (otherClassSubset P l p).exists_min_image (fun x ↦ dist p x) hO
    have hq_enemy : q ∈ nearestEnemies P l (l p) p := by
      rw [mem_nearestEnemies_iff]
      obtain ⟨hqP, hqne⟩ := mem_otherClassSubset_iff.mp hqO
      exact ⟨hqP, hqne, fun x hxP hxne ↦ hqmin x (mem_otherClassSubset_iff.mpr ⟨hxP, hxne⟩)⟩
    have hqE : q ∈ inversionNeighbors P l p R := nearestEnemy_mem_inversionNeighbors hR hq_enemy
    have hz : EuclideanGeometry.inversion p R q ∈ extremePointsFinset (invertedSet P l p R) :=
      mem_extremePointsFinset_iff.mpr (mem_inversionNeighbors_iff_extreme.mp hqE).2
    exact Finset.card_pos.mpr ⟨_, hz⟩
  · have hS_eq : invertedSet P l p R = {p} := by
      ext z
      rw [mem_invertedSet_iff, Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨x, hxO, _⟩)
        · rfl
        · exact (hO ⟨x, hxO⟩).elim
      · intro rfl; exact Or.inl rfl
    have hp_ext : p ∈ extremePointsFinset (invertedSet P l p R) := by
      rw [mem_extremePointsFinset_iff, hS_eq]
      simp [convexHull_singleton, extremePoints_singleton]
    exact Finset.card_pos.mpr ⟨p, hp_ext⟩

/-- Every non-monochromatic training set has at least `2` border points (both endpoints of at
least one bichromatic Voronoi wall). -/
theorem two_le_card_borderPoints_of_nonMonochromatic {P : Finset (Point d)} {l : Point d → C}
    (hnm : NonMonochromatic P l) :
    2 ≤ (borderPoints P l).card := by
  obtain ⟨a, haK⟩ := borderPoints_nonempty hnm
  obtain ⟨b, hw⟩ := isBorderPoint_iff.mp (mem_borderPoints_iff.mp haK)
  have hbK : b ∈ borderPoints P l := mem_borderPoints_iff.mpr hw.isBorderPoint_right
  have hab : a ≠ b := (isVoronoiWallPair_iff.mp (isBichromaticWallPair_iff.mp hw).1).2.2.1
  have hsub : ({a, b} : Finset (Point d)) ⊆ borderPoints P l := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxb
    · exact haK
    · exact (Finset.mem_singleton.mp hxb) ▸ hbK
  calc
    2 = ({a, b} : Finset (Point d)).card := (Finset.card_pair hab).symm
    _ ≤ (borderPoints P l).card := Finset.card_le_card hsub

/-- Every non-monochromatic training set has at least `2` training points. -/
theorem two_le_card_of_nonMonochromatic {P : Finset (Point d)} {l : Point d → C}
    (hnm : NonMonochromatic P l) : 2 ≤ P.card :=
  (two_le_card_borderPoints_of_nonMonochromatic hnm).trans (Finset.card_le_card borderPoints_subset)

end StructuralSizeBounds

section TimeComplexity

variable {d : ℕ} {C : Type*}

/-- Total deterministic work of Algorithm 2 parameterized by the time cost `extCost m h` of the
extreme-point subroutine on a set of `m` points with `h` extreme points: each visited point
`p ∈ borderSearchVisited P l s` performs a linear scan/inversion of `P` (cost `P.card`) plus one
extreme-point call on `S_p` (input size `(invertedSet P l p 1).card`, output size
`(extremePointsFinset (invertedSet P l p 1)).card`). -/
@[expose] noncomputable def borderSearchCost (extCost : ℕ → ℕ → ℝ) (P : Finset (Point d))
    (l : Point d → C) (s : Point d) : ℝ :=
  ∑ p ∈ borderSearchVisited P l s,
    ((P.card : ℝ) +
      extCost (invertedSet P l p 1).card (extremePointsFinset (invertedSet P l p 1)).card)

/-- **Theorem 1 (All-`k` version)**: for any training set `(P, l)` with `s ∈ P` (including
monochromatic sets with `k = 0`), if the extreme-point subroutine satisfies
`extCost m h ≤ c₀ * m * h` (`0 ≤ c₀`), Algorithm 2 finds `borderPoints P l` in time at most
`(c₀ + 1) * n * (k + 1) ^ 2`. -/
theorem thm_main_all_k {extCost : ℕ → ℕ → ℝ} {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hext : ∀ m h : ℕ, 1 ≤ m → 1 ≤ h → extCost m h ≤ c₀ * (m : ℝ) * (h : ℝ))
    {P : Finset (Point d)} {l : Point d → C} {s : Point d} (hsP : s ∈ P) :
    borderSearch P l s = borderPoints P l ∧
      borderSearchCost extCost P l s ≤
        (c₀ + 1) * (P.card : ℝ) * (((borderPoints P l).card : ℝ) + 1) ^ 2 := by
  refine ⟨thm_main_correctness hsP, ?_⟩
  have hvis_sub : borderSearchVisited P l s ⊆ P := by
    rw [borderSearchVisited_eq, thm_main_correctness hsP]
    exact Finset.insert_subset hsP borderPoints_subset
  have hterm : ∀ p ∈ borderSearchVisited P l s,
      (P.card : ℝ) +
        extCost (invertedSet P l p 1).card (extremePointsFinset (invertedSet P l p 1)).card ≤
        (c₀ + 1) * (P.card : ℝ) * (((borderPoints P l).card : ℝ) + 1) := by
    intro p hp
    have hpP : p ∈ P := hvis_sub hp
    have hm1 : 1 ≤ (invertedSet P l p 1).card := one_le_card_invertedSet P l p 1
    have hh1 : 1 ≤ (extremePointsFinset (invertedSet P l p 1)).card :=
      one_le_card_extremePoints_invertedSet P l p one_ne_zero
    have hm_le : ((invertedSet P l p 1).card : ℝ) ≤ (P.card : ℝ) := by
      exact_mod_cast card_invertedSet_le hpP 1
    have hh_le : ((extremePointsFinset (invertedSet P l p 1)).card : ℝ) ≤
        ((borderPoints P l).card : ℝ) + 1 := by
      exact_mod_cast card_extremePoints_invertedSet_le hpP one_ne_zero
    have hcall := hext _ _ hm1 hh1
    have hmul_le : c₀ * ((invertedSet P l p 1).card : ℝ) *
        ((extremePointsFinset (invertedSet P l p 1)).card : ℝ) ≤
        c₀ * (P.card : ℝ) * (((borderPoints P l).card : ℝ) + 1) := by
      have hm0 : (0 : ℝ) ≤ (invertedSet P l p 1).card := Nat.cast_nonneg _
      have hh0 : (0 : ℝ) ≤ (extremePointsFinset (invertedSet P l p 1)).card := Nat.cast_nonneg _
      have hP0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
      have h1 : c₀ * ((invertedSet P l p 1).card : ℝ) ≤ c₀ * (P.card : ℝ) :=
        mul_le_mul_of_nonneg_left hm_le hc₀
      exact mul_le_mul h1 hh_le hh0 (mul_nonneg hc₀ hP0)
    have hP0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    have hk0 : (0 : ℝ) ≤ (borderPoints P l).card := Nat.cast_nonneg _
    nlinarith
  have hvis_card : ((borderSearchVisited P l s).card : ℝ) ≤
      ((borderPoints P l).card : ℝ) + 1 := by
    exact_mod_cast card_borderSearchVisited_le hsP
  calc
    borderSearchCost extCost P l s
        ≤ ∑ _p ∈ borderSearchVisited P l s,
            (c₀ + 1) * (P.card : ℝ) * (((borderPoints P l).card : ℝ) + 1) :=
      Finset.sum_le_sum hterm
    _ = ((borderSearchVisited P l s).card : ℝ) *
          ((c₀ + 1) * (P.card : ℝ) * (((borderPoints P l).card : ℝ) + 1)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((borderPoints P l).card : ℝ) + 1) *
          ((c₀ + 1) * (P.card : ℝ) * (((borderPoints P l).card : ℝ) + 1)) := by
      refine mul_le_mul_of_nonneg_right hvis_card ?_
      positivity
    _ = (c₀ + 1) * (P.card : ℝ) * (((borderPoints P l).card : ℝ) + 1) ^ 2 := by ring

/-- **Theorem 1** (`thm:main`, `arXiv:2203.03567` `main.tex:414-423`):
For any non-monochromatic training set `(P, l)` with `n = P.card` points,
`k = (borderPoints P l).card` border points, and any seed `s ∈ P`, Algorithm 2 selects every
border point of `P` in `𝒪(n k^2)` time (explicitly `≤ (4 * c₀ + 4) * n * k ^ 2`) given an
`𝒪(m h)` extreme-point subroutine. -/
theorem thm_main {extCost : ℕ → ℕ → ℝ} {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hext : ∀ m h : ℕ, 1 ≤ m → 1 ≤ h → extCost m h ≤ c₀ * (m : ℝ) * (h : ℝ))
    {P : Finset (Point d)} {l : Point d → C} (hnm : NonMonochromatic P l)
    {s : Point d} (hsP : s ∈ P) :
    borderSearch P l s = borderPoints P l ∧
      borderSearchCost extCost P l s ≤
        (4 * c₀ + 4) * (P.card : ℝ) * ((borderPoints P l).card : ℝ) ^ 2 := by
  obtain ⟨hcorr, hall⟩ := thm_main_all_k hc₀ hext hsP
  refine ⟨hcorr, hall.trans ?_⟩
  have hk2 : (2 : ℝ) ≤ (borderPoints P l).card := by
    exact_mod_cast two_le_card_borderPoints_of_nonMonochromatic hnm
  have hP0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hsq : (((borderPoints P l).card : ℝ) + 1) ^ 2 ≤ 4 * ((borderPoints P l).card : ℝ) ^ 2 := by
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg (by linarith : (0 : ℝ) ≤ c₀ + 1) hP0)
  linarith

/-- **Theorem 2 (`d = 3`)** (`thm:main:best`, `arXiv:2203.03567` `main.tex:425-432`):
Leveraging Chan's randomized extreme-point algorithm in `ℝ^3` with expected runtime
`≤ c₀ * m * log(max h 2)` per call on any probability space `(Ω, μ)`, Algorithm 2 selects every
border point of `P ⊂ ℝ^3` in randomized expected time `𝒪(n k log k)`
(explicitly `≤ (4 * c₀ + 4) * n * k * log k`). -/
theorem thm_main_best_dim3 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    {P : Finset (Point 3)} {l : Point 3 → C} (hnm : NonMonochromatic P l)
    {s : Point 3} (hsP : s ∈ P)
    {T_ext : Point 3 → Ω → ℝ} {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hint : ∀ p ∈ borderSearchVisited P l s, Integrable (T_ext p) μ)
    (hchan : ∀ p ∈ borderSearchVisited P l s,
      ∫ ω, T_ext p ω ∂μ ≤
        c₀ * ((invertedSet P l p 1).card : ℝ) *
          Real.log (max ((extremePointsFinset (invertedSet P l p 1)).card : ℝ) 2)) :
    borderSearch P l s = borderPoints P l ∧
      ∫ ω, (∑ p ∈ borderSearchVisited P l s, ((P.card : ℝ) + T_ext p ω)) ∂μ ≤
        (4 * c₀ + 4) * (P.card : ℝ) * ((borderPoints P l).card : ℝ) *
          Real.log ((borderPoints P l).card : ℝ) := by
  refine ⟨thm_main_correctness hsP, ?_⟩
  have hlin : ∫ ω, (∑ p ∈ borderSearchVisited P l s, ((P.card : ℝ) + T_ext p ω)) ∂μ =
      ∑ p ∈ borderSearchVisited P l s, ((P.card : ℝ) + ∫ ω, T_ext p ω ∂μ) := by
    rw [MeasureTheory.integral_finsetSum]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [MeasureTheory.integral_add (integrable_const _) (hint p hp),
        MeasureTheory.integral_const, probReal_univ, one_smul]
    · intro p hp
      exact (integrable_const _).add (hint p hp)
  rw [hlin]
  have hvis_sub : borderSearchVisited P l s ⊆ P := by
    rw [borderSearchVisited_eq, thm_main_correctness hsP]
    exact Finset.insert_subset hsP borderPoints_subset
  have hk2 : (2 : ℝ) ≤ (borderPoints P l).card := by
    exact_mod_cast two_le_card_borderPoints_of_nonMonochromatic hnm
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogk_ge : (1 / 2 : ℝ) < Real.log ((borderPoints P l).card : ℝ) :=
    hlog2.trans_le (Real.log_le_log (by norm_num) hk2)
  have hlogk_pos : 0 < Real.log ((borderPoints P l).card : ℝ) := by linarith
  have hlog_succ : Real.log (((borderPoints P l).card : ℝ) + 1) ≤
      2 * Real.log ((borderPoints P l).card : ℝ) := by
    have hsq : ((borderPoints P l).card : ℝ) + 1 ≤ ((borderPoints P l).card : ℝ) ^ 2 := by nlinarith
    calc
      Real.log (((borderPoints P l).card : ℝ) + 1)
          ≤ Real.log (((borderPoints P l).card : ℝ) ^ 2) :=
        Real.log_le_log (by linarith) hsq
      _ = 2 * Real.log ((borderPoints P l).card : ℝ) := by
        rw [Real.log_pow]; norm_num
  have hterm : ∀ p ∈ borderSearchVisited P l s,
      (P.card : ℝ) + ∫ ω, T_ext p ω ∂μ ≤
        (2 * c₀ + 2) * (P.card : ℝ) * Real.log ((borderPoints P l).card : ℝ) := by
    intro p hp
    have hpP : p ∈ P := hvis_sub hp
    have hm_le : ((invertedSet P l p 1).card : ℝ) ≤ (P.card : ℝ) := by
      exact_mod_cast card_invertedSet_le hpP 1
    have hh_le : ((extremePointsFinset (invertedSet P l p 1)).card : ℝ) ≤
        ((borderPoints P l).card : ℝ) + 1 := by
      exact_mod_cast card_extremePoints_invertedSet_le hpP one_ne_zero
    have hmax_le : max ((extremePointsFinset (invertedSet P l p 1)).card : ℝ) 2 ≤
        ((borderPoints P l).card : ℝ) + 1 :=
      max_le hh_le (by linarith)
    have hmax_pos : (0 : ℝ) < max ((extremePointsFinset (invertedSet P l p 1)).card : ℝ) 2 :=
      lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hlog_le : Real.log (max ((extremePointsFinset (invertedSet P l p 1)).card : ℝ) 2) ≤
        2 * Real.log ((borderPoints P l).card : ℝ) :=
      (Real.log_le_log hmax_pos hmax_le).trans hlog_succ
    have hlog_nn : 0 ≤ Real.log (max ((extremePointsFinset (invertedSet P l p 1)).card : ℝ) 2) :=
      Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _))
    have hP0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    have hcall := hchan p hp
    have hmul1 : c₀ * ((invertedSet P l p 1).card : ℝ) ≤ c₀ * (P.card : ℝ) :=
      mul_le_mul_of_nonneg_left hm_le hc₀
    have hmul2 : c₀ * ((invertedSet P l p 1).card : ℝ) *
        Real.log (max ((extremePointsFinset (invertedSet P l p 1)).card : ℝ) 2) ≤
        c₀ * (P.card : ℝ) * (2 * Real.log ((borderPoints P l).card : ℝ)) :=
      mul_le_mul hmul1 hlog_le hlog_nn (mul_nonneg hc₀ hP0)
    nlinarith
  have hvis_card : ((borderSearchVisited P l s).card : ℝ) ≤
      2 * ((borderPoints P l).card : ℝ) := by
    have h1 : ((borderSearchVisited P l s).card : ℝ) ≤ ((borderPoints P l).card : ℝ) + 1 := by
      exact_mod_cast card_borderSearchVisited_le hsP
    linarith
  calc
    ∑ p ∈ borderSearchVisited P l s, ((P.card : ℝ) + ∫ ω, T_ext p ω ∂μ)
        ≤ ∑ _p ∈ borderSearchVisited P l s,
            (2 * c₀ + 2) * (P.card : ℝ) * Real.log ((borderPoints P l).card : ℝ) :=
      Finset.sum_le_sum hterm
    _ = ((borderSearchVisited P l s).card : ℝ) *
          ((2 * c₀ + 2) * (P.card : ℝ) * Real.log ((borderPoints P l).card : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * ((borderPoints P l).card : ℝ)) *
          ((2 * c₀ + 2) * (P.card : ℝ) * Real.log ((borderPoints P l).card : ℝ)) := by
      refine mul_le_mul_of_nonneg_right hvis_card ?_
      have hP0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
      positivity
    _ = (4 * c₀ + 4) * (P.card : ℝ) * ((borderPoints P l).card : ℝ) *
          Real.log ((borderPoints P l).card : ℝ) := by ring

/-- The Chan exponent `1 - 1 / (⌊d / 2⌋ + 1)` appearing in Theorem 2 for `d > 3`. -/
@[expose] noncomputable def chanExponent (d : ℕ) : ℝ :=
  1 - 1 / (((d / 2 : ℕ) : ℝ) + 1)

/-- **Theorem 2 (`d > 3`, sharp repaired bound)** (`thm:main:best`, `arXiv:2203.03567`
`main.tex:425-432`):
Leveraging Chan's randomized extreme-point algorithm in constant dimension `d > 3` with expected
runtime `≤ c₀ * (m + (m * h) ^ (1 - 1 / (⌊d/2⌋ + 1))) * (log (max m 2)) ^ c₁` per call,
Algorithm 2 selects every border point of `P ⊂ ℝ^d` in randomized expected time
`𝒪(k * (n + (n * k) ^ (1 - 1 / (⌊d/2⌋ + 1))) * (log n) ^ c₁)`. -/
theorem thm_main_best_highDim {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (hd : 3 < d)
    {P : Finset (Point d)} {l : Point d → C} (hnm : NonMonochromatic P l)
    {s : Point d} (hsP : s ∈ P)
    {T_ext : Point d → Ω → ℝ} {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hint : ∀ p ∈ borderSearchVisited P l s, Integrable (T_ext p) μ)
    (hchan : ∀ p ∈ borderSearchVisited P l s,
      ∫ ω, T_ext p ω ∂μ ≤
        c₀ * (((invertedSet P l p 1).card : ℝ) +
          (((invertedSet P l p 1).card : ℝ) *
            ((extremePointsFinset (invertedSet P l p 1)).card : ℝ)) ^ chanExponent d) *
          (Real.log (max ((invertedSet P l p 1).card : ℝ) 2)) ^ c₁) :
    borderSearch P l s = borderPoints P l ∧
      ∫ ω, (∑ p ∈ borderSearchVisited P l s, ((P.card : ℝ) + T_ext p ω)) ∂μ ≤
        2 * (2 * c₀ + (2 : ℝ) ^ c₁) * ((borderPoints P l).card : ℝ) *
          ((P.card : ℝ) +
            ((P.card : ℝ) * ((borderPoints P l).card : ℝ)) ^ chanExponent d) *
          (Real.log (P.card : ℝ)) ^ c₁ := by
  refine ⟨thm_main_correctness hsP, ?_⟩
  have hlin : ∫ ω, (∑ p ∈ borderSearchVisited P l s, ((P.card : ℝ) + T_ext p ω)) ∂μ =
      ∑ p ∈ borderSearchVisited P l s, ((P.card : ℝ) + ∫ ω, T_ext p ω ∂μ) := by
    rw [MeasureTheory.integral_finsetSum]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [MeasureTheory.integral_add (integrable_const _) (hint p hp),
        MeasureTheory.integral_const, probReal_univ, one_smul]
    · intro p hp
      exact (integrable_const _).add (hint p hp)
  rw [hlin]
  have hvis_sub : borderSearchVisited P l s ⊆ P := by
    rw [borderSearchVisited_eq, thm_main_correctness hsP]
    exact Finset.insert_subset hsP borderPoints_subset
  have hk2 : (2 : ℝ) ≤ (borderPoints P l).card := by
    exact_mod_cast two_le_card_borderPoints_of_nonMonochromatic hnm
  have hn2 : (2 : ℝ) ≤ P.card := by
    exact_mod_cast two_le_card_of_nonMonochromatic hnm
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn_ge : (1 / 2 : ℝ) < Real.log (P.card : ℝ) :=
    hlog2.trans_le (Real.log_le_log (by norm_num) hn2)
  have hlogn_pos : 0 < Real.log (P.card : ℝ) := by linarith
  have hone_le_rpow_log : (1 : ℝ) ≤ (2 : ℝ) ^ c₁ * (Real.log (P.card : ℝ)) ^ c₁ := by
    rw [← Real.mul_rpow (by norm_num) hlogn_pos.le]
    exact Real.one_le_rpow (by linarith) hc₁
  have hα_pos : 0 < chanExponent d := by
    simp only [chanExponent]
    have hq : (2 : ℝ) ≤ ((d / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d / 2)
    have hden : (3 : ℝ) ≤ ((d / 2 : ℕ) : ℝ) + 1 := by linarith
    have hinv : 1 / (((d / 2 : ℕ) : ℝ) + 1) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) hden
    linarith
  have hα_le1 : chanExponent d ≤ 1 := by
    simp only [chanExponent]
    have hpos : (0 : ℝ) < ((d / 2 : ℕ) : ℝ) + 1 := by positivity
    have hinv : 0 ≤ 1 / (((d / 2 : ℕ) : ℝ) + 1) := by positivity
    linarith
  have hterm : ∀ p ∈ borderSearchVisited P l s,
      (P.card : ℝ) + ∫ ω, T_ext p ω ∂μ ≤
        (2 * c₀ + (2 : ℝ) ^ c₁) *
          ((P.card : ℝ) +
            ((P.card : ℝ) * ((borderPoints P l).card : ℝ)) ^ chanExponent d) *
          (Real.log (P.card : ℝ)) ^ c₁ := by
    intro p hp
    have hpP : p ∈ P := hvis_sub hp
    have hm_le : ((invertedSet P l p 1).card : ℝ) ≤ (P.card : ℝ) := by
      exact_mod_cast card_invertedSet_le hpP 1
    have hh_le : ((extremePointsFinset (invertedSet P l p 1)).card : ℝ) ≤
        2 * ((borderPoints P l).card : ℝ) := by
      have h1 : ((extremePointsFinset (invertedSet P l p 1)).card : ℝ) ≤
          ((borderPoints P l).card : ℝ) + 1 := by
        exact_mod_cast card_extremePoints_invertedSet_le hpP one_ne_zero
      linarith
    have hprod_le : ((invertedSet P l p 1).card : ℝ) *
        ((extremePointsFinset (invertedSet P l p 1)).card : ℝ) ≤
        2 * ((P.card : ℝ) * ((borderPoints P l).card : ℝ)) := by
      have hm0 : (0 : ℝ) ≤ (invertedSet P l p 1).card := Nat.cast_nonneg _
      have hh0 : (0 : ℝ) ≤ (extremePointsFinset (invertedSet P l p 1)).card := Nat.cast_nonneg _
      have hP0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
      calc
        ((invertedSet P l p 1).card : ℝ) *
            ((extremePointsFinset (invertedSet P l p 1)).card : ℝ)
            ≤ (P.card : ℝ) * (2 * ((borderPoints P l).card : ℝ)) :=
          mul_le_mul hm_le hh_le hh0 hP0
        _ = 2 * ((P.card : ℝ) * ((borderPoints P l).card : ℝ)) := by ring
    have hrpow_le :
        (((invertedSet P l p 1).card : ℝ) *
          ((extremePointsFinset (invertedSet P l p 1)).card : ℝ)) ^ chanExponent d ≤
          2 * ((P.card : ℝ) * ((borderPoints P l).card : ℝ)) ^ chanExponent d := by
      have hnk0 : (0 : ℝ) ≤ (P.card : ℝ) * ((borderPoints P l).card : ℝ) := by positivity
      have h2_le : (2 : ℝ) ^ chanExponent d ≤ 2 := by
        calc
          (2 : ℝ) ^ chanExponent d ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hα_le1
          _ = 2 := Real.rpow_one 2
      calc
        (((invertedSet P l p 1).card : ℝ) *
            ((extremePointsFinset (invertedSet P l p 1)).card : ℝ)) ^ chanExponent d
            ≤ (2 * ((P.card : ℝ) * ((borderPoints P l).card : ℝ))) ^ chanExponent d :=
          Real.rpow_le_rpow (by positivity) hprod_le hα_pos.le
        _ = (2 : ℝ) ^ chanExponent d *
              ((P.card : ℝ) * ((borderPoints P l).card : ℝ)) ^ chanExponent d :=
          Real.mul_rpow (by norm_num) hnk0
        _ ≤ 2 * ((P.card : ℝ) * ((borderPoints P l).card : ℝ)) ^ chanExponent d :=
          mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hnk0 _)
    have hlog_le : (Real.log (max ((invertedSet P l p 1).card : ℝ) 2)) ^ c₁ ≤
        (Real.log (P.card : ℝ)) ^ c₁ := by
      have hmax_le : max ((invertedSet P l p 1).card : ℝ) 2 ≤ (P.card : ℝ) := max_le hm_le hn2
      have hmax_pos : (0 : ℝ) < max ((invertedSet P l p 1).card : ℝ) 2 :=
        lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      have hlog_nn : 0 ≤ Real.log (max ((invertedSet P l p 1).card : ℝ) 2) :=
        Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _))
      exact Real.rpow_le_rpow hlog_nn (Real.log_le_log hmax_pos hmax_le) hc₁
    have hcall := hchan p hp
    have hbase_le : c₀ * (((invertedSet P l p 1).card : ℝ) +
        (((invertedSet P l p 1).card : ℝ) *
          ((extremePointsFinset (invertedSet P l p 1)).card : ℝ)) ^ chanExponent d) ≤
        2 * c₀ * ((P.card : ℝ) +
          ((P.card : ℝ) * ((borderPoints P l).card : ℝ)) ^ chanExponent d) := by
      have hP0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
      have hrp0 : (0 : ℝ) ≤ ((P.card : ℝ) * ((borderPoints P l).card : ℝ)) ^ chanExponent d :=
        Real.rpow_nonneg (by positivity) _
      nlinarith
    have hlog_rpow_nn : 0 ≤ (Real.log (max ((invertedSet P l p 1).card : ℝ) 2)) ^ c₁ :=
      Real.rpow_nonneg (Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _))) _
    have hcall_le : ∫ ω, T_ext p ω ∂μ ≤
        2 * c₀ * ((P.card : ℝ) +
          ((P.card : ℝ) * ((borderPoints P l).card : ℝ)) ^ chanExponent d) *
          (Real.log (P.card : ℝ)) ^ c₁ := by
      calc
        ∫ ω, T_ext p ω ∂μ
            ≤ c₀ * (((invertedSet P l p 1).card : ℝ) +
                (((invertedSet P l p 1).card : ℝ) *
                  ((extremePointsFinset (invertedSet P l p 1)).card : ℝ)) ^ chanExponent d) *
                (Real.log (max ((invertedSet P l p 1).card : ℝ) 2)) ^ c₁ := hcall
        _ ≤ (2 * c₀ * ((P.card : ℝ) +
              ((P.card : ℝ) * ((borderPoints P l).card : ℝ)) ^ chanExponent d)) *
              (Real.log (P.card : ℝ)) ^ c₁ := by
          refine mul_le_mul hbase_le hlog_le hlog_rpow_nn ?_
          have hrp0 : (0 : ℝ) ≤ ((P.card : ℝ) * ((borderPoints P l).card : ℝ)) ^ chanExponent d :=
            Real.rpow_nonneg (by positivity) _
          positivity
    have hn_le : (P.card : ℝ) ≤
        (2 : ℝ) ^ c₁ * ((P.card : ℝ) +
          ((P.card : ℝ) * ((borderPoints P l).card : ℝ)) ^ chanExponent d) *
          (Real.log (P.card : ℝ)) ^ c₁ := by
      have hP0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
      have hrp0 : (0 : ℝ) ≤ ((P.card : ℝ) * ((borderPoints P l).card : ℝ)) ^ chanExponent d :=
        Real.rpow_nonneg (by positivity) _
      have h1 : (P.card : ℝ) ≤ (P.card : ℝ) * ((2 : ℝ) ^ c₁ * (Real.log (P.card : ℝ)) ^ c₁) := by
        nlinarith
      have h2 : (P.card : ℝ) * ((2 : ℝ) ^ c₁ * (Real.log (P.card : ℝ)) ^ c₁) ≤
          ((P.card : ℝ) + ((P.card : ℝ) * ((borderPoints P l).card : ℝ)) ^ chanExponent d) *
            ((2 : ℝ) ^ c₁ * (Real.log (P.card : ℝ)) ^ c₁) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    linarith
  have hvis_card : ((borderSearchVisited P l s).card : ℝ) ≤
      2 * ((borderPoints P l).card : ℝ) := by
    have h1 : ((borderSearchVisited P l s).card : ℝ) ≤ ((borderPoints P l).card : ℝ) + 1 := by
      exact_mod_cast card_borderSearchVisited_le hsP
    linarith
  calc
    ∑ p ∈ borderSearchVisited P l s, ((P.card : ℝ) + ∫ ω, T_ext p ω ∂μ)
        ≤ ∑ _p ∈ borderSearchVisited P l s,
            (2 * c₀ + (2 : ℝ) ^ c₁) *
              ((P.card : ℝ) +
                ((P.card : ℝ) * ((borderPoints P l).card : ℝ)) ^ chanExponent d) *
              (Real.log (P.card : ℝ)) ^ c₁ :=
      Finset.sum_le_sum hterm
    _ = ((borderSearchVisited P l s).card : ℝ) *
          ((2 * c₀ + (2 : ℝ) ^ c₁) *
            ((P.card : ℝ) +
              ((P.card : ℝ) * ((borderPoints P l).card : ℝ)) ^ chanExponent d) *
            (Real.log (P.card : ℝ)) ^ c₁) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * ((borderPoints P l).card : ℝ)) *
          ((2 * c₀ + (2 : ℝ) ^ c₁) *
            ((P.card : ℝ) +
              ((P.card : ℝ) * ((borderPoints P l).card : ℝ)) ^ chanExponent d) *
            (Real.log (P.card : ℝ)) ^ c₁) := by
      refine mul_le_mul_of_nonneg_right hvis_card ?_
      have hrp0 : (0 : ℝ) ≤ ((P.card : ℝ) * ((borderPoints P l).card : ℝ)) ^ chanExponent d :=
        Real.rpow_nonneg (by positivity) _
      positivity
    _ = 2 * (2 * c₀ + (2 : ℝ) ^ c₁) * ((borderPoints P l).card : ℝ) *
          ((P.card : ℝ) +
            ((P.card : ℝ) * ((borderPoints P l).card : ℝ)) ^ chanExponent d) *
          (Real.log (P.card : ℝ)) ^ c₁ := by ring

/-- **Theorem 2 (`d > 3`, exact paper formula in the dominant regime `n ≤ k ^ ⌊d / 2⌋`)**:
when `(P.card : ℝ) ≤ ((borderPoints P l).card : ℝ) ^ (d / 2)`, the linear-per-call term is
absorbed into `(n * k) ^ (1 - 1 / (⌊d/2⌋ + 1))`, recovering the exact bound stated in
`main.tex:429`. -/
theorem thm_main_best_highDim_largeK {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (hd : 3 < d)
    {P : Finset (Point d)} {l : Point d → C} (hnm : NonMonochromatic P l)
    {s : Point d} (hsP : s ∈ P)
    (hlarge : (P.card : ℝ) ≤ ((borderPoints P l).card : ℝ) ^ (d / 2))
    {T_ext : Point d → Ω → ℝ} {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (hint : ∀ p ∈ borderSearchVisited P l s, Integrable (T_ext p) μ)
    (hchan : ∀ p ∈ borderSearchVisited P l s,
      ∫ ω, T_ext p ω ∂μ ≤
        c₀ * (((invertedSet P l p 1).card : ℝ) +
          (((invertedSet P l p 1).card : ℝ) *
            ((extremePointsFinset (invertedSet P l p 1)).card : ℝ)) ^ chanExponent d) *
          (Real.log (max ((invertedSet P l p 1).card : ℝ) 2)) ^ c₁) :
    borderSearch P l s = borderPoints P l ∧
      ∫ ω, (∑ p ∈ borderSearchVisited P l s, ((P.card : ℝ) + T_ext p ω)) ∂μ ≤
        4 * (2 * c₀ + (2 : ℝ) ^ c₁) * ((borderPoints P l).card : ℝ) *
          ((P.card : ℝ) * ((borderPoints P l).card : ℝ)) ^ chanExponent d *
          (Real.log (P.card : ℝ)) ^ c₁ := by
  obtain ⟨hcorr, hbd⟩ := thm_main_best_highDim μ hd hnm hsP hc₀ hc₁ hint hchan
  refine ⟨hcorr, hbd.trans ?_⟩
  have hn0 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ (borderPoints P l).card := Nat.cast_nonneg _
  have hq_pos : (0 : ℝ) < ((d / 2 : ℕ) : ℝ) + 1 := by positivity
  -- From `n ≤ k ^ q`, we obtain `n ^ (q + 1) ≤ (n * k) ^ q`, hence `n ≤ (n * k) ^ (q / (q + 1))`.
  have hn_le_rpow : (P.card : ℝ) ≤
      ((P.card : ℝ) * ((borderPoints P l).card : ℝ)) ^ chanExponent d := by
    have hexp_eq : chanExponent d = ((d / 2 : ℕ) : ℝ) / (((d / 2 : ℕ) : ℝ) + 1) := by
      simp only [chanExponent]
      field_simp [ne_of_gt hq_pos]
      ring
    rw [hexp_eq]
    have hpow : (P.card : ℝ) ^ (d / 2 + 1) ≤
        ((P.card : ℝ) * ((borderPoints P l).card : ℝ)) ^ (d / 2) := by
      rw [pow_succ, mul_pow]
      exact mul_le_mul_of_nonneg_left hlarge (pow_nonneg hn0 _)
    have hrpow : (P.card : ℝ) ^ (((d / 2 : ℕ) : ℝ) + 1) ≤
        ((P.card : ℝ) * ((borderPoints P l).card : ℝ)) ^ ((d / 2 : ℕ) : ℝ) := by
      have hcast : (((d / 2 : ℕ) : ℝ) + 1) = ((d / 2 + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, Real.rpow_natCast, Real.rpow_natCast]
      exact hpow
    have hinv_pos : (0 : ℝ) ≤ (((d / 2 : ℕ) : ℝ) + 1)⁻¹ := inv_nonneg.mpr hq_pos.le
    calc
      (P.card : ℝ)
          = ((P.card : ℝ) ^ (((d / 2 : ℕ) : ℝ) + 1)) ^ ((((d / 2 : ℕ) : ℝ) + 1)⁻¹) := by
        rw [← Real.rpow_mul hn0, mul_inv_cancel₀ (ne_of_gt hq_pos), Real.rpow_one]
      _ ≤ (((P.card : ℝ) * ((borderPoints P l).card : ℝ)) ^ ((d / 2 : ℕ) : ℝ)) ^
            ((((d / 2 : ℕ) : ℝ) + 1)⁻¹) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hn0 _) hrpow hinv_pos
      _ = ((P.card : ℝ) * ((borderPoints P l).card : ℝ)) ^
            (((d / 2 : ℕ) : ℝ) / (((d / 2 : ℕ) : ℝ) + 1)) := by
        rw [← Real.rpow_mul (mul_nonneg hn0 hk0), div_eq_mul_inv]
  have hn2 : (2 : ℝ) ≤ P.card := by exact_mod_cast two_le_card_of_nonMonochromatic hnm
  have hlog_nn : 0 ≤ (Real.log (P.card : ℝ)) ^ c₁ :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hcoeff_nn : 0 ≤ 2 * (2 * c₀ + (2 : ℝ) ^ c₁) * ((borderPoints P l).card : ℝ) := by positivity
  have h1 : (P.card : ℝ) + ((P.card : ℝ) * ((borderPoints P l).card : ℝ)) ^ chanExponent d ≤
      2 * ((P.card : ℝ) * ((borderPoints P l).card : ℝ)) ^ chanExponent d := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hcoeff_nn
  have h3 := mul_le_mul_of_nonneg_right h2 hlog_nn
  linarith

end TimeComplexity

section HighDimCounterexample

/-- Helper basis point on the first coordinate axis in `ℝ^d` (`d ≥ 1`). -/
noncomputable def axisPoint {d : ℕ} (hd : 0 < d) (x : ℝ) : Point d :=
  WithLp.toLp 2 (fun i : Fin d ↦ if i = ⟨0, hd⟩ then x else 0)

private theorem axisPoint_apply_zero {d : ℕ} (hd : 0 < d) (x : ℝ) :
    (axisPoint hd x) ⟨0, hd⟩ = x := by
  simp [axisPoint]

private theorem norm_axisPoint {d : ℕ} (hd : 0 < d) (x : ℝ) :
    ‖axisPoint hd x‖ = |x| := by
  have hsq : ‖axisPoint hd x‖ ^ 2 = |x| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ i : Fin d, ‖(axisPoint hd x) i‖ ^ 2) = ‖x‖ ^ 2 := by
      rw [Finset.sum_eq_single ⟨0, hd⟩]
      · simp [axisPoint]
      · intro i _ hi
        simp [axisPoint, hi]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    rw [hsum, Real.norm_eq_abs]
  nlinarith [norm_nonneg (axisPoint hd x), abs_nonneg x]

/-- Distance along the first coordinate axis equals `|x - y|`. -/
private theorem dist_axisPoint {d : ℕ} (hd : 0 < d) (x y : ℝ) :
    dist (axisPoint hd x) (axisPoint hd y) = |x - y| := by
  have hsub : axisPoint hd x - axisPoint hd y = axisPoint hd (x - y) := by
    ext i
    by_cases hi : i = ⟨0, hd⟩ <;> simp [axisPoint, hi]
  rw [dist_eq_norm, hsub, norm_axisPoint]

/-- Distance from any `q ∈ ℝ^d` to `axisPoint hd x` satisfies the 1D orthogonal decomposition. -/
private theorem dist_sq_axisPoint_sub {d : ℕ} (hd : 0 < d) (q : Point d) (x y : ℝ) :
    dist q (axisPoint hd x) ^ 2 - dist q (axisPoint hd y) ^ 2 =
      (x - y) * (x + y - 2 * q ⟨0, hd⟩) := by
  rw [dist_sq_sub_dist_sq_eq]
  have hsub : axisPoint hd x - axisPoint hd y = axisPoint hd (x - y) := by
    ext i
    by_cases hi : i = ⟨0, hd⟩ <;> simp [axisPoint, hi]
  have hinner : ⟪axisPoint hd x - axisPoint hd y, q⟫ = (x - y) * q ⟨0, hd⟩ := by
    rw [hsub, PiLp.inner_apply, Finset.sum_eq_single ⟨0, hd⟩]
    · simp [axisPoint, mul_comm]
    · intro i _ hi
      simp [axisPoint, hi]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [norm_axisPoint, norm_axisPoint, sq_abs, sq_abs, hinner]
  ring

/-- The `n`-point counterexample training set in `ℝ^d` (`d > 3`, `n ≥ 2`): one blue (`false`) point
at `(-1, 0, …, 0)` and `n - 1` red (`true`) points at `(1, 0, …, 0), …, (n - 1, 0, …, 0)`. -/
noncomputable def lineTrainingSet {d : ℕ} (hd : 0 < d) (n : ℕ) : Finset (Point d) :=
  by
    classical
    exact insert (axisPoint hd (-1))
      ((Finset.range (n - 1)).image fun j : ℕ ↦ axisPoint hd ((j + 1 : ℕ) : ℝ))

/-- Labeling for `lineTrainingSet`: `true` on the positive first-coordinate half-space, `false`
otherwise. -/
noncomputable def lineLabel {d : ℕ} (hd : 0 < d) (p : Point d) : Bool :=
  by
    classical
    exact decide (0 < p ⟨0, hd⟩)

/-- **Formalization-note asymptotic witness for Theorem 2 (`d > 3`)** (`thm:main:best`,
`main.tex:425-432`): for every dimension `d > 3`, every multiplicative constant `C > 0`, and
every polylog exponent `c₁ ≥ 0`, there exists `N ≥ 2` such that for all `n ≥ N`, the training set
`P_n = lineTrainingSet hd n ⊂ ℝ^d` has `|P_n| = n`, exact border-point count `k = 2`, and
Algorithm 2 (from any seed `s ∈ P_n`) performs at least `n` inversions in total (indeed, calling
the inversion method on `(-1, 0, …, 0)` constructs `S_p` of size `n`), which strictly exceeds
`C * k * (n * k) ^ (1 - 1 / (⌊d/2⌋ + 1)) * (log n) ^ c₁`. -/
theorem thm_main_best_requires_linear_term {d : ℕ} (hd : 3 < d)
    {C c₁ : ℝ} (hC : 0 < C) (hc₁ : 0 ≤ c₁) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N,
      let hd0 : 0 < d := by omega
      let P := lineTrainingSet hd0 n
      let l := lineLabel hd0
      P.card = n ∧
      (borderPoints P l).card = 2 ∧
      (∀ s ∈ P, n ≤ ∑ p ∈ borderSearchVisited P l s, (invertedSet P l p 1).card) ∧
      C * ((borderPoints P l).card : ℝ) *
        (((P.card : ℝ) * ((borderPoints P l).card : ℝ)) ^ chanExponent d) *
        (Real.log (P.card : ℝ)) ^ c₁ < (n : ℝ) := by
  classical
  have hd0 : 0 < d := by omega
  -- Step 1: Analyze `lineTrainingSet hd0 n` for every `n ≥ 2`.
  have hcoord : ∀ x : ℝ, (axisPoint hd0 x) ⟨0, hd0⟩ = x := axisPoint_apply_zero hd0
  have hinj : Function.Injective (axisPoint hd0) := fun x y h ↦ by
    have := congrArg (fun p : Point d ↦ p ⟨0, hd0⟩) h
    simpa only [hcoord] using this
  have hlabel_neg : lineLabel hd0 (axisPoint hd0 (-1)) = false := by
    simp [lineLabel, hcoord]
  have hlabel_pos : ∀ j : ℕ, lineLabel hd0 (axisPoint hd0 ((j + 1 : ℕ) : ℝ)) = true := fun j ↦ by
    simp only [lineLabel, hcoord, decide_eq_true_eq]
    positivity
  have hcardP : ∀ n ≥ 2, (lineTrainingSet hd0 n).card = n := fun n hn ↦ by
    have hnotmem : axisPoint hd0 (-1) ∉
        (Finset.range (n - 1)).image (fun j : ℕ ↦ axisPoint hd0 ((j + 1 : ℕ) : ℝ)) := by
      intro hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      have heq := hinj hj
      have : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      linarith
    have himg_card :
        ((Finset.range (n - 1)).image (fun j : ℕ ↦ axisPoint hd0 ((j + 1 : ℕ) : ℝ))).card =
          n - 1 := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range (n - 1)
      · intro i j hij
        have heq : (i + 1 : ℕ) = j + 1 := by exact_mod_cast hinj hij
        omega
    change (insert (axisPoint hd0 (-1))
      ((Finset.range (n - 1)).image fun j : ℕ ↦ axisPoint hd0 ((j + 1 : ℕ) : ℝ))).card = n
    rw [Finset.card_insert_of_notMem hnotmem, himg_card]
    omega
  have hborder_eq : ∀ n ≥ 2,
      borderPoints (lineTrainingSet hd0 n) (lineLabel hd0) =
        {axisPoint hd0 (-1), axisPoint hd0 1} := fun n hn ↦ by
    have hnegP : axisPoint hd0 (-1) ∈ lineTrainingSet hd0 n := by
      simp [lineTrainingSet]
    have honeP : axisPoint hd0 1 ∈ lineTrainingSet hd0 n := by
      simp only [lineTrainingSet, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
      right
      exact ⟨0, by omega, by simp⟩
    have hwall01 : IsBichromaticWallPair (lineTrainingSet hd0 n) (lineLabel hd0)
        (axisPoint hd0 (-1)) (axisPoint hd0 1) := by
      refine isBichromaticWallPair_iff.mpr
        ⟨isVoronoiWallPair_iff.mpr ⟨hnegP, honeP, fun h ↦ by linarith [hinj h], 0, ?_, ?_⟩, ?_⟩
      · have hzero_ax : (0 : Point d) = axisPoint hd0 0 := by ext i; simp [axisPoint]
        rw [hzero_ax, dist_axisPoint, dist_axisPoint]
        norm_num
      · intro x hxP hxneg hxone
        simp only [lineTrainingSet, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hxP
        rcases hxP with rfl | ⟨j, _, rfl⟩
        · exact (hxneg rfl).elim
        · have hj1 : 1 ≤ j := by
            by_contra hlt
            have hj0 : j = 0 := by omega
            subst hj0
            exact hxone (by simp)
          have hzero_ax : (0 : Point d) = axisPoint hd0 0 := by ext i; simp [axisPoint]
          rw [hzero_ax, dist_axisPoint, dist_axisPoint]
          have hge2 : (2 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ j + 1)
          rw [show |(0 : ℝ) - -1| = 1 by norm_num,
            show |(0 : ℝ) - ((j + 1 : ℕ) : ℝ)| = ((j + 1 : ℕ) : ℝ) by
              rw [zero_sub, abs_neg, abs_of_pos (by linarith)]]
          linarith
      · rw [hlabel_neg, show (1 : ℝ) = ((0 + 1 : ℕ) : ℝ) by norm_num, hlabel_pos 0]
        decide
    ext x
    rw [mem_borderPoints_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hxB
      obtain ⟨y, hw⟩ := isBorderPoint_iff.mp hxB
      obtain ⟨⟨hxP, hyP, _, q, hqdist, hqstr⟩, hcol⟩ :=
        isBichromaticWallPair_iff.mp hw |>.imp isVoronoiWallPair_iff.mp id
      simp only [lineTrainingSet, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hxP
      rcases hxP with rfl | ⟨j, _, rfl⟩
      · exact Or.inl rfl
      · right
        -- If `j ≥ 1`, then `x = axisPoint hd0 (j + 1)` with `j + 1 ≥ 2` and `l x = true`, so `y`
        -- must have `l y = false`, hence `y = axisPoint hd0 (-1)`. Then `axisPoint hd0 1` is
        -- closer to `q` than at least one of `x` and `y`!
        by_contra hxne1
        have hj1 : 1 ≤ j := by
          by_contra hlt
          have hj0 : j = 0 := by omega
          subst hj0
          exact hxne1 (by simp)
        have hxj_pos : (2 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ j + 1)
        have hy_eq : y = axisPoint hd0 (-1) := by
          simp only [lineTrainingSet, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hyP
          rcases hyP with rfl | ⟨k, _, rfl⟩
          · rfl
          · exfalso
            exact hcol (by rw [hlabel_pos j, hlabel_pos k])
        subst hy_eq
        have hone_ne_neg : axisPoint hd0 1 ≠ axisPoint hd0 (-1) := fun h ↦ by linarith [hinj h]
        have hlt1 : dist q (axisPoint hd0 ((j + 1 : ℕ) : ℝ)) < dist q (axisPoint hd0 1) :=
          hqstr (axisPoint hd0 1) honeP (Ne.symm hxne1) hone_ne_neg
        have hsq_eq : dist q (axisPoint hd0 ((j + 1 : ℕ) : ℝ)) ^ 2 =
            dist q (axisPoint hd0 (-1)) ^ 2 := by rw [hqdist]
        have hsq_lt : dist q (axisPoint hd0 ((j + 1 : ℕ) : ℝ)) ^ 2 <
            dist q (axisPoint hd0 1) ^ 2 := (dist_lt_dist_iff_sq _ _ _).mp hlt1
        have h1 := dist_sq_axisPoint_sub hd0 q ((j + 1 : ℕ) : ℝ) (-1)
        have h2 := dist_sq_axisPoint_sub hd0 q ((j + 1 : ℕ) : ℝ) 1
        nlinarith
    · rintro (rfl | rfl)
      · exact hwall01.isBorderPoint_left
      · exact hwall01.isBorderPoint_right
  -- Step 2: Asymptotic dominance of `n` over `C * 2 * (2 * n) ^ chanExponent d * (log n) ^ c₁`.
  have hgap_pos : 0 < 1 - chanExponent d := by
    have heq : 1 - chanExponent d = 1 / (((d / 2 : ℕ) : ℝ) + 1) := by
      simp only [chanExponent]; ring
    rw [heq]
    positivity
  -- Write `δ := (1 - chanExponent d) / (c₁ + 1) > 0`; then `log x = o(x ^ δ)`.
  let δ : ℝ := (1 - chanExponent d) / (c₁ + 1)
  have hδ_pos : 0 < δ := div_pos hgap_pos (by linarith)
  have hlo : Real.log =o[Filter.atTop] fun x : ℝ ↦ x ^ δ := isLittleO_log_rpow_atTop hδ_pos
  have hev_log : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ x ^ δ := by
    have hbound := hlo.bound (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [hbound, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [Real.norm_of_nonneg (Real.log_nonneg hx1),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hx
    exact hx
  -- Choose `x` large enough that `C * 2 * 2 ^ α * x ^ (α + c₁ * δ) < x`, since `α + c₁ * δ < 1`.
  let η : ℝ := 1 - (chanExponent d + c₁ * δ)
  have hη_pos : 0 < η := by
    have hmul : c₁ * δ < 1 - chanExponent d := by
      simp only [δ]
      have hden : (0 : ℝ) < c₁ + 1 := by linarith
      calc
        c₁ * ((1 - chanExponent d) / (c₁ + 1))
            = (c₁ / (c₁ + 1)) * (1 - chanExponent d) := by ring
        _ < 1 * (1 - chanExponent d) := by
          refine mul_lt_mul_of_pos_right ?_ hgap_pos
          rw [div_lt_one hden]
          linarith
        _ = 1 - chanExponent d := one_mul _
    simp only [η]
    linarith
  have htend : Filter.Tendsto (fun x : ℝ ↦ x ^ η) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop hη_pos
  let Kconst : ℝ := C * 2 * (2 : ℝ) ^ chanExponent d
  have hev_pow : ∀ᶠ x : ℝ in Filter.atTop, Kconst < x ^ η :=
    htend.eventually (Filter.eventually_gt_atTop Kconst)
  have hev_all : ∀ᶠ x : ℝ in Filter.atTop,
      2 ≤ x ∧ Real.log x ≤ x ^ δ ∧ Kconst < x ^ η :=
    (Filter.eventually_ge_atTop (2 : ℝ)).and (hev_log.and hev_pow)
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨M, hM⟩ := hev_all
  obtain ⟨N, hN⟩ := exists_nat_gt (max M 2)
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) < N := lt_of_le_of_lt (le_max_right _ _) hN
    exact_mod_cast this.le
  refine ⟨N, hN2, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := hN2.trans hn
  have hPn : (lineTrainingSet hd0 n).card = n := hcardP n hn2
  have hKn : (borderPoints (lineTrainingSet hd0 n) (lineLabel hd0)).card = 2 := by
    rw [hborder_eq n hn2, Finset.card_pair (fun h ↦ by linarith [hinj h])]
  refine ⟨hPn, hKn, ?_, ?_⟩
  · intro s hsP
    have hnegK : axisPoint hd0 (-1) ∈ borderPoints (lineTrainingSet hd0 n) (lineLabel hd0) := by
      rw [hborder_eq n hn2]
      exact Finset.mem_insert_self _ _
    have hneg_vis : axisPoint hd0 (-1) ∈
        borderSearchVisited (lineTrainingSet hd0 n) (lineLabel hd0) s := by
      rw [borderSearchVisited_eq, thm_main_correctness hsP]
      exact Finset.mem_insert_of_mem hnegK
    have hinv_card : (invertedSet (lineTrainingSet hd0 n) (lineLabel hd0)
        (axisPoint hd0 (-1)) 1).card = n := by
      have hother_eq : otherClassSubset (lineTrainingSet hd0 n) (lineLabel hd0)
          (axisPoint hd0 (-1)) =
          (Finset.range (n - 1)).image fun j : ℕ ↦ axisPoint hd0 ((j + 1 : ℕ) : ℝ) := by
        ext z
        rw [mem_otherClassSubset_iff]
        simp only [lineTrainingSet, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨rfl | ⟨j, hj, rfl⟩, hne⟩
          · exact (hne rfl).elim
          · exact ⟨j, hj, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          refine ⟨Or.inr ⟨j, hj, rfl⟩, ?_⟩
          rw [hlabel_neg, hlabel_pos j]
          decide
      have hnotmem_inv : axisPoint hd0 (-1) ∉
          (otherClassSubset (lineTrainingSet hd0 n) (lineLabel hd0) (axisPoint hd0 (-1))).image
            (EuclideanGeometry.inversion (axisPoint hd0 (-1)) 1) := by
        intro hmem
        obtain ⟨x, hxO, hxeq⟩ := Finset.mem_image.mp hmem
        have hxne := ne_of_mem_otherClassSubset hxO
        exact hxne ((EuclideanGeometry.inversion_eq_center one_ne_zero).mp hxeq)
      have hinv_eq :
          invertedSet (lineTrainingSet hd0 n) (lineLabel hd0) (axisPoint hd0 (-1)) 1 =
          insert (axisPoint hd0 (-1))
            ((otherClassSubset (lineTrainingSet hd0 n) (lineLabel hd0) (axisPoint hd0 (-1))).image
              (EuclideanGeometry.inversion (axisPoint hd0 (-1)) 1)) := by
        ext z
        simp only [mem_invertedSet_iff, Finset.mem_insert, Finset.mem_image]
      rw [hinv_eq, Finset.card_insert_of_notMem hnotmem_inv,
        Finset.card_image_of_injective _ (EuclideanGeometry.inversion_injective _ one_ne_zero),
        hother_eq, Finset.card_image_of_injective]
      · rw [Finset.card_range]; omega
      · intro i j hij
        have heq : (i + 1 : ℕ) = j + 1 := by exact_mod_cast hinj hij
        omega
    calc
      n = (invertedSet (lineTrainingSet hd0 n) (lineLabel hd0) (axisPoint hd0 (-1)) 1).card :=
        hinv_card.symm
      _ ≤ ∑ p ∈ borderSearchVisited (lineTrainingSet hd0 n) (lineLabel hd0) s,
            (invertedSet (lineTrainingSet hd0 n) (lineLabel hd0) p 1).card :=
        Finset.single_le_sum
          (f := fun p ↦ (invertedSet (lineTrainingSet hd0 n) (lineLabel hd0) p 1).card)
          (fun _ _ ↦ Nat.zero_le _) hneg_vis
  · rw [hPn, hKn]
    have hnM : M ≤ (n : ℝ) := by
      have h1 : M < N := lt_of_le_of_lt (le_max_left _ _) hN
      have h2 : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    obtain ⟨hn2r, hlog_le, hpow_gt⟩ := hM (n : ℝ) hnM
    have hn_pos : (0 : ℝ) < n := by linarith
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    have hrpow_log : (Real.log (n : ℝ)) ^ c₁ ≤ (n : ℝ) ^ (c₁ * δ) := by
      calc
        (Real.log (n : ℝ)) ^ c₁ ≤ ((n : ℝ) ^ δ) ^ c₁ := Real.rpow_le_rpow hlog_nn hlog_le hc₁
        _ = (n : ℝ) ^ (c₁ * δ) := by rw [← Real.rpow_mul hn_pos.le, mul_comm]
    have hmul_rpow : ((n : ℝ) * 2) ^ chanExponent d =
        (2 : ℝ) ^ chanExponent d * (n : ℝ) ^ chanExponent d := by
      rw [mul_comm (n : ℝ) 2, Real.mul_rpow (by norm_num) hn_pos.le]
    have hcomb : (n : ℝ) ^ chanExponent d * (n : ℝ) ^ (c₁ * δ) * (n : ℝ) ^ η = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      have hexp : chanExponent d + c₁ * δ + η = 1 := by simp only [η]; ring
      rw [hexp, Real.rpow_one]
    calc
      C * (2 : ℝ) * (((n : ℝ) * 2) ^ chanExponent d) * (Real.log (n : ℝ)) ^ c₁
          = Kconst * (n : ℝ) ^ chanExponent d * (Real.log (n : ℝ)) ^ c₁ := by
        rw [hmul_rpow]; simp only [Kconst]; ring
      _ ≤ Kconst * (n : ℝ) ^ chanExponent d * (n : ℝ) ^ (c₁ * δ) := by
        refine mul_le_mul_of_nonneg_left hrpow_log ?_
        have : 0 ≤ (2 : ℝ) ^ chanExponent d := Real.rpow_nonneg (by norm_num) _
        have : 0 ≤ (n : ℝ) ^ chanExponent d := Real.rpow_nonneg hn_pos.le _
        positivity
      _ < (n : ℝ) ^ η * (n : ℝ) ^ chanExponent d * (n : ℝ) ^ (c₁ * δ) := by
        have hpos_tail : 0 < (n : ℝ) ^ chanExponent d * (n : ℝ) ^ (c₁ * δ) :=
          mul_pos (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_pos_of_pos hn_pos _)
        have hlt := mul_lt_mul_of_pos_right hpow_gt hpos_tail
        linarith
      _ = (n : ℝ) := by linarith [hcomb]

end HighDimCounterexample

end Papers.arxiv_2203_03567
