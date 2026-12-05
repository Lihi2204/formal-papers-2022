/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toru Kan, Rolando Magnanini, Michiaki
   Onodera, "The interior Backus problem: Local resolution in Hölder spaces", arXiv:2212.00413,
   https://arxiv.org/abs/2212.00413, DOI: https://doi.org/10.1016/j.jde.2023.10.050. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Euclidean Splitting $\mathbb{R}^N \cong \mathbb{R}^{N-1} \times \mathbb{R}$ and Symmetries

This module provides the coordinate splitting
$\mathbb{R}^N \cong \mathbb{R}^{N-1} \times \mathbb{R}$ on `EuclideanSpace ℝ (Fin N)`, the
standard unit vectors `eLast hN` and `eFirstEq hN`, the background laminar height potential
`heightPotential hN`, the reflection map `reflectLast hN`, the axial projection `axialProj hN`,
the spherical-meridian lift `equatorialCircleLift hN`, the unit equator `unitEquator hN`, and
the Euclidean gradient-squared norm identity `norm_sq_clm_eq_sum_single`.

## Main declarations

* `Papers.arxiv_2212_00413.lastIdx`, `Papers.arxiv_2212_00413.firstEqIdx`,
  `Papers.arxiv_2212_00413.lastCoord`, `Papers.arxiv_2212_00413.lastCoordCLM`.
* `Papers.arxiv_2212_00413.equatorialProj`, `Papers.arxiv_2212_00413.equatorialProjCLM`,
  `Papers.arxiv_2212_00413.equatorialJoin`, `Papers.arxiv_2212_00413.equatorialJoinCLM`.
* `Papers.arxiv_2212_00413.eLast`, `Papers.arxiv_2212_00413.eFirstEq`,
  `Papers.arxiv_2212_00413.heightPotential`.
* `Papers.arxiv_2212_00413.reflectLast`, `Papers.arxiv_2212_00413.reflectLastLIE`,
  `Papers.arxiv_2212_00413.axialProj`, `Papers.arxiv_2212_00413.equatorialCircleLift`,
  `Papers.arxiv_2212_00413.unitEquator`.
* `Papers.arxiv_2212_00413.norm_sq_clm_eq_sum_single`,
  `Papers.arxiv_2212_00413.abs_clm_single_le_norm`,
  `Papers.arxiv_2212_00413.norm_clm_le_sum_abs_single`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.00413`) Sections 1 and 4
(coordinates $x = (x', x_N)$, the laminar potential $f(x) = x_N$, the equator $\mathcal{E}$,
reflection $(x', x_N) \mapsto (x', -x_N)$, and axial projection
$(x', x_N) \mapsto (|x'| e_1', x_N)$).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_00413

open Filter Metric Set Topology
open scoped ContDiff Laplacian RealInnerProductSpace

variable {N : ℕ}

/-- The index `N - 1` of the last coordinate in `Fin N`, assuming `1 ≤ N`. -/
def lastIdx (hN : 1 ≤ N) : Fin N := ⟨N - 1, by omega⟩

/-- The index `0` of the first equatorial coordinate in `Fin (N - 1)`, assuming `2 ≤ N`. -/
def firstEqIdx (hN : 2 ≤ N) : Fin (N - 1) := ⟨0, by omega⟩

/-- The last coordinate $x_N$ of a vector $x \in \mathbb{R}^N$. -/
def lastCoord (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) : ℝ := x (lastIdx hN)

/-- The last coordinate projection $x \mapsto x_N$ as a continuous linear map. -/
def lastCoordCLM (hN : 1 ≤ N) : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin N ↦ ℝ) (lastIdx hN)

/-- Projection onto the first $N - 1$ equatorial coordinates $x' \in \mathbb{R}^{N-1}$. -/
def equatorialProj (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin (N - 1)) :=
  WithLp.toLp 2 (fun i : Fin (N - 1) ↦ x ⟨i.1, by omega⟩)

/-- Equatorial projection $x \mapsto x'$ as a continuous linear map. -/
def equatorialProjCLM : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin (N - 1)) :=
  LinearMap.mkContinuous
    { toFun := equatorialProj
      map_add' := fun x y ↦ by refine PiLp.ext fun i ↦ rfl
      map_smul' := fun c x ↦ by refine PiLp.ext fun i ↦ rfl }
    1
    (fun x ↦ by
      rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
        rw [Fin.sum_univ_castSucc]
        refine le_add_of_le_of_nonneg (le_of_eq ?_) (sq_nonneg _)
        refine Finset.sum_congr rfl fun i _ ↦ rfl)

/-- Embedding $(x', t) \in \mathbb{R}^{N-1} \times \mathbb{R}$ back into $\mathbb{R}^N$. -/
def equatorialJoin (x' : EuclideanSpace ℝ (Fin (N - 1))) (t : ℝ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i : Fin N ↦ if h : i.1 < N - 1 then x' ⟨i.1, h⟩ else t)

/-- `equatorialJoin` as a continuous linear map from $\mathbb{R}^{N-1} \times \mathbb{R}$ to
$\mathbb{R}^N$. -/
def equatorialJoinCLM :
    EuclideanSpace ℝ (Fin (N - 1)) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ equatorialJoin p.1 p.2
      map_add' := fun p q ↦ by
        refine PiLp.ext fun i ↦ ?_
        change (if h : i.1 < N - 1 then p.1 ⟨i.1, h⟩ + q.1 ⟨i.1, h⟩ else p.2 + q.2) =
          (if h : i.1 < N - 1 then p.1 ⟨i.1, h⟩ else p.2) +
            (if h : i.1 < N - 1 then q.1 ⟨i.1, h⟩ else q.2)
        split_ifs <;> rfl
      map_smul' := fun c p ↦ by
        refine PiLp.ext fun i ↦ ?_
        change (if h : i.1 < N - 1 then c * p.1 ⟨i.1, h⟩ else c * p.2) =
          c * (if h : i.1 < N - 1 then p.1 ⟨i.1, h⟩ else p.2)
        split_ifs <;> rfl }
    2
    (fun p ↦ by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · change ‖equatorialJoin (N := 0) p.1 p.2‖ ≤ 2 * ‖p‖
        have hz : equatorialJoin (N := 0) p.1 p.2 = 0 := PiLp.ext fun i ↦ Fin.elim0 i
        rw [hz, norm_zero]
        exact mul_nonneg zero_le_two (norm_nonneg p)
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
        change ‖equatorialJoin (N := m + 1) p.1 p.2‖ ≤ 2 * ‖p‖
        rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg p)),
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
        have hsum : ∑ i : Fin m, ‖equatorialJoin (N := m + 1) p.1 p.2 i.castSucc‖ ^ 2 =
            ‖p.1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi : (i.castSucc : Fin (m + 1)).1 < (m + 1) - 1 := by simp
          change ‖(if h : (i.castSucc : Fin (m + 1)).1 < (m + 1) - 1
            then p.1 ⟨_, h⟩ else p.2)‖ ^ 2 = ‖p.1 i‖ ^ 2
          split_ifs
          rfl
        have hlast : ‖equatorialJoin (N := m + 1) p.1 p.2 (Fin.last m)‖ ^ 2 = ‖p.2‖ ^ 2 := by
          have hl : ¬ (Fin.last m : Fin (m + 1)).1 < (m + 1) - 1 := by simp
          change ‖(if h : (Fin.last m : Fin (m + 1)).1 < (m + 1) - 1
            then p.1 ⟨_, h⟩ else p.2)‖ ^ 2 = ‖p.2‖ ^ 2
          split_ifs
          rfl
        rw [hsum, hlast]
        have h1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
        have h2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
        nlinarith [norm_nonneg p.1, norm_nonneg p.2, norm_nonneg p])

/-- The standard unit vector $e_N$ along the last coordinate axis. -/
def eLast (hN : 1 ≤ N) : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single (lastIdx hN) 1

/-- The standard unit vector $e_1' \in \mathbb{R}^{N-1}$ along the first equatorial axis. -/
def eFirstEq (hN : 2 ≤ N) : EuclideanSpace ℝ (Fin (N - 1)) :=
  EuclideanSpace.single (firstEqIdx hN) 1

/-- The laminar background potential $x \mapsto x_N$. -/
def heightPotential (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) : ℝ := lastCoord hN x

/-- Reflection across $\{x_N = 0\}$, sending $(x', x_N)$ to $(x', -x_N)$. -/
def reflectLast (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  equatorialJoin (equatorialProj x) (-lastCoord hN x)

/-- Axial projection sending $(x', x_N)$ to $(|x'| e_1', x_N)$. -/
def axialProj (hN : 2 ≤ N) (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  equatorialJoin (‖equatorialProj x‖ • eFirstEq hN) (lastCoord (by omega) x)

/-- Spherical-meridian lift sending $x = (x', x_N)$ to $(\sqrt{1 - x_N^2}\,e_1', x_N)$. -/
def equatorialCircleLift (hN : 2 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  equatorialJoin (Real.sqrt (1 - lastCoord (by omega) x ^ 2) • eFirstEq hN)
    (lastCoord (by omega) x)

/-- The unit equator $\mathcal{E} = \{x \in \mathcal{S} \mid x_N = 0\}$. -/
def unitEquator (hN : 1 ≤ N) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x ∈ Metric.sphere 0 1 | lastCoord hN x = 0}

theorem lastCoord_def (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    lastCoord hN x = x (lastIdx hN) := by rfl

@[simp, grind =]
theorem lastCoordCLM_apply (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    lastCoordCLM hN x = lastCoord hN x := by rfl

theorem equatorialProj_def (x : EuclideanSpace ℝ (Fin N)) :
    equatorialProj x = WithLp.toLp 2 (fun i : Fin (N - 1) ↦ x ⟨i.1, by omega⟩) := by rfl

@[simp, grind =]
theorem equatorialProjCLM_apply (x : EuclideanSpace ℝ (Fin N)) :
    equatorialProjCLM x = equatorialProj x := by rfl

theorem equatorialJoin_def (x' : EuclideanSpace ℝ (Fin (N - 1))) (t : ℝ) :
    equatorialJoin x' t =
      WithLp.toLp 2 (fun i : Fin N ↦ if h : i.1 < N - 1 then x' ⟨i.1, h⟩ else t) := by rfl

@[simp, grind =]
theorem equatorialJoinCLM_apply (p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ) :
    equatorialJoinCLM p = equatorialJoin p.1 p.2 := by rfl

theorem heightPotential_def (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    heightPotential hN x = lastCoord hN x := by rfl

@[simp, grind =]
theorem heightPotential_apply (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    heightPotential hN x = lastCoord hN x := by rfl

theorem reflectLast_def (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    reflectLast hN x = equatorialJoin (equatorialProj x) (-lastCoord hN x) := by rfl

theorem axialProj_def (hN : 2 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    axialProj hN x =
      equatorialJoin (‖equatorialProj x‖ • eFirstEq hN) (lastCoord (by omega) x) := by rfl

theorem equatorialCircleLift_def (hN : 2 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    equatorialCircleLift hN x =
      equatorialJoin (Real.sqrt (1 - lastCoord (by omega) x ^ 2) • eFirstEq hN)
        (lastCoord (by omega) x) := by rfl

theorem mem_unitEquator_iff (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ unitEquator hN ↔ x ∈ Metric.sphere 0 1 ∧ lastCoord hN x = 0 := Iff.rfl

@[simp, grind =]
theorem equatorialProj_apply (x : EuclideanSpace ℝ (Fin N)) (i : Fin (N - 1)) :
    equatorialProj x i = x ⟨i.1, by omega⟩ := by rfl

@[simp, grind =]
theorem equatorialProj_equatorialJoin (x' : EuclideanSpace ℝ (Fin (N - 1))) (t : ℝ) :
    equatorialProj (equatorialJoin (N := N) x' t) = x' := by
  refine PiLp.ext fun i ↦ ?_
  have hi : i.1 < N - 1 := i.2
  change (if h : (⟨i.1, by omega⟩ : Fin N).1 < N - 1 then x' ⟨i.1, h⟩ else t) = x' i
  split_ifs with h'
  · rfl
  · simp [hi] at h'

@[simp, grind =]
theorem lastCoord_equatorialJoin (hN : 1 ≤ N) (x' : EuclideanSpace ℝ (Fin (N - 1))) (t : ℝ) :
    lastCoord hN (equatorialJoin x' t) = t := by
  have hl : ¬ (lastIdx hN).1 < N - 1 := by simp [lastIdx]
  change (if h : (lastIdx hN).1 < N - 1 then x' ⟨_, h⟩ else t) = t
  split_ifs
  rfl

@[simp, grind =]
theorem equatorialJoin_equatorialProj_lastCoord (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    equatorialJoin (equatorialProj x) (lastCoord hN x) = x := by
  refine PiLp.ext fun i ↦ ?_
  change (if h : i.1 < N - 1 then x ⟨i.1, by omega⟩ else x (lastIdx hN)) = x i
  split_ifs with h
  · rfl
  · exact congrArg x (Fin.ext (by dsimp [lastIdx]; omega))

theorem equatorialJoin_add (x' y' : EuclideanSpace ℝ (Fin (N - 1))) (s t : ℝ) :
    equatorialJoin (N := N) (x' + y') (s + t) =
      equatorialJoin (N := N) x' s + equatorialJoin (N := N) y' t := by
  simpa [equatorialJoinCLM_apply] using (equatorialJoinCLM (N := N)).map_add (x', s) (y', t)

theorem equatorialJoin_sub (x' y' : EuclideanSpace ℝ (Fin (N - 1))) (s t : ℝ) :
    equatorialJoin (N := N) (x' - y') (s - t) =
      equatorialJoin (N := N) x' s - equatorialJoin (N := N) y' t := by
  simpa [equatorialJoinCLM_apply] using (equatorialJoinCLM (N := N)).map_sub (x', s) (y', t)

theorem equatorialJoin_smul (c : ℝ) (x' : EuclideanSpace ℝ (Fin (N - 1))) (t : ℝ) :
    equatorialJoin (N := N) (c • x') (c * t) = c • equatorialJoin (N := N) x' t := by
  simpa [equatorialJoinCLM_apply, smul_eq_mul] using (equatorialJoinCLM (N := N)).map_smul c (x', t)

theorem equatorialJoin_zero : equatorialJoin (N := N) 0 0 = 0 := by
  simpa [equatorialJoinCLM_apply] using (equatorialJoinCLM (N := N)).map_zero

@[simp]
theorem norm_eLast (hN : 1 ≤ N) : ‖eLast hN‖ = 1 := by
  simp [eLast]

@[simp]
theorem norm_eFirstEq (hN : 2 ≤ N) : ‖eFirstEq hN‖ = 1 := by
  simp [eFirstEq]

@[simp]
theorem lastCoord_eLast (hN : 1 ≤ N) : lastCoord hN (eLast hN) = 1 := by
  simp [lastCoord, eLast]

@[simp]
theorem equatorialProj_eLast (hN : 1 ≤ N) : equatorialProj (eLast hN) = 0 := by
  refine PiLp.ext fun i ↦ ?_
  have hne : (⟨i.1, by omega⟩ : Fin N) ≠ lastIdx hN := by
    intro h; have := congrArg Fin.val h; dsimp [lastIdx] at this; omega
  change (eLast hN) ⟨i.1, by omega⟩ = 0
  simp [eLast, hne]

theorem lastIdx_val (hN : 1 ≤ N) : (lastIdx hN).1 = N - 1 := by rfl

theorem eLast_def (hN : 1 ≤ N) : eLast hN = EuclideanSpace.single (lastIdx hN) 1 := by rfl

@[simp]
theorem eLast_apply_lastIdx (hN : 1 ≤ N) : eLast hN (lastIdx hN) = 1 := by
  simp [eLast]

@[simp]
theorem eLast_apply_ne (hN : 1 ≤ N) {i : Fin N} (hi : i ≠ lastIdx hN) : eLast hN i = 0 := by
  simp [eLast, hi]

@[simp]
theorem lastCoord_single_lastIdx (hN : 1 ≤ N) (c : ℝ) :
    lastCoord hN (EuclideanSpace.single (lastIdx hN) c) = c := by
  simp [lastCoord]

@[simp]
theorem lastCoord_single_ne (hN : 1 ≤ N) {i : Fin N} (hi : i ≠ lastIdx hN) (c : ℝ) :
    lastCoord hN (EuclideanSpace.single i c) = 0 := by
  simp [lastCoord, Ne.symm hi]

@[simp]
theorem reflectLast_eLast (hN : 1 ≤ N) : reflectLast hN (eLast hN) = -eLast hN := by
  rw [reflectLast_def, equatorialProj_eLast, lastCoord_eLast]
  refine PiLp.ext fun i ↦ ?_
  change (if h : i.1 < N - 1 then (0 : EuclideanSpace ℝ (Fin (N - 1))) ⟨i.1, h⟩ else -1) =
    -(eLast hN) i
  by_cases hi : i = lastIdx hN
  · subst hi
    have hl : ¬ (lastIdx hN).1 < N - 1 := by simp [lastIdx]
    split_ifs
    simp [eLast]
  · have hlt : i.1 < N - 1 := by
      have : i.1 ≠ (lastIdx hN).1 := fun h ↦ hi (Fin.ext h)
      dsimp [lastIdx] at this
      omega
    split_ifs
    simp [eLast, hi]

theorem inner_eLast_right (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    ⟪x, eLast hN⟫ = lastCoord hN x := by
  simp [eLast, lastCoord, PiLp.inner_apply]

theorem inner_eLast_left (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    ⟪eLast hN, x⟫ = lastCoord hN x := by
  rw [real_inner_comm, inner_eLast_right]

theorem norm_sq_equatorialJoin (hN : 1 ≤ N) (x' : EuclideanSpace ℝ (Fin (N - 1))) (t : ℝ) :
    ‖equatorialJoin (N := N) x' t‖ ^ 2 = ‖x'‖ ^ 2 + t ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  have h1 : ∑ i : Fin m, ‖equatorialJoin (N := m + 1) x' t i.castSucc‖ ^ 2 = ‖x'‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i.castSucc : Fin (m + 1)).1 < (m + 1) - 1 := by simp
    change ‖(if h : (i.castSucc : Fin (m + 1)).1 < (m + 1) - 1
      then x' ⟨_, h⟩ else t)‖ ^ 2 = ‖x' i‖ ^ 2
    split_ifs
    rfl
  have h2 : ‖equatorialJoin (N := m + 1) x' t (Fin.last m)‖ ^ 2 = t ^ 2 := by
    have hl : ¬ (Fin.last m : Fin (m + 1)).1 < (m + 1) - 1 := by simp
    change ‖(if h : (Fin.last m : Fin (m + 1)).1 < (m + 1) - 1
      then x' ⟨_, h⟩ else t)‖ ^ 2 = t ^ 2
    split_ifs
    rw [Real.norm_eq_abs, sq_abs]
  rw [h1, h2]

theorem norm_sq_eq_equatorialProj_add_lastCoord (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    ‖x‖ ^ 2 = ‖equatorialProj x‖ ^ 2 + lastCoord hN x ^ 2 := by
  conv_lhs => rw [← equatorialJoin_equatorialProj_lastCoord hN x]
  exact norm_sq_equatorialJoin hN _ _

theorem norm_equatorialProjCLM_le_one : ‖(equatorialProjCLM (N := N))‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_equatorialProj_le (x : EuclideanSpace ℝ (Fin N)) : ‖equatorialProj x‖ ≤ ‖x‖ := by
  rw [← equatorialProjCLM_apply]
  exact ((equatorialProjCLM (N := N)).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg x) norm_equatorialProjCLM_le_one)

theorem abs_lastCoord_le_norm (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    |lastCoord hN x| ≤ ‖x‖ := by
  rw [lastCoord_def, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le x (lastIdx hN)

@[simp, grind =]
theorem equatorialProj_reflectLast (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    equatorialProj (reflectLast hN x) = equatorialProj x := by
  rw [reflectLast_def, equatorialProj_equatorialJoin]

@[simp, grind =]
theorem lastCoord_reflectLast (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    lastCoord hN (reflectLast hN x) = -lastCoord hN x := by
  rw [reflectLast_def, lastCoord_equatorialJoin]

@[simp]
theorem reflectLast_reflectLast (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    reflectLast hN (reflectLast hN x) = x := by
  rw [reflectLast_def, equatorialProj_reflectLast, lastCoord_reflectLast,
    neg_neg, equatorialJoin_equatorialProj_lastCoord]

@[simp]
theorem norm_reflectLast (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    ‖reflectLast hN x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_equatorialProj_add_lastCoord hN,
    equatorialProj_reflectLast, lastCoord_reflectLast, neg_sq,
    ← norm_sq_eq_equatorialProj_add_lastCoord hN]

/-- `reflectLast hN` as a linear isometry equivalence on $\mathbb{R}^N$. -/
def reflectLastLIE (hN : 1 ≤ N) : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun := reflectLast hN
  invFun := reflectLast hN
  left_inv := reflectLast_reflectLast hN
  right_inv := reflectLast_reflectLast hN
  map_add' x y := by
    rw [reflectLast_def, reflectLast_def, reflectLast_def, ← equatorialProjCLM_apply, map_add,
      equatorialProjCLM_apply, equatorialProjCLM_apply, ← lastCoordCLM_apply, map_add,
      lastCoordCLM_apply, lastCoordCLM_apply, neg_add, equatorialJoin_add]
  map_smul' c x := by
    rw [reflectLast_def, reflectLast_def, RingHom.id_apply, ← equatorialProjCLM_apply, map_smul,
      equatorialProjCLM_apply, ← lastCoordCLM_apply, map_smul, lastCoordCLM_apply, smul_eq_mul,
      show -(c * lastCoord hN x) = c * (-lastCoord hN x) by ring, equatorialJoin_smul]
  norm_map' := norm_reflectLast hN

@[simp, grind =]
theorem reflectLastLIE_apply (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    reflectLastLIE hN x = reflectLast hN x := by rfl

@[simp]
theorem reflectLastLIE_symm (hN : 1 ≤ N) :
    (reflectLastLIE hN).symm = reflectLastLIE hN := by rfl

theorem reflectLast_eq_self_iff (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin N)} :
    reflectLast hN x = x ↔ lastCoord hN x = 0 := by
  constructor
  · intro h
    have := congrArg (lastCoord hN) h
    rw [lastCoord_reflectLast] at this
    linarith
  · intro hx
    rw [reflectLast_def, hx, neg_zero, ← hx, equatorialJoin_equatorialProj_lastCoord]

@[simp, grind =]
theorem equatorialProj_axialProj (hN : 2 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    equatorialProj (axialProj hN x) = ‖equatorialProj x‖ • eFirstEq hN := by
  rw [axialProj_def, equatorialProj_equatorialJoin]

@[simp, grind =]
theorem lastCoord_axialProj (hN : 2 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    lastCoord (by omega) (axialProj hN x) = lastCoord (by omega) x := by
  rw [axialProj_def, lastCoord_equatorialJoin]

@[simp]
theorem norm_axialProj (hN : 2 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    ‖axialProj hN x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sq_eq_equatorialProj_add_lastCoord (by omega),
    equatorialProj_axialProj, lastCoord_axialProj, norm_smul, norm_eFirstEq, mul_one,
    Real.norm_eq_abs, sq_abs, ← norm_sq_eq_equatorialProj_add_lastCoord (by omega)]

@[simp]
theorem axialProj_axialProj (hN : 2 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    axialProj hN (axialProj hN x) = axialProj hN x := by
  rw [axialProj_def, equatorialProj_axialProj, lastCoord_axialProj, norm_smul,
    norm_eFirstEq, mul_one, norm_norm, ← axialProj_def]

theorem axialProj_reflectLast (hN : 2 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    axialProj hN (reflectLast (by omega) x) = reflectLast (by omega) (axialProj hN x) := by
  rw [axialProj_def, reflectLast_def, equatorialProj_equatorialJoin, lastCoord_equatorialJoin,
    reflectLast_def, axialProj_def, equatorialProj_equatorialJoin, lastCoord_equatorialJoin]

theorem equatorialCircleLift_mem_sphere (hN : 2 ≤ N) {x : EuclideanSpace ℝ (Fin N)}
    (hx : |lastCoord (by omega) x| ≤ 1) :
    equatorialCircleLift hN x ∈ Metric.sphere 0 1 := by
  have hsq_le : lastCoord (by omega) x ^ 2 ≤ 1 := by
    nlinarith [sq_abs (lastCoord (by omega) x), abs_nonneg (lastCoord (by omega) x)]
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    equatorialCircleLift_def, norm_sq_equatorialJoin (by omega), norm_smul, norm_eFirstEq, mul_one,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sub_nonneg.mpr hsq_le)]
  ring

theorem equatorialCircleLift_eq_axialProj_of_mem_sphere (hN : 2 ≤ N)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Metric.sphere 0 1) :
    equatorialCircleLift hN x = axialProj hN x := by
  rw [mem_sphere_zero_iff_norm] at hx
  have hsq : ‖equatorialProj x‖ ^ 2 = 1 - lastCoord (by omega) x ^ 2 := by
    have h := norm_sq_eq_equatorialProj_add_lastCoord (by omega) x
    rw [hx, one_pow] at h
    linarith
  rw [equatorialCircleLift_def, axialProj_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]

theorem equatorialJoin_zero_mem_unitEquator_iff (hN : 1 ≤ N)
    (x' : EuclideanSpace ℝ (Fin (N - 1))) :
    equatorialJoin x' 0 ∈ unitEquator hN ↔ ‖x'‖ = 1 := by
  rw [mem_unitEquator_iff, mem_sphere_zero_iff_norm, lastCoord_equatorialJoin,
    ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    norm_sq_equatorialJoin hN]
  simp

theorem reflectLast_mem_ball_iff (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin N)} {R : ℝ} :
    reflectLast hN x ∈ Metric.ball 0 R ↔ x ∈ Metric.ball 0 R := by
  simp only [mem_ball_zero_iff, norm_reflectLast]

theorem reflectLast_mem_closedBall_iff (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin N)} {R : ℝ} :
    reflectLast hN x ∈ Metric.closedBall 0 R ↔ x ∈ Metric.closedBall 0 R := by
  simp only [mem_closedBall_zero_iff, norm_reflectLast]

theorem reflectLast_mem_sphere_iff (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin N)} {R : ℝ} :
    reflectLast hN x ∈ Metric.sphere 0 R ↔ x ∈ Metric.sphere 0 R := by
  simp only [mem_sphere_zero_iff_norm, norm_reflectLast]

theorem axialProj_mem_ball_iff (hN : 2 ≤ N) {x : EuclideanSpace ℝ (Fin N)} {R : ℝ} :
    axialProj hN x ∈ Metric.ball 0 R ↔ x ∈ Metric.ball 0 R := by
  simp only [mem_ball_zero_iff, norm_axialProj]

theorem axialProj_mem_closedBall_iff (hN : 2 ≤ N) {x : EuclideanSpace ℝ (Fin N)} {R : ℝ} :
    axialProj hN x ∈ Metric.closedBall 0 R ↔ x ∈ Metric.closedBall 0 R := by
  simp only [mem_closedBall_zero_iff, norm_axialProj]

theorem axialProj_mem_sphere_iff (hN : 2 ≤ N) {x : EuclideanSpace ℝ (Fin N)} {R : ℝ} :
    axialProj hN x ∈ Metric.sphere 0 R ↔ x ∈ Metric.sphere 0 R := by
  simp only [mem_sphere_zero_iff_norm, norm_axialProj]

theorem equatorialJoin_mem_closedBall_iff (hN : 1 ≤ N) {x' : EuclideanSpace ℝ (Fin (N - 1))}
    {t R : ℝ} (hR : 0 ≤ R) :
    equatorialJoin (N := N) x' t ∈ Metric.closedBall 0 R ↔ ‖x'‖ ^ 2 + t ^ 2 ≤ R ^ 2 := by
  rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) hR, norm_sq_equatorialJoin hN]

theorem equatorialJoin_mem_ball_iff (hN : 1 ≤ N) {x' : EuclideanSpace ℝ (Fin (N - 1))}
    {t R : ℝ} (hR : 0 < R) :
    equatorialJoin (N := N) x' t ∈ Metric.ball 0 R ↔ ‖x'‖ ^ 2 + t ^ 2 < R ^ 2 := by
  rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) hR.le, norm_sq_equatorialJoin hN]

theorem continuous_equatorialJoin :
    Continuous (fun p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ ↦ equatorialJoin (N := N) p.1 p.2) := by
  have hfun : (fun p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ ↦ equatorialJoin (N := N) p.1 p.2) =
      (equatorialJoinCLM (N := N)) := funext fun p ↦ (equatorialJoinCLM_apply p).symm
  rw [hfun]
  exact (equatorialJoinCLM (N := N)).continuous

theorem contDiff_equatorialJoin {n : ℕ∞ω} :
    ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ ↦
      equatorialJoin (N := N) p.1 p.2) := by
  have hfun : (fun p : EuclideanSpace ℝ (Fin (N - 1)) × ℝ ↦ equatorialJoin (N := N) p.1 p.2) =
      (equatorialJoinCLM (N := N)) := funext fun p ↦ (equatorialJoinCLM_apply p).symm
  rw [hfun]
  exact (equatorialJoinCLM (N := N)).contDiff

theorem continuous_reflectLast (hN : 1 ≤ N) : Continuous (reflectLast hN) :=
  (reflectLastLIE hN).continuous

theorem continuous_axialProj (hN : 2 ≤ N) : Continuous (axialProj hN) := by
  have hfun : axialProj hN = fun x ↦
      equatorialJoin (‖equatorialProjCLM x‖ • eFirstEq hN) (lastCoordCLM (by omega) x) := by
    funext x; rw [axialProj_def, equatorialProjCLM_apply, lastCoordCLM_apply]
  rw [hfun]
  exact continuous_equatorialJoin.comp
    (((continuous_norm.comp (equatorialProjCLM (N := N)).continuous).smul continuous_const).prodMk
      (lastCoordCLM (by omega)).continuous)

theorem continuous_equatorialCircleLift (hN : 2 ≤ N) : Continuous (equatorialCircleLift hN) := by
  have hfun : equatorialCircleLift hN = fun x ↦
      equatorialJoin (Real.sqrt (1 - (lastCoordCLM (by omega) x) ^ 2) • eFirstEq hN)
        (lastCoordCLM (by omega) x) := by
    funext x; rw [equatorialCircleLift_def, lastCoordCLM_apply]
  rw [hfun]
  exact continuous_equatorialJoin.comp
    ((((continuous_const.sub ((lastCoordCLM (by omega)).continuous.pow 2)).sqrt).smul
      continuous_const).prodMk (lastCoordCLM (by omega)).continuous)

theorem contDiff_heightPotential (hN : 1 ≤ N) {n : ℕ∞ω} : ContDiff ℝ n (heightPotential hN) := by
  have hfun : heightPotential hN = (lastCoordCLM hN) :=
    funext fun x ↦ (lastCoordCLM_apply hN x).symm
  rw [hfun]
  exact (lastCoordCLM hN).contDiff

theorem hasFDerivAt_heightPotential (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (heightPotential hN) (lastCoordCLM hN) x := by
  have hfun : heightPotential hN = (lastCoordCLM hN) :=
    funext fun y ↦ (lastCoordCLM_apply hN y).symm
  rw [hfun]
  exact (lastCoordCLM hN).hasFDerivAt

theorem fderiv_heightPotential (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (heightPotential hN) x = lastCoordCLM hN :=
  (hasFDerivAt_heightPotential hN x).fderiv

theorem fderivWithin_heightPotential (hN : 1 ≤ N) {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : UniqueDiffOn ℝ S) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ S) :
    fderivWithin ℝ (heightPotential hN) S x = lastCoordCLM hN :=
  (hasFDerivAt_heightPotential hN x).hasFDerivWithinAt.fderivWithin (hS x hx)

theorem laplacian_heightPotential (hN : 1 ≤ N) (x : EuclideanSpace ℝ (Fin N)) :
    Δ (heightPotential hN) x = 0 := by
  have hfun : heightPotential hN = (lastCoordCLM hN) :=
    funext fun y ↦ (lastCoordCLM_apply hN y).symm
  have hfd : fderiv ℝ (lastCoordCLM hN) = fun _ ↦ lastCoordCLM hN :=
    funext fun _ ↦ (lastCoordCLM hN).fderiv
  rw [hfun, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin N) ℝ)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply, hfd, fderiv_const_apply]
  simp

/-- Squared operator norm of a linear functional on $\mathbb{R}^N$ as the sum of squared coordinate
values `∑ i, (L (EuclideanSpace.single i 1)) ^ 2`. -/
theorem norm_sq_clm_eq_sum_single (L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = ∑ i : Fin N, (L (EuclideanSpace.single i 1)) ^ 2 := by
  let w : EuclideanSpace ℝ (Fin N) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm L
  have hnorm : ‖L‖ = ‖w‖ :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.norm_map L).symm
  rw [hnorm, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hL : L (EuclideanSpace.single i 1) = ⟪w, EuclideanSpace.single i 1⟫ := by
    have := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).apply_symm_apply L
    exact (congrArg (fun M : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦
      M (EuclideanSpace.single i 1)) this).symm
  rw [hL, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial,
    Real.norm_eq_abs, sq_abs]

theorem abs_clm_single_le_norm (L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) (i : Fin N) :
    |L (EuclideanSpace.single i 1)| ≤ ‖L‖ := by
  simpa [Real.norm_eq_abs] using (L.le_opNorm (EuclideanSpace.single i 1)).trans_eq (by simp)

theorem norm_clm_le_sum_abs_single (L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ i : Fin N, |L (EuclideanSpace.single i 1)| := by
  have hsq : ‖L‖ ^ 2 ≤ (∑ i : Fin N, |L (EuclideanSpace.single i 1)|) ^ 2 := by
    rw [norm_sq_clm_eq_sum_single]
    have := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (Fin N)))
      (fun i _ ↦ abs_nonneg (L (EuclideanSpace.single i 1)))
    simpa [sq_abs] using this
  exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp hsq

/-- Positive witness for `unitEquator`: `(e_1', 0) ∈ ℰ` when `N ≥ 2`. -/
theorem equatorialJoin_eFirstEq_mem_unitEquator (hN : 2 ≤ N) :
    equatorialJoin (N := N) (eFirstEq hN) 0 ∈ unitEquator (by omega) := by
  refine ⟨?_, lastCoord_equatorialJoin (by omega) _ _⟩
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    norm_sq_equatorialJoin (by omega), norm_eFirstEq hN]
  norm_num

/-- Negative witness for `unitEquator`: `e_N ∉ ℰ` because `lastCoord hN (eLast hN) = 1 ≠ 0`. -/
theorem eLast_notMem_unitEquator (hN : 1 ≤ N) : eLast hN ∉ unitEquator hN := by
  intro h
  have := h.2
  rw [lastCoord_eLast hN] at this
  exact one_ne_zero this

/-- Lift a linear isometry equivalence `R` on $\mathbb{R}^{N-1}$ to $\mathbb{R}^N$ by acting on
`equatorialProj` and fixing `lastCoord`. -/
def liftEquatorialLIE (hN : 1 ≤ N)
    (R : EuclideanSpace ℝ (Fin (N - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N - 1))) :
    EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun x := equatorialJoin (R (equatorialProj x)) (lastCoord hN x)
  invFun x := equatorialJoin (R.symm (equatorialProj x)) (lastCoord hN x)
  left_inv x := by
    simp [equatorialJoin_equatorialProj_lastCoord]
  right_inv x := by
    simp [equatorialJoin_equatorialProj_lastCoord]
  map_add' x y := by
    rw [← equatorialProjCLM_apply, map_add, equatorialProjCLM_apply, equatorialProjCLM_apply,
      map_add, ← lastCoordCLM_apply, map_add, lastCoordCLM_apply, lastCoordCLM_apply,
      equatorialJoin_add]
  map_smul' c x := by
    rw [RingHom.id_apply, ← equatorialProjCLM_apply, map_smul, equatorialProjCLM_apply, map_smul,
      ← lastCoordCLM_apply, map_smul, lastCoordCLM_apply, smul_eq_mul, equatorialJoin_smul]
  norm_map' x := by
    change ‖equatorialJoin (R (equatorialProj x)) (lastCoord hN x)‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_equatorialJoin hN,
      LinearIsometryEquiv.norm_map, ← norm_sq_eq_equatorialProj_add_lastCoord hN]

@[simp, grind =]
theorem equatorialProj_liftEquatorialLIE (hN : 1 ≤ N)
    (R : EuclideanSpace ℝ (Fin (N - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N - 1)))
    (x : EuclideanSpace ℝ (Fin N)) :
    equatorialProj (liftEquatorialLIE hN R x) = R (equatorialProj x) := by
  change equatorialProj (equatorialJoin (R (equatorialProj x)) (lastCoord hN x)) = _
  rw [equatorialProj_equatorialJoin]

@[simp, grind =]
theorem lastCoord_liftEquatorialLIE (hN : 1 ≤ N)
    (R : EuclideanSpace ℝ (Fin (N - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N - 1)))
    (x : EuclideanSpace ℝ (Fin N)) :
    lastCoord hN (liftEquatorialLIE hN R x) = lastCoord hN x := by
  change lastCoord hN (equatorialJoin (R (equatorialProj x)) (lastCoord hN x)) = _
  rw [lastCoord_equatorialJoin]

@[simp]
theorem liftEquatorialLIE_eLast (hN : 1 ≤ N)
    (R : EuclideanSpace ℝ (Fin (N - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N - 1))) :
    liftEquatorialLIE hN R (eLast hN) = eLast hN := by
  change equatorialJoin (R (equatorialProj (eLast hN))) (lastCoord hN (eLast hN)) = eLast hN
  rw [equatorialProj_eLast, map_zero, ← equatorialProj_eLast hN,
    equatorialJoin_equatorialProj_lastCoord]

/-- Any equatorial vector $x' \in \mathbb{R}^{N-1}$ ($N \ge 2$) is mapped to $\|x'\| e_1'$ by an
orthogonal transformation (Householder reflection) on $\mathbb{R}^{N-1}$. -/
theorem exists_equatorialLIE_eq_norm_eFirstEq (hN : 2 ≤ N)
    (x' : EuclideanSpace ℝ (Fin (N - 1))) :
    ∃ R : EuclideanSpace ℝ (Fin (N - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N - 1)),
      R x' = ‖x'‖ • eFirstEq hN := by
  set y' : EuclideanSpace ℝ (Fin (N - 1)) := ‖x'‖ • eFirstEq hN
  have hy_norm : ‖y'‖ = ‖x'‖ := by
    simp [y', norm_smul]
  by_cases hxy : x' = y'
  · exact ⟨LinearIsometryEquiv.refl ℝ _, hxy⟩
  · set w : EuclideanSpace ℝ (Fin (N - 1)) := x' - y'
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hxy
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    set u : EuclideanSpace ℝ (Fin (N - 1)) := ‖w‖⁻¹ • w
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    let f : EuclideanSpace ℝ (Fin (N - 1)) → EuclideanSpace ℝ (Fin (N - 1)) :=
      fun z ↦ z - (2 * ⟪u, z⟫) • u
    have hf_inv : ∀ z, f (f z) = z := fun z ↦ by
      dsimp only [f]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
      have h2 : 2 * (⟪u, z⟫ - 2 * ⟪u, z⟫) = -(2 * ⟪u, z⟫) := by ring
      rw [h2, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hf_norm : ∀ z, ‖f z‖ = ‖z‖ := fun z ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
      dsimp only [f]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu_norm, mul_one, sq_abs,
        inner_smul_right, real_inner_comm z u]
      ring
    refine ⟨{
      toFun := f
      invFun := f
      left_inv := hf_inv
      right_inv := hf_inv
      map_add' := fun z₁ z₂ ↦ by
        dsimp only [f]; rw [inner_add_right, mul_add, add_smul]; abel
      map_smul' := fun c z ↦ by
        dsimp only [f]
        rw [RingHom.id_apply, inner_smul_right, smul_sub]
        have hs : (2 * (c * ⟪u, z⟫)) • u = c • (2 * ⟪u, z⟫) • u := by
          rw [mul_left_comm 2 c, mul_smul]
        rw [hs]
      norm_map' := hf_norm }, ?_⟩
    change f x' = y'
    dsimp only [f, u]
    rw [inner_smul_left, starRingEnd_apply, star_trivial, smul_smul]
    have hwx : 2 * ⟪w, x'⟫ = ‖w‖ ^ 2 := by
      dsimp only [w]
      rw [norm_sub_sq_real, hy_norm, inner_sub_left, real_inner_self_eq_norm_sq,
        real_inner_comm y' x']
      ring
    have hcoeff : 2 * (‖w‖⁻¹ * ⟪w, x'⟫) * ‖w‖⁻¹ = 1 := by
      have hsq : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 hw_pos.ne'
      calc 2 * (‖w‖⁻¹ * ⟪w, x'⟫) * ‖w‖⁻¹ = (2 * ⟪w, x'⟫) / ‖w‖ ^ 2 := by ring
        _ = 1 := by rw [hwx, div_self hsq]
    rw [hcoeff, one_smul]
    dsimp only [w]
    abel

end Papers.arxiv_2212_00413
