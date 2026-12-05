module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Schnabel, Wolfhard Janke, "A simple
   algorithm for uniform sampling on the surface of a hypersphere", arXiv:2204.14004v2,
   https://arxiv.org/abs/2204.14004v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14004.Basic
public import TauCeti.Data.Fin.Tuple.Spacing

import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.MeasureTheory.Group.TupleSpacings

/-!
# Sibuya and Schnabel–Janke Hypersphere / Hyperball Sampling Algorithms

This module defines Sibuya's method (§2.1) and the Schnabel–Janke even-sphere, even-ball,
and odd-sphere sampling maps (§2, Appendix A), together with their exact algebraic
identities (Eqs. (8)–(14), (18)–(21)), unit-norm and ball-membership guarantees, and
measurability proofs.

## Main declarations

- `sibuyaVec`, `sibuyaPoint`: Sibuya's even-dimensional sphere sampler (§2.1, Eqs. (12)–(13)).
- `sortedDiskPairs`, `sortedSqNorm`, `prevSortedSqNorm`: disk pairs sorted by squared radius.
- `schnabelJankeEvenSphere`, `schnabelJankeEvenSpherePoint`: even-dimensional sphere sampler
  (§2, Eqs. (8)–(10)).
- `schnabelJankeEvenBall`: even-dimensional unit-ball sampler (§2, Eq. (11)).
- `schnabelJankeOddSpherePoint`, `schnabelJankeOddSphereDropFirst`: odd-dimensional sphere
  samplers (§2, L125; Appendix A, `rand_vect_basic_odd`).
- `schnabelJankeEvenSphere_eq_polar`, `schnabelJankeEvenSphere_eq_recursion`,
  `norm_schnabelJankeEvenSphere_eq_one`, `schnabelJankeEvenBall_eq_smul_sphere`.
-/

namespace Papers.arxiv_2204_14004

open Metric Real Finset

public section

/-! ### Section 2.1: Sibuya's method for even n -/

/-- Sibuya's vector in `ℝ^(2(m+1))` built from `m + 1` unit-circle points `u` and the ordered
spacings of `m` real inputs `v`. -/
noncomputable def sibuyaVec {m : ℕ}
    (u : Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (v : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin (2 * (m + 1))) :=
  pairBlock (fun i ↦
    √(TauCeti.tupleSpacings 0 1 (fun k ↦ TauCeti.orderStatistic k v) i) •
      (u i : EuclideanSpace ℝ (Fin 2)))

theorem sibuyaVec_def {m : ℕ}
    (u : Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (v : Fin m → ℝ) :
    sibuyaVec u v = pairBlock (fun i ↦
      √(TauCeti.tupleSpacings 0 1 (fun k ↦ TauCeti.orderStatistic k v) i) •
        (u i : EuclideanSpace ℝ (Fin 2))) := by
  rfl

/-- Sphere-valued Sibuya map sending `m + 1` circle points and `m` scalars to `S^(2m+1)`. -/
noncomputable def sibuyaPoint {m : ℕ}
    (u : Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (v : Fin m → ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin (2 * (m + 1)))) 1 :=
  TauCeti.sphereDirection (defaultSpherePoint (2 * (m + 1))) (sibuyaVec u v)

theorem sibuyaPoint_def {m : ℕ}
    (u : Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (v : Fin m → ℝ) :
    sibuyaPoint u v =
      TauCeti.sphereDirection (defaultSpherePoint (2 * (m + 1))) (sibuyaVec u v) := by
  rfl

theorem tupleSpacings_orderStatistic_nonneg {m : ℕ} {v : Fin m → ℝ}
    (hv : ∀ k, v k ∈ Set.Icc (0 : ℝ) 1) (i : Fin (m + 1)) :
    0 ≤ TauCeti.tupleSpacings 0 1 (fun k ↦ TauCeti.orderStatistic k v) i := by
  have hmono : Monotone (fun k ↦ TauCeti.orderStatistic k v) := by
    intro a b hab
    simp only [TauCeti.orderStatistic_def]
    exact Tuple.monotone_sort v hab
  cases m with
  | zero =>
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simp [TauCeti.tupleSpacings_empty]
  | succ m =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [TauCeti.tupleSpacings_zero, sub_zero, TauCeti.orderStatistic_def]
      exact (hv (Tuple.sort v 0)).1
    · refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · have hls : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
        rw [hls, TauCeti.tupleSpacings_last, sub_nonneg, TauCeti.orderStatistic_def]
        exact (hv (Tuple.sort v (Fin.last m))).2
      · rw [TauCeti.tupleSpacings_castSucc_succ, sub_nonneg]
        exact hmono (by simp [Fin.le_iff_val_le_val])

theorem norm_sibuyaVec_eq_one {m : ℕ}
    (u : Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {v : Fin m → ℝ}
    (hv : ∀ k, v k ∈ Set.Icc (0 : ℝ) 1) :
    ‖sibuyaVec u v‖ = 1 := by
  have hnsq : ‖sibuyaVec u v‖ ^ 2 = 1 := by
    rw [sibuyaVec_def, norm_sq_pairBlock]
    have hterm : ∀ i : Fin (m + 1),
        ‖√(TauCeti.tupleSpacings 0 1 (fun k ↦ TauCeti.orderStatistic k v) i) •
            (u i : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
          TauCeti.tupleSpacings 0 1 (fun k ↦ TauCeti.orderStatistic k v) i := by
      intro i
      have hu : ‖(u i : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (tupleSpacings_orderStatistic_nonneg hv i)]
    simp_rw [hterm]
    rw [TauCeti.sum_tupleSpacings, sub_zero]
  nlinarith [norm_nonneg (sibuyaVec u v)]

theorem measurable_sibuyaVec {m : ℕ} :
    Measurable (fun q : (Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × (Fin m → ℝ) ↦
      sibuyaVec q.1 q.2) := by
  refine measurable_pairBlock.comp (Measurable.of_eval fun i ↦ ?_)
  have hsp : Measurable (fun v : Fin m → ℝ ↦
      TauCeti.tupleSpacings 0 1 (fun k ↦ TauCeti.orderStatistic k v) i) :=
    (measurable_pi_apply i).comp
      ((TauCeti.measurable_tupleSpacings 0 1).comp
        (Measurable.of_eval fun k ↦ TauCeti.measurable_orderStatistic k))
  exact (Real.continuous_sqrt.measurable.comp (hsp.comp measurable_snd)).smul
    (continuous_subtype_val.measurable.comp ((measurable_pi_apply i).comp measurable_fst))

theorem measurable_sibuyaPoint {m : ℕ} :
    Measurable (fun q : (Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × (Fin m → ℝ) ↦
      sibuyaPoint q.1 q.2) :=
  (TauCeti.measurable_sphereDirection _).comp measurable_sibuyaVec

/-! ### Section 2: Schnabel–Janke hypersphere and hyperball algorithms -/

/-- Sort `m` disk points in `ℝ²` by nondecreasing squared Euclidean norm `S_i = a_i² + b_i²`. -/
noncomputable def sortedDiskPairs {m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) :
    EuclideanSpace ℝ (Fin 2) :=
  p (Tuple.sort (fun j ↦ ‖p j‖ ^ 2) i)

theorem sortedDiskPairs_def {m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) :
    sortedDiskPairs p i = p (Tuple.sort (fun j ↦ ‖p j‖ ^ 2) i) := by
  rfl

/-- The `i`-th sorted squared norm `S_i = ‖sortedDiskPairs p i‖²`. -/
noncomputable def sortedSqNorm {m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) : ℝ :=
  ‖sortedDiskPairs p i‖ ^ 2

theorem sortedSqNorm_def {m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) :
    sortedSqNorm p i = ‖sortedDiskPairs p i‖ ^ 2 := by
  rfl

theorem sortedSqNorm_eq_orderStatistic {m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) :
    sortedSqNorm p i = TauCeti.orderStatistic i (fun j ↦ ‖p j‖ ^ 2) := by
  rw [sortedSqNorm, sortedDiskPairs, TauCeti.orderStatistic_def]

theorem sortedSqNorm_mono {m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin 2)) :
    Monotone (sortedSqNorm p) :=
  Tuple.monotone_sort (fun j ↦ ‖p j‖ ^ 2)

/-- The previous sorted squared norm `S_{i-1}`, with `S_0 := 0`. -/
noncomputable def prevSortedSqNorm {m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) : ℝ :=
  if h : 0 < i.1 then sortedSqNorm p ⟨i.1 - 1, by omega⟩ else 0

theorem prevSortedSqNorm_def {m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) :
    prevSortedSqNorm p i = if h : 0 < i.1 then sortedSqNorm p ⟨i.1 - 1, by omega⟩ else 0 := by
  rfl

theorem prevSortedSqNorm_le {m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) :
    prevSortedSqNorm p i ≤ sortedSqNorm p i := by
  unfold prevSortedSqNorm
  split_ifs with h
  · exact sortedSqNorm_mono p (by rw [Fin.le_iff_val_le_val]; dsimp; omega)
  · exact sq_nonneg _

/-- Radial factor `r_i = √((1 - S_{i-1} / S_i) / S_m)` for the even-sphere sampler. -/
noncomputable def schnabelJankeSphereFactor {m : ℕ} (hm : 0 < m)
    (p : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) : ℝ :=
  √((1 - prevSortedSqNorm p i / sortedSqNorm p i) / sortedSqNorm p ⟨m - 1, by omega⟩)

theorem schnabelJankeSphereFactor_def {m : ℕ} (hm : 0 < m)
    (p : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) :
    schnabelJankeSphereFactor hm p i =
      √((1 - prevSortedSqNorm p i / sortedSqNorm p i) / sortedSqNorm p ⟨m - 1, by omega⟩) := by
  rfl

/-- Radial factor `r_i = √(1 - S_{i-1} / S_i)` for the even-ball sampler. -/
noncomputable def schnabelJankeBallFactor {m : ℕ}
    (p : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) : ℝ :=
  √(1 - prevSortedSqNorm p i / sortedSqNorm p i)

theorem schnabelJankeBallFactor_def {m : ℕ}
    (p : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) :
    schnabelJankeBallFactor p i = √(1 - prevSortedSqNorm p i / sortedSqNorm p i) := by
  rfl

/-- Schnabel–Janke even-dimensional sphere sampling vector `X ∈ ℝ^(2m)`. -/
noncomputable def schnabelJankeEvenSphere {m : ℕ} (hm : 0 < m)
    (p : Fin m → EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin (2 * m)) :=
  pairBlock (fun i ↦ schnabelJankeSphereFactor hm p i • sortedDiskPairs p i)

theorem schnabelJankeEvenSphere_def {m : ℕ} (hm : 0 < m)
    (p : Fin m → EuclideanSpace ℝ (Fin 2)) :
    schnabelJankeEvenSphere hm p =
      pairBlock (fun i ↦ schnabelJankeSphereFactor hm p i • sortedDiskPairs p i) := by
  rfl

/-- Sphere-valued Schnabel–Janke even-dimensional sampler in `S_{2m}`. -/
noncomputable def schnabelJankeEvenSpherePoint {m : ℕ} (hm : 0 < m)
    (p : Fin m → EuclideanSpace ℝ (Fin 2)) : sphere (0 : EuclideanSpace ℝ (Fin (2 * m))) 1 :=
  let _ : NeZero (2 * m) := ⟨by omega⟩
  TauCeti.sphereDirection (defaultSpherePoint (2 * m)) (schnabelJankeEvenSphere hm p)

theorem schnabelJankeEvenSpherePoint_def {m : ℕ} (hm : 0 < m)
    (p : Fin m → EuclideanSpace ℝ (Fin 2)) :
    let _ : NeZero (2 * m) := ⟨by omega⟩
    schnabelJankeEvenSpherePoint hm p =
      TauCeti.sphereDirection (defaultSpherePoint (2 * m)) (schnabelJankeEvenSphere hm p) := by
  rfl

/-- Schnabel–Janke even-dimensional ball sampling vector `Y ∈ ℝ^(2m)`. -/
noncomputable def schnabelJankeEvenBall {m : ℕ}
    (p : Fin m → EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin (2 * m)) :=
  pairBlock (fun i ↦ schnabelJankeBallFactor p i • sortedDiskPairs p i)

theorem schnabelJankeEvenBall_def {m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin 2)) :
    schnabelJankeEvenBall p =
      pairBlock (fun i ↦ schnabelJankeBallFactor p i • sortedDiskPairs p i) := by
  rfl

/-- Schnabel–Janke odd-dimensional sphere sampler in `S_{2m-1}` obtained by normalizing the
first `2m - 1` coordinates of the `2m`-dimensional vector. -/
noncomputable def schnabelJankeOddSpherePoint {m : ℕ} (hm : 0 < m)
    (p : Fin m → EuclideanSpace ℝ (Fin 2)) : sphere (0 : EuclideanSpace ℝ (Fin (2 * m - 1))) 1 :=
  let _ : NeZero (2 * m - 1) := ⟨by omega⟩
  TauCeti.sphereDirection (defaultSpherePoint (2 * m - 1))
    (WithLp.toLp 2 (fun i : Fin (2 * m - 1) ↦ schnabelJankeEvenSphere hm p ⟨i.1, by omega⟩))

theorem schnabelJankeOddSpherePoint_def {m : ℕ} (hm : 0 < m)
    (p : Fin m → EuclideanSpace ℝ (Fin 2)) :
    let _ : NeZero (2 * m - 1) := ⟨by omega⟩
    schnabelJankeOddSpherePoint hm p =
      TauCeti.sphereDirection (defaultSpherePoint (2 * m - 1))
        (WithLp.toLp 2 (fun i : Fin (2 * m - 1) ↦
          schnabelJankeEvenSphere hm p ⟨i.1, by omega⟩)) := by
  rfl

/-- Alternative odd-dimensional sampler that drops the first coordinate `X_1` and normalizes
the remaining `2m - 1` coordinates. -/
noncomputable def schnabelJankeOddSphereDropFirst {m : ℕ} (hm : 0 < m)
    (p : Fin m → EuclideanSpace ℝ (Fin 2)) : sphere (0 : EuclideanSpace ℝ (Fin (2 * m - 1))) 1 :=
  let _ : NeZero (2 * m - 1) := ⟨by omega⟩
  TauCeti.sphereDirection (defaultSpherePoint (2 * m - 1))
    (WithLp.toLp 2 (fun i : Fin (2 * m - 1) ↦ schnabelJankeEvenSphere hm p ⟨i.1 + 1, by omega⟩))

theorem schnabelJankeOddSphereDropFirst_def {m : ℕ} (hm : 0 < m)
    (p : Fin m → EuclideanSpace ℝ (Fin 2)) :
    let _ : NeZero (2 * m - 1) := ⟨by omega⟩
    schnabelJankeOddSphereDropFirst hm p =
      TauCeti.sphereDirection (defaultSpherePoint (2 * m - 1))
        (WithLp.toLp 2 (fun i : Fin (2 * m - 1) ↦
          schnabelJankeEvenSphere hm p ⟨i.1 + 1, by omega⟩)) := by
  rfl

/-- Cancellation identity expressing `schnabelJankeEvenSphere` in terms of sorted unit directions
and squared-norm spacings `(S_i - S_{i-1}) / S_m`. -/
theorem schnabelJankeEvenSphere_eq_polar {m : ℕ} (hm : 0 < m)
    {p : Fin m → EuclideanSpace ℝ (Fin 2)} (hp : ∀ j, p j ≠ 0) :
    schnabelJankeEvenSphere hm p =
      pairBlock (fun i ↦
        √((sortedSqNorm p i - prevSortedSqNorm p i) / sortedSqNorm p ⟨m - 1, by omega⟩) •
          (TauCeti.sphereDirection (defaultSpherePoint 2) (sortedDiskPairs p i) :
            EuclideanSpace ℝ (Fin 2))) := by
  rw [schnabelJankeEvenSphere_def]
  congr 1
  funext i
  have hpi : sortedDiskPairs p i ≠ 0 := hp _
  have hni : 0 < ‖sortedDiskPairs p i‖ := norm_pos_iff.mpr hpi
  have hSi : 0 < sortedSqNorm p i := sq_pos_of_pos hni
  have hSm : 0 < sortedSqNorm p ⟨m - 1, by omega⟩ :=
    sq_pos_of_pos (norm_pos_iff.mpr (hp _))
  have hdiff : 0 ≤ sortedSqNorm p i - prevSortedSqNorm p i :=
    sub_nonneg.mpr (prevSortedSqNorm_le p i)
  have hdir := TauCeti.norm_smul_sphereDirection (e := defaultSpherePoint 2) (sortedDiskPairs p i)
  conv_lhs => rw [← hdir]
  rw [smul_smul]
  congr 1
  unfold schnabelJankeSphereFactor
  have h1 : (1 - prevSortedSqNorm p i / sortedSqNorm p i) / sortedSqNorm p ⟨m - 1, by omega⟩ =
      ((sortedSqNorm p i - prevSortedSqNorm p i) / sortedSqNorm p ⟨m - 1, by omega⟩) /
        sortedSqNorm p i := by
    field_simp [hSi.ne', hSm.ne']
  rw [h1, Real.sqrt_div (div_nonneg hdiff hSm.le), sortedSqNorm, Real.sqrt_sq hni.le,
    div_mul_cancel₀ _ hni.ne']

/-- Unit-norm property of the Schnabel–Janke even-sphere vector whenever all disk points are
nonzero. -/
theorem norm_schnabelJankeEvenSphere_eq_one {m : ℕ} (hm : 0 < m)
    {p : Fin m → EuclideanSpace ℝ (Fin 2)} (hp : ∀ j, p j ≠ 0) :
    ‖schnabelJankeEvenSphere hm p‖ = 1 := by
  have hSm : 0 < sortedSqNorm p ⟨m - 1, by omega⟩ :=
    sq_pos_of_pos (norm_pos_iff.mpr (hp _))
  have hnsq : ‖schnabelJankeEvenSphere hm p‖ ^ 2 = 1 := by
    rw [schnabelJankeEvenSphere_eq_polar hm hp, norm_sq_pairBlock]
    have hterm : ∀ i : Fin m,
        ‖√((sortedSqNorm p i - prevSortedSqNorm p i) / sortedSqNorm p ⟨m - 1, by omega⟩) •
            (TauCeti.sphereDirection (defaultSpherePoint 2) (sortedDiskPairs p i) :
              EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
          (sortedSqNorm p i - prevSortedSqNorm p i) / sortedSqNorm p ⟨m - 1, by omega⟩ := by
      intro i
      have hu : ‖(TauCeti.sphereDirection (defaultSpherePoint 2) (sortedDiskPairs p i) :
          EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        simp
      have hdiff : 0 ≤ sortedSqNorm p i - prevSortedSqNorm p i :=
        sub_nonneg.mpr (prevSortedSqNorm_le p i)
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (div_nonneg hdiff hSm.le)]
    simp_rw [hterm, ← Finset.sum_div]
    have hsum : ∑ i : Fin m, (sortedSqNorm p i - prevSortedSqNorm p i) =
        sortedSqNorm p ⟨m - 1, by omega⟩ := by
      have hgen : ∀ k (hk : k ≤ m),
          ∑ i : Fin k, (sortedSqNorm p ⟨i.1, by omega⟩ -
            prevSortedSqNorm p ⟨i.1, by omega⟩) =
            if h0 : 0 < k then sortedSqNorm p ⟨k - 1, by omega⟩ else 0 := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Fin.sum_univ_castSucc]
          simp_rw [Fin.val_castSucc]
          rw [ihk (by omega)]
          simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
          cases k with
          | zero => simp [prevSortedSqNorm]
          | succ k =>
            simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, prevSortedSqNorm,
              Fin.val_last]
            ring
      have hfull := hgen m le_rfl
      simp only [hm, ↓reduceDIte] at hfull
      simpa using hfull
    rw [hsum, div_self hSm.ne']
  nlinarith [norm_nonneg (schnabelJankeEvenSphere hm p)]

/-- Relationship between the ball variant and sphere variant: `Y = √(S_m) • X`. -/
theorem schnabelJankeEvenBall_eq_smul_sphere {m : ℕ} (hm : 0 < m)
    {p : Fin m → EuclideanSpace ℝ (Fin 2)} (hp : ∀ j, p j ≠ 0) :
    schnabelJankeEvenBall p =
      √(sortedSqNorm p ⟨m - 1, by omega⟩) • schnabelJankeEvenSphere hm p := by
  rw [schnabelJankeEvenBall_def, schnabelJankeEvenSphere_def, pairBlock_smul]
  congr 1
  funext i
  rw [smul_smul]
  congr 1
  unfold schnabelJankeBallFactor schnabelJankeSphereFactor
  have hSi : 0 < sortedSqNorm p i := sq_pos_of_pos (norm_pos_iff.mpr (hp _))
  have hSm : 0 < sortedSqNorm p ⟨m - 1, by omega⟩ :=
    sq_pos_of_pos (norm_pos_iff.mpr (hp _))
  have hnum : 0 ≤ 1 - prevSortedSqNorm p i / sortedSqNorm p i := by
    rw [sub_nonneg, div_le_one hSi]
    exact prevSortedSqNorm_le p i
  rw [Real.sqrt_div hnum, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hSm).ne']

/-- Membership of `schnabelJankeEvenBall p` in the open unit ball whenever every disk point lies
in the open unit disk without hitting the origin. -/
theorem schnabelJankeEvenBall_mem_ball {m : ℕ} (hm : 0 < m)
    {p : Fin m → EuclideanSpace ℝ (Fin 2)} (hp0 : ∀ j, p j ≠ 0) (hp1 : ∀ j, ‖p j‖ < 1) :
    schnabelJankeEvenBall p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * m))) 1 := by
  rw [Metric.mem_ball, dist_zero_right, schnabelJankeEvenBall_eq_smul_sphere hm hp0,
    norm_smul, norm_schnabelJankeEvenSphere_eq_one hm hp0, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), sortedSqNorm, Real.sqrt_sq (norm_nonneg _)]
  exact hp1 _

/-- Algebraic equivalence between `schnabelJankeEvenSphere` and the recursive construction applied
to sorted disk directions and order-statistic ratios of disk radii. -/
theorem schnabelJankeEvenSphere_eq_recursion {m : ℕ}
    {p : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)} (hp : ∀ j, p j ≠ 0) :
    schnabelJankeEvenSphere (Nat.succ_pos m) p =
      sphereRecursionVec
        (fun i ↦ TauCeti.sphereDirection (defaultSpherePoint 2) (sortedDiskPairs p i))
        (fun j ↦ orderStatRatioMax (fun k ↦ ‖p k‖) j.castSucc) := by
  rw [schnabelJankeEvenSphere_eq_polar (Nat.succ_pos m) hp, sphereRecursionVec_eq_pairBlock]
  congr 1
  funext i
  congr 1
  have hrad_ord : ∀ k : Fin (m + 1),
      TauCeti.orderStatistic k (fun j ↦ ‖p j‖) = √(sortedSqNorm p k) := by
    intro k
    have hmono : MonotoneOn Real.sqrt (Set.Ici (0 : ℝ)) :=
      fun _ _ _ _ h ↦ Real.sqrt_le_sqrt h
    have hcomp := TauCeti.orderStatistic_comp_of_monotoneOn Real.sqrt hmono
      (x := fun j ↦ ‖p j‖ ^ 2) (fun j ↦ sq_nonneg _) k
    have hfn : (Real.sqrt ∘ fun j ↦ ‖p j‖ ^ 2) = fun j ↦ ‖p j‖ := by
      funext j
      exact Real.sqrt_sq (norm_nonneg _)
    rw [hfn] at hcomp
    simpa [sortedSqNorm_eq_orderStatistic] using hcomp
  have hrad_ne : ∀ k : Fin (m + 1), TauCeti.orderStatistic k (fun j ↦ ‖p j‖) ≠ 0 := by
    intro k
    rw [hrad_ord]
    exact (Real.sqrt_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr (hp _)))).ne'
  rw [sphereRecursionCoeff_def, prod_orderStatRatioMax_eq_div_max hrad_ne i, hrad_ord i,
    hrad_ord (Fin.last m)]
  have hSi : 0 < sortedSqNorm p i := sq_pos_of_pos (norm_pos_iff.mpr (hp _))
  have hlast_idx : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp [Fin.last]
  rw [hlast_idx]
  by_cases hi : 0 < i.1
  · simp only [hi, ↓reduceDIte]
    have hrprev :
        orderStatRatioMax (fun k ↦ ‖p k‖) (⟨i.1 - 1, by omega⟩ : Fin m).castSucc =
          √(sortedSqNorm p ⟨i.1 - 1, by omega⟩) / √(sortedSqNorm p i) := by
      rw [orderStatRatioMax_castSucc, hrad_ord, hrad_ord]
      have h1 : ((⟨i.1 - 1, by omega⟩ : Fin m).castSucc : Fin (m + 1)) =
          ⟨i.1 - 1, by omega⟩ := by ext; rfl
      have h2 : ((⟨i.1 - 1, by omega⟩ : Fin m).succ : Fin (m + 1)) = i := by
        ext; simp only [Fin.val_succ]; omega
      rw [h1, h2]
    rw [hrprev]
    have hprev_nn : 0 ≤ sortedSqNorm p ⟨i.1 - 1, by omega⟩ := sq_nonneg _
    have hprev_le : sortedSqNorm p ⟨i.1 - 1, by omega⟩ ≤ sortedSqNorm p i :=
      sortedSqNorm_mono p (by rw [Fin.le_iff_val_le_val]; dsimp; omega)
    have hsq : (√(sortedSqNorm p ⟨i.1 - 1, by omega⟩) / √(sortedSqNorm p i)) ^ 2 =
        sortedSqNorm p ⟨i.1 - 1, by omega⟩ / sortedSqNorm p i := by
      rw [div_pow, Real.sq_sqrt hprev_nn, Real.sq_sqrt hSi.le]
    rw [hsq]
    have hnum_nn : 0 ≤ 1 - sortedSqNorm p ⟨i.1 - 1, by omega⟩ / sortedSqNorm p i := by
      rw [sub_nonneg, div_le_one hSi]
      exact hprev_le
    have hsub_nn : 0 ≤ sortedSqNorm p i - sortedSqNorm p ⟨i.1 - 1, by omega⟩ :=
      sub_nonneg.mpr hprev_le
    simp only [prevSortedSqNorm, hi, ↓reduceDIte]
    rw [Real.sqrt_div hsub_nn, ← mul_div_assoc, ← Real.sqrt_mul hnum_nn]
    congr 2
    field_simp [hSi.ne']
  · simp only [hi, ↓reduceDIte, one_mul, prevSortedSqNorm, sub_zero]
    rw [Real.sqrt_div hSi.le]

/-- Measurability of `sortedDiskPairs`. -/
theorem measurable_sortedDiskPairs {m : ℕ} :
    Measurable (sortedDiskPairs (m := m)) := by
  classical
  refine Measurable.of_eval fun i ↦ ?_
  have hpiece : ∀ σ : Equiv.Perm (Fin m),
      MeasurableSet {p : Fin m → EuclideanSpace ℝ (Fin 2) |
        Tuple.sort (fun j ↦ ‖p j‖ ^ 2) = σ} := by
    intro σ
    have heq : {p : Fin m → EuclideanSpace ℝ (Fin 2) | Tuple.sort (fun j ↦ ‖p j‖ ^ 2) = σ} =
        ⋂ a : Fin m, ⋂ b : Fin m,
          if a < b then
            if σ a < σ b then {p | ‖p (σ a)‖ ^ 2 ≤ ‖p (σ b)‖ ^ 2}
            else {p | ‖p (σ a)‖ ^ 2 < ‖p (σ b)‖ ^ 2}
          else Set.univ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      rw [eq_comm, Tuple.eq_sort_iff, Tuple.isStable_iff]
      constructor
      · rintro ⟨hmono, hstab⟩ a b
        split_ifs with hab hσ
        · exact hmono hab.le
        · refine lt_of_le_of_ne (hmono hab.le) fun heq' ↦ hσ ?_
          have hle : σ a ≤ σ b := (hstab heq').mpr (by simpa using hab.le)
          exact lt_of_le_of_ne hle (fun h ↦ hab.ne (σ.injective h))
        · trivial
      · intro h
        refine ⟨fun a b hab ↦ ?_, fun x y hxy ↦ ?_⟩
        · rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · have hab' := h a b
            simp only [hlt, ↓reduceIte] at hab'
            by_cases hσ : σ a < σ b
            · simpa [hσ] using hab'
            · exact le_of_lt (by simpa [hσ] using hab')
        · constructor
          · intro hle
            by_contra hlt
            push Not at hlt
            have hab' := h (σ⁻¹ y) (σ⁻¹ x)
            have hnot : ¬ σ (σ⁻¹ y) < σ (σ⁻¹ x) := by simpa using hle
            simp only [hlt, hnot, ↓reduceIte, Set.mem_ofPred_eq] at hab'
            simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hab'
            exact hab'.ne hxy.symm
          · intro hle
            by_contra hlt
            push Not at hlt
            have hlt' : σ⁻¹ x < σ⁻¹ y := lt_of_le_of_ne hle (fun h ↦ hlt.ne' (σ⁻¹.injective h))
            have hab' := h (σ⁻¹ x) (σ⁻¹ y)
            have hnot : ¬ σ (σ⁻¹ x) < σ (σ⁻¹ y) := by simpa using hlt.le
            simp only [hlt', hnot, ↓reduceIte, Set.mem_ofPred_eq] at hab'
            simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hab'
            exact hab'.ne hxy
    rw [heq]
    refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ ?_
    split_ifs
    · exact measurableSet_le
        ((continuous_norm.comp (continuous_apply (σ a))).pow 2).measurable
        ((continuous_norm.comp (continuous_apply (σ b))).pow 2).measurable
    · exact measurableSet_lt
        ((continuous_norm.comp (continuous_apply (σ a))).pow 2).measurable
        ((continuous_norm.comp (continuous_apply (σ b))).pow 2).measurable
    · exact MeasurableSet.univ
  intro s hs
  have hpre : (fun p : Fin m → EuclideanSpace ℝ (Fin 2) ↦ sortedDiskPairs p i) ⁻¹' s =
      ⋃ σ : Equiv.Perm (Fin m),
        {p | Tuple.sort (fun j ↦ ‖p j‖ ^ 2) = σ} ∩ {p | p (σ i) ∈ s} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      sortedDiskPairs]
    exact ⟨fun hp ↦ ⟨Tuple.sort (fun j ↦ ‖p j‖ ^ 2), rfl, hp⟩, fun ⟨σ, hσ, hp⟩ ↦ hσ ▸ hp⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun σ ↦
    (hpiece σ).inter ((continuous_apply (σ i)).measurable hs)

theorem measurable_sortedSqNorm {m : ℕ} (i : Fin m) :
    Measurable (fun p : Fin m → EuclideanSpace ℝ (Fin 2) ↦ sortedSqNorm p i) := by
  have heq : (fun p : Fin m → EuclideanSpace ℝ (Fin 2) ↦ sortedSqNorm p i) =
      fun p ↦ TauCeti.orderStatistic i (fun j ↦ ‖p j‖ ^ 2) :=
    funext fun p ↦ sortedSqNorm_eq_orderStatistic p i
  rw [heq]
  exact (TauCeti.measurable_orderStatistic i).comp
    (Measurable.of_eval fun j ↦ ((continuous_norm.comp (continuous_apply j)).pow 2).measurable)

theorem measurable_prevSortedSqNorm {m : ℕ} (i : Fin m) :
    Measurable (fun p : Fin m → EuclideanSpace ℝ (Fin 2) ↦ prevSortedSqNorm p i) := by
  unfold prevSortedSqNorm
  split_ifs with h
  · exact measurable_sortedSqNorm ⟨i.1 - 1, by omega⟩
  · exact measurable_const

theorem measurable_schnabelJankeEvenSphere {m : ℕ} (hm : 0 < m) :
    Measurable (schnabelJankeEvenSphere hm) := by
  refine measurable_pairBlock.comp (Measurable.of_eval fun i ↦ ?_)
  have hfac : Measurable (fun p : Fin m → EuclideanSpace ℝ (Fin 2) ↦
      schnabelJankeSphereFactor hm p i) :=
    Real.continuous_sqrt.measurable.comp
      ((measurable_const.sub
        ((measurable_prevSortedSqNorm i).div (measurable_sortedSqNorm i))).div
          (measurable_sortedSqNorm ⟨m - 1, by omega⟩))
  exact hfac.smul ((measurable_pi_apply i).comp measurable_sortedDiskPairs)

theorem measurable_schnabelJankeEvenSpherePoint {m : ℕ} (hm : 0 < m) :
    Measurable (schnabelJankeEvenSpherePoint hm) :=
  (TauCeti.measurable_sphereDirection _).comp (measurable_schnabelJankeEvenSphere hm)

theorem measurable_schnabelJankeEvenBall {m : ℕ} :
    Measurable (schnabelJankeEvenBall (m := m)) := by
  refine measurable_pairBlock.comp (Measurable.of_eval fun i ↦ ?_)
  have hfac : Measurable (fun p : Fin m → EuclideanSpace ℝ (Fin 2) ↦
      schnabelJankeBallFactor p i) :=
    Real.continuous_sqrt.measurable.comp
      (measurable_const.sub ((measurable_prevSortedSqNorm i).div (measurable_sortedSqNorm i)))
  exact hfac.smul ((measurable_pi_apply i).comp measurable_sortedDiskPairs)

theorem measurable_schnabelJankeOddSpherePoint {m : ℕ} (hm : 0 < m) :
    Measurable (schnabelJankeOddSpherePoint hm) := by
  refine (TauCeti.measurable_sphereDirection _).comp ?_
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (2 * m - 1) ↦ ℝ)).measurable.comp ?_
  refine Measurable.of_eval fun i ↦ ?_
  exact (measurable_pi_apply (⟨i.1, by omega⟩ : Fin (2 * m))).comp
    ((PiLp.continuous_ofLp 2 (fun _ : Fin (2 * m) ↦ ℝ)).measurable.comp
      (measurable_schnabelJankeEvenSphere hm))

theorem measurable_schnabelJankeOddSphereDropFirst {m : ℕ} (hm : 0 < m) :
    Measurable (schnabelJankeOddSphereDropFirst hm) := by
  refine (TauCeti.measurable_sphereDirection _).comp ?_
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (2 * m - 1) ↦ ℝ)).measurable.comp ?_
  refine Measurable.of_eval fun i ↦ ?_
  exact (measurable_pi_apply (⟨i.1 + 1, by omega⟩ : Fin (2 * m))).comp
    ((PiLp.continuous_ofLp 2 (fun _ : Fin (2 * m) ↦ ℝ)).measurable.comp
      (measurable_schnabelJankeEvenSphere hm))

/-- Algebraic rescaling equivalence for dropping the first coordinate `X_1 = a₀ √s` with
`s = 1 / S_m`: `s / (1 - s * a₀²) = s / (1 - X_1²)`. -/
theorem rand_vect_basic_odd_scale_eq {m : ℕ} (hm : 0 < m)
    {p : Fin m → EuclideanSpace ℝ (Fin 2)} (hp : ∀ j, p j ≠ 0) :
    let s := (sortedSqNorm p ⟨m - 1, by omega⟩)⁻¹
    let a0 := sortedDiskPairs p ⟨0, hm⟩ 0
    s / (1 - s * a0 ^ 2) =
      s / (1 - schnabelJankeEvenSphere hm p ⟨0, by omega⟩ ^ 2) := by
  intro s a0
  have hX0 : schnabelJankeEvenSphere hm p ⟨0, by omega⟩ ^ 2 = s * a0 ^ 2 := by
    have hpair : schnabelJankeEvenSphere hm p ⟨0, by omega⟩ =
        schnabelJankeSphereFactor hm p ⟨0, hm⟩ * a0 := by
      have h0 : (⟨0, by omega⟩ : Fin (2 * m)) = ⟨2 * (⟨0, hm⟩ : Fin m).1, by omega⟩ := by
        ext; rfl
      rw [h0, schnabelJankeEvenSphere_def, pairBlock_even]
      rfl
    rw [hpair, mul_pow]
    unfold schnabelJankeSphereFactor prevSortedSqNorm
    have hSm : 0 < sortedSqNorm p ⟨m - 1, by omega⟩ :=
      sq_pos_of_pos (norm_pos_iff.mpr (hp _))
    simp only [lt_self_iff_false, ↓reduceDIte, zero_div, sub_zero]
    rw [Real.sq_sqrt (div_nonneg zero_le_one hSm.le), one_div]
  rw [hX0]

end

end Papers.arxiv_2204_14004
