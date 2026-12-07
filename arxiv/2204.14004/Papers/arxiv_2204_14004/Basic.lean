module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Schnabel, Wolfhard Janke, "A simple
   algorithm for uniform sampling on the surface of a hypersphere", arXiv:2204.14004v1,
   https://arxiv.org/abs/2204.14004v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Analysis.Normed.Module.Normalize.Measurable
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Core Euclidean Maps, Low-Dimensional Samplers, and Recursive Constructions

This module provides the foundational Euclidean vector operations, low-dimensional hypersphere
samplers (§1.1–1.3), and first-principles recursive constructions (§2.3) for the formalization
of Schnabel and Janke (arXiv:2204.14004).

## Main declarations

- `defaultSpherePoint`, `coe_sphereDirection_of_norm_eq_one`: canonical basepoint on
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1` and unit-vector normalization identity.
- `appendVec`, `projFirst`, `projLast`, `dropCoord`, `pairBlock`, `unpairBlock`:
  Euclidean block and projection maps.
- `polarVec`, `polarPoint`, `polarVecUnit`, `polarPointUnit`: 3D polar method (§1.1).
- `marsaglia3Vec`, `marsaglia3Point`, `marsaglia4Vec`, `marsaglia4Point`:
  Marsaglia's methods for $n = 3$ and $n = 4$ (§1.2–1.3).
- `sphereBallLiftVec`, `sphereLiftVec`, `sphereRecursionVec`, `orderStatRatioMax`:
  recursive lift, even-dimensional recursion, and order-statistic ratios (§2.3).
-/

namespace Papers.arxiv_2204_14004

open Metric Real Finset

public section

/-- Canonical basepoint `(1, 0, …, 0)` on the unit sphere in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def defaultSpherePoint (n : ℕ) [NeZero n] :
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨EuclideanSpace.single 0 1, by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single]
    simp⟩

@[simp]
theorem coe_defaultSpherePoint (n : ℕ) [NeZero n] :
    (defaultSpherePoint n : EuclideanSpace ℝ (Fin n)) = EuclideanSpace.single 0 1 := by
  rfl

/-- On a unit vector, `TauCeti.sphereDirection` returns the vector itself as a sphere element. -/
theorem coe_sphereDirection_of_norm_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : sphere (0 : E) 1) {x : E} (hx : ‖x‖ = 1) :
    (TauCeti.sphereDirection e x : E) = x := by
  simpa [hx] using TauCeti.norm_smul_sphereDirection (e := e) x

/-- Concatenate `x ∈ ℝ^d` and `y ∈ ℝ^k` into `ℝ^(d + k)`. -/
def appendVec {d k : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin (d + k)) :=
  WithLp.toLp 2 (Fin.append x.ofLp y.ofLp)

theorem appendVec_def {d k : ℕ} (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin k)) :
    appendVec x y = WithLp.toLp 2 (Fin.append x.ofLp y.ofLp) := by
  rfl

@[simp]
theorem appendVec_apply_castAdd {d k : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin k)) (i : Fin d) :
    appendVec x y (Fin.castAdd k i) = x i := by
  simp [appendVec, Fin.append_left]

@[simp]
theorem appendVec_apply_natAdd {d k : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    appendVec x y (Fin.natAdd d j) = y j := by
  simp [appendVec, Fin.append_right]

/-- Project `ℝ^(d + k)` onto its first `d` coordinates. -/
def projFirst (d k : ℕ) (x : EuclideanSpace ℝ (Fin (d + k))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ x (Fin.castAdd k i))

/-- Project `ℝ^(d + k)` onto its last `k` coordinates. -/
def projLast (d k : ℕ) (x : EuclideanSpace ℝ (Fin (d + k))) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun j : Fin k ↦ x (Fin.natAdd d j))

@[simp]
theorem projFirst_apply (d k : ℕ) (x : EuclideanSpace ℝ (Fin (d + k))) (i : Fin d) :
    projFirst d k x i = x (Fin.castAdd k i) := by
  rfl

@[simp]
theorem projLast_apply (d k : ℕ) (x : EuclideanSpace ℝ (Fin (d + k))) (j : Fin k) :
    projLast d k x j = x (Fin.natAdd d j) := by
  rfl

@[simp]
theorem projFirst_appendVec {d k : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin k)) :
    projFirst d k (appendVec x y) = x := by
  ext i
  simp

@[simp]
theorem projLast_appendVec {d k : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin k)) :
    projLast d k (appendVec x y) = y := by
  ext j
  simp

@[simp]
theorem appendVec_projFirst_projLast {d k : ℕ} (x : EuclideanSpace ℝ (Fin (d + k))) :
    appendVec (projFirst d k x) (projLast d k x) = x := by
  ext i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;> simp

theorem norm_sq_appendVec {d k : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin k)) :
    ‖appendVec x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp

theorem continuous_appendVec {d k : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k) ↦
      appendVec p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (d + k) ↦ ℝ)).comp ?_
  refine continuous_pi fun i ↦ ?_
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · simpa [Fin.append_left, Function.comp_def] using
      (EuclideanSpace.proj a).continuous.comp continuous_fst
  · simpa [Fin.append_right, Function.comp_def] using
      (EuclideanSpace.proj b).continuous.comp continuous_snd

theorem measurable_appendVec {d k : ℕ} :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin k) ↦
      appendVec p.1 p.2) :=
  continuous_appendVec.measurable

theorem continuous_projFirst (d k : ℕ) : Continuous (projFirst d k) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
    (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin (d + k) ↦ ℝ) (Fin.castAdd k i))

theorem measurable_projFirst (d k : ℕ) : Measurable (projFirst d k) :=
  (continuous_projFirst d k).measurable

theorem continuous_projLast (d k : ℕ) : Continuous (projLast d k) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).comp
    (continuous_pi fun j ↦ PiLp.continuous_apply 2 (fun _ : Fin (d + k) ↦ ℝ) (Fin.natAdd d j))

theorem measurable_projLast (d k : ℕ) : Measurable (projLast d k) :=
  (continuous_projLast d k).measurable

/-- Drop coordinate `k` from a vector in `ℝ^(n + 1)`. -/
def dropCoord {n : ℕ} (k : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ x (k.succAbove i))

@[simp]
theorem dropCoord_apply {n : ℕ} (k : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1)))
    (i : Fin n) :
    dropCoord k x i = x (k.succAbove i) := by
  rfl

theorem norm_sq_dropCoord {n : ℕ} (k : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖dropCoord k x‖ ^ 2 + (x k) ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ k]
  simp [add_comm]

theorem continuous_dropCoord {n : ℕ} (k : Fin (n + 1)) : Continuous (dropCoord k) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
    (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ↦ ℝ) (k.succAbove i))

theorem measurable_dropCoord {n : ℕ} (k : Fin (n + 1)) : Measurable (dropCoord k) :=
  (continuous_dropCoord k).measurable

theorem dropCoord_last_eq_projFirst {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    dropCoord (Fin.last n) x = projFirst n 1 x := by
  ext i
  simp [Fin.succAbove_last]
  rfl

/-- Assemble `m` pairs in `ℝ²` into a vector in `ℝ^(2m)` by blocks `(p_i 0, p_i 1)`. -/
def pairBlock {m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin (2 * m)) :=
  WithLp.toLp 2 (fun j : Fin (2 * m) ↦ p ⟨j.1 / 2, by omega⟩ ⟨j.1 % 2, by omega⟩)

theorem pairBlock_def {m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin 2)) :
    pairBlock p =
      WithLp.toLp 2 (fun j : Fin (2 * m) ↦ p ⟨j.1 / 2, by omega⟩ ⟨j.1 % 2, by omega⟩) := by
  rfl

@[simp]
theorem pairBlock_apply {m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin 2)) (j : Fin (2 * m)) :
    pairBlock p j = p ⟨j.1 / 2, by omega⟩ ⟨j.1 % 2, by omega⟩ := by
  rfl

theorem pairBlock_even {m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) :
    pairBlock p ⟨2 * i.1, by omega⟩ = p i 0 := by
  simp [pairBlock]

theorem pairBlock_odd {m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) :
    pairBlock p ⟨2 * i.1 + 1, by omega⟩ = p i 1 := by
  have h1 : (2 * i.1 + 1) / 2 = i.1 := by omega
  have h2 : (2 * i.1 + 1) % 2 = 1 := by omega
  simp [pairBlock, h1, h2]

/-- Split a vector in `ℝ^(2m)` into `m` pairs in `ℝ²`. -/
def unpairBlock {m : ℕ} (x : EuclideanSpace ℝ (Fin (2 * m))) (i : Fin m) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x ⟨2 * i.1, by omega⟩, x ⟨2 * i.1 + 1, by omega⟩]

@[simp]
theorem unpairBlock_pairBlock {m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin 2)) :
    unpairBlock (pairBlock p) = p := by
  funext i
  ext b
  fin_cases b
  · exact pairBlock_even p i
  · exact pairBlock_odd p i

@[simp]
theorem pairBlock_unpairBlock {m : ℕ} (x : EuclideanSpace ℝ (Fin (2 * m))) :
    pairBlock (unpairBlock x) = x := by
  ext j
  simp only [pairBlock_apply, unpairBlock]
  have hmod : j.1 % 2 = 0 ∨ j.1 % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · have heq : (⟨j.1 % 2, by omega⟩ : Fin 2) = 0 := Fin.ext h0
    rw [heq]
    simp only [Matrix.cons_val_zero]
    exact congrArg x (Fin.ext (by dsimp; omega))
  · have heq : (⟨j.1 % 2, by omega⟩ : Fin 2) = 1 := Fin.ext h1
    rw [heq]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact congrArg x (Fin.ext (by dsimp; omega))

theorem pairBlock_succ {m : ℕ} (p : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) :
    pairBlock p = appendVec (pairBlock (Fin.init p)) (p (Fin.last m)) := by
  ext j
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
  · simp only [appendVec_apply_castAdd, pairBlock_apply, Fin.val_castAdd, Fin.init]
    rfl
  · change pairBlock p (Fin.natAdd (2 * m) b) =
      appendVec (pairBlock (Fin.init p)) (p (Fin.last m)) (Fin.natAdd (2 * m) b)
    rw [appendVec_apply_natAdd]
    simp only [pairBlock_apply, Fin.val_natAdd]
    fin_cases b
    · have hi : (⟨(2 * m + 0) / 2, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
      have hb : (⟨(2 * m + 0) % 2, by omega⟩ : Fin 2) = 0 := Fin.ext (by simp)
      rw [hi, hb]
      rfl
    · have hi : (⟨(2 * m + 1) / 2, by omega⟩ : Fin (m + 1)) = Fin.last m :=
        Fin.ext (by simp; omega)
      have hb : (⟨(2 * m + 1) % 2, by omega⟩ : Fin 2) = 1 := Fin.ext (by simp)
      rw [hi, hb]
      rfl

theorem norm_sq_pairBlock {m : ℕ} (p : Fin m → EuclideanSpace ℝ (Fin 2)) :
    ‖pairBlock p‖ ^ 2 = ∑ i : Fin m, ‖p i‖ ^ 2 := by
  induction m with
  | zero => simp [EuclideanSpace.norm_sq_eq]
  | succ m ih =>
    rw [pairBlock_succ, norm_sq_appendVec, ih, Fin.sum_univ_castSucc]
    rfl

theorem pairBlock_smul {m : ℕ} (c : ℝ) (p : Fin m → EuclideanSpace ℝ (Fin 2)) :
    c • pairBlock p = pairBlock (fun i ↦ c • p i) := by
  ext j
  simp [pairBlock_apply]

theorem continuous_pairBlock {m : ℕ} : Continuous (pairBlock (m := m)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin (2 * m) ↦ ℝ)).comp
    (continuous_pi fun j ↦
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) ⟨j.1 % 2, by omega⟩).comp
        (continuous_apply (⟨j.1 / 2, by omega⟩ : Fin m)))

theorem measurable_pairBlock {m : ℕ} : Measurable (pairBlock (m := m)) :=
  continuous_pairBlock.measurable

theorem continuous_unpairBlock {m : ℕ} : Continuous (unpairBlock (m := m)) := by
  refine continuous_pi fun i ↦ (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
  refine continuous_pi fun b ↦ ?_
  fin_cases b
  · simpa [unpairBlock] using
      PiLp.continuous_apply 2 (fun _ : Fin (2 * m) ↦ ℝ) (⟨2 * i.1, by omega⟩ : Fin (2 * m))
  · simpa [unpairBlock] using
      PiLp.continuous_apply 2 (fun _ : Fin (2 * m) ↦ ℝ) (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * m))

theorem measurable_unpairBlock {m : ℕ} : Measurable (unpairBlock (m := m)) :=
  continuous_unpairBlock.measurable

/-! ### Section 1.1: Polar method in 3 dimensions -/

/-- Polar coordinates map `(z, φ) ↦ (cos φ √(1 - z²), sin φ √(1 - z²), z)` on `ℝ³`. -/
noncomputable def polarVec (z φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos φ * √(1 - z ^ 2), Real.sin φ * √(1 - z ^ 2), z]

theorem polarVec_def (z φ : ℝ) :
    polarVec z φ = WithLp.toLp 2 ![Real.cos φ * √(1 - z ^ 2), Real.sin φ * √(1 - z ^ 2), z] := by
  rfl

@[simp]
theorem polarVec_apply_0 (z φ : ℝ) : polarVec z φ 0 = Real.cos φ * √(1 - z ^ 2) := by rfl

@[simp]
theorem polarVec_apply_1 (z φ : ℝ) : polarVec z φ 1 = Real.sin φ * √(1 - z ^ 2) := by rfl

@[simp]
theorem polarVec_apply_2 (z φ : ℝ) : polarVec z φ 2 = z := by rfl

/-- Sphere-valued polar method with angle `φ ∈ [0, 2π)`. -/
noncomputable def polarPoint (z φ : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  TauCeti.sphereDirection (defaultSpherePoint 3) (polarVec z φ)

theorem polarPoint_def (z φ : ℝ) :
    polarPoint z φ = TauCeti.sphereDirection (defaultSpherePoint 3) (polarVec z φ) := by
  rfl

/-- Polar coordinates map with `2π`-scaled phase
`(z, φ) ↦ (cos(2πφ) √(1 - z²), sin(2πφ) √(1 - z²), z)` on `ℝ³`. -/
noncomputable def polarVecUnit (z φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  polarVec z (2 * Real.pi * φ)

theorem polarVecUnit_def (z φ : ℝ) : polarVecUnit z φ = polarVec z (2 * Real.pi * φ) := by rfl

/-- Sphere-valued polar method with `2π`-scaled phase `φ`. -/
noncomputable def polarPointUnit (z φ : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  TauCeti.sphereDirection (defaultSpherePoint 3) (polarVecUnit z φ)

theorem polarPointUnit_def (z φ : ℝ) :
    polarPointUnit z φ = TauCeti.sphereDirection (defaultSpherePoint 3) (polarVecUnit z φ) := by
  rfl

theorem polarPointUnit_eq_polarPoint (z φ : ℝ) :
    polarPointUnit z φ = polarPoint z (2 * Real.pi * φ) := by
  rfl

theorem norm_sq_polarVec {z : ℝ} (hz : z ^ 2 ≤ 1) (φ : ℝ) : ‖polarVec z φ‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [polarVec_apply_0, polarVec_apply_1, polarVec_apply_2, Real.norm_eq_abs, sq_abs]
  have h1 : 0 ≤ 1 - z ^ 2 := sub_nonneg.mpr hz
  calc
    (Real.cos φ * √(1 - z ^ 2)) ^ 2 + (Real.sin φ * √(1 - z ^ 2)) ^ 2 + z ^ 2
        = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * (√(1 - z ^ 2)) ^ 2 + z ^ 2 := by ring
    _ = 1 * (1 - z ^ 2) + z ^ 2 := by rw [Real.cos_sq_add_sin_sq, Real.sq_sqrt h1]
    _ = 1 := by ring

theorem norm_polarVec_eq_one {z : ℝ} (hz : z ^ 2 ≤ 1) (φ : ℝ) : ‖polarVec z φ‖ = 1 := by
  have h := norm_sq_polarVec hz φ
  nlinarith [norm_nonneg (polarVec z φ)]

theorem continuous_polarVec : Continuous (fun p : ℝ × ℝ ↦ polarVec p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (Real.continuous_cos.comp continuous_snd).mul
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2)))
  · exact (Real.continuous_sin.comp continuous_snd).mul
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2)))
  · exact continuous_fst

theorem measurable_polarPoint : Measurable (fun p : ℝ × ℝ ↦ polarPoint p.1 p.2) :=
  (TauCeti.measurable_sphereDirection _).comp continuous_polarVec.measurable

theorem measurable_polarPointUnit : Measurable (fun p : ℝ × ℝ ↦ polarPointUnit p.1 p.2) :=
  measurable_polarPoint.comp
    (continuous_fst.prodMk (continuous_const.mul continuous_snd)).measurable

/-! ### Section 1.2: Marsaglia's method for n = 3 -/

/-- Marsaglia's `n = 3` map from the unit disk in `ℝ²` to `ℝ³`. -/
noncomputable def marsaglia3Vec (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  let S := ‖p‖ ^ 2
  let x3 := 1 - 2 * S
  let c := √((1 - x3 ^ 2) / S)
  WithLp.toLp 2 ![p 0 * c, p 1 * c, x3]

theorem marsaglia3Vec_def (p : EuclideanSpace ℝ (Fin 2)) :
    marsaglia3Vec p =
      WithLp.toLp 2 ![p 0 * √((1 - (1 - 2 * ‖p‖ ^ 2) ^ 2) / ‖p‖ ^ 2),
        p 1 * √((1 - (1 - 2 * ‖p‖ ^ 2) ^ 2) / ‖p‖ ^ 2), 1 - 2 * ‖p‖ ^ 2] := by
  rfl

/-- Sphere-valued Marsaglia `n = 3` map. -/
noncomputable def marsaglia3Point (p : EuclideanSpace ℝ (Fin 2)) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  TauCeti.sphereDirection (defaultSpherePoint 3) (marsaglia3Vec p)

theorem marsaglia3Point_def (p : EuclideanSpace ℝ (Fin 2)) :
    marsaglia3Point p = TauCeti.sphereDirection (defaultSpherePoint 3) (marsaglia3Vec p) := by
  rfl

theorem marsaglia3Vec_eq_simplified {p : EuclideanSpace ℝ (Fin 2)} (hp0 : p ≠ 0) :
    marsaglia3Vec p =
      WithLp.toLp 2 ![2 * p 0 * √(1 - ‖p‖ ^ 2), 2 * p 1 * √(1 - ‖p‖ ^ 2), 1 - 2 * ‖p‖ ^ 2] := by
  have hS : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp0)
  have hdiv : (1 - (1 - 2 * ‖p‖ ^ 2) ^ 2) / ‖p‖ ^ 2 = 4 * (1 - ‖p‖ ^ 2) := by
    field_simp [hS.ne']
    ring
  have hsqrt : √(4 * (1 - ‖p‖ ^ 2)) = 2 * √(1 - ‖p‖ ^ 2) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ext i
  fin_cases i
  · simp [marsaglia3Vec_def, hdiv, hsqrt]; ring
  · simp [marsaglia3Vec_def, hdiv, hsqrt]; ring
  · simp [marsaglia3Vec_def]

theorem norm_marsaglia3Vec_eq_one {p : EuclideanSpace ℝ (Fin 2)} (hp0 : p ≠ 0) (hp1 : ‖p‖ ≤ 1) :
    ‖marsaglia3Vec p‖ = 1 := by
  have h1 : 0 ≤ 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  have hsum : p 0 ^ 2 + p 1 ^ 2 = ‖p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  have hnsq : ‖marsaglia3Vec p‖ ^ 2 = 1 := by
    rw [marsaglia3Vec_eq_simplified hp0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    calc
      (2 * p 0 * √(1 - ‖p‖ ^ 2)) ^ 2 + (2 * p 1 * √(1 - ‖p‖ ^ 2)) ^ 2 + (1 - 2 * ‖p‖ ^ 2) ^ 2
          = 4 * (p 0 ^ 2 + p 1 ^ 2) * (√(1 - ‖p‖ ^ 2)) ^ 2 + (1 - 2 * ‖p‖ ^ 2) ^ 2 := by ring
      _ = 4 * ‖p‖ ^ 2 * (1 - ‖p‖ ^ 2) + (1 - 2 * ‖p‖ ^ 2) ^ 2 := by rw [hsum, Real.sq_sqrt h1]
      _ = 1 := by ring
  nlinarith [norm_nonneg (marsaglia3Vec p)]

theorem measurable_marsaglia3Vec : Measurable marsaglia3Vec := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.comp
    (Measurable.of_eval fun i ↦ ?_)
  have hS : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ↦ ‖p‖ ^ 2) :=
    (continuous_norm.pow 2).measurable
  have hx3 : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ↦ 1 - 2 * ‖p‖ ^ 2) :=
    measurable_const.sub (measurable_const.mul hS)
  have hc : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ↦
      √((1 - (1 - 2 * ‖p‖ ^ 2) ^ 2) / ‖p‖ ^ 2)) :=
    Real.continuous_sqrt.measurable.comp ((measurable_const.sub (hx3.pow_const 2)).div hS)
  fin_cases i
  · exact ((PiLp.continuous_apply 2 _ 0).measurable).mul hc
  · exact ((PiLp.continuous_apply 2 _ 1).measurable).mul hc
  · exact hx3

theorem measurable_marsaglia3Point : Measurable marsaglia3Point :=
  (TauCeti.measurable_sphereDirection _).comp measurable_marsaglia3Vec

/-! ### Section 1.3: Marsaglia's method for n = 4 -/

/-- Marsaglia's `n = 4` map from two unit-disk points `(p₁, p₂) ∈ ℝ² × ℝ²` to `ℝ⁴`. -/
noncomputable def marsaglia4Vec (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  appendVec p₁ (√((1 - ‖p₁‖ ^ 2) / ‖p₂‖ ^ 2) • p₂)

theorem marsaglia4Vec_def (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    marsaglia4Vec p₁ p₂ = appendVec p₁ (√((1 - ‖p₁‖ ^ 2) / ‖p₂‖ ^ 2) • p₂) := by
  rfl

/-- Sphere-valued Marsaglia `n = 4` map. -/
noncomputable def marsaglia4Point (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  TauCeti.sphereDirection (defaultSpherePoint 4) (marsaglia4Vec p₁ p₂)

theorem marsaglia4Point_def (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    marsaglia4Point p₁ p₂ =
      TauCeti.sphereDirection (defaultSpherePoint 4) (marsaglia4Vec p₁ p₂) := by
  rfl

theorem norm_marsaglia4Vec_eq_one {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} (h1 : ‖p₁‖ ≤ 1)
    (h2 : p₂ ≠ 0) :
    ‖marsaglia4Vec p₁ p₂‖ = 1 := by
  have hS1 : 0 ≤ 1 - ‖p₁‖ ^ 2 := by nlinarith [norm_nonneg p₁]
  have hS2 : 0 < ‖p₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h2)
  have hnsq : ‖marsaglia4Vec p₁ p₂‖ ^ 2 = 1 := by
    rw [marsaglia4Vec_def, norm_sq_appendVec, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (div_nonneg hS1 hS2.le), div_mul_cancel₀ _ hS2.ne']
    ring
  nlinarith [norm_nonneg (marsaglia4Vec p₁ p₂)]

theorem measurable_marsaglia4Vec :
    Measurable (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      marsaglia4Vec q.1 q.2) := by
  have hc : Measurable (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      √((1 - ‖q.1‖ ^ 2) / ‖q.2‖ ^ 2)) :=
    Real.continuous_sqrt.measurable.comp
      ((measurable_const.sub ((continuous_norm.comp continuous_fst).pow 2).measurable).div
        ((continuous_norm.comp continuous_snd).pow 2).measurable)
  exact measurable_appendVec.comp (measurable_fst.prodMk (hc.smul measurable_snd))

theorem measurable_marsaglia4Point :
    Measurable (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      marsaglia4Point q.1 q.2) :=
  (TauCeti.measurable_sphereDirection _).comp measurable_marsaglia4Vec

/-! ### Section 2.3: Recursive lift, even-dimensional recursion, and order-statistic ratios -/

/-- Lift `b ∈ B_d` and `u ∈ S_2` to `(b, √(1 - ‖b‖²) • u) ∈ S_{d+2}`. -/
noncomputable def sphereBallLiftVec {d : ℕ} (b : EuclideanSpace ℝ (Fin d))
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : EuclideanSpace ℝ (Fin (d + 2)) :=
  appendVec b (√(1 - ‖b‖ ^ 2) • (u : EuclideanSpace ℝ (Fin 2)))

theorem sphereBallLiftVec_def {d : ℕ} (b : EuclideanSpace ℝ (Fin d))
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    sphereBallLiftVec b u = appendVec b (√(1 - ‖b‖ ^ 2) • (u : EuclideanSpace ℝ (Fin 2))) := by
  rfl

/-- Sphere-valued version of `sphereBallLiftVec`. -/
noncomputable def sphereBallLiftPoint {d : ℕ} (b : EuclideanSpace ℝ (Fin d))
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 :=
  TauCeti.sphereDirection (defaultSpherePoint (d + 2)) (sphereBallLiftVec b u)

theorem sphereBallLiftPoint_def {d : ℕ} (b : EuclideanSpace ℝ (Fin d))
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    sphereBallLiftPoint b u =
      TauCeti.sphereDirection (defaultSpherePoint (d + 2)) (sphereBallLiftVec b u) := by
  rfl

theorem norm_sphereBallLiftVec_eq_one {d : ℕ} {b : EuclideanSpace ℝ (Fin d)} (hb : ‖b‖ ≤ 1)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖sphereBallLiftVec b u‖ = 1 := by
  have hu : ‖(u : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
  have h1 : 0 ≤ 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  have hnsq : ‖sphereBallLiftVec b u‖ ^ 2 = 1 := by
    rw [sphereBallLiftVec_def, norm_sq_appendVec, norm_smul, hu, mul_one, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt h1]
    ring
  nlinarith [norm_nonneg (sphereBallLiftVec b u)]

theorem measurable_sphereBallLiftVec {d : ℕ} :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      sphereBallLiftVec p.1 p.2) := by
  have hc : Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ √(1 - ‖p.1‖ ^ 2)) :=
    Real.continuous_sqrt.measurable.comp
      (measurable_const.sub ((continuous_norm.comp continuous_fst).pow 2).measurable)
  exact measurable_appendVec.comp
    (measurable_fst.prodMk (hc.smul (continuous_subtype_val.comp continuous_snd).measurable))

theorem measurable_sphereBallLiftPoint {d : ℕ} :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      sphereBallLiftPoint p.1 p.2) :=
  (TauCeti.measurable_sphereDirection _).comp measurable_sphereBallLiftVec

/-- Lift `(y, r, u) ∈ S_d × [0, 1] × S_2` to `(r • y, √(1 - r²) • u) ∈ S_{d+2}`. -/
noncomputable def sphereLiftVec {d : ℕ} (y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (r : ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : EuclideanSpace ℝ (Fin (d + 2)) :=
  sphereBallLiftVec (r • (y : EuclideanSpace ℝ (Fin d))) u

theorem sphereLiftVec_def {d : ℕ} (y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (r : ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    sphereLiftVec y r u = sphereBallLiftVec (r • (y : EuclideanSpace ℝ (Fin d))) u := by
  rfl

/-- Sphere-valued version of `sphereLiftVec`. -/
noncomputable def sphereLiftPoint {d : ℕ} (y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (r : ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 :=
  TauCeti.sphereDirection (defaultSpherePoint (d + 2)) (sphereLiftVec y r u)

theorem sphereLiftPoint_def {d : ℕ} (y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (r : ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    sphereLiftPoint y r u =
      TauCeti.sphereDirection (defaultSpherePoint (d + 2)) (sphereLiftVec y r u) := by
  rfl

theorem sphereLiftVec_eq_appendVec {d : ℕ} (y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (r : ℝ)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    sphereLiftVec y r u =
      appendVec (r • (y : EuclideanSpace ℝ (Fin d)))
        (√(1 - r ^ 2) • (u : EuclideanSpace ℝ (Fin 2))) := by
  have hy : ‖(y : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  simp [sphereLiftVec_def, sphereBallLiftVec_def, norm_smul, hy]

theorem norm_sphereLiftVec_eq_one {d : ℕ} (y : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {r : ℝ}
    (hr : |r| ≤ 1) (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖sphereLiftVec y r u‖ = 1 := by
  have hy : ‖(y : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  refine norm_sphereBallLiftVec_eq_one ?_ u
  rw [norm_smul, hy, mul_one, Real.norm_eq_abs]
  exact hr

/-- Recursive construction of a vector in `ℝ^(2(m+1))` from `m + 1` circle points `u` and
`m` radial variables `r`. -/
noncomputable def sphereRecursionVec :
    ∀ {m : ℕ}, (Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) → (Fin m → ℝ) →
      EuclideanSpace ℝ (Fin (2 * (m + 1)))
  | 0, u, _ => pairBlock (fun i ↦ (u i : EuclideanSpace ℝ (Fin 2)))
  | _ + 1, u, r =>
      appendVec (r (Fin.last _) • sphereRecursionVec (Fin.init u) (Fin.init r))
        (√(1 - (r (Fin.last _)) ^ 2) • (u (Fin.last _) : EuclideanSpace ℝ (Fin 2)))

theorem sphereRecursionVec_zero
    (u : Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (r : Fin 0 → ℝ) :
    sphereRecursionVec u r = pairBlock (fun i ↦ (u i : EuclideanSpace ℝ (Fin 2))) := by
  rfl

theorem sphereRecursionVec_succ {m : ℕ}
    (u : Fin (m + 2) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (r : Fin (m + 1) → ℝ) :
    sphereRecursionVec u r =
      appendVec (r (Fin.last m) • sphereRecursionVec (Fin.init u) (Fin.init r))
        (√(1 - (r (Fin.last m)) ^ 2) • (u (Fin.last (m + 1)) : EuclideanSpace ℝ (Fin 2))) := by
  rfl

/-- Sphere-valued version of `sphereRecursionVec`. -/
noncomputable def sphereRecursionPoint {m : ℕ}
    (u : Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (r : Fin m → ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin (2 * (m + 1)))) 1 :=
  TauCeti.sphereDirection (defaultSpherePoint (2 * (m + 1))) (sphereRecursionVec u r)

theorem sphereRecursionPoint_def {m : ℕ}
    (u : Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (r : Fin m → ℝ) :
    sphereRecursionPoint u r =
      TauCeti.sphereDirection (defaultSpherePoint (2 * (m + 1))) (sphereRecursionVec u r) := by
  rfl

/-- Closed-form scalar coefficient for block `i` of `sphereRecursionVec`:
`√(1 - r_{i-1}²) * ∏_{j ≥ i} r_j`, with `r_{-1} = 0`. -/
noncomputable def sphereRecursionCoeff {m : ℕ} (r : Fin m → ℝ) (i : Fin (m + 1)) : ℝ :=
  (if h : 0 < i.1 then √(1 - (r ⟨i.1 - 1, by omega⟩) ^ 2) else 1) *
    ∏ j : Fin m with i.1 ≤ j.1, r j

theorem sphereRecursionCoeff_def {m : ℕ} (r : Fin m → ℝ) (i : Fin (m + 1)) :
    sphereRecursionCoeff r i =
      (if h : 0 < i.1 then √(1 - (r ⟨i.1 - 1, by omega⟩) ^ 2) else 1) *
        ∏ j : Fin m with i.1 ≤ j.1, r j := by
  rfl

theorem sphereRecursionVec_eq_pairBlock {m : ℕ}
    (u : Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (r : Fin m → ℝ) :
    sphereRecursionVec u r =
      pairBlock (fun i ↦ sphereRecursionCoeff r i • (u i : EuclideanSpace ℝ (Fin 2))) := by
  induction m with
  | zero => simp [sphereRecursionVec, sphereRecursionCoeff]
  | succ m ih =>
    rw [sphereRecursionVec, ih, pairBlock_smul]
    conv_rhs => rw [pairBlock_succ]
    congr 1
    · congr 1
      funext i
      rw [smul_smul]
      congr 1
      unfold sphereRecursionCoeff Fin.init
      have hprod :
          (∏ j : Fin (m + 1) with i.1 ≤ j.1, r j) =
            r (Fin.last m) * ∏ j : Fin m with i.1 ≤ j.1, r j.castSucc := by
        rw [Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_castSucc]
        have hl : i.1 ≤ m := by omega
        simp [hl, mul_comm]
      by_cases hi : 0 < i.1
      · simp only [Fin.val_castSucc, hi, ↓reduceDIte, hprod]
        have hcast : (⟨i.1 - 1, by omega⟩ : Fin (m + 1)) =
            (⟨i.1 - 1, by omega⟩ : Fin m).castSucc := by ext; rfl
        rw [hcast]
        ring
      · simp only [Fin.val_castSucc, hi, ↓reduceDIte, hprod]
        ring
    · unfold sphereRecursionCoeff
      have hempty : (Finset.univ.filter fun j : Fin (m + 1) ↦ m < j.1) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      have hlast : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp
      simp only [Fin.val_last, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, Nat.succ_le_iff,
        hempty, Finset.prod_empty, mul_one, hlast]

theorem measurable_sphereRecursionVec {m : ℕ} :
    Measurable (fun q : (Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × (Fin m → ℝ) ↦
      sphereRecursionVec q.1 q.2) := by
  induction m with
  | zero =>
    have h : (fun q : (Fin 1 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × (Fin 0 → ℝ) ↦
        sphereRecursionVec q.1 q.2) =
        fun q ↦ pairBlock (fun i ↦ (q.1 i : EuclideanSpace ℝ (Fin 2))) := rfl
    rw [h]
    exact measurable_pairBlock.comp
      (Measurable.of_eval fun i ↦
        continuous_subtype_val.measurable.comp ((measurable_pi_apply i).comp measurable_fst))
  | succ m ih =>
    have hinit_u : Measurable (fun q : (Fin (m + 2) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ×
        (Fin (m + 1) → ℝ) ↦ Fin.init q.1) :=
      Measurable.of_eval fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_fst
    have hinit_r : Measurable (fun q : (Fin (m + 2) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ×
        (Fin (m + 1) → ℝ) ↦ Fin.init q.2) :=
      Measurable.of_eval fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_snd
    have hlast_r : Measurable (fun q : (Fin (m + 2) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ×
        (Fin (m + 1) → ℝ) ↦ q.2 (Fin.last m)) :=
      (measurable_pi_apply (Fin.last m)).comp measurable_snd
    have hlast_u : Measurable (fun q : (Fin (m + 2) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ×
        (Fin (m + 1) → ℝ) ↦ (q.1 (Fin.last (m + 1)) : EuclideanSpace ℝ (Fin 2))) :=
      continuous_subtype_val.measurable.comp
        ((measurable_pi_apply (Fin.last (m + 1))).comp measurable_fst)
    exact measurable_appendVec.comp
      ((hlast_r.smul (ih.comp (hinit_u.prodMk hinit_r))).prodMk
        ((Real.continuous_sqrt.measurable.comp
          (measurable_const.sub (hlast_r.pow_const 2))).smul hlast_u))

theorem measurable_sphereRecursionPoint {m : ℕ} :
    Measurable (fun q : (Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × (Fin m → ℝ) ↦
      sphereRecursionPoint q.1 q.2) :=
  (TauCeti.measurable_sphereDirection _).comp measurable_sphereRecursionVec

/-- Order-statistic ratios `η_i = x_(i) / x_(i+1)` for `i < m - 1` and maximum `x_(m-1)` for
`i = m - 1`. -/
noncomputable def orderStatRatioMax {m : ℕ} (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  if h : i.1 + 1 < m then
    TauCeti.orderStatistic i x / TauCeti.orderStatistic ⟨i.1 + 1, h⟩ x
  else
    TauCeti.orderStatistic i x

theorem orderStatRatioMax_castSucc {m : ℕ} (x : Fin (m + 1) → ℝ) (i : Fin m) :
    orderStatRatioMax x i.castSucc =
      TauCeti.orderStatistic i.castSucc x / TauCeti.orderStatistic i.succ x := by
  have h : i.castSucc.1 + 1 < m + 1 := by simp
  simp only [orderStatRatioMax, h, ↓reduceDIte]
  rfl

theorem orderStatRatioMax_last {m : ℕ} (x : Fin (m + 1) → ℝ) :
    orderStatRatioMax x (Fin.last m) = TauCeti.orderStatistic (Fin.last m) x := by
  simp [orderStatRatioMax]

theorem measurable_orderStatRatioMax {m : ℕ} :
    Measurable (orderStatRatioMax (m := m)) := by
  refine Measurable.of_eval fun i ↦ ?_
  unfold orderStatRatioMax
  split_ifs with h
  · exact (TauCeti.measurable_orderStatistic i).div
      (TauCeti.measurable_orderStatistic ⟨i.1 + 1, h⟩)
  · exact TauCeti.measurable_orderStatistic i

private theorem prod_div_succ_telescope :
    ∀ {m : ℕ} (a : Fin (m + 1) → ℝ), (∀ k, a k ≠ 0) → ∀ i : Fin (m + 1),
      (∏ j : Fin m with i.1 ≤ j.1, a j.castSucc / a j.succ) = a i / a (Fin.last m)
  | 0, a, ha, i => by
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simp [Fin.last, div_self (ha 0)]
  | m + 1, a, ha, i => by
    by_cases him : i = Fin.last (m + 1)
    · subst him
      have hemp : (Finset.univ.filter fun j : Fin (m + 1) ↦ (Fin.last (m + 1)).1 ≤ j.1) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          Fin.val_last]
        omega
      rw [hemp, Finset.prod_empty, div_self (ha (Fin.last (m + 1)))]
    · have hilt : i.1 < m + 1 := by
        have := i.2
        have hne : i.1 ≠ m + 1 := fun h ↦ him (Fin.ext h)
        omega
      let i' : Fin (m + 1) := ⟨i.1, hilt⟩
      rw [Finset.prod_filter, Fin.prod_univ_castSucc]
      have hle : i.1 ≤ (Fin.last m).1 := by simp [Fin.last]; omega
      simp only [hle, ↓reduceIte]
      have hfilt :
          (∏ x : Fin m,
            if i.1 ≤ x.castSucc.1 then a x.castSucc.castSucc / a x.castSucc.succ else 1) =
          ∏ x : Fin m with i'.1 ≤ x.1, a x.castSucc.castSucc / a x.succ.castSucc := by
        rw [Finset.prod_filter]
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        have hsucc : x.castSucc.succ = x.succ.castSucc := by ext; simp
        simp only [Fin.val_castSucc, hsucc, i']
      rw [hfilt]
      have hih := prod_div_succ_telescope (fun k : Fin (m + 1) ↦ a k.castSucc)
        (fun k ↦ ha k.castSucc) i'
      rw [hih]
      have hi'eq : i'.castSucc = i := by ext; rfl
      have hlasteq : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp [Fin.last]
      rw [hi'eq, hlasteq, div_mul_div_cancel₀ (ha (Fin.last m).castSucc)]

/-- Telescoping product of order-statistic ratios from index `i` up to `m`. -/
theorem prod_orderStatRatioMax_eq_div_max {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hx : ∀ k : Fin (m + 1), TauCeti.orderStatistic k x ≠ 0) (i : Fin (m + 1)) :
    (∏ j : Fin m with i.1 ≤ j.1, orderStatRatioMax x j.castSucc) =
      TauCeti.orderStatistic i x / TauCeti.orderStatistic (Fin.last m) x := by
  have hconv : (∏ j : Fin m with i.1 ≤ j.1, orderStatRatioMax x j.castSucc) =
      ∏ j : Fin m with i.1 ≤ j.1,
        TauCeti.orderStatistic j.castSucc x / TauCeti.orderStatistic j.succ x :=
    Finset.prod_congr rfl fun j _ ↦ orderStatRatioMax_castSucc x j
  rw [hconv]
  exact prod_div_succ_telescope (fun k ↦ TauCeti.orderStatistic k x) hx i

end

end Papers.arxiv_2204_14004
