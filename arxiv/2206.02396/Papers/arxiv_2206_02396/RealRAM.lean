module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact

/-!
# First-Order Real-RAM Computational Model with Exact Step and Space Accounting

This module defines a genuine first-order structured Real-RAM machine (the standard computational
geometry model of Preparata–Shamos / de Berg et al.) with exact step-count and high-water-mark
space semantics. Every elementary real arithmetic operation (`+`, `-`, `*`, `/`, `√`, `|·|`,
`floor`, `ceil`, comparisons), scalar register update, array load/store, branch, and loop step is
explicitly counted.

## Main definitions

* `Papers.arxiv_2206_02396.RealRAMState`: machine state with 32 real registers, 32 natural
  index registers, 16 real arrays, 16 natural arrays, and per-array allocation high-water marks
  defining `RealRAMState.liveSpace`.
* `Papers.arxiv_2206_02396.RExpr`, `Papers.arxiv_2206_02396.NExpr`,
  `Papers.arxiv_2206_02396.BExpr`: first-order real, natural, and boolean expressions with exact
  operation counts.
* `Papers.arxiv_2206_02396.Stmt`: structured first-order Real-RAM statements parameterized by
  `allowSegOpt : Bool`. `Stmt false` is the pure algebraic Real RAM (`+ - * / √ floor ceil < ≤`,
  arrays, loops) used by `thm:diameteroft`, the pair-cell visibility lemma, `thm:kgon`,
  `thm:areatri`, and Case (ii) of `thm:exacttri`. `Stmt true` adds a single constant-arity
  4-point algebraic segment-perimeter maximizer primitive `segOpt` for Case (i) of `thm:exacttri`.
* `Papers.arxiv_2206_02396.Exec`: deterministic big-step operational semantics tracking final
  state and exact step count.

## Main results

* `Papers.arxiv_2206_02396.Exec.deterministic`: execution is deterministic in both state and
  step count.
* `Papers.arxiv_2206_02396.Exec.liveSpace_mono`: peak space is monotonically nondecreasing.
* `Papers.arxiv_2206_02396.exec_while_potential`: amortized potential-function Hoare rule for
  proving termination, invariants, and step bounds of `whileLoop` programs.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-! ## Constant-Arity 4-Point Segment-Perimeter Maximizer (Real-RAM Algebraic Primitive) -/

/-- Base intercept `x`-coordinate of the line through `t` and blocker `u` (when `u 1 < t 1`;
clamped to `u 0` when `u 1 = 0`, i.e., blocker on the base `ℬ`). -/
@[expose] noncomputable def blockerBaseX (t u : Point) : ℝ :=
  if u 1 = 0 then u 0
  else t 0 - t 1 * ((t 0 - u 0) / (t 1 - u 1))

@[simp] theorem blockerBaseX_of_y_eq_zero {t u : Point} (hu : u 1 = 0) :
    blockerBaseX t u = u 0 := by
  simp [blockerBaseX, hu]

/-- Formula for `blockerBaseX t u` when the blocker `u` lies strictly off the base (`u 1 ≠ 0`). -/
theorem blockerBaseX_of_y_ne_zero {t u : Point} (hu : u 1 ≠ 0) :
    blockerBaseX t u = t 0 - t 1 * ((t 0 - u 0) / (t 1 - u 1)) := by
  simp [blockerBaseX, hu]

/-- Horizontal reflection negates `blockerBaseX`. -/
theorem blockerBaseX_reflectX_eq (t u : Point) :
    blockerBaseX (reflectX t) (reflectX u) = -(blockerBaseX t u) := by
  by_cases h : u 1 = 0
  · simp [blockerBaseX, h]
  · simp only [blockerBaseX, reflectX_zero, reflectX_one, h, ↓reduceIte]; ring

/-- Perimeter of the triangle with top vertex `t` and base endpoints on `ℬ` determined by left
blocker `uL` and right blocker `uR`. -/
@[expose] noncomputable def blockedTriPerim (t uL uR : Point) : ℝ :=
  trianglePerimeter (mkPt (blockerBaseX t uL) 0) (mkPt (blockerBaseX t uR) 0) t

/-- Distance-sum expansion of `blockedTriPerim`. -/
theorem blockedTriPerim_eq_dist_sum (t uL uR : Point) :
    blockedTriPerim t uL uR =
      dist (mkPt (blockerBaseX t uL) 0) (mkPt (blockerBaseX t uR) 0) +
        dist (mkPt (blockerBaseX t uR) 0) t +
        dist t (mkPt (blockerBaseX t uL) 0) := rfl

/-- Horizontal reflection preserves `blockedTriPerim` while swapping left and right blockers. -/
theorem blockedTriPerim_reflectX (t uL uR : Point) :
    blockedTriPerim (reflectX t) (reflectX uR) (reflectX uL) = blockedTriPerim t uL uR := by
  unfold blockedTriPerim
  have h1 : mkPt (blockerBaseX (reflectX t) (reflectX uR)) 0 =
      reflectX (mkPt (blockerBaseX t uR) 0) := by
    apply point_ext
    · rw [mkPt_zero, blockerBaseX_reflectX_eq]; simp
    · simp
  have h2 : mkPt (blockerBaseX (reflectX t) (reflectX uL)) 0 =
      reflectX (mkPt (blockerBaseX t uL) 0) := by
    apply point_ext
    · rw [mkPt_zero, blockerBaseX_reflectX_eq]; simp
    · simp
  rw [h1, h2, trianglePerimeter_reflectX, trianglePerimeter_swap_ab]

/-- Exact 4-point algebraic maximizer `t* ∈ [t₁, t₂]` of `blockedTriPerim · uL uR` on a single
line segment `segment ℝ t₁ t₂` with fixed blockers `uL, uR` (constant-degree Real-RAM primitive
for Case (i) of `thm:exacttri`). -/
noncomputable def segOptPoint (t₁ t₂ uL uR : Point) : Point := by
  classical
  let f : ℝ → ℝ := fun s ↦ blockedTriPerim ((1 - s) • t₁ + s • t₂) uL uR
  exact if h : ∃ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, f r ≤ f s then
    (1 - h.choose) • t₁ + h.choose • t₂
  else t₁

/-- `segOptPoint t₁ t₂ uL uR` always lies on `segment ℝ t₁ t₂`. -/
theorem segOptPoint_mem_segment (t₁ t₂ uL uR : Point) :
    segOptPoint t₁ t₂ uL uR ∈ segment ℝ t₁ t₂ := by
  classical
  unfold segOptPoint
  dsimp only
  split_ifs with h
  · rw [segment_eq_image]
    exact ⟨h.choose, h.choose_spec.1, rfl⟩
  · exact left_mem_segment ℝ t₁ t₂

/-- Whenever `blockedTriPerim · uL uR` is continuous on `segment ℝ t₁ t₂`, `segOptPoint`
attains the exact maximum over `segment ℝ t₁ t₂`. -/
theorem segOptPoint_isMax {t₁ t₂ uL uR : Point}
    (hcont : ContinuousOn (fun s : ℝ ↦ blockedTriPerim ((1 - s) • t₁ + s • t₂) uL uR)
      (Icc (0 : ℝ) 1)) :
    ∀ p ∈ segment ℝ t₁ t₂,
      blockedTriPerim p uL uR ≤ blockedTriPerim (segOptPoint t₁ t₂ uL uR) uL uR := by
  classical
  have hex : ∃ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1,
      blockedTriPerim ((1 - r) • t₁ + r • t₂) uL uR ≤
        blockedTriPerim ((1 - s) • t₁ + s • t₂) uL uR := by
    obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hcont
    exact ⟨s, hs, fun r hr ↦ hmax hr⟩
  intro p hp
  rw [segment_eq_image] at hp
  obtain ⟨r, hr, rfl⟩ := hp
  unfold segOptPoint
  dsimp only
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec.2 r hr

/-! ## Real-RAM State and Memory Accounting -/

/-- State of a first-order Real-RAM with 32 real registers, 32 natural registers, 16 real arrays,
16 natural arrays, and exact per-array allocation high-water marks. -/
@[ext] structure RealRAMState where
  /-- Scalar real registers. -/
  regR : Fin 32 → ℝ
  /-- Scalar natural-number index registers. -/
  regN : Fin 32 → ℕ
  /-- Random-access real arrays (16 disjoint banks). -/
  arrR : Fin 16 → ℕ → ℝ
  /-- Random-access natural-number arrays (16 disjoint banks). -/
  arrN : Fin 16 → ℕ → ℕ
  /-- High-water allocation mark (largest written index + 1) for each real array. -/
  highR : Fin 16 → ℕ
  /-- High-water allocation mark (largest written index + 1) for each natural array. -/
  highN : Fin 16 → ℕ

namespace RealRAMState

/-- Total live memory cells allocated (64 scalar registers plus all array high-water marks). -/
@[expose] def liveSpace (σ : RealRAMState) : ℕ :=
  64 + (∑ i : Fin 16, σ.highR i) + (∑ i : Fin 16, σ.highN i)

/-- Update scalar real register `r` to `v`. -/
@[expose] def writeRegR (σ : RealRAMState) (r : Fin 32) (v : ℝ) : RealRAMState :=
  { σ with regR := Function.update σ.regR r v }

/-- Update scalar natural register `r` to `v`. -/
@[expose] def writeRegN (σ : RealRAMState) (r : Fin 32) (v : ℕ) : RealRAMState :=
  { σ with regN := Function.update σ.regN r v }

/-- Write `v` to `arrR id idx` and update `highR id`. -/
@[expose] def writeArrR (σ : RealRAMState) (id : Fin 16) (idx : ℕ) (v : ℝ) : RealRAMState :=
  { σ with
    arrR := Function.update σ.arrR id (Function.update (σ.arrR id) idx v)
    highR := Function.update σ.highR id (max (σ.highR id) (idx + 1)) }

/-- Write `v` to `arrN id idx` and update `highN id`. -/
@[expose] def writeArrN (σ : RealRAMState) (id : Fin 16) (idx : ℕ) (v : ℕ) : RealRAMState :=
  { σ with
    arrN := Function.update σ.arrN id (Function.update (σ.arrN id) idx v)
    highN := Function.update σ.highN id (max (σ.highN id) (idx + 1)) }

@[simp] theorem writeRegR_regR_self (σ : RealRAMState) (r : Fin 32) (v : ℝ) :
    (σ.writeRegR r v).regR r = v := by
  simp [writeRegR]

@[simp] theorem writeRegR_regR_ne (σ : RealRAMState) {r r' : Fin 32} (h : r' ≠ r) (v : ℝ) :
    (σ.writeRegR r v).regR r' = σ.regR r' := by
  simp [writeRegR, h]

@[simp] theorem writeRegR_regN (σ : RealRAMState) (r : Fin 32) (v : ℝ) :
    (σ.writeRegR r v).regN = σ.regN := rfl

@[simp] theorem writeRegR_arrR (σ : RealRAMState) (r : Fin 32) (v : ℝ) :
    (σ.writeRegR r v).arrR = σ.arrR := rfl

@[simp] theorem writeRegR_arrN (σ : RealRAMState) (r : Fin 32) (v : ℝ) :
    (σ.writeRegR r v).arrN = σ.arrN := rfl

@[simp] theorem writeRegR_highR (σ : RealRAMState) (r : Fin 32) (v : ℝ) :
    (σ.writeRegR r v).highR = σ.highR := rfl

@[simp] theorem writeRegR_highN (σ : RealRAMState) (r : Fin 32) (v : ℝ) :
    (σ.writeRegR r v).highN = σ.highN := rfl

@[simp] theorem writeRegR_writeRegR_same (σ : RealRAMState) (r : Fin 32) (v₁ v₂ : ℝ) :
    (σ.writeRegR r v₁).writeRegR r v₂ = σ.writeRegR r v₂ := by
  ext r' <;> simp [writeRegR]

@[simp] theorem writeRegN_regN_self (σ : RealRAMState) (r : Fin 32) (v : ℕ) :
    (σ.writeRegN r v).regN r = v := by
  simp [writeRegN]

@[simp] theorem writeRegN_regN_ne (σ : RealRAMState) {r r' : Fin 32} (h : r' ≠ r) (v : ℕ) :
    (σ.writeRegN r v).regN r' = σ.regN r' := by
  simp [writeRegN, h]

@[simp] theorem writeRegN_regR (σ : RealRAMState) (r : Fin 32) (v : ℕ) :
    (σ.writeRegN r v).regR = σ.regR := rfl

@[simp] theorem writeRegN_arrR (σ : RealRAMState) (r : Fin 32) (v : ℕ) :
    (σ.writeRegN r v).arrR = σ.arrR := rfl

@[simp] theorem writeRegN_arrN (σ : RealRAMState) (r : Fin 32) (v : ℕ) :
    (σ.writeRegN r v).arrN = σ.arrN := rfl

@[simp] theorem writeRegN_highR (σ : RealRAMState) (r : Fin 32) (v : ℕ) :
    (σ.writeRegN r v).highR = σ.highR := rfl

@[simp] theorem writeRegN_highN (σ : RealRAMState) (r : Fin 32) (v : ℕ) :
    (σ.writeRegN r v).highN = σ.highN := rfl

@[simp] theorem writeArrR_regR (σ : RealRAMState) (id : Fin 16) (idx : ℕ) (v : ℝ) :
    (σ.writeArrR id idx v).regR = σ.regR := rfl

@[simp] theorem writeArrR_regN (σ : RealRAMState) (id : Fin 16) (idx : ℕ) (v : ℝ) :
    (σ.writeArrR id idx v).regN = σ.regN := rfl

@[simp] theorem writeArrR_arrN (σ : RealRAMState) (id : Fin 16) (idx : ℕ) (v : ℝ) :
    (σ.writeArrR id idx v).arrN = σ.arrN := rfl

@[simp] theorem writeArrR_highN (σ : RealRAMState) (id : Fin 16) (idx : ℕ) (v : ℝ) :
    (σ.writeArrR id idx v).highN = σ.highN := rfl

@[simp] theorem writeArrR_arrR_self (σ : RealRAMState) (id : Fin 16) (idx : ℕ) (v : ℝ) :
    (σ.writeArrR id idx v).arrR id idx = v := by
  simp [writeArrR]

@[simp] theorem writeArrR_arrR_ne_idx (σ : RealRAMState) (id : Fin 16) {i j : ℕ} (h : j ≠ i)
    (v : ℝ) : (σ.writeArrR id i v).arrR id j = σ.arrR id j := by
  simp [writeArrR, h]

@[simp] theorem writeArrR_arrR_ne_id (σ : RealRAMState) {id id' : Fin 16} (h : id' ≠ id)
    (idx : ℕ) (v : ℝ) : (σ.writeArrR id idx v).arrR id' = σ.arrR id' := by
  simp [writeArrR, h]

@[simp] theorem writeArrR_highR_self (σ : RealRAMState) (id : Fin 16) (idx : ℕ) (v : ℝ) :
    (σ.writeArrR id idx v).highR id = max (σ.highR id) (idx + 1) := by
  simp [writeArrR]

@[simp] theorem writeArrR_highR_ne (σ : RealRAMState) {id id' : Fin 16} (h : id' ≠ id)
    (idx : ℕ) (v : ℝ) : (σ.writeArrR id idx v).highR id' = σ.highR id' := by
  simp [writeArrR, h]

@[simp] theorem writeArrN_regR (σ : RealRAMState) (id : Fin 16) (idx : ℕ) (v : ℕ) :
    (σ.writeArrN id idx v).regR = σ.regR := rfl

@[simp] theorem writeArrN_regN (σ : RealRAMState) (id : Fin 16) (idx : ℕ) (v : ℕ) :
    (σ.writeArrN id idx v).regN = σ.regN := rfl

@[simp] theorem writeArrN_arrR (σ : RealRAMState) (id : Fin 16) (idx : ℕ) (v : ℕ) :
    (σ.writeArrN id idx v).arrR = σ.arrR := rfl

@[simp] theorem writeArrN_highR (σ : RealRAMState) (id : Fin 16) (idx : ℕ) (v : ℕ) :
    (σ.writeArrN id idx v).highR = σ.highR := rfl

@[simp] theorem writeArrN_arrN_self (σ : RealRAMState) (id : Fin 16) (idx : ℕ) (v : ℕ) :
    (σ.writeArrN id idx v).arrN id idx = v := by
  simp [writeArrN]

@[simp] theorem writeArrN_arrN_ne_idx (σ : RealRAMState) (id : Fin 16) {i j : ℕ} (h : j ≠ i)
    (v : ℕ) : (σ.writeArrN id i v).arrN id j = σ.arrN id j := by
  simp [writeArrN, h]

@[simp] theorem writeArrN_arrN_ne_id (σ : RealRAMState) {id id' : Fin 16} (h : id' ≠ id)
    (idx : ℕ) (v : ℕ) : (σ.writeArrN id idx v).arrN id' = σ.arrN id' := by
  simp [writeArrN, h]

@[simp] theorem writeArrN_highN_self (σ : RealRAMState) (id : Fin 16) (idx : ℕ) (v : ℕ) :
    (σ.writeArrN id idx v).highN id = max (σ.highN id) (idx + 1) := by
  simp [writeArrN]

@[simp] theorem writeArrN_highN_ne (σ : RealRAMState) {id id' : Fin 16} (h : id' ≠ id)
    (idx : ℕ) (v : ℕ) : (σ.writeArrN id idx v).highN id' = σ.highN id' := by
  simp [writeArrN, h]

/-- Bounding `liveSpace` from uniform per-bank high-water caps `MR` and `MN`. -/
theorem liveSpace_le_of_uniform_high (σ : RealRAMState) {MR MN : ℕ}
    (hR : ∀ i : Fin 16, σ.highR i ≤ MR) (hN : ∀ i : Fin 16, σ.highN i ≤ MN) :
    σ.liveSpace ≤ 64 + 16 * MR + 16 * MN := by
  unfold liveSpace
  have s1 : ∑ i : Fin 16, σ.highR i ≤ ∑ _i : Fin 16, MR :=
    Finset.sum_le_sum fun i _ ↦ hR i
  have s2 : ∑ i : Fin 16, σ.highN i ≤ ∑ _i : Fin 16, MN :=
    Finset.sum_le_sum fun i _ ↦ hN i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at s1 s2
  omega

/-- Bounding `liveSpace` from per-bank high-water caps `bR` and `bN`. -/
theorem liveSpace_le_of_high (σ : RealRAMState) (bR bN : Fin 16 → ℕ)
    (hR : ∀ i : Fin 16, σ.highR i ≤ bR i) (hN : ∀ i : Fin 16, σ.highN i ≤ bN i) :
    σ.liveSpace ≤ 64 + (∑ i : Fin 16, bR i) + (∑ i : Fin 16, bN i) := by
  unfold liveSpace
  have s1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hR i
  have s2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hN i
  omega

/-- A single write to real array bank `id` at index `idx` increases `liveSpace` by at most
`idx + 1`. -/
theorem liveSpace_writeArrR_le (σ : RealRAMState) (id : Fin 16) (idx : ℕ) (v : ℝ) :
    (σ.writeArrR id idx v).liveSpace ≤ σ.liveSpace + (idx + 1) := by
  unfold liveSpace writeArrR
  dsimp only
  have hsum : ∑ i : Fin 16, Function.update σ.highR id (max (σ.highR id) (idx + 1)) i ≤
      (∑ i : Fin 16, σ.highR i) + (idx + 1) := by
    have hpt : ∀ i : Fin 16,
        Function.update σ.highR id (max (σ.highR id) (idx + 1)) i ≤
          σ.highR i + (if i = id then idx + 1 else 0) := by
      intro i
      by_cases hi : i = id
      · subst hi; simp
      · simp [hi]
    calc ∑ i : Fin 16, Function.update σ.highR id (max (σ.highR id) (idx + 1)) i
        ≤ ∑ i : Fin 16, (σ.highR i + (if i = id then idx + 1 else 0)) :=
          Finset.sum_le_sum fun i _ ↦ hpt i
      _ = (∑ i : Fin 16, σ.highR i) + ∑ i : Fin 16, (if i = id then idx + 1 else 0) :=
          Finset.sum_add_distrib
      _ = (∑ i : Fin 16, σ.highR i) + (idx + 1) := by simp
  omega

@[simp] theorem liveSpace_writeRegR (σ : RealRAMState) (r : Fin 32) (v : ℝ) :
    (σ.writeRegR r v).liveSpace = σ.liveSpace := rfl

@[simp] theorem liveSpace_writeRegN (σ : RealRAMState) (r : Fin 32) (v : ℕ) :
    (σ.writeRegN r v).liveSpace = σ.liveSpace := rfl

/-- Writing to a real array cannot decrease `liveSpace`. -/
theorem liveSpace_le_writeArrR (σ : RealRAMState) (id : Fin 16) (idx : ℕ) (v : ℝ) :
    σ.liveSpace ≤ (σ.writeArrR id idx v).liveSpace := by
  unfold liveSpace writeArrR
  dsimp only
  have hsum : ∑ i : Fin 16, σ.highR i ≤
      ∑ i : Fin 16, Function.update σ.highR id (max (σ.highR id) (idx + 1)) i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases h : i = id
    · subst h; simp
    · simp [h]
  omega

/-- Writing to a natural array cannot decrease `liveSpace`. -/
theorem liveSpace_le_writeArrN (σ : RealRAMState) (id : Fin 16) (idx : ℕ) (v : ℕ) :
    σ.liveSpace ≤ (σ.writeArrN id idx v).liveSpace := by
  unfold liveSpace writeArrN
  dsimp only
  have hsum : ∑ i : Fin 16, σ.highN i ≤
      ∑ i : Fin 16, Function.update σ.highN id (max (σ.highN id) (idx + 1)) i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases h : i = id
    · subst h; simp
    · simp [h]
  omega

/-- Initial Real-RAM state loaded with a 1.5D terrain `T`: `regN 0 = T.m`, `arrR 0` holds `T.xs`,
and `arrR 1` holds `T.ys`. -/
@[expose] def ofTerrain (T : Terrain) : RealRAMState where
  regR := fun _ ↦ 0
  regN := fun r ↦ if r = 0 then T.m else 0
  arrR := fun id i ↦
    if id = 0 then (if h : i < T.m + 1 then T.xs ⟨i, h⟩ else 0)
    else if id = 1 then (if h : i < T.m + 1 then T.ys ⟨i, h⟩ else 0)
    else 0
  arrN := fun _ _ ↦ 0
  highR := fun id ↦ if id = 0 ∨ id = 1 then T.m + 1 else 0
  highN := fun _ ↦ 0

@[simp] theorem ofTerrain_regR (T : Terrain) (r : Fin 32) :
    (ofTerrain T).regR r = 0 := rfl

@[simp] theorem ofTerrain_regN (T : Terrain) (r : Fin 32) :
    (ofTerrain T).regN r = if r = 0 then T.m else 0 := rfl

@[simp] theorem ofTerrain_arrR (T : Terrain) (id : Fin 16) (i : ℕ) :
    (ofTerrain T).arrR id i =
      if id = 0 then (if h : i < T.m + 1 then T.xs ⟨i, h⟩ else 0)
      else if id = 1 then (if h : i < T.m + 1 then T.ys ⟨i, h⟩ else 0)
      else 0 := rfl

@[simp] theorem ofTerrain_arrN (T : Terrain) (id : Fin 16) (i : ℕ) :
    (ofTerrain T).arrN id i = 0 := rfl

@[simp] theorem ofTerrain_highR (T : Terrain) (id : Fin 16) :
    (ofTerrain T).highR id = if id = 0 ∨ id = 1 then T.m + 1 else 0 := rfl

@[simp] theorem ofTerrain_highN (T : Terrain) (id : Fin 16) :
    (ofTerrain T).highN id = 0 := rfl

/-- Initial Real-RAM state loaded with terrain `T`, vertex bound `k`, and accuracy `eps`. -/
@[expose] def ofTerrainParam (T : Terrain) (k : ℕ) (eps : ℝ) : RealRAMState :=
  ((ofTerrain T).writeRegN 1 k).writeRegR 0 eps

@[simp] theorem ofTerrainParam_regR (T : Terrain) (k : ℕ) (eps : ℝ) (r : Fin 32) :
    (ofTerrainParam T k eps).regR r = if r = 0 then eps else 0 := by
  by_cases h : r = 0 <;> simp [ofTerrainParam, h]

@[simp] theorem ofTerrainParam_regN (T : Terrain) (k : ℕ) (eps : ℝ) (r : Fin 32) :
    (ofTerrainParam T k eps).regN r = if r = 1 then k else if r = 0 then T.m else 0 := by
  by_cases h1 : r = 1
  · subst h1; simp [ofTerrainParam]
  · simp [ofTerrainParam, h1]

@[simp] theorem ofTerrainParam_arrR (T : Terrain) (k : ℕ) (eps : ℝ) :
    (ofTerrainParam T k eps).arrR = (ofTerrain T).arrR := rfl

@[simp] theorem ofTerrainParam_arrN (T : Terrain) (k : ℕ) (eps : ℝ) (id : Fin 16) (i : ℕ) :
    (ofTerrainParam T k eps).arrN id i = 0 := rfl

@[simp] theorem ofTerrainParam_highR (T : Terrain) (k : ℕ) (eps : ℝ) :
    (ofTerrainParam T k eps).highR = (ofTerrain T).highR := rfl

@[simp] theorem ofTerrainParam_highN (T : Terrain) (k : ℕ) (eps : ℝ) (id : Fin 16) :
    (ofTerrainParam T k eps).highN id = 0 := rfl

/-- Zeroing `regN 1` and `regR 0` restores `ofTerrainParam T k eps` to `ofTerrain T`. -/
theorem ofTerrainParam_reset_eq (T : Terrain) (k : ℕ) (eps : ℝ) :
    (((ofTerrainParam T k eps).writeRegN 1 0).writeRegR 0 0) = ofTerrain T := by
  ext r <;> try rfl
  · by_cases h0 : r = 0
    · subst h0; simp
    · simp [h0]
  · by_cases h1 : r = 1
    · subst h1; simp
    · simp [h1]

/-- Exact initial space of `ofTerrain T`. -/
theorem liveSpace_ofTerrain (T : Terrain) :
    (ofTerrain T).liveSpace = 64 + 2 * (T.m + 1) := by
  unfold liveSpace ofTerrain
  dsimp only
  have h1 : (∑ i : Fin 16, if i = (0 : Fin 16) ∨ i = (1 : Fin 16) then T.m + 1 else 0) =
      2 * (T.m + 1) := by
    have hsplit : (∑ i : Fin 16, if i = (0 : Fin 16) ∨ i = (1 : Fin 16) then T.m + 1 else 0) =
        ∑ _i ∈ ({0, 1} : Finset (Fin 16)), (T.m + 1) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp
    rw [hsplit, Finset.sum_pair (by decide)]
    omega
  simp [h1]

/-- Exact initial space of `ofTerrainParam T k eps`. -/
theorem liveSpace_ofTerrainParam (T : Terrain) (k : ℕ) (eps : ℝ) :
    (ofTerrainParam T k eps).liveSpace = 64 + 2 * (T.m + 1) := by
  simp [ofTerrainParam, liveSpace_ofTerrain]

end RealRAMState

/-! ## First-Order Real-RAM Expressions and Statements -/

mutual
  /-- First-order real-valued expressions. -/
  inductive RExpr : Type
    | const (c : ℝ)
    | reg (r : Fin 32)
    | load (id : Fin 16) (idx : NExpr)
    | add (a b : RExpr)
    | sub (a b : RExpr)
    | mul (a b : RExpr)
    | div (a b : RExpr)
    | sqrt (a : RExpr)
    | neg (a : RExpr)
    | abs (a : RExpr)
    | ofNat (e : NExpr)

  /-- First-order natural-valued index expressions. -/
  inductive NExpr : Type
    | const (c : ℕ)
    | reg (r : Fin 32)
    | load (id : Fin 16) (idx : NExpr)
    | add (a b : NExpr)
    | sub (a b : NExpr)
    | mul (a b : NExpr)
    | div (a b : NExpr)
    | mod (a b : NExpr)
    | floor (a : RExpr)
    | ceil (a : RExpr)
end

/-- First-order boolean guard expressions. -/
inductive BExpr : Type
  | rle (a b : RExpr)
  | rlt (a b : RExpr)
  | nle (a b : NExpr)
  | nlt (a b : NExpr)
  | neq (a b : NExpr)
  | bnot (a : BExpr)
  | band (a b : BExpr)
  | bor (a b : BExpr)

mutual
  /-- Evaluate a real expression in state `σ`. -/
  @[expose] noncomputable def evalR : RExpr → RealRAMState → ℝ
    | .const c, _ => c
    | .reg r, σ => σ.regR r
    | .load id idx, σ => σ.arrR id (evalN idx σ)
    | .add a b, σ => evalR a σ + evalR b σ
    | .sub a b, σ => evalR a σ - evalR b σ
    | .mul a b, σ => evalR a σ * evalR b σ
    | .div a b, σ => evalR a σ / evalR b σ
    | .sqrt a, σ => Real.sqrt (evalR a σ)
    | .neg a, σ => -(evalR a σ)
    | .abs a, σ => |evalR a σ|
    | .ofNat e, σ => (evalN e σ : ℝ)

  /-- Evaluate a natural index expression in state `σ`. -/
  @[expose] noncomputable def evalN : NExpr → RealRAMState → ℕ
    | .const c, _ => c
    | .reg r, σ => σ.regN r
    | .load id idx, σ => σ.arrN id (evalN idx σ)
    | .add a b, σ => evalN a σ + evalN b σ
    | .sub a b, σ => evalN a σ - evalN b σ
    | .mul a b, σ => evalN a σ * evalN b σ
    | .div a b, σ => evalN a σ / evalN b σ
    | .mod a b, σ => evalN a σ % evalN b σ
    | .floor a, σ => Nat.floor (evalR a σ)
    | .ceil a, σ => Nat.ceil (evalR a σ)
end

/-- Evaluate a boolean expression in state `σ`. -/
@[expose] noncomputable def evalB : BExpr → RealRAMState → Bool
  | .rle a b, σ => decide (evalR a σ ≤ evalR b σ)
  | .rlt a b, σ => decide (evalR a σ < evalR b σ)
  | .nle a b, σ => decide (evalN a σ ≤ evalN b σ)
  | .nlt a b, σ => decide (evalN a σ < evalN b σ)
  | .neq a b, σ => decide (evalN a σ = evalN b σ)
  | .bnot a, σ => !(evalB a σ)
  | .band a b, σ => evalB a σ && evalB b σ
  | .bor a b, σ => evalB a σ || evalB b σ

@[simp] theorem evalB_rle (a b : RExpr) (σ : RealRAMState) :
    evalB (.rle a b) σ = decide (evalR a σ ≤ evalR b σ) := rfl

@[simp] theorem evalB_rlt (a b : RExpr) (σ : RealRAMState) :
    evalB (.rlt a b) σ = decide (evalR a σ < evalR b σ) := rfl

@[simp] theorem evalB_nle (a b : NExpr) (σ : RealRAMState) :
    evalB (.nle a b) σ = decide (evalN a σ ≤ evalN b σ) := rfl

@[simp] theorem evalB_nlt (a b : NExpr) (σ : RealRAMState) :
    evalB (.nlt a b) σ = decide (evalN a σ < evalN b σ) := rfl

@[simp] theorem evalB_neq (a b : NExpr) (σ : RealRAMState) :
    evalB (.neq a b) σ = decide (evalN a σ = evalN b σ) := rfl

@[simp] theorem evalB_bnot (a : BExpr) (σ : RealRAMState) :
    evalB (.bnot a) σ = !(evalB a σ) := rfl

@[simp] theorem evalB_band (a b : BExpr) (σ : RealRAMState) :
    evalB (.band a b) σ = (evalB a σ && evalB b σ) := rfl

@[simp] theorem evalB_bor (a b : BExpr) (σ : RealRAMState) :
    evalB (.bor a b) σ = (evalB a σ || evalB b σ) := rfl

mutual
  /-- Exact operation count of a real expression. -/
  @[expose] def costR : RExpr → ℕ
    | .const _ => 1
    | .reg _ => 1
    | .load _ idx => 1 + costN idx
    | .add a b => 1 + costR a + costR b
    | .sub a b => 1 + costR a + costR b
    | .mul a b => 1 + costR a + costR b
    | .div a b => 1 + costR a + costR b
    | .sqrt a => 1 + costR a
    | .neg a => 1 + costR a
    | .abs a => 1 + costR a
    | .ofNat e => 1 + costN e

  /-- Exact operation count of a natural expression. -/
  @[expose] def costN : NExpr → ℕ
    | .const _ => 1
    | .reg _ => 1
    | .load _ idx => 1 + costN idx
    | .add a b => 1 + costN a + costN b
    | .sub a b => 1 + costN a + costN b
    | .mul a b => 1 + costN a + costN b
    | .div a b => 1 + costN a + costN b
    | .mod a b => 1 + costN a + costN b
    | .floor a => 1 + costR a
    | .ceil a => 1 + costR a
end

/-- Exact operation count of a boolean expression. -/
@[expose] def costB : BExpr → ℕ
  | .rle a b => 1 + costR a + costR b
  | .rlt a b => 1 + costR a + costR b
  | .nle a b => 1 + costN a + costN b
  | .nlt a b => 1 + costN a + costN b
  | .neq a b => 1 + costN a + costN b
  | .bnot a => 1 + costB a
  | .band a b => 1 + costB a + costB b
  | .bor a b => 1 + costB a + costB b

@[simp] theorem costB_rle (a b : RExpr) : costB (.rle a b) = 1 + costR a + costR b := rfl
@[simp] theorem costB_rlt (a b : RExpr) : costB (.rlt a b) = 1 + costR a + costR b := rfl
@[simp] theorem costB_nle (a b : NExpr) : costB (.nle a b) = 1 + costN a + costN b := rfl
@[simp] theorem costB_nlt (a b : NExpr) : costB (.nlt a b) = 1 + costN a + costN b := rfl
@[simp] theorem costB_neq (a b : NExpr) : costB (.neq a b) = 1 + costN a + costN b := rfl
@[simp] theorem costB_bnot (a : BExpr) : costB (.bnot a) = 1 + costB a := rfl
@[simp] theorem costB_band (a b : BExpr) : costB (.band a b) = 1 + costB a + costB b := rfl
@[simp] theorem costB_bor (a b : BExpr) : costB (.bor a b) = 1 + costB a + costB b := rfl

/-- Structured first-order Real-RAM statements. `allowSegOpt = false` is the pure algebraic
Real RAM; `allowSegOpt = true` additionally permits the single 4-point algebraic segment-perimeter
maximizer `segOpt`. -/
inductive Stmt (allowSegOpt : Bool) : Type
  | skip
  | setR (r : Fin 32) (e : RExpr)
  | setN (r : Fin 32) (e : NExpr)
  | storeR (id : Fin 16) (idx : NExpr) (e : RExpr)
  | storeN (id : Fin 16) (idx : NExpr) (e : NExpr)
  | seq (s₁ s₂ : Stmt allowSegOpt)
  | ite (c : BExpr) (t f : Stmt allowSegOpt)
  | whileLoop (c : BExpr) (body : Stmt allowSegOpt)
  | segOpt (h : allowSegOpt = true)
      (t1x t1y t2x t2y uLx uLy uRx uRy outX outY : Fin 32)

/-- Sequential composition of a list of statements. -/
@[expose] def seqList {b : Bool} : List (Stmt b) → Stmt b
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (seqList ss)

@[simp] theorem seqList_nil {b : Bool} : seqList ([] : List (Stmt b)) = .skip := rfl

@[simp] theorem seqList_singleton {b : Bool} (s : Stmt b) : seqList [s] = s := rfl

@[simp] theorem seqList_cons_cons {b : Bool} (s₁ s₂ : Stmt b) (ss : List (Stmt b)) :
    seqList (s₁ :: s₂ :: ss) = .seq s₁ (seqList (s₂ :: ss)) := rfl

/-- State update performed by the `segOpt` primitive. -/
@[expose] noncomputable def segOptUpdate (σ : RealRAMState)
    (t1x t1y t2x t2y uLx uLy uRx uRy outX outY : Fin 32) : RealRAMState :=
  let p := segOptPoint (mkPt (σ.regR t1x) (σ.regR t1y)) (mkPt (σ.regR t2x) (σ.regR t2y))
    (mkPt (σ.regR uLx) (σ.regR uLy)) (mkPt (σ.regR uRx) (σ.regR uRy))
  (σ.writeRegR outX (p 0)).writeRegR outY (p 1)

@[simp] theorem segOptUpdate_regR_outY (σ : RealRAMState)
    (t1x t1y t2x t2y uLx uLy uRx uRy outX outY : Fin 32) :
    (segOptUpdate σ t1x t1y t2x t2y uLx uLy uRx uRy outX outY).regR outY =
      segOptPoint (mkPt (σ.regR t1x) (σ.regR t1y)) (mkPt (σ.regR t2x) (σ.regR t2y))
        (mkPt (σ.regR uLx) (σ.regR uLy)) (mkPt (σ.regR uRx) (σ.regR uRy)) 1 := by
  simp [segOptUpdate]

@[simp] theorem segOptUpdate_regR_outX (σ : RealRAMState)
    (t1x t1y t2x t2y uLx uLy uRx uRy outX outY : Fin 32) (hne : outX ≠ outY) :
    (segOptUpdate σ t1x t1y t2x t2y uLx uLy uRx uRy outX outY).regR outX =
      segOptPoint (mkPt (σ.regR t1x) (σ.regR t1y)) (mkPt (σ.regR t2x) (σ.regR t2y))
        (mkPt (σ.regR uLx) (σ.regR uLy)) (mkPt (σ.regR uRx) (σ.regR uRy)) 0 := by
  simp [segOptUpdate, hne]

@[simp] theorem segOptUpdate_regR_ne (σ : RealRAMState)
    (t1x t1y t2x t2y uLx uLy uRx uRy outX outY r : Fin 32)
    (hx : r ≠ outX) (hy : r ≠ outY) :
    (segOptUpdate σ t1x t1y t2x t2y uLx uLy uRx uRy outX outY).regR r = σ.regR r := by
  simp [segOptUpdate, hx, hy]

@[simp] theorem segOptUpdate_regN (σ : RealRAMState)
    (t1x t1y t2x t2y uLx uLy uRx uRy outX outY : Fin 32) :
    (segOptUpdate σ t1x t1y t2x t2y uLx uLy uRx uRy outX outY).regN = σ.regN := rfl

@[simp] theorem segOptUpdate_arrR (σ : RealRAMState)
    (t1x t1y t2x t2y uLx uLy uRx uRy outX outY : Fin 32) :
    (segOptUpdate σ t1x t1y t2x t2y uLx uLy uRx uRy outX outY).arrR = σ.arrR := rfl

@[simp] theorem segOptUpdate_arrN (σ : RealRAMState)
    (t1x t1y t2x t2y uLx uLy uRx uRy outX outY : Fin 32) :
    (segOptUpdate σ t1x t1y t2x t2y uLx uLy uRx uRy outX outY).arrN = σ.arrN := rfl

@[simp] theorem segOptUpdate_highR (σ : RealRAMState)
    (t1x t1y t2x t2y uLx uLy uRx uRy outX outY : Fin 32) :
    (segOptUpdate σ t1x t1y t2x t2y uLx uLy uRx uRy outX outY).highR = σ.highR := rfl

@[simp] theorem segOptUpdate_highN (σ : RealRAMState)
    (t1x t1y t2x t2y uLx uLy uRx uRy outX outY : Fin 32) :
    (segOptUpdate σ t1x t1y t2x t2y uLx uLy uRx uRy outX outY).highN = σ.highN := rfl

/-- Deterministic big-step operational semantics `Exec s σ σ' steps` for the Real RAM. -/
inductive Exec {b : Bool} : Stmt b → RealRAMState → RealRAMState → ℕ → Prop
  | skip (σ : RealRAMState) : Exec .skip σ σ 0
  | setR (r : Fin 32) (e : RExpr) (σ : RealRAMState) :
      Exec (.setR r e) σ (σ.writeRegR r (evalR e σ)) (1 + costR e)
  | setN (r : Fin 32) (e : NExpr) (σ : RealRAMState) :
      Exec (.setN r e) σ (σ.writeRegN r (evalN e σ)) (1 + costN e)
  | storeR (id : Fin 16) (idx : NExpr) (e : RExpr) (σ : RealRAMState) :
      Exec (.storeR id idx e) σ (σ.writeArrR id (evalN idx σ) (evalR e σ))
        (1 + costN idx + costR e)
  | storeN (id : Fin 16) (idx : NExpr) (e : NExpr) (σ : RealRAMState) :
      Exec (.storeN id idx e) σ (σ.writeArrN id (evalN idx σ) (evalN e σ))
        (1 + costN idx + costN e)
  | seq {s₁ s₂ : Stmt b} {σ σ₁ σ₂ : RealRAMState} {t₁ t₂ : ℕ}
      (h₁ : Exec s₁ σ σ₁ t₁) (h₂ : Exec s₂ σ₁ σ₂ t₂) :
      Exec (.seq s₁ s₂) σ σ₂ (t₁ + t₂)
  | iteTrue {c : BExpr} {t f : Stmt b} {σ σ' : RealRAMState} {dt : ℕ}
      (hc : evalB c σ = true) (ht : Exec t σ σ' dt) :
      Exec (.ite c t f) σ σ' (1 + costB c + dt)
  | iteFalse {c : BExpr} {t f : Stmt b} {σ σ' : RealRAMState} {dt : ℕ}
      (hc : evalB c σ = false) (hf : Exec f σ σ' dt) :
      Exec (.ite c t f) σ σ' (1 + costB c + dt)
  | whileFalse {c : BExpr} {body : Stmt b} {σ : RealRAMState}
      (hc : evalB c σ = false) :
      Exec (.whileLoop c body) σ σ (1 + costB c)
  | whileTrue {c : BExpr} {body : Stmt b} {σ σ₁ σ₂ : RealRAMState} {t₁ t₂ : ℕ}
      (hc : evalB c σ = true) (hb : Exec body σ σ₁ t₁)
      (hw : Exec (.whileLoop c body) σ₁ σ₂ t₂) :
      Exec (.whileLoop c body) σ σ₂ (1 + costB c + t₁ + t₂)
  | segOpt (h : b = true) (t1x t1y t2x t2y uLx uLy uRx uRy outX outY : Fin 32)
      (σ : RealRAMState) :
      Exec (.segOpt h t1x t1y t2x t2y uLx uLy uRx uRy outX outY) σ
        (segOptUpdate σ t1x t1y t2x t2y uLx uLy uRx uRy outX outY) 1

/-- Real-RAM execution is completely deterministic in both final state and exact step count. -/
theorem Exec.deterministic {b : Bool} {s : Stmt b} {σ σ₁ σ₂ : RealRAMState} {t₁ t₂ : ℕ}
    (h₁ : Exec s σ σ₁ t₁) (h₂ : Exec s σ σ₂ t₂) : σ₁ = σ₂ ∧ t₁ = t₂ := by
  induction h₁ generalizing σ₂ t₂ with
  | skip => cases h₂; exact ⟨rfl, rfl⟩
  | setR => cases h₂; exact ⟨rfl, rfl⟩
  | setN => cases h₂; exact ⟨rfl, rfl⟩
  | storeR => cases h₂; exact ⟨rfl, rfl⟩
  | storeN => cases h₂; exact ⟨rfl, rfl⟩
  | seq _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq h₁' h₂' =>
      obtain ⟨rfl, rfl⟩ := ih₁ h₁'
      obtain ⟨rfl, rfl⟩ := ih₂ h₂'
      exact ⟨rfl, rfl⟩
  | iteTrue hc _ ih =>
    cases h₂ with
    | iteTrue _ ht' =>
      obtain ⟨rfl, rfl⟩ := ih ht'
      exact ⟨rfl, rfl⟩
    | iteFalse hc' _ => simp [hc] at hc'
  | iteFalse hc _ ih =>
    cases h₂ with
    | iteTrue hc' _ => simp [hc] at hc'
    | iteFalse _ hf' =>
      obtain ⟨rfl, rfl⟩ := ih hf'
      exact ⟨rfl, rfl⟩
  | whileFalse hc =>
    cases h₂ with
    | whileFalse _ => exact ⟨rfl, rfl⟩
    | whileTrue hc' _ _ => simp [hc] at hc'
  | whileTrue hc _ _ ihb ihw =>
    cases h₂ with
    | whileFalse hc' => simp [hc] at hc'
    | whileTrue _ hb' hw' =>
      obtain ⟨rfl, rfl⟩ := ihb hb'
      obtain ⟨rfl, rfl⟩ := ihw hw'
      exact ⟨rfl, rfl⟩
  | segOpt => cases h₂; exact ⟨rfl, rfl⟩

/-- Array high-water marks are monotonically nondecreasing during execution. -/
theorem Exec.high_mono {b : Bool} {s : Stmt b} {σ σ' : RealRAMState} {t : ℕ}
    (h : Exec s σ σ' t) :
    (∀ id, σ.highR id ≤ σ'.highR id) ∧ (∀ id, σ.highN id ≤ σ'.highN id) := by
  induction h with
  | skip => exact ⟨fun _ ↦ le_refl _, fun _ ↦ le_refl _⟩
  | setR => exact ⟨fun _ ↦ le_refl _, fun _ ↦ le_refl _⟩
  | setN => exact ⟨fun _ ↦ le_refl _, fun _ ↦ le_refl _⟩
  | storeR id idx e σ =>
    refine ⟨fun j ↦ ?_, fun _ ↦ le_refl _⟩
    by_cases hj : j = id
    · subst hj; simp [RealRAMState.writeArrR]
    · simp [RealRAMState.writeArrR, hj]
  | storeN id idx e σ =>
    refine ⟨fun _ ↦ le_refl _, fun j ↦ ?_⟩
    by_cases hj : j = id
    · subst hj; simp [RealRAMState.writeArrN]
    · simp [RealRAMState.writeArrN, hj]
  | seq _ _ ih₁ ih₂ =>
    exact ⟨fun id ↦ (ih₁.1 id).trans (ih₂.1 id), fun id ↦ (ih₁.2 id).trans (ih₂.2 id)⟩
  | iteTrue _ _ ih => exact ih
  | iteFalse _ _ ih => exact ih
  | whileFalse => exact ⟨fun _ ↦ le_refl _, fun _ ↦ le_refl _⟩
  | whileTrue _ _ _ ihb ihw =>
    exact ⟨fun id ↦ (ihb.1 id).trans (ihw.1 id), fun id ↦ (ihb.2 id).trans (ihw.2 id)⟩
  | segOpt => exact ⟨fun _ ↦ le_refl _, fun _ ↦ le_refl _⟩

/-- `liveSpace` is monotonically nondecreasing across execution, so `σ'.liveSpace` equals the
peak memory usage of the entire run. -/
theorem Exec.liveSpace_mono {b : Bool} {s : Stmt b} {σ σ' : RealRAMState} {t : ℕ}
    (h : Exec s σ σ' t) : σ.liveSpace ≤ σ'.liveSpace := by
  obtain ⟨hR, hN⟩ := h.high_mono
  unfold RealRAMState.liveSpace
  have s1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hR i
  have s2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hN i
  omega

/-- Pure statements (`Stmt false`) embed faithfully into `Stmt true` with identical semantics. -/
@[expose] def Stmt.lift : Stmt false → Stmt true
  | .skip => .skip
  | .setR r e => .setR r e
  | .setN r e => .setN r e
  | .storeR id idx e => .storeR id idx e
  | .storeN id idx e => .storeN id idx e
  | .seq s₁ s₂ => .seq s₁.lift s₂.lift
  | .ite c t f => .ite c t.lift f.lift
  | .whileLoop c body => .whileLoop c body.lift

/-- Lifting a pure `Stmt false` preserves `Exec` exactly. -/
theorem Exec.lift {s : Stmt false} {σ σ' : RealRAMState} {t : ℕ}
    (h : Exec s σ σ' t) : Exec s.lift σ σ' t := by
  induction h with
  | skip => exact .skip _
  | setR => exact .setR _ _ _
  | setN => exact .setN _ _ _
  | storeR => exact .storeR _ _ _ _
  | storeN => exact .storeN _ _ _ _
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | iteTrue hc _ ih => exact .iteTrue hc ih
  | iteFalse hc _ ih => exact .iteFalse hc ih
  | whileFalse hc => exact .whileFalse hc
  | whileTrue hc _ _ ihb ihw => exact .whileTrue hc ihb ihw
  | segOpt h => cases h

/-- Amortized potential-function rule for `whileLoop`: if each body execution decreases `variant`
and pays its step cost out of potential `Phi`, then `whileLoop c body` terminates with `Inv`,
guard `false`, and total steps `≤ Phi σ + 1 + costB c`. -/
theorem exec_while_potential {b : Bool} {c : BExpr} {body : Stmt b}
    (Inv : RealRAMState → Prop) (variant : RealRAMState → ℕ) (Phi : RealRAMState → ℕ)
    (hstep : ∀ σ, Inv σ → evalB c σ = true →
      ∃ σ₁ dt, Exec body σ σ₁ dt ∧ Inv σ₁ ∧ variant σ₁ < variant σ ∧
        1 + costB c + dt + Phi σ₁ ≤ Phi σ) :
    ∀ σ, Inv σ →
      ∃ σ' steps, Exec (.whileLoop c body) σ σ' steps ∧ Inv σ' ∧ evalB c σ' = false ∧
        steps + Phi σ' ≤ Phi σ + (1 + costB c) := by
  intro σ hInv
  induction hvar : variant σ using Nat.strong_induction_on generalizing σ with
  | ind v ih =>
    cases hguard : evalB c σ with
    | false =>
      exact ⟨σ, 1 + costB c, .whileFalse hguard, hInv, hguard, by omega⟩
    | true =>
      obtain ⟨σ₁, dt, hb, hInv₁, hlt, hphi⟩ := hstep σ hInv hguard
      rw [hvar] at hlt
      obtain ⟨σ₂, t₂, hw, hInv₂, hguard₂, hbound₂⟩ := ih (variant σ₁) hlt σ₁ hInv₁ rfl
      refine ⟨σ₂, 1 + costB c + dt + t₂, .whileTrue hguard hb hw, hInv₂, hguard₂, ?_⟩
      omega

end Papers.arxiv_2206_02396
