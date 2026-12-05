module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Ennaji, Quentin Mérigot, Luca Nenna,
   Brendan Pass, "Robust risk management via multi-marginal optimal transport",
   arXiv:2211.07694 (v1), https://arxiv.org/abs/2211.07694. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07694.Defs
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Multi-Marginal OT: Compatibility, Sign-Flip Involution, and 3-Cycle Criterion

This module establishes the sign-flip involution reduction of compatibility and `s`-comonotone
couplings to supermodularity and the quantile coupling, characterizes strict partition
compatibility via the 3-cycle condition for `3 ≤ m`, and formalizes the Discrepancy #1
counterexamples (`m = 2` strict vacuity and `m = 4` unbalanced 4-cycle) in Lean with standard
axioms.

## Main declarations

* `Papers.«arxiv-2211.07694».IsSupermodularOn.isCompatibleWrt_univ`,
  `Papers.«arxiv-2211.07694».IsSupermodularOn.isWeaklyCompatibleOn`,
  `Papers.«arxiv-2211.07694».IsStrictlySupermodularOn.isStrictlyCompatibleWrt_univ`,
  `Papers.«arxiv-2211.07694».IsStrictlySupermodularOn.isStrictlyCompatibleOn`,
  `Papers.«arxiv-2211.07694».sComonotoneCoupling_univ`: reduction of supermodularity to
  `Set.univ`-compatibility and identification of the `Set.univ`-comonotone coupling as the
  quantile coupling.
* `Papers.«arxiv-2211.07694».coordSignFlip`,
  `Papers.«arxiv-2211.07694».flippedLower`,
  `Papers.«arxiv-2211.07694».flippedUpper`,
  `Papers.«arxiv-2211.07694».isCompatibleWrt_iff_isSupermodularOn_comp`,
  `Papers.«arxiv-2211.07694».isStrictlyCompatibleWrt_iff_isStrictlySupermodularOn_comp`,
  `Papers.«arxiv-2211.07694».quantile_map_neg_ae`,
  `Papers.«arxiv-2211.07694».map_coordSignFlip_sComonotoneCoupling`: coordinate sign-flip reduction
  for compatibility and `s`-comonotone couplings.
* `Papers.«arxiv-2211.07694».isStrictlyCompatibleOn_iff_isTriangleStrictlyCompatibleOn`: for
  `3 ≤ m`, strict partition compatibility on a nonempty box equals $C^2$ regularity plus the
  3-cycle strict compatibility condition.
* `Papers.«arxiv-2211.07694».twoMarginal_zero_isTriangleStrictlyCompatibleOn`,
  `Papers.«arxiv-2211.07694».twoMarginal_zero_nonunique_sComonotoneCoupling`,
  `Papers.«arxiv-2211.07694».fourCycleSurplus`,
  `Papers.«arxiv-2211.07694».isTriangleWeaklyCompatibleOn_fourCycleSurplus`,
  `Papers.«arxiv-2211.07694».not_isWeaklyCompatibleOn_fourCycleSurplus`,
  `Papers.«arxiv-2211.07694».fourCycleWitnessMeasure`,
  `Papers.«arxiv-2211.07694».not_isOptimalMultiPlan_sComonotoneCoupling_fourCycle`: explicit
  Discrepancy #1 counterexamples (`m = 2` strict vacuity and `m = 4` unbalanced 4-cycle).

## Source correspondence

* Section 2 (Remark 4, `rem: supermodularity vs compatibility`):
  `IsSupermodularOn.isWeaklyCompatibleOn`,
  `IsStrictlySupermodularOn.isStrictlyCompatibleOn`,
  `coordSignFlip`, `isCompatibleWrt_iff_isSupermodularOn_comp`,
  `isStrictlyCompatibleWrt_iff_isStrictlySupermodularOn_comp`,
  `map_coordSignFlip_sComonotoneCoupling`.
* Section 2 (Definition 2, 3-cycle vs partition compatibility):
  `isStrictlyCompatibleOn_iff_isTriangleStrictlyCompatibleOn`, and Discrepancy #1 counterexamples
  (`m = 2` strict, `m = 4` weak).
* Section 2 (Remark 6): `sComonotoneCoupling_univ`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ContDiff ENNReal Topology

namespace Papers.arxiv_2211_07694

/-! ### 1. Supermodularity, sign-flip involution, and Remark 4 / Remark 6 -/

/-- A supermodular function on `box a b` is weakly compatible with respect to `S_pos = Set.univ`. -/
theorem IsSupermodularOn.isCompatibleWrt_univ {m : ℕ} {a b : Fin m → ℝ}
    {s : (Fin m → ℝ) → ℝ} (hs : IsSupermodularOn a b s) :
    IsCompatibleWrt a b Set.univ s := by
  rw [isSupermodularOn_iff] at hs
  rw [isCompatibleWrt_iff]
  refine ⟨hs.1, fun i j hij x hx ↦ ⟨fun _ ↦ hs.2 i j hij x hx, fun hopp ↦ ?_⟩⟩
  exfalso
  exact (hopp.mp (Set.mem_univ i)) (Set.mem_univ j)

/-- Every supermodular function on `box a b` is weakly compatible on `box a b`. -/
theorem IsSupermodularOn.isWeaklyCompatibleOn {m : ℕ} {a b : Fin m → ℝ}
    {s : (Fin m → ℝ) → ℝ} (hs : IsSupermodularOn a b s) :
    IsWeaklyCompatibleOn a b s := by
  rw [isWeaklyCompatibleOn_iff]
  exact ⟨Set.univ, hs.isCompatibleWrt_univ⟩

/-- A strictly supermodular function on `box a b` is strictly compatible with respect to
`S_pos = Set.univ`. -/
theorem IsStrictlySupermodularOn.isStrictlyCompatibleWrt_univ {m : ℕ} {a b : Fin m → ℝ}
    {s : (Fin m → ℝ) → ℝ} (hs : IsStrictlySupermodularOn a b s) :
    IsStrictlyCompatibleWrt a b Set.univ s := by
  rw [isStrictlySupermodularOn_iff] at hs
  rw [isStrictlyCompatibleWrt_iff]
  refine ⟨hs.1, fun i j hij x hx ↦ ⟨fun _ ↦ hs.2 i j hij x hx, fun hopp ↦ ?_⟩⟩
  exfalso
  exact (hopp.mp (Set.mem_univ i)) (Set.mem_univ j)

/-- Every strictly supermodular function on `box a b` is strictly compatible on `box a b`. -/
theorem IsStrictlySupermodularOn.isStrictlyCompatibleOn {m : ℕ} {a b : Fin m → ℝ}
    {s : (Fin m → ℝ) → ℝ} (hs : IsStrictlySupermodularOn a b s) :
    IsStrictlyCompatibleOn a b s := by
  rw [isStrictlyCompatibleOn_iff]
  exact ⟨Set.univ, hs.isStrictlyCompatibleWrt_univ⟩

/-- For `S_pos = Set.univ`, the `s`-comonotone coupling is the classical comonotone coupling
`(t ↦ (μ 0).quantile t, ..., (μ (m - 1)).quantile t)_# Leb_{(0, 1)}`. -/
theorem sComonotoneCoupling_univ {m : ℕ} (μ : Fin m → Measure ℝ) :
    sComonotoneCoupling Set.univ μ =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun t i ↦ (μ i).quantile t) := by
  rw [sComonotoneCoupling_def]
  have hfun : (fun t i ↦ comonotoneCoord Set.univ μ i t) = fun t i ↦ (μ i).quantile t := by
    ext t i
    exact comonotoneCoord_of_mem (Set.mem_univ i) t
  rw [hfun]

/-- The coordinate sign-flip involution sending `x i` to `x i` for `i ∈ S_pos` and `- x i` for
`i ∉ S_pos`. -/
def coordSignFlip {m : ℕ} (S_pos : Set (Fin m)) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ by classical exact if i ∈ S_pos then x i else - x i

/-- Definitional equality for `coordSignFlip`. -/
theorem coordSignFlip_def {m : ℕ} (S_pos : Set (Fin m)) (x : Fin m → ℝ) :
    coordSignFlip S_pos x =
      fun i ↦ by classical exact if i ∈ S_pos then x i else - x i := by
  rfl

/-- Coordinatewise evaluation of `coordSignFlip` on `i ∈ S_pos`. -/
@[simp, grind =]
theorem coordSignFlip_of_mem {m : ℕ} {S_pos : Set (Fin m)} {x : Fin m → ℝ} {i : Fin m}
    (hi : i ∈ S_pos) : coordSignFlip S_pos x i = x i := by
  classical simp [coordSignFlip, hi]

/-- Coordinatewise evaluation of `coordSignFlip` on `i ∉ S_pos`. -/
@[simp, grind =]
theorem coordSignFlip_of_notMem {m : ℕ} {S_pos : Set (Fin m)} {x : Fin m → ℝ} {i : Fin m}
    (hi : i ∉ S_pos) : coordSignFlip S_pos x i = - x i := by
  classical simp [coordSignFlip, hi]

/-- Applying `coordSignFlip S_pos` twice returns the identity. -/
@[simp, grind =]
theorem coordSignFlip_involutive {m : ℕ} (S_pos : Set (Fin m)) :
    Function.Involutive (coordSignFlip S_pos) := fun x ↦ by
  ext i; by_cases hi : i ∈ S_pos <;> simp [hi]

/-- `coordSignFlip S_pos` is continuous. -/
@[continuity, fun_prop]
theorem continuous_coordSignFlip {m : ℕ} (S_pos : Set (Fin m)) :
    Continuous (coordSignFlip S_pos) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i ∈ S_pos
  · rw [funext fun x ↦ coordSignFlip_of_mem (x := x) hi]; exact continuous_apply i
  · rw [funext fun x ↦ coordSignFlip_of_notMem (x := x) hi]; exact (continuous_apply i).neg

/-- `coordSignFlip S_pos` is measurable. -/
@[fun_prop]
theorem measurable_coordSignFlip {m : ℕ} (S_pos : Set (Fin m)) :
    Measurable (coordSignFlip S_pos) :=
  (continuous_coordSignFlip S_pos).measurable

/-- The lower box endpoints after applying `coordSignFlip S_pos`. -/
def flippedLower {m : ℕ} (S_pos : Set (Fin m)) (a b : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ by classical exact if i ∈ S_pos then a i else - b i

/-- Definitional equality for `flippedLower`. -/
theorem flippedLower_def {m : ℕ} (S_pos : Set (Fin m)) (a b : Fin m → ℝ) :
    flippedLower S_pos a b =
      fun i ↦ by classical exact if i ∈ S_pos then a i else - b i := by rfl

/-- Evaluation of `flippedLower` for `i ∈ S_pos`. -/
@[simp, grind =]
theorem flippedLower_of_mem {m : ℕ} {S_pos : Set (Fin m)} {a b : Fin m → ℝ} {i : Fin m}
    (hi : i ∈ S_pos) : flippedLower S_pos a b i = a i := by
  classical simp [flippedLower, hi]

/-- Evaluation of `flippedLower` for `i ∉ S_pos`. -/
@[simp, grind =]
theorem flippedLower_of_notMem {m : ℕ} {S_pos : Set (Fin m)} {a b : Fin m → ℝ} {i : Fin m}
    (hi : i ∉ S_pos) : flippedLower S_pos a b i = - b i := by
  classical simp [flippedLower, hi]

/-- The upper box endpoints after applying `coordSignFlip S_pos`. -/
def flippedUpper {m : ℕ} (S_pos : Set (Fin m)) (a b : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ by classical exact if i ∈ S_pos then b i else - a i

/-- Definitional equality for `flippedUpper`. -/
theorem flippedUpper_def {m : ℕ} (S_pos : Set (Fin m)) (a b : Fin m → ℝ) :
    flippedUpper S_pos a b =
      fun i ↦ by classical exact if i ∈ S_pos then b i else - a i := by rfl

/-- Evaluation of `flippedUpper` for `i ∈ S_pos`. -/
@[simp, grind =]
theorem flippedUpper_of_mem {m : ℕ} {S_pos : Set (Fin m)} {a b : Fin m → ℝ} {i : Fin m}
    (hi : i ∈ S_pos) : flippedUpper S_pos a b i = b i := by
  classical simp [flippedUpper, hi]

/-- Evaluation of `flippedUpper` for `i ∉ S_pos`. -/
@[simp, grind =]
theorem flippedUpper_of_notMem {m : ℕ} {S_pos : Set (Fin m)} {a b : Fin m → ℝ} {i : Fin m}
    (hi : i ∉ S_pos) : flippedUpper S_pos a b i = - a i := by
  classical simp [flippedUpper, hi]

/-- `coordSignFlip S_pos` maps `box a b` bijectively onto
`box (flippedLower S_pos a b) (flippedUpper S_pos a b)`. -/
@[grind =]
theorem coordSignFlip_mem_box_iff {m : ℕ} {S_pos : Set (Fin m)} {a b x : Fin m → ℝ} :
    coordSignFlip S_pos x ∈ box (flippedLower S_pos a b) (flippedUpper S_pos a b) ↔
      x ∈ box a b := by
  rw [mem_box_iff, mem_box_iff]
  refine forall_congr' fun i ↦ ?_
  by_cases hi : i ∈ S_pos
  · simp [hi]
  · simp only [hi, not_false_eq_true, flippedLower_of_notMem, coordSignFlip_of_notMem,
      flippedUpper_of_notMem]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- `coordSignFlip S_pos` maps `box (flippedLower S_pos a b) (flippedUpper S_pos a b)` back into
`box a b`. -/
theorem coordSignFlip_mem_box_of_mem_flipped {m : ℕ} {S_pos : Set (Fin m)} {a b y : Fin m → ℝ}
    (hy : y ∈ box (flippedLower S_pos a b) (flippedUpper S_pos a b)) :
    coordSignFlip S_pos y ∈ box a b := by
  rwa [← coordSignFlip_mem_box_iff (S_pos := S_pos) (a := a) (b := b),
    coordSignFlip_involutive S_pos y]

/-- The continuous linear equivalence on `Fin m → ℝ` induced by `coordSignFlip S_pos`. -/
private def coordSignFlipCLE {m : ℕ} (S_pos : Set (Fin m)) :
    (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ) where
  toFun := coordSignFlip S_pos
  invFun := coordSignFlip S_pos
  left_inv := coordSignFlip_involutive S_pos
  right_inv := coordSignFlip_involutive S_pos
  map_add' x y := by ext i; by_cases hi : i ∈ S_pos <;> simp [hi, neg_add_rev]; ring
  map_smul' c x := by ext i; by_cases hi : i ∈ S_pos <;> simp [hi, mul_neg]
  continuous_toFun := continuous_coordSignFlip S_pos
  continuous_invFun := continuous_coordSignFlip S_pos

private def signFactor {m : ℕ} (S_pos : Set (Fin m)) (i : Fin m) : ℝ :=
  by classical exact if i ∈ S_pos then 1 else -1

private lemma coordSignFlipCLE_single {m : ℕ} (S_pos : Set (Fin m)) (i : Fin m) :
    coordSignFlipCLE S_pos (Pi.single i (1 : ℝ)) = signFactor S_pos i • Pi.single i (1 : ℝ) := by
  ext j
  change coordSignFlip S_pos (Pi.single i (1 : ℝ)) j =
    signFactor S_pos i * (Pi.single (M := fun _ : Fin m ↦ ℝ) i (1 : ℝ) j)
  by_cases hji : j = i
  · subst hji; by_cases hi : j ∈ S_pos <;> simp [signFactor, hi]
  · by_cases hj : j ∈ S_pos <;> simp [hji, hj]

private lemma signFactor_mul_signFactor {m : ℕ} (S_pos : Set (Fin m)) (i j : Fin m) :
    (i ∈ S_pos ↔ j ∈ S_pos) ∧ 0 < signFactor S_pos i * signFactor S_pos j ∨
      (i ∈ S_pos ↔ j ∉ S_pos) ∧ signFactor S_pos i * signFactor S_pos j < 0 := by
  by_cases hi : i ∈ S_pos <;> by_cases hj : j ∈ S_pos
  · left; simp [signFactor, hi, hj]
  · right; simp [signFactor, hi, hj]
  · right; simp [signFactor, hi, hj]
  · left; simp [signFactor, hi, hj]

private lemma contDiffAt_comp_coordSignFlip_iff {m : ℕ} (S_pos : Set (Fin m))
    (s : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ) :
    ContDiffAt ℝ 2 (s ∘ coordSignFlip S_pos) y ↔
      ContDiffAt ℝ 2 s (coordSignFlip S_pos y) := by
  let e := coordSignFlipCLE S_pos
  change ContDiffAt ℝ 2 (s ∘ e) y ↔ ContDiffAt ℝ 2 s (e y)
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp y (e : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)).contDiff.contDiffAt⟩
  have hcomp : s = (s ∘ e) ∘ e := funext fun z ↦ by
    change s z = s (coordSignFlip S_pos (coordSignFlip S_pos z))
    rw [coordSignFlip_involutive S_pos z]
  have hee : e (e y) = y := coordSignFlip_involutive S_pos y
  have h' : ContDiffAt ℝ 2 (s ∘ e) (e (e y)) := hee.symm ▸ h
  rw [hcomp]
  exact h'.comp (e y) (e : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)).contDiff.contDiffAt

private lemma partialDeriv_comp_coordSignFlip {m : ℕ} (S_pos : Set (Fin m))
    (s : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ) (j : Fin m) :
    partialDeriv j (s ∘ coordSignFlip S_pos) y =
      signFactor S_pos j * partialDeriv j s (coordSignFlip S_pos y) := by
  let e := coordSignFlipCLE S_pos
  rw [partialDeriv_apply, partialDeriv_apply]
  change fderiv ℝ (s ∘ e) y (Pi.single j 1) = _
  rw [e.comp_right_fderiv, ContinuousLinearMap.comp_apply]
  change (fderiv ℝ s (e y)) (coordSignFlipCLE S_pos (Pi.single j 1)) = _
  rw [coordSignFlipCLE_single, map_smul, smul_eq_mul]; rfl

private lemma mixedPartial_comp_coordSignFlip {m : ℕ} (S_pos : Set (Fin m))
    (s : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ) (i j : Fin m) :
    mixedPartial i j (s ∘ coordSignFlip S_pos) y =
      signFactor S_pos i * signFactor S_pos j *
        mixedPartial i j s (coordSignFlip S_pos y) := by
  let e := coordSignFlipCLE S_pos
  have hfun : partialDeriv j (s ∘ coordSignFlip S_pos) =
      fun z ↦ signFactor S_pos j * (partialDeriv j s ∘ e) z :=
    funext fun z ↦ partialDeriv_comp_coordSignFlip S_pos s z j
  rw [mixedPartial_apply, hfun, mixedPartial_apply]
  by_cases hd : DifferentiableAt ℝ (partialDeriv j s) (e y)
  · have hcomp : DifferentiableAt ℝ (partialDeriv j s ∘ e) y :=
      e.comp_right_differentiableAt_iff.mpr hd
    rw [fderiv_const_mul hcomp, smul_apply, smul_eq_mul,
      e.comp_right_fderiv, ContinuousLinearMap.comp_apply]
    change signFactor S_pos j * (fderiv ℝ (partialDeriv j s) (e y))
        (coordSignFlipCLE S_pos (Pi.single i 1)) = _
    rw [coordSignFlipCLE_single, map_smul, smul_eq_mul]
    change signFactor S_pos j * (signFactor S_pos i *
      (fderiv ℝ (partialDeriv j s) (coordSignFlip S_pos y)) (Pi.single i 1)) = _
    ring
  · have hmul : ¬ DifferentiableAt ℝ (fun z ↦ signFactor S_pos j * (partialDeriv j s ∘ e) z) y :=
      fun h ↦ hd <| e.comp_right_differentiableAt_iff.mp <| by
        have hne : signFactor S_pos j ≠ 0 := by by_cases hj : j ∈ S_pos <;> simp [signFactor, hj]
        have hdiv := h.const_mul (signFactor S_pos j)⁻¹
        rwa [show (fun z ↦ (signFactor S_pos j)⁻¹ * (signFactor S_pos j * (partialDeriv j s ∘ e) z))
          = partialDeriv j s ∘ e by ext z; field_simp [hne]] at hdiv
    have he0 : fderiv ℝ (partialDeriv j s) (coordSignFlip S_pos y) = 0 :=
      fderiv_zero_of_not_differentiableAt hd
    rw [fderiv_zero_of_not_differentiableAt hmul, he0]; simp

/-- **Remark 4 (weak compatibility as supermodularity after sign-flip)**: `s` is weakly
compatible with respect to `S_pos` on `box a b` if and only if `s ∘ coordSignFlip S_pos` is
supermodular on `box (flippedLower S_pos a b) (flippedUpper S_pos a b)`. -/
theorem isCompatibleWrt_iff_isSupermodularOn_comp {m : ℕ} {a b : Fin m → ℝ}
    {S_pos : Set (Fin m)} {s : (Fin m → ℝ) → ℝ} :
    IsCompatibleWrt a b S_pos s ↔
      IsSupermodularOn (flippedLower S_pos a b) (flippedUpper S_pos a b)
        (s ∘ coordSignFlip S_pos) := by
  rw [isCompatibleWrt_iff, isSupermodularOn_iff, isC2OnBox_iff, isC2OnBox_iff]
  constructor
  · rintro ⟨hc2, hsign⟩
    refine ⟨fun y hy ↦ (contDiffAt_comp_coordSignFlip_iff S_pos s y).mpr
      (hc2 _ (coordSignFlip_mem_box_of_mem_flipped hy)), fun i j hij y hy ↦ ?_⟩
    rw [mixedPartial_comp_coordSignFlip]
    have hx := hsign i j hij (coordSignFlip S_pos y) (coordSignFlip_mem_box_of_mem_flipped hy)
    rcases signFactor_mul_signFactor S_pos i j with ⟨hsame, hpos⟩ | ⟨hopp, hneg⟩
    · exact mul_nonneg hpos.le (hx.1 hsame)
    · exact mul_nonneg_of_nonpos_of_nonpos hneg.le (hx.2 hopp)
  · rintro ⟨hc2, hnonneg⟩
    refine ⟨fun x hx ↦ ?_, fun i j hij x hx ↦ ?_⟩
    · have hfx := (contDiffAt_comp_coordSignFlip_iff S_pos s (coordSignFlip S_pos x)).mp
        (hc2 _ (coordSignFlip_mem_box_iff.mpr hx))
      rwa [coordSignFlip_involutive S_pos x] at hfx
    · have hmp := hnonneg i j hij (coordSignFlip S_pos x) (coordSignFlip_mem_box_iff.mpr hx)
      rw [mixedPartial_comp_coordSignFlip, coordSignFlip_involutive S_pos x] at hmp
      rcases signFactor_mul_signFactor S_pos i j with ⟨hsame, hpos⟩ | ⟨hopp, hneg⟩
      · exact ⟨fun _ ↦ (mul_nonneg_iff_of_pos_left hpos).mp hmp,
          fun hopp ↦ by by_cases hi : i ∈ S_pos <;> simp_all⟩
      · exact ⟨fun hsame ↦ by by_cases hi : i ∈ S_pos <;> simp_all,
          fun _ ↦ le_of_not_gt fun hgt ↦ (mul_neg_of_neg_of_pos hneg hgt).not_ge hmp⟩

/-- **Remark 4 (strict compatibility as strict supermodularity after sign-flip)**: `s` is
strictly compatible with respect to `S_pos` on `box a b` if and only if
`s ∘ coordSignFlip S_pos` is strictly supermodular on
`box (flippedLower S_pos a b) (flippedUpper S_pos a b)`. -/
theorem isStrictlyCompatibleWrt_iff_isStrictlySupermodularOn_comp {m : ℕ} {a b : Fin m → ℝ}
    {S_pos : Set (Fin m)} {s : (Fin m → ℝ) → ℝ} :
    IsStrictlyCompatibleWrt a b S_pos s ↔
      IsStrictlySupermodularOn (flippedLower S_pos a b) (flippedUpper S_pos a b)
        (s ∘ coordSignFlip S_pos) := by
  rw [isStrictlyCompatibleWrt_iff, isStrictlySupermodularOn_iff, isC2OnBox_iff, isC2OnBox_iff]
  constructor
  · rintro ⟨hc2, hsign⟩
    refine ⟨fun y hy ↦ (contDiffAt_comp_coordSignFlip_iff S_pos s y).mpr
      (hc2 _ (coordSignFlip_mem_box_of_mem_flipped hy)), fun i j hij y hy ↦ ?_⟩
    rw [mixedPartial_comp_coordSignFlip]
    have hx := hsign i j hij (coordSignFlip S_pos y) (coordSignFlip_mem_box_of_mem_flipped hy)
    rcases signFactor_mul_signFactor S_pos i j with ⟨hsame, hpos⟩ | ⟨hopp, hneg⟩
    · exact mul_pos hpos (hx.1 hsame)
    · exact mul_pos_of_neg_of_neg hneg (hx.2 hopp)
  · rintro ⟨hc2, hpos⟩
    refine ⟨fun x hx ↦ ?_, fun i j hij x hx ↦ ?_⟩
    · have hfx := (contDiffAt_comp_coordSignFlip_iff S_pos s (coordSignFlip S_pos x)).mp
        (hc2 _ (coordSignFlip_mem_box_iff.mpr hx))
      rwa [coordSignFlip_involutive S_pos x] at hfx
    · have hmp := hpos i j hij (coordSignFlip S_pos x) (coordSignFlip_mem_box_iff.mpr hx)
      rw [mixedPartial_comp_coordSignFlip, coordSignFlip_involutive S_pos x] at hmp
      rcases signFactor_mul_signFactor S_pos i j with ⟨hsame, hsf⟩ | ⟨hopp, hsf⟩
      · exact ⟨fun _ ↦ (mul_pos_iff_of_pos_left hsf).mp hmp,
          fun hopp ↦ by by_cases hi : i ∈ S_pos <;> simp_all⟩
      · exact ⟨fun hsame ↦ by by_cases hi : i ∈ S_pos <;> simp_all,
          fun _ ↦ lt_of_not_ge fun hle ↦ (mul_nonpos_of_nonpos_of_nonneg hsf.le hle).not_gt hmp⟩

/-- For any probability measure `ν` on `ℝ`, the quantile of the reflected measure `ν.map Neg.neg`
agrees with `- ν.quantile (1 - t)` almost everywhere on `(0, 1)`. -/
theorem quantile_map_neg_ae (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (fun t ↦ (ν.map Neg.neg).quantile t) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t ↦ - ν.quantile (1 - t) := by
  have hmono : MonotoneOn (fun t ↦ - ν.quantile (1 - t)) (Set.Ioo (0 : ℝ) 1) := fun s hs t ht hst ↦
    neg_le_neg (ν.monotoneOn_quantile ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩
      ⟨sub_pos.mpr hs.2, sub_lt_self 1 hs.1⟩ (sub_le_sub_left hst 1))
  have hcount :
      {t ∈ Set.Ioo (0 : ℝ) 1 | ¬ ContinuousAt (fun u ↦ - ν.quantile (1 - u)) t}.Countable := by
    refine hmono.countable_not_continuousWithinAt.mono ?_
    rintro t ⟨ht, hnc⟩
    exact ⟨ht, fun hcw ↦ hnc (hcw.continuousAt (Ioo_mem_nhds ht.1 ht.2))⟩
  refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
  filter_upwards [hcount.ae_notMem volume] with t hnt ht
  have hcont : ContinuousAt (fun u ↦ - ν.quantile (1 - u)) t :=
    Classical.not_not.mp fun hnc ↦ hnt ⟨ht, hnc⟩
  have hcont_q : ContinuousAt ν.quantile (1 - t) := by
    have hlin : ContinuousAt (fun u : ℝ ↦ 1 - u) (1 - t) := continuousAt_const.sub continuousAt_id
    have hcomp : ContinuousAt (fun u ↦ - (- ν.quantile (1 - (1 - u)))) (1 - t) :=
      (hcont.comp_of_eq hlin (by ring)).neg
    exact hcomp.congr (Eventually.of_forall fun u ↦ by simp)
  have ht1 : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩
  have hle_right : (ν.map Neg.neg).quantile t ≤ - ν.quantile (1 - t) := by
    rw [Measure.quantile_le_iff (ν.map Neg.neg) ht.1 ht.2, cdf_eq_real,
      map_measureReal_apply measurable_neg measurableSet_Iic,
      show (Neg.neg ⁻¹' Set.Iic (- ν.quantile (1 - t)) : Set ℝ) = Set.Ici (ν.quantile (1 - t))
        by ext; simp,
      ← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
    linarith [ν.measureReal_Iio_quantile_le ht1.1]
  refine le_antisymm hle_right (le_of_forall_lt fun x hx ↦ ?_)
  obtain ⟨u, hqu, hux⟩ := exists_between (lt_neg.mp hx)
  have hupper : ν.upperQuantile (1 - t) = ν.quantile (1 - t) :=
    ν.upperQuantile_eq_quantile_of_continuousWithinAt hcont_q.continuousWithinAt
  have hmass_u : 1 - t < ν.real (Set.Iio u) :=
    (ν.upperQuantile_lt_iff ht1.1 ht1.2).mp (hupper.symm ▸ hqu)
  refine (Measure.lt_quantile_iff (ν.map Neg.neg) ht.1 ht.2).mpr ?_
  rw [cdf_eq_real, map_measureReal_apply measurable_neg measurableSet_Iic,
    show (Neg.neg ⁻¹' Set.Iic x : Set ℝ) = Set.Ici (- x) by ext; simp]
  have hsub : Set.Ici (- x) ⊆ (Set.Iio u)ᶜ := fun y hy ↦ by
    simp only [Set.mem_Ici, Set.mem_compl_iff, Set.mem_Iio, not_lt] at hy ⊢; linarith
  calc ν.real (Set.Ici (- x)) ≤ ν.real (Set.Iio u)ᶜ := measureReal_mono hsub
    _ = 1 - ν.real (Set.Iio u) := probReal_compl_eq_one_sub measurableSet_Iio
    _ < t := by linarith

/-- **Remark 4 (measure-preserving reduction of `s`-comonotone couplings)**: pushing
`sComonotoneCoupling S_pos μ` forward under `coordSignFlip S_pos` produces the classical
comonotone coupling `sComonotoneCoupling Set.univ` of the coordinatewise signed marginals. -/
theorem map_coordSignFlip_sComonotoneCoupling {m : ℕ} (S_pos : Set (Fin m))
    (μ : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    (sComonotoneCoupling S_pos μ).map (coordSignFlip S_pos) =
      sComonotoneCoupling Set.univ
        (fun i ↦ by classical exact if i ∈ S_pos then μ i else (μ i).map Neg.neg) := by
  classical
  have hG : Measurable (fun t i ↦ comonotoneCoord S_pos μ i t) :=
    Measurable.of_eval fun i ↦ measurable_comonotoneCoord S_pos μ i
  rw [sComonotoneCoupling_def, sComonotoneCoupling_univ,
    Measure.map_map (measurable_coordSignFlip S_pos) hG]
  refine Measure.map_congr ?_
  have hae : ∀ i : Fin m, ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      coordSignFlip S_pos (fun j ↦ comonotoneCoord S_pos μ j t) i =
        (if i ∈ S_pos then μ i else (μ i).map Neg.neg).quantile t := fun i ↦ by
    by_cases hi : i ∈ S_pos
    · filter_upwards with t
      rw [coordSignFlip_of_mem hi, comonotoneCoord_of_mem hi]; split_ifs; rfl
    · filter_upwards [quantile_map_neg_ae (μ i)] with t ht
      rw [coordSignFlip_of_notMem hi, comonotoneCoord_of_notMem hi]; split_ifs
      have ht' : ((μ i).map Neg.neg).quantile t = - (μ i).quantile (1 - t) := ht
      rw [ht']
  filter_upwards [ae_all_iff.mpr hae] with t ht
  exact funext ht

/-! ### 2. 3-cycle compatibility vs partition compatibility (Definition 2 & Discrepancy #1) -/

private lemma signFactor_sq {m : ℕ} (S_pos : Set (Fin m)) (i : Fin m) :
    signFactor S_pos i * signFactor S_pos i = 1 := by
  by_cases hi : i ∈ S_pos <;> simp [signFactor, hi]

private lemma mixedPartial_triple_comp_coordSignFlip {m : ℕ} (S_pos : Set (Fin m))
    (s : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) (i j k : Fin m) :
    mixedPartial i j s x * mixedPartial k j s x * mixedPartial k i s x =
      mixedPartial i j (s ∘ coordSignFlip S_pos) (coordSignFlip S_pos x) *
        mixedPartial k j (s ∘ coordSignFlip S_pos) (coordSignFlip S_pos x) *
        mixedPartial k i (s ∘ coordSignFlip S_pos) (coordSignFlip S_pos x) := by
  simp only [mixedPartial_comp_coordSignFlip, coordSignFlip_involutive S_pos x]
  calc mixedPartial i j s x * mixedPartial k j s x * mixedPartial k i s x
      = (signFactor S_pos i * signFactor S_pos i) * (signFactor S_pos j * signFactor S_pos j) *
          (signFactor S_pos k * signFactor S_pos k) *
          (mixedPartial i j s x * mixedPartial k j s x * mixedPartial k i s x) := by
        rw [signFactor_sq, signFactor_sq, signFactor_sq]; ring
    _ = _ := by ring

/-- Every strictly `S_pos`-compatible function satisfies the 3-cycle strict compatibility
condition `IsTriangleStrictlyCompatibleOn`. -/
theorem IsStrictlyCompatibleWrt.isTriangleStrictlyCompatibleOn {m : ℕ} {a b : Fin m → ℝ}
    {S_pos : Set (Fin m)} {s : (Fin m → ℝ) → ℝ} (hs : IsStrictlyCompatibleWrt a b S_pos s) :
    IsTriangleStrictlyCompatibleOn a b s := by
  have hsup := (isStrictlyCompatibleWrt_iff_isStrictlySupermodularOn_comp.mp hs)
  rw [isStrictlySupermodularOn_iff] at hsup
  rw [isTriangleStrictlyCompatibleOn_iff]
  intro i j k hij hkj hki x hx
  have hy := coordSignFlip_mem_box_iff (S_pos := S_pos).mpr hx
  rw [mixedPartial_triple_comp_coordSignFlip S_pos]
  exact mul_pos (mul_pos (hsup.2 i j hij _ hy) (hsup.2 k j hkj _ hy)) (hsup.2 k i hki _ hy)

/-- Every weakly `S_pos`-compatible function satisfies the 3-cycle weak compatibility condition
`IsTriangleWeaklyCompatibleOn`. -/
theorem IsCompatibleWrt.isTriangleWeaklyCompatibleOn {m : ℕ} {a b : Fin m → ℝ}
    {S_pos : Set (Fin m)} {s : (Fin m → ℝ) → ℝ} (hs : IsCompatibleWrt a b S_pos s) :
    IsTriangleWeaklyCompatibleOn a b s := by
  have hsup := (isCompatibleWrt_iff_isSupermodularOn_comp.mp hs)
  rw [isSupermodularOn_iff] at hsup
  rw [isCompatibleWrt_iff] at hs
  rw [isTriangleWeaklyCompatibleOn_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j k hij hkj hki x hx ↦ ?_⟩
  · by_cases hsgn : (i ∈ S_pos ↔ j ∈ S_pos)
    · exact Or.inl fun x hx ↦ (hs.2 i j hij x hx).1 hsgn
    · refine Or.inr fun x hx ↦ (hs.2 i j hij x hx).2 ?_
      by_cases hi : i ∈ S_pos <;> by_cases hj : j ∈ S_pos <;> simp_all
  · have hy := coordSignFlip_mem_box_iff (S_pos := S_pos).mpr hx
    rw [mixedPartial_triple_comp_coordSignFlip S_pos]
    exact mul_nonneg (mul_nonneg (hsup.2 i j hij _ hy) (hsup.2 k j hkj _ hy)) (hsup.2 k i hki _ hy)

private lemma convex_box {m : ℕ} (a b : Fin m → ℝ) : Convex ℝ (box a b) := by
  rw [box_def]
  exact convex_pi fun i _ ↦ convex_Icc (a i) (b i)

private lemma isConnected_box {m : ℕ} {a b : Fin m → ℝ} (hab : ∀ i, a i ≤ b i) :
    IsConnected (box a b) :=
  ⟨⟨a, mem_box_iff.mpr fun i ↦ ⟨le_rfl, hab i⟩⟩, (convex_box a b).isPreconnected⟩

private lemma mixedPartial_eq_fderiv_snd {m : ℕ} (i j : Fin m) {s : (Fin m → ℝ) → ℝ}
    {x : Fin m → ℝ} (hs : ContDiffAt ℝ 2 s x) :
    mixedPartial i j s x = fderiv ℝ (fderiv ℝ s) x (Pi.single i 1) (Pi.single j 1) := by
  let ev : ((Fin m → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)
  have hdf : DifferentiableAt ℝ (fderiv ℝ s) x :=
    (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (ev ∘ fderiv ℝ s) (ev.comp (fderiv ℝ (fderiv ℝ s) x)) x :=
    ev.hasFDerivAt.comp x hdf.hasFDerivAt
  rw [mixedPartial_apply, partialDeriv_def]
  change fderiv ℝ (ev ∘ fderiv ℝ s) x (Pi.single i 1) = _
  rw [hcomp.fderiv]
  rfl

private lemma continuousOn_mixedPartial {m : ℕ} {a b : Fin m → ℝ} {s : (Fin m → ℝ) → ℝ}
    (hc2 : IsC2OnBox a b s) (i j : Fin m) :
    ContinuousOn (mixedPartial i j s) (box a b) := by
  rw [isC2OnBox_iff] at hc2
  intro x hx
  have hsx := hc2 x hx
  have hfderiv : ContinuousAt (fderiv ℝ (fderiv ℝ s)) x :=
    ((hsx.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  let ev1 : ((Fin m → ℝ) →L[ℝ] ((Fin m → ℝ) →L[ℝ] ℝ)) →L[ℝ] ((Fin m → ℝ) →L[ℝ] ℝ) :=
    ContinuousLinearMap.apply ℝ ((Fin m → ℝ) →L[ℝ] ℝ) (Pi.single i 1)
  let ev2 : ((Fin m → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)
  have hev : ContinuousAt (fun y ↦ fderiv ℝ (fderiv ℝ s) y (Pi.single i 1) (Pi.single j 1)) x :=
    (ev2.comp ev1).continuous.continuousAt.comp hfderiv
  refine hev.continuousWithinAt.congr_of_eventuallyEq ?_ (mixedPartial_eq_fderiv_snd i j hsx)
  filter_upwards [nhdsWithin_le_nhds (hsx.eventually (by decide))] with y hy
  exact mixedPartial_eq_fderiv_snd i j hy

private lemma exists_third_index {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) (_hij : i ≠ j) :
    ∃ k : Fin m, k ≠ i ∧ k ≠ j := by
  classical
  have hlt : ({i, j} : Finset (Fin m)).card < Fintype.card (Fin m) := by
    have := Finset.card_le_two (a := i) (b := j)
    rw [Fintype.card_fin]; omega
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact ⟨k, hk.1, hk.2⟩

private lemma mixedPartial_const_sign_of_ne_zero {m : ℕ} {a b : Fin m → ℝ} {s : (Fin m → ℝ) → ℝ}
    (hab : ∀ i, a i ≤ b i) (hc2 : IsC2OnBox a b s) {i j : Fin m}
    (hne : ∀ x ∈ box a b, mixedPartial i j s x ≠ 0) :
    (∀ x ∈ box a b, 0 < mixedPartial i j s x) ∨
      (∀ x ∈ box a b, mixedPartial i j s x < 0) := by
  have hconn := isConnected_box hab
  have hcont := continuousOn_mixedPartial hc2 i j
  have hne_pt : a ∈ box a b := mem_box_iff.mpr fun k ↦ ⟨le_rfl, hab k⟩
  rcases lt_or_gt_of_ne (hne a hne_pt) with hneg | hpos
  · refine Or.inr fun x hx ↦ lt_of_not_ge fun hge ↦ ?_
    rcases eq_or_lt_of_le hge with h0 | hpos_x
    · exact hne x hx h0.symm
    · obtain ⟨y, hy, hy0⟩ := hconn.isPreconnected.intermediate_value₂ hne_pt hx
        hcont continuousOn_const hneg.le hpos_x.le
      exact hne y hy hy0
  · refine Or.inl fun x hx ↦ lt_of_not_ge fun hle ↦ ?_
    rcases eq_or_lt_of_le hle with h0 | hneg_x
    · exact hne x hx h0
    · obtain ⟨y, hy, hy0⟩ := hconn.isPreconnected.intermediate_value₂ hx hne_pt
        hcont continuousOn_const hneg_x.le hpos.le
      exact hne y hy hy0

/-- **3-cycle vs partition equivalence for strict compatibility (`3 ≤ m`)**: when `3 ≤ m` and
`box a b` is nonempty (`∀ i, a i ≤ b i`), strict compatibility via a partition `S_pos` is
equivalent to `s` being $C^2$ on `box a b` and satisfying the literal 3-cycle condition
`IsTriangleStrictlyCompatibleOn a b s`. -/
theorem isStrictlyCompatibleOn_iff_isTriangleStrictlyCompatibleOn {m : ℕ} (hm : 3 ≤ m)
    {a b : Fin m → ℝ} (hab : ∀ i, a i ≤ b i) {s : (Fin m → ℝ) → ℝ} :
    IsStrictlyCompatibleOn a b s ↔ IsC2OnBox a b s ∧ IsTriangleStrictlyCompatibleOn a b s := by
  rw [isStrictlyCompatibleOn_iff]
  constructor
  · rintro ⟨S_pos, hcompat⟩
    exact ⟨(isStrictlyCompatibleWrt_iff.mp hcompat).1, hcompat.isTriangleStrictlyCompatibleOn⟩
  · rintro ⟨hc2, htri⟩
    rw [isTriangleStrictlyCompatibleOn_iff] at htri
    let i₀ : Fin m := ⟨0, by omega⟩
    let S_pos : Set (Fin m) :=
      {i | i = i₀ ∨ (i ≠ i₀ ∧ ∀ x ∈ box a b, 0 < mixedPartial i₀ i s x)}
    have hsign_const : ∀ i j : Fin m, i ≠ j →
        (∀ x ∈ box a b, 0 < mixedPartial i j s x) ∨ (∀ x ∈ box a b, mixedPartial i j s x < 0) :=
      fun i j hij ↦ mixedPartial_const_sign_of_ne_zero hab hc2 fun x hx h0 ↦ by
        obtain ⟨k, hki, hkj⟩ := exists_third_index hm i j hij
        have hpos := htri i j k hij hkj hki x hx
        rw [h0, zero_mul, zero_mul] at hpos; exact lt_irrefl 0 hpos
    refine ⟨S_pos, ?_⟩
    rw [isStrictlyCompatibleWrt_iff]
    refine ⟨hc2, fun u v huv x hx ↦ ?_⟩
    have ha_mem : a ∈ box a b := mem_box_iff.mpr fun k ↦ ⟨le_rfl, hab k⟩
    have hchar : ∀ k : Fin m, k ≠ i₀ →
        (k ∈ S_pos ↔ ∀ y ∈ box a b, 0 < mixedPartial i₀ k s y) := fun k hk ↦ by simp [S_pos, hk]
    have hchar' : ∀ k : Fin m, k ≠ i₀ →
        (k ∉ S_pos ↔ ∀ y ∈ box a b, mixedPartial i₀ k s y < 0) := fun k hk ↦ by
      rw [hchar k hk]
      rcases hsign_const i₀ k hk.symm with hp | hn
      · exact ⟨fun hnp ↦ absurd hp hnp, fun hn' ↦ absurd (hp a ha_mem) (hn' a ha_mem).not_gt⟩
      · exact ⟨fun _ ↦ hn, fun _ hp ↦ (hn a ha_mem).not_gt (hp a ha_mem)⟩
    rw [isC2OnBox_iff] at hc2
    by_cases hu0 : u = i₀
    · subst hu0
      exact ⟨fun hsame ↦ (hchar v huv.symm).mp (hsame.mp (Or.inl rfl)) x hx,
        fun hopp ↦ (hchar' v huv.symm).mp (hopp.mp (Or.inl rfl)) x hx⟩
    · by_cases hv0 : v = i₀
      · subst hv0
        rw [mixedPartial_comm u i₀ (hc2 x hx)]
        exact ⟨fun hsame ↦ (hchar u hu0).mp (hsame.mpr (Or.inl rfl)) x hx,
          fun hopp ↦ (hchar' u hu0).mp (fun hu ↦ (hopp.mp hu) (Or.inl rfl)) x hx⟩
      · have htri_uv' :
            0 < mixedPartial u v s x * (mixedPartial i₀ v s x * mixedPartial i₀ u s x) := by
          simpa [mul_assoc, mixedPartial_comm u i₀ (hc2 x hx),
            mixedPartial_comm v i₀ (hc2 x hx)] using
              htri u v i₀ huv (Ne.symm hv0) (Ne.symm hu0) x hx
        have hneg_helper : ∀ {p q : ℝ}, 0 < p * q → q < 0 → p < 0 := fun hpq hq ↦
          lt_of_not_ge fun hp ↦ (mul_nonpos_of_nonneg_of_nonpos hp hq.le).not_gt hpq
        refine ⟨fun hsame ↦ ?_, fun hopp ↦ ?_⟩
        · by_cases hu : u ∈ S_pos
          · exact (mul_pos_iff_of_pos_right (mul_pos ((hchar v hv0).mp (hsame.mp hu) x hx)
              ((hchar u hu0).mp hu x hx))).mp htri_uv'
          · exact (mul_pos_iff_of_pos_right (mul_pos_of_neg_of_neg
              ((hchar' v hv0).mp (by rwa [← hsame]) x hx)
              ((hchar' u hu0).mp hu x hx))).mp htri_uv'
        · by_cases hu : u ∈ S_pos
          · exact hneg_helper htri_uv' (mul_neg_of_neg_of_pos
              ((hchar' v hv0).mp (hopp.mp hu) x hx) ((hchar u hu0).mp hu x hx))
          · have hv : v ∈ S_pos := by by_contra hnv; exact hu (hopp.mpr hnv)
            exact hneg_helper htri_uv' (mul_neg_of_pos_of_neg
              ((hchar v hv0).mp hv x hx) ((hchar' u hu0).mp hu x hx))

/-- **Discrepancy #1 Counterexample A (`m = 2`, strict 3-cycle vacuity)**: for two marginals,
`s = 0` on `[0, 1]^2` is $C^2$ and vacuously satisfies `IsTriangleStrictlyCompatibleOn`, yet has
multiple distinct `s`-comonotone optimal plans (`S_pos = Set.univ` vs `S_pos = {0}`) for the
uniform marginals on `(0, 1)`. -/
theorem twoMarginal_zero_isTriangleStrictlyCompatibleOn :
    IsC2OnBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) ∧
      IsTriangleStrictlyCompatibleOn (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ))
        (fun _ ↦ (0 : ℝ)) := by
  rw [isC2OnBox_iff, isTriangleStrictlyCompatibleOn_iff]
  exact ⟨fun _ _ ↦ contDiffAt_const, fun _ _ _ hij hkj hki _ _ ↦ by omega⟩

/-- For uniform marginals on `(0, 1)` and `s = 0`, both `sComonotoneCoupling Set.univ μ` and
`sComonotoneCoupling {0} μ` are optimal plans, and they are distinct. -/
theorem twoMarginal_zero_nonunique_sComonotoneCoupling :
    let μ : Fin 2 → Measure ℝ := fun _ ↦ volume.restrict (Set.Ioo (0 : ℝ) 1)
    let s : (Fin 2 → ℝ) → ℝ := fun _ ↦ 0
    IsOptimalMultiPlan μ s (sComonotoneCoupling Set.univ μ) ∧
      IsOptimalMultiPlan μ s (sComonotoneCoupling {0} μ) ∧
      sComonotoneCoupling Set.univ μ ≠ sComonotoneCoupling {0} μ := by
  let μ : Fin 2 → Measure ℝ := fun _ ↦ volume.restrict (Set.Ioo (0 : ℝ) 1)
  let s : (Fin 2 → ℝ) → ℝ := fun _ ↦ 0
  have hprob : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ ⟨by simp [μ]⟩
  have hopt (S : Set (Fin 2)) : IsOptimalMultiPlan μ s (sComonotoneCoupling S μ) :=
    isOptimalMultiPlan_iff.mpr
      ⟨@isMultiCoupling_sComonotoneCoupling 2 S μ hprob, integrable_zero _ _ _,
        fun _ _ _ ↦ by simp [s]⟩
  refine ⟨hopt Set.univ, hopt {0}, fun heq ↦ ?_⟩
  let A : Set (Fin 2 → ℝ) := {x | x 0 < 1 / 2 ∧ x 1 < 1 / 2}
  have hA : MeasurableSet A :=
    (measurableSet_lt (measurable_pi_apply 0) measurable_const).inter
      (measurableSet_lt (measurable_pi_apply 1) measurable_const)
  have hIoo_prob : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (volume.restrict (Set.Ioo (0 : ℝ) 1)).quantile t = t := by
    intro t ht
    have hcdf : ∀ x : ℝ, t ≤ cdf (volume.restrict (Set.Ioo (0 : ℝ) 1)) x ↔ t ≤ x := fun x ↦ by
      rw [cdf_eq_real, Measure.real, Measure.restrict_apply' measurableSet_Ioo]
      rcases le_or_gt x 0 with hx0 | hx0
      · have he : Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = ∅ :=
          Set.eq_empty_of_forall_notMem fun y ⟨hyx, hy0, _⟩ ↦ by linarith [Set.mem_Iic.mp hyx]
        rw [he, measure_empty, ENNReal.toReal_zero]
        exact ⟨fun h ↦ absurd (ht.1.trans_le h) (lt_irrefl 0),
          fun h ↦ absurd (ht.1.trans_le h) (not_lt.mpr hx0)⟩
      · rcases lt_or_ge x 1 with hx1 | hx1
        · have he : Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc 0 x :=
            Set.ext fun y ↦ ⟨fun ⟨hyx, hy0, _⟩ ↦ ⟨hy0, hyx⟩,
              fun ⟨hy0, hyx⟩ ↦ ⟨hyx, hy0, hyx.trans_lt hx1⟩⟩
          rw [he, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hx0.le]
        · have he : Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 :=
            Set.inter_eq_right.mpr fun y ⟨_, hy1⟩ ↦ hy1.le.trans hx1
          rw [he, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one]
          exact ⟨fun _ ↦ ht.2.le.trans hx1, fun _ ↦ ht.2.le⟩
    refine le_antisymm ((Measure.quantile_le_iff _ ht.1 ht.2).mpr ((hcdf t).mpr le_rfl))
      (le_of_not_gt fun hlt ↦ hlt.not_ge ((hcdf _).mp
        ((Measure.quantile_le_iff _ ht.1 ht.2).mp le_rfl)))
  have h1 : sComonotoneCoupling Set.univ μ A = ENNReal.ofReal (1 / 2) := by
    rw [sComonotoneCoupling_apply _ _ hA,
      Measure.restrict_apply (Measurable.of_eval (fun i ↦ measurable_comonotoneCoord _ _ i) hA)]
    have hpre :
        (fun t i ↦ comonotoneCoord Set.univ μ i t) ⁻¹' A ∩ Set.Ioo 0 1 = Set.Ioo 0 (1 / 2) := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo, A, Set.mem_ofPred_eq]
      refine ⟨fun ⟨⟨h0, _⟩, ht⟩ ↦ ⟨ht.1, by rwa [comonotoneCoord_of_mem (Set.mem_univ 0),
        hq t ht] at h0⟩, fun ⟨ht0, ht12⟩ ↦ ?_⟩
      have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht0, by linarith⟩
      rw [comonotoneCoord_of_mem (Set.mem_univ 0), comonotoneCoord_of_mem (Set.mem_univ 1), hq t ht]
      exact ⟨⟨ht12, ht12⟩, ht⟩
    rw [hpre, Real.volume_Ioo, sub_zero]
  have h2 : sComonotoneCoupling {0} μ A = 0 := by
    rw [sComonotoneCoupling_apply _ _ hA,
      Measure.restrict_apply (Measurable.of_eval (fun i ↦ measurable_comonotoneCoord _ _ i) hA)]
    have hpre : (fun t i ↦ comonotoneCoord {0} μ i t) ⁻¹' A ∩ Set.Ioo 0 1 = ∅ := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo, A, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨h0, h1⟩ ht0 ht1
      rw [comonotoneCoord_of_mem (Set.mem_singleton 0), hq t ⟨ht0, ht1⟩] at h0
      rw [comonotoneCoord_of_notMem (by simp : (1 : Fin 2) ∉ ({0} : Set (Fin 2))),
        hq (1 - t) ⟨sub_pos.mpr ht1, sub_lt_self 1 ht0⟩] at h1
      linarith
    rw [hpre, measure_empty]
  exact (by simp : (ENNReal.ofReal (1 / 2) : ℝ≥0∞) ≠ 0)
    (h1.symm.trans (congrArg (fun m ↦ m A) heq) |>.trans h2)

/-- The 4-variable unbalanced-cycle surplus `x 0 * x 1 + x 1 * x 2 + x 2 * x 3 - x 0 * x 3` for
Discrepancy #1 Counterexample B. -/
def fourCycleSurplus (x : Fin 4 → ℝ) : ℝ :=
  x 0 * x 1 + x 1 * x 2 + x 2 * x 3 - x 0 * x 3

/-- Definitional equality for `fourCycleSurplus`. -/
theorem fourCycleSurplus_def (x : Fin 4 → ℝ) :
    fourCycleSurplus x = x 0 * x 1 + x 1 * x 2 + x 2 * x 3 - x 0 * x 3 := by
  rfl

/-- Pointwise evaluation of `fourCycleSurplus`. -/
@[simp, grind =]
theorem fourCycleSurplus_apply (x : Fin 4 → ℝ) :
    fourCycleSurplus x = x 0 * x 1 + x 1 * x 2 + x 2 * x 3 - x 0 * x 3 := by
  rfl

private lemma contDiff_fourCycleSurplus : ContDiff ℝ 2 fourCycleSurplus := by
  change ContDiff ℝ 2 fun x : Fin 4 → ℝ ↦ x 0 * x 1 + x 1 * x 2 + x 2 * x 3 - x 0 * x 3
  fun_prop

private lemma hasFDerivAt_proj4 (k : Fin 4) (x : Fin 4 → ℝ) :
    HasFDerivAt (fun y : Fin 4 → ℝ ↦ y k)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) k) x :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) k).hasFDerivAt

private lemma partialDeriv_fourCycleSurplus (j : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv j fourCycleSurplus x =
      match j with
      | 0 => x 1 - x 3
      | 1 => x 0 + x 2
      | 2 => x 1 + x 3
      | 3 => x 2 - x 0 := by
  let p := fun k : Fin 4 ↦ ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) k
  have hf_eq : fourCycleSurplus =
      ((fun y : Fin 4 → ℝ ↦ y 0) * (fun y ↦ y 1) +
        (fun y ↦ y 1) * (fun y ↦ y 2) + (fun y ↦ y 2) * (fun y ↦ y 3) -
        (fun y ↦ y 0) * (fun y ↦ y 3)) := rfl
  have hf : HasFDerivAt fourCycleSurplus
      ((x 1 - x 3) • p 0 + (x 0 + x 2) • p 1 + (x 1 + x 3) • p 2 + (x 2 - x 0) • p 3) x := by
    rw [hf_eq]
    convert (((hasFDerivAt_proj4 0 x).mul (hasFDerivAt_proj4 1 x)).add
      ((hasFDerivAt_proj4 1 x).mul (hasFDerivAt_proj4 2 x)) |>.add
      ((hasFDerivAt_proj4 2 x).mul (hasFDerivAt_proj4 3 x))).sub
      ((hasFDerivAt_proj4 0 x).mul (hasFDerivAt_proj4 3 x)) using 1
    ext v; simp only [p, sub_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]; ring
  rw [partialDeriv_apply, hf.fderiv]
  fin_cases j <;> simp [p]

private lemma mixedPartial_fourCycleSurplus (i j : Fin 4) (x : Fin 4 → ℝ) :
    mixedPartial i j fourCycleSurplus x =
      match i, j with
      | 0, 1 => 1 | 1, 0 => 1 | 1, 2 => 1 | 2, 1 => 1 | 2, 3 => 1 | 3, 2 => 1
      | 0, 3 => -1 | 3, 0 => -1 | _, _ => 0 := by
  have hfun (k : Fin 4) : partialDeriv k fourCycleSurplus =
      fun y : Fin 4 → ℝ ↦ match k with
        | 0 => y 1 - y 3 | 1 => y 0 + y 2 | 2 => y 1 + y 3 | 3 => y 2 - y 0 :=
    funext (partialDeriv_fourCycleSurplus k)
  let p := fun k : Fin 4 ↦ ContinuousLinearMap.proj (R := ℝ) (ι := Fin 4) (φ := fun _ ↦ ℝ) k
  have hd0 : fderiv ℝ (fun y : Fin 4 → ℝ ↦ y 1 - y 3) x = p 1 - p 3 :=
    ((hasFDerivAt_proj4 1 x).sub (hasFDerivAt_proj4 3 x)).fderiv
  have hd1 : fderiv ℝ (fun y : Fin 4 → ℝ ↦ y 0 + y 2) x = p 0 + p 2 :=
    ((hasFDerivAt_proj4 0 x).add (hasFDerivAt_proj4 2 x)).fderiv
  have hd2 : fderiv ℝ (fun y : Fin 4 → ℝ ↦ y 1 + y 3) x = p 1 + p 3 :=
    ((hasFDerivAt_proj4 1 x).add (hasFDerivAt_proj4 3 x)).fderiv
  have hd3 : fderiv ℝ (fun y : Fin 4 → ℝ ↦ y 2 - y 0) x = p 2 - p 0 :=
    ((hasFDerivAt_proj4 2 x).sub (hasFDerivAt_proj4 0 x)).fderiv
  rw [mixedPartial_apply, hfun j]
  fin_cases j
  · dsimp only; rw [hd0]; fin_cases i <;> simp [p]
  · dsimp only; rw [hd1]; fin_cases i <;> simp [p]
  · dsimp only; rw [hd2]; fin_cases i <;> simp [p]
  · dsimp only; rw [hd3]; fin_cases i <;> simp [p]

/-- **Discrepancy #1 Counterexample B (i)**: `fourCycleSurplus` is $C^2$ and satisfies the
3-cycle weak compatibility condition `IsTriangleWeaklyCompatibleOn` on `[-1, 1]^4`. -/
theorem isTriangleWeaklyCompatibleOn_fourCycleSurplus :
    IsC2OnBox (fun _ : Fin 4 ↦ (-1 : ℝ)) (fun _ : Fin 4 ↦ (1 : ℝ)) fourCycleSurplus ∧
      IsTriangleWeaklyCompatibleOn (fun _ : Fin 4 ↦ (-1 : ℝ)) (fun _ : Fin 4 ↦ (1 : ℝ))
        fourCycleSurplus := by
  rw [isC2OnBox_iff, isTriangleWeaklyCompatibleOn_iff]
  refine ⟨fun _ _ ↦ contDiff_fourCycleSurplus.contDiffAt, ⟨fun i j hij ↦ ?_, ?_⟩⟩
  · fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (left; intro x _; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
           mixedPartial_fourCycleSurplus]; linarith)
      | (right; intro x _; simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.isValue,
           mixedPartial_fourCycleSurplus]; linarith)
  · intro i j k hij hkj hki x _
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals
      try exact absurd rfl hij
      try exact absurd rfl hkj
      try exact absurd rfl hki
    all_goals simp only [mixedPartial_fourCycleSurplus]; norm_num

/-- **Discrepancy #1 Counterexample B (ii)**: `fourCycleSurplus` does NOT satisfy
`IsWeaklyCompatibleOn` on `[-1, 1]^4` (no index subset `S_pos : Set (Fin 4)` induces a valid
sign partition). -/
theorem not_isWeaklyCompatibleOn_fourCycleSurplus :
    ¬ IsWeaklyCompatibleOn (fun _ : Fin 4 ↦ (-1 : ℝ)) (fun _ : Fin 4 ↦ (1 : ℝ))
        fourCycleSurplus := by
  rw [isWeaklyCompatibleOn_iff]
  rintro ⟨S_pos, hcompat⟩
  rw [isCompatibleWrt_iff] at hcompat
  have hmem : (fun _ : Fin 4 ↦ (0 : ℝ)) ∈ box (fun _ : Fin 4 ↦ (-1 : ℝ)) (fun _ ↦ 1) :=
    mem_box_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩
  have h01 := hcompat.2 0 1 (by decide) _ hmem
  have h12 := hcompat.2 1 2 (by decide) _ hmem
  have h23 := hcompat.2 2 3 (by decide) _ hmem
  have h03 := hcompat.2 0 3 (by decide) _ hmem
  simp only [mixedPartial_fourCycleSurplus] at h01 h12 h23 h03
  by_cases h0 : (0 : Fin 4) ∈ S_pos <;> by_cases h1 : (1 : Fin 4) ∈ S_pos <;>
    by_cases h2 : (2 : Fin 4) ∈ S_pos <;> by_cases h3 : (3 : Fin 4) ∈ S_pos <;>
    simp [h0, h1, h2, h3] at h01 h12 h23 h03 <;> linarith

/-- The explicit 4-point optimal transport plan for `fourCycleSurplus` and
`fourCycleWitnessMeasure`. -/
def fourCyclePiStar : Measure (Fin 4 → ℝ) :=
  ((1 / 4 : ℝ≥0∞)) •
    (Measure.dirac ![1, 1, 0, -1] + Measure.dirac ![-1, -1, 0, 1] +
      Measure.dirac ![0, 1, 1, 1] + Measure.dirac ![0, -1, -1, -1])

/-- Explicit 4-point marginal family on `[-1, 1]^4` witnessing that no `s`-comonotone coupling is
optimal for `fourCycleSurplus`. -/
def fourCycleWitnessMeasure (i : Fin 4) : Measure ℝ :=
  Measure.map (Function.eval i) fourCyclePiStar

/-- Definitional equality for `fourCycleWitnessMeasure`. -/
theorem fourCycleWitnessMeasure_def (i : Fin 4) :
    fourCycleWitnessMeasure i = Measure.map (Function.eval i) fourCyclePiStar := by
  rfl

private instance isProbabilityMeasure_fourCyclePiStar :
    IsProbabilityMeasure fourCyclePiStar := by
  constructor
  simp only [fourCyclePiStar, smul_apply, add_apply, Measure.dirac_apply_of_mem
    (Set.mem_univ _), smul_eq_mul]
  rw [show (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 by norm_num,
    show (1 / 4 : ℝ≥0∞) * 4 = 1 by
      rw [one_div]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- Each `fourCycleWitnessMeasure i` is a probability measure supported on `[-1, 1]`. -/
theorem isProbabilityMeasure_fourCycleWitnessMeasure (i : Fin 4) :
    IsProbabilityMeasure (fourCycleWitnessMeasure i) ∧
      fourCycleWitnessMeasure i (Set.Icc (-1 : ℝ) 1) = 1 := by
  have hprob : IsProbabilityMeasure (fourCycleWitnessMeasure i) :=
    ⟨by rw [fourCycleWitnessMeasure_def, Measure.map_apply (measurable_pi_apply i)
      MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨hprob, ?_⟩
  rw [fourCycleWitnessMeasure_def, Measure.map_apply (measurable_pi_apply i) measurableSet_Icc]
  let P : Set (Fin 4 → ℝ) :=
    {![1, 1, 0, -1], ![-1, -1, 0, 1], ![0, 1, 1, 1], ![0, -1, -1, -1]}
  have hsub : P ⊆ Function.eval i ⁻¹' Set.Icc (-1 : ℝ) 1 := by
    intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> fin_cases i <;> simp
  have hfin : P.Finite := by simp [P]
  have hS : fourCyclePiStar P = 1 := by
    simp only [fourCyclePiStar, smul_apply, add_apply, smul_eq_mul,
      Measure.dirac_apply' _ hfin.measurableSet]
    simp only [P, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true,
      Set.indicator_of_mem, Pi.one_apply]
    rw [show (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 by norm_num,
      show (1 / 4 : ℝ≥0∞) * 4 = 1 by
        rw [one_div]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hle1 : fourCyclePiStar (Function.eval i ⁻¹' Set.Icc (-1 : ℝ) 1) ≤ 1 := by
    simpa [measure_univ] using measure_mono (Set.subset_univ _) (μ := fourCyclePiStar)
  exact le_antisymm hle1 (hS.symm.le.trans (measure_mono hsub))

private lemma fourCycleWitnessMeasure_eq (i : Fin 4) :
    fourCycleWitnessMeasure i =
      if i = 0 ∨ i = 2 then
        (1 / 4 : ℝ≥0∞) • Measure.dirac 1 + (1 / 4 : ℝ≥0∞) • Measure.dirac (-1) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac 0
      else
        (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) := by
  ext s hs
  have hm : Measurable (Function.eval i : (Fin 4 → ℝ) → ℝ) := measurable_pi_apply i
  have hind (p : Fin 4 → ℝ) :
      (Function.eval i ⁻¹' s).indicator (1 : (Fin 4 → ℝ) → ℝ≥0∞) p = s.indicator 1 (p i) := by
    by_cases hp : p i ∈ s <;> simp [hp]
  have h12 : (1 / 2 : ℝ≥0∞) = 1 / 4 + 1 / 4 := by
    have h14 : (1 / 2 : ℝ≥0∞) / 2 = 1 / 4 := by
      rw [div_eq_mul_inv, div_eq_mul_inv, one_mul, one_div,
        ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
    rw [← ENNReal.add_halves (1 / 2), h14]
  rw [fourCycleWitnessMeasure_def, Measure.map_apply hm hs, fourCyclePiStar]
  simp only [smul_apply, add_apply, smul_eq_mul, Measure.dirac_apply' _ (hm hs), hind]
  fin_cases i <;> split_ifs <;>
    first
    | exact absurd (Or.inl rfl) ‹_›
    | exact absurd (Or.inr rfl) ‹_›
    | exact absurd ‹_› (by decide)
    | (simp [Measure.dirac_apply' _ hs, h12]; ring)

private lemma fourCycleWitness_quantile_even {i : Fin 4} (hi : i = 0 ∨ i = 2) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    (fourCycleWitnessMeasure i).quantile t =
      if t ≤ 1 / 4 then -1 else if t ≤ 3 / 4 then 0 else 1 := by
  have hμ := fourCycleWitnessMeasure_eq i
  simp only [hi, ↓reduceIte] at hμ
  have hprob := (isProbabilityMeasure_fourCycleWitnessMeasure i).1
  have hcdf (x : ℝ) : cdf (fourCycleWitnessMeasure i) x =
      if x < -1 then 0 else if x < 0 then 1 / 4 else if x < 1 then 3 / 4 else 1 := by
    rw [cdf_eq_real, hμ, Measure.real]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
    split_ifs <;> simp [ENNReal.toReal_add] <;> norm_num <;> linarith
  have hval : t ≤ cdf (fourCycleWitnessMeasure i)
      (if t ≤ 1 / 4 then -1 else if t ≤ 3 / 4 then 0 else 1) ∧
      ∀ y < (if t ≤ 1 / 4 then -1 else if t ≤ 3 / 4 then 0 else 1),
        cdf (fourCycleWitnessMeasure i) y < t := by
    split_ifs with ht14 ht34
    · refine ⟨by rw [hcdf]; norm_num; exact ht14, fun y hy ↦ ?_⟩; rw [hcdf]; split_ifs; exact ht0
    · refine ⟨by rw [hcdf]; norm_num; exact ht34, fun y hy ↦ ?_⟩; rw [hcdf]; split_ifs <;> linarith
    · refine ⟨by rw [hcdf]; norm_num; exact ht1.le, fun y hy ↦ ?_⟩
      rw [hcdf]; split_ifs <;> linarith
  exact le_antisymm ((Measure.quantile_le_iff _ ht0 ht1).mpr hval.1)
    (le_of_not_gt fun hlt ↦ (hval.2 _ hlt).not_ge ((Measure.quantile_le_iff _ ht0 ht1).mp le_rfl))

private lemma fourCycleWitness_quantile_odd {i : Fin 4} (hi : i = 1 ∨ i = 3) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    (fourCycleWitnessMeasure i).quantile t = if t ≤ 1 / 2 then -1 else 1 := by
  have hμ := fourCycleWitnessMeasure_eq i
  have hne : ¬ (i = 0 ∨ i = 2) := by rcases hi with rfl | rfl <;> decide
  simp only [hne, ↓reduceIte] at hμ
  have hprob := (isProbabilityMeasure_fourCycleWitnessMeasure i).1
  have hcdf (x : ℝ) : cdf (fourCycleWitnessMeasure i) x =
      if x < -1 then 0 else if x < 1 then 1 / 2 else 1 := by
    rw [cdf_eq_real, hμ, Measure.real]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
    split_ifs <;> simp [ENNReal.toReal_add] <;> norm_num <;> linarith
  have hval : t ≤ cdf (fourCycleWitnessMeasure i) (if t ≤ 1 / 2 then -1 else 1) ∧
      ∀ y < (if t ≤ 1 / 2 then -1 else 1), cdf (fourCycleWitnessMeasure i) y < t := by
    split_ifs with ht12
    · refine ⟨by rw [hcdf]; norm_num; exact ht12, fun y hy ↦ ?_⟩; rw [hcdf]; split_ifs; exact ht0
    · refine ⟨by rw [hcdf]; norm_num; exact ht1.le, fun y hy ↦ ?_⟩
      rw [hcdf]; split_ifs <;> linarith
  exact le_antisymm ((Measure.quantile_le_iff _ ht0 ht1).mpr hval.1)
    (le_of_not_gt fun hlt ↦ (hval.2 _ hlt).not_ge ((Measure.quantile_le_iff _ ht0 ht1).mp le_rfl))

/-- **Discrepancy #1 Counterexample B (iii)**: for the 4-point marginal family
`fourCycleWitnessMeasure`, `fourCyclePiStar` attains integral `2`, whereas every `s`-comonotone
coupling `sComonotoneCoupling S_pos fourCycleWitnessMeasure` attains at most `1 < 2`, hence NO
`s`-comonotone coupling is an optimal plan for `fourCycleSurplus`. -/
theorem not_isOptimalMultiPlan_sComonotoneCoupling_fourCycle (S_pos : Set (Fin 4)) :
    ¬ IsOptimalMultiPlan fourCycleWitnessMeasure fourCycleSurplus
        (sComonotoneCoupling S_pos fourCycleWitnessMeasure) := by
  intro hopt
  rw [isOptimalMultiPlan_iff] at hopt
  have hint_star : Integrable fourCycleSurplus fourCyclePiStar := by
    refine Integrable.of_bound contDiff_fourCycleSurplus.continuous.aestronglyMeasurable 4 ?_
    rw [ae_iff]
    let P : Set (Fin 4 → ℝ) :=
      {![1, 1, 0, -1], ![-1, -1, 0, 1], ![0, 1, 1, 1], ![0, -1, -1, -1]}
    have hsub : {x | ¬ ‖fourCycleSurplus x‖ ≤ 4} ⊆ Pᶜ := fun x hx hxmem ↦ by
      rcases hxmem with rfl | rfl | rfl | rfl <;> simp [fourCycleSurplus] at hx <;> norm_num at hx
    exact measure_mono_null hsub (by simp [fourCyclePiStar, P])
  have hle := hopt.2.2 fourCyclePiStar ⟨fun _ ↦ rfl⟩ hint_star
  have hd (p : Fin 4 → ℝ) : Integrable fourCycleSurplus (Measure.dirac p) :=
    integrable_dirac (by simp)
  have hval_star : ∫ x, fourCycleSurplus x ∂fourCyclePiStar = 2 := by
    rw [fourCyclePiStar, integral_smul_measure,
      integral_add_measure (((hd _).add_measure (hd _)).add_measure (hd _)) (hd _),
      integral_add_measure ((hd _).add_measure (hd _)) (hd _),
      integral_add_measure (hd _) (hd _)]
    simp only [integral_dirac, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      smul_eq_mul, fourCycleSurplus_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  have hval_com :
      ∫ x, fourCycleSurplus x ∂(sComonotoneCoupling S_pos fourCycleWitnessMeasure) ≤ 1 := by
    have hmeas_G : Measurable (fun t i ↦ comonotoneCoord S_pos fourCycleWitnessMeasure i t) :=
      Measurable.of_eval fun i ↦ measurable_comonotoneCoord _ _ i
    rw [sComonotoneCoupling_def, integral_map hmeas_G.aemeasurable
      contDiff_fourCycleSurplus.continuous.aestronglyMeasurable]
    let f : ℝ → ℝ := fun t ↦
      fourCycleSurplus (fun i ↦ comonotoneCoord S_pos fourCycleWitnessMeasure i t)
    have hint_t : Integrable f (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (integrable_map_measure contDiff_fourCycleSurplus.continuous.aestronglyMeasurable
        hmeas_G.aemeasurable).mp (by rw [← sComonotoneCoupling_def]; exact hopt.2.1)
    let S : Set ℝ := Set.Ioo (0 : ℝ) (1 / 4) ∪ Set.Ioo (3 / 4 : ℝ) 1
    have hS : MeasurableSet S := measurableSet_Ioo.union measurableSet_Ioo
    have hpt : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        f t ≤ S.indicator (fun _ ↦ (2 : ℝ)) t := by
      have hne14 : ({(1 / 4 : ℝ), (3 / 4 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
        simp only [mem_ae_iff, compl_compl]; exact (Set.toFinite _).measure_zero volume
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_mono Measure.restrict_le_self hne14] with t ht htne
      have ht1 : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩
      have hev (i : Fin 4) (hi : i = 0 ∨ i = 2) :
          |comonotoneCoord S_pos fourCycleWitnessMeasure i t| ≤ 1 := by
        by_cases hm : i ∈ S_pos
        · rw [comonotoneCoord_of_mem hm, fourCycleWitness_quantile_even hi ht.1 ht.2]
          split_ifs <;> norm_num
        · rw [comonotoneCoord_of_notMem hm, fourCycleWitness_quantile_even hi ht1.1 ht1.2]
          split_ifs <;> norm_num
      have hod (i : Fin 4) (hi : i = 1 ∨ i = 3) :
          comonotoneCoord S_pos fourCycleWitnessMeasure i t = -1 ∨
            comonotoneCoord S_pos fourCycleWitnessMeasure i t = 1 := by
        by_cases hm : i ∈ S_pos
        · rw [comonotoneCoord_of_mem hm, fourCycleWitness_quantile_odd hi ht.1 ht.2]
          split_ifs <;> simp
        · rw [comonotoneCoord_of_notMem hm, fourCycleWitness_quantile_odd hi ht1.1 ht1.2]
          split_ifs <;> simp
      have hf2 : f t ≤ 2 := by
        dsimp only [f]; rw [fourCycleSurplus_apply]
        have hx0 := abs_le.mp (hev 0 (Or.inl rfl))
        have hx2 := abs_le.mp (hev 2 (Or.inr rfl))
        rcases hod 1 (Or.inl rfl) with h1e | h1e <;>
          rcases hod 3 (Or.inr rfl) with h3e | h3e <;> rw [h1e, h3e] <;> linarith
      rcases lt_or_gt_of_ne (fun h ↦ htne (by simp [h]) : t ≠ 1 / 4) with ht_lt | ht_gt
      · rwa [Set.indicator_of_mem (Or.inl ⟨ht.1, ht_lt⟩ : t ∈ S)]
      · rcases lt_or_gt_of_ne (fun h ↦ htne (by simp [h]) : t ≠ 3 / 4) with ht34_lt | ht34_gt
        · have h0z (i : Fin 4) (hi : i = 0 ∨ i = 2) :
              comonotoneCoord S_pos fourCycleWitnessMeasure i t = 0 := by
            by_cases hm : i ∈ S_pos
            · rw [comonotoneCoord_of_mem hm, fourCycleWitness_quantile_even hi ht.1 ht.2]
              split_ifs <;> [linarith; rfl; linarith]
            · rw [comonotoneCoord_of_notMem hm, fourCycleWitness_quantile_even hi ht1.1 ht1.2]
              split_ifs <;> [linarith; rfl; linarith]
          have hnot : t ∉ S := fun h ↦ by
            rcases h with ⟨_, h1⟩ | ⟨h2, _⟩ <;> linarith
          rw [Set.indicator_of_notMem hnot]
          simp [f, fourCycleSurplus_apply, h0z 0 (Or.inl rfl), h0z 2 (Or.inr rfl)]
        · rwa [Set.indicator_of_mem (Or.inr ⟨ht34_gt, ht.2⟩ : t ∈ S)]
    have hmeas_S : (volume.restrict (Set.Ioo (0 : ℝ) 1)).real S = 1 / 2 := by
      have hdisj : Disjoint (Set.Ioo (0 : ℝ) (1 / 4)) (Set.Ioo (3 / 4 : ℝ) 1) :=
        Set.disjoint_iff.mpr fun _ ⟨hx1, hx2⟩ ↦ by linarith [hx1.2, hx2.1]
      have hsub : S ⊆ Set.Ioo (0 : ℝ) 1 := by
        rintro x (⟨hx0, hx14⟩ | ⟨hx34, hx1⟩) <;> exact ⟨by linarith, by linarith⟩
      rw [Measure.real, Measure.restrict_apply hS, Set.inter_eq_left.mpr hsub,
        measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
        ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
      norm_num
    calc ∫ t, f t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1))
        ≤ ∫ t, S.indicator (fun _ ↦ (2 : ℝ)) t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
          integral_mono_ae hint_t ((integrable_const (2 : ℝ)).indicator hS) hpt
      _ = (volume.restrict (Set.Ioo (0 : ℝ) 1)).real S • (2 : ℝ) := by
          rw [integral_indicator hS, setIntegral_const]
      _ = 1 := by rw [hmeas_S, smul_eq_mul]; norm_num
  linarith

end Papers.arxiv_2211_07694
