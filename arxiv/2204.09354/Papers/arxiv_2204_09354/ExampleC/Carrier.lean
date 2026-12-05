module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, "Concatenation of dishonest
   Feller processes, exit laws, and limit theorems on graphs", arXiv:2204.09354,
   https://arxiv.org/abs/2204.09354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Example C Carrier: Metric Star-Like Graph and Arm-Wise `C²` Calculus

Metric star-like graph carrier `StarGraph κ r` ($K_{1, \kappa}$) and `C²` calculus for
Section 6.3 of Adam Bobrowski, *Concatenation of dishonest Feller processes,
exit laws, and limit theorems on graphs*, `arXiv:2204.09354` (`konkusarchiv.tex`, ll. 1058–1077):

* `starBranchVec`, `StarGraph`, `starOrigin`, `starArm`, `starRestrict`, `starGlueMk`,
  `starContinuousEquiv`.
* `starIExtend`, `starIDeriv`, `starISecondDeriv`, `exaC2Domain`, `starDeriv2`, `exaCF_center`,
  `exaCF_arm`, and `exaC2Domain_calculus_of_hasDerivAt`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2204_09354

section StarGraphCarrier

/-- Embedding vector of arm `j : Fin κ` at coordinate `x : ℝ` in `ℝ^κ`: `x` on coordinate `j` and
`0` elsewhere. -/
def starBranchVec {κ : ℕ} (j : Fin κ) (x : ℝ) (k : Fin κ) : ℝ :=
  if k = j then x else 0

/-- Definitional unfolding of `starBranchVec`. -/
theorem starBranchVec_def {κ : ℕ} (j : Fin κ) (x : ℝ) (k : Fin κ) :
    starBranchVec j x k = if k = j then x else 0 := rfl

/-- Evaluation of `starBranchVec` on its own coordinate. -/
@[simp]
theorem starBranchVec_self {κ : ℕ} (j : Fin κ) (x : ℝ) : starBranchVec j x j = x := by
  simp [starBranchVec_def]

/-- Evaluation of `starBranchVec` on a distinct coordinate. -/
@[simp]
theorem starBranchVec_ne {κ : ℕ} {j k : Fin κ} (x : ℝ) (hk : k ≠ j) :
    starBranchVec j x k = 0 := by
  simp [starBranchVec_def, hk]

/-- Evaluation of `starBranchVec` at `0` yields the zero vector. -/
@[simp]
theorem starBranchVec_zero {κ : ℕ} (j : Fin κ) : starBranchVec j 0 = 0 := by
  ext k; simp [starBranchVec_def]

/-- Metric star-like graph $K_{1, \kappa}$ of arm length `r`, realized as the compact subset of
`Fin κ → ℝ` traced out by the `κ` coordinate segments of length `r` glued at `0`. -/
abbrev StarGraph (κ : ℕ) (r : ℝ) : Type :=
  Set.range (fun p : Fin κ × Set.Icc (0 : ℝ) r ↦ starBranchVec p.1 (p.2 : ℝ))

/-- `StarGraph κ r` is a compact topological space. -/
instance compactSpace_starGraph (κ : ℕ) (r : ℝ) : CompactSpace (StarGraph κ r) := by
  rw [← isCompact_iff_compactSpace]
  have hcont : Continuous (fun p : Fin κ × Set.Icc (0 : ℝ) r ↦ starBranchVec p.1 (p.2 : ℝ)) :=
    continuous_pi fun k ↦ continuous_iff_continuousAt.mpr fun ⟨j, x⟩ ↦ by
      have heq : (fun p : Fin κ × Set.Icc (0 : ℝ) r ↦ starBranchVec p.1 (p.2 : ℝ) k) =ᶠ[𝓝 (j, x)]
          fun p ↦ if k = j then (p.2 : ℝ) else 0 := by
        have hmem : {p : Fin κ × Set.Icc (0 : ℝ) r | p.1 = j} ∈ 𝓝 (j, x) :=
          (continuous_fst.isOpen_preimage {j} (isOpen_discrete {j})).mem_nhds rfl
        filter_upwards [hmem] with p (hp : p.1 = j)
        simp [starBranchVec_def, hp]
      refine ContinuousAt.congr ?_ heq.symm
      by_cases hkj : k = j
      · simpa only [hkj, ↓reduceIte] using
          (by fun_prop : ContinuousAt (fun p : Fin κ × Set.Icc (0 : ℝ) r ↦ (p.2 : ℝ)) (j, x))
      · simpa only [hkj, ↓reduceIte] using continuousAt_const
  exact isCompact_range hcont

/-- Left endpoint `0` of `[0, r]`. -/
def starIZero {r : ℝ} (hr : 0 ≤ r) : Set.Icc (0 : ℝ) r := ⟨0, left_mem_Icc.mpr hr⟩

/-- Coercion of `starIZero` to `ℝ`. -/
@[simp]
theorem starIZero_coe {r : ℝ} (hr : 0 ≤ r) : ((starIZero hr : Set.Icc (0 : ℝ) r) : ℝ) = 0 := rfl

/-- Right endpoint `r` of `[0, r]`. -/
def starIEnd {r : ℝ} (hr : 0 ≤ r) : Set.Icc (0 : ℝ) r := ⟨r, right_mem_Icc.mpr hr⟩

/-- Coercion of `starIEnd` to `ℝ`. -/
@[simp]
theorem starIEnd_coe {r : ℝ} (hr : 0 ≤ r) : ((starIEnd hr : Set.Icc (0 : ℝ) r) : ℝ) = r := rfl

/-- The central vertex `0` of `StarGraph κ r` when `0 < κ` and `0 ≤ r`. -/
def starOrigin {κ : ℕ} {r : ℝ} (hκ : 0 < κ) (hr : 0 ≤ r) : StarGraph κ r :=
  ⟨0, ⟨⟨0, hκ⟩, starIZero hr⟩, by simp⟩

/-- Definitional unfolding of `starOrigin`. -/
theorem starOrigin_def {κ : ℕ} {r : ℝ} (hκ : 0 < κ) (hr : 0 ≤ r) :
    (starOrigin hκ hr : Fin κ → ℝ) = 0 := rfl

/-- Embedding of the `j`-th arm `[0, r]` into `StarGraph κ r`. -/
def starArm {κ : ℕ} {r : ℝ} (j : Fin κ) (x : Set.Icc (0 : ℝ) r) : StarGraph κ r :=
  ⟨starBranchVec j (x : ℝ), ⟨j, x⟩, rfl⟩

/-- Definitional unfolding of `starArm`. -/
theorem starArm_def {κ : ℕ} {r : ℝ} (j : Fin κ) (x : Set.Icc (0 : ℝ) r) :
    (starArm j x : Fin κ → ℝ) = starBranchVec j (x : ℝ) := rfl

/-- Every arm begins at the central vertex `starOrigin`. -/
@[simp]
theorem starArm_zero {κ : ℕ} {r : ℝ} (hκ : 0 < κ) (hr : 0 ≤ r) (j : Fin κ) :
    starArm j (starIZero hr) = starOrigin hκ hr :=
  Subtype.ext (starBranchVec_zero j)

/-- Continuity of `starArm j : Set.Icc (0 : ℝ) r → StarGraph κ r`. -/
theorem continuous_starArm {κ : ℕ} {r : ℝ} (j : Fin κ) : Continuous (starArm (r := r) j) := by
  refine Continuous.subtype_mk (continuous_pi fun k ↦ ?_) _
  by_cases hkj : k = j
  · simp only [starBranchVec_def, hkj, ↓reduceIte]; exact continuous_subtype_val
  · simp only [starBranchVec_def, hkj, ↓reduceIte]; exact continuous_const

/-- Injectivity of `starArm` away from `0`: if `0 < x` and `starArm j x = starArm k y`, then
`j = k` and `x = y`. -/
theorem starArm_eq_starArm_of_pos {κ : ℕ} {r : ℝ} {j k : Fin κ} {x y : Set.Icc (0 : ℝ) r}
    (hx : 0 < (x : ℝ)) (h : starArm j x = starArm k y) : j = k ∧ x = y := by
  have hcoord := congrFun (congrArg Subtype.val h) j
  dsimp only [starArm] at hcoord
  by_cases hjk : j = k
  · subst hjk; simp only [starBranchVec_self] at hcoord; exact ⟨rfl, Subtype.ext hcoord⟩
  · simp only [starBranchVec_self, starBranchVec_ne (y : ℝ) hjk] at hcoord; linarith

/-- Nonemptiness of `StarGraph κ r` when `0 < κ` and `0 ≤ r`. -/
theorem nonempty_starGraph {κ : ℕ} {r : ℝ} (hκ : 0 < κ) (hr : 0 ≤ r) : Nonempty (StarGraph κ r) :=
  ⟨starOrigin hκ hr⟩

/-- Restriction of a continuous function `f : C(StarGraph κ r, ℝ)` to the `j`-th arm `[0, r]`. -/
def starRestrict (κ : ℕ) (r : ℝ) (j : Fin κ) :
    C(StarGraph κ r, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) r, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.comp ⟨starArm j, continuous_starArm j⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun f ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
      intro x
      exact f.norm_coe_le_norm _)

/-- Definitional unfolding of `starRestrict`. -/
theorem starRestrict_def (κ : ℕ) (r : ℝ) (j : Fin κ) (f : C(StarGraph κ r, ℝ)) :
    starRestrict κ r j f = f.comp ⟨starArm j, continuous_starArm j⟩ := rfl

/-- Pointwise evaluation of `starRestrict`. -/
@[simp]
theorem starRestrict_apply (κ : ℕ) (r : ℝ) (j : Fin κ) (f : C(StarGraph κ r, ℝ))
    (x : Set.Icc (0 : ℝ) r) : starRestrict κ r j f x = f (starArm j x) := rfl

/-- Submodule of arm-wise continuous functions on `[0, r]` agreeing at the center `0`. -/
def starGlueSubmodule (κ : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Submodule ℝ (Fin κ → C(Set.Icc (0 : ℝ) r, ℝ)) where
  carrier := {f | ∀ j k : Fin κ, f j (starIZero hr) = f k (starIZero hr)}
  add_mem' hf hg j k := by simp [hf j k, hg j k]
  zero_mem' j k := by simp
  smul_mem' c f hf j k := by simp [hf j k]

/-- Gluing a family `f : Fin κ → C(Set.Icc (0 : ℝ) r, ℝ)` matching at `0` into a continuous
function on `StarGraph κ r`. -/
def starGlueMk {κ : ℕ} {r : ℝ} (hκ : 0 < κ) (hr : 0 ≤ r)
    (f : Fin κ → C(Set.Icc (0 : ℝ) r, ℝ)) :
    C(StarGraph κ r, ℝ) where
  toFun v := f ⟨0, hκ⟩ (starIZero hr) +
    ∑ k : Fin κ, (f k (Set.projIcc 0 r hr (v.1 k)) - f k (starIZero hr))
  continuous_toFun := by
    refine continuous_const.add ?_
    rw [show (fun v : StarGraph κ r ↦
        ∑ k : Fin κ, (f k (Set.projIcc 0 r hr (v.1 k)) - f k (starIZero hr))) =
        ∑ k : Fin κ, fun v : StarGraph κ r ↦
          (f k (Set.projIcc 0 r hr (v.1 k)) - f k (starIZero hr)) from
      funext fun v ↦ (Finset.sum_apply v Finset.univ
        (fun k (v : StarGraph κ r) ↦ f k (Set.projIcc 0 r hr (v.1 k)) - f k (starIZero hr))).symm]
    exact Finset.sum_induction _ (fun g : StarGraph κ r → ℝ ↦ Continuous g)
      (fun _ _ ha hb ↦ ha.add hb) continuous_const fun k _ ↦
      ((f k).continuous.comp (continuous_projIcc.comp
        ((continuous_apply k).comp continuous_subtype_val))).sub continuous_const

/-- Evaluation of `starGlueMk` along arm `j` when the family agrees at `0`. -/
theorem starGlueMk_starArm {κ : ℕ} {r : ℝ} (hκ : 0 < κ) (hr : 0 ≤ r)
    (f : Fin κ → C(Set.Icc (0 : ℝ) r, ℝ))
    (hglue : ∀ j k : Fin κ, f j (starIZero hr) = f k (starIZero hr))
    (j : Fin κ) (x : Set.Icc (0 : ℝ) r) :
    starGlueMk hκ hr f (starArm j x) = f j x := by
  dsimp only [starGlueMk, ContinuousMap.coe_mk]
  rw [Finset.sum_eq_single j]
  · simp only [starArm_def, starBranchVec_self, Set.projIcc_of_mem hr x.2, hglue ⟨0, hκ⟩ j]
    ring
  · intro k _ hkj
    simp only [starArm_def, starBranchVec_ne (x : ℝ) hkj, Set.projIcc_of_le_left hr le_rfl]
    change f k (starIZero hr) - f k (starIZero hr) = 0
    exact sub_self _
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Evaluation of `starGlueMk` at `starOrigin` when the family agrees at `0`. -/
theorem starGlueMk_starOrigin {κ : ℕ} {r : ℝ} (hκ : 0 < κ) (hr : 0 ≤ r)
    (f : Fin κ → C(Set.Icc (0 : ℝ) r, ℝ))
    (hglue : ∀ j k : Fin κ, f j (starIZero hr) = f k (starIZero hr)) :
    starGlueMk hκ hr f (starOrigin hκ hr) = f ⟨0, hκ⟩ (starIZero hr) := by
  rw [← starArm_zero hκ hr ⟨0, hκ⟩, starGlueMk_starArm hκ hr f hglue]

/-- Restricting `starGlueMk` back to arm `j` recovers `f j` when the family agrees at `0`. -/
theorem starRestrict_starGlueMk {κ : ℕ} {r : ℝ} (hκ : 0 < κ) (hr : 0 ≤ r)
    (f : Fin κ → C(Set.Icc (0 : ℝ) r, ℝ))
    (hglue : ∀ j k : Fin κ, f j (starIZero hr) = f k (starIZero hr)) (j : Fin κ) :
    starRestrict κ r j (starGlueMk hκ hr f) = f j := by
  ext x; exact starGlueMk_starArm hκ hr f hglue j x

/-- Linear isometric equivalence between `C(StarGraph κ r, ℝ)` and the submodule of arm-wise
continuous functions on `[0, r]` matching at `0` (for `0 < κ` and `0 ≤ r`). -/
def starContinuousEquiv (κ : ℕ) {r : ℝ} (hκ : 0 < κ) (hr : 0 ≤ r) :
    C(StarGraph κ r, ℝ) ≃ₗᵢ[ℝ] starGlueSubmodule κ hr where
  toFun f := ⟨fun j ↦ starRestrict κ r j f, fun j k ↦ by
    simp only [starRestrict_apply, starArm_zero hκ hr j, starArm_zero hκ hr k]⟩
  invFun g := starGlueMk hκ hr g.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    ext ⟨v, ⟨j, x⟩, hv⟩
    have hv' : (⟨v, ⟨j, x⟩, hv⟩ : StarGraph κ r) = starArm j x := Subtype.ext hv.symm
    rw [hv']
    exact starGlueMk_starArm hκ hr (fun k ↦ starRestrict κ r k f)
      (fun j₁ j₂ ↦ by simp only [starRestrict_apply, starArm_zero hκ hr j₁,
        starArm_zero hκ hr j₂]) j x
  right_inv g := by
    ext j x; exact starGlueMk_starArm hκ hr g.1 g.2 j x
  norm_map' f := by
    refine le_antisymm ?_ ?_
    · change ‖fun j ↦ starRestrict κ r j f‖ ≤ ‖f‖
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg f)]
      intro j
      rw [ContinuousMap.norm_le _ (norm_nonneg f)]
      intro x; exact f.norm_coe_le_norm _
    · change ‖f‖ ≤ ‖fun j ↦ starRestrict κ r j f‖
      rw [ContinuousMap.norm_le _ (norm_nonneg (fun j ↦ starRestrict κ r j f))]
      rintro ⟨v, ⟨j, x⟩, hv⟩
      have hv' : (⟨v, ⟨j, x⟩, hv⟩ : StarGraph κ r) = starArm j x := Subtype.ext hv.symm
      rw [hv', ← starRestrict_apply κ r j f x]
      exact ((starRestrict κ r j f).norm_coe_le_norm x).trans
        (norm_le_pi_norm (fun k ↦ starRestrict κ r k f) j)

/-- Forward evaluation of `starContinuousEquiv`. -/
@[simp]
theorem starContinuousEquiv_apply (κ : ℕ) {r : ℝ} (hκ : 0 < κ) (hr : 0 ≤ r)
    (f : C(StarGraph κ r, ℝ)) (j : Fin κ) :
    (starContinuousEquiv κ hκ hr f).1 j = starRestrict κ r j f := rfl

/-- Inverse evaluation of `starContinuousEquiv`. -/
@[simp]
theorem starContinuousEquiv_symm_apply (κ : ℕ) {r : ℝ} (hκ : 0 < κ) (hr : 0 ≤ r)
    (g : starGlueSubmodule κ hr) :
    (starContinuousEquiv κ hκ hr).symm g = starGlueMk hκ hr g.1 := rfl

/-- Canonical continuous extension of `f : C(Set.Icc (0 : ℝ) r, ℝ)` to `ℝ` via clamping. -/
def starIExtend {r : ℝ} (hr : 0 ≤ r) (f : C(Set.Icc (0 : ℝ) r, ℝ)) (y : ℝ) : ℝ :=
  f (Set.projIcc 0 r hr y)

/-- Definitional unfolding of `starIExtend`. -/
theorem starIExtend_def {r : ℝ} (hr : 0 ≤ r) (f : C(Set.Icc (0 : ℝ) r, ℝ)) (y : ℝ) :
    starIExtend hr f y = f (Set.projIcc 0 r hr y) := rfl

/-- Evaluation of `starIExtend` inside `[0, r]`. -/
@[simp]
theorem starIExtend_of_mem {r : ℝ} (hr : 0 ≤ r) (f : C(Set.Icc (0 : ℝ) r, ℝ)) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) r) : starIExtend hr f y = f ⟨y, hy⟩ := by
  rw [starIExtend, Set.projIcc_of_mem hr hy]

/-- Evaluation of `starIExtend` at a point of `Set.Icc (0 : ℝ) r`. -/
theorem starIExtend_coe {r : ℝ} (hr : 0 ≤ r) (f : C(Set.Icc (0 : ℝ) r, ℝ))
    (x : Set.Icc (0 : ℝ) r) : starIExtend hr f (x : ℝ) = f x :=
  starIExtend_of_mem hr f x.2

/-- Continuity of `starIExtend hr f` on `ℝ`. -/
theorem continuous_starIExtend {r : ℝ} (hr : 0 ≤ r) (f : C(Set.Icc (0 : ℝ) r, ℝ)) :
    Continuous (starIExtend hr f) :=
  f.continuous.comp continuous_projIcc

/-- Uniform bound `|starIExtend hr f y| ≤ ‖f‖` on `ℝ`. -/
theorem abs_starIExtend_le {r : ℝ} (hr : 0 ≤ r) (f : C(Set.Icc (0 : ℝ) r, ℝ)) (y : ℝ) :
    |starIExtend hr f y| ≤ ‖f‖ :=
  f.norm_coe_le_norm (Set.projIcc 0 r hr y)

/-- Derivative within `[0, r]` of a continuous function on `[0, r]`. -/
def starIDeriv {r : ℝ} (hr : 0 ≤ r) (f : C(Set.Icc (0 : ℝ) r, ℝ)) (x : Set.Icc (0 : ℝ) r) : ℝ :=
  derivWithin (starIExtend hr f) (Set.Icc (0 : ℝ) r) (x : ℝ)

/-- Uniqueness of `starIDeriv` from `HasDerivWithinAt` when `0 < r`. -/
theorem starIDeriv_eq_of_hasDerivWithinAt {r : ℝ} (hr : 0 < r) {f : C(Set.Icc (0 : ℝ) r, ℝ)}
    {d : ℝ} {x : Set.Icc (0 : ℝ) r}
    (hg : HasDerivWithinAt (starIExtend hr.le f) d (Set.Icc (0 : ℝ) r) (x : ℝ)) :
    starIDeriv hr.le f x = d :=
  hg.derivWithin (uniqueDiffOn_Icc hr (x : ℝ) x.2)

/-- Second derivative within `[0, r]` of a continuous function on `[0, r]`. -/
def starISecondDeriv {r : ℝ} (hr : 0 ≤ r) (f : C(Set.Icc (0 : ℝ) r, ℝ))
    (x : Set.Icc (0 : ℝ) r) : ℝ :=
  derivWithin (fun y : ℝ ↦ derivWithin (starIExtend hr f) (Set.Icc (0 : ℝ) r) y)
    (Set.Icc (0 : ℝ) r) (x : ℝ)

/-- Identifying `starISecondDeriv` from continuous first and second derivatives on `[0, r]`. -/
theorem starISecondDeriv_eq_of_hasDerivWithinAt {r : ℝ} (hr : 0 < r)
    {f f' : C(Set.Icc (0 : ℝ) r, ℝ)} {d : ℝ} {x : Set.Icc (0 : ℝ) r}
    (hf' : ∀ y : Set.Icc (0 : ℝ) r,
      HasDerivWithinAt (starIExtend hr.le f) (f' y) (Set.Icc (0 : ℝ) r) (y : ℝ))
    (hf'' : HasDerivWithinAt (starIExtend hr.le f') d (Set.Icc (0 : ℝ) r) (x : ℝ)) :
    starISecondDeriv hr.le f x = d := by
  have hEq : Set.EqOn (fun y : ℝ ↦ derivWithin (starIExtend hr.le f) (Set.Icc (0 : ℝ) r) y)
      (starIExtend hr.le f') (Set.Icc (0 : ℝ) r) := fun y hy ↦ by
    rw [starIExtend_of_mem hr.le f' hy]
    exact (hf' ⟨y, hy⟩).derivWithin (uniqueDiffOn_Icc hr y hy)
  exact (hf''.congr hEq (hEq x.2)).derivWithin (uniqueDiffOn_Icc hr (x : ℝ) x.2)

private lemma starIExtend_restrict_add {κ : ℕ} {r : ℝ} (hr : 0 ≤ r) (j : Fin κ)
    (f₁ f₂ : C(StarGraph κ r, ℝ)) (y : ℝ) :
    starIExtend hr (starRestrict κ r j (f₁ + f₂)) y =
      starIExtend hr (starRestrict κ r j f₁) y + starIExtend hr (starRestrict κ r j f₂) y := rfl

private lemma starIExtend_restrict_smul {κ : ℕ} {r : ℝ} (hr : 0 ≤ r) (j : Fin κ) (c : ℝ)
    (f : C(StarGraph κ r, ℝ)) (y : ℝ) :
    starIExtend hr (starRestrict κ r j (c • f)) y =
      c * starIExtend hr (starRestrict κ r j f) y := rfl

/-- Submodule `C^2(S)` of continuous functions on `StarGraph κ r` that are twice continuously
differentiable along each arm and whose second derivatives glue continuously at the origin. -/
def exaC2Domain (κ : ℕ) (r : ℝ) (hr : 0 < r) : Submodule ℝ C(StarGraph κ r, ℝ) where
  carrier := {f : C(StarGraph κ r, ℝ) |
    ∃ (f' f'' : Fin κ → C(Set.Icc (0 : ℝ) r, ℝ)),
      (∀ j : Fin κ, ∀ x : Set.Icc (0 : ℝ) r,
        HasDerivWithinAt (starIExtend hr.le (starRestrict κ r j f))
          (f' j x) (Set.Icc (0 : ℝ) r) (x : ℝ)) ∧
      (∀ j : Fin κ, ∀ x : Set.Icc (0 : ℝ) r,
        HasDerivWithinAt (starIExtend hr.le (f' j)) (f'' j x) (Set.Icc (0 : ℝ) r) (x : ℝ)) ∧
      (∀ j k : Fin κ, f'' j (starIZero hr.le) = f'' k (starIZero hr.le))}
  add_mem' := by
    rintro f₁ f₂ ⟨f'₁, f''₁, hf'₁, hf''₁, hgl₁⟩ ⟨f'₂, f''₂, hf'₂, hf''₂, hgl₂⟩
    refine ⟨f'₁ + f'₂, f''₁ + f''₂, fun j x ↦ ?_, fun j x ↦ ?_, fun j k ↦ ?_⟩
    · exact ((hf'₁ j x).add (hf'₂ j x)).congr
        (fun y _ ↦ (starIExtend_restrict_add hr.le j f₁ f₂ y).symm)
        (starIExtend_restrict_add hr.le j f₁ f₂ x).symm
    · exact ((hf''₁ j x).add (hf''₂ j x)).congr (fun y _ ↦ rfl) rfl
    · simp only [Pi.add_apply, ContinuousMap.add_apply, hgl₁ j k, hgl₂ j k]
  zero_mem' :=
    ⟨0, 0, fun _ x ↦ hasDerivWithinAt_const (x : ℝ) (Set.Icc (0 : ℝ) r) (0 : ℝ),
      fun _ x ↦ hasDerivWithinAt_const (x : ℝ) (Set.Icc (0 : ℝ) r) (0 : ℝ), fun _ _ ↦ rfl⟩
  smul_mem' := by
    rintro c f ⟨f', f'', hf', hf'', hgl⟩
    refine ⟨c • f', c • f'', fun j x ↦ ?_, fun j x ↦ ?_, fun j k ↦ ?_⟩
    · exact ((hf' j x).const_smul c).congr
        (fun y _ ↦ (starIExtend_restrict_smul hr.le j c f y).symm)
        (starIExtend_restrict_smul hr.le j c f x).symm
    · exact ((hf'' j x).const_smul c).congr (fun y _ ↦ rfl) rfl
    · simp only [Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, hgl j k]

/-- Membership characterization for `exaC2Domain`. -/
@[simp, grind =]
theorem mem_exaC2Domain_iff {κ : ℕ} {r : ℝ} {hr : 0 < r} {f : C(StarGraph κ r, ℝ)} :
    f ∈ exaC2Domain κ r hr ↔
      ∃ (f' f'' : Fin κ → C(Set.Icc (0 : ℝ) r, ℝ)),
        (∀ j : Fin κ, ∀ x : Set.Icc (0 : ℝ) r,
          HasDerivWithinAt (starIExtend hr.le (starRestrict κ r j f))
            (f' j x) (Set.Icc (0 : ℝ) r) (x : ℝ)) ∧
        (∀ j : Fin κ, ∀ x : Set.Icc (0 : ℝ) r,
          HasDerivWithinAt (starIExtend hr.le (f' j)) (f'' j x) (Set.Icc (0 : ℝ) r) (x : ℝ)) ∧
        (∀ j k : Fin κ, f'' j (starIZero hr.le) = f'' k (starIZero hr.le)) := Iff.rfl

/-- Constructor for `exaC2Domain` from real-valued functions on `ℝ` with global `HasDerivAt`
first and second derivatives along each arm. -/
theorem mem_exaC2Domain_of_hasDerivAt {κ : ℕ} {r : ℝ} (hr : 0 < r) {f : C(StarGraph κ r, ℝ)}
    (F F' F'' : Fin κ → ℝ → ℝ)
    (hF : ∀ j : Fin κ, ∀ (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) r), F j x = f (starArm j ⟨x, hx⟩))
    (h1 : ∀ j : Fin κ, ∀ x ∈ Set.Icc (0 : ℝ) r, HasDerivAt (F j) (F' j x) x)
    (h2 : ∀ j : Fin κ, ∀ x ∈ Set.Icc (0 : ℝ) r, HasDerivAt (F' j) (F'' j x) x)
    (hc2 : ∀ j : Fin κ, ContinuousOn (F'' j) (Set.Icc (0 : ℝ) r))
    (hglue : ∀ j k : Fin κ, F'' j 0 = F'' k 0) :
    f ∈ exaC2Domain κ r hr := by
  have hc1 : ∀ j : Fin κ, ContinuousOn (F' j) (Set.Icc (0 : ℝ) r) := fun j x hx ↦
    (h2 j x hx).continuousAt.continuousWithinAt
  let f' : Fin κ → C(Set.Icc (0 : ℝ) r, ℝ) := fun j ↦
    ⟨fun x ↦ F' j (x : ℝ), continuousOn_iff_continuous_domRestrict.mp (hc1 j)⟩
  let f'' : Fin κ → C(Set.Icc (0 : ℝ) r, ℝ) := fun j ↦
    ⟨fun x ↦ F'' j (x : ℝ), continuousOn_iff_continuous_domRestrict.mp (hc2 j)⟩
  refine ⟨f', f'', fun j x ↦ ?_, fun j x ↦ ?_, fun j k ↦ hglue j k⟩
  · have hEq : Set.EqOn (starIExtend hr.le (starRestrict κ r j f)) (F j) (Set.Icc (0 : ℝ) r) :=
      fun y hy ↦ by rw [starIExtend_of_mem hr.le _ hy, starRestrict_apply, hF j y hy]
    exact (h1 j (x : ℝ) x.2).hasDerivWithinAt.congr hEq (hEq x.2)
  · have hEq : Set.EqOn (starIExtend hr.le (f' j)) (F' j) (Set.Icc (0 : ℝ) r) :=
      fun y hy ↦ by rw [starIExtend_of_mem hr.le _ hy]; rfl
    exact (h2 j (x : ℝ) x.2).hasDerivWithinAt.congr hEq (hEq x.2)

/-- The canonical glued second derivative `f'' : C(StarGraph κ r, ℝ)` of `f ∈ exaC2Domain`. -/
def starDeriv2 {κ : ℕ} {r : ℝ} (hr : 0 < r) (f : exaC2Domain κ r hr) : C(StarGraph κ r, ℝ) :=
  if hκ : 0 < κ then
    starGlueMk hκ hr.le
      (fun j ↦ ⟨starISecondDeriv hr.le (starRestrict κ r j f), by
        obtain ⟨f', f'', hf', hf'', _⟩ := f.2
        have hEq : starISecondDeriv hr.le (starRestrict κ r j f) = f'' j := funext fun x ↦
          starISecondDeriv_eq_of_hasDerivWithinAt hr (hf' j) (hf'' j x)
        rw [hEq]; exact (f'' j).continuous⟩)
  else 0

/-- Definitional unfolding of `starDeriv2`. -/
theorem starDeriv2_def {κ : ℕ} {r : ℝ} (hr : 0 < r) (f : exaC2Domain κ r hr) :
    starDeriv2 hr f =
      if hκ : 0 < κ then
        starGlueMk hκ hr.le
          (fun j ↦ ⟨starISecondDeriv hr.le (starRestrict κ r j f), by
            obtain ⟨f', f'', hf', hf'', _⟩ := f.2
            have hEq : starISecondDeriv hr.le (starRestrict κ r j f) = f'' j := funext fun x ↦
              starISecondDeriv_eq_of_hasDerivWithinAt hr (hf' j) (hf'' j x)
            rw [hEq]; exact (f'' j).continuous⟩)
      else 0 := rfl

/-- Evaluation of `starDeriv2` along arm `j`. -/
@[simp]
theorem starDeriv2_starArm {κ : ℕ} {r : ℝ} (hr : 0 < r) (f : exaC2Domain κ r hr)
    (j : Fin κ) (x : Set.Icc (0 : ℝ) r) :
    starDeriv2 hr f (starArm j x) = starISecondDeriv hr.le (starRestrict κ r j f) x := by
  rw [starDeriv2, dite_eq_left j.pos, starGlueMk_starArm j.pos hr.le _ (fun j₁ j₂ ↦ by
    obtain ⟨f', f'', hf', hf'', hgl⟩ := f.2
    dsimp only [ContinuousMap.coe_mk]
    rw [starISecondDeriv_eq_of_hasDerivWithinAt hr (hf' j₁) (hf'' j₁ (starIZero hr.le)),
      starISecondDeriv_eq_of_hasDerivWithinAt hr (hf' j₂) (hf'' j₂ (starIZero hr.le)), hgl j₁ j₂])]
  rfl

/-- Identifying `starDeriv2` from continuous first and second derivatives on `[0, r]`. -/
theorem starDeriv2_starArm_eq_of_hasDerivWithinAt {κ : ℕ} {r : ℝ} (hr : 0 < r)
    (f : exaC2Domain κ r hr) {j : Fin κ} {f' : C(Set.Icc (0 : ℝ) r, ℝ)} {d : ℝ}
    {x : Set.Icc (0 : ℝ) r}
    (hf' : ∀ y : Set.Icc (0 : ℝ) r,
      HasDerivWithinAt (starIExtend hr.le (starRestrict κ r j f))
        (f' y) (Set.Icc (0 : ℝ) r) (y : ℝ))
    (hf'' : HasDerivWithinAt (starIExtend hr.le f') d (Set.Icc (0 : ℝ) r) (x : ℝ)) :
    starDeriv2 hr f (starArm j x) = d := by
  rw [starDeriv2_starArm]; exact starISecondDeriv_eq_of_hasDerivWithinAt hr hf' hf''

/-- Center transmission functional `F f := β f''(0) - ∑ j, α j f_j'(0)` on `exaC2Domain`. -/
def exaCF_center {κ : ℕ} {r : ℝ} (hr : 0 < r) (β : ℝ) (α : Fin κ → ℝ)
    (f : exaC2Domain κ r hr) : ℝ :=
  (if hκ : 0 < κ then β * starDeriv2 hr f (starOrigin hκ hr.le) else 0) -
    ∑ j : Fin κ, α j * starIDeriv hr.le (starRestrict κ r j f) (starIZero hr.le)

/-- Definitional unfolding of `exaCF_center`. -/
theorem exaCF_center_def {κ : ℕ} {r : ℝ} (hr : 0 < r) (β : ℝ) (α : Fin κ → ℝ)
    (f : exaC2Domain κ r hr) :
    exaCF_center hr β α f =
      (if hκ : 0 < κ then β * starDeriv2 hr f (starOrigin hκ hr.le) else 0) -
        ∑ j : Fin κ, α j * starIDeriv hr.le (starRestrict κ r j f) (starIZero hr.le) := rfl

/-- Outer boundary functional `F_j f := q f_j''(r) + (1 - q) f_j'(r) + d f_j(r)` on
`exaC2Domain`. -/
def exaCF_arm {κ : ℕ} {r : ℝ} (hr : 0 < r) (q d : ℝ) (j : Fin κ)
    (f : exaC2Domain κ r hr) : ℝ :=
  q * starISecondDeriv hr.le (starRestrict κ r j f) (starIEnd hr.le) +
    (1 - q) * starIDeriv hr.le (starRestrict κ r j f) (starIEnd hr.le) +
    d * starRestrict κ r j f (starIEnd hr.le)

/-- Definitional unfolding of `exaCF_arm`. -/
theorem exaCF_arm_def {κ : ℕ} {r : ℝ} (hr : 0 < r) (q d : ℝ) (j : Fin κ)
    (f : exaC2Domain κ r hr) :
    exaCF_arm hr q d j f =
      q * starISecondDeriv hr.le (starRestrict κ r j f) (starIEnd hr.le) +
        (1 - q) * starIDeriv hr.le (starRestrict κ r j f) (starIEnd hr.le) +
        d * starRestrict κ r j f (starIEnd hr.le) := rfl

/-- Additivity of `starDeriv2` on `exaC2Domain`. -/
theorem starDeriv2_add {κ : ℕ} {r : ℝ} (hr : 0 < r) (f₁ f₂ : exaC2Domain κ r hr) :
    starDeriv2 hr (f₁ + f₂) = starDeriv2 hr f₁ + starDeriv2 hr f₂ := by
  by_cases hκ : 0 < κ
  · ext ⟨v, ⟨j, x⟩, hv⟩
    have hv' : (⟨v, ⟨j, x⟩, hv⟩ : StarGraph κ r) = starArm j x := Subtype.ext hv.symm
    rw [hv', ContinuousMap.add_apply]
    obtain ⟨f'₁, f''₁, hf'₁, hf''₁, _⟩ := f₁.2
    obtain ⟨f'₂, f''₂, hf'₂, hf''₂, _⟩ := f₂.2
    have hsum1 : ∀ y : Set.Icc (0 : ℝ) r,
        HasDerivWithinAt (starIExtend hr.le (starRestrict κ r j (f₁ + f₂ : exaC2Domain κ r hr)))
          ((f'₁ j + f'₂ j) y) (Set.Icc (0 : ℝ) r) (y : ℝ) := fun y ↦
      ((hf'₁ j y).add (hf'₂ j y)).congr
        (fun z _ ↦ (starIExtend_restrict_add hr.le j f₁.1 f₂.1 z).symm)
        (starIExtend_restrict_add hr.le j f₁.1 f₂.1 y).symm
    have hsum2 : HasDerivWithinAt (starIExtend hr.le (f'₁ j + f'₂ j))
        (f''₁ j x + f''₂ j x) (Set.Icc (0 : ℝ) r) (x : ℝ) :=
      ((hf''₁ j x).add (hf''₂ j x)).congr (fun z _ ↦ rfl) rfl
    rw [starDeriv2_starArm_eq_of_hasDerivWithinAt hr (f₁ + f₂) hsum1 hsum2,
      starDeriv2_starArm_eq_of_hasDerivWithinAt hr f₁ (hf'₁ j) (hf''₁ j x),
      starDeriv2_starArm_eq_of_hasDerivWithinAt hr f₂ (hf'₂ j) (hf''₂ j x)]
  · ext ⟨_, ⟨j, _⟩, _⟩; exact absurd j.pos hκ

/-- Scalar homogeneity of `starDeriv2` on `exaC2Domain`. -/
theorem starDeriv2_smul {κ : ℕ} {r : ℝ} (hr : 0 < r) (c : ℝ) (f : exaC2Domain κ r hr) :
    starDeriv2 hr (c • f) = c • starDeriv2 hr f := by
  by_cases hκ : 0 < κ
  · ext ⟨v, ⟨j, x⟩, hv⟩
    have hv' : (⟨v, ⟨j, x⟩, hv⟩ : StarGraph κ r) = starArm j x := Subtype.ext hv.symm
    rw [hv', ContinuousMap.smul_apply, smul_eq_mul]
    obtain ⟨f', f'', hf', hf'', _⟩ := f.2
    have hsm1 : ∀ y : Set.Icc (0 : ℝ) r,
        HasDerivWithinAt (starIExtend hr.le (starRestrict κ r j (c • f : exaC2Domain κ r hr)))
          ((c • f' j) y) (Set.Icc (0 : ℝ) r) (y : ℝ) := fun y ↦
      ((hf' j y).const_smul c).congr
        (fun z _ ↦ (starIExtend_restrict_smul hr.le j c f.1 z).symm)
        (starIExtend_restrict_smul hr.le j c f.1 y).symm
    have hsm2 : HasDerivWithinAt (starIExtend hr.le (c • f' j))
        (c * f'' j x) (Set.Icc (0 : ℝ) r) (x : ℝ) :=
      ((hf'' j x).const_smul c).congr (fun z _ ↦ rfl) rfl
    rw [starDeriv2_starArm_eq_of_hasDerivWithinAt hr (c • f) hsm1 hsm2,
      starDeriv2_starArm_eq_of_hasDerivWithinAt hr f (hf' j) (hf'' j x)]
  · ext ⟨_, ⟨j, _⟩, _⟩; exact absurd j.pos hκ

/-- Subtractivity of `starDeriv2` on `exaC2Domain`. -/
theorem starDeriv2_sub {κ : ℕ} {r : ℝ} (hr : 0 < r) (f₁ f₂ : exaC2Domain κ r hr) :
    starDeriv2 hr (f₁ - f₂) = starDeriv2 hr f₁ - starDeriv2 hr f₂ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ f₂, starDeriv2_add, starDeriv2_smul, neg_one_smul,
    sub_eq_add_neg]

/-- Additivity of `exaCF_center` on `exaC2Domain`. -/
theorem exaCF_center_add {κ : ℕ} {r : ℝ} (hr : 0 < r) (β : ℝ) (α : Fin κ → ℝ)
    (f₁ f₂ : exaC2Domain κ r hr) :
    exaCF_center hr β α (f₁ + f₂) = exaCF_center hr β α f₁ + exaCF_center hr β α f₂ := by
  dsimp only [exaCF_center]
  have hderiv : ∀ j : Fin κ,
      starIDeriv hr.le (starRestrict κ r j (f₁ + f₂ : exaC2Domain κ r hr)) (starIZero hr.le) =
        starIDeriv hr.le (starRestrict κ r j f₁) (starIZero hr.le) +
          starIDeriv hr.le (starRestrict κ r j f₂) (starIZero hr.le) := fun j ↦ by
    obtain ⟨f'₁, _, hf'₁, _, _⟩ := f₁.2
    obtain ⟨f'₂, _, hf'₂, _, _⟩ := f₂.2
    have hsum : HasDerivWithinAt
        (starIExtend hr.le (starRestrict κ r j (f₁ + f₂ : exaC2Domain κ r hr)))
        (f'₁ j (starIZero hr.le) + f'₂ j (starIZero hr.le)) (Set.Icc (0 : ℝ) r) 0 :=
      ((hf'₁ j (starIZero hr.le)).add (hf'₂ j (starIZero hr.le))).congr
        (fun z _ ↦ starIExtend_restrict_add hr.le j f₁.1 f₂.1 z)
        (starIExtend_restrict_add hr.le j f₁.1 f₂.1 0)
    rw [starIDeriv_eq_of_hasDerivWithinAt hr hsum,
      starIDeriv_eq_of_hasDerivWithinAt hr (hf'₁ j (starIZero hr.le)),
      starIDeriv_eq_of_hasDerivWithinAt hr (hf'₂ j (starIZero hr.le))]
  simp_rw [hderiv, mul_add, Finset.sum_add_distrib]
  by_cases hκ : 0 < κ
  · simp only [hκ, ↓reduceDIte, starDeriv2_add hr f₁ f₂, ContinuousMap.add_apply]; ring
  · simp [hκ]; ring

/-- Scalar homogeneity of `exaCF_center` on `exaC2Domain`. -/
theorem exaCF_center_smul {κ : ℕ} {r : ℝ} (hr : 0 < r) (β : ℝ) (α : Fin κ → ℝ) (c : ℝ)
    (f : exaC2Domain κ r hr) :
    exaCF_center hr β α (c • f) = c * exaCF_center hr β α f := by
  dsimp only [exaCF_center]
  have hderiv : ∀ j : Fin κ,
      starIDeriv hr.le (starRestrict κ r j (c • f : exaC2Domain κ r hr)) (starIZero hr.le) =
        c * starIDeriv hr.le (starRestrict κ r j f) (starIZero hr.le) := fun j ↦ by
    obtain ⟨f', _, hf', _, _⟩ := f.2
    have hsm : HasDerivWithinAt
        (starIExtend hr.le (starRestrict κ r j (c • f : exaC2Domain κ r hr)))
        (c * f' j (starIZero hr.le)) (Set.Icc (0 : ℝ) r) 0 :=
      ((hf' j (starIZero hr.le)).const_smul c).congr
        (fun z _ ↦ starIExtend_restrict_smul hr.le j c f.1 z)
        (starIExtend_restrict_smul hr.le j c f.1 0)
    rw [starIDeriv_eq_of_hasDerivWithinAt hr hsm,
      starIDeriv_eq_of_hasDerivWithinAt hr (hf' j (starIZero hr.le))]
  simp_rw [hderiv, ← mul_assoc, mul_comm _ c, mul_assoc, ← Finset.mul_sum]
  by_cases hκ : 0 < κ
  · simp only [hκ, ↓reduceDIte, starDeriv2_smul hr c f, ContinuousMap.smul_apply, smul_eq_mul]; ring
  · simp [hκ]

/-- Subtractivity of `exaCF_center` on `exaC2Domain`. -/
theorem exaCF_center_sub {κ : ℕ} {r : ℝ} (hr : 0 < r) (β : ℝ) (α : Fin κ → ℝ)
    (f₁ f₂ : exaC2Domain κ r hr) :
    exaCF_center hr β α (f₁ - f₂) = exaCF_center hr β α f₁ - exaCF_center hr β α f₂ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ f₂, exaCF_center_add, exaCF_center_smul]; ring

/-- Additivity of `exaCF_arm` on `exaC2Domain`. -/
theorem exaCF_arm_add {κ : ℕ} {r : ℝ} (hr : 0 < r) (q d : ℝ) (j : Fin κ)
    (f₁ f₂ : exaC2Domain κ r hr) :
    exaCF_arm hr q d j (f₁ + f₂) = exaCF_arm hr q d j f₁ + exaCF_arm hr q d j f₂ := by
  dsimp only [exaCF_arm]
  obtain ⟨f'₁, f''₁, hf'₁, hf''₁, _⟩ := f₁.2
  obtain ⟨f'₂, f''₂, hf'₂, hf''₂, _⟩ := f₂.2
  have hsum1 : ∀ y : Set.Icc (0 : ℝ) r,
      HasDerivWithinAt (starIExtend hr.le (starRestrict κ r j (f₁ + f₂ : exaC2Domain κ r hr)))
        ((f'₁ j + f'₂ j) y) (Set.Icc (0 : ℝ) r) (y : ℝ) := fun y ↦
    ((hf'₁ j y).add (hf'₂ j y)).congr
      (fun z _ ↦ (starIExtend_restrict_add hr.le j f₁.1 f₂.1 z).symm)
      (starIExtend_restrict_add hr.le j f₁.1 f₂.1 y).symm
  have hsum2 : HasDerivWithinAt (starIExtend hr.le (f'₁ j + f'₂ j))
      (f''₁ j (starIEnd hr.le) + f''₂ j (starIEnd hr.le)) (Set.Icc (0 : ℝ) r) r :=
    ((hf''₁ j (starIEnd hr.le)).add (hf''₂ j (starIEnd hr.le))).congr (fun z _ ↦ rfl) rfl
  rw [starISecondDeriv_eq_of_hasDerivWithinAt hr hsum1 hsum2,
    starISecondDeriv_eq_of_hasDerivWithinAt hr (hf'₁ j) (hf''₁ j (starIEnd hr.le)),
    starISecondDeriv_eq_of_hasDerivWithinAt hr (hf'₂ j) (hf''₂ j (starIEnd hr.le)),
    starIDeriv_eq_of_hasDerivWithinAt hr (hsum1 (starIEnd hr.le)),
    starIDeriv_eq_of_hasDerivWithinAt hr (hf'₁ j (starIEnd hr.le)),
    starIDeriv_eq_of_hasDerivWithinAt hr (hf'₂ j (starIEnd hr.le))]
  simp only [Submodule.coe_add, map_add, ContinuousMap.add_apply]; ring

/-- Scalar homogeneity of `exaCF_arm` on `exaC2Domain`. -/
theorem exaCF_arm_smul {κ : ℕ} {r : ℝ} (hr : 0 < r) (q d : ℝ) (j : Fin κ) (c : ℝ)
    (f : exaC2Domain κ r hr) :
    exaCF_arm hr q d j (c • f) = c * exaCF_arm hr q d j f := by
  dsimp only [exaCF_arm]
  obtain ⟨f', f'', hf', hf'', _⟩ := f.2
  have hsm1 : ∀ y : Set.Icc (0 : ℝ) r,
      HasDerivWithinAt (starIExtend hr.le (starRestrict κ r j (c • f : exaC2Domain κ r hr)))
        ((c • f' j) y) (Set.Icc (0 : ℝ) r) (y : ℝ) := fun y ↦
    ((hf' j y).const_smul c).congr
      (fun z _ ↦ (starIExtend_restrict_smul hr.le j c f.1 z).symm)
      (starIExtend_restrict_smul hr.le j c f.1 y).symm
  have hsm2 : HasDerivWithinAt (starIExtend hr.le (c • f' j))
      (c * f'' j (starIEnd hr.le)) (Set.Icc (0 : ℝ) r) r :=
    ((hf'' j (starIEnd hr.le)).const_smul c).congr (fun z _ ↦ rfl) rfl
  rw [starISecondDeriv_eq_of_hasDerivWithinAt hr hsm1 hsm2,
    starISecondDeriv_eq_of_hasDerivWithinAt hr (hf' j) (hf'' j (starIEnd hr.le)),
    starIDeriv_eq_of_hasDerivWithinAt hr (hsm1 (starIEnd hr.le)),
    starIDeriv_eq_of_hasDerivWithinAt hr (hf' j (starIEnd hr.le))]
  simp only [Submodule.coe_smul, map_smul, ContinuousMap.smul_apply, smul_eq_mul]; ring

/-- Subtractivity of `exaCF_arm` on `exaC2Domain`. -/
theorem exaCF_arm_sub {κ : ℕ} {r : ℝ} (hr : 0 < r) (q d : ℝ) (j : Fin κ)
    (f₁ f₂ : exaC2Domain κ r hr) :
    exaCF_arm hr q d j (f₁ - f₂) = exaCF_arm hr q d j f₁ - exaCF_arm hr q d j f₂ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ f₂, exaCF_arm_add, exaCF_arm_smul]; ring

/-- Combined `exaC2Domain` membership, `starDeriv2`, `exaCF_center`, and `exaCF_arm` evaluation
from global `HasDerivAt` arm profiles `F`, `F'`, `F''`. -/
theorem exaC2Domain_calculus_of_hasDerivAt {κ : ℕ} {r : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    {f : C(StarGraph κ r, ℝ)} (F F' F'' : Fin κ → ℝ → ℝ)
    (hF : ∀ j : Fin κ, ∀ (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) r), F j x = f (starArm j ⟨x, hx⟩))
    (h1 : ∀ j : Fin κ, ∀ x ∈ Set.Icc (0 : ℝ) r, HasDerivAt (F j) (F' j x) x)
    (h2 : ∀ j : Fin κ, ∀ x ∈ Set.Icc (0 : ℝ) r, HasDerivAt (F' j) (F'' j x) x)
    (hc2 : ∀ j : Fin κ, ContinuousOn (F'' j) (Set.Icc (0 : ℝ) r))
    (hglue : ∀ j k : Fin κ, F'' j 0 = F'' k 0) :
    ∃ hf : f ∈ exaC2Domain κ r hr,
      (∀ j : Fin κ, ∀ x : Set.Icc (0 : ℝ) r,
        starDeriv2 hr ⟨f, hf⟩ (starArm j x) = F'' j (x : ℝ)) ∧
      (∀ β : ℝ, ∀ α : Fin κ → ℝ,
        exaCF_center hr β α ⟨f, hf⟩ = β * F'' ⟨0, hκ⟩ 0 - ∑ j : Fin κ, α j * F' j 0) ∧
      (∀ q d : ℝ, ∀ j : Fin κ,
        exaCF_arm hr q d j ⟨f, hf⟩ = q * F'' j r + (1 - q) * F' j r + d * F j r) := by
  have hf := mem_exaC2Domain_of_hasDerivAt hr F F' F'' hF h1 h2 hc2 hglue
  have hc1 : ∀ j : Fin κ, ContinuousOn (F' j) (Set.Icc (0 : ℝ) r) := fun j x hx ↦
    (h2 j x hx).continuousAt.continuousWithinAt
  let f' : Fin κ → C(Set.Icc (0 : ℝ) r, ℝ) := fun j ↦
    ⟨fun x ↦ F' j (x : ℝ), continuousOn_iff_continuous_domRestrict.mp (hc1 j)⟩
  have hd1 : ∀ j : Fin κ, ∀ x : Set.Icc (0 : ℝ) r,
      HasDerivWithinAt (starIExtend hr.le (starRestrict κ r j f))
        (f' j x) (Set.Icc (0 : ℝ) r) (x : ℝ) := fun j x ↦ by
    have hEq : Set.EqOn (starIExtend hr.le (starRestrict κ r j f)) (F j) (Set.Icc (0 : ℝ) r) :=
      fun y hy ↦ by rw [starIExtend_of_mem hr.le _ hy, starRestrict_apply, hF j y hy]
    exact (h1 j (x : ℝ) x.2).hasDerivWithinAt.congr hEq (hEq x.2)
  have hd2 : ∀ j : Fin κ, ∀ x : Set.Icc (0 : ℝ) r,
      HasDerivWithinAt (starIExtend hr.le (f' j)) (F'' j (x : ℝ))
        (Set.Icc (0 : ℝ) r) (x : ℝ) := fun j x ↦ by
    have hEq : Set.EqOn (starIExtend hr.le (f' j)) (F' j) (Set.Icc (0 : ℝ) r) :=
      fun y hy ↦ by rw [starIExtend_of_mem hr.le _ hy]; rfl
    exact (h2 j (x : ℝ) x.2).hasDerivWithinAt.congr hEq (hEq x.2)
  refine ⟨hf, fun j x ↦ starDeriv2_starArm_eq_of_hasDerivWithinAt hr ⟨f, hf⟩ (hd1 j) (hd2 j x),
    fun β α ↦ ?_, fun q d j ↦ ?_⟩
  · rw [exaCF_center_def, dite_eq_left hκ, ← starArm_zero hκ hr.le ⟨0, hκ⟩,
      starDeriv2_starArm_eq_of_hasDerivWithinAt hr ⟨f, hf⟩ (hd1 ⟨0, hκ⟩)
        (hd2 ⟨0, hκ⟩ (starIZero hr.le)),
      Finset.sum_congr rfl fun j _ ↦ congrArg (α j * ·)
        (starIDeriv_eq_of_hasDerivWithinAt hr (hd1 j (starIZero hr.le)))]
    rfl
  · rw [exaCF_arm_def,
      starISecondDeriv_eq_of_hasDerivWithinAt hr (hd1 j) (hd2 j (starIEnd hr.le)),
      starIDeriv_eq_of_hasDerivWithinAt hr (hd1 j (starIEnd hr.le)),
      starRestrict_apply]
    change q * F'' j r + (1 - q) * F' j r + d * f (starArm j ⟨r, right_mem_Icc.mpr hr.le⟩) = _
    rw [← hF j r (right_mem_Icc.mpr hr.le)]

end StarGraphCarrier

end Papers.arxiv_2204_09354

end
