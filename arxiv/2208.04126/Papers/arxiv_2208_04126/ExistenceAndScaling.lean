module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Huo-Jun Ruan, "Box dimension of
   generalized affine fractal interpolation functions", arXiv:2208.04126,
   https://arxiv.org/abs/2208.04126, DOI: https://doi.org/10.4171/jfg/136. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2208_04126.Defs
public import PaperLib.Topology.MetricSpace.BoxDimension
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import PaperLib.Topology.Maps.ClosedCover
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Data.Fin.Basic

/-!
# Existence and Uniqueness of Generalized Affine Fractal Interpolation Functions

Establishes the piecewise linear interpolant API (`piecewiseLinearInterp`) and proves existence,
uniqueness, and self-referential graph invariance of generalized affine fractal
interpolation functions (`generalizedAffineFIF`) via the Banach contraction mapping theorem on the
closed interpolation subspace of $C([x_0, x_N], \mathbb{R})$.

## Main declarations

- `Papers.arxiv_2208_04126.segmentInterp_castSucc`,
  `Papers.arxiv_2208_04126.segmentInterp_succ`,
  `Papers.arxiv_2208_04126.piecewiseLinearInterp_eq_segmentInterp`,
  `Papers.arxiv_2208_04126.piecewiseLinearInterp_node`,
  `Papers.arxiv_2208_04126.continuousOn_piecewiseLinearInterp`,
  `Papers.arxiv_2208_04126.piecewiseLinearInterp_uniformGrid_fifSubMap`.
- `Papers.arxiv_2208_04126.generalizedAffineFIF`,
  `Papers.arxiv_2208_04126.isGeneralizedAffineFIF_generalizedAffineFIF`,
  `Papers.arxiv_2208_04126.eqOn_generalizedAffineFIF_of_isGeneralizedAffineFIF`,
  `Papers.arxiv_2208_04126.iUnion_generalizedAffineIFS_graphOn_eq`.

## Source correspondence

- `FIF-JR.tex` (Section 1, lines 180–258):
  `piecewiseLinearInterp` API, `generalizedAffineFIF`,
  `isGeneralizedAffineFIF_generalizedAffineFIF`,
  `eqOn_generalizedAffineFIF_of_isGeneralizedAffineFIF`, `iUnion_generalizedAffineIFS_graphOn_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_04126

open Bornology Filter Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### Piecewise Linear Interpolant API -/

section PiecewiseLinearAPI

variable {N : ℕ}

/-- Evaluating the affine segment `segmentInterp x y i` at its left endpoint `x i.castSucc`
yields `y i.castSucc`. -/
theorem segmentInterp_castSucc {x y : Fin (N + 1) → ℝ} (_hx : StrictMono x) (i : Fin N) :
    segmentInterp x y i (x i.castSucc) = y i.castSucc := by
  simp [segmentInterp_apply]

/-- Evaluating the affine segment `segmentInterp x y i` at its right endpoint `x i.succ`
yields `y i.succ`. -/
theorem segmentInterp_succ {x y : Fin (N + 1) → ℝ} (hx : StrictMono x) (i : Fin N) :
    segmentInterp x y i (x i.succ) = y i.succ := by
  have hne : x i.succ - x i.castSucc ≠ 0 := (sub_pos.mpr (hx i.castSucc_lt_succ)).ne'
  rw [segmentInterp_apply, div_mul_cancel₀ _ hne]
  ring

private lemma segmentInterp_overlap {x y : Fin (N + 1) → ℝ} (hx : StrictMono x) {i j : Fin N}
    {t : ℝ} (hi : t ∈ Icc (x i.castSucc) (x i.succ)) (hj : t ∈ Icc (x j.castSucc) (x j.succ)) :
    segmentInterp x y i t = segmentInterp x y j t := by
  have hlt : ∀ {a b : Fin N}, a < b → t ∈ Icc (x a.castSucc) (x a.succ) →
      t ∈ Icc (x b.castSucc) (x b.succ) → segmentInterp x y a t = segmentInterp x y b t := by
    intro a b hab ha hb
    have hxa_le : x a.succ ≤ x b.castSucc := hx.monotone <| by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
      exact hab
    have hta : t = x a.succ := le_antisymm ha.2 (hxa_le.trans hb.1)
    have htb : t = x b.castSucc := le_antisymm (ha.2.trans hxa_le) hb.1
    have hidx : a.succ = b.castSucc := hx.injective (hta.symm.trans htb)
    rw [hta, segmentInterp_succ hx a, hidx, ← htb, htb, segmentInterp_castSucc hx b]
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt hij hi hj
  · rfl
  · exact (hlt hji hj hi).symm

/-- On each subinterval $[x_i, x_{i+1}]$, `piecewiseLinearInterp x y` agrees with the affine
segment `segmentInterp x y i`. -/
theorem piecewiseLinearInterp_eq_segmentInterp {x y : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (i : Fin N) {t : ℝ} (ht : t ∈ Icc (x i.castSucc) (x i.succ)) :
    piecewiseLinearInterp x y t = segmentInterp x y i t := by
  classical
  have hex : ∃ j : Fin N, t ∈ Icc (x j.castSucc) (x j.succ) := ⟨i, ht⟩
  rw [piecewiseLinearInterp_def]
  simp only [hex, ↓reduceDIte]
  exact segmentInterp_overlap hx hex.choose_spec ht

/-- The piecewise linear interpolant matches the prescribed interpolation values at all nodes
$x_k$ ($0 \le k \le N$). -/
@[simp]
theorem piecewiseLinearInterp_node [NeZero N] {x y : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (k : Fin (N + 1)) : piecewiseLinearInterp x y (x k) = y k := by
  refine k.lastCases ?_ fun i ↦ ?_
  · let iL : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩
    have hiL : iL.succ = Fin.last N := Fin.ext (Nat.sub_add_cancel (NeZero.pos N))
    have ht : x (Fin.last N) ∈ Icc (x iL.castSucc) (x iL.succ) := by
      rw [← hiL]
      exact ⟨(hx iL.castSucc_lt_succ).le, le_rfl⟩
    rw [piecewiseLinearInterp_eq_segmentInterp hx iL ht, ← hiL, segmentInterp_succ hx iL]
  · have ht : x i.castSucc ∈ Icc (x i.castSucc) (x i.succ) :=
      ⟨le_rfl, (hx i.castSucc_lt_succ).le⟩
    rw [piecewiseLinearInterp_eq_segmentInterp hx i ht, segmentInterp_castSucc hx i]

private lemma continuousOn_segmentInterp (x y : Fin (N + 1) → ℝ) (i : Fin N) :
    ContinuousOn (segmentInterp x y i) (Icc (x i.castSucc) (x i.succ)) := by
  have hc : Continuous (segmentInterp x y i) := by
    rw [segmentInterp_def]
    fun_prop
  exact hc.continuousOn

/-- The piecewise linear interpolant `piecewiseLinearInterp x y` is continuous on
$[x_0, x_N]$. -/
theorem continuousOn_piecewiseLinearInterp [NeZero N] {x y : Fin (N + 1) → ℝ}
    (hx : StrictMono x) :
    ContinuousOn (piecewiseLinearInterp x y) (Icc (x 0) (x (Fin.last N))) := by
  rw [← Dynamics.iUnion_Icc_eq_Icc hx.monotone]
  rw [← Set.biUnion_univ]
  refine PaperLib.ContinuousOn.biUnion_of_isClosed Set.finite_univ
    (fun _ _ ↦ isClosed_Icc) fun i _ ↦ ?_
  exact (continuousOn_segmentInterp x y i).congr
    fun _ ht ↦ piecewiseLinearInterp_eq_segmentInterp hx i ht

theorem strictMono_uniformGrid (hN : 2 ≤ N) : StrictMono (uniformGrid N) := by
  intro a b hab
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) hNpos

private lemma uniformGrid_zero : uniformGrid N 0 = 0 := by simp [uniformGrid_apply]

private lemma uniformGrid_last (hN : 1 ≤ N) : uniformGrid N (Fin.last N) = 1 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [uniformGrid_apply, div_self hNne]

/-- Evaluating `piecewiseLinearInterp (uniformGrid N) y` along the $i$-th subinterval map
`Dynamics.fifSubMap (uniformGrid N) i u` ($u \in [0, 1]$) gives the convex combination
$(1 - u) y_i + u y_{i+1}$. -/
theorem piecewiseLinearInterp_uniformGrid_fifSubMap (hN : 2 ≤ N) (y : Fin (N + 1) → ℝ)
    (i : Fin N) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    piecewiseLinearInterp (uniformGrid N) y (Dynamics.fifSubMap (uniformGrid N) i u) =
      (1 - u) * y i.castSucc + u * y i.succ := by
  have hN1 : 1 ≤ N := by omega
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx : StrictMono (uniformGrid N) := strictMono_uniformGrid hN
  have hu' : u ∈ Icc (uniformGrid N 0) (uniformGrid N (Fin.last N)) := by
    rwa [uniformGrid_zero, uniformGrid_last hN1]
  have hmem : Dynamics.fifSubMap (uniformGrid N) i u ∈
      Icc (uniformGrid N i.castSucc) (uniformGrid N i.succ) := by
    rw [← Dynamics.image_fifSubMap_Icc hx i]
    exact mem_image_of_mem _ hu'
  rw [piecewiseLinearInterp_eq_segmentInterp hx i hmem, segmentInterp_apply,
    Dynamics.fifSubMap_apply, Dynamics.fifShiftCoeff_apply, Dynamics.fifScaleCoeff_apply,
    uniformGrid_zero, uniformGrid_last hN1]
  have hdiff : uniformGrid N i.succ - uniformGrid N i.castSucc = 1 / (N : ℝ) := by
    simp [uniformGrid_apply, Fin.val_succ, Fin.val_castSucc]
    field_simp [hNne]
    ring
  rw [hdiff]
  field_simp [hNne]
  ring

end PiecewiseLinearAPI

/-! ### Existence, Uniqueness, and Self-Referential Graph Equation -/

section ExistenceAndUniqueness

variable {N : ℕ}

theorem fifSubMap_mem_Icc_domain {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (i : Fin N) {u : ℝ} (hu : u ∈ Icc (x 0) (x (Fin.last N))) :
    Dynamics.fifSubMap x i u ∈ Icc (x 0) (x (Fin.last N)) := by
  have hmem : Dynamics.fifSubMap x i u ∈ Icc (x i.castSucc) (x i.succ) := by
    rw [← Dynamics.image_fifSubMap_Icc hx i]
    exact mem_image_of_mem _ hu
  exact Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _)) hmem

theorem fifSubInvMap_mem_Icc_domain {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (i : Fin N)
    {t : ℝ} (ht : t ∈ Icc (x i.castSucc) (x i.succ)) :
    Dynamics.fifSubInvMap x i t ∈ Icc (x 0) (x (Fin.last N)) := by
  have himg : t ∈ Dynamics.fifSubMap x i '' Icc (x 0) (x (Fin.last N)) :=
    (Dynamics.image_fifSubMap_Icc hx i).symm ▸ ht
  rcases himg with ⟨u, hu, rfl⟩
  rwa [Dynamics.fifSubInvMap_fifSubMap hx i]

private noncomputable def gaInterpSpace (x y : Fin (N + 1) → ℝ) :
    Set (Icc (x 0) (x (Fin.last N)) →ᵇ ℝ) :=
  {f | ∀ k : Fin (N + 1), ∀ hk : x k ∈ Icc (x 0) (x (Fin.last N)), f ⟨x k, hk⟩ = y k}

private lemma isClosed_gaInterpSpace (x y : Fin (N + 1) → ℝ) :
    IsClosed (gaInterpSpace x y) := by
  have h_eq : gaInterpSpace x y =
      ⋂ k : Fin (N + 1),
        ⋂ hk : x k ∈ Icc (x 0) (x (Fin.last N)),
          {f : Icc (x 0) (x (Fin.last N)) →ᵇ ℝ | f ⟨x k, hk⟩ = y k} := by
    ext f
    simp [gaInterpSpace]
  rw [h_eq]
  refine isClosed_iInter fun k ↦ isClosed_iInter fun hk ↦ ?_
  exact isClosed_eq
    ((continuous_apply (⟨x k, hk⟩ : Icc (x 0) (x (Fin.last N)))).comp
      BoundedContinuousFunction.continuous_coe)
    continuous_const

private noncomputable def gaMaxScale {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    {S : ℝ → ℝ} (hS : ContinuousOn S (Icc (x 0) (x (Fin.last N)))) : ℝ≥0 :=
  let hne : (Icc (x 0) (x (Fin.last N))).Nonempty :=
    nonempty_Icc.mpr (hx.monotone (Fin.zero_le _))
  let hcont : ContinuousOn (fun u ↦ |S u|) (Icc (x 0) (x (Fin.last N))) := hS.abs
  let tmax := (isCompact_Icc.exists_isMaxOn hne hcont).choose
  ⟨|S tmax|, abs_nonneg _⟩

private lemma abs_le_gaMaxScale {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    {S : ℝ → ℝ} (hS : ContinuousOn S (Icc (x 0) (x (Fin.last N)))) {u : ℝ}
    (hu : u ∈ Icc (x 0) (x (Fin.last N))) : |S u| ≤ (gaMaxScale hx hS : ℝ) := by
  have hne : (Icc (x 0) (x (Fin.last N))).Nonempty :=
    nonempty_Icc.mpr (hx.monotone (Fin.zero_le _))
  have hspec := (isCompact_Icc.exists_isMaxOn hne hS.abs).choose_spec
  exact hspec.2 hu

private lemma gaMaxScale_lt_one {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    {S : ℝ → ℝ} (hS : ContinuousOn S (Icc (x 0) (x (Fin.last N))))
    (hS_contr : IsVerticallyContractiveOnIcc S (x 0) (x (Fin.last N))) :
    gaMaxScale hx hS < 1 := by
  have hne : (Icc (x 0) (x (Fin.last N))).Nonempty :=
    nonempty_Icc.mpr (hx.monotone (Fin.zero_le _))
  have hspec := (isCompact_Icc.exists_isMaxOn hne hS.abs).choose_spec
  exact Subtype.mk_lt_mk.mpr (hS_contr _ hspec.1)

private noncomputable def gaExtend (x y : Fin (N + 1) → ℝ)
    (f : Icc (x 0) (x (Fin.last N)) →ᵇ ℝ) (t : ℝ) : ℝ := by
  classical
  exact if ht : t ∈ Icc (x 0) (x (Fin.last N)) then f ⟨t, ht⟩ else
    Dynamics.fifBoundaryInterp x y t

private lemma gaExtend_of_mem {x y : Fin (N + 1) → ℝ}
    (f : Icc (x 0) (x (Fin.last N)) →ᵇ ℝ) {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last N))) :
    gaExtend x y f t = f ⟨t, ht⟩ := by
  classical
  dsimp only [gaExtend]
  rw [dite_eq_left ht]

private lemma continuousOn_gaExtend {x y : Fin (N + 1) → ℝ}
    (f : Icc (x 0) (x (Fin.last N)) →ᵇ ℝ) :
    ContinuousOn (gaExtend x y f) (Icc (x 0) (x (Fin.last N))) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h_eq : (Icc (x 0) (x (Fin.last N))).domRestrict (gaExtend x y f) = f := by
    ext ⟨t, ht⟩
    exact gaExtend_of_mem f ht
  exact h_eq ▸ f.continuous

private noncomputable def gaBranch (x y : Fin (N + 1) → ℝ) (S : ℝ → ℝ) (i : Fin N)
    (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  S t * (f (Dynamics.fifSubInvMap x i t) -
    Dynamics.fifBoundaryInterp x y (Dynamics.fifSubInvMap x i t)) +
    piecewiseLinearInterp x y t

private lemma gaBranch_at_subMap {x y : Fin (N + 1) → ℝ} (hx : StrictMono x) (S : ℝ → ℝ)
    (i : Fin N) (f : ℝ → ℝ) (u : ℝ) :
    gaBranch x y S i f (Dynamics.fifSubMap x i u) = generalizedAffineMap x y S i u (f u) := by
  rw [gaBranch, Dynamics.fifSubInvMap_fifSubMap hx i u, generalizedAffineMap_apply]

private lemma gaBranch_castSucc [NeZero N] {x y : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (S : ℝ → ℝ) (i : Fin N) {f : ℝ → ℝ} (hf0 : f (x 0) = y 0) :
    gaBranch x y S i f (x i.castSucc) = y i.castSucc := by
  rw [gaBranch, Dynamics.fifSubInvMap_castSucc, hf0, Dynamics.fifBoundaryInterp_zero, sub_self,
    mul_zero, zero_add, piecewiseLinearInterp_node hx]

private lemma gaBranch_succ [NeZero N] {x y : Fin (N + 1) → ℝ} (hx : StrictMono x) (S : ℝ → ℝ)
    (i : Fin N) {f : ℝ → ℝ} (hfN : f (x (Fin.last N)) = y (Fin.last N)) :
    gaBranch x y S i f (x i.succ) = y i.succ := by
  rw [gaBranch, Dynamics.fifSubInvMap_succ hx i, hfN, Dynamics.fifBoundaryInterp_last hx,
    sub_self, mul_zero, zero_add, piecewiseLinearInterp_node hx]

private lemma gaBranch_overlap [NeZero N] {x y : Fin (N + 1) → ℝ} (hx : StrictMono x) (S : ℝ → ℝ)
    {f : ℝ → ℝ} (hf0 : f (x 0) = y 0) (hfN : f (x (Fin.last N)) = y (Fin.last N))
    {i j : Fin N} {t : ℝ} (hi : t ∈ Icc (x i.castSucc) (x i.succ))
    (hj : t ∈ Icc (x j.castSucc) (x j.succ)) :
    gaBranch x y S i f t = gaBranch x y S j f t := by
  have hlt : ∀ {a b : Fin N}, a < b → t ∈ Icc (x a.castSucc) (x a.succ) →
      t ∈ Icc (x b.castSucc) (x b.succ) → gaBranch x y S a f t = gaBranch x y S b f t := by
    intro a b hab ha hb
    have hxa_le : x a.succ ≤ x b.castSucc := hx.monotone <| by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
      exact hab
    have hta : t = x a.succ := le_antisymm ha.2 (hxa_le.trans hb.1)
    have htb : t = x b.castSucc := le_antisymm (ha.2.trans hxa_le) hb.1
    have hidx : a.succ = b.castSucc := hx.injective (hta.symm.trans htb)
    rw [hta, gaBranch_succ hx S a hfN, hidx, ← htb, htb, gaBranch_castSucc hx S b hf0]
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt hij hi hj
  · rfl
  · exact (hlt hji hj hi).symm

private noncomputable def gaOperator (x y : Fin (N + 1) → ℝ) (S : ℝ → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    ℝ :=
  Set.piecewiseCover (fun i : Fin N ↦ Icc (x i.castSucc) (x i.succ)) (fun i ↦ gaBranch x y S i f)
    f t

private lemma gaOperator_eq_gaBranch [NeZero N] {x y : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (S : ℝ → ℝ) {f : ℝ → ℝ} (hf0 : f (x 0) = y 0) (hfN : f (x (Fin.last N)) = y (Fin.last N))
    {i : Fin N} {t : ℝ} (ht : t ∈ Icc (x i.castSucc) (x i.succ)) :
    gaOperator x y S f t = gaBranch x y S i f t :=
  Set.piecewiseCover_of_mem (S := fun j : Fin N ↦ Icc (x j.castSucc) (x j.succ))
    (g := fun j ↦ gaBranch x y S j f) (fun _ _ _ hi hj ↦ gaBranch_overlap hx S hf0 hfN hi hj) ht

private lemma gaOperator_node [NeZero N] {x y : Fin (N + 1) → ℝ} (hx : StrictMono x) (S : ℝ → ℝ)
    {f : ℝ → ℝ} (hf0 : f (x 0) = y 0) (hfN : f (x (Fin.last N)) = y (Fin.last N))
    (k : Fin (N + 1)) : gaOperator x y S f (x k) = y k := by
  refine k.lastCases ?_ fun i ↦ ?_
  · let iL : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one⟩
    have hiL : iL.succ = Fin.last N := Fin.ext (Nat.sub_add_cancel (NeZero.pos N))
    have ht : x (Fin.last N) ∈ Icc (x iL.castSucc) (x iL.succ) := by
      rw [← hiL]
      exact ⟨(hx iL.castSucc_lt_succ).le, le_rfl⟩
    rw [gaOperator_eq_gaBranch hx S hf0 hfN ht, ← hiL, gaBranch_succ hx S iL hfN]
  · have ht : x i.castSucc ∈ Icc (x i.castSucc) (x i.succ) :=
      ⟨le_rfl, (hx i.castSucc_lt_succ).le⟩
    rw [gaOperator_eq_gaBranch hx S hf0 hfN ht, gaBranch_castSucc hx S i hf0]

private lemma continuousOn_gaOperator [NeZero N] {x y : Fin (N + 1) → ℝ} (hx : StrictMono x)
    {S : ℝ → ℝ} (hS : ContinuousOn S (Icc (x 0) (x (Fin.last N)))) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (x 0) (x (Fin.last N)))) (hf0 : f (x 0) = y 0)
    (hfN : f (x (Fin.last N)) = y (Fin.last N)) :
    ContinuousOn (gaOperator x y S f) (Icc (x 0) (x (Fin.last N))) := by
  rw [← Dynamics.iUnion_Icc_eq_Icc hx.monotone]
  refine Set.continuousOn_piecewiseCover_iUnion (S := fun i : Fin N ↦ Icc (x i.castSucc) (x i.succ))
    (g := fun i ↦ gaBranch x y S i f) (fun _ ↦ isClosed_Icc)
    (fun _ _ _ hi hj ↦ gaBranch_overlap hx S hf0 hfN hi hj) fun i ↦ ?_
  have hsub : Icc (x i.castSucc) (x i.succ) ⊆ Icc (x 0) (x (Fin.last N)) :=
    Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
  have hmaps : MapsTo (Dynamics.fifSubInvMap x i) (Icc (x i.castSucc) (x i.succ))
      (Icc (x 0) (x (Fin.last N))) := fun _ ht ↦ fifSubInvMap_mem_Icc_domain hx i ht
  have hf_comp : ContinuousOn (fun t ↦ f (Dynamics.fifSubInvMap x i t))
      (Icc (x i.castSucc) (x i.succ)) :=
    hf.comp (Dynamics.continuous_fifSubInvMap x i).continuousOn hmaps
  have hb_comp : ContinuousOn (fun t ↦ Dynamics.fifBoundaryInterp x y (Dynamics.fifSubInvMap x i t))
      (Icc (x i.castSucc) (x i.succ)) :=
    ((Dynamics.continuous_fifBoundaryInterp x y).comp
      (Dynamics.continuous_fifSubInvMap x i)).continuousOn
  have hh : ContinuousOn (piecewiseLinearInterp x y) (Icc (x i.castSucc) (x i.succ)) :=
    (continuousOn_piecewiseLinearInterp hx).mono hsub
  exact ((hS.mono hsub).mul (hf_comp.sub hb_comp)).add hh

private lemma nonempty_gaInterpSpace [NeZero N] {x y : Fin (N + 1) → ℝ} (hx : StrictMono x) :
    Nonempty (gaInterpSpace x y) := by
  have hcomp : CompactSpace (Icc (x 0) (x (Fin.last N))) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  let f₀ : Icc (x 0) (x (Fin.last N)) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t ↦ piecewiseLinearInterp x y t.1,
        (continuousOn_piecewiseLinearInterp hx).domRestrict⟩
  refine ⟨⟨f₀, fun k hk ↦ ?_⟩⟩
  exact piecewiseLinearInterp_node hx k

private noncomputable def gaRestrictedOp [NeZero N] {x y : Fin (N + 1) → ℝ} (hx : StrictMono x)
    {S : ℝ → ℝ} (hS : ContinuousOn S (Icc (x 0) (x (Fin.last N)))) (f : gaInterpSpace x y) :
    gaInterpSpace x y :=
  have hcomp : CompactSpace (Icc (x 0) (x (Fin.last N))) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  have hle : x 0 ≤ x (Fin.last N) := hx.monotone (Fin.zero_le _)
  have hf0 : gaExtend x y f.1 (x 0) = y 0 := by
    rw [gaExtend_of_mem f.1 (left_mem_Icc.mpr hle)]
    exact f.2 0 (left_mem_Icc.mpr hle)
  have hfN : gaExtend x y f.1 (x (Fin.last N)) = y (Fin.last N) := by
    rw [gaExtend_of_mem f.1 (right_mem_Icc.mpr hle)]
    exact f.2 (Fin.last N) (right_mem_Icc.mpr hle)
  let g : Icc (x 0) (x (Fin.last N)) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t ↦ gaOperator x y S (gaExtend x y f.1) t.1,
        (continuousOn_gaOperator hx hS (continuousOn_gaExtend f.1) hf0 hfN).domRestrict⟩
  ⟨g, fun k _ ↦ gaOperator_node hx S hf0 hfN k⟩

private lemma gaRestrictedOp_apply [NeZero N] {x y : Fin (N + 1) → ℝ} (hx : StrictMono x)
    {S : ℝ → ℝ} (hS : ContinuousOn S (Icc (x 0) (x (Fin.last N)))) (f : gaInterpSpace x y)
    (t : Icc (x 0) (x (Fin.last N))) :
    (gaRestrictedOp hx hS f).1 t = gaOperator x y S (gaExtend x y f.1) t.1 := rfl

private lemma contractingWith_gaRestrictedOp [NeZero N] {x y : Fin (N + 1) → ℝ} (hx : StrictMono x)
    {S : ℝ → ℝ} (hS : ContinuousOn S (Icc (x 0) (x (Fin.last N))))
    (hS_contr : IsVerticallyContractiveOnIcc S (x 0) (x (Fin.last N))) :
    ContractingWith (gaMaxScale hx hS) (gaRestrictedOp (y := y) hx hS) := by
  refine ⟨gaMaxScale_lt_one hx hS hS_contr, LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq]
  refine (BoundedContinuousFunction.dist_le
    (mul_nonneg (gaMaxScale hx hS).coe_nonneg dist_nonneg)).mpr fun t ↦ ?_
  have hle : x 0 ≤ x (Fin.last N) := hx.monotone (Fin.zero_le _)
  have hmem_dom : t.1 ∈ ⋃ i : Fin N, Icc (x i.castSucc) (x i.succ) :=
    (Dynamics.iUnion_Icc_eq_Icc hx.monotone).symm ▸ t.2
  obtain ⟨i, hi⟩ := mem_iUnion.mp hmem_dom
  have hinv_mem : Dynamics.fifSubInvMap x i t.1 ∈ Icc (x 0) (x (Fin.last N)) :=
    fifSubInvMap_mem_Icc_domain hx i hi
  have hf10 : gaExtend x y f₁.1 (x 0) = y 0 := by
    rw [gaExtend_of_mem _ (left_mem_Icc.mpr hle)]
    exact f₁.2 0 (left_mem_Icc.mpr hle)
  have hf1N : gaExtend x y f₁.1 (x (Fin.last N)) = y (Fin.last N) := by
    rw [gaExtend_of_mem _ (right_mem_Icc.mpr hle)]
    exact f₁.2 (Fin.last N) (right_mem_Icc.mpr hle)
  have hf20 : gaExtend x y f₂.1 (x 0) = y 0 := by
    rw [gaExtend_of_mem _ (left_mem_Icc.mpr hle)]
    exact f₂.2 0 (left_mem_Icc.mpr hle)
  have hf2N : gaExtend x y f₂.1 (x (Fin.last N)) = y (Fin.last N) := by
    rw [gaExtend_of_mem _ (right_mem_Icc.mpr hle)]
    exact f₂.2 (Fin.last N) (right_mem_Icc.mpr hle)
  rw [gaRestrictedOp_apply, gaRestrictedOp_apply,
    gaOperator_eq_gaBranch hx S hf10 hf1N hi,
    gaOperator_eq_gaBranch hx S hf20 hf2N hi]
  simp only [gaBranch, gaExtend_of_mem _ hinv_mem]
  rw [dist_add_right, Real.dist_eq]
  have hsub_eq :
      S t.1 * (f₁.1 ⟨Dynamics.fifSubInvMap x i t.1, hinv_mem⟩ -
          Dynamics.fifBoundaryInterp x y (Dynamics.fifSubInvMap x i t.1)) -
        S t.1 * (f₂.1 ⟨Dynamics.fifSubInvMap x i t.1, hinv_mem⟩ -
          Dynamics.fifBoundaryInterp x y (Dynamics.fifSubInvMap x i t.1)) =
        S t.1 * (f₁.1 ⟨Dynamics.fifSubInvMap x i t.1, hinv_mem⟩ -
          f₂.1 ⟨Dynamics.fifSubInvMap x i t.1, hinv_mem⟩) := by ring
  rw [hsub_eq, abs_mul, ← Real.dist_eq]
  exact (mul_le_mul_of_nonneg_left (BoundedContinuousFunction.dist_coe_le_dist _)
    (abs_nonneg _)).trans (mul_le_mul_of_nonneg_right (abs_le_gaMaxScale hx hS t.2) dist_nonneg)

private noncomputable def gaFixedPoint [NeZero N] {x : Fin (N + 1) → ℝ} (y : Fin (N + 1) → ℝ)
    (hx : StrictMono x) {S : ℝ → ℝ} (hS : ContinuousOn S (Icc (x 0) (x (Fin.last N))))
    (hS_contr : IsVerticallyContractiveOnIcc S (x 0) (x (Fin.last N))) :
    gaInterpSpace x y :=
  let : CompleteSpace (gaInterpSpace x y) := (isClosed_gaInterpSpace x y).completeSpace_coe
  let : Nonempty (gaInterpSpace x y) := nonempty_gaInterpSpace hx
  ContractingWith.fixedPoint (gaRestrictedOp (y := y) hx hS)
    (contractingWith_gaRestrictedOp hx hS hS_contr)

/-- Existence of the generalized affine fractal interpolation function `generalizedAffineFIF`
via the Banach contraction mapping theorem on the closed interpolation subspace of
$C([x_0, x_N], \mathbb{R})$. -/
noncomputable def generalizedAffineFIF [NeZero N] {x : Fin (N + 1) → ℝ} (y : Fin (N + 1) → ℝ)
    (hx : StrictMono x) {S : ℝ → ℝ} (hS : ContinuousOn S (Icc (x 0) (x (Fin.last N))))
    (hS_contr : IsVerticallyContractiveOnIcc S (x 0) (x (Fin.last N))) : ℝ → ℝ :=
  gaExtend x y (gaFixedPoint y hx hS hS_contr).1

/-- The constructed function `generalizedAffineFIF` satisfies `IsGeneralizedAffineFIF x y S`. -/
theorem isGeneralizedAffineFIF_generalizedAffineFIF [NeZero N] {x y : Fin (N + 1) → ℝ}
    (hx : StrictMono x) {S : ℝ → ℝ} (hS : ContinuousOn S (Icc (x 0) (x (Fin.last N))))
    (hS_contr : IsVerticallyContractiveOnIcc S (x 0) (x (Fin.last N))) :
    IsGeneralizedAffineFIF x y S (generalizedAffineFIF y hx hS hS_contr) := by
  have _ : CompleteSpace (gaInterpSpace x y) := (isClosed_gaInterpSpace x y).completeSpace_coe
  have _ : Nonempty (gaInterpSpace x y) := nonempty_gaInterpSpace hx
  have hfix : gaRestrictedOp (y := y) hx hS (gaFixedPoint y hx hS hS_contr) =
      gaFixedPoint y hx hS hS_contr :=
    ContractingWith.fixedPoint_isFixedPt (contractingWith_gaRestrictedOp hx hS hS_contr)
  have hle : x 0 ≤ x (Fin.last N) := hx.monotone (Fin.zero_le _)
  refine ⟨continuousOn_gaExtend _, fun k ↦ ?_, fun i u hu ↦ ?_⟩
  · have hmem : x k ∈ Icc (x 0) (x (Fin.last N)) :=
      ⟨hx.monotone (Fin.zero_le k), hx.monotone (Fin.le_last k)⟩
    rw [generalizedAffineFIF, gaExtend_of_mem _ hmem]
    exact (gaFixedPoint y hx hS hS_contr).2 k hmem
  · have hmap_mem : Dynamics.fifSubMap x i u ∈ Icc (x 0) (x (Fin.last N)) :=
      fifSubMap_mem_Icc_domain hx i hu
    have hsub_mem : Dynamics.fifSubMap x i u ∈ Icc (x i.castSucc) (x i.succ) := by
      rw [← Dynamics.image_fifSubMap_Icc hx i]
      exact mem_image_of_mem _ hu
    have hf0 : generalizedAffineFIF y hx hS hS_contr (x 0) = y 0 := by
      rw [generalizedAffineFIF, gaExtend_of_mem _ (left_mem_Icc.mpr hle)]
      exact (gaFixedPoint y hx hS hS_contr).2 0 (left_mem_Icc.mpr hle)
    have hfN : generalizedAffineFIF y hx hS hS_contr (x (Fin.last N)) = y (Fin.last N) := by
      rw [generalizedAffineFIF, gaExtend_of_mem _ (right_mem_Icc.mpr hle)]
      exact (gaFixedPoint y hx hS hS_contr).2 (Fin.last N) (right_mem_Icc.mpr hle)
    have hval := congr_arg (fun g : gaInterpSpace x y ↦ g.1 ⟨Dynamics.fifSubMap x i u, hmap_mem⟩)
      hfix
    rw [gaRestrictedOp_apply] at hval
    have hleft : generalizedAffineFIF y hx hS hS_contr (Dynamics.fifSubMap x i u) =
        (gaFixedPoint y hx hS hS_contr).1 ⟨Dynamics.fifSubMap x i u, hmap_mem⟩ :=
      gaExtend_of_mem _ hmap_mem
    rw [hleft, ← hval]
    change gaOperator x y S (generalizedAffineFIF y hx hS hS_contr) (Dynamics.fifSubMap x i u) =
      generalizedAffineMap x y S i u (generalizedAffineFIF y hx hS hS_contr u)
    rw [gaOperator_eq_gaBranch hx S hf0 hfN hsub_mem, gaBranch_at_subMap hx S i]

/-- Uniqueness on $[x_0, x_N]$: any function satisfying `IsGeneralizedAffineFIF x y S f` agrees
with `generalizedAffineFIF y hx hS hS_contr` on $[x_0, x_N]$. -/
theorem eqOn_generalizedAffineFIF_of_isGeneralizedAffineFIF [NeZero N] {x y : Fin (N + 1) → ℝ}
    (hx : StrictMono x) {S : ℝ → ℝ} (hS : ContinuousOn S (Icc (x 0) (x (Fin.last N))))
    (hS_contr : IsVerticallyContractiveOnIcc S (x 0) (x (Fin.last N))) {f : ℝ → ℝ}
    (hf : IsGeneralizedAffineFIF x y S f) :
    EqOn f (generalizedAffineFIF y hx hS hS_contr) (Icc (x 0) (x (Fin.last N))) := by
  have _ : CompleteSpace (gaInterpSpace x y) := (isClosed_gaInterpSpace x y).completeSpace_coe
  have _ : Nonempty (gaInterpSpace x y) := nonempty_gaInterpSpace hx
  have hcomp : CompactSpace (Icc (x 0) (x (Fin.last N))) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  let f_int : gaInterpSpace x y :=
    ⟨BoundedContinuousFunction.mkOfCompact ⟨fun t ↦ f t.1, hf.1.domRestrict⟩,
      fun k _ ↦ hf.2.1 k⟩
  have hf_int_apply (t : Icc (x 0) (x (Fin.last N))) : f_int.1 t = f t.1 := rfl
  have hfix : gaRestrictedOp (y := y) hx hS f_int = f_int := by
    ext t
    have hmem_dom : t.1 ∈ ⋃ i : Fin N, Icc (x i.castSucc) (x i.succ) :=
      (Dynamics.iUnion_Icc_eq_Icc hx.monotone).symm ▸ t.2
    obtain ⟨i, hi⟩ := mem_iUnion.mp hmem_dom
    have himg : t.1 ∈ Dynamics.fifSubMap x i '' Icc (x 0) (x (Fin.last N)) :=
      (Dynamics.image_fifSubMap_Icc hx i).symm ▸ hi
    rcases himg with ⟨u, hu, hut⟩
    have hle : x 0 ≤ x (Fin.last N) := hx.monotone (Fin.zero_le _)
    have he0 : gaExtend x y f_int.1 (x 0) = y 0 := by
      rw [gaExtend_of_mem _ (left_mem_Icc.mpr hle)]
      exact f_int.2 0 (left_mem_Icc.mpr hle)
    have heN : gaExtend x y f_int.1 (x (Fin.last N)) = y (Fin.last N) := by
      rw [gaExtend_of_mem _ (right_mem_Icc.mpr hle)]
      exact f_int.2 (Fin.last N) (right_mem_Icc.mpr hle)
    rw [gaRestrictedOp_apply, gaOperator_eq_gaBranch hx S he0 heN hi, ← hut,
      gaBranch_at_subMap hx S i, gaExtend_of_mem _ hu, hf_int_apply, hf_int_apply]
    change generalizedAffineMap x y S i u (f u) = f t.1
    rw [← hut]
    exact (hf.2.2 i u hu).symm
  have heq : f_int = gaFixedPoint y hx hS hS_contr :=
    ContractingWith.fixedPoint_unique (contractingWith_gaRestrictedOp hx hS hS_contr) hfix
  intro t ht
  have hval := congr_arg (fun g : gaInterpSpace x y ↦ g.1 ⟨t, ht⟩) heq
  simpa only [hf_int_apply, generalizedAffineFIF, gaExtend_of_mem _ ht] using hval

/-- Self-referential graph invariance: the graph $\Gamma f$ of any generalized
affine FIF $f$ equals $\bigcup_{i=0}^{N-1} W_i(\Gamma f)$. -/
theorem iUnion_generalizedAffineIFS_graphOn_eq [NeZero N] {x y : Fin (N + 1) → ℝ}
    (hx : StrictMono x) {S f : ℝ → ℝ} (hf : IsGeneralizedAffineFIF x y S f) :
    (⋃ i : Fin N, generalizedAffineIFS x y S i '' graphOn (x 0) (x (Fin.last N)) f) =
      graphOn (x 0) (x (Fin.last N)) f := by
  ext ⟨t, z⟩
  simp only [mem_iUnion, mem_image, mem_graphOn_iff, generalizedAffineIFS_apply,
    Prod.exists, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, _, _, ⟨u, hu, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨Dynamics.fifSubMap x i u, fifSubMap_mem_Icc_domain hx i hu, rfl,
      hf.2.2 i u hu⟩
  · rintro ⟨t, ht, rfl, rfl⟩
    have ht_u : t ∈ ⋃ i : Fin N, Icc (x i.castSucc) (x i.succ) :=
      (Dynamics.iUnion_Icc_eq_Icc hx.monotone).symm ▸ ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht_u
    have himg : t ∈ Dynamics.fifSubMap x i '' Icc (x 0) (x (Fin.last N)) :=
      (Dynamics.image_fifSubMap_Icc hx i).symm ▸ hi
    rcases himg with ⟨u, hu, hut⟩
    exact ⟨i, u, f u, ⟨u, hu, rfl, rfl⟩, hut, by rw [← hut]; exact (hf.2.2 i u hu).symm⟩

end ExistenceAndUniqueness

end Papers.arxiv_2208_04126
