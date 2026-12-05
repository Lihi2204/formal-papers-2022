module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Grübel, Richard Krug, Martin Schmidt,
   Winnifried Wollner, "A Successive Linear Relaxation Method for MINLPs with Multivariate
   Lipschitz Continuous Nonlinearities", arXiv:2208.06444 (v1), https://arxiv.org/abs/2208.06444.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2208_06444.Algorithm
public import Papers.arxiv_2208_06444.Bilevel

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Bilevel-to-MINLP Embedding and Midpoint SLR Convergence

This module formalizes under standard Lean axioms the end-to-end embedding of optimistic
quadratic-quadratic bilevel programs (`BilevelQP`) into the mixed-integer nonlinear programming
(`MINLPData`) framework and instantiates the Successive Linear Relaxation (`algRun`) method at the
midpoint parameter $\lambda = 1 / 2$.

## Main declarations

* `Papers.arxiv_2208_06444.eucNorm_eq_euclideanSeminorm`,
  `Papers.arxiv_2208_06444.isLipschitzOnBox_llObj`,
  `Papers.arxiv_2208_06444.exists_isLipschitzOnBox_llOptVal`,
  `Papers.arxiv_2208_06444.isLipschitzOnBox_bilinearLLVal`,
  `Papers.arxiv_2208_06444.relaxedGraphBox_eq_omegaBox`,
  `Papers.arxiv_2208_06444.quadHalf`, `Papers.arxiv_2208_06444.isLipschitzOnBox_quadHalf`:
  seminorm compatibility between `eucNorm` and `euclideanSeminorm`, Lipschitz transfers onto
  hyperrectangular boxes, and homogeneous quadratic form helpers.
* `Papers.arxiv_2208_06444.bilevelLinearMINLP`,
  `Papers.arxiv_2208_06444.hasDisjointNonlinearIndices_bilevelLinearMINLP`,
  `Papers.arxiv_2208_06444.isWellFormedMINLP_bilevelLinearMINLP`,
  `Papers.arxiv_2208_06444.isFeasible_bilevelLinearMINLP_iff`,
  `Papers.arxiv_2208_06444.isGlobalOptimal_bilevelLinearMINLP_iff`: direct `2`-nonlinearity
  `MINLPData` embedding of the single-level bilevel reformulation and exact feasibility and global
  optimality equivalences for linear upper-level objectives ($H_{\mathrm{u}} = 0$,
  $G_{\mathrm{u}} = 0$).
* `Papers.arxiv_2208_06444.bilevelGeneralMINLP`,
  `Papers.arxiv_2208_06444.hasDisjointNonlinearIndices_bilevelGeneralMINLP`,
  `Papers.arxiv_2208_06444.isWellFormedMINLP_bilevelGeneralMINLP`,
  `Papers.arxiv_2208_06444.exists_isWellFormedMINLP_bilevelGeneralMINLP`,
  `Papers.arxiv_2208_06444.isFeasible_bilevelGeneralMINLP_iff`,
  `Papers.arxiv_2208_06444.isGlobalOptimal_bilevelGeneralMINLP_iff`,
  `Papers.arxiv_2208_06444.bilevelGeneralMINLP_midpoint_subproblem_collapse`,
  `Papers.arxiv_2208_06444.bilevel_slr_midpoint_convergence`: general `4`-nonlinearity
  `MINLPData` embedding with auxiliary copy variables for arbitrary convex-quadratic upper-level
  objectives, exact feasibility/optimality equivalences, midpoint subproblem collapse to box-center
  evaluations $\varphi(m)$, and finite-termination SLR convergence.
* `Papers.arxiv_2208_06444.isBilevelFeasible_indefiniteBilevelWitness`,
  `Papers.arxiv_2208_06444.indefiniteBilevelWitness_slr_nonvacuous`: concrete execution witness
  on the indefinite lower-level bilevel instance `indefiniteBilevelWitness`.

## Source correspondence

* Section 4 (`case-study-bilevel.tex`,
  `\eqref{prob:nonlinear-bilevel-single-level-reform-to-fit-our-setup}`): `bilevelLinearMINLP`,
  `bilevelGeneralMINLP`,
  `bilevelGeneralMINLP_midpoint_subproblem_collapse`, `bilevel_slr_midpoint_convergence`.
* Section 4.1 & Section 4.2, together
  with Section 3.2 (`algorithm.tex`, lines 283–284) and Section 3.3 (Theorem 3.6, Theorem 3.7,
  Remark 3.8): `eucNorm_eq_euclideanSeminorm`, `isLipschitzOnBox_llObj`,
  `exists_isLipschitzOnBox_llOptVal`, `isLipschitzOnBox_bilinearLLVal`,
  `relaxedGraphBox_eq_omegaBox`, `quadHalf`, `indefiniteBilevelWitness_slr_nonvacuous`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_06444

open Matrix Set

/-! ### Seminorm compatibility, Lipschitz box transfers, and homogeneous quadratic forms -/

/-- Compatibility identity between `eucNorm` and `euclideanSeminorm` on any finite coordinate
space `ι → ℝ`. -/
theorem eucNorm_eq_euclideanSeminorm {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    eucNorm v = euclideanSeminorm ι v := rfl

/-- Compatibility between the Euclidean box-centered Lipschitz graph relaxation `relaxedGraphBox`
and `omegaBox` with respect to `euclideanSeminorm`. -/
theorem relaxedGraphBox_eq_omegaBox {d : ℕ} (g : (Fin d → ℝ) → ℝ) (L : ℝ) (l u : Fin d → ℝ) :
    relaxedGraphBox g L l u = omegaBox g (euclideanSeminorm (Fin d)) L l u := by
  ext ⟨v, r⟩
  have hCenter : ((1 / 2 : ℝ) • (l + u)) = boxCenter l u := by
    ext k; simp [boxCenter_apply, one_div]
  rw [mem_relaxedGraphBox_iff, mem_omegaBox_iff, Set.mem_Icc, hCenter,
    eucNorm_eq_euclideanSeminorm, one_div, and_assoc]

/-- Lipschitz continuity of `llObj Gl dl` on `Set.Icc vLb vUb` with respect to `euclideanSeminorm`
and constant `fastGradBound Gl dl vLb vUb`. -/
theorem isLipschitzOnBox_llObj {d : ℕ} {Gl : Matrix (Fin d) (Fin d) ℝ} (hGl : Gl.IsSymm)
    (dl : Fin d → ℝ) {vLb vUb : Fin d → ℝ} (hv : vLb ≤ vUb) :
    IsLipschitzOnBox (llObj Gl dl) (euclideanSeminorm (Fin d))
      (fastGradBound Gl dl vLb vUb) vLb vUb :=
  ⟨fastGradBound_nonneg Gl dl hv, fun y₁ hy₁ y₂ hy₂ ↦ by
    rw [← eucNorm_eq_euclideanSeminorm]
    exact abs_llObj_sub_le_fastGradBound hGl dl hy₁ hy₂⟩

/-- Quantitative Hoffman–gradient Lipschitz bound for `llOptVal Q` packaged as `IsLipschitzOnBox`
with respect to `euclideanSeminorm`. -/
theorem isLipschitzOnBox_llOptVal_of_hoffman {nx ny mu ml : ℕ} {Q : BilevelQP nx ny mu ml}
    (hGl : Q.Gl.IsSymm) (hx : Q.xLb ≤ Q.xUb) (hLL : HasNonemptyLLPolyhedra Q) {LH : ℝ}
    (hLH_nonneg : 0 ≤ LH)
    (hLH : ∀ x ∈ Set.Icc Q.xLb Q.xUb, ∀ xTilde ∈ Set.Icc Q.xLb Q.xUb,
      ∀ y ∈ llFeasibleSet Q x, ∃ yTilde ∈ llFeasibleSet Q xTilde,
        eucNorm (yTilde - y) ≤ LH * eucOpNorm Q.C * eucNorm (xTilde - x)) :
    IsLipschitzOnBox (llOptVal Q) (euclideanSeminorm (Fin nx))
      (LH * eucOpNorm Q.C * slowGradBound Q) Q.xLb Q.xUb := by
  obtain ⟨_, _, _, _, _, hSlowEq⟩ := exists_isMaxOn_slowGradBound hx hLL
  have hSlowNonneg : 0 ≤ slowGradBound Q := hSlowEq ▸ eucNorm_nonneg _
  refine ⟨mul_nonneg (mul_nonneg hLH_nonneg (eucOpNorm_nonneg Q.C)) hSlowNonneg,
    fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  rw [← eucNorm_eq_euclideanSeminorm]; exact abs_llOptVal_sub_le hGl hLL hLH hx₂ hx₁

/-- Unconditional existence of a strictly positive Lipschitz constant `Lphi > 0` for `llOptVal Q`
on `Set.Icc Q.xLb Q.xUb` with respect to `euclideanSeminorm`. -/
theorem exists_isLipschitzOnBox_llOptVal {nx ny mu ml : ℕ} {Q : BilevelQP nx ny mu ml}
    (hLL : HasNonemptyLLPolyhedra Q) (hGl : Q.Gl.IsSymm) :
    ∃ Lphi > 0, IsLipschitzOnBox (llOptVal Q) (euclideanSeminorm (Fin nx)) Lphi Q.xLb Q.xUb := by
  obtain ⟨Lphi, hPos, hLip⟩ := exists_lipschitz_llOptVal hLL hGl
  refine ⟨Lphi, hPos, hPos.le, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  rw [← eucNorm_eq_euclideanSeminorm]; exact hLip x₂ hx₂ x₁ hx₁

private theorem continuous_mulVec_fin {nx ny : ℕ} (F : Matrix (Fin nx) (Fin ny) ℝ) :
    Continuous (fun y : Fin ny → ℝ ↦ F *ᵥ y) := by
  refine continuous_pi fun i ↦ ?_
  have hEq : (fun y : Fin ny → ℝ ↦ (F *ᵥ y) i) = llObj 0 (F i) := by
    ext y; simp [llObj_apply, mulVec]
  rw [hEq]; exact continuous_llObj 0 (F i)

/-- Tighter Lipschitz constant `bilinearLipConst F yLb yUb` for `bilinearLLVal` packaged as
`IsLipschitzOnBox` with respect to `euclideanSeminorm`. -/
theorem isLipschitzOnBox_bilinearLLVal {nx ny : ℕ} (E : Matrix (Fin ny) (Fin ny) ℝ)
    (F : Matrix (Fin nx) (Fin ny) ℝ) (e : Fin ny → ℝ) {yLb yUb : Fin ny → ℝ} (hy : yLb ≤ yUb)
    (xLb xUb : Fin nx → ℝ) :
    IsLipschitzOnBox (bilinearLLVal E F e yLb yUb) (euclideanSeminorm (Fin nx))
      (bilinearLipConst F yLb yUb) xLb xUb := by
  have hCont : Continuous (fun y : Fin ny → ℝ ↦ eucNorm (F *ᵥ y)) := by
    simp_rw [eucNorm_eq_euclideanSeminorm]
    exact (continuous_seminorm_pi _).comp (continuous_mulVec_fin F)
  have hComp : IsCompact ((fun y ↦ eucNorm (F *ᵥ y)) '' Set.Icc yLb yUb) :=
    isCompact_Icc.image hCont
  have hNonneg : 0 ≤ bilinearLipConst F yLb yUb :=
    (eucNorm_nonneg (F *ᵥ yLb)).trans (le_csSup hComp.bddAbove ⟨yLb, Set.left_mem_Icc.mpr hy, rfl⟩)
  refine ⟨hNonneg, fun x₁ _ x₂ _ ↦ ?_⟩
  rw [← eucNorm_eq_euclideanSeminorm]; exact abs_bilinearLLVal_sub_le E F e hy x₁ x₂

/-- Homogeneous quadratic form $\frac{1}{2} v^\top M v$ on `Fin d → ℝ`. -/
noncomputable def quadHalf {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct v (M *ᵥ v)

theorem quadHalf_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    quadHalf M v = (1 / 2 : ℝ) * dotProduct v (M *ᵥ v) := rfl
@[simp, grind =] theorem quadHalf_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    quadHalf M v = (1 / 2 : ℝ) * dotProduct v (M *ᵥ v) := rfl

/-- Every homogeneous quadratic form `quadHalf M` coincides with `llObj M 0`. -/
theorem quadHalf_eq_llObj {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    quadHalf M v = llObj M 0 v := by simp [quadHalf, llObj_apply]

/-- Continuity of `quadHalf M`. -/
theorem continuous_quadHalf {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Continuous (quadHalf M) := by
  have hEq : quadHalf M = llObj M 0 := funext (quadHalf_eq_llObj M)
  rw [hEq]; exact continuous_llObj M 0

/-- Lipschitz continuity of `quadHalf M` for symmetric `M` on `Set.Icc vLb vUb` with respect to
`euclideanSeminorm` and constant `fastGradBound M 0 vLb vUb`. -/
theorem isLipschitzOnBox_quadHalf {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    {vLb vUb : Fin d → ℝ} (hv : vLb ≤ vUb) :
    IsLipschitzOnBox (quadHalf M) (euclideanSeminorm (Fin d))
      (fastGradBound M 0 vLb vUb) vLb vUb := by
  have hEq : quadHalf M = llObj M 0 := funext (quadHalf_eq_llObj M)
  rw [hEq]; exact isLipschitzOnBox_llObj hM 0 hv

/-- Compact-box infimum bound $\inf_{y \in [\underline{y}, \bar{y}]} f(y)$. -/
noncomputable def llValLb {nx ny mu ml : ℕ} (Q : BilevelQP nx ny mu ml) : ℝ :=
  sInf (llObj Q.Gl Q.dl '' Set.Icc Q.yLb Q.yUb)
/-- Compact-box supremum bound $\sup_{y \in [\underline{y}, \bar{y}]} f(y)$. -/
noncomputable def llValUb {nx ny mu ml : ℕ} (Q : BilevelQP nx ny mu ml) : ℝ :=
  sSup (llObj Q.Gl Q.dl '' Set.Icc Q.yLb Q.yUb)

theorem llValLb_def {nx ny mu ml : ℕ} (Q : BilevelQP nx ny mu ml) :
    llValLb Q = sInf (llObj Q.Gl Q.dl '' Set.Icc Q.yLb Q.yUb) := rfl
theorem llValUb_def {nx ny mu ml : ℕ} (Q : BilevelQP nx ny mu ml) :
    llValUb Q = sSup (llObj Q.Gl Q.dl '' Set.Icc Q.yLb Q.yUb) := rfl

/-- Every $y \in [\underline{y}, \bar{y}]$ has lower-level objective value in
`[llValLb Q, llValUb Q]`. -/
theorem llObj_mem_Icc_llVal {nx ny mu ml : ℕ} (Q : BilevelQP nx ny mu ml) {y : Fin ny → ℝ}
    (hy : y ∈ Set.Icc Q.yLb Q.yUb) :
    llObj Q.Gl Q.dl y ∈ Set.Icc (llValLb Q) (llValUb Q) := by
  have hComp := (isCompact_Icc (a := Q.yLb) (b := Q.yUb)).image (continuous_llObj Q.Gl Q.dl)
  exact ⟨csInf_le hComp.bddBelow ⟨y, hy, rfl⟩, le_csSup hComp.bddAbove ⟨y, hy, rfl⟩⟩

theorem llValLb_le_llValUb {nx ny mu ml : ℕ} {Q : BilevelQP nx ny mu ml} (hy : Q.yLb ≤ Q.yUb) :
    llValLb Q ≤ llValUb Q :=
  let h := llObj_mem_Icc_llVal Q (Set.left_mem_Icc.mpr hy); h.1.trans h.2

/-- Under `HasNonemptyLLPolyhedra Q`, the lower-level optimal value $\varphi(x)$ lies in
`[llValLb Q, llValUb Q]` for every $x \in [\underline{x}, \bar{x}]$. -/
theorem llOptVal_mem_Icc_llVal {nx ny mu ml : ℕ} {Q : BilevelQP nx ny mu ml}
    (hLL : HasNonemptyLLPolyhedra Q) {x : Fin nx → ℝ} (hx : x ∈ Set.Icc Q.xLb Q.xUb) :
    llOptVal Q x ∈ Set.Icc (llValLb Q) (llValUb Q) := by
  obtain ⟨y, hy, _, hVal⟩ := exists_llMinimizer_of_mem_Icc hLL hx
  exact hVal ▸ llObj_mem_Icc_llVal Q (llFeasibleSet_subset_Icc Q x hy)

/-- Compact-box infimum bound $\inf_{v \in [\underline{v}, \bar{v}]} \frac{1}{2} v^\top M v$ for a
homogeneous quadratic form. -/
noncomputable def quadValLb {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (vLb vUb : Fin d → ℝ) : ℝ :=
  sInf (quadHalf M '' Set.Icc vLb vUb)

/-- Compact-box supremum bound $\sup_{v \in [\underline{v}, \bar{v}]} \frac{1}{2} v^\top M v$ for a
homogeneous quadratic form. -/
noncomputable def quadValUb {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (vLb vUb : Fin d → ℝ) : ℝ :=
  sSup (quadHalf M '' Set.Icc vLb vUb)

theorem quadValLb_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (vLb vUb : Fin d → ℝ) :
    quadValLb M vLb vUb = sInf (quadHalf M '' Set.Icc vLb vUb) := rfl
theorem quadValUb_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (vLb vUb : Fin d → ℝ) :
    quadValUb M vLb vUb = sSup (quadHalf M '' Set.Icc vLb vUb) := rfl

theorem quadHalf_mem_Icc_quadVal {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {vLb vUb v : Fin d → ℝ} (hv : v ∈ Set.Icc vLb vUb) :
    quadHalf M v ∈ Set.Icc (quadValLb M vLb vUb) (quadValUb M vLb vUb) := by
  have hComp := (isCompact_Icc (a := vLb) (b := vUb)).image (continuous_quadHalf M)
  exact ⟨csInf_le hComp.bddBelow ⟨v, hv, rfl⟩, le_csSup hComp.bddAbove ⟨v, hv, rfl⟩⟩

theorem quadValLb_le_quadValUb {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {vLb vUb : Fin d → ℝ} (hv : vLb ≤ vUb) :
    quadValLb M vLb vUb ≤ quadValUb M vLb vUb :=
  let h := quadHalf_mem_Icc_quadVal M (Set.left_mem_Icc.mpr hv); h.1.trans h.2

private theorem isSymm_of_posSemidef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) : M.IsSymm := by
  ext i j; simpa using congr_fun (congr_fun hM.1 i) j

/-! ### Coordinate-block embedding helpers -/

/-- Image `Finset` of a coordinate block embedding `emb : Fin d ↪ Fin n`. -/
def bilevelEmbFinset {d n : ℕ} (emb : Fin d ↪ Fin n) : Finset (Fin n) :=
  Finset.univ.map emb

/-- Canonical subtype element in `bilevelEmbFinset emb` associated with `k : Fin d`. -/
def bilevelEmbSubtype {d n : ℕ} (emb : Fin d ↪ Fin n) (k : Fin d) : bilevelEmbFinset emb :=
  ⟨emb k, Finset.mem_map_of_mem emb (Finset.mem_univ k)⟩

/-- Pullback of `g : (Fin d → ℝ) → ℝ` along `bilevelEmbSubtype emb`. -/
def bilevelPullArgs {d n : ℕ} (emb : Fin d ↪ Fin n) (g : (Fin d → ℝ) → ℝ)
    (u : bilevelEmbFinset emb → ℝ) : ℝ :=
  g (fun k ↦ u (bilevelEmbSubtype emb k))

private theorem bijective_bilevelEmbSubtype {d n : ℕ} (emb : Fin d ↪ Fin n) :
    Function.Bijective (bilevelEmbSubtype emb) := by
  refine ⟨fun a b h ↦ emb.injective (Subtype.mk.inj h), ?_⟩
  rintro ⟨r, hr⟩; obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hr; exact ⟨k, rfl⟩

private theorem euclideanSeminorm_bilevelEmbFinset {d n : ℕ} (emb : Fin d ↪ Fin n)
    (u : bilevelEmbFinset emb → ℝ) :
    euclideanSeminorm (bilevelEmbFinset emb) u =
      euclideanSeminorm (Fin d) (fun k ↦ u (bilevelEmbSubtype emb k)) := by
  rw [euclideanSeminorm_eq_sqrt, euclideanSeminorm_eq_sqrt]; congr 1
  exact (Fintype.sum_bijective (bilevelEmbSubtype emb) (bijective_bilevelEmbSubtype emb)
    (fun k ↦ (u (bilevelEmbSubtype emb k)) ^ 2) (fun ℓ ↦ (u ℓ) ^ 2) (fun _ ↦ rfl)).symm

private theorem isLipschitzOnBox_bilevelPullArgs {d n m : ℕ} (emb : Fin d ↪ Fin n)
    {g : (Fin d → ℝ) → ℝ} {L : ℝ} {vLb vUb : Fin d → ℝ}
    (hLip : IsLipschitzOnBox g (euclideanSeminorm (Fin d)) L vLb vUb)
    {zLb zUb : Fin n ⊕ Fin m → ℝ}
    (hLb : ∀ k : Fin d, zLb (Sum.inl (emb k)) = vLb k)
    (hUb : ∀ k : Fin d, zUb (Sum.inl (emb k)) = vUb k) :
    IsLipschitzOnBox (bilevelPullArgs emb g) (euclideanSeminorm (bilevelEmbFinset emb)) L
      (projArgs (bilevelEmbFinset emb) zLb) (projArgs (bilevelEmbFinset emb) zUb) := by
  refine ⟨hLip.1, fun u hu w hw ↦ ?_⟩
  have hu' : (fun k ↦ u (bilevelEmbSubtype emb k)) ∈ Set.Icc vLb vUb :=
    ⟨fun k ↦ hLb k ▸ hu.1 (bilevelEmbSubtype emb k),
      fun k ↦ hUb k ▸ hu.2 (bilevelEmbSubtype emb k)⟩
  have hw' : (fun k ↦ w (bilevelEmbSubtype emb k)) ∈ Set.Icc vLb vUb :=
    ⟨fun k ↦ hLb k ▸ hw.1 (bilevelEmbSubtype emb k),
      fun k ↦ hUb k ▸ hw.2 (bilevelEmbSubtype emb k)⟩
  rw [euclideanSeminorm_bilevelEmbFinset emb (u - w)]
  exact hLip.2 _ hu' _ hw'

private theorem dotProduct_sum_finZero {n : ℕ} (u v : Fin n ⊕ Fin 0 → ℝ) :
    dotProduct u v = ∑ r : Fin n, u (Sum.inl r) * v (Sum.inl r) := by
  simp [dotProduct, Fintype.sum_sum_type]

/-! ### Direct 2-nonlinearity `MINLPData` embedding for linear-upper-level bilevel QPs -/

/-- Block index sum type `Fin nx ⊕ Fin ny ⊕ Fin 2` for `(x, y, η₁, η₂)`. -/
abbrev BilevelLinVarIdx (nx ny : ℕ) := Fin nx ⊕ Fin ny ⊕ Fin 2
/-- Block row index sum type `Fin mu ⊕ Fin ml ⊕ Fin 1` for `bilevelLinearMINLP`. -/
abbrev BilevelLinRowIdx (mu ml : ℕ) := Fin mu ⊕ Fin ml ⊕ Fin 1

/-- Order-preserving bijection `(Fin nx ⊕ Fin ny ⊕ Fin 2) ≃ Fin (nx + ny + 2)`. -/
def bilevelLinVarEquiv (nx ny : ℕ) : BilevelLinVarIdx nx ny ≃ Fin (nx + ny + 2) :=
  (((Equiv.sumAssoc (Fin nx) (Fin ny) (Fin 2)).symm.trans
    (finSumFinEquiv.sumCongr (Equiv.refl (Fin 2)))).trans finSumFinEquiv)

/-- Order-preserving bijection `(Fin mu ⊕ Fin ml ⊕ Fin 1) ≃ Fin (mu + ml + 1)`. -/
def bilevelLinRowEquiv (mu ml : ℕ) : BilevelLinRowIdx mu ml ≃ Fin (mu + ml + 1) :=
  (((Equiv.sumAssoc (Fin mu) (Fin ml) (Fin 1)).symm.trans
    (finSumFinEquiv.sumCongr (Equiv.refl (Fin 1)))).trans finSumFinEquiv)

/-- Coordinate embedding `Fin nx ↪ Fin (nx + ny + 2)` onto `{0, ..., nx - 1}`. -/
def bilevelLinEmbX (nx ny : ℕ) : Fin nx ↪ Fin (nx + ny + 2) :=
  ⟨fun i ↦ bilevelLinVarEquiv nx ny (Sum.inl i),
    fun _ _ h ↦ Sum.inl.inj ((bilevelLinVarEquiv nx ny).injective h)⟩
/-- Coordinate embedding `Fin ny ↪ Fin (nx + ny + 2)` onto `{nx, ..., nx + ny - 1}`. -/
def bilevelLinEmbY (nx ny : ℕ) : Fin ny ↪ Fin (nx + ny + 2) :=
  ⟨fun j ↦ bilevelLinVarEquiv nx ny (Sum.inr (Sum.inl j)),
    fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj ((bilevelLinVarEquiv nx ny).injective h))⟩

/-- Extracts the upper-level variable `x : Fin nx → ℝ` (`0 .. nx - 1`) from `z`. -/
def linExtractX {nx ny : ℕ} (z : Fin (nx + ny + 2) ⊕ Fin 0 → ℝ) : Fin nx → ℝ :=
  fun i ↦ z (Sum.inl (bilevelLinVarEquiv nx ny (Sum.inl i)))
/-- Extracts the lower-level variable `y : Fin ny → ℝ` (`nx .. nx + ny - 1`) from `z`. -/
def linExtractY {nx ny : ℕ} (z : Fin (nx + ny + 2) ⊕ Fin 0 → ℝ) : Fin ny → ℝ :=
  fun j ↦ z (Sum.inl (bilevelLinVarEquiv nx ny (Sum.inr (Sum.inl j))))
/-- Extracts the auxiliary variable `η₁ : ℝ` (`nx + ny`) from `z`. -/
def linExtractEta1 {nx ny : ℕ} (z : Fin (nx + ny + 2) ⊕ Fin 0 → ℝ) : ℝ :=
  z (Sum.inl (bilevelLinVarEquiv nx ny (Sum.inr (Sum.inr 0))))
/-- Extracts the auxiliary variable `η₂ : ℝ` (`nx + ny + 1`) from `z`. -/
def linExtractEta2 {nx ny : ℕ} (z : Fin (nx + ny + 2) ⊕ Fin 0 → ℝ) : ℝ :=
  z (Sum.inl (bilevelLinVarEquiv nx ny (Sum.inr (Sum.inr 1))))

/-- Packs `(x, y, η₁, η₂)` into `Fin (nx + ny + 2) ⊕ Fin 0 → ℝ`. -/
def linPack {nx ny : ℕ} (x : Fin nx → ℝ) (y : Fin ny → ℝ) (η₁ η₂ : ℝ) :
    Fin (nx + ny + 2) ⊕ Fin 0 → ℝ :=
  Sum.elim ((Sum.elim x (Sum.elim y ![η₁, η₂])) ∘ (bilevelLinVarEquiv nx ny).symm) Fin.elim0

/-- Canonical lift of `(x, y)` to `(x, y, φ(x), f(y))` for `bilevelLinearMINLP`. -/
noncomputable def linLift {nx ny mu ml : ℕ} (Q : BilevelQP nx ny mu ml)
    (x : Fin nx → ℝ) (y : Fin ny → ℝ) : Fin (nx + ny + 2) ⊕ Fin 0 → ℝ :=
  linPack x y (llOptVal Q x) (llObj Q.Gl Q.dl y)

@[simp, grind =] theorem linExtractX_linPack {nx ny : ℕ} (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (η₁ η₂ : ℝ) : linExtractX (linPack x y η₁ η₂) = x := by ext i; simp [linExtractX, linPack]
@[simp, grind =] theorem linExtractY_linPack {nx ny : ℕ} (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (η₁ η₂ : ℝ) : linExtractY (linPack x y η₁ η₂) = y := by ext j; simp [linExtractY, linPack]
@[simp, grind =] theorem linExtractEta1_linPack {nx ny : ℕ} (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (η₁ η₂ : ℝ) : linExtractEta1 (linPack x y η₁ η₂) = η₁ := by simp [linExtractEta1, linPack]
@[simp, grind =] theorem linExtractEta2_linPack {nx ny : ℕ} (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (η₁ η₂ : ℝ) : linExtractEta2 (linPack x y η₁ η₂) = η₂ := by simp [linExtractEta2, linPack]

theorem linPack_linExtract {nx ny : ℕ} (z : Fin (nx + ny + 2) ⊕ Fin 0 → ℝ) :
    linPack (linExtractX z) (linExtractY z) (linExtractEta1 z) (linExtractEta2 z) = z := by
  ext (r | k)
  · obtain ⟨b, rfl⟩ := (bilevelLinVarEquiv nx ny).surjective r
    rcases b with i | j | t
    · simp [linPack, linExtractX]
    · simp [linPack, linExtractY]
    · fin_cases t <;> simp [linPack, linExtractEta1, linExtractEta2]
  · exact Fin.elim0 k

/-- Explicit coordinate-index correspondence for `linExtractX`, `linExtractY`, `linExtractEta1`,
and `linExtractEta2` on `Fin (nx + ny + 2)`. -/
theorem linExtract_index_eq {nx ny : ℕ} (z : Fin (nx + ny + 2) ⊕ Fin 0 → ℝ) :
    (∀ i : Fin nx, linExtractX z i = z (Sum.inl ⟨i.1, by omega⟩)) ∧
    (∀ j : Fin ny, linExtractY z j = z (Sum.inl ⟨nx + j.1, by omega⟩)) ∧
    linExtractEta1 z = z (Sum.inl ⟨nx + ny, by omega⟩) ∧
    linExtractEta2 z = z (Sum.inl ⟨nx + ny + 1, by omega⟩) := by
  refine ⟨fun i ↦ congrArg (z ∘ Sum.inl) (Fin.ext ?_),
    fun j ↦ congrArg (z ∘ Sum.inl) (Fin.ext ?_),
    congrArg (z ∘ Sum.inl) (Fin.ext ?_),
    congrArg (z ∘ Sum.inl) (Fin.ext ?_)⟩ <;> simp [bilevelLinVarEquiv]

/-- Block constraint matrix entries for the negated linear bilevel inequalities
$-A x - B y \ge -a$, $-C x - D y \ge -b$, and $\eta_1 - \eta_2 \ge 0$. -/
def bilevelLinBlockMat {nx ny mu ml : ℕ} (Q : BilevelQP nx ny mu ml) :
    BilevelLinRowIdx mu ml → BilevelLinVarIdx nx ny → ℝ
  | Sum.inl k, Sum.inl i => -Q.A k i
  | Sum.inl k, Sum.inr (Sum.inl j) => -Q.B k j
  | Sum.inl _, Sum.inr (Sum.inr _) => 0
  | Sum.inr (Sum.inl k), Sum.inl i => -Q.C k i
  | Sum.inr (Sum.inl k), Sum.inr (Sum.inl j) => -Q.D k j
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 0
  | Sum.inr (Sum.inr _), Sum.inl _ => 0
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inr ⟨0, _⟩) => 1
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inr ⟨1, _⟩) => -1

/-- Block right-hand side vector `(-a, -b, 0)` for `bilevelLinearMINLP`. -/
def bilevelLinBlockRhs {nx ny mu ml : ℕ} (Q : BilevelQP nx ny mu ml) :
    BilevelLinRowIdx mu ml → ℝ
  | Sum.inl k => -Q.a k
  | Sum.inr (Sum.inl k) => -Q.b k
  | Sum.inr (Sum.inr _) => 0

/-- Direct `2`-nonlinearity `MINLPData` embedding of the single-level bilevel reformulation on
continuous variables `(x, y, η₁, η₂)` (`n = nx + ny + 2`, `m = 0`, `q = mu + ml + 1`, `p = 2`),
with nonlinearities $\varphi(x) = \eta_1$ and $f(y) = \eta_2$. -/
noncomputable def bilevelLinearMINLP {nx ny mu ml : ℕ} (Q : BilevelQP nx ny mu ml)
    (Lphi : ℝ) : MINLPData (nx + ny + 2) 0 (mu + ml + 1) 2 where
  c := linPack Q.cu Q.du 0 0
  A := Matrix.of fun r col ↦ match col with
    | Sum.inl c =>
      bilevelLinBlockMat Q ((bilevelLinRowEquiv mu ml).symm r) ((bilevelLinVarEquiv nx ny).symm c)
    | Sum.inr k => Fin.elim0 k
  b := fun r ↦ bilevelLinBlockRhs Q ((bilevelLinRowEquiv mu ml).symm r)
  xLb := linPack Q.xLb Q.yLb (llValLb Q) (llValLb Q)
  xUb := linPack Q.xUb Q.yUb (llValUb Q) (llValUb Q)
  argIndices
    | ⟨0, _⟩ => bilevelEmbFinset (bilevelLinEmbX nx ny)
    | ⟨1, _⟩ => bilevelEmbFinset (bilevelLinEmbY nx ny)
  rhsIndex
    | ⟨0, _⟩ => bilevelLinVarEquiv nx ny (Sum.inr (Sum.inr 0))
    | ⟨1, _⟩ => bilevelLinVarEquiv nx ny (Sum.inr (Sum.inr 1))
  nonlin
    | ⟨0, _⟩ => bilevelPullArgs (bilevelLinEmbX nx ny) (llOptVal Q)
    | ⟨1, _⟩ => bilevelPullArgs (bilevelLinEmbY nx ny) (llObj Q.Gl Q.dl)
  lipConst
    | ⟨0, _⟩ => Lphi
    | ⟨1, _⟩ => fastGradBound Q.Gl Q.dl Q.yLb Q.yUb

@[simp] private theorem bilevelLinEmbX_apply {nx ny : ℕ} (i : Fin nx) :
    bilevelLinEmbX nx ny i = bilevelLinVarEquiv nx ny (Sum.inl i) := rfl

@[simp] private theorem bilevelLinEmbY_apply {nx ny : ℕ} (j : Fin ny) :
    bilevelLinEmbY nx ny j = bilevelLinVarEquiv nx ny (Sum.inr (Sum.inl j)) := rfl

section BilevelLinearMINLP

variable {nx ny mu ml : ℕ}

private def linBlockTag : BilevelLinVarIdx nx ny → Fin 2
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr t) => t

private theorem linBlockTag_of_mem_insert (Q : BilevelQP nx ny mu ml) (Lphi : ℝ)
    (i : Fin 2) {r : Fin (nx + ny + 2)}
    (hr : r ∈ insert ((bilevelLinearMINLP Q Lphi).rhsIndex i)
      ((bilevelLinearMINLP Q Lphi).argIndices i)) :
    linBlockTag ((bilevelLinVarEquiv nx ny).symm r) = i := by
  fin_cases i <;>
    simp only [bilevelLinearMINLP, bilevelEmbFinset, Finset.mem_insert, Finset.mem_map,
      Finset.mem_univ, true_and] at hr <;>
    rcases hr with rfl | ⟨k, rfl⟩ <;>
    simp [linBlockTag]

private theorem rhsIndex_notMem_bilevelLinearMINLP (Q : BilevelQP nx ny mu ml) (Lphi : ℝ)
    (i : Fin 2) :
    (bilevelLinearMINLP Q Lphi).rhsIndex i ∉ (bilevelLinearMINLP Q Lphi).argIndices i := by
  fin_cases i <;>
    simp only [bilevelLinearMINLP, bilevelEmbFinset, Finset.mem_map, Finset.mem_univ, true_and] <;>
    rintro ⟨k, hk⟩
  · exact nomatch (bilevelLinVarEquiv nx ny).injective hk
  · exact nomatch (bilevelLinVarEquiv nx ny).injective hk

/-- Unconditional pairwise disjointness of the combined nonlinear variable index sets in
`bilevelLinearMINLP`. -/
theorem hasDisjointNonlinearIndices_bilevelLinearMINLP (Q : BilevelQP nx ny mu ml) (Lphi : ℝ) :
    HasDisjointNonlinearIndices (bilevelLinearMINLP Q Lphi) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro r hri hrj
  exact hij ((linBlockTag_of_mem_insert Q Lphi i hri).symm.trans
    (linBlockTag_of_mem_insert Q Lphi j hrj))

private theorem linPack_le_iff {x₁ x₂ : Fin nx → ℝ} {y₁ y₂ : Fin ny → ℝ}
    {η₁ η₁' η₂ η₂' : ℝ} :
    linPack x₁ y₁ η₁ η₂ ≤ linPack x₂ y₂ η₁' η₂' ↔
      x₁ ≤ x₂ ∧ y₁ ≤ y₂ ∧ η₁ ≤ η₁' ∧ η₂ ≤ η₂' := by
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, ?_, ?_⟩
    · simpa [linPack] using h (Sum.inl (bilevelLinVarEquiv nx ny (Sum.inl i)))
    · simpa [linPack] using h (Sum.inl (bilevelLinVarEquiv nx ny (Sum.inr (Sum.inl j))))
    · simpa [linPack] using h (Sum.inl (bilevelLinVarEquiv nx ny (Sum.inr (Sum.inr 0))))
    · simpa [linPack] using h (Sum.inl (bilevelLinVarEquiv nx ny (Sum.inr (Sum.inr 1))))
  · rintro ⟨hx, hy, h1, h2⟩ (r | k)
    · obtain ⟨b, rfl⟩ := (bilevelLinVarEquiv nx ny).surjective r
      rcases b with i | j | t
      · simpa [linPack] using hx i
      · simpa [linPack] using hy j
      · fin_cases t
        · simpa [linPack] using h1
        · simpa [linPack] using h2
    · exact Fin.elim0 k

/-- Standing MINLP well-formedness for `bilevelLinearMINLP Q Lphi` with Euclidean seminorms under
`IsWellPosedBilevelQP Q` and a valid box Lipschitz constant `Lphi` for `llOptVal Q`. -/
theorem isWellFormedMINLP_bilevelLinearMINLP {Q : BilevelQP nx ny mu ml} {Lphi : ℝ}
    (hQ : IsWellPosedBilevelQP Q)
    (hLipPhi : IsLipschitzOnBox (llOptVal Q) (euclideanSeminorm (Fin nx)) Lphi Q.xLb Q.xUb) :
    IsWellFormedMINLP (bilevelLinearMINLP Q Lphi)
      (fun i ↦ euclideanSeminorm ((bilevelLinearMINLP Q Lphi).argIndices i)) := by
  rcases hQ with ⟨_, _, hGl, hxLe, hyLe⟩
  refine ⟨?_, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k,
    rhsIndex_notMem_bilevelLinearMINLP Q Lphi,
    fun _ ↦ isMonotoneSeminorm_euclideanSeminorm _, fun i ↦ ?_⟩
  · change linPack Q.xLb Q.yLb (llValLb Q) (llValLb Q) ≤
      linPack Q.xUb Q.yUb (llValUb Q) (llValUb Q)
    exact linPack_le_iff.mpr ⟨hxLe, hyLe, llValLb_le_llValUb hyLe, llValLb_le_llValUb hyLe⟩
  · fin_cases i <;> dsimp only [bilevelLinearMINLP]
    · exact isLipschitzOnBox_bilevelPullArgs (bilevelLinEmbX nx ny) hLipPhi
        (fun k ↦ by simp [linPack]) (fun k ↦ by simp [linPack])
    · exact isLipschitzOnBox_bilevelPullArgs (bilevelLinEmbY nx ny)
        (isLipschitzOnBox_llObj hGl Q.dl hyLe)
        (fun k ↦ by simp [linPack]) (fun k ↦ by simp [linPack])

/-- Under `IsWellPosedBilevelQP Q` and `HasNonemptyLLPolyhedra Q`, there exists `Lphi > 0` such
that `bilevelLinearMINLP Q Lphi` satisfies `IsWellFormedMINLP` with Euclidean seminorms. -/
theorem exists_isWellFormedMINLP_bilevelLinearMINLP {Q : BilevelQP nx ny mu ml}
    (hQ : IsWellPosedBilevelQP Q) (hLL : HasNonemptyLLPolyhedra Q) :
    ∃ Lphi > 0,
      IsLipschitzOnBox (llOptVal Q) (euclideanSeminorm (Fin nx)) Lphi Q.xLb Q.xUb ∧
      IsWellFormedMINLP (bilevelLinearMINLP Q Lphi)
        (fun i ↦ euclideanSeminorm ((bilevelLinearMINLP Q Lphi).argIndices i)) := by
  obtain ⟨Lphi, hPos, hLipPhi⟩ := exists_isLipschitzOnBox_llOptVal hLL hQ.2.2.1
  exact ⟨Lphi, hPos, hLipPhi, isWellFormedMINLP_bilevelLinearMINLP hQ hLipPhi⟩

private theorem linBlockRow_sum (Q : BilevelQP nx ny mu ml)
    (v : BilevelLinVarIdx nx ny → ℝ) (rb : BilevelLinRowIdx mu ml) :
    (∑ cb : BilevelLinVarIdx nx ny, bilevelLinBlockMat Q rb cb * v cb) =
      match rb with
      | Sum.inl k => -((Q.A *ᵥ fun i ↦ v (Sum.inl i)) k +
          (Q.B *ᵥ fun j ↦ v (Sum.inr (Sum.inl j))) k)
      | Sum.inr (Sum.inl k) => -((Q.C *ᵥ fun i ↦ v (Sum.inl i)) k +
          (Q.D *ᵥ fun j ↦ v (Sum.inr (Sum.inl j))) k)
      | Sum.inr (Sum.inr _) => v (Sum.inr (Sum.inr 0)) - v (Sum.inr (Sum.inr 1)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_two]
  rcases rb with k | k | t
  · simp only [bilevelLinBlockMat, mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib, zero_mul,
      add_zero]; ring
  · simp only [bilevelLinBlockMat, mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib, zero_mul,
      add_zero]; ring
  · simp only [bilevelLinBlockMat, zero_mul, Finset.sum_const_zero, zero_add, one_mul, neg_one_mul]
    ring

private theorem linIneq_bilevelLinearMINLP_iff (Q : BilevelQP nx ny mu ml) (Lphi : ℝ)
    (z : Fin (nx + ny + 2) ⊕ Fin 0 → ℝ) :
    (bilevelLinearMINLP Q Lphi).b ≤ (bilevelLinearMINLP Q Lphi).A *ᵥ z ↔
      Q.A *ᵥ linExtractX z + Q.B *ᵥ linExtractY z ≤ Q.a ∧
      Q.C *ᵥ linExtractX z + Q.D *ᵥ linExtractY z ≤ Q.b ∧
      linExtractEta2 z - linExtractEta1 z ≤ 0 := by
  have hRow (rb : BilevelLinRowIdx mu ml) :
      ((bilevelLinearMINLP Q Lphi).A *ᵥ z) (bilevelLinRowEquiv mu ml rb) =
        ∑ cb : BilevelLinVarIdx nx ny,
          bilevelLinBlockMat Q rb cb * z (Sum.inl (bilevelLinVarEquiv nx ny cb)) := by
    change dotProduct _ z = _; rw [dotProduct_sum_finZero]
    exact (Fintype.sum_equiv (bilevelLinVarEquiv nx ny) _ _ fun cb ↦ by
      simp [bilevelLinearMINLP]).symm
  constructor
  · intro h
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, ?_⟩
    · have hk := h (bilevelLinRowEquiv mu ml (Sum.inl k))
      rw [hRow, linBlockRow_sum] at hk
      simp only [bilevelLinearMINLP, Equiv.symm_apply_apply, bilevelLinBlockRhs] at hk
      change -Q.a k ≤ -((Q.A *ᵥ linExtractX z) k + (Q.B *ᵥ linExtractY z) k) at hk
      change (Q.A *ᵥ linExtractX z) k + (Q.B *ᵥ linExtractY z) k ≤ Q.a k; linarith
    · have hk := h (bilevelLinRowEquiv mu ml (Sum.inr (Sum.inl k)))
      rw [hRow, linBlockRow_sum] at hk
      simp only [bilevelLinearMINLP, Equiv.symm_apply_apply, bilevelLinBlockRhs] at hk
      change -Q.b k ≤ -((Q.C *ᵥ linExtractX z) k + (Q.D *ᵥ linExtractY z) k) at hk
      change (Q.C *ᵥ linExtractX z) k + (Q.D *ᵥ linExtractY z) k ≤ Q.b k; linarith
    · have h0 := h (bilevelLinRowEquiv mu ml (Sum.inr (Sum.inr 0)))
      rw [hRow, linBlockRow_sum] at h0
      simp only [bilevelLinearMINLP, Equiv.symm_apply_apply, bilevelLinBlockRhs] at h0
      change 0 ≤ linExtractEta1 z - linExtractEta2 z at h0; linarith
  · rintro ⟨hAB, hCD, hEta⟩ r
    obtain ⟨k | k | t, rfl⟩ := (bilevelLinRowEquiv mu ml).surjective r <;>
      rw [hRow, linBlockRow_sum]
    · have hk : (Q.A *ᵥ linExtractX z) k + (Q.B *ᵥ linExtractY z) k ≤ Q.a k := hAB k
      simp only [bilevelLinearMINLP, Equiv.symm_apply_apply, bilevelLinBlockRhs]
      change -Q.a k ≤ -((Q.A *ᵥ linExtractX z) k + (Q.B *ᵥ linExtractY z) k); linarith
    · have hk : (Q.C *ᵥ linExtractX z) k + (Q.D *ᵥ linExtractY z) k ≤ Q.b k := hCD k
      simp only [bilevelLinearMINLP, Equiv.symm_apply_apply, bilevelLinBlockRhs]
      change -Q.b k ≤ -((Q.C *ᵥ linExtractX z) k + (Q.D *ᵥ linExtractY z) k); linarith
    · simp only [bilevelLinearMINLP, Equiv.symm_apply_apply, bilevelLinBlockRhs]
      change 0 ≤ linExtractEta1 z - linExtractEta2 z; linarith

/-- Objective evaluation identity for `bilevelLinearMINLP`: `cᵀ z = c_uᵀ x + d_uᵀ y`. -/
theorem dotProduct_c_bilevelLinearMINLP (Q : BilevelQP nx ny mu ml) (Lphi : ℝ)
    (z : Fin (nx + ny + 2) ⊕ Fin 0 → ℝ) :
    dotProduct (bilevelLinearMINLP Q Lphi).c z =
      dotProduct Q.cu (linExtractX z) + dotProduct Q.du (linExtractY z) := by
  rw [dotProduct_sum_finZero]
  have hSum : (∑ c : Fin (nx + ny + 2),
      (bilevelLinearMINLP Q Lphi).c (Sum.inl c) * z (Sum.inl c)) =
      ∑ cb : BilevelLinVarIdx nx ny,
        (bilevelLinearMINLP Q Lphi).c (Sum.inl (bilevelLinVarEquiv nx ny cb)) *
          z (Sum.inl (bilevelLinVarEquiv nx ny cb)) :=
    (Fintype.sum_equiv (bilevelLinVarEquiv nx ny) _ _ fun _ ↦ rfl).symm
  rw [hSum, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp [bilevelLinearMINLP, linPack, dotProduct, linExtractX, linExtractY]

/-- When $H_{\mathrm{u}} = 0$ and $G_{\mathrm{u}} = 0$, the linear MINLP objective coincides
identically with `ulObj Q`. -/
theorem dotProduct_c_bilevelLinearMINLP_eq_ulObj {Q : BilevelQP nx ny mu ml}
    (hHu : Q.Hu = 0) (hGu : Q.Gu = 0) (Lphi : ℝ) (z : Fin (nx + ny + 2) ⊕ Fin 0 → ℝ) :
    dotProduct (bilevelLinearMINLP Q Lphi).c z = ulObj Q (linExtractX z) (linExtractY z) := by
  rw [dotProduct_c_bilevelLinearMINLP, ulObj_apply, hHu, hGu]; simp [add_comm]

/-- Exact feasibility equivalence between `bilevelLinearMINLP Q Lphi` and
`IsAuxSingleLevelFeasible`. -/
theorem isFeasible_bilevelLinearMINLP_iff (Q : BilevelQP nx ny mu ml) (Lphi : ℝ)
    (z : Fin (nx + ny + 2) ⊕ Fin 0 → ℝ) :
    IsFeasible (bilevelLinearMINLP Q Lphi) z ↔
      IsAuxSingleLevelFeasible Q (linExtractX z) (linExtractY z)
        (linExtractEta1 z) (linExtractEta2 z) := by
  have hNonlin : (∀ i : Fin 2,
      (bilevelLinearMINLP Q Lphi).nonlin i
        (projArgs ((bilevelLinearMINLP Q Lphi).argIndices i) z) =
        projRhs ((bilevelLinearMINLP Q Lphi).rhsIndex i) z) ↔
      llOptVal Q (linExtractX z) = linExtractEta1 z ∧
      llObj Q.Gl Q.dl (linExtractY z) = linExtractEta2 z := by rw [Fin.forall_fin_two]; rfl
  rw [isFeasible_iff, isLinMixedIntFeasible_iff, linIneq_bilevelLinearMINLP_iff, hNonlin,
    isAuxSingleLevelFeasible_iff]
  constructor
  · rintro ⟨⟨⟨hAB, hCD, hEta⟩, hLb, hUb, _⟩, hPhi, hF⟩
    rw [← linPack_linExtract z] at hLb hUb
    have hLb' := linPack_le_iff.mp hLb; have hUb' := linPack_le_iff.mp hUb
    exact ⟨hAB, hCD, hLb'.1, hUb'.1, hLb'.2.1, hUb'.2.1, hEta, hPhi, hF⟩
  · rintro ⟨hAB, hCD, hx1, hx2, hy1, hy2, hEta, hPhi, hF⟩
    have hLeOpt : linExtractEta1 z ≤ linExtractEta2 z := by
      rw [← hPhi, ← hF]; exact llOptVal_le_of_mem ⟨hCD, hy1, hy2⟩
    have hEtaEq : linExtractEta1 z = linExtractEta2 z := by linarith
    have hValBounds := llObj_mem_Icc_llVal Q ⟨hy1, hy2⟩; rw [hF] at hValBounds
    have hBounds : (bilevelLinearMINLP Q Lphi).xLb ≤ z ∧ z ≤ (bilevelLinearMINLP Q Lphi).xUb := by
      rw [← linPack_linExtract z]
      exact ⟨linPack_le_iff.mpr ⟨hx1, hy1, hEtaEq ▸ hValBounds.1, hValBounds.1⟩,
        linPack_le_iff.mpr ⟨hx2, hy2, hEtaEq ▸ hValBounds.2, hValBounds.2⟩⟩
    exact ⟨⟨⟨hAB, hCD, hEta⟩, hBounds.1, hBounds.2, fun k ↦ Fin.elim0 k⟩, hPhi, hF⟩

/-- Exact characterization of `bilevelLinearMINLP` feasibility in terms of `IsBilevelFeasible`. -/
theorem isFeasible_bilevelLinearMINLP_iff_bilevel (Q : BilevelQP nx ny mu ml) (Lphi : ℝ)
    (z : Fin (nx + ny + 2) ⊕ Fin 0 → ℝ) :
    IsFeasible (bilevelLinearMINLP Q Lphi) z ↔
      IsBilevelFeasible Q (linExtractX z) (linExtractY z) ∧
      linExtractEta1 z = llOptVal Q (linExtractX z) ∧
      linExtractEta2 z = llObj Q.Gl Q.dl (linExtractY z) := by
  rw [isFeasible_bilevelLinearMINLP_iff, isAuxSingleLevelFeasible_iff_bilevel]

theorem isFeasible_bilevelLinearMINLP_linLift_iff (Q : BilevelQP nx ny mu ml) (Lphi : ℝ)
    (x : Fin nx → ℝ) (y : Fin ny → ℝ) :
    IsFeasible (bilevelLinearMINLP Q Lphi) (linLift Q x y) ↔ IsBilevelFeasible Q x y := by
  rw [isFeasible_bilevelLinearMINLP_iff_bilevel]; simp [linLift]

theorem exists_isFeasible_bilevelLinearMINLP_iff (Q : BilevelQP nx ny mu ml) (Lphi : ℝ) :
    (∃ z, IsFeasible (bilevelLinearMINLP Q Lphi) z) ↔ ∃ x y, IsBilevelFeasible Q x y :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨linExtractX z, linExtractY z,
      ((isFeasible_bilevelLinearMINLP_iff_bilevel Q Lphi z).mp hz).1⟩,
    fun ⟨x, y, hxy⟩ ↦ ⟨linLift Q x y,
      (isFeasible_bilevelLinearMINLP_linLift_iff Q Lphi x y).mpr hxy⟩⟩

/-- Exact global optimality equivalence between `bilevelLinearMINLP` and `IsBilevelOptimal` when
$H_{\mathrm{u}} = 0$ and $G_{\mathrm{u}} = 0$. -/
theorem isGlobalOptimal_bilevelLinearMINLP_iff {Q : BilevelQP nx ny mu ml}
    (hHu : Q.Hu = 0) (hGu : Q.Gu = 0) (Lphi : ℝ) (z : Fin (nx + ny + 2) ⊕ Fin 0 → ℝ) :
    IsGlobalOptimal (bilevelLinearMINLP Q Lphi) z ↔
      IsBilevelOptimal Q (linExtractX z) (linExtractY z) ∧
      linExtractEta1 z = llOptVal Q (linExtractX z) ∧
      linExtractEta2 z = llObj Q.Gl Q.dl (linExtractY z) := by
  rw [← isAuxSingleLevelOptimal_iff_bilevel, isGlobalOptimal_iff, isAuxSingleLevelOptimal_iff,
    isFeasible_bilevelLinearMINLP_iff]
  refine and_congr_right fun _ ↦ ⟨fun hOpt x' y' η₁' η₂' hAux ↦ ?_, fun hOpt z' hz' ↦ ?_⟩
  · let z' := linPack x' y' η₁' η₂'
    have hz' : IsFeasible (bilevelLinearMINLP Q Lphi) z' := by
      rw [isFeasible_bilevelLinearMINLP_iff]; simpa [z'] using hAux
    have hCmp := hOpt z' hz'
    rwa [dotProduct_c_bilevelLinearMINLP_eq_ulObj hHu hGu,
      dotProduct_c_bilevelLinearMINLP_eq_ulObj hHu hGu,
      linExtractX_linPack, linExtractY_linPack] at hCmp
  · rw [dotProduct_c_bilevelLinearMINLP_eq_ulObj hHu hGu,
      dotProduct_c_bilevelLinearMINLP_eq_ulObj hHu hGu]
    exact hOpt _ _ _ _ ((isFeasible_bilevelLinearMINLP_iff Q Lphi z').mp hz')

theorem isGlobalOptimal_bilevelLinearMINLP_linLift_iff {Q : BilevelQP nx ny mu ml}
    (hHu : Q.Hu = 0) (hGu : Q.Gu = 0) (Lphi : ℝ) (x : Fin nx → ℝ) (y : Fin ny → ℝ) :
    IsGlobalOptimal (bilevelLinearMINLP Q Lphi) (linLift Q x y) ↔ IsBilevelOptimal Q x y := by
  rw [isGlobalOptimal_bilevelLinearMINLP_iff hHu hGu]; simp [linLift]

end BilevelLinearMINLP

/-! ### General 4-nonlinearity `MINLPData` embedding for arbitrary convex-quadratic bilevel QPs -/

/-- Block variable sum type `BilevelLinVarIdx nx ny ⊕ BilevelLinVarIdx nx ny` pairing
`(x, y, η₁, η₂)` with `(x', y', η_x, η_y)`. -/
abbrev BilevelGenVarIdx (nx ny : ℕ) := BilevelLinVarIdx nx ny ⊕ BilevelLinVarIdx nx ny

/-- Block row sum type pairing the `mu + ml + 1` bilevel rows with `2 * nx + 2 * ny` copy-equality
rows `x' = x` and `y' = y`. -/
abbrev BilevelGenRowIdx (mu ml nx ny : ℕ) :=
  BilevelLinRowIdx mu ml ⊕ (Fin nx ⊕ Fin nx) ⊕ (Fin ny ⊕ Fin ny)

/-- Bijection `BilevelGenVarIdx nx ny ≃ Fin (2 * nx + 2 * ny + 4)`. -/
def bilevelGenVarEquiv (nx ny : ℕ) : BilevelGenVarIdx nx ny ≃ Fin (2 * nx + 2 * ny + 4) :=
  (((bilevelLinVarEquiv nx ny).sumCongr (bilevelLinVarEquiv nx ny)).trans
    finSumFinEquiv).trans (finCongr (by omega))

/-- Bijection `BilevelGenRowIdx mu ml nx ny ≃ Fin (mu + ml + 1 + 2 * nx + 2 * ny)`. -/
def bilevelGenRowEquiv (mu ml nx ny : ℕ) :
    BilevelGenRowIdx mu ml nx ny ≃ Fin (mu + ml + 1 + 2 * nx + 2 * ny) :=
  (((bilevelLinRowEquiv mu ml).sumCongr
    ((finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv)).trans
    finSumFinEquiv).trans (finCongr (by omega))

/-- Coordinate embedding `Fin nx ↪ Fin (2 * nx + 2 * ny + 4)` for `x`. -/
def bilevelGenEmbX (nx ny : ℕ) : Fin nx ↪ Fin (2 * nx + 2 * ny + 4) :=
  ⟨fun i ↦ bilevelGenVarEquiv nx ny (Sum.inl (Sum.inl i)),
    fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj ((bilevelGenVarEquiv nx ny).injective h))⟩

/-- Coordinate embedding `Fin ny ↪ Fin (2 * nx + 2 * ny + 4)` for `y`. -/
def bilevelGenEmbY (nx ny : ℕ) : Fin ny ↪ Fin (2 * nx + 2 * ny + 4) :=
  ⟨fun j ↦ bilevelGenVarEquiv nx ny (Sum.inl (Sum.inr (Sum.inl j))),
    fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj (Sum.inl.inj ((bilevelGenVarEquiv nx ny).injective h)))⟩

/-- Coordinate embedding `Fin nx ↪ Fin (2 * nx + 2 * ny + 4)` for `x'`. -/
def bilevelGenEmbXCopy (nx ny : ℕ) : Fin nx ↪ Fin (2 * nx + 2 * ny + 4) :=
  ⟨fun i ↦ bilevelGenVarEquiv nx ny (Sum.inr (Sum.inl i)),
    fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj ((bilevelGenVarEquiv nx ny).injective h))⟩

/-- Coordinate embedding `Fin ny ↪ Fin (2 * nx + 2 * ny + 4)` for `y'`. -/
def bilevelGenEmbYCopy (nx ny : ℕ) : Fin ny ↪ Fin (2 * nx + 2 * ny + 4) :=
  ⟨fun j ↦ bilevelGenVarEquiv nx ny (Sum.inr (Sum.inr (Sum.inl j))),
    fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj (Sum.inr.inj ((bilevelGenVarEquiv nx ny).injective h)))⟩

@[simp] private theorem bilevelGenEmbX_apply {nx ny : ℕ} (i : Fin nx) :
    bilevelGenEmbX nx ny i = bilevelGenVarEquiv nx ny (Sum.inl (Sum.inl i)) := rfl
@[simp] private theorem bilevelGenEmbY_apply {nx ny : ℕ} (j : Fin ny) :
    bilevelGenEmbY nx ny j = bilevelGenVarEquiv nx ny (Sum.inl (Sum.inr (Sum.inl j))) := rfl
@[simp] private theorem bilevelGenEmbXCopy_apply {nx ny : ℕ} (i : Fin nx) :
    bilevelGenEmbXCopy nx ny i = bilevelGenVarEquiv nx ny (Sum.inr (Sum.inl i)) := rfl
@[simp] private theorem bilevelGenEmbYCopy_apply {nx ny : ℕ} (j : Fin ny) :
    bilevelGenEmbYCopy nx ny j = bilevelGenVarEquiv nx ny (Sum.inr (Sum.inr (Sum.inl j))) := rfl

/-- Extracts `x : Fin nx → ℝ` from a vector of `bilevelGeneralMINLP`. -/
def genExtractX {nx ny : ℕ} (z : Fin (2 * nx + 2 * ny + 4) ⊕ Fin 0 → ℝ) : Fin nx → ℝ :=
  fun i ↦ z (Sum.inl (bilevelGenVarEquiv nx ny (Sum.inl (Sum.inl i))))
/-- Extracts `y : Fin ny → ℝ` from a vector of `bilevelGeneralMINLP`. -/
def genExtractY {nx ny : ℕ} (z : Fin (2 * nx + 2 * ny + 4) ⊕ Fin 0 → ℝ) : Fin ny → ℝ :=
  fun j ↦ z (Sum.inl (bilevelGenVarEquiv nx ny (Sum.inl (Sum.inr (Sum.inl j)))))
/-- Extracts the copy variable `x' : Fin nx → ℝ` from a vector of `bilevelGeneralMINLP`. -/
def genExtractXCopy {nx ny : ℕ} (z : Fin (2 * nx + 2 * ny + 4) ⊕ Fin 0 → ℝ) : Fin nx → ℝ :=
  fun i ↦ z (Sum.inl (bilevelGenVarEquiv nx ny (Sum.inr (Sum.inl i))))
/-- Extracts the copy variable `y' : Fin ny → ℝ` from a vector of `bilevelGeneralMINLP`. -/
def genExtractYCopy {nx ny : ℕ} (z : Fin (2 * nx + 2 * ny + 4) ⊕ Fin 0 → ℝ) : Fin ny → ℝ :=
  fun j ↦ z (Sum.inl (bilevelGenVarEquiv nx ny (Sum.inr (Sum.inr (Sum.inl j)))))
/-- Extracts `η₁ : ℝ` from a vector of `bilevelGeneralMINLP`. -/
def genExtractEta1 {nx ny : ℕ} (z : Fin (2 * nx + 2 * ny + 4) ⊕ Fin 0 → ℝ) : ℝ :=
  z (Sum.inl (bilevelGenVarEquiv nx ny (Sum.inl (Sum.inr (Sum.inr 0)))))
/-- Extracts `η₂ : ℝ` from a vector of `bilevelGeneralMINLP`. -/
def genExtractEta2 {nx ny : ℕ} (z : Fin (2 * nx + 2 * ny + 4) ⊕ Fin 0 → ℝ) : ℝ :=
  z (Sum.inl (bilevelGenVarEquiv nx ny (Sum.inl (Sum.inr (Sum.inr 1)))))
/-- Extracts `η_x : ℝ` from a vector of `bilevelGeneralMINLP`. -/
def genExtractEtaX {nx ny : ℕ} (z : Fin (2 * nx + 2 * ny + 4) ⊕ Fin 0 → ℝ) : ℝ :=
  z (Sum.inl (bilevelGenVarEquiv nx ny (Sum.inr (Sum.inr (Sum.inr 0)))))
/-- Extracts `η_y : ℝ` from a vector of `bilevelGeneralMINLP`. -/
def genExtractEtaY {nx ny : ℕ} (z : Fin (2 * nx + 2 * ny + 4) ⊕ Fin 0 → ℝ) : ℝ :=
  z (Sum.inl (bilevelGenVarEquiv nx ny (Sum.inr (Sum.inr (Sum.inr 1)))))

/-- Packs `(x, y, x', y', η₁, η₂, η_x, η_y)` into `Fin (2 * nx + 2 * ny + 4) ⊕ Fin 0 → ℝ`. -/
def genPack {nx ny : ℕ} (x : Fin nx → ℝ) (y : Fin ny → ℝ) (x' : Fin nx → ℝ) (y' : Fin ny → ℝ)
    (η₁ η₂ ηx ηy : ℝ) : Fin (2 * nx + 2 * ny + 4) ⊕ Fin 0 → ℝ :=
  Sum.elim
    ((Sum.elim (Sum.elim x (Sum.elim y ![η₁, η₂])) (Sum.elim x' (Sum.elim y' ![ηx, ηy]))) ∘
      (bilevelGenVarEquiv nx ny).symm)
    Fin.elim0

/-- Canonical lift of `(x, y)` to
`(x, y, x, y, φ(x), f(y), (1/2) xᵀ H_u x, (1/2) yᵀ G_u y)` for `bilevelGeneralMINLP`. -/
noncomputable def genLift {nx ny mu ml : ℕ} (Q : BilevelQP nx ny mu ml)
    (x : Fin nx → ℝ) (y : Fin ny → ℝ) : Fin (2 * nx + 2 * ny + 4) ⊕ Fin 0 → ℝ :=
  genPack x y x y (llOptVal Q x) (llObj Q.Gl Q.dl y) (quadHalf Q.Hu x) (quadHalf Q.Gu y)

@[simp, grind =] theorem genExtractX_genPack {nx ny : ℕ} (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (x' : Fin nx → ℝ) (y' : Fin ny → ℝ) (η₁ η₂ ηx ηy : ℝ) :
    genExtractX (genPack x y x' y' η₁ η₂ ηx ηy) = x := by ext i; simp [genExtractX, genPack]
@[simp, grind =] theorem genExtractY_genPack {nx ny : ℕ} (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (x' : Fin nx → ℝ) (y' : Fin ny → ℝ) (η₁ η₂ ηx ηy : ℝ) :
    genExtractY (genPack x y x' y' η₁ η₂ ηx ηy) = y := by ext j; simp [genExtractY, genPack]
@[simp, grind =] theorem genExtractXCopy_genPack {nx ny : ℕ} (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (x' : Fin nx → ℝ) (y' : Fin ny → ℝ) (η₁ η₂ ηx ηy : ℝ) :
    genExtractXCopy (genPack x y x' y' η₁ η₂ ηx ηy) = x' := by
  ext i; simp [genExtractXCopy, genPack]
@[simp, grind =] theorem genExtractYCopy_genPack {nx ny : ℕ} (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (x' : Fin nx → ℝ) (y' : Fin ny → ℝ) (η₁ η₂ ηx ηy : ℝ) :
    genExtractYCopy (genPack x y x' y' η₁ η₂ ηx ηy) = y' := by
  ext j; simp [genExtractYCopy, genPack]
@[simp, grind =] theorem genExtractEta1_genPack {nx ny : ℕ} (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (x' : Fin nx → ℝ) (y' : Fin ny → ℝ) (η₁ η₂ ηx ηy : ℝ) :
    genExtractEta1 (genPack x y x' y' η₁ η₂ ηx ηy) = η₁ := by simp [genExtractEta1, genPack]
@[simp, grind =] theorem genExtractEta2_genPack {nx ny : ℕ} (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (x' : Fin nx → ℝ) (y' : Fin ny → ℝ) (η₁ η₂ ηx ηy : ℝ) :
    genExtractEta2 (genPack x y x' y' η₁ η₂ ηx ηy) = η₂ := by simp [genExtractEta2, genPack]
@[simp, grind =] theorem genExtractEtaX_genPack {nx ny : ℕ} (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (x' : Fin nx → ℝ) (y' : Fin ny → ℝ) (η₁ η₂ ηx ηy : ℝ) :
    genExtractEtaX (genPack x y x' y' η₁ η₂ ηx ηy) = ηx := by simp [genExtractEtaX, genPack]
@[simp, grind =] theorem genExtractEtaY_genPack {nx ny : ℕ} (x : Fin nx → ℝ) (y : Fin ny → ℝ)
    (x' : Fin nx → ℝ) (y' : Fin ny → ℝ) (η₁ η₂ ηx ηy : ℝ) :
    genExtractEtaY (genPack x y x' y' η₁ η₂ ηx ηy) = ηy := by simp [genExtractEtaY, genPack]

theorem genPack_genExtract {nx ny : ℕ} (z : Fin (2 * nx + 2 * ny + 4) ⊕ Fin 0 → ℝ) :
    genPack (genExtractX z) (genExtractY z) (genExtractXCopy z) (genExtractYCopy z)
      (genExtractEta1 z) (genExtractEta2 z) (genExtractEtaX z) (genExtractEtaY z) = z := by
  ext (r | k)
  · obtain ⟨(i | j | t) | (i | j | t), rfl⟩ := (bilevelGenVarEquiv nx ny).surjective r
    · simp [genPack, genExtractX]
    · simp [genPack, genExtractY]
    · fin_cases t <;> simp [genPack, genExtractEta1, genExtractEta2]
    · simp [genPack, genExtractXCopy]
    · simp [genPack, genExtractYCopy]
    · fin_cases t <;> simp [genPack, genExtractEtaX, genExtractEtaY]
  · exact Fin.elim0 k

/-- Block constraint matrix entries for `bilevelGeneralMINLP`. -/
def bilevelGenBlockMat {nx ny mu ml : ℕ} (Q : BilevelQP nx ny mu ml) :
    BilevelGenRowIdx mu ml nx ny → BilevelGenVarIdx nx ny → ℝ
  | Sum.inl rLin, Sum.inl cb => bilevelLinBlockMat Q rLin cb
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr (Sum.inl (Sum.inl i)), Sum.inl (Sum.inl i') => if i' = i then -1 else 0
  | Sum.inr (Sum.inl (Sum.inl i)), Sum.inr (Sum.inl i') => if i' = i then 1 else 0
  | Sum.inr (Sum.inl (Sum.inl _)), _ => 0
  | Sum.inr (Sum.inl (Sum.inr i)), Sum.inl (Sum.inl i') => if i' = i then 1 else 0
  | Sum.inr (Sum.inl (Sum.inr i)), Sum.inr (Sum.inl i') => if i' = i then -1 else 0
  | Sum.inr (Sum.inl (Sum.inr _)), _ => 0
  | Sum.inr (Sum.inr (Sum.inl j)), Sum.inl (Sum.inr (Sum.inl j')) => if j' = j then -1 else 0
  | Sum.inr (Sum.inr (Sum.inl j)), Sum.inr (Sum.inr (Sum.inl j')) => if j' = j then 1 else 0
  | Sum.inr (Sum.inr (Sum.inl _)), _ => 0
  | Sum.inr (Sum.inr (Sum.inr j)), Sum.inl (Sum.inr (Sum.inl j')) => if j' = j then 1 else 0
  | Sum.inr (Sum.inr (Sum.inr j)), Sum.inr (Sum.inr (Sum.inl j')) => if j' = j then -1 else 0
  | Sum.inr (Sum.inr (Sum.inr _)), _ => 0

/-- Block right-hand side vector for `bilevelGeneralMINLP`. -/
def bilevelGenBlockRhs {nx ny mu ml : ℕ} (Q : BilevelQP nx ny mu ml) :
    BilevelGenRowIdx mu ml nx ny → ℝ
  | Sum.inl rLin => bilevelLinBlockRhs Q rLin
  | Sum.inr _ => 0

/-- General `4`-nonlinearity `MINLPData` embedding of an arbitrary convex-quadratic `BilevelQP` on
continuous variables `(x, y, η₁, η₂, x', y', η_x, η_y)` (`n = 2 * nx + 2 * ny + 4`, `m = 0`,
`q = mu + ml + 1 + 2 * nx + 2 * ny`, `p = 4`), decoupling $\varphi(x) = \eta_1$, $f(y) = \eta_2$,
$\frac{1}{2} (x')^\top H_{\mathrm{u}} x' = \eta_x$, and
$\frac{1}{2} (y')^\top G_{\mathrm{u}} y' = \eta_y$ onto pairwise disjoint variable blocks. -/
noncomputable def bilevelGeneralMINLP {nx ny mu ml : ℕ} (Q : BilevelQP nx ny mu ml)
    (Lphi : ℝ) : MINLPData (2 * nx + 2 * ny + 4) 0 (mu + ml + 1 + 2 * nx + 2 * ny) 4 where
  c := genPack Q.cu Q.du 0 0 0 0 1 1
  A := Matrix.of fun r col ↦ match col with
    | Sum.inl c => bilevelGenBlockMat Q ((bilevelGenRowEquiv mu ml nx ny).symm r)
        ((bilevelGenVarEquiv nx ny).symm c)
    | Sum.inr k => Fin.elim0 k
  b := fun r ↦ bilevelGenBlockRhs Q ((bilevelGenRowEquiv mu ml nx ny).symm r)
  xLb := genPack Q.xLb Q.yLb Q.xLb Q.yLb (llValLb Q) (llValLb Q)
    (quadValLb Q.Hu Q.xLb Q.xUb) (quadValLb Q.Gu Q.yLb Q.yUb)
  xUb := genPack Q.xUb Q.yUb Q.xUb Q.yUb (llValUb Q) (llValUb Q)
    (quadValUb Q.Hu Q.xLb Q.xUb) (quadValUb Q.Gu Q.yLb Q.yUb)
  argIndices
    | ⟨0, _⟩ => bilevelEmbFinset (bilevelGenEmbX nx ny)
    | ⟨1, _⟩ => bilevelEmbFinset (bilevelGenEmbY nx ny)
    | ⟨2, _⟩ => bilevelEmbFinset (bilevelGenEmbXCopy nx ny)
    | ⟨3, _⟩ => bilevelEmbFinset (bilevelGenEmbYCopy nx ny)
  rhsIndex
    | ⟨0, _⟩ => bilevelGenVarEquiv nx ny (Sum.inl (Sum.inr (Sum.inr 0)))
    | ⟨1, _⟩ => bilevelGenVarEquiv nx ny (Sum.inl (Sum.inr (Sum.inr 1)))
    | ⟨2, _⟩ => bilevelGenVarEquiv nx ny (Sum.inr (Sum.inr (Sum.inr 0)))
    | ⟨3, _⟩ => bilevelGenVarEquiv nx ny (Sum.inr (Sum.inr (Sum.inr 1)))
  nonlin
    | ⟨0, _⟩ => bilevelPullArgs (bilevelGenEmbX nx ny) (llOptVal Q)
    | ⟨1, _⟩ => bilevelPullArgs (bilevelGenEmbY nx ny) (llObj Q.Gl Q.dl)
    | ⟨2, _⟩ => bilevelPullArgs (bilevelGenEmbXCopy nx ny) (quadHalf Q.Hu)
    | ⟨3, _⟩ => bilevelPullArgs (bilevelGenEmbYCopy nx ny) (quadHalf Q.Gu)
  lipConst
    | ⟨0, _⟩ => Lphi
    | ⟨1, _⟩ => fastGradBound Q.Gl Q.dl Q.yLb Q.yUb
    | ⟨2, _⟩ => fastGradBound Q.Hu 0 Q.xLb Q.xUb
    | ⟨3, _⟩ => fastGradBound Q.Gu 0 Q.yLb Q.yUb

section BilevelGeneralMINLP

variable {nx ny mu ml : ℕ}

private def genBlockTag : BilevelGenVarIdx nx ny → Fin 4
  | Sum.inl (Sum.inl _) | Sum.inl (Sum.inr (Sum.inr ⟨0, _⟩)) => 0
  | Sum.inl (Sum.inr (Sum.inl _)) | Sum.inl (Sum.inr (Sum.inr ⟨1, _⟩)) => 1
  | Sum.inr (Sum.inl _) | Sum.inr (Sum.inr (Sum.inr ⟨0, _⟩)) => 2
  | Sum.inr (Sum.inr (Sum.inl _)) | Sum.inr (Sum.inr (Sum.inr ⟨1, _⟩)) => 3

private theorem genBlockTag_of_mem_insert (Q : BilevelQP nx ny mu ml) (Lphi : ℝ)
    (i : Fin 4) {r : Fin (2 * nx + 2 * ny + 4)}
    (hr : r ∈ insert ((bilevelGeneralMINLP Q Lphi).rhsIndex i)
      ((bilevelGeneralMINLP Q Lphi).argIndices i)) :
    genBlockTag ((bilevelGenVarEquiv nx ny).symm r) = i := by
  fin_cases i <;>
    simp only [bilevelGeneralMINLP, bilevelEmbFinset, Finset.mem_insert, Finset.mem_map,
      Finset.mem_univ, true_and] at hr <;>
    rcases hr with rfl | ⟨k, rfl⟩ <;> simp [genBlockTag]

private theorem rhsIndex_notMem_bilevelGeneralMINLP (Q : BilevelQP nx ny mu ml) (Lphi : ℝ)
    (i : Fin 4) :
    (bilevelGeneralMINLP Q Lphi).rhsIndex i ∉ (bilevelGeneralMINLP Q Lphi).argIndices i := by
  fin_cases i <;>
    simp only [bilevelGeneralMINLP, bilevelEmbFinset, Finset.mem_map, Finset.mem_univ, true_and] <;>
    rintro ⟨k, hk⟩
  · exact nomatch (bilevelGenVarEquiv nx ny).injective hk
  · exact nomatch (bilevelGenVarEquiv nx ny).injective hk
  · exact nomatch (bilevelGenVarEquiv nx ny).injective hk
  · exact nomatch (bilevelGenVarEquiv nx ny).injective hk

/-- Unconditional pairwise disjointness of all `4` combined nonlinear variable index sets
$I_i \cup \{r_i\}$ in `bilevelGeneralMINLP`. -/
theorem hasDisjointNonlinearIndices_bilevelGeneralMINLP (Q : BilevelQP nx ny mu ml) (Lphi : ℝ) :
    HasDisjointNonlinearIndices (bilevelGeneralMINLP Q Lphi) := by
  intro i j hij; rw [Finset.disjoint_left]; intro r hri hrj
  exact hij ((genBlockTag_of_mem_insert Q Lphi i hri).symm.trans
    (genBlockTag_of_mem_insert Q Lphi j hrj))

private theorem genPack_le_iff {x₁ x₂ : Fin nx → ℝ} {y₁ y₂ : Fin ny → ℝ}
    {x₁' x₂' : Fin nx → ℝ} {y₁' y₂' : Fin ny → ℝ}
    {η₁ η₁' η₂ η₂' ηx ηx' ηy ηy' : ℝ} :
    genPack x₁ y₁ x₁' y₁' η₁ η₂ ηx ηy ≤ genPack x₂ y₂ x₂' y₂' η₁' η₂' ηx' ηy' ↔
      (x₁ ≤ x₂ ∧ y₁ ≤ y₂ ∧ η₁ ≤ η₁' ∧ η₂ ≤ η₂') ∧
      (x₁' ≤ x₂' ∧ y₁' ≤ y₂' ∧ ηx ≤ ηx' ∧ ηy ≤ ηy') := by
  rw [← linPack_le_iff, ← linPack_le_iff]
  constructor
  · intro h
    refine ⟨fun idx ↦ ?_, fun idx ↦ ?_⟩ <;> rcases idx with r | k
    · simpa [genPack, linPack] using
        h (Sum.inl (bilevelGenVarEquiv nx ny (Sum.inl ((bilevelLinVarEquiv nx ny).symm r))))
    · exact Fin.elim0 k
    · simpa [genPack, linPack] using
        h (Sum.inl (bilevelGenVarEquiv nx ny (Sum.inr ((bilevelLinVarEquiv nx ny).symm r))))
    · exact Fin.elim0 k
  · rintro ⟨h1, h2⟩ (r | k)
    · obtain ⟨cb | cb, rfl⟩ := (bilevelGenVarEquiv nx ny).surjective r
      · simpa [genPack, linPack] using h1 (Sum.inl (bilevelLinVarEquiv nx ny cb))
      · simpa [genPack, linPack] using h2 (Sum.inl (bilevelLinVarEquiv nx ny cb))
    · exact Fin.elim0 k

/-- Standing MINLP well-formedness for `bilevelGeneralMINLP Q Lphi` with Euclidean seminorms under
`IsWellPosedBilevelQP Q` and a valid box Lipschitz constant `Lphi` for `llOptVal Q`. -/
theorem isWellFormedMINLP_bilevelGeneralMINLP {Q : BilevelQP nx ny mu ml} {Lphi : ℝ}
    (hQ : IsWellPosedBilevelQP Q)
    (hLipPhi : IsLipschitzOnBox (llOptVal Q) (euclideanSeminorm (Fin nx)) Lphi Q.xLb Q.xUb) :
    IsWellFormedMINLP (bilevelGeneralMINLP Q Lphi)
      (fun i ↦ euclideanSeminorm ((bilevelGeneralMINLP Q Lphi).argIndices i)) := by
  rcases hQ with ⟨hHu, hGu, hGl, hxLe, hyLe⟩
  refine ⟨?_, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k,
    rhsIndex_notMem_bilevelGeneralMINLP Q Lphi,
    fun _ ↦ isMonotoneSeminorm_euclideanSeminorm _, fun i ↦ ?_⟩
  · change genPack _ _ _ _ _ _ _ _ ≤ genPack _ _ _ _ _ _ _ _
    exact genPack_le_iff.mpr ⟨⟨hxLe, hyLe, llValLb_le_llValUb hyLe, llValLb_le_llValUb hyLe⟩,
      ⟨hxLe, hyLe, quadValLb_le_quadValUb Q.Hu hxLe, quadValLb_le_quadValUb Q.Gu hyLe⟩⟩
  · fin_cases i <;> dsimp only [bilevelGeneralMINLP]
    · exact isLipschitzOnBox_bilevelPullArgs (bilevelGenEmbX nx ny) hLipPhi
        (fun k ↦ by simp [genPack]) (fun k ↦ by simp [genPack])
    · exact isLipschitzOnBox_bilevelPullArgs (bilevelGenEmbY nx ny)
        (isLipschitzOnBox_llObj hGl Q.dl hyLe)
        (fun k ↦ by simp [genPack]) (fun k ↦ by simp [genPack])
    · exact isLipschitzOnBox_bilevelPullArgs (bilevelGenEmbXCopy nx ny)
        (isLipschitzOnBox_quadHalf (isSymm_of_posSemidef hHu) hxLe)
        (fun k ↦ by simp [genPack]) (fun k ↦ by simp [genPack])
    · exact isLipschitzOnBox_bilevelPullArgs (bilevelGenEmbYCopy nx ny)
        (isLipschitzOnBox_quadHalf (isSymm_of_posSemidef hGu) hyLe)
        (fun k ↦ by simp [genPack]) (fun k ↦ by simp [genPack])

/-- Under `IsWellPosedBilevelQP Q` and `HasNonemptyLLPolyhedra Q`, there exists `Lphi > 0` such
that `bilevelGeneralMINLP Q Lphi` satisfies `IsWellFormedMINLP` with Euclidean seminorms. -/
theorem exists_isWellFormedMINLP_bilevelGeneralMINLP {Q : BilevelQP nx ny mu ml}
    (hQ : IsWellPosedBilevelQP Q) (hLL : HasNonemptyLLPolyhedra Q) :
    ∃ Lphi > 0,
      IsLipschitzOnBox (llOptVal Q) (euclideanSeminorm (Fin nx)) Lphi Q.xLb Q.xUb ∧
      IsWellFormedMINLP (bilevelGeneralMINLP Q Lphi)
        (fun i ↦ euclideanSeminorm ((bilevelGeneralMINLP Q Lphi).argIndices i)) := by
  obtain ⟨Lphi, hPos, hLipPhi⟩ := exists_isLipschitzOnBox_llOptVal hLL hQ.2.2.1
  exact ⟨Lphi, hPos, hLipPhi, isWellFormedMINLP_bilevelGeneralMINLP hQ hLipPhi⟩

private theorem genBlockRow_mulVec (Q : BilevelQP nx ny mu ml) (Lphi : ℝ)
    (z : Fin (2 * nx + 2 * ny + 4) ⊕ Fin 0 → ℝ) (rb : BilevelGenRowIdx mu ml nx ny) :
    ((bilevelGeneralMINLP Q Lphi).A *ᵥ z) (bilevelGenRowEquiv mu ml nx ny rb) =
      match rb with
      | Sum.inl (Sum.inl k) => -((Q.A *ᵥ genExtractX z) k + (Q.B *ᵥ genExtractY z) k)
      | Sum.inl (Sum.inr (Sum.inl k)) => -((Q.C *ᵥ genExtractX z) k + (Q.D *ᵥ genExtractY z) k)
      | Sum.inl (Sum.inr (Sum.inr _)) => genExtractEta1 z - genExtractEta2 z
      | Sum.inr (Sum.inl (Sum.inl i)) => genExtractXCopy z i - genExtractX z i
      | Sum.inr (Sum.inl (Sum.inr i)) => genExtractX z i - genExtractXCopy z i
      | Sum.inr (Sum.inr (Sum.inl j)) => genExtractYCopy z j - genExtractY z j
      | Sum.inr (Sum.inr (Sum.inr j)) => genExtractY z j - genExtractYCopy z j := by
  change dotProduct _ z = _; rw [dotProduct_sum_finZero]
  have hSum : (∑ c : Fin (2 * nx + 2 * ny + 4),
      (bilevelGeneralMINLP Q Lphi).A (bilevelGenRowEquiv mu ml nx ny rb) (Sum.inl c) *
        z (Sum.inl c)) =
      ∑ cb : BilevelGenVarIdx nx ny,
        bilevelGenBlockMat Q rb cb * z (Sum.inl (bilevelGenVarEquiv nx ny cb)) :=
    (Fintype.sum_equiv (bilevelGenVarEquiv nx ny) _ _ fun cb ↦ by simp [bilevelGeneralMINLP]).symm
  rw [hSum, Fintype.sum_sum_type]
  rcases rb with rLin | (i | i) | (j | j)
  · have hZero : (∑ b : BilevelLinVarIdx nx ny,
        bilevelGenBlockMat Q (Sum.inl rLin) (Sum.inr b) *
          z (Sum.inl (bilevelGenVarEquiv nx ny (Sum.inr b)))) = 0 := by simp [bilevelGenBlockMat]
    rw [hZero, add_zero]
    have hLin := linBlockRow_sum Q (fun cb ↦ z (Sum.inl (bilevelGenVarEquiv nx ny (Sum.inl cb))))
      rLin
    rcases rLin with k | k | t <;>
      unfold genExtractX genExtractY genExtractEta1 genExtractEta2 <;>
      simpa only [bilevelGenBlockMat] using hLin
  · simp only [Fintype.sum_sum_type, bilevelGenBlockMat, ite_mul, one_mul, neg_one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero,
      genExtractX, genExtractXCopy]; ring
  · simp only [Fintype.sum_sum_type, bilevelGenBlockMat, ite_mul, one_mul, neg_one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero,
      genExtractX, genExtractXCopy]; ring
  · simp only [Fintype.sum_sum_type, bilevelGenBlockMat, ite_mul, one_mul, neg_one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero, zero_add,
      genExtractY, genExtractYCopy]; ring
  · simp only [Fintype.sum_sum_type, bilevelGenBlockMat, ite_mul, one_mul, neg_one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero, zero_add,
      genExtractY, genExtractYCopy]; ring

private theorem linIneq_bilevelGeneralMINLP_iff (Q : BilevelQP nx ny mu ml) (Lphi : ℝ)
    (z : Fin (2 * nx + 2 * ny + 4) ⊕ Fin 0 → ℝ) :
    (bilevelGeneralMINLP Q Lphi).b ≤ (bilevelGeneralMINLP Q Lphi).A *ᵥ z ↔
      Q.A *ᵥ genExtractX z + Q.B *ᵥ genExtractY z ≤ Q.a ∧
      Q.C *ᵥ genExtractX z + Q.D *ᵥ genExtractY z ≤ Q.b ∧
      genExtractEta2 z - genExtractEta1 z ≤ 0 ∧
      genExtractXCopy z = genExtractX z ∧ genExtractYCopy z = genExtractY z := by
  constructor
  · intro h
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, ?_, funext fun i ↦ ?_, funext fun j ↦ ?_⟩
    · have hk := h (bilevelGenRowEquiv mu ml nx ny (Sum.inl (Sum.inl k)))
      rw [genBlockRow_mulVec] at hk
      simp only [bilevelGeneralMINLP, Equiv.symm_apply_apply, bilevelGenBlockRhs,
        bilevelLinBlockRhs] at hk
      change (Q.A *ᵥ genExtractX z) k + (Q.B *ᵥ genExtractY z) k ≤ Q.a k; linarith
    · have hk := h (bilevelGenRowEquiv mu ml nx ny (Sum.inl (Sum.inr (Sum.inl k))))
      rw [genBlockRow_mulVec] at hk
      simp only [bilevelGeneralMINLP, Equiv.symm_apply_apply, bilevelGenBlockRhs,
        bilevelLinBlockRhs] at hk
      change (Q.C *ᵥ genExtractX z) k + (Q.D *ᵥ genExtractY z) k ≤ Q.b k; linarith
    · have h0 := h (bilevelGenRowEquiv mu ml nx ny (Sum.inl (Sum.inr (Sum.inr 0))))
      rw [genBlockRow_mulVec] at h0
      simp only [bilevelGeneralMINLP, Equiv.symm_apply_apply, bilevelGenBlockRhs,
        bilevelLinBlockRhs] at h0; linarith
    · have h1 := h (bilevelGenRowEquiv mu ml nx ny (Sum.inr (Sum.inl (Sum.inl i))))
      have h2 := h (bilevelGenRowEquiv mu ml nx ny (Sum.inr (Sum.inl (Sum.inr i))))
      rw [genBlockRow_mulVec] at h1 h2
      simp only [bilevelGeneralMINLP, Equiv.symm_apply_apply, bilevelGenBlockRhs] at h1 h2; linarith
    · have h1 := h (bilevelGenRowEquiv mu ml nx ny (Sum.inr (Sum.inr (Sum.inl j))))
      have h2 := h (bilevelGenRowEquiv mu ml nx ny (Sum.inr (Sum.inr (Sum.inr j))))
      rw [genBlockRow_mulVec] at h1 h2
      simp only [bilevelGeneralMINLP, Equiv.symm_apply_apply, bilevelGenBlockRhs] at h1 h2; linarith
  · rintro ⟨hAB, hCD, hEta, hxEq, hyEq⟩ r
    obtain ⟨(k | k | t) | (i | i) | (j | j), rfl⟩ :=
      (bilevelGenRowEquiv mu ml nx ny).surjective r <;> rw [genBlockRow_mulVec]
    · have hk : (Q.A *ᵥ genExtractX z) k + (Q.B *ᵥ genExtractY z) k ≤ Q.a k := hAB k
      simp only [bilevelGeneralMINLP, Equiv.symm_apply_apply, bilevelGenBlockRhs,
        bilevelLinBlockRhs]; linarith
    · have hk : (Q.C *ᵥ genExtractX z) k + (Q.D *ᵥ genExtractY z) k ≤ Q.b k := hCD k
      simp only [bilevelGeneralMINLP, Equiv.symm_apply_apply, bilevelGenBlockRhs,
        bilevelLinBlockRhs]; linarith
    · simp only [bilevelGeneralMINLP, Equiv.symm_apply_apply, bilevelGenBlockRhs,
        bilevelLinBlockRhs]; linarith
    · simp [bilevelGeneralMINLP, bilevelGenBlockRhs, hxEq]
    · simp [bilevelGeneralMINLP, bilevelGenBlockRhs, hxEq]
    · simp [bilevelGeneralMINLP, bilevelGenBlockRhs, hyEq]
    · simp [bilevelGeneralMINLP, bilevelGenBlockRhs, hyEq]

/-- Objective evaluation identity for `bilevelGeneralMINLP`:
`cᵀ z = c_uᵀ x + d_uᵀ y + η_x + η_y`. -/
theorem dotProduct_c_bilevelGeneralMINLP (Q : BilevelQP nx ny mu ml) (Lphi : ℝ)
    (z : Fin (2 * nx + 2 * ny + 4) ⊕ Fin 0 → ℝ) :
    dotProduct (bilevelGeneralMINLP Q Lphi).c z =
      dotProduct Q.cu (genExtractX z) + dotProduct Q.du (genExtractY z) +
        genExtractEtaX z + genExtractEtaY z := by
  rw [dotProduct_sum_finZero]
  have hSum : (∑ c : Fin (2 * nx + 2 * ny + 4),
      (bilevelGeneralMINLP Q Lphi).c (Sum.inl c) * z (Sum.inl c)) =
      ∑ cb : BilevelGenVarIdx nx ny,
        (bilevelGeneralMINLP Q Lphi).c (Sum.inl (bilevelGenVarEquiv nx ny cb)) *
          z (Sum.inl (bilevelGenVarEquiv nx ny cb)) :=
    (Fintype.sum_equiv (bilevelGenVarEquiv nx ny) _ _ fun _ ↦ rfl).symm
  rw [hSum, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
  dsimp only [bilevelGeneralMINLP, genPack, genExtractX, genExtractY, genExtractEtaX,
    genExtractEtaY, dotProduct]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Equiv.symm_apply_apply,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul]; ring

/-- Exact feasibility equivalence between `bilevelGeneralMINLP Q Lphi` and `IsBilevelFeasible Q`
for ANY `BilevelQP` (including nonzero $H_{\mathrm{u}}$ and $G_{\mathrm{u}}$). -/
theorem isFeasible_bilevelGeneralMINLP_iff (Q : BilevelQP nx ny mu ml) (Lphi : ℝ)
    (z : Fin (2 * nx + 2 * ny + 4) ⊕ Fin 0 → ℝ) :
    IsFeasible (bilevelGeneralMINLP Q Lphi) z ↔
      IsBilevelFeasible Q (genExtractX z) (genExtractY z) ∧
      genExtractXCopy z = genExtractX z ∧ genExtractYCopy z = genExtractY z ∧
      genExtractEta1 z = llOptVal Q (genExtractX z) ∧
      genExtractEta2 z = llObj Q.Gl Q.dl (genExtractY z) ∧
      genExtractEtaX z = quadHalf Q.Hu (genExtractX z) ∧
      genExtractEtaY z = quadHalf Q.Gu (genExtractY z) := by
  have hNonlin : (∀ i : Fin 4,
      (bilevelGeneralMINLP Q Lphi).nonlin i
        (projArgs ((bilevelGeneralMINLP Q Lphi).argIndices i) z) =
        projRhs ((bilevelGeneralMINLP Q Lphi).rhsIndex i) z) ↔
      llOptVal Q (genExtractX z) = genExtractEta1 z ∧
      llObj Q.Gl Q.dl (genExtractY z) = genExtractEta2 z ∧
      quadHalf Q.Hu (genExtractXCopy z) = genExtractEtaX z ∧
      quadHalf Q.Gu (genExtractYCopy z) = genExtractEtaY z :=
    ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i; exacts [h0, h1, h2, h3]⟩
  rw [isFeasible_iff, isLinMixedIntFeasible_iff, linIneq_bilevelGeneralMINLP_iff, hNonlin]
  constructor
  · rintro ⟨⟨⟨hAB, hCD, hEta, hxEq, hyEq⟩, hLb, hUb, _⟩, hPhi, hF, hQx, hQy⟩
    rw [← genPack_genExtract z] at hLb hUb
    have hLb' := genPack_le_iff.mp hLb; have hUb' := genPack_le_iff.mp hUb
    obtain ⟨hBil, h1, h2⟩ := isAuxSingleLevelFeasible_iff_bilevel.mp
      ⟨hAB, hCD, hLb'.1.1, hUb'.1.1, hLb'.1.2.1, hUb'.1.2.1, hEta, hPhi, hF⟩
    rw [hxEq] at hQx; rw [hyEq] at hQy
    exact ⟨hBil, hxEq, hyEq, h1, h2, hQx.symm, hQy.symm⟩
  · rintro ⟨hBil, hxEq, hyEq, h1, h2, hQx, hQy⟩
    rcases isAuxSingleLevelFeasible_iff_bilevel.mpr ⟨hBil, h1, h2⟩ with
      ⟨hAB, hCD, hx1, hx2, hy1, hy2, hEta, hPhi, hF⟩
    have hLeOpt : genExtractEta1 z ≤ genExtractEta2 z := by
      rw [← hPhi, ← hF]; exact llOptVal_le_of_mem ⟨hCD, hy1, hy2⟩
    have hEtaEq : genExtractEta1 z = genExtractEta2 z := by linarith
    have hValBounds := llObj_mem_Icc_llVal Q ⟨hy1, hy2⟩; rw [hF] at hValBounds
    have hQxBounds := quadHalf_mem_Icc_quadVal Q.Hu ⟨hx1, hx2⟩; rw [← hQx] at hQxBounds
    have hQyBounds := quadHalf_mem_Icc_quadVal Q.Gu ⟨hy1, hy2⟩; rw [← hQy] at hQyBounds
    have hBounds : (bilevelGeneralMINLP Q Lphi).xLb ≤ z ∧ z ≤ (bilevelGeneralMINLP Q Lphi).xUb := by
      rw [← genPack_genExtract z]
      exact ⟨genPack_le_iff.mpr ⟨⟨hx1, hy1, hEtaEq ▸ hValBounds.1, hValBounds.1⟩,
          ⟨hxEq ▸ hx1, hyEq ▸ hy1, hQxBounds.1, hQyBounds.1⟩⟩,
        genPack_le_iff.mpr ⟨⟨hx2, hy2, hEtaEq ▸ hValBounds.2, hValBounds.2⟩,
          ⟨hxEq ▸ hx2, hyEq ▸ hy2, hQxBounds.2, hQyBounds.2⟩⟩⟩
    exact ⟨⟨⟨hAB, hCD, hEta, hxEq, hyEq⟩, hBounds.1, hBounds.2, fun k ↦ Fin.elim0 k⟩,
      hPhi, hF, hxEq ▸ hQx.symm, hyEq ▸ hQy.symm⟩

theorem isFeasible_bilevelGeneralMINLP_genLift_iff (Q : BilevelQP nx ny mu ml) (Lphi : ℝ)
    (x : Fin nx → ℝ) (y : Fin ny → ℝ) :
    IsFeasible (bilevelGeneralMINLP Q Lphi) (genLift Q x y) ↔ IsBilevelFeasible Q x y := by
  rw [isFeasible_bilevelGeneralMINLP_iff]; simp [genLift]

theorem exists_isFeasible_bilevelGeneralMINLP_iff (Q : BilevelQP nx ny mu ml) (Lphi : ℝ) :
    (∃ z, IsFeasible (bilevelGeneralMINLP Q Lphi) z) ↔ ∃ x y, IsBilevelFeasible Q x y :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨genExtractX z, genExtractY z,
      ((isFeasible_bilevelGeneralMINLP_iff Q Lphi z).mp hz).1⟩,
    fun ⟨x, y, hxy⟩ ↦ ⟨genLift Q x y,
      (isFeasible_bilevelGeneralMINLP_genLift_iff Q Lphi x y).mpr hxy⟩⟩

theorem dotProduct_c_bilevelGeneralMINLP_genLift (Q : BilevelQP nx ny mu ml) (Lphi : ℝ)
    (x : Fin nx → ℝ) (y : Fin ny → ℝ) :
    dotProduct (bilevelGeneralMINLP Q Lphi).c (genLift Q x y) = ulObj Q x y := by
  simp only [genLift, dotProduct_c_bilevelGeneralMINLP, genExtractX_genPack, genExtractY_genPack,
    genExtractEtaX_genPack, genExtractEtaY_genPack, quadHalf_apply, ulObj_apply]; ring

theorem dotProduct_c_bilevelGeneralMINLP_of_isFeasible {Q : BilevelQP nx ny mu ml} {Lphi : ℝ}
    {z : Fin (2 * nx + 2 * ny + 4) ⊕ Fin 0 → ℝ}
    (hz : IsFeasible (bilevelGeneralMINLP Q Lphi) z) :
    dotProduct (bilevelGeneralMINLP Q Lphi).c z = ulObj Q (genExtractX z) (genExtractY z) := by
  obtain ⟨_, _, _, _, _, hQx, hQy⟩ := (isFeasible_bilevelGeneralMINLP_iff Q Lphi z).mp hz
  rw [dotProduct_c_bilevelGeneralMINLP, hQx, hQy, quadHalf_apply, quadHalf_apply, ulObj_apply]; ring

/-- Exact global optimality equivalence between `bilevelGeneralMINLP Q Lphi` and
`IsBilevelOptimal Q` for ANY `BilevelQP` (with arbitrary $H_{\mathrm{u}}$ and $G_{\mathrm{u}}$). -/
theorem isGlobalOptimal_bilevelGeneralMINLP_iff (Q : BilevelQP nx ny mu ml) (Lphi : ℝ)
    (z : Fin (2 * nx + 2 * ny + 4) ⊕ Fin 0 → ℝ) :
    IsGlobalOptimal (bilevelGeneralMINLP Q Lphi) z ↔
      IsBilevelOptimal Q (genExtractX z) (genExtractY z) ∧
      genExtractXCopy z = genExtractX z ∧ genExtractYCopy z = genExtractY z ∧
      genExtractEta1 z = llOptVal Q (genExtractX z) ∧
      genExtractEta2 z = llObj Q.Gl Q.dl (genExtractY z) ∧
      genExtractEtaX z = quadHalf Q.Hu (genExtractX z) ∧
      genExtractEtaY z = quadHalf Q.Gu (genExtractY z) := by
  constructor
  · rintro ⟨hzFeas, hzOpt⟩
    have hzChar := (isFeasible_bilevelGeneralMINLP_iff Q Lphi z).mp hzFeas
    refine ⟨⟨hzChar.1, fun x' y' hxy' ↦ ?_⟩, hzChar.2⟩
    have hCmp := hzOpt (genLift Q x' y')
      ((isFeasible_bilevelGeneralMINLP_genLift_iff Q Lphi x' y').mpr hxy')
    rwa [dotProduct_c_bilevelGeneralMINLP_of_isFeasible hzFeas,
      dotProduct_c_bilevelGeneralMINLP_genLift] at hCmp
  · rintro ⟨⟨hBilFeas, hBilOpt⟩, hEqs⟩
    have hzFeas : IsFeasible (bilevelGeneralMINLP Q Lphi) z :=
      (isFeasible_bilevelGeneralMINLP_iff Q Lphi z).mpr ⟨hBilFeas, hEqs⟩
    refine ⟨hzFeas, fun z' hz' ↦ ?_⟩
    rw [dotProduct_c_bilevelGeneralMINLP_of_isFeasible hzFeas,
      dotProduct_c_bilevelGeneralMINLP_of_isFeasible hz']
    exact hBilOpt _ _ ((isFeasible_bilevelGeneralMINLP_iff Q Lphi z').mp hz').1

theorem isGlobalOptimal_bilevelGeneralMINLP_genLift_iff (Q : BilevelQP nx ny mu ml) (Lphi : ℝ)
    (x : Fin nx → ℝ) (y : Fin ny → ℝ) :
    IsGlobalOptimal (bilevelGeneralMINLP Q Lphi) (genLift Q x y) ↔ IsBilevelOptimal Q x y := by
  rw [isGlobalOptimal_bilevelGeneralMINLP_iff]; simp [genLift]

/-- Midpoint subproblem collapse at $\lambda = 1 / 2$ on `bilevelGeneralMINLP`: every separated
subproblem reduces to a singleton evaluation at `boxCenter vLb vUb`, and for $i = 0$ ($\varphi$)
evaluating the midpoint value $\varphi(m_x)$ is well-defined and attained by a lower-level
minimizer in `llFeasibleSet Q m_x`. -/
theorem bilevelGeneralMINLP_midpoint_subproblem_collapse {Q : BilevelQP nx ny mu ml} {Lphi : ℝ}
    (hQ : IsWellPosedBilevelQP Q) (hLL : HasNonemptyLLPolyhedra Q)
    (hLipPhi : IsLipschitzOnBox (llOptVal Q) (euclideanSeminorm (Fin nx)) Lphi Q.xLb Q.xUb) :
    let P := bilevelGeneralMINLP Q Lphi
    let N : (i : Fin 4) → Seminorm ℝ (P.argIndices i → ℝ) :=
      fun i ↦ euclideanSeminorm (P.argIndices i)
    (∀ (i : Fin 4) (vLb vUb : P.argIndices i → ℝ) (u : (P.argIndices i → ℝ) × ℝ),
      vLb ≤ vUb →
      Set.Icc vLb vUb ⊆
        Set.Icc (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb) →
      (IsSepSubproblemFeasible P N (1 / 2 : ℝ) i vLb vUb u ↔
        u = (boxCenter vLb vUb, P.nonlin i (boxCenter vLb vUb)))) ∧
    (∀ (vLb vUb : P.argIndices 0 → ℝ),
      vLb ≤ vUb →
      Set.Icc vLb vUb ⊆
        Set.Icc (projArgs (P.argIndices 0) P.xLb) (projArgs (P.argIndices 0) P.xUb) →
      let mx : Fin nx → ℝ := fun k ↦ boxCenter vLb vUb (bilevelEmbSubtype (bilevelGenEmbX nx ny) k)
      mx ∈ Set.Icc Q.xLb Q.xUb ∧ P.nonlin 0 (boxCenter vLb vUb) = llOptVal Q mx ∧
        ∃ yMin ∈ llFeasibleSet Q mx, IsMinOn (llObj Q.Gl Q.dl) (llFeasibleSet Q mx) yMin ∧
          llObj Q.Gl Q.dl yMin = P.nonlin 0 (boxCenter vLb vUb)) := by
  intro P N
  have hWF := isWellFormedMINLP_bilevelGeneralMINLP hQ hLipPhi
  refine ⟨fun i vLb vUb u hv hSub ↦ isSepSubproblemFeasible_half_iff hWF hv hSub,
    fun vLb vUb hv hSub ↦ ?_⟩
  intro mx; have hCenterMem := hSub (boxCenter_mem_Icc hv)
  have hmxMem : mx ∈ Set.Icc Q.xLb Q.xUb := by
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · simpa [P, bilevelGeneralMINLP, genPack, bilevelEmbSubtype, mx] using
        hCenterMem.1 (bilevelEmbSubtype (bilevelGenEmbX nx ny) k)
    · simpa [P, bilevelGeneralMINLP, genPack, bilevelEmbSubtype, mx] using
        hCenterMem.2 (bilevelEmbSubtype (bilevelGenEmbX nx ny) k)
  have hValEq : P.nonlin 0 (boxCenter vLb vUb) = llOptVal Q mx := rfl
  obtain ⟨yMin, hyMin, hMin, hyVal⟩ := exists_llMinimizer_of_mem_Icc hLL hmxMem
  exact ⟨hmxMem, hValEq, yMin, hyMin, hMin, hyVal.trans hValEq.symm⟩

/-- Decoded bilevel $\varepsilon$-feasibility and lower-bound optimality properties of any
`IsRelaxedLowerOptimal` solution `zStar` of `bilevelGeneralMINLP Q Lphi`. -/
theorem isRelaxedLowerOptimal_bilevelGeneralMINLP_decode {Q : BilevelQP nx ny mu ml}
    {Lphi ε : ℝ} {zStar : Fin (2 * nx + 2 * ny + 4) ⊕ Fin 0 → ℝ}
    (hRel : IsRelaxedLowerOptimal (bilevelGeneralMINLP Q Lphi) ε zStar) :
    let xStar := genExtractX zStar; let yStar := genExtractY zStar
    Q.A *ᵥ xStar + Q.B *ᵥ yStar ≤ Q.a ∧ xStar ∈ Set.Icc Q.xLb Q.xUb ∧
      yStar ∈ llFeasibleSet Q xStar ∧ 0 ≤ llObj Q.Gl Q.dl yStar - llOptVal Q xStar ∧
      llObj Q.Gl Q.dl yStar - llOptVal Q xStar ≤ 2 * ε ∧
      |ulObj Q xStar yStar - dotProduct (bilevelGeneralMINLP Q Lphi).c zStar| ≤ 2 * ε ∧
      ∀ x y, IsBilevelFeasible Q x y →
        dotProduct (bilevelGeneralMINLP Q Lphi).c zStar ≤ ulObj Q x y := by
  intro xStar yStar
  rcases hRel with ⟨⟨⟨hLin, hLb, hUb, _⟩, hRes⟩, hLower⟩
  obtain ⟨hAB, hCD, hEta, hxEq, hyEq⟩ := (linIneq_bilevelGeneralMINLP_iff Q Lphi zStar).mp hLin
  rw [← genPack_genExtract zStar] at hLb hUb
  have hLb' := genPack_le_iff.mp hLb; have hUb' := genPack_le_iff.mp hUb
  have hyFeas : yStar ∈ llFeasibleSet Q xStar := ⟨hCD, hLb'.1.2.1, hUb'.1.2.1⟩
  have hRes0 : |llOptVal Q xStar - genExtractEta1 zStar| ≤ ε := hRes 0
  have hRes1 : |llObj Q.Gl Q.dl yStar - genExtractEta2 zStar| ≤ ε := hRes 1
  have hRes2 : |quadHalf Q.Hu xStar - genExtractEtaX zStar| ≤ ε := by
    have h2 : |quadHalf Q.Hu (genExtractXCopy zStar) - genExtractEtaX zStar| ≤ ε := hRes 2
    rwa [hxEq] at h2
  have hRes3 : |quadHalf Q.Gu yStar - genExtractEtaY zStar| ≤ ε := by
    have h3 : |quadHalf Q.Gu (genExtractYCopy zStar) - genExtractEtaY zStar| ≤ ε := hRes 3
    rwa [hyEq] at h3
  have hGapNonneg : 0 ≤ llObj Q.Gl Q.dl yStar - llOptVal Q xStar :=
    sub_nonneg.mpr (llOptVal_le_of_mem hyFeas)
  have hGapLe : llObj Q.Gl Q.dl yStar - llOptVal Q xStar ≤ 2 * ε := by
    linarith [(abs_le.mp hRes0).1, (abs_le.mp hRes1).2]
  have hObjDiff : ulObj Q xStar yStar - dotProduct (bilevelGeneralMINLP Q Lphi).c zStar =
      (quadHalf Q.Hu xStar - genExtractEtaX zStar) +
      (quadHalf Q.Gu yStar - genExtractEtaY zStar) := by
    rw [dotProduct_c_bilevelGeneralMINLP, ulObj_apply, quadHalf_apply, quadHalf_apply]; ring
  have hObjAbs :
      |ulObj Q xStar yStar - dotProduct (bilevelGeneralMINLP Q Lphi).c zStar| ≤ 2 * ε := by
    rw [hObjDiff]; exact (abs_add_le _ _).trans (by linarith)
  refine ⟨hAB, ⟨hLb'.1.1, hUb'.1.1⟩, hyFeas, hGapNonneg, hGapLe, hObjAbs, fun x y hxy ↦ ?_⟩
  have hCmp := hLower (genLift Q x y)
    ((isFeasible_bilevelGeneralMINLP_genLift_iff Q Lphi x y).mpr hxy)
  rwa [dotProduct_c_bilevelGeneralMINLP_genLift] at hCmp

/-- End-to-end midpoint ($\lambda = 1 / 2$) SLR convergence theorem for optimistic bilevel
quadratic programs: under `IsWellPosedBilevelQP Q` and `HasNonemptyLLPolyhedra Q`, for any
tolerance $\varepsilon > 0$, there exists $L_\varphi > 0$ such that `bilevelGeneralMINLP Q Lphi`
is a well-formed MINLP with disjoint nonlinearities whose separated subproblems at
$\lambda = 1 / 2$ collapse uniquely to box-center evaluations $\varphi(m)$, and `algRun` at
$\lambda = 1 / 2$ terminates within `worstCaseIterBound` iterations either certifying bilevel
infeasibility (`¬ ∃ x y, IsBilevelFeasible Q x y`) or returning an $\varepsilon$-feasible solution
whose objective value lower-bounds `ulObj Q x y` across ALL bilevel-feasible `(x, y)`. -/
theorem bilevel_slr_midpoint_convergence {Q : BilevelQP nx ny mu ml}
    (hQ : IsWellPosedBilevelQP Q) (hLL : HasNonemptyLLPolyhedra Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Lphi : ℝ) (_ : 0 < Lphi)
      (hLipPhi : IsLipschitzOnBox (llOptVal Q) (euclideanSeminorm (Fin nx)) Lphi Q.xLb Q.xUb)
      (hWF : IsWellFormedMINLP (bilevelGeneralMINLP Q Lphi)
        (fun i ↦ euclideanSeminorm ((bilevelGeneralMINLP Q Lphi).argIndices i))),
      let P := bilevelGeneralMINLP Q Lphi
      let N : (i : Fin 4) → Seminorm ℝ (P.argIndices i → ℝ) :=
        fun i ↦ euclideanSeminorm (P.argIndices i)
      let hDisj := hasDisjointNonlinearIndices_bilevelGeneralMINLP Q Lphi
      let res := algRun P N (1 / 2 : ℝ) ε hWF hDisj ⟨by norm_num, le_rfl⟩ hε
      (∀ (i : Fin 4) (vLb vUb : P.argIndices i → ℝ) (u : (P.argIndices i → ℝ) × ℝ),
        vLb ≤ vUb →
        Set.Icc vLb vUb ⊆
          Set.Icc (projArgs (P.argIndices i) P.xLb) (projArgs (P.argIndices i) P.xUb) →
        (IsSepSubproblemFeasible P N (1 / 2 : ℝ) i vLb vUb u ↔
          u = (boxCenter vLb vUb, P.nonlin i (boxCenter vLb vUb)))) ∧
      res.1 ≤ worstCaseIterBound P N (1 / 2 : ℝ) ε ∧
      res.1 + 1 ≤ worstCaseIterBound P N (1 / 2 : ℝ) ε ∧
      (res.2 = .infeasible → ¬ ∃ x y, IsBilevelFeasible Q x y) ∧
      (∀ zStar, res.2 = .solution zStar →
        IsRelaxedLowerOptimal P ε zStar ∧
        Q.A *ᵥ genExtractX zStar + Q.B *ᵥ genExtractY zStar ≤ Q.a ∧
        genExtractX zStar ∈ Set.Icc Q.xLb Q.xUb ∧
        genExtractY zStar ∈ llFeasibleSet Q (genExtractX zStar) ∧
        llObj Q.Gl Q.dl (genExtractY zStar) - llOptVal Q (genExtractX zStar) ≤ 2 * ε ∧
        (∀ x y, IsBilevelFeasible Q x y → dotProduct P.c zStar ≤ ulObj Q x y)) := by
  obtain ⟨Lphi, hPos, hLipPhi, hWF⟩ := exists_isWellFormedMINLP_bilevelGeneralMINLP hQ hLL
  refine ⟨Lphi, hPos, hLipPhi, hWF, ?_⟩; intro P N hDisj res
  have hCollapse := (bilevelGeneralMINLP_midpoint_subproblem_collapse hQ hLL hLipPhi).1
  have hSpec := algRun_spec P N (1 / 2 : ℝ) ε hWF hDisj ⟨by norm_num, le_rfl⟩ hε
  refine ⟨hCollapse, hSpec.1, hSpec.2.1 (by norm_num), fun hInf hBilEx ↦ ?_, fun zStar hSol ↦ ?_⟩
  · exact hSpec.2.2.1 hInf ((exists_isFeasible_bilevelGeneralMINLP_iff Q Lphi).mpr hBilEx)
  · have hRel := hSpec.2.2.2 zStar hSol
    have hDec := isRelaxedLowerOptimal_bilevelGeneralMINLP_decode hRel
    exact ⟨hRel, hDec.1, hDec.2.1, hDec.2.2.1, hDec.2.2.2.2.1, hDec.2.2.2.2.2.2⟩

end BilevelGeneralMINLP

/-! ### Concrete non-vacuous execution witness on `indefiniteBilevelWitness` -/

/-- Explicit bilevel-feasible point `(![0, 0], ![0, 1])` for `indefiniteBilevelWitness`, where
`y = ![0, 1]` globally minimizes the indefinite lower-level objective
$\frac{1}{2}(y_0^2 - 2 y_1^2)$ on $\mathcal{T}(0) = \{y \in [0, 1]^2 : y_0 + y_1 \le 3 / 2\}$. -/
theorem isBilevelFeasible_indefiniteBilevelWitness :
    IsBilevelFeasible indefiniteBilevelWitness ![0, 0] ![0, 1] := by
  refine ⟨fun k ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ⟨fun k ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩, fun y hy ↦ ?_⟩
  · fin_cases k
    change ((Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) *ᵥ ![0, 0]) 0 +
      ((Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) *ᵥ ![0, 1]) 0 ≤ (4 : ℝ)
    simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  · fin_cases i <;> exact le_rfl
  · fin_cases i <;> change (0 : ℝ) ≤ 1 <;> norm_num
  · fin_cases k
    change ((Matrix.of fun (_ : Fin 1) (i : Fin 2) ↦ if i = 0 then (1 : ℝ) else 0) *ᵥ
      ![0, 0]) 0 + ((Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) *ᵥ ![0, 1]) 0 ≤ (3 / 2 : ℝ)
    simp only [mulVec, dotProduct, Fin.sum_univ_two, of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  · fin_cases j <;> [exact le_rfl; (change (0 : ℝ) ≤ 1; norm_num)]
  · fin_cases j <;> [(change (0 : ℝ) ≤ 1; norm_num); exact le_rfl]
  · have hy1_nonneg : (0 : ℝ) ≤ y 1 := hy.2.1 1
    have hy1_le_one : y 1 ≤ 1 := hy.2.2 1
    change llObj (Matrix.diagonal ![1, -2]) ![0, 0] ![0, 1] ≤
      llObj (Matrix.diagonal ![1, -2]) ![0, 0] y
    simp only [llObj_apply, mulVec, dotProduct, Fin.sum_univ_two, diagonal_apply_eq,
      diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, mul_zero, add_zero, zero_add]
    nlinarith [sq_nonneg (y 0)]

/-- Concrete execution witness on `indefiniteBilevelWitness` (`nx = ny = 2`,
$G_{\mathrm{l}} = \mathrm{diag}(1, -2)$ indefinite, $H_{\mathrm{u}} = \mathrm{diag}(2, 1)$,
$G_{\mathrm{u}} = \mathrm{diag}(1, 1)$, $C \neq 0$, $D \neq 0$): `bilevelGeneralMINLP` is feasible
and running `algRun` at $\lambda = 1 / 2$, $\varepsilon = 1 / 10$ terminates in
`≤ worstCaseIterBound` iterations with `.solution zStar` (not `.infeasible`) satisfying
`IsRelaxedLowerOptimal` and lower-bounding `ulObj` across all bilevel-feasible points. -/
theorem indefiniteBilevelWitness_slr_nonvacuous :
    let Q := indefiniteBilevelWitness
    ∃ (Lphi : ℝ) (_ : 0 < Lphi)
      (hWF : IsWellFormedMINLP (bilevelGeneralMINLP Q Lphi)
        (fun i ↦ euclideanSeminorm ((bilevelGeneralMINLP Q Lphi).argIndices i)))
      (zStar : Fin 12 ⊕ Fin 0 → ℝ),
      let P := bilevelGeneralMINLP Q Lphi
      let N : (i : Fin 4) → Seminorm ℝ (P.argIndices i → ℝ) :=
        fun i ↦ euclideanSeminorm (P.argIndices i)
      let res := algRun P N (1 / 2 : ℝ) (1 / 10 : ℝ) hWF
        (hasDisjointNonlinearIndices_bilevelGeneralMINLP Q Lphi) ⟨by norm_num, le_rfl⟩ (by norm_num)
      ¬ Q.Gl.PosSemidef ∧ Q.C ≠ 0 ∧ Q.D ≠ 0 ∧ IsBilevelFeasible Q ![0, 0] ![0, 1] ∧
        (∃ z, IsFeasible P z) ∧ res.1 ≤ worstCaseIterBound P N (1 / 2 : ℝ) (1 / 10 : ℝ) ∧
        res.1 + 1 ≤ worstCaseIterBound P N (1 / 2 : ℝ) (1 / 10 : ℝ) ∧ res.2 = .solution zStar ∧
        IsRelaxedLowerOptimal P (1 / 10 : ℝ) zStar ∧
        (∀ x y, IsBilevelFeasible Q x y → dotProduct P.c zStar ≤ ulObj Q x y) := by
  intro Q
  obtain ⟨hQ, hLL, hNotPSD, hCNe, hDNe, _⟩ := indefiniteBilevelWitness_joint_nonvacuous
  obtain ⟨Lphi, hPos, _, hWF, _, hLe, hSuccLe, hNotInf, hSolSpec⟩ :=
    bilevel_slr_midpoint_convergence hQ hLL (ε := (1 / 10 : ℝ)) (by norm_num)
  let P := bilevelGeneralMINLP Q Lphi
  let N : (i : Fin 4) → Seminorm ℝ (P.argIndices i → ℝ) :=
    fun i ↦ euclideanSeminorm (P.argIndices i)
  let res := algRun P N (1 / 2 : ℝ) (1 / 10 : ℝ) hWF
    (hasDisjointNonlinearIndices_bilevelGeneralMINLP Q Lphi) ⟨by norm_num, le_rfl⟩ (by norm_num)
  have hBilFeas := isBilevelFeasible_indefiniteBilevelWitness
  have hPFeas : ∃ z, IsFeasible P z :=
    (exists_isFeasible_bilevelGeneralMINLP_iff Q Lphi).mpr ⟨![0, 0], ![0, 1], hBilFeas⟩
  rcases hOut : res.2 with _ | zStar
  · exact False.elim (hNotInf hOut ⟨![0, 0], ![0, 1], hBilFeas⟩)
  · have hZ := hSolSpec zStar hOut
    exact ⟨Lphi, hPos, hWF, zStar, hNotPSD, hCNe, hDNe, hBilFeas, hPFeas, hLe, hSuccLe, hOut,
      hZ.1, hZ.2.2.2.2.2⟩

end Papers.arxiv_2208_06444
