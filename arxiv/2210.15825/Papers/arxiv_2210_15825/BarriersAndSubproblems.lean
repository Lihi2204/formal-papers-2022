module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, "Regularized Interior
   Point Methods for Constrained Optimization and Control", arXiv:2210.15825 (v1),
   https://arxiv.org/abs/2210.15825. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15825.Stationarity
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Barrier Functions and Regularized Subproblems

Extended-real scalar and coordinate barrier functions, the bound-constrained Lagrangian (BCL) and
proximally regularized subproblems (`\eqref{eq:Pbcl}`, `\eqref{eq:Pproxy}`,
`\eqref{eq:PproxyBarrier}`), universal feasibility and LICQ of the regularized subproblems, and
subproblem $\varepsilon$-KKT gradient identities (`arXiv:2210.15825v1`, Section 3).

## Main declarations

- Extended-real barriers: `effectiveDom`, `realPart`, `IsScalarBarrier`,
  `IsScalarBarrier.bddBelow_deriv_Ici_of_convexOn`, `logScalarBarrier`,
  `deriv_realPart_logScalarBarrier`, `isScalarBarrier_logScalarBarrier`,
  `convexOn_realPart_logScalarBarrier`, `coordBarrier`, `barrierGrad`,
  `effectiveDom_coordBarrier`, `realPart_coordBarrier_eq_sum`, `contDiffAt_realPart_coordBarrier`,
  `hasGradientAt_realPart_coordBarrier`, `barrierGrad_apply`.
- Regularized subproblems `\eqref{eq:Pbcl}` and `\eqref{eq:Pproxy}`: `bclSubproblemObj`,
  `bclSubproblem`, `bclSubproblem_always_feasible`, `bclSubproblem_hasLICQ`,
  `proximalSubproblem`, `proximalSubproblem_always_feasible`, `proximalSubproblem_hasLICQ`,
  `isMinOn_bcl_iff_isMinOn_proximal`, `isLocalMinOn_bcl_iff_isLocalMinOn_proximal`.
- Barrier subproblem `\eqref{eq:PproxyBarrier}`: `bclBarrierObj`, `proximalBarrierExtObj`,
  `proximalBarrierObj`, `proximalBarrierEqCon`, `proximalBarrierEqCon_hasLICQ`,
  `IsSubproblemEpsKKT`, `gradient_proximalBarrierObj`, `adjoint_fderiv_proximalBarrierEqCon`,
  `gradient_proximalBarrierObj_add_adjoint`.

## Source correspondence

Formalizes Section 3 (`TeX/Text/approach.tex`, lines 6–36) of `arXiv:2210.15825v1`:
- `\label{eq:Pbcl}` and `\label{eq:Pproxy}` (lines 7–19): `bclSubproblemObj`,
  `bclSubproblem`, `bclSubproblem_always_feasible`, `bclSubproblem_hasLICQ`,
  `proximalSubproblem`, `proximalSubproblem_always_feasible`, `proximalSubproblem_hasLICQ`,
  `isMinOn_bcl_iff_isMinOn_proximal`, `isLocalMinOn_bcl_iff_isLocalMinOn_proximal`.
- Barriers $b_i, b$ (lines 23–26): `effectiveDom`, `realPart`, `IsScalarBarrier`,
  `logScalarBarrier`, `coordBarrier`, `barrierGrad`.
- `\label{eq:Pbarrier_BCL}` and `\label{eq:PproxyBarrier}` (lines 28–36): `bclBarrierObj`,
  `proximalBarrierExtObj`, `proximalBarrierObj`, `proximalBarrierEqCon`,
  `proximalBarrierEqCon_hasLICQ`, `IsSubproblemEpsKKT`,
  `gradient_proximalBarrierObj_add_adjoint`.

## Formalization notes

`TeX/Text/approach.tex` (line 23) specifies scalar barriers $b_i$ on $(0, \infty)$ with
$b_i' \le 0$; `IsScalarBarrier` makes $C^1$ regularity on $(0, \infty)$ explicit, and
`IsScalarBarrier.bddBelow_deriv_Ici_of_convexOn` records the convexity condition ensuring $b_i'$ is
bounded below on $[\delta, \infty)$ when iterates are only bounded away from $0$.
-/

@[expose] public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2210_15825

/-! ### 1. Extended-Real Scalar and Coordinate Barrier Functions -/

section ExtendedRealBarriers

/-- Effective domain `{x | φ x ≠ ⊤}` of `φ : α → WithTop ℝ`. -/
def effectiveDom {α : Type*} (φ : α → WithTop ℝ) : Set α := {x | φ x ≠ ⊤}
theorem effectiveDom_def {α : Type*} (φ : α → WithTop ℝ) : effectiveDom φ = {x | φ x ≠ ⊤} := rfl
@[simp, grind =] theorem mem_effectiveDom_iff {α : Type*} {φ : α → WithTop ℝ} {x : α} :
    x ∈ effectiveDom φ ↔ φ x ≠ ⊤ := Iff.rfl
/-- Decidability of `x ∈ effectiveDom φ` inherited from `DecidableEq (WithTop ℝ)`. -/
noncomputable instance instDecidableMemEffectiveDom {α : Type*} (φ : α → WithTop ℝ) (x : α) :
    Decidable (x ∈ effectiveDom φ) := inferInstanceAs (Decidable (φ x ≠ ⊤))

/-- Real-valued restriction of `φ : α → WithTop ℝ` (defaulting to `0` at `⊤`). -/
def realPart {α : Type*} (φ : α → WithTop ℝ) (x : α) : ℝ := (φ x).untopD 0
theorem realPart_def {α : Type*} (φ : α → WithTop ℝ) (x : α) : realPart φ x = (φ x).untopD 0 := rfl
@[simp] theorem coe_realPart_of_mem_effectiveDom {α : Type*} {φ : α → WithTop ℝ} {x : α}
    (hx : x ∈ effectiveDom φ) : ((realPart φ x : ℝ) : WithTop ℝ) = φ x := by
  rw [realPart_def]; cases h : φ x with | top => exact absurd h hx | coe _ => rfl
@[simp] theorem realPart_coe {α : Type*} (r : ℝ) (x : α) :
    realPart (fun _ : α ↦ (r : WithTop ℝ)) x = r := rfl
private lemma realPart_of_eq_coe {α : Type*} {φ : α → WithTop ℝ} {x : α} {r : ℝ}
    (h : φ x = (r : WithTop ℝ)) : realPart φ x = r := by rw [realPart_def, h]; rfl

/-- Scalar barrier on $(0, \infty)$: effective domain $(0, \infty)$, $C^1$ regularity on
$(0, \infty)$, blow-up $b_i(t) \to +\infty$ as $t \to 0^+$, and $b_i'(t) \le 0$ for $t > 0$. -/
def IsScalarBarrier (bi : ℝ → WithTop ℝ) : Prop :=
  effectiveDom bi = Set.Ioi 0 ∧ ContDiffOn ℝ 1 (realPart bi) (Set.Ioi 0) ∧
    Tendsto (realPart bi) (𝓝[>] (0 : ℝ)) atTop ∧ ∀ t > 0, deriv (realPart bi) t ≤ 0
theorem isScalarBarrier_def (bi : ℝ → WithTop ℝ) : IsScalarBarrier bi =
    (effectiveDom bi = Set.Ioi 0 ∧ ContDiffOn ℝ 1 (realPart bi) (Set.Ioi 0) ∧
      Tendsto (realPart bi) (𝓝[>] (0 : ℝ)) atTop ∧ ∀ t > 0, deriv (realPart bi) t ≤ 0) := rfl
@[simp, grind =] theorem isScalarBarrier_iff {bi : ℝ → WithTop ℝ} : IsScalarBarrier bi ↔
    effectiveDom bi = Set.Ioi 0 ∧ ContDiffOn ℝ 1 (realPart bi) (Set.Ioi 0) ∧
      Tendsto (realPart bi) (𝓝[>] (0 : ℝ)) atTop ∧ ∀ t > 0, deriv (realPart bi) t ≤ 0 := Iff.rfl

section ScalarBarrierProj
variable {bi : ℝ → WithTop ℝ}
theorem IsScalarBarrier.effectiveDom_eq (h : IsScalarBarrier bi) : effectiveDom bi = Set.Ioi 0 :=
  h.1
theorem IsScalarBarrier.contDiffOn (h : IsScalarBarrier bi) :
    ContDiffOn ℝ 1 (realPart bi) (Set.Ioi 0) := h.2.1
theorem IsScalarBarrier.tendsto_zero_right (h : IsScalarBarrier bi) :
    Tendsto (realPart bi) (𝓝[>] (0 : ℝ)) atTop := h.2.2.1
theorem IsScalarBarrier.deriv_nonpos (h : IsScalarBarrier bi) {t : ℝ} (ht : 0 < t) :
    deriv (realPart bi) t ≤ 0 := h.2.2.2 t ht
theorem IsScalarBarrier.differentiableAt (h : IsScalarBarrier bi) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (realPart bi) t :=
  (h.contDiffOn.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt one_ne_zero
theorem IsScalarBarrier.continuousOn_deriv (h : IsScalarBarrier bi) :
    ContinuousOn (deriv (realPart bi)) (Set.Ioi 0) := fun _ ht ↦
  ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.comp
    ((h.contDiffOn.contDiffAt (isOpen_Ioi.mem_nhds ht)).continuousAt_fderiv
      one_ne_zero)).continuousWithinAt
/-- Under convexity on $(0, \infty)$, the derivative is bounded below on $[\delta, \infty)$ for
every $\delta > 0$. -/
theorem IsScalarBarrier.bddBelow_deriv_Ici_of_convexOn (h : IsScalarBarrier bi)
    (hconv : ConvexOn ℝ (Set.Ioi 0) (realPart bi)) {δ : ℝ} (hδ : 0 < δ) :
    BddBelow (deriv (realPart bi) '' Set.Ici δ) := by
  have hmono := hconv.monotoneOn_deriv fun _ ht ↦ h.differentiableAt ht
  refine ⟨deriv (realPart bi) δ, ?_⟩; rintro _ ⟨t, ht, rfl⟩; exact hmono hδ (hδ.trans_le ht) ht
end ScalarBarrierProj

/-- Logarithmic scalar barrier $t \mapsto -\ln t$ for $t > 0$ and $+\infty$ for $t \le 0$. -/
noncomputable def logScalarBarrier : ℝ → WithTop ℝ :=
  fun t ↦ if 0 < t then ((-Real.log t : ℝ) : WithTop ℝ) else ⊤
theorem logScalarBarrier_def :
    logScalarBarrier = fun t ↦ if 0 < t then ((-Real.log t : ℝ) : WithTop ℝ) else ⊤ := rfl
@[simp, grind =] theorem logScalarBarrier_apply (t : ℝ) :
    logScalarBarrier t = if 0 < t then ((-Real.log t : ℝ) : WithTop ℝ) else ⊤ := rfl

private lemma realPart_logScalarBarrier_of_pos {t : ℝ} (ht : 0 < t) :
    realPart logScalarBarrier t = -Real.log t :=
  realPart_of_eq_coe (by rw [logScalarBarrier_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht h])

/-- Derivative formula `(realPart logScalarBarrier)'(t) = -t⁻¹` for `t > 0`. -/
theorem deriv_realPart_logScalarBarrier {t : ℝ} (ht : 0 < t) :
    deriv (realPart logScalarBarrier) t = -t⁻¹ := by
  have hev : realPart logScalarBarrier =ᶠ[𝓝 t] fun s ↦ -Real.log s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs; exact realPart_logScalarBarrier_of_pos hs
  exact (((Real.hasDerivAt_log ht.ne').neg).congr_of_eventuallyEq hev).deriv

/-- The logarithmic barrier `logScalarBarrier` satisfies `IsScalarBarrier`. -/
theorem isScalarBarrier_logScalarBarrier : IsScalarBarrier logScalarBarrier := by
  refine ⟨?_, ?_, ?_, fun t ht ↦ ?_⟩
  · ext t; simp only [mem_effectiveDom_iff, logScalarBarrier_apply, mem_Ioi]
    split_ifs with ht <;> simp [ht]
  · have hlog : ContDiffOn ℝ ∞ Real.log (Set.Ioi 0) :=
      Real.contDiffOn_log.mono fun _ ht ↦ ne_of_gt ht
    exact ((hlog.neg).of_le (by simp)).congr fun _ ht ↦ realPart_logScalarBarrier_of_pos ht
  · refine (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    exact (realPart_logScalarBarrier_of_pos ht).symm
  · rw [deriv_realPart_logScalarBarrier ht]; exact neg_nonpos.2 (inv_nonneg.2 ht.le)

/-- Convexity of `realPart logScalarBarrier` ($t \mapsto -\ln t$) on $(0, \infty)$. -/
theorem convexOn_realPart_logScalarBarrier :
    ConvexOn ℝ (Set.Ioi 0) (realPart logScalarBarrier) := by
  have hdiff : DifferentiableOn ℝ (realPart logScalarBarrier) (Set.Ioi 0) :=
    fun _ ht ↦ (isScalarBarrier_logScalarBarrier.differentiableAt ht).differentiableWithinAt
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi 0) hdiff.continuousOn
    (by rwa [interior_Ioi]) fun x hx y _ hxy ↦ ?_
  have hx_pos : 0 < x := by rwa [interior_Ioi] at hx
  rw [deriv_realPart_logScalarBarrier hx_pos, deriv_realPart_logScalarBarrier (hx_pos.trans_le hxy)]
  exact neg_le_neg (inv_anti₀ hx_pos hxy)

private lemma finset_sum_ne_top_iff {ι : Type*} (s : Finset ι) (g : ι → WithTop ℝ) :
    ∑ i ∈ s, g i ≠ ⊤ ↔ ∀ i ∈ s, g i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih =>
    simp only [Finset.sum_insert ha, ne_eq, WithTop.add_eq_top, not_or, Finset.forall_mem_insert]
    exact and_congr_right' ih

private lemma withTop_coe_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : WithTop ℝ) = ∑ i ∈ s, (g i : WithTop ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, WithTop.coe_add, ih]

/-- Separable coordinate barrier $b(x) = \sum_{i=1}^n b_i(x_i)$ on `EuclideanSpace ℝ (Fin n)`. -/
def coordBarrier {n : ℕ} (b : Fin n → ℝ → WithTop ℝ) (x : EuclideanSpace ℝ (Fin n)) : WithTop ℝ :=
  ∑ i : Fin n, b i (x.ofLp i)
theorem coordBarrier_def {n : ℕ} (b : Fin n → ℝ → WithTop ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    coordBarrier b x = ∑ i : Fin n, b i (x.ofLp i) := rfl
@[simp, grind =] theorem coordBarrier_apply {n : ℕ} (b : Fin n → ℝ → WithTop ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : coordBarrier b x = ∑ i : Fin n, b i (x.ofLp i) := rfl

/-- Euclidean gradient $\nabla b(x)$ of `realPart (coordBarrier b)`. -/
noncomputable def barrierGrad {n : ℕ} (b : Fin n → ℝ → WithTop ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := ∇ (realPart (coordBarrier b)) x
theorem barrierGrad_def {n : ℕ} (b : Fin n → ℝ → WithTop ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    barrierGrad b x = ∇ (realPart (coordBarrier b)) x := rfl

private lemma isOpen_posOrthant (n : ℕ) :
    IsOpen {y : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < y.ofLp i} := by
  have heq : {y : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < y.ofLp i} =
      ⋂ i : Fin n, (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp i) ⁻¹' Ioi 0 := by ext y; simp
  rw [heq]; exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

section CoordBarrierTheory
variable {n : ℕ} {b : Fin n → ℝ → WithTop ℝ}

/-- Effective domain of `coordBarrier b` is the strictly positive orthant when each `b i` is a
scalar barrier. -/
theorem effectiveDom_coordBarrier (hb : ∀ i, IsScalarBarrier (b i)) :
    effectiveDom (coordBarrier b) = {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 < x.ofLp i} := by
  ext x; rw [mem_effectiveDom_iff, coordBarrier_apply, finset_sum_ne_top_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi : x.ofLp i ∈ effectiveDom (b i) := h i (Finset.mem_univ i)
    rwa [(hb i).effectiveDom_eq] at hi
  · change x.ofLp i ∈ effectiveDom (b i); rw [(hb i).effectiveDom_eq]; exact h i

/-- Finite-sum formula for `realPart (coordBarrier b) x` on the strictly positive orthant. -/
theorem realPart_coordBarrier_eq_sum (hb : ∀ i, IsScalarBarrier (b i))
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, 0 < x.ofLp i) :
    realPart (coordBarrier b) x = ∑ i : Fin n, realPart (b i) (x.ofLp i) := by
  refine realPart_of_eq_coe ?_; rw [coordBarrier_apply, withTop_coe_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : x.ofLp i ∈ effectiveDom (b i) := by rw [(hb i).effectiveDom_eq]; exact hx i
  exact (coe_realPart_of_mem_effectiveDom hi).symm

/-- Local $C^1$ regularity of `realPart (coordBarrier b)` at any strictly positive `x`. -/
theorem contDiffAt_realPart_coordBarrier (hb : ∀ i, IsScalarBarrier (b i))
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, 0 < x.ofLp i) :
    ContDiffAt ℝ 1 (realPart (coordBarrier b)) x := by
  have hev : realPart (coordBarrier b) =ᶠ[𝓝 x]
      fun y ↦ ∑ i : Fin n, realPart (b i) (y.ofLp i) := by
    filter_upwards [(isOpen_posOrthant n).mem_nhds hx] with y hy
    exact realPart_coordBarrier_eq_sum hb hy
  have hsum : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, realPart (b i) (y.ofLp i)) x := ContDiffAt.sum fun i _ ↦ by
    let p : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
    exact ContDiffAt.comp (g := realPart (b i)) x
      ((hb i).contDiffOn.contDiffAt (isOpen_Ioi.mem_nhds (hx i))) (p.contDiff (n := 1)).contDiffAt
  exact hsum.congr_of_eventuallyEq hev

/-- Gradient formula `HasGradientAt` for `realPart (coordBarrier b)` at strictly positive `x`. -/
theorem hasGradientAt_realPart_coordBarrier (hb : ∀ i, IsScalarBarrier (b i))
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, 0 < x.ofLp i) :
    HasGradientAt (realPart (coordBarrier b))
      (WithLp.toLp 2 (fun i ↦ deriv (realPart (b i)) (x.ofLp i))) x := by
  have hev : realPart (coordBarrier b) =ᶠ[𝓝 x]
      fun y ↦ ∑ i : Fin n, realPart (b i) (y.ofLp i) := by
    filter_upwards [(isOpen_posOrthant n).mem_nhds hx] with y hy
    exact realPart_coordBarrier_eq_sum hb hy
  have hsum_vec : WithLp.toLp 2 (fun i ↦ deriv (realPart (b i)) (x.ofLp i)) =
      ∑ i : Fin n, deriv (realPart (b i)) (x.ofLp i) • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  rw [hsum_vec, hasGradientAt_iff_hasFDerivAt, map_sum]
  refine (HasFDerivAt.fun_sum fun i _ ↦ ?_).congr_of_eventuallyEq hev
  rw [map_smul]
  exact (((hb i).differentiableAt (hx i)).hasDerivAt).comp_hasFDerivAt x
    (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_coord i x))

@[simp] theorem barrierGrad_apply (hb : ∀ i, IsScalarBarrier (b i))
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, 0 < x.ofLp i) (i : Fin n) :
    (barrierGrad b x).ofLp i = deriv (realPart (b i)) (x.ofLp i) := by
  rw [barrierGrad_def, (hasGradientAt_realPart_coordBarrier hb hx).gradient]
end CoordBarrierTheory
end ExtendedRealBarriers

/-! ### 2. Regularized Subproblems (`\eqref{eq:Pbcl}`, `\eqref{eq:Pproxy}`,
`\eqref{eq:PproxyBarrier}`) -/

private noncomputable def prodFstL (n m : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

private noncomputable def prodSndL (n m : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
      EuclideanSpace ℝ (Fin m) :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

private lemma prodFstL_eq {n m : ℕ}
    (w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    prodFstL n m w = w.ofLp.1 := rfl
private lemma prodSndL_eq {n m : ℕ}
    (w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    prodSndL n m w = w.ofLp.2 := rfl

private lemma hasFDerivAt_proximalEqCon {n m : ℕ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (ρ : ℝ)
    (yHat : EuclideanSpace ℝ (Fin m))
    {w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hc : DifferentiableAt ℝ c w.ofLp.1) :
    HasFDerivAt (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
        c z.ofLp.1 + ρ • (yHat - z.ofLp.2))
      ((fderiv ℝ c w.ofLp.1).comp (prodFstL n m) - ρ • prodSndL n m) w := by
  have hc_part := hc.hasFDerivAt.comp w (prodFstL n m).hasFDerivAt
  have hlin_part : HasFDerivAt
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
        ρ • (yHat - z.ofLp.2))
      (0 - ρ • prodSndL n m) w := by
    have hsub := (hasFDerivAt_const (ρ • yHat) w).fun_sub (ρ • prodSndL n m).hasFDerivAt
    have hfun : (fun z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
        ρ • yHat - (ρ • prodSndL n m) z) = fun z ↦ ρ • (yHat - z.ofLp.2) := by
      ext z i; simp [prodSndL_eq, smul_sub]
    rwa [hfun] at hsub
  convert hc_part.fun_add hlin_part using 1
  · ext z i; simp [prodFstL_eq]
  · rw [zero_sub, sub_eq_add_neg]

section RegularizedSubproblems
variable {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
  (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ρ : ℝ)
  (yHat : EuclideanSpace ℝ (Fin m))

/-- Bound-constrained Lagrangian (BCL) objective $f(x) + \frac{1}{2\rho}\|c(x) + \rho\hat{y}\|^2$.
-/
noncomputable def bclSubproblemObj (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x + (1 / (2 * ρ)) * ‖c x + ρ • yHat‖ ^ 2
theorem bclSubproblemObj_def (x : EuclideanSpace ℝ (Fin n)) :
    bclSubproblemObj f c ρ yHat x = f x + (1 / (2 * ρ)) * ‖c x + ρ • yHat‖ ^ 2 := rfl
@[simp, grind =] theorem bclSubproblemObj_apply (x : EuclideanSpace ℝ (Fin n)) :
    bclSubproblemObj f c ρ yHat x = f x + (1 / (2 * ρ)) * ‖c x + ρ • yHat‖ ^ 2 := rfl

/-- Bound-constrained Lagrangian (BCL) subproblem
$\min_{x \ge 0} \{ f(x) + \frac{1}{2\rho}\|c(x) + \rho\hat{y}\|^2 \}$ (`\eqref{eq:Pbcl}`). -/
noncomputable def bclSubproblem :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) Empty (Fin n) :=
  ⟨bclSubproblemObj f c ρ yHat, Empty.elim, fun j x ↦ x.ofLp j⟩
theorem bclSubproblem_def : bclSubproblem f c ρ yHat =
    ⟨bclSubproblemObj f c ρ yHat, Empty.elim, fun j x ↦ x.ofLp j⟩ := rfl
@[simp, grind =] theorem bclSubproblem_obj (x : EuclideanSpace ℝ (Fin n)) :
    (bclSubproblem f c ρ yHat).obj x = bclSubproblemObj f c ρ yHat x := rfl
@[simp, grind =] theorem bclSubproblem_ineqCon (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    (bclSubproblem f c ρ yHat).ineqCon j x = x.ofLp j := rfl

/-- Proximally regularized subproblem $\min_{x,\lambda} \{ f(x) + \frac{\rho}{2}\|\lambda\|^2
\mid c(x) + \rho(\hat{y} - \lambda) = 0,\ x \ge 0 \}$. -/
noncomputable def proximalSubproblem :
    Optimization.NonlinearProgram
      (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) (Fin m) (Fin n) :=
  ⟨fun w ↦ f w.ofLp.1 + (ρ / 2) * ‖w.ofLp.2‖ ^ 2,
   fun i w ↦ (c w.ofLp.1 + ρ • (yHat - w.ofLp.2)).ofLp i,
   fun j w ↦ w.ofLp.1.ofLp j⟩
theorem proximalSubproblem_def : proximalSubproblem f c ρ yHat =
    ⟨fun w ↦ f w.ofLp.1 + (ρ / 2) * ‖w.ofLp.2‖ ^ 2,
     fun i w ↦ (c w.ofLp.1 + ρ • (yHat - w.ofLp.2)).ofLp i,
     fun j w ↦ w.ofLp.1.ofLp j⟩ := rfl
@[simp, grind =] theorem proximalSubproblem_obj
    (w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    (proximalSubproblem f c ρ yHat).obj w = f w.ofLp.1 + (ρ / 2) * ‖w.ofLp.2‖ ^ 2 := rfl
@[simp, grind =] theorem proximalSubproblem_eqCon (i : Fin m)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    (proximalSubproblem f c ρ yHat).eqCon i w =
      (c w.ofLp.1 + ρ • (yHat - w.ofLp.2)).ofLp i := rfl
@[simp, grind =] theorem proximalSubproblem_ineqCon (j : Fin n)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    (proximalSubproblem f c ρ yHat).ineqCon j w = w.ofLp.1.ofLp j := rfl
end RegularizedSubproblems

section RegularizedSubproblemProps
variable {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {ρ : ℝ}
  {yHat : EuclideanSpace ℝ (Fin m)}

/-- Feasibility characterization for `bclSubproblem f c ρ yHat`. -/
theorem bclSubproblem_isFeasible_iff {x : EuclideanSpace ℝ (Fin n)} :
    (bclSubproblem f c ρ yHat).IsFeasible x ↔ ∀ j, 0 ≤ x.ofLp j := by
  rw [Optimization.NonlinearProgram.isFeasible_iff]; simp

/-- Universal feasibility of the BCL subproblem `\eqref{eq:Pbcl}`: `x = 0` is always feasible
(without any feasibility assumption on `(P)`). -/
theorem bclSubproblem_always_feasible :
    ∃ x, (bclSubproblem f c ρ yHat).IsFeasible x :=
  ⟨0, bclSubproblem_isFeasible_iff.2 fun j ↦ by simp⟩

/-- Universal LICQ of the BCL subproblem `\eqref{eq:Pbcl}` at every point `x`. -/
theorem bclSubproblem_hasLICQ (x : EuclideanSpace ℝ (Fin n)) :
    (bclSubproblem f c ρ yHat).HasLICQ x := by
  rw [Optimization.NonlinearProgram.hasLICQ_iff, Fintype.linearIndependent_iff]
  intro g hg s
  rcases s with i | j
  · exact i.elim
  · let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j.1 (1 : ℝ)
    have h0 := congr_arg (fun L ↦ L v) hg
    rw [Fintype.sum_sum_type] at h0
    have hineq : ∀ k : Fin n,
        fderiv ℝ ((bclSubproblem f c ρ yHat).ineqCon k) x = EuclideanSpace.proj (𝕜 := ℝ) k :=
      fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.fderiv
    have hsum : (∑ u : {k // (bclSubproblem f c ρ yHat).ineqCon k x = 0},
        if (u : Fin n) = j.1 then g (Sum.inr u) else 0) = 0 := by
      simpa [v, hineq] using h0
    rwa [Finset.sum_eq_single j (fun u _ hne ↦ ite_eq_right (Subtype.coe_ne_coe.2 hne))
      (fun h ↦ absurd (Finset.mem_univ j) h), ite_eq_left rfl] at hsum

/-- Feasibility characterization for `proximalSubproblem f c ρ yHat`. -/
theorem proximalSubproblem_isFeasible_iff
    {w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))} :
    (proximalSubproblem f c ρ yHat).IsFeasible w ↔
      (∀ j, 0 ≤ w.ofLp.1.ofLp j) ∧ c w.ofLp.1 + ρ • (yHat - w.ofLp.2) = 0 := by
  rw [Optimization.NonlinearProgram.isFeasible_iff, and_comm]
  refine and_congr Iff.rfl ?_; rw [PiLp.ext_iff]; simp

/-- Universal feasibility: for any `ρ ≠ 0`, `proximalSubproblem f c ρ yHat` is always feasible
(without any feasibility assumption on the original program `(P)`). -/
theorem proximalSubproblem_always_feasible (hρ : ρ ≠ 0) :
    ∃ w, (proximalSubproblem f c ρ yHat).IsFeasible w := by
  refine ⟨WithLp.toLp 2 (0, yHat + ρ⁻¹ • c 0), proximalSubproblem_isFeasible_iff.2 ⟨?_, ?_⟩⟩
  · intro j; simp
  · ext i
    simp only [sub_add_cancel_left, smul_neg, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.zero_apply]
    rw [← mul_assoc, mul_inv_cancel₀ hρ, one_mul, add_neg_cancel]

/-- Universal LICQ: for any `ρ ≠ 0` and differentiable `c`, `proximalSubproblem f c ρ yHat`
satisfies LICQ at every point `w`. -/
theorem proximalSubproblem_hasLICQ (hρ : ρ ≠ 0)
    {w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hc : DifferentiableAt ℝ c w.ofLp.1) :
    (proximalSubproblem f c ρ yHat).HasLICQ w := by
  rw [Optimization.NonlinearProgram.hasLICQ_iff, Fintype.linearIndependent_iff]
  intro g hg
  have heq_fderiv : ∀ i : Fin m,
      fderiv ℝ ((proximalSubproblem f c ρ yHat).eqCon i) w =
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp
          ((fderiv ℝ c w.ofLp.1).comp (prodFstL n m) - ρ • prodSndL n m) := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp w
      (hasFDerivAt_proximalEqCon ρ yHat hc)).fderiv
  have hineq_fderiv : ∀ j : Fin n,
      fderiv ℝ ((proximalSubproblem f c ρ yHat).ineqCon j) w =
        (EuclideanSpace.proj (𝕜 := ℝ) j).comp (prodFstL n m) := fun j ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp w (prodFstL n m).hasFDerivAt).fderiv
  have hα : ∀ i : Fin m, g (Sum.inl i) = 0 := fun i₀ ↦ by
    let v : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
      WithLp.toLp 2 (0, EuclideanSpace.single i₀ (1 : ℝ))
    have h0 := congr_arg (fun L ↦ L v) hg
    rw [Fintype.sum_sum_type] at h0
    simp only [heq_fderiv, hineq_fderiv] at h0
    simpa [v, prodFstL_eq, prodSndL_eq, hρ] using h0
  intro s
  rcases s with i | j
  · exact hα i
  · let v : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
      WithLp.toLp 2 (EuclideanSpace.single j.1 (1 : ℝ), 0)
    have h0 := congr_arg (fun L ↦ L v) hg
    rw [Fintype.sum_sum_type] at h0
    simp only [hα, zero_smul, Finset.sum_const_zero, zero_add, hineq_fderiv] at h0
    have hsum : (∑ x : {j // (proximalSubproblem f c ρ yHat).ineqCon j w = 0},
        if (x : Fin n) = j.1 then g (Sum.inr x) else 0) = 0 := by
      simpa [v, prodFstL_eq] using h0
    rwa [Finset.sum_eq_single j (fun x _ hne ↦ ite_eq_right (Subtype.coe_ne_coe.2 hne))
      (fun h ↦ absurd (Finset.mem_univ j) h), ite_eq_left rfl] at hsum

/-- Objective equivalence on the feasible set of `proximalSubproblem f c ρ yHat` when `ρ ≠ 0`. -/
theorem proximalSubproblem_obj_eq_bcl (hρ : ρ ≠ 0)
    {w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hw : c w.ofLp.1 + ρ • (yHat - w.ofLp.2) = 0) :
    (proximalSubproblem f c ρ yHat).obj w = bclSubproblemObj f c ρ yHat w.ofLp.1 := by
  have hlam : w.ofLp.2 = yHat + ρ⁻¹ • c w.ofLp.1 := by
    ext i
    have hi := congr_arg (fun u : EuclideanSpace ℝ (Fin m) ↦ u.ofLp i) hw
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply] at hi
    calc w.ofLp.2.ofLp i = ρ⁻¹ * (ρ * w.ofLp.2.ofLp i) := by field_simp [hρ]
      _ = yHat.ofLp i + ρ⁻¹ * (c w.ofLp.1).ofLp i := by
          have : ρ * w.ofLp.2.ofLp i = (c w.ofLp.1).ofLp i + ρ * yHat.ofLp i := by linarith
          rw [this]; field_simp [hρ]; ring
  rw [proximalSubproblem_obj, bclSubproblemObj_apply, hlam]
  have hnorm : ‖yHat + ρ⁻¹ • c w.ofLp.1‖ ^ 2 = (ρ⁻¹) ^ 2 * ‖c w.ofLp.1 + ρ • yHat‖ ^ 2 := by
    have heq : yHat + ρ⁻¹ • c w.ofLp.1 = ρ⁻¹ • (c w.ofLp.1 + ρ • yHat) := by
      ext i; simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]; field_simp [hρ]; ring
    rw [heq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hnorm]; congr 1; field_simp [hρ]

/-- Global minimizer equivalence between the BCL subproblem `\eqref{eq:Pbcl}` and the proximal
regularized subproblem `\eqref{eq:Pproxy}` when `ρ > 0`. -/
theorem isMinOn_bcl_iff_isMinOn_proximal (hρ : 0 < ρ) {xStar : EuclideanSpace ℝ (Fin n)} :
    IsMinOn (bclSubproblemObj f c ρ yHat) {x | ∀ j, 0 ≤ x.ofLp j} xStar ↔
      IsMinOn (proximalSubproblem f c ρ yHat).obj (proximalSubproblem f c ρ yHat).feasibleSet
        (WithLp.toLp 2 (xStar, yHat + ρ⁻¹ • c xStar)) := by
  have hwStar_eq : c xStar + ρ • (yHat - (yHat + ρ⁻¹ • c xStar)) = 0 := by
    ext i
    simp only [sub_add_cancel_left, smul_neg, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.zero_apply]
    rw [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul, add_neg_cancel]
  have hwStar_obj : (proximalSubproblem f c ρ yHat).obj
      (WithLp.toLp 2 (xStar, yHat + ρ⁻¹ • c xStar)) = bclSubproblemObj f c ρ yHat xStar :=
    proximalSubproblem_obj_eq_bcl hρ.ne' hwStar_eq
  refine ⟨fun hmin w hw ↦ ?_, fun hmin x hx ↦ ?_⟩
  · obtain ⟨hxw, hcw⟩ := proximalSubproblem_isFeasible_iff.1
      ((Optimization.NonlinearProgram.mem_feasibleSet_iff _).1 hw)
    change (proximalSubproblem f c ρ yHat).obj
        (WithLp.toLp 2 (xStar, yHat + ρ⁻¹ • c xStar)) ≤
      (proximalSubproblem f c ρ yHat).obj w
    rw [hwStar_obj, proximalSubproblem_obj_eq_bcl hρ.ne' hcw]
    exact hmin hxw
  · let w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
      WithLp.toLp 2 (x, yHat + ρ⁻¹ • c x)
    have hw_eq : c w.ofLp.1 + ρ • (yHat - w.ofLp.2) = 0 := by
      ext i
      simp only [w, sub_add_cancel_left, smul_neg, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
        smul_eq_mul, PiLp.zero_apply]
      rw [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul, add_neg_cancel]
    have hw_feas : w ∈ (proximalSubproblem f c ρ yHat).feasibleSet :=
      (Optimization.NonlinearProgram.mem_feasibleSet_iff _).2
        (proximalSubproblem_isFeasible_iff.2 ⟨hx, hw_eq⟩)
    have hle := hmin hw_feas
    change (proximalSubproblem f c ρ yHat).obj
        (WithLp.toLp 2 (xStar, yHat + ρ⁻¹ • c xStar)) ≤
      (proximalSubproblem f c ρ yHat).obj w at hle
    rwa [hwStar_obj, proximalSubproblem_obj_eq_bcl hρ.ne' hw_eq] at hle

/-- Local minimizer equivalence between the BCL subproblem `\eqref{eq:Pbcl}` and the proximal
regularized subproblem `\eqref{eq:Pproxy}` when `ρ > 0` and `c` is continuous. -/
theorem isLocalMinOn_bcl_iff_isLocalMinOn_proximal (hρ : 0 < ρ) (hc : Continuous c)
    {xStar : EuclideanSpace ℝ (Fin n)} :
    IsLocalMinOn (bclSubproblem f c ρ yHat).obj (bclSubproblem f c ρ yHat).feasibleSet xStar ↔
      IsLocalMinOn (proximalSubproblem f c ρ yHat).obj (proximalSubproblem f c ρ yHat).feasibleSet
        (WithLp.toLp 2 (xStar, yHat + ρ⁻¹ • c xStar)) := by
  let wStar : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    WithLp.toLp 2 (xStar, yHat + ρ⁻¹ • c xStar)
  have hwStar_eq : c xStar + ρ • (yHat - (yHat + ρ⁻¹ • c xStar)) = 0 := by
    ext i
    simp only [sub_add_cancel_left, smul_neg, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.zero_apply]
    rw [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul, add_neg_cancel]
  have hwStar_obj : (proximalSubproblem f c ρ yHat).obj wStar =
      (bclSubproblem f c ρ yHat).obj xStar := by
    rw [bclSubproblem_obj]
    exact proximalSubproblem_obj_eq_bcl hρ.ne' hwStar_eq
  refine ⟨fun hmin ↦ ?_, fun hmin ↦ ?_⟩
  · rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
    have hcont : Continuous
        (prodFstL n m : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
          EuclideanSpace ℝ (Fin n)) := (prodFstL n m).continuous
    filter_upwards [hcont.continuousAt.tendsto.eventually hmin] with w hw hw_feas
    obtain ⟨hxw, hcw⟩ := proximalSubproblem_isFeasible_iff.1
      ((Optimization.NonlinearProgram.mem_feasibleSet_iff _).1 hw_feas)
    have hw_bcl : w.ofLp.1 ∈ (bclSubproblem f c ρ yHat).feasibleSet :=
      (Optimization.NonlinearProgram.mem_feasibleSet_iff _).2 (bclSubproblem_isFeasible_iff.2 hxw)
    change (proximalSubproblem f c ρ yHat).obj wStar ≤ (proximalSubproblem f c ρ yHat).obj w
    rw [hwStar_obj, proximalSubproblem_obj_eq_bcl hρ.ne' hcw, ← bclSubproblem_obj f c ρ yHat]
    exact hw hw_bcl
  · rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
    let lift : EuclideanSpace ℝ (Fin n) →
        WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
      fun x ↦ WithLp.toLp 2 (x, yHat + ρ⁻¹ • c x)
    have hcont : Continuous lift :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))).symm.continuous.comp
        (continuous_id.prodMk (continuous_const.add (hc.const_smul ρ⁻¹)))
    filter_upwards [hcont.continuousAt.tendsto.eventually hmin] with x hx hx_feas
    have hxw : ∀ j, 0 ≤ x.ofLp j :=
      bclSubproblem_isFeasible_iff.1
        ((Optimization.NonlinearProgram.mem_feasibleSet_iff _).1 hx_feas)
    have hlift_eq : c (lift x).ofLp.1 + ρ • (yHat - (lift x).ofLp.2) = 0 := by
      ext i
      simp only [lift, sub_add_cancel_left, smul_neg, PiLp.add_apply, PiLp.neg_apply,
        PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      rw [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul, add_neg_cancel]
    have hlift_feas : lift x ∈ (proximalSubproblem f c ρ yHat).feasibleSet :=
      (Optimization.NonlinearProgram.mem_feasibleSet_iff _).2
        (proximalSubproblem_isFeasible_iff.2 ⟨hxw, hlift_eq⟩)
    have hle := hx hlift_feas
    change (proximalSubproblem f c ρ yHat).obj wStar ≤
      (proximalSubproblem f c ρ yHat).obj (lift x) at hle
    rwa [hwStar_obj, proximalSubproblem_obj_eq_bcl hρ.ne' hlift_eq,
      ← bclSubproblem_obj f c ρ yHat] at hle
end RegularizedSubproblemProps

/-! ### 3. Regularized Barrier Subproblem (`\eqref{eq:Pbarrier_BCL}` and `\eqref{eq:PproxyBarrier}`)
-/

section SubproblemObjDefs
variable {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
  (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
  (b : Fin n → ℝ → WithTop ℝ) (ρ μ : ℝ) (yHat : EuclideanSpace ℝ (Fin m))
  (w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))

/-- Real-valued BCL barrier objective $f(x) + \frac{1}{2\rho}\|c(x) + \rho\hat{y}\|^2 + \mu b(x)$.
-/
noncomputable def bclBarrierObj (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  bclSubproblemObj f c ρ yHat x + μ * realPart (coordBarrier b) x
theorem bclBarrierObj_def (x : EuclideanSpace ℝ (Fin n)) :
    bclBarrierObj f c b ρ μ yHat x =
      bclSubproblemObj f c ρ yHat x + μ * realPart (coordBarrier b) x := rfl
@[simp, grind =] theorem bclBarrierObj_apply (x : EuclideanSpace ℝ (Fin n)) :
    bclBarrierObj f c b ρ μ yHat x =
      bclSubproblemObj f c ρ yHat x + μ * realPart (coordBarrier b) x := rfl

/-- Extended-real objective $f(x) + \frac{\rho}{2} \|\lambda\|^2 + \mu b(x)$ of the proximally
regularized barrier subproblem. -/
noncomputable def proximalBarrierExtObj : WithTop ℝ :=
  ((f w.ofLp.1 + (ρ / 2) * ‖w.ofLp.2‖ ^ 2 : ℝ) : WithTop ℝ) +
    if w.ofLp.1 ∈ effectiveDom (coordBarrier b) then
      ((μ * realPart (coordBarrier b) w.ofLp.1 : ℝ) : WithTop ℝ) else ⊤
theorem proximalBarrierExtObj_def : proximalBarrierExtObj f b ρ μ w =
    ((f w.ofLp.1 + (ρ / 2) * ‖w.ofLp.2‖ ^ 2 : ℝ) : WithTop ℝ) +
      if w.ofLp.1 ∈ effectiveDom (coordBarrier b) then
        ((μ * realPart (coordBarrier b) w.ofLp.1 : ℝ) : WithTop ℝ) else ⊤ := rfl
@[simp, grind =] theorem proximalBarrierExtObj_apply : proximalBarrierExtObj f b ρ μ w =
    ((f w.ofLp.1 + (ρ / 2) * ‖w.ofLp.2‖ ^ 2 : ℝ) : WithTop ℝ) +
      if w.ofLp.1 ∈ effectiveDom (coordBarrier b) then
        ((μ * realPart (coordBarrier b) w.ofLp.1 : ℝ) : WithTop ℝ) else ⊤ := rfl

/-- Real-valued objective $f(x) + \frac{\rho}{2} \|\lambda\|^2 + \mu \mathrm{realPart}(b)(x)$ of
the regularized barrier subproblem. -/
noncomputable def proximalBarrierObj : ℝ :=
  f w.ofLp.1 + (ρ / 2) * ‖w.ofLp.2‖ ^ 2 + μ * realPart (coordBarrier b) w.ofLp.1
theorem proximalBarrierObj_def : proximalBarrierObj f b ρ μ w =
    f w.ofLp.1 + (ρ / 2) * ‖w.ofLp.2‖ ^ 2 + μ * realPart (coordBarrier b) w.ofLp.1 := rfl
@[simp, grind =] theorem proximalBarrierObj_apply : proximalBarrierObj f b ρ μ w =
    f w.ofLp.1 + (ρ / 2) * ‖w.ofLp.2‖ ^ 2 + μ * realPart (coordBarrier b) w.ofLp.1 := rfl
end SubproblemObjDefs

section SubproblemEqConDefs
variable {n m : ℕ} (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ρ : ℝ)
  (yHat : EuclideanSpace ℝ (Fin m))
  (w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))

/-- Equality constraint map $(x, \lambda) \mapsto c(x) + \rho (\hat{y} - \lambda)$. -/
def proximalBarrierEqCon : EuclideanSpace ℝ (Fin m) := c w.ofLp.1 + ρ • (yHat - w.ofLp.2)
theorem proximalBarrierEqCon_def :
    proximalBarrierEqCon c ρ yHat w = c w.ofLp.1 + ρ • (yHat - w.ofLp.2) := rfl
@[simp, grind =] theorem proximalBarrierEqCon_apply :
    proximalBarrierEqCon c ρ yHat w = c w.ofLp.1 + ρ • (yHat - w.ofLp.2) := rfl
end SubproblemEqConDefs

section SubproblemTheory
variable {n m : ℕ}

/-- Effective domain of `proximalBarrierExtObj f b ρ μ` consists of pairs `(x, λ)` with
`x ∈ effectiveDom (coordBarrier b)`. -/
theorem effectiveDom_proximalBarrierExtObj (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (b : Fin n → ℝ → WithTop ℝ) (ρ μ : ℝ) :
    effectiveDom (proximalBarrierExtObj (m := m) f b ρ μ) =
      {w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) |
        w.ofLp.1 ∈ effectiveDom (coordBarrier b)} := by
  ext w; change proximalBarrierExtObj f b ρ μ w ≠ ⊤ ↔ w.ofLp.1 ∈ effectiveDom (coordBarrier b)
  rw [proximalBarrierExtObj_apply]; split_ifs with hw
  · rw [← WithTop.coe_add]; exact ⟨fun _ ↦ hw, fun _ ↦ WithTop.coe_ne_top⟩
  · exact ⟨fun h ↦ absurd (WithTop.add_top _) h, fun h ↦ absurd h hw⟩

/-- Agreement of `realPart (proximalBarrierExtObj f b ρ μ)` with `proximalBarrierObj f b ρ μ` on
its effective domain. -/
theorem realPart_proximalBarrierExtObj_of_mem_effectiveDom {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {b : Fin n → ℝ → WithTop ℝ} {ρ μ : ℝ}
    {w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hw : w ∈ effectiveDom (proximalBarrierExtObj f b ρ μ)) :
    realPart (proximalBarrierExtObj f b ρ μ) w = proximalBarrierObj f b ρ μ w := by
  have hx : w.ofLp.1 ∈ effectiveDom (coordBarrier b) := by
    rwa [effectiveDom_proximalBarrierExtObj] at hw
  refine realPart_of_eq_coe ?_; rw [proximalBarrierExtObj_apply]
  split_ifs; rw [← WithTop.coe_add, proximalBarrierObj_apply]

/-- Surjectivity of the Jacobian of `proximalBarrierEqCon c ρ yHat` (LICQ for the equality-only
barrier subproblem `\eqref{eq:PproxyBarrier}`) at every point whenever `ρ ≠ 0`. -/
theorem proximalBarrierEqCon_hasLICQ
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {ρ : ℝ}
    {yHat : EuclideanSpace ℝ (Fin m)} (hρ : ρ ≠ 0)
    {w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hc : DifferentiableAt ℝ c w.ofLp.1) :
    LinearIndependent ℝ
      (fun i : Fin m ↦ fderiv ℝ (fun z ↦ (proximalBarrierEqCon c ρ yHat z).ofLp i) w) := by
  rw [Fintype.linearIndependent_iff]
  intro α hα i₀
  have heq_fderiv : ∀ i : Fin m,
      fderiv ℝ (fun z ↦ (proximalBarrierEqCon c ρ yHat z).ofLp i) w =
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp
          ((fderiv ℝ c w.ofLp.1).comp (prodFstL n m) - ρ • prodSndL n m) := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp w
      (hasFDerivAt_proximalEqCon ρ yHat hc)).fderiv
  let v : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    WithLp.toLp 2 (0, EuclideanSpace.single i₀ (1 : ℝ))
  have h0 := congr_arg (fun L ↦ L v) hα
  simp only [heq_fderiv] at h0
  simpa [v, prodFstL_eq, prodSndL_eq, hρ] using h0

/-- Approximate $\varepsilon$-KKT stationarity of `(x, lam)` with multiplier `y` for the
regularized barrier subproblem. -/
def IsSubproblemEpsKKT (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (b : Fin n → ℝ → WithTop ℝ)
    (ρ μ : ℝ) (yHat : EuclideanSpace ℝ (Fin m)) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam y : EuclideanSpace ℝ (Fin m)) : Prop :=
  x ∈ effectiveDom (coordBarrier b) ∧
    ‖∇ (proximalBarrierObj f b ρ μ) (WithLp.toLp 2 (x, lam)) +
      (fderiv ℝ (proximalBarrierEqCon c ρ yHat) (WithLp.toLp 2 (x, lam))).adjoint y‖ ≤ ε ∧
    ‖proximalBarrierEqCon c ρ yHat (WithLp.toLp 2 (x, lam))‖ ≤ ε
theorem isSubproblemEpsKKT_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (b : Fin n → ℝ → WithTop ℝ)
    (ρ μ : ℝ) (yHat : EuclideanSpace ℝ (Fin m)) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam y : EuclideanSpace ℝ (Fin m)) : IsSubproblemEpsKKT f c b ρ μ yHat ε x lam y =
      (x ∈ effectiveDom (coordBarrier b) ∧
        ‖∇ (proximalBarrierObj f b ρ μ) (WithLp.toLp 2 (x, lam)) +
          (fderiv ℝ (proximalBarrierEqCon c ρ yHat) (WithLp.toLp 2 (x, lam))).adjoint y‖ ≤ ε ∧
        ‖proximalBarrierEqCon c ρ yHat (WithLp.toLp 2 (x, lam))‖ ≤ ε) := rfl
@[simp, grind =] theorem isSubproblemEpsKKT_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {b : Fin n → ℝ → WithTop ℝ}
    {ρ μ : ℝ} {yHat : EuclideanSpace ℝ (Fin m)} {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {lam y : EuclideanSpace ℝ (Fin m)} : IsSubproblemEpsKKT f c b ρ μ yHat ε x lam y ↔
      x ∈ effectiveDom (coordBarrier b) ∧
        ‖∇ (proximalBarrierObj f b ρ μ) (WithLp.toLp 2 (x, lam)) +
          (fderiv ℝ (proximalBarrierEqCon c ρ yHat) (WithLp.toLp 2 (x, lam))).adjoint y‖ ≤ ε ∧
        ‖proximalBarrierEqCon c ρ yHat (WithLp.toLp 2 (x, lam))‖ ≤ ε := Iff.rfl

/-- Exact Euclidean gradient of `proximalBarrierObj f b ρ μ` at `(x, lam)` when `x > 0`. -/
theorem gradient_proximalBarrierObj {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {b : Fin n → ℝ → WithTop ℝ} {ρ μ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (hb : ∀ i, IsScalarBarrier (b i)) (hx : ∀ i, 0 < x.ofLp i)
    (lam : EuclideanSpace ℝ (Fin m)) :
    ∇ (proximalBarrierObj f b ρ μ) (WithLp.toLp 2 (x, lam)) =
      WithLp.toLp 2 (∇ f x + μ • barrierGrad b x, ρ • lam) := by
  have hf_part := (hasGradientAt_iff_hasFDerivAt.1 hf.hasGradientAt).comp
    (WithLp.toLp 2 (x, lam)) (prodFstL n m).hasFDerivAt
  have hlam_base : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin m) ↦ (ρ / 2) * ‖u‖ ^ 2)
      (ρ • InnerProductSpace.toDual ℝ _ lam) lam := by
    have h0 := hasGradientAt_iff_hasFDerivAt.1
      (hasGradientAt_half_norm_sq_comp (c := id) (x := lam) differentiableAt_id)
    rw [fderiv_id, ContinuousLinearMap.adjoint_id] at h0
    have h1 := h0.const_mul ρ
    have hfun : (fun z : EuclideanSpace ℝ (Fin m) ↦ ρ * ((1 / 2 : ℝ) * ‖id z‖ ^ 2)) =
        fun u ↦ (ρ / 2) * ‖u‖ ^ 2 := by ext u; simp; ring
    rwa [hfun] at h1
  have hlam_part := hlam_base.comp (WithLp.toLp 2 (x, lam)) (prodSndL n m).hasFDerivAt
  have hb_base : HasFDerivAt (fun u ↦ μ * realPart (coordBarrier b) u)
      (μ • InnerProductSpace.toDual ℝ _ (barrierGrad b x)) x := by
    have h0 := hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_realPart_coordBarrier hb hx)
    rw [← (hasGradientAt_realPart_coordBarrier hb hx).gradient, ← barrierGrad_def] at h0
    exact h0.const_mul μ
  have hb_part := hb_base.comp (WithLp.toLp 2 (x, lam)) (prodFstL n m).hasFDerivAt
  have hcomb : HasFDerivAt (proximalBarrierObj f b ρ μ)
      (((InnerProductSpace.toDual ℝ _ (∇ f x)).comp (prodFstL n m) +
        (ρ • InnerProductSpace.toDual ℝ _ lam).comp (prodSndL n m)) +
        (μ • InnerProductSpace.toDual ℝ _ (barrierGrad b x)).comp (prodFstL n m))
      (WithLp.toLp 2 (x, lam)) := (hf_part.fun_add hlam_part).fun_add hb_part
  have hL_eq : (((InnerProductSpace.toDual ℝ _ (∇ f x)).comp (prodFstL n m) +
      (ρ • InnerProductSpace.toDual ℝ _ lam).comp (prodSndL n m)) +
      (μ • InnerProductSpace.toDual ℝ _ (barrierGrad b x)).comp (prodFstL n m)) =
      InnerProductSpace.toDual ℝ _ (WithLp.toLp 2 (∇ f x + μ • barrierGrad b x, ρ • lam)) := by
    ext v; simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, prodFstL_eq,
      prodSndL_eq, InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply,
      inner_add_left, real_inner_smul_left, smul_eq_mul]; ring
  rw [hL_eq] at hcomb; exact (hasGradientAt_iff_hasFDerivAt.2 hcomb).gradient

/-- Adjoint of `fderiv ℝ (proximalBarrierEqCon c ρ yHat)` at `(x, lam)` when `c` is differentiable.
-/
theorem adjoint_fderiv_proximalBarrierEqCon
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {ρ : ℝ}
    {yHat : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hc : DifferentiableAt ℝ c x) (lam y : EuclideanSpace ℝ (Fin m)) :
    (fderiv ℝ (proximalBarrierEqCon c ρ yHat) (WithLp.toLp 2 (x, lam))).adjoint y =
      WithLp.toLp 2 ((fderiv ℝ c x).adjoint y, -(ρ • y)) := by
  have hfderiv : fderiv ℝ (proximalBarrierEqCon c ρ yHat) (WithLp.toLp 2 (x, lam)) =
      (fderiv ℝ c x).comp (prodFstL n m) - ρ • prodSndL n m :=
    (hasFDerivAt_proximalEqCon ρ yHat hc).fderiv
  rw [hfderiv]; refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
    prodFstL_eq, prodSndL_eq, WithLp.prod_inner_apply, inner_sub_right, inner_neg_left,
    ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left, real_inner_smul_right]; ring

/-- Exact Lagrangian gradient identity for the regularized barrier subproblem at `(x, lam)` with
multiplier `y`. -/
theorem gradient_proximalBarrierObj_add_adjoint
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin n → ℝ → WithTop ℝ} {ρ μ : ℝ} {yHat : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (hc : DifferentiableAt ℝ c x)
    (hb : ∀ i, IsScalarBarrier (b i)) (hx : ∀ i, 0 < x.ofLp i)
    (lam y : EuclideanSpace ℝ (Fin m)) :
    ∇ (proximalBarrierObj f b ρ μ) (WithLp.toLp 2 (x, lam)) +
      (fderiv ℝ (proximalBarrierEqCon c ρ yHat) (WithLp.toLp 2 (x, lam))).adjoint y =
    WithLp.toLp 2 (∇ f x + (fderiv ℝ c x).adjoint y + μ • barrierGrad b x, ρ • (lam - y)) := by
  rw [gradient_proximalBarrierObj hf hb hx lam,
    adjoint_fderiv_proximalBarrierEqCon hc lam y, ← WithLp.toLp_add]
  congr 1; ext <;> simp [smul_sub] <;> abel
end SubproblemTheory

end Papers.arxiv_2210_15825
