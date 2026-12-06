module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Udaya Ghai, Zhou Lu, Elad Hazan,
   "Non-convex online learning via algorithmic equivalence", arXiv:2205.15235 (v1),
   https://arxiv.org/abs/2205.15235. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BregmanProximal
public import PaperLib.Optimization.FirstOrder.ConvexProjection
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Foundations, Algorithms, and Reparameterization Assumptions (`arXiv:2205.15235v1`)

This module defines the online convex optimization setting, Bregman projections, Online Mirror
Descent (OMD), reparameterized Online Gradient Descent (OGD), and Assumptions 1–3 from Ghai–Lu–
Hazan (`arXiv:2205.15235v1`, Sections 2–3), built directly on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers (`EuclideanSpace ℝ (Fin d)`, `bregmanDivergence`, `Optimization.bregmanProx`,
`Optimization.convexProj`, `TauCeti.hessianOperator`, `StrongConvexOn`).

## Main declarations

- `Papers.arxiv_2205_15235.ocoRegret`: online convex optimization regret
  `∑ t : Fin T, f t (xSeq t) - sInf ((fun x ↦ ∑ t : Fin T, f t x) '' K)`.
- `Papers.arxiv_2205_15235.bregmanProj`: Bregman projection onto `K`, plus proximal/variational
  API and equivalence with `Optimization.convexProj` when `R = (1 / 2 : ℝ) * ‖·‖ ^ 2`.
- `Papers.arxiv_2205_15235.omdStep`, `Papers.arxiv_2205_15235.omdSeq`: proximal OMD update
  (Algorithm 1 / ) and its mirror-step equivalence
  `omdStep_eq_bregmanProj_of_hasGradientAt`.
- `Papers.arxiv_2205_15235.ogdStep`, `Papers.arxiv_2205_15235.reparamOgdSeq`: Euclidean OGD
  update on `K'` (Algorithm 2 / ) using the exact chain-rule gradient
  `∇ (f t ∘ q) u = (fderiv ℝ q u).adjoint (∇ (f t) (q u))`, plus `ogdStep_eq_bregmanProx`.
- `Papers.arxiv_2205_15235.ReparamJacobian`, `Papers.arxiv_2205_15235.ReparamLipschitz`,
  `Papers.arxiv_2205_15235.BoundedLossAndDiameter`: Assumptions 1–3.

## Source correspondence

- `preliminary.tex` (§2): `ocoRegret`, `bregmanProj`, `ReparamJacobian`, `ReparamLipschitz`,
  `BoundedLossAndDiameter`.
- `algorithm.tex` (§3): `omdStep`, `omdSeq`, `ogdStep`, `reparamOgdSeq`,
  `hasGradientAt_comp_adjoint`.

## Formalization Notes

- `algorithm.tex:32` writes `\nabla \tilde{f}_t(u_t) = \nabla f_t(q(u_t))`, omitting the transposed
  Jacobian `J_q(u_t)ᵀ`. We formalize Algorithm 2 using the genuine chain-rule gradient
  `gradient (fun u ↦ f t (q u)) u_t`.
-/

public section

namespace Papers.arxiv_2205_15235

open Filter Set
open scoped BigOperators InnerProductSpace Topology

section OCOAndProjections

variable {d : ℕ}

/-- Online convex optimization regret of an iterate sequence `xSeq : ℕ → EuclideanSpace ℝ (Fin d)`
against comparator set `K` over horizon `T` for loss sequence
`f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ`:
`∑ t : Fin T, f t (xSeq t) - sInf ((fun x ↦ ∑ t : Fin T, f t x) '' K)`. -/
@[expose] noncomputable def ocoRegret (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℕ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ t : Fin T, f t (xSeq t)) - sInf ((fun x ↦ ∑ t : Fin T, f t x) '' K)

/-- Definitional unfolding of `ocoRegret`. -/
theorem ocoRegret_def (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℕ)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin d)) :
    ocoRegret K f T xSeq =
      (∑ t : Fin T, f t (xSeq t)) - sInf ((fun x ↦ ∑ t : Fin T, f t x) '' K) :=
  rfl

/-- If every comparator `xStar ∈ K` satisfies `∑ t, f t (xSeq t) - ∑ t, f t xStar ≤ B` on a
nonempty set `K`, then `ocoRegret K f T xSeq ≤ B`. -/
theorem ocoRegret_le_of_forall_le {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {T : ℕ}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hKne : K.Nonempty)
    (hle : ∀ xStar ∈ K, (∑ t : Fin T, f t (xSeq t)) - (∑ t : Fin T, f t xStar) ≤ B) :
    ocoRegret K f T xSeq ≤ B := by
  rw [ocoRegret_def]
  have himgne : ((fun x ↦ ∑ t : Fin T, f t x) '' K).Nonempty := hKne.image _
  have hle' : (∑ t : Fin T, f t (xSeq t)) - B ≤ sInf ((fun x ↦ ∑ t : Fin T, f t x) '' K) := by
    refine le_csInf himgne ?_
    rintro _ ⟨xStar, hxStar, rfl⟩
    linarith [hle xStar hxStar]
  linarith

/-- Image invariance of `ocoRegret` under `q : K' → q '' K'`. -/
theorem ocoRegret_image_eq {K' : Set (EuclideanSpace ℝ (Fin d))}
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℕ)
    (uSeq : ℕ → EuclideanSpace ℝ (Fin d)) :
    ocoRegret (q '' K') f T (fun t ↦ q (uSeq t)) =
      ocoRegret K' (fun t u ↦ f t (q u)) T uSeq := by
  simp only [ocoRegret_def, Set.image_image]

/-- On a nonempty compact domain `K` with `f t` continuous on `K` for all `t < T`, the comparator
cumulative loss attains its minimum at some `xStar ∈ K`, and `ocoRegret` equals the difference
against `xStar`. -/
theorem exists_isMinOn_sum_and_ocoRegret_eq {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {T : ℕ}
    (hKcomp : IsCompact K) (hKne : K.Nonempty)
    (hfcont : ∀ t < T, ContinuousOn (f t) K)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin d)) :
    ∃ xStar ∈ K, IsMinOn (fun x ↦ ∑ t : Fin T, f t x) K xStar ∧
      ocoRegret K f T xSeq = (∑ t : Fin T, f t (xSeq t)) - ∑ t : Fin T, f t xStar := by
  have hsum_cont : ContinuousOn (fun x ↦ ∑ t : Fin T, f t x) K := by
    classical
    refine Finset.induction_on Finset.univ (by simpa using continuousOn_const) ?_
    intro a s ha ih
    have hfn : (fun x ↦ ∑ t ∈ insert a s, f t x) = f a + fun x ↦ ∑ t ∈ s, f t x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hfn]
    exact (hfcont a.1 a.2).add ih
  obtain ⟨xStar, hxStar, hmin⟩ := hKcomp.exists_isMinOn hKne hsum_cont
  refine ⟨xStar, hxStar, hmin, ?_⟩
  have hsInf : sInf ((fun x ↦ ∑ t : Fin T, f t x) '' K) = ∑ t : Fin T, f t xStar :=
    le_antisymm
      (csInf_le ⟨∑ t : Fin T, f t xStar, by rintro _ ⟨x, hx, rfl⟩; exact hmin hx⟩
        ⟨xStar, hxStar, rfl⟩)
      (le_csInf (hKne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hmin hx))
  rw [ocoRegret_def, hsInf]

/-- Bregman projection of `y` onto `K` with respect to potential `R`:
`Optimization.bregmanProx K R 0 1 y`, minimizing `x ↦ bregmanDivergence R x y` over `x ∈ K`. -/
@[expose] noncomputable def bregmanProj (K : Set (EuclideanSpace ℝ (Fin d)))
    (R : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  Optimization.bregmanProx K R 0 1 y

/-- Definitional unfolding of `bregmanProj`. -/
theorem bregmanProj_def (K : Set (EuclideanSpace ℝ (Fin d)))
    (R : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    bregmanProj K R y = Optimization.bregmanProx K R 0 1 y :=
  rfl

/-- Characterization of `bregmanProj` from an explicit minimizer `xStar ∈ K` of
`bregmanDivergence R · y` when `R` is `m`-strongly convex (`0 < m`) on `K`. -/
theorem bregmanProj_eq_of_isMinOn {K : Set (EuclideanSpace ℝ (Fin d))}
    {R : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℝ} {y xStar : EuclideanSpace ℝ (Fin d)}
    (hR : StrongConvexOn K m R) (hm : 0 < m) (hxStar : xStar ∈ K)
    (hmin : IsMinOn (fun x ↦ bregmanDivergence R x y) K xStar) :
    bregmanProj K R y = xStar := by
  refine Optimization.bregmanProx_eq_of_isMinOn hR hm zero_lt_one hxStar ?_
  intro z hz
  change Optimization.bregmanProxObj R 0 1 y xStar ≤ Optimization.bregmanProxObj R 0 1 y z
  simp only [Optimization.bregmanProxObj_zero_left, one_mul]
  exact hmin hz

/-- On a nonempty compact convex set `K` with continuous `1`-strongly convex `R`,
`bregmanProj K R y` belongs to `K`. -/
theorem bregmanProj_mem {K : Set (EuclideanSpace ℝ (Fin d))}
    {R : EuclideanSpace ℝ (Fin d) → ℝ} (hKcomp : IsCompact K) (hKne : K.Nonempty)
    (hRcont : ContinuousOn R K) (y : EuclideanSpace ℝ (Fin d)) :
    bregmanProj K R y ∈ K :=
  Optimization.bregmanProx_mem 0 1 y hKcomp hKne hRcont

/-- On a nonempty compact set `K` with continuous `R`, `bregmanProj K R y` minimizes
`x ↦ bregmanDivergence R x y` over `x ∈ K`. -/
theorem isMinOn_bregmanProj {K : Set (EuclideanSpace ℝ (Fin d))}
    {R : EuclideanSpace ℝ (Fin d) → ℝ} (hKcomp : IsCompact K) (hKne : K.Nonempty)
    (hRcont : ContinuousOn R K) (y : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (fun x ↦ bregmanDivergence R x y) K (bregmanProj K R y) := by
  have h := Optimization.isMinOn_bregmanProx 0 1 y hKcomp hKne hRcont
  intro z hz
  change bregmanDivergence R (bregmanProj K R y) y ≤ bregmanDivergence R z y
  have h' := h hz
  simp only [Optimization.bregmanProxObj_zero_left, one_mul] at h'
  exact h'

/-- For the half-squared Euclidean potential `R(x) = (1 / 2) * ‖x‖ ^ 2`, `bregmanProj` coincides
with `Optimization.convexProj` on nonempty closed convex sets. -/
theorem bregmanProj_half_norm_sq_eq_convexProj {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K)
    (y : EuclideanSpace ℝ (Fin d)) :
    bregmanProj K (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) y = Optimization.convexProj K y := by
  refine bregmanProj_eq_of_isMinOn (Optimization.strongConvexOn_half_norm_sq hKconv)
    zero_lt_one (Optimization.convexProj_mem hKne hKcl hKconv y) ?_
  intro x hx
  change bregmanDivergence (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (Optimization.convexProj K y) y ≤
    bregmanDivergence (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x y
  simp only [bregmanDivergence_half_norm_sq]
  have h1 := Optimization.norm_convexProj_sub_sq_add_norm_sq_le hKne hKcl hKconv y hx
  have h2 := sq_nonneg ‖Optimization.convexProj K y - x‖
  rw [norm_sub_rev x y]
  nlinarith

/-- One step of Online Mirror Descent in its proximal formulation:
`argmin_{z ∈ K} { ⟪∇ f(x), z⟫ + (1 / η) * D_R(z ‖ x) }` computed via
`Optimization.bregmanProx`. -/
@[expose] noncomputable def omdStep (K : Set (EuclideanSpace ℝ (Fin d)))
    (R f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Optimization.bregmanProx K R (innerSL ℝ (gradient f x)) η⁻¹ x

/-- Definitional unfolding of `omdStep`. -/
theorem omdStep_def (K : Set (EuclideanSpace ℝ (Fin d)))
    (R f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    omdStep K R f η x = Optimization.bregmanProx K R (innerSL ℝ (gradient f x)) η⁻¹ x :=
  rfl

/-- Iterated Online Mirror Descent sequence (`omdSeq 0 = x₁`, `omdSeq (t + 1) = omdStep ...`). -/
@[expose] noncomputable def omdSeq (K : Set (EuclideanSpace ℝ (Fin d)))
    (R : EuclideanSpace ℝ (Fin d) → ℝ) (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₁
  | t + 1 => omdStep K R (f t) η (omdSeq K R f η x₁ t)

@[simp]
theorem omdSeq_zero (K : Set (EuclideanSpace ℝ (Fin d)))
    (R : EuclideanSpace ℝ (Fin d) → ℝ) (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) :
    omdSeq K R f η x₁ 0 = x₁ :=
  rfl

@[simp]
theorem omdSeq_succ (K : Set (EuclideanSpace ℝ (Fin d)))
    (R : EuclideanSpace ℝ (Fin d) → ℝ) (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (x₁ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    omdSeq K R f η x₁ (t + 1) = omdStep K R (f t) η (omdSeq K R f η x₁ t) :=
  rfl

/-- Equivalence between the two-step mirror update `∇ R(y) = ∇ R(x) - η ∇ f(x), x⁺ = Π_K^R(y)`
and the proximal OMD update `omdStep K R f η x` when `R` is differentiable at `y` and `x` and
strongly convex on `K`. -/
theorem omdStep_eq_bregmanProj_of_hasGradientAt {K : Set (EuclideanSpace ℝ (Fin d))}
    {R f : EuclideanSpace ℝ (Fin d) → ℝ} {m η : ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    (hKcomp : IsCompact K) (hKne : K.Nonempty) (hRcont : ContinuousOn R K)
    (hRsc : StrongConvexOn K m R) (hm : 0 < m) (hη : 0 < η)
    (hRx : DifferentiableAt ℝ R x) (hRy : DifferentiableAt ℝ R y)
    (hmirror : gradient R y = gradient R x - η • gradient f x) :
    omdStep K R f η x = bregmanProj K R y := by
  have hobj_eq : ∀ z : EuclideanSpace ℝ (Fin d),
      bregmanDivergence R z y =
        η * Optimization.bregmanProxObj R (innerSL ℝ (gradient f x)) η⁻¹ x z +
          (R x - R y - ⟪gradient R y, x - y⟫_ℝ - η * ⟪gradient f x, x⟫_ℝ) := by
    intro z
    rw [Optimization.bregmanProxObj_def, innerSL_apply_apply,
      hRy.hasGradientAt.hasFDerivAt.bregmanDivergence_eq,
      hRx.hasGradientAt.hasFDerivAt.bregmanDivergence_eq]
    simp only [InnerProductSpace.toDual_apply_apply]
    have hzx : z - y = (z - x) + (x - y) := by abel
    rw [hzx, inner_add_right, hmirror, inner_sub_left, inner_sub_left,
      inner_smul_left, inner_smul_left, inner_sub_right (gradient f x) z x]
    simp only [starRingEnd_apply, star_trivial]
    field_simp [hη.ne']
    ring
  have hmin_prox : IsMinOn (Optimization.bregmanProxObj R (innerSL ℝ (gradient f x)) η⁻¹ x) K
      (omdStep K R f η x) :=
    Optimization.isMinOn_bregmanProx _ _ _ hKcomp hKne hRcont
  have hmem_prox : omdStep K R f η x ∈ K :=
    Optimization.bregmanProx_mem _ _ _ hKcomp hKne hRcont
  refine (bregmanProj_eq_of_isMinOn hRsc hm hmem_prox ?_).symm
  intro z hz
  change bregmanDivergence R (omdStep K R f η x) y ≤ bregmanDivergence R z y
  rw [hobj_eq (omdStep K R f η x), hobj_eq z]
  have hle := mul_le_mul_of_nonneg_left (hmin_prox hz) hη.le
  linarith

/-- One step of projected Euclidean Online Gradient Descent:
`u⁺ = convexProj K' (u - η • ∇ g(u))`. -/
@[expose] noncomputable def ogdStep (K' : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Optimization.convexProj K' (u - η • gradient g u)

/-- Definitional unfolding of `ogdStep`. -/
theorem ogdStep_def (K' : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ogdStep K' g η u = Optimization.convexProj K' (u - η • gradient g u) :=
  rfl

/-- Iterated reparameterized Online Gradient Descent sequence on `K'`, where step `t` takes a
Euclidean gradient step on `u ↦ f t (q u)` followed by `Optimization.convexProj K'`. -/
@[expose] noncomputable def reparamOgdSeq (K' : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (u₁ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => u₁
  | t + 1 => ogdStep K' (fun u ↦ f t (q u)) η (reparamOgdSeq K' q f η u₁ t)

@[simp]
theorem reparamOgdSeq_zero (K' : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) (u₁ : EuclideanSpace ℝ (Fin d)) :
    reparamOgdSeq K' q f η u₁ 0 = u₁ :=
  rfl

@[simp]
theorem reparamOgdSeq_succ (K' : Set (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) (u₁ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    reparamOgdSeq K' q f η u₁ (t + 1) =
      ogdStep K' (fun u ↦ f t (q u)) η (reparamOgdSeq K' q f η u₁ t) :=
  rfl

/-- On a nonempty closed convex set `K'` and `0 < η`, Euclidean OGD `ogdStep K' g η u` equals the
Bregman proximal step with generator `z ↦ (1 / 2) * ‖z‖ ^ 2`. -/
theorem ogdStep_eq_bregmanProx {K' : Set (EuclideanSpace ℝ (Fin d))}
    (hKne : K'.Nonempty) (hKcl : IsClosed K') (hKconv : Convex ℝ K')
    (g : EuclideanSpace ℝ (Fin d) → ℝ) {η : ℝ} (hη : 0 < η)
    (u : EuclideanSpace ℝ (Fin d)) :
    ogdStep K' g η u =
      Optimization.bregmanProx K' (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
        (innerSL ℝ (gradient g u)) η⁻¹ u := by
  refine (Optimization.bregmanProx_eq_of_isMinOn
    (Optimization.strongConvexOn_half_norm_sq hKconv) zero_lt_one (inv_pos.mpr hη)
    (Optimization.convexProj_mem hKne hKcl hKconv _) ?_).symm
  rw [Optimization.isMinOn_bregmanProxObj_half_norm_sq_iff (inv_pos.mpr hη), inv_inv]
  intro z hz
  change ‖ogdStep K' g η u - (u - η • gradient g u)‖ ^ 2 ≤
    ‖z - (u - η • gradient g u)‖ ^ 2
  rw [ogdStep_def, norm_sub_rev z (u - η • gradient g u)]
  have h1 := Optimization.norm_convexProj_sub_sq_add_norm_sq_le hKne hKcl hKconv
    (u - η • gradient g u) hz
  have h2 := sq_nonneg ‖Optimization.convexProj K' (u - η • gradient g u) - z‖
  nlinarith

/-- Chain-rule gradient formula: when `q` is Fréchet differentiable at `u` and `f` is Fréchet
differentiable at `q u`, the gradient of `f ∘ q` at `u` equals
`(fderiv ℝ q u).adjoint (gradient f (q u))`. -/
theorem hasGradientAt_comp_adjoint {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f (q u)) (hq : DifferentiableAt ℝ q u) :
    HasGradientAt (fun z ↦ f (q z)) ((fderiv ℝ q u).adjoint (gradient f (q u))) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hto : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
      ((fderiv ℝ q u).adjoint (gradient f (q u))) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient f (q u))).comp
        (fderiv ℝ q u) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [hto]
  exact hf.hasGradientAt.hasFDerivAt.comp u hq.hasFDerivAt

/-- Gradient formula corresponding to `hasGradientAt_comp_adjoint`. -/
theorem gradient_comp_eq_adjoint {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f (q u)) (hq : DifferentiableAt ℝ q u) :
    gradient (fun z ↦ f (q z)) u = (fderiv ℝ q u).adjoint (gradient f (q u)) :=
  (hasGradientAt_comp_adjoint hf hq).gradient

/-- Every iterate of `omdSeq` lies in `K` when `x₁ ∈ K` and `K` is nonempty compact with
continuous `R`. -/
theorem omdSeq_mem {K : Set (EuclideanSpace ℝ (Fin d))}
    {R : EuclideanSpace ℝ (Fin d) → ℝ} {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {η : ℝ} {x₁ : EuclideanSpace ℝ (Fin d)} (hKcomp : IsCompact K) (hKne : K.Nonempty)
    (hRcont : ContinuousOn R K) (hx₁ : x₁ ∈ K) (t : ℕ) :
    omdSeq K R f η x₁ t ∈ K := by
  induction t with
  | zero => exact hx₁
  | succ t _ => exact Optimization.bregmanProx_mem _ _ _ hKcomp hKne hRcont

/-- Every iterate of `reparamOgdSeq` lies in `K'` when `u₁ ∈ K'` and `K'` is closed convex. -/
theorem reparamOgdSeq_mem {K' : Set (EuclideanSpace ℝ (Fin d))}
    (hKne : K'.Nonempty) (hKcl : IsClosed K') (hKconv : Convex ℝ K')
    (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ) {u₁ : EuclideanSpace ℝ (Fin d)}
    (hu₁ : u₁ ∈ K') (t : ℕ) :
    reparamOgdSeq K' q f η u₁ t ∈ K' := by
  induction t with
  | zero => exact hu₁
  | succ t _ => exact Optimization.convexProj_mem hKne hKcl hKconv _

end OCOAndProjections

section Assumptions

variable {d : ℕ}

/-- Reparameterization–Hessian compatibility data:
`K` and `K'` are nonempty compact convex domains in `EuclideanSpace ℝ (Fin d)`, `q : ℝ^d → ℝ^d`
maps `K'` bijectively onto `K` with inverse `qInv`, `R` is `C³` on an open neighborhood `U` of
`K`, `qInv` is `C²` on `U`, `q` is `C¹` on an open neighborhood `U'` of `K'`, and at every
`u ∈ K'` (`x = q u`) the Hessian reparameterization equation `[∇² R(x)]⁻¹ = J_q(u) J_q(u)ᵀ` holds,
written without operator inversion via inverse-chain-rule identities and
`hessianOperator R (q u) ∘L (fderiv ℝ q u ∘L (fderiv ℝ q u).adjoint) = id`. -/
structure ReparamJacobian (d : ℕ) where
  /-- Primal domain `K ⊂ ℝ^d`. -/
  K : Set (EuclideanSpace ℝ (Fin d))
  /-- Reparameterized domain `K' ⊂ ℝ^d`. -/
  K' : Set (EuclideanSpace ℝ (Fin d))
  /-- Open neighborhood of `K` where `R` is `C³` and `qInv` is `C²`. -/
  U : Set (EuclideanSpace ℝ (Fin d))
  /-- Open neighborhood of `K'` where `q` is `C¹`. -/
  U' : Set (EuclideanSpace ℝ (Fin d))
  /-- Mirror descent regularizer `R`. -/
  R : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Forward reparameterization map `q : K' → K`. -/
  q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  /-- Inverse reparameterization map `q⁻¹ : K → K'`. -/
  qInv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  /-- Primal domain `K` is nonempty. -/
  K_nonempty : K.Nonempty
  /-- Primal domain `K` is compact. -/
  K_compact : IsCompact K
  /-- Primal domain `K` is convex. -/
  K_convex : Convex ℝ K
  /-- Reparameterized domain `K'` is nonempty. -/
  K'_nonempty : K'.Nonempty
  /-- Reparameterized domain `K'` is compact. -/
  K'_compact : IsCompact K'
  /-- Reparameterized domain `K'` is convex. -/
  K'_convex : Convex ℝ K'
  /-- `U` is an open set in `ℝ^d`. -/
  U_open : IsOpen U
  /-- `U'` is an open set in `ℝ^d`. -/
  U'_open : IsOpen U'
  /-- `K` is contained in `U`. -/
  K_subset_U : K ⊆ U
  /-- `K'` is contained in `U'`. -/
  K'_subset_U' : K' ⊆ U'
  /-- `q` maps `K'` into `K`. -/
  mapsTo_q : MapsTo q K' K
  /-- `qInv` maps `K` into `K'`. -/
  mapsTo_qInv : MapsTo qInv K K'
  /-- `qInv` is a left inverse to `q` on `K'`. -/
  leftInvOn : LeftInvOn qInv q K'
  /-- `qInv` is a right inverse to `q` on `K`. -/
  rightInvOn : RightInvOn qInv q K
  /-- `q` is `C¹` on `U'`. -/
  q_contDiffOn : ContDiffOn ℝ 1 q U'
  /-- `qInv` is `C²` on `U`. -/
  qInv_contDiffOn : ContDiffOn ℝ 2 qInv U
  /-- `R` is `C³` on `U`. -/
  R_contDiffOn : ContDiffOn ℝ 3 R U
  /-- Chain-rule left inverse identity `D(q⁻¹)(q u) ∘ Dq(u) = id` on `K'`. -/
  fderiv_qInv_comp_q :
    ∀ u ∈ K', (fderiv ℝ qInv (q u)).comp (fderiv ℝ q u) = ContinuousLinearMap.id ℝ _
  /-- Chain-rule right inverse identity `Dq(q⁻¹ x) ∘ D(q⁻¹)(x) = id` on `K`. -/
  fderiv_q_comp_qInv :
    ∀ x ∈ K, (fderiv ℝ q (qInv x)).comp (fderiv ℝ qInv x) = ContinuousLinearMap.id ℝ _
  /-- Inverse-Hessian identity `∇² R(q u) ∘ (Dq(u) ∘ Dq(u)ᵀ) = id` on `K'`. -/
  hessian_eq_jacInv :
    ∀ u ∈ K',
      (TauCeti.hessianOperator R (q u)).comp
        ((fderiv ℝ q u).comp (fderiv ℝ q u).adjoint) = ContinuousLinearMap.id ℝ _

/-- `R` is continuous on `S.K`. -/
theorem ReparamJacobian.R_continuousOn (S : ReparamJacobian d) : ContinuousOn S.R S.K :=
  S.R_contDiffOn.continuousOn.mono S.K_subset_U

/-- `R` is `C³` at every `x ∈ S.K`. -/
theorem ReparamJacobian.R_contDiffAt_three (S : ReparamJacobian d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S.K) :
    ContDiffAt ℝ 3 S.R x :=
  S.R_contDiffOn.contDiffAt (S.U_open.mem_nhds (S.K_subset_U hx))

/-- `R` is differentiable at every `x ∈ S.K`. -/
theorem ReparamJacobian.R_differentiableAt (S : ReparamJacobian d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S.K) :
    DifferentiableAt ℝ S.R x :=
  (S.R_contDiffAt_three hx).differentiableAt (by norm_num)

/-- `qInv` is `C²` at every `x ∈ S.K`. -/
theorem ReparamJacobian.qInv_contDiffAt_two (S : ReparamJacobian d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S.K) :
    ContDiffAt ℝ 2 S.qInv x :=
  S.qInv_contDiffOn.contDiffAt (S.U_open.mem_nhds (S.K_subset_U hx))

/-- `qInv` is differentiable at every `x ∈ S.K`. -/
theorem ReparamJacobian.qInv_differentiableAt (S : ReparamJacobian d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S.K) :
    DifferentiableAt ℝ S.qInv x :=
  (S.qInv_contDiffAt_two hx).differentiableAt (by norm_num)

/-- `q` is differentiable at every `u ∈ S.K'`. -/
theorem ReparamJacobian.q_differentiableAt (S : ReparamJacobian d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ S.K') :
    DifferentiableAt ℝ S.q u :=
  (S.q_contDiffOn.contDiffAt (S.U'_open.mem_nhds (S.K'_subset_U' hu))).differentiableAt one_ne_zero

/-- On `ReparamJacobian`, the inverse-Hessian condition `∇² R(q(u)) (J_q(u) J_q(u)ᵀ) = I` implies
`∇² R(q(u)) = (J_{q⁻¹}(q(u)))ᵀ J_{q⁻¹}(q(u))`. -/
theorem ReparamJacobian.hessianOperator_eq_adjoint_comp (S : ReparamJacobian d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ S.K') :
    TauCeti.hessianOperator S.R (S.q u) =
      (fderiv ℝ S.qInv (S.q u)).adjoint.comp (fderiv ℝ S.qInv (S.q u)) := by
  have hcomp := S.fderiv_qInv_comp_q u hu
  have hadj : ((fderiv ℝ S.q u).adjoint).comp ((fderiv ℝ S.qInv (S.q u)).adjoint) =
      ContinuousLinearMap.id ℝ _ := by
    rw [← ContinuousLinearMap.adjoint_comp, hcomp, ContinuousLinearMap.adjoint_id]
  have hleft :
      ((TauCeti.hessianOperator S.R (S.q u)).comp (fderiv ℝ S.q u)).comp
        ((fderiv ℝ S.q u).adjoint.comp (fderiv ℝ S.qInv (S.q u)).adjoint) =
      (ContinuousLinearMap.id ℝ _).comp (fderiv ℝ S.qInv (S.q u)).adjoint := by
    have h1 := S.hessian_eq_jacInv u hu
    calc
      ((TauCeti.hessianOperator S.R (S.q u)).comp (fderiv ℝ S.q u)).comp
          ((fderiv ℝ S.q u).adjoint.comp (fderiv ℝ S.qInv (S.q u)).adjoint)
          = ((TauCeti.hessianOperator S.R (S.q u)).comp
              ((fderiv ℝ S.q u).comp (fderiv ℝ S.q u).adjoint)).comp
              (fderiv ℝ S.qInv (S.q u)).adjoint := by
            ext v; simp [ContinuousLinearMap.comp_apply]
      _ = (ContinuousLinearMap.id ℝ _).comp (fderiv ℝ S.qInv (S.q u)).adjoint := by rw [h1]
  rw [hadj] at hleft
  have h2 : (TauCeti.hessianOperator S.R (S.q u)).comp (fderiv ℝ S.q u) =
      (fderiv ℝ S.qInv (S.q u)).adjoint := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hleft v
  calc
    TauCeti.hessianOperator S.R (S.q u)
        = (TauCeti.hessianOperator S.R (S.q u)).comp
            ((fderiv ℝ S.q u).comp (fderiv ℝ S.qInv (S.q u))) := by
          have hqInv := S.fderiv_q_comp_qInv (S.q u) (S.mapsTo_q hu)
          rw [S.leftInvOn hu] at hqInv
          rw [hqInv, ContinuousLinearMap.comp_id]
    _ = ((TauCeti.hessianOperator S.R (S.q u)).comp (fderiv ℝ S.q u)).comp
          (fderiv ℝ S.qInv (S.q u)) := by
          refine ContinuousLinearMap.ext fun v ↦ ?_
          simp [ContinuousLinearMap.comp_apply]
    _ = (fderiv ℝ S.qInv (S.q u)).adjoint.comp (fderiv ℝ S.qInv (S.q u)) := by rw [h2]

/-- Quadratic-form consequence of `hessian_eq_jacInv`: `⟪v, ∇² R(q(u)) v⟫ = ‖D(q⁻¹)(q(u)) v‖²`. -/
theorem ReparamJacobian.inner_hessianOperator_eq_norm_sq (S : ReparamJacobian d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ S.K') (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, TauCeti.hessianOperator S.R (S.q u) v⟫_ℝ =
      ‖fderiv ℝ S.qInv (S.q u) v‖ ^ 2 := by
  rw [S.hessianOperator_eq_adjoint_comp hu, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- Symmetric-matrix form of `ReparamJacobian.inner_hessianOperator_eq_norm_sq` with the Hessian
on the left: `⟪∇² R(x) v, v⟫ = ‖D(q⁻¹)(x) v‖²` for `x ∈ K`. -/
theorem ReparamJacobian.inner_hessianOperator_left_eq_norm_sq (S : ReparamJacobian d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S.K) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪TauCeti.hessianOperator S.R x v, v⟫_ℝ = ‖fderiv ℝ S.qInv x v‖ ^ 2 := by
  have hq : S.q (S.qInv x) = x := S.rightInvOn hx
  have hu : S.qInv x ∈ S.K' := S.mapsTo_qInv hx
  have h := S.inner_hessianOperator_eq_norm_sq hu v
  rw [hq, real_inner_comm] at h
  exact h

/-- Smoothness, strong convexity, and Lipschitz hypotheses for a reparameterization system `S`:
`G > 1`, `q` is `G`-Lipschitz on `K'`, `R` is `1`-strongly convex on `K` with first and third
derivatives bounded by `G` on `K`, `q⁻¹` has first and second derivatives bounded by `G` on `K`,
and `y ↦ D_R(x ‖ y)` is `G`-Lipschitz on `K` for all `x ∈ K`. -/
structure ReparamLipschitz (S : ReparamJacobian d) (G : ℝ) : Prop where
  /-- Regularity constant satisfies `1 < G`. -/
  one_lt_G : 1 < G
  /-- Forward reparameterization `q` is `G`-Lipschitz on `S.K'`. -/
  q_lipschitz : ∀ u ∈ S.K', ∀ v ∈ S.K', ‖S.q u - S.q v‖ ≤ G * ‖u - v‖
  /-- Regularizer `R` is `1`-strongly convex on `S.K`. -/
  R_strongConvex : StrongConvexOn S.K 1 S.R
  /-- First Fréchet derivative of `R` has operator norm at most `G` on `S.K`. -/
  R_fderiv_le : ∀ x ∈ S.K, ‖fderiv ℝ S.R x‖ ≤ G
  /-- Third Fréchet derivative of `R` has operator norm at most `G` on `S.K`. -/
  R_d3_le : ∀ x ∈ S.K, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ S.R)) x‖ ≤ G
  /-- First Fréchet derivative of `q⁻¹` has operator norm at most `G` on `S.K`. -/
  qInv_fderiv_le : ∀ x ∈ S.K, ‖fderiv ℝ S.qInv x‖ ≤ G
  /-- Second Fréchet derivative of `q⁻¹` has operator norm at most `G` on `S.K`. -/
  qInv_d2_le : ∀ x ∈ S.K, ‖fderiv ℝ (fderiv ℝ S.qInv) x‖ ≤ G
  /-- Right-argument Bregman divergence `y ↦ D_R(x ‖ y)` is `G`-Lipschitz on `S.K`. -/
  bregman_lipschitz_right :
    ∀ x ∈ S.K, ∀ y₁ ∈ S.K, ∀ y₂ ∈ S.K,
      |bregmanDivergence S.R x y₁ - bregmanDivergence S.R x y₂| ≤ G * ‖y₁ - y₂‖

/-- Positivity of `G` under `ReparamLipschitz`. -/
theorem ReparamLipschitz.G_pos {S : ReparamJacobian d} {G : ℝ}
    (hL : ReparamLipschitz S G) : 0 < G :=
  zero_lt_one.trans hL.one_lt_G

/-- On `ReparamLipschitz`, `qInv` is `G`-Lipschitz on `S.K`. -/
theorem ReparamLipschitz.qInv_lipschitz {S : ReparamJacobian d} {G : ℝ}
    (hL : ReparamLipschitz S G) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ S.K) (hy : y ∈ S.K) :
    ‖S.qInv x - S.qInv y‖ ≤ G * ‖x - y‖ := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ y + t • (x - y)
  have hγ : ∀ t : ℝ, HasDerivAt γ (x - y) t := fun t ↦ by
    have h1 := ((hasDerivAt_id t).smul_const (x - y)).const_add y
    simpa only [γ, id_eq, one_smul] using h1
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S.K := fun t ht ↦ by
    simpa [γ, AffineMap.lineMap_apply_module] using
      S.K_convex.add_smul_sub_mem hy hx ht
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (S.qInv ∘ γ) (fderiv ℝ S.qInv (γ t) (x - y)) (Icc 0 1) t :=
    fun t ht ↦
      ((S.qInv_differentiableAt (hseg t ht)).hasFDerivAt.comp_hasDerivAt t (hγ t)).hasDerivWithinAt
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖fderiv ℝ S.qInv (γ t) (x - y)‖ ≤ G * ‖x - y‖ :=
    fun t ht ↦
      ((fderiv ℝ S.qInv (γ t)).le_opNorm (x - y)).trans
        (mul_le_mul_of_nonneg_right
          (hL.qInv_fderiv_le (γ t) (hseg t (Ico_subset_Icc_self ht)))
          (norm_nonneg _))
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound 1
    (right_mem_Icc.mpr zero_le_one)
  simpa [γ, sub_zero, mul_one] using hmvt

/-- Directional derivative bound for `q`: for every `u ∈ S.K'` and every direction
`v ∈ vectorSpan ℝ S.K'`, `‖fderiv ℝ S.q u v‖ ≤ G * ‖v‖` follows from `q`-Lipschitzness on `S.K'`
and `C¹` regularity on open `S.U'`. -/
theorem ReparamLipschitz.norm_fderiv_q_apply_le_of_mem_vectorSpan
    {S : ReparamJacobian d} {G : ℝ} (hL : ReparamLipschitz S G)
    {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈ S.K') (hv : v ∈ vectorSpan ℝ S.K') :
    ‖fderiv ℝ S.q u v‖ ≤ G * ‖v‖ := by
  have hint : ∀ z ∈ intrinsicInterior ℝ S.K', ‖fderiv ℝ S.q z v‖ ≤ G * ‖v‖ := by
    intro z hz
    have hzK : z ∈ S.K' := intrinsicInterior_subset hz
    have hdir : v ∈ (affineSpan ℝ S.K').direction := by
      simpa [direction_affineSpan] using hv
    have hev : ∀ᶠ t : ℝ in 𝓝 0, z + t • v ∈ S.K' :=
      TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hz hdir
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • v ∈ S.K' :=
      hev.filter_mono nhdsWithin_le_nhds
    have hline : HasDerivAt (fun t : ℝ ↦ S.q (z + t • v)) (fderiv ℝ S.q z v) 0 := by
      have hγ : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
        have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
        simpa only [id_eq, one_smul] using h1
      have h0 : HasFDerivAt S.q (fderiv ℝ S.q (z + (0 : ℝ) • v)) (z + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using (S.q_differentiableAt hzK).hasFDerivAt
      simpa only [Function.comp_def, zero_smul, add_zero] using h0.comp_hasDerivAt 0 hγ
    have htend :
        Tendsto (fun t : ℝ ↦ t⁻¹ • (S.q (z + t • v) - S.q z)) (𝓝[>] 0)
          (𝓝 (fderiv ℝ S.q z v)) := by
      have hts := hline.tendsto_slope_zero_right
      simpa only [slope_def_module, sub_zero, vsub_eq_sub, zero_smul, add_zero, zero_add] using
        hts
    have hbound :
        ∀ᶠ t : ℝ in 𝓝[>] 0, ‖t⁻¹ • (S.q (z + t • v) - S.q z)‖ ≤ G * ‖v‖ := by
      filter_upwards [hpos, self_mem_nhdsWithin] with t htK htpos
      have ht0 : 0 < t := htpos
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
      calc
        t⁻¹ * ‖S.q (z + t • v) - S.q z‖
            ≤ t⁻¹ * (G * ‖(z + t • v) - z‖) :=
              mul_le_mul_of_nonneg_left (hL.q_lipschitz _ htK _ hzK) (inv_nonneg.mpr ht0.le)
        _ = G * ‖v‖ := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
            field_simp [ht0.ne']
    exact le_of_tendsto htend.norm hbound
  obtain ⟨u₀, hu₀⟩ := S.K'_nonempty.intrinsicInterior S.K'_convex
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ s • u₀ + (1 - s) • u
  have hcont_γ : ContinuousAt γ 0 := by
    have h1 : ContinuousAt (fun s : ℝ ↦ s • u₀) 0 := continuousAt_id.smul continuousAt_const
    have h2 : ContinuousAt (fun s : ℝ ↦ (1 - s) • u) 0 :=
      (continuousAt_const.sub continuousAt_id).smul continuousAt_const
    exact h1.add h2
  have hγ0 : γ 0 = u := by simp [γ]
  have hcont_fderiv : ContinuousAt (fun z ↦ ‖fderiv ℝ S.q z v‖) u := by
    have hcf : ContinuousAt (fderiv ℝ S.q) u :=
      ((S.q_contDiffOn.contDiffAt (S.U'_open.mem_nhds (S.K'_subset_U' hu))).fderiv_right
        (m := 0) (by norm_num)).continuousAt
    exact ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) v).continuous.continuousAt.comp
      hcf).norm
  have htend_norm :
      Tendsto (fun s : ℝ ↦ ‖fderiv ℝ S.q (γ s) v‖) (𝓝[>] 0) (𝓝 ‖fderiv ℝ S.q u v‖) := by
    have hcomp_at : ContinuousAt (fun s : ℝ ↦ ‖fderiv ℝ S.q (γ s) v‖) 0 :=
      (by simpa [hγ0] using hcont_fderiv : ContinuousAt (fun z ↦ ‖fderiv ℝ S.q z v‖) (γ 0)).comp
        hcont_γ
    simpa [hγ0] using hcomp_at.continuousWithinAt.tendsto
  have hle_ev : ∀ᶠ s : ℝ in 𝓝[>] 0, ‖fderiv ℝ S.q (γ s) v‖ ≤ G * ‖v‖ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have hseg : γ s ∈ openSegment ℝ u₀ u :=
      ⟨s, 1 - s, hs.1, sub_pos.mpr hs.2, add_sub_cancel s 1, rfl⟩
    have hz : γ s ∈ intrinsicInterior ℝ S.K' :=
      S.K'_convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
        hu₀ (subset_intrinsicClosure hu) hseg
    exact hint (γ s) hz
  exact le_of_tendsto htend_norm hle_ev

/-- For any `x, y ∈ S.K`, the inverse Taylor remainder `S.qInv x - S.qInv y - D(q⁻¹)(y)(x - y)`
belongs to `vectorSpan ℝ S.K'`. -/
theorem ReparamJacobian.qInv_sub_fderiv_mem_vectorSpan (S : ReparamJacobian d)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S.K) (hy : y ∈ S.K) :
    S.qInv x - S.qInv y - fderiv ℝ S.qInv y (x - y) ∈ vectorSpan ℝ S.K' := by
  have hqInv : S.qInv x - S.qInv y ∈ vectorSpan ℝ S.K' :=
    vsub_mem_vectorSpan ℝ (S.mapsTo_qInv hx) (S.mapsTo_qInv hy)
  have hclosed : IsClosed (vectorSpan ℝ S.K' : Set (EuclideanSpace ℝ (Fin d))) :=
    (vectorSpan ℝ S.K').isClosed_of_finiteDimensional
  have hγ : HasDerivAt (fun t : ℝ ↦ y + t • (x - y)) (x - y) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (x - y)).const_add y
    simpa only [id_eq, one_smul] using h1
  have hline : HasDerivAt (fun t : ℝ ↦ S.qInv (y + t • (x - y)))
      (fderiv ℝ S.qInv y (x - y)) 0 := by
    have h0 : HasFDerivAt S.qInv (fderiv ℝ S.qInv (y + (0 : ℝ) • (x - y)))
        (y + (0 : ℝ) • (x - y)) := by
      simpa only [zero_smul, add_zero] using (S.qInv_differentiableAt hy).hasFDerivAt
    simpa only [Function.comp_def, zero_smul, add_zero] using h0.comp_hasDerivAt 0 hγ
  have htend :
      Tendsto (fun t : ℝ ↦ t⁻¹ • (S.qInv (y + t • (x - y)) - S.qInv y)) (𝓝[>] 0)
        (𝓝 (fderiv ℝ S.qInv y (x - y))) := by
    have hts := hline.tendsto_slope_zero_right
    simpa only [slope_def_module, sub_zero, vsub_eq_sub, zero_smul, add_zero, zero_add] using hts
  have hmem :
      ∀ᶠ t : ℝ in 𝓝[>] 0,
        t⁻¹ • (S.qInv (y + t • (x - y)) - S.qInv y) ∈
          (vectorSpan ℝ S.K' : Set (EuclideanSpace ℝ (Fin d))) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hyt : y + t • (x - y) ∈ S.K := by
      simpa [AffineMap.lineMap_apply_module] using
        S.K_convex.add_smul_sub_mem hy hx (Ioo_subset_Icc_self ht)
    exact Submodule.smul_mem _ t⁻¹ (vsub_mem_vectorSpan ℝ (S.mapsTo_qInv hyt) (S.mapsTo_qInv hy))
  have hfmem : fderiv ℝ S.qInv y (x - y) ∈ vectorSpan ℝ S.K' :=
    hclosed.mem_of_tendsto htend hmem
  exact Submodule.sub_mem _ hqInv hfmem

/-- Operator norm bound `‖∇² R(x)‖ ≤ G ^ 2` for `x ∈ S.K`, derived from
`∇² R(x) = J_{q⁻¹}(x)ᵀ J_{q⁻¹}(x)` and `‖J_{q⁻¹}(x)‖ ≤ G`. -/
theorem ReparamLipschitz.norm_hessianOperator_le {S : ReparamJacobian d} {G : ℝ}
    (hL : ReparamLipschitz S G) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S.K) :
    ‖TauCeti.hessianOperator S.R x‖ ≤ G ^ 2 := by
  have hu : S.qInv x ∈ S.K' := S.mapsTo_qInv hx
  have hq : S.q (S.qInv x) = x := S.rightInvOn hx
  have heq := S.hessianOperator_eq_adjoint_comp hu
  rw [hq] at heq
  rw [heq]
  have hle : ‖(fderiv ℝ S.qInv x).adjoint.comp (fderiv ℝ S.qInv x)‖ ≤
      ‖(fderiv ℝ S.qInv x).adjoint‖ * ‖fderiv ℝ S.qInv x‖ :=
    ContinuousLinearMap.opNorm_comp_le _ _
  have hadj : ‖(fderiv ℝ S.qInv x).adjoint‖ = ‖fderiv ℝ S.qInv x‖ :=
    ContinuousLinearMap.adjoint.norm_map _
  have hqInv := hL.qInv_fderiv_le x hx
  have hnn := norm_nonneg (fderiv ℝ S.qInv x)
  calc
    ‖(fderiv ℝ S.qInv x).adjoint.comp (fderiv ℝ S.qInv x)‖
        ≤ ‖fderiv ℝ S.qInv x‖ * ‖fderiv ℝ S.qInv x‖ := by rwa [hadj] at hle
    _ ≤ G * G := mul_le_mul hqInv hqInv hnn hL.G_pos.le
    _ = G ^ 2 := (sq G).symm

/-- Loss-gradient and Bregman-diameter bounds over horizon `T`:
every loss `f_t` (`t < T`) is convex and differentiable on `K` with `‖∇ f_t(x)‖ ≤ G_F` on `K`,
and the Bregman diameter of `K` under `R` is at most `D`. -/
structure BoundedLossAndDiameter (K : Set (EuclideanSpace ℝ (Fin d)))
    (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℕ) (G_F D : ℝ) : Prop where
  /-- Loss gradient bound `G_F` is nonnegative. -/
  G_F_nonneg : 0 ≤ G_F
  /-- Bregman diameter bound `D` is nonnegative. -/
  D_nonneg : 0 ≤ D
  /-- Each loss `f t` (`t < T`) is convex on `K`. -/
  losses_convex : ∀ t < T, ConvexOn ℝ K (f t)
  /-- Each loss `f t` (`t < T`) is Fréchet differentiable at every `x ∈ K`. -/
  losses_diff : ∀ t < T, ∀ x ∈ K, DifferentiableAt ℝ (f t) x
  /-- Each loss gradient `∇ (f t)(x)` (`t < T`, `x ∈ K`) has Euclidean norm at most `G_F`. -/
  losses_grad_le : ∀ t < T, ∀ x ∈ K, ‖gradient (f t) x‖ ≤ G_F
  /-- Bregman divergence `D_R(x ‖ y)` on `K` is bounded above by `D`. -/
  bregman_diam_le : ∀ x ∈ K, ∀ y ∈ K, bregmanDivergence R x y ≤ D

end Assumptions

end Papers.arxiv_2205_15235
