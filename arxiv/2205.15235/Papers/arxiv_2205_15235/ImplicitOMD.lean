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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2205_15235.Assumptions

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Implicit OMD Reparameterization (`arXiv:2205.15235v1`, Section 5)

Formalizes Assumption 4 and Theorem 2 from
Ghai–Lu–Hazan (`arXiv:2205.15235v1`, `application.tex`), constructing the variation-of-constants
implicit Online Mirror Descent (OMD) regularizer `R_0(x) = ∑ i, R̃_i(q_i⁻¹(x_i))` from a separable
`C³`-diffeomorphism `q` with diagonal Jacobian and rescaling by `√c` to `1`-strong convexity so
Assumptions 1–3 hold without changing the reparameterized Online Gradient Descent (OGD) trajectory.

## Source correspondence & errata

- `application.tex` (§5, ): `DiagonalReparam`,
  `DiagonalReparam.of_diagonal_fderiv`.
- `application.tex` (§5, ): `tildeRDeriv`, `tildeR`, `implicitRegularizer`,
  `tildeR_second_deriv_ode`, `implicitRegularizer_contDiffOn`,
  `implicitRegularizer_hessian_eq_jacInv`, `exists_implicitRegularizer_strongConvexOn`,
  `exists_rescaled_implicit_omd`.
- **Scale normalization erratum (`application.tex:39`)**: `application.tex:39` derives
  `∇² R_0(x) ⪰ c I` (`c > 0`) on `K` and invokes Theorem 1, which requires `1`-strong convexity.
  `exists_rescaled_implicit_omd` normalizes via `xHat = √c • x`, `qHat(u) = √c • q(u)`,
  `RHat(xHat) = R_0(c⁻¹/² • xHat)`, `fHat_t(xHat) = f_t(c⁻¹/² • xHat)`, preserving `reparamOgdSeq`
  verbatim while achieving `1`-strong convexity and bounding `‖∇fHat_t‖` on `KHat`.
-/

public section

namespace Papers.arxiv_2205_15235

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Topology

section Helpers

variable {d : ℕ}

private noncomputable def coordProj (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap

private lemma contDiff_coordProj (i : Fin d) :
    ContDiff ℝ 3 (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
  (coordProj i).contDiff

private lemma hasFDerivAt_coordProj (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) (coordProj i) x :=
  (coordProj i).hasFDerivAt

private lemma euclidean_eq_sum_single (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ j : Fin d, (v j) • EuclideanSpace.single j 1 := by
  classical
  ext i
  change v i = (∑ j : Fin d, (v j) • EuclideanSpace.single j (1 : ℝ)) i
  simp [Pi.single_apply]

private noncomputable def coordUpdate (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  w + (t - w i) • EuclideanSpace.single i 1

private lemma coordUpdate_apply (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) (t : ℝ) (k : Fin d) :
    (coordUpdate w i t) k = if k = i then t else w k := by
  classical
  simp only [coordUpdate, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  split_ifs with h <;> simp [h]

private lemma hasDerivAt_coordUpdate (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) (t : ℝ) :
    HasDerivAt (coordUpdate w i) (EuclideanSpace.single i 1) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s - w i) • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) t := by
    simpa using ((hasDerivAt_id t).sub_const (w i)).smul_const (EuclideanSpace.single i (1 : ℝ))
  have h2 : (fun s : ℝ ↦ w + (s - w i) • EuclideanSpace.single i (1 : ℝ)) =
      fun s ↦ (s - w i) • EuclideanSpace.single i (1 : ℝ) + w := by ext s; abel_nf
  change HasDerivAt (fun s : ℝ ↦ w + (s - w i) • EuclideanSpace.single i (1 : ℝ)) _ t
  rw [h2]; exact h1.add_const w

private lemma contDiff_coordUpdate (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ContDiff ℝ 3 (coordUpdate w i) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)

private lemma contDiffOn_coordwise {U : Set (EuclideanSpace ℝ (Fin d))} {I : Fin d → Set ℝ}
    (hUI : ∀ x ∈ U, ∀ i, x i ∈ I i) {g : Fin d → ℝ → ℝ}
    (hg : ∀ i, ContDiffOn ℝ 3 (g i) (I i)) :
    ContDiffOn ℝ 3 (fun x : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (fun i ↦ g i (x i))) U := by
  classical
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (fun i ↦ g i (x i))) =
      fun x ↦ ∑ i : Fin d, (g i (x i)) • EuclideanSpace.single i (1 : ℝ) := by
    ext x k
    change g k (x k) = (∑ i : Fin d, (g i (x i)) • EuclideanSpace.single i (1 : ℝ)) k
    simp [Pi.single_apply]
  rw [heq]
  exact ContDiffOn.sum fun i _ ↦
    ((hg i).comp (contDiff_coordProj i).contDiffOn (fun x hx ↦ hUI x hx i)).smul contDiffOn_const

private lemma isOpen_boxSet (I : Fin d → Set ℝ) (hI : ∀ i, IsOpen (I i)) :
    IsOpen ({x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ I i}) := by
  have h : {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ I i} =
      ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | x i ∈ I i} := by ext x; simp
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦ (hI i).preimage ((continuous_apply i).comp
    (EuclideanSpace.equiv (Fin d) ℝ).continuous)

private lemma norm_sub_le_of_fderiv_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} (hs : Convex ℝ s) {f : E → F}
    (hdiff : ∀ z ∈ s, DifferentiableAt ℝ f z) {M : ℝ}
    (hbdd : ∀ z ∈ s, ‖fderiv ℝ f z‖ ≤ M) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f x - f y‖ ≤ M * ‖x - y‖ := by
  let γ : ℝ → E := fun t ↦ y + t • (x - y)
  have hγ : ∀ t : ℝ, HasDerivAt γ (x - y) t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const (x - y)).const_add y
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ s := fun t ht ↦ by
    simpa [γ, AffineMap.lineMap_apply_module] using hs.add_smul_sub_mem hy hx ht
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (f ∘ γ) (fderiv ℝ f (γ t) (x - y)) (Icc 0 1) t := fun t ht ↦
    ((hdiff (γ t) (hseg t ht)).hasFDerivAt.comp_hasDerivAt t (hγ t)).hasDerivWithinAt
  have hb : ∀ t ∈ Ico (0 : ℝ) 1, ‖fderiv ℝ f (γ t) (x - y)‖ ≤ M * ‖x - y‖ := fun t ht ↦
    ((fderiv ℝ f (γ t)).le_opNorm (x - y)).trans
      (mul_le_mul_of_nonneg_right (hbdd (γ t) (hseg t (Ico_subset_Icc_self ht))) (norm_nonneg _))
  simpa [γ] using norm_image_sub_le_of_norm_deriv_le_segment' hd hb 1
    (right_mem_Icc.mpr zero_le_one)

private lemma convexOn_finset_sum {ι : Type*} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : Convex ℝ s) (t : Finset ι) {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i ∈ t, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun x ↦ ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hs
  | insert a t ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a t, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end Helpers

section DiagonalAssumption

variable {d : ℕ}

/-- Separable diagonal reparameterization data:
`K' ⊂ ℝ^d` is nonempty, compact, and convex; each coordinate projection `{u i | u ∈ K'}` lies in
an open interval `I' i`; `q` acts coordinatewise as `q u = WithLp.toLp 2 (fun i ↦ qCoord i (u i))`
where each `qCoord i` is `C³` with nonvanishing derivative on `I' i`; and `K = q '' K'` is convex
and compact. -/
structure DiagonalReparam (d : ℕ) where
  /-- Reparameterized domain `K' ⊂ ℝ^d`. -/
  K' : Set (EuclideanSpace ℝ (Fin d))
  /-- Open coordinate intervals covering the coordinate projections of `K'`. -/
  I' : Fin d → Set ℝ
  /-- Basepoints `C_i ∈ I' i` used as lower integration limits in the ODE construction. -/
  basepoint : Fin d → ℝ
  /-- Coordinate reparameterization functions `q_i : ℝ → ℝ`. -/
  qCoord : Fin d → ℝ → ℝ
  /-- Forward map `q : ℝ^d → ℝ^d`. -/
  q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  /-- Reparameterized domain `K'` is nonempty. -/
  K'_nonempty : K'.Nonempty
  /-- Reparameterized domain `K'` is compact. -/
  K'_compact : IsCompact K'
  /-- Reparameterized domain `K'` is convex. -/
  K'_convex : Convex ℝ K'
  /-- Each coordinate interval `I' i` is open. -/
  I'_open : ∀ i, IsOpen (I' i)
  /-- Each coordinate interval `I' i` is convex. -/
  I'_convex : ∀ i, Convex ℝ (I' i)
  /-- Each integration basepoint belongs to `I' i`. -/
  basepoint_mem : ∀ i, basepoint i ∈ I' i
  /-- Coordinate projections of `K'` lie in `I' i`. -/
  coord_mem_I' : ∀ u ∈ K', ∀ i, u i ∈ I' i
  /-- `q` acts coordinatewise via `qCoord`. -/
  q_eq_coord : ∀ u, q u = WithLp.toLp 2 (fun i ↦ qCoord i (u i))
  /-- Each coordinate map `qCoord i` is `C³` on `I' i`. -/
  qCoord_contDiffOn : ∀ i, ContDiffOn ℝ 3 (qCoord i) (I' i)
  /-- Each coordinate map `qCoord i` has nonvanishing derivative on `I' i`. -/
  deriv_qCoord_ne_zero : ∀ i, ∀ t ∈ I' i, deriv (qCoord i) t ≠ 0
  /-- Primal image `q '' K'` is convex. -/
  image_convex : Convex ℝ (q '' K')
  /-- Primal image `q '' K'` is compact. -/
  image_compact : IsCompact (q '' K')

/-- Box neighborhood `U' = {u | ∀ i, u i ∈ I' i}` associated with a `DiagonalReparam`. -/
@[expose] def DiagonalReparam.boxDomain (D : DiagonalReparam d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | ∀ i, u i ∈ D.I' i}

/-- Definitional unfolding of `DiagonalReparam.boxDomain`. -/
theorem DiagonalReparam.boxDomain_def (D : DiagonalReparam d) :
    D.boxDomain = {u | ∀ i, u i ∈ D.I' i} :=
  rfl

/-- `D.boxDomain` is open. -/
theorem DiagonalReparam.isOpen_boxDomain (D : DiagonalReparam d) : IsOpen D.boxDomain :=
  isOpen_boxSet D.I' D.I'_open

/-- `D.K'` is contained in `D.boxDomain`. -/
theorem DiagonalReparam.K'_subset_boxDomain (D : DiagonalReparam d) : D.K' ⊆ D.boxDomain :=
  fun u hu i ↦ D.coord_mem_I' u hu i

private lemma coordwise_indep_of_diagonal_fderiv
    {I' : Fin d → Set ℝ} (hI'open : ∀ i, IsOpen (I' i)) (hI'conv : ∀ i, Convex ℝ (I' i))
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hq_cd : ContDiffOn ℝ 3 q {u | ∀ i, u i ∈ I' i})
    (hq_diag : ∀ u ∈ ({u | ∀ i, u i ∈ I' i} : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i j, i ≠ j → (fderiv ℝ q u (EuclideanSpace.single j 1)) i = 0)
    {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ ({u | ∀ i, u i ∈ I' i} : Set (EuclideanSpace ℝ (Fin d))))
    (hv : v ∈ ({u | ∀ i, u i ∈ I' i} : Set (EuclideanSpace ℝ (Fin d))))
    (i : Fin d) (huv : u i = v i) :
    (q u) i = (q v) i := by
  let U' : Set (EuclideanSpace ℝ (Fin d)) := {w | ∀ k, w k ∈ I' k}
  have hU'_open : IsOpen U' := isOpen_boxSet I' hI'open
  have hcoord_mem : ∀ w ∈ U', ∀ j, ∀ s ∈ I' j, coordUpdate w j s ∈ U' := by
    intro w hw j s hs k; rw [coordUpdate_apply]; split_ifs with h <;> simp [h, hs, hw k]
  have hcoord_deriv : ∀ w ∈ U', ∀ m j, ∀ s ∈ I' j,
      HasDerivAt (fun r ↦ (q (coordUpdate w j r)) m)
        ((fderiv ℝ q (coordUpdate w j s) (EuclideanSpace.single j 1)) m) s := by
    intro w hw m j s hs
    have hqs : DifferentiableAt ℝ q (coordUpdate w j s) :=
      (hq_cd.contDiffAt (hU'_open.mem_nhds (hcoord_mem w hw j s hs))).differentiableAt (by norm_num)
    simpa [Function.comp_def, coordProj] using
      (hasFDerivAt_coordProj m (q (coordUpdate w j s))).comp_hasDerivAt s
        (hqs.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_coordUpdate w j s))
  have hfin : ∀ k : ℕ, k ≤ d →
      ∀ w ∈ U', (∀ j : Fin d, j.1 < k → w j = v j) →
        (∀ j : Fin d, k ≤ j.1 → w j = u j) → (q w) i = (q u) i := by
    intro k
    induction k with
    | zero =>
      intro _ w _ _ hge
      have hwu : w = u := by ext j; exact hge j (Nat.zero_le _)
      rw [hwu]
    | succ k ih =>
      intro hkd w hw hlt hge
      let j₀ : Fin d := ⟨k, hkd⟩
      let w' := coordUpdate w j₀ (u j₀)
      have hrec : (q w') i = (q u) i := by
        refine ih (Nat.le_of_lt hkd) w' (hcoord_mem w hw j₀ (u j₀) (hu j₀)) ?_ ?_
        · intro j hj
          rw [coordUpdate_apply]; split_ifs with h
          · subst h; exact absurd hj (Nat.lt_irrefl _)
          · exact hlt j (Nat.lt_succ_of_lt hj)
        · intro j hj
          rw [coordUpdate_apply]; split_ifs with h
          · subst h; rfl
          · exact hge j (Nat.lt_of_le_of_ne hj (fun e ↦ h (Fin.ext e.symm)))
      rw [← hrec]
      by_cases hij : i = j₀
      · subst hij
        have hw'w : w' = w := by
          ext m; rw [coordUpdate_apply]; split_ifs with h
          · subst h; exact huv.trans (hlt j₀ (Nat.lt_succ_self _)).symm
          · rfl
        rw [hw'w]
      · let φ : ℝ → ℝ := fun s ↦ (q (coordUpdate w j₀ s)) i
        have hconst : φ (u j₀) = φ (w j₀) := by
          refine Convex.is_const_of_fderivWithin_eq_zero (hI'conv j₀)
            (fun s hs ↦ (hcoord_deriv w hw i j₀ s hs).differentiableAt.differentiableWithinAt)
            (fun s hs ↦ ?_) (hu j₀) (hw j₀)
          rw [(hcoord_deriv w hw i j₀ s hs).differentiableAt.fderivWithin
            ((hI'open j₀).uniqueDiffOn s hs)]
          ext
          have h0 := hq_diag (coordUpdate w j₀ s) (hcoord_mem w hw j₀ s hs) i j₀ hij
          simp [(hcoord_deriv w hw i j₀ s hs).deriv, h0]
        have hlw : coordUpdate w j₀ (w j₀) = w := by
          ext m; rw [coordUpdate_apply]; split_ifs with h <;> simp [h]
        dsimp [φ] at hconst
        rw [hlw] at hconst
        exact hconst.symm
  exact (hfin d le_rfl v hv (fun _ _ ↦ rfl) (fun j hj ↦ absurd hj (Nat.not_le_of_lt j.2))).symm

/-- Separability bridge: if `q : ℝ^d → ℝ^d` is `C³` on an open product box
`U' = {u | ∀ i, u i ∈ I' i}` of open convex intervals containing nonempty compact convex `K'` and
its Fréchet derivative at every `u ∈ U'` is diagonal with nonzero diagonal entries, then `q` acts
coordinatewise on `U'`, yielding `DiagonalReparam d`. -/
noncomputable def DiagonalReparam.of_diagonal_fderiv
    {K' : Set (EuclideanSpace ℝ (Fin d))} (hK'ne : K'.Nonempty) (hK'comp : IsCompact K')
    (hK'conv : Convex ℝ K') {I' : Fin d → Set ℝ} (hI'open : ∀ i, IsOpen (I' i))
    (hI'conv : ∀ i, Convex ℝ (I' i)) (hK'I' : ∀ u ∈ K', ∀ i, u i ∈ I' i)
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hq_cd : ContDiffOn ℝ 3 q {u | ∀ i, u i ∈ I' i})
    (hq_diag : ∀ u ∈ ({u | ∀ i, u i ∈ I' i} : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i j, i ≠ j → (fderiv ℝ q u (EuclideanSpace.single j 1)) i = 0)
    (hq_diag_ne : ∀ u ∈ ({u | ∀ i, u i ∈ I' i} : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i, (fderiv ℝ q u (EuclideanSpace.single i 1)) i ≠ 0)
    (himg_conv : Convex ℝ (q '' K')) (himg_comp : IsCompact (q '' K')) :
    DiagonalReparam d :=
  let u₀ : EuclideanSpace ℝ (Fin d) := hK'ne.some
  let qCoord : Fin d → ℝ → ℝ := fun i t ↦ (q (coordUpdate u₀ i t)) i
  { K' := K'
    I' := I'
    basepoint := fun i ↦ u₀ i
    qCoord := qCoord
    q := fun u ↦ WithLp.toLp 2 (fun i ↦ qCoord i (u i))
    K'_nonempty := hK'ne
    K'_compact := hK'comp
    K'_convex := hK'conv
    I'_open := hI'open
    I'_convex := hI'conv
    basepoint_mem := fun i ↦ hK'I' u₀ hK'ne.some_mem i
    coord_mem_I' := hK'I'
    q_eq_coord := fun _ ↦ rfl
    qCoord_contDiffOn := fun i ↦
      (contDiff_coordProj i).comp_contDiffOn
        (hq_cd.comp (contDiff_coordUpdate u₀ i).contDiffOn
          (fun s hs k ↦ by
            rw [coordUpdate_apply]; split_ifs with h
            · subst h; exact hs
            · exact hK'I' u₀ hK'ne.some_mem k))
    deriv_qCoord_ne_zero := fun i t ht ↦ by
      have hu₀_mem : ∀ k, (coordUpdate u₀ i t) k ∈ I' k := fun k ↦ by
        rw [coordUpdate_apply]; split_ifs with h
        · subst h; exact ht
        · exact hK'I' u₀ hK'ne.some_mem k
      have hqs : DifferentiableAt ℝ q (coordUpdate u₀ i t) :=
        (hq_cd.contDiffAt ((isOpen_boxSet I' hI'open).mem_nhds hu₀_mem)).differentiableAt
          (by norm_num)
      have hd : HasDerivAt (qCoord i)
          ((fderiv ℝ q (coordUpdate u₀ i t) (EuclideanSpace.single i 1)) i) t := by
        simpa [qCoord, Function.comp_def, coordProj] using
          (hasFDerivAt_coordProj i (q (coordUpdate u₀ i t))).comp_hasDerivAt t
            (hqs.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_coordUpdate u₀ i t))
      rw [hd.deriv]
      exact hq_diag_ne (coordUpdate u₀ i t) hu₀_mem i
    image_convex := by
      have himg : (fun u ↦ WithLp.toLp 2 (fun i ↦ qCoord i (u i))) '' K' = q '' K' := by
        refine image_congr fun u hu ↦ ?_
        ext i
        exact (coordwise_indep_of_diagonal_fderiv hI'open hI'conv hq_cd hq_diag
          (fun k ↦ hK'I' u hu k)
          (fun k ↦ by
            rw [coordUpdate_apply]; split_ifs with h
            · subst h; exact hK'I' u hu k
            · exact hK'I' u₀ hK'ne.some_mem k)
          i (by rw [coordUpdate_apply]; simp)).symm
      exact himg.symm ▸ himg_conv
    image_compact := by
      have himg : (fun u ↦ WithLp.toLp 2 (fun i ↦ qCoord i (u i))) '' K' = q '' K' := by
        refine image_congr fun u hu ↦ ?_
        ext i
        exact (coordwise_indep_of_diagonal_fderiv hI'open hI'conv hq_cd hq_diag
          (fun k ↦ hK'I' u hu k)
          (fun k ↦ by
            rw [coordUpdate_apply]; split_ifs with h
            · subst h; exact hK'I' u hu k
            · exact hK'I' u₀ hK'ne.some_mem k)
          i (by rw [coordUpdate_apply]; simp)).symm
      exact himg.symm ▸ himg_comp }

@[simp]
theorem DiagonalReparam.of_diagonal_fderiv_K'
    {K' : Set (EuclideanSpace ℝ (Fin d))} (hK'ne : K'.Nonempty) (hK'comp : IsCompact K')
    (hK'conv : Convex ℝ K') {I' : Fin d → Set ℝ} (hI'open : ∀ i, IsOpen (I' i))
    (hI'conv : ∀ i, Convex ℝ (I' i)) (hK'I' : ∀ u ∈ K', ∀ i, u i ∈ I' i)
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hq_cd : ContDiffOn ℝ 3 q {u | ∀ i, u i ∈ I' i})
    (hq_diag : ∀ u ∈ ({u | ∀ i, u i ∈ I' i} : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i j, i ≠ j → (fderiv ℝ q u (EuclideanSpace.single j 1)) i = 0)
    (hq_diag_ne : ∀ u ∈ ({u | ∀ i, u i ∈ I' i} : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i, (fderiv ℝ q u (EuclideanSpace.single i 1)) i ≠ 0)
    (himg_conv : Convex ℝ (q '' K')) (himg_comp : IsCompact (q '' K')) :
    (DiagonalReparam.of_diagonal_fderiv hK'ne hK'comp hK'conv hI'open hI'conv hK'I'
      hq_cd hq_diag hq_diag_ne himg_conv himg_comp).K' = K' := by
  rfl

@[simp]
theorem DiagonalReparam.of_diagonal_fderiv_I'
    {K' : Set (EuclideanSpace ℝ (Fin d))} (hK'ne : K'.Nonempty) (hK'comp : IsCompact K')
    (hK'conv : Convex ℝ K') {I' : Fin d → Set ℝ} (hI'open : ∀ i, IsOpen (I' i))
    (hI'conv : ∀ i, Convex ℝ (I' i)) (hK'I' : ∀ u ∈ K', ∀ i, u i ∈ I' i)
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hq_cd : ContDiffOn ℝ 3 q {u | ∀ i, u i ∈ I' i})
    (hq_diag : ∀ u ∈ ({u | ∀ i, u i ∈ I' i} : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i j, i ≠ j → (fderiv ℝ q u (EuclideanSpace.single j 1)) i = 0)
    (hq_diag_ne : ∀ u ∈ ({u | ∀ i, u i ∈ I' i} : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i, (fderiv ℝ q u (EuclideanSpace.single i 1)) i ≠ 0)
    (himg_conv : Convex ℝ (q '' K')) (himg_comp : IsCompact (q '' K')) :
    (DiagonalReparam.of_diagonal_fderiv hK'ne hK'comp hK'conv hI'open hI'conv hK'I'
      hq_cd hq_diag hq_diag_ne himg_conv himg_comp).I' = I' := by
  rfl

/-- `DiagonalReparam.of_diagonal_fderiv` agrees with `q` on the open box `{u | ∀ i, u i ∈ I' i}`. -/
theorem DiagonalReparam.of_diagonal_fderiv_q_eqOn
    {K' : Set (EuclideanSpace ℝ (Fin d))} (hK'ne : K'.Nonempty) (hK'comp : IsCompact K')
    (hK'conv : Convex ℝ K') {I' : Fin d → Set ℝ} (hI'open : ∀ i, IsOpen (I' i))
    (hI'conv : ∀ i, Convex ℝ (I' i)) (hK'I' : ∀ u ∈ K', ∀ i, u i ∈ I' i)
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hq_cd : ContDiffOn ℝ 3 q {u | ∀ i, u i ∈ I' i})
    (hq_diag : ∀ u ∈ ({u | ∀ i, u i ∈ I' i} : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i j, i ≠ j → (fderiv ℝ q u (EuclideanSpace.single j 1)) i = 0)
    (hq_diag_ne : ∀ u ∈ ({u | ∀ i, u i ∈ I' i} : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i, (fderiv ℝ q u (EuclideanSpace.single i 1)) i ≠ 0)
    (himg_conv : Convex ℝ (q '' K')) (himg_comp : IsCompact (q '' K')) :
    EqOn (DiagonalReparam.of_diagonal_fderiv hK'ne hK'comp hK'conv hI'open hI'conv hK'I'
      hq_cd hq_diag hq_diag_ne himg_conv himg_comp).q q {u | ∀ i, u i ∈ I' i} := by
  intro u hu
  ext i
  exact (coordwise_indep_of_diagonal_fderiv hI'open hI'conv hq_cd hq_diag hu
    (fun k ↦ by
      rw [coordUpdate_apply]; split_ifs with h
      · subst h; exact hu k
      · exact hK'I' hK'ne.some hK'ne.some_mem k)
    i (by rw [coordUpdate_apply]; simp)).symm

end DiagonalAssumption

section ScalarCalculusAndODE

variable {d : ℕ}

private lemma deriv_pos_or_neg_on_open_convex {I : Set ℝ} (hIopen : IsOpen I) (hIconv : Convex ℝ I)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f I) (hne : ∀ t ∈ I, deriv f t ≠ 0) :
    (∀ t ∈ I, 0 < deriv f t) ∨ (∀ t ∈ I, deriv f t < 0) := by
  have hcont : ContinuousOn (deriv f) I := by
    have hf' : ContDiffOn ℝ ((0 : ℕ) + 1) f I := by simpa using hf
    rw [contDiffOn_succ_iff_deriv_of_isOpen hIopen] at hf'
    exact hf'.2.2.continuousOn
  by_cases hpos : ∃ t₀ ∈ I, 0 < deriv f t₀
  · left; obtain ⟨t₀, ht₀, hgt⟩ := hpos; intro t ht; by_contra hle; push Not at hle
    obtain ⟨s, hs, hs0⟩ := hIconv.isPreconnected.intermediate_value₂ ht ht₀ hcont
      continuousOn_const (lt_of_le_of_ne hle (hne t ht)).le hgt.le
    exact hne s hs hs0
  · right; push Not at hpos; intro t ht; exact lt_of_le_of_ne (hpos t ht) (hne t ht)

private lemma exists_smooth_inv_on_open_interval {I : Set ℝ} (hIopen : IsOpen I)
    (hIconv : Convex ℝ I) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f I)
    (hne : ∀ t ∈ I, deriv f t ≠ 0) :
    IsOpen (f '' I) ∧ InjOn f I ∧ ContDiffOn ℝ 3 (Function.invFunOn f I) (f '' I) ∧
      ∀ y ∈ f '' I,
        HasDerivAt (Function.invFunOn f I) (deriv f (Function.invFunOn f I y))⁻¹ y := by
  have hf1 : ContDiffOn ℝ 1 f I := hf.of_le (by norm_num)
  have hdiff : ∀ t ∈ I, HasDerivAt f (deriv f t) t := fun t ht ↦
    ((hf1.contDiffAt (hIopen.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
  have hinj : InjOn f I := by
    rcases deriv_pos_or_neg_on_open_convex hIopen hIconv hf1 hne with hpos | hneg
    · exact (strictMonoOn_of_deriv_pos hIconv hf1.continuousOn (by rwa [hIopen.interior_eq])).injOn
    · exact (strictAntiOn_of_deriv_neg hIconv hf1.continuousOn (by rwa [hIopen.interior_eq])).injOn
  let g : ℝ → ℝ := Function.invFunOn f I
  have hlocal : ∀ t₀ ∈ I, f '' I ∈ 𝓝 (f t₀) ∧ ContDiffAt ℝ 3 g (f t₀) ∧
      HasDerivAt g (deriv f (g (f t₀)))⁻¹ (f t₀) := by
    intro t₀ ht₀
    have hft₀ : ContDiffAt ℝ 3 f t₀ := hf.contDiffAt (hIopen.mem_nhds ht₀)
    let e : ℝ ≃L[ℝ] ℝ :=
      ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv f t₀) (hne t₀ ht₀))
    have hfe : HasFDerivAt f (e : ℝ →L[ℝ] ℝ) t₀ := by
      convert (hdiff t₀ ht₀).hasFDerivAt using 1
      ext; simp [e, ContinuousLinearEquiv.unitsEquivAut, mul_comm]
    have hstrict : HasStrictFDerivAt f (e : ℝ →L[ℝ] ℝ) t₀ :=
      hft₀.hasStrictFDerivAt hfe (by norm_num)
    let locInv := hft₀.localInverse hfe (by norm_num)
    have hloc_cd : ContDiffAt ℝ 3 locInv (f t₀) := hft₀.to_localInverse hfe (by norm_num)
    have hloc_in_I : ∀ᶠ y in 𝓝 (f t₀), locInv y ∈ I := by
      have hnhds : I ∈ 𝓝 (locInv (f t₀)) := by
        dsimp [locInv]
        rw [hft₀.localInverse_apply_image hfe (by norm_num)]
        exact hIopen.mem_nhds ht₀
      exact (hloc_cd.differentiableAt (by norm_num)).continuousAt.eventually hnhds
    have hev_eq : g =ᶠ[𝓝 (f t₀)] locInv := by
      filter_upwards [hstrict.eventually_right_inverse, hloc_in_I] with y hy_r hy_I
      have hy_r' : f (locInv y) = y := hy_r
      calc g y = g (f (locInv y)) := by rw [hy_r']
        _ = locInv y := hinj.leftInvOn_invFunOn hy_I
    have hev_mem : ∀ᶠ y in 𝓝 (f t₀), y ∈ f '' I := by
      filter_upwards [hstrict.eventually_right_inverse, hloc_in_I] with y hy_r hy_I
      exact ⟨locInv y, hy_I, hy_r⟩
    have hg_cd : ContDiffAt ℝ 3 g (f t₀) := hloc_cd.congr_of_eventuallyEq hev_eq
    have hg_deriv : HasDerivAt g (deriv f (g (f t₀)))⁻¹ (f t₀) := by
      have hgt0 : g (f t₀) = t₀ := hinj.leftInvOn_invFunOn ht₀
      have hfd0 : HasDerivAt f (deriv f (g (f t₀))) (g (f t₀)) := by
        rw [hgt0]; exact hdiff t₀ ht₀
      refine HasDerivAt.of_local_left_inverse (hg_cd.differentiableAt (by norm_num)).continuousAt
        hfd0 (by rw [hgt0]; exact hne t₀ ht₀) ?_
      filter_upwards [hev_mem] with y hy
      exact Function.invFunOn_eq hy
    exact ⟨eventually_mem_set.mp hev_mem, hg_cd, hg_deriv⟩
  refine ⟨?_, hinj, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]; rintro y ⟨t₀, ht₀, rfl⟩
    exact (hlocal t₀ ht₀).1
  · rintro y ⟨t₀, ht₀, rfl⟩
    exact (hlocal t₀ ht₀).2.1.contDiffWithinAt
  · rintro y ⟨t₀, ht₀, rfl⟩
    exact (hlocal t₀ ht₀).2.2

/-- Variation-of-constants first derivative `R̃_i'(t) = q_i'(t) ∫_{C_i}^t (1 / q_i'(s)) ds`. -/
@[expose] noncomputable def tildeRDeriv (D : DiagonalReparam d) (i : Fin d) (t : ℝ) : ℝ :=
  deriv (D.qCoord i) t * ∫ s in D.basepoint i..t, (deriv (D.qCoord i) s)⁻¹

/-- Definitional unfolding of `tildeRDeriv`. -/
theorem tildeRDeriv_def (D : DiagonalReparam d) (i : Fin d) (t : ℝ) :
    tildeRDeriv D i t = deriv (D.qCoord i) t * ∫ s in D.basepoint i..t, (deriv (D.qCoord i) s)⁻¹ :=
  rfl

/-- Variation-of-constants scalar primitive `R̃_i(t) = ∫_{C_i}^t R̃_i'(s) ds`. -/
@[expose] noncomputable def tildeR (D : DiagonalReparam d) (i : Fin d) (t : ℝ) : ℝ :=
  ∫ s in D.basepoint i..t, tildeRDeriv D i s

/-- Definitional unfolding of `tildeR`. -/
theorem tildeR_def (D : DiagonalReparam d) (i : Fin d) (t : ℝ) :
    tildeR D i t = ∫ s in D.basepoint i..t, tildeRDeriv D i s :=
  rfl

/-- Coordinate inverse `q_i⁻¹ : ℝ → ℝ` on `D.I' i`. -/
@[expose] noncomputable def qInvCoord (D : DiagonalReparam d) (i : Fin d) : ℝ → ℝ :=
  Function.invFunOn (D.qCoord i) (D.I' i)

/-- Implicit OMD regularizer `R_0(x) = ∑ i, R̃_i(q_i⁻¹(x_i))`. -/
@[expose] noncomputable def implicitRegularizer (D : DiagonalReparam d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, tildeR D i (qInvCoord D i (x i))

/-- Definitional unfolding of `implicitRegularizer`. -/
theorem implicitRegularizer_def (D : DiagonalReparam d) (x : EuclideanSpace ℝ (Fin d)) :
    implicitRegularizer D x = ∑ i : Fin d, tildeR D i (qInvCoord D i (x i)) :=
  rfl

private lemma contDiffOn_deriv_of_succ {I : Set ℝ} (hI : IsOpen I) {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (n + 1 : ℕ) g I) : ContDiffOn ℝ n (deriv g) I := by
  have hg' : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) g I := by exact_mod_cast hg
  rw [contDiffOn_succ_iff_deriv_of_isOpen hI] at hg'
  exact hg'.2.2

private lemma integral_hasDerivAt_of_continuousOn {I : Set ℝ} (hIopen : IsOpen I)
    (hIconv : Convex ℝ I) {c : ℝ} (hc : c ∈ I) {g : ℝ → ℝ} (hg : ContinuousOn g I)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun u ↦ ∫ s in c..u, g s) (g t) t := by
  refine intervalIntegral.integral_hasDerivAt_right
    (hg.mono (hIconv.ordConnected.uIcc_subset hc ht)).intervalIntegrable ?_ ?_
  · exact ContinuousAt.stronglyMeasurableAtFilter hIopen
      (fun s hs ↦ hg.continuousAt (hIopen.mem_nhds hs)) t ht
  · exact hg.continuousAt (hIopen.mem_nhds ht)

/-- Derivative formula for `tildeRDeriv D i` on `D.I' i`:
`(R̃_i')'(t) = q_i''(t) ∫_{C_i}^t (1 / q_i'(s)) ds + 1`. -/
theorem hasDerivAt_tildeRDeriv (D : DiagonalReparam d) (i : Fin d) {t : ℝ} (ht : t ∈ D.I' i) :
    HasDerivAt (tildeRDeriv D i)
      (deriv (deriv (D.qCoord i)) t * (∫ s in D.basepoint i..t, (deriv (D.qCoord i) s)⁻¹) + 1)
      t := by
  have hcd_d1 : ContDiffOn ℝ 1 (deriv (D.qCoord i)) (D.I' i) :=
    (contDiffOn_deriv_of_succ (D.I'_open i) (D.qCoord_contDiffOn i)).of_le (by norm_num)
  have hd1_diff : HasDerivAt (deriv (D.qCoord i)) (deriv (deriv (D.qCoord i)) t) t :=
    ((hcd_d1.contDiffAt ((D.I'_open i).mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
  have hinv_cont : ContinuousOn (fun s ↦ (deriv (D.qCoord i) s)⁻¹) (D.I' i) :=
    hcd_d1.continuousOn.inv₀ (fun s hs ↦ D.deriv_qCoord_ne_zero i s hs)
  have hint_deriv := integral_hasDerivAt_of_continuousOn (D.I'_open i) (D.I'_convex i)
    (D.basepoint_mem i) hinv_cont ht
  have hprod := hd1_diff.mul hint_deriv
  rwa [mul_inv_cancel₀ (D.deriv_qCoord_ne_zero i t ht)] at hprod

/-- Second-order ODE satisfied by `tildeRDeriv D i`:
`q_i'(t) * R̃_i''(t) - q_i''(t) * R̃_i'(t) - q_i'(t) = 0` for all `t ∈ D.I' i`. -/
theorem tildeR_second_deriv_ode (D : DiagonalReparam d) (i : Fin d) {t : ℝ} (ht : t ∈ D.I' i) :
    deriv (D.qCoord i) t * deriv (tildeRDeriv D i) t -
      deriv (deriv (D.qCoord i)) t * tildeRDeriv D i t - deriv (D.qCoord i) t = 0 := by
  rw [(hasDerivAt_tildeRDeriv D i ht).deriv, tildeRDeriv_def]
  ring

/-- `tildeRDeriv D i` is `C²` on `D.I' i`. -/
theorem tildeRDeriv_contDiffOn (D : DiagonalReparam d) (i : Fin d) :
    ContDiffOn ℝ 2 (tildeRDeriv D i) (D.I' i) := by
  have hcd_d1 : ContDiffOn ℝ 2 (deriv (D.qCoord i)) (D.I' i) :=
    contDiffOn_deriv_of_succ (D.I'_open i) (D.qCoord_contDiffOn i)
  have hcd_d2 : ContDiffOn ℝ 1 (deriv (deriv (D.qCoord i))) (D.I' i) :=
    contDiffOn_deriv_of_succ (D.I'_open i) hcd_d1
  have hinv_cd : ContDiffOn ℝ 1 (fun s ↦ (deriv (D.qCoord i) s)⁻¹) (D.I' i) :=
    (hcd_d1.of_le (by norm_num)).inv (fun s hs ↦ D.deriv_qCoord_ne_zero i s hs)
  have hint_cd : ContDiffOn ℝ 1 (fun u ↦ ∫ s in D.basepoint i..u, (deriv (D.qCoord i) s)⁻¹)
      (D.I' i) := by
    have h0 : ContDiffOn ℝ ((0 : ℕ) + 1)
        (fun u ↦ ∫ s in D.basepoint i..u, (deriv (D.qCoord i) s)⁻¹) (D.I' i) := by
      rw [contDiffOn_succ_iff_deriv_of_isOpen (D.I'_open i)]
      have hprim : ∀ u ∈ D.I' i,
          HasDerivAt (fun v ↦ ∫ s in D.basepoint i..v, (deriv (D.qCoord i) s)⁻¹)
            (deriv (D.qCoord i) u)⁻¹ u := fun u hu ↦
        integral_hasDerivAt_of_continuousOn (D.I'_open i) (D.I'_convex i)
          (D.basepoint_mem i) hinv_cd.continuousOn hu
      exact ⟨fun u hu ↦ (hprim u hu).differentiableAt.differentiableWithinAt, by simp,
        (hinv_cd.of_le zero_le_one).congr (fun u hu ↦ (hprim u hu).deriv)⟩
    exact_mod_cast h0
  have hsucc : ContDiffOn ℝ ((1 : ℕ) + 1) (tildeRDeriv D i) (D.I' i) := by
    rw [contDiffOn_succ_iff_deriv_of_isOpen (D.I'_open i)]
    refine ⟨fun t ht ↦ (hasDerivAt_tildeRDeriv D i ht).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact ((hcd_d2.mul hint_cd).add contDiffOn_const).congr
      (fun t ht ↦ (hasDerivAt_tildeRDeriv D i ht).deriv)
  exact_mod_cast hsucc

/-- `tildeR D i` is `C³` on `D.I' i` with derivative `tildeRDeriv D i`. -/
theorem tildeR_contDiffOn (D : DiagonalReparam d) (i : Fin d) :
    ContDiffOn ℝ 3 (tildeR D i) (D.I' i) := by
  have hcd2 := tildeRDeriv_contDiffOn D i
  have hprim : ∀ t ∈ D.I' i, HasDerivAt (tildeR D i) (tildeRDeriv D i t) t := fun t ht ↦
    integral_hasDerivAt_of_continuousOn (D.I'_open i) (D.I'_convex i)
      (D.basepoint_mem i) hcd2.continuousOn ht
  have hsucc : ContDiffOn ℝ ((2 : ℕ) + 1) (tildeR D i) (D.I' i) := by
    rw [contDiffOn_succ_iff_deriv_of_isOpen (D.I'_open i)]
    exact ⟨fun t ht ↦ (hprim t ht).differentiableAt.differentiableWithinAt, by simp,
      hcd2.congr (fun t ht ↦ (hprim t ht).deriv)⟩
  exact_mod_cast hsucc

end ScalarCalculusAndODE

section RegularizerProperties

variable {d : ℕ}

/-- Open image box `U = {x | ∀ i, x i ∈ D.qCoord i '' D.I' i}` containing `K = D.q '' D.K'`. -/
@[expose] def DiagonalReparam.imageBox (D : DiagonalReparam d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ D.qCoord i '' D.I' i}

/-- `D.imageBox` is open. -/
theorem DiagonalReparam.isOpen_imageBox (D : DiagonalReparam d) : IsOpen D.imageBox :=
  isOpen_boxSet _ fun i ↦ (exists_smooth_inv_on_open_interval (D.I'_open i) (D.I'_convex i)
    (D.qCoord_contDiffOn i) (D.deriv_qCoord_ne_zero i)).1

/-- `D.q '' D.K'` is contained in `D.imageBox`. -/
theorem DiagonalReparam.image_subset_imageBox (D : DiagonalReparam d) :
    D.q '' D.K' ⊆ D.imageBox := by
  rintro x ⟨u, hu, rfl⟩ i
  refine ⟨u i, D.coord_mem_I' u hu i, ?_⟩
  rw [D.q_eq_coord]

/-- Inverse map `qInv x = WithLp.toLp 2 (fun i ↦ qInvCoord D i (x i))`. -/
@[expose] noncomputable def implicitQInv (D : DiagonalReparam d)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ qInvCoord D i (x i))

/-- `implicitQInv D` is `C³` on `D.imageBox`. -/
theorem implicitQInv_contDiffOn (D : DiagonalReparam d) :
    ContDiffOn ℝ 3 (implicitQInv D) D.imageBox :=
  contDiffOn_coordwise (fun _ hx ↦ hx) fun i ↦
    (exists_smooth_inv_on_open_interval (D.I'_open i) (D.I'_convex i)
      (D.qCoord_contDiffOn i) (D.deriv_qCoord_ne_zero i)).2.2.1

/-- `D.q` is `C³` on `D.boxDomain`. -/
theorem DiagonalReparam.q_contDiffOn_box (D : DiagonalReparam d) :
    ContDiffOn ℝ 3 D.q D.boxDomain := by
  have heq : D.q = fun u ↦ WithLp.toLp 2 (fun i ↦ D.qCoord i (u i)) := funext D.q_eq_coord
  rw [heq]
  exact contDiffOn_coordwise (fun _ hu ↦ hu) D.qCoord_contDiffOn

/-- `implicitRegularizer D` is `C³` on `D.imageBox`. -/
theorem implicitRegularizer_contDiffOn (D : DiagonalReparam d) :
    ContDiffOn ℝ 3 (implicitRegularizer D) D.imageBox := by
  rw [show implicitRegularizer D = fun x ↦ ∑ i : Fin d, tildeR D i (qInvCoord D i (x i)) from rfl]
  refine ContDiffOn.sum fun i _ ↦ ?_
  have hinv_cd := (exists_smooth_inv_on_open_interval (D.I'_open i) (D.I'_convex i)
    (D.qCoord_contDiffOn i) (D.deriv_qCoord_ne_zero i)).2.2.1
  exact (tildeR_contDiffOn D i).comp
    (hinv_cd.comp (contDiff_coordProj i).contDiffOn (fun x hx ↦ hx i))
    (fun x hx ↦ Function.invFunOn_mem (hx i))

private lemma hasDerivAt_scalar_regularizer (D : DiagonalReparam d) (i : Fin d) {y : ℝ}
    (hy : y ∈ D.qCoord i '' D.I' i) :
    HasDerivAt (fun z ↦ tildeR D i (qInvCoord D i z))
      (tildeRDeriv D i (qInvCoord D i y) * (deriv (D.qCoord i) (qInvCoord D i y))⁻¹) y := by
  have hinv_info := exists_smooth_inv_on_open_interval (D.I'_open i) (D.I'_convex i)
    (D.qCoord_contDiffOn i) (D.deriv_qCoord_ne_zero i)
  have hRtilde_d : HasDerivAt (tildeR D i) (tildeRDeriv D i (qInvCoord D i y))
      (qInvCoord D i y) :=
    integral_hasDerivAt_of_continuousOn (D.I'_open i) (D.I'_convex i) (D.basepoint_mem i)
      (tildeRDeriv_contDiffOn D i).continuousOn (Function.invFunOn_mem hy)
  exact hRtilde_d.comp y (hinv_info.2.2.2 y hy)

private lemma hasDerivAt_deriv_scalar_regularizer (D : DiagonalReparam d) (i : Fin d) {y : ℝ}
    (hy : y ∈ D.qCoord i '' D.I' i) :
    HasDerivAt (deriv (fun z ↦ tildeR D i (qInvCoord D i z)))
      ((deriv (D.qCoord i) (qInvCoord D i y)) ^ 2)⁻¹ y := by
  have hinv_info := exists_smooth_inv_on_open_interval (D.I'_open i) (D.I'_convex i)
    (D.qCoord_contDiffOn i) (D.deriv_qCoord_ne_zero i)
  have hgy : qInvCoord D i y ∈ D.I' i := Function.invFunOn_mem hy
  have hq'_ne : deriv (D.qCoord i) (qInvCoord D i y) ≠ 0 := D.deriv_qCoord_ne_zero i _ hgy
  have hev : deriv (fun z ↦ tildeR D i (qInvCoord D i z)) =ᶠ[𝓝 y]
      fun z ↦ tildeRDeriv D i (qInvCoord D i z) * (deriv (D.qCoord i) (qInvCoord D i z))⁻¹ := by
    filter_upwards [hinv_info.1.mem_nhds hy] with z hz
    exact (hasDerivAt_scalar_regularizer D i hz).deriv
  have hd1_cd := contDiffOn_deriv_of_succ (D.I'_open i) (D.qCoord_contDiffOn i)
  have hd1_d : HasDerivAt (deriv (D.qCoord i))
      (deriv (deriv (D.qCoord i)) (qInvCoord D i y)) (qInvCoord D i y) :=
    ((hd1_cd.contDiffAt ((D.I'_open i).mem_nhds hgy)).differentiableAt (by norm_num)).hasDerivAt
  have hinv_d : HasDerivAt (qInvCoord D i) (deriv (D.qCoord i) (qInvCoord D i y))⁻¹ y :=
    hinv_info.2.2.2 y hy
  have hnum : HasDerivAt (fun z ↦ tildeRDeriv D i (qInvCoord D i z))
      (deriv (tildeRDeriv D i) (qInvCoord D i y) *
        (deriv (D.qCoord i) (qInvCoord D i y))⁻¹) y :=
    ((hasDerivAt_tildeRDeriv D i hgy).comp y hinv_d).congr_deriv
      (by rw [(hasDerivAt_tildeRDeriv D i hgy).deriv, mul_comm])
  have hden_comp : HasDerivAt (fun z ↦ deriv (D.qCoord i) (qInvCoord D i z))
      (deriv (deriv (D.qCoord i)) (qInvCoord D i y) *
        (deriv (D.qCoord i) (qInvCoord D i y))⁻¹) y := by
    simpa [mul_comm, Function.comp_def] using hd1_d.comp y hinv_d
  have hprod := hnum.mul (hden_comp.inv hq'_ne)
  have hode := tildeR_second_deriv_ode D i hgy
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp only [Pi.inv_apply]
  field_simp [hq'_ne]
  linarith

private lemma fderiv_q_single (D : DiagonalReparam d) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ D.boxDomain) (j : Fin d) :
    fderiv ℝ D.q u (EuclideanSpace.single j 1) =
      EuclideanSpace.single j (deriv (D.qCoord j) (u j)) := by
  classical
  have hq_diff : DifferentiableAt ℝ D.q u :=
    ((D.q_contDiffOn_box.contDiffAt (D.isOpen_boxDomain.mem_nhds hu)).differentiableAt
      (by norm_num))
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j 1)).const_add u
  have hcomp : HasDerivAt (fun t : ℝ ↦ D.q (u + t • EuclideanSpace.single j 1))
      (fderiv ℝ D.q u (EuclideanSpace.single j 1)) 0 := by
    have h0 : HasFDerivAt D.q (fderiv ℝ D.q (u + (0 : ℝ) • EuclideanSpace.single j 1))
        (u + (0 : ℝ) • EuclideanSpace.single j 1) := by simpa using hq_diff.hasFDerivAt
    simpa [Function.comp_def] using h0.comp_hasDerivAt 0 hline
  have hcoord_line : (fun t : ℝ ↦ D.q (u + t • EuclideanSpace.single j 1)) = fun t ↦
      D.q u + (D.qCoord j (u j + t) - D.qCoord j (u j)) • EuclideanSpace.single j 1 := by
    ext t k
    rw [D.q_eq_coord, D.q_eq_coord]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    split_ifs with h <;> simp [h]
  have hqcoord_d : HasDerivAt (fun t ↦ D.qCoord j (u j + t)) (deriv (D.qCoord j) (u j)) 0 := by
    have h1 : HasDerivAt (D.qCoord j)
        (deriv (D.qCoord j) (u j + (0 : ℝ))) (u j + (0 : ℝ)) := by
      simpa using ((D.qCoord_contDiffOn j).contDiffAt
        ((D.I'_open j).mem_nhds (hu j))).differentiableAt (by norm_num) |>.hasDerivAt
    simpa [Function.comp_def] using h1.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (u j))
  have hcomp2 : HasDerivAt (fun t : ℝ ↦ D.q (u + t • EuclideanSpace.single j 1))
      (EuclideanSpace.single j (deriv (D.qCoord j) (u j))) 0 := by
    rw [hcoord_line]
    have h3 := ((hqcoord_d.sub_const (D.qCoord j (u j))).smul_const
      (EuclideanSpace.single j (1 : ℝ))).const_add (D.q u)
    convert h3 using 1
    ext k; simp [PiLp.single_apply]
  exact hcomp.unique hcomp2

private lemma fderiv_implicitRegularizer_single_of_mem (D : DiagonalReparam d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D.imageBox) (j : Fin d) :
    fderiv ℝ (implicitRegularizer D) x (EuclideanSpace.single j 1) =
      deriv (fun y ↦ tildeR D j (qInvCoord D j y)) (x j) := by
  classical
  have hR_dx : DifferentiableAt ℝ (implicitRegularizer D) x :=
    ((implicitRegularizer_contDiffOn D).contDiffAt (D.isOpen_imageBox.mem_nhds hx)).differentiableAt
      (by norm_num)
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j 1)).const_add x
  have ha : HasDerivAt (fun s : ℝ ↦ implicitRegularizer D (x + s • EuclideanSpace.single j 1))
      (fderiv ℝ (implicitRegularizer D) x (EuclideanSpace.single j 1)) 0 := by
    have h0 : HasFDerivAt (implicitRegularizer D)
        (fderiv ℝ (implicitRegularizer D) (x + (0 : ℝ) • EuclideanSpace.single j 1))
        (x + (0 : ℝ) • EuclideanSpace.single j 1) := by simpa using hR_dx.hasFDerivAt
    simpa [Function.comp_def] using h0.comp_hasDerivAt 0 hline
  have hb_eq : (fun s : ℝ ↦ implicitRegularizer D (x + s • EuclideanSpace.single j 1)) = fun s ↦
      tildeR D j (qInvCoord D j (x j + s)) +
        ∑ k ∈ Finset.univ.erase j, tildeR D k (qInvCoord D k (x k)) := by
    ext s
    rw [implicitRegularizer_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      simp [hkj]
  have hphi_d : HasDerivAt (fun s : ℝ ↦ tildeR D j (qInvCoord D j (x j + s)))
      (deriv (fun y ↦ tildeR D j (qInvCoord D j y)) (x j)) 0 := by
    have hp := hasDerivAt_scalar_regularizer D j (hx j)
    rw [← hp.deriv] at hp
    have hp0 : HasDerivAt (fun y ↦ tildeR D j (qInvCoord D j y))
        (deriv (fun y ↦ tildeR D j (qInvCoord D j y)) (x j + (0 : ℝ))) (x j + (0 : ℝ)) := by
      simpa using hp
    simpa [Function.comp_def] using hp0.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (x j))
  have hb : HasDerivAt (fun s : ℝ ↦ implicitRegularizer D (x + s • EuclideanSpace.single j 1))
      (deriv (fun y ↦ tildeR D j (qInvCoord D j y)) (x j)) 0 := by
    rw [hb_eq]
    simpa using hphi_d.add_const (∑ k ∈ Finset.univ.erase j, tildeR D k (qInvCoord D k (x k)))
  exact ha.unique hb

private lemma hessianOperator_implicitRegularizer_single (D : DiagonalReparam d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ D.boxDomain) (j : Fin d) :
    TauCeti.hessianOperator (implicitRegularizer D) (D.q u) (EuclideanSpace.single j 1) =
      EuclideanSpace.single j ((deriv (D.qCoord j) (u j)) ^ 2)⁻¹ := by
  classical
  have hqu : D.q u ∈ D.imageBox := fun k ↦ ⟨u k, hu k, by rw [D.q_eq_coord]⟩
  have hR_cd : ContDiffAt ℝ 2 (implicitRegularizer D) (D.q u) :=
    ((implicitRegularizer_contDiffOn D).contDiffAt
      (D.isOpen_imageBox.mem_nhds hqu)).of_le (by norm_num)
  have hR_d2 : DifferentiableAt ℝ (fderiv ℝ (implicitRegularizer D)) (D.q u) :=
    ((implicitRegularizer_contDiffOn D).contDiffAt (D.isOpen_imageBox.mem_nhds hqu)).fderiv_right
      (m := 1) (by norm_num) |>.differentiableAt one_ne_zero
  have hqInv_qu : qInvCoord D j ((D.q u) j) = u j := by
    have hinj := (exists_smooth_inv_on_open_interval (D.I'_open j) (D.I'_convex j)
      (D.qCoord_contDiffOn j) (D.deriv_qCoord_ne_zero j)).2.1
    have hqj : (D.q u) j = D.qCoord j (u j) := by rw [D.q_eq_coord]
    rw [hqj]; exact hinj.leftInvOn_invFunOn (hu j)
  ext i
  rw [TauCeti.hessianOperator_single_apply hR_cd i j, PiLp.single_apply]
  let line : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ D.q u + t • EuclideanSpace.single i 1
  have hline0 : line 0 = D.q u := by simp [line]
  have hline : HasDerivAt line (EuclideanSpace.single i 1) 0 := by
    simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1)).const_add
      (D.q u)
  have h1 :
      HasDerivAt (fun t ↦ fderiv ℝ (implicitRegularizer D) (line t) (EuclideanSpace.single j 1))
        (fderiv ℝ (fderiv ℝ (implicitRegularizer D)) (D.q u) (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)) 0 := by
    have hf0 : HasFDerivAt
        (fun x ↦ fderiv ℝ (implicitRegularizer D) x (EuclideanSpace.single j 1))
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
          (fderiv ℝ (fderiv ℝ (implicitRegularizer D)) (line 0))) (line 0) := by
      rw [hline0]
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp
        (D.q u) hR_d2.hasFDerivAt
    simpa [hline0, Function.comp_def] using hf0.comp_hasDerivAt 0 hline
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      fderiv ℝ (implicitRegularizer D) (line t) (EuclideanSpace.single j 1) =
        deriv (fun y ↦ tildeR D j (qInvCoord D j y)) ((line t) j) := by
    have hmem0 : line 0 ∈ D.imageBox := by rwa [hline0]
    filter_upwards [hline.continuousAt.eventually (D.isOpen_imageBox.mem_nhds hmem0)] with t ht
    exact fderiv_implicitRegularizer_single_of_mem D ht j
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hphi_d2 : HasDerivAt (fun t ↦ deriv (fun y ↦ tildeR D i (qInvCoord D i y)) ((line t) i))
        ((deriv (D.qCoord i) (qInvCoord D i ((D.q u) i))) ^ 2)⁻¹ 0 := by
      have hp2 : HasDerivAt (deriv (fun y ↦ tildeR D i (qInvCoord D i y)))
          ((deriv (D.qCoord i) (qInvCoord D i ((D.q u) i))) ^ 2)⁻¹ ((line 0) i) := by
        rw [hline0]; exact hasDerivAt_deriv_scalar_regularizer D i (hqu i)
      have hadd : HasDerivAt (fun t : ℝ ↦ (line t) i) 1 0 := by
        have heq : (fun t : ℝ ↦ (line t) i) = fun t ↦ (D.q u) i + t := by ext t; simp [line]
        rw [heq]; simpa using (hasDerivAt_id (0 : ℝ)).const_add ((D.q u) i)
      simpa [Function.comp_def] using hp2.comp 0 hadd
    rw [h1.unique (hphi_d2.congr_of_eventuallyEq hev), hqInv_qu]
  · simp only [hij, ↓reduceIte]
    have hconst : (fun t ↦ deriv (fun y ↦ tildeR D j (qInvCoord D j y)) ((line t) j)) =
        fun _ ↦ deriv (fun y ↦ tildeR D j (qInvCoord D j y)) ((D.q u) j) := by
      ext t; simp [line, Ne.symm hij]
    have h2 :
        HasDerivAt (fun t ↦ fderiv ℝ (implicitRegularizer D) (line t) (EuclideanSpace.single j 1))
          0 0 := by
      refine (hasDerivAt_const (0 : ℝ)
        (deriv (fun y ↦ tildeR D j (qInvCoord D j y)) ((D.q u) j))).congr_of_eventuallyEq ?_
      filter_upwards [hev] with t ht
      rw [ht, congr_fun hconst t]
    exact h1.unique h2

/-- Inverse-Hessian identity for `implicitRegularizer D`:
`TauCeti.hessianOperator (implicitRegularizer D) (D.q u) ∘L (Dq(u) ∘L Dq(u)ᵀ) = id` for every
`u ∈ D.boxDomain`. -/
theorem implicitRegularizer_hessian_eq_jacInv (D : DiagonalReparam d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ D.boxDomain) :
    (TauCeti.hessianOperator (implicitRegularizer D) (D.q u)).comp
      ((fderiv ℝ D.q u).comp (fderiv ℝ D.q u).adjoint) = ContinuousLinearMap.id ℝ _ := by
  classical
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [euclidean_eq_sum_single v]
  simp only [map_sum, map_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hadj : (fderiv ℝ D.q u).adjoint (EuclideanSpace.single j 1) =
      EuclideanSpace.single j (deriv (D.qCoord j) (u j)) := by
    apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_left]
    conv_lhs => rw [euclidean_eq_sum_single w]
    simp only [map_sum, map_smul, fderiv_q_single D hu, starRingEnd_apply, star_trivial, one_mul]
    have hsum : (∑ k : Fin d, (w k) • EuclideanSpace.single k (deriv (D.qCoord k) (u k))) j =
        w j * deriv (D.qCoord j) (u j) := by
      simp [Pi.single_apply]
    rw [hsum]; ring
  have hsingle_smul : EuclideanSpace.single j (deriv (D.qCoord j) (u j)) =
      deriv (D.qCoord j) (u j) • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [PiLp.single_apply]
  rw [hadj, hsingle_smul, map_smul, map_smul, fderiv_q_single D hu j, hsingle_smul]
  simp only [map_smul, hessianOperator_implicitRegularizer_single D hu j, smul_smul]
  have hmul : (deriv (D.qCoord j) (u j) * deriv (D.qCoord j) (u j)) *
      ((deriv (D.qCoord j) (u j)) ^ 2)⁻¹ = 1 := by
    rw [← sq]; exact mul_inv_cancel₀ (pow_ne_zero 2 (D.deriv_qCoord_ne_zero j (u j) (hu j)))
  ext k
  simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  split_ifs with hk <;> simp [hmul]

/-- Strong convexity of `implicitRegularizer D`: there exists `c > 0` such that
`implicitRegularizer D` is `c`-strongly convex on `K = D.q '' D.K'`. -/
theorem exists_implicitRegularizer_strongConvexOn (D : DiagonalReparam d) :
    ∃ c > 0, StrongConvexOn (D.q '' D.K') c (implicitRegularizer D) := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, zero_lt_one, D.image_convex, fun x _ y _ a b _ _ hab ↦ ?_⟩
    have hxy : x = y := Subsingleton.elim x y
    subst hxy
    have hx1 : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
    rw [hx1, sub_self, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
    have heq :
        implicitRegularizer D x = a * implicitRegularizer D x + b * implicitRegularizer D x := by
      linear_combination -implicitRegularizer D x * hab
    exact heq.le
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    let wFun : Fin d → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun i u ↦ ((deriv (D.qCoord i) (u i)) ^ 2)⁻¹
    have hw_cont : ∀ i, ContinuousOn (wFun i) D.K' := fun i ↦ by
      have hd1_cont :=
        (contDiffOn_deriv_of_succ (D.I'_open i) (D.qCoord_contDiffOn i)).continuousOn
      have hproj : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ u i) :=
        (continuous_apply i).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous
      refine ((hd1_cont.comp hproj.continuousOn (fun u hu ↦ D.coord_mem_I' u hu i)).pow 2).inv₀ ?_
      intro u hu
      exact pow_ne_zero 2 (D.deriv_qCoord_ne_zero i (u i) (D.coord_mem_I' u hu i))
    let imgSet : Set ℝ := ⋃ i : Fin d, (wFun i) '' D.K'
    have himg_comp : IsCompact imgSet :=
      isCompact_iUnion fun i ↦ D.K'_compact.image_of_continuousOn (hw_cont i)
    have himg_ne : imgSet.Nonempty := by
      obtain ⟨u₀, hu₀⟩ := D.K'_nonempty
      exact ⟨wFun ⟨0, hdpos⟩ u₀, mem_iUnion.mpr ⟨⟨0, hdpos⟩, u₀, hu₀, rfl⟩⟩
    obtain ⟨c, hc_mem, hc_min⟩ := himg_comp.exists_isMinOn himg_ne continuousOn_id
    rcases mem_iUnion.mp hc_mem with ⟨iMin, uMin, huMin, rfl⟩
    have hc : 0 < wFun iMin uMin := inv_pos.mpr (sq_pos_of_ne_zero
      (D.deriv_qCoord_ne_zero iMin (uMin iMin) (D.coord_mem_I' uMin huMin iMin)))
    refine ⟨wFun iMin uMin, hc, ?_⟩
    rw [strongConvexOn_iff_convex]
    have hsplit : (fun x : EuclideanSpace ℝ (Fin d) ↦
        implicitRegularizer D x - wFun iMin uMin / 2 * ‖x‖ ^ 2) = fun x ↦
        ∑ i : Fin d, (tildeR D i (qInvCoord D i (x i)) - wFun iMin uMin / 2 * (x i) ^ 2) := by
      ext x
      rw [implicitRegularizer_def, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hsplit]
    refine convexOn_finset_sum D.image_convex Finset.univ fun i _ ↦ ?_
    let proj_i : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
      (LinearMap.proj i).comp (EuclideanSpace.equiv (Fin d) ℝ).toLinearMap
    let I_K : Set ℝ := proj_i '' D.K'
    let J_K : Set ℝ := D.qCoord i '' I_K
    have hI_K_conv : Convex ℝ I_K := D.K'_convex.linear_image proj_i
    have hI_K_sub : I_K ⊆ D.I' i := by rintro t ⟨u, hu, rfl⟩; exact D.coord_mem_I' u hu i
    have hJ_K_sub : J_K ⊆ D.qCoord i '' D.I' i := image_mono hI_K_sub
    have hJ_K_conv : Convex ℝ J_K := by
      rw [convex_iff_ordConnected]
      refine ⟨fun y₁ hy₁ y₂ hy₂ y hy ↦ ?_⟩
      rcases deriv_pos_or_neg_on_open_convex (D.I'_open i) (D.I'_convex i)
        ((D.qCoord_contDiffOn i).of_le (by norm_num)) (D.deriv_qCoord_ne_zero i) with hpos | hneg
      · obtain ⟨t₁, ht₁, rfl⟩ := hy₁; obtain ⟨t₂, ht₂, rfl⟩ := hy₂
        exact hI_K_conv.isPreconnected.intermediate_value ht₁ ht₂
          ((D.qCoord_contDiffOn i).continuousOn.mono hI_K_sub) hy
      · obtain ⟨t₁, ht₁, rfl⟩ := hy₁; obtain ⟨t₂, ht₂, rfl⟩ := hy₂
        obtain ⟨t, ht, hqt⟩ := hI_K_conv.isPreconnected.intermediate_value ht₂ ht₁
          ((D.qCoord_contDiffOn i).continuousOn.neg.mono hI_K_sub)
          ⟨neg_le_neg hy.2, neg_le_neg hy.1⟩
        exact ⟨t, ht, neg_inj.mp hqt⟩
    have hinv_info := exists_smooth_inv_on_open_interval (D.I'_open i) (D.I'_convex i)
      (D.qCoord_contDiffOn i) (D.deriv_qCoord_ne_zero i)
    let g_i : ℝ → ℝ := fun y ↦ tildeR D i (qInvCoord D i y) - wFun iMin uMin / 2 * y ^ 2
    have hg_d1 : ∀ y ∈ D.qCoord i '' D.I' i,
        HasDerivAt g_i (deriv (fun z ↦ tildeR D i (qInvCoord D i z)) y - wFun iMin uMin * y) y := by
      intro y hy
      have h1 := hasDerivAt_scalar_regularizer D i hy
      rw [← h1.deriv] at h1
      have h2 : HasDerivAt (fun z : ℝ ↦ wFun iMin uMin / 2 * z ^ 2) (wFun iMin uMin * y) y := by
        have hsq : HasDerivAt (fun z : ℝ ↦ z * z) (1 * y + y * 1) y :=
          (hasDerivAt_id y).mul (hasDerivAt_id y)
        convert hsq.const_mul (wFun iMin uMin / 2) using 1
        · ext z; ring
        · ring
      exact h1.sub h2
    have hg_d2 : ∀ y ∈ D.qCoord i '' D.I' i,
        HasDerivAt (deriv g_i)
          (((deriv (D.qCoord i) (qInvCoord D i y)) ^ 2)⁻¹ - wFun iMin uMin) y := by
      intro y hy
      have hev : deriv g_i =ᶠ[𝓝 y]
          fun z ↦ deriv (fun w ↦ tildeR D i (qInvCoord D i w)) z - wFun iMin uMin * z := by
        filter_upwards [hinv_info.1.mem_nhds hy] with z hz
        exact (hg_d1 z hz).deriv
      have h2 : HasDerivAt (fun z : ℝ ↦ wFun iMin uMin * z) (wFun iMin uMin) y := by
        simpa using (hasDerivAt_id y).const_mul (wFun iMin uMin)
      exact ((hasDerivAt_deriv_scalar_regularizer D i hy).sub h2).congr_of_eventuallyEq hev
    have hg_conv_JK : ConvexOn ℝ J_K g_i := by
      refine convexOn_of_deriv2_nonneg hJ_K_conv
        (fun y hy ↦ (hg_d1 y (hJ_K_sub hy)).continuousAt.continuousWithinAt)
        (fun y hy ↦
          (hg_d1 y (hJ_K_sub (interior_subset hy))).differentiableAt.differentiableWithinAt)
        (fun y hy ↦
          (hg_d2 y (hJ_K_sub (interior_subset hy))).differentiableAt.differentiableWithinAt)
        ?_
      intro y hy
      simp only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply]
      rw [(hg_d2 y (hJ_K_sub (interior_subset hy))).deriv, sub_nonneg]
      rcases interior_subset hy with ⟨t, ⟨u, hu, rfl⟩, rfl⟩
      have hpu : proj_i u = u i := rfl
      rw [hpu, qInvCoord, hinv_info.2.1.leftInvOn_invFunOn (D.coord_mem_I' u hu i)]
      exact hc_min (mem_iUnion.mpr ⟨i, u, hu, rfl⟩)
    have hK_sub_pre : D.q '' D.K' ⊆ proj_i ⁻¹' J_K := by
      rintro x ⟨u, hu, rfl⟩
      refine ⟨u i, ⟨u, hu, rfl⟩, ?_⟩
      change D.qCoord i (u i) = (D.q u) i
      rw [D.q_eq_coord]
    exact (hg_conv_JK.comp_linearMap proj_i).subset hK_sub_pre D.image_convex

end RegularizerProperties

section RescaledImplicitOMD

variable {d : ℕ}

private lemma exists_reparamLipschitz_of_contDiffOn (S : ReparamJacobian d)
    (hq_cd : ContDiffOn ℝ 1 S.q S.U') (hqInv_cd : ContDiffOn ℝ 2 S.qInv S.U)
    (hR_cd : ContDiffOn ℝ 3 S.R S.U) (hR_sc : StrongConvexOn S.K 1 S.R) :
    ∃ G > 1, ReparamLipschitz S G := by
  have hq_d1_cont : ContinuousOn (fderiv ℝ S.q) S.K' := fun u hu ↦
    ((hq_cd.contDiffAt (S.U'_open.mem_nhds (S.K'_subset_U' hu))).fderiv_right (m := 0)
      (by norm_num)).continuousAt.continuousWithinAt
  have hR_d1_cont : ContinuousOn (fderiv ℝ S.R) S.K := fun x hx ↦
    ((hR_cd.contDiffAt (S.U_open.mem_nhds (S.K_subset_U hx))).fderiv_right (m := 0)
      (by norm_num)).continuousAt.continuousWithinAt
  have hR_d3_cont : ContinuousOn (fderiv ℝ (fderiv ℝ (fderiv ℝ S.R))) S.K := fun x hx ↦
    ((((hR_cd.contDiffAt (S.U_open.mem_nhds (S.K_subset_U hx))).fderiv_right (m := 2)
      (by norm_num)).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuousAt.continuousWithinAt
  have hqInv_d1_cont : ContinuousOn (fderiv ℝ S.qInv) S.K := fun x hx ↦
    ((hqInv_cd.contDiffAt (S.U_open.mem_nhds (S.K_subset_U hx))).fderiv_right (m := 0)
      (by norm_num)).continuousAt.continuousWithinAt
  have hqInv_d2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ S.qInv)) S.K := fun x hx ↦
    (((hqInv_cd.contDiffAt (S.U_open.mem_nhds (S.K_subset_U hx))).fderiv_right (m := 1)
      (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨Bq, hBq⟩ := S.K'_compact.exists_bound_of_continuousOn hq_d1_cont
  obtain ⟨BR1, hBR1⟩ := S.K_compact.exists_bound_of_continuousOn hR_d1_cont
  obtain ⟨BR3, hBR3⟩ := S.K_compact.exists_bound_of_continuousOn hR_d3_cont
  obtain ⟨BqI1, hBqI1⟩ := S.K_compact.exists_bound_of_continuousOn hqInv_d1_cont
  obtain ⟨BqI2, hBqI2⟩ := S.K_compact.exists_bound_of_continuousOn hqInv_d2_cont
  obtain ⟨M, hM⟩ := (S.K_compact.prod S.K_compact).exists_bound_of_continuousOn
    ((continuous_fst.sub continuous_snd).norm.continuousOn :
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.1 - p.2‖) (S.K ×ˢ S.K))
  let M_K : ℝ := max M 0
  have hMK : ∀ x ∈ S.K, ∀ y ∈ S.K, ‖x - y‖ ≤ M_K := fun x hx y hy ↦ by
    have h := hM (x, y) ⟨hx, hy⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  let G0 : ℝ := max (max (max Bq BR1) (max BR3 BqI1)) BqI2
  let G : ℝ := max 2 (2 * G0 + M_K * G0 ^ 2)
  have hG_gt : 1 < G := lt_of_lt_of_le (by norm_num) (le_max_left 2 _)
  have hBq_G0 : Bq ≤ G0 := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hBR1_G0 : BR1 ≤ G0 := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hBR3_G0 : BR3 ≤ G0 := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hBqI1_G0 : BqI1 ≤ G0 :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hBqI2_G0 : BqI2 ≤ G0 := le_max_right _ _
  have hG0_nn : 0 ≤ G0 := (norm_nonneg _).trans ((hBq _ S.K'_nonempty.some_mem).trans hBq_G0)
  have hMK_nn : 0 ≤ M_K := le_max_right _ _
  have hG0_le : G0 ≤ G :=
    (show G0 ≤ 2 * G0 + M_K * G0 ^ 2 by nlinarith [sq_nonneg G0]).trans (le_max_right 2 _)
  have hR_grad_lip : ∀ y₁ ∈ S.K, ∀ y₂ ∈ S.K,
      ‖fderiv ℝ S.R y₁ - fderiv ℝ S.R y₂‖ ≤ G0 ^ 2 * ‖y₁ - y₂‖ := by
    intro y₁ hy₁ y₂ hy₂
    refine norm_sub_le_of_fderiv_norm_le S.K_convex
      (fun z hz ↦ ((S.R_contDiffAt_three hz).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero) (fun z hz ↦ ?_) hy₁ hy₂
    rw [← TauCeti.toDual_hessianOperator]
    let toDualMap := (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin d))).toContinuousLinearEquiv.toContinuousLinearMap
    have hop : ‖toDualMap.comp (TauCeti.hessianOperator S.R z)‖ ≤
        ‖TauCeti.hessianOperator S.R z‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      rw [ContinuousLinearMap.comp_apply]
      exact (LinearIsometryEquiv.norm_map _ _).trans_le
        ((TauCeti.hessianOperator S.R z).le_opNorm v)
    refine hop.trans ?_
    have heq := S.hessianOperator_eq_adjoint_comp (S.mapsTo_qInv hz)
    rw [S.rightInvOn hz] at heq
    rw [heq]
    have hle := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ S.qInv z).adjoint (fderiv ℝ S.qInv z)
    rw [ContinuousLinearMap.adjoint.norm_map] at hle
    have hqI : ‖fderiv ℝ S.qInv z‖ ≤ G0 := (hBqI1 z hz).trans hBqI1_G0
    exact hle.trans (by nlinarith [norm_nonneg (fderiv ℝ S.qInv z)])
  have hR_lip : ∀ y₁ ∈ S.K, ∀ y₂ ∈ S.K, |S.R y₁ - S.R y₂| ≤ G0 * ‖y₁ - y₂‖ :=
    fun y₁ hy₁ y₂ hy₂ ↦ norm_sub_le_of_fderiv_norm_le S.K_convex
      (fun z hz ↦ S.R_differentiableAt hz) (fun z hz ↦ (hBR1 z hz).trans hBR1_G0) hy₁ hy₂
  refine ⟨G, hG_gt,
    { one_lt_G := hG_gt
      q_lipschitz := fun u hu v hv ↦ norm_sub_le_of_fderiv_norm_le S.K'_convex
        (fun z hz ↦ S.q_differentiableAt hz)
        (fun z hz ↦ (hBq z hz).trans (hBq_G0.trans hG0_le)) hu hv
      R_strongConvex := hR_sc
      R_fderiv_le := fun x hx ↦ (hBR1 x hx).trans (hBR1_G0.trans hG0_le)
      R_d3_le := fun x hx ↦ (hBR3 x hx).trans (hBR3_G0.trans hG0_le)
      qInv_fderiv_le := fun x hx ↦ (hBqI1 x hx).trans (hBqI1_G0.trans hG0_le)
      qInv_d2_le := fun x hx ↦ (hBqI2 x hx).trans (hBqI2_G0.trans hG0_le)
      bregman_lipschitz_right := by
        intro x hx y₁ hy₁ y₂ hy₂
        have hdiff_id : bregmanDivergence S.R x y₁ - bregmanDivergence S.R x y₂ =
            (S.R y₂ - S.R y₁) + (fderiv ℝ S.R y₂ - fderiv ℝ S.R y₁) (x - y₂) +
              fderiv ℝ S.R y₁ (y₁ - y₂) := by
          rw [bregmanDivergence_def, bregmanDivergence_def]
          have hvec : x - y₁ = (x - y₂) + (y₂ - y₁) := by abel_nf
          have hneg : y₂ - y₁ = -(y₁ - y₂) := by abel_nf
          rw [hvec, map_add, hneg, map_neg, sub_apply]; ring
        rw [hdiff_id]
        have h1 : |S.R y₂ - S.R y₁| ≤ G0 * ‖y₁ - y₂‖ := by
          rw [norm_sub_rev]; exact hR_lip y₂ hy₂ y₁ hy₁
        have h2 : |(fderiv ℝ S.R y₂ - fderiv ℝ S.R y₁) (x - y₂)| ≤ G0 ^ 2 * ‖y₁ - y₂‖ * M_K := by
          have hop := (fderiv ℝ S.R y₂ - fderiv ℝ S.R y₁).le_opNorm (x - y₂)
          rw [Real.norm_eq_abs] at hop
          have hgl : ‖fderiv ℝ S.R y₂ - fderiv ℝ S.R y₁‖ ≤ G0 ^ 2 * ‖y₁ - y₂‖ := by
            have h := hR_grad_lip y₂ hy₂ y₁ hy₁
            rwa [norm_sub_rev y₂ y₁] at h
          exact hop.trans (mul_le_mul hgl (hMK x hx y₂ hy₂) (norm_nonneg _) (by positivity))
        have h3 : |fderiv ℝ S.R y₁ (y₁ - y₂)| ≤ G0 * ‖y₁ - y₂‖ := by
          have hop := (fderiv ℝ S.R y₁).le_opNorm (y₁ - y₂)
          rw [Real.norm_eq_abs] at hop
          exact hop.trans (mul_le_mul_of_nonneg_right ((hBR1 y₁ hy₁).trans hBR1_G0) (norm_nonneg _))
        have htri : |(S.R y₂ - S.R y₁) + (fderiv ℝ S.R y₂ - fderiv ℝ S.R y₁) (x - y₂) +
            fderiv ℝ S.R y₁ (y₁ - y₂)| ≤
            |S.R y₂ - S.R y₁| + |(fderiv ℝ S.R y₂ - fderiv ℝ S.R y₁) (x - y₂)| +
              |fderiv ℝ S.R y₁ (y₁ - y₂)| :=
          (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
        have hsum_le : 2 * G0 + M_K * G0 ^ 2 ≤ G := le_max_right 2 _
        calc
          |(S.R y₂ - S.R y₁) + (fderiv ℝ S.R y₂ - fderiv ℝ S.R y₁) (x - y₂) +
              fderiv ℝ S.R y₁ (y₁ - y₂)|
              ≤ G0 * ‖y₁ - y₂‖ + G0 ^ 2 * ‖y₁ - y₂‖ * M_K + G0 * ‖y₁ - y₂‖ := by linarith
          _ = (2 * G0 + M_K * G0 ^ 2) * ‖y₁ - y₂‖ := by ring
          _ ≤ G * ‖y₁ - y₂‖ := mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _) }⟩

/-- Scale-normalized implicit Online Mirror Descent construction:
given `D : DiagonalReparam d`, let `R_0 = implicitRegularizer D` be `c`-strongly convex on
`K = D.q '' D.K'` (`c > 0`). Rescaling by `r = √c` via `qHat(u) = r • q(u)`,
`qInvHat(xHat) = q⁻¹(r⁻¹ • xHat)`, and `RHat(xHat) = R_0(r⁻¹ • xHat)` produces a `1`-strongly
convex `ReparamJacobian d` system `S` (`S.K' = D.K'`, `S.q = qHat`, `S.R = RHat`) with
`ReparamLipschitz S G` (`G > 1`), exact trajectory invariance
`reparamOgdSeq D.K' S.q (fun t xHat ↦ f t (r⁻¹ • xHat)) η u₁ = reparamOgdSeq D.K' D.q f η u₁`,
and `BoundedLossAndDiameter S.K S.R (fun t xHat ↦ f t (r⁻¹ • xHat)) T G_F D_diam` whenever `f_t`
are convex and differentiable on `D.q '' D.K'` with `‖gradient (fun u ↦ f t (D.q u)) u‖ ≤ G_F'`
on `D.K'`. -/
theorem exists_rescaled_implicit_omd (D : DiagonalReparam d)
    {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {T : ℕ} {G_F' : ℝ} (hGF' : 0 ≤ G_F')
    (hf_conv : ∀ t < T, ConvexOn ℝ (D.q '' D.K') (f t))
    (hf_diff : ∀ t < T, ∀ x ∈ D.q '' D.K', DifferentiableAt ℝ (f t) x)
    (hf_grad_le : ∀ t < T, ∀ u ∈ D.K', ‖gradient (fun z ↦ f t (D.q z)) u‖ ≤ G_F') :
    ∃ (c : ℝ) (S : ReparamJacobian d) (G G_F D_diam : ℝ),
      0 < c ∧ 1 < G ∧ S.K' = D.K' ∧
      (∀ u, S.q u = Real.sqrt c • D.q u) ∧
      (∀ xHat, S.R xHat = implicitRegularizer D ((Real.sqrt c)⁻¹ • xHat)) ∧
      ReparamLipschitz S G ∧
      (∀ (η : ℝ) (u₁ : EuclideanSpace ℝ (Fin d)),
        reparamOgdSeq D.K' S.q (fun t xHat ↦ f t ((Real.sqrt c)⁻¹ • xHat)) η u₁ =
          reparamOgdSeq D.K' D.q f η u₁) ∧
      BoundedLossAndDiameter S.K S.R (fun t xHat ↦ f t ((Real.sqrt c)⁻¹ • xHat)) T G_F D_diam := by
  obtain ⟨c, hc, hR0_sc⟩ := exists_implicitRegularizer_strongConvexOn D
  let r : ℝ := Real.sqrt c
  have hr : 0 < r := Real.sqrt_pos.mpr hc
  have hr_ne : r ≠ 0 := hr.ne'
  have hr_sq : r ^ 2 = c := Real.sq_sqrt hc.le
  let qHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun u ↦ r • D.q u
  let qInvHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun xHat ↦ implicitQInv D (r⁻¹ • xHat)
  let RHat : EuclideanSpace ℝ (Fin d) → ℝ := fun xHat ↦ implicitRegularizer D (r⁻¹ • xHat)
  let KHat : Set (EuclideanSpace ℝ (Fin d)) := qHat '' D.K'
  let UHat : Set (EuclideanSpace ℝ (Fin d)) := (fun xHat ↦ r⁻¹ • xHat) ⁻¹' D.imageBox
  have hKHat_eq : KHat = (fun x ↦ r • x) '' (D.q '' D.K') := by
    ext xHat; simp only [KHat, qHat, mem_image]; constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨D.q u, ⟨u, hu, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩
  have hKHat_conv : Convex ℝ KHat := by
    rw [hKHat_eq]; exact D.image_convex.linear_image (LinearMap.lsmul ℝ _ r)
  have hUHat_open : IsOpen UHat := D.isOpen_imageBox.preimage (continuous_const_smul r⁻¹)
  have hKHat_sub_UHat : KHat ⊆ UHat := by
    rintro xHat ⟨u, hu, rfl⟩
    change r⁻¹ • (r • D.q u) ∈ D.imageBox
    rw [inv_smul_smul₀ hr_ne]; exact D.image_subset_imageBox ⟨u, hu, rfl⟩
  have hleftInv : LeftInvOn qInvHat qHat D.K' := by
    intro u hu
    change implicitQInv D (r⁻¹ • (r • D.q u)) = u
    rw [inv_smul_smul₀ hr_ne]; ext i
    have hinj := (exists_smooth_inv_on_open_interval (D.I'_open i) (D.I'_convex i)
      (D.qCoord_contDiffOn i) (D.deriv_qCoord_ne_zero i)).2.1
    have hqi : (D.q u) i = D.qCoord i (u i) := by rw [D.q_eq_coord]
    change qInvCoord D i ((D.q u) i) = u i
    rw [hqi]; exact hinj.leftInvOn_invFunOn (D.coord_mem_I' u hu i)
  have hqHat_cd3 : ContDiffOn ℝ 3 qHat D.boxDomain := D.q_contDiffOn_box.const_smul r
  have hscale_cd : ContDiff ℝ 3 (fun xHat : EuclideanSpace ℝ (Fin d) ↦ r⁻¹ • xHat) :=
    contDiff_id.const_smul r⁻¹
  have hqInvHat_cd3 : ContDiffOn ℝ 3 qInvHat UHat :=
    (implicitQInv_contDiffOn D).comp hscale_cd.contDiffOn (fun _ hx ↦ hx)
  have hRHat_cd3 : ContDiffOn ℝ 3 RHat UHat :=
    (implicitRegularizer_contDiffOn D).comp hscale_cd.contDiffOn (fun _ hx ↦ hx)
  have hfderiv_qHat : ∀ u ∈ D.boxDomain, fderiv ℝ qHat u = r • fderiv ℝ D.q u := fun u hu ↦
    (((D.q_contDiffOn_box.contDiffAt (D.isOpen_boxDomain.mem_nhds hu)).differentiableAt
      (by norm_num)).hasFDerivAt.const_smul r).fderiv
  have hfderiv_qInvHat : ∀ xHat ∈ UHat,
      fderiv ℝ qInvHat xHat = r⁻¹ • fderiv ℝ (implicitQInv D) (r⁻¹ • xHat) := by
    intro xHat hxHat
    have hdiff : DifferentiableAt ℝ (implicitQInv D) (r⁻¹ • xHat) :=
      ((implicitQInv_contDiffOn D).contDiffAt (D.isOpen_imageBox.mem_nhds hxHat)).differentiableAt
        (by norm_num)
    have hcomp := hdiff.hasFDerivAt.comp xHat ((hasFDerivAt_id xHat).const_smul r⁻¹)
    have heq : (fderiv ℝ (implicitQInv D) (r⁻¹ • xHat)).comp (r⁻¹ • ContinuousLinearMap.id ℝ _) =
        r⁻¹ • fderiv ℝ (implicitQInv D) (r⁻¹ • xHat) := by ext v; simp
    rw [← heq]; exact hcomp.fderiv
  have hfderiv_qInv_q : ∀ u ∈ D.K',
      (fderiv ℝ (implicitQInv D) (D.q u)).comp (fderiv ℝ D.q u) = ContinuousLinearMap.id ℝ _ := by
    intro u hu
    have hu_box : u ∈ D.boxDomain := D.K'_subset_boxDomain hu
    have hqu_box : D.q u ∈ D.imageBox := D.image_subset_imageBox ⟨u, hu, rfl⟩
    have hcomp := (((implicitQInv_contDiffOn D).contDiffAt
      (D.isOpen_imageBox.mem_nhds hqu_box)).differentiableAt (by norm_num)).hasFDerivAt.comp u
        (((D.q_contDiffOn_box.contDiffAt (D.isOpen_boxDomain.mem_nhds hu_box)).differentiableAt
          (by norm_num)).hasFDerivAt)
    have hev : (implicitQInv D ∘ D.q) =ᶠ[𝓝 u] id := by
      filter_upwards [D.isOpen_boxDomain.mem_nhds hu_box] with w hw
      ext i
      have hinj := (exists_smooth_inv_on_open_interval (D.I'_open i) (D.I'_convex i)
        (D.qCoord_contDiffOn i) (D.deriv_qCoord_ne_zero i)).2.1
      have hwi : (D.q w) i = D.qCoord i (w i) := by rw [D.q_eq_coord]
      change qInvCoord D i ((D.q w) i) = w i
      rw [hwi]; exact hinj.leftInvOn_invFunOn (hw i)
    exact (hcomp.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id u)
  have hfderiv_q_qInv : ∀ x ∈ D.q '' D.K',
      (fderiv ℝ D.q (implicitQInv D x)).comp (fderiv ℝ (implicitQInv D) x) =
        ContinuousLinearMap.id ℝ _ := by
    rintro x ⟨u, hu, rfl⟩
    have hu_box : u ∈ D.boxDomain := D.K'_subset_boxDomain hu
    have hqu_box : D.q u ∈ D.imageBox := D.image_subset_imageBox ⟨u, hu, rfl⟩
    have hqInv_eq : implicitQInv D (D.q u) = u := by
      have h1 : qInvHat (qHat u) = implicitQInv D (r⁻¹ • (r • D.q u)) := rfl
      rw [hleftInv hu, inv_smul_smul₀ hr_ne] at h1
      exact h1.symm
    have hq_d : HasFDerivAt D.q (fderiv ℝ D.q (implicitQInv D (D.q u)))
        (implicitQInv D (D.q u)) := by
      rw [hqInv_eq]
      exact (((D.q_contDiffOn_box.contDiffAt
        (D.isOpen_boxDomain.mem_nhds hu_box)).differentiableAt (by norm_num)).hasFDerivAt)
    have hcomp := hq_d.comp (D.q u) (((implicitQInv_contDiffOn D).contDiffAt
      (D.isOpen_imageBox.mem_nhds hqu_box)).differentiableAt (by norm_num)).hasFDerivAt
    have hev : (D.q ∘ implicitQInv D) =ᶠ[𝓝 (D.q u)] id := by
      filter_upwards [D.isOpen_imageBox.mem_nhds hqu_box] with y hy
      ext i
      rw [Function.comp_apply, id_eq, D.q_eq_coord]
      exact Function.invFunOn_eq (hy i)
    exact (hcomp.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id (D.q u))
  have hhess_RHat : ∀ xHat ∈ UHat,
      TauCeti.hessianOperator RHat xHat =
        (r ^ 2)⁻¹ • TauCeti.hessianOperator (implicitRegularizer D) (r⁻¹ • xHat) := by
    intro xHat hxHat
    have hR0_cd2 : ContDiffAt ℝ 2 (implicitRegularizer D) (r⁻¹ • xHat) :=
      ((implicitRegularizer_contDiffOn D).contDiffAt
        (D.isOpen_imageBox.mem_nhds hxHat)).of_le (by norm_num)
    have hR0_d2 : DifferentiableAt ℝ (fderiv ℝ (implicitRegularizer D)) (r⁻¹ • xHat) :=
      (hR0_cd2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hev_fd : fderiv ℝ RHat =ᶠ[𝓝 xHat] fun z ↦
        (fderiv ℝ (implicitRegularizer D) (r⁻¹ • z)).comp (r⁻¹ • ContinuousLinearMap.id ℝ _) := by
      filter_upwards [hUHat_open.mem_nhds hxHat] with z hz
      have hR0_dz : DifferentiableAt ℝ (implicitRegularizer D) (r⁻¹ • z) :=
        ((implicitRegularizer_contDiffOn D).contDiffAt
          (D.isOpen_imageBox.mem_nhds hz)).differentiableAt (by norm_num)
      exact (hR0_dz.hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul r⁻¹)).fderiv
    refine ContinuousLinearMap.ext fun v ↦ ?_
    apply ext_inner_right ℝ; intro w
    have hev_w : (fun z ↦ fderiv ℝ RHat z w) =ᶠ[𝓝 xHat]
        fun z ↦ fderiv ℝ (implicitRegularizer D) (r⁻¹ • z) (r⁻¹ • w) := by
      filter_upwards [hev_fd] with z hz
      simp [hz]
    have hfd_w := (ContinuousLinearMap.apply ℝ ℝ (r⁻¹ • w)).hasFDerivAt.comp xHat
      (hR0_d2.hasFDerivAt.comp xHat ((hasFDerivAt_id xHat).const_smul r⁻¹))
    have hfd2_vw : fderiv ℝ (fderiv ℝ RHat) xHat v w =
        fderiv ℝ (fderiv ℝ (implicitRegularizer D)) (r⁻¹ • xHat) (r⁻¹ • v) (r⁻¹ • w) := by
      have h1 := ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp xHat
        (((hRHat_cd3.contDiffAt (hUHat_open.mem_nhds hxHat)).fderiv_right (m := 1)
          (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).congr_of_eventuallyEq
          hev_w.symm
      have heq := congr_arg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L v) (h1.unique hfd_w)
      have hsymm := (hR0_cd2.isSymmSndFDerivAt (by norm_num)) (r⁻¹ • w) (r⁻¹ • v)
      simpa [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        hsymm] using heq
    rw [TauCeti.inner_hessianOperator_left, hfd2_vw, smul_apply,
      inner_smul_left, TauCeti.inner_hessianOperator_left]
    simp only [map_smul, smul_apply, smul_eq_mul, starRingEnd_apply, star_trivial]
    ring
  let S : ReparamJacobian d :=
    { K := KHat, K' := D.K', U := UHat, U' := D.boxDomain, R := RHat, q := qHat, qInv := qInvHat,
      K_nonempty := D.K'_nonempty.image qHat,
      K_compact := hKHat_eq ▸ D.image_compact.image (continuous_const_smul r),
      K_convex := hKHat_conv, K'_nonempty := D.K'_nonempty, K'_compact := D.K'_compact,
      K'_convex := D.K'_convex, U_open := hUHat_open, U'_open := D.isOpen_boxDomain,
      K_subset_U := hKHat_sub_UHat, K'_subset_U' := D.K'_subset_boxDomain,
      mapsTo_q := mapsTo_image qHat D.K',
      mapsTo_qInv := by rintro xHat ⟨u, hu, rfl⟩; rw [hleftInv hu]; exact hu,
      leftInvOn := hleftInv,
      rightInvOn := by rintro xHat ⟨u, hu, rfl⟩; rw [hleftInv hu],
      q_contDiffOn := hqHat_cd3.of_le (by norm_num),
      qInv_contDiffOn := hqInvHat_cd3.of_le (by norm_num),
      R_contDiffOn := hRHat_cd3,
      fderiv_qInv_comp_q := by
        intro u hu
        have hqu : qHat u ∈ UHat := hKHat_sub_UHat ⟨u, hu, rfl⟩
        rw [hfderiv_qInvHat _ hqu, hfderiv_qHat u (D.K'_subset_boxDomain hu)]
        have hinv_smul : r⁻¹ • (qHat u) = D.q u := by dsimp [qHat]; rw [inv_smul_smul₀ hr_ne]
        rw [hinv_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
          hfderiv_qInv_q u hu, smul_smul, inv_mul_cancel₀ hr_ne, one_smul]
      fderiv_q_comp_qInv := by
        rintro xHat ⟨u, hu, rfl⟩
        have hqu : qHat u ∈ UHat := hKHat_sub_UHat ⟨u, hu, rfl⟩
        rw [hleftInv hu, hfderiv_qHat u (D.K'_subset_boxDomain hu), hfderiv_qInvHat _ hqu]
        have hinv_smul : r⁻¹ • (qHat u) = D.q u := by dsimp [qHat]; rw [inv_smul_smul₀ hr_ne]
        have hqInv_qu : implicitQInv D (D.q u) = u := by
          have h1 : qInvHat (qHat u) = implicitQInv D (r⁻¹ • (qHat u)) := rfl
          rw [hleftInv hu, hinv_smul] at h1; exact h1.symm
        rw [hinv_smul]
        conv_lhs => lhs; rw [← hqInv_qu]
        rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
          hfderiv_q_qInv (D.q u) ⟨u, hu, rfl⟩, smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
      hessian_eq_jacInv := by
        intro u hu
        have hu_box : u ∈ D.boxDomain := D.K'_subset_boxDomain hu
        have hqu : qHat u ∈ UHat := hKHat_sub_UHat ⟨u, hu, rfl⟩
        rw [hhess_RHat _ hqu, hfderiv_qHat u hu_box, map_smul,
          ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
          ContinuousLinearMap.smul_comp, ← mul_smul, ContinuousLinearMap.comp_smul,
          ContinuousLinearMap.comp_smul, smul_smul]
        have hinv_smul : (r⁻¹ * r) • D.q u = D.q u := by rw [inv_mul_cancel₀ hr_ne, one_smul]
        rw [hinv_smul, implicitRegularizer_hessian_eq_jacInv D hu_box, smul_smul]
        have hcancel : (r ^ 2)⁻¹ * r * r = 1 := by field_simp [hr_ne]
        rw [hcancel, one_smul] }
  have hRHat_sc : StrongConvexOn S.K 1 S.R := by
    rw [strongConvexOn_iff_convex]
    let scaleInv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearMap.lsmul ℝ _ r⁻¹
    have hpre : S.K ⊆ scaleInv ⁻¹' (D.q '' D.K') := by
      rintro xHat ⟨u, hu, rfl⟩
      change r⁻¹ • (r • D.q u) ∈ D.q '' D.K'
      rw [inv_smul_smul₀ hr_ne]; exact ⟨u, hu, rfl⟩
    have hcomp_conv :=
      ((strongConvexOn_iff_convex.mp hR0_sc).comp_linearMap scaleInv).subset hpre hKHat_conv
    have heq_fun : (fun xHat : EuclideanSpace ℝ (Fin d) ↦ S.R xHat - 1 / 2 * ‖xHat‖ ^ 2) =
        ((fun x : EuclideanSpace ℝ (Fin d) ↦ implicitRegularizer D x - c / 2 * ‖x‖ ^ 2) ∘
          scaleInv) := by
      ext xHat
      simp only [Function.comp_apply, scaleInv, LinearMap.lsmul_apply, S, RHat, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      rw [mul_pow, inv_pow, hr_sq]
      field_simp [hc.ne']
    rwa [heq_fun]
  obtain ⟨G, hG_gt, hLip⟩ :=
    exists_reparamLipschitz_of_contDiffOn S (hqHat_cd3.of_le (by norm_num))
      (hqInvHat_cd3.of_le (by norm_num)) hRHat_cd3 hRHat_sc
  let fHat : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun t xHat ↦ f t (r⁻¹ • xHat)
  have hcomp_eq : ∀ t : ℕ, (fun u ↦ fHat t (S.q u)) = (fun u ↦ f t (D.q u)) := by
    intro t; ext u
    change f t (r⁻¹ • (r • D.q u)) = f t (D.q u)
    rw [inv_smul_smul₀ hr_ne]
  have hseq_eq : ∀ (η : ℝ) (u₁ : EuclideanSpace ℝ (Fin d)),
      reparamOgdSeq D.K' S.q fHat η u₁ = reparamOgdSeq D.K' D.q f η u₁ := by
    intro η u₁; funext n
    induction n with
    | zero => rfl
    | succ n ih => simp only [reparamOgdSeq_succ, ogdStep_def, hcomp_eq, ih]
  obtain ⟨M, hM⟩ := (S.K_compact.prod S.K_compact).exists_bound_of_continuousOn
    ((continuous_fst.sub continuous_snd).norm.continuousOn :
      ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.1 - p.2‖) (S.K ×ˢ S.K))
  let M_K : ℝ := max M 0
  have hMK : ∀ x ∈ S.K, ∀ y ∈ S.K, ‖x - y‖ ≤ M_K := fun x hx y hy ↦ by
    have h := hM (x, y) ⟨hx, hy⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans (le_max_left _ _)
  have hR_lip : ∀ x ∈ S.K, ∀ y ∈ S.K, |S.R x - S.R y| ≤ G * ‖x - y‖ :=
    fun x hx y hy ↦ norm_sub_le_of_fderiv_norm_le S.K_convex
      (fun z hz ↦ S.R_differentiableAt hz) hLip.R_fderiv_le hx hy
  refine ⟨c, S, G, G * G_F', 2 * G * M_K, hc, hG_gt, rfl, fun _ ↦ rfl, fun _ ↦ rfl, hLip, hseq_eq,
    { G_F_nonneg := mul_nonneg (zero_lt_one.trans hG_gt).le hGF'
      D_nonneg := mul_nonneg (mul_nonneg (by norm_num) (zero_lt_one.trans hG_gt).le)
        (le_max_right _ _)
      losses_convex := fun t ht ↦ by
        let scaleInv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
          LinearMap.lsmul ℝ _ r⁻¹
        have hpre : S.K ⊆ scaleInv ⁻¹' (D.q '' D.K') := by
          rintro xHat ⟨u, hu, rfl⟩
          change r⁻¹ • (r • D.q u) ∈ D.q '' D.K'
          rw [inv_smul_smul₀ hr_ne]; exact ⟨u, hu, rfl⟩
        exact ((hf_conv t ht).comp_linearMap scaleInv).subset hpre hKHat_conv
      losses_diff := by
        rintro t ht xHat ⟨u, hu, rfl⟩
        have hmem : r⁻¹ • qHat u ∈ D.q '' D.K' := by
          dsimp [qHat]; rw [inv_smul_smul₀ hr_ne]; exact ⟨u, hu, rfl⟩
        exact (hf_diff t ht _ hmem).comp (qHat u) (differentiableAt_id.const_smul r⁻¹)
      losses_grad_le := by
        rintro t ht xHat ⟨u, hu, rfl⟩
        have hqHat_u : qHat u ∈ S.K := ⟨u, hu, rfl⟩
        have hmem : r⁻¹ • qHat u ∈ D.q '' D.K' := by
          dsimp [qHat]; rw [inv_smul_smul₀ hr_ne]; exact ⟨u, hu, rfl⟩
        have hdiff_fHat : DifferentiableAt ℝ (fHat t) (qHat u) :=
          (hf_diff t ht _ hmem).comp (qHat u) (differentiableAt_id.const_smul r⁻¹)
        have hgrad_comp : gradient (fun z ↦ fHat t (S.q z)) u =
            (fderiv ℝ S.q u).adjoint (gradient (fHat t) (S.q u)) :=
          gradient_comp_eq_adjoint hdiff_fHat (S.q_differentiableAt hu)
        have hqInv_eq : S.qInv (S.q u) = u := S.leftInvOn hu
        have hgrad_inv : gradient (fHat t) (S.q u) =
            (fderiv ℝ S.qInv (S.q u)).adjoint (gradient (fun z ↦ fHat t (S.q z)) u) := by
          rw [hgrad_comp, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp]
          have hcomp_id : fderiv ℝ S.q u ∘SL fderiv ℝ S.qInv (S.q u) =
              ContinuousLinearMap.id ℝ _ := by
            conv_lhs => arg 1; rw [← hqInv_eq]
            exact S.fderiv_q_comp_qInv (S.q u) hqHat_u
          rw [hcomp_id, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
        rw [show qHat u = S.q u from rfl, hgrad_inv, hcomp_eq]
        have hop := (fderiv ℝ S.qInv (S.q u)).adjoint.le_opNorm (gradient (fun z ↦ f t (D.q z)) u)
        rw [ContinuousLinearMap.adjoint.norm_map] at hop
        exact hop.trans (mul_le_mul (hLip.qInv_fderiv_le (S.q u) hqHat_u)
          (hf_grad_le t ht u hu) (norm_nonneg _) (zero_lt_one.trans hG_gt).le)
      bregman_diam_le := by
        intro x hx y hy
        rw [bregmanDivergence_def]
        have h1 : S.R x - S.R y ≤ G * ‖x - y‖ := (le_abs_self _).trans (hR_lip x hx y hy)
        have h2 : -fderiv ℝ S.R y (x - y) ≤ G * ‖x - y‖ := by
          have hop := (fderiv ℝ S.R y).le_opNorm (x - y)
          rw [Real.norm_eq_abs] at hop
          exact (neg_le_abs _).trans
            (hop.trans (mul_le_mul_of_nonneg_right (hLip.R_fderiv_le y hy) (norm_nonneg _)))
        have hxy : ‖x - y‖ ≤ M_K := hMK x hx y hy
        have hG0 : 0 ≤ G := (zero_lt_one.trans hG_gt).le
        nlinarith }⟩

end RescaledImplicitOMD

end Papers.arxiv_2205_15235
