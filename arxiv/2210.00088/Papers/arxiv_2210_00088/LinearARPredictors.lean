module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mamadou Lamine Diop, William Kengne,
   "Statistical learning for $\psi$-weakly dependent processes", arXiv:2210.00088,
   https://arxiv.org/abs/2210.00088. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00088.AffineCausalResults
public import Papers.arxiv_2210_00088.BernoulliWeakDependence
public import Papers.arxiv_2210_00088.TwoPointClipRamp

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Affine
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Section 4 Linear Autoregressive Predictors and Joint Witness

Formalizes the Section 4.2 predictor regularity, compactness, and `(A1)`/`(A4)` results, and
constructs a joint standing-hypothesis non-vacuity witness:

- `isHolderCsOn_affineMap_of_lt_one`, `isHolderCsOn_affineMap`, `linearARPredictor_satisfies_A4`,
  `linearARPredictor_isHolderCsOn`, `linearARPredictorBCF`,
  `linearARPredictor_isCompact_of_isCompact`, `linearARPredictor_param_isCompact`: `(A4)` Hölder
  regularity $\mathcal{C}^s(\overline{\mathcal{X}})$ and pre-compactness / finite covering
  numbers for linear autoregressive predictors on bounded domains (`L853`).
- `linearARPredictor_lip_predict`, `lip_predict_satisfies_A1_of_isBounded`,
  `lip_predict_satisfies_A1_of_bounded_sup`: `(Lip_predict)` implies `(A1)` under either bounded
  `𝒳` (with compact `Θ` and pointwise continuity) or uniformly bounded `‖h_θ‖_∞` (`L796--806`).
- `exists_joint_standing_assumptions_witness`: complete `0-sorry` witness on
  `dyadicWindowProcessEuc 1 (1/2) 1` and `{clipRampEucBCF 1, constEucBCF (1/2)}`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ProbabilityTheory BoundedContinuousFunction RealInnerProductSpace

namespace Papers.arxiv_2210_00088

section LinearARAndA4

private lemma holderOnWith_affine_zero {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : Bornology.IsBounded S) {α : ℝ≥0} (hα : α ≤ 1) (c : ℝ)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    ∃ K : ℝ≥0, HolderOnWith K α
      (iteratedFDerivWithin ℝ 0 (fun x ↦ c + L x) S) S := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ max 1 (2 * R) := fun x hx y hy ↦ by
    have hx' : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hx
    have hy' : ‖y‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hy
    calc dist x y ≤ ‖x‖ + ‖y‖ := by rw [dist_eq_norm]; exact norm_sub_le x y
      _ ≤ 2 * R := by linarith
      _ ≤ max 1 (2 * R) := le_max_right _ _
  let D : ℝ≥0 := (max 1 (2 * R)).toNNReal
  have hD_coe : (D : ℝ) = max 1 (2 * R) := Real.coe_toNNReal _ (by positivity)
  let K : ℝ≥0 := ‖L‖₊ * D
  refine ⟨K, fun x hx y hy ↦ ?_⟩
  rw [edist_dist, dist_iteratedFDerivWithin_zero, Real.dist_eq,
    show (c + L x) - (c + L y) = L (x - y) by rw [map_sub]; ring]
  have hdist_rpow : dist x y ≤ (D : ℝ) * (dist x y) ^ (α : ℝ) := by
    have hd0 : 0 ≤ dist x y := dist_nonneg
    rcases le_or_gt (dist x y) 1 with hd1 | hd1
    · have h1 : (dist x y) ^ (1 : ℝ) ≤ (dist x y) ^ (α : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge' hd0 hd1 (NNReal.coe_nonneg α) hα
      rw [Real.rpow_one] at h1
      have h1D : (1 : ℝ) ≤ (D : ℝ) := hD_coe ▸ le_max_left 1 (2 * R)
      calc dist x y = 1 * dist x y := (one_mul _).symm
        _ ≤ (D : ℝ) * (dist x y) ^ (α : ℝ) :=
            mul_le_mul h1D h1 hd0 (by linarith)
    · have h1 : 1 ≤ (dist x y) ^ (α : ℝ) := Real.one_le_rpow hd1.le (NNReal.coe_nonneg α)
      calc dist x y ≤ (D : ℝ) := (hD x hx y hy).trans_eq hD_coe.symm
        _ = (D : ℝ) * 1 := (mul_one _).symm
        _ ≤ (D : ℝ) * (dist x y) ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_left h1 D.coe_nonneg
  have hle : |L (x - y)| ≤ (K : ℝ) * (dist x y) ^ (α : ℝ) := by
    calc |L (x - y)| ≤ ‖L‖ * ‖x - y‖ := by
          simpa [Real.norm_eq_abs] using L.le_opNorm (x - y)
      _ = ‖L‖ * dist x y := by rw [dist_eq_norm]
      _ ≤ ‖L‖ * ((D : ℝ) * (dist x y) ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left hdist_rpow (norm_nonneg L)
      _ = (K : ℝ) * (dist x y) ^ (α : ℝ) := by push_cast [K]; ring
  rw [edist_dist]
  calc ENNReal.ofReal |L (x - y)|
      ≤ ENNReal.ofReal ((K : ℝ) * (dist x y) ^ (α : ℝ)) := ENNReal.ofReal_le_ofReal hle
    _ = (K : ℝ≥0∞) * (ENNReal.ofReal (dist x y)) ^ (α : ℝ) := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg _)]

/-- Every affine map `x ↦ c + L x` on a bounded `𝒳 : Set (EuclideanSpace ℝ (Fin d))` belongs
to `C^s(closure 𝒳)` for `0 < s < 1` (without needing `UniqueDiffOn`). -/
theorem isHolderCsOn_affineMap_of_lt_one {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : Bornology.IsBounded 𝒳)
    (c : ℝ) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    IsHolderCsOn d s (closure 𝒳) (fun x ↦ c + L x) := by
  have hfloor : ⌊s⌋₊ = 0 := Nat.floor_eq_zero.mpr hs1
  rw [isHolderCsOn_iff, hfloor]
  refine ⟨hs0, (contDiff_const.add L.contDiff).contDiffOn, fun i hi ↦ ?_, ?_⟩
  · obtain rfl : i = 0 := Nat.le_zero.mp hi
    obtain ⟨R, hR⟩ := h𝒳.closure.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    refine ⟨|c| + ‖L‖ * R, fun x hx ↦ ?_⟩
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs]
    have hx' : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hx
    calc |c + L x| ≤ |c| + |L x| := abs_add_le _ _
      _ ≤ |c| + ‖L‖ * ‖x‖ := add_le_add le_rfl (by simpa [Real.norm_eq_abs] using L.le_opNorm x)
      _ ≤ |c| + ‖L‖ * R := add_le_add le_rfl (mul_le_mul_of_nonneg_left hx' (norm_nonneg L))
  · have hα : (s - ((0 : ℕ) : ℝ)).toNNReal ≤ 1 := by
      rw [Nat.cast_zero, sub_zero, Real.toNNReal_le_iff_le_coe]; exact hs1.le
    exact holderOnWith_affine_zero h𝒳.closure hα c L

/-- Every affine map `x ↦ c + L x` on a bounded `𝒳 : Set (EuclideanSpace ℝ (Fin d))` with
`UniqueDiffOn ℝ (closure 𝒳)` belongs to `C^s(closure 𝒳)` for every `s > 0`. -/
theorem isHolderCsOn_affineMap {d : ℕ} {s : ℝ} (hs : 0 < s)
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : Bornology.IsBounded 𝒳)
    (hU : UniqueDiffOn ℝ (closure 𝒳))
    (c : ℝ) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    IsHolderCsOn d s (closure 𝒳) (fun x ↦ c + L x) := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ c + L x
  have hf_cd : ContDiff ℝ ⊤ f := contDiff_const.add L.contDiff
  have h_one : ∃ C₁ : EuclideanSpace ℝ (Fin d) [×1]→L[ℝ] ℝ,
      ∀ x, iteratedFDeriv ℝ 1 f x = C₁ := by
    have hf_d1 : ∀ x, fderiv ℝ f x = L := fun x ↦ by
      have hf' : HasFDerivAt f (0 + L) x := (hasFDerivAt_const c x).add L.hasFDerivAt
      rw [zero_add] at hf'
      exact hf'.fderiv
    refine ⟨(continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm L, fun x ↦ ?_⟩
    ext m
    rw [iteratedFDeriv_one_apply, hf_d1 x]
    simp
  obtain ⟨C₁, hC₁⟩ := h_one
  have h_high : ∀ k : ℕ, ∀ x, iteratedFDeriv ℝ (k + 2) f x = 0 := by
    intro k
    induction k with
    | zero =>
      intro x
      rw [show (0 + 2 : ℕ) = 1 + 1 by rfl, iteratedFDeriv_succ_eq_comp_left,
        Function.comp_apply,
        show iteratedFDeriv ℝ 1 f = fun _ ↦ C₁ from funext hC₁,
        (hasFDerivAt_const C₁ x).fderiv, map_zero]
    | succ k ih =>
      intro x
      rw [show (k + 1 + 2 : ℕ) = (k + 2) + 1 by ring, iteratedFDeriv_succ_eq_comp_left,
        Function.comp_apply,
        show iteratedFDeriv ℝ (k + 2) f = fun _ ↦ 0 from funext ih,
        (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin d) [×k + 2]→L[ℝ] ℝ) x).fderiv, map_zero]
  have hEq : ∀ i x, x ∈ closure 𝒳 → iteratedFDerivWithin ℝ i f (closure 𝒳) x =
      iteratedFDeriv ℝ i f x := fun i x hx ↦
    iteratedFDerivWithin_eq_iteratedFDeriv hU (hf_cd.contDiffAt.of_le le_top) hx
  rw [isHolderCsOn_iff]
  refine ⟨hs, (hf_cd.of_le le_top).contDiffOn, fun i _ ↦ ?_, ?_⟩
  · rcases i with _ | _ | k
    · obtain ⟨R, hR⟩ := h𝒳.closure.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
      refine ⟨|c| + ‖L‖ * R, fun x hx ↦ ?_⟩
      rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs]
      have hx' : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hx
      calc |f x| ≤ |c| + |L x| := abs_add_le _ _
        _ ≤ |c| + ‖L‖ * ‖x‖ := add_le_add le_rfl (by simpa [Real.norm_eq_abs] using L.le_opNorm x)
        _ ≤ |c| + ‖L‖ * R := add_le_add le_rfl (mul_le_mul_of_nonneg_left hx' (norm_nonneg L))
    · refine ⟨‖C₁‖, fun x hx ↦ ?_⟩
      rw [hEq 1 x hx, hC₁ x]
    · refine ⟨0, fun x hx ↦ ?_⟩
      rw [hEq (k + 2) x hx, h_high k x, norm_zero]
  · cases hfl : ⌊s⌋₊ with
    | zero =>
      have hα : (s - ((0 : ℕ) : ℝ)).toNNReal ≤ 1 := by
        rw [Real.toNNReal_le_iff_le_coe]
        have hlt := Nat.lt_floor_add_one s
        rw [hfl, Nat.cast_zero] at hlt
        rw [Nat.cast_zero, NNReal.coe_one]
        linarith
      exact holderOnWith_affine_zero h𝒳.closure hα c L
    | succ m =>
      cases m with
      | zero =>
        refine ⟨0, fun x hx y hy ↦ ?_⟩
        rw [hEq 1 x hx, hEq 1 y hy, hC₁ x, hC₁ y, edist_self]
        simp
      | succ k =>
        refine ⟨0, fun x hx y hy ↦ ?_⟩
        rw [hEq (k + 2) x hx, hEq (k + 2) y hy, h_high k x, h_high k y, edist_self]
        simp

/-- Any family of affine functions `x ↦ θ₀ + ⟪w, x⟫` on a bounded `𝒳 ⊆ EuclideanSpace ℝ (Fin d)`
with `UniqueDiffOn ℝ (closure 𝒳)` satisfies `(A4)` for every `s > 0` (`L853`). -/
theorem linearARPredictor_satisfies_A4 {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳 : Bornology.IsBounded 𝒳) (hU : UniqueDiffOn ℝ (closure 𝒳))
    {H : Set (↥𝒳 →ᵇ ℝ)} {s : ℝ} (hs : 0 < s)
    (hAff : ∀ h ∈ H, ∃ (θ₀ : ℝ) (w : EuclideanSpace ℝ (Fin d)),
      ∀ x : ↥𝒳, h x = θ₀ + @inner ℝ _ _ w x.1) :
    AssumptionA4 d 𝒳 H s := by
  rw [assumptionA4_iff]
  refine ⟨h𝒳, hs, fun h hh ↦ ?_⟩
  obtain ⟨θ₀, w, hw⟩ := hAff h hh
  refine ⟨fun x ↦ θ₀ + @inner ℝ _ _ w x, ?_, fun x ↦ (hw x).symm⟩
  exact isHolderCsOn_affineMap hs h𝒳 hU θ₀ (innerSL ℝ w)

/-- Explicit `ContinuousLinearEquiv` identifying `Fin p → ℝ × EuclideanSpace ℝ (Fin dx)` with
`EuclideanSpace ℝ (Fin (p * (dx + 1)))`, showing every `linearARPredictor` on a bounded
`UniqueDiffOn` domain lies in `C^s(closure 𝒳)` for all `s > 0` (`L853`). -/
theorem linearARPredictor_isHolderCsOn {p dx : ℕ}
    {𝒳p : Set (Fin p → ℝ × EuclideanSpace ℝ (Fin dx))}
    (h𝒳p : Bornology.IsBounded 𝒳p) (s : ℝ) (hs : 0 < s)
    (θ₀ : ℝ) (θY : Fin p → ℝ) (θχ : Fin p → EuclideanSpace ℝ (Fin dx)) :
    ∃ (e : (Fin p → ℝ × EuclideanSpace ℝ (Fin dx)) ≃L[ℝ]
        EuclideanSpace ℝ (Fin (p * (dx + 1)))),
      Bornology.IsBounded (e '' 𝒳p) ∧
      (UniqueDiffOn ℝ (closure (e '' 𝒳p)) →
        IsHolderCsOn (p * (dx + 1)) s (closure (e '' 𝒳p))
          (fun z ↦ linearARPredictor θ₀ θY θχ (e.symm z))) := by
  let le : (Fin p → ℝ × EuclideanSpace ℝ (Fin dx)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (p * (dx + 1))) :=
    { toFun := fun x ↦ WithLp.toLp 2
        (fun idx ↦ let jk := finProdFinEquiv.symm idx
          Fin.cases (x jk.1).1 (fun r ↦ (x jk.1).2 r) jk.2)
      invFun := fun z j ↦
        (z (finProdFinEquiv (j, 0)),
          WithLp.toLp 2 (fun r ↦ z (finProdFinEquiv (j, r.succ))))
      left_inv := fun x ↦ by
        ext j
        · simp only [Equiv.symm_apply_apply, Fin.cases_zero]
        · simp only [Equiv.symm_apply_apply, Fin.cases_succ]
      right_inv := fun z ↦ by
        ext idx
        rcases hjk : finProdFinEquiv.symm idx with ⟨j, k⟩
        have hidx : idx = finProdFinEquiv (j, k) := finProdFinEquiv.symm_apply_eq.mp hjk
        subst hidx
        rw [PiLp.toLp_apply, Equiv.symm_apply_apply]
        cases k using Fin.cases with
        | zero => simp
        | succ r => simp
      map_add' := fun x y ↦ by
        ext idx
        simp only [PiLp.add_apply, Pi.add_apply, Prod.fst_add, Prod.snd_add]
        cases (finProdFinEquiv.symm idx).2 using Fin.cases with
        | zero => simp
        | succ r => simp
      map_smul' := fun c x ↦ by
        ext idx
        simp only [PiLp.smul_apply, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        cases (finProdFinEquiv.symm idx).2 using Fin.cases with
        | zero => simp
        | succ r => simp }
  let e : (Fin p → ℝ × EuclideanSpace ℝ (Fin dx)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (p * (dx + 1))) := le.toContinuousLinearEquiv
  have he_bd : Bornology.IsBounded (e '' 𝒳p) :=
    e.toContinuousLinearMap.lipschitzWith.isBounded_image h𝒳p
  refine ⟨e, he_bd, fun hU ↦ ?_⟩
  let L_lin : EuclideanSpace ℝ (Fin (p * (dx + 1))) →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ linearARPredictor 0 θY θχ (e.symm z)
      map_add' := fun z₁ z₂ ↦ by
        simp only [linearARPredictor_apply, zero_add]
        rw [map_add]
        have hsum : ∀ j : Fin p,
            θY j * ((e.symm z₁ + e.symm z₂) j).1 +
              @inner ℝ _ _ (θχ j) ((e.symm z₁ + e.symm z₂) j).2 =
            (θY j * (e.symm z₁ j).1 + @inner ℝ _ _ (θχ j) (e.symm z₁ j).2) +
            (θY j * (e.symm z₂ j).1 + @inner ℝ _ _ (θχ j) (e.symm z₂ j).2) := fun j ↦ by
          rw [Pi.add_apply, Prod.fst_add, Prod.snd_add, inner_add_right]
          ring
        simp_rw [hsum, Finset.sum_add_distrib]
      map_smul' := fun c z ↦ by
        simp only [linearARPredictor_apply, zero_add, RingHom.id_apply, smul_eq_mul]
        rw [map_smul]
        have hsum : ∀ j : Fin p,
            θY j * ((c • e.symm z) j).1 +
              @inner ℝ _ _ (θχ j) ((c • e.symm z) j).2 =
            c * (θY j * (e.symm z j).1 + @inner ℝ _ _ (θχ j) (e.symm z j).2) := fun j ↦ by
          simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_smul_right]
          ring
        simp_rw [hsum, Finset.mul_sum] }
  let L : EuclideanSpace ℝ (Fin (p * (dx + 1))) →L[ℝ] ℝ :=
    { toLinearMap := L_lin
      cont := LinearMap.continuous_of_finiteDimensional L_lin }
  have hfun : (fun z ↦ linearARPredictor θ₀ θY θχ (e.symm z)) = fun z ↦ θ₀ + L z := by
    ext z; simp [L, L_lin, linearARPredictor_apply]
  rw [hfun]
  exact isHolderCsOn_affineMap hs he_bd hU θ₀ L

/-- With `d₀ = dx + 1`, `q = p`, constant feature `φ 0 _ = (1, 0)`, lag features
`φ j.succ x = ((x j).1, (x j).2)`, and parameters `θ 0 = (θ₀, 0)`,
`θ j.succ = (θY j, θχ j)`, `linearPredictor` specializes to `linearARPredictor` (`L788--792`). -/
theorem linearARPredictor_eq_linearPredictor {p dx : ℕ}
    (θ₀ : ℝ) (θY : Fin p → ℝ) (θχ : Fin p → EuclideanSpace ℝ (Fin dx)) :
    ∃ (φ : Fin (p + 1) → (Fin p → ℝ × EuclideanSpace ℝ (Fin dx)) →
          EuclideanSpace ℝ (Fin (dx + 1)))
        (θ : Fin (p + 1) → EuclideanSpace ℝ (Fin (dx + 1))),
      ∀ x, linearPredictor φ θ x = linearARPredictor θ₀ θY θχ x := by
  let embed : ℝ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin (dx + 1)) :=
    fun y v ↦ WithLp.toLp 2 (Fin.cases y (fun r ↦ v r))
  have h_inner : ∀ a b u w,
      @inner ℝ _ _ (embed a u) (embed b w) = a * b + @inner ℝ _ _ u w := fun a b u w ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ]
    simp only [embed, Fin.cases_zero, Fin.cases_succ, RCLike.inner_apply, conj_trivial, mul_comm]
  let φ : Fin (p + 1) → (Fin p → ℝ × EuclideanSpace ℝ (Fin dx)) →
      EuclideanSpace ℝ (Fin (dx + 1)) :=
    Fin.cases (fun _ ↦ embed 1 0) (fun j x ↦ embed (x j).1 (x j).2)
  let θ : Fin (p + 1) → EuclideanSpace ℝ (Fin (dx + 1)) :=
    Fin.cases (embed θ₀ 0) (fun j ↦ embed (θY j) (θχ j))
  refine ⟨φ, θ, fun x ↦ ?_⟩
  rw [linearPredictor_apply, linearARPredictor_apply, Fin.sum_univ_succ]
  simp only [φ, θ, Fin.cases_zero, Fin.cases_succ, h_inner, inner_zero_right, mul_one, add_zero]

/-- Bounded continuous function realizing `linearARPredictor θ₀ θY θχ` on a bounded domain `𝒳`. -/
def linearARPredictorBCF {p dx : ℕ}
    (𝒳 : Set (Fin p → ℝ × EuclideanSpace ℝ (Fin dx))) (h𝒳 : Bornology.IsBounded 𝒳)
    (θ₀ : ℝ) (θY : Fin p → ℝ) (θχ : Fin p → EuclideanSpace ℝ (Fin dx)) : ↥𝒳 →ᵇ ℝ :=
  let R₀ : ℝ :=
    Classical.choose (h𝒳.subset_closedBall (0 : Fin p → ℝ × EuclideanSpace ℝ (Fin dx)))
  let R : ℝ := max R₀ 0
  have hR₀ : 𝒳 ⊆ closedBall 0 R₀ := Classical.choose_spec (h𝒳.subset_closedBall _)
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ linearARPredictor θ₀ θY θχ x.1)
    (by
      simp_rw [linearARPredictor_apply]
      refine continuous_const.add (continuous_finsetSum _ fun j _ ↦ ?_)
      have hj : Continuous (fun x : ↥𝒳 ↦ x.1 j) :=
        (continuous_apply j).comp continuous_subtype_val
      exact (continuous_const.mul (continuous_fst.comp hj)).add
        (continuous_const.inner (continuous_snd.comp hj)))
    (|θ₀| + ∑ j : Fin p, (|θY j| + ‖θχ j‖) * R)
    fun x ↦ by
      have hx_norm : ‖x.1‖ ≤ R := by
        have hx0 := hR₀ x.2
        rw [mem_closedBall, dist_zero_right] at hx0
        exact hx0.trans (le_max_left _ _)
      rw [Real.norm_eq_abs, linearARPredictor_apply]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hj_norm : ‖x.1 j‖ ≤ R := (norm_le_pi_norm x.1 j).trans hx_norm
      have hj1 : |(x.1 j).1| ≤ R :=
        le_trans (le_max_left _ _) (by simpa [Prod.norm_def, Real.norm_eq_abs] using hj_norm)
      have hj2 : ‖(x.1 j).2‖ ≤ R :=
        le_trans (le_max_right _ _) (by simpa [Prod.norm_def] using hj_norm)
      calc |θY j * (x.1 j).1 + @inner ℝ _ _ (θχ j) (x.1 j).2|
          ≤ |θY j * (x.1 j).1| + |@inner ℝ _ _ (θχ j) (x.1 j).2| := abs_add_le _ _
        _ ≤ |θY j| * |(x.1 j).1| + ‖θχ j‖ * ‖(x.1 j).2‖ := by
            rw [abs_mul]; exact add_le_add le_rfl (abs_real_inner_le_norm _ _)
        _ ≤ |θY j| * R + ‖θχ j‖ * R :=
            add_le_add (mul_le_mul_of_nonneg_left hj1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hj2 (norm_nonneg _))
        _ = (|θY j| + ‖θχ j‖) * R := by ring

@[simp]
lemma linearARPredictorBCF_apply {p dx : ℕ}
    {𝒳 : Set (Fin p → ℝ × EuclideanSpace ℝ (Fin dx))} (h𝒳 : Bornology.IsBounded 𝒳)
    (θ₀ : ℝ) (θY : Fin p → ℝ) (θχ : Fin p → EuclideanSpace ℝ (Fin dx)) (x : ↥𝒳) :
    linearARPredictorBCF 𝒳 h𝒳 θ₀ θY θχ x = linearARPredictor θ₀ θY θχ x.1 := by
  simp only [linearARPredictorBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup]

/-- Pre-compactness (compactness, relative compactness, total boundedness, and finite covering
numbers) of a compactly parametrized family of linear autoregressive predictors (`L853`) on a
bounded domain `𝒳` in `↥𝒳 →ᵇ ℝ`. -/
theorem linearARPredictor_isCompact_of_isCompact {P : Type*} [TopologicalSpace P] {p dx : ℕ}
    {𝒳 : Set (Fin p → ℝ × EuclideanSpace ℝ (Fin dx))} (h𝒳 : Bornology.IsBounded 𝒳)
    {Θ : Set P} (hΘ : IsCompact Θ)
    {θ₀ : P → ℝ} {θY : P → Fin p → ℝ} {θχ : P → Fin p → EuclideanSpace ℝ (Fin dx)}
    (hθ₀ : ContinuousOn θ₀ Θ) (hθY : ContinuousOn θY Θ) (hθχ : ContinuousOn θχ Θ) :
    let H : Set (↥𝒳 →ᵇ ℝ) := (fun θ ↦ linearARPredictorBCF 𝒳 h𝒳 (θ₀ θ) (θY θ) (θχ θ)) '' Θ
    IsCompact H ∧ IsCompact (closure H) ∧ TotallyBounded H ∧
      ∀ δ : ℝ≥0, 0 < δ → Metric.coveringNumber δ H ≠ ⊤ := by
  intro H
  let Φ : P → ↥𝒳 →ᵇ ℝ := fun θ ↦ linearARPredictorBCF 𝒳 h𝒳 (θ₀ θ) (θY θ) (θχ θ)
  obtain ⟨R₀, hR₀⟩ := h𝒳.subset_closedBall (0 : Fin p → ℝ × EuclideanSpace ℝ (Fin dx))
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  have hdist_le : ∀ θ θ' : P,
      dist (Φ θ') (Φ θ) ≤
        |θ₀ θ' - θ₀ θ| + R * ∑ j : Fin p, (|θY θ' j - θY θ j| + ‖θχ θ' j - θχ θ j‖) := by
    intro θ θ'
    have hM_nn :
        0 ≤ |θ₀ θ' - θ₀ θ| + R * ∑ j : Fin p, (|θY θ' j - θY θ j| + ‖θχ θ' j - θχ θ j‖) :=
      add_nonneg (abs_nonneg _) (mul_nonneg hR_nn
        (Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (norm_nonneg _)))
    rw [BoundedContinuousFunction.dist_le hM_nn]
    intro x
    have hx_norm : ‖x.1‖ ≤ R := by
      have hx0 := hR₀ x.2
      rw [mem_closedBall, dist_zero_right] at hx0
      exact hx0.trans (le_max_left _ _)
    rw [Real.dist_eq, linearARPredictorBCF_apply, linearARPredictorBCF_apply,
      linearARPredictor_apply, linearARPredictor_apply]
    have hsub :
        (θ₀ θ' + ∑ j : Fin p, (θY θ' j * (x.1 j).1 + @inner ℝ _ _ (θχ θ' j) (x.1 j).2)) -
        (θ₀ θ + ∑ j : Fin p, (θY θ j * (x.1 j).1 + @inner ℝ _ _ (θχ θ j) (x.1 j).2)) =
        (θ₀ θ' - θ₀ θ) + ∑ j : Fin p,
          ((θY θ' j - θY θ j) * (x.1 j).1 + @inner ℝ _ _ (θχ θ' j - θχ θ j) (x.1 j).2) := by
      rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin p,
          (θY θ' j * (x.1 j).1 + @inner ℝ _ _ (θχ θ' j) (x.1 j).2) -
          (θY θ j * (x.1 j).1 + @inner ℝ _ _ (θχ θ j) (x.1 j).2) =
          (θY θ' j - θY θ j) * (x.1 j).1 + @inner ℝ _ _ (θχ θ' j - θχ θ j) (x.1 j).2 := by
        intro j; rw [inner_sub_left]; ring
      simp_rw [hterm]
    rw [hsub]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    calc |∑ j : Fin p,
            ((θY θ' j - θY θ j) * (x.1 j).1 + @inner ℝ _ _ (θχ θ' j - θχ θ j) (x.1 j).2)|
        ≤ ∑ j : Fin p,
            |(θY θ' j - θY θ j) * (x.1 j).1 + @inner ℝ _ _ (θχ θ' j - θχ θ j) (x.1 j).2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin p, (|θY θ' j - θY θ j| + ‖θχ θ' j - θχ θ j‖) * R := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hj_norm : ‖x.1 j‖ ≤ R := (norm_le_pi_norm x.1 j).trans hx_norm
          have hj1 : |(x.1 j).1| ≤ R :=
            le_trans (le_max_left _ _) (by simpa [Prod.norm_def, Real.norm_eq_abs] using hj_norm)
          have hj2 : ‖(x.1 j).2‖ ≤ R :=
            le_trans (le_max_right _ _) (by simpa [Prod.norm_def] using hj_norm)
          calc |(θY θ' j - θY θ j) * (x.1 j).1 + @inner ℝ _ _ (θχ θ' j - θχ θ j) (x.1 j).2|
              ≤ |(θY θ' j - θY θ j) * (x.1 j).1| +
                  |@inner ℝ _ _ (θχ θ' j - θχ θ j) (x.1 j).2| := abs_add_le _ _
            _ ≤ |θY θ' j - θY θ j| * |(x.1 j).1| +
                  ‖θχ θ' j - θχ θ j‖ * ‖(x.1 j).2‖ := by
                rw [abs_mul]; exact add_le_add le_rfl (abs_real_inner_le_norm _ _)
            _ ≤ |θY θ' j - θY θ j| * R + ‖θχ θ' j - θχ θ j‖ * R :=
                add_le_add (mul_le_mul_of_nonneg_left hj1 (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left hj2 (norm_nonneg _))
            _ = (|θY θ' j - θY θ j| + ‖θχ θ' j - θχ θ j‖) * R := by ring
      _ = R * ∑ j : Fin p, (|θY θ' j - θY θ j| + ‖θχ θ' j - θχ θ j‖) := by
          rw [← Finset.sum_mul, mul_comm]
  have hΦ_cont : ContinuousOn Φ Θ := by
    intro θ hθ
    let M : P → ℝ := fun θ' ↦
      |θ₀ θ' - θ₀ θ| + R * ∑ j : Fin p, (|θY θ' j - θY θ j| + ‖θχ θ' j - θχ θ j‖)
    have hM_cont : ContinuousWithinAt M Θ θ := by
      refine ((hθ₀ θ hθ).sub continuousWithinAt_const).abs.add
        (continuousWithinAt_const.mul (tendsto_finsetSum Finset.univ fun j _ ↦ ?_))
      have hYj : ContinuousWithinAt (fun θ' ↦ θY θ' j) Θ θ :=
        (continuous_apply j).continuousAt.comp_continuousWithinAt (hθY θ hθ)
      have hχj : ContinuousWithinAt (fun θ' ↦ θχ θ' j) Θ θ :=
        (continuous_apply j).continuousAt.comp_continuousWithinAt (hθχ θ hθ)
      exact (hYj.sub continuousWithinAt_const).abs.add (hχj.sub continuousWithinAt_const).norm
    have hM0 : M θ = 0 := by simp [M]
    have hM_tend : Tendsto M (𝓝[Θ] θ) (𝓝 0) := hM0 ▸ hM_cont.tendsto
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hM_tend ε hε] with θ' hθ'
    have hnn : 0 ≤ M θ' := add_nonneg (abs_nonneg _) (mul_nonneg hR_nn
      (Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (norm_nonneg _)))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hθ'
    exact (hdist_le θ θ').trans_lt hθ'
  have hCompact : IsCompact H := hΘ.image_of_continuousOn hΦ_cont
  have hCompactClosure : IsCompact (closure H) := by
    rw [hCompact.isClosed.closure_eq]; exact hCompact
  have hTB : TotallyBounded H := hCompact.totallyBounded
  refine ⟨hCompact, hCompactClosure, hTB, fun δ hδ ↦ ?_⟩
  obtain ⟨N, hN_sub, hN_fin, hN_cov⟩ := Metric.exists_finite_isCover_of_totallyBounded hδ.ne' hTB
  exact ((hN_cov.coveringNumber_le_encard hN_sub).trans_lt hN_fin.encard_lt_top).ne

/-- Specialization of `linearARPredictor_isCompact_of_isCompact` to a compact subset `Θ` of the
parameter space `ℝ × (Fin p → ℝ) × (Fin p → EuclideanSpace ℝ (Fin dx))` (`L853`). -/
theorem linearARPredictor_param_isCompact {p dx : ℕ}
    {𝒳 : Set (Fin p → ℝ × EuclideanSpace ℝ (Fin dx))} (h𝒳 : Bornology.IsBounded 𝒳)
    {Θ : Set (ℝ × (Fin p → ℝ) × (Fin p → EuclideanSpace ℝ (Fin dx)))} (hΘ : IsCompact Θ) :
    let H : Set (↥𝒳 →ᵇ ℝ) := (fun θ ↦ linearARPredictorBCF 𝒳 h𝒳 θ.1 θ.2.1 θ.2.2) '' Θ
    IsCompact H ∧ IsCompact (closure H) ∧ TotallyBounded H ∧
      ∀ δ : ℝ≥0, 0 < δ → Metric.coveringNumber δ H ≠ ⊤ :=
  linearARPredictor_isCompact_of_isCompact h𝒳 hΘ continuous_fst.continuousOn
    (continuous_fst.comp continuous_snd).continuousOn
    (continuous_snd.comp continuous_snd).continuousOn

end LinearARAndA4

section LipPredictA1

private lemma l1ProdNorm_prod_le_two_mul_norm {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] (a b : E₁ × E₂) :
    l1ProdNorm (a - b) ≤ 2 * ‖a - b‖ := by
  rw [l1ProdNorm_def, Prod.fst_sub, Prod.snd_sub, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  have h1 : ‖a.1 - b.1‖ ≤ max ‖a.1 - b.1‖ ‖a.2 - b.2‖ := le_max_left _ _
  have h2 : ‖a.2 - b.2‖ ≤ max ‖a.1 - b.1‖ ‖a.2 - b.2‖ := le_max_right _ _
  linarith

private lemma lipschitzWith_of_lip_predict {P : Type*} {p dx : ℕ}
    {𝒳 : Set (Fin p → ℝ × EuclideanSpace ℝ (Fin dx))} {Θ : Set P}
    {h : P → ↥𝒳 →ᵇ ℝ} {α : P → Fin p → ℝ} {KH : ℝ} (hKH : 0 < KH)
    (_hα_nn : ∀ θ ∈ Θ, ∀ k, 0 ≤ α θ k)
    (hα_le : ∀ θ ∈ Θ, ∀ k, α θ k ≤ KH)
    (hLip : ∀ θ ∈ Θ, ∀ x y : ↥𝒳,
      |h θ x - h θ y| ≤ ∑ k : Fin p, α θ k * l1ProdNorm (x.1 k - y.1 k))
    {θ : P} (hθ : θ ∈ Θ) :
    LipschitzWith (max 1 (2 * (p : ℝ) * KH)).toNNReal (h θ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  calc |h θ x - h θ y| ≤ ∑ k : Fin p, α θ k * l1ProdNorm (x.1 k - y.1 k) := hLip θ hθ x y
    _ ≤ ∑ _k : Fin p, (KH * (2 * dist x y)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hdist : ‖x.1 k - y.1 k‖ ≤ dist x y := by
          rw [← dist_eq_norm]
          exact dist_le_pi_dist x.1 y.1 k
        have hl1 : l1ProdNorm (x.1 k - y.1 k) ≤ 2 * dist x y :=
          (l1ProdNorm_prod_le_two_mul_norm (x.1 k) (y.1 k)).trans (by linarith)
        exact mul_le_mul (hα_le θ hθ k) hl1
          (by rw [l1ProdNorm_def]; exact add_nonneg (norm_nonneg _) (norm_nonneg _)) hKH.le
    _ = 2 * (p : ℝ) * KH * dist x y := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    _ ≤ max 1 (2 * (p : ℝ) * KH) * dist x y :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

/-- `linearARPredictor` satisfies `(Lip_predict)` (`L803`) on `Θ` with coordinate Lipschitz
coefficients `α θ k = max |θY θ k| ‖θχ θ k‖` bounded by `KH`. -/
theorem linearARPredictor_lip_predict {P : Type*} {p dx : ℕ}
    {𝒳 : Set (Fin p → ℝ × EuclideanSpace ℝ (Fin dx))} {Θ : Set P}
    (θ₀ : P → ℝ) (θY : P → Fin p → ℝ) (θχ : P → Fin p → EuclideanSpace ℝ (Fin dx))
    (KH : ℝ) (hBd : ∀ θ ∈ Θ, ∀ k : Fin p, |θY θ k| ≤ KH ∧ ‖θχ θ k‖ ≤ KH)
    (θ : P) (hθ : θ ∈ Θ) (x y : ↥𝒳) :
    |linearARPredictor (θ₀ θ) (θY θ) (θχ θ) x.1 -
        linearARPredictor (θ₀ θ) (θY θ) (θχ θ) y.1| ≤
      ∑ k : Fin p, max |θY θ k| ‖θχ θ k‖ * l1ProdNorm (x.1 k - y.1 k) ∧
      ∀ k : Fin p, max |θY θ k| ‖θχ θ k‖ ≤ KH := by
  refine ⟨?_, fun k ↦ max_le (hBd θ hθ k).1 (hBd θ hθ k).2⟩
  simp only [linearARPredictor_apply]
  have hsub : (θ₀ θ + ∑ j : Fin p, (θY θ j * (x.1 j).1 + @inner ℝ _ _ (θχ θ j) (x.1 j).2)) -
      (θ₀ θ + ∑ j : Fin p, (θY θ j * (y.1 j).1 + @inner ℝ _ _ (θχ θ j) (y.1 j).2)) =
      ∑ j : Fin p, (θY θ j * ((x.1 j).1 - (y.1 j).1) +
        @inner ℝ _ _ (θχ θ j) ((x.1 j).2 - (y.1 j).2)) := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sub_right]; ring
  rw [hsub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hcs : |@inner ℝ _ _ (θχ θ j) ((x.1 j).2 - (y.1 j).2)| ≤
      ‖θχ θ j‖ * ‖(x.1 j).2 - (y.1 j).2‖ := abs_real_inner_le_norm _ _
  have hterm : |θY θ j * ((x.1 j).1 - (y.1 j).1) +
      @inner ℝ _ _ (θχ θ j) ((x.1 j).2 - (y.1 j).2)| ≤
      |θY θ j| * |(x.1 j).1 - (y.1 j).1| + ‖θχ θ j‖ * ‖(x.1 j).2 - (y.1 j).2‖ :=
    (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) hcs)
  have hle1 : |θY θ j| ≤ max |θY θ j| ‖θχ θ j‖ := le_max_left _ _
  have hle2 : ‖θχ θ j‖ ≤ max |θY θ j| ‖θχ θ j‖ := le_max_right _ _
  have hm : |θY θ j| * |(x.1 j).1 - (y.1 j).1| + ‖θχ θ j‖ * ‖(x.1 j).2 - (y.1 j).2‖ ≤
      max |θY θ j| ‖θχ θ j‖ * (|(x.1 j).1 - (y.1 j).1| + ‖(x.1 j).2 - (y.1 j).2‖) := by
    nlinarith [abs_nonneg ((x.1 j).1 - (y.1 j).1), norm_nonneg ((x.1 j).2 - (y.1 j).2)]
  refine hterm.trans (hm.trans_eq ?_)
  rw [l1ProdNorm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]

/-- Hypothesis class `H = { h_θ | θ ∈ Θ }` satisfying `(Lip_predict)` (`L803`) on a bounded
domain `𝒳`, with compact `Θ` and continuous evaluations `θ ↦ h_θ(x)`, satisfies `(A1)`
(`L796--806`). -/
theorem lip_predict_satisfies_A1_of_isBounded {P : Type*} [TopologicalSpace P] {p dx : ℕ}
    {𝒳 : Set (Fin p → ℝ × EuclideanSpace ℝ (Fin dx))} {𝒴 : Set ℝ} {Θ : Set P}
    {h : P → ↥𝒳 →ᵇ ℝ} {α : P → Fin p → ℝ} {KH : ℝ}
    (hΘ : IsCompact Θ) (h𝒳 : Bornology.IsBounded 𝒳) (hKH : 0 < KH)
    (hRange : ∀ θ ∈ Θ, ∀ x : ↥𝒳, h θ x ∈ 𝒴)
    (hCont : ∀ x : ↥𝒳, ContinuousOn (fun θ ↦ h θ x) Θ)
    (hα_nn : ∀ θ ∈ Θ, ∀ k, 0 ≤ α θ k)
    (hα_le : ∀ θ ∈ Θ, ∀ k, α θ k ≤ KH)
    (hLip : ∀ θ ∈ Θ, ∀ x y : ↥𝒳,
      |h θ x - h θ y| ≤ ∑ k : Fin p, α θ k * l1ProdNorm (x.1 k - y.1 k)) :
    AssumptionA1 𝒳 𝒴 ((fun θ ↦ h θ) '' Θ) (max 1 (2 * (p : ℝ) * KH)) := by
  let KH' : ℝ := max 1 (2 * (p : ℝ) * KH)
  have hKH'_pos : 0 < KH' := by positivity
  rw [assumptionA1_iff]
  refine ⟨hKH'_pos, ?_, ?_, ?_⟩
  · rintro _ ⟨θ, hθ, rfl⟩ x; exact hRange θ hθ x
  · rintro _ ⟨θ, hθ, rfl⟩
    exact lipschitzWith_of_lip_predict hKH hα_nn hα_le hLip hθ
  · by_cases hΘ_ne : Θ.Nonempty
    · by_cases h𝒳_ne : 𝒳.Nonempty
      · obtain ⟨x₀, hx₀⟩ := h𝒳_ne
        let x₀' : ↥𝒳 := ⟨x₀, hx₀⟩
        have hcont_abs : ContinuousOn (fun θ ↦ |h θ x₀'|) Θ :=
          continuous_abs.comp_continuousOn (hCont x₀')
        obtain ⟨θ₀, _, hθ₀_max⟩ := hΘ.exists_isMaxOn hΘ_ne hcont_abs
        obtain ⟨R, hR⟩ := h𝒳.subset_closedBall x₀
        refine ⟨|h θ₀ x₀'| + KH' * max R 0, ?_⟩
        rintro _ ⟨θ, hθ, rfl⟩
        rw [BoundedContinuousFunction.norm_le (add_nonneg (abs_nonneg _)
          (mul_nonneg hKH'_pos.le (le_max_right _ _)))]
        intro x
        rw [Real.norm_eq_abs]
        have hlip_θ := lipschitzWith_of_lip_predict hKH hα_nn hα_le hLip hθ
        have hdiff : |h θ x - h θ x₀'| ≤ KH' * dist x x₀' := by
          simpa [Real.dist_eq, KH', Real.coe_toNNReal _ hKH'_pos.le] using
            hlip_θ.dist_le_mul x x₀'
        have hxR : dist x x₀' ≤ max R 0 := by
          have := hR x.2
          rw [mem_closedBall] at this
          exact this.trans (le_max_left _ _)
        have h0 : |h θ x₀'| ≤ |h θ₀ x₀'| := hθ₀_max hθ
        calc |h θ x| ≤ |h θ x₀'| + |h θ x - h θ x₀'| := by
              simpa [add_sub_cancel] using abs_add_le (h θ x₀') (h θ x - h θ x₀')
          _ ≤ |h θ₀ x₀'| + KH' * dist x x₀' := add_le_add h0 hdiff
          _ ≤ |h θ₀ x₀'| + KH' * max R 0 :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hxR hKH'_pos.le)
      · refine ⟨0, ?_⟩
        rintro _ ⟨θ, _, rfl⟩
        rw [BoundedContinuousFunction.norm_le le_rfl]
        intro x
        exact False.elim (h𝒳_ne ⟨x.1, x.2⟩)
    · refine ⟨0, ?_⟩
      rintro _ ⟨θ, hθ, rfl⟩
      exact False.elim (hΘ_ne ⟨θ, hθ⟩)

/-- Hypothesis class `H = { h_θ | θ ∈ Θ }` satisfying `(Lip_predict)` (`L803`) with
`sup_{θ ∈ Θ} ‖h_θ‖_∞ < ∞` satisfies `(A1)` (`L806`). -/
theorem lip_predict_satisfies_A1_of_bounded_sup {P : Type*} {p dx : ℕ}
    {𝒳 : Set (Fin p → ℝ × EuclideanSpace ℝ (Fin dx))} {𝒴 : Set ℝ} {Θ : Set P}
    {h : P → ↥𝒳 →ᵇ ℝ} {α : P → Fin p → ℝ} {KH : ℝ}
    (hKH : 0 < KH) (hBdd : ∃ B : ℝ, ∀ θ ∈ Θ, ‖h θ‖ ≤ B)
    (hRange : ∀ θ ∈ Θ, ∀ x : ↥𝒳, h θ x ∈ 𝒴)
    (hα_nn : ∀ θ ∈ Θ, ∀ k, 0 ≤ α θ k)
    (hα_le : ∀ θ ∈ Θ, ∀ k, α θ k ≤ KH)
    (hLip : ∀ θ ∈ Θ, ∀ x y : ↥𝒳,
      |h θ x - h θ y| ≤ ∑ k : Fin p, α θ k * l1ProdNorm (x.1 k - y.1 k)) :
    AssumptionA1 𝒳 𝒴 ((fun θ ↦ h θ) '' Θ) (max 1 (2 * (p : ℝ) * KH)) := by
  obtain ⟨B, hB⟩ := hBdd
  rw [assumptionA1_iff]
  refine ⟨by positivity, ?_, ?_, ⟨B, ?_⟩⟩
  · rintro _ ⟨θ, hθ, rfl⟩ x; exact hRange θ hθ x
  · rintro _ ⟨θ, hθ, rfl⟩; exact lipschitzWith_of_lip_predict hKH hα_nn hα_le hLip hθ
  · rintro _ ⟨θ, hθ, rfl⟩; exact hB θ hθ

end LipPredictA1

section JointNonVacuityWitness

/-- Nontrivial joint standing-hypothesis witness exhibiting `(A1)`--`(A4)`, `IsTargetHypothesis`,
`∀ n, IsEmpiricalTarget`, `lossSupLip = 1`, `lossSupBound = 1`, and finite covering numbers on
compact nontrivial `unitIntervalEuc ⊆ EuclideanSpace ℝ (Fin 1)`, `𝒴 = [0, 1]`, non-singleton
`H = {clipRampEucBCF 1, constEucBCF (1 / 2)}`, and the two-sided ergodic Bernoulli process
`dyadicWindowProcessEuc 1 (1 / 2) 1` on `ℤ → Bool`. -/
theorem exists_joint_standing_assumptions_witness :
    ∃ (P : Measure (ℤ → Bool))
      (𝒳 : Set (EuclideanSpace ℝ (Fin 1))) (𝒴 : Set ℝ)
      (H : Set (↥𝒳 →ᵇ ℝ)) (ℓ : ℝ → ℝ → ℝ)
      (Z : ℤ → (ℤ → Bool) → EuclideanSpace ℝ (Fin 1) × ℝ)
      (ε : ℕ → ℝ) (hX : ∀ t ω, (Z t ω).1 ∈ 𝒳)
      (hH : ↥𝒳 →ᵇ ℝ) (hHat : ℕ → (ℤ → Bool) → ↥𝒳 →ᵇ ℝ),
      IsProbabilityMeasure P ∧
      IsCompact 𝒳 ∧ 𝒳.Nontrivial ∧ H.Nontrivial ∧
      (∀ t ω, (Z t ω).2 ∈ 𝒴) ∧
      AssumptionA1 𝒳 𝒴 H 1 ∧
      AssumptionA2 𝒳 𝒴 H ℓ 1 1 ∧
      AssumptionA3 Z P PsiChoice.kappa ε 1 2 1 ∧
      AssumptionA4 1 𝒳 H (1 / 2) ∧
      IsTargetHypothesis Z P ℓ H hX hH ∧
      (∀ n, IsEmpiricalTarget Z ℓ n H hX (hHat n)) ∧
      lossSupLip 𝒳 𝒴 H ℓ = 1 ∧
      lossSupBound 𝒳 𝒴 H ℓ = 1 ∧
      (∀ δ : ℝ≥0, 0 < δ → Metric.coveringNumber δ H ≠ ⊤) := by
  let p : ℝ≥0 := 1 / 2
  have hp : p ≤ 1 := by norm_num [p]
  let P : Measure (ℤ → Bool) := twoSidedBernoulliMeasure p hp
  let 𝒳 : Set (EuclideanSpace ℝ (Fin 1)) := unitIntervalEuc
  let 𝒴 : Set ℝ := Set.Icc 0 1
  let h₁ : ↥𝒳 →ᵇ ℝ := clipRampEucBCF 1
  let h₂ : ↥𝒳 →ᵇ ℝ := constEucBCF (1 / 2)
  let H : Set (↥𝒳 →ᵇ ℝ) := {h₁, h₂}
  let ℓ : ℝ → ℝ → ℝ := fun y₁ y₂ ↦ |y₁ - y₂|
  let Z : ℤ → (ℤ → Bool) → EuclideanSpace ℝ (Fin 1) × ℝ := dyadicWindowProcessEuc 1 (1 / 2) 1
  let ε : ℕ → ℝ := fun r ↦ if r < 1 then 2 * (1 / 2 : ℝ) ^ 2 * (2 : ℝ)⁻¹ ^ r else 0
  have hX : ∀ t ω, (Z t ω).1 ∈ 𝒳 := by
    intro t ω
    rw [mem_unitIntervalEuc_iff, dyadicWindowProcessEuc_apply_fst_zero]
    exact ⟨dyadicWindowSum_nonneg 1 (by norm_num) ω t,
      (dyadicWindowSum_le 1 (by norm_num) ω t).trans (by norm_num)⟩
  have hY : ∀ t ω, (Z t ω).2 ∈ 𝒴 := by
    intro t ω
    simp [Z, 𝒴]
  have hHY : ∀ h ∈ H, ∀ x : ↥𝒳, h x ∈ 𝒴 := by
    rintro h (rfl | hh) x
    · dsimp only [𝒳, h₁] at x ⊢
      rw [clipRampEucBCF_apply]
      exact clipRamp_mem_Icc 1 (x.1 0)
    · rw [Set.mem_singleton_iff] at hh; subst hh
      dsimp only [𝒳, h₂, 𝒴] at x ⊢
      rw [constEucBCF_apply]
      norm_num
  let x₀ : ↥𝒳 :=
    show ↥unitIntervalEuc from ⟨0, mem_unitIntervalEuc_iff.mpr ⟨le_rfl, zero_le_one⟩⟩
  let x₁ : ↥𝒳 :=
    show ↥unitIntervalEuc from ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)),
      mem_unitIntervalEuc_iff.mpr ⟨zero_le_one, le_rfl⟩⟩
  have hx₀_eq : h₁ x₀ = 0 := by
    dsimp only [𝒳, h₁] at x₀ ⊢
    rw [clipRampEucBCF_apply]
    simp [x₀]
  have hx₁_eq : h₁ x₁ = 1 := by
    dsimp only [𝒳, h₁] at x₁ ⊢
    rw [clipRampEucBCF_apply]
    simp [x₁]
  have hH_ne : H.Nontrivial := ⟨h₁, Or.inl rfl, h₂, Or.inr rfl, fun heq ↦ by
    have := congrArg (fun f : ↥𝒳 →ᵇ ℝ ↦ f x₀) heq
    rw [hx₀_eq] at this
    dsimp only [𝒳, h₂] at this
    rw [constEucBCF_apply] at this
    norm_num at this⟩
  have hA1 : AssumptionA1 𝒳 𝒴 H 1 := by
    simpa only [one_div_one] using assumptionA1_twoPointEuc one_pos
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
  have hA2 : AssumptionA2 𝒳 𝒴 H ℓ 1 1 := assumptionA2_abs_twoPoint H hHY
  have hA3 : AssumptionA3 Z P PsiChoice.kappa ε 1 2 1 := by
    have h := assumptionA3_dyadicWindowProcessEuc p hp 1 (by norm_num : (0 : ℝ) ≤ 1 / 2) 1
    simpa only [show (4 : ℝ) * (1 / 2 : ℝ) ^ 2 = 1 by norm_num] using h
  have hA4 : AssumptionA4 1 𝒳 H (1 / 2) := assumptionA4_twoPointEuc one_pos (1 / 2)
  let hH : ↥𝒳 →ᵇ ℝ := if populationRisk Z P ℓ h₁ hX ≤ populationRisk Z P ℓ h₂ hX
    then h₁ else h₂
  have hTarget : IsTargetHypothesis Z P ℓ H hX hH := by
    rw [isTargetHypothesis_iff]
    refine ⟨?_, ?_⟩
    · dsimp [hH]; split_ifs <;> simp [H]
    · rintro h (rfl | hh)
      · dsimp [hH]; split_ifs with hle
        · exact le_rfl
        · exact le_of_not_ge hle
      · rw [Set.mem_singleton_iff] at hh; subst hh
        dsimp [hH]; split_ifs with hle
        · exact hle
        · exact le_rfl
  let hHat : ℕ → (ℤ → Bool) → ↥𝒳 →ᵇ ℝ := fun n ω ↦
    if empiricalRisk Z ℓ n h₁ hX ω ≤ empiricalRisk Z ℓ n h₂ hX ω then h₁ else h₂
  have hEmp : ∀ n, IsEmpiricalTarget Z ℓ n H hX (hHat n) := by
    intro n
    rw [isEmpiricalTarget_iff]
    intro ω
    refine ⟨?_, ?_⟩
    · dsimp [hHat]; split_ifs <;> simp [H]
    · rintro h (rfl | hh)
      · dsimp [hHat]; split_ifs with hle
        · exact le_rfl
        · exact le_of_not_ge hle
      · rw [Set.mem_singleton_iff] at hh; subst hh
        dsimp [hHat]; split_ifs with hle
        · exact hle
        · exact le_rfl
  have h₂_eq : h₂ = BoundedContinuousFunction.const ↥𝒳 (1 / 2) := by
    ext x
    dsimp only [𝒳, h₂] at x ⊢
    rw [constEucBCF_apply, BoundedContinuousFunction.const_apply]
  have hLip : lossSupLip 𝒳 𝒴 H ℓ = 1 := by
    rw [show H = {h₁, BoundedContinuousFunction.const ↥𝒳 (1 / 2)} by simp only [H, h₂_eq]]
    exact lossSupLip_twoPoint_generic h₁ (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
      (fun x ↦ by
        dsimp only [𝒳, h₁] at x ⊢
        rw [clipRampEucBCF_apply]
        exact clipRamp_mem_Icc 1 (x.1 0))
      ⟨x₀, hx₀_eq⟩ ⟨x₁, hx₁_eq⟩
  have hBnd : lossSupBound 𝒳 𝒴 H ℓ = 1 :=
    lossSupBound_twoPoint h₁ h₂ hHY ⟨x₀, hx₀_eq⟩
  have hCov : ∀ δ : ℝ≥0, 0 < δ → Metric.coveringNumber δ H ≠ ⊤ := fun δ _ ↦ by
    have hle := coveringNumber_twoPoint_le_two δ h₁ h₂
    exact ne_top_of_le_ne_top (by norm_num) hle
  exact ⟨P, 𝒳, 𝒴, H, ℓ, Z, ε, hX, hH, hHat, inferInstance,
    isCompact_unitIntervalEuc, nontrivial_unitIntervalEuc, hH_ne, hY,
    hA1, hA2, hA3, hA4, hTarget, hEmp, hLip, hBnd, hCov⟩

end JointNonVacuityWitness

end Papers.arxiv_2210_00088
