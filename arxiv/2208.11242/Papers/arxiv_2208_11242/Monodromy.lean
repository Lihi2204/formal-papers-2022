module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Bor, Connor Jackman, Serge Tabachnikov,
   "Bicycling geodesics are Kirchhoff rods", arXiv:2208.11242, https://arxiv.org/abs/2208.11242,
   DOI: https://doi.org/10.1088/1361-6544/acd613. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11242.Defs
public import Papers.arxiv_2208_11242.SubRiemannian
public import Papers.arxiv_2208_11242.KirchhoffMagnetic
public import Papers.arxiv_2208_11242.MainTheorem
public import Papers.arxiv_2208_11242.Properties
public import Papers.arxiv_2208_11242.AppendixElliptic
public import Papers.arxiv_2208_11242.CylindricalCoords
public import PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem
public import PaperLib.Geometry.Euclidean.Chasles

/-!
# Monodromy and Screw Axis (§3.5 of `arXiv:2208.11242`)

This module formalizes Section 3.5 of Gil Bor, Connor Jackman, and Serge Tabachnikov,
*"Bicycling geodesics are Kirchhoff rods"* (`arXiv:2208.11242`, `main.tex:1055-1155`):

* `exists_rigidMotion_of_signedFrenet_eq` — generalized fundamental theorem of space curves for
  smooth signed Frenet–Serret frames (`main.tex:1072-1084`).
* `affineIsometryEquiv_eq_of_eqOn_nonLinear` — uniqueness of proper rigid motions agreeing on a
  non-linear curve (`main.tex:1070`).
* `normalBikeHam_p_unique_of_not_planar` — uniqueness of the constant momentum vector `p` on a
  non-planar normal bicycling geodesic (`main.tex:1235-1246`).
* `prop_mono` — **Proposition `prop:mono`** (`main.tex:1061-1085`): existence and uniqueness of the
  proper rigid-motion monodromy `M` shifting both front and back tracks by period `T = 2 K(k) / ω`.
* `prop_screw` — **Proposition `prop:screw`** (`main.tex:1096-1142`): for non-planar geodesic front
  tracks, `M` is a screw motion with strictly positive translation along the magnetic axis `p₀`,
  and when its rotational part is nontrivial its axis coincides with the magnetic axis `x₁ + ℝ p₀`.
-/

namespace Papers.arxiv_2208_11242

open Set Filter Topology MeasureTheory InnerProductGeometry EuclideanGeometry TauCeti.Real
open scoped RealInnerProductSpace

public section

/-! ### 1. Signed-Frenet rigidity and uniqueness on non-linear curves -/

private lemma eq_const_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ t : ℝ, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt) (fun s ↦ (hf s).deriv) t 0

/-- Every non-planar space curve in `ℝ³` is non-linear. -/
lemma isNonLinearCurve_of_not_planar {x : ℝ → EuclideanR3} (hnp : ¬ IsPlanarCurve x) :
    IsNonLinearCurve x := by
  rw [isNonLinearCurve_iff]
  rintro ⟨x₀, u, hline⟩
  apply hnp
  rw [isPlanarCurve_iff]
  by_cases hu : u = 0
  · refine ⟨x₀, EuclideanSpace.single (0 : Fin 3) (1 : ℝ), ?_, fun t ↦ ?_⟩
    · intro h0
      have := congrArg (fun w : EuclideanR3 ↦ w.ofLp 0) h0
      simp at this
    · obtain ⟨s, hs⟩ := hline t
      rw [hs, hu, smul_zero, add_zero, sub_self, inner_zero_left]
  · let e₁ : EuclideanR3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let e₂ : EuclideanR3 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
    by_cases h1 : cross3 u e₁ ≠ 0
    · refine ⟨x₀, cross3 u e₁, h1, fun t ↦ ?_⟩
      obtain ⟨s, hs⟩ := hline t
      rw [hs, add_sub_cancel_left, real_inner_smul_left, inner_self_cross3, mul_zero]
    · push Not at h1
      have h2 : cross3 u e₂ ≠ 0 := by
        intro h2
        have h11 : (cross3 u e₁).ofLp 1 = 0 := by rw [h1]; rfl
        have h12 : (cross3 u e₁).ofLp 2 = 0 := by rw [h1]; rfl
        have h22 : (cross3 u e₂).ofLp 2 = 0 := by rw [h2]; rfl
        rw [cross3_apply_one] at h11
        rw [cross3_apply_two] at h12 h22
        simp [e₁, e₂] at h11 h12 h22
        apply hu
        ext i; fin_cases i <;> simp [h11, h12, h22]
      refine ⟨x₀, cross3 u e₂, h2, fun t ↦ ?_⟩
      obtain ⟨s, hs⟩ := hline t
      rw [hs, add_sub_cancel_left, real_inner_smul_left, inner_self_cross3, mul_zero]

/-- Time-shifting a normal Hamiltonian bicycle geodesic produces another normal Hamiltonian
bicycle geodesic. -/
lemma isNormalBikeHam_shift {n : ℕ} {x v p r : ℝ → BikeSpace n} (T : ℝ)
    (h : IsNormalBikeHam x v p r) :
    IsNormalBikeHam (fun t ↦ x (t + T)) (fun t ↦ v (t + T))
      (fun t ↦ p (t + T)) (fun t ↦ r (t + T)) := by
  have h' := isNormalBikeHam_iff.mp h
  have hsh : ContDiff ℝ 1 (fun t : ℝ ↦ t + T) := contDiff_id.add contDiff_const
  rw [isNormalBikeHam_iff]
  refine ⟨h'.1.comp hsh, h'.2.1.comp hsh, h'.2.2.1.comp hsh, h'.2.2.2.1.comp hsh, fun t ↦ ?_⟩
  obtain ⟨hv, hrv, hdx, hdv, hdp, hdr⟩ := h'.2.2.2.2 (t + T)
  have hd : HasDerivAt (fun s : ℝ ↦ s + T) 1 t := (hasDerivAt_id t).add_const T
  exact ⟨hv, hrv,
    (hdx.scomp t hd).congr_deriv (one_smul ℝ _),
    (hdv.scomp t hd).congr_deriv (one_smul ℝ _),
    (hdp.scomp t hd).congr_deriv (smul_zero 1),
    (hdr.scomp t hd).congr_deriv (one_smul ℝ _)⟩

/-- Time-shifting a signed Frenet–Serret frame produces another signed Frenet–Serret frame. -/
lemma isSignedFrenetFrame_shift {x N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ} (T : ℝ)
    (hf : IsSignedFrenetFrame x (deriv x) N B κ τ) :
    IsSignedFrenetFrame (fun t ↦ x (t + T)) (deriv (fun t ↦ x (t + T)))
      (fun t ↦ N (t + T)) (fun t ↦ B (t + T)) (fun t ↦ κ (t + T)) (fun t ↦ τ (t + T)) := by
  have hdx_eq : deriv (fun t ↦ x (t + T)) = fun t ↦ deriv x (t + T) := funext fun t ↦
    ((isSignedFrenetFrame_iff.mp hf (t + T)).2.1.comp_add_const t T).deriv
  rw [hdx_eq, isSignedFrenetFrame_iff]
  intro t
  obtain ⟨hfr, hdx, hdT, hdN, hdB⟩ := isSignedFrenetFrame_iff.mp hf (t + T)
  exact ⟨hfr, hdx.comp_add_const t T, hdT.comp_add_const t T,
    hdN.comp_add_const t T, hdB.comp_add_const t T⟩

/-- **Generalized fundamental theorem of space curves for signed Frenet frames**
(`main.tex:1072-1084`): two `ℝ³` curves carrying smooth signed Frenet–Serret frames with identical
signed curvature `κ` and torsion `τ` differ by a proper rigid motion `M` (`det = 1`). -/
theorem exists_rigidMotion_of_signedFrenet_eq {x₁ x₂ N₁ N₂ B₁ B₂ : ℝ → EuclideanR3}
    {κ τ : ℝ → ℝ}
    (hf₁ : IsSignedFrenetFrame x₁ (deriv x₁) N₁ B₁ κ τ)
    (hf₂ : IsSignedFrenetFrame x₂ (deriv x₂) N₂ B₂ κ τ) :
    ∃ M : EuclideanR3 ≃ᵃⁱ[ℝ] EuclideanR3,
      M.linearIsometryEquiv.toLinearMap.det = 1 ∧
      (∀ t : ℝ, M (x₁ t) = x₂ t) ∧
      (∀ t : ℝ, M.linearIsometryEquiv (deriv x₁ t) = deriv x₂ t) ∧
      (∀ t : ℝ, M.linearIsometryEquiv (N₁ t) = N₂ t) ∧
      (∀ t : ℝ, M.linearIsometryEquiv (B₁ t) = B₂ t) := by
  have h1 := isSignedFrenetFrame_iff.mp hf₁
  have h2 := isSignedFrenetFrame_iff.mp hf₂
  obtain ⟨L, ⟨hdet, hLT0, hLN0, hLB0⟩, _⟩ :=
    (h1 0).1.existsUnique_linearIsometryEquiv_det_one (h2 0).1
  let M : EuclideanR3 ≃ᵃⁱ[ℝ] EuclideanR3 :=
    L.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ EuclideanR3 (x₂ 0 - L (x₁ 0)))
  have hM_apply : ∀ p : EuclideanR3, M p = (x₂ 0 - L (x₁ 0)) + L p := fun _ ↦ rfl
  have hM_lin : M.linearIsometryEquiv = L := by
    apply LinearIsometryEquiv.ext
    intro v
    have h0 := M.map_vadd (0 : EuclideanR3) v
    simp only [vadd_eq_add, add_zero, hM_apply, map_zero] at h0
    have h1 := congrArg (· - (x₂ 0 - L (x₁ 0))) h0
    have h2 : L v = M.linearIsometryEquiv v := by simpa [add_comm] using h1
    exact h2.symm
  have hframe_eq : ∀ t : ℝ,
      L (deriv x₁ t) = deriv x₂ t ∧ L (N₁ t) = N₂ t ∧ L (B₁ t) = B₂ t := fun t ↦ by
    let R : ℝ := |t| + 1
    have h0_mem : (0 : ℝ) ∈ Ioo (-R) R := by
      dsimp [R]; constructor <;> linarith [abs_nonneg t]
    have ht_mem : t ∈ Ioo (-R) R := by
      dsimp [R]; constructor <;> linarith [le_abs_self t, neg_abs_le t]
    have hL_deriv : ∀ {f : ℝ → EuclideanR3} {f' : EuclideanR3} {s : ℝ},
        HasDerivAt f f' s → HasDerivAt (fun u ↦ L (f u)) (L f') s := fun hf ↦
      (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ hf)
    exact frenet_frame_ode_eqOn_Ioo (a := -R) (b := R) (s₀ := 0) h0_mem
      (T₁ := fun s ↦ L (deriv x₁ s)) (N₁ := fun s ↦ L (N₁ s)) (B₁ := fun s ↦ L (B₁ s))
      (T₂ := deriv x₂) (N₂ := N₂) (B₂ := B₂) (v := fun _ ↦ (1 : ℝ)) (κ := κ) (τ := τ)
      (fun s _ ↦ (hL_deriv (h1 s).2.2.1).congr_deriv (by rw [map_smul, one_mul]))
      (fun s _ ↦ (hL_deriv (h1 s).2.2.2.1).congr_deriv (by
        rw [map_add, map_smul, map_smul, one_mul, one_mul]))
      (fun s _ ↦ (hL_deriv (h1 s).2.2.2.2).congr_deriv (by rw [map_smul, one_mul]))
      (fun s _ ↦ (h2 s).2.2.1.congr_deriv (by rw [one_mul]))
      (fun s _ ↦ (h2 s).2.2.2.1.congr_deriv (by rw [one_mul, one_mul]))
      (fun s _ ↦ (h2 s).2.2.2.2.congr_deriv (by rw [one_mul]))
      hLT0 hLN0 hLB0 t ht_mem
  have hMx : ∀ t : ℝ, M (x₁ t) = x₂ t := fun t ↦ by
    have hdiff : ∀ s : ℝ, HasDerivAt (fun u ↦ M (x₁ u) - x₂ u) 0 s := fun s ↦ by
      have hd1 : HasDerivAt (fun u ↦ M (x₁ u)) (L (deriv x₁ s)) s :=
        (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (h1 s).2.1).const_add
          (x₂ 0 - L (x₁ 0))
      exact (hd1.sub (h2 s).2.1).congr_deriv (by rw [(hframe_eq s).1, sub_self])
    have hc := eq_const_of_hasDerivAt_zero hdiff t
    have h0 : M (x₁ 0) - x₂ 0 = 0 := by rw [hM_apply]; abel
    rw [h0] at hc
    exact sub_eq_zero.mp hc
  exact ⟨M, hM_lin ▸ hdet, hMx, fun t ↦ hM_lin ▸ (hframe_eq t).1,
    fun t ↦ hM_lin ▸ (hframe_eq t).2.1, fun t ↦ hM_lin ▸ (hframe_eq t).2.2⟩

/-- Uniqueness of proper rigid motions agreeing on a non-linear curve in `ℝ³`
(`main.tex:1070`, `1310`). -/
theorem affineIsometryEquiv_eq_of_eqOn_nonLinear {x : ℝ → EuclideanR3}
    (hnl : IsNonLinearCurve x) {M₁ M₂ : EuclideanR3 ≃ᵃⁱ[ℝ] EuclideanR3}
    (hdet₁ : M₁.linearIsometryEquiv.toLinearMap.det = 1)
    (hdet₂ : M₂.linearIsometryEquiv.toLinearMap.det = 1)
    (heq : ∀ t : ℝ, M₁ (x t) = M₂ (x t)) : M₁ = M₂ := by
  let M : EuclideanR3 ≃ᵃⁱ[ℝ] EuclideanR3 := M₁.trans M₂.symm
  have hM_fix : ∀ t : ℝ, M (x t) = x t := fun t ↦ by
    change M₂.symm (M₁ (x t)) = x t
    rw [heq t, M₂.symm_apply_apply]
  have hM_det : M.linearIsometryEquiv.toLinearMap.det = 1 := by
    have hlin : M.linearIsometryEquiv.toLinearMap =
        M₂.symm.linearIsometryEquiv.toLinearMap.comp M₁.linearIsometryEquiv.toLinearMap :=
      LinearMap.ext fun _ ↦ rfl
    have hdet2_inv : M₂.symm.linearIsometryEquiv.toLinearMap.det = 1 := by
      have hmul : M₂.symm.linearIsometryEquiv.toLinearMap.det *
          M₂.linearIsometryEquiv.toLinearMap.det = 1 := by
        rw [← LinearMap.det_comp]
        have hcomp : M₂.symm.linearIsometryEquiv.toLinearMap.comp
            M₂.linearIsometryEquiv.toLinearMap = LinearMap.id :=
          LinearMap.ext fun v ↦ M₂.linearIsometryEquiv.symm_apply_apply v
        rw [hcomp, LinearMap.det_id]
      rw [hdet₂, mul_one] at hmul; exact hmul
    rw [hlin, LinearMap.det_comp, hdet2_inv, hdet₁, mul_one]
  obtain ⟨u, hu, a, θ, δ, _, _, hM_eq, _⟩ := exists_screwMotion3_of_det_eq_one hM_det
  have hδ0 : δ = 0 := by
    have h0 := inner_screwMotion3_sub_self hu a θ δ (x 0)
    rw [← hM_eq, hM_fix 0, sub_self, inner_zero_right] at h0
    exact h0.symm
  have hrot1 : rotAxisLinearIsometryEquiv hu θ = 1 := by
    by_contra hne
    apply (isNonLinearCurve_iff.mp hnl)
    refine ⟨a, u, fun t ↦ ?_⟩
    have hfix := hM_fix t
    rw [hM_eq, screwMotion3_apply, hδ0, zero_smul, add_zero] at hfix
    have hrel : rotAxisLinearIsometryEquiv hu θ (x t - a) = x t - a := by
      have := congrArg (· - a) hfix
      simpa [add_sub_cancel_left] using this
    have hmem := (rotAxisLinearIsometryEquiv_apply_eq_self_iff hu hne (x t - a)).mp hrel
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨s, hs⟩ := hmem
    exact ⟨s, by rw [hs]; abel⟩
  apply AffineIsometryEquiv.ext
  intro p
  have hMp : M p = p := by
    rw [hM_eq, screwMotion3_apply, hrot1, hδ0, zero_smul, add_zero]
    simp
  have hsymm : M₂.symm (M₁ p) = p := hMp
  exact M₂.symm_apply_eq.mp hsymm

/-- On a non-planar normal bicycle geodesic, the constant momentum vector `p` of any normal
Hamiltonian lift is uniquely determined by `(x, v)` (`main.tex:1235-1246`). -/
lemma normalBikeHam_p_unique_of_not_planar {x v p₁ r₁ p₂ r₂ : ℝ → EuclideanR3}
    (h₁ : IsNormalBikeHam x v p₁ r₁) (h₂ : IsNormalBikeHam x v p₂ r₂)
    (hnp : ¬ IsPlanarCurve x) : p₁ 0 = p₂ 0 := by
  have hp1_c := isNormalBikeHam_p_const h₁
  have hp2_c := isNormalBikeHam_p_const h₂
  have h1' := isNormalBikeHam_iff.mp h₁
  have h2' := isNormalBikeHam_iff.mp h₂
  have hdx1 := isNormalBikeHam_deriv_x h₁
  have hdx2 := isNormalBikeHam_deriv_x h₂
  have horth_v : ∀ t : ℝ, ⟪p₁ 0 - p₂ 0, v t⟫ = 0 := fun t ↦ by
    have hv1 : ⟪p₁ 0, v t⟫ = ⟪deriv x t, v t⟫ := by
      rw [hdx1 t, hp1_c t, inner_add_left, (h1'.2.2.2.2 t).2.1, add_zero]
    have hv2 : ⟪p₂ 0, v t⟫ = ⟪deriv x t, v t⟫ := by
      rw [hdx2 t, hp2_c t, inner_add_left, (h2'.2.2.2.2 t).2.1, add_zero]
    rw [inner_sub_left, hv1, hv2, sub_self]
  have horth_dx : ∀ t : ℝ, ⟪p₁ 0 - p₂ 0, deriv x t⟫ = 0 := fun t ↦ by
    have hdv := (h1'.2.2.2.2 t).2.2.2.1
    have hd_inner : HasDerivAt (fun s ↦ ⟪p₁ 0 - p₂ 0, v s⟫)
        ⟪p₁ 0 - p₂ 0, p₁ t + r₁ t - ⟪v t, p₁ t⟫ • v t⟫ t := by
      have h := (hasDerivAt_const t (p₁ 0 - p₂ 0)).inner ℝ hdv
      simpa using h
    have hd0 : ⟪p₁ 0 - p₂ 0, p₁ t + r₁ t - ⟪v t, p₁ t⟫ • v t⟫ = 0 := by
      have h0 : HasDerivAt (fun s ↦ ⟪p₁ 0 - p₂ 0, v s⟫) 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ horth_v s)
      exact hd_inner.unique h0
    rw [← hdx1 t, inner_sub_right, real_inner_smul_right, horth_v t, mul_zero, sub_zero] at hd0
    exact hd0
  by_contra hne
  apply hnp
  rw [isPlanarCurve_iff]
  refine ⟨x 0, p₁ 0 - p₂ 0, sub_ne_zero.mpr hne, fun t ↦ ?_⟩
  have hd : ∀ s : ℝ, HasDerivAt (fun u ↦ ⟪x u - x 0, p₁ 0 - p₂ 0⟫) 0 s := fun s ↦ by
    have hxd := (h1'.1.differentiable one_ne_zero s).hasDerivAt
    have h := ((hxd.sub_const (x 0)).inner ℝ (hasDerivAt_const s (p₁ 0 - p₂ 0)))
    refine h.congr_deriv ?_
    simp only [inner_zero_right, zero_add]
    rw [real_inner_comm, horth_dx s]
  have hc := eq_const_of_hasDerivAt_zero hd t
  simpa using hc

/-! ### 2. Monodromy (`prop:mono`) and its screw axis (`prop:screw`) -/

/-- **Proposition `prop:mono` (`main.tex:1061-1085`)**: for a unit-speed normal bicycling geodesic
with `a > 0` and `(a, b) ≠ (1, 0)`, let `T = 2 K(k) / ω` be the period of `κ²` (period of `κ` for
`a ≠ 1`, anti-period for `a = 1`). There exists a unique proper rigid motion `M` (`det = 1`) such
that `M (x t) = x (t + T)`, `M.linearIsometryEquiv (v t) = v (t + T)`, and
`M (backCurve x v t) = backCurve x v (t + T)` for all `t ∈ ℝ`. -/
theorem prop_mono {x v p r N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hne : a ≠ 1 ∨ b ≠ 0)
    (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1)
    (hnl : IsNonLinearCurve x) (hf : IsSignedFrenetFrame x (deriv x) N B κ τ)
    (ha_eq : a ^ 2 = ‖p 0‖ ^ 2 - tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2)
    (hb_eq : b = tripleProduct3 (p 0) (v 0) (deriv x 0)) :
    let T := 2 * legendreK (monodromyModulus a b) / monodromyOmega a b
    ∃! M : EuclideanR3 ≃ᵃⁱ[ℝ] EuclideanR3,
      M.linearIsometryEquiv.toLinearMap.det = 1 ∧
      (∀ t : ℝ, M (x t) = x (t + T)) ∧
      (∀ t : ℝ, M.linearIsometryEquiv (v t) = v (t + T)) ∧
      (∀ t : ℝ, M (x t - v t) = x (t + T) - v (t + T)) := by
  intro T
  have hode : bikeGeodesicODE κ τ a b univ := by
    rw [hb_eq]; exact bikeGeodesicODE_of_isSignedFrenetFrame h hspd hnl hf ha_eq
  obtain ⟨⟨t₀, ht₀⟩, hleast_sq⟩ := prop_exp_a ha hne hode
  have hsh_f := isSignedFrenetFrame_shift T hf
  have hM_ex : ∃ M : EuclideanR3 ≃ᵃⁱ[ℝ] EuclideanR3,
      M.linearIsometryEquiv.toLinearMap.det = 1 ∧ ∀ t : ℝ, M (x t) = x (t + T) := by
    by_cases ha1 : a ≠ 1
    · obtain ⟨_, hper_κ, hper_τ⟩ := prop_exp_b ha ha1 hode
      have hf₂ : IsSignedFrenetFrame (fun t ↦ x (t + T)) (deriv (fun t ↦ x (t + T)))
          (fun t ↦ N (t + T)) (fun t ↦ B (t + T)) κ τ := by
        convert hsh_f using 1
        · funext t; exact (hper_κ.1.2 t).symm
        · funext t; exact (hper_τ t).symm
      obtain ⟨M, hdet, hMx, _, _, _⟩ := exists_rigidMotion_of_signedFrenet_eq hf hf₂
      exact ⟨M, hdet, hMx⟩
    · push Not at ha1
      subst ha1
      have hb : b ≠ 0 := hne.resolve_left (not_not.mpr rfl)
      obtain ⟨_, hanti, _, hτ_c⟩ := prop_exp_c hb hode
      have hneg := isSignedFrenetFrame_neg_iff.mpr hsh_f
      have hf₂ : IsSignedFrenetFrame (fun t ↦ x (t + T)) (deriv (fun t ↦ x (t + T)))
          (fun t ↦ -N (t + T)) (fun t ↦ -B (t + T)) κ τ := by
        convert hneg using 1
        · funext t; change κ t = -κ (t + T); rw [hanti t, neg_neg]
        · funext t; rw [hτ_c (t + T), hτ_c t]
      obtain ⟨M, hdet, hMx, _, _, _⟩ := exists_rigidMotion_of_signedFrenet_eq hf hf₂
      exact ⟨M, hdet, hMx⟩
  obtain ⟨M, hdet, hMx⟩ := hM_ex
  -- Match the bike frame `v` at a maximum `t₀` of `κ²` via `prop_bt`
  have hκ_max0 : κ t₀ ^ 2 = (1 + a) ^ 2 := by
    simpa [sub_self, mul_zero, jacobiSn_zero] using ht₀ t₀
  have hκ_maxT : κ (t₀ + T) ^ 2 = (1 + a) ^ 2 := (hleast_sq.1.2 t₀).trans hκ_max0
  have hbt0 := prop_bt ha.le h hspd hf ha_eq hκ_max0
  have hbtT := prop_bt ha.le h hspd hf ha_eq hκ_maxT
  have hddx_eq : M.linearIsometryEquiv (deriv (deriv x) t₀) = deriv (deriv x) (t₀ + T) := by
    have h1 : deriv (fun s ↦ M (x s)) = fun s ↦ M.linearIsometryEquiv (deriv x s) :=
      funext fun s ↦ (isNormalBikeHam_affineIsometryEquiv M h).2 s |>.1
    have h2 : deriv (fun s ↦ x (s + T)) = fun s ↦ deriv x (s + T) := funext fun s ↦ by
      have hd : HasDerivAt (fun u : ℝ ↦ u + T) 1 s := (hasDerivAt_id s).add_const T
      exact (((isSignedFrenetFrame_iff.mp hf (s + T)).2.1.scomp s hd).congr_deriv
        (one_smul ℝ _)).deriv
    have heq_dx : (fun s ↦ M.linearIsometryEquiv (deriv x s)) = fun s ↦ deriv x (s + T) := by
      rw [← h1, ← h2]; congr 1; exact funext hMx
    have hdL : HasDerivAt (fun s ↦ M.linearIsometryEquiv (deriv x s))
        (M.linearIsometryEquiv (deriv (deriv x) t₀)) t₀ := by
      have hcd : ContDiff ℝ 2 x := (isNormalBikeHam_contDiff h).1
      have hdd : DifferentiableAt ℝ (deriv x) t₀ :=
        (ContDiff.deriv' (n := 1) hcd).differentiable one_ne_zero t₀
      exact M.linearIsometryEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t₀
        hdd.hasDerivAt
    have hdR : HasDerivAt (fun s ↦ deriv x (s + T)) (deriv (deriv x) (t₀ + T)) t₀ := by
      have hcd : ContDiff ℝ 2 x := (isNormalBikeHam_contDiff h).1
      have hdd : HasDerivAt (deriv x) (deriv (deriv x) (t₀ + T)) (t₀ + T) :=
        ((ContDiff.deriv' (n := 1) hcd).differentiable one_ne_zero (t₀ + T)).hasDerivAt
      exact (hdd.scomp t₀ ((hasDerivAt_id t₀).add_const T)).congr_deriv (one_smul ℝ _)
    rw [heq_dx] at hdL
    exact hdL.unique hdR
  have hv0 : M.linearIsometryEquiv (v t₀) = v (t₀ + T) := by
    rw [hbt0.1, hbtT.1, map_smul] at hddx_eq
    exact smul_right_injective EuclideanR3 (by linarith : -(1 + a) ≠ 0) hddx_eq
  have hMv : ∀ t : ℝ, M.linearIsometryEquiv (v t) = v (t + T) := by
    have hM_ham := (isNormalBikeHam_affineIsometryEquiv M h).1
    have hT_ham := isNormalBikeHam_shift T h
    have hx_eq : (fun t ↦ M (x t)) = fun t ↦ x (t + T) := funext hMx
    rw [hx_eq] at hM_ham
    have hbp1 := (isNormalBikeHam_implies_isBicyclePath hM_ham).1
    have hbp2 := (isNormalBikeHam_implies_isBicyclePath hT_ham).1
    have hinit : (⟨M.linearIsometryEquiv (v t₀), by
        rw [Metric.mem_sphere, dist_zero_right]
        exact ((isNormalBikeHam_iff.mp hM_ham).2.2.2.2 t₀).1⟩ : BikeSphere 3) =
        ⟨v (t₀ + T), by
          rw [Metric.mem_sphere, dist_zero_right]
          exact ((isNormalBikeHam_iff.mp hT_ham).2.2.2.2 t₀).1⟩ := Subtype.ext hv0
    intro t
    exact congrArg Subtype.val (isBicyclePath_frame_unique hbp1 hbp2 hinit t)
  have hMy : ∀ t : ℝ, M (x t - v t) = x (t + T) - v (t + T) := fun t ↦ by
    have hv := M.map_vadd (x t) (-v t)
    simp only [vadd_eq_add, map_neg] at hv
    rw [show x t - v t = -v t + x t by abel, hv, hMx t, hMv t]
    abel
  refine ⟨M, ⟨hdet, hMx, hMv, hMy⟩, fun M' ⟨hdet', hMx', _, _⟩ ↦ ?_⟩
  exact affineIsometryEquiv_eq_of_eqOn_nonLinear hnl hdet' hdet
    (fun t ↦ (hMx' t).trans (hMx t).symm)

/-- **Proposition `prop:screw` (`main.tex:1096-1142`)**: for a non-planar unit-speed bicycling
geodesic with `a > 0` and `(a, b) ≠ (1, 0)`, its monodromy `M` is a screw motion along an axis
parallel to the magnetic axis `p₀` with strictly positive translation `δ > 0`; if the rotational
part of `M` is nontrivial (`M.linearIsometryEquiv ≠ 1`), its axis coincides with the magnetic axis
through `x₁ = (x 0 - v 0) + ‖p₀‖⁻² ((x'(0) × v(0)) × p₀)`. -/
theorem prop_screw {x v p r N B : ℝ → EuclideanR3} {κ τ : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hne : a ≠ 1 ∨ b ≠ 0)
    (h : IsNormalBikeHam x v p r) (hspd : ∀ t : ℝ, ‖deriv x t‖ = 1)
    (hnp : ¬ IsPlanarCurve x) (hf : IsSignedFrenetFrame x (deriv x) N B κ τ)
    (ha_eq : a ^ 2 = ‖p 0‖ ^ 2 - tripleProduct3 (p 0) (v 0) (deriv x 0) ^ 2)
    (hb_eq : b = tripleProduct3 (p 0) (v 0) (deriv x 0))
    {M : EuclideanR3 ≃ᵃⁱ[ℝ] EuclideanR3}
    (hdet : M.linearIsometryEquiv.toLinearMap.det = 1)
    (hMx : ∀ t : ℝ, M (x t) = x (t + 2 * legendreK (monodromyModulus a b) / monodromyOmega a b))
    (hMv : ∀ t : ℝ, M.linearIsometryEquiv (v t) =
      v (t + 2 * legendreK (monodromyModulus a b) / monodromyOmega a b)) :
    let p₀ := p 0
    let x₁ := (x 0 - v 0) + ‖p₀‖ ^ (-2 : ℤ) • cross3 (cross3 (deriv x 0) (v 0)) p₀
    let e₃ := ‖p₀‖⁻¹ • p₀
    ∃ (he₃ : ‖e₃‖ = 1) (xF : EuclideanR3) (θ δ : ℝ),
      0 < δ ∧ M = screwMotion3 he₃ xF θ δ ∧
      (M.linearIsometryEquiv ≠ 1 → M = screwMotion3 he₃ x₁ θ δ) := by
  intro p₀ x₁ e₃
  let T := 2 * legendreK (monodromyModulus a b) / monodromyOmega a b
  have hnl : IsNonLinearCurve x := isNonLinearCurve_of_not_planar hnp
  have hP2_pos : 0 < ‖p₀‖ ^ 2 := by nlinarith [sq_nonneg b]
  have hnorm_pos : 0 < ‖p₀‖ := by nlinarith [norm_nonneg p₀]
  have hp₀ : p₀ ≠ 0 := norm_pos_iff.mp hnorm_pos
  have he₃ : ‖e₃‖ = 1 := by
    dsimp [e₃]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm_pos.ne']
  -- Step 1: `M.linearIsometryEquiv p₀ = p₀`
  have hMp0 : M.linearIsometryEquiv p₀ = p₀ := by
    have hM_ham := (isNormalBikeHam_affineIsometryEquiv M h).1
    have hT_ham := isNormalBikeHam_shift T h
    have hx_eq : (fun t ↦ M (x t)) = fun t ↦ x (t + T) := funext hMx
    have hv_eq : (fun t ↦ M.linearIsometryEquiv (v t)) = fun t ↦ v (t + T) := funext hMv
    rw [hx_eq, hv_eq] at hM_ham
    have hnp_sh : ¬ IsPlanarCurve (fun t ↦ x (t + T)) := by
      rw [isPlanarCurve_iff]
      rintro ⟨c, n, hn, hpl⟩
      apply hnp
      rw [isPlanarCurve_iff]
      refine ⟨c, n, hn, fun t ↦ by simpa using hpl (t - T)⟩
    have hpeq := normalBikeHam_p_unique_of_not_planar hM_ham hT_ham hnp_sh
    simpa [isNormalBikeHam_p_const h T] using hpeq
  have hMe₃ : M.linearIsometryEquiv e₃ = e₃ := by
    dsimp [e₃]; rw [map_smul, hMp0]
  -- Step 2: `δ = ⟪x T - x 0, e₃⟫ > 0` via `∫_0^T (x'·p₀) = ∫_0^T (v·p₀)² > 0`
  have hode : bikeGeodesicODE κ τ a b univ := by
    rw [hb_eq]; exact bikeGeodesicODE_of_isSignedFrenetFrame h hspd hnl hf ha_eq
  obtain ⟨⟨t₀, ht₀⟩, hleast_sq⟩ := prop_exp_a ha hne hode
  have hT_pos : 0 < T := hleast_sq.1.1
  have hδ_pos : 0 < ⟪x T - x 0, e₃⟫ := by
    have hp_c := isNormalBikeHam_p_const h
    have h' := isNormalBikeHam_iff.mp h
    have hdx := isNormalBikeHam_deriv_x h
    have h_pv_d : ∀ t : ℝ, HasDerivAt (fun s ↦ ⟪x s, p₀⟫ - ⟪v s, p₀⟫) (⟪v t, p₀⟫ ^ 2) t :=
      fun t ↦ by
        have hxd := (h'.1.differentiable one_ne_zero t).hasDerivAt
        have hvd := (h'.2.2.2.2 t).2.2.2.1
        have h1 : HasDerivAt (fun s ↦ ⟪x s, p₀⟫) ⟪deriv x t, p₀⟫ t := by
          simpa using hxd.inner ℝ (hasDerivAt_const t p₀)
        have h2 : HasDerivAt (fun s ↦ ⟪v s, p₀⟫) (⟪deriv x t, p₀⟫ - ⟪v t, p₀⟫ ^ 2) t := by
          have h0 := hvd.inner ℝ (hasDerivAt_const t p₀)
          refine h0.congr_deriv ?_
          rw [inner_zero_right, zero_add, ← hdx t, inner_sub_left, real_inner_smul_left, hp_c t]
          change ⟪deriv x t, p₀⟫ - ⟪v t, p₀⟫ * ⟪v t, p₀⟫ = ⟪deriv x t, p₀⟫ - ⟪v t, p₀⟫ ^ 2
          ring
        exact (h1.sub h2).congr_deriv (by ring)
    have hcont : Continuous (fun t ↦ ⟪v t, p₀⟫ ^ 2) :=
      ((h'.2.1.continuous).inner continuous_const).pow 2
    have hint_eq : ⟪x T - x 0, p₀⟫ = ∫ t in (0 : ℝ)..T, ⟪v t, p₀⟫ ^ 2 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
        (fun t _ ↦ h_pv_d t) (hcont.intervalIntegrable 0 T)
      have hvT : ⟪v T, p₀⟫ = ⟪v 0, p₀⟫ := by
        have h0 := hMv 0
        rw [zero_add] at h0
        calc ⟪v T, p₀⟫ = ⟪M.linearIsometryEquiv (v 0), M.linearIsometryEquiv p₀⟫ := by
              rw [h0, hMp0]
          _ = ⟪v 0, p₀⟫ := M.linearIsometryEquiv.inner_map_map _ _
      rw [inner_sub_left]
      linarith
    have hex_pos : ∃ t ∈ Icc (0 : ℝ) T, 0 < ⟪v t, p₀⟫ ^ 2 := by
      by_contra hnone
      push Not at hnone
      have hv0_on : ∀ t ∈ Icc (0 : ℝ) T, ⟪v t, p₀⟫ = 0 := fun t ht ↦
        sq_eq_zero_iff.mp (le_antisymm (hnone t ht) (sq_nonneg _))
      have hdx0_on : ∀ t ∈ Ioo (0 : ℝ) T, ⟪deriv x t, p₀⟫ = 0 := fun t ht ↦ by
        have hvd := (h'.2.2.2.2 t).2.2.2.1
        have hd1 : HasDerivAt (fun s ↦ ⟪v s, p₀⟫) (⟪deriv x t, p₀⟫ - ⟪v t, p₀⟫ ^ 2) t := by
          have h0 := hvd.inner ℝ (hasDerivAt_const t p₀)
          refine h0.congr_deriv ?_
          rw [inner_zero_right, zero_add, ← hdx t, inner_sub_left, real_inner_smul_left, hp_c t]
          change ⟪deriv x t, p₀⟫ - ⟪v t, p₀⟫ * ⟪v t, p₀⟫ = ⟪deriv x t, p₀⟫ - ⟪v t, p₀⟫ ^ 2
          ring
        have hd0 : HasDerivAt (fun s ↦ ⟪v s, p₀⟫) 0 t :=
          (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
              hv0_on s ⟨hs.1.le, hs.2.le⟩)
        have := hd1.unique hd0
        rw [hv0_on t ⟨ht.1.le, ht.2.le⟩] at this; linarith
      have hκ_c_on : ∀ t ∈ Ioo (0 : ℝ) T, κ t ^ 2 = 1 + a ^ 2 := fun t ht ↦ by
        have hp_f := p_eq_frenet_combo h hspd hf ha_eq t
        have hft := isSignedFrenetFrame_iff.mp hf t
        have h2G : ⟪deriv x t, p₀⟫ = (1 + a ^ 2 - κ t ^ 2) / 2 := by
          dsimp [p₀]
          rw [real_inner_comm, hp_f]
          simp only [inner_sub_left, real_inner_smul_left, hft.1.inner_t_t, hft.1.inner_n_t,
            hft.1.inner_b_t, mul_one, mul_zero, sub_zero]
        linarith [hdx0_on t ht]
      have hκ_cont : Continuous (fun t ↦ κ t ^ 2) :=
        (contDiffOn_univ.mp (bikeGeodesicODE_iff.mp hode).1).continuous.pow 2
      have hκ_Icc : ∀ t ∈ Icc (0 : ℝ) T, κ t ^ 2 = 1 + a ^ 2 := fun t ht ↦ by
        have hmem : t ∈ closure (Ioo (0 : ℝ) T) := by
          rw [closure_Ioo hT_pos.ne]; exact ht
        have hclosed : IsClosed {s : ℝ | κ s ^ 2 = 1 + a ^ 2} :=
          isClosed_eq hκ_cont continuous_const
        exact hclosed.closure_subset_iff.mpr hκ_c_on hmem
      let m : ℤ := ⌊t₀ / T⌋
      let s₁ := t₀ - m * T
      have hs1_mem : s₁ ∈ Icc (0 : ℝ) T := by
        have h1 : (m : ℝ) * T ≤ t₀ := (le_div_iff₀ hT_pos).mp (Int.floor_le (t₀ / T))
        have h2 : t₀ < ((m : ℝ) + 1) * T := (div_lt_iff₀ hT_pos).mp (Int.lt_floor_add_one (t₀ / T))
        exact ⟨by dsimp [s₁]; linarith, by dsimp [s₁]; linarith⟩
      have hκ_s1 : κ s₁ ^ 2 = (1 + a) ^ 2 := by
        have hper_int := hleast_sq.1.2.int_mul (-m) t₀
        rw [show t₀ + (-m : ℤ) * T = s₁ by dsimp [s₁]; push_cast; ring] at hper_int
        rw [hper_int, ht₀ t₀]; simp [sub_self, jacobiSn_zero]
      have h1 := hκ_Icc s₁ hs1_mem
      nlinarith
    obtain ⟨t₁, ht₁, hpos₁⟩ := hex_pos
    have hint_pos : 0 < ∫ t in (0 : ℝ)..T, ⟪v t, p₀⟫ ^ 2 :=
      intervalIntegral.integral_pos hT_pos hcont.continuousOn
        (fun t _ ↦ sq_nonneg _) ⟨t₁, ht₁, hpos₁⟩
    dsimp [e₃]
    rw [real_inner_smul_right]
    exact mul_pos (inv_pos.mpr hnorm_pos) (hint_eq ▸ hint_pos)
  -- Step 3: `r(t)² = ‖u_perp t‖²` is `T`-periodic
  have hmag := magnetic_frenet_and_radial_sq h hspd hf hp₀
  let u_perp : ℝ → EuclideanR3 := fun t ↦ (x t - x₁) - ⟪x t - x₁, e₃⟫ • e₃
  have hu_orth : ∀ t : ℝ, ⟪u_perp t, e₃⟫ = 0 := fun t ↦ by
    dsimp [u_perp]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₃, one_pow, mul_one,
      sub_self]
  have hu_norm_per : ∀ t : ℝ, ‖u_perp (t + T)‖ ^ 2 = ‖u_perp t‖ ^ 2 := fun t ↦ by
    have h1 := hmag.2 t
    have h2 := hmag.2 (t + T)
    dsimp only at h1 h2
    rw [← hb_eq] at h1 h2
    have hsq : κ (t + T) ^ 2 = κ t ^ 2 := hleast_sq.1.2 t
    change b ^ 2 + κ t ^ 2 = ‖u_perp t‖ ^ 2 * ‖p₀‖ ^ 2 + b ^ 2 / ‖p₀‖ ^ 2 at h1
    change b ^ 2 + κ (t + T) ^ 2 = ‖u_perp (t + T)‖ ^ 2 * ‖p₀‖ ^ 2 + b ^ 2 / ‖p₀‖ ^ 2 at h2
    nlinarith
  -- Step 4: Case split on `M.linearIsometryEquiv = 1` vs `≠ 1`
  by_cases hM1 : M.linearIsometryEquiv = 1
  · let c : EuclideanR3 := M (x 0) - x 0
    have hM_trans : ∀ q : EuclideanR3, M q = q + c := fun q ↦ by
      have h0 := M.map_vadd (x 0) (q - x 0)
      simp only [vadd_eq_add, hM1, LinearIsometryEquiv.coe_one, id_eq] at h0
      rw [show q - x 0 + x 0 = q by abel] at h0
      rw [h0]; dsimp [c]; abel
    let c_perp : EuclideanR3 := c - ⟪c, e₃⟫ • e₃
    have hu_shift : ∀ t : ℝ, u_perp (t + T) = u_perp t + c_perp := fun t ↦ by
      dsimp [u_perp, c_perp]
      rw [← hMx t, hM_trans (x t)]
      rw [show x t + c - x₁ = (x t - x₁) + c by abel, inner_add_left, add_smul]
      abel
    have hc_perp0 : c_perp = 0 := by
      have h1 : ‖u_perp 0 + c_perp‖ ^ 2 = ‖u_perp 0‖ ^ 2 := by
        have h0 := hu_norm_per 0; rw [hu_shift 0] at h0; exact h0
      have huT : u_perp T = u_perp 0 + c_perp := by
        simpa [zero_add] using hu_shift 0
      have h2 : ‖u_perp 0 + (c_perp + c_perp)‖ ^ 2 = ‖u_perp 0‖ ^ 2 := by
        have h2a := hu_norm_per T
        rw [hu_shift T, huT, add_assoc] at h2a
        exact h2a.trans h1
      rw [norm_add_sq_real] at h1
      rw [norm_add_sq_real, norm_add_sq_real, inner_add_right, real_inner_self_eq_norm_sq] at h2
      have hsq0 : ‖c_perp‖ ^ 2 = 0 := by linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hc_eq : c = ⟪c, e₃⟫ • e₃ := sub_eq_zero.mp hc_perp0
    have hδ_eq : ⟪c, e₃⟫ = ⟪x T - x 0, e₃⟫ := by
      dsimp [c]; rw [hMx 0, zero_add]
    refine ⟨he₃, x₁, 0, ⟪x T - x 0, e₃⟫, hδ_pos, ?_, fun hne1 ↦ (hne1 hM1).elim⟩
    apply AffineIsometryEquiv.ext
    intro q
    rw [hM_trans q, screwMotion3_apply, rotAxisLinearIsometryEquiv_zero,
      LinearIsometryEquiv.coe_one, id_eq, hc_eq, hδ_eq]
    abel
  · -- Nontrivial rotation: Chasles gives screw motion along `±e₃`; show axis passes through `x₁`
    obtain ⟨f, hf_n, xF, φ, d, _, _, hM_sc, _⟩ := exists_screwMotion3_of_det_eq_one hdet
    have hrot_ne : rotAxisLinearIsometryEquiv hf_n φ ≠ 1 := by
      rwa [hM_sc, screwMotion3_linearIsometryEquiv] at hM1
    have he3_span : e₃ ∈ Submodule.span ℝ ({f} : Set EuclideanR3) := by
      rw [← rotAxisLinearIsometryEquiv_apply_eq_self_iff hf_n hrot_ne]
      rw [← screwMotion3_linearIsometryEquiv hf_n xF φ d, ← hM_sc]; exact hMe₃
    rw [Submodule.mem_span_singleton] at he3_span
    obtain ⟨s, hs⟩ := he3_span
    have hs_abs : s = 1 ∨ s = -1 := by
      have h1 : |s| = 1 := by
        have := congrArg (‖·‖) hs
        rw [norm_smul, Real.norm_eq_abs, hf_n, mul_one, he₃] at this
        exact this
      exact abs_eq (by norm_num) |>.mp h1
    obtain ⟨θ, δ, hM_e3⟩ : ∃ θ δ : ℝ, M = screwMotion3 he₃ xF θ δ := by
      rcases hs_abs with rfl | rfl
      · have hfe : f = e₃ := by simpa using hs
        subst hfe; exact ⟨φ, d, hM_sc⟩
      · have hfe : f = -e₃ := neg_eq_iff_eq_neg.mp (by simpa using hs)
        subst hfe
        refine ⟨-φ, -d, ?_⟩
        rw [hM_sc]
        exact screwMotion3_neg_axis he₃ xF φ d
    have hδ_eq : δ = ⟪x T - x 0, e₃⟫ := by
      have h0 := inner_screwMotion3_sub_self he₃ xF θ δ (x 0)
      rw [← hM_e3, hMx 0, zero_add, real_inner_comm] at h0
      exact h0.symm
    have hrot_e3_ne : rotAxisLinearIsometryEquiv he₃ θ ≠ 1 := by
      rwa [hM_e3, screwMotion3_linearIsometryEquiv] at hM1
    let F : EuclideanR3 := (xF - x₁) - ⟪xF - x₁, e₃⟫ • e₃
    have hF_orth : ⟪F, e₃⟫ = 0 := by
      dsimp [F]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₃, one_pow, mul_one,
        sub_self]
    let w : ℝ → EuclideanR3 := fun t ↦ u_perp t - F
    have hw_orth : ∀ t : ℝ, ⟪w t, e₃⟫ = 0 := fun t ↦ by
      dsimp [w]; rw [inner_sub_left, hu_orth t, hF_orth, sub_self]
    have hR_orth : ∀ v : EuclideanR3, ⟪v, e₃⟫ = 0 →
        ⟪rotAxisLinearIsometryEquiv he₃ θ v, e₃⟫ = 0 := fun v hv ↦ by
      calc ⟪rotAxisLinearIsometryEquiv he₃ θ v, e₃⟫
          = ⟪rotAxisLinearIsometryEquiv he₃ θ v, rotAxisLinearIsometryEquiv he₃ θ e₃⟫ := by
            rw [rotAxisLinearIsometryEquiv_self]
        _ = ⟪v, e₃⟫ := (rotAxisLinearIsometryEquiv he₃ θ).inner_map_map _ _
        _ = 0 := hv
    have hu_rot : ∀ t : ℝ, u_perp (t + T) = F + rotAxisLinearIsometryEquiv he₃ θ (w t) :=
      fun t ↦ by
        have hMxt : x (t + T) - x₁ =
            (xF - x₁) + rotAxisLinearIsometryEquiv he₃ θ (x t - xF) + δ • e₃ := by
          rw [← hMx t, hM_e3, screwMotion3_apply]; abel
        have hdecomp : x t - xF = w t + (⟪x t - x₁, e₃⟫ - ⟪xF - x₁, e₃⟫) • e₃ := by
          dsimp [w, u_perp, F]; rw [sub_smul]; abel
        have hR_xt : rotAxisLinearIsometryEquiv he₃ θ (x t - xF) =
            rotAxisLinearIsometryEquiv he₃ θ (w t) +
              (⟪x t - x₁, e₃⟫ - ⟪xF - x₁, e₃⟫) • e₃ := by
          rw [hdecomp, map_add, map_smul, rotAxisLinearIsometryEquiv_self]
        dsimp [u_perp]
        rw [hMxt, hR_xt]
        have hin : ⟪(xF - x₁) + (rotAxisLinearIsometryEquiv he₃ θ (w t) +
            (⟪x t - x₁, e₃⟫ - ⟪xF - x₁, e₃⟫) • e₃) + δ • e₃, e₃⟫ =
            ⟪x t - x₁, e₃⟫ + δ := by
          simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₃, one_pow,
            mul_one, hR_orth (w t) (hw_orth t)]
          ring
        rw [hin]; dsimp [F]; module
    have hF_perp_diff : ∀ t : ℝ,
        ⟪F, rotAxisLinearIsometryEquiv he₃ θ (w t) - w t⟫ = 0 := fun t ↦ by
      have h1 := hu_norm_per t
      rw [hu_rot t, show u_perp t = F + w t by dsimp [w]; abel,
        norm_add_sq_real, norm_add_sq_real,
        (rotAxisLinearIsometryEquiv he₃ θ).norm_map] at h1
      rw [inner_sub_right]; linarith
    have hF0 : F = 0 := by
      by_cases hsin : Real.sin θ = 0
      · have hcos_lt := cos_lt_one_of_rotAxisLinearIsometryEquiv_ne_one he₃ hrot_e3_ne
        have hcos_neg1 : Real.cos θ = -1 := by
          have := Real.sin_sq_add_cos_sq θ
          rw [hsin] at this
          nlinarith
        have hFw : ∀ t : ℝ, ⟪F, w t⟫ = 0 := fun t ↦ by
          have h1 := hF_perp_diff t
          rw [rotAxisLinearIsometryEquiv_apply_of_inner_eq_zero he₃
            (by rw [real_inner_comm]; exact hw_orth t), hcos_neg1, hsin, zero_smul, add_zero,
            neg_one_smul, show -w t - w t = (-2 : ℝ) • w t by module,
            real_inner_smul_right] at h1
          linarith
        by_contra hFne
        apply hnp
        rw [isPlanarCurve_iff]
        refine ⟨x₁ + F, F, hFne, fun t ↦ ?_⟩
        have h1 : x t - (x₁ + F) = w t + ⟪x t - x₁, e₃⟫ • e₃ := by
          dsimp [w, u_perp]; abel
        have hFe3 : ⟪e₃, F⟫ = 0 := by rw [real_inner_comm]; exact hF_orth
        have hwF : ⟪w t, F⟫ = 0 := by rw [real_inner_comm]; exact hFw t
        rw [h1, inner_add_left, real_inner_smul_left, hFe3, mul_zero, add_zero, hwF]
      · have hw_ex : ∃ t : ℝ, w t ≠ 0 := by
          by_contra hall; push Not at hall
          apply (isNonLinearCurve_iff.mp hnl)
          refine ⟨x₁ + F, e₃, fun t ↦ ⟨⟪x t - x₁, e₃⟫, ?_⟩⟩
          have : u_perp t = F := sub_eq_zero.mp (hall t)
          dsimp [u_perp] at this
          rw [← this]; abel
        obtain ⟨t, hwt⟩ := hw_ex
        let z : EuclideanR3 := rotAxisLinearIsometryEquiv he₃ θ (w t) - w t
        have hz_ne : z ≠ 0 := fun hz0 ↦ by
          have hfix : rotAxisLinearIsometryEquiv he₃ θ (w t) = w t := sub_eq_zero.mp hz0
          have hmem := (rotAxisLinearIsometryEquiv_apply_eq_self_iff he₃ hrot_e3_ne (w t)).mp hfix
          rw [Submodule.mem_span_singleton] at hmem
          obtain ⟨s, hs⟩ := hmem
          have h0 := hw_orth t
          rw [← hs, real_inner_smul_left, real_inner_self_eq_norm_sq, he₃, one_pow, mul_one] at h0
          rw [h0, zero_smul] at hs
          exact hwt hs.symm
        have hz_orth : ⟪e₃, z⟫ = 0 := by
          dsimp [z]
          have h1 : ⟪e₃, rotAxisLinearIsometryEquiv he₃ θ (w t)⟫ = 0 := by
            rw [real_inner_comm]; exact hR_orth (w t) (hw_orth t)
          have h2 : ⟪e₃, w t⟫ = 0 := by rw [real_inner_comm]; exact hw_orth t
          rw [inner_sub_right, h1, h2, sub_self]
        have hFz : ⟪F, z⟫ = 0 := hF_perp_diff t
        have hFRz : ⟪F, rotAxisLinearIsometryEquiv he₃ θ z⟫ = 0 := by
          have h2 := hF_perp_diff (t + T)
          have hwT : w (t + T) = rotAxisLinearIsometryEquiv he₃ θ (w t) := by
            dsimp [w]; rw [hu_rot t]; abel
          rw [hwT, ← map_sub] at h2
          exact h2
        rw [rotAxisLinearIsometryEquiv_apply_of_inner_eq_zero he₃ hz_orth,
          inner_add_right, real_inner_smul_right, real_inner_smul_right, hFz, mul_zero,
          zero_add] at hFRz
        have hFcz : ⟪F, cross3 e₃ z⟫ = 0 := (mul_eq_zero.mp hFRz).resolve_left hsin
        let b₁ : EuclideanR3 := ‖z‖⁻¹ • z
        let b₂ : EuclideanR3 := cross3 e₃ b₁
        have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
        have hb1_n : ‖b₁‖ = 1 := by
          dsimp [b₁]
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hzn_pos.ne']
        have he3_b1 : ⟪e₃, b₁⟫ = 0 := by
          dsimp [b₁]; rw [real_inner_smul_right, hz_orth, mul_zero]
        have hfr : IsRightHandedFrame3 b₁ b₂ e₃ := by
          rw [isRightHandedFrame3_iff]
          refine ⟨hb1_n, ?_, ?_, ?_⟩
          · dsimp [b₂]; rw [norm_cross3_of_inner_eq_zero he3_b1, he₃, hb1_n, mul_one]
          · dsimp [b₂]; exact inner_cross3_self e₃ b₁
          · dsimp [b₂]
            rw [cross3_cross3_right, real_inner_self_eq_norm_sq, hb1_n, one_pow, one_smul,
              real_inner_comm, he3_b1, zero_smul, sub_zero]
        have hF_exp := hfr.eq_inner_smul_add F
        have hFb1 : ⟪b₁, F⟫ = 0 := by
          dsimp [b₁]; rw [real_inner_smul_left, real_inner_comm, hFz, mul_zero]
        have hFb2 : ⟪b₂, F⟫ = 0 := by
          dsimp [b₂, b₁]
          rw [cross3_smul_right, real_inner_smul_left, real_inner_comm, hFcz, mul_zero]
        have hFe3 : ⟪e₃, F⟫ = 0 := by rw [real_inner_comm]; exact hF_orth
        rw [hFb1, hFb2, hFe3] at hF_exp
        simpa using hF_exp
    have hM_x1 : M = screwMotion3 he₃ x₁ θ δ := by
      have hxF_eq : xF = x₁ + ⟪xF - x₁, e₃⟫ • e₃ := by
        have := sub_eq_zero.mp hF0; rw [← this]; abel
      apply AffineIsometryEquiv.ext
      intro q
      rw [hM_e3, screwMotion3_apply, screwMotion3_apply, hxF_eq]
      rw [show q - (x₁ + ⟪xF - x₁, e₃⟫ • e₃) = (q - x₁) - ⟪xF - x₁, e₃⟫ • e₃ by abel,
        map_sub, map_smul, rotAxisLinearIsometryEquiv_self]
      module
    exact ⟨he₃, x₁, θ, δ, hδ_eq ▸ hδ_pos, hM_x1, fun _ ↦ hM_x1⟩

end

end Papers.arxiv_2208_11242
