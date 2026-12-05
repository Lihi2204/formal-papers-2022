module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Petitjean, "Chirality in Affine
   Spaces and in Spacetime", arXiv:2203.04066 (v1), https://arxiv.org/abs/2203.04066. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2203_04066.DirectIsometry
public import Papers.arxiv_2203_04066.GalileanSpacetime
public import Papers.arxiv_2203_04066.RotatingCone
import TauCeti.Analysis.InnerProductSpace.Reflection

/-!
# Formalization Note Counterexamples for Sections 8–9

Formal counterexamples (proved under standard Lean axioms) exhibiting the local statement
discrepancies in Sections 8 and 9 ( and ) of Michel Petitjean,
*Chirality in Affine Spaces and in Spacetime* (`arXiv:2203.04066v1`), using the same canonical
`FullGalileanGroup`, `galK`, `galR`, `galB`, `galQ`, `galL`, `galT`, and `rotatingConeObject`
carriers as the repaired positive results in `GalileanSpacetime.lean` and `RotatingCone.lean`.

## Statement discrepancies witnessed (`main.tex`)

- `main.tex:401` ((a)): the set union $\mathcal{K} \cup \mathcal{R}$ is not
  multiplicatively closed (`not_mul_closed_galK_union_galR`, witnessed by `timeRev` and
  `halfTurnAbout diagAxisVec diagAxisVec_ne_zero`).
- `main.tex:427` ((a)): the set union $\mathcal{B} \cup \mathcal{Q}$ is not
  multiplicatively closed (`not_mul_closed_galB_union_galQ`, witnessed by a nonzero boost and
  `timeRev`).
- `main.tex:442` ( proof): conjugating a boost `boostOf v` by `timeRev` negates
  the velocity (`timeRev_conj_boostOf`, `timeRev_conj_boostOf_ne`), showing the missing temporal
  sign $\varepsilon$ in the paper's formula $q_\Omega b_v q_\Omega^{-1} = b_{\Omega v}$.
- `main.tex:484` ( proof): conjugating a translation `transOf s z` by `timeRev`
  negates the temporal offset (`timeRev_conj_transOf`, `timeRev_conj_transOf_ne`), showing the
  missing temporal sign $\varepsilon$ in
  $(q_\Omega \tau q_\Omega^{-1})(t, x) = (t + s, x + \Omega z)$.
- `main.tex:487` ( proof): $\mathcal{L}$ (`galL`) is not normal in $GAL(1,3)$
  (`not_normal_galL_in_fullGalileanGroup`, witnessed by conjugating `parityInv ∈ galL` by a
  nonzero spatial translation).
- `main.tex:514`: bare `PT` (`parityTimeInv`) is not a symmetry of the
  rotating homogeneous solid circular cone (`parityTimeInv_not_mem_symmetryGroup_rotatingCone`,
  witnessed on the axis at `(0, (h / 2) • u)` where the cone density drops from `ρ₀` to `0`, and
  `parityTimeInv_flips_cone_angularMomentum` /
  `parityTimeInv_not_mem_symmetryGroup_rotatingCone_of_angularMomentum` where `PT` reverses the
  axial angular momentum).
-/

public section

namespace Papers.arxiv_2203_04066

open InnerProductSpace

section SetUnionClosureCounterexamples

private lemma single_zero_one_ne_zero :
    EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ≠ 0 := by
  intro h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h
  simp at h0

/-- Counterexample to multiplicative closure of the set union $\mathcal{K} \cup \mathcal{R}$
((a)): the product of `timeRev ∈ galK` and
`halfTurnAbout diagAxisVec diagAxisVec_ne_zero ∈ galR` lies outside `galK ∪ galR`. -/
theorem not_mul_closed_galK_union_galR :
    ∃ g₁ ∈ (galK : Set FullGalileanGroup) ∪ (galR : Set FullGalileanGroup),
      ∃ g₂ ∈ (galK : Set FullGalileanGroup) ∪ (galR : Set FullGalileanGroup),
        g₁ * g₂ ∉ (galK : Set FullGalileanGroup) ∪ (galR : Set FullGalileanGroup) := by
  refine ⟨timeRev, Or.inl timeRev_mem_galK,
    halfTurnAbout diagAxisVec diagAxisVec_ne_zero,
    Or.inr (halfTurnAbout_mem_galR diagAxisVec diagAxisVec_ne_zero), ?_⟩
  set g : FullGalileanGroup := timeRev * halfTurnAbout diagAxisVec diagAxisVec_ne_zero
  rintro (hgK | hgR)
  · rcases (mem_galK_iff_components.mp hgK).1 with h1 | hneg
    · have hc := congrArg (fun A ↦ A coneSampleAxis) h1
      simp only [g, spatialLinear_mul, spatialLinear_timeRev, one_mul,
        spatialLinear_halfTurnAbout] at hc
      change -((ℝ ∙ diagAxisVec)ᗮ.reflection coneSampleAxis) = coneSampleAxis at hc
      rw [TauCeti.reflection_orthogonal_singleton_eq_self_of_inner_eq_zero
        inner_diagAxisVec_coneSampleAxis] at hc
      have h0 : coneSampleAxis + coneSampleAxis = 0 := neg_eq_iff_add_eq_zero.mp hc
      rw [← two_smul ℝ] at h0
      exact coneSampleAxis_ne_zero ((smul_eq_zero.mp h0).resolve_left (by norm_num))
    · have hd := congrArg (fun A ↦ A diagAxisVec) hneg
      simp only [g, spatialLinear_mul, spatialLinear_timeRev, one_mul,
        spatialLinear_halfTurnAbout] at hd
      change -((ℝ ∙ diagAxisVec)ᗮ.reflection diagAxisVec) = -diagAxisVec at hd
      rw [Submodule.reflection_orthogonalComplement_singleton_eq_neg, neg_neg] at hd
      have h0 : diagAxisVec + diagAxisVec = 0 := eq_neg_iff_add_eq_zero.mp hd
      rw [← two_smul ℝ] at h0
      exact diagAxisVec_ne_zero ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  · have ht := (mem_galR_iff.mp hgR).1
    simp [g] at ht
    norm_num at ht

/-- Counterexample to multiplicative closure of the set union $\mathcal{B} \cup \mathcal{Q}$
((a)): the product of a nonzero boost in `galB` and `timeRev ∈ galQ` lies
outside `galB ∪ galQ`. -/
theorem not_mul_closed_galB_union_galQ :
    ∃ g₁ ∈ (galB : Set FullGalileanGroup) ∪ (galQ : Set FullGalileanGroup),
      ∃ g₂ ∈ (galB : Set FullGalileanGroup) ∪ (galQ : Set FullGalileanGroup),
        g₁ * g₂ ∉ (galB : Set FullGalileanGroup) ∪ (galQ : Set FullGalileanGroup) := by
  let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  refine ⟨boostOf v, Or.inl (boostOf_mem_galB v),
    timeRev, Or.inr (galK_le_galQ timeRev_mem_galK), ?_⟩
  rintro (hgB | hgQ)
  · have ht := (mem_galB_iff.mp hgB).1
    simp at ht
    norm_num at ht
  · have hv := (mem_galQ_iff.mp hgQ).1
    simp only [boostVel_mul, boostVel_timeRev, map_zero, temporalSignVal_timeRev,
      boostVel_boostOf, zero_add, neg_one_smul, neg_eq_zero] at hv
    exact single_zero_one_ne_zero hv

end SetUnionClosureCounterexamples

section ConjugationAndNormalityCounterexamples

/-- Conjugating a boost `boostOf v` by time reversal `timeRev` negates the boost velocity. -/
theorem timeRev_conj_boostOf (v : EuclideanSpace ℝ (Fin 3)) :
    timeRev * boostOf v * timeRev⁻¹ = boostOf (-v) := by
  rw [galQ_conj_boostOf (galK_le_galQ timeRev_mem_galK) v]
  simp

/-- For any nonzero velocity `v`, conjugating `boostOf v` by `timeRev` does not equal
`boostOf v`. -/
theorem timeRev_conj_boostOf_ne {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    timeRev * boostOf v * timeRev⁻¹ ≠ boostOf v := by
  rw [timeRev_conj_boostOf]
  intro h
  have hneg := boostOf_injective h
  have h0 : v + v = 0 := eq_neg_iff_add_eq_zero.mp hneg.symm
  rw [← two_smul ℝ] at h0
  exact hv ((smul_eq_zero.mp h0).resolve_left (by norm_num))

/-- Concrete witness of `timeRev_conj_boostOf_ne` with nonzero `boostVel`. -/
theorem timeRev_conj_boostOf_sample_ne :
    boostVel (boostOf (EuclideanSpace.single 0 (1 : ℝ))) ≠ 0 ∧
      timeRev * boostOf (EuclideanSpace.single 0 (1 : ℝ)) * timeRev⁻¹ ≠
        boostOf (EuclideanSpace.single 0 (1 : ℝ)) :=
  ⟨by simp, timeRev_conj_boostOf_ne single_zero_one_ne_zero⟩

/-- Conjugating a spacetime translation `transOf s z` by time reversal `timeRev` negates the
temporal offset `s`. -/
theorem timeRev_conj_transOf (s : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    timeRev * transOf s z * timeRev⁻¹ = transOf (-s) z := by
  rw [galQ_conj_transOf (galK_le_galQ timeRev_mem_galK) s z]
  simp

/-- For any nonzero time offset `s`, conjugating `transOf s z` by `timeRev` does not equal
`transOf s z`. -/
theorem timeRev_conj_transOf_ne {s : ℝ} (hs : s ≠ 0) (z : EuclideanSpace ℝ (Fin 3)) :
    timeRev * transOf s z * timeRev⁻¹ ≠ transOf s z := by
  rw [timeRev_conj_transOf]
  intro h
  have h1 := (transOf_injective _ _ _ _ h).1
  exact hs (by linarith)

/-- Concrete witness of `timeRev_conj_transOf_ne` with nonzero time translation. -/
theorem timeRev_conj_transOf_sample_ne :
    timeRev * transOf 1 0 * timeRev⁻¹ ≠ transOf 1 0 :=
  timeRev_conj_transOf_ne one_ne_zero 0

/-- Spatial translation component of conjugating `parityInv` by a pure spatial translation
`transOf 0 z`. -/
theorem transSpace_transOf_conj_parityInv (z : EuclideanSpace ℝ (Fin 3)) :
    transSpace (transOf 0 z * parityInv * (transOf 0 z)⁻¹) = (2 : ℝ) • z := by
  simp [two_smul]

/-- Conjugating `parityInv ∈ galL` by a nonzero spatial translation `transOf 0 z` leaves
`galL`. -/
theorem transOf_conj_parityInv_not_mem_galL {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) :
    transOf 0 z * parityInv * (transOf 0 z)⁻¹ ∉ galL := by
  intro hmem
  have hz0 := (mem_galL_iff.mp hmem).2
  rw [transSpace_transOf_conj_parityInv] at hz0
  exact hz ((smul_eq_zero.mp hz0).resolve_left (by norm_num))

/-- Counterexample showing that `galL` is not a normal subgroup of `FullGalileanGroup`:
conjugating `parityInv ∈ galL` by a nonzero spatial translation yields an
element with nonzero spatial translation component, outside `galL`. -/
theorem not_normal_galL_in_fullGalileanGroup : ¬ galL.Normal := by
  intro hnorm
  have hmem := hnorm.conj_mem parityInv (galQ_le_galL (galK_le_galQ parityInv_mem_galK))
    (transOf 0 (EuclideanSpace.single 0 (1 : ℝ)))
  exact transOf_conj_parityInv_not_mem_galL single_zero_one_ne_zero hmem

end ConjugationAndNormalityCounterexamples

section RotatingConeCounterexamples

/-- Bare parity-time inversion `parityTimeInv` fails to preserve a non-degenerate solid cone:
the axial point `ConeProbe.mk (0, (h / 2) • u) 0 0` lies inside
`coneDomain u r h` (mass density `ρ₀`), while its image `(0, -((h / 2) • u))` violates the lower
axial bound `-(h / 4) ≤ z` (mass density `0`). -/
theorem parityTimeInv_not_mem_symmetryGroup_rotatingCone (ρ₀ ω r h : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (hρ : ρ₀ ≠ 0) (hr : 0 < r) (hh : 0 < h) (hu : ‖u‖ = 1) :
    parityTimeInv ∉ symmetryGroup FullGalileanGroup (rotatingConeObject ρ₀ ω r h u) := by
  intro hmem
  let c : ConeProbe := ⟨(0, (h / 2) • u), 0, 0⟩
  have heq := congrArg Prod.fst (mem_symmetryGroup_iff.mp hmem c)
  have hinner_pos : ⟪(h / 2) • u, u⟫_ℝ = h / 2 := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  have hmem_cone : (h / 2) • u ∈ coneDomain u r h := by
    rw [mem_coneDomain_iff, hinner_pos]
    refine ⟨by linarith, by linarith, ?_⟩
    rw [sub_self, norm_zero]
    exact mul_nonneg (div_nonneg hr.le hh.le) (by linarith)
  have hnot_mem_cone : -((h / 2) • u) ∉ coneDomain u r h := by
    rw [mem_coneDomain_iff]
    intro ⟨hlow, _, _⟩
    rw [inner_neg_left, hinner_pos] at hlow
    linarith
  have hpoint : (parityTimeInv • c).point = (0, -((h / 2) • u)) := by
    simp [c]
  simp only [rotatingConeObject_apply, hpoint] at heq
  rw [coneDensity_of_notMem hnot_mem_cone, coneDensity_of_mem hmem_cone] at heq
  exact hρ heq.symm

/-- Apex witness of `PT` non-invariance for the solid cone: at the cone apex
`ConeProbe.mk (0, (3 * h / 4) • u) 0 0` the radial bound vanishes, so `h > 0`, `‖u‖ = 1`, and
`ρ₀ ≠ 0` already suffice to refute `parityTimeInv` invariance. -/
theorem parityTimeInv_not_mem_symmetryGroup_rotatingCone_apex (ρ₀ ω r h : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (hρ : ρ₀ ≠ 0) (hh : 0 < h) (hu : ‖u‖ = 1) :
    parityTimeInv ∉ symmetryGroup FullGalileanGroup (rotatingConeObject ρ₀ ω r h u) := by
  intro hmem
  let c : ConeProbe := ⟨(0, (3 * h / 4) • u), 0, 0⟩
  have heq := congrArg Prod.fst (mem_symmetryGroup_iff.mp hmem c)
  have hinner_pos : ⟪(3 * h / 4) • u, u⟫_ℝ = 3 * h / 4 := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  have hmem_cone : (3 * h / 4) • u ∈ coneDomain u r h := by
    rw [mem_coneDomain_iff, hinner_pos]
    refine ⟨by linarith, le_rfl, ?_⟩
    rw [sub_self, norm_zero, sub_self, mul_zero]
  have hnot_mem_cone : -((3 * h / 4) • u) ∉ coneDomain u r h := by
    rw [mem_coneDomain_iff]
    intro ⟨hlow, _, _⟩
    rw [inner_neg_left, hinner_pos] at hlow
    linarith
  have hpoint : (parityTimeInv • c).point = (0, -((3 * h / 4) • u)) := by
    simp [c]
  simp only [rotatingConeObject_apply, hpoint] at heq
  rw [coneDensity_of_notMem hnot_mem_cone, coneDensity_of_mem hmem_cone] at heq
  exact hρ heq.symm

/-- Bare parity-time inversion `parityTimeInv` reverses the axial angular-momentum component
of `rotatingConeObject`. -/
theorem parityTimeInv_flips_cone_angularMomentum (ρ₀ ω r h : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (c : ConeProbe) :
    (rotatingConeObject ρ₀ ω r h u (parityTimeInv • c)).2.2 =
      -(rotatingConeObject ρ₀ ω r h u c).2.2 := by
  simp only [rotatingConeObject_apply, ConeProbe.smul_axialVec,
    temporalSignVal_parityTimeInv, spatialDetHom_parityTimeInv, spatialLinear_parityTimeInv,
    Units.val_neg, Units.val_one]
  norm_num

/-- When the cone is genuinely rotating (`ω ≠ 0` and `u ≠ 0`), bare `parityTimeInv` also fails
to preserve `rotatingConeObject` on the axial angular-momentum component alone. -/
theorem parityTimeInv_not_mem_symmetryGroup_rotatingCone_of_angularMomentum (ρ₀ ω r h : ℝ)
    {u : EuclideanSpace ℝ (Fin 3)} (hω : ω ≠ 0) (hu : u ≠ 0) :
    parityTimeInv ∉ symmetryGroup FullGalileanGroup (rotatingConeObject ρ₀ ω r h u) := by
  intro hmem
  let c : ConeProbe := ⟨(0, 0), 0, u⟩
  have heq := congrArg (fun x ↦ x.2.2) (mem_symmetryGroup_iff.mp hmem c)
  rw [parityTimeInv_flips_cone_angularMomentum] at heq
  simp only [rotatingConeObject_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, c] at heq
  have hmul : ω * ‖u‖ ^ 2 ≠ 0 := mul_ne_zero hω (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))
  have hval : ω * ‖u‖ ^ 2 = 0 := by linarith
  exact hmul hval

/-- Concrete sample witness of `parityTimeInv_not_mem_symmetryGroup_rotatingCone` for the
canonical unit rotating cone (`ρ₀ = ω = r = h = 1`, `u = coneSampleAxis`). -/
theorem parityTimeInv_not_mem_symmetryGroup_rotatingCone_sample :
    parityTimeInv ∉ symmetryGroup FullGalileanGroup (rotatingConeObject 1 1 1 1 coneSampleAxis) :=
  parityTimeInv_not_mem_symmetryGroup_rotatingCone 1 1 1 1 coneSampleAxis
    one_ne_zero one_pos one_pos norm_coneSampleAxis

end RotatingConeCounterexamples

end Papers.arxiv_2203_04066
