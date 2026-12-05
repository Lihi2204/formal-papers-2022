module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Lamiaux, Axel Ljungström, Anders
   Mörtberg, "Computing Cohomology Rings in Cubical Agda", arXiv:2212.04182 (v1),
   https://arxiv.org/abs/2212.04182, DOI: https://doi.org/10.1145/3573105.3575677. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Cohomology.ModTwoRing
public import PaperLib.Topology.Surface.KleinBottle.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2212_04182.KleinWedgeIntegral

import PaperLib.AlgebraicTopology.Cohomology.ProjectiveSpaceRing
import PaperLib.AlgebraicTopology.Singular.WangSequence.Betti
import PaperLib.AlgebraicTopology.Singular.WangSequence.Symmetry
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicTopology.Cohomology.Excision
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.Singular.MappingTorus.Wang

/-!
# Klein Bottle Mod-`2` Cohomology Groups and Cup Relations (`arXiv:2212.04182v1`, Section 5.3)

Formalizes the mod-`2` cohomology groups (`Table 3`) and cup-product generator relations
`\eqref{cupIds1}` on the Klein bottle `K²` from Section 5.3 of Lamiaux, Ljungström, and Mörtberg,
*"Computing Cohomology Rings in Cubical Agda"* (`arXiv:2212.04182v1`):

1. Pinch map `q₁ : K² → ℝP²` collapsing the non-orientable half-cylinder to a point and pullback
   generators `u₁ = q₁*(α_ℝP²)`, `u₂ = τ*(u₁)` along horizontal reflection.
2. Open-cover vanishing `u₁ ⌣ u₂ = u₂ ⌣ u₁ = 0` via nullhomotopy of `q₁|_{W₁}` and
   non-vanishing `u₁ ⌣ u₁ ≠ 0` via homeomorphism `U_K ≃ₜ U_R` and relative excision
   `H²(K², W₁) ≃ H²(ℝP², K_Rᶜ)`, together with `u₂ ⌣ u₂ = u₁ ⌣ u₁`.
3. Generators `α₁ = u₁`, `β₁ = u₁ + u₂`, `γ₁ = α₁ ⌣ α₁` satisfying `\eqref{cupIds1}`
   (`α₁² = α₁ ⌣ β₁ = β₁ ⌣ α₁ = γ₁` and `β₁² = 0`) and Table 3 mod-`2` groups.
-/

public section

namespace Papers.arxiv_2212_04182

noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Abelian Limits MonoidalCategory TauCeti
  Topology

/-! ### Mod-`2` cohomology & cup relations `\eqref{cupIds1}` on `KleinBottle` -/

section KleinBottleModTwo

private abbrev m2 : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)
private abbrev kPhi : Circle ≃ₜ Circle := circleInvHomeomorph

private lemma circleInv_zpow_re (n : ℤ) (z : Circle) :
    (((kPhi ^ n) z : Circle) : ℂ).re = (z : ℂ).re := by
  rw [circleInv_zpow_coe]; split_ifs <;> simp

private lemma kPhi_re (z : Circle) : (kPhi z : ℂ).re = (z : ℂ).re := by
  simp [circleInvHomeomorph_apply]

private lemma kPhi_im (z : Circle) : (kPhi z : ℂ).im = -(z : ℂ).im := by
  simp [circleInvHomeomorph_apply]

private def kbRe : C(KleinBottle, ℝ) where
  toFun := MappingTorus.lift kPhi (fun p : Circle × ℝ ↦ (p.1 : ℂ).re)
    (fun n z _ ↦ circleInv_zpow_re n z)
  continuous_toFun := MappingTorus.continuous_lift kPhi (fun n z _ ↦ circleInv_zpow_re n z)
    ((Complex.continuous_re.comp continuous_subtype_val).comp continuous_fst)

@[simp] private lemma kbRe_mk (z : Circle) (t : ℝ) :
    kbRe (MappingTorus.mk kPhi z t) = (z : ℂ).re :=
  MappingTorus.lift_mk kPhi _ _ z t

@[simp] private lemma kbRe_horizontalReflect (p : KleinBottle) :
    kbRe (KleinBottle.horizontalReflect p) = -kbRe p := by
  obtain ⟨⟨z, t⟩, rfl⟩ := MappingTorus.mk_surjective kPhi p
  rw [KleinBottle.horizontalReflect_apply_mk, kbRe_mk, kbRe_mk]
  simp

private lemma mem_circle_iff (z : ℂ) :
    z ∈ Submonoid.unitSphere ℂ ↔ z.re ^ 2 + z.im ^ 2 = 1 := by
  change z ∈ Metric.sphere (0 : ℂ) 1 ↔ _
  rw [mem_sphere_zero_iff_norm, Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply, sq, sq]

private lemma circle_re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 :=
  (mem_circle_iff (z : ℂ)).1 z.2

private lemma norm_fin3_eq_one_iff (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ = 1 ↔ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]; simp [Fin.sum_univ_three, sq_abs]

private abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private def e2SpherePt : S2 :=
  ⟨!₂[0, 0, 1], mem_sphere_zero_iff_norm.2 ((norm_fin3_eq_one_iff !₂[0, 0, 1]).2 (by norm_num))⟩
private def rp2ConstPt : RealProjectiveSpace 2 := RealProjectiveSpace.mk 2 e2SpherePt

private lemma kbPinchSphere_norm (z : Circle) (t : ℝ) :
    ‖!₂[(z : ℂ).re * Real.cos (Real.pi * t),
        (z : ℂ).re * Real.sin (Real.pi * t), (z : ℂ).im]‖ = 1 := by
  rw [norm_fin3_eq_one_iff]; dsimp
  calc _ = (z : ℂ).re ^ 2 * (Real.cos (Real.pi * t) ^ 2 + Real.sin (Real.pi * t) ^ 2) +
        (z : ℂ).im ^ 2 := by ring
    _ = 1 := by rw [Real.cos_sq_add_sin_sq, mul_one, circle_re_sq_add_im_sq]

private def kbPinchCyl (p : Circle × ℝ) : RealProjectiveSpace 2 :=
  if 0 ≤ (p.1 : ℂ).re then RealProjectiveSpace.mk 2 ⟨!₂[(p.1 : ℂ).re * Real.cos (Real.pi * p.2),
    (p.1 : ℂ).re * Real.sin (Real.pi * p.2), (p.1 : ℂ).im],
    mem_sphere_zero_iff_norm.2 (kbPinchSphere_norm p.1 p.2)⟩ else rp2ConstPt

private lemma continuous_kbPinchCyl : Continuous kbPinchCyl := by
  have hc1 : Continuous (fun p : Circle × ℝ ↦ RealProjectiveSpace.mk 2
      ⟨!₂[(p.1 : ℂ).re * Real.cos (Real.pi * p.2), (p.1 : ℂ).re * Real.sin (Real.pi * p.2),
        (p.1 : ℂ).im], mem_sphere_zero_iff_norm.2 (kbPinchSphere_norm p.1 p.2)⟩) := by
    refine (RealProjectiveSpace.continuous_mk 2).comp (Continuous.subtype_mk
      ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)) _)
    fin_cases i
    · exact ((Complex.continuous_re.comp continuous_subtype_val).comp continuous_fst).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_snd))
    · exact ((Complex.continuous_re.comp continuous_subtype_val).comp continuous_fst).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_snd))
    · exact (Complex.continuous_im.comp continuous_subtype_val).comp continuous_fst
  refine continuous_if_le continuous_const
    ((Complex.continuous_re.comp continuous_subtype_val).comp continuous_fst)
    hc1.continuousOn continuousOn_const fun ⟨z, t⟩ hz ↦ ?_
  have hre : (z : ℂ).re = 0 := hz.symm
  have hsq := circle_re_sq_add_im_sq z; rw [hre, zero_pow (by decide), zero_add] at hsq
  rcases sq_eq_one_iff.1 hsq with him | him
  · congr 1; apply Subtype.ext; ext i; fin_cases i <;> simp [e2SpherePt, hre, him]
  · change RealProjectiveSpace.mk 2 _ = RealProjectiveSpace.mk 2 e2SpherePt
    rw [RealProjectiveSpace.mk_eq_mk_iff]; right; apply Subtype.ext; ext i
    fin_cases i <;> simp [e2SpherePt, hre, him]

private lemma kbPinchCyl_step (z : Circle) (t : ℝ) :
    kbPinchCyl (kPhi z, t + 1) = kbPinchCyl (z, t) := by
  by_cases hz : 0 ≤ (z : ℂ).re
  · have hz' : 0 ≤ (kPhi z : ℂ).re := (kPhi_re z).symm ▸ hz
    dsimp [kbPinchCyl]; simp only [hz', hz, ↓reduceIte]; rw [RealProjectiveSpace.mk_eq_mk_iff]
    right; apply Subtype.ext; ext i; fin_cases i <;>
      simp [mul_add, Real.cos_add_pi, Real.sin_add_pi]
  · have hz' : ¬ 0 ≤ (kPhi z : ℂ).re := fun h ↦ hz ((kPhi_re z) ▸ h)
    dsimp [kbPinchCyl]; simp only [hz', hz, ↓reduceIte]

private lemma kbPinchCyl_inv (n : ℤ) (z : Circle) (t : ℝ) :
    kbPinchCyl ((kPhi ^ n) z, t + n) = kbPinchCyl (z, t) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
      rw [Int.cast_add, Int.cast_one, add_comm (k : ℤ) 1, zpow_add, zpow_one,
        Homeomorph.mul_apply, ← add_assoc, kbPinchCyl_step, ih]
  | pred k ih =>
      have hphi : (kPhi ^ (-↑k : ℤ)) z = kPhi ((kPhi ^ (-↑k - 1 : ℤ)) z) := by
        rw [show (-↑k - 1 : ℤ) = -1 + -↑k by ring, zpow_add, zpow_neg_one, Homeomorph.mul_apply]
        exact (kPhi.apply_symm_apply _).symm
      have ht : t + ((-↑k : ℤ) : ℝ) = t + ((-↑k - 1 : ℤ) : ℝ) + 1 := by push_cast; ring
      rw [hphi, ht, kbPinchCyl_step] at ih
      exact ih

private def kbPinchMap : C(KleinBottle, RealProjectiveSpace 2) where
  toFun := MappingTorus.lift kPhi kbPinchCyl kbPinchCyl_inv
  continuous_toFun := MappingTorus.continuous_lift kPhi kbPinchCyl_inv continuous_kbPinchCyl

@[simp] private lemma kbPinchMap_mk (z : Circle) (t : ℝ) :
    kbPinchMap (MappingTorus.mk kPhi z t) = kbPinchCyl (z, t) :=
  MappingTorus.lift_mk kPhi _ _ (z, t).1 (z, t).2

private def kbKK : Set KleinBottle := {p | 1 / 2 ≤ kbRe p}
private def kbCoverW1 : Set KleinBottle := kbKKᶜ
private def kbCoverW2 : Set KleinBottle := {p | -(1 / 2) < kbRe p}
private lemma isClosed_kbKK : IsClosed kbKK := isClosed_Ici.preimage kbRe.continuous
private lemma isOpen_kbCoverW1 : IsOpen kbCoverW1 := isClosed_kbKK.isOpen_compl
private lemma isOpen_kbCoverW2 : IsOpen kbCoverW2 := isOpen_Ioi.preimage kbRe.continuous
private lemma mem_kbCoverW1_iff {p : KleinBottle} : p ∈ kbCoverW1 ↔ kbRe p < 1 / 2 := by
  simp [kbCoverW1, kbKK]

private lemma kbCoverW1_union_W2 : kbCoverW1 ∪ kbCoverW2 = Set.univ := by
  ext p; simp only [Set.mem_union, mem_kbCoverW1_iff, Set.mem_univ, iff_true]
  rcases lt_or_ge (kbRe p) (1 / 2) with h | h
  · exact Or.inl h
  · exact Or.inr (by change _ < _; linarith)

private lemma kbCoverW2_eq_preimage : kbCoverW2 = KleinBottle.horizontalReflect ⁻¹' kbCoverW1 := by
  ext p; simp only [kbCoverW2, kbCoverW1, kbKK, Set.mem_preimage, Set.mem_compl_iff,
    Set.mem_ofPred_eq, not_le, kbRe_horizontalReflect]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma isOpenQuotientMap_restrict {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf_c : Continuous f) (hf_o : IsOpenMap f) (hf_s : Function.Surjective f)
    {U : Set B} (hUo : IsOpen U) :
    IsOpenQuotientMap (fun a : (f ⁻¹' U : Set A) ↦ (⟨f a.1, a.2⟩ : U)) := by
  refine ⟨fun ⟨b, hb⟩ ↦ by obtain ⟨a, rfl⟩ := hf_s b; exact ⟨⟨a, hb⟩, rfl⟩,
    (hf_c.comp continuous_subtype_val).subtype_mk _, fun V hV ↦ ?_⟩
  rw [(hUo.preimage hf_c).isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen] at hV
  rw [hUo.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen]
  have himg : Subtype.val '' ((fun a : (f ⁻¹' U : Set A) ↦ (⟨f a.1, a.2⟩ : U)) '' V) =
      f '' (Subtype.val '' V) ∩ U := by
    ext b; exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨⟨a.1, ⟨a, ha, rfl⟩, rfl⟩, a.2⟩,
      by rintro ⟨⟨a, ⟨a', ha', rfl⟩, rfl⟩, hbu⟩; exact ⟨⟨f a', hbu⟩, ⟨a', ha', rfl⟩, rfl⟩⟩
  rw [himg]; exact (hf_o _ hV).inter hUo

private lemma isQuotientMap_prodId {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {q : A → B} (hq : IsOpenQuotientMap q) :
    IsQuotientMap (Prod.map (id : unitInterval → unitInterval) q) :=
  IsOpenQuotientMap.isQuotientMap ⟨Function.surjective_id.prodMap hq.surjective,
    continuous_id.prodMap hq.continuous, IsOpenMap.id.prodMap hq.isOpenMap⟩

private def kbW1Proj : C(↥kbCoverW1, UnitAddCircle) :=
  ⟨fun p ↦ MappingTorus.proj kPhi p.1,
    (MappingTorus.continuous_proj kPhi).comp continuous_subtype_val⟩

private lemma neg_one_circleInv_zpow (n : ℤ) : (kPhi ^ n) (-1 : Circle) = (-1 : Circle) :=
  Subtype.ext (by rw [circleInv_zpow_coe]; split_ifs <;> simp)

private def kbW1Sec : C(UnitAddCircle, ↥kbCoverW1) where
  toFun := Quotient.lift (fun t : ℝ ↦ ⟨MappingTorus.mk kPhi (-1) t,
      mem_kbCoverW1_iff.2 (by rw [kbRe_mk]; norm_num)⟩)
      fun a b hab ↦ Subtype.ext <| by
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.leftRel_apply.1 hab)
    have hnb : b = a + n := by linarith [show (n : ℝ) = -a + b by simpa [zsmul_eq_mul] using hn]
    have hmk : MappingTorus.mk kPhi (-1) (a + n) = MappingTorus.mk kPhi (-1) a := by
      nth_rw 1 [← neg_one_circleInv_zpow n]; exact MappingTorus.mk_vadd kPhi n (-1) a
    exact hmk.symm.trans (by rw [hnb])
  continuous_toFun := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 <|
    ((MappingTorus.continuous_mk kPhi).comp (continuous_const.prodMk continuous_id)).subtype_mk _

private lemma kbW1Sec_coe (t : ℝ) :
    (kbW1Sec (t : UnitAddCircle)).1 = MappingTorus.mk kPhi (-1) t :=
  rfl

private lemma kbW1_sec_proj_homotopy :
    Nonempty ((kbW1Sec.comp kbW1Proj).Homotopy (ContinuousMap.id ↥kbCoverW1)) := by
  let Cyl : Set (Circle × ℝ) := (fun p : Circle × ℝ ↦ MappingTorus.mk kPhi p.1 p.2) ⁻¹' kbCoverW1
  let c (r : unitInterval) (p : Cyl) : ℂ := (r : ℝ) * (p.1.1 : ℂ) + (1 - (r : ℝ)) * (-1 : ℂ)
  have hCyl_re (p : Cyl) : (p.1.1 : ℂ).re < 1 / 2 := by
    have := mem_kbCoverW1_iff.1 p.2; rw [kbRe_mk] at this; exact this
  have hc_ne (r : unitInterval) (p : Cyl) : c r p ≠ 0 := fun h0 ↦ by
    by_cases hr0 : (r : ℝ) = 0; · simp [c, hr0] at h0
    have hrpos := lt_of_le_of_ne r.2.1 (Ne.symm hr0)
    have him : (p.1.1 : ℂ).im = 0 :=
      (mul_eq_zero.1 (by simpa [c] using congrArg Complex.im h0)).resolve_left hrpos.ne'
    have hre : (p.1.1 : ℂ).re = -1 := (sq_eq_one_iff.1 (by
      simpa [him] using circle_re_sq_add_im_sq p.1.1)).resolve_left fun h ↦ by linarith [hCyl_re p]
    have hre0 := congrArg Complex.re h0; simp [c, hre] at hre0; linarith [r.2.2]
  let circHom (r : unitInterval) (p : Cyl) : Circle := ⟨c r p / ‖c r p‖,
    (mem_circle_iff _).2 (by
      have hn : ‖c r p / (‖c r p‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, norm_norm,
          div_self (norm_ne_zero_iff.2 (hc_ne r p))]
      have hsq : (c r p / (‖c r p‖ : ℂ)).re ^ 2 + (c r p / (‖c r p‖ : ℂ)).im ^ 2 =
          ‖c r p / (‖c r p‖ : ℂ)‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      rw [hsq, hn, one_pow])⟩
  have hcirc_re (r : unitInterval) (p : Cyl) : (circHom r p : ℂ).re < 1 / 2 := by
    have hre_eq : (circHom r p : ℂ).re = (c r p).re / ‖c r p‖ := by
      dsimp [circHom]; rw [Complex.div_ofReal_re]
    rw [hre_eq, div_lt_iff₀ (norm_pos_iff.2 (hc_ne r p))]
    rcases le_or_gt (c r p).re 0 with hle | hgt
    · linarith [norm_pos_iff.2 (hc_ne r p)]
    have hcre : (c r p).re = (r : ℝ) * (p.1.1 : ℂ).re - (1 - (r : ℝ)) := by simp [c]; ring
    have hcim : (c r p).im = (r : ℝ) * (p.1.1 : ℂ).im := by simp [c]
    have hrx : 0 < (r : ℝ) * (p.1.1 : ℂ).re := by linarith [r.2.2]
    have hr_pos : 0 < (r : ℝ) := lt_of_le_of_ne r.2.1 fun h ↦ by rw [← h] at hrx; linarith
    have hx_pos : 0 < (p.1.1 : ℂ).re := by nlinarith
    have hx2 : (p.1.1 : ℂ).re ^ 2 < 1 / 4 := by nlinarith [hCyl_re p]
    have hc_le : (c r p).re ^ 2 ≤ ((r : ℝ) * (p.1.1 : ℂ).re) ^ 2 :=
      pow_le_pow_left₀ hgt.le (by linarith [r.2.2]) 2
    have him_sq : (c r p).im ^ 2 = (r : ℝ) ^ 2 * (1 - (p.1.1 : ℂ).re ^ 2) := by
      rw [hcim, mul_pow, show (p.1.1 : ℂ).im ^ 2 = 1 - (p.1.1 : ℂ).re ^ 2 by
        linarith [circle_re_sq_add_im_sq p.1.1]]
    have h3 : 3 * ((r : ℝ) ^ 2 * (p.1.1 : ℂ).re ^ 2) < (c r p).im ^ 2 := by
      rw [him_sq, ← mul_assoc, mul_comm 3, mul_assoc]
      exact mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos hr_pos)
    have hnorm_sq : ‖c r p‖ ^ 2 = (c r p).re ^ 2 + (c r p).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    have h4 : (2 * (c r p).re) ^ 2 < ‖c r p‖ ^ 2 := by
      rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]; rw [mul_pow] at hc_le; linarith
    linarith [lt_of_pow_lt_pow_left₀ 2 (norm_nonneg (c r p)) h4]
  let qW1 : C(Cyl, ↥kbCoverW1) :=
    ⟨fun p ↦ ⟨MappingTorus.mk kPhi p.1.1 p.1.2, p.2⟩,
      ((MappingTorus.continuous_mk kPhi).comp continuous_subtype_val).subtype_mk _⟩
  let prodQW1 : C(unitInterval × Cyl, unitInterval × ↥kbCoverW1) :=
    (ContinuousMap.id unitInterval).prodMap qW1
  have hprod_q : IsQuotientMap prodQW1 :=
    isQuotientMap_prodId (isOpenQuotientMap_restrict (MappingTorus.continuous_mk kPhi)
      (MappingTorus.isOpenMap_mk kPhi) (MappingTorus.mk_surjective kPhi) isOpen_kbCoverW1)
  let hCyl : unitInterval × Cyl → ↥kbCoverW1 := fun q ↦
    ⟨MappingTorus.mk kPhi (circHom q.1 q.2) q.2.1.2,
      mem_kbCoverW1_iff.2 (by rw [kbRe_mk]; exact hcirc_re q.1 q.2)⟩
  have hCyl_cont : Continuous hCyl := by
    have hr_c : Continuous (fun q : unitInterval × Cyl ↦ (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hCyl_val : Continuous (fun q : unitInterval × Cyl ↦ q.2.1) :=
      (continuous_subtype_val : Continuous (fun x : Cyl ↦ x.1)).comp continuous_snd
    have hCyl_fst : Continuous (fun q : unitInterval × Cyl ↦ (q.2.1.1 : ℂ)) :=
      (continuous_subtype_val : Continuous (fun z : Circle ↦ (z : ℂ))).comp
        (continuous_fst.comp hCyl_val)
    have hCyl_snd : Continuous (fun q : unitInterval × Cyl ↦ q.2.1.2) :=
      continuous_snd.comp hCyl_val
    have h1r_c : Continuous (fun q : unitInterval × Cyl ↦ (1 : ℂ) - ((q.1 : ℝ) : ℂ)) :=
      continuous_const.sub (Complex.continuous_ofReal.comp hr_c)
    have hc_c : Continuous (fun q : unitInterval × Cyl ↦ c q.1 q.2) :=
      ((Complex.continuous_ofReal.comp hr_c).mul hCyl_fst).add
        (h1r_c.mul (continuous_const : Continuous fun _ : unitInterval × Cyl ↦ (-1 : ℂ)))
    exact ((MappingTorus.continuous_mk kPhi).comp ((Continuous.subtype_mk (hc_c.div
      (Complex.continuous_ofReal.comp hc_c.norm) fun q ↦
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hc_ne q.1 q.2))) _).prodMk
      hCyl_snd)).subtype_mk _
  let hCyl_cm : C(unitInterval × Cyl, ↥kbCoverW1) := ⟨hCyl, hCyl_cont⟩
  have hker : Function.FactorsThrough hCyl_cm prodQW1 := by
    rintro ⟨r₁, ⟨⟨z₁, t₁⟩, h₁⟩⟩ ⟨r₂, ⟨⟨z₂, t₂⟩, h₂⟩⟩ hab
    have hr : r₁ = r₂ := congrArg Prod.fst hab; subst hr
    obtain ⟨n, hn1, hn2⟩ := (MappingTorus.mk_eq_iff kPhi).1 (congrArg (fun p ↦ p.2.1) hab)
    dsimp only at hn1 hn2
    have hz1 : (z₁ : ℂ) = ((kPhi ^ n) z₂ : ℂ) := congrArg Subtype.val hn1.symm
    have hz_circ : circHom r₁ ⟨(z₁, t₁), h₁⟩ = (kPhi ^ n) (circHom r₁ ⟨(z₂, t₂), h₂⟩) := by
      apply Subtype.ext
      rw [circleInv_zpow_coe]; split_ifs with hn
      · dsimp [circHom, c]; rw [hz1, circleInv_zpow_coe]; simp only [hn, ↓reduceIte]
      · dsimp [circHom, c]; rw [hz1, circleInv_zpow_coe]; simp only [hn, ↓reduceIte]
        have hconj : star ((r₁ : ℂ) * (z₂ : ℂ) + (1 - (r₁ : ℂ)) * (-1 : ℂ)) =
            (r₁ : ℂ) * star (z₂ : ℂ) + (1 - (r₁ : ℂ)) * (-1 : ℂ) := by
          simp [Complex.conj_ofReal]
        have hnorm : ‖(r₁ : ℝ) * star (z₂ : ℂ) + (1 - (r₁ : ℝ)) * (-1 : ℂ)‖ =
            ‖(r₁ : ℝ) * (z₂ : ℂ) + (1 - (r₁ : ℝ)) * (-1 : ℂ)‖ := by
          rw [← Complex.norm_conj]; congr 1; simp
        rw [map_div₀, Complex.conj_ofReal, hnorm, ← Complex.star_def, hconj]
    apply Subtype.ext
    change MappingTorus.mk kPhi (circHom r₁ ⟨(z₁, t₁), h₁⟩) t₁ =
      MappingTorus.mk kPhi (circHom r₁ ⟨(z₂, t₂), h₂⟩) t₂
    rw [hz_circ, ← hn2]
    exact MappingTorus.mk_vadd kPhi n (circHom r₁ ⟨(z₂, t₂), h₂⟩) t₂
  let Hcm : C(unitInterval × ↥kbCoverW1, ↥kbCoverW1) := hprod_q.lift hCyl_cm hker
  have hH_lift (r : unitInterval) (p : Cyl) :
      Hcm (r, ⟨MappingTorus.mk kPhi p.1.1 p.1.2, p.2⟩) = hCyl (r, p) :=
    ContinuousMap.congr_fun (hprod_q.lift_comp hCyl_cm hker) (r, p)
  exact ⟨{
    toFun := Hcm
    continuous_toFun := Hcm.continuous
    map_zero_left := fun ⟨p, hp⟩ ↦ by
      obtain ⟨⟨z, t⟩, rfl⟩ := MappingTorus.mk_surjective kPhi p
      rw [hH_lift 0 ⟨(z, t), hp⟩]; apply Subtype.ext
      have h0 : circHom 0 ⟨(z, t), hp⟩ = -1 := Subtype.ext (by simp [circHom, c])
      change MappingTorus.mk kPhi _ t =
        (kbW1Sec (MappingTorus.proj kPhi (MappingTorus.mk kPhi z t))).1
      rw [h0, MappingTorus.proj_mk, kbW1Sec_coe]
    map_one_left := fun ⟨p, hp⟩ ↦ by
      obtain ⟨⟨z, t⟩, rfl⟩ := MappingTorus.mk_surjective kPhi p
      rw [hH_lift 1 ⟨(z, t), hp⟩]; apply Subtype.ext
      have h1 : circHom 1 ⟨(z, t), hp⟩ = z := Subtype.ext (by simp [circHom, c])
      change MappingTorus.mk kPhi _ t = MappingTorus.mk kPhi z t; rw [h1] }⟩

private lemma kbPinchMap_restrict_W1_nullhomotopic :
    (TopCat.ofHom (ContinuousMap.subtypeVal kbCoverW1) ≫
      TopCat.ofHom kbPinchMap).hom.Nullhomotopic := by
  obtain ⟨H⟩ := kbW1_sec_proj_homotopy
  refine ⟨rp2ConstPt, ⟨ContinuousMap.Homotopy.symm {
    toFun := fun q ↦ kbPinchMap (H q).1
    continuous_toFun := kbPinchMap.continuous.comp (continuous_subtype_val.comp H.continuous)
    map_zero_left := fun p ↦ by
      change kbPinchMap (H (0, p)).1 = rp2ConstPt; rw [H.apply_zero, ContinuousMap.comp_apply]
      obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (kbW1Proj p)
      rw [← ht, kbW1Sec_coe, kbPinchMap_mk]; dsimp [kbPinchCyl]; norm_num
    map_one_left := fun p ↦ by change kbPinchMap (H (1, p)).1 = _; rw [H.apply_one]; rfl }⟩⟩

private def kbU1 : (TopCat.of KleinBottle).modTwoCohomology 1 :=
  TopCat.singularCohomologyMap (TopCat.ofHom kbPinchMap) 1 realProjectivePlaneModTwoGen

private def kbU2 : (TopCat.of KleinBottle).modTwoCohomology 1 :=
  TopCat.singularCohomologyMap
    (TopCat.ofHom ⟨KleinBottle.horizontalReflect, KleinBottle.horizontalReflect.continuous⟩) 1 kbU1

private lemma kbU1_restrict_W1_eq_zero :
    TopCat.singularCohomologyMap (R := m2) (k := ZMod 2) (M := m2)
      (TopPair.ofSubset (X := TopCat.of KleinBottle) kbCoverW1).map 1 kbU1 = 0 := by
  have hcomp : TopCat.singularCohomologyMap (R := m2) (k := ZMod 2) (M := m2)
      (TopPair.ofSubset (X := TopCat.of KleinBottle) kbCoverW1).map 1 kbU1 =
      TopCat.singularCohomologyMap (R := m2) (k := ZMod 2) (M := m2)
        (TopCat.ofHom (ContinuousMap.subtypeVal kbCoverW1) ≫ TopCat.ofHom kbPinchMap) 1
        realProjectivePlaneModTwoGen := by
    rw [kbU1, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]; rfl
  rw [hcomp, ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_eq_zero_of_nullhomotopic
    (R := m2) (k := ZMod 2) (M := m2) kbPinchMap_restrict_W1_nullhomotopic (by decide))
    realProjectivePlaneModTwoGen]; rfl

private lemma kbU2_restrict_W2_eq_zero :
    TopCat.singularCohomologyMap (R := m2) (k := ZMod 2) (M := m2)
      (TopPair.ofSubset (X := TopCat.of KleinBottle) kbCoverW2).map 1 kbU2 = 0 := by
  let τ : TopCat.of KleinBottle ⟶ TopCat.of KleinBottle :=
    TopCat.ofHom ⟨KleinBottle.horizontalReflect, KleinBottle.horizontalReflect.continuous⟩
  let τW : TopCat.of ↥kbCoverW2 ⟶ TopCat.of ↥kbCoverW1 :=
    TopCat.ofHom ⟨fun p ↦ ⟨τ p.1, (Set.ext_iff.1 kbCoverW2_eq_preimage p.1).1 p.2⟩,
      (τ.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let i₁ : TopCat.of ↥kbCoverW1 ⟶ TopCat.of KleinBottle :=
    TopCat.ofHom (ContinuousMap.subtypeVal kbCoverW1)
  let i₂ : TopCat.of ↥kbCoverW2 ⟶ TopCat.of KleinBottle :=
    TopCat.ofHom (ContinuousMap.subtypeVal kbCoverW2)
  have hcomm : i₂ ≫ τ = τW ≫ i₁ := by ext p; rfl
  have h1 : TopCat.singularCohomologyMap (R := m2) (k := ZMod 2) (M := m2) i₁ 1 kbU1 = 0 :=
    kbU1_restrict_W1_eq_zero
  have hL : TopCat.singularCohomologyMap (R := m2) (k := ZMod 2) (M := m2) i₂ 1 kbU2 =
      TopCat.singularCohomologyMap (R := m2) (k := ZMod 2) (M := m2) (i₂ ≫ τ) 1 kbU1 := by
    rw [TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]; rfl
  have hR : TopCat.singularCohomologyMap (R := m2) (k := ZMod 2) (M := m2) τW 1
      (TopCat.singularCohomologyMap (R := m2) (k := ZMod 2) (M := m2) i₁ 1 kbU1) =
      TopCat.singularCohomologyMap (R := m2) (k := ZMod 2) (M := m2) (τW ≫ i₁) 1 kbU1 := by
    rw [TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
  exact show TopCat.singularCohomologyMap (R := m2) (k := ZMod 2) (M := m2) i₂ 1 kbU2 = 0 from by
    rw [hL, hcomm, ← hR, h1, map_zero]

private lemma kb_u1_cup_u2_eq_zero : cup11 (ZMod 2) (TopCat.of KleinBottle) kbU1 kbU2 = 0 :=
  TopCat.singularCup_eq_zero_of_isOpen_cover_restrict_eq_zero (ZMod 2) (λ_ m2).inv (λ_ m2).hom
    isOpen_kbCoverW1 isOpen_kbCoverW2 kbCoverW1_union_W2 1 1 2 rfl
    kbU1_restrict_W1_eq_zero kbU2_restrict_W2_eq_zero

private lemma kb_u2_cup_u1_eq_zero : cup11 (ZMod 2) (TopCat.of KleinBottle) kbU2 kbU1 = 0 :=
  TopCat.singularCup_eq_zero_of_isOpen_cover_restrict_eq_zero (ZMod 2) (λ_ m2).inv (λ_ m2).hom
    isOpen_kbCoverW2 isOpen_kbCoverW1 (Set.union_comm _ _ ▸ kbCoverW1_union_W2) 1 1 2 rfl
    kbU2_restrict_W2_eq_zero kbU1_restrict_W1_eq_zero

private def rp2ZSq : C(RealProjectiveSpace 2, ℝ) where
  toFun := RealProjectiveSpace.lift 2 (fun v : S2 ↦ (v.1 2) ^ 2) (fun _ ↦ by simp)
  continuous_toFun := (RealProjectiveSpace.isQuotientMap_mk 2).continuous_iff.2 <| by
    have hcomp : RealProjectiveSpace.lift 2 (fun v : S2 ↦ (v.1 2) ^ 2) (fun _ ↦ by simp) ∘
        RealProjectiveSpace.mk 2 = fun v : S2 ↦ (v.1 2) ^ 2 :=
      funext fun v ↦ RealProjectiveSpace.lift_mk 2 _ _ v
    rw [hcomp]
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp continuous_subtype_val).pow 2

@[simp] private lemma rp2ZSq_mk (v : S2) : rp2ZSq (RealProjectiveSpace.mk 2 v) = (v.1 2) ^ 2 := by
  dsimp [rp2ZSq]; exact RealProjectiveSpace.lift_mk 2 _ _ v

private lemma rp2ZSq_kbPinchMap_of_nonpos {p : KleinBottle} (hp : kbRe p ≤ 0) :
    rp2ZSq (kbPinchMap p) = 1 := by
  obtain ⟨⟨z, t⟩, rfl⟩ := MappingTorus.mk_surjective kPhi p
  rw [kbRe_mk] at hp; rw [kbPinchMap_mk]; dsimp [kbPinchCyl]; split_ifs with hz
  · have hre : (z : ℂ).re = 0 := le_antisymm hp hz
    have hsq := circle_re_sq_add_im_sq z; rw [hre, zero_pow (by decide), zero_add] at hsq
    simp [hsq]
  · simp [rp2ConstPt, e2SpherePt]

private lemma rp2ZSq_kbPinchMap_of_nonneg {p : KleinBottle} (hp : 0 ≤ kbRe p) :
    rp2ZSq (kbPinchMap p) = 1 - kbRe p ^ 2 := by
  obtain ⟨⟨z, t⟩, rfl⟩ := MappingTorus.mk_surjective kPhi p
  rw [kbRe_mk] at hp ⊢; rw [kbPinchMap_mk]; dsimp [kbPinchCyl]
  rw [ite_eq_left_iff.2 fun h ↦ absurd hp h, rp2ZSq_mk]; dsimp
  linarith [circle_re_sq_add_im_sq z]

private lemma kbPinch_mem_compl_iff (p : KleinBottle) :
    p ∈ kbCoverW1 ↔ 3 / 4 < rp2ZSq (kbPinchMap p) := by
  rcases le_or_gt (kbRe p) 0 with hle | hgt
  · exact iff_of_true (mem_kbCoverW1_iff.2 (by linarith))
      (by rw [rp2ZSq_kbPinchMap_of_nonpos hle]; norm_num)
  · rw [mem_kbCoverW1_iff, rp2ZSq_kbPinchMap_of_nonneg hgt.le]
    have hlt : kbRe p ^ 2 < (1 / 2 : ℝ) ^ 2 ↔ kbRe p < 1 / 2 := by
      rw [sq_lt_sq, abs_of_pos hgt, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact ⟨fun h ↦ by linarith [hlt.2 h], fun h ↦ hlt.1 (by linarith)⟩

private lemma kbPinch_mem_UR_iff (p : KleinBottle) : 0 < kbRe p ↔ rp2ZSq (kbPinchMap p) < 1 := by
  rcases le_or_gt (kbRe p) 0 with hle | hgt
  · exact iff_of_false (not_lt.2 hle) (by rw [rp2ZSq_kbPinchMap_of_nonpos hle]; norm_num)
  · rw [rp2ZSq_kbPinchMap_of_nonneg hgt.le]; exact iff_of_true hgt (by linarith [sq_pos_of_pos hgt])

private def kbUK : Set KleinBottle := {p | 0 < kbRe p}
private def rp2UR : Set (RealProjectiveSpace 2) := {q | rp2ZSq q < 1}
private def rp2KR : Set (RealProjectiveSpace 2) := {q | rp2ZSq q ≤ 3 / 4}

private lemma s2_sq_sum (v : S2) : (v.1 0) ^ 2 + (v.1 1) ^ 2 + (v.1 2) ^ 2 = 1 :=
  (norm_fin3_eq_one_iff v.1).1 (mem_sphere_zero_iff_norm.1 v.2)

private lemma continuous_s2_coord {U : Set S2} (k : Fin 3) : Continuous (fun v : U ↦ v.1.1 k) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k).comp
    (continuous_subtype_val.comp continuous_subtype_val)

private lemma exists_kbUK_homeomorph_rp2UR :
    ∃ e : ↥kbUK ≃ₜ ↥rp2UR, ∀ p : ↥kbUK, (e p).1 = kbPinchMap p.1 := by
  let S2U : Set S2 := RealProjectiveSpace.mk 2 ⁻¹' rp2UR
  have h1s (v : S2U) : 0 < 1 - (v.1.1 2) ^ 2 := by
    have h : rp2ZSq (RealProjectiveSpace.mk 2 v.1) < 1 := v.2; rw [rp2ZSq_mk] at h; linarith
  let rOf (v : S2U) : ℝ := Real.sqrt (1 - (v.1.1 2) ^ 2)
  have hr_pos (v : S2U) : 0 < rOf v := Real.sqrt_pos.2 (h1s v)
  have hr_sq (v : S2U) : rOf v ^ 2 = 1 - (v.1.1 2) ^ 2 := Real.sq_sqrt (h1s v).le
  let zCirc (v : S2U) : Circle := ⟨(rOf v : ℂ) + (v.1.1 2 : ℂ) * Complex.I,
    (mem_circle_iff _).2 (by simp [← sq, hr_sq v])⟩
  let uCirc (v : S2U) : Circle :=
    ⟨((v.1.1 0 / rOf v : ℝ) : ℂ) + ((v.1.1 1 / rOf v : ℝ) : ℂ) * Complex.I,
      (mem_circle_iff _).2 (by
        have hne := (hr_pos v).ne'; have := s2_sq_sum v.1; have := hr_sq v
        simpa using show (v.1.1 0 / rOf v) ^ 2 + (v.1.1 1 / rOf v) ^ 2 = 1 by
          field_simp; linarith)⟩
  let Φ : Circle ≃ₜ UnitAddCircle := (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
  let fS2U (v : S2U) : ↥kbUK := ⟨KleinBottle.torusDoubleCover (zCirc v, Φ (uCirc v)), by
    obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (Φ (uCirc v))
    rw [← hs, KleinBottle.torusDoubleCover_coe]; change 0 < kbRe _; rw [kbRe_mk]
    simpa [zCirc] using hr_pos v⟩
  have hf_c : Continuous fS2U := by
    have hr_c : Continuous rOf := (continuous_const.sub ((continuous_s2_coord 2).pow 2)).sqrt
    have hz_c : Continuous zCirc := Continuous.subtype_mk ((Complex.continuous_ofReal.comp hr_c).add
      ((Complex.continuous_ofReal.comp (continuous_s2_coord 2)).mul continuous_const)) _
    have hu_c : Continuous uCirc := Continuous.subtype_mk
      ((Complex.continuous_ofReal.comp ((continuous_s2_coord 0).div hr_c fun v ↦
        (hr_pos v).ne')).add ((Complex.continuous_ofReal.comp ((continuous_s2_coord 1).div hr_c
          fun v ↦ (hr_pos v).ne')).mul continuous_const)) _
    exact (KleinBottle.torusDoubleCover.continuous.comp
      (hz_c.prodMk (Φ.continuous.comp hu_c))).subtype_mk _
  have hΦ_exp (s : ℝ) : AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0) (s : UnitAddCircle) =
      Circle.exp (2 * Real.pi * s) := by
    simpa [div_one] using
      ((Homeomorph.symm_apply_eq _).1 (AddCircle.homeomorphCircle_symm_exp one_ne_zero s)).symm
  have hneg_mem (v : S2U) : -v.1 ∈ S2U := by
    change rp2ZSq (RealProjectiveSpace.mk 2 (-v.1)) < 1
    rw [RealProjectiveSpace.mk_neg]; exact v.2
  have hf_neg (v : S2U) : fS2U ⟨-v.1, hneg_mem v⟩ = fS2U v := by
    apply Subtype.ext; let v' : S2U := ⟨-v.1, hneg_mem v⟩
    have hr_eq : rOf v' = rOf v := by simp [rOf, v']
    have hz_eq : zCirc v' = kPhi (zCirc v) := Subtype.ext <| Complex.ext
      (by rw [kPhi_re]; simp [zCirc, hr_eq]) (by rw [kPhi_im]; simp [zCirc, v'])
    have hu_eq : uCirc v' = -uCirc v := Subtype.ext <| Complex.ext
      (by rw [Circle.coe_neg]; simp [uCirc, v', hr_eq]; ring)
      (by rw [Circle.coe_neg]; simp [uCirc, v', hr_eq]; ring)
    obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (Φ (uCirc v))
    have hΦ_neg : Φ (uCirc v') = ((s + 1 / 2 : ℝ) : UnitAddCircle) := by
      rw [hu_eq]; apply (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).injective
      rw [Homeomorph.apply_symm_apply, hΦ_exp]
      have hexp : Circle.exp (2 * Real.pi * s) = uCirc v := by
        rw [← hΦ_exp, hs]; exact Homeomorph.apply_symm_apply _ _
      rw [← hexp]; apply Subtype.ext
      rw [Circle.coe_neg, Circle.coe_exp, Circle.coe_exp]
      rw [show (↑(2 * Real.pi * (s + 1 / 2)) : ℂ) * Complex.I =
        ↑(2 * Real.pi * s) * Complex.I + ↑Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    change KleinBottle.torusDoubleCover (zCirc v', Φ (uCirc v')) =
      KleinBottle.torusDoubleCover (zCirc v, Φ (uCirc v))
    rw [hz_eq, hΦ_neg, ← hs, KleinBottle.torusDoubleCover_coe, KleinBottle.torusDoubleCover_coe,
      show 2 * (s + 1 / 2) = 2 * s + 1 by ring]; exact MappingTorus.mk_apply_add_one kPhi _ _
  let gMap : C(S2U, ↥rp2UR) :=
    ⟨fun v ↦ ⟨RealProjectiveSpace.mk 2 v.1, v.2⟩,
      ((RealProjectiveSpace.continuous_mk 2).comp continuous_subtype_val).subtype_mk _⟩
  have hq_map : IsQuotientMap gMap :=
    (isOpenQuotientMap_restrict (RealProjectiveSpace.continuous_mk 2)
      (RealProjectiveSpace.isOpenMap_mk 2) (RealProjectiveSpace.mk_surjective 2)
      (isOpen_Iio.preimage rp2ZSq.continuous)).isQuotientMap
  let fS2U_cm : C(S2U, ↥kbUK) := ⟨fS2U, hf_c⟩
  have hker : Function.FactorsThrough fS2U_cm gMap := fun a b hab ↦ by
    rcases (RealProjectiveSpace.mk_eq_mk_iff 2 a.1 b.1).1 (congrArg Subtype.val hab) with h | h
    · rw [Subtype.ext h]
    · rw [show a = ⟨-b.1, hneg_mem b⟩ from Subtype.ext h]; exact hf_neg b
  let invCm : C(↥rp2UR, ↥kbUK) := hq_map.lift fS2U_cm hker
  have hinv_lift (v : S2U) : invCm (gMap v) = fS2U v :=
    ContinuousMap.congr_fun (hq_map.lift_comp fS2U_cm hker) v
  refine ⟨
    { toFun := fun p ↦ ⟨kbPinchMap p.1, (kbPinch_mem_UR_iff p.1).1 p.2⟩
      invFun := invCm
      left_inv := fun ⟨p, hp⟩ ↦ by
        obtain ⟨⟨z, t⟩, rfl⟩ := MappingTorus.mk_surjective kPhi p
        have hz_pos : 0 < (z : ℂ).re := by simpa [kbUK] using hp
        apply Subtype.ext
        let v : S2 := ⟨!₂[(z : ℂ).re * Real.cos (Real.pi * t),
          (z : ℂ).re * Real.sin (Real.pi * t), (z : ℂ).im],
          mem_sphere_zero_iff_norm.2 (kbPinchSphere_norm z t)⟩
        have hv_mem : v ∈ S2U := by
          change rp2ZSq (RealProjectiveSpace.mk 2 v) < 1; rw [rp2ZSq_mk]
          simpa [v] using (by linarith [circle_re_sq_add_im_sq z, sq_pos_of_pos hz_pos] :
            (z : ℂ).im ^ 2 < 1)
        have hto : (⟨kbPinchMap (MappingTorus.mk kPhi z t), (kbPinch_mem_UR_iff _).1 hp⟩ :
            ↥rp2UR) = gMap ⟨v, hv_mem⟩ :=
          Subtype.ext <| by
            change kbPinchMap (MappingTorus.mk kPhi z t) = RealProjectiveSpace.mk 2 v
            rw [kbPinchMap_mk]; dsimp [kbPinchCyl]
            rw [ite_eq_left_iff.2 fun h ↦ absurd hz_pos.le h]
        dsimp only; rw [hto, hinv_lift ⟨v, hv_mem⟩]
        change KleinBottle.torusDoubleCover (zCirc ⟨v, hv_mem⟩, Φ (uCirc ⟨v, hv_mem⟩)) = _
        have hr_v : rOf ⟨v, hv_mem⟩ = (z : ℂ).re := by
          dsimp [rOf, v]; rw [show 1 - (z : ℂ).im ^ 2 = (z : ℂ).re ^ 2 by
            linarith [circle_re_sq_add_im_sq z], Real.sqrt_sq hz_pos.le]
        have hz_eq : zCirc ⟨v, hv_mem⟩ = z :=
          Subtype.ext (Complex.ext (by simp [zCirc, hr_v]) (by simp [zCirc, v]))
        have hu_eq : uCirc ⟨v, hv_mem⟩ = Circle.exp (Real.pi * t) := by
          apply Circle.ext; rw [Circle.coe_exp, Complex.exp_mul_I]
          rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
          exact Complex.ext
            (by simp [uCirc, v, hr_v, mul_div_cancel_left₀ _ hz_pos.ne'])
            (by simp [uCirc, v, hr_v, mul_div_cancel_left₀ _ hz_pos.ne'])
        have hΦ : Φ (uCirc ⟨v, hv_mem⟩) = ((t / 2 : ℝ) : UnitAddCircle) := by
          rw [hu_eq]; simpa [div_one, show 2 * Real.pi * (t / 2) = Real.pi * t by ring] using
            AddCircle.homeomorphCircle_symm_exp one_ne_zero (t / 2)
        rw [hz_eq, hΦ, KleinBottle.torusDoubleCover_coe, show 2 * (t / 2) = t by ring]
      right_inv := fun ⟨q, hq⟩ ↦ by
        obtain ⟨v, rfl⟩ := RealProjectiveSpace.mk_surjective 2 q
        apply Subtype.ext
        change kbPinchMap (invCm (gMap ⟨v, hq⟩)).1 = RealProjectiveSpace.mk 2 v
        rw [hinv_lift ⟨v, hq⟩]
        obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (Φ (uCirc ⟨v, hq⟩))
        have hexp : Circle.exp (2 * Real.pi * s) = uCirc ⟨v, hq⟩ := by
          rw [← hΦ_exp, hs]; exact Homeomorph.apply_symm_apply _ _
        have hcos : Real.cos (Real.pi * (2 * s)) = v.1 0 / rOf ⟨v, hq⟩ := by
          have h := congrArg (fun w : Circle ↦ (w : ℂ).re) hexp
          rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h
          simpa [uCirc, show Real.pi * (2 * s) = 2 * Real.pi * s by ring] using h
        have hsin : Real.sin (Real.pi * (2 * s)) = v.1 1 / rOf ⟨v, hq⟩ := by
          have h := congrArg (fun w : Circle ↦ (w : ℂ).im) hexp
          rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h
          simpa [uCirc, show Real.pi * (2 * s) = 2 * Real.pi * s by ring] using h
        change kbPinchMap (KleinBottle.torusDoubleCover _) = _
        rw [← hs, KleinBottle.torusDoubleCover_coe, kbPinchMap_mk]; dsimp [kbPinchCyl]
        have hz_pos' : 0 ≤ (zCirc ⟨v, hq⟩ : ℂ).re := by simp [zCirc, (hr_pos ⟨v, hq⟩).le]
        rw [ite_eq_left_iff.2 fun h ↦ absurd hz_pos' h]
        congr 1; apply Subtype.ext; ext i
        fin_cases i <;> simp [zCirc, hcos, hsin, mul_div_cancel₀ _ (hr_pos ⟨v, hq⟩).ne']
      continuous_toFun := (kbPinchMap.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := invCm.continuous }, fun _ ↦ rfl⟩

private def kbUK_homeomorph_rp2UR : ↥kbUK ≃ₜ ↥rp2UR :=
  exists_kbUK_homeomorph_rp2UR.choose

private lemma kbUK_homeomorph_rp2UR_apply (p : ↥kbUK) :
    (kbUK_homeomorph_rp2UR p).1 = kbPinchMap p.1 :=
  exists_kbUK_homeomorph_rp2UR.choose_spec p

private lemma contractibleSpace_rp2KR_compl : ContractibleSpace ↥rp2KRᶜ := by
  let S2C : Set S2 := RealProjectiveSpace.mk 2 ⁻¹' rp2KRᶜ
  have hS2C (v : S2C) : 3 / 4 < (v.1.1 2) ^ 2 := by
    have h : ¬ rp2ZSq (RealProjectiveSpace.mk 2 v.1) ≤ 3 / 4 := v.2
    rw [rp2ZSq_mk] at h; exact lt_of_not_ge h
  let w (r : unitInterval) (v : S2C) : EuclideanSpace ℝ (Fin 3) :=
    !₂[(1 - (r : ℝ)) * v.1.1 0, (1 - (r : ℝ)) * v.1.1 1, v.1.1 2]
  have hw_sq (r : unitInterval) (v : S2C) : 3 / 4 < ‖w r v‖ ^ 2 ∧ ‖w r v‖ ^ 2 ≤ 1 := by
    have hn : ‖w r v‖ ^ 2 = ((1 - (r : ℝ)) * v.1.1 0) ^ 2 +
        ((1 - (r : ℝ)) * v.1.1 1) ^ 2 + (v.1.1 2) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp [w, Fin.sum_univ_three, sq_abs]
    have h1r : (1 - (r : ℝ)) ^ 2 ≤ 1 := pow_le_one₀ (sub_nonneg.2 r.2.2) (sub_le_self 1 r.2.1)
    have h0 : ((1 - (r : ℝ)) * v.1.1 0) ^ 2 ≤ (v.1.1 0) ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) h1r
    have h1 : ((1 - (r : ℝ)) * v.1.1 1) ^ 2 ≤ (v.1.1 1) ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) h1r
    have hs := s2_sq_sum v.1; have hnn0 : 0 ≤ ((1 - (r : ℝ)) * v.1.1 0) ^ 2 := sq_nonneg _
    have hnn1 : 0 ≤ ((1 - (r : ℝ)) * v.1.1 1) ^ 2 := sq_nonneg _
    rw [hn]; exact ⟨by linarith [hS2C v], by linarith⟩
  have hw_ne (r : unitInterval) (v : S2C) : ‖w r v‖ ≠ 0 := fun h0 ↦ by
    have := (hw_sq r v).1; rw [h0] at this; norm_num at this
  let nrm (r : unitInterval) (v : S2C) : S2 := ⟨‖w r v‖⁻¹ • w r v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hw_ne r v)]⟩
  have hnrm_mem (r : unitInterval) (v : S2C) : RealProjectiveSpace.mk 2 (nrm r v) ∈ rp2KRᶜ := by
    change ¬ rp2ZSq _ ≤ 3 / 4; rw [rp2ZSq_mk, not_le]
    have h2 : (nrm r v).1 2 = ‖w r v‖⁻¹ * v.1.1 2 := by simp [nrm, w]
    rw [h2, mul_pow, inv_pow, ← div_eq_inv_mul, lt_div_iff₀ (sq_pos_iff.2 (hw_ne r v))]
    linarith [(hw_sq r v).2, hS2C v]
  have hq := isOpenQuotientMap_restrict (RealProjectiveSpace.continuous_mk 2)
    (RealProjectiveSpace.isOpenMap_mk 2) (RealProjectiveSpace.mk_surjective 2)
    (U := rp2KRᶜ) (isClosed_Iic.preimage rp2ZSq.continuous).isOpen_compl
  let qKR : C(S2C, ↥rp2KRᶜ) :=
    ⟨fun v ↦ ⟨RealProjectiveSpace.mk 2 v.1, v.2⟩,
      ((RealProjectiveSpace.continuous_mk 2).comp continuous_subtype_val).subtype_mk _⟩
  let prodQKR : C(unitInterval × S2C, unitInterval × ↥rp2KRᶜ) :=
    (ContinuousMap.id unitInterval).prodMap qKR
  have hprod_q : IsQuotientMap prodQKR := isQuotientMap_prodId hq
  let hS2 : unitInterval × S2C → ↥rp2KRᶜ :=
    fun q ↦ ⟨RealProjectiveSpace.mk 2 (nrm q.1 q.2), hnrm_mem q.1 q.2⟩
  have hw_cont : Continuous (fun q : unitInterval × S2C ↦ w q.1 q.2) := by
    have hr_c : Continuous (fun q : unitInterval × S2C ↦ (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    refine Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)) (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (continuous_const.sub hr_c).mul ((continuous_s2_coord 0).comp continuous_snd)
    · exact (continuous_const.sub hr_c).mul ((continuous_s2_coord 1).comp continuous_snd)
    · exact (continuous_s2_coord 2).comp continuous_snd
  have hnrm_cont : Continuous (fun q : unitInterval × S2C ↦ nrm q.1 q.2) :=
    Continuous.subtype_mk ((hw_cont.norm.inv₀ fun q ↦ hw_ne q.1 q.2).smul hw_cont) _
  let hS2_cm : C(unitInterval × S2C, ↥rp2KRᶜ) :=
    ⟨hS2, ((RealProjectiveSpace.continuous_mk 2).comp hnrm_cont).subtype_mk _⟩
  have hker : Function.FactorsThrough hS2_cm prodQKR := by
    rintro ⟨r₁, ⟨v₁, hv₁⟩⟩ ⟨r₂, ⟨v₂, hv₂⟩⟩ hab
    have hr : r₁ = r₂ := congrArg Prod.fst hab; subst hr
    rcases (RealProjectiveSpace.mk_eq_mk_iff 2 v₁ v₂).1 (congrArg (fun x ↦ x.2.1) hab) with h | h
    · subst h; rfl
    · have hw_neg : w r₁ ⟨v₁, hv₁⟩ = -w r₁ ⟨v₂, hv₂⟩ := by
        ext i; have hi := congrArg (fun s : S2 ↦ s.1) h; fin_cases i <;> simp [w, hi]
      apply Subtype.ext
      change RealProjectiveSpace.mk 2 (nrm r₁ ⟨v₁, hv₁⟩) =
        RealProjectiveSpace.mk 2 (nrm r₁ ⟨v₂, hv₂⟩)
      rw [RealProjectiveSpace.mk_eq_mk_iff]; right; apply Subtype.ext
      change ‖w r₁ ⟨v₁, hv₁⟩‖⁻¹ • w r₁ ⟨v₁, hv₁⟩ = -(‖w r₁ ⟨v₂, hv₂⟩‖⁻¹ • w r₁ ⟨v₂, hv₂⟩)
      rw [hw_neg, norm_neg, smul_neg]
  let Hcm : C(unitInterval × ↥rp2KRᶜ, ↥rp2KRᶜ) := hprod_q.lift hS2_cm hker
  have hH_lift (r : unitInterval) (v : S2C) : Hcm (r, qKR v) = hS2 (r, v) :=
    ContinuousMap.congr_fun (hprod_q.lift_comp hS2_cm hker) (r, v)
  have hpt : rp2ConstPt ∈ rp2KRᶜ := by
    change ¬ rp2ZSq _ ≤ 3 / 4; simp [rp2ConstPt, e2SpherePt]; norm_num
  refine (contractible_iff_id_nullhomotopic ↥rp2KRᶜ).2 ⟨⟨rp2ConstPt, hpt⟩, ⟨{
    toFun := Hcm
    continuous_toFun := Hcm.continuous
    map_zero_left := fun q ↦ by
      obtain ⟨⟨v, hv⟩, rfl⟩ := hq.surjective q
      change Hcm (0, qKR ⟨v, hv⟩) = (ContinuousMap.id ↥rp2KRᶜ) (qKR ⟨v, hv⟩)
      rw [hH_lift 0 ⟨v, hv⟩]
      apply Subtype.ext
      have hw0 : w 0 ⟨v, hv⟩ = v.1 := by ext i; fin_cases i <;> simp [w]
      have hn0 : nrm 0 ⟨v, hv⟩ = v := Subtype.ext (by
        change ‖w 0 ⟨v, hv⟩‖⁻¹ • w 0 ⟨v, hv⟩ = v.1
        rw [hw0, mem_sphere_zero_iff_norm.1 v.2, inv_one, one_smul])
      change RealProjectiveSpace.mk 2 (nrm 0 ⟨v, hv⟩) = RealProjectiveSpace.mk 2 v; rw [hn0]
    map_one_left := fun q ↦ by
      obtain ⟨⟨v, hv⟩, rfl⟩ := hq.surjective q
      change Hcm (1, qKR ⟨v, hv⟩) = _
      rw [hH_lift 1 ⟨v, hv⟩]
      apply Subtype.ext
      have hw1 : w 1 ⟨v, hv⟩ = !₂[0, 0, v.1 2] := by ext i; fin_cases i <;> simp [w]
      have hnv : ‖w 1 ⟨v, hv⟩‖ = |v.1 2| := by
        rw [hw1, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three, Real.sqrt_sq_eq_abs]
      have hv2 : v.1 2 ≠ 0 := fun h0 ↦ by have := hS2C ⟨v, hv⟩; rw [h0] at this; norm_num at this
      change RealProjectiveSpace.mk 2 (nrm 1 ⟨v, hv⟩) = rp2ConstPt
      rw [rp2ConstPt, RealProjectiveSpace.mk_eq_mk_iff]
      rcases lt_or_gt_of_ne hv2 with hneg | hpos
      · right; apply Subtype.ext; ext i; change ‖w 1 ⟨v, hv⟩‖⁻¹ * w 1 ⟨v, hv⟩ i = -e2SpherePt.1 i
        rw [hnv, hw1, abs_of_neg hneg]; fin_cases i <;> simp [e2SpherePt, inv_mul_cancel₀ hv2]
      · left; apply Subtype.ext; ext i; change ‖w 1 ⟨v, hv⟩‖⁻¹ * w 1 ⟨v, hv⟩ i = e2SpherePt.1 i
        rw [hnv, hw1, abs_of_pos hpos]; fin_cases i <;> simp [e2SpherePt, inv_mul_cancel₀ hv2] }⟩⟩

private noncomputable def kbPinchHom : TopCat.of KleinBottle ⟶ TopCat.of (RealProjectiveSpace 2) :=
  TopCat.ofHom kbPinchMap

private abbrev kbW1Set : Set (TopCat.of KleinBottle) := kbCoverW1
private abbrev rp2KRcSet : Set (TopCat.of (RealProjectiveSpace 2)) := rp2KRᶜ

private abbrev u2 : ModuleCat.{0} (ZMod 2) := 𝟙_ (ModuleCat.{0} (ZMod 2))

private lemma kbPinch_fPair_isIso :
    IsIso (TopPair.singularCohomologyMap (R := u2) (k := ZMod 2) (M := u2)
      (TopPair.ofSubsetMap (B := kbW1Set) (B' := rp2KRcSet) kbPinchHom
        (fun p hp ↦ not_le.2 ((kbPinch_mem_compl_iff p).1 hp))) 2) := by
  have hExcK : IsIso (TopPair.singularCohomologyMap (R := u2) (k := ZMod 2) (M := u2)
      (TopPair.excisionMap kbUK kbW1Set) 2) :=
    TopPair.isIso_singularCohomologyMap_excisionMap_of_isClosed_subset
      _ _ _ (isOpen_Ioi.preimage kbRe.continuous) isClosed_kbKK (fun _ hp ↦
        show 0 < kbRe _ from lt_of_lt_of_le (by norm_num) (show 1 / 2 ≤ kbRe _ from hp)) 2
  have hExcR : IsIso (TopPair.singularCohomologyMap (R := u2) (k := ZMod 2) (M := u2)
      (TopPair.excisionMap rp2UR rp2KRcSet) 2) :=
    TopPair.isIso_singularCohomologyMap_excisionMap_of_isClosed_subset
      _ _ _ (isOpen_Iio.preimage rp2ZSq.continuous) (isClosed_Iic.preimage rp2ZSq.continuous)
      (fun _ hq ↦ show rp2ZSq _ < 1 by change rp2ZSq _ ≤ 3 / 4 at hq; linarith) 2
  let hUK : Set.MapsTo kbPinchHom kbUK rp2UR := fun p hp ↦
    show kbPinchMap p ∈ rp2UR from (kbPinch_mem_UR_iff p).1 hp
  let hW1 : Set.MapsTo kbPinchHom kbW1Set rp2KRcSet := fun p hp ↦
    not_le.2 ((kbPinch_mem_compl_iff p).1 hp)
  let eUK : TopCat.of ↥kbUK ≃ₜ TopCat.of ↥rp2UR := kbUK_homeomorph_rp2UR
  have he_mem : ∀ p : TopCat.of ↥kbUK,
      p ∈ (Subtype.val ⁻¹' kbW1Set : Set (TopCat.of ↥kbUK)) ↔
        eUK p ∈ (Subtype.val ⁻¹' rp2KRcSet : Set (TopCat.of ↥rp2UR)) := fun p ↦ by
    change p.1 ∈ kbCoverW1 ↔ ¬ rp2ZSq (kbUK_homeomorph_rp2UR p).1 ≤ 3 / 4
    rw [kbUK_homeomorph_rp2UR_apply p]
    exact (kbPinch_mem_compl_iff p.1).trans not_le.symm
  let eIso := TopPair.ofSubsetIso (B := Subtype.val ⁻¹' kbW1Set)
    (B' := Subtype.val ⁻¹' rp2KRcSet) eUK he_mem
  have hInter_eq : TopPair.interPairMap kbPinchHom hUK hW1 = eIso.hom := by
    apply TopPair.hom_ext_of_fst
    dsimp only [eIso]
    rw [TopPair.ofSubsetIso_hom,
      TopPair.ofSubsetMap_fst (TopCat.ofHom (eUK : C(TopCat.of ↥kbUK, TopCat.of ↥rp2UR)))
        (fun x hx ↦ (he_mem x).1 hx)]
    refine TopCat.ext fun x ↦ Subtype.ext ?_
    have hL : (TopPair.Hom.fst (TopPair.interPairMap kbPinchHom hUK hW1) x).1 =
        kbPinchMap x.1 := by
      simp [kbPinchHom]
    have hR : ((TopCat.ofHom (eUK : C(TopCat.of ↥kbUK, TopCat.of ↥rp2UR))) x).1 =
        (kbUK_homeomorph_rp2UR x).1 := by
      simp [eUK]
    exact hL.trans ((kbUK_homeomorph_rp2UR_apply x).symm.trans hR.symm)
  have hInterIso : IsIso (TopPair.singularCohomologyMap (R := u2) (k := ZMod 2) (M := u2)
      (TopPair.interPairMap kbPinchHom hUK hW1) 2) := by
    rw [hInter_eq]
    refine ⟨⟨TopPair.singularCohomologyMap (R := u2) (k := ZMod 2) (M := u2) eIso.inv 2, ?_, ?_⟩⟩
    · rw [← TopPair.singularCohomologyMap_comp, eIso.inv_hom_id, TopPair.singularCohomologyMap_id]
    · rw [← TopPair.singularCohomologyMap_comp, eIso.hom_inv_id, TopPair.singularCohomologyMap_id]
  have hSq := congrArg (TopPair.singularCohomologyMap (R := u2) (k := ZMod 2) (M := u2) · 2)
    (TopPair.interPairMap_comp_excisionMap kbPinchHom hUK hW1)
  simp only [TopPair.singularCohomologyMap_comp] at hSq
  exact IsIso.of_isIso_fac_right hSq.symm

private lemma rp2KR_compl_pi_isIso :
    IsIso ((TopPair.ofSubset rp2KRcSet).singularCohomologyπ u2 (ZMod 2) u2 2) := by
  have _ : ContractibleSpace ↥((TopPair.ofSubset rp2KRcSet).snd) := contractibleSpace_rp2KR_compl
  have hR1 : IsZero (((TopPair.ofSubset rp2KRcSet).snd).singularCohomology u2 (ZMod 2) u2 1) :=
    TauCeti.isZero_singularCohomology_of_contractibleSpace (R := u2) (k := ZMod 2) (M := u2)
      ((TopPair.ofSubset rp2KRcSet).snd) (by decide)
  have hR2 : IsZero (((TopPair.ofSubset rp2KRcSet).snd).singularCohomology u2 (ZMod 2) u2 2) :=
    TauCeti.isZero_singularCohomology_of_contractibleSpace (R := u2) (k := ZMod 2) (M := u2)
      ((TopPair.ofSubset rp2KRcSet).snd) (by decide)
  have hπR_mono : Mono ((TopPair.ofSubset rp2KRcSet).singularCohomologyπ u2 (ZMod 2) u2 2) :=
    (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun x hx ↦ by
      obtain ⟨y, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1
        ((TopPair.ofSubset rp2KRcSet).singularCohomology_exact_relative u2 (ZMod 2) u2 1 2 rfl)
        x hx
      rw [(ModuleCat.isZero_iff_subsingleton.1 hR1).elim y 0, map_zero])
  have hπR_epi : Epi ((TopPair.ofSubset rp2KRcSet).singularCohomologyπ u2 (ZMod 2) u2 2) :=
    (ModuleCat.epi_iff_surjective _).2 fun z ↦ (ShortComplex.moduleCat_exact_iff _).1
      ((TopPair.ofSubset rp2KRcSet).singularCohomology_exact_space u2 (ZMod 2) u2 2) z
      ((ModuleCat.isZero_iff_subsingleton.1 hR2).elim _ _)
  exact isIso_of_mono_of_epi _

private lemma kbCoverW1_pi_mono :
    Mono ((TopPair.ofSubset kbW1Set).singularCohomologyπ u2 (ZMod 2) u2 2) := by
  obtain ⟨H⟩ := kbW1_sec_proj_homotopy
  have hH : TopCat.singularCohomologyMap (R := u2) (k := ZMod 2) (M := u2)
      (TopCat.ofHom (kbW1Sec.comp kbW1Proj)) 1 = 𝟙 _ :=
    (TopCat.Homotopy.congr_singularCohomologyMap (R := u2) (k := ZMod 2) (M := u2)
      (f := TopCat.ofHom (kbW1Sec.comp kbW1Proj)) (g := 𝟙 _) H 1).trans
      (TopCat.singularCohomologyMap_id (R := u2) (k := ZMod 2) (M := u2) _ 1)
  let rProj : C(KleinBottle, UnitAddCircle) :=
    ⟨MappingTorus.proj kPhi, MappingTorus.continuous_proj kPhi⟩
  have hcomp : (TopPair.ofSubset kbW1Set).map ≫ TopCat.ofHom (kbW1Sec.comp rProj) =
      TopCat.ofHom (kbW1Sec.comp kbW1Proj) := by
    ext p
    change (kbW1Sec (MappingTorus.proj kPhi ((TopPair.ofSubset kbW1Set).map p))).1 =
      (kbW1Sec (MappingTorus.proj kPhi p.1)).1
    rfl
  have hEpiW1 : Epi (TopCat.singularCohomologyMap (R := u2) (k := ZMod 2) (M := u2)
      (TopPair.ofSubset kbW1Set).map 1) := by
    refine (ModuleCat.epi_iff_surjective _).2 fun y ↦ ⟨TopCat.singularCohomologyMap
        (R := u2) (k := ZMod 2) (M := u2) (TopCat.ofHom (kbW1Sec.comp rProj)) 1 y, ?_⟩
    have h1 := ConcreteCategory.congr_hom
      ((TopCat.singularCohomologyMap_comp (R := u2) (k := ZMod 2) (M := u2)
        (TopPair.ofSubset kbW1Set).map (TopCat.ofHom (kbW1Sec.comp rProj)) 1).symm.trans
        (congrArg (fun f ↦ TopCat.singularCohomologyMap (R := u2) (k := ZMod 2) (M := u2) f 1)
          hcomp |>.trans hH)) y
    exact h1
  have hδ0 : (TopPair.ofSubset kbW1Set).singularCohomologyδ u2 (ZMod 2) u2 1 2 rfl = 0 := by
    rw [← cancel_epi (TopCat.singularCohomologyMap (R := u2) (k := ZMod 2) (M := u2)
      (TopPair.ofSubset kbW1Set).map 1),
      (TopPair.ofSubset kbW1Set).singularCohomologyMap_comp_singularCohomologyδ u2 (ZMod 2) u2
        1 2 rfl, comp_zero]
  exact (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun x hx ↦ by
    obtain ⟨y, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1
      ((TopPair.ofSubset kbW1Set).singularCohomology_exact_relative u2 (ZMod 2) u2 1 2 rfl) x hx
    change ((TopPair.ofSubset kbW1Set).singularCohomologyδ u2 (ZMod 2) u2 1 2 rfl) y = 0
    rw [hδ0]; rfl)

private lemma kb_u1_cup_u1_ne_zero : cup11 (ZMod 2) (TopCat.of KleinBottle) kbU1 kbU1 ≠ 0 := by
  let hMaps : Set.MapsTo kbPinchHom kbW1Set rp2KRcSet :=
    fun p hp ↦ not_le.2 ((kbPinch_mem_compl_iff p).1 hp)
  let fPair : TopPair.ofSubset kbW1Set ⟶ TopPair.ofSubset rp2KRcSet :=
    TopPair.ofSubsetMap kbPinchHom hMaps
  have h1 : IsIso (TopPair.singularCohomologyMap (R := u2) (k := ZMod 2) (M := u2) fPair 2) :=
    kbPinch_fPair_isIso
  have h2 : IsIso ((TopPair.ofSubset rp2KRcSet).singularCohomologyπ u2 (ZMod 2) u2 2) :=
    rp2KR_compl_pi_isIso
  have h3 : Mono ((TopPair.ofSubset kbW1Set).singularCohomologyπ u2 (ZMod 2) u2 2) :=
    kbCoverW1_pi_mono
  have hfk_inj : Function.Injective (TopCat.singularCohomologyMap (R := u2) (k := ZMod 2) (M := u2)
      kbPinchHom 2) := by
    have hnatπ := TopPair.singularCohomologyπ_naturality (R := u2) (k := ZMod 2) (M := u2)
      fPair 2
    have hfst : TopPair.Hom.fst fPair = kbPinchHom := TopPair.ofSubsetMap_fst kbPinchHom hMaps
    rw [hfst] at hnatπ
    have hπR_surj : Function.Surjective
        ((TopPair.ofSubset rp2KRcSet).singularCohomologyπ u2 (ZMod 2) u2 2) :=
      (ModuleCat.epi_iff_surjective _).1 (@IsIso.epi_of_iso _ _ _ _ _ h2)
    have hfPair_inj : Function.Injective
        (TopPair.singularCohomologyMap (R := u2) (k := ZMod 2) (M := u2) fPair 2) :=
      (ModuleCat.mono_iff_injective _).1 (@IsIso.mono_of_iso _ _ _ _ _ h1)
    have hπK_inj : Function.Injective
        ((TopPair.ofSubset kbW1Set).singularCohomologyπ u2 (ZMod 2) u2 2) :=
      (ModuleCat.mono_iff_injective _).1 h3
    intro x y hxy
    obtain ⟨x', rfl⟩ := hπR_surj x
    obtain ⟨y', rfl⟩ := hπR_surj y
    have hx' : ConcreteCategory.hom
        ((TopPair.ofSubset kbW1Set).singularCohomologyπ u2 (ZMod 2) u2 2)
        (TopPair.singularCohomologyMap (R := u2) (k := ZMod 2) (M := u2) fPair 2 x') =
      ConcreteCategory.hom ((TopPair.ofSubset kbW1Set).singularCohomologyπ u2 (ZMod 2) u2 2)
        (TopPair.singularCohomologyMap (R := u2) (k := ZMod 2) (M := u2) fPair 2 y') := by
      have hx1 := ConcreteCategory.congr_hom hnatπ x'
      have hy1 := ConcreteCategory.congr_hom hnatπ y'
      change TopCat.singularCohomologyMap (R := u2) (k := ZMod 2) (M := u2) kbPinchHom 2 _ = _
        at hx1
      change TopCat.singularCohomologyMap (R := u2) (k := ZMod 2) (M := u2) kbPinchHom 2 _ = _
        at hy1
      exact hx1.symm.trans (hxy.trans hy1)
    exact congrArg _ (hfPair_inj (hπK_inj hx'))
  have hnat := TopCat.singularCup_naturality kbPinchHom (ZMod 2)
    (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom
    1 1 2 rfl realProjectivePlaneModTwoGen realProjectivePlaneModTwoGen
  intro h0; apply realProjectivePlaneModTwoGen_cup_self_ne_zero
  apply hfk_inj
  exact hnat.symm.trans (by rw [map_zero]; exact h0)

private lemma kb_u2_cup_u2_eq_u1_cup_u1 :
    cup11 (ZMod 2) (TopCat.of KleinBottle) kbU2 kbU2 =
      cup11 (ZMod 2) (TopCat.of KleinBottle) kbU1 kbU1 := by
  let τ : TopCat.of KleinBottle ⟶ TopCat.of KleinBottle :=
    TopCat.ofHom ⟨KleinBottle.horizontalReflect, KleinBottle.horizontalReflect.continuous⟩
  let τInv : TopCat.of KleinBottle ⟶ TopCat.of KleinBottle :=
    TopCat.ofHom ⟨KleinBottle.horizontalReflect.symm, KleinBottle.horizontalReflect.symm.continuous⟩
  have hτ : τInv ≫ τ = 𝟙 (TopCat.of KleinBottle) := by
    ext p; exact KleinBottle.horizontalReflect.apply_symm_apply p
  have hne2 : cup11 (ZMod 2) (TopCat.of KleinBottle) kbU2 kbU2 ≠ 0 := by
    have hnat := TopCat.singularCup_naturality τ (ZMod 2)
      (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom 1 1 2 rfl
      kbU1 kbU1
    intro h0
    have h1 := congrArg (TopCat.singularCohomologyMap τInv 2) (hnat.symm.trans h0)
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, hτ,
      TopCat.singularCohomologyMap_id, ModuleCat.id_apply, map_zero] at h1
    exact kb_u1_cup_u1_ne_zero h1
  have hfin2 : Module.finrank (ZMod 2) ((TopCat.of KleinBottle).modTwoCohomology 2) = 1 := by
    rw [TopCat.finrank_singularCohomology (TopCat.of KleinBottle) (k := ZMod 2) 2,
      ← TauCeti.bettiNumber_def]
    exact MappingTorus.bettiNumber_zmod_two_kleinBottle_two
  obtain ⟨c, hc⟩ := (zmod2_bij_of_ne_zero hfin2 kb_u1_cup_u1_ne_zero).2
    (cup11 (ZMod 2) (TopCat.of KleinBottle) kbU2 kbU2)
  dsimp only at hc
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · rw [zero_smul] at hc; exact absurd hc.symm hne2
  · rw [← hc, one_smul]

/-- Generator `α₁ = u₁ ∈ H¹(K²; ℤ/2ℤ)` pulled back along the pinch map `q₁ : K² → ℝP²`. -/
def kleinBottleAlpha : (TopCat.of KleinBottle).modTwoCohomology 1 := kbU1

/-- Generator `β₁ = u₁ + u₂ ∈ H¹(K²; ℤ/2ℤ)`. -/
def kleinBottleBeta : (TopCat.of KleinBottle).modTwoCohomology 1 := kbU1 + kbU2

/-- Generator `γ₁ = α₁ ⌣ α₁ ∈ H²(K²; ℤ/2ℤ)`. -/
def kleinBottleGamma : (TopCat.of KleinBottle).modTwoCohomology 2 :=
  cup11 (ZMod 2) (TopCat.of KleinBottle) kleinBottleAlpha kleinBottleAlpha

/-- Non-vanishing of the degree-`2` mod-`2` generator `γ₁ = α₁ ⌣ α₁` on `K²`. -/
theorem kleinBottleGamma_ne_zero : kleinBottleGamma ≠ 0 := kb_u1_cup_u1_ne_zero

private lemma kb_cup11_add_left (a b c : CohomologyGrade (ZMod 2) (TopCat.of KleinBottle) 1) :
    cup11 (ZMod 2) (TopCat.of KleinBottle) (a + b) c =
      cup11 (ZMod 2) (TopCat.of KleinBottle) a c +
        cup11 (ZMod 2) (TopCat.of KleinBottle) b c :=
  LinearMap.congr_fun
    (((TopCat.of KleinBottle).singularCup (ZMod 2) _ _ 1 1 2 rfl).map_add a b) c

private lemma kb_cup11_add_right (a b c : CohomologyGrade (ZMod 2) (TopCat.of KleinBottle) 1) :
    cup11 (ZMod 2) (TopCat.of KleinBottle) a (b + c) =
      cup11 (ZMod 2) (TopCat.of KleinBottle) a b +
        cup11 (ZMod 2) (TopCat.of KleinBottle) a c :=
  ((TopCat.of KleinBottle).singularCup (ZMod 2) _ _ 1 1 2 rfl a).map_add b c

private lemma kb_cup11_smul_left (r : ZMod 2)
    (a b : CohomologyGrade (ZMod 2) (TopCat.of KleinBottle) 1) :
    cup11 (ZMod 2) (TopCat.of KleinBottle) (r • a) b =
      r • cup11 (ZMod 2) (TopCat.of KleinBottle) a b :=
  LinearMap.congr_fun
    (((TopCat.of KleinBottle).singularCup (ZMod 2) _ _ 1 1 2 rfl).map_smul r a) b

/-- Mod-`2` cup-product generator identities on `K²`: `α₁² = α₁ ⌣ β₁ = β₁ ⌣ α₁ = γ₁` and
`β₁² = 0`. -/
theorem kleinBottle_cup_relations :
    cup11 (ZMod 2) (TopCat.of KleinBottle) kleinBottleAlpha kleinBottleAlpha = kleinBottleGamma ∧
    cup11 (ZMod 2) (TopCat.of KleinBottle) kleinBottleAlpha kleinBottleBeta = kleinBottleGamma ∧
    cup11 (ZMod 2) (TopCat.of KleinBottle) kleinBottleBeta kleinBottleAlpha = kleinBottleGamma ∧
    cup11 (ZMod 2) (TopCat.of KleinBottle) kleinBottleBeta kleinBottleBeta = 0 := by
  change cup11 (ZMod 2) (TopCat.of KleinBottle) kbU1 kbU1 =
      cup11 (ZMod 2) (TopCat.of KleinBottle) kbU1 kbU1 ∧
    cup11 (ZMod 2) (TopCat.of KleinBottle) kbU1 (kbU1 + kbU2) =
      cup11 (ZMod 2) (TopCat.of KleinBottle) kbU1 kbU1 ∧
    cup11 (ZMod 2) (TopCat.of KleinBottle) (kbU1 + kbU2) kbU1 =
      cup11 (ZMod 2) (TopCat.of KleinBottle) kbU1 kbU1 ∧
    cup11 (ZMod 2) (TopCat.of KleinBottle) (kbU1 + kbU2) (kbU1 + kbU2) = 0
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [kb_cup11_add_right, kb_u1_cup_u2_eq_zero, add_zero]
  · rw [kb_cup11_add_left, kb_u2_cup_u1_eq_zero, add_zero]
  · rw [kb_cup11_add_left, kb_cup11_add_right, kb_cup11_add_right,
      kb_u1_cup_u2_eq_zero, kb_u2_cup_u1_eq_zero, kb_u2_cup_u2_eq_u1_cup_u1,
      add_zero, zero_add, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]

/-- Bijective `(ℤ/2ℤ)²`-parametrization of `H¹(K²; ℤ/2ℤ)` via `(α₁, β₁)`. -/
theorem kleinBottle_deg1_bij : Function.Bijective
    (fun p : ZMod 2 × ZMod 2 ↦ p.1 • kleinBottleAlpha + p.2 • kleinBottleBeta) := by
  let f : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] (TopCat.of KleinBottle).modTwoCohomology 1 :=
    { toFun := fun p ↦ p.1 • kleinBottleAlpha + p.2 • kleinBottleBeta
      map_add' := fun a b ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun r a ↦ by simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd,
        smul_add, smul_smul, smul_eq_mul] }
  have hinj : Function.Injective f := fun p₁ p₂ h ↦ by
    have hdiff : (p₁.1 - p₂.1) • kleinBottleAlpha + (p₁.2 - p₂.2) • kleinBottleBeta = 0 := by
      rw [sub_smul, sub_smul]; exact (sub_add_sub_comm _ _ _ _).trans (sub_eq_zero.2 h)
    have h1 : (p₁.1 - p₂.1) • kleinBottleGamma = 0 := by
      have hc := congrArg (fun u ↦ cup11 (ZMod 2) (TopCat.of KleinBottle) u kleinBottleBeta) hdiff
      change cup11 (ZMod 2) (TopCat.of KleinBottle)
          ((p₁.1 - p₂.1) • kleinBottleAlpha + (p₁.2 - p₂.2) • kleinBottleBeta)
          kleinBottleBeta =
        cup11 (ZMod 2) (TopCat.of KleinBottle) 0 kleinBottleBeta at hc
      have h0 : cup11 (ZMod 2) (TopCat.of KleinBottle) 0 kleinBottleBeta = 0 := by
        rw [← zero_smul (ZMod 2) kleinBottleAlpha, kb_cup11_smul_left, zero_smul]
      rw [kb_cup11_add_left, kb_cup11_smul_left, kb_cup11_smul_left,
        kleinBottle_cup_relations.2.1, kleinBottle_cup_relations.2.2.2, smul_zero, add_zero, h0]
        at hc
      exact hc
    have hp1 := sub_eq_zero.1 (zmod2_smul_eq_zero kleinBottleGamma_ne_zero _ h1)
    have hdiff' := hdiff; rw [hp1, sub_self, zero_smul, zero_add] at hdiff'
    have h2 : (p₁.2 - p₂.2) • kleinBottleGamma = 0 := by
      have hc := congrArg (fun u ↦ cup11 (ZMod 2) (TopCat.of KleinBottle) u kleinBottleAlpha) hdiff'
      have h0 : cup11 (ZMod 2) (TopCat.of KleinBottle) 0 kleinBottleAlpha = 0 := by
        rw [← zero_smul (ZMod 2) kleinBottleBeta, kb_cup11_smul_left, zero_smul]
      change cup11 (ZMod 2) (TopCat.of KleinBottle) ((p₁.2 - p₂.2) • kleinBottleBeta)
          kleinBottleAlpha =
        cup11 (ZMod 2) (TopCat.of KleinBottle) 0 kleinBottleAlpha at hc
      rw [kb_cup11_smul_left, kleinBottle_cup_relations.2.2.1, h0] at hc
      exact hc
    exact Prod.ext hp1 (sub_eq_zero.1 (zmod2_smul_eq_zero kleinBottleGamma_ne_zero _ h2))
  have hfin1 : Module.finrank (ZMod 2) ((TopCat.of KleinBottle).modTwoCohomology 1) = 2 := by
    rw [TopCat.finrank_singularCohomology (TopCat.of KleinBottle) (k := ZMod 2) 1,
      ← TauCeti.bettiNumber_def]
    exact MappingTorus.bettiNumber_zmod_two_kleinBottle_one
  have : Module.Finite (ZMod 2) ((TopCat.of KleinBottle).modTwoCohomology 1) :=
    Module.finite_of_finrank_pos (by omega)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_prod, Module.finrank_self, hfin1])).1 hinj⟩

/-- Bijective `(ℤ/2ℤ)`-parametrization of `H²(K²; ℤ/2ℤ)` via `γ₁`. -/
theorem kleinBottle_deg2_bij : Function.Bijective (fun c : ZMod 2 ↦ c • kleinBottleGamma) :=
  zmod2_bij_of_ne_zero (by
    rw [TopCat.finrank_singularCohomology (TopCat.of KleinBottle) (k := ZMod 2) 2,
      ← TauCeti.bettiNumber_def]
    exact MappingTorus.bettiNumber_zmod_two_kleinBottle_two) kleinBottleGamma_ne_zero

/-- Zeroth mod-`2` cohomology of the Klein bottle `K²`. -/
def kleinBottleModTwoZeroEquiv : (TopCat.of KleinBottle).modTwoCohomology 0 ≃ₗ[ZMod 2] ZMod 2 :=
  have := pathConnectedSpace_kleinBottle
  (pathConnectedCohomologyZeroUnitEquiv KleinBottle (ZMod 2)).1

/-- `kleinBottleModTwoZeroEquiv` sends the unit class `1 ∈ H⁰(K²; ℤ/2ℤ)` to `1 : ZMod 2`. -/
theorem kleinBottleModTwoZeroEquiv_one :
    kleinBottleModTwoZeroEquiv ((TopCat.of KleinBottle).singularCohomologyOne (ZMod 2)) = 1 :=
  have := pathConnectedSpace_kleinBottle
  (pathConnectedCohomologyZeroUnitEquiv KleinBottle (ZMod 2)).2

/-- First mod-`2` cohomology of the Klein bottle `K²`. -/
def kleinBottleModTwoOneEquiv :
    (TopCat.of KleinBottle).modTwoCohomology 1 ≃ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
  (LinearEquiv.ofBijective
    { toFun := fun p : ZMod 2 × ZMod 2 ↦ p.1 • kleinBottleAlpha + p.2 • kleinBottleBeta
      map_add' := fun a b ↦ by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := fun r a ↦ by simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd,
        smul_add, smul_smul, smul_eq_mul] } kleinBottle_deg1_bij).symm

/-- Second mod-`2` cohomology of the Klein bottle `K²`. -/
def kleinBottleModTwoTwoEquiv : (TopCat.of KleinBottle).modTwoCohomology 2 ≃ₗ[ZMod 2] ZMod 2 :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton (ZMod 2) _ kleinBottleGamma)
    kleinBottle_deg2_bij).symm

/-- Higher mod-`2` cohomology of the Klein bottle vanishes for all `n > 2`. -/
theorem isZero_kleinBottleModTwo_ge_three {n : ℕ} (hn : 2 < n) :
    Subsingleton ((TopCat.of KleinBottle).modTwoCohomology n) := by
  have := ModuleCat.isZero_iff_subsingleton.1 (MappingTorus.isZero_homology_of_gt (K := ZMod 2)
    (N := 1) kPhi (fun _ hk ↦ isZero_homology_circle_gt_one (ZMod 2) hk) (by omega))
  exact ((TopCat.of KleinBottle).singularCohomologyDualEquiv (k := ZMod 2) n).toEquiv.subsingleton

end KleinBottleModTwo

end

end Papers.arxiv_2212_04182
