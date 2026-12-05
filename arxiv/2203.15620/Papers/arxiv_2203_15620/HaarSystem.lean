module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel W. van Wyk and Dana P. Williams,
"Properties preserved by groupoid equivalence", arXiv:2203.15620 (v1),
https://arxiv.org/abs/2203.15620. Original paper copyright (c) 2022 Daniel W. van Wyk and
Dana P. Williams, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2203_15620.BlowUp
public import Papers.arxiv_2203_15620.FiberMeasureSystem

import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.Compact

/-!
# Left Haar Systems and Equivalence Invariance

This module formalizes left Haar systems on topological groupoids and the Haar-system equivalence
theorem in Section 5 (`\label{sec:integrable-groupoids}`, `main.tex:1316–1328`) of van Wyk and
Williams (*Properties preserved by groupoid equivalence*, `arXiv:2203.15620v1`):

1. **Left Haar systems and isomorphism transport**: `Papers.arxiv_2203_15620.HaarSystem`,
   `Papers.arxiv_2203_15620.HasHaarSystem`, and
   `Papers.arxiv_2203_15620.TopGroupoidIso.haarSystem`.
2. **Riesz measure bounds and second-countability of equivalences**:
   `Papers.arxiv_2203_15620.ContinuousFiberSystem.measure_isCompact_le_of_functional`,
   `Papers.arxiv_2203_15620.ContinuousFiberSystem.measure_closed_le_of_isCompact`,
   `Papers.arxiv_2203_15620.GroupoidEquivalence.secondCountableTopology`, and
   `Papers.arxiv_2203_15620.GroupoidEquivalence.exists_blowUpIso`.
3. **Blow-up and equivalence invariance of Haar systems (`\label{thm-haar}`)**:
   `Papers.arxiv_2203_15620.HaarSystem.blowUp`,
   `Papers.arxiv_2203_15620.HaarSystem.ofBlowUp`,
   `Papers.arxiv_2203_15620.hasHaarSystem_iff_blowUp`, and
   `Papers.arxiv_2203_15620.hasHaarSystem_iff_of_equivalence`.

## Main declarations

- `Papers.arxiv_2203_15620.HaarSystem`, `Papers.arxiv_2203_15620.HasHaarSystem`,
  `Papers.arxiv_2203_15620.TopGroupoidIso.haarSystem`,
  `Papers.arxiv_2203_15620.TopGroupoidIso.hasHaarSystem_iff`.
- `Papers.arxiv_2203_15620.GroupoidEquivalence.secondCountableTopology`,
  `Papers.arxiv_2203_15620.GroupoidEquivalence.exists_blowUpIso`.
- `Papers.arxiv_2203_15620.HaarSystem.blowUp`,
  `Papers.arxiv_2203_15620.HaarSystem.blowUp_functional_apply`,
  `Papers.arxiv_2203_15620.HaarSystem.ofBlowUp`,
  `Papers.arxiv_2203_15620.hasHaarSystem_iff_blowUp`,
  `Papers.arxiv_2203_15620.hasHaarSystem_iff_of_equivalence`.

## Source correspondence

- `\label{thm-haar}` (`main.tex:1323`):
  `Papers.arxiv_2203_15620.hasHaarSystem_iff_blowUp`,
  `Papers.arxiv_2203_15620.hasHaarSystem_iff_of_equivalence`.
-/

public section

namespace Papers.arxiv_2203_15620

open CategoryTheory Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open TauCeti (IsTopologicalGroupoid)
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal

local instance instLCObjOpenGroupoid {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G] : LocallyCompactSpace G :=
  IsOpenGroupoid.locallyCompactSpace_obj

local instance instT2ObjOpenGroupoid {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G] : T2Space G :=
  IsOpenGroupoid.t2Space_obj

local instance instLCTotOpenGroupoid {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G] :
    LocallyCompactSpace (Quiver.Total G) := IsOpenGroupoid.locallyCompactSpace_total

local instance instT2TotOpenGroupoid {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G] : T2Space (Quiver.Total G) :=
  IsOpenGroupoid.t2Space_total

section GroupoidHelpers

variable {C : Type*} [Category C]

private theorem total_comp_right_inv [IsGroupoid C] (b a : Quiver.Total C) (h : b.right = a.left) :
    (b.comp a h).comp ⟨a.right, a.left, inv a.hom⟩ (Quiver.Total.comp_right b a h) = b := by
  obtain ⟨u, v, f⟩ := b; obtain ⟨v', w, g⟩ := a; dsimp at h; subst h; simp [Quiver.Total.comp_def]

private theorem total_comp_inv_right [IsGroupoid C] (d a : Quiver.Total C) (h : d.right = a.right) :
    (d.comp ⟨a.right, a.left, inv a.hom⟩ h).comp a
      (Quiver.Total.comp_right d ⟨a.right, a.left, inv a.hom⟩ h) = d := by
  obtain ⟨u, w, f⟩ := d; obtain ⟨v, w', g⟩ := a; dsimp at h; subst h; simp [Quiver.Total.comp_def]

private noncomputable def mulRightHomeomorph [IsGroupoid C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsTopologicalGroupoid C] (a : Quiver.Total C) :
    ↥{ b : Quiver.Total C | b.right = a.left } ≃ₜ ↥{ d : Quiver.Total C | d.right = a.right } where
  toFun b := ⟨b.1.comp a b.2, Quiver.Total.comp_right b.1 a b.2⟩
  invFun d := ⟨d.1.comp ⟨a.right, a.left, inv a.hom⟩ d.2,
    Quiver.Total.comp_right d.1 ⟨a.right, a.left, inv a.hom⟩ d.2⟩
  left_inv b := Subtype.ext (total_comp_right_inv b.1 a b.2)
  right_inv d := Subtype.ext (total_comp_inv_right d.1 a d.2)
  continuous_toFun := continuous_induced_rng.mpr (IsTopologicalGroupoid.continuous_comp.comp
    ((continuous_subtype_val.prodMk continuous_const).subtype_mk fun b ↦ b.2))
  continuous_invFun := continuous_induced_rng.mpr (IsTopologicalGroupoid.continuous_comp.comp
    ((continuous_subtype_val.prodMk continuous_const).subtype_mk fun d ↦ d.2))

end GroupoidHelpers

/-! ### 1. Left Haar Systems and Isomorphism Transport -/

/-- A left Haar system on a topological groupoid `G` (`main.tex:1329`): a continuous full fiber
system `λ = {λ^u}_{u ∈ G^{(0)}}` for the range map `Quiver.Total.right : Quiver.Total G → G`
that is left-invariant under arrow composition
(`∫ φ(b · a) dλ^{a.left}(b) = ∫ φ(c) dλ^{a.right}(c)`). -/
@[ext]
structure HaarSystem (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    extends ContinuousFiberSystem (Quiver.Total.right : Quiver.Total G → G) where
  /-- Left-invariance of the fiber functionals along arrow composition. -/
  left_invariant : ∀ (a : Quiver.Total G) (φ ψ : C_c(Quiver.Total G, ℝ)),
      (∀ b : Quiver.Total G, (hb : a.left = b.right) → ψ b = φ (b.comp a hb.symm)) →
      functional a.right φ = functional a.left ψ

/-- A topological groupoid `G` admits a left Haar system (`main.tex:1324`). -/
def HasHaarSystem (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] : Prop := Nonempty (HaarSystem G)

@[simp, grind =]
theorem hasHaarSystem_iff (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] :
    HasHaarSystem G ↔ Nonempty (HaarSystem G) := Iff.rfl

/-- Right-translating by `a⁻¹` preserves the Haar system functional
(`λ^{a.left}(φ) = λ^{a.right}(ψ)` when `ψ b = φ (b · a⁻¹)` for `b.right = a.right`). -/
theorem HaarSystem.left_invariant_inv {G : Type*} [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    (μ : HaarSystem G) (a : Quiver.Total G) (φ ψ : C_c(Quiver.Total G, ℝ))
    (h : ∀ b : Quiver.Total G, (hb : a.right = b.right) →
      ψ b = φ (b.comp ⟨a.right, a.left, inv a.hom⟩ hb.symm)) :
    μ.functional a.left φ = μ.functional a.right ψ :=
  μ.left_invariant ⟨a.right, a.left, inv a.hom⟩ φ ψ fun b hb ↦ h b hb

/-- Pullback of a compactly supported continuous real function along a closed embedding. -/
def pullbackCcOfClosedEmbedding {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {g : A → B} (hg : IsClosedEmbedding g) (f : C_c(B, ℝ)) : C_c(A, ℝ) where
  toFun a := f (g a)
  continuous_toFun := f.continuous.comp hg.continuous
  hasCompactSupport' := f.hasCompactSupport.comp_isClosedEmbedding hg

@[simp, grind =]
theorem pullbackCcOfClosedEmbedding_apply {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {g : A → B} (hg : IsClosedEmbedding g) (f : C_c(B, ℝ)) (a : A) :
    pullbackCcOfClosedEmbedding hg f a = f (g a) := by exact rfl

private def ccMinNonneg {A : Type*} [TopologicalSpace A] [T2Space A] (f : C_c(A, ℝ)) (g : A → ℝ)
    (hg_cont : Continuous g) (hg_nn : ∀ a, 0 ≤ g a) : C_c(A, ℝ) where
  toFun a := min (f a) (g a)
  continuous_toFun := f.continuous.min hg_cont
  hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport
    fun a ha ↦ subset_tsupport _ fun h0 ↦ ha (by
      change min (f a) (g a) = 0; rw [h0]; exact min_eq_left (hg_nn a))

/-- Fiberwise congruence of `S.functional y` on functions agreeing on `f ⁻¹' {y}`. -/
theorem ContinuousFiberSystem.functional_congr_fiber {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (S : ContinuousFiberSystem f) (y : Y) (φ ψ : C_c(X, ℝ))
    (h : ∀ x, f x = y → φ x = ψ x) : S.functional y φ = S.functional y ψ :=
  sub_eq_zero.mp ((map_sub (S.functional y) φ ψ).symm.trans
    (S.eq_zero_of_eq_zero_on_fiber y _ fun x hx ↦ sub_eq_zero.mpr (h x hx)))

namespace TopGroupoidIso

section HaarTransport

variable {G H : Type*} [Category G] [IsGroupoid G] [Category H] [IsGroupoid H]
  [TopologicalSpace G] [TopologicalSpace H]
  [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]

omit [IsGroupoid G] [IsGroupoid H] in
/-- Pullback of a compactly supported continuous function on `Quiver.Total H` along a topological
groupoid isomorphism `e : TopGroupoidIso G H`. -/
def pullbackTotalCc (e : TopGroupoidIso G H) (ψ : C_c(Quiver.Total H, ℝ)) :
    C_c(Quiver.Total G, ℝ) :=
  pullbackCcOfClosedEmbedding e.totalHomeomorph.isClosedEmbedding ψ

omit [IsGroupoid G] [IsGroupoid H] in
@[simp]
theorem pullbackTotalCc_apply (e : TopGroupoidIso G H) (ψ : C_c(Quiver.Total H, ℝ))
    (a : Quiver.Total G) : e.pullbackTotalCc ψ a = ψ (e.totalHomeomorph a) := by exact rfl

omit [IsGroupoid G] [IsGroupoid H] in
private theorem totalHomeomorph_comp (e : TopGroupoidIso G H) (b a : Quiver.Total G)
    (h : b.right = a.left) : e.totalHomeomorph (b.comp a h) =
      (e.totalHomeomorph b).comp (e.totalHomeomorph a) (congrArg e.objHomeomorph h) := by
  obtain ⟨u, v, f⟩ := b; obtain ⟨v', w, g⟩ := a; dsimp only at h; subst h
  simp [Quiver.Total.comp_def, e.totalHomeomorph_apply, Prefunctor.mapTotal_mk]

/-- Transport a `HaarSystem` forward along a topological groupoid isomorphism
`e : TopGroupoidIso G H`. -/
def haarSystem (e : TopGroupoidIso G H) (μ : HaarSystem G) : HaarSystem H where
  toContinuousFiberSystem :=
    { functional := fun v ↦ PositiveLinearMap.mk₀
        { toFun := fun ψ ↦ μ.functional (e.objHomeomorph.symm v) (e.pullbackTotalCc ψ)
          map_add' := fun ψ₁ ψ₂ ↦ by
            rw [show e.pullbackTotalCc (ψ₁ + ψ₂) =
              e.pullbackTotalCc ψ₁ + e.pullbackTotalCc ψ₂ by ext; simp, map_add]
          map_smul' := fun c ψ ↦ by
            rw [show e.pullbackTotalCc (c • ψ) = c • e.pullbackTotalCc ψ by ext; simp, map_smul]
            simp }
        (fun ψ hψ ↦ (μ.functional (e.objHomeomorph.symm v)).map_nonneg
          (CompactlySupportedContinuousMap.le_def.mpr fun a ↦ by
            simpa [pullbackTotalCc_apply] using hψ (e.totalHomeomorph a)))
      continuous_apply := fun ψ ↦
        (μ.continuous_apply (e.pullbackTotalCc ψ)).comp e.objHomeomorph.symm.continuous
      eq_zero_of_eq_zero_on_fiber := fun v ψ hψ ↦
        μ.eq_zero_of_eq_zero_on_fiber (e.objHomeomorph.symm v) (e.pullbackTotalCc ψ) fun a ha ↦ by
          rw [pullbackTotalCc_apply]
          exact hψ (e.totalHomeomorph a)
            (by rw [← e.objHomeomorph_right, ha, e.objHomeomorph.apply_symm_apply])
      pos_of_pos_on_fiber := fun v ψ hψ ⟨b₀, hb₀v, hb₀_pos⟩ ↦
        μ.pos_of_pos_on_fiber (e.objHomeomorph.symm v) (e.pullbackTotalCc ψ)
          (fun a ↦ by simpa [pullbackTotalCc_apply] using hψ (e.totalHomeomorph a))
          ⟨e.totalHomeomorph.symm b₀, e.objHomeomorph.injective
            (by rw [e.objHomeomorph_right, e.totalHomeomorph.apply_symm_apply, hb₀v,
              e.objHomeomorph.apply_symm_apply]),
            by simpa [pullbackTotalCc_apply] using hb₀_pos⟩ }
  left_invariant b φ ψ h := by
    let a : Quiver.Total G := e.totalHomeomorph.symm b
    refine μ.left_invariant a (e.pullbackTotalCc φ) (e.pullbackTotalCc ψ) fun d hd ↦ ?_
    have hb_d : b.left = (e.totalHomeomorph d).right := by
      rw [← e.objHomeomorph_right, ← hd]; exact (e.objHomeomorph.apply_symm_apply b.left).symm
    simp only [pullbackTotalCc_apply, h (e.totalHomeomorph d) hb_d, totalHomeomorph_comp]; congr 1
    have hcomp : ∀ (x y : Quiver.Total H) (hx : x.right = y.left) (hy : y = b),
        x.comp y hx = x.comp b (hx.trans (congrArg Quiver.Total.left hy)) := by
      rintro _ _ _ rfl; rfl
    exact (hcomp (e.totalHomeomorph d) (e.totalHomeomorph a) (congrArg e.objHomeomorph hd.symm)
      (e.totalHomeomorph.apply_symm_apply b)).symm

@[simp]
theorem haarSystem_functional (e : TopGroupoidIso G H) (μ : HaarSystem G) (v : H)
    (ψ : C_c(Quiver.Total H, ℝ)) :
    (e.haarSystem μ).functional v ψ = μ.functional (e.objHomeomorph.symm v) (e.pullbackTotalCc ψ) :=
  by exact rfl

/-- Topological groupoid isomorphism preserves `HasHaarSystem`. -/
theorem hasHaarSystem_iff (e : TopGroupoidIso G H) : HasHaarSystem G ↔ HasHaarSystem H :=
  ⟨fun ⟨μ⟩ ↦ ⟨e.haarSystem μ⟩, fun ⟨ν⟩ ↦ ⟨e.symm.haarSystem ν⟩⟩

end HaarTransport

end TopGroupoidIso

/-! ### 2. Riesz Measure Bounds and Second-Countability of Equivalences -/

section MeasureBounds

variable {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y]

/-- Upper bound for `S.measure y K` on a compact set `K ⊆ X` via a compactly supported test
function `Φ ≥ 0` with `1 ≤ Φ` on `K`. -/
theorem ContinuousFiberSystem.measure_isCompact_le_of_functional {f : X → Y}
    (S : ContinuousFiberSystem f) (y : Y) {K : Set X} (hK : IsCompact K)
    {Φ : C_c(X, ℝ)} (hΦ_nn : ∀ x, 0 ≤ Φ x) (hΦ_ge : ∀ x ∈ K, 1 ≤ Φ x) {M : ℝ≥0}
    (hM : S.functional y Φ ≤ M) : S.measure y K ≤ M := by
  let Φ₁ := ccMinNonneg Φ (fun _ ↦ (1 : ℝ)) continuous_const fun _ ↦ zero_le_one
  have hle1 : S.measure y K ≤ ENNReal.ofReal (S.functional y Φ₁) :=
    RealRMK.rieszMeasure_le_of_eq_one (S.functional y)
      (fun x ↦ show 0 ≤ min (Φ x) 1 from le_min (hΦ_nn x) zero_le_one)
      hK (fun x hx ↦ show min (Φ x) 1 = 1 from min_eq_right (hΦ_ge x hx))
  have hle2 : S.functional y Φ₁ ≤ S.functional y Φ := OrderHomClass.mono (S.functional y)
    (CompactlySupportedContinuousMap.le_def.mpr fun x ↦ show min (Φ x) 1 ≤ Φ x from min_le_left _ _)
  exact hle1.trans ((ENNReal.ofReal_le_ofReal (hle2.trans hM)).trans_eq ENNReal.ofReal_coe_nnreal)

/-- In a second countable locally compact Hausdorff space, `S.measure y F ≤ M` for a closed set
`F` follows from the bound on every compact subset `K ⊆ F`. -/
theorem ContinuousFiberSystem.measure_closed_le_of_isCompact [SecondCountableTopology X]
    {f : X → Y} (S : ContinuousFiberSystem f) (y : Y) {F : Set X} (hF : IsClosed F)
    {M : ℝ≥0} (hK_bound : ∀ K : Set X, K ⊆ F → IsCompact K → S.measure y K ≤ M) :
    S.measure y F ≤ M := by
  rcases isEmpty_or_nonempty X with _ | _
  · rw [Set.eq_empty_of_isEmpty F, measure_empty]; exact bot_le
  let L : CompactExhaustion X := CompactExhaustion.choice X
  have hunion : F = ⋃ n : ℕ, (F ∩ L n) := by
    ext x; simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun hx ↦ ⟨L.find x, hx, L.mem_find x⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  have hmono : Monotone (fun n : ℕ ↦ F ∩ L n) :=
    fun _ _ hmn ↦ inter_subset_inter_right F (L.subset hmn)
  rw [hunion]
  exact le_of_tendsto (MeasureTheory.tendsto_measure_iUnion_atTop hmono)
    (Eventually.of_forall fun n ↦ hK_bound (F ∩ L n) inter_subset_left
      ((L.isCompact n).inter_left hF))

end MeasureBounds

private lemma secondCountableTopology_of_compact_metric (M : Type*) [MetricSpace M]
    [CompactSpace M] : SecondCountableTopology M := by
  choose sn hsn using fun n : ℕ ↦ isCompact_univ.elim_finite_subcover
    (fun x : M ↦ Metric.ball x (1 / ((n : ℝ) + 1))) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by positivity)⟩)
  have hsep : SeparableSpace M := ⟨⟨⋃ n : ℕ, (sn n : Set M),
    countable_iUnion fun n ↦ (sn n).finite_toSet.countable, by
      rw [dense_iff_inter_open]; intro U hU ⟨z, hzU⟩
      obtain ⟨ε, hε, hballU⟩ := Metric.isOpen_iff.mp hU z hzU
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
      have hlt : 1 / ((n : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 < ↑n * ε := (div_lt_iff₀ hε).mp hn; nlinarith
      obtain ⟨x, hxs, hzx⟩ := mem_iUnion₂.mp (hsn n (mem_univ z))
      exact ⟨x, hballU (by rw [Metric.mem_ball, dist_comm]; exact lt_trans hzx hlt),
        mem_iUnion.mpr ⟨n, Finset.mem_coe.mpr hxs⟩⟩⟩⟩
  exact UniformSpace.secondCountable_of_separable M

private lemma top_eq_of_compact_t2_id {M : Type*} (t₁ t₂ : TopologicalSpace M)
    (hcomp : @CompactSpace M t₁) (ht₂ : @T2Space M t₂) (hid : @Continuous M M t₁ t₂ id) :
    t₁ = t₂ := by
  ext U; refine ⟨fun hU ↦ ?_, fun hU ↦ @Continuous.isOpen_preimage M M t₁ t₂ id hid U hU⟩
  have hUc_closed : @IsClosed M t₁ Uᶜ := @IsOpen.isClosed_compl M t₁ U hU
  have hUc_comp : @IsCompact M t₁ Uᶜ := @IsClosed.isCompact M t₁ Uᶜ hcomp hUc_closed
  have himg : @IsCompact M t₂ (id '' Uᶜ) := @IsCompact.image M M t₁ t₂ Uᶜ id hUc_comp hid
  rw [Set.image_id] at himg
  have hUc_closed₂ : @IsClosed M t₂ Uᶜ := @IsCompact.isClosed M t₂ ht₂ Uᶜ himg
  exact compl_compl U ▸ @IsClosed.isOpen_compl M t₂ Uᶜ hUc_closed₂

private lemma secondCountableTopology_of_compactSpace_zero_diag (M : Type*)
    [tM : TopologicalSpace M] [hcomp : CompactSpace M] [T2Space M] (Ψ : C(M × M, ℝ))
    (hdiag : ∀ x y : M, Ψ (x, y) = 0 ↔ x = y) : SecondCountableTopology M := by
  rcases isEmpty_or_nonempty M with _ | hM_ne
  · infer_instance
  have : Nonempty M := hM_ne; obtain ⟨x₀⟩ := hM_ne
  let d : M → M → ℝ := fun x y ↦ sSup (Set.range fun z : M ↦ |Ψ (x, z) - Ψ (y, z)|)
  have hbnd : ∀ x y : M, BddAbove (Set.range fun z : M ↦ |Ψ (x, z) - Ψ (y, z)|) := fun x y ↦
    (isCompact_range (Continuous.abs
      ((Ψ.continuous.comp (continuous_const.prodMk continuous_id)).sub
      (Ψ.continuous.comp (continuous_const.prodMk continuous_id))))).bddAbove
  have hle_d : ∀ x y z : M, |Ψ (x, z) - Ψ (y, z)| ≤ d x y :=
    fun x y z ↦ le_csSup (hbnd x y) ⟨z, rfl⟩
  let ms : MetricSpace M :=
    { dist := d, dist_self := fun x ↦ le_antisymm
        (csSup_le (Set.range_nonempty _) (by rintro _ ⟨z, rfl⟩; simp))
        ((abs_nonneg _).trans (hle_d x x x₀))
      dist_comm := fun x y ↦ by dsimp [d]; congr 1; ext r; simp only [mem_range, abs_sub_comm]
      dist_triangle := fun x y z ↦ csSup_le (Set.range_nonempty _) (by
        rintro _ ⟨w, rfl⟩; exact (abs_sub_le (Ψ (x, w)) (Ψ (y, w)) (Ψ (z, w))).trans
          (add_le_add (hle_d x y w) (hle_d y z w)))
      eq_of_dist_eq_zero := fun {x y} h0 ↦ (hdiag x y).mp ((hdiag y y).mpr rfl ▸
        sub_eq_zero.mp (abs_nonpos_iff.mp (h0 ▸ hle_d x y y))) }
  have hid_cont : @Continuous M M tM ms.toUniformSpace.toTopologicalSpace id := by
    rw [@continuous_def M M tM ms.toUniformSpace.toTopologicalSpace]; intro U hU
    rw [@isOpen_iff_mem_nhds M tM]; intro a ha
    obtain ⟨ε, hε, hballU⟩ := (@Metric.isOpen_iff M ms.toPseudoMetricSpace U).mp hU a ha
    let O : Set (M × M) := { p | |Ψ (p.1, p.2) - Ψ (a, p.2)| < ε / 2 }
    have hO_open : IsOpen O := isOpen_lt (Continuous.abs
      ((Ψ.continuous.comp (continuous_fst.prodMk continuous_snd)).sub
        (Ψ.continuous.comp (continuous_const.prodMk continuous_snd)))) continuous_const
    obtain ⟨V, _, hV_open, _, haV, hunivW, hVW⟩ := @generalized_tube_lemma M M tM tM {a}
      (@isCompact_singleton M tM a) univ (@isCompact_univ M tM _) O hO_open
      (by rintro ⟨x, z⟩ ⟨rfl, _⟩; simp [O, half_pos hε])
    refine Filter.mem_of_superset (@IsOpen.mem_nhds M tM _ _ hV_open (haV rfl)) fun x hxV ↦
      hballU (lt_of_le_of_lt (csSup_le (Set.range_nonempty _) (by
        rintro _ ⟨z, rfl⟩
        have hmem : (x, z) ∈ O := hVW ⟨hxV, hunivW (mem_univ z)⟩
        exact le_of_lt hmem)) (half_lt_self hε))
  have ht2 : @T2Space M ms.toUniformSpace.toTopologicalSpace :=
    @T2Space.mk M ms.toUniformSpace.toTopologicalSpace fun x y hxy ↦ by
      have hd_pos : 0 < ms.dist x y := lt_of_le_of_ne (@dist_nonneg M ms.toPseudoMetricSpace _ _)
        (Ne.symm fun h0 ↦ hxy (ms.eq_of_dist_eq_zero h0))
      refine ⟨@Metric.ball M ms.toPseudoMetricSpace x (ms.dist x y / 3),
        @Metric.ball M ms.toPseudoMetricSpace y (ms.dist x y / 3),
        @Metric.isOpen_ball M ms.toPseudoMetricSpace _ _,
        @Metric.isOpen_ball M ms.toPseudoMetricSpace _ _,
        @Metric.mem_ball_self M ms.toPseudoMetricSpace x (ms.dist x y / 3) (by linarith),
        @Metric.mem_ball_self M ms.toPseudoMetricSpace y (ms.dist x y / 3) (by linarith),
        Set.disjoint_left.mpr fun z hzx hzy ↦ ?_⟩
      change ms.dist z x < ms.dist x y / 3 at hzx; change ms.dist z y < ms.dist x y / 3 at hzy
      have htri : ms.dist x y ≤ ms.dist x z + ms.dist z y := ms.dist_triangle x z y
      rw [ms.dist_comm x z] at htri; linarith
  rw [top_eq_of_compact_t2_id tM ms.toUniformSpace.toTopologicalSpace hcomp ht2 hid_cont]
  have huniv_c : @IsCompact M ms.toUniformSpace.toTopologicalSpace univ :=
    Set.image_id (s := (univ : Set M)) ▸ @IsCompact.image M M tM
      ms.toUniformSpace.toTopologicalSpace univ id (@isCompact_univ M tM _) hid_cont
  exact @secondCountableTopology_of_compact_metric M ms
    (@CompactSpace.mk M ms.toUniformSpace.toTopologicalSpace huniv_c)

/-- The unit space `G` of a topological groupoid with second countable arrow space
`Quiver.Total G` is second countable. -/
theorem secondCountableTopology_obj_of_total (G : Type*) [Category G] [IsGroupoid G]
    [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsTopologicalGroupoid G]
    [SecondCountableTopology (Quiver.Total G)] : SecondCountableTopology G :=
  (IsTopologicalGroupoid.isEmbedding_unit (C := G)).secondCountableTopology

section SecondCountableEquivalence

variable {G H : Type*} [Category G] [IsGroupoid G] [Category H] [IsGroupoid H]
  [TopologicalSpace G] [TopologicalSpace H]
  [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]

/-- Any equivalence space `Z` between second countable open groupoids `G` and `H` is second
countable. -/
theorem GroupoidEquivalence.secondCountableTopology [IsOpenGroupoid G] [IsOpenGroupoid H]
    [SecondCountableTopology (Quiver.Total G)] [SecondCountableTopology (Quiver.Total H)]
    {Z : Type*} [TopologicalSpace Z] (E : GroupoidEquivalence G H Z) :
    SecondCountableTopology Z := by
  have := secondCountableTopology_obj_of_total G
  have := E.locallyCompactSpace; have := E.t2Space; rcases isEmpty_or_nonempty Z with _ | hZ_ne
  · infer_instance
  obtain ⟨z₀⟩ := hZ_ne; have : Nonempty G := ⟨E.left.anchor z₀⟩
  have : Nonempty (Quiver.Total H) := ⟨⟨E.right.anchor z₀, E.right.anchor z₀, 𝟙 _⟩⟩
  let _ : MetricSpace G := TopologicalSpace.metrizableSpaceMetric G
  let _ : MetricSpace (Quiver.Total H) := TopologicalSpace.metrizableSpaceMetric (Quiver.Total H)
  have hK_sc : ∀ K : Set Z, IsCompact K → SecondCountableTopology ↥K := fun K hK ↦ by
    have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
    let P_K : Set (↥K × ↥K) := { p | E.left.anchor p.1.1 = E.left.anchor p.2.1 }
    have hP_closed : IsClosed P_K := isClosed_eq
      (E.left.continuous_anchor.comp (continuous_subtype_val.comp continuous_fst))
      (E.left.continuous_anchor.comp (continuous_subtype_val.comp continuous_snd))
    let toOrb : ↥P_K → { pair : Z × Z // E.right.orbitSetoid pair.1 pair.2 } := fun p ↦
      ⟨(p.1.1.1, p.1.2.1), (E.left_anchor_eq_iff _ _).mp p.2⟩
    have htoOrb : Continuous toOrb := continuous_induced_rng.mpr
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
    let unitH : ↥P_K → Quiver.Total H :=
      fun p ↦ ⟨E.right.anchor p.1.1.1, E.right.anchor p.1.1.1, 𝟙 _⟩
    have hunitH : Continuous unitH := IsTopologicalGroupoid.continuous_unit.comp
      (E.right.continuous_anchor.comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))
    let dTrans : C(↥P_K, ℝ) :=
      { toFun := fun p ↦ dist (E.right.trans (toOrb p)) (unitH p), continuous_toFun :=
          ((E.right.continuous_trans E.right_free E.right_proper).comp htoOrb).dist hunitH }
    obtain ⟨F, hF_eq⟩ := dTrans.exists_restrict_eq hP_closed; let Ψ : C(↥K × ↥K, ℝ) :=
      { toFun := fun p ↦ dist (E.left.anchor p.1.1) (E.left.anchor p.2.1) + |F p|
        continuous_toFun :=
          ((E.left.continuous_anchor.comp (continuous_subtype_val.comp continuous_fst)).dist
            (E.left.continuous_anchor.comp (continuous_subtype_val.comp continuous_snd))).add
            F.continuous.abs }
    refine secondCountableTopology_of_compactSpace_zero_diag ↥K Ψ fun k₁ k₂ ↦ ⟨fun h0 ↦ ?_, ?_⟩
    · have h1 : 0 ≤ dist (E.left.anchor k₁.1) (E.left.anchor k₂.1) := dist_nonneg
      have h2 : 0 ≤ |F (k₁, k₂)| := abs_nonneg _
      change dist (E.left.anchor k₁.1) (E.left.anchor k₂.1) + |F (k₁, k₂)| = 0 at h0
      have hanch : E.left.anchor k₁.1 = E.left.anchor k₂.1 := dist_eq_zero.mp (by linarith)
      have hF0 : F (k₁, k₂) = 0 := abs_eq_zero.mp (by linarith)
      have htr : E.right.trans (toOrb ⟨(k₁, k₂), hanch⟩) = unitH ⟨(k₁, k₂), hanch⟩ :=
        dist_eq_zero.mp ((DFunLike.congr_fun hF_eq ⟨(k₁, k₂), hanch⟩).symm.trans
          ((ContinuousMap.restrict_apply F P_K ⟨(k₁, k₂), hanch⟩).trans hF0))
      have hact' : E.right.smul k₁.1 (unitH ⟨(k₁, k₂), hanch⟩) rfl = k₂.1 :=
        (by congr 1; exact htr.symm : E.right.smul k₁.1 (unitH ⟨(k₁, k₂), hanch⟩) rfl =
          E.right.smul k₁.1 (E.right.trans (toOrb ⟨(k₁, k₂), hanch⟩))
            (E.right.trans_right (toOrb ⟨(k₁, k₂), hanch⟩))).trans
          (E.right.trans_smul (toOrb ⟨(k₁, k₂), hanch⟩))
      exact Subtype.ext ((E.right.act_one k₁.1).symm.trans hact')
    · rintro rfl; have htr : E.right.trans (toOrb ⟨(k₁, k₁), rfl⟩) = unitH ⟨(k₁, k₁), rfl⟩ :=
        (E.right.trans_unique E.right_free (toOrb ⟨(k₁, k₁), rfl⟩)
          (unitH ⟨(k₁, k₁), rfl⟩) rfl (E.right.act_one k₁.1)).symm
      have hF0 : F (k₁, k₁) = 0 := by
        rw [← ContinuousMap.restrict_apply F P_K ⟨(k₁, k₁), rfl⟩,
          DFunLike.congr_fun hF_eq ⟨(k₁, k₁), rfl⟩]; dsimp [dTrans]; rw [htr, dist_self]
      change dist (E.left.anchor k₁.1) (E.left.anchor k₁.1) + |F (k₁, k₁)| = 0
      rw [dist_self, hF0]; norm_num
  let LG := CompactExhaustion.choice G; let LH := CompactExhaustion.choice (Quiver.Total H)
  choose C hC_comp hC_nhds using fun z : Z ↦ exists_compact_mem_nhds z
  have hA : ∀ n : ℕ, ∃ A : Set Z, IsCompact A ∧ LG n ⊆ E.left.anchor '' A := fun n ↦ by
    obtain ⟨s, hs⟩ := (LG.isCompact n).elim_finite_subcover
      (fun z : Z ↦ E.left.anchor '' interior (C z))
      (fun _ ↦ E.isOpenMap_left_anchor _ isOpen_interior) fun u _ ↦ by
        obtain ⟨z, rfl⟩ := E.surjective_left_anchor u
        exact mem_iUnion.mpr ⟨z, z, mem_of_mem_nhds (interior_mem_nhds.mpr (hC_nhds z)), rfl⟩
    refine ⟨⋃ z ∈ s, C z, s.finite_toSet.isCompact_biUnion fun z _ ↦ hC_comp z, fun u hu ↦ ?_⟩
    obtain ⟨z, hzs, w, hw_int, rfl⟩ := mem_iUnion₂.mp (hs hu)
    exact ⟨w, mem_biUnion hzs (interior_subset hw_int), rfl⟩
  choose A hA_comp hA_cov using hA; let R : ℕ × ℕ → Set (Z × Quiver.Total H) := fun p ↦
    (A p.1 ×ˢ LH p.2) ∩ { q | E.right.anchor q.1 = q.2.right }
  have hR_comp : ∀ p : ℕ × ℕ, IsCompact (R p) := fun p ↦
    ((hA_comp p.1).prod (LH.isCompact p.2)).inter_right
      (isClosed_eq (E.right.continuous_anchor.comp continuous_fst)
        (IsTopologicalGroupoid.continuous_target.comp continuous_snd))
  have hCset_comp : ∀ p : ℕ × ℕ,
      IsCompact (Set.range fun q : ↥(R p) ↦ E.right.smul q.1.1 q.1.2 q.2.2) := fun p ↦ by
    have : CompactSpace ↥(R p) := isCompact_iff_compactSpace.mp (hR_comp p)
    exact isCompact_range
      (E.right.continuous_act.comp (continuous_subtype_val.subtype_mk (fun q : ↥(R p) ↦ q.2.2)))
  choose W hW_open hCW _ hW_comp using fun p : ℕ × ℕ ↦
    exists_open_between_and_isCompact_closure (hCset_comp p) isOpen_univ (subset_univ _)
  have hW_cov : (⋃ p : ℕ × ℕ, W p) = univ := by
    ext z; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨w, hwA, hw_anch⟩ := hA_cov (LG.find (E.left.anchor z)) (LG.mem_find _)
    obtain ⟨b, hb, hact⟩ := (E.left_anchor_eq_iff w z).mp hw_anch
    exact ⟨(LG.find (E.left.anchor z), LH.find b), hCW _ ⟨⟨(w, b), ⟨hwA, LH.mem_find b⟩, hb⟩, hact⟩⟩
  have hW_basis : ∀ p : ℕ × ℕ, ∃ B : Set (Set Z), B.Countable ∧ (∀ U ∈ B, IsOpen U ∧ U ⊆ W p) ∧
      ∀ (U : Set Z) (z : Z), IsOpen U → z ∈ U → z ∈ W p → ∃ V ∈ B, z ∈ V ∧ V ⊆ U := fun p ↦ by
    have : SecondCountableTopology ↥(closure (W p)) := hK_sc _ (hW_comp p)
    let incl : ↥(W p) → ↥(closure (W p)) := fun x ↦ ⟨x.1, subset_closure x.2⟩
    have hincl : IsInducing incl :=
      IsInducing.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
        IsInducing.subtypeVal
    have : SecondCountableTopology ↥(W p) := hincl.secondCountableTopology
    obtain ⟨ℬ, hℬ_cnt, _, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis ↥(W p)
    refine ⟨(fun O : Set ↥(W p) ↦ Subtype.val '' O) '' ℬ, hℬ_cnt.image _, ?_, ?_⟩
    · rintro _ ⟨O, hOℬ, rfl⟩
      exact ⟨(hW_open p).isOpenEmbedding_subtypeVal.isOpenMap O (hℬ_basis.isOpen hOℬ),
        Subtype.coe_image_subset _ _⟩
    · intro U z hU hzU hzW
      obtain ⟨O, hOℬ, hzO, hOU⟩ := hℬ_basis.exists_subset_of_mem_open (a := ⟨z, hzW⟩) hzU
        (hU.preimage continuous_subtype_val)
      exact ⟨Subtype.val '' O, ⟨O, hOℬ, rfl⟩, ⟨⟨z, hzW⟩, hzO, rfl⟩,
        by rintro _ ⟨x, hxO, rfl⟩; exact hOU hxO⟩
  choose Bp hBp_cnt hBp_open hBp_cov using hW_basis
  refine ⟨⟨⋃ p : ℕ × ℕ, Bp p, countable_iUnion hBp_cnt, (isTopologicalBasis_of_isOpen_of_nhds
    (fun U hU ↦ by obtain ⟨p, hp⟩ := mem_iUnion.mp hU; exact (hBp_open p U hp).1)
    (fun z U hzU hU ↦ by
      obtain ⟨p, hzWp⟩ := mem_iUnion.mp (hW_cov ▸ mem_univ z)
      obtain ⟨V, hVp, hzV, hVU⟩ := hBp_cov p U z hU hzU hzWp
      exact ⟨V, mem_iUnion.mpr ⟨p, hVp⟩, hzV, hVU⟩)).eq_generateFrom⟩⟩

private theorem homOfEq_comp_homOfEq' {C : Type*} [Category C] {X Y Z X' Y' Z' : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hX : X = X') (hY : Y = Y') (hZ : Z = Z') :
    Quiver.homOfEq (f ≫ g) hX hZ = Quiver.homOfEq f hX hY ≫ Quiver.homOfEq g hY hZ := by
  subst hX hY hZ; rfl

private theorem homOfEq_id_eq_id' {C : Type*} [Category C] {X X' : C} (hX : X = X') :
    Quiver.homOfEq (𝟙 X) hX hX = 𝟙 X' := by
  subst hX; rfl

/-- Any `(G, H)`-equivalence `E` on `Z` induces a topological groupoid isomorphism between the
anchor blow-ups `BlowUp G E.left.anchor` and `BlowUp H E.right.anchor`. -/
theorem GroupoidEquivalence.exists_blowUpIso [IsTopologicalGroupoid G]
    [IsTopologicalGroupoid H] {Z : Type*} [TopologicalSpace Z] (E : GroupoidEquivalence G H Z) :
    Nonempty (TopGroupoidIso (BlowUp G E.left.anchor) (BlowUp H E.right.anchor)) := by
  have := E.locallyCompactSpace; have := E.t2Space
  have := InducedCategory.isTopologicalGroupoid_of_continuous E.left.continuous_anchor
  have := InducedCategory.isTopologicalGroupoid_of_continuous E.right.continuous_anchor
  let fwdPair : ∀ {z w : Z}, (E.left.anchor z ⟶ E.left.anchor w) →
      { pair : Z × Z // E.right.orbitSetoid pair.1 pair.2 } := fun {z w} γhom ↦
    ⟨(w, E.left.smul ⟨E.left.anchor z, E.left.anchor w, γhom⟩ z rfl),
      (E.left_anchor_eq_iff w _).mp
        (E.left.anchor_smul ⟨E.left.anchor z, E.left.anchor w, γhom⟩ z rfl).symm⟩
  have hfwd_l : ∀ {z w : Z} (γhom : E.left.anchor z ⟶ E.left.anchor w),
      (E.right.trans (fwdPair γhom)).left = E.right.anchor z := fun {z w} γhom ↦
    (E.right.anchor_smul w _ (E.right.trans_right (fwdPair γhom))).symm.trans
      ((congrArg E.right.anchor (E.right.trans_smul (fwdPair γhom))).trans
        (E.right_anchor_left_smul ⟨E.left.anchor z, E.left.anchor w, γhom⟩ z rfl))
  let fwdMap : ∀ {z w : Z}, (E.left.anchor z ⟶ E.left.anchor w) →
      (E.right.anchor z ⟶ E.right.anchor w) := fun {z w} γhom ↦
    Quiver.homOfEq (E.right.trans (fwdPair γhom)).hom (hfwd_l γhom)
      (E.right.trans_right (fwdPair γhom)).symm
  let bwdPair : ∀ {z w : Z}, (E.right.anchor z ⟶ E.right.anchor w) →
      { pair : Z × Z // E.left.orbitSetoid pair.1 pair.2 } := fun {z w} ηhom ↦
    ⟨(E.right.smul w ⟨E.right.anchor z, E.right.anchor w, ηhom⟩ rfl, z),
      (E.right_anchor_eq_iff _ z).mp
        (E.right.anchor_smul w ⟨E.right.anchor z, E.right.anchor w, ηhom⟩ rfl)⟩
  have hbwd_r : ∀ {z w : Z} (ηhom : E.right.anchor z ⟶ E.right.anchor w),
      (E.left.trans (bwdPair ηhom)).right = E.left.anchor w := fun {z w} ηhom ↦
    (E.left.anchor_smul _ z (E.left.trans_left (bwdPair ηhom))).symm.trans
      ((congrArg E.left.anchor (E.left.trans_smul (bwdPair ηhom))).trans
        (E.left_anchor_right_smul w ⟨E.right.anchor z, E.right.anchor w, ηhom⟩ rfl))
  let bwdMap : ∀ {z w : Z}, (E.right.anchor z ⟶ E.right.anchor w) →
      (E.left.anchor z ⟶ E.left.anchor w) := fun {z w} ηhom ↦
    Quiver.homOfEq (E.left.trans (bwdPair ηhom)).hom (E.left.trans_left (bwdPair ηhom))
      (hbwd_r ηhom)
  have hfwd_spec : ∀ {z w : Z} (γhom : E.left.anchor z ⟶ E.left.anchor w),
      E.right.smul w ⟨E.right.anchor z, E.right.anchor w, fwdMap γhom⟩ rfl =
        E.left.smul ⟨E.left.anchor z, E.left.anchor w, γhom⟩ z rfl := fun {z w} γhom ↦ by
    have heq : (⟨E.right.anchor z, E.right.anchor w, fwdMap γhom⟩ : Quiver.Total H) =
        E.right.trans (fwdPair γhom) :=
      Quiver.Total.ext (hfwd_l γhom).symm (E.right.trans_right (fwdPair γhom))
        (Quiver.homOfEq_heq (hfwd_l γhom) (E.right.trans_right (fwdPair γhom)).symm _)
    exact (by congr 1 : E.right.smul w ⟨E.right.anchor z, E.right.anchor w, fwdMap γhom⟩ rfl =
      E.right.smul w (E.right.trans (fwdPair γhom)) (E.right.trans_right (fwdPair γhom))).trans
        (E.right.trans_smul (fwdPair γhom))
  have hbwd_spec : ∀ {z w : Z} (ηhom : E.right.anchor z ⟶ E.right.anchor w),
      E.left.smul ⟨E.left.anchor z, E.left.anchor w, bwdMap ηhom⟩ z rfl =
        E.right.smul w ⟨E.right.anchor z, E.right.anchor w, ηhom⟩ rfl := fun {z w} ηhom ↦ by
    have heq : (⟨E.left.anchor z, E.left.anchor w, bwdMap ηhom⟩ : Quiver.Total G) =
        E.left.trans (bwdPair ηhom) :=
      Quiver.Total.ext (E.left.trans_left (bwdPair ηhom)).symm (hbwd_r ηhom).symm
        (Quiver.homOfEq_heq (E.left.trans_left (bwdPair ηhom)) (hbwd_r ηhom) _)
    exact (by congr 1 : E.left.smul ⟨E.left.anchor z, E.left.anchor w, bwdMap ηhom⟩ z rfl =
      E.left.smul (E.left.trans (bwdPair ηhom)) z (E.left.trans_left (bwdPair ηhom))).trans
        (E.left.trans_smul (bwdPair ηhom))
  have hfwd_unique : ∀ {z w : Z} (γhom : E.left.anchor z ⟶ E.left.anchor w)
      (ηhom : E.right.anchor z ⟶ E.right.anchor w),
      E.right.smul w ⟨E.right.anchor z, E.right.anchor w, ηhom⟩ rfl =
        E.left.smul ⟨E.left.anchor z, E.left.anchor w, γhom⟩ z rfl → fwdMap γhom = ηhom :=
    fun {z w} γhom ηhom hsmul ↦ by
      have heq := E.right.eq_of_smul_eq E.right_free rfl rfl ((hfwd_spec γhom).trans hsmul.symm)
      exact eq_of_heq (Quiver.Total.mk.inj heq).2.2
  have hbwd_unique : ∀ {z w : Z} (ηhom : E.right.anchor z ⟶ E.right.anchor w)
      (γhom : E.left.anchor z ⟶ E.left.anchor w),
      E.left.smul ⟨E.left.anchor z, E.left.anchor w, γhom⟩ z rfl =
        E.right.smul w ⟨E.right.anchor z, E.right.anchor w, ηhom⟩ rfl → bwdMap ηhom = γhom :=
    fun {z w} ηhom γhom hsmul ↦ by
      have heq := E.left.eq_of_smul_eq E.left_free rfl rfl ((hbwd_spec ηhom).trans hsmul.symm)
      exact eq_of_heq (Quiver.Total.mk.inj heq).2.2
  let F : BlowUp G E.left.anchor ⥤ BlowUp H E.right.anchor :=
    { obj := fun z ↦ (InducedCategory.objectHomeomorph E.right.anchor).symm
        (InducedCategory.objectHomeomorph E.left.anchor z)
      map := fun {z w} γ ↦ InducedCategory.homMk (F := E.right.anchor)
        (X := (InducedCategory.objectHomeomorph E.right.anchor).symm
          (InducedCategory.objectHomeomorph E.left.anchor z))
        (Y := (InducedCategory.objectHomeomorph E.right.anchor).symm
          (InducedCategory.objectHomeomorph E.left.anchor w))
        (Quiver.homOfEq (fwdMap γ.hom)
          ((congrArg E.right.anchor
            (InducedCategory.objectHomeomorph_apply E.left.anchor z)).symm.trans
            (congrArg E.right.anchor
              (InducedCategory.objectHomeomorph_symm_apply E.right.anchor
                (InducedCategory.objectHomeomorph E.left.anchor z)).symm))
          ((congrArg E.right.anchor
            (InducedCategory.objectHomeomorph_apply E.left.anchor w)).symm.trans
            (congrArg E.right.anchor
              (InducedCategory.objectHomeomorph_symm_apply E.right.anchor
                (InducedCategory.objectHomeomorph E.left.anchor w)).symm)))
      map_id := fun z ↦ InducedCategory.hom_ext (by
        have hid : fwdMap (𝟙 (E.left.anchor z)) = 𝟙 (E.right.anchor z) :=
          hfwd_unique (𝟙 _) (𝟙 _) ((E.right.act_one z).trans (E.left.one_act z).symm)
        simp only [InducedCategory.homMk_hom, InducedCategory.id_hom]
        rw [hid]
        have hX : E.right.anchor z = E.right.anchor
            ((InducedCategory.objectHomeomorph E.right.anchor).symm
              (InducedCategory.objectHomeomorph E.left.anchor z)) :=
          (congrArg E.right.anchor
            (InducedCategory.objectHomeomorph_apply E.left.anchor z)).symm.trans
            (congrArg E.right.anchor
              (InducedCategory.objectHomeomorph_symm_apply E.right.anchor
                (InducedCategory.objectHomeomorph E.left.anchor z)).symm)
        convert homOfEq_id_eq_id' hX)
      map_comp := fun {z₁ z₂ z₃} γ₁ γ₂ ↦ InducedCategory.hom_ext (by
        simp only [InducedCategory.homMk_hom, InducedCategory.comp_hom]
        have hcomp : fwdMap (γ₁.hom ≫ γ₂.hom) = fwdMap γ₁.hom ≫ fwdMap γ₂.hom := by
          refine hfwd_unique (γ₁ ≫ γ₂).hom (fwdMap γ₁.hom ≫ fwdMap γ₂.hom) ?_
          let g₁ : Quiver.Total G := ⟨E.left.anchor z₁, E.left.anchor z₂, γ₁.hom⟩
          let g₂ : Quiver.Total G := ⟨E.left.anchor z₂, E.left.anchor z₃, γ₂.hom⟩
          let h₁ : Quiver.Total H := ⟨E.right.anchor z₁, E.right.anchor z₂, fwdMap γ₁.hom⟩
          let h₂ : Quiver.Total H := ⟨E.right.anchor z₂, E.right.anchor z₃, fwdMap γ₂.hom⟩
          calc E.right.smul z₃ ⟨E.right.anchor z₁, E.right.anchor z₃,
                  fwdMap γ₁.hom ≫ fwdMap γ₂.hom⟩ rfl
              = E.right.smul z₃ (h₁.comp h₂ rfl) (Quiver.Total.comp_right h₁ h₂ rfl).symm := by
                  congr 1; simp only [Quiver.Total.comp_def, eqToHom_refl, Category.id_comp]; rfl
            _ = E.right.smul (E.right.smul z₃ h₂ rfl) h₁ (E.right.anchor_smul z₃ h₂ rfl) :=
                  E.right.act_comp z₃ h₁ h₂ rfl rfl
            _ = E.right.smul (E.left.smul g₂ z₂ rfl) h₁
                  ((E.right_anchor_left_smul g₂ z₂ rfl).trans rfl) := by
                  congr 1; exact hfwd_spec γ₂.hom
            _ = E.left.smul g₂ (E.right.smul z₂ h₁ rfl)
                  (E.left_anchor_right_smul z₂ h₁ rfl).symm :=
                  E.smul_comm g₂ z₂ h₁ rfl rfl
            _ = E.left.smul g₂ (E.left.smul g₁ z₁ rfl) (E.left.anchor_smul g₁ z₁ rfl).symm := by
                  congr 1; exact hfwd_spec γ₁.hom
            _ = E.left.smul (g₁.comp g₂ rfl) z₁ (Quiver.Total.comp_left g₁ g₂ rfl) :=
                  (E.left.comp_act g₁ g₂ z₁ rfl rfl).symm
            _ = E.left.smul ⟨E.left.anchor z₁, E.left.anchor z₃, (γ₁ ≫ γ₂).hom⟩ z₁ rfl := by
                  congr 1; simp only [Quiver.Total.comp_def, eqToHom_refl, Category.id_comp]; rfl
        simp only [hcomp]
        convert homOfEq_comp_homOfEq' _ _ _ _ _) }
  let Finv : BlowUp H E.right.anchor ⥤ BlowUp G E.left.anchor :=
    { obj := fun z ↦ (InducedCategory.objectHomeomorph E.left.anchor).symm
        (InducedCategory.objectHomeomorph E.right.anchor z)
      map := fun {z w} η ↦ InducedCategory.homMk (F := E.left.anchor)
        (X := (InducedCategory.objectHomeomorph E.left.anchor).symm
          (InducedCategory.objectHomeomorph E.right.anchor z))
        (Y := (InducedCategory.objectHomeomorph E.left.anchor).symm
          (InducedCategory.objectHomeomorph E.right.anchor w))
        (Quiver.homOfEq (bwdMap η.hom)
          ((congrArg E.left.anchor
            (InducedCategory.objectHomeomorph_apply E.right.anchor z)).symm.trans
            (congrArg E.left.anchor
              (InducedCategory.objectHomeomorph_symm_apply E.left.anchor
                (InducedCategory.objectHomeomorph E.right.anchor z)).symm))
          ((congrArg E.left.anchor
            (InducedCategory.objectHomeomorph_apply E.right.anchor w)).symm.trans
            (congrArg E.left.anchor
              (InducedCategory.objectHomeomorph_symm_apply E.left.anchor
                (InducedCategory.objectHomeomorph E.right.anchor w)).symm)))
      map_id := fun z ↦ InducedCategory.hom_ext (by
        have hid : bwdMap (𝟙 (E.right.anchor z)) = 𝟙 (E.left.anchor z) :=
          hbwd_unique (𝟙 _) (𝟙 _) ((E.left.one_act z).trans (E.right.act_one z).symm)
        simp only [InducedCategory.homMk_hom, InducedCategory.id_hom]
        rw [hid]
        have hX : E.left.anchor z = E.left.anchor
            ((InducedCategory.objectHomeomorph E.left.anchor).symm
              (InducedCategory.objectHomeomorph E.right.anchor z)) :=
          (congrArg E.left.anchor
            (InducedCategory.objectHomeomorph_apply E.right.anchor z)).symm.trans
            (congrArg E.left.anchor
              (InducedCategory.objectHomeomorph_symm_apply E.left.anchor
                (InducedCategory.objectHomeomorph E.right.anchor z)).symm)
        convert homOfEq_id_eq_id' hX)
      map_comp := fun {z₁ z₂ z₃} η₁ η₂ ↦ InducedCategory.hom_ext (by
        simp only [InducedCategory.homMk_hom, InducedCategory.comp_hom]
        have hcomp : bwdMap (η₁.hom ≫ η₂.hom) = bwdMap η₁.hom ≫ bwdMap η₂.hom := by
          refine hbwd_unique (η₁ ≫ η₂).hom (bwdMap η₁.hom ≫ bwdMap η₂.hom) ?_
          let h₁ : Quiver.Total H := ⟨E.right.anchor z₁, E.right.anchor z₂, η₁.hom⟩
          let h₂ : Quiver.Total H := ⟨E.right.anchor z₂, E.right.anchor z₃, η₂.hom⟩
          let g₁ : Quiver.Total G := ⟨E.left.anchor z₁, E.left.anchor z₂, bwdMap η₁.hom⟩
          let g₂ : Quiver.Total G := ⟨E.left.anchor z₂, E.left.anchor z₃, bwdMap η₂.hom⟩
          calc E.left.smul ⟨E.left.anchor z₁, E.left.anchor z₃,
                  bwdMap η₁.hom ≫ bwdMap η₂.hom⟩ z₁ rfl
              = E.left.smul (g₁.comp g₂ rfl) z₁ (Quiver.Total.comp_left g₁ g₂ rfl) := by
                  congr 1; simp only [Quiver.Total.comp_def, eqToHom_refl, Category.id_comp]; rfl
            _ = E.left.smul g₂ (E.left.smul g₁ z₁ rfl) (E.left.anchor_smul g₁ z₁ rfl).symm :=
                  E.left.comp_act g₁ g₂ z₁ rfl rfl
            _ = E.left.smul g₂ (E.right.smul z₂ h₁ rfl)
                  (E.left_anchor_right_smul z₂ h₁ rfl).symm := by
                  congr 1; exact hbwd_spec η₁.hom
            _ = E.right.smul (E.left.smul g₂ z₂ rfl) h₁
                  ((E.right_anchor_left_smul g₂ z₂ rfl).trans rfl) :=
                  (E.smul_comm g₂ z₂ h₁ rfl rfl).symm
            _ = E.right.smul (E.right.smul z₃ h₂ rfl) h₁
                  (E.right.anchor_smul z₃ h₂ rfl) := by
                  congr 1; exact hbwd_spec η₂.hom
            _ = E.right.smul z₃ (h₁.comp h₂ rfl) (Quiver.Total.comp_right h₁ h₂ rfl).symm :=
                  (E.right.act_comp z₃ h₁ h₂ rfl rfl).symm
            _ = E.right.smul z₃ ⟨E.right.anchor z₁, E.right.anchor z₃, (η₁ ≫ η₂).hom⟩ rfl := by
                  congr 1; simp only [Quiver.Total.comp_def, eqToHom_refl, Category.id_comp]; rfl
        simp only [hcomp]
        convert homOfEq_comp_homOfEq' _ _ _ _ _) }
  have hF_Finv : F ⋙ Finv = 𝟭 (BlowUp G E.left.anchor) :=
    CategoryTheory.Functor.ext (fun _ ↦ by simp [F, Finv]) (fun {z w} γ ↦
      InducedCategory.hom_ext (by
        simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map]
        have h1 : bwdMap (fwdMap γ.hom) = γ.hom :=
          hbwd_unique (fwdMap γ.hom) γ.hom (hfwd_spec γ.hom).symm
        have hbwd_heq : ∀ (fz fw : Z) (hfz : fz = z) (hfw : fw = w)
            (g : E.right.anchor fz ⟶ E.right.anchor fw),
            g ≍ fwdMap γ.hom →
              bwdMap (z := fz) (w := fw) g ≍ bwdMap (z := z) (w := w) (fwdMap γ.hom) := by
          rintro _ _ rfl rfl g hg; obtain rfl := eq_of_heq hg; exact HEq.rfl
        have hrhs_heq : ∀ (z' w' : BlowUp G E.left.anchor) (hz : z' = z) (hw : w' = w),
            (eqToHom hz ≫ γ ≫ eqToHom hw.symm).hom ≍ γ.hom := by
          rintro _ _ rfl rfl; simp only [eqToHom_refl, Category.id_comp, Category.comp_id, HEq.rfl]
        have hfz : (F.obj z : Z) = (z : Z) := by simp [F]
        have hfw : (F.obj w : Z) = (w : Z) := by simp [F]
        exact eq_of_heq ((Quiver.homOfEq_heq _ _ _).trans
          ((hbwd_heq (F.obj z) (F.obj w) hfz hfw _ (Quiver.homOfEq_heq _ _ _)).trans
            ((heq_of_eq h1).trans
              (hrhs_heq (Finv.obj (F.obj z)) (Finv.obj (F.obj w))
                (by simp [F, Finv]) (by simp [F, Finv])).symm)))))
  have hFinv_F : Finv ⋙ F = 𝟭 (BlowUp H E.right.anchor) :=
    CategoryTheory.Functor.ext (fun _ ↦ by simp [F, Finv]) (fun {z w} η ↦
      InducedCategory.hom_ext (by
        simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map]
        have h1 : fwdMap (bwdMap η.hom) = η.hom :=
          hfwd_unique (bwdMap η.hom) η.hom (hbwd_spec η.hom).symm
        have hfwd_heq : ∀ (fz fw : Z) (hfz : fz = z) (hfw : fw = w)
            (g : E.left.anchor fz ⟶ E.left.anchor fw),
            g ≍ bwdMap η.hom →
              fwdMap (z := fz) (w := fw) g ≍ fwdMap (z := z) (w := w) (bwdMap η.hom) := by
          rintro _ _ rfl rfl g hg; obtain rfl := eq_of_heq hg; exact HEq.rfl
        have hrhs_heq : ∀ (z' w' : BlowUp H E.right.anchor) (hz : z' = z) (hw : w' = w),
            (eqToHom hz ≫ η ≫ eqToHom hw.symm).hom ≍ η.hom := by
          rintro _ _ rfl rfl; simp only [eqToHom_refl, Category.id_comp, Category.comp_id, HEq.rfl]
        have hfz : (Finv.obj z : Z) = (z : Z) := by simp [Finv]
        have hfw : (Finv.obj w : Z) = (w : Z) := by simp [Finv]
        exact eq_of_heq ((Quiver.homOfEq_heq _ _ _).trans
          ((hfwd_heq (Finv.obj z) (Finv.obj w) hfz hfw _ (Quiver.homOfEq_heq _ _ _)).trans
            ((heq_of_eq h1).trans
              (hrhs_heq (F.obj (Finv.obj z)) (F.obj (Finv.obj w))
                (by simp [F, Finv]) (by simp [F, Finv])).symm)))))
  have hF_obj_cont : Continuous F.obj :=
    (InducedCategory.objectHomeomorph E.right.anchor).symm.continuous.comp
      (InducedCategory.objectHomeomorph E.left.anchor).continuous
  have hFinv_obj_cont : Continuous Finv.obj :=
    (InducedCategory.objectHomeomorph E.left.anchor).symm.continuous.comp
      (InducedCategory.objectHomeomorph E.right.anchor).continuous
  have hF_cont : F.IsTopologicallyContinuous := by
    rw [Functor.isTopologicallyContinuous_iff_continuous_mapTotal,
      InducedCategory.continuous_total_iff]
    refine ⟨hF_obj_cont.comp InducedCategory.continuous_source,
      hF_obj_cont.comp InducedCategory.continuous_target, ?_⟩
    let toOrb : Quiver.Total (BlowUp G E.left.anchor) →
        { pair : Z × Z // E.right.orbitSetoid pair.1 pair.2 } := fun a ↦
      let γa : Quiver.Total G := ⟨E.left.anchor a.left, E.left.anchor a.right, a.hom.hom⟩
      ⟨(a.right, E.left.smul γa a.left rfl),
        (E.left_anchor_eq_iff a.right _).mp (E.left.anchor_smul γa a.left rfl).symm⟩
    have htoOrb : Continuous toOrb :=
      continuous_induced_rng.mpr (Continuous.prodMk InducedCategory.continuous_target
        (E.left.continuous_act.comp
          (((InducedCategory.continuous_mapTotal_inducedFunctor E.left.anchor).prodMk
            InducedCategory.continuous_source).subtype_mk _)))
    refine ((E.right.continuous_trans E.right_free E.right_proper).comp htoOrb).congr fun a ↦ ?_
    dsimp only [Function.comp_apply]
    rw [show toOrb a = fwdPair a.hom.hom from Subtype.ext (Prod.ext rfl rfl)]
    apply Quiver.Total.ext
    · simp only [Prefunctor.mapTotal_left, Functor.toPrefunctor_obj, inducedFunctor_obj]
      exact (hfwd_l a.hom.hom).trans
        ((congrArg E.right.anchor
          (InducedCategory.objectHomeomorph_apply E.left.anchor a.left)).symm.trans
          (congrArg E.right.anchor
            (InducedCategory.objectHomeomorph_symm_apply E.right.anchor
              (InducedCategory.objectHomeomorph E.left.anchor a.left)).symm))
    · simp only [Prefunctor.mapTotal_right, Functor.toPrefunctor_obj, inducedFunctor_obj]
      exact (E.right.trans_right (fwdPair a.hom.hom)).symm.trans
        ((congrArg E.right.anchor
          (InducedCategory.objectHomeomorph_apply E.left.anchor a.right)).symm.trans
          (congrArg E.right.anchor
            (InducedCategory.objectHomeomorph_symm_apply E.right.anchor
              (InducedCategory.objectHomeomorph E.left.anchor a.right)).symm))
    · simp only [Prefunctor.mapTotal_hom, Functor.toPrefunctor_map, F, fwdMap]
      exact (Quiver.homOfEq_heq _ _ _).symm.trans (Quiver.homOfEq_heq _ _ _).symm
  have hFinv_cont : Finv.IsTopologicallyContinuous := by
    rw [Functor.isTopologicallyContinuous_iff_continuous_mapTotal,
      InducedCategory.continuous_total_iff]
    refine ⟨hFinv_obj_cont.comp InducedCategory.continuous_source,
      hFinv_obj_cont.comp InducedCategory.continuous_target, ?_⟩
    let toOrb : Quiver.Total (BlowUp H E.right.anchor) →
        { pair : Z × Z // E.left.orbitSetoid pair.1 pair.2 } := fun b ↦
      let ηb : Quiver.Total H := ⟨E.right.anchor b.left, E.right.anchor b.right, b.hom.hom⟩
      ⟨(E.right.smul b.right ηb rfl, b.left),
        (E.right_anchor_eq_iff _ b.left).mp (E.right.anchor_smul b.right ηb rfl)⟩
    have htoOrb : Continuous toOrb :=
      continuous_induced_rng.mpr (Continuous.prodMk
        (E.right.continuous_act.comp
          ((InducedCategory.continuous_target.prodMk
            (InducedCategory.continuous_mapTotal_inducedFunctor E.right.anchor)).subtype_mk _))
        InducedCategory.continuous_source)
    refine ((E.left.continuous_trans E.left_free E.left_proper).comp htoOrb).congr fun b ↦ ?_
    dsimp only [Function.comp_apply]
    rw [show toOrb b = bwdPair b.hom.hom from Subtype.ext (Prod.ext rfl rfl)]
    apply Quiver.Total.ext
    · simp only [Prefunctor.mapTotal_left, Functor.toPrefunctor_obj, inducedFunctor_obj]
      exact (E.left.trans_left (bwdPair b.hom.hom)).trans
        ((congrArg E.left.anchor
          (InducedCategory.objectHomeomorph_apply E.right.anchor b.left)).symm.trans
          (congrArg E.left.anchor
            (InducedCategory.objectHomeomorph_symm_apply E.left.anchor
              (InducedCategory.objectHomeomorph E.right.anchor b.left)).symm))
    · simp only [Prefunctor.mapTotal_right, Functor.toPrefunctor_obj, inducedFunctor_obj]
      exact (hbwd_r b.hom.hom).trans
        ((congrArg E.left.anchor
          (InducedCategory.objectHomeomorph_apply E.right.anchor b.right)).symm.trans
          (congrArg E.left.anchor
            (InducedCategory.objectHomeomorph_symm_apply E.left.anchor
              (InducedCategory.objectHomeomorph E.right.anchor b.right)).symm))
    · simp only [Prefunctor.mapTotal_hom, Functor.toPrefunctor_map, Finv, bwdMap]
      exact (Quiver.homOfEq_heq _ _ _).symm.trans (Quiver.homOfEq_heq _ _ _).symm
  exact ⟨⟨F, Finv, hF_Finv, hFinv_F, hF_cont, hFinv_cont⟩⟩

end SecondCountableEquivalence

/-! ### 3. Blow-Up and Equivalence Invariance of Haar Systems (`\label{thm-haar}`) -/

section BlowUpHaar

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G]
  {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]

omit [LocallyCompactSpace X] [T2Space X] in
/-- Closed embedding of `Quiver.Total (BlowUp G f)` into `(X × X) × Quiver.Total G`. -/
theorem isClosedEmbedding_blowUpTotal {f : X → G} (hf_cont : Continuous f) :
    IsClosedEmbedding (fun a : Quiver.Total (BlowUp G f) ↦
      (((a.left : X), (a.right : X)), (⟨f a.left, f a.right, a.hom.hom⟩ : Quiver.Total G))) := by
  refine ⟨InducedCategory.isEmbedding_total f, ?_⟩
  have hrange : Set.range (fun a : Quiver.Total (BlowUp G f) ↦
        (((a.left : X), (a.right : X)), (⟨f a.left, f a.right, a.hom.hom⟩ : Quiver.Total G))) =
      { p : (X × X) × Quiver.Total G | f p.1.1 = p.2.left ∧ f p.1.2 = p.2.right } := by
    ext ⟨⟨x, y⟩, γ⟩; constructor
    · rintro ⟨a, ha⟩; simp only [Prod.mk.injEq] at ha
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha; exact ⟨rfl, rfl⟩
    · rintro ⟨hx, hy⟩; refine ⟨⟨x, y, InducedCategory.homMk (F := f) (X := x) (Y := y)
        (Quiver.homOfEq γ.hom hx.symm hy.symm)⟩,
        Prod.ext rfl (Quiver.Total.mk_homOfEq γ hx.symm hy.symm)⟩
  rw [hrange]; exact (isClosed_eq (hf_cont.comp (continuous_fst.comp continuous_fst))
    (IsTopologicalGroupoid.continuous_source.comp continuous_snd)).inter
    (isClosed_eq (hf_cont.comp (continuous_snd.comp continuous_fst))
      (IsTopologicalGroupoid.continuous_target.comp continuous_snd))

omit [IsGroupoid G] [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G]
  [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] in
/-- Target-ordered embedding `a ↦ ((a.right, ⟨f a.left, f a.right, a.hom.hom⟩), a.left)` of
`Quiver.Total (BlowUp G f)` into `(X × Quiver.Total G) × X`. -/
def blowUpEmbedTarget (f : X → G) : Quiver.Total (BlowUp G f) → (X × Quiver.Total G) × X := fun a ↦
  (((a.right : X), ⟨f a.left, f a.right, a.hom.hom⟩), (a.left : X))

omit [IsGroupoid G] [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G]
  [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] in
@[simp, grind =]
theorem blowUpEmbedTarget_apply (f : X → G) (a : Quiver.Total (BlowUp G f)) :
    blowUpEmbedTarget (G := G) f a =
      (((a.right : X), ⟨f a.left, f a.right, a.hom.hom⟩), (a.left : X)) := by exact rfl

omit [LocallyCompactSpace X] [T2Space X] in
/-- `blowUpEmbedTarget f` is a closed embedding whenever `f : X → G` is continuous. -/
theorem isClosedEmbedding_blowUpEmbedTarget {f : X → G} (hf_cont : Continuous f) :
    IsClosedEmbedding (blowUpEmbedTarget (G := G) f) := by
  let swap : ((X × X) × Quiver.Total G) ≃ₜ ((X × Quiver.Total G) × X) :=
    { toFun := fun p ↦ ((p.1.2, p.2), p.1.1), invFun := fun q ↦ ((q.2, q.1.1), q.1.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  exact swap.isClosedEmbedding.comp (isClosedEmbedding_blowUpTotal (G := G) hf_cont)

/-- Compactly supported extension of `Φ : C_c(Quiver.Total (BlowUp G f), ℝ)` along
`blowUpEmbedTarget f`. -/
theorem exists_blowUpTargetExtension {f : X → G} (hf_cont : Continuous f)
    (Φ : C_c(Quiver.Total (BlowUp G f), ℝ)) : ∃ Ψ : C_c((X × Quiver.Total G) × X, ℝ),
      (∀ a : Quiver.Total (BlowUp G f), Ψ (blowUpEmbedTarget (G := G) f a) = Φ a) ∧
      (0 ≤ Φ → 0 ≤ Ψ) := by
  have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  have hemb := isClosedEmbedding_blowUpEmbedTarget (G := G) hf_cont
  let homeoC := hemb.isEmbedding.toHomeomorph
  obtain ⟨Ψ, hΨ_eq, hΨ_nn⟩ := exists_compactlySupported_extension hemb.isClosed_range
    (pullbackCcOfClosedEmbedding homeoC.symm.isClosedEmbedding Φ)
  refine ⟨Ψ, fun a ↦ ?_, fun hnn ↦ hΨ_nn fun q ↦ hnn _⟩
  have hq := hΨ_eq (homeoC a)
  change Ψ (blowUpEmbedTarget (G := G) f a) = _ at hq
  rw [hq, pullbackCcOfClosedEmbedding_apply, homeoC.symm_apply_apply]

/-- Chosen compactly supported extension of `Φ : C_c(Quiver.Total (BlowUp G f), ℝ)` to
`(X × Quiver.Total G) × X`. -/
noncomputable def blowUpTargetExt {f : X → G} (hf_cont : Continuous f)
    (Φ : C_c(Quiver.Total (BlowUp G f), ℝ)) : C_c((X × Quiver.Total G) × X, ℝ) :=
  Classical.choose (exists_blowUpTargetExtension (G := G) hf_cont Φ)

theorem blowUpTargetExt_eq {f : X → G} (hf_cont : Continuous f)
    (Φ : C_c(Quiver.Total (BlowUp G f), ℝ)) (a : Quiver.Total (BlowUp G f)) :
    blowUpTargetExt (G := G) hf_cont Φ (blowUpEmbedTarget (G := G) f a) = Φ a :=
  (Classical.choose_spec (exists_blowUpTargetExtension (G := G) hf_cont Φ)).1 a

/-- Nonnegativity preservation of `blowUpTargetExt`. -/
theorem blowUpTargetExt_nonneg {f : X → G} (hf_cont : Continuous f)
    {Φ : C_c(Quiver.Total (BlowUp G f), ℝ)} (hΦ : 0 ≤ Φ) :
    0 ≤ blowUpTargetExt (G := G) hf_cont Φ :=
  (Classical.choose_spec (exists_blowUpTargetExtension (G := G) hf_cont Φ)).2 hΦ

omit [Category G] [IsGroupoid G] [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
  [IsOpenGroupoid G] [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] in
/-- Source projection `(y, γ) ↦ γ.left` on `X × Quiver.Total G`. -/
def blowUpGSource [Quiver G] (p : X × Quiver.Total G) : G := p.2.left

omit [Category G] [IsGroupoid G] [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
  [IsOpenGroupoid G] [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] in
@[simp, grind =]
theorem blowUpGSource_apply [Quiver G] (p : X × Quiver.Total G) :
    blowUpGSource p = p.2.left := by exact rfl

omit [LocallyCompactSpace X] [T2Space X] in
/-- Continuity of `blowUpGSource`. -/
theorem continuous_blowUpGSource : Continuous (blowUpGSource (X := X) (G := G)) :=
  IsTopologicalGroupoid.continuous_source.comp continuous_snd

/-- Iterated slice integration against `α` and `μ` depends only on restriction to
`blowUpEmbedTarget f`. -/
theorem blowUpEval_eq_of_eqOn {f : X → G} (hf_cont : Continuous f)
    [LocallyCompactSpace (Quiver.Total G)] [T2Space (Quiver.Total G)]
    (μ : HaarSystem G) (α : ContinuousFiberSystem f)
    (Ψ₁ Ψ₂ : C_c((X × Quiver.Total G) × X, ℝ)) (y : X)
    (heq : ∀ a : Quiver.Total (BlowUp G f), a.right = y →
      Ψ₁ (blowUpEmbedTarget (G := G) f a) = Ψ₂ (blowUpEmbedTarget (G := G) f a)) :
    μ.functional (f y)
      (fiberSlice (α.sliceIntegral blowUpGSource continuous_blowUpGSource Ψ₁) y) =
    μ.functional (f y)
      (fiberSlice (α.sliceIntegral blowUpGSource continuous_blowUpGSource Ψ₂) y) := by
  have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  refine μ.toContinuousFiberSystem.functional_congr_fiber (f y) _ _ fun γ hγ ↦ ?_
  simp only [fiberSlice_apply, ContinuousFiberSystem.sliceIntegral_apply, blowUpGSource_apply]
  refine α.functional_congr_fiber γ.left _ _ fun x hx ↦ ?_
  let a : Quiver.Total (BlowUp G f) :=
    ⟨x, y, InducedCategory.homMk (F := f) (X := x) (Y := y) (Quiver.homOfEq γ.hom hx.symm hγ)⟩
  have hemb_a : blowUpEmbedTarget (G := G) f a = ((y, γ), x) :=
    Prod.ext (Prod.ext rfl (Quiver.Total.mk_homOfEq γ hx.symm hγ)) rfl
  simp only [fiberSlice_apply]; rw [← hemb_a]; exact heq a rfl

private theorem blowUp_left_invariant (μ : HaarSystem G) {f : X → G} (hf_cont : Continuous f)
    (α : ContinuousFiberSystem f) (a₀ : Quiver.Total (BlowUp G f))
    (Φ Ψ_arr : C_c(Quiver.Total (BlowUp G f), ℝ))
    (h_inv : ∀ b : Quiver.Total (BlowUp G f), (hb : a₀.left = b.right) →
      Ψ_arr b = Φ (b.comp a₀ hb.symm)) :
    let _ := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
    μ.functional (f a₀.right) (fiberSlice (α.sliceIntegral blowUpGSource continuous_blowUpGSource
      (blowUpTargetExt (G := G) hf_cont Φ)) a₀.right) =
    μ.functional (f a₀.left) (fiberSlice (α.sliceIntegral blowUpGSource continuous_blowUpGSource
      (blowUpTargetExt (G := G) hf_cont Ψ_arr)) a₀.left) := by
  have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  let γ₀ : Quiver.Total G := ⟨f a₀.left, f a₀.right, a₀.hom.hom⟩
  let I₁Φ := α.sliceIntegral blowUpGSource continuous_blowUpGSource (blowUpTargetExt hf_cont Φ)
  let I₁Ψ := α.sliceIntegral blowUpGSource continuous_blowUpGSource (blowUpTargetExt hf_cont Ψ_arr)
  let F_src : Set (Quiver.Total G) := { γ | γ.right = γ₀.left }
  let F_tgt : Set (Quiver.Total G) := { δ | δ.right = γ₀.right }
  have hF_src_closed : IsClosed F_src :=
    isClosed_eq IsTopologicalGroupoid.continuous_target continuous_const
  have hF_tgt_closed : IsClosed F_tgt :=
    isClosed_eq IsTopologicalGroupoid.continuous_target continuous_const
  let eMul := mulRightHomeomorph γ₀
  let θ_sub := pullbackCcOfClosedEmbedding
    (hF_tgt_closed.isClosedEmbedding_subtypeVal.comp eMul.isClosedEmbedding)
    (fiberSlice I₁Φ a₀.right)
  obtain ⟨θ_L, hθ_L_eq, _⟩ := exists_compactlySupported_extension hF_src_closed θ_sub
  have h_leftG : μ.functional γ₀.right (fiberSlice I₁Φ a₀.right) = μ.functional γ₀.left θ_L :=
    μ.left_invariant γ₀ (fiberSlice I₁Φ a₀.right) θ_L fun γ hγ ↦ hθ_L_eq ⟨γ, hγ.symm⟩
  change μ.functional γ₀.right (fiberSlice I₁Φ a₀.right) =
    μ.functional γ₀.left (fiberSlice I₁Ψ a₀.left)
  rw [h_leftG]; refine μ.toContinuousFiberSystem.functional_congr_fiber γ₀.left _ _ fun γ hγ ↦ ?_
  rw [hθ_L_eq ⟨γ, hγ⟩]
  simp only [θ_sub, pullbackCcOfClosedEmbedding_apply, Function.comp_apply,
    fiberSlice_apply, I₁Φ, I₁Ψ, ContinuousFiberSystem.sliceIntegral_apply, blowUpGSource_apply]
  have heMul_left : (eMul ⟨γ, hγ⟩).1.left = γ.left := Quiver.Total.comp_left γ γ₀ hγ
  rw [heMul_left]
  refine α.functional_congr_fiber γ.left _ _ fun x hx ↦ ?_
  have hx' : f x = γ.left := hx
  have hγ' : γ.right = f a₀.left := hγ
  let b : Quiver.Total (BlowUp G f) := ⟨x, a₀.left, InducedCategory.homMk (F := f)
    (X := x) (Y := a₀.left) (Quiver.homOfEq γ.hom hx'.symm hγ')⟩
  have hemb_b : blowUpEmbedTarget (G := G) f b = ((a₀.left, γ), x) :=
    Prod.ext (Prod.ext rfl (Quiver.Total.mk_homOfEq γ hx'.symm hγ')) rfl
  have hemb_ba : blowUpEmbedTarget (G := G) f (b.comp a₀ rfl) =
      ((a₀.right, (eMul ⟨γ, hγ⟩).1), x) := by
    rw [blowUpEmbedTarget_apply]
    refine Prod.ext (Prod.ext (Quiver.Total.comp_right b a₀ rfl) ?_)
      (Quiver.Total.comp_left b a₀ rfl)
    dsimp only [eMul, mulRightHomeomorph, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, γ₀]
    obtain ⟨u, v, g⟩ := γ; obtain ⟨x₁, x₂, φ⟩ := a₀; dsimp at hγ' hx'; subst hγ'; subst hx'
    dsimp only [b]; rw [Quiver.Total.comp_def]; simp
  simp only [fiberSlice_apply]
  rw [← hemb_ba, ← hemb_b, blowUpTargetExt_eq, blowUpTargetExt_eq, h_inv b rfl]

/-- Forward Haar system on `BlowUp G f` induced by a left Haar system `μ` on `G` and a
continuous full fiber system `α` for a continuous map `f : X → G` (`\label{thm-haar}`). -/
noncomputable def HaarSystem.blowUp (μ : HaarSystem G) {f : X → G} (hf_cont : Continuous f)
    (α : ContinuousFiberSystem f) : HaarSystem (BlowUp G f) :=
  let _ := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  let evalY : C_c((X × Quiver.Total G) × X, ℝ) → C_c(X, ℝ) := fun Ψ ↦
    μ.toContinuousFiberSystem.sliceIntegral f hf_cont
      (α.sliceIntegral blowUpGSource continuous_blowUpGSource Ψ)
  have heval_indep : ∀ (Ψ₁ Ψ₂ : C_c((X × Quiver.Total G) × X, ℝ)) (y : X),
      (∀ a : Quiver.Total (BlowUp G f), a.right = y →
        Ψ₁ (blowUpEmbedTarget (G := G) f a) = Ψ₂ (blowUpEmbedTarget (G := G) f a)) →
      evalY Ψ₁ y = evalY Ψ₂ y := fun Ψ₁ Ψ₂ y heq ↦ by
    dsimp only [evalY]
    rw [ContinuousFiberSystem.sliceIntegral_apply, ContinuousFiberSystem.sliceIntegral_apply]
    exact blowUpEval_eq_of_eqOn (G := G) (X := X) hf_cont μ α Ψ₁ Ψ₂ y heq
  { toContinuousFiberSystem :=
    { functional := fun y ↦ PositiveLinearMap.mk₀
        { toFun := fun Φ ↦ evalY (blowUpTargetExt hf_cont Φ) y
          map_add' := fun Φ₁ Φ₂ ↦ by
            change evalY (blowUpTargetExt hf_cont (Φ₁ + Φ₂)) y =
              evalY (blowUpTargetExt hf_cont Φ₁) y + evalY (blowUpTargetExt hf_cont Φ₂) y
            rw [heval_indep (blowUpTargetExt hf_cont (Φ₁ + Φ₂))
              (blowUpTargetExt hf_cont Φ₁ + blowUpTargetExt hf_cont Φ₂) y fun a _ ↦ by
                simp only [CompactlySupportedContinuousMap.add_apply, blowUpTargetExt_eq]]
            dsimp only [evalY]; simp
          map_smul' := fun c Φ ↦ by
            change evalY (blowUpTargetExt hf_cont (c • Φ)) y =
              c * evalY (blowUpTargetExt hf_cont Φ) y
            rw [heval_indep (blowUpTargetExt hf_cont (c • Φ))
              (c • blowUpTargetExt hf_cont Φ) y fun a _ ↦ by
                simp only [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul,
                  blowUpTargetExt_eq]]
            dsimp only [evalY]; simp }
        (fun Φ hΦ ↦ μ.toContinuousFiberSystem.sliceIntegral_nonneg f hf_cont
          (α.sliceIntegral_nonneg blowUpGSource continuous_blowUpGSource
            (blowUpTargetExt_nonneg hf_cont hΦ)) y)
      continuous_apply := fun Φ ↦ (evalY (blowUpTargetExt hf_cont Φ)).continuous
      eq_zero_of_eq_zero_on_fiber := fun y Φ hΦ_zero ↦ by
        change evalY (blowUpTargetExt hf_cont Φ) y = 0
        rw [heval_indep (blowUpTargetExt hf_cont Φ) 0 y fun a ha ↦ by
          rw [blowUpTargetExt_eq, hΦ_zero a ha]; rfl]
        dsimp only [evalY]
        rw [ContinuousFiberSystem.sliceIntegral_apply]
        refine μ.eq_zero_of_eq_zero_on_fiber (f y) _ fun γ _ ↦ ?_
        simp only [fiberSlice_apply, ContinuousFiberSystem.sliceIntegral_apply]
        exact α.eq_zero_of_eq_zero_on_fiber _ _ fun _ _ ↦ rfl
      pos_of_pos_on_fiber := fun y Φ hΦ_nn ⟨a₀, ha₀y, ha₀_pos⟩ ↦ by
        change 0 < evalY (blowUpTargetExt hf_cont Φ) y; let Ψ := blowUpTargetExt hf_cont Φ
        have hΨ_nn : ∀ p, 0 ≤ Ψ p := blowUpTargetExt_nonneg hf_cont hΦ_nn
        let γ₀ : Quiver.Total G := ⟨f a₀.left, f a₀.right, a₀.hom.hom⟩
        have hslice1_pos : 0 < fiberSlice
            (α.sliceIntegral blowUpGSource continuous_blowUpGSource Ψ) y γ₀ := by
          simp only [fiberSlice_apply, ContinuousFiberSystem.sliceIntegral_apply,
            blowUpGSource_apply]
          refine α.pos_of_pos_on_fiber γ₀.left (fiberSlice Ψ (y, γ₀))
            (fun x ↦ hΨ_nn ((y, γ₀), x)) ⟨a₀.left, rfl, ?_⟩
          have hemb_a₀ : ((y, γ₀), a₀.left) = blowUpEmbedTarget (G := G) f a₀ := by
            rw [blowUpEmbedTarget_apply]
            exact Prod.ext (Prod.ext ha₀y.symm rfl) rfl
          simp only [fiberSlice_apply, hemb_a₀, Ψ, blowUpTargetExt_eq, ha₀_pos]
        exact μ.pos_of_pos_on_fiber (f y) _
          (fun γ ↦ (α.functional (blowUpGSource (y, γ))).map_nonneg fun x ↦ hΨ_nn ((y, γ), x))
          ⟨γ₀, congrArg f ha₀y, hslice1_pos⟩ }
    left_invariant := blowUp_left_invariant μ hf_cont α }

/-- Evaluation formula for `HaarSystem.blowUp` against any compactly supported extension `Ψ` of
`Φ`. -/
theorem HaarSystem.blowUp_functional_apply (μ : HaarSystem G) {f : X → G} (hf_cont : Continuous f)
    [LocallyCompactSpace (Quiver.Total G)] [T2Space (Quiver.Total G)]
    (α : ContinuousFiberSystem f) (y : X) (Φ : C_c(Quiver.Total (BlowUp G f), ℝ))
    (Ψ : C_c((X × Quiver.Total G) × X, ℝ)) (hΨ : ∀ a : Quiver.Total (BlowUp G f),
      Ψ (((a.right : X), ⟨f a.left, f a.right, a.hom.hom⟩), (a.left : X)) = Φ a) :
    (μ.blowUp hf_cont α).functional y Φ =
      μ.functional (f y)
        (fiberSlice (α.sliceIntegral blowUpGSource continuous_blowUpGSource Ψ) y) := by
  have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  exact blowUpEval_eq_of_eqOn (G := G) (X := X) hf_cont μ α (blowUpTargetExt hf_cont Φ) Ψ y
    fun a _ ↦ (blowUpTargetExt_eq hf_cont Φ a).trans
      (by rw [blowUpEmbedTarget_apply]; exact (hΨ a).symm)

/-- Existence of a Haar system on `BlowUp G f` from a Haar system on `G` when `f : X → G` is a
continuous open surjection between second countable locally compact Hausdorff spaces. -/
theorem hasHaarSystem_blowUp [SecondCountableTopology G] [SecondCountableTopology X]
    {f : X → G} (hf_cont : Continuous f) (hf_open : IsOpenMap f)
    (hf_surj : Function.Surjective f) (hG : HasHaarSystem G) : HasHaarSystem (BlowUp G f) := by
  obtain ⟨μ⟩ := hG; obtain ⟨α⟩ := exists_continuousFiberSystem hf_cont hf_open hf_surj
  exact ⟨μ.blowUp hf_cont α⟩

/-- Compactly supported fiber-product extension of `a ↦ φ(projG a) * h(a.left)` on
`{a | a.right ∈ C}` for a proper fiber cutoff `h : X → ℝ`. -/
theorem exists_blowUpFiberExtension {f : X → G} (hf_cont : Continuous f)
    {h : X → ℝ} (hh_cont : Continuous h) (hh_nn : ∀ x : X, 0 ≤ h x)
    (hh_prop : ∀ K : Set G, IsCompact K → IsCompact (f ⁻¹' K ∩ tsupport h))
    {C : Set X} (hC : IsCompact C) (φ : C_c(Quiver.Total G, ℝ)) :
    ∃ Φ : C_c(Quiver.Total (BlowUp G f), ℝ), (∀ a : Quiver.Total (BlowUp G f),
        (a.right : X) ∈ C → Φ a = φ ⟨f a.left, f a.right, a.hom.hom⟩ * h a.left) ∧
      (0 ≤ φ → 0 ≤ Φ) := by
  have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  have : LocallyCompactSpace (BlowUp G f) :=
    (InducedCategory.objectHomeomorph f).isClosedEmbedding.locallyCompactSpace
  have hemb := isClosedEmbedding_blowUpTotal (G := G) hf_cont
  have : LocallyCompactSpace (Quiver.Total (BlowUp G f)) := hemb.locallyCompactSpace
  have : T2Space (Quiver.Total (BlowUp G f)) := hemb.t2Space
  let FC : Set (Quiver.Total (BlowUp G f)) := { a | (a.right : X) ∈ C }
  have hFC_closed : IsClosed FC := hC.isClosed.preimage InducedCategory.continuous_target
  let Ks : Set G := Quiver.Total.left '' tsupport φ
  have hKs : IsCompact Ks :=
    φ.hasCompactSupport.isCompact.image IsTopologicalGroupoid.continuous_source
  let Box : Set ((X × X) × Quiver.Total G) := ((f ⁻¹' Ks ∩ tsupport h) ×ˢ C) ×ˢ tsupport φ
  have hBox : IsCompact Box := ((hh_prop Ks hKs).prod hC).prod φ.hasCompactSupport
  let Φ_FC : C_c(↥FC, ℝ) :=
    { toFun := fun a ↦ φ ⟨f a.1.left, f a.1.right, a.1.hom.hom⟩ * h a.1.left
      continuous_toFun :=
        (φ.continuous.comp ((InducedCategory.continuous_mapTotal_inducedFunctor f).comp
          continuous_subtype_val)).mul
          (hh_cont.comp (InducedCategory.continuous_source.comp continuous_subtype_val))
      hasCompactSupport' := by
        refine HasCompactSupport.of_support_subset_isCompact
          ((hemb.comp hFC_closed.isClosedEmbedding_subtypeVal).isCompact_preimage hBox)
          fun a ha ↦ ?_; rw [Function.mem_support, mul_ne_zero_iff] at ha
        exact ⟨⟨⟨⟨_, subset_tsupport _ ha.1, rfl⟩, subset_tsupport _ ha.2⟩, a.2⟩,
          subset_tsupport _ ha.1⟩ }
  obtain ⟨Φ, hΦ_eq, hΦ_nn⟩ := exists_compactlySupported_extension hFC_closed Φ_FC
  exact ⟨Φ, fun a haC ↦ hΦ_eq ⟨a, haC⟩, fun hnn ↦ hΦ_nn fun a ↦ mul_nonneg (hnn _) (hh_nn _)⟩

/-- Backward Haar system on `G` induced by a left Haar system `μX` on `BlowUp G f` and a proper
fiber cutoff `h : X → ℝ` for a continuous open surjection `f : X → G` (`\label{thm-haar}`). -/
noncomputable def HaarSystem.ofBlowUp {f : X → G} (hf_cont : Continuous f) (hf_open : IsOpenMap f)
    (hf_surj : Function.Surjective f) (μX : HaarSystem (BlowUp G f)) (h : X → ℝ)
    (hh_cont : Continuous h) (hh_nn : ∀ x : X, 0 ≤ h x)
    (hh_prop : ∀ K : Set G, IsCompact K → IsCompact (f ⁻¹' K ∩ tsupport h))
    (hh_pos : ∀ u : G, ∃ x : X, f x = u ∧ 0 < h x) : HaarSystem G := by
  have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  have : LocallyCompactSpace (BlowUp G f) :=
    (InducedCategory.objectHomeomorph f).isClosedEmbedding.locallyCompactSpace
  have hemb := isClosedEmbedding_blowUpTotal (G := G) hf_cont
  have : LocallyCompactSpace (Quiver.Total (BlowUp G f)) := hemb.locallyCompactSpace
  have : T2Space (Quiver.Total (BlowUp G f)) := hemb.t2Space
  let projG : Quiver.Total (BlowUp G f) → Quiver.Total G := fun a ↦ ⟨f a.left, f a.right, a.hom.hom⟩
  let extFib : X → C_c(Quiver.Total G, ℝ) → C_c(Quiver.Total (BlowUp G f), ℝ) := fun x φ ↦
    Classical.choose (exists_blowUpFiberExtension (G := G) hf_cont hh_cont hh_nn hh_prop
      (@isCompact_singleton X _ x) φ)
  have hextFib_spec : ∀ (x : X) (φ : C_c(Quiver.Total G, ℝ)),
      (∀ a : Quiver.Total (BlowUp G f), (a.right : X) ∈ ({x} : Set X) →
        extFib x φ a = φ (projG a) * h a.left) ∧ (0 ≤ φ → 0 ≤ extFib x φ) := fun x φ ↦
    Classical.choose_spec (exists_blowUpFiberExtension (G := G) hf_cont hh_cont hh_nn hh_prop
      (@isCompact_singleton X _ x) φ)
  have hval_indep : ∀ (x₁ x₂ : X) (hx : f x₁ = f x₂) (φ : C_c(Quiver.Total G, ℝ)),
      μX.functional x₂ (extFib x₂ φ) = μX.functional x₁ (extFib x₁ φ) := fun x₁ x₂ hx φ ↦ by
    let a₀ : Quiver.Total (BlowUp G f) :=
      ⟨x₁, x₂, InducedCategory.homMk (F := f) (X := x₁) (Y := x₂) (eqToHom hx)⟩
    refine μX.left_invariant a₀ (extFib x₂ φ) (extFib x₁ φ) fun b hb ↦ ?_
    have hbr : b.right = x₁ := hb.symm
    rw [(hextFib_spec x₁ φ).1 b hbr, (hextFib_spec x₂ φ).1 (b.comp a₀ hb.symm)
      (Quiver.Total.comp_right b a₀ hb.symm)]
    have hcl : (b.comp a₀ hb.symm).left = b.left := Quiver.Total.comp_left b a₀ hb.symm
    refine congrArg₂ (· * ·) (congrArg φ ?_) (congrArg h hcl.symm)
    obtain ⟨y, x₁', g⟩ := b; dsimp at hbr; subst hbr
    rw [Quiver.Total.comp_def]; refine Quiver.Total.ext rfl hx ?_
    simp only [projG, InducedCategory.comp_hom, eqToHom_refl, Category.id_comp]
    have heq_hom : ∀ (w : G) (p : f x₁' = w), (g.hom ≫ eqToHom p : f y ⟶ w) ≍ g.hom := by
      rintro _ rfl; simp
    exact (heq_hom (f a₀.right) hx).symm
  let pickX : G → X := fun u ↦ Classical.choose (hf_surj u)
  have hpickX : ∀ u : G, f (pickX u) = u := fun u ↦ Classical.choose_spec (hf_surj u)
  refine
    { toContinuousFiberSystem :=
        { functional := fun u ↦ PositiveLinearMap.mk₀
            { toFun := fun φ ↦ μX.functional (pickX u) (extFib (pickX u) φ)
              map_add' := fun φ₁ φ₂ ↦ by
                rw [← map_add (μX.functional (pickX u)) (extFib (pickX u) φ₁)
                  (extFib (pickX u) φ₂)]
                refine μX.toContinuousFiberSystem.functional_congr_fiber _ _ _ fun a ha ↦ ?_
                simp only [CompactlySupportedContinuousMap.add_apply,
                  (hextFib_spec (pickX u) (φ₁ + φ₂)).1 a ha,
                  (hextFib_spec (pickX u) φ₁).1 a ha,
                  (hextFib_spec (pickX u) φ₂).1 a ha, add_mul]
              map_smul' := fun c φ ↦ by
                have hsm : c • μX.functional (pickX u) (extFib (pickX u) φ) =
                    μX.functional (pickX u) (c • extFib (pickX u) φ) :=
                  (map_smul (μX.functional (pickX u)) c (extFib (pickX u) φ)).symm
                refine (μX.toContinuousFiberSystem.functional_congr_fiber _ _ _ fun a ha ↦ ?_).trans
                  hsm.symm
                simp only [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul,
                  (hextFib_spec (pickX u) (c • φ)).1 a ha,
                  (hextFib_spec (pickX u) φ).1 a ha]
                ring }
            (fun φ hφ ↦ (μX.functional (pickX u)).map_nonneg ((hextFib_spec (pickX u) φ).2 hφ))
          continuous_apply := fun φ ↦ by
            have hcomp_cont : Continuous (fun x : X ↦
                μX.functional (pickX (f x)) (extFib (pickX (f x)) φ)) := by
              rw [show (fun x : X ↦ μX.functional (pickX (f x)) (extFib (pickX (f x)) φ)) =
                  fun x : X ↦ μX.functional x (extFib x φ) from funext fun x ↦
                    hval_indep x (pickX (f x)) (hpickX (f x)).symm φ, continuous_iff_continuousAt]
              intro x₀; obtain ⟨C, hC_comp, hC_nhds⟩ := exists_compact_mem_nhds x₀
              obtain ⟨ΦC, hΦC_eq, _⟩ :=
                exists_blowUpFiberExtension (G := G) hf_cont hh_cont hh_nn hh_prop hC_comp φ
              exact (μX.continuous_apply ΦC).continuousAt.congr_of_eventuallyEq
                (Filter.eventually_of_mem hC_nhds fun x hxC ↦
                  μX.toContinuousFiberSystem.functional_congr_fiber x _ _ fun a ha ↦
                    ((hextFib_spec x φ).1 a ha).trans (hΦC_eq a (ha ▸ hxC)).symm)
            rw [continuous_def]; intro U hU
            have himg : (fun u : G ↦ μX.functional (pickX u) (extFib (pickX u) φ)) ⁻¹' U =
                f '' ((fun x : X ↦
                  μX.functional (pickX (f x)) (extFib (pickX (f x)) φ)) ⁻¹' U) := by
              ext u; exact ⟨fun hu ↦ ⟨pickX u, by simpa [hpickX u] using hu, hpickX u⟩,
                by rintro ⟨x, hx, rfl⟩; exact hx⟩
            change IsOpen ((fun u : G ↦ μX.functional (pickX u) (extFib (pickX u) φ)) ⁻¹' U)
            rw [himg]; exact hf_open _ (hU.preimage hcomp_cont)
          eq_zero_of_eq_zero_on_fiber := fun u φ hφ_zero ↦
            μX.eq_zero_of_eq_zero_on_fiber (pickX u) _ fun a ha ↦ by
              rw [(hextFib_spec (pickX u) φ).1 a ha,
                hφ_zero (projG a) ((congrArg f ha).trans (hpickX u)), zero_mul]
          pos_of_pos_on_fiber := fun u φ hφ_nn ⟨γ₀, hγ₀u, hγ₀_pos⟩ ↦ by
            obtain ⟨y₀, hy₀_l, hy₀_pos⟩ := hh_pos γ₀.left; let x₀ := pickX u
            have hx₀ : f x₀ = γ₀.right := (hpickX u).trans hγ₀u.symm
            let a₀ : Quiver.Total (BlowUp G f) := ⟨y₀, x₀, InducedCategory.homMk (F := f)
              (X := y₀) (Y := x₀) (Quiver.homOfEq γ₀.hom hy₀_l.symm hx₀.symm)⟩
            refine μX.pos_of_pos_on_fiber x₀ _ ((hextFib_spec x₀ φ).2 hφ_nn) ⟨a₀, rfl, ?_⟩
            rw [(hextFib_spec x₀ φ).1 a₀ rfl,
              show projG a₀ = γ₀ from Quiver.Total.mk_homOfEq γ₀ hy₀_l.symm hx₀.symm]
            exact mul_pos hγ₀_pos hy₀_pos }
      left_invariant := ?_ }
  intro γ₀ φ ψ h_inv; let x₁ := pickX γ₀.left; let x₂ := pickX γ₀.right
  have hx₁ : f x₁ = γ₀.left := hpickX γ₀.left; have hx₂ : f x₂ = γ₀.right := hpickX γ₀.right
  let a₀ : Quiver.Total (BlowUp G f) := ⟨x₁, x₂, InducedCategory.homMk (F := f) (X := x₁) (Y := x₂)
      (Quiver.homOfEq γ₀.hom hx₁.symm hx₂.symm)⟩
  refine μX.left_invariant a₀ (extFib x₂ φ) (extFib x₁ ψ) fun b hb ↦ ?_
  have hbr : b.right = x₁ := hb.symm
  rw [(hextFib_spec x₁ ψ).1 b hbr, (hextFib_spec x₂ φ).1 (b.comp a₀ hb.symm)
    (Quiver.Total.comp_right b a₀ hb.symm),
    h_inv (projG b) ((congrArg f hbr).trans hx₁).symm]
  have hcl : (b.comp a₀ hb.symm).left = b.left := Quiver.Total.comp_left b a₀ hb.symm
  refine congrArg₂ (· * ·) (congrArg φ ?_) (congrArg h hcl.symm)
  obtain ⟨y, x₁', g⟩ := b; dsimp at hbr; subst hbr
  rw [Quiver.Total.comp_def, Quiver.Total.comp_def]; refine Quiver.Total.ext rfl hx₂.symm ?_
  simp only [projG, InducedCategory.comp_hom, eqToHom_refl, Category.id_comp]
  have h_eq : ∀ (u v : G) (q₁ : f x₁ = u) (hv : γ₀.right = v) (n₁ : u ⟶ γ₀.right)
      (n₂ : f x₁ ⟶ v), u = f x₁ → n₁ ≍ n₂ →
      (g.hom ≫ eqToHom q₁ ≫ n₁ : f y ⟶ γ₀.right) ≍ (g.hom ≫ n₂) := by
    rintro _ _ _ rfl n₁ n₂ rfl hn; obtain rfl := eq_of_heq hn; simp
  exact h_eq γ₀.left (f x₂) hx₁ hx₂.symm γ₀.hom a₀.hom.hom hx₁.symm
    (Quiver.homOfEq_heq hx₁.symm hx₂.symm γ₀.hom).symm

/-- Existence of a Haar system on `G` from a Haar system on `BlowUp G f` when `f : X → G` is a
continuous open surjection between second countable locally compact Hausdorff spaces. -/
theorem hasHaarSystem_of_blowUp [SecondCountableTopology G]
    {f : X → G} (hf_cont : Continuous f) (hf_open : IsOpenMap f)
    (hf_surj : Function.Surjective f) (hBX : HasHaarSystem (BlowUp G f)) : HasHaarSystem G := by
  obtain ⟨μX⟩ := hBX; obtain ⟨h, hh_cont, hh_nn, hh_prop, hh_pos⟩ :=
    exists_proper_cutoff_of_open_surjection hf_cont hf_open hf_surj
  exact ⟨μX.ofBlowUp hf_cont hf_open hf_surj h hh_cont hh_nn hh_prop hh_pos⟩

/-- **Blow-up invariance of Haar systems** (`\label{thm-haar}`): for a continuous open surjection
`f : X → G` between second countable locally compact Hausdorff spaces, `G` has a Haar system if and
only if `BlowUp G f` has a Haar system. -/
theorem hasHaarSystem_iff_blowUp [SecondCountableTopology G] [SecondCountableTopology X]
    {f : X → G} (hf_cont : Continuous f) (hf_open : IsOpenMap f) (hf_surj : Function.Surjective f) :
    HasHaarSystem G ↔ HasHaarSystem (BlowUp G f) :=
  ⟨hasHaarSystem_blowUp hf_cont hf_open hf_surj, hasHaarSystem_of_blowUp hf_cont hf_open hf_surj⟩

end BlowUpHaar

section EquivalenceHaar

variable {G H : Type*} [Category G] [IsGroupoid G] [Category H] [IsGroupoid H]
  [TopologicalSpace G] [TopologicalSpace H]
  [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
  [IsOpenGroupoid G] [IsOpenGroupoid H]
  [SecondCountableTopology (Quiver.Total G)] [SecondCountableTopology (Quiver.Total H)]

/-- **Equivalence invariance of Haar systems (`\label{thm-haar}`, `main.tex:1323`)**:
if `G` and `H` are equivalent second countable locally compact Hausdorff groupoids with open range
and source maps, then `G` has a Haar system if and only if `H` has a Haar system. -/
theorem hasHaarSystem_iff_of_equivalence (heq : EquivalentGroupoids G H) :
    HasHaarSystem G ↔ HasHaarSystem H := by
  obtain ⟨Z, tZ, ⟨E⟩⟩ := heq
  have := secondCountableTopology_obj_of_total G
  have := secondCountableTopology_obj_of_total H
  have := E.locallyCompactSpace; have := E.t2Space; have := E.secondCountableTopology
  have := InducedCategory.isTopologicalGroupoid_of_continuous E.left.continuous_anchor
  have := InducedCategory.isTopologicalGroupoid_of_continuous E.right.continuous_anchor
  have := BlowUp.isOpenGroupoid (G := G) E.left.continuous_anchor E.isOpenMap_left_anchor
  have := BlowUp.isOpenGroupoid (G := H) E.right.continuous_anchor E.isOpenMap_right_anchor
  obtain ⟨φ⟩ := E.exists_blowUpIso
  exact (hasHaarSystem_iff_blowUp E.left.continuous_anchor E.isOpenMap_left_anchor
      E.surjective_left_anchor).trans (φ.hasHaarSystem_iff.trans
      (hasHaarSystem_iff_blowUp E.right.continuous_anchor E.isOpenMap_right_anchor
        E.surjective_right_anchor).symm)

end EquivalenceHaar

end Papers.arxiv_2203_15620
end
