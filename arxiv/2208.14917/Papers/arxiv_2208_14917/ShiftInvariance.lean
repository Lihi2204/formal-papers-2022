module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kenichi Bannai and Makiko Sasada, "Varadhan's Decomposition of Shift-Invariant Closed Uniform Forms
for Large Scale Interacting Systems on General Crystal Lattices", arXiv:2208.14917 (v1),
https://arxiv.org/abs/2208.14917v1. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.LinearAlgebra.Span.Defs
public import Papers.arxiv_2208_14917.LocaleEquivalence

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shift Action, Weight Functions `𝔄^j_ξ`, and Shift-Invariant Subspaces

Formalizes Section 4.1 and Lemmas `\label{lem: tau}`,
and the direct-sum inclusion `\mathcal{E} ⊕ \partial_{\mathcal{X}} \mathcal{V} \subset
\mathcal{C}` from Section 4.3 of `arXiv:2208.14917v1`:
- Left `G`-actions `pointedConfigSMul`, `configFnSMul`, `configFormSMul`, induced `G`-actions on
  `UniformFn`, `UniformFnZero`, and `ClosedUniformForm`, together with equivariance of
  `pointedTransition`, `formDiff`, `uniformDiff`, `uniformDiffZero`, and `conservedSum`;
- Shift-invariant subspaces `UniformFnInv`, `UniformFnZeroInv`, `invariantClosedUniformForms`
  (`𝒞 = Z¹_unif(S^X)^G`), and `invariantExactUniformForms` (`ℰ = ∂_X(C⁰_unif(S^X)^G)`);
- Shift-weight functions `shiftWeightFn` (`𝔄^j_ξ`) and `\label{lem: tau}` (`shiftWeightFn_sub_smul`,
  `uniformDiff_shiftWeightFn_mem_invariantClosedUniformForms`);
- Subspaces `shiftWeightSubspace` (`𝒱`) and `shiftWeightDiffSubspace` (`∂_X 𝒱`), `\label{lem: cd}`
  (`conservedPowEquivShiftWeightDiffSubspace`, `finrank_shiftWeightDiffSubspace`), and
  `invariantExact_inf_shiftWeightDiff_eq_bot` (`ℰ ⊓ ∂_X 𝒱 = ⊥`).
-/

@[expose] public section
universe u v w uS
namespace Papers.arxiv_2208_14917
open SymMultigraph PointedConfig

section GroupActions

variable {S : Type uS} {I : Interaction S} {base : S}
  {G : Type w} [CommGroup G] [Group.FG G] (L : CrystalLattice.{u, v, w} G)

/-- Left `G`-action on pointed configurations `PointedConfig S base L.toSymMultigraph.V` given by
`(g • η) x = η (L.action g⁻¹ • x)`. -/
noncomputable def pointedConfigSMul (g : G)
    (η : PointedConfig S base L.toSymMultigraph.V) :
    PointedConfig S base L.toSymMultigraph.V where
  toFun x := η (L.action g⁻¹ • x)
  finite_support := by
    refine (η.finite_support.image (fun y ↦ L.action g • y)).subset fun x hx ↦ ?_
    refine ⟨L.action g⁻¹ • x, ?_, ?_⟩
    · simpa [mem_support] using hx
    · dsimp only; rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]

@[simp] theorem smul_pointedConfig_apply (g : G)
    (η : PointedConfig S base L.toSymMultigraph.V) (x : L.toSymMultigraph.V) :
    (pointedConfigSMul L g η) x = η (L.action g⁻¹ • x) := rfl

@[simp] theorem smul_pointedConfig_one (η : PointedConfig S base L.toSymMultigraph.V) :
    pointedConfigSMul L 1 η = η := PointedConfig.ext fun x ↦ by
  rw [smul_pointedConfig_apply, inv_one, map_one, one_smul]

@[simp] theorem smul_pointedConfig_mul (g₁ g₂ : G)
    (η : PointedConfig S base L.toSymMultigraph.V) :
    pointedConfigSMul L (g₁ * g₂) η = pointedConfigSMul L g₁ (pointedConfigSMul L g₂ η) :=
  PointedConfig.ext fun x ↦ by
    rw [smul_pointedConfig_apply, smul_pointedConfig_apply, smul_pointedConfig_apply,
      mul_inv_rev, map_mul, mul_smul]

@[simp] theorem support_smul_pointedConfig (g : G)
    (η : PointedConfig S base L.toSymMultigraph.V) [DecidableEq L.toSymMultigraph.V] :
    (pointedConfigSMul L g η).support = η.support.image (fun y ↦ L.action g • y) := by
  ext x
  simp only [mem_support, smul_pointedConfig_apply, Finset.mem_image]
  constructor
  · intro hx
    refine ⟨L.action g⁻¹ • x, hx, ?_⟩
    rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  · rintro ⟨y, hy, rfl⟩
    simpa [← mul_smul, ← map_mul] using hy

@[simp] theorem smul_baseConfig (g : G) :
    pointedConfigSMul L g (baseConfig : PointedConfig S base L.toSymMultigraph.V) = baseConfig := by
  ext x; rfl

theorem smul_pointedTransition (g : G) (η : PointedConfig S base L.toSymMultigraph.V)
    (e : L.toSymMultigraph.E) :
    pointedConfigSMul L g (I.pointedTransition base L.toSymMultigraph η e) =
      I.pointedTransition base L.toSymMultigraph (pointedConfigSMul L g η) (L.action g • e) := by
  ext x
  simp only [smul_pointedConfig_apply, I.coe_pointedTransition]
  have hL : L.toSymMultigraph.o (L.action g • e) = L.action g • L.toSymMultigraph.o e :=
    Aut.o_smul _ _
  have hT : L.toSymMultigraph.t (L.action g • e) = L.action g • L.toSymMultigraph.t e :=
    Aut.t_smul _ _
  have hOinv : L.action g⁻¹ • L.toSymMultigraph.o (L.action g • e) = L.toSymMultigraph.o e := by
    rw [hL, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  have hTinv : L.action g⁻¹ • L.toSymMultigraph.t (L.action g • e) = L.toSymMultigraph.t e := by
    rw [hT, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  have heqv_inv : ∀ y z : L.toSymMultigraph.V,
      L.action g⁻¹ • y = z ↔ y = L.action g • z := fun y z ↦ by
    constructor <;> intro h
    · rw [← h, ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
    · rw [h, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  by_cases hl : L.toSymMultigraph.o e = L.toSymMultigraph.t e
  · have hl' : L.toSymMultigraph.o (L.action g • e) = L.toSymMultigraph.t (L.action g • e) := by
      rw [hL, hT, hl]
    rw [I.transition_of_loop _ hl, I.transition_of_loop _ hl', smul_pointedConfig_apply]
  · have hl' : L.toSymMultigraph.o (L.action g • e) ≠ L.toSymMultigraph.t (L.action g • e) := by
      intro h; apply hl; rw [← hOinv, ← hTinv, h]
    by_cases hxo : L.action g⁻¹ • x = L.toSymMultigraph.o e
    · have hxo' : x = L.toSymMultigraph.o (L.action g • e) := by
        rw [hL]; exact (heqv_inv x _).mp hxo
      rw [hxo, I.transition_apply_o _ hl, hxo', I.transition_apply_o _ hl',
        smul_pointedConfig_apply, smul_pointedConfig_apply, hOinv, hTinv]
    · by_cases hxt : L.action g⁻¹ • x = L.toSymMultigraph.t e
      · have hxt' : x = L.toSymMultigraph.t (L.action g • e) := by
          rw [hT]; exact (heqv_inv x _).mp hxt
        rw [hxt, I.transition_apply_t _ hl, hxt', I.transition_apply_t _ hl',
          smul_pointedConfig_apply, smul_pointedConfig_apply, hOinv, hTinv]
      · have hxo' : x ≠ L.toSymMultigraph.o (L.action g • e) := fun h ↦
          hxo (by rw [h, hOinv])
        have hxt' : x ≠ L.toSymMultigraph.t (L.action g • e) := fun h ↦
          hxt (by rw [h, hTinv])
        rw [I.transition_apply_of_ne _ hxo hxt, I.transition_apply_of_ne _ hxo' hxt',
          smul_pointedConfig_apply]

theorem smul_conservedSum (g : G) (ξ : ConservedSubspace I base)
    (η : PointedConfig S base L.toSymMultigraph.V) :
    conservedSum base L.toSymMultigraph.V ξ (pointedConfigSMul L g η) =
      conservedSum base L.toSymMultigraph.V ξ η := by
  classical
  rw [conservedSum_def, conservedSum_def, support_smul_pointedConfig, Finset.sum_image]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [← mul_smul]
  · intro y₁ _ y₂ _ hy
    have h := congrArg (fun v ↦ L.action g⁻¹ • v) hy
    simpa [← mul_smul, ← map_mul] using h

/-- Left `G`-action on functions `PointedConfig S base L.toSymMultigraph.V → ℝ` defined by
`(g • f) η = f (g⁻¹ • η)`. -/
noncomputable def configFnSMul (g : G) (f : PointedConfig S base L.toSymMultigraph.V → ℝ)
    (η : PointedConfig S base L.toSymMultigraph.V) : ℝ :=
  f (pointedConfigSMul L g⁻¹ η)

@[simp] theorem smul_configFn_apply (g : G) (f : PointedConfig S base L.toSymMultigraph.V → ℝ)
    (η : PointedConfig S base L.toSymMultigraph.V) :
    (configFnSMul L g f) η = f (pointedConfigSMul L g⁻¹ η) := rfl

@[simp] theorem smul_configFn_one (f : PointedConfig S base L.toSymMultigraph.V → ℝ) :
    configFnSMul L 1 f = f := funext fun η ↦ by
  simp only [smul_configFn_apply, inv_one, smul_pointedConfig_one]

@[simp] theorem smul_configFn_mul (g₁ g₂ : G)
    (f : PointedConfig S base L.toSymMultigraph.V → ℝ) :
    configFnSMul L (g₁ * g₂) f = configFnSMul L g₁ (configFnSMul L g₂ f) :=
  funext fun η ↦ by
    simp only [smul_configFn_apply, mul_inv_rev, mul_comm g₂⁻¹ g₁⁻¹, ← smul_pointedConfig_mul]

@[simp] theorem smul_configFn_zero (g : G) :
    configFnSMul L g (0 : PointedConfig S base L.toSymMultigraph.V → ℝ) = 0 := rfl

@[simp] theorem smul_configFn_add (g : G) (f₁ f₂ : PointedConfig S base L.toSymMultigraph.V → ℝ) :
    configFnSMul L g (f₁ + f₂) = configFnSMul L g f₁ + configFnSMul L g f₂ := rfl

@[simp] theorem smul_configFn_sub (g : G) (f₁ f₂ : PointedConfig S base L.toSymMultigraph.V → ℝ) :
    configFnSMul L g (f₁ - f₂) = configFnSMul L g f₁ - configFnSMul L g f₂ := rfl

@[simp] theorem smul_configFn_smul (g : G) (r : ℝ)
    (f : PointedConfig S base L.toSymMultigraph.V → ℝ) :
    configFnSMul L g (r • f) = r • configFnSMul L g f := rfl

@[simp] theorem smul_configFn_conservedSum (g : G) (ξ : ConservedSubspace I base) :
    configFnSMul L g (conservedSum base L.toSymMultigraph.V ξ) =
      conservedSum base L.toSymMultigraph.V ξ :=
  funext fun η ↦ smul_conservedSum L g⁻¹ ξ η

private lemma action_smul_inj (g : G) :
    Function.Injective (fun x : L.toSymMultigraph.V ↦ L.action g • x) := fun x₁ x₂ h ↦ by
  have hz := congrArg (fun z ↦ L.action g⁻¹ • z) h
  simpa [← mul_smul, ← map_mul] using hz

private lemma clusterCoeff_smul_configFn (g : G) (f : PointedConfig S base L.toSymMultigraph.V → ℝ)
    (Λ : Finset L.toSymMultigraph.V) (σ : ↥Λ → S) :
    clusterCoeff base (configFnSMul L g f) Λ σ =
      clusterCoeff base f (Λ.map ⟨fun x ↦ L.action g⁻¹ • x, action_smul_inj L g⁻¹⟩)
        (fun y ↦ σ ⟨L.action g • y.1, by
          obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp y.2
          have hxy' : L.action g⁻¹ • x = y.1 := hxy
          have : L.action g • y.1 = x := by
            rw [← hxy', ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
          rwa [this]⟩) := by
  classical
  let φV : L.toSymMultigraph.V ↪ L.toSymMultigraph.V :=
    ⟨fun x ↦ L.action g⁻¹ • x, action_smul_inj L g⁻¹⟩
  let ψV : L.toSymMultigraph.V ↪ L.toSymMultigraph.V :=
    ⟨fun y ↦ L.action g • y, action_smul_inj L g⟩
  let Λ' := Λ.map φV
  let σ' : ↥Λ' → S := fun y ↦ σ ⟨L.action g • y.1, by
    obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp y.2
    have hxy' : φV x = y.1 := hxy
    have : L.action g • y.1 = x := by
      rw [← hxy', show φV x = L.action g⁻¹ • x from rfl,
        ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
    rwa [this]⟩
  change clusterCoeff base (configFnSMul L g f) Λ σ = clusterCoeff base f Λ' σ'
  rw [clusterCoeff_def, clusterCoeff_def]
  refine Finset.sum_nbij' (fun Δ ↦ Δ.map φV) (fun Δ' ↦ Δ'.map ψV)
    (fun Δ hΔ ↦ Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hΔ)))
    (fun Δ' hΔ' ↦ Finset.mem_powerset.mpr fun x hx ↦ by
      obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp hx
      obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp (Finset.mem_powerset.mp hΔ' hy)
      have h1 : L.action g • y = x := hyx
      have h2 : L.action g⁻¹ • z = y := hzy
      have hzx : z = x := by
        rw [← h1, ← h2, ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
      rwa [← hzx])
    (fun Δ _ ↦ by
      ext x; simp only [Finset.mem_map]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, hzx⟩
        have hzx' : L.action g • (L.action g⁻¹ • z) = x := hzx
        rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul] at hzx'
        rwa [← hzx']
      · intro hx; exact ⟨φV x, ⟨x, hx, rfl⟩, by
          change L.action g • (L.action g⁻¹ • x) = x
          rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]⟩)
    (fun Δ' _ ↦ by
      ext y; simp only [Finset.mem_map]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, hzy⟩
        have hzy' : L.action g⁻¹ • (L.action g • z) = y := hzy
        rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at hzy'
        rwa [← hzy']
      · intro hy; exact ⟨ψV y, ⟨y, hy, rfl⟩, by
          change L.action g⁻¹ • (L.action g • y) = y
          rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]⟩)
    (fun Δ hΔ ↦ ?_)
  rw [Finset.card_map, Finset.card_map]
  congr 1
  simp only [smul_configFn_apply]
  congr 1
  ext y
  rw [smul_pointedConfig_apply, _root_.inv_inv]
  by_cases hyΔ : y ∈ Δ.map φV
  · obtain ⟨x, hxΔ, hxy⟩ := Finset.mem_map.mp hyΔ
    have hxΔ' : φV x = y := hxy
    have hyinv : L.action g • y = x := by
      rw [← hxΔ', show φV x = L.action g⁻¹ • x from rfl,
        ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
    have hxΛ : x ∈ Λ := Finset.mem_powerset.mp hΔ hxΔ
    have hyΛ' : y ∈ Λ' := Finset.mem_map.mpr ⟨x, hxΛ, hxy⟩
    have hxΔg : L.action g • y ∈ Δ := hyinv.symm ▸ hxΔ
    rw [PointedConfig.restrict_apply_of_mem _ (Finset.mem_coe.mpr hyΔ),
      PointedConfig.restrict_apply_of_mem _ (Finset.mem_coe.mpr hxΔg)]
    simp only [extendFinset, dite_eq_left hyΛ',
      dite_eq_left (hyinv.symm ▸ hxΛ : L.action g • y ∈ Λ)]
    exact congrArg σ (Subtype.ext rfl)
  · have hxΔg : L.action g • y ∉ Δ := fun hm ↦ hyΔ <| Finset.mem_map.mpr
      ⟨L.action g • y, hm, by
        change L.action g⁻¹ • (L.action g • y) = y
        rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]⟩
    rw [PointedConfig.restrict_apply_of_notMem _ (Finset.mem_coe.not.mpr hyΔ),
      PointedConfig.restrict_apply_of_notMem _ (Finset.mem_coe.not.mpr hxΔg)]

theorem isUniformFn_smul {g : G} {f : PointedConfig S base L.toSymMultigraph.V → ℝ}
    (hf : f ∈ UniformFn base L.toSymMultigraph) :
    configFnSMul L g f ∈ UniformFn base L.toSymMultigraph := by
  obtain ⟨R, hR⟩ := hf
  refine ⟨R, fun Λ hΛ ↦ funext fun σ ↦ ?_⟩
  rw [clusterCoeff_smul_configFn]
  let φV : L.toSymMultigraph.V ↪ L.toSymMultigraph.V :=
    ⟨fun x ↦ L.action g⁻¹ • x, action_smul_inj L g⁻¹⟩
  have hdiam : ¬ L.toSymMultigraph.diam (↑(Λ.map φV) : Set L.toSymMultigraph.V) ≤ R :=
    fun hle ↦ hΛ <| by
      rw [SymMultigraph.diam_def]
      refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_
      rw [← (L.action g⁻¹).edist_smul x y]
      have hle' : (⨆ a ∈ (↑(Λ.map φV) : Set L.toSymMultigraph.V),
          ⨆ b ∈ (↑(Λ.map φV) : Set L.toSymMultigraph.V), L.toSymMultigraph.edist a b) ≤ R := by
        simpa [SymMultigraph.diam_def] using hle
      have h1 : φV x ∈ (↑(Λ.map φV) : Set L.toSymMultigraph.V) :=
        Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
      have h2 : φV y ∈ (↑(Λ.map φV) : Set L.toSymMultigraph.V) :=
        Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨y, hy, rfl⟩)
      exact (le_iSup₂_of_le (φV x) h1 (le_iSup₂_of_le (φV y) h2
        (le_rfl : L.toSymMultigraph.edist (φV x) (φV y) ≤ _))).trans hle'
  rw [hR _ hdiam]
  rfl

/-- Left `G`-action on uniform functions `UniformFn base L.toSymMultigraph`. -/
noncomputable def uniformFnSMul (g : G) (f : UniformFn base L.toSymMultigraph) :
    UniformFn base L.toSymMultigraph :=
  ⟨configFnSMul L g f.1, isUniformFn_smul L f.2⟩

@[simp] theorem coe_uniformFnSMul (g : G) (f : UniformFn base L.toSymMultigraph) :
    (uniformFnSMul L g f : PointedConfig S base L.toSymMultigraph.V → ℝ) =
      configFnSMul L g f.1 := rfl

@[simp] theorem uniformFnSMul_add (g : G) (f₁ f₂ : UniformFn base L.toSymMultigraph) :
    uniformFnSMul L g (f₁ + f₂) = uniformFnSMul L g f₁ + uniformFnSMul L g f₂ := rfl

@[simp] theorem uniformFnSMul_sub (g : G) (f₁ f₂ : UniformFn base L.toSymMultigraph) :
    uniformFnSMul L g (f₁ - f₂) = uniformFnSMul L g f₁ - uniformFnSMul L g f₂ := rfl

@[simp] theorem uniformFnSMul_smul (g : G) (r : ℝ) (f : UniformFn base L.toSymMultigraph) :
    uniformFnSMul L g (r • f) = r • uniformFnSMul L g f := rfl

/-- Left `G`-action on `UniformFnZero base L.toSymMultigraph`. -/
noncomputable def uniformFnZeroSMul (g : G) (f : UniformFnZero base L.toSymMultigraph) :
    UniformFnZero base L.toSymMultigraph :=
  ⟨configFnSMul L g f.1, isUniformFn_smul L f.2.1, by
    change f.1 (pointedConfigSMul L g⁻¹ baseConfig) = 0
    rw [smul_baseConfig]; exact f.2.2⟩

@[simp] theorem coe_uniformFnZeroSMul (g : G) (f : UniformFnZero base L.toSymMultigraph) :
    (uniformFnZeroSMul L g f : PointedConfig S base L.toSymMultigraph.V → ℝ) =
      configFnSMul L g f.1 := rfl

/-- Left `G`-action on `ConfigForm I base L.toSymMultigraph` defined by
`(g • ω)(η, e) = ω(g⁻¹ • η, g⁻¹ • e)`. -/
noncomputable def configFormSMul (g : G) (ω : ConfigForm I base L.toSymMultigraph) :
    ConfigForm I base L.toSymMultigraph where
  toFun p := ω (pointedConfigSMul L g⁻¹ p.1, L.action g⁻¹ • p.2)
  map_inv' := fun ⟨η, e⟩ ↦ by
    classical
    dsimp only
    let P := I.pointedConfigMultigraph base L.toSymMultigraph
    have hPinv : ∀ (τ : PointedConfig S base L.toSymMultigraph.V) (e₀ : L.toSymMultigraph.E),
        P.inv (τ, e₀) =
          if I.pointedTransition base L.toSymMultigraph τ e₀ = τ
          then (τ, e₀)
          else (I.pointedTransition base L.toSymMultigraph τ e₀, L.toSymMultigraph.inv e₀) :=
      fun _ _ ↦ rfl
    by_cases h : I.pointedTransition base L.toSymMultigraph η e = η
    · have h' : I.pointedTransition base L.toSymMultigraph (pointedConfigSMul L g⁻¹ η)
          (L.action g⁻¹ • e) = pointedConfigSMul L g⁻¹ η := by
        rw [← smul_pointedTransition L g⁻¹ η e, h]
      change ω (pointedConfigSMul L g⁻¹ (P.inv (η, e)).1,
        L.action g⁻¹ • (P.inv (η, e)).2) = -ω (pointedConfigSMul L g⁻¹ η, L.action g⁻¹ • e)
      rw [hPinv η e, ite_eq_left h]
      have hinvR := ω.map_inv (pointedConfigSMul L g⁻¹ η, L.action g⁻¹ • e)
      change ω (P.inv (pointedConfigSMul L g⁻¹ η, L.action g⁻¹ • e)) =
        -ω (pointedConfigSMul L g⁻¹ η, L.action g⁻¹ • e) at hinvR
      rw [hPinv, ite_eq_left h'] at hinvR
      exact hinvR
    · have h' : I.pointedTransition base L.toSymMultigraph (pointedConfigSMul L g⁻¹ η)
          (L.action g⁻¹ • e) ≠ pointedConfigSMul L g⁻¹ η := fun heq ↦ h <| by
        have hg := congrArg (pointedConfigSMul L g) heq
        rw [← smul_pointedTransition L g⁻¹ η e, ← smul_pointedConfig_mul,
          ← smul_pointedConfig_mul, mul_inv_cancel, smul_pointedConfig_one,
          smul_pointedConfig_one] at hg
        exact hg
      change ω (pointedConfigSMul L g⁻¹ (P.inv (η, e)).1,
        L.action g⁻¹ • (P.inv (η, e)).2) = -ω (pointedConfigSMul L g⁻¹ η, L.action g⁻¹ • e)
      rw [hPinv η e, ite_eq_right h]
      dsimp only
      rw [smul_pointedTransition, ← Aut.inv_smul (L.action g⁻¹) e]
      have hinvR := ω.map_inv (pointedConfigSMul L g⁻¹ η, L.action g⁻¹ • e)
      change ω (P.inv (pointedConfigSMul L g⁻¹ η, L.action g⁻¹ • e)) =
        -ω (pointedConfigSMul L g⁻¹ η, L.action g⁻¹ • e) at hinvR
      rw [hPinv, ite_eq_right h'] at hinvR
      exact hinvR

@[simp] theorem smul_configForm_apply (g : G) (ω : ConfigForm I base L.toSymMultigraph)
    (η : PointedConfig S base L.toSymMultigraph.V) (e : L.toSymMultigraph.E) :
    configFormSMul L g ω (η, e) = ω (pointedConfigSMul L g⁻¹ η, L.action g⁻¹ • e) := rfl

@[simp] theorem smul_configForm_one (ω : ConfigForm I base L.toSymMultigraph) :
    configFormSMul L 1 ω = ω := ConfigForm.ext fun ⟨η, e⟩ ↦ by
  simp only [smul_configForm_apply, inv_one, smul_pointedConfig_one, map_one, one_smul]

@[simp] theorem smul_configForm_mul (g₁ g₂ : G) (ω : ConfigForm I base L.toSymMultigraph) :
    configFormSMul L (g₁ * g₂) ω = configFormSMul L g₁ (configFormSMul L g₂ ω) :=
  ConfigForm.ext fun ⟨η, e⟩ ↦ by
    simp only [smul_configForm_apply, mul_inv_rev, mul_comm g₂⁻¹ g₁⁻¹,
      ← smul_pointedConfig_mul, ← mul_smul, ← map_mul]

@[simp] theorem smul_configForm_add (g : G) (ω₁ ω₂ : ConfigForm I base L.toSymMultigraph) :
    configFormSMul L g (ω₁ + ω₂) = configFormSMul L g ω₁ + configFormSMul L g ω₂ :=
  ConfigForm.ext fun ⟨_, _⟩ ↦ rfl

@[simp] theorem smul_configForm_sub (g : G) (ω₁ ω₂ : ConfigForm I base L.toSymMultigraph) :
    configFormSMul L g (ω₁ - ω₂) = configFormSMul L g ω₁ - configFormSMul L g ω₂ :=
  ConfigForm.ext fun ⟨_, _⟩ ↦ rfl

@[simp] theorem smul_configForm_smul (g : G) (r : ℝ) (ω : ConfigForm I base L.toSymMultigraph) :
    configFormSMul L g (r • ω) = r • configFormSMul L g ω :=
  ConfigForm.ext fun ⟨_, _⟩ ↦ rfl

theorem smul_formDiff (g : G) (f : PointedConfig S base L.toSymMultigraph.V → ℝ) :
    configFormSMul L g (formDiff I base L.toSymMultigraph f) =
      formDiff I base L.toSymMultigraph (configFnSMul L g f) := ConfigForm.ext fun ⟨η, e⟩ ↦ by
  simp only [smul_configForm_apply, formDiff_apply, smul_configFn_apply, smul_pointedTransition]

theorem isClosedUniformForm_smul {g : G} {ω : ConfigForm I base L.toSymMultigraph}
    (hω : ω ∈ ClosedUniformForm I base L.toSymMultigraph) :
    configFormSMul L g ω ∈ ClosedUniformForm I base L.toSymMultigraph := by
  refine ⟨?_, ?_⟩
  · obtain ⟨R, hR⟩ := hω.1
    refine ⟨R, fun e η₁ η₂ hball ↦ ?_⟩
    simp only [ConfigForm.edgeComp_apply, smul_configForm_apply]
    refine hR (L.action g⁻¹ • e) (pointedConfigSMul L g⁻¹ η₁) (pointedConfigSMul L g⁻¹ η₂) ?_
    intro x hx
    simp only [smul_pointedConfig_apply, _root_.inv_inv]
    refine hball (L.action g • x) ?_
    rw [mem_ball] at hx ⊢
    rw [Aut.o_smul] at hx
    have hinv_e : L.action g • (L.action g⁻¹ • L.toSymMultigraph.o e) = L.toSymMultigraph.o e := by
      rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
    calc L.toSymMultigraph.edist (L.toSymMultigraph.o e) (L.action g • x)
        = L.toSymMultigraph.edist (L.action g • (L.action g⁻¹ • L.toSymMultigraph.o e))
            (L.action g • x) := by rw [hinv_e]
      _ = L.toSymMultigraph.edist (L.action g⁻¹ • L.toSymMultigraph.o e) x :=
          (L.action g).edist_smul _ _
      _ ≤ R := hx
  · obtain ⟨f, rfl⟩ := isClosedForm_iff_exact.mp hω.2
    rw [smul_formDiff]
    exact formDiff_mem_closedForm _

/-- Left `G`-action on `ClosedUniformForm I base L.toSymMultigraph`. -/
noncomputable def closedUniformFormSMul (g : G)
    (ω : ClosedUniformForm I base L.toSymMultigraph) :
    ClosedUniformForm I base L.toSymMultigraph :=
  ⟨configFormSMul L g ω.1, isClosedUniformForm_smul L ω.2⟩

@[simp] theorem coe_closedUniformFormSMul (g : G)
    (ω : ClosedUniformForm I base L.toSymMultigraph) :
    (closedUniformFormSMul L g ω : ConfigForm I base L.toSymMultigraph) =
      configFormSMul L g ω.1 := rfl

@[simp] theorem smul_uniformDiff (g : G) (f : UniformFn base L.toSymMultigraph) :
    closedUniformFormSMul L g (uniformDiff I base L.toSymMultigraph f) =
      uniformDiff I base L.toSymMultigraph (uniformFnSMul L g f) :=
  Subtype.ext (smul_formDiff L g f.1)

@[simp] theorem smul_uniformDiffZero (g : G) (f : UniformFnZero base L.toSymMultigraph) :
    closedUniformFormSMul L g (uniformDiffZero I base L.toSymMultigraph f) =
      uniformDiffZero I base L.toSymMultigraph (uniformFnZeroSMul L g f) :=
  Subtype.ext (smul_formDiff L g f.1)

end GroupActions

section InvariantSubspaces

variable {S : Type uS} (I : Interaction S) (base : S)
  {G : Type w} [CommGroup G] [Group.FG G] (L : CrystalLattice.{u, v, w} G)

/-- Submodule `C_unif(S^X)^G` of `G`-invariant uniform functions. -/
noncomputable def UniformFnInv : Submodule ℝ (UniformFn base L.toSymMultigraph) where
  carrier := {f | ∀ g : G, uniformFnSMul L g f = f}
  zero_mem' _ := Subtype.ext rfl
  add_mem' {a b} h₁ h₂ g := by
    apply Subtype.ext
    change configFnSMul L g (a.1 + b.1) = a.1 + b.1
    rw [smul_configFn_add, ← coe_uniformFnSMul L g a, h₁ g, ← coe_uniformFnSMul L g b, h₂ g]
  smul_mem' r {a} h g := by
    apply Subtype.ext
    change configFnSMul L g (r • a.1) = r • a.1
    rw [smul_configFn_smul, ← coe_uniformFnSMul L g a, h g]

@[simp] theorem mem_uniformFnInv {f : UniformFn base L.toSymMultigraph} :
    f ∈ UniformFnInv base L ↔ ∀ g : G, uniformFnSMul L g f = f := Iff.rfl

/-- Submodule `C⁰_unif(S^X)^G` of `G`-invariant uniform functions vanishing at `baseConfig`. -/
noncomputable def UniformFnZeroInv : Submodule ℝ (UniformFnZero base L.toSymMultigraph) where
  carrier := {f | ∀ g : G, uniformFnZeroSMul L g f = f}
  zero_mem' _ := Subtype.ext rfl
  add_mem' {a b} h₁ h₂ g := by
    apply Subtype.ext
    change configFnSMul L g (a.1 + b.1) = a.1 + b.1
    rw [smul_configFn_add, ← coe_uniformFnZeroSMul L g a, h₁ g,
      ← coe_uniformFnZeroSMul L g b, h₂ g]
  smul_mem' r {a} h g := by
    apply Subtype.ext
    change configFnSMul L g (r • a.1) = r • a.1
    rw [smul_configFn_smul, ← coe_uniformFnZeroSMul L g a, h g]

@[simp] theorem mem_uniformFnZeroInv {f : UniformFnZero base L.toSymMultigraph} :
    f ∈ UniformFnZeroInv base L ↔
      ∀ g : G, uniformFnZeroSMul L g f = f := Iff.rfl

/-- Space `𝒞 = Z¹_unif(S^X)^G` of shift-invariant closed uniform 1-forms. -/
noncomputable def invariantClosedUniformForms :
    Submodule ℝ (ClosedUniformForm I base L.toSymMultigraph) where
  carrier := {ω | ∀ g : G, closedUniformFormSMul L g ω = ω}
  zero_mem' _ := Subtype.ext (ConfigForm.ext fun ⟨_, _⟩ ↦ rfl)
  add_mem' {a b} h₁ h₂ g := by
    apply Subtype.ext
    change configFormSMul L g (a.1 + b.1) = a.1 + b.1
    rw [smul_configForm_add, ← coe_closedUniformFormSMul L g a, h₁ g,
      ← coe_closedUniformFormSMul L g b, h₂ g]
  smul_mem' r {a} h g := by
    apply Subtype.ext
    change configFormSMul L g (r • a.1) = r • a.1
    rw [smul_configForm_smul, ← coe_closedUniformFormSMul L g a, h g]

@[simp] theorem mem_invariantClosedUniformForms {ω : ClosedUniformForm I base L.toSymMultigraph} :
    ω ∈ invariantClosedUniformForms I base L ↔
      ∀ g : G, closedUniformFormSMul L g ω = ω := Iff.rfl

/-- Space `ℰ = ∂_X(C⁰_unif(S^X)^G)` of differentials of shift-invariant uniform functions. -/
noncomputable def invariantExactUniformForms :
    Submodule ℝ (ClosedUniformForm I base L.toSymMultigraph) :=
  Submodule.map (uniformDiffZero I base L.toSymMultigraph) (UniformFnZeroInv base L)

theorem mem_invariantExactUniformForms {ω : ClosedUniformForm I base L.toSymMultigraph} :
    ω ∈ invariantExactUniformForms I base L ↔
      ∃ f : UniformFnZero base L.toSymMultigraph,
        (∀ g : G, uniformFnZeroSMul L g f = f) ∧ uniformDiffZero I base L.toSymMultigraph f = ω :=
  Iff.rfl

theorem invariantExactUniformForms_le_invariantClosedUniformForms :
    invariantExactUniformForms I base L ≤ invariantClosedUniformForms I base L := by
  rintro ω ⟨f, hf, rfl⟩ g
  rw [smul_uniformDiffZero, hf g]

end InvariantSubspaces

section ShiftWeights

variable {S : Type uS} {I : Interaction S} {base : S}
  {G : Type w} [CommGroup G] [Group.FG G] {L : CrystalLattice.{u, v, w} G}
  (Sp : FreePartSplitting G) {Λ₀ : Set L.toSymMultigraph.V}
  (hΛ₀ : IsFundamentalDomain L.toSymMultigraph L.action Λ₀)

/-- The shift-weight function `𝔄^j_ξ(η) = ∑_{x ∈ η.support} n_j(τ_x) ξ(η x)`, where
`τ_x ∈ G` is the unique element with `x ∈ τ_x • Λ₀`. -/
noncomputable def shiftWeightFn (j : Fin L.dim) (ξ : ConservedSubspace I base)
    (η : PointedConfig S base L.toSymMultigraph.V) : ℝ :=
  ∑ x ∈ η.support, (Sp.coordInt (hΛ₀.orbitCoeff x) j : ℝ) * ξ.1 (η x)

theorem shiftWeightFn_def (j : Fin L.dim) (ξ : ConservedSubspace I base)
    (η : PointedConfig S base L.toSymMultigraph.V) :
    shiftWeightFn Sp hΛ₀ j ξ η =
      ∑ x ∈ η.support, (Sp.coordInt (hΛ₀.orbitCoeff x) j : ℝ) * ξ.1 (η x) := rfl

@[simp] theorem shiftWeightFn_baseConfig (j : Fin L.dim) (ξ : ConservedSubspace I base) :
    shiftWeightFn Sp hΛ₀ j ξ baseConfig = 0 := by
  simp [shiftWeightFn_def]

@[simp] theorem shiftWeightFn_add (j : Fin L.dim) (ξ₁ ξ₂ : ConservedSubspace I base) :
    shiftWeightFn Sp hΛ₀ j (ξ₁ + ξ₂) =
      shiftWeightFn Sp hΛ₀ j ξ₁ + shiftWeightFn Sp hΛ₀ j ξ₂ := by
  funext η
  simp only [shiftWeightFn_def, Pi.add_apply, Submodule.coe_add, mul_add, Finset.sum_add_distrib]

@[simp] theorem shiftWeightFn_smul (j : Fin L.dim) (r : ℝ) (ξ : ConservedSubspace I base) :
    shiftWeightFn Sp hΛ₀ j (r • ξ) = r • shiftWeightFn Sp hΛ₀ j ξ := by
  funext η
  simp only [shiftWeightFn_def, Pi.smul_apply, smul_eq_mul, SetLike.val_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

private lemma sum_eq_shiftWeightFn_of_support_subset (j : Fin L.dim) (ξ : ConservedSubspace I base)
    (η : PointedConfig S base L.toSymMultigraph.V) {U : Finset L.toSymMultigraph.V}
    (hU : η.support ⊆ U) :
    ∑ x ∈ U, (Sp.coordInt (hΛ₀.orbitCoeff x) j : ℝ) * ξ.1 (η x) =
      shiftWeightFn Sp hΛ₀ j ξ η := by
  rw [shiftWeightFn_def]
  exact (Finset.sum_subset hU fun x _ hx ↦ by
    rw [not_ne_iff.mp (mt mem_support.mpr hx), ξ.2.1, mul_zero]).symm

private lemma sum_powerset_cancel_of_mem_shift {V : Type v} [DecidableEq V]
    {Λ : Finset V} {w : V} (hw : w ∈ Λ) (F : Finset V → ℝ)
    (hF : ∀ Δ ∈ (Λ.erase w).powerset, F (insert w Δ) = F Δ) :
    ∑ Δ ∈ Λ.powerset, (-1 : ℝ) ^ (Λ.card - Δ.card) * F Δ = 0 := by
  have hwn := Finset.notMem_erase w Λ
  rw [← Finset.insert_erase hw, Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image, ← Finset.sum_add_distrib]
    · refine Finset.sum_eq_zero fun Δ h ↦ ?_
      have hle := Finset.card_le_card (Finset.mem_powerset.mp h)
      have hwΔ : w ∉ Δ := fun m ↦ hwn (Finset.mem_powerset.mp h m)
      simp only [Finset.card_insert_of_notMem hwn, Finset.card_insert_of_notMem hwΔ, hF Δ h]
      rw [show (Λ.erase w).card + 1 - Δ.card = ((Λ.erase w).card - Δ.card) + 1 by omega,
        Nat.add_sub_add_right, pow_succ]
      ring
    · intro Δ₁ h₁ Δ₂ h₂ heq
      have h1 : w ∉ Δ₁ := fun m ↦ hwn (Finset.mem_powerset.mp h₁ m)
      have h2 : w ∉ Δ₂ := fun m ↦ hwn (Finset.mem_powerset.mp h₂ m)
      ext z
      by_cases hzw : z = w
      · subst hzw; exact ⟨fun hz ↦ absurd hz h1, fun hz ↦ absurd hz h2⟩
      · have := Finset.ext_iff.mp heq z
        simpa [Finset.mem_insert, hzw] using this
  · refine Finset.disjoint_left.mpr fun Δ h₁ h₂ ↦ ?_
    obtain ⟨Δ', _, rfl⟩ := Finset.mem_image.mp h₂
    exact hwn (Finset.mem_powerset.mp h₁ (Finset.mem_insert_self w Δ'))

theorem shiftWeightFn_mem_uniformFnZero (j : Fin L.dim) (ξ : ConservedSubspace I base) :
    shiftWeightFn Sp hΛ₀ j ξ ∈ UniformFnZero base L.toSymMultigraph := by
  classical
  refine ⟨⟨0, fun Λ hΛ ↦ funext fun σ ↦ ?_⟩, shiftWeightFn_baseConfig Sp hΛ₀ j ξ⟩
  obtain ⟨u, hu, v, hv, huv⟩ : ∃ u ∈ Λ, ∃ v ∈ Λ, u ≠ v := by
    by_contra! h
    apply hΛ
    rw [SymMultigraph.diam_def]
    simp only [Nat.cast_zero, iSup_le_iff]
    intro u hu v hv
    simp [h u hu v hv]
  set η₀ := extendFinset base Λ σ
  rw [clusterCoeff_def, Finset.sum_congr rfl fun Δ hΔ ↦ by
      rw [← sum_eq_shiftWeightFn_of_support_subset Sp hΛ₀ j ξ (η₀.restrict ↑Δ) fun x hx ↦
        Finset.mem_powerset.mp hΔ (by
          by_cases hxΔ : x ∈ Δ
          · exact hxΔ
          · exfalso
            rw [mem_support, PointedConfig.restrict_apply_of_notMem _ (Finset.mem_coe.not.mpr hxΔ)]
              at hx
            exact hx rfl),
        Finset.mul_sum],
    Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  obtain ⟨w, hw, hwx⟩ : ∃ w ∈ Λ, w ≠ x :=
    if hxu : x = u then ⟨v, hv, hxu ▸ huv.symm⟩ else ⟨u, hu, Ne.symm hxu⟩
  refine sum_powerset_cancel_of_mem_shift hw _ fun Δ _ ↦ congrArg (fun s ↦ _ * ξ.1 s) ?_
  by_cases hxΔ : x ∈ Δ
  · simp [hxΔ, hwx.symm]
  · simp [hxΔ, hwx.symm]

/-- Bundled `shiftWeightFn Sp hΛ₀ j ξ` as an element of `UniformFnZero base L.toSymMultigraph`. -/
noncomputable def shiftWeightUniformFnZero (j : Fin L.dim) (ξ : ConservedSubspace I base) :
    UniformFnZero base L.toSymMultigraph :=
  ⟨shiftWeightFn Sp hΛ₀ j ξ, shiftWeightFn_mem_uniformFnZero Sp hΛ₀ j ξ⟩

@[simp] theorem coe_shiftWeightUniformFnZero (j : Fin L.dim) (ξ : ConservedSubspace I base) :
    (shiftWeightUniformFnZero Sp hΛ₀ j ξ : PointedConfig S base L.toSymMultigraph.V → ℝ) =
      shiftWeightFn Sp hΛ₀ j ξ := rfl

/-- Bundled `shiftWeightFn Sp hΛ₀ j ξ` as an element of `UniformFn base L.toSymMultigraph`. -/
noncomputable def shiftWeightUniformFn (j : Fin L.dim) (ξ : ConservedSubspace I base) :
    UniformFn base L.toSymMultigraph :=
  ⟨shiftWeightFn Sp hΛ₀ j ξ, (shiftWeightFn_mem_uniformFnZero Sp hΛ₀ j ξ).1⟩

@[simp] theorem coe_shiftWeightUniformFn (j : Fin L.dim) (ξ : ConservedSubspace I base) :
    (shiftWeightUniformFn Sp hΛ₀ j ξ : PointedConfig S base L.toSymMultigraph.V → ℝ) =
      shiftWeightFn Sp hΛ₀ j ξ := rfl

private lemma orbitCoeff_smul (g : G) (x : L.toSymMultigraph.V) :
    hΛ₀.orbitCoeff (L.action g • x) = g * hΛ₀.orbitCoeff x := by
  have hmem : L.action (hΛ₀.orbitCoeff x)⁻¹ • x ∈ Λ₀ := by
    obtain ⟨y, hy, hx⟩ := (hΛ₀.2.2 x).choose_spec.1
    have hx' : L.action (hΛ₀.orbitCoeff x) • y = x := hx
    have hy_eq : L.action (hΛ₀.orbitCoeff x)⁻¹ • x = y := by
      nth_rw 2 [← hx']
      rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
    rwa [hy_eq]
  have hx' : L.action g • x ∈ (fun y ↦ L.action (g * hΛ₀.orbitCoeff x) • y) '' Λ₀ :=
    ⟨L.action (hΛ₀.orbitCoeff x)⁻¹ • x, hmem, by
      dsimp only
      rw [← mul_smul, ← map_mul, mul_assoc, mul_inv_cancel, mul_one]⟩
  exact ((hΛ₀.2.2 (L.action g • x)).choose_spec.2 (g * hΛ₀.orbitCoeff x) hx').symm

/-- Shift-equivariance difference formula for the shift-weight function: for any `g : G`,
`𝔄^j_ξ - g • 𝔄^j_ξ = n_j(g) • ξ_X`. -/
theorem shiftWeightFn_sub_smul (g : G) (j : Fin L.dim) (ξ : ConservedSubspace I base) :
    shiftWeightFn Sp hΛ₀ j ξ - configFnSMul L g (shiftWeightFn Sp hΛ₀ j ξ) =
      (Sp.coordInt g j : ℝ) • conservedSum base L.toSymMultigraph.V ξ := by
  classical
  funext η
  change shiftWeightFn Sp hΛ₀ j ξ η - shiftWeightFn Sp hΛ₀ j ξ (pointedConfigSMul L g⁻¹ η) =
    (Sp.coordInt g j : ℝ) * conservedSum base L.toSymMultigraph.V ξ η
  have hsmul : shiftWeightFn Sp hΛ₀ j ξ (pointedConfigSMul L g⁻¹ η) =
      ∑ x ∈ η.support,
        (Sp.coordInt (g⁻¹ * hΛ₀.orbitCoeff x) j : ℝ) * ξ.1 (η x) := by
    rw [shiftWeightFn_def, support_smul_pointedConfig, Finset.sum_image]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hact : pointedConfigSMul L g⁻¹ η (L.action g⁻¹ • y) = η y := by
        rw [smul_pointedConfig_apply, _root_.inv_inv, ← mul_smul, ← map_mul,
          mul_inv_cancel, map_one, one_smul]
      rw [hact, orbitCoeff_smul]
    · intro y₁ _ y₂ _ hy
      exact action_smul_inj L g⁻¹ hy
  rw [hsmul, shiftWeightFn_def, conservedSum_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hcoord : (Sp.coordInt (g⁻¹ * hΛ₀.orbitCoeff x) j : ℝ) =
      (Sp.coordInt (hΛ₀.orbitCoeff x) j : ℝ) - (Sp.coordInt g j : ℝ) := by
    let j' : Fin (Module.finrank ℤ (Additive G)) := j
    have hc : Sp.coordInt (g⁻¹ * hΛ₀.orbitCoeff x) j' =
        Sp.coordInt (hΛ₀.orbitCoeff x) j' - Sp.coordInt g j' := by
      rw [Sp.coordInt_mul, Sp.coordInt_inv]; ring
    exact_mod_cast hc
  rw [hcoord]
  ring

/-- Difference formula for `shiftWeightFn` on free basis elements `σ_k`:
`(1 - σ_k) 𝔄^j_ξ = δ_{jk} ξ_X`. -/
theorem shiftWeightFn_sub_smul_gen (k j : Fin L.dim) (ξ : ConservedSubspace I base) :
    shiftWeightFn Sp hΛ₀ j ξ - configFnSMul L (Sp.gen k) (shiftWeightFn Sp hΛ₀ j ξ) =
      if j = k then conservedSum base L.toSymMultigraph.V ξ else 0 := by
  rw [shiftWeightFn_sub_smul Sp hΛ₀ (Sp.gen k) j ξ]
  let k' : Fin (Module.finrank ℤ (Additive G)) := k
  let j' : Fin (Module.finrank ℤ (Additive G)) := j
  have hgen : Sp.coordInt (Sp.gen k') j' = if j' = k' then 1 else 0 := Sp.coordInt_gen k' j'
  change (Sp.coordInt (Sp.gen k') j' : ℝ) • conservedSum base L.toSymMultigraph.V ξ = _
  rw [hgen]
  have hjk : (j' = k') ↔ (j = k) := Iff.rfl
  by_cases h : j = k
  · have h' : j' = k' := hjk.mpr h
    rw [ite_eq_left h', ite_eq_left h]; simp
  · have h' : j' ≠ k' := mt hjk.mp h
    rw [ite_eq_right h', ite_eq_right h]; simp

/-- Shift invariance of differentials of shift-weight functions: `∂_X 𝔄^j_ξ ∈ Z¹_unif(S^X)^G`. -/
theorem uniformDiff_shiftWeightFn_mem_invariantClosedUniformForms (j : Fin L.dim)
    (ξ : ConservedSubspace I base) :
    uniformDiff I base L.toSymMultigraph (shiftWeightUniformFn Sp hΛ₀ j ξ) ∈
      invariantClosedUniformForms I base L := by
  intro g
  apply Subtype.ext
  rw [coe_closedUniformFormSMul, coe_uniformDiff, coe_shiftWeightUniformFn, smul_formDiff]
  have hdiff : configFnSMul L g (shiftWeightFn Sp hΛ₀ j ξ) =
      shiftWeightFn Sp hΛ₀ j ξ -
        (Sp.coordInt g j : ℝ) • conservedSum base L.toSymMultigraph.V ξ := by
    have h := shiftWeightFn_sub_smul Sp hΛ₀ g j ξ
    have hfun : ∀ a b c : PointedConfig S base L.toSymMultigraph.V → ℝ,
        a - b = c → b = a - c := fun a b c hab ↦ by
      ext η; have := congrFun hab η; simp only [Pi.sub_apply] at this ⊢; linarith
    exact hfun _ _ _ h
  rw [hdiff, map_sub, map_smul, formDiff_conservedSum_eq_zero, smul_zero, sub_zero]

end ShiftWeights

section DecompositionSubspaces

variable {S : Type uS} (I : Interaction S) (base : S)
  {G : Type w} [CommGroup G] [Group.FG G] (L : CrystalLattice.{u, v, w} G)
  (Sp : FreePartSplitting G) {Λ₀ : Set L.toSymMultigraph.V}
  (hΛ₀ : IsFundamentalDomain L.toSymMultigraph L.action Λ₀)

/-- Linear map `(Fin L.dim → ConservedSubspace I base) →ₗ[ℝ] UniformFnZero base L.toSymMultigraph`
sending `(ζ₁, …, ζ_d)` to `∑ j, 𝔄^j_{ζ_j}`. -/
noncomputable def shiftWeightSumMap :
    (Fin L.dim → ConservedSubspace I base) →ₗ[ℝ] UniformFnZero base L.toSymMultigraph where
  toFun ζ := ∑ j : Fin L.dim, shiftWeightUniformFnZero Sp hΛ₀ j (ζ j)
  map_add' ζ₁ ζ₂ := Subtype.ext <| funext fun η ↦ by
    simp [Finset.sum_add_distrib]
  map_smul' r ζ := Subtype.ext <| funext fun η ↦ by
    simp [Finset.mul_sum]

@[simp] theorem coe_shiftWeightSumMap (ζ : Fin L.dim → ConservedSubspace I base) :
    (shiftWeightSumMap I base L Sp hΛ₀ ζ : PointedConfig S base L.toSymMultigraph.V → ℝ) =
      ∑ j : Fin L.dim, shiftWeightFn Sp hΛ₀ j (ζ j) := by
  ext η
  have hsum : ∀ s : Finset (Fin L.dim),
      (∑ j ∈ s, shiftWeightUniformFnZero Sp hΛ₀ j (ζ j)).1 η =
        ∑ j ∈ s, shiftWeightFn Sp hΛ₀ j (ζ j) η := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (shiftWeightUniformFnZero Sp hΛ₀ a (ζ a)).1 η +
            (∑ j ∈ s, shiftWeightUniformFnZero Sp hΛ₀ j (ζ j)).1 η = _
        rw [ih]; rfl
  simp [shiftWeightSumMap, Finset.sum_apply, hsum]

/-- Subspace `𝒱 = span_ℝ { 𝔄^j_ξ | ξ ∈ Consv^φ(S), j = 1,…,d } ⊆ C⁰_unif(S^X)`. -/
noncomputable def shiftWeightSubspace : Submodule ℝ (UniformFnZero base L.toSymMultigraph) :=
  LinearMap.range (shiftWeightSumMap I base L Sp hΛ₀)

/-- Subspace `∂_X 𝒱 ⊆ Z¹_unif(S^X)`. -/
noncomputable def shiftWeightDiffSubspace :
    Submodule ℝ (ClosedUniformForm I base L.toSymMultigraph) :=
  Submodule.map (uniformDiffZero I base L.toSymMultigraph) (shiftWeightSubspace I base L Sp hΛ₀)

/-- Composite map `⨁_{j=1}^d Consv^φ(S) →ₗ[ℝ] ∂_X 𝒱`. -/
noncomputable def conservedPowToShiftWeightDiff :
    (Fin L.dim → ConservedSubspace I base) →ₗ[ℝ] shiftWeightDiffSubspace I base L Sp hΛ₀ :=
  ((uniformDiffZero I base L.toSymMultigraph).comp (shiftWeightSumMap I base L Sp hΛ₀)).codRestrict
    (shiftWeightDiffSubspace I base L Sp hΛ₀) fun ζ ↦
      ⟨shiftWeightSumMap I base L Sp hΛ₀ ζ, ⟨ζ, rfl⟩, rfl⟩

theorem conservedPowToShiftWeightDiff_surjective :
    Function.Surjective (conservedPowToShiftWeightDiff I base L Sp hΛ₀) := by
  rintro ⟨ω, ⟨f, ⟨ζ, rfl⟩, rfl⟩⟩
  exact ⟨ζ, Subtype.ext rfl⟩

theorem shiftWeightDiffSubspace_le_invariantClosedUniformForms :
    shiftWeightDiffSubspace I base L Sp hΛ₀ ≤ invariantClosedUniformForms I base L := by
  rintro ω ⟨f, ⟨ζ, rfl⟩, rfl⟩ g
  change closedUniformFormSMul L g (uniformDiffZero I base L.toSymMultigraph
      (∑ j : Fin L.dim, shiftWeightUniformFnZero Sp hΛ₀ j (ζ j))) =
    uniformDiffZero I base L.toSymMultigraph
      (∑ j : Fin L.dim, shiftWeightUniformFnZero Sp hΛ₀ j (ζ j))
  rw [map_sum]
  have hlin : ∀ (s : Finset (Fin L.dim))
      (F : Fin L.dim → ClosedUniformForm I base L.toSymMultigraph),
      closedUniformFormSMul L g (∑ j ∈ s, F j) = ∑ j ∈ s, closedUniformFormSMul L g (F j) := by
    intro s F
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        apply Subtype.ext
        exact ConfigForm.ext fun ⟨_, _⟩ ↦ rfl
    | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have hadd : ∀ α β : ClosedUniformForm I base L.toSymMultigraph,
            closedUniformFormSMul L g (α + β) =
              closedUniformFormSMul L g α + closedUniformFormSMul L g β := fun α β ↦
          Subtype.ext (smul_configForm_add L g α.1 β.1)
        rw [hadd, ih]
  rw [hlin]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmem := uniformDiff_shiftWeightFn_mem_invariantClosedUniformForms Sp hΛ₀ j (ζ j) g
  exact Subtype.ext (congrArg Subtype.val hmem)

theorem shiftWeightSumMap_injective_and_diff_injective
    (hIQ : I.IsIrreduciblyQuantified base) (ζ : Fin L.dim → ConservedSubspace I base)
    (hdiff : uniformDiffZero I base L.toSymMultigraph (shiftWeightSumMap I base L Sp hΛ₀ ζ) = 0) :
    ζ = 0 := by
  have _ : Infinite L.toSymMultigraph.V := L.infinite_V
  have hker : shiftWeightSumMap I base L Sp hΛ₀ ζ ∈
      LinearMap.ker (uniformDiffZero I base L.toSymMultigraph) := hdiff
  obtain ⟨ξ, hξ⟩ := (conservedEquivKerUniformDiffZero L.isLocale hIQ).surjective ⟨_, hker⟩
  have hfn : (shiftWeightSumMap I base L Sp hΛ₀ ζ).1 = conservedSum base L.toSymMultigraph.V ξ :=
    congrArg (fun u : LinearMap.ker (uniformDiffZero I base L.toSymMultigraph) ↦ u.1.1) hξ.symm
  ext j s
  have hact : configFnSMul L (Sp.gen j) (shiftWeightSumMap I base L Sp hΛ₀ ζ).1 =
      (shiftWeightSumMap I base L Sp hΛ₀ ζ).1 := by
    rw [hfn, smul_configFn_conservedSum]
  have hsub : (shiftWeightSumMap I base L Sp hΛ₀ ζ).1 -
      configFnSMul L (Sp.gen j) (shiftWeightSumMap I base L Sp hΛ₀ ζ).1 = 0 := by
    rw [hact, sub_self]
  have hsum_sub : (shiftWeightSumMap I base L Sp hΛ₀ ζ).1 -
      configFnSMul L (Sp.gen j) (shiftWeightSumMap I base L Sp hΛ₀ ζ).1 =
      conservedSum base L.toSymMultigraph.V (ζ j) := by
    rw [coe_shiftWeightSumMap]
    have hsm : configFnSMul L (Sp.gen j) (∑ i : Fin L.dim, shiftWeightFn Sp hΛ₀ i (ζ i)) =
        ∑ i : Fin L.dim, configFnSMul L (Sp.gen j) (shiftWeightFn Sp hΛ₀ i (ζ i)) := by
      ext η; simp [Finset.sum_apply]
    rw [hsm, ← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin L.dim,
        shiftWeightFn Sp hΛ₀ i (ζ i) -
          configFnSMul L (Sp.gen j) (shiftWeightFn Sp hΛ₀ i (ζ i)) =
          if i = j then conservedSum base L.toSymMultigraph.V (ζ j) else 0 := fun i ↦ by
      rw [shiftWeightFn_sub_smul_gen Sp hΛ₀ j i (ζ i)]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    simp_rw [hterm]
    simp
  rw [hsum_sub] at hsub
  have hj0 : ζ j = 0 := conservedSum_injective base L.toSymMultigraph.V (by
    ext η; simpa [conservedSum_def] using congrFun hsub η)
  rw [hj0]; rfl

/-- `(ζ₁,…,ζ_d) ↦ ∑_j ∂_X 𝔄^j_{ζ_j}` is an `ℝ`-linear isomorphism
`⨁_{j=1}^d Consv^φ(S) ≃ₗ[ℝ] ∂_X 𝒱`. -/
noncomputable def conservedPowEquivShiftWeightDiffSubspace
    (hIQ : I.IsIrreduciblyQuantified base) :
    (Fin L.dim → ConservedSubspace I base) ≃ₗ[ℝ] shiftWeightDiffSubspace I base L Sp hΛ₀ :=
  LinearEquiv.ofBijective (conservedPowToShiftWeightDiff I base L Sp hΛ₀)
    ⟨fun ζ₁ ζ₂ h ↦ by
      rw [← sub_eq_zero, ← map_sub] at h
      exact sub_eq_zero.mp (shiftWeightSumMap_injective_and_diff_injective I base L Sp hΛ₀ hIQ
        (ζ₁ - ζ₂) (congrArg Subtype.val h)),
     conservedPowToShiftWeightDiff_surjective I base L Sp hΛ₀⟩

/-- Dimension formula `dim_ℝ(∂_X 𝒱) = dim_ℝ(Consv^φ(S)) * dim L`. -/
theorem finrank_shiftWeightDiffSubspace (hIQ : I.IsIrreduciblyQuantified base) :
    Module.finrank ℝ (shiftWeightDiffSubspace I base L Sp hΛ₀) =
      Module.finrank ℝ (ConservedSubspace I base) * L.dim := by
  rw [← (conservedPowEquivShiftWeightDiffSubspace I base L Sp hΛ₀ hIQ).finrank_eq,
    Module.finrank, Module.finrank, rank_fun_eq_lift_mul, Fintype.card_fin,
    Cardinal.toNat_mul, Cardinal.toNat_natCast, Cardinal.toNat_lift, mul_comm]

/-- Disjointness `ℰ ⊓ ∂_X 𝒱 = ⊥` inside `Z¹_unif(S^X)`. -/
theorem invariantExact_inf_shiftWeightDiff_eq_bot (hIQ : I.IsIrreduciblyQuantified base) :
    invariantExactUniformForms I base L ⊓ shiftWeightDiffSubspace I base L Sp hΛ₀ = ⊥ := by
  have _ : Infinite L.toSymMultigraph.V := L.infinite_V
  rw [eq_bot_iff]
  rintro ω ⟨⟨f, hf_inv, hf_eq⟩, ⟨_, ⟨ζ, rfl⟩, hω⟩⟩
  have hdiff0 : uniformDiffZero I base L.toSymMultigraph
      (f - shiftWeightSumMap I base L Sp hΛ₀ ζ) = 0 := by
    rw [map_sub, hf_eq, ← hω, sub_self]
  obtain ⟨ξ, hξ⟩ := (conservedEquivKerUniformDiffZero L.isLocale hIQ).surjective ⟨_, hdiff0⟩
  have hfn : (f - shiftWeightSumMap I base L Sp hΛ₀ ζ).1 =
      conservedSum base L.toSymMultigraph.V ξ :=
    congrArg (fun u : LinearMap.ker (uniformDiffZero I base L.toSymMultigraph) ↦ u.1.1) hξ.symm
  have hζ0 : ∀ j : Fin L.dim, ζ j = 0 := fun j ↦ by
    have hf_act : configFnSMul L (Sp.gen j) f.1 = f.1 := congrArg Subtype.val (hf_inv (Sp.gen j))
    have hξ_act : configFnSMul L (Sp.gen j) (f - shiftWeightSumMap I base L Sp hΛ₀ ζ).1 =
        (f - shiftWeightSumMap I base L Sp hΛ₀ ζ).1 := by
      rw [hfn, smul_configFn_conservedSum]
    have hA_act : (shiftWeightSumMap I base L Sp hΛ₀ ζ).1 -
        configFnSMul L (Sp.gen j) (shiftWeightSumMap I base L Sp hΛ₀ ζ).1 = 0 := by
      have h1 : (f - shiftWeightSumMap I base L Sp hΛ₀ ζ).1 -
          configFnSMul L (Sp.gen j) (f - shiftWeightSumMap I base L Sp hΛ₀ ζ).1 = 0 := by
        rw [hξ_act, sub_self]
      have h2 : f.1 - configFnSMul L (Sp.gen j) f.1 = 0 := by rw [hf_act, sub_self]
      ext η
      have e1 := congrFun h1 η
      have e2 := congrFun h2 η
      simp only [AddSubgroupClass.coe_sub, Pi.sub_apply, Pi.zero_apply,
        smul_configFn_apply] at e1 e2 ⊢
      linarith
    have hsum_sub : (shiftWeightSumMap I base L Sp hΛ₀ ζ).1 -
        configFnSMul L (Sp.gen j) (shiftWeightSumMap I base L Sp hΛ₀ ζ).1 =
        conservedSum base L.toSymMultigraph.V (ζ j) := by
      rw [coe_shiftWeightSumMap]
      have hsm : configFnSMul L (Sp.gen j) (∑ i : Fin L.dim, shiftWeightFn Sp hΛ₀ i (ζ i)) =
          ∑ i : Fin L.dim, configFnSMul L (Sp.gen j) (shiftWeightFn Sp hΛ₀ i (ζ i)) := by
        ext η; simp [Finset.sum_apply]
      rw [hsm, ← Finset.sum_sub_distrib]
      have hterm : ∀ i : Fin L.dim,
          shiftWeightFn Sp hΛ₀ i (ζ i) -
            configFnSMul L (Sp.gen j) (shiftWeightFn Sp hΛ₀ i (ζ i)) =
            if i = j then conservedSum base L.toSymMultigraph.V (ζ j) else 0 := fun i ↦ by
        rw [shiftWeightFn_sub_smul_gen Sp hΛ₀ j i (ζ i)]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      simp_rw [hterm]
      simp
    rw [hsum_sub] at hA_act
    exact conservedSum_injective base L.toSymMultigraph.V (by
      ext η; simpa [conservedSum_def] using congrFun hA_act η)
  have hζ_zero : ζ = 0 := funext hζ0
  rw [← hω, hζ_zero, map_zero, map_zero]
  rfl

end DecompositionSubspaces

end Papers.arxiv_2208_14917
