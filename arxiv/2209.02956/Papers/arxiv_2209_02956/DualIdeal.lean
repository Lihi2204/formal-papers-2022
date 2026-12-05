module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. G. Cabrera-Padilla, A. Jiménez-Vargas,
   D. Ruiz-Casternado, "On composition ideals and dual ideals of bounded holomorphic mappings",
   arXiv:2209.02956, https://arxiv.org/abs/2209.02956. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachIdeal.Basic
public import PaperLib.Analysis.BanachIdeal.MujicaLinearization
public import PaperLib.Analysis.BanachIdeal.PIntegral
public import Papers.arxiv_2209_02956.BoundedHolomorphicIdeal
public import Papers.arxiv_2209_02956.PIntegralHolomorphic
public import Papers.arxiv_2209_02956.RangeIdeals

/-!
# Bounded-Holomorphic Dual Ideals

Formalizes Section 4 of M. G. Cabrera-Padilla, A. Jiménez-Vargas, and D. Ruiz-Casternado,
*On composition ideals and dual ideals of bounded holomorphic mappings* (`arXiv:2209.02956`):

## Main declarations

* `Papers.arxiv_2209_02956.holomorphicTranspose`,
  `Papers.arxiv_2209_02956.norm_holomorphicTranspose`,
  `Papers.arxiv_2209_02956.predualDualEquiv_comp_holomorphicTranspose`: the transpose operator
  $f^t : F^* \to \mathcal{H}^\infty(U)$ given by $f^t(y^*) = y^* \circ f$, its norm identity
  $\|f^t\| = \|f\|_\infty$, and the factorization $J_U \circ f^t = (T_f)^*$ (`Definition 4.1`).
* `Papers.arxiv_2209_02956.dualBoundedHolomorphicIdeal`,
  `Papers.arxiv_2209_02956.dualBoundedHolomorphicNorm`,
  `Papers.arxiv_2209_02956.dualNormedBoundedHolomorphicIdeal`,
  `Papers.arxiv_2209_02956.dualBanachBoundedHolomorphicIdeal`: the bounded-holomorphic dual
  ideal $(\mathcal{I}^{\mathcal{H}^\infty})^{\mathrm{dual}}$ and its dual ideal norm
  (`Definition 4.2`).
* `Papers.arxiv_2209_02956.dualBoundedHolomorphicIdeal_eq_comp`,
  `Papers.arxiv_2209_02956.dualBoundedHolomorphicNorm_eq_compNorm`,
  `Papers.arxiv_2209_02956.dualNormedBoundedHolomorphicIdeal_eq_comp`,
  `Papers.arxiv_2209_02956.dualBanachBoundedHolomorphicIdeal_eq_comp`: coincidence
  $((\mathcal{I}^{\mathcal{H}^\infty})^{\mathrm{dual}},
  \|\cdot\|_{(\mathcal{I}^{\mathcal{H}^\infty})^{\mathrm{dual}}}) =
  (\mathcal{I}^{\mathrm{dual}} \circ \mathcal{H}^\infty,
  \|\cdot\|_{\mathcal{I}^{\mathrm{dual}} \circ \mathcal{H}^\infty})$
  (`Theorem 4.3`, ).
* `Papers.arxiv_2209_02956.finiteRankBoundedHolomorphicIdeal_eq_dual`,
  `Papers.arxiv_2209_02956.approximableBoundedHolomorphicIdeal_eq_dual`,
  `Papers.arxiv_2209_02956.compactBoundedHolomorphicIdeal_eq_dual`,
  `Papers.arxiv_2209_02956.weaklyCompactBoundedHolomorphicIdeal_eq_dual`: transpose
  characterizations of $\mathcal{H}^\infty_{\mathcal{F}}$,
  $\mathcal{H}^\infty_{\overline{\mathcal{F}}}$, $\mathcal{H}^\infty_{\mathcal{K}}$, and
  $\mathcal{H}^\infty_{\mathcal{W}}$ (`Corollary 4.4`).
* `Papers.arxiv_2209_02956.oneIntegralBoundedHolomorphicIdeal_eq_dual`,
  `Papers.arxiv_2209_02956.oneIntegralBanachBoundedHolomorphicIdeal_eq_dual`: transpose
  characterization and isometric norm identity for $1$-integral bounded holomorphic mappings
  (`Corollary 4.5`).

## Source correspondence

* `main.tex` (`arXiv:2209.02956`, Section 4):
  * Definition 4.1 — `holomorphicTranspose`, `norm_holomorphicTranspose`,
    `predualDualEquiv_comp_holomorphicTranspose`.
  * Definition 4.2 — `dualBoundedHolomorphicIdeal`, `dualBoundedHolomorphicNorm`,
    `dualNormedBoundedHolomorphicIdeal`, `dualBanachBoundedHolomorphicIdeal`.
  *  (Theorem 4.3) — `dualBoundedHolomorphicIdeal_eq_comp`,
    `dualBoundedHolomorphicNorm_eq_compNorm`, `dualNormedBoundedHolomorphicIdeal_eq_comp`,
    `dualBanachBoundedHolomorphicIdeal_eq_comp`.
  * Corollary 4.4 — `finiteRankBoundedHolomorphicIdeal_eq_dual`,
    `approximableBoundedHolomorphicIdeal_eq_dual`, `compactBoundedHolomorphicIdeal_eq_dual`,
    `weaklyCompactBoundedHolomorphicIdeal_eq_dual`.
  * Corollary 4.5 — `oneIntegralBoundedHolomorphicIdeal_eq_dual`,
    `oneIntegralBanachBoundedHolomorphicIdeal_eq_dual`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction ContinuousLinearMap Filter Metric NormedSpace Set TopologicalSpace
open TauCeti TauCeti.BoundedHolomorphicFunctions
open scoped ENNReal NNReal Topology

universe u

namespace Papers.arxiv_2209_02956

/-! ### Section 4: Transpose of a Bounded Holomorphic Mapping (Definition 4.1) -/

section Transpose

variable {H E F G : Type*}
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- The **transpose** `f^t : F^* →L[ℂ] H^∞(U)` of a bounded holomorphic mapping `f ∈ H^∞(U, F)`,
defined by `f^t(y^*) = y^* ∘ f` (`Definition 4.1`, `\cite{AroSch-76, Rya-88}`). -/
def holomorphicTranspose {U : Opens E} (f : boundedHolomorphicFunctions F U) :
    StrongDual ℂ F →L[ℂ] boundedHolomorphicFunctions ℂ U :=
  LinearMap.mkContinuous
    { toFun yStar := postcomp yStar f
      map_add' y₁ y₂ := by ext z; simp
      map_smul' c y := by ext z; simp }
    ‖f‖ fun yStar ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, mul_comm ‖f‖]
      exact norm_postcomp_apply_le yStar f

@[simp]
theorem holomorphicTranspose_apply {U : Opens E} (f : boundedHolomorphicFunctions F U)
    (yStar : StrongDual ℂ F) :
    holomorphicTranspose f yStar = postcomp yStar f := by
  simp [holomorphicTranspose]

private lemma holomorphicTranspose_eq_transpose {U : Opens E}
    (f : boundedHolomorphicFunctions F U) :
    holomorphicTranspose f = transpose f := by
  ext yStar z; simp

/-- The transpose operator satisfies `‖f^t‖ = ‖f‖_∞` (`Definition 4.1`). -/
@[simp]
theorem norm_holomorphicTranspose {U : Opens E} (f : boundedHolomorphicFunctions F U) :
    ‖holomorphicTranspose f‖ = ‖f‖ := by
  rw [holomorphicTranspose_eq_transpose]
  exact norm_transpose f

/-- Linearity of `f ↦ f^t` under addition. -/
theorem holomorphicTranspose_add {U : Opens E} (f₁ f₂ : boundedHolomorphicFunctions F U) :
    holomorphicTranspose (f₁ + f₂) = holomorphicTranspose f₁ + holomorphicTranspose f₂ := by
  ext yStar z; simp

/-- Linearity of `f ↦ f^t` under scalar multiplication. -/
theorem holomorphicTranspose_smul {U : Opens E} (c : ℂ) (f : boundedHolomorphicFunctions F U) :
    holomorphicTranspose (c • f) = c • holomorphicTranspose f := by
  ext yStar z; simp

/-- Transpose of a rank-one bounded holomorphic map `g · y` (`Definition 4.1`). -/
theorem holomorphicTranspose_smulLeft (U : Opens E) (g : boundedHolomorphicFunctions ℂ U)
    (y : F) :
    holomorphicTranspose (smulLeft g y) =
      (NormedSpace.inclusionInDoubleDual ℂ F y).smulRight g := by
  ext yStar z
  simp [NormedSpace.dual_def, mul_comm]

/-- Transpose of a two-sided composition `S ∘ f ∘ h`. -/
theorem holomorphicTranspose_comp {V : Opens H} {U : Opens E} (S : F →L[ℂ] G)
    (f : boundedHolomorphicFunctions F U) {h : H → E} (hh : DifferentiableOn ℂ h V)
    (hVU : Set.MapsTo h V U) :
    holomorphicTranspose (postcomp S (compHolomorphic h hh hVU f)) =
      (compHolomorphic h hh hVU).comp ((holomorphicTranspose f).comp (precomp ℂ S)) := by
  ext zStar v; simp

/-- Relation between the transpose `f^t`, Mujica's duality isomorphism `J_U`, and the adjoint
`(T_f)^*` of the linearization: `J_U ∘ f^t = (T_f)^*` (`Section 4`). -/
theorem predualDualEquiv_comp_holomorphicTranspose [CompleteSpace F] {U : Opens E}
    (f : boundedHolomorphicFunctions F U) :
    (predualDualEquiv U).toLinearIsometry.toContinuousLinearMap.comp (holomorphicTranspose f) =
      precomp ℂ (linearization (U := U) f) := by
  rw [holomorphicTranspose_eq_transpose]
  exact predualDualEquiv_comp_transpose f

/-- Equivalent form `f^t = J_U⁻¹ ∘ (T_f)^*` (`Section 4`). -/
theorem holomorphicTranspose_eq_predualDualEquiv_symm_comp [CompleteSpace F] {U : Opens E}
    (f : boundedHolomorphicFunctions F U) :
    holomorphicTranspose f =
      (predualDualEquiv U).symm.toLinearIsometry.toContinuousLinearMap.comp
        (precomp ℂ (linearization (U := U) f)) := by
  apply ContinuousLinearMap.ext
  intro yStar
  apply (predualDualEquiv U).injective
  simp

end Transpose

/-! ### Section 4: Bounded-Holomorphic Dual Ideal and Theorem 4.3 -/

/-- Membership in the bounded-holomorphic dual ideal `(I^{H^∞})^{dual}(U, F)`:
`f^t ∈ I(F^*, H^∞(U))` (`Definition 4.2`). -/
def dualBoundedHolomorphicMem (I : ContinuousLinearMap.OperatorIdeal.{u}) {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} (f : boundedHolomorphicFunctions F U) : Prop :=
  holomorphicTranspose f ∈ I.component (StrongDual ℂ F) (boundedHolomorphicFunctions ℂ U)

/-- Dual ideal norm `‖f‖_{(I^{H^∞})^{dual}} = ‖f^t‖_I` (`Definition 4.2`). -/
def dualBoundedHolomorphicNorm (I : ContinuousLinearMap.NormedOperatorIdeal.{u}) {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Opens E} (f : boundedHolomorphicFunctions F U)
    (hf : dualBoundedHolomorphicMem I.toOperatorIdeal f) : ℝ :=
  I.opNorm ⟨holomorphicTranspose f, hf⟩

private lemma topologicalSpace_bhf_eq {E : Type u} {F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (U : Opens E) :
    (inferInstance : TopologicalSpace (boundedHolomorphicFunctions F U)) =
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  refine TopologicalSpace.ext_nhds fun x ↦ Filter.ext fun s ↦ ?_
  rw [Metric.nhds_basis_ball.mem_iff]

private lemma topologicalSpace_strongDual_eq (X : Type u)
    [NormedAddCommGroup X] [NormedSpace ℂ X] :
    (inferInstance : TopologicalSpace (StrongDual ℂ X)) =
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  refine TopologicalSpace.ext_nhds fun x ↦ Filter.ext fun s ↦ ?_
  rw [Metric.nhds_basis_ball.mem_iff]

private abbrev IdealCLM (X Y : Type u)
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] :=
  @ContinuousLinearMap ℂ ℂ _ _ (RingHom.id ℂ) X
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace
    NormedAddCommGroup.toAddCommGroup.toAddCommMonoid Y
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace
    NormedAddCommGroup.toAddCommGroup.toAddCommMonoid
    NormedSpace.toModule NormedSpace.toModule

private noncomputable def toMetricCLM {X Y : Type u}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {tX : TopologicalSpace X} {tY : TopologicalSpace Y}
    (htX : tX = PseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (htY : tY = PseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (T : @ContinuousLinearMap ℂ ℂ _ _ (RingHom.id ℂ) X tX _ Y tY _ _ _) :
    IdealCLM X Y :=
  @ContinuousLinearMap.mk ℂ ℂ _ _ (RingHom.id ℂ) X
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace
    NormedAddCommGroup.toAddCommGroup.toAddCommMonoid Y
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace
    NormedAddCommGroup.toAddCommGroup.toAddCommMonoid
    NormedSpace.toModule NormedSpace.toModule
    T.toLinearMap (by subst htX htY; exact T.cont)

private lemma mem_component_toMetricCLM (I : ContinuousLinearMap.OperatorIdeal.{u})
    {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (tX : TopologicalSpace X) (tY : TopologicalSpace Y)
    (htX : tX = PseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (htY : tY = PseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (instCA : @ContinuousAdd Y tY _)
    (instM : @Module ℂ (@ContinuousLinearMap ℂ ℂ _ _ (RingHom.id ℂ) X tX _ Y tY _ _ _) _
      (@ContinuousLinearMap.addCommMonoid ℂ ℂ _ _ (RingHom.id ℂ) X tX _ Y tY _ _ _ instCA))
    (S : @Submodule ℂ (@ContinuousLinearMap ℂ ℂ _ _ (RingHom.id ℂ) X tX _ Y tY _ _ _) _
      (@ContinuousLinearMap.addCommMonoid ℂ ℂ _ _ (RingHom.id ℂ) X tX _ Y tY _ _ _ instCA)
      instM)
    (hS : @SetLike.coe
      (@Submodule ℂ (@ContinuousLinearMap ℂ ℂ _ _ (RingHom.id ℂ) X tX _ Y tY _ _ _) _
        (@ContinuousLinearMap.addCommMonoid ℂ ℂ _ _ (RingHom.id ℂ) X tX _ Y tY _ _ _ instCA)
        instM)
      (@ContinuousLinearMap ℂ ℂ _ _ (RingHom.id ℂ) X tX _ Y tY _ _ _)
      (@Submodule.setLike _ _ _
        (@ContinuousLinearMap.addCommMonoid ℂ ℂ _ _ (RingHom.id ℂ) X tX _ Y tY _ _ _ instCA)
        instM) S =
      (by subst htX htY; exact (I.component X Y : Set (X →L[ℂ] Y))))
    (T : @ContinuousLinearMap ℂ ℂ _ _ (RingHom.id ℂ) X tX _ Y tY _ _ _) :
    toMetricCLM (tX := tX) (tY := tY) htX htY T ∈ I.component X Y ↔
      @Membership.mem
        (@ContinuousLinearMap ℂ ℂ _ _ (RingHom.id ℂ) X tX _ Y tY _ _ _)
        (@Submodule ℂ (@ContinuousLinearMap ℂ ℂ _ _ (RingHom.id ℂ) X tX _ Y tY _ _ _) _
          (@ContinuousLinearMap.addCommMonoid ℂ ℂ _ _ (RingHom.id ℂ) X tX _ Y tY _ _ _ instCA)
          instM)
        (@SetLike.instMembership
          (@Submodule ℂ (@ContinuousLinearMap ℂ ℂ _ _ (RingHom.id ℂ) X tX _ Y tY _ _ _) _
            (@ContinuousLinearMap.addCommMonoid ℂ ℂ _ _ (RingHom.id ℂ) X tX _ Y tY _ _ _ instCA)
            instM)
          (@ContinuousLinearMap ℂ ℂ _ _ (RingHom.id ℂ) X tX _ Y tY _ _ _)
          (@Submodule.setLike _ _ _
            (@ContinuousLinearMap.addCommMonoid ℂ ℂ _ _ (RingHom.id ℂ) X tX _ Y tY _ _ _ instCA)
            instM))
        S T := by
  subst htX htY
  change toMetricCLM (tX := _) (tY := _) rfl rfl T ∈ (I.component X Y : Set (X →L[ℂ] Y)) ↔
    T ∈ @SetLike.coe _ _ (@Submodule.setLike _ _ _ _ instM) S
  rw [hS]
  rfl

private lemma component_iff_of_factor (I : ContinuousLinearMap.OperatorIdeal.{u})
    {X Y Z : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (J : Y →L[ℂ] Z) (Jinv : Z →L[ℂ] Y) (T₁ : X →L[ℂ] Y) (T₂ : X →L[ℂ] Z)
    (hcomp₁ : J.comp T₁ = T₂) (hcomp₂ : T₁ = Jinv.comp T₂) :
    T₁ ∈ I.component X Y ↔ T₂ ∈ I.component X Z := by
  constructor
  · intro h
    have hmem := I.comp_left_mem J h
    rwa [hcomp₁] at hmem
  · intro h
    have hmem := I.comp_left_mem Jinv h
    rwa [← hcomp₂] at hmem

private lemma opNorm_eq_of_isometry_factor (I : ContinuousLinearMap.NormedOperatorIdeal.{u})
    {X Y Z : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (J : Y →L[ℂ] Z) (Jinv : Z →L[ℂ] Y)
    (hJ : ‖J‖ ≤ 1) (hJinv : ‖Jinv‖ ≤ 1)
    {T₁ : X →L[ℂ] Y} {T₂ : X →L[ℂ] Z}
    (hcomp₁ : J.comp T₁ = T₂) (hcomp₂ : T₁ = Jinv.comp T₂)
    (h₁ : T₁ ∈ I.component X Y) (h₂ : T₂ ∈ I.component X Z) :
    I.opNorm ⟨T₁, h₁⟩ = I.opNorm ⟨T₂, h₂⟩ := by
  refine le_antisymm ?_ ?_
  · have hmem := I.comp_left_mem Jinv h₂
    have heq : (⟨T₁, h₁⟩ : I.component X Y) = ⟨Jinv.comp T₂, hmem⟩ := Subtype.ext hcomp₂
    rw [heq]
    calc I.opNorm ⟨Jinv.comp T₂, hmem⟩
        ≤ ‖Jinv‖ * I.opNorm ⟨T₂, h₂⟩ := I.opNorm_comp_left_le Jinv ⟨T₂, h₂⟩
      _ ≤ 1 * I.opNorm ⟨T₂, h₂⟩ := mul_le_mul_of_nonneg_right hJinv (I.opNorm_nonneg _)
      _ = I.opNorm ⟨T₂, h₂⟩ := one_mul _
  · have hmem := I.comp_left_mem J h₁
    have heq : (⟨T₂, h₂⟩ : I.component X Z) = ⟨J.comp T₁, hmem⟩ := Subtype.ext hcomp₁.symm
    rw [heq]
    calc I.opNorm ⟨J.comp T₁, hmem⟩
        ≤ ‖J‖ * I.opNorm ⟨T₁, h₁⟩ := I.opNorm_comp_left_le J ⟨T₁, h₁⟩
      _ ≤ 1 * I.opNorm ⟨T₁, h₁⟩ := mul_le_mul_of_nonneg_right hJ (I.opNorm_nonneg _)
      _ = I.opNorm ⟨T₁, h₁⟩ := one_mul _

/-- Key equivalence for Theorem 4.3: `f^t ∈ I(F^*, H^∞(U))` iff
`T_f ∈ I^{dual}(G^∞(U), F)`. -/
theorem dualBoundedHolomorphicMem_iff_linearization_mem_dual
    (I : ContinuousLinearMap.OperatorIdeal.{u}) {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} (f : boundedHolomorphicFunctions F U) :
    dualBoundedHolomorphicMem I f ↔
      linearization (U := U) f ∈ I.dual.component (geometricPredual U) F := by
  have htB := topologicalSpace_bhf_eq (F := ℂ) U
  have htF := topologicalSpace_strongDual_eq F
  have htG := topologicalSpace_strongDual_eq (geometricPredual U)
  let J := toMetricCLM htB htG (predualDualEquiv U).toLinearIsometry.toContinuousLinearMap
  let Jinv := toMetricCLM htG htB (predualDualEquiv U).symm.toLinearIsometry.toContinuousLinearMap
  let fT := toMetricCLM htF htB (holomorphicTranspose f)
  let TfStar := toMetricCLM htF htG (precomp ℂ (linearization (U := U) f))
  have hcomp₁ : J.comp fT = TfStar := by
    apply ContinuousLinearMap.ext
    intro yStar
    exact DFunLike.congr_fun (predualDualEquiv_comp_holomorphicTranspose f) yStar
  have hcomp₂ : fT = Jinv.comp TfStar := by
    apply ContinuousLinearMap.ext
    intro yStar
    exact DFunLike.congr_fun (holomorphicTranspose_eq_predualDualEquiv_symm_comp f) yStar
  refine (mem_component_toMetricCLM I _ _ htF htB inferInstance inferInstance
      (I.component (StrongDual ℂ F) (boundedHolomorphicFunctions ℂ U)) rfl
      (holomorphicTranspose f)).symm.trans (Iff.trans
    (component_iff_of_factor I J Jinv fT TfStar hcomp₁ hcomp₂)
    (mem_component_toMetricCLM I _ _ htF htG inferInstance inferInstance
      (I.component (StrongDual ℂ F) (StrongDual ℂ (geometricPredual U))) rfl
      (precomp ℂ (linearization (U := U) f))))

/-- Key norm identity for Theorem 4.3:
`‖f^t‖_I = ‖T_f‖_{I^{dual}}` whenever `f ∈ (I^{H^∞})^{dual}(U, F)`. -/
theorem dualBoundedHolomorphicNorm_eq_dual_opNorm_linearization
    (I : ContinuousLinearMap.NormedOperatorIdeal.{u}) {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} {f : boundedHolomorphicFunctions F U}
    (hf : dualBoundedHolomorphicMem I.toOperatorIdeal f) :
    dualBoundedHolomorphicNorm I f hf =
      I.dual.opNorm ⟨linearization (U := U) f,
        (dualBoundedHolomorphicMem_iff_linearization_mem_dual I.toOperatorIdeal f).1 hf⟩ := by
  have htB := topologicalSpace_bhf_eq (F := ℂ) U
  have htF := topologicalSpace_strongDual_eq F
  have htG := topologicalSpace_strongDual_eq (geometricPredual U)
  let J := toMetricCLM htB htG (predualDualEquiv U).toLinearIsometry.toContinuousLinearMap
  let Jinv := toMetricCLM htG htB (predualDualEquiv U).symm.toLinearIsometry.toContinuousLinearMap
  let fT := toMetricCLM htF htB (holomorphicTranspose f)
  let TfStar := toMetricCLM htF htG (precomp ℂ (linearization (U := U) f))
  have hJ_norm : ‖J‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ by
      change ‖predualDualEquiv U g‖ ≤ 1 * ‖g‖
      rw [(predualDualEquiv U).norm_map, one_mul]
  have hJinv_norm : ‖Jinv‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ by
      change ‖(predualDualEquiv U).symm φ‖ ≤ 1 * ‖φ‖
      rw [(predualDualEquiv U).symm.norm_map, one_mul]
  have hcomp₁ : J.comp fT = TfStar := by
    apply ContinuousLinearMap.ext
    intro yStar
    exact DFunLike.congr_fun (predualDualEquiv_comp_holomorphicTranspose f) yStar
  have hcomp₂ : fT = Jinv.comp TfStar := by
    apply ContinuousLinearMap.ext
    intro yStar
    exact DFunLike.congr_fun (holomorphicTranspose_eq_predualDualEquiv_symm_comp f) yStar
  have hf' : fT ∈ I.component (StrongDual ℂ F) (boundedHolomorphicFunctions ℂ U) :=
    (mem_component_toMetricCLM I.toOperatorIdeal _ _ htF htB inferInstance inferInstance
      (I.component (StrongDual ℂ F) (boundedHolomorphicFunctions ℂ U)) rfl
      (holomorphicTranspose f)).2 hf
  have hTf0 := (dualBoundedHolomorphicMem_iff_linearization_mem_dual I.toOperatorIdeal f).1 hf
  have hTf' : TfStar ∈ I.component (StrongDual ℂ F) (StrongDual ℂ (geometricPredual U)) :=
    (mem_component_toMetricCLM I.toOperatorIdeal _ _ htF htG inferInstance inferInstance
      (I.component (StrongDual ℂ F) (StrongDual ℂ (geometricPredual U))) rfl
      (precomp ℂ (linearization (U := U) f))).2 hTf0
  exact opNorm_eq_of_isometry_factor I J Jinv hJ_norm hJinv_norm hcomp₁ hcomp₂ hf' hTf'

/-- The **bounded-holomorphic dual ideal** `(I^{H^∞})^{dual}` (`Definition 4.2`). -/
noncomputable def dualBoundedHolomorphicIdeal (I : ContinuousLinearMap.OperatorIdeal.{u}) :
    BoundedHolomorphicIdeal.{u} where
  component E F _ _ _ _ _ _ U :=
    { carrier := {f : boundedHolomorphicFunctions F U | dualBoundedHolomorphicMem I f}
      zero_mem' := by
        change dualBoundedHolomorphicMem I 0
        rw [dualBoundedHolomorphicMem_iff_linearization_mem_dual, linearization_zero]
        exact I.dual.zero_mem
      add_mem' {f₁ f₂} hf₁ hf₂ := by
        change dualBoundedHolomorphicMem I (f₁ + f₂)
        rw [dualBoundedHolomorphicMem_iff_linearization_mem_dual, linearization_add]
        exact I.dual.add_mem
          ((dualBoundedHolomorphicMem_iff_linearization_mem_dual I f₁).1 hf₁)
          ((dualBoundedHolomorphicMem_iff_linearization_mem_dual I f₂).1 hf₂)
      smul_mem' c {f} hf := by
        change dualBoundedHolomorphicMem I (c • f)
        rw [dualBoundedHolomorphicMem_iff_linearization_mem_dual, linearization_smul]
        exact I.dual.smul_mem c
          ((dualBoundedHolomorphicMem_iff_linearization_mem_dual I f).1 hf) }
  smulLeft_mem E F _ _ _ _ _ _ U g y := by
    change dualBoundedHolomorphicMem I (smulLeft g y)
    rw [dualBoundedHolomorphicMem_iff_linearization_mem_dual]
    exact (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I.dual (smulLeft g y)).1
      ((compBoundedHolomorphicIdeal I.dual).smulLeft_mem E F U g y)
  comp_mem {H E F G} _ _ _ _ _ _ _ _ _ _ _ _ {V U} S f {h} hh hUV hf := by
    change dualBoundedHolomorphicMem I (postcomp S (compHolomorphic h hh hUV f))
    rw [dualBoundedHolomorphicMem_iff_linearization_mem_dual, linearization_postcomp,
      linearization_compHolomorphic]
    exact I.dual.comp_mem S (linearization (U := U) f)
      (predualMap h hh hUV : geometricPredual V →L[ℂ] geometricPredual U)
      ((dualBoundedHolomorphicMem_iff_linearization_mem_dual I f).1 hf)

@[simp]
theorem mem_dualBoundedHolomorphicIdeal_iff (I : ContinuousLinearMap.OperatorIdeal.{u})
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Opens E}
    (f : boundedHolomorphicFunctions F U) :
    f ∈ (dualBoundedHolomorphicIdeal.{u} I).component E F U ↔
      dualBoundedHolomorphicMem I f :=
  Iff.rfl

/-- Theorem 4.3 (, ideal equality):
`(I^{H^∞})^{dual} = I^{dual} ∘ H^∞`. -/
theorem dualBoundedHolomorphicIdeal_eq_comp (I : ContinuousLinearMap.OperatorIdeal.{u}) :
    dualBoundedHolomorphicIdeal.{u} I = compBoundedHolomorphicIdeal I.dual := by
  ext E F _ _ _ _ _ _ U f
  rw [mem_dualBoundedHolomorphicIdeal_iff]
  exact (dualBoundedHolomorphicMem_iff_linearization_mem_dual I f).trans
    (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I.dual f).symm

/-- Theorem 4.3 (, norm equality):
`‖f‖_{(I^{H^∞})^{dual}} = ‖f‖_{I^{dual} ∘ H^∞}` for all `f ∈ (I^{H^∞})^{dual}(U, F)`. -/
theorem dualBoundedHolomorphicNorm_eq_compNorm
    (I : ContinuousLinearMap.NormedOperatorIdeal.{u}) {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Opens E} {f : boundedHolomorphicFunctions F U}
    (hf : dualBoundedHolomorphicMem I.toOperatorIdeal f) :
    dualBoundedHolomorphicNorm I f hf = compBoundedHolomorphicNorm I.dual f := by
  have hcomp : compBoundedHolomorphicMem I.dual.toOperatorIdeal f :=
    (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I.dual.toOperatorIdeal f).2
      ((dualBoundedHolomorphicMem_iff_linearization_mem_dual I.toOperatorIdeal f).1 hf)
  rw [dualBoundedHolomorphicNorm_eq_dual_opNorm_linearization I hf,
    compBoundedHolomorphicNorm_eq_opNorm_linearization I.dual hcomp]

/-- The **normed bounded-holomorphic dual ideal**
`((I^{H^∞})^{dual}, ‖·‖_{(I^{H^∞})^{dual}})` (`Definition 4.2`). -/
noncomputable def dualNormedBoundedHolomorphicIdeal
    (I : ContinuousLinearMap.NormedOperatorIdeal.{u}) :
    NormedBoundedHolomorphicIdeal.{u} where
  toBoundedHolomorphicIdeal := dualBoundedHolomorphicIdeal.{u} I.toOperatorIdeal
  idealNorm f := dualBoundedHolomorphicNorm I f.1
    ((mem_dualBoundedHolomorphicIdeal_iff I.toOperatorIdeal f.1).1 f.2)
  idealNorm_add_le f₁ f₂ := by
    have h₁ : compBoundedHolomorphicMem I.dual.toOperatorIdeal f₁.1 :=
      (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I.dual.toOperatorIdeal f₁.1).2
        ((dualBoundedHolomorphicMem_iff_linearization_mem_dual I.toOperatorIdeal f₁.1).1
          ((mem_dualBoundedHolomorphicIdeal_iff I.toOperatorIdeal f₁.1).1 f₁.2))
    have h₂ : compBoundedHolomorphicMem I.dual.toOperatorIdeal f₂.1 :=
      (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I.dual.toOperatorIdeal f₂.1).2
        ((dualBoundedHolomorphicMem_iff_linearization_mem_dual I.toOperatorIdeal f₂.1).1
          ((mem_dualBoundedHolomorphicIdeal_iff I.toOperatorIdeal f₂.1).1 f₂.2))
    have h₁₂ : compBoundedHolomorphicMem I.dual.toOperatorIdeal (f₁ + f₂).1 :=
      (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I.dual.toOperatorIdeal (f₁ + f₂).1).2
        ((dualBoundedHolomorphicMem_iff_linearization_mem_dual I.toOperatorIdeal (f₁ + f₂).1).1
          ((mem_dualBoundedHolomorphicIdeal_iff I.toOperatorIdeal (f₁ + f₂).1).1 (f₁ + f₂).2))
    rw [dualBoundedHolomorphicNorm_eq_compNorm I,
      dualBoundedHolomorphicNorm_eq_compNorm I,
      dualBoundedHolomorphicNorm_eq_compNorm I]
    exact compBoundedHolomorphicNorm_add_le I.dual h₁ h₂ h₁₂
  idealNorm_smul c f := by
    have hf : compBoundedHolomorphicMem I.dual.toOperatorIdeal f.1 :=
      (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I.dual.toOperatorIdeal f.1).2
        ((dualBoundedHolomorphicMem_iff_linearization_mem_dual I.toOperatorIdeal f.1).1
          ((mem_dualBoundedHolomorphicIdeal_iff I.toOperatorIdeal f.1).1 f.2))
    have hcf : compBoundedHolomorphicMem I.dual.toOperatorIdeal (c • f).1 :=
      (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I.dual.toOperatorIdeal (c • f).1).2
        ((dualBoundedHolomorphicMem_iff_linearization_mem_dual I.toOperatorIdeal (c • f).1).1
          ((mem_dualBoundedHolomorphicIdeal_iff I.toOperatorIdeal (c • f).1).1 (c • f).2))
    rw [dualBoundedHolomorphicNorm_eq_compNorm I,
      dualBoundedHolomorphicNorm_eq_compNorm I]
    exact compBoundedHolomorphicNorm_smul I.dual c hf hcf
  norm_le_idealNorm f := by
    rw [← norm_holomorphicTranspose f.1]
    exact I.norm_le_opNorm
      ⟨holomorphicTranspose f.1, (mem_dualBoundedHolomorphicIdeal_iff I.toOperatorIdeal f.1).1 f.2⟩
  idealNorm_smulLeft E F _ _ _ _ _ _ U g y := by
    have hmem := (mem_dualBoundedHolomorphicIdeal_iff I.toOperatorIdeal (smulLeft g y)).1
      ((dualBoundedHolomorphicIdeal.{u} I.toOperatorIdeal).smulLeft_mem E F U g y)
    rw [dualBoundedHolomorphicNorm_eq_compNorm I hmem]
    exact compBoundedHolomorphicNorm_smulLeft I.dual E F U g y
  idealNorm_comp_le S f h hh hUV := by
    have hf : compBoundedHolomorphicMem I.dual.toOperatorIdeal f.1 :=
      (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I.dual.toOperatorIdeal f.1).2
        ((dualBoundedHolomorphicMem_iff_linearization_mem_dual I.toOperatorIdeal f.1).1
          ((mem_dualBoundedHolomorphicIdeal_iff I.toOperatorIdeal f.1).1 f.2))
    have hmem := (mem_dualBoundedHolomorphicIdeal_iff I.toOperatorIdeal
      (postcomp S (compHolomorphic h hh hUV f.1))).1
      ((dualBoundedHolomorphicIdeal.{u} I.toOperatorIdeal).comp_mem S f.1 hh hUV f.2)
    have hcomp : compBoundedHolomorphicMem I.dual.toOperatorIdeal
        (postcomp S (compHolomorphic h hh hUV f.1)) :=
      (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I.dual.toOperatorIdeal _).2
        ((dualBoundedHolomorphicMem_iff_linearization_mem_dual I.toOperatorIdeal _).1 hmem)
    rw [dualBoundedHolomorphicNorm_eq_compNorm I
        ((mem_dualBoundedHolomorphicIdeal_iff I.toOperatorIdeal f.1).1 f.2),
      dualBoundedHolomorphicNorm_eq_compNorm I hmem]
    exact compBoundedHolomorphicNorm_comp_le I.dual S hf hh hUV hcomp

/-- Theorem 4.3 (, normed ideal equality):
`((I^{H^∞})^{dual}, ‖·‖_{(I^{H^∞})^{dual}}) = (I^{dual} ∘ H^∞, ‖·‖_{I^{dual} ∘ H^∞})`. -/
theorem dualNormedBoundedHolomorphicIdeal_eq_comp
    (I : ContinuousLinearMap.NormedOperatorIdeal.{u}) :
    dualNormedBoundedHolomorphicIdeal.{u} I = compNormedBoundedHolomorphicIdeal I.dual := by
  refine NormedBoundedHolomorphicIdeal.ext (fun E F _ _ _ _ _ _ U f ↦ ?_)
    (fun E F _ _ _ _ _ _ U f h₁ _ ↦ ?_)
  · dsimp only [dualNormedBoundedHolomorphicIdeal]
    rw [mem_dualBoundedHolomorphicIdeal_iff]
    change dualBoundedHolomorphicMem I.toOperatorIdeal f ↔
      compBoundedHolomorphicMem I.dual.toOperatorIdeal f
    exact (dualBoundedHolomorphicMem_iff_linearization_mem_dual I.toOperatorIdeal f).trans
      (mem_compBoundedHolomorphicIdeal_iff_linearization_mem I.dual.toOperatorIdeal f).symm
  · exact dualBoundedHolomorphicNorm_eq_compNorm I
      ((mem_dualBoundedHolomorphicIdeal_iff I.toOperatorIdeal f).1 h₁)

/-- The **Banach bounded-holomorphic dual ideal**
`((I^{H^∞})^{dual}, ‖·‖_{(I^{H^∞})^{dual}})` for a Banach operator ideal `I`. -/
noncomputable def dualBanachBoundedHolomorphicIdeal
    (I : ContinuousLinearMap.BanachOperatorIdeal.{u}) :
    BanachBoundedHolomorphicIdeal.{u} where
  toNormedBoundedHolomorphicIdeal := dualNormedBoundedHolomorphicIdeal.{u} I.toNormedOperatorIdeal
  completeSpace E F _ _ _ _ _ _ U := by
    have heq : dualNormedBoundedHolomorphicIdeal.{u} I.toNormedOperatorIdeal =
        compNormedBoundedHolomorphicIdeal I.dual.toNormedOperatorIdeal :=
      dualNormedBoundedHolomorphicIdeal_eq_comp I.toNormedOperatorIdeal
    rw [heq]
    exact (compBanachBoundedHolomorphicIdeal I.dual).completeSpace E F U

/-- Theorem 4.3 (, Banach ideal equality):
`(I^{H^∞})^{dual} = I^{dual} ∘ H^∞` as Banach bounded-holomorphic ideals. -/
theorem dualBanachBoundedHolomorphicIdeal_eq_comp
    (I : ContinuousLinearMap.BanachOperatorIdeal.{u}) :
    dualBanachBoundedHolomorphicIdeal.{u} I = compBanachBoundedHolomorphicIdeal I.dual :=
  BanachBoundedHolomorphicIdeal.ext
    (dualNormedBoundedHolomorphicIdeal_eq_comp I.toNormedOperatorIdeal)

/-! ### Section 4: Applications to Classical Ideals and `1`-Integral Mappings (Corollaries 4.4–4.5)
-/

/-- Corollary 4.4 (`I = F`): `H^∞_F = (F^{H^∞})^{dual}`, so `f ∈ H^∞_F(U, F)` iff `f^t` has finite
rank. -/
theorem finiteRankBoundedHolomorphicIdeal_eq_dual :
    finiteRankBoundedHolomorphicIdeal.{u} =
      dualBoundedHolomorphicIdeal.{u} ContinuousLinearMap.finiteRankIdeal.{u} := by
  rw [finiteRankBoundedHolomorphicIdeal_eq_comp, dualBoundedHolomorphicIdeal_eq_comp,
    ContinuousLinearMap.finiteRankIdeal_dual]

/-- Corollary 4.4 (`I = \overline{F}`): `H^∞_{\overline{F}} = (\overline{F}^{H^∞})^{dual}`, so
`f ∈ H^∞_{\overline{F}}(U, F)` iff `f^t` is approximable. -/
theorem approximableBoundedHolomorphicIdeal_eq_dual :
    approximableBoundedHolomorphicIdeal.{u} =
      dualBoundedHolomorphicIdeal.{u} ContinuousLinearMap.approximableIdeal.{u} := by
  rw [approximableBoundedHolomorphicIdeal_eq_comp, dualBoundedHolomorphicIdeal_eq_comp,
    ContinuousLinearMap.approximableIdeal_dual]

/-- Corollary 4.4 (`I = K`): `H^∞_K = (K^{H^∞})^{dual}`, so `f ∈ H^∞_K(U, F)` iff `f^t` is
compact. -/
theorem compactBoundedHolomorphicIdeal_eq_dual :
    compactBoundedHolomorphicIdeal.{u} =
      dualBoundedHolomorphicIdeal.{u} ContinuousLinearMap.compactIdeal.{u} := by
  rw [compactBoundedHolomorphicIdeal_eq_comp, dualBoundedHolomorphicIdeal_eq_comp,
    ContinuousLinearMap.compactIdeal_dual]

/-- Corollary 4.4 (`I = W`): `H^∞_W = (W^{H^∞})^{dual}`, so `f ∈ H^∞_W(U, F)` iff `f^t` is
weakly compact. -/
theorem weaklyCompactBoundedHolomorphicIdeal_eq_dual :
    weaklyCompactBoundedHolomorphicIdeal.{u} =
      dualBoundedHolomorphicIdeal.{u} ContinuousLinearMap.weaklyCompactIdeal.{u} := by
  rw [weaklyCompactBoundedHolomorphicIdeal_eq_comp, dualBoundedHolomorphicIdeal_eq_comp,
    ContinuousLinearMap.weaklyCompactIdeal_dual]

/-- Corollary 4.5 (ideal equality): `I_1^{H^∞} = (I_1^{H^∞})^{dual}`, so `f ∈ I_1^{H^∞}(U, F)`
iff `f^t ∈ I_1(F^*, H^∞(U))`. -/
theorem oneIntegralBoundedHolomorphicIdeal_eq_dual :
    pIntegralBoundedHolomorphicIdeal.{u} 1 =
      dualBoundedHolomorphicIdeal.{u} (ContinuousLinearMap.pIntegralIdeal.{u} 1) := by
  rw [pIntegralBoundedHolomorphicIdeal_eq_comp, dualBoundedHolomorphicIdeal_eq_comp,
    ContinuousLinearMap.pIntegralIdeal_one_dual]

/-- Corollary 4.5 (isometric Banach ideal equality):
`(I_1^{H^∞}, ι_1^{H^∞}) = ((I_1^{H^∞})^{dual}, ‖·‖_{(I_1^{H^∞})^{dual}})`. -/
theorem oneIntegralBanachBoundedHolomorphicIdeal_eq_dual :
    pIntegralBanachBoundedHolomorphicIdeal.{u} 1 =
      dualBanachBoundedHolomorphicIdeal.{u} (ContinuousLinearMap.pIntegralBanachIdeal.{u} 1) := by
  rw [pIntegralBanachBoundedHolomorphicIdeal_eq_comp, dualBanachBoundedHolomorphicIdeal_eq_comp,
    ContinuousLinearMap.pIntegralBanachIdeal_one_dual]

/-- Unconditional non-degenerate witness for bounded-holomorphic dual ideals: on the open unit disc
`U = ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩`, the identity map `idDisc` is nonzero with
`‖idDisc‖ = 1`, belongs to `(K^{H^∞})^{dual}(U, ℂ)`, and satisfies
`‖idDisc‖_{(K^{H^∞})^{dual}} = 1`. -/
theorem dualBoundedHolomorphicIdeal_nonvacuity_witness :
    let U : Opens ℂ := ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩
    let idDisc : boundedHolomorphicFunctions ℂ U :=
      BoundedHolomorphicFunctions.of U id differentiableOn_id 1
        (fun _ hz ↦ (mem_ball_zero_iff.1 hz).le)
    ∃ hmem : dualBoundedHolomorphicMem ContinuousLinearMap.compactIdeal.{0} idDisc,
      idDisc ≠ 0 ∧
        ‖idDisc‖ = 1 ∧
        dualBoundedHolomorphicNorm
          ContinuousLinearMap.compactBanachIdeal.{0}.toNormedOperatorIdeal idDisc hmem = 1 := by
  intro U idDisc
  obtain ⟨hne, hnorm, hcomp, -⟩ := compBoundedHolomorphicIdeal_nonvacuity_witness
  have hmem : dualBoundedHolomorphicMem ContinuousLinearMap.compactIdeal.{0} idDisc := by
    change idDisc ∈ (dualBoundedHolomorphicIdeal.{0}
      ContinuousLinearMap.compactIdeal.{0}).component ℂ ℂ U
    rw [← compactBoundedHolomorphicIdeal_eq_dual, compactBoundedHolomorphicIdeal_eq_comp]
    exact hcomp
  refine ⟨hmem, hne, hnorm, ?_⟩
  change ‖holomorphicTranspose idDisc‖ = 1
  rw [norm_holomorphicTranspose, hnorm]

end Papers.arxiv_2209_02956

end
