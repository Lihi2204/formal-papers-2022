module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua L. Faber, "Sheaves over complexes of
   groups and developability", arXiv:2202.05899, https://arxiv.org/abs/2202.05899. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2202_05899.FunctorsAndPaths
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.StdBasis

/-!
# Main Developability Characterization, Counterexamples, Repairs, and Non-Vacuity

This module formalizes Subsection 4.4 (Theorem 4.19 and Theorem A) of Joshua L. Faber,
*Sheaves over complexes of groups and developability* (`arXiv:2202.05899v1`), together with
counterexamples showing the two quantifier/dimension edge cases in the literal wording of
Theorem A, the sharp repaired equivalences, and a public non-vacuity witness:

- `otherdirection_connected_tree` and `otherdirection_connected`: on a connected nonempty scwol,
  a sheaf satisfying the dev properties yields a maximal tree `T`, a base object `v₀`, and a
  local-group-injective morphism `φ : Λ → Θ(GL(F(v₀)))` sending every arrow of `T` to `1`.
- `otherdirection_fixed_arbitrary`, `otherdirection_fixed_finiteDim`, `otherdirection_witness`,
  and `otherdirection` (Theorem 4.19): on an arbitrary scwol (possibly disconnected or empty),
  a sheaf satisfying the dev properties certifies developability of `Λ`.
- `main_exists_space`, `main_exists_finiteDim_space`, `main_fixed_finiteDim`,
  `main_fixed_arbitrary`, and `main_connected`: the repaired Theorem A equivalences.
- `counterexample_fixed_small_dim` and `counterexample_infinite_dim`: counterexamples to the
  literal fixed-`V` wording of Theorem A when `dim V` is too small for the sheaf rank (`V = ℚ`,
  `G = S₃`) or when `V` is infinite-dimensional (`V = ℕ →₀ ℚ`, `G = (ℤ/2ℤ)^(⊕ℕ)`).
- `non_vacuity_theoremA`: explicit connected, nonempty, nontrivial complex of groups over a
  2-vertex 1-edge digraph barycentric scwol with non-abelian local groups `S₃` jointly
  inhabiting all hypotheses of the main theorems.

All proofs use only standard Lean axioms.
-/

open CategoryTheory GeometricGroupTheory

namespace Papers.arxiv_2202_05899

universe uK u v w w' w₁ w₂

public section

/-! ### Reverse direction on connected scwols via maximal trees -/

/-- On a connected nonempty scwol `X`, a sheaf `F` whose morphisms are invertible and which is
injective on local groups admits a base object `v₀`, a maximal tree `T`, and a morphism
`φ : Λ → Θ(GL(F(v₀)))` injective on local groups that sends every arrow of `T` to `1`. -/
theorem otherdirection_connected_tree {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    (hconn : ScwolConnected X) [Nonempty X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hinv : AllMorphismsInvertible F) (hinj : IsInjectiveOnLocalGroups F) :
    ∃ (v₀ : X) (T : ScwolTree X) (_ : T.IsMaximal)
      (φ : Λ.Hom (ComplexOfGroups.ofGroup.{0}
        (LinearMap.GeneralLinearGroup K (F.obj (ComplexOfGroups.BHCategory.mk v₀))))),
      φ.IsInjectiveOnLocalGroups ∧
        ∀ {σ τ : X} {a : σ ⟶ τ}, a ∈ T.arrows σ τ → φ.elem a = 1 := by
  obtain ⟨T, hT⟩ := ScwolTree.exists_maximalTree hconn
  let v₀ : X := Classical.arbitrary X
  let φ := sheafDevelopabilityHom F hinv (treeSheafPath F hinv T hT v₀)
  refine ⟨v₀, T, hT, φ, sheafDevelopabilityHom_isInjectiveOnLocalGroups F hinv _ hinj, ?_⟩
  intro σ τ a ha
  exact sheafDevelopabilityHom_elem_mem_tree_eq_one F hinv T hT v₀ ha

/-- On a connected nonempty scwol `X`, if a sheaf `F` satisfies the dev properties, then
`GL(F(v₀))` witnesses the developability of `Λ` for some base object `v₀ : X` (and hence `Λ` is
developable). -/
theorem otherdirection_connected {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    (hconn : ScwolConnected X) [Nonempty X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hF : SatisfiesDevProperties F) :
    ∃ v₀ : X,
      WitnessesDevelopability Λ
        (LinearMap.GeneralLinearGroup K (F.obj (ComplexOfGroups.BHCategory.mk v₀))) ∧
        Λ.IsDevelopable := by
  rw [satisfiesDevProperties_iff] at hF
  obtain ⟨v₀, _, _, φ, hφ, _⟩ := otherdirection_connected_tree hconn F hF.2.1 hF.2.2
  have hw := witnessesDevelopability_of_hom φ hφ
  exact ⟨v₀, hw, hw.isDevelopable⟩

/-! ### Reverse direction on arbitrary scwols -/

/-- For any `K`-vector space `V` (possibly infinite-dimensional), if a sheaf `F` over `Λ` satisfies
`SatisfiesDevPropertiesOfSpace F V`, then `GL(V)` witnesses the developability of `Λ`. -/
theorem otherdirection_fixed_arbitrary {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (V : Type w') [AddCommGroup V] [Module K V]
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hF : SatisfiesDevPropertiesOfSpace F V) :
    WitnessesDevelopability Λ (LinearMap.GeneralLinearGroup K V) := by
  rw [satisfiesDevPropertiesOfSpace_iff] at hF
  let M : ∀ σ : X, V ≃ₗ[K] F.obj (ComplexOfGroups.BHCategory.mk σ) :=
    fun σ => (Classical.choice (hF.1 σ)).symm.toLinearEquiv
  let φ := sheafDevelopabilityHom F hF.2.1 M
  exact witnessesDevelopability_of_hom φ
    (sheafDevelopabilityHom_isInjectiveOnLocalGroups F hF.2.1 M hF.2.2)

/-- For a finite-dimensional `K`-vector space `V`, if a sheaf `F` over `Λ` satisfies the dev
properties with rank `Module.finrank K V`, then `GL(V)` witnesses the developability of `Λ`. -/
theorem otherdirection_fixed_finiteDim {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (V : Type w₁) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hF : SatisfiesDevPropertiesWithRank F (Module.finrank K V)) :
    WitnessesDevelopability Λ (LinearMap.GeneralLinearGroup K V) := by
  rw [satisfiesDevPropertiesWithRank_iff] at hF
  have hrank := (hasRank_iff_finiteDimensional_finrank F (Module.finrank K V)).mp hF.1
  let eV : V ≃ₗ[K] (Fin (Module.finrank K V) → K) := (Module.finBasis K V).equivFun
  let M : ∀ σ : X, V ≃ₗ[K] F.obj (ComplexOfGroups.BHCategory.mk σ) := fun σ =>
    let _ : FiniteDimensional K (F.obj (ComplexOfGroups.BHCategory.mk σ)) :=
      (hrank (ComplexOfGroups.BHCategory.mk σ)).1
    let hdim : Module.finrank K (F.obj (ComplexOfGroups.BHCategory.mk σ)) =
        Module.finrank K V :=
      (hrank (ComplexOfGroups.BHCategory.mk σ)).2
    eV.trans (Module.finBasisOfFinrankEq K _ hdim).equivFun.symm
  let φ := sheafDevelopabilityHom F hF.2.1 M
  exact witnessesDevelopability_of_hom φ
    (sheafDevelopabilityHom_isInjectiveOnLocalGroups F hF.2.1 M hF.2.2)

/-- If a sheaf `F` over `Λ` satisfies the dev properties (over an arbitrary, possibly disconnected
or empty scwol `X`), then `GL(K^n)` witnesses the developability of `Λ` for some `n : ℕ`. -/
theorem otherdirection_witness {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hF : SatisfiesDevProperties F) :
    ∃ n : ℕ, WitnessesDevelopability Λ (LinearMap.GeneralLinearGroup K (Fin n → K)) := by
  rw [satisfiesDevProperties_iff] at hF
  obtain ⟨n, hn⟩ := (hasConstantRank_iff F).mp hF.1
  refine ⟨n, ?_⟩
  have hdim : Module.finrank K (Fin n → K) = n := Module.finrank_fin_fun K
  have hwr : SatisfiesDevPropertiesWithRank F (Module.finrank K (Fin n → K)) := by
    rw [hdim, satisfiesDevPropertiesWithRank_iff]
    exact ⟨hn, hF.2.1, hF.2.2⟩
  exact otherdirection_fixed_finiteDim (Fin n → K) F hwr

/-- If a sheaf `F` over a complex of groups `Λ` satisfies the dev properties, then `Λ` is
developable. -/
theorem otherdirection {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    {Λ : ComplexOfGroups.{u, v, w} X}
    (F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ)
    (hF : SatisfiesDevProperties F) :
    Λ.IsDevelopable := by
  obtain ⟨_, hw⟩ := otherdirection_witness F hF
  exact hw.isDevelopable

/-! ### Repaired developability characterizations -/

/-- Existential finite-dimensional characterization: `Λ` admits a developability witness `GL(K^n)`
for some `n : ℕ` if and only if there exists a sheaf over `Λ` satisfying the dev properties. -/
theorem main_exists_space {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    (Λ : ComplexOfGroups.{u, v, w} X) :
    (∃ n : ℕ, WitnessesDevelopability Λ (LinearMap.GeneralLinearGroup K (Fin n → K))) ↔
      ∃ F : SheafOnComplexOfGroups.{uK, u, v, w, uK} K Λ, SatisfiesDevProperties F := by
  constructor
  · rintro ⟨n, hw⟩
    obtain ⟨F, hF⟩ := exists_sheaf_devProperties_of_witnesses (Fin n → K) hw
    exact ⟨F, hF.satisfiesDevProperties⟩
  · rintro ⟨F, hF⟩
    exact otherdirection_witness F hF

/-- Universe-polymorphic existential finite-dimensional characterization: there exists a
finite-dimensional `K`-vector space `V` in `Type w'` whose general linear group witnesses the
developability of `Λ` if and only if there exists a sheaf over `Λ` (with stalks in `Type w'`)
satisfying the dev properties. -/
theorem main_exists_finiteDim_space {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    (Λ : ComplexOfGroups.{u, v, w} X) :
    (∃ (V : Type w') (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V),
        WitnessesDevelopability Λ (LinearMap.GeneralLinearGroup K V)) ↔
      ∃ F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ, SatisfiesDevProperties F := by
  constructor
  · rintro ⟨V, _, _, _, hw⟩
    obtain ⟨F, hF⟩ := exists_sheaf_devProperties_of_witnesses V hw
    exact ⟨F, hF.satisfiesDevProperties⟩
  · rintro ⟨F, hF⟩
    by_cases hne : Nonempty X
    · obtain ⟨v₀⟩ := hne
      rw [satisfiesDevProperties_iff] at hF
      obtain ⟨n, hn⟩ := (hasConstantRank_iff F).mp hF.1
      have hrank := (hasRank_iff_finiteDimensional_finrank F n).mp hn
      have hfin : FiniteDimensional K (F.obj (ComplexOfGroups.BHCategory.mk v₀)) :=
        (hrank (ComplexOfGroups.BHCategory.mk v₀)).1
      have hdim : Module.finrank K (F.obj (ComplexOfGroups.BHCategory.mk v₀)) = n :=
        (hrank (ComplexOfGroups.BHCategory.mk v₀)).2
      refine ⟨F.obj (ComplexOfGroups.BHCategory.mk v₀), inferInstance, inferInstance, hfin, ?_⟩
      have hwr : SatisfiesDevPropertiesWithRank F
          (Module.finrank K (F.obj (ComplexOfGroups.BHCategory.mk v₀))) := by
        rw [hdim, satisfiesDevPropertiesWithRank_iff]
        exact ⟨hn, hF.2.1, hF.2.2⟩
      exact otherdirection_fixed_finiteDim (F.obj (ComplexOfGroups.BHCategory.mk v₀)) F hwr
    · refine ⟨PUnit.{w' + 1}, inferInstance, inferInstance, inferInstance, ?_⟩
      let φ : Λ.Hom (ComplexOfGroups.ofGroup.{0}
          (LinearMap.GeneralLinearGroup K PUnit.{w' + 1})) :=
        ComplexOfGroups.ofGroupHomMk
          (fun σ => False.elim (hne ⟨σ⟩))
          (fun {σ} _ => False.elim (hne ⟨σ⟩))
          (fun {σ} _ _ => False.elim (hne ⟨σ⟩))
          (fun {σ} _ _ => False.elim (hne ⟨σ⟩))
      refine witnessesDevelopability_of_hom φ ?_
      rw [ComplexOfGroups.Hom.isInjectiveOnLocalGroups_iff]
      intro σ
      exact False.elim (hne ⟨σ⟩)

/-- Fixed finite-dimensional characterization: for a fixed finite-dimensional `K`-vector space
`V`, `GL(V)` witnesses the developability of `Λ` if and only if `Λ` admits a sheaf satisfying
the dev properties with rank `Module.finrank K V`. -/
theorem main_fixed_finiteDim {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    (Λ : ComplexOfGroups.{u, v, w} X)
    (V : Type w') [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    WitnessesDevelopability Λ (LinearMap.GeneralLinearGroup K V) ↔
      ∃ F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ,
        SatisfiesDevPropertiesWithRank F (Module.finrank K V) := by
  constructor
  · exact exists_sheaf_devProperties_of_witnesses V
  · rintro ⟨F, hF⟩
    exact otherdirection_fixed_finiteDim V F hF

/-- Fixed arbitrary-space characterization: for any `K`-vector space `V` (possibly
infinite-dimensional), `GL(V)` witnesses the developability of `Λ` if and only if `Λ` admits a
sheaf satisfying `SatisfiesDevPropertiesOfSpace _ V`. -/
theorem main_fixed_arbitrary {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    (Λ : ComplexOfGroups.{u, v, w} X)
    (V : Type w') [AddCommGroup V] [Module K V] :
    WitnessesDevelopability Λ (LinearMap.GeneralLinearGroup K V) ↔
      ∃ F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ,
        SatisfiesDevPropertiesOfSpace F V := by
  constructor
  · intro hw
    rw [witnessesDevelopability_def] at hw
    obtain ⟨_, φ, hφ⟩ := hw
    exact ⟨pullbackSheaf (catToHat φ) (tautologicalSheaf K V), onedirection_general V φ hφ⟩
  · rintro ⟨F, hF⟩
    exact otherdirection_fixed_arbitrary V F hF

/-- Connected-scwol characterization via maximal trees: on a connected nonempty scwol `X`, there
exists a finite-dimensional `K`-vector space `V` whose general linear group witnesses the
developability of `Λ` if and only if there exists a sheaf over `Λ` satisfying the dev
properties. -/
theorem main_connected {K : Type uK} [Field K]
    {X : Type u} [Category.{v} X] [IsScwol X]
    (hconn : ScwolConnected X) [Nonempty X]
    (Λ : ComplexOfGroups.{u, v, w} X) :
    (∃ (V : Type w') (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V),
        WitnessesDevelopability Λ (LinearMap.GeneralLinearGroup K V)) ↔
      ∃ F : SheafOnComplexOfGroups.{uK, u, v, w, w'} K Λ, SatisfiesDevProperties F := by
  constructor
  · rintro ⟨V, _, _, _, hw⟩
    rw [witnessesDevelopability_def] at hw
    obtain ⟨_, φ, hφ⟩ := hw
    exact ⟨pullbackSheaf (catToHat φ) (tautologicalSheaf K V), onedirection V φ hφ⟩
  · rintro ⟨F, hF⟩
    obtain ⟨v₀, hw, _⟩ := otherdirection_connected hconn F hF
    rw [satisfiesDevProperties_iff] at hF
    obtain ⟨n, hn⟩ := (hasConstantRank_iff F).mp hF.1
    have hfin : FiniteDimensional K (F.obj (ComplexOfGroups.BHCategory.mk v₀)) :=
      ((hasRank_iff_finiteDimensional_finrank F n).mp hn (ComplexOfGroups.BHCategory.mk v₀)).1
    exact ⟨F.obj (ComplexOfGroups.BHCategory.mk v₀), inferInstance, inferInstance, hfin, hw⟩

/-! ### Counterexamples to the literal fixed-space statement -/

/-- The standard permutation representation `S₃ →* GL(ℚ³)` acting by coordinate permutation. -/
private def permRepFin3 :
    Equiv.Perm (Fin 3) →* LinearMap.GeneralLinearGroup ℚ (Fin 3 → ℚ) where
  toFun σ :=
    LinearMap.GeneralLinearGroup.ofLinearEquiv
      { toFun := fun f i => f (σ⁻¹ i)
        invFun := fun f i => f (σ i)
        left_inv := fun f => by ext i; simp
        right_inv := fun f => by ext i; simp
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  map_one' := by
    apply Units.ext
    apply LinearMap.ext
    intro f
    funext i
    rfl
  map_mul' σ τ := by
    apply Units.ext
    apply LinearMap.ext
    intro f
    funext i
    change f ((σ * τ)⁻¹ i) = f (τ⁻¹ (σ⁻¹ i))
    rw [mul_inv_rev]
    rfl

private theorem permRepFin3_injective : Function.Injective permRepFin3 := by
  intro σ₁ σ₂ hEq
  apply Equiv.ext
  intro j
  have hval :
      Units.val (permRepFin3 σ₁) (Pi.single j (1 : ℚ)) (σ₁ j) =
        Units.val (permRepFin3 σ₂) (Pi.single j (1 : ℚ)) (σ₁ j) := by
    rw [hEq]
  change (Pi.single j (1 : ℚ) : Fin 3 → ℚ) (σ₁⁻¹ (σ₁ j)) =
      (Pi.single j (1 : ℚ) : Fin 3 → ℚ) (σ₂⁻¹ (σ₁ j)) at hval
  have hinv1 : σ₁⁻¹ (σ₁ j) = j := by simp
  rw [hinv1, Pi.single_eq_same] at hval
  by_contra hne
  have hne' : σ₂⁻¹ (σ₁ j) ≠ j := by
    intro h
    apply hne
    have := congrArg σ₂ h
    simpa using this
  rw [Pi.single_eq_of_ne hne'] at hval
  exact one_ne_zero hval

private theorem gl_rat_rat_comm (A B : LinearMap.GeneralLinearGroup ℚ ℚ) : A * B = B * A := by
  apply Units.ext
  apply LinearMap.ext
  intro x
  have hA : ∀ y : ℚ, A.val y = y * A.val 1 := fun y => by
    have := A.val.map_smul y (1 : ℚ)
    simpa [smul_eq_mul] using this
  have hB : ∀ y : ℚ, B.val y = y * B.val 1 := fun y => by
    have := B.val.map_smul y (1 : ℚ)
    simpa [smul_eq_mul] using this
  change A.val (B.val x) = B.val (A.val x)
  rw [hB x, hA (x * B.val 1), hA x, hB (x * A.val 1)]
  ring

/-- Counterexample showing that for fixed finite-dimensional `V` (here `V = ℚ`), existence of a
constant-rank sheaf over `Λ` satisfying the dev properties does not imply that `GL(V)` witnesses
the developability of `Λ` unless the sheaf rank matches `dim V`: over `Θ(S₃)`, the standard
3-dimensional permutation sheaf satisfies the dev properties, while `GL(ℚ)` is abelian and
cannot receive an injective homomorphism from `S₃`. -/
theorem counterexample_fixed_small_dim :
    (∃ F : SheafOnComplexOfGroups.{0, 0, 0, 0, 0} ℚ
        (ComplexOfGroups.ofGroup.{0} (Equiv.Perm (Fin 3))),
      SatisfiesDevProperties F) ∧
      ¬ WitnessesDevelopability
        (ComplexOfGroups.ofGroup.{0} (Equiv.Perm (Fin 3)))
        (LinearMap.GeneralLinearGroup ℚ ℚ) := by
  constructor
  · let φ : (ComplexOfGroups.ofGroup.{0} (Equiv.Perm (Fin 3))).Hom
        (ComplexOfGroups.ofGroup.{0} (LinearMap.GeneralLinearGroup ℚ (Fin 3 → ℚ))) :=
      ComplexOfGroups.ofGroupMap.{0, 0, 0, 0} permRepFin3
    have hφ : φ.IsInjectiveOnLocalGroups := by
      rw [ComplexOfGroups.Hom.isInjectiveOnLocalGroups_iff]
      intro σ g₁ g₂ h
      have h1 := ComplexOfGroups.ofGroupMap_localHom.{0, 0, 0, 0} permRepFin3 σ g₁
      have h2 := ComplexOfGroups.ofGroupMap_localHom.{0, 0, 0, 0} permRepFin3 σ g₂
      exact permRepFin3_injective (h1.symm.trans (h.trans h2))
    exact ⟨pullbackSheaf (catToHat φ) (tautologicalSheaf ℚ (Fin 3 → ℚ)),
      onedirection (Fin 3 → ℚ) φ hφ⟩
  · intro hw
    rw [witnessesDevelopability_def] at hw
    obtain ⟨_, φ, hφ⟩ := hw
    let f : Equiv.Perm (Fin 3) →* LinearMap.GeneralLinearGroup ℚ ℚ :=
      ComplexOfGroups.ofGroupLocalHom φ TrivialScwol.pt
    have hinj : Function.Injective f :=
      (ComplexOfGroups.Hom.isInjectiveOnLocalGroups_iff φ).mp hφ TrivialScwol.pt
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have hcomm : σ * τ = τ * σ := by
      apply hinj
      rw [map_mul, map_mul]
      exact gl_rat_rat_comm _ _
    have hne : σ * τ ≠ τ * σ := by decide
    exact hne hcomm

/-- Coordinate sign-flip linear map on `ℕ →₀ ℚ` associated to `a : ℕ →₀ ZMod 2`. -/
private noncomputable def signLinearMap (a : ℕ →₀ ZMod 2) : (ℕ →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ) :=
  Finsupp.lsum ℚ fun n =>
    (if a n = 0 then (1 : ℚ) else -1) • Finsupp.lsingle n

private theorem signLinearMap_single (a : ℕ →₀ ZMod 2) (n : ℕ) (q : ℚ) :
    signLinearMap a (Finsupp.single n q) =
      Finsupp.single n ((if a n = 0 then (1 : ℚ) else -1) * q) := by
  dsimp only [signLinearMap]
  rw [Finsupp.lsum_single]
  change ((if a n = 0 then (1 : ℚ) else -1) • Finsupp.single n q) = _
  rw [Finsupp.smul_single, smul_eq_mul]

private theorem signLinearMap_zero : signLinearMap 0 = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro n
  apply LinearMap.ext
  intro q
  simp [signLinearMap_single]

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private theorem sign_zmod2_mul (x y : ZMod 2) :
    (if x + y = 0 then (1 : ℚ) else -1) =
      (if x = 0 then (1 : ℚ) else -1) * (if y = 0 then (1 : ℚ) else -1) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl
  · simp
  · simp [h10]
  · simp [h10]
  · simp [h10, h11]

private theorem signLinearMap_add (a b : ℕ →₀ ZMod 2) :
    signLinearMap (a + b) = (signLinearMap a).comp (signLinearMap b) := by
  apply Finsupp.lhom_ext'
  intro n
  apply LinearMap.ext
  intro q
  change signLinearMap (a + b) (Finsupp.single n q) =
    signLinearMap a (signLinearMap b (Finsupp.single n q))
  rw [signLinearMap_single, signLinearMap_single, signLinearMap_single,
    Finsupp.add_apply, sign_zmod2_mul, mul_assoc]

private theorem zmod2_add_self (a : ℕ →₀ ZMod 2) : a + a = 0 := by
  ext n
  change a n + a n = 0
  generalize a n = x
  fin_cases x <;> decide

/-- Faithful representation of `Multiplicative (ℕ →₀ ZMod 2)` in `GL(ℕ →₀ ℚ)` via coordinate
sign flips. -/
private noncomputable def signRep :
    Multiplicative (ℕ →₀ ZMod 2) →* LinearMap.GeneralLinearGroup ℚ (ℕ →₀ ℚ) where
  toFun h :=
    { val := signLinearMap (Multiplicative.toAdd h)
      inv := signLinearMap (Multiplicative.toAdd h)
      val_inv := by
        change (signLinearMap _).comp (signLinearMap _) = LinearMap.id
        rw [← signLinearMap_add, zmod2_add_self, signLinearMap_zero]
      inv_val := by
        change (signLinearMap _).comp (signLinearMap _) = LinearMap.id
        rw [← signLinearMap_add, zmod2_add_self, signLinearMap_zero] }
  map_one' := by
    apply Units.ext
    exact signLinearMap_zero
  map_mul' h₁ h₂ := by
    apply Units.ext
    exact signLinearMap_add (Multiplicative.toAdd h₁) (Multiplicative.toAdd h₂)

private theorem signRep_injective : Function.Injective signRep := by
  intro h₁ h₂ hEq
  apply Multiplicative.toAdd.injective
  ext n
  have hval :
      (signRep h₁).val (Finsupp.single n (1 : ℚ)) n =
        (signRep h₂).val (Finsupp.single n (1 : ℚ)) n := by
    rw [hEq]
  change (signLinearMap (Multiplicative.toAdd h₁) (Finsupp.single n 1)) n =
    (signLinearMap (Multiplicative.toAdd h₂) (Finsupp.single n 1)) n at hval
  rw [signLinearMap_single, signLinearMap_single, Finsupp.single_eq_same,
    Finsupp.single_eq_same, mul_one, mul_one] at hval
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_eq_zero_or_one (Multiplicative.toAdd h₁ n) with hx | hx <;>
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd h₂ n) with hy | hy
  · rw [hx, hy]
  · rw [hx, hy] at hval
    simp [h10] at hval
    norm_num at hval
  · rw [hx, hy] at hval
    simp [h10] at hval
    norm_num at hval
  · rw [hx, hy]

/-- Any elementary abelian 2-group embedding into `GL(W)` for a finite-dimensional `ℚ`-vector
space `W` is finite (by induction on `Module.finrank ℚ W` via `±1`-eigenspace splitting). -/
private theorem finite_of_injective_elemAbelian2_gl_rat
    {H : Type w₁} [CommGroup H] (h2 : ∀ x : H, x * x = 1)
    {W : Type w₂} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (ρ : H →* LinearMap.GeneralLinearGroup ℚ W) (hρ : Function.Injective ρ) :
    Finite H := by
  classical
  suffices ∀ (d : ℕ) {H : Type w₁} [CommGroup H] (_ : ∀ x : H, x * x = 1)
      {W : Type w₂} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
      (_ : Module.finrank ℚ W = d)
      (ρ : H →* LinearMap.GeneralLinearGroup ℚ W), Function.Injective ρ → Finite H by
    exact this (Module.finrank ℚ W) h2 rfl ρ hρ
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro H _ h2 W _ _ _ hd ρ hρ
    by_cases hall : ∀ h : H, (ρ h).val = LinearMap.id ∨ (ρ h).val = -LinearMap.id
    · let f : H → Bool := fun h => decide ((ρ h).val = LinearMap.id)
      refine Finite.of_injective f ?_
      intro h₁ h₂ hf
      apply hρ
      apply Units.ext
      rcases hall h₁ with h1 | h1 <;> rcases hall h₂ with h2' | h2'
      · rw [h1, h2']
      · have : f h₁ = true := by simp [f, h1]
        have : f h₂ = true := hf ▸ this
        have hEq : (ρ h₂).val = LinearMap.id := of_decide_eq_true this
        rw [h1, hEq]
      · have : f h₂ = true := by simp [f, h2']
        have : f h₁ = true := hf.symm ▸ this
        have hEq : (ρ h₁).val = LinearMap.id := of_decide_eq_true this
        rw [hEq, h2']
      · rw [h1, h2']
    · push Not at hall
      obtain ⟨h₀, hne1, hne_neg1⟩ := hall
      let T : W →ₗ[ℚ] W := (ρ h₀).val
      have hT2 : ∀ w : W, T (T w) = w := fun w => by
        have hmul : ρ h₀ * ρ h₀ = 1 := by
          rw [← map_mul, h2 h₀, map_one]
        exact congrArg (fun u : LinearMap.GeneralLinearGroup ℚ W => u.val w) hmul
      let W₁ : Submodule ℚ W := LinearMap.ker (T - LinearMap.id)
      let W₂ : Submodule ℚ W := LinearMap.ker (T + LinearMap.id)
      have hW₁_ne : W₁ ≠ ⊤ := by
        intro htop
        apply hne1
        ext w
        have hw : w ∈ W₁ := htop ▸ Submodule.mem_top
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hw
        exact hw
      have hW₂_ne : W₂ ≠ ⊤ := by
        intro htop
        apply hne_neg1
        ext w
        have hw : w ∈ W₂ := htop ▸ Submodule.mem_top
        rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]
          at hw
        exact hw
      have hd₁ : Module.finrank ℚ W₁ < d := hd ▸ Submodule.finrank_lt hW₁_ne
      have hd₂ : Module.finrank ℚ W₂ < d := hd ▸ Submodule.finrank_lt hW₂_ne
      have hcommT : ∀ (h : H) (w : W), (ρ h).val (T w) = T ((ρ h).val w) := fun h w => by
        have hmul : ρ h * ρ h₀ = ρ h₀ * ρ h := by
          rw [← map_mul, ← map_mul, mul_comm]
        exact congrArg (fun u : LinearMap.GeneralLinearGroup ℚ W => u.val w) hmul
      have hinv₁ : ∀ (h : H) {w : W}, w ∈ W₁ → (ρ h).val w ∈ W₁ := fun h {w} hw => by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hw ⊢
        rw [← hcommT h w, hw]
      have hinv₂ : ∀ (h : H) {w : W}, w ∈ W₂ → (ρ h).val w ∈ W₂ := fun h {w} hw => by
        rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]
          at hw ⊢
        rw [← hcommT h w, hw, map_neg]
      let ρ₁ : H →* LinearMap.GeneralLinearGroup ℚ W₁ :=
        { toFun := fun h =>
            { val := (ρ h).val.restrict (fun _ hw => hinv₁ h hw)
              inv := (ρ h⁻¹).val.restrict (fun _ hw => hinv₁ h⁻¹ hw)
              val_inv := by
                ext ⟨w, hw⟩
                change (ρ h).val ((ρ h⁻¹).val w) = w
                have hmul : ρ h * ρ h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
                exact congrArg (fun u : LinearMap.GeneralLinearGroup ℚ W => u.val w) hmul
              inv_val := by
                ext ⟨w, hw⟩
                change (ρ h⁻¹).val ((ρ h).val w) = w
                have hmul : ρ h⁻¹ * ρ h = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
                exact congrArg (fun u : LinearMap.GeneralLinearGroup ℚ W => u.val w) hmul }
          map_one' := by
            apply Units.ext
            ext ⟨w, hw⟩
            change (ρ 1).val w = w
            rw [map_one]
            rfl
          map_mul' := fun x y => by
            apply Units.ext
            ext ⟨w, hw⟩
            change (ρ (x * y)).val w = (ρ x).val ((ρ y).val w)
            rw [map_mul]
            rfl }
      let ρ₂ : H →* LinearMap.GeneralLinearGroup ℚ W₂ :=
        { toFun := fun h =>
            { val := (ρ h).val.restrict (fun _ hw => hinv₂ h hw)
              inv := (ρ h⁻¹).val.restrict (fun _ hw => hinv₂ h⁻¹ hw)
              val_inv := by
                ext ⟨w, hw⟩
                change (ρ h).val ((ρ h⁻¹).val w) = w
                have hmul : ρ h * ρ h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
                exact congrArg (fun u : LinearMap.GeneralLinearGroup ℚ W => u.val w) hmul
              inv_val := by
                ext ⟨w, hw⟩
                change (ρ h⁻¹).val ((ρ h).val w) = w
                have hmul : ρ h⁻¹ * ρ h = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
                exact congrArg (fun u : LinearMap.GeneralLinearGroup ℚ W => u.val w) hmul }
          map_one' := by
            apply Units.ext
            ext ⟨w, hw⟩
            change (ρ 1).val w = w
            rw [map_one]
            rfl
          map_mul' := fun x y => by
            apply Units.ext
            ext ⟨w, hw⟩
            change (ρ (x * y)).val w = (ρ x).val ((ρ y).val w)
            rw [map_mul]
            rfl }
      have h2q₁ : ∀ x : H ⧸ ρ₁.ker, x * x = 1 := fun x =>
        QuotientGroup.induction_on x fun h => by
          change QuotientGroup.mk (h * h) = 1
          rw [h2 h, QuotientGroup.mk_one]
      have h2q₂ : ∀ x : H ⧸ ρ₂.ker, x * x = 1 := fun x =>
        QuotientGroup.induction_on x fun h => by
          change QuotientGroup.mk (h * h) = 1
          rw [h2 h, QuotientGroup.mk_one]
      have hfin₁ : Finite (H ⧸ ρ₁.ker) :=
        ih (Module.finrank ℚ W₁) hd₁ h2q₁ rfl
          (QuotientGroup.kerLift ρ₁) (QuotientGroup.kerLift_injective ρ₁)
      have hfin₂ : Finite (H ⧸ ρ₂.ker) :=
        ih (Module.finrank ℚ W₂) hd₂ h2q₂ rfl
          (QuotientGroup.kerLift ρ₂) (QuotientGroup.kerLift_injective ρ₂)
      let ψ : H → (H ⧸ ρ₁.ker) × (H ⧸ ρ₂.ker) := fun h =>
        (QuotientGroup.mk h, QuotientGroup.mk h)
      have hfinProd : Finite ((H ⧸ ρ₁.ker) × (H ⧸ ρ₂.ker)) :=
        @Finite.instProd _ _ hfin₁ hfin₂
      refine @Finite.of_injective _ _ hfinProd ψ ?_
      intro h₁ h₂ hEq
      have hq1 : (QuotientGroup.mk h₁ : H ⧸ ρ₁.ker) = QuotientGroup.mk h₂ :=
        congrArg Prod.fst hEq
      have hq2 : (QuotientGroup.mk h₁ : H ⧸ ρ₂.ker) = QuotientGroup.mk h₂ :=
        congrArg Prod.snd hEq
      have hk1 : h₁⁻¹ * h₂ ∈ ρ₁.ker := (QuotientGroup.eq).mp hq1
      have hk2 : h₁⁻¹ * h₂ ∈ ρ₂.ker := (QuotientGroup.eq).mp hq2
      let k : H := h₁⁻¹ * h₂
      have hk_one : ρ k = 1 := by
        apply Units.ext
        ext w
        let w₁ : W := (2⁻¹ : ℚ) • (w + T w)
        let w₂ : W := (2⁻¹ : ℚ) • (w - T w)
        have hw₁ : w₁ ∈ W₁ := by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
          change T ((2⁻¹ : ℚ) • (w + T w)) = (2⁻¹ : ℚ) • (w + T w)
          rw [map_smul, map_add, hT2, add_comm]
        have hw₂ : w₂ ∈ W₂ := by
          rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]
          change T ((2⁻¹ : ℚ) • (w - T w)) = -((2⁻¹ : ℚ) • (w - T w))
          rw [map_smul, map_sub, hT2, ← smul_neg, neg_sub]
        have hdecomp : w = w₁ + w₂ := by
          dsimp only [w₁, w₂]
          rw [← smul_add, add_add_sub_cancel, ← two_smul ℚ w, smul_smul]
          norm_num
        have hk_w₁ : (ρ k).val w₁ = w₁ :=
          congrArg (fun u : LinearMap.GeneralLinearGroup ℚ W₁ => (u.val ⟨w₁, hw₁⟩ : W)) hk1
        have hk_w₂ : (ρ k).val w₂ = w₂ :=
          congrArg (fun u : LinearMap.GeneralLinearGroup ℚ W₂ => (u.val ⟨w₂, hw₂⟩ : W)) hk2
        conv_lhs => rw [hdecomp]
        rw [map_add, hk_w₁, hk_w₂, ← hdecomp]
        rfl
      have hk : h₁⁻¹ * h₂ = 1 := hρ (hk_one.trans (map_one ρ).symm)
      exact inv_mul_eq_one.mp hk

/-- Counterexample showing that for an infinite-dimensional `K`-vector space `V`
(here `V = ℕ →₀ ℚ`), `GL(V)` witnessing developability does not imply existence of a
constant-rank (hence finite-dimensional) sheaf satisfying the dev properties: the infinite
elementary abelian 2-group `(ℤ/2ℤ)^(⊕ℕ)` embeds into `GL(ℕ →₀ ℚ)` via coordinate sign flips,
yet admits no faithful finite-dimensional `ℚ`-linear representation. -/
theorem counterexample_infinite_dim :
    WitnessesDevelopability
        (ComplexOfGroups.ofGroup.{0} (Multiplicative (ℕ →₀ ZMod 2)))
        (LinearMap.GeneralLinearGroup ℚ (ℕ →₀ ℚ)) ∧
      ¬ ∃ F : SheafOnComplexOfGroups.{0, 0, 0, 0, 0} ℚ
          (ComplexOfGroups.ofGroup.{0} (Multiplicative (ℕ →₀ ZMod 2))),
        SatisfiesDevProperties F := by
  constructor
  · let φ : (ComplexOfGroups.ofGroup.{0} (Multiplicative (ℕ →₀ ZMod 2))).Hom
        (ComplexOfGroups.ofGroup.{0} (LinearMap.GeneralLinearGroup ℚ (ℕ →₀ ℚ))) :=
      ComplexOfGroups.ofGroupMap.{0, 0, 0, 0} signRep
    refine witnessesDevelopability_of_hom φ ?_
    rw [ComplexOfGroups.Hom.isInjectiveOnLocalGroups_iff]
    intro σ g₁ g₂ h
    have h1 := ComplexOfGroups.ofGroupMap_localHom.{0, 0, 0, 0} signRep σ g₁
    have h2 := ComplexOfGroups.ofGroupMap_localHom.{0, 0, 0, 0} signRep σ g₂
    exact signRep_injective (h1.symm.trans (h.trans h2))
  · rintro ⟨F, hF⟩
    rw [satisfiesDevProperties_iff] at hF
    obtain ⟨n, hn⟩ := (hasConstantRank_iff F).mp hF.1
    have hfinW : FiniteDimensional ℚ
        (F.obj (ComplexOfGroups.BHCategory.mk TrivialScwol.pt)) :=
      ((hasRank_iff_finiteDimensional_finrank F n).mp hn
        (ComplexOfGroups.BHCategory.mk TrivialScwol.pt)).1
    let ρ : Multiplicative (ℕ →₀ ZMod 2) →*
        LinearMap.GeneralLinearGroup ℚ
          (F.obj (ComplexOfGroups.BHCategory.mk TrivialScwol.pt)) :=
      { toFun := fun g => localGroupGLHom F TrivialScwol.pt g
        map_one' := (localGroupGLHom F TrivialScwol.pt).map_one
        map_mul' := fun x y => (localGroupGLHom F TrivialScwol.pt).map_mul x y }
    have hρ : Function.Injective ρ := by
      intro g₁ g₂ hEq
      let g₁' : (ComplexOfGroups.ofGroup.{0} (Multiplicative (ℕ →₀ ZMod 2))).localGroup
          TrivialScwol.pt := g₁
      let g₂' : (ComplexOfGroups.ofGroup.{0} (Multiplicative (ℕ →₀ ZMod 2))).localGroup
          TrivialScwol.pt := g₂
      have hmap : F.map (ComplexOfGroups.BHCategory.localHom TrivialScwol.pt g₁') =
          F.map (ComplexOfGroups.BHCategory.localHom TrivialScwol.pt g₂') := by
        ext v
        have hval : (localGroupGLHom F TrivialScwol.pt g₁').val v =
            (localGroupGLHom F TrivialScwol.pt g₂').val v :=
          congrArg (fun u => u.val v) hEq
        rw [localGroupGLHom_apply, localGroupGLHom_apply, localGroupGL_val,
          localGroupGL_val] at hval
        exact hval
      exact (isInjectiveOnLocalGroups_sheaf_iff F).mp hF.2.2 TrivialScwol.pt hmap
    have h2 : ∀ x : Multiplicative (ℕ →₀ ZMod 2), x * x = 1 := fun x => by
      apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd x + Multiplicative.toAdd x = 0
      exact zmod2_add_self (Multiplicative.toAdd x)
    have hfinH : Finite (Multiplicative (ℕ →₀ ZMod 2)) :=
      finite_of_injective_elemAbelian2_gl_rat h2 ρ hρ
    have hinjNat : Function.Injective
        (fun n : ℕ => Multiplicative.ofAdd (Finsupp.single n (1 : ZMod 2))) := by
      intro m n hEq
      have hadd := congrArg Multiplicative.toAdd hEq
      have hm := congrArg (fun f : ℕ →₀ ZMod 2 => f m) hadd
      simp only [toAdd_ofAdd, Finsupp.single_eq_same] at hm
      by_contra hne
      rw [Finsupp.single_eq_of_ne hne] at hm
      exact one_ne_zero hm
    have _ : Finite ℕ := @Finite.of_injective _ _ hfinH _ hinjNat
    exact not_finite ℕ

/-! ### Public non-vacuity witness -/

/-- The 2-vertex, 1-edge directed graph with vertices `Bool` and a single edge from `false` to
`true`. -/
def twoVertexDigraph : Digraph Bool Unit where
  src _ := false
  tgt _ := true

/-- Constant complex of groups over the barycentric scwol of `twoVertexDigraph` with non-abelian
local groups `Equiv.Perm (Fin 3)`. -/
def twoVertexS3Complex : ComplexOfGroups.{0, 0, 0} (DigraphBarycentric twoVertexDigraph) where
  localGroup _ := Equiv.Perm (Fin 3)
  instGroup _ := inferInstance
  hom _ := MonoidHom.id (Equiv.Perm (Fin 3))
  hom_injective _ := Function.injective_id
  hom_id _ := rfl
  twist _ _ := 1
  twist_id_left _ := rfl
  twist_id_right _ := rfl
  hom_comp _ _ _ := by simp
  cocycle _ _ _ := by simp

private def pathToEdge :
    ∀ x : DigraphBarycentric twoVertexDigraph,
      EdgePath (DigraphBarycentric twoVertexDigraph) x (DigraphBarycentric.edge ())
  | .vertex false => .cons (.bwd (.toSrc ())) (.nil (DigraphBarycentric.edge ()))
  | .vertex true => .cons (.bwd (.toTgt ())) (.nil (DigraphBarycentric.edge ()))
  | .edge () => .nil (DigraphBarycentric.edge ())

/-- Public non-vacuity theorem: the complex of groups `twoVertexS3Complex` over the barycentric
scwol of a 2-vertex, 1-edge digraph is connected, nonempty, and nontrivial, has non-abelian
local groups `S₃`, is witnessed by `GL(ℚ³)`, and admits a sheaf satisfying the dev properties
with rank `3`. -/
theorem non_vacuity_theoremA :
    (∀ v w : DigraphBarycentric twoVertexDigraph,
        Nonempty (EdgePath (DigraphBarycentric twoVertexDigraph) v w)) ∧
      Nonempty (DigraphBarycentric twoVertexDigraph) ∧
      Nontrivial (DigraphBarycentric twoVertexDigraph) ∧
      WitnessesDevelopability twoVertexS3Complex
        (LinearMap.GeneralLinearGroup ℚ (Fin 3 → ℚ)) ∧
      ∃ F : SheafOnComplexOfGroups.{0, 0, 0, 0, 0} ℚ twoVertexS3Complex,
        SatisfiesDevPropertiesWithRank F 3 ∧ SatisfiesDevProperties F := by
  have hconn : ∀ v w : DigraphBarycentric twoVertexDigraph,
      Nonempty (EdgePath (DigraphBarycentric twoVertexDigraph) v w) := fun v w =>
    ⟨(pathToEdge v).append (pathToEdge w).reverse⟩
  have hne : Nonempty (DigraphBarycentric twoVertexDigraph) := ⟨.vertex false⟩
  have hnt : Nontrivial (DigraphBarycentric twoVertexDigraph) :=
    ⟨⟨.vertex false, .vertex true, by intro h; cases h⟩⟩
  let locHom : ∀ σ : DigraphBarycentric twoVertexDigraph,
      twoVertexS3Complex.localGroup σ →* LinearMap.GeneralLinearGroup ℚ (Fin 3 → ℚ) :=
    fun _ => permRepFin3
  let φ : twoVertexS3Complex.Hom
      (ComplexOfGroups.ofGroup.{0} (LinearMap.GeneralLinearGroup ℚ (Fin 3 → ℚ))) :=
    ComplexOfGroups.ofGroupHomMk
      locHom
      (fun _ => 1)
      (fun _ g => by change 1 * permRepFin3 g * 1⁻¹ = permRepFin3 g; simp)
      (fun _ _ => by change permRepFin3 1 * 1 = 1 * 1; simp)
  have hφ : φ.IsInjectiveOnLocalGroups := by
    rw [ComplexOfGroups.Hom.isInjectiveOnLocalGroups_iff]
    intro σ
    dsimp only [φ]
    rw [ComplexOfGroups.ofGroupHomMk_localHom]
    exact permRepFin3_injective
  have hw : WitnessesDevelopability twoVertexS3Complex
      (LinearMap.GeneralLinearGroup ℚ (Fin 3 → ℚ)) :=
    witnessesDevelopability_of_hom φ hφ
  have hdim : Module.finrank ℚ (Fin 3 → ℚ) = 3 := Module.finrank_fin_fun ℚ
  obtain ⟨F, hFr⟩ := (main_fixed_finiteDim twoVertexS3Complex (Fin 3 → ℚ)).mp hw
  rw [hdim] at hFr
  exact ⟨hconn, hne, hnt, hw, F, hFr, hFr.satisfiesDevProperties⟩

end

end Papers.arxiv_2202_05899
