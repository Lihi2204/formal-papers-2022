module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Militaru, "Crossed products of
   4-algebras. Applications", arXiv:2204.09474, https://arxiv.org/abs/2204.09474, DOI:
   https://doi.org/10.1016/j.jalgebra.2022.10.002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09474.GaloisGroup

/-!
# Global Non-Abelian Cohomology $\mathbb{GH}^2(A, V)$ and Classification of Global Extensions

Section 2c of G. Militaru, *Crossed products of $4$-algebras. Applications*
(`main.tex`, lines 247–264 and 588–628).
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsCohomologous`, `isCohomologous_def`, `isCohomologous_iff`,
  `isCohomologous_iff_isStabilizingPair`,
  `isCohomologous_iff_exists_stabilizing_costabilizing_algEquiv`, `equivalence_isCohomologous`,
  `crossedSystemsSetoid`, `GlobalH2`, `globalH2_mk_eq_iff`
- `GlobalExtMul`, `GlobalExtMul.algHom`, `GlobalExtMul.ker_algHom`, `GlobalExtMul.kerEquiv`,
  `GlobalExtCohomologous`, `bijective_of_stabilizes_costabilizes`,
  `globalExtCohomologous_iff_exists_hom`, `equivalence_globalExtCohomologous`, `globalExtSetoid`,
  `Gext`, `gext_mk_eq_iff`, `globalExtMulOfCrossed`, `crossedOfGlobalExt`, `globalH2EquivGext`,
  `globalH2EquivGext_apply`, `globalH2EquivGext_independent_of_section`,
  `globalH2EquivGextOfSurjective`, `nontrivial_globalH2_rat`, `witnessRatProj`,
  `nontrivial_gext_rat`

## Source correspondence

- `\delabel{echiaa}`, `\eqlabel{compa2}`, `\eqlabel{compa3}` (lines 590–603):
  `IsCohomologous`, `isCohomologous_iff_isStabilizingPair`.
- Lines 247–264: `GlobalExtMul`, `GlobalExtCohomologous`, `bijective_of_stabilizes_costabilizes`,
  `equivalence_globalExtCohomologous`, `Gext`.
- `\thlabel{main1222}`, `\eqlabel{thprinc}` (lines 607–628):
  `isCohomologous_iff_exists_stabilizing_costabilizing_algEquiv`, `equivalence_isCohomologous`,
  `GlobalH2`, `globalH2EquivGext`, `globalH2EquivGext_independent_of_section`,
  `globalH2EquivGextOfSurjective`.
-/

public section

namespace Papers.arxiv_2204_09474

open FourAlgebra

/-! ### 1. Cohomologous crossed systems and `GH²(A, V)` (`\delabel{echiaa}`) -/

section CohomologousCrossedSystems

variable {R A V : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [AddCommGroup V] [Module R V] [SMulCommClass R R V]

/-- Two crossed systems `c, c'` are *cohomologous* (`\delabel{echiaa}`) if `c.1.2.2 = c'.1.2.2`
and some `r : A →ₗ[R] V` satisfies `\eqlabel{compa2}` and `\eqlabel{compa3}`. -/
def IsCohomologous (c c' : crossedSystems R A V) : Prop :=
  c.1.2.2 = c'.1.2.2 ∧ ∃ r : A →ₗ[R] V,
    (∀ (a : A) (x : V), c.1.1 a x = c'.1.1 a x + c'.1.2.2 (r a) x) ∧
    (∀ a b : A, c.1.2.1 a b = c'.1.2.1 a b + c'.1.1 a (r b) + c'.1.1 b (r a) +
      c'.1.2.2 (r a) (r b) - r (a * b))

/-- Definitional unfolding of `IsCohomologous`. -/
theorem isCohomologous_def (c c' : crossedSystems R A V) :
    IsCohomologous c c' = (c.1.2.2 = c'.1.2.2 ∧ ∃ r : A →ₗ[R] V,
      (∀ (a : A) (x : V), c.1.1 a x = c'.1.1 a x + c'.1.2.2 (r a) x) ∧
      (∀ a b : A, c.1.2.1 a b = c'.1.2.1 a b + c'.1.1 a (r b) + c'.1.1 b (r a) +
        c'.1.2.2 (r a) (r b) - r (a * b))) := by rfl

@[simp, grind =] theorem isCohomologous_iff (c c' : crossedSystems R A V) :
    IsCohomologous c c' ↔ c.1.2.2 = c'.1.2.2 ∧ ∃ r : A →ₗ[R] V,
      (∀ (a : A) (x : V), c.1.1 a x = c'.1.1 a x + c'.1.2.2 (r a) x) ∧
      (∀ a b : A, c.1.2.1 a b = c'.1.2.1 a b + c'.1.1 a (r b) + c'.1.1 b (r a) +
        c'.1.2.2 (r a) (r b) - r (a * b)) := Iff.rfl

/-- Reformulation of `IsCohomologous` in terms of `IsStabilizingPair` with `α = id`. -/
theorem isCohomologous_iff_isStabilizingPair (c c' : crossedSystems R A V) :
    IsCohomologous c c' ↔ c.1.2.2 = c'.1.2.2 ∧ ∃ r : A →ₗ[R] V,
      IsStabilizingPair c.1.1 c.1.2.1 c'.1.2.2 c'.1.1 c'.1.2.1 r (NonUnitalAlgHom.id R A) := by
  simp only [isCohomologous_iff, isStabilizingPair_iff, NonUnitalAlgHom.coe_id, id_eq]

/-- Two crossed systems are cohomologous iff there is an `R`-algebra equivalence between their
crossed products stabilizing `V` and co-stabilizing `A`
(`\thlabel{main1222}`, `\lelabel{HHH}`). -/
theorem isCohomologous_iff_exists_stabilizing_costabilizing_algEquiv
    (c c' : crossedSystems R A V) :
    IsCohomologous c c' ↔
      ∃ φ : CrossedProduct c.1.1 c.1.2.1 c.1.2.2 ≃ₙₐ[R]
          CrossedProduct c'.1.1 c'.1.2.1 c'.1.2.2,
        (∀ x : V, φ ⟨x, 0⟩ = ⟨x, 0⟩) ∧ (∀ u, (φ u).snd = u.snd) := by
  have hmul : ∀ x y : V, c.1.2.2 x y = c.1.2.2 y x :=
    ((mem_crossedSystems_iff R A V c.1).mp c.2).mulV_comm
  constructor
  · intro h; obtain ⟨hV, r, hp⟩ := (isCohomologous_iff_isStabilizingPair c c').mp h
    rcases c' with ⟨⟨act', f', mulV'⟩, hc'⟩; dsimp only at hV hp ⊢; subst hV
    have hbij : Function.Bijective (NonUnitalAlgHom.id R A) := ⟨fun _ _ h ↦ h, fun a ↦ ⟨a, rfl⟩⟩
    exact ⟨crossedEquivOfPair hmul hp hbij, fun x ↦ by ext <;> simp, fun u ↦ by simp⟩
  · rintro ⟨φ, hstab, hcostab⟩
    have hV : c.1.2.2 = c'.1.2.2 := by_contra fun hne ↦
      not_exists_stabilizingHom_of_mul_ne _ _ _ _ _ _ hne ⟨φ.toNonUnitalAlgHom, hstab⟩
    rcases c' with ⟨⟨act', f', mulV'⟩, hc'⟩; dsimp only at hV φ hstab hcostab ⊢; subst hV
    let S := stabilizingHomEquiv c.1.1 c.1.2.1 c.1.2.2 act' f' hmul
    let p := S ⟨φ.toNonUnitalAlgHom, hstab⟩
    have hpair : crossedHomOfPair hmul p.2 = φ.toNonUnitalAlgHom := by
      have h := congrArg Subtype.val (S.symm_apply_apply ⟨φ.toNonUnitalAlgHom, hstab⟩)
      rwa [stabilizingHomEquiv_symm_apply] at h
    have hα : p.1.2 = NonUnitalAlgHom.id R A :=
      (costabilizes_crossedHomOfPair_iff hmul p.2).mp (by ext u; simp [hpair, hcostab u])
    exact (isCohomologous_iff_isStabilizingPair c ⟨(act', f', c.1.2.2), hc'⟩).mpr
      ⟨rfl, p.1.1, by simpa [hα] using p.2⟩

/-- Cohomology of crossed systems is an equivalence relation (`\thlabel{main1222}`), proved via
stabilizing/co-stabilizing algebra equivalences (`\lelabel{HHH}`). -/
theorem equivalence_isCohomologous :
    Equivalence (IsCohomologous (R := R) (A := A) (V := V)) where
  refl c := (isCohomologous_iff_exists_stabilizing_costabilizing_algEquiv c c).mpr
    ⟨NonUnitalAlgEquiv.refl R _, fun _ ↦ rfl, fun _ ↦ rfl⟩
  symm {c c'} h := by
    obtain ⟨φ, hstab, hcostab⟩ :=
      (isCohomologous_iff_exists_stabilizing_costabilizing_algEquiv c c').mp h
    exact (isCohomologous_iff_exists_stabilizing_costabilizing_algEquiv c' c).mpr
      ⟨φ.symm, fun x ↦ φ.symm_apply_eq.mpr (hstab x).symm, fun u ↦
        (hcostab (φ.symm u)).symm.trans (congrArg CrossedProduct.snd (φ.apply_symm_apply u))⟩
  trans {c₁ c₂ c₃} h₁₂ h₂₃ := by
    obtain ⟨φ, hs₁, hc₁⟩ :=
      (isCohomologous_iff_exists_stabilizing_costabilizing_algEquiv c₁ c₂).mp h₁₂
    obtain ⟨ψ, hs₂, hc₂⟩ :=
      (isCohomologous_iff_exists_stabilizing_costabilizing_algEquiv c₂ c₃).mp h₂₃
    exact (isCohomologous_iff_exists_stabilizing_costabilizing_algEquiv c₁ c₃).mpr
      ⟨φ.trans ψ, fun x ↦ by simp only [NonUnitalAlgEquiv.trans_apply, hs₁ x, hs₂ x],
        fun u ↦ by simp only [NonUnitalAlgEquiv.trans_apply, hc₂ (φ u), hc₁ u]⟩

end CohomologousCrossedSystems

/-- Setoid of cohomologous crossed systems on `crossedSystems R A V`. -/
def crossedSystemsSetoid (R A V : Type*) [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    [AddCommGroup V] [Module R V] [SMulCommClass R R V] : Setoid (crossedSystems R A V) :=
  ⟨IsCohomologous, equivalence_isCohomologous⟩
@[simp, grind =] theorem crossedSystemsSetoid_r {R A V : Type*} [Semiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [AddCommGroup V] [Module R V] [SMulCommClass R R V]
    (c₁ c₂ : crossedSystems R A V) :
    (crossedSystemsSetoid R A V).r c₁ c₂ ↔ IsCohomologous c₁ c₂ := Iff.rfl

/-- Global non-abelian cohomology `\mathbb{GH}^2(A, V)` (`\thlabel{main1222}`). -/
@[expose] def GlobalH2 (R A V : Type*) [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    [AddCommGroup V] [Module R V] [SMulCommClass R R V] : Type _ :=
  Quotient (crossedSystemsSetoid R A V)
/-- Two crossed systems represent the same class in `GlobalH2 R A V` iff they are cohomologous. -/
theorem globalH2_mk_eq_iff {R A V : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
    [AddCommGroup V] [Module R V] [SMulCommClass R R V] (c₁ c₂ : crossedSystems R A V) :
    Quotient.mk (crossedSystemsSetoid R A V) c₁ =
      Quotient.mk (crossedSystemsSetoid R A V) c₂ ↔ IsCohomologous c₁ c₂ :=
  Quotient.eq (r := crossedSystemsSetoid R A V)

/-! ### 2. Global extensions `Gext(A, E)` (`main.tex` lines 247–264) -/

section GlobalExtensions

variable {R E A : Type*} [CommRing R] [AddCommGroup E] [Module R E]
  [NonUnitalNonAssocRing A] [Module R A]

/-- A `4`-algebra multiplication on `E` making `π : E →ₗ[R] A` an algebra morphism. -/
@[ext] structure GlobalExtMul (π : E →ₗ[R] A) where
  /-- Bilinear multiplication on `E`. -/
  mulE : E →ₗ[R] E →ₗ[R] E
  /-- `mulE` satisfies the `4`-algebra axioms (`IsFourAlgMul`). -/
  isFourAlgMul : IsFourAlgMul mulE
  /-- `π` is multiplicative with respect to `mulE`. -/
  map_mul : ∀ x y : E, π (mulE x y) = π x * π y

namespace GlobalExtMul

/-- Every `m : GlobalExtMul π` equips `LinearMap.BilinAlg m.mulE` with a `4`-algebra
structure. -/
theorem isFourAlgebra {π : E →ₗ[R] A} (m : GlobalExtMul π) :
    IsFourAlgebra (LinearMap.BilinAlg m.mulE) :=
  (isFourAlgebra_bilinAlg_iff m.mulE).mpr m.isFourAlgMul

/-- Canonical non-unital `R`-algebra morphism `LinearMap.BilinAlg m.mulE →ₙₐ[R] A` induced by
`π`. -/
def algHom (π : E →ₗ[R] A) (m : GlobalExtMul π) : LinearMap.BilinAlg m.mulE →ₙₐ[R] A where
  toFun x := π x.val; map_mul' x y := m.map_mul x.val y.val
  map_zero' := π.map_zero; map_add' x y := π.map_add x.val y.val
  map_smul' r x := π.map_smul r x.val

@[simp, grind =] theorem algHom_apply (π : E →ₗ[R] A) (m : GlobalExtMul π)
    (x : LinearMap.BilinAlg m.mulE) : algHom π m x = π x.val := by rfl

/-- The linear kernel of `algHom π m` is the image of `LinearMap.ker π` under
`LinearMap.toBilinAlg`. -/
@[simp] theorem ker_algHom (π : E →ₗ[R] A) (m : GlobalExtMul π) :
    LinearMap.ker (algHom π m : LinearMap.BilinAlg m.mulE →ₗ[R] A) =
      (LinearMap.ker π).map (LinearMap.toBilinAlg m.mulE).toLinearMap := by
  ext x; simp only [LinearMap.mem_ker, Submodule.mem_map, LinearEquiv.coe_coe]
  exact ⟨fun hx ↦ ⟨x.val, hx, LinearMap.BilinAlg.ext (LinearMap.toBilinAlg_val x.val)⟩,
    fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx]; simpa [LinearMap.toBilinAlg_val] using hy⟩

/-- Canonical `R`-linear equivalence between `ker (algHom π m)` and `ker π`. -/
def kerEquiv (π : E →ₗ[R] A) (m : GlobalExtMul π) :
    LinearMap.ker (algHom π m : LinearMap.BilinAlg m.mulE →ₗ[R] A) ≃ₗ[R] LinearMap.ker π where
  toFun x := ⟨x.1.val, x.2⟩; invFun x := ⟨⟨x.1⟩, x.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem kerEquiv_apply_val (π : E →ₗ[R] A) (m : GlobalExtMul π)
    (x : LinearMap.ker (algHom π m : LinearMap.BilinAlg m.mulE →ₗ[R] A)) :
    (kerEquiv π m x : E) = x.1.val := by rfl
@[simp, grind =] theorem kerEquiv_symm_apply_val (π : E →ₗ[R] A) (m : GlobalExtMul π)
    (x : LinearMap.ker π) : ((kerEquiv π m).symm x).1.val = x.1 := by rfl

end GlobalExtMul

/-- Two global extension multiplications `m₁, m₂` on `E` are *cohomologous* if there is an
algebra equivalence `LinearMap.BilinAlg m₁.mulE ≃ₙₐ[R] LinearMap.BilinAlg m₂.mulE` stabilizing
`ker π` and co-stabilizing `A`. -/
def GlobalExtCohomologous {π : E →ₗ[R] A} (m₁ m₂ : GlobalExtMul π) : Prop :=
  ∃ φ : LinearMap.BilinAlg m₁.mulE ≃ₙₐ[R] LinearMap.BilinAlg m₂.mulE,
    (∀ x ∈ LinearMap.ker π, (φ ⟨x⟩).val = x) ∧ (∀ x : E, π (φ ⟨x⟩).val = π x)
/-- Definitional unfolding of `GlobalExtCohomologous`. -/
theorem globalExtCohomologous_def {π : E →ₗ[R] A} (m₁ m₂ : GlobalExtMul π) :
    GlobalExtCohomologous m₁ m₂ =
      (∃ φ : LinearMap.BilinAlg m₁.mulE ≃ₙₐ[R] LinearMap.BilinAlg m₂.mulE,
        (∀ x ∈ LinearMap.ker π, (φ ⟨x⟩).val = x) ∧ (∀ x : E, π (φ ⟨x⟩).val = π x)) := by rfl
@[simp, grind =] theorem globalExtCohomologous_iff {π : E →ₗ[R] A} (m₁ m₂ : GlobalExtMul π) :
    GlobalExtCohomologous m₁ m₂ ↔
      ∃ φ : LinearMap.BilinAlg m₁.mulE ≃ₙₐ[R] LinearMap.BilinAlg m₂.mulE,
        (∀ x ∈ LinearMap.ker π, (φ ⟨x⟩).val = x) ∧ (∀ x : E, π (φ ⟨x⟩).val = π x) := Iff.rfl

/-- Any algebra morphism between global extensions stabilizing `ker π` and co-stabilizing `A` is
bijective (lines 257–258). -/
theorem bijective_of_stabilizes_costabilizes {π : E →ₗ[R] A} {m₁ m₂ : GlobalExtMul π}
    (φ : LinearMap.BilinAlg m₁.mulE →ₙₐ[R] LinearMap.BilinAlg m₂.mulE)
    (hstab : ∀ x ∈ LinearMap.ker π, (φ ⟨x⟩).val = x) (hcostab : ∀ x : E, π (φ ⟨x⟩).val = π x) :
    Function.Bijective φ := by
  refine ⟨(injective_iff_map_eq_zero φ).mpr fun x hx ↦ ?_, fun y ↦ ?_⟩
  · have hx0 : (φ ⟨x.val⟩).val = 0 := congrArg LinearMap.BilinAlg.val hx
    exact LinearMap.BilinAlg.ext (by
      rw [← hstab x.val (by change π x.val = 0; rw [← hcostab x.val, hx0, map_zero]),
        hx0, LinearMap.BilinAlg.zero_val])
  · have hd : y.val - (φ ⟨y.val⟩).val ∈ LinearMap.ker π := by
      change π (y.val - (φ ⟨y.val⟩).val) = 0; rw [map_sub, hcostab y.val, sub_self]
    refine ⟨⟨y.val - (φ ⟨y.val⟩).val + y.val⟩, LinearMap.BilinAlg.ext ?_⟩
    have hadd : (φ ⟨y.val - (φ ⟨y.val⟩).val + y.val⟩).val =
        (φ ⟨y.val - (φ ⟨y.val⟩).val⟩).val + (φ ⟨y.val⟩).val := by
      change (φ (⟨_⟩ + ⟨y.val⟩)).val = _; rw [map_add, LinearMap.BilinAlg.add_val]
    rw [hadd, hstab _ hd]; exact sub_add_cancel y.val (φ ⟨y.val⟩).val

/-- `GlobalExtCohomologous m₁ m₂` holds iff there exists an algebra homomorphism stabilizing
`ker π` and co-stabilizing `A`. -/
theorem globalExtCohomologous_iff_exists_hom {π : E →ₗ[R] A} (m₁ m₂ : GlobalExtMul π) :
    GlobalExtCohomologous m₁ m₂ ↔
      ∃ φ : LinearMap.BilinAlg m₁.mulE →ₙₐ[R] LinearMap.BilinAlg m₂.mulE,
        (∀ x ∈ LinearMap.ker π, (φ ⟨x⟩).val = x) ∧ (∀ x : E, π (φ ⟨x⟩).val = π x) :=
  ⟨fun ⟨φ, hs, hc⟩ ↦ ⟨φ.toNonUnitalAlgHom, hs, hc⟩, fun ⟨φ, hs, hc⟩ ↦
    ⟨{ Equiv.ofBijective φ (bijective_of_stabilizes_costabilizes φ hs hc) with
      map_mul' := φ.map_mul', map_add' := φ.map_add', map_smul' := φ.map_smul' }, hs, hc⟩⟩

/-- Cohomology of global extensions is an equivalence relation on `GlobalExtMul π`. -/
theorem equivalence_globalExtCohomologous (π : E →ₗ[R] A) :
    Equivalence (GlobalExtCohomologous (π := π)) where
  refl _ := ⟨NonUnitalAlgEquiv.refl R _, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  symm {m₁ m₂} := fun ⟨φ, hstab, hcostab⟩ ↦ ⟨φ.symm,
    fun x hx ↦ congrArg LinearMap.BilinAlg.val
      (φ.symm_apply_eq.mpr (LinearMap.BilinAlg.ext (hstab x hx)).symm),
    fun x ↦ (hcostab (φ.symm ⟨x⟩).val).symm.trans
      (congrArg (fun z : LinearMap.BilinAlg m₂.mulE ↦ π z.val) (φ.apply_symm_apply ⟨x⟩))⟩
  trans {m₁ m₂ m₃} := fun ⟨φ, hs₁, hc₁⟩ ⟨ψ, hs₂, hc₂⟩ ↦ ⟨φ.trans ψ,
    fun x hx ↦ by
      simp only [NonUnitalAlgEquiv.trans_apply, LinearMap.BilinAlg.ext (hs₁ x hx), hs₂ x hx],
    fun x ↦ (hc₂ (φ ⟨x⟩).val).trans (hc₁ x)⟩

/-- Setoid of cohomologous global extensions on `GlobalExtMul π`. -/
def globalExtSetoid (π : E →ₗ[R] A) : Setoid (GlobalExtMul π) :=
  ⟨GlobalExtCohomologous, equivalence_globalExtCohomologous π⟩
@[simp, grind =] theorem globalExtSetoid_r {π : E →ₗ[R] A} (m₁ m₂ : GlobalExtMul π) :
    (globalExtSetoid π).r m₁ m₂ ↔ GlobalExtCohomologous m₁ m₂ := Iff.rfl

/-- Classifying set `Gext(A, E)` of equivalence classes of `4`-algebra structures on `E` for
which `π : E →ₗ[R] A` is an algebra morphism (lines 258–263). -/
@[expose] def Gext (π : E →ₗ[R] A) : Type _ :=
  Quotient (globalExtSetoid π)
/-- Two global extension multiplications represent the same class in `Gext π` iff they are
cohomologous. -/
theorem gext_mk_eq_iff {π : E →ₗ[R] A} (m₁ m₂ : GlobalExtMul π) :
    Quotient.mk (globalExtSetoid π) m₁ = Quotient.mk (globalExtSetoid π) m₂ ↔
      GlobalExtCohomologous m₁ m₂ :=
  Quotient.eq (r := globalExtSetoid π)

end GlobalExtensions

/-! ### 3. Transport of crossed systems along module isomorphisms -/

section TransportCrossed

variable {R A V₁ V₂ : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [AddCommGroup V₁] [Module R V₁] [SMulCommClass R R V₁]
  [AddCommGroup V₂] [Module R V₂] [SMulCommClass R R V₂]

private def mapCrossedAct (e : V₁ ≃ₗ[R] V₂) (act : A →ₗ[R] V₁ →ₗ[R] V₁) :
    A →ₗ[R] V₂ →ₗ[R] V₂ where
  toFun a := e.toLinearMap.comp ((act a).comp e.symm.toLinearMap)
  map_add' _ _ := (by ext; simp); map_smul' _ _ := by ext; simp
private def mapCrossedF (e : V₁ ≃ₗ[R] V₂) (f : A →ₗ[R] A →ₗ[R] V₁) : A →ₗ[R] A →ₗ[R] V₂ where
  toFun a := e.toLinearMap.comp (f a)
  map_add' _ _ := (by ext; simp); map_smul' _ _ := by ext; simp
private def mapCrossedMul (e : V₁ ≃ₗ[R] V₂) (mulV : V₁ →ₗ[R] V₁ →ₗ[R] V₁) :
    V₂ →ₗ[R] V₂ →ₗ[R] V₂ where
  toFun x := e.toLinearMap.comp ((mulV (e.symm x)).comp e.symm.toLinearMap)
  map_add' _ _ := (by ext; simp); map_smul' _ _ := by ext; simp
private def mapCrossedEquiv (e : V₁ ≃ₗ[R] V₂) (act : A →ₗ[R] V₁ →ₗ[R] V₁)
    (f : A →ₗ[R] A →ₗ[R] V₁) (mulV : V₁ →ₗ[R] V₁ →ₗ[R] V₁) :
    CrossedProduct act f mulV ≃ₙₐ[R]
      CrossedProduct (mapCrossedAct e act) (mapCrossedF e f) (mapCrossedMul e mulV) where
  toFun u := ⟨e u.fst, u.snd⟩; invFun u := ⟨e.symm u.fst, u.snd⟩
  left_inv u := CrossedProduct.ext (e.symm_apply_apply u.fst) rfl
  right_inv u := CrossedProduct.ext (e.apply_symm_apply u.fst) rfl
  map_mul' u v := CrossedProduct.ext (by
    rw [CrossedProduct.mul_fst, CrossedProduct.mul_fst]
    simp [mapCrossedAct, mapCrossedF, mapCrossedMul]) rfl
  map_add' _ _ := (by ext <;> simp); map_smul' _ _ := by ext <;> simp

private theorem isCrossedTriple_mapCrossed (e : V₁ ≃ₗ[R] V₂) {act : A →ₗ[R] V₁ →ₗ[R] V₁}
    {f : A →ₗ[R] A →ₗ[R] V₁} {mulV : V₁ →ₗ[R] V₁ →ₗ[R] V₁} (h : IsCrossedTriple act f mulV) :
    IsCrossedTriple (mapCrossedAct e act) (mapCrossedF e f) (mapCrossedMul e mulV) := by
  simp only [isCrossedTriple_iff, isFourAlgMul_iff] at h ⊢
  obtain ⟨⟨⟨hcomm, hsq⟩, hf⟩, hCS2, hCS3⟩ := h
  simp only [mapCrossedMul, mapCrossedF, mapCrossedAct, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  refine ⟨⟨⟨fun x y ↦ congrArg e (hcomm _ _), fun x ↦ by simpa using congrArg e (hsq (e.symm x))⟩,
    fun a b ↦ congrArg e (hf a b)⟩,
    fun a ↦ by simpa [map_add, map_smul] using congrArg e (hCS2 a),
    fun a y ↦ by simpa [map_add, map_smul] using congrArg e (hCS3 a (e.symm y))⟩

/-- Transport a crossed system `crossedSystems R A V₁` along `e : V₁ ≃ₗ[R] V₂`. -/
def mapCrossedSystem (e : V₁ ≃ₗ[R] V₂) (c : crossedSystems R A V₁) : crossedSystems R A V₂ :=
  ⟨(mapCrossedAct e c.1.1, mapCrossedF e c.1.2.1, mapCrossedMul e c.1.2.2),
    (mem_crossedSystems_iff R A V₂ _).mpr
      (isCrossedTriple_mapCrossed e ((mem_crossedSystems_iff R A V₁ c.1).mp c.2))⟩

private theorem isCohomologous_of_mapCrossedSystem (e : V₁ ≃ₗ[R] V₂)
    {c₁ c₂ : crossedSystems R A V₁}
    (h : IsCohomologous (mapCrossedSystem e c₁) (mapCrossedSystem e c₂)) :
    IsCohomologous c₁ c₂ := by
  rw [isCohomologous_iff_exists_stabilizing_costabilizing_algEquiv] at h ⊢
  obtain ⟨ψ, hstab, hcostab⟩ := h
  let Φ₁ : CrossedProduct c₁.1.1 c₁.1.2.1 c₁.1.2.2 ≃ₙₐ[R]
      CrossedProduct (mapCrossedSystem e c₁).1.1 (mapCrossedSystem e c₁).1.2.1
        (mapCrossedSystem e c₁).1.2.2 := mapCrossedEquiv e _ _ _
  let Φ₂ : CrossedProduct c₂.1.1 c₂.1.2.1 c₂.1.2.2 ≃ₙₐ[R]
      CrossedProduct (mapCrossedSystem e c₂).1.1 (mapCrossedSystem e c₂).1.2.1
        (mapCrossedSystem e c₂).1.2.2 := mapCrossedEquiv e _ _ _
  refine ⟨Φ₁.trans (ψ.trans Φ₂.symm), fun x ↦ ?_, fun u ↦ ?_⟩
  · rw [NonUnitalAlgEquiv.trans_apply, NonUnitalAlgEquiv.trans_apply]
    have h1 : Φ₁ ⟨x, 0⟩ = ⟨e x, 0⟩ := rfl
    rw [h1, hstab (e x)]; exact Φ₂.symm_apply_eq.mpr rfl
  · rw [NonUnitalAlgEquiv.trans_apply, NonUnitalAlgEquiv.trans_apply]; exact hcostab (Φ₁ u)

end TransportCrossed

/-! ### 4. Main classification theorem `\thlabel{main1222}` (`\eqlabel{thprinc}`) -/

section MainClassification

section ForwardSection

variable {R E A : Type*} [CommRing R] [AddCommGroup E] [Module R E]
  [NonUnitalNonAssocRing A] [Module R A]

private def sectionLinearEquiv (π : E →ₗ[R] A) (s : A →ₗ[R] E) (hs : ∀ a : A, π (s a) = a)
    (c : crossedSystems R A (LinearMap.ker π)) :
    CrossedProduct c.1.1 c.1.2.1 c.1.2.2 ≃ₗ[R] E where
  toFun u := u.fst.1 + s u.snd
  invFun y := ⟨⟨y - s (π y), LinearMap.mem_ker.mpr (by rw [map_sub, hs, sub_self])⟩, π y⟩
  left_inv u := by
    have hπ : π (u.fst.1 + s u.snd) = u.snd := by rw [map_add, u.fst.2, zero_add, hs]
    exact CrossedProduct.ext (Subtype.ext (by simp [hπ])) hπ
  right_inv y := sub_add_cancel y _
  map_add' _ _ := by
    simp only [CrossedProduct.add_fst, CrossedProduct.add_snd, Submodule.coe_add, map_add]; abel
  map_smul' _ _ := by
    simp only [CrossedProduct.smul_fst, CrossedProduct.smul_snd, SetLike.val_smul, map_smul,
      smul_add, RingHom.id_apply]

private theorem pi_sectionLinearEquiv (π : E →ₗ[R] A) (s : A →ₗ[R] E)
    (hs : ∀ a : A, π (s a) = a) (c : crossedSystems R A (LinearMap.ker π))
    (u : CrossedProduct c.1.1 c.1.2.1 c.1.2.2) :
    π (sectionLinearEquiv π s hs c u) = u.snd := by
  change π (u.fst.1 + s u.snd) = u.snd; rw [map_add, u.fst.2, zero_add, hs]

variable [IsScalarTower R A A] [SMulCommClass R A A]

private def crossedMulOfSection (π : E →ₗ[R] A) (s : A →ₗ[R] E) (hs : ∀ a : A, π (s a) = a)
    (c : crossedSystems R A (LinearMap.ker π)) : E →ₗ[R] E →ₗ[R] E :=
  let e := sectionLinearEquiv π s hs c
  LinearMap.mk₂ R (fun x y ↦ e (e.symm x * e.symm y))
    (fun _ _ _ ↦ by simp only [map_add, add_mul])
    (fun _ _ _ ↦ by simp only [map_smul, smul_mul_assoc])
    (fun _ _ _ ↦ by simp only [map_add, mul_add])
    (fun _ _ _ ↦ by simp only [map_smul, mul_smul_comm])

private def crossedProductEquivMul (π : E →ₗ[R] A) (s : A →ₗ[R] E)
    (hs : ∀ a : A, π (s a) = a) (c : crossedSystems R A (LinearMap.ker π)) :
    CrossedProduct c.1.1 c.1.2.1 c.1.2.2 ≃ₙₐ[R]
      LinearMap.BilinAlg (crossedMulOfSection π s hs c) where
  toFun u := ⟨sectionLinearEquiv π s hs c u⟩
  invFun x := (sectionLinearEquiv π s hs c).symm x.val
  left_inv := (sectionLinearEquiv π s hs c).symm_apply_apply
  right_inv x := LinearMap.BilinAlg.ext ((sectionLinearEquiv π s hs c).apply_symm_apply x.val)
  map_mul' u v := LinearMap.BilinAlg.ext (by
    change sectionLinearEquiv π s hs c (u * v) =
      sectionLinearEquiv π s hs c ((sectionLinearEquiv π s hs c).symm _ * _)
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply])
  map_add' u v := LinearMap.BilinAlg.ext (map_add _ u v)
  map_smul' r u := LinearMap.BilinAlg.ext (map_smul _ r u)

/-- Transport a crossed system `c : crossedSystems R A (ker π)` onto a global extension
`GlobalExtMul π` along `(x, a) ↦ x + s a`. -/
def globalExtMulOfCrossed [IsFourAlgebra A] (π : E →ₗ[R] A) (s : A →ₗ[R] E)
    (hs : ∀ a : A, π (s a) = a) (c : crossedSystems R A (LinearMap.ker π)) :
    GlobalExtMul π where
  mulE := crossedMulOfSection π s hs c
  isFourAlgMul := by
    have hCP : IsFourAlgebra (CrossedProduct c.1.1 c.1.2.1 c.1.2.2) :=
      ((mem_crossedSystems_iff R A (LinearMap.ker π) c.1).mp c.2).isFourAlgebra_crossedProduct
    exact (isFourAlgebra_bilinAlg_iff _).mp
      ((isFourAlgebra_congr (crossedProductEquivMul π s hs c)).mp hCP)
  map_mul x y := by
    change π (sectionLinearEquiv π s hs c _) = π x * π y; rw [pi_sectionLinearEquiv]; rfl

private def crossedProductEquivGlobalExt [IsFourAlgebra A] (π : E →ₗ[R] A) (s : A →ₗ[R] E)
    (hs : ∀ a : A, π (s a) = a) (c : crossedSystems R A (LinearMap.ker π)) :
    CrossedProduct c.1.1 c.1.2.1 c.1.2.2 ≃ₙₐ[R]
      LinearMap.BilinAlg (globalExtMulOfCrossed π s hs c).mulE :=
  crossedProductEquivMul π s hs c
private theorem crossedProductEquivGlobalExt_symm_ker [IsFourAlgebra A] (π : E →ₗ[R] A)
    (s : A →ₗ[R] E) (hs : ∀ a : A, π (s a) = a) (c : crossedSystems R A (LinearMap.ker π))
    {x : E} (hx : x ∈ LinearMap.ker π) :
    (crossedProductEquivGlobalExt π s hs c).symm ⟨x⟩ = ⟨⟨x, hx⟩, 0⟩ := by
  have hπx : π x = 0 := hx; change (sectionLinearEquiv π s hs c).symm x = ⟨⟨x, hx⟩, 0⟩
  ext <;> [change x - s (π x) = x; change π x = 0] <;> simp [hπx]
private theorem pi_crossedProductEquivGlobalExt [IsFourAlgebra A] (π : E →ₗ[R] A)
    (s : A →ₗ[R] E) (hs : ∀ a : A, π (s a) = a) (c : crossedSystems R A (LinearMap.ker π))
    (u : CrossedProduct c.1.1 c.1.2.1 c.1.2.2) :
    π (crossedProductEquivGlobalExt π s hs c u).val = u.snd :=
  pi_sectionLinearEquiv π s hs c u
private theorem crossedProductEquivGlobalExt_symm_snd [IsFourAlgebra A] (π : E →ₗ[R] A)
    (s : A →ₗ[R] E) (hs : ∀ a : A, π (s a) = a) (c : crossedSystems R A (LinearMap.ker π))
    (x : LinearMap.BilinAlg (globalExtMulOfCrossed π s hs c).mulE) :
    ((crossedProductEquivGlobalExt π s hs c).symm x).snd = π x.val := rfl

end ForwardSection

section ClassificationEquiv

variable {R E A : Type*} [CommRing R] [AddCommGroup E] [Module R E]
  [NonUnitalNonAssocRing A] [Module R A]

private def liftSection (π : E →ₗ[R] A) (s : A →ₗ[R] E) (m : GlobalExtMul π) :
    A →ₗ[R] LinearMap.BilinAlg m.mulE := (LinearMap.toBilinAlg m.mulE).toLinearMap.comp s
private theorem algHom_liftSection (π : E →ₗ[R] A) (s : A →ₗ[R] E)
    (hs : ∀ a : A, π (s a) = a) (m : GlobalExtMul π) (a : A) :
    GlobalExtMul.algHom π m (liftSection π s m a) = a := by
  simp [GlobalExtMul.algHom_apply, liftSection, LinearMap.toBilinAlg_val, hs a]

section InverseSection

variable [Invertible (2 : R)]

/-- Crossed system on `ker π` extracted from `m : GlobalExtMul π` and a linear section `s` of
`π`, transferred along `GlobalExtMul.kerEquiv π m`. -/
def crossedOfGlobalExt (π : E →ₗ[R] A) (s : A →ₗ[R] E) (hs : ∀ a : A, π (s a) = a)
    (m : GlobalExtMul π) : crossedSystems R A (LinearMap.ker π) :=
  let _ : IsFourAlgebra (LinearMap.BilinAlg m.mulE) := m.isFourAlgebra
  let s' := liftSection π s m; let hs' := algHom_liftSection π s hs m
  let π' := GlobalExtMul.algHom π m
  mapCrossedSystem (GlobalExtMul.kerEquiv π m)
    ⟨(actOfSection π' s', fOfSection π' s' hs', mulKer π'),
      (mem_crossedSystems_iff _ _ _ _).mpr (isCrossedTriple_ofSection π' s' hs')⟩

private def sectionEquivGlobalExt (π : E →ₗ[R] A) (s : A →ₗ[R] E)
    (hs : ∀ a : A, π (s a) = a) (m : GlobalExtMul π) :
    CrossedProduct (crossedOfGlobalExt π s hs m).1.1 (crossedOfGlobalExt π s hs m).1.2.1
        (crossedOfGlobalExt π s hs m).1.2.2 ≃ₙₐ[R] LinearMap.BilinAlg m.mulE :=
  let _ : IsFourAlgebra (LinearMap.BilinAlg m.mulE) := m.isFourAlgebra
  let s' := liftSection π s m; let hs' := algHom_liftSection π s hs m
  let π' := GlobalExtMul.algHom π m
  (mapCrossedEquiv (GlobalExtMul.kerEquiv π m)
    (actOfSection π' s') (fOfSection π' s' hs') (mulKer π')).symm.trans (sectionEquiv π' s' hs')
private theorem sectionEquivGlobalExt_apply_val (π : E →ₗ[R] A) (s : A →ₗ[R] E)
    (hs : ∀ a : A, π (s a) = a) (m : GlobalExtMul π)
    (u : CrossedProduct (crossedOfGlobalExt π s hs m).1.1
      (crossedOfGlobalExt π s hs m).1.2.1 (crossedOfGlobalExt π s hs m).1.2.2) :
    (sectionEquivGlobalExt π s hs m u).val = u.fst.1 + s u.snd := by
  let _ : IsFourAlgebra (LinearMap.BilinAlg m.mulE) := m.isFourAlgebra
  change (sectionEquiv (GlobalExtMul.algHom π m) (liftSection π s m)
    (algHom_liftSection π s hs m) ((mapCrossedEquiv _ _ _ _).symm u)).val = u.fst.1 + s u.snd
  rw [sectionEquiv_apply]; exact congrArg₂ (· + ·) rfl (LinearMap.toBilinAlg_val (s u.snd))
private theorem sectionEquivGlobalExt_inl (π : E →ₗ[R] A) (s : A →ₗ[R] E)
    (hs : ∀ a : A, π (s a) = a) (m : GlobalExtMul π) (x : LinearMap.ker π) :
    sectionEquivGlobalExt π s hs m ⟨x, 0⟩ = ⟨x.1⟩ :=
  LinearMap.BilinAlg.ext (by rw [sectionEquivGlobalExt_apply_val]; simp)
private theorem pi_sectionEquivGlobalExt (π : E →ₗ[R] A) (s : A →ₗ[R] E)
    (hs : ∀ a : A, π (s a) = a) (m : GlobalExtMul π)
    (u : CrossedProduct (crossedOfGlobalExt π s hs m).1.1
      (crossedOfGlobalExt π s hs m).1.2.1 (crossedOfGlobalExt π s hs m).1.2.2) :
    π (sectionEquivGlobalExt π s hs m u).val = u.snd := by
  rw [sectionEquivGlobalExt_apply_val, map_add, u.fst.2, zero_add, hs]

end InverseSection

variable [Invertible (2 : R)] [IsScalarTower R A A] [SMulCommClass R A A] [IsFourAlgebra A]

/-- The main classification bijection (`\thlabel{main1222}`, `\eqlabel{thprinc}`):
`GH²(A, ker π) ≃ Gext(A, E)` via any linear section `s` of `π`. -/
def globalH2EquivGext (π : E →ₗ[R] A) (s : A →ₗ[R] E) (hs : ∀ a : A, π (s a) = a) :
    GlobalH2 R A (LinearMap.ker π) ≃ Gext π where
  toFun := Quotient.lift
    (fun c ↦ Quotient.mk (globalExtSetoid π) (globalExtMulOfCrossed π s hs c))
    fun c₁ c₂ h ↦ (gext_mk_eq_iff _ _).mpr <| by
      obtain ⟨φ, hstab, hcostab⟩ :=
        (isCohomologous_iff_exists_stabilizing_costabilizing_algEquiv c₁ c₂).mp h
      refine ⟨(crossedProductEquivGlobalExt π s hs c₁).symm.trans
        (φ.trans (crossedProductEquivGlobalExt π s hs c₂)), fun x hx ↦ ?_, fun x ↦ ?_⟩
      · rw [NonUnitalAlgEquiv.trans_apply, NonUnitalAlgEquiv.trans_apply,
          crossedProductEquivGlobalExt_symm_ker π s hs c₁ hx, hstab ⟨x, hx⟩]
        change x + s 0 = x; simp
      · rw [NonUnitalAlgEquiv.trans_apply, NonUnitalAlgEquiv.trans_apply,
          pi_crossedProductEquivGlobalExt, hcostab, crossedProductEquivGlobalExt_symm_snd]
  invFun := Quotient.lift
    (fun m ↦ Quotient.mk (crossedSystemsSetoid R A (LinearMap.ker π))
      (crossedOfGlobalExt π s hs m))
    fun m₁ m₂ h ↦ (globalH2_mk_eq_iff _ _).mpr <| by
      obtain ⟨φ, hstab, hcostab⟩ := h
      let Φ₁ := sectionEquivGlobalExt π s hs m₁; let Φ₂ := sectionEquivGlobalExt π s hs m₂
      refine (isCohomologous_iff_exists_stabilizing_costabilizing_algEquiv _ _).mpr
        ⟨Φ₁.trans (φ.trans Φ₂.symm), fun x ↦ ?_, fun u ↦ ?_⟩
      · have hφ : φ ⟨x.1⟩ = ⟨x.1⟩ := LinearMap.BilinAlg.ext (hstab x.1 x.2)
        rw [NonUnitalAlgEquiv.trans_apply, NonUnitalAlgEquiv.trans_apply,
          sectionEquivGlobalExt_inl, hφ]
        exact Φ₂.symm_apply_eq.mpr (sectionEquivGlobalExt_inl π s hs m₂ x).symm
      · rw [NonUnitalAlgEquiv.trans_apply, NonUnitalAlgEquiv.trans_apply,
          ← pi_sectionEquivGlobalExt π s hs m₂ _, Φ₂.apply_symm_apply, hcostab,
          pi_sectionEquivGlobalExt]
  left_inv := Quotient.ind fun c ↦ (globalH2_mk_eq_iff _ _).mpr <| by
    refine (isCohomologous_iff_exists_stabilizing_costabilizing_algEquiv _ _).mpr
      ⟨(sectionEquivGlobalExt π s hs (globalExtMulOfCrossed π s hs c)).trans
        (crossedProductEquivGlobalExt π s hs c).symm, fun x ↦ ?_, fun u ↦ ?_⟩
    · rw [NonUnitalAlgEquiv.trans_apply, sectionEquivGlobalExt_inl]
      exact crossedProductEquivGlobalExt_symm_ker π s hs c x.2
    · rw [NonUnitalAlgEquiv.trans_apply, crossedProductEquivGlobalExt_symm_snd]
      exact pi_sectionEquivGlobalExt _ _ _ _ u
  right_inv := Quotient.ind fun m ↦ (gext_mk_eq_iff _ _).mpr <| by
    let c := crossedOfGlobalExt π s hs m
    refine ⟨(crossedProductEquivGlobalExt π s hs c).symm.trans (sectionEquivGlobalExt π s hs m),
      fun x hx ↦ ?_, fun x ↦ ?_⟩
    · rw [NonUnitalAlgEquiv.trans_apply, crossedProductEquivGlobalExt_symm_ker π s hs c hx,
        sectionEquivGlobalExt_inl]
    · rw [NonUnitalAlgEquiv.trans_apply, pi_sectionEquivGlobalExt,
        crossedProductEquivGlobalExt_symm_snd]

@[simp, grind =] theorem globalH2EquivGext_apply (π : E →ₗ[R] A) (s : A →ₗ[R] E)
    (hs : ∀ a : A, π (s a) = a) (c : crossedSystems R A (LinearMap.ker π)) :
    globalH2EquivGext π s hs (Quotient.mk (crossedSystemsSetoid R A (LinearMap.ker π)) c) =
      Quotient.mk (globalExtSetoid π) (globalExtMulOfCrossed π s hs c) := by rfl
@[simp, grind =] theorem globalH2EquivGext_symm_apply (π : E →ₗ[R] A) (s : A →ₗ[R] E)
    (hs : ∀ a : A, π (s a) = a) (m : GlobalExtMul π) :
    (globalH2EquivGext π s hs).symm (Quotient.mk (globalExtSetoid π) m) =
      Quotient.mk (crossedSystemsSetoid R A (LinearMap.ker π))
        (crossedOfGlobalExt π s hs m) := by rfl

/-- The bijection `globalH2EquivGext π s hs` is independent of the linear section `s` of `π`. -/
theorem globalH2EquivGext_independent_of_section (π : E →ₗ[R] A) (s₁ s₂ : A →ₗ[R] E)
    (hs₁ : ∀ a : A, π (s₁ a) = a) (hs₂ : ∀ a : A, π (s₂ a) = a) :
    globalH2EquivGext π s₁ hs₁ = globalH2EquivGext π s₂ hs₂ := by
  ext q; refine Quotient.inductionOn q fun c ↦ (gext_mk_eq_iff _ _).mpr ?_
  refine ⟨(crossedProductEquivGlobalExt π s₁ hs₁ c).symm.trans
    (crossedProductEquivGlobalExt π s₂ hs₂ c), fun x hx ↦ ?_, fun x ↦ ?_⟩
  · rw [NonUnitalAlgEquiv.trans_apply, crossedProductEquivGlobalExt_symm_ker π s₁ hs₁ c hx]
    change x + s₂ 0 = x; simp
  · rw [NonUnitalAlgEquiv.trans_apply, pi_crossedProductEquivGlobalExt,
      crossedProductEquivGlobalExt_symm_snd]

end ClassificationEquiv

section SurjectiveCase

variable {k E A : Type*} [Field k] [Invertible (2 : k)] [AddCommGroup E] [Module k E]
  [NonUnitalNonAssocRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
  [IsFourAlgebra A]

/-- Canonical classification bijection `\mathbb{GH}^2(A, \ker \pi) \simeq \mathrm{Gext}(A, E)`
for any surjective linear map `π : E →ₗ[k] A` over a field `k` with `2` invertible
(`\thlabel{main1222}`, `\eqlabel{thprinc}`). -/
noncomputable def globalH2EquivGextOfSurjective (π : E →ₗ[k] A)
    (hπ : Function.Surjective π) : GlobalH2 k A (LinearMap.ker π) ≃ Gext π :=
  let h := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  globalH2EquivGext π (Classical.choose h) (LinearMap.congr_fun (Classical.choose_spec h))

/-- `globalH2EquivGextOfSurjective π hπ` agrees with `globalH2EquivGext π s hs` for any linear
section `s` of `π`. -/
theorem globalH2EquivGextOfSurjective_eq (π : E →ₗ[k] A) (hπ : Function.Surjective π)
    (s : A →ₗ[k] E) (hs : ∀ a : A, π (s a) = a) :
    globalH2EquivGextOfSurjective π hπ = globalH2EquivGext π s hs :=
  globalH2EquivGext_independent_of_section π _ s _ hs
/-- Evaluation formula for `globalH2EquivGextOfSurjective` using any linear section `s` of `π`. -/
theorem globalH2EquivGextOfSurjective_apply (π : E →ₗ[k] A) (hπ : Function.Surjective π)
    (s : A →ₗ[k] E) (hs : ∀ a : A, π (s a) = a) (c : crossedSystems k A (LinearMap.ker π)) :
    globalH2EquivGextOfSurjective π hπ
        (Quotient.mk (crossedSystemsSetoid k A (LinearMap.ker π)) c) =
      Quotient.mk (globalExtSetoid π) (globalExtMulOfCrossed π s hs c) :=
  (globalH2EquivGextOfSurjective_eq π hπ s hs ▸ globalH2EquivGext_apply π s hs c : _)

end SurjectiveCase

end MainClassification

/-! ### 5. Nontrivial witness over `ℚ` -/

section NontrivialWitness

private def witnessAbelianActRat : AbelianAlg ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ :=
  (LinearMap.mul ℚ ℚ).comp (toAbelianAlg ℚ ℚ).symm.toLinearMap

/-- Zero crossed system `(0, 0, 0)` on `(AbelianAlg ℚ, ℚ)`. -/
def witnessCrossedZeroRat : crossedSystems ℚ (AbelianAlg ℚ) ℚ :=
  ⟨(0, 0, 0), (mem_crossedSystems_iff _ _ _ _).mpr
    ((trivialExt_isCrossedTriple_iff 0).mpr ((isModule_iff _).mpr fun _ _ ↦ rfl))⟩
/-- Nonzero crossed system `(witnessAbelianActRat, 0, 0)` on `(AbelianAlg ℚ, ℚ)`. -/
def witnessCrossedNonzeroRat : crossedSystems ℚ (AbelianAlg ℚ) ℚ :=
  ⟨(witnessAbelianActRat, 0, 0), (mem_crossedSystems_iff _ _ _ _).mpr
    ((trivialExt_isCrossedTriple_iff witnessAbelianActRat).mpr ((isModule_iff _).mpr
      fun a x ↦ by rw [AbelianAlg.mul_eq_zero, map_zero, LinearMap.zero_apply]))⟩

/-- The zero and nonzero crossed systems on `(AbelianAlg ℚ, ℚ)` are not cohomologous. -/
theorem witnessCrossed_not_cohomologous_rat :
    ¬ IsCohomologous witnessCrossedNonzeroRat witnessCrossedZeroRat := by
  intro h; obtain ⟨_, _, hcomp2, _⟩ := (isCohomologous_iff _ _).mp h
  have h1 := hcomp2 (toAbelianAlg ℚ ℚ 1) 1
  simp only [witnessCrossedNonzeroRat, witnessCrossedZeroRat, LinearMap.zero_apply, add_zero] at h1
  change (LinearMap.mul ℚ ℚ ((toAbelianAlg ℚ ℚ).symm (toAbelianAlg ℚ ℚ 1))) 1 = 0 at h1
  rw [LinearEquiv.symm_apply_apply, LinearMap.mul_apply', mul_one] at h1; norm_num at h1

/-- `GlobalH2 ℚ (AbelianAlg ℚ) ℚ` has at least two distinct cohomology classes. -/
theorem nontrivial_globalH2_rat : Nontrivial (GlobalH2 ℚ (AbelianAlg ℚ) ℚ) :=
  ⟨⟨_, _, (ne_eq _ _).symm ▸ (globalH2_mk_eq_iff _ _).not.mpr witnessCrossed_not_cohomologous_rat⟩⟩

/-- Canonical second-coordinate projection `(ℚ × ℚ) →ₗ[ℚ] AbelianAlg ℚ`. -/
def witnessRatProj : (ℚ × ℚ) →ₗ[ℚ] AbelianAlg ℚ :=
  (toAbelianAlg ℚ ℚ).toLinearMap.comp (LinearMap.snd ℚ ℚ ℚ)
/-- Linear section `AbelianAlg ℚ →ₗ[ℚ] (ℚ × ℚ)` sending `a ↦ (0, a)`. -/
def witnessRatSec : AbelianAlg ℚ →ₗ[ℚ] (ℚ × ℚ) :=
  (LinearMap.inr ℚ ℚ ℚ).comp (toAbelianAlg ℚ ℚ).symm.toLinearMap
private theorem witnessRatProj_witnessRatSec (a : AbelianAlg ℚ) :
    witnessRatProj (witnessRatSec a) = a := (toAbelianAlg ℚ ℚ).apply_symm_apply a
private def witnessRatKerEquiv : ℚ ≃ₗ[ℚ] LinearMap.ker witnessRatProj where
  toFun x := ⟨(x, 0), by change toAbelianAlg ℚ ℚ 0 = (0 : AbelianAlg ℚ); rw [map_zero]⟩
  invFun p := p.1.1; left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl ((toAbelianAlg ℚ ℚ).injective
    ((p.2 : toAbelianAlg ℚ ℚ p.1.2 = 0).trans (map_zero _).symm)).symm)
  map_add' _ _ := Subtype.ext (Prod.ext rfl (add_zero _).symm)
  map_smul' _ _ := Subtype.ext (Prod.ext rfl (smul_zero _).symm)

/-- Zero global extension class in `Gext witnessRatProj` (the abelian `2`-dimensional algebra). -/
def witnessGextZeroRat : Gext witnessRatProj :=
  globalH2EquivGext witnessRatProj witnessRatSec witnessRatProj_witnessRatSec
    (Quotient.mk _ (mapCrossedSystem witnessRatKerEquiv witnessCrossedZeroRat))
/-- Nonzero global extension class in `Gext witnessRatProj` (`(x, a) * (y, b) = (ay + bx, 0)`). -/
def witnessGextNonzeroRat : Gext witnessRatProj :=
  globalH2EquivGext witnessRatProj witnessRatSec witnessRatProj_witnessRatSec
    (Quotient.mk _ (mapCrossedSystem witnessRatKerEquiv witnessCrossedNonzeroRat))

/-- `Gext witnessRatProj` has at least two distinct global extension classes. -/
theorem nontrivial_gext_rat : Nontrivial (Gext witnessRatProj) := by
  refine ⟨⟨witnessGextNonzeroRat, witnessGextZeroRat, fun h ↦ ?_⟩⟩
  have h1 := (globalH2EquivGext witnessRatProj witnessRatSec
    witnessRatProj_witnessRatSec).injective h
  exact witnessCrossed_not_cohomologous_rat
    (isCohomologous_of_mapCrossedSystem witnessRatKerEquiv ((globalH2_mk_eq_iff _ _).mp h1))

end NontrivialWitness

end Papers.arxiv_2204_09474
