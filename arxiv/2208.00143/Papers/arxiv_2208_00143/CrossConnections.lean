module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. A. Azeef Muhammed, C. S. Preenu,
   "Cross-connections in Clifford semigroups", arXiv:2208.00143,
   https://arxiv.org/abs/2208.00143. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.Brandt
public import PaperLib.GroupTheory.Semigroup.CrossConnection
public import PaperLib.GroupTheory.Semigroup.MunnSemilattice
public import Papers.arxiv_2208_00143.CliffordCones


/-!
# Cross-Connections in Clifford Semigroups and Semilattices

Formalizes the remainder of Section 2 (from the characterization of normal duals onward) and
Section 3 of P. A. Azeef Muhammed and C. S. Preenu, *Cross-connections in Clifford semigroups*
(`arXiv:2208.00143`), together with concrete `[Nontrivial]` non-vacuity and separation witnesses,
under standard Lean axioms:

1. **Opposite Clifford semigroups and the normal dual of $\mathbb{L}(S)$**:
   `isCliffordSemigroup_mulOpposite`, `normalDualLeftIdealCatNormalCatIsoRight`, and
   `normalDualLeftIdealCatNormalCatIsoRight_inverse`, establishing
   $N^*\mathbb{L}(S) \cong \mathbb{R}(S)$ with inverse $\Gamma$.
2. **Dual principal cones, $\widehat{\mathbb{R}(S)}$, and the normal dual of $\mathbb{R}(S)$**:
   `principalRightCone_eq_iff`, `exists_principalRightCone_eq`,
   `principalRightConeHom_injective`, `principalRightConeHom_bijective`,
   `cliffordPrincipalRightConeAntiEquiv`, `coneRightIdealCatAntiEquiv`,
   `cliffordPrincipalRightConeEquiv`, `cliffordPrincipalRightConeEquiv_mul`,
   `normalDualRightIdealCatNormalCatIsoLeft`, and
   `normalDualRightIdealCatNormalCatIsoLeft_inverse`, proving that $\widehat{\mathbb{R}(S)}$ is
   anti-isomorphic to $S$ and $N^*\mathbb{R}(S) \cong \mathbb{L}(S)$ with inverse $\Delta$.
3. **Degeneration of cross-connections in Clifford semigroups**:
   `clifford_gammaNormalCatIso`, `clifford_deltaNormalCatIso`,
   `clifford_gammaFunctor_isEquivalence`, and `clifford_deltaFunctor_isEquivalence`, showing that
   $\Gamma : \mathbb{R}(S) \to N^*\mathbb{L}(S)$ and $\Delta : \mathbb{L}(S) \to N^*\mathbb{R}(S)$
   are normal-category isomorphisms (and categorical equivalences).
4. **Specialization to semilattices**:
   - On `Semigroup.InfSemigroup Y` for `[SemilatticeInf Y]`: `semilattice_isCliffordSemigroup`,
     `semilattice_principalConeMulEquiv`, `semilattice_coneLeftIdealCatMulEquiv`,
     `semilattice_normalDualLeftIdealCatNormalCatIsoRight`,
     `semilattice_normalDualRightIdealCatNormalCatIsoLeft`, `semilattice_gammaNormalCatIso`, and
     `semilattice_deltaNormalCatIso`.
   - On any all-idempotent `[InverseSemigroup S]`:
     `isCliffordSemigroup_of_forall_isIdempotentElem`, `allIdempotent_principalConeMulEquiv`,
     `allIdempotent_normalDualLeftIdealCatNormalCatIsoRight`,
     `allIdempotent_normalDualRightIdealCatNormalCatIsoLeft`, `allIdempotent_gammaNormalCatIso`,
     and `allIdempotent_deltaNormalCatIso`.
   - On any idempotent `[CommSemigroup S]`: `commIdem_exists_clifford`.
5. **Non-vacuity and sharpness witnesses**:
   `nonMonoid_nonComm_clifford_witness` (a nontrivial non-commutative non-monoid Clifford semigroup
   over $\mathbb{N}$ with fiber $S_3$), `semilattice_nonMonoid_witness` (`InfSemigroup ℕ`), and
   `brandt_nonClifford_witness` (`BrandtSemigroup (Multiplicative ℤ) (Fin 2)` failing the Clifford
   property and possessing distinct isomorphic objects in $\mathbb{L}(S)$).

## Main declarations

- `Papers.arxiv_2208_00143.isCliffordSemigroup_mulOpposite`,
  `Papers.arxiv_2208_00143.normalDualLeftIdealCatNormalCatIsoRight`,
  `Papers.arxiv_2208_00143.normalDualLeftIdealCatNormalCatIsoRight_inverse`.
- `Papers.arxiv_2208_00143.principalRightCone_eq_iff`,
  `Papers.arxiv_2208_00143.exists_principalRightCone_eq`,
  `Papers.arxiv_2208_00143.principalRightConeHom_injective`,
  `Papers.arxiv_2208_00143.principalRightConeHom_bijective`,
  `Papers.arxiv_2208_00143.cliffordPrincipalRightConeAntiEquiv`,
  `Papers.arxiv_2208_00143.coneRightIdealCatAntiEquiv`,
  `Papers.arxiv_2208_00143.cliffordPrincipalRightConeEquiv`,
  `Papers.arxiv_2208_00143.cliffordPrincipalRightConeEquiv_mul`,
  `Papers.arxiv_2208_00143.normalDualRightIdealCatNormalCatIsoLeft`,
  `Papers.arxiv_2208_00143.normalDualRightIdealCatNormalCatIsoLeft_inverse`.
- `Papers.arxiv_2208_00143.clifford_gammaNormalCatIso`,
  `Papers.arxiv_2208_00143.clifford_deltaNormalCatIso`,
  `Papers.arxiv_2208_00143.clifford_gammaFunctor_isEquivalence`,
  `Papers.arxiv_2208_00143.clifford_deltaFunctor_isEquivalence`.
- `Papers.arxiv_2208_00143.semilattice_isCliffordSemigroup`,
  `Papers.arxiv_2208_00143.semilattice_principalConeMulEquiv`,
  `Papers.arxiv_2208_00143.semilattice_coneLeftIdealCatMulEquiv`,
  `Papers.arxiv_2208_00143.semilattice_normalDualLeftIdealCatNormalCatIsoRight`,
  `Papers.arxiv_2208_00143.semilattice_normalDualRightIdealCatNormalCatIsoLeft`,
  `Papers.arxiv_2208_00143.semilattice_gammaNormalCatIso`,
  `Papers.arxiv_2208_00143.semilattice_deltaNormalCatIso`,
  `Papers.arxiv_2208_00143.isCliffordSemigroup_of_forall_isIdempotentElem`,
  `Papers.arxiv_2208_00143.allIdempotent_principalConeMulEquiv`,
  `Papers.arxiv_2208_00143.allIdempotent_normalDualLeftIdealCatNormalCatIsoRight`,
  `Papers.arxiv_2208_00143.allIdempotent_normalDualRightIdealCatNormalCatIsoLeft`,
  `Papers.arxiv_2208_00143.allIdempotent_gammaNormalCatIso`,
  `Papers.arxiv_2208_00143.allIdempotent_deltaNormalCatIso`,
  `Papers.arxiv_2208_00143.commIdem_exists_clifford`.
- `Papers.arxiv_2208_00143.nonMonoid_nonComm_clifford_witness`,
  `Papers.arxiv_2208_00143.semilattice_nonMonoid_witness`,
  `Papers.arxiv_2208_00143.brandt_nonClifford_witness`.

## Source correspondence

- `main.tex`:
  - Section 2:
    - Theorem 2.6: `normalDualLeftIdealCatNormalCatIsoRight`,
      `normalDualLeftIdealCatNormalCatIsoRight_inverse`,
      `normalDualLeftIdealCatNormalCatIsoRight_functor`.
    - Theorem 2.7: `isCliffordSemigroup_mulOpposite`, `principalRightCone_eq_iff`,
      `exists_principalRightCone_eq`, `principalRightConeHom_injective`,
      `principalRightConeHom_bijective`, `cliffordPrincipalRightConeAntiEquiv`,
      `coneRightIdealCatAntiEquiv`, `cliffordPrincipalRightConeEquiv`,
      `cliffordPrincipalRightConeEquiv_mul`, `normalDualRightIdealCatNormalCatIsoLeft`,
      `normalDualRightIdealCatNormalCatIsoLeft_inverse`.
    - Cross-connection degeneration remark: `clifford_gammaNormalCatIso`,
      `clifford_deltaNormalCatIso`, `clifford_gammaFunctor_isEquivalence`,
      `clifford_deltaFunctor_isEquivalence`.
  - Section 3 (Cross-connections of a semilattice):
    - Theorem 3.1: `semilattice_isCliffordSemigroup`, `semilattice_principalConeMulEquiv`,
      `semilattice_coneLeftIdealCatMulEquiv`, `allIdempotent_principalConeMulEquiv`,
      `commIdem_exists_clifford`.
    - Theorem 3.2: `semilattice_normalDualLeftIdealCatNormalCatIsoRight`,
      `semilattice_normalDualRightIdealCatNormalCatIsoLeft`,
      `allIdempotent_normalDualLeftIdealCatNormalCatIsoRight`,
      `allIdempotent_normalDualRightIdealCatNormalCatIsoLeft`.
    - Semilattice degeneration remark: `semilattice_gammaNormalCatIso`,
      `semilattice_deltaNormalCatIso`, `allIdempotent_gammaNormalCatIso`,
      `allIdempotent_deltaNormalCatIso`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_00143

open CategoryTheory

universe u u₁ u₂ v₁ v₂

/-! ### 1. Opposite Clifford Semigroups and the Normal Dual of $\mathbb{L}(S)$ -/

section NormalDualLeft

variable {S : Type u} [InverseSemigroup S]

/-- The opposite semigroup $S^{\mathrm{op}}$ of a Clifford semigroup $S$ is again a Clifford
semigroup. -/
theorem isCliffordSemigroup_mulOpposite (hC : Semigroup.IsCliffordSemigroup S) :
    Semigroup.IsCliffordSemigroup Sᵐᵒᵖ := by
  rw [Semigroup.isCliffordSemigroup_iff]
  intro e he x
  have he_unop : IsIdempotentElem e.unop :=
    InverseSemigroup.mem_idempotents_iff_isIdempotentElem.mp
      (InverseSemigroup.mem_idempotents_unop_iff.mpr
        (InverseSemigroup.mem_idempotents_iff_isIdempotentElem.mpr he))
  apply MulOpposite.unop_injective
  rw [MulOpposite.unop_mul, MulOpposite.unop_mul]
  exact ((Semigroup.isCliffordSemigroup_iff.mp hC) e.unop he_unop x.unop).symm

/-- For a Clifford semigroup $S$, the normal dual category $N^*\mathbb{L}(S)$ is isomorphic as a
normal category to $\mathbb{R}(S)$. -/
noncomputable def normalDualLeftIdealCatNormalCatIsoRight
    (hC : Semigroup.IsCliffordSemigroup S) :
    Semigroup.NormalCatIso (Semigroup.NormalDual (Semigroup.LeftIdealCat S))
      (Semigroup.RightIdealCat S) :=
  (Semigroup.gammaNormalCatIsoOfBijective S (principalConeHom_bijective hC)).symm

/-- The inverse functor of `normalDualLeftIdealCatNormalCatIsoRight hC` is Nambooripad's
cross-connection functor $\Gamma : \mathbb{R}(S) \to N^*\mathbb{L}(S)$. -/
@[simp]
theorem normalDualLeftIdealCatNormalCatIsoRight_inverse
    (hC : Semigroup.IsCliffordSemigroup S) :
    (normalDualLeftIdealCatNormalCatIsoRight hC).inverse = Semigroup.gammaFunctor S :=
  Semigroup.gammaNormalCatIsoOfBijective_functor S (principalConeHom_bijective hC)

/-- The forward functor of `normalDualLeftIdealCatNormalCatIsoRight hC` factors through
$N^*\mathbb{L}(S) \cong \mathbb{R}(\widehat{\mathbb{L}(S)})$ and
$\mathbb{R}(\widehat{\mathbb{L}(S)}) \cong \mathbb{R}(S)$. -/
theorem normalDualLeftIdealCatNormalCatIsoRight_functor
    (hC : Semigroup.IsCliffordSemigroup S) :
    (normalDualLeftIdealCatNormalCatIsoRight hC).functor =
      ((Semigroup.normalDualRightIdealCatNormalCatIso (Semigroup.LeftIdealCat S)).trans
        (Semigroup.RightIdealCat.mapNormalCatIso (coneLeftIdealCatMulEquiv hC))).functor :=
  rfl

end NormalDualLeft

/-! ### 2. Dual Principal Cones and the Normal Dual of $\mathbb{R}(S)$ -/

section NormalDualRight

private lemma principalRightCone_eq_mapCone {S : Type u} [Semigroup S]
    [Semigroup.IsRegularSemigroup S] (a : S) :
    Semigroup.principalRightCone a =
      (Semigroup.leftIdealCatOpNormalCatIsoRight S).mapCone
        (Semigroup.principalCone (MulOpposite.op a)) :=
  rfl

variable {S : Type u} [InverseSemigroup S]

/-- In a Clifford semigroup $S$, two dual principal cones $\lambda^a$ and $\lambda^b$ coincide if
and only if $a = b$. -/
theorem principalRightCone_eq_iff (hC : Semigroup.IsCliffordSemigroup S) :
    ∀ a b : S, Semigroup.principalRightCone a = Semigroup.principalRightCone b ↔ a = b := by
  intro a b
  let e := (Semigroup.leftIdealCatOpNormalCatIsoRight S).coneMulEquiv
  have ha : Semigroup.principalRightCone a = e (Semigroup.principalCone (MulOpposite.op a)) :=
    (Semigroup.NormalCatIso.coneMulEquiv_apply _ _).trans (principalRightCone_eq_mapCone a).symm
  have hb : Semigroup.principalRightCone b = e (Semigroup.principalCone (MulOpposite.op b)) :=
    (Semigroup.NormalCatIso.coneMulEquiv_apply _ _).trans (principalRightCone_eq_mapCone b).symm
  rw [ha, hb, e.apply_eq_iff_eq, principalCone_eq_iff (isCliffordSemigroup_mulOpposite hC),
    MulOpposite.op_inj]

/-- In a Clifford semigroup $S$, every normal cone in $\mathbb{R}(S)$ is a dual principal cone
$\lambda^a$. -/
theorem exists_principalRightCone_eq (hC : Semigroup.IsCliffordSemigroup S) :
    ∀ γ : Semigroup.Cone (Semigroup.RightIdealCat S),
      ∃ a : S, γ = Semigroup.principalRightCone a := by
  intro γ
  let e := (Semigroup.leftIdealCatOpNormalCatIsoRight S).coneMulEquiv
  obtain ⟨u, hu⟩ := exists_principalCone_eq (isCliffordSemigroup_mulOpposite hC) (e.symm γ)
  refine ⟨u.unop, ?_⟩
  have hγ : γ = e (Semigroup.principalCone (MulOpposite.op u.unop)) := by
    rw [MulOpposite.op_unop, ← hu, e.apply_symm_apply]
  exact hγ.trans
    ((Semigroup.NormalCatIso.coneMulEquiv_apply _ _).trans
      (principalRightCone_eq_mapCone u.unop).symm)

/-- In a Clifford semigroup $S$, the dual principal cone homomorphism
$\bar{\lambda} : S \to_{\mathrm{n}*} \widehat{\mathbb{R}(S)}^{\mathrm{op}}$ is injective. -/
theorem principalRightConeHom_injective (hC : Semigroup.IsCliffordSemigroup S) :
    Function.Injective (Semigroup.principalRightConeHom (S := S)) := by
  intro a b hab
  simp only [Semigroup.principalRightConeHom_apply, MulOpposite.op_inj] at hab
  exact (principalRightCone_eq_iff hC a b).mp hab

/-- In a Clifford semigroup $S$, the dual principal cone homomorphism
$\bar{\lambda} : S \to_{\mathrm{n}*} \widehat{\mathbb{R}(S)}^{\mathrm{op}}$ is bijective. -/
theorem principalRightConeHom_bijective (hC : Semigroup.IsCliffordSemigroup S) :
    Function.Bijective (Semigroup.principalRightConeHom (S := S)) :=
  ⟨principalRightConeHom_injective hC, fun γ ↦ by
    obtain ⟨γ₀, rfl⟩ := MulOpposite.op_surjective γ
    obtain ⟨a, ha⟩ := exists_principalRightCone_eq hC γ₀
    exact ⟨a, (Semigroup.principalRightConeHom_apply a).trans (congrArg MulOpposite.op ha.symm)⟩⟩

/-- In a Clifford semigroup $S$, the dual principal cone homomorphism induces a semigroup
isomorphism $S \simeq^* \widehat{\mathbb{R}(S)}^{\mathrm{op}}$. -/
noncomputable def cliffordPrincipalRightConeAntiEquiv
    (hC : Semigroup.IsCliffordSemigroup S) :
    S ≃* (Semigroup.Cone (Semigroup.RightIdealCat S))ᵐᵒᵖ :=
  MulEquiv.ofBijective (Semigroup.principalRightConeHom (S := S))
    (principalRightConeHom_bijective hC)

/-- Evaluation of `cliffordPrincipalRightConeAntiEquiv` recovers `MulOpposite.op (principalRightCone
a)`. -/
@[simp]
theorem cliffordPrincipalRightConeAntiEquiv_apply
    (hC : Semigroup.IsCliffordSemigroup S) (a : S) :
    cliffordPrincipalRightConeAntiEquiv hC a =
      MulOpposite.op (Semigroup.principalRightCone a) := by
  change Semigroup.principalRightConeHom a = MulOpposite.op (Semigroup.principalRightCone a)
  exact Semigroup.principalRightConeHom_apply a

/-- Semigroup isomorphism $\widehat{\mathbb{R}(S)}^{\mathrm{op}} \simeq^* S$ from the opposite
cone semigroup of $\mathbb{R}(S)$ back to the Clifford semigroup $S$. -/
noncomputable def coneRightIdealCatAntiEquiv
    (hC : Semigroup.IsCliffordSemigroup S) :
    (Semigroup.Cone (Semigroup.RightIdealCat S))ᵐᵒᵖ ≃* S :=
  (cliffordPrincipalRightConeAntiEquiv hC).symm

/-- Inverse evaluation of `coneRightIdealCatAntiEquiv` on `MulOpposite.op (principalRightCone a)`.
-/
@[simp]
theorem coneRightIdealCatAntiEquiv_op_principalRightCone
    (hC : Semigroup.IsCliffordSemigroup S) (a : S) :
    coneRightIdealCatAntiEquiv hC (MulOpposite.op (Semigroup.principalRightCone a)) = a := by
  rw [← cliffordPrincipalRightConeAntiEquiv_apply hC a]
  exact (cliffordPrincipalRightConeAntiEquiv hC).symm_apply_apply a

/-- Reconstructing an opposite dual cone from its image under `coneRightIdealCatAntiEquiv`. -/
@[simp]
theorem op_principalRightCone_coneRightIdealCatAntiEquiv
    (hC : Semigroup.IsCliffordSemigroup S)
    (γ : (Semigroup.Cone (Semigroup.RightIdealCat S))ᵐᵒᵖ) :
    MulOpposite.op (Semigroup.principalRightCone (coneRightIdealCatAntiEquiv hC γ)) = γ := by
  rw [← cliffordPrincipalRightConeAntiEquiv_apply hC]
  exact (cliffordPrincipalRightConeAntiEquiv hC).apply_symm_apply γ

/-- Explicit anti-isomorphism bijection $S \simeq \widehat{\mathbb{R}(S)}$ sending
$a \mapsto \lambda^a$. -/
noncomputable def cliffordPrincipalRightConeEquiv
    (hC : Semigroup.IsCliffordSemigroup S) :
    S ≃ Semigroup.Cone (Semigroup.RightIdealCat S) where
  toFun := Semigroup.principalRightCone
  invFun γ := coneRightIdealCatAntiEquiv hC (MulOpposite.op γ)
  left_inv a := coneRightIdealCatAntiEquiv_op_principalRightCone hC a
  right_inv γ := MulOpposite.op_injective
    (op_principalRightCone_coneRightIdealCatAntiEquiv hC (MulOpposite.op γ))

/-- Evaluation of `cliffordPrincipalRightConeEquiv` recovers `Semigroup.principalRightCone a`. -/
@[simp]
theorem cliffordPrincipalRightConeEquiv_apply
    (hC : Semigroup.IsCliffordSemigroup S) (a : S) :
    cliffordPrincipalRightConeEquiv hC a = Semigroup.principalRightCone a :=
  rfl

/-- Anti-multiplicativity of `cliffordPrincipalRightConeEquiv`:
$\lambda^{a b} = \lambda^b \cdot \lambda^a$. -/
theorem cliffordPrincipalRightConeEquiv_mul
    (hC : Semigroup.IsCliffordSemigroup S) (a b : S) :
    cliffordPrincipalRightConeEquiv hC (a * b) =
      cliffordPrincipalRightConeEquiv hC b * cliffordPrincipalRightConeEquiv hC a :=
  Semigroup.principalRightCone_mul a b

/-- For a Clifford semigroup $S$, the normal dual category $N^*\mathbb{R}(S)$ is isomorphic as a
normal category to $\mathbb{L}(S)$. -/
noncomputable def normalDualRightIdealCatNormalCatIsoLeft
    (hC : Semigroup.IsCliffordSemigroup S) :
    Semigroup.NormalCatIso (Semigroup.NormalDual (Semigroup.RightIdealCat S))
      (Semigroup.LeftIdealCat S) :=
  (Semigroup.deltaNormalCatIsoOfBijective S (principalRightConeHom_bijective hC)).symm

/-- The inverse functor of `normalDualRightIdealCatNormalCatIsoLeft hC` is Nambooripad's
cross-connection functor $\Delta : \mathbb{L}(S) \to N^*\mathbb{R}(S)$. -/
@[simp]
theorem normalDualRightIdealCatNormalCatIsoLeft_inverse
    (hC : Semigroup.IsCliffordSemigroup S) :
    (normalDualRightIdealCatNormalCatIsoLeft hC).inverse = Semigroup.deltaFunctor S :=
  Semigroup.deltaNormalCatIsoOfBijective_functor S (principalRightConeHom_bijective hC)

end NormalDualRight

/-! ### 3. Cross-Connection Degeneration in Clifford Semigroups -/

section CrossConnectionDegeneration

private lemma isEquivalence_of_normalCatIso {C : Type u₁} {D : Type u₂}
    [Category.{v₁} C] [Category.{v₂} D] [Semigroup.SubobjectCategory C]
    [Semigroup.SubobjectCategory D] (e : Semigroup.NormalCatIso C D) :
    e.functor.IsEquivalence := by
  refine Functor.IsEquivalence.mk' e.inverse
    (NatIso.ofComponents (fun c ↦ eqToIso (e.inv_obj_functor c).symm) fun {a b} f ↦ ?_)
    (NatIso.ofComponents (fun d ↦ eqToIso (e.functor_obj_inv d)) fun {a b} f ↦ ?_)
  · dsimp
    calc f ≫ eqToHom (e.inv_obj_functor b).symm
        = (eqToHom (e.inv_obj_functor a).symm ≫ e.inverse.map (e.functor.map f) ≫
            eqToHom (e.inv_obj_functor b)) ≫ eqToHom (e.inv_obj_functor b).symm := by
          rw [e.inv_map_functor f]
      _ = eqToHom (e.inv_obj_functor a).symm ≫ e.inverse.map (e.functor.map f) := by
          simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  · dsimp
    calc e.functor.map (e.inverse.map f) ≫ eqToHom (e.functor_obj_inv b)
        = (eqToHom (e.functor_obj_inv a) ≫ eqToHom (e.functor_obj_inv a).symm) ≫
            e.functor.map (e.inverse.map f) ≫ eqToHom (e.functor_obj_inv b) := by
          simp only [eqToHom_trans, eqToHom_refl, Category.id_comp]
      _ = eqToHom (e.functor_obj_inv a) ≫ f := by
          rw [Category.assoc, e.functor_map_inv f]

variable {S : Type u} [InverseSemigroup S]

/-- For a Clifford semigroup $S$, Nambooripad's cross-connection functor
$\Gamma : \mathbb{R}(S) \to N^*\mathbb{L}(S)$ is the forward functor of a normal-category
isomorphism. -/
noncomputable def clifford_gammaNormalCatIso (hC : Semigroup.IsCliffordSemigroup S) :
    Semigroup.NormalCatIso (Semigroup.RightIdealCat S)
      (Semigroup.NormalDual (Semigroup.LeftIdealCat S)) :=
  Semigroup.gammaNormalCatIsoOfBijective S (principalConeHom_bijective hC)

/-- The forward functor of `clifford_gammaNormalCatIso hC` is `Semigroup.gammaFunctor S`. -/
@[simp]
theorem clifford_gammaNormalCatIso_functor (hC : Semigroup.IsCliffordSemigroup S) :
    (clifford_gammaNormalCatIso hC).functor = Semigroup.gammaFunctor S :=
  Semigroup.gammaNormalCatIsoOfBijective_functor S (principalConeHom_bijective hC)

/-- For a Clifford semigroup $S$, Nambooripad's cross-connection functor
$\Delta : \mathbb{L}(S) \to N^*\mathbb{R}(S)$ is the forward functor of a normal-category
isomorphism. -/
noncomputable def clifford_deltaNormalCatIso (hC : Semigroup.IsCliffordSemigroup S) :
    Semigroup.NormalCatIso (Semigroup.LeftIdealCat S)
      (Semigroup.NormalDual (Semigroup.RightIdealCat S)) :=
  Semigroup.deltaNormalCatIsoOfBijective S (principalRightConeHom_bijective hC)

/-- The forward functor of `clifford_deltaNormalCatIso hC` is `Semigroup.deltaFunctor S`. -/
@[simp]
theorem clifford_deltaNormalCatIso_functor (hC : Semigroup.IsCliffordSemigroup S) :
    (clifford_deltaNormalCatIso hC).functor = Semigroup.deltaFunctor S :=
  Semigroup.deltaNormalCatIsoOfBijective_functor S (principalRightConeHom_bijective hC)

/-- In a Clifford semigroup $S$, `Semigroup.gammaFunctor S` is an equivalence of categories. -/
theorem clifford_gammaFunctor_isEquivalence (hC : Semigroup.IsCliffordSemigroup S) :
    (Semigroup.gammaFunctor S).IsEquivalence :=
  clifford_gammaNormalCatIso_functor hC ▸
    isEquivalence_of_normalCatIso (clifford_gammaNormalCatIso hC)

/-- In a Clifford semigroup $S$, `Semigroup.deltaFunctor S` is an equivalence of categories. -/
theorem clifford_deltaFunctor_isEquivalence (hC : Semigroup.IsCliffordSemigroup S) :
    (Semigroup.deltaFunctor S).IsEquivalence :=
  clifford_deltaNormalCatIso_functor hC ▸
    isEquivalence_of_normalCatIso (clifford_deltaNormalCatIso hC)

end CrossConnectionDegeneration

/-! ### 4. Cross-Connections of a Semilattice -/

section Semilattices

section InfSemigroupWrapper

variable {Y : Type u} [SemilatticeInf Y]

/-- Every meet-semilattice viewed as `Semigroup.InfSemigroup Y` is a Clifford semigroup. -/
theorem semilattice_isCliffordSemigroup :
    Semigroup.IsCliffordSemigroup (Semigroup.InfSemigroup Y) := by
  rw [Semigroup.isCliffordSemigroup_iff]
  intro e _ x
  exact mul_comm e x

/-- For a meet-semilattice $Y$, the semigroup of normal cones $\widehat{\mathbb{L}(Y)}$ is
isomorphic to `Semigroup.InfSemigroup Y` via $\bar{\rho}$. -/
noncomputable def semilattice_principalConeMulEquiv :
    Semigroup.InfSemigroup Y ≃*
      Semigroup.Cone (Semigroup.LeftIdealCat (Semigroup.InfSemigroup Y)) :=
  cliffordPrincipalConeMulEquiv semilattice_isCliffordSemigroup

/-- Evaluation of `semilattice_principalConeMulEquiv` recovers `Semigroup.principalCone a`. -/
@[simp]
theorem semilattice_principalConeMulEquiv_apply (a : Semigroup.InfSemigroup Y) :
    semilattice_principalConeMulEquiv a = Semigroup.principalCone a :=
  cliffordPrincipalConeMulEquiv_apply semilattice_isCliffordSemigroup a

/-- Semigroup isomorphism $\widehat{\mathbb{L}(Y)} \simeq^* Y$ for a meet-semilattice $Y$. -/
noncomputable def semilattice_coneLeftIdealCatMulEquiv :
    Semigroup.Cone (Semigroup.LeftIdealCat (Semigroup.InfSemigroup Y)) ≃*
      Semigroup.InfSemigroup Y :=
  coneLeftIdealCatMulEquiv semilattice_isCliffordSemigroup

/-- Inverse evaluation of `semilattice_coneLeftIdealCatMulEquiv` on a principal cone recovers `a`.
-/
@[simp]
theorem semilattice_coneLeftIdealCatMulEquiv_principalCone (a : Semigroup.InfSemigroup Y) :
    semilattice_coneLeftIdealCatMulEquiv (Semigroup.principalCone a) = a :=
  coneLeftIdealCatMulEquiv_principalCone semilattice_isCliffordSemigroup a

/-- For a meet-semilattice $Y$, $N^*\mathbb{L}(Y)$ is normal-category isomorphic to
$\mathbb{R}(Y)$. -/
noncomputable def semilattice_normalDualLeftIdealCatNormalCatIsoRight :
    Semigroup.NormalCatIso
      (Semigroup.NormalDual (Semigroup.LeftIdealCat (Semigroup.InfSemigroup Y)))
      (Semigroup.RightIdealCat (Semigroup.InfSemigroup Y)) :=
  normalDualLeftIdealCatNormalCatIsoRight semilattice_isCliffordSemigroup

/-- The inverse functor of `semilattice_normalDualLeftIdealCatNormalCatIsoRight` is
`Semigroup.gammaFunctor (Semigroup.InfSemigroup Y)`. -/
@[simp]
theorem semilattice_normalDualLeftIdealCatNormalCatIsoRight_inverse :
    (semilattice_normalDualLeftIdealCatNormalCatIsoRight (Y := Y)).inverse =
      Semigroup.gammaFunctor (Semigroup.InfSemigroup Y) :=
  normalDualLeftIdealCatNormalCatIsoRight_inverse semilattice_isCliffordSemigroup

/-- For a meet-semilattice $Y$, $N^*\mathbb{R}(Y)$ is normal-category isomorphic to
$\mathbb{L}(Y)$. -/
noncomputable def semilattice_normalDualRightIdealCatNormalCatIsoLeft :
    Semigroup.NormalCatIso
      (Semigroup.NormalDual (Semigroup.RightIdealCat (Semigroup.InfSemigroup Y)))
      (Semigroup.LeftIdealCat (Semigroup.InfSemigroup Y)) :=
  normalDualRightIdealCatNormalCatIsoLeft semilattice_isCliffordSemigroup

/-- The inverse functor of `semilattice_normalDualRightIdealCatNormalCatIsoLeft` is
`Semigroup.deltaFunctor (Semigroup.InfSemigroup Y)`. -/
@[simp]
theorem semilattice_normalDualRightIdealCatNormalCatIsoLeft_inverse :
    (semilattice_normalDualRightIdealCatNormalCatIsoLeft (Y := Y)).inverse =
      Semigroup.deltaFunctor (Semigroup.InfSemigroup Y) :=
  normalDualRightIdealCatNormalCatIsoLeft_inverse semilattice_isCliffordSemigroup

/-- For a meet-semilattice $Y$, $\Gamma : \mathbb{R}(Y) \to N^*\mathbb{L}(Y)$ is a normal-category
isomorphism. -/
noncomputable def semilattice_gammaNormalCatIso :
    Semigroup.NormalCatIso (Semigroup.RightIdealCat (Semigroup.InfSemigroup Y))
      (Semigroup.NormalDual (Semigroup.LeftIdealCat (Semigroup.InfSemigroup Y))) :=
  clifford_gammaNormalCatIso semilattice_isCliffordSemigroup

/-- The forward functor of `semilattice_gammaNormalCatIso` is `Semigroup.gammaFunctor`. -/
@[simp]
theorem semilattice_gammaNormalCatIso_functor :
    (semilattice_gammaNormalCatIso (Y := Y)).functor =
      Semigroup.gammaFunctor (Semigroup.InfSemigroup Y) :=
  clifford_gammaNormalCatIso_functor semilattice_isCliffordSemigroup

/-- For a meet-semilattice $Y$, $\Delta : \mathbb{L}(Y) \to N^*\mathbb{R}(Y)$ is a normal-category
isomorphism. -/
noncomputable def semilattice_deltaNormalCatIso :
    Semigroup.NormalCatIso (Semigroup.LeftIdealCat (Semigroup.InfSemigroup Y))
      (Semigroup.NormalDual (Semigroup.RightIdealCat (Semigroup.InfSemigroup Y))) :=
  clifford_deltaNormalCatIso semilattice_isCliffordSemigroup

/-- The forward functor of `semilattice_deltaNormalCatIso` is `Semigroup.deltaFunctor`. -/
@[simp]
theorem semilattice_deltaNormalCatIso_functor :
    (semilattice_deltaNormalCatIso (Y := Y)).functor =
      Semigroup.deltaFunctor (Semigroup.InfSemigroup Y) :=
  clifford_deltaNormalCatIso_functor semilattice_isCliffordSemigroup

/-- For a meet-semilattice $Y$, `Semigroup.gammaFunctor (Semigroup.InfSemigroup Y)` is an
equivalence of categories. -/
theorem semilattice_gammaFunctor_isEquivalence :
    (Semigroup.gammaFunctor (Semigroup.InfSemigroup Y)).IsEquivalence :=
  clifford_gammaFunctor_isEquivalence semilattice_isCliffordSemigroup

/-- For a meet-semilattice $Y$, `Semigroup.deltaFunctor (Semigroup.InfSemigroup Y)` is an
equivalence of categories. -/
theorem semilattice_deltaFunctor_isEquivalence :
    (Semigroup.deltaFunctor (Semigroup.InfSemigroup Y)).IsEquivalence :=
  clifford_deltaFunctor_isEquivalence semilattice_isCliffordSemigroup

end InfSemigroupWrapper

section AllIdempotentInverseSemigroup

variable {S : Type u} [InverseSemigroup S]

/-- Any inverse semigroup in which every element is idempotent (a semilattice under
`InverseSemigroup.semilatticeInfOfAllIdempotent`) is a Clifford semigroup. -/
theorem isCliffordSemigroup_of_forall_isIdempotentElem
    (hIdem : ∀ x : S, IsIdempotentElem x) :
    Semigroup.IsCliffordSemigroup S := by
  rw [Semigroup.isCliffordSemigroup_iff]
  intro e he x
  exact InverseSemigroup.comm_of_idempotent he (hIdem x)

/-- For any all-idempotent inverse semigroup $S$, $S \simeq^* \widehat{\mathbb{L}(S)}$. -/
noncomputable def allIdempotent_principalConeMulEquiv
    (hIdem : ∀ x : S, IsIdempotentElem x) :
    S ≃* Semigroup.Cone (Semigroup.LeftIdealCat S) :=
  cliffordPrincipalConeMulEquiv (isCliffordSemigroup_of_forall_isIdempotentElem hIdem)

/-- Evaluation of `allIdempotent_principalConeMulEquiv` recovers `Semigroup.principalCone a`. -/
@[simp]
theorem allIdempotent_principalConeMulEquiv_apply
    (hIdem : ∀ x : S, IsIdempotentElem x) (a : S) :
    allIdempotent_principalConeMulEquiv hIdem a = Semigroup.principalCone a :=
  cliffordPrincipalConeMulEquiv_apply (isCliffordSemigroup_of_forall_isIdempotentElem hIdem) a

/-- For any all-idempotent inverse semigroup $S$, $N^*\mathbb{L}(S) \cong \mathbb{R}(S)$. -/
noncomputable def allIdempotent_normalDualLeftIdealCatNormalCatIsoRight
    (hIdem : ∀ x : S, IsIdempotentElem x) :
    Semigroup.NormalCatIso (Semigroup.NormalDual (Semigroup.LeftIdealCat S))
      (Semigroup.RightIdealCat S) :=
  normalDualLeftIdealCatNormalCatIsoRight (isCliffordSemigroup_of_forall_isIdempotentElem hIdem)

/-- The inverse functor of `allIdempotent_normalDualLeftIdealCatNormalCatIsoRight hIdem` is
`Semigroup.gammaFunctor S`. -/
@[simp]
theorem allIdempotent_normalDualLeftIdealCatNormalCatIsoRight_inverse
    (hIdem : ∀ x : S, IsIdempotentElem x) :
    (allIdempotent_normalDualLeftIdealCatNormalCatIsoRight hIdem).inverse =
      Semigroup.gammaFunctor S :=
  normalDualLeftIdealCatNormalCatIsoRight_inverse
    (isCliffordSemigroup_of_forall_isIdempotentElem hIdem)

/-- For any all-idempotent inverse semigroup $S$, $N^*\mathbb{R}(S) \cong \mathbb{L}(S)$. -/
noncomputable def allIdempotent_normalDualRightIdealCatNormalCatIsoLeft
    (hIdem : ∀ x : S, IsIdempotentElem x) :
    Semigroup.NormalCatIso (Semigroup.NormalDual (Semigroup.RightIdealCat S))
      (Semigroup.LeftIdealCat S) :=
  normalDualRightIdealCatNormalCatIsoLeft (isCliffordSemigroup_of_forall_isIdempotentElem hIdem)

/-- The inverse functor of `allIdempotent_normalDualRightIdealCatNormalCatIsoLeft hIdem` is
`Semigroup.deltaFunctor S`. -/
@[simp]
theorem allIdempotent_normalDualRightIdealCatNormalCatIsoLeft_inverse
    (hIdem : ∀ x : S, IsIdempotentElem x) :
    (allIdempotent_normalDualRightIdealCatNormalCatIsoLeft hIdem).inverse =
      Semigroup.deltaFunctor S :=
  normalDualRightIdealCatNormalCatIsoLeft_inverse
    (isCliffordSemigroup_of_forall_isIdempotentElem hIdem)

/-- For any all-idempotent inverse semigroup $S$, $\Gamma : \mathbb{R}(S) \to N^*\mathbb{L}(S)$
is a normal-category isomorphism. -/
noncomputable def allIdempotent_gammaNormalCatIso
    (hIdem : ∀ x : S, IsIdempotentElem x) :
    Semigroup.NormalCatIso (Semigroup.RightIdealCat S)
      (Semigroup.NormalDual (Semigroup.LeftIdealCat S)) :=
  clifford_gammaNormalCatIso (isCliffordSemigroup_of_forall_isIdempotentElem hIdem)

/-- The forward functor of `allIdempotent_gammaNormalCatIso hIdem` is `Semigroup.gammaFunctor S`.
-/
@[simp]
theorem allIdempotent_gammaNormalCatIso_functor
    (hIdem : ∀ x : S, IsIdempotentElem x) :
    (allIdempotent_gammaNormalCatIso hIdem).functor = Semigroup.gammaFunctor S :=
  clifford_gammaNormalCatIso_functor (isCliffordSemigroup_of_forall_isIdempotentElem hIdem)

/-- For any all-idempotent inverse semigroup $S$, $\Delta : \mathbb{L}(S) \to N^*\mathbb{R}(S)$
is a normal-category isomorphism. -/
noncomputable def allIdempotent_deltaNormalCatIso
    (hIdem : ∀ x : S, IsIdempotentElem x) :
    Semigroup.NormalCatIso (Semigroup.LeftIdealCat S)
      (Semigroup.NormalDual (Semigroup.RightIdealCat S)) :=
  clifford_deltaNormalCatIso (isCliffordSemigroup_of_forall_isIdempotentElem hIdem)

/-- The forward functor of `allIdempotent_deltaNormalCatIso hIdem` is `Semigroup.deltaFunctor S`.
-/
@[simp]
theorem allIdempotent_deltaNormalCatIso_functor
    (hIdem : ∀ x : S, IsIdempotentElem x) :
    (allIdempotent_deltaNormalCatIso hIdem).functor = Semigroup.deltaFunctor S :=
  clifford_deltaNormalCatIso_functor (isCliffordSemigroup_of_forall_isIdempotentElem hIdem)

/-- For any all-idempotent inverse semigroup $S$, `Semigroup.gammaFunctor S` is an equivalence of
categories. -/
theorem allIdempotent_gammaFunctor_isEquivalence
    (hIdem : ∀ x : S, IsIdempotentElem x) :
    (Semigroup.gammaFunctor S).IsEquivalence :=
  clifford_gammaFunctor_isEquivalence (isCliffordSemigroup_of_forall_isIdempotentElem hIdem)

/-- For any all-idempotent inverse semigroup $S$, `Semigroup.deltaFunctor S` is an equivalence of
categories. -/
theorem allIdempotent_deltaFunctor_isEquivalence
    (hIdem : ∀ x : S, IsIdempotentElem x) :
    (Semigroup.deltaFunctor S).IsEquivalence :=
  clifford_deltaFunctor_isEquivalence (isCliffordSemigroup_of_forall_isIdempotentElem hIdem)

end AllIdempotentInverseSemigroup

section CommutativeIdempotentSemigroup

/-- Any commutative idempotent semigroup (i.e. an algebraic semilattice) admits a compatible
inverse semigroup structure making it a Clifford semigroup, directly specializing all Clifford
cone and cross-connection results. -/
theorem commIdem_exists_clifford {S : Type u} [instS : CommSemigroup S]
    (hIdem : ∀ x : S, IsIdempotentElem x) :
    ∃ (inst : InverseSemigroup S),
      inst.toSemigroup = instS.toSemigroup ∧ @Semigroup.IsCliffordSemigroup S inst := by
  let inst : InverseSemigroup S :=
    { toSemigroup := instS.toSemigroup
      star := id
      star_involutive := fun _ ↦ rfl
      star_mul := fun a b ↦ mul_comm a b
      mul_star_mul_self := fun a ↦ by
        change a * a * a = a
        rw [(hIdem a).eq, (hIdem a).eq]
      comm_of_idempotent := fun {e f} _ _ ↦ mul_comm e f }
  refine ⟨inst, rfl, ?_⟩
  rw [@Semigroup.isCliffordSemigroup_iff S inst]
  intro e _ x
  exact mul_comm e x

end CommutativeIdempotentSemigroup

end Semilattices

/-! ### 5. Concrete `[Nontrivial]` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` non-monoid non-commutative Clifford witness: the constant strong
semilattice over $\mathbb{N}$ with fiber $S_3$ (`Equiv.Perm (Fin 3)`) is nontrivial, Clifford,
non-commutative, has no left (hence no two-sided) identity, has bijective $\bar{\rho}$, and
admits cross-connection normal-category isomorphisms for $\Gamma$ and $\Delta$. -/
theorem nonMonoid_nonComm_clifford_witness :
    let S := Semigroup.StrongSemilattice
      (Semigroup.StrongSemilatticeBundle.const ℕ (Equiv.Perm (Fin 3))).toGroupInverse
    Nontrivial S ∧ Semigroup.IsCliffordSemigroup S ∧ (∃ a b : S, a * b ≠ b * a) ∧
      (¬ ∃ e : S, ∀ x : S, e * x = x) ∧
      Function.Bijective (Semigroup.principalConeHom (S := S)) ∧
      Nonempty (Semigroup.NormalCatIso (Semigroup.RightIdealCat S)
        (Semigroup.NormalDual (Semigroup.LeftIdealCat S))) ∧
      Nonempty (Semigroup.NormalCatIso (Semigroup.LeftIdealCat S)
        (Semigroup.NormalDual (Semigroup.RightIdealCat S))) := by
  let B := Semigroup.StrongSemilatticeBundle.const ℕ (Equiv.Perm (Fin 3))
  let S := Semigroup.StrongSemilattice B.toGroupInverse
  have hNontriv : Nontrivial S :=
    ⟨⟨⟨0, ⟨1⟩⟩, ⟨1, ⟨1⟩⟩, fun h ↦ Nat.zero_ne_one (congrArg Semigroup.StrongSemilattice.idx h)⟩⟩
  have hC : Semigroup.IsCliffordSemigroup S :=
    Semigroup.StrongSemilattice.isCliffordSemigroup_of_group B
  have hNonComm : ∃ a b : S, a * b ≠ b * a := by
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    refine ⟨⟨0, ⟨σ⟩⟩, ⟨0, ⟨τ⟩⟩, fun h ↦ ?_⟩
    rw [Semigroup.StrongSemilattice.mk_mul_mk, Semigroup.StrongSemilattice.mk_mul_mk,
      Semigroup.StrongSemilattice.mk_inj_iff] at h
    have hval := congrArg (fun p : Semigroup.GroupAsInverseSemigroup (Equiv.Perm (Fin 3)) ↦ p.val 0)
      h
    change (σ * τ) 0 = (τ * σ) 0 at hval
    dsimp [σ, τ] at hval
    exact absurd hval (by decide)
  have hNoId : ¬ ∃ e : S, ∀ x : S, e * x = x := by
    rintro ⟨e, he⟩
    have hx := congrArg Semigroup.StrongSemilattice.idx (he ⟨e.idx + 1, ⟨1⟩⟩)
    rw [Semigroup.StrongSemilattice.mul_idx] at hx
    change e.idx ⊓ (e.idx + 1) = e.idx + 1 at hx
    have hle : e.idx ⊓ (e.idx + 1) = e.idx := inf_eq_left.mpr (Nat.le_succ e.idx)
    rw [hle] at hx
    omega
  exact ⟨hNontriv, hC, hNonComm, hNoId, principalConeHom_bijective hC,
    ⟨clifford_gammaNormalCatIso hC⟩, ⟨clifford_deltaNormalCatIso hC⟩⟩

/-- Positive `[Nontrivial]` non-monoid semilattice witness: `Semigroup.InfSemigroup ℕ` is
nontrivial, admits no left (or two-sided) identity, has bijective principal and dual principal cone
homomorphisms, and admits cross-connection normal-category isomorphisms. -/
theorem semilattice_nonMonoid_witness :
    Nontrivial (Semigroup.InfSemigroup ℕ) ∧
      (¬ ∃ e : Semigroup.InfSemigroup ℕ, ∀ x : Semigroup.InfSemigroup ℕ, e * x = x) ∧
      Function.Bijective (Semigroup.principalConeHom (S := Semigroup.InfSemigroup ℕ)) ∧
      Function.Bijective (Semigroup.principalRightConeHom (S := Semigroup.InfSemigroup ℕ)) ∧
      Nonempty (Semigroup.NormalCatIso
        (Semigroup.RightIdealCat (Semigroup.InfSemigroup ℕ))
        (Semigroup.NormalDual (Semigroup.LeftIdealCat (Semigroup.InfSemigroup ℕ)))) ∧
      Nonempty (Semigroup.NormalCatIso
        (Semigroup.LeftIdealCat (Semigroup.InfSemigroup ℕ))
        (Semigroup.NormalDual (Semigroup.RightIdealCat (Semigroup.InfSemigroup ℕ)))) := by
  have hNoId : ¬ ∃ e : Semigroup.InfSemigroup ℕ, ∀ x : Semigroup.InfSemigroup ℕ, e * x = x := by
    rintro ⟨e, he⟩
    have hx := congrArg Semigroup.InfSemigroup.val (he ⟨e.val + 1⟩)
    rw [Semigroup.InfSemigroup.mul_val] at hx
    change e.val ⊓ (e.val + 1) = e.val + 1 at hx
    have hle : e.val ⊓ (e.val + 1) = e.val := inf_eq_left.mpr (Nat.le_succ e.val)
    rw [hle] at hx
    omega
  exact ⟨inferInstance, hNoId,
    principalConeHom_bijective (semilattice_isCliffordSemigroup (Y := ℕ)),
    principalRightConeHom_bijective (semilattice_isCliffordSemigroup (Y := ℕ)),
    ⟨semilattice_gammaNormalCatIso⟩, ⟨semilattice_deltaNormalCatIso⟩⟩

/-- Sharpness witness for object rigidity in $\mathbb{L}(S)$: the Brandt semigroup
$\mathcal{B}^0(\mathbb{Z}, \mathrm{Fin}\, 2)$ is not a Clifford semigroup and possesses two
distinct yet isomorphic objects $S e_0 \ne S e_1$ in $\mathbb{L}(S)$. -/
theorem brandt_nonClifford_witness :
    ¬ Semigroup.IsCliffordSemigroup (Semigroup.BrandtSemigroup (Multiplicative ℤ) (Fin 2)) ∧
      Semigroup.LeftIdealCat.mkObj
          (Semigroup.BrandtSemigroup.isIdempotentElem_idem
            (G := Multiplicative ℤ) (0 : Fin 2)) ≠
        Semigroup.LeftIdealCat.mkObj
          (Semigroup.BrandtSemigroup.isIdempotentElem_idem
            (G := Multiplicative ℤ) (1 : Fin 2)) ∧
      Nonempty
        (Semigroup.LeftIdealCat.mkObj
            (Semigroup.BrandtSemigroup.isIdempotentElem_idem
              (G := Multiplicative ℤ) (0 : Fin 2)) ≅
          Semigroup.LeftIdealCat.mkObj
            (Semigroup.BrandtSemigroup.isIdempotentElem_idem
              (G := Multiplicative ℤ) (1 : Fin 2))) := by
  have hNotClifford :
      ¬ Semigroup.IsCliffordSemigroup (Semigroup.BrandtSemigroup (Multiplicative ℤ) (Fin 2)) := by
    intro hC
    obtain ⟨x, hx⟩ :=
      Semigroup.BrandtSemigroup.exists_mul_star_ne_star_mul (G := Multiplicative ℤ) (I := Fin 2)
    exact hx (hC.mul_star_eq_star_mul x)
  let he₀ := Semigroup.BrandtSemigroup.isIdempotentElem_idem (G := Multiplicative ℤ) (0 : Fin 2)
  let he₁ := Semigroup.BrandtSemigroup.isIdempotentElem_idem (G := Multiplicative ℤ) (1 : Fin 2)
  have hNe : Semigroup.LeftIdealCat.mkObj he₀ ≠ Semigroup.LeftIdealCat.mkObj he₁ := by
    intro hEq
    have hL := (Semigroup.LeftIdealCat.mkObj_eq_mkObj_iff he₀ he₁).mp hEq
    rw [Semigroup.BrandtSemigroup.idem_def, Semigroup.BrandtSemigroup.idem_def,
      Semigroup.BrandtSemigroup.greenL_mk_iff] at hL
    exact Fin.zero_ne_one hL
  let u : Semigroup.BrandtSemigroup (Multiplicative ℤ) (Fin 2) :=
    Semigroup.BrandtSemigroup.mk 0 (1 : Multiplicative ℤ) 1
  have hu : Semigroup.BrandtSemigroup.idem (G := Multiplicative ℤ) (0 : Fin 2) * u *
      Semigroup.BrandtSemigroup.idem (G := Multiplicative ℤ) (1 : Fin 2) = u := by
    rw [Semigroup.BrandtSemigroup.idem_def, Semigroup.BrandtSemigroup.idem_def]
    dsimp only [u]
    rw [Semigroup.BrandtSemigroup.mk_mul_mk_same, Semigroup.BrandtSemigroup.mk_mul_mk_same,
      one_mul, mul_one]
  have hIso : IsIso (Semigroup.LeftIdealCat.rMor he₀ he₁ u hu) := by
    rw [Semigroup.LeftIdealCat.isIso_rMor_iff he₀ he₁ hu,
      Semigroup.BrandtSemigroup.idem_def, Semigroup.BrandtSemigroup.idem_def,
      Semigroup.BrandtSemigroup.greenR_mk_iff, Semigroup.BrandtSemigroup.greenL_mk_iff]
    exact ⟨rfl, rfl⟩
  let _ : IsIso (Semigroup.LeftIdealCat.rMor he₀ he₁ u hu) := hIso
  exact ⟨hNotClifford, hNe, ⟨asIso (Semigroup.LeftIdealCat.rMor he₀ he₁ u hu)⟩⟩

end Witnesses

end Papers.arxiv_2208_00143
