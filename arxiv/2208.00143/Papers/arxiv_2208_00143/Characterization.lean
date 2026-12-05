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

public import PaperLib.GroupTheory.Semigroup.CliffordNormal
public import PaperLib.GroupTheory.Semigroup.Stability


/-!
# Characterizations and Green's Relations Collapse in Clifford Semigroups

Formalizes the foundational characterizations of Clifford semigroups and the collapse of Green's
relations from the introduction of P. A. Azeef Muhammed and C. S. Preenu, *Cross-connections in
Clifford semigroups* (`arXiv:2208.00143`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_00143.clifford_greenR_iff_greenL`,
  `Papers.arxiv_2208_00143.clifford_greenD_iff_greenH`,
  `Papers.arxiv_2208_00143.clifford_greenL_iff_greenH`,
  `Papers.arxiv_2208_00143.clifford_greenR_iff_greenH`,
  `Papers.arxiv_2208_00143.clifford_greenL_iff_greenD`,
  `Papers.arxiv_2208_00143.clifford_greenR_iff_greenD`:
  collapse of Green's relations $\mathcal{L} = \mathcal{R} = \mathcal{H} = \mathcal{D}$ in any
  Clifford semigroup.
- `Papers.arxiv_2208_00143.clifford_eq_of_greenL_of_isIdempotentElem`,
  `Papers.arxiv_2208_00143.clifford_existsUnique_idempotent_greenH`:
  uniqueness and explicit identification of the idempotent `InverseSemigroup.idem a` in each
  $\mathcal{H}$-class.
- `Papers.arxiv_2208_00143.clifford_characterization_tfae`:
  five-way equivalence for an arbitrary semigroup $S$ between being a Clifford semigroup, a
  semilattice of groups, a strong semilattice of groups, regular with central idempotents, and
  having a unique idempotent in every $\mathcal{D}$-class.
- `Papers.arxiv_2208_00143.clifford_iff_isUnionOfGroups_and_comm_idempotents`,
  `Papers.arxiv_2208_00143.clifford_iff_exists_isSemilatticePartition`:
  equivalence with Clifford's original definition (union of groups with commuting idempotents) and
  with semilattice partitions into nonempty subgroup subsemigroups.

## Source correspondence

- `main.tex`, Section 1 (Introduction):
  - Theorem 1.1: `clifford_characterization_tfae`.
  - Original Clifford definition and semilattice-of-groups partition characterization:
    `clifford_iff_isUnionOfGroups_and_comm_idempotents`,
    `clifford_iff_exists_isSemilatticePartition`.
  - Collapse of Green's relations and unique idempotents in $\mathcal{H}$-classes used throughout
    the paper: `clifford_greenR_iff_greenL`, `clifford_greenD_iff_greenH`,
    `clifford_greenL_iff_greenH`, `clifford_greenR_iff_greenH`, `clifford_greenL_iff_greenD`,
    `clifford_greenR_iff_greenD`, `clifford_eq_of_greenL_of_isIdempotentElem`,
    `clifford_existsUnique_idempotent_greenH`.
-/

@[expose] public section

namespace Papers.arxiv_2208_00143

/-! ### 1. Collapse of Green's Relations and Idempotents in Clifford Semigroups -/

section GreenCollapse

variable {S : Type*} [InverseSemigroup S]

/-- In a Clifford semigroup, Green's $\mathcal{R}$ and $\mathcal{L}$ relations coincide. -/
theorem clifford_greenR_iff_greenL (hC : Semigroup.IsCliffordSemigroup S) {a b : S} :
    Semigroup.GreenR a b ↔ Semigroup.GreenL a b :=
  ((Semigroup.isCliffordSemigroup_tfae S).out 1 3 :
    Semigroup.IsCliffordSemigroup S ↔ ∀ x y : S, Semigroup.GreenR x y ↔ Semigroup.GreenL x y).mp
    hC a b

/-- In a Clifford semigroup, Green's $\mathcal{D}$ and $\mathcal{H}$ relations coincide. -/
theorem clifford_greenD_iff_greenH (hC : Semigroup.IsCliffordSemigroup S) {a b : S} :
    Semigroup.GreenD a b ↔ Semigroup.GreenH a b :=
  ((Semigroup.isCliffordSemigroup_tfae S).out 1 4 :
    Semigroup.IsCliffordSemigroup S ↔ ∀ x y : S, Semigroup.GreenD x y ↔ Semigroup.GreenH x y).mp
    hC a b

/-- In a Clifford semigroup, Green's $\mathcal{L}$ and $\mathcal{H}$ relations coincide. -/
theorem clifford_greenL_iff_greenH (hC : Semigroup.IsCliffordSemigroup S) {a b : S} :
    Semigroup.GreenL a b ↔ Semigroup.GreenH a b :=
  ⟨fun hL ↦ ⟨hL, (clifford_greenR_iff_greenL hC).mpr hL⟩, Semigroup.GreenH.greenL⟩

/-- In a Clifford semigroup, Green's $\mathcal{R}$ and $\mathcal{H}$ relations coincide. -/
theorem clifford_greenR_iff_greenH (hC : Semigroup.IsCliffordSemigroup S) {a b : S} :
    Semigroup.GreenR a b ↔ Semigroup.GreenH a b :=
  ⟨fun hR ↦ ⟨(clifford_greenR_iff_greenL hC).mp hR, hR⟩, Semigroup.GreenH.greenR⟩

/-- In a Clifford semigroup, Green's $\mathcal{L}$ and $\mathcal{D}$ relations coincide. -/
theorem clifford_greenL_iff_greenD (hC : Semigroup.IsCliffordSemigroup S) {a b : S} :
    Semigroup.GreenL a b ↔ Semigroup.GreenD a b :=
  (clifford_greenL_iff_greenH hC).trans (clifford_greenD_iff_greenH hC).symm

/-- In a Clifford semigroup, Green's $\mathcal{R}$ and $\mathcal{D}$ relations coincide. -/
theorem clifford_greenR_iff_greenD (hC : Semigroup.IsCliffordSemigroup S) {a b : S} :
    Semigroup.GreenR a b ↔ Semigroup.GreenD a b :=
  (clifford_greenR_iff_greenH hC).trans (clifford_greenD_iff_greenH hC).symm

/-- In a Clifford semigroup, any two $\mathcal{L}$-related idempotents are equal. -/
theorem clifford_eq_of_greenL_of_isIdempotentElem (hC : Semigroup.IsCliffordSemigroup S) {e f : S}
    (hL : Semigroup.GreenL e f) (he : IsIdempotentElem e) (hf : IsIdempotentElem f) : e = f :=
  Semigroup.eq_of_mem_greenHClass_of_isIdempotentElem hf
    (Semigroup.mem_greenHClass_iff.mpr ((clifford_greenL_iff_greenH hC).mp hL)) he

/-- In a Clifford semigroup, any two $\mathcal{R}$-related idempotents are equal. -/
theorem clifford_eq_of_greenR_of_isIdempotentElem (hC : Semigroup.IsCliffordSemigroup S) {e f : S}
    (hR : Semigroup.GreenR e f) (he : IsIdempotentElem e) (hf : IsIdempotentElem f) : e = f :=
  clifford_eq_of_greenL_of_isIdempotentElem hC ((clifford_greenR_iff_greenL hC).mp hR) he hf

/-- In a Clifford semigroup, any two $\mathcal{D}$-related idempotents are equal. -/
theorem clifford_eq_of_greenD_of_isIdempotentElem (hC : Semigroup.IsCliffordSemigroup S) {e f : S}
    (hD : Semigroup.GreenD e f) (he : IsIdempotentElem e) (hf : IsIdempotentElem f) : e = f :=
  clifford_eq_of_greenL_of_isIdempotentElem hC ((clifford_greenL_iff_greenD hC).mpr hD) he hf

/-- In a Clifford semigroup, `InverseSemigroup.idem a` is $\mathcal{H}$-related to `a`. -/
theorem clifford_greenH_idem (hC : Semigroup.IsCliffordSemigroup S) (a : S) :
    Semigroup.GreenH (InverseSemigroup.idem a) a :=
  (clifford_greenR_iff_greenH hC).mp <| by
    rw [InverseSemigroup.idem_def]
    exact (InverseSemigroup.greenR_mul_star_self a).symm

/-- Every $\mathcal{H}$-class in a Clifford semigroup contains a unique idempotent, namely
`InverseSemigroup.idem a`. -/
theorem clifford_existsUnique_idempotent_greenH (hC : Semigroup.IsCliffordSemigroup S) (a : S) :
    ∃! e : S, Semigroup.GreenH e a ∧ IsIdempotentElem e := by
  have hIdem : IsIdempotentElem (InverseSemigroup.idem a) :=
    InverseSemigroup.mem_idempotents_iff_isIdempotentElem.mp
      (InverseSemigroup.idem_mem_idempotents a)
  refine ⟨InverseSemigroup.idem a, ⟨clifford_greenH_idem hC a, hIdem⟩, ?_⟩
  rintro e ⟨hHea, he⟩
  exact clifford_eq_of_greenL_of_isIdempotentElem hC
    (hHea.greenL.trans (clifford_greenH_idem hC a).greenL.symm) he hIdem

/-- Any idempotent $\mathcal{H}$-related to `a` in a Clifford semigroup equals
`InverseSemigroup.idem a`. -/
theorem clifford_eq_idem_of_greenH_of_isIdempotentElem (hC : Semigroup.IsCliffordSemigroup S)
    {a e : S} (hH : Semigroup.GreenH e a) (he : IsIdempotentElem e) :
    e = InverseSemigroup.idem a :=
  (clifford_existsUnique_idempotent_greenH hC a).unique ⟨hH, he⟩
    ⟨clifford_greenH_idem hC a, InverseSemigroup.mem_idempotents_iff_isIdempotentElem.mp
      (InverseSemigroup.idem_mem_idempotents a)⟩

/-- Summary properties of the unique idempotent `e = InverseSemigroup.idem a` in $H_a$:
$e \mathrel{\mathcal{H}} a$, $e^2 = e$, $e a = a$, and $a e = a$. -/
theorem clifford_idem_greenH_and_mul (hC : Semigroup.IsCliffordSemigroup S) (a : S) :
    Semigroup.GreenH (InverseSemigroup.idem a) a ∧ IsIdempotentElem (InverseSemigroup.idem a) ∧
      InverseSemigroup.idem a * a = a ∧ a * InverseSemigroup.idem a = a :=
  ⟨clifford_greenH_idem hC a,
    InverseSemigroup.mem_idempotents_iff_isIdempotentElem.mp
      (InverseSemigroup.idem_mem_idempotents a),
    InverseSemigroup.idem_mul_self a, hC.mul_idem_self a⟩

end GreenCollapse

/-! ### 2. Five-Way Characterization Theorem for Clifford Semigroups -/

section CharacterizationHelpers

@[instance_reducible]
private def inverseSemigroupOfEq {S : Type*} (instS : Semigroup S)
    (inst : InverseSemigroup S) (h : inst.toSemigroup = instS) : InverseSemigroup S :=
  have hmul (x y : S) : @Mul.mul S inst.toMul x y = @Mul.mul S instS.toMul x y :=
    congrArg (fun (s : Semigroup S) ↦ @Mul.mul S s.toMul x y) h
  { toSemigroup := instS
    star := @star S inst.toStar
    star_involutive := @star_star S inst.toInvolutiveStar
    star_mul := fun a b ↦ by
      change @star S inst.toStar (@Mul.mul S instS.toMul a b) =
        @Mul.mul S instS.toMul (@star S inst.toStar b) (@star S inst.toStar a)
      rw [← hmul a b, ← hmul]
      exact @star_mul S inst.toMul inst.toStarMul a b
    mul_star_mul_self := fun s ↦ by
      change @Mul.mul S instS.toMul (@Mul.mul S instS.toMul s (@star S inst.toStar s)) s = s
      rw [← hmul, ← hmul]
      exact @InverseSemigroup.mul_star_mul_self S inst s
    comm_of_idempotent := fun {e f} he hf ↦ by
      change @Mul.mul S instS.toMul e f = @Mul.mul S instS.toMul f e
      have he' : @Mul.mul S inst.toMul e e = e := (hmul e e).trans he
      have hf' : @Mul.mul S inst.toMul f f = f := (hmul f f).trans hf
      rw [← hmul e f, ← hmul f e]
      exact @InverseSemigroup.comm_of_idempotent S inst e f he' hf' }

private lemma isCliffordSemigroupOfEq {S : Type*} (instS : Semigroup S)
    (inst : InverseSemigroup S) (h : inst.toSemigroup = instS)
    (hC : @Semigroup.IsCliffordSemigroup S inst) :
    @Semigroup.IsCliffordSemigroup S (inverseSemigroupOfEq instS inst h) := by
  have hmul (x y : S) : @Mul.mul S inst.toMul x y = @Mul.mul S instS.toMul x y :=
    congrArg (fun (s : Semigroup S) ↦ @Mul.mul S s.toMul x y) h
  intro e he x
  change @Mul.mul S instS.toMul e x = @Mul.mul S instS.toMul x e
  have he' : @IsIdempotentElem S inst.toMul e := (hmul e e).trans he.eq
  rw [← hmul e x, ← hmul x e]
  exact (@Semigroup.isCliffordSemigroup_iff S inst).mp hC e he' x

private def strongSemilatticeEquivToGroupInverse {Y : Type*} [SemilatticeInf Y]
    {G : Y → Type*} [∀ α, Group (G α)] (B : Semigroup.StrongSemilatticeBundle Y G) :
    Semigroup.StrongSemilattice B ≃* Semigroup.StrongSemilattice B.toGroupInverse where
  toFun p := ⟨p.idx, ⟨p.val⟩⟩
  invFun p := ⟨p.idx, p.val.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[instance_reducible]
private def inverseSemigroupOfMulEquiv {S T : Type*} [Semigroup S] [InverseSemigroup T]
    (e : S ≃* T) : InverseSemigroup S where
  star s := e.symm (star (e s))
  star_involutive s := by
    simp only [MulEquiv.apply_symm_apply, star_star, MulEquiv.symm_apply_apply]
  star_mul a b := by simp only [map_mul, star_mul]
  mul_star_mul_self s := e.injective <| by
    simp only [map_mul, MulEquiv.apply_symm_apply, InverseSemigroup.mul_star_mul_self]
  comm_of_idempotent {e₁ e₂} h₁ h₂ := e.injective <| by
    have he₁ : e e₁ * e e₁ = e e₁ := by rw [← map_mul, h₁]
    have he₂ : e e₂ * e e₂ = e e₂ := by rw [← map_mul, h₂]
    simp only [map_mul, InverseSemigroup.comm_of_idempotent he₁ he₂]

private lemma exists_semilatticeDecomp_of_clifford.{u} {S : Type u} [InverseSemigroup S]
    (hC : Semigroup.IsCliffordSemigroup S) :
    ∃ (Y : Type u) (_ : SemilatticeInf Y) (D : Semigroup.SemilatticeDecomp S Y),
      D.IsFull ∧ ∀ α : Y, Semigroup.IsSubgroupSet (D.fiber α : Set S) := by
  let D : Semigroup.SemilatticeDecomp S (Semigroup.IdempotentPoset S) :=
    { toInf :=
        { toFun := fun s ↦
            ⟨⟨InverseSemigroup.idem s, InverseSemigroup.idem_mem_idempotents s⟩⟩
          map_mul' := fun a b ↦ Semigroup.InfSemigroup.ext <| Semigroup.IdempotentPoset.ext <| by
            rw [Semigroup.InfSemigroup.mul_val, Semigroup.IdempotentPoset.val_inf]
            exact hC.idem_mul a b } }
  refine ⟨Semigroup.IdempotentPoset S, inferInstance, D,
    D.isFull_iff.mpr fun e ↦ ⟨e.val, ?_⟩, fun e ↦ ?_⟩
  · rw [D.mem_fiber_iff]
    exact Semigroup.IdempotentPoset.ext
      (InverseSemigroup.idem_eq_self_of_mem_idempotents e.isIdempotent)
  · have hEq : (D.fiber e : Set S) = Semigroup.greenHClass e.val := by
      ext x
      rw [SetLike.mem_coe, D.mem_fiber_iff, hC.mem_greenHClass_iff e.isIdempotent,
        ← InverseSemigroup.idem_def x]
      exact Semigroup.IdempotentPoset.ext_iff
    exact hEq ▸ Semigroup.isSubgroupSet_greenHClass_of_isIdempotentElem e.isIdempotent

private lemma exists_strongSemilattice_of_clifford.{u} {S : Type u} [InverseSemigroup S]
    (hC : Semigroup.IsCliffordSemigroup S) :
    ∃ (Y : Type u) (_ : SemilatticeInf Y) (G : Y → Type u) (_ : ∀ α, Group (G α))
      (B : Semigroup.StrongSemilatticeBundle Y G),
      Nonempty (S ≃* Semigroup.StrongSemilattice B.toGroupInverse) :=
  ⟨Semigroup.IdempotentPoset S, inferInstance, Semigroup.IdempotentPoset.MaximalSubgroup,
    inferInstance, hC.strongBundle,
    ⟨hC.mulEquivStrongSemilattice.trans
      (strongSemilatticeEquivToGroupInverse hC.strongBundle)⟩⟩

private lemma existsUnique_idempotent_greenD_of_clifford {S : Type*} [InverseSemigroup S]
    (hC : Semigroup.IsCliffordSemigroup S) :
    ∀ a : S, ∃! e : S, Semigroup.GreenD e a ∧ IsIdempotentElem e := by
  intro a
  have hIdem : IsIdempotentElem (InverseSemigroup.idem a) :=
    InverseSemigroup.mem_idempotents_iff_isIdempotentElem.mp
      (InverseSemigroup.idem_mem_idempotents a)
  refine ⟨InverseSemigroup.idem a, ⟨(clifford_greenH_idem hC a).greenD, hIdem⟩, ?_⟩
  rintro e ⟨hDea, he⟩
  exact clifford_eq_of_greenD_of_isIdempotentElem hC
    (hDea.trans (clifford_greenH_idem hC a).greenD.symm) he hIdem

private lemma isVonNeumannRegularElem_of_greenD_of_isIdempotentElem {S : Type*} [Semigroup S]
    {a e : S} (hD : Semigroup.GreenD e a) (he : IsIdempotentElem e) :
    IsVonNeumannRegularElem a := by
  obtain ⟨c, hec, hca⟩ := Semigroup.greenD_iff.mp hD
  obtain ⟨v, hv⟩ := (Semigroup.greenL_iff.mp hec).1
  have hce : c * e = c := he.mul_eq_left_of_greenLLE (Semigroup.greenL_iff.mp hec).2
  obtain ⟨y, hy⟩ := (Semigroup.greenR_iff.mp hca).1
  obtain ⟨x, hx⟩ := (Semigroup.greenR_iff.mp hca).2
  have hMid : (a : WithOne S) * (y * v) * (a : WithOne S) = (a : WithOne S) := by
    calc (a : WithOne S) * (y * v) * (a : WithOne S)
        = (a : WithOne S) * y * v * ((c : WithOne S) * x) := by
          rw [hx]; simp only [mul_assoc]
      _ = (c : WithOne S) * (v * (c : WithOne S)) * x := by rw [hy]; simp only [mul_assoc]
      _ = (c : WithOne S) * (e : WithOne S) * x := by rw [hv]
      _ = (c : WithOne S) * x := by rw [← WithOne.coe_mul, hce]
      _ = (a : WithOne S) := hx
  refine WithOne.cases_on (y * v) (fun h1 ↦ ?_) (fun s hs ↦ ?_) hMid
  · have haa : a * a = a := WithOne.coe_inj.mp (by simpa only [mul_one, WithOne.coe_mul] using h1)
    exact ⟨a, by rw [isInnerInverse_iff, haa, haa]⟩
  · exact ⟨s, WithOne.coe_inj.mp (by simpa only [WithOne.coe_mul] using hs)⟩

private lemma comm_of_idempotent_of_greenD_unique {S : Type*} [Semigroup S]
    (hReg : Semigroup.IsRegular S)
    (hUniq : ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → Semigroup.GreenD e f → e = f) :
    ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e := by
  have hm : ∀ {u v : S}, IsIdempotentElem u → IsIdempotentElem v → IsIdempotentElem (u * v) := by
    intro u v hu hv
    obtain ⟨x, hx⟩ := isVonNeumannRegularElem_iff_exists_isSemigroupInverse.mp
      ((Semigroup.isRegular_iff.mp hReg) (u * v))
    rcases isSemigroupInverse_iff.mp hx with ⟨hx1, hx2⟩
    let g : S := v * x * u
    have hg_idem : IsIdempotentElem g := by
      change (v * x * u) * (v * x * u) = v * x * u
      calc (v * x * u) * (v * x * u) = v * (x * (u * v) * x) * u := by simp only [mul_assoc]
        _ = v * x * u := by rw [hx2]
    have huvg : (u * v) * g * (u * v) = u * v := by
      calc (u * v) * (v * x * u) * (u * v) = u * (v * v) * x * ((u * u) * v) := by
            simp only [mul_assoc]
        _ = (u * v) * x * (u * v) := by rw [hv.eq, hu.eq]
        _ = u * v := hx1
    have hguv : g * (u * v) * g = g := by
      calc (v * x * u) * (u * v) * (v * x * u) = v * x * ((u * u) * (v * v)) * x * u := by
            simp only [mul_assoc]
        _ = v * (x * (u * v) * x) * u := by rw [hu.eq, hv.eq]; simp only [mul_assoc]
        _ = v * x * u := by rw [hx2]
    have h_uvg_idem : IsIdempotentElem ((u * v) * g) := by
      change ((u * v) * g) * ((u * v) * g) = (u * v) * g
      rw [← mul_assoc ((u * v) * g) (u * v) g, huvg]
    have h_guv_idem : IsIdempotentElem (g * (u * v)) := by
      change (g * (u * v)) * (g * (u * v)) = g * (u * v)
      rw [mul_assoc g (u * v) (g * (u * v)), ← mul_assoc (u * v) g (u * v), huvg]
    have hD1 : Semigroup.GreenD g ((u * v) * g) := Semigroup.GreenL.greenD
      ⟨⟨g, by rw [← WithOne.coe_mul, ← mul_assoc, hguv]⟩,
        ⟨(u * v : S), (WithOne.coe_mul (u * v) g).symm⟩⟩
    have hD2 : Semigroup.GreenD g (g * (u * v)) := Semigroup.GreenR.greenD
      ⟨⟨g, by rw [← WithOne.coe_mul, hguv]⟩,
        ⟨(u * v : S), (WithOne.coe_mul g (u * v)).symm⟩⟩
    have huv_eq_g : u * v = g := by
      calc u * v = ((u * v) * g) * (u * v) := huvg.symm
        _ = g * (u * v) := by rw [← hUniq hg_idem h_uvg_idem hD1]
        _ = g := (hUniq hg_idem h_guv_idem hD2).symm
    exact huv_eq_g ▸ hg_idem
  intro e f he hf
  have hef : IsIdempotentElem (e * f) := hm he hf
  have hfe : IsIdempotentElem (f * e) := hm hf he
  have hmul : IsIdempotentElem ((e * f) * (f * e)) := by
    change ((e * f) * (f * e)) * ((e * f) * (f * e)) = (e * f) * (f * e)
    calc ((e * f) * (f * e)) * ((e * f) * (f * e)) =
          e * (f * f) * (e * e) * f * (f * e) := by simp only [mul_assoc]
      _ = ((e * f) * (e * f)) * (f * e) := by rw [hf.eq, he.eq]; simp only [mul_assoc]
      _ = (e * f) * (f * e) := by rw [hef.eq]
  have hD_left : Semigroup.GreenD (e * f) ((e * f) * (f * e)) := Semigroup.GreenR.greenD
    ⟨⟨(e * f : S), by
        rw [← WithOne.coe_mul, WithOne.coe_inj]
        calc ((e * f) * (f * e)) * (e * f) = e * (f * f) * (e * e) * f := by
              simp only [mul_assoc]
          _ = (e * f) * (e * f) := by rw [hf.eq, he.eq]; simp only [mul_assoc]
          _ = e * f := hef.eq⟩,
      ⟨(f * e : S), (WithOne.coe_mul (e * f) (f * e)).symm⟩⟩
  have hD_right : Semigroup.GreenD (f * e) ((e * f) * (f * e)) := Semigroup.GreenL.greenD
    ⟨⟨(f * e : S), by
        rw [← WithOne.coe_mul, WithOne.coe_inj]
        calc (f * e) * ((e * f) * (f * e)) = f * (e * e) * (f * f) * e := by
              simp only [mul_assoc]
          _ = (f * e) * (f * e) := by rw [he.eq, hf.eq]; simp only [mul_assoc]
          _ = f * e := hfe.eq⟩,
      ⟨(e * f : S), (WithOne.coe_mul (e * f) (f * e)).symm⟩⟩
  exact (hUniq hef hmul hD_left).trans (hUniq hfe hmul hD_right).symm

private lemma isRegular_and_central_of_semilatticeDecomp {S Y : Type*} [Semigroup S]
    [SemilatticeInf Y] {D : Semigroup.SemilatticeDecomp S Y}
    (hSub : ∀ α : Y, Semigroup.IsSubgroupSet (D.fiber α : Set S)) :
    Semigroup.IsRegular S ∧ ∀ e : S, IsIdempotentElem e → ∀ x : S, e * x = x * e := by
  refine ⟨Semigroup.isRegular_iff.mpr fun x ↦ ?_, fun e he x ↦ ?_⟩
  · obtain ⟨f, _, _, hfid, _, hfinv⟩ :=
      Semigroup.isSubgroupSet_iff.mp (hSub (D.toInf x).val)
    obtain ⟨y, _, hxy, _⟩ := hfinv x (D.mem_fiber_self x)
    exact ⟨y, by rw [isInnerInverse_iff, hxy, (hfid x (D.mem_fiber_self x)).1]⟩
  · set α : Y := (D.toInf e).val
    set β : Y := (D.toInf x).val
    have he_mem : e ∈ D.fiber α := D.mem_fiber_self e
    have hx_mem : x ∈ D.fiber β := D.mem_fiber_self x
    obtain ⟨f, hf_mem, _, hfid, _, hfinv⟩ := Semigroup.isSubgroupSet_iff.mp (hSub (α ⊓ β))
    have hef_mem : e * f ∈ D.fiber (α ⊓ β) := by
      have hmul := D.mul_mem_fiber he_mem hf_mem
      rwa [← inf_assoc, inf_idem] at hmul
    have hfe_mem : f * e ∈ D.fiber (α ⊓ β) := by
      have hmul := D.mul_mem_fiber hf_mem he_mem
      rwa [inf_right_comm, inf_idem] at hmul
    have hef_eq : e * f = f := by
      obtain ⟨g', _, hgg', _⟩ := hfinv (e * f) hef_mem
      calc e * f = e * ((e * f) * g') := by rw [hgg']
        _ = (e * e) * (f * g') := by simp only [mul_assoc]
        _ = e * (f * g') := by rw [he.eq]
        _ = (e * f) * g' := (mul_assoc _ _ _).symm
        _ = f := hgg'
    have hfe_eq : f * e = f := by
      obtain ⟨h', _, _, hh'h⟩ := hfinv (f * e) hfe_mem
      calc f * e = (h' * (f * e)) * e := by rw [hh'h]
        _ = (h' * f) * (e * e) := by simp only [mul_assoc]
        _ = (h' * f) * e := by rw [he.eq]
        _ = h' * (f * e) := mul_assoc _ _ _
        _ = f := hh'h
    have hex_mem : e * x ∈ D.fiber (α ⊓ β) := D.mul_mem_fiber he_mem hx_mem
    have hxe_mem : x * e ∈ D.fiber (α ⊓ β) := inf_comm β α ▸ D.mul_mem_fiber hx_mem he_mem
    have hfx_mem : f * x ∈ D.fiber (α ⊓ β) := by
      have hmul := D.mul_mem_fiber hf_mem hx_mem
      rwa [inf_assoc, inf_idem] at hmul
    have hxf_mem : x * f ∈ D.fiber (α ⊓ β) := by
      have hmul := D.mul_mem_fiber hx_mem hf_mem
      rwa [inf_comm β (α ⊓ β), inf_assoc, inf_idem] at hmul
    calc e * x = f * (e * x) := (hfid (e * x) hex_mem).1.symm
      _ = (f * e) * x := (mul_assoc _ _ _).symm
      _ = f * x := by rw [hfe_eq]
      _ = (f * x) * f := (hfid (f * x) hfx_mem).2.symm
      _ = f * (x * f) := mul_assoc _ _ _
      _ = x * f := (hfid (x * f) hxf_mem).1
      _ = x * (e * f) := by rw [hef_eq]
      _ = (x * e) * f := (mul_assoc _ _ _).symm
      _ = x * e := (hfid (x * e) hxe_mem).2

end CharacterizationHelpers

/-- **Characterization of Clifford semigroups**: for any semigroup $S$, the following are
equivalent:
1. $S$ admits a compatible inverse semigroup structure whose idempotents are central (Clifford);
2. $S$ admits a full semilattice decomposition whose fibers are subgroup sets;
3. $S$ is isomorphic to a strong semilattice of groups;
4. $S$ is regular and all idempotents of $S$ are central;
5. every $\mathcal{D}$-class of $S$ contains a unique idempotent. -/
theorem clifford_characterization_tfae.{u} (S : Type u) [instS : Semigroup S] :
    List.TFAE
      [∃ (inst : InverseSemigroup S),
         inst.toSemigroup = instS ∧ @Semigroup.IsCliffordSemigroup S inst,
       ∃ (Y : Type u) (_ : SemilatticeInf Y) (D : Semigroup.SemilatticeDecomp S Y),
         D.IsFull ∧ ∀ α : Y, Semigroup.IsSubgroupSet (D.fiber α : Set S),
       ∃ (Y : Type u) (_ : SemilatticeInf Y) (G : Y → Type u) (_ : ∀ α, Group (G α))
         (B : Semigroup.StrongSemilatticeBundle Y G),
         Nonempty (S ≃* Semigroup.StrongSemilattice B.toGroupInverse),
       Semigroup.IsRegular S ∧ ∀ e : S, IsIdempotentElem e → ∀ x : S, e * x = x * e,
       ∀ a : S, ∃! e : S, Semigroup.GreenD e a ∧ IsIdempotentElem e] := by
  tfae_have 1 → 2 := fun ⟨inst, hSem, hC⟩ ↦
    @exists_semilatticeDecomp_of_clifford S (inverseSemigroupOfEq instS inst hSem)
      (isCliffordSemigroupOfEq instS inst hSem hC)
  tfae_have 2 → 4 := by
    rintro ⟨Y, _, D, _, hSub⟩
    exact isRegular_and_central_of_semilatticeDecomp hSub
  tfae_have 4 → 1 := by
    rintro ⟨hReg, hCent⟩
    let inst := (Semigroup.hasUniqueInverses_iff_isRegular_and_comm.mpr
      ⟨hReg, fun e _ he _ ↦ hCent e he _⟩).toInverseSemigroup
    exact ⟨inst, rfl, hCent⟩
  tfae_have 1 → 3 := fun ⟨inst, hSem, hC⟩ ↦
    @exists_strongSemilattice_of_clifford S (inverseSemigroupOfEq instS inst hSem)
      (isCliffordSemigroupOfEq instS inst hSem hC)
  tfae_have 3 → 1 := by
    rintro ⟨Y, _, G, _, B, ⟨e⟩⟩
    let inst := inverseSemigroupOfMulEquiv e
    exact ⟨inst, rfl,
      @Semigroup.IsCliffordSemigroup.of_mulEquiv _ inferInstance S inst
        (Semigroup.StrongSemilattice.isCliffordSemigroup_of_group B) e.symm⟩
  tfae_have 1 → 5 := fun ⟨inst, hSem, hC⟩ ↦
    @existsUnique_idempotent_greenD_of_clifford S (inverseSemigroupOfEq instS inst hSem)
      (isCliffordSemigroupOfEq instS inst hSem hC)
  tfae_have 5 → 4 := by
    intro h5
    have hReg : Semigroup.IsRegular S := Semigroup.isRegular_iff.mpr fun a ↦
      let ⟨_, hDea, _⟩ := h5 a
      isVonNeumannRegularElem_of_greenD_of_isIdempotentElem hDea.1 hDea.2
    have hUniq : ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f →
        Semigroup.GreenD e f → e = f := fun e f he hf hDef ↦
      (h5 f).unique ⟨hDef, he⟩ ⟨Semigroup.GreenD.refl f, hf⟩
    have hComm := comm_of_idempotent_of_greenD_unique hReg hUniq
    let inst : InverseSemigroup S :=
      (Semigroup.hasUniqueInverses_iff_isRegular_and_comm.mpr ⟨hReg, hComm⟩).toInverseSemigroup
    have hMulStar : ∀ x : S, x * @star S inst.toStar x = @star S inst.toStar x * x := fun x ↦ by
      have he1 : IsIdempotentElem (x * @star S inst.toStar x) :=
        @InverseSemigroup.mul_star_self_mem_idempotents S inst x
      have he2 : IsIdempotentElem (@star S inst.toStar x * x) :=
        @InverseSemigroup.star_mul_self_mem_idempotents S inst x
      have hD : Semigroup.GreenD (x * @star S inst.toStar x) (@star S inst.toStar x * x) :=
        Semigroup.exists_greenL_and_greenR_iff.mpr
          ⟨x, (@InverseSemigroup.greenR_mul_star_self S inst x).symm,
            @InverseSemigroup.greenL_star_mul_self S inst x⟩
      exact hUniq he1 he2 hD
    have hC : @Semigroup.IsCliffordSemigroup S inst :=
      ((@Semigroup.isCliffordSemigroup_tfae S inst).out 1 2 :
        @Semigroup.IsCliffordSemigroup S inst ↔
          ∀ x : S, x * @star S inst.toStar x = @star S inst.toStar x * x).mpr hMulStar
    exact ⟨hReg, hC⟩
  tfae_finish

/-! ### 3. Original Definition and Semilattice Partition Equivalences -/

/-- Equivalence with Clifford's original definition: a semigroup is Clifford if and only if it is a
union of groups whose idempotents commute. -/
theorem clifford_iff_isUnionOfGroups_and_comm_idempotents.{u} (S : Type u) [instS : Semigroup S] :
    (∃ (inst : InverseSemigroup S),
        inst.toSemigroup = instS ∧ @Semigroup.IsCliffordSemigroup S inst) ↔
      Semigroup.IsUnionOfGroups S ∧
        ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e := by
  refine ⟨?_, ?_⟩
  · rintro ⟨inst, hSem, hC⟩
    let inst' := inverseSemigroupOfEq instS inst hSem
    have hC' := isCliffordSemigroupOfEq instS inst hSem hC
    exact ⟨@Semigroup.IsCliffordSemigroup.isUnionOfGroups S inst' hC', fun e f he _ ↦ hC' e he f⟩
  · rintro ⟨hUnion, hComm⟩
    have hReg : Semigroup.IsRegular S := Semigroup.isRegular_iff.mpr fun a ↦ by
      obtain ⟨G, ⟨_, _, _, hid, _, hinv⟩, haG⟩ :=
        Semigroup.memSubgroup_iff.mp (Semigroup.isUnionOfGroups_iff.mp hUnion a)
      obtain ⟨b, _, hab, _⟩ := hinv a haG
      exact ⟨b, by rw [isInnerInverse_iff, hab, (hid a haG).1]⟩
    let inst : InverseSemigroup S :=
      (Semigroup.hasUniqueInverses_iff_isRegular_and_comm.mpr ⟨hReg, hComm⟩).toInverseSemigroup
    have hMulStar : ∀ x : S, x * @star S inst.toStar x = @star S inst.toStar x * x := fun x ↦ by
      obtain ⟨e, hH, he⟩ := Semigroup.memSubgroup_iff_exists_idempotent_greenH.mp
        (Semigroup.isUnionOfGroups_iff.mp hUnion x)
      have he_star : @star S inst.toStar e = e :=
        @InverseSemigroup.star_eq_self_of_mem_idempotents S inst e he
      have h1 : x * @star S inst.toStar x = e := by
        rw [(@InverseSemigroup.greenR_iff_mul_star_eq S inst x e).mp hH.greenR, he_star, he.eq]
      have h2 : @star S inst.toStar x * x = e := by
        rw [(@InverseSemigroup.greenL_iff_star_mul_eq S inst x e).mp hH.greenL, he_star, he.eq]
      exact h1.trans h2.symm
    have hC : @Semigroup.IsCliffordSemigroup S inst :=
      ((@Semigroup.isCliffordSemigroup_tfae S inst).out 1 2 :
        @Semigroup.IsCliffordSemigroup S inst ↔
          ∀ x : S, x * @star S inst.toStar x = @star S inst.toStar x * x).mpr hMulStar
    exact ⟨inst, rfl, hC⟩

/-- Equivalence with semilattice partitions into nonempty subgroup subsemigroups. -/
theorem clifford_iff_exists_isSemilatticePartition.{u} (S : Type u) [instS : Semigroup S] :
    (∃ (inst : InverseSemigroup S),
        inst.toSemigroup = instS ∧ @Semigroup.IsCliffordSemigroup S inst) ↔
      ∃ (Y : Type u) (_ : SemilatticeInf Y) (F : Y → Subsemigroup S),
        Semigroup.IsSemilatticePartition F ∧
          ∀ α : Y, (F α : Set S).Nonempty ∧ Semigroup.IsSubgroupSet (F α : Set S) := by
  have h12 :
      (∃ (inst : InverseSemigroup S),
          inst.toSemigroup = instS ∧ @Semigroup.IsCliffordSemigroup S inst) ↔
        ∃ (Y : Type u) (_ : SemilatticeInf Y) (D : Semigroup.SemilatticeDecomp S Y),
          D.IsFull ∧ ∀ α : Y, Semigroup.IsSubgroupSet (D.fiber α : Set S) :=
    (clifford_characterization_tfae S).out 1 2
  rw [h12]
  refine ⟨?_, ?_⟩
  · rintro ⟨Y, _, D, hFull, hSub⟩
    exact ⟨Y, inferInstance, D.fiber, D.isSemilatticePartition_fiber,
      fun α ↦ ⟨D.isFull_iff.mp hFull α, hSub α⟩⟩
  · rintro ⟨Y, _, F, hF, hSub⟩
    refine ⟨Y, inferInstance, Semigroup.SemilatticeDecomp.ofPartition hF,
      (Semigroup.SemilatticeDecomp.isFull_ofPartition_iff hF).mpr fun α ↦ (hSub α).1, fun α ↦ ?_⟩
    rw [Semigroup.SemilatticeDecomp.fiber_ofPartition]
    exact (hSub α).2

end Papers.arxiv_2208_00143
