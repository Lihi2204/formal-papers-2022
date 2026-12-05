module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bijan Davvaz, Amartya Goswami, and
Karin-Therese Howell, "Primitive Hyperideals and Hyperstructure spaces of hyperrings",
arXiv:2212.14770 (v1), https://arxiv.org/abs/2212.14770. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Hyperstructure.Hyperideal
public import PaperLib.Algebra.Hyperstructure.HyperidealOps
public import PaperLib.Algebra.Hyperstructure.Hypermodule
public import PaperLib.Algebra.Hyperstructure.Localization

/-!
# Core Definitions for Primitive Hyperideals and Hyperstructure Spaces (`arXiv:2212.14770v1`)

This module defines the paper-specific algebraic and spectral objects for Bijan Davvaz, Amartya
Goswami, and Karin-Therese Howell, *Primitive Hyperideals and Hyperstructure spaces of hyperrings*
(`arXiv:2212.14770v1`), strictly inside `namespace Papers.arxiv_2212_14770`, building on the
canonical Krasner hyperring, hyperideal, and right Krasner hypermodule carriers of
`PaperLib.Algebra.Hyperstructure`.

## Main declarations
- `rightHyperidealToSubhypermodule`, `subhypermoduleToRightHyperideal`,
  `rightHyperidealOrderIsoSubhypermodule`: identification between right hyperideals of `R` and
  subhypermodules of the regular right `R`-hypermodule `R`.
- `mulHyperideal`: product subhypermodule $M\mathfrak{a}$ of a right `R`-hypermodule `M` by a
  two-sided hyperideal $\mathfrak{a}$.
- `annihilator`, `elemAnnihilator`, `toSpanSingleton`, `IsFaithful`: two-sided annihilator
  $\mathrm{Ann}_R(M)$, element right annihilator $\mathrm{Ann}_R(m)$, scalar-evaluation
  homomorphism, and faithfulness.
- `IsPrimitive`, `IsPrimitiveHyperring`, `PrimSpectrum`, `rightHyperidealColon`: primitive
  two-sided hyperideals, primitive hyperrings, the bundled primitive spectrum $\mathrm{Prim}(R)$,
  and the colon hyperideal $\{r \in R \mid Rr \subseteq \mathfrak{m}\}$.
-/

public section

namespace Papers.arxiv_2212_14770

universe u v w

/-! ### Section 1: Right Hyperideals and Subhypermodules of the Regular Hypermodule -/

/-- Viewing a right hyperideal `I` of `R` as a subhypermodule of the regular right `R`-hypermodule
`R` (`rsmul a r = a * r`). -/
@[expose] def rightHyperidealToSubhypermodule {R : Type u} [NonUnitalKrasnerHyperring R]
    (I : RightHyperideal R) : Subhypermodule R R where
  carrier := I.carrier
  zero_mem' := I.zero_mem
  hadd_subset' := I.hadd_subset
  neg_mem' := I.neg_mem
  rsmul_mem' r ha := I.mul_right_mem r ha

/-- Viewing a subhypermodule `N` of the regular right `R`-hypermodule `R` as a right hyperideal of
`R`. -/
@[expose] def subhypermoduleToRightHyperideal {R : Type u} [NonUnitalKrasnerHyperring R]
    (N : Subhypermodule R R) : RightHyperideal R where
  carrier := N.carrier
  zero_mem' := N.zero_mem
  hadd_subset' := N.hadd_subset
  neg_mem' := N.neg_mem
  mul_right_mem' r ha := N.rsmul_mem r ha

/-- Canonical order isomorphism identifying right hyperideals of `R` with subhypermodules of the
regular right `R`-hypermodule `R`. -/
@[expose] def rightHyperidealOrderIsoSubhypermodule {R : Type u} [NonUnitalKrasnerHyperring R] :
    RightHyperideal R ≃o Subhypermodule R R where
  toFun := rightHyperidealToSubhypermodule
  invFun := subhypermoduleToRightHyperideal
  left_inv _ := SetLike.ext fun _ ↦ Iff.rfl
  right_inv _ := SetLike.ext fun _ ↦ Iff.rfl
  map_rel_iff' := Iff.rfl

section RightSubhypermoduleSimp
variable {R : Type u} [NonUnitalKrasnerHyperring R]

@[simp] theorem coe_rightHyperidealToSubhypermodule (I : RightHyperideal R) :
    (rightHyperidealToSubhypermodule I : Set R) = I := rfl

@[simp, grind =] theorem mem_rightHyperidealToSubhypermodule {I : RightHyperideal R} {x : R} :
    x ∈ rightHyperidealToSubhypermodule I ↔ x ∈ I := Iff.rfl

@[simp] theorem rightHyperidealToSubhypermodule_bot :
    rightHyperidealToSubhypermodule (⊥ : RightHyperideal R) = ⊥ := rfl

@[simp] theorem rightHyperidealToSubhypermodule_top :
    rightHyperidealToSubhypermodule (⊤ : RightHyperideal R) = ⊤ := rfl

@[simp] theorem rightHyperidealToSubhypermodule_le_iff {I J : RightHyperideal R} :
    rightHyperidealToSubhypermodule I ≤ rightHyperidealToSubhypermodule J ↔ I ≤ J := Iff.rfl

@[simp] theorem rightHyperidealToSubhypermodule_inj {I J : RightHyperideal R} :
    rightHyperidealToSubhypermodule I = rightHyperidealToSubhypermodule J ↔ I = J :=
  ⟨fun h ↦ SetLike.ext fun x ↦ SetLike.ext_iff.mp h x, congrArg rightHyperidealToSubhypermodule⟩

@[simp] theorem subhypermoduleToRightHyperideal_rightHyperidealToSubhypermodule
    (I : RightHyperideal R) :
    subhypermoduleToRightHyperideal (rightHyperidealToSubhypermodule I) = I :=
  SetLike.ext fun _ ↦ Iff.rfl

@[simp] theorem coe_subhypermoduleToRightHyperideal (N : Subhypermodule R R) :
    (subhypermoduleToRightHyperideal N : Set R) = N := rfl

@[simp, grind =] theorem mem_subhypermoduleToRightHyperideal {N : Subhypermodule R R} {x : R} :
    x ∈ subhypermoduleToRightHyperideal N ↔ x ∈ N := Iff.rfl

@[simp] theorem subhypermoduleToRightHyperideal_bot :
    subhypermoduleToRightHyperideal (⊥ : Subhypermodule R R) = ⊥ := rfl

@[simp] theorem subhypermoduleToRightHyperideal_top :
    subhypermoduleToRightHyperideal (⊤ : Subhypermodule R R) = ⊤ := rfl

@[simp] theorem subhypermoduleToRightHyperideal_le_iff {N₁ N₂ : Subhypermodule R R} :
    subhypermoduleToRightHyperideal N₁ ≤ subhypermoduleToRightHyperideal N₂ ↔ N₁ ≤ N₂ := Iff.rfl

@[simp] theorem subhypermoduleToRightHyperideal_inj {N₁ N₂ : Subhypermodule R R} :
    subhypermoduleToRightHyperideal N₁ = subhypermoduleToRightHyperideal N₂ ↔ N₁ = N₂ :=
  ⟨fun h ↦ SetLike.ext fun x ↦ SetLike.ext_iff.mp h x, congrArg subhypermoduleToRightHyperideal⟩

@[simp] theorem rightHyperidealToSubhypermodule_subhypermoduleToRightHyperideal
    (N : Subhypermodule R R) :
    rightHyperidealToSubhypermodule (subhypermoduleToRightHyperideal N) = N :=
  SetLike.ext fun _ ↦ Iff.rfl

@[simp, grind =] theorem rightHyperidealOrderIsoSubhypermodule_apply (I : RightHyperideal R) :
    rightHyperidealOrderIsoSubhypermodule I = rightHyperidealToSubhypermodule I := rfl

@[simp, grind =] theorem rightHyperidealOrderIsoSubhypermodule_symm_apply
    (N : Subhypermodule R R) :
    rightHyperidealOrderIsoSubhypermodule.symm N = subhypermoduleToRightHyperideal N := rfl

end RightSubhypermoduleSimp

/-! ### Section 2: Hypermodule–Hyperideal Products and Annihilators -/

/-- Product subhypermodule `M I` ($M\mathfrak{a}$) of a right Krasner `R`-hypermodule `M` by a
two-sided hyperideal `I` of `R`, consisting of elements lying in nonempty finite hypersums
`∑ mᵢ · aᵢ` with `mᵢ ∈ M` and `aᵢ ∈ I`. -/
def mulHyperideal {R : Type u} (M : Type v) [NonUnitalKrasnerHyperring R]
    [AddCanonicalHypergroup M] [KrasnerHypermodule R M] (I : Hyperideal R) :
    Subhypermodule R M :=
  let mapEq (g : M × R → M × R) (f : M → M)
      (hfg : ∀ p : M × R, KrasnerHypermodule.rsmul (g p).1 (g p).2 =
        f (KrasnerHypermodule.rsmul p.1 p.2))
      (l : List (M × R)) :
      (l.map g).map (fun q ↦ KrasnerHypermodule.rsmul q.1 q.2) =
        (l.map fun p ↦ KrasnerHypermodule.rsmul p.1 p.2).map f := by
    rw [List.map_map, List.map_map]; congr 1; ext p; exact hfg p
  { carrier := {x : M | ∃ l : List (M × R), l ≠ [] ∧ (∀ p ∈ l, p.2 ∈ I) ∧
      x ∈ haddList (l.map fun p ↦ KrasnerHypermodule.rsmul p.1 p.2)}
    zero_mem' := ⟨[(0, 0)], List.cons_ne_nil _ _,
      fun p hp ↦ (List.mem_singleton.mp hp) ▸ I.zero_mem, by simp⟩
    hadd_subset' := fun ⟨l₁, hne₁, hl₁, hx⟩ ⟨l₂, _, hl₂, hy⟩ _ hz ↦
      ⟨l₁ ++ l₂, List.append_ne_nil_of_left_ne_nil hne₁ l₂,
        fun p hp ↦ (List.mem_append.mp hp).elim (hl₁ p) (hl₂ p), by
        rw [List.map_append, Polygroup.haddList_append]
        exact mem_haddSet_iff.mpr ⟨_, hx, _, hy, hz⟩⟩
    neg_mem' := fun ⟨l, hne, hl, hx⟩ ↦
      ⟨l.map fun p ↦ (-p.1, p.2), fun h ↦ hne (List.map_eq_nil_iff.mp h),
        fun _ hq ↦ let ⟨p, hp, hqp⟩ := List.mem_map.mp hq; hqp ▸ hl p hp,
        (mapEq (fun p ↦ (-p.1, p.2)) (- ·)
            (fun p ↦ KrasnerHypermodule.neg_rsmul p.1 p.2) l) ▸
          AddCanonicalHypergroup.image_neg_haddList (H := M) _ ▸ ⟨_, hx, rfl⟩⟩
    rsmul_mem' := fun {m} r ⟨l, hne, hl, hm⟩ ↦
      ⟨l.map fun p ↦ (p.1, p.2 * r), fun h ↦ hne (List.map_eq_nil_iff.mp h),
        fun _ hq ↦ let ⟨p, hp, hqp⟩ := List.mem_map.mp hq
          hqp ▸ I.mul_right_mem r (hl p hp),
        (mapEq (fun p ↦ (p.1, p.2 * r)) (KrasnerHypermodule.rsmul · r)
            (fun p ↦ KrasnerHypermodule.rsmul_mul p.1 p.2 r) l) ▸
          KrasnerHypermodule.image_haddList_rsmul (R := R) (M := M) _ r ▸ ⟨m, hm, rfl⟩⟩ }

theorem mem_mulHyperideal_iff {R : Type u} {M : Type v} [NonUnitalKrasnerHyperring R]
    [AddCanonicalHypergroup M] [KrasnerHypermodule R M] {I : Hyperideal R} {x : M} :
    x ∈ mulHyperideal M I ↔ ∃ l : List (M × R), l ≠ [] ∧ (∀ p ∈ l, p.2 ∈ I) ∧
      x ∈ haddList (l.map fun p ↦ KrasnerHypermodule.rsmul p.1 p.2) := by
  rfl

/-- Two-sided annihilator hyperideal `Ann_R(M) = {r : R | ∀ m : M, rsmul m r = 0}` of a right
Krasner `R`-hypermodule `M`. -/
def annihilator (R : Type u) (M : Type v) [NonUnitalKrasnerHyperring R]
    [AddCanonicalHypergroup M] [KrasnerHypermodule R M] : Hyperideal R where
  carrier := {r : R | ∀ m : M, KrasnerHypermodule.rsmul m r = 0}
  zero_mem' m := KrasnerHypermodule.rsmul_zero m
  hadd_subset' {a b} ha hb z hz := fun m ↦ by
    have hmem : KrasnerHypermodule.rsmul m z ∈
        KrasnerHypermodule.rsmul m '' HyperAdd.hadd a b := ⟨z, hz, rfl⟩
    rwa [KrasnerHypermodule.rsmul_hadd, ha m, hb m, Polygroup.zero_hadd,
      Set.mem_singleton_iff] at hmem
  neg_mem' {a} ha := fun m ↦ by
    rw [KrasnerHypermodule.rsmul_neg, ha m, Polygroup.neg_zero]
  mul_left_mem' r {a} ha := fun m ↦ by
    rw [KrasnerHypermodule.rsmul_mul, ha (KrasnerHypermodule.rsmul m r)]
  mul_right_mem' {a} r ha := fun m ↦ by
    rw [KrasnerHypermodule.rsmul_mul, ha m, KrasnerHypermodule.zero_rsmul]

/-- Right annihilator hyperideal `Ann_R(m) = {r : R | rsmul m r = 0}` of a single element `m : M`
in a right Krasner `R`-hypermodule `M`. -/
def elemAnnihilator (R : Type u) {M : Type v} [NonUnitalKrasnerHyperring R]
    [AddCanonicalHypergroup M] [KrasnerHypermodule R M] (m : M) : RightHyperideal R where
  carrier := {r : R | KrasnerHypermodule.rsmul m r = 0}
  zero_mem' := KrasnerHypermodule.rsmul_zero m
  hadd_subset' {a b} ha hb z hz := by
    change KrasnerHypermodule.rsmul m z = 0
    have hmem : KrasnerHypermodule.rsmul m z ∈
        KrasnerHypermodule.rsmul m '' HyperAdd.hadd a b := ⟨z, hz, rfl⟩
    rwa [KrasnerHypermodule.rsmul_hadd, ha, hb, Polygroup.zero_hadd,
      Set.mem_singleton_iff] at hmem
  neg_mem' {a} ha := by
    change KrasnerHypermodule.rsmul m (-a) = 0
    rw [KrasnerHypermodule.rsmul_neg, ha, Polygroup.neg_zero]
  mul_right_mem' {a} r ha := by
    change KrasnerHypermodule.rsmul m (a * r) = 0
    rw [KrasnerHypermodule.rsmul_mul, ha, KrasnerHypermodule.zero_rsmul]

/-- Canonical strong `R`-hypermodule evaluation homomorphism `R → M` sending `r ↦ rsmul m r`. -/
def toSpanSingleton (R : Type u) {M : Type v} [NonUnitalKrasnerHyperring R]
    [AddCanonicalHypergroup M] [KrasnerHypermodule R M] (m : M) : HypermoduleHom R R M where
  toFun := KrasnerHypermodule.rsmul m
  map_zero' := KrasnerHypermodule.rsmul_zero m
  image_hadd' := KrasnerHypermodule.rsmul_hadd m
  map_rsmul' := KrasnerHypermodule.rsmul_mul m

/-- A right Krasner `R`-hypermodule `M` is faithful if its annihilator hyperideal vanishes
(`annihilator R M = ⊥`). -/
def IsFaithful (R : Type u) (M : Type v) [NonUnitalKrasnerHyperring R]
    [AddCanonicalHypergroup M] [KrasnerHypermodule R M] : Prop :=
  annihilator R M = ⊥

theorem annihilator_def (R : Type u) (M : Type v) [NonUnitalKrasnerHyperring R]
    [AddCanonicalHypergroup M] [KrasnerHypermodule R M] :
    (annihilator R M : Set R) = {r : R | ∀ m : M, KrasnerHypermodule.rsmul m r = 0} := by
  rfl

theorem elemAnnihilator_def (R : Type u) {M : Type v} [NonUnitalKrasnerHyperring R]
    [AddCanonicalHypergroup M] [KrasnerHypermodule R M] (m : M) :
    (elemAnnihilator R m : Set R) = {r : R | KrasnerHypermodule.rsmul m r = 0} := by
  rfl

theorem isFaithful_def (R : Type u) (M : Type v) [NonUnitalKrasnerHyperring R]
    [AddCanonicalHypergroup M] [KrasnerHypermodule R M] :
    IsFaithful R M = (annihilator R M = ⊥) := by
  rfl

section AnnihilatorSimp
variable {R : Type u} {M : Type v} [NonUnitalKrasnerHyperring R] [AddCanonicalHypergroup M]
  [KrasnerHypermodule R M]

@[simp, grind =] theorem mem_annihilator {r : R} :
    r ∈ annihilator R M ↔ ∀ m : M, KrasnerHypermodule.rsmul m r = 0 := by
  rfl

@[simp, grind =] theorem mem_elemAnnihilator {m : M} {r : R} :
    r ∈ elemAnnihilator R m ↔ KrasnerHypermodule.rsmul m r = 0 := by
  rfl

@[simp, grind =] theorem toSpanSingleton_apply (m : M) (r : R) :
    toSpanSingleton R m r = KrasnerHypermodule.rsmul m r := by
  rfl

@[simp] theorem ker_toSpanSingleton (m : M) :
    (toSpanSingleton R m).ker = rightHyperidealToSubhypermodule (elemAnnihilator R m) := by
  rfl

@[simp] theorem range_toSpanSingleton (m : M) :
    (toSpanSingleton R m).range = Subhypermodule.cyclic R m := by
  rfl

@[simp, grind =] theorem isFaithful_iff : IsFaithful R M ↔ annihilator R M = ⊥ := by
  rfl

end AnnihilatorSimp

/-! ### Section 3: Primitive Hyperideals, `PrimSpectrum`, and Colon Hyperideals -/

/-- A two-sided hyperideal `P` of a non-unital Krasner hyperring `R` is primitive if `P` is the
annihilator `Ann_R(M)` of a simple right Krasner `R`-hypermodule `M`. -/
def IsPrimitive {R : Type u} [NonUnitalKrasnerHyperring R] (P : Hyperideal R) : Prop :=
  ∃ (M : Type u) (_ : AddCanonicalHypergroup M) (_ : KrasnerHypermodule R M),
    KrasnerHypermodule.IsSimple R M ∧ annihilator R M = P

lemma isPrimitive_def {R : Type u} [NonUnitalKrasnerHyperring R] (P : Hyperideal R) :
    IsPrimitive P = ∃ (M : Type u) (_ : AddCanonicalHypergroup M) (_ : KrasnerHypermodule R M),
      KrasnerHypermodule.IsSimple R M ∧ annihilator R M = P := by
  rfl

@[grind =] theorem isPrimitive_iff {R : Type u} [NonUnitalKrasnerHyperring R] {P : Hyperideal R} :
    IsPrimitive P ↔ ∃ (M : Type u) (_ : AddCanonicalHypergroup M) (_ : KrasnerHypermodule R M),
      KrasnerHypermodule.IsSimple R M ∧ annihilator R M = P := by
  rfl

/-- A Krasner hyperring `R` is primitive if its zero two-sided hyperideal `⊥` (`{0}`) is a
primitive hyperideal of `R`. -/
def IsPrimitiveHyperring (R : Type u) [NonUnitalKrasnerHyperring R] : Prop :=
  IsPrimitive (⊥ : Hyperideal R)

lemma isPrimitiveHyperring_def (R : Type u) [NonUnitalKrasnerHyperring R] :
    IsPrimitiveHyperring R = IsPrimitive (⊥ : Hyperideal R) := by
  rfl

@[simp, grind =] theorem isPrimitiveHyperring_iff {R : Type u} [NonUnitalKrasnerHyperring R] :
    IsPrimitiveHyperring R ↔ IsPrimitive (⊥ : Hyperideal R) := by
  rfl

/-- Bundled primitive spectrum `Prim(R)` of a Krasner hyperring `R`, whose points are the
primitive two-sided hyperideals of `R`. -/
@[ext] structure PrimSpectrum (R : Type u) [NonUnitalKrasnerHyperring R] where
  /-- Underlying two-sided hyperideal of `R`. -/
  asHyperideal : Hyperideal R
  /-- Proof that `asHyperideal` is primitive. -/
  isPrimitive : IsPrimitive asHyperideal

namespace PrimSpectrum
variable {R : Type u} [NonUnitalKrasnerHyperring R]

/-- `SetLike` membership coercion on `PrimSpectrum R`, identifying `p` with `p.asHyperideal`. -/
instance instSetLike : SetLike (PrimSpectrum R) R where
  coe p := (p.asHyperideal : Set R)
  coe_injective _ _ h := PrimSpectrum.ext (SetLike.coe_injective h)

/-- Inclusion partial order on `PrimSpectrum R` (`p ≤ q ↔ p.asHyperideal ≤ q.asHyperideal`). -/
instance instPartialOrder : PartialOrder (PrimSpectrum R) :=
  PartialOrder.ofSetLike (PrimSpectrum R)

@[simp] theorem coe_asHyperideal (p : PrimSpectrum R) : (p.asHyperideal : Set R) = p := rfl

@[simp, grind =] theorem mem_asHyperideal {p : PrimSpectrum R} {r : R} :
    r ∈ p.asHyperideal ↔ r ∈ p := Iff.rfl

@[simp, grind =] theorem asHyperideal_le_asHyperideal {p q : PrimSpectrum R} :
    p.asHyperideal ≤ q.asHyperideal ↔ p ≤ q := Iff.rfl

@[simp] theorem asHyperideal_inj {p q : PrimSpectrum R} :
    p.asHyperideal = q.asHyperideal ↔ p = q := ⟨PrimSpectrum.ext, congrArg asHyperideal⟩

/-- Injectivity of `PrimSpectrum.asHyperideal : PrimSpectrum R → Hyperideal R`. -/
theorem asHyperideal_injective : Function.Injective (asHyperideal (R := R)) :=
  fun _ _ ↦ PrimSpectrum.ext

end PrimSpectrum

/-- Two-sided colon hyperideal `rightHyperidealColon m = Ann_R(R ⧸ m) = {r ∈ R | R r ⊆ m}`
associated to a right hyperideal `m` of `R`. -/
def rightHyperidealColon {R : Type u} [NonUnitalKrasnerHyperring R] (m : RightHyperideal R) :
    Hyperideal R :=
  annihilator R (R ⧸ rightHyperidealToSubhypermodule m)

lemma rightHyperidealColon_def {R : Type u} [NonUnitalKrasnerHyperring R] (m : RightHyperideal R) :
    rightHyperidealColon m = annihilator R (R ⧸ rightHyperidealToSubhypermodule m) := by
  rfl

@[simp, grind =] theorem mem_rightHyperidealColon_iff {R : Type u} [NonUnitalKrasnerHyperring R]
    {m : RightHyperideal R} {r : R} :
    r ∈ rightHyperidealColon m ↔ ∀ x : R, x * r ∈ m := by
  rw [rightHyperidealColon_def, mem_annihilator]
  refine ⟨fun h x ↦ ?_, fun h q ↦ Subhypermodule.Quotient.ind (fun x ↦ ?_) q⟩
  · have hx := h (Subhypermodule.Quotient.mk (rightHyperidealToSubhypermodule m) x)
    rwa [Subhypermodule.Quotient.mk_rsmul, KrasnerHypermodule.rsmul_self_eq_mul,
      Subhypermodule.Quotient.mk_eq_zero_iff, mem_rightHyperidealToSubhypermodule] at hx
  · rw [Subhypermodule.Quotient.mk_rsmul, KrasnerHypermodule.rsmul_self_eq_mul,
      Subhypermodule.Quotient.mk_eq_zero_iff, mem_rightHyperidealToSubhypermodule]
    exact h x

end Papers.arxiv_2212_14770
