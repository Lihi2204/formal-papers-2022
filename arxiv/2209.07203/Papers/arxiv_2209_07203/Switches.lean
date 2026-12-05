module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Rybołowicz and Carlos
   Zapata-Carratalá, "Biunit pairs in semiheaps and associated semigroups", arXiv:2209.07203
   (2022-09-15), https://arxiv.org/abs/2209.07203. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.PNat.Basic
public import Papers.arxiv_2209_07203.TwistsWarps

/-!
# Switches, Switch Semigroups, and Switch Monoids

Formalization of the switches and switch-monoid portion of Section 2 ("Twists, Warps and
Switches") of B. Rybołowicz and C. Zapata-Carratalá, *Biunit pairs in semiheaps and associated
semigroups*, `arXiv:2209.07203v1` (2022-09-15).

## Main declarations

- **Switches and switch ternars**: `Papers.«arxiv-2209.07203».IsSwitch`,
  `Papers.«arxiv-2209.07203».IsAddSwitch`, `Papers.«arxiv-2209.07203».isSwitch_def`,
  `Papers.«arxiv-2209.07203».isAddSwitch_def`, `Papers.«arxiv-2209.07203».isSwitch_iff`,
  `Papers.«arxiv-2209.07203».isAddSwitch_iff`, `Papers.«arxiv-2209.07203».switchTernar`,
  `Papers.«arxiv-2209.07203».addSwitchTernar`, `Papers.«arxiv-2209.07203».switchTernar_br`,
  `Papers.«arxiv-2209.07203».addSwitchTernar_br`.
- **Involuted semigroups and groups**: `Papers.«arxiv-2209.07203».starMul_isSwitch`,
  `Papers.«arxiv-2209.07203».group_isSwitch_inv`,
  `Papers.«arxiv-2209.07203».addGroup_isAddSwitch_neg`.
- **Semiheaps from switches and cancellative characterization**:
  `Papers.«arxiv-2209.07203».IsSwitch.semiheap`,
  `Papers.«arxiv-2209.07203».IsAddSwitch.semiheap`,
  `Papers.«arxiv-2209.07203».IsSwitch.semiheap_br`,
  `Papers.«arxiv-2209.07203».IsAddSwitch.semiheap_br`,
  `Papers.«arxiv-2209.07203».isSemiheap_switchTernar_iff_isSwitch`.
- **Constant semigroups and non-injective witness**:
  `Papers.«arxiv-2209.07203».constSemigroup`, `Papers.«arxiv-2209.07203».constSemigroup_mul`,
  `Papers.«arxiv-2209.07203».constSemigroup_isSwitch_iff`,
  `Papers.«arxiv-2209.07203».constSwitchSemiheap`,
  `Papers.«arxiv-2209.07203».constSwitchSemiheap_br`,
  `Papers.«arxiv-2209.07203».const_switchTernar_semiheap`,
  `Papers.«arxiv-2209.07203».erratum_exm_strong_counterexample`.
- **Abelian semigroups, middle-shift switches, and warps**:
  `Papers.«arxiv-2209.07203».commSemigroup_isSwitch_id`,
  `Papers.«arxiv-2209.07203».addCommSemigroup_isAddSwitch_id`,
  `Papers.«arxiv-2209.07203».commSemigroup_idSemiheap`,
  `Papers.«arxiv-2209.07203».commSemigroup_idSemiheap_br`,
  `Papers.«arxiv-2209.07203».commSemigroup_isSwitch_iff_isWarp_idSemiheap`,
  `Papers.«arxiv-2209.07203».isSwitch_middleShift_retract`,
  `Papers.«arxiv-2209.07203».isSwitch_retract_of_isWarp_of_isAbelian`.
- **Switches on monoids**: `Papers.«arxiv-2209.07203».IsSwitch.map_mul_map`,
  `Papers.«arxiv-2209.07203».IsSwitch.isAntiMonoidHom_iff_eq_one`,
  `Papers.«arxiv-2209.07203».IsSwitch.mul_map_one_eq_one`,
  `Papers.«arxiv-2209.07203».IsSwitch.map_one_mul_eq_one`,
  `Papers.«arxiv-2209.07203».IsSwitch.unitOfMapEqOne`,
  `Papers.«arxiv-2209.07203».IsSwitch.val_unitOfMapEqOne`,
  `Papers.«arxiv-2209.07203».IsSwitch.val_inv_unitOfMapEqOne`,
  `Papers.«arxiv-2209.07203».IsSwitch.isUnit_of_map_eq_one`,
  `Papers.«arxiv-2209.07203».IsSwitch.unitInv_eq_map_one`,
  `Papers.«arxiv-2209.07203».IsSwitch.map_mul_of_map_eq_one`,
  `Papers.«arxiv-2209.07203».IsSwitch.map_mul_map_of_map_eq_one`,
  `Papers.«arxiv-2209.07203».IsSwitch.comm_unit_of_map_eq_one`,
  `Papers.«arxiv-2209.07203».IsSwitch.comm_unitInv_of_map_eq_one`,
  `Papers.«arxiv-2209.07203».IsSwitch.map_zpow_of_map_eq_one`,
  `Papers.«arxiv-2209.07203».IsSwitch.equivOfMapEqOne`,
  `Papers.«arxiv-2209.07203».IsSwitch.equivOfMapEqOne_apply`,
  `Papers.«arxiv-2209.07203».IsSwitch.equivOfMapEqOne_symm_apply`,
  `Papers.«arxiv-2209.07203».IsSwitch.bijective_of_map_eq_one`.
- **Concrete monoid and additive semigroup switches**:
  `Papers.«arxiv-2209.07203».commSemigroup_isSwitch_mul_left`,
  `Papers.«arxiv-2209.07203».addCommSemigroup_isAddSwitch_add_left`,
  `Papers.«arxiv-2209.07203».commMonoid_isSwitch_inv_mul`,
  `Papers.«arxiv-2209.07203».commMonoid_invMulSwitchSemiheap`,
  `Papers.«arxiv-2209.07203».commMonoid_invMulSwitch_br`,
  `Papers.«arxiv-2209.07203».pnat_isSwitch_add`,
  `Papers.«arxiv-2209.07203».pnat_not_surjective_add`,
  `Papers.«arxiv-2209.07203».nat_isSwitch_add`.

## Source correspondence

`Biunitpairs_arxiv.tex` (`arXiv:2209.07203v1`, `\label{sec:t-w-s}`,
lines 685–864):
- `\label{def:switch}`: `Papers.«arxiv-2209.07203».IsSwitch`,
  `Papers.«arxiv-2209.07203».IsAddSwitch`, `Papers.«arxiv-2209.07203».isSwitch_def`,
  `Papers.«arxiv-2209.07203».isAddSwitch_def`, `Papers.«arxiv-2209.07203».isSwitch_iff`,
  `Papers.«arxiv-2209.07203».isAddSwitch_iff`, `Papers.«arxiv-2209.07203».switchTernar`,
  `Papers.«arxiv-2209.07203».addSwitchTernar`, `Papers.«arxiv-2209.07203».switchTernar_br`,
  `Papers.«arxiv-2209.07203».addSwitchTernar_br`.
- `\label{exm:involutedsg}`: `Papers.«arxiv-2209.07203».starMul_isSwitch`,
  `Papers.«arxiv-2209.07203».group_isSwitch_inv`,
  `Papers.«arxiv-2209.07203».addGroup_isAddSwitch_neg`.
- `\label{lem:sg-to-sh}`: `Papers.«arxiv-2209.07203».IsSwitch.semiheap`,
  `Papers.«arxiv-2209.07203».IsAddSwitch.semiheap`,
  `Papers.«arxiv-2209.07203».IsSwitch.semiheap_br`,
  `Papers.«arxiv-2209.07203».IsAddSwitch.semiheap_br`.
- `\label{lem:equiv-sg-sh}`: `Papers.«arxiv-2209.07203».isSemiheap_switchTernar_iff_isSwitch`.
- `\label{exm:strong}`: `Papers.«arxiv-2209.07203».constSemigroup`,
  `Papers.«arxiv-2209.07203».constSemigroup_mul`,
  `Papers.«arxiv-2209.07203».constSemigroup_isSwitch_iff`,
  `Papers.«arxiv-2209.07203».constSwitchSemiheap`,
  `Papers.«arxiv-2209.07203».constSwitchSemiheap_br`,
  `Papers.«arxiv-2209.07203».const_switchTernar_semiheap`,
  `Papers.«arxiv-2209.07203».erratum_exm_strong_counterexample`.
- `\label{exm:ab:raw}`: `Papers.«arxiv-2209.07203».commSemigroup_isSwitch_id`,
  `Papers.«arxiv-2209.07203».addCommSemigroup_isAddSwitch_id`,
  `Papers.«arxiv-2209.07203».commSemigroup_idSemiheap`,
  `Papers.«arxiv-2209.07203».commSemigroup_idSemiheap_br`.
- `\label{lem:imp:switch}`: `Papers.«arxiv-2209.07203».isSwitch_middleShift_retract`.
- `\label{lem:cor-switch-warp}`:
  `Papers.«arxiv-2209.07203».commSemigroup_isSwitch_iff_isWarp_idSemiheap`.
- Unlabeled lemma on involutive warps in abelian semiheaps (lines 784–795):
  `Papers.«arxiv-2209.07203».isSwitch_retract_of_isWarp_of_isAbelian`.
- `\label{prop:sg:list}` (`\label{lem:-sg:en:1}`–`\label{lem:-sg:en:6}`):
  `Papers.«arxiv-2209.07203».IsSwitch.map_mul_map`,
  `Papers.«arxiv-2209.07203».IsSwitch.isAntiMonoidHom_iff_eq_one`,
  `Papers.«arxiv-2209.07203».IsSwitch.mul_map_one_eq_one`,
  `Papers.«arxiv-2209.07203».IsSwitch.map_one_mul_eq_one`,
  `Papers.«arxiv-2209.07203».IsSwitch.unitOfMapEqOne`,
  `Papers.«arxiv-2209.07203».IsSwitch.val_unitOfMapEqOne`,
  `Papers.«arxiv-2209.07203».IsSwitch.val_inv_unitOfMapEqOne`,
  `Papers.«arxiv-2209.07203».IsSwitch.isUnit_of_map_eq_one`,
  `Papers.«arxiv-2209.07203».IsSwitch.unitInv_eq_map_one`,
  `Papers.«arxiv-2209.07203».IsSwitch.map_mul_of_map_eq_one`,
  `Papers.«arxiv-2209.07203».IsSwitch.map_mul_map_of_map_eq_one`,
  `Papers.«arxiv-2209.07203».IsSwitch.comm_unit_of_map_eq_one`,
  `Papers.«arxiv-2209.07203».IsSwitch.comm_unitInv_of_map_eq_one`,
  `Papers.«arxiv-2209.07203».IsSwitch.map_zpow_of_map_eq_one`,
  `Papers.«arxiv-2209.07203».IsSwitch.equivOfMapEqOne`,
  `Papers.«arxiv-2209.07203».IsSwitch.equivOfMapEqOne_apply`,
  `Papers.«arxiv-2209.07203».IsSwitch.equivOfMapEqOne_symm_apply`,
  `Papers.«arxiv-2209.07203».IsSwitch.bijective_of_map_eq_one`.
- Unlabeled examples on invertible elements in commutative monoids and additive shifts on
  positive/natural numbers (lines 857–862):
  `Papers.«arxiv-2209.07203».commSemigroup_isSwitch_mul_left`,
  `Papers.«arxiv-2209.07203».addCommSemigroup_isAddSwitch_add_left`,
  `Papers.«arxiv-2209.07203».commMonoid_isSwitch_inv_mul`,
  `Papers.«arxiv-2209.07203».commMonoid_invMulSwitchSemiheap`,
  `Papers.«arxiv-2209.07203».commMonoid_invMulSwitch_br`,
  `Papers.«arxiv-2209.07203».pnat_isSwitch_add`,
  `Papers.«arxiv-2209.07203».pnat_not_surjective_add`,
  `Papers.«arxiv-2209.07203».nat_isSwitch_add`.
-/

public section

namespace Papers.arxiv_2209_07203

/-! ### Section 1: Switches and Induced Semiheaps -/

/-- A map `φ : S → S` on a multiplicative type `S` is a *switch* if
`φ (a * φ b * c) = φ c * b * φ a` for all `a, b, c : S`. -/
@[expose, to_additive IsAddSwitch
  /-- A map `φ : S → S` on an additive type `S` is an additive *switch* if
  `φ (a + φ b + c) = φ c + b + φ a` for all `a, b, c : S`. -/]
def IsSwitch {S : Type*} [Mul S] (φ : S → S) : Prop :=
  ∀ a b c : S, φ (a * φ b * c) = φ c * b * φ a

/-- Definitional characterization of `IsSwitch`. -/
@[to_additive isAddSwitch_def /-- Definitional characterization of `IsAddSwitch`. -/]
theorem isSwitch_def {S : Type*} [Mul S] (φ : S → S) :
    IsSwitch φ ↔ ∀ a b c : S, φ (a * φ b * c) = φ c * b * φ a := Iff.rfl

/-- Characterization of `IsSwitch` as `φ (a * φ b * c) = φ c * b * φ a`. -/
@[to_additive isAddSwitch_iff
  /-- Characterization of `IsAddSwitch` as `φ (a + φ b + c) = φ c + b + φ a`. -/, simp, grind =]
theorem isSwitch_iff {S : Type*} [Mul S] {φ : S → S} :
    IsSwitch φ ↔ ∀ a b c : S, φ (a * φ b * c) = φ c * b * φ a := Iff.rfl

/-- Equips a multiplicative type `S` and map `φ : S → S` with the ternary bracket
`(a, b, c) ↦ a * φ b * c`. -/
@[expose, to_additive addSwitchTernar
  /-- Equips an additive type `S` and map `φ : S → S` with the ternary bracket
  `(a, b, c) ↦ a + φ b + c`. -/, instance_reducible]
def switchTernar (S : Type*) [Mul S] (φ : S → S) : Ternar S where
  br a b c := a * φ b * c

/-- Evaluation of the ternary bracket on `switchTernar S φ`. -/
@[to_additive addSwitchTernar_br
  /-- Evaluation of the ternary bracket on `addSwitchTernar S φ`. -/]
theorem switchTernar_br {S : Type*} [Mul S] (φ : S → S) (a b c : S) :
    (switchTernar S φ).br a b c = a * φ b * c := rfl

/-- Every switch `φ` on a semigroup `S` induces a `Semiheap` structure on `S` with ternary
bracket `(a, b, c) ↦ a * φ b * c`. -/
@[expose, to_additive
  /-- Every additive switch `φ` on an additive semigroup `S` induces a `Semiheap` structure on
  `S` with ternary bracket `(a, b, c) ↦ a + φ b + c`. -/, instance_reducible]
def IsSwitch.semiheap {S : Type*} [Semigroup S] {φ : S → S} (hφ : IsSwitch φ) : Semiheap S where
  toTernar := switchTernar S φ
  br_assoc_left a b c d e := by
    change (a * φ b * c) * φ d * e = a * φ (d * φ c * b) * e
    rw [hφ d c b]
    simp only [mul_assoc]
  br_assoc_right a b c d e := by
    change (a * φ b * c) * φ d * e = a * φ b * (c * φ d * e)
    simp only [mul_assoc]

/-- Evaluation of the ternary bracket on `IsSwitch.semiheap`. -/
@[to_additive /-- Evaluation of the ternary bracket on `IsAddSwitch.semiheap`. -/]
theorem IsSwitch.semiheap_br {S : Type*} [Semigroup S] {φ : S → S} (hφ : IsSwitch φ)
    (a b c : S) :
    @Ternar.br S hφ.semiheap.toTernar a b c = a * φ b * c := rfl

/-- If a semigroup `S` admits elements `l, r : S` such that left multiplication by `l` and right
multiplication by `r` are injective, then `switchTernar S φ` extends to a `Semiheap`
structure on `S` if and only if `φ` is a switch. -/
theorem isSemiheap_switchTernar_iff_isSwitch {S : Type*} [Semigroup S] {l r : S}
    (hl : Function.Injective (l * ·)) (hr : Function.Injective (· * r)) (φ : S → S) :
    Nonempty { s : Semiheap S // s.toTernar = switchTernar S φ } ↔ IsSwitch φ := by
  refine ⟨?_, fun hφ ↦ ⟨⟨hφ.semiheap, rfl⟩⟩⟩
  rintro ⟨⟨s, hs⟩⟩ a b c
  have hbr : ∀ x y z : S, @Ternar.br S s.toTernar x y z = x * φ y * z := by
    intro x y z
    rw [hs, switchTernar_br]
  have hassoc := s.br_assoc_left l c b a r
  rw [hbr, hbr, hbr, hbr] at hassoc
  apply hl
  apply hr
  simpa only [mul_assoc] using hassoc.symm

/-! ### Section 2: Involuted Semigroup and Group Switches -/

/-- In any involuted semigroup `(S, *, star)`, the involution `star : S → S` is a switch. -/
theorem starMul_isSwitch {S : Type*} [Semigroup S] [StarMul S] : IsSwitch (star : S → S) := by
  intro a b c
  simp only [star_mul, star_star, mul_assoc]

/-- In any group `G`, the inversion map `x ↦ x⁻¹` is a switch. -/
@[to_additive addGroup_isAddSwitch_neg
  /-- In any additive group `G`, the negation map `x ↦ -x` is an additive switch. -/]
theorem group_isSwitch_inv {G : Type*} [Group G] : IsSwitch (Inv.inv : G → G) := by
  intro a b c
  simp only [mul_inv_rev, inv_inv, mul_assoc]

/-! ### Section 3: Constant Semigroups and Non-Injective Counterexample -/

/-- Equips a type `S` with the constant semigroup multiplication `(x, y) ↦ c` for a fixed element
`c : S`. -/
@[expose, instance_reducible]
def constSemigroup (S : Type*) (c : S) : Semigroup S where
  mul _ _ := c
  mul_assoc _ _ _ := rfl

/-- Multiplication in `constSemigroup S c` is constantly `c`. -/
theorem constSemigroup_mul {S : Type*} (c x y : S) : (constSemigroup S c).mul x y = c := rfl

private theorem const_hMul {S : Type*} (c x y : S) :
    @HMul.hMul S S S (@instHMul S (constSemigroup S c).toMul) x y = c := rfl

/-- For the constant semigroup `constSemigroup S c`, a map `f : S → S` is a switch if and only
if `f c = c`. -/
theorem constSemigroup_isSwitch_iff {S : Type*} (c : S) (f : S → S) :
    @IsSwitch S (constSemigroup S c).toMul f ↔ f c = c := by
  rw [@isSwitch_iff S (constSemigroup S c).toMul f]
  simp only [const_hMul]
  exact ⟨fun h ↦ h c c c, fun h _ _ _ ↦ h⟩

/-- On the constant semigroup `constSemigroup S c`, the ternary operation `switchTernar`
associated to *any* map `f : S → S` (whether or not `f c = c`) forms a `Semiheap` with constant
bracket `c`. -/
@[expose, instance_reducible]
def constSwitchSemiheap {S : Type*} (c : S) (f : S → S) : Semiheap S where
  toTernar := @switchTernar S (constSemigroup S c).toMul f
  br_assoc_left _ _ _ _ _ := rfl
  br_assoc_right _ _ _ _ _ := rfl

/-- Evaluation of the ternary bracket on `constSwitchSemiheap c f`. -/
theorem constSwitchSemiheap_br {S : Type*} (c : S) (f : S → S) (x y z : S) :
    (constSwitchSemiheap c f).br x y z = c := rfl

/-- For every `c : S` and *every* `f : S → S`, `@switchTernar S (constSemigroup S c).toMul f`
extends to a `Semiheap` structure on `S`. -/
theorem const_switchTernar_semiheap {S : Type*} (c : S) (f : S → S) :
    Nonempty { s : Semiheap S // s.toTernar = @switchTernar S (constSemigroup S c).toMul f } :=
  ⟨⟨constSwitchSemiheap c f, rfl⟩⟩

/-- On `Fin 2` equipped with `constSemigroup (Fin 2) 0` and the constant map `f := fun _ ↦ 1`,
neither left nor right multiplication by any element is injective, `(Fin 2, [-,-,-]^f)` extends
to a `Semiheap`, and yet `f` is not a switch (`f 0 = 1 ≠ 0`). -/
theorem erratum_exm_strong_counterexample :
    (∀ l : Fin 2, ¬ Function.Injective ((constSemigroup (Fin 2) 0).mul l)) ∧
    (∀ r : Fin 2, ¬ Function.Injective (fun s ↦ (constSemigroup (Fin 2) 0).mul s r)) ∧
    Nonempty { s : Semiheap (Fin 2) //
      s.toTernar =
        @switchTernar (Fin 2) (constSemigroup (Fin 2) 0).toMul (fun _ ↦ (1 : Fin 2)) } ∧
    ¬ @IsSwitch (Fin 2) (constSemigroup (Fin 2) 0).toMul (fun _ ↦ (1 : Fin 2)) := by
  refine ⟨fun l hinj ↦ ?_, fun r hinj ↦ ?_, const_switchTernar_semiheap 0 _, ?_⟩
  · have h01 : (0 : Fin 2) = 1 := hinj rfl
    exact absurd h01 (by decide)
  · have h01 : (0 : Fin 2) = 1 := hinj rfl
    exact absurd h01 (by decide)
  · rw [constSemigroup_isSwitch_iff]
    decide

/-! ### Section 4: Abelian Semigroups, Middle-Shift Switches, and Warps -/

/-- On any commutative semigroup `S`, the identity map is a switch. -/
@[to_additive addCommSemigroup_isAddSwitch_id
  /-- On any additive commutative semigroup `S`, the identity map is an additive switch. -/]
theorem commSemigroup_isSwitch_id {S : Type*} [CommSemigroup S] :
    IsSwitch (_root_.id : S → S) := by
  intro a b c
  change a * b * c = c * b * a
  rw [mul_comm (a * b) c, mul_comm a b, mul_assoc]

/-- Semiheap structure on a commutative semigroup `S` induced by the identity switch, with
bracket `(a, b, c) ↦ a * b * c`. -/
@[expose, instance_reducible]
def commSemigroup_idSemiheap (S : Type*) [CommSemigroup S] : Semiheap S :=
  (commSemigroup_isSwitch_id (S := S)).semiheap

/-- Evaluation of the bracket on `commSemigroup_idSemiheap S`. -/
theorem commSemigroup_idSemiheap_br {S : Type*} [CommSemigroup S] (a b c : S) :
    (commSemigroup_idSemiheap S).br a b c = a * b * c := rfl

/-- On a commutative semigroup `S`, a map `φ : S → S` is a switch if and only if `φ` is a warp
of `commSemigroup_idSemiheap S`. -/
theorem commSemigroup_isSwitch_iff_isWarp_idSemiheap {S : Type*} [CommSemigroup S] (φ : S → S) :
    IsSwitch φ ↔ @IsWarp S (commSemigroup_idSemiheap S).toTernar φ := by
  rw [isSwitch_iff, @isWarp_iff S (commSemigroup_idSemiheap S).toTernar φ]
  have hcomm : ∀ x y z : S, x * y * z = z * y * x := by
    intro x y z
    rw [mul_comm (x * y) z, mul_comm x y, mul_assoc]
  refine ⟨fun h a b c ↦ ?_, fun h a b c ↦ ?_⟩
  · change φ (a * φ b * c) = φ a * b * φ c
    rw [h a b c, hcomm]
  · have habc : φ (a * φ b * c) = φ a * b * φ c := h a b c
    rw [habc, hcomm]

private theorem retractSemigroup_hMul {S : Type*} [Semiheap S] (a x y : S) :
    @HMul.hMul S S S (@instHMul S (Semiheap.retractSemigroup S a).toMul) x y =
      Ternar.br x a y :=
  Semiheap.retractSemigroup_mul a x y

/-- In a semiheap `S`, if elements `e, a : S` satisfy
`⁅e, a, x⁆ = ⁅a, e, x⁆ = ⁅x, e, a⁆ = ⁅x, a, e⁆` for all `x : S`, then `Ternar.middleShift e e` is
a switch for the retract semigroup `Semiheap.retractSemigroup S a`. -/
theorem isSwitch_middleShift_retract {S : Type*} [Semiheap S] {e a : S}
    (h : ∀ x : S, Ternar.br e a x = Ternar.br a e x ∧
      Ternar.br a e x = Ternar.br x e a ∧ Ternar.br x e a = Ternar.br x a e) :
    @IsSwitch S (Semiheap.retractSemigroup S a).toMul (Ternar.middleShift e e) := by
  rw [@isSwitch_iff S (Semiheap.retractSemigroup S a).toMul (Ternar.middleShift e e)]
  intro x y z
  simp only [retractSemigroup_hMul, Ternar.middleShift_apply]
  let w := Ternar.br (Ternar.br e z e) a y
  calc Ternar.br e (Ternar.br (Ternar.br x a (Ternar.br e y e)) a z) e
    _ = Ternar.br (Ternar.br e z a) (Ternar.br x a (Ternar.br e y e)) e :=
        (Semiheap.br_assoc_left e z a (Ternar.br x a (Ternar.br e y e)) e).symm
    _ = Ternar.br (Ternar.br e z a) (Ternar.br e y e) (Ternar.br a x e) :=
        Semiheap.br_assoc_mid_right (Ternar.br e z a) (Ternar.br e y e) a x e
    _ = Ternar.br (Ternar.br (Ternar.br e z a) e y) e (Ternar.br a x e) :=
        (Semiheap.br_assoc_left (Ternar.br e z a) e y e (Ternar.br a x e)).symm
    _ = Ternar.br (Ternar.br e z (Ternar.br a e y)) e (Ternar.br a x e) := by
        rw [Semiheap.br_assoc_right e z a e y]
    _ = Ternar.br (Ternar.br e z (Ternar.br e a y)) e (Ternar.br a x e) := by
        rw [← (h y).1]
    _ = Ternar.br w e (Ternar.br a x e) := by
        dsimp only [w]
        rw [← Semiheap.br_assoc_right e z e a y]
    _ = Ternar.br (Ternar.br w e a) x e := (Semiheap.br_assoc_right w e a x e).symm
    _ = Ternar.br (Ternar.br w a e) x e := by rw [(h w).2.2]
    _ = Ternar.br w a (Ternar.br e x e) := Semiheap.br_assoc_right w a e x e

/-- In an abelian semiheap `S`, any involutive warp `φ : S → S` fixing `e : S` (`φ e = e`) is a
switch for the retract semigroup `Semiheap.retractSemigroup S e`. -/
theorem isSwitch_retract_of_isWarp_of_isAbelian {S : Type*} [Semiheap S] [Semiheap.IsAbelian S]
    {φ : S → S} {e : S} (hφ : IsWarp φ) (hinv : Function.Involutive φ) (he : φ e = e) :
    @IsSwitch S (Semiheap.retractSemigroup S e).toMul φ := by
  rw [@isSwitch_iff S (Semiheap.retractSemigroup S e).toMul φ]
  have hw := isWarp_iff.mp hφ
  intro a b c
  simp only [retractSemigroup_hMul]
  have hmid : Ternar.br e (φ b) e = φ (Ternar.br e b e) := by
    calc Ternar.br e (φ b) e
      _ = Ternar.br (φ e) (φ b) (φ e) := by rw [he]
      _ = φ (Ternar.br e (φ (φ b)) e) := (hw e (φ b) e).symm
      _ = φ (Ternar.br e b e) := by rw [hinv b]
  calc φ (Ternar.br (Ternar.br a e (φ b)) e c)
    _ = φ (Ternar.br a (Ternar.br e (φ b) e) c) := by rw [Semiheap.br_assoc_left a e (φ b) e c]
    _ = φ (Ternar.br a (φ (Ternar.br e b e)) c) := by rw [hmid]
    _ = Ternar.br (φ a) (Ternar.br e b e) (φ c) := hw a (Ternar.br e b e) c
    _ = Ternar.br (φ c) (Ternar.br e b e) (φ a) := Semiheap.IsAbelian.br_comm _ _ _
    _ = Ternar.br (Ternar.br (φ c) e b) e (φ a) :=
        (Semiheap.br_assoc_left (φ c) e b e (φ a)).symm

/-! ### Section 5: Properties of Switches on Monoids -/

namespace IsSwitch

section Monoid

variable {S : Type*} [Monoid S] {φ : S → S}

/-- For any switch `φ` on a monoid `S`, `φ a * φ b = φ (b * φ 1 * a)` for all `a, b : S`. -/
theorem map_mul_map (hφ : IsSwitch φ) (a b : S) :
    φ a * φ b = φ (b * φ 1 * a) := by
  simpa only [mul_one] using (hφ b 1 a).symm

/-- Given a switch `φ` on a monoid `S` and `u : S` with `φ u = 1`, `φ` is an involutive monoid
anti-endomorphism (`φ 1 = 1`, `φ (a * b) = φ b * φ a`, and `Function.Involutive φ`) if and only
if `u = 1`. -/
theorem isAntiMonoidHom_iff_eq_one (hφ : IsSwitch φ) {u : S} (hu : φ u = 1) :
    (φ 1 = 1 ∧ (∀ a b : S, φ (a * b) = φ b * φ a) ∧ Function.Involutive φ) ↔ u = 1 := by
  refine ⟨fun ⟨h1, _, hinv⟩ ↦ ?_, fun hu1 ↦ ?_⟩
  · calc u = φ (φ u) := (hinv u).symm
      _ = φ 1 := by rw [hu]
      _ = 1 := h1
  · have h1 : φ 1 = 1 := hu1 ▸ hu
    refine ⟨h1, fun a b ↦ ?_, fun b ↦ ?_⟩
    · calc φ (a * b)
        _ = φ (a * φ 1 * b) := by rw [h1, mul_one]
        _ = φ b * 1 * φ a := hφ a 1 b
        _ = φ b * φ a := by rw [mul_one]
    · calc φ (φ b)
        _ = φ (1 * φ b * 1) := by rw [one_mul, mul_one]
        _ = φ 1 * b * φ 1 := hφ 1 b 1
        _ = b := by rw [h1, one_mul, mul_one]

/-- If `φ` is a switch on a monoid `S` and `φ u = 1`, then `u * φ 1 = 1`. -/
theorem mul_map_one_eq_one (hφ : IsSwitch φ) {u : S} (hu : φ u = 1) :
    u * φ 1 = 1 := by
  calc u * φ 1
    _ = φ u * u * φ 1 := by rw [hu, one_mul]
    _ = φ (1 * φ u * u) := (hφ 1 u u).symm
    _ = 1 := by rw [hu, mul_one, one_mul, hu]

/-- If `φ` is a switch on a monoid `S` and `φ u = 1`, then `φ 1 * u = 1`. -/
theorem map_one_mul_eq_one (hφ : IsSwitch φ) {u : S} (hu : φ u = 1) :
    φ 1 * u = 1 := by
  calc φ 1 * u
    _ = φ 1 * u * φ u := by rw [hu, mul_one]
    _ = φ (u * φ u * 1) := (hφ u u 1).symm
    _ = 1 := by rw [hu, mul_one, mul_one, hu]

/-- Bundles `u : S` satisfying `φ u = 1` under a switch `φ` on a monoid `S` as a unit `Sˣ` with
explicit inverse `φ 1`. -/
@[expose]
def unitOfMapEqOne (hφ : IsSwitch φ) {u : S} (hu : φ u = 1) : Sˣ where
  val := u
  inv := φ 1
  val_inv := hφ.mul_map_one_eq_one hu
  inv_val := hφ.map_one_mul_eq_one hu

@[simp, grind =]
theorem val_unitOfMapEqOne (hφ : IsSwitch φ) {u : S} (hu : φ u = 1) :
    (↑(hφ.unitOfMapEqOne hu) : S) = u := rfl

@[simp, grind =]
theorem val_inv_unitOfMapEqOne (hφ : IsSwitch φ) {u : S} (hu : φ u = 1) :
    (↑(hφ.unitOfMapEqOne hu)⁻¹ : S) = φ 1 := rfl

/-- If `φ` is a switch on a monoid `S` and `φ u = 1`, then `u` is a unit of `S`. -/
theorem isUnit_of_map_eq_one (hφ : IsSwitch φ) {u : S} (hu : φ u = 1) : IsUnit u :=
  (hφ.unitOfMapEqOne hu).isUnit

/-- For a switch `φ` on a monoid `S` with `φ u = 1`, the inverse of `(hφ.isUnit_of_map_eq_one
hu).unit` coerces to `φ 1`. -/
theorem unitInv_eq_map_one (hφ : IsSwitch φ) {u : S} (hu : φ u = 1) :
    (↑(hφ.isUnit_of_map_eq_one hu).unit⁻¹ : S) = φ 1 := by
  have heq : (hφ.isUnit_of_map_eq_one hu).unit = hφ.unitOfMapEqOne hu := by
    ext
    exact IsUnit.unit_spec (hφ.isUnit_of_map_eq_one hu)
  rw [heq, val_inv_unitOfMapEqOne]

/-- If `φ` is a switch on a monoid `S` and `φ u = 1`, then `φ (a * b) = φ b * u * φ a` for all
`a, b : S`. -/
theorem map_mul_of_map_eq_one (hφ : IsSwitch φ) {u : S} (hu : φ u = 1) (a b : S) :
    φ (a * b) = φ b * u * φ a := by
  calc φ (a * b)
    _ = φ (a * φ u * b) := by rw [hu, mul_one]
    _ = φ b * u * φ a := hφ a u b

/-- If `φ` is a switch on a monoid `S` and `φ u = 1`, then
`φ a * φ b = φ (b * ↑(hφ.isUnit_of_map_eq_one hu).unit⁻¹ * a)` for all `a, b : S`. -/
theorem map_mul_map_of_map_eq_one (hφ : IsSwitch φ) {u : S} (hu : φ u = 1) (a b : S) :
    φ a * φ b = φ (b * ↑(hφ.isUnit_of_map_eq_one hu).unit⁻¹ * a) := by
  rw [hφ.unitInv_eq_map_one hu]
  exact hφ.map_mul_map a b

/-- If `φ` is a switch on a monoid `S` and `φ u = 1`, then `φ` exchanges left and right
multiplication by `φ 1` and by `u`: for every `a : S`, `φ a * φ 1 = φ (φ 1 * a)`,
`φ 1 * φ a = φ (a * φ 1)`, `φ (u * a) = φ a * u`, and `φ (a * u) = u * φ a`. -/
theorem comm_unit_of_map_eq_one (hφ : IsSwitch φ) {u : S} (hu : φ u = 1) (a : S) :
    φ a * φ 1 = φ (φ 1 * a) ∧
    φ 1 * φ a = φ (a * φ 1) ∧
    φ (u * a) = φ a * u ∧
    φ (a * u) = u * φ a := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [one_mul] using hφ.map_mul_map a 1
  · simpa only [mul_one] using hφ.map_mul_map 1 a
  · simpa only [hu, mul_one] using hφ.map_mul_of_map_eq_one hu u a
  · simpa only [hu, one_mul] using hφ.map_mul_of_map_eq_one hu a u

/-- Unit-inverse formulation of `IsSwitch.comm_unit_of_map_eq_one` with
`↑(hφ.isUnit_of_map_eq_one hu).unit⁻¹` in place of `φ 1`. -/
theorem comm_unitInv_of_map_eq_one (hφ : IsSwitch φ) {u : S} (hu : φ u = 1) (a : S) :
    φ a * ↑(hφ.isUnit_of_map_eq_one hu).unit⁻¹ =
      φ (↑(hφ.isUnit_of_map_eq_one hu).unit⁻¹ * a) ∧
    ↑(hφ.isUnit_of_map_eq_one hu).unit⁻¹ * φ a =
      φ (a * ↑(hφ.isUnit_of_map_eq_one hu).unit⁻¹) ∧
    φ (u * a) = φ a * u ∧
    φ (a * u) = u * φ a := by
  rw [hφ.unitInv_eq_map_one hu]
  exact hφ.comm_unit_of_map_eq_one hu a

/-- If `φ` is a switch on a monoid `S` and `φ u = 1`, then for every integer `n : ℤ`,
`φ ↑(U ^ n) = ↑(U ^ (n - 1))`, where `U := (hφ.isUnit_of_map_eq_one hu).unit`. -/
theorem map_zpow_of_map_eq_one (hφ : IsSwitch φ) {u : S} (hu : φ u = 1) (n : ℤ) :
    φ ↑((hφ.isUnit_of_map_eq_one hu).unit ^ n) =
      ↑((hφ.isUnit_of_map_eq_one hu).unit ^ (n - 1)) := by
  let U : Sˣ := (hφ.isUnit_of_map_eq_one hu).unit
  have hU : (↑U : S) = u := IsUnit.unit_spec (hφ.isUnit_of_map_eq_one hu)
  have hUinv : (↑U⁻¹ : S) = φ 1 := hφ.unitInv_eq_map_one hu
  change φ ↑(U ^ n) = ↑(U ^ (n - 1))
  induction n using Int.induction_on with
  | zero =>
    simp only [zpow_zero, Units.val_one, zero_sub, zpow_neg, zpow_one, hUinv]
  | succ k ih =>
    have hstep : (↑(U ^ ((k : ℤ) + 1)) : S) = ↑(U ^ (k : ℤ)) * u := by
      rw [zpow_add_one, Units.val_mul, hU]
    rw [hstep, (hφ.comm_unit_of_map_eq_one hu _).2.2.2, ih, ← hU, ← Units.val_mul,
      ← zpow_one_add]
    have hexp : (1 : ℤ) + ((k : ℤ) - 1) = (k : ℤ) + 1 - 1 := by omega
    rw [hexp]
  | pred k ih =>
    have hstep : (↑(U ^ (-(k : ℤ) - 1)) : S) = ↑(U ^ (-(k : ℤ))) * φ 1 := by
      rw [zpow_sub_one, Units.val_mul, hUinv]
    rw [hstep, ← (hφ.comm_unit_of_map_eq_one hu _).2.1, ih, ← hUinv, ← Units.val_mul,
      ← zpow_neg_one, ← zpow_add]
    have hexp : (-1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) - 1 - 1 := by omega
    rw [hexp]

/-- Every switch `φ` on a monoid `S` admitting `u : S` with `φ u = 1` defines a self-equivalence
`S ≃ S` with explicit inverse `a ↦ u * φ a * u`. -/
@[expose]
def equivOfMapEqOne (hφ : IsSwitch φ) {u : S} (hu : φ u = 1) : S ≃ S where
  toFun := φ
  invFun a := u * φ a * u
  left_inv a := by
    have hφφ : φ (φ a) = φ 1 * a * φ 1 := by
      calc φ (φ a)
        _ = φ (1 * φ a * 1) := by rw [one_mul, mul_one]
        _ = φ 1 * a * φ 1 := hφ 1 a 1
    calc u * φ (φ a) * u
      _ = u * (φ 1 * a * φ 1) * u := by rw [hφφ]
      _ = (u * φ 1) * a * (φ 1 * u) := by simp only [mul_assoc]
      _ = a := by rw [hφ.mul_map_one_eq_one hu, hφ.map_one_mul_eq_one hu, one_mul, mul_one]
  right_inv a := by
    calc φ (u * φ a * u)
      _ = φ u * a * φ u := hφ u a u
      _ = a := by rw [hu, one_mul, mul_one]

@[simp, grind =]
theorem equivOfMapEqOne_apply (hφ : IsSwitch φ) {u : S} (hu : φ u = 1) (a : S) :
    hφ.equivOfMapEqOne hu a = φ a := rfl

@[simp, grind =]
theorem equivOfMapEqOne_symm_apply (hφ : IsSwitch φ) {u : S} (hu : φ u = 1) (a : S) :
    (hφ.equivOfMapEqOne hu).symm a = u * φ a * u := rfl

/-- If `φ` is a switch on a monoid `S` and `φ u = 1` for some `u : S`, then `φ` is bijective. -/
theorem bijective_of_map_eq_one (hφ : IsSwitch φ) {u : S} (hu : φ u = 1) :
    Function.Bijective φ :=
  (hφ.equivOfMapEqOne hu).bijective

end Monoid

end IsSwitch

/-! ### Section 6: Concrete Monoid and Additive Semigroup Switches -/

/-- In any commutative semigroup `S`, left multiplication `a ↦ k * a` by a fixed element `k : S`
is a switch. -/
@[to_additive addCommSemigroup_isAddSwitch_add_left /-- In any additive commutative semigroup `S`,
left translation `a ↦ k + a` by a fixed element `k : S` is an additive switch. -/]
theorem commSemigroup_isSwitch_mul_left {S : Type*} [CommSemigroup S] (k : S) :
    IsSwitch (fun a : S ↦ k * a) := by
  intro a b c
  simp only [mul_left_comm, mul_comm]

/-- In any commutative monoid `S`, left multiplication `a ↦ ↑x⁻¹ * a` by the inverse of a unit
`x : Sˣ` is a switch. -/
theorem commMonoid_isSwitch_inv_mul {S : Type*} [CommMonoid S] (x : Sˣ) :
    IsSwitch (fun a : S ↦ (↑x⁻¹ : S) * a) :=
  commSemigroup_isSwitch_mul_left (↑x⁻¹ : S)

/-- Semiheap structure on a commutative monoid `S` induced by the switch `a ↦ ↑x⁻¹ * a` for a
unit `x : Sˣ`. -/
@[expose, instance_reducible]
def commMonoid_invMulSwitchSemiheap (S : Type*) [CommMonoid S] (x : Sˣ) : Semiheap S :=
  (commMonoid_isSwitch_inv_mul x).semiheap

/-- Evaluation of the bracket on `commMonoid_invMulSwitchSemiheap S x` as `a * ↑x⁻¹ * b * c`. -/
theorem commMonoid_invMulSwitch_br {S : Type*} [CommMonoid S] (x : Sˣ) (a b c : S) :
    (commMonoid_invMulSwitchSemiheap S x).br a b c = a * ↑x⁻¹ * b * c := by
  change a * ((↑x⁻¹ : S) * b) * c = a * ↑x⁻¹ * b * c
  rw [← mul_assoc a (↑x⁻¹ : S) b]

/-- On the additive semigroup `ℕ+` of positive natural numbers, left translation `m ↦ k + m` is
an additive switch for every `k : ℕ+`. -/
theorem pnat_isSwitch_add (k : ℕ+) : IsAddSwitch (fun m : ℕ+ ↦ k + m) :=
  addCommSemigroup_isAddSwitch_add_left k

/-- On `ℕ+`, the additive switch `m ↦ k + m` is never surjective (since `1 < k + m` for all
`m : ℕ+`), showing that switches on semigroups without identity need not be bijective. -/
theorem pnat_not_surjective_add (k : ℕ+) : ¬ Function.Surjective (fun m : ℕ+ ↦ k + m) := by
  intro hsurj
  obtain ⟨m, hm⟩ := hsurj 1
  have hval : (k : ℕ) + (m : ℕ) = 1 := congrArg PNat.val hm
  have hk : 1 ≤ (k : ℕ) := k.pos
  have hm' : 1 ≤ (m : ℕ) := m.pos
  omega

/-- On the additive semigroup `ℕ`, left translation `m ↦ k + m` is an additive switch for every
`k : ℕ`. -/
theorem nat_isSwitch_add (k : ℕ) : IsAddSwitch (fun m : ℕ ↦ k + m) :=
  addCommSemigroup_isAddSwitch_add_left k

end Papers.arxiv_2209_07203
