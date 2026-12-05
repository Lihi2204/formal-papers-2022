module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuantong Qu, "On explicit computation of
   Curtis homomorphisms for $GL(n,\mathbb{F}_q)$", arXiv:2209.03389 (v1),
   https://arxiv.org/abs/2209.03389. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Induction.GelfandPair
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Papers.arxiv_2209_03389.Bruhat

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection

/-!
# Unipotent Character and Gelfand–Graev Representation

Foundation module defining the generic linear character $\psi_{U_n}$ on the upper unitriangular
subgroup $U_n(F)$, the Gelfand–Graev space and representation $\mathrm{Ind}_{U_n}^{G_n}\psi$, its
cyclic vector $\varphi_0$, its dimension formula, and the $G_n$-invariant Hermitian inner product
from `arXiv:2209.03389v1`.

## Main declarations

* `unipotentSuperdiagSum`, `unipotentChar`, `unipotentCharUnits`: the generic linear character
  $\psi_{U_n}$ on $U_n(F)$.
* `rightRegularRep`, `gelfandGraevSpace`, `gelfandGraevSubrep`, `gelfandGraevRep`,
  `gelfandGraevBaseVec`, `gelfandGraevFDRep`: the Gelfand–Graev representation
  $\mathrm{Ind}_{U_n}^{G_n}\psi$ and its cyclic vector $\varphi_0$.
* `gelfandGraevInner`: the $G_n$-invariant Hermitian inner product.

## Source correspondence

* Section 1.1 (`arXiv:2209.03389v1`, `main.tex` lines 290–350): `unipotentChar`,
  `gelfandGraevSpace`, `gelfandGraevRep`, `gelfandGraevInner`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_03389

open scoped BigOperators Matrix ComplexConjugate

open TauCeti

/-! ### 1. The Unipotent Character $\psi_{U_n}$ -/

section UnipotentCharacter

/-- The sum of the superdiagonal entries `u_{i, i+1}` of `u ∈ U_n(F)`. -/
@[expose] def unipotentSuperdiagSum (n : ℕ) {F : Type*} [CommRing F]
    (u : upperUnitriangularGroup (Fin n) F) : F :=
  ∑ i : Fin (n - 1),
    ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩

theorem unipotentSuperdiagSum_def (n : ℕ) {F : Type*} [CommRing F]
    (u : upperUnitriangularGroup (Fin n) F) :
    unipotentSuperdiagSum n u = ∑ i : Fin (n - 1),
      ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := rfl

@[simp] theorem unipotentSuperdiagSum_one (n : ℕ) {F : Type*} [CommRing F] :
    unipotentSuperdiagSum n (1 : upperUnitriangularGroup (Fin n) F) = 0 := by
  simp only [unipotentSuperdiagSum_def, OneMemClass.coe_one, Units.val_one]
  exact Finset.sum_eq_zero fun i _ ↦ Matrix.one_apply_ne (by simp [Fin.ext_iff])

@[simp] theorem unipotentSuperdiagSum_mul (n : ℕ) {F : Type*} [CommRing F]
    (u v : upperUnitriangularGroup (Fin n) F) :
    unipotentSuperdiagSum n (u * v) = unipotentSuperdiagSum n u + unipotentSuperdiagSum n v := by
  simp only [unipotentSuperdiagSum_def, Subgroup.coe_mul, Units.val_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hu := UpperUnitriangularGroup.isUpperUnitriangular u
  have hv := UpperUnitriangularGroup.isUpperUnitriangular v
  let i0 : Fin n := ⟨i.1, by omega⟩; let i1 : Fin n := ⟨i.1 + 1, by omega⟩
  rw [Matrix.mul_apply, Finset.sum_eq_add i0 i1 (Fin.ne_of_lt (by simp [i0, i1]))]
  · simp only [i0, i1]; rw [hu.apply_diag _, hv.apply_diag _, one_mul, mul_one, add_comm]
  · intro k _ ⟨hk0, hk1⟩
    rcases lt_or_gt_of_ne hk0 with hlt | hgt
    · rw [hu.isUpperTriangular hlt, zero_mul]
    · have hkgt : i1 < k := Fin.lt_def.mpr <| by
        have : k.1 ≠ i.1 + 1 := fun h ↦ hk1 (Fin.ext h)
        have : i.1 < k.1 := Fin.lt_def.mp hgt
        change i.1 + 1 < k.1; omega
      rw [hv.isUpperTriangular hkgt, mul_zero]
  · exact fun hi0 ↦ absurd (Finset.mem_univ i0) hi0
  · exact fun hi1 ↦ absurd (Finset.mem_univ i1) hi1

@[simp] theorem unipotentSuperdiagSum_inv (n : ℕ) {F : Type*} [CommRing F]
    (u : upperUnitriangularGroup (Fin n) F) :
    unipotentSuperdiagSum n u⁻¹ = -unipotentSuperdiagSum n u := by
  have h := unipotentSuperdiagSum_mul n u u⁻¹
  rw [mul_inv_cancel, unipotentSuperdiagSum_one] at h; exact eq_neg_of_add_eq_zero_right h.symm

/-- The generic linear character $\psi_{U_n}(u) = \psi\bigl(\sum_{i=1}^{n-1} u_{i, i+1}\bigr)$. -/
@[expose] def unipotentChar (n : ℕ) {F : Type*} [CommRing F] (ψ : AddChar F ℂ) :
    upperUnitriangularGroup (Fin n) F →* ℂ where
  toFun u := ψ (unipotentSuperdiagSum n u)
  map_one' := by rw [unipotentSuperdiagSum_one, AddChar.map_zero_eq_one]
  map_mul' u v := by rw [unipotentSuperdiagSum_mul, AddChar.map_add_eq_mul]

theorem unipotentChar_apply (n : ℕ) {F : Type*} [CommRing F] (ψ : AddChar F ℂ)
    (u : upperUnitriangularGroup (Fin n) F) :
    unipotentChar n ψ u = ψ (∑ i : Fin (n - 1),
      ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩) :=
  rfl

@[simp] theorem unipotentChar_inv (n : ℕ) {F : Type*} [CommRing F] (ψ : AddChar F ℂ)
    (u : upperUnitriangularGroup (Fin n) F) :
    unipotentChar n ψ u⁻¹ = (unipotentChar n ψ u)⁻¹ := by
  change ψ (unipotentSuperdiagSum n u⁻¹) = (ψ (unipotentSuperdiagSum n u))⁻¹
  rw [unipotentSuperdiagSum_inv, AddChar.map_neg_eq_inv]

theorem unipotentChar_ne_zero (n : ℕ) {F : Type*} [CommRing F] (ψ : AddChar F ℂ)
    (u : upperUnitriangularGroup (Fin n) F) : unipotentChar n ψ u ≠ 0 := (ψ.val_isUnit _).ne_zero

/-- The unit-valued unipotent character `upperUnitriangularGroup (Fin n) F →* ℂˣ`. -/
@[expose] def unipotentCharUnits (n : ℕ) {F : Type*} [CommRing F] (ψ : AddChar F ℂ) :
    upperUnitriangularGroup (Fin n) F →* ℂˣ := MonoidHom.toHomUnits (unipotentChar n ψ)

@[simp, grind =] theorem coe_unipotentCharUnits (n : ℕ) {F : Type*} [CommRing F]
    (ψ : AddChar F ℂ) (u : upperUnitriangularGroup (Fin n) F) :
    ((unipotentCharUnits n ψ u : ℂˣ) : ℂ) = unipotentChar n ψ u := rfl

theorem transvectionUnit_mem_upperUnitriangularGroup {n : ℕ} {F : Type*} [CommRing F]
    {i j : Fin n} (hij : i < j) (c : F) :
    transvectionUnit hij.ne c ∈ upperUnitriangularGroup (Fin n) F := by
  rw [UpperUnitriangularGroup.mem_iff, coe_transvectionUnit, Matrix.isUpperUnitriangular_def]
  exact ⟨fun a b hba ↦ by
    have hne : a ≠ b := by rintro rfl; exact lt_irrefl _ hba
    have hij' : ¬(i = a ∧ j = b) := by rintro ⟨rfl, rfl⟩; exact (lt_trans hij hba).false
    simp [Matrix.transvection, hne, hij'],
    fun a ↦ by simp [Matrix.transvection, show ¬(i = a ∧ j = a) from fun ⟨h1, h2⟩ ↦
      hij.ne (h1.trans h2.symm)]⟩

private theorem transvection_superdiag_entry {n : ℕ} {F : Type*} [CommRing F]
    {i j : Fin n} (c : F) (k : Fin (n - 1)) :
    Matrix.transvection i j c ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩ =
      if i.1 = k.1 ∧ j.1 = k.1 + 1 then c else 0 := by
  have hne : (⟨k.1, by omega⟩ : Fin n) ≠ ⟨k.1 + 1, by omega⟩ := by simp [Fin.ext_iff]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne hne, zero_add,
    Matrix.single_apply, Fin.ext_iff]

@[simp] theorem unipotentSuperdiagSum_transvectionUnit {n : ℕ} {F : Type*} [CommRing F]
    {i j : Fin n} (hij : i < j) (c : F) :
    unipotentSuperdiagSum n
        ⟨transvectionUnit hij.ne c, transvectionUnit_mem_upperUnitriangularGroup hij c⟩ =
      if i.1 + 1 = j.1 then c else 0 := by
  rw [unipotentSuperdiagSum_def]; simp only [coe_transvectionUnit, transvection_superdiag_entry]
  split_ifs with hadj
  · let k0 : Fin (n - 1) := ⟨i.1, by have := j.isLt; omega⟩
    rw [Finset.sum_eq_single k0]
    · simp [k0, hadj]
    · intro k _ hk; have : i.1 ≠ k.1 := fun h ↦ hk (Fin.ext h.symm); simp [this]
    · exact fun hk0 ↦ absurd (Finset.mem_univ k0) hk0
  · exact Finset.sum_eq_zero fun k _ ↦ by
      simp [show ¬(i.1 = k.1 ∧ j.1 = k.1 + 1) from fun ⟨h1, h2⟩ ↦ hadj (by omega)]

@[simp] theorem unipotentChar_transvectionUnit {n : ℕ} {F : Type*} [CommRing F] (ψ : AddChar F ℂ)
    {i j : Fin n} (hij : i < j) (c : F) :
    unipotentChar n ψ
        ⟨transvectionUnit hij.ne c, transvectionUnit_mem_upperUnitriangularGroup hij c⟩ =
      if i.1 + 1 = j.1 then ψ c else 1 := by
  change ψ (unipotentSuperdiagSum n _) = _; rw [unipotentSuperdiagSum_transvectionUnit hij c]
  split_ifs <;> simp

theorem norm_addChar_eq_one {F : Type*} [AddGroup F] [Finite F] (ψ : AddChar F ℂ) (x : F) :
    ‖ψ x‖ = 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  have hpow : (ψ x) ^ Fintype.card F = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp
    (by rw [← norm_pow, hpow, norm_one])

theorem star_addChar_eq_inv {F : Type*} [AddGroup F] [Finite F] (ψ : AddChar F ℂ)
    (x : F) : star (ψ x) = (ψ x)⁻¹ := eq_inv_of_mul_eq_one_right <| by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_addChar_eq_one ψ x,
    one_pow, Complex.ofReal_one]

@[simp] theorem star_unipotentChar (n : ℕ) {F : Type*} [CommRing F] [Finite F] (ψ : AddChar F ℂ)
    (u : upperUnitriangularGroup (Fin n) F) :
    star (unipotentChar n ψ u) = (unipotentChar n ψ u)⁻¹ := star_addChar_eq_inv ψ _

theorem star_unipotentChar_eq_inv (n : ℕ) {F : Type*} [CommRing F] [Finite F]
    (ψ : AddChar F ℂ) (u : upperUnitriangularGroup (Fin n) F) :
    star (unipotentChar n ψ u) = unipotentChar n ψ u⁻¹ := by
  rw [star_unipotentChar, unipotentChar_inv]

theorem unipotentChar_mul_star_self (n : ℕ) {F : Type*} [CommRing F] [Finite F]
    (ψ : AddChar F ℂ) (u : upperUnitriangularGroup (Fin n) F) :
    unipotentChar n ψ u * star (unipotentChar n ψ u) = 1 := by
  rw [star_unipotentChar, mul_inv_cancel₀ (unipotentChar_ne_zero n ψ u)]

theorem star_unipotentChar_mul_self (n : ℕ) {F : Type*} [CommRing F] [Finite F]
    (ψ : AddChar F ℂ) (u : upperUnitriangularGroup (Fin n) F) :
    star (unipotentChar n ψ u) * unipotentChar n ψ u = 1 := by
  rw [mul_comm, unipotentChar_mul_star_self]

end UnipotentCharacter

/-! ### 2. The Gelfand–Graev Representation $\mathrm{Ind}_{U_n}^{G_n} \psi$ -/

section GelfandGraevRepresentation

/-- The right regular representation of a group `G` on `G → k`: `(g • f) x = f (x * g)`. -/
@[expose] def rightRegularRep (G : Type*) [Group G] (k : Type*) [CommSemiring k] :
    Representation k G (G → k) where
  toFun g := { toFun := fun f x ↦ f (x * g), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext f x; simp
  map_mul' g₁ g₂ := by ext f x; simp [mul_assoc]

@[simp, grind =] theorem rightRegularRep_apply {G : Type*} [Group G] {k : Type*} [CommSemiring k]
    (g : G) (f : G → k) (x : G) : rightRegularRep G k g f x = f (x * g) := rfl

section BaseDefinitions

variable (n : ℕ) {F : Type*} [CommRing F] (ψ : AddChar F ℂ)

/-- The **Gelfand–Graev space**: functions `f : GL (Fin n) F → ℂ` satisfying
`f (u * g) = ψ_{U_n}(u) * f g` for all `u ∈ U_n(F)` and `g ∈ G_n(F)`. -/
@[expose] def gelfandGraevSpace : Submodule ℂ (GL (Fin n) F → ℂ) where
  carrier := {f | ∀ (u : upperUnitriangularGroup (Fin n) F) (g : GL (Fin n) F),
    f ((u : GL (Fin n) F) * g) = unipotentChar n ψ u * f g}
  add_mem' hf₁ hf₂ u g := by simp [hf₁ u g, hf₂ u g, mul_add]
  zero_mem' _ _ := by simp
  smul_mem' c f hf u g := by simp [hf u g]; ring

@[simp, grind =] theorem mem_gelfandGraevSpace_iff {f : GL (Fin n) F → ℂ} :
    f ∈ gelfandGraevSpace n ψ ↔ ∀ (u : upperUnitriangularGroup (Fin n) F) (g : GL (Fin n) F),
      f ((u : GL (Fin n) F) * g) = unipotentChar n ψ u * f g := Iff.rfl

/-- `gelfandGraevSpace n ψ` as a `Subrepresentation` of the right regular representation. -/
@[expose] def gelfandGraevSubrep : Subrepresentation (rightRegularRep (GL (Fin n) F) ℂ) where
  toSubmodule := gelfandGraevSpace n ψ
  apply_mem_toSubmodule g' f hf u g := by
    change f (↑u * g * g') = unipotentChar n ψ u * f (g * g'); rw [mul_assoc, hf u (g * g')]

@[simp] theorem toSubmodule_gelfandGraevSubrep :
    (gelfandGraevSubrep n ψ).toSubmodule = gelfandGraevSpace n ψ := rfl

/-- The **Gelfand–Graev representation** $\mathrm{Ind}_{U_n}^{G_n} \psi$. -/
@[expose] def gelfandGraevRep : Representation ℂ (GL (Fin n) F) (gelfandGraevSpace n ψ) :=
  (gelfandGraevSubrep n ψ).toRepresentation

@[simp, grind =] theorem coe_gelfandGraevRep_apply (g' : GL (Fin n) F) (f : gelfandGraevSpace n ψ)
    (g : GL (Fin n) F) :
    ((gelfandGraevRep n ψ g' f : gelfandGraevSpace n ψ) : GL (Fin n) F → ℂ) g =
      (f : GL (Fin n) F → ℂ) (g * g') := rfl

/-- Coset-representative evaluation identifies `gelfandGraevSpace n ψ` linearly with functions on
`Quotient (QuotientGroup.rightRel (upperUnitriangularGroup (Fin n) F))`. -/
noncomputable def gelfandGraevSpaceEquivQuotFun :
    gelfandGraevSpace n ψ ≃ₗ[ℂ]
      (Quotient (QuotientGroup.rightRel (upperUnitriangularGroup (Fin n) F)) → ℂ) where
  toFun f q := f.1 q.out
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := ⟨fun g ↦ unipotentChar n ψ (Rep.rightCosetFactor g) * x (Quotient.mk'' g),
    fun u g ↦ by
      dsimp only; rw [Rep.rightCoset_mk_mul, Rep.rightCosetFactor_mul, map_mul, mul_assoc]⟩
  left_inv f := Subtype.ext <| funext fun g ↦ by
    dsimp only
    have hf := f.2 (Rep.rightCosetFactor g) (Quotient.out (Quotient.mk'' g :
      Quotient (QuotientGroup.rightRel (upperUnitriangularGroup (Fin n) F))))
    rw [← hf, Rep.rightCosetFactor_mul_out]
  right_inv x := funext fun q ↦ by
    dsimp only; rw [Rep.rightCosetFactor_out, map_one, one_mul, Quotient.out_eq']

/-- The distinguished cyclic vector $\varphi_0 \in \mathrm{Ind}_{U_n}^{G_n}\psi$, supported on
`U_n(F)` where it equals $\psi_{U_n}$. -/
noncomputable def gelfandGraevBaseVec : gelfandGraevSpace n ψ := by
  classical
  refine ⟨fun g ↦ if hg : g ∈ upperUnitriangularGroup (Fin n) F then
    unipotentChar n ψ ⟨g, hg⟩ else 0, fun u g ↦ ?_⟩
  by_cases hg : g ∈ upperUnitriangularGroup (Fin n) F
  · have hug := (upperUnitriangularGroup (Fin n) F).mul_mem u.2 hg
    dsimp only; simp only [hug, hg, ↓reduceDIte, ← map_mul]; congr 1
  · have hug : (u : GL (Fin n) F) * g ∉ upperUnitriangularGroup (Fin n) F := fun hmem ↦ hg <| by
      have h := (upperUnitriangularGroup (Fin n) F).mul_mem
        ((upperUnitriangularGroup (Fin n) F).inv_mem u.2) hmem
      simp only [inv_mul_cancel_left] at h; exact h
    dsimp only; simp only [hug, hg, ↓reduceDIte, mul_zero]

@[simp] theorem gelfandGraevBaseVec_apply [DecidablePred (· ∈ upperUnitriangularGroup (Fin n) F)]
    (g : GL (Fin n) F) :
    (gelfandGraevBaseVec n ψ : GL (Fin n) F → ℂ) g =
      if hg : g ∈ upperUnitriangularGroup (Fin n) F then unipotentChar n ψ ⟨g, hg⟩ else 0 := by
  classical dsimp only [gelfandGraevBaseVec]; split_ifs <;> rfl

theorem gelfandGraevRep_gelfandGraevBaseVec_of_mem (u : upperUnitriangularGroup (Fin n) F) :
    gelfandGraevRep n ψ (u : GL (Fin n) F) (gelfandGraevBaseVec n ψ) =
      unipotentChar n ψ u • gelfandGraevBaseVec n ψ := by
  classical
  ext g; simp only [coe_gelfandGraevRep_apply, gelfandGraevBaseVec_apply, Submodule.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  by_cases hg : g ∈ upperUnitriangularGroup (Fin n) F
  · have hgu := (upperUnitriangularGroup (Fin n) F).mul_mem hg u.2
    simp only [hgu, hg, ↓reduceDIte, ← map_mul, mul_comm (unipotentChar n ψ u)]; congr 1
  · have hgu : g * (u : GL (Fin n) F) ∉ upperUnitriangularGroup (Fin n) F := fun hmem ↦ hg <| by
      have h := (upperUnitriangularGroup (Fin n) F).mul_mem hmem
        ((upperUnitriangularGroup (Fin n) F).inv_mem u.2)
      simp only [mul_assoc, mul_inv_cancel, mul_one] at h; exact h
    simp only [hgu, hg, ↓reduceDIte, mul_zero]

end BaseDefinitions

section FiniteGelfandGraev

variable (n : ℕ) {F : Type*} [Field F] [Finite F] (ψ : AddChar F ℂ)

omit [Finite F] in
theorem sum_ite_mem_upperUnitriangular_const [Fintype (GL (Fin n) F)]
    [DecidablePred (· ∈ upperUnitriangularGroup (Fin n) F)] (c : ℂ) :
    (∑ x : GL (Fin n) F, if _ : x ∈ upperUnitriangularGroup (Fin n) F then c else 0) =
      (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ) * c := by
  have h : ∀ x : GL (Fin n) F,
      (if _ : x ∈ upperUnitriangularGroup (Fin n) F then c else 0) =
        if x ∈ upperUnitriangularGroup (Fin n) F then c else 0 := fun _ ↦ rfl
  simp_rw [h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]

instance instFiniteDimensionalGelfandGraevSpace : FiniteDimensional ℂ (gelfandGraevSpace n ψ) := by
  let _ : Finite (GL (Fin n) F) := inferInstance; infer_instance

/-- The dimension of `gelfandGraevSpace n ψ` equals `[G_n : U_n]`. -/
theorem finrank_gelfandGraevSpace :
    Module.finrank ℂ (gelfandGraevSpace n ψ) = (upperUnitriangularGroup (Fin n) F).index := by
  classical
  let _ : Fintype (Quotient (QuotientGroup.rightRel (upperUnitriangularGroup (Fin n) F))) :=
    Fintype.ofFinite _
  rw [(gelfandGraevSpaceEquivQuotFun n ψ).finrank_eq, Module.finrank_fintype_fun_eq_card,
    ← Nat.card_eq_fintype_card, Subgroup.index_eq_card,
    Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel
      (upperUnitriangularGroup (Fin n) F)).symm]

/-- The Gelfand–Graev representation packaged as an object of `FDRep ℂ (GL (Fin n) F)`. -/
noncomputable def gelfandGraevFDRep : FDRep ℂ (GL (Fin n) F) :=
  FDRep.ofShrink (gelfandGraevRep n ψ)

/-- Canonical equivalence between `(gelfandGraevFDRep n ψ).ρ` and `gelfandGraevRep n ψ`. -/
noncomputable def gelfandGraevFDRepEquiv :
    Representation.Equiv (gelfandGraevFDRep n ψ).ρ (gelfandGraevRep n ψ) :=
  FDRep.ofShrinkEquiv (gelfandGraevRep n ψ)

theorem finrank_gelfandGraevFDRep :
    Module.finrank ℂ (gelfandGraevFDRep n ψ) = (upperUnitriangularGroup (Fin n) F).index := by
  rw [gelfandGraevFDRep, FDRep.finrank_ofShrink, finrank_gelfandGraevSpace]

/-- Every element of `gelfandGraevSpace n ψ` is a weighted average of right translates of
`gelfandGraevBaseVec n ψ`. -/
theorem eq_smul_sum_gelfandGraevRep_baseVec (f : gelfandGraevSpace n ψ) :
    let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
    f = (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ •
      ∑ x : GL (Fin n) F, (f : GL (Fin n) F → ℂ) x •
        gelfandGraevRep n ψ x⁻¹ (gelfandGraevBaseVec n ψ) := by
  classical
  let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
  ext g; simp only [Submodule.coe_smul, Submodule.coe_sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, coe_gelfandGraevRep_apply, gelfandGraevBaseVec_apply]
  have hsum : ∑ x : GL (Fin n) F, (f : GL (Fin n) F → ℂ) x *
      (if h : g * x⁻¹ ∈ upperUnitriangularGroup (Fin n) F then
        unipotentChar n ψ ⟨g * x⁻¹, h⟩ else 0) =
      (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ) * (f : GL (Fin n) F → ℂ) g := by
    refine (Fintype.sum_equiv ((Equiv.inv (GL (Fin n) F)).trans (Equiv.mulLeft g)) _
      (fun u : GL (Fin n) F ↦ if _ : u ∈ upperUnitriangularGroup (Fin n) F then
        (f : GL (Fin n) F → ℂ) g else 0) fun x ↦ ?_).trans
      (sum_ite_mem_upperUnitriangular_const n ((f : GL (Fin n) F → ℂ) g))
    simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft]
    by_cases hx : g * x⁻¹ ∈ upperUnitriangularGroup (Fin n) F
    · have hx' : x = ((⟨g * x⁻¹, hx⟩⁻¹ : upperUnitriangularGroup (Fin n) F) :
          GL (Fin n) F) * g := by simp [mul_assoc]
      have hf := f.2 ⟨g * x⁻¹, hx⟩⁻¹ g; rw [← hx', unipotentChar_inv] at hf
      simp only [hx, ↓reduceDIte, hf]; change (unipotentChar n ψ ⟨g * x⁻¹, hx⟩)⁻¹ *
        (f : GL (Fin n) F → ℂ) g * unipotentChar n ψ ⟨g * x⁻¹, hx⟩ = (f : GL (Fin n) F → ℂ) g
      rw [mul_assoc, mul_comm ((f : GL (Fin n) F → ℂ) g), ← mul_assoc,
        inv_mul_cancel₀ (unipotentChar_ne_zero n ψ _), one_mul]
    · simp only [hx, ↓reduceDIte, mul_zero]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]

/-- The $G_n$-invariant Hermitian inner product:
$\langle f_1, f_2 \rangle = |G_n|^{-1} \sum_{g \in G_n} f_1(g) \overline{f_2(g)}$. -/
noncomputable def gelfandGraevInner (f₁ f₂ : GL (Fin n) F → ℂ) : ℂ :=
  let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
  (Nat.card (GL (Fin n) F) : ℂ)⁻¹ * ∑ g : GL (Fin n) F, f₁ g * star (f₂ g)

theorem gelfandGraevInner_def [Fintype (GL (Fin n) F)] (f₁ f₂ : GL (Fin n) F → ℂ) :
    gelfandGraevInner n f₁ f₂ =
      (Nat.card (GL (Fin n) F) : ℂ)⁻¹ * ∑ g : GL (Fin n) F, f₁ g * star (f₂ g) := by
  dsimp only [gelfandGraevInner]; convert rfl

theorem gelfandGraevInner_conj_symm (f₁ f₂ : GL (Fin n) F → ℂ) :
    star (gelfandGraevInner n f₁ f₂) = gelfandGraevInner n f₂ f₁ := by
  let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
  simp only [gelfandGraevInner_def, star_mul', star_inv₀, star_natCast, star_sum, star_star]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem gelfandGraevInner_add_left (f₁ f₂ f₃ : GL (Fin n) F → ℂ) :
    gelfandGraevInner n (f₁ + f₂) f₃ = gelfandGraevInner n f₁ f₃ + gelfandGraevInner n f₂ f₃ := by
  let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
  simp [gelfandGraevInner_def, add_mul, Finset.sum_add_distrib, mul_add]

theorem gelfandGraevInner_smul_left (c : ℂ) (f₁ f₂ : GL (Fin n) F → ℂ) :
    gelfandGraevInner n (c • f₁) f₂ = c * gelfandGraevInner n f₁ f₂ := by
  let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
  simp only [gelfandGraevInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

theorem gelfandGraevInner_self_re_nonneg (f : GL (Fin n) F → ℂ) :
    0 ≤ (gelfandGraevInner n f f).re := by
  let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
  simp only [gelfandGraevInner_def, Complex.star_def, Complex.mul_conj]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    show (∑ g : GL (Fin n) F, (Complex.normSq (f g) : ℂ)).re =
      ∑ g : GL (Fin n) F, Complex.normSq (f g) by simp]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)

theorem gelfandGraevInner_self_eq_zero_iff (f : GL (Fin n) F → ℂ) :
    gelfandGraevInner n f f = 0 ↔ f = 0 := by
  let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, gelfandGraevInner_def]⟩
  have hG_ne : (Nat.card (GL (Fin n) F) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hsumR : ∑ g : GL (Fin n) F, Complex.normSq (f g) = 0 := by
    exact_mod_cast (by simpa [gelfandGraevInner_def, Complex.star_def, Complex.mul_conj, hG_ne]
      using h : ∑ g : GL (Fin n) F, (Complex.normSq (f g) : ℂ) = 0)
  ext g; exact Complex.normSq_eq_zero.mp <| (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Complex.normSq_nonneg _).mp hsumR g (Finset.mem_univ g)

theorem gelfandGraevInner_rightRegularRep_invariant (g' : GL (Fin n) F)
    (f₁ f₂ : GL (Fin n) F → ℂ) :
    gelfandGraevInner n (rightRegularRep (GL (Fin n) F) ℂ g' f₁)
      (rightRegularRep (GL (Fin n) F) ℂ g' f₂) = gelfandGraevInner n f₁ f₂ := by
  let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
  simp only [gelfandGraevInner_def, rightRegularRep_apply]
  congr 1; exact Fintype.sum_equiv (Equiv.mulRight g') _ _ fun _ ↦ rfl

end FiniteGelfandGraev

end GelfandGraevRepresentation

end Papers.arxiv_2209_03389
