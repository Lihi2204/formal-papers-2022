module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ying Zhao, "Skew constacyclic codes over a class of finite commutative semisimple rings",
arXiv:2205.08964 (v1, 2022), https://arxiv.org/abs/2205.08964.
Original paper copyright (c) 2022 Ying Zhao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Perfect
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

import Mathlib.Algebra.CharP.Pi
import TauCeti.RingTheory.CentralIdempotent

/-!
# Automorphism Group of Finite Products of Identical Finite Fields

Formalization of Section 3.1 of Ying Zhao, *Skew constacyclic codes over a class of finite
commutative semisimple rings*, `arXiv:2205.08964v1` (`https://arxiv.org/abs/2205.08964`),
establishing the algebraic structure, ideal theory, and automorphism group decomposition of
$\mathcal{R} = \prod_{j=1}^t F_q$ (`Fin t → F`).

## Main declarations

- **Basis idempotents and invariants**: `Papers.arxiv_2205_08964.ringIdemp`,
  `Papers.arxiv_2205_08964.ringIdemp_def`, `Papers.arxiv_2205_08964.ringIdemp_apply`,
  `Papers.arxiv_2205_08964.ringIdemp_self`, `Papers.arxiv_2205_08964.ringIdemp_ne`,
  `Papers.arxiv_2205_08964.ringIdemp_mul_ringIdemp`,
  `Papers.arxiv_2205_08964.sum_ringIdemp`, `Papers.arxiv_2205_08964.eq_sum_smul_ringIdemp`,
  `Papers.arxiv_2205_08964.card_prodField`, `Papers.arxiv_2205_08964.ringChar_prodField`,
  `Papers.arxiv_2205_08964.pow_card_eq_self_prodField`,
  `Papers.arxiv_2205_08964.card_units_prodField`,
  `Papers.arxiv_2205_08964.nonempty_unitsProdFieldMulEquivPiZMod`.
- **Ideals and maximal ideals**: `Papers.arxiv_2205_08964.isPrincipalIdealRing_prodField`,
  `Papers.arxiv_2205_08964.idealProdFieldEquivSet`,
  `Papers.arxiv_2205_08964.card_ideal_prodField`,
  `Papers.arxiv_2205_08964.maximalIdealProdFieldEquiv`,
  `Papers.arxiv_2205_08964.card_maximalIdeal_prodField`.
- **Orthogonal primitive idempotents and permutation action**:
  `Papers.arxiv_2205_08964.pairwise_orthogonal_ringIdemp`,
  `Papers.arxiv_2205_08964.isPrimitiveIdempotent_ringIdemp`,
  `Papers.arxiv_2205_08964.existsUnique_ringAut_ringIdemp`,
  `Papers.arxiv_2205_08964.permOfRingAut`, `Papers.arxiv_2205_08964.ringAut_ringIdemp`.
- **Component decomposition of ring automorphisms**:
  `Papers.arxiv_2205_08964.existsUnique_components_ringAut`,
  `Papers.arxiv_2205_08964.ringAutComponent`, `Papers.arxiv_2205_08964.ringAut_apply`,
  `Papers.arxiv_2205_08964.ringAut_sum_smul_ringIdemp`,
  `Papers.arxiv_2205_08964.ringAutOfComponents`,
  `Papers.arxiv_2205_08964.permOfRingAut_ringAutOfComponents`,
  `Papers.arxiv_2205_08964.ringAutComponent_ringAutOfComponents`.
- **Subgroup structure and factorization of `Aut(R)`**:
  `Papers.arxiv_2205_08964.autSubgroupG1`, `Papers.arxiv_2205_08964.mem_autSubgroupG1_iff`,
  `Papers.arxiv_2205_08964.autSubgroupG2`, `Papers.arxiv_2205_08964.mem_autSubgroupG2_iff`,
  `Papers.arxiv_2205_08964.normal_autSubgroupG1`,
  `Papers.arxiv_2205_08964.autSubgroupG1MulEquivPi`,
  `Papers.arxiv_2205_08964.ringAutFiniteFieldMulEquivZMod`,
  `Papers.arxiv_2205_08964.autSubgroupG1MulEquivPiZMod`,
  `Papers.arxiv_2205_08964.autSubgroupG2MulEquivPerm`,
  `Papers.arxiv_2205_08964.quotientAutSubgroupG1MulEquivPerm`,
  `Papers.arxiv_2205_08964.quotientAutSubgroupG1MulEquivG2`,
  `Papers.arxiv_2205_08964.card_ringAut_prodField`,
  `Papers.arxiv_2205_08964.autSubgroupG1_inf_G2_eq_bot`,
  `Papers.arxiv_2205_08964.autSubgroupG1_sup_G2_eq_top`,
  `Papers.arxiv_2205_08964.exists_mul_mem_autSubgroupG1_G2`.

## Source correspondence

Corresponds to Section 3.1 (`CodeoverR.tex`, lines 3–157) of `arXiv:2205.08964v1`:
- Basis idempotents `e_j` and cardinality, characteristic, Frobenius identity, and unit group
  of $\mathcal{R}$ (`CodeoverR.tex`, lines 7–26): `ringIdemp`, `card_prodField`,
  `ringChar_prodField`, `pow_card_eq_self_prodField`, `MulEquiv.piUnits`,
  `card_units_prodField`, `nonempty_unitsProdFieldMulEquivPiZMod`.
- Principal ideal ring property, $2^t$ ideals, and $t$ maximal ideals $(1_{\mathcal{R}} - e_j)$
  (`CodeoverR.tex`, Proposition 3.1, lines 28–31): `isPrincipalIdealRing_prodField`,
  `idealProdFieldEquivSet`, `card_ideal_prodField`, `maximalIdealProdFieldEquiv`,
  `card_maximalIdeal_prodField`.
- Pairwise orthogonal primitive idempotents and stability under $\mathrm{Aut}(\mathcal{R})$
  (`CodeoverR.tex`, Definitions 3.2–3.3, Lemma 3.4, lines 43–54; Lemma 3.5
  `\label{lem:morphismonbasis}` and Remark 3.1, lines 67–96):
  `pairwise_orthogonal_ringIdemp`, `isPrimitiveIdempotent_ringIdemp`,
  `existsUnique_ringAut_ringIdemp`, `permOfRingAut`, `ringAut_ringIdemp`.
- General form of automorphisms of $\mathcal{R}$ (`CodeoverR.tex`, Theorem 3.6
  `\label{thm:autofR}` and Remark 3.2, lines 111–125): `existsUnique_components_ringAut`,
  `ringAutComponent`, `ringAut_apply`, `ringAut_sum_smul_ringIdemp`, `ringAutOfComponents`.
- Subgroups $G_1, G_2 \le \mathrm{Aut}(\mathcal{R})$, structure isomorphisms, cardinality
  $|\mathrm{Aut}(\mathcal{R})| = r^t t!$, and $\mathrm{Aut}(\mathcal{R}) = G_1 G_2$
  (`CodeoverR.tex`, Theorem 3.7, Corollary 3.8, and Theorem 3.9, lines 128–156):
  `autSubgroupG1`, `autSubgroupG2`, `normal_autSubgroupG1`, `autSubgroupG1MulEquivPi`,
  `ringAutFiniteFieldMulEquivZMod`, `autSubgroupG1MulEquivPiZMod`, `autSubgroupG2MulEquivPerm`,
  `quotientAutSubgroupG1MulEquivPerm`, `quotientAutSubgroupG1MulEquivG2`,
  `card_ringAut_prodField`, `autSubgroupG1_inf_G2_eq_bot`, `autSubgroupG1_sup_G2_eq_top`,
  `exists_mul_mem_autSubgroupG1_G2`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_08964

/-! ### Basis idempotents and basic invariants -/

section BasicInvariants

/-- The `j`-th standard basis idempotent `e_j` of the product ring `Fin t → F`, equal to `1` at
coordinate `j` and `0` elsewhere. -/
def ringIdemp (F : Type*) [Semiring F] (t : ℕ) (j : Fin t) : Fin t → F :=
  Pi.single j 1

/-- Definitional unfolding of `ringIdemp` as `Pi.single j 1`. -/
theorem ringIdemp_def (F : Type*) [Semiring F] (t : ℕ) (j : Fin t) :
    ringIdemp F t j = Pi.single j 1 :=
  rfl

/-- Evaluation of the `j`-th standard basis idempotent at coordinate `i`. -/
@[simp, grind =]
theorem ringIdemp_apply (F : Type*) [Semiring F] (t : ℕ) (j i : Fin t) :
    ringIdemp F t j i = if i = j then 1 else 0 :=
  Pi.single_apply j (1 : F) i

/-- Evaluating the `j`-th basis idempotent at its own coordinate gives `1`. -/
@[simp high]
theorem ringIdemp_self (F : Type*) [Semiring F] (t : ℕ) (j : Fin t) :
    ringIdemp F t j j = 1 :=
  Pi.single_eq_same (M := fun _ : Fin t ↦ F) j 1

/-- Evaluating the `j`-th basis idempotent at any coordinate `i ≠ j` gives `0`. -/
@[simp high]
theorem ringIdemp_ne (F : Type*) [Semiring F] (t : ℕ) {j i : Fin t} (h : i ≠ j) :
    ringIdemp F t j i = 0 :=
  Pi.single_eq_of_ne (M := fun _ : Fin t ↦ F) h 1

/-- Product of two standard basis idempotents in `Fin t → F`. -/
@[simp]
theorem ringIdemp_mul_ringIdemp (F : Type*) [Semiring F] (t : ℕ) (i j : Fin t) :
    ringIdemp F t i * ringIdemp F t j = if i = j then ringIdemp F t i else 0 := by
  ext k
  by_cases hij : i = j
  · subst hij
    by_cases hki : k = i <;> simp [hki]
  · by_cases hki : k = i <;> simp [hij, hki]

/-- The standard basis idempotents form a partition of unity in `Fin t → F`. -/
theorem sum_ringIdemp (F : Type*) [Semiring F] (t : ℕ) :
    ∑ j : Fin t, ringIdemp F t j = 1 := by
  ext i
  rw [Finset.sum_apply, Pi.one_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · simp

/-- Expansion of any element of `Fin t → F` as an `F`-linear combination of `ringIdemp F t j`. -/
theorem eq_sum_smul_ringIdemp (F : Type*) [Semiring F] (t : ℕ) (x : Fin t → F) :
    x = ∑ j : Fin t, x j • ringIdemp F t j := by
  ext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · simp

/-- Cardinality of the product ring `Fin t → F`. -/
theorem card_prodField (F : Type*) (t : ℕ) :
    Nat.card (Fin t → F) = Nat.card F ^ t := by
  rw [Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Characteristic of a nonempty product ring `Fin t → F` equals the characteristic of `F`. -/
theorem ringChar_prodField (F : Type*) [Field F] (t : ℕ) [NeZero t] :
    ringChar (Fin t → F) = ringChar F := by
  have : CharP F (ringChar F) := ringChar.charP F
  exact ringChar.eq_iff.mpr inferInstance

/-- Every element `x` of `Fin t → F` over a finite field `F` satisfies `x ^ Nat.card F = x`. -/
theorem pow_card_eq_self_prodField (F : Type*) [Field F] [Finite F] (t : ℕ) (x : Fin t → F) :
    x ^ Nat.card F = x := by
  let _ := Fintype.ofFinite F
  ext i
  rw [Pi.pow_apply, Nat.card_eq_fintype_card, FiniteField.pow_card]

/-- Cardinality of the unit group of `Fin t → F` over a finite field `F`. -/
theorem card_units_prodField (F : Type*) [Field F] [Finite F] (t : ℕ) :
    Nat.card (Fin t → F)ˣ = (Nat.card F - 1) ^ t := by
  let _ := Fintype.ofFinite F
  rw [Nat.card_congr MulEquiv.piUnits.toEquiv, Nat.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Nat.card_units]

/-- Over a finite field `F`, the unit group `(Fin t → F)ˣ` is multiplicatively isomorphic to
`Fin t → Multiplicative (ZMod (Nat.card F - 1))`. -/
theorem nonempty_unitsProdFieldMulEquivPiZMod (F : Type*) [Field F] [Finite F] (t : ℕ) :
    Nonempty ((Fin t → F)ˣ ≃* (Fin t → Multiplicative (ZMod (Nat.card F - 1)))) := by
  let _ := Fintype.ofFinite F
  have hgt1 : 1 < Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have : NeZero (Nat.card F - 1) := ⟨Nat.sub_ne_zero_of_lt hgt1⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hcard : Nat.card Fˣ = Nat.card F - 1 := Nat.card_units F
  exact ⟨MulEquiv.piUnits.trans
    (MulEquiv.piCongrRight fun _ ↦ (zmodMulEquivOfGenerator hg hcard).symm)⟩

end BasicInvariants

/-! ### Ideals and maximal ideals of `Fin t → F` -/

section Ideals

private lemma coord_eq_zero_of_ringIdemp_notMem {F : Type*} [Field F] {t : ℕ}
    {I : Ideal (Fin t → F)} {j : Fin t} (hj : ringIdemp F t j ∉ I)
    {x : Fin t → F} (hx : x ∈ I) : x j = 0 := by
  by_contra hxj
  have hmul : ((x j)⁻¹ • ringIdemp F t j) * x = ringIdemp F t j := by
    ext i
    by_cases hij : i = j <;> simp [hij, hxj]
  exact hj (hmul ▸ I.mul_mem_left _ hx)

/-- Every ideal of `Fin t → F` over a field `F` is principal. -/
theorem isPrincipalIdealRing_prodField (F : Type*) [Field F] (t : ℕ) :
    IsPrincipalIdealRing (Fin t → F) := by
  classical
  refine ⟨fun I ↦ ⟨⟨fun j ↦ if ringIdemp F t j ∈ I then 1 else 0, ?_⟩⟩⟩
  set g : Fin t → F := fun j ↦ if ringIdemp F t j ∈ I then 1 else 0
  have hg_mem : g ∈ I := by
    rw [eq_sum_smul_ringIdemp F t g]
    refine I.sum_mem fun j _ ↦ ?_
    by_cases hj : ringIdemp F t j ∈ I <;> simp [g, hj]
  refine le_antisymm (fun x hx ↦ Ideal.mem_span_singleton.mpr ⟨x, ?_⟩)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hg_mem))
  ext j
  by_cases hj : ringIdemp F t j ∈ I
  · simp [g, hj, mul_comm]
  · simp [g, hj, coord_eq_zero_of_ringIdemp_notMem hj hx]

/-- Equivalence between ideals of `Fin t → F` and subsets of `Fin t`, sending an ideal `I` to the
set of indices `j` whose basis idempotent lies in `I`. -/
def idealProdFieldEquivSet (F : Type*) [Field F] (t : ℕ) : Ideal (Fin t → F) ≃ Set (Fin t) where
  toFun I := {j : Fin t | ringIdemp F t j ∈ I}
  invFun S :=
    { carrier := {x | ∀ j, j ∉ S → x j = 0}
      add_mem' hx hy j hj := by simp [hx j hj, hy j hj]
      zero_mem' _ _ := rfl
      smul_mem' _ _ hx j hj := by simp [hx j hj] }
  left_inv I := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx j hj ↦ ?_⟩
    · rw [eq_sum_smul_ringIdemp F t x]
      refine I.sum_mem fun j _ ↦ ?_
      by_cases hj : ringIdemp F t j ∈ I
      · exact I.mul_mem_left _ hj
      · simp [hx j hj]
    · dsimp only at hj
      by_contra hxj
      have hmul : ((x j)⁻¹ • ringIdemp F t j) * x = ringIdemp F t j := by
        ext i
        by_cases hij : i = j <;> simp [hij, hxj]
      have hmem : ringIdemp F t j ∈ I := hmul ▸ I.mul_mem_left _ hx
      exact hj hmem
  right_inv S := by
    ext j
    refine ⟨fun hj ↦ ?_, fun hj i hi ↦ ?_⟩
    · by_contra hns
      have h1 := hj j hns
      simp at h1
    · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp [hij]

/-- Membership of an index `j` in `idealProdFieldEquivSet F t I`. -/
@[simp]
theorem mem_idealProdFieldEquivSet {F : Type*} [Field F] {t : ℕ}
    (I : Ideal (Fin t → F)) (j : Fin t) :
    j ∈ idealProdFieldEquivSet F t I ↔ ringIdemp F t j ∈ I :=
  Iff.rfl

/-- Membership of `x` in the ideal corresponding to a subset `S : Set (Fin t)`. -/
@[simp]
theorem mem_idealProdFieldEquivSet_symm {F : Type*} [Field F] {t : ℕ}
    (S : Set (Fin t)) (x : Fin t → F) :
    x ∈ (idealProdFieldEquivSet F t).symm S ↔ ∀ j, j ∉ S → x j = 0 :=
  Iff.rfl

/-- The product ring `Fin t → F` has exactly `2 ^ t` ideals. -/
theorem card_ideal_prodField (F : Type*) [Field F] (t : ℕ) :
    Nat.card (Ideal (Fin t → F)) = 2 ^ t := by
  rw [Nat.card_congr (idealProdFieldEquivSet F t), Nat.card_eq_fintype_card,
    Fintype.card_set, Fintype.card_fin]

/-- Equivalence between maximal ideals of `Fin t → F` and `Fin t`, whose inverse maps `j` to the
principal ideal generated by `1 - ringIdemp F t j`. -/
noncomputable def maximalIdealProdFieldEquiv (F : Type*) [Field F] (t : ℕ) :
    {I : Ideal (Fin t → F) // I.IsMaximal} ≃ Fin t :=
  let hmem_span : ∀ (j : Fin t) (x : Fin t → F),
      x ∈ Ideal.span {1 - ringIdemp F t j} ↔ x j = 0 := by
    intro j x
    rw [Ideal.mem_span_singleton]
    refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hx ↦ ⟨x, ?_⟩⟩
    · have hj := congrFun hr j
      simpa [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, ringIdemp_self] using hj
    · ext i
      by_cases hij : i = j <;> simp [hij, hx]
  let hisMax : ∀ j : Fin t, (Ideal.span {1 - ringIdemp F t j}).IsMaximal := by
    intro j
    have hker : RingHom.ker (Pi.evalRingHom (fun _ : Fin t ↦ F) j) =
        Ideal.span {1 - ringIdemp F t j} := by
      ext x
      simp [RingHom.mem_ker, hmem_span]
    rw [← hker]
    exact RingHom.ker_isMaximal_of_surjective _ (Function.surjective_eval j)
  let heq_span : ∀ (I : Ideal (Fin t → F)) (hI : I.IsMaximal) {j : Fin t},
      ringIdemp F t j ∉ I → I = Ideal.span {1 - ringIdemp F t j} := by
    intro I hI j hj
    refine hI.eq_of_le (fun htop ↦ ?_) fun x hx ↦ ?_
    · have h1 : (1 : Fin t → F) ∈ Ideal.span {1 - ringIdemp F t j} := htop ▸ Submodule.mem_top
      rw [hmem_span] at h1
      simp at h1
    · rw [hmem_span]
      by_contra hxj
      have hmul : ((x j)⁻¹ • ringIdemp F t j) * x = ringIdemp F t j := by
        ext i
        by_cases hij : i = j <;> simp [hij, hxj]
      have hmem : ringIdemp F t j ∈ I := hmul ▸ I.mul_mem_left _ hx
      exact hj hmem
  let hex : ∀ (I : Ideal (Fin t → F)) (hI : I.IsMaximal),
      ∃! j : Fin t, ringIdemp F t j ∉ I := by
    intro I hI
    have hex0 : ∃ j : Fin t, ringIdemp F t j ∉ I := by
      by_contra hall
      push Not at hall
      have h1 : (1 : Fin t → F) ∈ I := sum_ringIdemp F t ▸ I.sum_mem fun j _ ↦ hall j
      exact hI.ne_top (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one)
    obtain ⟨j, hj⟩ := hex0
    refine ⟨j, hj, fun k hk ↦ ?_⟩
    have hspan : Ideal.span {1 - ringIdemp F t j} = Ideal.span {1 - ringIdemp F t k} :=
      (heq_span I hI hj).symm.trans (heq_span I hI hk)
    have hmem : 1 - ringIdemp F t j ∈ Ideal.span {1 - ringIdemp F t k} :=
      hspan ▸ Ideal.subset_span rfl
    rw [hmem_span] at hmem
    by_contra hne
    rw [Pi.sub_apply, Pi.one_apply, ringIdemp_ne F t hne, sub_zero] at hmem
    exact one_ne_zero hmem
  { toFun I := (hex I.1 I.2).choose
    invFun j := ⟨Ideal.span {1 - ringIdemp F t j}, hisMax j⟩
    left_inv I := Subtype.ext (heq_span I.1 I.2 (hex I.1 I.2).choose_spec.1).symm
    right_inv j := by
      refine ((hex _ (hisMax j)).choose_spec.2 j ?_).symm
      dsimp only
      rw [hmem_span]
      simp }

/-- Underlying ideal of `(maximalIdealProdFieldEquiv F t).symm j`. -/
@[simp]
theorem coe_maximalIdealProdFieldEquiv_symm {F : Type*} [Field F] {t : ℕ} (j : Fin t) :
    ((maximalIdealProdFieldEquiv F t).symm j : Ideal (Fin t → F)) =
      Ideal.span {1 - ringIdemp F t j} :=
  rfl

/-- Characterization of `maximalIdealProdFieldEquiv F t I = j`. -/
theorem maximalIdealProdFieldEquiv_apply_eq_iff {F : Type*} [Field F] {t : ℕ}
    (I : {I : Ideal (Fin t → F) // I.IsMaximal}) (j : Fin t) :
    maximalIdealProdFieldEquiv F t I = j ↔
      (I : Ideal (Fin t → F)) = Ideal.span {1 - ringIdemp F t j} := by
  rw [← coe_maximalIdealProdFieldEquiv_symm j, ← Subtype.ext_iff, ← Equiv.eq_symm_apply]

/-- The product ring `Fin t → F` has exactly `t` maximal ideals. -/
theorem card_maximalIdeal_prodField (F : Type*) [Field F] (t : ℕ) :
    Nat.card {I : Ideal (Fin t → F) // I.IsMaximal} = t :=
  (Nat.card_congr (maximalIdealProdFieldEquiv F t)).trans (Nat.card_fin t)

end Ideals

/-! ### Orthogonal primitive idempotents and automorphism permutation action -/

section PrimitiveIdempotents

private lemma ringIdemp_injective (F : Type*) [Field F] (t : ℕ) :
    Function.Injective (ringIdemp F t) := by
  intro i j hij
  have hi := congrFun hij i
  by_contra hne
  rw [ringIdemp_self, ringIdemp_ne F t hne] at hi
  exact one_ne_zero hi

/-- The standard basis idempotents `ringIdemp F t j` are pairwise orthogonal. -/
theorem pairwise_orthogonal_ringIdemp (F : Type*) [Semiring F] (t : ℕ) :
    Pairwise fun i j : Fin t ↦ ringIdemp F t i * ringIdemp F t j = 0 := by
  intro i j hij
  simp [hij]

/-- Each standard basis idempotent `ringIdemp F t j` is a primitive idempotent of `Fin t → F`. -/
theorem isPrimitiveIdempotent_ringIdemp (F : Type*) [Field F] (t : ℕ) (j : Fin t) :
    TauCeti.IsPrimitiveIdempotent (ringIdemp F t j) := by
  refine TauCeti.isPrimitiveIdempotent_of_eq_zero_or_eq (by simp [IsIdempotentElem])
    (fun h ↦ by simpa using congrFun h j) fun f hf hef _ ↦ ?_
  have hfj : IsIdempotentElem (f j) := congrFun hf.eq j
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hfj with h0 | h1
  · refine Or.inl ?_
    ext i
    rw [← hef, Pi.mul_apply]
    by_cases hij : i = j <;> simp [hij, h0]
  · refine Or.inr ?_
    ext i
    rw [← hef, Pi.mul_apply]
    by_cases hij : i = j <;> simp [hij, h1]

private lemma existsUnique_eq_ringIdemp_of_isPrimitiveIdempotent {F : Type*} [Field F] {t : ℕ}
    {e : Fin t → F} (he : TauCeti.IsPrimitiveIdempotent e) :
    ∃! k : Fin t, e = ringIdemp F t k := by
  have he_cent : e ∈ TauCeti.centralIdempotents (Fin t → F) :=
    TauCeti.mem_centralIdempotents.mpr
      ⟨he.isIdempotentElem, Subring.mem_center_iff.mpr fun x ↦ mul_comm x e⟩
  have hcoord : ∀ i : Fin t, e i = 0 ∨ e i = 1 := by
    intro i
    have hi := (TauCeti.centralIdempotentsPiEquiv (fun _ : Fin t ↦ F) ⟨e, he_cent⟩ i).2
    have hi' : ((TauCeti.centralIdempotentsPiEquiv (fun _ : Fin t ↦ F) ⟨e, he_cent⟩ i : F)) ∈
        ({0, 1} : Set F) :=
      TauCeti.centralIdempotents_eq_pair F ▸ hi
    simpa using hi'
  obtain ⟨k, hk⟩ := Function.ne_iff.mp he.ne_zero
  have hek : e k = 1 := (hcoord k).resolve_left hk
  have hsub_idem : IsIdempotentElem (e - ringIdemp F t k) := by
    ext i
    by_cases hik : i = k
    · subst hik
      simp [hek]
    · rcases hcoord i with hi | hi <;> simp [hik, hi]
  have hmul1 : ringIdemp F t k * (e - ringIdemp F t k) = 0 := by
    ext i
    by_cases hik : i = k <;> simp [hik, hek]
  have hmul2 : (e - ringIdemp F t k) * ringIdemp F t k = 0 := by
    rw [mul_comm, hmul1]
  have heq : e = ringIdemp F t k := by
    rcases he.eq_zero_or_eq_zero_of_add
        (isPrimitiveIdempotent_ringIdemp F t k).isIdempotentElem
        hsub_idem hmul1 hmul2 (add_sub_cancel _ _) with h0 | h0
    · exact absurd h0 (isPrimitiveIdempotent_ringIdemp F t k).ne_zero
    · exact sub_eq_zero.mp h0
  exact ⟨k, heq, fun k' hk' ↦ (ringIdemp_injective F t (heq.symm.trans hk')).symm⟩

/-- Every ring automorphism of `Fin t → F` maps each basis idempotent `ringIdemp F t j` to a
unique basis idempotent `ringIdemp F t k`. -/
theorem existsUnique_ringAut_ringIdemp {F : Type*} [Field F] {t : ℕ}
    (σ : (Fin t → F) ≃+* (Fin t → F)) (j : Fin t) :
    ∃! k : Fin t, σ (ringIdemp F t j) = ringIdemp F t k :=
  existsUnique_eq_ringIdemp_of_isPrimitiveIdempotent ((isPrimitiveIdempotent_ringIdemp F t j).map σ)

/-- Group homomorphism from `Aut(Fin t → F)` to `Equiv.Perm (Fin t)` recording the permutation of
the standard basis idempotents. -/
noncomputable def permOfRingAut (F : Type*) [Field F] (t : ℕ) :
    ((Fin t → F) ≃+* (Fin t → F)) →* Equiv.Perm (Fin t) where
  toFun σ :=
    Equiv.ofBijective (fun j ↦ (existsUnique_ringAut_ringIdemp σ j).choose)
      (Finite.injective_iff_bijective.mp fun i j hij ↦ by
        have hi := (existsUnique_ringAut_ringIdemp σ i).choose_spec.1
        have hj := (existsUnique_ringAut_ringIdemp σ j).choose_spec.1
        have heq := congrFun (σ.injective (hi.trans (hij ▸ hj.symm))) i
        by_contra hne
        rw [ringIdemp_self, ringIdemp_ne F t hne] at heq
        exact one_ne_zero heq)
  map_one' := by
    refine Equiv.Perm.ext fun j ↦ ?_
    exact ((existsUnique_ringAut_ringIdemp (1 : (Fin t → F) ≃+* (Fin t → F)) j).choose_spec.2
      j rfl).symm
  map_mul' σ τ := by
    refine Equiv.Perm.ext fun j ↦ ?_
    have h1 : τ (ringIdemp F t j) =
        ringIdemp F t (existsUnique_ringAut_ringIdemp τ j).choose :=
      (existsUnique_ringAut_ringIdemp τ j).choose_spec.1
    have h2 : σ (ringIdemp F t (existsUnique_ringAut_ringIdemp τ j).choose) =
        ringIdemp F t
          (existsUnique_ringAut_ringIdemp σ (existsUnique_ringAut_ringIdemp τ j).choose).choose :=
      (existsUnique_ringAut_ringIdemp σ _).choose_spec.1
    refine ((existsUnique_ringAut_ringIdemp (σ * τ) j).choose_spec.2
      ((existsUnique_ringAut_ringIdemp σ (existsUnique_ringAut_ringIdemp τ j).choose).choose)
      ?_).symm
    dsimp only
    conv_lhs => rw [RingAut.mul_apply, h1, h2]

/-- Action of a ring automorphism `σ` on the `j`-th standard basis idempotent. -/
@[simp, grind =]
theorem ringAut_ringIdemp {F : Type*} [Field F] {t : ℕ}
    (σ : (Fin t → F) ≃+* (Fin t → F)) (j : Fin t) :
    σ (ringIdemp F t j) = ringIdemp F t (permOfRingAut F t σ j) := by
  exact (existsUnique_ringAut_ringIdemp σ j).choose_spec.1

end PrimitiveIdempotents

/-! ### Component decomposition of ring automorphisms -/

section ComponentDecomposition

private lemma smul_ringIdemp_mul_ringIdemp {F : Type*} [Semiring F] {t : ℕ}
    (a : F) (j : Fin t) :
    (a • ringIdemp F t j) * ringIdemp F t j = a • ringIdemp F t j := by
  ext i
  by_cases hij : i = j <;> simp [hij]

private lemma mul_ringIdemp_eq_smul {F : Type*} [Semiring F] {t : ℕ}
    (y : Fin t → F) (k : Fin t) :
    y * ringIdemp F t k = y k • ringIdemp F t k := by
  ext i
  by_cases hik : i = k <;> simp [hik]

/-- The `j`-th field automorphism component `F ≃+* F` of a ring automorphism
`θ : (Fin t → F) ≃+* (Fin t → F)`. -/
noncomputable def ringAutComponent (F : Type*) [Field F] (t : ℕ)
    (θ : (Fin t → F) ≃+* (Fin t → F)) (j : Fin t) : F ≃+* F where
  toFun a := θ (a • ringIdemp F t j) (permOfRingAut F t θ j)
  invFun b := θ.symm (b • ringIdemp F t (permOfRingAut F t θ j)) j
  map_add' a b := by rw [add_smul, map_add, Pi.add_apply]
  map_mul' a b := by
    have hmul : (a • ringIdemp F t j) * (b • ringIdemp F t j) = (a * b) • ringIdemp F t j := by
      ext i
      by_cases hij : i = j <;> simp [hij]
    rw [← hmul, map_mul, Pi.mul_apply]
  left_inv a := by
    have h1 : θ (a • ringIdemp F t j) =
        θ (a • ringIdemp F t j) (permOfRingAut F t θ j) •
          ringIdemp F t (permOfRingAut F t θ j) := by
      have hsm : (a • ringIdemp F t j) * ringIdemp F t j = a • ringIdemp F t j := by
        ext i
        by_cases hij : i = j <;> simp [hij]
      conv_lhs => rw [← hsm, map_mul, ringAut_ringIdemp]
      ext i
      by_cases hik : i = permOfRingAut F t θ j <;> simp [hik]
    have h2 := congrFun (congrArg θ.symm h1) j
    rw [θ.symm_apply_apply] at h2
    simpa using h2.symm
  right_inv b := by
    have hsymm : θ.symm (ringIdemp F t (permOfRingAut F t θ j)) = ringIdemp F t j :=
      θ.symm_apply_eq.mpr (ringAut_ringIdemp θ j).symm
    have h1 : θ.symm (b • ringIdemp F t (permOfRingAut F t θ j)) =
        θ.symm (b • ringIdemp F t (permOfRingAut F t θ j)) j • ringIdemp F t j := by
      have hsm : (b • ringIdemp F t (permOfRingAut F t θ j)) *
          ringIdemp F t (permOfRingAut F t θ j) =
          b • ringIdemp F t (permOfRingAut F t θ j) := by
        ext i
        by_cases hik : i = permOfRingAut F t θ j <;> simp [hik]
      conv_lhs => rw [← hsm, map_mul, hsymm]
      ext i
      by_cases hij : i = j <;> simp [hij]
    have h2 := congrFun (congrArg θ h1) (permOfRingAut F t θ j)
    rw [θ.apply_symm_apply] at h2
    simpa using h2.symm

/-- Evaluation of `ringAutComponent F t θ j` at `a : F`. -/
@[simp, grind =]
theorem ringAutComponent_apply {F : Type*} [Field F] {t : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) (j : Fin t) (a : F) :
    ringAutComponent F t θ j a = θ (a • ringIdemp F t j) (permOfRingAut F t θ j) :=
  rfl

private lemma ringAut_smul_ringIdemp {F : Type*} [Field F] {t : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) (a : F) (j : Fin t) :
    θ (a • ringIdemp F t j) =
      ringAutComponent F t θ j a • ringIdemp F t (permOfRingAut F t θ j) := by
  conv_lhs =>
    rw [← smul_ringIdemp_mul_ringIdemp, map_mul, ringAut_ringIdemp, mul_ringIdemp_eq_smul]
  rfl

/-- Expansion of `θ (∑ j, α j • ringIdemp F t j)` in terms of `ringAutComponent` and
`permOfRingAut`. -/
theorem ringAut_sum_smul_ringIdemp {F : Type*} [Field F] {t : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) (α : Fin t → F) :
    θ (∑ j, α j • ringIdemp F t j) =
      ∑ j, ringAutComponent F t θ j (α j) • ringIdemp F t (permOfRingAut F t θ j) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ ringAut_smul_ringIdemp θ (α j) j

/-- Existence and uniqueness of the field automorphism components `ψ : Fin t → (F ≃+* F)` of a
ring automorphism `θ : (Fin t → F) ≃+* (Fin t → F)`. -/
theorem existsUnique_components_ringAut {F : Type*} [Field F] {t : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) :
    ∃! ψ : Fin t → (F ≃+* F),
      ∀ α : Fin t → F, θ (∑ j, α j • ringIdemp F t j) = ∑ j, ψ j (α j) • θ (ringIdemp F t j) := by
  refine ⟨ringAutComponent F t θ, fun α ↦ ?_, fun ψ hψ ↦ ?_⟩
  · rw [ringAut_sum_smul_ringIdemp]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ringAut_ringIdemp]
  · ext k a
    have hspec := hψ (a • ringIdemp F t k)
    have hsum_lhs : ∑ j : Fin t, (a • ringIdemp F t k) j • ringIdemp F t j =
        a • ringIdemp F t k :=
      (eq_sum_smul_ringIdemp F t (a • ringIdemp F t k)).symm
    have hsum_rhs : ∑ j : Fin t, ψ j ((a • ringIdemp F t k) j) • θ (ringIdemp F t j) =
        ψ k a • θ (ringIdemp F t k) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    rw [hsum_lhs, hsum_rhs, ringAut_ringIdemp] at hspec
    have heval := congrFun hspec (permOfRingAut F t θ k)
    simpa [ringAutComponent_apply] using heval.symm

/-- Coordinatewise action of `θ : (Fin t → F) ≃+* (Fin t → F)` on `α : Fin t → F`. -/
theorem ringAut_apply {F : Type*} [Field F] {t : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) (α : Fin t → F) (i : Fin t) :
    θ α i =
      ringAutComponent F t θ ((permOfRingAut F t θ).symm i) (α ((permOfRingAut F t θ).symm i)) := by
  conv_lhs => rw [eq_sum_smul_ringIdemp F t α]
  rw [ringAut_sum_smul_ringIdemp, Finset.sum_apply,
    Finset.sum_eq_single ((permOfRingAut F t θ).symm i)]
  · simp
  · intro j _ hj
    have hne : i ≠ permOfRingAut F t θ j := fun h ↦ hj ((Equiv.symm_apply_eq _).mpr h).symm
    simp [hne]
  · simp

/-- Reconstruct a ring automorphism of `Fin t → F` from a family of field automorphisms
`ψ : Fin t → (F ≃+* F)` and a coordinate permutation `π : Equiv.Perm (Fin t)`. -/
def ringAutOfComponents (F : Type*) [Field F] (t : ℕ)
    (ψ : Fin t → (F ≃+* F)) (π : Equiv.Perm (Fin t)) :
    (Fin t → F) ≃+* (Fin t → F) where
  toFun α i := ψ (π.symm i) (α (π.symm i))
  invFun β j := (ψ j).symm (β (π j))
  left_inv α := by ext j; simp
  right_inv β := by ext i; simp
  map_add' α β := by ext i; simp
  map_mul' α β := by ext i; simp

/-- Coordinatewise evaluation of `ringAutOfComponents F t ψ π`. -/
@[simp, grind =]
theorem ringAutOfComponents_apply {F : Type*} [Field F] {t : ℕ}
    (ψ : Fin t → (F ≃+* F)) (π : Equiv.Perm (Fin t)) (α : Fin t → F) (i : Fin t) :
    ringAutOfComponents F t ψ π α i = ψ (π.symm i) (α (π.symm i)) :=
  rfl

/-- The permutation induced by `ringAutOfComponents F t ψ π` is `π`. -/
@[simp]
theorem permOfRingAut_ringAutOfComponents {F : Type*} [Field F] {t : ℕ}
    (ψ : Fin t → (F ≃+* F)) (π : Equiv.Perm (Fin t)) :
    permOfRingAut F t (ringAutOfComponents F t ψ π) = π := by
  refine Equiv.Perm.ext fun j ↦ ?_
  have h1 := ringAut_ringIdemp (ringAutOfComponents F t ψ π) j
  have h2 : ringAutOfComponents F t ψ π (ringIdemp F t j) = ringIdemp F t (π j) := by
    ext i
    by_cases hij : i = π j
    · subst hij
      simp
    · have hne : π.symm i ≠ j := fun h ↦ hij ((Equiv.symm_apply_eq π).mp h)
      simp [hij, hne]
  exact ringIdemp_injective F t (h1.symm.trans h2)

/-- The `j`-th field automorphism component of `ringAutOfComponents F t ψ π` is `ψ j`. -/
@[simp]
theorem ringAutComponent_ringAutOfComponents {F : Type*} [Field F] {t : ℕ}
    (ψ : Fin t → (F ≃+* F)) (π : Equiv.Perm (Fin t)) (j : Fin t) :
    ringAutComponent F t (ringAutOfComponents F t ψ π) j = ψ j := by
  ext a
  simp

/-- Any ring automorphism of `Fin t → F` equals `ringAutOfComponents` applied to its field
components and basis permutation. -/
@[simp]
theorem ringAutOfComponents_ringAutComponent_permOfRingAut {F : Type*} [Field F] {t : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) :
    ringAutOfComponents F t (ringAutComponent F t θ) (permOfRingAut F t θ) = θ := by
  ext α i
  exact (ringAut_apply θ α i).symm

/-- The field components of the identity ring automorphism are trivial. -/
@[simp]
theorem ringAutComponent_one {F : Type*} [Field F] {t : ℕ} (j : Fin t) :
    ringAutComponent F t (1 : (Fin t → F) ≃+* (Fin t → F)) j = 1 := by
  ext a
  simp

/-- Twisted multiplication formula for `ringAutComponent` under composition of automorphisms. -/
theorem ringAutComponent_mul {F : Type*} [Field F] {t : ℕ}
    (θ₁ θ₂ : (Fin t → F) ≃+* (Fin t → F)) (j : Fin t) :
    ringAutComponent F t (θ₁ * θ₂) j =
      ringAutComponent F t θ₁ (permOfRingAut F t θ₂ j) * ringAutComponent F t θ₂ j := by
  ext a
  have h : (θ₁ * θ₂) (a • ringIdemp F t j) =
      ringAutComponent F t θ₁ (permOfRingAut F t θ₂ j) (ringAutComponent F t θ₂ j a) •
        ringIdemp F t (permOfRingAut F t (θ₁ * θ₂) j) := by
    rw [RingAut.mul_apply, ringAut_smul_ringIdemp, ringAut_smul_ringIdemp, map_mul]
    rfl
  have heval := congrFun h (permOfRingAut F t (θ₁ * θ₂) j)
  simpa using heval

end ComponentDecomposition

/-! ### Subgroups `G₁` and `G₂` and structure of `Aut(Fin t → F)` -/

section SubgroupStructure

/-- The subgroup `G₁` of automorphisms of `Fin t → F` fixing every standard basis idempotent. -/
def autSubgroupG1 (F : Type*) [Field F] (t : ℕ) :
    Subgroup ((Fin t → F) ≃+* (Fin t → F)) where
  carrier := {θ | ∀ j, θ (ringIdemp F t j) = ringIdemp F t j}
  one_mem' _ := rfl
  mul_mem' h₁ h₂ j := by rw [RingAut.mul_apply, h₂ j, h₁ j]
  inv_mem' {θ} h j := by
    have hj := congrArg θ.symm (h j)
    rw [θ.symm_apply_apply] at hj
    exact hj.symm

/-- Membership in `autSubgroupG1 F t` is equivalent to inducing the trivial permutation on the
basis idempotents. -/
@[simp]
theorem mem_autSubgroupG1_iff {F : Type*} [Field F] {t : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) :
    θ ∈ autSubgroupG1 F t ↔ permOfRingAut F t θ = 1 := by
  change (∀ j, θ (ringIdemp F t j) = ringIdemp F t j) ↔ permOfRingAut F t θ = 1
  simp_rw [ringAut_ringIdemp]
  exact ⟨fun h ↦ Equiv.Perm.ext fun j ↦ ringIdemp_injective F t (h j),
    fun h j ↦ by rw [h, Equiv.Perm.one_apply]⟩

/-- The subgroup `G₂` of automorphisms of `Fin t → F` fixing the diagonal subring `F · 1`. -/
def autSubgroupG2 (F : Type*) [Field F] (t : ℕ) :
    Subgroup ((Fin t → F) ≃+* (Fin t → F)) where
  carrier := {θ | ∀ a : F, θ (fun _ ↦ a) = fun _ ↦ a}
  one_mem' _ := rfl
  mul_mem' h₁ h₂ a := by rw [RingAut.mul_apply, h₂ a, h₁ a]
  inv_mem' {θ} h a := by
    have ha := congrArg θ.symm (h a)
    rw [θ.symm_apply_apply] at ha
    exact ha.symm

/-- Membership in `autSubgroupG2 F t` is equivalent to having trivial field automorphism
components at every coordinate. -/
@[simp]
theorem mem_autSubgroupG2_iff {F : Type*} [Field F] {t : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) :
    θ ∈ autSubgroupG2 F t ↔ ∀ j, ringAutComponent F t θ j = RingEquiv.refl F := by
  change (∀ a : F, θ (fun _ ↦ a) = fun _ ↦ a) ↔
    ∀ j, ringAutComponent F t θ j = RingEquiv.refl F
  refine ⟨fun h j ↦ RingEquiv.ext fun a ↦ ?_, fun h a ↦ ?_⟩
  · have ha := congrFun (h a) (permOfRingAut F t θ j)
    rw [ringAut_apply, Equiv.symm_apply_apply] at ha
    exact ha
  · have hconst : (fun _ : Fin t ↦ a) = ∑ j : Fin t, a • ringIdemp F t j :=
      eq_sum_smul_ringIdemp F t (fun _ ↦ a)
    conv_lhs => rw [hconst, ringAut_sum_smul_ringIdemp]
    simp_rw [h, RingEquiv.refl_apply]
    rw [Equiv.sum_comp (permOfRingAut F t θ) (fun k : Fin t ↦ a • ringIdemp F t k)]
    exact hconst.symm

/-- The subgroup `G₁` is normal in `Aut(Fin t → F)`. -/
@[instance]
theorem normal_autSubgroupG1 (F : Type*) [Field F] (t : ℕ) :
    (autSubgroupG1 F t).Normal := by
  refine ⟨fun θ hθ g ↦ ?_⟩
  rw [mem_autSubgroupG1_iff] at hθ ⊢
  simp [hθ]

/-- Group isomorphism between `G₁` and `Fin t → (F ≃+* F)`. -/
noncomputable def autSubgroupG1MulEquivPi (F : Type*) [Field F] (t : ℕ) :
    autSubgroupG1 F t ≃* (Fin t → (F ≃+* F)) where
  toFun θ j := ringAutComponent F t θ.1 j
  invFun ψ := ⟨ringAutOfComponents F t ψ 1, (mem_autSubgroupG1_iff _).mpr (by simp)⟩
  left_inv θ := Subtype.ext <| by
    have h1 : permOfRingAut F t θ.1 = 1 := (mem_autSubgroupG1_iff θ.1).mp θ.2
    conv_rhs => rw [← ringAutOfComponents_ringAutComponent_permOfRingAut θ.1, h1]
  right_inv ψ := by
    ext j a
    simp
  map_mul' θ₁ θ₂ := by
    ext j a
    have h2 : permOfRingAut F t θ₂.1 = 1 := (mem_autSubgroupG1_iff θ₂.1).mp θ₂.2
    rw [Subgroup.coe_mul, ringAutComponent_mul, h2, Equiv.Perm.one_apply]
    rfl

/-- Evaluation of `autSubgroupG1MulEquivPi` at coordinate `j`. -/
@[simp]
theorem autSubgroupG1MulEquivPi_apply {F : Type*} [Field F] {t : ℕ}
    (θ : autSubgroupG1 F t) (j : Fin t) :
    autSubgroupG1MulEquivPi F t θ j = ringAutComponent F t θ.1 j :=
  rfl

/-- Underlying automorphism of `(autSubgroupG1MulEquivPi F t).symm ψ`. -/
@[simp]
theorem coe_autSubgroupG1MulEquivPi_symm {F : Type*} [Field F] {t : ℕ}
    (ψ : Fin t → (F ≃+* F)) :
    ((autSubgroupG1MulEquivPi F t).symm ψ : (Fin t → F) ≃+* (Fin t → F)) =
      ringAutOfComponents F t ψ 1 :=
  rfl

/-- Group isomorphism `(F ≃+* F) ≃* Multiplicative (ZMod r)` for a finite field `F` of
cardinality `ringChar F ^ r`, sending the Frobenius automorphism `x ↦ x ^ ringChar F` to
`Multiplicative.ofAdd 1`. -/
noncomputable def ringAutFiniteFieldMulEquivZMod (F : Type*) [Field F] [Finite F]
    {r : ℕ} [NeZero r] (hcard : Nat.card F = ringChar F ^ r) :
    (F ≃+* F) ≃* Multiplicative (ZMod r) :=
  have hp_prime : Nat.Prime (ringChar F) := CharP.char_is_prime F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp_prime⟩
  have : CharP F (ringChar F) := ringChar.charP F
  let frob : F ≃+* F := frobeniusEquiv F (ringChar F)
  have hfrob_pow : ∀ (k : ℕ) (x : F), (frob ^ k) x = x ^ ringChar F ^ k := by
    intro k x
    rw [RingAut.coe_pow]
    induction k generalizing x with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, frobeniusEquiv_def, ← pow_mul, ← pow_succ]
  have hspec : (∀ σ : F ≃+* F, σ ∈ Subgroup.zpowers frob) ∧ Nat.card (F ≃+* F) = r := by
    classical
    let _ := ZMod.algebra F (ringChar F)
    let eGal : (F ≃+* F) ≃* (F ≃ₐ[ZMod (ringChar F)] F) :=
      { toFun σ :=
          { σ with
            commutes' a := by
              obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective a
              simp }
        invFun τ := τ.toRingEquiv
        left_inv _ := by ext; rfl
        right_inv _ := by ext; rfl
        map_mul' _ _ := rfl }
    have hfin : Module.finrank (ZMod (ringChar F)) F = r := by
      have hpow : Nat.card F = ringChar F ^ Module.finrank (ZMod (ringChar F)) F := by
        rw [Module.natCard_eq_pow_finrank (K := ZMod (ringChar F)), Nat.card_zmod]
      rw [hcard] at hpow
      exact (Nat.pow_right_injective hp_prime.one_lt hpow).symm
    refine ⟨fun σ ↦ ?_, ?_⟩
    · obtain ⟨i, hi⟩ := FiniteField.exists_forall_apply_eq_pow (ZMod (ringChar F)) (ringChar F) F
        (eGal σ)
      have hpow : σ = frob ^ i := by
        ext x
        have hxi : σ x = x ^ ringChar F ^ i := by
          simpa [eGal, Nat.card_zmod] using hi x
        rw [hxi, hfrob_pow]
      rw [hpow, ← zpow_natCast]
      exact ⟨i, rfl⟩
    · have hcard_zmod : Fintype.card (ZMod r) = r := ZMod.card r
      rw [Nat.card_congr eGal.toEquiv, IsGalois.card_aut_eq_finrank, hfin, ← hcard_zmod, ZMod.card]
  (zmodMulEquivOfGenerator hspec.1 hspec.2).symm

/-- Evaluation of the inverse of `ringAutFiniteFieldMulEquivZMod` at `Multiplicative.ofAdd k`. -/
@[simp]
theorem ringAutFiniteFieldMulEquivZMod_symm_ofAdd_natCast (F : Type*) [Field F] [Finite F]
    {r : ℕ} [NeZero r] (hcard : Nat.card F = ringChar F ^ r) (k : ℕ) (x : F) :
    (ringAutFiniteFieldMulEquivZMod F hcard).symm (Multiplicative.ofAdd (k : ZMod r)) x =
      x ^ ringChar F ^ k := by
  have hk : ((k : ZMod r)) = ((k : ℤ) : ZMod r) := by norm_cast
  rw [ringAutFiniteFieldMulEquivZMod, MulEquiv.symm_symm, hk,
    zmodMulEquivOfGenerator_apply_ofAdd_intCast, zpow_natCast, RingAut.coe_pow]
  clear hk
  induction k generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, frobeniusEquiv_def, ← pow_mul, ← pow_succ]

/-- The inverse of `ringAutFiniteFieldMulEquivZMod` sends `Multiplicative.ofAdd 1` to the
Frobenius automorphism `x ↦ x ^ ringChar F`. -/
@[simp]
theorem ringAutFiniteFieldMulEquivZMod_symm_ofAdd_one (F : Type*) [Field F] [Finite F]
    {r : ℕ} [NeZero r] (hcard : Nat.card F = ringChar F ^ r) (x : F) :
    (ringAutFiniteFieldMulEquivZMod F hcard).symm (Multiplicative.ofAdd 1) x =
      x ^ ringChar F := by
  simpa using ringAutFiniteFieldMulEquivZMod_symm_ofAdd_natCast F hcard 1 x

/-- Group isomorphism `autSubgroupG1 F t ≃* (Fin t → Multiplicative (ZMod r))` when
`Nat.card F = ringChar F ^ r`. -/
noncomputable def autSubgroupG1MulEquivPiZMod (F : Type*) [Field F] [Finite F] (t : ℕ)
    {r : ℕ} [NeZero r] (hcard : Nat.card F = ringChar F ^ r) :
    autSubgroupG1 F t ≃* (Fin t → Multiplicative (ZMod r)) :=
  (autSubgroupG1MulEquivPi F t).trans
    (MulEquiv.piCongrRight fun _ ↦ ringAutFiniteFieldMulEquivZMod F hcard)

/-- Group isomorphism between `autSubgroupG2 F t` and `Equiv.Perm (Fin t)`. -/
noncomputable def autSubgroupG2MulEquivPerm (F : Type*) [Field F] (t : ℕ) :
    autSubgroupG2 F t ≃* Equiv.Perm (Fin t) where
  toFun θ := permOfRingAut F t θ.1
  invFun π :=
    ⟨ringAutOfComponents F t (fun _ ↦ RingEquiv.refl F) π,
      (mem_autSubgroupG2_iff _).mpr fun _ ↦ by simp⟩
  left_inv θ := Subtype.ext <| by
    have hcomp : ringAutComponent F t θ.1 = fun _ ↦ RingEquiv.refl F :=
      funext ((mem_autSubgroupG2_iff θ.1).mp θ.2)
    conv_rhs => rw [← ringAutOfComponents_ringAutComponent_permOfRingAut θ.1, hcomp]
  right_inv π := by simp
  map_mul' θ₁ θ₂ := map_mul (permOfRingAut F t) θ₁.1 θ₂.1

/-- Evaluation of `autSubgroupG2MulEquivPerm` on `θ : autSubgroupG2 F t`. -/
@[simp]
theorem autSubgroupG2MulEquivPerm_apply {F : Type*} [Field F] {t : ℕ}
    (θ : autSubgroupG2 F t) :
    autSubgroupG2MulEquivPerm F t θ = permOfRingAut F t θ.1 :=
  rfl

/-- Underlying automorphism of `(autSubgroupG2MulEquivPerm F t).symm π`. -/
@[simp]
theorem coe_autSubgroupG2MulEquivPerm_symm {F : Type*} [Field F] {t : ℕ}
    (π : Equiv.Perm (Fin t)) :
    ((autSubgroupG2MulEquivPerm F t).symm π : (Fin t → F) ≃+* (Fin t → F)) =
      ringAutOfComponents F t (fun _ ↦ RingEquiv.refl F) π :=
  rfl

/-- Group isomorphism between `Aut(Fin t → F) ⧸ G₁` and `Equiv.Perm (Fin t)`. -/
noncomputable def quotientAutSubgroupG1MulEquivPerm (F : Type*) [Field F] (t : ℕ) :
    ((Fin t → F) ≃+* (Fin t → F)) ⧸ autSubgroupG1 F t ≃* Equiv.Perm (Fin t) where
  toFun := QuotientGroup.lift (autSubgroupG1 F t) (permOfRingAut F t)
    fun x h ↦ MonoidHom.mem_ker.mpr ((mem_autSubgroupG1_iff x).mp h)
  invFun π := QuotientGroup.mk (ringAutOfComponents F t (fun _ ↦ RingEquiv.refl F) π)
  left_inv q := QuotientGroup.induction_on q fun θ ↦ QuotientGroup.eq.mpr <| by
    rw [QuotientGroup.lift_mk, mem_autSubgroupG1_iff, map_mul, map_inv,
      permOfRingAut_ringAutOfComponents, inv_mul_cancel]
  right_inv π := by
    rw [QuotientGroup.lift_mk, permOfRingAut_ringAutOfComponents]
  map_mul' := map_mul (QuotientGroup.lift (autSubgroupG1 F t) (permOfRingAut F t) _)

/-- Evaluation of `quotientAutSubgroupG1MulEquivPerm` on a coset `QuotientGroup.mk θ`. -/
@[simp]
theorem quotientAutSubgroupG1MulEquivPerm_mk {F : Type*} [Field F] {t : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) :
    quotientAutSubgroupG1MulEquivPerm F t (QuotientGroup.mk θ) = permOfRingAut F t θ :=
  rfl

/-- Group isomorphism `Aut(Fin t → F) ⧸ G₁ ≃* G₂`. -/
noncomputable def quotientAutSubgroupG1MulEquivG2 (F : Type*) [Field F] (t : ℕ) :
    ((Fin t → F) ≃+* (Fin t → F)) ⧸ autSubgroupG1 F t ≃* autSubgroupG2 F t :=
  (quotientAutSubgroupG1MulEquivPerm F t).trans (autSubgroupG2MulEquivPerm F t).symm

/-- Evaluation of `quotientAutSubgroupG1MulEquivG2` on a coset `QuotientGroup.mk θ`. -/
@[simp]
theorem quotientAutSubgroupG1MulEquivG2_mk {F : Type*} [Field F] {t : ℕ}
    (θ : (Fin t → F) ≃+* (Fin t → F)) :
    quotientAutSubgroupG1MulEquivG2 F t (QuotientGroup.mk θ) =
      (autSubgroupG2MulEquivPerm F t).symm (permOfRingAut F t θ) :=
  rfl

/-- Cardinality of the automorphism group of `Fin t → F` over a finite field `F` of cardinality
`ringChar F ^ r`. -/
theorem card_ringAut_prodField (F : Type*) [Field F] [Finite F] (t : ℕ)
    {r : ℕ} [NeZero r] (hcard : Nat.card F = ringChar F ^ r) :
    Nat.card ((Fin t → F) ≃+* (Fin t → F)) = r ^ t * Nat.factorial t := by
  have hG1 : Nat.card (autSubgroupG1 F t) = r ^ t := by
    rw [Nat.card_congr (autSubgroupG1MulEquivPiZMod F t hcard).toEquiv, Nat.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hQ : Nat.card (((Fin t → F) ≃+* (Fin t → F)) ⧸ autSubgroupG1 F t) = Nat.factorial t := by
    rw [Nat.card_congr (quotientAutSubgroupG1MulEquivPerm F t).toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [← (autSubgroupG1 F t).card_mul_index, Subgroup.index_eq_card, hG1, hQ]

/-- The subgroups `G₁` and `G₂` intersect trivially. -/
theorem autSubgroupG1_inf_G2_eq_bot (F : Type*) [Field F] (t : ℕ) :
    autSubgroupG1 F t ⊓ autSubgroupG2 F t = ⊥ := by
  rw [eq_bot_iff]
  rintro θ ⟨h1, h2⟩
  rw [Subgroup.mem_bot, ← ringAutOfComponents_ringAutComponent_permOfRingAut θ]
  have hperm : permOfRingAut F t θ = 1 := (mem_autSubgroupG1_iff θ).mp h1
  have hcomp : ringAutComponent F t θ = fun _ ↦ RingEquiv.refl F :=
    funext ((mem_autSubgroupG2_iff θ).mp h2)
  rw [hperm, hcomp]
  rfl

/-- Every automorphism of `Fin t → F` factors as a product `g₁ * g₂` with `g₁ ∈ G₁` and
`g₂ ∈ G₂`. -/
theorem exists_mul_mem_autSubgroupG1_G2 (F : Type*) [Field F] (t : ℕ) :
    ∀ θ : (Fin t → F) ≃+* (Fin t → F),
      ∃ g₁ ∈ autSubgroupG1 F t, ∃ g₂ ∈ autSubgroupG2 F t, θ = g₁ * g₂ := by
  intro θ
  set g₂ : (Fin t → F) ≃+* (Fin t → F) :=
    ringAutOfComponents F t (fun _ ↦ RingEquiv.refl F) (permOfRingAut F t θ)
  have hg₂ : g₂ ∈ autSubgroupG2 F t := (mem_autSubgroupG2_iff g₂).mpr fun _ ↦ by simp [g₂]
  refine ⟨θ * g₂⁻¹, ?_, g₂, hg₂, (inv_mul_cancel_right θ g₂).symm⟩
  rw [mem_autSubgroupG1_iff, map_mul, map_inv]
  simp [g₂]

/-- The subgroup join `G₁ ⊔ G₂` equals the entire automorphism group `Aut(Fin t → F)`. -/
theorem autSubgroupG1_sup_G2_eq_top (F : Type*) [Field F] (t : ℕ) :
    autSubgroupG1 F t ⊔ autSubgroupG2 F t = ⊤ := by
  rw [eq_top_iff]
  intro θ _
  obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := exists_mul_mem_autSubgroupG1_G2 F t θ
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hg₁) (Subgroup.mem_sup_right hg₂)

end SubgroupStructure

end Papers.arxiv_2205_08964
