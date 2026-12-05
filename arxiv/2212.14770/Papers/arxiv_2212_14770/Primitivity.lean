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

public import PaperLib.Algebra.Hyperstructure.KrasnerQuotient
public import Mathlib.RingTheory.Ideal.Operations
public import Papers.arxiv_2212_14770.Preliminaries

/-!
# Primitive Hyperideals, Simple Quotient Characterizations, and Primitive Hyperrings

This module formalizes Section 3.2 (*Primitivity*) of Bijan Davvaz, Amartya Goswami, and
Karin-Therese Howell, *Primitive Hyperideals and Hyperstructure spaces of hyperrings*
(`arXiv:2212.14770v1`), strictly inside `namespace Papers.arxiv_2212_14770`, on top of
`Papers.arxiv_2212_14770.Preliminaries`. All results use standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source correspondence (`main.tex`, lines 234–298)
- **Definitions (`line 236`)**: `IsPrimitive`, `IsPrimitiveHyperring`, `PrimSpectrum` (in
  `Defs.lean`), plus `isPrimitive_ne_top`, `not_isPrimitive_top`, `isPrimitive_annihilator`,
  `isPrimitiveHyperring_iff_exists_isSimple_isFaithful`, `isPrimitiveHyperring_nontrivial`,
  `PrimSpectrum.ne_top`.
- **Prop. 3.6 (, `lines 238–248`)**:
  `isPrime_of_isPrimitive`, `PrimSpectrum.isPrime`.
- **Prop. 3.7 (, `lines 250–256`) & commutative/discrete bridges**:
  `isPrimitive_of_isMaximal`, `isPrime_of_isMaximal`, `rightHyperidealOrderIso`,
  `rightHyperidealOrderIso_apply`, `toRightHyperideal_colon`, `isPrimitive_iff_isMaximal`,
  `discreteHyper_hyperidealOrderIso_mul`, `discreteHyper_isMaximal_hyperidealOrderIso_iff`,
  `discreteHyper_isPrimitive_hyperidealOrderIso_iff`,
  `discreteHyper_isPrime_hyperidealOrderIso_iff`.
- **Prop. 3.8 (`lines 260–269`)**: `annihilator_compHom`, `rsmul_eq_of_map_eq`,
  `descendOfSurjective`, `descendOfSurjective_rsmul_apply`, `hyperideal_map_comap_of_surjective`,
  `isPrimitive_comap_of_surjective`, `isPrimitive_map_of_surjective`,
  `isPrimitive_comap_iff_of_surjective`, `isPrimitive_map_iff_of_surjective`,
  `isPrimitive_iff_isPrimitiveHyperring_quotient`.
- **Lemma 3.9 (, `lines 273–280`)**: `coe_top_mul_top_subset_iff`,
  `topRsmul_quotient_eq_bot_iff`, `isSimple_quotient_iff`,
  `isSimple_iff_exists_isMaximal_quotient_nonUnital`, `isMaximal_not_coe_top_mul_top_subset`,
  `isSimple_quotient_iff_isMaximal`, `isSimple_iff_exists_isMaximal_quotient`, and the $2\mathbb{Z}$
  non-unital counterexample (`evenIntSubring`, `multFourRightHyperideal`,
  `not_isSimple_quotient_maximal_evenInt`, `exists_maximal_rightHyperideal_not_isSimple_quotient`).
- **Prop. 3.10 (, `lines 282–293`) & Cor. 3.11 (`lines 295–297`)**:
  `coe_rightHyperidealColon`, `isPrimitive_colon_of_isMaximal`, `rightHyperidealColon_le`,
  `isMaximal_isPrimitive_colon`, `exists_isPrimitive_le_of_isMaximal_rightHyperideal`,
  `le_rightHyperidealColon_of_toRightHyperideal_le`, `exists_isMaximal_not_top_mul_top_eq_colon`,
  `exists_isMaximal_eq_colon`, `exists_isMaximal_coe_eq_colon`,
  `isPrimitive_iff_exists_isMaximal_colon`, `isPrimitive_iff_exists_isMaximal_eq_colon`.
- **Multivalued realizations**: `isPrimitiveHyperring_of_krasnerHyperfield`,
  `isPrimitiveHyperring_krasnerQuotientRatTop`, `exists_multivalued_primitiveHyperring`,
  `PrimSpectrum.instNonemptyOfNontrivial`, `exists_nontrivial_primitive_hyperideal_natSignHyper`.

## Formalization Notes
- **Converse of Lemma 3.9 (, `line 274`) over non-unital hyperrings**:
  Over a general non-unital hyperring $R$, $R/\mathfrak{m}$ is simple iff $\mathfrak{m}$ is maximal
  and $R^2 \not\subseteq \mathfrak{m}$ (required by $(R/\mathfrak{m}) R \neq \{0\}$). We prove the
  unconditional unital equivalence (`isSimple_iff_exists_isMaximal_quotient`), the sharp non-unital
  repair (`isSimple_quotient_iff`, `isSimple_iff_exists_isMaximal_quotient_nonUnital`), and the
  $2\mathbb{Z} / 4\mathbb{Z}$ counterexample (`not_isSimple_quotient_maximal_evenInt`).
-/

public section

namespace Papers.arxiv_2212_14770

universe u v w

/-! ### Section 1: Simple Quotient Hypermodules and Maximal Right Hyperideals -/

section SimpleQuotientsNonUnital
variable {R : Type u} [NonUnitalKrasnerHyperring R]

/-- Over a non-unital Krasner hyperring `R`, the square hyperideal `⊤ * ⊤` ($R^2$) is contained in
a right hyperideal `m` if and only if every product `r * s` of elements of `R` belongs to `m`. -/
theorem coe_top_mul_top_subset_iff {m : RightHyperideal R} :
    ((⊤ : Hyperideal R) * (⊤ : Hyperideal R) : Set R) ⊆ m ↔ ∀ r s : R, r * s ∈ m := by
  refine ⟨fun h r s ↦ h (Hyperideal.mul_mem_mul (Hyperideal.mem_top r) (Hyperideal.mem_top s)),
    fun h x hx ↦ ?_⟩
  rcases Hyperideal.mem_mul_iff.mp hx with ⟨l, _, _, hxl⟩
  exact m.haddList_subset (fun y hy ↦ let ⟨p, _, hp⟩ := List.mem_map.mp hy; hp ▸ h p.1 p.2) hxl

/-- The total scalar action subhypermodule `(R ⧸ rightHyperidealToSubhypermodule m) R` vanishes if
and only if `⊤ * ⊤` ($R^2$) is contained in `m`. -/
theorem topRsmul_quotient_eq_bot_iff {m : RightHyperideal R} :
    Subhypermodule.topRsmul R (R ⧸ rightHyperidealToSubhypermodule m) = ⊥ ↔
      ((⊤ : Hyperideal R) * (⊤ : Hyperideal R) : Set R) ⊆ m := by
  rw [Subhypermodule.topRsmul_eq_bot_iff, coe_top_mul_top_subset_iff]
  refine ⟨fun h r s ↦ ?_, fun h q s ↦ Subhypermodule.Quotient.ind (fun r ↦ ?_) q⟩
  · have hrs := h (Subhypermodule.Quotient.mk (rightHyperidealToSubhypermodule m) r) s
    rwa [Subhypermodule.Quotient.mk_rsmul, KrasnerHypermodule.rsmul_self_eq_mul,
      Subhypermodule.Quotient.mk_eq_zero_iff, mem_rightHyperidealToSubhypermodule] at hrs
  · rw [Subhypermodule.Quotient.mk_rsmul, KrasnerHypermodule.rsmul_self_eq_mul,
      Subhypermodule.Quotient.mk_eq_zero_iff, mem_rightHyperidealToSubhypermodule]
    exact h r s

/-- For a right hyperideal `m` of a non-unital Krasner hyperring `R`, the quotient right
`R`-hypermodule `R ⧸ rightHyperidealToSubhypermodule m` is simple if and only if `m` is maximal
and `R^2` (`⊤ * ⊤`) is not contained in `m`. -/
theorem isSimple_quotient_iff {m : RightHyperideal R} :
    KrasnerHypermodule.IsSimple R (R ⧸ rightHyperidealToSubhypermodule m) ↔
      m.IsMaximal ∧ ¬ ((⊤ : Hyperideal R) * (⊤ : Hyperideal R) : Set R) ⊆ m := by
  rw [KrasnerHypermodule.isSimple_iff, ne_eq, topRsmul_quotient_eq_bot_iff,
    RightHyperideal.isMaximal_iff]
  let π := Subhypermodule.mkQ (rightHyperidealToSubhypermodule m)
  have hπ : Function.Surjective π :=
    Subhypermodule.mkQ_surjective (rightHyperidealToSubhypermodule m)
  constructor
  · rintro ⟨hR2, hdich⟩
    refine ⟨⟨fun htop ↦ hR2 (htop ▸ Set.subset_univ _), fun b hmb ↦ ?_⟩, hR2⟩
    have hker : π.ker ≤ rightHyperidealToSubhypermodule b := by
      rw [Subhypermodule.ker_mkQ, rightHyperidealToSubhypermodule_le_iff]; exact hmb.le
    rcases hdich ((rightHyperidealToSubhypermodule b).map π) with hbot | htop
    · have hcomap := subhypermodule_comap_map_of_ker_le hker
      rw [hbot] at hcomap
      change π.ker = rightHyperidealToSubhypermodule b at hcomap
      rw [Subhypermodule.ker_mkQ, rightHyperidealToSubhypermodule_inj] at hcomap
      exact absurd hcomap hmb.ne
    · have hcomap := subhypermodule_comap_map_of_ker_le hker
      rw [htop] at hcomap
      have htop_comap :
          (⊤ : Subhypermodule R (R ⧸ rightHyperidealToSubhypermodule m)).comap π = ⊤ :=
        Subhypermodule.eq_top_iff'.mpr fun _ ↦ trivial
      rw [htop_comap, ← rightHyperidealToSubhypermodule_top,
        rightHyperidealToSubhypermodule_inj] at hcomap
      exact hcomap.symm
  · rintro ⟨⟨_, hmax⟩, hR2⟩
    refine ⟨hR2, fun N ↦ ?_⟩
    let b : RightHyperideal R := subhypermoduleToRightHyperideal (N.comap π)
    have hmb : m ≤ b := fun x hx ↦ Subhypermodule.mem_comap.mpr
      (((Subhypermodule.mkQ_eq_zero_iff (K := rightHyperidealToSubhypermodule m)).mpr hx).symm ▸
        N.zero_mem)
    rcases eq_or_lt_of_le hmb with h_eq | h_lt
    · left; rw [← subhypermodule_map_comap_of_surjective hπ N]
      have hcomap : N.comap π = π.ker := by
        change rightHyperidealToSubhypermodule b = π.ker
        rw [← h_eq, Subhypermodule.ker_mkQ]
      rw [hcomap, Subhypermodule.eq_bot_iff]
      rintro _ ⟨x, hx, rfl⟩; exact HypermoduleHom.mem_ker.mp hx
    · right; rw [← subhypermodule_map_comap_of_surjective hπ N]
      have hcomap : N.comap π = ⊤ := by
        change rightHyperidealToSubhypermodule b = ⊤
        rw [hmax b h_lt, rightHyperidealToSubhypermodule_top]
      rw [hcomap, Subhypermodule.eq_top_iff']
      intro q; obtain ⟨x, rfl⟩ := hπ q; exact ⟨x, trivial, rfl⟩

/-- Over a non-unital Krasner hyperring `R`, a right `R`-hypermodule `M` is simple if and only if
it is isomorphic to `R ⧸ rightHyperidealToSubhypermodule m` for some maximal right hyperideal `m`
of `R` with `R^2` (`⊤ * ⊤`) not contained in `m`. -/
theorem isSimple_iff_exists_isMaximal_quotient_nonUnital {M : Type v}
    [AddCanonicalHypergroup M] [KrasnerHypermodule R M] :
    KrasnerHypermodule.IsSimple R M ↔ ∃ m : RightHyperideal R, m.IsMaximal ∧
      ¬ ((⊤ : Hyperideal R) * (⊤ : Hyperideal R) : Set R) ⊆ m ∧
      Nonempty (HypermoduleEquiv R M (R ⧸ rightHyperidealToSubhypermodule m)) := by
  refine ⟨fun hM ↦ ?_, fun ⟨m, hmax, hR2, ⟨e⟩⟩ ↦
    e.isSimple_iff.mpr (isSimple_quotient_iff.mpr ⟨hmax, hR2⟩)⟩
  have hne := hM.topRsmul_ne_bot
  rw [ne_eq, Subhypermodule.topRsmul_eq_bot_iff] at hne; push Not at hne
  rcases hne with ⟨m₀, r₀, hmr₀⟩
  have hm₀ : m₀ ≠ 0 := fun h0 ↦ hmr₀ (by rw [h0, KrasnerHypermodule.zero_rsmul])
  have hcyc : Subhypermodule.cyclic R m₀ = ⊤ :=
    (isSimple_iff_cyclic_eq_top hM.nontrivial).mp hM m₀ hm₀
  let e := (quotientElemAnnihilatorEquivOfCyclicEqTop hcyc).symm
  rcases isSimple_quotient_iff.mp (e.isSimple_iff.mp hM) with ⟨hmax, hR2⟩
  exact ⟨elemAnnihilator R m₀, hmax, hR2, ⟨e⟩⟩

end SimpleQuotientsNonUnital

section SimpleQuotientsUnital
variable {R : Type u} [KrasnerHyperring R]

/-- Over a unital Krasner hyperring `R`, no maximal right hyperideal contains `⊤ * ⊤` ($R^2$),
since `1 * 1 = 1 ∉ m`. -/
theorem isMaximal_not_coe_top_mul_top_subset {m : RightHyperideal R} (hm : m.IsMaximal) :
    ¬ ((⊤ : Hyperideal R) * (⊤ : Hyperideal R) : Set R) ⊆ m := by
  rw [coe_top_mul_top_subset_iff]
  intro h
  exact (RightHyperideal.isMaximal_iff.mp hm).1
    (RightHyperideal.eq_top_iff_one_mem.mpr (by simpa only [one_mul] using h 1 1))

/-- Over a unital Krasner hyperring `R`, the quotient `R ⧸ rightHyperidealToSubhypermodule m` is a
simple right `R`-hypermodule if and only if `m` is a maximal right hyperideal. -/
theorem isSimple_quotient_iff_isMaximal {m : RightHyperideal R} :
    KrasnerHypermodule.IsSimple R (R ⧸ rightHyperidealToSubhypermodule m) ↔ m.IsMaximal :=
  isSimple_quotient_iff.trans
    ⟨fun h ↦ h.1, fun hm ↦ ⟨hm, isMaximal_not_coe_top_mul_top_subset hm⟩⟩

/-- Over a unital Krasner hyperring `R`, a right `R`-hypermodule `M` is simple if and only if it is
isomorphic to `R ⧸ rightHyperidealToSubhypermodule m` for some maximal right hyperideal `m` of `R`.
-/
theorem isSimple_iff_exists_isMaximal_quotient {M : Type v} [AddCanonicalHypergroup M]
    [KrasnerHypermodule R M] :
    KrasnerHypermodule.IsSimple R M ↔ ∃ m : RightHyperideal R, m.IsMaximal ∧
      Nonempty (HypermoduleEquiv R M (R ⧸ rightHyperidealToSubhypermodule m)) := by
  rw [isSimple_iff_exists_isMaximal_quotient_nonUnital]
  exact ⟨fun ⟨m, hm, _, he⟩ ↦ ⟨m, hm, he⟩,
    fun ⟨m, hm, he⟩ ↦ ⟨m, hm, isMaximal_not_coe_top_mul_top_subset hm, he⟩⟩

end SimpleQuotientsUnital

/-! #### Non-Unital Counterexample on the Even-Integer Hyperring $2\mathbb{Z}$ -/

section NonUnitalCounterexample

/-- Commutative non-unital subring `2ℤ = {n : ℤ | 2 ∣ n}` of even integers. -/
def evenIntSubring : NonUnitalSubring ℤ where
  carrier := {n : ℤ | 2 ∣ n}
  mul_mem' ha _ := dvd_mul_of_dvd_left ha _
  zero_mem' := dvd_zero 2
  add_mem' ha hb := dvd_add ha hb
  neg_mem' ha := dvd_neg.mpr ha

/-- Membership characterization for `evenIntSubring`. -/
@[simp, grind =] theorem mem_evenIntSubring_iff {n : ℤ} : n ∈ evenIntSubring ↔ 2 ∣ n := by
  rfl

/-- Right hyperideal `4ℤ = {x ∈ 2ℤ | 4 ∣ x}` inside the discrete non-unital Krasner hyperring
`DiscreteHyper evenIntSubring`. -/
def multFourRightHyperideal : RightHyperideal (DiscreteHyper evenIntSubring) where
  carrier := {x : DiscreteHyper evenIntSubring | 4 ∣ (x.val : ℤ)}
  zero_mem' := dvd_zero 4
  hadd_subset' := by
    rintro ⟨a⟩ ⟨b⟩ (ha : 4 ∣ (a : ℤ)) (hb : 4 ∣ (b : ℤ)) ⟨z⟩ hz
    rw [DiscreteHyper.hadd_mk, Set.mem_singleton_iff, DiscreteHyper.mk.injEq] at hz
    subst hz; exact dvd_add ha hb
  neg_mem' ha := dvd_neg.mpr ha
  mul_right_mem' r ha := dvd_mul_of_dvd_left ha (r.val : ℤ)

/-- Membership characterization for `multFourRightHyperideal`. -/
@[simp, grind =] theorem mem_multFourRightHyperideal_iff {x : DiscreteHyper evenIntSubring} :
    x ∈ multFourRightHyperideal ↔ 4 ∣ (x.val : ℤ) := by
  rfl

/-- `multFourRightHyperideal` (`4ℤ`) is a maximal right hyperideal of `DiscreteHyper evenIntSubring`
(`2ℤ`). -/
theorem isMaximal_multFourRightHyperideal : multFourRightHyperideal.IsMaximal := by
  rw [RightHyperideal.isMaximal_iff]
  refine ⟨fun htop ↦ ?_, fun J hJ ↦ ?_⟩
  · have h2 : (⟨⟨2, dvd_refl 2⟩⟩ : DiscreteHyper evenIntSubring) ∈ multFourRightHyperideal :=
      htop ▸ trivial
    change (4 : ℤ) ∣ 2 at h2; omega
  · obtain ⟨⟨y, hy2⟩, hyJ, hy4⟩ := IsConcreteLE.exists_of_lt hJ
    change ¬ (4 : ℤ) ∣ y at hy4; change 2 ∣ y at hy2
    refine top_unique fun ⟨x, hx2⟩ _ ↦ ?_
    change 2 ∣ x at hx2
    have hmod : 4 ∣ x ∨ 4 ∣ (x - y) := by omega
    rcases hmod with hx4 | hxy4
    · exact hJ.le hx4
    · let d : DiscreteHyper evenIntSubring := ⟨⟨x - y, dvd_sub hx2 hy2⟩⟩
      have hsum : (⟨⟨x, hx2⟩⟩ : DiscreteHyper evenIntSubring) ∈
          HyperAdd.hadd d ⟨⟨y, hy2⟩⟩ := by
        rw [DiscreteHyper.hadd_mk, Set.mem_singleton_iff]
        exact DiscreteHyper.ext (Subtype.ext (sub_add_cancel x y).symm)
      exact J.hadd_subset (hJ.le hxy4) hyJ hsum

/-- Concrete counterexample on the commutative non-unital Krasner hyperring
`DiscreteHyper evenIntSubring` (`2ℤ`): `multFourRightHyperideal` (`4ℤ`) is a maximal right
hyperideal whose quotient carrier is nontrivial, yet the quotient right hypermodule is not simple
because `(2ℤ)^2 = 4ℤ` acts trivially on `2ℤ / 4ℤ`. -/
theorem not_isSimple_quotient_maximal_evenInt :
    multFourRightHyperideal.IsMaximal ∧
      Nontrivial
        (DiscreteHyper evenIntSubring ⧸
          rightHyperidealToSubhypermodule multFourRightHyperideal) ∧
      ¬ KrasnerHypermodule.IsSimple (DiscreteHyper evenIntSubring)
          (DiscreteHyper evenIntSubring ⧸
            rightHyperidealToSubhypermodule multFourRightHyperideal) := by
  refine ⟨isMaximal_multFourRightHyperideal,
    ⟨⟨Subhypermodule.mkQ (rightHyperidealToSubhypermodule multFourRightHyperideal)
        ⟨⟨2, dvd_refl 2⟩⟩, 0, fun h0 ↦ ?_⟩⟩, ?_⟩
  · rw [Subhypermodule.mkQ_eq_zero_iff, mem_rightHyperidealToSubhypermodule,
      mem_multFourRightHyperideal_iff] at h0
    change (4 : ℤ) ∣ 2 at h0; omega
  · rw [isSimple_quotient_iff]
    rintro ⟨_, hR2⟩; apply hR2; rw [coe_top_mul_top_subset_iff]
    rintro ⟨⟨_, k, rfl⟩⟩ ⟨⟨_, l, rfl⟩⟩
    exact ⟨k * l, by change 2 * k * (2 * l) = 4 * (k * l); ring⟩

/-- Existence of a commutative non-unital Krasner hyperring `R` with faithful nonzero
multiplication and a maximal right hyperideal `m` of `R` whose quotient
`R ⧸ rightHyperidealToSubhypermodule m` is nontrivial yet not a simple right `R`-hypermodule. -/
theorem exists_maximal_rightHyperideal_not_isSimple_quotient :
    ∃ (R : Type) (_ : NonUnitalKrasnerHyperring R) (m : RightHyperideal R),
      (∀ x y : R, x * y = y * x) ∧ IsFaithful R R ∧
      ((⊤ : Hyperideal R) * (⊤ : Hyperideal R)) ≠ ⊥ ∧ m.IsMaximal ∧
      Nontrivial (R ⧸ rightHyperidealToSubhypermodule m) ∧
      ¬ KrasnerHypermodule.IsSimple R (R ⧸ rightHyperidealToSubhypermodule m) := by
  refine ⟨DiscreteHyper evenIntSubring, inferInstance, multFourRightHyperideal,
    fun x y ↦ DiscreteHyper.ext (mul_comm x.val y.val), ?_, ?_,
    not_isSimple_quotient_maximal_evenInt⟩
  · rw [isFaithful_iff_forall]; intro r hr
    have hmul : (2 : ℤ) * (r.val : ℤ) = 0 :=
      congrArg Subtype.val (congrArg DiscreteHyper.val (hr ⟨⟨2, dvd_refl 2⟩⟩))
    have hr0 : (r.val : ℤ) = 0 := by omega
    exact DiscreteHyper.ext (Subtype.ext hr0)
  · intro hbot
    let two : DiscreteHyper evenIntSubring := ⟨⟨2, dvd_refl 2⟩⟩
    have hmem : two * two ∈ (⊤ : Hyperideal (DiscreteHyper evenIntSubring)) * ⊤ :=
      Hyperideal.mul_mem_mul (Hyperideal.mem_top two) (Hyperideal.mem_top two)
    rw [hbot, Hyperideal.mem_bot] at hmem
    have h4 : (4 : ℤ) = 0 := congrArg Subtype.val (congrArg DiscreteHyper.val hmem); omega

end NonUnitalCounterexample

/-! ### Section 2: Primitive Hyperideals, Primitive Hyperrings, and `PrimSpectrum` API -/

section PrimitiveBasic
variable {R : Type u} [NonUnitalKrasnerHyperring R]

/-- Every primitive hyperideal is proper (`P ≠ ⊤`). -/
theorem isPrimitive_ne_top {P : Hyperideal R} (hP : IsPrimitive P) : P ≠ ⊤ := by
  rcases isPrimitive_iff.mp hP with ⟨M, _, _, hM, rfl⟩
  exact isSimple_annihilator_ne_top (h := hM)

/-- The improper hyperideal `⊤` is never primitive. -/
@[simp] theorem not_isPrimitive_top : ¬ IsPrimitive (⊤ : Hyperideal R) :=
  fun h ↦ isPrimitive_ne_top h rfl

/-- A Krasner hyperring `R` is primitive iff it admits a faithful simple right `R`-hypermodule. -/
theorem isPrimitiveHyperring_iff_exists_isSimple_isFaithful :
    IsPrimitiveHyperring R ↔
      ∃ (M : Type u) (_ : AddCanonicalHypergroup M) (_ : KrasnerHypermodule R M),
        KrasnerHypermodule.IsSimple R M ∧ IsFaithful R M := by
  rw [isPrimitiveHyperring_iff, isPrimitive_iff]; simp only [isFaithful_iff]

/-- Every primitive Krasner hyperring has a nontrivial underlying carrier (`∃ x y : R, x ≠ y`). -/
theorem isPrimitiveHyperring_nontrivial (hR : IsPrimitiveHyperring R) : Nontrivial R := by
  rcases isPrimitive_iff.mp (isPrimitiveHyperring_iff.mp hR) with ⟨M, _, _, hM, _⟩
  have hne := hM.topRsmul_ne_bot
  rw [ne_eq, Subhypermodule.topRsmul_eq_bot_iff] at hne; push Not at hne
  rcases hne with ⟨m, r, hmr⟩
  exact ⟨⟨r, 0, fun hr0 ↦ hmr (by rw [hr0, KrasnerHypermodule.rsmul_zero])⟩⟩

/-- Every primitive two-sided hyperideal of a non-unital Krasner hyperring is prime. -/
theorem isPrime_of_isPrimitive {P : Hyperideal R} (hP : IsPrimitive P) : P.IsPrime := by
  rw [Hyperideal.isPrime_iff]; refine ⟨isPrimitive_ne_top hP, fun I J hIJ ↦ ?_⟩
  rcases isPrimitive_iff.mp hP with ⟨M, _, _, hM, rfl⟩
  classical
  rw [or_iff_not_imp_left]; intro hI
  rw [le_annihilator_iff] at hI hIJ ⊢
  exact mulHyperideal_eq_bot_of_mul_eq_bot hIJ
    ((hM.eq_bot_or_eq_top (mulHyperideal M I)).resolve_left hI)

end PrimitiveBasic

/-- Universe-polymorphic introduction rule: the annihilator `Ann_R(M)` of any simple right Krasner
`R`-hypermodule `M` (in any universe `Type v`) is a primitive hyperideal of `R`. -/
theorem isPrimitive_annihilator {R : Type u} (M : Type v) [NonUnitalKrasnerHyperring R]
    [AddCanonicalHypergroup M] [KrasnerHypermodule R M] [hM : KrasnerHypermodule.IsSimple R M] :
    IsPrimitive (annihilator R M) := by
  rcases isSimple_iff_exists_isMaximal_quotient_nonUnital.mp hM with ⟨m, hm, hR2, ⟨e⟩⟩
  exact isPrimitive_iff.mpr ⟨R ⧸ rightHyperidealToSubhypermodule m, inferInstance, inferInstance,
    isSimple_quotient_iff.mpr ⟨hm, hR2⟩, (hypermoduleEquiv_annihilator_eq e).symm⟩

namespace PrimSpectrum
variable {R : Type u} [NonUnitalKrasnerHyperring R]

/-- Every point of `PrimSpectrum R` is a proper hyperideal (`p.asHyperideal ≠ ⊤`). -/
theorem ne_top (p : PrimSpectrum R) : p.asHyperideal ≠ ⊤ := isPrimitive_ne_top p.isPrimitive

/-- Every point of `PrimSpectrum R` is a prime two-sided hyperideal of `R`. -/
theorem isPrime (p : PrimSpectrum R) : p.asHyperideal.IsPrime :=
  isPrime_of_isPrimitive p.isPrimitive

end PrimSpectrum

/-! ### Section 3: Colon Hyperideals and Maximal Right Hyperideal Characterizations -/

section ColonNonUnital
variable {R : Type u} [NonUnitalKrasnerHyperring R]

/-- Carrier of `rightHyperidealColon m` as `{r : R | ∀ x : R, x * r ∈ m}`. -/
theorem coe_rightHyperidealColon (m : RightHyperideal R) :
    (rightHyperidealColon m : Set R) = {r : R | ∀ x : R, x * r ∈ m} :=
  Set.ext fun _ ↦ mem_rightHyperidealColon_iff

/-- If `m` is a maximal right hyperideal with `R^2` (`⊤ * ⊤`) not contained in `m`, then
`rightHyperidealColon m = {r ∈ R | R r ⊆ m}` is primitive. -/
theorem isPrimitive_colon_of_isMaximal {m : RightHyperideal R} (hm : m.IsMaximal)
    (hR2 : ¬ ((⊤ : Hyperideal R) * (⊤ : Hyperideal R) : Set R) ⊆ m) :
    IsPrimitive (rightHyperidealColon m) :=
  isPrimitive_iff.mpr ⟨R ⧸ rightHyperidealToSubhypermodule m, inferInstance, inferInstance,
    isSimple_quotient_iff.mpr ⟨hm, hR2⟩, (rightHyperidealColon_def m).symm⟩

/-- Any two-sided hyperideal `I` contained in a right hyperideal `m` lies in
`rightHyperidealColon m`. -/
theorem le_rightHyperidealColon_of_toRightHyperideal_le {I : Hyperideal R}
    {m : RightHyperideal R} (h : I.toRightHyperideal ≤ m) : I ≤ rightHyperidealColon m :=
  fun _ hr ↦ mem_rightHyperidealColon_iff.mpr fun x ↦ h (I.mul_left_mem x hr)

/-- Every primitive hyperideal `P` equals `rightHyperidealColon m` for some maximal right
hyperideal `m` with `R^2` (`⊤ * ⊤`) not contained in `m`. -/
theorem exists_isMaximal_not_top_mul_top_eq_colon {P : Hyperideal R} (hP : IsPrimitive P) :
    ∃ m : RightHyperideal R, m.IsMaximal ∧
      ¬ ((⊤ : Hyperideal R) * (⊤ : Hyperideal R) : Set R) ⊆ m ∧
      P = rightHyperidealColon m := by
  rcases isPrimitive_iff.mp hP with ⟨M, _, _, hM, rfl⟩
  rcases isSimple_iff_exists_isMaximal_quotient_nonUnital.mp hM with ⟨m, hm, hR2, ⟨e⟩⟩
  exact ⟨m, hm, hR2, (hypermoduleEquiv_annihilator_eq e).trans (rightHyperidealColon_def m).symm⟩

/-- Every primitive hyperideal `P` equals `rightHyperidealColon m` for some maximal right
hyperideal `m`. -/
theorem exists_isMaximal_eq_colon {P : Hyperideal R} (hP : IsPrimitive P) :
    ∃ m : RightHyperideal R, m.IsMaximal ∧ P = rightHyperidealColon m :=
  let ⟨m, hm, _, hPm⟩ := exists_isMaximal_not_top_mul_top_eq_colon hP; ⟨m, hm, hPm⟩

/-- Set-level colon representation: every primitive hyperideal `P` has carrier
`{r : R | ∀ x : R, x * r ∈ m}` for some maximal right hyperideal `m`. -/
theorem exists_isMaximal_coe_eq_colon {P : Hyperideal R} (hP : IsPrimitive P) :
    ∃ m : RightHyperideal R, m.IsMaximal ∧ (P : Set R) = {r : R | ∀ x : R, x * r ∈ m} := by
  obtain ⟨m, hm, rfl⟩ := exists_isMaximal_eq_colon hP; exact ⟨m, hm, coe_rightHyperidealColon m⟩

/-- Complete colon characterization of primitive hyperideals over a non-unital hyperring `R`. -/
theorem isPrimitive_iff_exists_isMaximal_colon {P : Hyperideal R} :
    IsPrimitive P ↔ ∃ m : RightHyperideal R, m.IsMaximal ∧
      ¬ ((⊤ : Hyperideal R) * (⊤ : Hyperideal R) : Set R) ⊆ m ∧ P = rightHyperidealColon m :=
  ⟨exists_isMaximal_not_top_mul_top_eq_colon,
    fun ⟨_, hm, hR2, hP⟩ ↦ hP ▸ isPrimitive_colon_of_isMaximal hm hR2⟩

end ColonNonUnital

section ColonUnital
variable {R : Type u} [KrasnerHyperring R]

/-- Over a unital Krasner hyperring `R`, `rightHyperidealColon m` is contained in `m`. -/
theorem rightHyperidealColon_le {m : RightHyperideal R} : (rightHyperidealColon m : Set R) ⊆ m :=
  fun _ hr ↦ SetLike.mem_coe.mpr
    (by simpa only [one_mul] using mem_rightHyperidealColon_iff.mp hr 1)

/-- Over a unital hyperring `R`, `rightHyperidealColon m` of any maximal right hyperideal `m` is
primitive. -/
theorem isMaximal_isPrimitive_colon {m : RightHyperideal R} (hm : m.IsMaximal) :
    IsPrimitive (rightHyperidealColon m) :=
  isPrimitive_colon_of_isMaximal hm (isMaximal_not_coe_top_mul_top_subset hm)

/-- Every maximal right hyperideal `m` of a unital hyperring `R` contains a primitive hyperideal. -/
theorem exists_isPrimitive_le_of_isMaximal_rightHyperideal {m : RightHyperideal R}
    (hm : m.IsMaximal) : ∃ P : Hyperideal R, IsPrimitive P ∧ (P : Set R) ⊆ m :=
  ⟨rightHyperidealColon m, isMaximal_isPrimitive_colon hm, rightHyperidealColon_le⟩

/-- Over a unital hyperring `R`, `P` is primitive iff `P = rightHyperidealColon m` for some
maximal right hyperideal `m`. -/
theorem isPrimitive_iff_exists_isMaximal_eq_colon {P : Hyperideal R} :
    IsPrimitive P ↔ ∃ m : RightHyperideal R, m.IsMaximal ∧ P = rightHyperidealColon m :=
  ⟨exists_isMaximal_eq_colon, fun ⟨_, hm, hP⟩ ↦ hP ▸ isMaximal_isPrimitive_colon hm⟩

end ColonUnital

/-! ### Section 4: Maximal Hyperideals, Commutative Equivalence, and Discrete Ring Bridge -/

section UnitalMaximal
variable {R : Type u} [KrasnerHyperring R]

/-- Every maximal two-sided hyperideal of a unital Krasner hyperring is primitive. -/
theorem isPrimitive_of_isMaximal {M : Hyperideal R} (hM : M.IsMaximal) : IsPrimitive M := by
  have hM_ne : M.toRightHyperideal ≠ ⊤ := fun htop ↦
    (Hyperideal.isMaximal_iff.mp hM).1
      (Hyperideal.eq_top_iff_one_mem.mpr (RightHyperideal.eq_top_iff_one_mem.mp htop))
  obtain ⟨b, hb, hMb⟩ := exists_le_isMaximal_rightHyperideal hM_ne
  rcases eq_or_lt_of_le (le_rightHyperidealColon_of_toRightHyperideal_le hMb) with rfl | hlt
  · exact isMaximal_isPrimitive_colon hb
  · exact absurd ((Hyperideal.isMaximal_iff.mp hM).2 (rightHyperidealColon b) hlt)
      (isPrimitive_ne_top (isMaximal_isPrimitive_colon hb))

/-- Every maximal two-sided hyperideal of a unital Krasner hyperring is prime. -/
theorem isPrime_of_isMaximal {M : Hyperideal R} (hM : M.IsMaximal) : M.IsPrime :=
  isPrime_of_isPrimitive (isPrimitive_of_isMaximal hM)

end UnitalMaximal

section CommKrasner
variable {R : Type u} [CommKrasnerHyperring R]

/-- Over a commutative Krasner hyperring `R`, `Hyperideal.toRightHyperideal` is an order
isomorphism `Hyperideal R ≃o RightHyperideal R`. -/
def rightHyperidealOrderIso : Hyperideal R ≃o RightHyperideal R where
  toFun := Hyperideal.toRightHyperideal
  invFun m := ⟨m.toAddSubhypergroup,
    fun r {a} ha ↦ mul_comm r a ▸ m.mul_right_mem r ha, m.mul_right_mem'⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Evaluation of `rightHyperidealOrderIso` on a two-sided hyperideal `I`. -/
@[simp, grind =] theorem rightHyperidealOrderIso_apply (I : Hyperideal R) :
    rightHyperidealOrderIso I = I.toRightHyperideal := by
  rfl

/-- Over a commutative unital Krasner hyperring `R`, the colon hyperideal of any right hyperideal
`m` coincides with `m` as a right hyperideal. -/
theorem toRightHyperideal_colon (m : RightHyperideal R) :
    (rightHyperidealColon m).toRightHyperideal = m :=
  SetLike.ext fun r ↦ by
    change r ∈ rightHyperidealColon m ↔ r ∈ m
    rw [mem_rightHyperidealColon_iff]
    exact ⟨fun h ↦ by simpa only [one_mul] using h 1,
      fun hr x ↦ mul_comm x r ▸ m.mul_right_mem x hr⟩

/-- Over a commutative unital Krasner hyperring `R`, a two-sided hyperideal is primitive if and
only if it is maximal. -/
theorem isPrimitive_iff_isMaximal {P : Hyperideal R} : IsPrimitive P ↔ P.IsMaximal := by
  refine ⟨fun hP ↦ ?_, isPrimitive_of_isMaximal⟩
  obtain ⟨m, hm, rfl⟩ := exists_isMaximal_eq_colon hP
  rwa [Hyperideal.isMaximal_def, ← (rightHyperidealOrderIso (R := R)).isCoatom_iff,
    rightHyperidealOrderIso_apply, toRightHyperideal_colon]

end CommKrasner

section CommRingBridge
variable {A : Type u} [CommRing A]

/-- `DiscreteHyper.hyperidealOrderIso` preserves ideal multiplication over any commutative ring
`A`. -/
theorem discreteHyper_hyperidealOrderIso_mul (I J : Ideal A) :
    DiscreteHyper.hyperidealOrderIso (I * J) =
      DiscreteHyper.hyperidealOrderIso I * DiscreteHyper.hyperidealOrderIso J := by
  refine le_antisymm ?_ (Hyperideal.mul_le.mpr fun _ hx _ hy ↦ Ideal.mul_mem_mul hx hy)
  rw [← DiscreteHyper.hyperidealOrderIso.le_symm_apply, Ideal.mul_le]
  intro r hr s hs
  change (⟨r * s⟩ : DiscreteHyper A) ∈
    DiscreteHyper.hyperidealOrderIso I * DiscreteHyper.hyperidealOrderIso J
  rw [DiscreteHyper.mk_mul]; exact Hyperideal.mul_mem_mul hr hs

/-- `DiscreteHyper.hyperidealOrderIso` preserves and reflects maximal ideals. -/
theorem discreteHyper_isMaximal_hyperidealOrderIso_iff {I : Ideal A} :
    (DiscreteHyper.hyperidealOrderIso I).IsMaximal ↔ I.IsMaximal := by
  rw [Hyperideal.isMaximal_def, Ideal.isMaximal_def]
  exact (DiscreteHyper.hyperidealOrderIso (R := A)).isCoatom_iff (a := I)

/-- Over a commutative ring `A`, `DiscreteHyper.hyperidealOrderIso I` is a primitive hyperideal of
`DiscreteHyper A` if and only if `I` is a maximal ideal of `A`. -/
@[simp] theorem discreteHyper_isPrimitive_hyperidealOrderIso_iff {I : Ideal A} :
    IsPrimitive (DiscreteHyper.hyperidealOrderIso I) ↔ I.IsMaximal := by
  rw [isPrimitive_iff_isMaximal, discreteHyper_isMaximal_hyperidealOrderIso_iff]

/-- Over a commutative ring `A`, `DiscreteHyper.hyperidealOrderIso I` is a prime hyperideal of
`DiscreteHyper A` if and only if `I` is a prime ideal of `A`. -/
theorem discreteHyper_isPrime_hyperidealOrderIso_iff {I : Ideal A} :
    (DiscreteHyper.hyperidealOrderIso I).IsPrime ↔ I.IsPrime := by
  constructor
  · intro hP; rw [Ideal.isPrime_iff]
    refine ⟨fun htop ↦ hP.ne_top (htop ▸ DiscreteHyper.hyperidealOrderIso.map_top),
      fun {x y} hxy ↦ ?_⟩
    have hmul : DiscreteHyper.hyperidealOrderIso (Ideal.span {x}) *
        DiscreteHyper.hyperidealOrderIso (Ideal.span {y}) ≤
        DiscreteHyper.hyperidealOrderIso I := by
      rw [← discreteHyper_hyperidealOrderIso_mul, Ideal.span_singleton_mul_span_singleton,
        DiscreteHyper.hyperidealOrderIso.map_rel_iff, Ideal.span_singleton_le_iff_mem]
      exact hxy
    exact (hP.or_of_mul_le hmul).imp
      (fun hx ↦ by
        rwa [DiscreteHyper.hyperidealOrderIso.map_rel_iff, Ideal.span_singleton_le_iff_mem] at hx)
      (fun hy ↦ by
        rwa [DiscreteHyper.hyperidealOrderIso.map_rel_iff, Ideal.span_singleton_le_iff_mem] at hy)
  · intro hI; rw [Hyperideal.isPrime_iff]
    refine ⟨fun htop ↦ hI.ne_top (DiscreteHyper.hyperidealOrderIso.injective
      (htop.trans DiscreteHyper.hyperidealOrderIso.map_top.symm)), fun J K hJK ↦ ?_⟩
    have hmul : DiscreteHyper.hyperidealOrderIso.symm J *
        DiscreteHyper.hyperidealOrderIso.symm K ≤ I := by
      rw [← DiscreteHyper.hyperidealOrderIso.map_rel_iff, discreteHyper_hyperidealOrderIso_mul,
        DiscreteHyper.hyperidealOrderIso.apply_symm_apply,
        DiscreteHyper.hyperidealOrderIso.apply_symm_apply]
      exact hJK
    exact (hI.mul_le.mp hmul).imp
      (fun h ↦ DiscreteHyper.hyperidealOrderIso.symm_apply_le.mp h)
      (fun h ↦ DiscreteHyper.hyperidealOrderIso.symm_apply_le.mp h)

end CommRingBridge

/-! ### Section 5: Surjective Functoriality and Quotient Characterization of Primitivity -/

section SurjectiveTransfer
variable {R : Type u} {S : Type v} {M : Type w} [NonUnitalKrasnerHyperring R]
  [NonUnitalKrasnerHyperring S] [AddCanonicalHypergroup M]

/-- Annihilator of `M` under restriction of scalars along `φ : KrasnerHom R S` equals
`Hyperideal.comap φ (annihilator S M)`. -/
theorem annihilator_compHom [KrasnerHypermodule S M] (φ : KrasnerHom R S) :
    @annihilator R M _ _ (KrasnerHypermodule.compHom M φ) =
      Hyperideal.comap φ (annihilator S M) :=
  SetLike.ext fun _ ↦ by
    simp only [mem_annihilator, Hyperideal.mem_comap]
    rfl

private lemma isSimple_compHom_of_surjective [KrasnerHypermodule S M]
    [hM : KrasnerHypermodule.IsSimple S M] {φ : KrasnerHom R S} (hφ : Function.Surjective φ) :
    @KrasnerHypermodule.IsSimple R M _ _ (KrasnerHypermodule.compHom M φ) := by
  let instRM : KrasnerHypermodule R M := KrasnerHypermodule.compHom M φ
  refine @KrasnerHypermodule.IsSimple.mk R M _ _ instRM
    (fun hbot ↦ hM.topRsmul_ne_bot ?_) fun N ↦ ?_
  · rw [Subhypermodule.topRsmul_eq_bot_iff]; intro m s; obtain ⟨r, rfl⟩ := hφ s
    exact (@Subhypermodule.topRsmul_eq_bot_iff R M _ _ instRM).mp hbot m r
  · let NS : Subhypermodule S M := ⟨N.carrier, N.zero_mem, N.hadd_subset, N.neg_mem,
      fun s hm ↦ let ⟨r, hr⟩ := hφ s; hr ▸ N.rsmul_mem r hm⟩
    exact (hM.eq_bot_or_eq_top NS).imp
      (fun h0 ↦ @Subhypermodule.ext R M _ _ instRM N _ fun x ↦
        (@Subhypermodule.ext_iff S M _ _ _ NS ⊥).mp h0 x)
      (fun htop ↦ @Subhypermodule.ext R M _ _ instRM N _ fun x ↦
        (@Subhypermodule.ext_iff S M _ _ _ NS ⊤).mp htop x)

/-- When `Hyperideal.ker φ` annihilates `M`, elements of `R` with equal image under `φ` act
identically on `M`. -/
theorem rsmul_eq_of_map_eq [KrasnerHypermodule R M] {φ : KrasnerHom R S}
    (hker : Hyperideal.ker φ ≤ annihilator R M) {r₁ r₂ : R} (h : φ r₁ = φ r₂) (m : M) :
    KrasnerHypermodule.rsmul m r₁ = KrasnerHypermodule.rsmul m r₂ := by
  have h0 : (0 : S) ∈ φ '' HyperAdd.hadd r₁ (-r₂) := by
    rw [φ.image_hadd, φ.map_neg, h]; exact Polygroup.zero_mem_hadd_neg (φ r₂)
  rcases h0 with ⟨k, hk, hφk⟩
  have hk0 : KrasnerHypermodule.rsmul m k = 0 :=
    mem_annihilator.mp (hker (Hyperideal.mem_ker.mpr hφk)) m
  have hr₁ : r₁ ∈ HyperAdd.hadd k r₂ := by
    simpa only [neg_neg] using (Polygroup.mem_hadd_rev hk).1
  have hmem : KrasnerHypermodule.rsmul m r₁ ∈
      KrasnerHypermodule.rsmul m '' HyperAdd.hadd k r₂ := ⟨r₁, hr₁, rfl⟩
  rwa [KrasnerHypermodule.rsmul_hadd, hk0, Polygroup.zero_hadd, Set.mem_singleton_iff] at hmem

/-- Descent of a right `R`-hypermodule structure on `M` along a surjective strong homomorphism
`φ : KrasnerHom R S` whose kernel annihilates `M` (`Hyperideal.ker φ ≤ annihilator R M`). -/
@[instance_reducible] noncomputable def descendOfSurjective [KrasnerHypermodule R M]
    {φ : KrasnerHom R S} (hφ : Function.Surjective φ)
    (hker : Hyperideal.ker φ ≤ annihilator R M) : KrasnerHypermodule S M :=
  let act (m : M) (s : S) : M := KrasnerHypermodule.rsmul m (Function.surjInv hφ s)
  have hact (m : M) (r : R) : act m (φ r) = KrasnerHypermodule.rsmul m r :=
    rsmul_eq_of_map_eq hker (Function.surjInv_eq hφ (φ r)) m
  { rsmul := act
    hadd_rsmul := fun m₁ m₂ s ↦ by
      obtain ⟨r, rfl⟩ := hφ s; simp only [hact]; exact KrasnerHypermodule.hadd_rsmul m₁ m₂ r
    rsmul_hadd := fun m s₁ s₂ ↦ by
      obtain ⟨r₁, rfl⟩ := hφ s₁; obtain ⟨r₂, rfl⟩ := hφ s₂
      rw [← φ.image_hadd, ← Set.image_comp,
        show act m ∘ φ = KrasnerHypermodule.rsmul m from funext (hact m),
        hact, hact, KrasnerHypermodule.rsmul_hadd]
    rsmul_mul := fun m s₁ s₂ ↦ by
      obtain ⟨r₁, rfl⟩ := hφ s₁; obtain ⟨r₂, rfl⟩ := hφ s₂
      rw [← φ.map_mul, hact, hact, hact, KrasnerHypermodule.rsmul_mul]
    rsmul_zero := fun m ↦ by rw [← φ.map_zero, hact, KrasnerHypermodule.rsmul_zero] }

/-- Evaluation of the descended scalar action along `φ : KrasnerHom R S` on `φ r`. -/
@[simp, grind =] theorem descendOfSurjective_rsmul_apply [KrasnerHypermodule R M]
    {φ : KrasnerHom R S} (hφ : Function.Surjective φ)
    (hker : Hyperideal.ker φ ≤ annihilator R M) (m : M) (r : R) :
    @KrasnerHypermodule.rsmul S M _ _ (descendOfSurjective hφ hker) m (φ r) =
      KrasnerHypermodule.rsmul m r := by
  exact rsmul_eq_of_map_eq hker (Function.surjInv_eq hφ (φ r)) m

private lemma isSimple_descendOfSurjective [KrasnerHypermodule R M]
    [hM : KrasnerHypermodule.IsSimple R M] {φ : KrasnerHom R S} (hφ : Function.Surjective φ)
    (hker : Hyperideal.ker φ ≤ annihilator R M) :
    @KrasnerHypermodule.IsSimple S M _ _ (descendOfSurjective hφ hker) := by
  let instSM : KrasnerHypermodule S M := descendOfSurjective hφ hker
  refine @KrasnerHypermodule.IsSimple.mk S M _ _ instSM
    (fun hbot ↦ hM.topRsmul_ne_bot ?_) fun N ↦ ?_
  · rw [Subhypermodule.topRsmul_eq_bot_iff]; intro m r
    rw [← descendOfSurjective_rsmul_apply hφ hker m r]
    exact (@Subhypermodule.topRsmul_eq_bot_iff S M _ _ instSM).mp hbot m (φ r)
  · let NR : Subhypermodule R M := ⟨N.carrier, N.zero_mem, N.hadd_subset, N.neg_mem, fun r hm ↦ by
      rw [← descendOfSurjective_rsmul_apply hφ hker _ r]
      exact @Subhypermodule.rsmul_mem S M _ _ instSM N _ (φ r) hm⟩
    rcases hM.eq_bot_or_eq_top NR with h0 | htop
    · left; exact @Subhypermodule.ext S M _ _ instSM N _ fun x ↦ Subhypermodule.ext_iff.mp h0 x
    · right; exact @Subhypermodule.ext S M _ _ instSM N _ fun x ↦ Subhypermodule.ext_iff.mp htop x

private lemma annihilator_descendOfSurjective [KrasnerHypermodule R M]
    {φ : KrasnerHom R S} (hφ : Function.Surjective φ)
    (hker : Hyperideal.ker φ ≤ annihilator R M) :
    @annihilator S M _ _ (descendOfSurjective hφ hker) = Hyperideal.map φ (annihilator R M) := by
  let instSM : KrasnerHypermodule S M := descendOfSurjective hφ hker
  refine SetLike.ext fun s ↦ ?_
  obtain ⟨r, rfl⟩ := hφ s
  have hmem_ann : φ r ∈ @annihilator S M _ _ instSM ↔ r ∈ annihilator R M := by
    rw [mem_annihilator, mem_annihilator]
    simp only [descendOfSurjective_rsmul_apply]
  rw [hmem_ann]
  have hcm := Hyperideal.comap_map_of_ker_le hφ hker
  exact ⟨fun hr ↦ (Hyperideal.mem_map_of_surjective hφ).mpr ⟨r, hr, rfl⟩, fun hmap ↦ hcm ▸ hmap⟩

end SurjectiveTransfer

section SurjectiveFunctoriality
variable {R : Type u} {S : Type v} [NonUnitalKrasnerHyperring R] [NonUnitalKrasnerHyperring S]

/-- Pushing forward the preimage of a two-sided hyperideal along a surjective strong homomorphism
`φ : KrasnerHom R S` recovers the hyperideal. -/
theorem hyperideal_map_comap_of_surjective {φ : KrasnerHom R S} (hφ : Function.Surjective φ)
    (Q : Hyperideal S) : Hyperideal.map φ (Hyperideal.comap φ Q) = Q := by
  apply SetLike.coe_injective
  rw [Hyperideal.coe_map_of_surjective hφ, Hyperideal.coe_comap, hφ.image_preimage]

/-- Pulling back a primitive hyperideal along a surjective strong homomorphism preserves
primitivity. -/
theorem isPrimitive_comap_of_surjective {φ : KrasnerHom R S} (hφ : Function.Surjective φ)
    {Q : Hyperideal S} (hQ : IsPrimitive Q) : IsPrimitive (Hyperideal.comap φ Q) := by
  rcases isPrimitive_iff.mp hQ with ⟨M, _, _, hM, rfl⟩
  let instRM : KrasnerHypermodule R M := KrasnerHypermodule.compHom M φ
  have hSimp : @KrasnerHypermodule.IsSimple R M _ _ instRM := isSimple_compHom_of_surjective hφ
  have hPrim := @isPrimitive_annihilator R M _ _ instRM hSimp
  rwa [annihilator_compHom] at hPrim

/-- Pushing forward a primitive hyperideal containing `Hyperideal.ker φ` along a surjective strong
homomorphism preserves primitivity. -/
theorem isPrimitive_map_of_surjective {φ : KrasnerHom R S} (hφ : Function.Surjective φ)
    {P : Hyperideal R} (hP : IsPrimitive P) (hker : Hyperideal.ker φ ≤ P) :
    IsPrimitive (Hyperideal.map φ P) := by
  rcases isPrimitive_iff.mp hP with ⟨M, _, _, hM, rfl⟩
  let instSM : KrasnerHypermodule S M := descendOfSurjective hφ hker
  have hSimp : @KrasnerHypermodule.IsSimple S M _ _ instSM := isSimple_descendOfSurjective hφ hker
  have hPrim := @isPrimitive_annihilator S M _ _ instSM hSimp
  rwa [annihilator_descendOfSurjective hφ hker] at hPrim

/-- Along a surjective strong homomorphism `φ`, `Hyperideal.comap φ Q` is primitive iff `Q` is. -/
theorem isPrimitive_comap_iff_of_surjective {φ : KrasnerHom R S} (hφ : Function.Surjective φ)
    {Q : Hyperideal S} : IsPrimitive (Hyperideal.comap φ Q) ↔ IsPrimitive Q := by
  refine ⟨fun h ↦ ?_, isPrimitive_comap_of_surjective hφ⟩
  have hker : Hyperideal.ker φ ≤ Hyperideal.comap φ Q := fun x hx ↦ by
    change φ x ∈ Q; rw [Hyperideal.mem_ker.mp hx]; exact Q.zero_mem
  simpa only [hyperideal_map_comap_of_surjective hφ Q] using isPrimitive_map_of_surjective hφ h hker

/-- Along a surjective strong homomorphism `φ`, a hyperideal `P ≥ Hyperideal.ker φ` has primitive
image `Hyperideal.map φ P` iff `P` is primitive. -/
theorem isPrimitive_map_iff_of_surjective {φ : KrasnerHom R S} (hφ : Function.Surjective φ)
    {P : Hyperideal R} (hker : Hyperideal.ker φ ≤ P) :
    IsPrimitive (Hyperideal.map φ P) ↔ IsPrimitive P := by
  rw [← isPrimitive_comap_iff_of_surjective hφ, Hyperideal.comap_map_of_ker_le hφ hker]

end SurjectiveFunctoriality

/-- A two-sided hyperideal `P` of a Krasner hyperring `R` is primitive if and only if the quotient
Krasner hyperring `R ⧸ P` is a primitive hyperring. -/
theorem isPrimitive_iff_isPrimitiveHyperring_quotient {R : Type u}
    [NonUnitalKrasnerHyperring R] {P : Hyperideal R} :
    IsPrimitive P ↔ IsPrimitiveHyperring (R ⧸ P) := by
  rw [isPrimitiveHyperring_iff, ← isPrimitive_comap_iff_of_surjective (Hyperideal.mkQ_surjective P)]
  change IsPrimitive P ↔ IsPrimitive (Hyperideal.ker (Hyperideal.mkQ P))
  rw [Hyperideal.ker_mkQ]

/-! ### Section 6: Genuinely Multivalued Hyperfield and Sign-Hyperring Realizations -/

/-- Every Krasner hyperfield `K` is a primitive hyperring. -/
theorem isPrimitiveHyperring_of_krasnerHyperfield {K : Type u} [KrasnerHyperfield K] :
    IsPrimitiveHyperring K :=
  isPrimitiveHyperring_iff.mpr
    (isPrimitive_iff.mpr ⟨K, inferInstance, inferInstance, inferInstance, annihilator_self K⟩)

/-- Krasner's genuinely multivalued rational quotient hyperfield `KrasnerQuotient (⊤ : Subgroup ℚˣ)`
is a primitive hyperring. -/
theorem isPrimitiveHyperring_krasnerQuotientRatTop :
    IsPrimitiveHyperring (KrasnerQuotient (⊤ : Subgroup ℚˣ)) :=
  isPrimitiveHyperring_of_krasnerHyperfield

/-- Intended-domain multivalued witness: there exists a genuinely multivalued commutative Krasner
hyperring (`KrasnerQuotient (⊤ : Subgroup ℚˣ)`) that is a primitive hyperring. -/
theorem exists_multivalued_primitiveHyperring :
    ∃ (R : Type) (hR : CommKrasnerHyperring R),
      @IsPrimitiveHyperring R hR.toNonUnitalKrasnerHyperring ∧
        ∃ x y : R, (@HyperAdd.hadd R hR.toHyperAdd x y).Nontrivial :=
  ⟨KrasnerQuotient (⊤ : Subgroup ℚˣ), inferInstance, isPrimitiveHyperring_krasnerQuotientRatTop,
    1, 1, nontrivial_krasnerQuotientRatTop_hadd_one_one⟩

namespace PrimSpectrum

/-- Every nontrivial unital Krasner hyperring has a nonempty primitive spectrum `Prim(R)`. -/
instance instNonemptyOfNontrivial {R : Type u} [KrasnerHyperring R] [Nontrivial R] :
    Nonempty (PrimSpectrum R) :=
  let ⟨M, hM⟩ := exists_isMaximal_hyperideal (R := R); ⟨⟨M, isPrimitive_of_isMaximal hM⟩⟩

end PrimSpectrum

/-- On the genuinely multivalued sign-quotient Krasner hyperring `NatSignHyper` (`ℤ / ℤˣ`, where
`1 + 1 = {⟨2⟩, 0}`), there exists a nonzero maximal, primitive, and prime two-sided hyperideal. -/
theorem exists_nontrivial_primitive_hyperideal_natSignHyper :
    ∃ P : Hyperideal NatSignHyper, P.IsMaximal ∧ IsPrimitive P ∧ P.IsPrime ∧ P ≠ ⊥ := by
  let evenIdeal : Hyperideal NatSignHyper := ⟨⟨{x : NatSignHyper | 2 ∣ x.val}, dvd_zero 2, by
      rintro ⟨a⟩ ⟨b⟩ (ha : 2 ∣ a) (hb : 2 ∣ b) ⟨z⟩ hz
      rw [NatSignHyper.hadd_mk, Set.mem_insert_iff, Set.mem_singleton_iff,
        NatSignHyper.mk.injEq, NatSignHyper.mk.injEq] at hz
      rcases hz with rfl | rfl
      · exact Nat.dvd_add ha hb
      · change 2 ∣ Nat.dist a b; rw [Nat.dist]; omega,
    fun ha ↦ ha⟩, fun r _ ha ↦ dvd_mul_of_dvd_right ha r.val,
    fun r ha ↦ dvd_mul_of_dvd_left ha r.val⟩
  have heven_ne_top : evenIdeal ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : NatSignHyper) ∈ evenIdeal := htop ▸ trivial; change 2 ∣ 1 at h1; omega
  obtain ⟨P, hPmax, hevenP⟩ := exists_le_isMaximal_hyperideal heven_ne_top
  refine ⟨P, hPmax, isPrimitive_of_isMaximal hPmax, isPrime_of_isMaximal hPmax, fun hbot ↦ ?_⟩
  have h2 : (⟨2⟩ : NatSignHyper) ∈ P := hevenP (dvd_refl 2)
  rw [hbot, Hyperideal.mem_bot] at h2
  exact absurd (congrArg NatSignHyper.val h2) (by decide)

end Papers.arxiv_2212_14770
