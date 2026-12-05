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

public import Papers.arxiv_2212_14770.Defs

/-!
# Preliminaries on Hyperideals, Simple Hypermodules, Product Subhypermodules, and Annihilators

This module formalizes Section 2 (*Preliminaries*) and Section 3.1 (*Simple hypermodules*) of
Bijan Davvaz, Amartya Goswami, and Karin-Therese Howell, *Primitive Hyperideals and
Hyperstructure spaces of hyperrings* (`arXiv:2212.14770v1`), strictly inside
`namespace Papers.arxiv_2212_14770`, on top of the paper-specific definitions in
`Papers.arxiv_2212_14770.Defs` and the canonical Krasner hyperring, hyperideal, and right
Krasner hypermodule carriers of `PaperLib.Algebra.Hyperstructure`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations
- `hyperideal_coe_biInf`, `hyperideal_mem_biInf`, `hyperideal_coe_iInf`,
  `hyperideal_coe_iSup`, `hyperideal_mem_iSup_iff_nonempty`, `hyperideal_coe_iSup_nonempty`:
  indexed intersection and algebraic-sum carrier descriptions for families of two-sided
  hyperideals.
- `hyperideal_mul_assoc`, `hyperideal_mul_sup`, `hyperideal_sup_mul`, `hyperideal_mul_bot`,
  `hyperideal_bot_mul`, `hyperideal_span_empty`, `hyperideal_span_univ`, `hyperideal_span_coe`,
  `hyperideal_span_mono`, `hyperideal_mem_span_singleton_self`,
  `hyperideal_span_singleton_le_iff`, `hyperideal_span_union`, `hyperideal_span_iUnion`:
  hyperideal product and span calculus.
- `exists_le_isMaximal_rightHyperideal`, `exists_le_isMaximal_hyperideal`,
  `rightHyperideal_bot_ne_top`, `exists_isMaximal_rightHyperideal`, `hyperideal_bot_ne_top`,
  `exists_isMaximal_hyperideal`, `isCoatom_rightHyperidealToSubhypermodule_iff`: maximal
  right and two-sided hyperideal existence and coatom correspondence.
- `neg_rsmul_and_rsmul_neg`, `neg_rsmul_neg`, `subhypermodule_map_comap_of_surjective`,
  `subhypermodule_comap_map_of_ker_le`, `quotientKerEquivRange`,
  `nonempty_quotientKerEquiv_range`, `isSimple_iff_cyclic_eq_top`, `isSimple_unital`,
  `isSimple_toUnitalKrasnerHypermodule`: sign laws, quotient-subhypermodule correspondence,
  First Isomorphism Theorem, and unitality of simple hypermodules.
- `mem_mulHyperideal_iff_exists_list`, `rsmul_mem_mulHyperideal`, `mulHyperideal_le_iff`,
  `mulHyperideal_mono`, `mulHyperideal_bot`, `mulHyperideal_top_eq_topRsmul`,
  `mulHyperideal_eq_bot_iff`, `mulHyperideal_mul_le_right`, `mulHyperideal_mul_le_left`,
  `rsmul_mem_mulHyperideal_mul`, `map_subtype_mulHyperideal`,
  `mulHyperideal_eq_bot_of_mul_eq_bot`: product subhypermodule $M\mathfrak{a}$ and
  hyperideal-product annihilation calculus.
- `le_annihilator_iff`, `annihilator_eq_top_iff`, `isSimple_annihilator_ne_top`,
  `annihilator_le_elemAnnihilator`, `quotientElemAnnihilatorEquivCyclic`,
  `coe_quotientElemAnnihilatorEquivCyclic_apply_mkQ`, `quotientElemAnnihilatorEquivOfCyclicEqTop`,
  `quotientElemAnnihilatorEquivOfCyclicEqTop_apply_mkQ`, `isFaithful_iff_forall`,
  `toRightHyperideal_annihilator`, `elemAnnihilator_ne_top`, `annihilator_self`,
  `isFaithful_self`, `hypermoduleEquiv_annihilator_eq`, `hypermoduleEquiv_isFaithful_iff`,
  `hypermoduleEquiv_elemAnnihilator_eq`: hypermodule annihilator, element annihilator,
  faithfulness, and isomorphism-invariance API.

## Source correspondence
Coverage of Section 2 (`lines 72–141`) and Section 3.1 (`lines 146–233`) of
`main.tex` (`arXiv:2212.14770v1`):
- **Section 2 — Preliminaries** (`lines 72–141`):
  - Proposition 2.1(i) (`lines 111–115, 120–122`, intersection $\bigcap_{\lambda \in \Lambda}
    \mathfrak{a}_\lambda$): `hyperideal_mem_sInf`, `hyperideal_coe_biInf`, `hyperideal_mem_biInf`,
    `hyperideal_coe_iInf`, `hyperideal_mem_iInf`.
  - Proposition 2.1(ii) (`lines 116–118, 124–125`, algebraic sum $\sum_{\lambda \in \Lambda}
    \mathfrak{a}_\lambda$): `hyperideal_coe_iSup`, `hyperideal_mem_iSup_iff_nonempty`,
    `hyperideal_coe_iSup_nonempty`.
  - Hyperideal product $\mathfrak{a}\mathfrak{b}$ (`line 128`) and generated hyperideal
    $\langle X \rangle$ (`line 129`): `hyperideal_mul_mem_mul`, `hyperideal_mul_le`,
    `hyperideal_mul_assoc`, `hyperideal_mul_sup`, `hyperideal_sup_mul`, `hyperideal_mul_bot`,
    `hyperideal_bot_mul`, `hyperideal_span_empty`, `hyperideal_span_univ`, `hyperideal_span_coe`,
    `hyperideal_span_mono`, `hyperideal_mem_span_singleton_self`,
    `hyperideal_span_singleton_le_iff`, `hyperideal_span_union`, `hyperideal_span_iUnion`.
  - Lemma 2.2 (, `lines 134–140`, maximal right hyperideal containing a proper right
    hyperideal): `exists_le_isMaximal_rightHyperideal`, `exists_le_isMaximal_hyperideal`,
    `rightHyperideal_bot_ne_top`, `exists_isMaximal_rightHyperideal`, `hyperideal_bot_ne_top`,
    `exists_isMaximal_hyperideal`, `isCoatom_rightHyperidealToSubhypermodule_iff`.
- **Section 3.1 — Simple hypermodules** (`lines 146–233`):
  - Lemma 3.1 (, `lines 164–167`, $(-m)r = -(mr) = m(-r)$):
    `neg_rsmul_and_rsmul_neg`, `neg_rsmul_neg`.
  - Subhypermodule correspondence (`lines 169–178`): `subhypermodule_map_comap_of_surjective`,
    `subhypermodule_comap_map_of_ker_le`.
  - Proposition 3.2 (, `line 180`, $M/\mathrm{ker}(\mu) \cong \mathrm{im}(\mu)$):
    `quotientKerEquivRange`, `nonempty_quotientKerEquiv_range`.
  - Proposition 3.3 (`lines 182–192`, $M$ simple iff $M = mR$ for every $m \neq 0$):
    `isSimple_iff_cyclic_eq_top`, `isSimple_unital`, `isSimple_toUnitalKrasnerHypermodule`.
  - Lemma 3.4 & total scalar subhypermodule $MR$ (`lines 196–215`, $M\mathfrak{a}$ is a
    subhypermodule of $M$): `mulHyperideal`, `mem_mulHyperideal_iff` (in `Defs.lean`), together
    with `mem_mulHyperideal_iff_exists_list`, `rsmul_mem_mulHyperideal`, `mulHyperideal_le_iff`,
    `mulHyperideal_mono`, `mulHyperideal_bot`, `mulHyperideal_top_eq_topRsmul`,
    `mulHyperideal_eq_bot_iff`, `mulHyperideal_mul_le_right`, `mulHyperideal_mul_le_left`,
    `rsmul_mem_mulHyperideal_mul`, `map_subtype_mulHyperideal`,
    `mulHyperideal_eq_bot_of_mul_eq_bot`.
  - Lemma 3.5 & annihilators $\mathrm{Ann}_R(M)$, $\mathrm{Ann}_R(m)$, faithful hypermodules
    (`lines 216–232`): `annihilator`, `elemAnnihilator`, `toSpanSingleton`, `IsFaithful` (in
    `Defs.lean`), together with `le_annihilator_iff`, `annihilator_eq_top_iff`,
    `isSimple_annihilator_ne_top`, `annihilator_le_elemAnnihilator`,
    `quotientElemAnnihilatorEquivCyclic`, `coe_quotientElemAnnihilatorEquivCyclic_apply_mkQ`,
    `quotientElemAnnihilatorEquivOfCyclicEqTop`,
    `quotientElemAnnihilatorEquivOfCyclicEqTop_apply_mkQ`, `isFaithful_iff_forall`,
    `toRightHyperideal_annihilator`, `elemAnnihilator_ne_top`, `annihilator_self`,
    `isFaithful_self`, `hypermoduleEquiv_annihilator_eq`, `hypermoduleEquiv_isFaithful_iff`,
    `hypermoduleEquiv_elemAnnihilator_eq`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2212_14770

universe u v w

/-! ### Section 1: Hyperideal Infima, Algebraic Sums, Products, and Spans -/

section HyperidealLattice
variable {R : Type u} [NonUnitalKrasnerHyperring R]

/-- Elementwise membership in the infimum `sInf 𝒮` of a set of two-sided hyperideals. -/
theorem hyperideal_mem_sInf {𝒮 : Set (Hyperideal R)} {x : R} :
    x ∈ sInf 𝒮 ↔ ∀ I ∈ 𝒮, x ∈ I := by
  rw [← SetLike.mem_coe, Hyperideal.coe_sInf, Set.mem_iInter₂]
  rfl

/-- Carrier of an indexed infimum `⨅ i, I i` of two-sided hyperideals equals the set-theoretic
intersection `⋂ i, (I i : Set R)`. -/
theorem hyperideal_coe_iInf {ι : Sort*} (I : ι → Hyperideal R) :
    ((⨅ i, I i : Hyperideal R) : Set R) = ⋂ i, (I i : Set R) :=
  Hyperideal.coe_iInf I

/-- Elementwise membership in an indexed infimum `⨅ i, I i` of two-sided hyperideals. -/
theorem hyperideal_mem_iInf {ι : Sort*} {I : ι → Hyperideal R} {x : R} :
    x ∈ ⨅ i, I i ↔ ∀ i, x ∈ I i :=
  Hyperideal.mem_iInf

/-- Carrier of a bounded indexed infimum `⨅ i ∈ s, I i` of two-sided hyperideals equals the
set-theoretic bounded intersection `⋂ i ∈ s, (I i : Set R)`. -/
theorem hyperideal_coe_biInf {ι : Type*} (s : Set ι) (I : ι → Hyperideal R) :
    ((⨅ i ∈ s, I i : Hyperideal R) : Set R) = ⋂ i ∈ s, (I i : Set R) := by
  ext x
  simp only [SetLike.mem_coe, Hyperideal.mem_iInf, Set.mem_iInter]

/-- Elementwise membership in a bounded indexed infimum `⨅ i ∈ s, I i` of hyperideals. -/
theorem hyperideal_mem_biInf {ι : Type*} {s : Set ι} {I : ι → Hyperideal R} {x : R} :
    x ∈ ⨅ i ∈ s, I i ↔ ∀ i ∈ s, x ∈ I i := by
  simp only [Hyperideal.mem_iInf]

/-- Carrier of an arbitrary indexed supremum `⨆ i, I i` of two-sided hyperideals as the set of
elements lying in finite-list hypersums drawn from the family `I`. -/
theorem hyperideal_coe_iSup {ι : Sort*} (I : ι → Hyperideal R) :
    ((⨆ i, I i : Hyperideal R) : Set R) =
      {x : R | ∃ l : List R, (∀ y ∈ l, ∃ i, y ∈ I i) ∧ x ∈ haddList l} :=
  Set.ext fun _ ↦ Hyperideal.mem_iSup_iff

/-- Over a nonempty index family, membership in the algebraic sum `⨆ i, I i` is witnessed by
nonempty finite-list hypersums of elements drawn from the hyperideals `I i`. -/
theorem hyperideal_mem_iSup_iff_nonempty {ι : Sort*} [Nonempty ι] {I : ι → Hyperideal R}
    {x : R} :
    x ∈ ⨆ i, I i ↔ ∃ l : List R, l ≠ [] ∧ (∀ y ∈ l, ∃ i, y ∈ I i) ∧ x ∈ haddList l := by
  rw [Hyperideal.mem_iSup_iff]
  refine ⟨fun ⟨l, hl, hx⟩ ↦ ?_, fun ⟨l, _, hl, hx⟩ ↦ ⟨l, hl, hx⟩⟩
  cases l with
  | nil =>
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hx0 : x = 0 := by simpa using hx
    exact ⟨[0], List.cons_ne_nil _ _,
      fun y hy ↦ ⟨i₀, (List.mem_singleton.mp hy) ▸ (I i₀).zero_mem⟩, by simp [hx0]⟩
  | cons y ys => exact ⟨y :: ys, List.cons_ne_nil y ys, hl, hx⟩

/-- Over a nonempty index family, the carrier of the algebraic sum `⨆ i, I i` equals the set of
elements belonging to nonempty finite hypersums with summands from the family `I`. -/
theorem hyperideal_coe_iSup_nonempty {ι : Sort*} [Nonempty ι] (I : ι → Hyperideal R) :
    ((⨆ i, I i : Hyperideal R) : Set R) =
      {x : R | ∃ l : List R, l ≠ [] ∧ (∀ y ∈ l, ∃ i, y ∈ I i) ∧ x ∈ haddList l} :=
  Set.ext fun _ ↦ hyperideal_mem_iSup_iff_nonempty

/-- Every pairwise product `a * b` with `a ∈ I` and `b ∈ J` belongs to the hyperideal product
`I * J`. -/
theorem hyperideal_mul_mem_mul {I J : Hyperideal R} {a b : R} (ha : a ∈ I) (hb : b ∈ J) :
    a * b ∈ I * J :=
  Hyperideal.mul_mem_mul ha hb

/-- The hyperideal product `I * J` is contained in `K` if and only if `K` contains every pairwise
product `a * b` with `a ∈ I` and `b ∈ J`. -/
theorem hyperideal_mul_le {I J K : Hyperideal R} :
    I * J ≤ K ↔ ∀ a ∈ I, ∀ b ∈ J, a * b ∈ K :=
  Hyperideal.mul_le

/-- Associativity of two-sided hyperideal multiplication: `(I * J) * K = I * (J * K)`. -/
theorem hyperideal_mul_assoc (I J K : Hyperideal R) : I * J * K = I * (J * K) :=
  Hyperideal.mul_assoc I J K

/-- Left distributivity of hyperideal multiplication over binary hyperideal sums. -/
theorem hyperideal_mul_sup (I J K : Hyperideal R) : I * (J ⊔ K) = I * J ⊔ I * K :=
  Hyperideal.mul_sup I J K

/-- Right distributivity of hyperideal multiplication over binary hyperideal sums. -/
theorem hyperideal_sup_mul (I J K : Hyperideal R) : (I ⊔ J) * K = I * K ⊔ J * K :=
  Hyperideal.sup_mul I J K

/-- Multiplying any two-sided hyperideal on the right by `⊥` yields `⊥`. -/
theorem hyperideal_mul_bot (I : Hyperideal R) : I * ⊥ = ⊥ :=
  le_bot_iff.mp (Hyperideal.mul_le_right (I := I) (J := ⊥))

/-- Multiplying any two-sided hyperideal on the left by `⊥` yields `⊥`. -/
theorem hyperideal_bot_mul (I : Hyperideal R) : ⊥ * I = ⊥ :=
  le_bot_iff.mp (Hyperideal.mul_le_left (I := ⊥) (J := I))

/-- The two-sided hyperideal generated by the empty set is `⊥`. -/
theorem hyperideal_span_empty : Hyperideal.span (∅ : Set R) = ⊥ :=
  Hyperideal.giSpan.gc.l_bot

/-- The two-sided hyperideal generated by `Set.univ` is `⊤`. -/
theorem hyperideal_span_univ : Hyperideal.span (Set.univ : Set R) = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ Hyperideal.subset_span (Set.mem_univ x)

/-- The two-sided hyperideal generated by the carrier of `I` equals `I`. -/
theorem hyperideal_span_coe (I : Hyperideal R) : Hyperideal.span (I : Set R) = I :=
  Hyperideal.giSpan.l_u_eq I

/-- Monotonicity of `Hyperideal.span` with respect to subset inclusion. -/
theorem hyperideal_span_mono {X Y : Set R} (h : X ⊆ Y) :
    Hyperideal.span X ≤ Hyperideal.span Y :=
  Hyperideal.giSpan.gc.monotone_l h

/-- Every element belongs to the two-sided hyperideal it generates. -/
theorem hyperideal_mem_span_singleton_self (x : R) : x ∈ Hyperideal.span ({x} : Set R) :=
  Hyperideal.subset_span rfl

/-- The two-sided hyperideal generated by `{x}` is contained in `I` iff `x ∈ I`. -/
theorem hyperideal_span_singleton_le_iff {x : R} {I : Hyperideal R} :
    Hyperideal.span ({x} : Set R) ≤ I ↔ x ∈ I := by
  rw [Hyperideal.span_le, Set.singleton_subset_iff]
  rfl

/-- The hyperideal generated by a binary union equals the supremum of the generated hyperideals. -/
theorem hyperideal_span_union (X Y : Set R) :
    Hyperideal.span (X ∪ Y) = Hyperideal.span X ⊔ Hyperideal.span Y :=
  Hyperideal.giSpan.gc.l_sup

/-- The hyperideal generated by an indexed union equals the indexed supremum of spans. -/
theorem hyperideal_span_iUnion {ι : Sort*} (X : ι → Set R) :
    Hyperideal.span (⋃ i, X i) = ⨆ i, Hyperideal.span (X i) :=
  Hyperideal.giSpan.gc.l_iSup

end HyperidealLattice

/-! ### Section 2: Maximal Hyperideals and Coatom Correspondence -/

section MaximalHyperideals

/-- A right hyperideal `M` is maximal if and only if `rightHyperidealToSubhypermodule M` is a
coatom in `Subhypermodule R R`. -/
theorem isCoatom_rightHyperidealToSubhypermodule_iff {R : Type u} [NonUnitalKrasnerHyperring R]
    {M : RightHyperideal R} :
    IsCoatom (rightHyperidealToSubhypermodule M) ↔ M.IsMaximal :=
  (rightHyperidealOrderIsoSubhypermodule (R := R)).isCoatom_iff (a := M)

/-- Every proper right hyperideal of a unital Krasner hyperring is contained in a maximal right
hyperideal. -/
theorem exists_le_isMaximal_rightHyperideal {R : Type u} [KrasnerHyperring R]
    {I : RightHyperideal R} (hI : I ≠ ⊤) :
    ∃ M : RightHyperideal R, M.IsMaximal ∧ I ≤ M :=
  RightHyperideal.exists_le_isMaximal hI

/-- Every proper two-sided hyperideal of a unital Krasner hyperring is contained in a maximal
two-sided hyperideal. -/
theorem exists_le_isMaximal_hyperideal {R : Type u} [KrasnerHyperring R]
    {I : Hyperideal R} (hI : I ≠ ⊤) :
    ∃ M : Hyperideal R, M.IsMaximal ∧ I ≤ M :=
  Hyperideal.exists_le_isMaximal hI

section UnitalNontrivial
variable {R : Type u} [KrasnerHyperring R] [Nontrivial R]

/-- Over a nontrivial unital Krasner hyperring, the zero right hyperideal is proper. -/
theorem rightHyperideal_bot_ne_top : (⊥ : RightHyperideal R) ≠ ⊤ := by
  rw [ne_eq, RightHyperideal.eq_top_iff_one_mem, RightHyperideal.mem_bot]
  exact one_ne_zero

/-- Every nontrivial unital Krasner hyperring possesses at least one maximal right hyperideal. -/
theorem exists_isMaximal_rightHyperideal : ∃ M : RightHyperideal R, M.IsMaximal :=
  let ⟨M, hM, _⟩ := exists_le_isMaximal_rightHyperideal (rightHyperideal_bot_ne_top (R := R))
  ⟨M, hM⟩

/-- Over a nontrivial unital Krasner hyperring, the zero two-sided hyperideal is proper. -/
theorem hyperideal_bot_ne_top : (⊥ : Hyperideal R) ≠ ⊤ := by
  rw [ne_eq, Hyperideal.eq_top_iff_one_mem, Hyperideal.mem_bot]
  exact one_ne_zero

/-- Every nontrivial unital Krasner hyperring possesses at least one maximal two-sided
hyperideal. -/
theorem exists_isMaximal_hyperideal : ∃ M : Hyperideal R, M.IsMaximal :=
  let ⟨M, hM, _⟩ := exists_le_isMaximal_hyperideal (hyperideal_bot_ne_top (R := R))
  ⟨M, hM⟩

end UnitalNontrivial

end MaximalHyperideals

/-! ### Section 3: Sign Laws, Quotient Correspondence, and Unitality of Simple Hypermodules -/

section SignCalculus
variable {R : Type u} {M : Type v} [NonUnitalKrasnerHyperring R] [AddCanonicalHypergroup M]
  [KrasnerHypermodule R M]

/-- Combined bilateral negation law `(-m) · r = -(m · r) = m · (-r)` on a right Krasner
`R`-hypermodule. -/
theorem neg_rsmul_and_rsmul_neg (m : M) (r : R) :
    KrasnerHypermodule.rsmul (-m) r = -KrasnerHypermodule.rsmul m r ∧
      -KrasnerHypermodule.rsmul m r = KrasnerHypermodule.rsmul m (-r) :=
  ⟨KrasnerHypermodule.neg_rsmul m r, (KrasnerHypermodule.rsmul_neg m r).symm⟩

/-- Double-negation scalar law `(-m) · (-r) = m · r` on a right Krasner `R`-hypermodule. -/
theorem neg_rsmul_neg (m : M) (r : R) :
    KrasnerHypermodule.rsmul (-m) (-r) = KrasnerHypermodule.rsmul m r := by
  rw [KrasnerHypermodule.neg_rsmul, KrasnerHypermodule.rsmul_neg, neg_neg]

end SignCalculus

section SurjectiveCorrespondence
variable {R : Type u} {M : Type v} {N : Type w} [NonUnitalKrasnerHyperring R]
  [AddCanonicalHypergroup M] [AddCanonicalHypergroup N] [KrasnerHypermodule R M]
  [KrasnerHypermodule R N]

/-- Pushing forward the preimage of a subhypermodule along a surjective strong homomorphism
recovers the subhypermodule. -/
theorem subhypermodule_map_comap_of_surjective {μ : HypermoduleHom R M N}
    (hμ : Function.Surjective μ) (K : Subhypermodule R N) :
    (K.comap μ).map μ = K := by
  ext n
  simp only [Subhypermodule.mem_map, Subhypermodule.mem_comap]
  exact ⟨fun ⟨_, hm, hμm⟩ ↦ hμm ▸ hm, fun hn ↦ let ⟨m, hm⟩ := hμ n; ⟨m, hm.symm ▸ hn, hm⟩⟩

/-- Pulling back the image of a subhypermodule `L` containing `μ.ker` along a strong
homomorphism `μ` recovers `L`. -/
theorem subhypermodule_comap_map_of_ker_le {μ : HypermoduleHom R M N} {L : Subhypermodule R M}
    (hker : μ.ker ≤ L) : (L.map μ).comap μ = L := by
  refine le_antisymm (fun m hm ↦ ?_) fun m hm ↦ ⟨m, hm, rfl⟩
  rcases Subhypermodule.mem_map.mp hm with ⟨l, hl, hμl⟩
  have h0 : (0 : N) ∈ μ '' HyperAdd.hadd m (-l) := by
    rw [μ.image_hadd, μ.map_neg, hμl]
    exact Polygroup.zero_mem_hadd_neg (μ m)
  rcases h0 with ⟨k, hk, hμk⟩
  exact L.hadd_mem (hker (HypermoduleHom.mem_ker.mpr hμk)) hl
    (by simpa only [neg_neg] using (Polygroup.mem_hadd_rev hk).1)

/-- First Isomorphism Theorem for right Krasner `R`-hypermodules: for any strong homomorphism
`μ : M → N`, the quotient `M ⧸ μ.ker` is isomorphic to `μ.range`. -/
noncomputable def quotientKerEquivRange (μ : HypermoduleHom R M N) :
    HypermoduleEquiv R (M ⧸ μ.ker) μ.range :=
  μ.quotientKerEquivRange

/-- Unfolding identity for `quotientKerEquivRange`. -/
theorem quotientKerEquivRange_def (μ : HypermoduleHom R M N) :
    quotientKerEquivRange μ = μ.quotientKerEquivRange := by
  rfl

/-- Evaluation of `quotientKerEquivRange μ` on a quotient class `mkQ μ.ker m`. -/
@[simp] theorem quotientKerEquivRange_apply_mkQ (μ : HypermoduleHom R M N) (m : M) :
    quotientKerEquivRange μ (Subhypermodule.mkQ μ.ker m) = μ.rangeRestrict m := by
  rw [quotientKerEquivRange_def]
  exact μ.quotientKerEquivRange_apply_mkQ m

/-- Existence witness for the First Isomorphism Theorem: for any strong `R`-hypermodule
homomorphism `μ : M → N`, the quotient `M ⧸ μ.ker` is isomorphic to `μ.range`. -/
theorem nonempty_quotientKerEquiv_range (μ : HypermoduleHom R M N) :
    Nonempty (HypermoduleEquiv R (M ⧸ μ.ker) μ.range) :=
  ⟨quotientKerEquivRange μ⟩

end SurjectiveCorrespondence

section SimpleHypermodules

/-- A nontrivial right Krasner `R`-hypermodule `M` is simple if and only if `M = m R` for every
nonzero element `m : M`. -/
theorem isSimple_iff_cyclic_eq_top {R : Type u} {M : Type v} [NonUnitalKrasnerHyperring R]
    [AddCanonicalHypergroup M] [KrasnerHypermodule R M] (hM : Nontrivial M) :
    KrasnerHypermodule.IsSimple R M ↔ ∀ m : M, m ≠ 0 → Subhypermodule.cyclic R m = ⊤ :=
  KrasnerHypermodule.isSimple_iff_cyclic_eq_top hM

section SimpleUnital
variable {R : Type u} {M : Type v} [KrasnerHyperring R] [AddCanonicalHypergroup M]
  [KrasnerHypermodule R M]

/-- Every simple right `R`-hypermodule over a unital Krasner hyperring `R` is automatically unital:
`rsmul m 1 = m` for every `m : M`. -/
theorem isSimple_unital [h : KrasnerHypermodule.IsSimple R M] (m : M) :
    KrasnerHypermodule.rsmul m (1 : R) = m := by
  have hnt : Nontrivial M := h.nontrivial
  obtain ⟨m₀, hm₀⟩ := @exists_ne M hnt 0
  have hcyc : Subhypermodule.cyclic R m₀ = ⊤ :=
    (isSimple_iff_cyclic_eq_top hnt).mp h m₀ hm₀
  obtain ⟨r, rfl⟩ := Subhypermodule.mem_cyclic_iff.mp (hcyc.symm ▸ Subhypermodule.mem_top m)
  rw [← KrasnerHypermodule.rsmul_mul, mul_one]

/-- Upgrade a simple right `R`-hypermodule over a unital Krasner hyperring `R` to a
`UnitalKrasnerHypermodule R M`. -/
@[instance_reducible] def isSimple_toUnitalKrasnerHypermodule
    [h : KrasnerHypermodule.IsSimple R M] : UnitalKrasnerHypermodule R M :=
  { ‹KrasnerHypermodule R M› with rsmul_one := isSimple_unital (h := h) }

end SimpleUnital

end SimpleHypermodules

/-! ### Section 4: Hypermodule–Hyperideal Product `M I` (`mulHyperideal`) -/

section MulHyperidealAPI
variable {R : Type u} {M : Type v} [NonUnitalKrasnerHyperring R] [AddCanonicalHypergroup M]
  [KrasnerHypermodule R M]

/-- Membership in `mulHyperideal M I` allowing the empty list (which represents `0`). -/
theorem mem_mulHyperideal_iff_exists_list {I : Hyperideal R} {x : M} :
    x ∈ mulHyperideal M I ↔ ∃ l : List (M × R), (∀ p ∈ l, p.2 ∈ I) ∧
      x ∈ haddList (l.map fun p ↦ KrasnerHypermodule.rsmul p.1 p.2) := by
  rw [mem_mulHyperideal_iff]
  refine ⟨fun ⟨l, _, hl, hx⟩ ↦ ⟨l, hl, hx⟩, fun ⟨l, hl, hx⟩ ↦ ?_⟩
  cases l with
  | nil =>
    have hx0 : x = 0 := by simpa using hx
    exact mem_mulHyperideal_iff.mp (hx0 ▸ (mulHyperideal M I).zero_mem)
  | cons p ps => exact ⟨p :: ps, List.cons_ne_nil p ps, hl, hx⟩

/-- Every scalar multiple `m · a` with `a ∈ I` belongs to `mulHyperideal M I`. -/
theorem rsmul_mem_mulHyperideal {I : Hyperideal R} {m : M} {a : R} (ha : a ∈ I) :
    KrasnerHypermodule.rsmul m a ∈ mulHyperideal M I :=
  mem_mulHyperideal_iff.mpr
    ⟨[(m, a)], List.cons_ne_nil _ _, fun p hp ↦ (List.mem_singleton.mp hp) ▸ ha, by simp⟩

/-- Universal containment property of `mulHyperideal M I`: `M I ≤ N` iff `m · a ∈ N` for all
`m : M` and `a ∈ I`. -/
theorem mulHyperideal_le_iff {I : Hyperideal R} {N : Subhypermodule R M} :
    mulHyperideal M I ≤ N ↔ ∀ (m : M), ∀ a ∈ I, KrasnerHypermodule.rsmul m a ∈ N :=
  ⟨fun h m _ ha ↦ h (rsmul_mem_mulHyperideal (m := m) ha), fun h _ hx ↦
    let ⟨_, _, hl, hx⟩ := mem_mulHyperideal_iff.mp hx
    N.haddList_subset (fun _ hy ↦
      let ⟨p, hp, hpy⟩ := List.mem_map.mp hy
      hpy ▸ h p.1 p.2 (hl p hp)) hx⟩

/-- Monotonicity of `mulHyperideal M` in the hyperideal argument. -/
theorem mulHyperideal_mono {I J : Hyperideal R} (h : I ≤ J) :
    mulHyperideal M I ≤ mulHyperideal M J :=
  mulHyperideal_le_iff.mpr fun m _ ha ↦ rsmul_mem_mulHyperideal (m := m) (h ha)

/-- Multiplying a hypermodule by the zero hyperideal `⊥` yields the zero subhypermodule `⊥`. -/
@[simp] theorem mulHyperideal_bot : mulHyperideal M (⊥ : Hyperideal R) = ⊥ :=
  le_bot_iff.mp <| mulHyperideal_le_iff.mpr fun m a ha ↦ by
    rw [Hyperideal.mem_bot.mp ha, KrasnerHypermodule.rsmul_zero]
    rfl

/-- The product of `M` with the unit hyperideal `⊤ : Hyperideal R` recovers the total scalar
subhypermodule `Subhypermodule.topRsmul R M` ($MR$). -/
@[simp] theorem mulHyperideal_top_eq_topRsmul :
    mulHyperideal M (⊤ : Hyperideal R) = Subhypermodule.topRsmul R M := by
  refine le_antisymm (mulHyperideal_le_iff.mpr fun m a _ ↦
    le_iSup (Subhypermodule.cyclic R) m ⟨a, rfl⟩) (iSup_le fun m x hx ↦ ?_)
  rcases Subhypermodule.mem_cyclic_iff.mp hx with ⟨r, rfl⟩
  exact rsmul_mem_mulHyperideal (m := m) (Hyperideal.mem_top r)

/-- `mulHyperideal M I` vanishes if and only if every `a ∈ I` annihilates every `m : M`. -/
@[simp, grind =] theorem mulHyperideal_eq_bot_iff {I : Hyperideal R} :
    mulHyperideal M I = ⊥ ↔ ∀ (m : M), ∀ a ∈ I, KrasnerHypermodule.rsmul m a = 0 :=
  le_bot_iff.symm.trans mulHyperideal_le_iff

/-- `M (I * J)` is contained in `M J`. -/
theorem mulHyperideal_mul_le_right {I J : Hyperideal R} :
    mulHyperideal M (I * J) ≤ mulHyperideal M J :=
  mulHyperideal_mono Hyperideal.mul_le_right

/-- `M (I * J)` is contained in `M I`. -/
theorem mulHyperideal_mul_le_left {I J : Hyperideal R} :
    mulHyperideal M (I * J) ≤ mulHyperideal M I :=
  mulHyperideal_mono Hyperideal.mul_le_left

/-- Acting on an element `m ∈ mulHyperideal M I` by `b ∈ J` lands inside `mulHyperideal M (I * J)`.
-/
theorem rsmul_mem_mulHyperideal_mul {I J : Hyperideal R} {m : M} (hm : m ∈ mulHyperideal M I)
    {b : R} (hb : b ∈ J) : KrasnerHypermodule.rsmul m b ∈ mulHyperideal M (I * J) := by
  rcases mem_mulHyperideal_iff.mp hm with ⟨l, hne, hl, hml⟩
  refine mem_mulHyperideal_iff.mpr
    ⟨l.map fun p ↦ (p.1, p.2 * b), fun h ↦ hne (List.map_eq_nil_iff.mp h),
      fun _ hq ↦ let ⟨p, hp, hqp⟩ := List.mem_map.mp hq
        hqp ▸ Hyperideal.mul_mem_mul (hl p hp) hb, ?_⟩
  have hmem : KrasnerHypermodule.rsmul m b ∈
      (KrasnerHypermodule.rsmul · b) ''
        haddList (l.map fun p ↦ KrasnerHypermodule.rsmul p.1 p.2) :=
    ⟨m, hml, rfl⟩
  rw [KrasnerHypermodule.image_haddList_rsmul, List.map_map] at hmem
  have hmap : (l.map fun p ↦ (p.1, p.2 * b)).map (fun q ↦ KrasnerHypermodule.rsmul q.1 q.2) =
      l.map ((KrasnerHypermodule.rsmul · b) ∘ fun p ↦ KrasnerHypermodule.rsmul p.1 p.2) := by
    rw [List.map_map]; congr 1; ext p; exact KrasnerHypermodule.rsmul_mul p.1 p.2 b
  exact hmap ▸ hmem

/-- Mixed associativity identity `(M I) J = M (I * J)`, expressed via the canonical inclusion
`subtype : ↥(mulHyperideal M I) → M`. -/
theorem map_subtype_mulHyperideal (I J : Hyperideal R) :
    (mulHyperideal (↥(mulHyperideal M I)) J).map (mulHyperideal M I).subtype =
      mulHyperideal M (I * J) := by
  let K := (mulHyperideal (↥(mulHyperideal M I)) J).map (mulHyperideal M I).subtype
  refine le_antisymm ?_ (mulHyperideal_le_iff.mpr fun m c hc ↦ ?_)
  · rintro _ ⟨y, hy, rfl⟩
    have hle : mulHyperideal (↥(mulHyperideal M I)) J ≤
        (mulHyperideal M (I * J)).comap (mulHyperideal M I).subtype :=
      mulHyperideal_le_iff.mpr fun x _ hb ↦ rsmul_mem_mulHyperideal_mul x.2 hb
    exact hle hy
  · rcases Hyperideal.mem_mul_iff.mp hc with ⟨l, _, hl, hcl⟩
    have hmem : KrasnerHypermodule.rsmul m c ∈
        KrasnerHypermodule.rsmul m '' haddList (l.map fun p ↦ p.1 * p.2) := ⟨c, hcl, rfl⟩
    rw [KrasnerHypermodule.image_rsmul_haddList] at hmem
    refine K.haddList_subset (fun w hw ↦ ?_) hmem
    rcases List.mem_map.mp hw with ⟨z, hz, rfl⟩
    rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
    let u : ↥(mulHyperideal M I) := ⟨KrasnerHypermodule.rsmul m p.1,
      rsmul_mem_mulHyperideal (hl p hp).1⟩
    exact ⟨KrasnerHypermodule.rsmul u p.2, rsmul_mem_mulHyperideal (hl p hp).2,
      (KrasnerHypermodule.rsmul_mul m p.1 p.2).symm⟩

/-- If `M (I * J) = ⊥` and `M I = ⊤`, then `M J = ⊥`. -/
theorem mulHyperideal_eq_bot_of_mul_eq_bot {I J : Hyperideal R}
    (hIJ : mulHyperideal M (I * J) = ⊥) (hI : mulHyperideal M I = ⊤) :
    mulHyperideal M J = ⊥ :=
  mulHyperideal_eq_bot_iff.mpr fun m _ hb ↦
    Subhypermodule.mem_bot.mp
      (hIJ ▸ rsmul_mem_mulHyperideal_mul (hI.symm ▸ Subhypermodule.mem_top m) hb)

end MulHyperidealAPI

/-! ### Section 5: Annihilators, Element Annihilators, and Faithful Hypermodules -/

private def toCyclicHom (R : Type u) {M : Type v} [NonUnitalKrasnerHyperring R]
    [AddCanonicalHypergroup M] [KrasnerHypermodule R M] (m : M) :
    HypermoduleHom R R (Subhypermodule.cyclic R m) where
  toFun r := ⟨KrasnerHypermodule.rsmul m r, Subhypermodule.mem_cyclic_iff.mpr ⟨r, rfl⟩⟩
  map_zero' := Subtype.ext (KrasnerHypermodule.rsmul_zero m)
  image_hadd' a b := by
    ext ⟨x, hx⟩
    simp only [Set.mem_image, Subhypermodule.mem_hadd_subtype_iff]
    constructor
    · rintro ⟨c, hc, hcx⟩
      have hval : x = KrasnerHypermodule.rsmul m c := (congrArg Subtype.val hcx).symm
      rw [hval, ← KrasnerHypermodule.rsmul_hadd]
      exact ⟨c, hc, rfl⟩
    · intro hx'
      rw [← KrasnerHypermodule.rsmul_hadd] at hx'
      rcases hx' with ⟨c, hc, rfl⟩
      exact ⟨c, hc, rfl⟩
  map_rsmul' a r := Subtype.ext (KrasnerHypermodule.rsmul_mul m a r)

/-- Canonical right `R`-hypermodule isomorphism
`R ⧸ rightHyperidealToSubhypermodule (elemAnnihilator R m) ≃ m R` obtained by applying the First
Isomorphism Theorem to the scalar-evaluation map `r ↦ rsmul m r`. -/
noncomputable def quotientElemAnnihilatorEquivCyclic (R : Type u) {M : Type v}
    [NonUnitalKrasnerHyperring R] [AddCanonicalHypergroup M] [KrasnerHypermodule R M] (m : M) :
    HypermoduleEquiv R (R ⧸ rightHyperidealToSubhypermodule (elemAnnihilator R m))
      (Subhypermodule.cyclic R m) :=
  let K := rightHyperidealToSubhypermodule (elemAnnihilator R m)
  let hK : K ≤ (toCyclicHom R m).ker := fun _ hr ↦
    HypermoduleHom.mem_ker.mpr (Subtype.ext (mem_elemAnnihilator.mp hr))
  let hker : (toCyclicHom R m).ker ≤ K := fun _ hr ↦
    mem_elemAnnihilator.mpr (congrArg Subtype.val (HypermoduleHom.mem_ker.mp hr))
  HypermoduleEquiv.ofBijective (Subhypermodule.liftQ K (toCyclicHom R m) hK)
    ⟨(Subhypermodule.injective_liftQ_iff K (toCyclicHom R m) hK).mpr hker, fun ⟨_, hx⟩ ↦ by
      rcases Subhypermodule.mem_cyclic_iff.mp hx with ⟨r, rfl⟩
      exact ⟨Subhypermodule.mkQ K r, Subhypermodule.liftQ_mkQ K (toCyclicHom R m) hK r⟩⟩

section AnnihilatorAPI
variable {R : Type u} {M : Type v} [NonUnitalKrasnerHyperring R] [AddCanonicalHypergroup M]
  [KrasnerHypermodule R M]

/-- A two-sided hyperideal `I` lies in `annihilator R M` if and only if `mulHyperideal M I = ⊥`. -/
@[grind =] theorem le_annihilator_iff {I : Hyperideal R} :
    I ≤ annihilator R M ↔ mulHyperideal M I = ⊥ := by
  rw [mulHyperideal_eq_bot_iff]
  exact ⟨fun h m a ha ↦ (mem_annihilator.mp (h ha)) m,
    fun h a ha ↦ mem_annihilator.mpr fun m ↦ h m a ha⟩

/-- The annihilator of `M` equals `⊤` if and only if the total scalar subhypermodule `M R`
vanishes. -/
theorem annihilator_eq_top_iff :
    annihilator R M = ⊤ ↔ Subhypermodule.topRsmul R M = ⊥ := by
  rw [← top_le_iff, le_annihilator_iff, mulHyperideal_top_eq_topRsmul]

/-- The annihilator of any simple right Krasner `R`-hypermodule is a proper two-sided hyperideal.
-/
theorem isSimple_annihilator_ne_top [h : KrasnerHypermodule.IsSimple R M] :
    annihilator R M ≠ ⊤ :=
  fun htop ↦ h.topRsmul_ne_bot (annihilator_eq_top_iff.mp htop)

/-- The hypermodule annihilator is contained in every element's right annihilator. -/
theorem annihilator_le_elemAnnihilator (m : M) :
    (annihilator R M).toRightHyperideal ≤ elemAnnihilator R m :=
  fun _ hr ↦ mem_elemAnnihilator.mpr (mem_annihilator.mp hr m)

/-- Evaluation of `quotientElemAnnihilatorEquivCyclic R m` on a quotient class `mkQ _ r`. -/
@[grind =] theorem coe_quotientElemAnnihilatorEquivCyclic_apply_mkQ (m : M) (r : R) :
    (quotientElemAnnihilatorEquivCyclic R m
      (Subhypermodule.mkQ (rightHyperidealToSubhypermodule (elemAnnihilator R m)) r) : M) =
      KrasnerHypermodule.rsmul m r := by
  simp only [quotientElemAnnihilatorEquivCyclic, HypermoduleEquiv.ofBijective_apply,
    Subhypermodule.liftQ_mkQ, toCyclicHom]
  rfl

/-- When `m` generates `M` (`cyclic R m = ⊤`),
`R ⧸ rightHyperidealToSubhypermodule (elemAnnihilator R m)` is isomorphic as a right
`R`-hypermodule to `M`. -/
noncomputable def quotientElemAnnihilatorEquivOfCyclicEqTop {m : M}
    (hm : Subhypermodule.cyclic R m = ⊤) :
    HypermoduleEquiv R (R ⧸ rightHyperidealToSubhypermodule (elemAnnihilator R m)) M :=
  let K := rightHyperidealToSubhypermodule (elemAnnihilator R m)
  let hK : K ≤ (toSpanSingleton R m).ker := (ker_toSpanSingleton m).symm.le
  HypermoduleEquiv.ofBijective (Subhypermodule.liftQ K (toSpanSingleton R m) hK)
    ⟨(Subhypermodule.injective_liftQ_iff K (toSpanSingleton R m) hK).mpr
        (ker_toSpanSingleton m).le, fun x ↦ by
      have hsurj : Function.Surjective (toSpanSingleton R m) :=
        (toSpanSingleton R m).range_eq_top_iff.mp ((range_toSpanSingleton m).trans hm)
      obtain ⟨r, rfl⟩ := hsurj x
      exact ⟨Subhypermodule.mkQ K r, Subhypermodule.liftQ_mkQ K (toSpanSingleton R m) hK r⟩⟩

/-- Evaluation of `quotientElemAnnihilatorEquivOfCyclicEqTop hm` on a quotient class `mkQ _ r`. -/
@[simp, grind =] theorem quotientElemAnnihilatorEquivOfCyclicEqTop_apply_mkQ {m : M}
    (hm : Subhypermodule.cyclic R m = ⊤) (r : R) :
    quotientElemAnnihilatorEquivOfCyclicEqTop hm
      (Subhypermodule.mkQ (rightHyperidealToSubhypermodule (elemAnnihilator R m)) r) =
      KrasnerHypermodule.rsmul m r := by
  unfold quotientElemAnnihilatorEquivOfCyclicEqTop
  exact (HypermoduleEquiv.ofBijective_apply _ _ _).trans
    ((Subhypermodule.liftQ_mkQ _ _ _ r).trans (toSpanSingleton_apply m r))

/-- Elementwise characterization of faithful right Krasner `R`-hypermodules. -/
theorem isFaithful_iff_forall :
    IsFaithful R M ↔ ∀ r : R, (∀ m : M, KrasnerHypermodule.rsmul m r = 0) → r = 0 := by
  rw [isFaithful_iff, ← le_bot_iff]
  exact ⟨fun h r hr ↦ Hyperideal.mem_bot.mp (h (mem_annihilator.mpr hr)),
    fun h r hr ↦ Hyperideal.mem_bot.mpr (h r (mem_annihilator.mp hr))⟩

end AnnihilatorAPI

/-- As a right hyperideal, `annihilator R M` is the intersection of `elemAnnihilator R m` over all
`m : M`. -/
theorem toRightHyperideal_annihilator (R : Type u) (M : Type v) [NonUnitalKrasnerHyperring R]
    [AddCanonicalHypergroup M] [KrasnerHypermodule R M] :
    (annihilator R M).toRightHyperideal = ⨅ m : M, elemAnnihilator R m :=
  SetLike.ext fun r ↦ by
    simp only [Hyperideal.mem_toRightHyperideal, mem_annihilator, RightHyperideal.mem_iInf,
      mem_elemAnnihilator]

section AnnihilatorUnital
variable {R : Type u} {M : Type v} [KrasnerHyperring R] [AddCanonicalHypergroup M]
  [UnitalKrasnerHypermodule R M]

/-- In a unital right `R`-hypermodule, any nonzero element has a proper right annihilator. -/
theorem elemAnnihilator_ne_top {m : M} (hm : m ≠ 0) : elemAnnihilator R m ≠ ⊤ := by
  rw [ne_eq, RightHyperideal.eq_top_iff_one_mem, mem_elemAnnihilator,
    UnitalKrasnerHypermodule.rsmul_one]
  exact hm

end AnnihilatorUnital

/-- Every unital Krasner hyperring `R` has trivial self-annihilator as a regular right
`R`-hypermodule. -/
@[simp] theorem annihilator_self (R : Type u) [KrasnerHyperring R] :
    annihilator R R = ⊥ :=
  le_bot_iff.mp fun r hr ↦ Hyperideal.mem_bot.mpr
    (by simpa only [KrasnerHypermodule.rsmul_self_eq_mul, one_mul] using mem_annihilator.mp hr 1)

/-- Every unital Krasner hyperring `R` is faithful over itself as a regular right
`R`-hypermodule. -/
theorem isFaithful_self (R : Type u) [KrasnerHyperring R] : IsFaithful R R :=
  isFaithful_iff.mpr (annihilator_self R)

section AnnihilatorInvariance
variable {R : Type u} {M : Type v} {N : Type w} [NonUnitalKrasnerHyperring R]
  [AddCanonicalHypergroup M] [AddCanonicalHypergroup N] [KrasnerHypermodule R M]
  [KrasnerHypermodule R N]

/-- Isomorphic right Krasner `R`-hypermodules have identical annihilator hyperideals. -/
theorem hypermoduleEquiv_annihilator_eq (e : HypermoduleEquiv R M N) :
    annihilator R M = annihilator R N :=
  SetLike.ext fun r ↦ by
    simp only [mem_annihilator]
    refine ⟨fun hr n ↦ ?_, fun hr m ↦ EquivLike.injective e ?_⟩
    · rw [← e.apply_symm_apply n, ← e.map_rsmul, hr (e.symm n), e.map_zero]
    · rw [e.map_rsmul, hr (e m), e.map_zero]

/-- Hypermodule isomorphisms preserve and reflect faithfulness. -/
theorem hypermoduleEquiv_isFaithful_iff (e : HypermoduleEquiv R M N) :
    IsFaithful R M ↔ IsFaithful R N := by
  rw [isFaithful_iff, isFaithful_iff, hypermoduleEquiv_annihilator_eq e]

/-- Hypermodule isomorphisms preserve element right annihilators. -/
@[simp] theorem hypermoduleEquiv_elemAnnihilator_eq (e : HypermoduleEquiv R M N) (m : M) :
    elemAnnihilator R (e m) = elemAnnihilator R m :=
  SetLike.ext fun r ↦ by
    simp only [mem_elemAnnihilator, ← e.map_rsmul]
    exact ⟨fun h ↦ EquivLike.injective e (h.trans e.map_zero.symm), fun h ↦ h.symm ▸ e.map_zero⟩

end AnnihilatorInvariance

end Papers.arxiv_2212_14770
