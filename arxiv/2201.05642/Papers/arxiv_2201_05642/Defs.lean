module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariagrazia Bianchi, Rachel D. Camina,
   and Mark L. Lewis, "Conjugacy classes of maximal cyclic subgroups and nilpotence class of
   p-groups", arXiv:2201.05642 (v1), https://arxiv.org/abs/2201.05642. Original paper copyright
   (c) 2022 Mariagrazia Bianchi, Rachel D. Camina, and Mark L. Lewis, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import TauCeti.Algebra.Group.Subgroup.Conjugates
import TauCeti.GroupTheory.GroupAction.ConjAct

/-!
# Group Coverings, Maximal Cyclic Subgroups, and Conjugacy Class Counts

Foundational definitions and structural lemmas under standard Lean axioms for Mariagrazia Bianchi,
Rachel D. Camina, and Mark L. Lewis, *Conjugacy classes of maximal cyclic subgroups and nilpotence
class of $p$-groups* (`arXiv:2201.05642v1`):

- **Group coverings**: proper-subgroup coverings (`IsCovering`), non-existence of coverings on
  cyclic groups (`not_isCovering_of_isCyclic`), irredundant coverings (`IsIrredundantCovering`),
  and conjugation-invariant normal coverings (`IsNormalCovering`).
- **Maximal cyclic subgroups**: the predicate `IsMaximalCyclic`, the bundled subtype
  `MaximalCyclic G` with its conjugation action by `ConjAct G`, finite existence of maximal cyclic
  overgroups (`exists_isMaximalCyclic_ge`), and the characterization of
  `{H : Subgroup G | IsMaximalCyclic H}` as the unique irredundant covering by cyclic subgroups of
  any finite noncyclic group (`isIrredundantCovering_and_forall_isCyclic_iff`).
- **Conjugacy class count $\eta(G)$**: the orbit quotient `MaximalCyclicConjClasses G` and its
  cardinality `maxCyclicConjCount G`, isomorphism invariance, reduction to
  `Nat.card (MaximalCyclic G)` and irredundant cyclic covering size on commutative groups,
  positivity on finite groups, and the equivalence `maxCyclicConjCount G = 1 ↔ IsCyclic G` via
  Jordan's union-of-conjugates counting argument.
- **Quotient and central subgroup monotonicity**: $\eta(Q) \le \eta(G)$ along surjective group
  homomorphisms `f : G →* Q` (hence $\eta(G / N) \le \eta(G)$) and $\eta(Z) \le \eta(G)$ for
  central subgroups $Z \le Z(G)$ (hence $\eta(Z(G)) \le \eta(G)$).

## Main declarations

- **Group coverings**: `IsCovering`, `isCovering_def`, `isCovering_iff`, `IsCovering.ne_top`,
  `IsCovering.exists_mem`, `not_isCovering_of_isCyclic`, `IsIrredundantCovering`,
  `isIrredundantCovering_def`, `isIrredundantCovering_iff`, `IsNormalCovering`,
  `isNormalCovering_def`, `isNormalCovering_iff`.
- **Maximal cyclic subgroups**: `IsMaximalCyclic`, `isMaximalCyclic_def`, `isMaximalCyclic_iff`,
  `IsMaximalCyclic.isCyclic`, `IsMaximalCyclic.eq_of_le`, `IsMaximalCyclic.map_mulEquiv`,
  `IsMaximalCyclic.smul_conjAct`, `MaximalCyclic`, `MaximalCyclic.val_smul`,
  `exists_isMaximalCyclic_ge`, `isIrredundantCovering_setOf_isMaximalCyclic`,
  `isNormalCovering_setOf_isMaximalCyclic`, `isIrredundantCovering_and_forall_isCyclic_iff`.
- **Conjugacy class count $\eta(G)$**: `MaximalCyclicConjClasses`, `maxCyclicConjCount`,
  `maxCyclicConjCount_def`, `maximalCyclicConjClassesEquiv`, `maxCyclicConjCount_eq_of_mulEquiv`,
  `maxCyclicConjCount_eq_of_nonempty_mulEquiv`, `maximalCyclicConjClassesEquivOfComm`,
  `maxCyclicConjCount_eq_natCard_maximalCyclic`,
  `natCard_eq_maxCyclicConjCount_of_isIrredundantCovering`, `maxCyclicConjCount_pos`,
  `maxCyclicConjCount_eq_one_of_isCyclic`, `maxCyclicConjCount_eq_one_iff`.
- **Monotonicity**: `maxCyclicConjCount_le_of_surjective`, `maxCyclicConjCount_quotient_le`,
  `maxCyclicConjCount_le_of_le_center`, `maxCyclicConjCount_center_le`.

## Source correspondence

- `main.tex` (`arXiv:2201.05642v1`):
  - Section 1 (lines 36–38) and Section 2 (line 50): group coverings, irredundant and normal
    coverings, maximal cyclic subgroups, uniqueness of the irredundant cyclic covering, equality of
    $\eta(G)$ with the size of an irredundant cyclic covering on abelian groups, and the invariant
    $\eta(G)$.
  - Section 3 (line 229, citing Bianchi–Camina–Lewis–Pacifici `\cite{pre1}`): quotient monotonicity
    $\eta(G / N) \le \eta(G)$ and center monotonicity $\eta(Z(G)) \le \eta(G)$.
-/

public section

open scoped Pointwise IsMulCommutative

namespace Papers.arxiv_2201_05642

/-! ### 1. Group coverings -/

section Coverings

variable {G : Type*} [Group G]

/-- A set `C` of subgroups of `G` is a *covering* of `G` if every member of `C` is a proper
subgroup (`H ≠ ⊤`) and every element of `G` belongs to at least one subgroup in `C`. -/
def IsCovering (C : Set (Subgroup G)) : Prop :=
  (∀ H ∈ C, H ≠ ⊤) ∧ ∀ g : G, ∃ H ∈ C, g ∈ H

/-- Definitional expansion of `IsCovering`. -/
theorem isCovering_def (C : Set (Subgroup G)) :
    IsCovering C = ((∀ H ∈ C, H ≠ ⊤) ∧ ∀ g : G, ∃ H ∈ C, g ∈ H) := by
  rfl

/-- Logical characterization of `IsCovering`. -/
@[simp, grind =]
theorem isCovering_iff {C : Set (Subgroup G)} :
    IsCovering C ↔ (∀ H ∈ C, H ≠ ⊤) ∧ ∀ g : G, ∃ H ∈ C, g ∈ H :=
  Iff.rfl

/-- Every component of a group covering is a proper subgroup. -/
theorem IsCovering.ne_top {C : Set (Subgroup G)} (hC : IsCovering C) {H : Subgroup G}
    (hH : H ∈ C) : H ≠ ⊤ :=
  hC.1 H hH

/-- Every element of a group belongs to some component of any covering of the group. -/
theorem IsCovering.exists_mem {C : Set (Subgroup G)} (hC : IsCovering C) (g : G) :
    ∃ H ∈ C, g ∈ H :=
  hC.2 g

/-- No cyclic group admits a covering by proper subgroups, since any subgroup containing a generator
equals `⊤`. -/
theorem not_isCovering_of_isCyclic [IsCyclic G] {C : Set (Subgroup G)} : ¬ IsCovering C := by
  intro hC
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨H, hHC, hgH⟩ := hC.exists_mem g
  refine hC.ne_top hHC (eq_top_iff.mpr fun x _ ↦ ?_)
  exact Subgroup.zpowers_le.mpr hgH (hg x)

/-- A covering `C` of `G` is *irredundant* if removing any component `H ∈ C` destroys the covering
property. -/
def IsIrredundantCovering (C : Set (Subgroup G)) : Prop :=
  IsCovering C ∧ ∀ H ∈ C, ¬ IsCovering (C \ {H})

/-- Definitional expansion of `IsIrredundantCovering`. -/
theorem isIrredundantCovering_def (C : Set (Subgroup G)) :
    IsIrredundantCovering C = (IsCovering C ∧ ∀ H ∈ C, ¬ IsCovering (C \ {H})) := by
  rfl

/-- Logical characterization of `IsIrredundantCovering`. -/
@[simp, grind =]
theorem isIrredundantCovering_iff {C : Set (Subgroup G)} :
    IsIrredundantCovering C ↔ IsCovering C ∧ ∀ H ∈ C, ¬ IsCovering (C \ {H}) :=
  Iff.rfl

/-- A *normal covering* of `G` is a covering of `G` that is invariant under conjugation by `G`. -/
def IsNormalCovering (C : Set (Subgroup G)) : Prop :=
  IsCovering C ∧ ∀ (g : ConjAct G), ∀ H ∈ C, g • H ∈ C

/-- Definitional expansion of `IsNormalCovering`. -/
theorem isNormalCovering_def (C : Set (Subgroup G)) :
    IsNormalCovering C = (IsCovering C ∧ ∀ (g : ConjAct G), ∀ H ∈ C, g • H ∈ C) := by
  rfl

/-- Logical characterization of `IsNormalCovering`. -/
@[simp, grind =]
theorem isNormalCovering_iff {C : Set (Subgroup G)} :
    IsNormalCovering C ↔ IsCovering C ∧ ∀ (g : ConjAct G), ∀ H ∈ C, g • H ∈ C :=
  Iff.rfl

end Coverings

/-! ### 2. Maximal cyclic subgroups -/

section MaximalCyclicBasic

variable {G G' : Type*} [Group G] [Group G']

/-- A subgroup `H ≤ G` is a *maximal cyclic subgroup* if it is maximal with respect to inclusion
among cyclic subgroups of `G`. -/
def IsMaximalCyclic (H : Subgroup G) : Prop :=
  Maximal (fun K : Subgroup G ↦ IsCyclic K) H

/-- Definitional expansion of `IsMaximalCyclic`. -/
theorem isMaximalCyclic_def (H : Subgroup G) :
    IsMaximalCyclic H = Maximal (fun K : Subgroup G ↦ IsCyclic K) H := by
  rfl

/-- Characterization of `IsMaximalCyclic` by cyclicity and maximality among cyclic overgroups. -/
@[simp, grind =]
theorem isMaximalCyclic_iff {H : Subgroup G} :
    IsMaximalCyclic H ↔ IsCyclic H ∧ ∀ ⦃K : Subgroup G⦄, IsCyclic K → H ≤ K → H = K :=
  maximal_iff

/-- Every maximal cyclic subgroup is cyclic. -/
theorem IsMaximalCyclic.isCyclic {H : Subgroup G} (hH : IsMaximalCyclic H) : IsCyclic H :=
  hH.prop

/-- Any cyclic subgroup `K` containing a maximal cyclic subgroup `H` coincides with `H`. -/
theorem IsMaximalCyclic.eq_of_le {H K : Subgroup G} (hH : IsMaximalCyclic H) (hK : IsCyclic K)
    (hle : H ≤ K) : H = K :=
  Maximal.eq_of_le hH hK hle

private lemma isCyclic_map_of_isCyclic {H : Subgroup G} (hH : IsCyclic H) (f : G →* G') :
    IsCyclic (H.map f) := by
  have _ : IsCyclic H := hH
  exact isCyclic_of_surjective _ (f.subgroupMap_surjective H)

/-- Group isomorphisms map maximal cyclic subgroups to maximal cyclic subgroups. -/
theorem IsMaximalCyclic.map_mulEquiv {H : Subgroup G} (hH : IsMaximalCyclic H) (e : G ≃* G') :
    IsMaximalCyclic (H.map (e : G →* G')) := by
  rw [isMaximalCyclic_iff]
  refine ⟨isCyclic_map_of_isCyclic hH.isCyclic (e : G →* G'), fun K hK hle ↦ ?_⟩
  have hK' : IsCyclic (K.map (e.symm : G' →* G)) :=
    isCyclic_map_of_isCyclic hK (e.symm : G' →* G)
  have hle' : H ≤ K.map (e.symm : G' →* G) := by
    intro x hx
    have hex : e x ∈ K := hle (Subgroup.mem_map_of_mem _ hx)
    exact ⟨e x, hex, e.symm_apply_apply x⟩
  have heq := hH.eq_of_le hK' hle'
  calc
    H.map (e : G →* G') = (K.map (e.symm : G' →* G)).map (e : G →* G') := by rw [← heq]
    _ = K := by ext y; simp

/-- Conjugation by `ConjAct G` preserves maximal cyclic subgroups. -/
theorem IsMaximalCyclic.smul_conjAct {H : Subgroup G} (hH : IsMaximalCyclic H) (g : ConjAct G) :
    IsMaximalCyclic (g • H) :=
  hH.map_mulEquiv (MulAut.conj (ConjAct.ofConjAct g))

end MaximalCyclicBasic

/-- The subtype of maximal cyclic subgroups of a group `G`. -/
abbrev MaximalCyclic (G : Type*) [Group G] : Type _ :=
  {H : Subgroup G // IsMaximalCyclic H}

/-- Conjugation action of `ConjAct G` on `MaximalCyclic G`. -/
instance instMulActionConjActMaximalCyclic (G : Type*) [Group G] :
    MulAction (ConjAct G) (MaximalCyclic G) where
  smul g M := ⟨g • M.1, M.2.smul_conjAct g⟩
  one_smul M := Subtype.ext (one_smul _ M.1)
  mul_smul g₁ g₂ M := Subtype.ext (mul_smul g₁ g₂ M.1)

/-- Acting on `M : MaximalCyclic G` by `g : ConjAct G` acts on the underlying subgroup. -/
@[simp]
theorem MaximalCyclic.val_smul {G : Type*} [Group G] (g : ConjAct G) (M : MaximalCyclic G) :
    (g • M).1 = g • M.1 := by
  rfl

section MaximalCyclicFinite

/-- In a finite group `G`, the type `MaximalCyclic G` is finite. -/
instance instFiniteMaximalCyclic (G : Type*) [Group G] [Finite G] : Finite (MaximalCyclic G) :=
  Subtype.finite

/-- Every cyclic subgroup of a finite group `G` is contained in a maximal cyclic subgroup of `G`. -/
theorem exists_isMaximalCyclic_ge {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (hH : IsCyclic H) : ∃ M : Subgroup G, IsMaximalCyclic M ∧ H ≤ M := by
  obtain ⟨M, hHM, hM⟩ := {K : Subgroup G | IsCyclic K}.toFinite.exists_le_maximal hH
  exact ⟨M, hM, hHM⟩

/-- Every finite group possesses at least one maximal cyclic subgroup. -/
instance instNonemptyMaximalCyclic (G : Type*) [Group G] [Finite G] :
    Nonempty (MaximalCyclic G) := by
  obtain ⟨M, hM, -⟩ := exists_isMaximalCyclic_ge (G := G) (H := ⊥) inferInstance
  exact ⟨⟨M, hM⟩⟩

end MaximalCyclicFinite

section IrredundantCyclicCovering

variable {G : Type*} [Group G] [Finite G]

private lemma isCovering_setOf_isMaximalCyclic (hG : ¬ IsCyclic G) :
    IsCovering {H : Subgroup G | IsMaximalCyclic H} := by
  refine ⟨fun H hH htop ↦ hG ?_, fun g ↦ ?_⟩
  · have hH_cyc : IsCyclic H := hH.isCyclic
    exact (MulEquiv.isCyclic Subgroup.topEquiv).mp (htop ▸ hH_cyc)
  · obtain ⟨M, hM, hgM⟩ := exists_isMaximalCyclic_ge (Subgroup.isCyclic_zpowers g)
    exact ⟨M, hM, hgM (Subgroup.mem_zpowers g)⟩

/-- In a finite noncyclic group `G`, the set of maximal cyclic subgroups forms an irredundant
covering of `G`. -/
theorem isIrredundantCovering_setOf_isMaximalCyclic (hG : ¬ IsCyclic G) :
    IsIrredundantCovering {H : Subgroup G | IsMaximalCyclic H} := by
  refine ⟨isCovering_setOf_isMaximalCyclic hG, fun H hH hcov ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq H).mp hH.isCyclic
  obtain ⟨K, ⟨hK_max, hK_ne⟩, hxK⟩ := hcov.exists_mem x
  have hle : Subgroup.zpowers x ≤ K := Subgroup.zpowers_le.mpr hxK
  exact hK_ne (hH.eq_of_le hK_max.isCyclic hle).symm

/-- In a finite noncyclic group `G`, the set of maximal cyclic subgroups forms a normal covering
of `G`. -/
theorem isNormalCovering_setOf_isMaximalCyclic (hG : ¬ IsCyclic G) :
    IsNormalCovering {H : Subgroup G | IsMaximalCyclic H} :=
  ⟨isCovering_setOf_isMaximalCyclic hG, fun g _ hH ↦ hH.smul_conjAct g⟩

/-- In a finite noncyclic group `G`, a set `C` of subgroups is an irredundant covering of `G` by
cyclic subgroups if and only if `C` is the set of all maximal cyclic subgroups of `G`. -/
theorem isIrredundantCovering_and_forall_isCyclic_iff (hG : ¬ IsCyclic G) {C : Set (Subgroup G)} :
    (IsIrredundantCovering C ∧ ∀ H ∈ C, IsCyclic H) ↔
      C = {H : Subgroup G | IsMaximalCyclic H} := by
  refine ⟨fun ⟨hC, hcyc⟩ ↦ ?_, ?_⟩
  · have hsub : {H : Subgroup G | IsMaximalCyclic H} ⊆ C := by
      intro M hM
      obtain ⟨x, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq M).mp hM.isCyclic
      obtain ⟨K, hKC, hxK⟩ := hC.1.exists_mem x
      have hMK : Subgroup.zpowers x = K :=
        hM.eq_of_le (hcyc K hKC) (Subgroup.zpowers_le.mpr hxK)
      rwa [hMK]
    refine Set.Subset.antisymm (fun H hHC ↦ ?_) hsub
    by_contra hHM
    have hcov_sdiff : IsCovering (C \ {H}) := by
      refine ⟨fun K hK ↦ hC.1.ne_top hK.1, fun g ↦ ?_⟩
      obtain ⟨M, hM_max, hgM⟩ := (isCovering_setOf_isMaximalCyclic hG).exists_mem g
      refine ⟨M, ⟨hsub hM_max, ?_⟩, hgM⟩
      rintro rfl
      exact hHM hM_max
    exact hC.2 H hHC hcov_sdiff
  · rintro rfl
    exact ⟨isIrredundantCovering_setOf_isMaximalCyclic hG, fun _ hH ↦ hH.isCyclic⟩

end IrredundantCyclicCovering

/-! ### 3. Conjugacy class count $\eta(G)$ -/

/-- The quotient of `MaximalCyclic G` by the conjugation action of `ConjAct G`, representing the
conjugacy classes of maximal cyclic subgroups of `G`. -/
abbrev MaximalCyclicConjClasses (G : Type*) [Group G] : Type _ :=
  MulAction.orbitRel.Quotient (ConjAct G) (MaximalCyclic G)

/-- The number $\eta(G)$ of conjugacy classes of maximal cyclic subgroups of `G`. -/
noncomputable def maxCyclicConjCount (G : Type*) [Group G] : ℕ :=
  Nat.card (MaximalCyclicConjClasses G)

/-- Definitional expansion of `maxCyclicConjCount`. -/
theorem maxCyclicConjCount_def (G : Type*) [Group G] :
    maxCyclicConjCount G = Nat.card (MaximalCyclicConjClasses G) := by
  rfl

/-- Every finite group has a nonempty set of conjugacy classes of maximal cyclic subgroups. -/
instance instNonemptyMaximalCyclicConjClasses (G : Type*) [Group G] [Finite G] :
    Nonempty (MaximalCyclicConjClasses G) :=
  let ⟨M⟩ := (inferInstance : Nonempty (MaximalCyclic G))
  ⟨⟦M⟧⟩

section MulEquivInvariance

private lemma map_monoidHom_conjAct_smul {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (g : ConjAct G) (H : Subgroup G) :
    (g • H).map f = ConjAct.toConjAct (f (ConjAct.ofConjAct g)) • H.map f := by
  ext y
  obtain ⟨a, rfl⟩ := ConjAct.toConjAct.surjective g
  simp only [Subgroup.mem_map, Subgroup.mem_conjAct_smul_iff, ConjAct.ofConjAct_toConjAct]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨a⁻¹ * x * a, hx, ?_⟩,
    fun ⟨x, hx, hxy⟩ ↦ ⟨a * x * a⁻¹, ?_, ?_⟩⟩
  · simp [← hxy, map_mul, map_inv, mul_assoc]
  · have heq : a⁻¹ * (a * x * a⁻¹) * a = x := by simp [mul_assoc]
    rwa [heq]
  · simp [hxy, map_mul, map_inv, mul_assoc]

variable {G G' : Type*} [Group G] [Group G']

/-- A group isomorphism `e : G ≃* G'` induces a bijection between the conjugacy classes of maximal
cyclic subgroups of `G` and `G'`. -/
def maximalCyclicConjClassesEquiv (e : G ≃* G') :
    MaximalCyclicConjClasses G ≃ MaximalCyclicConjClasses G' where
  toFun := Quotient.map (fun M ↦ ⟨M.1.map (e : G →* G'), M.2.map_mulEquiv e⟩) fun M₁ M₂ ⟨g, hg⟩ ↦ by
    refine ⟨ConjAct.toConjAct (e (ConjAct.ofConjAct g)), Subtype.ext ?_⟩
    exact (map_monoidHom_conjAct_smul (e : G →* G') g M₂.1).symm.trans
      (congrArg (Subgroup.map (e : G →* G')) (congrArg Subtype.val hg))
  invFun := Quotient.map (fun M' ↦ ⟨M'.1.map (e.symm : G' →* G), M'.2.map_mulEquiv e.symm⟩)
      fun M₁' M₂' ⟨g', hg'⟩ ↦ by
    refine ⟨ConjAct.toConjAct (e.symm (ConjAct.ofConjAct g')), Subtype.ext ?_⟩
    exact (map_monoidHom_conjAct_smul (e.symm : G' →* G) g' M₂'.1).symm.trans
      (congrArg (Subgroup.map (e.symm : G' →* G)) (congrArg Subtype.val hg'))
  left_inv ω := by
    obtain ⟨M, rfl⟩ := Quotient.mk_surjective ω
    exact congrArg (Quotient.mk _) (Subtype.ext (by ext x; simp))
  right_inv ω' := by
    obtain ⟨M', rfl⟩ := Quotient.mk_surjective ω'
    exact congrArg (Quotient.mk _) (Subtype.ext (by ext y; simp))

/-- Applying `maximalCyclicConjClassesEquiv` to the class of `M` maps `M.1` along `e`. -/
@[simp]
theorem maximalCyclicConjClassesEquiv_apply (e : G ≃* G') (M : MaximalCyclic G) :
    maximalCyclicConjClassesEquiv e ⟦M⟧ = ⟦⟨M.1.map (e : G →* G'), M.2.map_mulEquiv e⟩⟧ := by
  rfl

/-- Applying the inverse of `maximalCyclicConjClassesEquiv` maps `M'.1` along `e.symm`. -/
@[simp]
theorem maximalCyclicConjClassesEquiv_symm_apply (e : G ≃* G') (M' : MaximalCyclic G') :
    (maximalCyclicConjClassesEquiv e).symm ⟦M'⟧ =
      ⟦⟨M'.1.map (e.symm : G' →* G), M'.2.map_mulEquiv e.symm⟩⟧ := by
  rfl

/-- Isomorphic groups have the same number $\eta$ of conjugacy classes of maximal cyclic
subgroups. -/
theorem maxCyclicConjCount_eq_of_mulEquiv (e : G ≃* G') :
    maxCyclicConjCount G = maxCyclicConjCount G' :=
  Nat.card_congr (maximalCyclicConjClassesEquiv e)

/-- If `G` and `G'` are isomorphic groups (`Nonempty (G ≃* G')`), then
`maxCyclicConjCount G = maxCyclicConjCount G'`. -/
theorem maxCyclicConjCount_eq_of_nonempty_mulEquiv (h : Nonempty (G ≃* G')) :
    maxCyclicConjCount G = maxCyclicConjCount G' :=
  let ⟨e⟩ := h
  maxCyclicConjCount_eq_of_mulEquiv e

end MulEquivInvariance

section CommutativeEvaluation

variable {G : Type*} [Group G] [IsMulCommutative G]

private lemma conjAct_smul_maximalCyclic_eq_self (g : ConjAct G) (M : MaximalCyclic G) :
    g • M = M := by
  apply Subtype.ext
  ext x
  obtain ⟨a, rfl⟩ := ConjAct.toConjAct.surjective g
  rw [MaximalCyclic.val_smul, Subgroup.mem_conjAct_smul_iff]
  have hcomm : a⁻¹ * x * a = x := by
    rw [mul_assoc, mul_comm x a, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [hcomm]

/-- In a commutative group `G`, conjugation acts trivially on subgroups, so the conjugacy classes
of maximal cyclic subgroups correspond bijectively to the maximal cyclic subgroups themselves. -/
def maximalCyclicConjClassesEquivOfComm :
    MaximalCyclicConjClasses G ≃ MaximalCyclic G where
  toFun := Quotient.lift id fun M₁ M₂ ⟨g, hg⟩ ↦ by
    simpa [conjAct_smul_maximalCyclic_eq_self g M₂] using hg.symm
  invFun M := ⟦M⟧
  left_inv ω := by
    obtain ⟨M, rfl⟩ := Quotient.mk_surjective ω
    rfl
  right_inv _ := rfl

/-- On a commutative group, `maximalCyclicConjClassesEquivOfComm` extracts the unique
representative of a conjugacy class. -/
@[simp]
theorem maximalCyclicConjClassesEquivOfComm_apply (M : MaximalCyclic G) :
    maximalCyclicConjClassesEquivOfComm ⟦M⟧ = M := by
  rfl

/-- On a commutative group, the inverse of `maximalCyclicConjClassesEquivOfComm` sends a maximal
cyclic subgroup to its singleton conjugacy class. -/
@[simp]
theorem maximalCyclicConjClassesEquivOfComm_symm_apply (M : MaximalCyclic G) :
    maximalCyclicConjClassesEquivOfComm.symm M = ⟦M⟧ := by
  rfl

/-- In a commutative group `G`, $\eta(G)$ equals the number of maximal cyclic subgroups of `G`. -/
theorem maxCyclicConjCount_eq_natCard_maximalCyclic :
    maxCyclicConjCount G = Nat.card (MaximalCyclic G) :=
  Nat.card_congr maximalCyclicConjClassesEquivOfComm

/-- In a finite noncyclic commutative group `G`, any irredundant covering `C` of `G` by cyclic
subgroups has cardinality equal to $\eta(G)$. -/
theorem natCard_eq_maxCyclicConjCount_of_isIrredundantCovering [Finite G] (hG : ¬ IsCyclic G)
    {C : Set (Subgroup G)} (hC : IsIrredundantCovering C) (hcyc : ∀ H ∈ C, IsCyclic H) :
    Nat.card C = maxCyclicConjCount G := by
  have hEq : C = {H : Subgroup G | IsMaximalCyclic H} :=
    (isIrredundantCovering_and_forall_isCyclic_iff hG).mp ⟨hC, hcyc⟩
  rw [hEq, maxCyclicConjCount_eq_natCard_maximalCyclic]
  rfl

end CommutativeEvaluation

section PositivityAndCyclicity

/-- For any finite group `G`, the conjugacy class count $\eta(G)$ is strictly positive. -/
theorem maxCyclicConjCount_pos {G : Type*} [Group G] [Finite G] :
    0 < maxCyclicConjCount G :=
  Nat.card_pos

/-- For any cyclic group `G`, `⊤` is the unique maximal cyclic subgroup, so $\eta(G) = 1$. -/
theorem maxCyclicConjCount_eq_one_of_isCyclic {G : Type*} [Group G] [IsCyclic G] :
    maxCyclicConjCount G = 1 := by
  have htop_cyc : IsCyclic (⊤ : Subgroup G) :=
    (MulEquiv.isCyclic Subgroup.topEquiv).mpr inferInstance
  have htop_max : IsMaximalCyclic (⊤ : Subgroup G) :=
    isMaximalCyclic_iff.mpr ⟨htop_cyc, fun _ _ hle ↦ (top_unique hle).symm⟩
  let M₀ : MaximalCyclic G := ⟨⊤, htop_max⟩
  have huniq : Unique (MaximalCyclicConjClasses G) :=
    { default := ⟦M₀⟧
      uniq := fun ω ↦ by
        obtain ⟨M, rfl⟩ := Quotient.mk_surjective ω
        have hM_eq : M = M₀ :=
          Subtype.ext (M.2.eq_of_le htop_cyc (le_top (a := M.1)))
        rw [hM_eq] }
  exact Nat.card_unique

private lemma ncard_biUnion_finset_le_sum {α ι : Type*} {s : Finset ι} (f : ι → Set α) :
    (⋃ i ∈ s, f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private lemma eq_top_of_forall_mem_conjAct_orbit {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hcov : ∀ x : G, ∃ g : ConjAct G, x ∈ g • H) : H = ⊤ := by
  let orb := (MulAction.orbit (ConjAct G) H).toFinite.toFinset
  have huniv : (Set.univ : Set G) = {1} ∪ ⋃ J ∈ orb, ((J : Set G) \ {1}) := by
    ext x
    simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
      Set.mem_sdiff, SetLike.mem_coe, true_iff]
    by_cases hx1 : x = 1
    · exact Or.inl hx1
    · obtain ⟨g, hxg⟩ := hcov x
      exact Or.inr ⟨g • H, (Set.Finite.mem_toFinset _).mpr ⟨g, rfl⟩, hxg, hx1⟩
  have hcardJ : ∀ J ∈ orb, ((J : Set G) \ {1}).ncard = Nat.card H - 1 := fun J hJ ↦ by
    obtain ⟨g, rfl⟩ := TauCeti.mem_orbit_conjAct_iff.mp ((Set.Finite.mem_toFinset _).mp hJ)
    rw [Set.ncard_sdiff_singleton_of_mem (Subgroup.one_mem _), ← Nat.card_coe_set_eq,
      SetLike.coe_sort_coe, Nat.card_congr ((MulAut.conj g).subgroupMap H).toEquiv]
  have hsum : ∑ J ∈ orb, ((J : Set G) \ {1}).ncard =
      (Subgroup.normalizer (H : Set G)).index * (Nat.card H - 1) := by
    rw [Finset.sum_congr rfl hcardJ, Finset.sum_const, smul_eq_mul,
      ← Set.ncard_eq_toFinset_card _ (MulAction.orbit (ConjAct G) H).toFinite,
      ← H.index_normalizer_eq_ncard_orbit]
  have hcard_le : Nat.card G ≤ 1 + (Subgroup.normalizer (H : Set G)).index * (Nat.card H - 1) := by
    calc
      Nat.card G = (Set.univ : Set G).ncard := (Set.ncard_univ G).symm
      _ = ({1} ∪ ⋃ J ∈ orb, ((J : Set G) \ {1})).ncard := congrArg Set.ncard huniv
      _ ≤ ({(1 : G)} : Set G).ncard + (⋃ J ∈ orb, ((J : Set G) \ {1})).ncard :=
        Set.ncard_union_le _ _
      _ ≤ 1 + ∑ J ∈ orb, ((J : Set G) \ {1}).ncard := by
        rw [Set.ncard_singleton]; exact Nat.add_le_add_left (ncard_biUnion_finset_le_sum _) 1
      _ = 1 + (Subgroup.normalizer (H : Set G)).index * (Nat.card H - 1) := by rw [hsum]
  have hmul_idx := H.ncard_orbit_mul_relIndex_normalizer
  have hidx_pos : 0 < H.index := H.index_pos
  have hrel_pos : 0 < H.relIndex (Subgroup.normalizer (H : Set G)) :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul_idx; omega
  have hnorm_le : (Subgroup.normalizer (H : Set G)).index ≤ H.index := by
    rw [← hmul_idx, ← H.index_normalizer_eq_ncard_orbit]
    exact Nat.le_mul_of_pos_right _ hrel_pos
  have hmul_le :
      (Subgroup.normalizer (H : Set G)).index * (Nat.card H - 1) ≤ H.index * (Nat.card H - 1) :=
    Nat.mul_le_mul_right _ hnorm_le
  have hlagrange : H.index * (Nat.card H - 1) + H.index = Nat.card G := by
    have hsub : Nat.card H - 1 + 1 = Nat.card H := Nat.sub_add_cancel Nat.card_pos
    calc
      H.index * (Nat.card H - 1) + H.index = H.index * (Nat.card H - 1 + 1) :=
        (Nat.mul_succ H.index (Nat.card H - 1)).symm
      _ = H.index * Nat.card H := by rw [hsub]
      _ = Nat.card G := by rw [mul_comm, H.card_mul_index]
  exact Subgroup.index_eq_one.mp (by omega)

/-- A finite group `G` has $\eta(G) = 1$ if and only if `G` is cyclic. -/
theorem maxCyclicConjCount_eq_one_iff {G : Type*} [Group G] [Finite G] :
    maxCyclicConjCount G = 1 ↔ IsCyclic G := by
  refine ⟨fun h1 ↦ ?_, fun _ ↦ maxCyclicConjCount_eq_one_of_isCyclic⟩
  obtain ⟨hsub, -⟩ := Nat.card_eq_one_iff_unique.mp h1
  obtain ⟨M⟩ := (inferInstance : Nonempty (MaximalCyclic G))
  have hcov : ∀ x : G, ∃ g : ConjAct G, x ∈ g • M.1 := fun x ↦ by
    obtain ⟨K, hK, hxK⟩ := exists_isMaximalCyclic_ge (Subgroup.isCyclic_zpowers x)
    have hq : (⟦⟨K, hK⟩⟧ : MaximalCyclicConjClasses G) = ⟦M⟧ := hsub.elim _ _
    obtain ⟨g, hg⟩ := Quotient.exact hq
    refine ⟨g, ?_⟩
    have hval : g • M.1 = K := congrArg Subtype.val hg
    rw [hval]
    exact hxK (Subgroup.mem_zpowers x)
  have htop : M.1 = ⊤ := eq_top_of_forall_mem_conjAct_orbit hcov
  have hM_cyc : IsCyclic M.1 := M.2.isCyclic
  exact (MulEquiv.isCyclic Subgroup.topEquiv).mp (htop ▸ hM_cyc)

end PositivityAndCyclicity

/-! ### 4. Quotient and center monotonicity -/

section Monotonicity

/-- Along any surjective homomorphism `f : G →* Q` from a finite group `G`, the number of conjugacy
classes of maximal cyclic subgroups satisfies $\eta(Q) \le \eta(G)$. -/
theorem maxCyclicConjCount_le_of_surjective {G Q : Type*} [Group G] [Finite G] [Group Q]
    (f : G →* Q) (hf : Function.Surjective f) :
    maxCyclicConjCount Q ≤ maxCyclicConjCount G := by
  have hex : ∀ ω : MaximalCyclicConjClasses Q,
      ∃ M : MaximalCyclic G, M.1.map f = (Quotient.out ω).1 := fun ω ↦ by
    let C := Quotient.out ω
    obtain ⟨q, hq⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq C.1).mp C.2.isCyclic
    obtain ⟨g, rfl⟩ := hf q
    obtain ⟨M, hM, hgM⟩ := exists_isMaximalCyclic_ge (Subgroup.isCyclic_zpowers g)
    have hM_map_cyc : IsCyclic (M.map f) := by
      have _ : IsCyclic M := hM.isCyclic
      exact isCyclic_of_surjective _ (f.subgroupMap_surjective M)
    have hC_le : C.1 ≤ M.map f := by
      rw [← hq, ← MonoidHom.map_zpowers]
      exact Subgroup.map_mono hgM
    exact ⟨⟨M, hM⟩, (C.2.eq_of_le hM_map_cyc hC_le).symm⟩
  let φ : MaximalCyclicConjClasses Q → MaximalCyclicConjClasses G :=
    fun ω ↦ ⟦(hex ω).choose⟧
  have hφ_inj : Function.Injective φ := fun ω₁ ω₂ hφ ↦ by
    obtain ⟨g, hg⟩ := Quotient.exact hφ
    have hval : g • (hex ω₂).choose.1 = (hex ω₁).choose.1 := congrArg Subtype.val hg
    have hmap := congrArg (Subgroup.map f) hval
    rw [map_monoidHom_conjAct_smul f g, (hex ω₂).choose_spec, (hex ω₁).choose_spec] at hmap
    have hsmul : ConjAct.toConjAct (f (ConjAct.ofConjAct g)) • Quotient.out ω₂ =
        Quotient.out ω₁ := Subtype.ext hmap
    calc
      ω₁ = ⟦Quotient.out ω₁⟧ := (Quotient.out_eq ω₁).symm
      _ = ⟦ConjAct.toConjAct (f (ConjAct.ofConjAct g)) • Quotient.out ω₂⟧ := by rw [← hsmul]
      _ = ⟦Quotient.out ω₂⟧ := MulAction.orbitRel.Quotient.quotient_smul_eq
      _ = ω₂ := Quotient.out_eq ω₂
  exact Nat.card_le_card_of_injective φ hφ_inj

/-- For any normal subgroup `N` of a finite group `G`, $\eta(G / N) \le \eta(G)$. -/
theorem maxCyclicConjCount_quotient_le (G : Type*) [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] :
    maxCyclicConjCount (G ⧸ N) ≤ maxCyclicConjCount G :=
  maxCyclicConjCount_le_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- For any central subgroup `Z ≤ Subgroup.center G` of a finite group `G`,
$\eta(Z) \le \eta(G)$. -/
theorem maxCyclicConjCount_le_of_le_center {G : Type*} [Group G] [Finite G]
    (Z : Subgroup G) (hZ : Z ≤ Subgroup.center G) :
    maxCyclicConjCount Z ≤ maxCyclicConjCount G := by
  have hex : ∀ ω : MaximalCyclicConjClasses Z,
      ∃ M : MaximalCyclic G, M.1.comap Z.subtype = (Quotient.out ω).1 := fun ω ↦ by
    let C := Quotient.out ω
    have hC_map_cyc : IsCyclic (C.1.map Z.subtype) := by
      have _ : IsCyclic C.1 := C.2.isCyclic
      exact isCyclic_of_surjective _ (Z.subtype.subgroupMap_surjective C.1)
    obtain ⟨M, hM, hCM⟩ := exists_isMaximalCyclic_ge hC_map_cyc
    have hM_comap_cyc : IsCyclic (M.comap Z.subtype) := by
      have _ : IsCyclic M := hM.isCyclic
      exact isCyclic_of_injective _ (Z.subtype.subgroupComap_injective M Z.subtype_injective)
    have hC_le : C.1 ≤ M.comap Z.subtype :=
      fun z hz ↦ hCM (Subgroup.mem_map_of_mem Z.subtype hz)
    exact ⟨⟨M, hM⟩, (C.2.eq_of_le hM_comap_cyc hC_le).symm⟩
  let φ : MaximalCyclicConjClasses Z → MaximalCyclicConjClasses G :=
    fun ω ↦ ⟦(hex ω).choose⟧
  have hφ_inj : Function.Injective φ := fun ω₁ ω₂ hφ ↦ by
    obtain ⟨g, hg⟩ := Quotient.exact hφ
    obtain ⟨a, rfl⟩ := ConjAct.toConjAct.surjective g
    have hval : ConjAct.toConjAct a • (hex ω₂).choose.1 = (hex ω₁).choose.1 :=
      congrArg Subtype.val hg
    have hcomap : (ConjAct.toConjAct a • (hex ω₂).choose.1).comap Z.subtype =
        (hex ω₂).choose.1.comap Z.subtype := by
      ext z
      simp only [Subgroup.mem_comap, Subgroup.coe_subtype, Subgroup.mem_conjAct_smul_iff]
      have hz_cent : a⁻¹ * (z : G) * a = (z : G) := by
        rw [Subgroup.mem_center_iff.mp (hZ z.2) a⁻¹, inv_mul_cancel_right]
      rw [hz_cent]
    have hout_val : (Quotient.out ω₁).1 = (Quotient.out ω₂).1 := by
      rw [← (hex ω₁).choose_spec, ← hval, hcomap, (hex ω₂).choose_spec]
    have hout_eq : Quotient.out ω₁ = Quotient.out ω₂ := Subtype.ext hout_val
    calc
      ω₁ = ⟦Quotient.out ω₁⟧ := (Quotient.out_eq ω₁).symm
      _ = ⟦Quotient.out ω₂⟧ := by rw [hout_eq]
      _ = ω₂ := Quotient.out_eq ω₂
  exact Nat.card_le_card_of_injective φ hφ_inj

/-- For any finite group `G`, the center satisfies $\eta(Z(G)) \le \eta(G)$. -/
theorem maxCyclicConjCount_center_le (G : Type*) [Group G] [Finite G] :
    maxCyclicConjCount (Subgroup.center G) ≤ maxCyclicConjCount G :=
  maxCyclicConjCount_le_of_le_center (Subgroup.center G) le_rfl

end Monotonicity

end Papers.arxiv_2201_05642

end
