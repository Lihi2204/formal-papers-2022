module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan van Waaij, "Necessary and sufficient
   conditions for identifiability in the admixture model", arXiv:2202.05540 (v2),
   https://arxiv.org/abs/2202.05540. Original paper copyright (c) 2022 Jan van Waaij, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.Cone.Face.Basic
import TauCeti.Geometry.Convex.Cone.Face.Generation
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# Wedges, Pointed Cones, Extreme Rays, and Unique Conical Decompositions

This file formalizes the convex-cone theory developed in Appendix B of Jan van Waaij,
*Necessary and sufficient conditions for identifiability in the admixture model*
(`arXiv:2202.05540v2`), over an arbitrary real vector space `V` with no finite-dimensionality
restriction.

A *wedge* (`Papers.arxiv_2202_05540.IsWedge`) is a subset of `V` containing `0` and closed under
vector addition and nonnegative real scalar multiplication; a *salient wedge* or *cone*
(`Papers.arxiv_2202_05540.IsSalientWedge`) additionally satisfies `K ∩ -K = {0}`. These unbundled
set predicates correspond canonically to Mathlib's `PointedCone ℝ V` and `ConvexCone.Salient`. For
a generating set `A : Set V`, the generated wedge `PointedCone.hull ℝ A` consists of finite
nonnegative linear combinations of elements of `A`. We characterize unique conical decomposition
(`Papers.arxiv_2202_05540.HasUniqueConeDecomp`) via linear independence, relate cone extreme points
(`Papers.arxiv_2202_05540.IsConeExtremePoint`) to one-dimensional faces `(ℝ ∙₊ x).IsFaceOf C`,
establish existence and uniqueness up to positive scaling of minimal generating sets
(`Papers.arxiv_2202_05540.IsMinimalConeGenSet`), and deduce the permutation-and-positive-rescaling
rigidity theorem for finite linearly independent generating families.

## Main declarations

* `Papers.arxiv_2202_05540.IsWedge`, `Papers.arxiv_2202_05540.isWedge_coe_pointedCone`,
  `Papers.arxiv_2202_05540.exists_pointedCone_coe_eq_iff_isWedge`: unbundled wedges and their
  equivalence with `PointedCone ℝ V`.
* `Papers.arxiv_2202_05540.IsSalientWedge`,
  `Papers.arxiv_2202_05540.isSalientWedge_coe_pointedCone_iff`,
  `Papers.arxiv_2202_05540.exists_pointedCone_salient_coe_eq_iff_isSalientWedge`: salient wedges
  and their equivalence with `(C : ConvexCone ℝ V).Salient`.
* `Papers.arxiv_2202_05540.mem_hull_iff_exists_fin_nonneg`,
  `Papers.arxiv_2202_05540.mem_hull_range_iff_exists_nonneg`,
  `Papers.arxiv_2202_05540.coe_hull_empty`: finite nonnegative combination descriptions of
  `PointedCone.hull ℝ A` and `hull ℝ ∅ = {0}`.
* `Papers.arxiv_2202_05540.HasUniqueConeDecomp`,
  `Papers.arxiv_2202_05540.hasUniqueConeDecomp_iff_injective_sum`,
  `Papers.arxiv_2202_05540.not_hasUniqueConeDecomp_zero_iff`,
  `Papers.arxiv_2202_05540.salient_hull_of_hasUniqueConeDecomp_zero`: unique conical
  decompositions, propagation of non-uniqueness from `0` to the whole hull, and salience from
  unique zero decomposition.
* `Papers.arxiv_2202_05540.forall_hasUniqueConeDecomp_iff_linearIndepOn`,
  `Papers.arxiv_2202_05540.forall_unique_nonneg_sum_iff_linearIndependent`,
  `Papers.arxiv_2202_05540.salient_hull_of_forall_hasUniqueConeDecomp`: equivalence between
  universal unique conical decomposition and linear independence.
* `Papers.arxiv_2202_05540.IsConeExtremePoint`,
  `Papers.arxiv_2202_05540.isConeExtremePoint_iff_nonneg`,
  `Papers.arxiv_2202_05540.isConeExtremePoint_iff_ne_zero_and_isFaceOf`,
  `Papers.arxiv_2202_05540.IsConeExtremePoint.smul`: extreme points of pointed cones, their face
  characterization, and invariance under positive scaling.
* `Papers.arxiv_2202_05540.IsMinimalConeGenSet`,
  `Papers.arxiv_2202_05540.exists_subset_hull_eq_and_isMinimalConeGenSet`: minimal cone-generating
  sets and existence of a minimal generating subset of any finite generating set.
* `Papers.arxiv_2202_05540.isConeExtremePoint_of_isMinimalConeGenSet`,
  `Papers.arxiv_2202_05540.exists_pos_smul_mem_of_isConeExtremePoint_hull`,
  `Papers.arxiv_2202_05540.isMinimalConeGenSet_of_isConeExtremePoint`,
  `Papers.arxiv_2202_05540.exists_isMinimalConeGenSet_iff_hull_isConeExtremePoint_eq`: duality
  between minimal generating sets and extreme rays of salient cones.
* `Papers.arxiv_2202_05540.exists_pos_smul_mem_of_isMinimalConeGenSet`,
  `Papers.arxiv_2202_05540.exists_perm_pos_smul_of_hull_range_eq`: uniqueness of minimal generating
  sets up to positive scalar multiples, and permutation-scaling rigidity for linearly independent
  generating tuples.
* `Papers.arxiv_2202_05540.salient_isMinimalConeGenSet_isConeExtremePoint_of_hasUniqueConeDecomp`:
  unique conical decomposition implies salience, minimality, and extremity of all generators.

## Source correspondence

All items correspond to `identifiability.tex`, Section B (`\section{Cones}\label{sec:cones}`,
lines 690–879) of `arXiv:2202.05540v2`:

* `\label{def:coneandwedge}` (lines 704–706) — `Papers.arxiv_2202_05540.IsWedge`,
  `Papers.arxiv_2202_05540.IsSalientWedge`,
  `Papers.arxiv_2202_05540.exists_pointedCone_coe_eq_iff_isWedge`,
  `Papers.arxiv_2202_05540.isSalientWedge_coe_pointedCone_iff`.
* `\label{def:wedgeorconegeneratedbysetA}` and empty-set note (lines 708–714) —
  `PointedCone.hull`, `Papers.arxiv_2202_05540.mem_hull_iff_exists_fin_nonneg`,
  `Papers.arxiv_2202_05540.coe_hull_empty`.
* `\label{def:uniquedecompositionwedgeorcone}` (lines 716–721) —
  `Papers.arxiv_2202_05540.HasUniqueConeDecomp`,
  `Papers.arxiv_2202_05540.hasUniqueConeDecomp_iff_injective_sum`.
* Unlabelled lemma on non-unique decomposition at `0` (lines 723–741) —
  `Papers.arxiv_2202_05540.not_hasUniqueConeDecomp_zero_iff`.
* Unlabelled lemma on salience from unique decomposition of `0` (lines 743–759) —
  `Papers.arxiv_2202_05540.salient_hull_of_hasUniqueConeDecomp_zero`.
* `\label{lem:coneuniquedecompositionifandonlyifelementsarelinearlyindependent}` and salience
  remark (lines 763–779) — `Papers.arxiv_2202_05540.forall_hasUniqueConeDecomp_iff_linearIndepOn`,
  `Papers.arxiv_2202_05540.forall_unique_nonneg_sum_iff_linearIndependent`,
  `Papers.arxiv_2202_05540.salient_hull_of_forall_hasUniqueConeDecomp`.
* Unlabelled definition and remark on extreme points (lines 781–786) —
  `Papers.arxiv_2202_05540.IsConeExtremePoint`,
  `Papers.arxiv_2202_05540.isConeExtremePoint_iff_nonneg`,
  `Papers.arxiv_2202_05540.IsConeExtremePoint.smul`.
* Unlabelled definition and lemma on minimal generating sets of finite sets (lines 788–798) —
  `Papers.arxiv_2202_05540.IsMinimalConeGenSet`,
  `Papers.arxiv_2202_05540.exists_subset_hull_eq_and_isMinimalConeGenSet`.
* `\label{lem:aminimalsetthatgeneratesaconeconsistofonlyextremeelements}` (lines 800–842) —
  `Papers.arxiv_2202_05540.isConeExtremePoint_of_isMinimalConeGenSet`,
  `Papers.arxiv_2202_05540.exists_pos_smul_mem_of_isConeExtremePoint_hull`.
* `\label{lem:aconegeneratingsetofextremepointsisminimal}` (lines 845–853) —
  `Papers.arxiv_2202_05540.isMinimalConeGenSet_of_isConeExtremePoint`.
* `\label{cor:aconehasaminimalsetifandonlyifitisgeneratedbyitsextremeelements}` (lines 859–861) —
  `Papers.arxiv_2202_05540.exists_isMinimalConeGenSet_iff_hull_isConeExtremePoint_eq`.
* `\label{lem:uniquenessofminimalsetthatgeneratescone}` (lines 863–868) —
  `Papers.arxiv_2202_05540.exists_pos_smul_mem_of_isMinimalConeGenSet`,
  `Papers.arxiv_2202_05540.exists_perm_pos_smul_of_hull_range_eq`.
* `\label{lem:aconegeneratedbyAwithuniquedecompositionthenAisminimalandconsistofextremepoints}`
  (lines 870–875) —
  `Papers.arxiv_2202_05540.salient_isMinimalConeGenSet_isConeExtremePoint_of_hasUniqueConeDecomp`,
  `Papers.arxiv_2202_05540.isMinimalConeGenSet_of_forall_hasUniqueConeDecomp`,
  `Papers.arxiv_2202_05540.isConeExtremePoint_of_forall_hasUniqueConeDecomp`.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2202_05540

section Cones

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-! ### Wedges and Salient Wedges -/

/-- A subset `K` of a real vector space is a *wedge* if it contains `0` and is closed under
addition and nonnegative real scalar multiplication. -/
def IsWedge (K : Set V) : Prop :=
  (0 : V) ∈ K ∧ (∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → x + y ∈ K) ∧
    ∀ ⦃x⦄, x ∈ K → ∀ ⦃c : ℝ⦄, 0 ≤ c → c • x ∈ K

theorem isWedge_def (K : Set V) :
    IsWedge K = ((0 : V) ∈ K ∧ (∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → x + y ∈ K) ∧
      ∀ ⦃x⦄, x ∈ K → ∀ ⦃c : ℝ⦄, 0 ≤ c → c • x ∈ K) :=
  rfl

@[simp, grind =]
theorem isWedge_iff {K : Set V} :
    IsWedge K ↔ (0 : V) ∈ K ∧ (∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → x + y ∈ K) ∧
      ∀ ⦃x⦄, x ∈ K → ∀ ⦃c : ℝ⦄, 0 ≤ c → c • x ∈ K :=
  Iff.rfl

/-- Equivalent characterization of a wedge replacing `0 ∈ K` by `K.Nonempty`. -/
theorem isWedge_iff_nonempty {K : Set V} :
    IsWedge K ↔ K.Nonempty ∧ (∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → x + y ∈ K) ∧
      ∀ ⦃x⦄, x ∈ K → ∀ ⦃c : ℝ⦄, 0 ≤ c → c • x ∈ K := by
  refine ⟨fun ⟨h0, hadd, hsmul⟩ ↦ ⟨⟨0, h0⟩, hadd, hsmul⟩, fun ⟨⟨x, hx⟩, hadd, hsmul⟩ ↦ ?_⟩
  exact ⟨by simpa using hsmul hx le_rfl, hadd, hsmul⟩

/-- Every `PointedCone ℝ V` is a wedge when coerced to `Set V`. -/
theorem isWedge_coe_pointedCone (C : PointedCone ℝ V) : IsWedge (C : Set V) :=
  ⟨C.zero_mem, fun _ hx _ hy ↦ C.add_mem hx hy, fun _ hx _ hc ↦ C.smul_mem hc hx⟩

/-- A subset `K : Set V` is the underlying set of a `PointedCone ℝ V` if and only if it is a
wedge. -/
theorem exists_pointedCone_coe_eq_iff_isWedge {K : Set V} :
    (∃ C : PointedCone ℝ V, (C : Set V) = K) ↔ IsWedge K := by
  refine ⟨?_, fun ⟨h0, hadd, hsmul⟩ ↦ ?_⟩
  · rintro ⟨C, rfl⟩
    exact isWedge_coe_pointedCone C
  · refine ⟨PointedCone.ofConeComb K ⟨0, h0⟩
      (fun x hx y hy a ha b hb ↦ hadd (hsmul hx ha) (hsmul hy hb)), ?_⟩
    rfl

/-- A subset `K` of a real vector space is a *salient wedge* (called a *cone* in van Waaij's
terminology) if it is a wedge satisfying `K ∩ -K = {0}`. -/
def IsSalientWedge (K : Set V) : Prop :=
  IsWedge K ∧ K ∩ -K = {0}

theorem isSalientWedge_def (K : Set V) :
    IsSalientWedge K = (IsWedge K ∧ K ∩ -K = {0}) :=
  rfl

@[simp, grind =]
theorem isSalientWedge_iff {K : Set V} :
    IsSalientWedge K ↔ IsWedge K ∧ K ∩ -K = {0} :=
  Iff.rfl

/-- The carrier set of a pointed cone `C : PointedCone ℝ V` is a salient wedge if and only if `C`
is salient as a convex cone. -/
theorem isSalientWedge_coe_pointedCone_iff (C : PointedCone ℝ V) :
    IsSalientWedge (C : Set V) ↔ (C : ConvexCone ℝ V).Salient := by
  rw [isSalientWedge_iff, PointedCone.salient_iff_inter_neg_eq_singleton]
  exact and_iff_right (isWedge_coe_pointedCone C)

/-- A subset `K : Set V` is the carrier set of a salient `PointedCone ℝ V` if and only if it is a
salient wedge. -/
theorem exists_pointedCone_salient_coe_eq_iff_isSalientWedge {K : Set V} :
    (∃ C : PointedCone ℝ V, (C : ConvexCone ℝ V).Salient ∧ (C : Set V) = K) ↔
      IsSalientWedge K := by
  refine ⟨?_, fun ⟨hw, hsal⟩ ↦ ?_⟩
  · rintro ⟨C, hC, rfl⟩
    exact (isSalientWedge_coe_pointedCone_iff C).mpr hC
  · obtain ⟨C, rfl⟩ := exists_pointedCone_coe_eq_iff_isWedge.mpr hw
    exact ⟨C, (isSalientWedge_coe_pointedCone_iff C).mp ⟨hw, hsal⟩, rfl⟩

/-! ### Conical Hulls and Finite Nonnegative Combinations -/

/-- An element belongs to the wedge `PointedCone.hull ℝ A` generated by `A : Set V` if and only if
it is a finite nonnegative linear combination of elements of `A`. -/
theorem mem_hull_iff_exists_fin_nonneg {A : Set V} {x : V} :
    x ∈ PointedCone.hull ℝ A ↔
      ∃ (n : ℕ) (α : Fin n → ℝ) (g : Fin n → V),
        (∀ i, 0 ≤ α i) ∧ (∀ i, g i ∈ A) ∧ ∑ i, α i • g i = x := by
  rw [PointedCone.mem_hull_set]
  constructor
  · rintro ⟨c, hcA, hc0, rfl⟩
    let e : Fin c.support.card ≃ c.support := c.support.equivFin.symm
    refine ⟨c.support.card, fun i ↦ c (e i), fun i ↦ (e i : V),
      fun i ↦ hc0 (e i), fun i ↦ hcA (e i).2, ?_⟩
    rw [Finsupp.sum]
    exact (e.sum_comp (fun v : c.support ↦ c v • (v : V))).trans
      (Finset.sum_attach c.support (fun a ↦ c a • a))
  · rintro ⟨n, α, g, hα, hg, rfl⟩
    rw [← PointedCone.mem_hull_set]
    exact Submodule.sum_mem _ fun i _ ↦
      (PointedCone.hull ℝ A).smul_mem (hα i) (PointedCone.subset_hull (hg i))

/-- Membership in the conical hull of a finite-indexed family `q : ι → V` is equivalent to
being a nonnegative linear combination `∑ k, c k • q k`. -/
theorem mem_hull_range_iff_exists_nonneg {ι : Type*} [Fintype ι] {q : ι → V} {x : V} :
    x ∈ PointedCone.hull ℝ (Set.range q) ↔
      ∃ c : ι → ℝ, (∀ k, 0 ≤ c k) ∧ ∑ k, c k • q k = x := by
  rw [← Set.image_univ, PointedCone.mem_hull_image_iff_linearCombination]
  constructor
  · rintro ⟨c, -, hc0, rfl⟩
    refine ⟨c, hc0, ?_⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
  · rintro ⟨c, hc0, rfl⟩
    refine ⟨Finsupp.equivFunOnFinite.symm c, by simp, fun k ↦ hc0 k, ?_⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    rfl

/-- The wedge generated by the empty set is `{0}`. -/
theorem coe_hull_empty :
    ((PointedCone.hull ℝ (∅ : Set V) : PointedCone ℝ V) : Set V) = {0} := by
  simp

/-! ### Unique Conical Decomposition and Linear Independence -/

/-- An element `x : V` has a *unique conical decomposition* in terms of `A : Set V` if
`x ∈ PointedCone.hull ℝ A` and any two finitely supported nonnegative coefficient functions
supported in `A` that represent `x` are equal. -/
def HasUniqueConeDecomp (A : Set V) (x : V) : Prop :=
  x ∈ PointedCone.hull ℝ A ∧
    ∀ ⦃c₁ c₂ : V →₀ ℝ⦄, ↑c₁.support ⊆ A → ↑c₂.support ⊆ A →
      (∀ v, 0 ≤ c₁ v) → (∀ v, 0 ≤ c₂ v) →
      c₁.sum (fun v r ↦ r • v) = x → c₂.sum (fun v r ↦ r • v) = x → c₁ = c₂

theorem hasUniqueConeDecomp_def (A : Set V) (x : V) :
    HasUniqueConeDecomp A x =
      (x ∈ PointedCone.hull ℝ A ∧
        ∀ ⦃c₁ c₂ : V →₀ ℝ⦄, ↑c₁.support ⊆ A → ↑c₂.support ⊆ A →
          (∀ v, 0 ≤ c₁ v) → (∀ v, 0 ≤ c₂ v) →
          c₁.sum (fun v r ↦ r • v) = x → c₂.sum (fun v r ↦ r • v) = x → c₁ = c₂) :=
  rfl

@[simp, grind =]
theorem hasUniqueConeDecomp_iff {A : Set V} {x : V} :
    HasUniqueConeDecomp A x ↔
      x ∈ PointedCone.hull ℝ A ∧
        ∀ ⦃c₁ c₂ : V →₀ ℝ⦄, ↑c₁.support ⊆ A → ↑c₂.support ⊆ A →
          (∀ v, 0 ≤ c₁ v) → (∀ v, 0 ≤ c₂ v) →
          c₁.sum (fun v r ↦ r • v) = x → c₂.sum (fun v r ↦ r • v) = x → c₁ = c₂ :=
  Iff.rfl

/-- Equivalence between the `Finsupp` formulation of `HasUniqueConeDecomp` and uniqueness of
nonnegative coefficients along every finite tuple of pairwise distinct elements of `A`. -/
theorem hasUniqueConeDecomp_iff_injective_sum {A : Set V} {x : V} :
    HasUniqueConeDecomp A x ↔
      x ∈ PointedCone.hull ℝ A ∧
        ∀ (n : ℕ) (g : Fin n → V), Function.Injective g → (∀ i, g i ∈ A) →
          ∀ α β : Fin n → ℝ, (∀ i, 0 ≤ α i) → (∀ i, 0 ≤ β i) →
            ∑ i, α i • g i = x → ∑ i, β i • g i = x → α = β := by
  refine and_congr_right fun _ ↦ ⟨fun h n g hg hgA α β hα hβ hαx hβx ↦ ?_, fun h ↦ ?_⟩
  · classical
    let mkCoeff : (Fin n → ℝ) → (V →₀ ℝ) :=
      fun γ ↦ ∑ i : Fin n, Finsupp.single (g i) (γ i)
    have happly : ∀ (γ : Fin n → ℝ) (v : V),
        mkCoeff γ v = ∑ i : Fin n, Finsupp.single (g i) (γ i) v :=
      fun γ v ↦ map_sum (Finsupp.lapply v : (V →₀ ℝ) →ₗ[ℝ] ℝ) _ _
    have hsupp : ∀ γ : Fin n → ℝ, ↑(mkCoeff γ).support ⊆ A := by
      intro γ v hv
      rw [Finset.mem_coe, Finsupp.mem_support_iff, happly] at hv
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
      have hgi : g i = v := by
        by_contra hne
        exact hi (Finsupp.single_eq_of_ne (Ne.symm hne))
      exact hgi ▸ hgA i
    have hnonneg : ∀ (γ : Fin n → ℝ), (∀ i, 0 ≤ γ i) → ∀ v, 0 ≤ mkCoeff γ v := by
      intro γ hγ v
      rw [happly]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      rw [Finsupp.single_apply]
      split_ifs
      · exact hγ i
      · exact le_rfl
    have hsum : ∀ γ : Fin n → ℝ, (mkCoeff γ).sum (fun v r ↦ r • v) = ∑ i, γ i • g i := by
      intro γ
      change Finsupp.linearCombination ℝ (id : V → V) (mkCoeff γ) = ∑ i, γ i • g i
      simp [mkCoeff, map_sum]
    have hc : mkCoeff α = mkCoeff β := h (hsupp α) (hsupp β) (hnonneg α hα) (hnonneg β hβ)
      ((hsum α).trans hαx) ((hsum β).trans hβx)
    have heval : ∀ (γ : Fin n → ℝ) (i : Fin n), mkCoeff γ (g i) = γ i := by
      intro γ i
      rw [happly, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        exact Finsupp.single_eq_of_ne (hg.ne hji.symm)
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    ext i
    rw [← heval α i, ← heval β i, hc]
  · classical
    intro c₁ c₂ hc₁A hc₂A hc₁0 hc₂0 hc₁x hc₂x
    let S : Finset V := c₁.support ∪ c₂.support
    let e : Fin S.card ≃ S := S.equivFin.symm
    let g : Fin S.card → V := fun i ↦ (e i : V)
    have hg_inj : Function.Injective g := Subtype.val_injective.comp e.injective
    have hgA : ∀ i, g i ∈ A := by
      intro i
      rcases Finset.mem_union.mp (e i).2 with hi | hi
      · exact hc₁A hi
      · exact hc₂A hi
    have hsum_eq : ∀ (c : V →₀ ℝ), c.support ⊆ S →
        ∑ i, c (g i) • g i = c.sum (fun v r ↦ r • v) := by
      intro c hcS
      have h1 : ∑ i, c (g i) • g i = ∑ v ∈ S.attach, c v.1 • v.1 :=
        e.sum_comp (fun v : S ↦ c v.1 • v.1)
      rw [h1, Finset.sum_attach S (fun v ↦ c v • v),
        ← Finsupp.sum_of_support_subset c hcS (fun v r ↦ r • v) (by simp)]
    have hαβ : (fun i ↦ c₁ (g i)) = (fun i ↦ c₂ (g i)) :=
      h S.card g hg_inj hgA (fun i ↦ c₁ (g i)) (fun i ↦ c₂ (g i))
        (fun i ↦ hc₁0 (g i)) (fun i ↦ hc₂0 (g i))
        ((hsum_eq c₁ Finset.subset_union_left).trans hc₁x)
        ((hsum_eq c₂ Finset.subset_union_right).trans hc₂x)
    ext v
    by_cases hv : v ∈ S
    · have hv_eq : g (e.symm ⟨v, hv⟩) = v := by simp [g]
      simpa [hv_eq] using congr_fun hαβ (e.symm ⟨v, hv⟩)
    · simp only [S, Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hv
      rw [hv.1, hv.2]

/-- For an element `x` already in `PointedCone.hull ℝ A`, unique conical decomposition is
equivalent to uniqueness of nonnegative coefficients along every finite injective tuple in `A`. -/
theorem hasUniqueConeDecomp_iff_of_mem {A : Set V} {x : V} (hx : x ∈ PointedCone.hull ℝ A) :
    HasUniqueConeDecomp A x ↔
      ∀ (n : ℕ) (g : Fin n → V), Function.Injective g → (∀ i, g i ∈ A) →
        ∀ α β : Fin n → ℝ, (∀ i, 0 ≤ α i) → (∀ i, 0 ≤ β i) →
          ∑ i, α i • g i = x → ∑ i, β i • g i = x → α = β := by
  rw [hasUniqueConeDecomp_iff_injective_sum]
  exact and_iff_right hx

/-- `0` fails to have a unique conical decomposition in terms of `A` if and only if every element
of `PointedCone.hull ℝ A` fails to have a unique conical decomposition in terms of `A`. -/
theorem not_hasUniqueConeDecomp_zero_iff {A : Set V} :
    ¬ HasUniqueConeDecomp A 0 ↔
      ∀ x ∈ PointedCone.hull ℝ A, ¬ HasUniqueConeDecomp A x := by
  refine ⟨fun h0 x hx hx_uniq ↦ h0 ?_, fun h ↦ h 0 (zero_mem _)⟩
  refine ⟨zero_mem _, fun d₁ d₂ hd₁A hd₂A hd₁0 hd₂0 hd₁sum hd₂sum ↦ ?_⟩
  obtain ⟨c, hcA, hc0, rfl⟩ := PointedCone.mem_hull_set.mp hx
  have hsupp : ∀ {d : V →₀ ℝ}, ↑d.support ⊆ A → ↑(c + d).support ⊆ A := by
    classical
    intro d hdA v hv
    rcases Finset.mem_union.mp (Finsupp.support_add hv) with hv1 | hv2
    · exact hcA hv1
    · exact hdA hv2
  have hsum : ∀ {d : V →₀ ℝ}, d.sum (fun v r ↦ r • v) = 0 →
      (c + d).sum (fun v r ↦ r • v) = c.sum (fun v r ↦ r • v) := by
    intro d hd
    change Finsupp.linearCombination ℝ (id : V → V) (c + d) =
      Finsupp.linearCombination ℝ (id : V → V) c
    rw [map_add]
    change c.sum (fun v r ↦ r • v) + d.sum (fun v r ↦ r • v) = c.sum (fun v r ↦ r • v)
    rw [hd, add_zero]
  have hcd : c + d₁ = c + d₂ :=
    hx_uniq.2 (hsupp hd₁A) (hsupp hd₂A)
      (fun v ↦ add_nonneg (hc0 v) (hd₁0 v)) (fun v ↦ add_nonneg (hc0 v) (hd₂0 v))
      (hsum hd₁sum) (hsum hd₂sum)
  exact add_left_cancel hcd

/-- If `0` has a unique conical decomposition in terms of `A`, then `PointedCone.hull ℝ A` is
salient. -/
theorem salient_hull_of_hasUniqueConeDecomp_zero {A : Set V} (h0 : HasUniqueConeDecomp A 0) :
    (PointedCone.hull ℝ A : ConvexCone ℝ V).Salient := by
  intro x hx hx_ne hnx
  obtain ⟨c₁, hc₁A, hc₁0, hc₁x⟩ := PointedCone.mem_hull_set.mp hx
  obtain ⟨c₂, hc₂A, hc₂0, hc₂nx⟩ := PointedCone.mem_hull_set.mp hnx
  have hsupp : ↑(c₁ + c₂).support ⊆ A := by
    classical
    intro v hv
    rcases Finset.mem_union.mp (Finsupp.support_add hv) with hv1 | hv2
    · exact hc₁A hv1
    · exact hc₂A hv2
  have hsum : (c₁ + c₂).sum (fun v r ↦ r • v) = 0 := by
    change Finsupp.linearCombination ℝ (id : V → V) (c₁ + c₂) = 0
    rw [map_add]
    change c₁.sum (fun v r ↦ r • v) + c₂.sum (fun v r ↦ r • v) = 0
    rw [hc₁x, hc₂nx, add_neg_cancel]
  have hc12 : c₁ + c₂ = 0 := h0.2 hsupp (by simp)
    (fun v ↦ add_nonneg (hc₁0 v) (hc₂0 v)) (fun _ ↦ le_rfl) hsum Finsupp.sum_zero_index
  have hc1 : c₁ = 0 := by
    ext v
    have hv : c₁ v + c₂ v = 0 := DFunLike.congr_fun hc12 v
    exact ((add_eq_zero_iff_of_nonneg (hc₁0 v) (hc₂0 v)).mp hv).1
  exact hx_ne (hc₁x ▸ by simp [hc1])

/-- Every element of `PointedCone.hull ℝ (Set.range q)` has a unique nonnegative representation
along a finite family `q : ι → V` if and only if `q` is linearly independent over `ℝ`. -/
theorem forall_unique_nonneg_sum_iff_linearIndependent {ι : Type*} [Fintype ι] {q : ι → V} :
    (∀ x ∈ PointedCone.hull ℝ (Set.range q), ∀ c₁ c₂ : ι → ℝ,
      (∀ k, 0 ≤ c₁ k) → (∀ k, 0 ≤ c₂ k) →
        ∑ k, c₁ k • q k = x → ∑ k, c₂ k • q k = x → c₁ = c₂) ↔
      LinearIndependent ℝ q := by
  constructor
  · intro h
    rw [Fintype.linearIndependent_iffₛ]
    intro f g hfg k
    let c₁ : ι → ℝ := fun i ↦ f i - min (f i) (g i)
    let c₂ : ι → ℝ := fun i ↦ g i - min (f i) (g i)
    have hc₁ : ∀ i, 0 ≤ c₁ i := fun i ↦ sub_nonneg.mpr (min_le_left _ _)
    have hc₂ : ∀ i, 0 ≤ c₂ i := fun i ↦ sub_nonneg.mpr (min_le_right _ _)
    have hx : ∑ i, c₁ i • q i ∈ PointedCone.hull ℝ (Set.range q) :=
      Submodule.sum_mem _ fun i _ ↦
        (PointedCone.hull ℝ _).smul_mem (hc₁ i) (PointedCone.subset_hull ⟨i, rfl⟩)
    have heq : ∑ i, c₂ i • q i = ∑ i, c₁ i • q i := by
      simp_rw [c₁, c₂, sub_smul, Finset.sum_sub_distrib, hfg]
    have hck : c₁ k = c₂ k := congr_fun (h _ hx c₁ c₂ hc₁ hc₂ rfl heq) k
    dsimp only [c₁, c₂] at hck
    linarith
  · intro hq x _ c₁ c₂ _ _ h₁ h₂
    ext k
    exact Fintype.linearIndependent_iffₛ.mp hq c₁ c₂ (h₁.trans h₂.symm) k

/-- Every element of `PointedCone.hull ℝ A` has a unique conical decomposition in terms of `A`
if and only if `A` is linearly independent over `ℝ`. -/
theorem forall_hasUniqueConeDecomp_iff_linearIndepOn {A : Set V} :
    (∀ x ∈ PointedCone.hull ℝ A, HasUniqueConeDecomp A x) ↔ LinearIndepOn ℝ id A := by
  constructor
  · intro h
    rw [linearIndepOn_iff_linearIndepOn_finset]
    intro t htA
    rw [← linearIndependent_subtype_iff, ← forall_unique_nonneg_sum_iff_linearIndependent]
    intro x hxt c₁ c₂ hc₁ hc₂ hsum₁ hsum₂
    have hrange : Set.range (Subtype.val : t → V) = (t : Set V) := Subtype.range_coe
    have hxA : x ∈ PointedCone.hull ℝ A :=
      Submodule.span_mono (hrange.trans_subset htA) hxt
    let e : Fin t.card ≃ t := t.equivFin.symm
    let g : Fin t.card → V := fun i ↦ (e i : V)
    have hg_inj : Function.Injective g := Subtype.val_injective.comp e.injective
    have hgA : ∀ i, g i ∈ A := fun i ↦ htA (e i).2
    have hce : (c₁ ∘ e) = (c₂ ∘ e) :=
      (hasUniqueConeDecomp_iff_of_mem hxA).mp (h x hxA) t.card g hg_inj hgA
        (c₁ ∘ e) (c₂ ∘ e) (fun i ↦ hc₁ (e i)) (fun i ↦ hc₂ (e i))
        ((e.sum_comp (fun v : t ↦ c₁ v • (v : V))).trans hsum₁)
        ((e.sum_comp (fun v : t ↦ c₂ v • (v : V))).trans hsum₂)
    ext v
    simpa using congr_fun hce (e.symm v)
  · intro hli x hx
    rw [hasUniqueConeDecomp_iff_of_mem hx]
    intro n g hg hgA α β _ _ hαx hβx
    let g' : Fin n → A := fun i ↦ ⟨g i, hgA i⟩
    have hg'_inj : Function.Injective g' := fun i j hij ↦ hg (congrArg Subtype.val hij)
    have hli_g : LinearIndependent ℝ g := hli.linearIndependent.comp g' hg'_inj
    ext i
    exact Fintype.linearIndependent_iffₛ.mp hli_g α β (hαx.trans hβx.symm) i

/-- If every element of `PointedCone.hull ℝ A` has a unique conical decomposition in terms of `A`,
then `PointedCone.hull ℝ A` is salient. -/
theorem salient_hull_of_forall_hasUniqueConeDecomp {A : Set V}
    (h : ∀ x ∈ PointedCone.hull ℝ A, HasUniqueConeDecomp A x) :
    (PointedCone.hull ℝ A : ConvexCone ℝ V).Salient :=
  salient_hull_of_hasUniqueConeDecomp_zero (h 0 (zero_mem _))

/-! ### Extreme Points of Cones -/

/-- A vector `x` in a pointed cone `C : PointedCone ℝ V` is a *cone extreme point* if `x ∈ C`,
`x ≠ 0`, and every decomposition `x = y + z` with `y, z ∈ C \ {0}` satisfies `y = α • x` and
`z = β • x` for positive scalars `α, β > 0`. -/
def IsConeExtremePoint (C : PointedCone ℝ V) (x : V) : Prop :=
  x ∈ C ∧ x ≠ 0 ∧
    ∀ ⦃y z : V⦄, y ∈ C → y ≠ 0 → z ∈ C → z ≠ 0 → x = y + z →
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ y = α • x ∧ z = β • x

theorem isConeExtremePoint_def (C : PointedCone ℝ V) (x : V) :
    IsConeExtremePoint C x =
      (x ∈ C ∧ x ≠ 0 ∧
        ∀ ⦃y z : V⦄, y ∈ C → y ≠ 0 → z ∈ C → z ≠ 0 → x = y + z →
          ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ y = α • x ∧ z = β • x) :=
  rfl

@[simp, grind =]
theorem isConeExtremePoint_iff {C : PointedCone ℝ V} {x : V} :
    IsConeExtremePoint C x ↔
      x ∈ C ∧ x ≠ 0 ∧
        ∀ ⦃y z : V⦄, y ∈ C → y ≠ 0 → z ∈ C → z ≠ 0 → x = y + z →
          ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ y = α • x ∧ z = β • x :=
  Iff.rfl

/-- Characterization of cone extreme points allowing `y = 0` or `z = 0` with nonnegative scalars
`0 ≤ α, β`. -/
theorem isConeExtremePoint_iff_nonneg {C : PointedCone ℝ V} {x : V} :
    IsConeExtremePoint C x ↔
      x ∈ C ∧ x ≠ 0 ∧
        ∀ ⦃y z : V⦄, y ∈ C → z ∈ C → x = y + z →
          ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ y = α • x ∧ z = β • x := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h y z hy hz hxyz ↦ ?_, fun h ↦ ?_⟩
  · by_cases hy0 : y = 0
    · subst hy0
      exact ⟨0, 1, le_rfl, zero_le_one, (zero_smul ℝ x).symm, by simpa using hxyz.symm⟩
    · by_cases hz0 : z = 0
      · subst hz0
        exact ⟨1, 0, zero_le_one, le_rfl, by simpa using hxyz.symm, (zero_smul ℝ x).symm⟩
      · obtain ⟨α, β, hα, hβ, rfl, rfl⟩ := h hy hy0 hz hz0 hxyz
        exact ⟨α, β, hα.le, hβ.le, rfl, rfl⟩
  · intro y z hy hy0 hz hz0 hxyz
    obtain ⟨α, β, hα, hβ, hyx, hzx⟩ := h hy hz hxyz
    have hα_pos : 0 < α := lt_of_le_of_ne hα (by rintro rfl; rw [zero_smul] at hyx; exact hy0 hyx)
    have hβ_pos : 0 < β := lt_of_le_of_ne hβ (by rintro rfl; rw [zero_smul] at hzx; exact hz0 hzx)
    exact ⟨α, β, hα_pos, hβ_pos, hyx, hzx⟩

/-- Any pointed cone admitting an extreme point is salient. -/
theorem IsConeExtremePoint.salient {C : PointedCone ℝ V} {x : V}
    (hx : IsConeExtremePoint C x) : (C : ConvexCone ℝ V).Salient := by
  obtain ⟨hxC, hx0, hext⟩ := hx
  have hnx : -x ∉ C := by
    intro hnx
    have hyC : (2 : ℝ) • x ∈ C := C.smul_mem (by norm_num) hxC
    have hy0 : (2 : ℝ) • x ≠ 0 := smul_ne_zero two_ne_zero hx0
    have hsum : x = (2 : ℝ) • x + -x := by rw [two_smul, add_neg_cancel_right]
    obtain ⟨_, β, -, hβ, -, hzx⟩ := hext hyC hy0 hnx (neg_ne_zero.mpr hx0) hsum
    have hbx : (β + 1) • x = 0 := by rw [add_smul, one_smul, ← hzx, neg_add_cancel]
    exact hx0 ((smul_eq_zero.mp hbx).resolve_left (by linarith))
  intro w hw hw0 hnw
  by_cases hxw : x + w = 0
  · have hwx : w = -x := eq_neg_of_add_eq_zero_right hxw
    exact hnx (hwx ▸ hw)
  · obtain ⟨_, β, -, hβ, -, hzw⟩ :=
      hext (C.add_mem hxC hw) hxw hnw (neg_ne_zero.mpr hw0) (add_neg_cancel_right x w).symm
    have hnx_eq : -x = β⁻¹ • w := by
      have hw_eq : w = β • (-x) := by rw [smul_neg, ← hzw, neg_neg]
      rw [hw_eq, inv_smul_smul₀ hβ.ne']
    exact hnx (hnx_eq ▸ C.smul_mem (inv_nonneg.mpr hβ.le) hw)

private lemma isFaceOf_ray_of_salient_of_isConeExtremePoint {C : PointedCone ℝ V} {x : V}
    (hC : (C : ConvexCone ℝ V).Salient) (hx : IsConeExtremePoint C x) :
    (ℝ ∙₊ x).IsFaceOf C := by
  obtain ⟨hxC, -, hext⟩ := isConeExtremePoint_iff_nonneg.mp hx
  refine PointedCone.IsFaceOf.of_mem_of_add_mem_left
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxC)) fun {y z} hy hz hyz ↦ ?_
  obtain ⟨t, ht0, htx⟩ := PointedCone.mem_hull_singleton.mp hyz
  rcases ht0.eq_or_lt with rfl | ht
  · rw [zero_smul] at htx
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hzy : z = -y := eq_neg_of_add_eq_zero_right htx.symm
      exact (hC y hy hy0 (hzy ▸ hz)).elim
  · have hsum : x = t⁻¹ • y + t⁻¹ • z := by
      rw [← smul_add, ← htx, inv_smul_smul₀ ht.ne']
    obtain ⟨α, _, hα0, -, hy', -⟩ :=
      hext (C.smul_mem (inv_nonneg.mpr ht.le) hy) (C.smul_mem (inv_nonneg.mpr ht.le) hz) hsum
    refine PointedCone.mem_hull_singleton.mpr ⟨t * α, mul_nonneg ht.le hα0, ?_⟩
    rw [mul_smul, ← hy', smul_inv_smul₀ ht.ne']

/-- A vector `x` is a cone extreme point of `C : PointedCone ℝ V` if and only if `x ≠ 0` and the
ray `ℝ ∙₊ x` is a face of `C`. -/
theorem isConeExtremePoint_iff_ne_zero_and_isFaceOf {C : PointedCone ℝ V} {x : V} :
    IsConeExtremePoint C x ↔ x ≠ 0 ∧ (ℝ ∙₊ x).IsFaceOf C := by
  refine ⟨fun hx ↦ ⟨hx.2.1, isFaceOf_ray_of_salient_of_isConeExtremePoint hx.salient hx⟩, ?_⟩
  rintro ⟨hx0, hF⟩
  have hx_ray : x ∈ ℝ ∙₊ x := PointedCone.subset_hull rfl
  refine ⟨hF.le hx_ray, hx0, fun y z hy hy0 hz hz0 hxyz ↦ ?_⟩
  obtain ⟨hy_ray, hz_ray⟩ := (hF.add_mem_iff_mem hy hz).mp (hxyz ▸ hx_ray)
  obtain ⟨α, hα0, rfl⟩ := PointedCone.mem_hull_singleton.mp hy_ray
  obtain ⟨β, hβ0, rfl⟩ := PointedCone.mem_hull_singleton.mp hz_ray
  have hα : 0 < α := lt_of_le_of_ne hα0 (by rintro rfl; exact hy0 (zero_smul ℝ x))
  have hβ : 0 < β := lt_of_le_of_ne hβ0 (by rintro rfl; exact hz0 (zero_smul ℝ x))
  exact ⟨α, β, hα, hβ, rfl, rfl⟩

/-- Positive scalar multiples of a cone extreme point are cone extreme points. -/
theorem IsConeExtremePoint.smul {C : PointedCone ℝ V} {x : V} {α : ℝ}
    (hx : IsConeExtremePoint C x) (hα : 0 < α) :
    IsConeExtremePoint C (α • x) := by
  obtain ⟨hxC, hx0, hext⟩ := hx
  refine ⟨C.smul_mem hα.le hxC, smul_ne_zero hα.ne' hx0, fun y z hy hy0 hz hz0 hxyz ↦ ?_⟩
  have hαinv : 0 < α⁻¹ := inv_pos.mpr hα
  have hsum : x = α⁻¹ • y + α⁻¹ • z := by
    rw [← smul_add, ← hxyz, inv_smul_smul₀ hα.ne']
  obtain ⟨γ₁, γ₂, hγ₁, hγ₂, hy', hz'⟩ := hext (C.smul_mem hαinv.le hy)
    (smul_ne_zero hαinv.ne' hy0) (C.smul_mem hαinv.le hz) (smul_ne_zero hαinv.ne' hz0) hsum
  refine ⟨γ₁, γ₂, hγ₁, hγ₂, ?_, ?_⟩
  · rw [← smul_inv_smul₀ hα.ne' y, hy', smul_comm]
  · rw [← smul_inv_smul₀ hα.ne' z, hz', smul_comm]

/-- For `α > 0`, `α • x` is an extreme point of `C` if and only if `x` is an extreme point of
`C`. -/
theorem isConeExtremePoint_smul_iff {C : PointedCone ℝ V} {x : V} {α : ℝ} (hα : 0 < α) :
    IsConeExtremePoint C (α • x) ↔ IsConeExtremePoint C x :=
  ⟨fun h ↦ inv_smul_smul₀ hα.ne' x ▸ h.smul (inv_pos.mpr hα), fun h ↦ h.smul hα⟩

/-! ### Minimal Generating Sets and Extreme Rays -/

/-- A subset `A : Set V` is a *minimal cone-generating set* if removing any element of `A`
strictly shrinks the generated wedge `PointedCone.hull ℝ A`. -/
def IsMinimalConeGenSet (A : Set V) : Prop :=
  ∀ x ∈ A, PointedCone.hull ℝ (A \ {x}) ≠ PointedCone.hull ℝ A

theorem isMinimalConeGenSet_def (A : Set V) :
    IsMinimalConeGenSet A = ∀ x ∈ A, PointedCone.hull ℝ (A \ {x}) ≠ PointedCone.hull ℝ A :=
  rfl

@[simp, grind =]
theorem isMinimalConeGenSet_iff {A : Set V} :
    IsMinimalConeGenSet A ↔ ∀ x ∈ A, PointedCone.hull ℝ (A \ {x}) ≠ PointedCone.hull ℝ A :=
  Iff.rfl

/-- `A` is a minimal cone-generating set if and only if no element `x ∈ A` belongs to the wedge
generated by `A \ {x}`. -/
theorem isMinimalConeGenSet_iff_notMem_hull_diff {A : Set V} :
    IsMinimalConeGenSet A ↔ ∀ x ∈ A, x ∉ PointedCone.hull ℝ (A \ {x}) := by
  refine forall₂_congr fun x hx ↦ ⟨fun hne hx_mem ↦ hne ?_, fun hnot heq ↦ hnot ?_⟩
  · refine le_antisymm (Submodule.span_mono Set.sdiff_subset) (Submodule.span_le.mpr ?_)
    intro y hy
    rcases eq_or_ne y x with rfl | hyx
    · exact hx_mem
    · exact PointedCone.subset_hull ⟨hy, hyx⟩
  · exact heq.symm ▸ PointedCone.subset_hull hx

/-- Every finite subset `A : Set V` admits a subset `B ⊆ A` that generates the same wedge and is
minimal. -/
theorem exists_subset_hull_eq_and_isMinimalConeGenSet {A : Set V} (hA : A.Finite) :
    ∃ B ⊆ A, PointedCone.hull ℝ B = PointedCone.hull ℝ A ∧ IsMinimalConeGenSet B := by
  classical
  let s : Finset V := hA.toFinset
  have hsA : (s : Set V) = A := hA.coe_toFinset
  have hex : ∃ n, ∃ t ⊆ s, t.card = n ∧
      PointedCone.hull ℝ (t : Set V) = PointedCone.hull ℝ A :=
    ⟨s.card, s, Finset.Subset.refl s, rfl, by rw [hsA]⟩
  obtain ⟨t, hts, hcard, hhull⟩ := Nat.find_spec hex
  refine ⟨(t : Set V), (Finset.coe_subset.mpr hts).trans_eq hsA, hhull, fun x hx heq ↦ ?_⟩
  have hxt : x ∈ t := Finset.mem_coe.mp hx
  have herase_coe : ((t.erase x : Finset V) : Set V) = (t : Set V) \ {x} :=
    Finset.coe_erase x t
  exact Nat.find_min hex (hcard ▸ Finset.card_erase_lt_of_mem hxt)
    ⟨t.erase x, (Finset.erase_subset x t).trans hts, rfl, by rw [herase_coe, heq, hhull]⟩

/-- If `A` is a minimal generating set of a salient cone `PointedCone.hull ℝ A`, then every
element of `A` is an extreme point of `PointedCone.hull ℝ A`. -/
theorem isConeExtremePoint_of_isMinimalConeGenSet {A : Set V} {x : V}
    (hmin : IsMinimalConeGenSet A)
    (hsal : (PointedCone.hull ℝ A : ConvexCone ℝ V).Salient)
    (hx : x ∈ A) :
    IsConeExtremePoint (PointedCone.hull ℝ A) x := by
  have hx_not : x ∉ PointedCone.hull ℝ (A \ {x}) :=
    isMinimalConeGenSet_iff_notMem_hull_diff.mp hmin x hx
  have hx0 : x ≠ 0 := by rintro rfl; exact hx_not (zero_mem _)
  exact isConeExtremePoint_iff_ne_zero_and_isFaceOf.mpr
    ⟨hx0, PointedCone.hull_singleton_isFaceOf_of_notMem_hull hsal rfl hx hx_not⟩

private lemma exists_pos_smul_mem_of_ray_isFaceOf_hull {A : Set V} {x : V}
    (hx0 : x ≠ 0) (hF : (ℝ ∙₊ x).IsFaceOf (PointedCone.hull ℝ A)) :
    ∃ α : ℝ, 0 < α ∧ α • x ∈ A := by
  have heq : (ℝ ∙₊ x) = PointedCone.hull ℝ (A ∩ (ℝ ∙₊ x : Set V)) :=
    hF.eq_hull_inter_of_eq_hull rfl
  have hex : ∃ y ∈ A ∩ (ℝ ∙₊ x : Set V), y ≠ 0 := by
    by_contra! hzero
    have hbot : PointedCone.hull ℝ (A ∩ (ℝ ∙₊ x : Set V)) ≤ ⊥ :=
      Submodule.span_le.mpr fun y hy ↦ by simp [hzero y hy]
    have hx_bot : x ∈ (⊥ : PointedCone ℝ V) := hbot (heq ▸ PointedCone.subset_hull rfl)
    exact hx0 (by simpa using hx_bot)
  obtain ⟨y, ⟨hyA, hy_ray⟩, hy0⟩ := hex
  obtain ⟨α, hα0, rfl⟩ := PointedCone.mem_hull_singleton.mp hy_ray
  exact ⟨α, lt_of_le_of_ne hα0 (by rintro rfl; exact hy0 (zero_smul ℝ x)), hyA⟩

/-- Every extreme point `x` of `PointedCone.hull ℝ A` has a positive scalar multiple `α • x ∈ A`. -/
theorem exists_pos_smul_mem_of_isConeExtremePoint_hull {A : Set V} {x : V}
    (hx : IsConeExtremePoint (PointedCone.hull ℝ A) x) :
    ∃ α : ℝ, 0 < α ∧ α • x ∈ A := by
  obtain ⟨hx0, hF⟩ := isConeExtremePoint_iff_ne_zero_and_isFaceOf.mp hx
  exact exists_pos_smul_mem_of_ray_isFaceOf_hull hx0 hF

/-- If `K` is a salient cone generated by a set `A` of extreme points of `K` no two distinct
elements of which are positive scalar multiples of one another, then `A` is minimal. -/
theorem isMinimalConeGenSet_of_isConeExtremePoint {K : PointedCone ℝ V} {A : Set V}
    (hK : (K : ConvexCone ℝ V).Salient)
    (hext : ∀ x ∈ A, IsConeExtremePoint K x)
    (hray : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ α : ℝ, 0 < α → x ≠ α • y)
    (hhull : PointedCone.hull ℝ A = K) :
    IsMinimalConeGenSet A := by
  intro x hx heq
  have hxK : IsConeExtremePoint K x := hext x hx
  have hF : (ℝ ∙₊ x).IsFaceOf (PointedCone.hull ℝ (A \ {x})) := by
    rw [heq, hhull]
    exact isFaceOf_ray_of_salient_of_isConeExtremePoint hK hxK
  obtain ⟨α, hα, hαx⟩ := exists_pos_smul_mem_of_ray_isFaceOf_hull hxK.2.1 hF
  have hyA : α • x ∈ A := hαx.1
  have hy_ne : α • x ≠ x := hαx.2
  exact hray x hx (α • x) hyA hy_ne.symm α⁻¹ (inv_pos.mpr hα) (inv_smul_smul₀ hα.ne' x).symm

/-- A salient cone `K : PointedCone ℝ V` admits a minimal generating set if and only if `K` is
generated by its set of extreme points. -/
theorem exists_isMinimalConeGenSet_iff_hull_isConeExtremePoint_eq {K : PointedCone ℝ V}
    (hK : (K : ConvexCone ℝ V).Salient) :
    (∃ A : Set V, PointedCone.hull ℝ A = K ∧ IsMinimalConeGenSet A) ↔
      PointedCone.hull ℝ {x | IsConeExtremePoint K x} = K := by
  constructor
  · rintro ⟨A, rfl, hmin⟩
    refine le_antisymm (Submodule.span_le.mpr fun _ hx ↦ hx.1) ?_
    exact Submodule.span_mono fun x hx ↦ isConeExtremePoint_of_isMinimalConeGenSet hmin hK hx
  · intro hExt
    let E : Set V := {x | IsConeExtremePoint K x}
    let s : Setoid E :=
      { r := fun x y ↦ ∃ α : ℝ, 0 < α ∧ (x : V) = α • (y : V)
        iseqv :=
          { refl := fun x ↦ ⟨1, zero_lt_one, (one_smul ℝ x.1).symm⟩
            symm := fun ⟨α, hα, hxy⟩ ↦ ⟨α⁻¹, inv_pos.mpr hα, by rw [hxy, inv_smul_smul₀ hα.ne']⟩
            trans := fun ⟨α, hα, hxy⟩ ⟨β, hβ, hyz⟩ ↦
              ⟨α * β, mul_pos hα hβ, by rw [hxy, hyz, mul_smul]⟩ } }
    let outV : Quotient s → V := fun q ↦ (@Quotient.out E s q : V)
    let A : Set V := Set.range outV
    have hAE : A ⊆ E := by
      rintro _ ⟨q, rfl⟩
      exact (@Quotient.out E s q).2
    have hhullA : PointedCone.hull ℝ A = K := by
      refine le_antisymm (Submodule.span_le.mpr fun x hx ↦ (hAE hx).1) ?_
      rw [← hExt]
      refine Submodule.span_le.mpr fun x hx ↦ ?_
      let e : E := ⟨x, hx⟩
      have hrel : s.r e (@Quotient.out E s (Quotient.mk s e)) :=
        s.symm (Quotient.exact (@Quotient.out_eq E s (Quotient.mk s e)))
      obtain ⟨α, hα, hxeq⟩ := hrel
      rw [show x = (e : V) from rfl, hxeq]
      exact (PointedCone.hull ℝ A).smul_mem hα.le
        (PointedCone.subset_hull ⟨Quotient.mk s e, rfl⟩)
    refine ⟨A, hhullA, isMinimalConeGenSet_of_isConeExtremePoint hK (fun x hx ↦ hAE hx)
      (fun x hx y hy hxy α hα hxeq ↦ ?_) hhullA⟩
    obtain ⟨q₁, rfl⟩ := hx
    obtain ⟨q₂, rfl⟩ := hy
    have hrel : s.r (@Quotient.out E s q₁) (@Quotient.out E s q₂) := ⟨α, hα, hxeq⟩
    have hq : q₁ = q₂ := by
      rw [← @Quotient.out_eq E s q₁, ← @Quotient.out_eq E s q₂]
      exact Quotient.sound hrel
    exact hxy (congrArg outV hq)

/-- If `A` and `B` are two minimal generating sets of the same salient cone `K`, then every
element of `A` has a positive scalar multiple in `B` and vice versa. -/
theorem exists_pos_smul_mem_of_isMinimalConeGenSet {K : PointedCone ℝ V} {A B : Set V}
    (hK : (K : ConvexCone ℝ V).Salient)
    (hA : PointedCone.hull ℝ A = K) (hB : PointedCone.hull ℝ B = K)
    (hminA : IsMinimalConeGenSet A) (hminB : IsMinimalConeGenSet B) :
    (∀ x ∈ A, ∃ α : ℝ, 0 < α ∧ α • x ∈ B) ∧
      (∀ y ∈ B, ∃ β : ℝ, 0 < β ∧ β • y ∈ A) := by
  have hhalf : ∀ {S T : Set V}, PointedCone.hull ℝ S = K → PointedCone.hull ℝ T = K →
      IsMinimalConeGenSet S → ∀ x ∈ S, ∃ α : ℝ, 0 < α ∧ α • x ∈ T := by
    intro S T hS hT hminS x hx
    have hext : IsConeExtremePoint (PointedCone.hull ℝ T) x := by
      rw [hT, ← hS]
      exact isConeExtremePoint_of_isMinimalConeGenSet hminS (hS.symm ▸ hK) hx
    exact exists_pos_smul_mem_of_isConeExtremePoint_hull hext
  exact ⟨hhalf hA hB hminA, hhalf hB hA hminB⟩

/-- If every element of `PointedCone.hull ℝ A` has a unique conical decomposition in terms of `A`,
then `A` is a minimal cone-generating set. -/
theorem isMinimalConeGenSet_of_forall_hasUniqueConeDecomp {A : Set V}
    (h : ∀ x ∈ PointedCone.hull ℝ A, HasUniqueConeDecomp A x) :
    IsMinimalConeGenSet A := by
  rw [isMinimalConeGenSet_iff_notMem_hull_diff]
  intro x hx hx_mem
  obtain ⟨c₁, hc₁, hc₁0, hc₁x⟩ := PointedCone.mem_hull_set.mp hx_mem
  have hc₁_zero : c₁ x = 0 := by
    by_contra hne
    exact (hc₁ (Finsupp.mem_support_iff.mpr hne)).2 rfl
  let c₂ : V →₀ ℝ := Finsupp.single x 1
  have hc₂A : ↑c₂.support ⊆ A := by
    intro v hv
    rw [Finset.mem_coe] at hv
    exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hv)) ▸ hx
  have hc₂0 : ∀ v, 0 ≤ c₂ v := by
    classical
    intro v
    simp only [c₂, Finsupp.single_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  have hc₂x : c₂.sum (fun v r ↦ r • v) = x := by
    simp [c₂]
  have hc12 : c₁ = c₂ :=
    (h x (PointedCone.subset_hull hx)).2 (hc₁.trans Set.sdiff_subset) hc₂A hc₁0 hc₂0 hc₁x hc₂x
  have h01 : (0 : ℝ) = 1 := by
    simpa [c₂, hc₁_zero] using DFunLike.congr_fun hc12 x
  exact zero_ne_one h01

/-- If every element of `PointedCone.hull ℝ A` has a unique conical decomposition in terms of `A`,
then every element of `A` is a cone extreme point of `PointedCone.hull ℝ A`. -/
theorem isConeExtremePoint_of_forall_hasUniqueConeDecomp {A : Set V} {x : V}
    (h : ∀ x ∈ PointedCone.hull ℝ A, HasUniqueConeDecomp A x) (hx : x ∈ A) :
    IsConeExtremePoint (PointedCone.hull ℝ A) x :=
  isConeExtremePoint_of_isMinimalConeGenSet (isMinimalConeGenSet_of_forall_hasUniqueConeDecomp h)
    (salient_hull_of_forall_hasUniqueConeDecomp h) hx

/-- If every element of `PointedCone.hull ℝ A` has a unique conical decomposition in terms of `A`,
then `PointedCone.hull ℝ A` is salient, `A` is minimal, and every element of `A` is an extreme
point of `PointedCone.hull ℝ A`. -/
theorem salient_isMinimalConeGenSet_isConeExtremePoint_of_hasUniqueConeDecomp {A : Set V}
    (h : ∀ x ∈ PointedCone.hull ℝ A, HasUniqueConeDecomp A x) :
    (PointedCone.hull ℝ A : ConvexCone ℝ V).Salient ∧
      IsMinimalConeGenSet A ∧
      ∀ x ∈ A, IsConeExtremePoint (PointedCone.hull ℝ A) x :=
  ⟨salient_hull_of_forall_hasUniqueConeDecomp h,
    isMinimalConeGenSet_of_forall_hasUniqueConeDecomp h,
    fun _ hx ↦ isConeExtremePoint_of_forall_hasUniqueConeDecomp h hx⟩

private lemma eq_of_linearIndependent_smul_eq {n : ℕ} {q : Fin n → V}
    (hq : LinearIndependent ℝ q) {i j : Fin n} {c : ℝ} (heq : q i = c • q j) : i = j := by
  by_contra hij
  have hlin : ∑ k, (if k = i then (1 : ℝ) else 0) • q k =
      ∑ k, (if k = j then c else 0) • q k := by
    simp [heq]
  have h10 : (if i = i then (1 : ℝ) else 0) = (if i = j then c else 0) :=
    Fintype.linearIndependent_iffₛ.mp hq _ _ hlin i
  simp [hij] at h10

/-- If two finite linearly independent families `q₁ : Fin K₁ → V` and `q₂ : Fin K₂ → V` generate
the same pointed cone, then `K₁ = K₂` and `q₂` equals `q₁` up to a permutation of indices and
pointwise positive scalar factors. -/
theorem exists_perm_pos_smul_of_hull_range_eq {K₁ K₂ : ℕ} {q₁ : Fin K₁ → V} {q₂ : Fin K₂ → V}
    (hq₁ : LinearIndependent ℝ q₁) (hq₂ : LinearIndependent ℝ q₂)
    (hhull : PointedCone.hull ℝ (Set.range q₁) = PointedCone.hull ℝ (Set.range q₂)) :
    ∃ (hK : K₁ = K₂) (π : Equiv.Perm (Fin K₁)) (ε : Fin K₁ → ℝ),
      (∀ k, 0 < ε k) ∧ ∀ k, q₂ (k.cast hK) = ε k • q₁ (π k) := by
  have hli₁ : LinearIndepOn ℝ id (Set.range q₁) :=
    linearIndependent_subtype_iff.mp
      ((linearIndependent_equiv' (Equiv.ofInjective q₁ hq₁.injective) rfl).mp hq₁)
  have hli₂ : LinearIndepOn ℝ id (Set.range q₂) :=
    linearIndependent_subtype_iff.mp
      ((linearIndependent_equiv' (Equiv.ofInjective q₂ hq₂.injective) rfl).mp hq₂)
  have hmin₁ : IsMinimalConeGenSet (Set.range q₁) :=
    isMinimalConeGenSet_of_forall_hasUniqueConeDecomp
      (forall_hasUniqueConeDecomp_iff_linearIndepOn.mpr hli₁)
  have hmin₂ : IsMinimalConeGenSet (Set.range q₂) :=
    isMinimalConeGenSet_of_forall_hasUniqueConeDecomp
      (forall_hasUniqueConeDecomp_iff_linearIndepOn.mpr hli₂)
  have hsal : (PointedCone.hull ℝ (Set.range q₁) : ConvexCone ℝ V).Salient :=
    PointedCone.salient_hull_range hq₁
  obtain ⟨h12, h21⟩ := exists_pos_smul_mem_of_isMinimalConeGenSet hsal rfl hhull.symm hmin₁ hmin₂
  have hex₂ : ∀ k₂ : Fin K₂, ∃ (i₁ : Fin K₁) (c : ℝ), 0 < c ∧ q₂ k₂ = c • q₁ i₁ := by
    intro k₂
    obtain ⟨β, hβ, i₁, hi₁⟩ := h21 (q₂ k₂) ⟨k₂, rfl⟩
    exact ⟨i₁, β⁻¹, inv_pos.mpr hβ, by rw [hi₁, inv_smul_smul₀ hβ.ne']⟩
  have hex₁ : ∀ k₁ : Fin K₁, ∃ (i₂ : Fin K₂) (c : ℝ), 0 < c ∧ q₁ k₁ = c • q₂ i₂ := by
    intro k₁
    obtain ⟨α, hα, i₂, hi₂⟩ := h12 (q₁ k₁) ⟨k₁, rfl⟩
    exact ⟨i₂, α⁻¹, inv_pos.mpr hα, by rw [hi₂, inv_smul_smul₀ hα.ne']⟩
  choose f ε₂ hε₂_pos hq₂_eq using hex₂
  choose g η₁ _ hq₁_eq using hex₁
  have hfg : ∀ k₁ : Fin K₁, f (g k₁) = k₁ := by
    intro k₁
    refine (eq_of_linearIndependent_smul_eq hq₁ (c := η₁ k₁ * ε₂ (g k₁)) ?_).symm
    rw [hq₁_eq k₁, hq₂_eq (g k₁), mul_smul]
  have hgf : ∀ k₂ : Fin K₂, g (f k₂) = k₂ := by
    intro k₂
    refine (eq_of_linearIndependent_smul_eq hq₂ (c := ε₂ k₂ * η₁ (f k₂)) ?_).symm
    rw [hq₂_eq k₂, hq₁_eq (f k₂), mul_smul]
  let e : Fin K₁ ≃ Fin K₂ :=
    { toFun := g
      invFun := f
      left_inv := hfg
      right_inv := hgf }
  have hK : K₁ = K₂ := by simpa using Fintype.card_congr e
  refine ⟨hK, (finCongr hK).trans e.symm, fun k ↦ ε₂ (k.cast hK), fun k ↦ hε₂_pos (k.cast hK),
    fun k ↦ hq₂_eq (k.cast hK)⟩

end Cones

end Papers.arxiv_2202_05540
