module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, Peter Pal Pach, "On sumsets of
   nonbases of maximum size", arXiv:2211.13678, https://arxiv.org/abs/2211.13678, DOI:
   https://doi.org/10.1016/j.ejc.2023.103835. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Papers.arxiv_2211_13678.CriticalNumbers
import Mathlib.Algebra.BigOperators.Fin

/-!
# Subgroup Geometry, Pierced Lines, and the $\mathbb{Z}_7^2$ Base Step

Linear-algebraic subgroup infrastructure for $\mathbb{Z}_7^r$ (`Fin r → ZMod 7`), the pierced-line
subgroup-intersection formula, and the $r = 2$ affine-plane base step for Béla Bajnok and Péter Pál
Pach, *On sumsets of nonbases of maximum size* (`arXiv:2211.13678`).

## Main declarations

- `Papers.arxiv_2211_13678.addSubgroupEquivSubmoduleZMod7`,
  `Papers.arxiv_2211_13678.card_addSubgroup_zmod_seven_pow`,
  `Papers.arxiv_2211_13678.nonempty_addEquiv_fin_zmod_seven_of_card`,
  `Papers.arxiv_2211_13678.card_order_seven_subgroups_zmod_seven_pow`,
  `Papers.arxiv_2211_13678.card_index_seven_subgroups_zmod_seven_pow`: `ZMod 7`-submodule
  correspondence, subgroup cardinalities, coordinate isomorphisms, and subgroup counts.
- `Papers.arxiv_2211_13678.zero_notMem_of_zero_notMem_three_nsmul`,
  `Papers.arxiv_2211_13678.card_filter_mem_addSubgroup_le`,
  `Papers.arxiv_2211_13678.card_filter_mem_addSubgroup_eq`: pierced-line intersection formula
  `#(A ∩ H) = (Nat.card H - 1) / 3`.
- `Papers.arxiv_2211_13678.exists_hyperplane_decomp_fin_two`: $r = 2$ hyperplane decomposition.

## Source correspondence

- Section 4 (`arXiv:2211.13678`, lines 630–662): Theorem 4.5, $r \le 2$ steps.

## Formalization Notes

None.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2211_13678

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. `AddSubgroup` ↔ `Submodule (ZMod 7)` Correspondence and Subgroup Counts -/

/-- Every additive subgroup of a `ZMod 7`-module is closed under `ZMod 7`-scalar multiplication,
giving an order isomorphism `AddSubgroup V ≃o Submodule (ZMod 7) V`. -/
def addSubgroupEquivSubmoduleZMod7 {V : Type*} [AddCommGroup V] [Module (ZMod 7) V] :
    AddSubgroup V ≃o Submodule (ZMod 7) V := AddSubgroup.toZModSubmodule 7

/-- Definitional unfolding of `addSubgroupEquivSubmoduleZMod7`. -/
theorem addSubgroupEquivSubmoduleZMod7_def {V : Type*} [AddCommGroup V] [Module (ZMod 7) V] :
    addSubgroupEquivSubmoduleZMod7 (V := V) = AddSubgroup.toZModSubmodule 7 := by
  rw [addSubgroupEquivSubmoduleZMod7]

@[simp] theorem mem_addSubgroupEquivSubmoduleZMod7 {V : Type*} [AddCommGroup V] [Module (ZMod 7) V]
    {H : AddSubgroup V} {x : V} : x ∈ addSubgroupEquivSubmoduleZMod7 H ↔ x ∈ H := by
  rw [addSubgroupEquivSubmoduleZMod7, AddSubgroup.mem_toZModSubmodule]

@[simp] theorem addSubgroupEquivSubmoduleZMod7_symm_apply {V : Type*} [AddCommGroup V]
    [Module (ZMod 7) V] (W : Submodule (ZMod 7) V) :
    addSubgroupEquivSubmoduleZMod7.symm W = W.toAddSubgroup := by
  rw [addSubgroupEquivSubmoduleZMod7]; exact congrFun (AddSubgroup.toZModSubmodule_symm 7) W

@[simp] theorem toAddSubgroup_addSubgroupEquivSubmoduleZMod7 {V : Type*} [AddCommGroup V]
    [Module (ZMod 7) V] (H : AddSubgroup V) :
    (addSubgroupEquivSubmoduleZMod7 H).toAddSubgroup = H := by
  rw [addSubgroupEquivSubmoduleZMod7, AddSubgroup.toZModSubmodule_toAddSubgroup]

@[simp] theorem addSubgroupEquivSubmoduleZMod7_toAddSubgroup {V : Type*} [AddCommGroup V]
    [Module (ZMod 7) V] (W : Submodule (ZMod 7) V) :
    addSubgroupEquivSubmoduleZMod7 W.toAddSubgroup = W := by
  rw [← addSubgroupEquivSubmoduleZMod7_symm_apply, OrderIso.apply_symm_apply]

/-- An additive subgroup `H` and its corresponding `ZMod 7`-submodule are additively isomorphic. -/
def addEquivSubmoduleZMod7 {V : Type*} [AddCommGroup V] [Module (ZMod 7) V] (H : AddSubgroup V) :
    H ≃+ addSubgroupEquivSubmoduleZMod7 H :=
  { toFun := fun x ↦ ⟨x.1, mem_addSubgroupEquivSubmoduleZMod7.mpr x.2⟩
    invFun := fun y ↦ ⟨y.1, mem_addSubgroupEquivSubmoduleZMod7.mp y.2⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

/-- Every additive subgroup `H` of `Fin r → ZMod 7` has cardinality
`7 ^ Module.finrank (ZMod 7) (addSubgroupEquivSubmoduleZMod7 H)`. -/
theorem card_addSubgroup_zmod_seven_pow {r : ℕ} (H : AddSubgroup (Fin r → ZMod 7)) :
    Nat.card H = 7 ^ Module.finrank (ZMod 7) (addSubgroupEquivSubmoduleZMod7 H) := by
  rw [Nat.card_congr (addEquivSubmoduleZMod7 H).toEquiv,
    Module.natCard_eq_pow_finrank (K := ZMod 7), Nat.card_eq_fintype_card, ZMod.card]

private lemma natCard_top_zmod_seven_pow (r : ℕ) :
    Nat.card (⊤ : AddSubgroup (Fin r → ZMod 7)) = 7 ^ r := by
  rw [card_addSubgroup_zmod_seven_pow, OrderIso.map_top, finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- If an additive subgroup `H` of `Fin r → ZMod 7` has cardinality `7 ^ k`, then its
`ZMod 7`-finrank is `k` and `H` is additively isomorphic to `Fin k → ZMod 7`. -/
theorem nonempty_addEquiv_fin_zmod_seven_of_card {r : ℕ} {H : AddSubgroup (Fin r → ZMod 7)}
    {k : ℕ} (hcard : Nat.card H = 7 ^ k) :
    Module.finrank (ZMod 7) (addSubgroupEquivSubmoduleZMod7 H) = k ∧
      Nonempty (H ≃+ (Fin k → ZMod 7)) := by
  have hpow : 7 ^ Module.finrank (ZMod 7) (addSubgroupEquivSubmoduleZMod7 H) = 7 ^ k := by
    rw [← card_addSubgroup_zmod_seven_pow, hcard]
  have hfin := Nat.pow_right_injective (by decide : 2 ≤ 7) hpow
  let b := Module.finBasisOfFinrankEq (ZMod 7) (addSubgroupEquivSubmoduleZMod7 H) hfin
  exact ⟨hfin, ⟨(addEquivSubmoduleZMod7 H).trans b.equivFun.toAddEquiv⟩⟩

private def lineOf {r : ℕ} (v : Fin r → ZMod 7) : AddSubgroup (Fin r → ZMod 7) :=
  (ZMod 7 ∙ v).toAddSubgroup

private lemma mem_lineOf_self {r : ℕ} (v : Fin r → ZMod 7) : v ∈ lineOf v :=
  Submodule.mem_span_singleton_self v

private lemma card_lineOf {r : ℕ} {v : Fin r → ZMod 7} (hv : v ≠ 0) :
    Nat.card (lineOf v) = 7 := by
  rw [card_addSubgroup_zmod_seven_pow, lineOf, addSubgroupEquivSubmoduleZMod7_toAddSubgroup,
    finrank_span_singleton hv, pow_one]

private lemma lineOf_le_iff {r : ℕ} {v : Fin r → ZMod 7} {K : AddSubgroup (Fin r → ZMod 7)} :
    lineOf v ≤ K ↔ v ∈ K := by
  refine ⟨fun h ↦ h (mem_lineOf_self v), fun hv x hx ↦ ?_⟩
  rw [← mem_addSubgroupEquivSubmoduleZMod7] at hv ⊢
  exact ((Submodule.span_singleton_le_iff_mem v _).mpr hv) hx

private lemma lineOf_eq_of_mem {r : ℕ} {v : Fin r → ZMod 7} (hv : v ≠ 0)
    {L : AddSubgroup (Fin r → ZMod 7)} (hL : Nat.card L = 7) (hvL : v ∈ L) :
    lineOf v = L := by
  have hfinL := (nonempty_addEquiv_fin_zmod_seven_of_card (k := 1) (by simpa using hL)).1
  have hle : ZMod 7 ∙ v ≤ addSubgroupEquivSubmoduleZMod7 L := by
    rwa [Submodule.span_singleton_le_iff_mem, mem_addSubgroupEquivSubmoduleZMod7]
  have heq := Submodule.eq_of_le_of_finrank_eq hle ((finrank_span_singleton hv).trans hfinL.symm)
  exact addSubgroupEquivSubmoduleZMod7.injective (by simpa [lineOf] using heq)

private noncomputable def linesIn {r : ℕ} (K : AddSubgroup (Fin r → ZMod 7)) :
    Finset (AddSubgroup (Fin r → ZMod 7)) :=
  @Finset.filter _ (fun L : AddSubgroup (Fin r → ZMod 7) ↦ Nat.card L = 7 ∧ L ≤ K)
    (Classical.decPred _) Finset.univ

private lemma mem_linesIn_iff {r : ℕ} {K L : AddSubgroup (Fin r → ZMod 7)} :
    L ∈ linesIn K ↔ Nat.card L = 7 ∧ L ≤ K := by simp [linesIn]

private lemma card_filter_mem_univ_eq_natCard {G : Type*} [AddCommGroup G] [Fintype G]
    (K : AddSubgroup G) :
    #(@Finset.filter _ (· ∈ K) (Classical.decPred _) Finset.univ) = Nat.card K := by
  classical
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.card_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
  rintro ⟨x, hx⟩ _; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, rfl⟩

private lemma card_linesIn_mul_six {r : ℕ} (K : AddSubgroup (Fin r → ZMod 7)) :
    #(linesIn K) * 6 = Nat.card K - 1 := by
  classical
  let nonzero (H : AddSubgroup (Fin r → ZMod 7)) : Finset (Fin r → ZMod 7) :=
    ((Finset.univ : Finset (Fin r → ZMod 7)).erase 0).filter (· ∈ H)
  have hcard_nonzero : ∀ H : AddSubgroup (Fin r → ZMod 7), #(nonzero H) = Nat.card H - 1 := by
    intro H
    have h_eq : nonzero H = (Finset.univ.filter (· ∈ H)).erase 0 := by
      ext x; simp [nonzero, and_comm]
    have h0 : (0 : Fin r → ZMod 7) ∈ Finset.univ.filter (· ∈ H) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ 0, H.zero_mem⟩
    have hc' : #(Finset.univ.filter (· ∈ H)) = Nat.card H := by
      convert card_filter_mem_univ_eq_natCard H
    rw [h_eq, Finset.card_erase_of_mem h0, hc']
  have hbiUnion : nonzero K = (linesIn K).biUnion nonzero := by
    ext x
    simp only [nonzero, mem_linesIn_iff, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_univ, and_true]
    exact ⟨fun ⟨hx0, hxK⟩ ↦ ⟨lineOf x, ⟨card_lineOf hx0, lineOf_le_iff.mpr hxK⟩, hx0,
      mem_lineOf_self x⟩, fun ⟨_, ⟨_, hLK⟩, hx0, hxL⟩ ↦ ⟨hx0, hLK hxL⟩⟩
  have hdisj : Set.PairwiseDisjoint (linesIn K : Set (AddSubgroup (Fin r → ZMod 7))) nonzero := by
    intro L₁ hL₁ L₂ hL₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro x hx₁ hx₂
    simp only [nonzero, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hx₁ hx₂
    rw [Finset.mem_coe, mem_linesIn_iff] at hL₁ hL₂
    exact hne ((lineOf_eq_of_mem hx₁.1 hL₁.1 hx₁.2).symm.trans
      (lineOf_eq_of_mem hx₁.1 hL₂.1 hx₂.2))
  calc #(linesIn K) * 6 = ∑ L ∈ linesIn K, 6 := by simp
    _ = ∑ L ∈ linesIn K, #(nonzero L) :=
          (Finset.sum_congr rfl fun L hL ↦ by rw [hcard_nonzero L, (mem_linesIn_iff.mp hL).1]).symm
    _ = #((linesIn K).biUnion nonzero) := (Finset.card_biUnion hdisj).symm
    _ = Nat.card K - 1 := by rw [← hbiUnion, hcard_nonzero K]

/-- `Fin r → ZMod 7` has `(7 ^ r - 1) / 6` additive subgroups of cardinality `7`. -/
theorem card_order_seven_subgroups_zmod_seven_pow (r : ℕ) :
    #(Finset.univ.filter fun H : AddSubgroup (Fin r → ZMod 7) ↦ Nat.card H = 7) =
      (7 ^ r - 1) / 6 := by
  have htop_eq : (Finset.univ.filter fun H : AddSubgroup (Fin r → ZMod 7) ↦ Nat.card H = 7) =
      linesIn ⊤ := by ext H; simp [mem_linesIn_iff]
  have hmul := card_linesIn_mul_six (⊤ : AddSubgroup (Fin r → ZMod 7))
  rw [natCard_top_zmod_seven_pow, ← htop_eq] at hmul; omega

private def dotOrtho {r : ℕ} (W : Submodule (ZMod 7) (Fin r → ZMod 7)) :
    Submodule (ZMod 7) (Fin r → ZMod 7) where
  carrier := {x | ∀ y ∈ W, ∑ i : Fin r, x i * y i = 0}
  zero_mem' _ _ := by simp
  add_mem' hx₁ hx₂ y hy := by
    change ∑ i : Fin r, (_ + _) * y i = 0
    simp only [add_mul, Finset.sum_add_distrib]; rw [hx₁ y hy, hx₂ y hy, add_zero]
  smul_mem' c x hx y hy := by
    change ∑ i : Fin r, (c • x) i * y i = 0
    have hsum : (∑ i : Fin r, (c • x) i * y i) = c * ∑ i : Fin r, x i * y i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_assoc]
    rw [hsum, hx y hy, mul_zero]

private lemma mem_dotOrtho_iff {r : ℕ} {W : Submodule (ZMod 7) (Fin r → ZMod 7)}
    {x : Fin r → ZMod 7} :
    x ∈ dotOrtho W ↔ ∀ y ∈ W, ∑ i : Fin r, x i * y i = 0 := Iff.rfl

private lemma finrank_add_finrank_dotOrtho {r : ℕ}
    (W : Submodule (ZMod 7) (Fin r → ZMod 7)) :
    Module.finrank (ZMod 7) W + Module.finrank (ZMod 7) (dotOrtho W) = r := by
  set d := Module.finrank (ZMod 7) W
  let b : Module.Basis (Fin d) (ZMod 7) W := Module.finBasisOfFinrankEq (ZMod 7) W rfl
  let evalBasis : (Fin r → ZMod 7) →ₗ[ZMod 7] (Fin d → ZMod 7) :=
    { toFun := fun x j ↦ ∑ i : Fin r, x i * (b j : Fin r → ZMod 7) i
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _ }
  have hker : LinearMap.ker evalBasis = dotOrtho W := by
    ext x; rw [LinearMap.mem_ker, mem_dotOrtho_iff]
    refine ⟨fun hx y hy ↦ ?_, fun hx ↦ funext fun j ↦ hx (b j) (b j).2⟩
    let yW : W := ⟨y, hy⟩
    have hy_eq : y = ∑ j : Fin d, b.equivFun yW j • (b j : Fin r → ZMod 7) := by
      have hrepr := congrArg (W.subtype : W →ₗ[ZMod 7] _) (b.sum_equivFun yW)
      simpa only [map_sum, map_smul, Submodule.coe_subtype] using hrepr.symm
    rw [hy_eq]
    have hswap : (∑ i : Fin r, x i * (∑ j : Fin d, b.equivFun yW j • (b j : Fin r → ZMod 7)) i) =
        ∑ j : Fin d, b.equivFun yW j * evalBasis x j := by
      calc (∑ i : Fin r, x i * (∑ j : Fin d, b.equivFun yW j • (b j : Fin r → ZMod 7)) i)
          = ∑ i : Fin r, ∑ j : Fin d, b.equivFun yW j * (x i * (b j : Fin r → ZMod 7) i) :=
              Finset.sum_congr rfl fun _ _ ↦ by
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ j : Fin d, ∑ i : Fin r, b.equivFun yW j * (x i * (b j : Fin r → ZMod 7) i) :=
              Finset.sum_comm
        _ = ∑ j : Fin d, b.equivFun yW j * evalBasis x j :=
              Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum]; rfl
    rw [hswap, hx]; simp
  have hsurj : Function.Surjective evalBasis := fun c ↦ by
    let f₀ : W →ₗ[ZMod 7] ZMod 7 :=
      { toFun := fun y ↦ ∑ j : Fin d, b.equivFun y j * c j
        map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _ }
    obtain ⟨g, hg⟩ := LinearMap.exists_extend f₀
    refine ⟨fun i ↦ g (Pi.single i 1), funext fun j ↦ ?_⟩
    have hgj : g (b j) = c j :=
      (LinearMap.congr_fun hg (b j)).trans (by simp [f₀, Finsupp.single_apply])
    have hdecomp : (b j : Fin r → ZMod 7) =
        ∑ i : Fin r, (b j : Fin r → ZMod 7) i • Pi.single i (1 : ZMod 7) := by
      ext i; simp [Pi.single_apply]
    have hg_sum : g (b j) = ∑ i : Fin r, g (Pi.single i 1) * (b j : Fin r → ZMod 7) i := by
      conv_lhs => rw [hdecomp]
      rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    exact hg_sum.symm.trans hgj
  have hrn := LinearMap.finrank_range_add_finrank_ker evalBasis
  rw [LinearMap.range_eq_top.mpr hsurj, hker, finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin] at hrn
  exact hrn

private lemma dotOrtho_dotOrtho {r : ℕ} (W : Submodule (ZMod 7) (Fin r → ZMod 7)) :
    dotOrtho (dotOrtho W) = W := by
  have hle : W ≤ dotOrtho (dotOrtho W) := fun y hy z hz ↦ by
    rw [Finset.sum_congr rfl fun i _ ↦ mul_comm (y i) (z i)]; exact hz y hy
  have h1 := finrank_add_finrank_dotOrtho W
  have h2 := finrank_add_finrank_dotOrtho (dotOrtho W)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- For `1 ≤ r`, `Fin r → ZMod 7` has `(7 ^ r - 1) / 6` additive subgroups of index `7`
(cardinality `7 ^ (r - 1)`). -/
theorem card_index_seven_subgroups_zmod_seven_pow {r : ℕ} (hr : 1 ≤ r) :
    #(Finset.univ.filter fun H : AddSubgroup (Fin r → ZMod 7) ↦ Nat.card H = 7 ^ (r - 1)) =
      (7 ^ r - 1) / 6 := by
  rw [← card_order_seven_subgroups_zmod_seven_pow r]
  let dualSub (H : AddSubgroup (Fin r → ZMod 7)) : AddSubgroup (Fin r → ZMod 7) :=
    (dotOrtho (addSubgroupEquivSubmoduleZMod7 H)).toAddSubgroup
  have hdual_inv : ∀ H, dualSub (dualSub H) = H := fun H ↦ by simp [dualSub, dotOrtho_dotOrtho]
  have hdual_card : ∀ (H : AddSubgroup (Fin r → ZMod 7)) {k : ℕ},
      Nat.card H = 7 ^ k → Nat.card (dualSub H) = 7 ^ (r - k) := fun H {k} hH ↦ by
    have hfin := (nonempty_addEquiv_fin_zmod_seven_of_card hH).1
    have hsum := finrank_add_finrank_dotOrtho (addSubgroupEquivSubmoduleZMod7 H)
    rw [card_addSubgroup_zmod_seven_pow]; dsimp [dualSub]
    rw [addSubgroupEquivSubmoduleZMod7_toAddSubgroup]
    exact congrArg (7 ^ ·) (by omega)
  refine Finset.card_bij (fun H _ ↦ dualSub H) ?_
    (fun _ _ _ _ h ↦ by have := congrArg dualSub h; rwa [hdual_inv, hdual_inv] at this) ?_
  · intro H hH
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
    rw [hdual_card H hH, show r - (r - 1) = 1 by omega, pow_one]
  · intro L hL
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL
    exact ⟨dualSub L, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hdual_card L (k := 1) (by simpa using hL)⟩, hdual_inv L⟩

/-! ### 2. Pierced Lines and Subgroup Intersection Formula -/

private lemma mem_three_nsmul_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {B : Finset G} {g : G} :
    g ∈ (3 : ℕ) • B ↔ ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B, x + y + z = g := by
  rw [show (3 : ℕ) • B = B + B + B by rw [succ_nsmul, succ_nsmul, one_nsmul]]
  refine ⟨fun hmem ↦ ?_, fun ⟨x, hx, y, hy, z, hz, hxyz⟩ ↦
    Finset.mem_add.mpr ⟨x + y, Finset.mem_add.mpr ⟨x, hx, y, hy, rfl⟩, z, hz, hxyz⟩⟩
  obtain ⟨u, hu, z, hz, rfl⟩ := Finset.mem_add.mp hmem
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hu
  exact ⟨x, hx, y, hy, z, hz, rfl⟩

/-- If `0 ∉ 3 • A`, then `0 ∉ A`. -/
theorem zero_notMem_of_zero_notMem_three_nsmul {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (h0 : (0 : G) ∉ 3 • A) : (0 : G) ∉ A := fun h0A ↦
  h0 (mem_three_nsmul_iff.mpr ⟨0, h0A, 0, h0A, 0, h0A, by simp⟩)

/-- If `0 ∉ 3 • A` for `A ⊆ Fin r → ZMod 7`, then every additive subgroup `H` contains at most
`(Nat.card H - 1) / 3` elements of `A`. -/
theorem card_filter_mem_addSubgroup_le {r : ℕ} {A : Finset (Fin r → ZMod 7)}
    (h0 : (0 : Fin r → ZMod 7) ∉ 3 • A) (H : AddSubgroup (Fin r → ZMod 7)) :
    #(@Finset.filter _ (· ∈ H) (Classical.decPred _) A) ≤ (Nat.card H - 1) / 3 := by
  classical
  let B : Finset H := Finset.univ.filter fun y : H ↦ (y : Fin r → ZMod 7) ∈ A
  have hB_card : #B = #(@Finset.filter _ (· ∈ H) (Classical.decPred _) A) := by
    refine Finset.card_bij (fun y _ ↦ y.1)
      (fun y hy ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, y.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun x hx ↦ ?_
    rcases Finset.mem_filter.mp hx with ⟨hxA, hxH⟩
    exact ⟨⟨x, hxH⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA⟩, rfl⟩
  rw [← hB_card]
  have hcardH := card_addSubgroup_zmod_seven_pow H
  set d := Module.finrank (ZMod 7) (addSubgroupEquivSubmoduleZMod7 H)
  have hfintypeH : Fintype.card H = 7 ^ d := Fintype.card_eq_nat_card.trans hcardH
  have hno2 : ∀ p : ℕ, p.Prime → p ∣ Fintype.card H → p % 3 ≠ 2 := fun p hp hdvd ↦ by
    rw [hfintypeH] at hdvd
    have := ((by decide : Nat.Prime 7).eq_one_or_self_of_dvd p
      (hp.dvd_of_dvd_pow hdvd)).resolve_left hp.ne_one
    omega
  have hcrit := hCriticalNumber_three_of_no_prime_two_mod_three (G := H) hno2
  have hmod : (7 ^ d) % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have hdiv_eq : Fintype.card H / 3 = (Nat.card H - 1) / 3 := by rw [hfintypeH, hcardH]; omega
  by_contra hgt
  have huniv : (3 : ℕ) • B = Finset.univ := nsmul_eq_univ_of_hCriticalNumber_le (by omega)
  have h0B : (0 : H) ∈ (3 : ℕ) • B := by rw [huniv]; exact Finset.mem_univ 0
  obtain ⟨x, hx, y, hy, z, hz, huz⟩ := mem_three_nsmul_iff.mp h0B
  exact h0 (mem_three_nsmul_iff.mpr ⟨x, (Finset.mem_filter.mp hx).2,
    y, (Finset.mem_filter.mp hy).2, z, (Finset.mem_filter.mp hz).2,
    by simpa [AddSubgroup.coe_add] using congrArg Subtype.val huz⟩)

private lemma card_filter_eq_sum_linesIn {r : ℕ} {A : Finset (Fin r → ZMod 7)}
    (h0A : (0 : Fin r → ZMod 7) ∉ A) (K : AddSubgroup (Fin r → ZMod 7)) :
    #(@Finset.filter _ (· ∈ K) (Classical.decPred _) A) =
      ∑ L ∈ linesIn K, #(@Finset.filter _ (· ∈ L) (Classical.decPred _) A) := by
  classical
  let slice (H : AddSubgroup (Fin r → ZMod 7)) : Finset (Fin r → ZMod 7) :=
    @Finset.filter _ (· ∈ H) (Classical.decPred _) A
  change #(slice K) = ∑ L ∈ linesIn K, #(slice L)
  have hbiUnion : slice K = (linesIn K).biUnion slice := by
    ext x; simp only [slice, mem_linesIn_iff, Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨hxA, hxK⟩ ↦ ⟨lineOf x, ⟨card_lineOf fun h ↦ h0A (h ▸ hxA),
      lineOf_le_iff.mpr hxK⟩, hxA, mem_lineOf_self x⟩,
      fun ⟨_, ⟨_, hLK⟩, hxA, hxL⟩ ↦ ⟨hxA, hLK hxL⟩⟩
  have hdisj : Set.PairwiseDisjoint (linesIn K : Set (AddSubgroup (Fin r → ZMod 7))) slice := by
    intro L₁ hL₁ L₂ hL₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro x hx₁ hx₂
    rcases Finset.mem_filter.mp hx₁ with ⟨hxA, hxL₁⟩
    rcases Finset.mem_filter.mp hx₂ with ⟨_, hxL₂⟩
    have hx0 : x ≠ 0 := fun h ↦ h0A (h ▸ hxA)
    rw [Finset.mem_coe, mem_linesIn_iff] at hL₁ hL₂
    exact hne ((lineOf_eq_of_mem hx0 hL₁.1 hxL₁).symm.trans (lineOf_eq_of_mem hx0 hL₂.1 hxL₂))
  rw [hbiUnion, Finset.card_biUnion hdisj]

/-- If `A ⊆ Fin r → ZMod 7` has size `(7 ^ r - 1) / 3` and `0 ∉ 3 • A`, then every additive
subgroup `H` satisfies `#(A ∩ H) = (Nat.card H - 1) / 3`. -/
theorem card_filter_mem_addSubgroup_eq {r : ℕ} {A : Finset (Fin r → ZMod 7)}
    (hA : #A = (7 ^ r - 1) / 3) (h0 : (0 : Fin r → ZMod 7) ∉ 3 • A)
    (H : AddSubgroup (Fin r → ZMod 7)) :
    #(@Finset.filter _ (· ∈ H) (Classical.decPred _) A) = (Nat.card H - 1) / 3 := by
  have h0A := zero_notMem_of_zero_notMem_three_nsmul h0
  have htop_filter :
      @Finset.filter _ (· ∈ (⊤ : AddSubgroup (Fin r → ZMod 7))) (Classical.decPred _) A = A := by
    ext x; simp
  have hlines_top : #(linesIn (⊤ : AddSubgroup (Fin r → ZMod 7))) * 6 = 7 ^ r - 1 := by
    simpa [natCard_top_zmod_seven_pow] using card_linesIn_mul_six (⊤ : AddSubgroup (Fin r → ZMod 7))
  have hsum_top := card_filter_eq_sum_linesIn h0A ⊤
  rw [htop_filter, hA] at hsum_top
  have hle_two : ∀ L ∈ linesIn (⊤ : AddSubgroup (Fin r → ZMod 7)),
      #(@Finset.filter _ (· ∈ L) (Classical.decPred _) A) ≤ 2 := fun L hL ↦ by
    have hle := card_filter_mem_addSubgroup_le h0 L; rwa [(mem_linesIn_iff.mp hL).1] at hle
  have hsum_eq :
      (∑ L ∈ linesIn (⊤ : AddSubgroup (Fin r → ZMod 7)),
        #(@Finset.filter _ (· ∈ L) (Classical.decPred _) A)) =
      ∑ _ ∈ linesIn (⊤ : AddSubgroup (Fin r → ZMod 7)), 2 := by
    rw [← hsum_top]; simp only [Finset.sum_const, smul_eq_mul]; omega
  have hall_two := (Finset.sum_eq_sum_iff_of_le hle_two).mp hsum_eq
  rw [card_filter_eq_sum_linesIn h0A H, Finset.sum_congr rfl fun L hL ↦
    hall_two L (mem_linesIn_iff.mpr ⟨(mem_linesIn_iff.mp hL).1, le_top⟩)]
  simp only [Finset.sum_const, smul_eq_mul]
  have hlines_H := card_linesIn_mul_six H; omega

/-! ### 3. The `r = 2` Affine-Plane Base Step -/

private noncomputable def cosetSlice (B : Finset (Fin 2 → ZMod 7))
    (H : AddSubgroup (Fin 2 → ZMod 7)) (c : Fin 2 → ZMod 7) (t : ZMod 7) :
    Finset (Fin 2 → ZMod 7) :=
  @Finset.filter _ (fun x ↦ x - t • c ∈ H) (Classical.decPred _) B

private lemma mem_cosetSlice_iff {B : Finset (Fin 2 → ZMod 7)}
    {H : AddSubgroup (Fin 2 → ZMod 7)} {c x : Fin 2 → ZMod 7} {t : ZMod 7} :
    x ∈ cosetSlice B H c t ↔ x ∈ B ∧ x - t • c ∈ H := by simp [cosetSlice]

private lemma coset_coord_unique {H : AddSubgroup (Fin 2 → ZMod 7)} {c x : Fin 2 → ZMod 7}
    (hc : c ∉ H) {t s : ZMod 7} (ht : x - t • c ∈ H) (hs : x - s • c ∈ H) : s = t := by
  by_contra hne
  have hsub_ne : t - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hmem : (t - s) • c ∈ addSubgroupEquivSubmoduleZMod7 H := by
    rw [mem_addSubgroupEquivSubmoduleZMod7]; convert H.sub_mem hs ht using 1; rw [sub_smul]; abel
  have hc_mem := (addSubgroupEquivSubmoduleZMod7 H).smul_mem (t - s)⁻¹ hmem
  rw [smul_smul, inv_mul_cancel₀ hsub_ne, one_smul, mem_addSubgroupEquivSubmoduleZMod7] at hc_mem
  exact hc hc_mem

private lemma cosetSlice_pairwiseDisjoint (B : Finset (Fin 2 → ZMod 7))
    {H : AddSubgroup (Fin 2 → ZMod 7)} {c : Fin 2 → ZMod 7} (hc : c ∉ H) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (ZMod 7)) : Set (ZMod 7)) (cosetSlice B H c) := by
  intro t₁ _ t₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
  exact fun _ hx₁ hx₂ ↦
    hne (coset_coord_unique hc (mem_cosetSlice_iff.mp hx₂).2 (mem_cosetSlice_iff.mp hx₁).2)

private lemma card_cosetSlice_univ {H : AddSubgroup (Fin 2 → ZMod 7)} (hH : Nat.card H = 7)
    (c : Fin 2 → ZMod 7) (t : ZMod 7) : #(cosetSlice Finset.univ H c t) = 7 := by
  classical
  refine Eq.trans ?_ hH
  have hc : #(Finset.univ.filter (· ∈ H)) = Nat.card H := by
    convert card_filter_mem_univ_eq_natCard H
  rw [← hc]
  refine Finset.card_bij (fun x _ ↦ x - t • c)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_cosetSlice_iff.mp hx).2⟩)
    (fun _ _ _ _ h ↦ sub_left_inj.mp h) fun y hy ↦
    ⟨y + t • c, mem_cosetSlice_iff.mpr ⟨Finset.mem_univ _,
      by simpa using (Finset.mem_filter.mp hy).2⟩, add_sub_cancel_right y _⟩

private lemma exists_coset_coord {H : AddSubgroup (Fin 2 → ZMod 7)} (hH : Nat.card H = 7)
    {c : Fin 2 → ZMod 7} (hc : c ∉ H) (x : Fin 2 → ZMod 7) : ∃ t : ZMod 7, x - t • c ∈ H := by
  have hcard : #((Finset.univ : Finset (ZMod 7)).biUnion (cosetSlice Finset.univ H c)) =
      Fintype.card (Fin 2 → ZMod 7) := by
    rw [Finset.card_biUnion (cosetSlice_pairwiseDisjoint Finset.univ hc),
      Finset.sum_congr rfl (fun t _ ↦ card_cosetSlice_univ hH c t)]; decide
  have hx : x ∈ (Finset.univ : Finset (ZMod 7)).biUnion (cosetSlice Finset.univ H c) := by
    rw [Finset.eq_univ_of_card _ hcard]; exact Finset.mem_univ x
  obtain ⟨t, _, hxt⟩ := Finset.mem_biUnion.mp hx; exact ⟨t, (mem_cosetSlice_iff.mp hxt).2⟩

private lemma sum_card_cosetSlice (B : Finset (Fin 2 → ZMod 7))
    {H : AddSubgroup (Fin 2 → ZMod 7)} (hH : Nat.card H = 7) {c : Fin 2 → ZMod 7} (hc : c ∉ H) :
    #B = ∑ t : ZMod 7, #(cosetSlice B H c t) := by
  have hbi : (Finset.univ : Finset (ZMod 7)).biUnion (cosetSlice B H c) = B := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_cosetSlice_iff]
    exact ⟨fun ⟨_, hxB, _⟩ ↦ hxB, fun hxB ↦ (exists_coset_coord hH hc x).imp fun _ ht ↦ ⟨hxB, ht⟩⟩
  conv_lhs => rw [← hbi]; exact Finset.card_biUnion (cosetSlice_pairwiseDisjoint B hc)

private lemma cosetSlice_triple_le_eight {A : Finset (Fin 2 → ZMod 7)}
    (h0 : (0 : Fin 2 → ZMod 7) ∉ 3 • A) {H : AddSubgroup (Fin 2 → ZMod 7)} (hH : Nat.card H = 7)
    {c : Fin 2 → ZMod 7} {i j k : ZMod 7} (hijk : i + j + k = 0)
    (hi : (cosetSlice A H c i).Nonempty) (hj : (cosetSlice A H c j).Nonempty)
    (hk : (cosetSlice A H c k).Nonempty) :
    #(cosetSlice A H c i) + #(cosetSlice A H c j) + #(cosetSlice A H c k) ≤ 8 := by
  classical
  let B (t : ZMod 7) : Finset H := Finset.univ.filter fun y : H ↦ (y : Fin 2 → ZMod 7) + t • c ∈ A
  have hB_card : ∀ t : ZMod 7, #(B t) = #(cosetSlice A H c t) := fun t ↦ by
    refine Finset.card_bij (fun y _ ↦ (y : Fin 2 → ZMod 7) + t • c)
      (fun y hy ↦ mem_cosetSlice_iff.mpr ⟨(Finset.mem_filter.mp hy).2, by simp⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (add_right_cancel h)) fun x hx ↦ ?_
    rcases mem_cosetSlice_iff.mp hx with ⟨hxA, hxH⟩
    exact ⟨⟨x - t • c, hxH⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hxA⟩, sub_add_cancel x _⟩
  let F : Fin 3 → Finset H := ![B i, B j, B k]
  have hF_ne : ∀ m : Fin 3, (F m).Nonempty := fun m ↦ by
    fin_cases m <;> dsimp [F] <;>
      exact Finset.card_pos.mp (by rw [hB_card]; exact Finset.Nonempty.card_pos ‹_›)
  let S : Finset H := ∑ m : Fin 3, F m
  have hS_eq : S = B i + B j + B k := by simp [S, F, Fin.sum_univ_three, add_assoc]
  have h0S : (0 : H) ∉ S := by
    rw [hS_eq]; intro hmem
    obtain ⟨u, hu, y₃, hy₃, hu₃⟩ := Finset.mem_add.mp hmem
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Finset.mem_add.mp hu
    refine h0 (mem_three_nsmul_iff.mpr ⟨_, (Finset.mem_filter.mp hy₁).2,
      _, (Finset.mem_filter.mp hy₂).2, _, (Finset.mem_filter.mp hy₃).2, ?_⟩)
    have hy_sum : (y₁ : Fin 2 → ZMod 7) + y₂ + y₃ = 0 := by
      simpa [AddSubgroup.coe_add] using congrArg Subtype.val hu₃
    calc ((y₁ : Fin 2 → ZMod 7) + i • c) + ((y₂ : Fin 2 → ZMod 7) + j • c) +
          ((y₃ : Fin 2 → ZMod 7) + k • c)
        = ((y₁ : Fin 2 → ZMod 7) + y₂ + y₃) + (i + j + k) • c := by rw [add_smul, add_smul]; abel
      _ = 0 := by rw [hy_sum, hijk, zero_smul, add_zero]
  have hfintypeH : Fintype.card H = 7 := Fintype.card_eq_nat_card.trans hH
  have hS_le : #S ≤ 6 := by
    have hc := Finset.card_le_card (s := S) (t := (Finset.univ : Finset H).erase 0) fun s hs ↦
      Finset.mem_erase.mpr ⟨fun h ↦ h0S (h ▸ hs), Finset.mem_univ s⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hfintypeH] at hc; omega
  have hSne : S.Nonempty := by rw [hS_eq]; exact ((hF_ne 0).add (hF_ne 1)).add (hF_ne 2)
  have hK_one : #S.addStabilizer = 1 := by
    let Ksub := AddAction.stabilizer H S
    have hK_eq : S.addStabilizer = Finset.univ.filter (· ∈ Ksub) := by
      ext y; simp [Ksub, Finset.mem_addStabilizer_iff_mem_stabilizer hSne]
    have hK_card : #S.addStabilizer = Nat.card Ksub := by
      rw [hK_eq]; convert card_filter_mem_univ_eq_natCard Ksub
    have hdvd := (AddSubgroup.card_addSubgroup_dvd_card Ksub).trans (by rw [hH])
    rcases (by decide : Nat.Prime 7).eq_one_or_self_of_dvd _ hdvd with h1 | h7
    · omega
    · exfalso
      have huniv : S.addStabilizer = Finset.univ := Finset.eq_univ_of_card _ (by omega)
      rcases id hSne with ⟨s, hs⟩
      have h0_mem : (0 : H) ∈ S + S.addStabilizer :=
        Finset.mem_add.mpr ⟨s, hs, -s, by rw [huniv]; exact Finset.mem_univ _, add_neg_cancel s⟩
      rw [Finset.add_addStabilizer_eq_self hSne] at h0_mem; exact h0S h0_mem
  have hkneser := kneser_sum_fin (by decide : 1 ≤ 3) F hF_ne
  have hsumF : (∑ m : Fin 3, #(F m)) =
      #(cosetSlice A H c i) + #(cosetSlice A H c j) + #(cosetSlice A H c k) := by
    simp [F, Fin.sum_univ_three, hB_card, add_assoc]
  change (∑ m : Fin 3, #(F m)) ≤ #S + (3 - 1) * #S.addStabilizer at hkneser; omega

private lemma card_coset_ge_three_le_two {A : Finset (Fin 2 → ZMod 7)}
    (h0 : (0 : Fin 2 → ZMod 7) ∉ 3 • A) {H : AddSubgroup (Fin 2 → ZMod 7)} (hH : Nat.card H = 7)
    (c : Fin 2 → ZMod 7) :
    #(Finset.univ.filter fun t : ZMod 7 ↦ 3 ≤ #(cosetSlice A H c t)) ≤ 2 := by
  set Big := Finset.univ.filter fun t : ZMod 7 ↦ 3 ≤ #(cosetSlice A H c t)
  by_contra hgt
  have hcrit : hCriticalNumber (ZMod 7) 3 = 3 := by
    rw [hCriticalNumber_three_of_no_prime_two_mod_three]
    · decide
    · intro p hp hdvd; rw [ZMod.card] at hdvd
      have := ((by decide : Nat.Prime 7).eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one
      omega
  have huniv : (3 : ℕ) • Big = Finset.univ := nsmul_eq_univ_of_hCriticalNumber_le (by omega)
  have h0Big : (0 : ZMod 7) ∈ (3 : ℕ) • Big := by rw [huniv]; exact Finset.mem_univ 0
  obtain ⟨i, hi, j, hj, k, hk, huk⟩ := mem_three_nsmul_iff.mp h0Big
  have hi3 := (Finset.mem_filter.mp hi).2
  have hj3 := (Finset.mem_filter.mp hj).2
  have hk3 := (Finset.mem_filter.mp hk).2
  have := cosetSlice_triple_le_eight h0 hH huk
    ((Finset.card_pos (s := cosetSlice A H c i)).mp (by omega))
    ((Finset.card_pos (s := cosetSlice A H c j)).mp (by omega))
    ((Finset.card_pos (s := cosetSlice A H c k)).mp (by omega))
  omega

private lemma exists_coset_card_ge_four {A : Finset (Fin 2 → ZMod 7)}
    (hA : #A = 16) (h0 : (0 : Fin 2 → ZMod 7) ∉ 3 • A) :
    ∃ (H : AddSubgroup (Fin 2 → ZMod 7)) (c : Fin 2 → ZMod 7) (t : ZMod 7),
      Nat.card H = 7 ∧ c ∉ H ∧ 4 ≤ #(cosetSlice A H c t) := by
  classical
  by_contra hno; push Not at hno
  let Lines := linesIn (⊤ : AddSubgroup (Fin 2 → ZMod 7))
  have hLines_card : #Lines = 8 := by
    have h6 := card_linesIn_mul_six (⊤ : AddSubgroup (Fin 2 → ZMod 7))
    rw [natCard_top_zmod_seven_pow] at h6; dsimp [Lines]; omega
  let pairsIn (H : AddSubgroup (Fin 2 → ZMod 7)) := A.offDiag.filter fun p ↦ p.2 - p.1 ∈ H
  have hpairs_biUnion : A.offDiag = Lines.biUnion pairsIn := by
    ext ⟨a, b⟩
    simp only [Lines, pairsIn, mem_linesIn_iff, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_offDiag]
    exact ⟨fun ⟨ha, hb, hab⟩ ↦ ⟨lineOf (b - a), ⟨card_lineOf (sub_ne_zero.mpr hab.symm), le_top⟩,
      ⟨ha, hb, hab⟩, mem_lineOf_self _⟩, fun ⟨_, _, hab, _⟩ ↦ hab⟩
  have hpairs_disj :
      Set.PairwiseDisjoint (Lines : Set (AddSubgroup (Fin 2 → ZMod 7))) pairsIn := by
    intro L₁ hL₁ L₂ hL₂ hne; rw [Function.onFun, Finset.disjoint_left]; rintro ⟨a, b⟩ h₁ h₂
    rcases Finset.mem_filter.mp h₁ with ⟨hab, hb₁⟩
    rcases Finset.mem_filter.mp h₂ with ⟨_, hb₂⟩
    have hba : b - a ≠ 0 := sub_ne_zero.mpr (Finset.mem_offDiag.mp hab).2.2.symm
    rw [Finset.mem_coe, mem_linesIn_iff] at hL₁ hL₂
    exact hne ((lineOf_eq_of_mem hba hL₁.1 hb₁).symm.trans (lineOf_eq_of_mem hba hL₂.1 hb₂))
  have htotal_240 : ∑ H ∈ Lines, #(pairsIn H) = 240 := by
    rw [← Finset.card_biUnion hpairs_disj, ← hpairs_biUnion, Finset.offDiag_card, hA]
  have hpairs_le_22 : ∀ H ∈ Lines, #(pairsIn H) ≤ 22 := by
    intro H hH_mem
    have hH : Nat.card H = 7 := (mem_linesIn_iff.mp hH_mem).1
    have hex_c : ∃ c : Fin 2 → ZMod 7, c ∉ H := by
      by_contra hall; push Not at hall
      have hcard := card_filter_mem_univ_eq_natCard H
      rw [Finset.filter_true_of_mem fun x _ ↦ hall x, Finset.card_univ, hH] at hcard
      exact absurd hcard (by decide)
    obtain ⟨c, hc⟩ := hex_c
    have hS_bi : pairsIn H =
        (Finset.univ : Finset (ZMod 7)).biUnion fun t ↦ (cosetSlice A H c t).offDiag := by
      ext ⟨a, b⟩
      simp only [pairsIn, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion,
        Finset.mem_univ, true_and, mem_cosetSlice_iff]
      refine ⟨fun ⟨⟨ha, hb, hab⟩, hbaH⟩ ↦ ?_,
        fun ⟨t, ⟨ha, hta⟩, ⟨hb, htb⟩, hab⟩ ↦ ⟨⟨ha, hb, hab⟩, ?_⟩⟩
      · obtain ⟨t, ht⟩ := exists_coset_coord hH hc a
        exact ⟨t, ⟨ha, ht⟩, ⟨hb, by convert H.add_mem hbaH ht using 1; abel⟩, hab⟩
      · convert H.sub_mem htb hta using 1; abel
    have hS_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ZMod 7)) : Set (ZMod 7))
        fun t ↦ (cosetSlice A H c t).offDiag := by
      intro t₁ ht₁ t₂ ht₂ hne; rw [Function.onFun, Finset.disjoint_left]; rintro ⟨a, _⟩ h₁ h₂
      exact Finset.disjoint_left.mp (cosetSlice_pairwiseDisjoint A hc ht₁ ht₂ hne)
        (Finset.mem_offDiag.mp h₁).1 (Finset.mem_offDiag.mp h₂).1
    have hpairs_sum : #(pairsIn H) =
        ∑ t : ZMod 7, (#(cosetSlice A H c t) * #(cosetSlice A H c t) - #(cosetSlice A H c t)) := by
      rw [hS_bi, Finset.card_biUnion hS_disj]
      exact Finset.sum_congr rfl fun t _ ↦ Finset.offDiag_card (cosetSlice A H c t)
    have hpt : ∀ t ∈ (Finset.univ : Finset (ZMod 7)),
        #(cosetSlice A H c t) * #(cosetSlice A H c t) - #(cosetSlice A H c t) ≤
          #(cosetSlice A H c t) + if 3 ≤ #(cosetSlice A H c t) then 3 else 0 := fun t _ ↦ by
      have ht4 := hno H c t hH hc
      rcases (show #(cosetSlice A H c t) = 0 ∨ #(cosetSlice A H c t) = 1 ∨
          #(cosetSlice A H c t) = 2 ∨ #(cosetSlice A H c t) = 3 by omega) with
        hk | hk | hk | hk <;> simp [hk]
    have hsum_le := Finset.sum_le_sum hpt
    rw [← hpairs_sum, Finset.sum_add_distrib, ← sum_card_cosetSlice A hH hc, hA, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul] at hsum_le
    have hbig := card_coset_ge_three_le_two h0 hH c; omega
  have hsum_le := Finset.sum_le_sum hpairs_le_22
  rw [htotal_240, Finset.sum_const, smul_eq_mul, hLines_card] at hsum_le; omega

/-- Every `16`-element subset `A ⊆ Fin 2 → ZMod 7` with `0 ∉ 3 • A` decomposes along an order-`7`
subgroup `H₁` and an element `a₁ ∉ H₁` as `(A ∩ H₁) ∪ ({a₁, 2 • a₁} + H₁)`. -/
theorem exists_hyperplane_decomp_fin_two {A : Finset (Fin 2 → ZMod 7)}
    (hA : #A = 16) (h0 : (0 : Fin 2 → ZMod 7) ∉ 3 • A) :
    ∃ (H₁ : AddSubgroup (Fin 2 → ZMod 7)) (a₁ : Fin 2 → ZMod 7),
      Nat.card H₁ = 7 ∧ a₁ ∉ H₁ ∧
        A = @Finset.filter _ (· ∈ H₁) (Classical.decPred _) A ∪
          (({a₁, 2 • a₁} : Finset (Fin 2 → ZMod 7)) +
            @Finset.filter _ (· ∈ H₁) (Classical.decPred _) Finset.univ) := by
  obtain ⟨H, c₀, t₀, hH, hc₀, ht₀⟩ := exists_coset_card_ge_four hA h0
  have hslice0_eq : ∀ d : Fin 2 → ZMod 7,
      cosetSlice A H d 0 = @Finset.filter _ (· ∈ H) (Classical.decPred _) A := fun d ↦ by
    ext x; simp [mem_cosetSlice_iff]
  have hcard_H0 : #(@Finset.filter _ (· ∈ H) (Classical.decPred _) A) = 2 := by
    have h := card_filter_mem_addSubgroup_eq (r := 2) (by norm_num [hA]) h0 H; rwa [hH] at h
  have ht₀_ne : t₀ ≠ 0 := by rintro rfl; rw [hslice0_eq, hcard_H0] at ht₀; omega
  let U : Finset (ZMod 7) := Finset.univ.erase 0
  obtain ⟨t_max, ht_max_mem, ht_max⟩ := Finset.exists_max_image U
    (fun t ↦ #(cosetSlice A H c₀ t)) ⟨t₀, Finset.mem_erase.mpr ⟨ht₀_ne, Finset.mem_univ _⟩⟩
  have ht_max_ne : t_max ≠ 0 := (Finset.mem_erase.mp ht_max_mem).1
  let c : Fin 2 → ZMod 7 := t_max • c₀
  have hc : c ∉ H := fun hcH ↦ by
    have hsub := (addSubgroupEquivSubmoduleZMod7 H).smul_mem t_max⁻¹
      (mem_addSubgroupEquivSubmoduleZMod7.mpr hcH)
    rw [smul_smul, inv_mul_cancel₀ ht_max_ne, one_smul, mem_addSubgroupEquivSubmoduleZMod7] at hsub
    exact hc₀ hsub
  have hslice_c : ∀ s : ZMod 7, cosetSlice A H c s = cosetSlice A H c₀ (s * t_max) := fun s ↦ by
    ext x; simp [c, mem_cosetSlice_iff, smul_smul]
  let m (s : ZMod 7) : ℕ := #(cosetSlice A H c s)
  have hm0 : m 0 = 2 := by dsimp [m]; rw [hslice0_eq, hcard_H0]
  have hm1_ge4 : 4 ≤ m 1 := by
    dsimp [m]; rw [hslice_c, one_mul]
    exact ht₀.trans (ht_max t₀ (Finset.mem_erase.mpr ⟨ht₀_ne, Finset.mem_univ _⟩))
  have hm_le_m1 : ∀ s : ZMod 7, m s ≤ m 1 := fun s ↦ by
    rcases eq_or_ne s 0 with rfl | hs
    · omega
    · dsimp [m]; rw [hslice_c s, hslice_c 1, one_mul]
      exact ht_max (s * t_max) (Finset.mem_erase.mpr ⟨mul_ne_zero hs ht_max_ne, Finset.mem_univ _⟩)
  have hm_le7 : ∀ s : ZMod 7, m s ≤ 7 := fun s ↦ by
    rw [← card_cosetSlice_univ hH c s]
    exact Finset.card_le_card fun x hx ↦
      mem_cosetSlice_iff.mpr ⟨Finset.mem_univ x, (mem_cosetSlice_iff.mp hx).2⟩
  have hm_triple : ∀ {i j k : ZMod 7}, i + j + k = 0 → 0 < m i → 0 < m j → 0 < m k →
      m i + m j + m k ≤ 8 := fun h hi hj hk ↦ cosetSlice_triple_le_eight h0 hH h
    (Finset.card_pos.mp hi) (Finset.card_pos.mp hj) (Finset.card_pos.mp hk)
  have hm5 : m 5 = 0 := by
    by_contra h
    have := hm_triple (by decide : (1 : ZMod 7) + 1 + 5 = 0) (by omega) (by omega) (by omega); omega
  have hm6 : m 6 ≤ 6 - m 1 := by
    by_cases h : m 6 = 0; · omega
    have := hm_triple (by decide : (0 : ZMod 7) + 1 + 6 = 0) (by omega) (by omega) (by omega); omega
  have hm3 : 2 * m 3 ≤ 8 - m 1 := by
    by_cases h : m 3 = 0; · omega
    have := hm_triple (by decide : (1 : ZMod 7) + 3 + 3 = 0) (by omega) (by omega) (by omega); omega
  have hm24 : m 2 + m 4 ≤ m 1 := by
    by_cases h2 : m 2 = 0; · have := hm_le_m1 4; omega
    by_cases h4 : m 4 = 0; · have := hm_le_m1 2; omega
    have := hm_triple (by decide : (1 : ZMod 7) + 2 + 4 = 0) (by omega) (by omega) (by omega); omega
  have hsum_all : m 0 + m 1 + m 2 + m 3 + m 4 + m 5 + m 6 = 16 := by
    have htot := (sum_card_cosetSlice A hH hc).symm.trans hA
    rw [show (Finset.univ : Finset (ZMod 7)) = {0, 1, 2, 3, 4, 5, 6} by decide] at htot
    repeat rw [Finset.sum_insert (by decide)] at htot
    rw [Finset.sum_singleton] at htot
    change m 0 + (m 1 + (m 2 + (m 3 + (m 4 + (m 5 + m 6))))) = 16 at htot; omega
  have hm1_7 : m 1 = 7 ∧ m 3 = 0 ∧ m 6 = 0 ∧ m 2 + m 4 = 7 := by have := hm_le7 1; omega
  rcases hm1_7 with ⟨hm1_eq, hm3_0, hm6_0, hm24_eq⟩
  have hm24_cases : (m 2 = 7 ∧ m 4 = 0) ∨ (m 2 = 0 ∧ m 4 = 7) := by
    by_cases h2 : m 2 = 0; · right; omega
    by_cases h4 : m 4 = 0; · left; omega
    exfalso
    have := hm_triple (by decide : (1 : ZMod 7) + 2 + 4 = 0) (by omega) (by omega) (by omega); omega
  let Hfin := @Finset.filter _ (· ∈ H) (Classical.decPred _) Finset.univ
  have hfull_mem : ∀ {t : ZMod 7} (ht7 : m t = 7) (x : Fin 2 → ZMod 7),
      x - t • c ∈ H → x ∈ A := fun {t} ht7 x hxH ↦ by
    have heq : cosetSlice A H c t = cosetSlice Finset.univ H c t :=
      Finset.eq_of_subset_of_card_le
        (fun y hy ↦ mem_cosetSlice_iff.mpr ⟨Finset.mem_univ y, (mem_cosetSlice_iff.mp hy).2⟩)
        (by rw [card_cosetSlice_univ hH c t]; exact ht7.symm.le)
    exact (mem_cosetSlice_iff.mp (heq ▸ mem_cosetSlice_iff.mpr ⟨Finset.mem_univ x, hxH⟩)).1
  have hfinish : ∀ (t₂ : ZMod 7) (a₁ : Fin 2 → ZMod 7),
      m t₂ = 7 → (∀ s : ZMod 7, s ≠ 0 → s ≠ 1 → s ≠ t₂ → m s = 0) →
      a₁ ∉ H → (({a₁, (2 : ℕ) • a₁} : Finset (Fin 2 → ZMod 7)) = {c, t₂ • c}) →
      Nat.card H = 7 ∧ a₁ ∉ H ∧ A = @Finset.filter _ (· ∈ H) (Classical.decPred _) A ∪
        (({a₁, (2 : ℕ) • a₁} : Finset (Fin 2 → ZMod 7)) + Hfin) := by
    intro t₂ a₁ ht₂ hzero ha₁ hpair
    refine ⟨hH, ha₁, ?_⟩
    rw [hpair]; ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_add, Finset.mem_insert,
      Finset.mem_singleton, Hfin, Finset.mem_univ, true_and]
    refine ⟨fun hxA ↦ ?_, ?_⟩
    · obtain ⟨s, hsH⟩ := exists_coset_coord hH hc x
      rcases eq_or_ne s 0 with rfl | hs0
      · exact Or.inl ⟨hxA, by simpa using hsH⟩
      rcases eq_or_ne s 1 with rfl | hs1
      · exact Or.inr ⟨c, Or.inl rfl, x - c, by simpa using hsH, add_sub_cancel _ _⟩
      rcases eq_or_ne s t₂ with rfl | hst₂
      · exact Or.inr ⟨s • c, Or.inr rfl, x - s • c, hsH, add_sub_cancel _ _⟩
      exfalso
      have hpos : 0 < m s := Finset.card_pos.mpr ⟨x, mem_cosetSlice_iff.mpr ⟨hxA, hsH⟩⟩
      have h0s := hzero s hs0 hs1 hst₂; omega
    · rintro (⟨hxA, _⟩ | ⟨_, rfl | rfl, y, hyH, rfl⟩)
      · exact hxA
      · exact hfull_mem hm1_eq (c + y) (by simpa using hyH)
      · exact hfull_mem ht₂ (t₂ • c + y) (by simpa using hyH)
  have hs_cases : ∀ s : ZMod 7, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by
    intro s; revert s; decide
  rcases hm24_cases with ⟨hm2_7, hm4_0⟩ | ⟨hm2_0, hm4_7⟩
  · refine ⟨H, c, hfinish 2 c hm2_7 (fun s _ _ _ ↦ ?_) hc (by rw [two_nsmul, two_smul])⟩
    rcases hs_cases s with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | assumption
  · refine ⟨H, (4 : ZMod 7) • c, hfinish 4 ((4 : ZMod 7) • c) hm4_7 (fun s _ _ _ ↦ ?_) ?_ ?_⟩
    · rcases hs_cases s with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | contradiction | assumption
    · intro h4H
      have h2 := (addSubgroupEquivSubmoduleZMod7 H).smul_mem (2 : ZMod 7)
        (mem_addSubgroupEquivSubmoduleZMod7.mpr h4H)
      rw [smul_smul, show (2 : ZMod 7) * 4 = 1 by decide, one_smul,
        mem_addSubgroupEquivSubmoduleZMod7] at h2
      exact hc h2
    · rw [two_nsmul, ← add_smul, show (4 : ZMod 7) + 4 = 1 by decide, one_smul, Finset.pair_comm]

end Papers.arxiv_2211_13678
