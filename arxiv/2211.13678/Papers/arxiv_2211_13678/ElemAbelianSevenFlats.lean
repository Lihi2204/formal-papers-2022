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

public import Papers.arxiv_2211_13678.ElemAbelianSevenBase

/-!
# Flats, $A$-Flats, and Inductive Hyperplane Decomposition in $\mathbb{Z}_7^r$

Formalizes the $r \ge 3$ $A$-flat geometry and inductive hyperplane decomposition in
`Fin r → ZMod 7` from Section 4 of Béla Bajnok and Péter Pál Pach, *On sumsets of nonbases of
maximum size* (`arXiv:2211.13678`, lines 663–673, Theorem 4.5 `\label{thm-Z7r}`).

## Main declarations

- `Papers.arxiv_2211_13678.IsFlatOf`, `Papers.arxiv_2211_13678.IsAFlat`,
  `Papers.arxiv_2211_13678.IsFlatOf.eq_of_isFlatOf`,
  `Papers.arxiv_2211_13678.exists_unique_index_seven_addSubgroup_of_isAFlat`.
- `Papers.arxiv_2211_13678.exists_hyperplane_decomp_zmod_seven_pow`,
  `Papers.arxiv_2211_13678.card_aFlats_zmod_seven_pow`.

## Formalization Notes

None.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2211_13678

local instance instFactPrimeSevenFlats : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. Subgroup Finrank and Coset Finset Infrastructure -/

private noncomputable def rk {r : ℕ} (H : AddSubgroup (Fin r → ZMod 7)) : ℕ :=
  Module.finrank (ZMod 7) (addSubgroupEquivSubmoduleZMod7 H)
private lemma natCard_eq_pow_iff_rk_eq {r k : ℕ} {H : AddSubgroup (Fin r → ZMod 7)} :
    Nat.card H = 7 ^ k ↔ rk H = k :=
  ⟨fun h ↦ (nonempty_addEquiv_fin_zmod_seven_of_card h).1,
    fun h ↦ h ▸ card_addSubgroup_zmod_seven_pow H⟩
private lemma rk_top (r : ℕ) : rk (⊤ : AddSubgroup (Fin r → ZMod 7)) = r := by
  rw [rk, OrderIso.map_top, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
private lemma map_sup_submodule {r : ℕ} (H₁ H₂ : AddSubgroup (Fin r → ZMod 7)) :
    addSubgroupEquivSubmoduleZMod7 (H₁ ⊔ H₂) =
      addSubgroupEquivSubmoduleZMod7 H₁ ⊔ addSubgroupEquivSubmoduleZMod7 H₂ :=
  OrderIso.map_sup addSubgroupEquivSubmoduleZMod7 H₁ H₂
private lemma mem_sup_addSubgroup {r : ℕ} {H₁ H₂ : AddSubgroup (Fin r → ZMod 7)}
    {x : Fin r → ZMod 7} : x ∈ H₁ ⊔ H₂ ↔ ∃ y ∈ H₁, ∃ z ∈ H₂, y + z = x := by
  rw [← mem_addSubgroupEquivSubmoduleZMod7, map_sup_submodule, Submodule.mem_sup]
  simp only [mem_addSubgroupEquivSubmoduleZMod7]
private lemma rk_le_of_le {r : ℕ} {H₁ H₂ : AddSubgroup (Fin r → ZMod 7)} (h : H₁ ≤ H₂) :
    rk H₁ ≤ rk H₂ := Submodule.finrank_mono (addSubgroupEquivSubmoduleZMod7.monotone h)
private lemma eq_of_le_of_rk_eq {r : ℕ} {H₁ H₂ : AddSubgroup (Fin r → ZMod 7)}
    (hle : H₁ ≤ H₂) (hrk : rk H₁ = rk H₂) : H₁ = H₂ :=
  addSubgroupEquivSubmoduleZMod7.injective
    (Submodule.eq_of_le_of_finrank_eq (addSubgroupEquivSubmoduleZMod7.monotone hle) hrk)
private lemma eq_top_of_rk_eq {r : ℕ} {H : AddSubgroup (Fin r → ZMod 7)} (hrk : rk H = r) :
    H = ⊤ := eq_of_le_of_rk_eq le_top (hrk.trans (rk_top r).symm)
private lemma rk_lt_rk_sup_of_not_le {r : ℕ} {H K : AddSubgroup (Fin r → ZMod 7)}
    (hnot : ¬ K ≤ H) : rk H < rk (H ⊔ K) :=
  lt_of_le_of_ne (rk_le_of_le le_sup_left) fun heq ↦
    hnot (le_sup_right.trans_eq (eq_of_le_of_rk_eq le_sup_left heq).symm)
private lemma sup_eq_of_rk_eq {r d : ℕ} {K₁ K₂ M : AddSubgroup (Fin r → ZMod 7)}
    (hK₁ : K₁ ≤ M) (hK₂ : K₂ ≤ M) (hr₁ : rk K₁ = d) (hr₂ : rk K₂ = d) (hM : rk M = d + 1)
    (hne : K₁ ≠ K₂) : K₁ ⊔ K₂ = M := by
  have hlt := rk_lt_rk_sup_of_not_le fun hle : K₂ ≤ K₁ ↦
    hne (eq_of_le_of_rk_eq hle (hr₂.trans hr₁.symm)).symm
  have hle_M := rk_le_of_le (sup_le hK₁ hK₂)
  exact eq_of_le_of_rk_eq (sup_le hK₁ hK₂) (by omega)
private def spanSub {r : ℕ} (x : Fin r → ZMod 7) : AddSubgroup (Fin r → ZMod 7) :=
  (ZMod 7 ∙ x).toAddSubgroup
private lemma spanSub_le_iff {r : ℕ} {x : Fin r → ZMod 7} {M : AddSubgroup (Fin r → ZMod 7)} :
    spanSub x ≤ M ↔ x ∈ M := by
  refine ⟨fun h ↦ h (Submodule.mem_span_singleton_self x), fun hx z hz ↦ ?_⟩
  rw [← mem_addSubgroupEquivSubmoduleZMod7] at hx ⊢
  exact ((Submodule.span_singleton_le_iff_mem x _).mpr hx) hz
private lemma rk_sup_spanSub {r : ℕ} {K : AddSubgroup (Fin r → ZMod 7)} {x : Fin r → ZMod 7}
    (hx : x ∉ K) : rk (K ⊔ spanSub x) = rk K + 1 := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ K.zero_mem)
  have hlt := rk_lt_rk_sup_of_not_le (mt spanSub_le_iff.mp hx)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (addSubgroupEquivSubmoduleZMod7 K) (ZMod 7 ∙ x)
  have hsup_eq : addSubgroupEquivSubmoduleZMod7 K ⊔ (ZMod 7 ∙ x) =
      addSubgroupEquivSubmoduleZMod7 (K ⊔ spanSub x) := by
    rw [map_sup_submodule, spanSub, addSubgroupEquivSubmoduleZMod7_toAddSubgroup]
  rw [hsup_eq, ← rk, ← rk, finrank_span_singleton hx0] at hsum; omega
private lemma smul_mem_addSubgroup {r : ℕ} (H : AddSubgroup (Fin r → ZMod 7)) (t : ZMod 7)
    {x : Fin r → ZMod 7} (hx : x ∈ H) : t • x ∈ H :=
  mem_addSubgroupEquivSubmoduleZMod7.mp
    ((addSubgroupEquivSubmoduleZMod7 H).smul_mem t (mem_addSubgroupEquivSubmoduleZMod7.mpr hx))
private lemma two_smul_eq_two_nsmul {V : Type*} [AddCommGroup V] [Module (ZMod 7) V] (x : V) :
    (2 : ZMod 7) • x = (2 : ℕ) • x := by
  rw [show (2 : ZMod 7) = 1 + 1 from rfl, add_smul, one_smul, two_nsmul]
private lemma three_nsmul_eq {G : Type*} [AddCommMonoid G] [DecidableEq G] (B : Finset G) :
    (3 : ℕ) • B = B + B + B := by rw [succ_nsmul, succ_nsmul, one_nsmul]
private lemma smul_coord_unique {r : ℕ} {H : AddSubgroup (Fin r → ZMod 7)}
    {c x : Fin r → ZMod 7} (hc : c ∉ H) {t s : ZMod 7}
    (ht : x - t • c ∈ H) (hs : x - s • c ∈ H) : s = t := by
  by_contra hne; refine hc ?_
  have hmem : (t - s) • c ∈ H := by convert H.sub_mem hs ht using 1; rw [sub_smul]; abel
  have hc_mem := smul_mem_addSubgroup H (t - s)⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hne)), one_smul] at hc_mem
private lemma exists_smul_coord_of_sup_eq {r : ℕ} {K M : AddSubgroup (Fin r → ZMod 7)}
    {c x : Fin r → ZMod 7} (hsup : K ⊔ spanSub c = M) (hx : x ∈ M) :
    ∃ t : ZMod 7, x - t • c ∈ K := by
  rw [← hsup, mem_sup_addSubgroup] at hx; obtain ⟨k, hk, z, hz, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (show z ∈ ZMod 7 ∙ c from hz)
  exact ⟨t, by simpa using hk⟩
private lemma exists_sub_emb {r d : ℕ} {H : AddSubgroup (Fin r → ZMod 7)}
    (hH : Nat.card H = 7 ^ d) : ∃ j : (Fin d → ZMod 7) →+ (Fin r → ZMod 7),
      Function.Injective j ∧ ∀ x, x ∈ H ↔ ∃ u, j u = x := by
  obtain ⟨_, ⟨eH⟩⟩ := nonempty_addEquiv_fin_zmod_seven_of_card hH
  exact ⟨H.subtype.comp eH.symm.toAddMonoidHom, H.subtype_injective.comp eH.symm.injective,
    fun x ↦ ⟨fun hx ↦ ⟨eH ⟨x, hx⟩, by simp⟩, fun ⟨u, hu⟩ ↦ hu ▸ (eH.symm u).2⟩⟩
private lemma natCard_map_of_injective {G₁ G₂ : Type*} [AddGroup G₁] [AddGroup G₂]
    {j : G₁ →+ G₂} (hj : Function.Injective j) (K : AddSubgroup G₁) :
    Nat.card (K.map j) = Nat.card K :=
  Nat.card_congr ⟨fun z ↦ ⟨_, (AddSubgroup.mem_map.mp z.2).choose_spec.1⟩,
    fun u ↦ ⟨j u, AddSubgroup.mem_map_of_mem j u.2⟩,
    fun z ↦ Subtype.ext (AddSubgroup.mem_map.mp z.2).choose_spec.2,
    fun u ↦ Subtype.ext (hj (AddSubgroup.mem_map.mp
      (AddSubgroup.mem_map_of_mem j u.2)).choose_spec.2)⟩
private lemma sum_zmod_seven (f : ZMod 7 → ℕ) :
    (∑ s : ZMod 7, f s) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [show (Finset.univ : Finset (ZMod 7)) = {0, 1, 2, 3, 4, 5, 6} by decide]
  (repeat rw [Finset.sum_insert (by decide)]); rw [Finset.sum_singleton]; omega
private lemma eq_max_of_sum_eq {x y M m : ℕ} (hx : x ≤ M) (hy : y ≤ M)
    (hM : M = ((7 ^ m - 1) / 6) * 7) (hsum : 2 + x + y = (7 * 7 ^ m - 1) / 3) :
    x = M ∧ y = M := by
  have hmod : (7 ^ m) % 6 = 1 := by rw [Nat.pow_mod]; simp
  have hpos : 1 ≤ 7 ^ m := Nat.one_le_pow _ _ (by decide)
  omega

private noncomputable def subFinset {r : ℕ} (K : AddSubgroup (Fin r → ZMod 7)) :
    Finset (Fin r → ZMod 7) := @Finset.filter _ (· ∈ K) (Classical.decPred _) Finset.univ
private noncomputable def cosetFinset {r : ℕ} (x : Fin r → ZMod 7)
    (K : AddSubgroup (Fin r → ZMod 7)) : Finset (Fin r → ZMod 7) :=
  @Finset.filter _ (fun z ↦ z - x ∈ K) (Classical.decPred _) Finset.univ
private lemma mem_subFinset {r : ℕ} {K : AddSubgroup (Fin r → ZMod 7)} {z : Fin r → ZMod 7} :
    z ∈ subFinset K ↔ z ∈ K := by simp [subFinset]
private lemma mem_cosetFinset {r : ℕ} {x z : Fin r → ZMod 7} {K : AddSubgroup (Fin r → ZMod 7)} :
    z ∈ cosetFinset x K ↔ z - x ∈ K := by simp [cosetFinset]
private lemma self_mem_cosetFinset {r : ℕ} (x : Fin r → ZMod 7)
    (K : AddSubgroup (Fin r → ZMod 7)) : x ∈ cosetFinset x K := by simp [mem_cosetFinset]
private lemma cosetFinset_zero {r : ℕ} (K : AddSubgroup (Fin r → ZMod 7)) :
    cosetFinset 0 K = subFinset K := by ext z; simp [mem_cosetFinset, mem_subFinset]
private lemma cosetFinset_top {r : ℕ} (x : Fin r → ZMod 7) :
    cosetFinset x ⊤ = Finset.univ := by ext z; simp [mem_cosetFinset]
private lemma singleton_add_subFinset {r : ℕ} (x : Fin r → ZMod 7)
    (K : AddSubgroup (Fin r → ZMod 7)) :
    ({x} : Finset (Fin r → ZMod 7)) + subFinset K = cosetFinset x K := by
  ext z; simp only [Finset.mem_add, Finset.mem_singleton, mem_subFinset, mem_cosetFinset]
  exact ⟨fun ⟨_, rfl, k, hk, hxk⟩ ↦ by rw [← hxk]; simpa using hk,
    fun hz ↦ ⟨x, rfl, z - x, hz, add_sub_cancel x z⟩⟩
private lemma pair_add_subFinset {r : ℕ} (c : Fin r → ZMod 7)
    (K : AddSubgroup (Fin r → ZMod 7)) :
    ({c, (2 : ℕ) • c} : Finset (Fin r → ZMod 7)) + subFinset K =
      cosetFinset c K ∪ cosetFinset ((2 : ZMod 7) • c) K := by
  rw [← Finset.singleton_union, Finset.union_add, singleton_add_subFinset,
    singleton_add_subFinset, two_smul_eq_two_nsmul]
private lemma card_cosetFinset {r : ℕ} (x : Fin r → ZMod 7)
    (K : AddSubgroup (Fin r → ZMod 7)) : #(cosetFinset x K) = Nat.card K := by
  classical
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.card_bij (fun z hz ↦ ⟨z - x, mem_cosetFinset.mp hz⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ sub_left_inj.mp (congrArg Subtype.val h)) ?_
  rintro ⟨k, hk⟩ _; exact ⟨k + x, mem_cosetFinset.mpr (by simpa using hk),
    Subtype.ext (add_sub_cancel_right k x)⟩
private lemma card_subFinset {r : ℕ} (K : AddSubgroup (Fin r → ZMod 7)) :
    #(subFinset K) = Nat.card K := by rw [← cosetFinset_zero, card_cosetFinset]
private lemma cosetFinset_eq_iff {r : ℕ} {x y : Fin r → ZMod 7}
    {K : AddSubgroup (Fin r → ZMod 7)} :
    cosetFinset x K = cosetFinset y K ↔ x - y ∈ K := by
  refine ⟨fun h ↦ mem_cosetFinset.mp (h ▸ self_mem_cosetFinset x K), fun hxy ↦ ?_⟩
  ext z; simp only [mem_cosetFinset]
  exact ⟨fun hz ↦ by convert K.add_mem hz hxy using 1; abel,
    fun hz ↦ by convert K.sub_mem hz hxy using 1; abel⟩
private lemma disjoint_cosetFinset_of_ne {r : ℕ} {x y : Fin r → ZMod 7}
    {K : AddSubgroup (Fin r → ZMod 7)} (hne : cosetFinset x K ≠ cosetFinset y K) :
    Disjoint (cosetFinset x K) (cosetFinset y K) := by
  rw [Finset.disjoint_left]; intro z hzx hzy; refine hne (cosetFinset_eq_iff.mpr ?_)
  convert K.sub_mem (mem_cosetFinset.mp hzy) (mem_cosetFinset.mp hzx) using 1; abel
private lemma eq_of_cosetFinset_eq {r : ℕ} {x₁ x₂ : Fin r → ZMod 7}
    {K₁ K₂ : AddSubgroup (Fin r → ZMod 7)} (h : cosetFinset x₁ K₁ = cosetFinset x₂ K₂) :
    K₁ = K₂ := by
  have hx₁ : x₁ - x₂ ∈ K₂ := mem_cosetFinset.mp (h ▸ self_mem_cosetFinset x₁ K₁)
  have hsame : cosetFinset x₁ K₁ = cosetFinset x₁ K₂ := h.trans (cosetFinset_eq_iff.mpr hx₁).symm
  ext k; simpa [mem_cosetFinset] using Finset.ext_iff.mp hsame (x₁ + k)
private lemma cosetFinset_add {r : ℕ} (x₁ x₂ : Fin r → ZMod 7)
    (K₁ K₂ : AddSubgroup (Fin r → ZMod 7)) :
    cosetFinset x₁ K₁ + cosetFinset x₂ K₂ = cosetFinset (x₁ + x₂) (K₁ ⊔ K₂) := by
  ext w; simp only [Finset.mem_add, mem_cosetFinset, mem_sup_addSubgroup]
  refine ⟨fun ⟨z₁, hz₁, z₂, hz₂, hzw⟩ ↦ ⟨z₁ - x₁, hz₁, z₂ - x₂, hz₂, by rw [← hzw]; abel⟩,
    fun ⟨k₁, hk₁, k₂, hk₂, hsum⟩ ↦ ⟨x₁ + k₁, by simpa using hk₁, x₂ + k₂, by simpa using hk₂, ?_⟩⟩
  calc (x₁ + k₁) + (x₂ + k₂) = (x₁ + x₂) + (k₁ + k₂) := by abel
    _ = w := by rw [hsum, add_sub_cancel]
private lemma cosetFinset_subset_cosetFinset {r : ℕ} {x y : Fin r → ZMod 7}
    {K H : AddSubgroup (Fin r → ZMod 7)} (hKH : K ≤ H) (hxy : x - y ∈ H) :
    cosetFinset x K ⊆ cosetFinset y H := fun z hz ↦ by
  rw [mem_cosetFinset] at hz ⊢; convert H.add_mem (hKH hz) hxy using 1; abel
private lemma mem_of_mem_cosetFinset {r : ℕ} {x z : Fin r → ZMod 7}
    {K M : AddSubgroup (Fin r → ZMod 7)} (hKM : K ≤ M) (hxM : x ∈ M) (hz : z ∈ cosetFinset x K) :
    z ∈ M := by convert M.add_mem (hKM (mem_cosetFinset.mp hz)) hxM using 1; abel
private noncomputable def cosetsIn {r : ℕ} (K : AddSubgroup (Fin r → ZMod 7))
    (C : Finset (Fin r → ZMod 7)) : Finset (Finset (Fin r → ZMod 7)) :=
  C.image fun x ↦ cosetFinset x K
private lemma biUnion_cosetsIn_eq {r : ℕ} {y : Fin r → ZMod 7}
    {K H : AddSubgroup (Fin r → ZMod 7)} (hKH : K ≤ H) :
    (cosetsIn K (cosetFinset y H)).biUnion id = cosetFinset y H := by
  ext z; simp only [cosetsIn, Finset.mem_biUnion, Finset.mem_image, id_eq]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hz⟩ ↦
    cosetFinset_subset_cosetFinset hKH (mem_cosetFinset.mp hx) hz,
    fun hz ↦ ⟨cosetFinset z K, ⟨z, hz, rfl⟩, self_mem_cosetFinset z K⟩⟩
private lemma card_cosetsIn_mul {r : ℕ} {y : Fin r → ZMod 7}
    {K H : AddSubgroup (Fin r → ZMod 7)} (hKH : K ≤ H) :
    #(cosetsIn K (cosetFinset y H)) * Nat.card K = Nat.card H := by
  have hdisj : Set.PairwiseDisjoint (cosetsIn K (cosetFinset y H) : Set (Finset (Fin r → ZMod 7)))
      id := fun F₁ hF₁ F₂ hF₂ hne ↦ by
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hF₁
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hF₂; exact disjoint_cosetFinset_of_ne hne
  calc #(cosetsIn K (cosetFinset y H)) * Nat.card K
      = ∑ _ ∈ cosetsIn K (cosetFinset y H), Nat.card K := by rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ F ∈ cosetsIn K (cosetFinset y H), #F := Finset.sum_congr rfl fun F hF ↦ by
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hF; exact (card_cosetFinset x K).symm
    _ = #((cosetsIn K (cosetFinset y H)).biUnion id) := (Finset.card_biUnion hdisj).symm
    _ = Nat.card H := by rw [biUnion_cosetsIn_eq hKH, card_cosetFinset]

/-! ### 2. Flats, $A$-Flats, and Unique Index-`7` Envelopes -/

/-- A finset `F ⊆ Fin r → ZMod 7` is a flat of type `K` if `K` has cardinality `7 ^ (r - 2)` and
`F` is a coset `{x} + K`. -/
def IsFlatOf {r : ℕ} (K : AddSubgroup (Fin r → ZMod 7)) (F : Finset (Fin r → ZMod 7)) : Prop :=
  Nat.card K = 7 ^ (r - 2) ∧ ∃ x : Fin r → ZMod 7,
    F = ({x} : Finset (Fin r → ZMod 7)) + @Finset.filter _ (· ∈ K) (Classical.decPred _) Finset.univ
private lemma isFlatOf_iff_cosetFinset {r : ℕ} {K : AddSubgroup (Fin r → ZMod 7)}
    {F : Finset (Fin r → ZMod 7)} :
    IsFlatOf K F ↔ rk K = r - 2 ∧ ∃ x : Fin r → ZMod 7, F = cosetFinset x K := by
  rw [IsFlatOf, natCard_eq_pow_iff_rk_eq]
  exact and_congr_right' (exists_congr fun x ↦ by rw [← singleton_add_subFinset, subFinset])

/-- Every flat uniquely determines its underlying subgroup type `K`. -/
theorem IsFlatOf.eq_of_isFlatOf {r : ℕ} {K₁ K₂ : AddSubgroup (Fin r → ZMod 7)}
    {F : Finset (Fin r → ZMod 7)} (h₁ : IsFlatOf K₁ F) (h₂ : IsFlatOf K₂ F) : K₁ = K₂ := by
  obtain ⟨_, x₁, rfl⟩ := isFlatOf_iff_cosetFinset.mp h₁
  obtain ⟨_, x₂, hF⟩ := isFlatOf_iff_cosetFinset.mp h₂; exact eq_of_cosetFinset_eq hF

/-- An `A`-flat in `Fin r → ZMod 7` is a flat of some subgroup `K` of cardinality `7 ^ (r - 2)`
that is contained in `A`. -/
def IsAFlat {r : ℕ} (A F : Finset (Fin r → ZMod 7)) : Prop :=
  ∃ K : AddSubgroup (Fin r → ZMod 7), IsFlatOf K F ∧ F ⊆ A
private noncomputable def aFlats {r : ℕ} (A : Finset (Fin r → ZMod 7)) :
    Finset (Finset (Fin r → ZMod 7)) :=
  @Finset.filter _ (IsAFlat A) (Classical.decPred _) Finset.univ
private lemma mem_aFlats_iff {r : ℕ} {A F : Finset (Fin r → ZMod 7)} :
    F ∈ aFlats A ↔ IsAFlat A F := by simp [aFlats]
private lemma cosetFinset_sub_le_iff {r : ℕ} {x : Fin r → ZMod 7}
    {K M : AddSubgroup (Fin r → ZMod 7)} :
    (∀ z ∈ cosetFinset x K, z ∈ M) ↔ K ⊔ spanSub x ≤ M := by
  rw [sup_le_iff, spanSub_le_iff]
  refine ⟨fun h ↦ ⟨fun k hk ↦ ?_, h x (self_mem_cosetFinset x K)⟩,
    fun ⟨hKM, hxM⟩ z hz ↦ mem_of_mem_cosetFinset hKM hxM hz⟩
  have hxk : x + k ∈ M := h (x + k) (mem_cosetFinset.mpr (by simpa using hk))
  convert M.sub_mem hxk (h x (self_mem_cosetFinset x K)) using 1; abel

/-- For `3 ≤ r` and `0 ∉ 3 • A`, every `A`-flat `F` is contained in a unique additive subgroup `M`
of cardinality `7 ^ (r - 1)`. -/
theorem exists_unique_index_seven_addSubgroup_of_isAFlat {r : ℕ} (hr : 3 ≤ r)
    {A F : Finset (Fin r → ZMod 7)} (h0 : (0 : Fin r → ZMod 7) ∉ 3 • A) (hF : IsAFlat A F) :
    ∃! M : AddSubgroup (Fin r → ZMod 7), Nat.card M = 7 ^ (r - 1) ∧ ∀ z ∈ F, z ∈ M := by
  have h0A := zero_notMem_of_zero_notMem_three_nsmul h0
  obtain ⟨K, hKF, hFA⟩ := hF; obtain ⟨hrkK, x, rfl⟩ := isFlatOf_iff_cosetFinset.mp hKF
  have hxK : x ∉ K := fun hx ↦ h0A (hFA (mem_cosetFinset.mpr (by simpa using K.neg_mem hx)))
  have hrk_sup : rk (K ⊔ spanSub x) = r - 1 := by rw [rk_sup_spanSub hxK, hrkK]; omega
  exact ⟨K ⊔ spanSub x, ⟨natCard_eq_pow_iff_rk_eq.mpr hrk_sup, cosetFinset_sub_le_iff.mpr le_rfl⟩,
    fun M ⟨hM_card, hFM⟩ ↦ (eq_of_le_of_rk_eq (cosetFinset_sub_le_iff.mp hFM)
      (hrk_sup.trans (natCard_eq_pow_iff_rk_eq.mp hM_card).symm)).symm⟩

/-! ### 3. Inductive $A$-Flat Count and Hyperplane Decomposition -/

private lemma card_subgroups_le_eq {r d : ℕ} (hd : 1 ≤ d) {H : AddSubgroup (Fin r → ZMod 7)}
    (hH : Nat.card H = 7 ^ d) :
    #(@Finset.filter _ (fun K : AddSubgroup (Fin r → ZMod 7) ↦ K ≤ H ∧ Nat.card K = 7 ^ (d - 1))
      (Classical.decPred _) Finset.univ) = (7 ^ d - 1) / 6 := by
  obtain ⟨j, hj_inj, hj_iff⟩ := exists_sub_emb hH
  rw [← card_index_seven_subgroups_zmod_seven_pow hd]; symm
  refine Finset.card_bij (fun K' _ ↦ K'.map j) ?_ ?_ ?_
  · intro K' hK'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK' ⊢
    refine ⟨fun z hz ↦ ?_, (natCard_map_of_injective hj_inj K').trans hK'⟩
    obtain ⟨u, _, rfl⟩ := AddSubgroup.mem_map.mp hz; exact (hj_iff _).mpr ⟨u, rfl⟩
  · intro K₁' _ K₂' _ heq; ext u
    simpa [AddSubgroup.mem_map, hj_inj.eq_iff] using SetLike.ext_iff.mp heq (j u)
  · intro K hK; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK
    have hmap_eq : (K.comap j).map j = K := by
      ext x; simp only [AddSubgroup.mem_map, AddSubgroup.mem_comap]
      exact ⟨fun ⟨_, hu, hux⟩ ↦ hux ▸ hu, fun hxK ↦
        let ⟨u, hu⟩ := (hj_iff x).mp (hK.1 hxK); ⟨u, hu.symm ▸ hxK, hu⟩⟩
    exact ⟨K.comap j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [← natCard_map_of_injective hj_inj, hmap_eq, hK.2]⟩, hmap_eq⟩

private def HypDecompAt (m : ℕ) : Prop :=
  ∀ {B : Finset (Fin m → ZMod 7)}, #B = (7 ^ m - 1) / 3 → (0 : Fin m → ZMod 7) ∉ 3 • B →
    ∃ (L : AddSubgroup (Fin m → ZMod 7)) (b : Fin m → ZMod 7), Nat.card L = 7 ^ (m - 1) ∧ b ∉ L ∧
      B = @Finset.filter _ (· ∈ L) (Classical.decPred _) B ∪
        (({b, 2 • b} : Finset (Fin m → ZMod 7)) +
          @Finset.filter _ (· ∈ L) (Classical.decPred _) Finset.univ)

private lemma aFlats_in_hyperplane_of_ih {m : ℕ} (hm : 2 ≤ m) (ih : HypDecompAt m)
    {A : Finset (Fin (m + 1) → ZMod 7)} (hA : #A = (7 ^ (m + 1) - 1) / 3)
    (h0 : (0 : Fin (m + 1) → ZMod 7) ∉ 3 • A)
    {M : AddSubgroup (Fin (m + 1) → ZMod 7)} (hM : Nat.card M = 7 ^ m) :
    #((aFlats A).filter fun F ↦ F ⊆ subFinset M) = 2 := by
  have h0A := zero_notMem_of_zero_notMem_three_nsmul h0
  have hrkM : rk M = m := natCard_eq_pow_iff_rk_eq.mp hM
  obtain ⟨j, hj_inj, hj_iff⟩ := exists_sub_emb hM
  have hj_mem : ∀ u, j u ∈ M := fun u ↦ (hj_iff _).mpr ⟨u, rfl⟩
  let B : Finset (Fin m → ZMod 7) := Finset.univ.filter fun u ↦ j u ∈ A
  have hB_card : #B = (7 ^ m - 1) / 3 := by
    have hbij : #B = #(@Finset.filter _ (· ∈ M) (Classical.decPred _) A) := by
      refine Finset.card_bij (fun u _ ↦ j u)
        (fun u hu ↦ (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
          ⟨(Finset.mem_filter.mp hu).2, hj_mem u⟩) (fun _ _ _ _ h ↦ hj_inj h) fun x hx ↦ ?_
      rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx with ⟨hxA, hxM⟩
      obtain ⟨u, rfl⟩ := (hj_iff x).mp hxM
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hxA⟩, rfl⟩
    rw [hbij, card_filter_mem_addSubgroup_eq hA h0 M, hM]
  have h0B : (0 : Fin m → ZMod 7) ∉ (3 : ℕ) • B := by
    rw [three_nsmul_eq]; intro hmem
    obtain ⟨w, hw, u₃, hu₃, hw₃⟩ := Finset.mem_add.mp hmem
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Finset.mem_add.mp hw; refine h0 ?_; rw [three_nsmul_eq]
    exact Finset.mem_add.mpr ⟨j u₁ + j u₂, Finset.mem_add.mpr
      ⟨j u₁, (Finset.mem_filter.mp hu₁).2, j u₂, (Finset.mem_filter.mp hu₂).2, rfl⟩,
      j u₃, (Finset.mem_filter.mp hu₃).2, by simpa [map_add] using congrArg j hw₃⟩
  obtain ⟨L', b', hL'_card, hb'L', hB_eq⟩ := ih hB_card h0B
  let L := L'.map j; let b := j b'
  have hLM : L ≤ M := fun z hz ↦ by obtain ⟨u, _, rfl⟩ := AddSubgroup.mem_map.mp hz; exact hj_mem u
  have hbM : b ∈ M := hj_mem b'
  have hbL : b ∉ L := fun hb ↦ by
    obtain ⟨u, huL', hub⟩ := AddSubgroup.mem_map.mp hb; exact hb'L' (hj_inj hub ▸ huL')
  have hrkL := natCard_eq_pow_iff_rk_eq.mp ((natCard_map_of_injective hj_inj L').trans hL'_card)
  have hjL : ∀ v, j v ∈ L ↔ v ∈ L' := fun v ↦ by simp [L, AddSubgroup.mem_map, hj_inj.eq_iff]
  have hAM_iff : ∀ x ∈ M, x ∈ A ↔
      (x ∈ A ∧ x ∈ L) ∨ x - b ∈ L ∨ x - (2 : ZMod 7) • b ∈ L := by
    intro x hxM; obtain ⟨u, rfl⟩ := (hj_iff x).mp hxM
    have hmemB := Finset.ext_iff.mp hB_eq u
    have hpair := Finset.ext_iff.mp (pair_add_subFinset b' L') u
    simp only [B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hmemB
    rw [show ({b', 2 • b'} : Finset _) + @Finset.filter _ (· ∈ L') (Classical.decPred _)
      Finset.univ = ({b', (2 : ℕ) • b'} : Finset _) + subFinset L' from rfl, hpair] at hmemB
    simp only [Finset.mem_union, mem_cosetFinset] at hmemB
    rwa [← hjL u, ← hjL (u - b'), ← hjL (u - (2 : ZMod 7) • b'), map_sub, map_sub,
      two_smul_eq_two_nsmul b', map_nsmul, ← two_smul_eq_two_nsmul] at hmemB
  have hF₁_sub : cosetFinset b L ⊆ A := fun z hz ↦
    (hAM_iff z (mem_of_mem_cosetFinset hLM hbM hz)).mpr (Or.inr (Or.inl (mem_cosetFinset.mp hz)))
  have hF₂_sub : cosetFinset ((2 : ZMod 7) • b) L ⊆ A := fun z hz ↦
    (hAM_iff z (mem_of_mem_cosetFinset hLM (smul_mem_addSubgroup M 2 hbM) hz)).mpr
      (Or.inr (Or.inr (mem_cosetFinset.mp hz)))
  have hsup_Lb : L ⊔ spanSub b = M := eq_of_le_of_rk_eq
    (sup_le hLM (spanSub_le_iff.mpr hbM)) (by rw [rk_sup_spanSub hbL, hrkL, hrkM]; omega)
  have hfilter_eq : ((aFlats A).filter fun F ↦ F ⊆ subFinset M) =
      {cosetFinset b L, cosetFinset ((2 : ZMod 7) • b) L} := by
    ext F; simp only [Finset.mem_filter, mem_aFlats_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨K, hKF, hFA⟩, hFM⟩; obtain ⟨hrkK, x, rfl⟩ := isFlatOf_iff_cosetFinset.mp hKF
      have hKM_sub := cosetFinset_sub_le_iff.mp fun z hz ↦ mem_subFinset.mp (hFM hz)
      have hKM : K ≤ M := le_sup_left.trans hKM_sub
      have hxM : x ∈ M := spanSub_le_iff.mp (le_sup_right.trans hKM_sub)
      rcases eq_or_ne K L with rfl | hKL
      · obtain ⟨t, htL⟩ := exists_smul_coord_of_sup_eq hsup_Lb hxM
        rw [cosetFinset_eq_iff.mpr htL] at hFA ⊢
        rcases (hAM_iff (t • b) (smul_mem_addSubgroup M t hbM)).mp
            (hFA (self_mem_cosetFinset (t • b) L)) with ⟨_, ht0⟩ | ht1 | ht2
        · rw [smul_coord_unique hbL (by simpa using ht0 : t • b - (0 : ZMod 7) • b ∈ L)
            (by simp : t • b - t • b ∈ L)] at hFA
          exact absurd (hFA (by simpa using self_mem_cosetFinset 0 L)) h0A
        · left; rw [smul_coord_unique hbL (by simpa using ht1 : t • b - (1 : ZMod 7) • b ∈ L)
            (by simp : t • b - t • b ∈ L), one_smul]
        · right; rw [(smul_coord_unique hbL ht2 (by simp : t • b - t • b ∈ L)).symm]
      · have hsup_KL : K ⊔ L = M := sup_eq_of_rk_eq hKM hLM hrkK hrkL (by omega) hKL
        obtain ⟨k, hkK, l, hlL, hkl⟩ := mem_sup_addSubgroup.mp
          (hsup_KL.symm ▸ M.sub_mem (smul_mem_addSubgroup M 3 hbM) hxM)
        have hzK : x + k ∈ cosetFinset x K := mem_cosetFinset.mpr (by simpa using hkK)
        have hz3 : (x + k) - (3 : ZMod 7) • b ∈ L := by
          convert L.neg_mem hlL using 1
          calc (x + k) - (3 : ZMod 7) • b = k - ((3 : ZMod 7) • b - x) := by abel
            _ = -l := by rw [← hkl]; abel
        rcases (hAM_iff (x + k) (mem_subFinset.mp (hFM hzK))).mp (hFA hzK) with
          ⟨_, hz0⟩ | hz1 | hz2
        · exact absurd (smul_coord_unique hbL hz3 (by simpa using hz0 : _ - (0 : ZMod 7) • b ∈ L))
            (by decide)
        · exact absurd (smul_coord_unique hbL hz3 (by simpa using hz1 : _ - (1 : ZMod 7) • b ∈ L))
            (by decide)
        · exact absurd (smul_coord_unique hbL hz3 hz2) (by decide)
    · rintro (rfl | rfl)
      · exact ⟨⟨L, isFlatOf_iff_cosetFinset.mpr ⟨hrkL, b, rfl⟩, hF₁_sub⟩,
          fun z hz ↦ mem_subFinset.mpr (mem_of_mem_cosetFinset hLM hbM hz)⟩
      · exact ⟨⟨L, isFlatOf_iff_cosetFinset.mpr ⟨hrkL, (2 : ZMod 7) • b, rfl⟩, hF₂_sub⟩,
          fun z hz ↦ mem_subFinset.mpr
            (mem_of_mem_cosetFinset hLM (smul_mem_addSubgroup M 2 hbM) hz)⟩
  have hne_pair : cosetFinset b L ≠ cosetFinset ((2 : ZMod 7) • b) L := fun heq ↦ by
    have hdiff := cosetFinset_eq_iff.mp heq.symm
    rw [two_smul_eq_two_nsmul, two_nsmul, add_sub_cancel_left] at hdiff; exact hbL hdiff
  rw [hfilter_eq, Finset.card_pair hne_pair]

private lemma card_aFlats_of_ih {m : ℕ} (hm : 2 ≤ m) (ih : HypDecompAt m)
    {A : Finset (Fin (m + 1) → ZMod 7)} (hA : #A = (7 ^ (m + 1) - 1) / 3)
    (h0 : (0 : Fin (m + 1) → ZMod 7) ∉ 3 • A) : #(aFlats A) = (7 ^ (m + 1) - 1) / 3 := by
  let Hyps := Finset.univ.filter fun M : AddSubgroup (Fin (m + 1) → ZMod 7) ↦ Nat.card M = 7 ^ m
  let slice (M : AddSubgroup (Fin (m + 1) → ZMod 7)) :=
    (aFlats A).filter fun F ↦ F ⊆ subFinset M
  have hbi : aFlats A = Hyps.biUnion slice := by
    ext F; simp only [Hyps, slice, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hF ↦ ?_, fun ⟨_, _, hF, _⟩ ↦ hF⟩
    obtain ⟨M, ⟨hM_card, hFM⟩, _⟩ := exists_unique_index_seven_addSubgroup_of_isAFlat
      (by omega : 3 ≤ m + 1) h0 (mem_aFlats_iff.mp hF)
    exact ⟨M, hM_card, hF, fun z hz ↦ mem_subFinset.mpr (hFM z hz)⟩
  have hdisj : Set.PairwiseDisjoint (Hyps : Set _) slice := by
    intro M₁ hM₁ M₂ hM₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro F hF₁ hF₂
    rcases Finset.mem_filter.mp hF₁ with ⟨hFA, hFM₁⟩
    rcases Finset.mem_filter.mp hF₂ with ⟨_, hFM₂⟩
    obtain ⟨M, _, huniq⟩ := exists_unique_index_seven_addSubgroup_of_isAFlat
      (by omega : 3 ≤ m + 1) h0 (mem_aFlats_iff.mp hFA)
    have h₁ := huniq M₁ ⟨(Finset.mem_filter.mp hM₁).2, fun z hz ↦ mem_subFinset.mp (hFM₁ hz)⟩
    exact hne (h₁.trans
      (huniq M₂ ⟨(Finset.mem_filter.mp hM₂).2, fun z hz ↦ mem_subFinset.mp (hFM₂ hz)⟩).symm)
  have hcard_Hyps : #Hyps = (7 ^ (m + 1) - 1) / 6 :=
    card_index_seven_subgroups_zmod_seven_pow (r := m + 1) (by omega)
  have hmod : (7 ^ (m + 1)) % 6 = 1 := by rw [Nat.pow_mod]; simp
  have hpos : 1 ≤ 7 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
  rw [hbi, Finset.card_biUnion hdisj, Finset.sum_congr rfl fun M hM ↦
      aFlats_in_hyperplane_of_ih hm ih hA h0 (Finset.mem_filter.mp hM).2,
    Finset.sum_const, smul_eq_mul, hcard_Hyps]; omega

private lemma card_aFlats_of_type_le_48 {m : ℕ} (hm : 2 ≤ m)
    {A : Finset (Fin (m + 1) → ZMod 7)} (h0 : (0 : Fin (m + 1) → ZMod 7) ∉ 3 • A)
    (K : AddSubgroup (Fin (m + 1) → ZMod 7)) :
    #(@Finset.filter _ (fun F ↦ IsFlatOf K F) (Classical.decPred _) (aFlats A)) ≤ 48 := by
  by_cases hK : Nat.card K = 7 ^ (m - 1)
  · have h0A := zero_notMem_of_zero_notMem_three_nsmul h0
    have hsub : @Finset.filter _ (fun F ↦ IsFlatOf K F) (Classical.decPred _) (aFlats A) ⊆
        (cosetsIn K (cosetFinset 0 ⊤)).erase (cosetFinset 0 K) := fun F hF ↦ by
      rcases (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hF with ⟨hFA, hFK⟩
      obtain ⟨_, x, rfl⟩ := isFlatOf_iff_cosetFinset.mp hFK
      refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_,
        Finset.mem_image.mpr ⟨x, by simp [cosetFinset_top], rfl⟩⟩
      exact h0A ((mem_aFlats_iff.mp hFA).choose_spec.2 (heq ▸ self_mem_cosetFinset 0 K))
    have hmul := card_cosetsIn_mul (y := (0 : Fin (m + 1) → ZMod 7)) (le_top : K ≤ ⊤)
    have hpow : 7 ^ (m + 1) = 49 * 7 ^ (m - 1) := by
      conv_lhs => rw [show m + 1 = (m - 1) + 2 by omega]
      rw [pow_add]; ring
    rw [hK, natCard_eq_pow_iff_rk_eq.mpr (rk_top (m + 1)), hpow] at hmul
    have h49 : #(cosetsIn K (cosetFinset 0 ⊤)) = 49 := Nat.mul_right_cancel (by positivity) hmul
    have h0_mem : cosetFinset 0 K ∈ cosetsIn K (cosetFinset 0 ⊤) :=
      Finset.mem_image.mpr ⟨0, by simp [cosetFinset_top], rfl⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem h0_mem, h49] at hle; exact hle
  · rw [@Finset.filter_false_of_mem _ _ (Classical.decPred _) _ fun F _ hFK ↦ hK hFK.1,
      Finset.card_empty]; omega

private lemma zero_mem_three_nsmul_of_sum_univ {r : ℕ} {A F₁ F₂ F₃ : Finset (Fin r → ZMod 7)}
    (h₁ : F₁ ⊆ A) (h₂ : F₂ ⊆ A) (h₃ : F₃ ⊆ A) (huniv : F₁ + F₂ + F₃ = Finset.univ) :
    (0 : Fin r → ZMod 7) ∈ (3 : ℕ) • A := by
  rw [three_nsmul_eq]; have hsub := Finset.add_subset_add (Finset.add_subset_add h₁ h₂) h₃
  rw [huniv] at hsub; exact hsub (Finset.mem_univ 0)

private lemma hyperplane_decomp_of_ih {m : ℕ} (hm : 2 ≤ m) (ih : HypDecompAt m) :
    HypDecompAt (m + 1) := by
  intro A hA h0
  have hcard_af := card_aFlats_of_ih hm ih hA h0
  have hpow_ge : 343 ≤ 7 ^ (m + 1) :=
    (by decide : 343 = 7 ^ 3).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨F₁, hF₁_mem⟩ : (aFlats A).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨K₁, hK₁F₁, hF₁A⟩ := mem_aFlats_iff.mp hF₁_mem
  have hex_F₂ : ∃ F₂ ∈ aFlats A, ¬ IsFlatOf K₁ F₂ := by
    by_contra hall; push Not at hall
    have hsub : aFlats A ⊆
        @Finset.filter _ (fun F ↦ IsFlatOf K₁ F) (Classical.decPred _) (aFlats A) :=
      fun F hF ↦ (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hF, hall F hF⟩
    have hle := (Finset.card_le_card hsub).trans (card_aFlats_of_type_le_48 hm h0 K₁); omega
  obtain ⟨F₂, hF₂_mem, hnotK₁⟩ := hex_F₂; obtain ⟨K₂, hK₂F₂, hF₂A⟩ := mem_aFlats_iff.mp hF₂_mem
  have hK₁₂_ne : K₁ ≠ K₂ := fun heq ↦ hnotK₁ (heq ▸ hK₂F₂)
  obtain ⟨hrkK₁, x₁, hx₁_eq⟩ := isFlatOf_iff_cosetFinset.mp hK₁F₁
  obtain ⟨hrkK₂, x₂, hx₂_eq⟩ := isFlatOf_iff_cosetFinset.mp hK₂F₂
  let H : AddSubgroup (Fin (m + 1) → ZMod 7) := K₁ ⊔ K₂
  have hrkH : rk H = m := by
    have hlt : rk K₁ < rk H := rk_lt_rk_sup_of_not_le fun hle : K₂ ≤ K₁ ↦
      hK₁₂_ne (eq_of_le_of_rk_eq hle (hrkK₂.trans hrkK₁.symm)).symm
    have hle_top : rk H ≤ m + 1 := (rk_le_of_le le_top).trans_eq (rk_top (m + 1))
    by_contra hne_m; refine h0 (zero_mem_three_nsmul_of_sum_univ hF₁A hF₂A hF₂A ?_)
    have hH_top : K₁ ⊔ K₂ = ⊤ := eq_top_of_rk_eq (show rk H = m + 1 by omega)
    rw [hx₁_eq, hx₂_eq, add_assoc, cosetFinset_add, sup_idem, cosetFinset_add, hH_top,
      cosetFinset_top]
  have hH_card : Nat.card H = 7 ^ m := natCard_eq_pow_iff_rk_eq.mpr hrkH
  have hall_le_H : ∀ {K₃ F₃}, IsFlatOf K₃ F₃ → F₃ ⊆ A → K₃ ≤ H := fun {K₃ F₃} hK₃F₃ hF₃A ↦ by
    obtain ⟨hrkK₃, x₃, hx₃_eq⟩ := isFlatOf_iff_cosetFinset.mp hK₃F₃
    by_contra hnot; refine h0 (zero_mem_three_nsmul_of_sum_univ hF₁A hF₂A hF₃A ?_)
    have hlt := rk_lt_rk_sup_of_not_le hnot
    have hle_top : rk (H ⊔ K₃) ≤ m + 1 := (rk_le_of_le le_top).trans_eq (rk_top (m + 1))
    have htop : (K₁ ⊔ K₂) ⊔ K₃ = ⊤ := eq_top_of_rk_eq (show rk (H ⊔ K₃) = m + 1 by omega)
    rw [hx₁_eq, hx₂_eq, hx₃_eq, cosetFinset_add, cosetFinset_add, htop, cosetFinset_top]
  have hex_u₀ : ∃ u₀ : Fin (m + 1) → ZMod 7, u₀ ∉ H := by
    by_contra hall; push Not at hall; have hc := card_subFinset H
    rw [show subFinset H = Finset.univ by ext z; simp [mem_subFinset, hall z], Finset.card_univ,
      Fintype.card_pi, Finset.prod_const, Finset.card_fin, ZMod.card, hH_card] at hc
    exact absurd (Nat.pow_right_injective (by decide : 2 ≤ 7) hc) (by omega)
  obtain ⟨u₀, hu₀⟩ := hex_u₀
  let afSlice (c : Fin (m + 1) → ZMod 7) (s : ZMod 7) :=
    (aFlats A).filter fun F ↦ F ⊆ cosetFinset (s • c) H
  have hpart_af : ∀ {c : Fin (m + 1) → ZMod 7} (hc : c ∉ H),
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (ZMod 7)) : Set (ZMod 7)) (afSlice c) ∧
        (Finset.univ : Finset (ZMod 7)).biUnion (afSlice c) = aFlats A := fun {c} hc ↦ by
    have hsup_c : H ⊔ spanSub c = ⊤ := eq_top_of_rk_eq (by rw [rk_sup_spanSub hc, hrkH])
    refine ⟨fun s₁ _ s₂ _ hne ↦ ?_, ?_⟩
    · rw [Function.onFun, Finset.disjoint_left]; intro F h₁ h₂
      rcases Finset.mem_filter.mp h₁ with ⟨hFA, hFs₁⟩
      rcases Finset.mem_filter.mp h₂ with ⟨_, hFs₂⟩
      obtain ⟨K, hKF, _⟩ := mem_aFlats_iff.mp hFA
      obtain ⟨_, x, rfl⟩ := isFlatOf_iff_cosetFinset.mp hKF
      exact hne (smul_coord_unique hc (mem_cosetFinset.mp (hFs₂ (self_mem_cosetFinset x K)))
        (mem_cosetFinset.mp (hFs₁ (self_mem_cosetFinset x K))))
    · ext F; simp only [afSlice, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      refine ⟨fun ⟨_, hFA, _⟩ ↦ hFA, fun hFA ↦ ?_⟩
      obtain ⟨K, hKF, hFsub⟩ := mem_aFlats_iff.mp hFA
      obtain ⟨hrkK, x, rfl⟩ := isFlatOf_iff_cosetFinset.mp hKF
      obtain ⟨s, hs⟩ := exists_smul_coord_of_sup_eq hsup_c (trivial : x ∈ ⊤)
      exact ⟨s, mem_aFlats_iff.mpr ⟨K, isFlatOf_iff_cosetFinset.mpr ⟨hrkK, x, rfl⟩, hFsub⟩,
        cosetFinset_subset_cosetFinset (hall_le_H hKF hFsub) hs⟩
  have haf0 : ∀ c, #(afSlice c 0) = 2 := fun c ↦ by
    rw [show afSlice c 0 = (aFlats A).filter (fun F ↦ F ⊆ subFinset H) by
      ext F; simp [afSlice, cosetFinset_zero]]
    exact aFlats_in_hyperplane_of_ih hm ih hA h0 hH_card
  have hcosets7 : ∀ {K} (hKH : K ≤ H) (hK : Nat.card K = 7 ^ (m - 1)) (y),
      #(cosetsIn K (cosetFinset y H)) = 7 := fun hKH hK y ↦ by
    have hmul := card_cosetsIn_mul (y := y) hKH
    have hpow : 7 ^ m = 7 * 7 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      rw [pow_succ]; ring
    rw [hK, hH_card, hpow] at hmul; exact Nat.mul_right_cancel (by positivity) hmul
  have hex_t : ∃ (t₁ : ZMod 7) (Fa Fb : Finset (Fin (m + 1) → ZMod 7))
      (Ka Kb : AddSubgroup (Fin (m + 1) → ZMod 7)), t₁ ≠ 0 ∧ Fa ∈ aFlats A ∧ Fb ∈ aFlats A ∧
      Fa ⊆ cosetFinset (t₁ • u₀) H ∧ Fb ⊆ cosetFinset (t₁ • u₀) H ∧
      IsFlatOf Ka Fa ∧ IsFlatOf Kb Fb ∧ Ka ≠ Kb := by
    by_contra hno; push Not at hno
    have haf_le7 : ∀ t ∈ (Finset.univ : Finset (ZMod 7)).erase 0, #(afSlice u₀ t) ≤ 7 := by
      intro t ht; have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
      rcases (afSlice u₀ t).eq_empty_or_nonempty with hemp | ⟨F₀, hF₀⟩; · rw [hemp]; simp
      rcases Finset.mem_filter.mp hF₀ with ⟨hF₀A, hF₀sub⟩
      obtain ⟨K₀, hK₀F₀, hF₀A_sub⟩ := mem_aFlats_iff.mp hF₀A
      have hsub : afSlice u₀ t ⊆ cosetsIn K₀ (cosetFinset (t • u₀) H) := fun F hF ↦ by
        rcases Finset.mem_filter.mp hF with ⟨hFA, hFsub⟩
        obtain ⟨K, hKF, _⟩ := mem_aFlats_iff.mp hFA
        have hKK₀ := hno t F F₀ K K₀ ht0 hFA hF₀A hFsub hF₀sub hKF hK₀F₀; subst hKK₀
        obtain ⟨_, x, rfl⟩ := isFlatOf_iff_cosetFinset.mp hKF
        exact Finset.mem_image.mpr ⟨x, hFsub (self_mem_cosetFinset x K), rfl⟩
      exact (Finset.card_le_card hsub).trans_eq
        (hcosets7 (hall_le_H hK₀F₀ hF₀A_sub) hK₀F₀.1 (t • u₀))
    obtain ⟨hdisj₀, hbi₀⟩ := hpart_af hu₀
    have hsum₀ : #(aFlats A) = ∑ t : ZMod 7, #(afSlice u₀ t) := by
      rw [← hbi₀, Finset.card_biUnion hdisj₀]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod 7)), haf0 u₀] at hsum₀
    have hle42 : ∑ t ∈ (Finset.univ : Finset (ZMod 7)).erase 0, #(afSlice u₀ t) ≤ 42 :=
      (Finset.sum_le_sum haf_le7).trans (by decide)
    omega
  obtain ⟨t₁, Fa, Fb, Ka, Kb, ht₁0, hFaA, hFbA, hFaC, hFbC, hKaFa, hKbFb, hKaKb⟩ := hex_t
  let c₀ : Fin (m + 1) → ZMod 7 := t₁ • u₀
  have hc₀ : c₀ ∉ H := fun hcH ↦ by
    have h := smul_mem_addSubgroup H t₁⁻¹ hcH
    rw [smul_smul, inv_mul_cancel₀ ht₁0, one_smul] at h; exact hu₀ h
  have hC1 : cosetFinset ((1 : ZMod 7) • c₀) H = cosetFinset (t₁ • u₀) H := by rw [one_smul]
  have hKaH : Ka ≤ H := hall_le_H hKaFa (mem_aFlats_iff.mp hFaA).choose_spec.2
  have hFa_subA : Fa ⊆ A := (mem_aFlats_iff.mp hFaA).choose_spec.2
  have hFb_subA : Fb ⊆ A := (mem_aFlats_iff.mp hFbA).choose_spec.2
  have hsum_two_flats : ∀ {s₁ s₂ : ZMod 7} {G₁ G₂ : Finset (Fin (m + 1) → ZMod 7)}
      {L₁ L₂ : AddSubgroup (Fin (m + 1) → ZMod 7)}, IsFlatOf L₁ G₁ → IsFlatOf L₂ G₂ →
      G₁ ⊆ A → G₂ ⊆ A → G₁ ⊆ cosetFinset (s₁ • c₀) H → G₂ ⊆ cosetFinset (s₂ • c₀) H →
      L₁ ≠ L₂ → cosetFinset ((s₁ + s₂) • c₀) H ⊆ A + A := by
    intro s₁ s₂ G₁ G₂ L₁ L₂ hL₁ hL₂ hG₁A hG₂A hG₁C hG₂C hne
    obtain ⟨hrk₁, y₁, rfl⟩ := isFlatOf_iff_cosetFinset.mp hL₁
    obtain ⟨hrk₂, y₂, rfl⟩ := isFlatOf_iff_cosetFinset.mp hL₂
    have hsup := sup_eq_of_rk_eq (hall_le_H hL₁ hG₁A) (hall_le_H hL₂ hG₂A) hrk₁ hrk₂ (by omega) hne
    have hy₁ := mem_cosetFinset.mp (hG₁C (self_mem_cosetFinset y₁ L₁))
    have hy₂ := mem_cosetFinset.mp (hG₂C (self_mem_cosetFinset y₂ L₂))
    have hadd_eq : cosetFinset y₁ L₁ + cosetFinset y₂ L₂ = cosetFinset ((s₁ + s₂) • c₀) H := by
      rw [cosetFinset_add, hsup]; refine cosetFinset_eq_iff.mpr ?_
      rw [add_smul]; convert H.add_mem hy₁ hy₂ using 1; abel
    rw [← hadd_eq]; exact Finset.add_subset_add hG₁A hG₂A
  have hC2_sub : cosetFinset ((2 : ZMod 7) • c₀) H ⊆ A + A := by
    rw [show (2 : ZMod 7) = 1 + 1 by decide]
    exact hsum_two_flats hKaFa hKbFb hFa_subA hFb_subA (hC1.symm ▸ hFaC) (hC1.symm ▸ hFbC) hKaKb
  have hC_succ_sub : ∀ {s : ZMod 7},
      (afSlice c₀ s).Nonempty → cosetFinset ((1 + s) • c₀) H ⊆ A + A := by
    rintro s ⟨F', hF'⟩; rcases Finset.mem_filter.mp hF' with ⟨hF'A, hF'C⟩
    obtain ⟨K', hK'F', hF'subA⟩ := mem_aFlats_iff.mp hF'A
    by_cases hKaK' : Ka = K'
    · subst hKaK'
      exact hsum_two_flats hKbFb hK'F' hFb_subA hF'subA (hC1.symm ▸ hFbC) hF'C hKaKb.symm
    · exact hsum_two_flats hKaFa hK'F' hFa_subA hF'subA (hC1.symm ▸ hFaC) hF'C hKaK'
  have haf_neg_empty : ∀ {u : ZMod 7},
      cosetFinset (u • c₀) H ⊆ A + A → afSlice c₀ (-u) = ∅ := by
    intro u hu; rw [Finset.eq_empty_iff_forall_notMem]; intro F'' hF''
    rcases Finset.mem_filter.mp hF'' with ⟨hF''A, hF''C⟩
    obtain ⟨K'', hK''F'', hF''subA⟩ := mem_aFlats_iff.mp hF''A
    obtain ⟨_, y, rfl⟩ := isFlatOf_iff_cosetFinset.mp hK''F''
    have hyC := mem_cosetFinset.mp (hF''C (self_mem_cosetFinset y K''))
    have hnyC : -y ∈ cosetFinset (u • c₀) H := by
      rw [mem_cosetFinset]; convert H.neg_mem hyC using 1; rw [neg_smul]; abel
    obtain ⟨a₁, ha₁, a₂, ha₂, ha_eq⟩ := Finset.mem_add.mp (hu hnyC); refine h0 ?_
    rw [three_nsmul_eq]
    exact Finset.mem_add.mpr ⟨a₁ + a₂, Finset.mem_add.mpr ⟨a₁, ha₁, a₂, ha₂, rfl⟩,
      y, hF''subA (self_mem_cosetFinset y K''), by rw [ha_eq, neg_add_cancel]⟩
  have haf0_card := haf0 c₀
  have haf6 : afSlice c₀ 6 = ∅ := by
    have h1 := hC_succ_sub (s := 0) (Finset.card_pos.mp (by omega))
    rw [add_zero] at h1; rw [show (6 : ZMod 7) = -1 by decide]; exact haf_neg_empty h1
  have haf5 : afSlice c₀ 5 = ∅ := by
    rw [show (5 : ZMod 7) = -2 by decide]; exact haf_neg_empty hC2_sub
  have haf3 : afSlice c₀ 3 = ∅ := by
    rcases (afSlice c₀ 3).eq_empty_or_nonempty with h | hne; · exact h
    have h4 := hC_succ_sub hne; rw [show (1 : ZMod 7) + 3 = 4 by decide] at h4
    rw [show (3 : ZMod 7) = -4 by decide]; exact haf_neg_empty h4
  have haf24 : afSlice c₀ 2 = ∅ ∨ afSlice c₀ 4 = ∅ := by
    rcases (afSlice c₀ 2).eq_empty_or_nonempty with h2 | hne2; · exact Or.inl h2
    right; have h3 := hC_succ_sub hne2; rw [show (1 : ZMod 7) + 2 = 3 by decide] at h3
    rw [show (4 : ZMod 7) = -3 by decide]; exact haf_neg_empty h3
  let subTypes := @Finset.filter _
    (fun K : AddSubgroup (Fin (m + 1) → ZMod 7) ↦ K ≤ H ∧ Nat.card K = 7 ^ (m - 1))
    (Classical.decPred _) Finset.univ
  have hcard_subTypes := card_subgroups_le_eq (by omega : 1 ≤ m) hH_card
  let allFlatsIn (s : ZMod 7) := subTypes.biUnion fun K ↦ cosetsIn K (cosetFinset (s • c₀) H)
  have haf_sub_all : ∀ s : ZMod 7, afSlice c₀ s ⊆ allFlatsIn s := fun s F hF ↦ by
    rcases Finset.mem_filter.mp hF with ⟨hFA, hFC⟩
    obtain ⟨K, hKF, hFsubA⟩ := mem_aFlats_iff.mp hFA
    have hK_mem : K ∈ subTypes := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_univ K, hall_le_H hKF hFsubA, hKF.1⟩
    obtain ⟨_, x, rfl⟩ := isFlatOf_iff_cosetFinset.mp hKF
    exact Finset.mem_biUnion.mpr ⟨K, hK_mem,
      Finset.mem_image.mpr ⟨x, hFC (self_mem_cosetFinset x K), rfl⟩⟩
  have hall_card_le : ∀ s : ZMod 7, #(allFlatsIn s) ≤ ((7 ^ m - 1) / 6) * 7 := fun s ↦
    calc #(allFlatsIn s)
        ≤ ∑ K ∈ subTypes, #(cosetsIn K (cosetFinset (s • c₀) H)) := Finset.card_biUnion_le
      _ = ∑ _ ∈ subTypes, 7 := Finset.sum_congr rfl fun K hK ↦ by
            have hK' := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hK
            exact hcosets7 hK'.2.1 hK'.2.2 (s • c₀)
      _ = ((7 ^ m - 1) / 6) * 7 := by rw [Finset.sum_const, smul_eq_mul, hcard_subTypes]
  have haf_le_max : ∀ s : ZMod 7, #(afSlice c₀ s) ≤ ((7 ^ m - 1) / 6) * 7 :=
    fun s ↦ (Finset.card_le_card (haf_sub_all s)).trans (hall_card_le s)
  have hfull_of_eq : ∀ {s : ZMod 7},
      #(afSlice c₀ s) = ((7 ^ m - 1) / 6) * 7 → cosetFinset (s • c₀) H ⊆ A := fun {s} hs_eq ↦ by
    have heq : afSlice c₀ s = allFlatsIn s :=
      Finset.eq_of_subset_of_card_le (haf_sub_all s) ((hall_card_le s).trans_eq hs_eq.symm)
    have hKa_mem : Ka ∈ subTypes :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ Ka, hKaH, hKaFa.1⟩
    rw [← biUnion_cosetsIn_eq hKaH]; intro z hz
    obtain ⟨F, hF_in, hzF⟩ := Finset.mem_biUnion.mp hz
    have hF_af : F ∈ afSlice c₀ s := heq ▸ Finset.mem_biUnion.mpr ⟨Ka, hKa_mem, hF_in⟩
    exact (mem_aFlats_iff.mp (Finset.mem_filter.mp hF_af).1).choose_spec.2 hzF
  obtain ⟨hdisj_af, hbi_af⟩ := hpart_af hc₀
  have hsum_af : ∑ s : ZMod 7, #(afSlice c₀ s) = (7 * 7 ^ m - 1) / 3 := by
    rw [← mul_comm (7 ^ m) 7, ← pow_succ, ← hcard_af, ← hbi_af, Finset.card_biUnion hdisj_af]
  rw [sum_zmod_seven (fun s ↦ #(afSlice c₀ s)), haf3, haf5, haf6, Finset.card_empty, haf0_card,
    add_zero, add_zero, add_zero] at hsum_af
  have hfinish : ∀ {t₂ : ZMod 7} {c : Fin (m + 1) → ZMod 7} (ht₂0 : t₂ ≠ 0) (ht₂1 : t₂ ≠ 1)
      (hc : c ∉ H) (hC1_A : cosetFinset ((1 : ZMod 7) • c₀) H ⊆ A)
      (hCt₂_A : cosetFinset (t₂ • c₀) H ⊆ A)
      (hpair : cosetFinset ((1 : ZMod 7) • c₀) H ∪ cosetFinset (t₂ • c₀) H =
        ({c, (2 : ℕ) • c} : Finset _) + subFinset H),
      Nat.card H = 7 ^ m ∧ c ∉ H ∧ A = @Finset.filter _ (· ∈ H) (Classical.decPred _) A ∪
        (({c, (2 : ℕ) • c} : Finset _) + subFinset H) := by
    intro t₂ c ht₂0 ht₂1 hc hC1_A hCt₂_A hpair
    let A₀ := @Finset.filter _ (· ∈ H) (Classical.decPred _) A
    have hA₀_card : #A₀ = (7 ^ m - 1) / 3 := by
      rw [card_filter_mem_addSubgroup_eq hA h0 H, hH_card]
    have hC_disj : ∀ {s₁ s₂ : ZMod 7}, s₁ ≠ s₂ →
        Disjoint (cosetFinset (s₁ • c₀) H) (cosetFinset (s₂ • c₀) H) := fun {s₁ s₂} hne ↦
      disjoint_cosetFinset_of_ne fun heq ↦ hne
        (smul_coord_unique hc₀ (by simp : s₁ • c₀ - s₁ • c₀ ∈ H) (cosetFinset_eq_iff.mp heq)).symm
    have hA₀_sub : A₀ ⊆ cosetFinset ((0 : ZMod 7) • c₀) H := fun z hz ↦ by
      rw [zero_smul, cosetFinset_zero]
      exact mem_subFinset.mpr ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hz).2
    have hd12 := hC_disj ht₂1.symm
    have hd0 := Finset.disjoint_union_right.mpr
      ⟨Disjoint.mono_left hA₀_sub (hC_disj (by decide : (0 : ZMod 7) ≠ 1)),
        Disjoint.mono_left hA₀_sub (hC_disj ht₂0.symm)⟩
    have hU_sub : A₀ ∪ (cosetFinset ((1 : ZMod 7) • c₀) H ∪ cosetFinset (t₂ • c₀) H) ⊆ A :=
      Finset.union_subset (@Finset.filter_subset _ (· ∈ H) (Classical.decPred _) A)
        (Finset.union_subset hC1_A hCt₂_A)
    have hmod_m : (7 ^ m) % 6 = 1 := by rw [Nat.pow_mod]; simp
    have hpos_m : 1 ≤ 7 ^ m := Nat.one_le_pow _ _ (by decide)
    have hU_card : #(A₀ ∪ (cosetFinset ((1 : ZMod 7) • c₀) H ∪ cosetFinset (t₂ • c₀) H)) = #A := by
      rw [Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd12, hA₀_card,
        card_cosetFinset, card_cosetFinset, hH_card, hA, pow_succ]; omega
    exact ⟨hH_card, hc, hpair ▸ (Finset.eq_of_subset_of_card_le hU_sub hU_card.symm.le).symm⟩
  rcases haf24 with h2_emp | h4_emp
  · rw [h2_emp, Finset.card_empty, add_zero] at hsum_af
    obtain ⟨h1_eq, h4_eq⟩ := eq_max_of_sum_eq (haf_le_max 1) (haf_le_max 4) rfl hsum_af
    have hc4 : (4 : ZMod 7) • c₀ ∉ H := fun h4H ↦ by
      have h := smul_mem_addSubgroup H 2 h4H
      rw [smul_smul, show (2 : ZMod 7) * 4 = 1 by decide, one_smul] at h; exact hc₀ h
    refine ⟨H, (4 : ZMod 7) • c₀, hfinish (by decide) (by decide) hc4
      (hfull_of_eq h1_eq) (hfull_of_eq h4_eq) ?_⟩
    rw [pair_add_subFinset, smul_smul (2 : ZMod 7) 4 c₀, show (2 : ZMod 7) * 4 = 1 by decide,
      Finset.union_comm]
  · rw [h4_emp, Finset.card_empty, add_zero] at hsum_af
    obtain ⟨h1_eq, h2_eq⟩ := eq_max_of_sum_eq (haf_le_max 1) (haf_le_max 2) rfl hsum_af
    refine ⟨H, c₀, hfinish (by decide) (by decide) hc₀
      (hfull_of_eq h1_eq) (hfull_of_eq h2_eq) ?_⟩
    rw [pair_add_subFinset, one_smul]

/-- For `2 ≤ r`, every subset `A ⊆ Fin r → ZMod 7` of size `(7 ^ r - 1) / 3` with `0 ∉ 3 • A`
decomposes along an index-`7` subgroup `H` (`Nat.card H = 7 ^ (r - 1)`) and an element `c ∉ H` as
`(A ∩ H) ∪ ({c, 2 • c} + H)`. -/
theorem exists_hyperplane_decomp_zmod_seven_pow {r : ℕ} (hr : 2 ≤ r)
    {A : Finset (Fin r → ZMod 7)} (hA : #A = (7 ^ r - 1) / 3)
    (h0 : (0 : Fin r → ZMod 7) ∉ 3 • A) :
    ∃ (H : AddSubgroup (Fin r → ZMod 7)) (c : Fin r → ZMod 7),
      Nat.card H = 7 ^ (r - 1) ∧ c ∉ H ∧
        A = @Finset.filter _ (· ∈ H) (Classical.decPred _) A ∪
          (({c, 2 • c} : Finset (Fin r → ZMod 7)) +
            @Finset.filter _ (· ∈ H) (Classical.decPred _) Finset.univ) := by
  have hrec : ∀ n, 2 ≤ n → HypDecompAt n := by
    intro n hn; induction n, hn using Nat.le_induction with
    | base => intro B hB h0B; simpa using exists_hyperplane_decomp_fin_two hB h0B
    | succ m hm ih => exact hyperplane_decomp_of_ih hm ih
  exact hrec r hr hA h0

/-- For `3 ≤ r`, every subset `A ⊆ Fin r → ZMod 7` of size `(7 ^ r - 1) / 3` with `0 ∉ 3 • A`
contains `(7 ^ r - 1) / 3` `A`-flats. -/
theorem card_aFlats_zmod_seven_pow {r : ℕ} (hr : 3 ≤ r)
    {A : Finset (Fin r → ZMod 7)} (hA : #A = (7 ^ r - 1) / 3)
    (h0 : (0 : Fin r → ZMod 7) ∉ 3 • A) :
    #(@Finset.filter _ (IsAFlat A) (Classical.decPred _) Finset.univ) = (7 ^ r - 1) / 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  exact card_aFlats_of_ih (by omega : 2 ≤ m)
    (fun hB h0B ↦ exists_hyperplane_decomp_zmod_seven_pow (by omega) hB h0B) hA h0

end Papers.arxiv_2211_13678
