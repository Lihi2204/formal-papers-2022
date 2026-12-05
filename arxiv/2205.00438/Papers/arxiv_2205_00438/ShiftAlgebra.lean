module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Mansur Zubairu, Abdullahi Umar,
   Muhammad Jada Aliyu, "On the combinatorial and rank properties of certain subsemigroups of
   full contractions of a finite chain", arXiv:2205.00438, https://arxiv.org/abs/2205.00438.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00438.Defs

import Mathlib.Data.Fintype.Fin

/-!
# Algebraic, Rank, Fixed-Point, and Transversal API for Shift Contractions

Basic closure, Green's-relation, rank, fixed-point, kernel-transversal, multiplication,
injectivity, and corner-generator identities for `shiftOP`, `shiftOR`, `revMap`, and
$\eta, \delta, \tau, \eta^*, \delta^*, \tau^*$.

## Axioms

All declarations in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_00438

section PredicateAndSubsemigroupBasics

theorem isContraction_id {n : ℕ} : IsContraction (id : Fin n → Fin n) :=
  isContraction_iff.mpr fun _ _ ↦ le_rfl

theorem IsContraction.comp {n : ℕ} {g f : Fin n → Fin n}
    (hg : IsContraction g) (hf : IsContraction f) : IsContraction (g ∘ f) :=
  isContraction_iff.mpr fun x y ↦ (isContraction_iff.mp hg (f x) (f y)).trans
    (isContraction_iff.mp hf x y)

private lemma nat_dist_apply_le_of_step {n : ℕ} {f : Fin n → Fin n}
    (hstep : ∀ i : ℕ, ∀ hi : i + 1 < n, Nat.dist (f ⟨i + 1, hi⟩) (f ⟨i, by omega⟩) ≤ 1) :
    ∀ k i : ℕ, ∀ hi : i + k < n, Nat.dist (f ⟨i + k, hi⟩) (f ⟨i, by omega⟩) ≤ k
  | 0, i, hi => by simp only [Nat.add_zero, Nat.dist_self, le_refl]
  | k + 1, i, hi => by
    have hik : i + k < n := by omega
    have htri := Nat.dist.triangle_inequality (f ⟨i + (k + 1), hi⟩) (f ⟨i + k, hik⟩)
      (f ⟨i, by omega⟩)
    have h1 : Nat.dist (f ⟨i + (k + 1), hi⟩) (f ⟨i + k, hik⟩) ≤ 1 := by
      have hfin : (⟨i + (k + 1), hi⟩ : Fin n) = ⟨(i + k) + 1, by omega⟩ :=
        Fin.ext (Nat.add_assoc i k 1).symm
      rw [hfin]
      exact hstep (i + k) (by omega)
    have h2 := nat_dist_apply_le_of_step hstep k i hik
    omega

/-- A self-map on `Fin n` is a contraction iff adjacent points stay at distance at most `1`. -/
theorem isContraction_iff_forall_succ {n : ℕ} {f : Fin n → Fin n} :
    IsContraction f ↔
      ∀ i : ℕ, ∀ hi : i + 1 < n, Nat.dist (f ⟨i + 1, hi⟩) (f ⟨i, by omega⟩) ≤ 1 := by
  refine ⟨fun hf i hi ↦ ?_, fun hstep ↦ isContraction_iff.mpr fun x y ↦ ?_⟩
  · have h := isContraction_iff.mp hf ⟨i + 1, hi⟩ ⟨i, by omega⟩
    have hd : Nat.dist (⟨i + 1, hi⟩ : Fin n).val (⟨i, by omega⟩ : Fin n).val = 1 := by
      dsimp only; rw [Nat.dist_eq_max_sub_min]; omega
    exact h.trans_eq hd
  · rcases le_total x.val y.val with hxy | hyx
    · have hk := nat_dist_apply_le_of_step hstep (y.val - x.val) x.val (by omega)
      have hx : (⟨x.val, by omega⟩ : Fin n) = x := Fin.ext rfl
      have hy : (⟨x.val + (y.val - x.val), by omega⟩ : Fin n) = y :=
        Fin.ext (by dsimp only; omega)
      rw [hx, hy] at hk
      rw [Nat.dist_comm (f x) (f y), Nat.dist_eq_sub_of_le hxy]
      exact hk
    · have hk := nat_dist_apply_le_of_step hstep (x.val - y.val) y.val (by omega)
      have hy : (⟨y.val, by omega⟩ : Fin n) = y := Fin.ext rfl
      have hx : (⟨y.val + (x.val - y.val), by omega⟩ : Fin n) = x :=
        Fin.ext (by dsimp only; omega)
      rw [hx, hy] at hk
      rw [Nat.dist_comm x.val y.val, Nat.dist_eq_sub_of_le hyx]
      exact hk

theorem isOrderDecreasing_id {n : ℕ} : IsOrderDecreasing (id : Fin n → Fin n) :=
  isOrderDecreasing_iff.mpr fun _ ↦ le_rfl

theorem IsOrderDecreasing.comp {n : ℕ} {g f : Fin n → Fin n}
    (hg : IsOrderDecreasing g) (hf : IsOrderDecreasing f) : IsOrderDecreasing (g ∘ f) :=
  isOrderDecreasing_iff.mpr fun x ↦ (isOrderDecreasing_iff.mp hg (f x)).trans
    (isOrderDecreasing_iff.mp hf x)

theorem isChainIsometry_id {n : ℕ} : IsChainIsometry (id : Fin n → Fin n) :=
  isChainIsometry_iff.mpr fun _ _ ↦ rfl

theorem IsChainIsometry.comp {n : ℕ} {g f : Fin n → Fin n}
    (hg : IsChainIsometry g) (hf : IsChainIsometry f) : IsChainIsometry (g ∘ f) :=
  isChainIsometry_iff.mpr fun x y ↦ (isChainIsometry_iff.mp hg (f x) (f y)).trans
    (isChainIsometry_iff.mp hf x y)

theorem IsChainIsometry.isContraction {n : ℕ} {f : Fin n → Fin n}
    (hf : IsChainIsometry f) : IsContraction f :=
  isContraction_iff.mpr fun x y ↦ (isChainIsometry_iff.mp hf x y).le

theorem isOrderPresOrRev_id {n : ℕ} : IsOrderPresOrRev (id : Fin n → Fin n) :=
  isOrderPresOrRev_iff.mpr (Or.inl monotone_id)

theorem IsOrderPresOrRev.comp {n : ℕ} {g f : Fin n → Fin n}
    (hg : IsOrderPresOrRev g) (hf : IsOrderPresOrRev f) : IsOrderPresOrRev (g ∘ f) := by
  rw [isOrderPresOrRev_iff] at hg hf ⊢
  rcases hg with hg | hg <;> rcases hf with hf | hf
  · exact Or.inl (hg.comp hf)
  · exact Or.inr (hg.comp_antitone hf)
  · exact Or.inr (hg.comp_monotone hf)
  · exact Or.inl (hg.comp hf)

private lemma unop_mul_apply {n : ℕ} (α β : (Function.End (Fin n))ᵐᵒᵖ) (i : Fin n) :
    (α * β).unop i = β.unop (α.unop i) := by rfl

private lemma unop_one_apply {n : ℕ} (i : Fin n) : (1 : (Function.End (Fin n))ᵐᵒᵖ).unop i = i := by
  rfl

theorem one_mem_ctSubsemigroup (n : ℕ) : (1 : (Function.End (Fin n))ᵐᵒᵖ) ∈ ctSubsemigroup n :=
  mem_ctSubsemigroup_iff.mpr isContraction_id

theorem one_mem_octSubsemigroup (n : ℕ) : (1 : (Function.End (Fin n))ᵐᵒᵖ) ∈ octSubsemigroup n :=
  mem_octSubsemigroup_iff.mpr ⟨isContraction_id, monotone_id⟩

theorem one_mem_orctSubsemigroup (n : ℕ) : (1 : (Function.End (Fin n))ᵐᵒᵖ) ∈ orctSubsemigroup n :=
  mem_orctSubsemigroup_iff.mpr ⟨isContraction_id, isOrderPresOrRev_id⟩

theorem octSubsemigroup_le_orctSubsemigroup (n : ℕ) : octSubsemigroup n ≤ orctSubsemigroup n :=
  fun _ h ↦ mem_orctSubsemigroup_iff.mpr
    ⟨(mem_octSubsemigroup_iff.mp h).1,
      isOrderPresOrRev_iff.mpr (Or.inl (mem_octSubsemigroup_iff.mp h).2)⟩

theorem orctSubsemigroup_le_ctSubsemigroup (n : ℕ) : orctSubsemigroup n ≤ ctSubsemigroup n :=
  fun _ h ↦ mem_ctSubsemigroup_iff.mpr (mem_orctSubsemigroup_iff.mp h).1

theorem octSubsemigroup_le_ctSubsemigroup (n : ℕ) : octSubsemigroup n ≤ ctSubsemigroup n :=
  (octSubsemigroup_le_orctSubsemigroup n).trans (orctSubsemigroup_le_ctSubsemigroup n)

end PredicateAndSubsemigroupBasics

section ImageRankAndSpecialSetLemmas

theorem coe_imgFinset {n : ℕ} (α : (Function.End (Fin n))ᵐᵒᵖ) :
    (imgFinset α : Set (Fin n)) = Set.range α.unop := by
  ext y
  exact (Finset.mem_coe.trans mem_imgFinset_iff).trans Set.mem_range.symm

theorem imgFinset_eq_iff_range_eq {n : ℕ} {α β : (Function.End (Fin n))ᵐᵒᵖ} :
    imgFinset α = imgFinset β ↔ Set.range α.unop = Set.range β.unop := by
  rw [← Finset.coe_inj, coe_imgFinset, coe_imgFinset]

theorem endOp_greenL_iff_imgFinset_eq {n : ℕ} {α β : (Function.End (Fin n))ᵐᵒᵖ} :
    Semigroup.GreenL α β ↔ imgFinset α = imgFinset β := by
  rw [← MulOpposite.op_unop α, ← MulOpposite.op_unop β,
    Semigroup.endOp_greenL_iff_range_eq, MulOpposite.op_unop, MulOpposite.op_unop,
    ← imgFinset_eq_iff_range_eq]

theorem imgFinset_one (n : ℕ) : imgFinset (1 : (Function.End (Fin n))ᵐᵒᵖ) = Finset.univ := by
  ext y
  simp only [mem_imgFinset_iff, unop_one_apply, exists_eq, Finset.mem_univ]

theorem imgFinset_mul_subset_right {n : ℕ} (α β : (Function.End (Fin n))ᵐᵒᵖ) :
    imgFinset (α * β) ⊆ imgFinset β := by
  intro y hy
  obtain ⟨x, rfl⟩ := mem_imgFinset_iff.mp hy
  exact mem_imgFinset_iff.mpr ⟨α.unop x, (unop_mul_apply α β x).symm⟩

theorem imgFinset_mul_eq_image {n : ℕ} (α β : (Function.End (Fin n))ᵐᵒᵖ) :
    imgFinset (α * β) = (imgFinset α).image β.unop := by
  ext y
  refine (mem_imgFinset_iff.trans ?_).trans Finset.mem_image.symm
  simp only [unop_mul_apply]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨α.unop x, mem_imgFinset_iff.mpr ⟨x, rfl⟩, hx⟩,
    fun ⟨_, hy, hx⟩ ↦ let ⟨x, hax⟩ := mem_imgFinset_iff.mp hy; ⟨x, hax ▸ hx⟩⟩

theorem mapRank_one (n : ℕ) : mapRank (1 : (Function.End (Fin n))ᵐᵒᵖ) = n := by
  rw [mapRank_def, imgFinset_one, Finset.card_univ, Fintype.card_fin]

theorem mapRank_le {n : ℕ} (α : (Function.End (Fin n))ᵐᵒᵖ) : mapRank α ≤ n := by
  simpa only [mapRank_def, Fintype.card_fin] using (imgFinset α).card_le_univ

theorem mapRank_pos {n : ℕ} (hn : 0 < n) (α : (Function.End (Fin n))ᵐᵒᵖ) : 0 < mapRank α := by
  rw [mapRank_def, Finset.card_pos]
  exact ⟨α.unop ⟨0, hn⟩, mem_imgFinset_iff.mpr ⟨⟨0, hn⟩, rfl⟩⟩

theorem mapRank_mul_le_left {n : ℕ} (α β : (Function.End (Fin n))ᵐᵒᵖ) :
    mapRank (α * β) ≤ mapRank α := by
  rw [mapRank_def, mapRank_def, imgFinset_mul_eq_image]
  exact Finset.card_image_le

theorem mapRank_mul_le_right {n : ℕ} (α β : (Function.End (Fin n))ᵐᵒᵖ) :
    mapRank (α * β) ≤ mapRank β := by
  rw [mapRank_def, mapRank_def]
  exact Finset.card_le_card (imgFinset_mul_subset_right α β)

theorem mapRank_eq_card_iff_bijective {n : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ} :
    mapRank α = n ↔ Function.Bijective α.unop := by
  have hcard : mapRank α = n ↔ (imgFinset α).card = Fintype.card (Fin n) := by
    rw [mapRank_def, Fintype.card_fin]
  rw [hcard, Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
  simp only [mem_imgFinset_iff]
  exact ⟨fun hsurj ↦ Finite.surjective_iff_bijective.mp hsurj, fun hbij ↦ hbij.2⟩

theorem mapRank_eq_one_iff {n : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ} :
    mapRank α = 1 ↔ ∃ c : Fin n, α.unop = fun _ ↦ c := by
  rw [mapRank_def, Finset.card_eq_one]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, funext fun x ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  · exact Finset.mem_singleton.mp (hc ▸ mem_imgFinset_iff.mpr ⟨x, rfl⟩)
  · ext y; simp only [mem_imgFinset_iff, hc, Finset.mem_singleton]
    exact ⟨fun ⟨_, hx⟩ ↦ hx.symm, fun hy ↦ ⟨y, hy.symm⟩⟩

theorem regOCTSet_subset_regORCTSet (n : ℕ) : regOCTSet n ⊆ regORCTSet n := by
  rintro α hα; obtain ⟨hmem, β, hβ, hmul⟩ := mem_regOCTSet_iff.mp hα
  exact mem_regORCTSet_iff.mpr
    ⟨octSubsemigroup_le_orctSubsemigroup n hmem, β, octSubsemigroup_le_orctSubsemigroup n hβ, hmul⟩

theorem regOCTSet_subset_octSubsemigroup (n : ℕ) :
    regOCTSet n ⊆ (octSubsemigroup n : Set (Function.End (Fin n))ᵐᵒᵖ) :=
  fun _ hα ↦ (mem_regOCTSet_iff.mp hα).1

theorem regORCTSet_subset_orctSubsemigroup (n : ℕ) :
    regORCTSet n ⊆ (orctSubsemigroup n : Set (Function.End (Fin n))ᵐᵒᵖ) :=
  fun _ hα ↦ (mem_regORCTSet_iff.mp hα).1

theorem idempOCTSet_subset_regOCTSet (n : ℕ) : idempOCTSet n ⊆ regOCTSet n := by
  rintro α hα; obtain ⟨hmem, hidemp⟩ := mem_idempOCTSet_iff.mp hα
  exact mem_regOCTSet_iff.mpr ⟨hmem, α, hmem, by rw [hidemp.eq, hidemp.eq]⟩

theorem idempORCTSet_subset_regORCTSet (n : ℕ) : idempORCTSet n ⊆ regORCTSet n := by
  rintro α hα; obtain ⟨hmem, hidemp⟩ := mem_idempORCTSet_iff.mp hα
  exact mem_regORCTSet_iff.mpr ⟨hmem, α, hmem, by rw [hidemp.eq, hidemp.eq]⟩

/-- Every idempotent in `\mathcal{ORCT}_n` is order-preserving, so
`idempORCTSet n = idempOCTSet n`. -/
theorem idempORCTSet_eq_idempOCTSet (n : ℕ) : idempORCTSet n = idempOCTSet n := by
  ext α
  simp only [mem_idempORCTSet_iff, mem_idempOCTSet_iff, mem_orctSubsemigroup_iff,
    mem_octSubsemigroup_iff]
  refine ⟨fun ⟨⟨hc, hord⟩, hidemp⟩ ↦ ⟨⟨hc, ?_⟩, hidemp⟩,
    fun ⟨⟨hc, hmono⟩, hidemp⟩ ↦ ⟨⟨hc, isOrderPresOrRev_iff.mpr (Or.inl hmono)⟩, hidemp⟩⟩
  rcases isOrderPresOrRev_iff.mp hord with hmono | hanti
  · exact hmono
  · intro x y hxy
    have h1 : α.unop (α.unop x) ≤ α.unop (α.unop y) := hanti (hanti hxy)
    have hid : ∀ z : Fin n, α.unop (α.unop z) = α.unop z := fun z ↦
      (unop_mul_apply α α z).symm.trans
        (congrArg (fun γ : (Function.End (Fin n))ᵐᵒᵖ ↦ γ.unop z) hidemp.eq)
    rwa [hid x, hid y] at h1

theorem one_mem_idempOCTSet (n : ℕ) : (1 : (Function.End (Fin n))ᵐᵒᵖ) ∈ idempOCTSet n :=
  mem_idempOCTSet_iff.mpr ⟨one_mem_octSubsemigroup n, IsIdempotentElem.one⟩

theorem one_mem_regOCTSet (n : ℕ) : (1 : (Function.End (Fin n))ᵐᵒᵖ) ∈ regOCTSet n :=
  idempOCTSet_subset_regOCTSet n (one_mem_idempOCTSet n)

theorem one_mem_regORCTSet (n : ℕ) : (1 : (Function.End (Fin n))ᵐᵒᵖ) ∈ regORCTSet n :=
  regOCTSet_subset_regORCTSet n (one_mem_regOCTSet n)

end ImageRankAndSpecialSetLemmas

section ShiftAlgebraLemmas

@[simp] theorem revMap_mul_revMap (n : ℕ) : revMap n * revMap n = 1 := by
  refine MulOpposite.unop_injective (funext fun i ↦ Fin.ext ?_)
  simp only [unop_mul_apply, unop_one_apply, val_unop_revMap_apply]
  omega

theorem isContraction_shiftOPFun {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) :
    IsContraction (shiftOPFun p a b hp hbn) := isContraction_iff.mpr fun x y ↦ by
  simp only [val_shiftOPFun_apply, Nat.dist_eq_max_sub_min]; omega

theorem monotone_shiftOPFun {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) :
    Monotone (shiftOPFun p a b hp hbn) := fun x y hxy ↦ by
  change (shiftOPFun p a b hp hbn x).val ≤ (shiftOPFun p a b hp hbn y).val
  simp only [val_shiftOPFun_apply]; omega

theorem shiftOP_mem_octSubsemigroup {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) :
    shiftOP p a b hp hbn ∈ octSubsemigroup n := by
  rw [mem_octSubsemigroup_iff, unop_shiftOP]
  exact ⟨isContraction_shiftOPFun p a b hp hbn, monotone_shiftOPFun p a b hp hbn⟩

theorem shiftOP_mem_orctSubsemigroup {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) :
    shiftOP p a b hp hbn ∈ orctSubsemigroup n :=
  octSubsemigroup_le_orctSubsemigroup n (shiftOP_mem_octSubsemigroup p a b hp hbn)

theorem isContraction_shiftORFun {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) :
    IsContraction (shiftORFun p a b hp hbn) := isContraction_iff.mpr fun x y ↦ by
  simp only [val_shiftORFun_apply, Nat.dist_eq_max_sub_min]; omega

theorem antitone_shiftORFun {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) :
    Antitone (shiftORFun p a b hp hbn) := fun x y hxy ↦ by
  change (shiftORFun p a b hp hbn y).val ≤ (shiftORFun p a b hp hbn x).val
  simp only [val_shiftORFun_apply]; omega

theorem shiftOR_mem_orctSubsemigroup {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) :
    shiftOR p a b hp hbn ∈ orctSubsemigroup n := by
  rw [mem_orctSubsemigroup_iff, unop_shiftOR]
  exact ⟨isContraction_shiftORFun p a b hp hbn,
    isOrderPresOrRev_iff.mpr (Or.inr (antitone_shiftORFun p a b hp hbn))⟩

theorem revMap_mem_orctSubsemigroup (n : ℕ) : revMap n ∈ orctSubsemigroup n := by
  refine mem_orctSubsemigroup_iff.mpr ⟨isContraction_iff.mpr fun x y ↦ ?_,
    isOrderPresOrRev_iff.mpr (Or.inr fun x y hxy ↦ ?_)⟩
  · simp only [val_unop_revMap_apply, Nat.dist_eq_max_sub_min]; omega
  · change ((revMap n).unop y).val ≤ ((revMap n).unop x).val
    simp only [val_unop_revMap_apply]; omega

theorem revMap_mem_regORCTSet (n : ℕ) : revMap n ∈ regORCTSet n :=
  mem_regORCTSet_iff.mpr ⟨revMap_mem_orctSubsemigroup n, revMap n, revMap_mem_orctSubsemigroup n,
    by rw [revMap_mul_revMap, one_mul]⟩

theorem shiftOP_one_eq_const {n : ℕ} (a b : ℕ) (hbn : b + 1 ≤ n) :
    (shiftOP 1 a b le_rfl hbn).unop = fun _ ↦ ⟨b, hbn⟩ := by
  funext i; apply Fin.ext
  simp only [unop_shiftOP, val_shiftOPFun_apply, Nat.sub_self, Nat.min_zero, Nat.add_zero]

theorem shiftOR_one_eq_const {n : ℕ} (a b : ℕ) (hbn : b + 1 ≤ n) :
    (shiftOR 1 a b le_rfl hbn).unop = fun _ ↦ ⟨b, hbn⟩ := by
  funext i; apply Fin.ext
  simp only [unop_shiftOR, val_shiftORFun_apply, Nat.sub_self, Nat.min_zero, Nat.add_zero,
    Nat.sub_zero]

theorem shiftOP_mul_revMap {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) :
    shiftOP p a b hp hbn * revMap n = shiftOR p a (n - b - p) hp (by omega) := by
  refine MulOpposite.unop_injective (funext fun i ↦ Fin.ext ?_)
  simp only [unop_mul_apply, val_unop_revMap_apply, unop_shiftOP, val_shiftOPFun_apply,
    unop_shiftOR, val_shiftORFun_apply]
  omega

theorem shiftOR_mul_revMap {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) :
    shiftOR p a b hp hbn * revMap n = shiftOP p a (n - b - p) hp (by omega) := by
  have h := congrArg (· * revMap n) (shiftOP_mul_revMap (n := n) p a (n - b - p) hp (by omega))
  have hbb : n - (n - b - p) - p = b := by omega
  simp only [hbb, mul_assoc, revMap_mul_revMap, mul_one] at h
  exact h.symm

theorem revMap_mul_shiftOP {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hap : a + p ≤ n) (hbn : b + p ≤ n) :
    revMap n * shiftOP p a b hp hbn = shiftOR p (n - a - p) b hp hbn := by
  refine MulOpposite.unop_injective (funext fun i ↦ Fin.ext ?_)
  simp only [unop_mul_apply, unop_shiftOP, val_shiftOPFun_apply, val_unop_revMap_apply,
    unop_shiftOR, val_shiftORFun_apply]
  omega

theorem revMap_mul_shiftOR {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hap : a + p ≤ n) (hbn : b + p ≤ n) :
    revMap n * shiftOR p a b hp hbn = shiftOP p (n - a - p) b hp hbn := by
  have h := congrArg (revMap n * ·)
    (revMap_mul_shiftOP (n := n) p (n - a - p) b hp (by omega) hbn)
  have haa : n - (n - a - p) - p = a := by omega
  simp only [haa, ← mul_assoc, revMap_mul_revMap, one_mul] at h
  exact h.symm

theorem revMap_mul_shiftOP_mul_revMap {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hap : a + p ≤ n)
    (hbn : b + p ≤ n) :
    revMap n * shiftOP p a b hp hbn * revMap n =
      shiftOP p (n - a - p) (n - b - p) hp (by omega) := by
  rw [revMap_mul_shiftOP p a b hp hap hbn, shiftOR_mul_revMap]

theorem revMap_mul_shiftOR_mul_revMap {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hap : a + p ≤ n)
    (hbn : b + p ≤ n) :
    revMap n * shiftOR p a b hp hbn * revMap n =
      shiftOR p (n - a - p) (n - b - p) hp (by omega) := by
  rw [revMap_mul_shiftOR p a b hp hap hbn, shiftOP_mul_revMap]

/-- General product formula for two `shiftOP` maps in `(Function.End (Fin n))ᵐᵒᵖ`. -/
theorem shiftOP_mul_shiftOP {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n)
    (q c d : ℕ) (hq : 1 ≤ q) (hdn : d + q ≤ n) :
    shiftOP p a b hp hbn * shiftOP q c d hq hdn =
      shiftOP (max 1 (min (p - (c - b)) (q - (b - c)))) (a + (c - b))
        (d + min (b - c) (q - 1)) (Nat.le_max_left _ _) (by omega) := by
  refine MulOpposite.unop_injective (funext fun i ↦ Fin.ext ?_)
  simp only [unop_mul_apply, unop_shiftOP, val_shiftOPFun_apply]
  omega

theorem shiftOP_mul_shiftOP_of_le {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n)
    (q c d : ℕ) (hq : 1 ≤ q) (hdn : d + q ≤ n) (hbc : b ≤ c) :
    shiftOP p a b hp hbn * shiftOP q c d hq hdn =
      shiftOP (max 1 (min (p - (c - b)) q)) (a + (c - b)) d (Nat.le_max_left _ _) (by omega) := by
  rw [shiftOP_mul_shiftOP]
  have h0 : b - c = 0 := Nat.sub_eq_zero_of_le hbc
  simp only [h0, Nat.sub_zero, Nat.zero_min, Nat.add_zero]

theorem shiftOP_mul_shiftOP_of_ge {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n)
    (q c d : ℕ) (hq : 1 ≤ q) (hdn : d + q ≤ n) (hcb : c ≤ b) :
    shiftOP p a b hp hbn * shiftOP q c d hq hdn =
      shiftOP (max 1 (min p (q - (b - c)))) a (d + min (b - c) (q - 1))
        (Nat.le_max_left _ _) (by omega) := by
  rw [shiftOP_mul_shiftOP]
  have h0 : c - b = 0 := Nat.sub_eq_zero_of_le hcb
  simp only [h0, Nat.sub_zero, Nat.add_zero]

theorem shiftOP_mul_shiftOP_of_eq {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n)
    (q d : ℕ) (hq : 1 ≤ q) (hdn : d + q ≤ n) :
    shiftOP p a b hp hbn * shiftOP q b d hq hdn =
      shiftOP (min p q) a d (le_min hp hq) (by omega) := by
  rw [shiftOP_mul_shiftOP_of_le p a b hp hbn q b d hq hdn le_rfl]
  have hmax : max 1 (min p q) = min p q := max_eq_right (le_min hp hq)
  refine MulOpposite.unop_injective (funext fun i ↦ Fin.ext ?_)
  simp only [unop_shiftOP, val_shiftOPFun_apply, Nat.sub_self, Nat.sub_zero, Nat.add_zero, hmax]

theorem shiftOP_mul_shiftOP_same_rank {n : ℕ} (p a b d : ℕ) (hp : 1 ≤ p)
    (hbn : b + p ≤ n) (hdn : d + p ≤ n) :
    shiftOP p a b hp hbn * shiftOP p b d hp hdn = shiftOP p a d hp hdn := by
  rw [shiftOP_mul_shiftOP_of_eq]; simp only [min_self]

theorem shiftOP_mul_shiftOR_of_eq {n : ℕ} (p a b d : ℕ) (hp : 1 ≤ p)
    (hbn : b + p ≤ n) (hdn : d + p ≤ n) :
    shiftOP p a b hp hbn * shiftOR p b d hp hdn = shiftOR p a d hp hdn := by
  refine MulOpposite.unop_injective (funext fun i ↦ Fin.ext ?_)
  simp only [unop_mul_apply, unop_shiftOP, val_shiftOPFun_apply, unop_shiftOR,
    val_shiftORFun_apply]
  omega

theorem shiftOR_mul_shiftOP_of_eq {n : ℕ} (p a b d : ℕ) (hp : 1 ≤ p)
    (hbn : b + p ≤ n) (hdn : d + p ≤ n) :
    shiftOR p a b hp hbn * shiftOP p b d hp hdn = shiftOR p a d hp hdn := by
  refine MulOpposite.unop_injective (funext fun i ↦ Fin.ext ?_)
  simp only [unop_mul_apply, unop_shiftOP, val_shiftOPFun_apply, unop_shiftOR,
    val_shiftORFun_apply]
  omega

theorem shiftOR_mul_shiftOR_of_eq {n : ℕ} (p a b d : ℕ) (hp : 1 ≤ p)
    (hbn : b + p ≤ n) (hdn : d + p ≤ n) :
    shiftOR p a b hp hbn * shiftOR p b d hp hdn = shiftOP p a d hp hdn := by
  refine MulOpposite.unop_injective (funext fun i ↦ Fin.ext ?_)
  simp only [unop_mul_apply, unop_shiftOR, val_shiftORFun_apply, unop_shiftOP,
    val_shiftOPFun_apply]
  omega

theorem shiftOR_eq_shiftOP_mul_revMap {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) :
    shiftOR p a b hp hbn = shiftOP p a (n - b - p) hp (by omega) * revMap n := by
  refine MulOpposite.unop_injective (funext fun i ↦ Fin.ext ?_)
  simp only [unop_mul_apply, val_unop_revMap_apply, unop_shiftOP, val_shiftOPFun_apply,
    unop_shiftOR, val_shiftORFun_apply]
  omega

theorem shiftOP_mul_shiftOR {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n)
    (q c d : ℕ) (hq : 1 ≤ q) (hdn : d + q ≤ n) :
    shiftOP p a b hp hbn * shiftOR q c d hq hdn =
      shiftOR (max 1 (min (p - (c - b)) (q - (b - c)))) (a + (c - b))
        (d + (q - (max 1 (min (p - (c - b)) (q - (b - c))) + min (b - c) (q - 1))))
        (Nat.le_max_left _ _) (by omega) := by
  have h1 := shiftOR_eq_shiftOP_mul_revMap (n := n) q c d hq hdn
  rw [h1, ← mul_assoc, shiftOP_mul_shiftOP, shiftOP_mul_revMap]
  refine MulOpposite.unop_injective (funext fun i ↦ Fin.ext ?_)
  simp only [unop_shiftOR, val_shiftORFun_apply]
  omega

theorem shiftOP_mem_regOCTSet {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) :
    shiftOP p a b hp hbn ∈ regOCTSet n := by
  refine mem_regOCTSet_iff.mpr ⟨shiftOP_mem_octSubsemigroup p a b hp hbn, ?_⟩
  by_cases hap : a + p ≤ n
  · exact ⟨shiftOP p b a hp hap, shiftOP_mem_octSubsemigroup p b a hp hap, by
      rw [shiftOP_mul_shiftOP_same_rank, shiftOP_mul_shiftOP_same_rank]⟩
  · push Not at hap
    let r := max 1 (n - a)
    let a' := min a (n - 1)
    have hr : 1 ≤ r := Nat.le_max_left _ _
    have har : a' + r ≤ n := by omega
    have hbr : b + r ≤ n := by omega
    have heq : shiftOP p a b hp hbn = shiftOP r a' b hr hbr := by
      refine MulOpposite.unop_injective (funext fun i ↦ Fin.ext ?_)
      simp only [unop_shiftOP, val_shiftOPFun_apply]; have := i.isLt; omega
    refine ⟨shiftOP r b a' hr har, shiftOP_mem_octSubsemigroup r b a' hr har, ?_⟩
    rw [heq, shiftOP_mul_shiftOP_same_rank, shiftOP_mul_shiftOP_same_rank]

theorem shiftOP_mem_regORCTSet {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) :
    shiftOP p a b hp hbn ∈ regORCTSet n :=
  regOCTSet_subset_regORCTSet n (shiftOP_mem_regOCTSet p a b hp hbn)

theorem shiftOR_mem_regORCTSet {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) :
    shiftOR p a b hp hbn ∈ regORCTSet n := by
  refine mem_regORCTSet_iff.mpr ⟨shiftOR_mem_orctSubsemigroup p a b hp hbn, ?_⟩
  by_cases hap : a + p ≤ n
  · exact ⟨shiftOR p b a hp hap, shiftOR_mem_orctSubsemigroup p b a hp hap, by
      rw [shiftOR_mul_shiftOR_of_eq, shiftOP_mul_shiftOR_of_eq]⟩
  · push Not at hap
    let r := max 1 (n - a)
    let a' := min a (n - 1)
    let b' := b + p - r
    have hr : 1 ≤ r := Nat.le_max_left _ _
    have har : a' + r ≤ n := by omega
    have hbr : b' + r ≤ n := by omega
    have heq : shiftOR p a b hp hbn = shiftOR r a' b' hr hbr := by
      refine MulOpposite.unop_injective (funext fun i ↦ Fin.ext ?_)
      simp only [unop_shiftOR, val_shiftORFun_apply]; have := i.isLt; omega
    refine ⟨shiftOR r b' a' hr har, shiftOR_mem_orctSubsemigroup r b' a' hr har, ?_⟩
    rw [heq, shiftOR_mul_shiftOR_of_eq, shiftOP_mul_shiftOR_of_eq]

theorem isIdempotentElem_shiftOP_self {n : ℕ} (p a : ℕ) (hp : 1 ≤ p) (han : a + p ≤ n) :
    IsIdempotentElem (shiftOP p a a hp han) :=
  shiftOP_mul_shiftOP_same_rank p a a a hp han han

theorem shiftOP_self_mem_idempOCTSet {n : ℕ} (p a : ℕ) (hp : 1 ≤ p) (han : a + p ≤ n) :
    shiftOP p a a hp han ∈ idempOCTSet n :=
  mem_idempOCTSet_iff.mpr
    ⟨shiftOP_mem_octSubsemigroup p a a hp han, isIdempotentElem_shiftOP_self p a hp han⟩

theorem imgFinset_shiftOP_subset {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) :
    imgFinset (shiftOP p a b hp hbn) ⊆ Finset.Icc ⟨b, by omega⟩ ⟨b + p - 1, by omega⟩ := by
  intro y hy; obtain ⟨x, hx⟩ := mem_imgFinset_iff.mp hy
  rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]
  have hval : y.val = b + min (x.val - a) (p - 1) := by
    rw [← hx, unop_shiftOP, val_shiftOPFun_apply]
  dsimp only; omega

theorem mapRank_shiftOP_le {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) :
    mapRank (shiftOP p a b hp hbn) ≤ p := by
  rw [mapRank_def]
  refine (Finset.card_le_card (imgFinset_shiftOP_subset p a b hp hbn)).trans ?_
  rw [Fin.card_Icc]; dsimp only; omega

theorem imgFinset_shiftOP {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hap : a + p ≤ n) (hbn : b + p ≤ n) :
    imgFinset (shiftOP p a b hp hbn) = Finset.Icc ⟨b, by omega⟩ ⟨b + p - 1, by omega⟩ := by
  refine Finset.Subset.antisymm (imgFinset_shiftOP_subset p a b hp hbn) fun y hy ↦ ?_
  rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at hy
  dsimp only at hy
  refine mem_imgFinset_iff.mpr ⟨⟨a + (y.val - b), by omega⟩, Fin.ext ?_⟩
  simp only [unop_shiftOP, val_shiftOPFun_apply]; omega

theorem mapRank_shiftOP {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hap : a + p ≤ n) (hbn : b + p ≤ n) :
    mapRank (shiftOP p a b hp hbn) = p := by
  rw [mapRank_def, imgFinset_shiftOP p a b hp hap hbn, Fin.card_Icc]
  dsimp only; omega

theorem imgFinset_shiftOR_subset {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) :
    imgFinset (shiftOR p a b hp hbn) ⊆ Finset.Icc ⟨b, by omega⟩ ⟨b + p - 1, by omega⟩ := by
  intro y hy; obtain ⟨x, hx⟩ := mem_imgFinset_iff.mp hy
  rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]
  have hval : y.val = b + (p - 1) - min (x.val - a) (p - 1) := by
    rw [← hx, unop_shiftOR, val_shiftORFun_apply]
  dsimp only; omega

theorem mapRank_shiftOR_le {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) :
    mapRank (shiftOR p a b hp hbn) ≤ p := by
  rw [mapRank_def]
  refine (Finset.card_le_card (imgFinset_shiftOR_subset p a b hp hbn)).trans ?_
  rw [Fin.card_Icc]; dsimp only; omega

theorem imgFinset_shiftOR {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hap : a + p ≤ n) (hbn : b + p ≤ n) :
    imgFinset (shiftOR p a b hp hbn) = Finset.Icc ⟨b, by omega⟩ ⟨b + p - 1, by omega⟩ := by
  refine Finset.Subset.antisymm (imgFinset_shiftOR_subset p a b hp hbn) fun y hy ↦ ?_
  rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at hy
  dsimp only at hy
  refine mem_imgFinset_iff.mpr ⟨⟨a + (b + (p - 1) - y.val), by omega⟩, Fin.ext ?_⟩
  simp only [unop_shiftOR, val_shiftORFun_apply]; omega

theorem mapRank_shiftOR {n : ℕ} (p a b : ℕ) (hp : 1 ≤ p) (hap : a + p ≤ n) (hbn : b + p ≤ n) :
    mapRank (shiftOR p a b hp hbn) = p := by
  rw [mapRank_def, imgFinset_shiftOR p a b hp hap hbn, Fin.card_Icc]
  dsimp only; omega

theorem imgFinset_revMap (n : ℕ) : imgFinset (revMap n) = Finset.univ := by
  ext y
  refine ⟨fun _ ↦ Finset.mem_univ y, fun _ ↦ mem_imgFinset_iff.mpr ⟨(revMap n).unop y, ?_⟩⟩
  have h : (revMap n * revMap n).unop y = (1 : (Function.End (Fin n))ᵐᵒᵖ).unop y := by
    rw [revMap_mul_revMap]
  simpa only [unop_mul_apply, unop_one_apply] using h

theorem mapRank_revMap (n : ℕ) : mapRank (revMap n) = n := by
  rw [mapRank_def, imgFinset_revMap, Finset.card_univ, Fintype.card_fin]

/-- Fixed-point count of a diagonal idempotent shift map `shiftOP p a a` equals `p`. -/
theorem fixCount_shiftOP_self {n p a : ℕ} (hp : 1 ≤ p) (han : a + p ≤ n) :
    fixCount (shiftOP p a a hp han) = p := by
  have heq : fixFinset (shiftOP p a a hp han) = Finset.Icc ⟨a, by omega⟩ ⟨a + p - 1, by omega⟩ := by
    ext x
    rw [mem_fixFinset_iff, Fin.ext_iff, unop_shiftOP, val_shiftOPFun_apply,
      Finset.mem_Icc, Fin.le_def, Fin.le_def]
    dsimp only; omega
  rw [fixCount_def, heq, Fin.card_Icc]; dsimp only; omega

private lemma isKerTransversal_Icc_of_shift {n p a : ℕ} (hp : 1 ≤ p) (hap : a + p ≤ n)
    {α : (Function.End (Fin n))ᵐᵒᵖ} (hrank : mapRank α = p)
    (hinj : ∀ x ∈ Finset.Icc (⟨a, by omega⟩ : Fin n) ⟨a + p - 1, by omega⟩,
      ∀ z ∈ Finset.Icc (⟨a, by omega⟩ : Fin n) ⟨a + p - 1, by omega⟩,
      α.unop x = α.unop z → x = z)
    (hsurj : ∀ y ∈ imgFinset α, ∃ x ∈ Finset.Icc (⟨a, by omega⟩ : Fin n) ⟨a + p - 1, by omega⟩,
      α.unop x = y) :
    IsKerTransversal α (Finset.Icc ⟨a, by omega⟩ ⟨a + p - 1, by omega⟩) := by
  rw [isKerTransversal_def]
  refine ⟨by rw [Fin.card_Icc, hrank]; dsimp only; omega, fun y hy ↦ ?_⟩
  obtain ⟨x₀, hx₀T, hx₀y⟩ := hsurj y hy
  have hfilt : (Finset.Icc (⟨a, by omega⟩ : Fin n) ⟨a + p - 1, by omega⟩).filter
      (fun x : Fin n ↦ (α.unop x).val = y.val) = {x₀} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton, ← Fin.ext_iff]
    exact ⟨fun ⟨hxT, hxy⟩ ↦ hinj x hxT x₀ hx₀T (hxy.trans hx₀y.symm),
      by rintro rfl; exact ⟨hx₀T, hx₀y⟩⟩
  rw [hfilt, Finset.card_singleton]

private lemma strictMono_fin_add_le {p : ℕ} {g : Fin p → ℕ} (hg : StrictMono g) :
    ∀ d m : ℕ, (h : m + d < p) → g ⟨m, by omega⟩ + d ≤ g ⟨m + d, h⟩
  | 0, m, _ => by simp only [Nat.add_zero, le_refl]
  | d + 1, m, h => by
    have h1 := strictMono_fin_add_le hg d m (by omega)
    have h2 : g ⟨m + d, by omega⟩ < g ⟨m + (d + 1), h⟩ := hg (Fin.mk_lt_mk.mpr (by omega))
    omega

private lemma val_orderEmbOfFin_eq_add_of_eq_Icc {n p b : ℕ} (hp : 1 ≤ p) (hbn : b + p ≤ n)
    {s : Finset (Fin n)} (hs : s = Finset.Icc ⟨b, by omega⟩ ⟨b + p - 1, by omega⟩)
    (i : Fin s.card) :
    (s.orderEmbOfFin rfl i).val = b + i.val := by
  have hcard : s.card = p := by rw [hs, Fin.card_Icc]; dsimp only; omega
  let g : Fin s.card → ℕ := fun k ↦ (s.orderEmbOfFin rfl k).val
  have hg : StrictMono g := fun _ _ hac ↦ Fin.lt_def.mp ((s.orderEmbOfFin rfl).strictMono hac)
  have hmem : ∀ k : Fin s.card, b ≤ g k ∧ g k ≤ b + p - 1 := fun k ↦ by
    have hk := (Finset.ext_iff.mp hs (s.orderEmbOfFin rfl k)).mp (Finset.orderEmbOfFin_mem s rfl k)
    rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at hk
    exact hk
  have hlo := strictMono_fin_add_le hg i.val 0 (by omega)
  have hhi := strictMono_fin_add_le hg (s.card - 1 - i.val) i.val (by omega)
  have h0 := (hmem ⟨0, by omega⟩).1
  have htop := (hmem ⟨i.val + (s.card - 1 - i.val), by omega⟩).2
  have heq1 : (⟨0 + i.val, by omega⟩ : Fin s.card) = i := Fin.ext (Nat.zero_add i.val)
  have heq2 : (⟨i.val, by omega⟩ : Fin s.card) = i := Fin.ext rfl
  rw [heq1] at hlo
  rw [heq2] at hhi
  change g i = b + i.val
  omega

theorem isConvexTransversal_shiftOP {n p a b : ℕ} (hp : 1 ≤ p) (hap : a + p ≤ n)
    (hbn : b + p ≤ n) :
    IsConvexTransversal (shiftOP p a b hp hbn) (Finset.Icc ⟨a, by omega⟩ ⟨a +
      p - 1, by omega⟩) := by
  rw [isConvexTransversal_def]
  refine ⟨isKerTransversal_Icc_of_shift hp hap (mapRank_shiftOP p a b hp hap hbn)
    (fun x hx z hz hxz ↦ Fin.ext <| by
      rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at hx hz
      have hv := congrArg Fin.val hxz
      simp only [unop_shiftOP, val_shiftOPFun_apply] at hv; dsimp only at hx hz; omega)
    (fun y hy ↦ ?_), fun x hx y hy _ z hxz hzy ↦ ?_⟩
  · rw [imgFinset_shiftOP p a b hp hap hbn, Finset.mem_Icc, Fin.le_def, Fin.le_def] at hy
    dsimp only at hy
    refine ⟨⟨a + (y.val - b), by omega⟩, Finset.mem_Icc.mpr ⟨Fin.mk_le_mk.mpr (by omega),
      Fin.mk_le_mk.mpr (by omega)⟩, Fin.ext ?_⟩
    simp only [unop_shiftOP, val_shiftOPFun_apply]; omega
  · rw [Finset.mem_Icc] at hx hy ⊢
    exact ⟨hx.1.trans hxz, hzy.trans hy.2⟩

/-- The canonical convex transversal of `shiftOP p a b` preserves index distances exactly. -/
theorem isAdmissibleTransversal_shiftOP_isometry {n p a b : ℕ} (hp : 1 ≤ p) (hap : a + p ≤ n)
    (hbn : b + p ≤ n) (i j : Fin (imgFinset (shiftOP p a b hp hbn)).card) {x y : Fin n}
    (hx : x ∈ Finset.Icc (⟨a, by omega⟩ : Fin n) ⟨a + p - 1, by omega⟩)
    (hy : y ∈ Finset.Icc (⟨a, by omega⟩ : Fin n) ⟨a + p - 1, by omega⟩)
    (hxi : (shiftOP p a b hp hbn).unop x =
      (imgFinset (shiftOP p a b hp hbn)).orderEmbOfFin rfl i)
    (hyj : (shiftOP p a b hp hbn).unop y =
      (imgFinset (shiftOP p a b hp hbn)).orderEmbOfFin rfl j) :
    Nat.dist x y = Nat.dist i j := by
  rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at hx hy
  have himg := imgFinset_shiftOP p a b hp hap hbn
  have hi := val_orderEmbOfFin_eq_add_of_eq_Icc hp hbn himg i
  have hj := val_orderEmbOfFin_eq_add_of_eq_Icc hp hbn himg j
  have hxv := congrArg Fin.val hxi
  have hyv := congrArg Fin.val hyj
  rw [unop_shiftOP, val_shiftOPFun_apply, hi] at hxv
  rw [unop_shiftOP, val_shiftOPFun_apply, hj] at hyv
  simp only [Nat.dist_eq_max_sub_min]
  dsimp only at hx hy
  omega

theorem isAdmissibleTransversal_shiftOP {n p a b : ℕ} (hp : 1 ≤ p) (hap : a + p ≤ n)
    (hbn : b + p ≤ n) :
    IsAdmissibleTransversal (shiftOP p a b hp hbn)
      (Finset.Icc ⟨a, by omega⟩ ⟨a + p - 1, by omega⟩) := by
  rw [isAdmissibleTransversal_def]
  have hconv := isConvexTransversal_shiftOP hp hap hbn
  rw [isConvexTransversal_def] at hconv
  exact ⟨hconv.1, fun i j _ hx _ hy hxi hyj ↦
    le_of_eq (isAdmissibleTransversal_shiftOP_isometry hp hap hbn i j hx hy hxi hyj)⟩

theorem isConvexTransversal_shiftOR {n p a b : ℕ} (hp : 1 ≤ p) (hap : a + p ≤ n)
    (hbn : b + p ≤ n) :
    IsConvexTransversal (shiftOR p a b hp hbn) (Finset.Icc ⟨a, by omega⟩ ⟨a +
      p - 1, by omega⟩) := by
  rw [isConvexTransversal_def]
  refine ⟨isKerTransversal_Icc_of_shift hp hap (mapRank_shiftOR p a b hp hap hbn)
    (fun x hx z hz hxz ↦ Fin.ext <| by
      rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at hx hz
      have hv := congrArg Fin.val hxz
      simp only [unop_shiftOR, val_shiftORFun_apply] at hv; dsimp only at hx hz; omega)
    (fun y hy ↦ ?_), fun x hx y hy _ z hxz hzy ↦ ?_⟩
  · rw [imgFinset_shiftOR p a b hp hap hbn, Finset.mem_Icc, Fin.le_def, Fin.le_def] at hy
    dsimp only at hy
    refine ⟨⟨a + (b + (p - 1) - y.val), by omega⟩, Finset.mem_Icc.mpr ⟨Fin.mk_le_mk.mpr (by omega),
      Fin.mk_le_mk.mpr (by omega)⟩, Fin.ext ?_⟩
    simp only [unop_shiftOR, val_shiftORFun_apply]; omega
  · rw [Finset.mem_Icc] at hx hy ⊢
    exact ⟨hx.1.trans hxz, hzy.trans hy.2⟩

/-- The canonical convex transversal of `shiftOR p a b` preserves index distances exactly. -/
theorem isAdmissibleTransversal_shiftOR_isometry {n p a b : ℕ} (hp : 1 ≤ p) (hap : a + p ≤ n)
    (hbn : b + p ≤ n) (i j : Fin (imgFinset (shiftOR p a b hp hbn)).card) {x y : Fin n}
    (hx : x ∈ Finset.Icc (⟨a, by omega⟩ : Fin n) ⟨a + p - 1, by omega⟩)
    (hy : y ∈ Finset.Icc (⟨a, by omega⟩ : Fin n) ⟨a + p - 1, by omega⟩)
    (hxi : (shiftOR p a b hp hbn).unop x =
      (imgFinset (shiftOR p a b hp hbn)).orderEmbOfFin rfl i)
    (hyj : (shiftOR p a b hp hbn).unop y =
      (imgFinset (shiftOR p a b hp hbn)).orderEmbOfFin rfl j) :
    Nat.dist x y = Nat.dist i j := by
  rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at hx hy
  have himg := imgFinset_shiftOR p a b hp hap hbn
  have hi := val_orderEmbOfFin_eq_add_of_eq_Icc hp hbn himg i
  have hj := val_orderEmbOfFin_eq_add_of_eq_Icc hp hbn himg j
  have hxv := congrArg Fin.val hxi
  have hyv := congrArg Fin.val hyj
  rw [unop_shiftOR, val_shiftORFun_apply, hi] at hxv
  rw [unop_shiftOR, val_shiftORFun_apply, hj] at hyv
  simp only [Nat.dist_eq_max_sub_min]
  dsimp only at hx hy
  omega

theorem isAdmissibleTransversal_shiftOR {n p a b : ℕ} (hp : 1 ≤ p) (hap : a + p ≤ n)
    (hbn : b + p ≤ n) :
    IsAdmissibleTransversal (shiftOR p a b hp hbn)
      (Finset.Icc ⟨a, by omega⟩ ⟨a + p - 1, by omega⟩) := by
  rw [isAdmissibleTransversal_def]
  have hconv := isConvexTransversal_shiftOR hp hap hbn
  rw [isConvexTransversal_def] at hconv
  exact ⟨hconv.1, fun i j _ hx _ hy hxi hyj ↦
    le_of_eq (isAdmissibleTransversal_shiftOR_isometry hp hap hbn i j hx hy hxi hyj)⟩

theorem shiftOP_inj {n p : ℕ} (hp2 : 2 ≤ p) {a₁ a₂ b₁ b₂ : ℕ}
    (ha₁ : a₁ + p ≤ n) (hb₁ : b₁ + p ≤ n) (hb₂ : b₂ + p ≤ n)
    (h : shiftOP p a₁ b₁ (by omega) hb₁ = shiftOP p a₂ b₂ (by omega) hb₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h0 : ((shiftOP p a₁ b₁ (by omega) hb₁).unop ⟨0, by omega⟩).val =
      ((shiftOP p a₂ b₂ (by omega) hb₂).unop ⟨0, by omega⟩).val := by rw [h]
  simp only [unop_shiftOP, val_shiftOPFun_apply] at h0
  have hbeq : b₁ = b₂ := by omega
  refine ⟨?_, hbeq⟩
  by_contra hane
  rcases lt_or_gt_of_ne hane with hlt | hlt
  · have hstep : ((shiftOP p a₁ b₁ (by omega) hb₁).unop ⟨a₁ + 1, by omega⟩).val =
        ((shiftOP p a₂ b₂ (by omega) hb₂).unop ⟨a₁ + 1, by omega⟩).val := by rw [h]
    simp only [unop_shiftOP, val_shiftOPFun_apply] at hstep; omega
  · have hstep : ((shiftOP p a₁ b₁ (by omega) hb₁).unop ⟨a₂ + 1, by omega⟩).val =
        ((shiftOP p a₂ b₂ (by omega) hb₂).unop ⟨a₂ + 1, by omega⟩).val := by rw [h]
    simp only [unop_shiftOP, val_shiftOPFun_apply] at hstep; omega

theorem shiftOP_eq_shiftOP_iff {n p : ℕ} (hp2 : 2 ≤ p) {a₁ a₂ b₁ b₂ : ℕ}
    (ha₁ : a₁ + p ≤ n) (hb₁ : b₁ + p ≤ n) (hb₂ : b₂ + p ≤ n) :
    shiftOP p a₁ b₁ (by omega) hb₁ = shiftOP p a₂ b₂ (by omega) hb₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨shiftOP_inj hp2 ha₁ hb₁ hb₂, fun ⟨ha, hb⟩ ↦ by subst ha hb; rfl⟩

theorem shiftOP_one_eq_shiftOP_one_iff {n : ℕ} {a₁ a₂ b₁ b₂ : ℕ}
    (hb₁ : b₁ + 1 ≤ n) (hb₂ : b₂ + 1 ≤ n) :
    shiftOP 1 a₁ b₁ le_rfl hb₁ = shiftOP 1 a₂ b₂ le_rfl hb₂ ↔ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ MulOpposite.unop_injective ?_⟩
  · have h0 : ((shiftOP 1 a₁ b₁ le_rfl hb₁).unop ⟨0, by omega⟩).val =
        ((shiftOP 1 a₂ b₂ le_rfl hb₂).unop ⟨0, by omega⟩).val := by rw [h]
    simp only [unop_shiftOP, val_shiftOPFun_apply] at h0; omega
  · subst h; rw [shiftOP_one_eq_const a₁ b₁ hb₁, shiftOP_one_eq_const a₂ b₁ hb₂]

theorem shiftOR_inj {n p : ℕ} (hp2 : 2 ≤ p) {a₁ a₂ b₁ b₂ : ℕ}
    (ha₁ : a₁ + p ≤ n) (hb₁ : b₁ + p ≤ n) (hb₂ : b₂ + p ≤ n)
    (h : shiftOR p a₁ b₁ (by omega) hb₁ = shiftOR p a₂ b₂ (by omega) hb₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hmul := congrArg (· * revMap n) h
  rw [shiftOR_mul_revMap, shiftOR_mul_revMap] at hmul
  have hinj := shiftOP_inj hp2 ha₁ (by omega) (by omega) hmul
  exact ⟨hinj.1, by omega⟩

theorem shiftOR_eq_shiftOR_iff {n p : ℕ} (hp2 : 2 ≤ p) {a₁ a₂ b₁ b₂ : ℕ}
    (ha₁ : a₁ + p ≤ n) (hb₁ : b₁ + p ≤ n) (hb₂ : b₂ + p ≤ n) :
    shiftOR p a₁ b₁ (by omega) hb₁ = shiftOR p a₂ b₂ (by omega) hb₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨shiftOR_inj hp2 ha₁ hb₁ hb₂, fun ⟨ha, hb⟩ ↦ by subst ha hb; rfl⟩

theorem shiftOP_ne_shiftOR {n p₁ p₂ : ℕ} (hp₁ : 2 ≤ p₁) (hp₂ : 1 ≤ p₂)
    {a₁ a₂ b₁ b₂ : ℕ} (ha₁ : a₁ + p₁ ≤ n) (ha₂ : a₂ + p₂ ≤ n)
    (hb₁ : b₁ + p₁ ≤ n) (hb₂ : b₂ + p₂ ≤ n) :
    shiftOP p₁ a₁ b₁ (by omega) hb₁ ≠ shiftOR p₂ a₂ b₂ hp₂ hb₂ := by
  intro heq
  have h0 : ((shiftOP p₁ a₁ b₁ (by omega) hb₁).unop ⟨0, by omega⟩).val =
      ((shiftOR p₂ a₂ b₂ hp₂ hb₂).unop ⟨0, by omega⟩).val := by rw [heq]
  have hlast : ((shiftOP p₁ a₁ b₁ (by omega) hb₁).unop ⟨n - 1, by omega⟩).val =
      ((shiftOR p₂ a₂ b₂ hp₂ hb₂).unop ⟨n - 1, by omega⟩).val := by rw [heq]
  simp only [unop_shiftOP, val_shiftOPFun_apply, unop_shiftOR, val_shiftORFun_apply] at h0 hlast
  omega

theorem mapRank_shiftOP_mul_shiftOP_lt {n p a b c d : ℕ} (hp2 : 2 ≤ p)
    (hbn : b + p ≤ n) (hdn : d + p ≤ n) (hbc : b ≠ c) :
    mapRank (shiftOP p a b (by omega) hbn * shiftOP p c d (by omega) hdn) < p := by
  rw [shiftOP_mul_shiftOP]
  refine (mapRank_shiftOP_le _ _ _ _ _).trans_lt ?_
  omega

theorem mapRank_shiftOR_mul_shiftOR_lt {n p a b c d : ℕ} (hp2 : 2 ≤ p)
    (hbn : b + p ≤ n) (hdn : d + p ≤ n) (hbc : b ≠ c) :
    mapRank (shiftOR p a b (by omega) hbn * shiftOR p c d (by omega) hdn) < p := by
  have h1 := shiftOR_eq_shiftOP_mul_revMap (n := n) p a b (by omega) hbn
  by_cases hcn : c + p ≤ n
  · have h2 : revMap n * shiftOR p c d (by omega) hdn =
        shiftOP p (n - c - p) d (by omega) hdn := revMap_mul_shiftOR p c d (by omega) hcn hdn
    rw [h1, mul_assoc, h2]
    exact mapRank_shiftOP_mul_shiftOP_lt hp2 (by omega) hdn (by omega)
  · push Not at hcn
    by_cases hclt : c < n
    · have hbound : mapRank (shiftOR p c d (by omega) hdn) ≤ n - c := by
        let S : Finset (Fin n) := Finset.Icc ⟨d + p - (n - c), by omega⟩ ⟨d + p - 1, by omega⟩
        have hsub : imgFinset (shiftOR p c d (by omega) hdn) ⊆ S := by
          intro y hy
          obtain ⟨i, rfl⟩ := mem_imgFinset_iff.mp hy
          rw [Finset.mem_Icc, Fin.le_def, Fin.le_def, unop_shiftOR, val_shiftORFun_apply]
          dsimp only; have := i.isLt; omega
        rw [mapRank_def]
        calc (imgFinset (shiftOR p c d (by omega) hdn)).card
            ≤ S.card := Finset.card_le_card hsub
          _ ≤ n - c := by simp only [S, Fin.card_Icc]; omega
      exact (mapRank_mul_le_right _ _).trans_lt (by omega)
    · push Not at hclt
      have hbound : mapRank (shiftOR p c d (by omega) hdn) ≤ 1 := by
        have hsub : imgFinset (shiftOR p c d (by omega) hdn) ⊆ {⟨d + (p - 1), by omega⟩} := by
          intro y hy
          obtain ⟨i, rfl⟩ := mem_imgFinset_iff.mp hy
          rw [Finset.mem_singleton]
          refine Fin.ext ?_
          rw [unop_shiftOR, val_shiftORFun_apply]
          dsimp only; have := i.isLt; omega
        rw [mapRank_def]
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
      exact (mapRank_mul_le_right _ _).trans_lt (by omega)

end ShiftAlgebraLemmas

section DistinguishedElements

theorem etaMap_mem_regOCTSet {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤
    n) : etaMap hp hpn ∈ regOCTSet n := by
  rw [etaMap_def]; exact shiftOP_mem_regOCTSet p (n - p) 0 hp (by omega)

theorem deltaMap_mem_regOCTSet {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    deltaMap hp hpn ∈ regOCTSet n := by
  rw [deltaMap_def]; exact shiftOP_mem_regOCTSet p 0 0 hp (by omega)

theorem tauMap_mem_regOCTSet {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤
    n) : tauMap hp hpn ∈ regOCTSet n := by
  rw [tauMap_def]; exact shiftOP_mem_regOCTSet p 0 (n - p) hp (by omega)

theorem etaStarMap_mem_regORCTSet {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    etaStarMap hp hpn ∈ regORCTSet n := by
  rw [etaStarMap_def]; exact shiftOR_mem_regORCTSet p (n - p) 0 hp (by omega)

theorem deltaStarMap_mem_regORCTSet {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    deltaStarMap hp hpn ∈ regORCTSet n := by
  rw [deltaStarMap_def]; exact shiftOR_mem_regORCTSet p 0 0 hp (by omega)

theorem tauStarMap_mem_regORCTSet {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    tauStarMap hp hpn ∈ regORCTSet n := by
  rw [tauStarMap_def]; exact shiftOR_mem_regORCTSet p 0 (n - p) hp (by omega)

theorem mapRank_etaMap {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) : mapRank (etaMap hp hpn) = p := by
  rw [etaMap_def]; exact mapRank_shiftOP p (n - p) 0 hp (by omega) (by omega)

theorem mapRank_deltaMap {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) : mapRank (deltaMap hp hpn) = p := by
  rw [deltaMap_def]; exact mapRank_shiftOP p 0 0 hp (by omega) (by omega)

theorem mapRank_tauMap {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) : mapRank (tauMap hp hpn) = p := by
  rw [tauMap_def]; exact mapRank_shiftOP p 0 (n - p) hp (by omega) (by omega)

theorem mapRank_etaStarMap {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    mapRank (etaStarMap hp hpn) = p := by
  rw [etaStarMap_def]; exact mapRank_shiftOR p (n - p) 0 hp (by omega) (by omega)

theorem mapRank_deltaStarMap {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    mapRank (deltaStarMap hp hpn) = p := by
  rw [deltaStarMap_def]; exact mapRank_shiftOR p 0 0 hp (by omega) (by omega)

theorem mapRank_tauStarMap {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    mapRank (tauStarMap hp hpn) = p := by
  rw [tauStarMap_def]; exact mapRank_shiftOR p 0 (n - p) hp (by omega) (by omega)

theorem isIdempotentElem_deltaMap {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    IsIdempotentElem (deltaMap hp hpn) := by
  rw [deltaMap_def]; exact isIdempotentElem_shiftOP_self p 0 hp (by omega)

theorem tauMap_mul_etaMap {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    tauMap hp hpn * etaMap hp hpn = deltaMap hp hpn := by
  rw [tauMap_def, etaMap_def, deltaMap_def]
  exact shiftOP_mul_shiftOP_same_rank p 0 (n - p) 0 hp (by omega) (by omega)

theorem etaMap_mul_deltaMap {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    etaMap hp hpn * deltaMap hp hpn = etaMap hp hpn := by
  rw [etaMap_def, deltaMap_def]
  exact shiftOP_mul_shiftOP_same_rank p (n - p) 0 0 hp (by omega) (by omega)

theorem deltaMap_mul_tauMap {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    deltaMap hp hpn * tauMap hp hpn = tauMap hp hpn := by
  rw [deltaMap_def, tauMap_def]
  exact shiftOP_mul_shiftOP_same_rank p 0 0 (n - p) hp (by omega) (by omega)

theorem deltaMap_mul_revMap {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    deltaMap hp hpn * revMap n = tauStarMap hp hpn := by
  rw [deltaMap_def, tauStarMap_def, shiftOP_mul_revMap]; simp only [Nat.sub_zero]

theorem revMap_mul_deltaMap {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    revMap n * deltaMap hp hpn = etaStarMap hp hpn := by
  rw [deltaMap_def, etaStarMap_def, revMap_mul_shiftOP p 0 0 hp (by omega) (by omega)]
  simp only [Nat.sub_zero]

theorem revMap_mul_etaMap {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    revMap n * etaMap hp hpn = deltaStarMap hp hpn := by
  rw [etaMap_def, deltaStarMap_def, revMap_mul_shiftOP p (n - p) 0 hp (by omega) (by omega)]
  have h0 : n - (n - p) - p = 0 := by omega
  simp only [h0]

theorem deltaStarMap_mul_deltaStarMap {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    deltaStarMap hp hpn * deltaStarMap hp hpn = deltaMap hp hpn := by
  rw [deltaStarMap_def, deltaMap_def]
  exact shiftOR_mul_shiftOR_of_eq p 0 0 0 hp (by omega) (by omega)

theorem tauStarMap_mul_etaMap {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    tauStarMap hp hpn * etaMap hp hpn = deltaStarMap hp hpn := by
  rw [tauStarMap_def, etaMap_def, deltaStarMap_def]
  exact shiftOR_mul_shiftOP_of_eq p 0 (n - p) 0 hp (by omega) (by omega)

end DistinguishedElements

end Papers.arxiv_2205_00438
