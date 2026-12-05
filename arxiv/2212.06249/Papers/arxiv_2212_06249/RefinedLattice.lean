module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Cotardo, "Zeta Functions for
   Tensor Codes", arXiv:2212.06249 (v1), https://arxiv.org/abs/2212.06249. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06249.Preliminaries
public import Papers.arxiv_2212_06249.QBinomialBell
public import Papers.arxiv_2212_06249.RefinedDefs

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Section 6.1–6.2: Product-Lattice Structure and Refined Closure Möbius Inversion

This module formalizes Sections 6.1–6.2 (`sec:refined`) of Giuseppe Cotardo,
*Zeta Functions for Tensor Codes* (`arXiv:2212.06249v1`), under standard Lean axioms:

* Product-lattice structure of $\mathfrak{N}^{\mathrm{P}} \cup \{\mathfrak{o}\}$
  (`not:prodlat`), `dimDist`, Remark L1437 equivalences, slice cardinalities, and level sums.
* Refined closure Möbius relations (`thm:BaWbcl`).

## Main declarations

* `Papers.arxiv_2212_06249.insertZeroNLatLattice`,
  `Papers.arxiv_2212_06249.card_refinedAnticodesOfDist`
* `Papers.arxiv_2212_06249.refinedBinomMoment_cl_eq_sum_refinedWeightDist`,
  `Papers.arxiv_2212_06249.refinedWeightDist_cl_eq_sum_refinedBinomMoment`

## Source correspondence

* `Zeta_Functions_for_Tensor_Codes.tex` (`arXiv:2212.06249v1`), Section 6 (`sec:refined`):
  `not:prodlat`, Remark L1437, `thm:BaWbcl`.
-/

public section

namespace Papers.arxiv_2212_06249

open scoped BigOperators


private lemma hr0_of_dims {r : ℕ} {dims : Fin r → ℕ} (h : IsTensorDims dims) : 0 < r :=
  lt_of_lt_of_le (by decide) (isTensorDims_iff.mp h).1

private lemma dims_pos_of_isTensorDims {r : ℕ} {dims : Fin r → ℕ}
    (h : IsTensorDims dims) (i : Fin r) : 0 < dims i :=
  lt_of_lt_of_le (by decide) ((isTensorDims_iff.mp h).2.1.trans ((isTensorDims_iff.mp h).2.2.1 i))

private lemma firstDim_mul_ravagnaniStep {r : ℕ} {dims : Fin r → ℕ} (h : IsTensorDims dims) :
    firstDim dims * ravagnaniStep dims = totalDim dims := by
  have hr := hr0_of_dims h; rw [ravagnaniStep_def, firstDim_of_pos dims hr, totalDim_def]
  exact Nat.mul_div_cancel' (Finset.dvd_prod_of_mem dims (Finset.mem_univ (⟨0, hr⟩ : Fin r)))

private lemma ravagnaniStep_pos {r : ℕ} {dims : Fin r → ℕ} (h : IsTensorDims dims) :
    0 < ravagnaniStep dims := Nat.pos_of_ne_zero fun h0 ↦ by
  have hm := firstDim_mul_ravagnaniStep h
  rw [h0, mul_zero, totalDim_def, eq_comm, Finset.prod_eq_zero_iff] at hm
  rcases hm with ⟨i, _, hi⟩; exact (dims_pos_of_isTensorDims h i).ne' hi

private lemma one_lt_card_rat (Fq : Type*) [Field Fq] [Fintype Fq] :
    (1 : ℚ) < (Fintype.card Fq : ℚ) := by exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card Fq)

private lemma finrank_le_totalDim {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C : TensorCode Fq dims) : Module.finrank Fq ↥C ≤ totalDim dims := by
  simpa [finrank_tensorSpace] using Submodule.finrank_le C

private lemma tensorWeight_le_of_mem {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    {A : Finset (TensorCode Fq dims)} {C B : TensorCode Fq dims} {j : ℕ} (hBA : B ∈ A)
    (hjB : j ≤ Module.finrank Fq ↥(C ⊓ B)) : tensorWeight A C j ≤ Module.finrank Fq ↥B := by
  rw [tensorWeight_def, ite_eq_left ⟨B, hBA, hjB⟩]; exact Nat.sInf_le ⟨B, hBA, hjB, rfl⟩

private lemma slotTuple_map_self {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ} (i : Fin r)
    (h : dims i = dims i) (W : Submodule Fq (Fin (dims i) → Fq)) :
    W.map (LinearEquiv.funCongrLeft Fq Fq (finCongr h)).toLinearMap = W := by
  rw [show (LinearEquiv.funCongrLeft Fq Fq (finCongr h)).toLinearMap = LinearMap.id from by
    ext _ _; simp, Submodule.map_id]

private lemma slotAnticode_bot_eq {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ} (i : Fin r) :
    slotAnticode (Fq := Fq) (dims := dims) i ⊥ = ⊥ := (slotAnticode_def i _).trans
  (closureSubspace_eq_bot_iff.mpr ⟨i, by rw [dite_eq_left rfl, Submodule.map_bot]⟩)

private lemma slotAnticode_inj {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (hpos : ∀ j : Fin r, 0 < dims j) (i : Fin r) :
    Function.Injective (slotAnticode (Fq := Fq) (dims := dims) i) := fun _ _ h ↦ le_antisymm
  ((slotAnticode_le_slotAnticode_same_iff hpos).mp h.le)
  ((slotAnticode_le_slotAnticode_same_iff hpos).mp h.ge)

private lemma anticodeFamily_subset_closureAnticodes {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    (dims : Fin r → ℕ) (P : RefinedKind) :
    anticodeFamily Fq dims P.toAnticodeKind ⊆ closureAnticodes Fq dims := fun _ hA ↦ by
  cases P with
  | cl => simpa using hA
  | D => obtain ⟨_, _, i, _, W, rfl⟩ := mem_delsarteAnticodes_iff.mp (by simpa using hA)
         exact mem_closureAnticodes_iff.mpr ⟨_, (slotAnticode_def i W).symm⟩
  | R => obtain ⟨i, _, W, rfl⟩ := mem_ravagnaniAnticodes_iff.mp (by simpa using hA)
         exact mem_closureAnticodes_iff.mpr ⟨_, (slotAnticode_def i W).symm⟩

/-- Both `⊥` and `⊤` belong to every anticode family `mathcal{A}^P` under `IsTensorDims`. -/
theorem bot_top_mem_anticodeFamily {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (P : RefinedKind) :
    (⊥ : TensorCode Fq dims) ∈ anticodeFamily Fq dims P.toAnticodeKind ∧
      (⊤ : TensorCode Fq dims) ∈ anticodeFamily Fq dims P.toAnticodeKind := by
  have hr0 := hr0_of_dims hdims; have hr := (isTensorDims_iff.mp hdims).1
  have hne : (⟨0, hr0⟩ : Fin r) ≠ ⟨r - 1, Nat.sub_lt hr0 Nat.one_pos⟩ :=
    fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  have htop := (slotAnticode_eq_top_iff (Fq := Fq) (dims_pos_of_isTensorDims hdims)
    (i := ⟨0, hr0⟩)).mpr rfl
  cases P <;> simp only [RefinedKind.toAnticodeKind_cl, RefinedKind.toAnticodeKind_D,
    RefinedKind.toAnticodeKind_R, anticodeFamily_cl, anticodeFamily_D, anticodeFamily_R,
    mem_closureAnticodes_iff, mem_delsarteAnticodes_iff, mem_ravagnaniAnticodes_iff]
  · exact ⟨⟨fun _ ↦ ⊥, closureSubspace_eq_bot_iff.mpr ⟨⟨0, hr0⟩, rfl⟩⟩,
      ⟨fun _ ↦ ⊤, (closureSubspace_eq_top_iff (dims_pos_of_isTensorDims hdims)).mpr fun _ ↦ rfl⟩⟩
  · exact ⟨⟨_, (lastDim_of_pos dims hr0).symm, ⟨0, hr0⟩, hne, ⊥, slotAnticode_bot_eq _⟩,
      ⟨_, (lastDim_of_pos dims hr0).symm, ⟨0, hr0⟩, hne, ⊤, htop⟩⟩
  · exact ⟨⟨⟨0, hr0⟩, (firstDim_of_pos dims hr0).symm, ⊥, slotAnticode_bot_eq _⟩,
      ⟨⟨0, hr0⟩, (firstDim_of_pos dims hr0).symm, ⊤, htop⟩⟩

private lemma nLatCl_nonneg {r : ℕ} {dims : Fin r → ℕ} {a : ZTuple r} (ha : a ∈ nLatCl dims)
    (i : Fin r) : 0 ≤ a i := le_trans (by decide) (mem_nLatCl_iff.mp ha i).1

private lemma zeroTuple_le_of_mem_nLatCl {r : ℕ} {dims : Fin r → ℕ} {a : ZTuple r}
    (ha : a ∈ nLatCl dims) : zeroTuple r ≤ a :=
  fun i ↦ (zeroTuple_apply i).symm ▸ nLatCl_nonneg ha i

private lemma le_fullTuple_of_mem_nLatCl {r : ℕ} {dims : Fin r → ℕ} {a : ZTuple r}
    (ha : a ∈ nLatCl dims) : a ≤ fullTuple dims :=
  fun i ↦ (fullTuple_apply dims i).symm ▸ (mem_nLatCl_iff.mp ha i).2

/-- Every finite lattice `mathfrak{N}^P` is contained in `mathfrak{N}^{cl}`. -/
theorem nLat_subset_nLatCl {r : ℕ} (dims : Fin r → ℕ) (P : RefinedKind) :
    nLat dims P ⊆ nLatCl dims := fun _ h ↦ by cases P with
  | cl => exact nLat_cl dims ▸ h
  | D => exact (mem_nLatD_iff.mp (nLat_D dims ▸ h)).1
  | R => exact (mem_nLatR_iff.mp (nLat_R dims ▸ h)).1

private lemma zeroTuple_le_of_mem_insert {r : ℕ} {dims : Fin r → ℕ} {P : RefinedKind}
    {a : ZTuple r} (ha : a ∈ insert (zeroTuple r) (nLat dims P)) : zeroTuple r ≤ a :=
  (Finset.mem_insert.mp ha).elim (· ▸ le_rfl)
    fun h ↦ zeroTuple_le_of_mem_nLatCl (nLat_subset_nLatCl dims P h)

private lemma tupleProd_zeroTuple {r : ℕ} (hr0 : 0 < r) : tupleProd (zeroTuple r) = 0 :=
  tupleProd_def _ ▸ Finset.prod_eq_zero (Finset.mem_univ ⟨0, hr0⟩) (zeroTuple_apply _)

private lemma nLatCl_ne_zeroTuple {r : ℕ} (hr0 : 0 < r) {dims : Fin r → ℕ} {a : ZTuple r}
    (ha : a ∈ nLatCl dims) : a ≠ zeroTuple r := fun h0 ↦ by
  have := (mem_nLatCl_iff.mp ha ⟨0, hr0⟩).1; have := congrFun h0 ⟨0, hr0⟩
  rw [zeroTuple_apply] at this; omega

private lemma cast_prod_qBinom (Fq : Type*) [Fintype Fq] {r : ℕ} (n k : Fin r → ℕ) :
    ((∏ i : Fin r, qBinom (Fintype.card Fq) (n i) (k i) : ℕ) : ℚ) =
      ∏ i : Fin r, (qBinom (Fintype.card Fq) (n i) (k i) : ℚ) := by
  rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun i _ ↦ by
    exact_mod_cast (Nat.castRingHom ℚ).map_qBinom (Fintype.card Fq) (n i) (k i)

private lemma prod_qBinom_ne_zero (Fq : Type*) [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    {a : ZTuple r} (ha : a ∈ nLatCl dims) :
    (∏ i : Fin r, (qBinom (Fintype.card Fq) (dims i) (a i).toNat : ℚ)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ have := (mem_nLatCl_iff.mp ha i).1
    have := (mem_nLatCl_iff.mp ha i).2; qBinom_rat_ne_zero (one_lt_card_rat Fq) (by omega)

/-- Product formula for `ravagnaniTupleAt` at a coordinate `i ∈ δ_1`: `⟦a_i(x)⟧ = (n/n_1)·x`. -/
theorem tupleProd_ravagnaniTupleAt_eq_mul {r : ℕ} {dims : Fin r → ℕ}
    (hdims : IsTensorDims dims) {i : Fin r} (hi : i ∈ firstDeltaSet dims) (x : ℤ) :
    tupleProd (ravagnaniTupleAt dims i x) = (ravagnaniStep dims : ℤ) * x := by
  rw [tupleProd_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ravagnaniTupleAt_self]
  have h2 : (dims i : ℤ) * ∏ ℓ ∈ Finset.univ.erase i, ravagnaniTupleAt dims i x ℓ =
      (totalDim dims : ℤ) := by
    rw [totalDim_def, Nat.cast_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    exact congrArg _ (Finset.prod_congr rfl fun ℓ hℓ ↦
      ravagnaniTupleAt_of_ne dims (Finset.ne_of_mem_erase hℓ) x)
  have h3 : (dims i : ℤ) * (ravagnaniStep dims : ℤ) = (totalDim dims : ℤ) := by
    exact_mod_cast (mem_firstDeltaSet_iff.mp hi ▸ firstDim_mul_ravagnaniStep hdims)
  rw [mul_left_cancel₀ (Int.ofNat_ne_zero.mpr (dims_pos_of_isTensorDims hdims i).ne')
    (h2.trans h3.symm), mul_comm]

/-! ### 1. Product Lattices, `dimDist`, Remark L1437 & Slice Cardinalities -/

/-- Closure of $\mathfrak{N}^{\mathrm{cl}}$ under componentwise meet. -/
theorem inf_mem_nLatCl {r : ℕ} {dims : Fin r → ℕ} {a b : ZTuple r}
    (ha : a ∈ nLatCl dims) (hb : b ∈ nLatCl dims) : a ⊓ b ∈ nLatCl dims := mem_nLatCl_iff.mpr
  fun i ↦ ⟨le_inf (mem_nLatCl_iff.mp ha i).1 (mem_nLatCl_iff.mp hb i).1,
    inf_le_left.trans (mem_nLatCl_iff.mp ha i).2⟩

/-- Closure of $\mathfrak{N}^{\mathrm{cl}}$ under componentwise join. -/
theorem sup_mem_nLatCl {r : ℕ} {dims : Fin r → ℕ} {a b : ZTuple r}
    (ha : a ∈ nLatCl dims) (hb : b ∈ nLatCl dims) : a ⊔ b ∈ nLatCl dims := mem_nLatCl_iff.mpr
  fun i ↦ ⟨(mem_nLatCl_iff.mp ha i).1.trans le_sup_left,
    sup_le (mem_nLatCl_iff.mp ha i).2 (mem_nLatCl_iff.mp hb i).2⟩

/-- Closure of $\mathfrak{N}^{\mathrm{cl}} \cup \{\mathfrak{o}\}$ under componentwise meet. -/
theorem inf_mem_insert_zeroTuple_nLatCl {r : ℕ} {dims : Fin r → ℕ} {a b : ZTuple r}
    (ha : a ∈ insert (zeroTuple r) (nLatCl dims))
    (hb : b ∈ insert (zeroTuple r) (nLatCl dims)) :
    a ⊓ b ∈ insert (zeroTuple r) (nLatCl dims) := by
  rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
  exacts [by simp, by rw [inf_eq_left.mpr (zeroTuple_le_of_mem_nLatCl hb')]; simp,
    by rw [inf_eq_right.mpr (zeroTuple_le_of_mem_nLatCl ha')]; simp,
    Finset.mem_insert_of_mem (inf_mem_nLatCl ha' hb')]

/-- Closure of $\mathfrak{N}^{\mathrm{cl}} \cup \{\mathfrak{o}\}$ under componentwise join. -/
theorem sup_mem_insert_zeroTuple_nLatCl {r : ℕ} {dims : Fin r → ℕ} {a b : ZTuple r}
    (ha : a ∈ insert (zeroTuple r) (nLatCl dims))
    (hb : b ∈ insert (zeroTuple r) (nLatCl dims)) :
    a ⊔ b ∈ insert (zeroTuple r) (nLatCl dims) := by
  rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
  exacts [by simp, by rw [sup_eq_right.mpr (zeroTuple_le_of_mem_nLatCl hb')]; simp [hb'],
    by rw [sup_eq_left.mpr (zeroTuple_le_of_mem_nLatCl ha')]; simp [ha'],
    Finset.mem_insert_of_mem (sup_mem_nLatCl ha' hb')]

/-- Under standing tensor dimension assumptions, $\mathfrak{n} \in \mathfrak{N}^{\mathrm{P}}$
for every $\mathrm{P} \in \{\mathrm{cl}, \mathrm{D}, \mathrm{R}\}$. -/
theorem fullTuple_mem_nLat {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims)
    (P : RefinedKind) : fullTuple dims ∈ nLat dims P := by
  have hr := (isTensorDims_iff.mp hdims).1; have hr0 := hr0_of_dims hdims
  have hcl : fullTuple dims ∈ nLatCl dims := mem_nLatCl_iff.mpr fun i ↦ by
    have := dims_pos_of_isTensorDims hdims i; rw [fullTuple_apply]; omega
  cases P with
  | cl => exact nLat_cl dims ▸ hcl
  | D => exact nLat_D dims ▸ mem_nLatD_iff.mpr ⟨hcl, inZLatD_iff.mpr ⟨⟨0, hr0⟩,
      inZLatDAt_iff.mpr ⟨Or.inl (by dsimp; omega), fun j _ ↦ fullTuple_apply dims j⟩⟩⟩
  | R => exact nLat_R dims ▸ mem_nLatR_iff.mpr ⟨hcl, inZLatR_iff.mpr ⟨⟨0, hr0⟩,
      inZLatRAt_iff.mpr ⟨mem_firstDeltaSet_iff.mpr (firstDim_of_pos dims hr0),
        fun j _ ↦ fullTuple_apply dims j⟩⟩⟩

private lemma exists_slot_of_mem_nLat {r : ℕ} {dims : Fin r → ℕ} {P : RefinedKind}
    (hP : P = .D ∨ P = .R) {a : ZTuple r} (ha : a ∈ nLat dims P) : ∃ i : Fin r,
      (∀ j : Fin r, j ≠ i → a j = (dims j : ℤ)) ∧
        ((P = .D → InZLatDAt dims i a) ∧ (P = .R → InZLatRAt dims i a)) := by
  rcases hP with rfl | rfl
  · obtain ⟨i, hi⟩ := inZLatD_iff.mp (mem_nLatD_iff.mp (nLat_D dims ▸ ha)).2
    refine ⟨i, (inZLatDAt_iff.mp hi).2, fun _ ↦ hi, fun h ↦ ?_⟩
    cases h
  · obtain ⟨i, hi⟩ := inZLatR_iff.mp (mem_nLatR_iff.mp (nLat_R dims ▸ ha)).2
    refine ⟨i, (inZLatRAt_iff.mp hi).2, fun h ↦ ?_, fun _ ↦ hi⟩
    cases h

private lemma exists_glb_slot_nLat {r : ℕ} {dims : Fin r → ℕ} {P : RefinedKind}
    (hP : P = .D ∨ P = .R) {a b : ZTuple r} (ha : a ∈ insert (zeroTuple r) (nLat dims P))
    (hb : b ∈ insert (zeroTuple r) (nLat dims P)) : ∃ g ∈ insert (zeroTuple r) (nLat dims P),
      g ≤ a ∧ g ≤ b ∧ ∀ c ∈ insert (zeroTuple r) (nLat dims P), c ≤ a → c ≤ b → c ≤ g := by
  rcases Finset.mem_insert.mp ha with rfl | haP
  · exact ⟨_, Finset.mem_insert_self _ _, le_rfl, zeroTuple_le_of_mem_insert hb, fun _ _ h _ ↦ h⟩
  rcases Finset.mem_insert.mp hb with rfl | hbP
  · exact ⟨_, Finset.mem_insert_self _ _, zeroTuple_le_of_mem_insert ha, le_rfl, fun _ _ _ h ↦ h⟩
  by_cases haf : a = fullTuple dims
  · exact ⟨b, hb, haf ▸ le_fullTuple_of_mem_nLatCl (nLat_subset_nLatCl dims P hbP), le_rfl,
      fun _ _ _ h ↦ h⟩
  by_cases hbf : b = fullTuple dims
  · exact ⟨a, ha, le_rfl, hbf ▸ le_fullTuple_of_mem_nLatCl (nLat_subset_nLatCl dims P haP),
      fun _ _ h _ ↦ h⟩
  obtain ⟨ia, hia, _⟩ := exists_slot_of_mem_nLat hP haP
  obtain ⟨ib, hib, _⟩ := exists_slot_of_mem_nLat hP hbP
  rcases eq_or_ne ia ib with rfl | hne
  · by_cases hle : a ia ≤ b ia
    · exact ⟨a, ha, le_rfl, fun j ↦ (eq_or_ne j ia).elim (· ▸ hle)
        fun h ↦ by rw [hia j h, hib j h], fun _ _ h _ ↦ h⟩
    · exact ⟨b, hb, fun j ↦ (eq_or_ne j ia).elim (· ▸ (not_le.mp hle).le)
        fun h ↦ by rw [hib j h, hia j h], le_rfl, fun _ _ _ h ↦ h⟩
  · refine ⟨zeroTuple r, Finset.mem_insert_self _ _, zeroTuple_le_of_mem_insert ha,
      zeroTuple_le_of_mem_insert hb, fun c hc hca hcb ↦ ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hcP; · exact le_rfl
    exfalso; obtain ⟨ic, hic, _⟩ := exists_slot_of_mem_nLat hP hcP
    have hfull : ∀ {x : ZTuple r} {ix}, x ∈ nLatCl dims → (∀ j ≠ ix, x j = (dims j : ℤ)) →
        ic ≠ ix → c ≤ x → x = fullTuple dims := fun {x ix} hx hix hne' hcx ↦ funext fun j ↦
      (eq_or_ne j ix).elim (fun hj ↦ hj ▸ (fullTuple_apply dims ix).symm ▸ le_antisymm
        (mem_nLatCl_iff.mp hx ix).2 (hic ix hne'.symm ▸ hcx ix))
        fun hj ↦ (hix j hj).trans (fullTuple_apply dims j).symm
    rcases eq_or_ne ic ia with rfl | hca_ne
    exacts [hbf (hfull (nLat_subset_nLatCl dims P hbP) hib hne hcb),
      haf (hfull (nLat_subset_nLatCl dims P haP) hia hca_ne hca)]

private lemma exists_lub_slot_nLat {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims)
    {P : RefinedKind} (hP : P = .D ∨ P = .R) {a b : ZTuple r}
    (ha : a ∈ insert (zeroTuple r) (nLat dims P)) (hb : b ∈ insert (zeroTuple r) (nLat dims P)) :
    ∃ l ∈ insert (zeroTuple r) (nLat dims P),
      a ≤ l ∧ b ≤ l ∧ ∀ c ∈ insert (zeroTuple r) (nLat dims P), a ≤ c → b ≤ c → l ≤ c := by
  rcases Finset.mem_insert.mp ha with rfl | haP
  · exact ⟨b, hb, zeroTuple_le_of_mem_insert hb, le_rfl, fun _ _ _ h ↦ h⟩
  rcases Finset.mem_insert.mp hb with rfl | hbP
  · exact ⟨a, ha, le_rfl, zeroTuple_le_of_mem_insert ha, fun _ _ h _ ↦ h⟩
  have hcl := sup_mem_nLatCl (nLat_subset_nLatCl dims P haP) (nLat_subset_nLatCl dims P hbP)
  obtain ⟨ia, hia, hiaD, hiaR⟩ := exists_slot_of_mem_nLat hP haP
  obtain ⟨ib, hib, _⟩ := exists_slot_of_mem_nLat hP hbP
  rcases eq_or_ne ia ib with rfl | hne
  · refine ⟨a ⊔ b, Finset.mem_insert_of_mem ?_, le_sup_left, le_sup_right, fun _ _ ↦ sup_le⟩
    rcases hP with rfl | rfl
    · exact nLat_D dims ▸ mem_nLatD_iff.mpr ⟨hcl, inZLatD_iff.mpr ⟨ia, inZLatDAt_iff.mpr
        ⟨(inZLatDAt_iff.mp (hiaD rfl)).1, fun j hj ↦ by simp [hia j hj, hib j hj]⟩⟩⟩
    · exact nLat_R dims ▸ mem_nLatR_iff.mpr ⟨hcl, inZLatR_iff.mpr ⟨ia, inZLatRAt_iff.mpr
        ⟨(inZLatRAt_iff.mp (hiaR rfl)).1, fun j hj ↦ by simp [hia j hj, hib j hj]⟩⟩⟩
  · refine ⟨fullTuple dims, Finset.mem_insert_of_mem (fullTuple_mem_nLat hdims P),
      le_fullTuple_of_mem_nLatCl (nLat_subset_nLatCl dims P haP),
      le_fullTuple_of_mem_nLatCl (nLat_subset_nLatCl dims P hbP), fun c hc hac hbc ↦ ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | _
    · have := (mem_nLatCl_iff.mp (nLat_subset_nLatCl dims P haP) ia).1
      have := hac ia; rw [zeroTuple_apply] at this; linarith
    · exact fun j ↦ (eq_or_ne j ia).elim
        (by rintro rfl; rw [fullTuple_apply, ← hib j hne]; exact hbc j)
        fun hj ↦ by rw [fullTuple_apply, ← hia j hj]; exact hac j

/-- Existence of the greatest lower bound inside $\mathfrak{N}^{\mathrm{P}} \cup \{\mathfrak{o}\}$
with the induced product order (`not:prodlat`). -/
theorem exists_glb_insert_zeroTuple_nLat {r : ℕ} {dims : Fin r → ℕ}
    (P : RefinedKind) {a b : ZTuple r}
    (ha : a ∈ insert (zeroTuple r) (nLat dims P))
    (hb : b ∈ insert (zeroTuple r) (nLat dims P)) :
    ∃ g ∈ insert (zeroTuple r) (nLat dims P),
      g ≤ a ∧ g ≤ b ∧ ∀ c ∈ insert (zeroTuple r) (nLat dims P), c ≤ a → c ≤ b → c ≤ g := by
  cases P with
  | cl => rw [nLat_cl] at ha hb ⊢; exact ⟨a ⊓ b, inf_mem_insert_zeroTuple_nLatCl ha hb,
      inf_le_left, inf_le_right, fun _ _ ↦ le_inf⟩
  | D => exact exists_glb_slot_nLat (Or.inl rfl) ha hb
  | R => exact exists_glb_slot_nLat (Or.inr rfl) ha hb

/-- Existence of the least upper bound inside $\mathfrak{N}^{\mathrm{P}} \cup \{\mathfrak{o}\}$
with the induced product order (`not:prodlat`). -/
theorem exists_lub_insert_zeroTuple_nLat {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims)
    (P : RefinedKind) {a b : ZTuple r}
    (ha : a ∈ insert (zeroTuple r) (nLat dims P))
    (hb : b ∈ insert (zeroTuple r) (nLat dims P)) :
    ∃ l ∈ insert (zeroTuple r) (nLat dims P),
      a ≤ l ∧ b ≤ l ∧ ∀ c ∈ insert (zeroTuple r) (nLat dims P), a ≤ c → b ≤ c → l ≤ c := by
  cases P with
  | cl => rw [nLat_cl] at ha hb ⊢; exact ⟨a ⊔ b, sup_mem_insert_zeroTuple_nLatCl ha hb,
      le_sup_left, le_sup_right, fun _ _ ↦ sup_le⟩
  | D => exact exists_lub_slot_nLat hdims (Or.inl rfl) ha hb
  | R => exact exists_lub_slot_nLat hdims (Or.inr rfl) ha hb

/-- Lattice structure on $\mathfrak{N}^{\mathrm{P}} \cup \{\mathfrak{o}\}$ equipped with the
induced product partial order (`not:prodlat`). -/
@[instance_reducible]
noncomputable def insertZeroNLatLattice {r : ℕ} (dims : Fin r → ℕ) (P : RefinedKind)
    (hdims : IsTensorDims dims) :
    Lattice { a : ZTuple r // a ∈ insert (zeroTuple r) (nLat dims P) } :=
  let g := fun a b : { a : ZTuple r // a ∈ insert (zeroTuple r) (nLat dims P) } ↦
    exists_glb_insert_zeroTuple_nLat P a.2 b.2
  let l := fun a b : { a : ZTuple r // a ∈ insert (zeroTuple r) (nLat dims P) } ↦
    exists_lub_insert_zeroTuple_nLat hdims P a.2 b.2
  { Subtype.partialOrder _ with
    inf := fun a b ↦ ⟨_, (g a b).choose_spec.1⟩, sup := fun a b ↦ ⟨_, (l a b).choose_spec.1⟩
    inf_le_left := fun a b ↦ (g a b).choose_spec.2.1
    inf_le_right := fun a b ↦ (g a b).choose_spec.2.2.1
    le_inf := fun c a b ↦ (g a b).choose_spec.2.2.2 c.1 c.2
    le_sup_left := fun a b ↦ (l a b).choose_spec.2.1
    le_sup_right := fun a b ↦ (l a b).choose_spec.2.2.1
    sup_le := fun a b c ↦ (l a b).choose_spec.2.2.2 c.1 c.2 }

/-- Dimension distribution of a nonzero closure-type anticode $\bigotimes_{i=1}^r U_i$:
$\mathrm{dd}(\bigotimes_{i=1}^r U_i) =
(\dim_{\mathbb{F}_q} U_1, \ldots, \dim_{\mathbb{F}_q} U_r)$. -/
theorem dimDist_closureSubspace_of_ne_bot {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} {U : ∀ i : Fin r, Submodule Fq (Fin (dims i) → Fq)}
    (hne : closureSubspace U ≠ ⊥) :
    dimDist (closureSubspace U) = fun i ↦ (Module.finrank Fq ↥(U i) : ℤ) := by
  obtain ⟨V, hVU, hdim⟩ := exists_closureSubspace_of_ne_bot hne ⟨U, rfl⟩
  rw [hdim, closureSubspace_inj_of_ne_bot hne hVU.symm]

private lemma dimDist_slotAnticode_of_ne_bot {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (i : Fin r) {W : Submodule Fq (Fin (dims i) → Fq)}
    (hne : slotAnticode i W ≠ ⊥) :
    dimDist (slotAnticode i W) = ravagnaniTupleAt dims i (Module.finrank Fq ↥W) := by
  rw [slotAnticode_def] at hne ⊢; rw [dimDist_closureSubspace_of_ne_bot hne]; funext ℓ
  rcases eq_or_ne ℓ i with rfl | hℓ
  · rw [ravagnaniTupleAt_self, dite_eq_left rfl, slotTuple_map_self _ rfl]
  · rw [ravagnaniTupleAt_of_ne dims hℓ, dite_eq_right hℓ, finrank_top, Module.finrank_fin_fun]

private lemma dimDist_ne_zeroTuple_of_ne_bot {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    (hr0 : 0 < r) {dims : Fin r → ℕ} {A : TensorCode Fq dims}
    (hAcl : A ∈ closureAnticodes Fq dims) (hbot : A ≠ ⊥) : dimDist A ≠ zeroTuple r := fun h0 ↦ by
  obtain ⟨U, rfl⟩ := mem_closureAnticodes_iff.mp hAcl
  have := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp
    fun hU0 ↦ hbot (closureSubspace_eq_bot_iff.mpr ⟨⟨0, hr0⟩, hU0⟩))
  have := congrFun ((dimDist_closureSubspace_of_ne_bot hbot).symm.trans h0) ⟨0, hr0⟩
  rw [zeroTuple_apply] at this; omega

/-- For any closure-type anticode $A \in \mathcal{A}^{\mathrm{cl}}$, the product of the entries of
$\mathrm{dd}(A)$ equals $\dim_{\mathbb{F}_q}(A)$. -/
theorem tupleProd_dimDist_of_mem_closureAnticodes {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} {A : TensorCode Fq dims} (hA : A ∈ closureAnticodes Fq dims) :
    tupleProd (dimDist A) = (Module.finrank Fq ↥A : ℤ) := by
  obtain ⟨U, rfl⟩ := mem_closureAnticodes_iff.mp hA
  by_cases hbot : closureSubspace U = ⊥
  · obtain ⟨i₀, _⟩ := closureSubspace_eq_bot_iff.mp hbot
    rw [hbot, dimDist_bot, finrank_bot, Nat.cast_zero, tupleProd_def]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (zeroTuple_apply i₀)
  · rw [dimDist_closureSubspace_of_ne_bot hbot, tupleProd_def, finrank_closureSubspace]; push_cast
    rfl

/-- Every closure-type anticode $A \in \mathcal{A}^{\mathrm{cl}}$ satisfies
$\mathrm{dd}(A) \in \mathfrak{N}^{\mathrm{cl}} \cup \{\mathfrak{o}\}$ (Remark L1437(1)). -/
theorem mem_closureAnticodes_dimDist_mem {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} {A : TensorCode Fq dims} (hA : A ∈ closureAnticodes Fq dims) :
    dimDist A ∈ insert (zeroTuple r) (nLatCl dims) := by
  by_cases hbot : A = ⊥
  · rw [hbot, dimDist_bot]; exact Finset.mem_insert_self _ _
  · obtain ⟨U, rfl⟩ := mem_closureAnticodes_iff.mp hA; rw [dimDist_closureSubspace_of_ne_bot hbot]
    refine Finset.mem_insert_of_mem (mem_nLatCl_iff.mpr fun i ↦ ⟨?_, ?_⟩)
    · exact_mod_cast Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp
        fun h0 ↦ hbot (closureSubspace_eq_bot_iff.mpr ⟨i, h0⟩))
    · exact_mod_cast (by simpa using Submodule.finrank_le (U i) :
        Module.finrank Fq ↥(U i) ≤ dims i)

private lemma closureSubspace_of_dimDist_eq {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    {U : ∀ j : Fin r, Submodule Fq (Fin (dims j) → Fq)} (i : Fin r)
    (hall : ∀ j : Fin r, j ≠ i → (Module.finrank Fq ↥(U j) : ℤ) = (dims j : ℤ)) :
    closureSubspace U = slotAnticode i (U i) := by
  rw [slotAnticode_def]; congr 1; funext j; rcases eq_or_ne j i with rfl | hji
  · rw [dite_eq_left rfl]; exact (slotTuple_map_self j rfl (U j)).symm
  · rw [dite_eq_right hji]
    exact Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using hall j hji)

/-- Characterization of Delsarte-type anticodes among closure-type anticodes via dimension
distributions (Remark L1437(2)). -/
theorem mem_delsarteAnticodes_iff_dimDist_mem {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    (hr : 2 ≤ r) {dims : Fin r → ℕ} {A : TensorCode Fq dims}
    (hA : A ∈ closureAnticodes Fq dims) :
    A ∈ delsarteAnticodes Fq dims ↔ dimDist A ∈ insert (zeroTuple r) (nLatD dims) := by
  have hr0 : 0 < r := by omega
  by_cases hbot : A = ⊥
  · subst hbot; simp only [dimDist_bot, Finset.mem_insert_self, iff_true, mem_delsarteAnticodes_iff]
    exact ⟨⟨r - 1, Nat.sub_lt hr0 Nat.one_pos⟩, (lastDim_of_pos dims hr0).symm, ⟨0, hr0⟩,
      fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, ⊥, slotAnticode_bot_eq _⟩
  constructor
  · intro hD
    have hcl := (Finset.mem_insert.mp (mem_closureAnticodes_dimDist_mem hA)).resolve_left
      (dimDist_ne_zeroTuple_of_ne_bot hr0 hA hbot)
    obtain ⟨p, hp, i, hip, W, rfl⟩ := mem_delsarteAnticodes_iff.mp hD
    refine Finset.mem_insert_of_mem (mem_nLatD_iff.mpr ⟨hcl, inZLatD_iff.mpr ⟨i,
      inZLatDAt_iff.mpr (dimDist_slotAnticode_of_ne_bot i hbot ▸
        ⟨?_, fun j hji ↦ ravagnaniTupleAt_of_ne dims hji _⟩)⟩⟩)
    by_cases hlt : i.1 + 1 < r; · exact Or.inl hlt
    · right; have hiL : i = ⟨r - 1, Nat.sub_lt hr0 Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
      exact Finset.one_lt_card.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [lastDim_of_pos dims hr0, hiL]⟩,
        p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.symm⟩, hip⟩
  · intro hdd
    have hnD := (Finset.mem_insert.mp hdd).resolve_left
      (dimDist_ne_zeroTuple_of_ne_bot hr0 hA hbot)
    obtain ⟨U, rfl⟩ := mem_closureAnticodes_iff.mp hA
    obtain ⟨i, hiD⟩ := inZLatD_iff.mp (mem_nLatD_iff.mp hnD).2
    obtain ⟨hcond, hall⟩ := inZLatDAt_iff.mp hiD
    rw [dimDist_closureSubspace_of_ne_bot hbot] at hall
    rw [closureSubspace_of_dimDist_eq i hall, mem_delsarteAnticodes_iff]
    rcases hcond with hlt | hcard
    · exact ⟨⟨r - 1, Nat.sub_lt hr0 Nat.one_pos⟩, (lastDim_of_pos dims hr0).symm, i,
        fun h ↦ by have := congrArg Fin.val h; simp only at this; omega, U i, rfl⟩
    · obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := Finset.one_lt_card.mp hcard
      rw [Finset.mem_filter] at hp₁ hp₂; by_cases hpi : p₁ = i
      exacts [⟨p₂, hp₂.2.symm, i, hpi ▸ hpne, U i, rfl⟩, ⟨p₁, hp₁.2.symm, i, Ne.symm hpi, U i, rfl⟩]

/-- Characterization of Ravagnani-type anticodes among closure-type anticodes via dimension
distributions under standing tensor dimension assumptions (Remark L1437(3)). -/
theorem mem_ravagnaniAnticodes_iff_dimDist_mem {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) {A : TensorCode Fq dims}
    (hA : A ∈ closureAnticodes Fq dims) :
    A ∈ ravagnaniAnticodes Fq dims ↔ dimDist A ∈ insert (zeroTuple r) (nLatR dims) := by
  have hr0 := hr0_of_dims hdims
  by_cases hbot : A = ⊥
  · have h := (bot_top_mem_anticodeFamily (Fq := Fq) hdims .R).1
    rw [RefinedKind.toAnticodeKind_R, anticodeFamily_R] at h
    subst hbot; simp only [h, dimDist_bot, Finset.mem_insert_self]
  constructor
  · intro hR
    have hcl := (Finset.mem_insert.mp (mem_closureAnticodes_dimDist_mem hA)).resolve_left
      (dimDist_ne_zeroTuple_of_ne_bot hr0 hA hbot)
    obtain ⟨i, hi, W, rfl⟩ := mem_ravagnaniAnticodes_iff.mp hR
    exact Finset.mem_insert_of_mem (mem_nLatR_iff.mpr ⟨hcl, inZLatR_iff.mpr ⟨i,
      inZLatRAt_iff.mpr (dimDist_slotAnticode_of_ne_bot i hbot ▸
        ⟨mem_firstDeltaSet_iff.mpr hi.symm, fun j hji ↦ ravagnaniTupleAt_of_ne dims hji _⟩)⟩⟩)
  · intro hdd
    have hnR := (Finset.mem_insert.mp hdd).resolve_left
      (dimDist_ne_zeroTuple_of_ne_bot hr0 hA hbot)
    obtain ⟨U, rfl⟩ := mem_closureAnticodes_iff.mp hA
    obtain ⟨i, hiR⟩ := inZLatR_iff.mp (mem_nLatR_iff.mp hnR).2
    obtain ⟨hi, hall⟩ := inZLatRAt_iff.mp hiR; rw [dimDist_closureSubspace_of_ne_bot hbot] at hall
    rw [closureSubspace_of_dimDist_eq i hall, mem_ravagnaniAnticodes_iff]
    exact ⟨i, (mem_firstDeltaSet_iff.mp hi).symm, U i, rfl⟩

private lemma mem_anticodeFamily_iff_dimDist {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (P : RefinedKind) {A : TensorCode Fq dims}
    (hAcl : A ∈ closureAnticodes Fq dims) : A ∈ anticodeFamily Fq dims P.toAnticodeKind ↔
      dimDist A ∈ insert (zeroTuple r) (nLat dims P) := by
  cases P with
  | cl => rw [RefinedKind.toAnticodeKind_cl, anticodeFamily_cl, nLat_cl]
          exact ⟨fun _ ↦ mem_closureAnticodes_dimDist_mem hAcl, fun _ ↦ hAcl⟩
  | D => simpa using mem_delsarteAnticodes_iff_dimDist_mem (isTensorDims_iff.mp hdims).1 hAcl
  | R => simpa using mem_ravagnaniAnticodes_iff_dimDist_mem hdims hAcl

/-- For `a ∈ mathfrak{N}^P ∪ {o}`, the `P`-slice `mathcal{A}_a^P` coincides with
`mathcal{A}_a^{cl}`. -/
theorem refinedAnticodesOfDist_eq_cl {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) {P : RefinedKind} {a : ZTuple r}
    (ha : a ∈ insert (zeroTuple r) (nLat dims P)) :
    refinedAnticodesOfDist Fq dims P a = refinedAnticodesOfDist Fq dims .cl a := by
  ext A
  simp only [mem_refinedAnticodesOfDist_iff, RefinedKind.toAnticodeKind_cl, anticodeFamily_cl]
  exact ⟨fun ⟨hAP, h⟩ ↦ ⟨anticodeFamily_subset_closureAnticodes dims P hAP, h⟩,
    fun ⟨hAcl, h⟩ ↦ ⟨(mem_anticodeFamily_iff_dimDist hdims P hAcl).mpr (h ▸ ha), h⟩⟩

/-- Exact cardinality of the refined anticode slice $\mathcal{A}_{\mathfrak{a}}^{\mathrm{P}}$
for $\mathfrak{a} \in \mathfrak{N}^{\mathrm{P}}$. -/
theorem card_refinedAnticodesOfDist (Fq : Type*) [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (P : RefinedKind) {a : ZTuple r}
    (ha : a ∈ nLat dims P) :
    (refinedAnticodesOfDist Fq dims P a).card =
      ∏ i : Fin r, qBinom (Fintype.card Fq) (dims i) (a i).toNat := by
  classical
  have hr0 := hr0_of_dims hdims; have hcl := nLat_subset_nLatCl dims P ha
  let S := Fintype.piFinset fun i : Fin r ↦ Finset.univ.filter
    fun W : Submodule Fq (Fin (dims i) → Fq) ↦ Module.finrank Fq ↥W = (a i).toNat
  have hS_ne : ∀ U ∈ S, closureSubspace U ≠ ⊥ := fun U hU hbot ↦ by
    obtain ⟨i, hi⟩ := closureSubspace_eq_bot_iff.mp hbot
    have hUi := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hU i)).2
    have := (mem_nLatCl_iff.mp hcl i).1; rw [hi, finrank_bot] at hUi; omega
  have himg : refinedAnticodesOfDist Fq dims P a = S.image closureSubspace := by
    ext A; rw [mem_refinedAnticodesOfDist_iff, Finset.mem_image]; constructor
    · rintro ⟨hAP, hdim⟩
      obtain ⟨U, rfl⟩ := mem_closureAnticodes_iff.mp
        (anticodeFamily_subset_closureAnticodes dims P hAP)
      have hne : closureSubspace U ≠ ⊥ := fun hbot ↦
        nLatCl_ne_zeroTuple hr0 hcl (by rw [← hdim, hbot, dimDist_bot])
      refine ⟨U, Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have := congrFun ((dimDist_closureSubspace_of_ne_bot hne).symm.trans hdim) i
      have := nLatCl_nonneg hcl i; omega
    · rintro ⟨U, hU, rfl⟩
      have hdd : dimDist (closureSubspace U) = a := by
        rw [dimDist_closureSubspace_of_ne_bot (hS_ne U hU)]; funext i
        have := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hU i)).2
        have := nLatCl_nonneg hcl i; omega
      exact ⟨(mem_anticodeFamily_iff_dimDist hdims P (mem_closureAnticodes_iff.mpr ⟨U, rfl⟩)).mpr
        (hdd ▸ Finset.mem_insert_of_mem ha), hdd⟩
  rw [himg, Finset.card_image_of_injOn fun U hU _ _ heq ↦
      closureSubspace_inj_of_ne_bot (hS_ne U hU) heq, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Submodule.card_finrank_eq, Module.finrank_fin_fun]

/-- The `o`-slice of `mathcal{A}^P` consists solely of `⊥`. -/
theorem refinedAnticodesOfDist_zeroTuple {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (P : RefinedKind) :
    refinedAnticodesOfDist Fq dims P (zeroTuple r) = {⊥} := by
  ext A; rw [mem_refinedAnticodesOfDist_iff, Finset.mem_singleton]
  exact ⟨fun ⟨hAP, hdim⟩ ↦ by_contra fun hne ↦ dimDist_ne_zeroTuple_of_ne_bot (hr0_of_dims hdims)
      (anticodeFamily_subset_closureAnticodes dims P hAP) hne hdim,
    fun h ↦ h ▸ ⟨(bot_top_mem_anticodeFamily hdims P).1, dimDist_bot⟩⟩

private lemma anticodesOfDim_eq_biUnion_refinedAnticodesOfDist {Fq : Type*} [Field Fq]
    [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (P : RefinedKind)
    {a : ℕ} (ha : 1 ≤ a) : anticodesOfDim (anticodeFamily Fq dims P.toAnticodeKind) a =
      ((nLat dims P).filter (fun x ↦ tupleProd x = (a : ℤ))).biUnion
        (refinedAnticodesOfDist Fq dims P) := by
  ext A; simp only [mem_anticodesOfDim_iff, Finset.mem_biUnion, Finset.mem_filter,
    mem_refinedAnticodesOfDist_iff]; constructor
  · rintro ⟨hAP, hAdim⟩; have hAcl := anticodeFamily_subset_closureAnticodes dims P hAP
    have hprod : tupleProd (dimDist A) = (a : ℤ) := by
      rw [tupleProd_dimDist_of_mem_closureAnticodes hAcl, hAdim]
    exact ⟨dimDist A, ⟨(Finset.mem_insert.mp
      ((mem_anticodeFamily_iff_dimDist hdims P hAcl).mp hAP)).resolve_left fun h0 ↦ by
        rw [h0, tupleProd_zeroTuple (hr0_of_dims hdims)] at hprod; omega, hprod⟩, hAP, rfl⟩
  · rintro ⟨x, ⟨_, hxprod⟩, hAP, hdd⟩
    have hprod := tupleProd_dimDist_of_mem_closureAnticodes
      (anticodeFamily_subset_closureAnticodes dims P hAP)
    rw [hdd, hxprod] at hprod; exact ⟨hAP, by omega⟩

private lemma pairwiseDisjoint_refinedAnticodesOfDist {Fq : Type*} [Field Fq] [Fintype Fq]
    {r : ℕ} (dims : Fin r → ℕ) (P : RefinedKind) (S : Finset (ZTuple r)) :
    (S : Set (ZTuple r)).PairwiseDisjoint (refinedAnticodesOfDist Fq dims P) :=
  fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hx hy ↦ hne
    ((mem_refinedAnticodesOfDist_iff.mp hx).2.symm.trans (mem_refinedAnticodesOfDist_iff.mp hy).2)

/-- Level-sum recovery of binomial moments from refined binomial moments (`L1471`):
$B_a^{(\mathrm{P}, j)}(\mathcal{C}) = \sum_{\mathfrak{a} \in \mathfrak{N}^{\mathrm{P}},\,
\llbracket \mathfrak{a} \rrbracket = a} B_{\mathfrak{a}}^{(\mathrm{P}, j)}(\mathcal{C})$. -/
theorem binomMoment_eq_sum_refinedBinomMoment {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (P : RefinedKind) (C : TensorCode Fq dims)
    (j : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    binomMoment (anticodeFamily Fq dims P.toAnticodeKind) C j a =
      ∑ x ∈ (nLat dims P).filter (fun x ↦ tupleProd x = (a : ℤ)),
        refinedBinomMoment P C j x := by
  rw [binomMoment_def, anticodesOfDim_eq_biUnion_refinedAnticodesOfDist hdims P ha,
    Finset.sum_biUnion (pairwiseDisjoint_refinedAnticodesOfDist dims P _)]
  exact Finset.sum_congr rfl fun x _ ↦ (refinedBinomMoment_def P C j x).symm

/-- Level-sum recovery of weight distributions from refined weight distributions (`L1471`):
$W_a^{(\mathrm{P}, j)}(\mathcal{C}) = \sum_{\mathfrak{a} \in \mathfrak{N}^{\mathrm{P}},\,
\llbracket \mathfrak{a} \rrbracket = a} W_{\mathfrak{a}}^{(\mathrm{P}, j)}(\mathcal{C})$. -/
theorem weightDist_eq_sum_refinedWeightDist {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (P : RefinedKind) (C : TensorCode Fq dims)
    (j : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    weightDist (anticodeFamily Fq dims P.toAnticodeKind) C j a =
      ∑ x ∈ (nLat dims P).filter (fun x ↦ tupleProd x = (a : ℤ)),
        refinedWeightDist P C j x := by
  rw [weightDist_def, anticodesOfDim_eq_biUnion_refinedAnticodesOfDist hdims P ha,
    Finset.sum_biUnion (pairwiseDisjoint_refinedAnticodesOfDist dims P _)]
  exact Finset.sum_congr rfl fun x _ ↦ (refinedWeightDist_def P C j x).symm


/-! ### 2. Refined Closure Möbius Relations & Boundary Binomial Moments (`thm:BaWbcl`) -/

private lemma closureAnticodes_inf_closed {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} : ∀ A₁ ∈ closureAnticodes Fq dims, ∀ A₂ ∈ closureAnticodes Fq dims,
    A₁ ⊓ A₂ ∈ closureAnticodes Fq dims := fun _ h₁ _ h₂ ↦ by
  obtain ⟨U, rfl⟩ := mem_closureAnticodes_iff.mp h₁
  obtain ⟨V, rfl⟩ := mem_closureAnticodes_iff.mp h₂
  exact mem_closureAnticodes_iff.mpr ⟨fun i ↦ U i ⊓ V i, (closureSubspace_inf U V).symm⟩

/-- Vanishing of local weight distribution `W_{C,A}^{(j)}` when no `j`-dim subcode lies in
`C ⊓ A`. -/
theorem weightDistAt_eq_zero_of_forall_ne {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (fam : Finset (TensorCode Fq dims)) (C A : TensorCode Fq dims) (j : ℕ)
    (h : ∀ D : TensorCode Fq dims, D ≤ C ⊓ A → Module.finrank Fq ↥D = j → False) :
    weightDistAt fam C A j = 0 := by
  have hem : { D : TensorCode Fq dims | D ≤ C ⊓ A ∧ Module.finrank Fq ↥D = j ∧
      ∀ B' ∈ fam, D ≤ B' → B' ≤ A → B' = A } = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun D hD ↦ h D hD.1 hD.2.1
  rw [weightDistAt_def, hem, Set.ncard_empty, Nat.cast_zero]

private lemma weightDistAt_bot_eq_zero {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (fam : Finset (TensorCode Fq dims)) (C : TensorCode Fq dims) {j : ℕ} (hj : 1 ≤ j) :
    weightDistAt fam C ⊥ j = 0 := weightDistAt_eq_zero_of_forall_ne fam C ⊥ j fun D hDCA hDj ↦ by
  rw [le_bot_iff.mp (hDCA.trans inf_le_right), finrank_bot] at hDj; omega

private lemma dimDist_le_of_le {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} {A' A : TensorCode Fq dims} (hA'cl : A' ∈ closureAnticodes Fq dims)
    (hAcl : A ∈ closureAnticodes Fq dims) (hA'ne : A' ≠ ⊥) (hle : A' ≤ A) :
    dimDist A' ≤ dimDist A := by
  obtain ⟨V, rfl⟩ := mem_closureAnticodes_iff.mp hA'cl
  obtain ⟨U, rfl⟩ := mem_closureAnticodes_iff.mp hAcl
  have hAne : closureSubspace U ≠ ⊥ := fun hbot ↦ hA'ne (le_bot_iff.mp (hbot ▸ hle))
  rw [dimDist_closureSubspace_of_ne_bot hA'ne, dimDist_closureSubspace_of_ne_bot hAne]
  exact fun i ↦ Int.ofNat_le.mpr (Submodule.finrank_mono ((closureSubspace_le_iff hA'ne).mp hle i))

private lemma nLat_filter_le_zeroTuple_eq_empty {r : ℕ} (hr0 : 0 < r) (dims : Fin r → ℕ)
    (P : RefinedKind) : (nLat dims P).filter (· ≤ zeroTuple r) = ∅ :=
  Finset.filter_eq_empty_iff.mpr fun b hb hle ↦ by
    have := (mem_nLatCl_iff.mp (nLat_subset_nLatCl dims P hb) ⟨0, hr0⟩).1
    have h2 : b ⟨0, hr0⟩ ≤ 0 := by simpa [zeroTuple_apply] using hle ⟨0, hr0⟩
    omega

/-- Abstract fiber-counting expansion of `B_a^{(P,j)}(C)` in terms of `W_b^{(P,j)}(C)`. -/
theorem refinedBinomMoment_eq_sum_refinedWeightDist_of_fiber {Fq : Type*} [Field Fq]
    [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (hdims : IsTensorDims dims) (P : RefinedKind)
    (hInf : ∀ A₁ ∈ anticodeFamily Fq dims P.toAnticodeKind,
      ∀ A₂ ∈ anticodeFamily Fq dims P.toAnticodeKind,
        A₁ ⊓ A₂ ∈ anticodeFamily Fq dims P.toAnticodeKind)
    (hcard : ∀ {a b' : ZTuple r}, a ∈ nLat dims P → b' ∈ nLat dims P → b' ≤ a →
      ∀ A' ∈ refinedAnticodesOfDist Fq dims P b',
        ({ A : TensorCode Fq dims | A ∈ refinedAnticodesOfDist Fq dims P a ∧ A' ≤ A }).ncard =
          ∏ i : Fin r, qBinom (Fintype.card Fq) (dims i - (b' i).toNat) ((a i - b' i).toNat))
    (C : TensorCode Fq dims) {j : ℕ} (hj : 1 ≤ j) {a : ZTuple r}
    (ha : a ∈ insert (zeroTuple r) (nLat dims P)) :
    refinedBinomMoment P C j a = ∑ b' ∈ (nLat dims P).filter (· ≤ a), refinedWeightDist P C j b' *
      ∏ i : Fin r, (qBinom (Fintype.card Fq) (dims i - (b' i).toNat) ((a i - b' i).toNat) : ℚ) := by
  classical
  have hr0 := hr0_of_dims hdims
  rcases Finset.mem_insert.mp ha with rfl | haP
  · rw [refinedBinomMoment_def, refinedAnticodesOfDist_zeroTuple hdims P, Finset.sum_singleton,
      binomMomentAt_apply, inf_bot_eq, finrank_bot, qBinom_eq_zero_of_lt _ hj,
      nLat_filter_le_zeroTuple_eq_empty hr0 dims P, Finset.sum_empty]
  · let fam := anticodeFamily Fq dims P.toAnticodeKind; let S := refinedAnticodesOfDist Fq dims P a
    have hS_fam : ∀ A ∈ S, A ∈ fam := fun A hA ↦ (mem_refinedAnticodesOfDist_iff.mp hA).1
    have hsum_eq : ∀ A (hA : A ∈ S),
        binomMomentAt C A j = ∑ A' ∈ fam.filter (· ≤ A), weightDistAt fam C A' j := fun A hA ↦ by
      rw [binomMomentAt_eq_sum_weightDistAt hInf C (hS_fam A hA) j]
      exact Finset.sum_bij (fun Y _ ↦ Y.1)
        (fun Y hY ↦ Finset.mem_filter.mpr ⟨Y.2, (Finset.mem_Iic.mp hY : Y ≤ ⟨A, hS_fam A hA⟩)⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun Y hY ↦ ⟨⟨Y, (Finset.mem_filter.mp hY).1⟩,
          Finset.mem_Iic.mpr (Finset.mem_filter.mp hY).2, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [refinedBinomMoment_def, Finset.sum_congr rfl hsum_eq,
      Finset.sum_comm' (t' := fam) (s' := fun A' ↦ S.filter (A' ≤ ·)) fun _ _ ↦ by
        simp only [Finset.mem_filter]; tauto]
    let B := (nLat dims P).filter (· ≤ a)
    rw [← Finset.sum_subset (s₁ := B.biUnion (refinedAnticodesOfDist Fq dims P))
        (fun A' hA' ↦ (mem_refinedAnticodesOfDist_iff.mp
          (Finset.mem_biUnion.mp hA').choose_spec.2).1) fun A' hA'fam hA'not ↦ by
        by_cases hbot : A' = ⊥
        · rw [hbot, weightDistAt_bot_eq_zero fam C hj, Finset.sum_const_zero]
        · refine Finset.sum_eq_zero fun A hA ↦ False.elim <| hA'not <| Finset.mem_biUnion.mpr ?_
          have hA'cl := anticodeFamily_subset_closureAnticodes dims P hA'fam
          have hdd := (Finset.mem_insert.mp ((mem_anticodeFamily_iff_dimDist hdims P hA'cl).mp
            hA'fam)).resolve_left (dimDist_ne_zeroTuple_of_ne_bot hr0 hA'cl hbot)
          obtain ⟨hAS, hA'A⟩ := Finset.mem_filter.mp hA
          have hle := dimDist_le_of_le hA'cl
            (anticodeFamily_subset_closureAnticodes dims P (hS_fam A hAS)) hbot hA'A
          rw [(mem_refinedAnticodesOfDist_iff.mp hAS).2] at hle
          exact ⟨dimDist A', Finset.mem_filter.mpr ⟨hdd, hle⟩,
            mem_refinedAnticodesOfDist_iff.mpr ⟨hA'fam, rfl⟩⟩,
      Finset.sum_biUnion (pairwiseDisjoint_refinedAnticodesOfDist dims P B)]
    refine Finset.sum_congr rfl fun b' hb' ↦ ?_; rcases Finset.mem_filter.mp hb' with ⟨hb'P, hb'a⟩
    rw [Finset.sum_congr rfl fun A' hA' ↦ by
        have hnc : (S.filter (A' ≤ ·)).card =
            ({ A : TensorCode Fq dims | A ∈ S ∧ A' ≤ A }).ncard := by
          rw [← Set.ncard_coe_finset]; congr 1; ext A; simp
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm, hnc, hcard haP hb'P hb'a A' hA',
          cast_prod_qBinom],
      ← Finset.sum_mul, refinedWeightDist_def]

/-- Exact interval cardinality above `A' ∈ mathfrak{A}_{b'}^{cl}` inside `mathfrak{A}_a^{cl}`. -/
theorem card_refinedAnticodesOfDist_cl_filter_le {Fq : Type*} [Field Fq] [Fintype Fq]
    {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims)
    {a b' : ZTuple r} (hb' : b' ∈ nLatCl dims) (hb'a : b' ≤ a) {A' : TensorCode Fq dims}
    (hA' : A' ∈ refinedAnticodesOfDist Fq dims .cl b') :
    ({ A : TensorCode Fq dims | A ∈ refinedAnticodesOfDist Fq dims .cl a ∧ A' ≤ A }).ncard =
      ∏ i : Fin r, qBinom (Fintype.card Fq) (dims i - (b' i).toNat) ((a i - b' i).toNat) := by
  classical
  have hnc : ({ A : TensorCode Fq dims |
      A ∈ refinedAnticodesOfDist Fq dims .cl a ∧ A' ≤ A }).ncard =
      ((refinedAnticodesOfDist Fq dims .cl a).filter (A' ≤ ·)).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext A; simp
  rw [hnc]
  obtain ⟨hA'cl, hA'dim⟩ := mem_refinedAnticodesOfDist_iff.mp hA'
  obtain ⟨V, rfl⟩ := mem_closureAnticodes_iff.mp (by simpa using hA'cl)
  have hV_ne : closureSubspace V ≠ ⊥ := fun hbot ↦
    nLatCl_ne_zeroTuple (hr0_of_dims hdims) hb' (by rw [← hA'dim, hbot, dimDist_bot])
  have hVdim : ∀ i : Fin r, Module.finrank Fq ↥(V i) = (b' i).toNat := fun i ↦ by
    have := congrFun ((dimDist_closureSubspace_of_ne_bot hV_ne).symm.trans hA'dim) i
    have := nLatCl_nonneg hb' i; omega
  have hsub : ∀ i : Fin r, ((b' i).toNat : ℤ) + ((a i - b' i).toNat : ℤ) = a i := fun i ↦ by
    rw [Int.toNat_of_nonneg (nLatCl_nonneg hb' i), Int.toNat_of_nonneg (sub_nonneg.mpr (hb'a i))]
    ring
  let T := Fintype.piFinset fun i : Fin r ↦ Finset.univ.filter fun W : Submodule Fq
    (Fin (dims i) → Fq) ↦ V i ≤ W ∧ W ≤ ⊤ ∧ Module.finrank Fq ↥W =
      Module.finrank Fq ↥(V i) + (a i - b' i).toNat
  have hT_ne : ∀ U ∈ T, closureSubspace U ≠ ⊥ := fun U hU hbot ↦ by
    obtain ⟨i, hi⟩ := closureSubspace_eq_bot_iff.mp hbot
    have hUi := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hU i)).2.2.2
    have := (mem_nLatCl_iff.mp hb' i).1; rw [hi, finrank_bot, hVdim i] at hUi; omega
  have himg : (refinedAnticodesOfDist Fq dims .cl a).filter (closureSubspace V ≤ ·) =
      T.image closureSubspace := by
    ext A; rw [Finset.mem_filter, mem_refinedAnticodesOfDist_iff, Finset.mem_image,
      RefinedKind.toAnticodeKind_cl, anticodeFamily_cl]; constructor
    · rintro ⟨⟨hAcl, hAdim⟩, hVA⟩; obtain ⟨U, rfl⟩ := mem_closureAnticodes_iff.mp hAcl
      have hU_ne : closureSubspace U ≠ ⊥ := fun hbot ↦ hV_ne (le_bot_iff.mp (hbot ▸ hVA))
      refine ⟨U, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (closureSubspace_le_iff hV_ne).mp hVA i, le_top, ?_⟩, rfl⟩
      have hi := congrFun ((dimDist_closureSubspace_of_ne_bot hU_ne).symm.trans hAdim) i
      zify; rw [hVdim i, hsub i, hi]
    · rintro ⟨U, hU, rfl⟩
      refine ⟨⟨mem_closureAnticodes_iff.mpr ⟨U, rfl⟩, ?_⟩, (closureSubspace_le_iff hV_ne).mpr
        fun i ↦ (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hU i)).2.1⟩
      rw [dimDist_closureSubspace_of_ne_bot (hT_ne U hU)]; funext i
      have hUi := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hU i)).2.2.2
      rw [hVdim i] at hUi; rw [← hsub i]; exact_mod_cast hUi
  rw [himg, Finset.card_image_of_injOn fun U hU _ _ heq ↦
      closureSubspace_inj_of_ne_bot (hT_ne U hU) heq, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Submodule.card_le_and_le_and_finrank_eq (le_top : V i ≤ ⊤) (a i - b' i).toNat,
      finrank_top, Module.finrank_fin_fun, hVdim i]

/-- First refined closure Möbius relation (`thm:BaWbcl`(1)): for $\mathfrak{a} \in
\mathfrak{N}^{\mathrm{cl}} \cup \{\mathfrak{o}\}$ and $j \ge 1$,
$B_{\mathfrak{a}}^{(\mathrm{cl}, j)}(\mathcal{C}) = \sum_{\mathfrak{b} \in
\mathfrak{N}^{\mathrm{cl}},\, \mathfrak{b} \le \mathfrak{a}}
W_{\mathfrak{b}}^{(\mathrm{cl}, j)}(\mathcal{C}) \prod_{i=1}^r
\begin{bmatrix} n_i - \mathfrak{b}_i \\ \mathfrak{a}_i - \mathfrak{b}_i \end{bmatrix}_q$. -/
theorem refinedBinomMoment_cl_eq_sum_refinedWeightDist {Fq : Type*} [Field Fq] [Fintype Fq]
    {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims)
    {j : ℕ} (hj : 1 ≤ j) {a : ZTuple r} (ha : a ∈ insert (zeroTuple r) (nLatCl dims)) :
    refinedBinomMoment .cl C j a =
      ∑ b' ∈ (nLatCl dims).filter (· ≤ a),
        refinedWeightDist .cl C j b' *
          ∏ i : Fin r,
            (qBinom (Fintype.card Fq) (dims i - (b' i).toNat) ((a i - b' i).toNat) : ℚ) := by
  classical
  have hcl : ∀ A₁ ∈ anticodeFamily Fq dims RefinedKind.cl.toAnticodeKind,
      ∀ A₂ ∈ anticodeFamily Fq dims RefinedKind.cl.toAnticodeKind,
        A₁ ⊓ A₂ ∈ anticodeFamily Fq dims RefinedKind.cl.toAnticodeKind := by
    simpa [RefinedKind.toAnticodeKind_cl, anticodeFamily_cl] using closureAnticodes_inf_closed
  simpa [nLat_cl] using refinedBinomMoment_eq_sum_refinedWeightDist_of_fiber hdims .cl hcl
    (fun _ hb' hba A' hA' ↦ card_refinedAnticodesOfDist_cl_filter_le hdims
      (nLat_cl dims ▸ hb') hba hA') C hj (nLat_cl dims ▸ ha)

private lemma qBinom_cl_inv_int {q : ℚ} (hq : 1 < q) {N : ℕ} {b' b : ℤ}
    (hb'0 : 0 ≤ b') (hb'b : b' ≤ b) (hbN : b ≤ (N : ℤ)) :
    (∑ x ∈ Finset.Icc b' b, (qBinom q (N - b'.toNat) (x - b').toNat : ℚ) *
        ((-1 : ℚ) ^ (b - x).toNat * q ^ ((b - x).toNat.choose 2) *
          qBinom q (N - x.toNat) (b - x).toNat)) = if b' = b then 1 else 0 := by
  let B' := b'.toNat; let B := b.toNat; let m := B - B'
  have hBN : B ≤ N := by zify; rw [Int.toNat_of_nonneg (hb'0.trans hb'b)]; exact hbN
  have hsum : (∑ x ∈ Finset.Icc b' b, (qBinom q (N - B') (x - b').toNat : ℚ) *
        ((-1 : ℚ) ^ (b - x).toNat * q ^ ((b - x).toNat.choose 2) *
          qBinom q (N - x.toNat) (b - x).toNat)) =
      qBinom q (N - B') m * ∑ s ∈ Finset.range (m + 1), qBinom q m s *
        (-1 : ℚ) ^ s * q ^ (s.choose 2) * (1 : ℚ) ^ (m - s) * (1 : ℚ) ^ s := by
    rw [Finset.mul_sum]; refine Finset.sum_bij (fun x _ ↦ (b - x).toNat)
      (fun x hx ↦ Finset.mem_range.mpr (by rcases Finset.mem_Icc.mp hx with ⟨_, _⟩; omega))
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by
        rcases Finset.mem_Icc.mp hx₁ with ⟨_, _⟩; rcases Finset.mem_Icc.mp hx₂ with ⟨_, _⟩; omega)
      (fun s hs ↦ ⟨b - (s : ℤ), Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hs; omega,
        by omega⟩, by omega⟩) fun x hx ↦ by
      rcases Finset.mem_Icc.mp hx with ⟨_, _⟩; set s := (b - x).toNat
      have hxN : x.toNat = B - s := by omega
      have h1 := qBinom_symm q (by omega : m - s ≤ N - B')
      have h2 := qBinom_symm q (by omega : s ≤ N - x.toNat)
      have h3 := qBinom_rat_mul_qBinom hq (by omega : N - B ≤ N - B + s)
        (by omega : N - B + s ≤ N - B')
      have h4 := qBinom_symm q (by omega : m ≤ N - B')
      rw [show N - B' - (m - s) = N - (B - s) by omega] at h1
      rw [show N - x.toNat - s = N - B by omega, hxN] at h2
      rw [show N - B' - (N - B) = m by omega, show N - B + s - (N - B) = s by omega,
        show N - B + s = N - (B - s) by omega] at h3
      rw [show N - B' - m = N - B by omega] at h4
      rw [show (x - b').toNat = m - s by omega, hxN, one_pow, one_pow, mul_one, mul_one,
        ← h1, ← h2, ← h4]
      linear_combination (-1 : ℚ) ^ s * q ^ (s.choose 2) * h3
  rw [hsum, sum_qBinom_neg_one_pow_mul q 1 1 m]; rcases eq_or_ne b' b with rfl | hne
  · simp [m, B', B]
  · rw [ite_eq_right hne, Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 0 < m))
      (by simp), mul_zero]

/-- Second refined closure Möbius relation (`thm:BaWbcl`(2)): for $\mathfrak{b} \in
\mathfrak{N}^{\mathrm{cl}} \cup \{\mathfrak{o}\}$ and $j \ge 1$,
$W_{\mathfrak{b}}^{(\mathrm{cl}, j)}(\mathcal{C}) = \sum_{\mathfrak{a} \in
\mathfrak{N}^{\mathrm{cl}},\, \mathfrak{a} \le \mathfrak{b}}
B_{\mathfrak{a}}^{(\mathrm{cl}, j)}(\mathcal{C}) \prod_{i=1}^r (-1)^{\mathfrak{b}_i -
\mathfrak{a}_i} q^{\binom{\mathfrak{b}_i - \mathfrak{a}_i}{2}}
\begin{bmatrix} n_i - \mathfrak{a}_i \\ \mathfrak{b}_i - \mathfrak{a}_i \end{bmatrix}_q$. -/
theorem refinedWeightDist_cl_eq_sum_refinedBinomMoment {Fq : Type*} [Field Fq] [Fintype Fq]
    {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims)
    {j : ℕ} (hj : 1 ≤ j) {b : ZTuple r} (hb : b ∈ insert (zeroTuple r) (nLatCl dims)) :
    refinedWeightDist .cl C j b =
      ∑ a' ∈ (nLatCl dims).filter (· ≤ b),
        refinedBinomMoment .cl C j a' *
          ∏ i : Fin r,
            ((-1 : ℚ) ^ ((b i - a' i).toNat) *
              (Fintype.card Fq : ℚ) ^ (((b i - a' i).toNat).choose 2) *
              (qBinom (Fintype.card Fq) (dims i - (a' i).toNat) ((b i - a' i).toNat) : ℚ)) := by
  classical
  have hr0 := hr0_of_dims hdims; have hq1 := one_lt_card_rat Fq
  rcases Finset.mem_insert.mp hb with rfl | hbCl
  · rw [refinedWeightDist_def, refinedAnticodesOfDist_zeroTuple hdims .cl, Finset.sum_singleton,
      RefinedKind.toAnticodeKind_cl, anticodeFamily_cl, weightDistAt_bot_eq_zero _ C hj,
      ← nLat_cl dims, nLat_filter_le_zeroTuple_eq_empty hr0 dims .cl, Finset.sum_empty]
  · symm
    let K (i : Fin r) (x y : ℤ) : ℚ := (-1 : ℚ) ^ ((y - x).toNat) *
      (Fintype.card Fq : ℚ) ^ (((y - x).toNat).choose 2) *
      (qBinom (Fintype.card Fq) (dims i - x.toNat) ((y - x).toNat) : ℚ)
    have hsubst : (∑ a' ∈ (nLatCl dims).filter (· ≤ b), refinedBinomMoment .cl C j a' *
          ∏ i : Fin r, K i (a' i) (b i)) =
        ∑ a' ∈ (nLatCl dims).filter (· ≤ b), ∑ b' ∈ (nLatCl dims).filter (· ≤ a'),
          refinedWeightDist .cl C j b' * ∏ i : Fin r,
            ((qBinom (Fintype.card Fq) (dims i - (b' i).toNat) ((a' i - b' i).toNat) : ℚ) *
              K i (a' i) (b i)) := Finset.sum_congr rfl fun a' ha' ↦ by
      rw [refinedBinomMoment_cl_eq_sum_refinedWeightDist hdims C hj
        (Finset.mem_insert_of_mem (Finset.mem_filter.mp ha').1), Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_assoc, ← Finset.prod_mul_distrib]
    rw [hsubst, Finset.sum_comm' (t' := (nLatCl dims).filter (· ≤ b))
      (s' := fun b' ↦ Fintype.piFinset fun i : Fin r ↦ Finset.Icc (b' i) (b i)) fun a' b' ↦ by
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, mem_nLatCl_iff]
        exact ⟨fun ⟨⟨_, ha'b⟩, ⟨hb'cl, hb'a'⟩⟩ ↦ ⟨fun i ↦ ⟨hb'a' i, ha'b i⟩,
            ⟨hb'cl, fun i ↦ (hb'a' i).trans (ha'b i)⟩⟩,
          fun ⟨hIcc, ⟨hb'cl, _⟩⟩ ↦ ⟨⟨fun i ↦ ⟨(hb'cl i).1.trans (hIcc i).1,
            (hIcc i).2.trans (mem_nLatCl_iff.mp hbCl i).2⟩, fun i ↦ (hIcc i).2⟩,
            ⟨hb'cl, fun i ↦ (hIcc i).1⟩⟩⟩, Finset.sum_eq_single b]
    · have hself : (Fintype.piFinset fun i : Fin r ↦ Finset.Icc (b i) (b i)) = {b} := by
        ext x; simp only [Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_singleton]
        exact ⟨fun h ↦ funext fun i ↦ le_antisymm (h i).2 (h i).1, fun h i ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩
      rw [hself, Finset.sum_singleton]; simp [K]
    · intro b' hb' hne; rcases Finset.mem_filter.mp hb' with ⟨hb'cl, hb'b⟩; rw [← Finset.mul_sum]
      obtain ⟨i₀, hi₀⟩ := not_forall.mp fun h ↦ hne (funext h)
      have hinv := qBinom_cl_inv_int hq1 (nLatCl_nonneg hb'cl i₀) (hb'b i₀)
        (mem_nLatCl_iff.mp hbCl i₀).2
      rw [ite_eq_right hi₀, ← Finset.prod_univ_sum (t := fun i : Fin r ↦ Finset.Icc (b' i) (b i))
        (f := fun i x ↦ (qBinom (Fintype.card Fq) (dims i - (b' i).toNat)
          ((x - b' i).toNat) : ℚ) * K i x (b i))] at *
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simpa [K] using hinv), mul_zero]
    · intro hnot; simp [hbCl] at hnot


end Papers.arxiv_2212_06249
