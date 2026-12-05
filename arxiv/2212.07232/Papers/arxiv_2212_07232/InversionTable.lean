module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, Alan D. Sokal, "Classical
   continued fractions for some multivariate polynomials generalizing the Genocchi and median
   Genocchi numbers", arXiv:2212.07232, https://arxiv.org/abs/2212.07232, DOI:
   https://doi.org/10.1016/j.aam.2024.102756. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2212_07232.DPerm

/-!
# Order-Statistic Indexing, Inversion-Table Bijections, and Parity-Gluing Equivalences

This module formalizes the order-statistic indexing, position-based and value-based inversion-table
bijections, and even/odd subword gluing equivalences used in Sections 6.3, 6.5, 7.2, and 7.3 of Deb
and Sokal (`arXiv:2212.07232v1`) under standard Lean axioms.

## Main declarations and source correspondence
* **Order statistics (`§6.3` L8067--8072, `§7.2--7.3` L10349--10395, L11388--11435)**:
  `rankInFinset`, `coRankInFinset`, `orderEmbOfFin_mem`, `rankInFinset_orderEmbOfFin`,
  `orderEmbOfFin_rankInFinset`, `coRankInFinset_orderEmbOfFin_rev`,
  `orderEmbOfFin_rev_coRankInFinset`, `card_erase_orderEmbOfFin`, `rankInFinset_insert_of_lt`, and
  `rankInFinset_insert_self_of_forall_lt`.
* **Inversion tables (`§6.3` L8055--8091, `§6.5` L9850--9907)**: `FinsetListing`,
  `listingEquivEquivFinset`, `listingEquivPerm`, `lrInvTable`, `LRInvTable`,
  `listingEquivLRInvTable`, `rlInvTable`, `RLInvTable`, `listingEquivRLInvTable`,
  `le_rankInFinset_add_lrInvTable`, `rankInFinset_le_add_rlInvTable`, `valLRInvTable`,
  `valRLInvTable`, `listingEquivValLRInvTable`, and `listingEquivValRLInvTable`.
* **Parity-partition gluing (`§6.3` L8034--8054, `§6.5` L9881--9907)**: `halfIdx`,
  `card_compl_eq_of_card_eq`, `card_filter_true_of_sum_ite_eq_zero`, `evenOddListingEquivPerm`,
  `evenOddInvTableEquivPerm`, `evenOddValInvTableEquivPerm`, `valRLInvTable_evenIdx_eq`, and
  `valLRInvTable_oddIdx_eq`.

## Formalization Notes
None.
-/

universe u
namespace Papers.arxiv_2212_07232
open Equiv
public section

/-! ### Order-statistic indexing and removal on finite linearly ordered sets (§6.3, §7.2--7.3) -/
section OrderStatistics
variable {α : Type u} [LinearOrder α]

/-- Zero-based left-to-right rank `#{y ∈ S : y < x}` of `x` relative to a finite set `S`. -/
def rankInFinset (S : Finset α) (x : α) : ℕ := (S.filter (· < x)).card
theorem rankInFinset_def (S : Finset α) (x : α) :
    rankInFinset S x = (S.filter (· < x)).card := by rfl

/-- Co-rank `#{y ∈ S : x < y}` counting elements of `S` strictly greater than `x`. -/
def coRankInFinset (S : Finset α) (x : α) : ℕ := (S.filter (x < ·)).card
theorem coRankInFinset_def (S : Finset α) (x : α) :
    coRankInFinset S x = (S.filter (x < ·)).card := by rfl

/-- For `x ∈ S`, `S` partitions into elements `< x`, `{x}`, and elements `> x`. -/
theorem rankInFinset_add_one_add_coRankInFinset {S : Finset α} {x : α} (hx : x ∈ S) :
    rankInFinset S x + 1 + coRankInFinset S x = S.card := by
  have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := (· ≤ x))
  have hle : S.filter (· ≤ x) = insert x (S.filter (· < x)) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hy, h⟩ ↦ (lt_or_eq_of_le h).elim (fun hlt ↦ .inr ⟨hy, hlt⟩) .inl,
      fun h ↦ h.elim (fun heq ↦ ⟨heq ▸ hx, heq.le⟩) fun ⟨hy, hlt⟩ ↦ ⟨hy, hlt.le⟩⟩
  have hgt : S.filter (fun y ↦ ¬ y ≤ x) = S.filter (x < ·) := by ext y; simp [not_le]
  rw [hle, Finset.card_insert_of_notMem (by simp), hgt] at hpart
  rw [rankInFinset_def, coRankInFinset_def]; omega

/-- The zero-based rank of any `x ∈ S` is strictly less than `S.card`. -/
theorem rankInFinset_lt_card {S : Finset α} {x : α} (hx : x ∈ S) : rankInFinset S x < S.card := by
  have h := rankInFinset_add_one_add_coRankInFinset hx; omega

/-- The co-rank of any `x ∈ S` is strictly less than `S.card`. -/
theorem coRankInFinset_lt_card {S : Finset α} {x : α} (hx : x ∈ S) : coRankInFinset S x < S.card :=
  by have h := rankInFinset_add_one_add_coRankInFinset hx; omega

/-- Membership of `(S.orderEmbOfFin hS) m` in `S`. -/
theorem orderEmbOfFin_mem {S : Finset α} {k : ℕ} (hS : S.card = k) (m : Fin k) :
    S.orderEmbOfFin hS m ∈ S := S.orderEmbOfFin_mem hS m

/-- The `m`-th element `(S.orderEmbOfFin hS) m` in increasing order has zero-based rank `m.val`. -/
@[simp] theorem rankInFinset_orderEmbOfFin {S : Finset α} {k : ℕ} (hS : S.card = k) (m : Fin k) :
    rankInFinset S (S.orderEmbOfFin hS m) = m.val := by
  have hmap := congrArg (fun T : Finset α ↦ (T.filter (· < S.orderEmbOfFin hS m)).card)
    (S.map_orderEmbOfFin_univ hS).symm
  rw [rankInFinset_def, hmap, Finset.filter_map, Finset.card_map, ← Fin.card_Iio m]
  apply congrArg Finset.card; ext i; simp [(S.orderEmbOfFin hS).lt_iff_lt]

/-- Evaluating `S.orderEmbOfFin hS` at the zero-based rank of `x ∈ S` recovers `x`. -/
@[simp] theorem orderEmbOfFin_rankInFinset {S : Finset α} {k : ℕ} (hS : S.card = k) {x : α}
    (hx : x ∈ S) (hlt : rankInFinset S x < k := Nat.lt_of_lt_of_eq (rankInFinset_lt_card hx) hS) :
    S.orderEmbOfFin hS ⟨rankInFinset S x, hlt⟩ = x := by
  obtain ⟨m, rfl⟩ : x ∈ Set.range (S.orderEmbOfFin hS) := (Finset.range_orderEmbOfFin S hS) ▸ hx
  exact congrArg (S.orderEmbOfFin hS) (Fin.ext (rankInFinset_orderEmbOfFin hS m))

/-- The `(m + 1)`-th largest element `(S.orderEmbOfFin hS) m.rev` of `S` has co-rank `m.val`. -/
@[simp] theorem coRankInFinset_orderEmbOfFin_rev {S : Finset α} {k : ℕ} (hS : S.card = k)
    (m : Fin k) : coRankInFinset S (S.orderEmbOfFin hS m.rev) = m.val := by
  have h := rankInFinset_add_one_add_coRankInFinset (S.orderEmbOfFin_mem hS m.rev)
  rw [rankInFinset_orderEmbOfFin hS m.rev, Fin.val_rev, hS] at h; omega

/-- Evaluating `S.orderEmbOfFin hS` at the reversed co-rank of `x ∈ S` recovers `x`. -/
@[simp] theorem orderEmbOfFin_rev_coRankInFinset {S : Finset α} {k : ℕ} (hS : S.card = k) {x : α}
    (hx : x ∈ S) (hlt : coRankInFinset S x < k := (coRankInFinset_lt_card hx).trans_eq hS) :
    S.orderEmbOfFin hS (⟨coRankInFinset S x, hlt⟩ : Fin k).rev = x := by
  have h := (rankInFinset_add_one_add_coRankInFinset hx).trans hS
  convert orderEmbOfFin_rankInFinset hS hx ((rankInFinset_lt_card hx).trans_eq hS) using 2
  ext; simp only [Fin.val_rev]; omega

/-- Erasing `(S.orderEmbOfFin hS) m` from `S` (`S.card = k + 1`) leaves cardinality `k`. -/
theorem card_erase_orderEmbOfFin {S : Finset α} {k : ℕ} (hS : S.card = k + 1)
    (m : Fin (k + 1)) : (S.erase (S.orderEmbOfFin hS m)).card = k := by
  rw [Finset.card_erase_of_mem (S.orderEmbOfFin_mem hS m), hS, Nat.add_sub_cancel]

/-- Inserting an element `a` strictly above `x` leaves `rankInFinset S x` unchanged. -/
theorem rankInFinset_insert_of_lt (S : Finset α) {x a : α} (hxa : x < a) :
    rankInFinset (insert a S) x = rankInFinset S x := by
  rw [rankInFinset_def, rankInFinset_def, Finset.filter_insert]; simp [not_lt_of_gt hxa]

/-- Inserting an element `a` strictly greater than every element of `S` gives `a` rank `S.card`. -/
theorem rankInFinset_insert_self_of_forall_lt {S : Finset α} {a : α} (ha : ∀ y ∈ S, y < a) :
    rankInFinset (insert a S) a = S.card := by
  rw [rankInFinset_def, Finset.filter_insert,
    ite_eq_right_iff.mpr fun h ↦ (lt_irrefl a h).elim, Finset.filter_eq_self.mpr ha]

end OrderStatistics

/-! ### Listings of finite sets and position-based LR / RL inversion tables (§6.3) -/
section InversionTables
variable {α : Type u} [LinearOrder α]

/-- Carrier of length-`k` injective listings of a finite set `S : Finset α`. -/
abbrev FinsetListing (S : Finset α) (k : ℕ) : Type u :=
  {x : Fin k → α // Function.Injective x ∧ ∀ j, x j ∈ S}

/-- An injective map `x : Fin k → α` into a set `S` of cardinality `k` has image equal to `S`. -/
theorem image_univ_eq_of_injective_of_card_eq {S : Finset α} {k : ℕ} (hS : S.card = k)
    {x : Fin k → α} (hinj : Function.Injective x) (hmem : ∀ j, x j ∈ S) :
    Finset.univ.image x = S := by
  refine Finset.eq_of_subset_of_card_le (fun a ha ↦ ?_) ?_
  · rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩; exact hmem j
  · rw [hS, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Canonical equivalence between listings of `S` (`S.card = k`) and bijections `Fin k ≃ S`. -/
noncomputable def listingEquivEquivFinset {S : Finset α} {k : ℕ} (hS : S.card = k) :
    FinsetListing S k ≃ (Fin k ≃ S) where
  toFun x := Equiv.ofBijective (fun j ↦ ⟨x.1 j, x.2.2 j⟩)
    ⟨fun _ _ hij ↦ x.2.1 (congrArg Subtype.val hij), fun ⟨a, ha⟩ ↦ by
      have himg := Finset.ext_iff.mp (image_univ_eq_of_injective_of_card_eq hS x.2.1 x.2.2) a
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (himg.mpr ha); exact ⟨j, rfl⟩⟩
  invFun e := ⟨fun j ↦ (e j).1, fun _ _ hij ↦ e.injective (Subtype.ext hij), fun j ↦ (e j).2⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ rfl)
  right_inv _ := Equiv.ext fun _ ↦ Subtype.ext rfl

@[simp] theorem coe_listingEquivEquivFinset_apply {S : Finset α} {k : ℕ} (hS : S.card = k)
    (x : FinsetListing S k) (j : Fin k) : ((listingEquivEquivFinset hS x j) : α) = x.1 j := by rfl
@[simp] theorem listingEquivEquivFinset_symm_apply {S : Finset α} {k : ℕ} (hS : S.card = k)
    (e : Fin k ≃ S) (j : Fin k) : ((listingEquivEquivFinset hS).symm e).1 j = (e j).1 := by rfl

/-- Canonical equivalence between listings of `S` (`S.card = k`) and `Equiv.Perm (Fin k)`. -/
noncomputable def listingEquivPerm {S : Finset α} {k : ℕ} (hS : S.card = k) :
    FinsetListing S k ≃ Perm (Fin k) where
  toFun x := (listingEquivEquivFinset hS x).trans (S.orderIsoOfFin hS).toEquiv.symm
  invFun π := (listingEquivEquivFinset hS).symm (π.trans (S.orderIsoOfFin hS).toEquiv)
  left_inv x := by ext j; simp
  right_inv π := by ext j; simp

@[simp] theorem orderEmbOfFin_listingEquivPerm_apply {S : Finset α} {k : ℕ} (hS : S.card = k)
    (x : FinsetListing S k) (j : Fin k) : S.orderEmbOfFin hS (listingEquivPerm hS x j) = x.1 j := by
  rw [← Finset.coe_orderIsoOfFin_apply]
  exact congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply _)
@[simp] theorem val_listingEquivPerm_apply {S : Finset α} {k : ℕ} (hS : S.card = k)
    (x : FinsetListing S k) (j : Fin k) :
    (listingEquivPerm hS x j).val = rankInFinset S (x.1 j) := by
  rw [← orderEmbOfFin_listingEquivPerm_apply hS x j, rankInFinset_orderEmbOfFin]
@[simp] theorem listingEquivPerm_symm_apply {S : Finset α} {k : ℕ} (hS : S.card = k)
    (π : Perm (Fin k)) (j : Fin k) :
    ((listingEquivPerm hS).symm π).1 j = S.orderEmbOfFin hS (π j) := by rfl

/-- Position-based left-to-right inversion table `p_j = #{i < j : x_j < x_i}` of `x : Fin k → α`. -/
def lrInvTable {k : ℕ} (x : Fin k → α) (j : Fin k) : ℕ :=
  (Finset.univ.filter fun i : Fin k ↦ i < j ∧ x j < x i).card
theorem lrInvTable_def {k : ℕ} (x : Fin k → α) (j : Fin k) :
    lrInvTable x j = (Finset.univ.filter fun i : Fin k ↦ i < j ∧ x j < x i).card := by rfl

/-- The `j`-th entry of a left-to-right inversion table satisfies `lrInvTable x j < j.val + 1`. -/
theorem lrInvTable_lt {k : ℕ} (x : Fin k → α) (j : Fin k) : lrInvTable x j < j.val + 1 := by
  have hle : lrInvTable x j ≤ (Finset.Iio j).card :=
    Finset.card_le_card fun i hi ↦ Finset.mem_Iio.mpr (Finset.mem_filter.mp hi).2.1
  rw [Fin.card_Iio] at hle; omega

/-- Carrier `∀ j : Fin k, Fin (j.val + 1)` of left-to-right inversion tables of length `k`. -/
abbrev LRInvTable (k : ℕ) : Type := ∀ j : Fin k, Fin (j.val + 1)

private theorem lrInvTable_castSucc {k : ℕ} (x : Fin (k + 1) → α) (j : Fin k) :
    lrInvTable x j.castSucc = lrInvTable (fun i : Fin k ↦ x i.castSucc) j := by
  rw [lrInvTable_def, lrInvTable_def]; conv_rhs => rw [← Finset.card_map Fin.castSuccEmb]
  apply congrArg Finset.card; ext i
  refine Fin.lastCases ?_ (fun m ↦ ?_) i <;> simp [not_lt_of_ge (Fin.le_last _)]
private theorem lrInvTable_last_eq_coRankInFinset {S : Finset α} {k : ℕ} (hS : S.card = k + 1)
    (x : FinsetListing S (k + 1)) :
    lrInvTable x.1 (Fin.last k) = coRankInFinset S (x.1 (Fin.last k)) := by
  have hc := congrArg (fun T : Finset α ↦ (T.filter (x.1 (Fin.last k) < ·)).card)
    (image_univ_eq_of_injective_of_card_eq hS x.2.1 x.2.2).symm
  rw [coRankInFinset_def, hc, Finset.filter_image, Finset.card_image_of_injective _ x.2.1,
    lrInvTable_def]
  apply congrArg Finset.card; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun h ↦ ⟨(Fin.le_last i).lt_of_ne fun e ↦ h.ne' (congrArg x.1 e), h⟩⟩
private def finsetListingSnoc {S : Finset α} {k : ℕ} {a : α} (ha : a ∈ S)
    (r : FinsetListing (S.erase a) k) : FinsetListing S (k + 1) :=
  ⟨@Fin.snoc k (fun _ ↦ α) r.1 a, Fin.lastCases (Fin.lastCases (fun _ ↦ rfl) fun j h ↦
      absurd (by simpa using h.symm) (Finset.ne_of_mem_erase (r.2.2 j))) fun i ↦
    Fin.lastCases (fun h ↦ absurd (by simpa using h) (Finset.ne_of_mem_erase (r.2.2 i)))
      fun j h ↦ congrArg Fin.castSucc (r.2.1 (by simpa using h)),
    Fin.lastCases (by simpa using ha) fun j ↦ by simpa using Finset.mem_of_mem_erase (r.2.2 j)⟩
private def lrReconstructAux :
    ∀ (k : ℕ) (S : Finset α), S.card = k → LRInvTable k → FinsetListing S k
  | 0, _, _, _ => ⟨fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  | k + 1, S, hS, p => finsetListingSnoc (S.orderEmbOfFin_mem hS (p (Fin.last k)).rev)
      (lrReconstructAux k _ (card_erase_orderEmbOfFin hS _) (fun j ↦ p j.castSucc))
private theorem lrReconstructAux_congr {k : ℕ} {S₁ S₂ : Finset α} (h₁ : S₁.card = k)
    (h₂ : S₂.card = k) (hS : S₁ = S₂) {p₁ p₂ : LRInvTable k} (hp : p₁ = p₂) :
    (lrReconstructAux k S₁ h₁ p₁).1 = (lrReconstructAux k S₂ h₂ p₂).1 := by subst hS hp; rfl

/-- Right-to-left reconstruction bijection between listings of `S` (`S.card = k`) and
left-to-right inversion tables `LRInvTable k`. -/
def listingEquivLRInvTable {S : Finset α} {k : ℕ} (hS : S.card = k) :
    FinsetListing S k ≃ LRInvTable k where
  toFun x j := ⟨lrInvTable x.1 j, lrInvTable_lt x.1 j⟩
  invFun p := lrReconstructAux k S hS p
  left_inv x := by
    induction k generalizing S with
    | zero => exact Subtype.ext (funext fun j ↦ j.elim0)
    | succ k ih =>
      have hlast : S.orderEmbOfFin hS (⟨lrInvTable x.1 (Fin.last k),
          lrInvTable_lt x.1 (Fin.last k)⟩ : Fin (k + 1)).rev = x.1 (Fin.last k) := by
        convert orderEmbOfFin_rev_coRankInFinset hS (x.2.2 (Fin.last k)) using 2
        exact congrArg Fin.rev (Fin.ext (lrInvTable_last_eq_coRankInFinset hS x))
      let xP : FinsetListing (S.erase (x.1 (Fin.last k))) k := ⟨fun j ↦ x.1 j.castSucc,
        fun _ _ h ↦ Fin.castSucc_inj.mp (x.2.1 h),
        fun j ↦ Finset.mem_erase.mpr ⟨fun h ↦ Fin.castSucc_ne_last j (x.2.1 h), x.2.2 _⟩⟩
      have hS' : (S.erase (x.1 (Fin.last k))).card = k := by
        rw [Finset.card_erase_of_mem (x.2.2 _), hS, Nat.add_sub_cancel]
      have hp : (fun j : Fin k ↦ (⟨lrInvTable x.1 j.castSucc,
          lrInvTable_lt x.1 j.castSucc⟩ : Fin (j.val + 1))) =
          fun j : Fin k ↦ ⟨lrInvTable xP.1 j, lrInvTable_lt xP.1 j⟩ :=
        funext fun j ↦ Fin.ext (lrInvTable_castSucc x.1 j)
      have hrec := (lrReconstructAux_congr (card_erase_orderEmbOfFin hS _) hS'
        (congrArg S.erase hlast) hp).trans (congrArg Subtype.val (ih hS' xP))
      exact Subtype.ext <| funext <| Fin.lastCases
        (by simpa [lrReconstructAux, finsetListingSnoc] using hlast)
        fun i ↦ by simpa [lrReconstructAux, finsetListingSnoc] using congrFun hrec i
  right_inv p := by
    induction k generalizing S with
    | zero => exact funext fun j ↦ j.elim0
    | succ k ih =>
      funext j; apply Fin.ext; refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · exact (lrInvTable_last_eq_coRankInFinset hS _).trans (by
          simp [lrReconstructAux, finsetListingSnoc])
      · exact (lrInvTable_castSucc _ i).trans (by
          simpa [lrReconstructAux, finsetListingSnoc] using congrArg (fun f ↦ (f i).val)
            (ih (card_erase_orderEmbOfFin hS (p (Fin.last k)).rev) fun m ↦ p m.castSucc))

@[simp] theorem val_listingEquivLRInvTable_apply {S : Finset α} {k : ℕ} (hS : S.card = k)
    (x : FinsetListing S k) (j : Fin k) :
    (listingEquivLRInvTable hS x j).val = lrInvTable x.1 j := by rfl
@[simp] theorem lrInvTable_listingEquivLRInvTable_symm {S : Finset α} {k : ℕ} (hS : S.card = k)
    (p : LRInvTable k) (j : Fin k) :
    lrInvTable ((listingEquivLRInvTable hS).symm p).1 j = (p j).val :=
  congrArg (fun q : LRInvTable k ↦ (q j).val) ((listingEquivLRInvTable hS).apply_symm_apply p)

/-- Step equation at `Fin.last k` for `(listingEquivLRInvTable hS).symm`. -/
theorem listingEquivLRInvTable_symm_last {S : Finset α} {k : ℕ} (hS : S.card = k + 1)
    (p : LRInvTable (k + 1)) : ((listingEquivLRInvTable hS).symm p).1 (Fin.last k) =
      S.orderEmbOfFin hS (p (Fin.last k)).rev := by
  simp [listingEquivLRInvTable, lrReconstructAux, finsetListingSnoc]

/-- Position-based right-to-left inversion table `q_j = #{l > j : x_l < x_j}` of `x : Fin k → α`. -/
def rlInvTable {k : ℕ} (x : Fin k → α) (j : Fin k) : ℕ :=
  (Finset.univ.filter fun l : Fin k ↦ j < l ∧ x l < x j).card
theorem rlInvTable_def {k : ℕ} (x : Fin k → α) (j : Fin k) :
    rlInvTable x j = (Finset.univ.filter fun l : Fin k ↦ j < l ∧ x l < x j).card := by rfl

/-- The `j`-th entry of a right-to-left inversion table satisfies `rlInvTable x j < k - j.val`. -/
theorem rlInvTable_lt {k : ℕ} (x : Fin k → α) (j : Fin k) : rlInvTable x j < k - j.val := by
  have hle : rlInvTable x j ≤ (Finset.Ioi j).card :=
    Finset.card_le_card fun l hl ↦ Finset.mem_Ioi.mpr (Finset.mem_filter.mp hl).2.1
  rw [Fin.card_Ioi] at hle; omega

/-- Carrier `∀ j : Fin k, Fin (k - j.val)` of right-to-left inversion tables of length `k`. -/
abbrev RLInvTable (k : ℕ) : Type := ∀ j : Fin k, Fin (k - j.val)

private theorem rlInvTable_succ {k : ℕ} (x : Fin (k + 1) → α) (j : Fin k) :
    rlInvTable x j.succ = rlInvTable (fun l : Fin k ↦ x l.succ) j := by
  rw [rlInvTable_def, rlInvTable_def, ← Finset.card_map (Fin.succEmb k)]
  apply congrArg Finset.card; ext l; refine Fin.cases ?_ (fun m ↦ ?_) l <;> simp
private theorem rlInvTable_zero_eq_rankInFinset {S : Finset α} {k : ℕ} (hS : S.card = k + 1)
    (x : FinsetListing S (k + 1)) : rlInvTable x.1 0 = rankInFinset S (x.1 0) := by
  have hc := congrArg (fun T : Finset α ↦ (T.filter (· < x.1 0)).card)
    (image_univ_eq_of_injective_of_card_eq hS x.2.1 x.2.2).symm
  rw [rankInFinset_def, hc, Finset.filter_image, Finset.card_image_of_injective _ x.2.1,
    rlInvTable_def]
  apply congrArg Finset.card; ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun h ↦ ⟨(Fin.zero_le l).lt_of_ne fun e ↦ h.ne (congrArg x.1 e.symm), h⟩⟩
private def finsetListingCons {S : Finset α} {k : ℕ} {a : α} (ha : a ∈ S)
    (r : FinsetListing (S.erase a) k) : FinsetListing S (k + 1) :=
  ⟨@Fin.cons k (fun _ ↦ α) a r.1, Fin.cases (Fin.cases (fun _ ↦ rfl) fun j h ↦
      absurd (by simpa using h.symm) (Finset.ne_of_mem_erase (r.2.2 j))) fun i ↦
    Fin.cases (fun h ↦ absurd (by simpa using h) (Finset.ne_of_mem_erase (r.2.2 i)))
      fun j h ↦ congrArg Fin.succ (r.2.1 (by simpa using h)),
    Fin.cases (by simpa using ha) fun j ↦ by simpa using Finset.mem_of_mem_erase (r.2.2 j)⟩
private def rlShiftTail {k : ℕ} (q : RLInvTable (k + 1)) (j : Fin k) : Fin (k - j.val) :=
  Fin.cast (by simp) (q j.succ)
private def rlReconstructAux :
    ∀ (k : ℕ) (S : Finset α), S.card = k → RLInvTable k → FinsetListing S k
  | 0, _, _, _ => ⟨fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  | k + 1, S, hS, q => finsetListingCons (S.orderEmbOfFin_mem hS (q 0))
      (rlReconstructAux k _ (card_erase_orderEmbOfFin hS (q 0)) (rlShiftTail q))
private theorem rlReconstructAux_congr {k : ℕ} {S₁ S₂ : Finset α} (h₁ : S₁.card = k)
    (h₂ : S₂.card = k) (hS : S₁ = S₂) {q₁ q₂ : RLInvTable k} (hq : q₁ = q₂) :
    (rlReconstructAux k S₁ h₁ q₁).1 = (rlReconstructAux k S₂ h₂ q₂).1 := by subst hS hq; rfl

/-- Left-to-right reconstruction bijection between listings of `S` (`S.card = k`) and
right-to-left inversion tables `RLInvTable k`. -/
def listingEquivRLInvTable {S : Finset α} {k : ℕ} (hS : S.card = k) :
    FinsetListing S k ≃ RLInvTable k where
  toFun x j := ⟨rlInvTable x.1 j, rlInvTable_lt x.1 j⟩
  invFun q := rlReconstructAux k S hS q
  left_inv x := by
    induction k generalizing S with
    | zero => exact Subtype.ext (funext fun j ↦ j.elim0)
    | succ k ih =>
      have hfirst : S.orderEmbOfFin hS ⟨rlInvTable x.1 0, rlInvTable_lt x.1 0⟩ = x.1 0 := by
        convert orderEmbOfFin_rankInFinset hS (x.2.2 0) using 2
        exact Fin.ext (rlInvTable_zero_eq_rankInFinset hS x)
      let xS : FinsetListing (S.erase (x.1 0)) k := ⟨fun j ↦ x.1 j.succ,
        fun _ _ h ↦ Fin.succ_inj.mp (x.2.1 h),
        fun j ↦ Finset.mem_erase.mpr ⟨fun h ↦ Fin.succ_ne_zero j (x.2.1 h), x.2.2 _⟩⟩
      have hS' : (S.erase (x.1 0)).card = k := by
        rw [Finset.card_erase_of_mem (x.2.2 0), hS, Nat.add_sub_cancel]
      have hq : rlShiftTail (fun j : Fin (k + 1) ↦ ⟨rlInvTable x.1 j, rlInvTable_lt x.1 j⟩) =
          fun j : Fin k ↦ ⟨rlInvTable xS.1 j, rlInvTable_lt xS.1 j⟩ :=
        funext fun j ↦ Fin.ext (by simpa [rlShiftTail] using rlInvTable_succ x.1 j)
      have hrec := (rlReconstructAux_congr (card_erase_orderEmbOfFin hS _) hS'
        (congrArg S.erase hfirst) hq).trans (congrArg Subtype.val (ih hS' xS))
      exact Subtype.ext <| funext <| Fin.cases
        (by simpa [rlReconstructAux, finsetListingCons] using hfirst)
        fun i ↦ by simpa [rlReconstructAux, finsetListingCons] using congrFun hrec i
  right_inv q := by
    induction k generalizing S with
    | zero => exact funext fun j ↦ j.elim0
    | succ k ih =>
      funext j; apply Fin.ext; refine Fin.cases ?_ (fun i ↦ ?_) j
      · exact (rlInvTable_zero_eq_rankInFinset hS _).trans (rankInFinset_orderEmbOfFin hS (q 0))
      · exact (rlInvTable_succ _ i).trans (by
          simpa [rlReconstructAux, finsetListingCons, rlShiftTail] using
            congrArg (fun f ↦ (f i).val) (ih (card_erase_orderEmbOfFin hS (q 0)) (rlShiftTail q)))

@[simp] theorem val_listingEquivRLInvTable_apply {S : Finset α} {k : ℕ} (hS : S.card = k)
    (x : FinsetListing S k) (j : Fin k) :
    (listingEquivRLInvTable hS x j).val = rlInvTable x.1 j := by rfl
@[simp] theorem rlInvTable_listingEquivRLInvTable_symm {S : Finset α} {k : ℕ} (hS : S.card = k)
    (q : RLInvTable k) (j : Fin k) :
    rlInvTable ((listingEquivRLInvTable hS).symm q).1 j = (q j).val :=
  congrArg (fun r : RLInvTable k ↦ (r j).val) ((listingEquivRLInvTable hS).apply_symm_apply q)

/-- Step equation at `0` for `(listingEquivRLInvTable hS).symm`. -/
theorem listingEquivRLInvTable_symm_zero {S : Finset α} {k : ℕ} (hS : S.card = k + 1)
    (q : RLInvTable (k + 1)) :
    ((listingEquivRLInvTable hS).symm q).1 0 = S.orderEmbOfFin hS (q 0) := by
  simp [listingEquivRLInvTable, rlReconstructAux, finsetListingCons]

/-- Pigeonhole lower bound on `lrInvTable`: `j.val ≤ rankInFinset S (x j) + lrInvTable x j`. -/
theorem le_rankInFinset_add_lrInvTable {S : Finset α} {k : ℕ} (x : FinsetListing S k)
    (j : Fin k) : j.val ≤ rankInFinset S (x.1 j) + lrInvTable x.1 j := by
  have hp := Finset.card_filter_add_card_filter_not (s := Finset.Iio j) (p := (x.1 · < x.1 j))
  have hle : ((Finset.Iio j).filter (x.1 · < x.1 j)).card ≤ rankInFinset S (x.1 j) := by
    rw [rankInFinset_def, ← Finset.card_image_of_injective _ x.2.1]
    exact Finset.card_le_card fun a ha ↦ by
      rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
      exact Finset.mem_filter.mpr ⟨x.2.2 i, (Finset.mem_filter.mp hi).2⟩
  have heq : ((Finset.Iio j).filter fun i ↦ ¬ x.1 i < x.1 j).card = lrInvTable x.1 j := by
    rw [lrInvTable_def]; apply congrArg Finset.card; ext i
    simp only [Finset.mem_filter, Finset.mem_Iio, Finset.mem_univ, true_and, not_lt]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂.lt_of_ne fun h ↦ h₁.ne (x.2.1 h.symm)⟩,
      fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂.le⟩⟩
  rw [Fin.card_Iio] at hp; omega

/-- Pigeonhole lower bound on `rlInvTable`: `rankInFinset S (x j) ≤ j.val + rlInvTable x j`. -/
theorem rankInFinset_le_add_rlInvTable {S : Finset α} {k : ℕ} (hS : S.card = k)
    (x : FinsetListing S k) (j : Fin k) : rankInFinset S (x.1 j) ≤ j.val + rlInvTable x.1 j := by
  have hp := Finset.card_filter_add_card_filter_not (s := Finset.Ioi j) (p := (x.1 j < x.1 ·))
  have hle : ((Finset.Ioi j).filter (x.1 j < x.1 ·)).card ≤ coRankInFinset S (x.1 j) := by
    rw [coRankInFinset_def, ← Finset.card_image_of_injective _ x.2.1]
    exact Finset.card_le_card fun a ha ↦ by
      rcases Finset.mem_image.mp ha with ⟨l, hl, rfl⟩
      exact Finset.mem_filter.mpr ⟨x.2.2 l, (Finset.mem_filter.mp hl).2⟩
  have heq : ((Finset.Ioi j).filter fun l ↦ ¬ x.1 j < x.1 l).card = rlInvTable x.1 j := by
    rw [rlInvTable_def]; apply congrArg Finset.card; ext l
    simp only [Finset.mem_filter, Finset.mem_Ioi, Finset.mem_univ, true_and, not_lt]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂.lt_of_ne fun h ↦ h₁.ne' (x.2.1 h)⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂.le⟩⟩
  have hrank := rankInFinset_add_one_add_coRankInFinset (x.2.2 j)
  rw [Fin.card_Ioi] at hp; have := j.isLt; omega

/-! ### Value-based LR / RL inversion tables (§6.5) -/
/-- Value-based left-to-right inversion table `p'_a` of a word `x : Fin k → α`. -/
def valLRInvTable {k : ℕ} (x : Fin k → α) (a : α) : ℕ :=
  ∑ j : Fin k, if x j = a then lrInvTable x j else 0
theorem valLRInvTable_def {k : ℕ} (x : Fin k → α) (a : α) :
    valLRInvTable x a = ∑ j : Fin k, if x j = a then lrInvTable x j else 0 := by rfl
@[simp] theorem valLRInvTable_apply_eq {k : ℕ} {x : Fin k → α} (hinj : Function.Injective x)
    (j : Fin k) : valLRInvTable x (x j) = lrInvTable x j := by
  rw [valLRInvTable_def, Finset.sum_eq_single j (fun i _ h ↦ by simp [hinj.ne h]) (by simp)]; simp

/-- Value-based right-to-left inversion table `q'_a` of a word `x : Fin k → α`. -/
def valRLInvTable {k : ℕ} (x : Fin k → α) (a : α) : ℕ :=
  ∑ j : Fin k, if x j = a then rlInvTable x j else 0
theorem valRLInvTable_def {k : ℕ} (x : Fin k → α) (a : α) :
    valRLInvTable x a = ∑ j : Fin k, if x j = a then rlInvTable x j else 0 := by rfl
@[simp] theorem valRLInvTable_apply_eq {k : ℕ} {x : Fin k → α} (hinj : Function.Injective x)
    (j : Fin k) : valRLInvTable x (x j) = rlInvTable x j := by
  rw [valRLInvTable_def, Finset.sum_eq_single j (fun i _ h ↦ by simp [hinj.ne h]) (by simp)]; simp
private theorem valLRInvTable_orderEmbOfFin_eq_rlInvTable_symm {S : Finset α} {k : ℕ}
    (hS : S.card = k) (x : FinsetListing S k) (m : Fin k) :
    valLRInvTable x.1 (S.orderEmbOfFin hS m) = rlInvTable (⇑(listingEquivPerm hS x).symm) m := by
  set π := listingEquivPerm hS x
  have hm : ∀ r, x.1 (π.symm r) = S.orderEmbOfFin hS r := fun r ↦ by
    rw [← orderEmbOfFin_listingEquivPerm_apply hS x (π.symm r), π.apply_symm_apply]
  rw [← hm m, valLRInvTable_apply_eq x.2.1, lrInvTable_def, rlInvTable_def,
    ← Finset.card_map π.toEmbedding]
  apply congrArg Finset.card; ext r
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.toEmbedding_apply]
  exact ⟨fun ⟨i, ⟨h₁, h₂⟩, hi⟩ ↦ ⟨(S.orderEmbOfFin hS).lt_iff_lt.mp (by
      rw [← hm m, ← hi, orderEmbOfFin_listingEquivPerm_apply]; exact h₂),
      by rw [← hi, π.symm_apply_apply]; exact h₁⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨π.symm r, ⟨h₂, by rw [hm r, hm m]; exact (S.orderEmbOfFin hS).lt_iff_lt.mpr h₁⟩,
      π.apply_symm_apply r⟩⟩
private theorem valRLInvTable_orderEmbOfFin_eq_lrInvTable_symm {S : Finset α} {k : ℕ}
    (hS : S.card = k) (x : FinsetListing S k) (m : Fin k) :
    valRLInvTable x.1 (S.orderEmbOfFin hS m) = lrInvTable (⇑(listingEquivPerm hS x).symm) m := by
  set π := listingEquivPerm hS x
  have hm : ∀ r, x.1 (π.symm r) = S.orderEmbOfFin hS r := fun r ↦ by
    rw [← orderEmbOfFin_listingEquivPerm_apply hS x (π.symm r), π.apply_symm_apply]
  rw [← hm m, valRLInvTable_apply_eq x.2.1, rlInvTable_def, lrInvTable_def,
    ← Finset.card_map π.toEmbedding]
  apply congrArg Finset.card; ext r
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.toEmbedding_apply]
  exact ⟨fun ⟨l, ⟨h₁, h₂⟩, hl⟩ ↦ ⟨(S.orderEmbOfFin hS).lt_iff_lt.mp (by
      rw [← hm m, ← hl, orderEmbOfFin_listingEquivPerm_apply]; exact h₂),
      by rw [← hl, π.symm_apply_apply]; exact h₁⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨π.symm r, ⟨h₂, by rw [hm r, hm m]; exact (S.orderEmbOfFin hS).lt_iff_lt.mpr h₁⟩,
      π.apply_symm_apply r⟩⟩
private noncomputable def permEquivUnivListing (k : ℕ) :
    Perm (Fin k) ≃ FinsetListing (Finset.univ : Finset (Fin k)) k where
  toFun τ := ⟨⇑τ, τ.injective, fun _ ↦ Finset.mem_univ _⟩
  invFun y := Equiv.ofBijective y.1 (Finite.injective_iff_bijective.mp y.2.1)
  left_inv _ := Equiv.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)

/-- Value-based left-to-right inversion-table bijection on listings of `S` (`S.card = k`). -/
noncomputable def listingEquivValLRInvTable {S : Finset α} {k : ℕ} (hS : S.card = k) :
    FinsetListing S k ≃ RLInvTable k :=
  ((listingEquivPerm hS).trans (Equiv.inv (Perm (Fin k)))).trans
    ((permEquivUnivListing k).trans (listingEquivRLInvTable (by simp)))
@[simp] theorem val_listingEquivValLRInvTable_apply {S : Finset α} {k : ℕ} (hS : S.card = k)
    (x : FinsetListing S k) (m : Fin k) :
    (listingEquivValLRInvTable hS x m).val = valLRInvTable x.1 (S.orderEmbOfFin hS m) :=
  (valLRInvTable_orderEmbOfFin_eq_rlInvTable_symm hS x m).symm
@[simp] theorem valLRInvTable_listingEquivValLRInvTable_symm {S : Finset α} {k : ℕ}
    (hS : S.card = k) (p' : RLInvTable k) (m : Fin k) :
    valLRInvTable ((listingEquivValLRInvTable hS).symm p').1 (S.orderEmbOfFin hS m) = (p' m).val :=
  (val_listingEquivValLRInvTable_apply hS _ m).symm.trans
    (congrArg (fun q ↦ (q m).val) ((listingEquivValLRInvTable hS).apply_symm_apply p'))

/-- Value-based right-to-left inversion-table bijection on listings of `S` (`S.card = k`). -/
noncomputable def listingEquivValRLInvTable {S : Finset α} {k : ℕ} (hS : S.card = k) :
    FinsetListing S k ≃ LRInvTable k :=
  ((listingEquivPerm hS).trans (Equiv.inv (Perm (Fin k)))).trans
    ((permEquivUnivListing k).trans (listingEquivLRInvTable (by simp)))
@[simp] theorem val_listingEquivValRLInvTable_apply {S : Finset α} {k : ℕ} (hS : S.card = k)
    (x : FinsetListing S k) (m : Fin k) :
    (listingEquivValRLInvTable hS x m).val = valRLInvTable x.1 (S.orderEmbOfFin hS m) :=
  (valRLInvTable_orderEmbOfFin_eq_lrInvTable_symm hS x m).symm
@[simp] theorem valRLInvTable_listingEquivValRLInvTable_symm {S : Finset α} {k : ℕ}
    (hS : S.card = k) (q' : LRInvTable k) (m : Fin k) :
    valRLInvTable ((listingEquivValRLInvTable hS).symm q').1 (S.orderEmbOfFin hS m) = (q' m).val :=
  (val_listingEquivValRLInvTable_apply hS _ m).symm.trans
    (congrArg (fun r ↦ (r m).val) ((listingEquivValRLInvTable hS).apply_symm_apply q'))
end InversionTables

/-! ### Two-subset parity-partition gluing into `Equiv.Perm (Fin (2 * n))` (§6.3, §6.5) -/
section ParityGluing
/-- Half-index `⌊i.val / 2⌋ : Fin n` of a position `i : Fin (2 * n)`. -/
def halfIdx {n : ℕ} (i : Fin (2 * n)) : Fin n := ⟨i.val / 2, by omega⟩
@[simp] theorem val_halfIdx {n : ℕ} (i : Fin (2 * n)) : (halfIdx i).val = i.val / 2 := by rfl
@[simp] theorem halfIdx_oddIdx {n : ℕ} (k : Fin n) : halfIdx (oddIdx k) = k := Fin.ext (by simp)
@[simp] theorem halfIdx_evenIdx {n : ℕ} (k : Fin n) : halfIdx (evenIdx k) = k :=
  Fin.ext (by simp; omega)
/-- The odd-position embedding `oddIdx : Fin n → Fin (2 * n)` is injective. -/
theorem oddIdx_injective {n : ℕ} : Function.Injective (@oddIdx n) :=
  Function.LeftInverse.injective halfIdx_oddIdx
/-- The even-position embedding `evenIdx : Fin n → Fin (2 * n)` is injective. -/
theorem evenIdx_injective {n : ℕ} : Function.Injective (@evenIdx n) :=
  Function.LeftInverse.injective halfIdx_evenIdx
/-- Applying `oddIdx ∘ halfIdx` recovers any odd 1-based position `i : Fin (2 * n)`. -/
theorem oddIdx_halfIdx_of_isOddPos {n : ℕ} {i : Fin (2 * n)} (h : IsOddPos i) :
    oddIdx (halfIdx i) = i := by obtain ⟨k, hk⟩ := (isOddPos_iff i).mp h; ext; simp [hk]; omega
/-- Applying `evenIdx ∘ halfIdx` recovers any even 1-based position `i : Fin (2 * n)`. -/
theorem evenIdx_halfIdx_of_isEvenPos {n : ℕ} {i : Fin (2 * n)} (h : IsEvenPos i) :
    evenIdx (halfIdx i) = i := by obtain ⟨k, hk⟩ := (isEvenPos_iff i).mp h; ext; simp [hk]; omega
theorem mem_range_evenIdx_iff_isEvenPos {n : ℕ} (i : Fin (2 * n)) :
    i ∈ Set.range evenIdx ↔ IsEvenPos i :=
  ⟨fun ⟨k, hk⟩ ↦ hk ▸ isEvenPos_evenIdx k, fun hi ↦ ⟨halfIdx i, evenIdx_halfIdx_of_isEvenPos hi⟩⟩
theorem mem_range_oddIdx_iff_isOddPos {n : ℕ} (i : Fin (2 * n)) :
    i ∈ Set.range oddIdx ↔ IsOddPos i :=
  ⟨fun ⟨k, hk⟩ ↦ hk ▸ isOddPos_oddIdx k, fun hi ↦ ⟨halfIdx i, oddIdx_halfIdx_of_isOddPos hi⟩⟩

/-- If `F' ⊆ Fin (2 * n)` has cardinality `n`, then `F'ᶜ` also has cardinality `n`. -/
theorem card_compl_eq_of_card_eq {n : ℕ} {F' : Finset (Fin (2 * n))} (hF' : F'.card = n) :
    F'ᶜ.card = n := by rw [Finset.card_compl, Fintype.card_fin, hF']; omega

/-- Any balanced `{±1}`-step sequence `step : Fin (2 * n) → Bool` has `n` rises and `n` falls. -/
theorem card_filter_true_of_sum_ite_eq_zero {n : ℕ} {step : Fin (2 * n) → Bool}
    (hsum : (∑ i : Fin (2 * n), if step i then (1 : ℤ) else -1) = 0) :
    (Finset.univ.filter fun i ↦ step i = true).card = n ∧
      (Finset.univ.filter fun i ↦ step i = false).card = n := by
  have hrew : ∀ i : Fin (2 * n), (if step i then (1 : ℤ) else -1) =
      (if step i = true then 2 else 0) - 1 := fun i ↦ by cases step i <;> rfl
  simp only [hrew, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hp := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun i : Fin (2 * n) ↦ step i = true)
  simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at hp; omega
private def glueEvenOddFun {n : ℕ} {F' : Finset (Fin (2 * n))}
    (xEven : FinsetListing F' n) (xOdd : FinsetListing F'ᶜ n) (j : Fin (2 * n)) : Fin (2 * n) :=
  if IsEvenPos j then xEven.1 (halfIdx j) else xOdd.1 (halfIdx j)
private theorem glueEvenOddFun_evenIdx {n : ℕ} {F' : Finset (Fin (2 * n))}
    (xEven : FinsetListing F' n) (xOdd : FinsetListing F'ᶜ n) (k : Fin n) :
    glueEvenOddFun xEven xOdd (evenIdx k) = xEven.1 k := by
  rw [glueEvenOddFun, ite_eq_left_iff.mpr fun h ↦ absurd (isEvenPos_evenIdx k) h, halfIdx_evenIdx]
private theorem glueEvenOddFun_oddIdx {n : ℕ} {F' : Finset (Fin (2 * n))}
    (xEven : FinsetListing F' n) (xOdd : FinsetListing F'ᶜ n) (k : Fin n) :
    glueEvenOddFun xEven xOdd (oddIdx k) = xOdd.1 k := by
  have hne : ¬ IsEvenPos (oddIdx k) := (not_isEvenPos_iff_isOddPos _).mpr (isOddPos_oddIdx k)
  rw [glueEvenOddFun, ite_eq_right_iff.mpr fun h ↦ absurd h hne, halfIdx_oddIdx]
private theorem glueEvenOddFun_injective {n : ℕ} {F' : Finset (Fin (2 * n))}
    (xEven : FinsetListing F' n) (xOdd : FinsetListing F'ᶜ n) :
    Function.Injective (glueEvenOddFun xEven xOdd) := by
  intro j₁ j₂ heq; simp only [glueEvenOddFun] at heq; split_ifs at heq with h₁ h₂ h₂
  · rw [← evenIdx_halfIdx_of_isEvenPos h₁, ← evenIdx_halfIdx_of_isEvenPos h₂, xEven.2.1 heq]
  · exact absurd (heq ▸ xEven.2.2 (halfIdx j₁)) (Finset.mem_compl.mp (xOdd.2.2 (halfIdx j₂)))
  · exact absurd (heq.symm ▸ xEven.2.2 (halfIdx j₂)) (Finset.mem_compl.mp (xOdd.2.2 (halfIdx j₁)))
  · rw [← oddIdx_halfIdx_of_isOddPos ((not_isEvenPos_iff_isOddPos j₁).mp h₁),
      ← oddIdx_halfIdx_of_isOddPos ((not_isEvenPos_iff_isOddPos j₂).mp h₂), xOdd.2.1 heq]

/-- Canonical parity-gluing bijection between pairs of listings of `(F', F'ᶜ)` and permutations
`σ : Perm (Fin (2 * n))` satisfying `∀ i, IsEvenPos (σ.symm i) ↔ i ∈ F'`. -/
noncomputable def evenOddListingEquivPerm {n : ℕ} (F' : Finset (Fin (2 * n))) :
    (FinsetListing F' n × FinsetListing F'ᶜ n) ≃
      {σ : Perm (Fin (2 * n)) // ∀ i : Fin (2 * n), IsEvenPos (σ.symm i) ↔ i ∈ F'} where
  toFun p :=
    let σ := Equiv.ofBijective (glueEvenOddFun p.1 p.2)
      (Finite.injective_iff_bijective.mp (glueEvenOddFun_injective p.1 p.2))
    ⟨σ, fun i ↦ by
      have hi : glueEvenOddFun p.1 p.2 (σ.symm i) = i := σ.apply_symm_apply i
      simp only [glueEvenOddFun] at hi; split_ifs at hi with he
      · exact ⟨fun _ ↦ hi ▸ p.1.2.2 _, fun _ ↦ he⟩
      · exact ⟨fun h ↦ absurd h he, fun hm ↦ absurd (hi ▸ hm) (Finset.mem_compl.mp (p.2.2.2 _))⟩⟩
  invFun σ := (⟨fun k ↦ σ.1 (evenIdx k), σ.1.injective.comp evenIdx_injective,
        fun k ↦ (σ.2 (σ.1 (evenIdx k))).mp (by simp)⟩,
      ⟨fun k ↦ σ.1 (oddIdx k), σ.1.injective.comp oddIdx_injective,
        fun k ↦ Finset.mem_compl.mpr fun hm ↦ not_isOddPos_and_isEvenPos (oddIdx k)
          ⟨isOddPos_oddIdx k, by simpa using (σ.2 (σ.1 (oddIdx k))).mpr hm⟩⟩)
  left_inv p := Prod.ext (Subtype.ext (funext fun k ↦ glueEvenOddFun_evenIdx p.1 p.2 k))
    (Subtype.ext (funext fun k ↦ glueEvenOddFun_oddIdx p.1 p.2 k))
  right_inv σ := Subtype.ext <| Equiv.ext fun j ↦ by
    rcases isOddPos_or_isEvenPos j with ho | he
    · rw [← oddIdx_halfIdx_of_isOddPos ho]; exact glueEvenOddFun_oddIdx _ _ (halfIdx j)
    · rw [← evenIdx_halfIdx_of_isEvenPos he]; exact glueEvenOddFun_evenIdx _ _ (halfIdx j)
@[simp] theorem evenOddListingEquivPerm_apply_evenIdx {n : ℕ} (F' : Finset (Fin (2 * n)))
    (p : FinsetListing F' n × FinsetListing F'ᶜ n) (k : Fin n) :
    (evenOddListingEquivPerm F' p).1 (evenIdx k) = p.1.1 k := glueEvenOddFun_evenIdx p.1 p.2 k
@[simp] theorem evenOddListingEquivPerm_apply_oddIdx {n : ℕ} (F' : Finset (Fin (2 * n)))
    (p : FinsetListing F' n × FinsetListing F'ᶜ n) (k : Fin n) :
    (evenOddListingEquivPerm F' p).1 (oddIdx k) = p.2.1 k := glueEvenOddFun_oddIdx p.1 p.2 k
@[simp] theorem evenOddListingEquivPerm_symm_fst_apply {n : ℕ} (F' : Finset (Fin (2 * n)))
    (σ : {σ : Perm (Fin (2 * n)) // ∀ i : Fin (2 * n), IsEvenPos (σ.symm i) ↔ i ∈ F'})
    (k : Fin n) : ((evenOddListingEquivPerm F').symm σ).1.1 k = σ.1 (evenIdx k) := by rfl
@[simp] theorem evenOddListingEquivPerm_symm_snd_apply {n : ℕ} (F' : Finset (Fin (2 * n)))
    (σ : {σ : Perm (Fin (2 * n)) // ∀ i : Fin (2 * n), IsEvenPos (σ.symm i) ↔ i ∈ F'})
    (k : Fin n) : ((evenOddListingEquivPerm F').symm σ).2.1 k = σ.1 (oddIdx k) := by rfl

/-- Direct position-based inversion-table bijection between `(RLInvTable n × LRInvTable n)` and
permutations sending even 1-based positions onto `F'` (`F'.card = n`). -/
noncomputable def evenOddInvTableEquivPerm {n : ℕ} {F' : Finset (Fin (2 * n))}
    (hF' : F'.card = n) : (RLInvTable n × LRInvTable n) ≃
      {σ : Perm (Fin (2 * n)) // ∀ i : Fin (2 * n), IsEvenPos (σ.symm i) ↔ i ∈ F'} :=
  ((listingEquivRLInvTable hF').prodCongr
    (listingEquivLRInvTable (card_compl_eq_of_card_eq hF'))).symm.trans (evenOddListingEquivPerm F')

/-- Direct value-based inversion-table bijection between `(LRInvTable n × RLInvTable n)` and
permutations sending even 1-based positions onto `F'` (`F'.card = n`). -/
noncomputable def evenOddValInvTableEquivPerm {n : ℕ} {F' : Finset (Fin (2 * n))}
    (hF' : F'.card = n) : (LRInvTable n × RLInvTable n) ≃
      {σ : Perm (Fin (2 * n)) // ∀ i : Fin (2 * n), IsEvenPos (σ.symm i) ↔ i ∈ F'} :=
  ((listingEquivValRLInvTable hF').prodCongr (listingEquivValLRInvTable
    (card_compl_eq_of_card_eq hF'))).symm.trans (evenOddListingEquivPerm F')

/-- For `σ : Perm (Fin (2 * n))` and `IsEvenPos (σ.symm i)`, `valRLInvTable` of the even subword
at `i` counts even positions `2l > σ⁻¹(i)` with `σ(2l) < i`. -/
theorem valRLInvTable_evenIdx_eq {n : ℕ} (σ : Perm (Fin (2 * n))) {i : Fin (2 * n)}
    (hi : IsEvenPos (σ.symm i)) : valRLInvTable (fun k : Fin n ↦ σ (evenIdx k)) i =
      (Finset.univ.filter fun l : Fin n ↦ σ.symm i < evenIdx l ∧ σ (evenIdx l) < i).card := by
  have hk : σ (evenIdx (halfIdx (σ.symm i))) = i := by
    rw [evenIdx_halfIdx_of_isEvenPos hi, σ.apply_symm_apply]
  conv_lhs => rw [← hk]
  rw [valRLInvTable_apply_eq (x := fun k ↦ σ (evenIdx k)) (σ.injective.comp evenIdx_injective),
    rlInvTable_def, hk]
  apply congrArg Finset.card; ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_left_iff]
  intro _; rw [← evenIdx_halfIdx_of_isEvenPos hi]; simp [Fin.lt_def]

/-- For `σ : Perm (Fin (2 * n))` and `IsOddPos (σ.symm i)`, `valLRInvTable` of the odd subword
at `i` counts odd positions `2l - 1 < σ⁻¹(i)` with `i < σ(2l - 1)`. -/
theorem valLRInvTable_oddIdx_eq {n : ℕ} (σ : Perm (Fin (2 * n))) {i : Fin (2 * n)}
    (hi : IsOddPos (σ.symm i)) : valLRInvTable (fun k : Fin n ↦ σ (oddIdx k)) i =
      (Finset.univ.filter fun l : Fin n ↦ oddIdx l < σ.symm i ∧ i < σ (oddIdx l)).card := by
  have hk : σ (oddIdx (halfIdx (σ.symm i))) = i := by
    rw [oddIdx_halfIdx_of_isOddPos hi, σ.apply_symm_apply]
  conv_lhs => rw [← hk]
  rw [valLRInvTable_apply_eq (x := fun k ↦ σ (oddIdx k)) (σ.injective.comp oddIdx_injective),
    lrInvTable_def, hk]
  apply congrArg Finset.card; ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_left_iff]
  intro _; rw [← oddIdx_halfIdx_of_isOddPos hi]; simp [Fin.lt_def]
end ParityGluing
end
end Papers.arxiv_2212_07232
