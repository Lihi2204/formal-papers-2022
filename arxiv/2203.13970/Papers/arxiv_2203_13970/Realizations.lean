module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "An Epistemic Interpretation of Tensor Disjunction",
arXiv:2203.13970 (v1), https://arxiv.org/abs/2203.13970. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2203_13970.GeneralTensor

/-!
# Generalized Tensor Support Semantics, Realizations, and Equal Expressivity

Section 5.2 of `arXiv:2203.13970v1`: support semantics for $\mathbf{PL}^{\otimes_n^k}$
(`PLGenTensorFormula.Supports`), the model-state correspondence `prop.modelstateT` without
assuming infinite atoms (`PLGenTensorFormula.supports_iff_exists_resolution`,
`PALKhPiGenFormula.satisfies_kh_iff_supports_univ`), equality of know-how and support validity
$\mathbf{KhL}^{\otimes_n^k} = \mathbf{InqL}^{\otimes_n^k}$, constructive realization lists
`PLGenTensorFormula.realizations` (`def.RR`) into `IntFormula P`, the inquisitive normal form
`prop.INF` (`PLGenTensorFormula.supports_iff_listOr_realizations`), and equal expressivity
$\mathbf{InqB} \equiv \mathbf{InqL}^{\otimes_n^k}$, proved under standard Lean axioms.

## Main declarations

- Support semantics: `PLGenTensorFormula.Supports`,
  `PLGenTensorFormula.supports_genTensor_iff_exists`,
  `PLGenTensorFormula.supports_tensor_iff`, `PLGenTensorFormula.supports_ofPLTensor_iff`,
  `PLGenTensorFormula.Supports.anti`, `PLGenTensorFormula.Supports.empty`,
  `PLGenTensorFormula.supports_restrict_iff`, `PLGenTensorFormula.supports_restrict_univ_iff`,
  `PLGenTensorFormula.supports_update_of_notMem_varSet`, `PLGenTensorFormula.SupportValid`,
  `PLGenTensorFormula.SupportsEntails`, `PLGenTensorFormula.inqLGenTensor`,
  `PLTensorFormula.toPLGenTensor`.
- Know-how / support correspondence (`prop.modelstateT`):
  `PLGenTensorFormula.supports_iff_exists_resolution`,
  `PALKhPiGenFormula.satisfies_kh_iff_supports_univ`,
  `PALKhPiGenFormula.valid_kh_iff_supportValid`,
  `PALKhPiGenFormula.khEntails_iff_supportsEntails`, `PALKhPiGenFormula.khLGenTensor`,
  `PALKhPiGenFormula.khLGenTensor_eq_inqLGenTensor`.
- Realizations (`def.RR`), normal form (`prop.INF`), and equal expressivity:
  `IntFormula.toPLGenTensor`, `PLGenTensorFormula.intListAnd`,
  `PLGenTensorFormula.impRealizations`, `PLGenTensorFormula.allTupleLists`,
  `PLGenTensorFormula.genTensorRealization`, `PLGenTensorFormula.realizations`,
  `PLGenTensorFormula.realizations_ne_nil`, `PLGenTensorFormula.isStandard_of_mem_realizations`,
  `supports_toPLGenTensor_teamEpistemicModel_iff`, `supports_iff_teamModels_of_toPLGenTensor`,
  `PLGenTensorFormula.supports_iff_exists_mem_realizations`,
  `PLGenTensorFormula.supports_iff_listOr_realizations`,
  `PLGenTensorFormula.teamModels_listOr_realizations_iff`,
  `plGenTensor_equally_expressive_intFormula_models`,
  `plGenTensor_equally_expressive_intFormula_teams`.

## Source correspondence

Corresponds to Section 5.2 (`arXiv:2203.13970v1`, `arxivtensor.tex` lines 1408–1486):
- Definition (Support for $\otimes_n^k$): `PLGenTensorFormula.Supports`,
  `PLGenTensorFormula.inqLGenTensor`.
- `\label{prop.modelstateT}` & $\mathbf{KhL}^{\otimes_n^k} = \mathbf{InqL}^{\otimes_n^k}$:
  `PLGenTensorFormula.supports_iff_exists_resolution`,
  `PALKhPiGenFormula.satisfies_kh_iff_supports_univ`,
  `PALKhPiGenFormula.valid_kh_iff_supportValid`,
  `PALKhPiGenFormula.khLGenTensor_eq_inqLGenTensor`.
- `\label{def.RR}`: `PLGenTensorFormula.realizations`.
- `\label{prop.INF}`: `PLGenTensorFormula.supports_iff_listOr_realizations`.
- Theorem ($\mathbf{InqB} \equiv \mathbf{InqL}^{\otimes_n^k}$) & Corollary:
  `plGenTensor_equally_expressive_intFormula_models`,
  `plGenTensor_equally_expressive_intFormula_teams`,
  `plGenTensor_equally_expressive_plTensor_models`,
  `plGenTensor_equally_expressive_depFormula_teams`.
-/

@[expose] public section

namespace Papers.arxiv_2203_13970

universe u w

/-! ### Support Semantics for $\mathbf{PL}^{\otimes_n^k}$ -/

namespace PLGenTensorFormula
section SupportSemantics
variable {P : Type u}

/-- Support semantics $\mathcal{M}, s \Vdash \alpha$ of $\mathbf{PL}^{\otimes_n^k}$ over a state
`s : Set M.World` in an epistemic model `M`. -/
def Supports (M : EpistemicModel.{u, w} P) (s : Set M.World) : PLGenTensorFormula P → Prop
  | var p => ∀ w ∈ s, w ∈ M.val p
  | bot => s = ∅
  | and α β => α.Supports M s ∧ β.Supports M s
  | or α β => α.Supports M s ∨ β.Supports M s
  | imp α β => ∀ t ⊆ s, α.Supports M t → β.Supports M t
  | genTensor n k _ _ _ args =>
      ∃ ts : Fin n → Set M.World, (∀ i, ts i ⊆ s) ∧
        (∀ i, (args i).Supports M (ts i)) ∧ ∀ w ∈ s, k ≤ {i : Fin n | w ∈ ts i}.ncard

@[simp, grind =] lemma supports_var (M : EpistemicModel.{u, w} P) (s : Set M.World) (p : P) :
    (var p).Supports M s ↔ ∀ w ∈ s, w ∈ M.val p := Iff.rfl
@[simp, grind =] lemma supports_bot (M : EpistemicModel.{u, w} P) (s : Set M.World) :
    (bot : PLGenTensorFormula P).Supports M s ↔ s = ∅ := Iff.rfl
@[simp, grind =] lemma supports_and (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (α β : PLGenTensorFormula P) :
    (α.and β).Supports M s ↔ α.Supports M s ∧ β.Supports M s := Iff.rfl
@[simp, grind =] lemma supports_or (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (α β : PLGenTensorFormula P) :
    (α.or β).Supports M s ↔ α.Supports M s ∨ β.Supports M s := Iff.rfl
@[simp, grind =] lemma supports_imp (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (α β : PLGenTensorFormula P) :
    (α.imp β).Supports M s ↔ ∀ t ⊆ s, α.Supports M t → β.Supports M t := Iff.rfl
@[simp, grind =] lemma supports_genTensor (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (n k : ℕ) (hn : 2 ≤ n) (hk₁ : 1 ≤ k) (hk₂ : k ≤ n) (args : Fin n → PLGenTensorFormula P) :
    (genTensor n k hn hk₁ hk₂ args).Supports M s ↔
      ∃ ts : Fin n → Set M.World, (∀ i, ts i ⊆ s) ∧
        (∀ i, (args i).Supports M (ts i)) ∧ ∀ w ∈ s, k ≤ {i : Fin n | w ∈ ts i}.ncard := Iff.rfl
@[simp, grind =] lemma supports_top (M : EpistemicModel.{u, w} P) (s : Set M.World) :
    (top : PLGenTensorFormula P).Supports M s ↔ True := by
  change ((bot : PLGenTensorFormula P).imp .bot).Supports M s ↔ True; simp
@[simp, grind =] lemma supports_neg (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (α : PLGenTensorFormula P) : α.neg.Supports M s ↔ ∀ t ⊆ s, α.Supports M t → t = ∅ := Iff.rfl
@[simp, grind =] lemma supports_biimp (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (α β : PLGenTensorFormula P) :
    (α.biimp β).Supports M s ↔ ∀ t ⊆ s, (α.Supports M t ↔ β.Supports M t) := by
  change ((α.imp β).and (β.imp α)).Supports M s ↔ _
  rw [supports_and, supports_imp, supports_imp]
  exact ⟨fun ⟨h₁, h₂⟩ t ht ↦ ⟨h₁ t ht, h₂ t ht⟩,
    fun h ↦ ⟨fun t ht ↦ (h t ht).mp, fun t ht ↦ (h t ht).mpr⟩⟩

private lemma ncard_le_iff_exists_finset_card {n m : ℕ} (S : Set (Fin n)) :
    m ≤ S.ncard ↔ ∃ I : Finset (Fin n), I.card = m ∧ ∀ i ∈ I, i ∈ S := by
  refine ⟨fun hm ↦ ?_, fun ⟨I, hIc, hI⟩ ↦ ?_⟩
  · have hfin : S.Finite := Set.toFinite S
    rw [Set.ncard_eq_toFinset_card S hfin] at hm
    obtain ⟨I, hIS, hIc⟩ := Finset.exists_subset_card_eq hm
    exact ⟨I, hIc, fun i hi ↦ hfin.mem_toFinset.mp (hIS hi)⟩
  · rw [← hIc, ← Set.ncard_coe_finset I]
    exact Set.ncard_le_ncard hI (Set.toFinite S)

/-- Characterization of generalized tensor support via `k`-element index finsets. -/
theorem supports_genTensor_iff_exists (M : EpistemicModel.{u, w} P) (s : Set M.World)
    {n k : ℕ} (hn : 2 ≤ n) (hk₁ : 1 ≤ k) (hk₂ : k ≤ n) (args : Fin n → PLGenTensorFormula P) :
    (genTensor n k hn hk₁ hk₂ args).Supports M s ↔
      ∃ ts : Fin n → Set M.World, (∀ i, ts i ⊆ s) ∧ (∀ i, (args i).Supports M (ts i)) ∧
        ∀ w ∈ s, ∃ I : Finset (Fin n), I.card = k ∧ ∀ i ∈ I, w ∈ ts i := by
  rw [supports_genTensor]
  exact exists_congr fun ts ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun w _ ↦ ncard_le_iff_exists_finset_card {i : Fin n | w ∈ ts i}

/-- Support semantics of binary tensor disjunction `α.tensor β = ⊗₂¹(α, β)`. -/
@[simp] theorem supports_tensor_iff (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (α β : PLGenTensorFormula P) :
    (α.tensor β).Supports M s ↔
      ∃ t ⊆ s, ∃ t' ⊆ s, α.Supports M t ∧ β.Supports M t' ∧ t ∪ t' = s := by
  change (genTensor 2 1 (Nat.le_refl 2) (Nat.le_refl 1) (Nat.le_succ 1) ![α, β]).Supports M s ↔ _
  rw [supports_genTensor_iff_exists]
  refine ⟨fun ⟨ts, hsub, hsupp, hcov⟩ ↦
      ⟨ts 0, hsub 0, ts 1, hsub 1, hsupp 0, hsupp 1, Set.Subset.antisymm
        (Set.union_subset (hsub 0) (hsub 1)) fun w hw ↦ ?_⟩,
    fun ⟨t, hts, t', ht's, ht, ht', hu⟩ ↦ ⟨![t, t'], fun i ↦ by fin_cases i <;> assumption,
      fun i ↦ by fin_cases i <;> assumption, fun w hw ↦ ?_⟩⟩
  · obtain ⟨I, hIc, hI⟩ := hcov w hw
    rcases Finset.card_eq_one.mp hIc with ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl (hI 0 (Finset.mem_singleton_self 0))
    · exact Or.inr (hI 1 (Finset.mem_singleton_self 1))
  · rcases (hu.symm ▸ hw : w ∈ t ∪ t') with hwt | hwt'
    · exact ⟨{0}, Finset.card_singleton 0,
        fun _ hi ↦ by rw [Finset.mem_singleton.mp hi]; exact hwt⟩
    · exact ⟨{1}, Finset.card_singleton 1,
        fun _ hi ↦ by rw [Finset.mem_singleton.mp hi]; exact hwt'⟩

/-- Embedding `PLTensorFormula P` via `ofPLTensor` preserves support semantics on all states. -/
@[simp] theorem supports_ofPLTensor_iff (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (α : PLTensorFormula P) : (ofPLTensor α).Supports M s ↔ α.Supports M s := by
  induction α generalizing s with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ s) (ih₂ s)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ s) (ih₂ s)
  | imp α β ih₁ ih₂ =>
    change ((ofPLTensor α).imp (ofPLTensor β)).Supports M s ↔ _
    rw [supports_imp, PLTensorFormula.supports_imp]
    exact forall₂_congr fun t _ ↦ imp_congr (ih₁ t) (ih₂ t)
  | tensor α β ih₁ ih₂ =>
    change ((ofPLTensor α).tensor (ofPLTensor β)).Supports M s ↔ _
    rw [supports_tensor_iff, PLTensorFormula.supports_tensor]
    exact exists_congr fun t ↦ and_congr_right fun _ ↦ exists_congr fun t' ↦
      and_congr_right fun _ ↦ and_congr (ih₁ t) (and_congr_left fun _ ↦ ih₂ t')

/-- Downward closure of support semantics for $\mathbf{PL}^{\otimes_n^k}$. -/
theorem Supports.anti {M : EpistemicModel.{u, w} P} {s t : Set M.World}
    {α : PLGenTensorFormula P} (h : α.Supports M s) (hts : t ⊆ s) : α.Supports M t := by
  induction α generalizing s t with
  | var _ => exact fun w hw ↦ h w (hts hw)
  | bot => exact Set.subset_empty_iff.mp (h ▸ hts)
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 hts, ih₂ h.2 hts⟩
  | or _ _ ih₁ ih₂ => exact h.elim (fun h₁ ↦ Or.inl (ih₁ h₁ hts)) (fun h₂ ↦ Or.inr (ih₂ h₂ hts))
  | imp _ _ _ _ => exact fun u hut hu ↦ h u (hut.trans hts) hu
  | genTensor n k hn hk₁ hk₂ args ih =>
    rw [supports_genTensor_iff_exists] at h ⊢
    rcases h with ⟨ts, _, hsupp, hcov⟩
    refine ⟨fun i ↦ t ∩ ts i, fun _ ↦ Set.inter_subset_left,
      fun i ↦ ih i (hsupp i) Set.inter_subset_right, fun w hw ↦ ?_⟩
    obtain ⟨I, hIc, hI⟩ := hcov w (hts hw)
    exact ⟨I, hIc, fun i hi ↦ ⟨hw, hI i hi⟩⟩

/-- Empty-state property: the empty state supports every $\mathbf{PL}^{\otimes_n^k}$-formula. -/
@[simp] theorem Supports.empty (M : EpistemicModel.{u, w} P) (α : PLGenTensorFormula P) :
    α.Supports M ∅ := by
  induction α with
  | var _ => simp
  | bot => rfl
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | or _ _ ih₁ _ => exact Or.inl ih₁
  | imp _ _ _ ih₂ => exact fun _ ht _ ↦ (Set.subset_empty_iff.mp ht).symm ▸ ih₂
  | genTensor n k hn hk₁ hk₂ args ih =>
    rw [supports_genTensor_iff_exists]
    exact ⟨fun _ ↦ ∅, fun _ ↦ Set.Subset.rfl, ih, fun _ hw ↦ hw.elim⟩

/-- Flatness of negated formulas in support semantics: `s ⊩ ¬ α` iff no singleton `{w}`
(`w ∈ s`) supports `α`. -/
theorem supports_neg_iff_forall_singleton (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (α : PLGenTensorFormula P) : α.neg.Supports M s ↔ ∀ w ∈ s, ¬ α.Supports M {w} := by
  rw [supports_neg]
  exact ⟨fun h w hw hα ↦ Set.singleton_ne_empty w (h {w} (Set.singleton_subset_iff.mpr hw) hα),
    fun h t hts hα ↦ Set.eq_empty_iff_forall_notMem.mpr fun w hwt ↦
      h w (hts hwt) (hα.anti (Set.singleton_subset_iff.mpr hwt))⟩

/-- Locality of support semantics under model restriction to a non-empty superset `X ⊇ s`. -/
theorem supports_restrict_iff (M : EpistemicModel.{u, w} P) {X s : Set M.World}
    (hX : X.Nonempty) (hsX : s ⊆ X) (α : PLGenTensorFormula P) :
    α.Supports (M.restrict X hX) {x | x.1 ∈ s} ↔ α.Supports M s := by
  have hpre : ∀ u : Set (M.restrict X hX).World,
      ({x : (M.restrict X hX).World | x.1 ∈ Subtype.val '' u} :
        Set (M.restrict X hX).World) = u := fun u ↦ by
    ext x; exact Subtype.val_injective.mem_set_image
  induction α generalizing s with
  | var _ => exact ⟨fun h y hy ↦ h ⟨y, hsX hy⟩ hy, fun h x hx ↦ h x.1 hx⟩
  | bot =>
    simp only [supports_bot, Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq]
    exact ⟨fun h y hy ↦ h ⟨y, hsX hy⟩ hy, fun h x hx ↦ h x.1 hx⟩
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ hsX) (ih₂ hsX)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ hsX) (ih₂ hsX)
  | imp _ _ ih₁ ih₂ =>
    rw [supports_imp, supports_imp]
    refine ⟨fun h t hts ht ↦ ?_, fun h u hus hu ↦ ?_⟩
    · have htX : t ⊆ X := hts.trans hsX
      exact (ih₂ htX).mp (h {x | x.1 ∈ t} (fun _ hx ↦ hts hx) ((ih₁ htX).mpr ht))
    · have huX : Subtype.val '' u ⊆ X := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2
      rw [← hpre u] at hu ⊢
      exact (ih₂ huX).mpr (h (Subtype.val '' u) (fun _ ⟨x, hxu, hx⟩ ↦ hx ▸ hus hxu)
        ((ih₁ huX).mp hu))
  | genTensor n k hn hk₁ hk₂ args ih =>
    rw [supports_genTensor_iff_exists, supports_genTensor_iff_exists]
    refine ⟨fun ⟨ts, hsub, hsupp, hcov⟩ ↦ ?_, fun ⟨ts, hsub, hsupp, hcov⟩ ↦ ?_⟩
    · have htsX : ∀ i, Subtype.val '' ts i ⊆ X := fun i _ ⟨x, _, hx⟩ ↦ hx ▸ x.2
      refine ⟨fun i ↦ Subtype.val '' ts i, fun i _ ⟨x, hxi, hx⟩ ↦ hx ▸ hsub i hxi,
        fun i ↦ (ih i (htsX i)).mp ((hpre (ts i)).symm ▸ hsupp i), fun w hw ↦ ?_⟩
      obtain ⟨I, hIc, hI⟩ := hcov ⟨w, hsX hw⟩ hw
      exact ⟨I, hIc, fun i hi ↦ ⟨⟨w, hsX hw⟩, hI i hi, rfl⟩⟩
    · refine ⟨fun i ↦ {x | x.1 ∈ ts i}, fun i _ hx ↦ hsub i hx,
        fun i ↦ (ih i ((hsub i).trans hsX)).mpr (hsupp i), fun x hx ↦ ?_⟩
      obtain ⟨I, hIc, hI⟩ := hcov x.1 hx
      exact ⟨I, hIc, fun i hi ↦ hI i hi⟩

/-- Support of `α` on `M.restrict X hX` at `Set.univ` coincides with support of `α` on `M`
at `X`. -/
theorem supports_restrict_univ_iff (M : EpistemicModel.{u, w} P) {X : Set M.World}
    (hX : X.Nonempty) (α : PLGenTensorFormula P) :
    α.Supports (M.restrict X hX) Set.univ ↔ α.Supports M X := by
  have huniv : ({x : (M.restrict X hX).World | x.1 ∈ X} :
      Set (M.restrict X hX).World) = Set.univ := by ext x; simp
  rw [← huniv, supports_restrict_iff M hX Set.Subset.rfl]

/-- Updating an atom not occurring in `α` preserves support semantics. -/
theorem supports_update_of_notMem_varSet {M : EpistemicModel.{u, w} P} {p : P}
    {U s : Set M.World} {α : PLGenTensorFormula P} (hp : p ∉ α.varSet) :
    α.Supports (M.update p U) s ↔ α.Supports M s := by
  induction α generalizing s with
  | var q =>
    change p ∉ ({q} : Set P) at hp
    have hqp : q ≠ p := fun h ↦ hp (h ▸ rfl)
    change (∀ w ∈ s, w ∈ (M.update p U).val q) ↔ (∀ w ∈ s, w ∈ M.val q)
    rw [EpistemicModel.update_val_of_ne M U hqp]; rfl
  | bot => rfl
  | and α β ih₁ ih₂ =>
    change p ∉ α.varSet ∪ β.varSet at hp; rw [Set.mem_union, not_or] at hp
    exact and_congr (ih₁ hp.1) (ih₂ hp.2)
  | or α β ih₁ ih₂ =>
    change p ∉ α.varSet ∪ β.varSet at hp; rw [Set.mem_union, not_or] at hp
    exact or_congr (ih₁ hp.1) (ih₂ hp.2)
  | imp α β ih₁ ih₂ =>
    change p ∉ α.varSet ∪ β.varSet at hp; rw [Set.mem_union, not_or] at hp
    change (∀ t ⊆ s, _) ↔ (∀ t ⊆ s, _)
    exact forall₂_congr fun _ _ ↦ imp_congr (ih₁ hp.1) (ih₂ hp.2)
  | genTensor n k hn hk₁ hk₂ args ih =>
    have hpi : ∀ i : Fin n, p ∉ (args i).varSet :=
      fun i hi ↦ hp (Set.mem_iUnion.mpr ⟨i, hi⟩)
    change (genTensor n k hn hk₁ hk₂ args).Supports (M.update p U) s ↔
      (∃ ts : Fin n → Set M.World, (∀ i, ts i ⊆ s) ∧
        (∀ i, (args i).Supports M (ts i)) ∧ ∀ w ∈ s, k ≤ {i : Fin n | w ∈ ts i}.ncard)
    refine exists_congr fun _ ↦ and_congr_right fun _ ↦
      and_congr_left fun _ ↦ forall_congr' fun i ↦ ih i (hpi i)

/-- Support validity of a $\mathbf{PL}^{\otimes_n^k}$-formula across all epistemic models and
states. -/
def SupportValid {P : Type u} (α : PLGenTensorFormula P) : Prop :=
  ∀ (M : EpistemicModel.{u, w} P) (s : Set M.World), α.Supports M s
lemma supportValid_def {P : Type u} (α : PLGenTensorFormula P) :
    α.SupportValid.{u, w} =
      ∀ (M : EpistemicModel.{u, w} P) (s : Set M.World), α.Supports M s := rfl

/-- Support entailment $\Gamma \Vdash \alpha$ across all epistemic models and states. -/
def SupportsEntails {P : Type u} (Γ : Set (PLGenTensorFormula P))
    (α : PLGenTensorFormula P) : Prop :=
  ∀ (M : EpistemicModel.{u, w} P) (s : Set M.World),
    (∀ γ ∈ Γ, γ.Supports M s) → α.Supports M s
lemma supportsEntails_def {P : Type u} (Γ : Set (PLGenTensorFormula P))
    (α : PLGenTensorFormula P) :
    SupportsEntails.{u, w} Γ α =
      ∀ (M : EpistemicModel.{u, w} P) (s : Set M.World),
        (∀ γ ∈ Γ, γ.Supports M s) → α.Supports M s := rfl

/-- Inquisitive logic with generalized tensors $\mathbf{InqL}^{\otimes_n^k}$: the set of
support-valid $\mathbf{PL}^{\otimes_n^k}$-formulas. -/
def inqLGenTensor (P : Type u) : Set (PLGenTensorFormula P) := {α | α.SupportValid.{u, w}}
lemma inqLGenTensor_def (P : Type u) :
    inqLGenTensor.{u, w} P = {α | α.SupportValid.{u, w}} := rfl
@[simp, grind =] lemma mem_inqLGenTensor_iff {P : Type u} {α : PLGenTensorFormula P} :
    α ∈ inqLGenTensor.{u, w} P ↔ α.SupportValid.{u, w} := Iff.rfl

end SupportSemantics
end PLGenTensorFormula

namespace PLTensorFormula
section Embed
variable {P : Type u}

/-- Embedding of $\mathbf{PL}^\otimes$ into $\mathbf{PL}^{\otimes_n^k}$. -/
def toPLGenTensor (α : PLTensorFormula P) : PLGenTensorFormula P :=
  PLGenTensorFormula.ofPLTensor α
lemma toPLGenTensor_def (α : PLTensorFormula P) :
    α.toPLGenTensor = PLGenTensorFormula.ofPLTensor α := rfl
@[simp] theorem supports_toPLGenTensor_iff (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (α : PLTensorFormula P) : α.toPLGenTensor.Supports M s ↔ α.Supports M s :=
  PLGenTensorFormula.supports_ofPLTensor_iff M s α

end Embed
end PLTensorFormula

/-! ### Correspondence Between $\mathbf{KhL}^{\otimes_n^k}$ and $\mathbf{InqL}^{\otimes_n^k}$ -/

namespace PLGenTensorFormula
section ModelStateT
variable {P : Type u}

/-- State-resolution correspondence: `M, s ⊩ α` iff there exists a uniform resolution
`r : α.ResolutionSpace` resolving `α` at every world in `s` (without assuming `[Infinite P]`). -/
theorem supports_iff_exists_resolution (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (α : PLGenTensorFormula P) :
    α.Supports M s ↔ ∃ r : α.ResolutionSpace, ∀ v ∈ s, r ∈ α.resolution M v := by
  classical
  induction α generalizing s with
  | var p => exact ⟨fun h ↦ ⟨PUnit.unit, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | bot =>
    rw [supports_bot, Set.eq_empty_iff_forall_notMem]
    change (∀ v ∈ s, False) ↔ ∃ _ : PUnit.{u + 1}, ∀ v ∈ s, False
    exact ⟨fun h ↦ ⟨PUnit.unit, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | and _ _ ih₁ ih₂ =>
    rw [supports_and, ih₁ s, ih₂ s]
    exact ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨(a, b), fun v hv ↦ ⟨ha v hv, hb v hv⟩⟩,
      fun ⟨⟨a, b⟩, hab⟩ ↦ ⟨⟨a, fun v hv ↦ (hab v hv).1⟩, ⟨b, fun v hv ↦ (hab v hv).2⟩⟩⟩
  | or α β ih₁ ih₂ =>
    rw [supports_or, ih₁ s, ih₂ s]
    refine ⟨fun h ↦ h.elim (fun ⟨a, ha⟩ ↦ ⟨Sum.inl a, fun v hv ↦ Or.inl ⟨a, ha v hv, rfl⟩⟩)
        (fun ⟨b, hb⟩ ↦ ⟨Sum.inr b, fun v hv ↦ Or.inr ⟨b, hb v hv, rfl⟩⟩),
      fun ⟨r, hr⟩ ↦ ?_⟩
    cases r with
    | inl a =>
      refine Or.inl ⟨a, fun v hv ↦ ?_⟩
      rcases hr v hv with ⟨a', ha', heq⟩ | ⟨_, _, heq⟩
      · cases Sum.inl.inj heq; exact ha'
      · cases heq
    | inr b =>
      refine Or.inr ⟨b, fun v hv ↦ ?_⟩
      rcases hr v hv with ⟨_, _, heq⟩ | ⟨b', hb', heq⟩
      · cases heq
      · cases Sum.inr.inj heq; exact hb'
  | imp α β ih₁ ih₂ =>
    rw [supports_imp]
    refine ⟨fun h ↦ ?_, fun ⟨f, hf⟩ t hts ht ↦ ?_⟩
    · have hex : ∀ a : α.ResolutionSpace, ∃ b : β.ResolutionSpace,
          ∀ v ∈ {v ∈ s | a ∈ α.resolution M v}, b ∈ β.resolution M v := fun a ↦
        (ih₂ _).mp (h {v ∈ s | a ∈ α.resolution M v} (fun _ hv ↦ hv.1)
          ((ih₁ _).mpr ⟨a, fun _ hv ↦ hv.2⟩))
      refine ⟨fun a ↦ (hex a).choose, fun v hv a ha ↦ ?_⟩
      exact (hex a).choose_spec v ⟨hv, ha⟩
    · obtain ⟨a, ha⟩ := (ih₁ t).mp ht
      exact (ih₂ t).mpr ⟨f a, fun v hv ↦ hf v (hts hv) (ha v hv)⟩
  | genTensor n k hn hk₁ hk₂ args ih =>
    rw [supports_genTensor]
    refine ⟨fun ⟨ts, hsub, hsupp, hcov⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
    · have hres : ∀ i : Fin n, ∃ ri : (args i).ResolutionSpace,
          ∀ v ∈ ts i, ri ∈ (args i).resolution M v := fun i ↦ (ih i (ts i)).mp (hsupp i)
      let r : ∀ i : Fin n, (args i).ResolutionSpace := fun i ↦ (hres i).choose
      refine ⟨r, fun v hv ↦ (hcov v hv).trans (Set.ncard_le_ncard (fun i hi ↦ ?_)
        (Set.toFinite _))⟩
      exact (hres i).choose_spec v hi
    · let ts : Fin n → Set M.World := fun i ↦ {v ∈ s | r i ∈ (args i).resolution M v}
      refine ⟨ts, fun _ _ hv ↦ hv.1, fun i ↦ (ih i (ts i)).mpr ⟨r i, fun _ hv ↦ hv.2⟩,
        fun w hw ↦ ?_⟩
      exact (hr w hw).trans (Set.ncard_le_ncard (fun i hi ↦ ⟨hw, hi⟩) (Set.toFinite _))

end ModelStateT
end PLGenTensorFormula

namespace PALKhPiGenFormula
section ModelStateT
variable {P : Type u}

/-- Model-level satisfaction $\mathcal{M} \vDash \varphi$ for $\mathbf{PALKh\Pi G}$. -/
def ModelSatisfies (M : EpistemicModel.{u, w} P) (φ : PALKhPiGenFormula P) : Prop :=
  ∀ x : M.World, φ.Satisfies M x
lemma modelSatisfies_def (M : EpistemicModel.{u, w} P) (φ : PALKhPiGenFormula P) :
    φ.ModelSatisfies M = ∀ x : M.World, φ.Satisfies M x := rfl

/-- Semantic entailment $\Gamma \vDash \varphi$ for $\mathbf{PALKh\Pi G}$. -/
def Entails {P : Type u} (Γ : Set (PALKhPiGenFormula P)) (φ : PALKhPiGenFormula P) : Prop :=
  ∀ (M : EpistemicModel.{u, w} P) (x : M.World), (∀ γ ∈ Γ, γ.Satisfies M x) → φ.Satisfies M x
lemma entails_def {P : Type u} (Γ : Set (PALKhPiGenFormula P)) (φ : PALKhPiGenFormula P) :
    Entails.{u, w} Γ φ =
      ∀ (M : EpistemicModel.{u, w} P) (x : M.World),
        (∀ γ ∈ Γ, γ.Satisfies M x) → φ.Satisfies M x := rfl

/-- Generalized know-how logic $\mathbf{KhL}^{\otimes_n^k} =
\{\alpha \in \mathbf{PL}^{\otimes_n^k} \mid \vDash \mathsf{Kh}\,\alpha\}$. -/
def khLGenTensor (P : Type u) : Set (PLGenTensorFormula P) :=
  {α | (PALKhPiGenFormula.kh α).Valid.{u, w}}
lemma khLGenTensor_def (P : Type u) :
    khLGenTensor.{u, w} P = {α | (PALKhPiGenFormula.kh α).Valid.{u, w}} := rfl
@[simp, grind =] lemma mem_khLGenTensor_iff {P : Type u} {α : PLGenTensorFormula P} :
    α ∈ khLGenTensor.{u, w} P ↔ (PALKhPiGenFormula.kh α).Valid.{u, w} := Iff.rfl

/-- `Kh α` is world-independent in $\mathbf{PALKh\Pi G}$. -/
theorem modelSatisfies_kh_iff_satisfies (M : EpistemicModel.{u, w} P) (w : M.World)
    (α : PLGenTensorFormula P) : (kh α).ModelSatisfies M ↔ (kh α).Satisfies M w :=
  ⟨fun h ↦ h w, fun h _ ↦ h⟩

/-- **Proposition (`\label{prop.modelstateT}`)**: Pointed know-how satisfaction of `Kh α`
coincides with support of `α` on the full world set `Set.univ` (proved without `[Infinite P]`). -/
theorem satisfies_kh_iff_supports_univ (M : EpistemicModel.{u, w} P) (w : M.World)
    (α : PLGenTensorFormula P) :
    (PALKhPiGenFormula.kh α).Satisfies M w ↔ α.Supports M Set.univ := by
  rw [satisfies_kh, PLGenTensorFormula.supports_iff_exists_resolution]
  exact exists_congr fun _ ↦ ⟨fun h v _ ↦ h v, fun h v ↦ h v (Set.mem_univ v)⟩

/-- Model-level satisfaction of `Kh α` coincides with support of `α` on `Set.univ`. -/
theorem modelSatisfies_kh_iff_supports_univ (M : EpistemicModel.{u, w} P)
    (α : PLGenTensorFormula P) :
    (kh α).ModelSatisfies M ↔ α.Supports M Set.univ := by
  obtain ⟨w⟩ := M.nonempty
  rw [modelSatisfies_kh_iff_satisfies M w α, satisfies_kh_iff_supports_univ]

/-- For a non-empty state `s`, support of `α` at `s` coincides with `Kh α` on
`M.restrict s hs`. -/
theorem supports_iff_restrict_modelSatisfies_kh (M : EpistemicModel.{u, w} P)
    {s : Set M.World} (hs : s.Nonempty) (α : PLGenTensorFormula P) :
    α.Supports M s ↔ (kh α).ModelSatisfies (M.restrict s hs) := by
  rw [modelSatisfies_kh_iff_supports_univ, PLGenTensorFormula.supports_restrict_univ_iff]

/-- Validity of `Kh α` coincides with support validity of `α`. -/
theorem valid_kh_iff_supportValid (α : PLGenTensorFormula P) :
    (PALKhPiGenFormula.kh α).Valid.{u, w} ↔ α.SupportValid.{u, w} := by
  refine ⟨fun h M s ↦ ?_, fun h M w ↦ (satisfies_kh_iff_supports_univ M w α).mpr (h M Set.univ)⟩
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
  · exact PLGenTensorFormula.Supports.empty M α
  · rw [← PLGenTensorFormula.supports_restrict_univ_iff M ⟨x, hx⟩ α,
      ← satisfies_kh_iff_supports_univ (M.restrict s ⟨x, hx⟩) ⟨x, hx⟩ α]
    exact h (M.restrict s ⟨x, hx⟩) ⟨x, hx⟩

/-- Entailment equivalence between `Kh`-formulas and generalized tensor support entailment. -/
theorem khEntails_iff_supportsEntails (Γ : Set (PLGenTensorFormula P))
    (α : PLGenTensorFormula P) :
    (∀ (M : EpistemicModel.{u, w} P) (w : M.World),
      (∀ γ ∈ Γ, (PALKhPiGenFormula.kh γ).Satisfies M w) →
      (PALKhPiGenFormula.kh α).Satisfies M w) ↔
      PLGenTensorFormula.SupportsEntails.{u, w} Γ α := by
  refine ⟨fun h M s hΓ ↦ ?_, fun h M w hΓ ↦ ?_⟩
  · rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · exact PLGenTensorFormula.Supports.empty M α
    · rw [← PLGenTensorFormula.supports_restrict_univ_iff M ⟨x, hx⟩ α,
        ← satisfies_kh_iff_supports_univ (M.restrict s ⟨x, hx⟩) ⟨x, hx⟩ α]
      refine h (M.restrict s ⟨x, hx⟩) ⟨x, hx⟩ fun γ hγ ↦ ?_
      exact (satisfies_kh_iff_supports_univ (M.restrict s ⟨x, hx⟩) ⟨x, hx⟩ γ).mpr
        ((PLGenTensorFormula.supports_restrict_univ_iff M ⟨x, hx⟩ γ).mpr (hΓ γ hγ))
  · rw [satisfies_kh_iff_supports_univ]
    exact h M Set.univ fun γ hγ ↦ (satisfies_kh_iff_supports_univ M w γ).mp (hΓ γ hγ)

/-- Set-image formulation of entailment equivalence between $\mathbf{InqL}^{\otimes_n^k}$ and
$\mathbf{KhL}^{\otimes_n^k}$. -/
theorem supportsEntails_iff_khEntails (Γ : Set (PLGenTensorFormula P))
    (α : PLGenTensorFormula P) :
    PLGenTensorFormula.SupportsEntails.{u, w} Γ α ↔
      Entails.{u, w} (kh '' Γ) (kh α) := by
  rw [← khEntails_iff_supportsEntails]
  exact ⟨fun h M w hΓ ↦ h M w fun γ hγ ↦ hΓ (kh γ) ⟨γ, hγ, rfl⟩,
    fun h M w hΓ ↦ h M w fun _ ⟨γ, hγ, heq⟩ ↦ heq ▸ hΓ γ hγ⟩

/-- Equality of generalized know-how logic and generalized tensor inquisitive logic:
$\mathbf{KhL}^{\otimes_n^k} = \mathbf{InqL}^{\otimes_n^k}$. -/
theorem khLGenTensor_eq_inqLGenTensor :
    khLGenTensor.{u, w} P = PLGenTensorFormula.inqLGenTensor.{u, w} P := by
  ext α; exact valid_kh_iff_supportValid α

end ModelStateT
end PALKhPiGenFormula

/-! ### Embedding of `IntFormula` and Realizations (`def.RR`) -/

section IntFormulaEmbedding
variable {P : Type u}

/-- Embedding of intuitionistic / inquisitive formulas `IntFormula P` into
`PLGenTensorFormula P`. -/
def IntFormula.toPLGenTensor : IntFormula P → PLGenTensorFormula P
  | .var p => .var p
  | .bot => .bot
  | .and φ ψ => (IntFormula.toPLGenTensor φ).and (IntFormula.toPLGenTensor ψ)
  | .or φ ψ => (IntFormula.toPLGenTensor φ).or (IntFormula.toPLGenTensor ψ)
  | .imp φ ψ => (IntFormula.toPLGenTensor φ).imp (IntFormula.toPLGenTensor ψ)

@[simp, grind =] lemma IntFormula.toPLGenTensor_var (p : P) :
    IntFormula.toPLGenTensor (.var p) = .var p := rfl
@[simp, grind =] lemma IntFormula.toPLGenTensor_bot :
    IntFormula.toPLGenTensor (.bot : IntFormula P) = .bot := rfl
@[simp, grind =] lemma IntFormula.toPLGenTensor_and (φ ψ : IntFormula P) :
    IntFormula.toPLGenTensor (φ.and ψ) =
      (IntFormula.toPLGenTensor φ).and (IntFormula.toPLGenTensor ψ) := rfl
@[simp, grind =] lemma IntFormula.toPLGenTensor_or (φ ψ : IntFormula P) :
    IntFormula.toPLGenTensor (φ.or ψ) =
      (IntFormula.toPLGenTensor φ).or (IntFormula.toPLGenTensor ψ) := rfl
@[simp, grind =] lemma IntFormula.toPLGenTensor_imp (φ ψ : IntFormula P) :
    IntFormula.toPLGenTensor (φ.imp ψ) =
      (IntFormula.toPLGenTensor φ).imp (IntFormula.toPLGenTensor ψ) := rfl
@[simp, grind =] lemma IntFormula.toPLGenTensor_neg (φ : IntFormula P) :
    IntFormula.toPLGenTensor φ.neg = (IntFormula.toPLGenTensor φ).neg := rfl
@[simp, grind =] lemma IntFormula.toPLGenTensor_top :
    IntFormula.toPLGenTensor (.top : IntFormula P) = PLGenTensorFormula.top := rfl
@[simp, grind =] lemma IntFormula.toPLGenTensor_biimp (φ ψ : IntFormula P) :
    IntFormula.toPLGenTensor (φ.biimp ψ) =
      (IntFormula.toPLGenTensor φ).biimp (IntFormula.toPLGenTensor ψ) := rfl

/-- Embedding of `IntFormula P` into `PLTensorFormula P`. -/
def IntFormula.toPLTensor : IntFormula P → PLTensorFormula P
  | .var p => .var p
  | .bot => .bot
  | .and φ ψ => (IntFormula.toPLTensor φ).and (IntFormula.toPLTensor ψ)
  | .or φ ψ => (IntFormula.toPLTensor φ).or (IntFormula.toPLTensor ψ)
  | .imp φ ψ => (IntFormula.toPLTensor φ).imp (IntFormula.toPLTensor ψ)

@[simp] lemma toPLGenTensor_toPLTensor (φ : IntFormula P) :
    (IntFormula.toPLTensor φ).toPLGenTensor = IntFormula.toPLGenTensor φ := by
  induction φ with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ =>
    change (PLGenTensorFormula.ofPLTensor _).and (PLGenTensorFormula.ofPLTensor _) = _
    rw [← PLTensorFormula.toPLGenTensor_def, ← PLTensorFormula.toPLGenTensor_def, ih₁, ih₂]; rfl
  | or _ _ ih₁ ih₂ =>
    change (PLGenTensorFormula.ofPLTensor _).or (PLGenTensorFormula.ofPLTensor _) = _
    rw [← PLTensorFormula.toPLGenTensor_def, ← PLTensorFormula.toPLGenTensor_def, ih₁, ih₂]; rfl
  | imp _ _ ih₁ ih₂ =>
    change (PLGenTensorFormula.ofPLTensor _).imp (PLGenTensorFormula.ofPLTensor _) = _
    rw [← PLTensorFormula.toPLGenTensor_def, ← PLTensorFormula.toPLGenTensor_def, ih₁, ih₂]; rfl

/-- Support semantics of `IntFormula.toPLGenTensor φ` on `teamEpistemicModel P` coincides with
`IntFormula.TeamModels`. -/
theorem supports_toPLGenTensor_teamEpistemicModel_iff (t : PropTeam P) (φ : IntFormula P) :
    (IntFormula.toPLGenTensor φ).Supports (PLTensorFormula.teamEpistemicModel P) t ↔
      φ.TeamModels t := by
  induction φ generalizing t with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ t) (ih₂ t)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ t) (ih₂ t)
  | imp _ _ ih₁ ih₂ =>
    change (∀ u ⊆ t, _) ↔ (∀ u ⊆ t, _)
    exact forall₂_congr fun u _ ↦ imp_congr (ih₁ u) (ih₂ u)

/-- Support semantics of `IntFormula.toPLGenTensor φ` on an arbitrary epistemic model `M` and
state `s` reduces to `IntFormula.TeamModels` on the image team of `s`. -/
theorem supports_iff_teamModels_of_toPLGenTensor (M : EpistemicModel.{u, w} P)
    (s : Set M.World) (φ : IntFormula P) :
    (IntFormula.toPLGenTensor φ).Supports M s ↔
      φ.TeamModels
        ((fun (x : M.World) (p : P) ↦
          @decide (x ∈ M.val p) (Classical.propDecidable _)) '' s) := by
  let π : M.World → PropAssignment P :=
    fun x p ↦ @decide (x ∈ M.val p) (Classical.propDecidable _)
  induction φ generalizing s with
  | var p =>
    simp only [IntFormula.toPLGenTensor_var, PLGenTensorFormula.supports_var,
      IntFormula.teamModels_var, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact forall_congr' fun x ↦ imp_congr_right fun _ ↦
      (@decide_eq_true_iff (x ∈ M.val p) (Classical.propDecidable _)).symm
  | bot => simp [Set.image_eq_empty]
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ s) (ih₂ s)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ s) (ih₂ s)
  | imp _ _ ih₁ ih₂ =>
    simp only [IntFormula.toPLGenTensor_imp, PLGenTensorFormula.supports_imp,
      IntFormula.teamModels_imp, ih₁, ih₂]
    refine ⟨fun h u hu hφ ↦ ?_, fun h t ht hφ ↦ h (π '' t) (Set.image_mono ht) hφ⟩
    have himg : π '' (s ∩ π ⁻¹' u) = u := by
      rw [Set.image_inter_preimage, Set.inter_eq_right.mpr hu]
    rw [← himg] at hφ ⊢
    exact h (s ∩ π ⁻¹' u) Set.inter_subset_left hφ

/-- Flatness of standard (`IsStandard`) `IntFormula` formulas under
`PLGenTensorFormula.Supports`. -/
theorem supports_toPLGenTensor_of_isStandard (M : EpistemicModel.{u, w} P) (s : Set M.World)
    {φ : IntFormula P} (hφ : φ.IsStandard) :
    (IntFormula.toPLGenTensor φ).Supports M s ↔
      ∀ w ∈ s, (IntFormula.toPLGenTensor φ).Supports M {w} := by
  rw [supports_iff_teamModels_of_toPLGenTensor, hφ.teamModels_iff_forall_singleton]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun w _ ↦ ?_
  rw [supports_iff_teamModels_of_toPLGenTensor, Set.image_singleton]

/-- Support semantics of `IntFormula.listOr l` for any non-empty list `l`. -/
theorem supports_toPLGenTensor_listOr_iff (M : EpistemicModel.{u, w} P) (s : Set M.World)
    {l : List (IntFormula P)} (hl : l ≠ []) :
    (IntFormula.toPLGenTensor (IntFormula.listOr l)).Supports M s ↔
      ∃ φ ∈ l, (IntFormula.toPLGenTensor φ).Supports M s := by
  induction l with
  | nil => exact absurd rfl hl
  | cons _ as ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      rw [IntFormula.listOr_cons_cons, IntFormula.toPLGenTensor_or,
        PLGenTensorFormula.supports_or, ih (List.cons_ne_nil b bs)]
      simp

end IntFormulaEmbedding

namespace PLGenTensorFormula
section Realizations
variable {P : Type u}

/-- Finite conjunction over a list of `IntFormula P` formulas. -/
def intListAnd : List (IntFormula P) → IntFormula P
  | [] => .top
  | φ :: fs => φ.and (intListAnd fs)

@[simp, grind =] lemma intListAnd_nil :
    (intListAnd ([] : List (IntFormula P))) = .top := rfl
@[simp, grind =] lemma intListAnd_cons (φ : IntFormula P) (fs : List (IntFormula P)) :
    intListAnd (φ :: fs) = φ.and (intListAnd fs) := rfl

lemma isStandard_intListAnd {l : List (IntFormula P)} :
    (intListAnd l).IsStandard ↔ ∀ φ ∈ l, φ.IsStandard := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih]

lemma supports_toPLGenTensor_intListAnd (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (l : List (IntFormula P)) :
    (IntFormula.toPLGenTensor (intListAnd l)).Supports M s ↔
      ∀ φ ∈ l, (IntFormula.toPLGenTensor φ).Supports M s := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih]

/-- Implication realization list `{⋀_{ρ ∈ l₁} (ρ → f ρ) | f : l₁ → l₂}` (`def.RR`). -/
def impRealizations (l₁ l₂ : List (IntFormula P)) : List (IntFormula P) :=
  match l₁ with
  | [] => [.top]
  | ρ :: l₁' => l₂.flatMap fun σ ↦
      (impRealizations l₁' l₂).map fun rest ↦ (ρ.imp σ).and rest

lemma impRealizations_ne_nil {l₁ l₂ : List (IntFormula P)} (hl₂ : l₂ ≠ []) :
    impRealizations l₁ l₂ ≠ [] := by
  induction l₁ with
  | nil => simp [impRealizations]
  | cons _ _ ih =>
    cases l₂ with
    | nil => exact absurd rfl hl₂
    | cons _ _ => simp [impRealizations, ih]

lemma isStandard_impRealizations {l₁ l₂ : List (IntFormula P)}
    (h₁ : ∀ ρ ∈ l₁, ρ.IsStandard) (h₂ : ∀ σ ∈ l₂, σ.IsStandard) :
    ∀ γ ∈ impRealizations l₁ l₂, γ.IsStandard := by
  induction l₁ with
  | nil =>
    intro γ hγ; simp only [impRealizations, List.mem_singleton] at hγ
    exact hγ ▸ IntFormula.isStandard_top
  | cons ρ l₁' ih =>
    intro γ hγ
    simp only [impRealizations, List.mem_flatMap, List.mem_map] at hγ
    rcases hγ with ⟨σ, hσ, rest, hrest, rfl⟩
    exact ⟨⟨h₁ ρ List.mem_cons_self, h₂ σ hσ⟩,
      ih (fun _ hr ↦ h₁ _ (List.mem_cons_of_mem ρ hr)) _ hrest⟩

private lemma exists_mem_impRealizations_supports_iff (M : EpistemicModel.{u, w} P)
    (s : Set M.World) (l₁ l₂ : List (IntFormula P)) :
    (∃ γ ∈ impRealizations l₁ l₂, (IntFormula.toPLGenTensor γ).Supports M s) ↔
      ∀ ρ ∈ l₁, ∃ σ ∈ l₂, (IntFormula.toPLGenTensor (ρ.imp σ)).Supports M s := by
  induction l₁ with
  | nil => simp [impRealizations]
  | cons ρ l₁' ih =>
    simp only [impRealizations, List.mem_flatMap, List.mem_map, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨_, ⟨σ, hσ, rest, hrest, rfl⟩, hsupp⟩
      rw [IntFormula.toPLGenTensor_and, supports_and] at hsupp
      exact ⟨⟨σ, hσ, hsupp.1⟩, ih.mp ⟨rest, hrest, hsupp.2⟩⟩
    · rintro ⟨⟨σ, hσ, himp⟩, hrest⟩
      obtain ⟨rest, hrest_mem, hrest_supp⟩ := ih.mpr hrest
      refine ⟨(ρ.imp σ).and rest, ⟨σ, hσ, rest, hrest_mem, rfl⟩, ?_⟩
      rw [IntFormula.toPLGenTensor_and, supports_and]
      exact ⟨himp, hrest_supp⟩

private lemma supports_toPLGenTensor_imp_listOr_iff (M : EpistemicModel.{u, w} P)
    (s : Set M.World) {l₁ l₂ : List (IntFormula P)} (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ [])
    (hstd : ∀ ρ ∈ l₁, ρ.IsStandard) :
    ((IntFormula.toPLGenTensor (IntFormula.listOr l₁)).imp
      (IntFormula.toPLGenTensor (IntFormula.listOr l₂))).Supports M s ↔
      ∃ γ ∈ impRealizations l₁ l₂, (IntFormula.toPLGenTensor γ).Supports M s := by
  rw [exists_mem_impRealizations_supports_iff, supports_imp]
  simp only [supports_toPLGenTensor_listOr_iff _ _ hl₁,
    supports_toPLGenTensor_listOr_iff _ _ hl₂]
  constructor
  · intro h ρ hρ
    let t_ρ : Set M.World := {w ∈ s | (IntFormula.toPLGenTensor ρ).Supports M {w}}
    have ht_supp : (IntFormula.toPLGenTensor ρ).Supports M t_ρ :=
      (supports_toPLGenTensor_of_isStandard M t_ρ (hstd ρ hρ)).mpr fun _ hw ↦ hw.2
    obtain ⟨σ, hσ, hσ_supp⟩ := h t_ρ (fun _ hw ↦ hw.1) ⟨ρ, hρ, ht_supp⟩
    exact ⟨σ, hσ, fun t hts htρ ↦
      hσ_supp.anti fun w hwt ↦ ⟨hts hwt, htρ.anti (Set.singleton_subset_iff.mpr hwt)⟩⟩
  · intro h t hts ⟨ρ, hρ, htρ⟩
    obtain ⟨σ, hσ, hσ_imp⟩ := h ρ hρ
    exact ⟨σ, hσ, hσ_imp t hts htρ⟩

/-- Enumerate all `Fin n`-tuples with entries drawn from `Ls i`. -/
def allTupleLists : (n : ℕ) → (Fin n → List (IntFormula P)) → List (Fin n → IntFormula P)
  | 0, _ => [Fin.elim0]
  | n + 1, Ls =>
      (Ls 0).flatMap fun head ↦
        (allTupleLists n (Fin.tail Ls)).map fun tail ↦
          Fin.cons head tail

lemma mem_allTupleLists_iff {n : ℕ} (Ls : Fin n → List (IntFormula P))
    (ρs : Fin n → IntFormula P) :
    ρs ∈ allTupleLists n Ls ↔ ∀ i : Fin n, ρs i ∈ Ls i := by
  induction n with
  | zero =>
    simp only [allTupleLists, List.mem_singleton]
    exact ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ funext fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    simp only [allTupleLists, List.mem_flatMap, List.mem_map]
    refine ⟨?_, fun h ↦ ⟨ρs 0, h 0, Fin.tail ρs, (ih _ _).mpr fun j ↦ h j.succ,
      Fin.cons_self_tail ρs⟩⟩
    rintro ⟨head, hhead, tail, htail, rfl⟩
    exact Fin.cases hhead (fun j ↦ (ih _ _).mp htail j)

lemma allTupleLists_ne_nil {n : ℕ} {Ls : Fin n → List (IntFormula P)}
    (h : ∀ i : Fin n, Ls i ≠ []) : allTupleLists n Ls ≠ [] := by
  induction n with
  | zero => simp [allTupleLists]
  | succ m ih =>
    have h0 : Ls 0 ≠ [] := h 0
    have htail : allTupleLists m (Fin.tail Ls) ≠ [] := ih fun j ↦ h j.succ
    cases hL : Ls 0 with
    | nil => exact absurd hL h0
    | cons head _ =>
      cases hT : allTupleLists m (Fin.tail Ls) with
      | nil => exact absurd hT htail
      | cons tail _ =>
        intro heq
        have hmem : Fin.cons head tail ∈ allTupleLists (m + 1) Ls := by
          rw [allTupleLists, hL, hT]; simp
        rw [heq] at hmem; cases hmem

/-- Single realization $\neg \bigwedge_{|I|=k} \neg \bigwedge_{i \in I} \rho_i$ for a generalized
tensor tuple `ρs : Fin n → IntFormula P` (`def.RR`). -/
noncomputable def genTensorRealization (n k : ℕ) (ρs : Fin n → IntFormula P) : IntFormula P :=
  (intListAnd (((Finset.univ : Finset (Fin n)).powersetCard k).toList.map fun I ↦
    (intListAnd (I.toList.map ρs)).neg)).neg

lemma isStandard_genTensorRealization (n k : ℕ) {ρs : Fin n → IntFormula P}
    (h : ∀ i : Fin n, (ρs i).IsStandard) : (genTensorRealization n k ρs).IsStandard := by
  rw [genTensorRealization, IntFormula.isStandard_neg, isStandard_intListAnd]
  intro φ hφ
  rcases List.mem_map.mp hφ with ⟨I, _, rfl⟩
  rw [IntFormula.isStandard_neg, isStandard_intListAnd]
  intro ψ hψ
  rcases List.mem_map.mp hψ with ⟨i, _, rfl⟩
  exact h i

lemma supports_toPLGenTensor_genTensorRealization_iff (M : EpistemicModel.{u, w} P)
    (s : Set M.World) (n k : ℕ) (ρs : Fin n → IntFormula P) :
    (IntFormula.toPLGenTensor (genTensorRealization n k ρs)).Supports M s ↔
      ∀ w ∈ s, ∃ I : Finset (Fin n), I.card = k ∧
        ∀ i ∈ I, (IntFormula.toPLGenTensor (ρs i)).Supports M {w} := by
  rw [genTensorRealization, IntFormula.toPLGenTensor_neg, supports_neg_iff_forall_singleton]
  refine forall₂_congr fun w _ ↦ ?_
  rw [supports_toPLGenTensor_intListAnd]
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_powersetCard, Finset.subset_univ,
    true_and]
  constructor
  · intro h
    by_contra hno
    apply h
    intro φ ⟨I, hIc, hφ⟩
    subst hφ
    rw [IntFormula.toPLGenTensor_neg, supports_neg_iff_forall_singleton]
    intro u hu hsupp
    rcases Set.mem_singleton_iff.mp hu with rfl
    rw [supports_toPLGenTensor_intListAnd] at hsupp
    exact hno ⟨I, hIc, fun i hi ↦
      hsupp (ρs i) (List.mem_map_of_mem (Finset.mem_toList.mpr hi))⟩
  · rintro ⟨I, hIc, hI⟩ hall
    have hneg := hall (intListAnd (I.toList.map ρs)).neg ⟨I, hIc, rfl⟩
    rw [IntFormula.toPLGenTensor_neg, supports_neg_iff_forall_singleton] at hneg
    apply hneg w (Set.mem_singleton w)
    rw [supports_toPLGenTensor_intListAnd]
    intro φ hφ
    rcases List.mem_map.mp hφ with ⟨i, hi, rfl⟩
    exact hI i (Finset.mem_toList.mp hi)

/-- Realizations $\mathcal{R}(\alpha)$ (`def.RR`) of a $\mathbf{PL}^{\otimes_n^k}$-formula as a
non-empty list of standard `IntFormula P` formulas. -/
noncomputable def realizations : PLGenTensorFormula P → List (IntFormula P)
  | var p => [.var p]
  | bot => [.bot]
  | and α β => α.realizations.flatMap fun ρ ↦ β.realizations.map fun σ ↦ ρ.and σ
  | or α β => α.realizations ++ β.realizations
  | imp α β => impRealizations α.realizations β.realizations
  | genTensor n k _ _ _ args =>
      (allTupleLists n fun i ↦ (args i).realizations).map (genTensorRealization n k)

@[simp] lemma realizations_var (p : P) : (var p).realizations = [.var p] := rfl
@[simp] lemma realizations_bot : (bot : PLGenTensorFormula P).realizations = [.bot] := rfl
@[simp] lemma realizations_and (α β : PLGenTensorFormula P) :
    (α.and β).realizations =
      α.realizations.flatMap fun ρ ↦ β.realizations.map fun σ ↦ ρ.and σ := rfl
@[simp] lemma realizations_or (α β : PLGenTensorFormula P) :
    (α.or β).realizations = α.realizations ++ β.realizations := rfl
@[simp] lemma realizations_imp (α β : PLGenTensorFormula P) :
    (α.imp β).realizations = impRealizations α.realizations β.realizations := rfl
@[simp] lemma realizations_genTensor (n k : ℕ) (hn : 2 ≤ n) (hk₁ : 1 ≤ k) (hk₂ : k ≤ n)
    (args : Fin n → PLGenTensorFormula P) :
    (genTensor n k hn hk₁ hk₂ args).realizations =
      (allTupleLists n fun i ↦ (args i).realizations).map (genTensorRealization n k) := rfl

/-- Every formula `α : PLGenTensorFormula P` has a non-empty list of realizations. -/
theorem realizations_ne_nil (α : PLGenTensorFormula P) : α.realizations ≠ [] := by
  induction α with
  | var _ | bot => simp
  | and α β ih₁ ih₂ =>
    cases h₁ : α.realizations with
    | nil => exact absurd h₁ ih₁
    | cons _ _ =>
      cases h₂ : β.realizations with
      | nil => exact absurd h₂ ih₂
      | cons _ _ => simp [h₁, h₂]
  | or α _ ih₁ _ => simp [ih₁]
  | imp _ _ _ ih₂ => exact impRealizations_ne_nil ih₂
  | genTensor _ _ _ _ _ _ ih =>
    simp [realizations_genTensor, List.map_eq_nil_iff, allTupleLists_ne_nil ih]

/-- Every realization `ρ ∈ α.realizations` is standard (disjunction-free). -/
theorem isStandard_of_mem_realizations {α : PLGenTensorFormula P} {ρ : IntFormula P}
    (h : ρ ∈ α.realizations) : ρ.IsStandard := by
  induction α generalizing ρ with
  | var _ | bot => simp only [realizations, List.mem_singleton] at h; exact h ▸ trivial
  | and _ _ ih₁ ih₂ =>
    simp only [realizations_and, List.mem_flatMap, List.mem_map] at h
    rcases h with ⟨ρ₁, h₁, ρ₂, h₂, rfl⟩
    exact ⟨ih₁ h₁, ih₂ h₂⟩
  | or _ _ ih₁ ih₂ =>
    simp only [realizations_or, List.mem_append] at h
    exact h.elim ih₁ ih₂
  | imp _ _ ih₁ ih₂ => exact isStandard_impRealizations (fun _ ↦ ih₁) (fun _ ↦ ih₂) ρ h
  | genTensor n k hn hk₁ hk₂ args ih =>
    simp only [realizations_genTensor, List.mem_map] at h
    rcases h with ⟨ρs, hρs, rfl⟩
    exact isStandard_genTensorRealization n k fun i ↦
      ih i ((mem_allTupleLists_iff _ _).mp hρs i)

end Realizations

/-! ### Inquisitive Normal Form (`prop.INF`) and Equal Expressivity -/

section NormalForm
variable {P : Type u}

/-- **Proposition (`\label{prop.INF}`)**: `M, s ⊩ α` iff some realization `ρ ∈ α.realizations`
is supported at `M, s`. -/
theorem supports_iff_exists_mem_realizations (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (α : PLGenTensorFormula P) :
    α.Supports M s ↔ ∃ ρ ∈ α.realizations, (IntFormula.toPLGenTensor ρ).Supports M s := by
  classical
  induction α generalizing s with
  | var _ | bot => simp
  | and α β ih₁ ih₂ =>
    rw [supports_and, ih₁ s, ih₂ s]
    simp only [realizations_and, List.mem_flatMap, List.mem_map]
    refine ⟨fun ⟨⟨ρ, hρ, h₁⟩, ⟨σ, hσ, h₂⟩⟩ ↦
        ⟨ρ.and σ, ⟨ρ, hρ, σ, hσ, rfl⟩, ⟨h₁, h₂⟩⟩,
      fun ⟨_, ⟨ρ, hρ, σ, hσ, rfl⟩, h₁, h₂⟩ ↦ ⟨⟨ρ, hρ, h₁⟩, ⟨σ, hσ, h₂⟩⟩⟩
  | or α β ih₁ ih₂ =>
    rw [supports_or, ih₁ s, ih₂ s, realizations_or]
    simp only [List.mem_append]
    exact ⟨fun h ↦ h.elim (fun ⟨ρ, hρ, h₁⟩ ↦ ⟨ρ, Or.inl hρ, h₁⟩)
        (fun ⟨σ, hσ, h₂⟩ ↦ ⟨σ, Or.inr hσ, h₂⟩),
      fun ⟨ρ, hρ, h⟩ ↦ hρ.elim (fun h₁ ↦ Or.inl ⟨ρ, h₁, h⟩) (fun h₂ ↦ Or.inr ⟨ρ, h₂, h⟩)⟩
  | imp α β ih₁ ih₂ =>
    rw [supports_imp, realizations_imp, ← supports_toPLGenTensor_imp_listOr_iff M s
      α.realizations_ne_nil β.realizations_ne_nil fun _ ↦ isStandard_of_mem_realizations]
    rw [supports_imp]
    refine forall₂_congr fun t _ ↦ imp_congr ?_ ?_
    · rw [supports_toPLGenTensor_listOr_iff M t α.realizations_ne_nil, ih₁ t]
    · rw [supports_toPLGenTensor_listOr_iff M t β.realizations_ne_nil, ih₂ t]
  | genTensor n k hn hk₁ hk₂ args ih =>
    rw [supports_genTensor_iff_exists, realizations_genTensor]
    simp only [List.mem_map]
    constructor
    · rintro ⟨ts, hsub, hsupp, hcov⟩
      have hres : ∀ i : Fin n, ∃ ρ ∈ (args i).realizations,
          (IntFormula.toPLGenTensor ρ).Supports M (ts i) := fun i ↦ (ih i (ts i)).mp (hsupp i)
      let ρs : Fin n → IntFormula P := fun i ↦ (hres i).choose
      refine ⟨genTensorRealization n k ρs, ⟨ρs, (mem_allTupleLists_iff _ _).mpr
          fun i ↦ (hres i).choose_spec.1, rfl⟩,
        (supports_toPLGenTensor_genTensorRealization_iff M s n k ρs).mpr fun w hw ↦ ?_⟩
      obtain ⟨I, hIc, hI⟩ := hcov w hw
      exact ⟨I, hIc, fun i hi ↦
        (hres i).choose_spec.2.anti (Set.singleton_subset_iff.mpr (hI i hi))⟩
    · rintro ⟨_, ⟨ρs, hρs, rfl⟩, hsupp⟩
      have hmem : ∀ i : Fin n, ρs i ∈ (args i).realizations :=
        (mem_allTupleLists_iff _ _).mp hρs
      have hcov := (supports_toPLGenTensor_genTensorRealization_iff M s n k ρs).mp hsupp
      let ts : Fin n → Set M.World :=
        fun i ↦ {w ∈ s | (IntFormula.toPLGenTensor (ρs i)).Supports M {w}}
      refine ⟨ts, fun _ _ hw ↦ hw.1, fun i ↦ (ih i (ts i)).mpr ⟨ρs i, hmem i, ?_⟩,
        fun w hw ↦ let ⟨I, hIc, hI⟩ := hcov w hw; ⟨I, hIc, fun i hi ↦ ⟨hw, hI i hi⟩⟩⟩
      exact (supports_toPLGenTensor_of_isStandard M (ts i)
        (isStandard_of_mem_realizations (hmem i))).mpr fun _ hw ↦ hw.2

/-- **Proposition (`\label{prop.INF}`)**: Every $\mathbf{PL}^{\otimes_n^k}$-formula `α` is
semantically equivalent to the finite disjunction `IntFormula.listOr α.realizations`. -/
theorem supports_iff_listOr_realizations (M : EpistemicModel.{u, w} P) (s : Set M.World)
    (α : PLGenTensorFormula P) :
    α.Supports M s ↔ (IntFormula.toPLGenTensor (IntFormula.listOr α.realizations)).Supports M s :=
  (supports_iff_exists_mem_realizations M s α).trans
    (supports_toPLGenTensor_listOr_iff M s α.realizations_ne_nil).symm

/-- Team-semantics correspondence for the inquisitive normal form
`IntFormula.listOr α.realizations`. -/
theorem teamModels_listOr_realizations_iff (t : PropTeam P) (α : PLGenTensorFormula P) :
    (IntFormula.listOr α.realizations).TeamModels t ↔
      α.Supports (PLTensorFormula.teamEpistemicModel P) t :=
  (supports_toPLGenTensor_teamEpistemicModel_iff t (IntFormula.listOr α.realizations)).symm.trans
    (supports_iff_listOr_realizations (PLTensorFormula.teamEpistemicModel P) t α).symm

/-- Team validity of `IntFormula.listOr α.realizations` implies support validity of `α` in
every world universe `w`. -/
theorem supportValid_of_forall_teamModels_listOr {α : PLGenTensorFormula P}
    (h : ∀ t : PropTeam P, (IntFormula.listOr α.realizations).TeamModels t) :
    α.SupportValid.{u, w} := fun M s ↦
  (supports_iff_listOr_realizations M s α).mpr
    ((supports_iff_teamModels_of_toPLGenTensor M s (IntFormula.listOr α.realizations)).mpr (h _))

/-- Support validity at world universe `u` coincides with propositional team validity of
`IntFormula.listOr α.realizations`. -/
theorem supportValid_iff_forall_teamModels_listOr (α : PLGenTensorFormula P) :
    α.SupportValid.{u, u} ↔
      ∀ t : PropTeam P, (IntFormula.listOr α.realizations).TeamModels t :=
  ⟨fun h t ↦ (teamModels_listOr_realizations_iff t α).mpr
      (h (PLTensorFormula.teamEpistemicModel P) t),
    supportValid_of_forall_teamModels_listOr⟩

end NormalForm
end PLGenTensorFormula

section ExpressivityEquiv
variable {P : Type u}

/-- Over `ℕ`, membership in `PLGenTensorFormula.inqLGenTensor.{0, 0} ℕ` coincides with membership
of `IntFormula.listOr α.realizations` in `inqB`. -/
theorem mem_inqLGenTensor_iff_listOr_realizations_mem_inqB (α : PLGenTensorFormula ℕ) :
    α ∈ PLGenTensorFormula.inqLGenTensor.{0, 0} ℕ ↔ IntFormula.listOr α.realizations ∈ inqB :=
  PLGenTensorFormula.supportValid_iff_forall_teamModels_listOr α

/-- **Theorem ($\mathbf{InqB} \equiv \mathbf{InqL}^{\otimes_n^k}$)** over all epistemic models and
states: `PLGenTensorFormula P` and `IntFormula P` are equally expressive. -/
theorem plGenTensor_equally_expressive_intFormula_models :
    (∀ α : PLGenTensorFormula P, ∃ φ : IntFormula P,
      ∀ (M : EpistemicModel.{u, w} P) (s : Set M.World),
        α.Supports M s ↔ (IntFormula.toPLGenTensor φ).Supports M s) ∧
    (∀ φ : IntFormula P, ∃ α : PLGenTensorFormula P,
      ∀ (M : EpistemicModel.{u, w} P) (s : Set M.World),
        (IntFormula.toPLGenTensor φ).Supports M s ↔ α.Supports M s) :=
  ⟨fun α ↦ ⟨IntFormula.listOr α.realizations,
      fun M s ↦ α.supports_iff_listOr_realizations M s⟩,
    fun φ ↦ ⟨IntFormula.toPLGenTensor φ, fun _ _ ↦ Iff.rfl⟩⟩

/-- **Theorem ($\mathbf{InqB} \equiv \mathbf{InqL}^{\otimes_n^k}$)** over all propositional teams
`PropTeam P`. -/
theorem plGenTensor_equally_expressive_intFormula_teams :
    (∀ α : PLGenTensorFormula P, ∃ φ : IntFormula P,
      ∀ t : PropTeam P, α.Supports (PLTensorFormula.teamEpistemicModel P) t ↔ φ.TeamModels t) ∧
    (∀ φ : IntFormula P, ∃ α : PLGenTensorFormula P,
      ∀ t : PropTeam P, φ.TeamModels t ↔ α.Supports (PLTensorFormula.teamEpistemicModel P) t) :=
  ⟨fun α ↦ ⟨IntFormula.listOr α.realizations,
      fun t ↦ (PLGenTensorFormula.teamModels_listOr_realizations_iff t α).symm⟩,
    fun φ ↦ ⟨IntFormula.toPLGenTensor φ,
      fun t ↦ (supports_toPLGenTensor_teamEpistemicModel_iff t φ).symm⟩⟩

/-- **Corollary**: Adding generalized tensors to $\mathbf{InqL}^\otimes$ (`PLTensorFormula`) does
not increase expressive power over epistemic models and states. -/
theorem plGenTensor_equally_expressive_plTensor_models :
    (∀ α : PLGenTensorFormula P, ∃ β : PLTensorFormula P,
      ∀ (M : EpistemicModel.{u, w} P) (s : Set M.World), α.Supports M s ↔ β.Supports M s) ∧
    (∀ β : PLTensorFormula P, ∃ α : PLGenTensorFormula P,
      ∀ (M : EpistemicModel.{u, w} P) (s : Set M.World), β.Supports M s ↔ α.Supports M s) :=
  ⟨fun α ↦ ⟨IntFormula.toPLTensor (IntFormula.listOr α.realizations), fun M s ↦ by
      rw [← PLTensorFormula.supports_toPLGenTensor_iff, toPLGenTensor_toPLTensor]
      exact α.supports_iff_listOr_realizations M s⟩,
    fun β ↦ ⟨β.toPLGenTensor, fun M s ↦ (PLTensorFormula.supports_toPLGenTensor_iff M s β).symm⟩⟩

private def depToPLTensor : DepFormula P → PLTensorFormula P
  | .var p => .var p
  | .bot => .bot
  | .top => .top
  | .and φ ψ => (depToPLTensor φ).and (depToPLTensor ψ)
  | .tensor φ ψ => (depToPLTensor φ).tensor (depToPLTensor ψ)
  | .or φ ψ => (depToPLTensor φ).or (depToPLTensor ψ)
  | .imp φ ψ => (depToPLTensor φ).imp (depToPLTensor ψ)

private lemma teamModels_iff_supports_depToPLTensor (t : PropTeam P) (d : DepFormula P) :
    d.TeamModels t ↔ (depToPLTensor d).Supports (PLTensorFormula.teamEpistemicModel P) t := by
  induction d generalizing t with
  | var _ | bot => rfl
  | top =>
    exact (iff_true_intro ((PLTensorFormula.supports_top
      (PLTensorFormula.teamEpistemicModel P) t).mpr trivial)).symm
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ t) (ih₂ t)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ t) (ih₂ t)
  | imp _ _ ih₁ ih₂ =>
    change (∀ s ⊆ t, _) ↔ (∀ s ⊆ t, _)
    exact forall₂_congr fun s _ ↦ imp_congr (ih₁ s) (ih₂ s)
  | tensor φ ψ ih₁ ih₂ =>
    refine (DepFormula.teamModels_tensor_iff_exists_subset t φ ψ).trans ?_
    change (∃ s ⊆ t, ∃ r ⊆ t, s ∪ r = t ∧ φ.TeamModels s ∧ ψ.TeamModels r) ↔
      (∃ s ⊆ t, ∃ r ⊆ t, (depToPLTensor φ).Supports (PLTensorFormula.teamEpistemicModel P) s ∧
        (depToPLTensor ψ).Supports (PLTensorFormula.teamEpistemicModel P) r ∧ s ∪ r = t)
    exact exists_congr fun u ↦ and_congr_right fun _ ↦ exists_congr fun v ↦
      and_congr_right fun _ ↦
        ⟨fun ⟨huv, hu, hv⟩ ↦ ⟨(ih₁ u).mp hu, (ih₂ v).mp hv, huv⟩,
          fun ⟨hu, hv, huv⟩ ↦ ⟨huv, (ih₁ u).mpr hu, (ih₂ v).mpr hv⟩⟩

/-- **Corollary**: Adding generalized tensors does not increase expressive power over
`DepFormula.TeamModels` on propositional teams `PropTeam P`. -/
theorem plGenTensor_equally_expressive_depFormula_teams :
    (∀ α : PLGenTensorFormula P, ∃ φ : DepFormula P,
      ∀ t : PropTeam P, α.Supports (PLTensorFormula.teamEpistemicModel P) t ↔ φ.TeamModels t) ∧
    (∀ φ : DepFormula P, ∃ α : PLGenTensorFormula P,
      ∀ t : PropTeam P, φ.TeamModels t ↔ α.Supports (PLTensorFormula.teamEpistemicModel P) t) :=
  ⟨fun α ↦ ⟨DepFormula.ofIntFormula (IntFormula.listOr α.realizations), fun t ↦ by
      rw [DepFormula.teamModels_ofIntFormula_iff]
      exact (PLGenTensorFormula.teamModels_listOr_realizations_iff t α).symm⟩,
    fun φ ↦ ⟨(depToPLTensor φ).toPLGenTensor, fun t ↦
      (teamModels_iff_supports_depToPLTensor t φ).trans
        (PLTensorFormula.supports_toPLGenTensor_iff (PLTensorFormula.teamEpistemicModel P) t
          (depToPLTensor φ)).symm⟩⟩

end ExpressivityEquiv

end Papers.arxiv_2203_13970
