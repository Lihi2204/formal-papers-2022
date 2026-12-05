module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Brendan Mallery, Adélie Garin, and Justin Curry, "A Lattice-Theoretic Perspective on the
Persistence Map", arXiv:2203.00643 (2022-03-01), https://arxiv.org/abs/2203.00643. Original
paper copyright (c) 2022 Brendan Mallery, Adélie Garin, Justin Curry, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Order.Chain.BasedPath
public import Papers.arxiv_2203_00643.Defs

/-!
# Poset Order Isomorphisms and Maximal-Chain Bijections

Order isomorphisms between partial combinatorial barcodes and based paths in the subset lattice
($\mathcal{PCB}_n \simeq_o \tilde{\Pi}_n$), and between partial combinatorial merge trees and based
paths in the partition lattice ($\mathcal{PCT}_n \simeq_o \tilde{\mathcal{P}}_n$), together with the
induced maximal-chain bijections identifying full combinatorial barcodes and full combinatorial
merge trees with maximal based paths and maximal flags in $\Pi_n$ and $\mathcal{P}_n$.

## Main declarations

- `PartialBarcode.toBotPath`, `PartialBarcode.carrier_toBotPath`,
  `PartialBarcode.endpoint_toBotPath`, `PartialBarcode.card_carrier_toBotPath`,
  `PartialBarcode.toBotPath_bot`, `PartialBarcode.toBotPath_prefixStage`,
  `PartialBarcode.ofBotPath`, `partialBarcodeOrderIso`, `partialBarcodeOrderIso_def`,
  `partialBarcodeOrderIso_apply`, `partialBarcodeOrderIso_symm_apply`,
  `endpoint_partialBarcodeOrderIso`, `mem_partialBarcodeOrderIso_iff`.
- `PartialMergeTree.toBotPath`, `PartialMergeTree.carrier_toBotPath`,
  `PartialMergeTree.endpoint_toBotPath`, `PartialMergeTree.card_carrier_toBotPath`,
  `PartialMergeTree.toBotPath_bot`, `PartialMergeTree.toBotPath_prefixStage`,
  `PartialMergeTree.ofBotPath`, `partialMergeTreeOrderIso`, `partialMergeTreeOrderIso_def`,
  `partialMergeTreeOrderIso_apply`, `partialMergeTreeOrderIso_symm_apply`,
  `endpoint_partialMergeTreeOrderIso`, `mem_partialMergeTreeOrderIso_iff`.
- `combBarcodeEquivMaxBotPath`, `combBarcodeEquivFlag`, `combMergeTreeEquivMaxBotPath`,
  `combMergeTreeEquivFlag`.

## Source correspondence

- `arXiv:2203.00643v1` (`socg_arXiv_submission.tex`), Section 1 (maximal chains in $\Pi_n$ and
  $\mathcal{P}_n$ corresponding to combinatorial barcodes and combinatorial merge trees) and
  Section 2, first half of
  ($\mathcal{PCT}_n \simeq_o \tilde{\mathcal{P}}_n$ and $\mathcal{PCB}_n \simeq_o \tilde{\Pi}_n$).

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2203_00643

/-! ### 0. Saturated based-path proof helpers from indexed covering sequences -/

section StepChainHelpers
variable {P : Type*} [PartialOrder P]

private lemma stepChain_lt_of_lt {m : ℕ} {f : ℕ → P} (hcov : ∀ r < m, f r ⋖ f (r + 1)) :
    ∀ {r₁ r₂ : ℕ}, r₁ < r₂ → r₂ ≤ m → f r₁ < f r₂
  | _, 0, hr, _ => (Nat.not_lt_zero _ hr).elim
  | r₁, r₂ + 1, hr, hm => by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | rfl
      · exact (stepChain_lt_of_lt hcov hlt (by omega)).trans (hcov r₂ (by omega)).lt
      · exact (hcov r₁ (by omega)).lt
private lemma stepChain_le_of_le {m : ℕ} {f : ℕ → P} (hcov : ∀ r < m, f r ⋖ f (r + 1))
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (hm : r₂ ≤ m) : f r₁ ≤ f r₂ :=
  (Nat.eq_or_lt_of_le hr).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (stepChain_lt_of_lt hcov hlt hm).le
private lemma stepChain_injOn {m : ℕ} {f : ℕ → P} (hcov : ∀ r < m, f r ⋖ f (r + 1)) :
    Set.InjOn f (range (m + 1) : Set ℕ) := fun r₁ hr₁ r₂ hr₂ heq ↦ by
  have h₁ : r₁ ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (mem_coe.mp hr₁))
  have h₂ : r₂ ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (mem_coe.mp hr₂))
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact ((stepChain_lt_of_lt hcov hlt h₂).ne heq).elim
  · rfl
  · exact ((stepChain_lt_of_lt hcov hgt h₁).ne heq.symm).elim

section DecOnly
variable [DecidableEq P]
private lemma stepChain_isChain {m : ℕ} {f : ℕ → P} (hcov : ∀ r < m, f r ⋖ f (r + 1)) :
    IsChain (· ≤ ·) (((range (m + 1)).image f : Finset P) : Set P) := by
  intro a ha b hb _
  obtain ⟨r₁, hr₁, rfl⟩ := mem_image.mp ha; obtain ⟨r₂, hr₂, rfl⟩ := mem_image.mp hb
  have h₁ : r₁ ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr₁)
  have h₂ : r₂ ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr₂)
  exact (le_total r₁ r₂).imp (fun h ↦ stepChain_le_of_le hcov h h₂)
    (fun h ↦ stepChain_le_of_le hcov h h₁)
private lemma stepChain_covBy {m : ℕ} {f : ℕ → P} (hcov : ∀ r < m, f r ⋖ f (r + 1))
    (p : P) (hp : p ∈ (range (m + 1)).image f) (q : P) (hq : q ∈ (range (m + 1)).image f)
    (hpq : p < q) (hconsec : ∀ s ∈ (range (m + 1)).image f, ¬ (p < s ∧ s < q)) : p ⋖ q := by
  obtain ⟨r₁, hr₁, rfl⟩ := mem_image.mp hp; obtain ⟨r₂, hr₂, rfl⟩ := mem_image.mp hq
  have h₁ : r₁ ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr₁)
  have h₂ : r₂ ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr₂)
  have hlt : r₁ < r₂ := Nat.lt_of_not_ge fun hge ↦ hpq.not_ge (stepChain_le_of_le hcov hge h₁)
  have heq : r₂ = r₁ + 1 := by
    by_contra hne
    exact hconsec (f (r₁ + 1)) (mem_image.mpr ⟨r₁ + 1, mem_range.mpr (by omega), rfl⟩)
      ⟨(hcov r₁ (by omega)).lt, stepChain_lt_of_lt hcov (by omega) h₂⟩
  subst heq; exact hcov r₁ (by omega)
end DecOnly

section WithBotDec
variable [OrderBot P] [DecidableEq P]
private lemma stepChain_isLeast {m : ℕ} {f : ℕ → P} (hf0 : f 0 = ⊥) :
    IsLeast (((range (m + 1)).image f : Finset P) : Set P) ⊥ :=
  ⟨mem_coe.mpr (mem_image.mpr ⟨0, mem_range.mpr (Nat.zero_lt_succ m), hf0⟩), fun _ _ ↦ bot_le⟩
private lemma endpoint_of_carrier_eq_image {γ : Order.BotPath P} {m : ℕ} {f : ℕ → P}
    (hcar : γ.carrier = (range (m + 1)).image f) (hcov : ∀ r < m, f r ⋖ f (r + 1)) :
    γ.endpoint = f m := by
  refine Order.BasedPath.endpoint_eq_iff.mpr ⟨?_, fun x hx ↦ ?_⟩
  · rw [SetLike.mem_coe, ← Order.BasedPath.mem_carrier, hcar]
    exact mem_image.mpr ⟨m, mem_range.mpr (Nat.lt_succ_self m), rfl⟩
  · rw [SetLike.mem_coe, ← Order.BasedPath.mem_carrier, hcar] at hx
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
    exact stepChain_le_of_le hcov (Nat.lt_succ_iff.mp (mem_range.mp hr)) le_rfl
private lemma card_of_carrier_eq_image {γ : Order.BotPath P} {m : ℕ} {f : ℕ → P}
    (hcar : γ.carrier = (range (m + 1)).image f) (hcov : ∀ r < m, f r ⋖ f (r + 1)) :
    γ.carrier.card = m + 1 := by
  rw [hcar, card_image_of_injOn (stepChain_injOn hcov), card_range]
end WithBotDec
end StepChainHelpers

/-! ### 1. Partial barcode poset isomorphism ($\mathcal{PCB}_n \simeq_o \tilde{\Pi}_n$) -/

namespace PartialBarcode
section Iso
variable {n : ℕ}

private lemma prefixStage_prefixStage (B : PartialBarcode n) (r s : ℕ) :
    (B.prefixStage s).prefixStage r = B.prefixStage (min r s) := by
  ext p; simp only [mem_bars_prefixStage_iff, Nat.le_min, and_assoc]
  exact and_congr_right' and_comm
private lemma prefixStage_eq_prefixStage_min (B : PartialBarcode n) (r : ℕ) :
    B.prefixStage r = B.prefixStage (min r B.numBars) := by
  simpa only [numBars_prefixStage] using le_iff_prefix.mp (B.prefixStage_le r)
private lemma prefixStage_covBy_succ {B : PartialBarcode n} {r : ℕ} (hr : r < B.numBars) :
    B.prefixStage r ⋖ B.prefixStage (r + 1) :=
  covBy_iff_numBars_add_one.mpr ⟨B.prefixStage_mono_right (Nat.le_succ r), by
    rw [numBars_prefixStage, numBars_prefixStage, min_eq_left hr.le, min_eq_left (by omega)]⟩

/-- Saturated path in `SubsetLattice n` induced by the birth-set filtration of a partial barcode
`B : PartialBarcode n`. -/
def toBotPath (B : PartialBarcode n) : Order.BotPath (SubsetLattice n) where
  carrier := (range (B.numBars + 1)).image fun r ↦ (B.prefixStage r).birthSet
  isChain' := by
    exact stepChain_isChain (fun _ hr ↦ birthSet_covBy_of_covBy (B.prefixStage_covBy_succ hr))
  isLeast' := by exact stepChain_isLeast (by rw [B.prefixStage_zero, birthSet_bot]; rfl)
  covBy_of_consecutive' := by
    exact stepChain_covBy (fun _ hr ↦ birthSet_covBy_of_covBy (B.prefixStage_covBy_succ hr))

/-- Explicit `carrier` formula for `PartialBarcode.toBotPath`. -/
theorem carrier_toBotPath (B : PartialBarcode n) :
    B.toBotPath.carrier = (range (B.numBars + 1)).image fun r ↦ (B.prefixStage r).birthSet := rfl
/-- Membership characterization for `PartialBarcode.toBotPath`. -/
theorem mem_toBotPath_iff {B : PartialBarcode n} {A : SubsetLattice n} :
    A ∈ B.toBotPath ↔ ∃ r ≤ B.numBars, (B.prefixStage r).birthSet = A := by
  rw [← Order.BasedPath.mem_carrier, carrier_toBotPath, mem_image]
  simp only [mem_range, Nat.lt_succ_iff]
/-- The endpoint of `B.toBotPath` is `B.birthSet`. -/
@[simp, grind =] theorem endpoint_toBotPath (B : PartialBarcode n) :
    B.toBotPath.endpoint = B.birthSet :=
  (endpoint_of_carrier_eq_image B.carrier_toBotPath
    (fun _ hr ↦ birthSet_covBy_of_covBy (B.prefixStage_covBy_succ hr))).trans
    (by rw [B.prefixStage_numBars])
/-- The number of vertices in `B.toBotPath` is `B.numBars + 1`. -/
theorem card_carrier_toBotPath (B : PartialBarcode n) : B.toBotPath.carrier.card = B.numBars + 1 :=
  card_of_carrier_eq_image B.carrier_toBotPath
    (fun _ hr ↦ birthSet_covBy_of_covBy (B.prefixStage_covBy_succ hr))
/-- The empty partial barcode `⊥` maps to the bottom path `⊥`. -/
@[simp, grind =] theorem toBotPath_bot : (⊥ : PartialBarcode n).toBotPath = ⊥ :=
  Order.BasedPath.endpoint_eq_base_iff.mp (by rw [endpoint_toBotPath, birthSet_bot]; rfl)
/-- Every prefix-stage birth set `(B.prefixStage r).birthSet` lies on `B.toBotPath`. -/
theorem birthSet_prefixStage_mem_toBotPath (B : PartialBarcode n) (r : ℕ) :
    (B.prefixStage r).birthSet ∈ B.toBotPath :=
  mem_toBotPath_iff.mpr
    ⟨min r B.numBars, Nat.min_le_right r B.numBars, by rw [← B.prefixStage_eq_prefixStage_min]⟩
/-- Monotonicity of `PartialBarcode.toBotPath`. -/
theorem toBotPath_mono : Monotone (toBotPath (n := n)) := fun B₁ B₂ h A hA ↦ by
  obtain ⟨r, hr, rfl⟩ := mem_toBotPath_iff.mp hA
  refine mem_toBotPath_iff.mpr ⟨r, hr.trans (numBars_mono h), ?_⟩
  rw [le_iff_prefix.mp h, B₂.prefixStage_prefixStage r B₁.numBars, min_eq_left hr]
/-- Prefix-stage compatibility: `(B.prefixStage r).toBotPath` is the truncation of `B.toBotPath`
at `(B.prefixStage r).birthSet`. -/
theorem toBotPath_prefixStage (B : PartialBarcode n) (r : ℕ) :
    (B.prefixStage r).toBotPath =
      B.toBotPath.truncate (B.birthSet_prefixStage_mem_toBotPath r) := by
  have h₁ : (B.prefixStage r).toBotPath ≤ B.toBotPath := toBotPath_mono (B.prefixStage_le r)
  have h₂ := B.toBotPath.truncate_le (B.birthSet_prefixStage_mem_toBotPath r)
  have hend : (B.prefixStage r).toBotPath.endpoint =
      (B.toBotPath.truncate (B.birthSet_prefixStage_mem_toBotPath r)).endpoint := by
    rw [endpoint_toBotPath, Order.BasedPath.endpoint_truncate]
  exact le_antisymm ((Order.BasedPath.le_iff_endpoint_le_of_le h₁ h₂).mpr hend.le)
    ((Order.BasedPath.le_iff_endpoint_le_of_le h₂ h₁).mpr hend.ge)

private lemma exists_insert_of_covBy_subsetLattice {S T : SubsetLattice n} (h : S ⋖ T) :
    ∃ i ∉ S, T = insert i S := by
  obtain ⟨i, hi, hsub⟩ := ssubset_iff_exists_cons_subset.mp h.lt; rw [cons_eq_insert] at hsub
  exact ⟨i, hi, (hsub.eq_of_not_ssubset (h.2 (ssubset_insert hi))).symm⟩

private def insertBar (B : PartialBarcode n) (i : FinPos n) (hi : i ∉ B.birthSet) :
    PartialBarcode n where
  bars := insert (i, FinPos.mkPos (B.numBars + 1) (Nat.le_add_left 1 _)
    (B.numBars_lt_of_notMem_birthSet hi)) B.bars
  injOn_fst p₁ hp₁ p₂ hp₂ hfst := by
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hp₁ hp₂
    rcases hp₁ with rfl | hp₁ <;> rcases hp₂ with rfl | hp₂
    · rfl
    · dsimp only at hfst; subst hfst; exact (hi (mem_birthSet_iff.mpr ⟨p₂.2, hp₂⟩)).elim
    · dsimp only at hfst; subst hfst; exact (hi (mem_birthSet_iff.mpr ⟨p₁.2, hp₁⟩)).elim
    · exact B.injOn_fst hp₁ hp₂ hfst
  injOn_snd p₁ hp₁ p₂ hp₂ hsnd := by
    let j₀ := FinPos.mkPos (B.numBars + 1) (Nat.le_add_left 1 _)
      (B.numBars_lt_of_notMem_birthSet hi)
    have hj_not : j₀ ∉ B.deathSet := by rw [B.deathSet_eq_filter, mem_filter]; simp [j₀]
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hp₁ hp₂
    rcases hp₁ with rfl | hp₁ <;> rcases hp₂ with rfl | hp₂
    · rfl
    · have hm : j₀ ∈ B.deathSet := mem_deathSet_iff.mpr ⟨p₂.1, by rwa [show j₀ = p₂.2 from hsnd]⟩
      exact (hj_not hm).elim
    · have hm : j₀ ∈ B.deathSet :=
        mem_deathSet_iff.mpr ⟨p₁.1, by rwa [show j₀ = p₁.2 from hsnd.symm]⟩
      exact (hj_not hm).elim
    · exact B.injOn_snd hp₁ hp₂ hsnd
  downward_closed p hp j hj := by
    rcases mem_insert.mp hp with rfl | hp'
    · have hj_lt : j.1 < B.numBars + 1 := hj
      have hj_mem : j ∈ B.deathSet := by
        rw [B.deathSet_eq_filter, mem_filter]; exact ⟨mem_univ j, by omega⟩
      obtain ⟨i', hi'⟩ := mem_deathSet_iff.mp hj_mem; exact ⟨i', mem_insert_of_mem hi'⟩
    · obtain ⟨i', hi'⟩ := B.downward_closed p hp' j hj; exact ⟨i', mem_insert_of_mem hi'⟩

private lemma exists_partialBarcode_bars (γ : Order.BotPath (SubsetLattice n)) :
    #γ.endpoint + 1 = γ.carrier.card ∧
      ∃ B : PartialBarcode n,
        B.bars = (univ.filter fun p : FinPos n × FinPos n ↦
          ∃ S ∈ γ.carrier, p.1 ∉ S ∧ insert p.1 S ∈ γ.carrier ∧ #(insert p.1 S) = p.2.1) ∧
        B.birthSet = γ.endpoint := by
  induction γ using Order.BasedPath.induction with
  | bot =>
    refine ⟨by simp, ⊥, ?_, by simp⟩
    ext p; simp only [bars_bot, notMem_empty, mem_filter, mem_univ, true_and,
      Order.BasedPath.carrier_bot, mem_singleton, false_iff, not_exists]
    rintro S ⟨rfl, _, hins, _⟩; exact singleton_ne_empty p.1 hins
  | extend γ y hcov ih =>
    obtain ⟨hcard_end, B, hB_bars, hB_birth⟩ := ih
    obtain ⟨i₀, hi₀, rfl⟩ := exists_insert_of_covBy_subsetLattice hcov
    have hi₀_B : i₀ ∉ B.birthSet := hB_birth ▸ hi₀
    have hnum : B.numBars = #γ.endpoint := by rw [← B.card_birthSet, hB_birth]
    refine ⟨by rw [Order.BasedPath.endpoint_extend, card_insert_of_notMem hi₀,
      Order.BasedPath.card_carrier_extend, hcard_end], B.insertBar i₀ hi₀_B, ?_, ?_⟩
    · ext ⟨i, j⟩
      simp only [insertBar, mem_insert, Prod.mk.injEq, hB_bars, mem_filter, mem_univ, true_and,
        Order.BasedPath.carrier_extend]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨S, hS, hiS, hins, hcard⟩)
        · refine ⟨γ.endpoint, Or.inr γ.endpoint_mem, hi₀, Or.inl rfl, ?_⟩
          rw [FinPos.val_mkPos, card_insert_of_notMem hi₀, hnum]
        · exact ⟨S, Or.inr hS, hiS, Or.inr hins, hcard⟩
      · rintro ⟨S, hS_ext, hiS, hins_ext, hcard⟩
        have hS_mem : S ∈ γ.carrier := hS_ext.resolve_left fun hSy ↦ by
          rw [hSy] at hiS hins_ext
          have hlt : #(insert i₀ γ.endpoint) < #(insert i (insert i₀ γ.endpoint)) := by
            rw [card_insert_of_notMem hiS]; omega
          rcases hins_ext with heq | hmem
          · exact hlt.ne (congrArg card heq.symm)
          · exact hlt.not_ge ((card_le_card (γ.le_endpoint hmem)).trans
              (card_le_card (subset_insert i₀ γ.endpoint)))
        rcases hins_ext with hins_eq | hins_mem
        · have hScard : #S = #γ.endpoint := by
            have hc := congrArg card hins_eq
            rw [card_insert_of_notMem hiS, card_insert_of_notMem hi₀] at hc; omega
          have hSeq : S = γ.endpoint := eq_of_subset_of_card_le (γ.le_endpoint hS_mem) hScard.ge
          subst hSeq
          have hi_eq : i = i₀ :=
            (mem_insert.mp (hins_eq ▸ mem_insert_self i γ.endpoint)).resolve_right hiS
          subst hi_eq; refine Or.inl ⟨rfl, Subtype.ext ?_⟩
          rw [FinPos.val_mkPos, ← hcard, card_insert_of_notMem hi₀, hnum]
        · exact Or.inr ⟨S, hS_mem, hiS, hins_mem, hcard⟩
    · rw [birthSet_def, insertBar, image_insert, ← birthSet_def, hB_birth,
        Order.BasedPath.endpoint_extend]

/-- Reconstruct a partial barcode in `PartialBarcode n` from a based path `γ` in
`SubsetLattice n`. -/
def ofBotPath (γ : Order.BotPath (SubsetLattice n)) : PartialBarcode n where
  bars := univ.filter fun p ↦
    ∃ S ∈ γ.carrier, p.1 ∉ S ∧ insert p.1 S ∈ γ.carrier ∧ #(insert p.1 S) = p.2.1
  injOn_fst := by obtain ⟨B, hB, -⟩ := (exists_partialBarcode_bars γ).2; exact hB ▸ B.injOn_fst
  injOn_snd := by obtain ⟨B, hB, -⟩ := (exists_partialBarcode_bars γ).2; exact hB ▸ B.injOn_snd
  downward_closed := by
    obtain ⟨B, hB, -⟩ := (exists_partialBarcode_bars γ).2
    simpa only [← hB] using B.downward_closed

/-- Explicit bar-finset formula for `PartialBarcode.ofBotPath`. -/
theorem ofBotPath_def (γ : Order.BotPath (SubsetLattice n)) :
    (ofBotPath γ).bars = univ.filter fun p ↦
      ∃ S ∈ γ.carrier, p.1 ∉ S ∧ insert p.1 S ∈ γ.carrier ∧ #(insert p.1 S) = p.2.1 := rfl
/-- Monotonicity of `PartialBarcode.ofBotPath`. -/
theorem ofBotPath_mono : Monotone (ofBotPath (n := n)) := fun _ _ h _ hp ↦ by
  rw [ofBotPath_def, mem_filter] at hp ⊢
  obtain ⟨S, hS, hiS, hins, hcard⟩ := hp.2
  exact ⟨hp.1, S, h hS, hiS, h hins, hcard⟩
/-- The birth set of `ofBotPath γ` equals `γ.endpoint`. -/
@[simp, grind =] theorem birthSet_ofBotPath (γ : Order.BotPath (SubsetLattice n)) :
    (ofBotPath γ).birthSet = γ.endpoint := by
  obtain ⟨B, hB, hbirth⟩ := (exists_partialBarcode_bars γ).2
  have heq : ofBotPath γ = B := PartialBarcode.ext hB.symm
  rw [heq, hbirth]
/-- `ofBotPath` sends `⊥` to `⊥`. -/
@[simp, grind =] theorem ofBotPath_bot : ofBotPath (⊥ : Order.BotPath (SubsetLattice n)) = ⊥ := by
  ext p
  simp only [ofBotPath_def, mem_filter, mem_univ, true_and, Order.BasedPath.carrier_bot,
    mem_singleton, bars_bot, notMem_empty, iff_false, not_exists]
  rintro S ⟨rfl, _, hins, _⟩; exact singleton_ne_empty p.1 hins
/-- Right inverse identity: `(ofBotPath γ).toBotPath = γ`. -/
@[simp, grind =] theorem toBotPath_ofBotPath (γ : Order.BotPath (SubsetLattice n)) :
    (ofBotPath γ).toBotPath = γ := by
  induction γ using Order.BasedPath.induction with
  | bot => rw [ofBotPath_bot, toBotPath_bot]
  | extend γ y hcov ih =>
    have hle : γ ≤ (ofBotPath (γ.extend y hcov)).toBotPath :=
      ih.symm.trans_le (toBotPath_mono (ofBotPath_mono (γ.le_extend y hcov)))
    have hc : γ.endpoint ⋖ (ofBotPath (γ.extend y hcov)).toBotPath.endpoint := by
      simpa only [endpoint_toBotPath, birthSet_ofBotPath, Order.BasedPath.endpoint_extend] using
        hcov
    ext z
    rw [Order.BasedPath.eq_extend_of_le_of_endpoint_covBy hle hc, Order.BasedPath.mem_extend,
      Order.BasedPath.mem_extend, endpoint_toBotPath, birthSet_ofBotPath,
      Order.BasedPath.endpoint_extend]
/-- Left inverse identity: `ofBotPath B.toBotPath = B`. -/
@[simp, grind =]
theorem ofBotPath_toBotPath (B : PartialBarcode n) : ofBotPath B.toBotPath = B := by
  apply PartialBarcode.ext; symm
  refine eq_of_subset_of_card_le (fun ⟨i, j⟩ hij ↦ ?_) ?_
  · have hj_le : j.1 ≤ B.numBars := by
      have hm : j ∈ B.deathSet := mem_deathSet_iff.mpr ⟨i, hij⟩
      rw [B.deathSet_eq_filter, mem_filter] at hm; exact hm.2
    have hj_pos : 1 ≤ j.1 := j.one_le
    let S := (B.prefixStage (j.1 - 1)).birthSet; let T := (B.prefixStage j.1).birthSet
    have hS_mem : S ∈ B.toBotPath.carrier :=
      Order.BasedPath.mem_carrier.mpr (mem_toBotPath_iff.mpr ⟨j.1 - 1, by omega, rfl⟩)
    have hT_mem : T ∈ B.toBotPath.carrier :=
      Order.BasedPath.mem_carrier.mpr (mem_toBotPath_iff.mpr ⟨j.1, hj_le, rfl⟩)
    have hi_not_S : i ∉ S := fun hiS ↦ by
      obtain ⟨j', hj'⟩ := mem_birthSet_iff.mp hiS
      obtain ⟨hj'_bars, hj'_le⟩ := mem_bars_prefixStage_iff.mp hj'; dsimp only at hj'_le
      obtain rfl : j' = j := (Prod.mk.inj (B.injOn_fst hj'_bars hij rfl)).2; omega
    have hins_sub : insert i S ⊆ T := insert_subset
      (mem_birthSet_iff.mpr ⟨j, mem_bars_prefixStage_iff.mpr ⟨hij, le_rfl⟩⟩)
      (birthSet_mono (B.prefixStage_mono_right (by omega)))
    have hS_card : #S = j.1 - 1 := by
      rw [card_birthSet, numBars_prefixStage, min_eq_left (by omega)]
    have hT_card : #T = j.1 := by rw [card_birthSet, numBars_prefixStage, min_eq_left hj_le]
    have hins_eq : insert i S = T := eq_of_subset_of_card_le hins_sub
      (by rw [card_insert_of_notMem hi_not_S, hS_card, hT_card]; omega)
    rw [ofBotPath_def, mem_filter]
    exact ⟨mem_univ _, S, hS_mem, hi_not_S, hins_eq ▸ hT_mem, by rw [hins_eq, hT_card]⟩
  · rw [← numBars_def, ← card_birthSet, ← numBars_def, ← card_birthSet, birthSet_ofBotPath,
      endpoint_toBotPath]
/-- Order reflection and preservation for `PartialBarcode.toBotPath`. -/
theorem toBotPath_le_iff {B₁ B₂ : PartialBarcode n} : B₁.toBotPath ≤ B₂.toBotPath ↔ B₁ ≤ B₂ :=
  ⟨fun h ↦ by simpa only [ofBotPath_toBotPath] using ofBotPath_mono h, fun h ↦ toBotPath_mono h⟩

end Iso
end PartialBarcode

/-- Canonical order isomorphism $\mathcal{PCB}_n \simeq_o \tilde{\Pi}_n$ between partial
combinatorial barcodes `PartialBarcode n` and based paths `Order.BotPath (SubsetLattice n)`. -/
def partialBarcodeOrderIso (n : ℕ) : PartialBarcode n ≃o Order.BotPath (SubsetLattice n) where
  toFun := PartialBarcode.toBotPath
  invFun := PartialBarcode.ofBotPath
  left_inv := PartialBarcode.ofBotPath_toBotPath
  right_inv := PartialBarcode.toBotPath_ofBotPath
  map_rel_iff' := PartialBarcode.toBotPath_le_iff
/-- Definitional formula for `partialBarcodeOrderIso`. -/
theorem partialBarcodeOrderIso_def (n : ℕ) :
    partialBarcodeOrderIso n =
      { toFun := PartialBarcode.toBotPath
        invFun := PartialBarcode.ofBotPath
        left_inv := PartialBarcode.ofBotPath_toBotPath
        right_inv := PartialBarcode.toBotPath_ofBotPath
        map_rel_iff' := PartialBarcode.toBotPath_le_iff } := rfl
@[simp, grind =] theorem partialBarcodeOrderIso_apply {n : ℕ} (B : PartialBarcode n) :
    partialBarcodeOrderIso n B = B.toBotPath := rfl
@[simp, grind =] theorem partialBarcodeOrderIso_symm_apply {n : ℕ}
    (γ : Order.BotPath (SubsetLattice n)) :
    (partialBarcodeOrderIso n).symm γ = PartialBarcode.ofBotPath γ := rfl
/-- The endpoint of `partialBarcodeOrderIso n B` equals `B.birthSet`. -/
@[grind =] theorem endpoint_partialBarcodeOrderIso {n : ℕ} (B : PartialBarcode n) :
    (partialBarcodeOrderIso n B).endpoint = B.birthSet := B.endpoint_toBotPath
/-- Vertex membership characterization for `partialBarcodeOrderIso n B`. -/
theorem mem_partialBarcodeOrderIso_iff {n : ℕ} {B : PartialBarcode n} {A : SubsetLattice n} :
    A ∈ partialBarcodeOrderIso n B ↔ ∃ r ≤ B.numBars, (B.prefixStage r).birthSet = A :=
  PartialBarcode.mem_toBotPath_iff

/-! ### 2. Partial merge tree poset isomorphism ($\mathcal{PCT}_n \simeq_o \tilde{\mathcal{P}}_n$)
-/

section PartitionPathHelpers
variable {n : ℕ}

private lemma card_parts_bot_partitionLattice : #(⊥ : PartitionLattice n).parts = n + 1 := by
  rw [Finpartition.card_bot]; simp
private lemma parts_top_partitionLattice : (⊤ : PartitionLattice n).parts = {univ} :=
  Finpartition.parts_top univ_nonempty.ne_empty
private lemma one_le_card_parts (U : PartitionLattice n) : 1 ≤ #U.parts :=
  Finset.card_pos.mpr ⟨U.part 0, U.part_mem.mpr (mem_univ 0)⟩
private lemma eq_top_of_univ_mem_parts {U : PartitionLattice n} (h : univ ∈ U.parts) : U = ⊤ := by
  have hsub : U.parts ⊆ {univ} := fun C hC ↦ by
    obtain ⟨x, hx⟩ := U.nonempty_of_mem_parts hC
    exact mem_singleton.mpr (U.eq_of_mem_parts hC h hx (mem_univ x))
  have hle : #U.parts ≤ 1 := (card_le_card hsub).trans_eq (card_singleton univ)
  by_contra hne
  have := Finpartition.lt_top_iff_two_le_card_parts.mp (lt_top_iff_ne_top.mpr hne); omega
private lemma mem_parts_of_le_of_le {F G H : PartitionLattice n} (hFG : F ≤ G) (hGH : G ≤ H)
    {B : Finset (Fin (n + 1))} (hBF : B ∈ F.parts) (hBH : B ∈ H.parts) : B ∈ G.parts := by
  obtain ⟨C, hCG, hBC⟩ := hFG hBF; obtain ⟨D, hDH, hCD⟩ := hGH hCG
  obtain ⟨x, hxB⟩ := F.nonempty_of_mem_parts hBF
  have hBD : B = D := H.eq_of_mem_parts hBH hDH hxB (hCD (hBC hxB))
  exact (Subset.antisymm hBC (hBD ▸ hCD)) ▸ hCG

private lemma card_parts_endpoint_add_card_carrier (γ : Order.BotPath (PartitionLattice n)) :
    #γ.endpoint.parts + γ.carrier.card = n + 2 := by
  induction γ using Order.BasedPath.induction with
  | bot =>
    rw [Order.BasedPath.endpoint_bot, Order.BasedPath.card_carrier_bot,
      card_parts_bot_partitionLattice]
  | extend γ y hcov ih =>
    have := (Finpartition.covBy_iff_card_parts.mp hcov).2
    rw [Order.BasedPath.endpoint_extend, Order.BasedPath.card_carrier_extend]; omega
private lemma card_carrier_le_succ (γ : Order.BotPath (PartitionLattice n)) :
    γ.carrier.card ≤ n + 1 := by
  have := one_le_card_parts γ.endpoint; have := card_parts_endpoint_add_card_carrier γ; omega
private lemma endpoint_eq_top_iff_card_carrier (γ : Order.BotPath (PartitionLattice n)) :
    γ.endpoint = ⊤ ↔ γ.carrier.card = n + 1 := by
  have hc := card_parts_endpoint_add_card_carrier γ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, parts_top_partitionLattice, card_singleton] at hc; omega
  · by_contra hne
    have := Finpartition.lt_top_iff_two_le_card_parts.mp (lt_top_iff_ne_top.mpr hne); omega
private lemma eq_of_mem_of_card_parts_eq {γ : Order.BotPath (PartitionLattice n)}
    {U V : PartitionLattice n} (hU : U ∈ γ) (hV : V ∈ γ) (hc : #U.parts = #V.parts) : U = V := by
  by_contra hne
  rcases γ.isChain.lt_of_le hU hV hne with hlt | hgt
  · exact (Finpartition.card_parts_lt_of_lt hlt).ne hc.symm
  · exact (Finpartition.card_parts_lt_of_lt hgt).ne hc
private lemma exists_mem_card_parts_eq (γ : Order.BotPath (PartitionLattice n)) {r : ℕ}
    (hr : r < γ.carrier.card) : ∃ U ∈ γ, #U.parts + r = n + 1 := by
  induction γ using Order.BasedPath.induction with
  | bot =>
    rw [Order.BasedPath.card_carrier_bot] at hr; obtain rfl : r = 0 := by omega
    exact ⟨⊥, Order.BasedPath.base_mem _, by rw [card_parts_bot_partitionLattice]⟩
  | extend γ y hcov ih =>
    rw [Order.BasedPath.card_carrier_extend] at hr
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | rfl
    · obtain ⟨U, hU, hc⟩ := ih hlt; exact ⟨U, γ.le_extend y hcov hU, hc⟩
    · refine ⟨y, Order.BasedPath.mem_extend.mpr (Or.inl rfl), ?_⟩
      have := (Finpartition.covBy_iff_card_parts.mp hcov).2
      have := card_parts_endpoint_add_card_carrier γ; omega

private noncomputable def pathStep (γ : Order.BotPath (PartitionLattice n)) (r : ℕ) :
    PartitionLattice n :=
  if hr : r < γ.carrier.card then (exists_mem_card_parts_eq γ hr).choose else γ.endpoint
private lemma pathStep_mem {γ : Order.BotPath (PartitionLattice n)} {r : ℕ}
    (hr : r < γ.carrier.card) : pathStep γ r ∈ γ := by
  simp only [pathStep, hr, ↓reduceDIte]; exact (exists_mem_card_parts_eq γ hr).choose_spec.1
private lemma card_parts_pathStep {γ : Order.BotPath (PartitionLattice n)} {r : ℕ}
    (hr : r < γ.carrier.card) : #(pathStep γ r).parts + r = n + 1 := by
  simp only [pathStep, hr, ↓reduceDIte]; exact (exists_mem_card_parts_eq γ hr).choose_spec.2
private lemma eq_pathStep_iff {γ : Order.BotPath (PartitionLattice n)} {r : ℕ}
    (hr : r < γ.carrier.card) {U : PartitionLattice n} :
    U = pathStep γ r ↔ U ∈ γ ∧ #U.parts + r = n + 1 :=
  ⟨fun h ↦ h ▸ ⟨pathStep_mem hr, card_parts_pathStep hr⟩, fun ⟨hU, hc⟩ ↦
    eq_of_mem_of_card_parts_eq hU (pathStep_mem hr) (by have := card_parts_pathStep hr; omega)⟩
private lemma pathStep_zero (γ : Order.BotPath (PartitionLattice n)) : pathStep γ 0 = ⊥ :=
  ((eq_pathStep_iff γ.carrier_nonempty.card_pos).mpr
    ⟨γ.base_mem, by rw [card_parts_bot_partitionLattice]⟩).symm
private lemma pathStep_pred_card (γ : Order.BotPath (PartitionLattice n)) :
    pathStep γ (γ.carrier.card - 1) = γ.endpoint := by
  have hpos : 0 < γ.carrier.card := γ.carrier_nonempty.card_pos
  exact ((eq_pathStep_iff (by omega)).mpr ⟨γ.endpoint_mem,
    by have := card_parts_endpoint_add_card_carrier γ; omega⟩).symm
private lemma pathStep_le_of_le {γ : Order.BotPath (PartitionLattice n)} {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) (hr₂ : r₂ < γ.carrier.card) : pathStep γ r₁ ≤ pathStep γ r₂ := by
  have hr₁ : r₁ < γ.carrier.card := Nat.lt_of_le_of_lt hr hr₂
  rcases γ.isChain.total (pathStep_mem hr₁) (pathStep_mem hr₂) with hle | hge
  · exact hle
  · rcases eq_or_lt_of_le hge with heq | hlt
    · exact heq.ge
    · have := Finpartition.card_parts_lt_of_lt hlt
      have := card_parts_pathStep hr₁; have := card_parts_pathStep hr₂; omega
private lemma pathStep_covBy_succ {γ : Order.BotPath (PartitionLattice n)} {r : ℕ}
    (hr : r + 1 < γ.carrier.card) : pathStep γ r ⋖ pathStep γ (r + 1) :=
  Finpartition.covBy_iff_card_parts.mpr ⟨pathStep_le_of_le (Nat.le_succ r) hr, by
    have := card_parts_pathStep (Nat.lt_of_succ_lt hr); have := card_parts_pathStep hr; omega⟩
private lemma pathStep_eq_of_le {γ δ : Order.BotPath (PartitionLattice n)} (hle : γ ≤ δ) {r : ℕ}
    (hr : r < γ.carrier.card) : pathStep δ r = pathStep γ r := by
  have hrδ : r < δ.carrier.card := Nat.lt_of_lt_of_le hr (card_le_card hle)
  exact ((eq_pathStep_iff hrδ).mpr ⟨hle (pathStep_mem hr), card_parts_pathStep hr⟩).symm

private noncomputable def blockOf (γ : Order.BotPath (PartitionLattice n)) :
    MergeVertex n → Finset (Fin (n + 1))
  | .inl i => {i}
  | .inr j =>
      if hj : j.1 < γ.carrier.card then
        (card_eq_one.mp (Finpartition.covBy_iff_isTwoRefinement_card_splitParts.mp
          (pathStep_covBy_succ (γ := γ) (r := j.1 - 1) (by have := j.one_le; omega))).2).choose
      else ∅
private lemma splitParts_eq_singleton_blockOf {γ : Order.BotPath (PartitionLattice n)}
    {j : FinPos n} (hj : j.1 < γ.carrier.card) :
    (pathStep γ (j.1 - 1)).splitParts (pathStep γ j.1) = {blockOf γ (.inr j)} := by
  have h1 := j.one_le; simp only [blockOf, hj, ↓reduceDIte]
  convert (card_eq_one.mp (Finpartition.covBy_iff_isTwoRefinement_card_splitParts.mp
    (pathStep_covBy_succ (γ := γ) (r := j.1 - 1) (by omega))).2).choose_spec using 2
  rw [Nat.sub_add_cancel h1]
private lemma blockOf_eq_of_le {γ δ : Order.BotPath (PartitionLattice n)} (hle : γ ≤ δ)
    {u : MergeVertex n} (hu : vertexHeight u < γ.carrier.card) : blockOf δ u = blockOf γ u := by
  rcases u with _ | j
  · rfl
  · simp only [vertexHeight_inr] at hu
    have hsp₁ := splitParts_eq_singleton_blockOf (Nat.lt_of_lt_of_le hu (card_le_card hle))
    rw [pathStep_eq_of_le hle (by omega : j.1 - 1 < γ.carrier.card), pathStep_eq_of_le hle hu,
      splitParts_eq_singleton_blockOf hu] at hsp₁
    exact singleton_inj.mp hsp₁.symm
private lemma blockOf_mem_parts_height {γ : Order.BotPath (PartitionLattice n)} {u : MergeVertex n}
    (hu : vertexHeight u < γ.carrier.card) :
    blockOf γ u ∈ (pathStep γ (vertexHeight u)).parts := by
  rcases u with i | j
  · rw [vertexHeight_inl, pathStep_zero]; exact Finpartition.mem_bot_iff.mpr ⟨i, mem_univ i, rfl⟩
  · simp only [vertexHeight_inr] at hu ⊢
    exact Finpartition.splitParts_subset_parts _ _
      (splitParts_eq_singleton_blockOf hu ▸ mem_singleton_self _)
private lemma two_le_card_blockOf_inr {γ : Order.BotPath (PartitionLattice n)} {j : FinPos n}
    (hj : j.1 < γ.carrier.card) : 2 ≤ #(blockOf γ (.inr j)) :=
  Finpartition.two_le_card_of_mem_splitParts
    (splitParts_eq_singleton_blockOf hj ▸ mem_singleton_self _)
private lemma blockOf_inr_notMem_prev {γ : Order.BotPath (PartitionLattice n)} {j : FinPos n}
    (hj : j.1 < γ.carrier.card) :
    blockOf γ (.inr j) ∉ (pathStep γ (j.1 - 1)).parts := fun hmem ↦ by
  have h1 := (pathStep γ (j.1 - 1)).subpartCount_of_mem_parts hmem
  have h2 := (Finpartition.mem_splitParts_iff.mp
    (splitParts_eq_singleton_blockOf hj ▸ mem_singleton_self _)).2; omega
private lemma vertexHeight_le_of_blockOf_mem {γ : Order.BotPath (PartitionLattice n)}
    {u : MergeVertex n} (hu : vertexHeight u < γ.carrier.card) {r : ℕ}
    (hmem : blockOf γ u ∈ (pathStep γ r).parts) : vertexHeight u ≤ r := by
  rcases u with _ | j
  · exact Nat.zero_le r
  · simp only [vertexHeight_inr] at hu ⊢
    by_contra hnot
    exact blockOf_inr_notMem_prev hu (mem_parts_of_le_of_le
      (pathStep_le_of_le (by omega : r ≤ j.1 - 1) (by omega))
      (pathStep_le_of_le (by omega : j.1 - 1 ≤ j.1) hu) hmem (blockOf_mem_parts_height hu))
private lemma blockOf_injOn {γ : Order.BotPath (PartitionLattice n)} {u₁ u₂ : MergeVertex n}
    (hu₁ : vertexHeight u₁ < γ.carrier.card) (hu₂ : vertexHeight u₂ < γ.carrier.card)
    (heq : blockOf γ u₁ = blockOf γ u₂) : u₁ = u₂ := by
  rcases u₁ with i₁ | j₁ <;> rcases u₂ with i₂ | j₂
  · exact congrArg Sum.inl (singleton_inj.mp heq)
  · have h2 := two_le_card_blockOf_inr hu₂; rw [← heq] at h2; simp [blockOf] at h2
  · have h2 := two_le_card_blockOf_inr hu₁; rw [heq] at h2; simp [blockOf] at h2
  · have hle₁ : j₁.1 ≤ j₂.1 :=
      vertexHeight_le_of_blockOf_mem hu₁ (heq ▸ blockOf_mem_parts_height hu₂)
    have hle₂ : j₂.1 ≤ j₁.1 :=
      vertexHeight_le_of_blockOf_mem hu₂ (heq.symm ▸ blockOf_mem_parts_height hu₁)
    exact congrArg Sum.inr (Subtype.ext (by omega))
private lemma exists_blockOf_eq_of_mem_parts {γ : Order.BotPath (PartitionLattice n)} {r : ℕ}
    (hr : r < γ.carrier.card) {A : Finset (Fin (n + 1))} (hA : A ∈ (pathStep γ r).parts) :
    ∃ u : MergeVertex n, vertexHeight u ≤ r ∧ blockOf γ u = A := by
  have h1 : 1 ≤ #A := Finset.card_pos.mpr ((pathStep γ r).nonempty_of_mem_parts hA)
  rcases eq_or_lt_of_le h1 with hcard1 | hcard2
  · obtain ⟨i, rfl⟩ := card_eq_one.mp hcard1.symm; exact ⟨.inl i, Nat.zero_le r, rfl⟩
  · let S := (range (r + 1)).filter fun m ↦ A ∈ (pathStep γ m).parts
    have hS : S.Nonempty := ⟨r, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self r), hA⟩⟩
    set m := S.min' hS
    have hm_mem : m ∈ S := min'_mem S hS
    have hm_le : m ≤ r := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hm_mem).1)
    have hAm : A ∈ (pathStep γ m).parts := (mem_filter.mp hm_mem).2
    have hm_pos : 1 ≤ m := by
      by_contra h0; have hm0 : m = 0 := by omega
      rw [hm0, pathStep_zero, Finpartition.mem_bot_iff] at hAm
      obtain ⟨_, -, rfl⟩ := hAm; simp at hcard2
    have hcard_le := card_carrier_le_succ γ
    let j : FinPos n := FinPos.mkPos m hm_pos (by omega)
    have hnot_prev : A ∉ (pathStep γ (j.1 - 1)).parts := fun hprev ↦ by
      have hmin := min'_le S (j.1 - 1) (mem_filter.mpr ⟨mem_range.mpr (by dsimp [j]; omega), hprev⟩)
      dsimp only [j, FinPos.val_mkPos] at hmin; omega
    have hj_lt : j.1 < γ.carrier.card := Nat.lt_of_le_of_lt hm_le hr
    have hcov : pathStep γ (j.1 - 1) ⋖ pathStep γ j.1 := by
      dsimp only [j, FinPos.val_mkPos]
      convert pathStep_covBy_succ (γ := γ) (r := m - 1) (by omega); omega
    have h2ref := (Finpartition.covBy_iff_isTwoRefinement_card_splitParts.mp hcov).1
    have hunion := Finpartition.splitParts_union_unchangedPartsRight h2ref
    rw [Finpartition.unchangedPartsRight_eq_unchangedPartsLeft h2ref.le] at hunion
    have hAsp : A ∈ (pathStep γ (j.1 - 1)).splitParts (pathStep γ j.1) :=
      (mem_union.mp (hunion.symm ▸ hAm)).resolve_right fun hun ↦
        hnot_prev (Finpartition.mem_unchangedPartsLeft_iff.mp hun).1
    rw [splitParts_eq_singleton_blockOf hj_lt, mem_singleton] at hAsp
    exact ⟨.inr j, hm_le, hAsp.symm⟩

private lemma vertexHeight_lt_of_ne_rootVertex {u : MergeVertex n} (hu : u ≠ rootVertex n) :
    vertexHeight u < n := by
  refine lt_of_le_of_ne (vertexHeight_le u) fun heq ↦ hu ?_
  rw [rootVertex_def]; split_ifs with hn
  · rcases u with _ | j
    · simp only [vertexHeight_inl] at heq; omega
    · exact congrArg Sum.inr (Subtype.ext heq)
  · rcases u with i | j
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · have := j.one_le; have := j.val_le; omega
private lemma blockOf_notMem_top_of_ne_rootVertex {μ : Order.BotPath (PartitionLattice n)}
    (hμ : μ.endpoint = ⊤) {u : MergeVertex n} (hu : u ≠ rootVertex n) :
    blockOf μ u ∉ (pathStep μ n).parts := by
  have hcard : μ.carrier.card = n + 1 := (endpoint_eq_top_iff_card_carrier μ).mp hμ
  have hstep_n : pathStep μ n = ⊤ := by
    have hp := pathStep_pred_card μ; rw [hcard, Nat.add_sub_cancel, hμ] at hp; exact hp
  rw [hstep_n, parts_top_partitionLattice, mem_singleton]
  intro huniv; have hlt := vertexHeight_lt_of_ne_rootVertex hu
  have hmem := huniv ▸ blockOf_mem_parts_height (γ := μ) (u := u) (by omega)
  have hc := card_parts_pathStep (γ := μ) (r := vertexHeight u) (by omega)
  rw [eq_top_of_univ_mem_parts hmem, parts_top_partitionLattice, card_singleton] at hc; omega

private noncomputable def maxPathParent (μ : Order.BotPath (PartitionLattice n))
    (hμ : μ.endpoint = ⊤) (u : MergeVertex n) (hu : u ≠ rootVertex n) : FinPos n :=
  let hlt := vertexHeight_lt_of_ne_rootVertex hu
  let ktop : FinPos n := FinPos.mkPos n (by omega) le_rfl
  let D := univ.filter fun k : FinPos n ↦
    vertexHeight u < k.1 ∧ blockOf μ u ∉ (pathStep μ k.1).parts
  D.min' ⟨ktop, mem_filter.mpr ⟨mem_univ _, hlt, blockOf_notMem_top_of_ne_rootVertex hμ hu⟩⟩
private lemma maxPathParent_eq_iff {μ : Order.BotPath (PartitionLattice n)} (hμ : μ.endpoint = ⊤)
    {u : MergeVertex n} (hu : u ≠ rootVertex n) {k : FinPos n} :
    maxPathParent μ hμ u hu = k ↔
      blockOf μ u ∈ (pathStep μ (k.1 - 1)).mergedParts (pathStep μ k.1) := by
  have hcard : μ.carrier.card = n + 1 := (endpoint_eq_top_iff_card_carrier μ).mp hμ
  have hlt_u : vertexHeight u < n := vertexHeight_lt_of_ne_rootVertex hu
  let ktop : FinPos n := FinPos.mkPos n (by omega) le_rfl
  let D := univ.filter fun m : FinPos n ↦
    vertexHeight u < m.1 ∧ blockOf μ u ∉ (pathStep μ m.1).parts
  have hD : D.Nonempty := ⟨ktop, mem_filter.mpr
    ⟨mem_univ _, hlt_u, blockOf_notMem_top_of_ne_rootVertex hμ hu⟩⟩
  change D.min' hD = k ↔ _; rw [Finpartition.mem_mergedParts_iff]
  constructor
  · intro hmin_eq; subst hmin_eq
    obtain ⟨_, hlt_m, hnot_m⟩ := mem_filter.mp (min'_mem D hD)
    have hm_pos : 1 ≤ (D.min' hD).1 := (D.min' hD).one_le
    refine ⟨?_, hnot_m⟩
    rcases eq_or_lt_of_le (by omega : vertexHeight u ≤ (D.min' hD).1 - 1) with heq | hgt
    · rw [← heq]; exact blockOf_mem_parts_height (by omega)
    · let m' : FinPos n := FinPos.mkPos ((D.min' hD).1 - 1) (by omega)
        (by have := (D.min' hD).val_le; omega)
      have hm'_not : m' ∉ D := fun hm' ↦ by
        have hle : (D.min' hD).1 ≤ m'.1 := Subtype.mk_le_mk.mp (min'_le D m' hm')
        dsimp only [m', FinPos.val_mkPos] at hle; omega
      by_contra hnot_prev; exact hm'_not (mem_filter.mpr ⟨mem_univ _, hgt, hnot_prev⟩)
  · rintro ⟨hmem_prev, hnot_k⟩
    have hk_le : k.1 ≤ n := k.val_le; have hk_pos : 1 ≤ k.1 := k.one_le
    have hle_prev : vertexHeight u ≤ k.1 - 1 := vertexHeight_le_of_blockOf_mem (by omega) hmem_prev
    have hk_in : k ∈ D := mem_filter.mpr ⟨mem_univ _, by omega, hnot_k⟩
    refine le_antisymm (min'_le D k hk_in) ?_
    by_contra hnot_le
    have hlt_min : D.min' hD < k := lt_of_not_ge hnot_le
    have hlt_val : (D.min' hD).1 < k.1 := hlt_min
    obtain ⟨_, hgt_min, hnot_min⟩ := mem_filter.mp (min'_mem D hD)
    exact hnot_min (mem_parts_of_le_of_le
      (pathStep_le_of_le hgt_min.le (by omega))
      (pathStep_le_of_le (by omega : (D.min' hD).1 ≤ k.1 - 1) (by omega))
      (blockOf_mem_parts_height (by omega)) hmem_prev)
private lemma maxPathParent_lower {μ : Order.BotPath (PartitionLattice n)} (hμ : μ.endpoint = ⊤)
    (u : MergeVertex n) (hu : u ≠ rootVertex n) :
    isLowerVertex u (.inr (maxPathParent μ hμ u hu)) := by
  have hcard : μ.carrier.card = n + 1 := (endpoint_eq_top_iff_card_carrier μ).mp hμ
  have hmem := (Finpartition.mem_mergedParts_iff.mp ((maxPathParent_eq_iff hμ hu).mp rfl)).1
  have hle := vertexHeight_le_of_blockOf_mem (γ := μ) (u := u)
    (by have := vertexHeight_le u; omega) hmem
  have hpos := (maxPathParent μ hμ u hu).one_le
  rw [isLowerVertex_iff_vertexHeight_lt, vertexHeight_inr]; omega
private lemma maxPathParent_fiber {μ : Order.BotPath (PartitionLattice n)} (hμ : μ.endpoint = ⊤)
    (k : FinPos n) :
    (univ.filter fun u : {u : MergeVertex n // u ≠ rootVertex n} ↦
      maxPathParent μ hμ u.1 u.2 = k).card = 2 := by
  have hcard : μ.carrier.card = n + 1 := (endpoint_eq_top_iff_card_carrier μ).mp hμ
  have hk1 : 1 ≤ k.1 := k.one_le; have hkle : k.1 ≤ n := k.val_le
  let F := univ.filter fun u : {u : MergeVertex n // u ≠ rootVertex n} ↦
    maxPathParent μ hμ u.1 u.2 = k
  let W := (pathStep μ (k.1 - 1)).mergedParts (pathStep μ k.1)
  have himg : F.image (fun u ↦ blockOf μ u.1) = W := by
    ext A; rw [mem_image]
    refine ⟨?_, fun hAW ↦ ?_⟩
    · rintro ⟨u, huF, rfl⟩; exact (maxPathParent_eq_iff hμ u.2).mp (mem_filter.mp huF).2
    · obtain ⟨u, hu_le, rfl⟩ := exists_blockOf_eq_of_mem_parts (γ := μ) (r := k.1 - 1)
        (by omega) (Finpartition.mem_mergedParts_iff.mp hAW).1
      have hu_ne : u ≠ rootVertex n := fun hr ↦ by rw [hr, vertexHeight_rootVertex] at hu_le; omega
      exact ⟨⟨u, hu_ne⟩, mem_filter.mpr ⟨mem_univ _, (maxPathParent_eq_iff hμ hu_ne).mpr hAW⟩, rfl⟩
  have hinj : Set.InjOn (fun u : {u : MergeVertex n // u ≠ rootVertex n} ↦ blockOf μ u.1) F :=
    fun u₁ _ u₂ _ heq ↦ Subtype.ext (blockOf_injOn
      (by have := vertexHeight_le u₁.1; omega) (by have := vertexHeight_le u₂.1; omega) heq)
  have hcov : pathStep μ (k.1 - 1) ⋖ pathStep μ k.1 := by
    simpa only [Nat.sub_add_cancel hk1] using pathStep_covBy_succ (γ := μ) (r := k.1 - 1) (by omega)
  obtain ⟨h2ref, hsp1⟩ := Finpartition.covBy_iff_isTwoRefinement_card_splitParts.mp hcov
  rw [← card_image_of_injOn hinj, himg, Finpartition.card_mergedParts h2ref, hsp1]

private noncomputable def treeOfMaxPath (μ : Order.BotPath (PartitionLattice n))
    (hμ : μ.endpoint = ⊤) : CombMergeTree n :=
  CombMergeTree.ofParentMap (maxPathParent μ hμ) (maxPathParent_lower hμ) (maxPathParent_fiber hμ)
private lemma treeOfMaxPath_adj {μ : Order.BotPath (PartitionLattice n)} (hμ : μ.endpoint = ⊤)
    {u v : MergeVertex n} :
    (treeOfMaxPath μ hμ).graph.Adj u v ↔
      (∃ hu : u ≠ rootVertex n, v = .inr (maxPathParent μ hμ u hu)) ∨
        (∃ hv : v ≠ rootVertex n, u = .inr (maxPathParent μ hμ v hv)) := Iff.rfl
private lemma stage_treeOfMaxPath_eq {γ μ₁ μ₂ : Order.BotPath (PartitionLattice n)}
    (hμ₁ : μ₁.endpoint = ⊤) (hμ₂ : μ₂.endpoint = ⊤) (h₁ : γ ≤ μ₁) (h₂ : γ ≤ μ₂) :
    (treeOfMaxPath μ₁ hμ₁).stage (γ.carrier.card - 1) =
      (treeOfMaxPath μ₂ hμ₂).stage (γ.carrier.card - 1) := by
  have hpos : 0 < γ.carrier.card := γ.carrier_nonempty.card_pos
  let k := γ.carrier.card - 1
  have hdir {μa μb : Order.BotPath (PartitionLattice n)} (ha : μa.endpoint = ⊤)
      (hb : μb.endpoint = ⊤) (hγa : γ ≤ μa) (hγb : γ ≤ μb) {u : MergeVertex n} {j : FinPos n}
      (hu_k : u ∈ stageVerts n k) (hj_k : (.inr j : MergeVertex n) ∈ stageVerts n k)
      (hu_ne : u ≠ rootVertex n) (hp : maxPathParent μa ha u hu_ne = j) :
      maxPathParent μb hb u hu_ne = j := by
    have hm := (maxPathParent_eq_iff ha hu_ne).mp hp
    have hu_lt : vertexHeight u < γ.carrier.card :=
      Nat.lt_of_le_of_lt (mem_stageVerts_iff.mp hu_k) (by omega)
    have hj_lt : j.1 < γ.carrier.card :=
      Nat.lt_of_le_of_lt (inr_mem_stageVerts_iff.mp hj_k) (by omega)
    rw [blockOf_eq_of_le hγa hu_lt, pathStep_eq_of_le hγa (by omega : j.1 - 1 < γ.carrier.card),
      pathStep_eq_of_le hγa hj_lt, ← blockOf_eq_of_le hγb hu_lt,
      ← pathStep_eq_of_le hγb (by omega : j.1 - 1 < γ.carrier.card),
      ← pathStep_eq_of_le hγb hj_lt] at hm
    exact (maxPathParent_eq_iff hb hu_ne).mpr hm
  refine Subgraph.ext rfl (funext₂ fun u v ↦ propext ?_)
  simp only [CombMergeTree.stage_adj, treeOfMaxPath_adj]
  refine ⟨fun ⟨hu, hv, hadj⟩ ↦ ⟨hu, hv, ?_⟩, fun ⟨hu, hv, hadj⟩ ↦ ⟨hu, hv, ?_⟩⟩
  · rcases hadj with ⟨hu_ne, rfl⟩ | ⟨hv_ne, rfl⟩
    · exact Or.inl ⟨hu_ne, congrArg Sum.inr (hdir hμ₁ hμ₂ h₁ h₂ hu hv hu_ne rfl).symm⟩
    · exact Or.inr ⟨hv_ne, congrArg Sum.inr (hdir hμ₁ hμ₂ h₁ h₂ hv hu hv_ne rfl).symm⟩
  · rcases hadj with ⟨hu_ne, rfl⟩ | ⟨hv_ne, rfl⟩
    · exact Or.inl ⟨hu_ne, congrArg Sum.inr (hdir hμ₂ hμ₁ h₂ h₁ hu hv hu_ne rfl).symm⟩
    · exact Or.inr ⟨hv_ne, congrArg Sum.inr (hdir hμ₂ hμ₁ h₂ h₁ hv hu hv_ne rfl).symm⟩

private lemma stageLevel_of_subgraph_eq_stage {H : PartialMergeTree n} {T : CombMergeTree n}
    {k : ℕ} (hk : k ≤ n) (h : H.subgraph = T.stage k) : H.stageLevel = k := by
  have iff_le : ∀ j : FinPos n, j.1 ≤ H.stageLevel ↔ j.1 ≤ k := fun j ↦ by
    rw [← H.inr_mem_verts_iff, h, CombMergeTree.verts_stage, inr_mem_stageVerts_iff]
  refine le_antisymm ?_ ?_
  · by_contra hgt
    exact hgt ((iff_le (FinPos.mkPos H.stageLevel (by omega) H.stageLevel_le)).mp le_rfl)
  · by_contra hlt; exact hlt ((iff_le (FinPos.mkPos k (by omega) hk)).mpr le_rfl)

private abbrev combTreeStagePartial (T : CombMergeTree n) (r : ℕ) (hr : r ≤ n) :
    PartialMergeTree n := ⟨T.stage r, ⟨T, r, hr, rfl⟩⟩
private lemma exists_inr_parent (T : CombMergeTree n) (u : MergeVertex n) (hu : u ≠ rootVertex n) :
    ∃ j : FinPos n, T.graph.Adj u (.inr j) ∧ isLowerVertex u (.inr j) := by
  obtain ⟨v, ⟨hadj, hlow⟩, -⟩ := T.unique_parent u hu
  rcases v with i | j
  · exact False.elim (not_isLowerVertex_inl u i hlow)
  · exact ⟨j, hadj, hlow⟩
private noncomputable def combTreeParent (T : CombMergeTree n) (u : MergeVertex n)
    (hu : u ≠ rootVertex n) : FinPos n := (exists_inr_parent T u hu).choose
private lemma combTreeParent_spec (T : CombMergeTree n) (u : MergeVertex n)
    (hu : u ≠ rootVertex n) :
    T.graph.Adj u (.inr (combTreeParent T u hu)) ∧
      isLowerVertex u (.inr (combTreeParent T u hu)) := (exists_inr_parent T u hu).choose_spec
private lemma combTreeParent_unique (T : CombMergeTree n) {u : MergeVertex n}
    (hu : u ≠ rootVertex n) {j : FinPos n} (hadj : T.graph.Adj u (.inr j))
    (hlow : isLowerVertex u (.inr j)) : j = combTreeParent T u hu := by
  have huniq := (T.unique_parent u hu).choose_spec.2
  exact Sum.inr.inj ((huniq (.inr j) ⟨hadj, hlow⟩).trans
    (huniq (.inr (combTreeParent T u hu)) (combTreeParent_spec T u hu)).symm)
private lemma combTreeParent_treeOfMaxPath {μ : Order.BotPath (PartitionLattice n)}
    (hμ : μ.endpoint = ⊤) (u : MergeVertex n) (hu : u ≠ rootVertex n) :
    combTreeParent (treeOfMaxPath μ hμ) u hu = maxPathParent μ hμ u hu :=
  (combTreeParent_unique (treeOfMaxPath μ hμ) hu
    ((treeOfMaxPath_adj hμ).mpr (Or.inl ⟨hu, rfl⟩)) (maxPathParent_lower hμ u hu)).symm

private lemma not_isPath_of_downward_first {T : CombMergeTree n} {r : ℕ} {c : (T.stage r).verts}
    (hc_no : ∀ w : (T.stage r).verts, ¬ ((T.stage r).coe.Adj c w ∧ isLowerVertex c.1 w.1)) :
    ∀ {y : (T.stage r).verts} (rest : (T.stage r).coe.Walk y c) {u : (T.stage r).verts},
      rest.IsPath → u ∉ rest.support → (T.stage r).coe.Adj y u → isLowerVertex y.1 u.1 → False
  | _, .nil, u, _, _, hadj, hlow => hc_no u ⟨hadj, hlow⟩
  | y, @Walk.cons _ _ _ z _ hadj_yz rest₂, u, hpath, hu_not, hadj_yu, hlow_yu => by
      obtain ⟨hpath₂, hy_not⟩ := (Walk.cons_isPath_iff hadj_yz rest₂).mp hpath
      have hzu : z ≠ u := fun h ↦ hu_not (h ▸ List.mem_cons_of_mem _ rest₂.start_mem_support)
      have hlow_zy : isLowerVertex z.1 y.1 :=
        (T.adj_orientation (CombMergeTree.stage_adj.mp hadj_yz).2.2).resolve_left fun hlow_yz ↦ by
          have hy_ne : y.1 ≠ rootVertex n :=
            fun hr ↦ not_isLowerVertex_rootVertex u.1 (hr ▸ hlow_yu)
          have huniq := (T.unique_parent y.1 hy_ne).choose_spec.2
          have heq := (huniq z.1 ⟨(CombMergeTree.stage_adj.mp hadj_yz).2.2, hlow_yz⟩).trans
            (huniq u.1 ⟨(CombMergeTree.stage_adj.mp hadj_yu).2.2, hlow_yu⟩).symm
          exact hzu (Subtype.ext heq)
      exact not_isPath_of_downward_first hc_no rest₂ hpath₂ hy_not hadj_yz.symm hlow_zy
private lemma eq_of_reachable_stage_no_upper {T : CombMergeTree n} {r : ℕ}
    {u c : (T.stage r).verts}
    (hu_no : ∀ w : (T.stage r).verts, ¬ ((T.stage r).coe.Adj u w ∧ isLowerVertex u.1 w.1))
    (hc_no : ∀ w : (T.stage r).verts, ¬ ((T.stage r).coe.Adj c w ∧ isLowerVertex c.1 w.1))
    (hreach : (T.stage r).coe.Reachable u c) : u = c := by
  classical
  obtain ⟨q, hq⟩ := hreach.some.toPath
  cases q with
  | nil => rfl
  | @cons _ y _ hadj rest =>
      rcases T.adj_orientation (CombMergeTree.stage_adj.mp hadj).2.2 with hup | hdown
      · exact False.elim (hu_no y ⟨hadj, hup⟩)
      · obtain ⟨hpath_rest, hu_not⟩ := (Walk.cons_isPath_iff hadj rest).mp hq
        exact False.elim (not_isPath_of_downward_first hc_no rest hpath_rest hu_not hadj.symm hdown)

private lemma leafComponent_combTreeStagePartial_zero (T : CombMergeTree n) (i : Fin (n + 1))
    (hv : (.inl i : MergeVertex n) ∈ (combTreeStagePartial T 0 (Nat.zero_le n)).subgraph.verts) :
    (combTreeStagePartial T 0 (Nat.zero_le n)).leafComponent (.inl i) hv = {i} := by
  have hbot : combTreeStagePartial T 0 (Nat.zero_le n) = ⊥ :=
    PartialMergeTree.stageLevel_eq_zero_iff.mp (stageLevel_of_subgraph_eq_stage (Nat.zero_le n) rfl)
  revert hv; rw [hbot]; intro hv; ext a
  simp only [PartialMergeTree.mem_leafComponent_iff, mem_singleton]
  refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ by subst h; exact Reachable.refl _⟩
  cases p with
  | nil => rfl
  | cons hadj _ => exact False.elim (PartialMergeTree.not_bot_adj _ _ hadj)

private lemma splitParts_leafPartition_combTreeStagePartial (T : CombMergeTree n) (j : FinPos n)
    (hv : (.inr j : MergeVertex n) ∈ (combTreeStagePartial T j.1 j.val_le).subgraph.verts) :
    (combTreeStagePartial T (j.1 - 1) (by have := j.val_le; omega)).leafPartition.splitParts
      (combTreeStagePartial T j.1 j.val_le).leafPartition =
      {(combTreeStagePartial T j.1 j.val_le).leafComponent (.inr j) hv} := by
  have hj1 : 1 ≤ j.1 := j.one_le; have hjle : j.1 ≤ n := j.val_le
  let Hprev := combTreeStagePartial T (j.1 - 1) (by omega)
  let Hcur := combTreeStagePartial T j.1 hjle
  have hle_pc : Hprev ≤ Hcur := T.stage_mono (by omega)
  have hlev_cur : Hcur.stageLevel = j.1 := stageLevel_of_subgraph_eq_stage hjle rfl
  have hcov_pc : Hprev ⋖ Hcur := (PartialMergeTree.covBy_iff_stageLevel_add_one hle_pc).mpr (by
    rw [stageLevel_of_subgraph_eq_stage (by omega) rfl, hlev_cur]; omega)
  obtain ⟨c₁, c₂, hc_ne, hpair⟩ := Hcur.exists_pair_childrenOfInternal (j := j) hlev_cur.ge
  obtain ⟨hc₁_v, hc₂_v, hcomp_ne, hmerge⟩ :=
    PartialMergeTree.leafPartition_eq_mergeParts_of_covBy hcov_pc hlev_cur.symm hc_ne hpair
  have hsp : Hprev.leafPartition.splitParts Hcur.leafPartition =
      {Hprev.leafComponent c₁ hc₁_v ∪ Hprev.leafComponent c₂ hc₂_v} := by
    rw [hmerge]; exact Finpartition.splitParts_mergeParts Hprev.leafPartition _ _ hcomp_ne
  let U := Hprev.leafComponent c₁ hc₁_v ∪ Hprev.leafComponent c₂ hc₂_v
  have hU_mem : U ∈ Hcur.leafPartition.parts :=
    Finpartition.splitParts_subset_parts _ _ (hsp ▸ mem_singleton_self U)
  have hsub : U ⊆ Hcur.leafComponent (.inr j) hv := by
    intro a ha; rw [PartialMergeTree.mem_leafComponent_iff]
    rcases mem_union.mp ha with ha₁ | ha₂
    · have hadj₁ : Hcur.subgraph.coe.Adj ⟨c₁, hle_pc.1 hc₁_v⟩ ⟨.inr j, hv⟩ :=
        (PartialMergeTree.mem_childrenOfInternal_iff.mp (hpair ▸ mem_insert_self c₁ {c₂})).1
      exact ((PartialMergeTree.mem_leafComponent_iff.mp ha₁).map
        (Subgraph.inclusion hle_pc)).trans hadj₁.reachable
    · have hadj₂ : Hcur.subgraph.coe.Adj ⟨c₂, hle_pc.1 hc₂_v⟩ ⟨.inr j, hv⟩ :=
        (PartialMergeTree.mem_childrenOfInternal_iff.mp
          (hpair ▸ mem_insert_of_mem (mem_singleton_self c₂))).1
      exact ((PartialMergeTree.mem_leafComponent_iff.mp ha₂).map
        (Subgraph.inclusion hle_pc)).trans hadj₂.reachable
  obtain ⟨x, hx⟩ := Hcur.leafPartition.nonempty_of_mem_parts hU_mem
  rw [hsp, Hcur.leafPartition.eq_of_mem_parts (Hcur.leafComponent_mem_parts hv) hU_mem (hsub hx) hx]

private lemma leafComponent_combTreeStagePartial_stay (T : CombMergeTree n) (u : MergeVertex n)
    (hu : u ≠ rootVertex n) :
    ∀ r (hr_low : vertexHeight u ≤ r) (hr_hi : r < (combTreeParent T u hu).1),
      (combTreeStagePartial T r (hr_hi.le.trans (combTreeParent T u hu).val_le)).leafComponent
        u hr_low =
        (combTreeStagePartial T (vertexHeight u) (vertexHeight_le u)).leafComponent u
          (Nat.le_refl (vertexHeight u))
  | 0, hr_low, _ => by
      have h0 : vertexHeight u = 0 := Nat.eq_zero_of_le_zero hr_low
      revert hr_low; simp only [h0]; exact fun _ ↦ trivial
  | r + 1, hr_low, hr_hi => by
      rcases Nat.eq_or_lt_of_le hr_low with heq | hlt_low
      · revert hr_low hr_hi; simp only [← heq]; exact fun _ _ ↦ trivial
      · have hr_le : vertexHeight u ≤ r := Nat.lt_succ_iff.mp hlt_low
        have hprev_eq := leafComponent_combTreeStagePartial_stay T u hu r hr_le
          (Nat.lt_of_succ_lt hr_hi)
        have hrs_le : r + 1 ≤ n := hr_hi.le.trans (combTreeParent T u hu).val_le
        let Hr := combTreeStagePartial T r (by omega)
        let Hs := combTreeStagePartial T (r + 1) hrs_le
        have hle_rs : Hr ≤ Hs := T.stage_mono (Nat.le_succ r)
        have hlev_s : Hs.stageLevel = r + 1 := stageLevel_of_subgraph_eq_stage hrs_le rfl
        have hcov_rs : Hr ⋖ Hs := (PartialMergeTree.covBy_iff_stageLevel_add_one hle_rs).mpr (by
          rw [stageLevel_of_subgraph_eq_stage (by omega) rfl, hlev_s])
        let j : FinPos n := FinPos.mkPos (r + 1) (Nat.le_add_left 1 r) hrs_le
        obtain ⟨c₁, c₂, hc_ne, hpair⟩ := Hs.exists_pair_childrenOfInternal (j := j) hlev_s.ge
        obtain ⟨hc₁_v, hc₂_v, _, hmerge⟩ :=
          PartialMergeTree.leafPartition_eq_mergeParts_of_covBy hcov_rs hlev_s.symm hc_ne hpair
        have hu_no : ∀ w : Hr.subgraph.verts,
            ¬ (Hr.subgraph.coe.Adj ⟨u, hr_le⟩ w ∧ isLowerVertex u w.1) := by
          rintro ⟨w, hw⟩ ⟨hadj, hlow⟩
          rcases w with i | k
          · exact not_isLowerVertex_inl u i hlow
          · have hk_eq := combTreeParent_unique T hu (CombMergeTree.stage_adj.mp hadj).2.2 hlow
            have hk_le : k.1 ≤ r := inr_mem_stageVerts_iff.mp hw; rw [hk_eq] at hk_le; omega
        have hc_no {c : MergeVertex n} (hc_ch : c ∈ Hs.childrenOfInternal j)
            (hc_v : c ∈ Hr.subgraph.verts) :
            ∀ w : Hr.subgraph.verts,
              ¬ (Hr.subgraph.coe.Adj ⟨c, hc_v⟩ w ∧ isLowerVertex c w.1) := by
          obtain ⟨hadj_j, hlow_j⟩ := PartialMergeTree.mem_childrenOfInternal_iff.mp hc_ch
          have hc_ne_root : c ≠ rootVertex n :=
            fun hr_c ↦ not_isLowerVertex_rootVertex (.inr j) (hr_c ▸ hlow_j)
          have hj_eq := combTreeParent_unique T hc_ne_root
            (CombMergeTree.stage_adj.mp hadj_j).2.2 hlow_j
          rintro ⟨w, hw⟩ ⟨hadj, hlow⟩
          rcases w with i | k
          · exact not_isLowerVertex_inl c i hlow
          · have hk_eq := combTreeParent_unique T hc_ne_root
              (CombMergeTree.stage_adj.mp hadj).2.2 hlow
            have hk_le : k.1 ≤ r := inr_mem_stageVerts_iff.mp hw
            rw [← hj_eq.trans hk_eq.symm] at hk_le; dsimp only [j, FinPos.val_mkPos] at hk_le; omega
        have hcomp_ne_child {c : MergeVertex n} (hc_ch : c ∈ Hs.childrenOfInternal j)
            (hc_v : c ∈ Hr.subgraph.verts) :
            Hr.leafComponent u hr_le ≠ Hr.leafComponent c hc_v := fun heq_c ↦ by
          obtain ⟨i₀, hi₀⟩ :=
            Hr.leafPartition.nonempty_of_mem_parts (Hr.leafComponent_mem_parts hr_le)
          have heq_uc : (⟨u, hr_le⟩ : Hr.subgraph.verts) = ⟨c, hc_v⟩ :=
            eq_of_reachable_stage_no_upper hu_no (hc_no hc_ch hc_v)
              ((PartialMergeTree.mem_leafComponent_iff.mp hi₀).symm.trans
                (PartialMergeTree.mem_leafComponent_iff.mp (heq_c ▸ hi₀)))
          obtain rfl : u = c := congrArg Subtype.val heq_uc
          obtain ⟨hadj_j, hlow_j⟩ := PartialMergeTree.mem_childrenOfInternal_iff.mp hc_ch
          have hj_eq := combTreeParent_unique T hu (CombMergeTree.stage_adj.mp hadj_j).2.2 hlow_j
          rw [← hj_eq] at hr_hi; dsimp only [j, FinPos.val_mkPos] at hr_hi; omega
        have hne₁ := hcomp_ne_child (hpair ▸ mem_insert_self c₁ {c₂}) hc₁_v
        have hne₂ := hcomp_ne_child (hpair ▸ mem_insert_of_mem (mem_singleton_self c₂)) hc₂_v
        have hmem_s : Hr.leafComponent u hr_le ∈ Hs.leafPartition.parts := by
          rw [hmerge, Finpartition.parts_mergeParts]
          exact mem_insert_of_mem (mem_erase.mpr ⟨hne₂, mem_erase.mpr
            ⟨hne₁, Hr.leafComponent_mem_parts hr_le⟩⟩)
        have hsub : Hr.leafComponent u hr_le ⊆ Hs.leafComponent u hr_low := fun a ha ↦
          PartialMergeTree.mem_leafComponent_iff.mpr
            ((PartialMergeTree.mem_leafComponent_iff.mp ha).map (Subgraph.inclusion hle_rs))
        obtain ⟨x, hx⟩ := Hs.leafPartition.nonempty_of_mem_parts hmem_s
        exact (Hs.leafPartition.eq_of_mem_parts (Hs.leafComponent_mem_parts hr_low)
          hmem_s (hsub hx) hx).trans hprev_eq

private lemma leafPartition_stage_treeOfMaxPath {μ : Order.BotPath (PartitionLattice n)}
    (hμ : μ.endpoint = ⊤) (r : ℕ) (hr : r ≤ n) :
    (combTreeStagePartial (treeOfMaxPath μ hμ) r hr).leafPartition = pathStep μ r := by
  have hcard : μ.carrier.card = n + 1 := (endpoint_eq_top_iff_card_carrier μ).mp hμ
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | m
    · have hH0 : combTreeStagePartial (treeOfMaxPath μ hμ) 0 hr = ⊥ :=
        PartialMergeTree.stageLevel_eq_zero_iff.mp (stageLevel_of_subgraph_eq_stage hr rfl)
      rw [hH0, PartialMergeTree.leafPartition_bot, pathStep_zero]
    · let T := treeOfMaxPath μ hμ
      let Hm := combTreeStagePartial T m (by omega)
      let Hs := combTreeStagePartial T (m + 1) hr
      have hle_ms : Hm ≤ Hs := T.stage_mono (Nat.le_succ m)
      have hlev_s : Hs.stageLevel = m + 1 := stageLevel_of_subgraph_eq_stage hr rfl
      have hcov_ms : Hm ⋖ Hs := (PartialMergeTree.covBy_iff_stageLevel_add_one hle_ms).mpr (by
        rw [stageLevel_of_subgraph_eq_stage (by omega) rfl, hlev_s])
      let j : FinPos n := FinPos.mkPos (m + 1) (Nat.le_add_left 1 m) hr
      obtain ⟨c₁, c₂, hc_ne, hpair⟩ := Hs.exists_pair_childrenOfInternal (j := j) hlev_s.ge
      obtain ⟨hc₁_v, hc₂_v, _, hmerge⟩ :=
        PartialMergeTree.leafPartition_eq_mergeParts_of_covBy hcov_ms hlev_s.symm hc_ne hpair
      have hcomp_child {c : MergeVertex n} (hc_ch : c ∈ Hs.childrenOfInternal j)
          (hc_v : c ∈ Hm.subgraph.verts) :
          Hm.leafComponent c hc_v = blockOf μ c ∧
            blockOf μ c ∈ (pathStep μ m).mergedParts (pathStep μ (m + 1)) := by
        obtain ⟨hadj, hlow⟩ := PartialMergeTree.mem_childrenOfInternal_iff.mp hc_ch
        have hc_ne_r : c ≠ rootVertex n :=
          fun hrc ↦ not_isLowerVertex_rootVertex (.inr j) (hrc ▸ hlow)
        have hp_eq : combTreeParent T c hc_ne_r = j :=
          (combTreeParent_unique T hc_ne_r (CombMergeTree.stage_adj.mp hadj).2.2 hlow).symm
        have hm_lt : m < (combTreeParent T c hc_ne_r).1 := by rw [hp_eq]; dsimp [j]; omega
        have hstay := leafComponent_combTreeStagePartial_stay T c hc_ne_r m hc_v hm_lt
        have hinit : (combTreeStagePartial T (vertexHeight c) (vertexHeight_le c)).leafComponent
            c (Nat.le_refl (vertexHeight c)) = blockOf μ c := by
          rcases c with i | k
          · exact leafComponent_combTreeStagePartial_zero T i _
          · have hk_le_m : k.1 ≤ m := inr_mem_stageVerts_iff.mp hc_v
            have hsp := splitParts_leafPartition_combTreeStagePartial T k (Nat.le_refl k.1)
            rw [ih (k.1 - 1) (by omega) (by omega), ih k.1 (by omega) k.val_le,
              splitParts_eq_singleton_blockOf (by omega : k.1 < μ.carrier.card)] at hsp
            exact singleton_inj.mp hsp.symm
        have hmp : maxPathParent μ hμ c hc_ne_r = j :=
          (combTreeParent_treeOfMaxPath hμ c hc_ne_r).symm.trans hp_eq
        refine ⟨hstay.trans hinit, ?_⟩
        simpa only [j, FinPos.val_mkPos, Nat.add_sub_cancel] using
          (maxPathParent_eq_iff hμ hc_ne_r).mp hmp
      obtain ⟨hcomp₁, hm₁⟩ := hcomp_child (hpair ▸ mem_insert_self c₁ {c₂}) hc₁_v
      obtain ⟨hcomp₂, hm₂⟩ :=
        hcomp_child (hpair ▸ mem_insert_of_mem (mem_singleton_self c₂)) hc₂_v
      have hcov_step : pathStep μ m ⋖ pathStep μ (m + 1) := pathStep_covBy_succ (by omega)
      obtain ⟨I, hI, J, hJ, hIJ, hstep_eq⟩ := Finpartition.covBy_iff_exists_mergeParts.mp hcov_step
      have hW_eq : (pathStep μ m).mergedParts (pathStep μ (m + 1)) = {I, J} :=
        hstep_eq ▸ Finpartition.mergedParts_mergeParts (pathStep μ m) hI hJ hIJ
      have hb_ne : blockOf μ c₁ ≠ blockOf μ c₂ := fun heq ↦
        hc_ne (blockOf_injOn (by have := vertexHeight_le c₁; omega)
          (by have := vertexHeight_le c₂; omega) heq)
      have hm₁' : blockOf μ c₁ ∈ ({I, J} : Finset _) := hW_eq ▸ hm₁
      have hm₂' : blockOf μ c₂ ∈ ({I, J} : Finset _) := hW_eq ▸ hm₂
      have h1_or : blockOf μ c₁ = I ∧ blockOf μ c₂ = J ∨ blockOf μ c₁ = J ∧ blockOf μ c₂ = I := by
        simp only [mem_insert, mem_singleton] at hm₁' hm₂'
        rcases hm₁' with h1 | h1 <;> rcases hm₂' with h2 | h2
        · exact False.elim (hb_ne (h1.trans h2.symm))
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact False.elim (hb_ne (h1.trans h2.symm))
      have hmerge' : ∀ (h₁ : blockOf μ c₁ ∈ (pathStep μ m).parts)
          (h₂ : blockOf μ c₂ ∈ (pathStep μ m).parts),
          (pathStep μ m).mergeParts h₁ h₂ = pathStep μ (m + 1) := by
        intro h₁ h₂; rw [hstep_eq]
        rcases h1_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Finpartition.mergeParts_comm (pathStep μ m) hJ hI
      have hleaf_eq : ∀ (h₁ : Hm.leafComponent c₁ hc₁_v ∈ (pathStep μ m).parts)
          (h₂ : Hm.leafComponent c₂ hc₂_v ∈ (pathStep μ m).parts),
          (pathStep μ m).mergeParts h₁ h₂ = pathStep μ (m + 1) := by
        rw [hcomp₁, hcomp₂]; exact hmerge'
      have ihm : Hm.leafPartition = pathStep μ m := ih m (Nat.lt_succ_self m) (by omega)
      rw [hmerge]; revert hleaf_eq; rw [← ihm]; exact fun hfn ↦ hfn _ _

end PartitionPathHelpers

namespace PartialMergeTree
section Iso
variable {n : ℕ}

private lemma prefixStage_prefixStage (H : PartialMergeTree n) (r s : ℕ) :
    (H.prefixStage s).prefixStage r = H.prefixStage (min r s) := by
  have h₁ : (H.prefixStage s).prefixStage r ≤ H :=
    ((H.prefixStage s).prefixStage_le r).trans (H.prefixStage_le s)
  have h₂ : H.prefixStage (min r s) ≤ H := H.prefixStage_le (min r s)
  have hlev : ((H.prefixStage s).prefixStage r).stageLevel =
      (H.prefixStage (min r s)).stageLevel := by
    rw [stageLevel_prefixStage, stageLevel_prefixStage, stageLevel_prefixStage, min_assoc]
  rw [le_iff_prefix.mp h₁, le_iff_prefix.mp h₂, hlev]
private lemma prefixStage_eq_prefixStage_min (H : PartialMergeTree n) (r : ℕ) :
    H.prefixStage r = H.prefixStage (min r H.stageLevel) := by
  simpa only [stageLevel_prefixStage] using le_iff_prefix.mp (H.prefixStage_le r)
private lemma prefixStage_covBy_succ {H : PartialMergeTree n} {r : ℕ} (hr : r < H.stageLevel) :
    H.prefixStage r ⋖ H.prefixStage (r + 1) :=
  (covBy_iff_stageLevel_add_one (H.prefixStage_mono_right (Nat.le_succ r))).mpr
    (by rw [stageLevel_prefixStage, stageLevel_prefixStage, min_eq_left hr.le,
      min_eq_left (by omega)])

/-- Saturated path in `PartitionLattice n` induced by the connected-component leaf partitions of
the prefix stages of `H : PartialMergeTree n`. -/
noncomputable def toBotPath (H : PartialMergeTree n) : Order.BotPath (PartitionLattice n) where
  carrier := (range (H.stageLevel + 1)).image fun r ↦ (H.prefixStage r).leafPartition
  isChain' := by
    exact stepChain_isChain (fun _ hr ↦ leafPartition_covBy_of_covBy (H.prefixStage_covBy_succ hr))
  isLeast' := by exact stepChain_isLeast H.leafPartition_prefixStage_zero
  covBy_of_consecutive' := by
    exact stepChain_covBy (fun _ hr ↦ leafPartition_covBy_of_covBy (H.prefixStage_covBy_succ hr))

/-- Explicit `carrier` formula for `PartialMergeTree.toBotPath`. -/
theorem carrier_toBotPath (H : PartialMergeTree n) :
    H.toBotPath.carrier =
      (range (H.stageLevel + 1)).image fun r ↦ (H.prefixStage r).leafPartition := rfl
/-- Membership characterization for `PartialMergeTree.toBotPath`. -/
theorem mem_toBotPath_iff {H : PartialMergeTree n} {U : PartitionLattice n} :
    U ∈ H.toBotPath ↔ ∃ r ≤ H.stageLevel, (H.prefixStage r).leafPartition = U := by
  rw [← Order.BasedPath.mem_carrier, carrier_toBotPath, mem_image]
  simp only [mem_range, Nat.lt_succ_iff]
/-- The endpoint of `H.toBotPath` is `H.leafPartition`. -/
@[simp, grind =] theorem endpoint_toBotPath (H : PartialMergeTree n) :
    H.toBotPath.endpoint = H.leafPartition :=
  (endpoint_of_carrier_eq_image H.carrier_toBotPath
    (fun _ hr ↦ leafPartition_covBy_of_covBy (H.prefixStage_covBy_succ hr))).trans
    (by rw [H.prefixStage_stageLevel])
/-- The number of vertices in `H.toBotPath` is `H.stageLevel + 1`. -/
theorem card_carrier_toBotPath (H : PartialMergeTree n) :
    H.toBotPath.carrier.card = H.stageLevel + 1 :=
  card_of_carrier_eq_image H.carrier_toBotPath
    (fun _ hr ↦ leafPartition_covBy_of_covBy (H.prefixStage_covBy_succ hr))
/-- The bottom partial merge tree `⊥` maps to the bottom path `⊥`. -/
@[simp, grind =] theorem toBotPath_bot : (⊥ : PartialMergeTree n).toBotPath = ⊥ :=
  Order.BasedPath.endpoint_eq_base_iff.mp (by rw [endpoint_toBotPath, leafPartition_bot])
/-- Every prefix-stage leaf partition `(H.prefixStage r).leafPartition` lies on `H.toBotPath`. -/
theorem leafPartition_prefixStage_mem_toBotPath (H : PartialMergeTree n) (r : ℕ) :
    (H.prefixStage r).leafPartition ∈ H.toBotPath :=
  mem_toBotPath_iff.mpr
    ⟨min r H.stageLevel, Nat.min_le_right r H.stageLevel,
      by rw [← H.prefixStage_eq_prefixStage_min]⟩
/-- Monotonicity of `PartialMergeTree.toBotPath`. -/
theorem toBotPath_mono : Monotone (toBotPath (n := n)) := fun H₁ H₂ h U hU ↦ by
  obtain ⟨r, hr, rfl⟩ := mem_toBotPath_iff.mp hU
  refine mem_toBotPath_iff.mpr ⟨r, hr.trans (stageLevel_mono h), ?_⟩
  rw [le_iff_prefix.mp h, H₂.prefixStage_prefixStage r H₁.stageLevel, min_eq_left hr]
/-- Prefix-stage compatibility: `(H.prefixStage r).toBotPath` is the truncation of `H.toBotPath`
at `(H.prefixStage r).leafPartition`. -/
theorem toBotPath_prefixStage (H : PartialMergeTree n) (r : ℕ) :
    (H.prefixStage r).toBotPath =
      H.toBotPath.truncate (H.leafPartition_prefixStage_mem_toBotPath r) := by
  have h₁ : (H.prefixStage r).toBotPath ≤ H.toBotPath := toBotPath_mono (H.prefixStage_le r)
  have h₂ := H.toBotPath.truncate_le (H.leafPartition_prefixStage_mem_toBotPath r)
  have hend : (H.prefixStage r).toBotPath.endpoint =
      (H.toBotPath.truncate (H.leafPartition_prefixStage_mem_toBotPath r)).endpoint := by
    rw [endpoint_toBotPath, Order.BasedPath.endpoint_truncate]
  exact le_antisymm ((Order.BasedPath.le_iff_endpoint_le_of_le h₁ h₂).mpr hend.le)
    ((Order.BasedPath.le_iff_endpoint_le_of_le h₂ h₁).mpr hend.ge)

private lemma pathStep_toBotPath (H : PartialMergeTree n) {r : ℕ} (hr : r ≤ H.stageLevel) :
    pathStep H.toBotPath r = (H.prefixStage r).leafPartition := by
  have hcard : r < H.toBotPath.carrier.card := by rw [H.card_carrier_toBotPath]; omega
  suffices #(H.prefixStage r).leafPartition.parts + r = n + 1 from
    ((eq_pathStep_iff hcard).mpr ⟨mem_toBotPath_iff.mpr ⟨r, hr, rfl⟩, this⟩).symm
  induction r with
  | zero => rw [H.leafPartition_prefixStage_zero, card_parts_bot_partitionLattice]
  | succ r ih =>
    have hcov :=
      leafPartition_covBy_of_covBy (H.prefixStage_covBy_succ (by omega : r < H.stageLevel))
    have hc := (Finpartition.covBy_iff_card_parts.mp hcov).2
    have hprev := ih (by omega); omega
private lemma combTreeStagePartial_prefixStage (T : CombMergeTree n) {r : ℕ} (hr : r ≤ n) :
    (combTreeStagePartial T n le_rfl).prefixStage r = combTreeStagePartial T r hr := by
  have hle : combTreeStagePartial T r hr ≤ combTreeStagePartial T n le_rfl := T.stage_mono hr
  have heq := (le_iff_prefix.mp hle).symm
  rwa [stageLevel_of_subgraph_eq_stage hr rfl] at heq
private lemma leafPartition_combTreeStagePartial_n (T : CombMergeTree n) :
    (combTreeStagePartial T n le_rfl).leafPartition = ⊤ := by
  apply Finpartition.toSetoid_injective; rw [Finpartition.toSetoid_top]; ext ⟨i₁, _⟩ ⟨i₂, _⟩
  simp only [Finpartition.toSetoid_r_iff, Setoid.top_def, Pi.top_apply, Prop.top_eq_true, iff_true]
  rw [sameBlock_leafPartition_iff]
  obtain ⟨hconn, -⟩ := T.isTree; obtain ⟨p⟩ := hconn.preconnected (.inl i₁) (.inl i₂)
  let hom : T.graph →g (combTreeStagePartial T n le_rfl).subgraph.coe :=
    ⟨fun u ↦ ⟨u, vertexHeight_le u⟩, fun {u v} hadj ↦ ⟨vertexHeight_le u, vertexHeight_le v, hadj⟩⟩
  exact ⟨p.map hom⟩

private lemma treeOfMaxPath_toBotPath_combTree (T : CombMergeTree n) :
    treeOfMaxPath (combTreeStagePartial T n le_rfl).toBotPath
      ((endpoint_toBotPath _).trans (leafPartition_combTreeStagePartial_n T)) = T := by
  let μ := (combTreeStagePartial T n le_rfl).toBotPath
  have hμ : μ.endpoint = ⊤ :=
    (endpoint_toBotPath _).trans (leafPartition_combTreeStagePartial_n T)
  have hcard : μ.carrier.card = n + 1 := (endpoint_eq_top_iff_card_carrier μ).mp hμ
  have hlev_n : (combTreeStagePartial T n le_rfl).stageLevel = n :=
    stageLevel_of_subgraph_eq_stage le_rfl rfl
  have hstep (r : ℕ) (hr : r ≤ n) :
      pathStep μ r = (combTreeStagePartial T r hr).leafPartition := by
    have hr' : r ≤ (combTreeStagePartial T n le_rfl).stageLevel := by rw [hlev_n]; exact hr
    rw [pathStep_toBotPath _ hr', combTreeStagePartial_prefixStage T hr]
  have hcomp_init (u : MergeVertex n) :
      (combTreeStagePartial T (vertexHeight u) (vertexHeight_le u)).leafComponent u
        (Nat.le_refl (vertexHeight u)) = blockOf μ u := by
    rcases u with i | j
    · exact leafComponent_combTreeStagePartial_zero T i _
    · have hsp := splitParts_leafPartition_combTreeStagePartial T j (Nat.le_refl j.1)
      rw [← hstep (j.1 - 1) (by have := j.val_le; omega), ← hstep j.1 j.val_le,
        splitParts_eq_singleton_blockOf (by have := j.val_le; omega)] at hsp
      exact singleton_inj.mp hsp.symm
  have hparent_eq (u : MergeVertex n) (hu : u ≠ rootVertex n) :
      maxPathParent μ hμ u hu = combTreeParent T u hu := by
    let p := combTreeParent T u hu
    obtain ⟨hadj_p, hlow_p⟩ := combTreeParent_spec T u hu
    have hp1 : 1 ≤ p.1 := p.one_le; have hple : p.1 ≤ n := p.val_le
    have hu_lt_p : vertexHeight u < p.1 := isLowerVertex_iff_vertexHeight_lt.mp hlow_p
    let Hr := combTreeStagePartial T (p.1 - 1) (by omega)
    let Hs := combTreeStagePartial T p.1 hple
    have hle_rs : Hr ≤ Hs := T.stage_mono (by omega)
    have hlev_s : Hs.stageLevel = p.1 := stageLevel_of_subgraph_eq_stage hple rfl
    have hcov_rs : Hr ⋖ Hs := (covBy_iff_stageLevel_add_one hle_rs).mpr (by
      rw [stageLevel_of_subgraph_eq_stage (by omega) rfl, hlev_s]; omega)
    obtain ⟨c₁, c₂, hc_ne, hpair⟩ := Hs.exists_pair_childrenOfInternal (j := p) hlev_s.ge
    obtain ⟨hc₁_v, hc₂_v, hcomp_ne, hmerge⟩ :=
      leafPartition_eq_mergeParts_of_covBy hcov_rs hlev_s.symm hc_ne hpair
    have hu_ch : u ∈ Hs.childrenOfInternal p :=
      mem_childrenOfInternal_iff.mpr ⟨⟨hu_lt_p.le, Nat.le_refl p.1, hadj_p⟩, hlow_p⟩
    have hcomp_u := (leafComponent_combTreeStagePartial_stay T u hu (p.1 - 1)
      (by omega) (by change p.1 - 1 < p.1; omega)).trans (hcomp_init u)
    have hW : Hr.leafPartition.mergedParts Hs.leafPartition =
        {Hr.leafComponent c₁ hc₁_v, Hr.leafComponent c₂ hc₂_v} := by
      rw [hmerge]; exact Finpartition.mergedParts_mergeParts Hr.leafPartition _ _ hcomp_ne
    rw [maxPathParent_eq_iff hμ hu, hstep (p.1 - 1) (by omega), hstep p.1 hple, hW, ← hcomp_u]
    rw [hpair, mem_insert, mem_singleton] at hu_ch
    rcases hu_ch with rfl | rfl
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_singleton_self _)
  ext u v; rw [treeOfMaxPath_adj hμ]
  refine ⟨?_, fun hadj ↦ ?_⟩
  · rintro (⟨hu, rfl⟩ | ⟨hv, rfl⟩)
    · rw [hparent_eq u hu]; exact (combTreeParent_spec T u hu).1
    · rw [hparent_eq v hv]; exact (combTreeParent_spec T v hv).1.symm
  · rcases T.adj_orientation hadj with hlow | hlow
    · have hu : u ≠ rootVertex n := fun hr ↦ not_isLowerVertex_rootVertex v (hr ▸ hlow)
      rcases v with i | j
      · exact False.elim (not_isLowerVertex_inl u i hlow)
      · exact Or.inl ⟨hu, congrArg Sum.inr ((combTreeParent_unique T hu hadj hlow).trans
          (hparent_eq u hu).symm)⟩
    · have hv : v ≠ rootVertex n := fun hr ↦ not_isLowerVertex_rootVertex u (hr ▸ hlow)
      rcases u with i | j
      · exact False.elim (not_isLowerVertex_inl v i hlow)
      · exact Or.inr ⟨hv, congrArg Sum.inr ((combTreeParent_unique T hv hadj.symm hlow).trans
          (hparent_eq v hv).symm)⟩

/-- Surjectivity of `PartialMergeTree.toBotPath` onto `Order.BotPath (PartitionLattice n)`. -/
theorem toBotPath_surjective : Function.Surjective (toBotPath (n := n)) := fun γ ↦ by
  let hex := Order.BasedPath.endpoint_surjective_of_locallyFinite (le_top : γ.endpoint ≤ ⊤)
  let μ : Order.BotPath (PartitionLattice n) := γ.append hex.choose rfl
  have hγμ : γ ≤ μ := γ.le_append hex.choose rfl
  have hμ : μ.endpoint = ⊤ := (γ.endpoint_append hex.choose rfl).trans hex.choose_spec
  let T := treeOfMaxPath μ hμ
  have hpos : 0 < γ.carrier.card := γ.carrier_nonempty.card_pos
  have hk : γ.carrier.card - 1 ≤ n := by have := card_carrier_le_succ γ; omega
  let H : PartialMergeTree n := combTreeStagePartial T (γ.carrier.card - 1) hk
  have hlev : H.stageLevel = γ.carrier.card - 1 := stageLevel_of_subgraph_eq_stage hk rfl
  have hpre (r : ℕ) (hr : r ≤ γ.carrier.card - 1) :
      H.prefixStage r = combTreeStagePartial T r (hr.trans hk) := by
    have hle : combTreeStagePartial T r (hr.trans hk) ≤ H := T.stage_mono hr
    have heq := (le_iff_prefix.mp hle).symm
    rwa [stageLevel_of_subgraph_eq_stage (hr.trans hk) rfl] at heq
  refine ⟨H, Order.BasedPath.ext fun U ↦ ?_⟩
  rw [mem_toBotPath_iff, hlev]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [hpre r hr, leafPartition_stage_treeOfMaxPath hμ r (hr.trans hk),
      pathStep_eq_of_le hγμ (by omega : r < γ.carrier.card)]
    exact pathStep_mem (by omega)
  · intro hU
    have hr_lt : n + 1 - #U.parts < γ.carrier.card := by
      have hle_end : #γ.endpoint.parts ≤ #U.parts := Finpartition.card_mono (γ.le_endpoint hU)
      have hend := card_parts_endpoint_add_card_carrier γ; omega
    have hU_le : #U.parts ≤ n + 1 :=
      (Finpartition.card_mono (bot_le : ⊥ ≤ U)).trans_eq card_parts_bot_partitionLattice
    have hstep_eq : U = pathStep γ (n + 1 - #U.parts) :=
      (eq_pathStep_iff hr_lt).mpr ⟨hU, by omega⟩
    refine ⟨n + 1 - #U.parts, by omega, ?_⟩
    rw [hpre _ (by omega), leafPartition_stage_treeOfMaxPath hμ _ (by omega),
      pathStep_eq_of_le hγμ hr_lt, ← hstep_eq]

/-- Order reflection and preservation for `PartialMergeTree.toBotPath`. -/
theorem toBotPath_le_iff {H₁ H₂ : PartialMergeTree n} :
    H₁.toBotPath ≤ H₂.toBotPath ↔ H₁ ≤ H₂ := by
  refine ⟨fun hpath ↦ ?_, fun h ↦ toBotPath_mono h⟩
  obtain ⟨T₁, hsub₁⟩ := H₁.exists_tree_eq_stage; obtain ⟨T₂, hsub₂⟩ := H₂.exists_tree_eq_stage
  have hle₁ : H₁ ≤ combTreeStagePartial T₁ n le_rfl :=
    show H₁.subgraph ≤ T₁.stage n from hsub₁ ▸ T₁.stage_mono H₁.stageLevel_le
  have hle₂ : H₂ ≤ combTreeStagePartial T₂ n le_rfl :=
    show H₂.subgraph ≤ T₂.stage n from hsub₂ ▸ T₂.stage_mono H₂.stageLevel_le
  have hμ₁ : (combTreeStagePartial T₁ n le_rfl).toBotPath.endpoint = ⊤ :=
    (endpoint_toBotPath _).trans (leafPartition_combTreeStagePartial_n T₁)
  have hμ₂ : (combTreeStagePartial T₂ n le_rfl).toBotPath.endpoint = ⊤ :=
    (endpoint_toBotPath _).trans (leafPartition_combTreeStagePartial_n T₂)
  have hstage := stage_treeOfMaxPath_eq hμ₁ hμ₂ (toBotPath_mono hle₁)
    (hpath.trans (toBotPath_mono hle₂))
  rw [treeOfMaxPath_toBotPath_combTree T₁, treeOfMaxPath_toBotPath_combTree T₂,
    H₁.card_carrier_toBotPath, Nat.add_sub_cancel] at hstage
  have hcard : H₁.stageLevel ≤ H₂.stageLevel := by
    have hc := card_le_card hpath
    rw [H₁.card_carrier_toBotPath, H₂.card_carrier_toBotPath] at hc; omega
  rw [le_def, hsub₁, hstage, hsub₂]; exact T₂.stage_mono hcard
/-- Injectivity of `PartialMergeTree.toBotPath`. -/
theorem toBotPath_injective : Function.Injective (toBotPath (n := n)) :=
  fun _ _ h ↦ le_antisymm (toBotPath_le_iff.mp h.le) (toBotPath_le_iff.mp h.ge)
/-- Reconstruct a partial merge tree in `PartialMergeTree n` from a based path `γ` in
`PartitionLattice n`. -/
noncomputable def ofBotPath (γ : Order.BotPath (PartitionLattice n)) : PartialMergeTree n :=
  (toBotPath_surjective γ).choose
/-- Definitional formula for `PartialMergeTree.ofBotPath`. -/
theorem ofBotPath_def (γ : Order.BotPath (PartitionLattice n)) :
    ofBotPath γ = (toBotPath_surjective γ).choose := rfl
/-- Right inverse identity: `(ofBotPath γ).toBotPath = γ`. -/
@[simp, grind =] theorem toBotPath_ofBotPath (γ : Order.BotPath (PartitionLattice n)) :
    (ofBotPath γ).toBotPath = γ := (toBotPath_surjective γ).choose_spec
/-- Left inverse identity: `ofBotPath H.toBotPath = H`. -/
@[simp, grind =] theorem ofBotPath_toBotPath (H : PartialMergeTree n) : ofBotPath H.toBotPath = H :=
  toBotPath_injective (toBotPath_ofBotPath H.toBotPath)
/-- Monotonicity of `PartialMergeTree.ofBotPath`. -/
theorem ofBotPath_mono : Monotone (ofBotPath (n := n)) := fun _ _ h ↦
  toBotPath_le_iff.mp (by rwa [toBotPath_ofBotPath, toBotPath_ofBotPath])

end Iso
end PartialMergeTree

/-- Canonical order isomorphism $\mathcal{PCT}_n \simeq_o \tilde{\mathcal{P}}_n$ between partial
combinatorial merge trees `PartialMergeTree n` and based paths
`Order.BotPath (PartitionLattice n)`. -/
noncomputable def partialMergeTreeOrderIso (n : ℕ) :
    PartialMergeTree n ≃o Order.BotPath (PartitionLattice n) where
  toFun := PartialMergeTree.toBotPath
  invFun := PartialMergeTree.ofBotPath
  left_inv := PartialMergeTree.ofBotPath_toBotPath
  right_inv := PartialMergeTree.toBotPath_ofBotPath
  map_rel_iff' := PartialMergeTree.toBotPath_le_iff
/-- Definitional formula for `partialMergeTreeOrderIso`. -/
theorem partialMergeTreeOrderIso_def (n : ℕ) :
    partialMergeTreeOrderIso n =
      { toFun := PartialMergeTree.toBotPath
        invFun := PartialMergeTree.ofBotPath
        left_inv := PartialMergeTree.ofBotPath_toBotPath
        right_inv := PartialMergeTree.toBotPath_ofBotPath
        map_rel_iff' := PartialMergeTree.toBotPath_le_iff } := rfl
@[simp, grind =] theorem partialMergeTreeOrderIso_apply {n : ℕ} (H : PartialMergeTree n) :
    partialMergeTreeOrderIso n H = H.toBotPath := rfl
@[simp, grind =] theorem partialMergeTreeOrderIso_symm_apply {n : ℕ}
    (γ : Order.BotPath (PartitionLattice n)) :
    (partialMergeTreeOrderIso n).symm γ = PartialMergeTree.ofBotPath γ := rfl
/-- The endpoint of `partialMergeTreeOrderIso n H` equals `H.leafPartition`. -/
@[grind =] theorem endpoint_partialMergeTreeOrderIso {n : ℕ} (H : PartialMergeTree n) :
    (partialMergeTreeOrderIso n H).endpoint = H.leafPartition := H.endpoint_toBotPath
/-- Vertex membership characterization for `partialMergeTreeOrderIso n H`. -/
theorem mem_partialMergeTreeOrderIso_iff {n : ℕ} {H : PartialMergeTree n}
    {U : PartitionLattice n} :
    U ∈ partialMergeTreeOrderIso n H ↔ ∃ r ≤ H.stageLevel, (H.prefixStage r).leafPartition = U :=
  PartialMergeTree.mem_toBotPath_iff

/-! ### 3. Maximal-chain bijections for full barcodes and full merge trees -/

section MaximalChains

/-- The `n`-th partial barcode stage of any full combinatorial barcode has `birthSet = ⊤`. -/
theorem CombBarcode.birthSet_partialStage_self {n : ℕ} (σ : CombBarcode n) :
    (σ.partialStage n).birthSet = ⊤ := by
  ext i
  simp only [PartialBarcode.mem_birthSet_iff, CombBarcode.mem_bars_partialStage_iff, top_eq_univ,
    mem_univ, iff_true]
  exact ⟨σ i, rfl, (σ i).val_le⟩

private lemma exists_combBarcode_of_birthSet_eq_top {n : ℕ} {B : PartialBarcode n}
    (hB : B.birthSet = ⊤) : ∃ σ : CombBarcode n, σ.partialStage n = B := by
  have hex : ∀ i : FinPos n, ∃ j : FinPos n, (i, j) ∈ B.bars := fun i ↦
    PartialBarcode.mem_birthSet_iff.mp (hB ▸ mem_univ i)
  have hbij : Function.Bijective (fun i ↦ (hex i).choose) := by
    rw [← Finite.injective_iff_bijective]
    intro i₁ i₂ heq; dsimp only at heq
    have hc₂ : (i₂, (hex i₁).choose) ∈ B.bars := by
      have h₂ := (hex i₂).choose_spec; rwa [← heq] at h₂
    exact (Prod.mk.inj (B.injOn_snd (hex i₁).choose_spec hc₂ rfl)).1
  refine ⟨Equiv.ofBijective (fun i ↦ (hex i).choose) hbij, ?_⟩
  ext ⟨i, j⟩
  rw [CombBarcode.mem_bars_partialStage_iff, and_iff_left j.val_le]
  change (hex i).choose = j ↔ (i, j) ∈ B.bars
  exact ⟨fun h ↦ h ▸ (hex i).choose_spec,
    fun hij ↦ (Prod.mk.inj (B.injOn_fst (hex i).choose_spec hij rfl)).2⟩

/-- Every maximal based path in `SubsetLattice n` arises from a combinatorial barcode. -/
theorem CombBarcode.exists_toBotPath_eq_of_isMax {n : ℕ}
    (γ : {γ : Order.BotPath (SubsetLattice n) // IsMax γ}) :
    ∃ σ : CombBarcode n, (σ.partialStage n).toBotPath = γ.1 := by
  have hB : (PartialBarcode.ofBotPath γ.1).birthSet = ⊤ :=
    (PartialBarcode.birthSet_ofBotPath γ.1).trans
      (Order.BasedPath.isMax_iff_endpoint_eq_top_of_finite.mp γ.2)
  obtain ⟨σ, hσ⟩ := exists_combBarcode_of_birthSet_eq_top hB
  exact ⟨σ, by rw [hσ, PartialBarcode.toBotPath_ofBotPath]⟩

/-- Bijection between combinatorial barcodes `CombBarcode n` and maximal based paths in
`SubsetLattice n`. -/
noncomputable def combBarcodeEquivMaxBotPath (n : ℕ) :
    CombBarcode n ≃ {γ : Order.BotPath (SubsetLattice n) // IsMax γ} where
  toFun σ := ⟨(σ.partialStage n).toBotPath, Order.BasedPath.isMax_of_endpoint_eq_top
    ((PartialBarcode.endpoint_toBotPath _).trans σ.birthSet_partialStage_self)⟩
  invFun γ := (CombBarcode.exists_toBotPath_eq_of_isMax γ).choose
  left_inv σ := by
    apply Equiv.ext; intro i
    let γ₀ : {γ : Order.BotPath (SubsetLattice n) // IsMax γ} :=
      ⟨(σ.partialStage n).toBotPath, Order.BasedPath.isMax_of_endpoint_eq_top
        ((PartialBarcode.endpoint_toBotPath _).trans σ.birthSet_partialStage_self)⟩
    let σ' := (CombBarcode.exists_toBotPath_eq_of_isMax γ₀).choose
    have hpath : (σ'.partialStage n).toBotPath = (σ.partialStage n).toBotPath :=
      (CombBarcode.exists_toBotPath_eq_of_isMax γ₀).choose_spec
    have hstage : σ'.partialStage n = σ.partialStage n := by
      simpa only [PartialBarcode.ofBotPath_toBotPath] using
        congrArg PartialBarcode.ofBotPath hpath
    have hm : (i, σ' i) ∈ (σ.partialStage n).bars := by
      rw [← hstage, CombBarcode.mem_bars_partialStage_iff]; exact ⟨rfl, FinPos.val_le _⟩
    exact (CombBarcode.mem_bars_partialStage_iff.mp hm).1.symm
  right_inv γ := Subtype.ext (CombBarcode.exists_toBotPath_eq_of_isMax γ).choose_spec
@[simp, grind =] theorem combBarcodeEquivMaxBotPath_apply_coe {n : ℕ} (σ : CombBarcode n) :
    (combBarcodeEquivMaxBotPath n σ).1 = (σ.partialStage n).toBotPath := rfl

/-- Bijection between combinatorial barcodes `CombBarcode n` and maximal flags `Flag` in
`SubsetLattice n`. -/
noncomputable def combBarcodeEquivFlag (n : ℕ) : CombBarcode n ≃ Flag (SubsetLattice n) :=
  (combBarcodeEquivMaxBotPath n).trans Order.BasedPath.maxBotPathEquivFlag
/-- Definitional formula for `combBarcodeEquivFlag`. -/
theorem combBarcodeEquivFlag_def (n : ℕ) :
    combBarcodeEquivFlag n =
      (combBarcodeEquivMaxBotPath n).trans Order.BasedPath.maxBotPathEquivFlag := rfl

/-- Full stage-`n` embedding of `CombMergeTree n` into `PartialMergeTree n`. -/
def CombMergeTree.toPartialMergeTree {n : ℕ} (T : CombMergeTree n) : PartialMergeTree n :=
  ⟨T.stage n, ⟨T, n, le_rfl, rfl⟩⟩
/-- The leaf partition of `T.toPartialMergeTree` is the indiscrete top partition `⊤`. -/
theorem CombMergeTree.leafPartition_toPartialMergeTree {n : ℕ} (T : CombMergeTree n) :
    T.toPartialMergeTree.leafPartition = ⊤ :=
  PartialMergeTree.leafPartition_combTreeStagePartial_n T
/-- Every maximal based path in `PartitionLattice n` arises from a combinatorial merge tree. -/
theorem CombMergeTree.exists_toBotPath_eq_of_isMax {n : ℕ}
    (μ : {γ : Order.BotPath (PartitionLattice n) // IsMax γ}) :
    ∃ T : CombMergeTree n, T.toPartialMergeTree.toBotPath = μ.1 := by
  let H := PartialMergeTree.ofBotPath μ.1
  have htop : μ.1.endpoint = ⊤ := Order.BasedPath.isMax_iff_endpoint_eq_top_of_finite.mp μ.2
  have hcard : μ.1.carrier.card = n + 1 := (endpoint_eq_top_iff_card_carrier μ.1).mp htop
  have hlev : H.stageLevel = n := by
    have hc := H.card_carrier_toBotPath
    rw [PartialMergeTree.toBotPath_ofBotPath, hcard] at hc; omega
  obtain ⟨T, hsub⟩ := H.exists_tree_eq_stage; rw [hlev] at hsub
  have hTH : T.toPartialMergeTree = H := PartialMergeTree.ext hsub.symm
  exact ⟨T, by rw [hTH, PartialMergeTree.toBotPath_ofBotPath]⟩

/-- Bijection between combinatorial merge trees `CombMergeTree n` and maximal based paths in
`PartitionLattice n`. -/
noncomputable def combMergeTreeEquivMaxBotPath (n : ℕ) :
    CombMergeTree n ≃ {γ : Order.BotPath (PartitionLattice n) // IsMax γ} where
  toFun T := ⟨T.toPartialMergeTree.toBotPath, Order.BasedPath.isMax_of_endpoint_eq_top
    ((PartialMergeTree.endpoint_toBotPath _).trans T.leafPartition_toPartialMergeTree)⟩
  invFun μ := (CombMergeTree.exists_toBotPath_eq_of_isMax μ).choose
  left_inv T := by
    let μ₀ : {γ : Order.BotPath (PartitionLattice n) // IsMax γ} :=
      ⟨T.toPartialMergeTree.toBotPath, Order.BasedPath.isMax_of_endpoint_eq_top
        ((PartialMergeTree.endpoint_toBotPath _).trans T.leafPartition_toPartialMergeTree)⟩
    let T' := (CombMergeTree.exists_toBotPath_eq_of_isMax μ₀).choose
    have hpath : T'.toPartialMergeTree.toBotPath = T.toPartialMergeTree.toBotPath :=
      (CombMergeTree.exists_toBotPath_eq_of_isMax μ₀).choose_spec
    have hstage : T'.stage n = T.stage n :=
      congrArg PartialMergeTree.subgraph (PartialMergeTree.toBotPath_injective hpath)
    rw [T'.stage_n_eq_toSubgraph, T.stage_n_eq_toSubgraph] at hstage
    ext u v
    exact iff_of_eq
      (by simpa only [toSubgraph_adj] using congrFun (congrFun (congrArg Subgraph.Adj hstage) u) v)
  right_inv μ := Subtype.ext (CombMergeTree.exists_toBotPath_eq_of_isMax μ).choose_spec
@[simp, grind =] theorem combMergeTreeEquivMaxBotPath_apply_coe {n : ℕ} (T : CombMergeTree n) :
    (combMergeTreeEquivMaxBotPath n T).1 = T.toPartialMergeTree.toBotPath := rfl

/-- Bijection between combinatorial merge trees `CombMergeTree n` and maximal flags `Flag` in
`PartitionLattice n`. -/
noncomputable def combMergeTreeEquivFlag (n : ℕ) : CombMergeTree n ≃ Flag (PartitionLattice n) :=
  (combMergeTreeEquivMaxBotPath n).trans Order.BasedPath.maxBotPathEquivFlag
/-- Definitional formula for `combMergeTreeEquivFlag`. -/
theorem combMergeTreeEquivFlag_def (n : ℕ) :
    combMergeTreeEquivFlag n =
      (combMergeTreeEquivMaxBotPath n).trans Order.BasedPath.maxBotPathEquivFlag := rfl

end MaximalChains

end Papers.arxiv_2203_00643
