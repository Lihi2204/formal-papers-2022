module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Ponniah, "Compress-Forward Schemes
   for General Networks", arXiv:2209.10017 (v1), https://arxiv.org/abs/2209.10017. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10017.WitnessFiveNode

/-!
# Genuine-Carrier Counterexamples for Induction Errata (`arXiv:2209.10017v1`)

This module provides compiling, zero-`sorry`, standard-Lean-axiom counterexamples on genuine
`cfJointPMF` and `Layering` carriers refuting the two induction-section statement and sign
discrepancies in compiled `arXiv:2209.10017v1` (documented in `README.md#formalization-notes`):

1. **Lemma 4 (`induction.tex:1-4`, Eq. (81))**:
   `counterexample_lemma4_strict_inclusion` proves on the $4$-node chain `(fourJointPMF, fourRhat)`
   from `WitnessFourNode` that `U = {1}` is the unique maximal violating set of
   `singleLayering 4 fourHd`, every valid set `Z` satisfies `(relayNodes 4 \ U) ∪ Z = {2}`
   (including the largest valid set `Z = {2}` and `Z = ∅`), whereas `relayNodes 4 = {1, 2}` is
   valid for `shiftLayering (singleLayering 4 fourHd) U`, so equality `Z' = (S(d) \ U) ∪ Z`
   fails strictly.
2. **Claim 4.7 (`induction.tex:259-264`, Eq. (68)) and Eq. (75) (`induction.tex:294-296`)**:
   `counterexample_claim4_7_reversed_ge` constructs a $4$-node binary XOR relay network where
   the printed `≥` inequality in Claim 4.7 fails (`0 < 1` at `l = 1`, `S = U = {1}`), and
   `counterexample_induction27_sign` constructs a $5$-node network `(fiveIndJointPMF, fiveIndRhat)`
   satisfying all standing hypotheses (`Rhat ∈ compositeRateRegion`, `relayCondMI < Rhat`,
   `IsMaximalViolatingSet`, `IsViolatingSet`) and Eq. (52) (`2 < 5 / 2`), where both the printed
   `+` form at `induction.tex:294` (`¬ (6 < 5 / 2)`) and the `-` form truncated at `|L'| - 1`
   (`¬ (4 < 5 / 2)`) fail, while the full `-` form summed up to `|L'|` holds (`2 < 5 / 2`).

## Main declarations

- `Papers.arxiv_2209_10017.counterexample_lemma4_strict_inclusion`
- `Papers.arxiv_2209_10017.counterexample_claim4_7_reversed_ge`
- `Papers.arxiv_2209_10017.counterexample_induction27_sign`
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2209_10017

open InformationTheory

section ErrataHelpers

private lemma condEntropy_drop_snd {Ω α₁ α₂ β : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β] [Subsingleton α₂]
    (Q : PMF Ω) (U₁ : Ω → α₁) (U₂ : Ω → α₂) (V : Ω → β) :
    condEntropyRVBits Q (fun ω ↦ (U₁ ω, U₂ ω)) V = condEntropyRVBits Q U₁ V := by
  obtain ⟨ω₀, _⟩ := Q.support_nonempty
  let _ : Unique α₂ := ⟨⟨U₂ ω₀⟩, fun _ ↦ Subsingleton.elim _ _⟩
  let e : α₁ × α₂ ≃ α₁ :=
    { toFun := Prod.fst, invFun := fun a ↦ (a, default)
      left_inv := fun p ↦ Prod.ext rfl (Subsingleton.elim _ _), right_inv := fun _ ↦ rfl }
  exact condEntropyRVBits_equiv_left Q e _ U₁ (fun _ ↦ rfl) V

private lemma condEntropy_drop_fst {Ω α₁ α₂ β : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β] [Subsingleton α₁]
    (Q : PMF Ω) (U₁ : Ω → α₁) (U₂ : Ω → α₂) (V : Ω → β) :
    condEntropyRVBits Q (fun ω ↦ (U₁ ω, U₂ ω)) V = condEntropyRVBits Q U₂ V := by
  obtain ⟨ω₀, _⟩ := Q.support_nonempty
  let _ : Unique α₁ := ⟨⟨U₁ ω₀⟩, fun _ ↦ Subsingleton.elim _ _⟩
  let e : α₁ × α₂ ≃ α₂ :=
    { toFun := Prod.snd, invFun := fun b ↦ (default, b)
      left_inv := fun p ↦ Prod.ext (Subsingleton.elim _ _) rfl, right_inv := fun _ ↦ rfl }
  exact condEntropyRVBits_equiv_left Q e _ U₂ (fun _ ↦ rfl) V

private lemma subsingleton_xSub_of_empty {d : ℕ} {X : Fin d → Type*} {S : Finset (Fin d)}
    (hS : S = ∅) : Subsingleton (∀ i : ↥S, X i.1) :=
  ⟨fun _ _ ↦ funext fun i ↦ False.elim (by rw [hS] at i; exact Finset.notMem_empty _ i.2)⟩

private lemma subsingleton_yhatSub_of_empty {d : ℕ} {Yhat : Fin d → Type*} {S : Finset (Fin d)}
    (hS : S = ∅) : Subsingleton (∀ i : {i : relayNodes d // i.1 ∈ S}, Yhat i.1.1) :=
  ⟨fun _ _ ↦ funext fun i ↦ False.elim (by rw [hS] at i; exact Finset.notMem_empty _ i.2)⟩

end ErrataHelpers

section Erratum1Lemma4

private lemma four_relay_cases' (i : relayNodes 4) : i = fourR1 ∨ i = fourR2 := by
  have hi : i.1 ∈ ({(1 : Fin 4), 2} : Finset (Fin 4)) := relayNodes_four_eq ▸ i.2
  rcases Finset.mem_insert.mp hi with h1 | h2
  · exact Or.inl (Subtype.ext h1)
  · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h2))

private lemma four_rateSum_two_lt_singleLayering :
    rateSum fourRhat {2} < layerRateBound fourJointPMF (singleLayering 4 fourHd) {2} := by
  let L0 := singleLayering 4 fourHd
  have hsum_node : sumNodeJointEntropyBits fourJointPMF {2} = 5 := by
    rw [sumNodeJointEntropyBits_def]
    have hsum : (∑ i : relayNodes 4, if i.1 ∈ ({2} : Finset (Fin 4))
        then nodeJointEntropyBits fourJointPMF i else 0) =
        nodeJointEntropyBits fourJointPMF fourR2 :=
      Finset.sum_eq_single fourR2 (fun j _ hj ↦ by
        have hj1 := (four_relay_cases' j).resolve_right hj; subst hj1; simp)
        (fun h ↦ False.elim (h (Finset.mem_univ _)))
    rw [hsum, fourJointPMF_nodeJointEntropy_two]
  have hrate : rateSum fourRhat {2} = 5 / 2 := by
    rw [rateSum_singleton fourRhat fourR2.2, fourRhat_def]; norm_num
  have hL0_num : L0.numLayers = 1 := singleLayering_numLayers 4 fourHd
  have hIcc : Finset.Icc (0 : ℤ) (L0.numLayers : ℤ) = {0, 1} := by
    rw [hL0_num]; decide
  have ha0 : L0.activeSet {2} 0 = {2} := by
    ext x; simp only [L0.mem_activeSet_iff, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl
    have hlt : L0.layerIndex 2 < L0.numLayers := L0.layerIndex_lt fourR2.2
    rw [hL0_num] at hlt
    exact ⟨fourR2.2, by omega⟩
  have ham1 : L0.activeSet {2} (-1) = ∅ := L0.activeSet_of_neg _ (by decide)
  have ha1 : L0.activeSet {2} 1 = ∅ := L0.activeSet_of_ge _ (by rw [hL0_num]; omega)
  have ht0 : layerCondEntropy L0.three_le fourJointPMF (L0.activeSet {2}) (L0.condSet {2}) 0 =
      0 := by
    rw [layerCondEntropy_def, show (0 : ℤ) - 1 = -1 by ring]
    let _ := subsingleton_yhatSub_of_empty (Yhat := fourWYhat) ham1
    rw [condEntropy_drop_snd]
    let g : (∀ i : ↥(L0.condSet {2} 0), fourWX i.1) ×
          (∀ i : {i : relayNodes 4 // i.1 ∈ L0.condSet {2} (-1)}, fourWYhat i.1.1) ×
          fourWY (destNode 4 L0.three_le) → (∀ i : ↥(L0.activeSet {2} 0), fourWX i.1) :=
      fun t i ↦ Fin.cast (by
        have hi : i.1 = 2 := Finset.mem_singleton.mp (ha0.subset i.2)
        rw [hi, destNode_val 4 L0.three_le]; norm_num) t.2.2
    refine condEntropyRVBits_eq_zero_of_support_eq fourJointPMF _ _ g fun ω hω ↦ ?_
    funext ⟨i, hi⟩; have hi2 : i = 2 := Finset.mem_singleton.mp (ha0.subset hi)
    subst hi2; apply Fin.ext; dsimp only [g]; rw [xSubRV_apply, Fin.val_cast, yDestRV_apply]
    have hdv : (ω.2.1 (destNode 4 L0.three_le)).val = (ω.2.1 3).val :=
      congrArg (fun j : Fin 4 ↦ (ω.2.1 j).val) (by ext; simp [destNode_val])
    exact (fourJointPMF_support_eq ω hω).2.2.1.symm.trans hdv.symm
  have ht1 : layerCondEntropy L0.three_le fourJointPMF (L0.activeSet {2}) (L0.condSet {2}) 1 ≤
      2 := by
    rw [layerCondEntropy_def, show (1 : ℤ) - 1 = 0 by ring]
    let _ := subsingleton_xSub_of_empty (X := fourWX) ha1
    rw [condEntropy_drop_fst]
    have hle := (condEntropyRVBits_le_entropyRVBits fourJointPMF
        (yhatSubRV (L0.activeSet {2} 0))
        (fun ω ↦ (xSubRV (L0.condSet {2} 1) ω, yhatSubRV (L0.condSet {2} 0) ω,
          yDestRV L0.three_le ω))).trans
      (entropyRVBits_le_logb_card fourJointPMF (yhatSubRV (L0.activeSet {2} 0)))
    have hc : Fintype.card
        (∀ i : {i : relayNodes 4 // i.1 ∈ L0.activeSet {2} 0}, fourWYhat i.1.1) = 4 := by
      rw [Fintype.card_congr ((yhatSubCongr ha0).trans (yhatSubSingletonEquiv fourR2.2))]
      norm_num
    have hlog4 : Real.logb 2 ((4 : ℕ) : ℝ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; ring
    rw [hc] at hle; linarith
  rw [layerRateBound_def, hsum_node, hIcc, Finset.sum_pair (by decide)]
  linarith

/-- **Counterexample to Lemma 4 (`induction.tex:1-4`, Eq. (81))**: on the $4$-node chain
`(fourJointPMF, fourRhat)` with
`L0 = singleLayering 4 fourHd`, `U = {1}` is the unique maximal violating set and `Z = {2}` is
the largest valid set for `L0` (so `(relayNodes 4 \ U) ∪ Z = {2}` for every valid `Z`), whereas
`Z' = relayNodes 4 = {1, 2}` is valid for `shiftLayering L0 U`. Hence strict inclusion holds:
`(relayNodes 4 \ U) ∪ Z ⊂ Z'`. -/
theorem counterexample_lemma4_strict_inclusion :
    let L0 := singleLayering 4 fourHd
    let U : Finset (Fin 4) := {1}
    IsMaximalViolatingSet fourJointPMF L0 fourRhat U ∧
    IsValidSubset fourJointPMF L0 fourRhat {2} ∧
    (∀ Z : Finset (Fin 4), IsValidSubset fourJointPMF L0 fourRhat Z →
      ((relayNodes 4 \ U) ∪ Z) ⊂ relayNodes 4) ∧
    IsValidSubset fourJointPMF (shiftLayering L0 U) fourRhat (relayNodes 4) := by
  let L0 := singleLayering 4 fourHd
  let U : Finset (Fin 4) := {1}
  have h1_viol : IsViolatingSet fourJointPMF L0 fourRhat U := by
    obtain ⟨S, hS_viol⟩ :=
      (not_mem_layerRateRegion_iff_exists_isViolatingSet fourJointPMF L0 fourRhat).mp
        fourRhat_not_mem_singleLayering
    obtain ⟨hS_sub, hS_ne, hS_le⟩ := isViolatingSet_iff.mp hS_viol
    have hcases : S = {1} ∨ S = {2} ∨ S = relayNodes 4 := by
      obtain ⟨a, ha⟩ := hS_ne
      have ha12 : a = 1 ∨ a = 2 :=
        (Finset.mem_insert.mp (relayNodes_four_eq ▸ hS_sub ha)).imp id Finset.mem_singleton.mp
      by_cases h1 : (1 : Fin 4) ∈ S <;> by_cases h2 : (2 : Fin 4) ∈ S
      · exact Or.inr (Or.inr (Finset.Subset.antisymm hS_sub (by
          rw [relayNodes_four_eq]; exact Finset.insert_subset_iff.mpr ⟨h1, by simpa⟩)))
      · refine Or.inl (Finset.Subset.antisymm (fun x hx ↦ ?_)
          (Finset.singleton_subset_iff.mpr h1))
        rcases Finset.mem_insert.mp (relayNodes_four_eq ▸ hS_sub hx) with rfl | hx2
        · exact Finset.mem_singleton_self _
        · exact False.elim (h2 ((Finset.mem_singleton.mp hx2) ▸ hx))
      · refine Or.inr (Or.inl (Finset.Subset.antisymm (fun x hx ↦ ?_)
          (Finset.singleton_subset_iff.mpr h2)))
        rcases Finset.mem_insert.mp (relayNodes_four_eq ▸ hS_sub hx) with rfl | hx2
        · exact False.elim (h1 hx)
        · exact hx2
      · rcases ha12 with rfl | rfl <;> contradiction
    rcases hcases with rfl | rfl | rfl
    · exact isViolatingSet_iff.mpr ⟨hS_sub, hS_ne, hS_le⟩
    · exact False.elim (not_le_of_gt four_rateSum_two_lt_singleLayering hS_le)
    · have hcomp := mem_compositeRateRegion_iff.mp fourRhat_mem_compositeRateRegion
        (relayNodes 4) Finset.Subset.rfl (relayNodes_nonempty 4 fourHd)
      rw [← layerRateBound_full_eq_compositeRateBound fourJointPMF L0] at hcomp
      exact False.elim (not_le_of_gt hcomp hS_le)
  have hU_max : IsMaximalViolatingSet fourJointPMF L0 fourRhat U := by
    rw [isMaximalViolatingSet_iff]
    refine ⟨h1_viol, fun T hUT hT_viol ↦ ?_⟩
    obtain ⟨hT_sub, _, hT_le⟩ := isViolatingSet_iff.mp hT_viol
    have h1T : (1 : Fin 4) ∈ T := hUT.1 (Finset.mem_singleton_self 1)
    have h2T : (2 : Fin 4) ∈ T := by
      obtain ⟨x, hxT, hxU⟩ := Finset.exists_of_ssubset hUT
      rcases Finset.mem_insert.mp (relayNodes_four_eq ▸ hT_sub hxT) with rfl | hx2
      · exact False.elim (hxU (Finset.mem_singleton_self 1))
      · exact (Finset.mem_singleton.mp hx2) ▸ hxT
    have hT_eq : T = relayNodes 4 := Finset.Subset.antisymm hT_sub (by
      rw [relayNodes_four_eq]; exact Finset.insert_subset_iff.mpr ⟨h1T, by simpa⟩)
    have hcomp := mem_compositeRateRegion_iff.mp fourRhat_mem_compositeRateRegion
      (relayNodes 4) Finset.Subset.rfl (relayNodes_nonempty 4 fourHd)
    rw [← layerRateBound_full_eq_compositeRateBound fourJointPMF L0] at hcomp
    rw [hT_eq] at hT_le
    exact not_le_of_gt hcomp hT_le
  have hZ2 : IsValidSubset fourJointPMF L0 fourRhat {2} := by
    rw [isValidSubset_iff]
    refine ⟨by simp [relayNodes_four_eq], fun S hS hSne ↦ ?_⟩
    obtain ⟨a, ha⟩ := hSne
    obtain rfl : a = 2 := Finset.mem_singleton.mp (hS ha)
    have hSeq : S = {2} := Finset.Subset.antisymm hS (Finset.singleton_subset_iff.mpr ha)
    subst hSeq
    exact four_rateSum_two_lt_singleLayering
  have hstrict : ∀ Z : Finset (Fin 4), IsValidSubset fourJointPMF L0 fourRhat Z →
      ((relayNodes 4 \ U) ∪ Z) ⊂ relayNodes 4 := by
    intro Z hZ
    obtain ⟨hZ_sub, hZ_lt⟩ := isValidSubset_iff.mp hZ
    have h1_le := (isViolatingSet_iff.mp h1_viol).2.2
    have h1notZ : (1 : Fin 4) ∉ Z := fun h1Z ↦ by
      have hlt := hZ_lt U (Finset.singleton_subset_iff.mpr h1Z) ⟨1, Finset.mem_singleton_self 1⟩
      exact not_le_of_gt hlt h1_le
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.union_subset Finset.sdiff_subset hZ_sub, ?_⟩
    intro heq
    have h1mem : (1 : Fin 4) ∈ (relayNodes 4 \ U) ∪ Z := by rw [heq]; exact fourR1.2
    rcases Finset.mem_union.mp h1mem with h1 | h1
    · exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_singleton_self 1)
    · exact h1notZ h1
  have hZ' : IsValidSubset fourJointPMF (shiftLayering L0 U) fourRhat (relayNodes 4) :=
    isValidSubset_iff.mpr
      ⟨Finset.Subset.rfl, mem_layerRateRegion_iff.mp fourRhat_shifted_mem_layerRateRegion⟩
  exact ⟨hU_max, hZ2, hstrict, hZ'⟩

end Erratum1Lemma4

section Erratum2Claim47

/-- Input alphabets for the $4$-node binary XOR network: `Fin 2` at nodes `0, 1, 2` and `Fin 1`
at node `3`. -/
abbrev xorWX (i : Fin 4) : Type := Fin (if i.val = 3 then 1 else 2)

/-- Output alphabets for the $4$-node binary XOR network: `Fin 2` at destination `3`, `Fin 1`
elsewhere. -/
abbrev xorWY (i : Fin 4) : Type := Fin (if i.val = 3 then 2 else 1)

/-- Trivial compression alphabets for the $4$-node binary XOR network. -/
abbrev xorWYhat (_ : Fin 4) : Type := Fin 1

/-- `Unique` instance on the destination input alphabet `xorWX (destNode 4 fourHd)`. -/
@[instance_reducible]
def instUniqueXorWXDest : Unique (xorWX (destNode 4 fourHd)) where
  default := 0
  uniq x := by
    apply Fin.ext
    have hx : x.val < 1 :=
      lt_of_lt_of_eq x.isLt (by rw [destNode_val 4 fourHd]; norm_num)
    rw [Fin.val_zero]
    omega

private lemma relayNodes_four_eq' : relayNodes 4 = {(1 : Fin 4), 2} := by
  ext i; fin_cases i <;> simp

/-- Uniform source distribution on `xorWX (sourceNode 4 fourHd)`. -/
def xorPX1 : PMF (xorWX (sourceNode 4 fourHd)) := PMF.uniformFintype _

/-- Uniform relay input distributions on `xorWX i.1` for `i : relayNodes 4`. -/
def xorPX : ∀ i : relayNodes 4, PMF (xorWX i.1) := fun _ ↦ PMF.uniformFintype _

/-- Trivial relay compression channels for the $4$-node binary XOR network. -/
def xorPYhat : ∀ i : relayNodes 4, DiscreteChannel (xorWX i.1 × xorWY i.1) (xorWYhat i.1) :=
  fun _ _ ↦ PMF.pure 0

/-- Deterministic binary XOR channel $Y_3 = (X_1 + X_2) \bmod 2$. -/
def xorW : DiscreteChannel (∀ i : Fin 4, xorWX i) (∀ i : Fin 4, xorWY i) :=
  fun x ↦ PMF.pure fun i ↦
    if hi : i.val = 3 then
      Fin.cast (by simp [hi]) ⟨((x 1).val + (x 2).val) % 2, Nat.mod_lt _ (by decide)⟩
    else 0

/-- Factored joint distribution of the $4$-node binary XOR relay network. -/
def xorJointPMF :
    PMF ((∀ i : Fin 4, xorWX i) × (∀ i : Fin 4, xorWY i) ×
      (∀ i : relayNodes 4, xorWYhat i.1)) :=
  let _ := instUniqueXorWXDest
  cfJointPMF fourHd xorPX1 xorPX xorPYhat xorW

/-- Two-layer partition `({1}, {2})` of `relayNodes 4` for the binary XOR counterexample. -/
def xorLayering : Layering 4 where
  numLayers := 2
  numLayers_pos := by decide
  layers := fun r ↦ if r.val = 0 then {1} else {2}
  subset_relay := fun r ↦ by fin_cases r <;> simp [relayNodes_four_eq']
  pairwiseDisjoint := fun r q hrq ↦ by
    fin_cases r <;> fin_cases q <;> simp_all
  biUnion_eq := by
    ext x; fin_cases x <;> simp [relayNodes_four_eq']
  last_nonempty := by simp

private lemma xorLayering_layerIndex_one : xorLayering.layerIndex 1 = 0 := by
  exact xorLayering.layerIndex_eq_of_mem (l := ⟨0, by decide⟩) (by simp [xorLayering])

private lemma xorLayering_layerIndex_two : xorLayering.layerIndex 2 = 1 := by
  exact xorLayering.layerIndex_eq_of_mem (l := ⟨1, by decide⟩) (by simp [xorLayering])

private lemma xorJointPMF_support_eq :
    ∀ ω, xorJointPMF ω ≠ 0 →
      (ω.2.1 (destNode 4 fourHd)).val = ((ω.1 1).val + (ω.1 2).val) % 2 := by
  let _ := instUniqueXorWXDest
  rintro ⟨x, y, yhat⟩ hne
  change cfJointPMF fourHd xorPX1 xorPX xorPYhat xorW (x, y, yhat) ≠ 0 at hne
  rw [cfJointPMF_apply] at hne
  have hW : xorW x y ≠ 0 := fun h0 ↦ hne (by rw [h0, mul_zero, zero_mul])
  have hy : y = fun i ↦
      if hi : i.val = 3 then
        Fin.cast (by simp [hi]) ⟨((x 1).val + (x 2).val) % 2, Nat.mod_lt _ (by decide)⟩
      else 0 := by
    by_contra h'; exact hW (PMF.pure_apply_of_ne _ _ h')
  have h3 : (y (destNode 4 fourHd)).val = ((x 1).val + (x 2).val) % 2 := by
    have hv := congrArg (fun f ↦ (f (destNode 4 fourHd)).val) hy
    have hd3 : (destNode 4 fourHd).val = 3 := destNode_val 4 fourHd
    simpa [hd3] using hv
  exact h3

private lemma xorJointPMF_condEntropy_x1_given_y3 :
    condEntropyRVBits xorJointPMF (fun ω ↦ ω.1 1) (yDestRV fourHd) = 1 := by
  classical
  let _ := instUniqueXorWXDest
  have hind : condEntropyRVBits xorJointPMF (fun ω ↦ ω.1 1) (yDestRV fourHd) =
      entropyRVBits xorJointPMF (fun ω ↦ ω.1 1) := by
    rw [condEntropyRVBits_eq_entropyRVBits_iff]
    intro a b
    have hmap_x : xorJointPMF.map Prod.fst = cfInputPMF fourHd xorPX1 xorPX :=
      cfJointPMF_map_x fourHd xorPX1 xorPX xorPYhat xorW
    have hmap_xy : xorJointPMF.map (fun ω ↦ (ω.1, ω.2.1)) =
        channelJointPMF (cfInputPMF fourHd xorPX1 xorPX) xorW :=
      cfJointPMF_map_xy fourHd xorPX1 xorPX xorPYhat xorW
    have h1 : ∀ a' : xorWX 1,
        (xorJointPMF.map fun ω ↦ (ω.1 1, yDestRV fourHd ω)) (a', b) =
        ∑' x : ∀ i : Fin 4, xorWX i,
          if a' = x 1 ∧ b.val = ((x 1).val + (x 2).val) % 2 then
            cfInputPMF fourHd xorPX1 xorPX x else 0 := by
      intro a'
      have hcomp : xorJointPMF.map (fun ω ↦ (ω.1 1, yDestRV fourHd ω)) =
          (channelJointPMF (cfInputPMF fourHd xorPX1 xorPX) xorW).map
            fun xy ↦ (xy.1 1, xy.2 (destNode 4 fourHd)) := by
        rw [← hmap_xy, PMF.map_comp]
        congr 1; funext ω; simp [yDestRV_apply]
      rw [hcomp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, tsum_fintype]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      let yd₀ : ∀ i : Fin 4, xorWY i := fun i ↦
        if hi : i.val = 3 then
          Fin.cast (by simp [hi]) ⟨((x 1).val + (x 2).val) % 2, Nat.mod_lt _ (by decide)⟩
        else 0
      rw [Finset.sum_eq_single yd₀]
      · rw [channelJointPMF_apply]
        have hW : xorW x yd₀ = 1 := by
          dsimp only [xorW, yd₀]; exact PMF.pure_apply_self _
        rw [hW, mul_one]
        have heq_iff : ((a', b) = (x 1, yd₀ (destNode 4 fourHd))) ↔
            (a' = x 1 ∧ b.val = ((x 1).val + (x 2).val) % 2) := by
          have hyd : (yd₀ (destNode 4 fourHd)).val = ((x 1).val + (x 2).val) % 2 := by
            simp [yd₀]
          constructor
          · rintro h
            obtain ⟨h1, h2⟩ := Prod.mk.inj h
            exact ⟨h1, by rw [h2, hyd]⟩
          · rintro ⟨h1, h2⟩
            refine Prod.ext h1 (Fin.ext ?_)
            exact h2.trans hyd.symm
        simp only [heq_iff]
      · intro y _ hy
        have hW0 : xorW x y = 0 := by dsimp only [xorW]; exact PMF.pure_apply_of_ne _ _ hy
        split_ifs <;> simp [channelJointPMF_apply, hW0]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hpi : ∀ x : ∀ i : Fin 4, xorWX i,
        cfInputPMF fourHd xorPX1 xorPX x = (8 : ℝ≥0∞)⁻¹ := fun x ↦ by
      rw [cfInputPMF_apply]
      have h0 : xorPX1 (x (sourceNode 4 fourHd)) = (2 : ℝ≥0∞)⁻¹ := by
        dsimp only [xorPX1]; rw [PMF.uniformFintype_apply]
        have hs0 : sourceNode 4 fourHd = 0 := by ext; simp [sourceNode_val]
        let e0 : xorWX (sourceNode 4 fourHd) ≃ xorWX 0 :=
          { toFun := fun z ↦ Fin.cast (by rw [hs0]) z
            invFun := fun z ↦ Fin.cast (by rw [hs0]) z
            left_inv := fun _ ↦ Fin.ext rfl, right_inv := fun _ ↦ Fin.ext rfl }
        have hc : (Fintype.card (xorWX (sourceNode 4 fourHd)) : ℝ≥0∞) = 2 := by
          rw [Fintype.card_congr e0]; norm_num
        rw [hc]
      have hr : (∏ i : relayNodes 4, xorPX i (x i.1)) = (4 : ℝ≥0∞)⁻¹ := by
        have hval : ∀ i : relayNodes 4, xorPX i (x i.1) = (2 : ℝ≥0∞)⁻¹ := fun i ↦ by
          dsimp only [xorPX]; rw [PMF.uniformFintype_apply]
          have hrel := mem_relayNodes_iff.mp i.2
          have hc : (Fintype.card (xorWX i.1) : ℝ≥0∞) = 2 := by
            have hne3 : i.1.val ≠ 3 := by omega
            simp [hne3]
          rw [hc]
        simp_rw [hval, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
          card_relayNodes 4 fourHd]
        rw [show (4 : ℕ) - 2 = 2 by decide, sq,
          ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        norm_num
      rw [h0, hr, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    have hval_b : ∀ a' : xorWX 1,
        (xorJointPMF.map fun ω ↦ (ω.1 1, yDestRV fourHd ω)) (a', b) = (4 : ℝ≥0∞)⁻¹ := by
      intro a'
      rw [h1]; simp_rw [hpi, tsum_fintype]
      have hcard : (Finset.univ.filter fun x : ∀ i : Fin 4, xorWX i ↦
          a' = x 1 ∧ b.val = ((x 1).val + (x 2).val) % 2).card = 2 := by
        let x2_val : ℕ := (b.val + 2 - a'.val) % 2
        have hx2_lt : x2_val < 2 := Nat.mod_lt _ (by decide)
        let f : xorWX 0 → ∀ i : Fin 4, xorWX i := fun x0 i ↦
          if h0 : i.val = 0 then Fin.cast (by simp [h0]) x0
          else if h1 : i.val = 1 then Fin.cast (by simp [h1]) a'
          else if h2 : i.val = 2 then Fin.cast (by simp [h2]) ⟨x2_val, hx2_lt⟩
          else 0
        have heq_set : (Finset.univ.filter fun x : ∀ i : Fin 4, xorWX i ↦
            a' = x 1 ∧ b.val = ((x 1).val + (x 2).val) % 2) = Finset.univ.image f := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨ha_eq, hb_eq⟩
            refine ⟨Fin.cast (by norm_num) (x 0), funext fun i ↦ ?_⟩
            have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
            rcases hi with rfl | rfl | rfl | rfl
            · ext; simp [f]
            · rw [← ha_eq]; ext; simp [f]
            · ext; dsimp only [f]; simp only [Fin.val_two]; norm_num
              have hx1v : (x 1).val = a'.val := by rw [← ha_eq]
              have hx2v : (x 2).val < 2 := by have := (x 2).isLt; norm_num at this; omega
              have ha'v : a'.val < 2 := by have := a'.isLt; norm_num at this; omega
              have hbv : b.val < 2 :=
                lt_of_lt_of_eq b.isLt (by rw [destNode_val 4 fourHd]; norm_num)
              rw [hx1v] at hb_eq; dsimp only [x2_val]; omega
            · exact Fin.ext (by
                have h1 : (x 3).val < 1 :=
                  lt_of_lt_of_eq (x 3).isLt (by norm_num)
                have h2 : ((f (Fin.cast (by norm_num) (x 0))) 3).val < 1 :=
                  lt_of_lt_of_eq ((f (Fin.cast (by norm_num) (x 0))) 3).isLt
                    (by norm_num)
                omega)
          · rintro ⟨x0, rfl⟩
            refine ⟨Fin.ext (by simp [f]), ?_⟩
            dsimp only [f]; simp only [Fin.val_one, Fin.val_two]; norm_num [x2_val]
            have ha'v : a'.val < 2 := by have := a'.isLt; norm_num at this; omega
            have hbv : b.val < 2 :=
              lt_of_lt_of_eq b.isLt (by rw [destNode_val 4 fourHd]; norm_num)
            omega
        rw [heq_set, Finset.card_image_of_injective]
        · rw [Finset.card_univ]; norm_num
        · intro u v huv
          exact Fin.ext (by simpa [f] using congrArg (fun g ↦ (g 0).val) huv)
      trans ∑ x : ∀ i : Fin 4, xorWX i,
          if x ∈ (Finset.univ.filter fun x : ∀ i : Fin 4, xorWX i ↦
            a' = x 1 ∧ b.val = ((x 1).val + (x 2).val) % 2) then (8 : ℝ≥0∞)⁻¹ else 0
      · refine Finset.sum_congr rfl fun x _ ↦ ?_; simp
      · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hcard]
        have h8 : (8 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ * (4 : ℝ≥0∞)⁻¹ := by
          rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
        rw [Nat.cast_ofNat, h8, ← mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    have hval1 : (xorJointPMF.map fun ω ↦ (ω.1 1, yDestRV fourHd ω)) (a, b) = (4 : ℝ≥0∞)⁻¹ :=
      hval_b a
    have ha_prob : (xorJointPMF.map fun ω ↦ ω.1 1) a = (2 : ℝ≥0∞)⁻¹ := by
      have hcomp : xorJointPMF.map (fun ω ↦ ω.1 1) =
          (cfInputPMF fourHd xorPX1 xorPX).map (fun x ↦ x 1) := by
        rw [← hmap_x, PMF.map_comp]; rfl
      rw [hcomp, PMF.map_apply, tsum_fintype]
      simp_rw [hpi]
      have hcard : (Finset.univ.filter fun x : ∀ i : Fin 4, xorWX i ↦ a = x 1).card = 4 := by
        let g : xorWX 0 × xorWX 2 → ∀ i : Fin 4, xorWX i := fun p i ↦
          if h0 : i.val = 0 then Fin.cast (by simp [h0]) p.1
          else if h1 : i.val = 1 then Fin.cast (by simp [h1]) a
          else if h2 : i.val = 2 then Fin.cast (by simp [h2]) p.2
          else 0
        have heq_set : (Finset.univ.filter fun x : ∀ i : Fin 4, xorWX i ↦ a = x 1) =
            Finset.univ.image g := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro ha_eq
            refine ⟨(Fin.cast (by norm_num) (x 0), Fin.cast (by norm_num) (x 2)),
              funext fun i ↦ ?_⟩
            have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
            rcases hi with rfl | rfl | rfl | rfl
            · ext; simp [g]
            · rw [← ha_eq]; ext; simp [g]
            · ext; simp [g]
            · exact Fin.ext (by
                have h1 : (x 3).val < 1 :=
                  lt_of_lt_of_eq (x 3).isLt (by norm_num)
                have h2 : (g (Fin.cast (by norm_num) (x 0), Fin.cast (by norm_num) (x 2)) 3).val <
                    1 :=
                  lt_of_lt_of_eq
                    (g (Fin.cast (by norm_num) (x 0), Fin.cast (by norm_num) (x 2)) 3).isLt
                    (by norm_num)
                omega)
          · rintro ⟨p, rfl⟩; exact Fin.ext (by simp [g])
        rw [heq_set, Finset.card_image_of_injective]
        · rw [Finset.card_univ, Fintype.card_prod]; norm_num
        · intro p q hpq
          exact Prod.ext (Fin.ext (by simpa [g] using congrArg (fun f ↦ (f 0).val) hpq))
            (Fin.ext (by simpa [g] using congrArg (fun f ↦ (f 2).val) hpq))
      trans ∑ x : ∀ i : Fin 4, xorWX i,
          if x ∈ (Finset.univ.filter fun x : ∀ i : Fin 4, xorWX i ↦ a = x 1)
          then (8 : ℝ≥0∞)⁻¹ else 0
      · refine Finset.sum_congr rfl fun x _ ↦ ?_; simp
      · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hcard]
        have h8 : (8 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
          rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
        rw [Nat.cast_ofNat, h8, ← mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    have hb_prob : (xorJointPMF.map (yDestRV fourHd)) b = (2 : ℝ≥0∞)⁻¹ := by
      have hmarg : (xorJointPMF.map (yDestRV fourHd)) b =
          ∑ a' : xorWX 1, (xorJointPMF.map fun ω ↦ (ω.1 1, yDestRV fourHd ω)) (a', b) := by
        have hcomp : xorJointPMF.map (yDestRV fourHd) =
            (xorJointPMF.map fun ω ↦ (ω.1 1, yDestRV fourHd ω)).map Prod.snd := by
          rw [PMF.map_comp]; rfl
        rw [hcomp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a' _ ↦ ?_
        rw [Fintype.sum_eq_single b]
        · simp
        · intro b' hb'; simp [Ne.symm hb']
      rw [hmarg]
      simp_rw [hval_b, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hc : (Fintype.card (xorWX 1) : ℝ≥0∞) = 2 := by norm_num
      have h4 : (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
        rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
      rw [hc, h4, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    rw [hval1, ha_prob, hb_prob,
      ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have he := entropyRVBits_cf_relay_uniform fourHd xorPX1 xorPX xorPYhat xorW
    ⟨(1 : Fin 4), by simp⟩ rfl
  have hc : Fintype.card (xorWX 1) = 2 := by norm_num
  rw [show (⟨(1 : Fin 4), by simp⟩ : relayNodes 4).1 = 1 from rfl, hc, Nat.cast_ofNat,
    Real.logb_self_eq_one (by norm_num)] at he
  exact hind.trans he

private lemma xorLayering_shift_numLayers :
    (shiftLayering xorLayering {1}).numLayers = 2 := by
  rw [numLayers_shiftLayering, shiftNumLayers_def]
  have hdisj : Disjoint (xorLayering.layers ⟨xorLayering.numLayers - 1,
      Nat.sub_lt xorLayering.numLayers_pos zero_lt_one⟩) {(1 : Fin 4)} := by
    dsimp only [xorLayering]; decide
  simp [hdisj]; rfl

private lemma xorLayering_shift_layerIndex_one :
    (shiftLayering xorLayering {1}).layerIndex 1 = 1 := by
  have hr1 : (1 : Fin 4) ∈ relayNodes 4 := by simp [mem_relayNodes_iff]
  rw [layerIndex_shiftLayering xorLayering {1} hr1]
  simp only [Finset.mem_singleton_self, ↓reduceIte, xorLayering_layerIndex_one]

private lemma xorLayering_shift_layerIndex_two :
    (shiftLayering xorLayering {1}).layerIndex 2 = 1 := by
  have hr2 : (2 : Fin 4) ∈ relayNodes 4 := by simp [mem_relayNodes_iff]
  rw [layerIndex_shiftLayering xorLayering {1} hr2]
  simp only [Finset.mem_singleton, show (2 : Fin 4) ≠ 1 by decide, ↓reduceIte,
    xorLayering_layerIndex_two]

private lemma xorLayering_lhs_zero :
    layerCondEntropy xorLayering.three_le xorJointPMF
        (fun q ↦ xorLayering.activeSet {1} (q - 1))
        (fun q ↦ (shiftLayering xorLayering {1}).condSet ∅ q \
          xorLayering.activeSet {1} (q - 1)) 1 = 0 := by
  let L := xorLayering
  let L' := shiftLayering L {1}
  have hr1 : (1 : Fin 4) ∈ relayNodes 4 := by simp [mem_relayNodes_iff]
  have hr2 : (2 : Fin 4) ∈ relayNodes 4 := by simp [mem_relayNodes_iff]
  have hA0 : L.activeSet {1} 0 = {1} := by
    dsimp only [L]
    ext x; fin_cases x <;> simp [Layering.mem_activeSet_iff, hr1, xorLayering_layerIndex_one]
  have hAm1 : L.activeSet {1} (-1) = ∅ := L.activeSet_of_neg _ (by decide)
  have hC1 : L'.condSet ∅ 1 \ L.activeSet {1} 0 = {2} := by
    dsimp only [L, L']
    ext x; fin_cases x <;>
      simp [Layering.mem_condSet_iff, Layering.mem_activeSet_iff, hr1, hr2,
        xorLayering_shift_layerIndex_one, xorLayering_shift_layerIndex_two,
        xorLayering_layerIndex_one]
  rw [layerCondEntropy_def, show (1 : ℤ) - 1 = 0 by ring]
  let _ := subsingleton_yhatSub_of_empty (Yhat := xorWYhat) hAm1
  rw [condEntropy_drop_snd]
  let r2c : ↥(L'.condSet ∅ 1 \ L.activeSet {1} 0) :=
    ⟨2, by rw [hC1]; exact Finset.mem_singleton_self _⟩
  let g : ((∀ i : ↥(L'.condSet ∅ 1 \ L.activeSet {1} 0), xorWX i.1) ×
        (∀ i : {i : relayNodes 4 // i.1 ∈ L'.condSet ∅ 0 \ L.activeSet {1} (-1)}, xorWYhat i.1.1) ×
        xorWY (destNode 4 L.three_le)) → (∀ i : ↥(L.activeSet {1} 0), xorWX i.1) :=
    fun t i ↦ Fin.cast (by
      have hi : i.1 = 1 := Finset.mem_singleton.mp (hA0.subset i.2)
      simp [hi])
      ⟨(t.2.2.val + (t.1 r2c).val) % 2, Nat.mod_lt _ (by decide)⟩
  refine condEntropyRVBits_eq_zero_of_support_eq xorJointPMF _ _ g fun ω hω ↦ ?_
  funext ⟨i, hi⟩
  have hi1 : i = 1 := Finset.mem_singleton.mp (hA0.subset hi)
  subst hi1
  apply Fin.ext
  dsimp only [g, r2c]
  simp only [xSubRV_apply, yDestRV_apply, Fin.val_cast]
  have hsupp := xorJointPMF_support_eq ω hω
  have hdv : (ω.2.1 (destNode 4 L.three_le)).val = (ω.2.1 (destNode 4 fourHd)).val := rfl
  rw [hdv, hsupp]
  have hx1lt : (ω.1 1).val < 2 := by have := (ω.1 1).isLt; norm_num at this; omega
  omega

private lemma xorLayering_rhs_one :
    layerCondEntropy xorLayering.three_le xorJointPMF
        (xorLayering.activeSet {1}) (xorLayering.condSet {1}) 0 = 1 := by
  let L := xorLayering
  have hr1 : (1 : Fin 4) ∈ relayNodes 4 := by simp [mem_relayNodes_iff]
  have hr2 : (2 : Fin 4) ∈ relayNodes 4 := by simp [mem_relayNodes_iff]
  have hA0 : L.activeSet {1} 0 = {1} := by
    dsimp only [L]
    ext x; fin_cases x <;> simp [Layering.mem_activeSet_iff, hr1, xorLayering_layerIndex_one]
  have hAm1 : L.activeSet {1} (-1) = ∅ := L.activeSet_of_neg _ (by decide)
  have hC0 : L.condSet {1} 0 = ∅ := by
    dsimp only [L]
    ext x; fin_cases x <;>
      simp [Layering.mem_condSet_iff, hr1, hr2, xorLayering_layerIndex_one,
        xorLayering_layerIndex_two]
  have hCm1 : L.condSet {1} (-1) = ∅ := by
    rw [L.condSet_def, L.prefixLayers_of_neg (by decide), Finset.empty_sdiff]
  rw [layerCondEntropy_def, show (0 : ℤ) - 1 = -1 by ring]
  let _ := subsingleton_yhatSub_of_empty (Yhat := xorWYhat) hAm1
  let _ := subsingleton_xSub_of_empty (X := xorWX) hC0
  let _ := subsingleton_yhatSub_of_empty (Yhat := xorWYhat) hCm1
  rw [condEntropy_drop_snd]
  let eL := (piFinsetCongr (α := xorWX) hA0).trans (piFinsetSingletonEquiv 1)
  have hL := condEntropyRVBits_equiv_left xorJointPMF eL (xSubRV (L.activeSet {1} 0))
    (fun ω ↦ ω.1 1) (fun ω ↦ by simp [eL])
    (fun ω ↦ (xSubRV (L.condSet {1} 0) ω, yhatSubRV (L.condSet {1} (-1)) ω, yDestRV L.three_le ω))
  let eR : (∀ i : ↥(L.condSet {1} 0), xorWX i.1) ×
        (∀ i : {i : relayNodes 4 // i.1 ∈ L.condSet {1} (-1)}, xorWYhat i.1.1) ×
        xorWY (destNode 4 L.three_le) ≃ xorWY (destNode 4 fourHd) :=
    { toFun := fun t ↦ t.2.2
      invFun := fun y ↦ (default, default, y)
      left_inv := fun _ ↦ Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) rfl)
      right_inv := fun _ ↦ rfl }
  have hR := condEntropyRVBits_equiv_right xorJointPMF eR (fun ω ↦ ω.1 1)
    (fun ω ↦ (xSubRV (L.condSet {1} 0) ω, yhatSubRV (L.condSet {1} (-1)) ω, yDestRV L.three_le ω))
    (yDestRV fourHd) (fun _ ↦ rfl)
  exact hL.trans (hR.trans xorJointPMF_condEntropy_x1_given_y3)

/-- **Counterexample to Claim 4.7 (`induction.tex:259-264`)**: on `(xorJointPMF, xorLayering)`
with `S = {1}`, `U = {1}`, and `l = 1 ∈ {0, ..., |L'| - 1}`, conditioning on a strictly larger set
reduces conditional entropy from `1` bit to `0` bits, refuting the printed `≥` inequality. -/
theorem counterexample_claim4_7_reversed_ge :
    let L := xorLayering
    let S : Finset (Fin 4) := {1}
    let U : Finset (Fin 4) := {1}
    let l : ℤ := 1
    S ⊆ relayNodes 4 ∧ U ⊆ relayNodes 4 ∧
    (0 : ℤ) ≤ l ∧ l ≤ ((shiftLayering L U).numLayers : ℤ) - 1 ∧
    layerCondEntropy L.three_le xorJointPMF
        (fun q ↦ L.activeSet (S ∩ U) (q - 1))
        (fun q ↦ (shiftLayering L U).condSet (S \ U) q \ L.activeSet (S ∩ U) (q - 1)) l <
      layerCondEntropy L.three_le xorJointPMF (L.activeSet (S ∩ U)) (L.condSet (S ∩ U))
        (l - 1) := by
  have hr1 : (1 : Fin 4) ∈ relayNodes 4 := by simp [mem_relayNodes_iff]
  refine ⟨Finset.singleton_subset_iff.mpr hr1, Finset.singleton_subset_iff.mpr hr1,
    by decide, by rw [xorLayering_shift_numLayers]; decide, ?_⟩
  simp only [Finset.inter_self, Finset.sdiff_self]
  rw [xorLayering_lhs_zero, show (1 : ℤ) - 1 = 0 by ring, xorLayering_rhs_one]
  norm_num

end Erratum2Claim47

section Erratum2Induction27Sign

private lemma fiveInd_shift_numLayers :
    (shiftLayering (singleLayering 5 fiveIndHd) {1, 2}).numLayers = 2 := by
  rw [numLayers_shiftLayering, shiftNumLayers_def]
  have hnd : ¬ Disjoint ((singleLayering 5 fiveIndHd).layers
      ⟨(singleLayering 5 fiveIndHd).numLayers - 1,
        Nat.sub_lt (singleLayering 5 fiveIndHd).numLayers_pos zero_lt_one⟩)
      ({(1 : Fin 5), 2} : Finset (Fin 5)) :=
    Finset.not_disjoint_iff.mpr
      ⟨1, by rw [singleLayering_layers 5 fiveIndHd, relayNodes_fiveInd_eq]; decide, by decide⟩
  rw [ite_eq_right hnd, singleLayering_numLayers 5 fiveIndHd]

private lemma fiveInd_shift_layers (l : ℤ) :
    (shiftLayering (singleLayering 5 fiveIndHd) {1, 2}).layerSet l =
      if l = 0 then ({(3 : Fin 5)} : Finset (Fin 5))
      else if l = 1 then ({(1 : Fin 5), 2} : Finset (Fin 5)) else ∅ := by
  let L0 := singleLayering 5 fiveIndHd
  have hL0 : ∀ q : ℤ, L0.layerSet q = if q = 0 then relayNodes 5 else ∅ := fun q ↦ by
    by_cases hq : q = 0
    · subst hq
      have h := L0.layerSet_coe ⟨0, by rw [singleLayering_numLayers 5 fiveIndHd]; decide⟩
      change L0.layerSet 0 =
        L0.layers ⟨0, by rw [singleLayering_numLayers 5 fiveIndHd]; decide⟩ at h
      rw [h, singleLayering_layers 5 fiveIndHd]; simp
    · have h' : q < 0 ∨ (L0.numLayers : ℤ) ≤ q := by
        rw [singleLayering_numLayers 5 fiveIndHd]; omega
      rcases h' with hlt | hge
      · rw [L0.layerSet_of_neg hlt]; simp [hq]
      · rw [L0.layerSet_of_ge hge]; simp [hq]
  rw [layerSet_shiftLayering, hL0 l, hL0 (l - 1), relayNodes_fiveInd_eq]
  by_cases hl0 : l = 0
  · subst hl0; norm_num; decide
  · by_cases hl1 : l = 1
    · subst hl1; norm_num
    · have : l - 1 ≠ 0 := by omega
      simp [hl0, hl1, this]

private lemma fiveInd_shift_prefix (l : ℤ) :
    (shiftLayering (singleLayering 5 fiveIndHd) {1, 2}).prefixLayers l =
      if l < 0 then (∅ : Finset (Fin 5))
      else if l = 0 then ({(3 : Fin 5)} : Finset (Fin 5)) else relayNodes 5 := by
  by_cases hl : l < 0
  · rw [Layering.prefixLayers_of_neg _ hl]; simp [hl]
  · by_cases hl0 : l = 0
    · subst hl0; rw [Layering.prefixLayers_def]; simp [fiveInd_shift_layers]
    · have hge : ((shiftLayering (singleLayering 5 fiveIndHd) {1, 2}).numLayers : ℤ) - 1 ≤ l := by
        rw [fiveInd_shift_numLayers]; omega
      rw [Layering.prefixLayers_of_ge_numLayers_sub_one _ hge]; simp [hl, hl0]

private lemma fiveInd_shift_lce_terms :
    let L0 := singleLayering 5 fiveIndHd
    let L' := shiftLayering L0 {1, 2}
    layerCondEntropy L'.three_le fiveIndJointPMF (L'.activeSet {1}) (L'.condSet {1}) 0 = 0 ∧
    layerCondEntropy L'.three_le fiveIndJointPMF (L'.activeSet {1}) (L'.condSet {1}) 1 = 1 ∧
    layerCondEntropy L'.three_le fiveIndJointPMF (L'.activeSet {1}) (L'.condSet {1}) 2 = 2 := by
  let L0 := singleLayering 5 fiveIndHd
  let L' := shiftLayering L0 {1, 2}
  have ham1 : L'.activeSet {1} (-1) = ∅ := L'.activeSet_of_neg {1} (by decide)
  have ha0 : L'.activeSet {1} 0 = ∅ := by
    rw [L'.activeSet_def, fiveInd_shift_layers]; decide
  have ha1 : L'.activeSet {1} 1 = {1} := by
    rw [L'.activeSet_def, fiveInd_shift_layers]; decide
  have ha2 : L'.activeSet {1} 2 = ∅ :=
    L'.activeSet_of_ge {1} (by rw [fiveInd_shift_numLayers]; omega)
  have hcm1 : L'.condSet {1} (-1) = ∅ := by
    rw [L'.condSet_def, L'.prefixLayers_of_neg (by decide), ham1, Finset.empty_sdiff]
  have hc0 : L'.condSet {1} 0 = {3} := by
    rw [L'.condSet_def, fiveInd_shift_prefix, ha0]; decide
  have hc1 : L'.condSet {1} 1 = relayNodes 5 \ {1} := by
    rw [L'.condSet_def, fiveInd_shift_prefix, ha1, relayNodes_fiveInd_eq]; decide
  have hc2 : L'.condSet {1} 2 = relayNodes 5 := by
    rw [L'.condSet_def, fiveInd_shift_prefix, ha2, Finset.sdiff_empty]; norm_num
  refine ⟨layerCondEntropy_eq_zero_of_empty L'.three_le fiveIndJointPMF _ _ 0 ha0 ham1, ?_, ?_⟩
  · rw [layerCondEntropy_def, show (1 : ℤ) - 1 = 0 by ring]
    let _ := subsingleton_yhatSub_of_empty (Yhat := fiveIndWYhat) ha0
    let _ := subsingleton_yhatSub_of_empty (Yhat := fiveIndWYhat) hcm1
    rw [condEntropy_drop_snd]
    have hL := condEntropyRVBits_equiv_left fiveIndJointPMF
      (piFinsetCongr (α := fiveIndWX) ha1) (xSubRV (L'.activeSet {1} 1)) (xSubRV {1})
      (fun _ ↦ funext fun _ ↦ by simp)
      (fun ω ↦ (xSubRV (L'.condSet {1} 1) ω, yhatSubRV (L'.condSet {1} 0) ω,
        yDestRV L'.three_le ω))
    let g : ((∀ i : ↥(L'.condSet {1} 1), fiveIndWX i.1) ×
        (∀ i : {i : relayNodes 5 // i.1 ∈ L'.condSet {1} 0}, fiveIndWYhat i.1.1) ×
        fiveIndWY (destNode 5 L'.three_le)) →
        ((∀ i : ↥(relayNodes 5 \ {(1 : Fin 5)}), fiveIndWX i.1) ×
          fiveIndWY (destNode 5 fiveIndHd)) :=
      fun t ↦ (fun i ↦ t.1 ⟨i.1, by rw [hc1]; exact i.2⟩, t.2.2)
    let h : ((∀ i : ↥(relayNodes 5 \ {(1 : Fin 5)}), fiveIndWX i.1) ×
        fiveIndWY (destNode 5 fiveIndHd)) →
        ((∀ i : ↥(L'.condSet {1} 1), fiveIndWX i.1) ×
        (∀ i : {i : relayNodes 5 // i.1 ∈ L'.condSet {1} 0}, fiveIndWYhat i.1.1) ×
        fiveIndWY (destNode 5 L'.three_le)) :=
      fun t ↦ (fun i ↦ t.1 ⟨i.1, by rw [← hc1]; exact i.2⟩,
        fun j ↦ Fin.cast (by
          have hj3 : j.1 = fiveIndR3 := by
            have hjmem : j.1.1 = 3 := by simpa [hc0] using j.2
            exact Subtype.ext hjmem
          simp [hj3]) (t.1 ⟨2, by rw [relayNodes_fiveInd_eq]; decide⟩),
        t.2)
    have hR : condEntropyRVBits fiveIndJointPMF (xSubRV {1})
          (fun ω ↦ (xSubRV (L'.condSet {1} 1) ω, yhatSubRV (L'.condSet {1} 0) ω,
            yDestRV L'.three_le ω)) =
        condEntropyRVBits fiveIndJointPMF (xSubRV {1})
          (fun ω ↦ (xSubRV (relayNodes 5 \ {1}) ω, yDestRV fiveIndHd ω)) := by
      refine condEntropyRVBits_eq_of_support_bijection fiveIndJointPMF (xSubRV {1}) _ _ g h
        fun ω hω ↦ ⟨Prod.ext (funext fun i ↦ by simp [g, xSubRV_apply]) rfl,
          Prod.ext (funext fun i ↦ by simp [h, xSubRV_apply])
            (Prod.ext (funext fun ⟨j, hj⟩ ↦ ?_) rfl)⟩
      obtain rfl : j = fiveIndR3 := Subtype.ext (by simpa [hc0] using hj)
      apply Fin.ext
      simp [h, xSubRV_apply, yhatSubRV_apply, (fiveIndJointPMF_support_eq ω hω).2.2.2.2.2.2]
    exact (hL.trans hR).trans fiveInd_l0_x_one
  · rw [layerCondEntropy_def, show (2 : ℤ) - 1 = 1 by ring]
    let _ := subsingleton_xSub_of_empty (X := fiveIndWX) ha2
    rw [condEntropy_drop_fst]
    let eR : ((∀ i : ↥(L'.condSet {1} 2), fiveIndWX i.1) ×
        (∀ i : {i : relayNodes 5 // i.1 ∈ L'.condSet {1} 1}, fiveIndWYhat i.1.1) ×
        fiveIndWY (destNode 5 L'.three_le)) ≃
        ((∀ i : ↥(relayNodes 5), fiveIndWX i.1) ×
        (∀ i : {i : relayNodes 5 // i.1 ∈ relayNodes 5 \ {(1 : Fin 5)}}, fiveIndWYhat i.1.1) ×
        fiveIndWY (destNode 5 fiveIndHd)) :=
      { toFun t := (fun i ↦ t.1 ⟨i.1, by rw [hc2]; exact i.2⟩,
          fun j ↦ t.2.1 ⟨j.1, by rw [hc1]; exact j.2⟩, t.2.2)
        invFun t := (fun i ↦ t.1 ⟨i.1, by rw [← hc2]; exact i.2⟩,
          fun j ↦ t.2.1 ⟨j.1, by rw [← hc1]; exact j.2⟩, t.2.2)
        left_inv _ := rfl, right_inv _ := rfl }
    have hL := condEntropyRVBits_equiv_left fiveIndJointPMF
      (yhatSubCongr (Yhat := fiveIndWYhat) ha1) (yhatSubRV (L'.activeSet {1} 1)) (yhatSubRV {1})
      (fun _ ↦ funext fun _ ↦ by simp)
      (fun ω ↦ (xSubRV (L'.condSet {1} 2) ω, yhatSubRV (L'.condSet {1} 1) ω,
        yDestRV L'.three_le ω))
    have hR := condEntropyRVBits_equiv_right fiveIndJointPMF eR (yhatSubRV {1})
      (fun ω ↦ (xSubRV (L'.condSet {1} 2) ω, yhatSubRV (L'.condSet {1} 1) ω,
        yDestRV L'.three_le ω))
      (fun ω ↦ (xSubRV (relayNodes 5) ω, yhatSubRV (relayNodes 5 \ {1}) ω,
        yDestRV fiveIndHd ω))
      (fun _ ↦ Prod.ext (funext fun _ ↦ by simp [eR, xSubRV_apply])
        (Prod.ext (funext fun _ ↦ by simp [eR, yhatSubRV_apply]) rfl))
    exact (hL.trans hR).trans fiveInd_l0_yhat_one

/-- **Counterexample to the sign and truncated sum limit at `induction.tex:294-296` (Eq. (75))**:
on `(fiveIndJointPMF, fiveIndRhat)` with `L0 = singleLayering 5 fiveIndHd`, `U = {1, 2}`,
`S = {1}`, and `L' = shiftLayering L0 U`, all standing hypotheses of Section VI and Lemma 4 hold
jointly (`fiveIndRhat ∈ compositeRateRegion`, covering `relayCondMI < fiveIndRhat`,
`IsMaximalViolatingSet _ L0 _ U`, `IsViolatingSet _ L' _ S`, and `(S ∩ U).Nonempty`), Eq. (52)
(`induction.tex:148-150`) holds (`2 < 5 / 2`), both the printed `+` form at `induction.tex:294`
(`¬ (6 < 5 / 2)`) and the `-` form truncated at `L'.numLayers - 1` (`¬ (4 < 5 / 2)`) fail,
while the repaired `-` form summed up to `L'.numLayers` holds (`2 < 5 / 2`). -/
theorem counterexample_induction27_sign :
    let L0 := singleLayering 5 fiveIndHd
    let U : Finset (Fin 5) := {1, 2}
    let S : Finset (Fin 5) := {1}
    let L' := shiftLayering L0 U
    fiveIndRhat ∈ compositeRateRegion fiveIndHd fiveIndJointPMF ∧
    (∀ i : relayNodes 5, relayCondMI fiveIndJointPMF i < fiveIndRhat i) ∧
    IsMaximalViolatingSet fiveIndJointPMF L0 fiveIndRhat U ∧
    IsViolatingSet fiveIndJointPMF L' fiveIndRhat S ∧
    (S ∩ U).Nonempty ∧
    sumNodeJointEntropyBits fiveIndJointPMF (S ∩ U) -
        ∑ l ∈ Finset.Icc (0 : ℤ) (L'.numLayers : ℤ),
          layerCondEntropy L'.three_le fiveIndJointPMF
            (fun q ↦ L'.activeSet (S ∩ U) q \ L'.activeSet (S \ U) q)
            (fun q ↦ L'.condSet (S ∩ U) q \ L'.activeSet (S \ U) q) l <
      rateSum fiveIndRhat (S ∩ U) ∧
    ¬ (sumNodeJointEntropyBits fiveIndJointPMF (S ∩ U) +
        ∑ l ∈ Finset.Icc (0 : ℤ) ((L'.numLayers : ℤ) - 1),
          layerCondEntropy L0.three_le fiveIndJointPMF
            (L0.activeSet (S ∩ U)) (L0.condSet (S ∩ U)) (l - 1) <
      rateSum fiveIndRhat (S ∩ U)) ∧
    ¬ (sumNodeJointEntropyBits fiveIndJointPMF (S ∩ U) -
        ∑ l ∈ Finset.Icc (0 : ℤ) ((L'.numLayers : ℤ) - 1),
          layerCondEntropy L0.three_le fiveIndJointPMF
            (L0.activeSet (S ∩ U)) (L0.condSet (S ∩ U)) (l - 1) <
      rateSum fiveIndRhat (S ∩ U)) ∧
    sumNodeJointEntropyBits fiveIndJointPMF (S ∩ U) -
        ∑ l ∈ Finset.Icc (0 : ℤ) (L'.numLayers : ℤ),
          layerCondEntropy L0.three_le fiveIndJointPMF
            (L0.activeSet (S ∩ U)) (L0.condSet (S ∩ U)) (l - 1) <
      rateSum fiveIndRhat (S ∩ U) := by
  let L0 := singleLayering 5 fiveIndHd
  let U : Finset (Fin 5) := {1, 2}
  let S : Finset (Fin 5) := {1}
  let L' := shiftLayering L0 U
  have hS1 : S ∩ U = {1} := by decide
  have hS2 : S \ U = ∅ := by decide
  obtain ⟨ht0, ht1, ht2⟩ := fiveInd_shift_lce_terms
  obtain ⟨hl0_0, hl0_1⟩ := fiveInd_L0_lce_one
  have hl0_m1 : layerCondEntropy L0.three_le fiveIndJointPMF
      (L0.activeSet {1}) (L0.condSet {1}) (-1) = 0 :=
    layerCondEntropy_activeSet_eq_zero_of_lt fiveIndJointPMF L0 {1} (by decide)
  have hIcc2 : Finset.Icc (0 : ℤ) (L'.numLayers : ℤ) = {0, 1, 2} := by
    rw [fiveInd_shift_numLayers]; decide
  have hIcc1 : Finset.Icc (0 : ℤ) ((L'.numLayers : ℤ) - 1) = {0, 1} := by
    rw [fiveInd_shift_numLayers]; decide
  have hsumL'_1 : ∑ l ∈ Finset.Icc (0 : ℤ) (L'.numLayers : ℤ),
      layerCondEntropy L'.three_le fiveIndJointPMF (L'.activeSet {1}) (L'.condSet {1}) l = 3 := by
    rw [hIcc2, Finset.sum_insert (by decide), Finset.sum_pair (by decide), ht0, ht1, ht2]
    norm_num
  have hviol : IsViolatingSet fiveIndJointPMF L' fiveIndRhat S := by
    rw [isViolatingSet_iff]
    refine ⟨by rw [relayNodes_fiveInd_eq]; decide, by decide, ?_⟩
    rw [layerRateBound_def, hsumL'_1, fiveInd_sumNodeJoint_subset, fiveInd_rateSum_subset]
    dsimp only [S]; norm_num
  have hsum52 : ∑ l ∈ Finset.Icc (0 : ℤ) (L'.numLayers : ℤ),
      layerCondEntropy L'.three_le fiveIndJointPMF
        (fun q ↦ L'.activeSet {1} q \ L'.activeSet ∅ q)
        (fun q ↦ L'.condSet {1} q \ L'.activeSet ∅ q) l = 3 := by
    have heq : ∀ l : ℤ, layerCondEntropy L'.three_le fiveIndJointPMF
          (fun q ↦ L'.activeSet {1} q \ L'.activeSet ∅ q)
          (fun q ↦ L'.condSet {1} q \ L'.activeSet ∅ q) l =
        layerCondEntropy L'.three_le fiveIndJointPMF (L'.activeSet {1}) (L'.condSet {1}) l :=
      fun l ↦ layerCondEntropy_congr L'.three_le _
        (by simp) (by simp) (by simp) (by simp)
    rw [Finset.sum_congr rfl fun l _ ↦ heq l, hsumL'_1]
  have hsum_trunc : ∑ l ∈ Finset.Icc (0 : ℤ) ((L'.numLayers : ℤ) - 1),
      layerCondEntropy L0.three_le fiveIndJointPMF
        (L0.activeSet {1}) (L0.condSet {1}) (l - 1) = 1 := by
    rw [hIcc1, Finset.sum_pair (by decide)]
    simp only [show (0 : ℤ) - 1 = -1 by ring, show (1 : ℤ) - 1 = 0 by ring]
    rw [hl0_m1]; dsimp only [L0]; rw [hl0_0]; norm_num
  have hsum_full : ∑ l ∈ Finset.Icc (0 : ℤ) (L'.numLayers : ℤ),
      layerCondEntropy L0.three_le fiveIndJointPMF
        (L0.activeSet {1}) (L0.condSet {1}) (l - 1) = 3 := by
    rw [hIcc2, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [show (0 : ℤ) - 1 = -1 by ring, show (1 : ℤ) - 1 = 0 by ring,
      show (2 : ℤ) - 1 = 1 by ring]
    rw [hl0_m1]; dsimp only [L0]; rw [hl0_0, hl0_1]; norm_num
  refine ⟨fiveInd_mem_compositeRateRegion, fiveInd_covering, fiveInd_isMaximalViolating_L0,
    hviol, by decide, ?_, ?_, ?_, ?_⟩
  · change sumNodeJointEntropyBits fiveIndJointPMF (S ∩ U) -
      ∑ l ∈ Finset.Icc (0 : ℤ) (L'.numLayers : ℤ),
        layerCondEntropy L'.three_le fiveIndJointPMF
          (fun q ↦ L'.activeSet (S ∩ U) q \ L'.activeSet (S \ U) q)
          (fun q ↦ L'.condSet (S ∩ U) q \ L'.activeSet (S \ U) q) l <
      rateSum fiveIndRhat (S ∩ U)
    rw [hS1, hS2, hsum52, fiveInd_sumNodeJoint_subset, fiveInd_rateSum_subset]; norm_num
  · change ¬ (sumNodeJointEntropyBits fiveIndJointPMF (S ∩ U) +
      ∑ l ∈ Finset.Icc (0 : ℤ) ((L'.numLayers : ℤ) - 1),
        layerCondEntropy L0.three_le fiveIndJointPMF
          (L0.activeSet (S ∩ U)) (L0.condSet (S ∩ U)) (l - 1) <
      rateSum fiveIndRhat (S ∩ U))
    rw [hS1, hsum_trunc, fiveInd_sumNodeJoint_subset, fiveInd_rateSum_subset]; norm_num
  · change ¬ (sumNodeJointEntropyBits fiveIndJointPMF (S ∩ U) -
      ∑ l ∈ Finset.Icc (0 : ℤ) ((L'.numLayers : ℤ) - 1),
        layerCondEntropy L0.three_le fiveIndJointPMF
          (L0.activeSet (S ∩ U)) (L0.condSet (S ∩ U)) (l - 1) <
      rateSum fiveIndRhat (S ∩ U))
    rw [hS1, hsum_trunc, fiveInd_sumNodeJoint_subset, fiveInd_rateSum_subset]; norm_num
  · change sumNodeJointEntropyBits fiveIndJointPMF (S ∩ U) -
      ∑ l ∈ Finset.Icc (0 : ℤ) (L'.numLayers : ℤ),
        layerCondEntropy L0.three_le fiveIndJointPMF
          (L0.activeSet (S ∩ U)) (L0.condSet (S ∩ U)) (l - 1) <
      rateSum fiveIndRhat (S ∩ U)
    rw [hS1, hsum_full, fiveInd_sumNodeJoint_subset, fiveInd_rateSum_subset]; norm_num

end Erratum2Induction27Sign

end Papers.arxiv_2209_10017


