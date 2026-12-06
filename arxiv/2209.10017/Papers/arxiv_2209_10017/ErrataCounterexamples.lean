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

public import Papers.arxiv_2209_10017.WitnessFourNode

/-!
# Genuine-Carrier Counterexamples for Corollary 1 and Lemma 5 Errata (`arXiv:2209.10017v1`)

This module provides compiling, zero-`sorry`, standard-Lean-axiom counterexamples on genuine
`cfJointPMF` and `Layering` carriers refuting the Corollary 1 and Lemma 5 discrepancies in
compiled `arXiv:2209.10017v1` (documented in `README.md#formalization-notes`):

3. **Corollary 1 proof (`mainresult.tex:37, 44, 46-51`, `\label{achievability}`,
   `\label{typpiecomp}`, `\label{cor1}`)**:
   `counterexample_typpiecomp_boundary_not_cor1` gives a $3$-node network and positive rate vector
   satisfying both (`\label{typpiecomp}`) (`∑ I > Rhat`) and (`\label{boundary}`) while failing
   (`\label{cor1}`); `not_achievability_printed_at_relayNodes` proves that the printed condition
   (`\label{achievability}`) at $S = \mathcal{S}(d)$ fails for every $d \ge 3$ and every factored
   distribution, while `witness_fourNode_achievability_discrepancy` exhibits a network satisfying
   the derived condition (`\label{cor9}`) at achievable rate `R = 1 / 2` where
   (`\label{achievability}`) fails.
4. **Lemma 5 proof (`lemma7.tex:28-30, 114, 125, 136-167`)**:
   `counterexample_FDU_overlap` exhibits a $5$-node layering satisfying (`\label{FDU}`) and
   (`\label{FDU2}`) whose boundary layer $L_{l,n}$ intersects $U^*$, refuting
   `\label{newgrandefinale4}`; `counterexample_lemma7_truncated_sum` shows on `fourJointPMF` that
   truncating the layerwise entropy sum at `|L| - 1` drops `1` bit (`0 ≠ 1`), breaking
   `\label{newgrandfinale11}` and `\label{newgrandfinale13}`.

## Main declarations

- `Papers.arxiv_2209_10017.counterexample_typpiecomp_boundary_not_cor1`
- `Papers.arxiv_2209_10017.not_achievability_printed_at_relayNodes`
- `Papers.arxiv_2209_10017.witness_fourNode_achievability_discrepancy`
- `Papers.arxiv_2209_10017.counterexample_FDU_overlap`
- `Papers.arxiv_2209_10017.counterexample_lemma7_truncated_sum`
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

section Erratum3Corollary1

private abbrev threeErrX (i : Fin 3) : Type :=
  Fin (if i.val = 0 then 4 else if i.val = 1 then 2 else 1)
private abbrev threeErrY (i : Fin 3) : Type := Fin (if i.val = 1 then 4 else 2)
private abbrev threeErrYhat (i : Fin 3) : Type := Fin (if i.val = 1 then 4 else 1)

@[instance_reducible]
private def instUniqueThreeErrXDest (hd : 3 ≤ 3) : Unique (threeErrX (destNode 3 hd)) where
  default := 0
  uniq x := by
    apply Fin.ext
    have hx : x.val < 1 :=
      lt_of_lt_of_eq x.isLt (by rw [destNode_val 3 hd]; norm_num)
    rw [Fin.val_zero]
    omega

private lemma relayNodes_three_eq' : relayNodes 3 = {(1 : Fin 3)} := by
  ext i; fin_cases i <;> simp

/-- **Counterexample to Corollary 1 proof step (`\label{typpiecomp}` + `\label{boundary}`
$\not\Rightarrow$ `\label{cor1}`, `mainresult.tex:44-51`)**: constructs a $3$-node network and
positive rate vector `Rhat = (1 / 2)` satisfying both `rateSum Rhat S < ∑_{i ∈ S} I(Yhat_i; Y_i |
X_i)` (`\label{typpiecomp}`) and `Rhat ∈ compositeRateRegion` (`\label{boundary}`) for all
nonempty `S ⊆ relayNodes 3`, while `\label{cor1}` fails (`2 < 1` is false). -/
theorem counterexample_typpiecomp_boundary_not_cor1 (hd : 3 ≤ 3 := by omega) :
    ∃ (X Y Yhat : Fin 3 → Type)
      (_ : ∀ i, Fintype (X i)) (_ : ∀ i, Fintype (Y i)) (_ : ∀ i, Fintype (Yhat i))
      (_ : Unique (X (destNode 3 hd)))
      (pX1 : PMF (X (sourceNode 3 hd)))
      (pX : ∀ i : relayNodes 3, PMF (X i.1))
      (pYhat : ∀ i : relayNodes 3, DiscreteChannel (X i.1 × Y i.1) (Yhat i.1))
      (W : DiscreteChannel (∀ i : Fin 3, X i) (∀ i : Fin 3, Y i))
      (Rhat : relayNodes 3 → ℝ),
      (∀ i : relayNodes 3, 0 < Rhat i) ∧
      (∀ S : Finset (Fin 3), S ⊆ relayNodes 3 → S.Nonempty →
        rateSum Rhat S < ∑ i : relayNodes 3,
          if i.1 ∈ S then relayCondMI (cfJointPMF hd pX1 pX pYhat W) i else 0) ∧
      Rhat ∈ compositeRateRegion hd (cfJointPMF hd pX1 pX pYhat W) ∧
      ¬ (∀ S : Finset (Fin 3), S ⊆ relayNodes 3 → S.Nonempty →
        (∑ i : relayNodes 3,
          if i.1 ∈ S then relayCondMI (cfJointPMF hd pX1 pX pYhat W) i else 0) <
        compositeRateBound hd (cfJointPMF hd pX1 pX pYhat W) S) := by
  let _ := instUniqueThreeErrXDest hd
  let pX1 : PMF (threeErrX (sourceNode 3 hd)) := PMF.uniformFintype _
  let pX : ∀ i : relayNodes 3, PMF (threeErrX i.1) := fun _ ↦ PMF.uniformFintype _
  have hY_size : ∀ i : relayNodes 3,
      (if i.1.val = 1 then 4 else 2) = (if i.1.val = 1 then 4 else 1) := fun i ↦ by
    have hi : i.1 = 1 := Finset.mem_singleton.mp (relayNodes_three_eq' ▸ i.2)
    simp [hi]
  let pYhat :
      ∀ i : relayNodes 3, DiscreteChannel (threeErrX i.1 × threeErrY i.1) (threeErrYhat i.1) :=
    fun i xy ↦ PMF.pure (Fin.cast (hY_size i) xy.2)
  let W : DiscreteChannel (∀ i : Fin 3, threeErrX i) (∀ i : Fin 3, threeErrY i) :=
    fun x ↦ PMF.pure fun i ↦
      if h1 : i.val = 1 then Fin.cast (by simp [h1]) (x 0)
      else if h2 : i.val = 2 then Fin.cast (by simp [h2]) (x 1)
      else 0
  let Q := cfJointPMF (X := threeErrX) (Y := threeErrY) (Yhat := threeErrYhat) hd pX1 pX pYhat W
  let Rhat : relayNodes 3 → ℝ := fun _ ↦ 1 / 2
  let r₁ : relayNodes 3 := ⟨1, by simp [mem_relayNodes_iff]⟩
  have hr₁ : ∀ i : relayNodes 3, i = r₁ := fun i ↦
    Subtype.ext (Finset.mem_singleton.mp (relayNodes_three_eq' ▸ i.2))
  have hsupp : ∀ ω, Q ω ≠ 0 →
      (ω.2.1 1).val = (ω.1 0).val ∧ (ω.2.1 2).val = (ω.1 1).val ∧
      (ω.2.2 r₁).val = (ω.1 0).val := by
    rintro ⟨x, y, yhat⟩ hne
    rw [cfJointPMF_apply] at hne
    have hW : W x y ≠ 0 := fun h0 ↦ hne (by rw [h0, mul_zero, zero_mul])
    have hy : y = fun i ↦
        if h1 : i.val = 1 then Fin.cast (by simp [h1]) (x 0)
        else if h2 : i.val = 2 then Fin.cast (by simp [h2]) (x 1)
        else 0 := by
      by_contra h'; exact hW (PMF.pure_apply_of_ne _ _ h')
    have hprod : (∏ i : relayNodes 3, pYhat i (x i.1, y i.1) (yhat i)) =
        pYhat r₁ (x r₁.1, y r₁.1) (yhat r₁) :=
      Fintype.prod_eq_single r₁ (fun j hj ↦ False.elim (hj (hr₁ j)))
    rw [hprod] at hne
    have hpY : pYhat r₁ (x r₁.1, y r₁.1) (yhat r₁) ≠ 0 :=
      fun h0 ↦ hne (by rw [h0, mul_zero])
    have hyh : yhat r₁ = Fin.cast (hY_size r₁) (y r₁.1) := by
      by_contra h'; exact hpY (PMF.pure_apply_of_ne _ _ h')
    have hy1v : (y 1).val = (x 0).val := by
      have h1 := congrArg (fun f ↦ (f 1).val) hy; simpa using h1
    have hy2v : (y 2).val = (x 1).val := by
      have h2 := congrArg (fun f ↦ (f 2).val) hy; simpa using h2
    have hyhv : (yhat r₁).val = (x 0).val := by
      have hv := congrArg Fin.val hyh; rw [Fin.val_cast] at hv; exact hv.trans hy1v
    exact ⟨hy1v, hy2v, hyhv⟩
  have hx0_ent : entropyRVBits Q (fun ω ↦ ω.1 0) = 2 := by
    have h0 : sourceNode 3 hd = (0 : Fin 3) := by ext; simp [sourceNode_val]
    let e0 : threeErrX (sourceNode 3 hd) ≃ threeErrX 0 :=
      { toFun := fun x ↦ Fin.cast (by rw [h0]) x, invFun := fun x ↦ Fin.cast (by rw [h0]) x
        left_inv := fun _ ↦ Fin.ext rfl, right_inv := fun _ ↦ Fin.ext rfl }
    have he := entropyRVBits_equiv Q e0 (fun ω ↦ ω.1 (sourceNode 3 hd)) (fun ω ↦ ω.1 0)
      (fun ω ↦ Fin.ext (congrArg (fun j : Fin 3 ↦ (ω.1 j).val) h0))
    have hs := entropyRVBits_cf_source_uniform hd pX pYhat W
    have hc : Fintype.card (threeErrX (sourceNode 3 hd)) = 4 := by rw [h0]; norm_num
    rw [hc] at hs
    have hlog4 : Real.logb 2 ((4 : ℕ) : ℝ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; ring
    exact he.symm.trans (hs.trans hlog4)
  have hx1_ent : entropyRVBits Q (fun ω ↦ ω.1 1) = 1 := by
    have hs := entropyRVBits_cf_relay_uniform hd pX1 pX pYhat W r₁ rfl
    have hc : Fintype.card (threeErrX 1) = 2 := by norm_num
    rw [show r₁.1 = (1 : Fin 3) from rfl, hc, Nat.cast_ofNat,
      Real.logb_self_eq_one (by norm_num)] at hs
    exact hs
  have hyh_given_x1 : condEntropyRVBits Q (fun ω ↦ ω.2.2 r₁) (fun ω ↦ ω.1 1) = 2 := by
    let e : threeErrYhat 1 ≃ threeErrX 0 :=
      { toFun := fun z ↦ Fin.cast (by simp) z, invFun := fun z ↦ Fin.cast (by simp) z
        left_inv := fun _ ↦ Fin.ext rfl, right_inv := fun _ ↦ Fin.ext rfl }
    have hL := condEntropyRVBits_eq_of_support_left_equiv Q e (fun ω ↦ ω.2.2 r₁)
      (fun ω ↦ ω.1 0) (fun ω ↦ ω.1 1) fun ω hω ↦ Fin.ext (by
        dsimp only [e, Equiv.coe_fn_mk]; rw [Fin.val_cast]; exact (hsupp ω hω).2.2)
    rw [hL, condEntropyRVBits_xCoord_of_ne hd pX1 pX pYhat W (by decide), hx0_ent]
  have hmi : relayCondMI Q r₁ = 2 := by
    rw [relayCondMI_def, condMutualInfoRVBits_eq_cond_sub, hyh_given_x1]
    have hz : condEntropyRVBits Q (fun ω ↦ ω.2.2 r₁) (fun ω ↦ (ω.2.1 1, ω.1 1)) = 0 := by
      let g : threeErrY 1 × threeErrX 1 → threeErrYhat 1 := fun t ↦ Fin.cast (by simp) t.1
      refine condEntropyRVBits_eq_zero_of_support_eq Q _ _ g fun ω hω ↦ Fin.ext ?_
      dsimp only [g]; rw [Fin.val_cast]
      exact (hsupp ω hω).2.2.trans (hsupp ω hω).1.symm
    linarith
  have hnode : nodeJointEntropyBits Q r₁ = 3 := by
    rw [nodeJointEntropyBits_def, entropyRVBits_prod_eq_left, hx1_ent, hyh_given_x1]; norm_num
  have hbound : compositeRateBound hd Q {1} = 1 := by
    rw [compositeRateBound_def, sumNodeJointEntropyBits_def]
    have hsum : (∑ i : relayNodes 3, if i.1 ∈ ({1} : Finset (Fin 3))
        then nodeJointEntropyBits Q i else 0) = nodeJointEntropyBits Q r₁ :=
      Finset.sum_eq_single r₁ (fun j _ hj ↦ False.elim (hj (hr₁ j)))
        (fun h ↦ False.elim (h (Finset.mem_univ _)))
    rw [hsum, hnode]
    have hsdiff : relayNodes 3 \ {(1 : Fin 3)} = ∅ := by
      rw [relayNodes_three_eq', Finset.sdiff_self]
    let _ := subsingleton_xSub_of_empty (X := threeErrX) hsdiff
    let _ := subsingleton_yhatSub_of_empty (Yhat := threeErrYhat) hsdiff
    let eL := (piFinsetSingletonEquiv (α := threeErrX) 1).prodCongr
      (yhatSubSingletonEquiv (Yhat := threeErrYhat) r₁.2)
    have hL := condEntropyRVBits_equiv_left Q eL (xySubRV {1})
      (fun ω ↦ (ω.1 1, ω.2.2 r₁))
      (fun ω ↦ Prod.ext (by simp [eL]) (by simp [eL]))
      (fun ω ↦ (xySubRV (relayNodes 3 \ {1}) ω, yDestRV hd ω))
    rw [hL, condEntropyRVBits_prod_left]
    have hyh_y2 : condEntropyRVBits Q (fun ω ↦ ω.2.2 r₁)
        (fun ω ↦ (xySubRV (relayNodes 3 \ {1}) ω, yDestRV hd ω)) = 2 := by
      let eYh1 : threeErrYhat 1 ≃ threeErrX 0 :=
        { toFun := fun z ↦ Fin.cast (by simp) z, invFun := fun z ↦ Fin.cast (by simp) z
          left_inv := fun _ ↦ Fin.ext rfl, right_inv := fun _ ↦ Fin.ext rfl }
      have h1 := condEntropyRVBits_eq_of_support_left_equiv Q eYh1 (fun ω ↦ ω.2.2 r₁)
        (fun ω ↦ ω.1 0) (fun ω ↦ (xySubRV (relayNodes 3 \ {1}) ω, yDestRV hd ω))
        fun ω hω ↦ Fin.ext (by
          dsimp only [eYh1, Equiv.coe_fn_mk]; rw [Fin.val_cast]; exact (hsupp ω hω).2.2)
      let g : ((∀ i : ↥(relayNodes 3 \ {1}), threeErrX i.1) ×
              (∀ i : {i : relayNodes 3 // i.1 ∈ relayNodes 3 \ {1}}, threeErrYhat i.1.1)) ×
            threeErrY (destNode 3 hd) → threeErrX 1 :=
        fun t ↦ Fin.cast (by rw [destNode_val 3 hd]; norm_num) t.2
      let h : threeErrX 1 →
          ((∀ i : ↥(relayNodes 3 \ {1}), threeErrX i.1) ×
            (∀ i : {i : relayNodes 3 // i.1 ∈ relayNodes 3 \ {1}}, threeErrYhat i.1.1)) ×
          threeErrY (destNode 3 hd) :=
        fun x1 ↦ ((default, default), Fin.cast (by rw [destNode_val 3 hd]; norm_num) x1)
      have h2 := condEntropyRVBits_eq_of_support_bijection Q (fun ω ↦ ω.1 0)
        (fun ω ↦ (xySubRV (relayNodes 3 \ {1}) ω, yDestRV hd ω))
        (fun ω ↦ ω.1 1) g h fun ω hω ↦ by
        refine ⟨Fin.ext ?_, Prod.ext (Prod.ext (Subsingleton.elim _ _)
          (Subsingleton.elim _ _)) (Fin.ext ?_)⟩
        · dsimp only [g]; rw [Fin.val_cast, yDestRV_apply]
          have hdv : (ω.2.1 (destNode 3 hd)).val = (ω.2.1 2).val :=
            congrArg (fun j : Fin 3 ↦ (ω.2.1 j).val) (by ext; simp [destNode_val])
          exact hdv.trans (hsupp ω hω).2.1
        · dsimp only [h]; rw [Fin.val_cast, yDestRV_apply]
          have hdv : (ω.2.1 (destNode 3 hd)).val = (ω.2.1 2).val :=
            congrArg (fun j : Fin 3 ↦ (ω.2.1 j).val) (by ext; simp [destNode_val])
          exact (hsupp ω hω).2.1.symm.trans hdv.symm
      rw [h1, h2, condEntropyRVBits_xCoord_of_ne hd pX1 pX pYhat W (by decide), hx0_ent]
    have hx1_yhy2 : condEntropyRVBits Q (fun ω ↦ ω.1 1)
        (fun ω ↦ (ω.2.2 r₁, (xySubRV (relayNodes 3 \ {1}) ω, yDestRV hd ω))) = 0 := by
      let g : threeErrYhat 1 ×
            (((∀ i : ↥(relayNodes 3 \ {1}), threeErrX i.1) ×
              (∀ i : {i : relayNodes 3 // i.1 ∈ relayNodes 3 \ {1}}, threeErrYhat i.1.1)) ×
            threeErrY (destNode 3 hd)) → threeErrX 1 :=
        fun t ↦ Fin.cast (by rw [destNode_val 3 hd]; norm_num) t.2.2
      refine condEntropyRVBits_eq_zero_of_support_eq Q _ _ g fun ω hω ↦ Fin.ext ?_
      dsimp only [g]; rw [Fin.val_cast, yDestRV_apply]
      have hdv : (ω.2.1 (destNode 3 hd)).val = (ω.2.1 2).val :=
        congrArg (fun j : Fin 3 ↦ (ω.2.1 j).val) (by ext; simp [destNode_val])
      exact (hsupp ω hω).2.1.symm.trans hdv.symm
    rw [hyh_y2, hx1_yhy2]; norm_num
  have hS_eq : ∀ S : Finset (Fin 3), S ⊆ relayNodes 3 → S.Nonempty → S = {1} := by
    intro S hS ⟨a, ha⟩
    obtain rfl : a = 1 := Finset.mem_singleton.mp (relayNodes_three_eq' ▸ hS ha)
    exact Finset.Subset.antisymm (relayNodes_three_eq' ▸ hS)
      (Finset.singleton_subset_iff.mpr ha)
  have hsum_mi : (∑ i : relayNodes 3, if i.1 ∈ ({1} : Finset (Fin 3))
      then relayCondMI Q i else 0) = 2 := by
    have hsum := Finset.sum_eq_single r₁ (fun j _ hj ↦ False.elim (hj (hr₁ j)))
      (fun h ↦ False.elim (h (Finset.mem_univ _))) (f := fun i : relayNodes 3 ↦
        if i.1 ∈ ({1} : Finset (Fin 3)) then relayCondMI Q i else 0)
    rw [hsum]; simp [r₁, hmi]
  refine ⟨threeErrX, threeErrY, threeErrYhat, inferInstance, inferInstance, inferInstance,
    inferInstance, pX1, pX, pYhat, W, Rhat, fun _ ↦ by norm_num [Rhat], ?_, ?_, ?_⟩
  · intro S hS hSne
    obtain rfl := hS_eq S hS hSne
    rw [rateSum_singleton Rhat r₁.2, hsum_mi]
    norm_num [Rhat]
  · rw [mem_compositeRateRegion_iff]
    intro S hS hSne
    obtain rfl := hS_eq S hS hSne
    rw [rateSum_singleton Rhat r₁.2, hbound]
    norm_num [Rhat]
  · intro h
    have hlt := h {1} (by simp [relayNodes_three_eq']) ⟨1, by simp⟩
    rw [hsum_mi, hbound] at hlt
    norm_num at hlt

/-- **Universal impossibility of the printed Corollary 1 condition (`mainresult.tex:37`,
`\label{achievability}`) at $S = \mathcal{S}(d)$**: for every $d \ge 3$ and every factored
single-letter distribution, the right-hand side of (`\label{achievability}`) at $S = \mathcal{S}(d)$
vanishes because $\mathcal{S}(d) \setminus \mathcal{S}(d) = \emptyset$, whereas the left-hand side
is nonnegative. -/
theorem not_achievability_printed_at_relayNodes
    {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (Yhat i)]
    [Unique (X (destNode d hd))]
    (pX1 : PMF (X (sourceNode d hd)))
    (pX : ∀ i : relayNodes d, PMF (X i.1))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.1 × Y i.1) (Yhat i.1))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i)) :
    ¬ (condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
        (yhatSubRV (relayNodes d)) (ySubRV (relayNodes d))
        (fun ω ↦ (xSubRV (relayNodes d) ω,
          yhatSubRV (relayNodes d \ relayNodes d) ω, yDestRV hd ω)) <
      condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
        (xSubRV (relayNodes d))
        (fun ω ↦ yhatSubRV (relayNodes d \ relayNodes d) ω)
        (fun ω ↦ (xSubRV (relayNodes d \ relayNodes d) ω, yDestRV hd ω))) := by
  let _ := subsingleton_yhatSub_of_empty (Yhat := Yhat) (Finset.sdiff_self (relayNodes d))
  have hz : condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
      (xSubRV (relayNodes d))
      (fun ω ↦ yhatSubRV (relayNodes d \ relayNodes d) ω)
      (fun ω ↦ (xSubRV (relayNodes d \ relayNodes d) ω, yDestRV hd ω)) = 0 :=
    condMutualInfoRVBits_of_subsingleton_right _ _ _ _
  rw [hz]
  exact not_lt_of_ge (condMutualInfoRVBits_nonneg _ _ _ _)

/-- **Discrepancy between printed `\label{achievability}` and derived `\label{cor9}`**: on the
$4$-node relay network, the derived cut-set condition (`\label{cor9}`) holds strictly for every
nonempty $S \subseteq \mathcal{S}(4)$ and rate `R = 1 / 2` is achievable, whereas printed
`\label{achievability}` fails at $S = \mathcal{S}(4)$. -/
theorem witness_fourNode_achievability_discrepancy :
    ∃ (X Y Yhat : Fin 4 → Type)
      (_ : ∀ i, Fintype (X i)) (_ : ∀ i, Fintype (Y i)) (_ : ∀ i, Fintype (Yhat i))
      (_ : Unique (X (destNode 4 fourHd)))
      (pX1 : PMF (X (sourceNode 4 fourHd)))
      (pX : ∀ i : relayNodes 4, PMF (X i.1))
      (pYhat : ∀ i : relayNodes 4, DiscreteChannel (X i.1 × Y i.1) (Yhat i.1))
      (W : DiscreteChannel (∀ i : Fin 4, X i) (∀ i : Fin 4, Y i)),
      (∀ S : Finset (Fin 4), S ⊆ relayNodes 4 → S.Nonempty →
        condMutualInfoRVBits (cfJointPMF fourHd pX1 pX pYhat W)
          (yhatSubRV S) (ySubRV S)
          (fun ω ↦ (xSubRV (relayNodes 4) ω, yhatSubRV (relayNodes 4 \ S) ω, yDestRV fourHd ω)) <
        condMutualInfoRVBits (cfJointPMF fourHd pX1 pX pYhat W)
          (xSubRV S) (fun ω ↦ (yhatSubRV (relayNodes 4 \ S) ω, yDestRV fourHd ω))
          (xSubRV (relayNodes 4 \ S))) ∧
      IsAchievableRelayMaxRate fourHd W (1 / 2) ∧
      ¬ (∀ S : Finset (Fin 4), S ⊆ relayNodes 4 → S.Nonempty →
        condMutualInfoRVBits (cfJointPMF fourHd pX1 pX pYhat W)
          (yhatSubRV S) (ySubRV S)
          (fun ω ↦ (xSubRV (relayNodes 4) ω, yhatSubRV (relayNodes 4 \ S) ω, yDestRV fourHd ω)) <
        condMutualInfoRVBits (cfJointPMF fourHd pX1 pX pYhat W)
          (xSubRV S) (fun ω ↦ yhatSubRV (relayNodes 4 \ S) ω)
          (fun ω ↦ (xSubRV (relayNodes 4 \ S) ω, yDestRV fourHd ω))) := by
  obtain ⟨X, Y, Yhat, _, _, _, _, pX1, pX, pYhat, W, _, _, _, hcut, _, _, _, _, _, hach⟩ :=
    witness_fourNode_twoLayer_joint
  refine ⟨X, Y, Yhat, inferInstance, inferInstance, inferInstance, inferInstance,
    pX1, pX, pYhat, W, hcut, hach, fun hprint ↦ ?_⟩
  exact not_achievability_printed_at_relayNodes fourHd pX1 pX pYhat W
    (hprint (relayNodes 4) Finset.Subset.rfl (relayNodes_nonempty 4 fourHd))

end Erratum3Corollary1

section Erratum4Lemma5

private lemma relayNodes_five_eq : relayNodes 5 = {(1 : Fin 5), 2, 3} := by
  ext i; fin_cases i <;> simp

/-- Non-separated $5$-node layering `({2}, {1}, {3})` used to witness shared-boundary overlap. -/
def fiveOverlapLayering : Layering 5 where
  numLayers := 3
  numLayers_pos := by decide
  layers := fun r ↦ if r.val = 0 then {2} else if r.val = 1 then {1} else {3}
  subset_relay := fun r ↦ by fin_cases r <;> simp [relayNodes_five_eq]
  pairwiseDisjoint := fun r q hrq ↦ by
    fin_cases r <;> fin_cases q <;> simp_all
  biUnion_eq := by
    rw [relayNodes_five_eq]; decide
  last_nonempty := by simp

/-- **Counterexample to Lemma 5 `\label{FDU}`/`\label{FDU2}` separator step (`lemma7.tex:28-30,
114`)**: on the $5$-node layering `({2}, {1}, {3})` with `U* = {1, 3}` and `l = 1`, both
`\label{FDU}` (`U* ⊆ ⋃_{q=l}^{|L|-1} L_q`) and `\label{FDU2}` (`S(5) \ U* ⊆ ⋃_{q=0}^l L_q`) hold,
yet the shared boundary layer `L_1 = {1}` intersects `U*`, refuting both
`⋃_{k=0}^l L_k = S(5) \ U*` and `\label{newgrandefinale4}` at `q = 2`. -/
theorem counterexample_FDU_overlap :
    let L := fiveOverlapLayering
    let Ustar : Finset (Fin 5) := {1, 3}
    let l : ℤ := 1
    let q : ℤ := 2
    Ustar ⊆ relayNodes 5 ∧ Ustar.Nonempty ∧
    (0 : ℤ) ≤ l ∧ l + 1 ≤ q ∧ q ≤ (L.numLayers : ℤ) - 1 ∧
    Ustar ⊆ (Finset.Icc l ((L.numLayers : ℤ) - 1)).biUnion L.layerSet ∧
    relayNodes 5 \ Ustar ⊆ (Finset.Icc (0 : ℤ) l).biUnion L.layerSet ∧
    (Finset.Icc (0 : ℤ) l).biUnion L.layerSet ≠ relayNodes 5 \ Ustar ∧
    L.condSet Ustar q ≠
      ((relayNodes 5 \ Ustar) ∪ (Finset.Icc (l + 1) q).biUnion L.layerSet) \
        L.activeSet Ustar q := by
  let L := fiveOverlapLayering
  let Ustar : Finset (Fin 5) := {1, 3}
  have h1 : L.layerIndex 1 = 1 :=
    L.layerIndex_eq_of_mem (l := ⟨1, by decide⟩) (by simp [L, fiveOverlapLayering])
  have h2 : L.layerIndex 2 = 0 :=
    L.layerIndex_eq_of_mem (l := ⟨0, by decide⟩) (by simp [L, fiveOverlapLayering])
  have h3 : L.layerIndex 3 = 2 :=
    L.layerIndex_eq_of_mem (l := ⟨2, by decide⟩) (by simp [L, fiveOverlapLayering])
  have hU_sub : Ustar ⊆ relayNodes 5 := by simp [Ustar, relayNodes_five_eq]
  have hFDU : Ustar ⊆ (Finset.Icc (1 : ℤ) ((L.numLayers : ℤ) - 1)).biUnion L.layerSet := by
    intro i hi
    rw [Finset.mem_biUnion]
    rcases Finset.mem_insert.mp hi with rfl | hi3
    · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by simp [L, fiveOverlapLayering]⟩,
        L.mem_layerSet_iff.mpr ⟨by simp [relayNodes_five_eq], by simp [h1]⟩⟩
    · obtain rfl := Finset.mem_singleton.mp hi3
      exact ⟨2, Finset.mem_Icc.mpr ⟨by decide, by simp [L, fiveOverlapLayering]⟩,
        L.mem_layerSet_iff.mpr ⟨by simp [relayNodes_five_eq], by simp [h3]⟩⟩
  have hFDU2 : relayNodes 5 \ Ustar ⊆ (Finset.Icc (0 : ℤ) 1).biUnion L.layerSet := by
    intro i hi
    have hi2 : i = 2 := by
      have hi' := Finset.mem_sdiff.mp hi
      rw [relayNodes_five_eq] at hi'
      revert hi'
      fin_cases i <;> decide
    subst hi2
    exact Finset.mem_biUnion.mpr ⟨0, by decide,
      L.mem_layerSet_iff.mpr ⟨by simp [relayNodes_five_eq], by simp [h2]⟩⟩
  have hne_pref : (Finset.Icc (0 : ℤ) 1).biUnion L.layerSet ≠ relayNodes 5 \ Ustar := by
    intro heq
    have h1mem : (1 : Fin 5) ∈ (Finset.Icc (0 : ℤ) 1).biUnion L.layerSet :=
      Finset.mem_biUnion.mpr ⟨1, by decide,
        L.mem_layerSet_iff.mpr ⟨by simp [relayNodes_five_eq], by simp [h1]⟩⟩
    rw [heq, Finset.mem_sdiff] at h1mem
    exact h1mem.2 (Finset.mem_insert_self _ _)
  have hne_cond : L.condSet Ustar 2 ≠
      ((relayNodes 5 \ Ustar) ∪ (Finset.Icc (1 + 1 : ℤ) 2).biUnion L.layerSet) \
        L.activeSet Ustar 2 := by
    intro heq
    have h1mem : (1 : Fin 5) ∈ L.condSet Ustar 2 :=
      L.mem_condSet_iff.mpr ⟨by simp [relayNodes_five_eq], by simp [h1], fun ⟨_, h⟩ ↦ by omega⟩
    rw [heq, Finset.mem_sdiff, Finset.mem_union] at h1mem
    rcases h1mem.1 with h1sdiff | h1up
    · exact (Finset.mem_sdiff.mp h1sdiff).2 (Finset.mem_insert_self _ _)
    · rw [Finset.mem_biUnion] at h1up
      obtain ⟨k, hk, hkmem⟩ := h1up
      rw [Finset.mem_Icc] at hk
      have hk2 : k = 2 := by omega
      subst hk2
      have hidx := (L.mem_layerSet_iff.mp hkmem).2
      omega
  refine ⟨hU_sub, ⟨1, Finset.mem_insert_self _ _⟩, by decide, by decide,
    by dsimp only [L, fiveOverlapLayering]; decide, hFDU, hFDU2, hne_pref, hne_cond⟩

/-- **Counterexample to Lemma 5 truncated upper limit `|L_{d,n}| - 1` (`lemma7.tex:125,
136-167`)**: on `fourJointPMF` with `L₁ = shiftLayering (singleLayering 4 fourHd) {1}`, `U* = {1}`,
and separator index `l = 0`, `L₁.numLayers = 2`, all of `U*` lies strictly above `l` and
`S(4) \ U*` lies at or below `l`, yet the truncated tail sum over `q ∈ {1, ..., |L₁| - 1}` is `0`
whereas the full tail sum over `q ∈ {1, ..., |L₁|}` equals
`H(X_{U*} \hat{Y}_{U*} | X_{S(4) \ U*} \hat{Y}_{S(4) \ U*} Y_3) = 1`. -/
theorem counterexample_lemma7_truncated_sum :
    let L₀ := singleLayering 4 fourHd
    let Ustar : Finset (Fin 4) := {1}
    let L₁ := shiftLayering L₀ Ustar
    let l : ℤ := 0
    Ustar ⊆ relayNodes 4 ∧ Ustar.Nonempty ∧ L₁.numLayers = 2 ∧
    (∀ i ∈ Ustar, l < (L₁.layerIndex i : ℤ)) ∧
    (∀ j ∈ relayNodes 4 \ Ustar, (L₁.layerIndex j : ℤ) ≤ l) ∧
    ∑ q ∈ Finset.Icc (l + 1) ((L₁.numLayers : ℤ) - 1),
      layerCondEntropy L₁.three_le fourJointPMF (L₁.activeSet Ustar) (L₁.condSet Ustar) q = 0 ∧
    ∑ q ∈ Finset.Icc (l + 1) (L₁.numLayers : ℤ),
      layerCondEntropy L₁.three_le fourJointPMF (L₁.activeSet Ustar) (L₁.condSet Ustar) q = 1 ∧
    condEntropyRVBits fourJointPMF (xySubRV Ustar)
      (fun ω ↦ (xySubRV (relayNodes 4 \ Ustar) ω, yDestRV fourHd ω)) = 1 ∧
    ∑ q ∈ Finset.Icc (l + 1) ((L₁.numLayers : ℤ) - 1),
      layerCondEntropy L₁.three_le fourJointPMF (L₁.activeSet Ustar) (L₁.condSet Ustar) q ≠
    condEntropyRVBits fourJointPMF (xySubRV Ustar)
      (fun ω ↦ (xySubRV (relayNodes 4 \ Ustar) ω, yDestRV fourHd ω)) := by
  let _ := instUniqueFourWXDest
  let L₀ := singleLayering 4 fourHd
  let Ustar : Finset (Fin 4) := {1}
  let L₁ := shiftLayering L₀ Ustar
  have hnum : L₁.numLayers = 2 := by
    rw [numLayers_shiftLayering, shiftNumLayers_def]
    simp [L₀, Ustar]
  have hidx1 : L₁.layerIndex 1 = 1 := by
    rw [layerIndex_shiftLayering L₀ Ustar fourR1.2]
    simp only [Ustar, Finset.mem_singleton_self, ↓reduceIte]
    have hlt : L₀.layerIndex 1 < L₀.numLayers := L₀.layerIndex_lt fourR1.2
    rw [singleLayering_numLayers 4 fourHd] at hlt; omega
  have hidx2 : L₁.layerIndex 2 = 0 := by
    rw [layerIndex_shiftLayering L₀ Ustar fourR2.2]
    simp only [Ustar, Finset.mem_singleton, show (2 : Fin 4) ≠ 1 by decide, ↓reduceIte]
    have hlt : L₀.layerIndex 2 < L₀.numLayers := L₀.layerIndex_lt fourR2.2
    rw [singleLayering_numLayers 4 fourHd] at hlt; omega
  have hU_gt : ∀ i ∈ Ustar, (0 : ℤ) < (L₁.layerIndex i : ℤ) := fun i hi ↦ by
    obtain rfl := Finset.mem_singleton.mp hi; simp [hidx1]
  have hcomp_le : ∀ j ∈ relayNodes 4 \ Ustar, (L₁.layerIndex j : ℤ) ≤ 0 := fun j hj ↦ by
    have hj' := Finset.mem_sdiff.mp hj
    rw [relayNodes_four_eq] at hj'
    have hj2 : j = 2 := by revert hj'; fin_cases j <;> decide
    subst hj2; simp [hidx2]
  have hL1_0 : L₁.layerSet 0 = {2} := by
    ext x; fin_cases x <;> simp [L₁.mem_layerSet_iff, hidx1, hidx2, fourR2.2]
  have hL1_1 : L₁.layerSet 1 = {1} := by
    ext x; fin_cases x <;> simp [L₁.mem_layerSet_iff, hidx1, hidx2, fourR1.2]
  have hL1_2 : L₁.layerSet 2 = ∅ := L₁.layerSet_of_ge (by rw [hnum]; rfl)
  have ha0 : L₁.activeSet {1} 0 = ∅ := by rw [L₁.activeSet_def, hL1_0]; decide
  have ha1 : L₁.activeSet {1} 1 = {1} := by rw [L₁.activeSet_def, hL1_1]; decide
  have ha2 : L₁.activeSet {1} 2 = ∅ := by rw [L₁.activeSet_def, hL1_2]; decide
  have hc0 : L₁.condSet {1} 0 = {2} := by
    ext x; fin_cases x <;> simp [L₁.mem_condSet_iff, hidx1, hidx2, fourR2.2]
  have hc1 : L₁.condSet {1} 1 = {2} := by
    ext x; fin_cases x <;> simp [L₁.mem_condSet_iff, hidx1, hidx2, fourR1.2, fourR2.2]
  have hc2 : L₁.condSet {1} 2 = {1, 2} := by
    ext x; fin_cases x <;> simp [L₁.mem_condSet_iff, hidx1, hidx2, fourR1.2, fourR2.2]
  have ht1 : layerCondEntropy L₁.three_le fourJointPMF (L₁.activeSet {1}) (L₁.condSet {1}) 1 =
      0 := by
    rw [layerCondEntropy_def, show (1 : ℤ) - 1 = 0 by ring]
    let _ := subsingleton_yhatSub_of_empty (Yhat := fourWYhat) ha0
    rw [condEntropy_drop_snd]
    let r2c : {i : relayNodes 4 // i.1 ∈ L₁.condSet {1} 0} :=
      ⟨fourR2, by rw [hc0]; exact Finset.mem_singleton_self _⟩
    let g : ((∀ i : ↥(L₁.condSet {1} 1), fourWX i.1) ×
          (∀ i : {i : relayNodes 4 // i.1 ∈ L₁.condSet {1} 0}, fourWYhat i.1.1) ×
          fourWY (destNode 4 L₁.three_le)) → (∀ i : ↥(L₁.activeSet {1} 1), fourWX i.1) :=
      fun t i ↦ Fin.cast (by
        have hi : i.1 = 1 := Finset.mem_singleton.mp (ha1.subset i.2)
        simp [r2c, hi]) (t.2.1 r2c)
    refine condEntropyRVBits_eq_zero_of_support_eq fourJointPMF _ _ g fun ω hω ↦ ?_
    funext ⟨i, hi⟩; have hi1 : i = 1 := Finset.mem_singleton.mp (ha1.subset hi)
    subst hi1; apply Fin.ext; dsimp only [g]; rw [xSubRV_apply, Fin.val_cast, yhatSubRV_apply]
    exact (fourJointPMF_support_eq ω hω).2.2.2.2.symm
  have hsdiff : relayNodes 4 \ {(1 : Fin 4)} = {2} := by rw [relayNodes_four_eq]; decide
  have hcond_full : condEntropyRVBits fourJointPMF (xySubRV {1})
      (fun ω ↦ (xySubRV (relayNodes 4 \ {1}) ω, yDestRV fourHd ω)) = 1 := by
    let eL := (piFinsetSingletonEquiv (α := fourWX) 1).prodCongr
      (yhatSubSingletonEquiv (Yhat := fourWYhat) fourR1.2)
    have heL := condEntropyRVBits_equiv_left fourJointPMF eL (xySubRV {1})
      (fun ω ↦ (ω.1 1, ω.2.2 fourR1))
      (fun ω ↦ Prod.ext (by simp [eL]) (by simp [eL]))
      (fun ω ↦ (xySubRV (relayNodes 4 \ {1}) ω, yDestRV fourHd ω))
    rw [heL, condEntropyRVBits_prod_left]
    let r2s : {i : relayNodes 4 // i.1 ∈ relayNodes 4 \ {(1 : Fin 4)}} :=
      ⟨fourR2, by rw [hsdiff]; exact Finset.mem_singleton_self _⟩
    have hx1_zero : condEntropyRVBits fourJointPMF (fun ω ↦ ω.1 1)
        (fun ω ↦ (ω.2.2 fourR1, (xySubRV (relayNodes 4 \ {1}) ω, yDestRV fourHd ω))) = 0 := by
      let g : fourWYhat 1 ×
            (((∀ i : ↥(relayNodes 4 \ {1}), fourWX i.1) ×
              (∀ i : {i : relayNodes 4 // i.1 ∈ relayNodes 4 \ {1}}, fourWYhat i.1.1)) ×
              fourWY (destNode 4 fourHd)) → fourWX 1 :=
        fun t ↦ Fin.cast (by simp [r2s]) (t.2.1.2 r2s)
      refine condEntropyRVBits_eq_zero_of_support_eq fourJointPMF _ _ g fun ω hω ↦ Fin.ext ?_
      dsimp only [g]; rw [Fin.val_cast]; simp only [xySubRV_apply, yhatSubRV_apply]
      exact (fourJointPMF_support_eq ω hω).2.2.2.2.symm
    have hyh1_one : condEntropyRVBits fourJointPMF (fun ω ↦ ω.2.2 fourR1)
        (fun ω ↦ (xySubRV (relayNodes 4 \ {1}) ω, yDestRV fourHd ω)) = 1 := by
      let eYh1 : fourWYhat 1 ≃ fourWX 0 :=
        { toFun := fun z ↦ Fin.cast (by simp) z, invFun := fun z ↦ Fin.cast (by simp) z
          left_inv := fun _ ↦ Fin.ext rfl, right_inv := fun _ ↦ Fin.ext rfl }
      have h1 := condEntropyRVBits_eq_of_support_left_equiv fourJointPMF eYh1
        (fun ω ↦ ω.2.2 fourR1) (fun ω ↦ ω.1 0)
        (fun ω ↦ (xySubRV (relayNodes 4 \ {1}) ω, yDestRV fourHd ω))
        fun ω hω ↦ Fin.ext (by
          dsimp only [eYh1, Equiv.coe_fn_mk]; rw [Fin.val_cast]
          exact (fourJointPMF_support_eq ω hω).2.2.2.1)
      let g : ((∀ i : ↥(relayNodes 4 \ {1}), fourWX i.1) ×
              (∀ i : {i : relayNodes 4 // i.1 ∈ relayNodes 4 \ {1}}, fourWYhat i.1.1)) ×
            fourWY (destNode 4 fourHd) → fourWX 1 × fourWX 2 :=
        fun t ↦ (Fin.cast (by simp [r2s]) (t.1.2 r2s),
          t.1.1 ⟨2, by rw [hsdiff]; exact Finset.mem_singleton_self _⟩)
      let h : fourWX 1 × fourWX 2 →
          ((∀ i : ↥(relayNodes 4 \ {1}), fourWX i.1) ×
            (∀ i : {i : relayNodes 4 // i.1 ∈ relayNodes 4 \ {1}}, fourWYhat i.1.1)) ×
          fourWY (destNode 4 fourHd) :=
        fun x12 ↦ ((fun i ↦ Fin.cast (by
            have hi : i.1 = 2 := Finset.mem_singleton.mp (hsdiff.subset i.2); rw [hi]) x12.2,
          fun j ↦ Fin.cast (by
            have hj : j.1.1 = 2 := Finset.mem_singleton.mp (hsdiff.subset j.2)
            simp [hj]) x12.1),
          Fin.cast (by rw [destNode_val 4 fourHd]; norm_num) x12.2)
      have h2 := condEntropyRVBits_eq_of_support_bijection fourJointPMF (fun ω ↦ ω.1 0)
        (fun ω ↦ (xySubRV (relayNodes 4 \ {1}) ω, yDestRV fourHd ω))
        (fun ω ↦ (ω.1 1, ω.1 2)) g h fun ω hω ↦ by
        have hs := fourJointPMF_support_eq ω hω
        refine ⟨Prod.ext (Fin.ext ?_) (Fin.ext ?_), Prod.ext (Prod.ext (funext fun i ↦ Fin.ext ?_)
          (funext fun j ↦ Fin.ext ?_)) (Fin.ext ?_)⟩
        · dsimp only [g]; rw [Fin.val_cast]; simp only [xySubRV_apply, yhatSubRV_apply]
          exact hs.2.2.2.2
        · dsimp only [g]; simp only [xySubRV_apply, xSubRV_apply]
        · have hi : i.1 = 2 := Finset.mem_singleton.mp (hsdiff.subset i.2)
          dsimp only [h]; rw [Fin.val_cast]; simp only [xySubRV_apply, xSubRV_apply]
          exact congrArg (fun k : Fin 4 ↦ (ω.1 k).val) hi.symm
        · have hj : j.1.1 = 2 := Finset.mem_singleton.mp (hsdiff.subset j.2)
          rcases j with ⟨⟨j, hjr⟩, hjm⟩; dsimp only at hj; subst hj
          dsimp only [h]; rw [Fin.val_cast]; simp only [xySubRV_apply, yhatSubRV_apply]
          exact hs.2.2.2.2.symm
        · dsimp only [h]; rw [Fin.val_cast, yDestRV_apply]
          have hdv : (ω.2.1 (destNode 4 fourHd)).val = (ω.2.1 3).val :=
            congrArg (fun j : Fin 4 ↦ (ω.2.1 j).val) (by ext; simp [destNode_val])
          exact hs.2.2.1.symm.trans hdv.symm
      exact h1.trans (h2.trans condEntropy_x0_given_x12)
    linarith
  have ht2 : layerCondEntropy L₁.three_le fourJointPMF (L₁.activeSet {1}) (L₁.condSet {1}) 2 =
      1 := by
    rw [layerCondEntropy_def, show (2 : ℤ) - 1 = 1 by ring]
    let _ := subsingleton_xSub_of_empty (X := fourWX) ha2
    rw [condEntropy_drop_fst]
    let eYh1 : fourWYhat 1 ≃ fourWX 0 :=
      { toFun := fun z ↦ Fin.cast (by simp) z, invFun := fun z ↦ Fin.cast (by simp) z
        left_inv := fun _ ↦ Fin.ext rfl, right_inv := fun _ ↦ Fin.ext rfl }
    let eL := (yhatSubCongr (Yhat := fourWYhat) ha1).trans
      ((yhatSubSingletonEquiv fourR1.2).trans eYh1)
    have hL := condEntropyRVBits_eq_of_support_left_equiv fourJointPMF eL
      (yhatSubRV (L₁.activeSet {1} 1)) (fun ω ↦ ω.1 0)
      (fun ω ↦ (xSubRV (L₁.condSet {1} 2) ω, yhatSubRV (L₁.condSet {1} 1) ω,
        yDestRV L₁.three_le ω))
      fun ω hω ↦ Fin.ext (by
        dsimp only [eL, eYh1, Equiv.coe_fn_mk]
        simp only [Equiv.trans_apply, Equiv.coe_fn_mk, Fin.val_cast,
          yhatSubSingletonEquiv_apply, yhatSubCongr_apply, yhatSubRV_apply]
        exact (fourJointPMF_support_eq ω hω).2.2.2.1)
    let r1c : ↥(L₁.condSet {1} 2) := ⟨1, by rw [hc2]; exact Finset.mem_insert_self _ _⟩
    let r2c : ↥(L₁.condSet {1} 2) := ⟨2, by rw [hc2]; simp⟩
    let g : (∀ i : ↥(L₁.condSet {1} 2), fourWX i.1) ×
          (∀ i : {i : relayNodes 4 // i.1 ∈ L₁.condSet {1} 1}, fourWYhat i.1.1) ×
          fourWY (destNode 4 L₁.three_le) → fourWX 1 × fourWX 2 :=
      fun t ↦ (t.1 r1c, t.1 r2c)
    let h : fourWX 1 × fourWX 2 →
          (∀ i : ↥(L₁.condSet {1} 2), fourWX i.1) ×
          (∀ i : {i : relayNodes 4 // i.1 ∈ L₁.condSet {1} 1}, fourWYhat i.1.1) ×
          fourWY (destNode 4 L₁.three_le) :=
      fun x12 ↦ (fun i ↦ if hi : i.1.val = 1 then Fin.cast (by simp [hi]) x12.1
          else Fin.cast (by
            have hi2 : i.1.val = 2 := by
              rcases Finset.mem_insert.mp (hc2.subset i.2) with h1 | h2
              · exact False.elim (hi (congrArg Fin.val h1))
              · exact congrArg Fin.val (Finset.mem_singleton.mp h2)
            simp [hi2]) x12.2,
        fun j ↦ Fin.cast (by
          have hj : j.1.1 = 2 := Finset.mem_singleton.mp (hc1.subset j.2); simp [hj]) x12.1,
        Fin.cast (by rw [destNode_val 4 L₁.three_le]; norm_num) x12.2)
    have hR := condEntropyRVBits_eq_of_support_bijection fourJointPMF (fun ω ↦ ω.1 0)
      (fun ω ↦ (xSubRV (L₁.condSet {1} 2) ω, yhatSubRV (L₁.condSet {1} 1) ω,
        yDestRV L₁.three_le ω))
      (fun ω ↦ (ω.1 1, ω.1 2)) g h fun ω hω ↦ by
      have hs := fourJointPMF_support_eq ω hω
      refine ⟨Prod.ext (by simp [g, r1c, xSubRV_apply]) (by simp [g, r2c, xSubRV_apply]),
        Prod.ext (funext fun i ↦ Fin.ext ?_) (Prod.ext (funext fun j ↦ Fin.ext ?_) (Fin.ext ?_))⟩
      · dsimp only [h]; by_cases hi : i.1.val = 1
        · simp only [hi, ↓reduceDIte, Fin.val_cast, xSubRV_apply]
          exact congrArg (fun k : Fin 4 ↦ (ω.1 k).val) (Fin.ext hi).symm
        · have hi2 : i.1 = 2 := Finset.mem_singleton.mp
            ((Finset.mem_insert.mp (hc2.subset i.2)).resolve_left fun h1 ↦ hi (congrArg Fin.val h1))
          simp only [hi, ↓reduceDIte, Fin.val_cast, xSubRV_apply]
          exact congrArg (fun k : Fin 4 ↦ (ω.1 k).val) hi2.symm
      · have hj : j.1.1 = 2 := Finset.mem_singleton.mp (hc1.subset j.2)
        rcases j with ⟨⟨j, hjr⟩, hjm⟩; dsimp only at hj; subst hj
        dsimp only [h]; rw [Fin.val_cast, yhatSubRV_apply]; exact hs.2.2.2.2.symm
      · dsimp only [h]; rw [Fin.val_cast, yDestRV_apply]
        have hdv : (ω.2.1 (destNode 4 L₁.three_le)).val = (ω.2.1 3).val :=
          congrArg (fun j : Fin 4 ↦ (ω.2.1 j).val) (by ext; simp [destNode_val])
        exact hs.2.2.1.symm.trans hdv.symm
    exact hL.trans (hR.trans condEntropy_x0_given_x12)
  have htrunc : ∑ q ∈ Finset.Icc (0 + 1 : ℤ) ((L₁.numLayers : ℤ) - 1),
      layerCondEntropy L₁.three_le fourJointPMF (L₁.activeSet {1}) (L₁.condSet {1}) q = 0 := by
    have hIcc : Finset.Icc (0 + 1 : ℤ) ((L₁.numLayers : ℤ) - 1) = {1} := by rw [hnum]; decide
    rw [hIcc, Finset.sum_singleton, ht1]
  have hfull : ∑ q ∈ Finset.Icc (0 + 1 : ℤ) (L₁.numLayers : ℤ),
      layerCondEntropy L₁.three_le fourJointPMF (L₁.activeSet {1}) (L₁.condSet {1}) q = 1 := by
    have hIcc : Finset.Icc (0 + 1 : ℤ) (L₁.numLayers : ℤ) = {1, 2} := by rw [hnum]; decide
    rw [hIcc, Finset.sum_pair (by decide), ht1, ht2, zero_add]
  refine ⟨by simp [relayNodes_four_eq], ⟨1, Finset.mem_singleton_self _⟩, hnum, hU_gt, hcomp_le,
    htrunc, hfull, hcond_full, by rw [htrunc, hcond_full]; norm_num⟩

end Erratum4Lemma5

end Papers.arxiv_2209_10017
