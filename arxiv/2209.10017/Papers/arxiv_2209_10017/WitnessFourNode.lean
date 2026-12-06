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

public import Papers.arxiv_2209_10017.Witnesses

/-!
# Four-Node Multi-Layer Witness (`0 -> 1 -> 2 -> 3`)

This module constructs an explicit $4$-node discrete memoryless relay chain ($0 \to 1 \to 2 \to 3$)
where every joint hypothesis of `exists_mem_compositeRateRegion_of_cutSet`, **Theorem 1**
(`exists_layering_mem_layerRateRegion`), and **Corollary 1** (`isAchievableRelayMaxRate_of_cutSet`)
holds at positive communication rate `R = 1 / 2`, while the single-layer partition
`singleLayering 4 hd` fails to contain the compression rate vector `fourRhat`, forcing any
admissible layering from Theorem 1 to have at least `2` layers (`witness_fourNode_twoLayer_joint`).

The definitions and rate-bound lemmas for `fourJointPMF` and `fourRhat` are also reused by
`Papers.arxiv_2209_10017.ErrataInduction` and `Papers.arxiv_2209_10017.ErrataCounterexamples`.

## Main declarations

- `Papers.arxiv_2209_10017.fourWX`, `Papers.arxiv_2209_10017.fourWY`,
  `Papers.arxiv_2209_10017.fourWYhat`, `Papers.arxiv_2209_10017.fourJointPMF`,
  `Papers.arxiv_2209_10017.fourRhat`: the $4$-node relay chain alphabets, factored joint law, and
  rate vector `(3 / 2, 5 / 2)`.
- `Papers.arxiv_2209_10017.fourRhat_mem_compositeRateRegion`,
  `Papers.arxiv_2209_10017.fourRhat_not_mem_singleLayering`,
  `Papers.arxiv_2209_10017.fourRhat_shifted_mem_layerRateRegion`: membership and non-membership
  in the composite, single-layer, and two-layer rate regions.
- `Papers.arxiv_2209_10017.witness_fourNode_twoLayer_joint`: joint multi-layer positive-rate
  witness for Theorem 1 and Corollary 1.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2209_10017

open InformationTheory

section FourNodeChain

/-- Proof that `3 ≤ 4` for the $4$-node chain. -/
abbrev fourHd : 3 ≤ 4 := by omega

/-- Relay set of the $4$-node network equals `{1, 2}`. -/
lemma relayNodes_four_eq : relayNodes 4 = {(1 : Fin 4), 2} := by
  ext i; fin_cases i <;> simp

/-- Input alphabets of the $4$-node relay chain: `Fin 2`, `Fin 4`, `Fin 8`, `Fin 1`. -/
abbrev fourWX (i : Fin 4) : Type :=
  Fin (if i.val = 0 then 2 else if i.val = 1 then 4 else if i.val = 2 then 8 else 1)

/-- Channel output alphabets of the $4$-node relay chain: `Fin 1`, `Fin 2`, `Fin 4`, `Fin 8`. -/
abbrev fourWY (i : Fin 4) : Type :=
  Fin (if i.val = 1 then 2 else if i.val = 2 then 4 else if i.val = 3 then 8 else 1)

/-- Relay compression alphabets of the $4$-node chain: `Fin 2` at node `1`, `Fin 4` at node `2`. -/
abbrev fourWYhat (i : Fin 4) : Type :=
  Fin (if i.val = 1 then 2 else if i.val = 2 then 4 else 1)

/-- `Unique` instance on the destination input alphabet `fourWX (destNode 4 fourHd)`. -/
@[instance_reducible]
def instUniqueFourWXDest : Unique (fourWX (destNode 4 fourHd)) where
  default := 0
  uniq x := by
    apply Fin.ext
    set n : ℕ := x.val
    have hn : n < (if (destNode 4 fourHd).val = 0 then 2
        else if (destNode 4 fourHd).val = 1 then 4
        else if (destNode 4 fourHd).val = 2 then 8 else 1) := x.isLt
    rw [destNode_val 4 fourHd] at hn; norm_num at hn; change n = 0; omega

private lemma fourWY_size_eq (i : relayNodes 4) :
    (if i.1.val = 1 then 2 else if i.1.val = 2 then 4 else if i.1.val = 3 then 8 else 1) =
      (if i.1.val = 1 then 2 else if i.1.val = 2 then 4 else 1) := by
  have hr := mem_relayNodes_iff.mp i.2
  have hv : i.1.val = 1 ∨ i.1.val = 2 := by omega
  rcases hv with h | h <;> simp [h]

/-- Uniform source input distribution on `fourWX (sourceNode 4 fourHd)`. -/
def fourPX1 : PMF (fourWX (sourceNode 4 fourHd)) := PMF.uniformFintype _

/-- Uniform relay input distributions on `fourWX i.1` for `i : relayNodes 4`. -/
def fourPX : ∀ i : relayNodes 4, PMF (fourWX i.1) := fun _ ↦ PMF.uniformFintype _

/-- Lossless relay compression channel $\hat{Y}_i = Y_i$ on `relayNodes 4`. -/
def fourPYhat : ∀ i : relayNodes 4, DiscreteChannel (fourWX i.1 × fourWY i.1) (fourWYhat i.1) :=
  fun i xy ↦ PMF.pure (Fin.cast (fourWY_size_eq i) xy.2)

/-- Deterministic noise-free chain channel $0 \to 1 \to 2 \to 3$. -/
def fourChannelW : DiscreteChannel (∀ i : Fin 4, fourWX i) (∀ i : Fin 4, fourWY i) :=
  fun x ↦ PMF.pure fun i ↦
    if h1 : i.val = 1 then Fin.cast (by simp [h1]) (x 0)
    else if h2 : i.val = 2 then Fin.cast (by simp [h2]) (x 1)
    else if h3 : i.val = 3 then Fin.cast (by simp [h3]) (x 2)
    else 0

/-- Factored joint distribution of the $4$-node relay chain. -/
def fourJointPMF :
    PMF ((∀ i : Fin 4, fourWX i) × (∀ i : Fin 4, fourWY i) ×
      (∀ i : relayNodes 4, fourWYhat i.1)) :=
  let _ := instUniqueFourWXDest
  cfJointPMF fourHd fourPX1 fourPX fourPYhat fourChannelW

/-- Definitional unfolding of `fourJointPMF`. -/
lemma fourJointPMF_def :
    fourJointPMF =
      let _ := instUniqueFourWXDest
      cfJointPMF fourHd fourPX1 fourPX fourPYhat fourChannelW := by rfl

/-- First relay node `1` in `relayNodes 4`. -/
abbrev fourR1 : relayNodes 4 := ⟨1, by simp [mem_relayNodes_iff]⟩

/-- Second relay node `2` in `relayNodes 4`. -/
abbrev fourR2 : relayNodes 4 := ⟨2, by simp [mem_relayNodes_iff]⟩

/-- Compression rate vector `(3 / 2, 5 / 2)` on `relayNodes 4`. -/
def fourRhat : relayNodes 4 → ℝ := fun i ↦ if i.1.val = 1 then 3 / 2 else 5 / 2

/-- Definitional unfolding of `fourRhat`. -/
lemma fourRhat_def (i : relayNodes 4) :
    fourRhat i = if i.1.val = 1 then 3 / 2 else 5 / 2 := by rfl

private lemma four_relay_cases (i : relayNodes 4) : i = fourR1 ∨ i = fourR2 := by
  have hi : i.1 ∈ ({(1 : Fin 4), 2} : Finset (Fin 4)) := relayNodes_four_eq ▸ i.2
  rcases Finset.mem_insert.mp hi with h1 | h2
  · exact Or.inl (Subtype.ext h1)
  · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h2))

private lemma four_relaySub_cases {S : Finset (Fin 4)} (hS : S ⊆ relayNodes 4)
    (hSne : S.Nonempty) : S = {1} ∨ S = {2} ∨ S = relayNodes 4 := by
  obtain ⟨a, ha⟩ := hSne
  have ha12 : a = 1 ∨ a = 2 := by
    have := relayNodes_four_eq ▸ hS ha
    exact (Finset.mem_insert.mp this).imp id Finset.mem_singleton.mp
  by_cases h1 : (1 : Fin 4) ∈ S <;> by_cases h2 : (2 : Fin 4) ∈ S
  · refine Or.inr (Or.inr (Finset.Subset.antisymm hS ?_))
    rw [relayNodes_four_eq]
    exact Finset.insert_subset_iff.mpr ⟨h1, Finset.singleton_subset_iff.mpr h2⟩
  · refine Or.inl (Finset.Subset.antisymm (fun x hx ↦ ?_) (Finset.singleton_subset_iff.mpr h1))
    rcases Finset.mem_insert.mp (relayNodes_four_eq ▸ hS hx) with rfl | hx2
    · exact Finset.mem_singleton_self _
    · exact False.elim (h2 ((Finset.mem_singleton.mp hx2) ▸ hx))
  · refine Or.inr (Or.inl (Finset.Subset.antisymm (fun x hx ↦ ?_)
      (Finset.singleton_subset_iff.mpr h2)))
    rcases Finset.mem_insert.mp (relayNodes_four_eq ▸ hS hx) with rfl | hx2
    · exact False.elim (h1 hx)
    · exact hx2
  · rcases ha12 with rfl | rfl <;> contradiction

/-- Support identities for `fourJointPMF`: deterministic chain outputs and relay compressions. -/
lemma fourJointPMF_support_eq :
    ∀ ω, fourJointPMF ω ≠ 0 →
      (ω.2.1 1).val = (ω.1 0).val ∧ (ω.2.1 2).val = (ω.1 1).val ∧
      (ω.2.1 3).val = (ω.1 2).val ∧ (ω.2.2 fourR1).val = (ω.1 0).val ∧
      (ω.2.2 fourR2).val = (ω.1 1).val := by
  let _ := instUniqueFourWXDest
  rintro ⟨x, y, yhat⟩ hne
  change cfJointPMF fourHd fourPX1 fourPX fourPYhat fourChannelW (x, y, yhat) ≠ 0 at hne
  rw [cfJointPMF_apply] at hne
  have hW : fourChannelW x y ≠ 0 := fun h0 ↦ hne (by rw [h0, mul_zero, zero_mul])
  have hy : y = fun i ↦
      if h1 : i.val = 1 then Fin.cast (by simp [h1]) (x 0)
      else if h2 : i.val = 2 then Fin.cast (by simp [h2]) (x 1)
      else if h3 : i.val = 3 then Fin.cast (by simp [h3]) (x 2)
      else 0 := by
    by_contra h'; exact hW (PMF.pure_apply_of_ne _ _ h')
  have hpY : ∀ i : relayNodes 4,
      fourPYhat i (x i.1, y i.1) (yhat i) ≠ 0 := fun i hi0 ↦ hne (by
    have hprod : (∏ j : relayNodes 4, fourPYhat j (x j.1, y j.1) (yhat j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hi0
    rw [hprod, mul_zero])
  have hyh1 : yhat fourR1 = Fin.cast (fourWY_size_eq fourR1) (y 1) := by
    by_contra h'; exact hpY fourR1 (PMF.pure_apply_of_ne _ _ h')
  have hyh2 : yhat fourR2 = Fin.cast (fourWY_size_eq fourR2) (y 2) := by
    by_contra h'; exact hpY fourR2 (PMF.pure_apply_of_ne _ _ h')
  have hy1v : (y 1).val = (x 0).val := by
    have h1 := congrArg (fun f ↦ (f 1).val) hy; simpa using h1
  have hy2v : (y 2).val = (x 1).val := by
    have h2 := congrArg (fun f ↦ (f 2).val) hy; simpa using h2
  have hy3v : (y 3).val = (x 2).val := by
    have h3 := congrArg (fun f ↦ (f 3).val) hy; simpa using h3
  have hyh1v : (yhat fourR1).val = (x 0).val := by
    have hv := congrArg Fin.val hyh1; rw [Fin.val_cast] at hv; exact hv.trans hy1v
  have hyh2v : (yhat fourR2).val = (x 1).val := by
    have hv := congrArg Fin.val hyh2; rw [Fin.val_cast] at hv; exact hv.trans hy2v
  exact ⟨hy1v, hy2v, hy3v, hyh1v, hyh2v⟩

private lemma condEntropy_drop_left_fst {Ω α₁ α₂ β : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β] [Subsingleton α₁]
    (Q : PMF Ω) (U₁ : Ω → α₁) (U₂ : Ω → α₂) (V : Ω → β) :
    condEntropyRVBits Q (fun ω ↦ (U₁ ω, U₂ ω)) V = condEntropyRVBits Q U₂ V := by
  obtain ⟨ω₀, _⟩ := Q.support_nonempty
  let _ : Unique α₁ := ⟨⟨U₁ ω₀⟩, fun _ ↦ Subsingleton.elim _ _⟩
  let e : α₁ × α₂ ≃ α₂ :=
    { toFun := Prod.snd, invFun := fun b ↦ (default, b)
      left_inv := fun p ↦ Prod.ext (Subsingleton.elim _ _) rfl, right_inv := fun _ ↦ rfl }
  exact condEntropyRVBits_equiv_left Q e _ U₂ (fun _ ↦ rfl) V

private lemma condEntropy_drop_left_snd {Ω α₁ α₂ β : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β] [Subsingleton α₂]
    (Q : PMF Ω) (U₁ : Ω → α₁) (U₂ : Ω → α₂) (V : Ω → β) :
    condEntropyRVBits Q (fun ω ↦ (U₁ ω, U₂ ω)) V = condEntropyRVBits Q U₁ V := by
  obtain ⟨ω₀, _⟩ := Q.support_nonempty
  let _ : Unique α₂ := ⟨⟨U₂ ω₀⟩, fun _ ↦ Subsingleton.elim _ _⟩
  let e : α₁ × α₂ ≃ α₁ :=
    { toFun := Prod.fst, invFun := fun a ↦ (a, default)
      left_inv := fun p ↦ Prod.ext rfl (Subsingleton.elim _ _), right_inv := fun _ ↦ rfl }
  exact condEntropyRVBits_equiv_left Q e _ U₁ (fun _ ↦ rfl) V

private lemma subsingleton_xSub_empty {d : ℕ} {X : Fin d → Type*} {S : Finset (Fin d)}
    (hS : S = ∅) : Subsingleton (∀ i : ↥S, X i.1) :=
  ⟨fun _ _ ↦ funext fun i ↦ False.elim (by rw [hS] at i; exact Finset.notMem_empty _ i.2)⟩

private lemma subsingleton_yhatSub_empty {d : ℕ} {Yhat : Fin d → Type*} {S : Finset (Fin d)}
    (hS : S = ∅) : Subsingleton (∀ i : {i : relayNodes d // i.1 ∈ S}, Yhat i.1.1) :=
  ⟨fun _ _ ↦ funext fun i ↦ False.elim (by rw [hS] at i; exact Finset.notMem_empty _ i.2)⟩

private lemma four_disj12 : Disjoint ({(1 : Fin 4)} : Finset (Fin 4)) {2} := by decide
private lemma four_union12 : relayNodes 4 = {(1 : Fin 4)} ∪ {2} := by
  rw [relayNodes_four_eq]; decide

private lemma entropy_x0_eq_one : entropyRVBits fourJointPMF (fun ω ↦ ω.1 0) = 1 := by
  let _ := instUniqueFourWXDest
  have h0 : sourceNode 4 fourHd = (0 : Fin 4) := by ext; simp [sourceNode_val]
  let e0 : fourWX (sourceNode 4 fourHd) ≃ fourWX 0 :=
    { toFun := fun x ↦ Fin.cast (by rw [h0]) x, invFun := fun x ↦ Fin.cast (by rw [h0]) x
      left_inv := fun _ ↦ Fin.ext rfl, right_inv := fun _ ↦ Fin.ext rfl }
  have he := entropyRVBits_equiv fourJointPMF e0 (fun ω ↦ ω.1 (sourceNode 4 fourHd))
    (fun ω ↦ ω.1 0) (fun ω ↦ Fin.ext (congrArg (fun j : Fin 4 ↦ (ω.1 j).val) h0))
  have hs := entropyRVBits_cf_source_uniform fourHd fourPX fourPYhat fourChannelW
  have hcard : Fintype.card (fourWX (sourceNode 4 fourHd)) = 2 := by rw [h0]; norm_num
  rw [hcard, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)] at hs
  exact he.symm.trans hs

private lemma entropy_x1_eq_two : entropyRVBits fourJointPMF (fun ω ↦ ω.1 1) = 2 := by
  let _ := instUniqueFourWXDest
  have h1 := entropyRVBits_cf_relay_uniform fourHd fourPX1 fourPX fourPYhat fourChannelW fourR1 rfl
  have hc : Fintype.card (fourWX 1) = 4 := by norm_num
  rw [hc] at h1
  have hlog : Real.logb 2 ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]; ring
  exact h1.trans hlog

private lemma entropy_x2_eq_three : entropyRVBits fourJointPMF (fun ω ↦ ω.1 2) = 3 := by
  let _ := instUniqueFourWXDest
  have h2 := entropyRVBits_cf_relay_uniform fourHd fourPX1 fourPX fourPYhat fourChannelW fourR2 rfl
  have hc : Fintype.card (fourWX 2) = 8 := by norm_num
  rw [hc] at h2
  have hlog : Real.logb 2 ((8 : ℕ) : ℝ) = 3 := by
    rw [show ((8 : ℕ) : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]; ring
  exact h2.trans hlog

private lemma condEntropy_x0_given_x1 :
    condEntropyRVBits fourJointPMF (fun ω ↦ ω.1 0) (fun ω ↦ ω.1 1) = 1 := by
  let _ := instUniqueFourWXDest
  have h := condEntropyRVBits_xCoord_of_ne fourHd fourPX1 fourPX fourPYhat fourChannelW
    (a := 0) (b := 1) (by decide)
  exact h.trans entropy_x0_eq_one

private lemma condEntropy_x1_given_x2 :
    condEntropyRVBits fourJointPMF (fun ω ↦ ω.1 1) (fun ω ↦ ω.1 2) = 2 := by
  let _ := instUniqueFourWXDest
  have h := condEntropyRVBits_xCoord_of_ne fourHd fourPX1 fourPX fourPYhat fourChannelW
    (a := 1) (b := 2) (by decide)
  exact h.trans entropy_x1_eq_two

private lemma condEntropy_x2_given_x1 :
    condEntropyRVBits fourJointPMF (fun ω ↦ ω.1 2) (fun ω ↦ ω.1 1) = 3 := by
  let _ := instUniqueFourWXDest
  have h := condEntropyRVBits_xCoord_of_ne fourHd fourPX1 fourPX fourPYhat fourChannelW
    (a := 2) (b := 1) (by decide)
  exact h.trans entropy_x2_eq_three

/-- Conditional entropy $H(X_0 \mid X_1, X_2) = 1$ under `fourJointPMF`. -/
lemma condEntropy_x0_given_x12 :
    condEntropyRVBits fourJointPMF (fun ω ↦ ω.1 0) (fun ω ↦ (ω.1 1, ω.1 2)) = 1 := by
  let _ := instUniqueFourWXDest
  have hdisj : Disjoint ({(0 : Fin 4)} : Finset (Fin 4)) {1, 2} := by decide
  have hind :=
    condEntropyRVBits_xSubRV_of_disjoint fourHd fourPX1 fourPX fourPYhat fourChannelW hdisj
  have hL : condEntropyRVBits fourJointPMF (xSubRV {0}) (xSubRV {1, 2}) =
      condEntropyRVBits fourJointPMF (fun ω ↦ ω.1 0) (fun ω ↦ (ω.1 1, ω.1 2)) := by
    let eR := (piFinsetCongr (α := fourWX) (by decide : ({(1 : Fin 4), 2} : Finset (Fin 4)) =
      {1} ∪ {2})).trans ((piFinsetUnionEquiv four_disj12).trans
        ((piFinsetSingletonEquiv 1).prodCongr (piFinsetSingletonEquiv 2)))
    have hL1 := condEntropyRVBits_equiv_left fourJointPMF (piFinsetSingletonEquiv 0)
      (xSubRV {0}) (fun ω ↦ ω.1 0) (fun _ ↦ by simp [piFinsetSingletonEquiv_apply])
      (xSubRV {1, 2})
    have hR1 := condEntropyRVBits_equiv_right fourJointPMF eR (fun ω ↦ ω.1 0)
      (xSubRV {1, 2}) (fun ω ↦ (ω.1 1, ω.1 2)) fun ω ↦ Prod.ext
        (by
          simp only [eR, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
            piFinsetSingletonEquiv_apply, piFinsetUnionEquiv_apply_fst, piFinsetCongr_apply,
            xSubRV_apply])
        (by
          simp only [eR, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
            piFinsetSingletonEquiv_apply, piFinsetUnionEquiv_apply_snd, piFinsetCongr_apply,
            xSubRV_apply])
    exact hL1.trans hR1
  have hE : entropyRVBits fourJointPMF (xSubRV {0}) = 1 := by
    rw [entropyRVBits_equiv _ (piFinsetSingletonEquiv 0) (xSubRV {0}) (fun ω ↦ ω.1 0)
      (fun _ ↦ by simp [piFinsetSingletonEquiv_apply])]
    exact entropy_x0_eq_one
  change condEntropyRVBits fourJointPMF (xSubRV {0}) (xSubRV {1, 2}) =
    entropyRVBits fourJointPMF (xSubRV {0}) at hind
  linarith

private lemma condEntropy_yhat1_given_x1 :
    condEntropyRVBits fourJointPMF (fun ω ↦ ω.2.2 fourR1) (fun ω ↦ ω.1 1) = 1 := by
  let e : fourWYhat fourR1.1 ≃ fourWX 0 :=
    { toFun := fun z ↦ Fin.cast (by simp) z, invFun := fun z ↦ Fin.cast (by simp) z
      left_inv := fun _ ↦ Fin.ext rfl, right_inv := fun _ ↦ Fin.ext rfl }
  have heq := condEntropyRVBits_eq_of_support_left_equiv fourJointPMF e
    (fun ω ↦ ω.2.2 fourR1) (fun ω ↦ ω.1 0) (fun ω ↦ ω.1 1) fun ω hω ↦ Fin.ext (by
      dsimp only [e, Equiv.coe_fn_mk]; rw [Fin.val_cast]
      exact (fourJointPMF_support_eq ω hω).2.2.2.1)
  exact heq.trans condEntropy_x0_given_x1

private lemma condEntropy_yhat2_given_x2 :
    condEntropyRVBits fourJointPMF (fun ω ↦ ω.2.2 fourR2) (fun ω ↦ ω.1 2) = 2 := by
  let e : fourWYhat fourR2.1 ≃ fourWX 1 :=
    { toFun := fun z ↦ Fin.cast (by simp) z, invFun := fun z ↦ Fin.cast (by simp) z
      left_inv := fun _ ↦ Fin.ext rfl, right_inv := fun _ ↦ Fin.ext rfl }
  have heq := condEntropyRVBits_eq_of_support_left_equiv fourJointPMF e
    (fun ω ↦ ω.2.2 fourR2) (fun ω ↦ ω.1 1) (fun ω ↦ ω.1 2) fun ω hω ↦ Fin.ext (by
      dsimp only [e, Equiv.coe_fn_mk]; rw [Fin.val_cast]
      exact (fourJointPMF_support_eq ω hω).2.2.2.2)
  exact heq.trans condEntropy_x1_given_x2

/-- Conditional mutual information $I(\hat{Y}_1; Y_1 \mid X_1) = 1$ for relay `1`. -/
lemma fourJointPMF_relayCondMI_one : relayCondMI fourJointPMF fourR1 = 1 := by
  rw [relayCondMI_def, condMutualInfoRVBits_eq_cond_sub]
  have h1 : condEntropyRVBits fourJointPMF (fun ω ↦ ω.2.2 fourR1) (fun ω ↦ ω.1 1) = 1 :=
    condEntropy_yhat1_given_x1
  have h2 : condEntropyRVBits fourJointPMF (fun ω ↦ ω.2.2 fourR1)
      (fun ω ↦ (ω.2.1 1, ω.1 1)) = 0 := by
    let g : fourWY 1 × fourWX 1 → fourWYhat 1 := fun t ↦ Fin.cast (by simp) t.1
    refine condEntropyRVBits_eq_zero_of_support_eq fourJointPMF _ _ g fun ω hω ↦ Fin.ext ?_
    dsimp only [g]; rw [Fin.val_cast]
    have h := fourJointPMF_support_eq ω hω
    exact h.2.2.2.1.trans h.1.symm
  linarith

/-- Conditional mutual information $I(\hat{Y}_2; Y_2 \mid X_2) = 2$ for relay `2`. -/
lemma fourJointPMF_relayCondMI_two : relayCondMI fourJointPMF fourR2 = 2 := by
  rw [relayCondMI_def, condMutualInfoRVBits_eq_cond_sub]
  have h1 : condEntropyRVBits fourJointPMF (fun ω ↦ ω.2.2 fourR2) (fun ω ↦ ω.1 2) = 2 :=
    condEntropy_yhat2_given_x2
  have h2 : condEntropyRVBits fourJointPMF (fun ω ↦ ω.2.2 fourR2)
      (fun ω ↦ (ω.2.1 2, ω.1 2)) = 0 := by
    let g : fourWY 2 × fourWX 2 → fourWYhat 2 := fun t ↦ Fin.cast (by simp) t.1
    refine condEntropyRVBits_eq_zero_of_support_eq fourJointPMF _ _ g fun ω hω ↦ Fin.ext ?_
    dsimp only [g]; rw [Fin.val_cast]
    have h := fourJointPMF_support_eq ω hω
    exact h.2.2.2.2.trans h.2.1.symm
  linarith

/-- Node joint entropy $H(X_1, \hat{Y}_1) = 3$. -/
lemma fourJointPMF_nodeJointEntropy_one : nodeJointEntropyBits fourJointPMF fourR1 = 3 := by
  rw [nodeJointEntropyBits_def, entropyRVBits_prod_eq_left]
  have h1 : entropyRVBits fourJointPMF (fun ω ↦ ω.1 1) = 2 := entropy_x1_eq_two
  have h2 : condEntropyRVBits fourJointPMF (fun ω ↦ ω.2.2 fourR1) (fun ω ↦ ω.1 1) = 1 :=
    condEntropy_yhat1_given_x1
  linarith

/-- Node joint entropy $H(X_2, \hat{Y}_2) = 5$. -/
lemma fourJointPMF_nodeJointEntropy_two : nodeJointEntropyBits fourJointPMF fourR2 = 5 := by
  rw [nodeJointEntropyBits_def, entropyRVBits_prod_eq_left]
  have h1 : entropyRVBits fourJointPMF (fun ω ↦ ω.1 2) = 3 := entropy_x2_eq_three
  have h2 : condEntropyRVBits fourJointPMF (fun ω ↦ ω.2.2 fourR2) (fun ω ↦ ω.1 2) = 2 :=
    condEntropy_yhat2_given_x2
  linarith

private lemma sumNodeJoint_four_one : sumNodeJointEntropyBits fourJointPMF {1} = 3 := by
  rw [sumNodeJointEntropyBits_def]
  have hsum : (∑ i : relayNodes 4, if i.1 ∈ ({1} : Finset (Fin 4))
      then nodeJointEntropyBits fourJointPMF i else 0) = nodeJointEntropyBits fourJointPMF fourR1 :=
    Finset.sum_eq_single fourR1 (fun j _ hj ↦ by
      have hj2 := (four_relay_cases j).resolve_left hj; subst hj2; simp)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))
  rw [hsum, fourJointPMF_nodeJointEntropy_one]

private lemma sumNodeJoint_four_two : sumNodeJointEntropyBits fourJointPMF {2} = 5 := by
  rw [sumNodeJointEntropyBits_def]
  have hsum : (∑ i : relayNodes 4, if i.1 ∈ ({2} : Finset (Fin 4))
      then nodeJointEntropyBits fourJointPMF i else 0) = nodeJointEntropyBits fourJointPMF fourR2 :=
    Finset.sum_eq_single fourR2 (fun j _ hj ↦ by
      have hj1 := (four_relay_cases j).resolve_right hj; subst hj1; simp)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))
  rw [hsum, fourJointPMF_nodeJointEntropy_two]

private lemma sumNodeJoint_four_full : sumNodeJointEntropyBits fourJointPMF (relayNodes 4) = 8 := by
  rw [four_union12, sumNodeJointEntropyBits_union_of_disjoint fourJointPMF four_disj12,
    sumNodeJoint_four_one, sumNodeJoint_four_two]; norm_num

private lemma rateSum_four_one : rateSum fourRhat {1} = 3 / 2 := by
  rw [rateSum_singleton fourRhat fourR1.2]; simp [fourRhat]

private lemma rateSum_four_two : rateSum fourRhat {2} = 5 / 2 := by
  rw [rateSum_singleton fourRhat fourR2.2]; simp [fourRhat]

private lemma rateSum_four_full : rateSum fourRhat (relayNodes 4) = 4 := by
  rw [four_union12, rateSum_union_of_disjoint fourRhat four_disj12,
    rateSum_four_one, rateSum_four_two]; norm_num

private noncomputable def fourEXFull : (∀ i : ↥(relayNodes 4), fourWX i.1) ≃ fourWX 1 × fourWX 2 :=
  (piFinsetCongr (α := fourWX) four_union12).trans
    ((piFinsetUnionEquiv four_disj12).trans
      ((piFinsetSingletonEquiv 1).prodCongr (piFinsetSingletonEquiv 2)))

private noncomputable def fourEYhFull :
    (∀ i : {i : relayNodes 4 // i.1 ∈ relayNodes 4}, fourWYhat i.1.1) ≃
      fourWYhat 1 × fourWYhat 2 :=
  (yhatSubCongr (Yhat := fourWYhat) four_union12).trans
    ((yhatSubUnionEquiv four_disj12).trans
      ((yhatSubSingletonEquiv fourR1.2).prodCongr (yhatSubSingletonEquiv fourR2.2)))

private lemma fourEXFull_apply (f : ∀ i : ↥(relayNodes 4), fourWX i.1) :
    fourEXFull f = (f ⟨1, fourR1.2⟩, f ⟨2, fourR2.2⟩) :=
  Prod.ext
    (by
      simp only [fourEXFull, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
        piFinsetSingletonEquiv_apply, piFinsetUnionEquiv_apply_fst, piFinsetCongr_apply])
    (by
      simp only [fourEXFull, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
        piFinsetSingletonEquiv_apply, piFinsetUnionEquiv_apply_snd, piFinsetCongr_apply])

private lemma fourEYhFull_apply
    (f : ∀ i : {i : relayNodes 4 // i.1 ∈ relayNodes 4}, fourWYhat i.1.1) :
    fourEYhFull f = (f ⟨fourR1, fourR1.2⟩, f ⟨fourR2, fourR2.2⟩) :=
  Prod.ext
    (by
      simp only [fourEYhFull, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
        yhatSubSingletonEquiv_apply, yhatSubUnionEquiv_apply_fst, yhatSubCongr_apply])
    (by
      simp only [fourEYhFull, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
        yhatSubSingletonEquiv_apply, yhatSubUnionEquiv_apply_snd, yhatSubCongr_apply])

private lemma four_condEntropy_x12_given_empty_y3 :
    condEntropyRVBits fourJointPMF (xSubRV (relayNodes 4))
      (fun ω ↦ ((yhatSubRV (relayNodes 4 \ relayNodes 4) ω, yDestRV fourHd ω),
        xSubRV (relayNodes 4 \ relayNodes 4) ω)) = 2 := by
  let _ := subsingleton_xSub_empty (X := fourWX) (Finset.sdiff_self (relayNodes 4))
  let _ := subsingleton_yhatSub_empty (Yhat := fourWYhat) (Finset.sdiff_self (relayNodes 4))
  rw [condEntropyRVBits_equiv_left _ fourEXFull (xSubRV (relayNodes 4))
      (fun ω ↦ (ω.1 1, ω.1 2))
      (fun ω ↦ Prod.ext (by simp [fourEXFull_apply, xSubRV_apply])
        (by simp [fourEXFull_apply, xSubRV_apply])),
    condEntropyRVBits_prod_left]
  have hz2 : condEntropyRVBits fourJointPMF (fun ω ↦ ω.1 2)
      (fun ω ↦ ((yhatSubRV (relayNodes 4 \ relayNodes 4) ω, yDestRV fourHd ω),
        xSubRV (relayNodes 4 \ relayNodes 4) ω)) = 0 := by
    let g : ((∀ i : {i : relayNodes 4 // i.1 ∈ relayNodes 4 \ relayNodes 4}, fourWYhat i.1.1) ×
            fourWY (destNode 4 fourHd)) ×
          (∀ i : ↥(relayNodes 4 \ relayNodes 4), fourWX i.1) → fourWX 2 :=
      fun t ↦ Fin.cast (by rw [destNode_val 4 fourHd]; norm_num) t.1.2
    refine condEntropyRVBits_eq_zero_of_support_eq fourJointPMF _ _ g fun ω hω ↦ Fin.ext ?_
    dsimp only [g]; rw [Fin.val_cast, yDestRV_apply]
    have hdv : (ω.2.1 (destNode 4 fourHd)).val = (ω.2.1 3).val :=
      congrArg (fun j : Fin 4 ↦ (ω.2.1 j).val) (by ext; simp [destNode_val])
    exact (fourJointPMF_support_eq ω hω).2.2.1.symm.trans hdv.symm
  have hb1 : condEntropyRVBits fourJointPMF (fun ω ↦ ω.1 1)
      (fun ω ↦ (ω.1 2, ((yhatSubRV (relayNodes 4 \ relayNodes 4) ω, yDestRV fourHd ω),
        xSubRV (relayNodes 4 \ relayNodes 4) ω))) = 2 := by
    let g : fourWX 2 ×
          (((∀ i : {i : relayNodes 4 // i.1 ∈ relayNodes 4 \ relayNodes 4}, fourWYhat i.1.1) ×
              fourWY (destNode 4 fourHd)) ×
            (∀ i : ↥(relayNodes 4 \ relayNodes 4), fourWX i.1)) → fourWX 2 := Prod.fst
    let h : fourWX 2 → fourWX 2 ×
          (((∀ i : {i : relayNodes 4 // i.1 ∈ relayNodes 4 \ relayNodes 4}, fourWYhat i.1.1) ×
              fourWY (destNode 4 fourHd)) ×
            (∀ i : ↥(relayNodes 4 \ relayNodes 4), fourWX i.1)) :=
      fun x2 ↦ (x2, ((default, Fin.cast (by rw [destNode_val 4 fourHd]; norm_num) x2), default))
    have hbij := condEntropyRVBits_eq_of_support_bijection fourJointPMF (fun ω ↦ ω.1 1)
      (fun ω ↦ (ω.1 2, ((yhatSubRV (relayNodes 4 \ relayNodes 4) ω, yDestRV fourHd ω),
        xSubRV (relayNodes 4 \ relayNodes 4) ω))) (fun ω ↦ ω.1 2) g h fun ω hω ↦ by
      refine ⟨rfl, Prod.ext rfl (Prod.ext (Prod.ext (Subsingleton.elim _ _) ?_)
        (Subsingleton.elim _ _))⟩
      apply Fin.ext; dsimp only [h]; rw [Fin.val_cast, yDestRV_apply]
      have hdv : (ω.2.1 (destNode 4 fourHd)).val = (ω.2.1 3).val :=
        congrArg (fun j : Fin 4 ↦ (ω.2.1 j).val) (by ext; simp [destNode_val])
      exact (fourJointPMF_support_eq ω hω).2.2.1.symm.trans hdv.symm
    exact hbij.trans condEntropy_x1_given_x2
  linarith

private lemma four_cutSet : ∀ S : Finset (Fin 4), S ⊆ relayNodes 4 → S.Nonempty →
    condMutualInfoRVBits fourJointPMF (yhatSubRV S) (ySubRV S)
        (fun ω ↦ (xSubRV (relayNodes 4) ω, yhatSubRV (relayNodes 4 \ S) ω, yDestRV fourHd ω)) <
      condMutualInfoRVBits fourJointPMF (xSubRV S)
        (fun ω ↦ (yhatSubRV (relayNodes 4 \ S) ω, yDestRV fourHd ω))
        (xSubRV (relayNodes 4 \ S)) := by
  intro S hS hSne
  rcases four_relaySub_cases hS hSne with rfl | rfl | rfl
  · have hsdiff : relayNodes 4 \ {(1 : Fin 4)} = {2} := by rw [relayNodes_four_eq]; decide
    have hLHS : condMutualInfoRVBits fourJointPMF (yhatSubRV {1}) (ySubRV {1})
        (fun ω ↦ (xSubRV (relayNodes 4) ω, yhatSubRV (relayNodes 4 \ {1}) ω,
          yDestRV fourHd ω)) ≤ 1 := by
      rw [condMutualInfoRVBits_eq_cond_sub]
      have hnn := condEntropyRVBits_nonneg fourJointPMF (yhatSubRV ({1} : Finset (Fin 4)))
        (fun ω ↦ (ySubRV ({1} : Finset (Fin 4)) ω,
          (xSubRV (relayNodes 4) ω, yhatSubRV (relayNodes 4 \ {1}) ω, yDestRV fourHd ω)))
      have hle :=
        (condEntropyRVBits_le_entropyRVBits fourJointPMF (yhatSubRV ({1} : Finset (Fin 4)))
          (fun ω ↦ (xSubRV (relayNodes 4) ω, yhatSubRV (relayNodes 4 \ {1}) ω,
            yDestRV fourHd ω))).trans (entropyRVBits_le_logb_card fourJointPMF (yhatSubRV {1}))
      have hc : Fintype.card
          (∀ i : {i : relayNodes 4 // i.1 ∈ ({1} : Finset (Fin 4))}, fourWYhat i.1.1) = 2 := by
        rw [Fintype.card_congr (yhatSubSingletonEquiv (a := 1) (Yhat := fourWYhat) fourR1.2)]
        norm_num
      rw [hc, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)] at hle; linarith
    have hRHS : condMutualInfoRVBits fourJointPMF (xSubRV {1})
        (fun ω ↦ (yhatSubRV (relayNodes 4 \ {1}) ω, yDestRV fourHd ω))
        (xSubRV (relayNodes 4 \ {1})) = 2 := by
      rw [condMutualInfoRVBits_eq_cond_sub]
      have h1 : condEntropyRVBits fourJointPMF (xSubRV ({1} : Finset (Fin 4)))
          (xSubRV (relayNodes 4 \ {1})) = 2 := by
        let eR := (piFinsetCongr (α := fourWX) hsdiff).trans (piFinsetSingletonEquiv 2)
        have h1L := condEntropyRVBits_equiv_left fourJointPMF (piFinsetSingletonEquiv 1)
          (xSubRV {1}) (fun ω ↦ ω.1 1) (fun _ ↦ by simp [piFinsetSingletonEquiv_apply])
          (xSubRV (relayNodes 4 \ {1}))
        have h1R := condEntropyRVBits_equiv_right fourJointPMF eR (fun ω ↦ ω.1 1)
          (xSubRV (relayNodes 4 \ {1})) (fun ω ↦ ω.1 2)
          (fun ω ↦ by simp [eR, piFinsetSingletonEquiv_apply, xSubRV_apply])
        exact h1L.trans (h1R.trans condEntropy_x1_given_x2)
      have h2 : condEntropyRVBits fourJointPMF (xSubRV ({1} : Finset (Fin 4)))
          (fun ω ↦ ((yhatSubRV (relayNodes 4 \ {1}) ω, yDestRV fourHd ω),
            xSubRV (relayNodes 4 \ {1}) ω)) = 0 := by
        let r2s : {i : relayNodes 4 // i.1 ∈ relayNodes 4 \ {(1 : Fin 4)}} :=
          ⟨fourR2, by rw [hsdiff]; exact Finset.mem_singleton_self _⟩
        let g : ((∀ i : {i : relayNodes 4 // i.1 ∈ relayNodes 4 \ {1}}, fourWYhat i.1.1) ×
              fourWY (destNode 4 fourHd)) ×
              (∀ i : ↥(relayNodes 4 \ {1}), fourWX i.1) →
            (∀ i : ↥({1} : Finset (Fin 4)), fourWX i.1) :=
          fun t i ↦ Fin.cast (by
            have hi : i.1 = 1 := Finset.mem_singleton.mp i.2; simp [r2s, hi]) (t.1.1 r2s)
        refine condEntropyRVBits_eq_zero_of_support_eq fourJointPMF _ _ g fun ω hω ↦ ?_
        funext ⟨i, hi⟩; obtain rfl : i = 1 := Finset.mem_singleton.mp hi
        apply Fin.ext; rw [xSubRV_apply]; dsimp only [g]; rw [Fin.val_cast, yhatSubRV_apply]
        exact (fourJointPMF_support_eq ω hω).2.2.2.2.symm
      linarith
    linarith
  · have hsdiff : relayNodes 4 \ {(2 : Fin 4)} = {1} := by rw [relayNodes_four_eq]; decide
    have hLHS : condMutualInfoRVBits fourJointPMF (yhatSubRV {2}) (ySubRV {2})
        (fun ω ↦ (xSubRV (relayNodes 4) ω, yhatSubRV (relayNodes 4 \ {2}) ω,
          yDestRV fourHd ω)) ≤ 2 := by
      rw [condMutualInfoRVBits_eq_cond_sub]
      have hnn := condEntropyRVBits_nonneg fourJointPMF (yhatSubRV ({2} : Finset (Fin 4)))
        (fun ω ↦ (ySubRV ({2} : Finset (Fin 4)) ω,
          (xSubRV (relayNodes 4) ω, yhatSubRV (relayNodes 4 \ {2}) ω, yDestRV fourHd ω)))
      have hle :=
        (condEntropyRVBits_le_entropyRVBits fourJointPMF (yhatSubRV ({2} : Finset (Fin 4)))
          (fun ω ↦ (xSubRV (relayNodes 4) ω, yhatSubRV (relayNodes 4 \ {2}) ω,
            yDestRV fourHd ω))).trans (entropyRVBits_le_logb_card fourJointPMF (yhatSubRV {2}))
      have hc : Fintype.card
          (∀ i : {i : relayNodes 4 // i.1 ∈ ({2} : Finset (Fin 4))}, fourWYhat i.1.1) = 4 := by
        rw [Fintype.card_congr (yhatSubSingletonEquiv (a := 2) (Yhat := fourWYhat) fourR2.2)]
        norm_num
      have hlog4 : Real.logb 2 ((4 : ℕ) : ℝ) = 2 := by
        rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]; ring
      rw [hc] at hle; linarith
    have hRHS : condMutualInfoRVBits fourJointPMF (xSubRV {2})
        (fun ω ↦ (yhatSubRV (relayNodes 4 \ {2}) ω, yDestRV fourHd ω))
        (xSubRV (relayNodes 4 \ {2})) = 3 := by
      rw [condMutualInfoRVBits_eq_cond_sub]
      have h1 : condEntropyRVBits fourJointPMF (xSubRV ({2} : Finset (Fin 4)))
          (xSubRV (relayNodes 4 \ {2})) = 3 := by
        let eR := (piFinsetCongr (α := fourWX) hsdiff).trans (piFinsetSingletonEquiv 1)
        have h1L := condEntropyRVBits_equiv_left fourJointPMF (piFinsetSingletonEquiv 2)
          (xSubRV {2}) (fun ω ↦ ω.1 2) (fun _ ↦ by simp [piFinsetSingletonEquiv_apply])
          (xSubRV (relayNodes 4 \ {2}))
        have h1R := condEntropyRVBits_equiv_right fourJointPMF eR (fun ω ↦ ω.1 2)
          (xSubRV (relayNodes 4 \ {2})) (fun ω ↦ ω.1 1)
          (fun ω ↦ by simp [eR, piFinsetSingletonEquiv_apply, xSubRV_apply])
        exact h1L.trans (h1R.trans condEntropy_x2_given_x1)
      have h2 : condEntropyRVBits fourJointPMF (xSubRV ({2} : Finset (Fin 4)))
          (fun ω ↦ ((yhatSubRV (relayNodes 4 \ {2}) ω, yDestRV fourHd ω),
            xSubRV (relayNodes 4 \ {2}) ω)) = 0 := by
        let g : ((∀ i : {i : relayNodes 4 // i.1 ∈ relayNodes 4 \ {2}}, fourWYhat i.1.1) ×
              fourWY (destNode 4 fourHd)) ×
              (∀ i : ↥(relayNodes 4 \ {2}), fourWX i.1) →
            (∀ i : ↥({2} : Finset (Fin 4)), fourWX i.1) :=
          fun t i ↦ Fin.cast (by
            have hi : i.1 = 2 := Finset.mem_singleton.mp i.2
            rw [hi, destNode_val 4 fourHd]; norm_num) t.1.2
        refine condEntropyRVBits_eq_zero_of_support_eq fourJointPMF _ _ g fun ω hω ↦ ?_
        funext ⟨i, hi⟩; obtain rfl : i = 2 := Finset.mem_singleton.mp hi
        apply Fin.ext; rw [xSubRV_apply]; dsimp only [g]; rw [Fin.val_cast, yDestRV_apply]
        have hdv : (ω.2.1 (destNode 4 fourHd)).val = (ω.2.1 3).val :=
          congrArg (fun j : Fin 4 ↦ (ω.2.1 j).val) (by ext; simp [destNode_val])
        exact (fourJointPMF_support_eq ω hω).2.2.1.symm.trans hdv.symm
      linarith
    linarith
  · let _ := subsingleton_xSub_empty (X := fourWX) (Finset.sdiff_self (relayNodes 4))
    let _ := subsingleton_yhatSub_empty (Yhat := fourWYhat) (Finset.sdiff_self (relayNodes 4))
    have hLHS : condMutualInfoRVBits fourJointPMF (yhatSubRV (relayNodes 4)) (ySubRV (relayNodes 4))
        (fun ω ↦ (xSubRV (relayNodes 4) ω, yhatSubRV (relayNodes 4 \ relayNodes 4) ω,
          yDestRV fourHd ω)) ≤ 1 := by
      rw [condMutualInfoRVBits_eq_cond_sub]
      have hnn := condEntropyRVBits_nonneg fourJointPMF (yhatSubRV (relayNodes 4))
        (fun ω ↦ (ySubRV (relayNodes 4) ω,
          (xSubRV (relayNodes 4) ω, yhatSubRV (relayNodes 4 \ relayNodes 4) ω, yDestRV fourHd ω)))
      have he1 := condEntropyRVBits_equiv_left fourJointPMF fourEYhFull (yhatSubRV (relayNodes 4))
        (fun ω ↦ (ω.2.2 fourR1, ω.2.2 fourR2))
        (fun ω ↦ Prod.ext (by simp [fourEYhFull_apply, yhatSubRV_apply])
          (by simp [fourEYhFull_apply, yhatSubRV_apply]))
        (fun ω ↦ (xSubRV (relayNodes 4) ω, yhatSubRV (relayNodes 4 \ relayNodes 4) ω,
          yDestRV fourHd ω))
      rw [he1, condEntropyRVBits_prod_left]
      have hz : condEntropyRVBits fourJointPMF (fun ω ↦ ω.2.2 fourR2)
          (fun ω ↦ (xSubRV (relayNodes 4) ω, yhatSubRV (relayNodes 4 \ relayNodes 4) ω,
            yDestRV fourHd ω)) = 0 := by
        let g : (∀ i : ↥(relayNodes 4), fourWX i.1) ×
              (∀ i : {i : relayNodes 4 // i.1 ∈ relayNodes 4 \ relayNodes 4}, fourWYhat i.1.1) ×
              fourWY (destNode 4 fourHd) → fourWYhat 2 :=
          fun t ↦ Fin.cast (by simp) (t.1 ⟨1, fourR1.2⟩)
        refine condEntropyRVBits_eq_zero_of_support_eq fourJointPMF _ _ g fun ω hω ↦ Fin.ext ?_
        dsimp only [g]; rw [Fin.val_cast, xSubRV_apply]
        exact (fourJointPMF_support_eq ω hω).2.2.2.2
      have hle := (condEntropyRVBits_le_entropyRVBits fourJointPMF (fun ω ↦ ω.2.2 fourR1)
        (fun ω ↦ (ω.2.2 fourR2, (xSubRV (relayNodes 4) ω,
          yhatSubRV (relayNodes 4 \ relayNodes 4) ω, yDestRV fourHd ω)))).trans
        (entropyRVBits_le_logb_card fourJointPMF (fun ω ↦ ω.2.2 fourR1))
      have hc : Fintype.card (fourWYhat 1) = 2 := by norm_num
      rw [hc, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)] at hle; linarith
    have hRHS : condMutualInfoRVBits fourJointPMF (xSubRV (relayNodes 4))
        (fun ω ↦ (yhatSubRV (relayNodes 4 \ relayNodes 4) ω, yDestRV fourHd ω))
        (xSubRV (relayNodes 4 \ relayNodes 4)) = 3 := by
      rw [condMutualInfoRVBits_eq_cond_sub, condEntropyRVBits_of_subsingleton_right]
      have heX : entropyRVBits fourJointPMF (xSubRV (relayNodes 4)) = 5 := by
        rw [entropyRVBits_equiv _ fourEXFull (xSubRV (relayNodes 4)) (fun ω ↦ (ω.1 1, ω.1 2))
          (fun ω ↦ Prod.ext (by simp [fourEXFull_apply, xSubRV_apply])
            (by simp [fourEXFull_apply, xSubRV_apply])),
          entropyRVBits_prod_eq_left, entropy_x1_eq_two, condEntropy_x2_given_x1]
        norm_num
      rw [heX, four_condEntropy_x12_given_empty_y3]; norm_num
    linarith

private lemma fourJointPMF_compositeRateBound_one :
    compositeRateBound fourHd fourJointPMF {1} = 2 := by
  rw [compositeRateBound_def, sumNodeJoint_four_one]
  have hsdiff : relayNodes 4 \ {(1 : Fin 4)} = {2} := by rw [relayNodes_four_eq]; decide
  have hL : condEntropyRVBits fourJointPMF (xySubRV {1})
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
    have hz1 : condEntropyRVBits fourJointPMF (fun ω ↦ ω.2.2 fourR1)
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
            have hi : i.1 = 2 := Finset.mem_singleton.mp (hsdiff ▸ i.2); rw [hi]) x12.2,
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
        · dsimp only [g]; rw [Fin.val_cast]
          simp only [xySubRV_apply, yhatSubRV_apply]; exact hs.2.2.2.2
        · dsimp only [g]; simp only [xySubRV_apply, xSubRV_apply]
        · have hi : i.1 = 2 := Finset.mem_singleton.mp (hsdiff ▸ i.2)
          dsimp only [h]; rw [Fin.val_cast]
          simp only [xySubRV_apply, xSubRV_apply]
          exact congrArg (fun k : Fin 4 ↦ (ω.1 k).val) hi.symm
        · have hj : j.1.1 = 2 := Finset.mem_singleton.mp (hsdiff ▸ j.2)
          rcases j with ⟨⟨j, hjr⟩, hjm⟩; dsimp only at hj; subst hj
          dsimp only [h]; rw [Fin.val_cast]
          simp only [xySubRV_apply, yhatSubRV_apply]; exact hs.2.2.2.2.symm
        · dsimp only [h]; rw [Fin.val_cast, yDestRV_apply]
          have hdv : (ω.2.1 (destNode 4 fourHd)).val = (ω.2.1 3).val :=
            congrArg (fun j : Fin 4 ↦ (ω.2.1 j).val) (by ext; simp [destNode_val])
          exact hs.2.2.1.symm.trans hdv.symm
      exact h1.trans (h2.trans condEntropy_x0_given_x12)
    have hz2 : condEntropyRVBits fourJointPMF (fun ω ↦ ω.1 1)
        (fun ω ↦ (ω.2.2 fourR1, (xySubRV (relayNodes 4 \ {1}) ω, yDestRV fourHd ω))) = 0 := by
      let g : fourWYhat 1 ×
            (((∀ i : ↥(relayNodes 4 \ {1}), fourWX i.1) ×
              (∀ i : {i : relayNodes 4 // i.1 ∈ relayNodes 4 \ {1}}, fourWYhat i.1.1)) ×
              fourWY (destNode 4 fourHd)) → fourWX 1 :=
        fun t ↦ Fin.cast (by simp [r2s]) (t.2.1.2 r2s)
      refine condEntropyRVBits_eq_zero_of_support_eq fourJointPMF _ _ g fun ω hω ↦ Fin.ext ?_
      dsimp only [g]; rw [Fin.val_cast]
      simp only [xySubRV_apply, yhatSubRV_apply]
      exact (fourJointPMF_support_eq ω hω).2.2.2.2.symm
    linarith
  linarith

private lemma fourJointPMF_compositeRateBound_two :
    compositeRateBound fourHd fourJointPMF {2} = 5 := by
  rw [compositeRateBound_def, sumNodeJoint_four_two]
  have hsdiff : relayNodes 4 \ {(2 : Fin 4)} = {1} := by rw [relayNodes_four_eq]; decide
  let eL := (piFinsetSingletonEquiv (α := fourWX) 2).prodCongr
    (yhatSubSingletonEquiv (Yhat := fourWYhat) fourR2.2)
  have h1 := condEntropyRVBits_equiv_left fourJointPMF eL (xySubRV {2})
    (fun ω ↦ (ω.1 2, ω.2.2 fourR2))
    (fun ω ↦ Prod.ext (by simp [eL]) (by simp [eL]))
    (fun ω ↦ (xySubRV (relayNodes 4 \ {2}) ω, yDestRV fourHd ω))
  have h2 : condEntropyRVBits fourJointPMF (fun ω ↦ (ω.1 2, ω.2.2 fourR2))
      (fun ω ↦ (xySubRV (relayNodes 4 \ {2}) ω, yDestRV fourHd ω)) = 0 := by
    let r1s : ↥(relayNodes 4 \ {(2 : Fin 4)}) :=
      ⟨1, by rw [hsdiff]; exact Finset.mem_singleton_self _⟩
    let g : ((∀ i : ↥(relayNodes 4 \ {2}), fourWX i.1) ×
            (∀ i : {i : relayNodes 4 // i.1 ∈ relayNodes 4 \ {2}}, fourWYhat i.1.1)) ×
          fourWY (destNode 4 fourHd) → fourWX 2 × fourWYhat 2 :=
      fun t ↦ (Fin.cast (by rw [destNode_val 4 fourHd]; norm_num) t.2,
        Fin.cast (by simp [r1s]) (t.1.1 r1s))
    refine condEntropyRVBits_eq_zero_of_support_eq fourJointPMF _ _ g fun ω hω ↦ Prod.ext
      (Fin.ext ?_) (Fin.ext ?_)
    · dsimp only [g]; rw [Fin.val_cast, yDestRV_apply]
      have hdv : (ω.2.1 (destNode 4 fourHd)).val = (ω.2.1 3).val :=
        congrArg (fun j : Fin 4 ↦ (ω.2.1 j).val) (by ext; simp [destNode_val])
      exact (fourJointPMF_support_eq ω hω).2.2.1.symm.trans hdv.symm
    · dsimp only [g]; rw [Fin.val_cast]
      simp only [xySubRV_apply, xSubRV_apply]
      exact (fourJointPMF_support_eq ω hω).2.2.2.2
  rw [h1, h2, sub_zero]

private lemma fourJointPMF_compositeRateBound_full :
    compositeRateBound fourHd fourJointPMF (relayNodes 4) = 5 := by
  rw [compositeRateBound_def, sumNodeJoint_four_full]
  let _ := subsingleton_xSub_empty (X := fourWX) (Finset.sdiff_self (relayNodes 4))
  let _ := subsingleton_yhatSub_empty (Yhat := fourWYhat) (Finset.sdiff_self (relayNodes 4))
  let eFull := (fourEXFull.prodCongr fourEYhFull).trans (Equiv.prodComm _ _)
  have h1 := condEntropyRVBits_equiv_left fourJointPMF eFull
    (xySubRV (relayNodes 4)) (fun ω ↦ ((ω.2.2 fourR1, ω.2.2 fourR2), (ω.1 1, ω.1 2)))
    (fun ω ↦ Prod.ext
      (Prod.ext (by simp [eFull, Equiv.trans_apply, fourEYhFull_apply, yhatSubRV_apply])
        (by simp [eFull, Equiv.trans_apply, fourEYhFull_apply, yhatSubRV_apply]))
      (Prod.ext (by simp [eFull, Equiv.trans_apply, fourEXFull_apply, xSubRV_apply])
        (by simp [eFull, Equiv.trans_apply, fourEXFull_apply, xSubRV_apply])))
    (fun ω ↦ (xySubRV (relayNodes 4 \ relayNodes 4) ω, yDestRV fourHd ω))
  rw [h1, condEntropyRVBits_prod_left]
  have hX12 : condEntropyRVBits fourJointPMF (fun ω ↦ (ω.1 1, ω.1 2))
      (fun ω ↦ (xySubRV (relayNodes 4 \ relayNodes 4) ω, yDestRV fourHd ω)) = 2 := by
    let eR : ((∀ i : ↥(relayNodes 4 \ relayNodes 4), fourWX i.1) ×
          (∀ i : {i : relayNodes 4 // i.1 ∈ relayNodes 4 \ relayNodes 4}, fourWYhat i.1.1)) ×
          fourWY (destNode 4 fourHd) ≃
        ((∀ i : {i : relayNodes 4 // i.1 ∈ relayNodes 4 \ relayNodes 4}, fourWYhat i.1.1) ×
          fourWY (destNode 4 fourHd)) × (∀ i : ↥(relayNodes 4 \ relayNodes 4), fourWX i.1) :=
      { toFun := fun p ↦ ((p.1.2, p.2), p.1.1), invFun := fun q ↦ ((q.2, q.1.1), q.1.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    have hsub := condEntropyRVBits_equiv_right fourJointPMF eR (xSubRV (relayNodes 4))
      (fun ω ↦ (xySubRV (relayNodes 4 \ relayNodes 4) ω, yDestRV fourHd ω))
      (fun ω ↦ ((yhatSubRV (relayNodes 4 \ relayNodes 4) ω, yDestRV fourHd ω),
        xSubRV (relayNodes 4 \ relayNodes 4) ω))
      (fun ω ↦ by simp [eR, Equiv.coe_fn_mk, xySubRV_apply])
    have hL := condEntropyRVBits_equiv_left fourJointPMF fourEXFull (xSubRV (relayNodes 4))
      (fun ω ↦ (ω.1 1, ω.1 2))
      (fun ω ↦ Prod.ext (by simp [fourEXFull_apply, xSubRV_apply])
        (by simp [fourEXFull_apply, xSubRV_apply]))
      (fun ω ↦ (xySubRV (relayNodes 4 \ relayNodes 4) ω, yDestRV fourHd ω))
    rw [← hL, hsub, four_condEntropy_x12_given_empty_y3]
  have hYh12 : condEntropyRVBits fourJointPMF (fun ω ↦ (ω.2.2 fourR1, ω.2.2 fourR2))
      (fun ω ↦ ((ω.1 1, ω.1 2),
        (xySubRV (relayNodes 4 \ relayNodes 4) ω, yDestRV fourHd ω))) = 1 := by
    rw [condEntropyRVBits_prod_left]
    have hz2 : condEntropyRVBits fourJointPMF (fun ω ↦ ω.2.2 fourR2)
        (fun ω ↦ ((ω.1 1, ω.1 2),
          (xySubRV (relayNodes 4 \ relayNodes 4) ω, yDestRV fourHd ω))) = 0 := by
      let g : (fourWX 1 × fourWX 2) ×
            (((∀ i : ↥(relayNodes 4 \ relayNodes 4), fourWX i.1) ×
              (∀ i : {i : relayNodes 4 // i.1 ∈ relayNodes 4 \ relayNodes 4}, fourWYhat i.1.1)) ×
            fourWY (destNode 4 fourHd)) → fourWYhat 2 :=
        fun t ↦ Fin.cast (by simp) t.1.1
      refine condEntropyRVBits_eq_zero_of_support_eq fourJointPMF _ _ g fun ω hω ↦ Fin.ext ?_
      dsimp only [g]; rw [Fin.val_cast]
      exact (fourJointPMF_support_eq ω hω).2.2.2.2
    have hy1 : condEntropyRVBits fourJointPMF (fun ω ↦ ω.2.2 fourR1)
        (fun ω ↦ (ω.2.2 fourR2, ((ω.1 1, ω.1 2),
          (xySubRV (relayNodes 4 \ relayNodes 4) ω, yDestRV fourHd ω)))) = 1 := by
      let eYh1 : fourWYhat 1 ≃ fourWX 0 :=
        { toFun := fun z ↦ Fin.cast (by simp) z, invFun := fun z ↦ Fin.cast (by simp) z
          left_inv := fun _ ↦ Fin.ext rfl, right_inv := fun _ ↦ Fin.ext rfl }
      have hL := condEntropyRVBits_eq_of_support_left_equiv fourJointPMF eYh1
        (fun ω ↦ ω.2.2 fourR1) (fun ω ↦ ω.1 0)
        (fun ω ↦ (ω.2.2 fourR2, ((ω.1 1, ω.1 2),
          (xySubRV (relayNodes 4 \ relayNodes 4) ω, yDestRV fourHd ω))))
        fun ω hω ↦ Fin.ext (by
          dsimp only [eYh1, Equiv.coe_fn_mk]; rw [Fin.val_cast]
          exact (fourJointPMF_support_eq ω hω).2.2.2.1)
      let g : fourWYhat 2 × ((fourWX 1 × fourWX 2) ×
            (((∀ i : ↥(relayNodes 4 \ relayNodes 4), fourWX i.1) ×
              (∀ i : {i : relayNodes 4 // i.1 ∈ relayNodes 4 \ relayNodes 4}, fourWYhat i.1.1)) ×
            fourWY (destNode 4 fourHd))) → fourWX 1 × fourWX 2 := fun t ↦ t.2.1
      let h : fourWX 1 × fourWX 2 → fourWYhat 2 × ((fourWX 1 × fourWX 2) ×
            (((∀ i : ↥(relayNodes 4 \ relayNodes 4), fourWX i.1) ×
              (∀ i : {i : relayNodes 4 // i.1 ∈ relayNodes 4 \ relayNodes 4}, fourWYhat i.1.1)) ×
            fourWY (destNode 4 fourHd))) :=
        fun x12 ↦ (Fin.cast (by simp) x12.1, (x12,
          ((default, default), Fin.cast (by rw [destNode_val 4 fourHd]; norm_num) x12.2)))
      have hR := condEntropyRVBits_eq_of_support_bijection fourJointPMF (fun ω ↦ ω.1 0)
        (fun ω ↦ (ω.2.2 fourR2, ((ω.1 1, ω.1 2),
          (xySubRV (relayNodes 4 \ relayNodes 4) ω, yDestRV fourHd ω))))
        (fun ω ↦ (ω.1 1, ω.1 2)) g h fun ω hω ↦ by
        refine ⟨rfl, Prod.ext (Fin.ext ?_) (Prod.ext rfl (Prod.ext (Prod.ext (Subsingleton.elim _ _)
          (Subsingleton.elim _ _)) (Fin.ext ?_)))⟩
        · dsimp only [h]; rw [Fin.val_cast]; exact (fourJointPMF_support_eq ω hω).2.2.2.2.symm
        · dsimp only [h]; rw [Fin.val_cast, yDestRV_apply]
          have hdv : (ω.2.1 (destNode 4 fourHd)).val = (ω.2.1 3).val :=
            congrArg (fun j : Fin 4 ↦ (ω.2.1 j).val) (by ext; simp [destNode_val])
          exact (fourJointPMF_support_eq ω hω).2.2.1.symm.trans hdv.symm
      exact hL.trans (hR.trans condEntropy_x0_given_x12)
    linarith
  linarith

/-- The compression rate vector `fourRhat = (3 / 2, 5 / 2)` belongs to `compositeRateRegion`. -/
theorem fourRhat_mem_compositeRateRegion :
    fourRhat ∈ compositeRateRegion fourHd fourJointPMF := by
  rw [mem_compositeRateRegion_iff]
  intro S hS hSne
  rcases four_relaySub_cases hS hSne with rfl | rfl | rfl
  · rw [rateSum_four_one, fourJointPMF_compositeRateBound_one]; norm_num
  · rw [rateSum_four_two, fourJointPMF_compositeRateBound_two]; norm_num
  · rw [rateSum_four_full, fourJointPMF_compositeRateBound_full]; norm_num

private lemma fourJointPMF_singleLayering_layerRateBound_one :
    layerRateBound fourJointPMF (singleLayering 4 fourHd) {1} = 0 := by
  let L0 := singleLayering 4 fourHd
  rw [layerRateBound_def, sumNodeJoint_four_one]
  have hIcc : Finset.Icc (0 : ℤ) (L0.numLayers : ℤ) = {0, 1} := by
    rw [show (L0.numLayers : ℤ) = 1 from by simp [L0]]; decide
  rw [hIcc, Finset.sum_pair (by decide)]
  have hL0_0 : L0.activeSet {1} 0 = {1} := by
    ext x; simp only [L0.mem_activeSet_iff, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl; exact ⟨fourR1.2, by
      have hlt : L0.layerIndex 1 < L0.numLayers := L0.layerIndex_lt fourR1.2
      rw [singleLayering_numLayers 4 fourHd] at hlt; omega⟩
  have hL0_m1 : L0.activeSet {1} (-1) = ∅ := L0.activeSet_of_neg _ (by decide)
  have hL0_1 : L0.activeSet {1} 1 = ∅ := L0.activeSet_of_ge _ (by simp [L0])
  have hC0_0 : L0.condSet {1} 0 = {2} := by
    have hidx1 : L0.layerIndex 1 = 0 :=
      L0.layerIndex_eq_of_mem (l := ⟨0, L0.numLayers_pos⟩) (by simp [L0])
    have hidx2 : L0.layerIndex 2 = 0 :=
      L0.layerIndex_eq_of_mem (l := ⟨0, L0.numLayers_pos⟩) (by simp [L0])
    ext x; fin_cases x <;> simp [L0.mem_condSet_iff, hidx1, hidx2]
  have hC0_m1 : L0.condSet {1} (-1) = ∅ := by
    rw [L0.condSet_def, L0.prefixLayers_of_neg (by decide), Finset.empty_sdiff]
  have hC0_1 : L0.condSet {1} 1 = relayNodes 4 := by
    rw [L0.condSet_def, L0.prefixLayers_of_ge_numLayers_sub_one (by simp [L0]),
      hL0_1, Finset.sdiff_empty]
  have ht0 :
      layerCondEntropy L0.three_le fourJointPMF (L0.activeSet {1}) (L0.condSet {1}) 0 = 2 := by
    rw [layerCondEntropy_def, show (0 : ℤ) - 1 = -1 by ring]
    let _ := subsingleton_yhatSub_empty (Yhat := fourWYhat) hL0_m1
    let _ := subsingleton_yhatSub_empty (Yhat := fourWYhat) hC0_m1
    rw [condEntropy_drop_left_snd]
    let eL := (piFinsetCongr (α := fourWX) hL0_0).trans (piFinsetSingletonEquiv 1)
    have hL1 := condEntropyRVBits_equiv_left fourJointPMF eL (xSubRV (L0.activeSet {1} 0))
      (fun ω ↦ ω.1 1) (fun ω ↦ by simp [eL, Equiv.trans_apply])
      (fun ω ↦ (xSubRV (L0.condSet {1} 0) ω, yhatSubRV (L0.condSet {1} (-1)) ω,
        yDestRV L0.three_le ω))
    let eR0 := (piFinsetCongr (α := fourWX) hC0_0).trans (piFinsetSingletonEquiv 2)
    let g : ((∀ i : ↥(L0.condSet {1} 0), fourWX i.1) ×
          (∀ i : {i : relayNodes 4 // i.1 ∈ L0.condSet {1} (-1)}, fourWYhat i.1.1) ×
          fourWY (destNode 4 L0.three_le)) → fourWX 2 :=
      fun t ↦ eR0 t.1
    let h : fourWX 2 → (∀ i : ↥(L0.condSet {1} 0), fourWX i.1) ×
          (∀ i : {i : relayNodes 4 // i.1 ∈ L0.condSet {1} (-1)}, fourWYhat i.1.1) ×
          fourWY (destNode 4 L0.three_le) :=
      fun x2 ↦ (eR0.symm x2, default, Fin.cast (by rw [destNode_val 4 L0.three_le]; norm_num) x2)
    have hR1 := condEntropyRVBits_eq_of_support_bijection fourJointPMF (fun ω ↦ ω.1 1)
      (fun ω ↦ (xSubRV (L0.condSet {1} 0) ω, yhatSubRV (L0.condSet {1} (-1)) ω,
        yDestRV L0.three_le ω))
      (fun ω ↦ ω.1 2) g h fun ω hω ↦ by
        refine ⟨by simp [g, eR0, Equiv.trans_apply],
          Prod.ext ?_ (Prod.ext (Subsingleton.elim _ _) (Fin.ext ?_))⟩
        · funext ⟨i, him⟩
          have hi : i = 2 := Finset.mem_singleton.mp (hC0_0.subset him)
          dsimp only [h]; rw [xSubRV_apply]
          simp only [eR0, Equiv.symm_trans_apply, piFinsetCongr_symm_apply,
            piFinsetSingletonEquiv_symm_apply]
          subst hi; rfl
        · dsimp only [h]; rw [Fin.val_cast, yDestRV_apply]
          have hdv : (ω.2.1 (destNode 4 L0.three_le)).val = (ω.2.1 3).val :=
            congrArg (fun j : Fin 4 ↦ (ω.2.1 j).val) (by ext; simp [destNode_val])
          exact (fourJointPMF_support_eq ω hω).2.2.1.symm.trans hdv.symm
    exact hL1.trans (hR1.trans condEntropy_x1_given_x2)
  have ht1 :
      layerCondEntropy L0.three_le fourJointPMF (L0.activeSet {1}) (L0.condSet {1}) 1 = 1 := by
    rw [layerCondEntropy_def, show (1 : ℤ) - 1 = 0 by ring]
    let _ := subsingleton_xSub_empty (X := fourWX) hL0_1
    rw [condEntropy_drop_left_fst]
    let eL : (∀ i : {i : relayNodes 4 // i.1 ∈ L0.activeSet {1} 0}, fourWYhat i.1.1) ≃ fourWX 0 :=
      (yhatSubCongr hL0_0).trans ((yhatSubSingletonEquiv fourR1.2).trans
        { toFun := fun z ↦ Fin.cast (by simp) z, invFun := fun z ↦ Fin.cast (by simp) z
          left_inv := fun _ ↦ Fin.ext rfl, right_inv := fun _ ↦ Fin.ext rfl })
    have hL1 := condEntropyRVBits_eq_of_support_left_equiv fourJointPMF eL
      (yhatSubRV (L0.activeSet {1} 0)) (fun ω ↦ ω.1 0)
      (fun ω ↦ (xSubRV (L0.condSet {1} 1) ω, yhatSubRV (L0.condSet {1} 0) ω,
        yDestRV L0.three_le ω))
      fun ω hω ↦ Fin.ext (by
        dsimp only [eL, Equiv.coe_fn_mk]
        simp only [Equiv.trans_apply, Equiv.coe_fn_mk, Fin.val_cast,
          yhatSubSingletonEquiv_apply, yhatSubCongr_apply, yhatSubRV_apply]
        exact (fourJointPMF_support_eq ω hω).2.2.2.1)
    let r1c : ↥(L0.condSet {1} 1) := ⟨1, by rw [hC0_1]; exact fourR1.2⟩
    let r2c : ↥(L0.condSet {1} 1) := ⟨2, by rw [hC0_1]; exact fourR2.2⟩
    let g : (∀ i : ↥(L0.condSet {1} 1), fourWX i.1) ×
          (∀ i : {i : relayNodes 4 // i.1 ∈ L0.condSet {1} 0}, fourWYhat i.1.1) ×
          fourWY (destNode 4 L0.three_le) → fourWX 1 × fourWX 2 :=
      fun t ↦ (t.1 r1c, t.1 r2c)
    let h : fourWX 1 × fourWX 2 →
          (∀ i : ↥(L0.condSet {1} 1), fourWX i.1) ×
          (∀ i : {i : relayNodes 4 // i.1 ∈ L0.condSet {1} 0}, fourWYhat i.1.1) ×
          fourWY (destNode 4 L0.three_le) :=
      fun x12 ↦ (fun i ↦ if hi : i.1.val = 1 then Fin.cast (by simp [hi]) x12.1
          else Fin.cast (by
            have h12 := relayNodes_four_eq ▸ (hC0_1.subset i.2)
            have hi2 : i.1.val = 2 := by
              rcases Finset.mem_insert.mp h12 with h1 | h2
              · exact False.elim (hi (congrArg Fin.val h1))
              · exact congrArg Fin.val (Finset.mem_singleton.mp h2)
            simp [hi2]) x12.2,
        fun j ↦ Fin.cast (by
          have hj : j.1.1 = 2 := Finset.mem_singleton.mp (hC0_0.subset j.2); simp [hj]) x12.1,
        Fin.cast (by rw [destNode_val 4 L0.three_le]; norm_num) x12.2)
    have hR1 := condEntropyRVBits_eq_of_support_bijection fourJointPMF (fun ω ↦ ω.1 0)
      (fun ω ↦ (xSubRV (L0.condSet {1} 1) ω, yhatSubRV (L0.condSet {1} 0) ω,
        yDestRV L0.three_le ω))
      (fun ω ↦ (ω.1 1, ω.1 2)) g h fun ω hω ↦ by
        have hs := fourJointPMF_support_eq ω hω
        refine ⟨Prod.ext (by simp [g, r1c, xSubRV_apply]) (by simp [g, r2c, xSubRV_apply]),
          Prod.ext (funext fun i ↦ Fin.ext ?_) (Prod.ext (funext fun j ↦ Fin.ext ?_) (Fin.ext ?_))⟩
        · dsimp only [h]; by_cases hi : i.1.val = 1
          · simp only [hi, ↓reduceDIte, Fin.val_cast, xSubRV_apply]
            exact congrArg (fun k : Fin 4 ↦ (ω.1 k).val) (Fin.ext hi).symm
          · have h12 := relayNodes_four_eq ▸ (hC0_1.subset i.2)
            have hi2 : i.1 = 2 := (Finset.mem_insert.mp h12).resolve_left
              (fun h1 ↦ hi (congrArg Fin.val h1)) |> Finset.mem_singleton.mp
            simp only [hi, ↓reduceDIte, Fin.val_cast, xSubRV_apply]
            exact congrArg (fun k : Fin 4 ↦ (ω.1 k).val) hi2.symm
        · have hj : j.1.1 = 2 := Finset.mem_singleton.mp (hC0_0.subset j.2)
          rcases j with ⟨⟨j, hjr⟩, hjm⟩; dsimp only at hj; subst hj
          dsimp only [h]; rw [Fin.val_cast, yhatSubRV_apply]; exact hs.2.2.2.2.symm
        · dsimp only [h]; rw [Fin.val_cast, yDestRV_apply]
          have hdv : (ω.2.1 (destNode 4 L0.three_le)).val = (ω.2.1 3).val :=
            congrArg (fun j : Fin 4 ↦ (ω.2.1 j).val) (by ext; simp [destNode_val])
          exact hs.2.2.1.symm.trans hdv.symm
    exact hL1.trans (hR1.trans condEntropy_x0_given_x12)
  rw [ht0, ht1]; norm_num

/-- Under `singleLayering 4 fourHd`, node `1` violates `fourRhat`, so
`fourRhat ∉ layerRateRegion fourJointPMF (singleLayering 4 fourHd)`. -/
theorem fourRhat_not_mem_singleLayering :
    fourRhat ∉ layerRateRegion fourJointPMF (singleLayering 4 fourHd) := by
  intro hmem
  have hlt := mem_layerRateRegion_iff.mp hmem {1} (by simp [relayNodes_four_eq]) ⟨1, by simp⟩
  rw [rateSum_four_one, fourJointPMF_singleLayering_layerRateBound_one] at hlt
  linarith

/-- Every layering `L : Layering 4` with `fourRhat ∈ layerRateRegion fourJointPMF L` satisfies
`2 ≤ L.numLayers`. -/
theorem two_le_numLayers_of_fourRhat_mem {L : Layering 4}
    (hL : fourRhat ∈ layerRateRegion fourJointPMF L) : 2 ≤ L.numLayers := by
  by_contra hlt
  have h1 : L.numLayers = 1 := by have := L.numLayers_pos; omega
  let L0 := singleLayering 4 fourHd
  have hlayerSet : ∀ l : ℤ, L.layerSet l = L0.layerSet l := fun l ↦ by
    ext i; simp only [L.mem_layerSet_iff, L0.mem_layerSet_iff]
    refine and_congr_right fun hrel ↦ ?_
    have hiL : L.layerIndex i = 0 := by have := L.layerIndex_lt hrel; omega
    have hiL0 : L0.layerIndex i = 0 := by
      have hlt0 := L0.layerIndex_lt hrel; rw [singleLayering_numLayers 4 fourHd] at hlt0; omega
    rw [hiL, hiL0]
  have hactive : ∀ S l, L.activeSet S l = L0.activeSet S l := fun S l ↦ by
    rw [L.activeSet_def, L0.activeSet_def, hlayerSet l]
  have hpref : ∀ l, L.prefixLayers l = L0.prefixLayers l := fun l ↦ by
    rw [L.prefixLayers_def, L0.prefixLayers_def]
    exact Finset.biUnion_congr rfl fun k _ ↦ hlayerSet k
  have hcond : ∀ S l, L.condSet S l = L0.condSet S l := fun S l ↦ by
    rw [L.condSet_def, L0.condSet_def, hpref l, hactive S l]
  have hbound : layerRateBound fourJointPMF L {1} = layerRateBound fourJointPMF L0 {1} := by
    rw [layerRateBound_def, layerRateBound_def, h1, show L0.numLayers = 1 from by simp [L0]]
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦
      layerCondEntropy_congr L.three_le fourJointPMF (hactive {1} l) (hactive {1} (l - 1))
        (hcond {1} l) (hcond {1} (l - 1))
  have hlt1 := mem_layerRateRegion_iff.mp hL {1} (by simp [relayNodes_four_eq]) ⟨1, by simp⟩
  rw [hbound, fourJointPMF_singleLayering_layerRateBound_one, rateSum_four_one] at hlt1
  linarith

/-- Shifting `singleLayering 4 fourHd` by `{1}` places `fourRhat` in `layerRateRegion`. -/
theorem fourRhat_shifted_mem_layerRateRegion :
    fourRhat ∈ layerRateRegion fourJointPMF (shiftLayering (singleLayering 4 fourHd) {1}) := by
  let L0 := singleLayering 4 fourHd
  let L1 := shiftLayering L0 {1}
  have hnum : L1.numLayers = 2 := by
    rw [numLayers_shiftLayering, shiftNumLayers_def]
    simp [L0]
  have hidx1 : L1.layerIndex 1 = 1 := by
    rw [layerIndex_shiftLayering L0 {1} fourR1.2]
    simp only [Finset.mem_singleton_self, ↓reduceIte]
    have hlt : L0.layerIndex 1 < L0.numLayers := L0.layerIndex_lt fourR1.2
    rw [singleLayering_numLayers 4 fourHd] at hlt; omega
  have hidx2 : L1.layerIndex 2 = 0 := by
    rw [layerIndex_shiftLayering L0 {1} fourR2.2]
    simp only [Finset.mem_singleton, show (2 : Fin 4) ≠ 1 by decide, ↓reduceIte]
    have hlt : L0.layerIndex 2 < L0.numLayers := L0.layerIndex_lt fourR2.2
    rw [singleLayering_numLayers 4 fourHd] at hlt; omega
  have hL1_0 : L1.layerSet 0 = {2} := by
    ext x; fin_cases x <;> simp [L1.mem_layerSet_iff, hidx1, hidx2, fourR2.2]
  have hL1_1 : L1.layerSet 1 = {1} := by
    ext x; fin_cases x <;> simp [L1.mem_layerSet_iff, hidx1, hidx2, fourR1.2]
  have hL1_2 : L1.layerSet 2 = ∅ := L1.layerSet_of_ge (by rw [hnum]; rfl)
  have hL1_m1 : L1.layerSet (-1) = ∅ := L1.layerSet_of_neg (by decide)
  rw [mem_layerRateRegion_iff]
  intro S hS hSne
  rcases four_relaySub_cases hS hSne with rfl | rfl | rfl
  · rw [rateSum_four_one, layerRateBound_def, sumNodeJoint_four_one]
    have hIcc : Finset.Icc (0 : ℤ) (L1.numLayers : ℤ) = {0, 1, 2} := by rw [hnum]; decide
    have hsum3 : (∑ l ∈ Finset.Icc (0 : ℤ) (L1.numLayers : ℤ),
        layerCondEntropy L1.three_le fourJointPMF (L1.activeSet {1}) (L1.condSet {1}) l) =
      layerCondEntropy L1.three_le fourJointPMF (L1.activeSet {1}) (L1.condSet {1}) 0 +
      layerCondEntropy L1.three_le fourJointPMF (L1.activeSet {1}) (L1.condSet {1}) 1 +
      layerCondEntropy L1.three_le fourJointPMF (L1.activeSet {1}) (L1.condSet {1}) 2 := by
      rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring
    have ha0 : L1.activeSet {1} 0 = ∅ := by rw [L1.activeSet_def, hL1_0]; decide
    have ham1 : L1.activeSet {1} (-1) = ∅ := by rw [L1.activeSet_def, hL1_m1]; decide
    have ha1 : L1.activeSet {1} 1 = {1} := by rw [L1.activeSet_def, hL1_1]; decide
    have ha2 : L1.activeSet {1} 2 = ∅ := by rw [L1.activeSet_def, hL1_2]; decide
    have hc0 : L1.condSet {1} 0 = {2} := by
      ext x; fin_cases x <;> simp [L1.mem_condSet_iff, hidx1, hidx2, fourR2.2]
    have ht0 : layerCondEntropy L1.three_le fourJointPMF (L1.activeSet {1}) (L1.condSet {1}) 0 =
        0 := layerCondEntropy_eq_zero_of_empty _ _ _ _ 0 ha0 ham1
    have ht1 : layerCondEntropy L1.three_le fourJointPMF (L1.activeSet {1}) (L1.condSet {1}) 1 =
        0 := by
      rw [layerCondEntropy_def, show (1 : ℤ) - 1 = 0 by ring]
      let _ := subsingleton_yhatSub_empty (Yhat := fourWYhat) ha0
      rw [condEntropy_drop_left_snd]
      let r2c : {i : relayNodes 4 // i.1 ∈ L1.condSet {1} 0} :=
        ⟨fourR2, by rw [hc0]; exact Finset.mem_singleton_self _⟩
      let g : ((∀ i : ↥(L1.condSet {1} 1), fourWX i.1) ×
            (∀ i : {i : relayNodes 4 // i.1 ∈ L1.condSet {1} 0}, fourWYhat i.1.1) ×
            fourWY (destNode 4 L1.three_le)) → (∀ i : ↥(L1.activeSet {1} 1), fourWX i.1) :=
        fun t i ↦ Fin.cast (by
          have hi : i.1 = 1 := Finset.mem_singleton.mp (ha1.subset i.2)
          simp [r2c, hi]) (t.2.1 r2c)
      refine condEntropyRVBits_eq_zero_of_support_eq fourJointPMF _ _ g fun ω hω ↦ ?_
      funext ⟨i, hi⟩; have hi1 : i = 1 := Finset.mem_singleton.mp (ha1.subset hi)
      subst hi1; apply Fin.ext; dsimp only [g]; rw [xSubRV_apply, Fin.val_cast, yhatSubRV_apply]
      exact (fourJointPMF_support_eq ω hω).2.2.2.2.symm
    have ht2 : layerCondEntropy L1.three_le fourJointPMF (L1.activeSet {1}) (L1.condSet {1}) 2 ≤
        1 := by
      rw [layerCondEntropy_def, show (2 : ℤ) - 1 = 1 by ring]
      let _ := subsingleton_xSub_empty (X := fourWX) ha2
      rw [condEntropy_drop_left_fst]
      have hle := (condEntropyRVBits_le_entropyRVBits fourJointPMF
          (yhatSubRV (L1.activeSet {1} 1))
          (fun ω ↦ (xSubRV (L1.condSet {1} 2) ω, yhatSubRV (L1.condSet {1} 1) ω,
            yDestRV L1.three_le ω))).trans
        (entropyRVBits_le_logb_card fourJointPMF (yhatSubRV (L1.activeSet {1} 1)))
      have hc : Fintype.card
          (∀ i : {i : relayNodes 4 // i.1 ∈ L1.activeSet {1} 1}, fourWYhat i.1.1) = 2 := by
        rw [Fintype.card_congr ((yhatSubCongr ha1).trans (yhatSubSingletonEquiv fourR1.2))]
        norm_num
      rw [hc, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)] at hle; exact hle
    rw [hsum3]; linarith
  · rw [rateSum_four_two, layerRateBound_def, sumNodeJoint_four_two]
    have hIcc : Finset.Icc (0 : ℤ) (L1.numLayers : ℤ) = {0, 1, 2} := by rw [hnum]; decide
    have hsum3 : (∑ l ∈ Finset.Icc (0 : ℤ) (L1.numLayers : ℤ),
        layerCondEntropy L1.three_le fourJointPMF (L1.activeSet {2}) (L1.condSet {2}) l) =
      layerCondEntropy L1.three_le fourJointPMF (L1.activeSet {2}) (L1.condSet {2}) 0 +
      layerCondEntropy L1.three_le fourJointPMF (L1.activeSet {2}) (L1.condSet {2}) 1 +
      layerCondEntropy L1.three_le fourJointPMF (L1.activeSet {2}) (L1.condSet {2}) 2 := by
      rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring
    have ha0 : L1.activeSet {2} 0 = {2} := by rw [L1.activeSet_def, hL1_0]; decide
    have ham1 : L1.activeSet {2} (-1) = ∅ := by rw [L1.activeSet_def, hL1_m1]; decide
    have ha1 : L1.activeSet {2} 1 = ∅ := by rw [L1.activeSet_def, hL1_1]; decide
    have ha2 : L1.activeSet {2} 2 = ∅ := by rw [L1.activeSet_def, hL1_2]; decide
    have hc1 : L1.condSet {2} 1 = relayNodes 4 := by
      ext x; fin_cases x <;> simp [L1.mem_condSet_iff, hidx1, hidx2, relayNodes_four_eq]
    have ht0 : layerCondEntropy L1.three_le fourJointPMF (L1.activeSet {2}) (L1.condSet {2}) 0 =
        0 := by
      rw [layerCondEntropy_def, show (0 : ℤ) - 1 = -1 by ring]
      let _ := subsingleton_yhatSub_empty (Yhat := fourWYhat) ham1
      rw [condEntropy_drop_left_snd]
      let g : ((∀ i : ↥(L1.condSet {2} 0), fourWX i.1) ×
            (∀ i : {i : relayNodes 4 // i.1 ∈ L1.condSet {2} (-1)}, fourWYhat i.1.1) ×
            fourWY (destNode 4 L1.three_le)) → (∀ i : ↥(L1.activeSet {2} 0), fourWX i.1) :=
        fun t i ↦ Fin.cast (by
          have hi : i.1 = 2 := Finset.mem_singleton.mp (ha0.subset i.2)
          rw [hi, destNode_val 4 L1.three_le]; norm_num) t.2.2
      refine condEntropyRVBits_eq_zero_of_support_eq fourJointPMF _ _ g fun ω hω ↦ ?_
      funext ⟨i, hi⟩; have hi2 : i = 2 := Finset.mem_singleton.mp (ha0.subset hi)
      subst hi2; apply Fin.ext; dsimp only [g]; rw [xSubRV_apply, Fin.val_cast, yDestRV_apply]
      have hdv : (ω.2.1 (destNode 4 L1.three_le)).val = (ω.2.1 3).val :=
        congrArg (fun j : Fin 4 ↦ (ω.2.1 j).val) (by ext; simp [destNode_val])
      exact (fourJointPMF_support_eq ω hω).2.2.1.symm.trans hdv.symm
    have ht1 : layerCondEntropy L1.three_le fourJointPMF (L1.activeSet {2}) (L1.condSet {2}) 1 =
        0 := by
      rw [layerCondEntropy_def, show (1 : ℤ) - 1 = 0 by ring]
      let _ := subsingleton_xSub_empty (X := fourWX) ha1
      rw [condEntropy_drop_left_fst]
      let r1c : ↥(L1.condSet {2} 1) := ⟨1, by rw [hc1]; exact fourR1.2⟩
      let g : ((∀ i : ↥(L1.condSet {2} 1), fourWX i.1) ×
            (∀ i : {i : relayNodes 4 // i.1 ∈ L1.condSet {2} 0}, fourWYhat i.1.1) ×
            fourWY (destNode 4 L1.three_le)) →
          (∀ i : {i : relayNodes 4 // i.1 ∈ L1.activeSet {2} 0}, fourWYhat i.1.1) :=
        fun t i ↦ Fin.cast (by
          have hi : i.1.1 = 2 := Finset.mem_singleton.mp (ha0.subset i.2)
          simp [r1c, hi]) (t.1 r1c)
      refine condEntropyRVBits_eq_zero_of_support_eq fourJointPMF _ _ g fun ω hω ↦ ?_
      funext ⟨⟨i, hr⟩, hi⟩
      have hi2 : i = 2 := Finset.mem_singleton.mp (ha0.subset hi)
      subst hi2; apply Fin.ext
      rw [yhatSubRV_apply]; dsimp only [g]; rw [Fin.val_cast, xSubRV_apply]
      exact (fourJointPMF_support_eq ω hω).2.2.2.2
    have ht2 : layerCondEntropy L1.three_le fourJointPMF (L1.activeSet {2}) (L1.condSet {2}) 2 =
        0 := layerCondEntropy_eq_zero_of_empty _ _ _ _ 2 ha2
          (by rw [show (2 : ℤ) - 1 = 1 by ring, ha1])
    rw [hsum3, ht0, ht1, ht2]; norm_num
  · rw [layerRateBound_full_eq_compositeRateBound, rateSum_four_full,
      fourJointPMF_compositeRateBound_full]; norm_num

/-- **Four-node multi-layer joint witness**: constructs a $4$-node discrete memoryless relay
chain ($0 \to 1 \to 2 \to 3$) where the strict cut-set condition,
`exists_mem_compositeRateRegion_of_cutSet`, Theorem 1 (`exists_layering_mem_layerRateRegion`),
and Corollary 1 (`isAchievableRelayMaxRate_of_cutSet`) hold at rate `R = 1 / 2`, while
`fourRhat ∉ layerRateRegion fourJointPMF (singleLayering 4 fourHd)`, forcing `2 ≤ L.numLayers`.
-/
theorem witness_fourNode_twoLayer_joint :
    ∃ (X Y Yhat : Fin 4 → Type)
      (_ : ∀ i, Fintype (X i)) (_ : ∀ i, Fintype (Y i)) (_ : ∀ i, Fintype (Yhat i))
      (_ : Unique (X (destNode 4 fourHd)))
      (pX1 : PMF (X (sourceNode 4 fourHd)))
      (pX : ∀ i : relayNodes 4, PMF (X i.1))
      (pYhat : ∀ i : relayNodes 4, DiscreteChannel (X i.1 × Y i.1) (Yhat i.1))
      (W : DiscreteChannel (∀ i : Fin 4, X i) (∀ i : Fin 4, Y i))
      (Rhat : relayNodes 4 → ℝ) (L : Layering 4),
      (∀ i : relayNodes 4, Nontrivial (Yhat i.1)) ∧
      (∀ S : Finset (Fin 4), S ⊆ relayNodes 4 → S.Nonempty →
        condMutualInfoRVBits (cfJointPMF fourHd pX1 pX pYhat W)
          (yhatSubRV S) (ySubRV S)
          (fun ω ↦ (xSubRV (relayNodes 4) ω, yhatSubRV (relayNodes 4 \ S) ω, yDestRV fourHd ω)) <
        condMutualInfoRVBits (cfJointPMF fourHd pX1 pX pYhat W)
          (xSubRV S) (fun ω ↦ (yhatSubRV (relayNodes 4 \ S) ω, yDestRV fourHd ω))
          (xSubRV (relayNodes 4 \ S))) ∧
      Rhat ∈ compositeRateRegion fourHd (cfJointPMF fourHd pX1 pX pYhat W) ∧
      (∀ i : relayNodes 4, relayCondMI (cfJointPMF fourHd pX1 pX pYhat W) i < Rhat i) ∧
      Rhat ∉ layerRateRegion (cfJointPMF fourHd pX1 pX pYhat W) (singleLayering 4 fourHd) ∧
      Rhat ∈ layerRateRegion (cfJointPMF fourHd pX1 pX pYhat W) L ∧
      2 ≤ L.numLayers ∧
      IsAchievableRelayMaxRate fourHd W (1 / 2) := by
  let _ := instUniqueFourWXDest
  have hcov : ∀ i : relayNodes 4, relayCondMI fourJointPMF i < fourRhat i := fun i ↦ by
    rcases four_relay_cases i with rfl | rfl
    · rw [fourJointPMF_relayCondMI_one]; simp [fourRhat]; norm_num
    · rw [fourJointPMF_relayCondMI_two]; simp [fourRhat]; norm_num
  have hsrc : condMutualInfoRVBits fourJointPMF (fun ω ↦ ω.1 (sourceNode 4 fourHd))
      (fun ω ↦ (yhatSubRV (relayNodes 4) ω, yDestRV fourHd ω)) (xSubRV (relayNodes 4)) = 1 := by
    rw [condMutualInfoRVBits_eq_cond_sub]
    have h0 : sourceNode 4 fourHd = (0 : Fin 4) := by ext; simp [sourceNode_val]
    let e0 : fourWX (sourceNode 4 fourHd) ≃ fourWX 0 :=
      { toFun := fun x ↦ Fin.cast (by rw [h0]) x, invFun := fun x ↦ Fin.cast (by rw [h0]) x
        left_inv := fun _ ↦ Fin.ext rfl, right_inv := fun _ ↦ Fin.ext rfl }
    have h1 : condEntropyRVBits fourJointPMF (fun ω ↦ ω.1 (sourceNode 4 fourHd))
        (xSubRV (relayNodes 4)) = 1 := by
      have ha := condEntropyRVBits_equiv_left fourJointPMF e0
        (fun ω ↦ ω.1 (sourceNode 4 fourHd)) (fun ω ↦ ω.1 0)
        (fun ω ↦ Fin.ext (congrArg (fun j : Fin 4 ↦ (ω.1 j).val) h0)) (xSubRV (relayNodes 4))
      have hb := condEntropyRVBits_equiv_right fourJointPMF fourEXFull (fun ω ↦ ω.1 0)
        (xSubRV (relayNodes 4)) (fun ω ↦ (ω.1 1, ω.1 2))
        (fun ω ↦ Prod.ext (by simp [fourEXFull_apply, xSubRV_apply])
          (by simp [fourEXFull_apply, xSubRV_apply]))
      exact ha.trans (hb.trans condEntropy_x0_given_x12)
    have h2 : condEntropyRVBits fourJointPMF (fun ω ↦ ω.1 (sourceNode 4 fourHd))
        (fun ω ↦ ((yhatSubRV (relayNodes 4) ω, yDestRV fourHd ω),
          xSubRV (relayNodes 4) ω)) = 0 := by
      let g : ((∀ i : {i : relayNodes 4 // i.1 ∈ relayNodes 4}, fourWYhat i.1.1) ×
            fourWY (destNode 4 fourHd)) × (∀ i : ↥(relayNodes 4), fourWX i.1) →
          fourWX (sourceNode 4 fourHd) :=
        fun t ↦ Fin.cast (by rw [sourceNode_val 4 fourHd]; norm_num) (t.1.1 ⟨fourR1, fourR1.2⟩)
      refine condEntropyRVBits_eq_zero_of_support_eq fourJointPMF _ _ g fun ω hω ↦ Fin.ext ?_
      dsimp only [g]; rw [Fin.val_cast, yhatSubRV_apply]
      have h0v : (ω.1 (sourceNode 4 fourHd)).val = (ω.1 0).val :=
        congrArg (fun j : Fin 4 ↦ (ω.1 j).val) h0
      exact h0v.trans (fourJointPMF_support_eq ω hω).2.2.2.1.symm
    linarith
  obtain ⟨L, hL⟩ :=
    exists_layering_mem_layerRateRegion fourJointPMF fourRhat_mem_compositeRateRegion
  have hL2 : 2 ≤ L.numLayers := two_le_numLayers_of_fourRhat_mem hL
  dsimp only [fourJointPMF] at hsrc
  have hach := isAchievableRelayMaxRate_of_cutSet fourHd fourPX1 fourPX fourPYhat fourChannelW
    (R := 1 / 2) (by norm_num) four_cutSet (by linarith)
  have hnt : ∀ i : relayNodes 4, Nontrivial (fourWYhat i.1) := fun i ↦ by
    rcases four_relay_cases i with rfl | rfl
    · exact (inferInstance : Nontrivial (Fin 2))
    · exact (inferInstance : Nontrivial (Fin 4))
  exact ⟨fourWX, fourWY, fourWYhat, inferInstance, inferInstance, inferInstance,
    instUniqueFourWXDest, fourPX1, fourPX, fourPYhat, fourChannelW, fourRhat, L, hnt,
    four_cutSet, fourRhat_mem_compositeRateRegion, hcov, fourRhat_not_mem_singleLayering, hL,
    hL2, hach⟩

end FourNodeChain

end Papers.arxiv_2209_10017
