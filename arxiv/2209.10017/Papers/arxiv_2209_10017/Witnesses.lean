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

public import Papers.arxiv_2209_10017.MainResults

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Three-Node Non-Vacuity Witness and Support-Based Entropy Helpers

This module develops support-based entropy lemmas for factored distributions `cfJointPMF` and
provides a non-degenerate $3$-node finite-alphabet relay network witness (`witness_threeNode_joint`)
satisfying all joint hypotheses of `exists_mem_compositeRateRegion_of_cutSet`, **Theorem 1**
(`exists_layering_mem_layerRateRegion`), and **Corollary 1** (`isAchievableRelayMaxRate_of_cutSet`)
at positive communication rate `R = 1 / 2` with non-`Subsingleton` relay compression.

## Main declarations

- `Papers.arxiv_2209_10017.cfJointPMF_map_source`,
  `Papers.arxiv_2209_10017.cfJointPMF_map_relay`: marginal laws of source and relay inputs under
  `cfJointPMF`.
- `Papers.arxiv_2209_10017.condEntropyRVBits_eq_zero_of_support_eq`,
  `Papers.arxiv_2209_10017.condEntropyRVBits_eq_of_support_bijection`,
  `Papers.arxiv_2209_10017.condEntropyRVBits_eq_of_support_left_equiv`: conditional entropy
  invariance under deterministic relations holding on `Q.support`.
- `Papers.arxiv_2209_10017.entropyRVBits_cf_source_uniform`,
  `Papers.arxiv_2209_10017.entropyRVBits_cf_relay_uniform`,
  `Papers.arxiv_2209_10017.condEntropyRVBits_xCoord_of_ne`: input coordinate entropies under
  `cfJointPMF`.
- `Papers.arxiv_2209_10017.witness_threeNode_joint`: $3$-node positive-rate joint witness.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2209_10017

open InformationTheory

section SupportEntropyHelpers

private def castCoordEquiv {ι : Type*} (α : ι → Type*) {a b : ι} (h : a = b) : α a ≃ α b :=
  h ▸ Equiv.refl (α a)

private lemma pmf_pi_map_eval {ι : Type*} [Fintype ι] {α : ι → Type*}
    (f : ∀ j : ι, PMF (α j)) (i : ι) :
    (PMF.pi f).map (fun x : ∀ j, α j ↦ x i) = f i := by
  classical
  ext u
  let e₀ : (∀ j : {j : ι // j = i}, α j.1) ≃ α i :=
    { toFun := fun g ↦ g ⟨i, rfl⟩, invFun := fun a j ↦ castCoordEquiv α j.2.symm a
      left_inv := fun g ↦ by ext ⟨j, rfl⟩; rfl
      right_inv := fun _ ↦ rfl }
  let e : (∀ j : ι, α j) ≃ α i × (∀ j : {j : ι // j ≠ i}, α j.1) :=
    (piSubtypeSplitEquiv (α := α) (fun j ↦ j = i)).trans (Equiv.prodCongrLeft fun _ ↦ e₀)
  have he_at (a : α i) (rest : ∀ j : {j : ι // j ≠ i}, α j.1) : e.symm (a, rest) i = a := by
    change (piSubtypeSplitEquiv (α := α) (fun j ↦ j = i)).symm (e₀.symm a, rest) i = a
    rw [piSubtypeSplitEquiv_symm_apply_pos (fun j ↦ j = i) (e₀.symm a, rest) rfl]; rfl
  have he_ne (a : α i) (rest : ∀ j : {j : ι // j ≠ i}, α j.1) {j : ι} (hj : j ≠ i) :
      e.symm (a, rest) j = rest ⟨j, hj⟩ :=
    piSubtypeSplitEquiv_symm_apply_neg (fun j ↦ j = i) (e₀.symm a, rest) hj
  have hpi (a : α i) (rest : ∀ j : {j : ι // j ≠ i}, α j.1) :
      PMF.pi f (e.symm (a, rest)) =
        f i a * PMF.pi (fun j : {j : ι // j ≠ i} ↦ f j.1) rest := by
    rw [PMF.pi_apply, PMF.pi_apply,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ f j (e.symm (a, rest) j)) (Finset.mem_univ i),
      he_at]
    congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
    exact Fintype.prod_equiv
      { toFun := fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
        invFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } _ _
      fun j ↦ congrArg (f j.1) (he_ne a rest (Finset.mem_erase.mp j.2).1)
  rw [PMF.map_apply, ← e.symm.tsum_eq, tsum_prod']
  simp_rw [he_at]; rw [tsum_eq_single u]
  · simp only [↓reduceIte]; simp_rw [hpi, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  · intro a ha
    have hz : ∀ rest : ∀ j : {j : ι // j ≠ i}, α j.1,
        (if u = a then PMF.pi f (e.symm (a, rest)) else 0) = 0 := fun _ ↦
      ite_eq_right_iff.mpr fun h ↦ False.elim (ha h.symm)
    simp_rw [hz, tsum_zero]

/-- Under `cfJointPMF`, the marginal law of `sourceNode d hd` equals `pX1`. -/
theorem cfJointPMF_map_source {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
    [Unique (X (destNode d hd))] (pX1 : PMF (X (sourceNode d hd)))
    (pX : ∀ i : relayNodes d, PMF (X i.1))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.1 × Y i.1) (Yhat i.1))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i)) :
    (cfJointPMF hd pX1 pX pYhat W).map (fun ω ↦ ω.1 (sourceNode d hd)) = pX1 := by
  have hcomp : (cfJointPMF hd pX1 pX pYhat W).map (fun ω ↦ ω.1 (sourceNode d hd)) =
      ((cfJointPMF hd pX1 pX pYhat W).map Prod.fst).map (fun x ↦ x (sourceNode d hd)) := by
    rw [PMF.map_comp]; rfl
  rw [hcomp, cfJointPMF_map_x, cfInputPMF_def, pmf_pi_map_eval]
  simp

/-- Under `cfJointPMF`, the marginal law of any relay `r : relayNodes d` equals `pX r`. -/
theorem cfJointPMF_map_relay {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
    [Unique (X (destNode d hd))] (pX1 : PMF (X (sourceNode d hd)))
    (pX : ∀ i : relayNodes d, PMF (X i.1))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.1 × Y i.1) (Yhat i.1))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i)) (r : relayNodes d) :
    (cfJointPMF hd pX1 pX pYhat W).map (fun ω ↦ ω.1 r.1) = pX r := by
  have hcomp : (cfJointPMF hd pX1 pX pYhat W).map (fun ω ↦ ω.1 r.1) =
      ((cfJointPMF hd pX1 pX pYhat W).map Prod.fst).map (fun x ↦ x r.1) := by
    rw [PMF.map_comp]; rfl
  rw [hcomp, cfJointPMF_map_x, cfInputPMF_def, pmf_pi_map_eval]
  have hns : r.1 ≠ sourceNode d hd := by
    have hr := mem_relayNodes_iff.mp r.2
    intro heq
    have hv := congrArg Fin.val heq
    rw [sourceNode_val d hd] at hv
    omega
  simp [hns, r.2]

/-- Conditional entropy vanishes whenever `U` is a deterministic function of `V` on the support of
`Q`. -/
theorem condEntropyRVBits_eq_zero_of_support_eq {Ω α β : Type*} [Fintype α] [Fintype β]
    (Q : PMF Ω) (U : Ω → α) (V : Ω → β) (g : β → α)
    (hsupp : ∀ ω, Q ω ≠ 0 → U ω = g (V ω)) :
    condEntropyRVBits Q U V = 0 := by
  have hmap : Q.map (fun ω ↦ (U ω, V ω)) = Q.map (fun ω ↦ ((g ∘ V) ω, V ω)) := by
    ext ⟨a, b⟩; rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    by_cases h0 : Q ω = 0 <;> [simp [h0]; rw [Function.comp_apply, hsupp ω h0]]
  have hself := condEntropyRVBits_comp_self Q g V
  rw [condEntropyRVBits_def] at hself ⊢
  rwa [hmap]

/-- Conditional entropy is invariant when two conditioning maps determine each other on
`Q.support`. -/
theorem condEntropyRVBits_eq_of_support_bijection {Ω α β₁ β₂ : Type*}
    [Fintype α] [Fintype β₁] [Fintype β₂]
    (Q : PMF Ω) (U : Ω → α) (V₁ : Ω → β₁) (V₂ : Ω → β₂)
    (g : β₁ → β₂) (h : β₂ → β₁)
    (hsupp : ∀ ω, Q ω ≠ 0 → g (V₁ ω) = V₂ ω ∧ h (V₂ ω) = V₁ ω) :
    condEntropyRVBits Q U V₁ = condEntropyRVBits Q U V₂ := by
  have hm1 : Q.map (fun ω ↦ (U ω, V₂ ω)) = Q.map (fun ω ↦ (U ω, (g ∘ V₁) ω)) := by
    ext ⟨a, b⟩; rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    by_cases h0 : Q ω = 0 <;> [simp [h0]; rw [Function.comp_apply, (hsupp ω h0).1]]
  have hm2 : Q.map (fun ω ↦ (U ω, V₁ ω)) = Q.map (fun ω ↦ (U ω, (h ∘ V₂) ω)) := by
    ext ⟨a, b⟩; rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    by_cases h0 : Q ω = 0 <;> [simp [h0]; rw [Function.comp_apply, (hsupp ω h0).2]]
  have hle1 : condEntropyRVBits Q U V₁ ≤ condEntropyRVBits Q U V₂ := by
    have h1 := condEntropyRVBits_le_comp_right Q U V₁ g
    rwa [condEntropyRVBits_def Q U (g ∘ V₁), ← hm1, ← condEntropyRVBits_def] at h1
  have hle2 : condEntropyRVBits Q U V₂ ≤ condEntropyRVBits Q U V₁ := by
    have h2 := condEntropyRVBits_le_comp_right Q U V₂ h
    rwa [condEntropyRVBits_def Q U (h ∘ V₂), ← hm2, ← condEntropyRVBits_def] at h2
  exact le_antisymm hle1 hle2

/-- Conditional entropy is invariant under an equivalence on the target random variable holding on
`Q.support`. -/
theorem condEntropyRVBits_eq_of_support_left_equiv {Ω α₁ α₂ β : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β]
    (Q : PMF Ω) (e : α₁ ≃ α₂) (U₁ : Ω → α₁) (U₂ : Ω → α₂) (V : Ω → β)
    (hsupp : ∀ ω, Q ω ≠ 0 → e (U₁ ω) = U₂ ω) :
    condEntropyRVBits Q U₁ V = condEntropyRVBits Q U₂ V := by
  have hm : Q.map (fun ω ↦ (U₂ ω, V ω)) = Q.map (fun ω ↦ ((e ∘ U₁) ω, V ω)) := by
    ext ⟨a, b⟩; rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    by_cases h0 : Q ω = 0 <;> [simp [h0]; rw [Function.comp_apply, hsupp ω h0]]
  have hc := condEntropyRVBits_comp_equiv_left Q e U₁ V
  rw [condEntropyRVBits_def, ← hm, ← condEntropyRVBits_def] at hc
  exact hc.symm

/-- Entropy of a uniformly distributed source input under `cfJointPMF`. -/
theorem entropyRVBits_cf_source_uniform {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
    [∀ i, Fintype (X i)] [Nonempty (X (sourceNode d hd))] [Unique (X (destNode d hd))]
    (pX : ∀ i : relayNodes d, PMF (X i.1))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.1 × Y i.1) (Yhat i.1))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i)) :
    entropyRVBits (cfJointPMF hd (PMF.uniformFintype _) pX pYhat W)
        (fun ω ↦ ω.1 (sourceNode d hd)) =
      Real.logb 2 (Fintype.card (X (sourceNode d hd))) := by
  have hid := entropyRVBits_uniformFintype_id (α := X (sourceNode d hd))
  rw [entropyRVBits_def, PMF.map_id] at hid
  rw [entropyRVBits_def, cfJointPMF_map_source]
  exact hid

/-- Entropy of a uniformly distributed relay input `r` under `cfJointPMF`. -/
theorem entropyRVBits_cf_relay_uniform {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
    [∀ i, Fintype (X i)] [Unique (X (destNode d hd))] (pX1 : PMF (X (sourceNode d hd)))
    (pX : ∀ i : relayNodes d, PMF (X i.1))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.1 × Y i.1) (Yhat i.1))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    (r : relayNodes d) [Nonempty (X r.1)] (hp : pX r = PMF.uniformFintype (X r.1)) :
    entropyRVBits (cfJointPMF hd pX1 pX pYhat W) (fun ω ↦ ω.1 r.1) =
      Real.logb 2 (Fintype.card (X r.1)) := by
  have hid := entropyRVBits_uniformFintype_id (α := X r.1)
  rw [entropyRVBits_def, PMF.map_id] at hid
  rw [entropyRVBits_def, cfJointPMF_map_relay, hp]
  exact hid

/-- Distinct input coordinates `a ≠ b` are independent under `cfJointPMF`. -/
theorem condEntropyRVBits_xCoord_of_ne {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}
    [∀ i, Fintype (X i)] [Unique (X (destNode d hd))] (pX1 : PMF (X (sourceNode d hd)))
    (pX : ∀ i : relayNodes d, PMF (X i.1))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.1 × Y i.1) (Yhat i.1))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    {a b : Fin d} (hab : a ≠ b) :
    condEntropyRVBits (cfJointPMF hd pX1 pX pYhat W)
        (fun ω ↦ ω.1 a) (fun ω ↦ ω.1 b) =
      entropyRVBits (cfJointPMF hd pX1 pX pYhat W) (fun ω ↦ ω.1 a) := by
  have hdisj : Disjoint ({a} : Finset (Fin d)) {b} := Finset.disjoint_singleton.mpr hab
  have h := condEntropyRVBits_xSubRV_of_disjoint hd pX1 pX pYhat W hdisj
  have hL : condEntropyRVBits (cfJointPMF hd pX1 pX pYhat W) (xSubRV {a}) (xSubRV {b}) =
      condEntropyRVBits (cfJointPMF hd pX1 pX pYhat W) (fun ω ↦ ω.1 a) (fun ω ↦ ω.1 b) := by
    rw [condEntropyRVBits_equiv_left _ (piFinsetSingletonEquiv a) (xSubRV {a}) (fun ω ↦ ω.1 a)
        (fun _ ↦ by simp [piFinsetSingletonEquiv_apply]),
      condEntropyRVBits_equiv_right _ (piFinsetSingletonEquiv b) (fun ω ↦ ω.1 a) (xSubRV {b})
        (fun ω ↦ ω.1 b) (fun _ ↦ by simp [piFinsetSingletonEquiv_apply])]
  have hR : entropyRVBits (cfJointPMF hd pX1 pX pYhat W) (xSubRV {a}) =
      entropyRVBits (cfJointPMF hd pX1 pX pYhat W) (fun ω ↦ ω.1 a) :=
    entropyRVBits_equiv _ (piFinsetSingletonEquiv a) (xSubRV {a}) (fun ω ↦ ω.1 a)
      (fun _ ↦ by simp [piFinsetSingletonEquiv_apply])
  linarith

end SupportEntropyHelpers

section ThreeNodeWitness

private abbrev threeWX (i : Fin 3) : Type :=
  Fin (if i.val = 0 then 2 else if i.val = 1 then 4 else 1)

private abbrev threeWY (i : Fin 3) : Type := Fin (if i.val = 1 then 2 else 4)
private abbrev threeWYhat (_ : Fin 3) : Type := Fin 2

@[instance_reducible]
private def instUniqueThreeWXDest (hd : 3 ≤ 3) : Unique (threeWX (destNode 3 hd)) where
  default := 0
  uniq x := by
    apply Fin.ext
    set n : ℕ := x.val
    have hn : n < (if (destNode 3 hd).val = 0 then 2
        else if (destNode 3 hd).val = 1 then 4 else 1) := x.isLt
    rw [destNode_val 3 hd] at hn; norm_num at hn; change n = 0; omega

private lemma relayNodes_three_eq : relayNodes 3 = {(1 : Fin 3)} := by
  ext i; fin_cases i <;> simp

private lemma threeWX_card0 (hd : 3 ≤ 3) : Fintype.card (threeWX (sourceNode 3 hd)) = 2 := by
  have h0 : sourceNode 3 hd = 0 := by ext; simp [sourceNode_val]
  rw [h0]; norm_num

private lemma threeWX_card1 : Fintype.card (threeWX 1) = 4 := by norm_num

/-- **Three-node positive-rate joint witness**: constructs a $3$-node discrete memoryless relay
network with non-`Subsingleton` compression alphabet (`Fin 2`) where the strict cut-set condition,
`exists_mem_compositeRateRegion_of_cutSet`, Theorem 1 (`exists_layering_mem_layerRateRegion`),
and Corollary 1 (`isAchievableRelayMaxRate_of_cutSet`) all hold jointly at positive rate
`R = 1 / 2`. -/
theorem witness_threeNode_joint (hd : 3 ≤ 3 := by omega) :
    ∃ (X Y Yhat : Fin 3 → Type)
      (_ : ∀ i, Fintype (X i)) (_ : ∀ i, Fintype (Y i)) (_ : ∀ i, Fintype (Yhat i))
      (_ : Unique (X (destNode 3 hd)))
      (pX1 : PMF (X (sourceNode 3 hd)))
      (pX : ∀ i : relayNodes 3, PMF (X i.1))
      (pYhat : ∀ i : relayNodes 3, DiscreteChannel (X i.1 × Y i.1) (Yhat i.1))
      (W : DiscreteChannel (∀ i : Fin 3, X i) (∀ i : Fin 3, Y i))
      (Rhat : relayNodes 3 → ℝ) (L : Layering 3),
      (∀ i : relayNodes 3, Nontrivial (Yhat i.1)) ∧
      (∀ S : Finset (Fin 3), S ⊆ relayNodes 3 → S.Nonempty →
        condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
          (yhatSubRV S) (ySubRV S)
          (fun ω ↦ (xSubRV (relayNodes 3) ω, yhatSubRV (relayNodes 3 \ S) ω, yDestRV hd ω)) <
        condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
          (xSubRV S) (fun ω ↦ (yhatSubRV (relayNodes 3 \ S) ω, yDestRV hd ω))
          (xSubRV (relayNodes 3 \ S))) ∧
      Rhat ∈ compositeRateRegion hd (cfJointPMF hd pX1 pX pYhat W) ∧
      (∀ i : relayNodes 3, relayCondMI (cfJointPMF hd pX1 pX pYhat W) i < Rhat i) ∧
      Rhat ∈ layerRateRegion (cfJointPMF hd pX1 pX pYhat W) L ∧
      IsAchievableRelayMaxRate hd W (1 / 2) := by
  classical
  let _ := instUniqueThreeWXDest hd
  let pX1 : PMF (threeWX (sourceNode 3 hd)) := PMF.uniformFintype _
  let pX : ∀ i : relayNodes 3, PMF (threeWX i.1) := fun _ ↦ PMF.uniformFintype _
  let pYhat : ∀ i : relayNodes 3, DiscreteChannel (threeWX i.1 × threeWY i.1) (threeWYhat i.1) :=
    fun _ xy ↦ PMF.pure (Fin.ofNat 2 xy.2.val)
  let W : DiscreteChannel (∀ i : Fin 3, threeWX i) (∀ i : Fin 3, threeWY i) :=
    fun x ↦ PMF.pure (fun i ↦
      if i.val = 1 then Fin.ofNat _ (x 0).val
      else if i.val = 2 then Fin.ofNat _ (x 1).val
      else 0)
  set Q := cfJointPMF (X := threeWX) (Y := threeWY) (Yhat := threeWYhat) hd pX1 pX pYhat W
  let r₂ : relayNodes 3 := ⟨1, by simp⟩
  have hr₂ : ∀ i : relayNodes 3, i = r₂ := fun i ↦
    Subtype.ext (Finset.mem_singleton.mp (relayNodes_three_eq ▸ i.2))
  have hsupp : ∀ ω, Q ω ≠ 0 →
      (ω.2.1 1).val = (ω.1 0).val ∧ (ω.2.1 2).val = (ω.1 1).val ∧
      (ω.2.2 r₂).val = (ω.1 0).val := by
    rintro ⟨x, y, yhat⟩ hne
    rw [cfJointPMF_apply] at hne
    have hW : W x y ≠ 0 := fun h0 ↦ hne (by rw [h0, mul_zero, zero_mul])
    have hy : y = fun i ↦ if i.val = 1 then Fin.ofNat _ (x 0).val
        else if i.val = 2 then Fin.ofNat _ (x 1).val else 0 := by
      by_contra h'; exact hW (PMF.pure_apply_of_ne _ _ h')
    have hprod : (∏ i : relayNodes 3, pYhat i (x i.1, y i.1) (yhat i)) =
        pYhat r₂ (x r₂.1, y r₂.1) (yhat r₂) :=
      Fintype.prod_eq_single r₂ (fun j hj ↦ False.elim (hj (hr₂ j)))
    rw [hprod] at hne
    have hpY : pYhat r₂ (x r₂.1, y r₂.1) (yhat r₂) ≠ 0 :=
      fun h0 ↦ hne (by rw [h0, mul_zero])
    have hyh : yhat r₂ = Fin.ofNat 2 (y r₂.1).val := by
      by_contra h'; exact hpY (PMF.pure_apply_of_ne _ _ h')
    have hx0 : (x 0).val < 2 := Nat.lt_of_lt_of_eq (x 0).isLt (by norm_num)
    have hx1 : (x 1).val < 4 := Nat.lt_of_lt_of_eq (x 1).isLt (by norm_num)
    have hy1v : (y 1).val = (x 0).val := by
      have h1 := congrArg (fun f ↦ (f 1).val) hy
      dsimp only [Fin.val_one] at h1
      simpa [Fin.val_ofNat, Nat.mod_eq_of_lt hx0] using h1
    have hy2v : (y 2).val = (x 1).val := by
      have h2 := congrArg (fun f ↦ (f 2).val) hy
      dsimp only [Fin.val_two] at h2
      simpa [Fin.val_ofNat, Nat.mod_eq_of_lt hx1] using h2
    have hyhv : (yhat r₂).val = (x 0).val := by
      have hv := congrArg Fin.val hyh
      dsimp only [r₂] at hv ⊢
      rw [hy1v] at hv
      simpa [Fin.val_ofNat, Nat.mod_eq_of_lt hx0] using hv
    exact ⟨hy1v, hy2v, hyhv⟩
  have hcut : ∀ S : Finset (Fin 3), S ⊆ relayNodes 3 → S.Nonempty →
      condMutualInfoRVBits Q (yhatSubRV S) (ySubRV S)
          (fun ω ↦ (xSubRV (relayNodes 3) ω, yhatSubRV (relayNodes 3 \ S) ω, yDestRV hd ω)) <
        condMutualInfoRVBits Q (xSubRV S) (fun ω ↦ (yhatSubRV (relayNodes 3 \ S) ω, yDestRV hd ω))
          (xSubRV (relayNodes 3 \ S)) := by
    intro S hS hSne
    have hSeq : S = {(1 : Fin 3)} := by
      obtain ⟨a, ha⟩ := hSne
      obtain rfl : a = 1 := Finset.mem_singleton.mp (relayNodes_three_eq ▸ hS ha)
      exact Finset.Subset.antisymm (relayNodes_three_eq ▸ hS)
        (Finset.singleton_subset_iff.mpr ha)
    subst hSeq
    have hsdiff : relayNodes 3 \ {(1 : Fin 3)} = ∅ := by rw [relayNodes_three_eq, Finset.sdiff_self]
    have hcard_yh : Fintype.card
        (∀ i : {i : relayNodes 3 // i.1 ∈ ({1} : Finset (Fin 3))}, threeWYhat i.1.1) = 2 := by
      rw [Fintype.card_congr (yhatSubSingletonEquiv (a := 1) (Yhat := threeWYhat) (by simp))]
      norm_num
    have hLHS : condMutualInfoRVBits Q (yhatSubRV {1}) (ySubRV {1})
        (fun ω ↦ (xSubRV (relayNodes 3) ω, yhatSubRV (relayNodes 3 \ {1}) ω, yDestRV hd ω)) ≤
          1 := by
      rw [condMutualInfoRVBits_eq_cond_sub]
      have hnn := condEntropyRVBits_nonneg Q (yhatSubRV ({1} : Finset (Fin 3)))
        (fun ω ↦ (ySubRV ({1} : Finset (Fin 3)) ω,
          (xSubRV (relayNodes 3) ω, yhatSubRV (relayNodes 3 \ {1}) ω, yDestRV hd ω)))
      have hle := (condEntropyRVBits_le_entropyRVBits Q (yhatSubRV ({1} : Finset (Fin 3)))
        (fun ω ↦ (xSubRV (relayNodes 3) ω, yhatSubRV (relayNodes 3 \ {1}) ω, yDestRV hd ω))).trans
        (entropyRVBits_le_logb_card Q (yhatSubRV ({1} : Finset (Fin 3))))
      rw [hcard_yh, Nat.cast_ofNat] at hle
      have hlog : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
      linarith
    have hRHS : condMutualInfoRVBits Q (xSubRV {1})
        (fun ω ↦ (yhatSubRV (relayNodes 3 \ {1}) ω, yDestRV hd ω))
        (xSubRV (relayNodes 3 \ {1})) = 2 := by
      have _ : Subsingleton (∀ i : ↥(relayNodes 3 \ ({1} : Finset (Fin 3))), threeWX i.1) :=
        ⟨fun _ _ ↦ funext fun i ↦ False.elim (by rw [hsdiff] at i; exact Finset.notMem_empty _ i.2)⟩
      rw [condMutualInfoRVBits_eq_cond_sub, condEntropyRVBits_of_subsingleton_right]
      have hE : entropyRVBits Q (xSubRV ({1} : Finset (Fin 3))) = 2 := by
        rw [entropyRVBits_equiv _ (piFinsetSingletonEquiv 1) (xSubRV {1}) (fun ω ↦ ω.1 1)
          (fun _ ↦ by simp [piFinsetSingletonEquiv_apply])]
        have h1 := entropyRVBits_cf_relay_uniform hd pX1 pX pYhat W r₂ rfl
        rw [show r₂.1 = (1 : Fin 3) from rfl, threeWX_card1] at h1
        have hlog4 : Real.logb 2 ((4 : ℕ) : ℝ) = 2 := by
          rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]
          ring
        linarith
      have hZ : condEntropyRVBits Q (xSubRV ({1} : Finset (Fin 3)))
          (fun ω ↦ ((yhatSubRV (relayNodes 3 \ {1}) ω, yDestRV hd ω),
            xSubRV (relayNodes 3 \ {1}) ω)) = 0 := by
        let g : ((∀ i : {i : relayNodes 3 // i.1 ∈ relayNodes 3 \ {1}}, threeWYhat i.1.1) ×
              threeWY (destNode 3 hd)) ×
              (∀ i : ↥(relayNodes 3 \ {1}), threeWX i.1) →
            (∀ i : ↥({1} : Finset (Fin 3)), threeWX i.1) :=
          fun t i ↦ Fin.cast
            (by have hi : i.1 = 1 := Finset.mem_singleton.mp i.2
                rw [hi, destNode_val 3 hd]; norm_num)
            t.1.2
        refine condEntropyRVBits_eq_zero_of_support_eq Q _ _ g fun ω hω ↦ ?_
        funext ⟨i, hi⟩
        obtain rfl : i = 1 := Finset.mem_singleton.mp hi
        apply Fin.ext
        rw [xSubRV_apply]
        dsimp only [g]
        rw [Fin.val_cast, yDestRV_apply]
        have hdv : (ω.2.1 (destNode 3 hd)).val = (ω.2.1 2).val :=
          congrArg (fun j : Fin 3 ↦ (ω.2.1 j).val) (by ext; simp [destNode_val])
        exact (hsupp ω hω).2.1.symm.trans hdv.symm
      linarith
    linarith
  have hsrcMI : condMutualInfoRVBits Q (fun ω ↦ ω.1 (sourceNode 3 hd))
      (fun ω ↦ (yhatSubRV (relayNodes 3) ω, yDestRV hd ω)) (xSubRV (relayNodes 3)) = 1 := by
    rw [condMutualInfoRVBits_eq_cond_sub]
    have h1 : condEntropyRVBits Q (fun ω ↦ ω.1 (sourceNode 3 hd)) (xSubRV (relayNodes 3)) = 1 := by
      have h0 : sourceNode 3 hd = (0 : Fin 3) := by ext; simp [sourceNode_val]
      let e0 : threeWX (sourceNode 3 hd) ≃ threeWX 0 :=
        { toFun := fun x ↦ Fin.cast (by rw [h0]) x
          invFun := fun x ↦ Fin.cast (by rw [h0]) x
          left_inv := fun _ ↦ Fin.ext rfl
          right_inv := fun _ ↦ Fin.ext rfl }
      let e1 : (∀ i : ↥(relayNodes 3), threeWX i.1) ≃ threeWX 1 :=
        (piFinsetCongr (α := threeWX) relayNodes_three_eq).trans (piFinsetSingletonEquiv 1)
      have he0 : condEntropyRVBits Q (fun ω ↦ ω.1 (sourceNode 3 hd)) (xSubRV (relayNodes 3)) =
          condEntropyRVBits Q (fun ω ↦ ω.1 0) (xSubRV (relayNodes 3)) :=
        condEntropyRVBits_equiv_left Q e0 (fun ω ↦ ω.1 (sourceNode 3 hd)) (fun ω ↦ ω.1 0)
          (fun ω ↦ Fin.ext (congrArg (fun j : Fin 3 ↦ (ω.1 j).val) h0)) (xSubRV (relayNodes 3))
      have he1 : condEntropyRVBits Q (fun ω ↦ ω.1 0) (xSubRV (relayNodes 3)) =
          condEntropyRVBits Q (fun ω ↦ ω.1 0) (fun ω ↦ ω.1 1) :=
        condEntropyRVBits_equiv_right Q e1 (fun ω ↦ ω.1 0) (xSubRV (relayNodes 3))
          (fun ω ↦ ω.1 1)
          (fun ω ↦ by simp [e1, piFinsetSingletonEquiv_apply, piFinsetCongr_apply, xSubRV_apply])
      rw [he0, he1, condEntropyRVBits_xCoord_of_ne hd pX1 pX pYhat W (by decide)]
      have h0' := entropyRVBits_cf_source_uniform hd pX pYhat W
      rw [threeWX_card0, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)] at h0'
      have h0_eq : entropyRVBits Q (fun ω ↦ ω.1 0) =
          entropyRVBits Q (fun ω ↦ ω.1 (sourceNode 3 hd)) := by
        exact (entropyRVBits_equiv Q e0 (fun ω ↦ ω.1 (sourceNode 3 hd)) (fun ω ↦ ω.1 0)
          (fun ω ↦ Fin.ext (congrArg (fun j : Fin 3 ↦ (ω.1 j).val) h0))).symm
      linarith
    have h2 : condEntropyRVBits Q (fun ω ↦ ω.1 (sourceNode 3 hd))
        (fun ω ↦ ((yhatSubRV (relayNodes 3) ω, yDestRV hd ω), xSubRV (relayNodes 3) ω)) = 0 := by
      let g : ((∀ i : {i : relayNodes 3 // i.1 ∈ relayNodes 3}, threeWYhat i.1.1) ×
            threeWY (destNode 3 hd)) × (∀ i : ↥(relayNodes 3), threeWX i.1) →
          threeWX (sourceNode 3 hd) :=
        fun t ↦ Fin.cast (by rw [sourceNode_val 3 hd]; norm_num) (t.1.1 ⟨r₂, r₂.2⟩)
      refine condEntropyRVBits_eq_zero_of_support_eq Q _ _ g fun ω hω ↦ ?_
      apply Fin.ext
      dsimp only [g]
      rw [Fin.val_cast, yhatSubRV_apply]
      have h0v : (ω.1 (sourceNode 3 hd)).val = (ω.1 0).val :=
        congrArg (fun j : Fin 3 ↦ (ω.1 j).val) (by ext; simp [sourceNode_val])
      exact h0v.trans (hsupp ω hω).2.2.symm
    linarith
  obtain ⟨Rhat, hcomp, hcov⟩ := exists_mem_compositeRateRegion_of_cutSet hd pX1 pX pYhat W hcut
  obtain ⟨L, hL⟩ := exists_layering_mem_layerRateRegion Q hcomp
  have hach := isAchievableRelayMaxRate_of_cutSet hd pX1 pX pYhat W
    (R := 1 / 2) (by norm_num) hcut (by linarith)
  exact ⟨threeWX, threeWY, threeWYhat, inferInstance, inferInstance, inferInstance, inferInstance,
    pX1, pX, pYhat, W, Rhat, L, fun _ ↦ inferInstance, hcut, hcomp, hcov, hL, hach⟩

end ThreeNodeWitness

end Papers.arxiv_2209_10017
