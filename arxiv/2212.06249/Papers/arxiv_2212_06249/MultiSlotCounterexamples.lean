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

public import Papers.arxiv_2212_06249.RefinedDelsarte

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Multi-Slot Counterexamples on $\mathbb{F}_2^2 \otimes \mathbb{F}_2^2 \otimes \mathbb{F}_2^3$

This module formalizes concrete counterexamples on $\mathbb{F}_2^2 \otimes \mathbb{F}_2^2 \otimes
\mathbb{F}_2^3$ ($\mathcal{C} = \mathbb{F}_2^{12}$, $j = 1$) refuting the unconditioned multi-slot
statements in Sections 4 and 6 of Giuseppe Cotardo, *Zeta Functions for Tensor Codes*
(`arXiv:2212.06249v1`), whenever $|\delta_1| > 1$ or `(activeDelsarteSlots dims).card > 1`:

* `counterexample_prop_BaWb_multi_slot_R` — refutes `prop:BaWb`(1)–(2) (`L1103–1104`).
* `counterexample_prop_varphi_multi_slot_R` — refutes `prop:varphi` (`L1157`).
* `counterexample_cor_1320_multi_slot_R` — refutes `Corollary L1320` (`L1323`).
* `counterexample_thm_BaWbcl_multi_slot` — refutes `thm:BaWbcl`(1)–(2) (`L1481–1482`, `L1513`)
  for both $\mathrm{D}$ and $\mathrm{R}$.
* `counterexample_prop_WclB_multi_slot_D` — refutes `prop:WclB` (`L1581`) for $\mathrm{D}$.
* `counterexample_prop_varphicl_multi_slot` — refutes `prop:varphicl` (`L1616`) for $\mathrm{D}$
  and $\mathrm{R}$.
* `counterexample_prop_oldBaWb_part_two` — refutes the literal level-pair formula in
  `prop:oldBaWb`(2) (`L469`).
-/

public section

namespace Papers.arxiv_2212_06249

open scoped BigOperators

private lemma hr0_of_dims {r : ℕ} {dims : Fin r → ℕ} (h : IsTensorDims dims) : 0 < r :=
  lt_of_lt_of_le (by decide) (isTensorDims_iff.mp h).1

private lemma dims_pos {r : ℕ} {dims : Fin r → ℕ} (h : IsTensorDims dims) (i : Fin r) :
    0 < dims i :=
  lt_of_lt_of_le (by decide) ((isTensorDims_iff.mp h).2.1.trans ((isTensorDims_iff.mp h).2.2.1 i))

private lemma nLatCl_nonneg {r : ℕ} {dims : Fin r → ℕ} {a : ZTuple r} (ha : a ∈ nLatCl dims)
    (i : Fin r) : 0 ≤ a i :=
  le_trans (by decide) (mem_nLatCl_iff.mp ha i).1

private lemma slotTuple_map_self {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ} (i : Fin r)
    (h : dims i = dims i) (W : Submodule Fq (Fin (dims i) → Fq)) :
    W.map (LinearEquiv.funCongrLeft Fq Fq (finCongr h)).toLinearMap = W := by
  rw [show (LinearEquiv.funCongrLeft Fq Fq (finCongr h)).toLinearMap = LinearMap.id from by
    ext _ _; simp, Submodule.map_id]

private lemma slotAnticode_bot_eq {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ} (i : Fin r) :
    slotAnticode (Fq := Fq) (dims := dims) i ⊥ = ⊥ :=
  (slotAnticode_def i _).trans
    (closureSubspace_eq_bot_iff.mpr ⟨i, by rw [dite_eq_left rfl, Submodule.map_bot]⟩)

private lemma slotAnticode_inj {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (hpos : ∀ j : Fin r, 0 < dims j) (i : Fin r) :
    Function.Injective (slotAnticode (Fq := Fq) (dims := dims) i) := fun _ _ h ↦ le_antisymm
  ((slotAnticode_le_slotAnticode_same_iff hpos).mp h.le)
  ((slotAnticode_le_slotAnticode_same_iff hpos).mp h.ge)

private lemma weightDist_eq_zero_of_lt_tensorWeight {Fq : Type*} [Field Fq] {r : ℕ}
    {dims : Fin r → ℕ} (A : Finset (TensorCode Fq dims)) (C : TensorCode Fq dims) {j b : ℕ}
    (hb : b < tensorWeight A C j) : weightDist A C j b = 0 := by
  rw [weightDist_def]; refine Finset.sum_eq_zero fun B hB ↦ ?_
  rcases mem_anticodesOfDim_iff.mp hB with ⟨hBA, hBdim⟩
  have hlt : Module.finrank Fq ↥(C ⊓ B) < j := by
    by_contra! hjB
    have : tensorWeight A C j ≤ Module.finrank Fq ↥B := by
      rw [tensorWeight_def, ite_eq_left ⟨B, hBA, hjB⟩]; exact Nat.sInf_le ⟨B, hBA, hjB, rfl⟩
    omega
  rw [weightDistAt_def, show { D : TensorCode Fq dims | D ≤ C ⊓ B ∧ Module.finrank Fq ↥D = j ∧
      ∀ B' ∈ A, D ≤ B' → B' ≤ B → B' = B } = ∅ by
    ext D; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_and]
    intro hle _ _; have := Submodule.finrank_mono hle; omega, Set.ncard_empty, Nat.cast_zero]

private lemma prod_X_pow_eq_monomial {R : Type*} [CommRing R] {r : ℕ} (f : Fin r → ℕ) :
    (∏ i : Fin r, (MvPowerSeries.X i : MvPowerSeries (Fin r) R) ^ f i) =
      MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm f) 1 := by
  have hsum : ∀ s : Finset (Fin r), (∏ i ∈ s, (MvPowerSeries.X i : MvPowerSeries (Fin r) R) ^ f i) =
      MvPowerSeries.monomial (∑ i ∈ s, Finsupp.single i (f i)) 1 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [MvPowerSeries.monomial_zero_eq_C]
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih,
        MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, mul_one]
  exact (hsum Finset.univ).trans <| congrArg (fun d ↦ MvPowerSeries.monomial d (1 : R))
    (Finsupp.ext fun j ↦ by simp [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply])

private lemma coeff_mul_refinedVarphi_eq {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (P : RefinedKind) (C : TensorCode Fq dims) (j : ℕ)
    (hsupp : ∀ b ∈ nLat dims P, InZLat dims P b ∧ RefinedZetaPred dims P b) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm dims)
        (MvPowerSeries.map (MvPolynomial.C : ℚ →+* MvPolynomial (Fin r ⊕ Fin r) ℚ)
            (refinedZeta P C j) *
          (refinedVarphi (Fintype.card Fq : ℚ) dims P dims :
            MvPowerSeries (Fin r) (MvPolynomial (Fin r ⊕ Fin r) ℚ))) =
      ∑ a ∈ (nLat dims P).filter
          (fun a ↦ (tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C j : ℤ) ≤ tupleProd a),
        MvPolynomial.C (refinedNormMoment P C j a) *
          ∏ i : Fin r, qBernsteinEval (MvPolynomial.C (Fintype.card Fq : ℚ)) (dims i) (a i).toNat
              (MvPolynomial.X (Sum.inl i)) (MvPolynomial.X (Sum.inr i)) := by
  classical
  let d₀ := Finsupp.equivFunOnFinite.symm dims; let q : ℚ := (Fintype.card Fq : ℚ)
  let S := MvPolynomial (Fin r ⊕ Fin r) ℚ; let Z := MvPowerSeries.map (MvPolynomial.C : ℚ →+* S)
    (refinedZeta P C j)
  let tj : ℤ := (tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C j : ℤ)
  have hfilt : (nLat dims P).filter (fun b ↦ ∀ i : Fin r, b i ≤ (dims i : ℤ)) = nLat dims P :=
    Finset.filter_true_of_mem fun b hb i ↦ (mem_nLatCl_iff.mp (nLat_subset_nLatCl dims P hb) i).2
  have hmon : ∀ f : Fin r → ℕ, (MvPolynomial.coeToMvPowerSeries.ringHom
        (∏ i : Fin r, (MvPolynomial.X i : MvPolynomial (Fin r) S) ^ f i) :
        MvPowerSeries (Fin r) S) = MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm f) 1 :=
    fun f ↦ by
      rw [map_prod, ← prod_X_pow_eq_monomial]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [map_pow, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
  have hcoe : (refinedVarphi q dims P dims : MvPowerSeries (Fin r) S) = ∑ b ∈ nLat dims P,
      MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ dims i - (b i).toNat)
        (∏ i : Fin r, qBernsteinEval (MvPolynomial.C q) (dims i) (b i).toNat
          (MvPolynomial.X (Sum.inl i)) (MvPolynomial.X (Sum.inr i))) := by
    rw [refinedVarphi_def, hfilt, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_mul, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C,
      hmon (fun i ↦ dims i - (b i).toNat)]
    apply MvPowerSeries.ext; intro d
    simp_rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial]; split_ifs <;> simp
  rw [hcoe, Finset.mul_sum, map_sum]
  have hterm : ∀ b ∈ nLat dims P, MvPowerSeries.coeff d₀ (Z * MvPowerSeries.monomial
        (Finsupp.equivFunOnFinite.symm fun i ↦ dims i - (b i).toNat)
        (∏ i : Fin r, qBernsteinEval (MvPolynomial.C q) (dims i) (b i).toNat
          (MvPolynomial.X (Sum.inl i)) (MvPolynomial.X (Sum.inr i)))) =
      if tj ≤ tupleProd b then MvPolynomial.C (refinedNormMoment P C j b) * ∏ i : Fin r,
        qBernsteinEval (MvPolynomial.C q) (dims i) (b i).toNat
          (MvPolynomial.X (Sum.inl i)) (MvPolynomial.X (Sum.inr i)) else 0 := fun b hbP ↦ by
    have hbCl := nLat_subset_nLatCl dims P hbP
    let v := Finsupp.equivFunOnFinite.symm fun i ↦ dims i - (b i).toNat
    have hd₀ : ∀ i : Fin r, d₀ i = dims i :=
      congrFun (Finsupp.equivFunOnFinite.apply_symm_apply dims)
    have hv : ∀ i : Fin r, v i = dims i - (b i).toNat :=
      congrFun (Finsupp.equivFunOnFinite.apply_symm_apply _)
    have hvle : v ≤ d₀ := fun i ↦ by rw [hd₀ i, hv i]; exact Nat.sub_le _ _
    have hsub : (fun i ↦ (((d₀ - v) i : ℕ) : ℤ)) = b := funext fun i ↦ by
      have hb0 := nLatCl_nonneg hbCl i; have hbn : (b i).toNat ≤ dims i := by
        zify; rw [Int.toNat_of_nonneg hb0]; exact (mem_nLatCl_iff.mp hbCl i).2
      rw [Finsupp.coe_tsub, Pi.sub_apply, hd₀ i, hv i, Nat.sub_sub_self hbn]
      exact Int.toNat_of_nonneg hb0
    rw [MvPowerSeries.coeff_mul_monomial, ite_eq_left hvle, MvPowerSeries.coeff_map,
      coeff_refinedZeta_of_mem P C j (d₀ - v) (hsub ▸ hsupp b hbP), hsub]
    split_ifs with hge
    · rfl
    · rw [refinedNormMoment_of_lt P C j (lt_of_not_ge hge), map_zero, zero_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter_of_ne (p := fun b ↦ tj ≤ tupleProd b)
    fun b _ hne ↦ by by_contra hge; exact hne (ite_eq_right hge)]
  exact Finset.sum_congr rfl fun b hb ↦ ite_eq_left (Finset.mem_filter.mp hb).2

private lemma values_223 :
    let dims : Fin 3 → ℕ := ![2, 2, 3]
    let A := ravagnaniAnticodes (ZMod 2) dims
    let C : TensorCode (ZMod 2) dims := ⊤
    IsTensorDims dims ∧ (firstDeltaSet dims).card = 2 ∧
      1 < (activeDelsarteSlots dims).card ∧
      delsarteAnticodes (ZMod 2) dims = A ∧
      nLatD dims = nLatR dims ∧
      nLatR dims = { ![1, 2, 3], ![2, 1, 3], fullTuple dims } ∧
      (∀ a, InZLat dims .D a ↔ InZLat dims .R a) ∧
      (∀ a, RefinedZetaPred dims .D a ↔ RefinedZetaPred dims .R a) ∧
      binomMoment A C 1 6 = 378 ∧ weightDist A C 1 6 = 378 ∧
      binomMoment A C 1 12 = 4095 ∧ weightDist A C 1 12 = 3780 ∧
      (∀ a : ℕ, a ≠ 6 → a ≠ 12 → binomMoment A C 1 a = 0 ∧ weightDist A C 1 a = 0) ∧
      refinedBinomMoment .R C 1 ![1, 2, 3] = 189 ∧
      refinedWeightDist .R C 1 ![1, 2, 3] = 189 ∧
      refinedBinomMoment .R C 1 ![2, 1, 3] = 189 ∧
      refinedWeightDist .R C 1 ![2, 1, 3] = 189 ∧
      refinedBinomMoment .R C 1 (fullTuple dims) = 4095 ∧
      refinedWeightDist .R C 1 (fullTuple dims) = 3780 := by
  classical
  let dims : Fin 3 → ℕ := ![2, 2, 3]; let A := ravagnaniAnticodes (ZMod 2) dims
  let C : TensorCode (ZMod 2) dims := ⊤
  have hdims : IsTensorDims dims := by
    rw [isTensorDims_iff, firstDim_of_pos _ (by decide), lastDim_of_pos _ (by decide)]
    exact ⟨by decide, by decide, fun i ↦ by fin_cases i <;> decide,
      fun i ↦ by fin_cases i <;> decide⟩
  have hpos := dims_pos hdims
  have htot : totalDim dims = 12 := by rw [totalDim_def]; decide
  have hn₁ : firstDim dims = 2 := by rw [firstDim_of_pos _ (by decide)]; decide
  have hn₃ : lastDim dims = 3 := by rw [lastDim_of_pos _ (by decide)]; decide
  have hm : ravagnaniStep dims = 6 := by rw [ravagnaniStep_def, htot, hn₁]
  have hδ1_set : firstDeltaSet dims = {0, 1} := by
    ext s; fin_cases s <;> simp [firstDeltaSet_def, dims]
  have hδ1 : (firstDeltaSet dims).card = 2 := by rw [hδ1_set]; decide
  have hD_card : 1 < (activeDelsarteSlots dims).card := Finset.one_lt_card.mpr
    ⟨0, mem_activeDelsarteSlots_iff.mpr (Or.inl (by decide)),
     1, mem_activeDelsarteSlots_iff.mpr (Or.inl (by decide)), by decide⟩
  have hfam_eq : delsarteAnticodes (ZMod 2) dims = A := by
    ext B; rw [mem_delsarteAnticodes_iff, mem_ravagnaniAnticodes_iff]; constructor
    · rintro ⟨p, hp, i, hip, W, rfl⟩
      have hp2 : p = 2 := by clear W hip; fin_cases p <;> simp_all [dims]
      subst hp2
      have hi : dims i = firstDim dims := by
        clear W; fin_cases i <;> [simp [dims]; simp [dims]; exact absurd rfl hip]
      exact ⟨i, hi, W, rfl⟩
    · rintro ⟨i, hi, W, rfl⟩
      exact ⟨2, by simp [dims], i,
        fun h ↦ by subst h; rw [hn₁, show dims 2 = 3 from rfl] at hi; exact absurd hi (by decide),
        W, rfl⟩
  have hPmax : ¬1 < (Finset.univ.filter fun s : Fin 3 ↦ lastDim dims = dims s).card := by
    rw [show Finset.univ.filter (fun s : Fin 3 ↦ lastDim dims = dims s) = {2} from by
      ext s; fin_cases s <;> simp [dims], Finset.card_singleton]; decide
  have hInZ : ∀ a, InZLat dims .D a ↔ InZLat dims .R a := fun a ↦ by
    have hPmax2 : ¬1 < (Finset.univ.filter fun s : Fin 3 ↦ dims 2 = dims s).card := by
      simpa [lastDim_of_pos dims (by decide)] using hPmax
    simp only [inZLat_D, inZLatD_iff, inZLatDAt_iff, inZLat_R, inZLatR_iff, inZLatRAt_iff,
      hδ1_set, Finset.mem_insert, Finset.mem_singleton]
    refine exists_congr fun i ↦ and_congr_left fun hall ↦ ?_
    fin_cases i <;> simp [hPmax2]
  have hnLat_eq : nLatD dims = nLatR dims := by
    ext a; simp only [mem_nLatD_iff, mem_nLatR_iff]
    have h := hInZ a; simp only [inZLat_D, inZLat_R] at h; rw [h]
  have hPred : ∀ a, RefinedZetaPred dims .D a ↔ RefinedZetaPred dims .R a := fun a ↦ by
    have hΔ : deltaDimSet dims = {2} := by
      rw [deltaDimSet_def, ite_eq_right hPmax]
      ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun ⟨s, hs, hsm⟩ ↦ by fin_cases s <;> simp_all [dims],
        fun hm ↦ ⟨0, by decide, by simpa [dims] using hm.symm⟩⟩
    rw [refinedZetaPred_D, refinedZetaPred_R, hΔ, hn₁]; simp
  have hnLatR_eq : nLatR dims = { ![1, 2, 3], ![2, 1, 3], fullTuple dims } := by
    ext a; simp only [mem_nLatR_iff, mem_nLatCl_iff, inZLatR_iff, inZLatRAt_iff, hδ1_set,
      Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨haCl, i, hi, hall⟩
      rcases hi with rfl | rfl
      · have h0 := haCl 0
        have h0' : a 0 = 1 ∨ a 0 = 2 := by change (1 : ℤ) ≤ a 0 ∧ a 0 ≤ 2 at h0; omega
        rcases h0' with h1 | h2
        · left; funext s; fin_cases s
          exacts [h1, hall 1 (by decide), hall 2 (by decide)]
        · right; right; funext s; rw [fullTuple_apply]; fin_cases s
          exacts [h2, hall 1 (by decide), hall 2 (by decide)]
      · have h1 := haCl 1
        have h1' : a 1 = 1 ∨ a 1 = 2 := by change (1 : ℤ) ≤ a 1 ∧ a 1 ≤ 2 at h1; omega
        rcases h1' with h1 | h2
        · right; left; funext s; fin_cases s
          exacts [hall 0 (by decide), h1, hall 2 (by decide)]
        · right; right; funext s; rw [fullTuple_apply]; fin_cases s
          exacts [hall 0 (by decide), h2, hall 2 (by decide)]
    · rintro (rfl | rfl | rfl)
      · exact ⟨fun s ↦ by fin_cases s <;> decide, 0, Or.inl rfl, fun s hs ↦ by
          fin_cases s <;> [exact absurd rfl hs; rfl; rfl]⟩
      · exact ⟨fun s ↦ by fin_cases s <;> decide, 1, Or.inr rfl, fun s hs ↦ by
          fin_cases s <;> [rfl; exact absurd rfl hs; rfl]⟩
      · exact ⟨fun s ↦ by rw [fullTuple_apply]; fin_cases s <;> decide,
          0, Or.inl rfl, fun s _ ↦ fullTuple_apply dims s⟩
  let _ : Fintype (TensorSpace (ZMod 2) dims) :=
    @Fintype.ofFinite _ (Module.finite_of_finite (ZMod 2))
  let lines (i : Fin 3) := Finset.univ.filter fun W : Submodule (ZMod 2) (Fin (dims i) → ZMod 2) ↦
    Module.finrank (ZMod 2) ↥W = 1
  let bad (i : Fin 3) (W : Submodule (ZMod 2) (Fin (dims i) → ZMod 2)) := Finset.univ.filter
    fun D : TensorCode (ZMod 2) dims ↦ D ≤ slotAnticode i W ∧ Module.finrank (ZMod 2) ↥D = 1
  let S (i : Fin 3) := (lines i).biUnion (bad i)
  have hslot_fin : ∀ {i : Fin 3}, dims i = 2 →
      ∀ W : Submodule (ZMod 2) (Fin (dims i) → ZMod 2),
        Module.finrank (ZMod 2) ↥(slotAnticode i W) = 6 * Module.finrank (ZMod 2) ↥W :=
    fun {i} hi W ↦ by
      rw [finrank_slotAnticode hpos i W, show totalDim dims / dims i = 6 by rw [htot, hi]]
  have hlines_c : ∀ {i : Fin 3}, dims i = 2 → (lines i).card = 3 := fun {i} hi ↦ by
    rw [Submodule.card_finrank_eq, Module.finrank_fin_fun, hi, ZMod.card, qBinom_one_right]; decide
  have hbad_disj : ∀ i : Fin 3, (↑(lines i) : Set _).PairwiseDisjoint (bad i) :=
    fun i W₁ hW₁ W₂ hW₂ hne ↦ Finset.disjoint_left.mpr fun D hD₁ hD₂ ↦ by
      simp only [Finset.mem_coe, lines, bad, Finset.mem_filter, Finset.mem_univ, true_and]
        at hW₁ hW₂ hD₁ hD₂
      have hinf : W₁ ⊓ W₂ = ⊥ := by_contra fun hb ↦ hne <| by
        have := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hb)
        exact (Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)).symm.trans
          (Submodule.eq_of_le_of_finrank_le inf_le_right (by omega))
      have := Submodule.finrank_mono ((le_inf hD₁.1 hD₂.1).trans
        ((slotAnticode_inf_same i W₁ W₂).trans (by rw [hinf, slotAnticode_bot_eq])).le)
      rw [finrank_bot] at this; omega
  have hbad_c : ∀ {i : Fin 3}, dims i = 2 → ∀ W ∈ lines i, (bad i W).card = 63 :=
    fun {i} hi W hW ↦ by
      have hW1 := (Finset.mem_filter.mp hW).2
      rw [show bad i W = Finset.univ.filter (fun D : TensorCode (ZMod 2) dims ↦
          D ≤ slotAnticode i W ∧ Module.finrank (ZMod 2) ↥D = 1) from rfl,
        Submodule.card_le_and_finrank_eq _ 1, hslot_fin hi W, hW1, ZMod.card, qBinom_one_right]
      norm_num
  have hcS : ∀ {i : Fin 3}, dims i = 2 → (S i).card = 189 := fun {i} hi ↦ by
    rw [Finset.card_biUnion (hbad_disj i), Finset.sum_congr rfl (g := fun _ ↦ 63) fun W hW ↦
      hbad_c hi W hW, Finset.sum_const, hlines_c hi]; decide
  have hcS01 : (S 0 ∩ S 1).card = 63 := by
    let bad01 (p : Submodule (ZMod 2) (Fin (dims 0) → ZMod 2) ×
        Submodule (ZMod 2) (Fin (dims 1) → ZMod 2)) := Finset.univ.filter fun D : TensorCode
      (ZMod 2) dims ↦ D ≤ slotAnticode 0 p.1 ⊓ slotAnticode 1 p.2 ∧ Module.finrank (ZMod 2) ↥D = 1
    have hS01 : S 0 ∩ S 1 = (lines 0 ×ˢ lines 1).biUnion bad01 := by
      ext D; simp only [Finset.mem_inter, S, Finset.mem_biUnion, Finset.mem_product, bad, bad01,
        Finset.mem_filter, Finset.mem_univ, true_and, le_inf_iff]
      exact ⟨fun ⟨⟨L, hL, hDL, h1⟩, ⟨M, hM, hDM, _⟩⟩ ↦ ⟨(L, M), ⟨hL, hM⟩, ⟨hDL, hDM⟩, h1⟩,
        fun ⟨⟨L, M⟩, ⟨hL, hM⟩, ⟨hDL, hDM⟩, h1⟩ ↦ ⟨⟨L, hL, hDL, h1⟩, ⟨M, hM, hDM, h1⟩⟩⟩
    rw [hS01, Finset.card_biUnion fun ⟨L₁, M₁⟩ h₁ ⟨L₂, M₂⟩ h₂ hne ↦ Finset.disjoint_left.mpr
        fun D hD₁ hD₂ ↦ by
      simp only [Finset.mem_coe, Finset.mem_product, bad01, Finset.mem_filter, Finset.mem_univ,
        true_and, le_inf_iff] at h₁ h₂ hD₁ hD₂
      rcases ne_or_eq L₁ L₂ with hL | rfl
      · exact Finset.disjoint_left.mp (hbad_disj 0 h₁.1 h₂.1 hL)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD₁.1.1, hD₁.2⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD₂.1.1, hD₂.2⟩)
      · exact Finset.disjoint_left.mp (hbad_disj 1 h₁.2 h₂.2 fun h ↦ hne (Prod.ext rfl h))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD₁.1.2, hD₁.2⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD₂.1.2, hD₂.2⟩)]
    rw [Finset.sum_congr (g := fun _ ↦ 7) rfl (fun ⟨L, M⟩ hp ↦ by
        rcases Finset.mem_product.mp hp with ⟨hL, hM⟩
        simp only [lines, Finset.mem_filter, Finset.mem_univ, true_and] at hL hM
        have hdim3 : Module.finrank (ZMod 2) ↥(slotAnticode 0 L ⊓ slotAnticode 1 M) = 3 := by
          rw [slotAnticode_def, slotAnticode_def, closureSubspace_inf, finrank_closureSubspace,
            Fin.prod_univ_three]
          have h0 : (if h : (0 : Fin 3) = 0 then L.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
                (finCongr (congrArg dims h))).toLinearMap else ⊤) ⊓
              (if h : (0 : Fin 3) = 1 then M.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
                (finCongr (congrArg dims h))).toLinearMap else ⊤) = L := by
            rw [dite_eq_left rfl, dite_eq_right (by decide), inf_top_eq, slotTuple_map_self _ rfl]
          have h1 : (if h : (1 : Fin 3) = 0 then L.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
                (finCongr (congrArg dims h))).toLinearMap else ⊤) ⊓
              (if h : (1 : Fin 3) = 1 then M.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
                (finCongr (congrArg dims h))).toLinearMap else ⊤) = M := by
            rw [dite_eq_right (by decide), dite_eq_left rfl, top_inf_eq, slotTuple_map_self _ rfl]
          have h2 : (if h : (2 : Fin 3) = 0 then L.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
                (finCongr (congrArg dims h))).toLinearMap else ⊤) ⊓
              (if h : (2 : Fin 3) = 1 then M.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
                (finCongr (congrArg dims h))).toLinearMap else ⊤) = ⊤ := by
            rw [dite_eq_right (by decide), dite_eq_right (by decide), top_inf_eq]
          rw [h0, h1, h2, hL, hM, finrank_top, Module.finrank_fin_fun]; decide
        rw [Submodule.card_le_and_finrank_eq _ 1, hdim3, ZMod.card, qBinom_one_right]; decide),
      Finset.sum_const, Finset.card_product, hlines_c rfl, hlines_c rfl]; decide
  let allLines := Finset.univ.filter fun D : TensorCode (ZMod 2) dims ↦
    Module.finrank (ZMod 2) ↥D = 1
  have hall_card : allLines.card = 4095 := by
    rw [Submodule.card_finrank_eq, finrank_tensorSpace, htot, ZMod.card, qBinom_one_right]; norm_num
  have hS_sub : ∀ i, S i ⊆ allLines := fun i D hD ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (Finset.mem_filter.mp (Finset.mem_biUnion.mp hD).choose_spec.2).2.2⟩
  have hbm_slot : ∀ {i : Fin 3}, dims i = 2 → ∀ W ∈ lines i,
      binomMomentAt C (slotAnticode i W) 1 = 63 ∧ weightDistAt A C (slotAnticode i W) 1 = 63 :=
    fun {i} hi W hW ↦ by
      have hW1 := (Finset.mem_filter.mp hW).2
      have hBdim : Module.finrank (ZMod 2) ↥(slotAnticode i W) = 6 := by rw [hslot_fin hi W, hW1]
      have hbm : binomMomentAt C (slotAnticode i W) 1 = 63 := by
        rw [binomMomentAt_apply, top_inf_eq, hBdim, ZMod.card, qBinom_one_right]; norm_num
      have hwd : weightDistAt A C (slotAnticode i W) 1 = 63 := by
        rw [weightDistAt_def, show { D : TensorCode (ZMod 2) dims | D ≤ C ⊓ slotAnticode i W ∧
            Module.finrank (ZMod 2) ↥D = 1 ∧ ∀ B' ∈ A, D ≤ B' → B' ≤ slotAnticode i W →
            B' = slotAnticode i W } = ((bad i W : Finset _) : Set _) by
          ext D; simp only [Set.mem_ofPred_eq, Finset.mem_coe, bad, Finset.mem_filter,
            Finset.mem_univ, true_and, top_inf_eq, C]
          refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hDW, hD1⟩ ↦ ⟨hDW, hD1, fun B' hB'A hDB' hB'W ↦ ?_⟩⟩
          obtain ⟨k, hk, W', rfl⟩ := mem_ravagnaniAnticodes_iff.mp hB'A
          have h1 : 1 ≤ Module.finrank (ZMod 2) ↥(slotAnticode k W') :=
            hD1 ▸ Submodule.finrank_mono hDB'
          have hle : Module.finrank (ZMod 2) ↥(slotAnticode k W') ≤ 6 :=
            hBdim ▸ Submodule.finrank_mono hB'W
          rw [hslot_fin (hk.trans hn₁) W'] at h1 hle
          exact Submodule.eq_of_le_of_finrank_eq hB'W
            (by rw [hslot_fin (hk.trans hn₁) W', hBdim]; omega),
          Set.ncard_coe_finset, hbad_c hi W hW]; norm_num
      exact ⟨hbm, hwd⟩
  have href_slot : ∀ {i : Fin 3}, dims i = 2 →
      refinedAnticodesOfDist (ZMod 2) dims .R (ravagnaniTupleAt dims i 1) =
        (lines i).image (slotAnticode i) := fun {i} hi ↦ by
    ext B; simp only [mem_refinedAnticodesOfDist_iff, RefinedKind.toAnticodeKind_R,
      anticodeFamily_R, Finset.mem_image, lines, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hBR, hdd⟩; obtain ⟨k, hk, W, rfl⟩ := mem_ravagnaniAnticodes_iff.mp hBR
      have hne : slotAnticode (Fq := ZMod 2) (dims := dims) k W ≠ ⊥ := fun hbot ↦ by
        have h0 := congrFun hdd i; rw [hbot, dimDist_bot, zeroTuple_apply, ravagnaniTupleAt_self]
          at h0; omega
      have hdd' : dimDist (slotAnticode k W) =
          ravagnaniTupleAt dims k (Module.finrank (ZMod 2) ↥W) := by
        rw [slotAnticode_def] at hne ⊢; rw [dimDist_closureSubspace_of_ne_bot hne]; funext ℓ
        rcases eq_or_ne ℓ k with rfl | hℓ
        · rw [ravagnaniTupleAt_self, dite_eq_left rfl, slotTuple_map_self _ rfl]
        · rw [ravagnaniTupleAt_of_ne dims hℓ, dite_eq_right hℓ, finrank_top, Module.finrank_fin_fun]
      have hki : k = i := by_contra fun hne_ki ↦ by
        have h1 := congrFun (hdd'.symm.trans hdd) i
        rw [ravagnaniTupleAt_of_ne dims (Ne.symm hne_ki), ravagnaniTupleAt_self, hi] at h1; omega
      subst hki; have hW1 := congrFun (hdd'.symm.trans hdd) k
      rw [ravagnaniTupleAt_self, ravagnaniTupleAt_self] at hW1
      exact ⟨W, by omega, rfl⟩
    · rintro ⟨W, hW1, rfl⟩
      have hne : slotAnticode (Fq := ZMod 2) (dims := dims) i W ≠ ⊥ :=
        mt (slotAnticode_eq_bot_iff hpos).mp fun hbot ↦ by rw [hbot, finrank_bot] at hW1; omega
      refine ⟨mem_ravagnaniAnticodes_iff.mpr ⟨i, hi.trans hn₁.symm, W, rfl⟩, ?_⟩
      rw [slotAnticode_def] at hne ⊢; rw [dimDist_closureSubspace_of_ne_bot hne]; funext ℓ
      rcases eq_or_ne ℓ i with rfl | hℓ
      · rw [ravagnaniTupleAt_self, dite_eq_left rfl, slotTuple_map_self _ rfl, hW1]; rfl
      · rw [ravagnaniTupleAt_of_ne dims hℓ, dite_eq_right hℓ, finrank_top, Module.finrank_fin_fun]
  have href_123_bm : refinedBinomMoment .R C 1 ![1, 2, 3] = 189 := by
    rw [show (![1, 2, 3] : ZTuple 3) = ravagnaniTupleAt dims 0 1 from by
        funext s; fin_cases s <;> simp [ravagnaniTupleAt_self, ravagnaniTupleAt_of_ne, dims],
      refinedBinomMoment_def, href_slot rfl,
      Finset.sum_image fun _ _ _ _ h ↦ slotAnticode_inj hpos 0 h,
      Finset.sum_congr rfl (g := fun _ ↦ (63 : ℚ)) fun W hW ↦ (hbm_slot rfl W hW).1,
      Finset.sum_const, hlines_c rfl]; norm_num
  have href_123_wd : refinedWeightDist .R C 1 ![1, 2, 3] = 189 := by
    rw [show (![1, 2, 3] : ZTuple 3) = ravagnaniTupleAt dims 0 1 from by
        funext s; fin_cases s <;> simp [ravagnaniTupleAt_self, ravagnaniTupleAt_of_ne, dims],
      refinedWeightDist_def, RefinedKind.toAnticodeKind_R, anticodeFamily_R, href_slot rfl,
      Finset.sum_image fun _ _ _ _ h ↦ slotAnticode_inj hpos 0 h,
      Finset.sum_congr rfl (g := fun _ ↦ (63 : ℚ)) fun W hW ↦ (hbm_slot rfl W hW).2,
      Finset.sum_const, hlines_c rfl]; norm_num
  have href_213_bm : refinedBinomMoment .R C 1 ![2, 1, 3] = 189 := by
    rw [show (![2, 1, 3] : ZTuple 3) = ravagnaniTupleAt dims 1 1 from by
        funext s; fin_cases s <;> simp [ravagnaniTupleAt_self, ravagnaniTupleAt_of_ne, dims],
      refinedBinomMoment_def, href_slot rfl,
      Finset.sum_image fun _ _ _ _ h ↦ slotAnticode_inj hpos 1 h,
      Finset.sum_congr rfl (g := fun _ ↦ (63 : ℚ)) fun W hW ↦ (hbm_slot rfl W hW).1,
      Finset.sum_const, hlines_c rfl]; norm_num
  have href_213_wd : refinedWeightDist .R C 1 ![2, 1, 3] = 189 := by
    rw [show (![2, 1, 3] : ZTuple 3) = ravagnaniTupleAt dims 1 1 from by
        funext s; fin_cases s <;> simp [ravagnaniTupleAt_self, ravagnaniTupleAt_of_ne, dims],
      refinedWeightDist_def, RefinedKind.toAnticodeKind_R, anticodeFamily_R, href_slot rfl,
      Finset.sum_image fun _ _ _ _ h ↦ slotAnticode_inj hpos 1 h,
      Finset.sum_congr rfl (g := fun _ ↦ (63 : ℚ)) fun W hW ↦ (hbm_slot rfl W hW).2,
      Finset.sum_const, hlines_c rfl]; norm_num
  have hpart6 : anticodesOfDim A 6 =
      (lines 0).image (slotAnticode 0) ∪ (lines 1).image (slotAnticode 1) := by
    ext B; simp only [mem_anticodesOfDim_iff, Finset.mem_union, Finset.mem_image, lines,
      Finset.mem_filter, Finset.mem_univ, true_and]; constructor
    · rintro ⟨hBA, hdim⟩; obtain ⟨i, hi, W, rfl⟩ := mem_ravagnaniAnticodes_iff.mp hBA
      rw [hslot_fin (hi.trans hn₁) W] at hdim
      have hW1 : Module.finrank (ZMod 2) ↥W = 1 :=
        mul_left_cancel₀ (by decide : (6 : ℕ) ≠ 0) (hdim.trans (mul_one 6).symm)
      fin_cases i
      exacts [Or.inl ⟨W, hW1, rfl⟩, Or.inr ⟨W, hW1, rfl⟩, absurd hi (by simp [dims])]
    · rintro (⟨W, hW, rfl⟩ | ⟨W, hW, rfl⟩) <;> exact ⟨mem_ravagnaniAnticodes_iff.mpr
        ⟨_, by simp [dims], W, rfl⟩, by rw [hslot_fin rfl W, hW]⟩
  have hdisj6 : Disjoint ((lines 0).image (slotAnticode 0)) ((lines 1).image (slotAnticode 1)) :=
    Finset.disjoint_left.mpr fun B h0 h1 ↦ by
      obtain ⟨W₀, hW₀, rfl⟩ := Finset.mem_image.mp h0; obtain ⟨W₁, _, heq⟩ := Finset.mem_image.mp h1
      have hW1 := (Finset.mem_filter.mp hW₀).2
      rcases slotAnticode_eq_slotAnticode_of_ne hpos (by decide : (0 : Fin 3) ≠ 1) heq.symm with
        ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [rw [finrank_bot] at hW1;
          rw [finrank_top, Module.finrank_fin_fun] at hW1] <;> simp_all [dims]
  have hB6 : binomMoment A C 1 6 = 378 := by
    rw [binomMoment_def, hpart6, Finset.sum_union hdisj6,
      Finset.sum_image fun _ _ _ _ h ↦ slotAnticode_inj hpos 0 h,
      Finset.sum_image fun _ _ _ _ h ↦ slotAnticode_inj hpos 1 h,
      Finset.sum_congr rfl (g := fun _ ↦ (63 : ℚ)) fun W hW ↦ (hbm_slot rfl W hW).1,
      Finset.sum_congr rfl (g := fun _ ↦ (63 : ℚ)) fun W hW ↦ (hbm_slot rfl W hW).1,
      Finset.sum_const, Finset.sum_const, hlines_c rfl, hlines_c rfl]; norm_num
  have hW6 : weightDist A C 1 6 = 378 := by
    rw [weightDist_def, hpart6, Finset.sum_union hdisj6,
      Finset.sum_image fun _ _ _ _ h ↦ slotAnticode_inj hpos 0 h,
      Finset.sum_image fun _ _ _ _ h ↦ slotAnticode_inj hpos 1 h,
      Finset.sum_congr rfl (g := fun _ ↦ (63 : ℚ)) fun W hW ↦ (hbm_slot rfl W hW).2,
      Finset.sum_congr rfl (g := fun _ ↦ (63 : ℚ)) fun W hW ↦ (hbm_slot rfl W hW).2,
      Finset.sum_const, Finset.sum_const, hlines_c rfl, hlines_c rfl]; norm_num
  have htop_mem : (⊤ : TensorCode (ZMod 2) dims) ∈ A := mem_ravagnaniAnticodes_iff.mpr
    ⟨0, hn₁.symm, ⊤, (slotAnticode_eq_top_iff hpos).mpr rfl⟩
  have hA12 : anticodesOfDim A 12 = {⊤} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨mem_anticodesOfDim_iff.mpr ⟨htop_mem, by rw [finrank_top, finrank_tensorSpace, htot]⟩,
      fun B hB ↦ Submodule.eq_top_of_finrank_eq
        (by rw [finrank_tensorSpace, htot, (mem_anticodesOfDim_iff.mp hB).2])⟩
  have hB12 : binomMoment A C 1 12 = 4095 := by
    rw [binomMoment_def, hA12, Finset.sum_singleton, binomMomentAt_apply, inf_top_eq,
      finrank_top, finrank_tensorSpace, htot, ZMod.card, qBinom_one_right]; norm_num
  have hgood : allLines \ (S 0 ∪ S 1) = Finset.univ.filter fun D : TensorCode (ZMod 2) dims ↦
      D ≤ C ⊓ ⊤ ∧ Module.finrank (ZMod 2) ↥D = 1 ∧ ∀ B' ∈ A, D ≤ B' → B' ≤ ⊤ → B' = ⊤ := by
    ext D; simp only [allLines, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, S, Finset.mem_biUnion, bad, lines, top_inf_eq, C]; constructor
    · rintro ⟨hD1, hnot⟩; refine ⟨le_top, hD1, fun B' hB'A hDB' _ ↦ ?_⟩
      rcases mem_ravagnaniAnticodes_iff.mp hB'A with ⟨i, hi, W, rfl⟩
      have hi01 : i = 0 ∨ i = 1 := by
        fin_cases i; exacts [Or.inl rfl, Or.inr rfl, absurd hi (by simp [dims])]
      have hWp : 1 ≤ Module.finrank (ZMod 2) ↥W := by_contra fun h0 ↦ by
        have := Submodule.finrank_mono (hDB'.trans (by rw [Submodule.finrank_eq_zero.mp
          (by omega : Module.finrank (ZMod 2) ↥W = 0), slotAnticode_bot_eq]))
        rw [finrank_bot] at this; omega
      have hW_le : Module.finrank (ZMod 2) ↥W ≤ 2 := by
        have := Submodule.finrank_le W; rw [Module.finrank_fin_fun] at this
        rcases hi01 with rfl | rfl <;> exact this
      rcases eq_or_lt_of_le hW_le with hW2 | _
      · rcases hi01 with rfl | rfl <;> exact (slotAnticode_eq_top_iff hpos).mpr
          (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hW2))
      · exfalso; apply hnot; rcases hi01 with rfl | rfl
        exacts [Or.inl ⟨W, by omega, hDB', hD1⟩, Or.inr ⟨W, by omega, hDB', hD1⟩]
    · rintro ⟨_, hD1, hall⟩; refine ⟨hD1, ?_⟩
      have hbad : ∀ i : Fin 3, dims i = 2 → ∀ W : Submodule (ZMod 2) (Fin (dims i) → ZMod 2),
          Module.finrank (ZMod 2) ↥W = 1 → D ≤ slotAnticode i W → False := fun i hi W hW hDW ↦ by
        have hdim := congrArg (fun V : TensorCode (ZMod 2) dims ↦ Module.finrank (ZMod 2) ↥V)
          (hall _ (mem_ravagnaniAnticodes_iff.mpr ⟨i, by rw [hi, hn₁], W, rfl⟩) hDW le_top)
        rw [hslot_fin hi W, hW, finrank_top, finrank_tensorSpace, htot] at hdim; simp at hdim
      rintro (⟨L, hL, hDL, _⟩ | ⟨M, hM, hDM, _⟩)
      exacts [hbad 0 rfl L hL hDL, hbad 1 rfl M hM hDM]
  have hcUnion : (S 0 ∪ S 1).card = 315 := by
    have := Finset.card_union_add_card_inter (S 0) (S 1)
    rw [hcS rfl, hcS rfl, hcS01] at this; omega
  have hW12 : weightDist A C 1 12 = 3780 := by
    rw [weightDist_def, hA12, Finset.sum_singleton, weightDistAt_def,
      show { D : TensorCode (ZMod 2) dims | D ≤ C ⊓ ⊤ ∧ Module.finrank (ZMod 2) ↥D = 1 ∧
        ∀ B' ∈ A, D ≤ B' → B' ≤ ⊤ → B' = ⊤ } = ((allLines \ (S 0 ∪ S 1) : Finset _) : Set _) by
          rw [hgood]; ext D; simp,
      Set.ncard_coe_finset, Finset.card_sdiff_of_subset (Finset.union_subset (hS_sub 0) (hS_sub 1)),
      hall_card, hcUnion]; norm_num
  have hzero : ∀ a : ℕ, a ≠ 6 → a ≠ 12 → binomMoment A C 1 a = 0 ∧ weightDist A C 1 a = 0 :=
    fun a ha6 ha12 ↦ by
      by_cases ha0 : a = 0
      · subst ha0
        have hlt0 : 0 < ravagnaniWeight C 1 := by rw [ravagnaniWeight_top_one hdims, hm]; decide
        exact ⟨binomMoment_eq_zero_of_lt_tensorWeight A C (ravagnaniWeight_def C 1 ▸ hlt0),
          weightDist_eq_zero_of_lt_tensorWeight A C (ravagnaniWeight_def C 1 ▸ hlt0)⟩
      · by_cases ha_gt : 12 < a
        · have hemp : anticodesOfDim A a = ∅ := Finset.eq_empty_of_forall_notMem fun B hB ↦ by
            have hle := Submodule.finrank_le B
            rw [finrank_tensorSpace, htot] at hle
            rw [(mem_anticodesOfDim_iff.mp hB).2] at hle; omega
          exact ⟨by rw [binomMoment_def, hemp, Finset.sum_empty],
            by rw [weightDist_def, hemp, Finset.sum_empty]⟩
        · have hnd : ¬totalDim dims ∣ a * firstDim dims := by
            rw [htot, hn₁]; rintro ⟨k, hk⟩
            have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by rw [hk0, mul_zero] at hk; omega
            have hk_lt : k < 3 := by nlinarith
            interval_cases k <;> omega
          exact ⟨binomMoment_ravagnani_eq_zero hdims C 1 hnd,
            weightDist_ravagnani_eq_zero hdims C 1 hnd⟩
  have hfilt12 : (nLat dims .R).filter (fun x ↦ tupleProd x = ((12 : ℕ) : ℤ)) =
      {fullTuple dims} := by
    rw [nLat_R, hnLatR_eq]
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hp⟩
      · exfalso; revert hp; rw [tupleProd_def, Fin.prod_univ_three]; decide
      · exfalso; revert hp; rw [tupleProd_def, Fin.prod_univ_three]; decide
      · rfl
    · rintro rfl; exact ⟨Or.inr (Or.inr rfl), by
        rw [tupleProd_def, Fin.prod_univ_three]; simp [dims]⟩
  have href_top_bm : refinedBinomMoment .R C 1 (fullTuple dims) = 4095 := by
    have h := binomMoment_eq_sum_refinedBinomMoment hdims .R C 1 (a := 12) (by decide)
    rw [hfilt12, Finset.sum_singleton, RefinedKind.toAnticodeKind_R, anticodeFamily_R] at h
    exact h.symm.trans hB12
  have href_top_wd : refinedWeightDist .R C 1 (fullTuple dims) = 3780 := by
    have h := weightDist_eq_sum_refinedWeightDist hdims .R C 1 (a := 12) (by decide)
    rw [hfilt12, Finset.sum_singleton, RefinedKind.toAnticodeKind_R, anticodeFamily_R] at h
    exact h.symm.trans hW12
  exact ⟨hdims, hδ1, hD_card, hfam_eq, hnLat_eq, hnLatR_eq, hInZ, hPred, hB6, hW6, hB12, hW12,
    hzero, href_123_bm, href_123_wd, href_213_bm, href_213_wd, href_top_bm, href_top_wd⟩

private lemma refined_D_eq_R_223 :
    let dims : Fin 3 → ℕ := ![2, 2, 3]
    let C : TensorCode (ZMod 2) dims := ⊤
    (∀ a, refinedBinomMoment .D C 1 a = refinedBinomMoment .R C 1 a) ∧
    (∀ a, refinedWeightDist .D C 1 a = refinedWeightDist .R C 1 a) ∧
    (∀ a, refinedNormMoment .D C 1 a = refinedNormMoment .R C 1 a) ∧
    refinedWeightEnum .D C 1 = refinedWeightEnum .R C 1 ∧
    refinedZeta .D C 1 = refinedZeta .R C 1 ∧
    (∀ q a, refinedVarphi q dims .D a = refinedVarphi q dims .R a) := by
  obtain ⟨_, _, _, hfam, hnlat, _, hInZ, hPred, _⟩ := values_223
  exact refined_D_eq_R_of_bridge hfam hnlat hInZ hPred ⊤ 1

private lemma poly_coe_sum_rd {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R) :
    ((∑ i ∈ s, f i : Polynomial R) : PowerSeries R) = ∑ i ∈ s, (f i : PowerSeries R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coe_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coe_add, ih]

private lemma normBinomMoment_R_223_6 :
    normBinomMoment .R (⊤ : TensorCode (ZMod 2) ![2, 2, 3]) 1 6 = 4095 := by
  let dims : Fin 3 → ℕ := ![2, 2, 3]; let C : TensorCode (ZMod 2) dims := ⊤
  obtain ⟨hdims, _⟩ := values_223
  have htot : totalDim dims = 12 := by rw [totalDim_def]; decide
  have hn₁ : firstDim dims = 2 := by rw [firstDim_of_pos _ (by decide)]; decide
  have hm : ravagnaniStep dims = 6 := by rw [ravagnaniStep_def, htot, hn₁]
  have hwt1 : ravagnaniWeight C 1 = 6 := by rw [ravagnaniWeight_top_one hdims, hm]
  have hgt : (totalDim dims : ℤ) - (tensorWeight (anticodeFamily (ZMod 2) dims .R) C 1 : ℤ) -
      (dualTensorWeight (anticodeFamily (ZMod 2) dims .R) (dualCode C) 1 : ℤ) < 6 := by
    rw [htot, anticodeFamily_R, ← ravagnaniWeight_def, hwt1, dualTensorWeight_ravagnani_eq,
      dualCode_top, ravagnaniWeight_bot_one, htot, hm]; decide
  rw [normBinomMoment_of_gt_of_pred .R C 1 (by decide) hgt
      ((anticodeZetaPred_R_iff_ravagnaniStep_dvd hdims C 1 6).mpr (hm ▸ dvd_rfl)),
    ZMod.card 2, finrank_top, finrank_tensorSpace, htot, anticodeFamily_R,
    ← ravagnaniWeight_def, hwt1]
  norm_num [intQBinom_def, Finset.prod_range_one]

/-- Multi-slot counterexample refuting `prop:BaWb`(1)–(2) (`L1103–1104`) on
$\mathbb{F}_2^2 \otimes \mathbb{F}_2^2 \otimes \mathbb{F}_2^3$ ($|\delta_1| = 2$,
$\mathcal{C} = \mathbb{F}_2^{12}$, $j = 1$) in both the literal TeX form, the swap-repaired form
with $|\delta_1|$, and the unmultiplied single-slot form. -/
theorem counterexample_prop_BaWb_multi_slot_R :
    let dims : Fin 3 → ℕ := ![2, 2, 3]
    let A := ravagnaniAnticodes (ZMod 2) dims
    let C : TensorCode (ZMod 2) dims := ⊤
    IsTensorDims dims ∧ (firstDeltaSet dims).card = 2 ∧
      binomMoment A C 1 12 = 4095 ∧ weightDist A C 1 12 = 3780 ∧
      (∑ b ∈ Finset.range 13, weightDist A C 1 b * ((firstDeltaSet dims).card : ℚ) *
        (qBinom (Fintype.card (ZMod 2)) (firstDim dims - 12 * firstDim dims / totalDim dims)
          ((12 - b) * firstDim dims / totalDim dims) : ℚ)) = 7560 ∧
      (∑ b ∈ Finset.range 13, weightDist A C 1 b * ((firstDeltaSet dims).card : ℚ) *
        (qBinom (Fintype.card (ZMod 2)) (firstDim dims - b * firstDim dims / totalDim dims)
          ((12 - b) * firstDim dims / totalDim dims) : ℚ)) = 8316 ∧
      (∑ b ∈ Finset.range 13, weightDist A C 1 b *
        (qBinom (Fintype.card (ZMod 2)) (firstDim dims - b * firstDim dims / totalDim dims)
          ((12 - b) * firstDim dims / totalDim dims) : ℚ)) = 4158 ∧
      (∑ a ∈ Finset.range 13, binomMoment A C 1 a * ((firstDeltaSet dims).card : ℚ) *
        (qBinom (Fintype.card (ZMod 2)) (firstDim dims - 12 * firstDim dims / totalDim dims)
          ((12 - a) * firstDim dims / totalDim dims) : ℚ) *
        (-1 : ℚ) ^ ((12 - a) * firstDim dims / totalDim dims) *
        (Fintype.card (ZMod 2) : ℚ) ^
          (((12 - a) * firstDim dims / totalDim dims).choose 2)) = 8190 ∧
      (∑ a ∈ Finset.range 13, binomMoment A C 1 a * ((firstDeltaSet dims).card : ℚ) *
        (qBinom (Fintype.card (ZMod 2)) (firstDim dims - a * firstDim dims / totalDim dims)
          ((12 - a) * firstDim dims / totalDim dims) : ℚ) *
        (-1 : ℚ) ^ ((12 - a) * firstDim dims / totalDim dims) *
        (Fintype.card (ZMod 2) : ℚ) ^
          (((12 - a) * firstDim dims / totalDim dims).choose 2)) = 7434 ∧
      (∑ a ∈ Finset.range 13, binomMoment A C 1 a *
        (qBinom (Fintype.card (ZMod 2)) (firstDim dims - a * firstDim dims / totalDim dims)
          ((12 - a) * firstDim dims / totalDim dims) : ℚ) *
        (-1 : ℚ) ^ ((12 - a) * firstDim dims / totalDim dims) *
        (Fintype.card (ZMod 2) : ℚ) ^
          (((12 - a) * firstDim dims / totalDim dims).choose 2)) = 3717 ∧
      binomMoment A C 1 12 ≠ 7560 ∧ binomMoment A C 1 12 ≠ 8316 ∧
      binomMoment A C 1 12 ≠ 4158 ∧ weightDist A C 1 12 ≠ 8190 ∧
      weightDist A C 1 12 ≠ 7434 ∧ weightDist A C 1 12 ≠ 3717 := by
  let dims : Fin 3 → ℕ := ![2, 2, 3]; let A := ravagnaniAnticodes (ZMod 2) dims
  let C : TensorCode (ZMod 2) dims := ⊤
  obtain ⟨hdims, hδ1, _, _, _, _, _, _, hB6, hW6, hB12, hW12, hzero, _⟩ := values_223
  have htot : totalDim dims = 12 := by rw [totalDim_def]; decide
  have hn₁ : firstDim dims = 2 := by rw [firstDim_of_pos _ (by decide)]; decide
  have hsum13 : ∀ f : ℕ → ℚ, (∀ x ∈ Finset.range 13, x ≠ 6 → x ≠ 12 → f x = 0) →
      ∑ x ∈ Finset.range 13, f x = f 6 + f 12 := fun f hf ↦ by
    rw [← Finset.add_sum_erase (Finset.range 13) f (by decide : 6 ∈ Finset.range 13),
      ← Finset.add_sum_erase ((Finset.range 13).erase 6) f (by decide : 12 ∈ _),
      Finset.sum_eq_zero fun x hx ↦ by
        have h1 := Finset.mem_erase.mp hx; have h2 := Finset.mem_erase.mp h1.2
        exact hf x h2.2 h2.1 h1.1, add_zero]
  have hs1 : (∑ b ∈ Finset.range 13, weightDist A C 1 b * ((firstDeltaSet dims).card : ℚ) *
      (qBinom (Fintype.card (ZMod 2)) (firstDim dims - 12 * firstDim dims / totalDim dims)
        ((12 - b) * firstDim dims / totalDim dims) : ℚ)) = 7560 := by
    rw [hsum13 _ fun b _ hb6 hb12 ↦ by rw [(hzero b hb6 hb12).2, zero_mul, zero_mul]]
    rw [hW6, hW12, hδ1, hn₁, htot, ZMod.card 2,
      show 2 - 12 * 2 / 12 = 0 by decide, show (12 - 6) * 2 / 12 = 1 by decide,
      show (12 - 12) * 2 / 12 = 0 by decide, qBinom_eq_zero_of_lt _ (by decide : 0 < 1),
      qBinom_zero_right]; norm_num
  have hs2 : (∑ b ∈ Finset.range 13, weightDist A C 1 b * ((firstDeltaSet dims).card : ℚ) *
      (qBinom (Fintype.card (ZMod 2)) (firstDim dims - b * firstDim dims / totalDim dims)
        ((12 - b) * firstDim dims / totalDim dims) : ℚ)) = 8316 := by
    rw [hsum13 _ fun b _ hb6 hb12 ↦ by rw [(hzero b hb6 hb12).2, zero_mul, zero_mul]]
    rw [hW6, hW12, hδ1, hn₁, htot, ZMod.card 2,
      show 2 - 6 * 2 / 12 = 1 by decide, show (12 - 6) * 2 / 12 = 1 by decide,
      show 2 - 12 * 2 / 12 = 0 by decide, show (12 - 12) * 2 / 12 = 0 by decide,
      qBinom_self, qBinom_zero_right]; norm_num
  have hs3 : (∑ b ∈ Finset.range 13, weightDist A C 1 b *
      (qBinom (Fintype.card (ZMod 2)) (firstDim dims - b * firstDim dims / totalDim dims)
        ((12 - b) * firstDim dims / totalDim dims) : ℚ)) = 4158 := by
    rw [hsum13 _ fun b _ hb6 hb12 ↦ by rw [(hzero b hb6 hb12).2, zero_mul]]
    rw [hW6, hW12, hn₁, htot, ZMod.card 2,
      show 2 - 6 * 2 / 12 = 1 by decide, show (12 - 6) * 2 / 12 = 1 by decide,
      show 2 - 12 * 2 / 12 = 0 by decide, show (12 - 12) * 2 / 12 = 0 by decide,
      qBinom_self, qBinom_zero_right]; norm_num
  have hs4 : (∑ a ∈ Finset.range 13, binomMoment A C 1 a * ((firstDeltaSet dims).card : ℚ) *
      (qBinom (Fintype.card (ZMod 2)) (firstDim dims - 12 * firstDim dims / totalDim dims)
        ((12 - a) * firstDim dims / totalDim dims) : ℚ) *
      (-1 : ℚ) ^ ((12 - a) * firstDim dims / totalDim dims) *
      (Fintype.card (ZMod 2) : ℚ) ^
        (((12 - a) * firstDim dims / totalDim dims).choose 2)) = 8190 := by
    rw [hsum13 _ fun a _ ha6 ha12 ↦ by rw [(hzero a ha6 ha12).1]; ring]
    rw [hB6, hB12, hδ1, hn₁, htot, ZMod.card 2,
      show 2 - 12 * 2 / 12 = 0 by decide, show (12 - 6) * 2 / 12 = 1 by decide,
      show (12 - 12) * 2 / 12 = 0 by decide, qBinom_eq_zero_of_lt _ (by decide : 0 < 1),
      qBinom_zero_right]; norm_num
  have hs5 : (∑ a ∈ Finset.range 13, binomMoment A C 1 a * ((firstDeltaSet dims).card : ℚ) *
      (qBinom (Fintype.card (ZMod 2)) (firstDim dims - a * firstDim dims / totalDim dims)
        ((12 - a) * firstDim dims / totalDim dims) : ℚ) *
      (-1 : ℚ) ^ ((12 - a) * firstDim dims / totalDim dims) *
      (Fintype.card (ZMod 2) : ℚ) ^
        (((12 - a) * firstDim dims / totalDim dims).choose 2)) = 7434 := by
    rw [hsum13 _ fun a _ ha6 ha12 ↦ by rw [(hzero a ha6 ha12).1]; ring]
    rw [hB6, hB12, hδ1, hn₁, htot, ZMod.card 2,
      show 2 - 6 * 2 / 12 = 1 by decide, show (12 - 6) * 2 / 12 = 1 by decide,
      show 2 - 12 * 2 / 12 = 0 by decide, show (12 - 12) * 2 / 12 = 0 by decide,
      qBinom_self, qBinom_zero_right]; norm_num
  have hs6 : (∑ a ∈ Finset.range 13, binomMoment A C 1 a *
      (qBinom (Fintype.card (ZMod 2)) (firstDim dims - a * firstDim dims / totalDim dims)
        ((12 - a) * firstDim dims / totalDim dims) : ℚ) *
      (-1 : ℚ) ^ ((12 - a) * firstDim dims / totalDim dims) *
      (Fintype.card (ZMod 2) : ℚ) ^
        (((12 - a) * firstDim dims / totalDim dims).choose 2)) = 3717 := by
    rw [hsum13 _ fun a _ ha6 ha12 ↦ by rw [(hzero a ha6 ha12).1]; ring]
    rw [hB6, hB12, hn₁, htot, ZMod.card 2,
      show 2 - 6 * 2 / 12 = 1 by decide, show (12 - 6) * 2 / 12 = 1 by decide,
      show 2 - 12 * 2 / 12 = 0 by decide, show (12 - 12) * 2 / 12 = 0 by decide,
      qBinom_self, qBinom_zero_right]; norm_num
  exact ⟨hdims, hδ1, hB12, hW12, hs1, hs2, hs3, hs4, hs5, hs6,
    by rw [hB12]; norm_num, by rw [hB12]; norm_num, by rw [hB12]; norm_num,
    by rw [hW12]; norm_num, by rw [hW12]; norm_num, by rw [hW12]; norm_num⟩

/-- Multi-slot counterexample refuting `prop:varphi` (`L1157`) when $|\delta_1| > 1$: on
$\mathbb{F}_2^2 \otimes \mathbb{F}_2^2 \otimes \mathbb{F}_2^3$ ($\mathcal{C} = \mathbb{F}_2^{12}$,
$j = 1$), evaluating the weight enumerator at $(1, 1)$ gives `4158`, whereas evaluating the
`T^{n - t_1^R}` coefficient of $Z_{\mathcal{C}}^{(\mathrm{R}, 1)} \varphi_{n_1}$ gives `4095`. -/
theorem counterexample_prop_varphi_multi_slot_R :
    let dims : Fin 3 → ℕ := ![2, 2, 3]
    let A := ravagnaniAnticodes (ZMod 2) dims
    let C : TensorCode (ZMod 2) dims := ⊤
    IsTensorDims dims ∧ (firstDeltaSet dims).card = 2 ∧
      totalDim dims - ravagnaniWeight C 1 = 6 ∧
      (MvPolynomial.eval fun _ ↦ (1 : ℚ)) (weightEnumerator A C 1) = 4158 ∧
      (MvPolynomial.eval fun _ ↦ (1 : ℚ))
        (PowerSeries.coeff (totalDim dims - ravagnaniWeight C 1)
          (PowerSeries.map MvPolynomial.C (tensorZeta .R C 1) *
            (((varphiPoly (Fintype.card (ZMod 2) : ℚ) (firstDim dims)
                (MvPolynomial.X 0 ^ ravagnaniStep dims)
                (MvPolynomial.X 1 ^ ravagnaniStep dims)).comp
              (Polynomial.X ^ ravagnaniStep dims) :
              Polynomial (MvPolynomial (Fin 2) ℚ)) :
              PowerSeries (MvPolynomial (Fin 2) ℚ)))) = 4095 ∧
      (4095 : ℚ) ≠ 4158 := by
  obtain ⟨hdims, hδ1, hlhs, _, _⟩ := counterexample_thm_Wbern_multi_slot
  let dims : Fin 3 → ℕ := ![2, 2, 3]; let C : TensorCode (ZMod 2) dims := ⊤
  have htot : totalDim dims = 12 := by rw [totalDim_def]; decide
  have hn₁ : firstDim dims = 2 := by rw [firstDim_of_pos _ (by decide)]; decide
  have hm : ravagnaniStep dims = 6 := by rw [ravagnaniStep_def, htot, hn₁]
  have hwt1 : ravagnaniWeight C 1 = 6 := by rw [ravagnaniWeight_top_one hdims, hm]
  have hdeg : totalDim dims - ravagnaniWeight C 1 = 6 := by rw [htot, hwt1]
  let Xm : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 6
  let Ym : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1 ^ 6
  have hcomp : (varphiPoly (2 : ℚ) 2 Xm Ym).comp (Polynomial.X ^ 6) =
      ∑ b ∈ Finset.range 3,
        Polynomial.C (qBernsteinEval (MvPolynomial.C 2) 2 b Xm Ym) *
          Polynomial.X ^ ((2 - b) * 6) := by
    rw [varphiPoly_def, Polynomial.sum_comp]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, ← pow_mul, mul_comm 6]
  have hrhs : (MvPolynomial.eval fun _ ↦ (1 : ℚ))
      (PowerSeries.coeff (totalDim dims - ravagnaniWeight C 1)
        (PowerSeries.map MvPolynomial.C (tensorZeta .R C 1) *
          (((varphiPoly (Fintype.card (ZMod 2) : ℚ) (firstDim dims)
              (MvPolynomial.X 0 ^ ravagnaniStep dims)
              (MvPolynomial.X 1 ^ ravagnaniStep dims)).comp
            (Polynomial.X ^ ravagnaniStep dims) :
            Polynomial (MvPolynomial (Fin 2) ℚ)) :
            PowerSeries (MvPolynomial (Fin 2) ℚ)))) = 4095 := by
    rw [hdeg, ZMod.card 2, hn₁, hm]; change (MvPolynomial.eval fun _ ↦ (1 : ℚ))
      (PowerSeries.coeff 6 (PowerSeries.map MvPolynomial.C (tensorZeta .R C 1) *
        (((varphiPoly (2 : ℚ) 2 Xm Ym).comp (Polynomial.X ^ 6) :
          Polynomial (MvPolynomial (Fin 2) ℚ)) :
          PowerSeries (MvPolynomial (Fin 2) ℚ)))) = 4095
    rw [hcomp, poly_coe_sum_rd, Finset.mul_sum, map_sum, map_sum, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have hcoeff : ∀ b, PowerSeries.coeff 6
        (PowerSeries.map MvPolynomial.C (tensorZeta .R C 1) *
          ((Polynomial.C (qBernsteinEval (MvPolynomial.C (2 : ℚ)) 2 b Xm Ym) *
            Polynomial.X ^ ((2 - b) * 6) : Polynomial (MvPolynomial (Fin 2) ℚ)) :
            PowerSeries (MvPolynomial (Fin 2) ℚ))) =
        if (2 - b) * 6 ≤ 6 then MvPolynomial.C (normBinomMoment .R C 1
            ((6 - (2 - b) * 6 : ℕ) : ℤ)) * qBernsteinEval (MvPolynomial.C (2 : ℚ)) 2 b Xm Ym
          else 0 := fun b ↦ by
      rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
        show PowerSeries.map MvPolynomial.C (tensorZeta .R C 1) *
              (PowerSeries.C (qBernsteinEval (MvPolynomial.C (2 : ℚ)) 2 b Xm Ym) *
                PowerSeries.X ^ ((2 - b) * 6)) =
            PowerSeries.C (qBernsteinEval (MvPolynomial.C (2 : ℚ)) 2 b Xm Ym) *
              (PowerSeries.X ^ ((2 - b) * 6) *
                PowerSeries.map MvPolynomial.C (tensorZeta .R C 1)) by ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      split_ifs with hle
      · rw [PowerSeries.coeff_map, coeff_tensorZeta, mul_comm]
      · rw [mul_zero]
    rw [hcoeff 0, hcoeff 1, hcoeff 2, ite_eq_right (by decide), ite_eq_left (by decide),
      ite_eq_left (by decide), map_zero, zero_add, map_mul, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_C]
    have hq1 : (MvPolynomial.eval fun _ ↦ (1 : ℚ))
        (qBernsteinEval (MvPolynomial.C (2 : ℚ)) 2 1 Xm Ym) = 0 := by
      simp [qBernsteinEval_def, Xm, Ym]
    have hq2 : (MvPolynomial.eval fun _ ↦ (1 : ℚ))
        (qBernsteinEval (MvPolynomial.C (2 : ℚ)) 2 2 Xm Ym) = 1 := by
      simp [qBernsteinEval_def, Xm, Ym]
    rw [hq1, hq2, mul_zero, zero_add, mul_one,
      show ((6 - (2 - 2) * 6 : ℕ) : ℤ) = 6 by decide, normBinomMoment_R_223_6]
  exact ⟨hdims, hδ1, hdeg, hlhs, hrhs, by norm_num⟩

/-- Multi-slot counterexample refuting `Corollary L1320` (`L1323`) when $|\delta_1| > 1$: on
$\mathbb{F}_2^2 \otimes \mathbb{F}_2^2 \otimes \mathbb{F}_2^3$ ($\mathcal{C} = \mathbb{F}_2^{12}$,
$j = 1$), evaluating $\mathcal{W}_{\mathcal{C}}^{(\mathrm{R}, 1)}(1, 1)$ gives `4158`, whereas
evaluating the $\beta$-basis sum for any $\rho : \mathbb{N}$ at $(1, 1)$ gives `4095`. -/
theorem counterexample_cor_1320_multi_slot_R :
    let dims : Fin 3 → ℕ := ![2, 2, 3]
    let C : TensorCode (ZMod 2) dims := ⊤
    IsTensorDims dims ∧ (firstDeltaSet dims).card = 2 ∧
      (MvPolynomial.eval fun _ ↦ (1 : ℚ))
        (weightEnumerator (ravagnaniAnticodes (ZMod 2) dims) C 1) = 4158 ∧
      (∀ ρ : ℕ, (MvPolynomial.eval fun _ ↦ (1 : ℚ))
        (∑ a ∈ Finset.range (firstDim dims - ravagnaniWeight C 1 / ravagnaniStep dims + 1),
          MvPolynomial.C (betaCoeff C 1 ρ a) *
            tbmdWeightEnum (Fintype.card (ZMod 2) : ℚ) dims ρ 1
              (ravagnaniWeight C 1 / ravagnaniStep dims + a)) = 4095) ∧
      (4095 : ℚ) ≠ 4158 := by
  obtain ⟨hdims, hδ1, hlhs, _, _⟩ := counterexample_thm_Wbern_multi_slot
  let dims : Fin 3 → ℕ := ![2, 2, 3]; let C : TensorCode (ZMod 2) dims := ⊤
  have htot : totalDim dims = 12 := by rw [totalDim_def]; decide
  have hn₁ : firstDim dims = 2 := by rw [firstDim_of_pos _ (by decide)]; decide
  have hm : ravagnaniStep dims = 6 := by rw [ravagnaniStep_def, htot, hn₁]
  have hwt1 : ravagnaniWeight C 1 = 6 := by rw [ravagnaniWeight_top_one hdims, hm]
  have hjk : 1 ≤ Module.finrank (ZMod 2) ↥C := by
    rw [finrank_top, finrank_tensorSpace, htot]; decide
  refine ⟨hdims, hδ1, hlhs, fun ρ ↦ ?_, by norm_num⟩
  have hconv : betaCoeff C 1 ρ 0 * tbmdNormMoment 2 ![2, 2, 3] ρ 1 1 +
      betaCoeff C 1 ρ 1 * tbmdNormMoment 2 ![2, 2, 3] ρ 1 0 = 4095 := by
    have hc := congrArg (PowerSeries.coeff 6) (tensorZeta_eq_tbmdZeta_mul_beta hdims C hjk ρ)
    rw [coeff_tensorZeta, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      show Finset.range 7 = {0, 1, 2, 3, 4, 5, 6} by decide] at hc
    simp only [coeff_tbmdZeta, ZMod.card 2, PowerSeries.coeff_mk] at hc
    rw [show ((2 : ℕ) : ℚ) = 2 by norm_num] at hc
    have hm' : ravagnaniStep ![2, 2, 3] = 6 := hm
    rw [hm'] at hc
    have hsplit : (∑ i ∈ ({0, 1, 2, 3, 4, 5, 6} : Finset ℕ),
        (if (6 : ℕ) = 0 then tbmdNormMoment 2 ![2, 2, 3] ρ 1 (i : ℤ)
          else if 6 ∣ i then tbmdNormMoment 2 ![2, 2, 3] ρ 1 ((i / 6 : ℕ) : ℤ) else 0) *
        (if 6 ∣ 6 - i then betaCoeff C 1 ρ ((6 - i) / 6) else 0)) =
        tbmdNormMoment 2 ![2, 2, 3] ρ 1 0 * betaCoeff C 1 ρ 1 +
          tbmdNormMoment 2 ![2, 2, 3] ρ 1 1 * betaCoeff C 1 ρ 0 := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num
    rw [hsplit] at hc
    have hnm6 : normBinomMoment .R C 1 (6 : ℕ) = 4095 := normBinomMoment_R_223_6
    linarith [hnm6, hc]
  rw [hwt1, hm, hn₁, ZMod.card 2, show ((2 : ℕ) : ℚ) = 2 by norm_num,
    show 2 - 6 / 6 + 1 = 2 by decide, show 6 / 6 = 1 by decide,
    map_sum, Finset.sum_range_succ, Finset.sum_range_one, map_mul, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_C, tbmdWeightEnum_def, tbmdWeightEnum_def, hn₁, hm, map_sum, map_sum,
    show 2 - (1 + 0) + 1 = 2 by decide, show 2 - (1 + 1) + 1 = 1 by decide,
    Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_one]
  simp only [zero_add, show (1 + 1 : ℕ) = 2 from rfl]
  simp only [map_mul, MvPolynomial.eval_C, qBernsteinEval_def, map_pow, map_sub,
    MvPolynomial.eval_X, one_pow, mul_one, Nat.sub_self, Finset.range_zero, Finset.prod_empty,
    qBinom_self, map_one, show (2 - 1 : ℕ) = 1 from rfl, Finset.range_one, Finset.prod_singleton,
    pow_zero, sub_self, mul_zero]
  norm_num; exact hconv

/-- Multi-slot counterexample refuting `thm:BaWbcl`(1)–(2) (`L1481–1482`, `L1513`) for both
$\mathrm{R}$ and $\mathrm{D}$ on $\mathbb{F}_2^2 \otimes \mathbb{F}_2^2 \otimes \mathbb{F}_2^3$
($\mathcal{C} = \mathbb{F}_2^{12}$, $j = 1$) at $\mathfrak{a} = \mathfrak{n} = (2, 2, 3)$. -/
theorem counterexample_thm_BaWbcl_multi_slot :
    let dims : Fin 3 → ℕ := ![2, 2, 3]
    let C : TensorCode (ZMod 2) dims := ⊤
    IsTensorDims dims ∧ (firstDeltaSet dims).card = 2 ∧ 1 < (activeDelsarteSlots dims).card ∧
      refinedBinomMoment .R C 1 (fullTuple dims) = 4095 ∧
      (∑ b' ∈ (nLatR dims).filter (· ≤ fullTuple dims),
        refinedWeightDist .R C 1 b' *
          ∏ i : Fin 3,
            (qBinom (Fintype.card (ZMod 2)) (dims i - (b' i).toNat)
              ((fullTuple dims i - b' i).toNat) : ℚ)) = 4158 ∧
      refinedWeightDist .R C 1 (fullTuple dims) = 3780 ∧
      (∑ a' ∈ (nLatR dims).filter (· ≤ fullTuple dims),
        refinedBinomMoment .R C 1 a' *
          ∏ i : Fin 3,
            ((-1 : ℚ) ^ ((fullTuple dims i - a' i).toNat) *
              (Fintype.card (ZMod 2) : ℚ) ^ (((fullTuple dims i - a' i).toNat).choose 2) *
              (qBinom (Fintype.card (ZMod 2)) (dims i - (a' i).toNat)
                ((fullTuple dims i - a' i).toNat) : ℚ))) = 3717 ∧
      refinedBinomMoment .D C 1 (fullTuple dims) = 4095 ∧
      (∑ b' ∈ (nLatD dims).filter (· ≤ fullTuple dims),
        refinedWeightDist .D C 1 b' *
          ∏ i : Fin 3,
            (qBinom (Fintype.card (ZMod 2)) (dims i - (b' i).toNat)
              ((fullTuple dims i - b' i).toNat) : ℚ)) = 4158 ∧
      refinedWeightDist .D C 1 (fullTuple dims) = 3780 ∧
      (∑ a' ∈ (nLatD dims).filter (· ≤ fullTuple dims),
        refinedBinomMoment .D C 1 a' *
          ∏ i : Fin 3,
            ((-1 : ℚ) ^ ((fullTuple dims i - a' i).toNat) *
              (Fintype.card (ZMod 2) : ℚ) ^ (((fullTuple dims i - a' i).toNat).choose 2) *
              (qBinom (Fintype.card (ZMod 2)) (dims i - (a' i).toNat)
                ((fullTuple dims i - a' i).toNat) : ℚ))) = 3717 ∧
      (4095 : ℚ) ≠ 4158 ∧ (3780 : ℚ) ≠ 3717 := by
  let dims : Fin 3 → ℕ := ![2, 2, 3]; let C : TensorCode (ZMod 2) dims := ⊤
  obtain ⟨hdims, hδ1, hD_card, _, hnLat_eq, hnLatR_eq, _, _, _, _, _, _, _,
    hbm123, hwd123, hbm213, hwd213, hbm_top, hwd_top⟩ := values_223
  obtain ⟨hbmDR, hwdDR, _⟩ := refined_D_eq_R_223
  have hfilt : (nLatR dims).filter (· ≤ fullTuple dims) =
      { ![1, 2, 3], ![2, 1, 3], fullTuple dims } := by
    rw [hnLatR_eq]; exact Finset.filter_true_of_mem fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · intro i; fin_cases i <;> simp [dims, fullTuple_apply]
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · intro i; fin_cases i <;> simp [dims, fullTuple_apply]
        · rw [Finset.mem_singleton.mp hx]
  have hne1 : (![1, 2, 3] : ZTuple 3) ∉ ({ ![2, 1, 3], fullTuple dims } : Finset (ZTuple 3)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ by have := congrFun h 0; revert this; decide,
      fun h ↦ by have := congrFun h 0; revert this; simp [dims, fullTuple_apply]⟩
  have hne2 : (![2, 1, 3] : ZTuple 3) ∉ ({fullTuple dims} : Finset (ZTuple 3)) := by
    simp only [Finset.mem_singleton]
    exact fun h ↦ by have := congrFun h 1; revert this; simp [dims, fullTuple_apply]
  have hr1 : (∑ b' ∈ (nLatR dims).filter (· ≤ fullTuple dims),
      refinedWeightDist .R C 1 b' *
        ∏ i : Fin 3,
          (qBinom (Fintype.card (ZMod 2)) (dims i - (b' i).toNat)
            ((fullTuple dims i - b' i).toNat) : ℚ)) = 4158 := by
    rw [hfilt, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton,
      Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_three, ZMod.card 2,
      hwd123, hwd213, hwd_top]
    simp [dims, fullTuple_apply, qBinom_self]; norm_num
  have hr2 : (∑ a' ∈ (nLatR dims).filter (· ≤ fullTuple dims),
      refinedBinomMoment .R C 1 a' *
        ∏ i : Fin 3,
          ((-1 : ℚ) ^ ((fullTuple dims i - a' i).toNat) *
            (Fintype.card (ZMod 2) : ℚ) ^ (((fullTuple dims i - a' i).toNat).choose 2) *
            (qBinom (Fintype.card (ZMod 2)) (dims i - (a' i).toNat)
              ((fullTuple dims i - a' i).toNat) : ℚ))) = 3717 := by
    rw [hfilt, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton,
      Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_three, ZMod.card 2,
      hbm123, hbm213, hbm_top]
    simp [dims, fullTuple_apply, qBinom_self]; norm_num
  have hd1 : (∑ b' ∈ (nLatD dims).filter (· ≤ fullTuple dims),
      refinedWeightDist .D C 1 b' *
        ∏ i : Fin 3,
          (qBinom (Fintype.card (ZMod 2)) (dims i - (b' i).toNat)
            ((fullTuple dims i - b' i).toNat) : ℚ)) = 4158 := by
    rw [hnLat_eq]; exact (Finset.sum_congr rfl fun b' _ ↦ by rw [hwdDR b']).trans hr1
  have hd2 : (∑ a' ∈ (nLatD dims).filter (· ≤ fullTuple dims),
      refinedBinomMoment .D C 1 a' *
        ∏ i : Fin 3,
          ((-1 : ℚ) ^ ((fullTuple dims i - a' i).toNat) *
            (Fintype.card (ZMod 2) : ℚ) ^ (((fullTuple dims i - a' i).toNat).choose 2) *
            (qBinom (Fintype.card (ZMod 2)) (dims i - (a' i).toNat)
              ((fullTuple dims i - a' i).toNat) : ℚ))) = 3717 := by
    rw [hnLat_eq]; exact (Finset.sum_congr rfl fun a' _ ↦ by rw [hbmDR a']).trans hr2
  exact ⟨hdims, hδ1, hD_card, hbm_top, hr1, hwd_top, hr2,
    (hbmDR _).trans hbm_top, hd1, (hwdDR _).trans hwd_top, hd2, by norm_num, by norm_num⟩

/-- Multi-slot counterexample showing `prop:WclB` (`L1581`) fails for $\mathrm{D}$ when
`(activeDelsarteSlots dims).card > 1` on
$\mathbb{F}_2^2 \otimes \mathbb{F}_2^2 \otimes \mathbb{F}_2^3$ ($\mathcal{C} = \mathbb{F}_2^{12}$,
$j = 1$): `4158 ≠ 4095`. -/
theorem counterexample_prop_WclB_multi_slot_D :
    let dims : Fin 3 → ℕ := ![2, 2, 3]
    let C : TensorCode (ZMod 2) dims := ⊤
    IsTensorDims dims ∧ 1 < (activeDelsarteSlots dims).card ∧
      (MvPolynomial.eval fun _ ↦ (1 : ℚ)) (refinedWeightEnum .D C 1) = 4158 ∧
      (MvPolynomial.eval fun _ ↦ (1 : ℚ))
        (∑ a ∈ (nLatD dims).filter
            (fun a ↦ (tensorWeight (delsarteAnticodes (ZMod 2) dims) C 1 : ℤ) ≤ tupleProd a),
          MvPolynomial.C (refinedNormMoment .D C 1 a) *
            ∏ i : Fin 3,
              qBernsteinEval (MvPolynomial.C (Fintype.card (ZMod 2) : ℚ)) (dims i) (a i).toNat
                (MvPolynomial.X (Sum.inl i)) (MvPolynomial.X (Sum.inr i))) = 4095 ∧
      (4158 : ℚ) ≠ 4095 := by
  obtain ⟨_, _, hD_card, hfam, hnLat, _⟩ := values_223
  obtain ⟨_, _, hnmDR, hweDR, _⟩ := refined_D_eq_R_223
  obtain ⟨hdims, _, hlhs, hrhs, hne⟩ := counterexample_prop_WclB_multi_slot_R
  refine ⟨hdims, hD_card, by rw [hweDR, hlhs], ?_, hne⟩
  simpa only [hnLat, hfam, hnmDR] using hrhs

/-- Multi-slot counterexample refuting `prop:varphicl` (`L1616`) for both $\mathrm{R}$ and
$\mathrm{D}$ when multiple active coordinate slots exist on $\mathbb{F}_2^2 \otimes \mathbb{F}_2^2
\otimes \mathbb{F}_2^3$ ($\mathcal{C} = \mathbb{F}_2^{12}$, $j = 1$): evaluating both sides at
$(1, 1)$ gives `4095 ≠ 4158`. -/
theorem counterexample_prop_varphicl_multi_slot :
    let dims : Fin 3 → ℕ := ![2, 2, 3]
    let C : TensorCode (ZMod 2) dims := ⊤
    IsTensorDims dims ∧ (firstDeltaSet dims).card = 2 ∧ 1 < (activeDelsarteSlots dims).card ∧
      (MvPolynomial.eval fun _ ↦ (1 : ℚ)) (refinedWeightEnum .R C 1) = 4158 ∧
      (MvPolynomial.eval fun _ ↦ (1 : ℚ))
        (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm dims)
          (MvPowerSeries.map (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 3 ⊕ Fin 3) ℚ)
              (refinedZeta .R C 1) *
            (refinedVarphi (Fintype.card (ZMod 2) : ℚ) dims .R dims :
              MvPowerSeries (Fin 3) (MvPolynomial (Fin 3 ⊕ Fin 3) ℚ)))) = 4095 ∧
      (MvPolynomial.eval fun _ ↦ (1 : ℚ)) (refinedWeightEnum .D C 1) = 4158 ∧
      (MvPolynomial.eval fun _ ↦ (1 : ℚ))
        (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm dims)
          (MvPowerSeries.map (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 3 ⊕ Fin 3) ℚ)
              (refinedZeta .D C 1) *
            (refinedVarphi (Fintype.card (ZMod 2) : ℚ) dims .D dims :
              MvPowerSeries (Fin 3) (MvPolynomial (Fin 3 ⊕ Fin 3) ℚ)))) = 4095 ∧
      (4095 : ℚ) ≠ 4158 := by
  let dims : Fin 3 → ℕ := ![2, 2, 3]; let C : TensorCode (ZMod 2) dims := ⊤
  obtain ⟨hdims, hδ1, hD_card, _, _, hnLatR_eq, _⟩ := values_223
  obtain ⟨_, _, _, hweDR, hζDR, hφDR⟩ := refined_D_eq_R_223
  obtain ⟨_, _, hlhsR, hrhsR, _⟩ := counterexample_prop_WclB_multi_slot_R
  have hsuppR : ∀ b ∈ nLat dims .R, InZLat dims .R b ∧ RefinedZetaPred dims .R b := fun b hb ↦ by
    rw [nLat_R] at hb
    refine ⟨(inZLat_R dims b).mpr (mem_nLatR_iff.mp hb).2, ?_⟩
    rw [refinedZetaPred_R, show firstDim dims = 2 by rw [firstDim_of_pos _ (by decide)]; decide,
      show totalDim dims = 12 by rw [totalDim_def]; decide]
    rw [hnLatR_eq] at hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · rw [tupleProd_def, Fin.prod_univ_three]; decide
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · rw [tupleProd_def, Fin.prod_univ_three]; decide
      · rw [Finset.mem_singleton.mp hb, tupleProd_def, Fin.prod_univ_three]; simp
  have hcoeffR := congrArg (MvPolynomial.eval fun _ ↦ (1 : ℚ))
    (coeff_mul_refinedVarphi_eq .R C 1 hsuppR)
  simp only [RefinedKind.toAnticodeKind_R, anticodeFamily_R, nLat_R] at hcoeffR
  have hrhsR' : (MvPolynomial.eval fun _ ↦ (1 : ℚ))
      (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm dims)
        (MvPowerSeries.map (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 3 ⊕ Fin 3) ℚ)
            (refinedZeta .R C 1) *
          (refinedVarphi (Fintype.card (ZMod 2) : ℚ) dims .R dims :
            MvPowerSeries (Fin 3) (MvPolynomial (Fin 3 ⊕ Fin 3) ℚ)))) = 4095 :=
    hcoeffR.trans hrhsR
  refine ⟨hdims, hδ1, hD_card, hlhsR, hrhsR', hweDR.symm ▸ hlhsR, ?_, by norm_num⟩
  rw [hζDR, hφDR]; exact hrhsR'

/-! ### Concrete Separation Witnesses and Counterexamples (`sec:TMRD`) -/

private theorem isTensorDims_pair {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : IsTensorDims ![a, b] := by
  rw [isTensorDims_iff, firstDim_of_pos ![a, b] (by decide), lastDim_of_pos ![a, b] (by decide)]
  exact ⟨le_rfl, ha, fun i ↦ by fin_cases i <;> simp [hab], fun i ↦ by fin_cases i <;> simp [hab]⟩

private def pairIdx {a b : ℕ} (x : Fin a) (y : Fin b) : ∀ i : Fin 2, Fin (![a, b] i)
  | 0 => x | 1 => y

private noncomputable def basisTensorTwo (a b : ℕ) (x : Fin a) (y : Fin b) :
    TensorSpace (ZMod 2) ![a, b] := ⨂ₜ[ZMod 2] i : Fin 2, Pi.single (pairIdx x y i) (1 : ZMod 2)

private theorem piFunEquiv_basisTensorTwo (a b : ℕ) (x : Fin a) (y : Fin b)
    (p : ∀ i : Fin 2, Fin (![a, b] i)) : PiTensorProduct.piFunEquiv (R := ZMod 2)
      (fun i : Fin 2 ↦ Fin (![a, b] i)) (basisTensorTwo a b x y) p =
      if p = pairIdx x y then 1 else 0 := by
  rw [basisTensorTwo, PiTensorProduct.piFunEquiv_tprod_eq_coordSegreMap,
    PiTensorProduct.coordSegreMap_apply, Fin.prod_univ_two]
  by_cases hp : p = pairIdx x y
  · subst hp
    rw [Pi.single_eq_same, Pi.single_eq_same, mul_one, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
    rcases not_forall.mp (mt funext hp) with ⟨j, hj⟩
    fin_cases j <;> [refine mul_eq_zero_of_left ?_ _; refine mul_eq_zero_of_right _ ?_] <;>
      exact Pi.single_eq_of_ne (M := fun _ ↦ ZMod 2) hj 1

private theorem basisTensorTwo_ne_zero (a b : ℕ) (x : Fin a) (y : Fin b) :
    basisTensorTwo a b x y ≠ 0 := fun h0 ↦ by
  have hv := congrFun (congrArg (PiTensorProduct.piFunEquiv (R := ZMod 2)
    (fun i : Fin 2 ↦ Fin (![a, b] i))) h0) (pairIdx x y)
  rw [piFunEquiv_basisTensorTwo, map_zero, Pi.zero_apply] at hv; simp at hv

private theorem counterexample_dims_2_2 :
    IsTensorDims (![2, 2]) ∧ ravagnaniStep (![2, 2]) = 2 ∧ totalDim (![2, 2]) = 4 :=
  ⟨isTensorDims_pair le_rfl le_rfl,
    by rw [ravagnaniStep_def, totalDim_def, firstDim_of_pos (![2, 2]) (by decide)]; decide,
    by rw [totalDim_def]; decide⟩

private theorem ravagnaniWeight_one_eq_two_of_mem_basisTensorTwo
    {X : TensorCode (ZMod 2) ![2, 2]} {x y : Fin 2} (hmem : basisTensorTwo 2 2 x y ∈ X)
    (hdim : 1 ≤ Module.finrank (ZMod 2) ↥X) : ravagnaniWeight X 1 = 2 := by
  obtain ⟨hdims, hm_eq, _⟩ := counterexample_dims_2_2; have hne := basisTensorTwo_ne_zero 2 2 x y
  have hrk : PiTensorProduct.tensorRank (ZMod 2) (fun i : Fin 2 ↦ Fin (![2, 2] i) → ZMod 2)
      (basisTensorTwo 2 2 x y) ≤ 1 := by
    rw [PiTensorProduct.tensorRank_le_iff, PiTensorProduct.hasTensorRankAtMost_iff]
    exact ⟨fun _ i ↦ Pi.single (pairIdx x y i) 1, by simp [basisTensorTwo]⟩
  refine le_antisymm ?_ (by
    obtain ⟨q, hq⟩ := ravagnaniStep_dvd_ravagnaniWeight hdims X 1
    have := le_ravagnaniWeight X hdim; rw [hm_eq] at hq; omega)
  rw [ravagnaniWeight_one_dim_two hdims X ((Submodule.ne_bot_iff X).mpr ⟨_, hmem, hne⟩)]
  have hd1 : minRankDist X ≤ 1 := by
    rw [minRankDist_def]; refine (Nat.sInf_le ?_).trans hrk; exact ⟨_, hmem, hne, rfl⟩
  simpa using Nat.mul_le_mul_left 2 hd1

/-- Counterexample to the literal $k$ upper bound in $S_p(\mathcal{C}^\perp)$ in `thm:weiduality`
(`L545`): $\mathcal{C} = \langle e_0 \otimes e_0 \rangle \le \mathbb{F}_2^2 \otimes
\mathbb{F}_2^2$ at $p = 2$. -/
theorem counterexample_weiduality_typo_bound :
    ∃ C : TensorCode (ZMod 2) ![2, 2], IsTensorDims (![2, 2]) ∧ Module.finrank (ZMod 2) ↥C = 1 ∧
      (1 ≤ (2 : ℤ) ∧ (2 : ℤ) ≤ (ravagnaniStep (![2, 2]) : ℤ)) ∧
      { s : ℕ | ∃ i : ℤ, 1 ≤ (2 : ℤ) + i * (ravagnaniStep (![2, 2]) : ℤ) ∧
        (2 : ℤ) + i * (ravagnaniStep (![2, 2]) : ℤ) ≤ (Module.finrank (ZMod 2) ↥C : ℤ) ∧
        ravagnaniWeight (dualCode C) ((2 : ℤ) + i * (ravagnaniStep (![2, 2]) : ℤ)).toNat /
          ravagnaniStep (![2, 2]) = s } ≠ Set.Icc 1 (firstDim (![2, 2])) \
        weiPrimalBarSet C (2 + (Module.finrank (ZMod 2) ↥C : ℤ)) := by
  obtain ⟨hdims, hm_eq, hn_eq⟩ := counterexample_dims_2_2
  let C : TensorCode (ZMod 2) ![2, 2] := Submodule.span (ZMod 2) {basisTensorTwo 2 2 0 0}
  have hk : Module.finrank (ZMod 2) ↥C = 1 :=
    finrank_span_singleton (basisTensorTwo_ne_zero 2 2 0 0)
  refine ⟨C, hdims, hk, ⟨by decide, by rw [hm_eq]; decide⟩, fun hEq ↦ ?_⟩
  have hdual_dim : Module.finrank (ZMod 2) ↥(dualCode C) = 3 := by rw [finrank_dualCode, hn_eq, hk]
  have hmem_rhs : ravagnaniWeight (dualCode C) 2 / 2 ∈ Set.Icc 1 (firstDim (![2, 2])) \
      weiPrimalBarSet C (2 + (Module.finrank (ZMod 2) ↥C : ℤ)) := by
    rw [← weiDualSet_eq_diff_weiPrimalBarSet hdims C (by decide) (by rw [hm_eq]; decide),
      weiDualSet_def]
    exact ⟨0, by rw [hm_eq]; decide, by rw [hm_eq, hdual_dim]; decide, by rw [hm_eq]; rfl⟩
  rw [← hEq] at hmem_rhs; rcases hmem_rhs with ⟨i, h1, hle, -⟩; rw [hm_eq] at h1 hle; rw [hk] at hle
  omega

/-- Counterexample to the literal non-minimal statement of `lem:oldpaper2` (`L806–819`):
$\mathcal{C} = \langle e_0 \otimes e_0 + e_1 \otimes e_1 \rangle^\perp \le \mathbb{F}_2^2
\otimes \mathbb{F}_2^3$ at $j = 4$. -/
theorem counterexample_lem_oldpaper2 :
    ∃ C : TensorCode (ZMod 2) ![2, 3], IsTensorDims (![2, 3]) ∧ Module.finrank (ZMod 2) ↥C = 5 ∧
      Module.finrank (ZMod 2) ↥(dualCode C) = 1 ∧
      IsJTBMD (ravagnaniAnticodes (ZMod 2) ![2, 3]) C 4 ∧ ¬(4 > 5 + 1 - ravagnaniStep (![2, 3]) ∧
        ∀ γ, 1 ≤ γ → γ ≤ 5 / ravagnaniStep (![2, 3]) →
          ravagnaniWeight C (5 + 1 - γ * ravagnaniStep (![2, 3])) =
            totalDim (![2, 3]) - ravagnaniStep (![2, 3]) * γ) ∧
      ¬(∃ α, 1 ≤ α ∧ α ≤ 5 / ravagnaniStep (![2, 3]) ∧
        5 + 1 < 4 + (α + 1) * ravagnaniStep (![2, 3]) ∧
        4 + α * ravagnaniStep (![2, 3]) ≤ 5 + 1 ∧
        ravagnaniWeight (dualCode C) 1 = ravagnaniStep (![2, 3]) * (α + 1)) := by
  have hdims : IsTensorDims (![2, 3]) := isTensorDims_pair le_rfl (by decide)
  have hm_eq : ravagnaniStep (![2, 3]) = 3 := by
    rw [ravagnaniStep_def, totalDim_def, firstDim_of_pos (![2, 3]) (by decide)]; decide
  have hn_eq : totalDim (![2, 3]) = 6 := by rw [totalDim_def]; decide
  let e := PiTensorProduct.piFunEquiv (R := ZMod 2) (fun i : Fin 2 ↦ Fin ((![2, 3]) i))
  let v := basisTensorTwo 2 3 0 0 + basisTensorTwo 2 3 1 1
  let D : TensorCode (ZMod 2) ![2, 3] := Submodule.span (ZMod 2) {v}; let C := dualCode D
  have h00_11 : pairIdx (0 : Fin 2) (0 : Fin 3) ≠ pairIdx 1 1 := fun h ↦ by cases congrFun h 0
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hv0 := congrFun (congrArg e h0) (pairIdx (0 : Fin 2) (0 : Fin 3))
    rw [map_add, Pi.add_apply, map_zero, Pi.zero_apply] at hv0
    simp only [e, piFunEquiv_basisTensorTwo, ↓reduceIte, h00_11, add_zero] at hv0
    exact one_ne_zero hv0
  have hD_dim : Module.finrank (ZMod 2) ↥D = 1 := finrank_span_singleton hv_ne
  have hdualC : dualCode C = D := dualCode_dualCode D
  have hC_dim : Module.finrank (ZMod 2) ↥C = 5 := by rw [finrank_dualCode, hn_eq, hD_dim]
  have hdualC_dim : Module.finrank (ZMod 2) ↥(dualCode C) = 1 := by rw [hdualC, hD_dim]
  have hv_rank : 2 ≤ minRankDist D := by
    rw [minRankDist_def]; refine le_csInf ⟨_, v, Submodule.subset_span rfl, hv_ne, rfl⟩ ?_
    rintro d ⟨c, hcD, hc0, rfl⟩; obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hcD
    have ha : a = 1 := by fin_cases a <;> [exact absurd (zero_smul (ZMod 2) v) hc0; rfl]
    rw [ha, one_smul]; by_contra hlt; obtain ⟨f, hf⟩ := (PiTensorProduct.tensorRank_le_iff.trans
      PiTensorProduct.hasTensorRankAtMost_iff).mp (Nat.le_of_not_lt hlt)
    have h01_00 : pairIdx (0 : Fin 2) (1 : Fin 3) ≠ pairIdx 0 0 := fun h ↦ by cases congrFun h 1
    have h01_11 : pairIdx (0 : Fin 2) (1 : Fin 3) ≠ pairIdx 1 1 := fun h ↦ by cases congrFun h 0
    have hp00 := congrFun (congrArg e hf) (pairIdx (0 : Fin 2) (0 : Fin 3))
    have hp11 := congrFun (congrArg e hf) (pairIdx (1 : Fin 2) (1 : Fin 3))
    have hp01 := congrFun (congrArg e hf) (pairIdx (0 : Fin 2) (1 : Fin 3))
    simp only [v, map_add, Pi.add_apply, Fin.sum_univ_one, e, piFunEquiv_basisTensorTwo,
      PiTensorProduct.piFunEquiv_tprod_eq_coordSegreMap, PiTensorProduct.coordSegreMap_apply,
      Fin.prod_univ_two, h00_11, h00_11.symm, h01_00, h01_11, ↓reduceIte, add_zero, zero_add]
      at hp00 hp11 hp01
    change f (0 : Fin 1) 0 (0 : Fin 2) * f 0 1 (0 : Fin 3) = 1 at hp00
    change f (0 : Fin 1) 0 (1 : Fin 2) * f 0 1 (1 : Fin 3) = 1 at hp11
    change f (0 : Fin 1) 0 (0 : Fin 2) * f 0 1 (1 : Fin 3) = 0 at hp01
    rcases mul_eq_zero.mp hp01 with hz | hz <;>
      [rw [hz, zero_mul] at hp00; rw [hz, mul_zero] at hp11] <;> exact zero_ne_one ‹_›
  have hwD1 : ravagnaniWeight (dualCode C) 1 = 6 := by
    rw [hdualC]; refine le_antisymm ((ravagnaniWeight_le_totalDim_of_le_finrank hdims D
      (by rw [hD_dim])).trans_eq hn_eq) ?_
    rw [ravagnaniWeight_one_dim_two hdims D
      ((Submodule.ne_bot_iff D).mpr ⟨v, Submodule.subset_span rfl, hv_ne⟩)]
    simpa using Nat.mul_le_mul_left 3 hv_rank
  have htbmd4 : IsJTBMD (ravagnaniAnticodes (ZMod 2) ![2, 3]) C 4 := by
    rw [isJTBMD_iff, dualTensorWeight_ravagnani_eq, hn_eq, hwD1, ← ravagnaniWeight_def]
    have := le_ravagnaniWeight C (j := 4) (by rw [hC_dim]; decide); omega
  have hwC3 : ravagnaniWeight C 3 = 6 := by
    rcases ravagnaniWeight_dichotomy_of_isJTBMD_small_dual hdims (C := C) (j := 4) (by decide)
      (by rw [hdualC_dim]) (by rw [hdualC_dim, hm_eq]; decide) htbmd4 with
      ⟨_, hwd, _⟩ | ⟨α, hα1, hαub, _, hwd, hw1, _⟩
    · rw [hwD1, hm_eq] at hwd; omega
    · rw [hC_dim, hm_eq] at hαub; have hw := hw1 1 le_rfl hα1; rwa [hC_dim, hm_eq, hn_eq] at hw
  refine ⟨C, hdims, hC_dim, hdualC_dim, htbmd4, ?_, ?_⟩
  · rintro ⟨_, hfor⟩; have hw := hfor 1 le_rfl (by rw [hm_eq]); rw [hm_eq, hn_eq, hwC3] at hw; omega
  · rintro ⟨α, hα1, hαub, _, hle, _⟩; rw [hm_eq] at hαub hle; omega

/-- Separation witness (`L860–872`): $\mathcal{C} = \langle e_0 \otimes e_0 \rangle^\perp \le
\mathbb{F}_2^2 \otimes \mathbb{F}_2^2$ is $1$-TMRD but not $1$-TBMD. -/
theorem exists_oneTMRD_not_oneTBMD : ∃ C : TensorCode (ZMod 2) ![2, 2], IsTensorDims (![2, 2]) ∧
    1 ≤ Module.finrank (ZMod 2) ↥C ∧ IsJTMRD C 1 ∧
      ¬IsJTBMD (ravagnaniAnticodes (ZMod 2) ![2, 2]) C 1 := by
  obtain ⟨hdims, hm_eq, hn_eq⟩ := counterexample_dims_2_2
  let D : TensorCode (ZMod 2) ![2, 2] := Submodule.span (ZMod 2) {basisTensorTwo 2 2 0 0}
  let C := dualCode D; have hD_dim : Module.finrank (ZMod 2) ↥D = 1 :=
    finrank_span_singleton (basisTensorTwo_ne_zero 2 2 0 0)
  have hC_dim : Module.finrank (ZMod 2) ↥C = 3 := by rw [finrank_dualCode, hn_eq, hD_dim]
  have he01_C : basisTensorTwo 2 2 0 1 ∈ C := by
    rw [mem_dualCode_iff]; intro y hy; obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, basisTensorTwo, basisTensorTwo,
      tensorDot_tprod, Fin.prod_univ_two]
    have hdot1 : (Pi.single (0 : Fin 2) (1 : ZMod 2) ⬝ᵥ Pi.single 1 1) = 0 := by decide
    change a * ((Pi.single (0 : Fin 2) (1 : ZMod 2) ⬝ᵥ Pi.single 0 1) *
      (Pi.single (0 : Fin 2) (1 : ZMod 2) ⬝ᵥ Pi.single 1 1)) = 0; rw [hdot1, mul_zero, mul_zero]
  have hwC1 : ravagnaniWeight C 1 = 2 :=
    ravagnaniWeight_one_eq_two_of_mem_basisTensorTwo he01_C (by rw [hC_dim]; decide)
  have hwD1 : ravagnaniWeight (dualCode C) 1 = 2 := by
    rw [dualCode_dualCode D]
    exact ravagnaniWeight_one_eq_two_of_mem_basisTensorTwo
      (Submodule.subset_span rfl) (by rw [hD_dim])
  refine ⟨C, hdims, by rw [hC_dim]; decide, ?_, ?_⟩
  · rw [isJTMRD_iff, hwC1, hn_eq, hm_eq, hC_dim]; decide
  · rw [isJTBMD_iff, dualTensorWeight_ravagnani_eq, hn_eq, hwD1, ← ravagnaniWeight_def,
    hwC1]; decide

/-- Unconditional non-degenerate witness (`L856–858`): $\mathcal{C} = \langle e_0 \otimes e_0,
e_1 \otimes e_1 \rangle \le \mathbb{F}_2^2 \otimes \mathbb{F}_2^2$ has $\dim \mathcal{C} = 2$ and
is minimally $2$-TBMD with respect to $\mathcal{A}^{\mathrm{R}}$ (hence not $1$-TMRD). -/
theorem exists_minimallyJTBMD_two :
    ∃ C : TensorCode (ZMod 2) ![2, 2], IsTensorDims (![2, 2]) ∧
      2 ≤ Module.finrank (ZMod 2) ↥C ∧
      IsMinimallyJTBMD (ravagnaniAnticodes (ZMod 2) ![2, 2]) C 2 ∧
      ¬IsJTMRD C 1 := by
  obtain ⟨hdims, hm_eq, hn_eq⟩ := counterexample_dims_2_2
  let e := PiTensorProduct.piFunEquiv (R := ZMod 2) (fun i : Fin 2 ↦ Fin ((![2, 2]) i))
  let v00 := basisTensorTwo 2 2 0 0; let v11 := basisTensorTwo 2 2 1 1
  let v01 := basisTensorTwo 2 2 0 1; let v10 := basisTensorTwo 2 2 1 0
  let C : TensorCode (ZMod 2) ![2, 2] := Submodule.span (ZMod 2) {v00, v11}
  let D : TensorCode (ZMod 2) ![2, 2] := Submodule.span (ZMod 2) {v01, v10}
  have hpair_dim : ∀ x₀ y₀ x₁ y₁ : Fin 2, x₀ ≠ x₁ ∨ y₀ ≠ y₁ →
      Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2)
        {basisTensorTwo 2 2 x₀ y₀, basisTensorTwo 2 2 x₁ y₁}) = 2 := fun x₀ y₀ x₁ y₁ hne ↦ by
    have hneq : pairIdx x₀ y₀ ≠ pairIdx x₁ y₁ := fun h ↦ by
      rcases hne with h' | h' <;> [exact h' (congrFun h 0); exact h' (congrFun h 1)]
    rw [show ({basisTensorTwo 2 2 x₀ y₀, basisTensorTwo 2 2 x₁ y₁} : Set _) =
        Set.range ![basisTensorTwo 2 2 x₀ y₀, basisTensorTwo 2 2 x₁ y₁] by ext x; simp [or_comm],
      finrank_span_eq_card (Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_), Fintype.card_fin]
    rw [Fin.sum_univ_two] at hg
    have hp0 := congrFun (congrArg e hg) (pairIdx x₀ y₀)
    have hp1 := congrFun (congrArg e hg) (pairIdx x₁ y₁)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, map_zero, Pi.zero_apply, e, piFunEquiv_basisTensorTwo,
      ↓reduceIte, hneq, hneq.symm, mul_one, mul_zero, add_zero, zero_add] at hp0 hp1
    intro i; fin_cases i <;> [exact hp0; exact hp1]
  have hC_dim : Module.finrank (ZMod 2) ↥C = 2 := hpair_dim 0 0 1 1 (Or.inl (by decide))
  have hD_dim : Module.finrank (ZMod 2) ↥D = 2 := hpair_dim 0 1 1 0 (Or.inl (by decide))
  have horth : ∀ x y : Fin 2, ∀ u v : Fin 2, (x ≠ u ∨ y ≠ v) →
      tensorDot (ZMod 2) ![2, 2] (basisTensorTwo 2 2 x y) (basisTensorTwo 2 2 u v) = 0 := by
    have hs : ∀ {n : ℕ} (a b : Fin n), (Pi.single a (1 : ZMod 2) ⬝ᵥ Pi.single b 1) =
        if (b : ℕ) = (a : ℕ) then 1 else 0 := fun a b ↦ by
      rw [dotProduct, Finset.sum_eq_single b (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
        (fun h ↦ absurd (Finset.mem_univ b) h), Pi.single_eq_same, mul_one]
      simp only [Pi.single_apply, Fin.ext_iff]
    intro x y u v hne
    rw [basisTensorTwo, basisTensorTwo, tensorDot_tprod, Fin.prod_univ_two]
    simp_rw [hs]; dsimp only [pairIdx]
    rcases hne with h | h <;> simp [Fin.ext_iff] at h <;> simp [Ne.symm h]
  have hD_le : D ≤ dualCode C := by
    rw [Submodule.span_le]; rintro z (rfl | rfl)
    · rw [SetLike.mem_coe, mem_dualCode_iff]; intro w hw; rw [Submodule.mem_span_pair] at hw
      rcases hw with ⟨a, b, rfl⟩
      rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        horth 0 0 0 1 (Or.inr (by decide)), horth 1 1 0 1 (Or.inl (by decide)),
        mul_zero, mul_zero, add_zero]
    · rw [SetLike.mem_coe, mem_dualCode_iff]; intro w hw; rw [Submodule.mem_span_pair] at hw
      rcases hw with ⟨a, b, rfl⟩
      rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        horth 0 0 1 0 (Or.inl (by decide)), horth 1 1 1 0 (Or.inr (by decide)),
        mul_zero, mul_zero, add_zero]
  have hdualC : dualCode C = D :=
    (Submodule.eq_of_le_of_finrank_eq hD_le (by rw [finrank_dualCode, hn_eq, hC_dim, hD_dim])).symm
  have hwC1 : ravagnaniWeight C 1 = 2 :=
    ravagnaniWeight_one_eq_two_of_mem_basisTensorTwo
      (Submodule.subset_span (Set.mem_insert v00 {v11})) (by rw [hC_dim]; decide)
  have hwD1 : ravagnaniWeight (dualCode C) 1 = 2 := by
    rw [hdualC]
    exact ravagnaniWeight_one_eq_two_of_mem_basisTensorTwo
      (Submodule.subset_span (Set.mem_insert v01 {v10})) (by rw [hD_dim]; decide)
  have hnot1 : ¬IsJTBMD (ravagnaniAnticodes (ZMod 2) ![2, 2]) C 1 := by
    rw [isJTBMD_iff, dualTensorWeight_ravagnani_eq, hn_eq, hwD1, ← ravagnaniWeight_def,
      hwC1]; decide
  have hwC2 : ravagnaniWeight C 2 = 4 := by
    refine le_antisymm ((ravagnaniWeight_le_totalDim_of_le_finrank hdims C
      (by rw [hC_dim])).trans_eq hn_eq) ?_
    obtain ⟨q, hq⟩ := ravagnaniStep_dvd_ravagnaniWeight hdims C 2
    have h2 : 2 ≤ ravagnaniWeight C 2 := le_ravagnaniWeight C (by rw [hC_dim])
    rw [hm_eq] at hq
    by_contra hlt
    have hw2 : ravagnaniWeight C 2 = 2 := by omega
    have hcand : (∃ B ∈ ravagnaniAnticodes (ZMod 2) ![2, 2],
        2 ≤ Module.finrank (ZMod 2) ↥(C ⊓ B)) := by
      refine ⟨⊤, ?_, ?_⟩
      · rw [mem_ravagnaniAnticodes_iff]
        exact ⟨0, by rw [firstDim_of_pos (![2, 2]) (by decide)]; rfl, ⊤,
          (slotAnticode_eq_top_iff (by decide)).mpr rfl⟩
      · rw [inf_top_eq, hC_dim]
    rw [ravagnaniWeight_def, tensorWeight_def, ite_eq_left hcand] at hw2
    obtain ⟨B, hBA, hCB, hBdim⟩ := Nat.sInf_mem (s :=
      { d : ℕ | ∃ B ∈ ravagnaniAnticodes (ZMod 2) ![2, 2],
      2 ≤ Module.finrank (ZMod 2) ↥(C ⊓ B) ∧ Module.finrank (ZMod 2) ↥B = d })
      ⟨4, ⊤, (mem_ravagnaniAnticodes_iff.mpr
        ⟨0, by rw [firstDim_of_pos (![2, 2]) (by decide)]; rfl,
        ⊤, (slotAnticode_eq_top_iff (by decide)).mpr rfl⟩), by rw [inf_top_eq, hC_dim],
        by rw [finrank_top, finrank_tensorSpace, hn_eq]⟩
    rw [hw2] at hBdim
    have hCB_eq : C ⊓ B = C := Submodule.eq_of_le_of_finrank_eq inf_le_left
      (le_antisymm (Submodule.finrank_mono inf_le_left) (by rw [hC_dim]; exact hCB))
    have hC_le_B : C ≤ B := fun x hx ↦ (hCB_eq ▸ hx).2
    have hv00_B : v00 ∈ B := hC_le_B (Submodule.subset_span (Set.mem_insert v00 {v11}))
    have hv11_B : v11 ∈ B := hC_le_B (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    obtain ⟨i, _, W, rfl⟩ := mem_ravagnaniAnticodes_iff.mp hBA
    have hW_dim : Module.finrank (ZMod 2) ↥W = 1 := by
      have hfin := finrank_slotAnticode (Fq := ZMod 2) (dims := ![2, 2])
        (fun k ↦ by fin_cases k <;> decide) i W
      have h4div : 4 / ![2, 2] i = 2 := by fin_cases i <;> decide
      rw [hBdim, hn_eq, h4div] at hfin; omega
    have h_indep : ∀ (U : Submodule (ZMod 2) (Fin 2 → ZMod 2)),
        (![1, 0] : Fin 2 → ZMod 2) ∈ U → (![0, 1] : Fin 2 → ZMod 2) ∈ U →
        2 ≤ Module.finrank (ZMod 2) ↥U := fun U h0 h1 ↦ by
      have hspan_le : Submodule.span (ZMod 2) (Set.range ![![1, 0], ![0, 1]]) ≤ U := by
        rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k <;> assumption
      refine (le_trans ?_ (Submodule.finrank_mono hspan_le))
      rw [finrank_span_eq_card (Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_), Fintype.card_fin]
      rw [Fin.sum_univ_two] at hg
      have hg0 := congrFun hg 0; have hg1 := congrFun hg 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply] at hg0 hg1
      intro k; fin_cases k <;> [simpa using hg0; simpa using hg1]
    have hmem_single : ∀ (x₀ : Fin 2) (k : Fin (![2, 2] i)), k.1 = x₀.1 →
        basisTensorTwo 2 2 x₀ x₀ ∈ slotAnticode i W → (Pi.single k (1 : ZMod 2)) ∈ W := by
      intro x₀ k hk hv
      let f : ∀ j : Fin 2, Fin (![2, 2] j) → ZMod 2 := fun j ↦ Pi.single (pairIdx x₀ x₀ j) 1
      let U : ∀ j : Fin 2, Submodule (ZMod 2) (Fin (![2, 2] j) → ZMod 2) :=
        fun j ↦ Submodule.span (ZMod 2) {f j}
      have hne : closureSubspace U ≠ ⊥ := fun hbot ↦ by
        have hin : basisTensorTwo 2 2 x₀ x₀ ∈ closureSubspace U := by
          rw [closureSubspace_def]
          exact Submodule.subset_span ⟨f, fun _ ↦ Submodule.subset_span rfl, rfl⟩
        have hmem : basisTensorTwo 2 2 x₀ x₀ ∈ (⊥ : TensorCode (ZMod 2) ![2, 2]) := hbot ▸ hin
        simp only [Submodule.mem_bot] at hmem
        exact basisTensorTwo_ne_zero 2 2 x₀ x₀ hmem
      have hle : closureSubspace U ≤ slotAnticode i W := by
        rw [closureSubspace_def, Submodule.span_le]; rintro _ ⟨x, hx, rfl⟩
        obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp (hx 0)
        obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp (hx 1)
        rcases (by fin_cases c₀ <;> [exact Or.inl rfl; exact Or.inr rfl] : c₀ = 0 ∨ c₀ = 1) with
          rfl | rfl
        · rw [zero_smul] at hc₀
          rw [show (⨂ₜ[ZMod 2] j, x j) = (PiTensorProduct.tprod (ZMod 2)) x from rfl,
            MultilinearMap.map_coord_zero _ 0 hc₀.symm]; exact Submodule.zero_mem _
        · rcases (by fin_cases c₁ <;> [exact Or.inl rfl; exact Or.inr rfl] : c₁ = 0 ∨ c₁ = 1) with
            rfl | rfl
          · rw [zero_smul] at hc₁
            rw [show (⨂ₜ[ZMod 2] j, x j) = (PiTensorProduct.tprod (ZMod 2)) x from rfl,
              MultilinearMap.map_coord_zero _ 1 hc₁.symm]; exact Submodule.zero_mem _
          · rw [one_smul] at hc₀ hc₁
            rw [show x = f from funext fun j ↦ by
              fin_cases j <;> [exact hc₀.symm; exact hc₁.symm]]; exact hv
      rw [slotAnticode_def, closureSubspace_le_iff hne] at hle
      have hlei := hle i
      rw [dite_eq_left rfl, slotTuple_map_self i rfl W] at hlei
      have hk_eq : k = pairIdx x₀ x₀ i := Fin.ext (hk.trans (by
        match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl))
      rw [hk_eq]; exact hlei (Submodule.subset_span rfl)
    rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h0 | h1
    · obtain rfl : i = 0 := Fin.ext h0
      let W' : Submodule (ZMod 2) (Fin 2 → ZMod 2) := W
      have hw0 : (![1, 0] : Fin 2 → ZMod 2) ∈ W' :=
        (show (![1, 0] : Fin 2 → ZMod 2) = Pi.single (0 : Fin 2) 1 from by
          ext k; fin_cases k <;> decide) ▸ hmem_single 0 (0 : Fin 2) rfl hv00_B
      have hw1 : (![0, 1] : Fin 2 → ZMod 2) ∈ W' :=
        (show (![0, 1] : Fin 2 → ZMod 2) = Pi.single (1 : Fin 2) 1 from by
          ext k; fin_cases k <;> decide) ▸ hmem_single 1 (1 : Fin 2) rfl hv11_B
      have h2 := h_indep W' hw0 hw1; change 2 ≤ Module.finrank (ZMod 2) ↥W at h2; omega
    · obtain rfl : i = 1 := Fin.ext h1
      let W' : Submodule (ZMod 2) (Fin 2 → ZMod 2) := W
      have hw0 : (![1, 0] : Fin 2 → ZMod 2) ∈ W' :=
        (show (![1, 0] : Fin 2 → ZMod 2) = Pi.single (0 : Fin 2) 1 from by
          ext k; fin_cases k <;> decide) ▸ hmem_single 0 (0 : Fin 2) rfl hv00_B
      have hw1 : (![0, 1] : Fin 2 → ZMod 2) ∈ W' :=
        (show (![0, 1] : Fin 2 → ZMod 2) = Pi.single (1 : Fin 2) 1 from by
          ext k; fin_cases k <;> decide) ▸ hmem_single 1 (1 : Fin 2) rfl hv11_B
      have h2 := h_indep W' hw0 hw1; change 2 ≤ Module.finrank (ZMod 2) ↥W at h2; omega
  have htbmd2 : IsJTBMD (ravagnaniAnticodes (ZMod 2) ![2, 2]) C 2 := by
    rw [isJTBMD_iff, dualTensorWeight_ravagnani_eq, hn_eq, hwD1, ← ravagnaniWeight_def,
      hwC2]; decide
  have hmin : IsMinimallyJTBMD (ravagnaniAnticodes (ZMod 2) ![2, 2]) C 2 := by
    rw [isMinimallyJTBMD_iff]
    exact ⟨by decide, by rw [hC_dim], htbmd2, fun p hp1 hp2 ↦ by
      have hp_eq : p = 1 := by omega
      exact hp_eq ▸ hnot1⟩
  exact ⟨C, hdims, by rw [hC_dim], hmin,
    not_isJTMRD_pred_of_isMinimallyJTBMD hdims (by decide) hmin⟩

/-- Counterexample to the literal level-pair formula in `prop:oldBaWb`(2) (`L469`) on
$\mathbb{F}_2^2 \otimes \mathbb{F}_2^3$ ($\mathcal{A} = \mathcal{A}^{\mathrm{R}}$, $j = 1$,
$b = 3$): for $\mathcal{C} = \langle (1, 0) \rangle \otimes \mathbb{F}_2^3$ ($\dim \mathcal{C}
= 3$), $W_3^{(1)}(\mathcal{C}) = 7$, whereas multiplying $\mu(a, b) B_a^{(1)}(\mathcal{C})$ by
$|\{(A', A) \in \mathcal{A}_b \times \mathcal{A}_a : A \le A'\}|$ yields $21$ for any $\mu$
with $\mu(3, 3) = 1$. -/
theorem counterexample_prop_oldBaWb_part_two :
    let dims : Fin 2 → ℕ := ![2, 3]
    let A := ravagnaniAnticodes (ZMod 2) dims
    ∃ C : TensorCode (ZMod 2) dims,
      IsTensorDims dims ∧ Module.finrank (ZMod 2) ↥C = 3 ∧
      weightDist A C 1 3 = 7 ∧
      ∀ μ : ℕ → ℕ → ℚ, μ 3 3 = 1 →
        (∑ a ∈ Finset.range 4, μ a 3 * binomMoment A C 1 a *
          ({ p : TensorCode (ZMod 2) dims × TensorCode (ZMod 2) dims |
            p.1 ∈ anticodesOfDim A 3 ∧ p.2 ∈ anticodesOfDim A a ∧
            p.2 ≤ p.1 }.ncard : ℚ)) = 21 ∧
        weightDist A C 1 3 ≠ 21 := by
  classical
  let dims : Fin 2 → ℕ := ![2, 3]; let A := ravagnaniAnticodes (ZMod 2) dims
  have hdims : IsTensorDims dims := isTensorDims_pair le_rfl (by decide)
  have hpos := dims_pos hdims
  have htot : totalDim dims = 6 := by rw [totalDim_def]; decide
  let ceLine : Submodule (ZMod 2) (Fin (dims 0) → ZMod 2) :=
    Submodule.span (ZMod 2) {(![1, 0] : Fin 2 → ZMod 2)}
  have hLine : Module.finrank (ZMod 2) ↥ceLine = 1 :=
    finrank_span_singleton fun h ↦ by have h0 := congr_fun h 0; revert h0; decide
  let C : TensorCode (ZMod 2) dims := slotAnticode 0 ceLine
  have hCdim : Module.finrank (ZMod 2) ↥C = 3 := by
    rw [finrank_slotAnticode hpos 0 ceLine, show totalDim dims / dims 0 = 3 by rw [htot]; decide,
      hLine]
  have hmem_iff : ∀ {B : TensorCode (ZMod 2) dims}, B ∈ A ↔
      ∃ W : Submodule (ZMod 2) (Fin (dims 0) → ZMod 2), slotAnticode 0 W = B := fun {B} ↦ by
    rw [show A = ravagnaniAnticodes (ZMod 2) dims from rfl, mem_ravagnaniAnticodes_iff]
    refine ⟨fun ⟨i, hi, W, hW⟩ ↦ ?_, fun ⟨W, hW⟩ ↦ ⟨0, by simp [dims], W, hW⟩⟩
    fin_cases i
    · exact ⟨W, hW⟩
    · exfalso; revert hi; simp [dims]
  have hB_dim : ∀ W : Submodule (ZMod 2) (Fin (dims 0) → ZMod 2),
      Module.finrank (ZMod 2) ↥(slotAnticode (dims := dims) 0 W) =
        3 * Module.finrank (ZMod 2) ↥W := fun W ↦ by
    rw [finrank_slotAnticode hpos 0 W, show totalDim dims / dims 0 = 3 by rw [htot]; decide]
  have hA_bot : (⊥ : TensorCode (ZMod 2) dims) ∈ A := hmem_iff.mpr ⟨⊥, slotAnticode_bot_eq 0⟩
  have hC_A : C ∈ A := hmem_iff.mpr ⟨ceLine, rfl⟩
  have hB0 : binomMoment A C 1 0 = 0 := by
    rw [binomMoment_def, show anticodesOfDim A 0 = {⊥} from by
        ext B; rw [mem_anticodesOfDim_iff, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ ↦ Submodule.finrank_eq_zero.mp h, fun h ↦ h ▸ ⟨hA_bot, finrank_bot _ _⟩⟩,
      Finset.sum_singleton, binomMomentAt_apply, inf_bot_eq, finrank_bot,
      qBinom_eq_zero_of_lt _ Nat.zero_lt_one]
  have hemp_dim : ∀ d : ℕ, d = 1 ∨ d = 2 → anticodesOfDim A d = ∅ := fun d hd ↦ by
    ext B; simp only [mem_anticodesOfDim_iff, Finset.notMem_empty, iff_false, not_and]
    intro hBA; obtain ⟨W, rfl⟩ := hmem_iff.mp hBA; rw [hB_dim]; rcases hd with rfl | rfl <;> omega
  have hB1 : binomMoment A C 1 1 = 0 := by rw [binomMoment_def, hemp_dim 1 (Or.inl rfl),
    Finset.sum_empty]
  have hB2 : binomMoment A C 1 2 = 0 := by rw [binomMoment_def, hemp_dim 2 (Or.inr rfl),
    Finset.sum_empty]
  have hcard3 : (anticodesOfDim A 3).card = 3 := by
    have himg : anticodesOfDim A 3 =
        (Finset.univ.filter fun W : Submodule (ZMod 2) (Fin (dims 0) → ZMod 2) ↦
          Module.finrank (ZMod 2) ↥W = 1).image (slotAnticode (dims := dims) 0) := by
      ext B; simp only [mem_anticodesOfDim_iff, hmem_iff, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨W, hW⟩, hdim⟩ ↦ ⟨W, by rw [← hW, hB_dim] at hdim; omega, hW⟩,
        fun ⟨W, hW, hWB⟩ ↦ ⟨⟨W, hWB⟩, by rw [← hWB, hB_dim, hW]⟩⟩
    rw [himg, Finset.card_image_of_injective _ (slotAnticode_inj hpos 0),
      Submodule.card_finrank_eq 1, Module.finrank_fin_fun, ZMod.card 2,
      show dims 0 = 2 from rfl, qBinom_one_right]; decide
  have hB3 : binomMoment A C 1 3 = 7 := by
    have hother : ∀ B ∈ anticodesOfDim A 3, B ≠ C → binomMomentAt C B 1 = 0 := fun B hB hne ↦ by
      rcases mem_anticodesOfDim_iff.mp hB with ⟨hBA, hdim⟩
      obtain ⟨W, rfl⟩ := hmem_iff.mp hBA
      have hW1 : Module.finrank (ZMod 2) ↥W = 1 := by rw [hB_dim] at hdim; omega
      have hinf0 : C ⊓ slotAnticode 0 W = ⊥ := by
        rw [show C = slotAnticode 0 ceLine from rfl, slotAnticode_inf_same, show ceLine ⊓ W =
          ⊥ from by
          by_contra hb
          have h1 : 1 ≤ Module.finrank (ZMod 2) ↥(ceLine ⊓ W) :=
            Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hb)
          exact hne (congrArg (slotAnticode 0) ((Submodule.eq_of_le_of_finrank_le
            (inf_le_right : ceLine ⊓ W ≤ W) (by omega)).symm.trans
            (Submodule.eq_of_le_of_finrank_le (inf_le_left : ceLine ⊓ W ≤ ceLine)
              (by omega)))), slotAnticode_bot_eq]
      rw [binomMomentAt_apply, hinf0, finrank_bot, qBinom_eq_zero_of_lt _ Nat.zero_lt_one]
    rw [binomMoment_def, ← Finset.add_sum_erase _ _ (mem_anticodesOfDim_iff.mpr ⟨hC_A, hCdim⟩),
      Finset.sum_eq_zero fun B hB ↦ hother B (Finset.mem_erase.mp hB).2 (Finset.mem_erase.mp hB).1,
      add_zero, binomMomentAt_apply, inf_idem, hCdim, ZMod.card 2, qBinom_one_right]; norm_num
  have hW3 : weightDist A C 1 3 = 7 := by
    have hδ1 : (firstDeltaSet dims).card = 1 := by
      rw [show firstDeltaSet dims =
        {0} from by ext s; fin_cases s <;> simp [firstDeltaSet_def, dims],
        Finset.card_singleton]
    have hfirst2 : firstDim dims = 2 := by rw [firstDim_of_pos dims (by decide)]; rfl
    have hstep3 : ravagnaniStep dims = 3 := by rw [ravagnaniStep_def, htot, hfirst2]
    have hinv := weightDist_ravagnani_eq_sum_binomMoment hdims hδ1 C 1 (b' := 1)
      (by rw [hfirst2]; decide)
    rw [hstep3, one_mul, Finset.sum_range_succ, Finset.sum_range_one, zero_mul, one_mul, hfirst2,
      hB0, hB3] at hinv
    simp only [Nat.sub_zero, Nat.sub_self, pow_zero, show Nat.choose 0 2 = 0 from rfl,
      qBinom_zero_right, mul_one, zero_mul, zero_add] at hinv
    exact hinv
  refine ⟨C, hdims, hCdim, hW3, fun μ hμ ↦ ⟨?_, by rw [hW3]; norm_num⟩⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hB0, hB1, hB2, hB3, hμ]
  simp only [mul_zero, zero_mul, add_zero, zero_add, one_mul]
  have hset : { p : TensorCode (ZMod 2) dims × TensorCode (ZMod 2) dims |
      p.1 ∈ anticodesOfDim A 3 ∧ p.2 ∈ anticodesOfDim A 3 ∧ p.2 ≤ p.1 } =
      (((anticodesOfDim A 3).image fun x ↦ (x, x) : Finset _) : Set _) := by
    ext ⟨p₁, p₂⟩
    simp only [Set.mem_ofPred, Finset.mem_coe, Finset.mem_image, Prod.mk.injEq]
    refine ⟨fun ⟨h1, h2, hle⟩ ↦ ⟨p₁, h1, rfl, ?_⟩, fun ⟨x, hx, h1, h2⟩ ↦ by subst h1 h2; exact ⟨hx,
      hx, le_rfl⟩⟩
    exact (Submodule.eq_of_le_of_finrank_eq hle
      ((mem_anticodesOfDim_iff.mp h2).2.trans (mem_anticodesOfDim_iff.mp h1).2.symm)).symm
  rw [hset, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.ext_iff.mp h).1,
    hcard3]
  norm_num

end Papers.arxiv_2212_06249
