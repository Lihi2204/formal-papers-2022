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

public import Papers.arxiv_2212_06249.RefinedLattice

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Section 6.2–6.3: Boundary Moments, Multivariate $q$-Bernstein, and Generating Identities

This module formalizes Theorem L1521 and Section 6.3 (`prop:WclB`, `prop:varphicl`) of
Giuseppe Cotardo, *Zeta Functions for Tensor Codes* (`arXiv:2212.06249v1`), under standard
Lean axioms:

* Refined boundary binomial moments (`refinedBinomMoment_eq_zero_of_lt`,
  `refinedBinomMoment_eq_of_gt`, Theorem L1521).
* Refined $q$-Bernstein basis inversion (`prop:WclB`) and generating-function identity
  (`prop:varphicl`) for `.cl` and single-slot `.R`, plus `counterexample_prop_WclB_multi_slot_R`.

## Main declarations

* `Papers.arxiv_2212_06249.refinedBinomMoment_eq_zero_of_lt`,
  `Papers.arxiv_2212_06249.refinedBinomMoment_eq_of_gt`
* `Papers.arxiv_2212_06249.refinedWeightEnum_cl_eq_sum_qBernstein`,
  `Papers.arxiv_2212_06249.coeff_refinedZeta_mul_refinedVarphi_cl`
* `Papers.arxiv_2212_06249.refinedWeightEnum_R_eq_sum_qBernstein`,
  `Papers.arxiv_2212_06249.coeff_refinedZeta_mul_refinedVarphi_R`
* `Papers.arxiv_2212_06249.counterexample_prop_WclB_multi_slot_R`

## Source correspondence

* `Zeta_Functions_for_Tensor_Codes.tex` (`arXiv:2212.06249v1`), Section 6 (`sec:refined`):
  Theorem L1521, `prop:WclB`, `prop:varphicl`.

## Formalization notes

* `prop:WclB` (`L1581`) and `prop:varphicl` (`L1610`) fail for multi-slot $\mathcal{A}^{\mathrm{R}}$
  when $|\delta_1| > 1$ (`counterexample_prop_WclB_multi_slot_R`).
-/

public section

namespace Papers.arxiv_2212_06249

open scoped BigOperators

/-! ### Private Ambient Helpers -/

private lemma hr0_of_dims {r : ℕ} {dims : Fin r → ℕ} (h : IsTensorDims dims) : 0 < r :=
  lt_of_lt_of_le (by decide) (isTensorDims_iff.mp h).1

private lemma dims_pos_of_isTensorDims {r : ℕ} {dims : Fin r → ℕ}
    (h : IsTensorDims dims) (i : Fin r) : 0 < dims i :=
  lt_of_lt_of_le (by decide) ((isTensorDims_iff.mp h).2.1.trans ((isTensorDims_iff.mp h).2.2.1 i))

private lemma firstDim_mul_ravagnaniStep {r : ℕ} {dims : Fin r → ℕ} (h : IsTensorDims dims) :
    firstDim dims * ravagnaniStep dims = totalDim dims := by
  have hr := hr0_of_dims h; rw [ravagnaniStep_def, firstDim_of_pos dims hr, totalDim_def]
  exact Nat.mul_div_cancel' (Finset.dvd_prod_of_mem dims (Finset.mem_univ (⟨0, hr⟩ : Fin r)))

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

private lemma nLatCl_nonneg {r : ℕ} {dims : Fin r → ℕ} {a : ZTuple r} (ha : a ∈ nLatCl dims)
    (i : Fin r) : 0 ≤ a i := le_trans (by decide) (mem_nLatCl_iff.mp ha i).1

private lemma le_fullTuple_of_mem_nLatCl {r : ℕ} {dims : Fin r → ℕ} {a : ZTuple r}
    (ha : a ∈ nLatCl dims) : a ≤ fullTuple dims :=
  fun i ↦ (fullTuple_apply dims i).symm ▸ (mem_nLatCl_iff.mp ha i).2

private lemma tupleProd_zeroTuple {r : ℕ} (hr0 : 0 < r) : tupleProd (zeroTuple r) = 0 :=
  tupleProd_def _ ▸ Finset.prod_eq_zero (Finset.mem_univ ⟨0, hr0⟩) (zeroTuple_apply _)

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

/-- Lower vanishing of refined tensor binomial moments (Theorem L1521(1)):
if $\llbracket \mathfrak{a} \rrbracket < t_j^{\mathrm{P}}(\mathcal{C})$, then
$B_{\mathfrak{a}}^{(\mathrm{P}, j)}(\mathcal{C}) = 0$. -/
theorem refinedBinomMoment_eq_zero_of_lt {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (P : RefinedKind) (C : TensorCode Fq dims) (j : ℕ) {a : ZTuple r}
    (hlt : tupleProd a < (tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C j : ℤ)) :
    refinedBinomMoment P C j a = 0 :=
  refinedBinomMoment_def P C j a ▸ Finset.sum_eq_zero fun A hA ↦ by
    obtain ⟨hAP, hdim⟩ := mem_refinedAnticodesOfDist_iff.mp hA
    have hlt_j : Module.finrank Fq ↥(C ⊓ A) < j := by
      by_contra! hjA
      have := tensorWeight_le_of_mem hAP hjA
      have := tupleProd_dimDist_of_mem_closureAnticodes
        (anticodeFamily_subset_closureAnticodes dims P hAP); rw [hdim] at this; omega
    rw [binomMomentAt_apply, qBinom_eq_zero_of_lt _ hlt_j]

/-- Upper closed form of refined tensor binomial moments (Theorem L1521(2)): for
$\mathfrak{a} \in \mathfrak{N}^{\mathrm{P}} \cup \{\mathfrak{o}\}$ with
$\llbracket \mathfrak{a} \rrbracket > n - (s_1^{\mathrm{P}})^\perp$,
$B_{\mathfrak{a}}^{(\mathrm{P}, j)}(\mathcal{C}) =
\begin{bmatrix} \dim \mathcal{C} + \llbracket \mathfrak{a} \rrbracket - n \\ j \end{bmatrix}_q
\prod_{i=1}^r \begin{bmatrix} n_i \\ \mathfrak{a}_i \end{bmatrix}_q$. -/
theorem refinedBinomMoment_eq_of_gt {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (P : RefinedKind) (C : TensorCode Fq dims)
    (j : ℕ) {a : ZTuple r} (ha : a ∈ insert (zeroTuple r) (nLat dims P))
    (hgt : (totalDim dims : ℤ) -
      (dualTensorWeight (anticodeFamily Fq dims P.toAnticodeKind) (dualCode C) 1 : ℤ) <
      tupleProd a) :
    refinedBinomMoment P C j a =
      intQBinom (Fintype.card Fq : ℚ)
        ((Module.finrank Fq ↥C : ℤ) + tupleProd a - (totalDim dims : ℤ)) (j : ℤ) *
        ∏ i : Fin r, (qBinom (Fintype.card Fq) (dims i) (a i).toNat : ℚ) := by
  have hr0 := hr0_of_dims hdims; have hq1 := one_lt_card_rat Fq
  rcases Finset.mem_insert.mp ha with rfl | haP
  · rw [tupleProd_zeroTuple hr0] at hgt ⊢
    have hdual_bot : dualCode C = ⊥ := by_contra fun hne ↦ by
      have htop_mem := (mem_dualAnticodeFamily_iff (A := anticodeFamily Fq dims P.toAnticodeKind)
        (B := ⊤)).mpr ⟨⊥, (bot_top_mem_anticodeFamily hdims P).1, dualCode_bot⟩
      have hle := tensorWeight_le_of_mem (C := dualCode C) (j := 1) htop_mem
        (by rw [inf_top_eq]; exact Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hne))
      rw [finrank_top, finrank_tensorSpace] at hle; rw [dualTensorWeight_def] at hgt; omega
    have hCdim : Module.finrank Fq ↥C = totalDim dims := by
      have := finrank_dualCode C; rw [hdual_bot, finrank_bot] at this
      have := finrank_le_totalDim C; omega
    rw [refinedBinomMoment_def, refinedAnticodesOfDist_zeroTuple hdims P, Finset.sum_singleton,
      binomMomentAt_apply, inf_bot_eq, finrank_bot, hCdim, add_zero, sub_self,
      show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, intQBinom_natCast hq1]; simp
  · rw [refinedBinomMoment_def]
    have hconst : ∀ A ∈ refinedAnticodesOfDist Fq dims P a, binomMomentAt C A j =
        intQBinom (Fintype.card Fq : ℚ)
          ((Module.finrank Fq ↥C : ℤ) + tupleProd a - (totalDim dims : ℤ)) (j : ℤ) := fun A hA ↦ by
      obtain ⟨hAP, hdim⟩ := mem_refinedAnticodesOfDist_iff.mp hA
      have hAdim : (Module.finrank Fq ↥A : ℤ) = tupleProd a := by
        rw [← tupleProd_dimDist_of_mem_closureAnticodes
          (anticodeFamily_subset_closureAnticodes dims P hAP), hdim]
      have hinf_dual0 : Module.finrank Fq ↥(dualCode C ⊓ dualCode A) = 0 := by_contra fun hne0 ↦ by
        rw [dualTensorWeight_def] at hgt
        have hlt := tensorWeight_le_of_mem (C := dualCode C) (j := 1)
          (mem_dualAnticodeFamily_iff.mpr ⟨A, hAP, rfl⟩) (Nat.pos_of_ne_zero hne0)
        rw [finrank_dualCode] at hlt; have := finrank_le_totalDim A; omega
      have hdim_eq := finrank_inf_add_totalDim C A; rw [hinf_dual0, add_zero] at hdim_eq
      rw [show (Module.finrank Fq ↥C : ℤ) + tupleProd a - (totalDim dims : ℤ) =
          (Module.finrank Fq ↥(C ⊓ A) : ℤ) by omega, intQBinom_natCast hq1, binomMomentAt_apply]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm,
      card_refinedAnticodesOfDist Fq hdims P haP, cast_prod_qBinom]

/-! ### 3. Refined $q$-Bernstein & Generating Function (`prop:WclB`, `prop:varphicl`) -/

private lemma refinedWeightDist_eq_zero_of_lt {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (P : RefinedKind) (C : TensorCode Fq dims) (j : ℕ) {a : ZTuple r}
    (hlt : tupleProd a < (tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C j : ℤ)) :
    refinedWeightDist P C j a = 0 :=
  refinedWeightDist_def P C j a ▸ Finset.sum_eq_zero fun A hA ↦ by
    obtain ⟨hAP, hdim⟩ := mem_refinedAnticodesOfDist_iff.mp hA
    refine weightDistAt_eq_zero_of_forall_ne _ C A j fun D hDCA hDj ↦ ?_
    have := tensorWeight_le_of_mem hAP (hDj ▸ Submodule.finrank_mono hDCA)
    have := tupleProd_dimDist_of_mem_closureAnticodes
      (anticodeFamily_subset_closureAnticodes dims P hAP); rw [hdim] at this; omega

private lemma refinedNormMoment_of_mem_nLat {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (P : RefinedKind) (C : TensorCode Fq dims)
    (j : ℕ) {a : ZTuple r} (ha : a ∈ nLat dims P) (hZ : InZLat dims P a)
    (hQ : RefinedZetaPred dims P a)
    (hge : (tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C j : ℤ) ≤ tupleProd a) :
    refinedBinomMoment P C j a / ∏ i : Fin r, (qBinom (Fintype.card Fq) (dims i) (a i).toNat : ℚ) =
      refinedNormMoment P C j a := by
  by_cases hle : tupleProd a ≤ (totalDim dims : ℤ) -
      (dualTensorWeight (anticodeFamily Fq dims P.toAnticodeKind) (dualCode C) 1 : ℤ)
  · exact (refinedNormMoment_of_le_of_mem P C j hZ hge hle ha hQ).symm
  · have hgt := lt_of_not_ge hle
    rw [refinedNormMoment_of_gt_of_pred P C j hZ hge hgt hQ,
      refinedBinomMoment_eq_of_gt hdims P C j (Finset.mem_insert_of_mem ha) hgt,
      mul_div_cancel_right₀ _ (prod_qBinom_ne_zero Fq (nLat_subset_nLatCl dims P ha))]

private lemma refinedWeightEnum_eq_sum_qBernstein_of_binom {Fq : Type*} [Field Fq] [Fintype Fq]
    {r : ℕ} {dims : Fin r → ℕ} (P : RefinedKind) (C : TensorCode Fq dims) (j : ℕ)
    (hmom : ∀ a ∈ nLat dims P,
      (tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C j : ℤ) ≤ tupleProd a →
      refinedNormMoment P C j a *
          ∏ i : Fin r, (qBinom (Fintype.card Fq) (dims i) (a i).toNat : ℚ) =
        ∑ b ∈ (nLat dims P).filter (· ≤ a), refinedWeightDist P C j b *
          ∏ i : Fin r, (qBinom (Fintype.card Fq) (dims i - (b i).toNat) ((a i - b i).toNat) : ℚ))
    (hstep : ∀ b ∈ nLat dims P, ∀ f : Fin r → ℕ,
      (∀ i : Fin r, (b i).toNat ≤ f i ∧ f i ≤ dims i) → (fun i ↦ (f i : ℤ)) ∈ nLat dims P) :
    refinedWeightEnum P C j =
      ∑ a ∈ (nLat dims P).filter
          (fun a ↦ (tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C j : ℤ) ≤ tupleProd a),
        MvPolynomial.C (refinedNormMoment P C j a) *
          ∏ i : Fin r, qBernsteinEval (MvPolynomial.C (Fintype.card Fq : ℚ)) (dims i) (a i).toNat
              (MvPolynomial.X (Sum.inl i)) (MvPolynomial.X (Sum.inr i)) := by
  classical
  let q : ℚ := (Fintype.card Fq : ℚ); let R := MvPolynomial (Fin r ⊕ Fin r) ℚ
  let tj : ℤ := (tensorWeight (anticodeFamily Fq dims P.toAnticodeKind) C j : ℤ)
  let B (i : Fin r) (k : ℕ) : R := qBernsteinEval (MvPolynomial.C q) (dims i) k
    (MvPolynomial.X (Sum.inl i)) (MvPolynomial.X (Sum.inr i))
  have hq1 : (1 : ℚ) < q := one_lt_card_rat Fq
  rw [refinedWeightEnum_def, ← Finset.sum_filter_of_ne (p := fun b ↦ tj ≤ tupleProd b)
    fun b _ hne ↦ by_contra fun hlt ↦ hne (by rw [refinedWeightDist_eq_zero_of_lt P C j
      (lt_of_not_ge hlt), map_zero, zero_mul])]
  have hexpand : ∀ b ∈ (nLat dims P).filter (fun b ↦ tj ≤ tupleProd b),
      MvPolynomial.C (refinedWeightDist P C j b) * (∏ i : Fin r, MvPolynomial.X (Sum.inl i) ^
          (dims i - (b i).toNat) * MvPolynomial.X (Sum.inr i) ^ (b i).toNat) =
        ∑ a ∈ (nLat dims P).filter (b ≤ ·), MvPolynomial.C (refinedWeightDist P C j b *
          ∏ i : Fin r, qBinom q (dims i - (b i).toNat) ((a i - b i).toNat) /
            qBinom q (dims i) (a i).toNat) * ∏ i : Fin r, B i (a i).toNat := fun b hb ↦ by
    have hbP := (Finset.mem_filter.mp hb).1; have hbCl := nLat_subset_nLatCl dims P hbP
    have hpow : ∀ i : Fin r, (MvPolynomial.X (Sum.inl i) : R) ^ (dims i - (b i).toNat) *
          (MvPolynomial.X (Sum.inr i) : R) ^ (b i).toNat = ∑ ai ∈ Finset.Icc (b i).toNat (dims i),
        MvPolynomial.C ((qBinom q (dims i) (b i).toNat)⁻¹ * qBinom q ai (b i).toNat) * B i ai :=
      fun i ↦ by
        have := (mem_nLatCl_iff.mp hbCl i).2
        rw [pow_mul_pow_eq_sum_qBernsteinEval (R := R) hq1 (by omega : (b i).toNat ≤ dims i),
          Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul, Algebra.smul_def]; rfl
    simp_rw [hpow, Finset.prod_univ_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun f _ i ↦ (f i : ℤ))
      (fun f hf ↦ Finset.mem_filter.mpr ⟨hstep b hbP f fun i ↦
          Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hf i), fun i ↦ by
        rw [← Int.toNat_of_nonneg (nLatCl_nonneg hbCl i)]
        exact Int.ofNat_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hf i)).1⟩)
      (fun _ _ _ _ heq ↦ funext fun i ↦ by have := congrFun heq i; omega)
      (fun a ha ↦ by
        rcases Finset.mem_filter.mp ha with ⟨haP, hba⟩; have haCl := nLat_subset_nLatCl dims P haP
        refine ⟨fun i ↦ (a i).toNat, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr
            ⟨Int.toNat_le_toNat (hba i), by zify; rw [Int.toNat_of_nonneg
              ((nLatCl_nonneg hbCl i).trans (hba i))]; exact (mem_nLatCl_iff.mp haCl i).2⟩,
          funext fun i ↦ Int.toNat_of_nonneg (nLatCl_nonneg haCl i)⟩)
      fun f hf ↦ by
        rw [Finset.prod_mul_distrib, ← mul_assoc, ← map_prod, ← map_mul]
        refine congrArg₂ (· * ·) (congrArg MvPolynomial.C (congrArg _
          (Finset.prod_congr rfl fun i _ ↦ ?_)))
          (Finset.prod_congr rfl fun i _ ↦ by dsimp only; rw [Int.toNat_natCast])
        have hfi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hf i)
        have := Int.toNat_of_nonneg (nLatCl_nonneg hbCl i); have := (mem_nLatCl_iff.mp hbCl i).2
        have hne1 := qBinom_rat_ne_zero hq1 (by omega : (b i).toNat ≤ dims i)
        have hne2 := qBinom_rat_ne_zero hq1 hfi.2; dsimp only
        rw [Int.toNat_natCast, show ((f i : ℤ) - b i).toNat = f i - (b i).toNat by omega]
        field_simp [hne1, hne2]; linarith [qBinom_rat_mul_qBinom hq1 hfi.1 hfi.2]
  have hprod_mono : ∀ {b a : ZTuple r}, b ∈ nLat dims P → b ≤ a → tupleProd b ≤ tupleProd a :=
    fun {b a} hb hba ↦ by
      rw [tupleProd_def, tupleProd_def]
      exact Finset.prod_le_prod₀ (fun i _ ↦ nLatCl_nonneg (nLat_subset_nLatCl dims P hb) i)
        fun i _ ↦ hba i
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm'
    (t' := (nLat dims P).filter (fun a ↦ tj ≤ tupleProd a))
    (s' := fun a ↦ (nLat dims P).filter (fun b ↦ b ≤ a ∧ tj ≤ tupleProd b)) fun b a ↦ by
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hbP, htb⟩, haP, hba⟩ ↦ ⟨⟨hbP, hba, htb⟩, haP, htb.trans (hprod_mono hbP hba)⟩,
        fun ⟨⟨hbP, hba, htb⟩, haP, _⟩ ↦ ⟨⟨hbP, htb⟩, haP, hba⟩⟩]
  refine Finset.sum_congr rfl fun a ha ↦ ?_; rcases Finset.mem_filter.mp ha with ⟨haP, hta⟩
  have hnum : (∑ b ∈ (nLat dims P).filter (fun b ↦ b ≤ a ∧ tj ≤ tupleProd b),
        refinedWeightDist P C j b * ∏ i : Fin r, qBinom q (dims i - (b i).toNat)
          ((a i - b i).toNat)) = ∑ b ∈ (nLat dims P).filter (· ≤ a),
        refinedWeightDist P C j b * ∏ i : Fin r, qBinom q (dims i - (b i).toNat)
          ((a i - b i).toNat) := by
    symm; rw [← Finset.sum_filter_of_ne (p := fun b ↦ tj ≤ tupleProd b) fun b _ hne ↦ by
      by_contra hlt; apply hne; rw [refinedWeightDist_eq_zero_of_lt P C j (lt_of_not_ge hlt),
        zero_mul], Finset.filter_filter]
  rw [← Finset.sum_mul, ← map_sum]; simp_rw [Finset.prod_div_distrib, mul_div_assoc']
  rw [← Finset.sum_div, hnum, ← hmom a haP hta,
    mul_div_cancel_right₀ _ (prod_qBinom_ne_zero Fq (nLat_subset_nLatCl dims P haP))]

/-- Refined $q$-Bernstein expansion of the closure-type refined weight enumerator (`prop:WclB`
for $\mathrm{P} = \mathrm{cl}$). -/
theorem refinedWeightEnum_cl_eq_sum_qBernstein {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ}
    (hj : 1 ≤ j) :
    refinedWeightEnum .cl C j =
      ∑ a ∈ (nLatCl dims).filter
          (fun a ↦ (tensorWeight (closureAnticodes Fq dims) C j : ℤ) ≤ tupleProd a),
        MvPolynomial.C (refinedNormMoment .cl C j a) *
          ∏ i : Fin r,
            qBernsteinEval (MvPolynomial.C (Fintype.card Fq : ℚ)) (dims i) (a i).toNat
              (MvPolynomial.X (Sum.inl i)) (MvPolynomial.X (Sum.inr i)) := by
  simpa [RefinedKind.toAnticodeKind_cl, anticodeFamily_cl, nLat_cl] using
    refinedWeightEnum_eq_sum_qBernstein_of_binom .cl C j (fun a ha hge ↦ by
      have ha' : a ∈ nLatCl dims := by simpa [nLat_cl] using ha
      rw [← refinedNormMoment_of_mem_nLat hdims .cl C j ha ((inZLat_cl dims a).mpr trivial)
          ((refinedZetaPred_cl dims a).mpr (Or.inl ⟨le_fullTuple_of_mem_nLatCl ha', ha'⟩)) hge,
        div_mul_cancel₀ _ (prod_qBinom_ne_zero Fq ha'),
        refinedBinomMoment_cl_eq_sum_refinedWeightDist hdims C hj (Finset.mem_insert_of_mem ha')]
      simp [nLat_cl]) fun b hb f hf ↦ by
        rw [nLat_cl, mem_nLatCl_iff] at hb ⊢
        exact fun i ↦ ⟨by have := (hb i).1; have := (hf i).1; omega, by exact_mod_cast (hf i).2⟩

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
    apply MvPowerSeries.ext
    intro d
    simp_rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial]
    split_ifs <;> simp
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

/-- Generating-function extraction of the closure-type refined weight enumerator (`prop:varphicl`
for $\mathrm{P} = \mathrm{cl}$). -/
theorem coeff_refinedZeta_mul_refinedVarphi_cl {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ}
    (hj : 1 ≤ j) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm dims)
        (MvPowerSeries.map (MvPolynomial.C : ℚ →+* MvPolynomial (Fin r ⊕ Fin r) ℚ)
            (refinedZeta .cl C j) *
          (refinedVarphi (Fintype.card Fq : ℚ) dims .cl dims :
            MvPowerSeries (Fin r) (MvPolynomial (Fin r ⊕ Fin r) ℚ))) =
      refinedWeightEnum .cl C j := by
  rw [coeff_mul_refinedVarphi_eq .cl C j fun a ha ↦ ⟨(inZLat_cl dims a).mpr trivial,
      (refinedZetaPred_cl dims a).mpr (Or.inl ⟨le_fullTuple_of_mem_nLatCl (nLat_cl dims ▸ ha),
        nLat_cl dims ▸ ha⟩)⟩, refinedWeightEnum_cl_eq_sum_qBernstein hdims C hj,
    RefinedKind.toAnticodeKind_cl, anticodeFamily_cl, nLat_cl]

private lemma mem_ravagnaniAnticodes_of_card_one {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (hδ1 : (firstDeltaSet dims).card = 1)
    {A : TensorCode Fq dims} :
    A ∈ ravagnaniAnticodes Fq dims ↔ ∃ W : Submodule Fq (Fin (dims ⟨0, hr0_of_dims hdims⟩) → Fq),
      slotAnticode ⟨0, hr0_of_dims hdims⟩ W = A := by
  let i₀ : Fin r := ⟨0, hr0_of_dims hdims⟩; rw [mem_ravagnaniAnticodes_iff]
  refine ⟨fun ⟨i, hi, W, hW⟩ ↦ ?_, fun ⟨W, hW⟩ ↦
    ⟨i₀, (firstDim_of_pos dims (hr0_of_dims hdims)).symm, W, hW⟩⟩
  obtain rfl : i = i₀ := Finset.card_le_one.mp hδ1.le i (mem_firstDeltaSet_iff.mpr hi.symm) i₀
    (mem_firstDeltaSet_iff.mpr (firstDim_of_pos dims (hr0_of_dims hdims)))
  exact ⟨W, hW⟩

private lemma card_refinedAnticodesOfDist_R_filter_le {Fq : Type*} [Field Fq] [Fintype Fq]
    {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims)
    {a b' : ZTuple r} (haR : a ∈ nLatR dims) (hb'R : b' ∈ nLatR dims) (hb'a : b' ≤ a)
    {A' : TensorCode Fq dims} (hA' : A' ∈ refinedAnticodesOfDist Fq dims .R b') :
    ({ A : TensorCode Fq dims | A ∈ refinedAnticodesOfDist Fq dims .R a ∧ A' ≤ A }).ncard =
      ∏ i : Fin r, qBinom (Fintype.card Fq) (dims i - (b' i).toNat) ((a i - b' i).toNat) := by
  rw [refinedAnticodesOfDist_eq_cl hdims (Finset.mem_insert_of_mem (nLat_R dims ▸ hb'R))] at hA'
  rw [refinedAnticodesOfDist_eq_cl hdims (Finset.mem_insert_of_mem (nLat_R dims ▸ haR))]
  exact card_refinedAnticodesOfDist_cl_filter_le hdims
    (nLat_subset_nLatCl dims .R (nLat_R dims ▸ hb'R)) hb'a hA'

/-- Single-slot Ravagnani refined Möbius relation when $|\delta_1| = 1$. -/
theorem refinedBinomMoment_R_eq_sum_refinedWeightDist_of_card_eq_one {Fq : Type*} [Field Fq]
    [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims)
    (hδ1 : (firstDeltaSet dims).card = 1) (C : TensorCode Fq dims) {j : ℕ} (hj : 1 ≤ j)
    {a : ZTuple r} (ha : a ∈ insert (zeroTuple r) (nLatR dims)) :
    refinedBinomMoment .R C j a =
      ∑ b' ∈ (nLatR dims).filter (· ≤ a),
        refinedWeightDist .R C j b' *
          ∏ i : Fin r,
            (qBinom (Fintype.card Fq) (dims i - (b' i).toNat) ((a i - b' i).toNat) : ℚ) := by
  classical
  have hR : ∀ A₁ ∈ anticodeFamily Fq dims RefinedKind.R.toAnticodeKind,
      ∀ A₂ ∈ anticodeFamily Fq dims RefinedKind.R.toAnticodeKind,
        A₁ ⊓ A₂ ∈ anticodeFamily Fq dims RefinedKind.R.toAnticodeKind := fun A₁ h₁ A₂ h₂ ↦ by
    rw [RefinedKind.toAnticodeKind_R, anticodeFamily_R] at h₁ h₂ ⊢
    obtain ⟨W₁, rfl⟩ := (mem_ravagnaniAnticodes_of_card_one hdims hδ1).mp h₁
    obtain ⟨W₂, rfl⟩ := (mem_ravagnaniAnticodes_of_card_one hdims hδ1).mp h₂
    exact slotAnticode_inf_same _ W₁ W₂ ▸
      (mem_ravagnaniAnticodes_of_card_one hdims hδ1).mpr ⟨W₁ ⊓ W₂, rfl⟩
  simpa [nLat_R] using refinedBinomMoment_eq_sum_refinedWeightDist_of_fiber hdims .R hR
    (fun haR hb'R hba _ hA' ↦ card_refinedAnticodesOfDist_R_filter_le hdims
      (nLat_R dims ▸ haR) (nLat_R dims ▸ hb'R) hba hA') C hj (nLat_R dims ▸ ha)

private lemma refinedZetaPred_ravagnaniTupleAt {r : ℕ} {dims : Fin r → ℕ}
    (hdims : IsTensorDims dims) {i : Fin r} (hi : i ∈ firstDeltaSet dims) (x : ℤ) :
    InZLat dims .R (ravagnaniTupleAt dims i x) ∧
      RefinedZetaPred dims .R (ravagnaniTupleAt dims i x) := by
  refine ⟨(inZLat_R dims _).mpr (inZLatR_iff.mpr ⟨i, inZLatRAt_iff.mpr ⟨hi, fun ℓ hℓ ↦
      ravagnaniTupleAt_of_ne dims hℓ x⟩⟩), ?_⟩
  rw [refinedZetaPred_R, tupleProd_ravagnaniTupleAt_eq_mul hdims hi x]
  have hm : (firstDim dims : ℤ) * (ravagnaniStep dims : ℤ) = (totalDim dims : ℤ) := by
    exact_mod_cast firstDim_mul_ravagnaniStep hdims
  exact ⟨x, by rw [← hm]; ring⟩

private lemma refinedZetaPred_R_of_mem_nLatR {r : ℕ} {dims : Fin r → ℕ}
    (hdims : IsTensorDims dims) {a : ZTuple r} (ha : a ∈ nLatR dims) :
    RefinedZetaPred dims .R a := by
  obtain ⟨i, hi⟩ := inZLatR_iff.mp (mem_nLatR_iff.mp ha).2
  obtain ⟨hid, hall⟩ := inZLatRAt_iff.mp hi
  have ha_eq : a = ravagnaniTupleAt dims i (a i) := funext fun ℓ ↦ (eq_or_ne ℓ i).elim
    (fun h ↦ by subst h; simp) fun h ↦ (hall ℓ h).trans (ravagnaniTupleAt_of_ne dims h _).symm
  exact ha_eq ▸ (refinedZetaPred_ravagnaniTupleAt hdims hid (a i)).2

/-- Single-slot Ravagnani refined $q$-Bernstein expansion when $|\delta_1| = 1$. -/
theorem refinedWeightEnum_R_eq_sum_qBernstein_of_card_eq_one {Fq : Type*} [Field Fq] [Fintype Fq]
    {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (hδ1 : (firstDeltaSet dims).card = 1)
    (C : TensorCode Fq dims) {j : ℕ} (hj : 1 ≤ j) :
    refinedWeightEnum .R C j =
      ∑ a ∈ (nLatR dims).filter
          (fun a ↦ (tensorWeight (ravagnaniAnticodes Fq dims) C j : ℤ) ≤ tupleProd a),
        MvPolynomial.C (refinedNormMoment .R C j a) *
          ∏ i : Fin r,
            qBernsteinEval (MvPolynomial.C (Fintype.card Fq : ℚ)) (dims i) (a i).toNat
              (MvPolynomial.X (Sum.inl i)) (MvPolynomial.X (Sum.inr i)) := by
  simpa [RefinedKind.toAnticodeKind_R, anticodeFamily_R, nLat_R] using
    refinedWeightEnum_eq_sum_qBernstein_of_binom .R C j (fun a ha hge ↦ by
      have ha' : a ∈ nLatR dims := by simpa [nLat_R] using ha
      rw [← refinedNormMoment_of_mem_nLat hdims .R C j ha ((inZLat_R dims a).mpr
          (mem_nLatR_iff.mp ha').2) (refinedZetaPred_R_of_mem_nLatR hdims ha') hge,
        div_mul_cancel₀ _ (prod_qBinom_ne_zero Fq (nLat_subset_nLatCl dims .R ha)),
        refinedBinomMoment_R_eq_sum_refinedWeightDist_of_card_eq_one hdims hδ1 C hj
          (Finset.mem_insert_of_mem ha')]; simp [nLat_R])
    fun b hb f hf ↦ by
      rw [nLat_R, mem_nLatR_iff] at hb ⊢
      obtain ⟨hbCl, hbR⟩ := hb; obtain ⟨i, hiR⟩ := inZLatR_iff.mp hbR
      obtain ⟨hid, hall⟩ := inZLatRAt_iff.mp hiR
      refine ⟨mem_nLatCl_iff.mpr fun ℓ ↦ ⟨le_trans (mem_nLatCl_iff.mp hbCl ℓ).1 ?_,
          by exact_mod_cast (hf ℓ).2⟩, inZLatR_iff.mpr ⟨i, inZLatRAt_iff.mpr ⟨hid, fun ℓ hℓ ↦ ?_⟩⟩⟩
      · rw [← Int.toNat_of_nonneg (nLatCl_nonneg hbCl ℓ)]; exact_mod_cast (hf ℓ).1
      · have hbn : (b ℓ).toNat = dims ℓ := by
          zify; rw [Int.toNat_of_nonneg (nLatCl_nonneg hbCl ℓ), hall ℓ hℓ]
        simp [le_antisymm (hf ℓ).2 (hbn ▸ (hf ℓ).1)]

/-- Single-slot Ravagnani generating-function identity (`prop:varphicl`) when $|\delta_1| = 1$. -/
theorem coeff_refinedZeta_mul_refinedVarphi_R_of_card_eq_one {Fq : Type*} [Field Fq] [Fintype Fq]
    {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (hδ1 : (firstDeltaSet dims).card = 1)
    (C : TensorCode Fq dims) {j : ℕ} (hj : 1 ≤ j) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm dims)
        (MvPowerSeries.map (MvPolynomial.C : ℚ →+* MvPolynomial (Fin r ⊕ Fin r) ℚ)
            (refinedZeta .R C j) *
          (refinedVarphi (Fintype.card Fq : ℚ) dims .R dims :
            MvPowerSeries (Fin r) (MvPolynomial (Fin r ⊕ Fin r) ℚ))) =
      refinedWeightEnum .R C j := by
  rw [coeff_mul_refinedVarphi_eq .R C j fun a ha ↦
      ⟨(inZLat_R dims a).mpr (mem_nLatR_iff.mp (nLat_R dims ▸ ha)).2,
        refinedZetaPred_R_of_mem_nLatR hdims (nLat_R dims ▸ ha)⟩,
    refinedWeightEnum_R_eq_sum_qBernstein_of_card_eq_one hdims hδ1 C hj,
    RefinedKind.toAnticodeKind_R, anticodeFamily_R, nLat_R]

private lemma ceWclB_isTensorDims : IsTensorDims (![2, 2, 3] : Fin 3 → ℕ) := by
  rw [isTensorDims_iff, firstDim_of_pos _ (by decide), lastDim_of_pos _ (by decide)]
  exact ⟨by decide, by decide, fun i ↦ by fin_cases i <;> decide,
    fun i ↦ by fin_cases i <;> decide⟩

private lemma ceWclB_slot_finrank {i : Fin 3} (hi : (![2, 2, 3] : Fin 3 → ℕ) i = 2)
    (W : Submodule (ZMod 2) (Fin ((![2, 2, 3] : Fin 3 → ℕ) i) → ZMod 2)) :
    Module.finrank (ZMod 2) ↥(slotAnticode i W) = 6 * Module.finrank (ZMod 2) ↥W := by
  rw [finrank_slotAnticode (dims_pos_of_isTensorDims ceWclB_isTensorDims) i W,
    show totalDim (![2, 2, 3] : Fin 3 → ℕ) / (![2, 2, 3] : Fin 3 → ℕ) i = 6 by
      rw [totalDim_def, hi]; decide]

private lemma ceWclB_W6_add_W12 :
    weightDist (ravagnaniAnticodes (ZMod 2) ![2, 2, 3]) ⊤ 1 6 +
      weightDist (ravagnaniAnticodes (ZMod 2) ![2, 2, 3]) ⊤ 1 12 = 4158 := by
  classical
  let dims : Fin 3 → ℕ := ![2, 2, 3]; let A := ravagnaniAnticodes (ZMod 2) dims
  have hdims : IsTensorDims dims := ceWclB_isTensorDims; have hpos := dims_pos_of_isTensorDims hdims
  have htot : totalDim dims = 12 := by rw [totalDim_def]; decide
  have hn₁ : firstDim dims = 2 := by rw [firstDim_of_pos _ (by decide)]; decide
  let _ : Fintype (TensorSpace (ZMod 2) dims) :=
    @Fintype.ofFinite _ (Module.finite_of_finite (ZMod 2))
  let lines (i : Fin 3) := Finset.univ.filter fun W : Submodule (ZMod 2) (Fin (dims i) → ZMod 2) ↦
    Module.finrank (ZMod 2) ↥W = 1
  let bad (i : Fin 3) (W : Submodule (ZMod 2) (Fin (dims i) → ZMod 2)) := Finset.univ.filter
    fun D : TensorCode (ZMod 2) dims ↦ D ≤ slotAnticode i W ∧ Module.finrank (ZMod 2) ↥D = 1
  let S (i : Fin 3) := (lines i).biUnion (bad i)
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
  have hpart6 : anticodesOfDim A 6 =
      (lines 0).image (slotAnticode 0) ∪ (lines 1).image (slotAnticode 1) := by
    ext B; simp only [mem_anticodesOfDim_iff, Finset.mem_union, Finset.mem_image, lines,
      Finset.mem_filter, Finset.mem_univ, true_and]; constructor
    · rintro ⟨hBA, hdim⟩; rcases mem_ravagnaniAnticodes_iff.mp hBA with ⟨i, hi, W, rfl⟩
      rw [finrank_slotAnticode hpos, show totalDim dims / dims i = 6 by rw [hi, htot, hn₁]] at hdim
      have hW1 : Module.finrank (ZMod 2) ↥W = 1 :=
        mul_left_cancel₀ (by decide : (6 : ℕ) ≠ 0) (hdim.trans (mul_one 6).symm)
      fin_cases i
      · exact Or.inl ⟨W, hW1, rfl⟩
      · exact Or.inr ⟨W, hW1, rfl⟩
      · exact absurd hi (by simp [dims])
    · rintro (⟨W, hW, rfl⟩ | ⟨W, hW, rfl⟩) <;> exact ⟨mem_ravagnaniAnticodes_iff.mpr
        ⟨_, by simp [dims], W, rfl⟩, by rw [ceWclB_slot_finrank rfl W, hW]⟩
  have hdisj6 : Disjoint ((lines 0).image (slotAnticode 0)) ((lines 1).image (slotAnticode 1)) :=
    Finset.disjoint_left.mpr fun B h0 h1 ↦ by
      obtain ⟨W₀, hW₀, rfl⟩ := Finset.mem_image.mp h0; obtain ⟨W₁, _, heq⟩ := Finset.mem_image.mp h1
      have hW1 := (Finset.mem_filter.mp hW₀).2
      rcases slotAnticode_eq_slotAnticode_of_ne hpos (by decide : (0 : Fin 3) ≠ 1) heq.symm with
        ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [rw [finrank_bot] at hW1;
          rw [finrank_top, Module.finrank_fin_fun] at hW1] <;> simp_all [dims]
  have hsum_slot : ∀ {i : Fin 3}, dims i = 2 →
      (∑ B ∈ (lines i).image (slotAnticode i), weightDistAt A ⊤ B 1) = ((S i).card : ℚ) :=
    fun {i} hi ↦ by
    rw [Finset.sum_image fun _ _ _ _ h ↦ slotAnticode_inj hpos i h, Finset.card_biUnion
      (hbad_disj i), Nat.cast_sum]; refine Finset.sum_congr rfl fun W hW ↦ ?_
    have hW1 := (Finset.mem_filter.mp hW).2
    rw [weightDistAt_def, show { D : TensorCode (ZMod 2) dims | D ≤ (⊤ : TensorCode _ _) ⊓
          slotAnticode i W ∧ Module.finrank (ZMod 2) ↥D = 1 ∧
          ∀ B' ∈ A, D ≤ B' → B' ≤ slotAnticode i W → B' = slotAnticode i W } =
        ((bad i W : Finset _) : Set _) by
      ext D; simp only [Set.mem_ofPred_eq, Finset.mem_coe, bad, Finset.mem_filter, Finset.mem_univ,
        true_and, top_inf_eq]; refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hDW, hD1⟩ ↦ ⟨hDW, hD1, ?_⟩⟩
      intro B' hB'A hDB' hB'W; rcases mem_ravagnaniAnticodes_iff.mp hB'A with ⟨k, hk, W', rfl⟩
      have h1 : 1 ≤ Module.finrank (ZMod 2) ↥(slotAnticode k W') :=
        hD1 ▸ Submodule.finrank_mono hDB'
      have hle : Module.finrank (ZMod 2) ↥(slotAnticode k W') ≤ 6 := (ceWclB_slot_finrank hi W ▸
        hW1 ▸ mul_one 6 : Module.finrank _ ↥(slotAnticode i W) = 6) ▸ Submodule.finrank_mono hB'W
      have hdiv : totalDim dims / dims k = 6 := by rw [hk, htot, hn₁]
      rw [finrank_slotAnticode hpos, hdiv] at h1 hle; exact Submodule.eq_of_le_of_finrank_eq hB'W
        (by rw [finrank_slotAnticode hpos, hdiv, ceWclB_slot_finrank hi W, hW1]; omega),
      Set.ncard_coe_finset]
  have hW6 : weightDist A ⊤ 1 6 = ((S 0).card + (S 1).card : ℚ) := by
    rw [weightDist_def, hpart6, Finset.sum_union hdisj6, hsum_slot rfl, hsum_slot rfl]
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
        have hmap : ∀ {i : Fin 3} (h : dims i = dims i)
              (W : Submodule (ZMod 2) (Fin (dims i) → ZMod 2)),
            W.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr h)).toLinearMap = W :=
          fun h W ↦ slotTuple_map_self _ h W
        have hdim3 : Module.finrank (ZMod 2) ↥(slotAnticode 0 L ⊓ slotAnticode 1 M) = 3 := by
          rw [slotAnticode_def, slotAnticode_def, closureSubspace_inf, finrank_closureSubspace,
            Fin.prod_univ_three]
          have h0 : (if h : (0 : Fin 3) = 0 then L.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
                (finCongr (congrArg dims h))).toLinearMap else ⊤) ⊓
              (if h : (0 : Fin 3) = 1 then M.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
                (finCongr (congrArg dims h))).toLinearMap else ⊤) = L := by
            rw [dite_eq_left_of_eq_true (eq_true rfl),
              dite_eq_right_of_eq_false (eq_false (by decide)), inf_top_eq, hmap]
          have h1 : (if h : (1 : Fin 3) = 0 then L.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
                (finCongr (congrArg dims h))).toLinearMap else ⊤) ⊓
              (if h : (1 : Fin 3) = 1 then M.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
                (finCongr (congrArg dims h))).toLinearMap else ⊤) = M := by
            rw [dite_eq_right_of_eq_false (eq_false (by decide)),
              dite_eq_left_of_eq_true (eq_true rfl), top_inf_eq, hmap]
          have h2 : (if h : (2 : Fin 3) = 0 then L.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
                (finCongr (congrArg dims h))).toLinearMap else ⊤) ⊓
              (if h : (2 : Fin 3) = 1 then M.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
                (finCongr (congrArg dims h))).toLinearMap else ⊤) = ⊤ := by
            rw [dite_eq_right_of_eq_false (eq_false (by decide)),
              dite_eq_right_of_eq_false (eq_false (by decide)), top_inf_eq]
          rw [h0, h1, h2, hL, hM, finrank_top, Module.finrank_fin_fun]
          decide
        rw [Submodule.card_le_and_finrank_eq _ 1, hdim3, ZMod.card, qBinom_one_right]; decide),
      Finset.sum_const, Finset.card_product, hlines_c rfl, hlines_c rfl]; decide
  let allLines := Finset.univ.filter fun D : TensorCode (ZMod 2) dims ↦
    Module.finrank (ZMod 2) ↥D = 1
  have hall_card : allLines.card = 4095 := by
    rw [Submodule.card_finrank_eq, finrank_tensorSpace, htot, ZMod.card, qBinom_one_right]; norm_num
  have hS_sub : ∀ i, S i ⊆ allLines := fun i D hD ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (Finset.mem_filter.mp (Finset.mem_biUnion.mp hD).choose_spec.2).2.2⟩
  have hgood : allLines \ (S 0 ∪ S 1) = Finset.univ.filter fun D : TensorCode (ZMod 2) dims ↦
      D ≤ (⊤ : TensorCode (ZMod 2) dims) ⊓ ⊤ ∧ Module.finrank (ZMod 2) ↥D = 1 ∧
        ∀ B' ∈ A, D ≤ B' → B' ≤ ⊤ → B' = ⊤ := by
    ext D; simp only [allLines, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, S, Finset.mem_biUnion, bad, lines, top_inf_eq]; constructor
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
        rw [ceWclB_slot_finrank hi W, hW, finrank_top, finrank_tensorSpace, htot] at hdim
        simp at hdim
      rintro (⟨L, hL, hDL, _⟩ | ⟨M, hM, hDM, _⟩)
      exacts [hbad 0 rfl L hL hDL, hbad 1 rfl M hM hDM]
  have hA12 : anticodesOfDim A 12 = {⊤} := by
    ext B; rw [mem_anticodesOfDim_iff, Finset.mem_singleton]
    have htopR := (bot_top_mem_anticodeFamily (Fq := ZMod 2) hdims .R).2
    rw [RefinedKind.toAnticodeKind_R, anticodeFamily_R] at htopR
    exact ⟨fun ⟨_, h⟩ ↦
        Submodule.eq_top_of_finrank_eq (h.trans (by rw [finrank_tensorSpace, htot])),
      fun h ↦ h ▸ ⟨htopR, by rw [finrank_top, finrank_tensorSpace, htot]⟩⟩
  have hW12 : weightDist A ⊤ 1 12 = ((allLines.card - (S 0 ∪ S 1).card : ℕ) : ℚ) := by
    rw [weightDist_def, hA12, Finset.sum_singleton, weightDistAt_def,
      show { D : TensorCode (ZMod 2) dims | D ≤ (⊤ : TensorCode (ZMod 2) dims) ⊓ ⊤ ∧
          Module.finrank (ZMod 2) ↥D = 1 ∧ ∀ B' ∈ A, D ≤ B' → B' ≤ ⊤ → B' = ⊤ } =
        ((allLines \ (S 0 ∪ S 1) : Finset _) : Set _) by rw [hgood]; ext D; simp,
      Set.ncard_coe_finset,
      Finset.card_sdiff_of_subset (Finset.union_subset (hS_sub 0) (hS_sub 1))]
  have hcSum : ((S 0).card : ℚ) + ((S 1).card : ℚ) = ((S 0 ∪ S 1).card : ℚ) + 63 := by
    have := Finset.card_union_add_card_inter (S 0) (S 1); rw [hcS01] at this
    exact_mod_cast this.symm
  rw [hW6, hW12, Nat.cast_sub (Finset.card_le_card (Finset.union_subset (hS_sub 0) (hS_sub 1))),
    hall_card]; push_cast; linarith

/-- Counterexample showing `prop:WclB` (`L1581`) fails for multi-slot
$\mathcal{A}^{\mathrm{R}}$ when $|\delta_1| > 1$: on `Fq = ZMod 2`,
`dims = ![2, 2, 3]`, `C = ⊤`, `j = 1`, evaluating `refinedWeightEnum .R C 1` at `(1, 1)` yields
`4158`, whereas evaluating the `prop:WclB` $q$-Bernstein sum at `(1, 1)` yields `4095`. -/
theorem counterexample_prop_WclB_multi_slot_R :
    let dims : Fin 3 → ℕ := ![2, 2, 3]
    let C : TensorCode (ZMod 2) dims := ⊤
    IsTensorDims dims ∧ (firstDeltaSet dims).card = 2 ∧
      (MvPolynomial.eval fun _ ↦ (1 : ℚ)) (refinedWeightEnum .R C 1) = 4158 ∧
      (MvPolynomial.eval fun _ ↦ (1 : ℚ))
        (∑ a ∈ (nLatR dims).filter
            (fun a ↦ (tensorWeight (ravagnaniAnticodes (ZMod 2) dims) C 1 : ℤ) ≤ tupleProd a),
          MvPolynomial.C (refinedNormMoment .R C 1 a) *
            ∏ i : Fin 3,
              qBernsteinEval (MvPolynomial.C (Fintype.card (ZMod 2) : ℚ)) (dims i) (a i).toNat
                (MvPolynomial.X (Sum.inl i)) (MvPolynomial.X (Sum.inr i))) = 4095 ∧
      (4158 : ℚ) ≠ 4095 := by
  let dims : Fin 3 → ℕ := ![2, 2, 3]; let A := ravagnaniAnticodes (ZMod 2) dims
  have hdims : IsTensorDims dims := ceWclB_isTensorDims; have hpos := dims_pos_of_isTensorDims hdims
  have htot : totalDim dims = 12 := by rw [totalDim_def]; decide
  have hn₁ : firstDim dims = 2 := by rw [firstDim_of_pos dims (by decide)]; decide
  have hδ1_set : firstDeltaSet dims = {0, 1} := by
    ext s; fin_cases s <;> simp [firstDeltaSet_def, dims]
  have hδ1 : (firstDeltaSet dims).card = 2 := by rw [hδ1_set]; decide
  have hwt1 : tensorWeight A ⊤ 1 = 6 := by
    let e0 : Submodule (ZMod 2) (Fin (dims 0) → ZMod 2) := Submodule.span (ZMod 2) {![1, 0]}
    have he0 : Module.finrank (ZMod 2) ↥e0 = 1 :=
      finrank_span_singleton fun h ↦ by have h0 := congr_fun h 0; revert h0; decide
    have hB0 : Module.finrank (ZMod 2) ↥(slotAnticode (dims := dims) 0 e0) = 6 := by
      rw [ceWclB_slot_finrank rfl e0, he0]
    refine le_antisymm (hB0 ▸ tensorWeight_le_of_mem (mem_ravagnaniAnticodes_iff.mpr
      ⟨0, by simp [dims], e0, rfl⟩) (by rw [top_inf_eq, hB0]; decide)) ?_
    rw [tensorWeight_def]; split_ifs with hex
    · refine le_csInf ⟨_, hex.choose, hex.choose_spec.1, hex.choose_spec.2, rfl⟩ ?_
      rintro d ⟨B, hBA, hjB, rfl⟩; rcases mem_ravagnaniAnticodes_iff.mp hBA with ⟨i, hi, W, rfl⟩
      have hWp : 1 ≤ Module.finrank (ZMod 2) ↥W := by_contra fun h0 ↦ by
        rw [Submodule.finrank_eq_zero.mp (by omega : Module.finrank (ZMod 2) ↥W = 0),
          slotAnticode_bot_eq, top_inf_eq, finrank_bot] at hjB; omega
      rw [finrank_slotAnticode hpos, show totalDim dims / dims i = 6 by rw [hi, htot, hn₁]]
      nlinarith
    · rw [htot, ravagnaniStep_def, htot, hn₁]; decide
  have hdual1 : dualTensorWeight A (dualCode (⊤ : TensorCode (ZMod 2) dims)) 1 = 18 := by
    rw [dualTensorWeight_def, dualCode_top, tensorWeight_def, ite_eq_right fun ⟨_, _, hjB⟩ ↦ by
      rw [bot_inf_eq, finrank_bot] at hjB; omega, htot, ravagnaniStep_def, htot, hn₁]
  have hrhs : (MvPolynomial.eval fun _ ↦ (1 : ℚ))
      (∑ a ∈ (nLatR dims).filter (fun a ↦ (tensorWeight A ⊤ 1 : ℤ) ≤ tupleProd a),
        MvPolynomial.C (refinedNormMoment .R (⊤ : TensorCode (ZMod 2) dims) 1 a) *
          ∏ i : Fin 3, qBernsteinEval (MvPolynomial.C (Fintype.card (ZMod 2) : ℚ)) (dims i)
            (a i).toNat (MvPolynomial.X (Sum.inl i)) (MvPolynomial.X (Sum.inr i))) = 4095 := by
    rw [map_sum, Finset.sum_eq_single (fullTuple dims)]
    · have hprod1 : (MvPolynomial.eval fun _ ↦ (1 : ℚ)) (∏ i : Fin 3, qBernsteinEval
          (MvPolynomial.C (Fintype.card (ZMod 2) : ℚ)) (dims i) ((fullTuple dims i).toNat)
          (MvPolynomial.X (Sum.inl i)) (MvPolynomial.X (Sum.inr i))) = 1 := by
        rw [map_prod]; exact Finset.prod_eq_one fun i _ ↦ by simp [qBernsteinEval_def]
      have hprod12 : tupleProd (fullTuple dims) = 12 := by
        rw [tupleProd_def, Fin.prod_univ_three]; simp [dims]
      rw [map_mul, MvPolynomial.eval_C, hprod1, mul_one,
        refinedNormMoment_of_gt_of_pred .R ⊤ 1 ((inZLat_R dims _).mpr
          (mem_nLatR_iff.mp (nLat_R dims ▸ fullTuple_mem_nLat hdims .R)).2)
          (by rw [RefinedKind.toAnticodeKind_R, anticodeFamily_R, hwt1, hprod12]; decide)
          (by rw [RefinedKind.toAnticodeKind_R, anticodeFamily_R, hdual1, htot, hprod12]; decide)
          (by rw [refinedZetaPred_R, hprod12, htot, hn₁]; exact dvd_mul_right _ _),
        finrank_top, finrank_tensorSpace, htot, ZMod.card, hprod12]; norm_num [intQBinom_def]
    · intro a ha hne
      have haCl := nLat_subset_nLatCl dims .R (nLat_R dims ▸ (Finset.mem_filter.mp ha).1)
      obtain ⟨i₀, hi₀⟩ : ∃ i : Fin 3, (a i).toNat < dims i := by_contra fun hall ↦ hne <| by
        push Not at hall; funext i; have := (mem_nLatCl_iff.mp haCl i).1
        have := (mem_nLatCl_iff.mp haCl i).2; have := hall i; rw [fullTuple_apply]; omega
      rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ i₀) (by
        simp only [qBernsteinEval_def, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
          map_prod, map_sub, one_pow, mul_one]
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero
          (Finset.mem_range.mpr (Nat.sub_pos_of_lt hi₀)) (by simp))), mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨nLat_R dims ▸ fullTuple_mem_nLat hdims .R,
        by rw [hwt1, tupleProd_def, Fin.prod_univ_three]; simp [dims]⟩) hnot
  have hsplit : ∀ a ∈ nLatR dims,
      tupleProd a = ((6 : ℕ) : ℤ) ∨ tupleProd a = ((12 : ℕ) : ℤ) := fun a ha ↦ by
    rcases inZLatR_iff.mp (mem_nLatR_iff.mp ha).2 with ⟨i, hi⟩
    have hi01 : i = 0 ∨ i = 1 := by simpa [hδ1_set] using (inZLatRAt_iff.mp hi).1
    have hcl := mem_nLatCl_iff.mp (nLat_subset_nLatCl dims .R (nLat_R dims ▸ ha)) i
    have hall := (inZLatRAt_iff.mp hi).2; rw [tupleProd_def, Fin.prod_univ_three]
    rcases hi01 with rfl | rfl
    · have : a 0 = 1 ∨ a 0 = 2 := by have := hcl.1; have := hcl.2; change a 0 ≤ 2 at this; omega
      rcases this with h | h <;> simp [h, hall 1 (by decide), hall 2 (by decide), dims]
    · have : a 1 = 1 ∨ a 1 = 2 := by have := hcl.1; have := hcl.2; change a 1 ≤ 2 at this; omega
      rcases this with h | h <;> simp [h, hall 0 (by decide), hall 2 (by decide), dims]
  have hlhs : (MvPolynomial.eval fun _ ↦ (1 : ℚ))
      (refinedWeightEnum .R (⊤ : TensorCode (ZMod 2) dims) 1) = 4158 := by
    rw [refinedWeightEnum_def, map_sum]; simp only [map_mul, MvPolynomial.eval_C, map_prod,
      map_pow, MvPolynomial.eval_X, one_pow, mul_one, Finset.prod_const_one, nLat_R]
    rw [← Finset.sum_filter_add_sum_filter_not (nLatR dims) (fun x ↦ tupleProd x = ((6 : ℕ) : ℤ)),
      show (nLatR dims).filter (fun x ↦ ¬tupleProd x = ((6 : ℕ) : ℤ)) =
        (nLatR dims).filter (fun x ↦ tupleProd x = ((12 : ℕ) : ℤ)) from by
          ext x; simp only [Finset.mem_filter]; exact ⟨fun ⟨hx, hne⟩ ↦
            ⟨hx, (hsplit x hx).resolve_left hne⟩, fun ⟨hx, h12⟩ ↦ ⟨hx, by omega⟩⟩,
      ← nLat_R dims, ← weightDist_eq_sum_refinedWeightDist hdims .R ⊤ 1 (a := 6) (by decide),
      ← weightDist_eq_sum_refinedWeightDist hdims .R ⊤ 1 (a := 12) (by decide),
      RefinedKind.toAnticodeKind_R, anticodeFamily_R]
    exact ceWclB_W6_add_W12
  exact ⟨hdims, hδ1, hlhs, hrhs, by norm_num⟩

end Papers.arxiv_2212_06249
