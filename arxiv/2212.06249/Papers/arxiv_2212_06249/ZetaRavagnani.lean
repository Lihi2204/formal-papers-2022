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

public import Papers.arxiv_2212_06249.ZetaBasics

/-!
# Section 5: Ravagnani Tensor Zeta Polynomials and Homogeneous Bell Basis

This module formalizes the second half of Section 5 (`sec:zetaR`) of Giuseppe Cotardo,
*Zeta Functions for Tensor Codes* (`arXiv:2212.06249v1`), under standard Lean axioms:

* Universal Ravagnani tensor zeta polynomial and uniqueness (`thm:zetapol`).
* $j$-TBMD specialization (`cor:binomTBMD`), zeta/polynomial cross-identity, and homogeneous
  ordinary Bell $\beta$-basis expansions (`thm:zetaandpolbeta`, `cor:betaba`, Corollary L1320).

## Source correspondence

* `Zeta_Functions_for_Tensor_Codes.tex` (`arXiv:2212.06249v1`), Section 5:
  `thm:zetapol`, `cor:binomTBMD`, `thm:zetaandpolbeta`, `cor:betaba`.

## Formalization notes

* `cor:binomTBMD` (`L1217–1219`): misses step factor $\frac{n}{n_1}$ on $a$ in (1) and writes
  $\frac{n}{n_1}(\rho - s)$ inside the floor (`counterexample_cor_binomTBMD_floor`).
* `cor:betaba` (`L1316`): writes $b_b^{(\mathrm{R}, j)}$ instead of
  $b_{b n / n_1}^{(\mathrm{R}, j)}$ (`counterexample_cor_betaba_step`).
-/

public section

namespace Papers.arxiv_2212_06249

open scoped BigOperators

local instance instFiniteDimensionalTensorSpaceZetaRav (Fq : Type*) [Field Fq] {r : ℕ}
    (dims : Fin r → ℕ) : FiniteDimensional Fq (TensorSpace Fq dims) :=
  Module.Finite.equiv
    (PiTensorProduct.piFunEquiv (R := Fq) (fun i : Fin r ↦ Fin (dims i))).symm

private theorem isTensorDims_hr {r : ℕ} {dims : Fin r → ℕ} (h : IsTensorDims dims) : 0 < r :=
  by have := (isTensorDims_iff.mp h).1; omega

private theorem dims_pos {r : ℕ} {dims : Fin r → ℕ} (h : IsTensorDims dims) (i : Fin r) :
    0 < dims i := by
  have := (isTensorDims_iff.mp h).2.2.1 i; have := (isTensorDims_iff.mp h).2.1; omega

private theorem firstDim_pos {r : ℕ} {dims : Fin r → ℕ} (h : IsTensorDims dims) :
    0 < firstDim dims := by have := (isTensorDims_iff.mp h).2.1; omega

private theorem firstDim_mul_step {r : ℕ} {dims : Fin r → ℕ} (h : IsTensorDims dims) :
    firstDim dims * ravagnaniStep dims = totalDim dims := by
  have hr := isTensorDims_hr h; rw [ravagnaniStep_def, firstDim_of_pos dims hr, totalDim_def]
  exact Nat.mul_div_cancel' (Finset.dvd_prod_of_mem dims (Finset.mem_univ (⟨0, hr⟩ : Fin r)))

private theorem step_pos {r : ℕ} {dims : Fin r → ℕ} (h : IsTensorDims dims) :
    0 < ravagnaniStep dims := Nat.pos_of_ne_zero fun h0 ↦ by
  have ht := firstDim_mul_step h
  rw [h0, mul_zero, totalDim_def, eq_comm, Finset.prod_eq_zero_iff] at ht
  rcases ht with ⟨i, _, hi⟩; exact (dims_pos h i).ne' hi


private theorem isTensorDims_two {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : IsTensorDims ![a, b] := by
  rw [isTensorDims_iff, firstDim_of_pos _ (by decide), lastDim_of_pos _ (by decide)]
  exact ⟨le_rfl, ha, fun i ↦ by fin_cases i <;> simp [hab], fun i ↦ by fin_cases i <;> simp [hab]⟩

private theorem isTensorDims_223 : IsTensorDims (![2, 2, 3]) := by
  rw [isTensorDims_iff, firstDim_of_pos (![2, 2, 3]) (by decide),
    lastDim_of_pos (![2, 2, 3]) (by decide)]
  refine ⟨by decide, by decide, fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> decide

private theorem slotAnticode_inj {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (h : ∀ j : Fin r, 0 < dims j) (i : Fin r) :
    Function.Injective (slotAnticode (Fq := Fq) (dims := dims) i) := fun _ _ e ↦
  le_antisymm ((slotAnticode_le_slotAnticode_same_iff h).mp e.le)
    ((slotAnticode_le_slotAnticode_same_iff h).mp e.ge)

private theorem finrank_slotAnticode_eq_iff {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (hdims : IsTensorDims dims) (i : Fin r) (W : Submodule Fq (Fin (dims i) → Fq)) (a : ℕ) :
    Module.finrank Fq ↥(slotAnticode i W) = a ↔
      totalDim dims ∣ a * dims i ∧ Module.finrank Fq ↥W = a * dims i / totalDim dims := by
  have hpos := dims_pos hdims
  have htot : 0 < totalDim dims := by rw [totalDim_def]; exact Finset.prod_pos fun j _ ↦ hpos j
  have hmul : (totalDim dims / dims i) * dims i = totalDim dims :=
    Nat.div_mul_cancel (by rw [totalDim_def]; exact Finset.dvd_prod_of_mem dims (Finset.mem_univ i))
  rw [finrank_slotAnticode hpos i W]; refine ⟨fun h ↦ ?_, fun ⟨⟨d, hd⟩, hW⟩ ↦
    Nat.eq_of_mul_eq_mul_right (hpos i) (by rw [hW, hd, Nat.mul_div_right _ htot, mul_right_comm,
      hmul])⟩
  have ham : a * dims i = totalDim dims * Module.finrank Fq ↥W := by rw [← h, mul_right_comm, hmul]
  exact ⟨⟨_, ham⟩, by rw [ham, Nat.mul_div_right _ htot]⟩

private theorem totalDim_dvd_mul_firstDim_iff {r : ℕ} {dims : Fin r → ℕ} (h : IsTensorDims dims)
    (a : ℤ) : (totalDim dims : ℤ) ∣ a * (firstDim dims : ℤ) ↔ (ravagnaniStep dims : ℤ) ∣ a := by
  have h1 : (totalDim dims : ℤ) = (ravagnaniStep dims : ℤ) * (firstDim dims : ℤ) := by
    exact_mod_cast (firstDim_mul_step h).symm.trans (mul_comm _ _)
  rw [h1]; exact Int.mul_dvd_mul_iff_right (by exact_mod_cast (firstDim_pos h).ne')

private theorem totalDim_nat_dvd_mul_firstDim_iff {r : ℕ} {dims : Fin r → ℕ}
    (h : IsTensorDims dims) (a : ℕ) :
    totalDim dims ∣ a * firstDim dims ↔ ravagnaniStep dims ∣ a := by
  rw [← (mul_comm _ _).trans (firstDim_mul_step h)]
  exact Nat.mul_dvd_mul_iff_right (firstDim_pos h)

private theorem mul_firstDim_div_totalDim {r : ℕ} {dims : Fin r → ℕ} (h : IsTensorDims dims)
    (a : ℕ) : a * firstDim dims / totalDim dims = a / ravagnaniStep dims := by
  rw [← (mul_comm _ _).trans (firstDim_mul_step h)]
  exact Nat.mul_div_mul_right a (ravagnaniStep dims) (firstDim_pos h)

private theorem powerSeries_mul_right_cancel {A₁ A₂ B : PowerSeries ℚ}
    (hB0 : PowerSeries.constantCoeff B ≠ 0) (h : A₁ * B = A₂ * B) : A₁ = A₂ :=
  let hun := (powerSeries_eq_mul_homogBell_quotient (A₁ * B) hB0).2
  (hun A₁ (mul_comm A₁ B)).trans (hun A₂ (h.trans (mul_comm A₂ B))).symm

private theorem sum_range_mul_dvd {M : Type*} [AddCommMonoid M] {N m : ℕ} (hm : 0 < m)
    (g : ℕ → M) : (∑ b ∈ (Finset.range (N * m + 1)).filter (m ∣ ·), g b) =
      ∑ b' ∈ Finset.range (N + 1), g (b' * m) :=
  Finset.sum_bij (fun b _ ↦ b / m)
    (fun b hb ↦ by rcases Finset.mem_filter.mp hb with ⟨h, q, rfl⟩
                   rw [Finset.mem_range] at h ⊢; rw [Nat.mul_div_cancel_left q hm]; nlinarith)
    (fun _ h₁ _ h₂ e ↦ by rw [← Nat.div_mul_cancel (Finset.mem_filter.mp h₁).2,
      ← Nat.div_mul_cancel (Finset.mem_filter.mp h₂).2, e])
    (fun b' hb' ↦ ⟨b' * m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (by rw [Finset.mem_range] at hb'; nlinarith), dvd_mul_left m b'⟩, Nat.mul_div_cancel b' hm⟩)
    fun b hb ↦ congrArg g (Nat.div_mul_cancel (Finset.mem_filter.mp hb).2).symm

private noncomputable def stepMap (m : ℕ) (A : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ if m ∣ k then PowerSeries.coeff (k / m) A else 0

private theorem stepMap_mul {m : ℕ} (hm : 0 < m) (A B : PowerSeries ℚ) :
    stepMap m (A * B) = stepMap m A * stepMap m B := by
  ext k; simp only [stepMap, PowerSeries.coeff_mk]; by_cases hmk : m ∣ k
  · rcases hmk with ⟨d, rfl⟩
    rw [ite_eq_left (dvd_mul_right m d), Nat.mul_div_cancel_left d hm, PowerSeries.coeff_mul,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_comm m d]
    symm; rw [← Finset.sum_filter_of_ne (p := fun v ↦ m ∣ v) fun v _ hne ↦ by
        by_contra hnd; exact hne (by simp [hnd]), sum_range_mul_dvd hm]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have _ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    simp only [PowerSeries.coeff_mk, ite_eq_left (dvd_mul_left m u), Nat.mul_div_cancel u hm,
      ← Nat.sub_mul d u m, ite_eq_left (dvd_mul_left m (d - u)), Nat.mul_div_cancel (d - u) hm]
  · rw [ite_eq_right hmk, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine (Finset.sum_eq_zero fun v hv ↦ ?_).symm
    have hvk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv); simp only [PowerSeries.coeff_mk]
    split_ifs with h₁ h₂
    · exact absurd (Nat.sub_add_cancel hvk ▸ dvd_add h₂ h₁) hmk
    all_goals simp

private theorem stepMap_inj {m : ℕ} (hm : 0 < m) {A B : PowerSeries ℚ}
    (h : stepMap m A = stepMap m B) : A = B := by
  ext k; simpa [stepMap, dvd_mul_right, hm] using congrArg (PowerSeries.coeff (m * k)) h

private theorem coeff_poly_comp_X_pow {m : ℕ} (hm : 0 < m) (P : Polynomial ℚ) (k : ℕ) :
    (P.comp (Polynomial.X ^ m)).coeff k = if m ∣ k then P.coeff (k / m) else 0 := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp,
    ← pow_mul, ← Polynomial.lcoeff_apply, map_sum]
  by_cases hmk : m ∣ k
  · rcases hmk with ⟨d, rfl⟩; rw [ite_eq_left (dvd_mul_right m d), Nat.mul_div_cancel_left d hm]
    by_cases hd : d < P.natDegree + 1
    · rw [Finset.sum_eq_single d]
      · simp
      · exact fun i _ hid ↦ by
          simp [show m * d ≠ m * i from mt (Nat.mul_left_cancel hm) hid.symm]
      · exact fun h ↦ absurd (Finset.mem_range.mpr hd) h
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Finset.sum_eq_zero]
      intro i hi; rw [Finset.mem_range] at hi
      simp [show m * d ≠ m * i from fun h ↦ hd (by have := Nat.mul_left_cancel hm h; omega)]
  · rw [ite_eq_right hmk]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [show k ≠ m * i from fun h ↦ hmk ⟨i, h⟩]

private theorem ce_tbmd_eval_23 :
    let dims : Fin 2 → ℕ := ![2, 3]
    let C : TensorCode (ZMod 2) dims := ⊤
    IsTensorDims dims ∧ totalDim dims = 6 ∧ firstDim dims = 2 ∧ ravagnaniStep dims = 3 ∧
      Module.finrank (ZMod 2) ↥C = 6 ∧ IsJTBMD (ravagnaniAnticodes (ZMod 2) dims) C 1 := by
  have hdims := isTensorDims_two (by decide) (by decide : 2 ≤ 3)
  have htot : totalDim (![2, 3]) = 6 := by rw [totalDim_def]; decide
  have hn1 : firstDim (![2, 3]) = 2 := by rw [firstDim_of_pos _ (by decide)]; decide
  have hm : ravagnaniStep (![2, 3]) = 3 := by rw [ravagnaniStep_def, htot, hn1]
  refine ⟨hdims, htot, hn1, hm, by rw [finrank_top, finrank_tensorSpace, htot], ?_⟩
  rw [isJTBMD_iff, dualTensorWeight_ravagnani_eq, dualCode_top, ravagnaniWeight_bot_one,
    ← ravagnaniWeight_def, ravagnaniWeight_top_one hdims, htot, hm]; decide

/-! ### 1. Index Sets, Anticode Counting, and `prop:ZTBMD` (`sec:zeta`) -/


private theorem sum_Icc_swap {M : Type*} [AddCommMonoid M] (lo hi : ℕ) (f : ℕ → ℕ → M) :
    (∑ a ∈ Finset.Icc lo hi, ∑ b ∈ Finset.Icc a hi, f a b) =
      ∑ b ∈ Finset.Icc lo hi, ∑ a ∈ Finset.Icc lo b, f a b := by
  rw [← Finset.sum_sigma (s := Finset.Icc lo hi) (t := fun a ↦ Finset.Icc a hi)
      (f := fun p ↦ f p.1 p.2), ← Finset.sum_sigma (s := Finset.Icc lo hi)
      (t := fun b ↦ Finset.Icc lo b) (f := fun p ↦ f p.2 p.1)]
  exact Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
    (fun ⟨_, _⟩ hp ↦ by simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ heq ↦ by
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq ⊢; exact ⟨heq.2, heq.1⟩)
    (fun ⟨b, a⟩ hp ↦ ⟨⟨a, b⟩, by
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega, rfl⟩) fun _ _ ↦ rfl

private theorem ravagnaniWeight_div_le_firstDim {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ}
    (hjk : j ≤ Module.finrank Fq ↥C) : ravagnaniWeight C j / ravagnaniStep dims ≤ firstDim dims :=
  Nat.le_of_mul_le_mul_right (by
    rw [Nat.div_mul_cancel (ravagnaniStep_dvd_ravagnaniWeight hdims C j), firstDim_mul_step hdims]
    exact ravagnaniWeight_le_totalDim_of_le_finrank hdims C hjk) (step_pos hdims)

/-! ### 3. Ravagnani Tensor Zeta Polynomial, TBMD Specialization, and Bell Basis (`sec:zetaR`) -/

/-- Vanishing of Ravagnani normalized binomial moments when `¬(ravagnaniStep dims : ℤ) ∣ a`. -/
theorem normBinomMoment_ravagnani_eq_zero_of_not_dvd {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) (j : ℕ) {a : ℤ}
    (hndvd : ¬(ravagnaniStep dims : ℤ) ∣ a) : normBinomMoment .R C j a = 0 := by
  rcases lt_or_ge a 0 with ha | ha
  · exact normBinomMoment_of_neg .R C j ha
  · by_cases hle : a ≤ (totalDim dims : ℤ) - (tensorWeight (anticodeFamily Fq dims .R) C j : ℤ) -
        (dualTensorWeight (anticodeFamily Fq dims .R) (dualCode C) 1 : ℤ)
    · rw [normBinomMoment_of_le .R C j ha hle, anticodeFamily_R, ← ravagnaniWeight_def]
      have hnd : ¬ravagnaniStep dims ∣ a.toNat + ravagnaniWeight C j := fun hd ↦ hndvd <| by
        have := Int.ofNat_dvd.mpr ((Nat.dvd_add_left
          (ravagnaniStep_dvd_ravagnaniWeight hdims C j)).mp hd)
        rwa [Int.toNat_of_nonneg ha] at this
      rw [binomMoment_ravagnani_eq_zero hdims C j
        ((totalDim_nat_dvd_mul_firstDim_iff hdims _).not.mpr hnd), zero_div]
    · exact normBinomMoment_of_gt_of_not_pred .R C j ha (lt_of_not_ge hle)
        ((anticodeZetaPred_R_iff_ravagnaniStep_dvd hdims C j a).not.mpr hndvd)

/-- Vanishing of Ravagnani zeta-polynomial coefficients at negative indices (`thm:zetapol`). -/
theorem zetaPolyCoeff_of_neg {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (hdims : IsTensorDims dims) (C : TensorCode Fq dims) (j : ℕ) {a : ℤ} (ha : a < 0) :
    zetaPolyCoeff C j a = 0 := by
  have hm : (0 : ℤ) < (ravagnaniStep dims : ℤ) := Nat.cast_pos.mpr (step_pos hdims)
  rw [zetaPolyCoeff_def]
  exact Finset.sum_eq_zero fun _ _ ↦ by rw [normBinomMoment_of_neg .R C j (by nlinarith), mul_zero]

/-- Vanishing of Ravagnani zeta-polynomial coefficients above the degree bound (`thm:zetapol`). -/
theorem zetaPolyCoeff_eq_zero_of_gt {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ}
    (hjk : j ≤ Module.finrank Fq ↥C) {a : ℤ}
    (ha : (firstDim dims : ℤ) + (j : ℤ) + 1 -
      ((ravagnaniWeight C j + ravagnaniWeight (dualCode C) 1) / ravagnaniStep dims : ℕ) < a) :
    zetaPolyCoeff C j a = 0 := by
  let q : ℚ := (Fintype.card Fq : ℚ); let m := ravagnaniStep dims
  have hq1 : (1 : ℚ) < q := Nat.one_lt_cast.mpr Fintype.one_lt_card; have hm_pos := step_pos hdims
  have hmZ : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm_pos
  have hkd : Module.finrank Fq ↥C + Module.finrank Fq ↥(dualCode C) = totalDim dims := by
    have := finrank_dualCode C; have := Submodule.finrank_le C; rw [finrank_tensorSpace] at this
    omega
  have hdual : (ravagnaniWeight (dualCode C) 1 : ℤ) ≤ (Module.finrank Fq ↥C : ℤ) + (m : ℤ) := by
    rcases Nat.eq_zero_or_pos (Module.finrank Fq ↥(dualCode C)) with h0 | hp
    · rw [show dualCode C = ⊥ from Submodule.finrank_eq_zero.mp h0, ravagnaniWeight_bot_one]
      dsimp only [m]; omega
    · have hsb := ravagnaniWeight_singleton_bound hdims (dualCode C) hp
      have := Int.mul_ediv_add_emod ((Module.finrank Fq ↥(dualCode C) : ℤ) - 1) (m : ℤ)
      have := Int.emod_lt_of_pos ((Module.finrank Fq ↥(dualCode C) : ℤ) - 1) hmZ
      change (ravagnaniWeight (dualCode C) 1 : ℤ) ≤
        (totalDim dims : ℤ) - (m : ℤ) * (((Module.finrank Fq ↥(dualCode C) : ℤ) - 1) / m) at hsb
      omega
  have hdiv_eq : ((ravagnaniWeight C j + ravagnaniWeight (dualCode C) 1) / m : ℕ) * m =
      ravagnaniWeight C j + ravagnaniWeight (dualCode C) 1 :=
    Nat.div_mul_cancel (dvd_add (ravagnaniStep_dvd_ravagnaniWeight hdims C j)
      (ravagnaniStep_dvd_ravagnaniWeight hdims (dualCode C) 1))
  have h1m : (firstDim dims : ℤ) * (m : ℤ) = (totalDim dims : ℤ) := by
    exact_mod_cast firstDim_mul_step hdims
  have h2m : (((ravagnaniWeight C j + ravagnaniWeight (dualCode C) 1) / m : ℕ) : ℤ) * (m : ℤ) =
      (ravagnaniWeight C j : ℤ) + (ravagnaniWeight (dualCode C) 1 : ℤ) := by exact_mod_cast hdiv_eq
  have hbound : (totalDim dims : ℤ) - (ravagnaniWeight C j : ℤ) -
      (ravagnaniWeight (dualCode C) 1 : ℤ) = (m : ℤ) * ((firstDim dims : ℤ) -
      ((ravagnaniWeight C j + ravagnaniWeight (dualCode C) 1) / m : ℕ)) := by linarith
  let u₀ : ℤ := (Module.finrank Fq ↥C : ℤ) + (ravagnaniWeight C j : ℤ) - (totalDim dims : ℤ)
  rw [zetaPolyCoeff_def]; refine (Finset.sum_congr rfl fun s hs ↦ ?_).trans
    (sum_qBinom_pow_intQBinom_step_eq_zero hq1 hm_pos j u₀ a)
  rw [Finset.mem_range] at hs; congr 1
  have hdiff_ge : (firstDim dims : ℤ) -
      ((ravagnaniWeight C j + ravagnaniWeight (dualCode C) 1) / m : ℕ) + 1 ≤ a - (s : ℤ) := by
    change _ < a at ha; dsimp only [m] at ha ⊢; omega
  rcases lt_or_ge (a - (s : ℤ)) 0 with hneg | hnn
  · rw [normBinomMoment_of_neg .R C j (by nlinarith)]
    have hts := ravagnaniWeight_singleton_bound hdims C hjk
    have := Int.mul_ediv_add_emod ((Module.finrank Fq ↥C : ℤ) - (j : ℤ)) (m : ℤ)
    have := Int.emod_lt_of_pos ((Module.finrank Fq ↥C : ℤ) - (j : ℤ)) hmZ
    change (ravagnaniWeight C j : ℤ) ≤
      (totalDim dims : ℤ) - (m : ℤ) * (((Module.finrank Fq ↥C : ℤ) - (j : ℤ)) / m) at hts
    have hm_le : (m : ℤ) * (a - (s : ℤ)) ≤ -(m : ℤ) := by nlinarith
    have hmul_ge : (totalDim dims : ℤ) - (ravagnaniWeight C j : ℤ) -
        (ravagnaniWeight (dualCode C) 1 : ℤ) + (m : ℤ) ≤ (m : ℤ) * (a - (s : ℤ)) := by
      rw [hbound]; nlinarith
    exact (intQBinom_of_nonneg_of_lt (by dsimp only [u₀]; linarith)
      (by dsimp only [u₀]; nlinarith)).symm
  · have harg_gt : (totalDim dims : ℤ) - (tensorWeight (anticodeFamily Fq dims .R) C j : ℤ) -
        (dualTensorWeight (anticodeFamily Fq dims .R) (dualCode C) 1 : ℤ) <
        (m : ℤ) * (a - (s : ℤ)) := by
      rw [anticodeFamily_R, ← ravagnaniWeight_def, dualTensorWeight_ravagnani_eq, hbound]; nlinarith
    rw [normBinomMoment_of_gt_of_pred .R C j (by nlinarith) harg_gt
        ((anticodeZetaPred_R_iff_ravagnaniStep_dvd hdims C j _).mpr (dvd_mul_right _ _)),
      anticodeFamily_R, ← ravagnaniWeight_def]; congr 1; dsimp only [u₀]; ring

/-- Degree upper bound for `zetaPoly C j` (`thm:zetapol`). -/
theorem natDegree_zetaPoly_le {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C : TensorCode Fq dims) (j : ℕ) : (zetaPoly C j).natDegree ≤ ((firstDim dims : ℤ) + (j : ℤ) +
      1 - ((ravagnaniWeight C j + ravagnaniWeight (dualCode C) 1) /
        ravagnaniStep dims : ℕ)).toNat := by
  rw [zetaPoly_def]; exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ a).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))

private theorem coeff_sum_C_mul_X_pow (N : ℕ) (f : ℕ → ℚ) (k : ℕ) :
    (∑ a ∈ Finset.range N, Polynomial.C (f a) * Polynomial.X ^ a).coeff k =
      if k < N then f k else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k < N
  · rw [ite_eq_left hk, Finset.sum_eq_single k (fun _ _ h ↦ by simp [Ne.symm h])
      (fun h ↦ absurd (Finset.mem_range.mpr hk) h)]; simp
  · rw [ite_eq_right hk]; exact Finset.sum_eq_zero fun a ha ↦ by
      rw [Finset.mem_range] at ha; simp [show k ≠ a by omega]

/-- Exact coefficient formula for `zetaPoly C j` (`thm:zetapol`). -/
theorem coeff_zetaPoly {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ} (hjk : j ≤ Module.finrank Fq ↥C)
    (a : ℕ) : (zetaPoly C j).coeff a = zetaPolyCoeff C j (a : ℤ) := by
  rw [zetaPoly_def, coeff_sum_C_mul_X_pow]
  split_ifs with ha
  · rfl
  · exact (zetaPolyCoeff_eq_zero_of_gt hdims C hjk (by omega)).symm

/-- Rational generating-function identity for the Ravagnani tensor zeta function (`thm:zetapol`). -/
theorem tensorZeta_mul_prod_eq_zetaPoly {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ}
    (hjk : j ≤ Module.finrank Fq ↥C) :
    tensorZeta .R C j *
        ∏ s ∈ Finset.range (j + 1),
          (1 - PowerSeries.C (((Fintype.card Fq : ℚ) ^ ravagnaniStep dims) ^ s) *
            PowerSeries.X ^ ravagnaniStep dims) =
      ((zetaPoly C j).comp (Polynomial.X ^ ravagnaniStep dims) : PowerSeries ℚ) := by
  let q : ℚ := (Fintype.card Fq : ℚ); let m := ravagnaniStep dims; let Q : ℚ := q ^ m
  have hm_pos := step_pos hdims
  have hprod : (∏ s ∈ Finset.range (j + 1), (1 - PowerSeries.C (Q ^ s) * PowerSeries.X ^ m)) =
      ∑ s ∈ Finset.range (j + 2), PowerSeries.C
        (qBinom Q (j + 1) s * (-1 : ℚ) ^ s * Q ^ (s.choose 2)) * PowerSeries.X ^ (m * s) := by
    rw [show (∏ s ∈ Finset.range (j + 1), (1 - PowerSeries.C (Q ^ s) * PowerSeries.X ^ m)) =
        ∏ s ∈ Finset.range (j + 1), (1 - (PowerSeries.C Q) ^ s * PowerSeries.X ^ m) from
      Finset.prod_congr rfl fun _ _ ↦ by rw [map_pow],
      ← sum_qBinom_neg_one_pow_mul (PowerSeries.C Q) 1 (PowerSeries.X ^ m) (j + 1)]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [map_mul, map_pow, map_neg, map_one, RingHom.map_qBinom, one_pow, mul_one,
        ← pow_mul]
  change tensorZeta .R C j *
      (∏ s ∈ Finset.range (j + 1), (1 - PowerSeries.C (Q ^ s) * PowerSeries.X ^ m)) = _
  rw [hprod, Finset.mul_sum]; ext k
  rw [map_sum, Polynomial.coeff_coe, coeff_poly_comp_X_pow hm_pos, Finset.sum_congr rfl fun s _ ↦ by
    rw [show tensorZeta .R C j * (PowerSeries.C (qBinom Q (j + 1) s * (-1 : ℚ) ^ s *
          Q ^ (s.choose 2)) * PowerSeries.X ^ (m * s)) = PowerSeries.C (qBinom Q (j + 1) s *
          (-1 : ℚ) ^ s * Q ^ (s.choose 2)) * (PowerSeries.X ^ (m * s) * tensorZeta .R C j) by ring,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']]
  by_cases hmk : m ∣ k
  · rcases hmk with ⟨d, rfl⟩
    rw [ite_eq_left (dvd_mul_right m d), Nat.mul_div_cancel_left d hm_pos,
      coeff_zetaPoly hdims C hjk, zetaPolyCoeff_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; congr 1
    rcases le_or_gt s d with hsd | hds
    · rw [ite_eq_left (Nat.mul_le_mul_left m hsd), coeff_tensorZeta,
        ← Nat.mul_sub_left_distrib, Nat.cast_mul, Int.ofNat_sub hsd]
    · rw [ite_eq_right (not_le.mpr (Nat.mul_lt_mul_of_pos_left hds hm_pos)),
        normBinomMoment_of_neg .R C j (by nlinarith : (m : ℤ) * ((d : ℤ) - (s : ℤ)) < 0)]
  · rw [ite_eq_right hmk]; refine Finset.sum_eq_zero fun s _ ↦ ?_; split_ifs with hle
    · have hndvd : ¬(m : ℤ) ∣ ((k - m * s : ℕ) : ℤ) := fun ⟨q', hq'⟩ ↦ hmk <| by
        have := dvd_add (Int.ofNat_dvd.mp ⟨q', hq'⟩) (dvd_mul_right m s)
        rwa [Nat.sub_add_cancel hle] at this
      rw [coeff_tensorZeta, normBinomMoment_ravagnani_eq_zero_of_not_dvd hdims C j hndvd, mul_zero]
    · rw [mul_zero]

/-- Uniqueness of the Ravagnani tensor zeta polynomial (`thm:zetapol`). -/
theorem eq_zetaPoly_of_tensorZeta_mul_prod_eq {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ}
    (hjk : j ≤ Module.finrank Fq ↥C) {P : Polynomial ℚ}
    (hP : tensorZeta .R C j *
        ∏ s ∈ Finset.range (j + 1),
          (1 - PowerSeries.C (((Fintype.card Fq : ℚ) ^ ravagnaniStep dims) ^ s) *
            PowerSeries.X ^ ravagnaniStep dims) =
      ((P.comp (Polynomial.X ^ ravagnaniStep dims) : Polynomial ℚ) : PowerSeries ℚ)) :
    P = zetaPoly C j := by
  have hm_pos := step_pos hdims; ext a
  have hc := congrArg (PowerSeries.coeff (ravagnaniStep dims * a))
    (hP.symm.trans (tensorZeta_mul_prod_eq_zetaPoly hdims C hjk))
  simpa [coeff_poly_comp_X_pow hm_pos, dvd_mul_right, hm_pos] using hc

/-- Normalized binomial moments of a Ravagnani $j$-TBMD code (`cor:binomTBMD`(1)). -/
theorem normBinomMoment_ravagnani_of_isJTBMD {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j s : ℕ}
    (hj1 : 1 ≤ j) (hjs : j ≤ s) (hs : s ≤ Module.finrank Fq ↥C)
    (htbmd : IsJTBMD (ravagnaniAnticodes Fq dims) C j) {a : ℤ} (ha : 0 ≤ a) :
    normBinomMoment .R C s a =
      if (ravagnaniStep dims : ℤ) ∣ a then
        tbmdNormMoment (Fintype.card Fq : ℚ) dims (Module.finrank Fq ↥C % ravagnaniStep dims) s
          (a / (ravagnaniStep dims : ℤ))
      else 0 := by
  classical
  have hm_pos := step_pos hdims; let m := ravagnaniStep dims
  have htbmd_s : IsJTBMD (ravagnaniAnticodes Fq dims) C s := by
    rw [isJTBMD_iff] at htbmd ⊢; have := ravagnaniWeight_mono C hjs
    simp only [ravagnaniWeight_def] at this; omega
  have htmrd := isJTMRD_iff.mp (htbmd_s.isJTMRD hdims (hj1.trans hjs) (Or.inl hs))
  have hed : Int.ediv ((Module.finrank Fq ↥C : ℤ) - (s : ℤ)) (m : ℤ) =
      ((Module.finrank Fq ↥C / m : ℕ) : ℤ) +
        Int.ediv (((Module.finrank Fq ↥C % m : ℕ) : ℤ) - (s : ℤ)) (m : ℤ) := by
    change ((Module.finrank Fq ↥C : ℤ) - (s : ℤ)) / (m : ℤ) = ((Module.finrank Fq ↥C / m : ℕ) : ℤ)
      + (((Module.finrank Fq ↥C % m : ℕ) : ℤ) - (s : ℤ)) / (m : ℤ)
    have hdiv_mod : ((Module.finrank Fq ↥C % m : ℕ) : ℤ) +
        ((Module.finrank Fq ↥C / m : ℕ) : ℤ) * (m : ℤ) = (Module.finrank Fq ↥C : ℤ) := by
      exact_mod_cast (add_comm (Module.finrank Fq ↥C % m) _).trans
        (by rw [mul_comm]; exact Nat.div_add_mod (Module.finrank Fq ↥C) m)
    rw [show (Module.finrank Fq ↥C : ℤ) - (s : ℤ) = (((Module.finrank Fq ↥C % m : ℕ) : ℤ) -
        (s : ℤ)) + ((Module.finrank Fq ↥C / m : ℕ) : ℤ) * (m : ℤ) by linarith,
      Int.add_mul_ediv_right _ _ (by omega : (m : ℤ) ≠ 0), add_comm]
  rw [normBinomMoment_of_isJTBMD .R C hjs (by simpa [anticodeFamily_R] using htbmd) ha]
  by_cases hdvd : (m : ℤ) ∣ a
  · rw [ite_eq_left ((anticodeZetaPred_R_iff_ravagnaniStep_dvd hdims C s a).mpr hdvd),
      ite_eq_left hdvd, tbmdNormMoment_of_nonneg _ _ _ _ (Int.ediv_nonneg ha (by omega)),
      anticodeFamily_R, ← ravagnaniWeight_def, htmrd, hed]
    congr 1; have : (m : ℤ) * (a / (m : ℤ)) = a := Int.mul_ediv_cancel' hdvd
    change (Module.finrank Fq ↥C : ℤ) + a + ((totalDim dims : ℤ) - (m : ℤ) *
      ((Module.finrank Fq ↥C / m : ℕ) + Int.ediv (((Module.finrank Fq ↥C % m : ℕ) : ℤ) - (s : ℤ))
        (m : ℤ))) - (totalDim dims : ℤ) =
      ((Module.finrank Fq ↥C % m : ℕ) : ℤ) + (m : ℤ) * (a / (m : ℤ) -
        Int.ediv (((Module.finrank Fq ↥C % m : ℕ) : ℤ) - (s : ℤ)) (m : ℤ))
    have hdiv_mod : ((Module.finrank Fq ↥C / m : ℕ) : ℤ) * (m : ℤ) +
        ((Module.finrank Fq ↥C % m : ℕ) : ℤ) = (Module.finrank Fq ↥C : ℤ) := by
      exact_mod_cast (by rw [mul_comm]; exact Nat.div_add_mod (Module.finrank Fq ↥C) m)
    linarith
  · rw [ite_eq_right ((anticodeZetaPred_R_iff_ravagnaniStep_dvd hdims C s a).not.mpr hdvd),
      ite_eq_right hdvd]

/-- Ravagnani tensor zeta series of a $j$-TBMD code (`cor:binomTBMD`(2)). -/
theorem tensorZeta_ravagnani_eq_tbmdZeta {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j s : ℕ}
    (hj1 : 1 ≤ j) (hjs : j ≤ s) (hs : s ≤ Module.finrank Fq ↥C)
    (htbmd : IsJTBMD (ravagnaniAnticodes Fq dims) C j) :
    tensorZeta .R C s =
      tbmdZeta (Fintype.card Fq : ℚ) dims (Module.finrank Fq ↥C % ravagnaniStep dims) s := by
  have hm_pos := step_pos hdims
  ext k; rw [coeff_tensorZeta, coeff_tbmdZeta, ite_eq_right hm_pos.ne',
    normBinomMoment_ravagnani_of_isJTBMD hdims C hj1 hjs hs htbmd (Nat.cast_nonneg k)]
  by_cases hdvd : ravagnaniStep dims ∣ k
  · rw [ite_eq_left hdvd, ite_eq_left (Int.ofNat_dvd.mpr hdvd), Int.ofNat_ediv_ofNat]
  · rw [ite_eq_right hdvd, ite_eq_right (mt Int.ofNat_dvd.mp hdvd)]

/-- Ravagnani zeta-polynomial coefficients of a $j$-TBMD code (`cor:binomTBMD`(3)). -/
theorem zetaPolyCoeff_eq_tbmdZetaCoeff {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j s : ℕ}
    (hj1 : 1 ≤ j) (hjs : j ≤ s) (hs : s ≤ Module.finrank Fq ↥C)
    (htbmd : IsJTBMD (ravagnaniAnticodes Fq dims) C j) (a : ℤ) :
    zetaPolyCoeff C s a =
      tbmdZetaCoeff (Fintype.card Fq : ℚ) dims (Module.finrank Fq ↥C % ravagnaniStep dims) s a := by
  have hm_pos := step_pos hdims
  rw [zetaPolyCoeff_def, tbmdZetaCoeff_def]; refine Finset.sum_congr rfl fun p _ ↦ ?_; congr 1
  rcases lt_or_ge (a - (p : ℤ)) 0 with hneg | hnn
  · rw [normBinomMoment_of_neg .R C s (by nlinarith), tbmdNormMoment_of_neg _ _ _ _ hneg]
  · rw [normBinomMoment_ravagnani_of_isJTBMD hdims C hj1 hjs hs htbmd (by nlinarith),
      ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ (by omega)]

/-- Ravagnani zeta polynomial of a $j$-TBMD code (`cor:binomTBMD`(3)). -/
theorem zetaPoly_eq_tbmdZetaPoly {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j s : ℕ} (hj1 : 1 ≤ j) (hjs : j ≤ s)
    (hs : s ≤ Module.finrank Fq ↥C) (htbmd : IsJTBMD (ravagnaniAnticodes Fq dims) C j) :
    zetaPoly C s =
      tbmdZetaPoly (Fintype.card Fq : ℚ) dims (Module.finrank Fq ↥C % ravagnaniStep dims) s := by
  have h1 := tbmdZeta_mul_prod_eq
    ((Nat.one_lt_cast : (1 : ℚ) < Fintype.card Fq ↔ 1 < Fintype.card Fq).mpr Fintype.one_lt_card)
    (step_pos hdims) (Module.finrank Fq ↥C % ravagnaniStep dims) s
  rw [← tensorZeta_ravagnani_eq_tbmdZeta hdims C hj1 hjs hs htbmd] at h1
  exact (eq_zetaPoly_of_tensorZeta_mul_prod_eq hdims C hs h1).symm

/-- Counterexample showing `cor:binomTBMD` has inverted fraction $\frac{n}{n_1}(\rho - s)$
inside the floor (`L1217–1219`): `7 ≠ 511`. -/
theorem counterexample_cor_binomTBMD_floor :
    let dims : Fin 2 → ℕ := ![2, 3]
    let C : TensorCode (ZMod 2) dims := ⊤
    let ρ := Module.finrank (ZMod 2) ↥C % ravagnaniStep dims
    IsTensorDims dims ∧ IsJTBMD (ravagnaniAnticodes (ZMod 2) dims) C 1 ∧
      normBinomMoment .R C 1 0 = 7 ∧
      intQBinom (Fintype.card (ZMod 2) : ℚ)
        ((ρ : ℤ) + 0 - (ravagnaniStep dims : ℤ) *
          ((ravagnaniStep dims : ℤ) * ((ρ : ℤ) - 1))) 1 = 511 ∧
      normBinomMoment .R C 1 0 ≠ 511 := by
  let dims : Fin 2 → ℕ := ![2, 3]; let C : TensorCode (ZMod 2) dims := ⊤
  obtain ⟨hdims, _, _, hm, hCdim, htbmd⟩ := ce_tbmd_eval_23
  have hnorm : normBinomMoment .R C 1 0 = 7 := by
    rw [normBinomMoment_ravagnani_of_isJTBMD hdims C le_rfl le_rfl (by rw [hCdim]; decide)
        htbmd le_rfl, ite_eq_left (dvd_zero _), hm, show (0 : ℤ) / ((3 : ℕ) : ℤ) = 0 by decide,
      tbmdNormMoment_of_nonneg _ _ _ _ le_rfl, hCdim, hm, ZMod.card 2]; norm_num [intQBinom_def]
  exact ⟨hdims, htbmd, hnorm, by rw [hCdim, hm, ZMod.card 2]; norm_num [intQBinom_def],
    by rw [hnorm]; norm_num⟩

/-- Cross-multiplication identity (`Lemma L1282`):
`Z_C^{(R,j)}(T) P_ρ^{(R,j)}(T^m) = Z_ρ^{(R,j)}(T) P_C^{(R,j)}(T^m)`. -/
theorem tensorZeta_mul_tbmdZetaPoly_eq {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ}
    (hjk : j ≤ Module.finrank Fq ↥C) (ρ : ℕ) :
    tensorZeta .R C j *
        ((tbmdZetaPoly (Fintype.card Fq : ℚ) dims ρ j).comp
          (Polynomial.X ^ ravagnaniStep dims) : PowerSeries ℚ) =
      tbmdZeta (Fintype.card Fq : ℚ) dims ρ j *
        ((zetaPoly C j).comp (Polynomial.X ^ ravagnaniStep dims) : PowerSeries ℚ) := by
  let q : ℚ := (Fintype.card Fq : ℚ); let m := ravagnaniStep dims
  have hq1 : (1 : ℚ) < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  let D : PowerSeries ℚ :=
    ∏ s ∈ Finset.range (j + 1), (1 - PowerSeries.C ((q ^ m) ^ s) * PowerSeries.X ^ m)
  have hD0 : PowerSeries.constantCoeff D ≠ 0 := by
    rw [show PowerSeries.constantCoeff D = 1 from by
      simp only [D, map_prod, map_sub, map_one, map_mul, PowerSeries.constantCoeff_C, map_pow,
        PowerSeries.constantCoeff_X]
      exact Finset.prod_eq_one fun s _ ↦ by rw [zero_pow (step_pos hdims).ne', mul_zero, sub_zero]]
    exact one_ne_zero
  apply powerSeries_mul_right_cancel hD0
  calc tensorZeta .R C j * ((tbmdZetaPoly q dims ρ j).comp (Polynomial.X ^ m) : PowerSeries ℚ) * D
      = (tensorZeta .R C j * D) *
          ((tbmdZetaPoly q dims ρ j).comp (Polynomial.X ^ m) : PowerSeries ℚ) := by ring
    _ = ((zetaPoly C j).comp (Polynomial.X ^ m) : PowerSeries ℚ) * (tbmdZeta q dims ρ j * D) := by
        rw [tensorZeta_mul_prod_eq_zetaPoly hdims C hjk, tbmdZeta_mul_prod_eq hq1 (step_pos hdims)]
    _ = tbmdZeta q dims ρ j * ((zetaPoly C j).comp (Polynomial.X ^ m) : PowerSeries ℚ) * D := by
        ring

/-- Polynomial $\beta$-basis relation (`thm:zetaandpolbeta`(2)). -/
theorem zetaPoly_comp_eq_tbmdZetaPoly_comp_mul_beta {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ}
    (hjk : j ≤ Module.finrank Fq ↥C) (ρ : ℕ) :
    ((zetaPoly C j).comp (Polynomial.X ^ ravagnaniStep dims) : PowerSeries ℚ) =
      ((tbmdZetaPoly (Fintype.card Fq : ℚ) dims ρ j).comp
          (Polynomial.X ^ ravagnaniStep dims) : PowerSeries ℚ) *
        PowerSeries.mk (fun k ↦
          if ravagnaniStep dims ∣ k then betaCoeff C j ρ (k / ravagnaniStep dims) else 0) := by
  let m := ravagnaniStep dims; have hm_pos := step_pos hdims
  have hq1 : (1 : ℚ) < (Fintype.card Fq : ℚ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hcoeff_B : ∀ k : ℕ, PowerSeries.coeff k
      (tbmdZetaPoly (Fintype.card Fq : ℚ) dims ρ j : PowerSeries ℚ) =
        tbmdZetaCoeff (Fintype.card Fq : ℚ) dims ρ j (k : ℤ) := fun k ↦ by
    rw [Polynomial.coeff_coe, tbmdZetaPoly_def, coeff_sum_C_mul_X_pow]
    split_ifs with hk
    · rfl
    · exact (tbmdZetaCoeff_eq_zero_of_gt hq1 hm_pos ρ j (by omega)).symm
  have h0 : PowerSeries.constantCoeff (tbmdZetaPoly (Fintype.card Fq : ℚ) dims ρ j :
      PowerSeries ℚ) = tbmdZetaCoeff (Fintype.card Fq : ℚ) dims ρ j 0 := by
    simpa [← PowerSeries.coeff_zero_eq_constantCoeff] using hcoeff_B 0
  have hB0 : PowerSeries.constantCoeff (tbmdZetaPoly (Fintype.card Fq : ℚ) dims ρ j :
      PowerSeries ℚ) ≠ 0 := by
    rw [h0, tbmdZetaCoeff_zero_eq]; exact (tbmdNormMoment_zero_pos hq1 hm_pos ρ j).ne'
  have hdiv := (powerSeries_eq_mul_homogBell_quotient (zetaPoly C j : PowerSeries ℚ) hB0).1
  have hbeta_eq : PowerSeries.mk (fun a ↦ ∑ b ∈ Finset.range (a + 1),
        PowerSeries.coeff b (zetaPoly C j : PowerSeries ℚ) / (PowerSeries.constantCoeff
          (tbmdZetaPoly (Fintype.card Fq : ℚ) dims ρ j : PowerSeries ℚ)) ^ (a - b + 1) *
          homogBell (a - b) (fun k : ℕ ↦ if k = 0 then PowerSeries.constantCoeff
            (tbmdZetaPoly (Fintype.card Fq : ℚ) dims ρ j : PowerSeries ℚ)
          else -PowerSeries.coeff k (tbmdZetaPoly (Fintype.card Fq : ℚ) dims ρ j :
            PowerSeries ℚ))) = PowerSeries.mk (betaCoeff C j ρ) := by
    ext a; simp only [PowerSeries.coeff_mk, betaCoeff_def]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Polynomial.coeff_coe, coeff_zetaPoly hdims C hjk, h0]; congr 2; ext k
    by_cases hk0 : k = 0 <;> simp [hk0, hcoeff_B]
  rw [hbeta_eq] at hdiv; have hstep := congrArg (stepMap m) hdiv; rw [stepMap_mul hm_pos] at hstep
  have hs : ∀ P : Polynomial ℚ, stepMap m (P : PowerSeries ℚ) =
      ((P.comp (Polynomial.X ^ m) : Polynomial ℚ) : PowerSeries ℚ) := fun P ↦ by
    ext k; simp only [stepMap, PowerSeries.coeff_mk, Polynomial.coeff_coe]
    exact (coeff_poly_comp_X_pow hm_pos P k).symm
  rw [hs, hs] at hstep; simpa [stepMap, m] using hstep

/-- Tensor zeta series $\beta$-basis relation (`thm:zetaandpolbeta`(1)). -/
theorem tensorZeta_eq_tbmdZeta_mul_beta {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ}
    (hjk : j ≤ Module.finrank Fq ↥C) (ρ : ℕ) :
    tensorZeta .R C j =
      tbmdZeta (Fintype.card Fq : ℚ) dims ρ j *
        PowerSeries.mk (fun k ↦
          if ravagnaniStep dims ∣ k then betaCoeff C j ρ (k / ravagnaniStep dims) else 0) := by
  let q : ℚ := (Fintype.card Fq : ℚ); let m := ravagnaniStep dims; have hm_pos := step_pos hdims
  have hq1 : (1 : ℚ) < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hP0 : PowerSeries.constantCoeff (((tbmdZetaPoly q dims ρ j).comp (Polynomial.X ^ m) :
      Polynomial ℚ) : PowerSeries ℚ) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe,
      coeff_poly_comp_X_pow hm_pos, ite_eq_left (dvd_zero m), Nat.zero_div, tbmdZetaPoly_def,
      coeff_sum_C_mul_X_pow, ite_eq_left (Nat.succ_pos _), Nat.cast_zero, tbmdZetaCoeff_zero_eq]
    exact (tbmdNormMoment_zero_pos hq1 hm_pos ρ j).ne'
  apply powerSeries_mul_right_cancel hP0
  rw [tensorZeta_mul_tbmdZetaPoly_eq hdims C hjk ρ,
    zetaPoly_comp_eq_tbmdZetaPoly_comp_mul_beta hdims C hjk ρ]; ring

/-- Homogeneous Bell expansion of $\beta_{\rho, a}^{(\mathrm{R}, j)}(\mathcal{C})$ (`cor:betaba`,
repaired with step factor $m = n / n_1$). -/
theorem betaCoeff_eq_sum_normBinomMoment_homogBell {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ}
    (hjk : j ≤ Module.finrank Fq ↥C) (ρ a : ℕ) :
    betaCoeff C j ρ a =
      ∑ b ∈ Finset.range (a + 1),
        normBinomMoment .R C j ((b * ravagnaniStep dims : ℕ) : ℤ) /
          (tbmdNormMoment (Fintype.card Fq : ℚ) dims ρ j 0) ^ (a - b + 1) *
          homogBell (a - b) (fun k ↦
            if k = 0 then tbmdNormMoment (Fintype.card Fq : ℚ) dims ρ j 0
            else -tbmdNormMoment (Fintype.card Fq : ℚ) dims ρ j (k : ℤ)) := by
  let m := ravagnaniStep dims; have hm_pos := step_pos hdims
  have hq1 : (1 : ℚ) < (Fintype.card Fq : ℚ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  let A : PowerSeries ℚ := PowerSeries.mk fun k ↦ normBinomMoment .R C j ((k * m : ℕ) : ℤ)
  let B : PowerSeries ℚ := PowerSeries.mk fun k ↦
    tbmdNormMoment (Fintype.card Fq : ℚ) dims ρ j (k : ℤ)
  have hB0 : PowerSeries.constantCoeff B ≠ 0 := by
    simpa [B] using (tbmdNormMoment_zero_pos hq1 hm_pos ρ j).ne'
  have hAB : A = B * PowerSeries.mk (betaCoeff C j ρ) := by
    have hstep := tensorZeta_eq_tbmdZeta_mul_beta hdims C hjk ρ
    have hA : stepMap m A = tensorZeta .R C j := by
      ext k; simp only [stepMap, A, PowerSeries.coeff_mk, coeff_tensorZeta]; by_cases hmk : m ∣ k
      · rw [ite_eq_left hmk, Nat.div_mul_cancel hmk]
      · rw [ite_eq_right hmk,
          normBinomMoment_ravagnani_eq_zero_of_not_dvd hdims C j (mt Int.ofNat_dvd.mp hmk)]
    have hB : stepMap m B = tbmdZeta (Fintype.card Fq : ℚ) dims ρ j := by
      ext k; simp only [stepMap, B, PowerSeries.coeff_mk, coeff_tbmdZeta, ite_eq_right hm_pos.ne']
      by_cases hmk : m ∣ k <;> simp [m, hmk]
    have hS : stepMap m (PowerSeries.mk (betaCoeff C j ρ)) = PowerSeries.mk (fun k ↦
        if m ∣ k then betaCoeff C j ρ (k / m) else 0) := by ext k; simp [stepMap]
    rw [← hA, ← hB, ← hS, ← stepMap_mul hm_pos] at hstep; exact stepMap_inj hm_pos hstep
  simpa [A, B] using congrArg (PowerSeries.coeff a)
    ((powerSeries_eq_mul_homogBell_quotient A hB0).2 _ hAB)

/-- Counterexample showing `cor:betaba` requires the step factor $m = n / n_1$ (`L1316`):
on `Fq = ZMod 2`, `dims = ![2, 3]`, `C = ⊤`, `j = 1`, `ρ = 0`, `a = 1`, `0 ≠ -9`. -/
theorem counterexample_cor_betaba_step :
    let dims : Fin 2 → ℕ := ![2, 3]
    let C : TensorCode (ZMod 2) dims := ⊤
    IsTensorDims dims ∧ betaCoeff C 1 0 1 = 0 ∧
      (∑ b ∈ Finset.range 2,
        normBinomMoment .R C 1 (b : ℤ) /
          (tbmdNormMoment (Fintype.card (ZMod 2) : ℚ) dims 0 1 0) ^ (1 - b + 1) *
          homogBell (1 - b) (fun k ↦
            if k = 0 then tbmdNormMoment (Fintype.card (ZMod 2) : ℚ) dims 0 1 0
            else -tbmdNormMoment (Fintype.card (ZMod 2) : ℚ) dims 0 1 (k : ℤ))) = (-9 : ℚ) ∧
      betaCoeff C 1 0 1 ≠ (-9 : ℚ) := by
  let dims : Fin 2 → ℕ := ![2, 3]; let C : TensorCode (ZMod 2) dims := ⊤
  obtain ⟨hdims, _, _, hm, hCdim, htbmd⟩ := ce_tbmd_eval_23
  have htb0 : tbmdNormMoment (Fintype.card (ZMod 2) : ℚ) dims 0 1 0 = 7 := by
    rw [tbmdNormMoment_of_nonneg _ _ _ _ le_rfl, hm, ZMod.card 2]; norm_num [intQBinom_def]
  have htb1 : tbmdNormMoment (Fintype.card (ZMod 2) : ℚ) dims 0 1 1 = 63 := by
    rw [tbmdNormMoment_of_nonneg _ _ _ _ (by decide), hm, ZMod.card 2]; norm_num [intQBinom_def]
  have hb0 : normBinomMoment .R C 1 0 = 7 := by
    rw [normBinomMoment_ravagnani_of_isJTBMD hdims C le_rfl le_rfl (by rw [hCdim]; decide)
        htbmd le_rfl, ite_eq_left (dvd_zero _), hm, show (0 : ℤ) / ((3 : ℕ) : ℤ) = 0 by decide,
      hCdim, show (6 % 3 : ℕ) = 0 by decide]; exact htb0
  have hb3 : normBinomMoment .R C 1 3 = 63 := by
    rw [normBinomMoment_ravagnani_of_isJTBMD hdims C le_rfl le_rfl (by rw [hCdim]; decide)
        htbmd (by decide), hm, ite_eq_left (by decide),
      show (3 : ℤ) / ((3 : ℕ) : ℤ) = 1 by decide, hCdim, show (6 % 3 : ℕ) = 0 by decide]
    exact htb1
  have hb1 : normBinomMoment .R C 1 1 = 0 :=
    normBinomMoment_ravagnani_eq_zero_of_not_dvd hdims C 1 (by rw [hm]; decide)
  have hbell1 : homogBell 1 (fun k ↦
      if k = 0 then tbmdNormMoment (Fintype.card (ZMod 2) : ℚ) dims 0 1 0
      else -tbmdNormMoment (Fintype.card (ZMod 2) : ℚ) dims 0 1 (k : ℤ)) = -63 := by
    rw [homogBell_def, Finset.sum_range_succ, Finset.sum_range_one, homogPartialBell_zero_left
      Nat.one_pos, zero_add, homogPartialBell_def, Nat.sub_self, pow_zero, one_mul,
      ordBellPoly_one le_rfl]
    change -tbmdNormMoment (Fintype.card (ZMod 2) : ℚ) dims 0 1 1 = -63; rw [htb1]
  have hbeta : betaCoeff C 1 0 1 = 0 := by
    rw [betaCoeff_eq_sum_normBinomMoment_homogBell hdims C (by rw [hCdim]; decide) 0 1,
      Finset.sum_range_succ, Finset.sum_range_one, hm, hbell1, homogBell_zero, htb0]
    norm_num [hb0, hb3]
  refine ⟨hdims, hbeta, ?_, by rw [hbeta]; norm_num⟩
  rw [Finset.sum_range_succ, Finset.sum_range_one, hbell1, homogBell_zero, htb0]
  norm_num [show normBinomMoment .R ⊤ 1 0 = 7 from hb0, show normBinomMoment .R ⊤ 1 1 = 0 from hb1]

/-- Weight-enumerator expansion in the universal TBMD basis (`Corollary L1320`). -/
theorem weightEnumerator_eq_sum_betaCoeff_tbmdWeightEnum {Fq : Type*} [Field Fq] [Fintype Fq]
    {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (hδ1 : (firstDeltaSet dims).card = 1)
    (C : TensorCode Fq dims) {j : ℕ} (hjk : j ≤ Module.finrank Fq ↥C) (ρ : ℕ) :
    weightEnumerator (ravagnaniAnticodes Fq dims) C j =
      ∑ a ∈ Finset.range (firstDim dims - ravagnaniWeight C j / ravagnaniStep dims + 1),
        MvPolynomial.C (betaCoeff C j ρ a) *
          tbmdWeightEnum (Fintype.card Fq : ℚ) dims ρ j
            (ravagnaniWeight C j / ravagnaniStep dims + a) := by
  let q : ℚ := (Fintype.card Fq : ℚ); let n₁ := firstDim dims; let m := ravagnaniStep dims
  let t := ravagnaniWeight C j / m
  let Xm : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ m
  let Ym : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1 ^ m
  have hm_pos := step_pos hdims
  have ht_eq : t * m = ravagnaniWeight C j :=
    Nat.div_mul_cancel (ravagnaniStep_dvd_ravagnaniWeight hdims C j)
  have ht_le : t ≤ n₁ := ravagnaniWeight_div_le_firstDim hdims C hjk
  have hconv : ∀ k : ℕ, normBinomMoment .R C j ((k * m : ℕ) : ℤ) = ∑ a ∈ Finset.range (k + 1),
      betaCoeff C j ρ a * tbmdNormMoment q dims ρ j ((k - a : ℕ) : ℤ) := fun k ↦ by
    have hc := congrArg (PowerSeries.coeff (k * m)) (tensorZeta_eq_tbmdZeta_mul_beta hdims C hjk ρ)
    rw [coeff_tensorZeta, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
    rw [hc, ← Finset.sum_filter_of_ne (p := fun u ↦ m ∣ u) fun u _ hne ↦ by
        by_contra hnd; rw [coeff_tbmdZeta, ite_eq_right hm_pos.ne', ite_eq_right hnd,
          zero_mul] at hne; exact hne rfl, sum_range_mul_dvd hm_pos, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_range] at ha; have hak : a ≤ k := Nat.lt_succ_iff.mp ha
    rw [show k + 1 - 1 - a = k - a by omega, coeff_tbmdZeta, ite_eq_right hm_pos.ne',
      ite_eq_left (dvd_mul_left m (k - a)), Nat.mul_div_cancel _ hm_pos, PowerSeries.coeff_mk,
      show k * m - (k - a) * m = a * m by rw [← Nat.sub_mul, Nat.sub_sub_self hak],
      ite_eq_left (dvd_mul_left m a), Nat.mul_div_cancel a hm_pos, mul_comm]
  rw [weightEnumerator_ravagnani_eq_sum_qBernstein hdims hδ1 C hjk, show
    (∑ b ∈ Finset.Icc t n₁, MvPolynomial.C (normBinomMoment .R C j
        ((b * m : ℕ) - (ravagnaniWeight C j : ℤ))) * qBernsteinEval (MvPolynomial.C q) n₁ b Xm Ym) =
      ∑ k ∈ Finset.range (n₁ - t + 1), ∑ a ∈ Finset.range (k + 1),
        MvPolynomial.C (betaCoeff C j ρ a) *
          (MvPolynomial.C (tbmdNormMoment q dims ρ j ((k - a : ℕ) : ℤ)) *
            qBernsteinEval (MvPolynomial.C q) n₁ (k + t) Xm Ym) from by
      refine Finset.sum_bij (fun b _ ↦ b - t)
        (fun b hb ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hb; omega))
        (fun b₁ hb₁ b₂ hb₂ heq ↦ by rw [Finset.mem_Icc] at hb₁ hb₂; omega)
        (fun k hk ↦ ⟨k + t, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩,
          by omega⟩) fun b hb ↦ ?_
      rw [Finset.mem_Icc] at hb
      rw [show ((b * m : ℕ) : ℤ) - (ravagnaniWeight C j : ℤ) = (((b - t) * m : ℕ) : ℤ) by
          rw [Nat.sub_mul, ht_eq]
          have : ravagnaniWeight C j ≤ b * m := ht_eq ▸ Nat.mul_le_mul_right m hb.1; omega,
        hconv (b - t), map_sum, Finset.sum_mul, Nat.sub_add_cancel hb.1]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul, mul_assoc]]
  symm; have hIcc : ∀ x : ℕ, Finset.range (x + 1) = Finset.Icc 0 x := fun x ↦ by ext y; simp
  rw [show (∑ a ∈ Finset.range (n₁ - t + 1),
        MvPolynomial.C (betaCoeff C j ρ a) * tbmdWeightEnum q dims ρ j (t + a)) =
      ∑ a ∈ Finset.range (n₁ - t + 1), ∑ k ∈ Finset.Icc a (n₁ - t),
        MvPolynomial.C (betaCoeff C j ρ a) *
          (MvPolynomial.C (tbmdNormMoment q dims ρ j ((k - a : ℕ) : ℤ)) *
            qBernsteinEval (MvPolynomial.C q) n₁ (k + t) Xm Ym) from
      Finset.sum_congr rfl fun a ha ↦ by
        rw [Finset.mem_range] at ha; rw [tbmdWeightEnum_def, Finset.mul_sum]
        exact Finset.sum_bij (fun c _ ↦ c + a)
          (fun c hc ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hc; omega⟩)
          (fun _ _ _ _ heq ↦ by omega)
          (fun k hk ↦ ⟨k - a, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
            by rw [Finset.mem_Icc] at hk; omega⟩) fun c _ ↦ by
          rw [Nat.add_sub_cancel, show c + (t + a) = c + a + t by omega],
    hIcc, sum_Icc_swap 0 (n₁ - t)]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr (hIcc k).symm fun _ _ ↦ rfl

end Papers.arxiv_2212_06249
