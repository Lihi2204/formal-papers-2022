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

public import Papers.arxiv_2212_06249.Preliminaries
public import Papers.arxiv_2212_06249.QBinomialBell
public import Papers.arxiv_2212_06249.RavagnaniTMRD

/-!
# Section 4 & Single-Slot Section 5: Tensor Zeta Functions and Bernstein Identities

This module formalizes Section 4 (`sec:zeta`) and the first half of Section 5 (`sec:zetaR`:
`prop:BaWb`, `thm:Wbern`, `prop:varphi`) of Giuseppe Cotardo,
*Zeta Functions for Tensor Codes* (`arXiv:2212.06249v1`), under standard Lean axioms:

* Support sets `deltaSet`, `firstDeltaSet`, and the Ravagnani divisibility predicate
  `AnticodeZetaPred` (`not:delta`).
* Exact slice cardinalities for Delsarte-type and Ravagnani-type anticodes (`prop:carAD`,
  `prop:carAR`), their coincidence for $r = 2$, and the $j$-TBMD normalized moment formula
  (`prop:ZTBMD`).
* Single-slot Ravagnani binomial-moment / weight-distribution inversion (`prop:BaWb`),
  $q$-Bernstein weight-enumerator expansion (`thm:Wbern`), and $\varphi_{n_1}$ generating
  identity (`prop:varphi`).

## Source correspondence

* `Zeta_Functions_for_Tensor_Codes.tex` (`arXiv:2212.06249v1`), Sections 4–5:
  `not:delta`, `prop:carAD`, `prop:carAR`, `prop:ZTBMD`, `prop:BaWb`, `thm:Wbern`, `prop:varphi`.

## Formalization notes

* `prop:carAD` (`L995–1016`): misses coordinate multiplicity $|\{s \in [r] : n_s = m\}|$ when
  factor dimensions repeat (`counterexample_prop_carAD_multiplicity`).
* `prop:ZTBMD` (`L1071, L1075`): writes $k + a - t_s - n$ instead of $k + a + t_s - n$
  (`counterexample_prop_ZTBMD_sign`).
* `prop:BaWb` (`L1103–1104`) and `thm:Wbern` (`L1129`): `prop:BaWb` swaps $a$ and $b$ in the
  $q$-binomial upper index (`counterexample_prop_BaWb_swap`), and both `prop:BaWb` and
  `thm:Wbern` require $|\delta_1| = 1$ (`counterexample_thm_Wbern_multi_slot`).
-/

public section

namespace Papers.arxiv_2212_06249

open scoped BigOperators

/-! ### Private Helpers -/

local instance instFiniteDimensionalTensorSpaceZeta (Fq : Type*) [Field Fq] {r : ℕ}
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

private theorem card_submodules_finrank_le {Fq V : Type*} [Field Fq] [Fintype Fq] [AddCommGroup V]
    [Module Fq V] [FiniteDimensional Fq V] (B : Submodule Fq V) (d : ℕ) :
    ((Finset.Icc (⊥ : Submodule Fq V) B).filter
        fun W : Submodule Fq V ↦ Module.finrank Fq ↥W = d).card =
      qBinom (Fintype.card Fq) (Module.finrank Fq ↥B) d := by
  simpa using card_submodules_Icc (bot_le : (⊥ : Submodule Fq V) ≤ B) (by simp)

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

/-- Every equal-dimension coordinate set $\delta_i$ is nonempty (`L963`). -/
theorem card_deltaSet_pos {r : ℕ} (dims : Fin r → ℕ) (i : Fin r) : 1 ≤ (deltaSet dims i).card :=
  Finset.card_pos.mpr ⟨i, mem_deltaSet_iff.mpr rfl⟩

/-- When $r > 0$, the equal-first-dimension coordinate set $\delta_1$ is nonempty (`L963`). -/
theorem card_firstDeltaSet_pos {r : ℕ} (dims : Fin r → ℕ) (hr : 0 < r) :
    1 ≤ (firstDeltaSet dims).card :=
  Finset.card_pos.mpr ⟨⟨0, hr⟩, mem_firstDeltaSet_iff.mpr (firstDim_of_pos dims hr)⟩

/-- Equivalence of `AnticodeZetaPred .R` with $n \mid a n_1$ (`L989`). -/
theorem anticodeZetaPred_R_iff {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) (j : ℕ) (a : ℤ) :
    AnticodeZetaPred Fq dims .R C j a ↔ (totalDim dims : ℤ) ∣ a * (firstDim dims : ℤ) := by
  rw [anticodeZetaPred_R, ← ravagnaniWeight_def]
  obtain ⟨q_j, hqj⟩ := ravagnaniStep_dvd_ravagnaniWeight hdims C j
  rw [add_mul]; exact Int.dvd_add_left (by
    rw [hqj, ← (mul_comm _ _).trans (firstDim_mul_step hdims)]; push_cast; exact ⟨q_j, by ring⟩)

/-- Equivalence of `AnticodeZetaPred .R` with $\frac{n}{n_1} \mid a$. -/
theorem anticodeZetaPred_R_iff_ravagnaniStep_dvd {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) (j : ℕ) (a : ℤ) :
    AnticodeZetaPred Fq dims .R C j a ↔ (ravagnaniStep dims : ℤ) ∣ a :=
  (anticodeZetaPred_R_iff hdims C j a).trans (totalDim_dvd_mul_firstDim_iff hdims a)

private theorem delsarte_eligible_iff {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims)
    (i : Fin r) : (∃ p : Fin r, dims p = lastDim dims ∧ i ≠ p) ↔
      (1 < (Finset.univ.filter fun s : Fin r ↦ lastDim dims = dims s).card ∨ i.1 + 1 < r) := by
  have hr := isTensorDims_hr hdims
  let maxC := Finset.univ.filter fun s : Fin r ↦ lastDim dims = dims s
  have hlast : maxC.card ≤ 1 → ∀ p, dims p = lastDim dims →
      p = ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := fun hle p hp ↦
    Finset.card_le_one.mp hle p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp.symm⟩) _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lastDim_of_pos dims hr⟩)
  refine ⟨?_, fun h ↦ h.elim (fun hgt ↦ ?_) fun hlt ↦ ⟨⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩,
    (lastDim_of_pos dims hr).symm, fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega⟩⟩
  · rintro ⟨p, hp, hip⟩; by_cases hgt : 1 < maxC.card; · exact Or.inl hgt
    have := congrArg Fin.val (hlast (not_lt.mp hgt) p hp); have := i.isLt; dsimp at *
    exact Or.inr <| by by_contra! hge; exact hip (hlast (not_lt.mp hgt) p hp ▸ Fin.ext (by omega))
  · by_cases hi : i ∈ maxC
    · obtain ⟨p, hp⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hi, Nat.sub_pos_iff_lt]; exact hgt)
      rcases Finset.mem_erase.mp hp with ⟨hpi, hpm⟩
      exact ⟨p, (Finset.mem_filter.mp hpm).2.symm, hpi.symm⟩
    · obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hgt)
      exact ⟨p, (Finset.mem_filter.mp hp).2.symm, fun e ↦ hi (e ▸ hp)⟩

private theorem anticodesOfDim_top {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    {A : Finset (TensorCode Fq dims)} (ht : (⊤ : TensorCode Fq dims) ∈ A) :
    anticodesOfDim A (totalDim dims) = {⊤} := by
  ext B; rw [mem_anticodesOfDim_iff, Finset.mem_singleton]
  exact ⟨fun ⟨_, h⟩ ↦ Submodule.eq_top_of_finrank_eq (h.trans (finrank_tensorSpace _ _).symm),
    fun h ↦ h ▸ ⟨ht, by rw [finrank_top, finrank_tensorSpace]⟩⟩

private theorem anticodesOfDim_zero_or_total {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    {A : Finset (TensorCode Fq dims)} (hb : (⊥ : TensorCode Fq dims) ∈ A)
    (ht : (⊤ : TensorCode Fq dims) ∈ A) {a : ℕ} (ha : a = 0 ∨ a = totalDim dims) :
    (anticodesOfDim A a).card = 1 := by
  rcases ha with rfl | rfl
  · rw [show anticodesOfDim A 0 = {⊥} from by
      ext B; rw [mem_anticodesOfDim_iff, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ Submodule.finrank_eq_zero.mp h, fun h ↦ h ▸ ⟨hb, finrank_bot _ _⟩⟩,
      Finset.card_singleton]
  · rw [anticodesOfDim_top ht, Finset.card_singleton]

private theorem card_anticodesOfDim_slot_slice {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (P : Fin r → Prop) [DecidablePred P]
    {a : ℕ} (ha0 : a ≠ 0) (han : a ≠ totalDim dims) (A : Finset (TensorCode Fq dims))
    (hA : ∀ B, B ∈ A ↔ ∃ i : Fin r, P i ∧ ∃ W : Submodule Fq (Fin (dims i) → Fq),
      slotAnticode i W = B) : (anticodesOfDim A a).card = ∑ i ∈ Finset.univ.filter P,
      if totalDim dims ∣ a * dims i then
        qBinom (Fintype.card Fq) (dims i) (a * dims i / totalDim dims) else 0 := by
  classical
  have hpos := dims_pos hdims; have _ : Finite (TensorSpace Fq dims) := Module.finite_of_finite Fq
  let _ : Fintype (TensorCode Fq dims) := Fintype.ofFinite _
  let slice (i : Fin r) := ((Finset.Icc (⊥ : Submodule Fq (Fin (dims i) → Fq)) ⊤).filter
    fun W ↦ Module.finrank Fq ↥(slotAnticode i W) = a).image (slotAnticode i)
  have hpart : anticodesOfDim A a = (Finset.univ.filter P).biUnion slice := by
    ext B; simp only [mem_anticodesOfDim_iff, hA, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Icc, bot_le, le_top, and_self, slice]
    exact ⟨fun ⟨⟨i, hi, W, hWB⟩, hd⟩ ↦ ⟨i, hi, W, hWB ▸ hd, hWB⟩,
      fun ⟨i, hi, W, hd, hWB⟩ ↦ ⟨⟨i, hi, W, hWB⟩, hWB ▸ hd⟩⟩
  have hdisj : (↑(Finset.univ.filter P) : Set (Fin r)).PairwiseDisjoint slice := by
    intro i₁ _ i₂ _ hne; refine Finset.disjoint_left.mpr fun B hB₁ hB₂ ↦ ?_
    simp only [slice, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, bot_le, le_top,
      and_self, true_and] at hB₁ hB₂
    rcases hB₁ with ⟨W₁, hdim₁, rfl⟩; rcases hB₂ with ⟨W₂, _, heq⟩
    rcases slotAnticode_eq_slotAnticode_of_ne hpos hne heq.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rw [(slotAnticode_eq_bot_iff hpos).mpr rfl, finrank_bot] at hdim₁; exact ha0 hdim₁.symm
    · rw [(slotAnticode_eq_top_iff hpos).mpr rfl, finrank_top, finrank_tensorSpace] at hdim₁
      exact han hdim₁.symm
  rw [hpart, Finset.card_biUnion hdisj]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.card_image_of_injective _ (slotAnticode_inj hpos i)]
  by_cases hdvd : totalDim dims ∣ a * dims i
  · rw [ite_eq_left hdvd, show ((Finset.Icc (⊥ : Submodule Fq (Fin (dims i) → Fq)) ⊤).filter
          fun W ↦ Module.finrank Fq ↥(slotAnticode i W) = a) =
        (Finset.Icc (⊥ : Submodule Fq (Fin (dims i) → Fq)) ⊤).filter
          fun W : Submodule Fq (Fin (dims i) → Fq) ↦
            Module.finrank Fq ↥W = a * dims i / totalDim dims from by
        ext W; simp only [Finset.mem_filter]; exact and_congr_right fun _ ↦
          (finrank_slotAnticode_eq_iff hdims i W a).trans (and_iff_right hdvd),
      card_submodules_finrank_le ⊤ _, finrank_top, Module.finrank_fin_fun]
  · rw [ite_eq_right hdvd, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun W _ hdim ↦ hdvd ((finrank_slotAnticode_eq_iff hdims i W a).mp hdim).1

/-- Exact slice cardinality for Delsarte-type anticodes (`prop:carAD`, repaired with coordinate
multiplicity `|{s : Fin r | dims s = m}|`). -/
theorem card_anticodesOfDim_delsarte {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (a : ℕ) :
    (anticodesOfDim (delsarteAnticodes Fq dims) a).card =
      if a = 0 ∨ a = totalDim dims then 1 else
        ∑ m ∈ (deltaDimSet dims).filter (fun m ↦ totalDim dims ∣ a * m),
          (Finset.univ.filter fun s : Fin r ↦ dims s = m).card *
            qBinom (Fintype.card Fq) m (a * m / totalDim dims) := by
  classical
  have hr := isTensorDims_hr hdims; have hr2 := (isTensorDims_iff.mp hdims).1
  have hne : (⟨0, hr⟩ : Fin r) ≠ ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  split_ifs with h0n
  · exact anticodesOfDim_zero_or_total
      (mem_delsarteAnticodes_iff.mpr ⟨_, (lastDim_of_pos dims hr).symm, ⟨0, hr⟩, hne, ⊥,
        (slotAnticode_eq_bot_iff (dims_pos hdims)).mpr rfl⟩)
      (mem_delsarteAnticodes_iff.mpr ⟨_, (lastDim_of_pos dims hr).symm, ⟨0, hr⟩, hne, ⊤,
        (slotAnticode_eq_top_iff (dims_pos hdims)).mpr rfl⟩) h0n
  · push Not at h0n
    let P : Fin r → Prop := fun i ↦ ∃ p : Fin r, dims p = lastDim dims ∧ i ≠ p
    rw [card_anticodesOfDim_slot_slice hdims P h0n.1 h0n.2 _ fun _ ↦ by
      rw [mem_delsarteAnticodes_iff]
      exact ⟨fun ⟨p, hp, i, hip, W, hW⟩ ↦ ⟨i, ⟨p, hp, hip⟩, W, hW⟩,
        fun ⟨i, ⟨p, hp, hip⟩, W, hW⟩ ↦ ⟨p, hp, i, hip, W, hW⟩⟩]
    have hP_mem : ∀ i : Fin r, P i ↔ dims i ∈ deltaDimSet dims := fun i ↦ by
      dsimp only [P]; rw [delsarte_eligible_iff hdims i, deltaDimSet_def]; split_ifs with hgt
      · exact ⟨fun _ ↦ Finset.mem_image_of_mem dims (Finset.mem_univ i), fun _ ↦ Or.inl hgt⟩
      · refine ⟨fun h ↦ h.elim (fun ha ↦ absurd ha hgt) fun hlt ↦
          Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩, rfl⟩,
          fun hm ↦ ?_⟩
        rcases Finset.mem_image.mp hm with ⟨t, ht, htm⟩
        have hlt := (Finset.mem_filter.mp ht).2; have hi := i.isLt
        have ht_ne : dims t ≠ lastDim dims := fun heq ↦ by
          have := congrArg Fin.val (Finset.card_le_one.mp (not_lt.mp hgt) t
            (Finset.mem_filter.mpr ⟨Finset.mem_univ t, heq.symm⟩)
            ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lastDim_of_pos dims hr⟩))
          dsimp at this; omega
        right; by_contra! hge
        have hir : i = ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
        exact ht_ne (htm.trans (by rw [hir, lastDim_of_pos dims hr]))
    rw [show Finset.univ.filter P = (deltaDimSet dims).biUnion
        (fun m ↦ Finset.univ.filter fun s : Fin r ↦ dims s = m) from by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, hP_mem]
        exact ⟨fun hs ↦ ⟨dims s, hs, rfl⟩, fun ⟨_, hm, hsm⟩ ↦ hsm ▸ hm⟩,
      Finset.sum_biUnion fun m₁ _ m₂ _ hne ↦ Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
        exact hne (hs₁.symm.trans hs₂), Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show (∑ x ∈ Finset.univ.filter (fun s : Fin r ↦ dims s = m), if totalDim dims ∣ a * dims x
          then qBinom (Fintype.card Fq) (dims x) (a * dims x / totalDim dims) else 0) =
        (Finset.univ.filter fun s : Fin r ↦ dims s = m).card * if totalDim dims ∣ a * m then
          qBinom (Fintype.card Fq) m (a * m / totalDim dims) else 0 from by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2]]
    split_ifs <;> simp

/-- Vanishing slice count in `prop:carAD` when `∀ m ∈ deltaDimSet dims, ¬totalDim dims ∣ a * m`. -/
theorem card_anticodesOfDim_delsarte_eq_zero {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) {a : ℕ}
    (hndvd : ∀ m ∈ deltaDimSet dims, ¬totalDim dims ∣ a * m) :
    (anticodesOfDim (delsarteAnticodes Fq dims) a).card = 0 := by
  have hr := isTensorDims_hr hdims
  have hm : firstDim dims ∈ deltaDimSet dims := by
    rw [deltaDimSet_def]; split_ifs
    · exact Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, (firstDim_of_pos dims hr).symm⟩
    · exact Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by have := (isTensorDims_iff.mp hdims).1; dsimp; omega⟩, (firstDim_of_pos dims hr).symm⟩
  have ha0 : a ≠ 0 := by rintro rfl; exact hndvd _ hm (by simp)
  have han : a ≠ totalDim dims := by rintro rfl; exact hndvd _ hm (dvd_mul_right _ _)
  rw [card_anticodesOfDim_delsarte hdims a, ite_eq_right (by tauto)]
  exact Finset.sum_eq_zero fun m hm ↦
    absurd (Finset.mem_filter.mp hm).2 (hndvd m (Finset.mem_filter.mp hm).1)

/-- Vanishing of Delsarte binomial moments (`prop:carAD`). -/
theorem binomMoment_delsarte_eq_zero {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) (j : ℕ) {a : ℕ}
    (hndvd : ∀ m ∈ deltaDimSet dims, ¬totalDim dims ∣ a * m) :
    binomMoment (delsarteAnticodes Fq dims) C j a = 0 := by
  rw [binomMoment_def, Finset.card_eq_zero.mp (card_anticodesOfDim_delsarte_eq_zero hdims hndvd),
    Finset.sum_empty]

/-- Vanishing of Delsarte weight distribution (`prop:carAD`). -/
theorem weightDist_delsarte_eq_zero {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) (j : ℕ) {a : ℕ}
    (hndvd : ∀ m ∈ deltaDimSet dims, ¬totalDim dims ∣ a * m) :
    weightDist (delsarteAnticodes Fq dims) C j a = 0 := by
  rw [weightDist_def, Finset.card_eq_zero.mp (card_anticodesOfDim_delsarte_eq_zero hdims hndvd),
    Finset.sum_empty]

/-- Multiplicity-one specialization of `prop:carAD`. -/
theorem card_anticodesOfDim_delsarte_of_multiplicity_one {Fq : Type*} [Field Fq] [Fintype Fq]
    {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims) {a : ℕ}
    (ha0 : a ≠ 0) (han : a ≠ totalDim dims)
    (hmult : ∀ m ∈ deltaDimSet dims, (Finset.univ.filter fun s : Fin r ↦ dims s = m).card = 1) :
    (anticodesOfDim (delsarteAnticodes Fq dims) a).card =
      ∑ m ∈ (deltaDimSet dims).filter (fun m ↦ totalDim dims ∣ a * m),
        qBinom (Fintype.card Fq) m (a * m / totalDim dims) := by
  rw [card_anticodesOfDim_delsarte hdims a, ite_eq_right (by tauto)]
  exact Finset.sum_congr rfl fun m hm ↦ by rw [hmult m (Finset.mem_filter.mp hm).1, one_mul]

/-- Counterexample showing `prop:carAD` requires coordinate multiplicities (`L998, L1015`):
on `Fq = ZMod 2`, `dims = ![2, 2, 3]`, and `a = 6`, `card = 6 ≠ 3`. -/
theorem counterexample_prop_carAD_multiplicity :
    let dims : Fin 3 → ℕ := ![2, 2, 3]
    IsTensorDims dims ∧ 6 ≤ totalDim dims ∧ 6 ≠ 0 ∧ 6 ≠ totalDim dims ∧
      (anticodesOfDim (delsarteAnticodes (ZMod 2) dims) 6).card = 6 ∧
      (∑ m ∈ (deltaDimSet dims).filter (fun m ↦ totalDim dims ∣ 6 * m),
        qBinom (Fintype.card (ZMod 2)) m (6 * m / totalDim dims)) = 3 ∧
      (anticodesOfDim (delsarteAnticodes (ZMod 2) dims) 6).card ≠
        ∑ m ∈ (deltaDimSet dims).filter (fun m ↦ totalDim dims ∣ 6 * m),
          qBinom (Fintype.card (ZMod 2)) m (6 * m / totalDim dims) := by
  let dims : Fin 3 → ℕ := ![2, 2, 3]
  have htot : totalDim dims = 12 := by rw [totalDim_def]; decide
  have hdelta : deltaDimSet dims = {2} := by
    rw [deltaDimSet_def, show (Finset.univ.filter fun s : Fin 3 ↦ lastDim dims = dims s) = {2}
      from by ext s; fin_cases s <;> simp [dims], Finset.card_singleton, ite_eq_right (by decide)]
    ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun ⟨s, _, h⟩ ↦ by fin_cases s <;> simp_all [dims], fun h ↦ ⟨0, by decide, h.symm⟩⟩
  have hq : qBinom (Fintype.card (ZMod 2)) 2 (6 * 2 / 12) = 3 := by
    rw [ZMod.card 2, show 6 * 2 / 12 = 1 by decide, qBinom_one_right]; decide
  have hsum3 : (∑ m ∈ (deltaDimSet dims).filter (fun m ↦ totalDim dims ∣ 6 * m),
      qBinom (Fintype.card (ZMod 2)) m (6 * m / totalDim dims)) = 3 := by
    rw [hdelta, htot, show ({2} : Finset ℕ).filter (fun m ↦ 12 ∣ 6 * m) = {2} by decide,
      Finset.sum_singleton, hq]
  have hcard : (anticodesOfDim (delsarteAnticodes (ZMod 2) dims) 6).card = 6 := by
    rw [card_anticodesOfDim_delsarte isTensorDims_223 6, ite_eq_right (by rw [htot]; decide),
      hdelta, htot, show ({2} : Finset ℕ).filter (fun m ↦ 12 ∣ 6 * m) = {2} by decide,
      Finset.sum_singleton, show (Finset.univ.filter fun s : Fin 3 ↦ dims s = 2) = {0, 1} from by
        ext s; fin_cases s <;> simp [dims], show ({0, 1} : Finset (Fin 3)).card = 2 by decide, hq]
  exact ⟨isTensorDims_223, by rw [htot]; decide, by decide, by rw [htot]; decide, hcard, hsum3,
    by rw [hcard, hsum3]; decide⟩

/-- Exact slice cardinality for Ravagnani-type anticodes (`prop:carAR`). -/
theorem card_anticodesOfDim_ravagnani {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (a : ℕ) :
    (anticodesOfDim (ravagnaniAnticodes Fq dims) a).card =
      if a = 0 ∨ a = totalDim dims then 1
      else if totalDim dims ∣ a * firstDim dims then
        (firstDeltaSet dims).card *
          qBinom (Fintype.card Fq) (firstDim dims) (a * firstDim dims / totalDim dims)
      else 0 := by
  have hr := isTensorDims_hr hdims; split_ifs with h0n hdvd
  · exact anticodesOfDim_zero_or_total
      (mem_ravagnaniAnticodes_iff.mpr ⟨⟨0, hr⟩, (firstDim_of_pos dims hr).symm, ⊥,
        (slotAnticode_eq_bot_iff (dims_pos hdims)).mpr rfl⟩)
      (mem_ravagnaniAnticodes_iff.mpr ⟨⟨0, hr⟩, (firstDim_of_pos dims hr).symm, ⊤,
        (slotAnticode_eq_top_iff (dims_pos hdims)).mpr rfl⟩) h0n
  · push Not at h0n; let P : Fin r → Prop := fun i ↦ dims i = firstDim dims
    rw [card_anticodesOfDim_slot_slice hdims P h0n.1 h0n.2 _ fun _ ↦ mem_ravagnaniAnticodes_iff,
      show Finset.univ.filter P = firstDeltaSet dims from by ext i; simp [P, eq_comm],
      ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [(mem_firstDeltaSet_iff.mp hi).symm, ite_eq_left hdvd]
  · push Not at h0n; let P : Fin r → Prop := fun i ↦ dims i = firstDim dims
    rw [card_anticodesOfDim_slot_slice hdims P h0n.1 h0n.2 _ fun _ ↦ mem_ravagnaniAnticodes_iff]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, ite_eq_right hdvd]

private theorem anticodesOfDim_ravagnani_eq_empty_of_not_dvd {Fq : Type*} [Field Fq] [Fintype Fq]
    {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims) {a : ℕ}
    (hndvd : ¬totalDim dims ∣ a * firstDim dims) :
    anticodesOfDim (ravagnaniAnticodes Fq dims) a = ∅ := by
  rw [← Finset.card_eq_zero, card_anticodesOfDim_ravagnani hdims a, ite_eq_right
      (by rintro (rfl | rfl) <;> [exact hndvd (by simp); exact hndvd (dvd_mul_right _ _)]),
    ite_eq_right hndvd]

/-- Vanishing of Ravagnani binomial moments (`prop:carAR`). -/
theorem binomMoment_ravagnani_eq_zero {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) (j : ℕ) {a : ℕ}
    (hndvd : ¬totalDim dims ∣ a * firstDim dims) :
    binomMoment (ravagnaniAnticodes Fq dims) C j a = 0 := by
  rw [binomMoment_def, anticodesOfDim_ravagnani_eq_empty_of_not_dvd hdims hndvd, Finset.sum_empty]

/-- Vanishing of Ravagnani weight distribution (`prop:carAR`). -/
theorem weightDist_ravagnani_eq_zero {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) (j : ℕ) {a : ℕ}
    (hndvd : ¬totalDim dims ∣ a * firstDim dims) :
    weightDist (ravagnaniAnticodes Fq dims) C j a = 0 := by
  rw [weightDist_def, anticodesOfDim_ravagnani_eq_empty_of_not_dvd hdims hndvd, Finset.sum_empty]

/-- For $r = 2$, the Delsarte-type and Ravagnani-type anticode families coincide (`L1050`). -/
theorem delsarteAnticodes_eq_ravagnaniAnticodes_of_dim_two {Fq : Type*} [Field Fq] [Fintype Fq]
    (dims : Fin 2 → ℕ) : delsarteAnticodes Fq dims = ravagnaniAnticodes Fq dims := by
  have hfirst := firstDim_of_pos dims (by decide); have hlast := lastDim_of_pos dims (by decide)
  ext B; rw [mem_delsarteAnticodes_iff, mem_ravagnaniAnticodes_iff]; constructor
  · rintro ⟨p, hp, i, hip, W, rfl⟩
    exact ⟨i, by rw [hfirst]; fin_cases i <;> fin_cases p <;> simp_all, W, rfl⟩
  · rintro ⟨i, hi, W, rfl⟩; rw [hfirst] at hi; fin_cases i
    · exact ⟨1, hlast.symm, 0, by decide, W, rfl⟩
    · exact ⟨0, by rw [hlast]; exact hi.symm, 1, by decide, W, rfl⟩

/-- For $r = 2$ under `IsTensorDims`, `normBinomMoment .D = normBinomMoment .R` (`L1050`). -/
theorem normBinomMoment_delsarte_eq_ravagnani_of_dim_two {Fq : Type*} [Field Fq] [Fintype Fq]
    {dims : Fin 2 → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) (j : ℕ) :
    normBinomMoment .D C j = normBinomMoment .R C j := by
  have hfam := delsarteAnticodes_eq_ravagnaniAnticodes_of_dim_two (Fq := Fq) dims
  have hdelta : deltaDimSet dims = {firstDim dims} := by
    rw [deltaDimSet_def, lastDim_of_pos dims (by decide), firstDim_of_pos dims (by decide)]
    have hle : dims 0 ≤ dims 1 := by
      simpa [firstDim_of_pos dims (by decide)] using (isTensorDims_iff.mp hdims).2.2.1 1
    rcases eq_or_lt_of_le hle with h01 | h01
    · rw [ite_eq_left (by rw [show Finset.univ.filter (fun s : Fin 2 ↦ dims ⟨2 - 1, by decide⟩ =
          dims s) = Finset.univ from by ext s; fin_cases s <;> simp [h01]]; decide)]
      ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨s, hs⟩ ↦ by fin_cases s <;> simp_all, fun h ↦ ⟨0, h.symm⟩⟩
    · rw [ite_eq_right (by rw [show Finset.univ.filter (fun s : Fin 2 ↦ dims ⟨2 - 1, by decide⟩ =
          dims s) = {1} from by ext s; fin_cases s <;> simp [h01.ne']]; decide)]
      ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun ⟨s, _, hsm⟩ ↦ by fin_cases s <;> simp_all, fun h ↦ ⟨0, by decide, h.symm⟩⟩
  funext a
  have hpred : AnticodeZetaPred Fq dims .D C j a ↔ AnticodeZetaPred Fq dims .R C j a := by
    simp [anticodeZetaPred_D, anticodeZetaPred_R, hdelta, hfam]
  rcases lt_or_ge a 0 with ha | ha
  · rw [normBinomMoment_of_neg .D C j ha, normBinomMoment_of_neg .R C j ha]
  · by_cases hle : a ≤ (totalDim dims : ℤ) - (tensorWeight (anticodeFamily Fq dims .R) C j : ℤ) -
        (dualTensorWeight (anticodeFamily Fq dims .R) (dualCode C) 1 : ℤ)
    · rw [normBinomMoment_of_le .D C j ha (by simpa [anticodeFamily_D, anticodeFamily_R,
          dualTensorWeight_def, hfam] using hle), normBinomMoment_of_le .R C j ha hle]
      simp [anticodeFamily_D, anticodeFamily_R, hfam]
    · have hgtR := lt_of_not_ge hle
      have hgtD : (totalDim dims : ℤ) - (tensorWeight (anticodeFamily Fq dims .D) C j : ℤ) -
          (dualTensorWeight (anticodeFamily Fq dims .D) (dualCode C) 1 : ℤ) < a := by
        simpa [anticodeFamily_D, anticodeFamily_R, dualTensorWeight_def, hfam] using hgtR
      by_cases hp : AnticodeZetaPred Fq dims .R C j a
      · rw [normBinomMoment_of_gt_of_pred .D C j ha hgtD (hpred.mpr hp),
          normBinomMoment_of_gt_of_pred .R C j ha hgtR hp]; simp [hfam]
      · rw [normBinomMoment_of_gt_of_not_pred .D C j ha hgtD (fun h ↦ hp (hpred.mp h)),
          normBinomMoment_of_gt_of_not_pred .R C j ha hgtR hp]

/-- Normalized binomial moments of a $j$-TBMD code (`prop:ZTBMD`(1), repaired with $+ t_s$). -/
theorem normBinomMoment_of_isJTBMD {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (kind : AnticodeKind) (C : TensorCode Fq dims) {j s : ℕ}
    (hjs : j ≤ s) (htbmd : IsJTBMD (anticodeFamily Fq dims kind) C j) {a : ℤ} (ha : 0 ≤ a)
    [Decidable (AnticodeZetaPred Fq dims kind C s a)] :
    normBinomMoment kind C s a =
      if AnticodeZetaPred Fq dims kind C s a then
        intQBinom (Fintype.card Fq : ℚ)
          ((Module.finrank Fq ↥C : ℤ) + a +
            (tensorWeight (anticodeFamily Fq dims kind) C s : ℤ) - (totalDim dims : ℤ)) (s : ℤ)
      else 0 := by
  have hmono : tensorWeight (anticodeFamily Fq dims kind) C j ≤
      tensorWeight (anticodeFamily Fq dims kind) C s := by
    induction hjs with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (tensorWeight_mono_j _ C _)
  rw [isJTBMD_iff] at htbmd
  have hgt : (totalDim dims : ℤ) - (tensorWeight (anticodeFamily Fq dims kind) C s : ℤ) -
      (dualTensorWeight (anticodeFamily Fq dims kind) (dualCode C) 1 : ℤ) < a := by omega
  by_cases hp : AnticodeZetaPred Fq dims kind C s a
  · rw [ite_eq_left hp]; exact normBinomMoment_of_gt_of_pred kind C s ha hgt hp
  · rw [ite_eq_right hp]; exact normBinomMoment_of_gt_of_not_pred kind C s ha hgt hp

/-- Power-series coefficient specialization for a $j$-TBMD code (`prop:ZTBMD`(2), $+ t_s$). -/
theorem coeff_tensorZeta_of_isJTBMD {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (kind : AnticodeKind) (C : TensorCode Fq dims) {j s : ℕ}
    (hjs : j ≤ s) (htbmd : IsJTBMD (anticodeFamily Fq dims kind) C j) (a : ℕ)
    [Decidable (AnticodeZetaPred Fq dims kind C s (a : ℤ))] :
    PowerSeries.coeff a (tensorZeta kind C s) =
      if AnticodeZetaPred Fq dims kind C s (a : ℤ) then
        intQBinom (Fintype.card Fq : ℚ)
          ((Module.finrank Fq ↥C : ℤ) + (a : ℤ) +
            (tensorWeight (anticodeFamily Fq dims kind) C s : ℤ) - (totalDim dims : ℤ)) (s : ℤ)
      else 0 := by
  rw [coeff_tensorZeta]; exact normBinomMoment_of_isJTBMD kind C hjs htbmd (Nat.cast_nonneg a)

/-- Counterexample showing `prop:ZTBMD` requires $+ t_s$ (`L1071, L1075`): on `Fq = ZMod 2`,
`dims = ![2, 2]`, `C = ⊤`, `j = s = 1`, `a = 0`, `3 ≠ -3/4`. -/
theorem counterexample_prop_ZTBMD_sign :
    let dims : Fin 2 → ℕ := ![2, 2]
    let C : TensorCode (ZMod 2) dims := ⊤
    IsTensorDims dims ∧ IsJTBMD (anticodeFamily (ZMod 2) dims .R) C 1 ∧
      AnticodeZetaPred (ZMod 2) dims .R C 1 0 ∧ normBinomMoment .R C 1 0 = 3 ∧
      intQBinom (Fintype.card (ZMod 2) : ℚ)
        ((Module.finrank (ZMod 2) ↥C : ℤ) + 0 -
          (tensorWeight (anticodeFamily (ZMod 2) dims .R) C 1 : ℤ) - (totalDim dims : ℤ))
        1 = (-3 / 4 : ℚ) ∧
      normBinomMoment .R C 1 0 ≠ intQBinom 2 (4 + 0 - 2 - 4) 1 := by
  classical
  let dims : Fin 2 → ℕ := ![2, 2]; let C : TensorCode (ZMod 2) dims := ⊤
  have hdims := isTensorDims_two (by decide) (by decide : 2 ≤ 2)
  have htot : totalDim dims = 4 := by rw [totalDim_def]; decide
  have hm : ravagnaniStep dims = 2 := by
    rw [ravagnaniStep_def, htot, firstDim_of_pos dims (by decide)]; decide
  have hwt1 : tensorWeight (anticodeFamily (ZMod 2) dims .R) C 1 = 2 := by
    rw [anticodeFamily_R, ← ravagnaniWeight_def, ravagnaniWeight_top_one hdims, hm]
  have htbmd : IsJTBMD (anticodeFamily (ZMod 2) dims .R) C 1 := by
    rw [isJTBMD_iff, hwt1, anticodeFamily_R, dualTensorWeight_ravagnani_eq, dualCode_top,
      ravagnaniWeight_bot_one, htot, hm]; decide
  have hpred : AnticodeZetaPred (ZMod 2) dims .R C 1 0 :=
    (anticodeZetaPred_R_iff hdims C 1 0).mpr (by simp)
  have hCdim : Module.finrank (ZMod 2) ↥C = 4 := by rw [finrank_top, finrank_tensorSpace, htot]
  have hnorm : normBinomMoment .R C 1 0 = 3 := by
    rw [normBinomMoment_of_isJTBMD .R C le_rfl htbmd le_rfl, ite_eq_left hpred, ZMod.card 2,
      hCdim, hwt1, htot]; norm_num [intQBinom_def]
  exact ⟨hdims, htbmd, hpred, hnorm,
    by rw [ZMod.card 2, hCdim, hwt1, htot]; norm_num [intQBinom_def],
    by rw [hnorm]; norm_num [intQBinom_def]⟩

/-! ### 2. Single-Slot Ravagnani $q$-Bernstein Expansion and $\varphi_{n_1}$ (`sec:zetaR`) -/

private theorem mem_ravagnani_card_one {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (hδ1 : (firstDeltaSet dims).card = 1)
    {B : TensorCode Fq dims} : B ∈ ravagnaniAnticodes Fq dims ↔
      ∃ W : Submodule Fq (Fin (dims ⟨0, isTensorDims_hr hdims⟩) → Fq),
        slotAnticode ⟨0, isTensorDims_hr hdims⟩ W = B := by
  have hr := isTensorDims_hr hdims; rw [mem_ravagnaniAnticodes_iff]
  refine ⟨fun ⟨i, hi, W, hWB⟩ ↦ ?_, fun ⟨W, hW⟩ ↦ ⟨⟨0, hr⟩, (firstDim_of_pos dims hr).symm, W, hW⟩⟩
  have heq : i = ⟨0, hr⟩ := Finset.card_le_one.mp hδ1.le i (mem_firstDeltaSet_iff.mpr hi.symm)
    ⟨0, hr⟩ (mem_firstDeltaSet_iff.mpr (firstDim_of_pos dims hr))
  subst heq; exact ⟨W, hWB⟩

private theorem ravagnani_inf_closed {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (hδ1 : (firstDeltaSet dims).card = 1) :
    ∀ B₁ ∈ ravagnaniAnticodes Fq dims, ∀ B₂ ∈ ravagnaniAnticodes Fq dims,
      B₁ ⊓ B₂ ∈ ravagnaniAnticodes Fq dims := fun B₁ hB₁ B₂ hB₂ ↦ by
  obtain ⟨W₁, rfl⟩ := (mem_ravagnani_card_one hdims hδ1).mp hB₁
  obtain ⟨W₂, rfl⟩ := (mem_ravagnani_card_one hdims hδ1).mp hB₂
  rw [slotAnticode_inf_same]; exact (mem_ravagnani_card_one hdims hδ1).mpr ⟨W₁ ⊓ W₂, rfl⟩

private theorem finrank_slotAnticode_zero_eq {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (hdims : IsTensorDims dims) (W : Submodule Fq (Fin (dims ⟨0, isTensorDims_hr hdims⟩) → Fq)) :
    Module.finrank Fq ↥(slotAnticode ⟨0, isTensorDims_hr hdims⟩ W) =
      Module.finrank Fq ↥W * ravagnaniStep dims := by
  have hr := isTensorDims_hr hdims
  rw [finrank_slotAnticode (dims_pos hdims) ⟨0, hr⟩ W, ravagnaniStep_def, firstDim_of_pos dims hr,
    mul_comm]

private theorem weightDist_eq_zero_of_lt_tensorWeight {Fq : Type*} [Field Fq] {r : ℕ}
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

/-- Single-slot Ravagnani binomial-moment expansion (`prop:BaWb`(1)): when `|δ₁| = 1`,
`B_{a' m}^{(R,j)}(C) = ∑_{b'=0}^{a'} W_{b' m}^{(R,j)}(C) qBinom q (n₁ - b') (a' - b')`. -/
theorem binomMoment_ravagnani_eq_sum_weightDist {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (hδ1 : (firstDeltaSet dims).card = 1)
    (C : TensorCode Fq dims) (j a' : ℕ) :
    binomMoment (ravagnaniAnticodes Fq dims) C j (a' * ravagnaniStep dims) =
      ∑ b' ∈ Finset.range (a' + 1),
        weightDist (ravagnaniAnticodes Fq dims) C j (b' * ravagnaniStep dims) *
          (qBinom (Fintype.card Fq) (firstDim dims - b') (a' - b') : ℚ) := by
  classical
  have hr := isTensorDims_hr hdims; have hm_pos := step_pos hdims; have hpos := dims_pos hdims
  let m := ravagnaniStep dims; let i₀ : Fin r := ⟨0, hr⟩
  let c : ℕ → ℕ → ℕ := fun b a ↦ qBinom (Fintype.card Fq) (firstDim dims - b / m) (a / m - b / m)
  have hc : ∀ b ≤ a' * m, ∀ B' ∈ anticodesOfDim (ravagnaniAnticodes Fq dims) b,
      ({ B : TensorCode Fq dims |
        B ∈ anticodesOfDim (ravagnaniAnticodes Fq dims) (a' * m) ∧ B' ≤ B }).ncard =
        c b (a' * m) := fun b hba B' hB' ↦ by
    have hnc : ({ B : TensorCode Fq dims |
        B ∈ anticodesOfDim (ravagnaniAnticodes Fq dims) (a' * m) ∧ B' ≤ B }).ncard =
        ((anticodesOfDim (ravagnaniAnticodes Fq dims) (a' * m)).filter (B' ≤ ·)).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext B; simp
    rw [hnc]
    rcases mem_anticodesOfDim_iff.mp hB' with ⟨hB'A, hB'dim⟩
    obtain ⟨W', rfl⟩ := (mem_ravagnani_card_one hdims hδ1).mp hB'A
    have hW'dim : Module.finrank Fq ↥W' = b / m := by
      rw [← hB'dim, finrank_slotAnticode_zero_eq hdims, Nat.mul_div_cancel _ hm_pos]
    have hW'_le : Module.finrank Fq ↥W' ≤ a' := by
      rw [← hB'dim, finrank_slotAnticode_zero_eq hdims] at hba
      exact Nat.le_of_mul_le_mul_right hba hm_pos
    have _ : Finite (TensorSpace Fq dims) := Module.finite_of_finite Fq
    let _ : Fintype (TensorCode Fq dims) := Fintype.ofFinite _
    have himg : (anticodesOfDim (ravagnaniAnticodes Fq dims) (a' * m)).filter
        (slotAnticode i₀ W' ≤ ·) = ((Finset.Icc W' (⊤ : Submodule Fq (Fin (dims i₀) → Fq))).filter
          fun W : Submodule Fq (Fin (dims i₀) → Fq) ↦ Module.finrank Fq ↥W = a').image
            (slotAnticode i₀) := by
      ext B; simp only [Finset.mem_filter, mem_anticodesOfDim_iff, Finset.mem_image, Finset.mem_Icc]
      refine ⟨fun ⟨⟨hBA, hBdim⟩, hle⟩ ↦ ?_, fun ⟨W, ⟨⟨hW'W, _⟩, hW_dim⟩, hWB⟩ ↦ ?_⟩
      · obtain ⟨W, rfl⟩ := (mem_ravagnani_card_one hdims hδ1).mp hBA
        rw [finrank_slotAnticode_zero_eq hdims] at hBdim
        exact ⟨W, ⟨⟨(slotAnticode_le_slotAnticode_same_iff hpos).mp hle, le_top⟩,
          Nat.eq_of_mul_eq_mul_right hm_pos hBdim⟩, rfl⟩
      · subst hWB; exact ⟨⟨(mem_ravagnani_card_one hdims hδ1).mpr ⟨W, rfl⟩,
          by rw [finrank_slotAnticode_zero_eq hdims, hW_dim]⟩,
          (slotAnticode_le_slotAnticode_same_iff hpos).mpr hW'W⟩
    rw [himg, Finset.card_image_of_injective _ (slotAnticode_inj hpos i₀),
      card_submodules_Icc (le_top : W' ≤ ⊤) hW'_le, finrank_top, Module.finrank_fin_fun]
    have h0 : dims i₀ = firstDim dims := (firstDim_of_pos dims hr).symm
    dsimp only [c]; rw [show dims i₀ - Module.finrank Fq ↥W' = firstDim dims - b / m by omega,
      hW'dim, Nat.mul_div_cancel _ hm_pos]
  rw [binomMoment_eq_sum_weightDist_mul_fiber (ravagnani_inf_closed hdims hδ1) C j (a' * m) hc,
    ← Finset.sum_filter_of_ne (p := fun b ↦ m ∣ b) fun b _ hne ↦ by
      by_contra hndvd; apply hne; rw [weightDist_ravagnani_eq_zero hdims C j
        ((totalDim_nat_dvd_mul_firstDim_iff hdims b).not.mpr hndvd), zero_mul],
    sum_range_mul_dvd hm_pos]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  dsimp only [c]; rw [Nat.mul_div_cancel _ hm_pos, Nat.mul_div_cancel _ hm_pos]
  simpa using congrArg (weightDist (ravagnaniAnticodes Fq dims) C j (b' * m) * ·)
    ((Nat.castRingHom ℚ).map_qBinom (Fintype.card Fq) (firstDim dims - b') (a' - b'))

/-- Single-slot Ravagnani weight-distribution inversion (`prop:BaWb`(2)). -/
theorem weightDist_ravagnani_eq_sum_binomMoment {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (hδ1 : (firstDeltaSet dims).card = 1)
    (C : TensorCode Fq dims) (j : ℕ) {b' : ℕ} (hb' : b' ≤ firstDim dims) :
    weightDist (ravagnaniAnticodes Fq dims) C j (b' * ravagnaniStep dims) =
      ∑ a' ∈ Finset.range (b' + 1),
        binomMoment (ravagnaniAnticodes Fq dims) C j (a' * ravagnaniStep dims) *
          (qBinom (Fintype.card Fq) (firstDim dims - a') (b' - a') : ℚ) *
          (-1 : ℚ) ^ (b' - a') * (Fintype.card Fq : ℚ) ^ ((b' - a').choose 2) := by
  let q : ℚ := (Fintype.card Fq : ℚ); let n₁ := firstDim dims; let m := ravagnaniStep dims
  have hq1 : (1 : ℚ) < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  simp_rw [binomMoment_ravagnani_eq_sum_weightDist hdims hδ1 C j]
  let term : ℕ → ℕ → ℚ := fun a' c' ↦
    weightDist (ravagnaniAnticodes Fq dims) C j (c' * m) * qBinom q (n₁ - c') (a' - c') *
      qBinom q (n₁ - a') (b' - a') * (-1 : ℚ) ^ (b' - a') * q ^ ((b' - a').choose 2)
  have h0 : ∀ x, Finset.range (x + 1) = Finset.Icc 0 x := fun x ↦ by ext y; simp
  rw [Finset.sum_congr rfl (fun _ _ ↦ by simp only [Finset.sum_mul]; rfl),
    show (∑ a' ∈ Finset.range (b' + 1), ∑ c' ∈ Finset.range (a' + 1), term a' c') =
        ∑ c' ∈ Finset.range (b' + 1), ∑ a' ∈ Finset.Icc c' b', term a' c' by
      simp_rw [h0]; exact (sum_Icc_swap 0 b' fun c' a' ↦ term a' c').symm,
    eq_comm, Finset.sum_eq_single b']
  · simp [term, m]
  · intro c' hc' _; rw [Finset.mem_range] at hc'
    have hinner : ∑ a' ∈ Finset.Icc c' b', term a' c' =
        weightDist (ravagnaniAnticodes Fq dims) C j (c' * m) * qBinom q (n₁ - c') (b' - c') *
          ∑ s ∈ Finset.range (b' - c' + 1),
            (-1 : ℚ) ^ s * q ^ (s.choose 2) * qBinom q (b' - c') s := by
      rw [Finset.mul_sum]; refine Finset.sum_bij (fun a' _ ↦ b' - a')
        (fun a' ha' ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at ha'; omega))
        (fun a₁ ha₁ a₂ ha₂ heq ↦ by rw [Finset.mem_Icc] at ha₁ ha₂; omega)
        (fun s hs ↦ ⟨b' - s, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hs; omega,
          by omega⟩, by rw [Finset.mem_range] at hs; omega⟩) fun a' ha' ↦ ?_
      rw [Finset.mem_Icc] at ha'; dsimp only [term]
      have hs1 := qBinom_symm q (by omega : a' - c' ≤ n₁ - c')
      have hs2 := qBinom_symm q (by omega : b' - a' ≤ n₁ - a')
      have hs3 := qBinom_symm q (by omega : b' - c' ≤ n₁ - c')
      rw [show n₁ - c' - (a' - c') = n₁ - a' by omega] at hs1
      rw [show n₁ - a' - (b' - a') = n₁ - b' by omega] at hs2
      rw [show n₁ - c' - (b' - c') = n₁ - b' by omega] at hs3
      have habs := qBinom_rat_mul_qBinom hq1 (by omega : n₁ - b' ≤ n₁ - a')
        (by omega : n₁ - a' ≤ n₁ - c')
      rw [show n₁ - c' - (n₁ - b') = b' - c' by omega,
        show n₁ - a' - (n₁ - b') = b' - a' by omega] at habs
      rw [← hs1, ← hs2]; linear_combination
        weightDist (ravagnaniAnticodes Fq dims) C j (c' * m) * (-1 : ℚ) ^ (b' - a') *
          q ^ ((b' - a').choose 2) * (habs + qBinom q (b' - c') (b' - a') * hs3)
    rw [hinner, sum_neg_one_pow_mul_pow_choose_two_mul_qBinom q (b' - c'),
      ite_eq_right_iff.mpr (by omega), mul_zero]
  · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self b')) h

private theorem normBinomMoment_ravagnani_mul_qBinom_eq {Fq : Type*} [Field Fq] [Fintype Fq]
    {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (hδ1 : (firstDeltaSet dims).card = 1)
    (C : TensorCode Fq dims) {j a : ℕ} (hlo : ravagnaniWeight C j ≤ a * ravagnaniStep dims)
    (ha : a ≤ firstDim dims) :
    normBinomMoment .R C j ((a * ravagnaniStep dims : ℕ) - (ravagnaniWeight C j : ℤ)) *
        qBinom (Fintype.card Fq : ℚ) (firstDim dims) a =
      binomMoment (ravagnaniAnticodes Fq dims) C j (a * ravagnaniStep dims) := by
  have hm_pos := step_pos hdims
  have hq1 : (1 : ℚ) < (Fintype.card Fq : ℚ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hx0 : 0 ≤ (a * ravagnaniStep dims : ℕ) - (ravagnaniWeight C j : ℤ) := by omega
  have ham_le : a * ravagnaniStep dims ≤ totalDim dims :=
    (firstDim_mul_step hdims) ▸ Nat.mul_le_mul_right _ ha
  have hcard_eq : (anticodesOfDim (ravagnaniAnticodes Fq dims) (a * ravagnaniStep dims)).card =
      qBinom (Fintype.card Fq) (firstDim dims) a := by
    rw [card_anticodesOfDim_ravagnani hdims (a * ravagnaniStep dims)]; split_ifs with h0n hdvd
    · rcases h0n with h0 | hn
      · rw [(mul_eq_zero.mp h0).resolve_right hm_pos.ne', qBinom_zero_right]
      · rw [← firstDim_mul_step hdims] at hn
        rw [Nat.eq_of_mul_eq_mul_right hm_pos hn, qBinom_self]
    · rw [hδ1, one_mul, mul_firstDim_div_totalDim hdims, Nat.mul_div_cancel _ hm_pos]
    · exact absurd ((totalDim_nat_dvd_mul_firstDim_iff hdims _).mpr (dvd_mul_left _ a)) hdvd
  have hcast : ((anticodesOfDim (ravagnaniAnticodes Fq dims)
      (a * ravagnaniStep dims)).card : ℚ) = qBinom (Fintype.card Fq : ℚ) (firstDim dims) a := by
    rw [hcard_eq]; simpa using (Nat.castRingHom ℚ).map_qBinom (Fintype.card Fq) (firstDim dims) a
  by_cases hle : ((a * ravagnaniStep dims : ℕ) - (ravagnaniWeight C j : ℤ)) ≤
      (totalDim dims : ℤ) - (tensorWeight (anticodeFamily Fq dims .R) C j : ℤ) -
      (dualTensorWeight (anticodeFamily Fq dims .R) (dualCode C) 1 : ℤ)
  · rw [normBinomMoment_of_le .R C j hx0 hle, anticodeFamily_R, ← ravagnaniWeight_def,
      show ((a * ravagnaniStep dims : ℕ) - (ravagnaniWeight C j : ℤ)).toNat +
        ravagnaniWeight C j = a * ravagnaniStep dims by omega,
      ← hcast, div_mul_cancel₀ _ (by rw [hcast]; exact qBinom_rat_ne_zero hq1 ha)]
  · have hgt := lt_of_not_ge hle
    have hpred : AnticodeZetaPred Fq dims .R C j
        ((a * ravagnaniStep dims : ℕ) - (ravagnaniWeight C j : ℤ)) := by
      rw [anticodeZetaPred_R_iff_ravagnaniStep_dvd hdims]
      obtain ⟨k_j, hqj⟩ := ravagnaniStep_dvd_ravagnaniWeight hdims C j
      exact ⟨(a : ℤ) - (k_j : ℤ), by rw [hqj]; push_cast; ring⟩
    rw [normBinomMoment_of_gt_of_pred .R C j hx0 hgt hpred, anticodeFamily_R, ← ravagnaniWeight_def,
      show (Module.finrank Fq ↥C : ℤ) + ((a * ravagnaniStep dims : ℕ) -
        (ravagnaniWeight C j : ℤ)) + (ravagnaniWeight C j : ℤ) - (totalDim dims : ℤ) =
        (Module.finrank Fq ↥C : ℤ) + ((a * ravagnaniStep dims : ℕ) : ℤ) - (totalDim dims : ℤ) by
          omega,
      ← hcast, binomMoment_eq_of_gt_sub_dualTensorWeight (ravagnaniAnticodes Fq dims) C j ham_le
        (by simp only [anticodeFamily_R, ← ravagnaniWeight_def] at hgt; omega)]

/-- Single-slot $q$-Bernstein expansion of the Ravagnani $j$-th weight enumerator (`thm:Wbern`). -/
theorem weightEnumerator_ravagnani_eq_sum_qBernstein {Fq : Type*} [Field Fq] [Fintype Fq]
    {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims)
    (hδ1 : (firstDeltaSet dims).card = 1) (C : TensorCode Fq dims) {j : ℕ}
    (hjk : j ≤ Module.finrank Fq ↥C) :
    weightEnumerator (ravagnaniAnticodes Fq dims) C j =
      ∑ a ∈ Finset.Icc (ravagnaniWeight C j / ravagnaniStep dims) (firstDim dims),
        MvPolynomial.C
            (normBinomMoment .R C j ((a * ravagnaniStep dims : ℕ) - (ravagnaniWeight C j : ℤ))) *
          qBernsteinEval (MvPolynomial.C (Fintype.card Fq : ℚ)) (firstDim dims) a
            (MvPolynomial.X 0 ^ ravagnaniStep dims) (MvPolynomial.X 1 ^ ravagnaniStep dims) := by
  let q : ℚ := (Fintype.card Fq : ℚ); let n₁ := firstDim dims; let m := ravagnaniStep dims
  let A := ravagnaniAnticodes Fq dims
  let Xm : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ m
  let Ym : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1 ^ m
  have hm_pos := step_pos hdims; have hq1 : (1 : ℚ) < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have ht_eq : (ravagnaniWeight C j / m) * m = ravagnaniWeight C j :=
    Nat.div_mul_cancel (ravagnaniStep_dvd_ravagnaniWeight hdims C j)
  rw [weightEnumerator_def, ← Finset.sum_filter_of_ne (p := fun b ↦ m ∣ b) fun b _ hne ↦ by
      by_contra hndvd; apply hne; rw [weightDist_ravagnani_eq_zero hdims C j
        ((totalDim_nat_dvd_mul_firstDim_iff hdims b).not.mpr hndvd), map_zero, zero_mul, zero_mul],
    show totalDim dims + 1 = n₁ * m + 1 by rw [firstDim_mul_step hdims], sum_range_mul_dvd hm_pos]
  have hbij : (∑ b' ∈ Finset.range (n₁ + 1), MvPolynomial.C (weightDist A C j (b' * m)) *
        MvPolynomial.X 0 ^ (totalDim dims - b' * m) * MvPolynomial.X 1 ^ (b' * m)) =
      ∑ b' ∈ Finset.Icc (ravagnaniWeight C j / m) n₁,
        MvPolynomial.C (weightDist A C j (b' * m)) * (Xm ^ (n₁ - b') * Ym ^ b') := by
    rw [← Finset.sum_filter_of_ne (p := fun b' ↦ ravagnaniWeight C j / m ≤ b') fun b' _ hne ↦ by
      by_contra hle; apply hne
      have hlt : b' * m < ravagnaniWeight C j :=
        ht_eq ▸ Nat.mul_lt_mul_of_pos_right (not_le.mp hle) hm_pos
      rw [weightDist_eq_zero_of_lt_tensorWeight A C (by simpa [A, ravagnaniWeight_def] using hlt),
        map_zero, zero_mul, zero_mul]]
    refine Finset.sum_congr (by ext b'; simp [Finset.mem_Icc, Finset.mem_range]; omega)
      fun b' _ ↦ ?_
    rw [show totalDim dims - b' * m = (n₁ - b') * m by
      rw [← firstDim_mul_step hdims, ← Nat.sub_mul]]
    simp only [Xm, Ym, ← pow_mul, mul_comm m, mul_assoc]
  rw [hbij]
  have hbern : ∀ b' ∈ Finset.Icc (ravagnaniWeight C j / m) n₁,
      MvPolynomial.C (weightDist A C j (b' * m)) * (Xm ^ (n₁ - b') * Ym ^ b') =
        ∑ a ∈ Finset.Icc b' n₁,
          MvPolynomial.C (weightDist A C j (b' * m) * qBinom q (n₁ - b') (a - b') / qBinom q n₁ a) *
            qBernsteinEval (MvPolynomial.C q) n₁ a Xm Ym := fun b' hb' ↦ by
    have hb'_le : b' ≤ n₁ := (Finset.mem_Icc.mp hb').2
    rw [pow_mul_pow_eq_sum_qBernsteinEval (R := MvPolynomial (Fin 2) ℚ) hq1 hb'_le Xm Ym,
      Finset.smul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_le : a ≤ n₁ := (Finset.mem_Icc.mp ha).2; have hba : b' ≤ a := (Finset.mem_Icc.mp ha).1
    have hsym := qBinom_symm q (by omega : a - b' ≤ n₁ - b')
    rw [show n₁ - b' - (a - b') = n₁ - a by omega] at hsym
    have habs := qBinom_rat_mul_qBinom hq1 (by omega : n₁ - a ≤ n₁ - b') (by omega : n₁ - b' ≤ n₁)
    rw [show n₁ - (n₁ - a) = a by omega, show n₁ - b' - (n₁ - a) = a - b' by omega,
      qBinom_symm q ha_le, qBinom_symm q hb'_le, ← qBinom_symm q (by omega : a - b' ≤ a),
      show a - (a - b') = b' by omega, hsym] at habs
    have hqeq : (qBinom q n₁ b')⁻¹ * qBinom q a b' = qBinom q (n₁ - b') (a - b') / qBinom q n₁ a :=
      by have h1 := qBinom_rat_ne_zero hq1 hb'_le; have h2 := qBinom_rat_ne_zero hq1 ha_le
         field_simp [h1, h2]; linear_combination -habs
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul]
    rw [mul_assoc (weightDist _ _ _ _), hqeq, ← mul_div_assoc]
  rw [Finset.sum_congr rfl hbern, sum_Icc_swap (ravagnaniWeight C j / m) n₁]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rcases Finset.mem_Icc.mp ha with ⟨ha_lo, ha_hi⟩
  rw [← Finset.sum_mul, ← map_sum, ← Finset.sum_div]
  have hinner_eq : ∑ b' ∈ Finset.Icc (ravagnaniWeight C j / m) a,
        weightDist A C j (b' * m) * qBinom q (n₁ - b') (a - b') = binomMoment A C j (a * m) := by
    rw [binomMoment_ravagnani_eq_sum_weightDist hdims hδ1 C j a]; symm
    rw [← Finset.sum_filter_of_ne (p := fun b' ↦ ravagnaniWeight C j / m ≤ b') fun b' _ hne ↦ by
        by_contra hle; apply hne
        have hlt : b' * m < ravagnaniWeight C j :=
          ht_eq ▸ Nat.mul_lt_mul_of_pos_right (not_le.mp hle) hm_pos
        rw [weightDist_eq_zero_of_lt_tensorWeight A C (by simpa [A, ravagnaniWeight_def] using hlt),
          zero_mul]]
    exact Finset.sum_congr (by
      ext b'; simp [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, and_comm])
      fun _ _ ↦ rfl
  have _ := ravagnaniWeight_div_le_firstDim hdims C hjk
  rw [hinner_eq, ← normBinomMoment_ravagnani_mul_qBinom_eq hdims hδ1 C
      (ht_eq ▸ Nat.mul_le_mul_right m ha_lo) ha_hi,
    mul_div_cancel_right₀ _ (qBinom_rat_ne_zero hq1 ha_hi)]

private theorem poly_coe_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R) :
    ((∑ i ∈ s, f i : Polynomial R) : PowerSeries R) = ∑ i ∈ s, (f i : PowerSeries R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coe_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coe_add, ih]

/-- Generating-function extraction of the Ravagnani $j$-th weight enumerator (`prop:varphi`). -/
theorem coeff_tensorZeta_mul_varphiPoly_eq_weightEnumerator {Fq : Type*} [Field Fq] [Fintype Fq]
    {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims)
    (hδ1 : (firstDeltaSet dims).card = 1) (C : TensorCode Fq dims) {j : ℕ}
    (hjk : j ≤ Module.finrank Fq ↥C) :
    PowerSeries.coeff (totalDim dims - ravagnaniWeight C j)
        (PowerSeries.map MvPolynomial.C (tensorZeta .R C j) *
          (((varphiPoly (Fintype.card Fq : ℚ) (firstDim dims)
              (MvPolynomial.X 0 ^ ravagnaniStep dims)
              (MvPolynomial.X 1 ^ ravagnaniStep dims)).comp
            (Polynomial.X ^ ravagnaniStep dims) :
            Polynomial (MvPolynomial (Fin 2) ℚ)) :
            PowerSeries (MvPolynomial (Fin 2) ℚ))) =
      weightEnumerator (ravagnaniAnticodes Fq dims) C j := by
  let q : ℚ := (Fintype.card Fq : ℚ); let n₁ := firstDim dims; let m := ravagnaniStep dims
  let Xm : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ m
  let Ym : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1 ^ m
  have hm_pos := step_pos hdims
  have ht_eq : (ravagnaniWeight C j / m) * m = ravagnaniWeight C j :=
    Nat.div_mul_cancel (ravagnaniStep_dvd_ravagnaniWeight hdims C j)
  have ht_le : ravagnaniWeight C j / m ≤ n₁ := ravagnaniWeight_div_le_firstDim hdims C hjk
  have hcomp : (varphiPoly q n₁ Xm Ym).comp (Polynomial.X ^ m) =
      ∑ b ∈ Finset.range (n₁ + 1),
        Polynomial.C (qBernsteinEval (MvPolynomial.C q) n₁ b Xm Ym) *
          Polynomial.X ^ ((n₁ - b) * m) := by
    rw [varphiPoly_def, Polynomial.sum_comp]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, ← pow_mul, mul_comm m]
  rw [weightEnumerator_ravagnani_eq_sum_qBernstein hdims hδ1 C hjk,
    show totalDim dims - ravagnaniWeight C j = (n₁ - ravagnaniWeight C j / m) * m by
      dsimp only [n₁, m]; rw [← firstDim_mul_step hdims, Nat.sub_mul, ht_eq]]
  change PowerSeries.coeff ((n₁ - ravagnaniWeight C j / m) * m)
      (PowerSeries.map MvPolynomial.C (tensorZeta .R C j) *
        (((varphiPoly q n₁ Xm Ym).comp (Polynomial.X ^ m) :
          Polynomial (MvPolynomial (Fin 2) ℚ)) : PowerSeries (MvPolynomial (Fin 2) ℚ))) = _
  rw [hcomp, poly_coe_sum, Finset.mul_sum, map_sum]
  have hterm : ∀ b ∈ Finset.range (n₁ + 1),
      PowerSeries.coeff ((n₁ - ravagnaniWeight C j / m) * m)
          (PowerSeries.map MvPolynomial.C (tensorZeta .R C j) *
            ((Polynomial.C (qBernsteinEval (MvPolynomial.C q) n₁ b Xm Ym) *
              Polynomial.X ^ ((n₁ - b) * m) : Polynomial (MvPolynomial (Fin 2) ℚ)) :
              PowerSeries (MvPolynomial (Fin 2) ℚ))) =
        if ravagnaniWeight C j / m ≤ b then
          MvPolynomial.C (normBinomMoment .R C j ((b * m : ℕ) - (ravagnaniWeight C j : ℤ))) *
            qBernsteinEval (MvPolynomial.C q) n₁ b Xm Ym
        else 0 := fun b hb ↦ by
    have _ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
      show PowerSeries.map MvPolynomial.C (tensorZeta .R C j) *
            (PowerSeries.C (qBernsteinEval (MvPolynomial.C q) n₁ b Xm Ym) *
              PowerSeries.X ^ ((n₁ - b) * m)) =
          PowerSeries.C (qBernsteinEval (MvPolynomial.C q) n₁ b Xm Ym) *
            (PowerSeries.X ^ ((n₁ - b) * m) * PowerSeries.map MvPolynomial.C (tensorZeta .R C j))
        by ring, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    by_cases hle : ravagnaniWeight C j / m ≤ b
    · rw [ite_eq_left (Nat.mul_le_mul_right m (by omega)), ite_eq_left hle, PowerSeries.coeff_map,
        coeff_tensorZeta, mul_comm, show (((n₁ - ravagnaniWeight C j / m) * m - (n₁ - b) * m : ℕ)
          : ℤ) = ((b * m : ℕ) : ℤ) - (ravagnaniWeight C j : ℤ) by
            rw [← Nat.sub_mul, show n₁ - ravagnaniWeight C j / m - (n₁ - b) =
              b - ravagnaniWeight C j / m by omega, Nat.sub_mul, ht_eq]
            have : ravagnaniWeight C j ≤ b * m := ht_eq ▸ Nat.mul_le_mul_right m hle; omega]
    · rw [ite_eq_right fun h ↦ hle (by have := Nat.le_of_mul_le_mul_right h hm_pos; omega),
        ite_eq_right hle, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter_of_ne
      (p := fun b ↦ ravagnaniWeight C j / m ≤ b) fun _ _ hne ↦ by
        by_contra hle; exact hne (ite_eq_right hle)]
  exact Finset.sum_congr (by ext b; simp [Finset.mem_Icc, Finset.mem_range, n₁, m, and_comm])
    fun b hb ↦ ite_eq_left (Finset.mem_Icc.mp hb).1

/-- Counterexample showing `prop:BaWb` swaps $a$ and $b$ in the $q$-binomial upper index
(`L1103–1104`): `63 ≠ 42`, `42 ≠ 63`. -/
theorem counterexample_prop_BaWb_swap :
    let dims : Fin 2 → ℕ := ![2, 3]
    let A := ravagnaniAnticodes (ZMod 2) dims
    let C : TensorCode (ZMod 2) dims := ⊤
    IsTensorDims dims ∧ (firstDeltaSet dims).card = 1 ∧
      binomMoment A C 1 6 = 63 ∧ weightDist A C 1 6 = 42 ∧
      (∑ b ∈ Finset.range 7, weightDist A C 1 b *
        (qBinom (Fintype.card (ZMod 2)) (firstDim dims - 6 * firstDim dims / totalDim dims)
          ((6 - b) * firstDim dims / totalDim dims) : ℚ)) = 42 ∧
      (∑ a ∈ Finset.range 7, binomMoment A C 1 a *
        (qBinom (Fintype.card (ZMod 2)) (firstDim dims - 6 * firstDim dims / totalDim dims)
          ((6 - a) * firstDim dims / totalDim dims) : ℚ) *
        (-1 : ℚ) ^ ((6 - a) * firstDim dims / totalDim dims) *
        (Fintype.card (ZMod 2) : ℚ) ^ (((6 - a) * firstDim dims / totalDim dims).choose 2)) = 63 ∧
      binomMoment A C 1 6 ≠ 42 ∧ weightDist A C 1 6 ≠ 63 := by
  let dims : Fin 2 → ℕ := ![2, 3]; let A := ravagnaniAnticodes (ZMod 2) dims
  let C : TensorCode (ZMod 2) dims := ⊤
  obtain ⟨hdims, htot, hn₁, hm, hCdim, _⟩ := ce_tbmd_eval_23
  have hδ1 : (firstDeltaSet dims).card = 1 := by
    rw [show firstDeltaSet dims = {0} from by ext s; fin_cases s <;> simp [firstDeltaSet_def, dims],
      Finset.card_singleton]
  have hB6 : binomMoment A C 1 6 = 63 := by
    rw [binomMoment_def, show (6 : ℕ) = totalDim dims from htot.symm, anticodesOfDim_top
        (mem_ravagnaniAnticodes_iff.mpr ⟨0, (firstDim_of_pos dims (by decide)).symm, ⊤,
          (slotAnticode_eq_top_iff (dims_pos hdims)).mpr rfl⟩),
      Finset.sum_singleton, binomMomentAt_apply, inf_top_eq, hCdim, ZMod.card 2, qBinom_one_right]
    norm_num
  have hW0 : weightDist A C 1 0 = 0 := weightDist_eq_zero_of_lt_tensorWeight A C
    (by rw [← ravagnaniWeight_def, ravagnaniWeight_top_one hdims, hm]; decide)
  have hB0 : binomMoment A C 1 0 = 0 := binomMoment_eq_zero_of_lt_tensorWeight A C
    (by rw [← ravagnaniWeight_def, ravagnaniWeight_top_one hdims, hm]; decide)
  have hB3 : binomMoment A C 1 3 = 21 := by
    have hgt : (totalDim dims : ℤ) - (dualTensorWeight A (dualCode C) 1 : ℤ) < 3 := by
      rw [dualTensorWeight_ravagnani_eq, dualCode_top, ravagnaniWeight_bot_one, htot, hm]; decide
    rw [binomMoment_eq_of_gt_sub_dualTensorWeight A C 1 (by rw [htot]; decide) hgt,
      card_anticodesOfDim_ravagnani hdims 3, ite_eq_right (by rw [htot]; decide),
      ite_eq_left (by rw [htot, hn₁]), hδ1, one_mul, htot, hn₁, show 3 * 2 / 6 = 1 by decide,
      ZMod.card 2, hCdim]; norm_num [intQBinom_def, qBinom_one_right]
  have hW3 : weightDist A C 1 3 = 21 := by
    have h := weightDist_ravagnani_eq_sum_binomMoment hdims hδ1 C 1 (b' := 1) (by rw [hn₁]; decide)
    rw [hm, hn₁, ZMod.card 2, Finset.sum_range_succ, Finset.sum_range_one] at h
    norm_num [qBinom_one_right] at h; rw [hB0, hB3] at h; linarith
  have hW6 : weightDist A C 1 6 = 42 := by
    have h := binomMoment_ravagnani_eq_sum_weightDist hdims hδ1 C 1 2
    rw [hm, hn₁, ZMod.card 2, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at h
    norm_num [qBinom_one_right] at h; rw [hB6, hW0, hW3] at h; linarith
  have htex1 : (∑ b ∈ Finset.range 7, weightDist A C 1 b *
      (qBinom (Fintype.card (ZMod 2)) (firstDim dims - 6 * firstDim dims / totalDim dims)
        ((6 - b) * firstDim dims / totalDim dims) : ℚ)) = 42 := by
    rw [hn₁, htot, show 2 - 6 * 2 / 6 = 0 by decide, Finset.sum_eq_single 6]
    · simp [hW6]
    · intro b hb _; rcases eq_or_ne b 0 with rfl | hb0; · simp [hW0]
      rcases eq_or_ne b 3 with rfl | hb3; · simp
      rw [weightDist_ravagnani_eq_zero hdims C 1 (by
        rw [totalDim_nat_dvd_mul_firstDim_iff hdims, hm]; rw [Finset.mem_range] at hb; omega),
        zero_mul]
    · exact fun h ↦ absurd (by decide : 6 ∈ Finset.range 7) h
  have htex2 : (∑ a ∈ Finset.range 7, binomMoment A C 1 a *
      (qBinom (Fintype.card (ZMod 2)) (firstDim dims - 6 * firstDim dims / totalDim dims)
        ((6 - a) * firstDim dims / totalDim dims) : ℚ) *
      (-1 : ℚ) ^ ((6 - a) * firstDim dims / totalDim dims) *
      (Fintype.card (ZMod 2) : ℚ) ^ (((6 - a) * firstDim dims / totalDim dims).choose 2)) = 63 := by
    rw [hn₁, htot, show 2 - 6 * 2 / 6 = 0 by decide, Finset.sum_eq_single 6]
    · simp [hB6]
    · intro a ha _; rw [Finset.mem_range] at ha
      rcases eq_or_ne ((6 - a) * 2 / 6) 0 with hz | hnz
      · rw [binomMoment_ravagnani_eq_zero hdims C 1 (by rw [htot, hn₁]; omega)]; simp
      · simp [qBinom_eq_zero_of_lt _ (Nat.pos_of_ne_zero hnz)]
    · exact fun h ↦ absurd (by decide : 6 ∈ Finset.range 7) h
  exact ⟨hdims, hδ1, hB6, hW6, htex1, htex2, by rw [hB6]; norm_num, by rw [hW6]; norm_num⟩

private theorem sum_range_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, (2 : ℕ) ^ i = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have := Nat.one_le_pow n 2 (by decide)
    rw [pow_succ]; omega

private theorem card_lines_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (B : Submodule (ZMod 2) V) :
    ((Finset.Icc (⊥ : Submodule (ZMod 2) V) B).filter
        fun D : Submodule (ZMod 2) V ↦ Module.finrank (ZMod 2) ↥D = 1).card =
      2 ^ Module.finrank (ZMod 2) ↥B - 1 := by
  have h := card_submodules_finrank_le B 1
  rw [ZMod.card 2, qBinom_one_right, sum_range_two_pow] at h
  exact h

/-- Counterexample showing that `thm:Wbern` fails when `|δ₁| > 1` (`L1129`): on
`Fq = ZMod 2`, `dims = ![2, 2, 3]` (`|δ₁| = 2`), `C = ⊤`, `j = 1`, evaluating
`W_C^{(R,1)}(1, 1)` gives `4158`, whereas evaluating the `thm:Wbern` right-hand side at `(1, 1)`
gives `4095`. -/
theorem counterexample_thm_Wbern_multi_slot :
    let dims : Fin 3 → ℕ := ![2, 2, 3]
    let C : TensorCode (ZMod 2) dims := ⊤
    IsTensorDims dims ∧ (firstDeltaSet dims).card = 2 ∧
      (MvPolynomial.eval fun _ ↦ (1 : ℚ))
        (weightEnumerator (ravagnaniAnticodes (ZMod 2) dims) C 1) = 4158 ∧
      (MvPolynomial.eval fun _ ↦ (1 : ℚ))
        (∑ a ∈ Finset.Icc (ravagnaniWeight C 1 / ravagnaniStep dims) (firstDim dims),
          MvPolynomial.C (normBinomMoment .R C 1
              ((a * ravagnaniStep dims : ℕ) - (ravagnaniWeight C 1 : ℤ))) *
            qBernsteinEval (MvPolynomial.C (Fintype.card (ZMod 2) : ℚ)) (firstDim dims) a
              (MvPolynomial.X 0 ^ ravagnaniStep dims)
              (MvPolynomial.X 1 ^ ravagnaniStep dims)) = 4095 ∧
      (4158 : ℚ) ≠ 4095 := by
  classical
  let dims : Fin 3 → ℕ := ![2, 2, 3]; let C : TensorCode (ZMod 2) dims := ⊤
  let A := ravagnaniAnticodes (ZMod 2) dims
  have hdims := isTensorDims_223; have hpos := dims_pos hdims
  have htot : totalDim dims = 12 := by rw [totalDim_def]; decide
  have hn₁ : firstDim dims = 2 := by rw [firstDim_of_pos dims (by decide)]; decide
  have hm : ravagnaniStep dims = 6 := by rw [ravagnaniStep_def, htot, hn₁]
  have hδ1 : (firstDeltaSet dims).card = 2 := by
    rw [show firstDeltaSet dims = {0, 1} from by ext s; fin_cases s <;> simp [firstDeltaSet_def,
      dims]]; decide
  have hwt1 : ravagnaniWeight C 1 = 6 := by rw [ravagnaniWeight_top_one hdims, hm]
  have hrhs : (MvPolynomial.eval fun _ ↦ (1 : ℚ))
      (∑ a ∈ Finset.Icc (ravagnaniWeight C 1 / ravagnaniStep dims) (firstDim dims),
        MvPolynomial.C (normBinomMoment .R C 1
            ((a * ravagnaniStep dims : ℕ) - (ravagnaniWeight C 1 : ℤ))) *
          qBernsteinEval (MvPolynomial.C (Fintype.card (ZMod 2) : ℚ)) (firstDim dims) a
            (MvPolynomial.X 0 ^ ravagnaniStep dims) (MvPolynomial.X 1 ^ ravagnaniStep dims)) =
      4095 := by
    rw [hwt1, hm, hn₁, show 6 / 6 = 1 by decide, map_sum,
      show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide), ZMod.card 2]
    have hgt : (totalDim dims : ℤ) - (tensorWeight (anticodeFamily (ZMod 2) dims .R) C 1 : ℤ) -
        (dualTensorWeight (anticodeFamily (ZMod 2) dims .R) (dualCode C) 1 : ℤ) < 6 := by
      rw [htot, anticodeFamily_R, ← ravagnaniWeight_def, hwt1, dualTensorWeight_ravagnani_eq,
        dualCode_top, ravagnaniWeight_bot_one, htot, hm]; decide
    have hnorm : normBinomMoment .R C 1 6 = 4095 := by
      rw [normBinomMoment_of_gt_of_pred .R C 1 (by decide) hgt
          ((anticodeZetaPred_R_iff_ravagnaniStep_dvd hdims C 1 6).mpr (hm ▸ dvd_rfl)),
        ZMod.card 2, finrank_top, finrank_tensorSpace, htot, anticodeFamily_R,
        ← ravagnaniWeight_def, hwt1]
      norm_num [intQBinom_def, Finset.prod_range_one]
    simp [qBernsteinEval_def, hnorm]
  have _ : Finite (TensorSpace (ZMod 2) dims) := Module.finite_of_finite (ZMod 2)
  let _ : Fintype (TensorCode (ZMod 2) dims) := Fintype.ofFinite _
  have hline_all : ((Finset.univ : Finset (TensorCode (ZMod 2) dims)).filter
      fun D : TensorCode (ZMod 2) dims ↦ Module.finrank (ZMod 2) ↥D = 1).card = 4095 := by
    have hc := card_lines_le (⊤ : TensorCode (ZMod 2) dims)
    rw [finrank_top, finrank_tensorSpace, htot] at hc
    rw [show (Finset.univ.filter fun D : TensorCode (ZMod 2) dims ↦ Module.finrank (ZMod 2) ↥D = 1)
        = (Finset.Icc (⊥ : TensorCode (ZMod 2) dims) ⊤).filter
          fun D : TensorCode (ZMod 2) dims ↦ Module.finrank (ZMod 2) ↥D = 1 from by
        ext D; simp, hc]
    decide
  have hW6 : weightDist A C 1 6 = 378 := by
    have hc6 : (anticodesOfDim A 6).card = 6 := by
      rw [card_anticodesOfDim_ravagnani hdims 6, ite_eq_right (by rw [htot]; decide),
        ite_eq_left (by rw [htot, hn₁]), hδ1, hn₁, htot, ZMod.card 2,
        show 6 * 2 / 12 = 1 by decide, qBinom_one_right]; decide
    have hconst6 : ∀ B ∈ anticodesOfDim A 6, weightDistAt A C B 1 = 63 := fun B hB ↦ by
      rcases mem_anticodesOfDim_iff.mp hB with ⟨_, hBdim⟩
      rw [weightDistAt_def, show { D : TensorCode (ZMod 2) dims | D ≤ C ⊓ B ∧
            Module.finrank (ZMod 2) ↥D = 1 ∧ ∀ B' ∈ A, D ≤ B' → B' ≤ B → B' = B } =
          ((Finset.Icc (⊥ : TensorCode (ZMod 2) dims) B).filter
            fun D : TensorCode (ZMod 2) dims ↦ Module.finrank (ZMod 2) ↥D = 1 : Finset _) from by
        ext D; simp only [Set.mem_ofPred, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
          bot_le, true_and, top_inf_eq, C]
        refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hDB, hD1⟩ ↦ ⟨hDB, hD1, fun B' hB'A hDB' hB'B ↦ ?_⟩⟩
        have h1 : 1 ≤ Module.finrank (ZMod 2) ↥B' := hD1 ▸ Submodule.finrank_mono hDB'
        have hle : Module.finrank (ZMod 2) ↥B' ≤ 6 := hBdim ▸ Submodule.finrank_mono hB'B
        rcases mem_ravagnaniAnticodes_iff.mp hB'A with ⟨i, hi, W, rfl⟩
        have hWfin : Module.finrank (ZMod 2) ↥(slotAnticode i W) = 6 * Module.finrank (ZMod 2) ↥W
          := by
          have hdiv : totalDim dims / dims i = 6 := by rw [htot, hi.trans hn₁]
          rw [finrank_slotAnticode hpos, hdiv, mul_comm]
        rw [hWfin] at h1 hle; exact Submodule.eq_of_le_of_finrank_eq hB'B (by rw [hWfin]; omega),
        Set.ncard_coe_finset, card_lines_le B, hBdim]; norm_num
    rw [weightDist_def, Finset.sum_congr rfl hconst6, Finset.sum_const, hc6]; norm_num
  have hW12 : weightDist A C 1 12 = 3780 := by
    let lines (i : Fin 3) := (Finset.Icc (⊥ : Submodule (ZMod 2) (Fin (dims i) → ZMod 2)) ⊤).filter
      fun W : Submodule (ZMod 2) (Fin (dims i) → ZMod 2) ↦ Module.finrank (ZMod 2) ↥W = 1
    let bad (i : Fin 3) (W : Submodule (ZMod 2) (Fin (dims i) → ZMod 2)) :=
      (Finset.Icc (⊥ : TensorCode (ZMod 2) dims) (slotAnticode i W)).filter
        fun D : TensorCode (ZMod 2) dims ↦ Module.finrank (ZMod 2) ↥D = 1
    let S (i : Fin 3) := (lines i).biUnion (bad i)
    have hlines_c : ∀ i : Fin 3, dims i = 2 → (lines i).card = 3 := fun i hi ↦ by
      rw [show (lines i).card = 2 ^ Module.finrank (ZMod 2)
          ↥(⊤ : Submodule (ZMod 2) (Fin (dims i) → ZMod 2)) - 1 from card_lines_le ⊤,
        finrank_top, Module.finrank_fin_fun, hi]; decide
    have hbad_disj : ∀ i : Fin 3,
        (↑(lines i) : Set (Submodule (ZMod 2) (Fin (dims i) → ZMod 2))).PairwiseDisjoint (bad i) :=
      fun i W₁ hW₁ W₂ hW₂ hne ↦ Finset.disjoint_left.mpr fun D hD₁ hD₂ ↦ by
        simp only [bad, Finset.mem_filter, Finset.mem_Icc] at hD₁ hD₂
        have h1₁ := (Finset.mem_filter.mp hW₁).2; have h1₂ := (Finset.mem_filter.mp hW₂).2
        have hinf0 : W₁ ⊓ W₂ = ⊥ := by_contra fun hb ↦ hne <| by
          have := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hb)
          exact (Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)).symm.trans
            (Submodule.eq_of_le_of_finrank_le inf_le_right (by omega))
        have hle0 := Submodule.finrank_mono ((le_inf hD₁.1.2 hD₂.1.2).trans
          ((slotAnticode_inf_same i W₁ W₂).trans
            (by rw [hinf0, (slotAnticode_eq_bot_iff hpos).mpr rfl])).le)
        rw [finrank_bot] at hle0; have := hD₁.2; omega
    have hcS : ∀ i : Fin 3, dims i = 2 → (S i).card = 189 := fun i hi ↦ by
      rw [Finset.card_biUnion (hbad_disj i), Finset.sum_congr rfl (g := fun _ ↦ 63) fun W hW ↦ by
        have hc := card_lines_le (slotAnticode i W)
        rw [finrank_slotAnticode hpos i W, (Finset.mem_filter.mp hW).2, htot,
          show ![2, 2, 3] i = 2 from hi] at hc
        exact hc, Finset.sum_const, hlines_c i hi]; decide
    let bad01 (p : Submodule (ZMod 2) (Fin (dims 0) → ZMod 2) ×
        Submodule (ZMod 2) (Fin (dims 1) → ZMod 2)) :=
      (Finset.Icc (⊥ : TensorCode (ZMod 2) dims) (slotAnticode 0 p.1 ⊓ slotAnticode 1 p.2)).filter
        fun D : TensorCode (ZMod 2) dims ↦ Module.finrank (ZMod 2) ↥D = 1
    have hcS01 : (S 0 ∩ S 1).card = 63 := by
      rw [show S 0 ∩ S 1 = (lines 0 ×ˢ lines 1).biUnion bad01 from by
          ext D; simp only [Finset.mem_inter, S, Finset.mem_biUnion, Finset.mem_product, bad, bad01,
            Finset.mem_filter, Finset.mem_Icc, le_inf_iff]
          exact ⟨fun ⟨⟨L, hL, hDL, hD1⟩, ⟨M, hM, hDM, _⟩⟩ ↦ ⟨(L, M), ⟨hL, hM⟩,
            ⟨bot_le, hDL.2, hDM.2⟩, hD1⟩, fun ⟨⟨L, M⟩, ⟨hL, hM⟩, ⟨_, hDL, hDM⟩, hD1⟩ ↦
            ⟨⟨L, hL, ⟨bot_le, hDL⟩, hD1⟩, ⟨M, hM, ⟨bot_le, hDM⟩, hD1⟩⟩⟩,
        Finset.card_biUnion fun ⟨L₁, M₁⟩ h₁ ⟨L₂, M₂⟩ h₂ hne ↦ Finset.disjoint_left.mpr fun D h₁D
            h₂D ↦ by
          simp only [Finset.mem_coe, Finset.mem_product] at h₁ h₂
          simp only [bad01, Finset.mem_filter, Finset.mem_Icc, le_inf_iff] at h₁D h₂D
          rcases ne_or_eq L₁ L₂ with hL | rfl
          · exact Finset.disjoint_left.mp (hbad_disj 0 h₁.1 h₂.1 hL) (Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨bot_le, h₁D.1.2.1⟩, h₁D.2⟩) (Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨bot_le, h₂D.1.2.1⟩, h₂D.2⟩)
          · exact Finset.disjoint_left.mp (hbad_disj 1 h₁.2 h₂.2 fun h ↦ hne (Prod.ext rfl h))
              (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨bot_le, h₁D.1.2.2⟩, h₁D.2⟩)
              (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨bot_le, h₂D.1.2.2⟩, h₂D.2⟩),
        Finset.sum_congr rfl (g := fun _ ↦ 7) fun ⟨L, M⟩ hp ↦ by
          rcases Finset.mem_product.mp hp with ⟨hL, hM⟩
          let U : ∀ i : Fin 3, Submodule (ZMod 2) (Fin (dims i) → ZMod 2)
            | 0 => L | 1 => M | 2 => ⊤
          have hcl : slotAnticode 0 L ⊓ slotAnticode 1 M = closureSubspace U := by
            rw [slotAnticode_def, slotAnticode_def, closureSubspace_inf]; congr 1; funext i
            fin_cases i <;> simp [U]
          have hd3 : Module.finrank (ZMod 2) ↥(slotAnticode 0 L ⊓ slotAnticode 1 M) = 3 := by
            rw [hcl, finrank_closureSubspace, Fin.prod_univ_three]
            change Module.finrank (ZMod 2) ↥L * Module.finrank (ZMod 2) ↥M *
              Module.finrank (ZMod 2) ↥(⊤ : Submodule (ZMod 2) (Fin (dims 2) → ZMod 2)) = 3
            rw [(Finset.mem_filter.mp hL).2, (Finset.mem_filter.mp hM).2, finrank_top,
              Module.finrank_fin_fun]; decide
          rw [show (bad01 (L, M)).card = 7 from by rw [card_lines_le, hd3]; decide],
        Finset.sum_const, Finset.card_product, hlines_c 0 rfl, hlines_c 1 rfl]; decide
    have hcUnion : (S 0 ∪ S 1).card = 315 := by
      have := Finset.card_union_add_card_inter (S 0) (S 1)
      rw [hcS 0 rfl, hcS 1 rfl, hcS01] at this; omega
    have hgood : ((Finset.univ : Finset (TensorCode (ZMod 2) dims)).filter
          fun D : TensorCode (ZMod 2) dims ↦ Module.finrank (ZMod 2) ↥D = 1) \ (S 0 ∪ S 1) =
        (Finset.univ : Finset (TensorCode (ZMod 2) dims)).filter fun D ↦ D ≤ C ⊓ ⊤ ∧
          Module.finrank (ZMod 2) ↥D = 1 ∧ ∀ B' ∈ A, D ≤ B' → B' ≤ ⊤ → B' = ⊤ := by
      ext D; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, S, Finset.mem_biUnion, bad, Finset.mem_Icc, bot_le, top_inf_eq, C]
      refine ⟨fun ⟨hD1, hnot⟩ ↦ ⟨le_top, hD1, fun B' hB'A hDB' _ ↦ ?_⟩,
          fun ⟨_, hD1, hall⟩ ↦ ⟨hD1, ?_⟩⟩
      · rcases mem_ravagnaniAnticodes_iff.mp hB'A with ⟨i, hi, W, rfl⟩
        have hi01 : i = 0 ∨ i = 1 := by
          fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl; (exfalso; revert hi; simp [dims])]
        have hW_pos : 1 ≤ Module.finrank (ZMod 2) ↥W := Nat.pos_of_ne_zero fun hW0 ↦ by
          have h00 : W = ⊥ := Submodule.finrank_eq_zero.mp hW0
          subst h00
          have hle_bot : D ≤ ⊥ := hDB'.trans ((slotAnticode_eq_bot_iff hpos).mpr rfl).le
          have := Submodule.finrank_mono hle_bot
          rw [finrank_bot] at this; omega
        have hW_le : Module.finrank (ZMod 2) ↥W ≤ 2 := by
          have := Submodule.finrank_le W; rw [Module.finrank_fin_fun] at this
          rcases hi01 with rfl | rfl <;> exact this
        rcases eq_or_lt_of_le hW_le with hW2 | hW1
        · have hWtop : W = ⊤ := Submodule.eq_top_of_finrank_eq (by
            rw [Module.finrank_fin_fun]; rcases hi01 with rfl | rfl <;> exact hW2)
          rw [hWtop, (slotAnticode_eq_top_iff hpos).mpr rfl]
        · exfalso; apply hnot
          have hmem : W ∈ lines i := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨bot_le, le_top⟩,
            by omega⟩
          rcases hi01 with rfl | rfl <;> [exact Or.inl ⟨W, hmem, hDB', hD1⟩;
            exact Or.inr ⟨W, hmem, hDB', hD1⟩]
      · have hne12 : ∀ (i : Fin 3), dims i = 2 → ∀ W ∈ lines i, D ≤ slotAnticode i W → False :=
          fun i hi W hW hDW ↦ by
            have hi_eq : dims i = firstDim dims := hi.trans hn₁.symm
            have h12 := congrArg (fun V : TensorCode (ZMod 2) dims ↦ Module.finrank (ZMod 2) ↥V)
              (hall (slotAnticode i W) (mem_ravagnaniAnticodes_iff.mpr ⟨i, hi_eq, W, rfl⟩)
                hDW le_top)
            rw [finrank_slotAnticode hpos i W, (Finset.mem_filter.mp hW).2, finrank_top,
              finrank_tensorSpace, htot, show ![2, 2, 3] i = 2 from hi] at h12
            norm_num at h12
        rintro (⟨L, hL, hDL, _⟩ | ⟨M, hM, hDM, _⟩) <;>
          [exact hne12 0 rfl L hL hDL; exact hne12 1 rfl M hM hDM]
    rw [weightDist_def, show (12 : ℕ) = totalDim dims from htot.symm, anticodesOfDim_top
        (mem_ravagnaniAnticodes_iff.mpr ⟨0, (firstDim_of_pos dims (by decide)).symm, ⊤,
          (slotAnticode_eq_top_iff hpos).mpr rfl⟩), Finset.sum_singleton, weightDistAt_def,
      show { D : TensorCode (ZMod 2) dims | D ≤ C ⊓ ⊤ ∧ Module.finrank (ZMod 2) ↥D = 1 ∧
            ∀ B' ∈ A, D ≤ B' → B' ≤ ⊤ → B' = ⊤ } =
          (((Finset.univ : Finset (TensorCode (ZMod 2) dims)).filter fun D ↦ D ≤ C ⊓ ⊤ ∧
            Module.finrank (ZMod 2) ↥D = 1 ∧ ∀ B' ∈ A, D ≤ B' → B' ≤ ⊤ → B' = ⊤) : Finset _) by
          ext D; simp, Set.ncard_coe_finset, ← hgood, Finset.card_sdiff_of_subset fun D hD ↦ by
        simp only [Finset.mem_union, S, Finset.mem_biUnion, bad, Finset.mem_filter, Finset.mem_univ,
          true_and] at hD ⊢; rcases hD with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> exact h,
      hline_all, hcUnion]; norm_num
  have hlhs : (MvPolynomial.eval fun _ ↦ (1 : ℚ)) (weightEnumerator A C 1) = 4158 := by
    rw [weightEnumerator_def, htot, map_sum]
    simp_rw [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, one_pow, mul_one]
    rw [← Finset.add_sum_erase (Finset.range 13) _ (by decide : 6 ∈ Finset.range 13),
      ← Finset.add_sum_erase ((Finset.range 13).erase 6) _ (by decide : 12 ∈ _),
      Finset.sum_eq_zero fun b hb ↦ by
        rcases eq_or_ne b 0 with rfl | hb0
        · exact weightDist_eq_zero_of_lt_tensorWeight A C
            (by rw [← ravagnaniWeight_def, hwt1]; decide)
        · exact weightDist_ravagnani_eq_zero hdims C 1 (by
            rw [totalDim_nat_dvd_mul_firstDim_iff hdims, hm]
            have hmem := Finset.mem_erase.mp hb; have hmem2 := Finset.mem_erase.mp hmem.2
            have := Finset.mem_range.mp hmem2.2; omega),
      add_zero, hW6, hW12]; norm_num
  exact ⟨hdims, hδ1, hlhs, hrhs, by norm_num⟩


end Papers.arxiv_2212_06249
