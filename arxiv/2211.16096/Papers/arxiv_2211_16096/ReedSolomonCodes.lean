module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Siddhiprada Bhoi, Paramapalli
   Udaya, Abhay Kumar Singh, "Construction of Multiple Constrained DNA Codes", arXiv:2211.16096
   (v1), https://arxiv.org/abs/2211.16096. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16096.Defs
public import Papers.arxiv_2211_16096.SecondaryStructure
public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.BCHCode
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.InformationTheory.Coding.BCHBound
import PaperLib.InformationTheory.Coding.SingletonBound
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Reed–Solomon DNA Codes over `ZMod 11`, Theorem 5 Repair, Lemma 9 Refutation, and Code Rates

Formalizes Section 4 (`Reed Solomon Codes`: Theorem 5 and Lemma 9), Section 5 (Discussion RS
witness and rate bounds; Concatenation Remark is in `HomopolymerMap`), and the logarithmic rate
bounds (`(log_4 11) / 3` and `(log_4 (11^8)) / 30`) over `ZMod 11` (`arXiv:2211.16096v1`,
`DNA_Constraint_code.tex` lines 57, 227–244). All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2211_16096

open Finset Polynomial TauCeti

local instance instFactPrimeElevenRS : Fact (Nat.Prime 11) := ⟨by decide⟩

/-! ### Reed–Solomon codes over `ZMod 11` and bridges to BCH / GRS -/

section ReedSolomonZMod11

/-- Generator polynomial `∏ i ∈ Ico (a + 1) (a + δ), (X - C (α ^ i))` of the length-10 cyclic
Reed–Solomon code over `ZMod 11`. -/
noncomputable def rsGenPoly (α : ZMod 11) (a δ : ℕ) : (ZMod 11)[X] :=
  ∏ i ∈ Finset.Ico (a + 1) (a + δ), (X - C (α ^ i))

/-- Defining product formula for `rsGenPoly`. -/
theorem rsGenPoly_def (α : ZMod 11) (a δ : ℕ) :
    rsGenPoly α a δ = ∏ i ∈ Finset.Ico (a + 1) (a + δ), (X - C (α ^ i)) := (rfl)

/-- Cyclic Reed–Solomon code `RS` of length `10` over `ZMod 11` with generator `rsGenPoly α a δ`. -/
noncomputable def rsCode11 (α : ZMod 11) (a δ : ℕ) : TauCeti.LinearCode (ZMod 11) (Fin 10) :=
  TauCeti.cyclicCodeOfGenPoly 10 (rsGenPoly α a δ)

/-- Defining formula for `rsCode11`. -/
theorem rsCode11_def (α : ZMod 11) (a δ : ℕ) :
    rsCode11 α a δ = TauCeti.cyclicCodeOfGenPoly 10 (rsGenPoly α a δ) := (rfl)

/-- Membership characterization for `rsCode11`. -/
@[simp]
theorem mem_rsCode11 {α : ZMod 11} {a δ : ℕ} {v : Fin 10 → ZMod 11} :
    v ∈ rsCode11 α a δ ↔ rsGenPoly α a δ ∣ codewordToPoly v :=
  rsCode11_def α a δ ▸ mem_cyclicCodeOfGenPoly

private lemma isPrimitiveRoot_ten_mem {α : ZMod 11} (hα : IsPrimitiveRoot α 10) :
    α = 2 ∨ α = 6 ∨ α = 7 ∨ α = 8 := by
  have hc : ∀ x : ZMod 11, x ≠ 2 → x ≠ 6 → x ≠ 7 → x ≠ 8 →
      x ^ 10 ≠ 1 ∨ x ^ 2 = 1 ∨ x ^ 5 = 1 := by decide
  by_contra h; push Not at h
  rcases hc α h.1 h.2.1 h.2.2.1 h.2.2.2 with h10 | h2 | h5
  · exact h10 hα.pow_eq_one
  · exact hα.pow_ne_one_of_pos_of_lt (by decide) (by decide) h2
  · exact hα.pow_ne_one_of_pos_of_lt (by decide) (by decide) h5

/-- `2` is a primitive `10`-th root of unity in `ZMod 11`. -/
theorem isPrimitiveRoot_two_ten : IsPrimitiveRoot (2 : ZMod 11) 10 := by
  rw [IsPrimitiveRoot.iff_def]; refine ⟨by decide, fun l hl ↦ ?_⟩
  have hmod : (2 : ZMod 11) ^ (l % 10) = 1 := by
    conv_lhs at hl => rw [← Nat.div_add_mod l 10, pow_add, pow_mul]
    rwa [show (2 : ZMod 11) ^ 10 = 1 by decide, one_pow, one_mul] at hl
  exact Nat.dvd_of_mod_eq_zero ((by decide : ∀ r : Fin 10, (2 : ZMod 11) ^ (r : ℕ) = 1 →
    (r : ℕ) = 0) ⟨l % 10, Nat.mod_lt l (by decide)⟩ hmod)

private lemma pow_mod_ten {α : ZMod 11} (hα : IsPrimitiveRoot α 10) (k : ℕ) :
    α ^ (k % 10) = α ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k 10, pow_add, pow_mul, hα.pow_eq_one, one_pow, one_mul]
private lemma inv_eq_pow_nine {α : ZMod 11} (hα : IsPrimitiveRoot α 10) : α⁻¹ = α ^ 9 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hα.pow_eq_one])

/-- Reducing `a` modulo `10` leaves `rsGenPoly α a δ` unchanged when `IsPrimitiveRoot α 10`. -/
theorem rsGenPoly_mod_ten {α : ZMod 11} (hα : IsPrimitiveRoot α 10) (a δ : ℕ) :
    rsGenPoly α a δ = rsGenPoly α (a % 10) δ := by
  rw [rsGenPoly_def, rsGenPoly_def]
  refine Finset.prod_bij (fun i _ ↦ i - a + a % 10)
    (fun _ hi ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hi; omega))
    (fun _ hi₁ _ hi₂ _ ↦ by rw [Finset.mem_Ico] at hi₁ hi₂; omega)
    (fun j hj ↦ ⟨j - a % 10 + a, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hj; omega),
      by rw [Finset.mem_Ico] at hj; omega⟩) fun i hi ↦ by
    rw [Finset.mem_Ico] at hi; have := Nat.div_add_mod a 10
    rw [← pow_mod_ten hα i, ← pow_mod_ten hα (i - a + a % 10),
      show i % 10 = (i - a + a % 10) % 10 by omega]

/-- Reducing `a` modulo `10` leaves `rsCode11 α a δ` unchanged when `IsPrimitiveRoot α 10`. -/
theorem rsCode11_mod_ten {α : ZMod 11} (hα : IsPrimitiveRoot α 10) (a δ : ℕ) :
    rsCode11 α a δ = rsCode11 α (a % 10) δ := by
  rw [rsCode11_def, rsCode11_def, rsGenPoly_mod_ten hα a δ]

private lemma isCoprime_X_sub_C_of_ne {F : Type*} [Field F] {x y : F} (hxy : x ≠ y) :
    IsCoprime (X - C x) (X - C y) := ⟨-C (x - y)⁻¹, C (x - y)⁻¹, by
  rw [show (-C (x - y)⁻¹) * (X - C x) + C (x - y)⁻¹ * (X - C y) =
    C ((x - y)⁻¹ * (x - y)) by simp only [map_mul, map_sub]; ring,
    inv_mul_cancel₀ (sub_ne_zero.mpr hxy), map_one]⟩
private lemma injOn_pow_Ico {α : ZMod 11} (hα : IsPrimitiveRoot α 10) {a δ : ℕ} (hδ : δ ≤ 11) :
    Set.InjOn (fun i : ℕ ↦ α ^ i) (Finset.Ico (a + 1) (a + δ)) := by
  have hne : ∀ {u v : ℕ}, u < v → v - u < 10 → α ^ u ≠ α ^ v := fun {u v} hlt hd huv ↦
    hα.pow_ne_one_of_pos_of_lt (Nat.sub_ne_zero_of_lt hlt) hd (mul_left_cancel₀
      (pow_ne_zero u (hα.ne_zero (by decide)))
      (by rw [← pow_add, Nat.add_sub_of_le hlt.le, huv, mul_one]))
  intro i hi j hj hij; rw [Finset.coe_Ico, Set.mem_Ico] at hi hj
  rcases lt_trichotomy i j with h | rfl | h <;>
    [exact absurd hij (hne h (by omega)); rfl; exact absurd hij.symm (hne h (by omega))]

/-- When `IsPrimitiveRoot α 10` and `δ ≤ 11`, `rsGenPoly α a δ` divides `X ^ 10 - 1`. -/
theorem rsGenPoly_dvd {α : ZMod 11} (hα : IsPrimitiveRoot α 10) (a : ℕ) {δ : ℕ} (hδ : δ ≤ 11) :
    rsGenPoly α a δ ∣ X ^ 10 - 1 := by
  rw [rsGenPoly_def]
  refine Finset.prod_dvd_of_coprime (fun i hi j hj hij ↦ isCoprime_X_sub_C_of_ne
    ((injOn_pow_Ico hα hδ).ne hi hj hij)) fun i _ ↦ Polynomial.dvd_iff_isRoot.mpr <| by
    simp only [Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_one]
    rw [pow_right_comm, hα.pow_eq_one, one_pow, sub_self]

/-- Degree of `rsGenPoly α a δ` is `δ - 1` whenever `1 ≤ δ`. -/
theorem natDegree_rsGenPoly (α : ZMod 11) (a : ℕ) {δ : ℕ} (hδ : 1 ≤ δ) :
    (rsGenPoly α a δ).natDegree = δ - 1 := by
  rw [rsGenPoly_def, Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
  simp only [natDegree_X_sub_C, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]; omega

/-- Bridge between `rsGenPoly α 0 δ` and `InformationTheory.bchGenPoly (ZMod 11) α δ`. -/
theorem rsGenPoly_zero_eq_bchGenPoly {α : ZMod 11} (hα : IsPrimitiveRoot α 10) {δ : ℕ}
    (hδ : δ ≤ 11) : rsGenPoly α 0 δ = InformationTheory.bchGenPoly (ZMod 11) α δ := by
  rw [rsGenPoly_def, InformationTheory.bchGenPoly_def, zero_add, zero_add]
  have hmp (c : ZMod 11) : minpoly (ZMod 11) c = X - C c :=
    (minpoly.eq_of_irreducible_of_monic (irreducible_X_sub_C c) (by simp) (monic_X_sub_C c)).symm
  simp_rw [hmp]
  suffices h : ∀ s : Finset ℕ, Set.InjOn (fun i : ℕ ↦ α ^ i) s →
      ∏ i ∈ s, (X - C (α ^ i)) = s.lcm (fun i ↦ X - C (α ^ i)) from
    h _ (by simpa using injOn_pow_Ico hα (a := 0) hδ)
  intro s hs; classical
  induction s using Finset.induction with
  | empty => simp
  | @insert k t hk ih =>
    rw [Finset.prod_insert hk, Finset.lcm_insert, ← ih (hs.mono (Finset.subset_insert k t))]
    let p : (ZMod 11)[X] := X - C (α ^ k); let q : (ZMod 11)[X] := ∏ i ∈ t, (X - C (α ^ i))
    have hpq : IsCoprime p q := IsCoprime.prod_right fun i hi ↦ isCoprime_X_sub_C_of_ne
      (hs.ne (Finset.mem_insert_self k t) (Finset.mem_insert_of_mem hi) fun hki ↦ hk (hki ▸ hi))
    have hass := associated_of_dvd_dvd (hpq.mul_dvd (dvd_lcm_left p q) (dvd_lcm_right p q))
      (lcm_dvd (dvd_mul_right p q) (dvd_mul_left q p))
    have hn := normalize_eq_normalize hass.dvd hass.symm.dvd
    rwa [_root_.normalize_lcm, ((monic_X_sub_C _).mul
      (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _)).normalize_eq_self] at hn

/-- Bridge between `rsCode11 α 0 δ` and `InformationTheory.bchCode (ZMod 11) α δ`. -/
theorem rsCode11_zero_eq_bchCode {α : ZMod 11} (hα : IsPrimitiveRoot α 10) {δ : ℕ}
    (hδ : δ ≤ 11) : rsCode11 α 0 δ = InformationTheory.bchCode (ZMod 11) α δ := by
  rw [rsCode11_def, InformationTheory.bchCode_def, rsGenPoly_zero_eq_bchGenPoly hα hδ]; rfl

/-- Cyclic invariance of `rsCode11 α a δ` for `IsPrimitiveRoot α 10` and `δ ≤ 11`. -/
theorem isCyclicCode_rsCode11 {α : ZMod 11} (hα : IsPrimitiveRoot α 10) (a : ℕ) {δ : ℕ}
    (hδ : δ ≤ 11) : IsCyclicCode (rsCode11 α a δ) :=
  rsCode11_def α a δ ▸ isCyclicCode_cyclicCodeOfGenPoly (rsGenPoly_dvd hα a hδ)

/-- Polynomial-root characterization of `rsCode11 α a δ`. -/
theorem mem_rsCode11_iff_eval_eq_zero {α : ZMod 11} (hα : IsPrimitiveRoot α 10) {a δ : ℕ}
    (hδ : δ ≤ 11) {v : Fin 10 → ZMod 11} :
    v ∈ rsCode11 α a δ ↔
      ∀ i ∈ Finset.Ico (a + 1) (a + δ), (codewordToPoly v).eval (α ^ i) = 0 := by
  rw [mem_rsCode11, rsGenPoly_def]
  exact ⟨fun hd i hi ↦ (Polynomial.dvd_iff_isRoot.mp
    (dvd_trans (Finset.dvd_prod_of_mem (fun k ↦ X - C (α ^ k)) hi) hd)).eq_zero, fun hr ↦
    Finset.prod_dvd_of_coprime (fun i hi j hj hij ↦ isCoprime_X_sub_C_of_ne
      ((injOn_pow_Ico hα hδ).ne hi hj hij)) fun i hi ↦ Polynomial.dvd_iff_isRoot.mpr (hr i hi)⟩

/-- Explicit coordinate-sum parity-check characterization of `rsCode11 α a δ`. -/
theorem mem_rsCode11_iff_sum_eq_zero {α : ZMod 11} (hα : IsPrimitiveRoot α 10) {a δ : ℕ}
    (hδ : δ ≤ 11) {v : Fin 10 → ZMod 11} :
    v ∈ rsCode11 α a δ ↔
      ∀ i ∈ Finset.Ico (a + 1) (a + δ), ∑ j : Fin 10, v j * (α ^ i) ^ (j : ℕ) = 0 := by
  rw [mem_rsCode11_iff_eval_eq_zero hα hδ]; simp_rw [eval_codewordToPoly]

/-- Exact `ZMod 11`-dimension of `rsCode11 α a δ`: `11 - δ`. -/
theorem finrank_rsCode11 {α : ZMod 11} (hα : IsPrimitiveRoot α 10) (a : ℕ) {δ : ℕ}
    (hδ1 : 2 ≤ δ) (hδ2 : δ ≤ 10) : Module.finrank (ZMod 11) (rsCode11 α a δ) = 11 - δ := by
  rw [rsCode11_def, finrank_cyclicCodeOfGenPoly (rsGenPoly_dvd hα a (by omega)),
    natDegree_rsGenPoly α a (by omega)]; omega

/-- `rsCode11 α a δ` is nonzero (`≠ ⊥`) for `2 ≤ δ ≤ 10`. -/
theorem rsCode11_ne_bot {α : ZMod 11} (hα : IsPrimitiveRoot α 10) (a : ℕ) {δ : ℕ}
    (hδ1 : 2 ≤ δ) (hδ2 : δ ≤ 10) : rsCode11 α a δ ≠ ⊥ := fun hbot ↦ by
  have hfr := finrank_rsCode11 hα a hδ1 hδ2; rw [hbot, finrank_bot] at hfr; omega

/-- Exact cardinality of `rsCode11 α a δ`: `11 ^ (11 - δ)`. -/
theorem natCard_rsCode11 {α : ZMod 11} (hα : IsPrimitiveRoot α 10) (a : ℕ) {δ : ℕ}
    (hδ1 : 2 ≤ δ) (hδ2 : δ ≤ 10) :
    Nat.card (rsCode11 α a δ : Set (Fin 10 → ZMod 11)) = 11 ^ (11 - δ) := by
  simpa [Nat.card_zmod, finrank_rsCode11 hα a hδ1 hδ2] using
    Module.natCard_eq_pow_finrank (K := ZMod 11) (V := rsCode11 α a δ)

/-- Exact minimum Hamming distance of `rsCode11 α a δ`: `δ`. -/
theorem hammingMinDist_rsCode11 {α : ZMod 11} (hα : IsPrimitiveRoot α 10) (a : ℕ) {δ : ℕ}
    (hδ1 : 2 ≤ δ) (hδ2 : δ ≤ 10) :
    (rsCode11 α a δ : Set (Fin 10 → ZMod 11)).hammingMinDist = δ := by
  have hlb : δ ≤ (rsCode11 α a δ : Set (Fin 10 → ZMod 11)).hammingMinDist := by
    rw [rsCode11_def]
    refine le_hammingMinDist_cyclicCodeOfGenPoly_of_dvd_of_aeval_pow_eq_zero (b := a + 1) hα hδ1
      (rsGenPoly_dvd hα a (by omega)) (by rw [natDegree_rsGenPoly α a (by omega)]; omega)
      fun j hj ↦ ?_
    rw [rsGenPoly_def, map_prod]
    exact Finset.prod_eq_zero (i := a + 1 + j) (Finset.mem_Ico.mpr
      ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩) (by simp)
  have hub := finrank_add_hammingMinDist_le_card_add_one (rsCode11_ne_bot hα a hδ1 hδ2)
  rw [finrank_rsCode11 hα a hδ1 hδ2, Fintype.card_fin] at hub; omega

/-- `rsCode11 α a δ` is Maximum Distance Separable (`IsMDS`) for `2 ≤ δ ≤ 10`. -/
theorem isMDS_rsCode11 {α : ZMod 11} (hα : IsPrimitiveRoot α 10) (a : ℕ) {δ : ℕ}
    (hδ1 : 2 ≤ δ) (hδ2 : δ ≤ 10) : IsMDS (rsCode11 α a δ) := by
  rw [isMDS_iff_of_ne_bot (rsCode11_ne_bot hα a hδ1 hδ2), finrank_rsCode11 hα a hδ1 hδ2,
    hammingMinDist_rsCode11 hα a hδ1 hδ2, Fintype.card_fin]; omega

private def rsBasisVec (α : ZMod 11) (a r : ℕ) : Fin 10 → ZMod 11 :=
  fun j ↦ α ^ ((9 * a + r) * (j : ℕ) % 10)
private lemma rsBasisVec_eq {α : ZMod 11} (hα : IsPrimitiveRoot α 10) (a r : ℕ) (j : Fin 10) :
    rsBasisVec α a r j = (α⁻¹) ^ (a * (j : ℕ)) * (α ^ r) ^ (j : ℕ) := by
  rw [rsBasisVec, pow_mod_ten hα, inv_eq_pow_nine hα, ← pow_mul, ← pow_mul, ← pow_add]
  congr 1; ring
private lemma rsBasisVec_zero_ne_zero (α : ZMod 11) (a : ℕ) : rsBasisVec α a 0 ≠ 0 := fun h ↦ by
  have h00 := congrFun h 0; simp [rsBasisVec] at h00
private lemma rsBasisVec_mem {α : ZMod 11} (hα : IsPrimitiveRoot α 10) (a : ℕ) {δ r : ℕ}
    (hδ2 : δ ≤ 10) (hr : r < 11 - δ) : rsBasisVec α a r ∈ rsCode11 α a δ := by
  rw [mem_rsCode11_iff_sum_eq_zero hα (by omega)]; intro i hi; rw [Finset.mem_Ico] at hi
  have hgeom : ∑ j : Fin 10, (α ^ (r + (i - a))) ^ (j : ℕ) = 0 := by
    have hm := geom_sum_mul (α ^ (r + (i - a))) 10
    rw [pow_right_comm, hα.pow_eq_one, one_pow, sub_self] at hm
    rw [Fin.sum_univ_eq_sum_range]; exact (mul_eq_zero.mp hm).resolve_right
      (sub_ne_zero.mpr (hα.pow_ne_one_of_pos_of_lt (by omega) (by omega)))
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hgeom
  rw [rsBasisVec, pow_mod_ten hα, ← pow_mul, ← pow_mul, ← pow_add,
    show (9 * a + r) * (j : ℕ) + i * (j : ℕ) = 10 * (a * (j : ℕ)) + (r + (i - a)) * (j : ℕ) by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show a ≤ i by omega); rw [hd]; simp; ring,
    pow_add, pow_mul, hα.pow_eq_one, one_pow, one_mul, pow_mul]
private lemma grsCode_mem_sum {α : ZMod 11} (hα : IsPrimitiveRoot α 10) (a : ℕ) {k : ℕ}
    (hk : 0 < k) {x : Fin 10 → ZMod 11}
    (hx : x ∈ TauCeti.grsCode (fun j : Fin 10 ↦ α ^ (j : ℕ))
      (fun j : Fin 10 ↦ (Units.mk0 α (hα.ne_zero (by decide)))⁻¹ ^ (a * (j : ℕ))) k) :
    ∃ f : (ZMod 11)[X],
      f.natDegree < k ∧ x = ∑ r ∈ Finset.range k, f.coeff r • rsBasisVec α a r := by
  obtain ⟨f, hf, hfx⟩ := mem_grsCode.mp hx; rw [Polynomial.mem_degreeLT] at hf
  have hdeg : f.natDegree < k := if hf0 : f = 0 then by simpa [hf0] using hk
    else (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr hf
  refine ⟨f, hdeg, funext fun j ↦ ?_⟩; rw [← hfx j, Polynomial.eval_eq_sum_range' hdeg]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, rsBasisVec_eq hα,
    Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0]
  refine Finset.sum_congr rfl fun r _ ↦ by rw [← pow_mul, ← pow_mul]; ring

/-- Generalized Reed–Solomon presentation of `rsCode11 α a δ`. -/
theorem rsCode11_eq_grsCode {α : ZMod 11} (hα : IsPrimitiveRoot α 10) (a : ℕ) {δ : ℕ}
    (hδ1 : 2 ≤ δ) (hδ2 : δ ≤ 10) :
    rsCode11 α a δ = TauCeti.grsCode (fun j : Fin 10 ↦ α ^ (j : ℕ))
      (fun j : Fin 10 ↦ (Units.mk0 α (hα.ne_zero (by decide)))⁻¹ ^ (a * (j : ℕ))) (11 - δ) := by
  refine (Submodule.eq_of_le_of_finrank_eq (fun x hx ↦ ?_) ?_).symm
  · obtain ⟨f, _, rfl⟩ := grsCode_mem_sum hα a (by omega) hx
    exact Submodule.sum_mem _ fun r hr ↦
      Submodule.smul_mem _ _ (rsBasisVec_mem hα a hδ2 (Finset.mem_range.mp hr))
  · rw [finrank_grsCode (fun j₁ j₂ h ↦ Fin.ext (hα.pow_inj j₁.2 j₂.2 h)) _
      (by rw [Fintype.card_fin]; omega), finrank_rsCode11 hα a hδ1 hδ2]

end ReedSolomonZMod11

/-! ### Theorem 5 refutation, sharp repair, and exact distances -/

section Theorem5

private def phiCoordDistB (x y : ZMod 11) : ℕ :=
  (if phi0 x 0 = phi0 y 0 then 0 else 1) +
    (if phi0 x 1 = phi0 y 1 then 0 else 1) + (if phi0 x 2 = phi0 y 2 then 0 else 1)
private lemma phiCoordDistB_eq (x y : ZMod 11) : phiCoordDistB x y = phiCoordDist x y := by
  rw [phiCoordDist_def, hammingDist, Finset.card_filter, Fin.sum_univ_three]
  dsimp [phiCoordDistB]; split_ifs <;> simp
private def phiDistB (x y : Fin 10 → ZMod 11) : ℕ := ∑ i : Fin 10, phiCoordDistB (x i) (y i)
private lemma phiDistB_eq (x y : Fin 10 → ZMod 11) : phiDistB x y = phiDist x y :=
  (phiDist_def x y).symm ▸ Finset.sum_congr rfl fun i _ ↦ phiCoordDistB_eq (x i) (y i)

private lemma lt_pow_eleven : ∀ {k : ℕ}, 1 ≤ k → k < 11 ^ k
  | 1, _ => by decide
  | k + 2, _ => by have := lt_pow_eleven (k := k + 1) (by omega); rw [pow_succ]; nlinarith

/-- Refutation of Theorem 5's cardinality claim: `|φ(RS)| = 11 ^ (11 - δ) ≠ 11 - δ`. -/
theorem theorem5_card_refuted {α : ZMod 11} (hα : IsPrimitiveRoot α 10) {a δ : ℕ}
    (hδ1 : 2 ≤ δ) (hδ2 : δ ≤ 10) :
    Nat.card (phi '' (rsCode11 α a δ : Set (Fin 10 → ZMod 11))) = 11 ^ (11 - δ) ∧
      Nat.card (phi '' (rsCode11 α a δ : Set (Fin 10 → ZMod 11))) ≠ 11 - δ := by
  have hcard : Nat.card (phi '' (rsCode11 α a δ : Set (Fin 10 → ZMod 11))) = 11 ^ (11 - δ) := by
    rw [(phi_code_parameters _).1, natCard_rsCode11 hα a hδ1 hδ2]
  exact ⟨hcard, hcard ▸ (lt_pow_eleven (by omega : 1 ≤ 11 - δ)).ne'⟩

private lemma one_le_phiCoordDist_of_ne {x y : ZMod 11} (hxy : x ≠ y) : 1 ≤ phiCoordDist x y :=
  phiCoordDist_def x y ▸ Nat.succ_le_of_lt (hammingDist_pos.mpr fun h ↦ hxy (phi0_injective h))
private lemma hammingDist_le_phiDist {n : ℕ} (x y : Fin n → ZMod 11) :
    hammingDist x y ≤ phiDist x y := by
  rw [hammingDist, phiDist_def, Finset.card_eq_sum_ones]
  exact (Finset.sum_le_sum fun i hi ↦ one_le_phiCoordDist_of_ne (Finset.mem_filter.mp hi).2).trans
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)

private lemma cyclicShift_pow_mem {R : Type*} [Semiring R] {n : ℕ} {C : LinearCode R (Fin n)}
    (hC : IsCyclicCode C) (k : ℕ) {x : Fin n → R} (hx : x ∈ C) :
    ((cyclicShiftEquiv R n ^ k) x) ∈ C := by
  induction k with
  | zero => simpa using hx
  | succ _ ih => rw [pow_succ', mul_apply_eq_comp]; exact hC _ ih
private lemma cyclicShiftEquiv_pow_apply' {R : Type*} [Semiring R] (n k : ℕ) (x : Fin n → R)
    (i : Fin n) : (cyclicShiftEquiv R n ^ k) x i = x (((cyclicShiftPerm n) ^ k).symm i) := by
  induction k generalizing i with
  | zero => rfl
  | succ _ ih => rw [pow_succ', mul_apply_eq_comp, cyclicShiftEquiv_apply, ih]; rfl
private lemma cyclicShiftPerm_symm_zero (i : Fin 10) :
    ((cyclicShiftPerm 10 ^ (10 - i.1)).symm) 0 = i := by revert i; decide
private def rsDiffVec (α : ZMod 11) (a : ℕ) (j : Fin 10) : ZMod 11 :=
  rsBasisVec α a 1 j - rsBasisVec α a 0 j
private lemma rsDiffVec_ne_zero {α : ZMod 11} (hα : IsPrimitiveRoot α 10) (a : ℕ) {j : Fin 10}
    (hj : j ≠ 0) : rsDiffVec α a j ≠ 0 := by
  rw [rsDiffVec, rsBasisVec_eq hα, rsBasisVec_eq hα, pow_zero, one_pow, mul_one, pow_one,
    ← mul_sub_one, mul_ne_zero_iff]
  exact ⟨pow_ne_zero _ (inv_ne_zero (hα.ne_zero (by decide))),
    sub_ne_zero.mpr (hα.pow_ne_one_of_pos_of_lt (Fin.val_ne_zero_iff.mpr hj) j.2)⟩
private lemma zmod11_inv_eq_pow_nine {x : ZMod 11} (hx : x ≠ 0) : x⁻¹ = x ^ 9 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ', ZMod.pow_card_sub_one_eq_one hx])
private def isSingleDiff (d : ZMod 11) : Bool := d == 3 || d == 5 || d == 6 || d == 8
private def uniquePreimage (d : ZMod 11) : ZMod 11 :=
  if d = 3 then 8 else if d = 5 then 5 else if d = 6 then 10 else 0
private lemma uniquePreimage_spec {x y : ZMod 11} (h1 : phiCoordDist x y = 1)
    (hs : isSingleDiff (y - x) = true) : x = uniquePreimage (y - x) := by
  have hc : ∀ x y : ZMod 11, phiCoordDistB x y = 1 → isSingleDiff (y - x) = true →
      x = uniquePreimage (y - x) := by decide
  rw [← phiCoordDistB_eq] at h1; exact hc x y h1 hs
private def checkDist9Case (α : ZMod 11) (a₀ : Fin 10) (t u₀ : ZMod 11) : Bool :=
  if t == 0 then true
  else match (List.finRange 10).find? (fun j ↦ j != 0 && isSingleDiff (t * rsDiffVec α a₀.1 j))
    with
    | none => false
    | some j₀ =>
      let x₀ := uniquePreimage (t * rsDiffVec α a₀.1 j₀)
      let c₁ := (x₀ - u₀ * rsBasisVec α a₀.1 0 j₀) * (rsDiffVec α a₀.1 j₀) ^ 9
      !((List.finRange 10).all fun j ↦
        let u := u₀ * rsBasisVec α a₀.1 0 j + c₁ * rsDiffVec α a₀.1 j
        j == 0 || (phiCoordDistB u (u + t * rsDiffVec α a₀.1 j) == 1))
private lemma checkDist9_two (a₀ : Fin 10) :
    ∀ t u₀ : ZMod 11, checkDist9Case 2 a₀ t u₀ = true := by fin_cases a₀ <;> decide
private lemma checkDist9_six (a₀ : Fin 10) :
    ∀ t u₀ : ZMod 11, checkDist9Case 6 a₀ t u₀ = true := by fin_cases a₀ <;> decide
private lemma checkDist9_seven (a₀ : Fin 10) :
    ∀ t u₀ : ZMod 11, checkDist9Case 7 a₀ t u₀ = true := by fin_cases a₀ <;> decide
private lemma checkDist9_eight (a₀ : Fin 10) :
    ∀ t u₀ : ZMod 11, checkDist9Case 8 a₀ t u₀ = true := by fin_cases a₀ <;> decide
private lemma checkDist9_of_prim {α : ZMod 11} (hα : IsPrimitiveRoot α 10) (a₀ : Fin 10)
    (t u₀ : ZMod 11) : checkDist9Case α a₀ t u₀ = true := by
  rcases isPrimitiveRoot_ten_mem hα with rfl | rfl | rfl | rfl
  exacts [checkDist9_two a₀ t u₀, checkDist9_six a₀ t u₀,
    checkDist9_seven a₀ t u₀, checkDist9_eight a₀ t u₀]
private lemma rsCode11_nine_coords {α : ZMod 11} (hα : IsPrimitiveRoot α 10) (a₀ : Fin 10)
    {w : Fin 10 → ZMod 11} (hw : w ∈ rsCode11 α a₀.1 9) :
    ∃ c₁ : ZMod 11, ∀ j : Fin 10, w j = w 0 * rsBasisVec α a₀.1 0 j + c₁ * rsDiffVec α a₀.1 j := by
  rw [rsCode11_eq_grsCode hα a₀.1 (by decide) (by decide)] at hw
  obtain ⟨f, _, hsum⟩ := grsCode_mem_sum hα a₀.1 (by decide) hw
  have hc (j : Fin 10) :
      w j = f.coeff 0 * rsBasisVec α a₀.1 0 j + f.coeff 1 * rsBasisVec α a₀.1 1 j := by
    simpa [Finset.sum_range_succ, Finset.sum_range_one] using congrFun hsum j
  have h0 := hc 0; simp only [rsBasisVec, Fin.val_zero, mul_zero, Nat.zero_mod, pow_zero,
    mul_one] at h0
  refine ⟨f.coeff 1, fun j ↦ ?_⟩; rw [rsDiffVec, hc j, h0]; ring

/-- Refutation of Theorem 5's `δ = 9` exact distance claim: for EVERY primitive element
`α : ZMod 11` and EVERY `a : ℕ`, `10 ≤ Set.hammingMinDist (phi '' rsCode11 α a 9)`. -/
theorem theorem5_dist_nine_refuted {α : ZMod 11} (hα : IsPrimitiveRoot α 10) (a : ℕ) :
    10 ≤ Set.hammingMinDist (phi '' (rsCode11 α a 9 : Set (Fin 10 → ZMod 11))) := by
  rw [(phi_code_parameters _).2.1, rsCode11_mod_ten hα a 9, phiMinDist_def]
  let a₀ : Fin 10 := ⟨a % 10, Nat.mod_lt a (by decide)⟩
  refine le_csInf ⟨_, 0, Submodule.zero_mem _, rsBasisVec α a₀.1 0,
    rsBasisVec_mem hα a₀.1 (by decide) (by decide), (rsBasisVec_zero_ne_zero α a₀.1).symm, rfl⟩ ?_
  rintro d ⟨u, hu, v, hv, huv, rfl⟩; by_contra hlt; have hle9 : phiDist u v ≤ 9 := by omega
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 10, u i₀ = v i₀ := by
    by_contra hall; push Not at hall
    have := le_trans (by rw [hammingDist, Finset.filter_true_of_mem fun i _ ↦ hall i,
      Finset.card_fin] : 10 ≤ hammingDist u v) (hammingDist_le_phiDist u v); omega
  let k := 10 - i₀.1; let σ := (cyclicShiftPerm 10 ^ k).symm
  let f := cyclicShiftEquiv (ZMod 11) 10 ^ k; let u' := f u; let v' := f v
  have hcyc := isCyclicCode_rsCode11 hα a₀.1 (δ := 9) (by decide)
  have hu' : u' ∈ rsCode11 α a₀.1 9 := cyclicShift_pow_mem hcyc k hu
  have hv' : v' ∈ rsCode11 α a₀.1 9 := cyclicShift_pow_mem hcyc k hv
  have hu'v' : u' ≠ v' := fun h ↦ huv (f.injective h)
  have heq0 : u' 0 = v' 0 := by
    change f u 0 = f v 0
    rw [cyclicShiftEquiv_pow_apply', cyclicShiftEquiv_pow_apply', cyclicShiftPerm_symm_zero]
    exact hi₀
  have hdist' : phiDist u' v' ≤ 9 := by
    rw [show u' = fun i ↦ u (σ i) from funext (cyclicShiftEquiv_pow_apply' 10 k u),
      show v' = fun i ↦ v (σ i) from funext (cyclicShiftEquiv_pow_apply' 10 k v),
      phiDist_def, Equiv.sum_comp σ fun i ↦ phiCoordDist (u i) (v i)]
    rwa [phiDist_def] at hle9
  have hhd9' : 9 ≤ hammingDist u' v' :=
    (hammingMinDist_rsCode11 hα a₀.1 (δ := 9) (by decide) (by decide)) ▸
      Set.hammingMinDist_le hu' hv' hu'v'
  have hne_pos : ∀ j : Fin 10, j ≠ 0 → u' j ≠ v' j := fun j hj heqj ↦ by
    have hle8 : hammingDist u' v' ≤ 8 := by
      rw [hammingDist]
      refine (Finset.card_le_card (t := (Finset.univ.erase 0).erase j) fun i hi ↦ ?_).trans_eq
        (by simp [hj])
      exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_filter.mp hi).2 (h ▸ heqj),
        Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_filter.mp hi).2 (h ▸ heq0), Finset.mem_univ _⟩⟩
    omega
  have hall_one : ∀ j : Fin 10, j ≠ 0 → phiCoordDist (u' j) (v' j) = 1 := fun j hj ↦ by
    let g (i : Fin 10) : ℕ := phiCoordDist (u' i) (v' i)
    have hge1 : ∀ i ≠ (0 : Fin 10), 1 ≤ g i := fun i hi ↦ one_le_phiCoordDist_of_ne (hne_pos i hi)
    have h1 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ (0 : Fin 10))
    have h2 := Finset.add_sum_erase (Finset.univ.erase 0) g
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
    have hrest : 8 ≤ ∑ i ∈ (Finset.univ.erase (0 : Fin 10)).erase j, g i := by
      simpa [hj] using Finset.card_nsmul_le_sum ((Finset.univ.erase (0 : Fin 10)).erase j) g 1
        fun i hi ↦ hge1 i (Finset.mem_erase.mp (Finset.erase_subset _ _ hi)).1
    have := hge1 j hj; rw [phiDist_def] at hdist'; dsimp only [g] at *; omega
  obtain ⟨cu, hcu⟩ := rsCode11_nine_coords hα a₀ hu'
  obtain ⟨cv, hcv⟩ := rsCode11_nine_coords hα a₀ hv'
  set t : ZMod 11 := cv - cu
  have ht0 : t ≠ 0 := fun ht ↦ hu'v' (funext fun j ↦ by
    have := sub_eq_zero.mp ht; rw [hcu j, hcv j, heq0, this])
  have hchk := checkDist9_of_prim hα a₀ t (u' 0)
  simp only [checkDist9Case, beq_false_of_ne ht0, Bool.false_eq_true, ↓reduceIte] at hchk
  cases hfind : (List.finRange 10).find?
      (fun j ↦ j != 0 && isSingleDiff (t * rsDiffVec α a₀.1 j)) with
  | none => simp [hfind] at hchk
  | some j₀ =>
    rw [hfind] at hchk; dsimp only at hchk
    have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hpred
    let d₀ := rsDiffVec α a₀.1 j₀
    have hdiff_eq (j) : v' j - u' j = t * rsDiffVec α a₀.1 j := by rw [hcu j, hcv j, heq0]; ring
    have hcu_eq : cu = (uniquePreimage (t * d₀) - u' 0 * rsBasisVec α a₀.1 0 j₀) * d₀ ^ 9 := by
      have hp := uniquePreimage_spec (hall_one j₀ hpred.1) (by rw [hdiff_eq j₀]; exact hpred.2)
      rw [hdiff_eq j₀] at hp
      rw [← show cu * d₀ = uniquePreimage (t * d₀) - u' 0 * rsBasisVec α a₀.1 0 j₀ by
        linear_combination -(hcu j₀) + hp,
        ← zmod11_inv_eq_pow_nine (rsDiffVec_ne_zero hα a₀.1 hpred.1), mul_assoc,
        mul_inv_cancel₀ (rsDiffVec_ne_zero hα a₀.1 hpred.1), mul_one]
    simp only [Bool.not_eq_true', List.all_eq_false, List.mem_finRange, true_and] at hchk
    obtain ⟨j, hj⟩ := hchk; have h1 := hall_one j fun h ↦ by simp [h] at hj
    rw [← phiCoordDistB_eq, hcu j, hcu_eq, show v' j = u' 0 * rsBasisVec α a₀.1 0 j +
      (uniquePreimage (t * d₀) - u' 0 * rsBasisVec α a₀.1 0 j₀) * d₀ ^ 9 * rsDiffVec α a₀.1 j +
      t * rsDiffVec α a₀.1 j by rw [← hcu_eq, ← hcu j, ← hdiff_eq j]; ring] at h1
    dsimp only [d₀] at h1; simp [h1] at hj

private lemma prim_mem_list {α : ZMod 11} (hα : IsPrimitiveRoot α 10) :
    α ∈ ([2, 6, 7, 8] : List (ZMod 11)) := by
  rcases isPrimitiveRoot_ten_mem hα with rfl | rfl | rfl | rfl <;> simp
private def witness8Triples : Fin 10 → ZMod 11 × ZMod 11 × ZMod 11 :=
  ![(1,0,0),(0,1,0),(0,0,1),(1,1,9),(1,0,1),(2,0,0),(0,2,0),(0,0,2),(1,0,1),(1,2,3)]
private def witness8Vec (α : ZMod 11) (a₀ : Fin 10) : Fin 10 → ZMod 11 :=
  let (c₀, c₁, c₂) := witness8Triples a₀
  fun j ↦ c₀ * rsBasisVec α a₀.1 0 j + c₁ * rsBasisVec α a₀.1 1 j + c₂ * rsBasisVec α a₀.1 2 j
private lemma witness8Vec_valid {α : ZMod 11} (hα : IsPrimitiveRoot α 10) (a₀ : Fin 10) :
    witness8Vec α a₀ ≠ 0 ∧ phiDist 0 (witness8Vec α a₀) ≤ 10 := by
  rw [← phiDistB_eq]; exact (by decide : ∀ α ∈ ([2, 6, 7, 8] : List (ZMod 11)), ∀ a₀ : Fin 10,
    witness8Vec α a₀ ≠ 0 ∧ phiDistB 0 (witness8Vec α a₀) ≤ 10) α (prim_mem_list hα) a₀
private def witness9Pairs : Fin 10 → ZMod 11 × ZMod 11 × ZMod 11 × ZMod 11 :=
  ![(0, 0, 1, 0), (0, 0, 0, 1), (0, 0, 1, 1), (1, 2, 2, 10), (1, 0, 7, 4),
    (0, 0, 2, 0), (0, 0, 0, 2), (0, 1, 4, 7), (2, 1, 6, 3), (0, 0, 1, 1)]
private lemma witness9_minDist_le {α : ZMod 11} (hα : IsPrimitiveRoot α 10) (a₀ : Fin 10) :
    phiMinDist (rsCode11 α a₀.1 9 : Set (Fin 10 → ZMod 11)) ≤ 11 := by
  have hc : ∀ α ∈ ([2, 6, 7, 8] : List (ZMod 11)), ∀ a₀ : Fin 10,
      let (c₀, c₁, d₀, d₁) := witness9Pairs a₀
      let u := fun j ↦ c₀ * rsBasisVec α a₀.1 0 j + c₁ * rsBasisVec α a₀.1 1 j
      let v := fun j ↦ d₀ * rsBasisVec α a₀.1 0 j + d₁ * rsBasisVec α a₀.1 1 j
      u ≠ v ∧ phiDistB u v ≤ 11 := by decide
  have hw (c₀ c₁ : ZMod 11) := Submodule.add_mem (rsCode11 α a₀.1 9)
    (Submodule.smul_mem _ c₀ (rsBasisVec_mem hα a₀.1 (by decide) (r := 0) (by decide)))
    (Submodule.smul_mem _ c₁ (rsBasisVec_mem hα a₀.1 (by decide) (r := 1) (by decide)))
  have h := hc α (prim_mem_list hα) a₀; dsimp only at h; rw [phiMinDist_def]
  exact le_trans (Nat.sInf_le ⟨_, hw _ _, _, hw _ _, h.1, (phiDistB_eq _ _).symm⟩) h.2
private lemma two_le_hammingDist_revComp_of_ne_ten {a b : ZMod 11} (ha : a ≠ 10) :
    2 ≤ hammingDist (phi0 a) (revCompSeq (phi0 b)) := by
  rw [show revCompSeq (phi0 b) = fun j : Fin 3 ↦ (phi0 b j.rev).comp from
    funext (revCompSeq_apply (phi0 b))]
  exact (by decide : ∀ a b : ZMod 11, a ≠ 10 →
    2 ≤ hammingDist (phi0 a) (fun j : Fin 3 ↦ (phi0 b j.rev).comp)) a b ha
private lemma revComp_dist_ge_of_nonTen {x y : Fin 10 → ZMod 11} {k : ℕ}
    (hk : k ≤ (Finset.univ.filter (fun i : Fin 10 ↦ x i ≠ 10)).card) :
    10 + k ≤ hammingDist (phi x) (revCompSeq (phi y)) := by
  let g (i : Fin 10) : ℕ := hammingDist (phi0 (x i)) (revCompSeq (phi0 (y i.rev)))
  let e : Fin 10 × Fin 3 ≃ Fin 30 :=
    ⟨fun p ↦ ⟨3 * p.1.1 + p.2.1, by omega⟩, fun m ↦ (⟨m.1 / 3, by omega⟩, ⟨m.1 % 3, by omega⟩),
     fun p ↦ by ext <;> dsimp <;> omega, fun m ↦ Fin.ext (by dsimp; omega)⟩
  have hpart : hammingDist (phi x) (revCompSeq (phi y)) = ∑ i : Fin 10, g i := by
    rw [hammingDist, Finset.card_filter, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [g]; rw [hammingDist, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [e]; simp only [phi_apply_block, revCompSeq_apply,
      show (⟨3 * i.1 + j.1, by omega⟩ : Fin 30).rev = ⟨3 * i.rev.1 + j.rev.1, by omega⟩ from
        Fin.ext (by dsimp; omega)]
  set S₀ := Finset.univ.filter (fun i : Fin 10 ↦ x i ≠ 10)
  set S₀c := Finset.univ.filter (fun i : Fin 10 ↦ ¬ x i ≠ 10)
  have hsplit : (∑ i ∈ S₀, g i) + (∑ i ∈ S₀c, g i) = ∑ i : Fin 10, g i :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ x i ≠ 10) g
  have hS : 2 * S₀.card ≤ ∑ i ∈ S₀, g i := by
    simpa [mul_comm] using Finset.sum_le_sum fun (i : Fin 10) hi ↦
      two_le_hammingDist_revComp_of_ne_ten (b := y i.rev) (Finset.mem_filter.mp hi).2
  have hSc : S₀c.card ≤ ∑ i ∈ S₀c, g i := by
    simpa using Finset.sum_le_sum (s := S₀c) (f := fun _ ↦ 1) (g := g) fun i _ ↦
      one_le_hammingDist_revCompSeq_S (mem_S_iff.mpr ⟨_, rfl⟩) (mem_S_iff.mpr ⟨_, rfl⟩)
  have hcard_sum : S₀.card + S₀c.card = 10 := by
    simpa [S₀, S₀c] using
      Finset.card_filter_add_card_filter_not (fun i ↦ x i ≠ 10) (s := Finset.univ)
  rw [hpart]; omega
private lemma witness10_phiDist_le {α : ZMod 11} (hα : IsPrimitiveRoot α 10) (a₀ : Fin 10) :
    phiDist 0 (rsBasisVec α a₀.1 0) ≤ 16 := by
  rw [← phiDistB_eq]; exact (by decide : ∀ α ∈ ([2, 6, 7, 8] : List (ZMod 11)), ∀ a₀ : Fin 10,
    phiDistB 0 (rsBasisVec α a₀.1 0) ≤ 16) α (prim_mem_list hα) a₀
private lemma count_ten_le_two {α : ZMod 11} (hα : IsPrimitiveRoot α 10) {a₀ : Fin 10}
    (ha0 : a₀.1 ≠ 0) (ha5 : a₀.1 ≠ 5) (c : ZMod 11) :
    (Finset.univ.filter (fun j : Fin 10 ↦ c * rsBasisVec α a₀.1 0 j = 10)).card ≤ 2 := by
  have hc : ∀ a₀ : Fin 10, a₀.1 ≠ 0 → a₀.1 ≠ 5 → ∀ α ∈ ([2, 6, 7, 8] : List (ZMod 11)),
      ∀ c : ZMod 11, (Finset.univ.filter (fun j : Fin 10 ↦
        c * rsBasisVec α a₀.1 0 j = 10)).card ≤ 2 := fun a₀ ↦ by fin_cases a₀ <;> decide
  exact hc a₀ ha0 ha5 α (prim_mem_list hα) c
private lemma oneVec_revComp {α : ZMod 11} (hα : IsPrimitiveRoot α 10) {a₀ δ : ℕ}
    (hδ : δ ≤ 10) (hcase : a₀ = 0 ∨ (a₀ = 1 ∧ δ ≤ 9)) :
    SatisfiesRevCompConstraint (phi '' (rsCode11 α a₀ δ : Set (Fin 10 → ZMod 11))) := by
  apply phi_code_revCompConstraint
  have hone : (fun _ : Fin 10 ↦ (1 : ZMod 11)) ∈ rsCode11 α a₀ δ := by
    rw [show (fun _ : Fin 10 ↦ (1 : ZMod 11)) = rsBasisVec α a₀ a₀ from funext fun j ↦ by
      simp [rsBasisVec, show (9 * a₀ + a₀) * (j : ℕ) = 10 * (a₀ * (j : ℕ)) by ring]]
    exact rsBasisVec_mem hα a₀ hδ (by omega)
  rw [phiMinDist_def]
  exact le_trans (Nat.sInf_le ⟨0, Submodule.zero_mem _, _, hone,
    (fun h ↦ one_ne_zero (congrFun h 0).symm), rfl⟩)
    (phiDistB_eq _ _ ▸ (by decide : phiDistB 0 (fun _ : Fin 10 ↦ (1 : ZMod 11)) ≤ 10))

/-- **Repaired Theorem 5**: for any primitive element `α : ZMod 11`, any `a : ℕ`, and `2 ≤ δ ≤ 10`,
`phi '' rsCode11 α a δ` is a `(30, 11^(11 - δ), d_H ≥ δ)` DNA code satisfying the reverse-complement
constraint and avoiding secondary-structure stems of length greater than `2`. -/
theorem theorem5_repaired {α : ZMod 11} (hα : IsPrimitiveRoot α 10) {a δ : ℕ}
    (hδ1 : 2 ≤ δ) (hδ2 : δ ≤ 10) :
    Nat.card (phi '' (rsCode11 α a δ : Set (Fin 10 → ZMod 11))) = 11 ^ (11 - δ) ∧
      δ ≤ Set.hammingMinDist (phi '' (rsCode11 α a δ : Set (Fin 10 → ZMod 11))) ∧
      SatisfiesRevCompConstraint (phi '' (rsCode11 α a δ : Set (Fin 10 → ZMod 11))) ∧
      ∀ y ∈ phi '' (rsCode11 α a δ : Set (Fin 10 → ZMod 11)), ∀ m, 2 < m →
        ¬ HasSecondaryStructureStem y m := by
  have hparams := phi_code_parameters (rsCode11 α a δ : Set (Fin 10 → ZMod 11))
  refine ⟨by rw [hparams.1, natCard_rsCode11 hα a hδ1 hδ2], ?_, ?_, hparams.2.2⟩
  · rw [hparams.2.1, phiMinDist_def]
    refine le_csInf ⟨_, 0, Submodule.zero_mem _, rsBasisVec α a 0,
      rsBasisVec_mem hα a hδ2 (by omega), (rsBasisVec_zero_ne_zero α a).symm, rfl⟩ ?_
    rintro d ⟨x, hx, y, hy, hxy, rfl⟩
    exact (hammingMinDist_rsCode11 hα a hδ1 hδ2 ▸ Set.hammingMinDist_le hx hy hxy).trans
      (hammingDist_le_phiDist x y)
  · rw [rsCode11_mod_ten hα a δ]
    let a₀ : Fin 10 := ⟨a % 10, Nat.mod_lt a (by decide)⟩
    change SatisfiesRevCompConstraint (phi '' (rsCode11 α a₀.1 δ : Set (Fin 10 → ZMod 11)))
    rcases lt_trichotomy δ 9 with hδ8 | rfl | hδ10
    · apply phi_code_revCompConstraint
      have hsub : rsCode11 α a₀.1 8 ≤ rsCode11 α a₀.1 δ := by
        rw [rsCode11_def, rsCode11_def, rsGenPoly_def, rsGenPoly_def]
        exact cyclicCodeOfGenPoly_antitone
          (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Ico_subset_Ico_right (by omega)))
      obtain ⟨w_ne, hw_dist⟩ := witness8Vec_valid hα a₀
      have hw8 : witness8Vec α a₀ ∈ rsCode11 α a₀.1 8 := by
        dsimp [witness8Vec]; refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
          exact Submodule.smul_mem _ _ (rsBasisVec_mem hα a₀.1 (by decide) (by decide))
      rw [phiMinDist_def]
      exact le_trans (Nat.sInf_le ⟨0, Submodule.zero_mem _, _, hsub hw8, w_ne.symm, rfl⟩) hw_dist
    · by_cases ha01 : a₀.1 < 2
      · exact oneVec_revComp hα (by decide) (by omega)
      · rw [satisfiesRevCompConstraint_iff]; rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        rw [(phi_code_parameters _).2.1]
        have hsum0 : ∑ j : Fin 10, x j = 0 := by
          rw [SetLike.mem_coe, mem_rsCode11_iff_sum_eq_zero hα (δ := 9) (by decide)] at hx
          simpa [hα.pow_eq_one] using hx 10 (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp (fun h : x = fun _ ↦ (10 : ZMod 11) ↦ by
          rw [h] at hsum0; exact absurd hsum0 (by decide))
        exact le_trans (witness9_minDist_le hα a₀) (revComp_dist_ge_of_nonTen (k := 1)
          (Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩))
    · obtain rfl : δ = 10 := by omega
      by_cases ha0 : a₀.1 = 0
      · exact oneVec_revComp hα (by decide) (Or.inl ha0)
      · by_cases ha5 : a₀.1 = 5
        · rw [ha5]; apply phi_code_revCompConstraint
          have hw_dist : phiDist 0 ((2 : ZMod 11) • rsBasisVec α 5 0) ≤ 10 := by
            rw [← phiDistB_eq]; exact (by decide : ∀ α ∈ ([2, 6, 7, 8] : List (ZMod 11)),
              phiDistB 0 ((2 : ZMod 11) • rsBasisVec α 5 0) ≤ 10) α (prim_mem_list hα)
          rw [phiMinDist_def]
          exact le_trans (Nat.sInf_le ⟨0, Submodule.zero_mem _, _,
            Submodule.smul_mem _ _ (rsBasisVec_mem hα 5 (by decide) (by decide)),
            fun h ↦ absurd (by simpa [rsBasisVec] using congrFun h.symm 0) (by decide), rfl⟩)
            hw_dist
        · rw [satisfiesRevCompConstraint_iff]; rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
          rw [(phi_code_parameters _).2.1]
          have hmin16 : phiMinDist (rsCode11 α a₀.1 10 : Set (Fin 10 → ZMod 11)) ≤ 16 := by
            rw [phiMinDist_def]
            exact le_trans (Nat.sInf_le ⟨0, Submodule.zero_mem _, rsBasisVec α a₀.1 0,
              rsBasisVec_mem hα a₀.1 (by decide) (by decide),
              (rsBasisVec_zero_ne_zero α a₀.1).symm, rfl⟩) (witness10_phiDist_le hα a₀)
          rw [rsCode11_eq_grsCode hα a₀.1 (by decide) (by decide)] at hx
          obtain ⟨f, _, hsum⟩ := grsCode_mem_sum hα a₀.1 (by decide) hx
          have hten_le : (Finset.univ.filter (fun j : Fin 10 ↦ x j = 10)).card ≤ 2 := by
            simpa only [fun j ↦ (by simpa using congrFun hsum j :
              x j = f.coeff 0 * rsBasisVec α a₀.1 0 j)] using
              count_ten_le_two hα ha0 ha5 (f.coeff 0)
          have hcard_sum :=
            Finset.card_filter_add_card_filter_not (fun j : Fin 10 ↦ x j = 10) (s := Finset.univ)
          rw [Finset.card_univ, Fintype.card_fin] at hcard_sum
          exact le_trans hmin16 (revComp_dist_ge_of_nonTen (k := 6) (by simp only [ne_eq]; omega))

private lemma hammingMinDist_phi_rsCode11_exact {δ : ℕ} (w : Fin 10 → ZMod 11)
    (h : 2 ≤ δ ∧ δ ≤ 10 ∧ w ≠ 0 ∧ phiDistB 0 w = δ ∧
      ∀ i ∈ Finset.Ico 1 δ, ∑ j : Fin 10, w j * ((2 : ZMod 11) ^ i) ^ (j : ℕ) = 0) :
    Set.hammingMinDist (phi '' (rsCode11 2 0 δ : Set (Fin 10 → ZMod 11))) = δ := by
  have hlb := (theorem5_repaired isPrimitiveRoot_two_ten (a := 0) h.1 h.2.1).2.1
  have hw_mem : w ∈ rsCode11 2 0 δ := by
    rw [mem_rsCode11_iff_sum_eq_zero isPrimitiveRoot_two_ten (by omega)]; simpa using h.2.2.2.2
  refine le_antisymm ?_ hlb
  rw [(phi_code_parameters _).2.1, phiMinDist_def]
  exact le_trans (Nat.sInf_le ⟨0, Submodule.zero_mem _, w, hw_mem, h.2.2.1.symm, rfl⟩)
    (by rw [← h.2.2.2.1, phiDistB_eq])

/-- Exact minimum Hamming distance of `phi(RS(2, 0, 2))` is `2`. -/
theorem hammingMinDist_phi_rsCode11_two :
    Set.hammingMinDist (phi '' (rsCode11 2 0 2 : Set (Fin 10 → ZMod 11))) = 2 :=
  hammingMinDist_phi_rsCode11_exact ![4, 9, 0, 0, 0, 0, 0, 0, 0, 0] (by decide)

/-- Exact minimum Hamming distance of `phi(RS(2, 0, 3))` is `3`. -/
theorem hammingMinDist_phi_rsCode11_three :
    Set.hammingMinDist (phi '' (rsCode11 2 0 3 : Set (Fin 10 → ZMod 11))) = 3 :=
  hammingMinDist_phi_rsCode11_exact ![4, 1, 0, 0, 1, 0, 0, 0, 0, 0] (by decide)

/-- Exact minimum Hamming distance of `phi(RS(2, 0, 4))` is `4`. -/
theorem hammingMinDist_phi_rsCode11_four :
    Set.hammingMinDist (phi '' (rsCode11 2 0 4 : Set (Fin 10 → ZMod 11))) = 4 :=
  hammingMinDist_phi_rsCode11_exact ![2, 1, 8, 1, 0, 0, 0, 0, 0, 0] (by decide)

/-- Exact minimum Hamming distance of `phi(RS(2, 0, 5))` is `5`. -/
theorem hammingMinDist_phi_rsCode11_five :
    Set.hammingMinDist (phi '' (rsCode11 2 0 5 : Set (Fin 10 → ZMod 11))) = 5 :=
  hammingMinDist_phi_rsCode11_exact ![2, 2, 2, 0, 1, 0, 0, 2, 0, 0] (by decide)

/-- Exact minimum Hamming distance of `phi(RS(2, 0, 6))` is `6`. -/
theorem hammingMinDist_phi_rsCode11_six :
    Set.hammingMinDist (phi '' (rsCode11 2 0 6 : Set (Fin 10 → ZMod 11))) = 6 :=
  hammingMinDist_phi_rsCode11_exact ![1, 9, 2, 8, 4, 1, 0, 0, 0, 0] (by decide)

/-- Exact minimum Hamming distance of `phi(RS(2, 0, 10))` is `10`. -/
theorem hammingMinDist_phi_rsCode11_ten :
    Set.hammingMinDist (phi '' (rsCode11 2 0 10 : Set (Fin 10 → ZMod 11))) = 10 :=
  hammingMinDist_phi_rsCode11_exact ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide)

end Theorem5

/-! ### Lemma 9 refutation, 8-word subcode, Section 5 witness, and rate bounds -/

section Lemma9AndRates

private lemma not_mem_rsCode11_three_of_unique_root_ten {α : ZMod 11}
    (hα : IsPrimitiveRoot α 10) (a : ℕ) {v : Fin 10 → ZMod 11}
    (honly : ∀ x : ZMod 11, x ≠ 0 → (∑ j : Fin 10, v j * x ^ (j : ℕ)) = 0 → x = 10) :
    v ∉ rsCode11 α a 3 := fun hv ↦ by
  rw [mem_rsCode11_iff_sum_eq_zero hα (by decide)] at hv
  have hne (k : ℕ) : α ^ k ≠ 0 := pow_ne_zero _ (hα.ne_zero (by decide))
  have h1 := honly _ (hne _) (hv (a + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
  have h2 := honly _ (hne _) (hv (a + 2) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
  have hα1 : α = 1 := mul_left_cancel₀ (hne _) (by rw [← pow_succ, mul_one]; exact h2.trans h1.symm)
  exact hα.pow_ne_one_of_pos_of_lt (l := 1) (by decide) (by decide) (by simpa using hα1)

/-- Lemma 9's printed vector `0020010001` does not belong to `rsCode11 α a 3` for any primitive
element `α : ZMod 11` and any `a : ℕ` (its only nonzero root in `ZMod 11` is `10`). -/
theorem lemma9_witness_not_in_rsCode11 {α : ZMod 11} (hα : IsPrimitiveRoot α 10) (a : ℕ) :
    (![0, 0, 2, 0, 0, 1, 0, 0, 0, 1] : Fin 10 → ZMod 11) ∉ rsCode11 α a 3 :=
  not_mem_rsCode11_three_of_unique_root_ten hα a (by decide)

/-- Section 5's vector `0010060006` does not belong to `rsCode11 α a 3` for any primitive element
`α : ZMod 11` and any `a : ℕ` (its only nonzero root in `ZMod 11` is `10`). -/
theorem discussion_witness_not_in_rsCode11 {α : ZMod 11} (hα : IsPrimitiveRoot α 10) (a : ℕ) :
    (![0, 0, 1, 0, 0, 6, 0, 0, 0, 6] : Fin 10 → ZMod 11) ∉ rsCode11 α a 3 :=
  not_mem_rsCode11_three_of_unique_root_ten hα a (by decide)

private lemma variant_eq_on_runs {N : ℕ}
    {f : ∀ {M : ℕ}, (Fin M → Nucleotide) → Fin M → Nucleotide}
    (hf : IsHomopolymerDeletionVariant (@f)) (y : Fin N → Nucleotide)
    (hruns : ∀ k : Fin N, maxRunLenAt y k.1 ≤ 3 ∨
      (5 ≤ maxRunLenAt y k.1 ∧ runStart y k.1 % 4 = 0)) : f y = homopolymerDelete y := by
  rw [isHomopolymerDeletionVariant_iff] at hf; obtain ⟨thresh, isGlobal, hthresh, hf_eq⟩ := hf
  ext k; rw [hf_eq y k, homopolymerDelete_apply]
  rcases hruns k with hs | ⟨hl, hd⟩
  · simp [show ¬ (thresh ≤ maxRunLenAt y k.1) by omega, show ¬ (4 ≤ maxRunLenAt y k.1) by omega]
  · have hmod : (k.1 - runStart y k.1 + 1) % 4 = (k.1 + 1) % 4 := by
      have := (runStart_spec y k.2).1; omega
    cases isGlobal <;>
      simp [show thresh ≤ maxRunLenAt y k.1 by omega, show 4 ≤ maxRunLenAt y k.1 by omega, hmod]
private lemma const_phi_no_run_four {n : ℕ} {c : ZMod 11} (hc0 : c ≠ 0) (hc7 : c ≠ 7) :
    ∀ k : Fin (3 * n), maxRunLenAt (phi (fun _ : Fin n ↦ c)) k.1 ≤ 3 := fun k ↦ by
  have htriple : ∀ z : ZMod 11, z ≠ 0 → z ≠ 7 → ∀ r : Fin 3,
      ¬ (phi0 z r = phi0 z ⟨(r.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ ∧
        phi0 z ⟨(r.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩ =
          phi0 z ⟨(r.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩) := by decide
  by_contra hlt; have hge : 4 ≤ maxRunLenAt (phi (fun _ : Fin n ↦ c)) k.1 := by omega
  rw [maxRunLenAt_def] at hge; set s := runStart (phi (fun _ : Fin n ↦ c)) k.1
  have := (runStart_spec (phi (fun _ : Fin n ↦ c)) k.2).1
  have := (runEnd_spec (phi (fun _ : Fin n ↦ c)) k.2).2.1
  have hc' (t : ℕ) (ht : t < 3) : phi0 c ⟨(s % 3 + t) % 3, Nat.mod_lt _ (by decide)⟩ =
      phi (fun _ : Fin n ↦ c) k := by
    obtain ⟨_, heq⟩ := eq_of_mem_run (phi fun _ : Fin n ↦ c) k.2 (m := s + t) (by omega) (by omega)
    rw [phi_apply_fin] at heq; rwa [show (⟨(s % 3 + t) % 3, _⟩ : Fin 3) =
      ⟨(s + t) % 3, _⟩ from Fin.ext (by dsimp; omega)]
  exact htriple c hc0 hc7 ⟨s % 3, Nat.mod_lt _ (by decide)⟩
    ⟨((congrArg (phi0 c) (Fin.ext (by dsimp; omega))).trans (hc' 0 (by omega))).trans
      (hc' 1 (by omega)).symm, (hc' 1 (by omega)).trans (hc' 2 (by omega)).symm⟩
private lemma variant_const_phi_eq {n : ℕ}
    {f : ∀ {M : ℕ}, (Fin M → Nucleotide) → Fin M → Nucleotide}
    (hf : IsHomopolymerDeletionVariant (@f)) {c : ZMod 11} (hc0 : c ≠ 0) (hc7 : c ≠ 7) :
    f (phi (fun _ : Fin n ↦ c)) = phi (fun _ : Fin n ↦ c) := by
  have hle := const_phi_no_run_four (n := n) hc0 hc7
  rw [variant_eq_on_runs hf _ fun k ↦ Or.inl (hle k)]; ext k; rw [homopolymerDelete_apply]
  simp [show ¬ (4 ≤ maxRunLenAt (phi fun _ : Fin n ↦ c) k.1) by have := hle k; omega]
private lemma variant_phi_const_nuc {n : ℕ} (hn : 2 ≤ n)
    {f : ∀ {M : ℕ}, (Fin M → Nucleotide) → Fin M → Nucleotide}
    (hf : IsHomopolymerDeletionVariant (@f)) {c : ZMod 11} {nuc : Nucleotide}
    (hc : ∀ j : Fin 3, phi0 c j = nuc) :
    ∀ k : Fin (3 * n), f (phi (fun _ : Fin n ↦ c)) k =
      if (k.1 + 1) % 4 = 0 then .T else nuc := by
  let y := phi (fun _ : Fin n ↦ c)
  have hy (m) (hm : m < 3 * n) : y ⟨m, hm⟩ = nuc := by
    dsimp [y]; rw [phi_apply_fin]; exact hc ⟨m % 3, Nat.mod_lt _ (by decide)⟩
  have hruns (k : Fin (3 * n)) := run_bounds_eq y (Nat.zero_le _) k.2 le_rfl
    (fun m hm _ _ ↦ (hy m hm).trans (hy k.1 k.2).symm) (Or.inl rfl) (Or.inl rfl)
  rw [variant_eq_on_runs hf y fun k ↦ Or.inr ⟨by rw [(hruns k).2.2]; omega, by rw [(hruns k).1]⟩]
  intro k; rw [homopolymerDelete_apply, (hruns k).2.2, hy k.1 k.2]; simp [show 4 ≤ 3 * n by omega]
private lemma variant_lt_three_eq {N : ℕ}
    {f : ∀ {M : ℕ}, (Fin M → Nucleotide) → Fin M → Nucleotide}
    (hf : IsHomopolymerDeletionVariant (@f)) (y : Fin N → Nucleotide)
    {k : Fin N} (hk : k.1 < 3) : f y k = y k := by
  rw [isHomopolymerDeletionVariant_iff] at hf
  obtain ⟨thresh, isGlobal, _, hf_eq⟩ := hf
  rw [hf_eq y k]
  have hs := (runStart_spec y k.2).1
  cases isGlobal
  · have hmod : (k.1 - runStart y k.1 + 1) % 4 ≠ 0 := by omega
    simp [hmod]
  · have hmod : (k.1 + 1) % 4 ≠ 0 := by omega
    simp [hmod]

private def runStartB (u : Fin 30 → Nucleotide) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if h : k + 1 < 30 then
      if u ⟨k, by omega⟩ = u ⟨k + 1, h⟩ then runStartB u k else k + 1
    else k + 1

private lemma runStartB_spec (u : Fin 30 → Nucleotide) :
    ∀ k (hk : k < 30), runStartB u k ≤ k ∧
      (∀ m (hm : m < 30), runStartB u k ≤ m → m ≤ k → u ⟨m, hm⟩ = u ⟨k, hk⟩) ∧
      (runStartB u k = 0 ∨
        ∃ ha : runStartB u k - 1 < 30, u ⟨runStartB u k - 1, ha⟩ ≠ u ⟨k, hk⟩)
  | 0, _ => ⟨le_rfl, fun m _ _ h2 ↦ by
      have : m = 0 := by omega
      subst this; rfl, Or.inl rfl⟩
  | k + 1, hk => by
    obtain ⟨hs1, hs2, hs3⟩ := runStartB_spec u k (by omega)
    rw [runStartB]
    split_ifs with heq
    · refine ⟨by omega, fun m hm h1 _ ↦ ?_, ?_⟩
      · by_cases hmk : m ≤ k
        · exact (hs2 m hm h1 hmk).trans heq
        · have : m = k + 1 := by omega
          subst this; rfl
      · rcases hs3 with h0 | ⟨ha, hne⟩
        · exact Or.inl h0
        · exact Or.inr ⟨ha, fun h ↦ hne (h.trans heq.symm)⟩
    · refine ⟨le_rfl, fun m _ h1 _ ↦ ?_, Or.inr ⟨by omega, heq⟩⟩
      have : m = k + 1 := by omega
      subst this; rfl

private def runEndFromB (u : Fin 30 → Nucleotide) (c : Nucleotide) : ℕ → ℕ
  | 0 => 30
  | n + 1 =>
    if h : 30 - (n + 1) < 30 then
      if u ⟨30 - (n + 1), h⟩ = c then runEndFromB u c n else 30 - (n + 1)
    else 30

private lemma runEndFromB_spec (u : Fin 30 → Nucleotide) (c : Nucleotide) :
    ∀ n (_hn : n ≤ 30), 30 - n ≤ runEndFromB u c n ∧ runEndFromB u c n ≤ 30 ∧
      (∀ m (hm : m < 30), 30 - n ≤ m → m < runEndFromB u c n → u ⟨m, hm⟩ = c) ∧
      (runEndFromB u c n = 30 ∨ ∃ hb : runEndFromB u c n < 30, u ⟨runEndFromB u c n, hb⟩ ≠ c)
  | 0, _ => ⟨le_rfl, le_rfl, fun _ _ h1 h2 ↦ by omega, Or.inl rfl⟩
  | n + 1, hn => by
    obtain ⟨he1, he2, he3, he4⟩ := runEndFromB_spec u c n (by omega)
    have hlt : 30 - (n + 1) < 30 := by omega
    rw [runEndFromB]
    split_ifs with heq
    · refine ⟨by omega, he2, fun m hm h1 h2 ↦ ?_, he4⟩
      by_cases hma : m = 30 - (n + 1)
      · subst hma; exact heq
      · exact he3 m hm (by omega) h2
    · exact ⟨le_rfl, by omega, fun _ _ h1 h2 ↦ by omega, Or.inr ⟨hlt, heq⟩⟩

private def runEndB (u : Fin 30 → Nucleotide) (k : ℕ) : ℕ :=
  if h : k < 30 then runEndFromB u (u ⟨k, h⟩) (29 - k) else 30

private lemma runStart_runEnd_eqB (u : Fin 30 → Nucleotide) (k : Fin 30) :
    runStart u k.1 = runStartB u k.1 ∧ runEnd u k.1 = runEndB u k.1 ∧
      maxRunLenAt u k.1 = runEndB u k.1 - runStartB u k.1 := by
  obtain ⟨hs1, hs2, hs3⟩ := runStartB_spec u k.1 k.2
  obtain ⟨he1, he2, he3, he4⟩ := runEndFromB_spec u (u k) (29 - k.1) (by omega)
  have he_eq : runEndB u k.1 = runEndFromB u (u k) (29 - k.1) := by
    rw [runEndB]; split_ifs with hk' <;> [rfl; exact absurd k.2 hk']
  rw [he_eq]
  refine run_bounds_eq u hs1 (by omega) he2 ?_ hs3 he4
  intro m hm h1 h2
  by_cases hmk : m ≤ k.1
  · exact hs2 m hm h1 hmk
  · exact he3 m hm (by omega) h2

private def phiB (w : Fin 10 → ZMod 11) (k : Fin 30) : Nucleotide :=
  phi0 (w ⟨k.1 / 3, by omega⟩) ⟨k.1 % 3, Nat.mod_lt _ (by decide)⟩

private lemma phiB_eq (w : Fin 10 → ZMod 11) : phiB w = (phi w : Fin 30 → Nucleotide) :=
  funext fun k ↦ (phi_apply_fin w k).symm

private def runsOkB (u : Fin 30 → Nucleotide) : Bool :=
  (List.finRange 30).all fun k ↦
    let L := runEndB u k.1 - runStartB u k.1
    L ≤ 3 || (5 ≤ L && runStartB u k.1 % 4 == 0)

private lemma runsOkB_spec {u : Fin 30 → Nucleotide} (h : runsOkB u = true) (k : Fin 30) :
    maxRunLenAt u k.1 ≤ 3 ∨ (5 ≤ maxRunLenAt u k.1 ∧ runStart u k.1 % 4 = 0) := by
  have hk := List.all_eq_true.mp h k (List.mem_finRange k)
  obtain ⟨hs, _, hm⟩ := runStart_runEnd_eqB u k
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
  rw [hm, hs]; exact hk

private def homopolymerDeleteB (u : Fin 30 → Nucleotide) (k : Fin 30) : Nucleotide :=
  if 4 ≤ runEndB u k.1 - runStartB u k.1 ∧ (k.1 + 1) % 4 = 0 then .T else u k

private lemma homopolymerDelete_eqB (u : Fin 30 → Nucleotide) :
    homopolymerDelete u = homopolymerDeleteB u := by
  ext k; rw [homopolymerDelete_apply, homopolymerDeleteB, (runStart_runEnd_eqB u k).2.2]

private def isInRS3B (α : ZMod 11) (a₀ : Fin 10) (w : Fin 10 → ZMod 11) : Bool :=
  (∑ j : Fin 10, w j * (α ^ (a₀.1 + 1)) ^ (j : ℕ) == 0) &&
    (∑ j : Fin 10, w j * (α ^ (a₀.1 + 2)) ^ (j : ℕ) == 0)

private lemma mem_rsCode11_of_isInRS3B {α : ZMod 11} (hα : IsPrimitiveRoot α 10) (a₀ : Fin 10)
    {w : Fin 10 → ZMod 11} (hw : isInRS3B α a₀ w = true) : w ∈ rsCode11 α a₀.1 3 := by
  rw [mem_rsCode11_iff_sum_eq_zero hα (by decide)]
  simp only [isInRS3B, Bool.and_eq_true, beq_iff_eq] at hw
  intro i hi; rw [Finset.mem_Ico] at hi
  rcases (by omega : i = a₀.1 + 1 ∨ i = a₀.1 + 2) with rfl | rfl
  · exact hw.1
  · exact hw.2

private def lemma9Pool : List (Fin 10 → ZMod 11) :=
  [ ![0, 1, 9, 0, 0, 0, 0, 0, 0, 1],
    ![0, 8, 0, 0, 5, 8, 0, 0, 0, 0],
    ![0, 10, 9, 0, 0, 0, 0, 0, 0, 10],
    ![10, 8, 9, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 9, 0, 0, 0, 9, 0, 0, 0],
    ![9, 8, 2, 0, 0, 0, 0, 0, 0, 0],
    ![2, 8, 9, 0, 0, 0, 0, 0, 0, 0],
    ![2, 8, 0, 0, 0, 0, 0, 0, 0, 1],
    ![1, 8, 2, 0, 0, 0, 0, 0, 0, 0],
    ![9, 4, 0, 0, 0, 8, 0, 0, 0, 0],
    ![4, 8, 0, 0, 0, 8, 0, 0, 0, 0],
    ![4, 8, 0, 0, 0, 0, 0, 0, 0, 9],
    ![8, 4, 9, 0, 0, 0, 0, 0, 0, 0],
    ![2, 4, 0, 0, 0, 8, 0, 0, 0, 0],
    ![0, 8, 9, 0, 0, 0, 0, 3, 0, 0],
    ![0, 8, 9, 1, 0, 0, 0, 0, 0, 0],
    ![0, 8, 2, 1, 0, 0, 0, 0, 0, 0] ]

private lemma lemma9Pool_good :
    lemma9Pool.all (fun w ↦ runsOkB (phiB w) &&
      decide (1 ≤ hammingDist (homopolymerDeleteB (phiB 0)) (homopolymerDeleteB (phiB w)) ∧
        hammingDist (homopolymerDeleteB (phiB 0)) (homopolymerDeleteB (phiB w)) ≤ 2)) = true := by
  decide

private lemma lemma9Pool_covers :
    ∀ α ∈ ([2, 6, 7, 8] : List (ZMod 11)), ∀ a₀ : Fin 10,
      lemma9Pool.any (fun w ↦ isInRS3B α a₀ w) = true := by
  decide

private lemma const_mem_rsCode11_three (c : ZMod 11) : (fun _ : Fin 10 ↦ c) ∈ rsCode11 2 0 3 := by
  rw [show (fun _ : Fin 10 ↦ c) = c • rsBasisVec 2 0 0 from funext fun j ↦ by simp [rsBasisVec]]
  exact Submodule.smul_mem _ _ (rsBasisVec_mem isPrimitiveRoot_two_ten 0 (by decide) (by decide))

/-- Refutation of Lemma 9 for the full code `f(phi(RS(α, a, 3)))` for every primitive element
`α : ZMod 11`, every offset `a : ℕ`, and all four variants `IsHomopolymerDeletionVariant`:
its cardinality is not `8` (`≥ 11`), and its minimum Hamming distance is strictly less than `3`
(`d_H ≤ 2` via `0` and an explicit witness per `(α, a mod 10)`). -/
theorem lemma9_refuted_full_code
    {α : ZMod 11} (hα : IsPrimitiveRoot α 10) (a : ℕ)
    {f : ∀ {N : ℕ}, (Fin N → Nucleotide) → Fin N → Nucleotide}
    (hf : IsHomopolymerDeletionVariant (@f)) :
    Nat.card (f '' (phi '' (rsCode11 α a 3 : Set (Fin 10 → ZMod 11)))) ≠ 8 ∧
      Set.hammingMinDist (f '' (phi '' (rsCode11 α a 3 : Set (Fin 10 → ZMod 11)))) < 3 := by
  let C := f '' (phi '' (rsCode11 α a 3 : Set (Fin 10 → ZMod 11)))
  change Nat.card C ≠ 8 ∧ Set.hammingMinDist C < 3
  constructor
  · let emb : ZMod 11 → C := fun c ↦
      ⟨f (phi (c • rsBasisVec α a 0)), ⟨phi (c • rsBasisVec α a 0),
        ⟨_, Submodule.smul_mem _ c (rsBasisVec_mem hα a (by decide) (r := 0) (by decide)), rfl⟩,
        rfl⟩⟩
    have hinj : Function.Injective emb := fun c₁ c₂ heq ↦ by
      have hval := congrArg Subtype.val heq
      apply phi0_injective; ext j
      have hj3 : j.1 < 3 := j.2
      have hj := congrFun hval ⟨j.1, by omega⟩
      dsimp [emb] at hj
      have h1 := variant_lt_three_eq hf (phi (c₁ • rsBasisVec α a 0))
        (k := (⟨j.1, by omega⟩ : Fin (3 * 10))) hj3
      have h2 := variant_lt_three_eq hf (phi (c₂ • rsBasisVec α a 0))
        (k := (⟨j.1, by omega⟩ : Fin (3 * 10))) hj3
      rw [h1, h2] at hj
      have hblk (c : ZMod 11) :
          phi (c • rsBasisVec α a 0) ⟨j.1, by omega⟩ = phi0 c j := by
        have hidx : (⟨j.1, by omega⟩ : Fin 30) = ⟨3 * (0 : Fin 10).1 + j.1, by omega⟩ :=
          Fin.ext (by simp)
        rw [hidx, phi_apply_block]
        simp [rsBasisVec]
      rwa [hblk c₁, hblk c₂] at hj
    have h11 : 11 ≤ Nat.card C := by
      simpa [Nat.card_zmod] using Nat.card_le_card_of_injective emb hinj
    omega
  · let a₀ : Fin 10 := ⟨a % 10, Nat.mod_lt a (by decide)⟩
    have hC_eq : C = f '' (phi '' (rsCode11 α a₀.1 3 : Set (Fin 10 → ZMod 11))) := by
      simp [C, a₀, rsCode11_mod_ten hα a 3]
    obtain ⟨w, hw_mem, hw_in⟩ := List.any_eq_true.mp (lemma9Pool_covers α (prim_mem_list hα) a₀)
    have hgood := List.all_eq_true.mp lemma9Pool_good w hw_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hgood
    have h0_runs : runsOkB (phiB 0) = true := by decide
    have hphi0 : phi (0 : Fin 10 → ZMod 11) = phiB 0 := (phiB_eq 0).symm
    have hphiw : phi w = phiB w := (phiB_eq w).symm
    have hy0_eq : f (phi (0 : Fin 10 → ZMod 11)) = homopolymerDeleteB (phiB 0) := by
      rw [hphi0, variant_eq_on_runs hf _ (runsOkB_spec h0_runs), homopolymerDelete_eqB]
    have hyw_eq : f (phi w) = homopolymerDeleteB (phiB w) := by
      rw [hphiw, variant_eq_on_runs hf _ (runsOkB_spec hgood.1), homopolymerDelete_eqB]
    have hne : f (phi (0 : Fin 10 → ZMod 11)) ≠ f (phi w) := by
      rw [hy0_eq, hyw_eq]; exact hammingDist_pos.mp (by omega)
    have hle : Set.hammingMinDist C ≤ 2 := by
      rw [hC_eq]
      refine le_trans (Set.hammingMinDist_le ⟨phi 0, ⟨0, Submodule.zero_mem _, rfl⟩, rfl⟩
        ⟨phi w, ⟨w, mem_rsCode11_of_isInRS3B hα a₀ hw_in, rfl⟩, rfl⟩ hne) ?_
      rw [hy0_eq, hyw_eq]; exact hgood.2.2
    omega

private def word8 (i : Fin 8) (k : Fin 30) : Nucleotide :=
  if i.1 = 0 then (if (k.1 + 1) % 4 = 0 then .T else .C)
  else if i.1 = 7 then (if (k.1 + 1) % 4 = 0 then .T else .A)
  else phi0 (i.1 : ZMod 11) ⟨k.1 % 3, Nat.mod_lt _ (by decide)⟩

/-- Literal `8`-word subcode curiosity: `homopolymerDelete '' (phi '' RS(2, 0, 3))` contains an
`8`-element subcode of minimum Hamming distance at least `3` (from multiples `0..7` of `1_10`). -/
theorem lemma9_exists_eight_word_subcode :
    ∃ D ⊆ homopolymerDelete '' (phi '' (rsCode11 2 0 3 : Set (Fin 10 → ZMod 11))),
      Nat.card D = 8 ∧ 3 ≤ Set.hammingMinDist D := by
  have hword8_eq (i : Fin 8) :
      word8 i = homopolymerDelete (phi (fun _ : Fin 10 ↦ (i.1 : ZMod 11))) := by
    ext k
    rcases (by omega : i.1 = 0 ∨ i.1 = 7 ∨ (i.1 ≠ 0 ∧ i.1 ≠ 7)) with hi0 | hi7 | ⟨h0, h7⟩
    · rw [show (i.1 : ZMod 11) = 0 from by rw [hi0]; rfl, variant_phi_const_nuc (n := 10)
        (by decide) homopolymerDelete_isVariant (nuc := .C) (by decide) k]; simp [word8, hi0]
    · rw [show (i.1 : ZMod 11) = 7 from by rw [hi7]; rfl, variant_phi_const_nuc (n := 10)
        (by decide) homopolymerDelete_isVariant (nuc := .A) (by decide) k]; simp [word8, hi7]
    · have hz : (i.1 : ZMod 11) ≠ 0 ∧ (i.1 : ZMod 11) ≠ 7 := by
        fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h7 | decide
      rw [variant_const_phi_eq homopolymerDelete_isVariant hz.1 hz.2, phi_apply_fin]
      simp [word8, h0, h7]
  have hword8_inj : Function.Injective word8 := fun i j heq ↦ by
    by_contra hij; obtain ⟨k, hk⟩ := (by decide : ∀ a b : Fin 8, a ≠ b →
      ∃ k : Fin 30, word8 a k ≠ word8 b k) i j hij; exact hk (congrFun heq k)
  refine ⟨Set.range word8, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩; rw [hword8_eq i]; exact ⟨_, ⟨_, const_mem_rsCode11_three _, rfl⟩, rfl⟩
  · rw [Nat.card_congr (Equiv.ofInjective word8 hword8_inj).symm,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [Set.le_hammingMinDist_iff (C := Set.range word8)
      ⟨word8 0, ⟨0, rfl⟩, word8 1, ⟨1, rfl⟩, hword8_inj.ne (by decide)⟩]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact (by decide : ∀ i j : Fin 8, i ≠ j → 3 ≤ hammingDist (word8 i) (word8 j)) i j
      fun h ↦ hij (congrArg word8 h)

/-- Code rate multiplier `(log_4 11) / 3`: lies strictly in `(0.5765, 0.5766)`. -/
theorem dna_rate_multiplier_bounds :
    (0.5765 : ℝ) < (Real.log 11 / Real.log 4) / 3 ∧
      (Real.log 11 / Real.log 4) / 3 < 0.5766 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 211 * Real.log 2 < 61 * Real.log 11 := by
    simpa [Real.log_pow] using Real.log_lt_log (by positivity)
      (by norm_num : ((2 : ℝ) ^ (211 : ℕ)) < ((11 : ℝ) ^ (61 : ℕ)))
  have h2 : 37 * Real.log 11 < 128 * Real.log 2 := by
    simpa [Real.log_pow] using Real.log_lt_log (by positivity)
      (by norm_num : ((11 : ℝ) ^ (37 : ℕ)) < ((2 : ℝ) ^ (128 : ℕ)))
  rw [show (Real.log 11 / Real.log 4) / 3 = Real.log 11 / (6 * Real.log 2) by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num; ring]
  exact ⟨(lt_div_iff₀ (by positivity)).mpr (by linarith),
    (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

/-- Intended `(30, 11^8, 3)` RS DNA code rate `log_4(11^8) / 30`: lies strictly in
`(0.4612, 0.4613)` (matching `0.46125` / `0.461258` in Section 5 and Table 1). -/
theorem rs_intended_rate_bounds :
    (0.4612 : ℝ) < (Real.log ((11 ^ 8 : ℕ) : ℝ) / Real.log 4) / 30 ∧
      (Real.log ((11 ^ 8 : ℕ) : ℝ) / Real.log 4) / 30 < 0.4613 := by
  rw [show (Real.log ((11 ^ 8 : ℕ) : ℝ) / Real.log 4) / 30 =
      (4 / 5 : ℝ) * ((Real.log 11 / Real.log 4) / 3) by
    rw [Nat.cast_pow, Real.log_pow]; norm_num; ring]
  obtain ⟨hlo, hhi⟩ := dna_rate_multiplier_bounds; exact ⟨by linarith, by linarith⟩

end Lemma9AndRates

end Papers.arxiv_2211_16096
