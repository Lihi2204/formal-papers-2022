module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Resch, Chen Yuan, Yihan Zhang,
   "Zero-Rate Thresholds and New Capacity Bounds for List-Decoding and List-Recovery",
   arXiv:2210.07754, https://arxiv.org/abs/2210.07754, DOI:
   https://doi.org/10.1109/tit.2024.3430842. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringRate
public import Papers.arxiv_2210_07754.Defs
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Algebra.BigOperators.Field

/-!
# Rates, Capacities, Zero-Rate Thresholds, Empirical Types, and List-Recovery Entropy

Formalizes code rates, asymptotic list-decoding and list-recovery capacities, zero-rate thresholds,
empirical joint/marginal/column types, and the normalized list-recovery entropy $H_{q, \ell}$
(under standard Lean axioms) for `arXiv:2210.07754`.

## Main declarations

* **Code rate, capacities, and zero-rate thresholds**:
  `codeRate`, `maxListDecRate`, `listDecCapacity`, `listDecZeroRateThreshold`,
  `maxListRecRate`, `listRecCapacity`, `listRecZeroRateThreshold`,
  `listRecCapacity_one_eq_listDecCapacity`,
  `listRecZeroRateThreshold_one_eq_listDecZeroRateThreshold`,
  `listRecCapacity_eq_zero_of_one_le`, `listRecCapacity_eq_zero_of_le_ell`.
* **Standard simplex, empirical joint/marginal/column types, and weight identities**:
  `stdSimplexSet`, `mem_stdSimplexSet_iff`, `empiricalJointDist`, `empiricalDist`,
  `colEmpiricalDist`, `empiricalJointDist_mem_stdSimplexSet`, `empiricalDist_mem_stdSimplexSet`,
  `colEmpiricalDist_mem_stdSimplexSet`, `sum_empiricalJointDist_eq_empiricalDist`,
  `empiricalJointDist_comp_perm`, `hammingWtDistinguished_div_eq_one_sub_empiricalDist`,
  `listRecWt_div_eq_sum_empiricalDist`, `avg_listRecWt_eq_avg_colWeight`.
* **Normalized list-recovery entropy $H_{q, \ell}$**:
  `listRecEntropyBase`, `listRecEntropyBase_eq_logb`, `listRecEntropyBase_threshold`,
  `listRecEntropyBase_one_list`, `strictMonoOn_listRecEntropyBase`,
  `strictAntiOn_listRecEntropyBase`, `listRecEntropyBase_le_one`, `listRecEntropyBase_nonneg`,
  `strictConcaveOn_listRecEntropyBase`.

## Source correspondence

* `list-dec-qary-and-list-rec.tex`:
  * Section 1 (line 67, $H_{q, \ell}$): `listRecEntropyBase`, `listRecEntropyBase_eq_logb`,
    `listRecEntropyBase_one_list`.
  * `\label{def:cap}`: `codeRate`, `maxListDecRate`, `listDecCapacity`,
    `listDecZeroRateThreshold`.
  * `\label{def:cap-lr}`: `maxListRecRate`, `listRecCapacity`, `listRecZeroRateThreshold`.
* `sec-list-dec-qary-ub.tex`:
  * `\label{def:type}` and lines 213–238, 256–259: `empiricalJointDist`, `empiricalDist`,
    `colEmpiricalDist`, `avg_listRecWt_eq_avg_colWeight`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_07754

open Filter Finset Function Real Set TauCeti

/-! ### 1. Code Rate, Capacities, and Zero-Rate Thresholds -/

section Capacities

/-- Rate $R(\mathcal{C}) = \frac{1}{n} \log_q |\mathcal{C}|$ of a $q$-ary block code. -/
noncomputable def codeRate {n : ℕ} (q : ℕ) (C : Finset (Fin n → Fin q)) : ℝ :=
  Real.logb q C.card / n

/-- Definitional expansion of `codeRate`. -/
theorem codeRate_def {n : ℕ} (q : ℕ) (C : Finset (Fin n → Fin q)) :
    codeRate q C = Real.logb q C.card / n := by rfl

@[simp]
theorem codeRate_empty {n : ℕ} (q : ℕ) :
    codeRate q (∅ : Finset (Fin n → Fin q)) = 0 := by simp [codeRate_def]

@[simp]
theorem codeRate_singleton {n : ℕ} (q : ℕ) (x : Fin n → Fin q) :
    codeRate q ({x} : Finset (Fin n → Fin q)) = 0 := by simp [codeRate_def]

@[simp]
theorem codeRate_zero_length (q : ℕ) (C : Finset (Fin 0 → Fin q)) :
    codeRate q C = 0 := by simp [codeRate_def]

/-- Every nonempty $q$-ary code (`2 ≤ q`) has nonnegative rate. -/
theorem codeRate_nonneg {n q : ℕ} {C : Finset (Fin n → Fin q)} (hq : 2 ≤ q) (hC : C.Nonempty) :
    0 ≤ codeRate q C := by
  rw [codeRate_def]
  exact div_nonneg (Real.logb_nonneg (by exact_mod_cast (by omega : 1 < q))
    (by exact_mod_cast hC.card_pos)) (Nat.cast_nonneg n)

/-- Every $q$-ary code (`2 ≤ q`, `1 ≤ n`) has rate at most `1`. -/
theorem codeRate_le_one {n q : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) (C : Finset (Fin n → Fin q)) :
    codeRate q C ≤ 1 := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp
  · rw [codeRate_def, div_le_one (by exact_mod_cast hn)]
    have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
    have hcard : C.card ≤ q ^ n := by simpa [Fintype.card_pi, Fintype.card_fin] using C.card_le_univ
    have hlog := Real.logb_le_logb_of_le hq1 (by exact_mod_cast hC.card_pos)
      (by exact_mod_cast hcard : (C.card : ℝ) ≤ (q : ℝ) ^ n)
    rwa [Real.logb_pow, Real.logb_self_eq_one hq1, mul_one] at hlog

/-- Maximum rate among nonempty `(p, L)_q`-list-decodable codes in `Fin n → Fin q`. -/
noncomputable def maxListDecRate (q L n : ℕ) (p : ℝ) : ℝ :=
  sSup (codeRate q '' {C : Finset (Fin n → Fin q) | C.Nonempty ∧ IsListDecodable p L C})

/-- Definitional expansion of `maxListDecRate`. -/
theorem maxListDecRate_def (q L n : ℕ) (p : ℝ) :
    maxListDecRate q L n p =
      sSup (codeRate q '' {C : Finset (Fin n → Fin q) | C.Nonempty ∧ IsListDecodable p L C}) := by
  rfl

/-- Asymptotic `(p, L)_q`-list-decoding capacity
$C_{(p, L)_q} = \limsup_{n \to \infty} \max_{\mathcal{C}_n} R(\mathcal{C}_n)$. -/
noncomputable def listDecCapacity (q L : ℕ) (p : ℝ) : ℝ :=
  Filter.limsup (fun n ↦ maxListDecRate q L n p) Filter.atTop

/-- Definitional expansion of `listDecCapacity`. -/
theorem listDecCapacity_def (q L : ℕ) (p : ℝ) :
    listDecCapacity q L p = Filter.limsup (fun n ↦ maxListDecRate q L n p) Filter.atTop := by rfl

/-- Zero-rate threshold $p_*(q, L) = \sup\{p \ge 0 : C_{(p, L)_q} > 0\}$ for `(p, L)_q`-list
decoding. -/
noncomputable def listDecZeroRateThreshold (q L : ℕ) : ℝ :=
  sSup {p : ℝ | 0 ≤ p ∧ 0 < listDecCapacity q L p}

/-- Definitional expansion of `listDecZeroRateThreshold`. -/
theorem listDecZeroRateThreshold_def (q L : ℕ) :
    listDecZeroRateThreshold q L = sSup {p : ℝ | 0 ≤ p ∧ 0 < listDecCapacity q L p} := by rfl

/-- Maximum rate among nonempty `(p, ℓ, L)_q`-list-recoverable codes in `Fin n → Fin q`. -/
noncomputable def maxListRecRate (q ℓ L n : ℕ) (p : ℝ) : ℝ :=
  sSup (codeRate q '' {C : Finset (Fin n → Fin q) | C.Nonempty ∧ IsListRecoverable p ℓ L C})

/-- Definitional expansion of `maxListRecRate`. -/
theorem maxListRecRate_def (q ℓ L n : ℕ) (p : ℝ) :
    maxListRecRate q ℓ L n p =
      sSup (codeRate q '' {C : Finset (Fin n → Fin q) | C.Nonempty ∧ IsListRecoverable p ℓ L C}) :=
  by rfl

/-- Asymptotic `(p, ℓ, L)_q`-list-recovery capacity
$C_{(p, \ell, L)_q} = \limsup_{n \to \infty} \max_{\mathcal{C}_n} R(\mathcal{C}_n)$. -/
noncomputable def listRecCapacity (q ℓ L : ℕ) (p : ℝ) : ℝ :=
  Filter.limsup (fun n ↦ maxListRecRate q ℓ L n p) Filter.atTop

/-- Definitional expansion of `listRecCapacity`. -/
theorem listRecCapacity_def (q ℓ L : ℕ) (p : ℝ) :
    listRecCapacity q ℓ L p = Filter.limsup (fun n ↦ maxListRecRate q ℓ L n p) Filter.atTop := by
  rfl

/-- Zero-rate threshold $p_*(q, \ell, L) = \sup\{p \ge 0 : C_{(p, \ell, L)_q} > 0\}$ for
`(p, ℓ, L)_q`-list-recovery. -/
noncomputable def listRecZeroRateThreshold (q ℓ L : ℕ) : ℝ :=
  sSup {p : ℝ | 0 ≤ p ∧ 0 < listRecCapacity q ℓ L p}

/-- Definitional expansion of `listRecZeroRateThreshold`. -/
theorem listRecZeroRateThreshold_def (q ℓ L : ℕ) :
    listRecZeroRateThreshold q ℓ L = sSup {p : ℝ | 0 ≤ p ∧ 0 < listRecCapacity q ℓ L p} := by rfl

@[simp]
theorem maxListRecRate_one_eq_maxListDecRate (q L n : ℕ) (p : ℝ) :
    maxListRecRate q 1 L n p = maxListDecRate q L n p := by
  rw [maxListRecRate_def, maxListDecRate_def]
  simp_rw [isListRecoverable_one_iff_isListDecodable]

/-- At input list size `ℓ = 1`, list-recovery capacity coincides with list-decoding capacity. -/
@[simp]
theorem listRecCapacity_one_eq_listDecCapacity (q L : ℕ) (p : ℝ) :
    listRecCapacity q 1 L p = listDecCapacity q L p := by
  simp [listRecCapacity_def, listDecCapacity_def]

/-- At input list size `ℓ = 1`, the list-recovery zero-rate threshold coincides with the
list-decoding zero-rate threshold. -/
@[simp]
theorem listRecZeroRateThreshold_one_eq_listDecZeroRateThreshold (q L : ℕ) :
    listRecZeroRateThreshold q 1 L = listDecZeroRateThreshold q L := by
  simp [listRecZeroRateThreshold_def, listDecZeroRateThreshold_def]

/-- Nonemptiness of the `(p, ℓ, L)_q`-list-recoverable code family (`1 ≤ q`, `2 ≤ L`). -/
theorem nonempty_setOf_isListRecoverable {n q L : ℕ} (hq : 1 ≤ q) (hL : 2 ≤ L) (ℓ : ℕ) (p : ℝ) :
    {C : Finset (Fin n → Fin q) | C.Nonempty ∧ IsListRecoverable p ℓ L C}.Nonempty :=
  ⟨{fun _ ↦ ⟨0, hq⟩}, Finset.singleton_nonempty _,
    isListRecoverable_of_card_lt (by simp; omega)⟩

/-- Boundedness above of rates of `(p, ℓ, L)_q`-list-recoverable codes in `Fin n → Fin q`. -/
theorem bddAbove_codeRate_isListRecoverable (q ℓ L n : ℕ) (p : ℝ) :
    BddAbove
      (codeRate q '' {C : Finset (Fin n → Fin q) | C.Nonempty ∧ IsListRecoverable p ℓ L C}) :=
  (Set.toFinite _).bddAbove

/-- Every nonempty `(p, ℓ, L)_q`-list-recoverable code `C` has rate at most
`maxListRecRate q ℓ L n p`. -/
theorem le_maxListRecRate {n q ℓ L : ℕ} {p : ℝ} {C : Finset (Fin n → Fin q)}
    (hC : C.Nonempty) (hrec : IsListRecoverable p ℓ L C) :
    codeRate q C ≤ maxListRecRate q ℓ L n p := by
  rw [maxListRecRate_def]
  exact le_csSup (bddAbove_codeRate_isListRecoverable q ℓ L n p) ⟨C, ⟨hC, hrec⟩, rfl⟩

/-- Every nonempty `(p, L)_q`-list-decodable code `C` has rate at most `maxListDecRate q L n p`. -/
theorem le_maxListDecRate {n q L : ℕ} {p : ℝ} {C : Finset (Fin n → Fin q)}
    (hC : C.Nonempty) (hdec : IsListDecodable p L C) :
    codeRate q C ≤ maxListDecRate q L n p := by
  rw [← maxListRecRate_one_eq_maxListDecRate]
  exact le_maxListRecRate hC (isListRecoverable_one_iff_isListDecodable.mpr hdec)

/-- Upper-bound characterization of `maxListRecRate q ℓ L n p` for `1 ≤ q` and `2 ≤ L`. -/
theorem maxListRecRate_le_iff {n q ℓ L : ℕ} {p R : ℝ} (hq : 1 ≤ q) (hL : 2 ≤ L) :
    maxListRecRate q ℓ L n p ≤ R ↔
      ∀ C : Finset (Fin n → Fin q), C.Nonempty → IsListRecoverable p ℓ L C → codeRate q C ≤ R := by
  rw [maxListRecRate_def, csSup_le_iff (bddAbove_codeRate_isListRecoverable q ℓ L n p)
    ((nonempty_setOf_isListRecoverable hq hL ℓ p).image (codeRate q))]
  simp only [Set.mem_image, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  exact ⟨fun h C hC hrec ↦ h (codeRate q C) C hC hrec rfl,
    fun h _ C hC hrec hCb ↦ hCb ▸ h C hC hrec⟩

/-- Upper-bound characterization of `maxListDecRate q L n p` for `1 ≤ q` and `2 ≤ L`. -/
theorem maxListDecRate_le_iff {n q L : ℕ} {p R : ℝ} (hq : 1 ≤ q) (hL : 2 ≤ L) :
    maxListDecRate q L n p ≤ R ↔
      ∀ C : Finset (Fin n → Fin q), C.Nonempty → IsListDecodable p L C → codeRate q C ≤ R := by
  rw [← maxListRecRate_one_eq_maxListDecRate, maxListRecRate_le_iff hq hL]
  simp_rw [isListRecoverable_one_iff_isListDecodable]

/-- For `1 ≤ q` and `2 ≤ L`, `maxListRecRate q ℓ L n p` is nonnegative. -/
theorem maxListRecRate_nonneg {q L : ℕ} (hq : 1 ≤ q) (hL : 2 ≤ L) (ℓ n : ℕ) (p : ℝ) :
    0 ≤ maxListRecRate q ℓ L n p := by
  let c₀ : Fin n → Fin q := fun _ ↦ ⟨0, hq⟩
  simpa using le_maxListRecRate (C := {c₀}) (Finset.singleton_nonempty c₀)
    (isListRecoverable_of_card_lt (p := p) (ℓ := ℓ) (L := L) (by simp; omega))

/-- For `2 ≤ q` and `1 ≤ n`, `maxListRecRate q ℓ L n p ≤ 1`. -/
theorem maxListRecRate_le_one {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) (ℓ L : ℕ) (p : ℝ) :
    maxListRecRate q ℓ L n p ≤ 1 := by
  rw [maxListRecRate_def]
  set S := codeRate q '' {C : Finset (Fin n → Fin q) | C.Nonempty ∧ IsListRecoverable p ℓ L C}
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · refine csSup_le hS ?_; rintro _ ⟨C, -, rfl⟩; exact codeRate_le_one hq hn C

/-- Antitonicity of `maxListRecRate` in the error radius `p` (`1 ≤ q`, `2 ≤ L`). -/
theorem maxListRecRate_anti {q ℓ L n : ℕ} (hq : 1 ≤ q) (hL : 2 ≤ L) {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) :
    maxListRecRate q ℓ L n p₂ ≤ maxListRecRate q ℓ L n p₁ :=
  (maxListRecRate_le_iff hq hL).mpr fun _ hC hrec ↦ le_maxListRecRate hC (hrec.anti hp)

/-- Upper-bound helper for `listRecCapacity`: if `maxListRecRate q ℓ L n p ≤ R` eventually as
`n → ∞`, then `listRecCapacity q ℓ L p ≤ R`. -/
theorem listRecCapacity_le_of_eventually_le {q ℓ L : ℕ} {p R : ℝ} (hq : 1 ≤ q) (hL : 2 ≤ L)
    (h : ∀ᶠ n in Filter.atTop, maxListRecRate q ℓ L n p ≤ R) :
    listRecCapacity q ℓ L p ≤ R := by
  rw [listRecCapacity_def]
  refine Filter.limsup_le_of_le ⟨0, fun a ha ↦ ?_⟩ h
  rw [Filter.eventually_map] at ha
  obtain ⟨n, hn⟩ := ha.exists
  exact (maxListRecRate_nonneg hq hL ℓ n p).trans hn

/-- Upper-bound helper for `listDecCapacity`. -/
theorem listDecCapacity_le_of_eventually_le {q L : ℕ} {p R : ℝ} (hq : 1 ≤ q) (hL : 2 ≤ L)
    (h : ∀ᶠ n in Filter.atTop, maxListDecRate q L n p ≤ R) :
    listDecCapacity q L p ≤ R := by
  rw [← listRecCapacity_one_eq_listDecCapacity]
  exact listRecCapacity_le_of_eventually_le hq hL (by simpa using h)

/-- Lower-bound helper for `listRecCapacity`: if `R ≤ maxListRecRate q ℓ L n p` eventually as
`n → ∞` (`2 ≤ q`), then `R ≤ listRecCapacity q ℓ L p`. -/
theorem le_listRecCapacity_of_eventually_le {q ℓ L : ℕ} {p R : ℝ} (hq : 2 ≤ q)
    (h : ∀ᶠ n in Filter.atTop, R ≤ maxListRecRate q ℓ L n p) :
    R ≤ listRecCapacity q ℓ L p := by
  rw [listRecCapacity_def]
  have hbdd : Filter.atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ maxListRecRate q ℓ L n p) := by
    refine ⟨1, ?_⟩; rw [Filter.eventually_map]
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact maxListRecRate_le_one hq hn ℓ L p
  refine Filter.le_limsup_of_le hbdd fun b hb ↦ ?_
  obtain ⟨n, hnR, hnb⟩ := (h.and hb).exists
  exact hnR.trans hnb

/-- Lower-bound helper for `listDecCapacity`. -/
theorem le_listDecCapacity_of_eventually_le {q L : ℕ} {p R : ℝ} (hq : 2 ≤ q)
    (h : ∀ᶠ n in Filter.atTop, R ≤ maxListDecRate q L n p) :
    R ≤ listDecCapacity q L p := by
  rw [← listRecCapacity_one_eq_listDecCapacity]
  exact le_listRecCapacity_of_eventually_le hq (by simpa using h)

/-- For `2 ≤ q` and `2 ≤ L`, `listRecCapacity q ℓ L p` is nonnegative. -/
theorem listRecCapacity_nonneg {q L : ℕ} (hq : 2 ≤ q) (hL : 2 ≤ L) (ℓ : ℕ) (p : ℝ) :
    0 ≤ listRecCapacity q ℓ L p :=
  le_listRecCapacity_of_eventually_le hq
    (Filter.Eventually.of_forall fun n ↦ maxListRecRate_nonneg (by omega) hL ℓ n p)

/-- For `2 ≤ q` and `2 ≤ L`, `listRecCapacity q ℓ L p` is at most `1`. -/
theorem listRecCapacity_le_one {q L : ℕ} (hq : 2 ≤ q) (hL : 2 ≤ L) (ℓ : ℕ) (p : ℝ) :
    listRecCapacity q ℓ L p ≤ 1 := by
  refine listRecCapacity_le_of_eventually_le (by omega) hL ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact maxListRecRate_le_one hq hn ℓ L p

/-- Antitonicity of `listRecCapacity` in the error radius `p` (`2 ≤ q`, `2 ≤ L`). -/
theorem listRecCapacity_anti {q ℓ L : ℕ} (hq : 2 ≤ q) (hL : 2 ≤ L) {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) :
    listRecCapacity q ℓ L p₂ ≤ listRecCapacity q ℓ L p₁ := by
  rw [listRecCapacity_def, listRecCapacity_def]
  have hbdd : Filter.atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ maxListRecRate q ℓ L n p₁) := by
    refine ⟨1, ?_⟩; rw [Filter.eventually_map]
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact maxListRecRate_le_one hq hn ℓ L p₁
  have hcobdd : Filter.atTop.IsCoboundedUnder (· ≤ ·) (fun n ↦ maxListRecRate q ℓ L n p₂) := by
    refine ⟨0, fun a ha ↦ ?_⟩; rw [Filter.eventually_map] at ha
    obtain ⟨n, hn⟩ := ha.exists
    exact (maxListRecRate_nonneg (by omega) hL ℓ n p₂).trans hn
  exact Filter.limsup_le_limsup
    (Filter.Eventually.of_forall fun n ↦ maxListRecRate_anti (by omega) hL hp) hcobdd hbdd

/-- If every `(p, ℓ, L)_q`-list-recoverable code has cardinality bounded by a blocklength-free
constant `M`, then `listRecCapacity q ℓ L p = 0`. -/
theorem listRecCapacity_eq_zero_of_card_le {q ℓ L : ℕ} {p : ℝ} (hq : 2 ≤ q) (hL : 2 ≤ L)
    {M : ℕ} (hM : ∀ n : ℕ, ∀ C : Finset (Fin n → Fin q), IsListRecoverable p ℓ L C → C.card ≤ M) :
    listRecCapacity q ℓ L p = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (listRecCapacity_nonneg hq hL ℓ p)
  rw [zero_add]
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  let B : ℝ := max 0 (Real.logb q (max M 1 : ℝ))
  obtain ⟨N, hN⟩ := exists_nat_gt (B / ε)
  refine listRecCapacity_le_of_eventually_le (by omega) hL ?_
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
  rw [maxListRecRate_le_iff (by omega) hL]
  intro C hC hrec
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [codeRate_def, div_le_iff₀ hn_pos]
  have hcard : C.card ≤ max M 1 := (hM n C hrec).trans (le_max_left M 1)
  have hlog : Real.logb q C.card ≤ B :=
    (Real.logb_le_logb_of_le hq1 (by exact_mod_cast hC.card_pos) (by exact_mod_cast hcard)).trans
      (le_max_right 0 _)
  have hBN : B < ε * (n : ℝ) := by
    have hN_le : (N : ℝ) ≤ n := by exact_mod_cast (le_of_max_le_left hn)
    calc B = (B / ε) * ε := by field_simp [hε.ne']
      _ < (N : ℝ) * ε := mul_lt_mul_of_pos_right hN hε
      _ ≤ (n : ℝ) * ε := mul_le_mul_of_nonneg_right hN_le hε.le
      _ = ε * (n : ℝ) := mul_comm _ _
  exact hlog.trans hBN.le

/-- When `1 ≤ p` (`2 ≤ q`, `2 ≤ L`, `ℓ ≤ q`), `listRecCapacity q ℓ L p = 0`. -/
theorem listRecCapacity_eq_zero_of_one_le {q ℓ L : ℕ} {p : ℝ}
    (hq : 2 ≤ q) (hL : 2 ≤ L) (hℓ : ℓ ≤ q) (hp : 1 ≤ p) :
    listRecCapacity q ℓ L p = 0 :=
  listRecCapacity_eq_zero_of_card_le hq hL fun _ _ hrec ↦ (hrec.card_lt_of_one_le hℓ hp).le

/-- When `0 ≤ p`, `2 ≤ L ≤ ℓ`, and `ℓ ≤ q` (`2 ≤ q`), `listRecCapacity q ℓ L p = 0`. -/
theorem listRecCapacity_eq_zero_of_le_ell {q ℓ L : ℕ} {p : ℝ}
    (hq : 2 ≤ q) (hL : 2 ≤ L) (hLℓ : L ≤ ℓ) (hℓq : ℓ ≤ q) (hp : 0 ≤ p) :
    listRecCapacity q ℓ L p = 0 :=
  listRecCapacity_eq_zero_of_card_le hq hL fun _ _ hrec ↦ (hrec.card_lt_of_le_ell hp hLℓ hℓq).le

/-- The set `{p ≥ 0 : 0 < listRecCapacity q ℓ L p}` is bounded above by `1` (`2 ≤ q`, `2 ≤ L`,
`ℓ ≤ q`). -/
theorem bddAbove_pos_listRecCapacity {q ℓ L : ℕ} (hq : 2 ≤ q) (hL : 2 ≤ L) (hℓ : ℓ ≤ q) :
    BddAbove {p : ℝ | 0 ≤ p ∧ 0 < listRecCapacity q ℓ L p} := by
  refine ⟨1, fun p hp ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have h0 := listRecCapacity_eq_zero_of_one_le hq hL hℓ hgt.le
  exact hp.2.ne' h0

end Capacities

/-! ### 2. Standard Simplex and Empirical Joint/Marginal/Column Types -/

section EmpiricalTypes

/-- Standard probability simplex over a finite type `α`, realized as the range of weight vectors of
`Convexity.StdSimplex ℝ α`. -/
def stdSimplexSet (α : Type*) : Set (α → ℝ) :=
  Set.range fun s : Convexity.StdSimplex ℝ α ↦ (s.weights : α → ℝ)

/-- Definitional expansion of `stdSimplexSet`. -/
theorem stdSimplexSet_def (α : Type*) :
    stdSimplexSet α = Set.range fun s : Convexity.StdSimplex ℝ α ↦ (s.weights : α → ℝ) := by rfl

/-- Coordinatewise characterization of `stdSimplexSet α` for finite `α`. -/
@[simp, grind =]
theorem mem_stdSimplexSet_iff {α : Type*} [Fintype α] {P : α → ℝ} :
    P ∈ stdSimplexSet α ↔ (∀ a, 0 ≤ P a) ∧ ∑ a : α, P a = 1 :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff

/-- Joint empirical distribution (type) $\tau_{x_1, \dots, x_m}(a) = \frac{1}{n}
|\{i \in [n] : \forall j \in [m],\, x_{j, i} = a_j\}|$ of an `m`-tuple of length-`n` words over
`α`. -/
noncomputable def empiricalJointDist {n m : ℕ} {α : Type*} [DecidableEq α]
    (xs : Fin m → Fin n → α) : (Fin m → α) → ℝ :=
  fun a ↦ ((Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin m, xs j i = a j).card : ℝ) / n

/-- Definitional expansion of `empiricalJointDist`. -/
theorem empiricalJointDist_def {n m : ℕ} {α : Type*} [DecidableEq α]
    (xs : Fin m → Fin n → α) :
    empiricalJointDist xs =
      fun a ↦ ((Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin m, xs j i = a j).card : ℝ) / n := by
  rfl

@[simp, grind =]
theorem empiricalJointDist_apply {n m : ℕ} {α : Type*} [DecidableEq α]
    (xs : Fin m → Fin n → α) (a : Fin m → α) :
    empiricalJointDist xs a =
      ((Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin m, xs j i = a j).card : ℝ) / n := by rfl

/-- Pointwise nonnegativity of `empiricalJointDist`. -/
theorem empiricalJointDist_nonneg {n m : ℕ} {α : Type*} [DecidableEq α]
    (xs : Fin m → Fin n → α) (a : Fin m → α) : 0 ≤ empiricalJointDist xs a := by
  rw [empiricalJointDist_apply]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Permutation equivariance of `empiricalJointDist` under tuple index permutations. -/
theorem empiricalJointDist_comp_perm {n m : ℕ} {α : Type*} [DecidableEq α]
    (xs : Fin m → Fin n → α) (σ : Equiv.Perm (Fin m)) (a : Fin m → α) :
    empiricalJointDist (xs ∘ σ) a = empiricalJointDist xs (a ∘ σ.symm) := by
  simp only [empiricalJointDist_apply, Function.comp_apply]
  congr 1; exact congrArg Nat.cast (congrArg Finset.card (by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h j ↦ by simpa using h (σ.symm j), fun h j ↦ by simpa using h (σ j)⟩))

/-- Marginal empirical distribution (type) $\tau_x(a) = \frac{1}{n} |\{i \in [n] : x_i = a\}|$ of
a single length-`n` word `x : Fin n → α`. -/
noncomputable def empiricalDist {n : ℕ} {α : Type*} [DecidableEq α]
    (x : Fin n → α) : α → ℝ :=
  fun a ↦ ((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) / n

/-- Definitional expansion of `empiricalDist`. -/
theorem empiricalDist_def {n : ℕ} {α : Type*} [DecidableEq α] (x : Fin n → α) :
    empiricalDist x =
      fun a ↦ ((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) / n := by rfl

@[simp, grind =]
theorem empiricalDist_apply {n : ℕ} {α : Type*} [DecidableEq α]
    (x : Fin n → α) (a : α) :
    empiricalDist x a = ((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) / n := by rfl

/-- Pointwise nonnegativity of `empiricalDist`. -/
theorem empiricalDist_nonneg {n : ℕ} {α : Type*} [DecidableEq α] (x : Fin n → α) (a : α) :
    0 ≤ empiricalDist x a := by
  rw [empiricalDist_apply]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Empirical distribution $P_k(a) = \frac{1}{M} |\{r \in [M] : x_{r, k} = a\}|$ of the `k`-th
column of an `M`-tuple of words `xs : Fin M → Fin n → α`. -/
noncomputable def colEmpiricalDist {M n : ℕ} {α : Type*} [DecidableEq α]
    (xs : Fin M → Fin n → α) (k : Fin n) : α → ℝ :=
  empiricalDist (fun r : Fin M ↦ xs r k)

/-- Definitional expansion of `colEmpiricalDist`. -/
theorem colEmpiricalDist_def {M n : ℕ} {α : Type*} [DecidableEq α]
    (xs : Fin M → Fin n → α) (k : Fin n) :
    colEmpiricalDist xs k = empiricalDist (fun r : Fin M ↦ xs r k) := by rfl

@[simp]
theorem colEmpiricalDist_apply {M n : ℕ} {α : Type*} [DecidableEq α]
    (xs : Fin M → Fin n → α) (k : Fin n) (a : α) :
    colEmpiricalDist xs k a =
      ((Finset.univ.filter fun r : Fin M ↦ xs r k = a).card : ℝ) / M := by rfl

/-- For `1 ≤ n` and finite `α`, the entries of `empiricalJointDist xs` sum to `1`. -/
theorem sum_empiricalJointDist {n m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hn : 1 ≤ n) (xs : Fin m → Fin n → α) :
    ∑ a : Fin m → α, empiricalJointDist xs a = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp_rw [empiricalJointDist_apply, ← Finset.sum_div, ← funext_iff]
  have hsum : (∑ a : Fin m → α,
      (Finset.univ.filter fun i : Fin n ↦ (fun j ↦ xs j i) = a).card) = n := by
    have hf := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin m → α)))
      (f := fun i : Fin n ↦ fun j : Fin m ↦ xs j i) (fun _ _ ↦ Finset.mem_univ _)
    simpa [Fintype.card_fin] using hf.symm
  rw [← Nat.cast_sum, hsum, div_self hn0]

/-- For `1 ≤ n` and finite `α`, `empiricalJointDist xs ∈ stdSimplexSet (Fin m → α)`. -/
theorem empiricalJointDist_mem_stdSimplexSet {n m : ℕ} {α : Type*} [Finite α] [DecidableEq α]
    (hn : 1 ≤ n) (xs : Fin m → Fin n → α) :
    empiricalJointDist xs ∈ stdSimplexSet (Fin m → α) := by
  cases nonempty_fintype α
  exact mem_stdSimplexSet_iff.mpr
    ⟨fun a ↦ empiricalJointDist_nonneg xs a, sum_empiricalJointDist hn xs⟩

/-- For `1 ≤ n` and finite `α`, the entries of `empiricalDist x` sum to `1`. -/
theorem sum_empiricalDist {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hn : 1 ≤ n) (x : Fin n → α) :
    ∑ a : α, empiricalDist x a = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp_rw [empiricalDist_apply, ← Finset.sum_div]
  have hsum : (∑ a : α, (Finset.univ.filter fun i : Fin n ↦ x i = a).card) = n := by
    have hf := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset α))
      (f := x) (fun _ _ ↦ Finset.mem_univ _)
    simpa [Fintype.card_fin] using hf.symm
  rw [← Nat.cast_sum, hsum, div_self hn0]

/-- For `1 ≤ n` and finite `α`, `empiricalDist x ∈ stdSimplexSet α`. -/
theorem empiricalDist_mem_stdSimplexSet {n : ℕ} {α : Type*} [Finite α] [DecidableEq α]
    (hn : 1 ≤ n) (x : Fin n → α) :
    empiricalDist x ∈ stdSimplexSet α := by
  cases nonempty_fintype α
  exact mem_stdSimplexSet_iff.mpr ⟨fun a ↦ empiricalDist_nonneg x a, sum_empiricalDist hn x⟩

/-- For `1 ≤ M` and finite `α`, `colEmpiricalDist xs k ∈ stdSimplexSet α`. -/
theorem colEmpiricalDist_mem_stdSimplexSet {M n : ℕ} {α : Type*} [Finite α] [DecidableEq α]
    (hM : 1 ≤ M) (xs : Fin M → Fin n → α) (k : Fin n) :
    colEmpiricalDist xs k ∈ stdSimplexSet α :=
  empiricalDist_mem_stdSimplexSet hM (fun r ↦ xs r k)

/-- Marginalizing `empiricalJointDist xs` onto subtuple `ι : Fin k → Fin m` yields the joint type
of `xs ∘ ι`. -/
theorem sum_empiricalJointDist_comp {n m k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (xs : Fin m → Fin n → α) (ι : Fin k → Fin m) (b : Fin k → α) :
    (∑ a : Fin m → α, if a ∘ ι = b then empiricalJointDist xs a else 0) =
      empiricalJointDist (xs ∘ ι) b := by
  rcases eq_zero_or_pos n with rfl | hn0'
  · simp [empiricalJointDist_apply]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  apply mul_right_cancel₀ hn0
  rw [Finset.sum_mul, empiricalJointDist_apply, div_mul_cancel₀ _ hn0]
  have hterm : ∀ a : Fin m → α,
      (if a ∘ ι = b then empiricalJointDist xs a else 0) * (n : ℝ) =
        ((if a ∘ ι = b then
          (Finset.univ.filter fun i : Fin n ↦ (fun j ↦ xs j i) = a).card else 0 : ℕ) : ℝ) := by
    intro a; split_ifs
    · simp_rw [empiricalJointDist_apply, div_mul_cancel₀ _ hn0, ← funext_iff]
    · simp
  simp_rw [hterm, ← Nat.cast_sum, ← Finset.sum_filter, ← funext_iff]
  congr 1
  have hf := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun i : Fin n ↦ ∀ r : Fin k, xs (ι r) i = b r)
    (t := Finset.univ.filter fun a : Fin m → α ↦ ∀ r : Fin k, a (ι r) = b r)
    (f := fun i : Fin n ↦ fun j : Fin m ↦ xs j i)
    (fun i hi ↦ by simp_all)
  have hcond_a : ∀ a : Fin m → α, (a ∘ ι = b) ↔ (∀ r : Fin k, a (ι r) = b r) := fun a ↦
    ⟨fun h r ↦ congr_fun h r, fun h ↦ funext h⟩
  have hcond_i : (Finset.univ.filter fun i : Fin n ↦ (fun j ↦ (xs ∘ ι) j i) = b) =
      Finset.univ.filter fun i : Fin n ↦ ∀ r : Fin k, xs (ι r) i = b r := by
    ext i; simp [funext_iff]
  rw [hcond_i, hf]
  simp_rw [hcond_a]
  refine Finset.sum_congr rfl fun a ha ↦ congrArg Finset.card ?_
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  exact ⟨fun h2 ↦ ⟨fun r ↦ (congr_fun h2 (ι r)).trans (ha r), h2⟩, fun ⟨_, h2⟩ ↦ h2⟩

/-- Marginalizing `empiricalJointDist xs` onto coordinate `j` yields `empiricalDist (xs j)`. -/
theorem sum_empiricalJointDist_eq_empiricalDist {n m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (xs : Fin m → Fin n → α) (j : Fin m) (b : α) :
    (∑ a : Fin m → α, if a j = b then empiricalJointDist xs a else 0) =
      empiricalDist (xs j) b := by
  have h := sum_empiricalJointDist_comp xs (fun _ : Fin 1 ↦ j) (fun _ : Fin 1 ↦ b)
  have hcond : ∀ a : Fin m → α, (a ∘ fun _ : Fin 1 ↦ j) = (fun _ : Fin 1 ↦ b) ↔ a j = b :=
    fun a ↦ ⟨fun heq ↦ congr_fun heq 0, fun heq ↦ funext fun _ ↦ heq⟩
  simp_rw [hcond] at h
  rw [h, empiricalJointDist_apply, empiricalDist_apply]
  congr 1; exact congrArg Nat.cast (congrArg Finset.card (by ext i; simp))

/-- Relative distinguished-$q$ Hamming weight equals `1 - empiricalDist x ⟨q - 1, _⟩`
(`1 ≤ n`, `1 ≤ q`). -/
theorem hammingWtDistinguished_div_eq_one_sub_empiricalDist {n q : ℕ}
    (hn : 1 ≤ n) (hq : 1 ≤ q) (x : Fin n → Fin q) :
    (hammingWtDistinguished x : ℝ) / n =
      1 - empiricalDist x ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩ := by
  let qSym : Fin q := ⟨q - 1, Nat.sub_lt hq zero_lt_one⟩
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ x i = qSym)
  have hnot : (Finset.univ.filter fun i : Fin n ↦ ¬ x i = qSym) =
      Finset.univ.filter (fun i : Fin n ↦ (x i : ℕ) + 1 ≠ q) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, qSym]
    have := (x i).isLt; omega
  rw [hnot, Finset.card_univ, Fintype.card_fin] at hpart
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [hammingWtDistinguished_def, empiricalDist_apply]
  have hreal : ((Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) + 1 ≠ q).card : ℝ) =
      (n : ℝ) - ((Finset.univ.filter fun i : Fin n ↦ x i = qSym).card : ℝ) := by
    have hcast : (((Finset.univ.filter fun i : Fin n ↦ x i = qSym).card +
        (Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) + 1 ≠ q).card : ℕ) : ℝ) = (n : ℝ) :=
      congrArg Nat.cast hpart
    push_cast at hcast; linarith
  rw [hreal, sub_div, div_self hn0]

/-- Relative list-recovery weight as the sum of `empiricalDist x` over `{a : Fin q | a < q - ℓ}`. -/
theorem listRecWt_div_eq_sum_empiricalDist {n q : ℕ} (ℓ : ℕ) (x : Fin n → Fin q) :
    (listRecWt ℓ x : ℝ) / n =
      ∑ a ∈ Finset.univ.filter (fun a : Fin q ↦ (a : ℕ) < q - ℓ), empiricalDist x a := by
  simp_rw [empiricalDist_apply, ← Finset.sum_div, ← Nat.cast_sum, listRecWt_def]
  congr 2
  rw [Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun i : Fin n ↦ (x i : ℕ) < q - ℓ)
    (t := Finset.univ.filter fun a : Fin q ↦ (a : ℕ) < q - ℓ)
    (f := x) (fun i hi ↦ by simpa using hi)]
  refine Finset.sum_congr rfl fun a ha ↦ congrArg Finset.card ?_
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.symm ▸ ha, h⟩⟩

/-- Double-counting identity for average relative list-recovery weight across an `M × n` codebook:
the average of `listRecWt ℓ (xs r) / n` over `r : Fin M` equals the average over `k : Fin n` of
the column list-recovery weight `∑_{a < q - ℓ} colEmpiricalDist xs k a`. -/
theorem avg_listRecWt_eq_avg_colWeight {M n q : ℕ} (ℓ : ℕ) (xs : Fin M → Fin n → Fin q) :
    (∑ r : Fin M, (listRecWt ℓ (xs r) : ℝ) / n) / M =
      (∑ k : Fin n,
        ∑ a ∈ Finset.univ.filter (fun a : Fin q ↦ (a : ℕ) < q - ℓ),
          colEmpiricalDist xs k a) / n := by
  have hcol (k : Fin n) :
      (∑ a ∈ Finset.univ.filter (fun a : Fin q ↦ (a : ℕ) < q - ℓ), colEmpiricalDist xs k a) =
        ((Finset.univ.filter fun r : Fin M ↦ (xs r k : ℕ) < q - ℓ).card : ℝ) / M := by
    have h := (listRecWt_div_eq_sum_empiricalDist ℓ (fun r ↦ xs r k)).symm
    rw [listRecWt_def] at h
    simpa [colEmpiricalDist_def] using h
  simp_rw [hcol, listRecWt_def, ← Finset.sum_div]
  have hcount :
      (∑ r : Fin M, ((Finset.univ.filter fun k : Fin n ↦ (xs r k : ℕ) < q - ℓ).card : ℝ)) =
        ∑ k : Fin n, ((Finset.univ.filter fun r : Fin M ↦ (xs r k : ℕ) < q - ℓ).card : ℝ) := by
    simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    exact Finset.sum_comm
  rw [hcount]; ring

end EmpiricalTypes

/-! ### 3. Normalized List-Recovery Entropy $H_{q, \ell}$ -/

section ListRecEntropy

/-- Normalized base-$q$ list-recovery entropy
$H_{q, \ell}(x) = x \log_q(q - \ell) + (1 - x)\log_q \ell + h_2(x) / \log q$. -/
noncomputable def listRecEntropyBase (q ℓ : ℕ) (x : ℝ) : ℝ :=
  x * Real.logb q ((q - ℓ : ℕ) : ℝ) + (1 - x) * Real.logb q (ℓ : ℝ) +
    Real.binEntropy x / Real.log q

/-- Definitional expansion of `listRecEntropyBase`. -/
theorem listRecEntropyBase_def (q ℓ : ℕ) (x : ℝ) :
    listRecEntropyBase q ℓ x =
      x * Real.logb q ((q - ℓ : ℕ) : ℝ) + (1 - x) * Real.logb q (ℓ : ℝ) +
        Real.binEntropy x / Real.log q := by rfl

/-- Logarithmic expansion $H_{q, \ell}(x) = x \log_q\frac{q - \ell}{x} +
(1 - x) \log_q\frac{\ell}{1 - x}$ on `(0, 1)` for `1 ≤ ℓ < q`. -/
theorem listRecEntropyBase_eq_logb {q ℓ : ℕ} {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) :
    listRecEntropyBase q ℓ x =
      x * Real.logb q (((q - ℓ : ℕ) : ℝ) / x) + (1 - x) * Real.logb q ((ℓ : ℝ) / (1 - x)) := by
  have hqℓ : (0 : ℝ) < ((q - ℓ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - ℓ)
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
  have hx1' : 0 < 1 - x := sub_pos.mpr hx1
  rw [listRecEntropyBase_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.logb_div hqℓ.ne' hx0.ne', Real.logb_div hℓ0.ne' hx1'.ne']
  simp only [Real.negMulLog_def, Real.logb]; ring

@[simp]
theorem listRecEntropyBase_zero (q ℓ : ℕ) :
    listRecEntropyBase q ℓ 0 = Real.logb q (ℓ : ℝ) := by simp [listRecEntropyBase_def]

@[simp]
theorem listRecEntropyBase_one (q ℓ : ℕ) :
    listRecEntropyBase q ℓ 1 = Real.logb q ((q - ℓ : ℕ) : ℝ) := by simp [listRecEntropyBase_def]

/-- At the critical weight $x = (q - \ell) / q$, $H_{q, \ell}((q - \ell) / q) = 1$ for `2 ≤ q`
and `1 ≤ ℓ < q`. -/
theorem listRecEntropyBase_threshold {q ℓ : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) :
    listRecEntropyBase q ℓ (((q - ℓ : ℕ) : ℝ) / q) = 1 := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hqℓ : (0 : ℝ) < ((q - ℓ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - ℓ)
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
  have hx0 : 0 < ((q - ℓ : ℕ) : ℝ) / q := div_pos hqℓ hq0
  have hx1 : ((q - ℓ : ℕ) : ℝ) / q < 1 :=
    (div_lt_one hq0).mpr (by exact_mod_cast (by omega : q - ℓ < q))
  have hsub : 1 - ((q - ℓ : ℕ) : ℝ) / q = (ℓ : ℝ) / q := by
    rw [Nat.cast_sub hℓq.le]; field_simp [hq0.ne']; ring
  have hdiv1 : ((q - ℓ : ℕ) : ℝ) / (((q - ℓ : ℕ) : ℝ) / q) = q := by field_simp [hqℓ.ne', hq0.ne']
  have hdiv2 : (ℓ : ℝ) / ((ℓ : ℝ) / q) = q := by field_simp [hℓ0.ne', hq0.ne']
  rw [listRecEntropyBase_eq_logb hx0 hx1 hℓ1 hℓq, hsub, hdiv1, hdiv2, Real.logb_self_eq_one hq1,
    ← hsub]; ring

/-- At `ℓ = 1` (`1 ≤ q`), `listRecEntropyBase q 1 x` reduces to `Real.qaryEntropyBase q x`. -/
@[simp]
theorem listRecEntropyBase_one_list {q : ℕ} (hq : 1 ≤ q) (x : ℝ) :
    listRecEntropyBase q 1 x = Real.qaryEntropyBase q x := by
  rw [listRecEntropyBase_def, Real.qaryEntropyBase_eq_logb, Nat.cast_sub hq, Nat.cast_one,
    Real.logb_one, mul_zero, add_zero, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def, Real.logb]; ring

/-- Continuity of `listRecEntropyBase q ℓ` on `ℝ`. -/
@[fun_prop]
theorem continuous_listRecEntropyBase (q ℓ : ℕ) :
    Continuous (listRecEntropyBase q ℓ) := by
  rw [funext (listRecEntropyBase_def q ℓ)]; fun_prop

/-- Derivative of `listRecEntropyBase q ℓ` away from `0` and `1`. -/
theorem hasDerivAt_listRecEntropyBase (q ℓ : ℕ) {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    HasDerivAt (listRecEntropyBase q ℓ)
      (Real.logb q ((q - ℓ : ℕ) : ℝ) - Real.logb q (ℓ : ℝ) +
        (Real.log (1 - x) - Real.log x) / Real.log q) x := by
  rw [funext (listRecEntropyBase_def q ℓ)]
  have h1 := (hasDerivAt_id x).mul_const (Real.logb q ((q - ℓ : ℕ) : ℝ))
  have h2 := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).mul_const (Real.logb q (ℓ : ℝ))
  have h3 := (Real.hasDerivAt_binEntropy hx0 hx1).div_const (Real.log q)
  have heq : 1 * Real.logb q ((q - ℓ : ℕ) : ℝ) + (0 - 1) * Real.logb q (ℓ : ℝ) +
      (Real.log (1 - x) - Real.log x) / Real.log q =
        Real.logb q ((q - ℓ : ℕ) : ℝ) - Real.logb q (ℓ : ℝ) +
          (Real.log (1 - x) - Real.log x) / Real.log q := by ring
  exact heq ▸ (h1.add h2).add h3

/-- For `2 ≤ q` and `1 ≤ ℓ < q`, `listRecEntropyBase q ℓ` is strictly increasing on
`[0, (q - ℓ) / q]`. -/
theorem strictMonoOn_listRecEntropyBase {q ℓ : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) :
    StrictMonoOn (listRecEntropyBase q ℓ) (Set.Icc 0 (((q - ℓ : ℕ) : ℝ) / q)) := by
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hq0 : (0 : ℝ) < q := by positivity
  have hqℓ : (0 : ℝ) < ((q - ℓ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - ℓ)
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
  have hsub : ((q - ℓ : ℕ) : ℝ) = (q : ℝ) - ℓ := Nat.cast_sub hℓq.le
  have hd : ∀ x ∈ interior (Set.Icc 0 (((q - ℓ : ℕ) : ℝ) / q)),
      HasDerivAt (listRecEntropyBase q ℓ)
        ((Real.log (((q - ℓ : ℕ) : ℝ) * (1 - x)) - Real.log ((ℓ : ℝ) * x)) / Real.log q) x := by
    intro x hx
    rw [interior_Icc, Set.mem_Ioo] at hx
    have hx1 : x < 1 := hx.2.trans ((div_lt_one hq0).mpr (by linarith))
    have hx1' : 0 < 1 - x := sub_pos.mpr hx1
    have heq : Real.logb q ((q - ℓ : ℕ) : ℝ) - Real.logb q (ℓ : ℝ) +
        (Real.log (1 - x) - Real.log x) / Real.log q =
        (Real.log (((q - ℓ : ℕ) : ℝ) * (1 - x)) - Real.log ((ℓ : ℝ) * x)) / Real.log q := by
      rw [Real.log_mul hqℓ.ne' hx1'.ne', Real.log_mul hℓ0.ne' hx.1.ne']; simp only [Real.logb]; ring
    exact heq ▸ hasDerivAt_listRecEntropyBase q ℓ hx.1.ne' hx1.ne
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_listRecEntropyBase q ℓ).continuousOn
    fun x hx ↦ ?_
  rw [(hd x hx).deriv]; rw [interior_Icc, Set.mem_Ioo] at hx
  have hqx : (q : ℝ) * x < ((q - ℓ : ℕ) : ℝ) := by
    have h := (lt_div_iff₀ hq0).mp hx.2; linarith
  have hlt : (ℓ : ℝ) * x < ((q - ℓ : ℕ) : ℝ) * (1 - x) := by nlinarith
  exact div_pos (sub_pos.mpr (Real.log_lt_log (mul_pos hℓ0 hx.1) hlt)) hlogq

/-- For `2 ≤ q` and `1 ≤ ℓ < q`, `listRecEntropyBase q ℓ` is strictly decreasing on
`[(q - ℓ) / q, 1]`. -/
theorem strictAntiOn_listRecEntropyBase {q ℓ : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) :
    StrictAntiOn (listRecEntropyBase q ℓ) (Set.Icc (((q - ℓ : ℕ) : ℝ) / q) 1) := by
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hq0 : (0 : ℝ) < q := by positivity
  have hqℓ : (0 : ℝ) < ((q - ℓ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - ℓ)
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
  have hsub : ((q - ℓ : ℕ) : ℝ) = (q : ℝ) - ℓ := Nat.cast_sub hℓq.le
  have hd : ∀ x ∈ interior (Set.Icc (((q - ℓ : ℕ) : ℝ) / q) 1),
      HasDerivAt (listRecEntropyBase q ℓ)
        ((Real.log (((q - ℓ : ℕ) : ℝ) * (1 - x)) - Real.log ((ℓ : ℝ) * x)) / Real.log q) x := by
    intro x hx
    rw [interior_Icc, Set.mem_Ioo] at hx
    have hx0 : 0 < x := (div_pos hqℓ hq0).trans hx.1
    have hx1' : 0 < 1 - x := sub_pos.mpr hx.2
    have heq : Real.logb q ((q - ℓ : ℕ) : ℝ) - Real.logb q (ℓ : ℝ) +
        (Real.log (1 - x) - Real.log x) / Real.log q =
        (Real.log (((q - ℓ : ℕ) : ℝ) * (1 - x)) - Real.log ((ℓ : ℝ) * x)) / Real.log q := by
      rw [Real.log_mul hqℓ.ne' hx1'.ne', Real.log_mul hℓ0.ne' hx0.ne']; simp only [Real.logb]; ring
    exact heq ▸ hasDerivAt_listRecEntropyBase q ℓ hx0.ne' hx.2.ne
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_listRecEntropyBase q ℓ).continuousOn
    fun x hx ↦ ?_
  rw [(hd x hx).deriv]; rw [interior_Icc, Set.mem_Ioo] at hx
  have hx1' : 0 < 1 - x := sub_pos.mpr hx.2
  have hqx : ((q - ℓ : ℕ) : ℝ) < (q : ℝ) * x := by
    have h := (div_lt_iff₀ hq0).mp hx.1; linarith
  have hlt : ((q - ℓ : ℕ) : ℝ) * (1 - x) < (ℓ : ℝ) * x := by nlinarith
  exact div_neg_of_neg_of_pos (sub_neg.mpr (Real.log_lt_log (mul_pos hqℓ hx1') hlt)) hlogq

/-- On `[0, 1]`, `listRecEntropyBase q ℓ x ≤ 1` for `2 ≤ q` and `1 ≤ ℓ < q`. -/
theorem listRecEntropyBase_le_one {q ℓ : ℕ} {x : ℝ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hx : x ∈ Set.Icc 0 1) : listRecEntropyBase q ℓ x ≤ 1 := by
  set x₀ : ℝ := ((q - ℓ : ℕ) : ℝ) / q
  have hq0 : (0 : ℝ) < q := by positivity
  have hx₀_nonneg : 0 ≤ x₀ := div_nonneg (Nat.cast_nonneg _) hq0.le
  have hx₀_le_one : x₀ ≤ 1 := (div_le_one hq0).mpr (by exact_mod_cast Nat.sub_le q ℓ)
  rw [← listRecEntropyBase_threshold hq hℓ1 hℓq]
  rcases le_total x x₀ with hle | hge
  · exact (strictMonoOn_listRecEntropyBase hq hℓ1 hℓq).monotoneOn
      ⟨hx.1, hle⟩ ⟨hx₀_nonneg, le_rfl⟩ hle
  · exact (strictAntiOn_listRecEntropyBase hq hℓ1 hℓq).antitoneOn
      ⟨le_rfl, hx₀_le_one⟩ ⟨hge, hx.2⟩ hge

/-- On `[0, 1]`, `listRecEntropyBase q ℓ x` is nonnegative for `2 ≤ q` and `1 ≤ ℓ < q`. -/
theorem listRecEntropyBase_nonneg {q ℓ : ℕ} {x : ℝ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hx : x ∈ Set.Icc 0 1) : 0 ≤ listRecEntropyBase q ℓ x := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlog_qℓ : 0 ≤ Real.logb q ((q - ℓ : ℕ) : ℝ) :=
    Real.logb_nonneg hq1 (by exact_mod_cast (by omega : 1 ≤ q - ℓ))
  have hlog_ℓ : 0 ≤ Real.logb q (ℓ : ℝ) := Real.logb_nonneg hq1 (by exact_mod_cast hℓ1)
  have hbin : 0 ≤ Real.binEntropy x / Real.log q :=
    div_nonneg (Real.binEntropy_nonneg hx.1 hx.2) (Real.log_natCast_nonneg q)
  rw [listRecEntropyBase_def]
  exact add_nonneg (add_nonneg (mul_nonneg hx.1 hlog_qℓ)
    (mul_nonneg (sub_nonneg.mpr hx.2) hlog_ℓ)) hbin

/-- For `2 ≤ q`, `listRecEntropyBase q ℓ` is strictly concave on `[0, 1]`. -/
theorem strictConcaveOn_listRecEntropyBase {q : ℕ} (hq : 2 ≤ q) (ℓ : ℕ) :
    StrictConcaveOn ℝ (Set.Icc 0 1) (listRecEntropyBase q ℓ) := by
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hbin := Real.strictConcave_binEntropy.2 hx hy hxy ha hb hab
  simp only [listRecEntropyBase_def, smul_eq_mul] at hbin ⊢
  have hdiv : a * (Real.binEntropy x / Real.log q) + b * (Real.binEntropy y / Real.log q) <
      Real.binEntropy (a * x + b * y) / Real.log q := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_lt_div_of_pos_right hbin hlogq
  have haff : a * (x * Real.logb q ((q - ℓ : ℕ) : ℝ) + (1 - x) * Real.logb q (ℓ : ℝ)) +
      b * (y * Real.logb q ((q - ℓ : ℕ) : ℝ) + (1 - y) * Real.logb q (ℓ : ℝ)) =
      (a * x + b * y) * Real.logb q ((q - ℓ : ℕ) : ℝ) +
        (1 - (a * x + b * y)) * Real.logb q (ℓ : ℝ) := by
    calc
      a * (x * Real.logb q ((q - ℓ : ℕ) : ℝ) + (1 - x) * Real.logb q (ℓ : ℝ)) +
          b * (y * Real.logb q ((q - ℓ : ℕ) : ℝ) + (1 - y) * Real.logb q (ℓ : ℝ))
        = (a * x + b * y) * Real.logb q ((q - ℓ : ℕ) : ℝ) +
            ((a + b) - (a * x + b * y)) * Real.logb q (ℓ : ℝ) := by ring
      _ = (a * x + b * y) * Real.logb q ((q - ℓ : ℕ) : ℝ) +
            (1 - (a * x + b * y)) * Real.logb q (ℓ : ℝ) := by rw [hab]
  linarith

end ListRecEntropy

end Papers.arxiv_2210_07754
