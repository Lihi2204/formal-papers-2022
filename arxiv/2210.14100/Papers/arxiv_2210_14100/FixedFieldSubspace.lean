module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon R. Blackburn, Jessica Claridge, "The
   Capacity of a Finite Field Matrix Channel", arXiv:2210.14100,
   https://arxiv.org/abs/2210.14100, DOI: https://doi.org/10.1109/tit.2025.3536077. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14100.RowSpaceRank

import Mathlib.Tactic.Zify

/-!
# Fixed-Field Subspace Intersection Concentration (`arXiv:2210.14100`, Section 7, Lemma 11)

This module formalizes Lemma 11 from Section 7 of Simon R. Blackburn and Jessica Claridge, *The
Capacity of a Finite
Field Matrix Channel* (`arXiv:2210.14100`), together with sequential row-independence and
rank/intersection-dimension linear algebra bounds shared with `FixedFieldDimensions.lean`.

## Main declarations

- `nonempty_submodule_finrank_eq`: nonemptiness of the subtype of $k$-dimensional subspaces of
  $F^m$ whenever $k \le m$.
- `probQFixedSubspaceInf`, `probQFixedSubspaceInf_def`, `probQFixedSubspaceInf_eq_toOuterMeasure`,
  `probQFixedSubspaceInf_eq_card_div`, `probQFixedSubspaceInf_le_one`,
  `one_sub_inv_pow_seven_le_probQFixedSubspaceInf`, `lem_qfixed_subspace_intersection`: uniform
  subspace-intersection dimension concentration probability and its $1 - \ell^{-7}$ lower bound over
  arbitrary finite fields and in the Section 7 prime-power scaling regime.
- `natCard_not_linearIndependent_prefix_sum_le`,
  `refined_bounds_of_rowSpace_eq_and_linearIndependent`: sequential prefix-row independence and
  deterministic rank/intersection-dimension bounds used in the fixed-field generic matrix dimensions
  analysis.

## Source correspondence

- `main.tex`:
  - : fixed-field asymptotic parameter regime and dimension identities.
  - , :
    `probQFixedSubspaceInf`, `probQFixedSubspaceInf_def`,
    `one_sub_inv_pow_seven_le_probQFixedSubspaceInf`, `lem_qfixed_subspace_intersection`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_14100

open Filter Topology
open scoped BigOperators ENNReal Matrix

/-! ### 1. Dimension Parameter Arithmetic and Subspace Nonemptiness -/

section DimensionArithmetic

/-- Over any field $F$, whenever $k \le m$, the subtype of $k$-dimensional subspaces of $F^m$ is
nonempty. -/
theorem nonempty_submodule_finrank_eq {F : Type*} [Field F] {m k : ℕ} (hk : k ≤ m) :
    Nonempty {U : Submodule F (Fin m → F) // Module.finrank F U = k} := by
  have htop : k ≤ Module.finrank F (⊤ : Submodule F (Fin m → F)) := by
    rwa [finrank_top, Module.finrank_fin_fun]
  obtain ⟨U, -, hU⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F (Fin m → F)) htop
  exact ⟨⟨U, hU⟩⟩

private lemma intCast_max_zero_add_sub_eq (m k t : ℕ) :
    (max 0 ((k : ℤ) + (t : ℤ) - (m : ℤ)) : ℤ) = ((k + t - m : ℕ) : ℤ) := by omega

private lemma realCast_max_zero_add_sub_eq (m k t : ℕ) :
    ((max 0 ((k : ℤ) + (t : ℤ) - (m : ℤ)) : ℤ) : ℝ) = ((k + t - m : ℕ) : ℝ) := by
  exact_mod_cast intCast_max_zero_add_sub_eq m k t

private lemma sub_delta_add_min_eq_min {n m k t : ℕ} (hk : k ≤ m) (ht : t ≤ n) :
    (t - (k + t - m)) + min k (n - (t - (k + t - m))) = min (t + k) (min n m) := by omega

private lemma intCast_natFloor_and_le {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {ℓ : ℕ} (hℓ0 : 0 < ℓ) :
    ((⌊α * (ℓ : ℝ)⌋₊ : ℕ) : ℤ) = ⌊α * (ℓ : ℝ)⌋ ∧ ⌊α * (ℓ : ℝ)⌋₊ ≤ ℓ := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ0
  exact ⟨Int.natCast_floor_eq_floor (mul_pos hα.1 hℓ_pos).le,
    Nat.floor_le_of_le (by nlinarith [hα.2])⟩

private lemma toReal_toOuterMeasure_uniformFintype {α : Type*} [Fintype α] [Nonempty α]
    (s : Set α) [DecidablePred (· ∈ s)] :
    ((PMF.uniformFintype α).toOuterMeasure s).toReal =
      ((Finset.univ.filter (· ∈ s)).card : ℝ) / (Fintype.card α : ℝ) := by
  have hsum : (PMF.uniformFintype α).toOuterMeasure s =
      ((Finset.univ.filter (· ∈ s)).card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    have hind : (∑ x : α, s.indicator (PMF.uniformFintype α) x) =
        ∑ x ∈ Finset.univ.filter (· ∈ s), (Fintype.card α : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ ↦ by by_cases hxs : x ∈ s <;> simp [hxs]
    rw [hind, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv]

private lemma natCard_subtype_congr_equiv {α β : Type*} (e : α ≃ β)
    (P : α → Prop) (Q : β → Prop) (hPQ : ∀ a, P a ↔ Q (e a)) :
    Nat.card {a // P a} = Nat.card {b // Q b} :=
  Nat.card_congr
    { toFun := fun ⟨a, ha⟩ ↦ ⟨e a, (hPQ a).mp ha⟩
      invFun := fun ⟨b, hb⟩ ↦ ⟨e.symm b, (hPQ (e.symm b)).mpr (by rwa [e.apply_symm_apply])⟩
      left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (e.symm_apply_apply a)
      right_inv := fun ⟨b, _⟩ ↦ Subtype.ext (e.apply_symm_apply b) }

end DimensionArithmetic

/-! ### 2. Fixed-Field Subspace Intersection Concentration -/

section SubspaceIntersection

/-- Probability under the uniform product distribution on pairs $(U, V)$ of subspaces of $F^m$
with $\dim_F U = k$ and $\dim_F V = t$ that $\dim_F(U \cap V)$ lies in the interval
$[\delta, \delta + 3\sqrt{\log_{|F|} \ell}]$, where $\delta = k + t - m$ in $\mathbb{N}$. -/
noncomputable def probQFixedSubspaceInf (F : Type*) [Field F] [Fintype F]
    (m k t : ℕ) (hk : k ≤ m) (ht : t ≤ m) (ℓ : ℕ) : ℝ :=
  ((@PMF.uniformFintype
      ({U : Submodule F (Fin m → F) // Module.finrank F U = k} ×
        {V : Submodule F (Fin m → F) // Module.finrank F V = t})
      inferInstance
      (@instNonemptyProd _ _ (nonempty_submodule_finrank_eq hk)
        (nonempty_submodule_finrank_eq ht))).toOuterMeasure
    {p | (Module.finrank F ↥(p.1.1 ⊓ p.2.1) : ℝ) ∈
      Set.Icc ((k + t - m : ℕ) : ℝ)
        (((k + t - m : ℕ) : ℝ) + 3 * Real.sqrt (Real.logb (Fintype.card F) ℓ))}).toReal

/-- Definitional unfolding of `probQFixedSubspaceInf`. -/
theorem probQFixedSubspaceInf_def (F : Type*) [Field F] [Fintype F]
    (m k t : ℕ) (hk : k ≤ m) (ht : t ≤ m) (ℓ : ℕ) :
    probQFixedSubspaceInf F m k t hk ht ℓ =
      ((@PMF.uniformFintype
          ({U : Submodule F (Fin m → F) // Module.finrank F U = k} ×
            {V : Submodule F (Fin m → F) // Module.finrank F V = t})
          inferInstance
          (@instNonemptyProd _ _ (nonempty_submodule_finrank_eq hk)
            (nonempty_submodule_finrank_eq ht))).toOuterMeasure
        {p | (Module.finrank F ↥(p.1.1 ⊓ p.2.1) : ℝ) ∈
          Set.Icc ((k + t - m : ℕ) : ℝ)
            (((k + t - m : ℕ) : ℝ) + 3 * Real.sqrt (Real.logb (Fintype.card F) ℓ))}).toReal := by
  rfl

/-- Instance-independent `PMF.uniformFintype` unfolding of `probQFixedSubspaceInf`. -/
theorem probQFixedSubspaceInf_eq_toOuterMeasure (F : Type*) [Field F] [Fintype F]
    (m k t : ℕ) (hk : k ≤ m) (ht : t ≤ m) (ℓ : ℕ)
    [ft : Fintype ({U : Submodule F (Fin m → F) // Module.finrank F U = k} ×
      {V : Submodule F (Fin m → F) // Module.finrank F V = t})]
    [ne : Nonempty ({U : Submodule F (Fin m → F) // Module.finrank F U = k} ×
      {V : Submodule F (Fin m → F) // Module.finrank F V = t})] :
    probQFixedSubspaceInf F m k t hk ht ℓ =
      ((@PMF.uniformFintype _ ft ne).toOuterMeasure
        {p | (Module.finrank F ↥(p.1.1 ⊓ p.2.1) : ℝ) ∈
          Set.Icc ((k + t - m : ℕ) : ℝ)
            (((k + t - m : ℕ) : ℝ) + 3 * Real.sqrt (Real.logb (Fintype.card F) ℓ))}).toReal := by
  rw [probQFixedSubspaceInf_def]; congr!

/-- Finite-cardinality ratio representation of `probQFixedSubspaceInf`. -/
theorem probQFixedSubspaceInf_eq_card_div (F : Type*) [Field F] [Fintype F]
    (m k t : ℕ) (hk : k ≤ m) (ht : t ≤ m) (ℓ : ℕ)
    [DecidablePred fun p : {U : Submodule F (Fin m → F) // Module.finrank F U = k} ×
        {V : Submodule F (Fin m → F) // Module.finrank F V = t} ↦
      (Module.finrank F ↥(p.1.1 ⊓ p.2.1) : ℝ) ∈
        Set.Icc ((k + t - m : ℕ) : ℝ)
          (((k + t - m : ℕ) : ℝ) + 3 * Real.sqrt (Real.logb (Fintype.card F) ℓ))] :
    probQFixedSubspaceInf F m k t hk ht ℓ =
      ((Finset.univ.filter fun p :
          {U : Submodule F (Fin m → F) // Module.finrank F U = k} ×
            {V : Submodule F (Fin m → F) // Module.finrank F V = t} ↦
        (Module.finrank F ↥(p.1.1 ⊓ p.2.1) : ℝ) ∈
          Set.Icc ((k + t - m : ℕ) : ℝ)
            (((k + t - m : ℕ) : ℝ) + 3 * Real.sqrt (Real.logb (Fintype.card F) ℓ))).card : ℝ) /
        (Fintype.card ({U : Submodule F (Fin m → F) // Module.finrank F U = k} ×
          {V : Submodule F (Fin m → F) // Module.finrank F V = t}) : ℝ) := by
  let _ : Nonempty ({U : Submodule F (Fin m → F) // Module.finrank F U = k} ×
      {V : Submodule F (Fin m → F) // Module.finrank F V = t}) :=
    @instNonemptyProd _ _ (nonempty_submodule_finrank_eq hk) (nonempty_submodule_finrank_eq ht)
  rw [probQFixedSubspaceInf_def]; exact toReal_toOuterMeasure_uniformFintype _

/-- `probQFixedSubspaceInf` is bounded above by $1$. -/
theorem probQFixedSubspaceInf_le_one (F : Type*) [Field F] [Fintype F]
    (m k t : ℕ) (hk : k ≤ m) (ht : t ≤ m) (ℓ : ℕ) :
    probQFixedSubspaceInf F m k t hk ht ℓ ≤ 1 := by
  classical
  let _ : Nonempty ({U : Submodule F (Fin m → F) // Module.finrank F U = k} ×
      {V : Submodule F (Fin m → F) // Module.finrank F V = t}) :=
    @instNonemptyProd _ _ (nonempty_submodule_finrank_eq hk) (nonempty_submodule_finrank_eq ht)
  rw [probQFixedSubspaceInf_eq_card_div, div_le_one (by positivity)]
  exact_mod_cast Finset.card_filter_le Finset.univ _

private lemma add_sub_le_finrank_inf {F : Type*} [Field F] {m k t : ℕ}
    {U V : Submodule F (Fin m → F)} (hU : Module.finrank F U = k)
    (hV : Module.finrank F V = t) : k + t - m ≤ Module.finrank F ↥(U ⊓ V) := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq U V
  have hle : Module.finrank F ↥(U ⊔ V) ≤ m := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (U ⊔ V)
  omega

private lemma subspace_inf_exponent_add_sq_le {m k t b : ℕ} (hk : k ≤ m)
    (hbt : (k + t - m) + b ≤ t) (hbk : (k + t - m) + b ≤ k)
    (hkm : k - ((k + t - m) + b) ≤ m - t) :
    (t - ((k + t - m) + b)) * ((k + t - m) + b) +
      (m - t - (k - ((k + t - m) + b))) * (k - ((k + t - m) + b)) +
      (t - ((k + t - m) + b)) * (k - ((k + t - m) + b)) + b ^ 2 ≤ (m - k) * k := by
  have htm : t ≤ m := by omega
  set δ : ℕ := k + t - m
  have hδ : (k : ℤ) + (t : ℤ) - (m : ℤ) ≤ (δ : ℤ) := by omega
  zify [hk, htm, hbt, hbk, hkm]; nlinarith

private lemma pow_nine_lt_pow_sq_of_three_mul_sqrt_logb_lt {q ℓ b : ℕ}
    (hq1 : 1 < (q : ℝ)) (hℓ0 : 0 < ℓ) (hb : 3 * Real.sqrt (Real.logb q ℓ) < (b : ℝ)) :
    (ℓ : ℝ) ^ 9 < (q : ℝ) ^ (b ^ 2) := by
  have hlog_nn : 0 ≤ Real.logb q ℓ := Real.logb_nonneg hq1 (by exact_mod_cast hℓ0)
  have hsq : 9 * Real.logb q ℓ < ((b ^ 2 : ℕ) : ℝ) := by
    have h1 : (3 * Real.sqrt (Real.logb q ℓ)) ^ 2 < (b : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hb (by positivity) (by norm_num)
    have h2 : (3 * Real.sqrt (Real.logb q ℓ)) ^ 2 = 9 * Real.logb q ℓ := by
      rw [mul_pow, Real.sq_sqrt hlog_nn]; ring
    rw [Nat.cast_pow, ← h2]; exact h1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hpow9 : (ℓ : ℝ) ^ 9 = (q : ℝ) ^ (9 * Real.logb q ℓ) := by
    rw [mul_comm (9 : ℝ), Real.rpow_mul hq_pos.le,
      Real.rpow_logb hq_pos hq1.ne' (by positivity), Real.rpow_ofNat]
  rw [hpow9, ← Real.rpow_natCast (q : ℝ) (b ^ 2)]
  exact Real.rpow_lt_rpow_of_exponent_lt hq1 hsq

private lemma card_finrank_inf_eq_le_pow_div {F : Type*} [Field F] [Fintype F]
    {m k t ℓ b : ℕ} (hk : k ≤ m) (hℓ0 : 0 < ℓ)
    {V : Submodule F (Fin m → F)} (hV : Module.finrank F V = t)
    (hb : 3 * Real.sqrt (Real.logb (Fintype.card F) ℓ) < (b : ℝ)) :
    (Nat.card {U : Submodule F (Fin m → F) //
        Module.finrank F U = k ∧ Module.finrank F ↥(U ⊓ V) = (k + t - m) + b} : ℝ) ≤
      ((Fintype.card F : ℝ) ^ 4 / (ℓ : ℝ) ^ 9) * ((qBinom (Fintype.card F) m k : ℕ) : ℝ) := by
  set q : ℕ := Fintype.card F; set δ : ℕ := k + t - m
  set C := Nat.card {U : Submodule F (Fin m → F) //
    Module.finrank F U = k ∧ Module.finrank F ↥(U ⊓ V) = δ + b}
  rcases Nat.eq_zero_or_pos C with h0 | hpos
  · rw [h0, Nat.cast_zero]; positivity
  · obtain ⟨⟨U₀, hU₀⟩⟩ := (Nat.card_pos_iff.mp hpos).1
    have hex : ∃ U : Submodule F (Fin m → F),
        Module.finrank F U = k ∧ Module.finrank F ↥(U ⊓ V) = δ + b := ⟨U₀, hU₀⟩
    rw [Submodule.exists_finrank_eq_and_finrank_inf_eq_iff V, hV, Module.finrank_fin_fun] at hex
    rcases hex with ⟨hbt, hbk, hkm⟩
    have hcard : C = qBinom q t (δ + b) * qBinom q (m - t) (k - (δ + b)) *
        q ^ ((t - (δ + b)) * (k - (δ + b))) := by
      simpa only [C, q, δ, hV, Module.finrank_fin_fun, Nat.card_eq_fintype_card] using
        Submodule.natCard_finrank_eq_and_finrank_inf_eq V hbk
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt Fintype.one_lt_card)
    have hq1 : (1 : ℝ) < (q : ℝ) := by linarith
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hqb1 : ((qBinom q t (δ + b) : ℕ) : ℝ) < 4 * (q : ℝ) ^ ((t - (δ + b)) * (δ + b)) := by
      rw [qBinom_natCast]; exact qBinom_lt_four_mul_pow hbt hq2
    have hqb2 : ((qBinom q (m - t) (k - (δ + b)) : ℕ) : ℝ) <
        4 * (q : ℝ) ^ ((m - t - (k - (δ + b))) * (k - (δ + b))) := by
      rw [qBinom_natCast]; exact qBinom_lt_four_mul_pow hkm hq2
    set E : ℕ := (t - (δ + b)) * (δ + b) +
      (m - t - (k - (δ + b))) * (k - (δ + b)) + (t - (δ + b)) * (k - (δ + b))
    have hC_lt : (C : ℝ) < 16 * (q : ℝ) ^ E := by
      rw [hcard, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
      have hmul := mul_lt_mul'' hqb1 hqb2 (by positivity) (by positivity)
      calc ((qBinom q t (δ + b) : ℕ) : ℝ) * ((qBinom q (m - t) (k - (δ + b)) : ℕ) : ℝ) *
              (q : ℝ) ^ ((t - (δ + b)) * (k - (δ + b)))
          < ((4 * (q : ℝ) ^ ((t - (δ + b)) * (δ + b))) *
              (4 * (q : ℝ) ^ ((m - t - (k - (δ + b))) * (k - (δ + b))))) *
              (q : ℝ) ^ ((t - (δ + b)) * (k - (δ + b))) :=
            mul_lt_mul_of_pos_right hmul (pow_pos hq_pos _)
        _ = 16 * (q : ℝ) ^ E := by simp only [E, pow_add]; ring
    have h16 : (16 : ℝ) ≤ (q : ℝ) ^ 4 :=
      (by norm_num : (16 : ℝ) = (2 : ℝ) ^ 4) ▸ pow_le_pow_left₀ (by norm_num) hq2 4
    have hpow_le : (q : ℝ) ^ E * (q : ℝ) ^ (b ^ 2) ≤ ((qBinom q m k : ℕ) : ℝ) := by
      rw [← pow_add, qBinom_natCast]
      exact (pow_le_pow_right₀ hq1.le
        (subspace_inf_exponent_add_sq_le hk hbt hbk hkm)).trans (pow_le_qBinom hk hq1)
    have hℓ9_lt := pow_nine_lt_pow_sq_of_three_mul_sqrt_logb_lt hq1 hℓ0 hb
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc (C : ℝ) * (ℓ : ℝ) ^ 9
        ≤ (16 * (q : ℝ) ^ E) * (q : ℝ) ^ (b ^ 2) :=
          mul_le_mul hC_lt.le hℓ9_lt.le (by positivity) (by positivity)
      _ = 16 * ((q : ℝ) ^ E * (q : ℝ) ^ (b ^ 2)) := by ring
      _ ≤ (q : ℝ) ^ 4 * ((q : ℝ) ^ E * (q : ℝ) ^ (b ^ 2)) :=
          mul_le_mul_of_nonneg_right h16 (by positivity)
      _ ≤ (q : ℝ) ^ 4 * ((qBinom q m k : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)

/-- **Fixed-Field Subspace Intersection Concentration (General Finite Field Form)**: for any
finite field $F$, dimensions $k, t \le m$, and positive integer $\ell$ satisfying
$\sqrt{t}\, |F|^2 < \ell$, two uniformly and independently chosen subspaces $U, V \le F^m$ of
dimensions $k$ and $t$ satisfy
$\dim_F(U \cap V) \in [k + t - m,\, k + t - m + 3\sqrt{\log_{|F|} \ell}]$ with probability at
least $1 - 1 / \ell^7$. -/
theorem one_sub_inv_pow_seven_le_probQFixedSubspaceInf {F : Type*} [Field F] [Fintype F]
    {m k t ℓ : ℕ} (hk : k ≤ m) (ht : t ≤ m) (hℓ0 : 0 < ℓ)
    (hℓ : Real.sqrt (t : ℝ) * (Fintype.card F : ℝ) ^ 2 < (ℓ : ℝ)) :
    1 - 1 / (ℓ : ℝ) ^ 7 ≤ probQFixedSubspaceInf F m k t hk ht ℓ := by
  classical
  set q : ℕ := Fintype.card F; set δ : ℕ := k + t - m; set w1 : ℝ := 3 * Real.sqrt (Real.logb q ℓ)
  let SubK := {U : Submodule F (Fin m → F) // Module.finrank F U = k}
  let SubT := {V : Submodule F (Fin m → F) // Module.finrank F V = t}
  let _ : Nonempty SubK := nonempty_submodule_finrank_eq hk
  let _ : Nonempty SubT := nonempty_submodule_finrank_eq ht
  have hw1_nn : 0 ≤ w1 := by positivity
  rw [probQFixedSubspaceInf_eq_card_div]
  set Good : SubK × SubT → Prop := fun p ↦
    (Module.finrank F ↥(p.1.1 ⊓ p.2.1) : ℝ) ∈ Set.Icc (δ : ℝ) ((δ : ℝ) + w1)
  have hcardK : Fintype.card SubK = qBinom q m k := by
    rw [← Nat.card_eq_fintype_card, Submodule.natCard_finrank_eq, Nat.card_eq_fintype_card,
      Module.finrank_fin_fun]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (SubK × SubT))) (p := Good)
  rw [Finset.card_univ] at hpart
  suffices hbad : ((Finset.univ.filter (fun p : SubK × SubT ↦ ¬ Good p)).card : ℝ) ≤
      (1 / (ℓ : ℝ) ^ 7) * (Fintype.card (SubK × SubT) : ℝ) by
    have hp : ((Finset.univ.filter Good).card : ℝ) +
        ((Finset.univ.filter (fun p : SubK × SubT ↦ ¬ Good p)).card : ℝ) =
        (Fintype.card (SubK × SubT) : ℝ) := by exact_mod_cast hpart
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hfib_bad : ∀ V : SubT, ((Finset.univ.filter (fun U : SubK ↦ ¬ Good (U, V))).card : ℝ) ≤
      (1 / (ℓ : ℝ) ^ 7) * (Fintype.card SubK : ℝ) := by
    intro V
    set B : Finset ℕ := (Finset.Icc 1 t).filter (fun b : ℕ ↦ w1 < (b : ℝ))
    have hmaps : Set.MapsTo (Subtype.val : SubK → Submodule F (Fin m → F))
        (Finset.univ.filter (fun U : SubK ↦ ¬ Good (U, V)) : Set SubK)
        (B.biUnion (fun b ↦ Finset.univ.filter fun U : Submodule F (Fin m → F) ↦
          Module.finrank F U = k ∧ Module.finrank F ↥(U ⊓ V.1) = δ + b) :
          Set (Submodule F (Fin m → F))) := by
      intro U hU
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Good,
        Set.mem_Icc, not_and_or, not_le] at hU
      have hlo : δ ≤ Module.finrank F ↥(U.1 ⊓ V.1) := add_sub_le_finrank_inf U.2 V.2
      have hlo_r : (δ : ℝ) ≤ (Module.finrank F ↥(U.1 ⊓ V.1) : ℝ) := by exact_mod_cast hlo
      have hhi : (δ : ℝ) + w1 < (Module.finrank F ↥(U.1 ⊓ V.1) : ℝ) :=
        hU.elim (fun hlt ↦ by linarith) id
      have hlt_nat : δ < Module.finrank F ↥(U.1 ⊓ V.1) := by
        exact_mod_cast (show (δ : ℝ) < (Module.finrank F ↥(U.1 ⊓ V.1) : ℝ) by linarith)
      have hle_t : Module.finrank F ↥(U.1 ⊓ V.1) ≤ t :=
        (Submodule.finrank_mono (inf_le_right : U.1 ⊓ V.1 ≤ V.1)).trans V.2.le
      set b : ℕ := Module.finrank F ↥(U.1 ⊓ V.1) - δ
      have hb_eq : δ + b = Module.finrank F ↥(U.1 ⊓ V.1) := by omega
      have hb_mem : b ∈ B := by
        simp only [B, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hb_r : (δ : ℝ) + (b : ℝ) = (Module.finrank F ↥(U.1 ⊓ V.1) : ℝ) := by
          exact_mod_cast hb_eq
        linarith
      simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨b, hb_mem, U.2, hb_eq.symm⟩
    have hcard_le := (Finset.card_le_card_of_injOn Subtype.val hmaps
      fun _ _ _ _ h ↦ Subtype.ext h).trans Finset.card_biUnion_le
    have hsum_le : ((Finset.univ.filter (fun U : SubK ↦ ¬ Good (U, V))).card : ℝ) ≤
        (B.card : ℝ) * ((q : ℝ) ^ 4 / (ℓ : ℝ) ^ 9) * (Fintype.card SubK : ℝ) := by
      calc ((Finset.univ.filter (fun U : SubK ↦ ¬ Good (U, V))).card : ℝ)
          ≤ ((∑ b ∈ B, (Finset.univ.filter fun U : Submodule F (Fin m → F) ↦
              Module.finrank F U = k ∧ Module.finrank F ↥(U ⊓ V.1) = δ + b).card : ℕ) : ℝ) := by
            exact_mod_cast hcard_le
        _ = ∑ b ∈ B, (Nat.card {U : Submodule F (Fin m → F) //
              Module.finrank F U = k ∧ Module.finrank F ↥(U ⊓ V.1) = δ + b} : ℝ) := by
            rw [Nat.cast_sum]
            exact Finset.sum_congr rfl fun b _ ↦ by
              rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        _ ≤ ∑ _b ∈ B, (((q : ℝ) ^ 4 / (ℓ : ℝ) ^ 9) * ((qBinom q m k : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun b hb ↦
              card_finrank_inf_eq_le_pow_div hk hℓ0 V.2 (Finset.mem_filter.mp hb).2
        _ = (B.card : ℝ) * ((q : ℝ) ^ 4 / (ℓ : ℝ) ^ 9) * (Fintype.card SubK : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hcardK]
    have hB_card : (B.card : ℝ) ≤ (t : ℝ) := by
      have hc : B.card ≤ (Finset.Icc 1 t).card := Finset.card_filter_le _ _
      rw [Nat.card_Icc] at hc; exact_mod_cast (by omega : B.card ≤ t)
    have htq4 : (t : ℝ) * (q : ℝ) ^ 4 ≤ (ℓ : ℝ) ^ 2 := by
      have hsq : (Real.sqrt (t : ℝ) * (q : ℝ) ^ 2) ^ 2 < (ℓ : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hℓ (by positivity) (by norm_num)
      have htsq : (Real.sqrt (t : ℝ) * (q : ℝ) ^ 2) ^ 2 = (t : ℝ) * (q : ℝ) ^ 4 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg t)]; ring
      linarith
    have hfrac_le : (t : ℝ) * ((q : ℝ) ^ 4 / (ℓ : ℝ) ^ 9) ≤ 1 / (ℓ : ℝ) ^ 7 := by
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
      rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hℓ_pos 9) (pow_pos hℓ_pos 7)]
      calc (t : ℝ) * (q : ℝ) ^ 4 * (ℓ : ℝ) ^ 7
          ≤ (ℓ : ℝ) ^ 2 * (ℓ : ℝ) ^ 7 := mul_le_mul_of_nonneg_right htq4 (by positivity)
        _ = 1 * (ℓ : ℝ) ^ 9 := by ring
    exact hsum_le.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hB_card (by positivity)).trans hfrac_le) (by positivity))
  have hprod_eq : (Finset.univ.filter (fun p : SubK × SubT ↦ ¬ Good p)).card =
      ∑ V : SubT, (Finset.univ.filter (fun U : SubK ↦ ¬ Good (U, V))).card := by
    simp only [Finset.card_filter]; rw [Fintype.sum_prod_type_right]
  calc ((Finset.univ.filter (fun p : SubK × SubT ↦ ¬ Good p)).card : ℝ)
      = ∑ V : SubT, ((Finset.univ.filter (fun U : SubK ↦ ¬ Good (U, V))).card : ℝ) := by
        rw [hprod_eq, Nat.cast_sum]
    _ ≤ ∑ _V : SubT, (1 / (ℓ : ℝ) ^ 7) * (Fintype.card SubK : ℝ) :=
        Finset.sum_le_sum fun V _ ↦ hfib_bad V
    _ = (1 / (ℓ : ℝ) ^ 7) * (Fintype.card (SubK × SubT) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]; ring

/-- **Fixed-Field Subspace Intersection Concentration (Prime-Power Scaling Regime)**: for a prime
power $q$, parameters $\mu, \tau \in (0, 1)$ with $\tau \le \mu$, positive integer $\ell$,
$m = \lfloor \mu \ell \rfloor_+$, $t = \lfloor \tau \ell \rfloor_+$, $k \le m$, and
$\delta = \max\{0, k + t - m\} \in \mathbb{Z}$, whenever $\sqrt{t}\, q^2 < \ell$, uniformly and
independently chosen subspaces $U, V \le \mathbb{F}_q^m$ of dimensions $k$ and $t$ satisfy
$\dim_{\mathbb{F}_q}(U \cap V) \in [\delta, \delta + 3\sqrt{\log_q \ell}]$ with probability at
least $1 - 1 / \ell^7$. -/
theorem lem_qfixed_subspace_intersection (q : {q : ℕ // IsPrimePow q}) {μ τ : ℝ}
    (hμ : μ ∈ Set.Ioo 0 1) (hτ : τ ∈ Set.Ioo 0 1) (hτμ : τ ≤ μ) {ℓ : ℕ} (hℓ0 : 0 < ℓ)
    (k : ℕ) (hk : k ≤ ⌊μ * (ℓ : ℝ)⌋₊)
    (hℓ : Real.sqrt (⌊τ * (ℓ : ℝ)⌋₊ : ℝ) * (q.1 : ℝ) ^ 2 < (ℓ : ℝ)) :
    let m : ℕ := ⌊μ * (ℓ : ℝ)⌋₊
    let t : ℕ := ⌊τ * (ℓ : ℝ)⌋₊
    let δ : ℤ := max 0 ((k : ℤ) + (t : ℤ) - (m : ℤ))
    let ht : t ≤ m := Nat.floor_mono (mul_le_mul_of_nonneg_right hτμ (Nat.cast_nonneg ℓ))
    (((m : ℤ) = ⌊μ * (ℓ : ℝ)⌋ ∧ m ≤ ℓ) ∧ ((t : ℤ) = ⌊τ * (ℓ : ℝ)⌋ ∧ t ≤ ℓ) ∧
      (δ : ℝ) = ((k + t - m : ℕ) : ℝ)) ∧
      1 - 1 / (ℓ : ℝ) ^ 7 ≤ probQFixedSubspaceInf (PrimePowField q) m k t hk ht ℓ ∧
      1 - 1 / (ℓ : ℝ) ^ 7 ≤
        ((@PMF.uniformFintype
            ({U : Submodule (PrimePowField q) (Fin m → PrimePowField q) //
                Module.finrank (PrimePowField q) U = k} ×
              {V : Submodule (PrimePowField q) (Fin m → PrimePowField q) //
                Module.finrank (PrimePowField q) V = t})
            inferInstance
            (@instNonemptyProd _ _ (nonempty_submodule_finrank_eq hk)
              (nonempty_submodule_finrank_eq ht))).toOuterMeasure
          {p | (Module.finrank (PrimePowField q) ↥(p.1.1 ⊓ p.2.1) : ℝ) ∈
            Set.Icc (δ : ℝ) ((δ : ℝ) + 3 * Real.sqrt (Real.logb q.1 ℓ))}).toReal := by
  intro m t δ ht
  have hδ : (δ : ℝ) = ((k + t - m : ℕ) : ℝ) := realCast_max_zero_add_sub_eq m k t
  have hℓ' : Real.sqrt (t : ℝ) * (Fintype.card (PrimePowField q) : ℝ) ^ 2 < (ℓ : ℝ) := by
    rwa [card_primePowField]
  have hmain := one_sub_inv_pow_seven_le_probQFixedSubspaceInf hk ht hℓ0 hℓ'
  refine ⟨⟨intCast_natFloor_and_le hμ hℓ0, intCast_natFloor_and_le hτ hℓ0, hδ⟩, hmain, ?_⟩
  simpa only [probQFixedSubspaceInf_def, card_primePowField, hδ] using hmain

end SubspaceIntersection

/-! ### 3. Sequential Row Independence and Row-Space Linear Algebra -/

section SequentialRowIndependence

private lemma natCard_subtype_not_and_le {α β : Type*} [Finite α] [Finite β]
    (P : α → Prop) (Q : α → β → Prop) {c₁ c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (h₁ : (Nat.card {a // ¬ P a} : ℝ) ≤ c₁ * (Nat.card α : ℝ))
    (h₂ : ∀ a, P a → (Nat.card {b // ¬ Q a b} : ℝ) ≤ c₂ * (Nat.card β : ℝ)) :
    (Nat.card {p : α × β // ¬ (P p.1 ∧ Q p.1 p.2)} : ℝ) ≤
      (c₁ + c₂) * (Nat.card (α × β) : ℝ) := by
  cases nonempty_fintype α; cases nonempty_fintype β; classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at h₁ h₂ ⊢
  have hdecomp : (Finset.univ.filter fun p : α × β ↦ ¬ (P p.1 ∧ Q p.1 p.2)).card =
      ∑ a : α, (Finset.univ.filter fun b : β ↦ ¬ (P a ∧ Q a b)).card := by
    simp only [Finset.card_filter]; rw [Fintype.sum_prod_type]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset α)) (p := P)
    (f := fun a : α ↦ ((Finset.univ.filter fun b : β ↦ ¬ (P a ∧ Q a b)).card : ℝ))
  have hgood : ∑ a ∈ Finset.univ.filter P,
      ((Finset.univ.filter fun b : β ↦ ¬ (P a ∧ Q a b)).card : ℝ) ≤
      c₂ * (Fintype.card α : ℝ) * (Fintype.card β : ℝ) := by
    have hstep : ∑ a ∈ Finset.univ.filter P,
        ((Finset.univ.filter fun b : β ↦ ¬ (P a ∧ Q a b)).card : ℝ) ≤
        ∑ _a ∈ Finset.univ.filter P, (c₂ * (Fintype.card β : ℝ)) :=
      Finset.sum_le_sum fun a ha ↦ by
        have hPa : P a := (Finset.mem_filter.mp ha).2
        have heq : (Finset.univ.filter fun b : β ↦ ¬ (P a ∧ Q a b)).card =
            (Finset.univ.filter fun b : β ↦ ¬ Q a b).card := by congr 1; ext b; simp [hPa]
        rw [heq]; exact h₂ a hPa
    have hc : ((Finset.univ.filter P).card : ℝ) ≤ (Fintype.card α : ℝ) := by
      exact_mod_cast Finset.card_filter_le Finset.univ P
    calc ∑ a ∈ Finset.univ.filter P, ((Finset.univ.filter fun b : β ↦ ¬ (P a ∧ Q a b)).card : ℝ)
        ≤ ((Finset.univ.filter P).card : ℝ) * (c₂ * (Fintype.card β : ℝ)) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using hstep
      _ ≤ (Fintype.card α : ℝ) * (c₂ * (Fintype.card β : ℝ)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = c₂ * (Fintype.card α : ℝ) * (Fintype.card β : ℝ) := by ring
  have hbad : ∑ a ∈ Finset.univ.filter (fun a ↦ ¬ P a),
      ((Finset.univ.filter fun b : β ↦ ¬ (P a ∧ Q a b)).card : ℝ) ≤
      c₁ * (Fintype.card α : ℝ) * (Fintype.card β : ℝ) := by
    have hconst : ∀ a ∈ Finset.univ.filter (fun a ↦ ¬ P a),
        ((Finset.univ.filter fun b : β ↦ ¬ (P a ∧ Q a b)).card : ℝ) = (Fintype.card β : ℝ) :=
      fun a ha ↦ by have hnPa : ¬ P a := (Finset.mem_filter.mp ha).2; simp [hnPa]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right h₁ (by positivity)
  rw [hdecomp, Nat.cast_sum, ← hsplit, Fintype.card_prod, Nat.cast_mul]; linarith

private lemma pow_le_inv_pow_six_mul_pow {q ℓ a b : ℕ} (hq1 : 1 < (q : ℝ)) (hℓ0 : 0 < ℓ)
    (hab : (a : ℝ) < (b : ℝ) - 6 * Real.logb q ℓ) :
    ((q ^ a : ℕ) : ℝ) ≤ (1 / (ℓ : ℝ) ^ 6) * ((q ^ b : ℕ) : ℝ) := by
  have hlog_nn : 0 ≤ Real.logb q ℓ := Real.logb_nonneg hq1 (by exact_mod_cast hℓ0)
  have hab_lt : a < b := Nat.cast_lt.mp (by linarith : (a : ℝ) < (b : ℝ))
  have hsub : 6 * Real.logb q ℓ < ((b - a : ℕ) : ℝ) := by rw [Nat.cast_sub hab_lt.le]; linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hpow6 : (ℓ : ℝ) ^ 6 = (q : ℝ) ^ (6 * Real.logb q ℓ) := by
    rw [mul_comm (6 : ℝ), Real.rpow_mul hq_pos.le,
      Real.rpow_logb hq_pos hq1.ne' (by positivity), Real.rpow_ofNat]
  have hlt : (ℓ : ℝ) ^ 6 < ((q ^ (b - a) : ℕ) : ℝ) := by
    rw [hpow6, Nat.cast_pow, ← Real.rpow_natCast (q : ℝ) (b - a)]
    exact Real.rpow_lt_rpow_of_exponent_lt hq1 hsub
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
  calc ((q ^ a : ℕ) : ℝ) * (ℓ : ℝ) ^ 6
      ≤ ((q ^ a : ℕ) : ℝ) * ((q ^ (b - a) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hlt.le (by positivity)
    _ = ((q ^ b : ℕ) : ℝ) := by rw [← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le hab_lt.le]

private def snocArrowEquiv (i : ℕ) (α : Type*) : (Fin i → α) × α ≃ (Fin (i + 1) → α) where
  toFun p := Fin.snoc (α := fun _ ↦ α) p.1 p.2
  invFun f := (Fin.init f, f (Fin.last i))
  left_inv p := by ext <;> simp [Fin.init_snoc, Fin.snoc_last]
  right_inv f := Fin.snoc_init_self f

private def snocProdArrowEquiv (i : ℕ) (α β : Type*) :
    ((Fin i → α) × (Fin i → β)) × (α × β) ≃ (Fin (i + 1) → α) × (Fin (i + 1) → β) where
  toFun p := (Fin.snoc (α := fun _ ↦ α) p.1.1 p.2.1, Fin.snoc (α := fun _ ↦ β) p.1.2 p.2.2)
  invFun f := ((Fin.init f.1, Fin.init f.2), (f.1 (Fin.last i), f.2 (Fin.last i)))
  left_inv p := by ext <;> simp [Fin.init_snoc, Fin.snoc_last]
  right_inv f := Prod.ext (Fin.snoc_init_self f.1) (Fin.snoc_init_self f.2)

private def prefixRestArrowEquiv {r n : ℕ} (hr : r ≤ n) (α : Type*) :
    (Fin r → α) × (Fin (n - r) → α) ≃ (Fin n → α) :=
  (Equiv.sumArrowEquivProdArrow (Fin r) (Fin (n - r)) α).symm.trans
    (Equiv.arrowCongr (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))) (Equiv.refl α))

private lemma prefixRestArrowEquiv_castLE {r n : ℕ} (hr : r ≤ n) {α : Type*}
    (p : (Fin r → α) × (Fin (n - r) → α)) (i : Fin r) :
    prefixRestArrowEquiv hr α p (Fin.castLE hr i) = p.1 i := by
  have h1 : finCongr (Nat.add_sub_of_le hr) (finSumFinEquiv (Sum.inl i)) = Fin.castLE hr i := by
    ext; simp
  have h2 : (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))).symm (Fin.castLE hr i) =
      Sum.inl i := by
    rw [← h1]; exact (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))).symm_apply_apply _
  change (Equiv.sumArrowEquivProdArrow (Fin r) (Fin (n - r)) α).symm p
    ((finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))).symm (Fin.castLE hr i)) = p.1 i
  rw [h2]; rfl

private lemma linearIndependent_snoc_iff {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    {i : ℕ} (y : Fin i → W) (v : W) :
    LinearIndependent F (Fin.snoc (α := fun _ ↦ W) y v) ↔
      LinearIndependent F y ∧ v ∉ Submodule.span F (Set.range y) := by
  refine ⟨fun h ↦ ⟨?_, fun hv ↦ ?_⟩, fun ⟨hy, hv⟩ ↦ ?_⟩
  · have hcomp : y = Fin.snoc (α := fun _ ↦ W) y v ∘ Fin.castSucc := by ext r; simp
    rw [hcomp]; exact h.comp _ (Fin.castSucc_injective i)
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hv
    have hrel : ∑ r : Fin (i + 1),
        Fin.snoc (α := fun _ ↦ F) c (-1 : F) r • Fin.snoc (α := fun _ ↦ W) y v r = 0 := by
      rw [Fin.sum_univ_castSucc]; simp [hc]
    have hlast := Fintype.linearIndependent_iff.mp h (Fin.snoc (α := fun _ ↦ F) c (-1 : F))
      hrel (Fin.last i)
    simp at hlast
  · rw [Fintype.linearIndependent_iff]; intro g hg
    rw [Fin.sum_univ_castSucc] at hg; simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
    have hglast : g (Fin.last i) = 0 := by
      by_contra hne; apply hv; rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun r ↦ -(g (Fin.last i))⁻¹ * g (Fin.castSucc r), ?_⟩
      have h1 : g (Fin.last i) • v = -(∑ r : Fin i, g (Fin.castSucc r) • y r) :=
        eq_neg_of_add_eq_zero_right hg
      calc ∑ r : Fin i, (-(g (Fin.last i))⁻¹ * g (Fin.castSucc r)) • y r
          = -(g (Fin.last i))⁻¹ • ∑ r : Fin i, g (Fin.castSucc r) • y r := by
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_smul]
        _ = (g (Fin.last i))⁻¹ • (g (Fin.last i) • v) := by rw [h1, smul_neg, neg_smul]
        _ = v := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [hglast, zero_smul, add_zero] at hg
    have hginit := Fintype.linearIndependent_iff.mp hy (fun r ↦ g (Fin.castSucc r)) hg
    exact fun r ↦ Fin.lastCases hglast (fun j ↦ hginit j) r

private lemma finrank_span_fin_le {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    {i : ℕ} (y : Fin i → W) :
    Module.finrank F (Submodule.span F (Set.range y)) ≤ i := by
  let L : (Fin i → F) →ₗ[F] W :=
    { toFun := fun c ↦ ∑ r : Fin i, c r • y r
      map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by simp [mul_smul, Finset.smul_sum] }
  have hle : Submodule.span F (Set.range y) ≤ LinearMap.range L :=
    Submodule.span_le.mpr fun _ ⟨r, hr⟩ ↦ ⟨Pi.single r 1, by simp [L, Pi.single_apply, hr]⟩
  exact (Submodule.finrank_mono hle).trans
    ((LinearMap.finrank_range_le L).trans (Module.finrank_fin_fun F).le)

private lemma finrank_comap_mkQ_comp_subtype_le {F : Type*} [Field F] {m i : ℕ}
    (U V : Submodule F (Fin m → F)) (y : Fin i → (Fin m → F) ⧸ U) :
    Module.finrank F ↥((Submodule.span F (Set.range y)).comap (U.mkQ.comp V.subtype)) ≤
      i + Module.finrank F ↥(U ⊓ V) := by
  set π : V →ₗ[F] (Fin m → F) ⧸ U := U.mkQ.comp V.subtype
  set S : Submodule F ((Fin m → F) ⧸ U) := Submodule.span F (Set.range y)
  set K : Submodule F V := S.comap π
  let f : K →ₗ[F] (Fin m → F) ⧸ U := π.comp K.subtype
  have hrange_dim : Module.finrank F (LinearMap.range f) ≤ i :=
    (Submodule.finrank_mono (show LinearMap.range f ≤ S from fun _ ⟨x, hx⟩ ↦ hx ▸ x.2)).trans
      (finrank_span_fin_le y)
  let ι : LinearMap.ker f →ₗ[F] ↥(U ⊓ V) :=
    { toFun := fun x ↦ ⟨x.1.1.1, ⟨(Submodule.Quotient.mk_eq_zero U).mp x.2, x.1.1.2⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_dim : Module.finrank F (LinearMap.ker f) ≤ Module.finrank F ↥(U ⊓ V) :=
    LinearMap.finrank_le_finrank_of_injective (f := ι) fun _ _ h ↦
      Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : ↥(U ⊓ V) ↦ z.1) h)))
  have hrn := LinearMap.finrank_range_add_finrank_ker f; omega

private lemma natCard_not_linearIndependent_quot_le {F : Type*} [Field F] [Fintype F]
    {m t ℓ : ℕ} (hℓ0 : 0 < ℓ) (U V : Submodule F (Fin m → F)) (hV : Module.finrank F V = t)
    {r : ℕ} (hr : ∀ i < r,
      ((i + Module.finrank F ↥(U ⊓ V) : ℕ) : ℝ) < (t : ℝ) - 6 * Real.logb (Fintype.card F) ℓ) :
    (Nat.card {w : Fin r → V // ¬ LinearIndependent F (fun j : Fin r ↦ U.mkQ (w j).1)} : ℝ) ≤
      ((r : ℝ) / (ℓ : ℝ) ^ 6) * (Nat.card (Fin r → V) : ℝ) := by
  set q : ℕ := Fintype.card F
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast Fintype.one_lt_card
  induction r with
  | zero =>
    have hemp : IsEmpty {w : Fin 0 → V //
        ¬ LinearIndependent F (fun j : Fin 0 ↦ U.mkQ (w j).1)} :=
      ⟨fun ⟨_, h⟩ ↦ h linearIndependent_empty_type⟩
    rw [Nat.card_of_isEmpty]; simp
  | succ i ih =>
    have hcard_eq : Nat.card {w : Fin (i + 1) → V //
          ¬ LinearIndependent F (fun j : Fin (i + 1) ↦ U.mkQ (w j).1)} =
        Nat.card {p : (Fin i → V) × V //
          ¬ (LinearIndependent F (fun j : Fin i ↦ U.mkQ (p.1 j).1) ∧
              U.mkQ p.2.1 ∉ Submodule.span F (Set.range fun j : Fin i ↦ U.mkQ (p.1 j).1))} := by
      symm
      refine natCard_subtype_congr_equiv (snocArrowEquiv i V) _ _ fun p ↦ ?_
      have hsnoc : (fun j : Fin (i + 1) ↦ U.mkQ (snocArrowEquiv i V p j).1) =
          Fin.snoc (α := fun _ ↦ (Fin m → F) ⧸ U) (fun j : Fin i ↦ U.mkQ (p.1 j).1)
            (U.mkQ p.2.1) := by
        ext j; refine Fin.lastCases ?_ (fun s ↦ ?_) j <;> simp [snocArrowEquiv]
      rw [hsnoc, linearIndependent_snoc_iff]
    have hstep : ∀ w_prev : Fin i → V, LinearIndependent F (fun j : Fin i ↦ U.mkQ (w_prev j).1) →
        (Nat.card {v : V // ¬ (U.mkQ v.1 ∉
            Submodule.span F (Set.range fun j : Fin i ↦ U.mkQ (w_prev j).1))} : ℝ) ≤
          (1 / (ℓ : ℝ) ^ 6) * (Nat.card V : ℝ) := by
      intro w_prev _
      set K : Submodule F V :=
        (Submodule.span F (Set.range fun j : Fin i ↦ U.mkQ (w_prev j).1)).comap
          (U.mkQ.comp V.subtype)
      have hK_eq : Nat.card {v : V // ¬ (U.mkQ v.1 ∉
            Submodule.span F (Set.range fun j : Fin i ↦ U.mkQ (w_prev j).1))} = Nat.card K :=
        Nat.card_congr ⟨fun ⟨v, hv⟩ ↦ ⟨v, not_not.mp hv⟩, fun ⟨v, hv⟩ ↦ ⟨v, not_not.mpr hv⟩,
          fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      have hdim_lt : (Module.finrank F K : ℝ) < (t : ℝ) - 6 * Real.logb q ℓ :=
        (Nat.cast_le.mpr (finrank_comap_mkQ_comp_subtype_le U V _)).trans_lt
          (hr i (Nat.lt_succ_self i))
      rw [hK_eq, Module.natCard_eq_pow_finrank (K := F) (V := K),
        Module.natCard_eq_pow_finrank (K := F) (V := V), hV, Nat.card_eq_fintype_card]
      exact pow_le_inv_pow_six_mul_pow hq1 hℓ0 hdim_lt
    have hcomb := natCard_subtype_not_and_le (α := Fin i → V) (β := V)
      (fun w_prev ↦ LinearIndependent F (fun j : Fin i ↦ U.mkQ (w_prev j).1))
      (fun w_prev v ↦ U.mkQ v.1 ∉ Submodule.span F (Set.range fun j : Fin i ↦ U.mkQ (w_prev j).1))
      (by positivity) (ih fun j hj ↦ hr j (Nat.lt_succ_of_lt hj)) hstep
    rw [hcard_eq]
    calc (Nat.card {p : (Fin i → V) × V //
            ¬ (LinearIndependent F (fun j : Fin i ↦ U.mkQ (p.1 j).1) ∧
                U.mkQ p.2.1 ∉ Submodule.span F (Set.range fun j : Fin i ↦ U.mkQ (p.1 j).1))} : ℝ)
        ≤ ((i : ℝ) / (ℓ : ℝ) ^ 6 + 1 / (ℓ : ℝ) ^ 6) * (Nat.card ((Fin i → V) × V) : ℝ) := hcomb
      _ = (((i + 1 : ℕ) : ℝ) / (ℓ : ℝ) ^ 6) * (Nat.card (Fin (i + 1) → V) : ℝ) := by
          rw [Nat.card_congr (snocArrowEquiv i V), Nat.cast_add, Nat.cast_one, add_div]

private lemma finrank_comap_subtype_span_le {F : Type*} [Field F] {m m₁ j : ℕ}
    (U V : Submodule F (Fin m → F)) (x_prev : Fin (m₁ + j) → U) (w_prev : Fin (m₁ + j) → V)
    (hquot : LinearIndependent F (fun r : Fin m₁ ↦ U.mkQ (w_prev (Fin.castAdd j r)).1))
    (hsum : LinearIndependent F (fun r : Fin (m₁ + j) ↦ (x_prev r).1 + (w_prev r).1)) :
    Module.finrank F
      ↥((Submodule.span F
          (Set.range fun r : Fin (m₁ + j) ↦ (x_prev r).1 + (w_prev r).1)).comap U.subtype) ≤ j := by
  set y_prev : Fin (m₁ + j) → Fin m → F := fun r ↦ (x_prev r).1 + (w_prev r).1
  set W_prev : Submodule F (Fin m → F) := Submodule.span F (Set.range y_prev)
  set S_U : Submodule F U := W_prev.comap U.subtype
  have hW_dim : Module.finrank F W_prev = m₁ + j :=
    (finrank_span_eq_card hsum).trans (Fintype.card_fin (m₁ + j))
  let ψ : W_prev →ₗ[F] (Fin m → F) ⧸ U := U.mkQ.comp W_prev.subtype
  set q_vec : Fin m₁ → (Fin m → F) ⧸ U := fun r ↦ U.mkQ (w_prev (Fin.castAdd j r)).1
  have hq_dim : Module.finrank F (Submodule.span F (Set.range q_vec)) = m₁ :=
    (finrank_span_eq_card hquot).trans (Fintype.card_fin m₁)
  have hq_le : Submodule.span F (Set.range q_vec) ≤ LinearMap.range ψ := by
    refine Submodule.span_le.mpr fun _ ⟨r, hr⟩ ↦ ⟨⟨y_prev (Fin.castAdd j r),
      Submodule.subset_span (Set.mem_range_self (Fin.castAdd j r))⟩, ?_⟩
    rw [← hr]
    change U.mkQ ((x_prev (Fin.castAdd j r)).1 + (w_prev (Fin.castAdd j r)).1) = _
    rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr (x_prev _).2, zero_add]
  have hrange_ge : m₁ ≤ Module.finrank F (LinearMap.range ψ) :=
    hq_dim ▸ Submodule.finrank_mono hq_le
  let ι : S_U →ₗ[F] LinearMap.ker ψ :=
    { toFun := fun u ↦ ⟨⟨u.1.1, u.2⟩, (Submodule.Quotient.mk_eq_zero U).mpr u.1.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_ge : Module.finrank F S_U ≤ Module.finrank F (LinearMap.ker ψ) :=
    LinearMap.finrank_le_finrank_of_injective (f := ι) fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker ψ ↦ z.1.1) h))
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ; omega

private lemma natCard_add_mem_span_le {F : Type*} [Field F] [Finite F] {m : ℕ}
    (U S : Submodule F (Fin m → F)) (v₀ : Fin m → F) :
    Nat.card {u : U // u.1 + v₀ ∈ S} ≤ Nat.card ↥(S.comap U.subtype) := by
  rcases isEmpty_or_nonempty {u : U // u.1 + v₀ ∈ S} with hemp | ⟨⟨u₀, hu₀⟩⟩
  · rw [Nat.card_of_isEmpty]; exact Nat.zero_le _
  · refine Nat.card_le_card_of_injective
      (fun u : {u : U // u.1 + v₀ ∈ S} ↦ ⟨u.1 - u₀, ?_⟩)
      (fun _ _ h ↦ Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h)))
    have hsub : (u.1.1 + v₀) - (u₀.1 + v₀) ∈ S := S.sub_mem u.2 hu₀
    simpa [Submodule.mem_comap, add_sub_add_right_eq_sub] using hsub

private def goodPrefix {F : Type*} [Field F] {m m₁ j : ℕ} (U V : Submodule F (Fin m → F))
    (p : (Fin (m₁ + j) → U) × (Fin (m₁ + j) → V)) : Prop :=
  LinearIndependent F (fun r : Fin m₁ ↦ U.mkQ (p.2 (Fin.castAdd j r)).1) ∧
    LinearIndependent F (fun r : Fin (m₁ + j) ↦ (p.1 r).1 + (p.2 r).1)

private lemma natCard_not_goodPrefix_le {F : Type*} [Field F] [Fintype F]
    {m k t ℓ m₁ j : ℕ} (hℓ0 : 0 < ℓ) (U V : Submodule F (Fin m → F))
    (hU : Module.finrank F U = k) (hV : Module.finrank F V = t)
    (hm₁ : ∀ i < m₁,
      ((i + Module.finrank F ↥(U ⊓ V) : ℕ) : ℝ) < (t : ℝ) - 6 * Real.logb (Fintype.card F) ℓ)
    (hj : ∀ r < j, (r : ℝ) < (k : ℝ) - 6 * Real.logb (Fintype.card F) ℓ) :
    (Nat.card {p : (Fin (m₁ + j) → U) × (Fin (m₁ + j) → V) // ¬ goodPrefix U V p} : ℝ) ≤
      (((m₁ + j : ℕ) : ℝ) / (ℓ : ℝ) ^ 6) *
        (Nat.card ((Fin (m₁ + j) → U) × (Fin (m₁ + j) → V)) : ℝ) := by
  set q : ℕ := Fintype.card F
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast Fintype.one_lt_card
  induction j with
  | zero =>
    have heqv : ∀ p : (Fin m₁ → U) × (Fin m₁ → V),
        ¬ goodPrefix (j := 0) U V p ↔
          ¬ LinearIndependent F (fun r : Fin m₁ ↦ U.mkQ (p.2 r).1) := fun p ↦ by
      simp only [goodPrefix, Fin.castAdd_zero, not_and_or]
      refine ⟨fun h ↦ h.elim id fun hn hli ↦ hn ?_, Or.inl⟩
      have hcomp : (fun r : Fin m₁ ↦ U.mkQ (p.2 r).1) =
          U.mkQ ∘ (fun r : Fin m₁ ↦ (p.1 r).1 + (p.2 r).1) := by
        ext r; simp only [Function.comp_apply, map_add, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero U).mpr (p.1 r).2, zero_add]
      rw [hcomp] at hli; exact LinearIndependent.of_comp U.mkQ hli
    have hcard_prod : Nat.card {p : (Fin m₁ → U) × (Fin m₁ → V) // ¬ goodPrefix (j := 0) U V p} =
        Nat.card (Fin m₁ → U) *
          Nat.card {w : Fin m₁ → V // ¬ LinearIndependent F (fun r : Fin m₁ ↦ U.mkQ (w r).1)} := by
      rw [← Nat.card_prod]
      exact Nat.card_congr ⟨fun ⟨⟨x, w⟩, h⟩ ↦ (x, ⟨w, (heqv (x, w)).mp h⟩),
        fun ⟨x, ⟨w, h⟩⟩ ↦ ⟨(x, w), (heqv (x, w)).mpr h⟩,
        fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
    have hquot := natCard_not_linearIndependent_quot_le hℓ0 U V hV hm₁
    change (Nat.card {p : (Fin m₁ → U) × (Fin m₁ → V) // ¬ goodPrefix (j := 0) U V p} : ℝ) ≤
      (((m₁ + 0 : ℕ) : ℝ) / (ℓ : ℝ) ^ 6) * (Nat.card ((Fin m₁ → U) × (Fin m₁ → V)) : ℝ)
    rw [hcard_prod, Nat.cast_mul, Nat.card_prod, Nat.cast_mul, Nat.add_zero]
    calc (Nat.card (Fin m₁ → U) : ℝ) * (Nat.card {w : Fin m₁ → V //
            ¬ LinearIndependent F (fun r : Fin m₁ ↦ U.mkQ (w r).1)} : ℝ)
        ≤ (Nat.card (Fin m₁ → U) : ℝ) * (((m₁ : ℝ) / (ℓ : ℝ) ^ 6) * (Nat.card (Fin m₁ → V) : ℝ)) :=
          mul_le_mul_of_nonneg_left hquot (by positivity)
      _ = ((m₁ : ℝ) / (ℓ : ℝ) ^ 6) *
            ((Nat.card (Fin m₁ → U) : ℝ) * (Nat.card (Fin m₁ → V) : ℝ)) := by ring
  | succ j ih =>
    have hcard_eq : Nat.card {p : (Fin (m₁ + (j + 1)) → U) × (Fin (m₁ + (j + 1)) → V) //
          ¬ goodPrefix U V p} =
        Nat.card {qp : ((Fin (m₁ + j) → U) × (Fin (m₁ + j) → V)) × (U × V) //
          ¬ (goodPrefix U V qp.1 ∧ qp.2.1.1 + qp.2.2.1 ∉
              Submodule.span F (Set.range fun r : Fin (m₁ + j) ↦
                (qp.1.1 r).1 + (qp.1.2 r).1))} := by
      symm
      refine natCard_subtype_congr_equiv (snocProdArrowEquiv (m₁ + j) U V) _ _ fun qp ↦ ?_
      have hcast : (fun r : Fin m₁ ↦
            U.mkQ ((snocProdArrowEquiv (m₁ + j) U V qp).2 (Fin.castAdd (j + 1) r)).1) =
          (fun r : Fin m₁ ↦ U.mkQ (qp.1.2 (Fin.castAdd j r)).1) := by
        ext r
        have hidx : (Fin.castAdd (j + 1) r : Fin ((m₁ + j) + 1)) =
            Fin.castSucc (Fin.castAdd j r) := by ext; rfl
        change U.mkQ (Fin.snoc (α := fun _ ↦ ↥V) qp.1.2 qp.2.2 (Fin.castAdd (j + 1) r)).1 = _
        rw [hidx, Fin.snoc_castSucc]
      have hsnoc : (fun r : Fin ((m₁ + j) + 1) ↦
            ((snocProdArrowEquiv (m₁ + j) U V qp).1 r).1 +
              ((snocProdArrowEquiv (m₁ + j) U V qp).2 r).1) =
          Fin.snoc (α := fun _ ↦ Fin m → F)
            (fun r : Fin (m₁ + j) ↦ (qp.1.1 r).1 + (qp.1.2 r).1) (qp.2.1.1 + qp.2.2.1) := by
        ext r; refine Fin.lastCases ?_ (fun s ↦ ?_) r <;> simp [snocProdArrowEquiv]
      change ¬ ((LinearIndependent F (fun r : Fin m₁ ↦ U.mkQ (qp.1.2 (Fin.castAdd j r)).1) ∧
          LinearIndependent F (fun r : Fin (m₁ + j) ↦ (qp.1.1 r).1 + (qp.1.2 r).1)) ∧
          qp.2.1.1 + qp.2.2.1 ∉
            Submodule.span F (Set.range fun r : Fin (m₁ + j) ↦ (qp.1.1 r).1 + (qp.1.2 r).1)) ↔
        ¬ (LinearIndependent F (fun r : Fin m₁ ↦
              U.mkQ ((snocProdArrowEquiv (m₁ + j) U V qp).2 (Fin.castAdd (j + 1) r)).1) ∧
          LinearIndependent F (fun r : Fin ((m₁ + j) + 1) ↦
            ((snocProdArrowEquiv (m₁ + j) U V qp).1 r).1 +
              ((snocProdArrowEquiv (m₁ + j) U V qp).2 r).1))
      rw [hcast, hsnoc, linearIndependent_snoc_iff, and_assoc]
    have hstep : ∀ p_prev : (Fin (m₁ + j) → U) × (Fin (m₁ + j) → V), goodPrefix U V p_prev →
        (Nat.card {uv : U × V // ¬ (uv.1.1 + uv.2.1 ∉
            Submodule.span F
              (Set.range fun r : Fin (m₁ + j) ↦ (p_prev.1 r).1 + (p_prev.2 r).1))} : ℝ) ≤
          (1 / (ℓ : ℝ) ^ 6) * (Nat.card (U × V) : ℝ) := by
      intro p_prev hp
      set W_prev : Submodule F (Fin m → F) :=
        Submodule.span F (Set.range fun r : Fin (m₁ + j) ↦ (p_prev.1 r).1 + (p_prev.2 r).1)
      set S_U : Submodule F U := W_prev.comap U.subtype
      have hdim_lt : (Module.finrank F S_U : ℝ) < (k : ℝ) - 6 * Real.logb q ℓ :=
        (Nat.cast_le.mpr (finrank_comap_subtype_span_le U V p_prev.1 p_prev.2 hp.1 hp.2)).trans_lt
          (hj j (Nat.lt_succ_self j))
      have hSU_card : (Nat.card S_U : ℝ) ≤ (1 / (ℓ : ℝ) ^ 6) * (Nat.card U : ℝ) := by
        rw [Module.natCard_eq_pow_finrank (K := F) (V := S_U),
          Module.natCard_eq_pow_finrank (K := F) (V := U), hU, Nat.card_eq_fintype_card]
        exact pow_le_inv_pow_six_mul_pow hq1 hℓ0 hdim_lt
      cases nonempty_fintype U; cases nonempty_fintype V; classical
      have hsum_v : Nat.card {uv : U × V // ¬ (uv.1.1 + uv.2.1 ∉ W_prev)} =
          ∑ v : V, Nat.card {u : U // u.1 + v.1 ∈ W_prev} := by
        simp only [not_not, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
        rw [Fintype.sum_prod_type_right]
      calc (Nat.card {uv : U × V // ¬ (uv.1.1 + uv.2.1 ∉ W_prev)} : ℝ)
          = ∑ v : V, (Nat.card {u : U // u.1 + v.1 ∈ W_prev} : ℝ) := by rw [hsum_v, Nat.cast_sum]
        _ ≤ ∑ _v : V, (Nat.card S_U : ℝ) :=
            Finset.sum_le_sum fun v _ ↦ by exact_mod_cast natCard_add_mem_span_le U W_prev v.1
        _ = (Nat.card V : ℝ) * (Nat.card S_U : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
        _ ≤ (Nat.card V : ℝ) * ((1 / (ℓ : ℝ) ^ 6) * (Nat.card U : ℝ)) :=
            mul_le_mul_of_nonneg_left hSU_card (by positivity)
        _ = (1 / (ℓ : ℝ) ^ 6) * (Nat.card (U × V) : ℝ) := by rw [Nat.card_prod, Nat.cast_mul]; ring
    have hcomb := natCard_subtype_not_and_le
      (α := (Fin (m₁ + j) → U) × (Fin (m₁ + j) → V)) (β := U × V) (goodPrefix U V)
      (fun p_prev uv ↦ uv.1.1 + uv.2.1 ∉
        Submodule.span F (Set.range fun r : Fin (m₁ + j) ↦ (p_prev.1 r).1 + (p_prev.2 r).1))
      (by positivity) (ih fun r hr ↦ hj r (Nat.lt_succ_of_lt hr)) hstep
    rw [hcard_eq]
    calc (Nat.card {qp : ((Fin (m₁ + j) → U) × (Fin (m₁ + j) → V)) × (U × V) //
            ¬ (goodPrefix U V qp.1 ∧ qp.2.1.1 + qp.2.2.1 ∉
                Submodule.span F (Set.range fun r : Fin (m₁ + j) ↦
                  (qp.1.1 r).1 + (qp.1.2 r).1))} : ℝ)
        ≤ (((m₁ + j : ℕ) : ℝ) / (ℓ : ℝ) ^ 6 + 1 / (ℓ : ℝ) ^ 6) *
            (Nat.card (((Fin (m₁ + j) → U) × (Fin (m₁ + j) → V)) × (U × V)) : ℝ) := hcomb
      _ = (((m₁ + (j + 1) : ℕ) : ℝ) / (ℓ : ℝ) ^ 6) *
            (Nat.card ((Fin (m₁ + (j + 1)) → U) × (Fin (m₁ + (j + 1)) → V)) : ℝ) := by
          have hcard_snoc : Nat.card (((Fin (m₁ + j) → U) × (Fin (m₁ + j) → V)) × (U × V)) =
              Nat.card ((Fin (m₁ + (j + 1)) → U) × (Fin (m₁ + (j + 1)) → V)) := by
            rw [← Nat.add_assoc]; exact Nat.card_congr (snocProdArrowEquiv (m₁ + j) U V)
          rw [hcard_snoc, ← Nat.add_assoc, Nat.cast_add (m₁ + j) 1, Nat.cast_one, add_div]

/-- Failure-count upper bound for linear independence of the first $m_1 + m_2$ row sums
$x_i + w_i$ with uniform rows $x_i \in U$ and $w_i \in V$: when $i + \dim(U \cap V) <
t - 6 \log_{|F|} \ell$ for $i < m_1$ and $j < k - 6 \log_{|F|} \ell$ for $j < m_2$, the fraction
of failing row pairs $(x, w)$ is at most $(t + n) / \ell^6$. -/
theorem natCard_not_linearIndependent_prefix_sum_le {F : Type*} [Field F] [Fintype F]
    {n m k t ℓ m₁ m₂ : ℕ} (hℓ0 : 0 < ℓ) (hm₁₂ : m₁ + m₂ ≤ n)
    (U V : Submodule F (Fin m → F)) (hU : Module.finrank F U = k) (hV : Module.finrank F V = t)
    (hm₁ : ∀ i < m₁,
      ((i + Module.finrank F ↥(U ⊓ V) : ℕ) : ℝ) < (t : ℝ) - 6 * Real.logb (Fintype.card F) ℓ)
    (hm₂ : ∀ j < m₂, (j : ℝ) < (k : ℝ) - 6 * Real.logb (Fintype.card F) ℓ) :
    (Nat.card {p : (Fin n → U) × (Fin n → V) //
        ¬ LinearIndependent F (fun i : Fin (m₁ + m₂) ↦
          (p.1 (Fin.castLE hm₁₂ i)).1 + (p.2 (Fin.castLE hm₁₂ i)).1)} : ℝ) ≤
      (((t : ℝ) + (n : ℝ)) / (ℓ : ℝ) ^ 6) * (Nat.card ((Fin n → U) × (Fin n → V)) : ℝ) := by
  set r₀ : ℕ := m₁ + m₂
  let eU := prefixRestArrowEquiv hm₁₂ U; let eV := prefixRestArrowEquiv hm₁₂ V
  let eSplit : ((Fin r₀ → U) × (Fin r₀ → V)) × ((Fin (n - r₀) → U) × (Fin (n - r₀) → V)) ≃
      (Fin n → U) × (Fin n → V) :=
    { toFun := fun p ↦ (eU (p.1.1, p.2.1), eV (p.1.2, p.2.2))
      invFun := fun f ↦ (((eU.symm f.1).1, (eV.symm f.2).1), ((eU.symm f.1).2, (eV.symm f.2).2))
      left_inv := fun ⟨⟨x₁, w₁⟩, ⟨x₂, w₂⟩⟩ ↦ by simp [eU, eV]
      right_inv := fun ⟨x, w⟩ ↦ by simp [eU, eV] }
  have hcard_eq : Nat.card {p : (Fin n → U) × (Fin n → V) //
        ¬ LinearIndependent F (fun i : Fin r₀ ↦
          (p.1 (Fin.castLE hm₁₂ i)).1 + (p.2 (Fin.castLE hm₁₂ i)).1)} =
      Nat.card {p : (Fin r₀ → U) × (Fin r₀ → V) //
        ¬ LinearIndependent F (fun i : Fin r₀ ↦ (p.1 i).1 + (p.2 i).1)} *
        Nat.card ((Fin (n - r₀) → U) × (Fin (n - r₀) → V)) := by
    rw [← Nat.card_prod]; symm
    calc Nat.card ({p : (Fin r₀ → U) × (Fin r₀ → V) //
              ¬ LinearIndependent F (fun i : Fin r₀ ↦ (p.1 i).1 + (p.2 i).1)} ×
            ((Fin (n - r₀) → U) × (Fin (n - r₀) → V)))
        = Nat.card {qp : ((Fin r₀ → U) × (Fin r₀ → V)) × ((Fin (n - r₀) → U) × (Fin (n - r₀) → V))
            // ¬ LinearIndependent F (fun i : Fin r₀ ↦ (qp.1.1 i).1 + (qp.1.2 i).1)} :=
          Nat.card_congr ⟨fun ⟨⟨p₁, hp₁⟩, p₂⟩ ↦ ⟨(p₁, p₂), hp₁⟩,
            fun ⟨⟨p₁, p₂⟩, hp₁⟩ ↦ (⟨p₁, hp₁⟩, p₂), fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
      _ = Nat.card {p : (Fin n → U) × (Fin n → V) //
            ¬ LinearIndependent F (fun i : Fin r₀ ↦
              (p.1 (Fin.castLE hm₁₂ i)).1 + (p.2 (Fin.castLE hm₁₂ i)).1)} :=
          natCard_subtype_congr_equiv eSplit _ _ fun qp ↦ by
            have hfun : (fun i : Fin r₀ ↦ ((eSplit qp).1 (Fin.castLE hm₁₂ i)).1 +
                  ((eSplit qp).2 (Fin.castLE hm₁₂ i)).1) =
                (fun i : Fin r₀ ↦ (qp.1.1 i).1 + (qp.1.2 i).1) :=
              funext fun i ↦ by simp [eSplit, eU, eV, prefixRestArrowEquiv_castLE]
            rw [hfun]
  have hsub_le : Nat.card {p : (Fin r₀ → U) × (Fin r₀ → V) //
        ¬ LinearIndependent F (fun i : Fin r₀ ↦ (p.1 i).1 + (p.2 i).1)} ≤
      Nat.card {p : (Fin r₀ → U) × (Fin r₀ → V) // ¬ goodPrefix U V p} :=
    Nat.card_le_card_of_injective (fun p ↦ ⟨p.1, fun h ↦ p.2 h.2⟩)
      (fun _ _ h ↦ Subtype.ext (congrArg (fun z : {p // ¬ goodPrefix U V p} ↦ z.1) h))
  have hpref_le : (Nat.card {p : (Fin r₀ → U) × (Fin r₀ → V) //
        ¬ LinearIndependent F (fun i : Fin r₀ ↦ (p.1 i).1 + (p.2 i).1)} : ℝ) ≤
      ((r₀ : ℝ) / (ℓ : ℝ) ^ 6) * (Nat.card ((Fin r₀ → U) × (Fin r₀ → V)) : ℝ) :=
    (Nat.cast_le.mpr hsub_le).trans (natCard_not_goodPrefix_le hℓ0 U V hU hV hm₁ hm₂)
  have hr₀_le : ((r₀ : ℝ) / (ℓ : ℝ) ^ 6) ≤ ((t : ℝ) + (n : ℝ)) / (ℓ : ℝ) ^ 6 := by
    have hn : (r₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm₁₂
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) t]) (by positivity)
  have hcard_tot : Nat.card ((Fin n → U) × (Fin n → V)) =
      Nat.card ((Fin r₀ → U) × (Fin r₀ → V)) *
        Nat.card ((Fin (n - r₀) → U) × (Fin (n - r₀) → V)) := by
    rw [← Nat.card_prod, Nat.card_congr eSplit]
  rw [hcard_eq, Nat.cast_mul, hcard_tot, Nat.cast_mul]
  calc (Nat.card {p : (Fin r₀ → U) × (Fin r₀ → V) //
          ¬ LinearIndependent F (fun i : Fin r₀ ↦ (p.1 i).1 + (p.2 i).1)} : ℝ) *
          (Nat.card ((Fin (n - r₀) → U) × (Fin (n - r₀) → V)) : ℝ)
      ≤ (((r₀ : ℝ) / (ℓ : ℝ) ^ 6) * (Nat.card ((Fin r₀ → U) × (Fin r₀ → V)) : ℝ)) *
          (Nat.card ((Fin (n - r₀) → U) × (Fin (n - r₀) → V)) : ℝ) :=
        mul_le_mul_of_nonneg_right hpref_le (by positivity)
    _ ≤ ((((t : ℝ) + (n : ℝ)) / (ℓ : ℝ) ^ 6) * (Nat.card ((Fin r₀ → U) × (Fin r₀ → V)) : ℝ)) *
          (Nat.card ((Fin (n - r₀) → U) × (Fin (n - r₀) → V)) : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hr₀_le (by positivity)) (by positivity)
    _ = (((t : ℝ) + (n : ℝ)) / (ℓ : ℝ) ^ 6) *
          ((Nat.card ((Fin r₀ → U) × (Fin r₀ → V)) : ℝ) *
            (Nat.card ((Fin (n - r₀) → U) × (Fin (n - r₀) → V)) : ℝ)) := by ring

/-- Deterministic deduction of the refined three-condition bounds on $\mathrm{rank}(X + W)$,
$\dim_F(\mathrm{row}(X) \cap \mathrm{row}(X + W))$, and their difference whenever
$\mathrm{row}(X) = U$, $\mathrm{row}(W) = V$, $\dim_F(U \cap V) \in [\delta, \delta + w_1]$, and
the first $r_0 \ge r - w_2$ rows of $X + W$ are linearly independent. -/
theorem refined_bounds_of_rowSpace_eq_and_linearIndependent {F : Type*} [Field F]
    {n m k t r₀ : ℕ} (hk : k ≤ min n m) (ht : t ≤ min n m) (hr₀ : r₀ ≤ n)
    {U V : Submodule F (Fin m → F)} (hU : Module.finrank F U = k) (hV : Module.finrank F V = t)
    {X W : Matrix (Fin n) (Fin m) F} (hX : rowSpace X = U) (hW : rowSpace W = V) {w1 w2 : ℝ}
    (hz : (Module.finrank F ↥(U ⊓ V) : ℝ) ∈
      Set.Icc ((k + t - m : ℕ) : ℝ) (((k + t - m : ℕ) : ℝ) + w1))
    (hr₀_ge : ((min (t + k) (min n m) : ℕ) : ℝ) - w2 ≤ (r₀ : ℝ))
    (hli : LinearIndependent F (fun i : Fin r₀ ↦ (X + W).row (Fin.castLE hr₀ i))) :
    let δ : ℕ := k + t - m
    let r : ℕ := min (t + k) (min n m)
    let s : ℕ := min k (n - (t - δ))
    (((X + W).rank : ℝ) ∈ Set.Icc ((r : ℝ) - w2) (r : ℝ)) ∧
      ((Module.finrank F ↥(rowSpace X ⊓ rowSpace (X + W)) : ℝ) ∈
        Set.Icc ((s : ℝ) - w2) ((s : ℝ) + w1)) ∧
      (((X + W).rank : ℝ) - (Module.finrank F ↥(rowSpace X ⊓ rowSpace (X + W)) : ℝ)) ∈
        Set.Icc (((t - δ : ℕ) : ℝ) - w1) ((t - δ : ℕ) : ℝ) := by
  intro δ r s
  have hkm : k ≤ m := hk.trans (Nat.min_le_right n m)
  have htn : t ≤ n := ht.trans (Nat.min_le_left n m)
  have hrs_r : ((t - δ : ℕ) : ℝ) + (s : ℝ) = (r : ℝ) := by
    exact_mod_cast sub_delta_add_min_eq_min hkm htn
  have htδ_r : ((t - δ : ℕ) : ℝ) = (t : ℝ) - (δ : ℝ) := Nat.cast_sub (by omega)
  set z : ℕ := Module.finrank F ↥(U ⊓ V); set r' : ℕ := (X + W).rank
  set s' : ℕ := Module.finrank F ↥(rowSpace X ⊓ rowSpace (X + W))
  have hr'_lo : r₀ ≤ r' := by
    have hspan_eq : Module.finrank F
        (Submodule.span F (Set.range fun i : Fin r₀ ↦ (X + W).row (Fin.castLE hr₀ i))) = r₀ :=
      (finrank_span_eq_card hli).trans (Fintype.card_fin r₀)
    have hmono := Submodule.finrank_mono (R := F) (Submodule.span_mono
      (show Set.range (fun i : Fin r₀ ↦ (X + W).row (Fin.castLE hr₀ i)) ⊆
        Set.range (X + W).row from fun _ ⟨i, hi⟩ ↦ ⟨Fin.castLE hr₀ i, hi⟩))
    rw [hspan_eq, ← rowSpace_eq_span_row, finrank_rowSpace] at hmono; exact hmono
  have hr'_hi : r' ≤ r := by
    have hadd_le : r' ≤ t + k := by
      have h1 := Submodule.finrank_mono (rowSpace_add_le X W)
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq U V
      rw [finrank_rowSpace, hX, hW] at h1; rw [hU, hV] at h2; omega
    have hn_le : r' ≤ n := (X + W).rank_le_height; have hm_le : r' ≤ m := (X + W).rank_le_width
    omega
  have hr'_mem : (r' : ℝ) ∈ Set.Icc ((r : ℝ) - w2) (r : ℝ) :=
    ⟨hr₀_ge.trans (by exact_mod_cast hr'_lo), by exact_mod_cast hr'_hi⟩
  have hdiff_nat : r' + z = t + s' := by
    have hsup1 := Submodule.finrank_sup_add_finrank_inf_eq (rowSpace X) (rowSpace (X + W))
    have hsup2 := Submodule.finrank_sup_add_finrank_inf_eq U V
    have hinf_eq : Module.finrank F ↥(U ⊓ rowSpace (X + W)) = s' := by rw [← hX]
    rw [sup_rowSpace_add_right, hX, hW, hU, finrank_rowSpace, hinf_eq] at hsup1
    rw [hU, hV] at hsup2; omega
  have hdiff_r : (r' : ℝ) - (s' : ℝ) = (t : ℝ) - (z : ℝ) := by
    have : (r' : ℝ) + (z : ℝ) = (t : ℝ) + (s' : ℝ) := by exact_mod_cast hdiff_nat
    linarith
  rcases hz with ⟨hz_lo, hz_hi⟩
  refine ⟨hr'_mem, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hr'_mem.1, hr'_mem.2]

end SequentialRowIndependence

end Papers.arxiv_2210_14100

end
