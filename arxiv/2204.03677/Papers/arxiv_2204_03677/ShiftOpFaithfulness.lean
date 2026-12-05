module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Martin Vrabec, "Bispectrality
   of $AG_2$ Calogero-Moser-Sutherland system", arXiv:2204.03677 (v1),
   https://arxiv.org/abs/2204.03677, DOI: https://doi.org/10.1007/s11040-022-09440-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03677.BakerAkhiezerAxioms
public import Papers.arxiv_2204_03677.PDOActionPoly
public import Papers.arxiv_2204_03677.RationalShiftOp
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Faithfulness of Rational Shift Operators on Modified Baker–Akhiezer Functions

This module establishes, under standard Lean axioms, that the rational shift algebra
`RationalShiftOp n` acts faithfully on any modified multi-dimensional Baker–Akhiezer function
$\psi(z, x)$ across the regular Calogero–Moser–Sutherland domain `cfg.regularLocus`, both in the
algebraic rational-exponential representation `applyRatExp` and in the analytic continuation
`applyEntire` for operators with linear-factor denominators.

## Main declarations

* `homogeneousComponent_taylor_of_totalDegree_le`: polynomial translation `MvPolynomial.taylor τ`
  preserves the degree-`d` homogeneous component of any polynomial of total degree `≤ d`.
* `eq_zero_of_applyRatExp_bakerAkhiezer_eq_zero`: if a rational shift operator `D` annihilates
  `bakerAkhiezerPoly cfg ψ x` under `applyRatExp D x` for every `x ∈ cfg.regularLocus`, then
  `D = 0`.
* `eq_zero_of_applyEntire_bakerAkhiezer_eq_zero`, `ext_of_applyEntire_bakerAkhiezer_eq`:
  faithfulness and operator extensionality of `applyEntire` on `z ↦ ψ z x` across
  `x ∈ cfg.regularLocus` for shift operators satisfying `HasLinearFactorDenominators`.

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`):

* Section 5 & Section 6 ( and Remark on
  commutativity of difference operators, lines 1001–1006, 1344–1348):
  `eq_zero_of_applyRatExp_bakerAkhiezer_eq_zero`,
  `eq_zero_of_applyEntire_bakerAkhiezer_eq_zero`, `ext_of_applyEntire_bakerAkhiezer_eq`.

## Formalization notes

None.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2204_03677

/-! ### 1. Top Homogeneous Component Invariance Under Polynomial Translation -/

private lemma totalDegree_C_mul_le {n : ℕ} (c : ℂ) (q : MvPolynomial (Fin n) ℂ) :
    (MvPolynomial.C c * q).totalDegree ≤ q.totalDegree := by
  rw [← MvPolynomial.smul_eq_C_mul]
  exact MvPolynomial.totalDegree_smul_le c q

private lemma homogeneousComponent_mul_of_totalDegree_le {n : ℕ}
    {q₁ q₂ : MvPolynomial (Fin n) ℂ} {d₁ d₂ : ℕ}
    (hq₁ : q₁.totalDegree ≤ d₁) (hq₂ : q₂.totalDegree ≤ d₂) :
    (q₁ * q₂).homogeneousComponent (d₁ + d₂) =
      q₁.homogeneousComponent d₁ * q₂.homogeneousComponent d₂ := by
  ext μ
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  split_ifs with hμ
  · refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hdeg_sum : ab.1.degree + ab.2.degree = μ.degree := by
      rw [← map_add, Finset.mem_antidiagonal.mp hab]
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    by_cases h1 : q₁.coeff ab.1 = 0
    · simp [h1]
    · by_cases h2 : q₂.coeff ab.2 = 0
      · simp [h2]
      · have hle1 : ab.1.degree ≤ d₁ := by
          rw [Finsupp.degree_apply]
          exact (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h1)).trans hq₁
        have hle2 : ab.2.degree ≤ d₂ := by
          rw [Finsupp.degree_apply]
          exact (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h2)).trans hq₂
        have heq1 : ab.1.degree = d₁ := by omega
        have heq2 : ab.2.degree = d₂ := by omega
        simp [heq1, heq2]
  · symm
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hdeg_sum : ab.1.degree + ab.2.degree = μ.degree := by
      rw [← map_add, Finset.mem_antidiagonal.mp hab]
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    split_ifs with h1 h2
    · omega
    all_goals simp

private lemma taylor_X_eq {n : ℕ} (τ : Fin n → ℂ) (i : Fin n) :
    MvPolynomial.taylor τ (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (τ i) :=
  MvPolynomial.funext fun z ↦ by simp [add_comm]

private lemma taylor_X_pow_deg_and_top {n : ℕ} (τ : Fin n → ℂ) (i : Fin n) (k : ℕ) :
    ((MvPolynomial.X i + MvPolynomial.C (τ i)) ^ k).totalDegree ≤ k ∧
      ((MvPolynomial.X i + MvPolynomial.C (τ i)) ^ k).homogeneousComponent k =
        MvPolynomial.X i ^ k := by
  have h1_deg : (MvPolynomial.X i + MvPolynomial.C (τ i) : MvPolynomial (Fin n) ℂ).totalDegree ≤
      1 :=
    (MvPolynomial.totalDegree_add _ _).trans
      (max_le (MvPolynomial.isHomogeneous_X ℂ i).totalDegree_le (by simp))
  have h1_top : (MvPolynomial.X i + MvPolynomial.C (τ i) :
      MvPolynomial (Fin n) ℂ).homogeneousComponent 1 = MvPolynomial.X i := by
    rw [map_add, MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X ℂ i),
      MvPolynomial.homogeneousComponent_eq_zero 1 _ (by simp), add_zero]
  induction k with
  | zero =>
    simp [MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_one (Fin n) ℂ)]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    refine ⟨(MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ih.1 h1_deg), ?_⟩
    rw [homogeneousComponent_mul_of_totalDegree_le ih.1 h1_deg, ih.2, h1_top]

private lemma homogeneousComponent_taylor_monomial {n : ℕ} (τ : Fin n → ℂ) (m : Fin n →₀ ℕ)
    (c : ℂ) :
    (MvPolynomial.taylor τ (MvPolynomial.monomial m c)).homogeneousComponent m.degree =
      MvPolynomial.monomial m c := by
  have hprod : ∀ s : Finset (Fin n),
      (∏ i ∈ s, (MvPolynomial.X i + MvPolynomial.C (τ i)) ^ m i).totalDegree ≤
        ∑ i ∈ s, m i ∧
      (∏ i ∈ s, (MvPolynomial.X i + MvPolynomial.C (τ i)) ^ m i).homogeneousComponent
        (∑ i ∈ s, m i) = ∏ i ∈ s, MvPolynomial.X i ^ m i := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp [MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_one (Fin n) ℂ)]
    | insert i s hi ih =>
      obtain ⟨hd_i, ht_i⟩ := taylor_X_pow_deg_and_top τ i (m i)
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
      exact ⟨(MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hd_i ih.1),
        by rw [homogeneousComponent_mul_of_totalDegree_le hd_i ih.1, ht_i, ih.2]⟩
  have hm_eq : MvPolynomial.monomial m c =
      MvPolynomial.C c * ∏ i : Fin n, MvPolynomial.X i ^ m i := by
    rw [MvPolynomial.monomial_eq,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun i _ ↦ pow_zero _)]
  have htaylor_C : MvPolynomial.taylor τ (MvPolynomial.C c) = MvPolynomial.C c :=
    MvPolynomial.funext fun z ↦ by simp
  rw [hm_eq, map_mul, htaylor_C, map_prod, MvPolynomial.homogeneousComponent_C_mul,
    Finsupp.degree_eq_sum]
  simp_rw [map_pow, taylor_X_eq]
  rw [(hprod Finset.univ).2]

/-- Polynomial translation `MvPolynomial.taylor τ` fixes the degree-`d` homogeneous component of
any polynomial `R` of total degree `≤ d`. -/
theorem homogeneousComponent_taylor_of_totalDegree_le {n : ℕ} (τ : Fin n → ℂ)
    {R : MvPolynomial (Fin n) ℂ} {d : ℕ} (hR : R.totalDegree ≤ d) :
    (MvPolynomial.taylor τ R).homogeneousComponent d = R.homogeneousComponent d := by
  conv_lhs => rw [R.as_sum]
  conv_rhs => rw [R.as_sum]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m.degree ≤ d := by
    rw [Finsupp.degree_apply]
    exact (MvPolynomial.le_totalDegree hm).trans hR
  rcases eq_or_lt_of_le hm_le with rfl | hlt
  · rw [homogeneousComponent_taylor_monomial τ m (R.coeff m),
      MvPolynomial.homogeneousComponent_eq_self
        (MvPolynomial.isHomogeneous_monomial (R.coeff m) (rfl : m.degree = m.degree))]
  · have htd_mon : (MvPolynomial.monomial m (R.coeff m)).totalDegree < d := by
      refine (MvPolynomial.totalDegree_monomial_le _ _).trans_lt ?_
      simpa only [Finsupp.sum, id_eq, ← Finsupp.degree_apply] using hlt
    have htd_tay : (MvPolynomial.taylor τ (MvPolynomial.monomial m (R.coeff m))).totalDegree < d :=
      by rwa [totalDegree_taylor_eq]
    rw [MvPolynomial.homogeneousComponent_eq_zero d _ htd_tay,
      MvPolynomial.homogeneousComponent_eq_zero d _ htd_mon]

/-! ### 2. Exponential Linear Independence and Faithfulness of `RationalShiftOp` -/

private lemma exp_inj_of_norm_sub_lt_two_pi {z₁ z₂ : ℂ}
    (hlt : ‖z₁ - z₂‖ < 2 * Real.pi) (hexp : Complex.exp z₁ = Complex.exp z₂) :
    z₁ = z₂ := by
  have hexp1 : Complex.exp (z₁ - z₂) = 1 := by
    rw [Complex.exp_sub, hexp, div_self (Complex.exp_ne_zero z₂)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Int.cast_zero, zero_mul] at hk
    exact sub_eq_zero.mp hk
  · exfalso
    have hnorm : ‖z₁ - z₂‖ = |(k : ℝ)| * (2 * Real.pi) := by
      rw [hk, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have hge : 2 * Real.pi ≤ ‖z₁ - z₂‖ := by rw [hnorm]; nlinarith [Real.pi_pos]
    linarith

private lemma exp_natCast_mul (z : ℂ) (k : ℕ) :
    Complex.exp ((k : ℂ) * z) = Complex.exp z ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, Complex.exp_add, ih, pow_succ]

private lemma eq_zero_of_forall_sum_exp_bilinPair_eq_zero {n : ℕ}
    (S : Finset (Fin n → ℂ)) {c : (Fin n → ℂ) → ℂ}
    (hall : ∀ x : Fin n → ℂ, ∑ τ ∈ S, c τ * Complex.exp (bilinPair τ x) = 0)
    {τ₀ : Fin n → ℂ} (hτ₀ : τ₀ ∈ S) : c τ₀ = 0 := by
  classical
  by_contra hc₀
  let pairs : Finset ((Fin n → ℂ) × (Fin n → ℂ)) := (S ×ˢ S).filter fun p ↦ p.1 ≠ p.2
  have hdense := dense_compl_finset_hyperplanes pairs (fun p ↦ p.1 - p.2) (fun _ ↦ 0)
    (fun p hp ↦ sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
  obtain ⟨v, hv⟩ := hdense.nonempty
  have hv_sep : ∀ τ₁ ∈ S, ∀ τ₂ ∈ S, τ₁ ≠ τ₂ → bilinPair τ₁ v ≠ bilinPair τ₂ v := by
    intro τ₁ h₁ τ₂ h₂ hne heq
    have hp : (τ₁, τ₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₁, h₂⟩, hne⟩
    exact hv (τ₁, τ₂) hp (by rw [bilinPair_sub_left, heq, sub_self])
  let M : ℝ := 1 + ∑ τ ∈ S, ‖bilinPair τ v‖
  have hsum_nn : 0 ≤ ∑ τ ∈ S, ‖bilinPair τ v‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  have hM_le : ∀ τ ∈ S, ‖bilinPair τ v‖ ≤ M := fun τ hτ ↦ by
    have hle : ‖bilinPair τ v‖ ≤ ∑ σ ∈ S, ‖bilinPair σ v‖ :=
      Finset.single_le_sum (f := fun σ ↦ ‖bilinPair σ v‖) (fun _ _ ↦ norm_nonneg _) hτ
    dsimp only [M]; linarith
  let t : ℝ := Real.pi / (2 * M)
  have ht_pos : 0 < t := div_pos Real.pi_pos (by positivity)
  let u : Fin n → ℂ := (t : ℂ) • v
  have hu_norm : ∀ τ ∈ S, ‖bilinPair τ u‖ ≤ Real.pi / 2 := fun τ hτ ↦ by
    rw [bilinPair_smul_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    calc t * ‖bilinPair τ v‖ ≤ t * M := mul_le_mul_of_nonneg_left (hM_le τ hτ) ht_pos.le
      _ = Real.pi / 2 := by dsimp only [t]; field_simp [hM_pos.ne']
  let m := Fintype.card ↥S
  let e : Fin m ≃ ↥S := (Fintype.equivFin ↥S).symm
  let w : Fin m → ℂ := fun i ↦ Complex.exp (bilinPair (e i).1 u)
  have hw_inj : Function.Injective w := by
    intro i j hij
    have hlt : ‖bilinPair (e i).1 u - bilinPair (e j).1 u‖ < 2 * Real.pi := by
      calc ‖bilinPair (e i).1 u - bilinPair (e j).1 u‖
          ≤ ‖bilinPair (e i).1 u‖ + ‖bilinPair (e j).1 u‖ := norm_sub_le _ _
        _ ≤ Real.pi / 2 + Real.pi / 2 := add_le_add (hu_norm _ (e i).2) (hu_norm _ (e j).2)
        _ < 2 * Real.pi := by linarith [Real.pi_pos]
    have hpair_eq := exp_inj_of_norm_sub_lt_two_pi hlt hij
    simp only [u, bilinPair_smul_right] at hpair_eq
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hv_eq := mul_left_cancel₀ ht_ne hpair_eq
    by_contra hne
    have hval_ne : (e i).1 ≠ (e j).1 := fun hsub ↦ hne (e.injective (Subtype.ext hsub))
    exact hv_sep (e i).1 (e i).2 (e j).1 (e j).2 hval_ne hv_eq
  let cVec : Fin m → ℂ := fun i ↦ c (e i).1
  have hcVec_ne : cVec ≠ 0 := by
    intro h0
    have hi₀ := congrFun h0 (e.symm ⟨τ₀, hτ₀⟩)
    simp only [cVec, Equiv.apply_symm_apply, Pi.zero_apply] at hi₀
    exact hc₀ hi₀
  have hmulVec : Matrix.mulVec (Matrix.vandermonde w).transpose cVec = 0 := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    have hev := hall ((k.1 : ℂ) • u)
    rw [← Finset.sum_coe_sort S, ← e.sum_comp] at hev
    rw [← hev]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [w, cVec, bilinPair_smul_right, exp_natCast_mul]
    ring
  have hdet0 : ((Matrix.vandermonde w).transpose).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨cVec, hcVec_ne, hmulVec⟩
  rw [Matrix.det_transpose] at hdet0
  exact (Matrix.det_vandermonde_ne_zero_iff.mpr hw_inj) hdet0

/-- **Faithfulness of `RationalShiftOp` on Baker–Akhiezer polynomials (`applyRatExp`)**: if a
rational shift operator `D : RationalShiftOp n` satisfies
`applyRatExp D x (algebraMap (bakerAkhiezerPoly cfg ψ x)) = 0` for every `x ∈ cfg.regularLocus`,
then `D = 0`. -/
theorem eq_zero_of_applyRatExp_bakerAkhiezer_eq_zero {n : ℕ} (cfg : RootConfig n)
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ)
    (hU : cfg.regularLocus.Nonempty) {D : RationalShiftOp n}
    (hzero : ∀ x ∈ cfg.regularLocus,
      applyRatExp D x
        (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (bakerAkhiezerPoly cfg ψ x)) = 0) :
    D = 0 := by
  by_contra hD_ne
  have hS_ne : D.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hD_ne
    ext τ
    rw [RationalShiftOp.coeff_zero]
    exact D.coeff_eq_zero_of_notMem_support (by simp [hemp])
  obtain ⟨Q, N, hQ_ne, hN_clear⟩ := exists_commonDenom D
  have hQ_map_ne : algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q ≠ 0 :=
    (map_ne_zero_iff _
      (IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (RatFuncn n))).mpr hQ_ne
  have hN_ne : ∀ τ ∈ D.support, N τ ≠ 0 := fun τ hτ hN0 ↦ by
    have hmul := hN_clear τ
    rw [hN0, map_zero] at hmul
    exact mul_ne_zero (RationalShiftOp.mem_support_iff.mp hτ) hQ_map_ne hmul
  obtain ⟨τ₀, hτ₀, hK_max⟩ := D.support.exists_max_image (fun τ ↦ (N τ).totalDegree) hS_ne
  let K := (N τ₀).totalDegree
  have hhom_ne : (N τ₀).homogeneousComponent K ≠ 0 :=
    MvPolynomial.homogeneousComponent_totalDegree_ne_zero (N τ₀) (hN_ne τ₀ hτ₀)
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀ : Fin n →₀ ℕ, ((N τ₀).homogeneousComponent K).coeff μ₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hhom_ne (MvPolynomial.ext _ _ fun μ ↦ by simp [hall μ])
  let P := bakerAkhiezerPoly cfg ψ
  have hpoly_zero : ∀ x ∈ cfg.regularLocus,
      ∑ τ ∈ D.support,
        MvPolynomial.C (Complex.exp (bilinPair τ x)) * N τ * MvPolynomial.taylor τ (P x) = 0 := by
    intro x hx
    apply IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (RatFuncn n)
    rw [map_zero, map_sum]
    have h0 := congrArg (· * algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) Q) (hzero x hx)
    rw [zero_mul, applyRatExp_def, Finset.sum_mul] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [map_mul, map_mul, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin n) ℂ) (RatFuncn n),
      ← hN_clear τ, ← shiftRatFunc_algebraMap]
    ring
  have hsum_exp_reg : ∀ x ∈ cfg.regularLocus,
      ∑ τ ∈ D.support,
        ((N τ).homogeneousComponent K).coeff μ₀ * Complex.exp (bilinPair τ x) = 0 := by
    intro x hx
    have htop := congrArg (MvPolynomial.homogeneousComponent (K + cfg.degSum)) (hpoly_zero x hx)
    rw [map_zero, map_sum] at htop
    have hterm : ∀ τ ∈ D.support,
        (MvPolynomial.C (Complex.exp (bilinPair τ x)) * N τ *
          MvPolynomial.taylor τ (P x)).homogeneousComponent (K + cfg.degSum) =
        (MvPolynomial.C (Complex.exp (bilinPair τ x)) * (N τ).homogeneousComponent K) *
          cfg.topHomogeneous := by
      intro τ hτ
      have hd1 : (MvPolynomial.C (Complex.exp (bilinPair τ x)) * N τ).totalDegree ≤ K :=
        (totalDegree_C_mul_le _ _).trans (hK_max τ hτ)
      have hd2 : (MvPolynomial.taylor τ (P x)).totalDegree ≤ cfg.degSum := by
        rw [totalDegree_taylor_eq]
        exact bakerAkhiezerPoly_totalDegree_le hψ hx
      rw [homogeneousComponent_mul_of_totalDegree_le hd1 hd2,
        MvPolynomial.homogeneousComponent_C_mul,
        homogeneousComponent_taylor_of_totalDegree_le τ (bakerAkhiezerPoly_totalDegree_le hψ hx),
        bakerAkhiezerPoly_homogeneousComponent hψ hx]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul] at htop
    have hlead0 : (∑ τ ∈ D.support,
        MvPolynomial.C (Complex.exp (bilinPair τ x)) * (N τ).homogeneousComponent K) = 0 :=
      (mul_eq_zero.mp htop).resolve_right cfg.topHomogeneous_ne_zero
    have hc0 : (∑ τ ∈ D.support,
        MvPolynomial.C (Complex.exp (bilinPair τ x)) *
          (N τ).homogeneousComponent K).coeff μ₀ = 0 := by
      rw [hlead0]; rfl
    rw [MvPolynomial.coeff_sum] at hc0
    rw [← hc0]
    exact Finset.sum_congr rfl fun τ _ ↦ by rw [MvPolynomial.coeff_C_mul, mul_comm]
  let F : (Fin n → ℂ) → ℂ := fun x ↦
    ∑ τ ∈ D.support, ((N τ).homogeneousComponent K).coeff μ₀ * Complex.exp (bilinPair τ x)
  have hF_anal : AnalyticOnNhd ℂ F Set.univ := fun x _ ↦
    Finset.analyticAt_fun_sum D.support fun τ _ ↦
      analyticAt_const.mul ((analyticOnNhd_bilinPair_right τ).cexp x (mem_univ x))
  obtain ⟨x₀, hx₀⟩ := hU
  have hF_ev : F =ᶠ[𝓝 x₀] 0 :=
    Filter.eventually_of_mem (cfg.isOpen_regularLocus.mem_nhds hx₀) fun x hx ↦ hsum_exp_reg x hx
  have hF_all : EqOn F 0 Set.univ :=
    hF_anal.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ x₀) hF_ev
  exact hμ₀ (eq_zero_of_forall_sum_exp_bilinPair_eq_zero D.support
    (fun x ↦ hF_all (mem_univ x)) hτ₀)

private lemma continuous_eval_mvPoly {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    Continuous (fun z : Fin n → ℂ ↦ MvPolynomial.eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (continuous_apply i)

/-- **Faithfulness of `applyEntire` on modified Baker–Akhiezer functions**: if
`D : RationalShiftOp n` has linear-factor denominators and for every `x ∈ cfg.regularLocus`,
`D` has entire application to `z ↦ ψ z x` with `applyEntire D (fun z ↦ ψ z x) = 0`, then
`D = 0`. -/
theorem eq_zero_of_applyEntire_bakerAkhiezer_eq_zero {n : ℕ} (cfg : RootConfig n)
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ)
    {D : RationalShiftOp n} (hD : HasLinearFactorDenominators D)
    (hent : ∀ x ∈ cfg.regularLocus, HasEntireApplication D (fun z ↦ ψ z x))
    (hzero : ∀ x ∈ cfg.regularLocus, applyEntire D (fun z ↦ ψ z x) = 0) :
    D = 0 := by
  refine eq_zero_of_applyRatExp_bakerAkhiezer_eq_zero cfg hψ cfg.regularLocus_nonempty
    fun x hx ↦ ?_
  have hψ_eq : (fun z ↦ ψ z x) =
      fun z ↦ MvPolynomial.eval z (bakerAkhiezerPoly cfg ψ x) * Complex.exp (bilinPair z x) :=
    funext (eval_bakerAkhiezerPoly_mul_exp hψ hx)
  have hent' : HasEntireApplication D
      (fun z ↦ MvPolynomial.eval z (bakerAkhiezerPoly cfg ψ x) * Complex.exp (bilinPair z x)) := by
    rw [← hψ_eq]; exact hent x hx
  obtain ⟨P₁, hrat, hev⟩ :=
    exists_mvPolynomial_of_entire_ratExp hD (bakerAkhiezerPoly cfg ψ x) x hent'
  have hP₁_zero : P₁ = 0 := by
    refine MvPolynomial.funext fun z ↦ ?_
    rw [map_zero]
    have hz := hev z
    rw [← hψ_eq, hzero x hx, Pi.zero_apply] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_right (Complex.exp_ne_zero _)
  rw [hrat, hP₁_zero, map_zero]

/-- **Operator extensionality on modified Baker–Akhiezer functions**: two rational shift operators
`D₁, D₂ : RationalShiftOp n` with linear-factor denominators that admit entire applications to
`z ↦ ψ z x` and agree on `z ↦ ψ z x` for all `x ∈ cfg.regularLocus` are equal (`D₁ = D₂`). -/
theorem ext_of_applyEntire_bakerAkhiezer_eq {n : ℕ} (cfg : RootConfig n)
    {ψ : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hψ : IsBakerAkhiezer cfg ψ)
    {D₁ D₂ : RationalShiftOp n}
    (hD₁ : HasLinearFactorDenominators D₁) (hD₂ : HasLinearFactorDenominators D₂)
    (hent₁ : ∀ x ∈ cfg.regularLocus, HasEntireApplication D₁ (fun z ↦ ψ z x))
    (hent₂ : ∀ x ∈ cfg.regularLocus, HasEntireApplication D₂ (fun z ↦ ψ z x))
    (heq : ∀ x ∈ cfg.regularLocus,
      applyEntire D₁ (fun z ↦ ψ z x) = applyEntire D₂ (fun z ↦ ψ z x)) :
    D₁ = D₂ := by
  have hcont : ∀ x ∈ cfg.regularLocus, Continuous (fun z ↦ ψ z x) := fun x hx ↦ by
    have hψ_eq : (fun z ↦ ψ z x) =
        fun z ↦ MvPolynomial.eval z (bakerAkhiezerPoly cfg ψ x) * Complex.exp (bilinPair z x) :=
      funext (eval_bakerAkhiezerPoly_mul_exp hψ hx)
    rw [hψ_eq]
    exact (continuous_eval_mvPoly _).mul
      (Complex.continuous_exp.comp (bilinPairLeftCLM x).continuous)
  exact sub_eq_zero.mp (eq_zero_of_applyEntire_bakerAkhiezer_eq_zero cfg hψ (hD₁.sub hD₂)
    (fun x hx ↦ (hent₁ x hx).sub (hcont x hx) (hent₂ x hx))
    (fun x hx ↦ by
      rw [applyEntire_sub (hcont x hx) (hent₁ x hx) (hent₂ x hx), heq x hx, sub_self]))

end Papers.arxiv_2204_03677
