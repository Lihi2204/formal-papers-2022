module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakhyt Aitzhanova, Ualbai Umirbaev,
   "Automorphisms of affine Veronese surfaces", arXiv:2210.12781,
   https://arxiv.org/abs/2210.12781. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12781.WeightGrading

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Triangulation of Locally Nilpotent n-Graded Derivations

This module formalizes Proposition 2 of Section 5 of Bakhyt Aitzhanova and Ualbai Umirbaev,
"Automorphisms of affine Veronese surfaces" (`arXiv:2210.12781`).

## Main declarations

- `Papers.arxiv_2210_12781.exists_nGradedTame_conjAlgEquiv_eq_symm`,
  `Papers.arxiv_2210_12781.exists_nGradedTame_conjAlgEquiv_eq`,
  `Papers.arxiv_2210_12781.IsTriangulablePlaneDerivation.of_isLocallyNilpotent_isNGraded`:
  every locally nilpotent `n`-graded derivation of `K[X_0, X_1]` (`n ≥ 2`, `char K = 0`) is
  conjugated by a tame `n`-graded automorphism to `f(X_1) • pderiv 0` with
  `f(X_1) ∈ nGradedPiece n K 1`.

## Source correspondence

- Section 5, Proposition 2: `exists_nGradedTame_conjAlgEquiv_eq_symm`,
  `exists_nGradedTame_conjAlgEquiv_eq`,
  `IsTriangulablePlaneDerivation.of_isLocallyNilpotent_isNGraded`.
-/

@[expose] public section

namespace Papers.arxiv_2210_12781

open MvPolynomial

open scoped Polynomial

private abbrev PlaneDer (K : Type*) [Field K] :=
  Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)

/-! ### Triangulation of locally nilpotent n-graded derivations (Proposition 1) -/

section TriangulationTheorem

private lemma pderiv_X_pow {K : Type*} [Field K] (i : Fin 2) (m : ℕ) :
    pderiv i ((X i : MvPolynomial (Fin 2) K) ^ m) = C (m : K) * X i ^ (m - 1) := by
  rw [X_pow_eq_monomial, pderiv_monomial, Finsupp.single_eq_same, ← Finsupp.single_tsub,
    one_mul, ← C_mul_X_pow_eq_monomial, mul_comm]

private lemma pderiv_X_pow_of_ne {K : Type*} [Field K] {i j : Fin 2} (hji : j ≠ i) (m : ℕ) :
    pderiv j ((X i : MvPolynomial (Fin 2) K) ^ m) = 0 := by
  rw [X_pow_eq_monomial, pderiv_monomial, Finsupp.single_eq_of_ne hji, Nat.cast_zero, mul_zero,
    map_zero]

private lemma derivation_map_pow {K : Type*} [Field K]
    (D : PlaneDer K) (f : MvPolynomial (Fin 2) K) (m : ℕ) :
    D (f ^ m) = C (m : K) * f ^ (m - 1) * D f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases m with _ | m
    · simp
    · rw [pow_succ, D.leibniz, ih, Nat.add_sub_cancel, Nat.add_sub_cancel]
      simp only [Nat.cast_succ, C_add, C_1]; ring

private lemma pderiv_linear_add_pow_self {K : Type*} [Field K]
    {i j : Fin 2} (hij : i ≠ j) (α β : K) (r : ℕ) :
    pderiv i (C α * X i + C β * X j ^ (r + 1)) = C α := by
  rw [map_add, pderiv_C_mul, pderiv_X_self, mul_one, pderiv_C_mul, pderiv_X_pow_of_ne hij,
    mul_zero, add_zero]

private lemma pderiv_linear_add_pow_other {K : Type*} [Field K]
    {i j : Fin 2} (hij : i ≠ j) (α β : K) (r : ℕ) :
    pderiv j (C α * X i + C β * X j ^ (r + 1)) = C (β * ((r : K) + 1)) * X j ^ r := by
  rw [map_add, pderiv_C_mul, pderiv_X_of_ne hij, mul_zero, zero_add, pderiv_C_mul, pderiv_X_pow,
    Nat.add_sub_cancel, ← mul_assoc, ← C_mul, Nat.cast_add, Nat.cast_one]

private lemma isNGradedDerivation_conjAlgEquiv {n : ℕ} {K : Type*} [Field K]
    {D : PlaneDer K} (hDn : IsNGradedDerivation n D) (τ : nGradedTameSubgroup n K) :
    IsNGradedDerivation n (D.conjAlgEquiv τ.1.1.symm) := by
  rw [isNGradedDerivation_iff]; refine ⟨?_, ?_⟩
  · change τ.1.1.symm (D (τ.1.1.symm.symm (X 0))) ∈ nGradedPiece n K 1; rw [AlgEquiv.symm_symm]
    exact nGradedSubgroup_symm_maps_piece n K τ.1 1
      (hDn.maps_nGradedPiece 1 (nGradedSubgroup_maps_piece n K τ.1 1
        (X_zero_mem_nGradedPiece_one n K)))
  · change τ.1.1.symm (D (τ.1.1.symm.symm (X 1))) ∈ nGradedPiece n K 1; rw [AlgEquiv.symm_symm]
    exact nGradedSubgroup_symm_maps_piece n K τ.1 1
      (hDn.maps_nGradedPiece 1 (nGradedSubgroup_maps_piece n K τ.1 1
        (X_one_mem_nGradedPiece_one n K)))

private lemma conjAlgEquiv_mul_symm {n : ℕ} {K : Type*} [Field K]
    (D : PlaneDer K) (τ σ : nGradedTameSubgroup n K) :
    D.conjAlgEquiv (τ * σ).1.1.symm = (D.conjAlgEquiv τ.1.1.symm).conjAlgEquiv σ.1.1.symm := by
  ext f; simp only [Derivation.conjAlgEquiv_apply, AlgEquiv.symm_symm]; rfl

private lemma coeff_add_single_ne_zero {K : Type*} [Field K] {f : MvPolynomial (Fin 2) K}
    {i : Fin 2} {d : Fin 2 →₀ ℕ} (hd : d ∈ (pderiv i f).support) :
    f.coeff (d + Finsupp.single i 1) ≠ 0 := by
  rw [mem_support_iff, coeff_pderiv] at hd; exact left_ne_zero_of_mul hd

private lemma exists_aeval_X_one_of_isLocallyNilpotent_apply_X_one_eq_zero
    {K : Type*} [Field K] [CharZero K] {D : PlaneDer K}
    (hD : D.IsLocallyNilpotent) (hX1 : D (X 1) = 0) :
    ∃ f : K[X], D (X 0) = Polynomial.aeval (X 1) f := by
  classical
  have hdeg0 : ∀ d ∈ (D (X 0)).support, d 0 = 0 := by
    by_contra! hne; obtain ⟨d₀, hd₀, hd₀_ne⟩ := hne
    have hsupp : (D (X 0)).support.Nonempty := ⟨d₀, hd₀⟩
    set M : ℕ := (D (X 0)).support.sup' hsupp (fun d ↦ d 0)
    have hM1 : 1 ≤ M := by have := Finset.le_sup' (fun d : Fin 2 →₀ ℕ ↦ d 0) hd₀; omega
    obtain ⟨dm, hdm, hM_eq⟩ := Finset.exists_mem_eq_sup' hsupp (fun d : Fin 2 →₀ ℕ ↦ d 0)
    let w : ℤ × ℤ := (1, 0)
    have hw_eq : ∀ e : Fin 2 →₀ ℕ, weightDeg w e = (e 0 : ℤ) := fun e ↦ by
      rw [weightDeg_def]; simp [w]
    have hg_ne : weightHomogComponent w (M : ℤ) (D (X 0)) ≠ 0 := by
      rw [show (M : ℤ) = weightDeg w dm by rw [hw_eq, ← hM_eq]]
      exact weightHomogComponent_ne_zero_of_mem w hdm
    have hind : ∀ k : ℕ,
        (∀ e ∈ ((⇑D)^[k] (X 0)).support, weightDeg w e ≤ (k : ℤ) * ((M : ℤ) - 1) + 1) ∧
        weightHomogComponent w ((k : ℤ) * ((M : ℤ) - 1) + 1) ((⇑D)^[k] (X 0)) ≠ 0 := by
      intro k; induction k with
      | zero =>
        simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, zero_add]
        have hX0 : (X 0 : MvPolynomial (Fin 2) K) ∈ weightPiece w K 1 := by
          simpa [w] using X_mem_weightPiece w K 0
        refine ⟨fun e he ↦ le_of_eq (hX0 e he), ?_⟩
        rw [weightHomogComponent_eq_self_of_mem w hX0]; exact X_ne_zero 0
      | succ k ih =>
        obtain ⟨ih_le, ih_ne⟩ := ih
        set mk : ℤ := (k : ℤ) * ((M : ℤ) - 1) + 1
        set mk1 : ℤ := ((k + 1 : ℕ) : ℤ) * ((M : ℤ) - 1) + 1
        have hmk1_eq : mk1 = (M : ℤ) + (mk - 1) := by dsimp only [mk, mk1]; push_cast; ring
        set f := (⇑D)^[k] (X 0)
        have hDf : (⇑D)^[k + 1] (X 0) = D (X 0) * pderiv 0 f := by
          rw [Function.iterate_succ_apply']
          have hc := DFunLike.congr_fun (derivation_eq_smul_pderiv_add D) f
          change D f = D (X 0) * pderiv 0 f + D (X 1) * pderiv 1 f at hc
          rw [hc, hX1, zero_mul, add_zero]
        rw [hDf]
        have hp_le : ∀ e ∈ (pderiv 0 f).support, weightDeg w e ≤ mk - 1 := fun e he ↦ by
          have h1 := ih_le (e + Finsupp.single 0 1)
            (mem_support_iff.mpr (coeff_add_single_ne_zero he))
          rw [weightDeg_add, hw_eq (Finsupp.single 0 1)] at h1
          simp only [Finsupp.single_eq_same, Nat.cast_one] at h1; omega
        refine ⟨fun e he ↦ ?_, ?_⟩
        · rcases Finset.mem_add.mp (support_mul (D (X 0)) (pderiv 0 f) he) with
            ⟨e₁, he₁, e₂, he₂, rfl⟩
          have h1 : weightDeg w e₁ ≤ (M : ℤ) := by
            rw [hw_eq]; exact Int.ofNat_le.mpr (Finset.le_sup' (fun d : Fin 2 →₀ ℕ ↦ d 0) he₁)
          rw [weightDeg_add, hmk1_eq]; linarith [hp_le e₂ he₂]
        · have ha_le : ∀ e : Fin 2 →₀ ℕ, e ∈ (D (X 0)).support → weightDeg w e ≤ (M : ℤ) :=
            fun e he ↦ by
              rw [hw_eq]; exact Int.ofNat_le.mpr (Finset.le_sup' (fun d : Fin 2 →₀ ℕ ↦ d 0) he)
          rw [hmk1_eq, weightHomogComponent_mul_of_rel w (· ≤ ·)
            (fun _ _ _ _ _ _ _ ↦ by constructor <;> omega) ha_le hp_le]
          refine mul_ne_zero hg_ne ?_; obtain ⟨e, he⟩ := support_nonempty.mpr ih_ne
          have hwe : weightDeg w e = mk := weightHomogComponent_mem_weightPiece w mk f e he
          have hfe : f.coeff e ≠ 0 := by
            rw [mem_support_iff, coeff_weightHomogComponent, ite_eq_left hwe] at he; exact he
          have he0 : 1 ≤ e 0 := by
            have : 0 ≤ (k : ℤ) * ((M : ℤ) - 1) := mul_nonneg (Nat.cast_nonneg _) (by omega)
            rw [hw_eq] at hwe; omega
          obtain ⟨hmem', hadd⟩ := pderiv_sub_single_mem_support f 0 (mem_support_iff.mpr hfe) he0
          have hwe' : weightDeg w (e - Finsupp.single 0 1) = mk - 1 := by
            have := congr_arg (weightDeg w) hadd
            rw [weightDeg_add, hw_eq (Finsupp.single 0 1)] at this
            simp only [Finsupp.single_eq_same, Nat.cast_one] at this; omega
          intro h0
          have hc :=
            congr_arg (fun q : MvPolynomial (Fin 2) K ↦ q.coeff (e - Finsupp.single 0 1)) h0
          rw [coeff_weightHomogComponent, ite_eq_left hwe', AddMonoidAlgebra.coeff_zero,
            Finsupp.zero_apply] at hc
          exact (mem_support_iff.mp hmem') hc
    obtain ⟨k, hk⟩ := hD (X 0); have hne_k := (hind k).2; rw [hk] at hne_k
    exact hne_k (weightHomogComponent_zero w _)
  refine ⟨∑ d ∈ (D (X 0)).support, Polynomial.C ((D (X 0)).coeff d) * Polynomial.X ^ (d 1), ?_⟩
  rw [map_sum]; conv_lhs => rw [(D (X 0)).as_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [fin2_monomial_eq K d ((D (X 0)).coeff d), hdeg0 d hd, pow_zero, one_mul, map_mul, map_pow,
    Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]

private lemma coeff_bin_pow_extreme {K : Type*} [Field K]
    (i j : Fin 2) (hij : i ≠ j) (α β : K) (q r N : ℕ) :
    ((C α * X i ^ (q + 1) + C β * X j ^ (r + 1)) ^ N).coeff
      (Finsupp.single i ((q + 1) * N)) = α ^ N := by
  rw [add_pow, coeff_sum]; simp_rw [← map_natCast C]
  have hterm : ∀ k ∈ Finset.range (N + 1),
      ((C α * X i ^ (q + 1)) ^ k * (C β * X j ^ (r + 1)) ^ (N - k) *
        C ((N.choose k : ℕ) : K)).coeff (Finsupp.single i ((q + 1) * N)) =
        if k = N then α ^ N else 0 := by
    intro k hk; have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hmul : (C α * X i ^ (q + 1)) ^ k * (C β * X j ^ (r + 1)) ^ (N - k) *
        C ((N.choose k : ℕ) : K) =
        monomial (Finsupp.single i ((q + 1) * k) + Finsupp.single j ((r + 1) * (N - k)))
          ((N.choose k : K) * (α ^ k * 1 * (β ^ (N - k) * 1))) := by
      rw [mul_pow, mul_pow, ← C_pow, ← C_pow, ← pow_mul, ← pow_mul, X_pow_eq_monomial,
        X_pow_eq_monomial, C_mul_monomial, C_mul_monomial, monomial_mul_monomial,
        mul_comm _ (C _), C_mul_monomial]
    rw [hmul, coeff_monomial]
    by_cases h1 :
        Finsupp.single i ((q + 1) * k) + Finsupp.single j ((r + 1) * (N - k)) =
          Finsupp.single i ((q + 1) * N)
    · have hk_eq : k = N := by
        have := DFunLike.congr_fun h1 i
        rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
          ite_eq_right hij.symm, add_zero, Finsupp.single_eq_same] at this
        exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos q) this
      subst hk_eq; simp
    · rw [ite_eq_right h1, ite_eq_right (fun hk_eq ↦ h1 (by subst hk_eq; simp))]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp

private lemma coeff_mul_pow_pderiv_one {K : Type*} [Field K] (u c d : K) (r N : ℕ) :
    ((C u : MvPolynomial (Fin 2) K) * (C c * X 1 + C d * X 0 ^ (r + 1)) ^ N * C c).coeff
      (Finsupp.single 1 N) = u * c ^ (N + 1) := by
  have hbin := coeff_bin_pow_extreme (K := K) 1 0 (by decide) c d 0 r N
  simp only [zero_add, one_mul, pow_one] at hbin
  have hmul : (C u : MvPolynomial (Fin 2) K) * (C c * X 1 + C d * X 0 ^ (r + 1)) ^ N * C c =
      C (u * c) * (C c * X 1 + C d * X 0 ^ (r + 1)) ^ N := by simp [C_mul]; ring
  rw [hmul, coeff_C_mul, hbin]; ring

private lemma coeff_neg_mul_pow_pderiv_zero {K : Type*} [Field K] (u c d : K) (q s N : ℕ) :
    (-((C u : MvPolynomial (Fin 2) K) *
        (C c * X 0 ^ (q + 1) + C d * X 1 ^ (s + 1)) ^ N *
        (C (c * ((q : K) + 1)) * X 0 ^ q))).coeff
      (Finsupp.single 0 ((q + 1) * N + q)) = -(u * c ^ (N + 1) * ((q : K) + 1)) := by
  have hadd : Finsupp.single (0 : Fin 2) q + Finsupp.single 0 ((q + 1) * N) =
      Finsupp.single 0 ((q + 1) * N + q) := by rw [← Finsupp.single_add]; ring_nf
  have hbin := coeff_bin_pow_extreme (K := K) 0 1 (by decide) c d q s N
  have hmul : -((C u : MvPolynomial (Fin 2) K) *
        (C c * X 0 ^ (q + 1) + C d * X 1 ^ (s + 1)) ^ N *
        (C (c * ((q : K) + 1)) * X 0 ^ q)) =
      C (-(u * c * ((q : K) + 1))) *
        (X 0 ^ q * (C c * X 0 ^ (q + 1) + C d * X 1 ^ (s + 1)) ^ N) := by
    simp [C_mul]; ring
  rw [hmul, ← hadd, coeff_C_mul, X_pow_eq_monomial, coeff_monomial_mul, one_mul, hbin]; ring

private lemma swapAut_self {K : Type*} [Field K] (f : MvPolynomial (Fin 2) K) :
    swapAut (R := K) (0 : Fin 2) 1 (swapAut (R := K) (0 : Fin 2) 1 f) = f := by
  nth_rw 2 [← swapAut_symm (R := K) (0 : Fin 2) 1]
  exact (swapAut (R := K) (0 : Fin 2) 1).apply_symm_apply f

private lemma swapAut_apply_coeff {K : Type*} [Field K] (f : MvPolynomial (Fin 2) K) (a b : ℕ) :
    (swapAut (R := K) (0 : Fin 2) 1 f).coeff (Finsupp.single 0 a + Finsupp.single 1 b) =
      f.coeff (Finsupp.single 0 b + Finsupp.single 1 a) := by
  classical
  let sw := swapAut (R := K) (0 : Fin 2) 1; conv_lhs => rw [f.as_sum]
  rw [map_sum, coeff_sum]
  have hterm : ∀ d ∈ f.support,
      (sw (monomial d (f.coeff d))).coeff (Finsupp.single 0 a + Finsupp.single 1 b) =
        if d = Finsupp.single 0 b + Finsupp.single 1 a then f.coeff d else 0 := by
    intro d _
    have hsw_m : sw (monomial d (f.coeff d)) =
        monomial (Finsupp.single 0 (d 1) + Finsupp.single 1 (d 0)) (f.coeff d) := by
      rw [fin2_monomial_eq K d (f.coeff d), map_mul, map_mul, map_pow, map_pow, ← algebraMap_eq,
        sw.commutes, algebraMap_eq, swapAut_X_left, swapAut_X_right, X_pow_eq_monomial,
        X_pow_eq_monomial, monomial_mul_monomial, one_mul, C_mul_monomial, mul_one, add_comm]
    rw [hsw_m, coeff_monomial]
    have heq : (Finsupp.single (0 : Fin 2) (d 1) + Finsupp.single 1 (d 0) =
        Finsupp.single 0 a + Finsupp.single 1 b) ↔
        (d = Finsupp.single 0 b + Finsupp.single 1 a) := by
      constructor <;> intro h <;> ext i <;>
        (have h0 := DFunLike.congr_fun h 0; have h1 := DFunLike.congr_fun h 1
         fin_cases i <;> [simpa using h1; simpa using h0])
    by_cases h1 :
        Finsupp.single (0 : Fin 2) (d 1) + Finsupp.single 1 (d 0) =
          Finsupp.single 0 a + Finsupp.single 1 b
    · have h2 := heq.mp h1; simp [h2]
    · have h2 : d ≠ Finsupp.single 0 b + Finsupp.single 1 a := fun h ↦ h1 (heq.mpr h)
      simp [h1, h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hmem : Finsupp.single (0 : Fin 2) b + Finsupp.single 1 a ∈ f.support
  · simp [hmem]
  · simp [hmem, notMem_support_iff.mp hmem]

private lemma swapAut_weightHomogComponent {K : Type*} [Field K]
    (w₁ w₂ m : ℤ) (f : MvPolynomial (Fin 2) K) :
    weightHomogComponent (w₂, w₁) m (swapAut (R := K) (0 : Fin 2) 1 f) =
      swapAut (R := K) (0 : Fin 2) 1 (weightHomogComponent (w₁, w₂) m f) := by
  ext d; rw [fin2_finsupp_eq_add d, coeff_weightHomogComponent, swapAut_apply_coeff,
    swapAut_apply_coeff, coeff_weightHomogComponent]
  rw [show weightDeg (w₂, w₁) (Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1)) =
      weightDeg (w₁, w₂) (Finsupp.single 0 (d 1) + Finsupp.single 1 (d 0)) by
      simp only [weightDeg_add, weightDeg_single, coordWeight_zero, coordWeight_one]; ring]

private lemma derivationSupp_conj_swapAut {K : Type*} [Field K] (D : PlaneDer K) (st : ℤ × ℤ) :
    st ∈ derivationSupp (D.conjAlgEquiv (swapAut (R := K) (0 : Fin 2) 1)) ↔
      (st.2, st.1) ∈ derivationSupp D := by
  let sw := swapAut (R := K) (0 : Fin 2) 1
  have h0 : (D.conjAlgEquiv sw) (X 0) = sw (D (X 1)) := by
    change sw (D (sw.symm (X 0))) = _; rw [swapAut_symm, swapAut_X_left]
  have h1 : (D.conjAlgEquiv sw) (X 1) = sw (D (X 0)) := by
    change sw (D (sw.symm (X 1))) = _; rw [swapAut_symm, swapAut_X_right]
  rw [mem_derivationSupp_iff, mem_derivationSupp_iff, h0, h1, or_comm]
  refine or_congr
    ⟨fun ⟨a, b, hst, hc⟩ ↦ ⟨b, a, Prod.ext (congrArg Prod.snd hst) (congrArg Prod.fst hst),
        by rwa [← swapAut_apply_coeff]⟩,
     fun ⟨b, a, hst, hc⟩ ↦ ⟨a, b, Prod.ext (congrArg Prod.snd hst) (congrArg Prod.fst hst),
        by rwa [swapAut_apply_coeff]⟩⟩
    ⟨fun ⟨a, b, hst, hc⟩ ↦ ⟨b, a, Prod.ext (congrArg Prod.snd hst) (congrArg Prod.fst hst),
        by rwa [← swapAut_apply_coeff]⟩,
     fun ⟨b, a, hst, hc⟩ ↦ ⟨a, b, Prod.ext (congrArg Prod.snd hst) (congrArg Prod.fst hst),
        by rwa [swapAut_apply_coeff]⟩⟩

private lemma exists_supp_neg_one_of_apply_X_one_ne_zero {K : Type*} [Field K] [CharZero K]
    {D : PlaneDer K} (hD : D.IsLocallyNilpotent) (hX1 : D (X 1) ≠ 0) :
    ∃ s : ℕ, ((s : ℤ), -1) ∈ derivationSupp D := by
  classical
  set S := (derivationSupp_finite D).toFinset
  set B : ℤ := (∑ st ∈ S, (st.2.natAbs : ℤ)) + 3
  have hB_pos : 0 < B := by
    have hnn : (0 : ℤ) ≤ ∑ st ∈ S, (st.2.natAbs : ℤ) :=
      Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)
    omega
  have hst_le : ∀ st ∈ derivationSupp D, st.2 ≤ B - 3 := fun st hst ↦ by
    have h1 : st.2 ≤ (st.2.natAbs : ℤ) := Int.le_natAbs
    have h2 : (st.2.natAbs : ℤ) ≤ ∑ x ∈ S, (x.2.natAbs : ℤ) :=
      Finset.single_le_sum (f := fun x : ℤ × ℤ ↦ (x.2.natAbs : ℤ)) (fun _ _ ↦ Nat.cast_nonneg _)
        ((derivationSupp_finite D).mem_toFinset.mpr hst)
    omega
  let w : ℤ × ℤ := (B, 1); have hD0 : D ≠ 0 := fun h ↦ hX1 (by simp [h])
  set p := weightDegDerivation w D; set Dp := weightHomogDerivation w D p
  have hHom0 : Dp (X 0) ∈ weightPiece w K (p + w.1) := by
    rw [weightHomogDerivation_apply_X]; exact weightHomogComponent_mem_weightPiece w _ _
  have hHom1 : Dp (X 1) ∈ weightPiece w K (p + w.2) := by
    rw [weightHomogDerivation_apply_X]; exact weightHomogComponent_mem_weightPiece w _ _
  obtain ⟨u, hu0, N, h, hDp0_eq, hDp1_eq, hcases⟩ :=
    posWeight_homog_lnd_structure w hB_pos zero_lt_one p
      (isLocallyNilpotent_top_weightHomogDerivation w hD)
      (weightHomogDerivation_top_ne_zero w hD0) hHom0 hHom1
  rw [weightHomogDerivation_apply_X] at hDp0_eq hDp1_eq
  rcases hcases with ⟨α, β, r, hα, hh_eq, _⟩ | ⟨α, β, r, hα, hh_eq, _⟩
  · have hp1 : pderiv 1 h = C α := hh_eq ▸ pderiv_linear_add_pow_self (by decide) α β r
    have hp0 : pderiv 0 h = C (β * ((r : K) + 1)) * X 0 ^ r :=
      hh_eq ▸ pderiv_linear_add_pow_other (by decide) α β r
    have hβ : β ≠ 0 := by
      rintro rfl
      have hc : (weightHomogComponent w (p + coordWeight w 0) (D (X 0))).coeff
          (Finsupp.single 1 N) = u * α ^ (N + 1) := by
        rw [hDp0_eq, hp1, hh_eq]
        exact coeff_mul_pow_pderiv_one u α 0 r N
      have hc_ne : (weightHomogComponent w (p + coordWeight w 0) (D (X 0))).coeff
          (Finsupp.single 1 N) ≠ 0 := hc ▸ mul_ne_zero hu0 (pow_ne_zero (N + 1) hα)
      rw [coeff_weightHomogComponent] at hc_ne; split_ifs at hc_ne with hdeg
      · have hN_le := hst_le _ (Or.inl ⟨0, N, rfl, by simpa using hc_ne⟩)
        have hdeg' : (N : ℤ) = p + B := by simpa [w] using hdeg
        have hp_le : p ≤ -2 := by omega
        have hX0_nz : (D (X 0)).coeff (Finsupp.single 1 N) ≠ 0 := by simpa using hc_ne
        have hN_le' : (N : ℤ) ≤ B - 3 := hst_le _ (Or.inl ⟨0, N, rfl, by simpa using hX0_nz⟩)
        have hdeg'' : p = (N : ℤ) - B := by linarith
        have hp_ge_one : -1 ≤ p := by
          obtain ⟨d₁, hd₁⟩ := support_nonempty.mpr hX1
          have hmem₁ : ((d₁ 0 : ℤ), (d₁ 1 : ℤ) - 1) ∈ derivationSupp D :=
            Or.inr ⟨d₁ 0, d₁ 1, rfl, by rwa [← fin2_finsupp_eq_add d₁, ← mem_support_iff]⟩
          have hp_d1 := le_weightDegDerivation_of_mem w (Finset.mem_image.mpr
            ⟨((d₁ 0 : ℤ), (d₁ 1 : ℤ) - 1), (derivationSupp_finite D).mem_toFinset.mpr hmem₁, rfl⟩)
          have hd₁0 : (0 : ℤ) ≤ (d₁ 0 : ℤ) := Nat.cast_nonneg _
          have hd₁1 : (0 : ℤ) ≤ (d₁ 1 : ℤ) := Nat.cast_nonneg _
          have hB0 : (0 : ℤ) ≤ (d₁ 0 : ℤ) * B := mul_nonneg hd₁0 (le_of_lt hB_pos)
          linarith
        omega
      · exact absurd rfl hc_ne
    have hc1 : (weightHomogComponent w (p + coordWeight w 1) (D (X 1))).coeff
        (Finsupp.single 0 ((r + 1) * N + r)) = -(u * β ^ (N + 1) * ((r : K) + 1)) := by
      rw [hDp1_eq, hp0, show h = C β * X 0 ^ (r + 1) + C α * X 1 ^ (0 + 1) by
        rw [hh_eq, pow_one, add_comm]]
      exact coeff_neg_mul_pow_pderiv_zero u β α r 0 N
    have hc1_ne : (weightHomogComponent w (p + coordWeight w 1) (D (X 1))).coeff
        (Finsupp.single 0 ((r + 1) * N + r)) ≠ 0 := by
      rw [hc1, neg_ne_zero]
      exact mul_ne_zero (mul_ne_zero hu0 (pow_ne_zero (N + 1) hβ))
        (by exact_mod_cast Nat.succ_ne_zero r)
    rw [coeff_weightHomogComponent] at hc1_ne; split_ifs at hc1_ne
    · exact ⟨(r + 1) * N + r, Or.inr ⟨(r + 1) * N + r, 0, rfl, by simpa using hc1_ne⟩⟩
    · exact absurd rfl hc1_ne
  · have hp0 : pderiv 0 h = C α := hh_eq ▸ pderiv_linear_add_pow_self (by decide) α β r
    have hc1 : (weightHomogComponent w (p + coordWeight w 1) (D (X 1))).coeff
        (Finsupp.single 0 N) = -(u * α ^ (N + 1)) := by
      rw [hDp1_eq, hp0, show h = C α * X 0 ^ (0 + 1) + C β * X 1 ^ (r + 1) by rw [hh_eq, pow_one]]
      simpa using coeff_neg_mul_pow_pderiv_zero u α β 0 r N
    have hc1_ne : (weightHomogComponent w (p + coordWeight w 1) (D (X 1))).coeff
        (Finsupp.single 0 N) ≠ 0 := by
      rw [hc1, neg_ne_zero]; exact mul_ne_zero hu0 (pow_ne_zero (N + 1) hα)
    rw [coeff_weightHomogComponent] at hc1_ne; split_ifs at hc1_ne
    · exact ⟨N, Or.inr ⟨N, 0, rfl, by simpa using hc1_ne⟩⟩
    · exact absurd rfl hc1_ne

private noncomputable def xMaxSupp {K : Type*} [Field K] (D : PlaneDer K) : ℕ :=
  let _ := Classical.decEq (ℤ × ℤ)
  ((derivationSupp_finite D).toFinset.filter (fun st ↦ st.2 = -1)).sup
    (fun st ↦ (st.1 + 1).toNat)

private noncomputable abbrev yMaxSupp {K : Type*} [Field K] (D : PlaneDer K) : ℕ :=
  xMaxSupp (D.conjAlgEquiv (swapAut (R := K) (0 : Fin 2) 1))

private lemma yMaxSupp_conj_swapAut {K : Type*} [Field K] (D : PlaneDer K) :
    yMaxSupp (D.conjAlgEquiv (swapAut (R := K) (0 : Fin 2) 1)) = xMaxSupp D := by
  let sw := swapAut (R := K) (0 : Fin 2) 1
  have hsw2 : (D.conjAlgEquiv sw).conjAlgEquiv sw = D := MvPolynomial.derivation_ext fun i ↦ by
    change sw (sw (D (sw.symm (sw.symm (X i))))) = D (X i)
    rw [swapAut_symm, swapAut_self, swapAut_self]
  rw [yMaxSupp, hsw2]

private lemma xMaxSupp_spec {K : Type*} [Field K] [CharZero K] {D : PlaneDer K}
    (hD : D.IsLocallyNilpotent) (hX1 : D (X 1) ≠ 0) :
    1 ≤ xMaxSupp D ∧ ((xMaxSupp D : ℤ) - 1, -1) ∈ derivationSupp D ∧
      ∀ st ∈ derivationSupp D, st.2 = -1 → st.1 ≤ (xMaxSupp D : ℤ) - 1 := by
  classical
  obtain ⟨s, hs⟩ := exists_supp_neg_one_of_apply_X_one_ne_zero hD hX1
  set Sx := (derivationSupp_finite D).toFinset.filter (fun st ↦ st.2 = -1)
  have hSx : Sx.Nonempty :=
    ⟨((s : ℤ), -1), Finset.mem_filter.mpr ⟨(derivationSupp_finite D).mem_toFinset.mpr hs, rfl⟩⟩
  obtain ⟨st_m, hst_m, hsup⟩ :=
    Finset.exists_mem_eq_sup' hSx (fun st : ℤ × ℤ ↦ (st.1 + 1).toNat)
  have hxm_eq : xMaxSupp D = (st_m.1 + 1).toNat := by
    unfold xMaxSupp; rw [← Finset.sup'_eq_sup hSx]; exact hsup
  rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hst_m; rcases hst_m with ⟨hst_mem, hst_snd⟩
  rcases hst_mem with ⟨a, b, hab, _⟩ | ⟨a, b, hab, hc⟩
  · exfalso; have := congrArg Prod.snd hab; dsimp at this; omega
  · have ha : st_m.1 = (a : ℤ) := congrArg Prod.fst hab
    have hxm_a : xMaxSupp D = a + 1 := by rw [hxm_eq, ha]; simp
    refine ⟨by omega, ?_, fun st hst hst2 ↦ ?_⟩
    · rw [show ((xMaxSupp D : ℤ) - 1, -1) = st_m from
        Prod.ext (by rw [hxm_a, ha]; push_cast; ring) hst_snd.symm]
      exact Or.inr ⟨a, b, hab, hc⟩
    · have hle : (st.1 + 1).toNat ≤ xMaxSupp D :=
        Finset.le_sup (f := fun x : ℤ × ℤ ↦ (x.1 + 1).toNat)
          (Finset.mem_filter.mpr ⟨(derivationSupp_finite D).mem_toFinset.mpr hst, hst2⟩)
      rcases hst with ⟨a', b', hab', _⟩ | ⟨a', b', hab', _⟩
      · exfalso; have := congrArg Prod.snd hab'; dsimp at this; omega
      · have ha' : st.1 = (a' : ℤ) := congrArg Prod.fst hab'; rw [ha'] at hle ⊢; omega

private lemma yMaxSupp_spec {K : Type*} [Field K] [CharZero K] {D : PlaneDer K}
    (hD : D.IsLocallyNilpotent) (hX0 : D (X 0) ≠ 0) :
    1 ≤ yMaxSupp D ∧ (-1, (yMaxSupp D : ℤ) - 1) ∈ derivationSupp D ∧
      ∀ st ∈ derivationSupp D, st.1 = -1 → st.2 ≤ (yMaxSupp D : ℤ) - 1 := by
  let sw := swapAut (R := K) (0 : Fin 2) 1
  have hX1' : (D.conjAlgEquiv sw) (X 1) ≠ 0 := by
    change sw (D (sw.symm (X 1))) ≠ 0; rw [swapAut_symm, swapAut_X_right]
    exact fun h ↦ hX0 (sw.injective (h.trans (map_zero sw).symm))
  obtain ⟨h1, h2, h3⟩ := xMaxSupp_spec ((D.isLocallyNilpotent_conjAlgEquiv_iff sw).mpr hD) hX1'
  exact ⟨h1, (derivationSupp_conj_swapAut D _).mp h2,
    fun st hst hst1 ↦ h3 (st.2, st.1) ((derivationSupp_conj_swapAut D _).mpr hst) hst1⟩

private lemma xMaxSupp_le_of_bound {K : Type*} [Field K] {D : PlaneDer K} (M : ℕ)
    (hle : ∀ a : ℕ, (D (X 1)).coeff (Finsupp.single 0 a + Finsupp.single 1 0) ≠ 0 → a + 1 ≤ M) :
    xMaxSupp D ≤ M := by
  classical
  refine Finset.sup_le fun st hst ↦ ?_; rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hst
  rcases hst.1 with ⟨a, b, hab, _⟩ | ⟨a, b, hab, hc⟩
  · exfalso; have := congrArg Prod.snd hab; dsimp at this; omega
  · have hb : b = 0 := by
      have hsnd := congrArg Prod.snd hab
      have hst2 : st.2 = -1 := hst.2
      dsimp at hsnd; omega
    subst hb; have ha : st.1 = (a : ℤ) := congrArg Prod.fst hab
    have := hle a hc; rw [ha]; omega

private lemma xMaxSupp_lt_of_forall {K : Type*} [Field K] {D D' : PlaneDer K} (h1 : 1 ≤ xMaxSupp D)
    (hlt : ∀ a : ℕ, (D' (X 1)).coeff (Finsupp.single 0 a + Finsupp.single 1 0) ≠ 0 →
      (a : ℤ) < (xMaxSupp D : ℤ) - 1) : xMaxSupp D' < xMaxSupp D :=
  Nat.lt_of_le_of_lt
    (xMaxSupp_le_of_bound (xMaxSupp D - 1) fun a ha ↦ by have := hlt a ha; omega) (by omega)

private lemma xMaxSupp_le_of_forall {K : Type*} [Field K] {D D' : PlaneDer K}
    (hle : ∀ a : ℕ, (D' (X 1)).coeff (Finsupp.single 0 a + Finsupp.single 1 0) ≠ 0 →
      (a : ℤ) ≤ (xMaxSupp D : ℤ) - 1) : xMaxSupp D' ≤ xMaxSupp D :=
  xMaxSupp_le_of_bound (xMaxSupp D) fun a ha ↦ by have := hle a ha; omega

private lemma pow_mem_weightPiece (w : ℤ × ℤ) {K : Type*} [Field K]
    {f : MvPolynomial (Fin 2) K} {q : ℤ} (hf : f ∈ weightPiece w K q) :
    ∀ k : ℕ, f ^ k ∈ weightPiece w K ((k : ℤ) * q)
  | 0 => by
    simp only [pow_zero, Nat.cast_zero, zero_mul]; rw [← C_1]; exact C_mem_weightPiece_zero w K 1
  | k + 1 => by
    have hm := weightPiece_mul w K ((k : ℤ) * q) q (pow_mem_weightPiece w hf k) hf
    rwa [pow_succ, show ((k + 1 : ℕ) : ℤ) * q = (k : ℤ) * q + q by push_cast; ring]

private lemma algHom_maps_weightPiece_and_weightLt (w : ℤ × ℤ) {K : Type*} [Field K]
    (ψ : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K)
    (h0 : ψ (X 0) ∈ weightPiece w K w.1) (h1 : ψ (X 1) ∈ weightPiece w K w.2) :
    (∀ q f, f ∈ weightPiece w K q → ψ f ∈ weightPiece w K q) ∧
    (∀ q f, f ∈ weightLt w K q → ψ f ∈ weightLt w K q) := by
  have hmon : ∀ d : Fin 2 →₀ ℕ, ∀ c : K, ψ (monomial d c) ∈ weightPiece w K (weightDeg w d) :=
    fun d c ↦ by
      rw [fin2_monomial_eq K d c, map_mul, map_mul, map_pow, map_pow, ← algebraMap_eq, ψ.commutes,
        algebraMap_eq]
      have hm1 := weightPiece_mul w K ((d 0 : ℤ) * w.1) ((d 1 : ℤ) * w.2)
        (pow_mem_weightPiece w h0 (d 0)) (pow_mem_weightPiece w h1 (d 1))
      have hm2 := weightPiece_mul w K 0 ((d 0 : ℤ) * w.1 + (d 1 : ℤ) * w.2)
        (C_mem_weightPiece_zero w K c) hm1
      rwa [zero_add] at hm2
  refine ⟨fun q f hf ↦ ?_, fun q f hf ↦ ?_⟩
  · have hf_sum : f = ∑ d ∈ f.support, monomial d (f.coeff d) := f.as_sum
    rw [hf_sum, map_sum]
    exact (weightPiece w K q).sum_mem fun d hd ↦ by
      have h1 := hmon d (f.coeff d); rwa [hf d hd] at h1
  · have hf_sum : f = ∑ d ∈ f.support, monomial d (f.coeff d) := f.as_sum
    rw [hf_sum, map_sum]
    exact (weightLt w K q).sum_mem fun d hd ↦
      weightPiece_le_weightLt w K (hf d hd) (hmon d (f.coeff d))

private lemma sub_top_weightHomogDerivation_mem_weightLt (w : ℤ × ℤ) {K : Type*} [Field K]
    (D : PlaneDer K) (i : Fin 2) :
    D (X i) - weightHomogComponent w (weightDegDerivation w D + coordWeight w i) (D (X i)) ∈
      weightLt w K (weightDegDerivation w D + coordWeight w i) := by
  classical
  intro d hd
  rw [mem_support_iff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_weightHomogComponent]
    at hd
  split_ifs at hd with hdeg
  · simp at hd
  · have hc0 : (D (X i)).coeff d ≠ 0 := by simpa using hd
    set q := weightDeg w d - coordWeight w i
    have hmem : q ∈ weightSupport w D := (mem_weightSupport_iff w D q).mpr fun h0 ↦
      hc0 (coeff_eq_zero_of_weightHomogDerivation_eq_zero w D q i d h0 (by simp [q]))
    have hle := le_weightDegDerivation_of_mem w hmem; omega

private lemma caseA_nGradedTame_step {n : ℕ} (_ : 2 ≤ n) {K : Type*} [Field K] [CharZero K]
    {D : PlaneDer K} (hDn : IsNGradedDerivation n D) (s₀ t₀ : ℤ) (hs₀_nn : 0 ≤ s₀) (_ : 0 ≤ t₀)
    (hs₀_mem : (s₀, -1) ∈ derivationSupp D) (ht₀_mem : (-1, t₀) ∈ derivationSupp D)
    (ht₀_max : ∀ st ∈ derivationSupp D, st.1 = -1 → st.2 ≤ t₀)
    (u : K) (hu0 : u ≠ 0) (N : ℕ) (α β : K) (r : ℕ) (hα : α ≠ 0)
    (hDp0 : weightHomogComponent (t₀ + 1, s₀ + 1)
        (weightDegDerivation (t₀ + 1, s₀ + 1) D + (t₀ + 1)) (D (X 0)) =
      C u * (C α * X 1 + C β * X 0 ^ (r + 1)) ^ N *
        pderiv 1 (C α * X 1 + C β * X 0 ^ (r + 1)))
    (hDp1 : weightHomogComponent (t₀ + 1, s₀ + 1)
        (weightDegDerivation (t₀ + 1, s₀ + 1) D + (s₀ + 1)) (D (X 1)) =
      -(C u * (C α * X 1 + C β * X 0 ^ (r + 1)) ^ N *
        pderiv 0 (C α * X 1 + C β * X 0 ^ (r + 1))))
    (hr_w : β ≠ 0 → ((r : ℤ) + 1) * (t₀ + 1) = s₀ + 1) :
    ∃ τ : nGradedTameSubgroup n K,
      xMaxSupp (D.conjAlgEquiv τ.1.1.symm) < xMaxSupp D ∧
      yMaxSupp (D.conjAlgEquiv τ.1.1.symm) ≤ yMaxSupp D := by
  classical
  let w : ℤ × ℤ := (t₀ + 1, s₀ + 1); set p := weightDegDerivation w D
  set h : MvPolynomial (Fin 2) K := C α * X 1 + C β * X 0 ^ (r + 1)
  have hp1_d : pderiv 1 h = C α := pderiv_linear_add_pow_self (by decide) α β r
  have hp0_d : pderiv 0 h = C (β * ((r : K) + 1)) * X 0 ^ r :=
    pderiv_linear_add_pow_other (by decide) α β r
  have hc0_eq : (weightHomogComponent w (p + (t₀ + 1)) (D (X 0))).coeff (Finsupp.single 1 N) =
      u * α ^ (N + 1) := by rw [hDp0, hp1_d]; exact coeff_mul_pow_pderiv_one u α β r N
  have hc0_ne : (weightHomogComponent w (p + (t₀ + 1)) (D (X 0))).coeff (Finsupp.single 1 N) ≠
      0 := hc0_eq ▸ mul_ne_zero hu0 (pow_ne_zero (N + 1) hα)
  rw [coeff_weightHomogComponent] at hc0_ne
  have hp_eq : (N : ℤ) * (s₀ + 1) = p + t₀ + 1 := by
    split_ifs at hc0_ne with hdeg
    · simp only [w, weightDeg_single_one] at hdeg; linarith
    · exact absurd rfl hc0_ne
  have hN_supp : (-1, (N : ℤ)) ∈ derivationSupp D := by
    split_ifs at hc0_ne <;>
      [exact Or.inl ⟨0, N, rfl, by simpa using hc0_ne⟩; exact absurd rfl hc0_ne]
  have hN_le : (N : ℤ) ≤ t₀ := ht₀_max _ hN_supp rfl
  rcases hs₀_mem with ⟨a, b, hab, _⟩ | ⟨a, b, hab, hs₀_hc⟩
  · exfalso; have := congrArg Prod.snd hab; dsimp at this; omega
  have hb0 : b = 0 := by have := congrArg Prod.snd hab; dsimp at this; omega
  subst hb0; have ha_s₀ : (a : ℤ) = s₀ := (congrArg Prod.fst hab).symm
  have hp_val : p = s₀ * t₀ - 1 := by
    have hle := le_weightDegDerivation_of_mem w (Finset.mem_image.mpr
      ⟨((a : ℤ), -1), (derivationSupp_finite D).mem_toFinset.mpr (Or.inr ⟨a, 0, rfl, hs₀_hc⟩), rfl⟩)
    rw [ha_s₀] at hle; have hmul_le : (t₀ - (N : ℤ)) * (s₀ + 1) ≤ 0 := by nlinarith
    have hN_eq : (N : ℤ) = t₀ := by
      by_contra hne; have := mul_pos (by omega : 0 < t₀ - N) (by omega : 0 < s₀ + 1); omega
    rw [hN_eq] at hp_eq; linarith
  have hN_eq : (N : ℤ) = t₀ := by nlinarith
  have hβ : β ≠ 0 := fun hβ0 ↦ by
    have h0 : weightHomogComponent w (p + (s₀ + 1)) (D (X 1)) = 0 := by rw [hDp1, hp0_d, hβ0]; simp
    have hc := congr_arg (fun q : MvPolynomial (Fin 2) K ↦
      q.coeff (Finsupp.single 0 a + Finsupp.single 1 0)) h0
    rw [coeff_weightHomogComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      ite_eq_left (by
        rw [weightDeg_add, weightDeg_single, weightDeg_single, coordWeight_zero, coordWeight_one,
          ha_s₀, hp_val]
        ring)] at hc; exact hs₀_hc hc
  have hr_eq : ((r : ℤ) + 1) * (t₀ + 1) = s₀ + 1 := hr_w hβ
  have hc1_eq : (weightHomogComponent w (p + (s₀ + 1)) (D (X 1))).coeff
      (Finsupp.single 0 r + Finsupp.single 1 N) = -(u * β * ((r : K) + 1) * α ^ N) := by
    have hh_eq : h = C β * X 0 ^ (r + 1) + C α * X 1 := by simp only [h]; ring
    have hmul : -(C u * h ^ N * (C (β * ((r : K) + 1)) * X 0 ^ r)) =
        C (-(u * β * ((r : K) + 1))) * (X 0 ^ r * h ^ N) := by simp [C_mul]; ring
    have hadd : Finsupp.single (0 : Fin 2) r + Finsupp.single 1 N =
        Finsupp.single 0 r + Finsupp.single 1 N := rfl
    have hcoeff_hN : (h ^ N).coeff (Finsupp.single 1 N) = α ^ N := by
      have hbin := coeff_bin_pow_extreme (K := K) 1 0 (by decide) α β 0 r N
      simpa only [zero_add, one_mul, pow_one, h] using hbin
    rw [hDp1, hp0_d, hmul, coeff_C_mul, X_pow_eq_monomial, coeff_monomial_mul, one_mul,
      hcoeff_hN]; ring
  have hc1_ne : (D (X 1)).coeff (Finsupp.single 0 r + Finsupp.single 1 N) ≠ 0 := by
    have hne : (weightHomogComponent w (p + (s₀ + 1)) (D (X 1))).coeff
        (Finsupp.single 0 r + Finsupp.single 1 N) ≠ 0 := by
      rw [hc1_eq, neg_ne_zero]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hu0 hβ) (by exact_mod_cast Nat.succ_ne_zero r))
        (pow_ne_zero N hα)
    rw [coeff_weightHomogComponent] at hne; split_ifs at hne <;> [exact hne; exact absurd rfl hne]
  have hr_mod : (r : ZMod n) = 0 := by
    have hdeg1 : ((Finsupp.single (0 : Fin 2) r + Finsupp.single 1 N).degree : ZMod n) = 1 :=
      hDn.2 _ (mem_support_iff.mpr hc1_ne)
    have hdeg0 : ((Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 N).degree : ZMod n) = 1 := by
      rcases hN_supp with ⟨a', b', hab', hc0⟩ | ⟨a', b', hab', _⟩
      · have ha' : a' = 0 := by have := congrArg Prod.fst hab'; dsimp at this; omega
        have hb' : b' = N := by have := congrArg Prod.snd hab'; dsimp at this; omega
        subst ha'; subst hb'; exact hDn.1 _ (mem_support_iff.mpr hc0)
      · exfalso; have := congrArg Prod.fst hab'; dsimp at this; omega
    simp only [map_add, Finsupp.degree_single, Nat.cast_add, zero_add] at hdeg0 hdeg1
    linear_combination hdeg1 - hdeg0
  have hmem_piece : Polynomial.aeval (X 0) (Polynomial.C β * Polynomial.X ^ (r + 1)) ∈
      nGradedPiece n K 1 := by
    intro d hd
    rw [show Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K)
        (Polynomial.C β * Polynomial.X ^ (r + 1)) = monomial (Finsupp.single 0 (r + 1)) β by
        rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq,
          ← C_mul_X_pow_eq_monomial], support_monomial] at hd
    split_ifs at hd <;> [simp at hd;
      rw [Finset.mem_singleton.mp hd, Finsupp.degree_single, Nat.cast_add, Nat.cast_one, hr_mod,
        zero_add]]
  let τ := nGradedElementary_X_zero n K α hα (Polynomial.C β * Polynomial.X ^ (r + 1)) hmem_piece
  have hτ0 : τ.1.1 (X 0) = X 0 := nGradedElementary_X_zero_apply_X_zero _ _ _ _ _ _
  have hτ1 : τ.1.1 (X 1) = h := by
    rw [nGradedElementary_X_zero_apply_X_one]; simp [h, algebraMap_eq]
  have hτ_symm0 : τ.1.1.symm (X 0) = X 0 := τ.1.1.injective (by rw [τ.1.1.apply_symm_apply, hτ0])
  have hτ_symm1 : τ.1.1.symm (X 1) = C α⁻¹ * (X 1 - C β * X 0 ^ (r + 1)) := τ.1.1.injective (by
    rw [τ.1.1.apply_symm_apply, map_mul, map_sub, map_mul, map_pow, ← algebraMap_eq, τ.1.1.commutes,
      τ.1.1.commutes, algebraMap_eq, hτ0, hτ1]
    simp only [h]
    have hinv : (C α⁻¹ * C α : MvPolynomial (Fin 2) K) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ hα, C_1]
    calc
      (X 1 : MvPolynomial (Fin 2) K) = (C α⁻¹ * C α) * X 1 := by rw [hinv, one_mul]
      _ = C α⁻¹ * (C α * X 1 + C β * X 0 ^ (r + 1) - C β * X 0 ^ (r + 1)) := by ring)
  have hτ_symm_h : τ.1.1.symm h = X 1 := τ.1.1.injective (by rw [τ.1.1.apply_symm_apply, hτ1])
  have hsymm_w0 : τ.1.1.symm (X 0) ∈ weightPiece w K w.1 := by
    rw [hτ_symm0]; simpa using X_mem_weightPiece w K 0
  have hsymm_w1 : τ.1.1.symm (X 1) ∈ weightPiece w K w.2 := by
    rw [hτ_symm1, mul_sub]; refine (weightPiece w K w.2).sub_mem ?_ ?_
    · rw [← smul_eq_C_mul]
      exact (weightPiece w K w.2).smul_mem α⁻¹ (by simpa using X_mem_weightPiece w K 1)
    · rw [← mul_assoc, ← C_mul, ← smul_eq_C_mul]
      refine (weightPiece w K w.2).smul_mem (α⁻¹ * β) fun d hd ↦ ?_
      rw [X_pow_eq_monomial, support_monomial] at hd
      simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hd
      rw [hd, weightDeg_single_zero, Nat.cast_add, Nat.cast_one]; exact hr_eq
  obtain ⟨_, hmap_lt⟩ :=
    algHom_maps_weightPiece_and_weightLt w τ.1.1.symm.toAlgHom hsymm_w0 hsymm_w1
  set D' := D.conjAlgEquiv τ.1.1.symm
  set R₀ := D (X 0) - weightHomogComponent w (p + w.1) (D (X 0))
  set R₁ := D (X 1) - weightHomogComponent w (p + w.2) (D (X 1))
  have hR₀ : R₀ ∈ weightLt w K (p + w.1) := by
    simpa [R₀] using sub_top_weightHomogDerivation_mem_weightLt w D 0
  have hR₁ : R₁ ∈ weightLt w K (p + w.2) := by
    simpa [R₁] using sub_top_weightHomogDerivation_mem_weightLt w D 1
  have hD'0_split : D' (X 0) = C (u * α) * X 1 ^ N + τ.1.1.symm R₀ := by
    change τ.1.1.symm (D (τ.1.1.symm.symm (X 0))) = _
    rw [AlgEquiv.symm_symm, hτ0,
      show D (X 0) = weightHomogComponent w (p + w.1) (D (X 0)) + R₀ by ring, map_add]; congr 1
    have htop0 : weightHomogComponent w (p + w.1) (D (X 0)) = C (u * α) * h ^ N := by
      dsimp only [w] at hDp0 ⊢; rw [hDp0, hp1_d]; simp [C_mul]; ring
    rw [htop0, map_mul, map_pow, ← algebraMap_eq, τ.1.1.symm.commutes, algebraMap_eq, hτ_symm_h]
  have hD'1_lt : D' (X 1) ∈ weightLt w K (p + w.2) := by
    have hDh : D h = C α * D (X 1) + C (β * ((r : K) + 1)) * X 0 ^ r * D (X 0) := by
      dsimp only [h]; rw [map_add, ← smul_eq_C_mul, D.map_smul, ← smul_eq_C_mul, D.map_smul,
        derivation_map_pow, Nat.add_sub_cancel, smul_eq_C_mul, smul_eq_C_mul]
      simp only [Nat.cast_add, Nat.cast_one, C_add, C_mul, C_1]; ring
    have htop_cancel : C α * weightHomogComponent w (p + w.2) (D (X 1)) +
        C (β * ((r : K) + 1)) * X 0 ^ r * weightHomogComponent w (p + w.1) (D (X 0)) = 0 := by
      dsimp only [w] at hDp0 hDp1 ⊢; rw [hDp0, hDp1, hp0_d, hp1_d]; ring
    have hDh_lt : D h ∈ weightLt w K (p + w.2) := by
      rw [show D h = C α * R₁ + C (β * ((r : K) + 1)) * X 0 ^ r * R₀ by
        rw [hDh, show D (X 0) = weightHomogComponent w (p + w.1) (D (X 0)) + R₀ by ring,
          show D (X 1) = weightHomogComponent w (p + w.2) (D (X 1)) + R₁ by ring]
        linear_combination htop_cancel]
      refine (weightLt w K (p + w.2)).add_mem
        (by rw [← smul_eq_C_mul]; exact (weightLt w K (p + w.2)).smul_mem α hR₁) ?_
      have hXr : C (β * ((r : K) + 1)) * X 0 ^ r ∈ weightPiece w K ((r : ℤ) * w.1) := by
        rw [← smul_eq_C_mul]; refine (weightPiece w K ((r : ℤ) * w.1)).smul_mem _ fun d hd ↦ ?_
        rw [X_pow_eq_monomial, support_monomial] at hd
        split_ifs at hd <;> [simp at hd; rw [Finset.mem_singleton.mp hd, weightDeg_single_zero]]
      have hmul := weightPiece_mul_weightLt w K ((r : ℤ) * w.1) (p + w.1) hXr hR₀
      rwa [show (r : ℤ) * w.1 + (p + w.1) = p + w.2 by dsimp only [w]; linarith] at hmul
    change τ.1.1.symm (D (τ.1.1.symm.symm (X 1))) ∈ _
    rw [AlgEquiv.symm_symm, hτ1]; exact hmap_lt (p + w.2) (D h) hDh_lt
  have hs₀_le_x : s₀ + 1 ≤ (xMaxSupp D : ℤ) := by
    have hst_mem_Sx : (s₀, -1) ∈ (derivationSupp_finite D).toFinset.filter (fun st ↦ st.2 = -1) :=
      Finset.mem_filter.mpr
        ⟨(derivationSupp_finite D).mem_toFinset.mpr
          (Or.inr ⟨a, 0, Prod.ext ha_s₀.symm rfl, hs₀_hc⟩), rfl⟩
    have hle := Finset.le_sup (f := fun st : ℤ × ℤ ↦ (st.1 + 1).toNat) hst_mem_Sx
    change (s₀ + 1).toNat ≤ xMaxSupp D at hle
    omega
  refine ⟨τ, xMaxSupp_lt_of_forall (by omega) fun a' ha' ↦ ?_, ?_⟩
  · have hdeg := hD'1_lt (Finsupp.single 0 a' + Finsupp.single 1 0) (mem_support_iff.mpr ha')
    simp only [w, weightDeg_add, weightDeg_single_zero, weightDeg_single_one, Nat.cast_zero,
      zero_mul, add_zero, hp_val] at hdeg
    have hlt_s₀ : (a' : ℤ) < s₀ := by nlinarith
    omega
  · refine xMaxSupp_le_of_forall fun b' hb' ↦ ?_
    change ((swapAut (R := K) (0 : Fin 2) 1)
      (D' ((swapAut (R := K) (0 : Fin 2) 1).symm (X 1)))).coeff
        (Finsupp.single 0 b' + Finsupp.single 1 0) ≠ 0 at hb'
    rw [swapAut_symm, swapAut_X_right, swapAut_apply_coeff, hD'0_split] at hb'
    have hmem := mem_support_iff.mpr hb'
    have hdeg_le : weightDeg w (Finsupp.single 0 0 + Finsupp.single 1 b') ≤ p + w.1 := by
      rcases Finset.mem_union.mp (support_add hmem) with h1 | h2
      · rw [← smul_eq_C_mul] at h1; have h1' := support_smul h1
        rw [X_pow_eq_monomial, support_monomial] at h1'
        split_ifs at h1' <;> [simp at h1';
          (rw [Finset.mem_singleton.mp h1', weightDeg_single_one, hN_eq, hp_val]
           dsimp only [w]; ring_nf; exact le_rfl)]
      · exact le_of_lt ((hmap_lt (p + w.1) R₀ hR₀) _ h2)
    simp only [w, weightDeg_add, weightDeg_single_zero, weightDeg_single_one, Nat.cast_zero,
      zero_mul, zero_add, hp_val] at hdeg_le
    have hle_t₀ : (b' : ℤ) ≤ t₀ := by nlinarith
    have ht₀_le_y : t₀ + 1 ≤ (yMaxSupp D : ℤ) := by
      have ht₀_sw :
          (t₀, -1) ∈ derivationSupp (D.conjAlgEquiv (swapAut (R := K) (0 : Fin 2) 1)) :=
        (derivationSupp_conj_swapAut D _).mpr ht₀_mem
      have hmem_Sy : (t₀, -1) ∈ (derivationSupp_finite
          (D.conjAlgEquiv (swapAut (R := K) (0 : Fin 2) 1))).toFinset.filter
          (fun st ↦ st.2 = -1) :=
        Finset.mem_filter.mpr ⟨(derivationSupp_finite _).mem_toFinset.mpr ht₀_sw, rfl⟩
      have hle := Finset.le_sup (f := fun st : ℤ × ℤ ↦ (st.1 + 1).toNat) hmem_Sy
      have hyeq : yMaxSupp D = xMaxSupp (D.conjAlgEquiv (swapAut (R := K) (0 : Fin 2) 1)) := rfl
      have hle' : ((t₀ + 1).toNat : ℤ) ≤ (yMaxSupp D : ℤ) := by
        rw [hyeq]; exact Int.ofNat_le.mpr hle
      have hto : ((t₀ + 1).toNat : ℤ) = t₀ + 1 := Int.toNat_of_nonneg (by omega)
      omega
    have hbn : (b' : ℤ) ≤ (yMaxSupp D : ℤ) - 1 := by
      have h1 : (b' : ℤ) + 1 ≤ t₀ + 1 := by omega
      have h2 := le_trans h1 ht₀_le_y
      omega
    exact hbn

private lemma swapAut_caseB_data {n : ℕ} {K : Type*} [Field K] (D : PlaneDer K)
    (sw : nGradedTameSubgroup n K) (hsw : sw.1.1 = swapAut (R := K) (0 : Fin 2) 1)
    (s₀ t₀ : ℤ) (u : K) (N : ℕ) (α β : K) (r : ℕ)
    (hDp0 : weightHomogComponent (t₀ + 1, s₀ + 1)
        (weightDegDerivation (t₀ + 1, s₀ + 1) D + (t₀ + 1)) (D (X 0)) =
      C u * (C α * X 0 + C β * X 1 ^ (r + 1)) ^ N *
        pderiv 1 (C α * X 0 + C β * X 1 ^ (r + 1)))
    (hDp1 : weightHomogComponent (t₀ + 1, s₀ + 1)
        (weightDegDerivation (t₀ + 1, s₀ + 1) D + (s₀ + 1)) (D (X 1)) =
      -(C u * (C α * X 0 + C β * X 1 ^ (r + 1)) ^ N *
        pderiv 0 (C α * X 0 + C β * X 1 ^ (r + 1)))) :
    let D_sw := D.conjAlgEquiv sw.1.1.symm
    D_sw = D.conjAlgEquiv (swapAut (R := K) (0 : Fin 2) 1) ∧
    weightDegDerivation (s₀ + 1, t₀ + 1) D_sw = weightDegDerivation (t₀ + 1, s₀ + 1) D ∧
    weightHomogComponent (s₀ + 1, t₀ + 1)
        (weightDegDerivation (s₀ + 1, t₀ + 1) D_sw + (s₀ + 1)) (D_sw (X 0)) =
      C (-u) * (C α * X 1 + C β * X 0 ^ (r + 1)) ^ N *
        pderiv 1 (C α * X 1 + C β * X 0 ^ (r + 1)) ∧
    weightHomogComponent (s₀ + 1, t₀ + 1)
        (weightDegDerivation (s₀ + 1, t₀ + 1) D_sw + (t₀ + 1)) (D_sw (X 1)) =
      -(C (-u) * (C α * X 1 + C β * X 0 ^ (r + 1)) ^ N *
        pderiv 0 (C α * X 1 + C β * X 0 ^ (r + 1))) := by
  intro D_sw
  have hsw_symm : sw.1.1.symm = swapAut (R := K) (0 : Fin 2) 1 := by rw [hsw, swapAut_symm]
  have hD_sw_eq : D_sw = D.conjAlgEquiv (swapAut (R := K) (0 : Fin 2) 1) := by
    dsimp [D_sw]; rw [hsw_symm]
  set p := weightDegDerivation (t₀ + 1, s₀ + 1) D
  have hp_sw : weightDegDerivation (s₀ + 1, t₀ + 1) D_sw = p := by
    refine weightDegDerivation_eq_of_weightSupport_eq _ _ ?_
    ext q
    simp only [mem_weightSupport_iff_exists_derivationSupp, hD_sw_eq, derivationSupp_conj_swapAut]
    exact ⟨fun ⟨st, hst, hq⟩ ↦ ⟨(st.2, st.1), hst, by rw [← hq]; ring⟩,
      fun ⟨st, hst, hq⟩ ↦ ⟨(st.2, st.1), hst, by rw [← hq]; ring⟩⟩
  set h : MvPolynomial (Fin 2) K := C α * X 0 + C β * X 1 ^ (r + 1)
  set h' : MvPolynomial (Fin 2) K := C α * X 1 + C β * X 0 ^ (r + 1)
  have hsw_h : swapAut (R := K) (0 : Fin 2) 1 h = h' := by
    rw [map_add, map_mul, map_mul, map_pow, ← algebraMap_eq,
      (swapAut (R := K) (0 : Fin 2) 1).commutes, (swapAut (R := K) (0 : Fin 2) 1).commutes,
      algebraMap_eq, swapAut_X_left, swapAut_X_right]
  have hsw_p0 : swapAut (R := K) (0 : Fin 2) 1 (pderiv 0 h) = pderiv 1 h' := by
    rw [pderiv_linear_add_pow_self (by decide), ← algebraMap_eq,
      (swapAut (R := K) (0 : Fin 2) 1).commutes, algebraMap_eq,
      pderiv_linear_add_pow_self (by decide)]
  have hsw_p1 : swapAut (R := K) (0 : Fin 2) 1 (pderiv 1 h) = pderiv 0 h' := by
    rw [pderiv_linear_add_pow_other (by decide), map_mul, map_pow, ← algebraMap_eq,
      (swapAut (R := K) (0 : Fin 2) 1).commutes, algebraMap_eq, swapAut_X_right,
      pderiv_linear_add_pow_other (by decide)]
  have hDsw0 : D_sw (X 0) = swapAut (R := K) (0 : Fin 2) 1 (D (X 1)) := by
    change sw.1.1.symm (D (sw.1.1.symm.symm (X 0))) = _
    rw [AlgEquiv.symm_symm, hsw, swapAut_X_left, swapAut_symm]
  have hDsw1 : D_sw (X 1) = swapAut (R := K) (0 : Fin 2) 1 (D (X 0)) := by
    change sw.1.1.symm (D (sw.1.1.symm.symm (X 1))) = _
    rw [AlgEquiv.symm_symm, hsw, swapAut_X_right, swapAut_symm]
  refine ⟨hD_sw_eq, hp_sw, ?_, ?_⟩
  · rw [hp_sw, hDsw0, swapAut_weightHomogComponent, hDp1, map_neg, map_mul, map_mul, map_pow,
      ← algebraMap_eq, (swapAut (R := K) (0 : Fin 2) 1).commutes, algebraMap_eq, hsw_h, hsw_p0,
      C_neg]; ring
  · rw [hp_sw, hDsw1, swapAut_weightHomogComponent, hDp0, map_mul, map_mul, map_pow,
      ← algebraMap_eq, (swapAut (R := K) (0 : Fin 2) 1).commutes, algebraMap_eq, hsw_h, hsw_p1,
      C_neg]; ring

/-- **Triangulation of locally nilpotent `n`-graded derivations** (Aitzhanova–Umirbaev,
Proposition 2, symmetric inverse-conjugate form): for `n ≥ 2` and `char K = 0`, every locally
nilpotent `n`-graded derivation `D` of `K[X_0, X_1]` satisfies
`D.conjAlgEquiv α.1.1.symm = Polynomial.aeval (X 1) f • pderiv 0` for some
`α ∈ nGradedTameSubgroup n K` and `f : K[X]` with `Polynomial.aeval (X 1) f ∈ nGradedPiece n K 1`.
-/
theorem exists_nGradedTame_conjAlgEquiv_eq_symm {n : ℕ} (hn : 2 ≤ n)
    {K : Type*} [Field K] [CharZero K]
    {D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}
    (hDn : IsNGradedDerivation n D) (hD : D.IsLocallyNilpotent) :
    ∃ (α : nGradedTameSubgroup n K) (f : K[X]),
      Polynomial.aeval (X 1) f ∈ nGradedPiece n K 1 ∧
        D.conjAlgEquiv α.1.1.symm =
          (Polynomial.aeval (X (1 : Fin 2)) f : MvPolynomial (Fin 2) K) • pderiv 0 := by
  induction hm : xMaxSupp D + yMaxSupp D using Nat.strong_induction_on generalizing D with
  | ind m ih =>
    by_cases hX1 : D (X 1) = 0
    · obtain ⟨f, hf⟩ := exists_aeval_X_one_of_isLocallyNilpotent_apply_X_one_eq_zero hD hX1
      refine ⟨1, f, by simpa [← hf] using hDn.1, MvPolynomial.derivation_ext fun i ↦ ?_⟩
      change D (X i) =
        (Polynomial.aeval (X (1 : Fin 2)) f : MvPolynomial (Fin 2) K) * pderiv (0 : Fin 2) (X i)
      fin_cases i <;> simp [hf, hX1]
    · by_cases hX0 : D (X 0) = 0
      · obtain ⟨sw, hsw⟩ := swapAut_mem_nGradedTameSubgroup n K
        set D₁ := D.conjAlgEquiv sw.1.1.symm
        have hDn₁ : IsNGradedDerivation n D₁ := isNGradedDerivation_conjAlgEquiv hDn sw
        have hD₁ : D₁.IsLocallyNilpotent := (D.isLocallyNilpotent_conjAlgEquiv_iff _).mpr hD
        have hX1' : D₁ (X 1) = 0 := by
          change sw.1.1.symm (D (sw.1.1.symm.symm (X 1))) = 0
          rw [AlgEquiv.symm_symm, hsw, swapAut_X_right, hX0, map_zero]
        obtain ⟨f, hf⟩ := exists_aeval_X_one_of_isLocallyNilpotent_apply_X_one_eq_zero hD₁ hX1'
        refine ⟨sw, f, by simpa [← hf] using hDn₁.1, MvPolynomial.derivation_ext fun i ↦ ?_⟩
        fin_cases i <;> [
          (change D₁ (X 0) = (Polynomial.aeval (X (1 : Fin 2)) f : MvPolynomial (Fin 2) K) *
             pderiv (0 : Fin 2) (X 0); simp [hf]);
          (change D₁ (X 1) = (Polynomial.aeval (X (1 : Fin 2)) f : MvPolynomial (Fin 2) K) *
             pderiv (0 : Fin 2) (X 1); simp [hX1'])]
      · obtain ⟨hx_ge, hs₀_mem, hs₀_max⟩ := xMaxSupp_spec hD hX1
        obtain ⟨hy_ge, ht₀_mem, ht₀_max⟩ := yMaxSupp_spec hD hX0
        set s₀ : ℤ := (xMaxSupp D : ℤ) - 1; set t₀ : ℤ := (yMaxSupp D : ℤ) - 1
        have hs₀_nn : 0 ≤ s₀ := by dsimp [s₀]; omega
        have ht₀_nn : 0 ≤ t₀ := by dsimp [t₀]; omega
        let w : ℤ × ℤ := (t₀ + 1, s₀ + 1); set p := weightDegDerivation w D
        have hw1 : 0 < w.1 := by dsimp [w]; omega
        have hw2 : 0 < w.2 := by dsimp [w]; omega
        have hD0 : D ≠ 0 := fun h ↦ hX1 (by simp [h])
        have hHom0 : (weightHomogDerivation w D p) (X 0) ∈ weightPiece w K (p + w.1) := by
          rw [weightHomogDerivation_apply_X]; exact weightHomogComponent_mem_weightPiece w _ _
        have hHom1 : (weightHomogDerivation w D p) (X 1) ∈ weightPiece w K (p + w.2) := by
          rw [weightHomogDerivation_apply_X]; exact weightHomogComponent_mem_weightPiece w _ _
        obtain ⟨u, hu0, N, h, hDp0_eq, hDp1_eq, hcases⟩ :=
          posWeight_homog_lnd_structure w hw1 hw2 p
            (isLocallyNilpotent_top_weightHomogDerivation w hD)
            (weightHomogDerivation_top_ne_zero w hD0) hHom0 hHom1
        rw [weightHomogDerivation_apply_X] at hDp0_eq hDp1_eq
        rcases hcases with ⟨α, β, r, hα, hh_eq, hr_w⟩ | ⟨α, β, r, hα, hh_eq, hr_w⟩
        · obtain ⟨τ, hlt_x, hle_y⟩ := caseA_nGradedTame_step hn hDn s₀ t₀ hs₀_nn ht₀_nn
            hs₀_mem ht₀_mem ht₀_max u hu0 N α β r hα
            (by rw [← hh_eq]; exact hDp0_eq) (by rw [← hh_eq]; exact hDp1_eq) hr_w
          set D' := D.conjAlgEquiv τ.1.1.symm
          obtain ⟨σ, f, hf, hconj⟩ := ih (xMaxSupp D' + yMaxSupp D') (by omega)
            (isNGradedDerivation_conjAlgEquiv hDn τ)
            ((D.isLocallyNilpotent_conjAlgEquiv_iff _).mpr hD) rfl
          exact ⟨τ * σ, f, hf, by rw [conjAlgEquiv_mul_symm]; exact hconj⟩
        · obtain ⟨sw, hsw⟩ := swapAut_mem_nGradedTameSubgroup n K
          obtain ⟨hD_sw_eq, _, hDp0_sw, hDp1_sw⟩ := swapAut_caseB_data D sw hsw s₀ t₀ u N α β r
            (by simpa [w, hh_eq] using hDp0_eq)
            (by simpa [w, hh_eq] using hDp1_eq)
          set D_sw := D.conjAlgEquiv sw.1.1.symm
          have ht₀_mem_sw : (t₀, -1) ∈ derivationSupp D_sw :=
            hD_sw_eq ▸ (derivationSupp_conj_swapAut D _).mpr ht₀_mem
          have hs₀_mem_sw : (-1, s₀) ∈ derivationSupp D_sw :=
            hD_sw_eq ▸ (derivationSupp_conj_swapAut D _).mpr hs₀_mem
          have hs₀_max_sw : ∀ st ∈ derivationSupp D_sw, st.1 = -1 → st.2 ≤ s₀ :=
            fun st hst hst1 ↦ hs₀_max (st.2, st.1)
              ((derivationSupp_conj_swapAut D _).mp (hD_sw_eq ▸ hst)) hst1
          obtain ⟨τ, hlt_x, hle_y⟩ := caseA_nGradedTame_step hn
            (isNGradedDerivation_conjAlgEquiv hDn sw) t₀ s₀ ht₀_nn hs₀_nn
            ht₀_mem_sw hs₀_mem_sw hs₀_max_sw (-u) (neg_ne_zero.mpr hu0) N α β r hα
            hDp0_sw hDp1_sw hr_w
          set τ' := sw * τ; set D' := D.conjAlgEquiv τ'.1.1.symm
          have hlt_sum : xMaxSupp D' + yMaxSupp D' < m := by
            have hconj : D' = (D.conjAlgEquiv sw.1.1.symm).conjAlgEquiv τ.1.1.symm :=
              conjAlgEquiv_mul_symm D sw τ
            have hxsw : xMaxSupp (D.conjAlgEquiv sw.1.1.symm) = yMaxSupp D := by
              rw [show D.conjAlgEquiv sw.1.1.symm = D.conjAlgEquiv (swapAut (R := K) (0 : Fin 2) 1)
                from hD_sw_eq]
            have hysw : yMaxSupp (D.conjAlgEquiv sw.1.1.symm) = xMaxSupp D := by
              rw [show D.conjAlgEquiv sw.1.1.symm = D.conjAlgEquiv (swapAut (R := K) (0 : Fin 2) 1)
                from hD_sw_eq, yMaxSupp_conj_swapAut]
            rw [← hconj] at hlt_x hle_y
            omega
          obtain ⟨σ, f, hf, hconj⟩ := ih (xMaxSupp D' + yMaxSupp D') hlt_sum
            (isNGradedDerivation_conjAlgEquiv hDn τ')
            ((D.isLocallyNilpotent_conjAlgEquiv_iff _).mpr hD) rfl
          exact ⟨τ' * σ, f, hf, by rw [conjAlgEquiv_mul_symm]; exact hconj⟩

/-- **Triangulation of locally nilpotent `n`-graded derivations** (Aitzhanova–Umirbaev,
Proposition 2): for `n ≥ 2` and `char K = 0`, every locally nilpotent `n`-graded derivation `D`
of `K[X_0, X_1]` is conjugated by a tame `n`-graded automorphism `α ∈ nGradedTameSubgroup n K`
to `f(X_1) • pderiv 0` for some `f : K[X]` with `Polynomial.aeval (X 1) f ∈ nGradedPiece n K 1`.
-/
theorem exists_nGradedTame_conjAlgEquiv_eq {n : ℕ} (hn : 2 ≤ n)
    {K : Type*} [Field K] [CharZero K]
    {D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}
    (hDn : IsNGradedDerivation n D) (hD : D.IsLocallyNilpotent) :
    ∃ (α : nGradedTameSubgroup n K) (f : K[X]),
      Polynomial.aeval (X 1) f ∈ nGradedPiece n K 1 ∧
        D.conjAlgEquiv α.1.1 =
          (Polynomial.aeval (X (1 : Fin 2)) f : MvPolynomial (Fin 2) K) • pderiv 0 := by
  obtain ⟨α, f, hf, hconj⟩ := exists_nGradedTame_conjAlgEquiv_eq_symm hn hDn hD
  refine ⟨α⁻¹, f, hf, ?_⟩
  have hinv : (α⁻¹ : nGradedTameSubgroup n K).1.1 = α.1.1.symm := rfl; rw [hinv, hconj]

/-- Every locally nilpotent `n`-graded derivation of `K[X_0, X_1]` (`n ≥ 2`, `char K = 0`) is
triangulable. -/
theorem IsTriangulablePlaneDerivation.of_isLocallyNilpotent_isNGraded {n : ℕ} (hn : 2 ≤ n)
    {K : Type*} [Field K] [CharZero K]
    {D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)}
    (hDn : IsNGradedDerivation n D) (hD : D.IsLocallyNilpotent) :
    IsTriangulablePlaneDerivation D := by
  obtain ⟨α, f, _, hconj⟩ := exists_nGradedTame_conjAlgEquiv_eq_symm hn hDn hD
  exact ⟨α.1.1, ⟨f, by rw [hconj]; simp⟩, ⟨0, by rw [hconj]; simp⟩⟩

end TriangulationTheorem

/-! ### Non-vacuity benchmark witness on K[X_0, X_1] over Q -/

section BenchmarkWitnesses

/-- Non-vacuity witness: the cubic `2`-graded triangular derivation
`X_1^3 ∂_{X_0}` on `ℚ[X_0, X_1]` is `2`-graded and triangulable (hence locally nilpotent). -/
theorem benchmark_cubic_two_graded_triangulable :
    IsNGradedDerivation 2
        ((X 1 : MvPolynomial (Fin 2) ℚ) ^ 3 • pderiv (R := ℚ) (σ := Fin 2) 0) ∧
      IsTriangulablePlaneDerivation
        ((X 1 : MvPolynomial (Fin 2) ℚ) ^ 3 • pderiv (R := ℚ) (σ := Fin 2) 0) := by
  set D : PlaneDer ℚ := (X 1 : MvPolynomial (Fin 2) ℚ) ^ 3 • pderiv 0
  have hDn : IsNGradedDerivation 2 D := by
    rw [isNGradedDerivation_iff]; refine ⟨?_, ?_⟩
    · have h0 : D (X 0) = X 1 ^ 3 := by
        change (X 1 : MvPolynomial (Fin 2) ℚ) ^ 3 * pderiv 0 (X 0) = _; simp
      rw [h0, mem_nGradedPiece_iff]; intro d hd; rw [X_pow_eq_monomial, support_monomial] at hd
      split_ifs at hd
      · simp at hd
      · rw [Finset.mem_singleton.mp hd, Finsupp.degree_single]; decide
    · have h1 : D (X 1) = 0 := by
        change (X 1 : MvPolynomial (Fin 2) ℚ) ^ 3 * pderiv 0 (X 1) = 0; simp
      rw [h1]; exact (nGradedPiece 2 ℚ 1).zero_mem
  have htri : IsTriangularPlaneDerivation D :=
    ⟨⟨Polynomial.X ^ 3, by
        change (X 1 : MvPolynomial (Fin 2) ℚ) ^ 3 * pderiv 0 (X 0) = _; simp⟩,
      ⟨0, by change (X 1 : MvPolynomial (Fin 2) ℚ) ^ 3 * pderiv 0 (X 1) = C 0; simp⟩⟩
  exact ⟨hDn, IsTriangulablePlaneDerivation.of_isLocallyNilpotent_isNGraded (by decide) hDn
    htri.isLocallyNilpotent⟩

end BenchmarkWitnesses

end Papers.arxiv_2210_12781

