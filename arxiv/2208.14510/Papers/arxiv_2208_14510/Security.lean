module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ke, Minqing Zhang, Xinpeng Zhang,
   Yiliang Han, Jia Liu, "Reversible Data hiding in Encrypted Domain with Public Key Embedding
   Mechanism", arXiv:2208.14510, https://arxiv.org/abs/2208.14510. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Entropy
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2208_14510.PKRER

import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Security and Entropy Analysis of PKR-ER

This module formalizes the theoretical security analysis of PKR-ER from `arXiv:2208.14510`
(Section IV.B.2, Equations (32)–(36), ciphertext uniformity, and information entropy).

## Main results

* `Papers.arxiv_2208_14510.pkrSign_eq_of_small_noise`: under `|eᵀ a_r| < Q_step` (or more
  generally `|eᵀ a_r| < ⌊q / 2⌋ - ⌊q / 4⌋`), `pkrSign q λ` depends exclusively on the sign of
  `eᵀ a_r` and is completely independent of the plaintext bit `m` and secret key `s`
  (Eqs. (32)–(35)).
* `Papers.arxiv_2208_14510.pkr_sign_posterior_eq_prior`: observing `γ` leaves the posterior
  distribution over `(m, s)` identical to the prior (one-way attribute of PEK).
* `Papers.arxiv_2208_14510.pkr_sign_prob_gaussian_eq_half`: for continuous zero-mean Gaussian
  noise `N(0, v)` (`v ≠ 0`), `P(X ∈ [0, a)) = P(X ∈ (-a, 0))` and both conditional and
  unconditional sign probabilities equal `1 / 2` (Eq. (36)).
* `Papers.arxiv_2208_14510.pkr_sign_prob_discrete_symmetric` and
  `pkr_sign_prob_discrete_atom_zero_counterexample`: exact discrete symmetry formula
  `P(γ = +1) = (1 + P(E = 0)) / 2`, `P(γ = -1) = (1 - P(E = 0)) / 2`, with counterexample when
  `P(E = 0) > 0`.
* `Papers.arxiv_2208_14510.pkr_eq35_boundary_counterexample`: boundary discrepancy at
  `eᵀ a_r = ⌊3 q / 4⌋` when `q ≡ 1 (mod 4)` under the looser range in Section IV.B.2.
* `Papers.arxiv_2208_14510.pkr_marked_ciphertext_uniform` and
  `pkr_lwe_marked_ciphertext_uniform`: consistent security of embedding preserving the uniform
  distribution on `ZMod q`.
* `Papers.arxiv_2208_14510.pkr_ideal_entropy_eq_log2`, `pkr_entropy_le_ideal`, and
  `pkr_entropy_marked_ge`: ideal Galois-field entropy `H_ideal = log₂ q` and entropy non-decrease
  `H(c') ≥ H(c)` under independent ciphertext recoding.
-/

public section

namespace Papers.arxiv_2208_14510

open Matrix
open scoped BigOperators NNReal

/-! ### One-Way Attribute of PEK: Sign Factor Distribution (Eqs. (32)–(36)) -/

/-- Exact region characterization of `pkrSign q lam = 1` (Eq. (32)). -/
theorem pkrSign_eq_one_iff (q : ℕ) (lam : ZMod q) :
    pkrSign q lam = 1 ↔ lam.val < q / 4 ∨ (q / 2 ≤ lam.val ∧ lam.val < 3 * q / 4) := by
  rw [pkrSign_eq_ite]
  split_ifs with h <;> simp [h]

/-- Exact region characterization of `pkrSign q lam = -1` (Eq. (33)). -/
theorem pkrSign_eq_neg_one_iff (q : ℕ) (lam : ZMod q) :
    pkrSign q lam = -1 ↔
      (q / 4 ≤ lam.val ∧ lam.val < q / 2) ∨ 3 * q / 4 ≤ lam.val := by
  rw [pkrSign_eq_ite]
  split_ifs with h
  · constructor
    · intro h1; cases h1
    · intro h2
      rcases h with h | h <;> rcases h2 with h2 | h2 <;> omega
  · push Not at h
    constructor
    · intro _
      by_cases hlt : lam.val < q / 2
      · exact Or.inl ⟨h.1, hlt⟩
      · exact Or.inr (h.2 (le_of_not_gt hlt))
    · intro _; rfl

/-- Deterministic reduction underlying Eqs. (34)–(35): whenever the integer inner-product noise
`E = eᵀ a_r` satisfies `|E| < ⌊q / 4⌋` (in particular whenever `2^(N + 2) ≤ q` and
`|E| < Q_step`), the sign factor `γ = pkrSign q λ` equals `+1` if `0 ≤ E` and `-1` if `E < 0`,
independent of the plaintext bit `m` and secret key `s`. -/
theorem pkrSign_eq_of_small_noise {n d q : ℕ}
    (A : Matrix (Fin n) (Fin d) (ZMod q)) (s : Fin n → ZMod q) (e : Fin d → ℤ)
    (m : Bool) (ar : Fin d → Bool)
    (hnoise : |intNoiseInner e ar| < (q / 4 : ℕ)) :
    let pk := lweKeyGenPublic A s (fun j ↦ (e j : ZMod q))
    let ct := lweEncrypt pk m ar
    pkrSign q (lweQuantVar s ct) = if 0 ≤ intNoiseInner e ar then 1 else -1 := by
  dsimp only
  rw [lweQuantVar_lweEncrypt, ← intNoiseInner_cast_eq_dotProduct]
  set E : ℤ := intNoiseInner e ar
  have hE_lo : -((q / 4 : ℕ) : ℤ) < E := by linarith [(abs_lt.mp hnoise).1]
  have hE_hi : E < ((q / 4 : ℕ) : ℤ) := (abs_lt.mp hnoise).2
  have hpos_q4 : 0 < q / 4 := by
    have : (0 : ℤ) ≤ |E| := abs_nonneg E
    omega
  cases m with
  | false =>
    simp only [Bool.toNat_false, zero_mul, Nat.cast_zero, add_zero]
    by_cases hE0 : 0 ≤ E
    · lift E to ℕ using hE0 with k
      have hk_lt : k < q / 4 := by omega
      have hnonneg : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
      simp only [hnonneg, ↓reduceIte]
      rw [pkrSign_eq_one_iff, Int.cast_natCast, ZMod.val_natCast_of_lt (by omega)]
      exact Or.inl hk_lt
    · push Not at hE0
      have hpos : 0 < -E := by omega
      lift (-E) to ℕ using hpos.le with t ht
      have hE_eq : E = -(t : ℤ) := by omega
      have hcast : (E : ZMod q) = ((q - t : ℕ) : ZMod q) := by
        rw [hE_eq, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Int.cast_neg,
          Int.cast_natCast]
      have hnot0 : ¬(0 ≤ E) := by omega
      simp only [hnot0, ↓reduceIte]
      rw [pkrSign_eq_neg_one_iff, hcast, ZMod.val_natCast_of_lt (by omega)]
      right; omega
  | true =>
    simp only [Bool.toNat_true, one_mul]
    by_cases hE0 : 0 ≤ E
    · lift E to ℕ using hE0 with k
      have hcast : ((k : ℤ) : ZMod q) + ((q / 2 : ℕ) : ZMod q) = ((q / 2 + k : ℕ) : ZMod q) := by
        push_cast; ring
      have hnonneg : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
      simp only [hnonneg, ↓reduceIte]
      rw [pkrSign_eq_one_iff, hcast, ZMod.val_natCast_of_lt (by omega)]
      right; omega
    · push Not at hE0
      have hpos : 0 < -E := by omega
      lift (-E) to ℕ using hpos.le with t ht
      have hE_eq : E = -(t : ℤ) := by omega
      have hcast : (E : ZMod q) + ((q / 2 : ℕ) : ZMod q) = ((q / 2 - t : ℕ) : ZMod q) := by
        rw [hE_eq, Nat.cast_sub (by omega)]; push_cast; ring
      have hnot0 : ¬(0 ≤ E) := by omega
      simp only [hnot0, ↓reduceIte]
      rw [pkrSign_eq_neg_one_iff, hcast, ZMod.val_natCast_of_lt (by omega)]
      left; omega

/-- Corollary under the PKR-ER noise regime `|eᵀ a_r| < Q_step`:
`pkrSign q λ` is completely independent of the plaintext bit `m` and secret key `s`. -/
theorem pkrSign_indep_of_plaintext_and_secret {n d q N : ℕ}
    (A : Matrix (Fin n) (Fin d) (ZMod q)) (s₁ s₂ : Fin n → ZMod q) (e : Fin d → ℤ)
    (m₁ m₂ : Bool) (ar : Fin d → Bool)
    (hnoise : |intNoiseInner e ar| < (qStep q N : ℕ)) :
    let pk₁ := lweKeyGenPublic A s₁ (fun j ↦ (e j : ZMod q))
    let pk₂ := lweKeyGenPublic A s₂ (fun j ↦ (e j : ZMod q))
    pkrSign q (lweQuantVar s₁ (lweEncrypt pk₁ m₁ ar)) =
      pkrSign q (lweQuantVar s₂ (lweEncrypt pk₂ m₂ ar)) := by
  have hQ_le : qStep q N ≤ q / 4 := by
    have hpow : 4 ≤ 2 ^ (N + 2) := by
      have h1 : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by norm_num)
      have h2 : 2 ^ (N + 2) = 4 * 2 ^ N := by ring
      omega
    rw [qStep_eq_div]
    exact Nat.div_le_div_left hpow (by norm_num)
  have hnoise' : |intNoiseInner e ar| < (q / 4 : ℕ) := by omega
  dsimp only
  rw [pkrSign_eq_of_small_noise A s₁ e m₁ ar hnoise',
    pkrSign_eq_of_small_noise A s₂ e m₂ ar hnoise']

/-- Bayesian one-wayness of the PEK sign factor (Section IV.B.2): for any prior distribution
`prior` on `(m, s)` and any noise-vector distribution `noiseDist` whose support satisfies
`|eᵀ a_r| < Q_step`, observing `γ` leaves the posterior distribution on `(m, s)` strictly equal
to `prior` (using `Cslib.Probability.PMF.posteriorDist_eq_prior_of_outputIndist`). -/
theorem pkr_sign_posterior_eq_prior {n d q N : ℕ}
    (A : Matrix (Fin n) (Fin d) (ZMod q)) (ar : Fin d → Bool)
    (prior : PMF (Bool × (Fin n → ZMod q)))
    (noiseDist : PMF (Fin d → ℤ))
    (hsupp : ∀ e ∈ noiseDist.support, |intNoiseInner e ar| < (qStep q N : ℕ)) :
    let kernel : Bool × (Fin n → ZMod q) → PMF ℤ := fun ms ↦
      noiseDist.map fun e ↦
        pkrSign q (lweQuantVar ms.2
          (lweEncrypt (lweKeyGenPublic A ms.2 (fun j ↦ (e j : ZMod q))) ms.1 ar))
    ∀ (γ : ℤ) (hγ : γ ∈ (prior.bind kernel).support),
      Cslib.Probability.PMF.posteriorDist prior kernel γ hγ = prior := by
  intro kernel γ hγ
  apply Cslib.Probability.PMF.posteriorDist_eq_prior_of_outputIndist
  intro ms₀ ms₁
  simp only [kernel]
  ext z
  simp only [PMF.map_apply]
  refine tsum_congr fun e ↦ ?_
  by_cases he : e ∈ noiseDist.support
  · have heq := pkrSign_indep_of_plaintext_and_secret A ms₀.2 ms₁.2 e ms₀.1 ms₁.1 ar (hsupp e he)
    dsimp only at heq
    rw [heq]
  · have hzero : noiseDist e = 0 := by simpa [PMF.mem_support_iff] using he
    simp [hzero]

/-- Boundary discrepancy note on Section IV.B.2 (`paper.md:547`): under the looser range
`eᵀ a_r ∈ [0, ⌊q/4⌋) ∪ [⌊3q/4⌋, q)` (without restricting to `|eᵀ a_r| < Q_step`), when
`q = 17 ≡ 1 (mod 4)`, `eᵀ a_r = 12 = ⌊3 * 17 / 4⌋`, and `m = true`, `λ = 3 < 4 = ⌊17/4⌋` yields
`γ = +1` instead of `-1`. -/
theorem pkr_eq35_boundary_counterexample :
    Nat.Prime 17 ∧
    let eVal : ZMod 17 := (12 : ℕ)
    3 * 17 / 4 ≤ eVal.val ∧
    pkrSign 17 (eVal + ((17 / 2 : ℕ) : ZMod 17)) = 1 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · decide
  · rw [pkrSign_eq_one_iff]; left; decide

/-- Continuous Gaussian symmetry of the sign factor (Eq. (36), Section IV.B.2): for
`X ~ N(0, v)` (`v ≠ 0`) and every threshold `a > 0`, `P(X ∈ [0, a)) = P(X ∈ (-a, 0))`,
the half-line probabilities are `P(X ≥ 0) = P(X < 0) = 1 / 2`, and conditioned on `|X| < a`,
`P(X ∈ [0, a) | |X| < a) = P(X ∈ (-a, 0) | |X| < a) = 1 / 2`. -/
theorem pkr_sign_prob_gaussian_eq_half {v : ℝ≥0} (hv : v ≠ 0) {a : ℝ} (ha : 0 < a) :
    let μ := ProbabilityTheory.gaussianReal 0 v
    μ.real (Set.Ico 0 a) = μ.real (Set.Ioo (-a) 0) ∧
    μ.real (Set.Ici 0) = 1 / 2 ∧
    μ.real (Set.Iio 0) = 1 / 2 ∧
    μ.real (Set.Ico 0 a) / μ.real (Set.Ioo (-a) a) = 1 / 2 ∧
    μ.real (Set.Ioo (-a) 0) / μ.real (Set.Ioo (-a) a) = 1 / 2 := by
  intro μ
  have hnull := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) hv
  have hmap : μ.map (fun x : ℝ ↦ -x) = μ := by
    simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := v)
  have hsym_Ioo : μ.real (Set.Ioo 0 a) = μ.real (Set.Ioo (-a) 0) := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioo 0 a = Set.Ioo (-a) 0 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have h1 : μ (Set.Ioo 0 a) = μ (Set.Ioo (-a) 0) := by
      conv_lhs => rw [← hmap]
      rw [MeasureTheory.Measure.map_apply measurable_neg measurableSet_Ioo, hpre]
    simp only [MeasureTheory.Measure.real, h1]
  have hIco_eq : μ.real (Set.Ico 0 a) = μ.real (Set.Ioo 0 a) := by
    have hunion : Set.Ico 0 a = {0} ∪ Set.Ioo 0 a := by
      ext x
      simp only [Set.mem_Ico, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioo]
      constructor
      · intro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hlt, h2⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨le_rfl, ha⟩
        · exact ⟨h1.le, h2⟩
    rw [hunion, MeasureTheory.measureReal_union (by simp) measurableSet_Ioo]
    simp [MeasureTheory.Measure.real]
  have hEq : μ.real (Set.Ico 0 a) = μ.real (Set.Ioo (-a) 0) := hIco_eq.trans hsym_Ioo
  have hIci : μ.real (Set.Ici 0) = 1 / 2 := by
    rw [TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf 0 hv 0]
    have hself := TauCeti.Probability.cdf_gaussianReal_self (0 : ℝ) (v := 1) one_ne_zero
    simpa only [sub_zero, zero_div] using hself
  have hIio : μ.real (Set.Iio 0) = 1 / 2 := by
    have hunion : Set.Iio (0 : ℝ) ∪ Set.Ici 0 = Set.univ := Set.Iio_union_Ici
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ici 0) := Set.Iio_disjoint_Ici le_rfl
    have htot : μ.real (Set.Iio 0) + μ.real (Set.Ici 0) = 1 := by
      rw [← MeasureTheory.measureReal_union hdisj measurableSet_Ici, hunion]
      simp [MeasureTheory.Measure.real, MeasureTheory.measure_univ]
    linarith
  have hsplit : Set.Ioo (-a) a = Set.Ioo (-a) 0 ∪ Set.Ico 0 a := by
    ext x
    simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]
    constructor
    · intro ⟨h1, h2⟩
      by_cases h0 : x < 0
      · exact Or.inl ⟨h1, h0⟩
      · exact Or.inr ⟨le_of_not_gt h0, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  have hdisj : Disjoint (Set.Ioo (-a) 0) (Set.Ico 0 a) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    simp only [Set.mem_Ioo] at h1
    simp only [Set.mem_Ico] at h2
    linarith
  have hsum : μ.real (Set.Ioo (-a) a) = μ.real (Set.Ioo (-a) 0) + μ.real (Set.Ico 0 a) := by
    rw [hsplit, MeasureTheory.measureReal_union hdisj measurableSet_Ico]
  have hpos : 0 < μ.real (Set.Ioo (-a) a) := by
    have hsub : Real.toEReal ⁻¹' Set.Ioo ((-a : ℝ) : EReal) (a : EReal) ⊆ Set.Ioo (-a) a := by
      intro x hx
      simp only [Set.mem_preimage, Set.mem_Ioo, EReal.coe_lt_coe_iff] at hx
      exact hx
    have hlt : ((-a : ℝ) : EReal) < (a : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
    exact TauCeti.Probability.measureReal_gaussianReal_pos 0 hv hlt hsub
  refine ⟨hEq, hIci, hIio, ?_, ?_⟩
  · rw [hsum, ← hEq]
    have hpos' : 0 < μ.real (Set.Ico 0 a) := by linarith
    field_simp; ring
  · rw [hsum, ← hEq]
    have hpos' : 0 < μ.real (Set.Ico 0 a) := by linarith
    field_simp; ring

/-- Exact discrete sign-factor probabilities for a symmetric noise distribution `pE` on `ZMod q`
supported on the symmetric open interval `(-⌊q/4⌋, ⌊q/4⌋)` (i.e. `x.val < q/4 ∨ q - q/4 < x.val`):
because `0` maps to `+1`, `P(γ = +1) = (1 + P(E = 0)) / 2` and `P(γ = -1) = (1 - P(E = 0)) / 2`.
Hence exact `1 / 2` holds iff `P(E = 0) = 0`. -/
theorem pkr_sign_prob_discrete_symmetric {q : ℕ} [NeZero q] (hq : 4 ≤ q)
    (pE : PMF (ZMod q))
    (hsym : ∀ x : ZMod q, pE (-x) = pE x)
    (hsupp : ∀ x ∈ pE.support, x.val < q / 4 ∨ q - q / 4 < x.val) :
    let pγ : PMF ℤ := pE.map (pkrSign q)
    (pγ 1).toReal = (1 + (pE 0).toReal) / 2 ∧
    (pγ (-1)).toReal = (1 - (pE 0).toReal) / 2 ∧
    (((pγ 1).toReal = 1 / 2 ∧ (pγ (-1)).toReal = 1 / 2) ↔ (pE 0).toReal = 0) := by
  intro pγ
  let Spos : Finset (ZMod q) := Finset.univ.filter (fun x : ZMod q ↦ 0 < x.val ∧ x.val < q / 4)
  let Sneg : Finset (ZMod q) := Finset.univ.filter (fun x : ZMod q ↦ q - q / 4 < x.val)
  have hneg_val : ∀ x : ZMod q, x ≠ 0 → (-x).val = q - x.val := fun x hx ↦ by
    have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h0 ↦ hx ((ZMod.val_eq_zero x).mp h0))
    have hlt : x.val < q := ZMod.val_lt x
    have hcast : (-x : ZMod q) = ((q - x.val : ℕ) : ZMod q) := by
      rw [Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
    rw [hcast, ZMod.val_natCast_of_lt (by omega)]
  have hbij : ∑ x ∈ Spos, (pE x).toReal = ∑ x ∈ Sneg, (pE x).toReal := by
    refine Finset.sum_bij (fun x _ ↦ -x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
      rw [hneg_val x hx0]
      omega
    · intro x₁ _ x₂ _ h
      exact neg_inj.mp h
    · intro y hy
      simp only [Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hy
      have hnv := hneg_val y hy0
      refine ⟨-y, ?_, neg_neg y⟩
      simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt : y.val < q := ZMod.val_lt y
      omega
    · intro x _
      rw [hsym x]
  have hpγ1 : (pγ 1).toReal = (pE 0).toReal + ∑ x ∈ Spos, (pE x).toReal := by
    have h1 : pγ 1 = ∑ x : ZMod q, if 1 = pkrSign q x then pE x else 0 := by
      simp only [pγ, PMF.map_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> rfl
    rw [h1, ENNReal.toReal_sum (fun x _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
    have hdirect :
        ∑ x : ZMod q, (if 1 = pkrSign q x then pE x else 0).toReal =
        ∑ x : ZMod q, if x ∈ insert (0 : ZMod q) Spos then (pE x).toReal else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hmem : x ∈ pE.support
      · have hxr := hsupp x hmem
        by_cases hx0 : x = 0
        · subst hx0
          have hsg : pkrSign q (0 : ZMod q) = 1 :=
            (pkrSign_eq_one_iff q 0).mpr (Or.inl (by simp; omega))
          simp [hsg]
        · rcases hxr with hlt | hgt
          · have hsg : pkrSign q x = 1 := (pkrSign_eq_one_iff q x).mpr (Or.inl hlt)
            have hxin : x ∈ insert (0 : ZMod q) Spos :=
              Finset.mem_insert_of_mem (by simp [Spos, hlt, hx0])
            simp [hsg, hxin]
          · have hsg : pkrSign q x = -1 := (pkrSign_eq_neg_one_iff q x).mpr (Or.inr (by omega))
            have hxnin : x ∉ insert (0 : ZMod q) Spos := by
              simp only [Finset.mem_insert, Spos, Finset.mem_filter, Finset.mem_univ, true_and,
                not_or]
              exact ⟨hx0, by omega⟩
            simp [hsg, hxnin]
      · have hzero : pE x = 0 := by simpa [PMF.mem_support_iff] using hmem
        simp [hzero]
    rw [hdirect, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h0nin : (0 : ZMod q) ∉ Spos := by simp [Spos]
    rw [Finset.sum_insert h0nin]
  have hpγm1 : (pγ (-1)).toReal = ∑ x ∈ Sneg, (pE x).toReal := by
    have h1 : pγ (-1) = ∑ x : ZMod q, if -1 = pkrSign q x then pE x else 0 := by
      simp only [pγ, PMF.map_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> rfl
    rw [h1, ENNReal.toReal_sum (fun x _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
    have hdirect :
        ∑ x : ZMod q, (if -1 = pkrSign q x then pE x else 0).toReal =
        ∑ x : ZMod q, if x ∈ Sneg then (pE x).toReal else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hmem : x ∈ pE.support
      · have hxr := hsupp x hmem
        rcases hxr with hlt | hgt
        · have hsg : pkrSign q x = 1 := (pkrSign_eq_one_iff q x).mpr (Or.inl hlt)
          have hxnin : x ∉ Sneg := by simp [Sneg]; omega
          simp [hsg, hxnin]
        · have hsg : pkrSign q x = -1 := (pkrSign_eq_neg_one_iff q x).mpr (Or.inr (by omega))
          have hxin : x ∈ Sneg := by simp [Sneg, hgt]
          simp [hsg, hxin]
      · have hzero : pE x = 0 := by simpa [PMF.mem_support_iff] using hmem
        simp [hzero]
    rw [hdirect, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have htot : (pγ 1).toReal + (pγ (-1)).toReal = 1 := by
    have hsum1 := Cslib.Probability.PMF.sum_toReal pE
    have hpart : ∑ x : ZMod q, (pE x).toReal =
        (pE 0).toReal + ∑ x ∈ Spos, (pE x).toReal + ∑ x ∈ Sneg, (pE x).toReal := by
      have h0nin : (0 : ZMod q) ∉ Spos := by simp [Spos]
      have hdisj : Disjoint (insert (0 : ZMod q) Spos) Sneg := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_insert, Spos, Sneg, Finset.mem_filter, Finset.mem_univ,
          true_and] at hx1 hx2
        rcases hx1 with rfl | ⟨_, hlt⟩
        · simp at hx2
        · omega
      have hsub : ∑ x : ZMod q, (pE x).toReal =
          ∑ x ∈ insert (0 : ZMod q) Spos ∪ Sneg, (pE x).toReal := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
        by_contra hne
        have hmem : x ∈ pE.support := by
          rw [PMF.mem_support_iff]
          intro h0; exact hne (by simp [h0])
        have hxr := hsupp x hmem
        simp only [Finset.mem_union, Finset.mem_insert, Spos, Sneg, Finset.mem_filter,
          Finset.mem_univ, true_and, not_or, not_and, not_lt] at hx
        rcases hxr with hlt | hgt
        · have hval0 : x.val = 0 := by
            by_contra hv0
            exact not_le.mpr hlt (hx.1.2 (Nat.pos_of_ne_zero hv0))
          exact hx.1.1 ((ZMod.val_eq_zero x).mp hval0)
        · exact not_le.mpr hgt hx.2
      rw [hsub, Finset.sum_union hdisj, Finset.sum_insert h0nin]
    rw [hpγ1, hpγm1]
    linarith
  have hdiff : (pγ 1).toReal - (pγ (-1)).toReal = (pE 0).toReal := by
    rw [hpγ1, hpγm1, hbij]; ring
  refine ⟨by linarith, by linarith, ?_⟩
  constructor
  · intro h; linarith
  · intro h; constructor <;> linarith

/-- Counterexample showing discrete symmetric noise with positive mass at `0` violates exact
`P(γ = +1) = P(γ = -1) = 1 / 2`: for uniform noise on `{-1, 0, 1} ⊆ ZMod 17`,
`P(γ = +1) = 2 / 3` and `P(γ = -1) = 1 / 3`. -/
theorem pkr_sign_prob_discrete_atom_zero_counterexample :
    ∃ pE : PMF (ZMod 17),
      (∀ x, pE (-x) = pE x) ∧
      (∀ x ∈ pE.support, x.val < 17 / 4 ∨ 17 - 17 / 4 < x.val) ∧
      (pE.map (pkrSign 17) 1).toReal = 2 / 3 ∧
      (pE.map (pkrSign 17) (-1)).toReal = 1 / 3 := by
  let S : Finset (ZMod 17) := {0, 1, -1}
  have hSne : S.Nonempty := ⟨0, by simp [S]⟩
  let pE : PMF (ZMod 17) := Cslib.Probability.PMF.uniformOfFinset S hSne
  have hcard : S.card = 3 := by decide
  have hsym : ∀ x : ZMod 17, pE (-x) = pE x := fun x ↦ by
    simp only [pE, Cslib.Probability.PMF.uniformOfFinset_apply]
    have hiff : (-x ∈ S) ↔ (x ∈ S) := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h)
        · left; exact neg_eq_zero.mp h
        · right; right; exact neg_eq_iff_eq_neg.mp h
        · right; left; exact neg_inj.mp h
      · rintro (rfl | rfl | rfl) <;> simp
    by_cases hx : x ∈ S
    · simp only [hiff.mpr hx, hx, ↓reduceIte]
    · simp only [mt hiff.mp hx, hx, ↓reduceIte]
  have hsupp : ∀ x ∈ pE.support, x.val < 17 / 4 ∨ 17 - 17 / 4 < x.val := by
    intro x hx
    rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · left; decide
    · left; decide
    · right; decide
  have h0 : (pE 0).toReal = 1 / 3 := by
    simp only [pE, Cslib.Probability.PMF.uniformOfFinset_apply, S, Finset.mem_insert,
      Finset.mem_singleton, true_or, ↓reduceIte]
    have hc : ({0, 1, -1} : Finset (ZMod 17)).card = 3 := hcard
    rw [hc]
    norm_num
  have hres := pkr_sign_prob_discrete_symmetric (q := 17) (by omega) pE hsym hsupp
  refine ⟨pE, hsym, hsupp, ?_, ?_⟩
  · linarith [hres.1, h0]
  · linarith [hres.2.1, h0]

/-! ### Consistent Security of Embedding & Information Entropy (Section IV.B.2) -/

/-- Consistent security of PKR-ER embedding (Section IV.B.2): if the original ciphertext scalar
`c` is uniform on `ZMod q` and the recoding shift `δ = m_e · γ · Q_step` is drawn independently
from any distribution `shiftDist : PMF (ZMod q)`, then the marked ciphertext `c' = c + δ` is also
uniform on `ZMod q`. -/
theorem pkr_marked_ciphertext_uniform {q : ℕ} [NeZero q] (shiftDist : PMF (ZMod q)) :
    (shiftDist.bind fun δ ↦
      (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).map (fun c ↦ c + δ)) =
    Cslib.Probability.PMF.uniformOfFintype (ZMod q) := by
  have hshift : ∀ δ : ZMod q,
      (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).map (fun c ↦ c + δ) =
      Cslib.Probability.PMF.uniformOfFintype (ZMod q) := fun δ ↦
    Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.addRight δ)
  simp only [hshift, PMF.bind_const]

/-- End-to-end LWE uniformity of the PKR-ER marked ciphertext scalar: for prime `q`, any `A, e,
a_r, m, m_e` with `u = A a_r ≠ 0`, and uniform secret key `s ~ SKGen_{(n, q)}`, the marked
ciphertext scalar `c'` is uniformly distributed on `ZMod q`. -/
theorem pkr_lwe_marked_ciphertext_uniform {n d q N : ℕ} [Fact q.Prime]
    (A : Matrix (Fin n) (Fin d) (ZMod q)) (e : Fin d → ZMod q) (m : Bool)
    (ar : Fin d → Bool) (me : ℕ) (hu : A *ᵥ boolVecToZMod q ar ≠ 0) :
    (lweSecretKeyPMF n q).map (fun s ↦
      let ct := lweEncrypt (lweKeyGenPublic A s e) m ar
      let γ := pkrSign q (lweQuantVar s ct)
      (pkrEmbed N ct γ me).c) =
    Cslib.Probability.PMF.uniformOfFintype (ZMod q) := by
  let lam : ZMod q := e ⬝ᵥ boolVecToZMod q ar + ((m.toNat * (q / 2) : ℕ) : ZMod q)
  let δ : ZMod q := pkrEmbedShift q N (pkrSign q lam) me
  have hfn : (fun s ↦
      let ct := lweEncrypt (lweKeyGenPublic A s e) m ar
      let γ := pkrSign q (lweQuantVar s ct)
      (pkrEmbed N ct γ me).c) =
      (fun c : ZMod q ↦ c + δ) ∘
        (fun s ↦ (lweEncrypt (lweKeyGenPublic A s e) m ar).c) := by
    ext s
    simp only [Function.comp_apply, pkrEmbed_c, lweQuantVar_lweEncrypt, δ, lam]
  rw [hfn, ← PMF.map_comp, lwe_ciphertext_uniform_of_secret_uniform A e m ar hu]
  exact Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.addRight δ)

/-- Theoretical ideal maximum entropy in `ZMod q` equals `log₂ q` (Section IV.B.2,
`H_ideal = -q · (1 / q) · log₂(q⁻¹) = log₂ q`), reusing `Cslib.Probability.PMF.entropy_uniform`.
-/
theorem pkr_ideal_entropy_eq_log2 (q : ℕ) [NeZero q] :
    Cslib.Probability.PMF.entropy (Cslib.Probability.PMF.uniformOfFintype (ZMod q)) =
      Real.logb 2 (q : ℝ) := by
  rw [Cslib.Probability.PMF.entropy_uniform, ZMod.card]

/-- No ciphertext distribution on `ZMod q` can exceed the ideal entropy `log₂ q`, reusing
`Cslib.Probability.PMF.entropy_le_log_card`. -/
theorem pkr_entropy_le_ideal (q : ℕ) [NeZero q] (p : PMF (ZMod q)) :
    Cslib.Probability.PMF.entropy p ≤ Real.logb 2 (q : ℝ) := by
  simpa [ZMod.card] using Cslib.Probability.PMF.entropy_le_log_card p

/-- Entropy non-decrease under independent ciphertext recoding (Section IV.B.2):
"the average information entropy of the marked ciphertext is not less than the original one".
For any original ciphertext distribution `pc` on `ZMod q` and any independent recoding-shift
distribution `shiftDist` on `ZMod q`, `H(c') ≥ H(c)`. -/
theorem pkr_entropy_marked_ge {q : ℕ} [NeZero q] (pc shiftDist : PMF (ZMod q)) :
    Cslib.Probability.PMF.entropy pc ≤
      Cslib.Probability.PMF.entropy (shiftDist.bind fun δ ↦ pc.map (fun c ↦ c + δ)) := by
  have hbound := Cslib.Probability.PMF.sum_mul_entropy_le_entropy_bind shiftDist
    (fun δ ↦ pc.map (fun c ↦ c + δ))
  have hshift : ∀ δ : ZMod q,
      Cslib.Probability.PMF.entropy (pc.map (fun c ↦ c + δ)) =
      Cslib.Probability.PMF.entropy pc := fun δ ↦
    Cslib.Probability.PMF.entropy_map_of_injective pc (add_left_injective δ)
  simp only [hshift, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul] at hbound
  exact hbound

/-- When the original ciphertext is uniform on `ZMod q`, independent PKR-ER recoding preserves
the exact maximum ideal entropy `log₂ q`. -/
theorem pkr_entropy_marked_uniform_eq {q : ℕ} [NeZero q] (shiftDist : PMF (ZMod q)) :
    Cslib.Probability.PMF.entropy
      (shiftDist.bind fun δ ↦
        (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).map (fun c ↦ c + δ)) =
    Real.logb 2 (q : ℝ) := by
  rw [pkr_marked_ciphertext_uniform, pkr_ideal_entropy_eq_log2]

end Papers.arxiv_2208_14510
