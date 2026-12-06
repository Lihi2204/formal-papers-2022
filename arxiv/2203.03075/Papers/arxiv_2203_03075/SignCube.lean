module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiru Li, Yong Xia, Zi Xu, "Simultaneous
   perturbation stochastic approximation: towards one-measurement per iteration",
   arXiv:2203.03075v1, https://arxiv.org/abs/2203.03075. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Data.Nat.Choose.Sum

/-!
# Rademacher Sign Cube, Half-Space Combinatorics, and SPSA1-A Gain `ρ`

Combinatorial and finite-measure infrastructure for Algorithm 1 and Lemma 1 of Shiru Li, Yong
Xia, and Zi Xu (arXiv:2203.03075v1):

* `Papers.arxiv_2203_03075.spsa1ARho`, `Papers.arxiv_2203_03075.spsa1ARhoK`: the scalar
  gain `ρ` from Algorithm 1 Step 1, adaptive gain `ρ_k = ρ / ‖v‖_∞`, and uniform `(1 + ρ_k)⁻¹`
  approximation bounds (including `v = 0`).
* `Papers.arxiv_2203_03075.signVectors`, `Papers.arxiv_2203_03075.halfSpaceSigns`: discrete
  sign cube `{-1, 1}^n`, half-space `{d ∈ {-1, 1}^n : dᵀ v ≥ 0}`, second/fourth-moment
  identities, and the exact combinatorial half-space average formula underlying Lemma 1.
* `Papers.arxiv_2203_03075.rademacherSignVecMeasure`: product Rademacher law on `Fin n → ℝ`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2203_03075

/-! ### 1. Algorithm 1 Scalar Gain `ρ` and Adaptive Factor `ρ_k` -/

/-- Combinatorial half-space gain `ρ` from Algorithm 1 Step 1:
`C(n-1, n/2) / (2^(n-1) + C(n, n/2)/2)` if `n` is even, and
`C(n-1, (n-1)/2) / 2^(n-1)` if `n` is odd. -/
@[expose] noncomputable def spsa1ARho (n : ℕ) : ℝ :=
  if Even n then
    (Nat.choose (n - 1) (n / 2) : ℝ) /
      ((2 : ℝ) ^ (n - 1) + (Nat.choose n (n / 2) : ℝ) / 2)
  else
    (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / (2 : ℝ) ^ (n - 1)

/-- Definitional formula for `spsa1ARho`. -/
lemma spsa1ARho_def (n : ℕ) :
    spsa1ARho n =
      if Even n then
        (Nat.choose (n - 1) (n / 2) : ℝ) /
          ((2 : ℝ) ^ (n - 1) + (Nat.choose n (n / 2) : ℝ) / 2)
      else
        (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / (2 : ℝ) ^ (n - 1) :=
  rfl

/-- Evaluation of `spsa1ARho n` when `n` is even. -/
lemma spsa1ARho_even {n : ℕ} (hn : Even n) :
    spsa1ARho n = (Nat.choose (n - 1) (n / 2) : ℝ) /
      ((2 : ℝ) ^ (n - 1) + (Nat.choose n (n / 2) : ℝ) / 2) :=
  ite_eq_left hn

/-- Evaluation of `spsa1ARho n` when `n` is odd. -/
lemma spsa1ARho_odd {n : ℕ} (hn : ¬ Even n) :
    spsa1ARho n = (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / (2 : ℝ) ^ (n - 1) :=
  ite_eq_right hn

/-- For all `n : ℕ`, `0 ≤ spsa1ARho n`. -/
theorem spsa1ARho_nonneg (n : ℕ) : 0 ≤ spsa1ARho n := by
  rw [spsa1ARho_def]; split_ifs <;> positivity

/-- For all `n : ℕ`, `spsa1ARho n ≤ 1`. -/
theorem spsa1ARho_le_one (n : ℕ) : spsa1ARho n ≤ 1 := by
  rw [spsa1ARho_def]; split_ifs
  · have hch : (Nat.choose (n - 1) (n / 2) : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
      exact_mod_cast Nat.choose_le_two_pow (n - 1) (n / 2)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) + (Nat.choose n (n / 2) : ℝ) / 2 := by positivity
    exact (div_le_one hpos).mpr
      (by linarith [show (0 : ℝ) ≤ (Nat.choose n (n / 2) : ℝ) / 2 by positivity])
  · have hch : (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
      exact_mod_cast Nat.choose_le_two_pow (n - 1) ((n - 1) / 2)
    exact (div_le_one (by positivity)).mpr hch

/-- For `0 < n`, `0 < spsa1ARho n`. -/
theorem spsa1ARho_pos {n : ℕ} (hn : 0 < n) : 0 < spsa1ARho n := by
  rw [spsa1ARho_def]; split_ifs
  · have hc : 0 < Nat.choose (n - 1) (n / 2) := Nat.choose_pos (by omega)
    positivity
  · have hc : 0 < Nat.choose (n - 1) ((n - 1) / 2) := Nat.choose_pos (Nat.div_le_self _ 2)
    positivity

/-- Concrete dimension-2 value `spsa1ARho 2 = 1 / 3`. -/
@[simp] theorem spsa1ARho_two : spsa1ARho 2 = 1 / 3 := by
  rw [spsa1ARho_even (by decide)]; norm_num

/-- Adaptive factor `ρ_k = ρ / ‖v‖_∞` from Algorithm 1 Step 4 (totalized to `0` at `v = 0`). -/
@[expose] noncomputable def spsa1ARhoK {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  spsa1ARho n / ‖v.ofLp‖

/-- Definitional expansion of `spsa1ARhoK`. -/
lemma spsa1ARhoK_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    spsa1ARhoK v = spsa1ARho n / ‖v.ofLp‖ :=
  rfl

/-- `spsa1ARhoK v` is nonnegative for every `v`. -/
theorem spsa1ARhoK_nonneg {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ spsa1ARhoK v :=
  div_nonneg (spsa1ARho_nonneg n) (norm_nonneg _)

/-- At `v = 0`, `spsa1ARhoK 0 = 0`. -/
@[simp] theorem spsa1ARhoK_zero (n : ℕ) :
    spsa1ARhoK (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [spsa1ARhoK]

/-- Pointwise bound on the Euclidean norm of `spsa1ARhoK v • v`. -/
theorem norm_spsa1ARhoK_smul_le {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖spsa1ARhoK v • v‖ ≤ Real.sqrt n * spsa1ARho n := by
  by_cases hv : v = 0
  · subst hv
    simp only [spsa1ARhoK_zero, smul_zero, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (spsa1ARho_nonneg n)
  · have hv_inf : 0 < ‖v.ofLp‖ := by
      rw [norm_pos_iff]
      intro h0
      exact hv (WithLp.ofLp_injective 2 (by simpa using h0))
    have hnorm : ‖v‖ ≤ Real.sqrt n * ‖v.ofLp‖ := by
      rw [EuclideanSpace.norm_eq]
      calc Real.sqrt (∑ i : Fin n, ‖v i‖ ^ 2)
          ≤ Real.sqrt (∑ _i : Fin n, ‖v.ofLp‖ ^ 2) := by
            refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
            have hle : ‖v i‖ ≤ ‖v.ofLp‖ := norm_le_pi_norm v.ofLp i
            gcongr
        _ = Real.sqrt n * ‖v.ofLp‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hv_inf.le]
    rw [norm_smul, Real.norm_of_nonneg (spsa1ARhoK_nonneg v), spsa1ARhoK_def]
    calc (spsa1ARho n / ‖v.ofLp‖) * ‖v‖
        ≤ (spsa1ARho n / ‖v.ofLp‖) * (Real.sqrt n * ‖v.ofLp‖) :=
          mul_le_mul_of_nonneg_left hnorm (div_nonneg (spsa1ARho_nonneg n) hv_inf.le)
      _ = Real.sqrt n * spsa1ARho n := by field_simp [hv_inf.ne']

/-- Pointwise `ℓ^∞` bound `(1 + ρ_k)⁻¹ • v - v` is bounded by `ρ` uniformly for all `v`. -/
theorem norm_ofLp_inv_one_add_spsa1ARhoK_sub_self_le {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖((1 + spsa1ARhoK v)⁻¹ • v - v).ofLp‖ ≤ spsa1ARho n := by
  by_cases hv : v = 0
  · subst hv; simp [spsa1ARho_nonneg n]
  · have hv_inf : 0 < ‖v.ofLp‖ := by
      rw [norm_pos_iff]
      intro h0
      exact hv (WithLp.ofLp_injective 2 (by simpa using h0))
    have hρk : 0 ≤ spsa1ARhoK v := spsa1ARhoK_nonneg v
    have h1 : (0 : ℝ) < 1 + spsa1ARhoK v := by linarith
    have heq : ((1 + spsa1ARhoK v)⁻¹ • v - v).ofLp =
        (- (spsa1ARhoK v / (1 + spsa1ARhoK v))) • v.ofLp := by
      ext i
      simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [h1.ne']
      ring
    rw [heq, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (div_nonneg hρk h1.le), spsa1ARhoK_def]
    calc (spsa1ARho n / ‖v.ofLp‖ / (1 + spsa1ARho n / ‖v.ofLp‖)) * ‖v.ofLp‖
        = spsa1ARho n / (1 + spsa1ARho n / ‖v.ofLp‖) := by field_simp [hv_inf.ne']
      _ ≤ spsa1ARho n := div_le_self (spsa1ARho_nonneg n)
          (le_add_of_nonneg_right (div_nonneg (spsa1ARho_nonneg n) hv_inf.le))

/-- Pointwise Euclidean bound `‖(1 + ρ_k)⁻¹ • v - v‖ ≤ √n * ρ` uniformly for all `v`. -/
theorem norm_inv_one_add_spsa1ARhoK_sub_self_le {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖(1 + spsa1ARhoK v)⁻¹ • v - v‖ ≤ Real.sqrt n * spsa1ARho n := by
  have hinf := norm_ofLp_inv_one_add_spsa1ARhoK_sub_self_le v
  rw [EuclideanSpace.norm_eq]
  set u := (1 + spsa1ARhoK v)⁻¹ • v - v
  calc Real.sqrt (∑ i : Fin n, ‖u i‖ ^ 2)
      ≤ Real.sqrt (∑ _i : Fin n, (spsa1ARho n) ^ 2) := by
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
        have hi : ‖u i‖ ≤ ‖u.ofLp‖ := norm_le_pi_norm u.ofLp i
        have hi2 : ‖u i‖ ≤ spsa1ARho n := hi.trans hinf
        gcongr
    _ = Real.sqrt n * spsa1ARho n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (spsa1ARho_nonneg n)]

/-! ### 2. Discrete Sign Cube `{-1, 1}^n`, Half-Spaces, and Orthogonal Moments -/

private def boolToSign {n : ℕ} (b : Fin n → Bool) : Fin n → ℝ :=
  fun i ↦ if b i then 1 else -1

private lemma boolToSign_injective (n : ℕ) :
    Function.Injective (boolToSign (n := n)) := by
  intro b₁ b₂ h
  ext i
  have hi := congrFun h i
  cases hb₁ : b₁ i <;> cases hb₂ : b₂ i <;> simp [boolToSign, hb₁, hb₂] at hi ⊢
  all_goals norm_num at hi

/-- Finite set of all Rademacher sign vectors `{-1, 1}^n` in `Fin n → ℝ`. -/
noncomputable def signVectors (n : ℕ) : Finset (Fin n → ℝ) :=
  (Finset.univ : Finset (Fin n → Bool)).map ⟨boolToSign, boolToSign_injective n⟩

/-- Membership characterization for `signVectors n`: every coordinate equals `1` or `-1`. -/
@[simp] theorem mem_signVectors_iff {n : ℕ} {d : Fin n → ℝ} :
    d ∈ signVectors n ↔ ∀ i, d i = 1 ∨ d i = -1 := by
  rw [signVectors, Finset.mem_map]
  constructor
  · rintro ⟨b, _, rfl⟩ i
    cases hb : b i
    · exact Or.inr (by simp [boolToSign, hb])
    · exact Or.inl (by simp [boolToSign, hb])
  · intro hd
    refine ⟨fun i ↦ decide (d i = 1), Finset.mem_univ _, funext fun i ↦ ?_⟩
    rcases hd i with hi | hi
    · simp [boolToSign, hi]
    · simp [boolToSign, hi]; norm_num

/-- Cardinality of `signVectors n` is `2 ^ n`. -/
@[simp] theorem card_signVectors (n : ℕ) : (signVectors n).card = 2 ^ n := by
  rw [signVectors, Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

/-- Euclidean norm of any vector in `signVectors n` is `√n`. -/
theorem norm_toLp_signVectors {n : ℕ} {d : Fin n → ℝ} (hd : d ∈ signVectors n) :
    ‖(WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n))‖ = Real.sqrt n := by
  rw [EuclideanSpace.norm_eq]
  have h1 : ∀ i : Fin n, d i ^ 2 = (1 : ℝ) := fun i ↦ by
    rcases mem_signVectors_iff.mp hd i with hi | hi <;> simp [hi]
  simp [h1]

/-- `ℓ^∞` norm of any vector in `signVectors n` (`0 < n`) is `1`. -/
theorem norm_ofLp_signVectors {n : ℕ} (hn : 0 < n) {d : Fin n → ℝ} (hd : d ∈ signVectors n) :
    ‖d‖ = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Pi.norm_def]
  have h1 : ∀ i : Fin n, ‖d i‖₊ = (1 : ℝ≥0) := fun i ↦ by
    rcases mem_signVectors_iff.mp hd i with hi | hi <;> simp [hi]
  simp only [h1]
  rw [Finset.univ.sup_const Finset.univ_nonempty]
  norm_num

/-- `spsa1ARhoK` evaluated on `s • WithLp.toLp 2 ξ` (`ξ ∈ signVectors n`, `0 < n`)
is `spsa1ARho n / |s|`. -/
theorem spsa1ARhoK_smul_signVectors {n : ℕ} (hn : 0 < n) {ξ : Fin n → ℝ}
    (hξ : ξ ∈ signVectors n) (s : ℝ) :
    spsa1ARhoK (s • WithLp.toLp 2 ξ) = spsa1ARho n / |s| := by
  rw [spsa1ARhoK_def, WithLp.ofLp_smul, norm_smul, Real.norm_eq_abs,
    norm_ofLp_signVectors hn hξ, mul_one]

/-- Half-space sign vectors `{d ∈ {-1, 1}^n : dᵀ v ≥ 0}` from Algorithm 1 Step 6. -/
noncomputable def halfSpaceSigns (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    Finset (Fin n → ℝ) := by
  classical exact (signVectors n).filter fun d ↦ 0 ≤ d ⬝ᵥ v.ofLp

/-- Membership characterization for `halfSpaceSigns n v`. -/
@[simp] theorem mem_halfSpaceSigns_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    {d : Fin n → ℝ} :
    d ∈ halfSpaceSigns n v ↔ d ∈ signVectors n ∧ 0 ≤ d ⬝ᵥ v.ofLp := by
  classical simp [halfSpaceSigns]

/-- Every half-space sign subset `halfSpaceSigns n v` is nonempty. -/
theorem halfSpaceSigns_nonempty (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    (halfSpaceSigns n v).Nonempty := by
  let d₀ : Fin n → ℝ := fun _ ↦ 1
  have hd₀ : d₀ ∈ signVectors n := mem_signVectors_iff.mpr fun _ ↦ Or.inl rfl
  rcases le_total 0 (d₀ ⬝ᵥ v.ofLp) with hpos | hneg
  · exact ⟨d₀, mem_halfSpaceSigns_iff.mpr ⟨hd₀, hpos⟩⟩
  · refine ⟨-d₀, mem_halfSpaceSigns_iff.mpr ⟨mem_signVectors_iff.mpr fun _ ↦ Or.inr rfl, ?_⟩⟩
    rw [neg_dotProduct]; linarith

private lemma sum_toLp_apply {n : ℕ} (S : Finset (Fin n → ℝ)) (l : Fin n) :
    (∑ d ∈ S, (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n))) l = ∑ d ∈ S, d l := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

private lemma sum_signVectors_flip_eq {n : ℕ} (r : Fin n) (F : (Fin n → ℝ) → ℝ) :
    ∑ d ∈ signVectors n, F d =
      ∑ d ∈ signVectors n, F (fun k ↦ if k = r then -d k else d k) := by
  classical
  let flip : (Fin n → ℝ) → (Fin n → ℝ) := fun d k ↦ if k = r then -d k else d k
  have hflip_mem : ∀ d ∈ signVectors n, flip d ∈ signVectors n := by
    intro d hd; rw [mem_signVectors_iff] at hd ⊢; intro k
    by_cases hk : k = r
    · simp only [flip, hk, ite_true]
      rcases hd r with h | h <;> [exact Or.inr (by simp [h]); exact Or.inl (by simp [h])]
    · simp only [flip, hk, ite_false]; exact hd k
  have hflip_inv : ∀ d ∈ signVectors n, flip (flip d) = d := fun d _ ↦ by
    ext k; by_cases hk : k = r <;> simp [flip, hk]
  exact (Finset.sum_bij (fun d _ ↦ flip d) hflip_mem
    (fun d₁ hd₁ d₂ hd₂ heq ↦ by
      simpa [hflip_inv d₁ hd₁, hflip_inv d₂ hd₂] using congrArg flip heq)
    (fun d hd ↦ ⟨flip d, hflip_mem d hd, hflip_inv d hd⟩)
    (fun _ _ ↦ rfl)).symm

private lemma sum_signVectors_eq_zero {n : ℕ} (i : Fin n) :
    ∑ d ∈ signVectors n, d i = 0 := by
  have hsum := sum_signVectors_flip_eq i (fun d ↦ d i)
  have hneg : ∑ d ∈ signVectors n, (if i = i then -d i else d i) =
      - ∑ d ∈ signVectors n, d i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  linarith

/-- Second-moment orthogonality on `signVectors n`: `∑_{d ∈ {-1,1}^n} d_i d_j = 2^n δ_{ij}`. -/
theorem sum_signVectors_mul_eq {n : ℕ} (i j : Fin n) :
    ∑ d ∈ signVectors n, d i * d j = if i = j then (2 ^ n : ℝ) else 0 := by
  classical
  by_cases hij : i = j
  · subst hij
    have hsq : ∀ d ∈ signVectors n, d i * d i = 1 := fun d hd ↦ by
      rcases mem_signVectors_iff.mp hd i with h | h <;> simp [h]
    rw [ite_eq_left rfl, Finset.sum_congr rfl hsq, Finset.sum_const, card_signVectors, nsmul_eq_mul,
      mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · rw [ite_eq_right hij]
    have hsum := sum_signVectors_flip_eq i (fun d ↦ d i * d j)
    have hneg : ∑ d ∈ signVectors n,
        (if i = i then -d i else d i) * (if j = i then -d j else d j) =
        - ∑ d ∈ signVectors n, d i * d j := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Ne.symm hij]
    linarith

/-- Averaging `(u ⬝ᵥ d) • WithLp.toLp 2 d` over `signVectors n` recovers `(2 ^ n) • toLp 2 u`. -/
theorem sum_signVectors_dot_smul {n : ℕ} (u : Fin n → ℝ) :
    ∑ d ∈ signVectors n, (u ⬝ᵥ d) • (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n)) =
      (2 ^ n : ℝ) • WithLp.toLp 2 u := by
  classical
  ext l
  rw [PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply]
  have hsum_l : ∀ (S : Finset (Fin n → ℝ)),
      (∑ d ∈ S, (u ⬝ᵥ d) • (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n))) l =
        ∑ d ∈ S, (u ⬝ᵥ d) * d l := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.toLp_apply, ih, Finset.sum_insert ha]
  rw [hsum_l]
  simp_rw [dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc ∑ i : Fin n, ∑ d ∈ signVectors n, u i * d i * d l
      = ∑ i : Fin n, u i * (∑ d ∈ signVectors n, d i * d l) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ ↦ by ring
    _ = ∑ i : Fin n, u i * (if i = l then (2 ^ n : ℝ) else 0) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [sum_signVectors_mul_eq]
    _ = (2 ^ n : ℝ) * u l := by simp [Finset.mem_univ, mul_comm]

/-- Fourth-moment sum over `signVectors n` of `d l * d i * d j * d m`. -/
theorem sum_signVectors_mul_four_eq {n : ℕ} (l i j m : Fin n) :
    ∑ d ∈ signVectors n, d l * d i * d j * d m =
      if (l = i ∧ j = m) ∨ (l = j ∧ i = m) ∨ (l = m ∧ i = j) then (2 ^ n : ℝ) else 0 := by
  classical
  by_cases hcond : (l = i ∧ j = m) ∨ (l = j ∧ i = m) ∨ (l = m ∧ i = j)
  · rw [ite_eq_left hcond]
    have h1 : ∀ d ∈ signVectors n, d l * d i * d j * d m = 1 := fun d hd ↦ by
      have hsq : ∀ k, d k * d k = 1 := fun k ↦ by
        rcases mem_signVectors_iff.mp hd k with hk | hk <;> simp [hk]
      rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · calc d l * d l * d j * d j = (d l * d l) * (d j * d j) := by ring
          _ = 1 := by rw [hsq l, hsq j, mul_one]
      · calc d l * d i * d l * d i = (d l * d l) * (d i * d i) := by ring
          _ = 1 := by rw [hsq l, hsq i, mul_one]
      · calc d l * d i * d i * d l = (d l * d l) * (d i * d i) := by ring
          _ = 1 := by rw [hsq l, hsq i, mul_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, card_signVectors, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
  · rw [ite_eq_right hcond]
    have hodd : ∃ r : Fin n,
        Odd ((if l = r then 1 else 0) + (if i = r then 1 else 0) +
          (if j = r then 1 else 0) + (if m = r then 1 else 0)) := by
      by_contra hnone
      simp only [not_exists, Nat.not_odd_iff_even] at hnone
      have hev : ∀ r : Fin n,
          ((if l = r then 1 else 0) + (if i = r then 1 else 0) +
            (if j = r then 1 else 0) + (if m = r then 1 else 0)) % 2 = 0 :=
        fun r ↦ Nat.even_iff.mp (hnone r)
      apply hcond
      by_cases hli : l = i
      · subst hli; left; refine ⟨rfl, ?_⟩
        by_contra hjm
        have hj := hev j
        by_cases hlj : l = j <;> simp [hlj, Ne.symm hjm] at hj
      · by_cases hlj : l = j
        · subst hlj; right; left; refine ⟨rfl, ?_⟩
          by_contra him
          have hi := hev i
          simp [hli, Ne.symm him] at hi
        · by_cases hlm : l = m
          · subst hlm; right; right; refine ⟨rfl, ?_⟩
            by_contra hij
            have hi := hev i
            simp [hli, Ne.symm hij] at hi
          · have hl := hev l
            simp [Ne.symm hli, Ne.symm hlj, Ne.symm hlm] at hl
    obtain ⟨r, hr_odd⟩ := hodd
    let flip : (Fin n → ℝ) → (Fin n → ℝ) := fun d k ↦ if k = r then -d k else d k
    have hsum : ∑ d ∈ signVectors n, d l * d i * d j * d m =
        ∑ d ∈ signVectors n, flip d l * flip d i * flip d j * flip d m :=
      sum_signVectors_flip_eq r (fun d ↦ d l * d i * d j * d m)
    have hneg : ∑ d ∈ signVectors n, flip d l * flip d i * flip d j * flip d m =
        - ∑ d ∈ signVectors n, d l * d i * d j * d m := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hsgn : ∀ k : Fin n, flip d k = (-1 : ℝ) ^ (if k = r then 1 else 0) * d k := fun k ↦ by
        by_cases hk : k = r <;> simp [flip, hk]
      rw [hsgn l, hsgn i, hsgn j, hsgn m]
      have hpow : (-1 : ℝ) ^ ((if l = r then 1 else 0) + (if i = r then 1 else 0) +
          (if j = r then 1 else 0) + (if m = r then 1 else 0)) = -1 := hr_odd.neg_one_pow
      calc ((-1 : ℝ) ^ (if l = r then 1 else 0) * d l) *
            ((-1 : ℝ) ^ (if i = r then 1 else 0) * d i) *
            ((-1 : ℝ) ^ (if j = r then 1 else 0) * d j) *
            ((-1 : ℝ) ^ (if m = r then 1 else 0) * d m)
          = (-1 : ℝ) ^ ((if l = r then 1 else 0) + (if i = r then 1 else 0) +
              (if j = r then 1 else 0) + (if m = r then 1 else 0)) *
              (d l * d i * d j * d m) := by simp only [pow_add]; ring
        _ = -(d l * d i * d j * d m) := by rw [hpow, neg_one_mul]
    linarith

/-- Fourth-moment tensor contraction identity used in Proposition 2 for cubic bias limits. -/
theorem sum_signVectors_mul_tensor3 {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ) (l : Fin n) :
    ∑ d ∈ signVectors n, d l * (∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n,
        T i j m * d i * d j * d m) =
      (2 ^ n : ℝ) * (T l l l + ∑ i ∈ Finset.univ.erase l, (T l i i + T i l i + T i i l)) := by
  classical
  simp_rw [Finset.mul_sum]
  calc ∑ d ∈ signVectors n, ∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n,
        d l * (T i j m * d i * d j * d m)
      = ∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n,
          T i j m * (∑ d ∈ signVectors n, d l * d i * d j * d m) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ ↦ by ring
    _ = (2 ^ n : ℝ) *
          (∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n,
            if (l = i ∧ j = m) ∨ (l = j ∧ i = m) ∨ (l = m ∧ i = j) then T i j m else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [sum_signVectors_mul_four_eq]; split_ifs <;> ring
    _ = (2 ^ n : ℝ) * (T l l l +
          ∑ i ∈ Finset.univ.erase l, (T l i i + T i l i + T i i l)) := by
        congr 1
        have hsplit : ∀ (f : Fin n → ℝ), ∑ i : Fin n, f i =
            f l + ∑ i ∈ Finset.univ.erase l, f i := fun f ↦
          (Finset.add_sum_erase Finset.univ f (Finset.mem_univ l)).symm
        rw [hsplit (fun i ↦ ∑ j : Fin n, ∑ m : Fin n,
          if (l = i ∧ j = m) ∨ (l = j ∧ i = m) ∨ (l = m ∧ i = j) then T i j m else 0)]
        have hl_term : (∑ j : Fin n, ∑ m : Fin n,
            if (l = l ∧ j = m) ∨ (l = j ∧ l = m) ∨ (l = m ∧ l = j) then T l j m else 0) =
            T l l l + ∑ x ∈ Finset.univ.erase l, T l x x := by
          rw [hsplit (fun j ↦ ∑ m : Fin n,
            if (l = l ∧ j = m) ∨ (l = j ∧ l = m) ∨ (l = m ∧ l = j) then T l j m else 0)]
          congr 1
          · refine (Finset.sum_eq_single l (fun m _ hm ↦ ite_eq_right fun h ↦ by
              rcases h with ⟨_, hlm⟩ | ⟨_, hlm⟩ | ⟨hlm, _⟩ <;> exact absurd hlm.symm hm)
              (fun h ↦ absurd (Finset.mem_univ l) h)).trans ?_
            exact ite_eq_left (by simp)
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hlj : l ≠ j := (Finset.mem_erase.mp hj).1.symm
            refine (Finset.sum_eq_single j (fun m _ hm ↦ ite_eq_right fun h ↦ by
              rcases h with ⟨_, hjm⟩ | ⟨h, _⟩ | ⟨_, h⟩
              · exact absurd hjm.symm hm
              · exact absurd h hlj
              · exact absurd h hlj)
              (fun h ↦ absurd (Finset.mem_univ j) h)).trans ?_
            exact ite_eq_left (by simp)
        have hrest_term : (∑ i ∈ Finset.univ.erase l, ∑ j : Fin n, ∑ m : Fin n,
            if (l = i ∧ j = m) ∨ (l = j ∧ i = m) ∨ (l = m ∧ i = j) then T i j m else 0) =
            ∑ i ∈ Finset.univ.erase l, (T i l i + T i i l) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hli : l ≠ i := (Finset.mem_erase.mp hi).1.symm
          have hj_eq : ∀ j : Fin n,
              (∑ m : Fin n, if (l = i ∧ j = m) ∨ (l = j ∧ i = m) ∨ (l = m ∧ i = j)
                then T i j m else 0) =
              if j = l then T i l i else if j = i then T i i l else 0 := fun j ↦ by
            by_cases hjl : j = l
            · subst hjl; rw [ite_eq_left rfl]
              refine (Finset.sum_eq_single i (fun m _ hm ↦ ite_eq_right fun h ↦ by
                rcases h with ⟨h, _⟩ | ⟨_, him⟩ | ⟨_, h⟩
                · exact absurd h hli
                · exact absurd him.symm hm
                · exact absurd h.symm hli)
                (fun h ↦ absurd (Finset.mem_univ i) h)).trans ?_
              exact ite_eq_left (by simp)
            · rw [ite_eq_right hjl]
              by_cases hji : j = i
              · subst hji; rw [ite_eq_left rfl]
                refine (Finset.sum_eq_single l (fun m _ hm ↦ ite_eq_right fun h ↦ by
                  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨hlm, _⟩
                  · exact absurd h hli
                  · exact absurd h.symm hjl
                  · exact absurd hlm.symm hm)
                  (fun h ↦ absurd (Finset.mem_univ l) h)).trans ?_
                exact ite_eq_left (by simp)
              · rw [ite_eq_right hji]
                exact Finset.sum_eq_zero fun m _ ↦ ite_eq_right fun h ↦ by
                  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
                  · exact absurd h hli
                  · exact absurd h.symm hjl
                  · exact absurd h.symm hji
          simp_rw [hj_eq]
          rw [hsplit (fun j ↦ if j = l then T i l i else if j = i then T i i l else 0),
            ite_eq_left rfl,
            (Finset.add_sum_erase (Finset.univ.erase l)
              (fun j ↦ if j = l then T i l i else if j = i then T i i l else 0)
              (Finset.mem_erase.mpr ⟨hli.symm, Finset.mem_univ i⟩)).symm,
            ite_eq_right hli.symm, ite_eq_left rfl,
            Finset.sum_eq_zero fun j hj ↦ ?_, add_zero]
          have hj1 : j ≠ i := (Finset.mem_erase.mp hj).1
          have hj2 : j ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          rw [ite_eq_right hj2, ite_eq_right hj1]
        rw [hl_term, hrest_term]
        have hsub : (∑ x ∈ Finset.univ.erase l, T l x x) +
            ∑ x ∈ Finset.univ.erase l, (T x l x + T x x l) =
            ∑ x ∈ Finset.univ.erase l, (T l x x + T x l x + T x x l) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        linarith

private noncomputable def countSignOnes {n : ℕ} (d : Fin n → ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun i : Fin n ↦ d i = 1).card

private lemma countSignOnes_def {n : ℕ} (d : Fin n → ℝ) :
    countSignOnes d = (by classical exact (Finset.univ.filter fun i : Fin n ↦ d i = 1).card) :=
  rfl

private lemma dotProduct_ones_signVec {n : ℕ} {d : Fin n → ℝ} (hd : d ∈ signVectors n) :
    d ⬝ᵥ (fun _ ↦ (1 : ℝ)) = 2 * (countSignOnes d : ℝ) - n := by
  classical
  let ones := Finset.univ.filter fun i : Fin n ↦ d i = 1
  have hdot : d ⬝ᵥ (fun _ ↦ (1 : ℝ)) = ∑ i : Fin n, d i := by simp [dotProduct]
  rw [hdot, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
    (fun i ↦ d i = 1)]
  have hpos : ∑ i ∈ ones, d i = (countSignOnes d : ℝ) := by
    rw [Finset.sum_congr rfl (fun i hi ↦ (Finset.mem_filter.mp hi).2), Finset.sum_const,
      nsmul_eq_mul, mul_one]; rfl
  have hneg : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ d i = 1), d i =
      - ((Finset.univ.filter (fun i ↦ ¬ d i = 1)).card : ℝ) := by
    have hval : ∀ i ∈ Finset.univ.filter (fun i ↦ ¬ d i = 1), d i = -1 := fun i hi ↦ by
      rcases mem_signVectors_iff.mp hd i with h | h
      · exact absurd h (Finset.mem_filter.mp hi).2
      · exact h
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one]
  have hcard : countSignOnes d + (Finset.univ.filter (fun i ↦ ¬ d i = 1)).card = n := by
    simpa [countSignOnes_def] using
      (Finset.card_filter_add_card_filter_not (fun i : Fin n ↦ d i = 1) (s := Finset.univ)).trans
        (by simp)
  have hcardR : ((Finset.univ.filter (fun i ↦ ¬ d i = 1)).card : ℝ) =
      n - (countSignOnes d : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) hcard
    push_cast at h; linarith
  rw [hpos, hneg, hcardR]; ring

private lemma card_signVectors_filter_countOnes (n k : ℕ) :
    (by classical exact ((signVectors n).filter fun d ↦ countSignOnes d = k).card) =
      Nat.choose n k := by
  classical
  let toSub : (Fin n → ℝ) → Finset (Fin n) := fun d ↦ Finset.univ.filter fun i ↦ d i = 1
  let fromSub : Finset (Fin n) → (Fin n → ℝ) := fun s i ↦ if i ∈ s then 1 else -1
  have hbij : ((signVectors n).filter fun d ↦ (toSub d).card = k).card =
      ((Finset.univ : Finset (Finset (Fin n))).filter fun s ↦ s.card = k).card := by
    refine Finset.card_bij (fun d _ ↦ toSub d) ?_ ?_ ?_
    · intro d hd; rw [Finset.mem_filter] at hd ⊢; exact ⟨Finset.mem_univ _, hd.2⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      rw [Finset.mem_filter] at hd₁ hd₂
      ext i
      have hi : i ∈ toSub d₁ ↔ i ∈ toSub d₂ := by rw [heq]
      simp only [toSub, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases mem_signVectors_iff.mp hd₁.1 i with h₁ | h₁ <;>
        rcases mem_signVectors_iff.mp hd₂.1 i with h₂ | h₂
      · rw [h₁, h₂]
      · exfalso; have := hi.mp h₁; linarith
      · exfalso; have := hi.mpr h₂; linarith
      · rw [h₁, h₂]
    · intro s hs; rw [Finset.mem_filter] at hs
      refine ⟨fromSub s, Finset.mem_filter.mpr ⟨mem_signVectors_iff.mpr fun i ↦ ?_, ?_⟩, ?_⟩
      · by_cases hi : i ∈ s <;> simp [fromSub, hi]
      · have hsub : toSub (fromSub s) = s := by
          ext i; simp only [toSub, fromSub, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ s <;> simp [hi]; norm_num
        rw [hsub]; exact hs.2
      · ext i; simp only [toSub, fromSub, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ s <;> simp [hi]; norm_num
  have hpow : ((Finset.univ : Finset (Finset (Fin n))).filter fun s ↦ s.card = k) =
      (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext s; simp
  have hcongr : ((signVectors n).filter fun d ↦ countSignOnes d = k) =
      ((signVectors n).filter fun d ↦ (toSub d).card = k) := by
    ext d; simp only [Finset.mem_filter]; rfl
  rw [hcongr, hbij, hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_halfSpaceSigns_ones {n : ℕ} (hn : 0 < n) :
    ((halfSpaceSigns n (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)))).card : ℝ) =
      if Even n then (2 : ℝ) ^ (n - 1) + (Nat.choose n (n / 2) : ℝ) / 2
      else (2 : ℝ) ^ (n - 1) := by
  classical
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  have hmem : ∀ d, d ∈ halfSpaceSigns n v ↔ d ∈ signVectors n ∧ (n + 1) / 2 ≤ countSignOnes d :=
    fun d ↦ by
    rw [mem_halfSpaceSigns_iff]
    refine and_congr_right fun hd ↦ ?_
    change 0 ≤ d ⬝ᵥ (fun _ ↦ (1 : ℝ)) ↔ (n + 1) / 2 ≤ countSignOnes d
    rw [dotProduct_ones_signVec hd]
    constructor
    · intro h0
      have h2N : n ≤ 2 * countSignOnes d := by
        exact_mod_cast (by linarith : (n : ℝ) ≤ 2 * (countSignOnes d : ℝ))
      omega
    · intro hk
      have h2R : (n : ℝ) ≤ 2 * (countSignOnes d : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * _)
      linarith
  have hcard_nat : (halfSpaceSigns n v).card =
      ∑ k ∈ Finset.Icc ((n + 1) / 2) n, Nat.choose n k := by
    have hfilt : halfSpaceSigns n v =
        (Finset.Icc ((n + 1) / 2) n).biUnion fun k ↦
          (signVectors n).filter fun d ↦ countSignOnes d = k := by
      ext d; rw [hmem, Finset.mem_biUnion]
      constructor
      · rintro ⟨hd, hk⟩
        exact ⟨countSignOnes d, Finset.mem_Icc.mpr
          ⟨hk, (Finset.card_filter_le _ _).trans_eq (by simp)⟩,
          Finset.mem_filter.mpr ⟨hd, rfl⟩⟩
      · rintro ⟨k, hk, hd⟩; rw [Finset.mem_filter] at hd; rw [Finset.mem_Icc] at hk
        exact ⟨hd.1, hk.1.trans_eq hd.2.symm⟩
    rw [hfilt, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun k _ ↦ card_signVectors_filter_countOnes n k
    · intro k₁ _ k₂ _ hne s hs₁ hs₂ d hd
      exact absurd ((Finset.mem_filter.mp (hs₁ hd)).2.symm.trans
        (Finset.mem_filter.mp (hs₂ hd)).2) hne
  have hsum_all : ∑ k ∈ Finset.range (n + 1), Nat.choose n k = 2 ^ n := Nat.sum_range_choose n
  have hsplit := Finset.sum_Ico_consecutive (fun k ↦ Nat.choose n k)
    (Nat.zero_le ((n + 1) / 2)) (by omega : (n + 1) / 2 ≤ n + 1)
  have hrange : Finset.Ico 0 (n + 1) = Finset.range (n + 1) := by ext; simp
  have hIco : Finset.Ico ((n + 1) / 2) (n + 1) = Finset.Icc ((n + 1) / 2) n := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have htot : (∑ k ∈ Finset.Ico 0 ((n + 1) / 2), Nat.choose n k) +
      (∑ k ∈ Finset.Icc ((n + 1) / 2) n, Nat.choose n k) = 2 ^ n := by
    rw [← hIco, hsplit, hrange, hsum_all]
  split_ifs with heven
  · have hhalf : (n + 1) / 2 = n / 2 := by rcases heven with ⟨m, rfl⟩; omega
    have hlow_eq : ∑ k ∈ Finset.Ico 0 (n / 2), Nat.choose n k =
        ∑ k ∈ Finset.Icc (n / 2 + 1) n, Nat.choose n k := by
      refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]
        rcases heven with ⟨m, rfl⟩; omega
      · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ico] at hk₁ hk₂; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        refine ⟨n - k, Finset.mem_Ico.mpr ⟨Nat.zero_le _, ?_⟩, Nat.sub_sub_self hk.2⟩
        rcases heven with ⟨m, rfl⟩; omega
      · intro k hk; rw [Finset.mem_Ico] at hk
        exact (Nat.choose_symm (by omega : k ≤ n)).symm
    have hhigh_split : ∑ k ∈ Finset.Icc (n / 2) n, Nat.choose n k =
        Nat.choose n (n / 2) + ∑ k ∈ Finset.Icc (n / 2 + 1) n, Nat.choose n k := by
      have hIco1 : Finset.Ico (n / 2) (n + 1) = Finset.Icc (n / 2) n := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      have hIco2 : Finset.Ico (n / 2 + 1) (n + 1) = Finset.Icc (n / 2 + 1) n := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [← hIco1, Finset.sum_eq_sum_Ico_succ_bot (by omega : n / 2 < n + 1), hIco2]
    rw [hhalf] at htot; rw [hlow_eq, hhigh_split] at htot
    have hcard_even : 2 * (halfSpaceSigns n v).card = 2 ^ n + Nat.choose n (n / 2) := by
      rw [hcard_nat, hhalf]; omega
    have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    have hcast : (2 : ℝ) * ((halfSpaceSigns n v).card : ℝ) =
        (2 : ℝ) ^ n + (Nat.choose n (n / 2) : ℝ) := by exact_mod_cast hcard_even
    linarith
  · have hlow_eq : ∑ k ∈ Finset.Ico 0 ((n + 1) / 2), Nat.choose n k =
        ∑ k ∈ Finset.Icc ((n + 1) / 2) n, Nat.choose n k := by
      have hodd : n % 2 = 1 := Nat.not_even_iff.mp heven
      refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega
      · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ico] at hk₁ hk₂; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        refine ⟨n - k, Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩, Nat.sub_sub_self hk.2⟩
      · intro k hk; rw [Finset.mem_Ico] at hk
        exact (Nat.choose_symm (by omega : k ≤ n)).symm
    rw [hlow_eq] at htot
    have hcard_odd : 2 * (halfSpaceSigns n v).card = 2 ^ n := by rw [hcard_nat]; omega
    have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    have hcast : (2 : ℝ) * ((halfSpaceSigns n v).card : ℝ) = (2 : ℝ) ^ n := by
      exact_mod_cast hcard_odd
    linarith

private lemma sum_halfSpaceSigns_ones_coord {n : ℕ} (hn : 0 < n) (i₀ : Fin n) :
    ∑ d ∈ halfSpaceSigns n (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))), d i₀ =
      if Even n then (Nat.choose (n - 1) (n / 2) : ℝ)
      else (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) := by
  classical
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  let S := halfSpaceSigns n v
  let S_pos := S.filter fun d ↦ d i₀ = 1
  let S_neg := S.filter fun d ↦ d i₀ = -1
  have hpart : ∑ d ∈ S, d i₀ = ∑ d ∈ S_pos, d i₀ + ∑ d ∈ S_neg, d i₀ := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun d ↦ d i₀ = 1)]
    congr 2; ext d; simp only [S_neg, Finset.mem_filter]
    constructor
    · rintro ⟨hd, hne⟩
      rcases mem_signVectors_iff.mp (mem_halfSpaceSigns_iff.mp hd).1 i₀ with h | h
      · exact absurd h hne
      · exact ⟨hd, h⟩
    · rintro ⟨hd, hneg⟩; exact ⟨hd, by linarith⟩
  have hpos_sum : ∑ d ∈ S_pos, d i₀ = (S_pos.card : ℝ) := by
    rw [Finset.sum_congr rfl fun d hd ↦ (Finset.mem_filter.mp hd).2, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have hneg_sum : ∑ d ∈ S_neg, d i₀ = - (S_neg.card : ℝ) := by
    rw [Finset.sum_congr rfl fun d hd ↦ (Finset.mem_filter.mp hd).2, Finset.sum_const,
      nsmul_eq_mul, mul_neg, mul_one]
  rw [hpart, hpos_sum, hneg_sum]
  let flipi₀ : (Fin n → ℝ) → (Fin n → ℝ) := fun d j ↦ if j = i₀ then -d j else d j
  have hflip_inj : ∀ d ∈ S_neg, flipi₀ d ∈ S_pos := by
    intro d hd; rw [Finset.mem_filter] at hd; have hd_mem := mem_halfSpaceSigns_iff.mp hd.1
    have hdot_flip : flipi₀ d ⬝ᵥ (fun _ ↦ (1 : ℝ)) = d ⬝ᵥ (fun _ ↦ (1 : ℝ)) + 2 := by
      simp only [dotProduct, mul_one, flipi₀]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase Finset.univ d (Finset.mem_univ i₀)]
      have hrest : ∑ j ∈ Finset.univ.erase i₀, (if j = i₀ then -d j else d j) =
          ∑ j ∈ Finset.univ.erase i₀, d j :=
        Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.mem_erase.mp hj).1
      rw [ite_eq_left rfl, hrest, hd.2]; ring
    refine Finset.mem_filter.mpr ⟨mem_halfSpaceSigns_iff.mpr ⟨mem_signVectors_iff.mpr fun j ↦ ?_,
      ?_⟩, ?_⟩
    · by_cases hj : j = i₀
      · simp [flipi₀, hj, hd.2]
      · simp only [flipi₀, hj, ite_false]; exact mem_signVectors_iff.mp hd_mem.1 j
    · change 0 ≤ flipi₀ d ⬝ᵥ (fun _ ↦ (1 : ℝ))
      rw [hdot_flip]; exact add_nonneg hd_mem.2 (by norm_num)
    · simp [flipi₀, hd.2]
  have himage_sub : S_neg.image flipi₀ ⊆ S_pos := Finset.image_subset_iff.mpr hflip_inj
  have hcard_img : (S_neg.image flipi₀).card = S_neg.card :=
    Finset.card_image_of_injOn fun d₁ hd₁ d₂ hd₂ heq ↦ by
      ext j; have hj := congrFun heq j
      by_cases hij : j = i₀
      · rw [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂; rw [hij, hd₁.2, hd₂.2]
      · simpa [flipi₀, hij] using hj
  have hsdiff_card : S_pos.card = S_neg.card + (S_pos \ S_neg.image flipi₀).card := by
    have hle : (S_neg.image flipi₀).card ≤ S_pos.card := Finset.card_le_card himage_sub
    rw [Finset.card_sdiff_of_subset himage_sub, hcard_img]; omega
  have hdiff_char : ∀ d, d ∈ S_pos \ S_neg.image flipi₀ ↔
      d ∈ signVectors n ∧ d i₀ = 1 ∧ countSignOnes d = (n + 1) / 2 := by
    intro d; rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨hdS, hdi⟩, hnot⟩
      have hd_mem := mem_halfSpaceSigns_iff.mp hdS
      have hge : (n + 1) / 2 ≤ countSignOnes d := by
        have h0 : 0 ≤ d ⬝ᵥ (fun _ ↦ (1 : ℝ)) := hd_mem.2
        rw [dotProduct_ones_signVec hd_mem.1] at h0
        have h2N : n ≤ 2 * countSignOnes d := by
          exact_mod_cast (by linarith : (n : ℝ) ≤ 2 * (countSignOnes d : ℝ))
        omega
      refine ⟨hd_mem.1, hdi, le_antisymm ?_ hge⟩
      by_contra hgt
      have hge1 : (n + 1) / 2 + 1 ≤ countSignOnes d := by omega
      apply hnot
      have hfl_mem : flipi₀ d ∈ signVectors n := mem_signVectors_iff.mpr fun j ↦ by
        by_cases hj : j = i₀
        · simp [flipi₀, hj, hdi]
        · simp only [flipi₀, hj, ite_false]; exact mem_signVectors_iff.mp hd_mem.1 j
      have hfl_ones : Finset.univ.filter (fun j ↦ flipi₀ d j = 1) =
          (Finset.univ.filter fun j ↦ d j = 1).erase i₀ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, flipi₀]
        by_cases hj : j = i₀
        · simp [hj, hdi]; norm_num
        · simp [hj]
      have hmem_i₀ : i₀ ∈ Finset.univ.filter (fun j ↦ d j = 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdi⟩
      have hfl_cnt : countSignOnes (flipi₀ d) = countSignOnes d - 1 := by
        change (Finset.univ.filter fun j ↦ flipi₀ d j = 1).card =
          (Finset.univ.filter fun j ↦ d j = 1).card - 1
        rw [hfl_ones, Finset.card_erase_of_mem hmem_i₀]
      refine ⟨flipi₀ d, Finset.mem_filter.mpr ⟨mem_halfSpaceSigns_iff.mpr ⟨hfl_mem, ?_⟩, ?_⟩, ?_⟩
      · change 0 ≤ flipi₀ d ⬝ᵥ (fun _ ↦ (1 : ℝ))
        rw [dotProduct_ones_signVec hfl_mem, hfl_cnt]
        have h2R : (n : ℝ) ≤ 2 * ((countSignOnes d - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n ≤ 2 * (countSignOnes d - 1))
        linarith
      · simp [flipi₀, hdi]
      · ext j; by_cases hj : j = i₀ <;> simp [flipi₀, hj, hdi]
    · rintro ⟨hd, hdi, hcard⟩
      have hge0 : 0 ≤ d ⬝ᵥ (fun _ ↦ (1 : ℝ)) := by
        change 0 ≤ d ⬝ᵥ (fun _ ↦ (1 : ℝ))
        rw [dotProduct_ones_signVec hd, hcard]
        have h2R : (n : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n ≤ 2 * ((n + 1) / 2))
        linarith
      refine ⟨⟨mem_halfSpaceSigns_iff.mpr ⟨hd, hge0⟩, hdi⟩, ?_⟩
      rintro ⟨d', hd', hfl⟩; rw [Finset.mem_filter] at hd'
      have hd'_mem := mem_halfSpaceSigns_iff.mp hd'.1
      have hfl_ones : Finset.univ.filter (fun j ↦ d' j = 1) =
          (Finset.univ.filter fun j ↦ flipi₀ d' j = 1).erase i₀ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, flipi₀]
        by_cases hj : j = i₀
        · simp [hj, hd'.2]; norm_num
        · simp [hj]
      have hmem_fl : i₀ ∈ Finset.univ.filter (fun j ↦ flipi₀ d' j = 1) := by
        rw [hfl]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdi⟩
      have hcard' : countSignOnes d' = (n + 1) / 2 - 1 := by
        change (Finset.univ.filter fun j ↦ d' j = 1).card = (n + 1) / 2 - 1
        rw [hfl_ones, Finset.card_erase_of_mem hmem_fl]
        change countSignOnes (flipi₀ d') - 1 = (n + 1) / 2 - 1
        rw [hfl, hcard]
      have h0' : 0 ≤ d' ⬝ᵥ (fun _ ↦ (1 : ℝ)) := hd'_mem.2
      rw [dotProduct_ones_signVec hd'_mem.1, hcard'] at h0'
      have h2N : n ≤ 2 * ((n + 1) / 2 - 1) := by
        exact_mod_cast (by linarith : (n : ℝ) ≤ 2 * (((n + 1) / 2 - 1 : ℕ) : ℝ))
      omega
  have hsdiff_choose : (S_pos \ S_neg.image flipi₀).card =
      Nat.choose (n - 1) ((n + 1) / 2 - 1) := by
    let target := (Finset.univ.erase i₀).powersetCard ((n + 1) / 2 - 1)
    have hbij : (S_pos \ S_neg.image flipi₀).card = target.card := by
      refine Finset.card_bij
        (fun d _ ↦ (Finset.univ.filter fun j ↦ d j = 1).erase i₀) ?_ ?_ ?_
      · intro d hd; obtain ⟨_, hdi, hcard⟩ := (hdiff_char d).mp hd
        have hmem_i₀ : i₀ ∈ Finset.univ.filter (fun j ↦ d j = 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdi⟩
        refine Finset.mem_powersetCard.mpr ⟨fun j hj ↦
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩, ?_⟩
        rw [Finset.card_erase_of_mem hmem_i₀]
        change countSignOnes d - 1 = (n + 1) / 2 - 1; rw [hcard]
      · intro d₁ hd₁ d₂ hd₂ heq
        obtain ⟨hs₁, hi₁, _⟩ := (hdiff_char d₁).mp hd₁
        obtain ⟨hs₂, hi₂, _⟩ := (hdiff_char d₂).mp hd₂
        ext j
        by_cases hj : j = i₀
        · rw [hj, hi₁, hi₂]
        · have hj_mem : j ∈ (Finset.univ.filter fun k ↦ d₁ k = 1).erase i₀ ↔
              j ∈ (Finset.univ.filter fun k ↦ d₂ k = 1).erase i₀ := by rw [heq]
          simp only [Finset.mem_erase, ne_eq, hj, not_false_eq_true, Finset.mem_filter,
            Finset.mem_univ, true_and, true_and] at hj_mem
          rcases mem_signVectors_iff.mp hs₁ j with h1 | h1 <;>
            rcases mem_signVectors_iff.mp hs₂ j with h2 | h2
          · rw [h1, h2]
          · exfalso; have := hj_mem.mp h1; linarith
          · exfalso; have := hj_mem.mpr h2; linarith
          · rw [h1, h2]
      · intro A hA; rw [Finset.mem_powersetCard] at hA
        let dA : Fin n → ℝ := fun j ↦ if j = i₀ ∨ j ∈ A then 1 else -1
        have hdA_mem : dA ∈ signVectors n := mem_signVectors_iff.mpr fun j ↦ by
          by_cases hj : j = i₀ ∨ j ∈ A <;> simp [dA, hj]
        have hdA_ones : Finset.univ.filter (fun j ↦ dA j = 1) = insert i₀ A := by
          ext j; simp only [dA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hj : j = i₀ ∨ j ∈ A <;> simp [hj]; norm_num
        have hi₀A : i₀ ∉ A := fun h ↦ (Finset.mem_erase.mp (hA.1 h)).1 rfl
        have hdA_card : countSignOnes dA = (n + 1) / 2 := by
          change (Finset.univ.filter fun j ↦ dA j = 1).card = (n + 1) / 2
          rw [hdA_ones, Finset.card_insert_of_notMem hi₀A, hA.2]; omega
        refine ⟨dA, (hdiff_char dA).mpr ⟨hdA_mem, by simp [dA], hdA_card⟩, ?_⟩
        rw [hdA_ones, Finset.erase_insert hi₀A]
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin]
  have hdiff_R : (S_pos.card : ℝ) - (S_neg.card : ℝ) =
      (Nat.choose (n - 1) ((n + 1) / 2 - 1) : ℝ) := by
    have hnat : S_pos.card = S_neg.card + Nat.choose (n - 1) ((n + 1) / 2 - 1) := by
      rw [hsdiff_card, hsdiff_choose]
    have hcast : (S_pos.card : ℝ) = (S_neg.card : ℝ) +
        (Nat.choose (n - 1) ((n + 1) / 2 - 1) : ℝ) := by exact_mod_cast hnat
    linarith
  rw [← sub_eq_add_neg, hdiff_R]
  split_ifs with heven
  · have hsymm : Nat.choose (n - 1) ((n + 1) / 2 - 1) = Nat.choose (n - 1) (n / 2) := by
      rcases heven with ⟨m, rfl⟩
      rcases m with _ | m
      · omega
      · have h1 : (m + 1 + (m + 1) + 1) / 2 - 1 = m := by omega
        have h2 : (m + 1 + (m + 1)) / 2 = m + 1 := by omega
        have h3 : (m + 1 + (m + 1)) - 1 = 2 * m + 1 := by omega
        rw [h1, h2, h3, ← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
        congr 1; omega
    rw [hsymm]
  · have hodd_eq : (n + 1) / 2 - 1 = (n - 1) / 2 := by
      have hodd : n % 2 = 1 := Nat.not_even_iff.mp heven
      omega
    rw [hodd_eq]

private lemma inv_card_smul_sum_halfSpaceSigns_signed {n : ℕ} (hn : 0 < n) {ξ : Fin n → ℝ}
    (hξ : ξ ∈ signVectors n) {s σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 < σ * s) :
    let v : EuclideanSpace ℝ (Fin n) := s • WithLp.toLp 2 ξ
    ((halfSpaceSigns n v).card : ℝ)⁻¹ •
        ∑ d ∈ halfSpaceSigns n v, (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n)) =
      spsa1ARhoK v • v := by
  intro v
  have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_inv : σ⁻¹ = σ := by rcases hσ with rfl | rfl <;> norm_num
  have hs_ne : s ≠ 0 := fun h0 ↦ by simp [h0] at hs
  have hs_abs : σ * s = |s| := by
    rcases hσ with rfl | rfl
    · simp only [one_mul] at hs ⊢; exact (abs_of_pos hs).symm
    · simp only [neg_one_mul] at hs ⊢; exact (abs_of_neg (by linarith)).symm
  have hsum_had : ∀ u, u ∈ halfSpaceSigns n v ↔
      (fun i ↦ σ * ξ i * u i) ∈
        halfSpaceSigns n (WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))) := by
    intro u
    rw [mem_halfSpaceSigns_iff, mem_halfSpaceSigns_iff]
    have hdot' : (fun i ↦ σ * ξ i * u i) ⬝ᵥ (fun _ ↦ (1 : ℝ)) = σ * (u ⬝ᵥ ξ) := by
      simp only [dotProduct, mul_one, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hvu : u ⬝ᵥ (s • ξ) = (σ * s) * (σ * (u ⬝ᵥ ξ)) := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      calc ∑ i : Fin n, u i * (s * ξ i)
          = ∑ i : Fin n, (σ * σ) * (s * (u i * ξ i)) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hσ_sq]; ring
        _ = ∑ i : Fin n, (σ * s) * (σ * (u i * ξ i)) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
    constructor
    · rintro ⟨hu, hdot⟩
      refine ⟨mem_signVectors_iff.mpr fun i ↦ ?_, ?_⟩
      · rcases hσ with rfl | rfl <;> rcases mem_signVectors_iff.mp hξ i with h1 | h1 <;>
          rcases mem_signVectors_iff.mp hu i with h2 | h2 <;> rw [h1, h2] <;> norm_num
      · have h0 : 0 ≤ (σ * s) * (σ * (u ⬝ᵥ ξ)) := by simpa [v, hvu] using hdot
        rw [hdot']; exact nonneg_of_mul_nonneg_right h0 hs
    · rintro ⟨hu, hdot⟩
      refine ⟨mem_signVectors_iff.mpr fun i ↦ ?_, ?_⟩
      · rcases hσ with rfl | rfl <;> rcases mem_signVectors_iff.mp hξ i with h1 | h1 <;>
          rcases mem_signVectors_iff.mp hu i with h2 | h2
        all_goals (rw [h1] at h2; first | exact Or.inl (by linarith) | exact Or.inr (by linarith))
      · change 0 ≤ u ⬝ᵥ (s • ξ)
        rw [hvu]; rw [hdot'] at hdot; exact mul_nonneg hs.le hdot
  let onesVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  have hinv_back : ∀ u, (fun i ↦ σ * ξ i * (fun j ↦ σ * ξ j * u j) i) = u := fun u ↦ by
    ext i
    have hξsq : ξ i * ξ i = 1 := by rcases mem_signVectors_iff.mp hξ i with h | h <;> simp [h]
    calc σ * ξ i * (σ * ξ i * u i) = (σ * σ) * (ξ i * ξ i) * u i := by ring
      _ = u i := by rw [hσ_sq, hξsq, one_mul, one_mul]
  have hcard_eq : (halfSpaceSigns n v).card = (halfSpaceSigns n onesVec).card := by
    refine Finset.card_bij (fun u _ i ↦ σ * ξ i * u i) (fun u hu ↦ (hsum_had u).mp hu) ?_ ?_
    · intro u₁ _ u₂ _ heq
      simpa [hinv_back u₁, hinv_back u₂] using congrArg (fun f i ↦ σ * ξ i * f i) heq
    · intro w hw
      refine ⟨fun i ↦ σ * ξ i * w i, (hsum_had _).mpr (by rwa [hinv_back w]), hinv_back w⟩
  ext l
  rw [PiLp.smul_apply, smul_eq_mul, sum_toLp_apply, hcard_eq, PiLp.smul_apply, smul_eq_mul,
    PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply]
  have hsum_l : ∑ u ∈ halfSpaceSigns n v, u l =
      (σ * ξ l) * ∑ w ∈ halfSpaceSigns n onesVec, w l := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij
      (fun u _ i ↦ σ * ξ i * u i) (fun u hu ↦ (hsum_had u).mp hu)
      (fun u₁ _ u₂ _ heq ↦ by
        simpa [hinv_back u₁, hinv_back u₂] using congrArg (fun f i ↦ σ * ξ i * f i) heq)
      (fun w hw ↦ ⟨fun i ↦ σ * ξ i * w i, (hsum_had _).mpr (by rwa [hinv_back w]),
        hinv_back w⟩)
      (fun u _ ↦ by
        have hξsq : ξ l * ξ l = 1 := by rcases mem_signVectors_iff.mp hξ l with h | h <;> simp [h]
        calc u l = (σ * σ) * (ξ l * ξ l) * u l := by rw [hσ_sq, hξsq, one_mul, one_mul]
          _ = (σ * ξ l) * (σ * ξ l * u l) := by ring)
  rw [hsum_l, sum_halfSpaceSigns_ones_coord hn l, card_halfSpaceSigns_ones hn,
    show v = s • WithLp.toLp 2 ξ from rfl, spsa1ARhoK_smul_signVectors hn hξ s,
    ← hs_abs, spsa1ARho_def]
  split_ifs
  · field_simp [hs_ne, hs.ne']; rw [div_eq_mul_inv, hσ_inv]; ring
  · field_simp [hs_ne, hs.ne']; rw [div_eq_mul_inv, hσ_inv]; ring

/-- Exact deterministic half-space identity underlying Lemma 1:
for any `n : ℕ`, `ξ ∈ signVectors n`, and `s : ℝ` with `v = s • WithLp.toLp 2 ξ`,
the uniform average over `halfSpaceSigns n v` equals `spsa1ARhoK v • v` (including at `s = 0`). -/
theorem inv_card_smul_sum_halfSpaceSigns_eq {n : ℕ} {ξ : Fin n → ℝ}
    (hξ : ξ ∈ signVectors n) (s : ℝ) :
    let v : EuclideanSpace ℝ (Fin n) := s • WithLp.toLp 2 ξ
    ((halfSpaceSigns n v).card : ℝ)⁻¹ •
        ∑ d ∈ halfSpaceSigns n v, (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n)) =
      spsa1ARhoK v • v := by
  intro v
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
  · exact inv_card_smul_sum_halfSpaceSigns_signed hn hξ (Or.inr rfl) (by linarith)
  · have hv0 : v = 0 := zero_smul ℝ _
    rw [hv0, spsa1ARhoK_zero, zero_smul]
    have hs_eq : halfSpaceSigns n (0 : EuclideanSpace ℝ (Fin n)) = signVectors n := by
      ext d; simp
    rw [hs_eq]
    ext l
    rw [PiLp.smul_apply, smul_eq_mul, sum_toLp_apply, PiLp.zero_apply,
      sum_signVectors_eq_zero l, mul_zero]
  · exact inv_card_smul_sum_halfSpaceSigns_signed hn hξ (Or.inl rfl) (by linarith)

/-! ### 3. Product Rademacher Measure on `Fin n → ℝ` -/

/-- Uniform product Rademacher measure on `Fin n → ℝ`, supported on `signVectors n`. -/
@[expose] noncomputable def rademacherSignVecMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure

/-- Definitional formula for `rademacherSignVecMeasure`. -/
lemma rademacherSignVecMeasure_def (n : ℕ) :
    rademacherSignVecMeasure n = Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure :=
  rfl

/-- `rademacherSignVecMeasure n` is a probability measure. -/
instance instIsProbabilityMeasureRademacherSignVecMeasure (n : ℕ) :
    IsProbabilityMeasure (rademacherSignVecMeasure n) := by
  rw [rademacherSignVecMeasure_def]; infer_instance

/-- Almost surely under `rademacherSignVecMeasure n`, a vector lies in `signVectors n`. -/
theorem ae_mem_signVectors_rademacherSignVecMeasure (n : ℕ) :
    ∀ᵐ d ∂rademacherSignVecMeasure n, d ∈ signVectors n := by
  have hunion : (signVectors n : Set (Fin n → ℝ)) =
      ⋃ d ∈ signVectors n, ({d} : Set (Fin n → ℝ)) := by
    ext d; simp
  have hmeas : (rademacherSignVecMeasure n) (signVectors n : Set (Fin n → ℝ)) = 1 := by
    rw [hunion, measure_biUnion_finset (fun d _ d' _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ MeasurableSet.singleton _)]
    have hsing : ∀ d ∈ signVectors n, rademacherSignVecMeasure n {d} = (2 ^ n : ℝ≥0∞)⁻¹ := by
      intro d hd
      rw [rademacherSignVecMeasure_def, Measure.pi_singleton]
      have hfac : ∀ i : Fin n, TauCeti.Probability.rademacherMeasure {d i} = (2 : ℝ≥0∞)⁻¹ := by
        intro i
        rcases mem_signVectors_iff.mp hd i with h | h <;>
          simp [TauCeti.Probability.rademacherMeasure_singleton, h]
      simp [hfac, ENNReal.inv_pow]
    rw [Finset.sum_congr rfl hsing, Finset.sum_const, card_signVectors, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, ENNReal.mul_inv_cancel (by positivity) (by simp)]
  rw [ae_iff]
  change (rademacherSignVecMeasure n) (signVectors n : Set (Fin n → ℝ))ᶜ = 0
  rw [measure_compl (Finset.measurableSet _) (measure_ne_top _ _), hmeas, measure_univ]
  exact tsub_self 1

/-- Integration against `rademacherSignVecMeasure n` equals the uniform average over
`signVectors n`. -/
theorem integral_rademacherSignVecMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (n : ℕ) (F : (Fin n → ℝ) → E) :
    ∫ d, F d ∂rademacherSignVecMeasure n = (2 ^ n : ℝ)⁻¹ • ∑ d ∈ signVectors n, F d := by
  have hcongr : ∀ᵐ d ∂rademacherSignVecMeasure n,
      F d = ∑ a ∈ signVectors n, ({a} : Set (Fin n → ℝ)).indicator (fun _ ↦ F a) d := by
    filter_upwards [ae_mem_signVectors_rademacherSignVecMeasure n] with d hd
    symm
    refine (Finset.sum_eq_single d
      (fun a _ hne ↦ Set.indicator_of_notMem (by simp [hne.symm]) _)
      (fun hnot ↦ absurd hd hnot)).trans ?_
    simp
  have hsum_int : ∀ S : Finset (Fin n → ℝ),
      Integrable (fun d ↦ ∑ a ∈ S, ({a} : Set (Fin n → ℝ)).indicator (fun _ ↦ F a) d)
        (rademacherSignVecMeasure n) ∧
      ∫ d, ∑ a ∈ S, ({a} : Set (Fin n → ℝ)).indicator (fun _ ↦ F a) d ∂rademacherSignVecMeasure n =
        ∑ a ∈ S, ∫ d, ({a} : Set (Fin n → ℝ)).indicator (fun _ ↦ F a) d
          ∂rademacherSignVecMeasure n := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have ha_int : Integrable (({a} : Set (Fin n → ℝ)).indicator (fun _ ↦ F a))
          (rademacherSignVecMeasure n) :=
        (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator
          (MeasurableSet.singleton a)
      simp_rw [Finset.sum_insert ha]
      exact ⟨ha_int.add ih.1, (integral_add ha_int ih.1).trans (by rw [ih.2])⟩
  rw [integral_congr_ae hcongr, (hsum_int _).2]
  have hterm : ∀ d ∈ signVectors n,
      ∫ x, ({d} : Set (Fin n → ℝ)).indicator (fun _ ↦ F d) x ∂rademacherSignVecMeasure n =
        (2 ^ n : ℝ)⁻¹ • F d := by
    intro d hd
    rw [integral_indicator (MeasurableSet.singleton d), setIntegral_const,
      Measure.real, rademacherSignVecMeasure_def, Measure.pi_singleton]
    have hfac : ∀ i : Fin n, TauCeti.Probability.rademacherMeasure {d i} = (2 : ℝ≥0∞)⁻¹ := by
      intro i
      rcases mem_signVectors_iff.mp hd i with h | h <;>
        simp [TauCeti.Probability.rademacherMeasure_singleton, h]
    simp only [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    congr 1; simp [inv_pow]
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum]

/-- If `P.map (fun ω ↦ (ξ ω).ofLp) = rademacherSignVecMeasure n`, then almost surely
`(ξ ω).ofLp ∈ signVectors n`. -/
theorem ae_mem_signVectors_of_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {ξ : Ω → EuclideanSpace ℝ (Fin n)} (hξ_meas : Measurable ξ)
    (hξ_law : P.map (fun ω ↦ (ξ ω).ofLp) = rademacherSignVecMeasure n) :
    ∀ᵐ ω ∂P, (ξ ω).ofLp ∈ signVectors n := by
  have hm : AEMeasurable (fun ω ↦ (ξ ω).ofLp) P :=
    ((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp hξ_meas).aemeasurable
  exact (ae_map_iff hm (Finset.measurableSet (signVectors n))).mp
    (hξ_law ▸ ae_mem_signVectors_rademacherSignVecMeasure n)

end Papers.arxiv_2203_03075
