module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Huang, Shihao Zhang, Lvzhou Li,
   "Quantum Algorithms for Identifying Hidden Strings with Applications to Matroid Problems",
   arXiv:2211.10667, https://arxiv.org/abs/2211.10667, DOI:
   https://doi.org/10.1016/j.tcs.2023.114255. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10667.Defs
public import CslibFrontier.Computability.QueryComplexity.Quantum.Composition
public import CslibFrontier.Foundations.Quantum.HadamardTransform
public import CslibFrontier.Foundations.Quantum.Measurement.Readout
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import CslibFrontier.Probability.Concentration
import Cslib.Probability.PMF
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information Extraction with the Sub-set Oracle (Section 3.1)

This module formalizes Section 3.1, Algorithm 3 (`al:independence`), and Lemma 2
(`le:independence`) of Xiaowei Huang, Shihao Zhang, and Lvzhou Li,
*Quantum Algorithms for Identifying Hidden Strings with Applications to Matroid Problems*
(`arXiv:2211.10667`).

## Main definitions

* `Papers.arxiv_2211_10667.ballCount`: `M_k = ∑_{i=0}^k C(n, i)` (Eq. (15)).
* `Papers.arxiv_2211_10667.weightBallState`, `weightBallPrep`: the uniform superposition
  over `{x ∈ {0, 1}^n : |x| ≤ k}` and the explicit Householder unitary `U_k` (Eq. (16)).
* `Papers.arxiv_2211_10667.thresholdPhaseOp`: the unitary operator `A_k` (Eq. (12)).
* `Papers.arxiv_2211_10667.subSetOracleInput`: `O^S_sub` indexed by `Fin (2^n)`.
* `Papers.arxiv_2211_10667.alg3Init`, `alg3U`: genuine `k`-query `Cslib.Quantum.run`
  realization of Algorithm 3 (`al:independence`).
* `Papers.arxiv_2211_10667.gaussianQ`: the complementary standard Gaussian tail `Q(x)` (Eq. (18)).

## Main results

* `Papers.arxiv_2211_10667.weightBallPrep_ket_zero`: Eq. (16),
  `U_k |0^n⟩ = M_k^{-1/2} ∑_{|x|≤k} |x⟩`.
* `Papers.arxiv_2211_10667.run_alg3_apply`: exact output amplitudes of Algorithm 3 after `k`
  queries (`main.tex:537`).
* `Papers.arxiv_2211_10667.alg3_success_prob_eq`: Eq. (17) (`Pr_Mk`), `Pr(τ = t) = M_k / 2^n`.
* `Papers.arxiv_2211_10667.gaussianQ_le_half_exp`: Eq. (19) (`qfunc-bound`),
  `Q(x) ≤ (1/2) * exp(-x^2 / 2)` for `x ≥ 0`.
* `Papers.arxiv_2211_10667.ballCount_tail_le_exp`: non-asymptotic Hoeffding tail bound
  `1 - M_k / 2^n ≤ exp(-2 λ^2)` for `k = ⌊n/2 + λ √n⌋` and all `n ≥ 1`.
* `Papers.arxiv_2211_10667.lemma2_subset_extraction`: **Lemma 2** (`le:independence`),
  `n/2 + O(√n)` queries learn `t = ⋁_{s ∈ S} s` with arbitrarily small error probability `ε > 0`.
-/

public section

namespace Papers.arxiv_2211_10667

open Finset Cslib Cslib.BitString Cslib.Quantum

/-! ### Hamming ball count `M_k` and state-preparation unitary `U_k` -/

/-- `M_k = ∑_{i=0}^k C(n, i)` (Eq. (15), `main.tex:519`). -/
@[expose] def ballCount (n k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k + 1), n.choose i

theorem ballCount_eq_card (n k : ℕ) :
    ballCount n k = (univ.filter fun x : BitString n => weight x ≤ k).card := by
  simpa [ballCount, Fintype.card_fin] using (BitString.card_filter_weight_le (ι := Fin n) k).symm

theorem ballCount_pos (n k : ℕ) : 0 < ballCount n k := by
  rw [ballCount_eq_card]
  refine Finset.card_pos.mpr ⟨(0 : BitString n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have h0 : weight (0 : BitString n) = 0 := by simp [weight, Bool.zero_eq_false]
  omega

theorem ballCount_le_two_pow (n k : ℕ) : ballCount n k ≤ 2 ^ n := by
  rw [ballCount_eq_card]
  calc (univ.filter fun x : BitString n => weight x ≤ k).card
      ≤ (univ : Finset (BitString n)).card := Finset.card_le_univ _
    _ = 2 ^ n := by simp

/-- The normalized Hamming-ball superposition `M_k^{-1/2} ∑_{|x| ≤ k} |x⟩` (Eq. (16)). -/
noncomputable def weightBallState (n k : ℕ) : EuclideanSpace ℂ (BitString n) :=
  WithLp.toLp 2 fun x =>
    if weight x ≤ k then (((Real.sqrt (ballCount n k))⁻¹ : ℝ) : ℂ) else 0

theorem norm_weightBallState (n k : ℕ) : ‖weightBallState n k‖ = 1 := by
  have hpos : (0 : ℝ) < (ballCount n k : ℝ) := by exact_mod_cast ballCount_pos n k
  have hsq : ‖weightBallState n k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum :
        (∑ x : BitString n, ‖(weightBallState n k).ofLp x‖ ^ 2) =
        ∑ x ∈ univ.filter (fun x : BitString n => weight x ≤ k),
          ((ballCount n k : ℝ))⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [weightBallState, WithLp.ofLp_toLp]
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hpos.le]
      · simp
    rw [hsum, Finset.sum_const, nsmul_eq_mul, ← ballCount_eq_card, mul_inv_cancel₀ hpos.ne']
  nlinarith [norm_nonneg (weightBallState n k)]

/-- Explicit Householder unitary `U_k` mapping `|0^n⟩` to `weightBallState n k` (Eq. (16)). -/
noncomputable def weightBallPrep (n k : ℕ) :
    EuclideanSpace ℂ (BitString n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (BitString n) :=
  (ℂ ∙ (ket (0 : BitString n) + weightBallState n k)).reflection

/-- Eq. (16) (`main.tex:524`): `U_k |0^n⟩ = M_k^{-1/2} ∑_{|x| ≤ k} |x⟩`. -/
theorem weightBallPrep_ket_zero (n k : ℕ) :
    weightBallPrep n k (ket (0 : BitString n)) = weightBallState n k := by
  set u : EuclideanSpace ℂ (BitString n) := ket (0 : BitString n)
  set v : EuclideanSpace ℂ (BitString n) := weightBallState n k
  have hu : ‖u‖ = 1 := norm_ket 0
  have hv : ‖v‖ = 1 := norm_weightBallState n k
  have hw0 : weight (0 : BitString n) = 0 := by simp [weight, Bool.zero_eq_false]
  have hpos : (0 : ℝ) < (ballCount n k : ℝ) := by exact_mod_cast ballCount_pos n k
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (ballCount n k) := Real.sqrt_pos.mpr hpos
  have huv : inner ℂ v u = (((Real.sqrt (ballCount n k))⁻¹ : ℝ) : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, u, ket_apply]
    rw [Finset.sum_eq_single (0 : BitString n)]
    · simp [v, weightBallState, hw0]
    · intro x _ hx; simp [hx]
    · simp
  have hvu : inner ℂ u v = (((Real.sqrt (ballCount n k))⁻¹ : ℝ) : ℂ) := by
    rw [← inner_conj_symm, huv, Complex.conj_ofReal]
  have hinner_wu : inner ℂ (u + v) u = ((1 + (Real.sqrt (ballCount n k))⁻¹ : ℝ) : ℂ) := by
    rw [inner_add_left, inner_self_eq_norm_sq_to_K, hu, huv]
    push_cast; ring
  have hinner_self := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u + v)
  rw [inner_add_left, inner_add_right, inner_add_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u,
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v, hu, hv, huv, hvu] at hinner_self
  have hden_gt : (0 : ℝ) < 1 + (Real.sqrt (ballCount n k))⁻¹ := by positivity
  change (ℂ ∙ (u + v)).reflection u = v
  rw [Submodule.reflection_apply, Submodule.starProjection_singleton, hinner_wu]
  have hden_eq : (RCLike.ofReal (‖u + v‖ ^ 2) : ℂ) =
      ((2 * (1 + (Real.sqrt (ballCount n k))⁻¹) : ℝ) : ℂ) := by
    rw [RCLike.ofReal_pow, ← hinner_self]
    push_cast; ring
  rw [hden_eq]
  have hcoeff : ((1 + (Real.sqrt (ballCount n k))⁻¹ : ℝ) : ℂ) /
      ((2 * (1 + (Real.sqrt (ballCount n k))⁻¹) : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_div]
    have hr : (1 + (Real.sqrt (ballCount n k))⁻¹) /
        (2 * (1 + (Real.sqrt (ballCount n k))⁻¹)) = (1 / 2 : ℝ) := by
      field_simp [hden_gt.ne']
    rw [hr]; norm_num
  rw [hcoeff]
  ext x
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-! ### Threshold phase operator `A_k` (Eq. (12)) and `k`-query routing circuit -/

/-- The unitary operator `A_k` of Eq. (12) (`main.tex:455`):
`A_k |x⟩|b⟩ = |x⟩|b ⊕ (x · t mod 2)⟩` if `|x| ≤ k`, and `|x⟩|b⟩` if `|x| > k`. -/
@[expose] def thresholdPhasePerm (n k : ℕ) (S : Finset (BitString n)) :
    Equiv.Perm (BitString n × Bool) where
  toFun | (x, b) => (x, if weight x ≤ k then b ^^ (x ⬝ᵥ bitOrSet S) else b)
  invFun | (x, b) => (x, if weight x ≤ k then b ^^ (x ⬝ᵥ bitOrSet S) else b)
  left_inv p := by
    obtain ⟨x, b⟩ := p
    refine Prod.ext rfl ?_
    by_cases hx : weight x ≤ k <;> simp [hx]
  right_inv p := by
    obtain ⟨x, b⟩ := p
    refine Prod.ext rfl ?_
    by_cases hx : weight x ≤ k <;> simp [hx]

/-- `A_k` as a unitary on `ℂ^{BitString n × Bool}` (Eq. (12)). -/
noncomputable def thresholdPhaseOp (n k : ℕ) (S : Finset (BitString n)) :
    EuclideanSpace ℂ (BitString n × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (BitString n × Bool) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (thresholdPhasePerm n k S)

theorem thresholdPhaseOp_ket (n k : ℕ) (S : Finset (BitString n)) (x : BitString n) (b : Bool) :
    thresholdPhaseOp n k S (ket (x, b)) =
      ket (x, if weight x ≤ k then b ^^ (x ⬝ᵥ bitOrSet S) else b) := by
  ext p
  change (ket (x, b)).ofLp ((thresholdPhasePerm n k S).symm p) = _
  have h : thresholdPhasePerm n k S (x, b) =
      (x, if weight x ≤ k then b ^^ (x ⬝ᵥ bitOrSet S) else b) := rfl
  simp only [ket_apply, ← h, Equiv.symm_apply_eq]

/-- The ordered list of `1`-bit positions of `x : BitString n`. -/
@[expose] def onesList {n : ℕ} (x : BitString n) : List (Fin n) :=
  (List.finRange n).filter fun j => x j

theorem onesList_nodup {n : ℕ} (x : BitString n) : (onesList x).Nodup :=
  (List.nodup_finRange n).filter _

theorem mem_onesList {n : ℕ} (x : BitString n) (j : Fin n) :
    j ∈ onesList x ↔ x j = true := by
  simp [onesList]

theorem onesList_toFinset {n : ℕ} (x : BitString n) :
    (onesList x).toFinset = idxSet x := by
  ext j
  simp [mem_onesList]

theorem onesList_length {n : ℕ} (x : BitString n) :
    (onesList x).length = weight x := by
  rw [← card_idxSet, ← onesList_toFinset, List.toFinset_card_of_nodup (onesList_nodup x)]

/-- Routing helpers implementing `U`, `V`, and controlled-`O` (Section 3.1, items (1)–(3))
directly inside `Cslib.Quantum.run` on `State (2 ^ n) (BitString n)`. -/
@[expose] def routeIdx (n k r : ℕ) (x : BitString n) : BitString n :=
  if weight x ≤ k then
    match (onesList x)[r]? with
    | some j => singleBit j
    | none => 0
  else 0

/-- Control bit for query `r` (`0 ≤ r < k`) in Algorithm 3: `true` iff `|x| ≤ k` and `r < |x|`. -/
@[expose] def routeCtrl (n k r : ℕ) (x : BitString n) : Bool :=
  decide (weight x ≤ k ∧ ((onesList x)[r]?).isSome)

/-- Involutive basis permutation routing query `r` (`0 ≤ r < k`) to `e_{j_r}` with control bit
`true` whenever `|x| ≤ k` and `r < |x|`. -/
@[expose] def queryRoute (n k r : ℕ) : Equiv.Perm (Fin (2 ^ n) × Bool × BitString n) where
  toFun p :=
    (BitString.equivFin n ((BitString.equivFin n).symm p.1 + routeIdx n k r p.2.2),
      p.2.1 ^^ routeCtrl n k r p.2.2, p.2.2)
  invFun p :=
    (BitString.equivFin n ((BitString.equivFin n).symm p.1 + routeIdx n k r p.2.2),
      p.2.1 ^^ routeCtrl n k r p.2.2, p.2.2)
  left_inv p := by
    obtain ⟨q, b, x⟩ := p
    dsimp only
    refine Prod.ext ?_ (Prod.ext (by simp) rfl)
    rw [Equiv.symm_apply_apply, add_assoc]
    have h0 : routeIdx n k r x + routeIdx n k r x = 0 := by
      funext l; change (routeIdx n k r x l ^^ routeIdx n k r x l) = false; simp
    rw [h0, add_zero, Equiv.apply_symm_apply]
  right_inv p := by
    obtain ⟨q, b, x⟩ := p
    dsimp only
    refine Prod.ext ?_ (Prod.ext (by simp) rfl)
    rw [Equiv.symm_apply_apply, add_assoc]
    have h0 : routeIdx n k r x + routeIdx n k r x = 0 := by
      funext l; change (routeIdx n k r x l ^^ routeIdx n k r x l) = false; simp
    rw [h0, add_zero, Equiv.apply_symm_apply]

/-- The `Fin (2 ^ n)`-indexed Boolean sub-set oracle input for `Cslib.Quantum.run`. -/
@[expose] def subSetOracleInput {n : ℕ} (S : Finset (BitString n)) : Fin (2 ^ n) → Bool :=
  fun q => subSetOracle S ((BitString.equivFin n).symm q)

theorem subSetOracleInput_apply {n : ℕ} (S : Finset (BitString n)) (q : Fin (2 ^ n)) :
    subSetOracleInput S q = subSetOracle S ((BitString.equivFin n).symm q) := rfl

/-- Lifting a unitary `G` on `ℂ^{BitString n}` to act on the workspace register of
`State (2 ^ n) (BitString n)`. -/
noncomputable def liftWork {n : ℕ}
    (G : EuclideanSpace ℂ (BitString n) →ₗᵢ[ℂ] EuclideanSpace ℂ (BitString n)) :
    State (2 ^ n) (BitString n) →ₗᵢ[ℂ] State (2 ^ n) (BitString n) where
  toFun ψ := WithLp.toLp 2 fun (q, b, x) =>
    (G (WithLp.toLp 2 fun x' => ψ.ofLp (q, b, x'))).ofLp x
  map_add' ψ φ := by
    ext ⟨q, b, x⟩
    change (G ((WithLp.toLp 2 fun x' => ψ.ofLp (q, b, x')) +
      (WithLp.toLp 2 fun x' => φ.ofLp (q, b, x')))).ofLp x = _
    rw [map_add]; rfl
  map_smul' c ψ := by
    ext ⟨q, b, x⟩
    change (G (c • (WithLp.toLp 2 fun x' => ψ.ofLp (q, b, x')))).ofLp x = _
    rw [map_smul]; rfl
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun (q, b, x) =>
        (G (WithLp.toLp 2 fun x' => ψ.ofLp (q, b, x'))).ofLp x :
          State (2 ^ n) (BitString n))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hG := G.norm_map (WithLp.toLp 2 fun x' => ψ.ofLp (q, b, x'))
      have hG2 : ‖G (WithLp.toLp 2 fun x' => ψ.ofLp (q, b, x'))‖ ^ 2 =
          ‖(WithLp.toLp 2 fun x' => ψ.ofLp (q, b, x') : EuclideanSpace ℂ (BitString n))‖ ^ 2 := by
        rw [hG]
      simpa only [EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp] using hG2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem liftWork_apply {n : ℕ}
    (G : EuclideanSpace ℂ (BitString n) →ₗᵢ[ℂ] EuclideanSpace ℂ (BitString n))
    (ψ : State (2 ^ n) (BitString n)) (q : Fin (2 ^ n)) (b : Bool) (x : BitString n) :
    (liftWork G ψ).ofLp (q, b, x) =
      (G (WithLp.toLp 2 fun x' => ψ.ofLp (q, b, x'))).ofLp x := rfl

private theorem liftWork_ket {n : ℕ}
    (G : EuclideanSpace ℂ (BitString n) →ₗᵢ[ℂ] EuclideanSpace ℂ (BitString n))
    (q : Fin (2 ^ n)) (b : Bool) (x : BitString n) :
    liftWork G (ket (q, b, x)) =
      ∑ y : BitString n, (G (ket x)).ofLp y • ket (q, b, y) := by
  ext ⟨q', b', y'⟩
  rw [liftWork_apply]
  by_cases hqb : q' = q ∧ b' = b
  · obtain ⟨rfl, rfl⟩ := hqb
    have hslice : (WithLp.toLp 2 fun x' => (ket (q', b', x)).ofLp (q', b', x') :
        EuclideanSpace ℂ (BitString n)) = ket x := by
      ext z; simp [ket_apply]
    rw [hslice]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, ket_apply,
      Prod.mk.injEq, true_and]
    conv_rhs => rw [Finset.sum_eq_single y' (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    simp
  · have hzero : (WithLp.toLp 2 fun x' => (ket (q, b, x)).ofLp (q', b', x') :
        EuclideanSpace ℂ (BitString n)) = 0 := by
      ext z
      have hne : ¬(q' = q ∧ b' = b ∧ z = x) := fun h => hqb ⟨h.1, h.2.1⟩
      simp [ket_apply, hne]
    rw [hzero, map_zero]
    symm
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, ket_apply,
      Prod.mk.injEq]
    refine Finset.sum_eq_zero fun y _ => ?_
    have hne : ¬(q' = q ∧ b' = b ∧ y' = y) := fun h => hqb ⟨h.1, h.2.1⟩
    simp [hne]

/-- Splitting `Fin (2 ^ n) × Bool × BitString n` into `(BitString n) × (Fin (2 ^ n) × Bool)`
for applying `H^{⊗n}` on the workspace register. -/
@[expose] def workHadamardEquiv (n : ℕ) :
    (Fin (2 ^ n) × Bool × BitString n) ≃ (BitString n × (Fin (2 ^ n) × Bool)) where
  toFun | (q, b, x) => (x, (q, b))
  invFun | (x, (q, b)) => (q, b, x)
  left_inv | (_, _, _) => rfl
  right_inv | (_, (_, _)) => rfl

/-- Hadamard transform `H^{⊗n}` on the workspace `BitString n` register. -/
noncomputable def workHadamard (n : ℕ) :
    State (2 ^ n) (BitString n) →ₗᵢ[ℂ] State (2 ^ n) (BitString n) :=
  hadamardTransform (workHadamardEquiv n)

/-! ### Algorithm 3 (`al:independence`) in `Cslib.Quantum.run` -/

/-- Initial state `|0, false, 0^n⟩` of Algorithm 3. -/
noncomputable def alg3Init (n : ℕ) : State (2 ^ n) (BitString n) :=
  ket (BitString.equivFin n 0, false, (0 : BitString n))

theorem alg3Init_apply (n : ℕ) (p : Fin (2 ^ n) × Bool × BitString n) :
    (alg3Init n).ofLp p =
      if p = (BitString.equivFin n 0, false, (0 : BitString n)) then 1 else 0 := by
  simp [alg3Init, ket_apply]

theorem norm_alg3Init (n : ℕ) : ‖alg3Init n‖ = 1 :=
  norm_ket _

/-- Unitary schedule for Algorithm 3 (`al:independence`), making exactly `k` queries to `O_sub`
in `Cslib.Quantum.run`. -/
noncomputable def alg3U (n k : ℕ) :
    ℕ → State (2 ^ n) (BitString n) →ₗᵢ[ℂ] State (2 ^ n) (BitString n) :=
  fun t =>
    if k = 0 then
      if t = 0 then (workHadamard n).comp (liftWork (weightBallPrep n 0).toLinearIsometry)
      else LinearIsometry.id
    else if t = 0 then
      (permute (queryRoute n k 0)).toLinearIsometry.comp
        (liftWork (weightBallPrep n k).toLinearIsometry)
    else if t < k then
      (permute (queryRoute n k t)).toLinearIsometry.comp
        (permute (queryRoute n k (t - 1))).toLinearIsometry
    else if t = k then
      (workHadamard n).comp (permute (queryRoute n k (k - 1))).toLinearIsometry
    else LinearIsometry.id

private theorem prod_signVal_onesList {n : ℕ} (S : Finset (BitString n)) (x : BitString n) :
    (∏ r ∈ Finset.range (onesList x).length,
      match (onesList x)[r]? with
      | some j => ((signVal (subSetOracle S (singleBit j)) : ℝ) : ℂ)
      | none => 1) =
    ((signVal (x ⬝ᵥ bitOrSet S) : ℝ) : ℂ) := by
  have h1 : ∀ (l : List (Fin n)), l.Nodup →
      (∏ r ∈ Finset.range l.length,
        match l[r]? with
        | some j => ((signVal (subSetOracle S (singleBit j)) : ℝ) : ℂ)
        | none => 1) =
      ∏ j ∈ l.toFinset, ((signVal (bitOrSet S j) : ℝ) : ℂ) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a ls ih =>
      obtain ⟨ha, hls⟩ := List.nodup_cons.mp hl
      have ha' : a ∉ ls.toFinset := by simpa using ha
      rw [List.length_cons, Finset.prod_range_succ', List.toFinset_cons, Finset.prod_insert ha',
        List.getElem?_cons_zero]
      dsimp only
      rw [subSetOracle_singleBit_eq_bitOrSet, mul_comm]
      simp only [List.getElem?_cons_succ]
      rw [ih hls]
  rw [h1 (onesList x) (onesList_nodup x), onesList_toFinset, ← Complex.ofReal_prod,
    prod_signVal_idxSet]

/-- Exact output amplitudes of Algorithm 3 after `k` queries (`main.tex:537`). -/
theorem run_alg3_apply (n k : ℕ) (S : Finset (BitString n))
    (q : Fin (2 ^ n)) (b : Bool) (τ : BitString n) :
    (run (alg3U n k) (alg3Init n) (subSetOracleInput S) k).ofLp (q, b, τ) =
      if q = BitString.equivFin n 0 ∧ b = false then
        (((Real.sqrt (ballCount n k * 2 ^ n))⁻¹ *
          ∑ x ∈ univ.filter (fun x : BitString n => weight x ≤ k),
            signVal (x ⬝ᵥ (bitOrSet S + τ)) : ℝ) : ℂ)
      else 0 := by
  set q₀ : Fin (2 ^ n) := BitString.equivFin n 0
  set o := subSetOracleInput S
  have hsqrt_prod :
      (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (ballCount n k))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt (ballCount n k * 2 ^ n))⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, ← Real.sqrt_mul (by positivity), mul_comm]
  have hbase_state :
      liftWork (weightBallPrep n k).toLinearIsometry (alg3Init n) =
        ∑ x : BitString n,
          (if weight x ≤ k then (((Real.sqrt (ballCount n k))⁻¹ : ℝ) : ℂ) else 0) •
            ket (q₀, false, x) := by
    change liftWork (weightBallPrep n k).toLinearIsometry (ket (q₀, false, 0)) = _
    rw [liftWork_ket]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [weightBallPrep_ket_zero, weightBallState]
  by_cases hk0 : k = 0
  · subst hk0
    have hrun0 : run (alg3U n 0) (alg3Init n) o 0 =
        workHadamard n (liftWork (weightBallPrep n 0).toLinearIsometry (alg3Init n)) := by
      simp [run, alg3U]
    rw [hrun0, hbase_state, workHadamard, hadamardTransform_apply]
    simp only [workHadamardEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fintype.card_fin]
    by_cases hqb : q = q₀ ∧ b = false
    · obtain ⟨rfl, rfl⟩ := hqb
      simp only [and_self, ↓reduceIte, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        smul_eq_mul, ket_apply, Prod.mk.injEq, true_and]
      have hinner : ∀ a : BitString n,
          (∑ x : BitString n,
            (if weight x ≤ 0 then (((Real.sqrt (ballCount n 0))⁻¹ : ℝ) : ℂ) else 0) *
              if a = x then 1 else 0) =
          if weight a ≤ 0 then (((Real.sqrt (ballCount n 0))⁻¹ : ℝ) : ℂ) else 0 := fun a => by
        rw [Finset.sum_eq_single a (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
        simp
      simp_rw [hinner]
      rw [Complex.ofReal_mul, ← hsqrt_prod, Finset.sum_filter, Complex.ofReal_sum, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : weight a ≤ 0
      · have ha0 : a = 0 := by
          funext l
          by_contra hne
          have h1 : 1 ≤ weight a := by
            rw [← card_idxSet]
            exact Finset.one_le_card.mpr ⟨l, by
              simp [Bool.eq_true_of_not_eq_false hne]⟩
          omega
        subst ha0
        simp only [ha, ↓reduceIte, zero_dotProduct, Bool.zero_eq_false, signVal_false,
          Complex.ofReal_one, mul_one, one_mul]
      · simp [ha]
    · simp only [hqb, ↓reduceIte, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        smul_eq_mul, ket_apply, Prod.mk.injEq]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ =>
        mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ => ?_))
      have hne : ¬(q = q₀ ∧ b = false ∧ a = x) := fun h => hqb ⟨h.1, h.2.1⟩
      simp [hne]
  · -- Main case `k ≥ 1`: track the cumulative phase after `t` queries (`t < k`).
    let stepPhase (r : ℕ) (x : BitString n) : ℂ :=
      if weight x ≤ k then
        match (onesList x)[r]? with
        | some j => ((signVal (subSetOracle S (singleBit j)) : ℝ) : ℂ)
        | none => 1
      else 1
    let routedState (t : ℕ) : State (2 ^ n) (BitString n) :=
      ∑ x : BitString n,
        ((if weight x ≤ k then (((Real.sqrt (ballCount n k))⁻¹ : ℝ) : ℂ) else 0) *
          ∏ r ∈ Finset.range t, stepPhase r x) •
          ket (queryRoute n k t (q₀, false, x))
    have hstep_oracle : ∀ (r : ℕ) (x : BitString n),
        phaseOracle o (ket (queryRoute n k r (q₀, false, x))) =
          stepPhase r x • ket (queryRoute n k r (q₀, false, x)) := by
      intro r x
      ext p
      simp only [phaseOracle_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
      by_cases hp : p = queryRoute n k r (q₀, false, x)
      · subst hp
        simp only [↓reduceIte, mul_one]
        change (if (false ^^ routeCtrl n k r x) &&
            o (BitString.equivFin n ((BitString.equivFin n).symm q₀ + routeIdx n k r x))
          then (-1 : ℂ) else 1) = stepPhase r x
        simp only [stepPhase, routeCtrl, routeIdx, o, subSetOracleInput, Bool.false_xor]
        by_cases hx : weight x ≤ k
        · cases hget : (onesList x)[r]? with
          | none =>
            simp [hx]
          | some j =>
            simp only [hx, Option.isSome_some, and_self, decide_true, Bool.true_and,
              ↓reduceIte, q₀, Equiv.symm_apply_apply, zero_add]
            cases subSetOracle S (singleBit j) <;> simp [signVal]
        · simp [hx]
      · simp [hp]
    have hrec : ∀ t : ℕ, t < k →
        run (alg3U n k) (alg3Init n) o t = routedState t := by
      intro t ht
      induction t with
      | zero =>
        simp only [run, alg3U, hk0, ↓reduceIte, LinearIsometry.coe_comp,
          Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry, hbase_state,
          map_sum, map_smul, permute_ket]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp
      | succ t ih =>
        have hprev := ih (by omega)
        have hne_t : t + 1 ≠ 0 := Nat.succ_ne_zero t
        rw [run, hprev]
        simp only [alg3U, hk0, hne_t, ht, ↓reduceIte, LinearIsometry.coe_comp,
          Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry, Nat.add_sub_cancel]
        dsimp only [routedState]
        simp only [map_sum, map_smul, hstep_oracle, smul_smul, permute_ket]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hinv : queryRoute n k t (queryRoute n k t (q₀, false, x)) = (q₀, false, x) :=
          (queryRoute n k t).left_inv (q₀, false, x)
        rw [hinv, Finset.prod_range_succ]
        ring_nf
    -- Final step `t = k`: undo routing `k - 1` and apply `workHadamard n`.
    have hprev := hrec (k - 1) (by omega)
    have hrun_step : run (alg3U n k) (alg3Init n) o ((k - 1) + 1) =
        workHadamard n
          (∑ x : BitString n,
            (if weight x ≤ k then
              (((Real.sqrt (ballCount n k))⁻¹ : ℝ) : ℂ) * ((signVal (x ⬝ᵥ bitOrSet S) : ℝ) : ℂ)
            else 0) • ket (q₀, false, x)) := by
      rw [run, hprev]
      have heq_k : k - 1 + 1 = k := by omega
      rw [heq_k]
      simp only [alg3U, hk0, lt_self_iff_false, ↓reduceIte, LinearIsometry.coe_comp,
        Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry]
      congr 1
      dsimp only [routedState]
      simp only [map_sum, map_smul, hstep_oracle, smul_smul, permute_ket]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hinv : queryRoute n k (k - 1) (queryRoute n k (k - 1) (q₀, false, x)) =
          (q₀, false, x) := (queryRoute n k (k - 1)).left_inv (q₀, false, x)
      rw [hinv]
      by_cases hx : weight x ≤ k
      · simp only [hx, ↓reduceIte]
        congr 1
        rw [mul_assoc, ← Finset.prod_range_succ, heq_k]
        congr 1
        have hlen_le : (onesList x).length ≤ k := by rw [onesList_length]; exact hx
        have htrunc : (∏ r ∈ Finset.range k, stepPhase r x) =
            ∏ r ∈ Finset.range (onesList x).length, stepPhase r x := by
          symm
          refine Finset.prod_subset (Finset.range_mono hlen_le) ?_
          intro r _ hr
          have hge : (onesList x).length ≤ r := by
            rw [Finset.mem_range] at hr; omega
          simp [stepPhase, hx, List.getElem?_eq_none hge]
        have hcongr : (∏ r ∈ Finset.range (onesList x).length, stepPhase r x) =
            ∏ r ∈ Finset.range (onesList x).length,
              match (onesList x)[r]? with
              | some j => ((signVal (subSetOracle S (singleBit j)) : ℝ) : ℂ)
              | none => 1 :=
          Finset.prod_congr rfl fun r _ => by simp [stepPhase, hx]
        rw [htrunc, hcongr, prod_signVal_onesList]
      · simp [hx]
    have hrun_k : run (alg3U n k) (alg3Init n) o k =
        workHadamard n
          (∑ x : BitString n,
            (if weight x ≤ k then
              (((Real.sqrt (ballCount n k))⁻¹ : ℝ) : ℂ) * ((signVal (x ⬝ᵥ bitOrSet S) : ℝ) : ℂ)
            else 0) • ket (q₀, false, x)) := by
      rwa [Nat.sub_add_cancel (by omega)] at hrun_step
    rw [hrun_k, workHadamard, hadamardTransform_apply]
    simp only [workHadamardEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fintype.card_fin]
    by_cases hqb : q = q₀ ∧ b = false
    · obtain ⟨rfl, rfl⟩ := hqb
      simp only [and_self, ↓reduceIte, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        smul_eq_mul, ket_apply, Prod.mk.injEq, true_and]
      have hinner : ∀ a : BitString n,
          (∑ x : BitString n,
            (if weight x ≤ k then
              (((Real.sqrt (ballCount n k))⁻¹ : ℝ) : ℂ) * ((signVal (x ⬝ᵥ bitOrSet S) : ℝ) : ℂ)
            else 0) * if a = x then 1 else 0) =
          if weight a ≤ k then
            (((Real.sqrt (ballCount n k))⁻¹ : ℝ) : ℂ) * ((signVal (a ⬝ᵥ bitOrSet S) : ℝ) : ℂ)
          else 0 := fun a => by
        rw [Finset.sum_eq_single a (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
        simp
      simp_rw [hinner]
      rw [Complex.ofReal_mul, ← hsqrt_prod, Finset.sum_filter, Complex.ofReal_sum, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : weight a ≤ k
      · simp only [ha, ↓reduceIte]
        have hdot : signVal (a ⬝ᵥ (bitOrSet S + τ)) =
            signVal (a ⬝ᵥ τ) * signVal (a ⬝ᵥ bitOrSet S) := by
          rw [dotProduct_add, ← signVal_xor, Bool.xor_comm]
          rfl
        rw [hdot]; push_cast; ring
      · simp [ha]
    · simp only [hqb, ↓reduceIte, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        smul_eq_mul, ket_apply, Prod.mk.injEq]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ =>
        mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ => ?_))
      have hne : ¬(q = q₀ ∧ b = false ∧ a = x) := fun h => hqb ⟨h.1, h.2.1⟩
      simp [hne]

/-- **Eq. (17) (`Pr_Mk`, `main.tex:541-546`)**: Algorithm 3 outputs `t = ⋁_{s ∈ S} s` with
exact probability `M_k / 2^n`. -/
theorem alg3_success_prob_eq (n k : ℕ) (S : Finset (BitString n)) :
    let ψ := run (alg3U n k) (alg3Init n) (subSetOracleInput S) k
    have hψ : ‖ψ‖ = 1 := by rw [norm_run, norm_alg3Init]
    measureOut ψ hψ (fun p => p.2.2) (bitOrSet S) =
      ENNReal.ofReal ((ballCount n k : ℝ) / (2 : ℝ) ^ n) := by
  intro ψ hψ
  rw [measureOut_eq_ofReal_measureProb]
  congr 1
  rw [measureProb]
  set q₀ : Fin (2 ^ n) := BitString.equivFin n 0
  have hfilt :
      (univ.filter fun p : Fin (2 ^ n) × Bool × BitString n => p.2.2 = bitOrSet S) =
      (univ : Finset (Fin (2 ^ n) × Bool)).image fun qb => (qb.1, qb.2, bitOrSet S) := by
    ext ⟨q, b, x⟩
    simp [eq_comm]
  rw [hfilt, Finset.sum_image (fun p₁ _ p₂ _ heq =>
    Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj (Prod.mk.inj heq).2).1)]
  rw [Finset.sum_eq_single (q₀, false)]
  · have hamp := run_alg3_apply n k S q₀ false (bitOrSet S)
    simp only [q₀, and_self, ↓reduceIte] at hamp
    change ‖ψ.ofLp (q₀, false, bitOrSet S)‖ ^ 2 = _
    rw [hamp, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hsum_ones :
        (∑ x ∈ univ.filter (fun x : BitString n => weight x ≤ k),
          signVal (x ⬝ᵥ (bitOrSet S + bitOrSet S))) = (ballCount n k : ℝ) := by
      have h0 : bitOrSet S + bitOrSet S = 0 := by
        funext l; change (bitOrSet S l ^^ bitOrSet S l) = false; simp
      rw [h0]
      simp only [dotProduct_zero, Bool.zero_eq_false, signVal_false, Finset.sum_const,
        nsmul_eq_mul, mul_one, ← ballCount_eq_card]
    rw [hsum_ones, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    have hMne : (ballCount n k : ℝ) ≠ 0 := by exact_mod_cast (ballCount_pos n k).ne'
    field_simp [hMne]
  · intro ⟨q, b⟩ _ hne
    have hamp := run_alg3_apply n k S q b (bitOrSet S)
    have hnot : ¬(q = BitString.equivFin n 0 ∧ b = false) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
    simp only [hnot, ↓reduceIte] at hamp
    change ‖ψ.ofLp (q, b, bitOrSet S)‖ ^ 2 = 0
    rw [hamp]; simp
  · simp

/-! ### Gaussian Q-function bound (Eqs. (18)–(19)) and non-asymptotic Hoeffding tail bound -/

/-- The complementary standard Gaussian distribution function `Q(x)` (Eq. (18), `main.tex:580`). -/
noncomputable def gaussianQ (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi x, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)

/-- **Eq. (19) (`qfunc-bound`, `main.tex:585`)**: for every `x ≥ 0`,
`Q(x) ≤ (1 / 2) * exp(-x^2 / 2)`, with equality at `x = 0`. -/
theorem gaussianQ_le_half_exp {x : ℝ} (hx : 0 ≤ x) :
    gaussianQ x ≤ (1 / 2) * Real.exp (-(x ^ 2) / 2) := by
  have hint_major :
      MeasureTheory.IntegrableOn
        (fun t : ℝ => Real.exp (-(x ^ 2) / 2) * Real.exp (-(1 / 2 : ℝ) * (t - x) ^ 2))
        (Set.Ioi x) := by
    have h0 : MeasureTheory.Integrable (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ 2)) :=
      integrable_exp_neg_mul_sq (by norm_num)
    have hshift : MeasureTheory.Integrable
        (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * (t - x) ^ 2)) :=
      h0.comp_sub_right x
    exact (hshift.const_mul (Real.exp (-(x ^ 2) / 2))).integrableOn
  have hint_lhs :
      MeasureTheory.IntegrableOn
        (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) (Set.Ioi x) := by
    have h0 : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
      integrable_exp_neg_mul_sq (by norm_num)
    have heq : (fun t : ℝ => Real.exp (-(t ^ 2) / 2)) =
        (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
      funext fun t => by congr 1; ring
    rw [heq]
    exact h0.integrableOn
  have hmono :
      (∫ t in Set.Ioi x, Real.exp (-(t ^ 2) / 2)) ≤
      ∫ t in Set.Ioi x, Real.exp (-(x ^ 2) / 2) * Real.exp (-(1 / 2 : ℝ) * (t - x) ^ 2) := by
    refine MeasureTheory.setIntegral_mono_on hint_lhs hint_major measurableSet_Ioi fun t ht => ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have htx : 0 ≤ t - x := by linarith [Set.mem_Ioi.mp ht]
    have hcross : 0 ≤ x * (t - x) := mul_nonneg hx htx
    nlinarith
  have hshift_int :
      (∫ t in Set.Ioi x, Real.exp (-(1 / 2 : ℝ) * (t - x) ^ 2)) =
        Real.sqrt (2 * Real.pi) / 2 := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_add_right_eq_self _ x]
    have hfun : (fun u : ℝ =>
        (Set.Ioi x).indicator (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * (t - x) ^ 2)) (u + x)) =
        (Set.Ioi (0 : ℝ)).indicator (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ 2)) := by
      funext u
      by_cases hu : (0 : ℝ) < u
      · have hux : x < u + x := by linarith
        simp [Set.indicator_of_mem (Set.mem_Ioi.mpr hux),
          Set.indicator_of_mem (Set.mem_Ioi.mpr hu)]
      · have hux : ¬(x < u + x) := by linarith
        simp [Set.indicator_of_notMem (show u + x ∉ Set.Ioi x from hux),
          Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hu)]
    rw [hfun, MeasureTheory.integral_indicator measurableSet_Ioi, integral_gaussian_Ioi]
    congr 2; ring
  rw [gaussianQ, MeasureTheory.integral_const_mul]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  calc (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in Set.Ioi x, Real.exp (-(t ^ 2) / 2)
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ t in Set.Ioi x, Real.exp (-(x ^ 2) / 2) * Real.exp (-(1 / 2 : ℝ) * (t - x) ^ 2) :=
        mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hsqrt_pos.le)
    _ = (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.exp (-(x ^ 2) / 2) * (Real.sqrt (2 * Real.pi) / 2)) := by
        rw [MeasureTheory.integral_const_mul, hshift_int]
    _ = (1 / 2) * Real.exp (-(x ^ 2) / 2) := by
        field_simp [hsqrt_pos.ne']

theorem gaussianQ_zero : gaussianQ 0 = 1 / 2 := by
  rw [gaussianQ, MeasureTheory.integral_const_mul]
  have h1 : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2) / 2)) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * t ^ 2) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => by congr 1; ring
  rw [h1, integral_gaussian_Ioi]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hdiv]
  field_simp [hsqrt_pos.ne']

/-- **Non-asymptotic Hoeffding tail bound** for the Hamming-ball weight `M_k / 2^n` via
`Cslib.Probability.PMF.pi_sum_ge_mean_add`:
for all `n ≥ 1` and `lam ≥ 0`, setting `k = ⌊n / 2 + lam * √n⌋₊`,
`1 - M_k / 2^n ≤ exp(-2 * lam^2)`. -/
theorem ballCount_tail_le_exp {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) :
    1 - (ballCount n ⌊(n : ℝ) / 2 + lam * Real.sqrt n⌋₊ : ℝ) / (2 : ℝ) ^ n ≤
      Real.exp (-2 * lam ^ 2) := by
  set k := ⌊(n : ℝ) / 2 + lam * Real.sqrt n⌋₊
  let p : ∀ _ : Fin n, PMF Bool := fun _ => Cslib.Probability.PMF.uniformOfFintype Bool
  let score : ∀ _ : Fin n, Bool → ℝ := fun _ b => if b then 1 else 0
  have hscore : ∀ (i : Fin n) (b : Bool), b ∈ (p i).support → score i b ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ b _
    cases b <;> simp [score]
  have hmean : (∑ _i : Fin n, ∑ b : Bool, (p _i b).toReal * score _i b) = (n : ℝ) / 2 := by
    have h1 : ∀ i : Fin n, (∑ b : Bool, (p i b).toReal * score i b) = 1 / 2 := fun i => by
      simp only [p, score, Fintype.sum_bool, Cslib.Probability.PMF.uniformOfFintype_apply,
        Fintype.card_bool, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero,
        ENNReal.toReal_inv]
      norm_num
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hhoeff := Cslib.Probability.PMF.pi_sum_ge_mean_add p score zero_le_one hscore
    (ε := lam * Real.sqrt n) (by positivity)
  rw [hmean, Fintype.card_fin] at hhoeff
  -- Simplify the Hoeffding exponent `-2 * (lam * √n)^2 / (n * 1^2) = -2 * lam^2`.
  have hexp : -2 * (lam * Real.sqrt n) ^ 2 / ((n : ℝ) * 1 ^ 2) = -2 * lam ^ 2 := by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp [hn0]
  rw [hexp] at hhoeff
  -- Relate `1 - M_k / 2^n` to `(PMF.pi p).toOuterMeasure {x | n/2 + lam * √n ≤ weight x}`.
  have hpi_val :
      ∀ x : BitString n, (Cslib.Probability.PMF.pi p) x = ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) := by
    intro x
    rw [Cslib.Probability.PMF.pi_apply]
    have hprod : (∏ _i : Fin n, (Cslib.Probability.PMF.uniformOfFintype Bool) (x _i)) =
        ∏ _i : Fin n, ENNReal.ofReal ((2 : ℝ)⁻¹) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.ofReal_inv_of_pos]
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by positivity), inv_pow]
  have hsum_score : ∀ x : BitString n, (∑ i : Fin n, score i (x i)) = (weight x : ℝ) := by
    intro x
    rw [weight_eq_sum_toNat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => by cases x i <;> simp [score]
  have hsub :
      ({x : BitString n | k < weight x} : Set (BitString n)) ⊆
      {x : BitString n | (n : ℝ) / 2 + lam * Real.sqrt n ≤ ∑ i : Fin n, score i (x i)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [hsum_score]
    have hlt : (n : ℝ) / 2 + lam * Real.sqrt n < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hge : (k : ℝ) + 1 ≤ (weight x : ℝ) := by exact_mod_cast hx
    linarith
  have hmeas_le :
      ((Cslib.Probability.PMF.pi p).toOuterMeasure {x : BitString n | k < weight x}).toReal ≤
        Real.exp (-2 * lam ^ 2) := by
    have hmono := (Cslib.Probability.PMF.pi p).toOuterMeasure.mono hsub
    have hle1 : (Cslib.Probability.PMF.pi p).toOuterMeasure
        {x : BitString n | (n : ℝ) / 2 + lam * Real.sqrt n ≤ ∑ i : Fin n, score i (x i)} ≤ 1 := by
      calc (Cslib.Probability.PMF.pi p).toOuterMeasure _
          ≤ (Cslib.Probability.PMF.pi p).toOuterMeasure Set.univ :=
            (Cslib.Probability.PMF.pi p).toOuterMeasure.mono (Set.subset_univ _)
        _ = ∑' x, (Cslib.Probability.PMF.pi p) x := by
            rw [PMF.toOuterMeasure_apply]
            simp
        _ = 1 := (Cslib.Probability.PMF.pi p).tsum_coe
    have hfin : (Cslib.Probability.PMF.pi p).toOuterMeasure
        {x : BitString n | (n : ℝ) / 2 + lam * Real.sqrt n ≤ ∑ i : Fin n, score i (x i)} ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top hle1
    exact (ENNReal.toReal_mono hfin hmono).trans hhoeff
  -- Compute the LHS outer measure explicitly as `1 - M_k / 2^n`.
  have hmeas_eq :
      ((Cslib.Probability.PMF.pi p).toOuterMeasure {x : BitString n | k < weight x}).toReal =
        1 - (ballCount n k : ℝ) / (2 : ℝ) ^ n := by
    have hset : ({x : BitString n | k < weight x} : Set (BitString n)) =
        ↑(univ.filter fun x : BitString n => k < weight x) := by
      ext x; simp
    rw [hset, PMF.toOuterMeasure_apply_finset]
    have hsum :
        (∑ x ∈ univ.filter (fun x : BitString n => k < weight x),
          (Cslib.Probability.PMF.pi p) x) =
        ENNReal.ofReal ((((univ.filter fun x : BitString n => k < weight x).card : ℝ)) /
          (2 : ℝ) ^ n) := by
      simp_rw [hpi_val, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [hsum, ENNReal.toReal_ofReal (by positivity)]
    have hcompl : (univ.filter fun x : BitString n => k < weight x).card +
        ballCount n k = 2 ^ n := by
      rw [ballCount_eq_card]
      have hcard := Finset.card_filter_add_card_filter_not (s := (univ : Finset (BitString n)))
        (p := fun x => weight x ≤ k)
      simp only [not_le, Finset.card_univ, BitString.card] at hcard
      omega
    have h2pos : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hreal : ((univ.filter fun x : BitString n => k < weight x).card : ℝ) =
        (2 : ℝ) ^ n - (ballCount n k : ℝ) := by
      have : ((univ.filter fun x : BitString n => k < weight x).card : ℝ) +
          (ballCount n k : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hcompl
      linarith
    rw [hreal, sub_div, div_self h2pos]
  rwa [← hmeas_eq]

/-- **Lemma 2 (`le:independence`, `main.tex:415-422`)**:
For any target error bound `ε > 0`, there exists a constant `C ≥ 0` independent of `n` such that
for every `n ≥ 1` and every `S ⊆ {0, 1}^n`, setting `k = ⌊n / 2 + C √n⌋₊ ≤ n / 2 + C √n`,
Algorithm 3 makes `k` queries to the quantum sub-set oracle `O_sub` and outputs
`t = ⋁_{s ∈ S} s` with probability at least `1 - ε`. -/
theorem lemma2_subset_extraction {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n →
      let k := ⌊(n : ℝ) / 2 + C * Real.sqrt n⌋₊
      (k : ℝ) ≤ (n : ℝ) / 2 + C * Real.sqrt n ∧
      ∀ (S : Finset (BitString n)),
        let ψ := run (alg3U n k) (alg3Init n) (subSetOracleInput S) k
        have hψ : ‖ψ‖ = 1 := by rw [norm_run, norm_alg3Init]
        ENNReal.ofReal (1 - ε) ≤ measureOut ψ hψ (fun p => p.2.2) (bitOrSet S) := by
  let C : ℝ := Real.sqrt (max 0 (Real.log (1 / ε)) / 2)
  refine ⟨C, Real.sqrt_nonneg _, fun n hn => ?_⟩
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  refine ⟨Nat.floor_le (by positivity), fun S => ?_⟩
  intro ψ hψ
  rw [alg3_success_prob_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have htail := ballCount_tail_le_exp hn hC
  have hexp_le : Real.exp (-2 * C ^ 2) ≤ ε := by
    have hC2 : C ^ 2 = max 0 (Real.log (1 / ε)) / 2 := Real.sq_sqrt (by positivity)
    rw [hC2]
    have hlog_le : Real.log (1 / ε) ≤ max 0 (Real.log (1 / ε)) := le_max_right _ _
    have h1 : -2 * (max 0 (Real.log (1 / ε)) / 2) ≤ -Real.log (1 / ε) := by linarith
    calc Real.exp (-2 * (max 0 (Real.log (1 / ε)) / 2))
        ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.mpr h1
      _ = Real.exp (Real.log ε) := by rw [one_div, Real.log_inv, neg_neg]
      _ = ε := Real.exp_log hε
  linarith

end Papers.arxiv_2211_10667
