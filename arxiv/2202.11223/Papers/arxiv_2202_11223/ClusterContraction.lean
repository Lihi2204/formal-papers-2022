module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared C. Bronski, Lingyun Ding, Richard M.
   McLaughlin, "Correlation function of a random scalar field evolving with a rapidly
   fluctuating Gaussian process", arXiv:2202.11223v1, https://arxiv.org/abs/2202.11223. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_11223.SimplexPropagator

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Data.Finset.Pairwise
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# Wick Cluster Expansion and White-Noise Limit for Time-Ordered Multiplicative-Noise Propagators

This module completes the formalization of Section 5 of `arXiv:2202.11223v1`
(`MomentClosure.tex`, lines 338–461) in Lean with standard axioms
by combining the time-ordered Picard–Dyson expansion and Simplex Delta Contraction Theorem of
`Papers.arxiv_2202_11223.SimplexPropagator` with the Isserlis–Wick pair-partition theorem of
`PaperLib.Probability.Moments.Isserlis` and the stationary Ornstein–Uhlenbeck covariance from
`PaperLib.Probability.Diffusion.StationaryOrnsteinUhlenbeck`:

1. **Multilinear operator product expansion of `timeOrderedProduct (C + ξ • V)`**:
   exact algebraic expansion of `∏ (C(s_i) + ξ(s_i) • V(s_i))` over subsets `S : Finset (Fin n)`
   of stochastic noise insertions (`opClusterWord C V S`), together with the Wick expectation
   identity for centered Gaussian noise `ξ` via `Isserlis`, including vanishing of odd-order noise
   insertions and exact matching to the `n = 1, 2, 3, 4` source formulas.
2. **White-noise limit of every `n`-th order Picard–Dyson term (`E[dysonTermLeft] → averaged`)**:
   defining an `IsRegularizedWhiteNoise` process family `(ε > 0)` whose covariances equal
   `g² • rescaledKernel ρ ε (t - s)` (instantiated unconditionally on the stationary
   Ornstein–Uhlenbeck path process `stationaryIndependentOU2D` with `ouBaseKernel` and `ε = γ⁻¹`),
   we prove via iterated simplex delta contraction (`tendsto_setIntegral_orderedTimeSimplex_ite`)
   that every non-adjacent Wick pairing vanishes as `ε → 0⁺`, while adjacent pairings contract
   factor-by-factor with factor `g² / 2` to `(V(u) * V(u))`, yielding exact term-by-term
   convergence to `dysonTermLeft (averagedEvolutionOp C V g) n t` for **every** `n : ℕ`.
3. **Picard–Dyson propagator limit and non-vanishing finite-correlation counterexample**:
   dominated uniform convergence of the summed Dyson expectation over all `n` (under uniform
   bounds on `C`, `V`, and Gaussian covariance), plus a concrete non-commuting matrix witness
   showing that the non-adjacent third-order correlation integral
   `∫_{Ω_3(t)} R(s_2 - s_0) • V(s_2) * C(s_1) * V(s_0)` is strictly nonzero at finite correlation
   rate `γ > 0`, while tending to `0` as `γ → ∞`.

## Source correspondence

- `MomentClosure.tex`, Section 5 (lines 338–461):
  - Equations (24)–(26) and (28)–(30): `opClusterWord`,
    `timeOrderedProduct_multiplicativeNoiseOp_eq_sum`,
    `integral_timeOrderedProduct_gaussian_eq_sum`, `expectation_dysonTermLeft_first`,
    `expectation_dysonTermLeft_second`, `expectation_dysonTermLeft_third`,
    `expectation_dysonTermLeft_fourth`.
  - Equations (26)–(30) and Equation (25) (averaged Picard–Dyson propagator):
    `IsRegularizedWhiteNoise`, `isRegularizedWhiteNoise_stationaryOU`,
    `tendsto_wickCluster_setIntegral`,
    `tendsto_integral_dysonTermLeft_multiplicativeNoiseOp`,
    `tendsto_integral_dysonSeriesLeft_multiplicativeNoiseOp`.
  - Equation (31) (non-vanishing non-adjacent term at finite correlation time):
    `nonadjacentThirdOrderTerm_ou_ne_zero`, `tendsto_nonadjacentThirdOrderTerm_ou_zero`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Interval Nat NNReal Topology

namespace Papers.arxiv_2202_11223

/-! ### 1. Cluster Expansion of `timeOrderedProduct (multiplicativeNoiseOp C V ξ)` -/

section ClusterExpansion

/-- Ordered product `∏_{i = n-1}^{0} (if i ∈ S then V(s i) else C(s i))` in a ring `B`,
representing the `n`-th order operator monomial with stochastic `V`-insertions at indices `S`. -/
def opClusterWord {B : Type*} [One B] [Mul B] (C V : ℝ → B) :
    ∀ (n : ℕ), Finset (Fin n) → (Fin n → ℝ) → B
  | 0, _, _ => 1
  | n + 1, S, s =>
      (if Fin.last n ∈ S then V (s (Fin.last n)) else C (s (Fin.last n))) *
        opClusterWord C V n (S.preimage Fin.castSucc (Fin.castSucc_injective n).injOn) (Fin.init s)

theorem opClusterWord_def {B : Type*} [One B] [Mul B] (C V : ℝ → B) :
    opClusterWord C V = fun n S s ↦ match n with
      | 0 => 1
      | m + 1 => (if Fin.last m ∈ S then V (s (Fin.last m)) else C (s (Fin.last m))) *
          opClusterWord C V m (S.preimage Fin.castSucc (Fin.castSucc_injective m).injOn)
            (Fin.init s) := by
  ext n S s; cases n <;> rfl

@[simp, grind =] theorem opClusterWord_zero {B : Type*} [One B] [Mul B] (C V : ℝ → B)
    (S : Finset (Fin 0)) (s : Fin 0 → ℝ) : opClusterWord C V 0 S s = 1 := rfl

@[simp, grind =] theorem opClusterWord_succ {B : Type*} [One B] [Mul B] (C V : ℝ → B)
    (n : ℕ) (S : Finset (Fin (n + 1))) (s : Fin (n + 1) → ℝ) :
    opClusterWord C V (n + 1) S s =
      (if Fin.last n ∈ S then V (s (Fin.last n)) else C (s (Fin.last n))) *
        opClusterWord C V n (S.preimage Fin.castSucc (Fin.castSucc_injective n).injOn)
          (Fin.init s) := rfl

@[simp] theorem opClusterWord_empty {B : Type*} [One B] [Mul B] (C V : ℝ → B) :
    ∀ (n : ℕ) (s : Fin n → ℝ), opClusterWord C V n ∅ s = timeOrderedProduct C n s
  | 0, _ => rfl
  | n + 1, s => by simp [opClusterWord_succ, timeOrderedProduct_succ, opClusterWord_empty C V n]

@[simp] theorem opClusterWord_univ {B : Type*} [One B] [Mul B] (C V : ℝ → B) :
    ∀ (n : ℕ) (s : Fin n → ℝ), opClusterWord C V n Finset.univ s = timeOrderedProduct V n s
  | 0, _ => rfl
  | n + 1, s => by
    simp [opClusterWord_succ, timeOrderedProduct_succ, opClusterWord_univ C V n]

theorem continuous_opClusterWord {B : Type*} [NormedRing B] {C V : ℝ → B}
    (hC : Continuous C) (hV : Continuous V) :
    ∀ (n : ℕ) (S : Finset (Fin n)), Continuous (opClusterWord C V n S)
  | 0, _ => continuous_const
  | n + 1, S => by
    rw [funext (opClusterWord_succ C V n S)]
    have hhd : Continuous fun s : Fin (n + 1) → ℝ ↦
        if Fin.last n ∈ S then V (s (Fin.last n)) else C (s (Fin.last n)) := by
      by_cases hl : Fin.last n ∈ S
      · have hfn : (fun s : Fin (n + 1) → ℝ ↦
            if Fin.last n ∈ S then V (s (Fin.last n)) else C (s (Fin.last n))) =
            fun s ↦ V (s (Fin.last n)) := by ext s; exact ite_eq_left_iff.mpr fun h ↦ absurd hl h
        rw [hfn]; exact hV.comp (continuous_apply (Fin.last n))
      · have hfn : (fun s : Fin (n + 1) → ℝ ↦
            if Fin.last n ∈ S then V (s (Fin.last n)) else C (s (Fin.last n))) =
            fun s ↦ C (s (Fin.last n)) := by ext s; exact ite_eq_right_iff.mpr fun h ↦ absurd h hl
        rw [hfn]; exact hC.comp (continuous_apply (Fin.last n))
    exact hhd.mul ((continuous_opClusterWord hC hV n _).comp
      (continuous_pi fun j ↦ continuous_apply j.castSucc))

theorem norm_opClusterWord_le {B : Type*} [NormedRing B] [NormOneClass B] {C V : ℝ → B}
    {MC MV : ℝ} (hMC : 0 ≤ MC) (hMV : 0 ≤ MV) :
    ∀ (n : ℕ) (S : Finset (Fin n)) (s : Fin n → ℝ),
      (∀ i, ‖C (s i)‖ ≤ MC) → (∀ i, ‖V (s i)‖ ≤ MV) →
      ‖opClusterWord C V n S s‖ ≤ MV ^ S.card * MC ^ (n - S.card)
  | 0, S, _, _, _ => by
    obtain rfl : S = ∅ := Subsingleton.elim S ∅
    simp
  | n + 1, S, s, hC, hV => by
    let S' : Finset (Fin n) := S.preimage Fin.castSucc (Fin.castSucc_injective n).injOn
    have ih := norm_opClusterWord_le hMC hMV n S' (Fin.init s)
      (fun j ↦ hC j.castSucc) (fun j ↦ hV j.castSucc)
    have hmap : S'.image Fin.castSucc = S.erase (Fin.last n) := by
      ext k; simp only [S', Finset.mem_image, Finset.mem_preimage, Finset.mem_erase]
      refine k.lastCases (motive := fun k ↦ (∃ a, a.castSucc ∈ S ∧ a.castSucc = k) ↔
          k ≠ Fin.last n ∧ k ∈ S)
        ⟨fun ⟨a, _, ha⟩ ↦ absurd ha (Fin.castSucc_lt_last a).ne, fun h ↦ absurd rfl h.1⟩
        fun j ↦ ⟨fun ⟨a, ha, heq⟩ ↦ ⟨(Fin.castSucc_lt_last j).ne,
          (Fin.castSucc_injective n heq) ▸ ha⟩, fun h ↦ ⟨j, h.2, rfl⟩⟩
    have hcard_S' : S'.card = (S.erase (Fin.last n)).card := by
      rw [← hmap, Finset.card_image_of_injective S' (Fin.castSucc_injective n)]
    have hle : S'.card ≤ n := by
      calc S'.card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
        _ = n := Fintype.card_fin n
    rw [opClusterWord_succ]
    refine (norm_mul_le _ _).trans ?_
    by_cases hlast : Fin.last n ∈ S
    · have hcard : S.card = S'.card + 1 := by
        rw [hcard_S', Finset.card_erase_of_mem hlast]
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨Fin.last n, hlast⟩
        omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlast h), hcard,
        show n + 1 - (S'.card + 1) = n - S'.card by omega, pow_succ']
      refine (mul_le_mul (hV (Fin.last n)) ih (norm_nonneg _) hMV).trans_eq (by ring)
    · have hcard : S.card = S'.card := by
        rw [hcard_S', Finset.erase_eq_of_notMem hlast]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlast), hcard,
        show n + 1 - S'.card = (n - S'.card) + 1 by omega, pow_succ']
      refine (mul_le_mul (hC (Fin.last n)) ih (norm_nonneg _) hMC).trans_eq (by ring)

/-- Multilinear expansion of `timeOrderedProduct (multiplicativeNoiseOp C V ξ) n s` into
`∑ S : Finset (Fin n), (∏ i ∈ S, ξ (s i)) • opClusterWord C V n S s`. -/
theorem timeOrderedProduct_multiplicativeNoiseOp_eq_sum {B : Type*} [Ring B] [Module ℝ B]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] (C V : ℝ → B) (ξ : ℝ → ℝ) :
    ∀ (n : ℕ) (s : Fin n → ℝ),
      timeOrderedProduct (multiplicativeNoiseOp C V ξ) n s =
        ∑ S : Finset (Fin n), (∏ i ∈ S, ξ (s i)) • opClusterWord C V n S s
  | 0, s => by
    rw [timeOrderedProduct_zero, Fintype.sum_subsingleton (a := (∅ : Finset (Fin 0)))]
    simp
  | n + 1, s => by
    let e : (Bool × Finset (Fin n)) ≃ Finset (Fin (n + 1)) :=
      { toFun p :=
          if p.1 then insert (Fin.last n) (p.2.image Fin.castSucc) else p.2.image Fin.castSucc
        invFun S :=
          (decide (Fin.last n ∈ S), S.preimage Fin.castSucc (Fin.castSucc_injective n).injOn)
        left_inv p := by
          rcases p with ⟨b, S⟩
          cases b
          · ext j
            · simp [(Fin.castSucc_lt_last _).ne]
            · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_preimage, Finset.mem_image]
              exact ⟨fun ⟨a, ha, heq⟩ ↦ (Fin.castSucc_injective n heq) ▸ ha,
                fun h ↦ ⟨j, h, rfl⟩⟩
          · ext j
            · simp
            · simp only [↓reduceIte, Finset.mem_preimage, Finset.mem_insert, Finset.mem_image]
              exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd h1 (Fin.castSucc_lt_last j).ne)
                fun ⟨a, ha, heq⟩ ↦ (Fin.castSucc_injective n heq) ▸ ha,
                fun h ↦ Or.inr ⟨j, h, rfl⟩⟩
        right_inv S := by
          ext k
          refine k.lastCases ?_ fun j ↦ ?_
          · by_cases hl : Fin.last n ∈ S <;> simp [hl, (Fin.castSucc_lt_last _).ne]
          · by_cases hl : Fin.last n ∈ S <;>
              simp [hl, (Fin.castSucc_lt_last j).ne, Finset.mem_image, Finset.mem_preimage] }
    rw [timeOrderedProduct_succ, multiplicativeNoiseOp_apply,
      timeOrderedProduct_multiplicativeNoiseOp_eq_sum C V ξ n (Fin.init s),
      add_mul, smul_mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.smul_sum]
    have hsplit : ∀ T : Finset (Fin n),
        ξ (s (Fin.last n)) • (V (s (Fin.last n)) *
            ((∏ i ∈ T, ξ (Fin.init s i)) • opClusterWord C V n T (Fin.init s))) =
          (∏ i ∈ insert (Fin.last n) (T.image Fin.castSucc), ξ (s i)) •
            opClusterWord C V (n + 1) (insert (Fin.last n) (T.image Fin.castSucc)) s ∧
        C (s (Fin.last n)) *
            ((∏ i ∈ T, ξ (Fin.init s i)) • opClusterWord C V n T (Fin.init s)) =
          (∏ i ∈ T.image Fin.castSucc, ξ (s i)) •
            opClusterWord C V (n + 1) (T.image Fin.castSucc) s := by
      intro T
      have hprod_img : ∏ i ∈ T.image Fin.castSucc, ξ (s i) = ∏ i ∈ T, ξ (Fin.init s i) := by
        rw [Finset.prod_image (fun a _ b _ h ↦ Fin.castSucc_injective n h)]
        rfl
      have hnotmem : Fin.last n ∉ T.image Fin.castSucc := by
        simp only [Finset.mem_image, not_exists, not_and]
        exact fun a _ ha ↦ (Fin.castSucc_lt_last a).ne ha
      have hpre_eq : (T.image Fin.castSucc).preimage Fin.castSucc
          (Fin.castSucc_injective n).injOn = T := by
        ext j; simp [(Fin.castSucc_injective n).eq_iff]
      have hpre_ins : (insert (Fin.last n) (T.image Fin.castSucc)).preimage Fin.castSucc
          (Fin.castSucc_injective n).injOn = T := by
        ext j; simp [(Fin.castSucc_lt_last j).ne, (Fin.castSucc_injective n).eq_iff]
      constructor
      · rw [Finset.prod_insert hnotmem, hprod_img, opClusterWord_succ,
          ite_eq_left_iff.mpr (fun h ↦ absurd (by simp : Fin.last n ∈ insert (Fin.last n) _) h),
          hpre_ins, mul_smul_comm, smul_smul]
      · rw [hprod_img, opClusterWord_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hnotmem),
          hpre_eq, mul_smul_comm]
    have hbij : ∑ S : Finset (Fin (n + 1)),
        (∏ i ∈ S, ξ (s i)) • opClusterWord C V (n + 1) S s =
        ∑ p : Bool × Finset (Fin n), (∏ i ∈ e p, ξ (s i)) •
          opClusterWord C V (n + 1) (e p) s :=
      (Fintype.sum_equiv e _ _ fun p ↦ rfl).symm
    rw [hbij, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun T _ ↦ (hsplit T).1
    · exact Finset.sum_congr rfl fun T _ ↦ (hsplit T).2

end ClusterExpansion

/-! ### 2. Wick Cluster Expectation Identity via Isserlis–Wick Theorem -/

section WickExpectation

/-- Symmetric pair-partition contraction weight of a finite set `S : Finset (Fin n)` with
respect to a covariance function `R : ℝ → ℝ → ℝ` evaluated at `s : Fin n → ℝ`. -/
def wickPairingWeight (R : ℝ → ℝ → ℝ) {n : ℕ} (S : Finset (Fin n)) (s : Fin n → ℝ) : ℝ :=
  ∑ P ∈ Finset.univ.filter (fun P : Finpartition S ↦ P.IsPairing),
    ∏ B ∈ P.parts, pairBlockWeight (fun i j ↦ R (s i) (s j)) B

theorem wickPairingWeight_def (R : ℝ → ℝ → ℝ) {n : ℕ} (S : Finset (Fin n)) (s : Fin n → ℝ) :
    wickPairingWeight R S s =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition S ↦ P.IsPairing),
        ∏ B ∈ P.parts, pairBlockWeight (fun i j ↦ R (s i) (s j)) B := rfl

@[simp] theorem wickPairingWeight_empty (R : ℝ → ℝ → ℝ) {n : ℕ} (s : Fin n → ℝ) :
    wickPairingWeight R (∅ : Finset (Fin n)) s = 1 := by
  classical
  have huniq : (Finset.univ.filter fun P : Finpartition (∅ : Finset (Fin n)) ↦ P.IsPairing) =
      {Finpartition.empty (Finset (Fin n))} := by
    ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    obtain rfl : P = Finpartition.empty (Finset (Fin n)) := by
      ext B; simp [Finpartition.parts_eq_empty_iff.mpr rfl]
    simp [Finpartition.isPairing_iff]
  rw [wickPairingWeight_def, huniq, Finset.sum_singleton]; simp

theorem wickPairingWeight_of_odd (R : ℝ → ℝ → ℝ) {n : ℕ} {S : Finset (Fin n)} (hS : Odd S.card)
    (s : Fin n → ℝ) : wickPairingWeight R S s = 0 := by
  classical
  rw [wickPairingWeight_def, Finset.filter_eq_empty_iff.mpr fun _ _ ↦
    Finpartition.not_isPairing_of_not_even (Nat.not_even_iff_odd.mpr hS), Finset.sum_empty]

theorem wickPairingWeight_pair (R : ℝ → ℝ → ℝ) (hRsym : ∀ x y, R x y = R y x)
    {n : ℕ} {i j : Fin n} (hij : i ≠ j) (s : Fin n → ℝ) :
    wickPairingWeight R {i, j} s = R (s i) (s j) := by
  classical
  have huniq : (Finset.univ.filter fun P : Finpartition ({i, j} : Finset (Fin n)) ↦ P.IsPairing) =
      {Finpartition.indiscrete (Finset.insert_nonempty i {j}).ne_empty} := by
    ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hP
      ext B; rw [Finpartition.indiscrete_parts, Finset.mem_singleton]
      refine ⟨fun hB ↦ Finset.eq_of_subset_of_card_le (P.le hB) ?_, fun hB ↦ ?_⟩
      · rw [Finpartition.isPairing_iff.mp hP B hB, Finset.card_pair hij]
      · subst hB; obtain ⟨C, hC, hiC⟩ := P.exists_mem (Finset.mem_insert_self i {j})
        exact (Finset.eq_of_subset_of_card_le (P.le hC)
          (by rw [Finpartition.isPairing_iff.mp hP C hC, Finset.card_pair hij])) ▸ hC
    · rintro rfl; rw [Finpartition.isPairing_iff]; intro B hB
      rw [Finpartition.indiscrete_parts, Finset.mem_singleton] at hB; subst hB
      exact Finset.card_pair hij
  rw [wickPairingWeight_def, huniq, Finset.sum_singleton, Finpartition.indiscrete_parts,
    Finset.prod_singleton, pairBlockWeight_pair hij (hRsym _ _)]

private lemma isGaussian_map_eval {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {P : Measure Ω} {ξ : ℝ → Ω → ℝ} (hξ : IsGaussianProcess ξ P) (s : ι → ℝ) :
    IsGaussian (P.map (fun ω k ↦ ξ (s k) ω)) := by
  let := Fintype.ofFinite ι
  let I : Finset ℝ := Finset.univ.image s
  have hG := hξ.hasGaussianLaw I
  let T : (I → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun k ↦
      ContinuousLinearMap.proj ⟨s k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
  have hcomp : (fun ω (k : ι) ↦ ξ (s k) ω) = T ∘ (fun ω ↦ I.restrict (ξ · ω)) := by
    ext ω k; simp [T, Finset.restrict]
  have hmap : P.map (fun ω k ↦ ξ (s k) ω) = (P.map (fun ω ↦ I.restrict (ξ · ω))).map T := by
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
      T.continuous.measurable.aemeasurable hG.aemeasurable]
  have : IsGaussian (P.map (fun ω ↦ I.restrict (ξ · ω))) := hG.isGaussian_map
  rw [hmap]; infer_instance

theorem continuous_wickPairingWeight {R : ℝ → ℝ → ℝ} (hR : Continuous (Function.uncurry R)) :
    ∀ (n : ℕ) (S : Finset (Fin n)), Continuous (wickPairingWeight R S) := by
  classical
  intro n S
  rw [funext (wickPairingWeight_def R S)]
  have hcomp (p : Fin n × Fin n) : Continuous fun s : Fin n → ℝ ↦ R (s p.1) (s p.2) := by
    change Continuous (Function.uncurry R ∘ fun s : Fin n → ℝ ↦ (s p.1, s p.2))
    exact hR.comp ((continuous_apply p.1).prodMk (continuous_apply p.2))
  simp_rw [pairBlockWeight_def]
  fun_prop

/-- Centered Gaussian process expectation of `∏ i ∈ S, ξ (s i)` for a finite set of
time points `s : Fin n → ℝ`. -/
theorem integral_prod_of_isCenteredGaussianProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsGaussianProcess ξ P) (hmean : ∀ t, ∫ ω, ξ t ω ∂P = 0)
    (n : ℕ) (S : Finset (Fin n)) (s : Fin n → ℝ) :
    ∫ ω, (∏ i ∈ S, ξ (s i) ω) ∂P =
      wickPairingWeight (fun u v ↦ ∫ ω, ξ u ω * ξ v ω ∂P) S s := by
  have : IsProbabilityMeasure P := ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure hξ
  let μ : Measure (Fin n → ℝ) := P.map (fun ω k ↦ ξ (s k) ω)
  have hmeas_map : AEMeasurable (fun ω (k : Fin n) ↦ ξ (s k) ω) P :=
    aemeasurable_pi_iff.mpr fun k ↦ (hξ.hasGaussianLaw {s k}).aemeasurable.eval ⟨s k, by simp⟩
  have hgauss_μ : IsGaussian μ := isGaussian_map_eval hξ s
  have hμ_zero (k : Fin n) : μ[ContinuousLinearMap.proj (R := ℝ) k] = 0 := by
    dsimp [μ]
    change ∫ x : Fin n → ℝ, ContinuousLinearMap.proj (R := ℝ) k x ∂(P.map fun ω k ↦ ξ (s k) ω) = 0
    rw [integral_map hmeas_map
      (ContinuousLinearMap.proj (R := ℝ) k).continuous.aestronglyMeasurable]
    exact hmean (s k)
  have hwick := IsGaussian.integral_prod_sub_dual μ S (fun k ↦ ContinuousLinearMap.proj k)
  simp_rw [hμ_zero, sub_zero] at hwick
  have hlhs : (∫ ω, (∏ i ∈ S, ξ (s i) ω) ∂P) =
      ∫ x : Fin n → ℝ, (∏ i ∈ S, ContinuousLinearMap.proj (R := ℝ) i x) ∂μ := by
    dsimp [μ]
    rw [integral_map hmeas_map (by fun_prop)]
  rw [hlhs, hwick]
  dsimp [wickPairingWeight]
  refine Finset.sum_congr rfl fun P' _ ↦ Finset.prod_congr rfl fun B _ ↦ ?_
  refine pairBlockWeight_congr fun u _ v _ _ ↦ ?_
  rw [covariance]
  simp only [hμ_zero u, hμ_zero v, sub_zero]
  have hcov : ∫ x : Fin n → ℝ, (ContinuousLinearMap.proj (R := ℝ) u) x *
      (ContinuousLinearMap.proj (R := ℝ) v) x ∂μ = ∫ ω, ξ (s u) ω * ξ (s v) ω ∂P := by
    dsimp [μ]
    change ∫ x : Fin n → ℝ, x u * x v ∂(P.map fun ω k ↦ ξ (s k) ω) = _
    rw [integral_map hmeas_map
      (by fun_prop : Continuous fun x : Fin n → ℝ ↦ x u * x v).aestronglyMeasurable]
  exact hcov

/-- Integrability of `ω ↦ ∏ i ∈ S, ξ (s i) ω` under a Gaussian process `ξ`. -/
theorem integrable_prod_of_isGaussianProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℝ → Ω → ℝ} (hξ : IsGaussianProcess ξ P) (n : ℕ) (S : Finset (Fin n)) (s : Fin n → ℝ) :
    Integrable (fun ω ↦ ∏ i ∈ S, ξ (s i) ω) P := by
  have : IsProbabilityMeasure P := ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure hξ
  let μ : Measure (Fin n → ℝ) := P.map (fun ω k ↦ ξ (s k) ω)
  have hmeas_map : AEMeasurable (fun ω (k : Fin n) ↦ ξ (s k) ω) P :=
    aemeasurable_pi_iff.mpr fun k ↦ (hξ.hasGaussianLaw {s k}).aemeasurable.eval ⟨s k, by simp⟩
  have hgauss_μ : IsGaussian μ := isGaussian_map_eval hξ s
  have hint_μ := IsGaussian.integrable_prod_clm μ S (fun k ↦ ContinuousLinearMap.proj k)
    fun _ ↦ 0
  simpa [Function.comp_def] using
    (integrable_map_measure (by fun_prop : Continuous fun x : Fin n → ℝ ↦
      ∏ i ∈ S, (ContinuousLinearMap.proj (R := ℝ) i x + 0)).aestronglyMeasurable
    hmeas_map).mp hint_μ

/-- Expectation of `timeOrderedProduct (multiplicativeNoiseOp C V ξ) n s` under a centered
Gaussian process `ξ` in a Banach algebra `B`. -/
theorem integral_timeOrderedProduct_gaussian_eq_sum {Ω B : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    {C V : ℝ → B} {ξ : ℝ → Ω → ℝ} (hξ : IsGaussianProcess ξ P) (hmean : ∀ t, ∫ ω, ξ t ω ∂P = 0)
    (n : ℕ) (s : Fin n → ℝ) :
    (∫ ω, timeOrderedProduct (multiplicativeNoiseOp C V (ξ · ω)) n s ∂P) =
      ∑ S : Finset (Fin n),
        wickPairingWeight (fun u v ↦ ∫ ω, ξ u ω * ξ v ω ∂P) S s • opClusterWord C V n S s := by
  have : IsProbabilityMeasure P := ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure hξ
  simp_rw [timeOrderedProduct_multiplicativeNoiseOp_eq_sum]
  rw [integral_finsetSum _ fun S _ ↦
    (integrable_prod_of_isGaussianProcess hξ n S s).smul_const _]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [integral_smul_const, integral_prod_of_isCenteredGaussianProcess hξ hmean n S s]

/-- Joint integrability of `(ω, s) ↦ timeOrderedProduct (C + ξ(s, ω) V) n s` on
`P × volume.restrict (orderedTimeSimplex n t)` when `C, V` are continuous, `t ≥ 0`, and
`ξ` is a jointly measurable centered Gaussian process with continuous covariance `R`. -/
theorem integrableOn_timeOrderedProduct_gaussian_prod {Ω B : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedRing B] [NormedAlgebra ℝ B]
    {C V : ℝ → B} (hC : Continuous C) (hV : Continuous V) {ξ : ℝ → Ω → ℝ}
    (hξ : IsGaussianProcess ξ P) (hmean : ∀ t, ∫ ω, ξ t ω ∂P = 0)
    (hξ_meas : Measurable (Function.uncurry ξ))
    (hcov_cont : Continuous (Function.uncurry fun u v ↦ ∫ ω, ξ u ω * ξ v ω ∂P))
    (n : ℕ) (t : ℝ) :
    Integrable (fun p : Ω × (Fin n → ℝ) ↦
      timeOrderedProduct (multiplicativeNoiseOp C V (ξ · p.1)) n p.2)
      (P.prod (volume.restrict (orderedTimeSimplex n t))) := by
  classical
  have : IsProbabilityMeasure P := ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure hξ
  let μ_s : Measure (Fin n → ℝ) := volume.restrict (orderedTimeSimplex n t)
  have hfin_s : IsFiniteMeasure μ_s := ⟨by
    change volume.restrict (orderedTimeSimplex n t) Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (isCompact_orderedTimeSimplex n t).measure_lt_top⟩
  simp_rw [timeOrderedProduct_multiplicativeNoiseOp_eq_sum]
  refine integrable_finsetSum _ fun S _ ↦ ?_
  let K : (Fin n → ℝ) → B := opClusterWord C V n S
  have hK_cont : Continuous K := continuous_opClusterWord hC hV n S
  obtain ⟨M₀, hM₀⟩ := ((isCompact_orderedTimeSimplex n t).image
    (continuous_norm.comp hK_cont)).isBounded.exists_norm_le
  let M : ℝ := max M₀ 0 + 1
  have hK_bd : ∀ s ∈ orderedTimeSimplex n t, ‖K s‖ ≤ M := fun s hs ↦ by
    have hb := hM₀ ‖K s‖ ⟨s, hs, rfl⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hb; linarith [le_max_left M₀ 0]
  have hM_nonneg : 0 ≤ M := by positivity
  have hprod_meas : AEStronglyMeasurable
      (fun p : Ω × (Fin n → ℝ) ↦ (∏ i ∈ S, ξ (p.2 i) p.1) • K p.2) (P.prod μ_s) := by
    refine AEStronglyMeasurable.smul ?_
      (hK_cont.comp_aestronglyMeasurable measurable_snd.aestronglyMeasurable)
    refine Finset.aestronglyMeasurable_fun_prod S fun i _ ↦ ?_
    exact (hξ_meas.comp (Measurable.prodMk (f := fun p : Ω × (Fin n → ℝ) ↦ p.2 i)
      ((continuous_apply i).measurable.comp measurable_snd) measurable_fst)).aestronglyMeasurable
  rw [integrable_prod_iff' hprod_meas]
  refine ⟨ae_of_all _ fun s ↦ (integrable_prod_of_isGaussianProcess hξ n S s).smul_const (K s),
    ?_⟩
  have hnorm_le : ∀ s ∈ orderedTimeSimplex n t,
      (∫ ω, ‖(∏ i ∈ S, ξ (s i) ω) • K s‖ ∂P) ≤
        Real.sqrt (∫ ω, (∏ i ∈ S, ξ (s i) ω) ^ 2 ∂P) * M := fun s hs ↦ by
    simp_rw [norm_smul, Real.norm_eq_abs]
    rw [integral_mul_const]
    refine mul_le_mul ?_ (hK_bd s hs) (norm_nonneg _) (Real.sqrt_nonneg _)
    have hint2 : Integrable (fun ω ↦ (∏ i ∈ S, ξ (s i) ω) ^ 2) P := by
      let μ : Measure (Fin n → ℝ) := P.map (fun ω k ↦ ξ (s k) ω)
      have hmeas_map : AEMeasurable (fun ω (k : Fin n) ↦ ξ (s k) ω) P :=
        aemeasurable_pi_iff.mpr fun k ↦
          (hξ.hasGaussianLaw {s k}).aemeasurable.eval ⟨s k, by simp⟩
      have hgauss_μ : IsGaussian μ := isGaussian_map_eval hξ s
      have hint_μ := IsGaussian.integrable_prod_clm μ (Finset.univ : Finset (S ⊕ S))
        (fun p ↦ ContinuousLinearMap.proj (Sum.elim (fun x : S ↦ x.1) (fun x : S ↦ x.1) p))
        fun _ ↦ 0
      have heq_sq : (fun ω ↦ (∏ i ∈ S, ξ (s i) ω) ^ 2) =
          (fun x : Fin n → ℝ ↦ ∏ p : S ⊕ S,
            (ContinuousLinearMap.proj (R := ℝ) (Sum.elim Subtype.val Subtype.val p) x + 0)) ∘
            fun ω k ↦ ξ (s k) ω := by
        ext ω
        simp only [Function.comp_apply, ContinuousLinearMap.proj_apply, add_zero, sq,
          Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
        rw [← Finset.prod_coe_sort S fun i ↦ ξ (s i) ω]
      rw [heq_sq]
      exact (integrable_map_measure (by fun_prop : Continuous fun x : Fin n → ℝ ↦
        ∏ p : S ⊕ S, (ContinuousLinearMap.proj (R := ℝ) (Sum.elim Subtype.val Subtype.val p) x +
          0)).aestronglyMeasurable hmeas_map).mp hint_μ
    have hsq : ∫ ω, |∏ i ∈ S, ξ (s i) ω| ∂P ≤
        Real.sqrt (∫ ω, (∏ i ∈ S, ξ (s i) ω) ^ 2 ∂P) := by
      have haesm : AEStronglyMeasurable (fun ω ↦ |∏ i ∈ S, ξ (s i) ω|) P := by
        have h1 : AEStronglyMeasurable (fun ω ↦ ∏ i ∈ S, ξ (s i) ω) P :=
          Finset.aestronglyMeasurable_fun_prod S fun i _ ↦
            (hξ.hasGaussianLaw {s i}).aemeasurable.eval ⟨s i, by simp⟩ |>.aestronglyMeasurable
        exact h1.norm
      have hconj : Real.HolderConjugate 2 2 := by constructor <;> norm_num
      have hmem : MemLp (fun ω ↦ |∏ i ∈ S, ξ (s i) ω|) 2 P :=
        (memLp_two_iff_integrable_sq haesm).mpr (by simpa [sq_abs] using hint2)
      have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) hconj
        (f := fun ω ↦ |∏ i ∈ S, ξ (s i) ω|) (g := fun _ ↦ (1 : ℝ))
        (ae_of_all _ fun _ ↦ abs_nonneg _) (ae_of_all _ fun _ ↦ by norm_num)
        (by simpa [ENNReal.ofReal_ofNat] using hmem) (memLp_const _)
      simpa [Real.sqrt_eq_rpow, sq_abs, Real.rpow_two, integral_const, probReal_univ] using
        hholder
    exact hsq
  have hsq_cont : Continuous fun s : Fin n → ℝ ↦
      Real.sqrt (∫ ω, (∏ i ∈ S, ξ (s i) ω) ^ 2 ∂P) * M := by
    have heq_w : (fun s : Fin n → ℝ ↦ ∫ ω, (∏ i ∈ S, ξ (s i) ω) ^ 2 ∂P) =
        fun s : Fin n → ℝ ↦ ∑ P' ∈ Finset.univ.filter (fun P' : Finpartition
            (Finset.univ : Finset (S ⊕ S)) ↦ P'.IsPairing),
          ∏ B ∈ P'.parts, pairBlockWeight (fun (p q : S ⊕ S) ↦
            ∫ ω, ξ (s (Sum.elim Subtype.val Subtype.val p)) ω *
              ξ (s (Sum.elim Subtype.val Subtype.val q)) ω ∂P) B := by
      ext s
      let μ : Measure (Fin n → ℝ) := P.map (fun ω k ↦ ξ (s k) ω)
      have hmeas_map : AEMeasurable (fun ω (k : Fin n) ↦ ξ (s k) ω) P :=
        aemeasurable_pi_iff.mpr fun k ↦
          (hξ.hasGaussianLaw {s k}).aemeasurable.eval ⟨s k, by simp⟩
      have hgauss_μ : IsGaussian μ := isGaussian_map_eval hξ s
      have hμ_zero (k : Fin n) : μ[ContinuousLinearMap.proj (R := ℝ) k] = 0 := by
        dsimp [μ]
        change ∫ x : Fin n → ℝ,
          ContinuousLinearMap.proj (R := ℝ) k x ∂(P.map fun ω k ↦ ξ (s k) ω) = 0
        rw [integral_map hmeas_map
          (ContinuousLinearMap.proj (R := ℝ) k).continuous.aestronglyMeasurable]
        exact hmean (s k)
      have hwick := IsGaussian.integral_prod_sub_dual μ (Finset.univ : Finset (S ⊕ S))
        (fun p ↦ ContinuousLinearMap.proj (Sum.elim Subtype.val Subtype.val p))
      simp_rw [hμ_zero, sub_zero] at hwick
      have hlhs : (∫ ω, (∏ i ∈ S, ξ (s i) ω) ^ 2 ∂P) =
          ∫ x : Fin n → ℝ, ∏ p : S ⊕ S,
            ContinuousLinearMap.proj (R := ℝ) (Sum.elim Subtype.val Subtype.val p) x ∂μ := by
        have heq_f : (fun ω ↦ (∏ i ∈ S, ξ (s i) ω) ^ 2) =
            fun ω ↦ (fun x : Fin n → ℝ ↦ ∏ p : S ⊕ S,
              ContinuousLinearMap.proj (R := ℝ) (Sum.elim Subtype.val Subtype.val p) x)
              (fun k ↦ ξ (s k) ω) := by
          ext ω
          simp only [ContinuousLinearMap.proj_apply, sq, Fintype.prod_sum_type, Sum.elim_inl,
            Sum.elim_inr]
          rw [← Finset.prod_coe_sort S fun i ↦ ξ (s i) ω]
        rw [heq_f]
        exact (integral_map hmeas_map (by fun_prop : Continuous fun x : Fin n → ℝ ↦
          ∏ p : S ⊕ S,
            ContinuousLinearMap.proj (R := ℝ) (Sum.elim Subtype.val Subtype.val p) x
          ).aestronglyMeasurable).symm
      rw [hlhs, hwick]
      refine Finset.sum_congr rfl fun P' _ ↦ Finset.prod_congr rfl fun B _ ↦ ?_
      refine pairBlockWeight_congr fun p _ q _ _ ↦ ?_
      rw [covariance]; simp only [hμ_zero, sub_zero]
      dsimp [μ]
      change (∫ x : Fin n → ℝ, x (Sum.elim Subtype.val Subtype.val p) *
          x (Sum.elim Subtype.val Subtype.val q) ∂(P.map fun ω k ↦ ξ (s k) ω)) = _
      rw [integral_map hmeas_map
        (by fun_prop : Continuous fun x : Fin n → ℝ ↦
          x (Sum.elim Subtype.val Subtype.val p) *
            x (Sum.elim Subtype.val Subtype.val q)).aestronglyMeasurable]
    have hcont_inner : Continuous fun s : Fin n → ℝ ↦ ∫ ω, (∏ i ∈ S, ξ (s i) ω) ^ 2 ∂P := by
      rw [heq_w]
      have hpair_cont (p q : S ⊕ S) : Continuous fun s : Fin n → ℝ ↦
          ∫ ω, ξ (s (Sum.elim Subtype.val Subtype.val p)) ω *
            ξ (s (Sum.elim Subtype.val Subtype.val q)) ω ∂P := by
        change Continuous (Function.uncurry (fun u v ↦ ∫ ω, ξ u ω * ξ v ω ∂P) ∘
          fun s : Fin n → ℝ ↦
            (s (Sum.elim Subtype.val Subtype.val p), s (Sum.elim Subtype.val Subtype.val q)))
        exact hcov_cont.comp ((continuous_apply _).prodMk (continuous_apply _))
      simp_rw [pairBlockWeight_def]
      fun_prop
    exact (Real.continuous_sqrt.comp hcont_inner).mul continuous_const
  have hsm_norm : StronglyMeasurable fun p : Ω × (Fin n → ℝ) ↦
      ‖(∏ i ∈ S, ξ (p.2 i) p.1) • K p.2‖ := by
    have hsm_prod : StronglyMeasurable fun p : Ω × (Fin n → ℝ) ↦
        (∏ i ∈ S, ξ (p.2 i) p.1) • K p.2 := by
      refine StronglyMeasurable.smul ?_ (hK_cont.stronglyMeasurable.comp_measurable measurable_snd)
      refine Finset.stronglyMeasurable_fun_prod S fun i _ ↦ ?_
      exact (hξ_meas.comp (Measurable.prodMk (f := fun p : Ω × (Fin n → ℝ) ↦ p.2 i)
        ((continuous_apply i).measurable.comp measurable_snd) measurable_fst)).stronglyMeasurable
    exact hsm_prod.norm
  refine Integrable.mono'
    (hsq_cont.continuousOn.integrableOn_compact (μ := volume) (isCompact_orderedTimeSimplex n t))
    (hsm_norm.integral_prod_left'.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_orderedTimeSimplex n t)] with s hs
  change ‖∫ x : Ω, ‖(∏ i ∈ S, ξ (s i) x) • K s‖ ∂P‖ ≤ _
  rw [Real.norm_of_nonneg (integral_nonneg fun ω ↦ norm_nonneg _)]
  exact hnorm_le s hs

/-- Exact `E[dysonTermLeft (C + ξ • V) n t]` expressed as a finite sum over Wick cluster sets `S`
of set integrals on `orderedTimeSimplex n t`. -/
theorem integral_dysonTermLeft_multiplicativeNoiseOp_eq_sum {Ω B : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    {C V : ℝ → B} (hC : Continuous C) (hV : Continuous V) {ξ : ℝ → Ω → ℝ}
    (hξ : IsGaussianProcess ξ P) (hmean : ∀ t, ∫ ω, ξ t ω ∂P = 0)
    (hξ_cont : ∀ ω, Continuous (ξ · ω))
    (hξ_meas : Measurable (Function.uncurry ξ))
    (hcov_cont : Continuous (Function.uncurry fun u v ↦ ∫ ω, ξ u ω * ξ v ω ∂P))
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, dysonTermLeft (multiplicativeNoiseOp C V (ξ · ω)) n t ∂P) =
      ∑ S : Finset (Fin n), ∫ s in orderedTimeSimplex n t,
        wickPairingWeight (fun u v ↦ ∫ ω, ξ u ω * ξ v ω ∂P) S s • opClusterWord C V n S s := by
  have : IsProbabilityMeasure P := ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure hξ
  have hint_prod := integrableOn_timeOrderedProduct_gaussian_prod hC hV hξ hmean hξ_meas hcov_cont
    n t
  have heq : (fun ω ↦ dysonTermLeft (multiplicativeNoiseOp C V (ξ · ω)) n t) =
      fun ω ↦ ∫ s in orderedTimeSimplex n t,
        timeOrderedProduct (multiplicativeNoiseOp C V (ξ · ω)) n s := by
    ext ω
    exact dysonTermLeft_eq_setIntegral_orderedTimeSimplex
      (continuous_multiplicativeNoiseOp hC hV (hξ_cont ω)) n ht
  rw [heq, integral_integral_swap hint_prod]
  have hpoint (s : Fin n → ℝ) :
      (∫ ω, timeOrderedProduct (multiplicativeNoiseOp C V (ξ · ω)) n s ∂P) =
        ∑ S : Finset (Fin n),
          wickPairingWeight (fun u v ↦ ∫ ω, ξ u ω * ξ v ω ∂P) S s •
            opClusterWord C V n S s :=
    integral_timeOrderedProduct_gaussian_eq_sum hξ hmean n s
  simp_rw [hpoint]
  refine integral_finsetSum _ fun S _ ↦ ?_
  exact ((continuous_wickPairingWeight hcov_cont n S).smul
    (continuous_opClusterWord hC hV n S)).continuousOn.integrableOn_compact
    (isCompact_orderedTimeSimplex n t)

/-- **Low-order exact expectations (`n = 1, 2, 3`)** matching Equations (25)–(29) of
`MomentClosure.tex`: explicit Wick cluster expansions before taking the white-noise limit. -/
theorem expectation_dysonTermLeft_first {Ω B : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    {C V : ℝ → B} (hC : Continuous C) (hV : Continuous V) {ξ : ℝ → Ω → ℝ}
    (hξ : IsGaussianProcess ξ P) (hmean : ∀ t, ∫ ω, ξ t ω ∂P = 0)
    (hξ_cont : ∀ ω, Continuous (ξ · ω)) (hξ_meas : Measurable (Function.uncurry ξ))
    (hcov_cont : Continuous (Function.uncurry fun u v ↦ ∫ ω, ξ u ω * ξ v ω ∂P))
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, dysonTermLeft (multiplicativeNoiseOp C V (ξ · ω)) 1 t ∂P) =
      ∫ s in (0 : ℝ)..t, C s := by
  rw [integral_dysonTermLeft_multiplicativeNoiseOp_eq_sum hC hV hξ hmean hξ_cont hξ_meas
    hcov_cont 1 ht]
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
    ext S; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : (0 : Fin 1) ∈ S
    · right; ext i; obtain rfl := Subsingleton.elim i 0; simp [h0]
    · left; ext i; obtain rfl := Subsingleton.elim i 0; simp [h0]
  rw [huniv, Finset.sum_pair (by decide)]
  have hodd : ∫ s in orderedTimeSimplex 1 t,
      wickPairingWeight (fun u v ↦ ∫ ω, ξ u ω * ξ v ω ∂P) ({0} : Finset (Fin 1)) s •
        opClusterWord C V 1 ({0} : Finset (Fin 1)) s = 0 := by
    simp_rw [wickPairingWeight_of_odd _ (by decide : Odd ({0} : Finset (Fin 1)).card),
      zero_smul, integral_zero]
  rw [hodd, add_zero]
  have h1 : (∫ s in orderedTimeSimplex 1 t,
      wickPairingWeight (fun u v ↦ ∫ ω, ξ u ω * ξ v ω ∂P) ∅ s •
        opClusterWord C V 1 ∅ s) =
      ∫ s in orderedTimeSimplex 1 t, (C ∘ fun u : Fin 1 → ℝ ↦ u 0) s := by
    refine setIntegral_congr_fun (measurableSet_orderedTimeSimplex 1 t) fun s _ ↦ ?_
    simp [wickPairingWeight_empty, opClusterWord_empty]
  rw [h1, setIntegral_orderedTimeSimplex_eq_simplexIteratedIntegral 1 ht
    (hC.comp (continuous_apply 0))]
  simp only [simplexIteratedIntegral_succ, simplexIteratedIntegral_zero, Function.comp_apply,
    Fin.snoc_zero]

theorem expectation_dysonTermLeft_second {Ω B : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    {C V : ℝ → B} (hC : Continuous C) (hV : Continuous V) {ξ : ℝ → Ω → ℝ}
    (hξ : IsGaussianProcess ξ P) (hmean : ∀ t, ∫ ω, ξ t ω ∂P = 0)
    (hξ_cont : ∀ ω, Continuous (ξ · ω)) (hξ_meas : Measurable (Function.uncurry ξ))
    (hcov_cont : Continuous (Function.uncurry fun u v ↦ ∫ ω, ξ u ω * ξ v ω ∂P))
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, dysonTermLeft (multiplicativeNoiseOp C V (ξ · ω)) 2 t ∂P) =
      (∫ s in orderedTimeSimplex 2 t, C (s 1) * C (s 0)) +
        ∫ s in orderedTimeSimplex 2 t,
          (∫ ω, ξ (s 1) ω * ξ (s 0) ω ∂P) • (V (s 1) * V (s 0)) := by
  rw [integral_dysonTermLeft_multiplicativeNoiseOp_eq_sum hC hV hξ hmean hξ_cont hξ_meas
    hcov_cont 2 ht]
  let R (u v : ℝ) : ℝ := ∫ ω, ξ u ω * ξ v ω ∂P
  have hRsym : ∀ u v, R u v = R v u := fun u v ↦ by simp only [R, mul_comm]
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by
    ext S; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
    · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
    · left; ext i; fin_cases i <;> simp [h0, h1]
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  have h1_odd : ∀ s : Fin 2 → ℝ, wickPairingWeight R ({0} : Finset (Fin 2)) s = 0 :=
    fun s ↦ wickPairingWeight_of_odd R (by decide) s
  have h2_odd : ∀ s : Fin 2 → ℝ, wickPairingWeight R ({1} : Finset (Fin 2)) s = 0 :=
    fun s ↦ wickPairingWeight_of_odd R (by decide) s
  have h_empty : ∀ s : Fin 2 → ℝ,
      wickPairingWeight R (∅ : Finset (Fin 2)) s • opClusterWord C V 2 ∅ s = C (s 1) * C (s 0) :=
    fun s ↦ by
      rw [wickPairingWeight_empty, one_smul, opClusterWord_empty]
      simp [timeOrderedProduct_succ, Fin.init]
  have h_pair : ∀ s : Fin 2 → ℝ,
      wickPairingWeight R ({0, 1} : Finset (Fin 2)) s • opClusterWord C V 2 {0, 1} s =
        R (s 1) (s 0) • (V (s 1) * V (s 0)) := fun s ↦ by
    rw [wickPairingWeight_pair R hRsym (by decide : (0 : Fin 2) ≠ 1) s, hRsym (s 0) (s 1)]
    congr 1
    have hu : ({0, 1} : Finset (Fin 2)) = Finset.univ := by ext i; fin_cases i <;> simp
    rw [hu, opClusterWord_univ]
    simp [timeOrderedProduct_succ, Fin.init]
  have hz1 : ∫ s in orderedTimeSimplex 2 t,
      wickPairingWeight R ({0} : Finset (Fin 2)) s • opClusterWord C V 2 {0} s = 0 := by
    simp_rw [h1_odd, zero_smul, integral_zero]
  have hz2 : ∫ s in orderedTimeSimplex 2 t,
      wickPairingWeight R ({1} : Finset (Fin 2)) s • opClusterWord C V 2 {1} s = 0 := by
    simp_rw [h2_odd, zero_smul, integral_zero]
  rw [hz1, hz2, zero_add, zero_add]
  congr 1
  · exact setIntegral_congr_fun (measurableSet_orderedTimeSimplex 2 t) fun s _ ↦ h_empty s
  · exact setIntegral_congr_fun (measurableSet_orderedTimeSimplex 2 t) fun s _ ↦ h_pair s

theorem expectation_dysonTermLeft_third {Ω B : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    {C V : ℝ → B} (hC : Continuous C) (hV : Continuous V) {ξ : ℝ → Ω → ℝ}
    (hξ : IsGaussianProcess ξ P) (hmean : ∀ t, ∫ ω, ξ t ω ∂P = 0)
    (hξ_cont : ∀ ω, Continuous (ξ · ω)) (hξ_meas : Measurable (Function.uncurry ξ))
    (hcov_cont : Continuous (Function.uncurry fun u v ↦ ∫ ω, ξ u ω * ξ v ω ∂P))
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, dysonTermLeft (multiplicativeNoiseOp C V (ξ · ω)) 3 t ∂P) =
      (∫ s in orderedTimeSimplex 3 t, C (s 2) * C (s 1) * C (s 0)) +
        (∫ s in orderedTimeSimplex 3 t,
          (∫ ω, ξ (s 1) ω * ξ (s 0) ω ∂P) • (C (s 2) * (V (s 1) * V (s 0)))) +
        (∫ s in orderedTimeSimplex 3 t,
          (∫ ω, ξ (s 2) ω * ξ (s 1) ω ∂P) • (V (s 2) * (V (s 1) * C (s 0)))) +
        (∫ s in orderedTimeSimplex 3 t,
          (∫ ω, ξ (s 2) ω * ξ (s 0) ω ∂P) • (V (s 2) * (C (s 1) * V (s 0)))) := by
  rw [integral_dysonTermLeft_multiplicativeNoiseOp_eq_sum hC hV hξ hmean hξ_cont hξ_meas
    hcov_cont 3 ht]
  let R (u v : ℝ) : ℝ := ∫ ω, ξ u ω * ξ v ω ∂P
  have hRsym : ∀ u v, R u v = R v u := fun u v ↦ by simp only [R, mul_comm]
  have huniv : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {1, 2}, {0, 2}, {0, 1, 2}} := by
    ext S; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
      by_cases h2 : (2 : Fin 3) ∈ S
    · right; right; right; right; right; right; right; ext i; fin_cases i <;> simp [h0, h1, h2]
    · right; right; right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
    · right; right; right; right; right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
    · right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
    · right; right; right; right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
    · right; right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
    · left; ext i; fin_cases i <;> simp [h0, h1, h2]
  have hzero_odd (S : Finset (Fin 3)) (hS : Odd S.card) :
      (∫ s in orderedTimeSimplex 3 t,
        wickPairingWeight R S s • opClusterWord C V 3 S s) = 0 := by
    simp_rw [wickPairingWeight_of_odd R hS, zero_smul, integral_zero]
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide),
    hzero_odd {0} (by decide), hzero_odd {1} (by decide), hzero_odd {2} (by decide),
    hzero_odd {0, 1, 2} (by decide)]
  have he0 : (∫ s in orderedTimeSimplex 3 t,
      wickPairingWeight R ∅ s • opClusterWord C V 3 ∅ s) =
      ∫ s in orderedTimeSimplex 3 t, C (s 2) * C (s 1) * C (s 0) :=
    setIntegral_congr_fun (measurableSet_orderedTimeSimplex 3 t) fun s _ ↦ by
      rw [wickPairingWeight_empty, one_smul, opClusterWord_empty]
      simp [timeOrderedProduct_succ, Fin.init, mul_assoc]
  have he01 : (∫ s in orderedTimeSimplex 3 t,
      wickPairingWeight R {0, 1} s • opClusterWord C V 3 {0, 1} s) =
      ∫ s in orderedTimeSimplex 3 t, R (s 1) (s 0) • (C (s 2) * (V (s 1) * V (s 0))) :=
    setIntegral_congr_fun (measurableSet_orderedTimeSimplex 3 t) fun s _ ↦ by
      rw [wickPairingWeight_pair R hRsym (by decide : (0 : Fin 3) ≠ 1) s, hRsym (s 0) (s 1)]
      congr 1; simp [opClusterWord_succ, Fin.init]
  have he12 : (∫ s in orderedTimeSimplex 3 t,
      wickPairingWeight R {1, 2} s • opClusterWord C V 3 {1, 2} s) =
      ∫ s in orderedTimeSimplex 3 t, R (s 2) (s 1) • (V (s 2) * (V (s 1) * C (s 0))) :=
    setIntegral_congr_fun (measurableSet_orderedTimeSimplex 3 t) fun s _ ↦ by
      rw [wickPairingWeight_pair R hRsym (by decide : (1 : Fin 3) ≠ 2) s, hRsym (s 1) (s 2)]
      congr 1; simp [opClusterWord_succ, Fin.init]
  have he02 : (∫ s in orderedTimeSimplex 3 t,
      wickPairingWeight R {0, 2} s • opClusterWord C V 3 {0, 2} s) =
      ∫ s in orderedTimeSimplex 3 t, R (s 2) (s 0) • (V (s 2) * (C (s 1) * V (s 0))) :=
    setIntegral_congr_fun (measurableSet_orderedTimeSimplex 3 t) fun s _ ↦ by
      rw [wickPairingWeight_pair R hRsym (by decide : (0 : Fin 3) ≠ 2) s, hRsym (s 0) (s 2)]
      congr 1; simp [opClusterWord_succ, Fin.init]
  rw [he0, he01, he12, he02]; simp only [zero_add, add_zero, add_assoc]; rfl

end WickExpectation

/-! ### 3. Regularized White-Noise Processes and Canonical OU Realization -/

section RegularizedWhiteNoise

/-- A family of centered Gaussian processes `(ξ_ε)_{ε > 0}` on a probability space `Ω` with
continuous sample paths and jointly measurable maps is a **regularized white-noise family**
associated with symmetric correlation kernel `ρ` and noise amplitude `g` if for each `ε > 0`,
`ξ ε` has covariance `g^2 * rescaledKernel ρ ε (u - v)` for all nonnegative times `u, v ≥ 0`
and continuous covariance on `ℝ × ℝ`. -/
structure IsRegularizedWhiteNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : ℝ → ℝ) (g : ℝ) (ξ : ℝ → ℝ → Ω → ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  isGaussianProcess : ∀ {ε : ℝ}, 0 < ε → IsGaussianProcess (ξ ε) P
  integral_eq_zero : ∀ {ε : ℝ}, 0 < ε → ∀ t, ∫ ω, ξ ε t ω ∂P = 0
  continuous_sample : ∀ {ε : ℝ}, 0 < ε → ∀ ω, Continuous (ξ ε · ω)
  measurable_uncurry : ∀ {ε : ℝ}, 0 < ε → Measurable (Function.uncurry (ξ ε))
  continuous_cov : ∀ {ε : ℝ}, 0 < ε →
    Continuous (Function.uncurry fun u v ↦ ∫ ω, ξ ε u ω * ξ ε v ω ∂P)
  covariance_eq_nonneg : ∀ {ε : ℝ}, 0 < ε → ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v →
    ∫ ω, ξ ε u ω * ξ ε v ω ∂P = g ^ 2 * rescaledKernel ρ ε (u - v)

/-- Canonical stationary Ornstein–Uhlenbeck white-noise approximation family on
`(stationaryOU2DMeasure 1 1 1 1, ouBaseKernel)`: `ξ ε t ω = g √(1/ε) X_1((t/ε)^+)`. -/
def stationaryOUWhiteNoise (g ε t : ℝ) (ω : stationaryOU2DSpace) : ℝ :=
  g * Real.sqrt (1 / ε) * (stationaryIndependentOU2D 1 1 1 1 ω (t / ε).toNNReal).1

private lemma isGaussianProcess_stationaryOU_fst :
    IsGaussianProcess (fun (u : ℝ≥0) (ω : stationaryOU2DSpace) ↦
      (stationaryIndependentOU2D 1 1 1 1 ω u).1) (stationaryOU2DMeasure 1 1 1 1) := by
  let P := stationaryOU2DMeasure 1 1 1 1
  have hB : IsBrownianReal gluedWienerProcess stdWienerInfinitePi :=
    isBrownianReal_gluedWienerProcess
  have hG_W : IsGaussianProcess
      (ornsteinUhlenbeckPathwise 1 0 1 0 gluedWienerProcess) stdWienerInfinitePi :=
    hB.isGaussianProcess_ornsteinUhlenbeckPathwise 1 0 1 0
  let μ₁ := gaussianReal 0 (Real.toNNReal (1 / (2 * 1)))
  let μ₂ := gaussianReal 0 (Real.toNNReal (1 / (2 * 1)))
  have hOU_eq (u : ℝ≥0) (ω : stationaryOU2DSpace) :
      (stationaryIndependentOU2D 1 1 1 1 ω u).1 = Real.exp (-(u : ℝ)) * ω.1.1 +
        ornsteinUhlenbeckPathwise 1 0 1 0 gluedWienerProcess u ω.2.1 := by
    rw [stationaryIndependentOU2D_fst_eq_ornsteinUhlenbeckPathwise]
    simp only [ornsteinUhlenbeckPathwise_apply, sub_zero, zero_add, mul_zero,
      gluedWienerProcess_zero, sub_self, neg_mul, Real.sqrt_one, one_mul]
    ring
  refine ⟨fun I ↦ ?_⟩
  let Z : (ℝ × (I → ℝ)) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      (Real.exp (-(i.1 : ℝ))) • ContinuousLinearMap.fst ℝ ℝ (I → ℝ) +
        (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (I → ℝ))
  let W_fn : (ℕ → C(unitInterval, ℝ)) → (I → ℝ) :=
    fun w ↦ I.restrict (ornsteinUhlenbeckPathwise 1 0 1 0 gluedWienerProcess · w)
  have hG_I := hG_W.hasGaussianLaw I
  let W_meas : (ℕ → C(unitInterval, ℝ)) → (I → ℝ) := hG_I.aemeasurable.mk W_fn
  have hW_ae : W_fn =ᵐ[stdWienerInfinitePi] W_meas := hG_I.aemeasurable.ae_eq_mk
  have hmp_pair : MeasurePreserving (fun ω : stationaryOU2DSpace ↦ (ω.1.1, ω.2.1)) P
      (μ₁.prod stdWienerInfinitePi) := by
    have h1 : MeasurePreserving
        (fun ω : stationaryOU2DSpace ↦ ((ω.1.1, ω.1.2), (ω.2.1, ω.2.2)))
        P ((μ₁.prod μ₂).prod (stdWienerInfinitePi.prod stdWienerInfinitePi)) :=
      MeasurePreserving.id P
    have hproj : MeasurePreserving
        (fun p : (ℝ × ℝ) × ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) ↦
          (p.1.1, p.2.1))
        ((μ₁.prod μ₂).prod (stdWienerInfinitePi.prod stdWienerInfinitePi))
        (μ₁.prod stdWienerInfinitePi) := by
      refine ⟨by fun_prop, ?_⟩
      refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
      rw [Measure.map_apply (by fun_prop) (hA.prod hB)]
      have hset : (fun p : (ℝ × ℝ) × ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) ↦
          (p.1.1, p.2.1)) ⁻¹' (A ×ˢ B) = (A ×ˢ Set.univ) ×ˢ (B ×ˢ Set.univ) := by
        ext p; simp
      rw [hset, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
      simp [measure_univ]
    exact hproj.comp h1
  let Φ : stationaryOU2DSpace → ℝ × (I → ℝ) := fun ω ↦ (ω.1.1, W_fn ω.2.1)
  let Φ' : stationaryOU2DSpace → ℝ × (I → ℝ) := fun ω ↦ (ω.1.1, W_meas ω.2.1)
  have hΦ_ae : Φ =ᵐ[P] Φ' := by
    have hmp_2 : MeasurePreserving (fun ω : stationaryOU2DSpace ↦ ω.2.1) P stdWienerInfinitePi :=
      measurePreserving_snd.comp hmp_pair
    filter_upwards [hmp_2.quasiMeasurePreserving.ae hW_ae] with ω hω
    exact Prod.ext rfl hω
  have hΦ'_meas : Measurable Φ' :=
    (measurable_fst.comp measurable_fst).prodMk
      (hG_I.aemeasurable.measurable_mk.comp (measurable_fst.comp measurable_snd))
  have hmap_Φ' : P.map Φ' = μ₁.prod (stdWienerInfinitePi.map W_meas) := by
    have hcomp : Φ' = (Prod.map id W_meas) ∘ (fun ω : stationaryOU2DSpace ↦ (ω.1.1, ω.2.1)) := rfl
    rw [hcomp, ← Measure.map_map (measurable_id.prodMap hG_I.aemeasurable.measurable_mk)
      hmp_pair.measurable, hmp_pair.map_eq,
      ← Measure.map_prod_map μ₁ stdWienerInfinitePi measurable_id
        hG_I.aemeasurable.measurable_mk, Measure.map_id]
  have hgauss_prod : IsGaussian (μ₁.prod (stdWienerInfinitePi.map W_meas)) := by
    have : IsGaussian μ₁ := inferInstance
    have : IsGaussian (stdWienerInfinitePi.map W_meas) := by
      rw [← Measure.map_congr hW_ae]; exact hG_I.isGaussian_map
    infer_instance
  have hLaw_Z : HasLaw (Z ∘ Φ) ((μ₁.prod (stdWienerInfinitePi.map W_meas)).map Z) P := by
    have hZΦ' : HasLaw (Z ∘ Φ') ((μ₁.prod (stdWienerInfinitePi.map W_meas)).map Z) P := by
      refine ⟨(Z.continuous.measurable.comp hΦ'_meas).aemeasurable, ?_⟩
      rw [← Measure.map_map Z.continuous.measurable hΦ'_meas, hmap_Φ']
    refine hZΦ'.congr ?_
    filter_upwards [hΦ_ae] with ω hω; simp [hω]
  have heq_target : (fun ω ↦ I.restrict fun u ↦
      (stationaryIndependentOU2D 1 1 1 1 ω u).1) = Z ∘ Φ := by
    ext ω i
    change (stationaryIndependentOU2D 1 1 1 1 ω i.1).1 =
      Real.exp (-(i.1 : ℝ)) * ω.1.1 + W_fn ω.2.1 i
    exact hOU_eq i.1 ω
  rw [heq_target]
  exact hLaw_Z.hasGaussianLaw

theorem isRegularizedWhiteNoise_stationaryOU (g : ℝ) :
    IsRegularizedWhiteNoise (stationaryOU2DMeasure 1 1 1 1) ouBaseKernel g
      (stationaryOUWhiteNoise g) := by
  let P := stationaryOU2DMeasure 1 1 1 1
  have hprob : IsProbabilityMeasure P := inferInstance
  have hmean_eval (u : ℝ≥0) :
      ∫ ω, (stationaryIndependentOU2D 1 1 1 1 ω u).1 ∂P = 0 := by
    have h2 := hasLaw_stationaryIndependentOU2D_eval zero_lt_one zero_lt_one zero_lt_one
      zero_lt_one u
    have hlaw1 : HasLaw (fun ω ↦ (stationaryIndependentOU2D 1 1 1 1 ω u).1)
        (gaussianReal 0 (Real.toNNReal (1 / (2 * 1)))) P := by
      refine ⟨(measurable_fst.comp h2.aemeasurable.measurable_mk).aemeasurable.congr ?_, ?_⟩
      · filter_upwards [h2.aemeasurable.ae_eq_mk] with ω hω; simp [hω]
      · change Measure.map (Prod.fst ∘ fun ω ↦ (stationaryIndependentOU2D 1 1 1 1 ω) u) P = _
        rw [← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h2.aemeasurable,
          h2.map_eq, Measure.map_fst_prod, measure_univ, one_smul]
    have hint_eq := hlaw1.integral_comp continuous_id.aestronglyMeasurable
    exact hint_eq.trans integral_id_gaussianReal
  have hcov_eval (u v : ℝ≥0) :
      ∫ ω, (stationaryIndependentOU2D 1 1 1 1 ω u).1 *
        (stationaryIndependentOU2D 1 1 1 1 ω v).1 ∂P =
        (1 / 2 : ℝ) * Real.exp (-|(v : ℝ) - (u : ℝ)|) := by
    have hcov := covariance_stationaryIndependentOU2D_fst (α₁ := 1) (α₂ := 1) (v₁ := 1) (v₂ := 1)
      zero_lt_one zero_lt_one u v
    rw [covariance] at hcov
    change ∫ ω, ((stationaryIndependentOU2D 1 1 1 1 ω u).1 -
        ∫ ω', (stationaryIndependentOU2D 1 1 1 1 ω' u).1 ∂P) *
        ((stationaryIndependentOU2D 1 1 1 1 ω v).1 -
        ∫ ω', (stationaryIndependentOU2D 1 1 1 1 ω' v).1 ∂P) ∂P = _ at hcov
    rw [hmean_eval u, hmean_eval v] at hcov
    simpa [sub_zero] using hcov
  refine ⟨hprob, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ε hε
    have hG := isGaussianProcess_stationaryOU_fst
    refine ⟨fun I ↦ ?_⟩
    let J : Finset ℝ≥0 := I.image fun t ↦ (t / ε).toNNReal
    let L : (J → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun t ↦
      (g * Real.sqrt (1 / ε)) • ContinuousLinearMap.proj
        ⟨(t.1 / ε).toNNReal, Finset.mem_image_of_mem _ t.2⟩
    have hcomp : (fun ω ↦ I.restrict (stationaryOUWhiteNoise g ε · ω)) =
        L ∘ (fun ω ↦ J.restrict fun u ↦ (stationaryIndependentOU2D 1 1 1 1 ω u).1) := by
      ext ω t; simp [L, stationaryOUWhiteNoise, Finset.restrict]
    rw [hcomp]
    exact (hG.hasGaussianLaw J).map_of_measurable L L.continuous.measurable
  · intro ε hε t
    dsimp [stationaryOUWhiteNoise]
    rw [integral_const_mul, hmean_eval _, mul_zero]
  · intro ε hε ω
    dsimp [stationaryOUWhiteNoise]
    refine continuous_const.mul (continuous_fst.comp ?_)
    exact (stationaryIndependentOU2D 1 1 1 1 ω).continuous.comp
      (continuous_real_toNNReal.comp (continuous_id.div_const ε))
  · intro ε hε
    change Measurable fun p : ℝ × stationaryOU2DSpace ↦
      g * Real.sqrt (1 / ε) * (stationaryIndependentOU2D 1 1 1 1 p.2 (p.1 / ε).toNNReal).1
    have heval : Measurable fun q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 ↦ q.1 q.2 :=
      continuous_eval.measurable
    have hpair : Measurable fun p : ℝ × stationaryOU2DSpace ↦
        (stationaryIndependentOU2D 1 1 1 1 p.2, (p.1 / ε).toNNReal) :=
      ((measurable_stationaryIndependentOU2D 1 1 1 1).comp measurable_snd).prodMk
        ((continuous_real_toNNReal.comp (continuous_id.div_const ε)).measurable.comp
          measurable_fst)
    exact measurable_const.mul (measurable_fst.comp (heval.comp hpair))
  · intro ε hε
    have heq : Function.uncurry (fun u v ↦ ∫ ω, stationaryOUWhiteNoise g ε u ω *
        stationaryOUWhiteNoise g ε v ω ∂P) = fun p : ℝ × ℝ ↦
        (g ^ 2 / (2 * ε)) * Real.exp (-|((p.2 / ε).toNNReal : ℝ) - ((p.1 / ε).toNNReal : ℝ)|) := by
      ext p
      change (∫ ω, stationaryOUWhiteNoise g ε p.1 ω * stationaryOUWhiteNoise g ε p.2 ω ∂P) = _
      dsimp [stationaryOUWhiteNoise]
      simp_rw [show ∀ ω, (g * Real.sqrt (1 / ε) * (stationaryIndependentOU2D 1 1 1 1 ω
          (p.1 / ε).toNNReal).1) * (g * Real.sqrt (1 / ε) *
          (stationaryIndependentOU2D 1 1 1 1 ω (p.2 / ε).toNNReal).1) =
          (g * Real.sqrt (1 / ε)) ^ 2 * ((stationaryIndependentOU2D 1 1 1 1 ω
            (p.1 / ε).toNNReal).1 * (stationaryIndependentOU2D 1 1 1 1 ω
            (p.2 / ε).toNNReal).1) by intro ω; ring]
      rw [integral_const_mul, hcov_eval]
      have hsq : (g * Real.sqrt (1 / ε)) ^ 2 * (1 / 2 : ℝ) = g ^ 2 / (2 * ε) := by
        rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 / ε)]; field_simp
      rw [← mul_assoc, hsq]; rfl
    rw [heq]
    have hct : Continuous fun x : ℝ ↦ ((x / ε).toNNReal : ℝ) :=
      NNReal.continuous_coe.comp (continuous_real_toNNReal.comp (continuous_id.div_const ε))
    exact continuous_const.mul (Real.continuous_exp.comp
      ((continuous_abs.comp ((hct.comp continuous_snd).sub (hct.comp continuous_fst))).neg))
  · intro ε hε u v hu hv
    dsimp [stationaryOUWhiteNoise]
    simp_rw [show ∀ ω, (g * Real.sqrt (1 / ε) * (stationaryIndependentOU2D 1 1 1 1 ω
        (u / ε).toNNReal).1) * (g * Real.sqrt (1 / ε) *
        (stationaryIndependentOU2D 1 1 1 1 ω (v / ε).toNNReal).1) =
        (g * Real.sqrt (1 / ε)) ^ 2 * ((stationaryIndependentOU2D 1 1 1 1 ω
          (u / ε).toNNReal).1 * (stationaryIndependentOU2D 1 1 1 1 ω
          (v / ε).toNNReal).1) by intro ω; ring]
    rw [integral_const_mul, hcov_eval, Real.coe_toNNReal _ (div_nonneg hu hε.le),
      Real.coe_toNNReal _ (div_nonneg hv hε.le)]
    change (g * Real.sqrt (1 / ε)) ^ 2 * (1 / 2 * Real.exp (-|v / ε - u / ε|)) =
      g ^ 2 * (ε⁻¹ * ((1 / 2) * Real.exp (-|(u - v) / ε|)))
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 / ε),
      show |v / ε - u / ε| = |(u - v) / ε| by rw [abs_sub_comm, sub_div], one_div]
    ring

end RegularizedWhiteNoise

/-! ### 4. White-Noise Limit for Every Dyson Order `n` (Wick Cluster Contraction) -/

end Papers.arxiv_2202_11223
