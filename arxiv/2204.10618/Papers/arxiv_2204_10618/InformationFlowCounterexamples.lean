module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cassius Manuel, "An Upper Bound of the
   Information Flow From Children to Parent Node on Trees", arXiv:2204.10618 (v1),
   https://arxiv.org/abs/2204.10618. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.ReversibleBernstein
public import Papers.arxiv_2204_10618.Defs

/-!
# Counterexamples for the Section 6 Information-Flow Statement Repairs

Formalizes explicit finite-state counterexamples refuting the unadjusted `4 * ε / (1 + 2 * ε)`
and `4 * ε ^ 2 / (1 + 2 * ε)` thresholds as well as unconditional strict `<` bounds in Section 6
of `arXiv:2204.10618v1`:

* `not_poly_inequality_four_div`, `not_poly_inequality_literal`: refutes
  `(1 + S / d) ^ d ≤ 1 + (1 + ε) * S` and the literal quantified strict statement under
  `S ≤ 4 * ε / (1 + 2 * ε)` at `d = 3`, `S = 1 / 10`, `ε = 3 / 100`.
* `not_mixing_dependence_four_div`: refutes both `|D(∂) - 1| ≤ ε * ∑ c, ‖m_c‖` and
  `|D(∂) - 1| ≤ 4 * ε ^ 2 / (1 + 2 * ε)` under `∑ c, ‖m_c‖ ≤ 4 * ε / (1 + 2 * ε)` on `Fin 2`.
* `not_hadamard_and_rootByChildren_four_div`: refutes both parts `(a)` and `(b)` of the
  Hadamard-product and root-by-children contraction inequalities under `4 * ε / (1 + 2 * ε)` and
  `4 * ε ^ 2 / (1 + 2 * ε)` on `Fin 2`.
* `not_strict_at_uniform_likelihood`, `not_strict_at_uniform_likelihood_dary`: refutes strict `<`
  for all five Section 6 bounds (Lemma 6.2, Theorem 6.3(a), Theorem 6.3(b), Theorem 6.4(a), and
  Theorem 6.4(b)) at a depth-2 `2`-ary stationary-projection tree (`T.IsDaryDepth 2 2`) where
  every child memory vector vanishes (`m_c = 0`).
-/

public section

namespace Papers.arxiv_2204_10618

open scoped BigOperators Matrix
open Finset ProbabilityTheory

/-! ### 1. Two-State Lazy-Projection Channel Helpers -/

section CounterexampleHelpers

private def lazyProjChannel (π : Fin 2 → ℝ) (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ (1 - lam) * π j + if i = j then lam else 0

private lemma pi_norm_fin_two (x : Fin 2 → ℝ) : ‖x‖ = max |x 0| |x 1| := by
  refine le_antisymm ?_ (max_le (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0)
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 1))
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).mpr
    (Fin.forall_fin_two.mpr ⟨by simp [Real.norm_eq_abs], by simp [Real.norm_eq_abs]⟩)

private lemma inf'_fin_two (π : Fin 2 → ℝ) :
    univ.inf' univ_nonempty π = min (π 0) (π 1) := by
  refine le_antisymm (le_min (inf'_le π (mem_univ 0)) (inf'_le π (mem_univ 1))) ?_
  exact (le_inf'_iff univ_nonempty π).mpr fun i _ ↦ by
    fin_cases i <;> [exact min_le_left _ _; exact min_le_right _ _]

private lemma lazyProjChannel_props {π : Fin 2 → ℝ} (hπ0 : 0 < π 0) (hπ1 : 0 < π 1)
    (hπ_sum : π 0 + π 1 = 1) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    let P := lazyProjChannel π lam
    IsProbDist π ∧ (∀ i, 0 < π i) ∧ IsStochasticMatrix P ∧ P.IsIrreducible ∧ P.IsAperiodic ∧
      IsReversibleMeasure P π ∧ IsStationaryMeasure P π ∧
      (∀ v : Fin 2 → ℝ, IsNormalizedLikelihood π v →
        weightedL2Norm π (P *ᵥ v - 1) ≤ lam * weightedL2Norm π (v - 1)) := by
  intro P
  have hπ_pos : ∀ i : Fin 2, 0 < π i := Fin.forall_fin_two.mpr ⟨hπ0, hπ1⟩
  have hπ : IsProbDist π := ⟨fun i ↦ (hπ_pos i).le, by rw [Fin.sum_univ_two, hπ_sum]⟩
  have hP_pos : ∀ i j : Fin 2, 0 < P i j := by
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
    · simp only [P, lazyProjChannel, Matrix.of_apply]
      split_ifs <;> nlinarith
  have hP_stoch : IsStochasticMatrix P := by
    refine ⟨fun i j ↦ (hP_pos i j).le, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
    · simp only [P, lazyProjChannel, Fin.sum_univ_two, Matrix.of_apply]
      norm_num; nlinarith
  have hprim : P.IsPrimitive :=
    ⟨fun i j ↦ (hP_pos i j).le, 1, Nat.one_pos, fun i j ↦ by simpa only [pow_one] using hP_pos i j⟩
  obtain ⟨hIrr, hAp⟩ := (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic P).mp hprim
  have hrev : IsReversibleMeasure P π := by
    rw [isReversibleMeasure_iff]
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨rfl, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, rfl⟩⟩ <;>
    · simp only [P, lazyProjChannel, Matrix.of_apply]; norm_num; ring
  have hstat : IsStationaryMeasure P π := hrev.isStationaryMeasure hP_stoch
  refine ⟨hπ, hπ_pos, hP_stoch, hIrr, hAp, hrev, hstat, fun v hv ↦ ?_⟩
  rw [isNormalizedLikelihood_iff] at hv
  have hv_sum : v 0 * π 0 + v 1 * π 1 = 1 := by simpa [dotProduct, Fin.sum_univ_two] using hv.2
  have hmul : P *ᵥ v - 1 = lam • (v - 1) := by
    ext i
    fin_cases i <;>
    · simp only [P, lazyProjChannel, Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
      norm_num
      nlinarith
  rw [hmul, weightedL2Norm_smul, abs_of_nonneg hlam0]

end CounterexampleHelpers

/-! ### 2. Refutations of the `4 * ε / (1 + 2 * ε)` and Strict `<` Formulations -/

section Counterexamples

/-- Counterexample to the original `4 * ε / (1 + 2 * ε)` threshold in the polynomial inequality:
at `d = 3`, `S = 1 / 10`, and `ε = 3 / 100`, `S ≤ 4 * ε / (1 + 2 * ε)` holds while
`(1 + S / d) ^ d ≤ 1 + (1 + ε) * S` fails. -/
theorem not_poly_inequality_four_div :
    (1 / 10 : ℝ) ≤ 4 * (3 / 100) / (1 + 2 * (3 / 100)) ∧
      ¬ ((1 + (1 / 10 : ℝ) / 3) ^ 3 ≤ 1 + (1 + 3 / 100) * (1 / 10)) := by
  norm_num

/-- Literal refutation of the `4 * ε / (1 + 2 * ε)` polynomial inequality under `2 ≤ d`,
`0 < S < 2`, and `0 < ε`, proved directly from `not_poly_inequality_four_div`. -/
theorem not_poly_inequality_literal :
    ¬ (∀ (d : ℕ) (S ε : ℝ), 2 ≤ d → 0 < S → S < 2 → 0 < ε →
      S ≤ 4 * ε / (1 + 2 * ε) → (1 + S / d) ^ d < 1 + (1 + ε) * S) := by
  intro h
  have hlt := h 3 (1 / 10) (3 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    not_poly_inequality_four_div.1
  rw [Nat.cast_ofNat] at hlt
  exact not_poly_inequality_four_div.2 hlt.le

/-- Counterexample on `Fin 2` (`d = 3`, `π = (1/2, 1/2)`, `P = (99/100) Π + (1/100) I`,
`ε = 3 / 394`, leaf pattern `(0, 0, 0)`) showing that the original `4 * ε / (1 + 2 * ε)`
hypothesis in the dependence-factor mixing lemma fails to imply either
`|D(∂) - 1| ≤ ε * ∑ c, ‖m_c‖` or `|D(∂) - 1| ≤ 4 * ε ^ 2 / (1 + 2 * ε)`. -/
theorem not_mixing_dependence_four_div :
    ∃ (π : Fin 2 → ℝ) (P : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) (α : Fin 3 → Fin 2 → ℝ),
      let ε : ℝ := 3 / 394
      IsProbDist π ∧ (∀ i, 0 < π i) ∧
        (∀ c, IsStochasticMatrix (P c) ∧ (P c).IsIrreducible ∧ (P c).IsAperiodic ∧
          IsReversibleMeasure (P c) π ∧ IsStationaryMeasure (P c) π) ∧
        (∀ c, α c = likelihood .leaf (.leaf 0)) ∧
        (∀ c, 0 < α c ⬝ᵥ π) ∧
        (∑ c : Fin 3, ‖P c *ᵥ normLikelihood π (α c) - 1‖ ≤ 4 * ε / (1 + 2 * ε)) ∧
        ¬ (|dependenceFactor π P α - 1| ≤
          ε * ∑ c : Fin 3, ‖P c *ᵥ normLikelihood π (α c) - 1‖) ∧
        ¬ (|dependenceFactor π P α - 1| ≤ 4 * ε ^ 2 / (1 + 2 * ε)) := by
  let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let Q : Matrix (Fin 2) (Fin 2) ℝ := lazyProjChannel π (1 / 100)
  let α₀ : Fin 2 → ℝ := likelihood .leaf (.leaf 0)
  obtain ⟨hπ, hπ_pos, hQ_st, hQ_irr, hQ_ap, hQ_rev, hQ_stat, _⟩ :=
    lazyProjChannel_props (π := π) (lam := 1 / 100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hnorm : ‖Q *ᵥ normLikelihood π α₀ - 1‖ = 1 / 100 := by
    rw [pi_norm_fin_two]
    norm_num [Q, lazyProjChannel, α₀, π, likelihood_leaf, normLikelihood_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
  have hD : dependenceFactor π (fun _ : Fin 3 ↦ Q) (fun _ : Fin 3 ↦ α₀) =
      (1 / 2) * (101 / 100) ^ 3 + (1 / 2) * (99 / 100) ^ 3 := by
    norm_num [dependenceFactor_apply, Q, lazyProjChannel, α₀, π, likelihood_leaf,
      normLikelihood_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.prod_univ_three]
  refine ⟨π, fun _ ↦ Q, fun _ ↦ α₀, hπ, hπ_pos,
    fun _ ↦ ⟨hQ_st, hQ_irr, hQ_ap, hQ_rev, hQ_stat⟩, fun _ ↦ rfl, ?_, ?_, ?_, ?_⟩
  · intro _
    norm_num [α₀, π, likelihood_leaf, dotProduct, Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_three, hnorm]
  · rw [hD]
    norm_num [Fin.sum_univ_three, hnorm]
  · rw [hD]
    norm_num

/-- Counterexample on `Fin 2` (`d = 3`, `π = (1/100, 99/100)`, `P = (9899/9900) Π + (1/9900) I`,
`C_c = 1/9900`, `ε = 1/126`, leaf pattern `(0, 0, 0)`) refuting both parts `(a)` and `(b)` of the
Hadamard-product and root-by-children contraction theorems under the original `4 * ε / (1 + 2 * ε)`
and `4 * ε ^ 2 / (1 + 2 * ε)` constants. -/
theorem not_hadamard_and_rootByChildren_four_div :
    ∃ (π : Fin 2 → ℝ) (P : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) (α : Fin 3 → Fin 2 → ℝ)
      (C : Fin 3 → ℝ),
      let ε : ℝ := 1 / 126
      let ρ : Fin 2 → ℝ := fun i ↦ ∏ c : Fin 3, (P c *ᵥ α c) i
      IsProbDist π ∧ (∀ i, 0 < π i) ∧
        (∀ c, IsStochasticMatrix (P c) ∧ (P c).IsIrreducible ∧ (P c).IsAperiodic ∧
          IsReversibleMeasure (P c) π ∧ IsStationaryMeasure (P c) π) ∧
        (∀ c, α c = likelihood .leaf (.leaf 0)) ∧ (∀ c, 0 < α c ⬝ᵥ π) ∧
        (∀ c, 0 < C c) ∧
        (∀ c (v : Fin 2 → ℝ), IsNormalizedLikelihood π v →
          weightedL2Norm π (P c *ᵥ v - 1) ≤ C c * weightedL2Norm π (v - 1)) ∧
        ε < (1 + Real.sqrt 5) / 4 ∧
        (∑ c : Fin 3, ‖P c *ᵥ normLikelihood π (α c) - 1‖ ≤ 4 * ε / (1 + 2 * ε)) ∧
        (∑ c : Fin 3, C c ≤
          (univ.inf' univ_nonempty π / Real.sqrt (1 - univ.inf' univ_nonempty π)) *
            (4 * ε / (1 + 2 * ε))) ∧
        ¬ (dependenceFactor π P α * weightedL2Norm π (normLikelihood π ρ - 1) ≤
          (1 + ε) * ∑ c : Fin 3, weightedL2Norm π (P c *ᵥ normLikelihood π (α c) - 1)) ∧
        ¬ (weightedL2Norm π (normLikelihood π ρ - 1) ≤
          ((1 + ε) / (1 - 4 * ε ^ 2 / (1 + 2 * ε))) *
            ∑ c : Fin 3, weightedL2Norm π (P c *ᵥ normLikelihood π (α c) - 1)) ∧
        ¬ (dependenceFactor π P α * weightedL2Norm π (normLikelihood π ρ - 1) ≤
          (1 + ε) * ∑ c : Fin 3, C c * weightedL2Norm π (normLikelihood π (α c) - 1)) ∧
        ¬ (weightedL2Norm π (normLikelihood π ρ - 1) ≤
          ((1 + ε) / (1 - 4 * ε ^ 2 / (1 + 2 * ε))) *
            ∑ c : Fin 3, C c * weightedL2Norm π (normLikelihood π (α c) - 1)) := by
  let π : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 100 else 99 / 100
  let Q : Matrix (Fin 2) (Fin 2) ℝ := lazyProjChannel π (1 / 9900)
  let α₀ : Fin 2 → ℝ := likelihood .leaf (.leaf 0)
  obtain ⟨hπ, hπ_pos, hQ_st, hQ_irr, hQ_ap, hQ_rev, hQ_stat, hQ_con⟩ :=
    lazyProjChannel_props (π := π) (lam := 1 / 9900) (by norm_num [π]) (by norm_num [π])
      (by norm_num [π]) (by norm_num) (by norm_num)
  let P : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Q
  let α : Fin 3 → Fin 2 → ℝ := fun _ ↦ α₀
  let C : Fin 3 → ℝ := fun _ ↦ 1 / 9900
  let ε : ℝ := 1 / 126
  let ρ : Fin 2 → ℝ := fun i ↦ ∏ c : Fin 3, (P c *ᵥ α c) i
  have hα_pos : ∀ c : Fin 3, 0 < α c ⬝ᵥ π := fun _ ↦ by
    norm_num [α, α₀, π, likelihood_leaf, dotProduct, Fin.sum_univ_two]
  have hnorm_inf : ‖Q *ᵥ normLikelihood π α₀ - 1‖ = 1 / 100 := by
    rw [pi_norm_fin_two]
    norm_num [Q, lazyProjChannel, α₀, π, likelihood_leaf, normLikelihood_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
  have hnorm_α : weightedL2Norm π (normLikelihood π α₀ - 1) = Real.sqrt 99 := by
    rw [weightedL2Norm_def]
    congr 1
    norm_num [α₀, π, likelihood_leaf, normLikelihood_apply, dotProduct, Fin.sum_univ_two]
  have hnorm_m : weightedL2Norm π (Q *ᵥ normLikelihood π α₀ - 1) = (1 / 9900) * Real.sqrt 99 := by
    rw [weightedL2Norm_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 9900),
      ← Real.sqrt_mul (by norm_num)]
    congr 1
    norm_num [Q, lazyProjChannel, α₀, π, likelihood_leaf, normLikelihood_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
  set u0 : ℝ := (101 / 100 : ℝ) ^ 3
  set u1 : ℝ := (9899 / 9900 : ℝ) ^ 3
  set D : ℝ := (1 / 100) * u0 + (99 / 100) * u1
  have hD_eq : dependenceFactor π P α = D := by
    norm_num [dependenceFactor_apply, P, Q, lazyProjChannel, α, α₀, π, likelihood_leaf,
      normLikelihood_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.prod_univ_three,
      D, u0, u1]
  have hD_pos : 0 < D := by positivity
  have hnorm_ρ : weightedL2Norm π (normLikelihood π ρ - 1) =
      ((u0 - u1) / (100 * D)) * Real.sqrt 99 := by
    have hρ0 : ρ 0 = (1 / 100 : ℝ) ^ 3 * u0 := by
      norm_num [ρ, P, Q, lazyProjChannel, α, α₀, π, likelihood_leaf, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.prod_univ_three, u0]
    have hρ1 : ρ 1 = (1 / 100 : ℝ) ^ 3 * u1 := by
      norm_num [ρ, P, Q, lazyProjChannel, α, α₀, π, likelihood_leaf, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Fin.prod_univ_three, u1]
    have hρ_dot : ρ ⬝ᵥ π = (1 / 100 : ℝ) ^ 3 * D := by
      simp only [dotProduct, Fin.sum_univ_two, hρ0, hρ1, π, D]; norm_num
    have hu_diff : 0 ≤ (u0 - u1) / (100 * D) :=
      div_nonneg (by norm_num [u0, u1]) (by positivity)
    rw [weightedL2Norm_def, ← Real.sqrt_sq hu_diff, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    norm_num [Fin.sum_univ_two, normLikelihood_apply, hρ0, hρ1, hρ_dot, π, D, u0, u1]
  have hsqrt99_pos : 0 < Real.sqrt 99 := Real.sqrt_pos.mpr (by norm_num)
  have hrefute_a : ¬ (dependenceFactor π P α * weightedL2Norm π (normLikelihood π ρ - 1) ≤
      (1 + ε) * ∑ _c : Fin 3, (1 / 9900 : ℝ) * Real.sqrt 99) := by
    rw [hD_eq, hnorm_ρ]
    intro hle
    have h1 : D * (((u0 - u1) / (100 * D)) * Real.sqrt 99) =
        ((u0 - u1) / 100) * Real.sqrt 99 := by field_simp [hD_pos.ne']
    have h2 : (1 + ε) * ∑ _c : Fin 3, (1 / 9900 : ℝ) * Real.sqrt 99 =
        ((1 + ε) * (3 / 9900)) * Real.sqrt 99 := by simp; ring
    rw [h1, h2, mul_le_mul_iff_left₀ hsqrt99_pos] at hle
    norm_num [u0, u1, ε] at hle
  have hrefute_b : ¬ (weightedL2Norm π (normLikelihood π ρ - 1) ≤
      ((1 + ε) / (1 - 4 * ε ^ 2 / (1 + 2 * ε))) *
        ∑ _c : Fin 3, (1 / 9900 : ℝ) * Real.sqrt 99) := by
    rw [hnorm_ρ]
    intro hle
    have h2 : ((1 + ε) / (1 - 4 * ε ^ 2 / (1 + 2 * ε))) *
        ∑ _c : Fin 3, (1 / 9900 : ℝ) * Real.sqrt 99 =
        (((1 + ε) / (1 - 4 * ε ^ 2 / (1 + 2 * ε))) * (3 / 9900)) * Real.sqrt 99 := by
      simp; ring
    rw [h2, mul_le_mul_iff_left₀ hsqrt99_pos] at hle
    norm_num [u0, u1, D, ε] at hle
  refine ⟨π, P, α, C, hπ, hπ_pos, fun _ ↦ ⟨hQ_st, hQ_irr, hQ_ap, hQ_rev, hQ_stat⟩,
    fun _ ↦ rfl, hα_pos, fun _ ↦ by norm_num [C], fun _ ↦ hQ_con, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    linarith [show ε < 1 / 4 by norm_num [ε]]
  · norm_num [P, α, Fin.sum_univ_three, hnorm_inf, ε]
  · rw [inf'_fin_two]
    have hpmin : min (π 0) (π 1) = 1 / 100 := by norm_num [π]
    rw [hpmin, show (1 : ℝ) - 1 / 100 = 99 / 100 by norm_num, Real.sqrt_div (by norm_num),
      show Real.sqrt 100 = 10 by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hsqrt99_lt : Real.sqrt 99 < 10 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hdiv : (1 / 100 : ℝ) / (Real.sqrt 99 / 10) * (4 * ε / (1 + 2 * ε)) =
        1 / (320 * Real.sqrt 99) := by norm_num [ε]; ring
    rw [hdiv]
    simp only [C, Fin.sum_univ_three]
    rw [le_div_iff₀ (by positivity)]
    linarith
  · simpa only [P, α, hnorm_m] using hrefute_a
  · simpa only [P, α, hnorm_m] using hrefute_b
  · simpa only [C, α, hnorm_α] using hrefute_a
  · simpa only [C, α, hnorm_α] using hrefute_b

/-- Counterexample on `Fin 2` (`d = 2`, child tree `T₀ = .node 1 (fun _ ↦ stationaryProj π)
(fun _ ↦ .leaf)`, leaf pattern `(0)` on each child subtree) showing that strict `<` fails for all
five information-flow bounds (dependence-factor mixing, weighted/unweighted Hadamard-product
bounds, and weighted/unweighted root-by-children bounds) when all child memory vectors vanish
(`m c = 0`), since both sides equal `0`. -/
theorem not_strict_at_uniform_likelihood :
    ∃ (π : Fin 2 → ℝ) (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (α : Fin 2 → Fin 2 → ℝ)
      (C : Fin 2 → ℝ),
      let ε : ℝ := 1 / 4
      let T₀ : ChannelTree (Fin 2) := .node 1 (fun _ ↦ stationaryProj π) (fun _ ↦ .leaf)
      let ρ : Fin 2 → ℝ := fun i ↦ ∏ c : Fin 2, (P c *ᵥ α c) i
      IsProbDist π ∧ (∀ i, 0 < π i) ∧
        (∀ c, IsStochasticMatrix (P c) ∧ (P c).IsIrreducible ∧ (P c).IsAperiodic ∧
          IsReversibleMeasure (P c) π ∧ IsStationaryMeasure (P c) π) ∧
        T₀.AllStochastic ∧ T₀.AllStationary π ∧
        T₀.AllChannels
          (fun M ↦ M.IsIrreducible ∧ M.IsAperiodic ∧ IsReversibleMeasure M π) ∧
        (∀ c, α c = likelihood T₀ (.node fun _ ↦ .leaf 0)) ∧
        (∀ c i, 0 ≤ α c i) ∧ (∀ c, 0 < α c ⬝ᵥ π) ∧ (∀ c, 0 < C c) ∧
        (∀ c (v : Fin 2 → ℝ), IsNormalizedLikelihood π v →
          weightedL2Norm π (P c *ᵥ v - 1) ≤ C c * weightedL2Norm π (v - 1)) ∧
        ε < 1 ∧
        (∑ c : Fin 2, ‖P c *ᵥ normLikelihood π (α c) - 1‖ ≤ 2 * ε / (1 + ε)) ∧
        (∑ c : Fin 2, C c ≤
          (univ.inf' univ_nonempty π / Real.sqrt (1 - univ.inf' univ_nonempty π)) *
            (2 * ε / (1 + ε))) ∧
        ¬ (|dependenceFactor π P α - 1| <
          ε * ∑ c : Fin 2, ‖P c *ᵥ normLikelihood π (α c) - 1‖) ∧
        ¬ (dependenceFactor π P α * weightedL2Norm π (normLikelihood π ρ - 1) <
          (1 + ε) * ∑ c : Fin 2, weightedL2Norm π (P c *ᵥ normLikelihood π (α c) - 1)) ∧
        ¬ (weightedL2Norm π (normLikelihood π ρ - 1) <
          ((1 + ε) / (1 - 2 * ε ^ 2 / (1 + ε))) *
            ∑ c : Fin 2, weightedL2Norm π (P c *ᵥ normLikelihood π (α c) - 1)) ∧
        ¬ (dependenceFactor π P α * weightedL2Norm π (normLikelihood π ρ - 1) <
          (1 + ε) * ∑ c : Fin 2, C c * weightedL2Norm π (normLikelihood π (α c) - 1)) ∧
        ¬ (weightedL2Norm π (normLikelihood π ρ - 1) <
          ((1 + ε) / (1 - 2 * ε ^ 2 / (1 + ε))) *
            ∑ c : Fin 2, C c * weightedL2Norm π (normLikelihood π (α c) - 1)) := by
  let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let Q : Matrix (Fin 2) (Fin 2) ℝ := lazyProjChannel π (1 / 10)
  let T₀ : ChannelTree (Fin 2) := .node 1 (fun _ ↦ stationaryProj π) (fun _ ↦ .leaf)
  obtain ⟨hπ, hπ_pos, hQ_st, hQ_irr, hQ_ap, hQ_rev, hQ_stat, hQ_con⟩ :=
    lazyProjChannel_props (π := π) (lam := 1 / 10) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hS_eq : stationaryProj π = lazyProjChannel π 0 := by
    ext i j
    simp [stationaryProj_apply, lazyProjChannel]
  obtain ⟨_, _, hS_st, hS_irr, hS_ap, hS_rev, hS_stat, _⟩ :=
    lazyProjChannel_props (π := π) (lam := 0) (by norm_num) (by norm_num) (by norm_num)
      le_rfl (by norm_num)
  rw [← hS_eq] at hS_st hS_irr hS_ap hS_rev hS_stat
  let α₀ : Fin 2 → ℝ := likelihood T₀ (.node fun _ ↦ .leaf 0)
  have hα₀_eq : α₀ = fun _ ↦ 1 / 2 := by
    ext i
    simp only [α₀, T₀, likelihood_node, Fin.prod_univ_one, likelihood_leaf,
      stationaryProj_mulVec, Fin.sum_univ_two, π]
    norm_num
  let P : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Q
  let α : Fin 2 → Fin 2 → ℝ := fun _ ↦ α₀
  let C : Fin 2 → ℝ := fun _ ↦ 1 / 10
  have hnorm1 : normLikelihood π α₀ = 1 := by
    ext i
    norm_num [hα₀_eq, normLikelihood_apply, π, dotProduct, Fin.sum_univ_two]
  have hm0 : Q *ᵥ normLikelihood π α₀ - 1 = 0 := by
    rw [hnorm1]
    ext i
    fin_cases i <;> norm_num [Q, lazyProjChannel, π, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hD_nn : 0 ≤ dependenceFactor π P α :=
    dependenceFactor_nonneg hπ.nonneg (fun _ x y ↦ hQ_st.nonneg x y)
      (fun _ i ↦ by simp only [α, hα₀_eq]; norm_num)
      (fun _ ↦ by norm_num [α, hα₀_eq, π, dotProduct, Fin.sum_univ_two])
  refine ⟨π, P, α, C, hπ, hπ_pos, fun _ ↦ ⟨hQ_st, hQ_irr, hQ_ap, hQ_rev, hQ_stat⟩,
    ⟨fun _ ↦ hS_st, fun _ ↦ trivial⟩, ⟨fun _ ↦ hS_stat, fun _ ↦ trivial⟩,
    ⟨fun _ ↦ ⟨hS_irr, hS_ap, hS_rev⟩, fun _ ↦ trivial⟩,
    fun _ ↦ rfl, fun _ i ↦ by simp only [α, hα₀_eq]; norm_num,
    fun _ ↦ by norm_num [α, hα₀_eq, π, dotProduct, Fin.sum_univ_two],
    fun _ ↦ by norm_num [C], fun _ ↦ hQ_con, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [P, α, hm0, norm_zero, sum_const_zero]
    norm_num
  · rw [inf'_fin_two]
    have hsqrt2 : Real.sqrt (1 / 2) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h1 : (1 / 2 : ℝ) ≤ (1 / 2) / Real.sqrt (1 / 2) :=
      le_div_self (by norm_num) (Real.sqrt_pos.mpr (by norm_num)) hsqrt2
    simp only [C, π, Fin.sum_univ_two, min_self]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show (2 : ℝ) * (1 / 4) / (1 + 1 / 4) = 2 / 5 by norm_num,
      show (1 / 10 : ℝ) + 1 / 10 = 1 / 5 by norm_num]
    linarith
  · simp [P, α, hm0]
  · simp only [P, α, hm0, weightedL2Norm_zero, sum_const_zero, mul_zero, not_lt]
    exact mul_nonneg hD_nn (weightedL2Norm_nonneg _ _)
  · simp only [P, α, hm0, weightedL2Norm_zero, sum_const_zero, mul_zero, not_lt]
    exact weightedL2Norm_nonneg _ _
  · simp only [α, hnorm1, sub_self, weightedL2Norm_zero, mul_zero, sum_const_zero, not_lt]
    exact mul_nonneg hD_nn (weightedL2Norm_nonneg _ _)
  · simp only [α, hnorm1, sub_self, weightedL2Norm_zero, mul_zero, sum_const_zero, not_lt]
    exact weightedL2Norm_nonneg _ _

/-- Depth-2 `2`-ary tree extension of `not_strict_at_uniform_likelihood`: packages the full
counterexample tree `T := .node 2 P (fun _ ↦ T₀)` where
`T₀ := .node 1 (fun _ ↦ stationaryProj π) (fun _ ↦ .leaf)`, verifying `T.IsDaryDepth 2 2`,
`T.AllStochastic`, `T.AllStationary π`, `T.AllChannels`, and the root likelihood relation while
refuting strict `<` in all five information-flow bounds. -/
theorem not_strict_at_uniform_likelihood_dary :
    ∃ (π : Fin 2 → ℝ) (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (α : Fin 2 → Fin 2 → ℝ)
      (C : Fin 2 → ℝ),
      let ε : ℝ := 1 / 4
      let T₀ : ChannelTree (Fin 2) := .node 1 (fun _ ↦ stationaryProj π) (fun _ ↦ .leaf)
      let T : ChannelTree (Fin 2) := .node 2 P (fun _ ↦ T₀)
      let ρ : Fin 2 → ℝ := fun i ↦ ∏ c : Fin 2, (P c *ᵥ α c) i
      IsProbDist π ∧ (∀ i, 0 < π i) ∧
        T.IsDaryDepth 2 2 ∧ T.AllStochastic ∧ T.AllStationary π ∧
        T.AllChannels
          (fun M ↦ M.IsIrreducible ∧ M.IsAperiodic ∧ IsReversibleMeasure M π) ∧
        (∀ c, α c = likelihood T₀ (.node fun _ ↦ .leaf 0)) ∧
        likelihood T (.node fun _ ↦ .node fun _ ↦ .leaf 0) = ρ ∧
        (∀ c i, 0 ≤ α c i) ∧ (∀ c, 0 < α c ⬝ᵥ π) ∧ (∀ c, 0 < C c) ∧
        (∀ c (v : Fin 2 → ℝ), IsNormalizedLikelihood π v →
          weightedL2Norm π (P c *ᵥ v - 1) ≤ C c * weightedL2Norm π (v - 1)) ∧
        ε < 1 ∧
        (∑ c : Fin 2, ‖P c *ᵥ normLikelihood π (α c) - 1‖ ≤ 2 * ε / (1 + ε)) ∧
        (∑ c : Fin 2, C c ≤
          (univ.inf' univ_nonempty π / Real.sqrt (1 - univ.inf' univ_nonempty π)) *
            (2 * ε / (1 + ε))) ∧
        ¬ (|dependenceFactor π P α - 1| <
          ε * ∑ c : Fin 2, ‖P c *ᵥ normLikelihood π (α c) - 1‖) ∧
        ¬ (dependenceFactor π P α * weightedL2Norm π (normLikelihood π ρ - 1) <
          (1 + ε) * ∑ c : Fin 2, weightedL2Norm π (P c *ᵥ normLikelihood π (α c) - 1)) ∧
        ¬ (weightedL2Norm π (normLikelihood π ρ - 1) <
          ((1 + ε) / (1 - 2 * ε ^ 2 / (1 + ε))) *
            ∑ c : Fin 2, weightedL2Norm π (P c *ᵥ normLikelihood π (α c) - 1)) ∧
        ¬ (dependenceFactor π P α * weightedL2Norm π (normLikelihood π ρ - 1) <
          (1 + ε) * ∑ c : Fin 2, C c * weightedL2Norm π (normLikelihood π (α c) - 1)) ∧
        ¬ (weightedL2Norm π (normLikelihood π ρ - 1) <
          ((1 + ε) / (1 - 2 * ε ^ 2 / (1 + ε))) *
            ∑ c : Fin 2, C c * weightedL2Norm π (normLikelihood π (α c) - 1)) := by
  obtain ⟨π, P, α, C, hπ, hπ_pos, hP, hT₀_st, hT₀_stat, hT₀_ch, hα_eq, hα_nn, hα_pos, hC_pos,
    hC_con, hε, hsum, hC_sum, h1, h2, h3, h4, h5⟩ := not_strict_at_uniform_likelihood
  refine ⟨π, P, α, C, hπ, hπ_pos, ?_, ?_, ?_, ?_, hα_eq, ?_, hα_nn, hα_pos, hC_pos, hC_con, hε,
    hsum, hC_sum, h1, h2, h3, h4, h5⟩
  · exact ⟨by norm_num, le_rfl, fun _ ↦ ⟨le_rfl, by norm_num, fun _ ↦ trivial⟩⟩
  · exact ⟨fun c ↦ (hP c).1, fun _ ↦ hT₀_st⟩
  · exact ⟨fun c ↦ (hP c).2.2.2.2, fun _ ↦ hT₀_stat⟩
  · exact ⟨fun c ↦ ⟨(hP c).2.1, (hP c).2.2.1, (hP c).2.2.2.1⟩, fun _ ↦ hT₀_ch⟩
  · ext i
    rw [likelihood_node]
    refine prod_congr rfl fun c _ ↦ ?_
    rw [hα_eq c]

end Counterexamples

end Papers.arxiv_2204_10618
