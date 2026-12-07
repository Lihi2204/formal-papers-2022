module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaan Ul Haque, Vivek Borkar,
   "Concentration bounds for SSP Q-learning for average cost MDPs", arXiv:2206.03328 (v2),
   https://arxiv.org/abs/2206.03328. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2206_03328.IterateBounds

/-!
# Poisson Equation Decomposition for Controlled Markov Noise

Constructs the shifted fundamental matrix Poisson potential `V(w, x, i, λ)` solving
`V(w, x, i, λ) - ∑_j P_w(i, j) V(w, x, j, λ) = F(x, i, λ) - ∑_j π_w(j) F(x, j, λ)`,
establishes uniform boundedness and Lipschitz regularity in `(w, x, λ)` on bounded fast-iterate
balls `Metric.closedBall 0 R × [-g, g]`, and decomposes the weighted Markov noise residual
`∑_{m=n₀}^n χ(n, m + 1) a(m) [F(x_m, Y_m, λ_m) - ∑_i π_{x_m}(i) F(x_m, i, λ_m)]`
into a true `ℱ`-martingale difference sum plus bounded `O(a(n₀))` and `O(ε̄(n₀))` remainders.

## Main declarations

* `Papers.«arxiv-2206.03328».CoupledMarkovSA.poissonPotential`: Poisson potential
  `V(w, x, i, λ) = ∑_j shiftedFundMatrix (P w) i j • F(x, j, λ)`.
* `Papers.«arxiv-2206.03328».CoupledMarkovSA.poissonPotential_sub_sum_smul`: exact Poisson
  equation identity `V(w, x, i, λ) - ∑_j P_w(i, j) V(w, x, j, λ) =
  F(x, i, λ) - ∑_j π_w(j) F(x, j, λ)`.
* `Papers.«arxiv-2206.03328».CoupledMarkovSA.exists_poissonPotential_bounds`: uniform bound and
  Lipschitz constants of `V` on `Metric.closedBall 0 R × [-g, g]`.
* `Papers.«arxiv-2206.03328».CoupledMarkovSA.markovMDS`,
  `Papers.«arxiv-2206.03328».CoupledMarkovSA.poissonRem`: martingale difference sequence `D_m`
  and Poisson telescoping remainder.
* `Papers.«arxiv-2206.03328».CoupledMarkovSA.sum_markov_noise_eq`: exact Poisson decomposition
  of the Markov noise sum into a martingale difference sum and `poissonRem`.

## Source correspondence

* `main.tex` (`arXiv:2206.03328v2`):
  * Section 4.1 (`\label{chandak_th}`, lines 281–300): Poisson potential regularity and Markov
    noise telescoping decomposition underpinning the concentration bound for `‖x_n - z_n‖`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators MeasureTheory Topology

namespace Papers.arxiv_2206_03328

namespace CoupledMarkovSA

section PoissonPotential

variable {Ω ι S : Type*} [mΩ : MeasurableSpace Ω]
  [Fintype ι] [Nonempty ι] {v : ι → ℝ} [MeasureTheory.IsPosWeight v]
  [MeasurableSpace (WeightedSupFun ι v)] [BorelSpace (WeightedSupFun ι v)]
  [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  (sys : CoupledMarkovSA Ω ι S v)

/-- Poisson potential `V(w, x, i, λ) = ∑_j (shiftedFundMatrix (P w) i j) • F(x, j, λ)`.
Solves `(I - P_w) V(w, x, ·, λ) = F(x, ·, λ) - ∑_j π_w(j) F(x, j, λ)`. -/
noncomputable def poissonPotential (w x : WeightedSupFun ι v) (i : S) (lam : ℝ) :
    WeightedSupFun ι v :=
  ∑ j : S, shiftedFundMatrix (sys.P w) i j • sys.F x j lam

lemma poissonPotential_def (w x : WeightedSupFun ι v) (i : S) (lam : ℝ) :
    sys.poissonPotential w x i lam =
      ∑ j : S, shiftedFundMatrix (sys.P w) i j • sys.F x j lam :=
  rfl

/-- Exact coordinatewise and vector-valued Poisson equation identity:
`V(w, x, i, λ) - ∑_j P_w(i, j) • V(w, x, j, λ) = F(x, i, λ) - ∑_j π_w(j) • F(x, j, λ)`. -/
theorem poissonPotential_sub_sum_smul (w x : WeightedSupFun ι v) (i : S) (lam : ℝ) :
    sys.poissonPotential w x i lam -
        ∑ j : S, sys.P w i j • sys.poissonPotential w x j lam =
      sys.F x i lam - ∑ j : S, sys.stationary w j • sys.F x j lam := by
  ext ℓ
  have hcomp := shiftedFundMatrix_mulVec_poisson (sys.hP_uni w) (fun j ↦ sys.F x j lam ℓ) i
  have hsum_apply : ∀ (t : Finset S) (g : S → WeightedSupFun ι v),
      (∑ j ∈ t, g j) ℓ = ∑ j ∈ t, g j ℓ := by
    intro t g
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.sum_insert hat, WeightedSupFun.coe_add, Finset.sum_insert hat, ih]
  simp only [Matrix.mulVec, dotProduct] at hcomp
  rw [WeightedSupFun.coe_sub, WeightedSupFun.coe_sub, hsum_apply, hsum_apply, poissonPotential_def,
    stationary_def, hsum_apply]
  have h1 : (∑ j : S, (shiftedFundMatrix (sys.P w) i j • sys.F x j lam) ℓ) =
      ∑ j : S, shiftedFundMatrix (sys.P w) i j * sys.F x j lam ℓ :=
    Finset.sum_congr rfl fun j _ ↦ WeightedSupFun.coe_smul _ _ _
  have h2 : (∑ j : S, (sys.P w i j • sys.poissonPotential w x j lam) ℓ) =
      ∑ j : S, sys.P w i j * ∑ k : S, shiftedFundMatrix (sys.P w) j k * sys.F x k lam ℓ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [WeightedSupFun.coe_smul, poissonPotential_def, hsum_apply]
    exact congrArg (sys.P w i j * ·)
      (Finset.sum_congr rfl fun k _ ↦ WeightedSupFun.coe_smul _ _ _)
  have h3 : (∑ j : S, ((sys.hP_uni w).stationary j • sys.F x j lam) ℓ) =
      ∑ j : S, (sys.hP_uni w).stationary j * sys.F x j lam ℓ :=
    Finset.sum_congr rfl fun j _ ↦ WeightedSupFun.coe_smul _ _ _
  rw [h1, h2, h3]
  exact hcomp

/-- Uniform norm bound and Lipschitz estimates for `(w, x, λ) ↦ V(w, x, i, λ)` on any closed ball
`Metric.closedBall 0 R` for `(w, x)` and `[-g, g]` for `λ`. -/
theorem exists_poissonPotential_bounds {R : ℝ} (hR : 0 ≤ R) :
    ∃ M_V L_Vw L_Vx L_Vlam : ℝ,
      0 ≤ M_V ∧ 0 ≤ L_Vw ∧ 0 ≤ L_Vx ∧ 0 ≤ L_Vlam ∧
      (∀ w ∈ Metric.closedBall (0 : WeightedSupFun ι v) R,
        ∀ x ∈ Metric.closedBall (0 : WeightedSupFun ι v) R,
        ∀ lam ∈ Set.Icc (-sys.g) sys.g, ∀ i : S,
          ‖sys.poissonPotential w x i lam‖ ≤ M_V) ∧
      (∀ w₁ ∈ Metric.closedBall (0 : WeightedSupFun ι v) R,
        ∀ w₂ ∈ Metric.closedBall (0 : WeightedSupFun ι v) R,
        ∀ x ∈ Metric.closedBall (0 : WeightedSupFun ι v) R,
        ∀ lam ∈ Set.Icc (-sys.g) sys.g, ∀ i : S,
          ‖sys.poissonPotential w₁ x i lam - sys.poissonPotential w₂ x i lam‖ ≤
            L_Vw * ‖w₁ - w₂‖) ∧
      (∀ w ∈ Metric.closedBall (0 : WeightedSupFun ι v) R,
        ∀ x₁ ∈ Metric.closedBall (0 : WeightedSupFun ι v) R,
        ∀ x₂ ∈ Metric.closedBall (0 : WeightedSupFun ι v) R,
        ∀ lam : ℝ, ∀ i : S,
          ‖sys.poissonPotential w x₁ i lam - sys.poissonPotential w x₂ i lam‖ ≤
            L_Vx * ‖x₁ - x₂‖) ∧
      (∀ w ∈ Metric.closedBall (0 : WeightedSupFun ι v) R,
        ∀ x : WeightedSupFun ι v, ∀ lam₁ lam₂ : ℝ, ∀ i : S,
          ‖sys.poissonPotential w x i lam₁ - sys.poissonPotential w x i lam₂‖ ≤
            L_Vlam * |lam₁ - lam₂|) := by
  obtain ⟨M_inv, hM_inv, hsf_bd, hsf_lip⟩ :=
    exists_lipschitzOn_shiftedFundMatrix (E := WeightedSupFun ι v) (S := S) sys.hL₁
      (fun w _ ↦ sys.hP_uni w) sys.hP_lip (R := R)
  set M_F₀ : ℝ := ∑ j : S, ‖sys.F 0 j 0‖
  have hM_F₀ : 0 ≤ M_F₀ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set M_F : ℝ := M_F₀ + (sys.kappa * sys.L₃) * R + sys.L_lam * sys.g
  have hM_F : 0 ≤ M_F := by
    have h1 := mul_nonneg (mul_nonneg sys.kappa_pos.le sys.hL₃) hR
    have h2 := mul_nonneg sys.hL_lam sys.hg.le
    linarith
  have hF_bd : ∀ x ∈ Metric.closedBall (0 : WeightedSupFun ι v) R,
      ∀ lam ∈ Set.Icc (-sys.g) sys.g, ∀ j : S, ‖sys.F x j lam‖ ≤ M_F := by
    intro x hx lam hlam j
    have hx_norm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hlam_abs : |lam| ≤ sys.g := abs_le.mpr hlam
    have hFj0 : ‖sys.F 0 j 0‖ ≤ M_F₀ :=
      Finset.single_le_sum (f := fun s : S ↦ ‖sys.F 0 s 0‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ j)
    calc ‖sys.F x j lam‖
        = ‖(sys.F x j lam - sys.F 0 j lam) + (sys.F 0 j lam - sys.F 0 j 0) +
            sys.F 0 j 0‖ := by congr 1; abel
      _ ≤ ‖sys.F x j lam - sys.F 0 j lam‖ + ‖sys.F 0 j lam - sys.F 0 j 0‖ +
            ‖sys.F 0 j 0‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (sys.kappa * sys.L₃) * ‖x - 0‖ + sys.L_lam * |lam - 0| + M_F₀ :=
          add_le_add (add_le_add (sys.norm_F_sub_le x 0 j lam) (sys.hF_lip_lam 0 j lam 0)) hFj0
      _ ≤ (sys.kappa * sys.L₃) * R + sys.L_lam * sys.g + M_F₀ := by
          rw [sub_zero, sub_zero]
          gcongr
          · exact mul_nonneg sys.kappa_pos.le sys.hL₃
          · exact sys.hL_lam
      _ = M_F := by ring
  set nS : ℝ := (Fintype.card S : ℝ)
  have hnS : 0 ≤ nS := Nat.cast_nonneg _
  set M_V : ℝ := nS * M_inv * M_F
  set L_Vw : ℝ := nS * (M_inv ^ 2 * nS * sys.L₁) * M_F
  set L_Vx : ℝ := nS * M_inv * (sys.kappa * sys.L₃)
  set L_Vlam : ℝ := nS * M_inv * sys.L_lam
  have hMV_nn : 0 ≤ M_V := mul_nonneg (mul_nonneg hnS hM_inv) hM_F
  have hLVw_nn : 0 ≤ L_Vw :=
    mul_nonneg (mul_nonneg hnS (mul_nonneg (mul_nonneg (sq_nonneg _) hnS) sys.hL₁)) hM_F
  have hLVx_nn : 0 ≤ L_Vx :=
    mul_nonneg (mul_nonneg hnS hM_inv) (mul_nonneg sys.kappa_pos.le sys.hL₃)
  have hLVlam_nn : 0 ≤ L_Vlam := mul_nonneg (mul_nonneg hnS hM_inv) sys.hL_lam
  refine ⟨M_V, L_Vw, L_Vx, L_Vlam, hMV_nn, hLVw_nn, hLVx_nn, hLVlam_nn, ?_, ?_, ?_, ?_⟩
  · intro w hw x hx lam hlam i
    rw [poissonPotential_def]
    calc ‖∑ j : S, shiftedFundMatrix (sys.P w) i j • sys.F x j lam‖
        ≤ ∑ j : S, ‖shiftedFundMatrix (sys.P w) i j • sys.F x j lam‖ := norm_sum_le _ _
      _ = ∑ j : S, |shiftedFundMatrix (sys.P w) i j| * ‖sys.F x j lam‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ _j : S, M_inv * M_F :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul (hsf_bd w hw i j) (hF_bd x hx lam hlam j) (norm_nonneg _) hM_inv
      _ = M_V := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          dsimp only [M_V, nS]
          ring
  · intro w₁ hw₁ w₂ hw₂ x hx lam hlam i
    rw [poissonPotential_def, poissonPotential_def, ← Finset.sum_sub_distrib]
    have hL₁_nn := sys.hL₁
    calc ‖∑ j : S, (shiftedFundMatrix (sys.P w₁) i j • sys.F x j lam -
            shiftedFundMatrix (sys.P w₂) i j • sys.F x j lam)‖
        ≤ ∑ j : S, ‖shiftedFundMatrix (sys.P w₁) i j • sys.F x j lam -
            shiftedFundMatrix (sys.P w₂) i j • sys.F x j lam‖ := norm_sum_le _ _
      _ = ∑ j : S, |shiftedFundMatrix (sys.P w₁) i j - shiftedFundMatrix (sys.P w₂) i j| *
            ‖sys.F x j lam‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ _j : S, (M_inv ^ 2 * nS * sys.L₁ * ‖w₁ - w₂‖) * M_F := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul (hsf_lip w₁ hw₁ w₂ hw₂ i j) (hF_bd x hx lam hlam j)
            (norm_nonneg _) (by positivity)
      _ = L_Vw * ‖w₁ - w₂‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          dsimp only [L_Vw, nS]
          ring
  · intro w hw x₁ _ x₂ _ lam i
    rw [poissonPotential_def, poissonPotential_def, ← Finset.sum_sub_distrib]
    calc ‖∑ j : S, (shiftedFundMatrix (sys.P w) i j • sys.F x₁ j lam -
            shiftedFundMatrix (sys.P w) i j • sys.F x₂ j lam)‖
        ≤ ∑ j : S, ‖shiftedFundMatrix (sys.P w) i j • (sys.F x₁ j lam - sys.F x₂ j lam)‖ := by
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [smul_sub]
      _ = ∑ j : S, |shiftedFundMatrix (sys.P w) i j| * ‖sys.F x₁ j lam - sys.F x₂ j lam‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ _j : S, M_inv * ((sys.kappa * sys.L₃) * ‖x₁ - x₂‖) :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul (hsf_bd w hw i j) (sys.norm_F_sub_le x₁ x₂ j lam) (norm_nonneg _) hM_inv
      _ = L_Vx * ‖x₁ - x₂‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          dsimp only [L_Vx, nS]
          ring
  · intro w hw x lam₁ lam₂ i
    rw [poissonPotential_def, poissonPotential_def, ← Finset.sum_sub_distrib]
    calc ‖∑ j : S, (shiftedFundMatrix (sys.P w) i j • sys.F x j lam₁ -
            shiftedFundMatrix (sys.P w) i j • sys.F x j lam₂)‖
        ≤ ∑ j : S, ‖shiftedFundMatrix (sys.P w) i j • (sys.F x j lam₁ - sys.F x j lam₂)‖ := by
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [smul_sub]
      _ = ∑ j : S, |shiftedFundMatrix (sys.P w) i j| * ‖sys.F x j lam₁ - sys.F x j lam₂‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ _j : S, M_inv * (sys.L_lam * |lam₁ - lam₂|) :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul (hsf_bd w hw i j) (sys.hF_lip_lam x j lam₁ lam₂) (norm_nonneg _) hM_inv
      _ = L_Vlam * |lam₁ - lam₂| := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          dsimp only [L_Vlam, nS]
          ring

/-- Martingale difference increment from the Poisson decomposition (expanded around
`(x_{k-1}, Y_k, λ_{k-1})` so it is exact w.r.t. `ℱ_k`):
`D_k = V(x_{k-1}, x_{k-1}, Y_k, λ_{k-1}) - ∑_j P_{x_{k-1}}(Y_{k-1}, j) •`
`V(x_{k-1}, x_{k-1}, j, λ_{k-1})` for `k ≥ 1`, and `0` at `k = 0`. -/
noncomputable def markovMDS (k : ℕ) (ω : Ω) : WeightedSupFun ι v :=
  match k with
  | 0 => 0
  | m + 1 =>
    let x := sys.fastIter m ω
    let lam := sys.slowIter m ω
    sys.poissonPotential x x (sys.Y (m + 1) ω) lam -
      ∑ j : S, sys.P x (sys.Y m ω) j • sys.poissonPotential x x j lam

/-- Telescoping and drift remainder term associated with `markovMDS (· + 1)` over indices
`[n₀, n]`. -/
noncomputable def poissonRem (n₀ n : ℕ) (ω : Ω) : WeightedSupFun ι v :=
  ∑ m ∈ Finset.Icc n₀ n,
    (saDamping sys.a n (m + 1) * sys.a m) •
      (sys.F (sys.fastIter m ω) (sys.Y m ω) (sys.slowIter m ω) -
        ∑ j : S, sys.stationary (sys.fastIter m ω) j •
          sys.F (sys.fastIter m ω) j (sys.slowIter m ω)) -
  ∑ m ∈ Finset.Icc n₀ n,
    (saDamping sys.a n (m + 1) * sys.a m) • sys.markovMDS (m + 1) ω

/-- Exact telescoping decomposition identity:
`∑_{m=n₀}^n χ(n, m + 1) a(m) [F(x_m, Y_m, λ_m) - ∑_j π_{x_m}(j) F(x_m, j, λ_m)] =
  ∑_{m=n₀}^n χ(n, m + 1) a(m) markovMDS (m + 1) + poissonRem n₀ n`. -/
theorem sum_markov_noise_eq (n₀ n : ℕ) (ω : Ω) :
    ∑ m ∈ Finset.Icc n₀ n,
        (saDamping sys.a n (m + 1) * sys.a m) •
          (sys.F (sys.fastIter m ω) (sys.Y m ω) (sys.slowIter m ω) -
            ∑ j : S, sys.stationary (sys.fastIter m ω) j •
              sys.F (sys.fastIter m ω) j (sys.slowIter m ω)) =
      (∑ m ∈ Finset.Icc n₀ n, (saDamping sys.a n (m + 1) * sys.a m) • sys.markovMDS (m + 1) ω) +
        sys.poissonRem n₀ n ω := by
  dsimp only [poissonRem]
  abel

/-- Local total-variation Lipschitz regularity of `w ↦ stationary w` on any closed ball
`Metric.closedBall 0 R`, deduced via Cramer's rule / `shiftedFundMatrix` (`main.tex:169-170`). -/
theorem exists_stationary_lipschitzOn_closedBall (R : ℝ) :
    ∃ L₂ ≥ 0,
      ∀ w₁ ∈ Metric.closedBall (0 : WeightedSupFun ι v) R,
      ∀ w₂ ∈ Metric.closedBall (0 : WeightedSupFun ι v) R,
        ∑ j : S, |sys.stationary w₁ j - sys.stationary w₂ j| ≤ L₂ * ‖w₁ - w₂‖ := by
  obtain ⟨M_inv, hM_inv, _, hsf_lip⟩ :=
    exists_lipschitzOn_shiftedFundMatrix (E := WeightedSupFun ι v) (S := S) sys.hL₁
      (fun w _ ↦ sys.hP_uni w) sys.hP_lip (R := R)
  set nS : ℝ := (Fintype.card S : ℝ)
  have hnS : 0 ≤ nS := Nat.cast_nonneg _
  have hL₁_nn := sys.hL₁
  refine ⟨nS ^ 3 * M_inv ^ 2 * sys.L₁, by positivity, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  have hpt : ∀ j : S, |sys.stationary w₁ j - sys.stationary w₂ j| ≤
      (nS ^ 2 * M_inv ^ 2 * sys.L₁) * ‖w₁ - w₂‖ := fun j ↦ by
    rw [stationary_def, stationary_def,
      stationary_eq_sum_shiftedFundMatrix (sys.hP_uni w₁) j,
      stationary_eq_sum_shiftedFundMatrix (sys.hP_uni w₂) j,
      ← Finset.sum_sub_distrib]
    calc |∑ a : S, (shiftedFundMatrix (sys.P w₁) a j - shiftedFundMatrix (sys.P w₂) a j)|
        ≤ ∑ a : S, |shiftedFundMatrix (sys.P w₁) a j - shiftedFundMatrix (sys.P w₂) a j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : S, (M_inv ^ 2 * nS * sys.L₁) * ‖w₁ - w₂‖ :=
          Finset.sum_le_sum fun a _ ↦ hsf_lip w₁ hw₁ w₂ hw₂ a j
      _ = (nS ^ 2 * M_inv ^ 2 * sys.L₁) * ‖w₁ - w₂‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          dsimp only [nS]
          ring
  calc ∑ j : S, |sys.stationary w₁ j - sys.stationary w₂ j|
      ≤ ∑ _j : S, (nS ^ 2 * M_inv ^ 2 * sys.L₁) * ‖w₁ - w₂‖ :=
        Finset.sum_le_sum fun j _ ↦ hpt j
    _ = (nS ^ 3 * M_inv ^ 2 * sys.L₁) * ‖w₁ - w₂‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [nS]
        ring

end PoissonPotential

end CoupledMarkovSA

end Papers.arxiv_2206_03328
