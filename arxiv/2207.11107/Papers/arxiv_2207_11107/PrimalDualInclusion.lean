module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Buris Tongnoi, "Tseng's Algorithm with
   Extrapolation from the Past Endowed with Variable Metrics and Error Terms",
   arXiv:2207.11107 (v1), https://arxiv.org/abs/2207.11107. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11107.Defs
public import Papers.arxiv_2207_11107.TsengExtrapolation

import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Primal-Dual Solver for Composite Monotone Inclusion Problems

Formalization of Section 4 of Buris Tongnoi, *Tseng's Algorithm with Extrapolation from the Past
Endowed with Variable Metrics and Error Terms* (`arXiv:2207.11107v1`), proved under standard Lean
axioms via the Kuhn–Tucker product-space reduction to the variable-metric extrapolated Tseng
algorithm (`Papers.arxiv_2207_11107.TsengExtrapolation`).

## Main declarations

- Composite parameters: `primalDualBeta`, `primalDualStepNorm`, `primalDualMetricSupNorm`.
- Decoupled primal-dual monotone inclusion algorithm: `primalDualInclusionState`,
  `primalDualInclusionX`, `primalDualInclusionV`, `primalDualInclusionP1Prev`,
  `primalDualInclusionP2Prev`, `primalDualInclusionY1`, `primalDualInclusionY2`,
  `primalDualInclusionP1`, `primalDualInclusionP2`, `primalDualInclusionQ1`,
  `primalDualInclusionQ2`.
- Kuhn–Tucker product-space operators and reduction lemmas: `PrimalDualSpace`,
  `primalDualSpace_inner_eq`, `primalDualSpace_norm_sq_eq`, `primalDualOpA`, `primalDualOpB`,
  `primalDualMetricOp`, `isMaximalMonotone_primalDualOpA`, `isMonotoneOperator_primalDualOpB`,
  `norm_sub_primalDualOpB_le`, `inPosSelfAdjointCone_primalDualMetricOp`,
  `opNorm_primalDualMetricOp_le`, `loewnerLE_primalDualMetricOp_step`,
  `resolvent_primalDualOpA_fst`, `resolvent_primalDualOpA_snd`,
  `mem_zeroSet_primalDualOp_iff`, `nonempty_zeroSet_primalDualOp_of_mem_range`,
  `primalDualInclusion_eq_tsengEP`.
- Convergence theorems and intended-domain non-vacuity witness:
  `primalDualInclusion_convergence_of_opNorm_le`, `primalDualInclusion_convergence`,
  `primalDualInclusion_errorFree_convergence_of_opNorm_le`,
  `primalDualInclusion_errorFree_convergence`, `primalDualInclusion_noncocoercive_witness`.

## Source correspondence

Anchored to `arXiv_Upload_var_metric_Tseng.tex` (lines 864–991):
- Section 4, Corollary 12 (lines 868–917):
  `primalDualBeta`, `primalDualStepNorm`, `primalDualMetricSupNorm`,
  `primalDualInclusion_convergence_of_opNorm_le`, `primalDualInclusion_convergence`, and
  error-free specializations `primalDualInclusion_errorFree_convergence_of_opNorm_le`,
  `primalDualInclusion_errorFree_convergence`.
- Section 4, decoupled primal-dual scheme (Eq. (67), lines 880–906):
  `primalDualInclusionState`, `primalDualInclusionX`, `primalDualInclusionV`,
  `primalDualInclusionP1Prev`, `primalDualInclusionP2Prev`, `primalDualInclusionY1`,
  `primalDualInclusionY2`, `primalDualInclusionP1`, `primalDualInclusionP2`,
  `primalDualInclusionQ1`, `primalDualInclusionQ2`.
- Section 4, Kuhn–Tucker product-space proof (Eqs. (68)–(75), lines 921–991):
  `PrimalDualSpace`, `primalDualSpace_inner_eq`, `primalDualSpace_norm_sq_eq`, `primalDualOpA`,
  `primalDualOpB`, `primalDualMetricOp`, `isMaximalMonotone_primalDualOpA`,
  `isMonotoneOperator_primalDualOpB`, `norm_sub_primalDualOpB_le`,
  `inPosSelfAdjointCone_primalDualMetricOp`, `opNorm_primalDualMetricOp_le`,
  `loewnerLE_primalDualMetricOp_step`, `resolvent_primalDualOpA_fst`,
  `resolvent_primalDualOpA_snd`, `mem_zeroSet_primalDualOp_iff`,
  `nonempty_zeroSet_primalDualOp_of_mem_range`, `primalDualInclusion_eq_tsengEP`.

## Formalization Notes

- Error-free specializations `primalDualInclusion_errorFree_convergence*` inherit the uniform
  strict ceiling $\gamma_n \le \lambda < (2\mu\beta)^{-1}$ (`README.md#formalization-notes` §3).
-/

public section

namespace Papers.arxiv_2207_11107

open ContinuousLinearMap Filter MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal

/-! ### Composite Lipschitz Constant and Variable-Metric Norm Bounds -/

section Parameters

private lemma fold_max_ge_init {ι : Type*} {s : Finset ι} (b : ℝ) (f : ι → ℝ) :
    b ≤ s.fold max b f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.fold_insert ha]; exact ih.trans (le_max_right _ _)

private lemma fold_max_ge_mem {ι : Type*} {s : Finset ι} (b : ℝ) (f : ι → ℝ) {i : ι}
    (hi : i ∈ s) : f i ≤ s.fold max b f := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hi (Finset.notMem_empty i)
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hi with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

private lemma fold_max_le {ι : Type*} {s : Finset ι} {b c : ℝ} {f : ι → ℝ}
    (hb : b ≤ c) (hf : ∀ i ∈ s, f i ≤ c) : s.fold max b f ≤ c := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hb
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma fold_max_le_add_sum {ι : Type*} {s : Finset ι} {b : ℝ} {f : ι → ℝ}
    (hb : 0 ≤ b) (hf : ∀ i ∈ s, 0 ≤ f i) : s.fold max b f ≤ b + ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact max_le (by linarith) (by linarith)

variable {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
  {ι : Type*} [Fintype ι] {G : ι → Type*}
  [∀ i, SeminormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]

/-- Composite Lipschitz constant $\beta = v_0 + \sqrt{\sum_i \|L_i\|^2}$ for the skew-symmetric
Kuhn–Tucker monotone operator on $H \oplus \bigoplus_i G_i$. -/
noncomputable def primalDualBeta (v₀ : ℝ) (L : ∀ i, H →L[ℝ] G i) : ℝ :=
  v₀ + Real.sqrt (∑ i, ‖L i‖ ^ 2)
/-- Definitional unfolding of `primalDualBeta`. -/
theorem primalDualBeta_def (v₀ : ℝ) (L : ∀ i, H →L[ℝ] G i) :
    primalDualBeta v₀ L = v₀ + Real.sqrt (∑ i, ‖L i‖ ^ 2) := by rfl
/-- Positivity of `primalDualBeta v₀ L` whenever $0 < v_0$. -/
theorem primalDualBeta_pos {v₀ : ℝ} (hv₀ : 0 < v₀) (L : ∀ i, H →L[ℝ] G i) :
    0 < primalDualBeta v₀ L := by
  rw [primalDualBeta_def]; linarith [Real.sqrt_nonneg (∑ i, ‖L i‖ ^ 2)]

/-- Single-step maximum operator norm $\max\{\|U\|, \|U_1\|, \dots, \|U_m\|\}$ across primal and
dual variable-metric operators. -/
noncomputable def primalDualStepNorm (U : H →L[ℝ] H) (U_dual : ∀ i, G i →L[ℝ] G i) : ℝ :=
  Finset.univ.fold max ‖U‖ (fun i ↦ ‖U_dual i‖)
/-- Definitional unfolding of `primalDualStepNorm`. -/
theorem primalDualStepNorm_def (U : H →L[ℝ] H) (U_dual : ∀ i, G i →L[ℝ] G i) :
    primalDualStepNorm U U_dual = Finset.univ.fold max ‖U‖ (fun i ↦ ‖U_dual i‖) := by rfl

/-- Uniform supremum $\mu = \sup_{n \in \mathbb{N}} \max\{\|U_n\|, \|U_{1,n}\|, \dots,
\|U_{m,n}\|\}$ of primal and dual variable-metric operator norms. -/
noncomputable def primalDualMetricSupNorm (U : ℕ → H →L[ℝ] H)
    (U_dual : ∀ i, ℕ → G i →L[ℝ] G i) : ℝ :=
  ⨆ n, primalDualStepNorm (U n) (fun i ↦ U_dual i n)
/-- Definitional unfolding of `primalDualMetricSupNorm`. -/
theorem primalDualMetricSupNorm_def (U : ℕ → H →L[ℝ] H) (U_dual : ∀ i, ℕ → G i →L[ℝ] G i) :
    primalDualMetricSupNorm U U_dual = ⨆ n, primalDualStepNorm (U n) (fun i ↦ U_dual i n) := by
  rfl
/-- Lower bound $\|U\| \le \mathrm{primalDualStepNorm}(U, U_{\mathrm{dual}})$. -/
theorem norm_le_primalDualStepNorm (U : H →L[ℝ] H) (U_dual : ∀ i, G i →L[ℝ] G i) :
    ‖U‖ ≤ primalDualStepNorm U U_dual := by
  rw [primalDualStepNorm_def]; exact fold_max_ge_init ‖U‖ (fun i ↦ ‖U_dual i‖)
/-- Lower bound $\|U_{\mathrm{dual}, i}\| \le \mathrm{primalDualStepNorm}(U, U_{\mathrm{dual}})$
for each dual block $i$. -/
theorem norm_dual_le_primalDualStepNorm (U : H →L[ℝ] H) (U_dual : ∀ i, G i →L[ℝ] G i) (i : ι) :
    ‖U_dual i‖ ≤ primalDualStepNorm U U_dual := by
  rw [primalDualStepNorm_def]; exact fold_max_ge_mem ‖U‖ (fun j ↦ ‖U_dual j‖) (Finset.mem_univ i)
/-- Upper bound $\mathrm{primalDualStepNorm}(U, U_{\mathrm{dual}}) \le c$ from componentwise
operator-norm bounds. -/
theorem primalDualStepNorm_le {U : H →L[ℝ] H} {U_dual : ∀ i, G i →L[ℝ] G i} {c : ℝ}
    (hU : ‖U‖ ≤ c) (hUd : ∀ i, ‖U_dual i‖ ≤ c) : primalDualStepNorm U U_dual ≤ c := by
  rw [primalDualStepNorm_def]; exact fold_max_le hU fun i _ ↦ hUd i

end Parameters

/-! ### Decoupled Primal-Dual Monotone Inclusion Algorithm -/

section DecoupledAlgorithm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι] {G : ι → Type*}
  [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℝ (G i)] [∀ i, CompleteSpace (G i)]
  (z : H) (A : H → Set H) (B : ∀ i, G i → Set (G i)) (L : ∀ i, H →L[ℝ] G i)
  (r : ∀ i, G i) (C : H → H) (U : ℕ → H →L[ℝ] H) (U_dual : ∀ i, ℕ → G i →L[ℝ] G i)
  (γ : ℕ → ℝ) (a1 b1 c1 : ℕ → H) (a2 b2 c2 : ∀ i, ℕ → G i)
  (x₀ : H) (v₀ : PiLp 2 G) (p1_init : H) (p2_init : PiLp 2 G)

/-- Coupled state $((x_n, v_n), (p_{1,n-1}, p_{2,n-1}))$ of the decoupled variable-metric
primal-dual monotone inclusion algorithm, initialized at
$((x_0, v_0), (p_{1,\mathrm{init}}, p_{2,\mathrm{init}}))$. -/
noncomputable def primalDualInclusionState : ℕ → (H × PiLp 2 G) × (H × PiLp 2 G)
  | 0 => ((x₀, v₀), (p1_init, p2_init))
  | n + 1 =>
    let st := primalDualInclusionState n
    let y1 := st.1.1 - γ n • U n (C st.2.1 + (∑ i, (L i).adjoint (st.2.2 i)) + a1 n)
    let y2 : PiLp 2 G := WithLp.toLp 2 fun i ↦ st.1.2 i + γ n • U_dual i n (L i st.2.1 + a2 i n)
    let p2 : PiLp 2 G := WithLp.toLp 2 fun i ↦
      resolvent (fun w ↦ (γ n • U_dual i n) '' opInv (B i) w) 1
        (y2 i - γ n • U_dual i n (r i)) + b2 i n
    let p1 := resolvent (fun w ↦ (γ n • U n) '' A w) 1 (y1 + γ n • U n z) + b1 n
    let q2 : PiLp 2 G := WithLp.toLp 2 fun i ↦ p2 i + γ n • U_dual i n (L i p1 + c2 i n)
    let vnext : PiLp 2 G := WithLp.toLp 2 fun i ↦ st.1.2 i - y2 i + q2 i
    let q1 := p1 - γ n • U n (C p1 + (∑ i, (L i).adjoint (p2 i)) + c1 n)
    ((st.1.1 - y1 + q1, vnext), (p1, p2))

/-- Definitional unfolding of `primalDualInclusionState`. -/
theorem primalDualInclusionState_def :
    ∀ n : ℕ, primalDualInclusionState z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
        x₀ v₀ p1_init p2_init n =
      match n with
      | 0 => ((x₀, v₀), (p1_init, p2_init))
      | m + 1 =>
        let st := primalDualInclusionState z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
          x₀ v₀ p1_init p2_init m
        let y1 := st.1.1 - γ m • U m (C st.2.1 + (∑ i, (L i).adjoint (st.2.2 i)) + a1 m)
        let y2 : PiLp 2 G := WithLp.toLp 2 fun i ↦
          st.1.2 i + γ m • U_dual i m (L i st.2.1 + a2 i m)
        let p2 : PiLp 2 G := WithLp.toLp 2 fun i ↦
          resolvent (fun w ↦ (γ m • U_dual i m) '' opInv (B i) w) 1
            (y2 i - γ m • U_dual i m (r i)) + b2 i m
        let p1 := resolvent (fun w ↦ (γ m • U m) '' A w) 1 (y1 + γ m • U m z) + b1 m
        let q2 : PiLp 2 G := WithLp.toLp 2 fun i ↦ p2 i + γ m • U_dual i m (L i p1 + c2 i m)
        let vnext : PiLp 2 G := WithLp.toLp 2 fun i ↦ st.1.2 i - y2 i + q2 i
        let q1 := p1 - γ m • U m (C p1 + (∑ i, (L i).adjoint (p2 i)) + c1 m)
        ((st.1.1 - y1 + q1, vnext), (p1, p2))
  | 0 => by rfl
  | _ + 1 => by rfl

/-- Initial state `primalDualInclusionState ... 0 = ((x₀, v₀), (p1_init, p2_init))`. -/
@[simp, grind =] theorem primalDualInclusionState_zero :
    primalDualInclusionState z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
      x₀ v₀ p1_init p2_init 0 = ((x₀, v₀), (p1_init, p2_init)) := by rfl

/-- Primal iterate sequence $(x_n)$ of the decoupled primal-dual monotone inclusion solver. -/
noncomputable def primalDualInclusionX (n : ℕ) : H :=
  (primalDualInclusionState z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n).1.1
/-- Definitional unfolding of `primalDualInclusionX`. -/
theorem primalDualInclusionX_def :
    primalDualInclusionX z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init =
      fun n ↦ (primalDualInclusionState z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
        x₀ v₀ p1_init p2_init n).1.1 := by rfl

/-- Dual iterate sequence $(v_n)$ in `PiLp 2 G` of the decoupled primal-dual solver. -/
noncomputable def primalDualInclusionV (n : ℕ) : PiLp 2 G :=
  (primalDualInclusionState z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n).1.2
/-- Definitional unfolding of `primalDualInclusionV`. -/
theorem primalDualInclusionV_def :
    primalDualInclusionV z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init =
      fun n ↦ (primalDualInclusionState z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
        x₀ v₀ p1_init p2_init n).1.2 := by rfl

/-- Lagged primal resolvent iterate $p_{1,n-1}$ of the decoupled primal-dual solver. -/
noncomputable def primalDualInclusionP1Prev (n : ℕ) : H :=
  (primalDualInclusionState z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n).2.1
/-- Definitional unfolding of `primalDualInclusionP1Prev`. -/
theorem primalDualInclusionP1Prev_def :
    primalDualInclusionP1Prev z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init =
      fun n ↦ (primalDualInclusionState z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
        x₀ v₀ p1_init p2_init n).2.1 := by rfl

/-- Lagged dual resolvent iterate $p_{2,n-1}$ in `PiLp 2 G` of the decoupled primal-dual solver. -/
noncomputable def primalDualInclusionP2Prev (n : ℕ) : PiLp 2 G :=
  (primalDualInclusionState z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n).2.2
/-- Definitional unfolding of `primalDualInclusionP2Prev`. -/
theorem primalDualInclusionP2Prev_def :
    primalDualInclusionP2Prev z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init =
      fun n ↦ (primalDualInclusionState z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
        x₀ v₀ p1_init p2_init n).2.2 := by rfl

/-- Primal forward iterate
$y_{1,n} = x_n - \gamma_n U_n(C p_{1,n-1} + \sum_i L_i^* p_{2,i,n-1} + a_{1,n})$. -/
noncomputable def primalDualInclusionY1 (n : ℕ) : H :=
  primalDualInclusionX z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n -
    γ n • U n (C (primalDualInclusionP1Prev z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
        x₀ v₀ p1_init p2_init n) +
      (∑ i, (L i).adjoint (primalDualInclusionP2Prev z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
        x₀ v₀ p1_init p2_init n i)) + a1 n)
/-- Definitional unfolding of `primalDualInclusionY1`. -/
theorem primalDualInclusionY1_def :
    primalDualInclusionY1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init =
      fun n ↦ primalDualInclusionX z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
          x₀ v₀ p1_init p2_init n -
        γ n • U n (C (primalDualInclusionP1Prev z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
            x₀ v₀ p1_init p2_init n) +
          (∑ i, (L i).adjoint (primalDualInclusionP2Prev z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
            x₀ v₀ p1_init p2_init n i)) + a1 n) := by rfl
/-- Pointwise evaluation of `primalDualInclusionY1`. -/
@[simp, grind =] theorem primalDualInclusionY1_apply (n : ℕ) :
    primalDualInclusionY1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n =
      primalDualInclusionX z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n -
        γ n • U n (C (primalDualInclusionP1Prev z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
            x₀ v₀ p1_init p2_init n) +
          (∑ i, (L i).adjoint (primalDualInclusionP2Prev z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
            x₀ v₀ p1_init p2_init n i)) + a1 n) := by rfl

/-- Dual forward iterate $y_{2,i,n} = v_{i,n} + \gamma_n U_{i,n}(L_i p_{1,n-1} + a_{2,i,n})$. -/
noncomputable def primalDualInclusionY2 (n : ℕ) : PiLp 2 G :=
  WithLp.toLp 2 fun i ↦
    primalDualInclusionV z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i +
      γ n • U_dual i n (L i (primalDualInclusionP1Prev z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
        x₀ v₀ p1_init p2_init n) + a2 i n)
/-- Definitional unfolding of `primalDualInclusionY2`. -/
theorem primalDualInclusionY2_def :
    primalDualInclusionY2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init =
      fun n ↦ WithLp.toLp 2 fun i ↦
        primalDualInclusionV z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i +
          γ n • U_dual i n (L i (primalDualInclusionP1Prev z A B L r C U U_dual γ a1 b1 c1
            a2 b2 c2 x₀ v₀ p1_init p2_init n) + a2 i n) := by rfl
/-- Coordinatewise evaluation of `primalDualInclusionY2`. -/
@[simp, grind =] theorem primalDualInclusionY2_apply (n : ℕ) (i : ι) :
    primalDualInclusionY2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i =
      primalDualInclusionV z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i +
        γ n • U_dual i n (L i (primalDualInclusionP1Prev z A B L r C U U_dual γ a1 b1 c1
          a2 b2 c2 x₀ v₀ p1_init p2_init n) + a2 i n) := by rfl

/-- Dual inexact resolvent iterate
$p_{2,i,n} = J_{\gamma_n U_{i,n} B_i^{-1}}(y_{2,i,n} - \gamma_n U_{i,n} r_i) + b_{2,i,n}$. -/
noncomputable def primalDualInclusionP2 (n : ℕ) : PiLp 2 G :=
  WithLp.toLp 2 fun i ↦
    resolvent (fun w ↦ (γ n • U_dual i n) '' opInv (B i) w) 1
      (primalDualInclusionY2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i -
        γ n • U_dual i n (r i)) + b2 i n
/-- Definitional unfolding of `primalDualInclusionP2`. -/
theorem primalDualInclusionP2_def :
    primalDualInclusionP2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init =
      fun n ↦ WithLp.toLp 2 fun i ↦
        resolvent (fun w ↦ (γ n • U_dual i n) '' opInv (B i) w) 1
          (primalDualInclusionY2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
              x₀ v₀ p1_init p2_init n i -
            γ n • U_dual i n (r i)) + b2 i n := by rfl
/-- Coordinatewise evaluation of `primalDualInclusionP2`. -/
@[simp, grind =] theorem primalDualInclusionP2_apply (n : ℕ) (i : ι) :
    primalDualInclusionP2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i =
      resolvent (fun w ↦ (γ n • U_dual i n) '' opInv (B i) w) 1
        (primalDualInclusionY2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
            x₀ v₀ p1_init p2_init n i -
          γ n • U_dual i n (r i)) + b2 i n := by rfl

/-- Primal inexact resolvent iterate
$p_{1,n} = J_{\gamma_n U_n A}(y_{1,n} + \gamma_n U_n z) + b_{1,n}$. -/
noncomputable def primalDualInclusionP1 (n : ℕ) : H :=
  resolvent (fun w ↦ (γ n • U n) '' A w) 1
    (primalDualInclusionY1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n +
      γ n • U n z) + b1 n
/-- Definitional unfolding of `primalDualInclusionP1`. -/
theorem primalDualInclusionP1_def :
    primalDualInclusionP1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init =
      fun n ↦ resolvent (fun w ↦ (γ n • U n) '' A w) 1
        (primalDualInclusionY1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n +
          γ n • U n z) + b1 n := by rfl
/-- Pointwise evaluation of `primalDualInclusionP1`. -/
@[simp, grind =] theorem primalDualInclusionP1_apply (n : ℕ) :
    primalDualInclusionP1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n =
      resolvent (fun w ↦ (γ n • U n) '' A w) 1
        (primalDualInclusionY1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n +
          γ n • U n z) + b1 n := by rfl

/-- Second dual forward iterate $q_{2,i,n} = p_{2,i,n} + \gamma_n U_{i,n}(L_i p_{1,n} + c_{2,i,n})$.
-/
noncomputable def primalDualInclusionQ2 (n : ℕ) : PiLp 2 G :=
  WithLp.toLp 2 fun i ↦
    primalDualInclusionP2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i +
      γ n • U_dual i n (L i (primalDualInclusionP1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
        x₀ v₀ p1_init p2_init n) + c2 i n)
/-- Definitional unfolding of `primalDualInclusionQ2`. -/
theorem primalDualInclusionQ2_def :
    primalDualInclusionQ2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init =
      fun n ↦ WithLp.toLp 2 fun i ↦
        primalDualInclusionP2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i +
          γ n • U_dual i n (L i (primalDualInclusionP1 z A B L r C U U_dual γ a1 b1 c1
            a2 b2 c2 x₀ v₀ p1_init p2_init n) + c2 i n) := by rfl
/-- Coordinatewise evaluation of `primalDualInclusionQ2`. -/
@[simp, grind =] theorem primalDualInclusionQ2_apply (n : ℕ) (i : ι) :
    primalDualInclusionQ2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i =
      primalDualInclusionP2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i +
        γ n • U_dual i n (L i (primalDualInclusionP1 z A B L r C U U_dual γ a1 b1 c1
          a2 b2 c2 x₀ v₀ p1_init p2_init n) + c2 i n) := by rfl

/-- Second primal forward iterate
$q_{1,n} = p_{1,n} - \gamma_n U_n(C p_{1,n} + \sum_i L_i^* p_{2,i,n} + c_{1,n})$. -/
noncomputable def primalDualInclusionQ1 (n : ℕ) : H :=
  primalDualInclusionP1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n -
    γ n • U n (C (primalDualInclusionP1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
        x₀ v₀ p1_init p2_init n) +
      (∑ i, (L i).adjoint (primalDualInclusionP2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
        x₀ v₀ p1_init p2_init n i)) + c1 n)
/-- Definitional unfolding of `primalDualInclusionQ1`. -/
theorem primalDualInclusionQ1_def :
    primalDualInclusionQ1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init =
      fun n ↦ primalDualInclusionP1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
          x₀ v₀ p1_init p2_init n -
        γ n • U n (C (primalDualInclusionP1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
            x₀ v₀ p1_init p2_init n) +
          (∑ i, (L i).adjoint (primalDualInclusionP2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
            x₀ v₀ p1_init p2_init n i)) + c1 n) := by rfl
/-- Pointwise evaluation of `primalDualInclusionQ1`. -/
@[simp, grind =] theorem primalDualInclusionQ1_apply (n : ℕ) :
    primalDualInclusionQ1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n =
      primalDualInclusionP1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n -
        γ n • U n (C (primalDualInclusionP1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
            x₀ v₀ p1_init p2_init n) +
          (∑ i, (L i).adjoint (primalDualInclusionP2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
            x₀ v₀ p1_init p2_init n i)) + c1 n) := by rfl

/-- Initial value `primalDualInclusionX ... 0 = x₀`. -/
@[simp, grind =] theorem primalDualInclusionX_zero :
    primalDualInclusionX z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init 0 =
      x₀ := by rfl
/-- Initial value `primalDualInclusionV ... 0 = v₀`. -/
@[simp, grind =] theorem primalDualInclusionV_zero :
    primalDualInclusionV z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init 0 =
      v₀ := by rfl
/-- Initial value `primalDualInclusionP1Prev ... 0 = p1_init`. -/
@[simp, grind =] theorem primalDualInclusionP1Prev_zero :
    primalDualInclusionP1Prev z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init 0 =
      p1_init := by rfl
/-- Initial value `primalDualInclusionP2Prev ... 0 = p2_init`. -/
@[simp, grind =] theorem primalDualInclusionP2Prev_zero :
    primalDualInclusionP2Prev z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init 0 =
      p2_init := by rfl
/-- Lagged primal shift $p_{1,(n+1)-1} = p_{1,n}$. -/
@[simp, grind =] theorem primalDualInclusionP1Prev_succ (n : ℕ) :
    primalDualInclusionP1Prev z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
        x₀ v₀ p1_init p2_init (n + 1) =
      primalDualInclusionP1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
        x₀ v₀ p1_init p2_init n := by rfl
/-- Lagged dual shift $p_{2,(n+1)-1} = p_{2,n}$. -/
@[simp, grind =] theorem primalDualInclusionP2Prev_succ (n : ℕ) :
    primalDualInclusionP2Prev z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
        x₀ v₀ p1_init p2_init (n + 1) =
      primalDualInclusionP2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
        x₀ v₀ p1_init p2_init n := by rfl
/-- Primal update recurrence $x_{n+1} = x_n - y_{1,n} + q_{1,n}$. -/
@[simp, grind =] theorem primalDualInclusionX_succ (n : ℕ) :
    primalDualInclusionX z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init (n + 1) =
      primalDualInclusionX z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n -
        primalDualInclusionY1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n +
        primalDualInclusionQ1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
          x₀ v₀ p1_init p2_init n := by rfl
/-- Coordinatewise dual update recurrence $v_{i,n+1} = v_{i,n} - y_{2,i,n} + q_{2,i,n}$. -/
@[simp, grind =] theorem primalDualInclusionV_succ (n : ℕ) (i : ι) :
    primalDualInclusionV z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
        x₀ v₀ p1_init p2_init (n + 1) i =
      primalDualInclusionV z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i -
        primalDualInclusionY2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init n i +
        primalDualInclusionQ2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
          x₀ v₀ p1_init p2_init n i := by rfl

end DecoupledAlgorithm

/-! ### Kuhn–Tucker Product-Space Constructions and Reduction Lemmas -/

section ProductSpaceReduction

/-- Product Hilbert space $\mathbf{\mathcal{H}} = H \oplus \bigoplus_i G_i$ equipped with the
$L^2$-product inner product. -/
abbrev PrimalDualSpace (H : Type*) {ι : Type*} (G : ι → Type*) : Type _ :=
  WithLp 2 (H × PiLp 2 G)

section BasicNorm
variable {H : Type*} [NormedAddCommGroup H]
  {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]

/-- Squared product norm formula on `PrimalDualSpace H G`:
$\|(x, v)\|^2 = \|x\|^2 + \sum_i \|v_i\|^2$. -/
theorem primalDualSpace_norm_sq_eq (xw : PrimalDualSpace H G) :
    ‖xw‖ ^ 2 = ‖xw.ofLp.1‖ ^ 2 + ∑ i, ‖xw.ofLp.2 i‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; rfl

end BasicNorm

section BasicGeometry
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : Type*} [Fintype ι] {G : ι → Type*}
  [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℝ (G i)]

/-- Product inner product formula on `PrimalDualSpace H G`:
$\langle (x, v), (y, w) \rangle = \langle x, y \rangle + \sum_i \langle v_i, w_i \rangle$. -/
theorem primalDualSpace_inner_eq (xw yv : PrimalDualSpace H G) :
    ⟪xw, yv⟫_ℝ = ⟪xw.ofLp.1, yv.ofLp.1⟫_ℝ + ∑ i, ⟪xw.ofLp.2 i, yv.ofLp.2 i⟫_ℝ := by
  rw [WithLp.prod_inner_apply, PiLp.inner_apply]

/-- Block-diagonal product metric operator $\mathbf{U}(x, v) = (U x, (U_i v_i)_i)$ on
`PrimalDualSpace H G`. -/
noncomputable def primalDualMetricOp (U : H →L[ℝ] H) (U_dual : ∀ i, G i →L[ℝ] G i) :
    PrimalDualSpace H G →L[ℝ] PrimalDualSpace H G :=
  prodMetricOp U (piMetricOp U_dual)
/-- Definitional unfolding of `primalDualMetricOp`. -/
theorem primalDualMetricOp_def (U : H →L[ℝ] H) (U_dual : ∀ i, G i →L[ℝ] G i) :
    primalDualMetricOp U U_dual = prodMetricOp U (piMetricOp U_dual) := by rfl
/-- Primal coordinate of `primalDualMetricOp`. -/
@[simp, grind =] theorem primalDualMetricOp_fst (U : H →L[ℝ] H) (U_dual : ∀ i, G i →L[ℝ] G i)
    (xw : PrimalDualSpace H G) : (primalDualMetricOp U U_dual xw).fst = U xw.ofLp.1 := by rfl
/-- Dual coordinate of `primalDualMetricOp`. -/
@[simp, grind =] theorem primalDualMetricOp_snd (U : H →L[ℝ] H) (U_dual : ∀ i, G i →L[ℝ] G i)
    (xw : PrimalDualSpace H G) (i : ι) :
    (primalDualMetricOp U U_dual xw).snd i = U_dual i (xw.ofLp.2 i) := by rfl

/-- Operator norm bound $\|\mathbf{U}\| \le \mu$ from componentwise bounds $\|U\| \le \mu$ and
$\|U_i\| \le \mu$. -/
theorem opNorm_primalDualMetricOp_le {U : H →L[ℝ] H} {U_dual : ∀ i, G i →L[ℝ] G i} {μ : ℝ}
    (hμ : 0 ≤ μ) (hU : ‖U‖ ≤ μ) (hUd : ∀ i, ‖U_dual i‖ ≤ μ) :
    ‖primalDualMetricOp U U_dual‖ ≤ μ := by
  refine ContinuousLinearMap.opNorm_le_bound _ hμ fun xw ↦ ?_
  have hsq : ‖primalDualMetricOp U U_dual xw‖ ^ 2 ≤ (μ * ‖xw‖) ^ 2 := by
    rw [mul_pow, primalDualSpace_norm_sq_eq, primalDualSpace_norm_sq_eq, mul_add, Finset.mul_sum]
    refine add_le_add ?_ (Finset.sum_le_sum fun i _ ↦ ?_)
    · rw [WithLp.ofLp_fst, primalDualMetricOp_fst, ← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
        ((ContinuousLinearMap.le_opNorm U xw.ofLp.1).trans
          (mul_le_mul_of_nonneg_right hU (norm_nonneg _)))
    · rw [WithLp.ofLp_snd, primalDualMetricOp_snd, ← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
        ((ContinuousLinearMap.le_opNorm (U_dual i) (xw.ofLp.2 i)).trans
          (mul_le_mul_of_nonneg_right (hUd i) (norm_nonneg _)))
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

end BasicGeometry

section ProductOpA
variable {H : Type*} [AddCommGroup H] {ι : Type*} {G : ι → Type*} [∀ i, AddCommGroup (G i)]

/-- Product-space maximally monotone operator
$\mathbf{A}(x, v) = (-z + A x) \times \prod_i (r_i + B_i^{-1} v_i)$ on `PrimalDualSpace H G`. -/
def primalDualOpA (z : H) (A : H → Set H) (B : ∀ i, G i → Set (G i)) (r : ∀ i, G i)
    (xw : PrimalDualSpace H G) : Set (PrimalDualSpace H G) :=
  {yw | yw.ofLp.1 + z ∈ A xw.ofLp.1 ∧ ∀ i, yw.ofLp.2 i - r i ∈ opInv (B i) (xw.ofLp.2 i)}
/-- Definitional unfolding of `primalDualOpA`. -/
theorem primalDualOpA_def (z : H) (A : H → Set H) (B : ∀ i, G i → Set (G i)) (r : ∀ i, G i)
    (xw : PrimalDualSpace H G) :
    primalDualOpA z A B r xw =
      {yw | yw.ofLp.1 + z ∈ A xw.ofLp.1 ∧ ∀ i, yw.ofLp.2 i - r i ∈ opInv (B i) (xw.ofLp.2 i)} := by
  rfl
/-- Membership characterization for `primalDualOpA`. -/
@[simp, grind =] theorem mem_primalDualOpA_iff {z : H} {A : H → Set H}
    {B : ∀ i, G i → Set (G i)} {r : ∀ i, G i} {xw yw : PrimalDualSpace H G} :
    yw ∈ primalDualOpA z A B r xw ↔
      yw.ofLp.1 + z ∈ A xw.ofLp.1 ∧ ∀ i, yw.ofLp.2 i - r i ∈ opInv (B i) (xw.ofLp.2 i) := by rfl

end ProductOpA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι] {G : ι → Type*}
  [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℝ (G i)] [∀ i, CompleteSpace (G i)]

/-- Single-valued skew-coupled Kuhn–Tucker operator
$\mathbf{B}(x, v) = (C x + \sum_i L_i^* v_i, (-L_i x)_i)$ on `PrimalDualSpace H G`. -/
noncomputable def primalDualOpB (L : ∀ i, H →L[ℝ] G i) (C : H → H)
    (xw : PrimalDualSpace H G) : PrimalDualSpace H G :=
  WithLp.toLp 2 (C xw.ofLp.1 + ∑ i, (L i).adjoint (xw.ofLp.2 i),
    WithLp.toLp 2 fun i ↦ -(L i xw.ofLp.1))
/-- Definitional unfolding of `primalDualOpB`. -/
theorem primalDualOpB_def (L : ∀ i, H →L[ℝ] G i) (C : H → H) :
    primalDualOpB L C = fun xw : PrimalDualSpace H G ↦
      WithLp.toLp 2 (C xw.ofLp.1 + ∑ i, (L i).adjoint (xw.ofLp.2 i),
        WithLp.toLp 2 fun i ↦ -(L i xw.ofLp.1)) := by rfl
/-- Primal coordinate of `primalDualOpB`. -/
@[simp, grind =] theorem primalDualOpB_fst (L : ∀ i, H →L[ℝ] G i) (C : H → H)
    (xw : PrimalDualSpace H G) :
    (primalDualOpB L C xw).fst = C xw.ofLp.1 + ∑ i, (L i).adjoint (xw.ofLp.2 i) := by rfl
/-- Dual coordinate of `primalDualOpB`. -/
@[simp, grind =] theorem primalDualOpB_snd (L : ∀ i, H →L[ℝ] G i) (C : H → H)
    (xw : PrimalDualSpace H G) (i : ι) :
    (primalDualOpB L C xw).snd i = -(L i xw.ofLp.1) := by rfl

/-- Maximal monotonicity of `primalDualOpA` on `PrimalDualSpace H G` whenever $A$ and each $B_i$
are maximally monotone. -/
theorem isMaximalMonotone_primalDualOpA (z : H) {A : H → Set H} (hA : IsMaximalMonotone A)
    {B : ∀ i, G i → Set (G i)} (hB : ∀ i, IsMaximalMonotone (B i)) (r : ∀ i, G i) :
    IsMaximalMonotone (primalDualOpA z A B r) := by
  have hmono : IsSetMonotone (primalDualOpA z A B r) := fun x y u v hu hv ↦ by
    rw [primalDualSpace_inner_eq]
    have h1 : 0 ≤ ⟪x.ofLp.1 - y.ofLp.1, u.ofLp.1 - v.ofLp.1⟫_ℝ := by
      have hm := hA.isSetMonotone (mem_primalDualOpA_iff.mp hu).1 (mem_primalDualOpA_iff.mp hv).1
      rwa [show (u.ofLp.1 + z) - (v.ofLp.1 + z) = u.ofLp.1 - v.ofLp.1 by abel] at hm
    have h2 : ∀ i, 0 ≤ ⟪x.ofLp.2 i - y.ofLp.2 i, u.ofLp.2 i - v.ofLp.2 i⟫_ℝ := fun i ↦ by
      have hm := (hB i).opInv.isSetMonotone
        ((mem_primalDualOpA_iff.mp hu).2 i) ((mem_primalDualOpA_iff.mp hv).2 i)
      rwa [show (u.ofLp.2 i - r i) - (v.ofLp.2 i - r i) = u.ofLp.2 i - v.ofLp.2 i by abel] at hm
    exact add_nonneg h1 (Finset.sum_nonneg fun i _ ↦ h2 i)
  refine hmono.isMaximalMonotone_of_surjective_id_add fun yw ↦ ?_
  obtain ⟨x, hx⟩ := hA.surjective_id_add (yw.ofLp.1 + z)
  have hdual : ∀ i, ∃ v : G i, (yw.ofLp.2 i - r i) - v ∈ opInv (B i) v := fun i ↦
    (hB i).opInv.surjective_id_add (yw.ofLp.2 i - r i)
  choose v hv using hdual
  refine ⟨WithLp.toLp 2 (x, WithLp.toLp 2 v), mem_primalDualOpA_iff.mpr ⟨?_, fun i ↦ ?_⟩⟩
  · change yw.ofLp.1 - x + z ∈ A x
    rwa [show yw.ofLp.1 - x + z = yw.ofLp.1 + z - x by abel]
  · change yw.ofLp.2 i - v i - r i ∈ opInv (B i) (v i)
    rw [show yw.ofLp.2 i - v i - r i = yw.ofLp.2 i - r i - v i by abel]
    exact hv i

/-- Monotonicity of `primalDualOpB` on `PrimalDualSpace H G` whenever $C$ is monotone. -/
theorem isMonotoneOperator_primalDualOpB (L : ∀ i, H →L[ℝ] G i) {C : H → H}
    (hC : IsMonotoneOperator C) : IsMonotoneOperator (primalDualOpB L C) := fun xw yv ↦ by
  rw [primalDualSpace_inner_eq]
  have hcancel :
      ⟪∑ i, (L i).adjoint (xw.ofLp.2 i) - ∑ i, (L i).adjoint (yv.ofLp.2 i),
          xw.ofLp.1 - yv.ofLp.1⟫_ℝ +
        ∑ i, ⟪-(L i xw.ofLp.1) - -(L i yv.ofLp.1), xw.ofLp.2 i - yv.ofLp.2 i⟫_ℝ = 0 := by
    rw [← Finset.sum_sub_distrib, sum_inner, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← map_sub, ContinuousLinearMap.adjoint_inner_left,
      show -(L i xw.ofLp.1) - -(L i yv.ofLp.1) = -(L i (xw.ofLp.1 - yv.ofLp.1)) by
        rw [map_sub]; abel, inner_neg_left, real_inner_comm]
    ring
  have h1 : ⟪(primalDualOpB L C xw - primalDualOpB L C yv).ofLp.1, xw.ofLp.1 - yv.ofLp.1⟫_ℝ =
      ⟪C xw.ofLp.1 - C yv.ofLp.1, xw.ofLp.1 - yv.ofLp.1⟫_ℝ +
        ⟪∑ i, (L i).adjoint (xw.ofLp.2 i) - ∑ i, (L i).adjoint (yv.ofLp.2 i),
          xw.ofLp.1 - yv.ofLp.1⟫_ℝ := by
    change ⟪(C xw.ofLp.1 + ∑ i, (L i).adjoint (xw.ofLp.2 i)) -
        (C yv.ofLp.1 + ∑ i, (L i).adjoint (yv.ofLp.2 i)), xw.ofLp.1 - yv.ofLp.1⟫_ℝ = _
    rw [show (C xw.ofLp.1 + ∑ i, (L i).adjoint (xw.ofLp.2 i)) -
        (C yv.ofLp.1 + ∑ i, (L i).adjoint (yv.ofLp.2 i)) =
        (C xw.ofLp.1 - C yv.ofLp.1) +
        (∑ i, (L i).adjoint (xw.ofLp.2 i) - ∑ i, (L i).adjoint (yv.ofLp.2 i)) by abel,
      inner_add_left]
  change 0 ≤ ⟪(primalDualOpB L C xw - primalDualOpB L C yv).ofLp.1, xw.ofLp.1 - yv.ofLp.1⟫_ℝ +
    ∑ i, ⟪-(L i xw.ofLp.1) - -(L i yv.ofLp.1), xw.ofLp.2 i - yv.ofLp.2 i⟫_ℝ
  rw [h1, add_assoc, hcancel, add_zero]
  exact hC xw.ofLp.1 yv.ofLp.1

/-- Lipschitz bound $\|\mathbf{B} u - \mathbf{B} w\| \le \beta \|u - w\|$ with
$\beta = v_0 + \sqrt{\sum_i \|L_i\|^2}$ whenever $C$ is $v_0$-Lipschitz. -/
theorem norm_sub_primalDualOpB_le {v₀ : ℝ} (hv₀ : 0 ≤ v₀) (L : ∀ i, H →L[ℝ] G i) {C : H → H}
    (hC_lip : ∀ x y : H, ‖C x - C y‖ ≤ v₀ * ‖x - y‖) (u w : PrimalDualSpace H G) :
    ‖primalDualOpB L C u - primalDualOpB L C w‖ ≤ primalDualBeta v₀ L * ‖u - w‖ := by
  let S : PrimalDualSpace H G :=
    WithLp.toLp 2 (∑ i, (L i).adjoint (u.ofLp.2 i - w.ofLp.2 i),
      WithLp.toLp 2 fun i ↦ -(L i (u.ofLp.1 - w.ofLp.1)))
  let D : PrimalDualSpace H G := WithLp.toLp 2 (C u.ofLp.1 - C w.ofLp.1, (0 : PiLp 2 G))
  have hsplit : primalDualOpB L C u - primalDualOpB L C w = D + S := by
    apply WithLp.ofLp_injective; ext1
    · change (C u.ofLp.1 + ∑ i, (L i).adjoint (u.ofLp.2 i)) -
          (C w.ofLp.1 + ∑ i, (L i).adjoint (w.ofLp.2 i)) =
        (C u.ofLp.1 - C w.ofLp.1) + ∑ i, (L i).adjoint (u.ofLp.2 i - w.ofLp.2 i)
      simp only [map_sub, Finset.sum_sub_distrib]; abel
    · ext i
      change -(L i u.ofLp.1) - -(L i w.ofLp.1) = 0 + -(L i (u.ofLp.1 - w.ofLp.1))
      rw [zero_add, map_sub]; abel
  have hD : ‖D‖ ≤ v₀ * ‖u - w‖ := by
    have hDnorm : ‖D‖ = ‖C u.ofLp.1 - C w.ofLp.1‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [primalDualSpace_norm_sq_eq]; simp [D])
    have hfst : ‖u.ofLp.1 - w.ofLp.1‖ ≤ ‖u - w‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [primalDualSpace_norm_sq_eq]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    rw [hDnorm]; exact (hC_lip u.ofLp.1 w.ofLp.1).trans (mul_le_mul_of_nonneg_left hfst hv₀)
  have hS : ‖S‖ ≤ Real.sqrt (∑ i, ‖L i‖ ^ 2) * ‖u - w‖ := by
    have hsum1 : ‖∑ i, (L i).adjoint (u.ofLp.2 i - w.ofLp.2 i)‖ ^ 2 ≤
        (∑ i, ‖L i‖ ^ 2) * (∑ i, ‖u.ofLp.2 i - w.ofLp.2 i‖ ^ 2) := by
      have htri : ‖∑ i, (L i).adjoint (u.ofLp.2 i - w.ofLp.2 i)‖ ≤
          ∑ i, ‖L i‖ * ‖u.ofLp.2 i - w.ofLp.2 i‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
          have h1 := ContinuousLinearMap.le_opNorm ((L i).adjoint) (u.ofLp.2 i - w.ofLp.2 i)
          rwa [LinearIsometryEquiv.norm_map] at h1)
      exact ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)).mpr htri).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖L i‖)
          (fun i ↦ ‖u.ofLp.2 i - w.ofLp.2 i‖))
    have hsum2 : ∑ i, ‖-(L i (u.ofLp.1 - w.ofLp.1))‖ ^ 2 ≤
        (∑ i, ‖L i‖ ^ 2) * ‖u.ofLp.1 - w.ofLp.1‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_neg, ← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
        (ContinuousLinearMap.le_opNorm (L i) (u.ofLp.1 - w.ofLp.1))
    have hSsq : ‖S‖ ^ 2 ≤ (Real.sqrt (∑ i, ‖L i‖ ^ 2) * ‖u - w‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        primalDualSpace_norm_sq_eq, primalDualSpace_norm_sq_eq, mul_add]
      change ‖∑ i, (L i).adjoint (u.ofLp.2 i - w.ofLp.2 i)‖ ^ 2 +
          ∑ i, ‖-(L i (u.ofLp.1 - w.ofLp.1))‖ ^ 2 ≤
        (∑ i, ‖L i‖ ^ 2) * ‖u.ofLp.1 - w.ofLp.1‖ ^ 2 +
          (∑ i, ‖L i‖ ^ 2) * ∑ i, ‖u.ofLp.2 i - w.ofLp.2 i‖ ^ 2
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hSsq
  rw [hsplit, primalDualBeta_def, add_mul]
  exact (norm_add_le D S).trans (add_le_add hD hS)

/-- Product positive self-adjoint cone membership:
$\mathbf{U} \in \mathcal{P}_\alpha(\mathbf{\mathcal{H}})$ whenever $U \in \mathcal{P}_\alpha(H)$
and $U_i \in \mathcal{P}_\alpha(G_i)$ for all $i$. -/
theorem inPosSelfAdjointCone_primalDualMetricOp {α : ℝ} {U : H →L[ℝ] H}
    {U_dual : ∀ i, G i →L[ℝ] G i} (hU : InPosSelfAdjointCone α U)
    (hUd : ∀ i, InPosSelfAdjointCone α (U_dual i)) :
    InPosSelfAdjointCone α (primalDualMetricOp U U_dual) := by
  refine ⟨LinearMap.IsSymmetric.isSelfAdjoint fun xw yv ↦ ?_, fun xw ↦ ?_⟩
  · change ⟪primalDualMetricOp U U_dual xw, yv⟫_ℝ = ⟪xw, primalDualMetricOp U U_dual yv⟫_ℝ
    rw [primalDualSpace_inner_eq, primalDualSpace_inner_eq]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, primalDualMetricOp_fst, primalDualMetricOp_snd]
    rw [hU.inner_symm]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ (hUd i).inner_symm _ _
  · rw [primalDualSpace_norm_sq_eq, primalDualSpace_inner_eq, mul_add, Finset.mul_sum]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, primalDualMetricOp_fst, primalDualMetricOp_snd]
    exact add_le_add (hU.2 xw.ofLp.1) (Finset.sum_le_sum fun i _ ↦ (hUd i).2 (xw.ofLp.2 i))

/-- Product Loewner step dominance $\mathbf{U}_n \preccurlyeq (1 + \eta_n) \mathbf{U}_{n+1}$ with
$\eta_n = \max\{\eta_{0,n}, \eta_{1,n}, \dots, \eta_{m,n}\}$. -/
theorem loewnerLE_primalDualMetricOp_step {α : ℝ} (hα : 0 ≤ α)
    {U U' : H →L[ℝ] H} {U_dual U_dual' : ∀ i, G i →L[ℝ] G i}
    (hU' : InPosSelfAdjointCone α U') (hUd' : ∀ i, InPosSelfAdjointCone α (U_dual' i))
    {η₀ : ℝ} {η_dual : ι → ℝ} (hU_step : LoewnerLE U ((1 + η₀) • U'))
    (hUd_step : ∀ i, LoewnerLE (U_dual i) ((1 + η_dual i) • U_dual' i)) :
    LoewnerLE (primalDualMetricOp U U_dual)
      ((1 + Finset.univ.fold max η₀ η_dual) • primalDualMetricOp U' U_dual') := fun xw ↦ by
  let η : ℝ := Finset.univ.fold max η₀ η_dual
  have hη₀ : η₀ ≤ η := fold_max_ge_init η₀ η_dual
  have hηi : ∀ i, η_dual i ≤ η := fun i ↦ fold_max_ge_mem η₀ η_dual (Finset.mem_univ i)
  have hnn1 : 0 ≤ ⟪U' xw.ofLp.1, xw.ofLp.1⟫_ℝ :=
    (mul_nonneg hα (sq_nonneg _)).trans (hU'.2 xw.ofLp.1)
  have hnn2 : ∀ i, 0 ≤ ⟪U_dual' i (xw.ofLp.2 i), xw.ofLp.2 i⟫_ℝ := fun i ↦
    (mul_nonneg hα (sq_nonneg _)).trans ((hUd' i).2 (xw.ofLp.2 i))
  simp only [smul_apply, real_inner_smul_left]
  rw [primalDualSpace_inner_eq, primalDualSpace_inner_eq, mul_add, Finset.mul_sum]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, primalDualMetricOp_fst, primalDualMetricOp_snd]
  refine add_le_add ?_ (Finset.sum_le_sum fun i _ ↦ ?_)
  · have hstep := hU_step xw.ofLp.1
    simp only [smul_apply, real_inner_smul_left] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_right (by linarith) hnn1)
  · have hstep := hUd_step i (xw.ofLp.2 i)
    simp only [smul_apply, real_inner_smul_left] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_right (by linarith [hηi i]) (hnn2 i))

private lemma eq_resolvent_smul_image_one_iff {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] {M : K → Set K} (hM : IsMaximalMonotone M)
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) {V : K →L[ℝ] K} (hV : InPosSelfAdjointCone α V)
    {x y : K} :
    x = resolvent (fun w ↦ (γ • V) '' M w) 1 y ↔ ∃ u ∈ M x, x + (γ • V) u = y := by
  let P : PosSelfAdjointOp K := ⟨γ • V, γ * α, mul_pos hγ hα, hV.smul hγ.le⟩
  have hmem : x = resolvent (fun w ↦ (γ • V) '' M w) 1 y ↔
      x ∈ opInv (opAdd (ofFun (posConeInv P.op)) M) (posConeInv P.op y) := by
    rw [opInv_opAdd_posConeInv_eq_singleton_resolvent P hM y, Set.mem_singleton_iff]
  rw [hmem, mem_opInv_iff, mem_opAdd_iff]
  constructor
  · rintro ⟨_, rfl, u, hu, hsum⟩
    refine ⟨u, hu, ?_⟩
    have h := congrArg P.op hsum
    rwa [map_add, apply_posConeInv P.α_pos P.inCone x, apply_posConeInv P.α_pos P.inCone y] at h
  · rintro ⟨u, hu, hsum⟩
    refine ⟨posConeInv P.op x, rfl, u, hu, ?_⟩
    have h := congrArg (posConeInv P.op) hsum
    rwa [map_add, posConeInv_apply_apply P.α_pos P.inCone u] at h

/-- Primal component of the product preconditioned resolvent identity:
$(J_{\gamma \mathbf{U} \mathbf{A}}(x, v))_1 = J_{\gamma U A}(x + \gamma U z)$. -/
theorem resolvent_primalDualOpA_fst {z : H} {A : H → Set H} (hA : IsMaximalMonotone A)
    {B : ∀ i, G i → Set (G i)} (hB : ∀ i, IsMaximalMonotone (B i)) (r : ∀ i, G i)
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) {U : H →L[ℝ] H} {U_dual : ∀ i, G i →L[ℝ] G i}
    (hU : InPosSelfAdjointCone α U) (hUd : ∀ i, InPosSelfAdjointCone α (U_dual i))
    (xw : PrimalDualSpace H G) :
    (resolvent (fun u ↦ (γ • primalDualMetricOp U U_dual) '' primalDualOpA z A B r u) 1 xw).ofLp.1 =
      resolvent (fun x ↦ (γ • U) '' A x) 1 (xw.ofLp.1 + γ • U z) := by
  have hpdA := isMaximalMonotone_primalDualOpA z hA hB r
  have hpdU := inPosSelfAdjointCone_primalDualMetricOp hU hUd
  obtain ⟨u, hu, hsum⟩ := (eq_resolvent_smul_image_one_iff hpdA hα hγ hpdU).mp rfl
  refine (eq_resolvent_smul_image_one_iff hA hα hγ hU).mpr
    ⟨u.ofLp.1 + z, (mem_primalDualOpA_iff.mp hu).1, ?_⟩
  have h1 : (resolvent (fun w ↦ (γ • primalDualMetricOp U U_dual) '' primalDualOpA z A B r w)
      1 xw).ofLp.1 + γ • U u.ofLp.1 = xw.ofLp.1 :=
    congrArg (fun p : PrimalDualSpace H G ↦ p.ofLp.1) hsum
  rw [smul_apply, map_add, smul_add, ← add_assoc, h1]

/-- Dual coordinate of the product preconditioned resolvent identity:
$(J_{\gamma \mathbf{U} \mathbf{A}}(x, v))_{2,i} =
J_{\gamma U_i B_i^{-1}}(v_i - \gamma U_i r_i)$. -/
theorem resolvent_primalDualOpA_snd {z : H} {A : H → Set H} (hA : IsMaximalMonotone A)
    {B : ∀ i, G i → Set (G i)} (hB : ∀ i, IsMaximalMonotone (B i)) (r : ∀ i, G i)
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) {U : H →L[ℝ] H} {U_dual : ∀ i, G i →L[ℝ] G i}
    (hU : InPosSelfAdjointCone α U) (hUd : ∀ i, InPosSelfAdjointCone α (U_dual i))
    (xw : PrimalDualSpace H G) (i : ι) :
    (resolvent (fun u ↦ (γ • primalDualMetricOp U U_dual) '' primalDualOpA z A B r u)
        1 xw).ofLp.2 i =
      resolvent (fun v ↦ (γ • U_dual i) '' opInv (B i) v) 1
        (xw.ofLp.2 i - γ • U_dual i (r i)) := by
  have hpdA := isMaximalMonotone_primalDualOpA z hA hB r
  have hpdU := inPosSelfAdjointCone_primalDualMetricOp hU hUd
  obtain ⟨u, hu, hsum⟩ := (eq_resolvent_smul_image_one_iff hpdA hα hγ hpdU).mp rfl
  refine (eq_resolvent_smul_image_one_iff (hB i).opInv hα hγ (hUd i)).mpr
    ⟨u.ofLp.2 i - r i, (mem_primalDualOpA_iff.mp hu).2 i, ?_⟩
  have h2 : (resolvent (fun w ↦ (γ • primalDualMetricOp U U_dual) '' primalDualOpA z A B r w)
      1 xw).ofLp.2 i + γ • U_dual i (u.ofLp.2 i) = xw.ofLp.2 i :=
    congrArg (fun p : PrimalDualSpace H G ↦ p.ofLp.2 i) hsum
  rw [smul_apply, map_sub, smul_sub, ← add_sub_assoc, h2]

/-- Kuhn–Tucker zero-set characterization: $(x, v) \in \mathrm{zer}(\mathbf{A} + \mathbf{B})$ if
and only if $z - \sum_i L_i^* v_i \in (A + C)(x)$ and $v_i \in B_i(L_i x - r_i)$ for every $i$. -/
theorem mem_zeroSet_primalDualOp_iff {z : H} {A : H → Set H} {B : ∀ i, G i → Set (G i)}
    {L : ∀ i, H →L[ℝ] G i} {r : ∀ i, G i} {C : H → H} {xw : PrimalDualSpace H G} :
    xw ∈ zeroSet (opAdd (primalDualOpA z A B r) (ofFun (primalDualOpB L C))) ↔
      z - (∑ i, (L i).adjoint (xw.ofLp.2 i)) ∈ opAdd A (ofFun C) xw.ofLp.1 ∧
        ∀ i, xw.ofLp.2 i ∈ B i (L i xw.ofLp.1 - r i) := by
  simp only [mem_zeroSet_iff, mem_opAdd_iff, mem_ofFun_iff, mem_primalDualOpA_iff, mem_opInv_iff]
  constructor
  · rintro ⟨yw, ⟨hy1, hy2⟩, _, rfl, hsum⟩
    have h1 := congrArg (fun p : PrimalDualSpace H G ↦ p.ofLp.1) hsum
    have h2 : ∀ i, yw.ofLp.2 i + -(L i xw.ofLp.1) = 0 := fun i ↦
      congrArg (fun p : PrimalDualSpace H G ↦ p.ofLp.2 i) hsum
    change yw.ofLp.1 + (C xw.ofLp.1 + ∑ i, (L i).adjoint (xw.ofLp.2 i)) = 0 at h1
    refine ⟨⟨yw.ofLp.1 + z, hy1, C xw.ofLp.1, rfl, ?_⟩, fun i ↦ ?_⟩
    · have : yw.ofLp.1 + C xw.ofLp.1 = -(∑ i, (L i).adjoint (xw.ofLp.2 i)) :=
        eq_neg_of_add_eq_zero_left (by rw [← h1]; abel)
      rw [show yw.ofLp.1 + z + C xw.ofLp.1 = z + (yw.ofLp.1 + C xw.ofLp.1) by abel, this,
        sub_eq_add_neg]
    · have hi : yw.ofLp.2 i = L i xw.ofLp.1 :=
        eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h2 i)
      have hbi := hy2 i; rwa [hi] at hbi
  · rintro ⟨⟨u, hu, _, rfl, heq⟩, hB⟩
    refine ⟨WithLp.toLp 2 (u - z, WithLp.toLp 2 fun i ↦ L i xw.ofLp.1),
      ⟨by simpa using hu, fun i ↦ by simpa using hB i⟩, primalDualOpB L C xw, rfl, ?_⟩
    apply WithLp.ofLp_injective; ext1
    · change (u - z) + (C xw.ofLp.1 + ∑ i, (L i).adjoint (xw.ofLp.2 i)) = 0
      rw [show (u - z) + (C xw.ofLp.1 + ∑ i, (L i).adjoint (xw.ofLp.2 i)) =
          (u + C xw.ofLp.1) - (z - ∑ i, (L i).adjoint (xw.ofLp.2 i)) by abel, heq, sub_self]
    · ext i; change L i xw.ofLp.1 + -(L i xw.ofLp.1) = 0; abel

/-- Nonemptiness of $\mathrm{zer}(\mathbf{A} + \mathbf{B})$ from the range qualification
$z \in \mathrm{ran}(A + \sum_i L_i^*(B_i(L_i \cdot - r_i)) + C)$. -/
theorem nonempty_zeroSet_primalDualOp_of_mem_range {z : H} {A : H → Set H}
    {B : ∀ i, G i → Set (G i)} {L : ∀ i, H →L[ℝ] G i} {r : ∀ i, G i} {C : H → H}
    (hz : z ∈ operatorRange (compositeInclusionOp A B L r C)) :
    (zeroSet (opAdd (primalDualOpA z A B r) (ofFun (primalDualOpB L C)))).Nonempty := by
  obtain ⟨x, hx⟩ := mem_operatorRange_compositeInclusionOp_iff.mp hz
  obtain ⟨u, hu, w, hw, heq⟩ := isPrimalInclusionSol_iff.mp hx
  refine ⟨WithLp.toLp 2 (x, WithLp.toLp 2 w), mem_zeroSet_primalDualOp_iff.mpr ⟨?_, hw⟩⟩
  refine ⟨u, hu, C x, rfl, ?_⟩
  rw [heq]; abel

/-- Any point $(x, v) \in \mathrm{zer}(\mathbf{A} + \mathbf{B})$ yields both a primal inclusion
solution $x$ and a universal dual inclusion solution $v$. -/
theorem primal_and_dual_sol_of_mem_zeroSet_primalDualOp {z : H} {A : H → Set H}
    {B : ∀ i, G i → Set (G i)} {L : ∀ i, H →L[ℝ] G i} {r : ∀ i, G i} {C : H → H}
    {xw : PrimalDualSpace H G}
    (hxw : xw ∈ zeroSet (opAdd (primalDualOpA z A B r) (ofFun (primalDualOpB L C)))) :
    IsPrimalInclusionSol z A B L r C xw.ofLp.1 ∧ IsDualInclusionSol z A B L r C xw.ofLp.2 := by
  obtain ⟨h1, h2⟩ := mem_zeroSet_primalDualOp_iff.mp hxw
  obtain ⟨u, hu, _, rfl, heq⟩ := h1
  refine ⟨isPrimalInclusionSol_iff.mpr ⟨u, hu, fun i ↦ xw.ofLp.2 i, h2, ?_⟩,
    isDualInclusionSol_iff.mpr ⟨xw.ofLp.1, ⟨u, hu, heq⟩, h2⟩⟩
  calc z = (z - ∑ i, (L i).adjoint (xw.ofLp.2 i)) + ∑ i, (L i).adjoint (xw.ofLp.2 i) :=
        (sub_add_cancel _ _).symm
    _ = (u + C xw.ofLp.1) + ∑ i, (L i).adjoint (xw.ofLp.2 i) := by rw [heq]
    _ = u + (∑ i, (L i).adjoint (xw.ofLp.2 i)) + C xw.ofLp.1 := by abel

/-- Exact iterate equivalence between the decoupled primal-dual monotone inclusion algorithm and
`tsengEPState` applied to $(\mathbf{A}, \mathbf{B}, \mathbf{U}_n)$ on `PrimalDualSpace H G`. -/
theorem primalDualInclusion_eq_tsengEP (z : H) {A : H → Set H} (hA : IsMaximalMonotone A)
    {B : ∀ i, G i → Set (G i)} (hB : ∀ i, IsMaximalMonotone (B i))
    (L : ∀ i, H →L[ℝ] G i) (r : ∀ i, G i) (C : H → H) {α : ℝ} (hα : 0 < α)
    {U : ℕ → H →L[ℝ] H} {U_dual : ∀ i, ℕ → G i →L[ℝ] G i}
    (hU : ∀ n, InPosSelfAdjointCone α (U n)) (hUd : ∀ i n, InPosSelfAdjointCone α (U_dual i n))
    {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n)
    (a1 b1 c1 : ℕ → H) (a2 b2 c2 : ∀ i, ℕ → G i)
    (x₀ : H) (v₀ : PiLp 2 G) (p1_init : H) (p2_init : PiLp 2 G) :
    (let boldA := primalDualOpA z A B r
    let boldB := primalDualOpB L C
    let boldU : ℕ → PrimalDualSpace H G →L[ℝ] PrimalDualSpace H G :=
      fun n ↦ primalDualMetricOp (U n) (fun i ↦ U_dual i n)
    let boldA_err : ℕ → PrimalDualSpace H G :=
      fun n ↦ WithLp.toLp 2 (a1 n, WithLp.toLp 2 fun i ↦ -(a2 i n))
    let boldB_err : ℕ → PrimalDualSpace H G :=
      fun n ↦ WithLp.toLp 2 (b1 n, WithLp.toLp 2 fun i ↦ b2 i n)
    let boldC_err : ℕ → PrimalDualSpace H G :=
      fun n ↦ WithLp.toLp 2 (c1 n, WithLp.toLp 2 fun i ↦ -(c2 i n))
    let X₀ : PrimalDualSpace H G := WithLp.toLp 2 (x₀, v₀)
    let P₀ : PrimalDualSpace H G := WithLp.toLp 2 (p1_init, p2_init)
    ∀ n : ℕ,
      (tsengEPX boldA boldB boldU γ boldA_err boldB_err boldC_err X₀ P₀ n =
        WithLp.toLp 2 (primalDualInclusionX z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
            x₀ v₀ p1_init p2_init n,
          primalDualInclusionV z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
            x₀ v₀ p1_init p2_init n)) ∧
      (tsengEPPPrev boldA boldB boldU γ boldA_err boldB_err boldC_err X₀ P₀ n =
        WithLp.toLp 2 (primalDualInclusionP1Prev z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
            x₀ v₀ p1_init p2_init n,
          primalDualInclusionP2Prev z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
            x₀ v₀ p1_init p2_init n)) ∧
      (tsengEPY boldA boldB boldU γ boldA_err boldB_err boldC_err X₀ P₀ n =
        WithLp.toLp 2 (primalDualInclusionY1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
            x₀ v₀ p1_init p2_init n,
          primalDualInclusionY2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
            x₀ v₀ p1_init p2_init n)) ∧
      (tsengEPP boldA boldB boldU γ boldA_err boldB_err boldC_err X₀ P₀ n =
        WithLp.toLp 2 (primalDualInclusionP1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
            x₀ v₀ p1_init p2_init n,
          primalDualInclusionP2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
            x₀ v₀ p1_init p2_init n)) ∧
      (tsengEPQ boldA boldB boldU γ boldA_err boldB_err boldC_err X₀ P₀ n =
        WithLp.toLp 2 (primalDualInclusionQ1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
            x₀ v₀ p1_init p2_init n,
          primalDualInclusionQ2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
            x₀ v₀ p1_init p2_init n))) := by
  intro boldA boldB boldU boldA_err boldB_err boldC_err X₀ P₀
  let xSeq := primalDualInclusionX z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init
  let vSeq := primalDualInclusionV z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init
  let p1p := primalDualInclusionP1Prev z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
    x₀ v₀ p1_init p2_init
  let p2p := primalDualInclusionP2Prev z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
    x₀ v₀ p1_init p2_init
  let y1Seq := primalDualInclusionY1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init
  let y2Seq := primalDualInclusionY2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init
  let p1Seq := primalDualInclusionP1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init
  let p2Seq := primalDualInclusionP2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init
  let q1Seq := primalDualInclusionQ1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init
  let q2Seq := primalDualInclusionQ2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init
  have hstep : ∀ n : ℕ,
      tsengEPX boldA boldB boldU γ boldA_err boldB_err boldC_err X₀ P₀ n =
        WithLp.toLp 2 (xSeq n, vSeq n) →
      tsengEPPPrev boldA boldB boldU γ boldA_err boldB_err boldC_err X₀ P₀ n =
        WithLp.toLp 2 (p1p n, p2p n) →
      tsengEPY boldA boldB boldU γ boldA_err boldB_err boldC_err X₀ P₀ n =
        WithLp.toLp 2 (y1Seq n, y2Seq n) ∧
      tsengEPP boldA boldB boldU γ boldA_err boldB_err boldC_err X₀ P₀ n =
        WithLp.toLp 2 (p1Seq n, p2Seq n) ∧
      tsengEPQ boldA boldB boldU γ boldA_err boldB_err boldC_err X₀ P₀ n =
        WithLp.toLp 2 (q1Seq n, q2Seq n) := by
    intro n hXn hPn
    have hYn : tsengEPY boldA boldB boldU γ boldA_err boldB_err boldC_err X₀ P₀ n =
        WithLp.toLp 2 (y1Seq n, y2Seq n) := by
      rw [tsengEPY_apply, hXn, hPn]; apply WithLp.ofLp_injective; ext1
      · rfl
      · ext i
        change vSeq n i - γ n • U_dual i n (-(L i (p1p n)) + -(a2 i n)) = y2Seq n i
        rw [show y2Seq n i = vSeq n i + γ n • U_dual i n (L i (p1p n) + a2 i n) from rfl,
          ← neg_add, map_neg, smul_neg, sub_neg_eq_add]
    have hPcurr : tsengEPP boldA boldB boldU γ boldA_err boldB_err boldC_err X₀ P₀ n =
        WithLp.toLp 2 (p1Seq n, p2Seq n) := by
      rw [tsengEPP_apply, hYn]; apply WithLp.ofLp_injective; ext1
      · change (resolvent (fun u ↦ (γ n • boldU n) '' boldA u) 1 _).ofLp.1 + b1 n = p1Seq n
        rw [resolvent_primalDualOpA_fst hA hB r hα (hγ n) (hU n) (fun i ↦ hUd i n)]; rfl
      · ext i
        change (resolvent (fun u ↦ (γ n • boldU n) '' boldA u) 1 _).ofLp.2 i + b2 i n = p2Seq n i
        rw [resolvent_primalDualOpA_snd hA hB r hα (hγ n) (hU n) (fun i ↦ hUd i n)]; rfl
    have hQn : tsengEPQ boldA boldB boldU γ boldA_err boldB_err boldC_err X₀ P₀ n =
        WithLp.toLp 2 (q1Seq n, q2Seq n) := by
      rw [tsengEPQ_apply, hPcurr]; apply WithLp.ofLp_injective; ext1
      · rfl
      · ext i
        change p2Seq n i - γ n • U_dual i n (-(L i (p1Seq n)) + -(c2 i n)) = q2Seq n i
        rw [show q2Seq n i = p2Seq n i + γ n • U_dual i n (L i (p1Seq n) + c2 i n) from rfl,
          ← neg_add, map_neg, smul_neg, sub_neg_eq_add]
    exact ⟨hYn, hPcurr, hQn⟩
  have hstate : ∀ n : ℕ,
      tsengEPX boldA boldB boldU γ boldA_err boldB_err boldC_err X₀ P₀ n =
        WithLp.toLp 2 (xSeq n, vSeq n) ∧
      tsengEPPPrev boldA boldB boldU γ boldA_err boldB_err boldC_err X₀ P₀ n =
        WithLp.toLp 2 (p1p n, p2p n) := by
    intro n
    induction n with
    | zero => exact ⟨by rw [tsengEPX_zero]; rfl, by rw [tsengEPPPrev_zero]; rfl⟩
    | succ m ih =>
      obtain ⟨hYm, hPm, hQm⟩ := hstep m ih.1 ih.2
      refine ⟨?_, by rw [tsengEPPPrev_succ, hPm]; rfl⟩
      rw [tsengEPX_succ, ih.1, hYm, hQm]
      apply WithLp.ofLp_injective; ext1
      · rfl
      · ext i; rfl
  intro n
  obtain ⟨hXn, hPn⟩ := hstate n
  obtain ⟨hYn, hPcurr, hQn⟩ := hstep n hXn hPn
  exact ⟨hXn, hPn, hYn, hPcurr, hQn⟩

omit [InnerProductSpace ℝ H] [CompleteSpace H] [(i : ι) → InnerProductSpace ℝ (G i)]
  [∀ i, CompleteSpace (G i)] in
private lemma summable_norm_primalDualSpace {e1 : ℕ → H} {e2 : ∀ i, ℕ → G i}
    (he1 : Summable (fun n ↦ ‖e1 n‖)) (he2 : ∀ i, Summable (fun n ↦ ‖e2 i n‖)) :
    Summable (fun n ↦ ‖(WithLp.toLp 2 (e1 n, WithLp.toLp 2 fun i ↦ e2 i n) :
      PrimalDualSpace H G)‖) := by
  have hdom : Summable (fun n ↦ ‖e1 n‖ + ∑ i, ‖e2 i n‖) :=
    he1.add (summable_sum fun i _ ↦ he2 i)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
  have hsq : ‖(WithLp.toLp 2 (e1 n, WithLp.toLp 2 fun i ↦ e2 i n) : PrimalDualSpace H G)‖ ^ 2 ≤
      (‖e1 n‖ + ∑ i, ‖e2 i n‖) ^ 2 := by
    rw [primalDualSpace_norm_sq_eq]
    have hsum_sq : ∑ i, ‖e2 i n‖ ^ 2 ≤ (∑ i, ‖e2 i n‖) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _
    have hnn1 : 0 ≤ ‖e1 n‖ := norm_nonneg _
    have hnn2 : 0 ≤ ∑ i, ‖e2 i n‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))).mp hsq

omit [CompleteSpace H] [Fintype ι] [∀ i, CompleteSpace (G i)] in
private lemma tendsto_toWeakSpace_fst {x : ℕ → PrimalDualSpace H G} {x_bar : PrimalDualSpace H G}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ (PrimalDualSpace H G) (x n)) atTop
      (𝓝 (toWeakSpace ℝ (PrimalDualSpace H G) x_bar))) :
    Tendsto (fun n ↦ toWeakSpace ℝ H (x n).ofLp.1) atTop
      (𝓝 (toWeakSpace ℝ H x_bar.ofLp.1)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hx ⊢
  intro f
  let pr : PrimalDualSpace H G →L[ℝ] H :=
    (ContinuousLinearMap.fst ℝ H (PiLp 2 G)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H (PiLp 2 G)).toContinuousLinearMap
  exact hx (f.comp pr)

omit [CompleteSpace H] [Fintype ι] [∀ i, CompleteSpace (G i)] in
private lemma tendsto_toWeakSpace_snd {x : ℕ → PrimalDualSpace H G} {x_bar : PrimalDualSpace H G}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ (PrimalDualSpace H G) (x n)) atTop
      (𝓝 (toWeakSpace ℝ (PrimalDualSpace H G) x_bar))) (i : ι) :
    Tendsto (fun n ↦ toWeakSpace ℝ (G i) ((x n).ofLp.2 i)) atTop
      (𝓝 (toWeakSpace ℝ (G i) (x_bar.ofLp.2 i))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hx ⊢
  intro f
  let pr : PrimalDualSpace H G →L[ℝ] G i :=
    (PiLp.proj 2 G i).comp <| (ContinuousLinearMap.snd ℝ H (PiLp 2 G)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H (PiLp 2 G)).toContinuousLinearMap
  exact hx (f.comp pr)

end ProductSpaceReduction

/-! ### Main Convergence Theorems for the Primal-Dual Monotone Inclusion Solver -/

section MainConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι] {G : ι → Type*}
  [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℝ (G i)] [∀ i, CompleteSpace (G i)]

private lemma primalDualInclusion_extract_conclusion {z : H} {A : H → Set H}
    {B : ∀ i, G i → Set (G i)} {L : ∀ i, H →L[ℝ] G i} {r : ∀ i, G i} {C : H → H}
    {X P : ℕ → PrimalDualSpace H G} {x p1 : ℕ → H} {v p2 : ℕ → PiLp 2 G}
    (hX_eq : ∀ n, X n = WithLp.toLp 2 (x n, v n))
    (hP_eq : ∀ n, P n = WithLp.toLp 2 (p1 n, p2 n))
    (hsum_xp : Summable (fun n ↦ ‖X n - P n‖ ^ 2)) {xw_bar : PrimalDualSpace H G}
    (hxw_zer : xw_bar ∈ zeroSet (opAdd (primalDualOpA z A B r) (ofFun (primalDualOpB L C))))
    (hX_w : Tendsto (fun n ↦ toWeakSpace ℝ (PrimalDualSpace H G) (X n)) atTop
      (𝓝 (toWeakSpace ℝ (PrimalDualSpace H G) xw_bar)))
    (hP_w : Tendsto (fun n ↦ toWeakSpace ℝ (PrimalDualSpace H G) (P n)) atTop
      (𝓝 (toWeakSpace ℝ (PrimalDualSpace H G) xw_bar))) :
    (Summable (fun n ↦ ‖x n - p1 n‖ ^ 2) ∧ ∀ i, Summable (fun n ↦ ‖v n i - p2 n i‖ ^ 2)) ∧
      ∃ (x_bar : H) (v_bar : PiLp 2 G),
        IsPrimalInclusionSol z A B L r C x_bar ∧ IsDualInclusionSol z A B L r C v_bar ∧
        (z - (∑ i, (L i).adjoint (v_bar i)) ∈ opAdd A (ofFun C) x_bar ∧
          ∀ i, v_bar i ∈ B i (L i x_bar - r i)) ∧
        (Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ H (p1 n)) atTop (𝓝 (toWeakSpace ℝ H x_bar))) ∧
        (∀ i, Tendsto (fun n ↦ toWeakSpace ℝ (G i) (v n i)) atTop
              (𝓝 (toWeakSpace ℝ (G i) (v_bar i))) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ (G i) (p2 n i)) atTop
              (𝓝 (toWeakSpace ℝ (G i) (v_bar i)))) := by
  have hnorm_eq : ∀ n, ‖X n - P n‖ ^ 2 = ‖x n - p1 n‖ ^ 2 + ∑ i, ‖v n i - p2 n i‖ ^ 2 := fun n ↦ by
    rw [hX_eq n, hP_eq n, primalDualSpace_norm_sq_eq]; rfl
  have hsum_primal : Summable (fun n ↦ ‖x n - p1 n‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ by
      rw [hnorm_eq n]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      hsum_xp
  have hsum_dual : ∀ i, Summable (fun n ↦ ‖v n i - p2 n i‖ ^ 2) := fun i ↦
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ by
      rw [hnorm_eq n]
      exact (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v n j - p2 n j‖) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (sq_nonneg _))) hsum_xp
  obtain ⟨hprimal, hdual⟩ := primal_and_dual_sol_of_mem_zeroSet_primalDualOp hxw_zer
  refine ⟨⟨hsum_primal, hsum_dual⟩, xw_bar.ofLp.1, xw_bar.ofLp.2, hprimal, hdual,
    mem_zeroSet_primalDualOp_iff.mp hxw_zer, ⟨?_, ?_⟩, fun i ↦ ⟨?_, ?_⟩⟩
  · simpa only [fun n ↦ congrArg (fun p : PrimalDualSpace H G ↦ p.ofLp.1) (hX_eq n)] using
      tendsto_toWeakSpace_fst hX_w
  · simpa only [fun n ↦ congrArg (fun p : PrimalDualSpace H G ↦ p.ofLp.1) (hP_eq n)] using
      tendsto_toWeakSpace_fst hP_w
  · simpa only [fun n ↦ congrArg (fun p : PrimalDualSpace H G ↦ p.ofLp.2 i) (hX_eq n)] using
      tendsto_toWeakSpace_snd hX_w i
  · simpa only [fun n ↦ congrArg (fun p : PrimalDualSpace H G ↦ p.ofLp.2 i) (hP_eq n)] using
      tendsto_toWeakSpace_snd hP_w i

/-- Convergence of the decoupled variable-metric primal-dual monotone inclusion solver under an
explicit uniform operator-norm bound $\|U_n\| \le \mu$ and $\|U_{i,n}\| \le \mu$ with step sizes
$\gamma_n \le \lambda < (\sqrt{10}\mu\beta)^{-1}$ and summable errors:
(i) $\sum_n \|x_n - p_{1,n}\|^2 < \infty$ and $\sum_n \|v_{i,n} - p_{2,i,n}\|^2 < \infty$, and
(ii) weak convergence of $(x_n), (p_{1,n})$ to a primal solution $\bar{x}$ and of
$(v_{i,n}), (p_{2,i,n})$ to a dual solution $\bar{v}$ satisfying the coupled Kuhn–Tucker
inclusions. -/
theorem primalDualInclusion_convergence_of_opNorm_le {z : H} {A : H → Set H}
    (hA : IsMaximalMonotone A) {B : ∀ i, G i → Set (G i)} (hB : ∀ i, IsMaximalMonotone (B i))
    {L : ∀ i, H →L[ℝ] G i} {r : ∀ i, G i} {v₀ : ℝ} (hv₀ : 0 < v₀) {C : H → H}
    (hC_mono : IsMonotoneOperator C) (hC_lip : ∀ x y : H, ‖C x - C y‖ ≤ v₀ * ‖x - y‖)
    (hz : z ∈ operatorRange (compositeInclusionOp A B L r C))
    {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    {η₀ : ℕ → ℝ} (hη₀_nn : ∀ n, 0 ≤ η₀ n) (hη₀_sum : Summable η₀)
    {η_dual : ∀ _ : ι, ℕ → ℝ} (hηd_nn : ∀ i n, 0 ≤ η_dual i n)
    (hηd_sum : ∀ i, Summable (η_dual i))
    {U : ℕ → H →L[ℝ] H} (hU : ∀ n, InPosSelfAdjointCone α (U n)) (hU_norm : ∀ n, ‖U n‖ ≤ μ)
    (hU_step : ∀ n, LoewnerLE (U n) ((1 + η₀ n) • U (n + 1)))
    {U_dual : ∀ i, ℕ → G i →L[ℝ] G i} (hUd : ∀ i n, InPosSelfAdjointCone α (U_dual i n))
    (hUd_norm : ∀ i n, ‖U_dual i n‖ ≤ μ)
    (hUd_step : ∀ i n, LoewnerLE (U_dual i n) ((1 + η_dual i n) • U_dual i (n + 1)))
    {γ : ℕ → ℝ} {lam : ℝ} (hγ_pos : ∀ n, 0 < γ n) (hγ_le : ∀ n, γ n ≤ lam)
    (hlam : lam < 1 / (Real.sqrt 10 * μ * primalDualBeta v₀ L))
    (hγ_liminf : 0 < Filter.liminf γ atTop)
    {a1 b1 c1 : ℕ → H} (ha1 : Summable (fun n ↦ ‖a1 n‖)) (hb1 : Summable (fun n ↦ ‖b1 n‖))
    (hc1 : Summable (fun n ↦ ‖c1 n‖))
    {a2 b2 c2 : ∀ i, ℕ → G i} (ha2 : ∀ i, Summable (fun n ↦ ‖a2 i n‖))
    (hb2 : ∀ i, Summable (fun n ↦ ‖b2 i n‖)) (hc2 : ∀ i, Summable (fun n ↦ ‖c2 i n‖))
    (x₀ : H) (v₀_init : PiLp 2 G) (p1_init : H) (p2_init : PiLp 2 G) :
    let x := primalDualInclusionX z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
      x₀ v₀_init p1_init p2_init
    let v := primalDualInclusionV z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
      x₀ v₀_init p1_init p2_init
    let p1 := primalDualInclusionP1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
      x₀ v₀_init p1_init p2_init
    let p2 := primalDualInclusionP2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
      x₀ v₀_init p1_init p2_init
    (Summable (fun n ↦ ‖x n - p1 n‖ ^ 2) ∧ ∀ i, Summable (fun n ↦ ‖v n i - p2 n i‖ ^ 2)) ∧
      ∃ (x_bar : H) (v_bar : PiLp 2 G),
        IsPrimalInclusionSol z A B L r C x_bar ∧ IsDualInclusionSol z A B L r C v_bar ∧
        (z - (∑ i, (L i).adjoint (v_bar i)) ∈ opAdd A (ofFun C) x_bar ∧
          ∀ i, v_bar i ∈ B i (L i x_bar - r i)) ∧
        (Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ H (p1 n)) atTop (𝓝 (toWeakSpace ℝ H x_bar))) ∧
        (∀ i, Tendsto (fun n ↦ toWeakSpace ℝ (G i) (v n i)) atTop
              (𝓝 (toWeakSpace ℝ (G i) (v_bar i))) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ (G i) (p2 n i)) atTop
              (𝓝 (toWeakSpace ℝ (G i) (v_bar i)))) := by
  let η : ℕ → ℝ := fun n ↦ Finset.univ.fold max (η₀ n) (fun i ↦ η_dual i n)
  have hη_nn : ∀ n, 0 ≤ η n := fun n ↦ (hη₀_nn n).trans (fold_max_ge_init _ _)
  have hη_sum : Summable η := Summable.of_nonneg_of_le hη_nn
    (fun n ↦ fold_max_le_add_sum (hη₀_nn n) fun i _ ↦ hηd_nn i n)
    (hη₀_sum.add (summable_sum fun i _ ↦ hηd_sum i))
  let boldA_err : ℕ → PrimalDualSpace H G :=
    fun n ↦ WithLp.toLp 2 (a1 n, WithLp.toLp 2 fun i ↦ -(a2 i n))
  let boldB_err : ℕ → PrimalDualSpace H G :=
    fun n ↦ WithLp.toLp 2 (b1 n, WithLp.toLp 2 fun i ↦ b2 i n)
  let boldC_err : ℕ → PrimalDualSpace H G :=
    fun n ↦ WithLp.toLp 2 (c1 n, WithLp.toLp 2 fun i ↦ -(c2 i n))
  have ha_sum : Summable (fun n ↦ ‖boldA_err n‖) :=
    summable_norm_primalDualSpace ha1 fun i ↦ (ha2 i).congr fun n ↦ (norm_neg (a2 i n)).symm
  have hb_sum : Summable (fun n ↦ ‖boldB_err n‖) := summable_norm_primalDualSpace hb1 hb2
  have hc_sum : Summable (fun n ↦ ‖boldC_err n‖) :=
    summable_norm_primalDualSpace hc1 fun i ↦ (hc2 i).congr fun n ↦ (norm_neg (c2 i n)).symm
  obtain ⟨⟨hsum_xp, _⟩, xw_bar, hxw_zer, hX_w, hP_w⟩ :=
    tsengEP_convergence_of_opNorm_le
      (isMaximalMonotone_primalDualOpA z hA hB r) hα (primalDualBeta_pos hv₀ L) hμ
      (isMonotoneOperator_primalDualOpB L hC_mono) (norm_sub_primalDualOpB_le hv₀.le L hC_lip)
      (nonempty_zeroSet_primalDualOp_of_mem_range hz) hη_nn hη_sum
      (fun n ↦ inPosSelfAdjointCone_primalDualMetricOp (hU n) (fun i ↦ hUd i n))
      (fun n ↦ opNorm_primalDualMetricOp_le hμ.le (hU_norm n) (fun i ↦ hUd_norm i n))
      (fun n ↦ loewnerLE_primalDualMetricOp_step hα.le (hU (n + 1)) (fun i ↦ hUd i (n + 1))
        (hU_step n) (fun i ↦ hUd_step i n))
      hγ_pos hγ_le hlam hγ_liminf ha_sum hb_sum hc_sum
      (WithLp.toLp 2 (x₀, v₀_init)) (WithLp.toLp 2 (p1_init, p2_init))
  have heq := primalDualInclusion_eq_tsengEP z hA hB L r C hα hU hUd hγ_pos
    a1 b1 c1 a2 b2 c2 x₀ v₀_init p1_init p2_init
  exact primalDualInclusion_extract_conclusion (fun n ↦ (heq n).1) (fun n ↦ (heq n).2.2.2.1)
    hsum_xp hxw_zer hX_w hP_w

omit [∀ i, CompleteSpace (G i)] in
private lemma primalDualMetricSupNorm_pos_and_le {α : ℝ} (hα : 0 < α)
    {U : ℕ → H →L[ℝ] H} [Nontrivial H] (hU : ∀ n, InPosSelfAdjointCone α (U n))
    {U_dual : ∀ i, ℕ → G i →L[ℝ] G i}
    (hU_bdd : BddAbove (Set.range fun n ↦ primalDualStepNorm (U n) (fun i ↦ U_dual i n))) :
    0 < primalDualMetricSupNorm U U_dual ∧
      (∀ n, ‖U n‖ ≤ primalDualMetricSupNorm U U_dual) ∧
      ∀ i n, ‖U_dual i n‖ ≤ primalDualMetricSupNorm U U_dual := by
  rw [primalDualMetricSupNorm_def]
  exact ⟨hα.trans_le (((hU 0).le_opNorm.trans (norm_le_primalDualStepNorm _ _)).trans
      (le_ciSup hU_bdd 0)),
    fun n ↦ (norm_le_primalDualStepNorm _ _).trans (le_ciSup hU_bdd n),
    fun i n ↦ (norm_dual_le_primalDualStepNorm _ _ i).trans (le_ciSup hU_bdd n)⟩

/-- Convergence of the decoupled variable-metric primal-dual monotone inclusion solver in exact
supremum form $\mu = \sup_{n \in \mathbb{N}} \{\|U_n\|, \|U_{1,n}\|, \dots, \|U_{m,n}\|\} < \infty$.
-/
theorem primalDualInclusion_convergence [Nontrivial H] {z : H} {A : H → Set H}
    (hA : IsMaximalMonotone A) {B : ∀ i, G i → Set (G i)} (hB : ∀ i, IsMaximalMonotone (B i))
    {L : ∀ i, H →L[ℝ] G i} {r : ∀ i, G i} {v₀ : ℝ} (hv₀ : 0 < v₀) {C : H → H}
    (hC_mono : IsMonotoneOperator C) (hC_lip : ∀ x y : H, ‖C x - C y‖ ≤ v₀ * ‖x - y‖)
    (hz : z ∈ operatorRange (compositeInclusionOp A B L r C))
    {α : ℝ} (hα : 0 < α)
    {η₀ : ℕ → ℝ} (hη₀_nn : ∀ n, 0 ≤ η₀ n) (hη₀_sum : Summable η₀)
    {η_dual : ∀ _ : ι, ℕ → ℝ} (hηd_nn : ∀ i n, 0 ≤ η_dual i n)
    (hηd_sum : ∀ i, Summable (η_dual i))
    {U : ℕ → H →L[ℝ] H} (hU : ∀ n, InPosSelfAdjointCone α (U n))
    (hU_step : ∀ n, LoewnerLE (U n) ((1 + η₀ n) • U (n + 1)))
    {U_dual : ∀ i, ℕ → G i →L[ℝ] G i} (hUd : ∀ i n, InPosSelfAdjointCone α (U_dual i n))
    (hUd_step : ∀ i n, LoewnerLE (U_dual i n) ((1 + η_dual i n) • U_dual i (n + 1)))
    (hU_bdd : BddAbove (Set.range fun n ↦ primalDualStepNorm (U n) (fun i ↦ U_dual i n)))
    {γ : ℕ → ℝ} {lam : ℝ} (hγ_pos : ∀ n, 0 < γ n) (hγ_le : ∀ n, γ n ≤ lam)
    (hlam : lam < 1 / (Real.sqrt 10 * primalDualMetricSupNorm U U_dual * primalDualBeta v₀ L))
    (hγ_liminf : 0 < Filter.liminf γ atTop)
    {a1 b1 c1 : ℕ → H} (ha1 : Summable (fun n ↦ ‖a1 n‖)) (hb1 : Summable (fun n ↦ ‖b1 n‖))
    (hc1 : Summable (fun n ↦ ‖c1 n‖))
    {a2 b2 c2 : ∀ i, ℕ → G i} (ha2 : ∀ i, Summable (fun n ↦ ‖a2 i n‖))
    (hb2 : ∀ i, Summable (fun n ↦ ‖b2 i n‖)) (hc2 : ∀ i, Summable (fun n ↦ ‖c2 i n‖))
    (x₀ : H) (v₀_init : PiLp 2 G) (p1_init : H) (p2_init : PiLp 2 G) :
    let x := primalDualInclusionX z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
      x₀ v₀_init p1_init p2_init
    let v := primalDualInclusionV z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
      x₀ v₀_init p1_init p2_init
    let p1 := primalDualInclusionP1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
      x₀ v₀_init p1_init p2_init
    let p2 := primalDualInclusionP2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
      x₀ v₀_init p1_init p2_init
    (Summable (fun n ↦ ‖x n - p1 n‖ ^ 2) ∧ ∀ i, Summable (fun n ↦ ‖v n i - p2 n i‖ ^ 2)) ∧
      ∃ (x_bar : H) (v_bar : PiLp 2 G),
        IsPrimalInclusionSol z A B L r C x_bar ∧ IsDualInclusionSol z A B L r C v_bar ∧
        (Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ H (p1 n)) atTop (𝓝 (toWeakSpace ℝ H x_bar))) ∧
        ∀ i, Tendsto (fun n ↦ toWeakSpace ℝ (G i) (v n i)) atTop
              (𝓝 (toWeakSpace ℝ (G i) (v_bar i))) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ (G i) (p2 n i)) atTop
            (𝓝 (toWeakSpace ℝ (G i) (v_bar i))) := by
  obtain ⟨hμ_pos, hU_le, hUd_le⟩ := primalDualMetricSupNorm_pos_and_le hα hU hU_bdd
  obtain ⟨hsums, x_bar, v_bar, hp, hd, -, hw1, hw2⟩ :=
    primalDualInclusion_convergence_of_opNorm_le hA hB hv₀ hC_mono hC_lip hz hα hμ_pos
      hη₀_nn hη₀_sum hηd_nn hηd_sum hU hU_le hU_step hUd hUd_le hUd_step
      hγ_pos hγ_le hlam hγ_liminf ha1 hb1 hc1 ha2 hb2 hc2 x₀ v₀_init p1_init p2_init
  exact ⟨hsums, x_bar, v_bar, hp, hd, hw1, hw2⟩

/-- Error-free convergence of the decoupled variable-metric primal-dual monotone inclusion solver
under the relaxed step-size ceiling $\lambda < (2 \mu \beta)^{-1}$ (`a1 = b1 = c1 = 0`,
`a2 = b2 = c2 = 0`). -/
theorem primalDualInclusion_errorFree_convergence_of_opNorm_le {z : H} {A : H → Set H}
    (hA : IsMaximalMonotone A) {B : ∀ i, G i → Set (G i)} (hB : ∀ i, IsMaximalMonotone (B i))
    {L : ∀ i, H →L[ℝ] G i} {r : ∀ i, G i} {v₀ : ℝ} (hv₀ : 0 < v₀) {C : H → H}
    (hC_mono : IsMonotoneOperator C) (hC_lip : ∀ x y : H, ‖C x - C y‖ ≤ v₀ * ‖x - y‖)
    (hz : z ∈ operatorRange (compositeInclusionOp A B L r C))
    {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ)
    {η₀ : ℕ → ℝ} (hη₀_nn : ∀ n, 0 ≤ η₀ n) (hη₀_sum : Summable η₀)
    {η_dual : ∀ _ : ι, ℕ → ℝ} (hηd_nn : ∀ i n, 0 ≤ η_dual i n)
    (hηd_sum : ∀ i, Summable (η_dual i))
    {U : ℕ → H →L[ℝ] H} (hU : ∀ n, InPosSelfAdjointCone α (U n)) (hU_norm : ∀ n, ‖U n‖ ≤ μ)
    (hU_step : ∀ n, LoewnerLE (U n) ((1 + η₀ n) • U (n + 1)))
    {U_dual : ∀ i, ℕ → G i →L[ℝ] G i} (hUd : ∀ i n, InPosSelfAdjointCone α (U_dual i n))
    (hUd_norm : ∀ i n, ‖U_dual i n‖ ≤ μ)
    (hUd_step : ∀ i n, LoewnerLE (U_dual i n) ((1 + η_dual i n) • U_dual i (n + 1)))
    {γ : ℕ → ℝ} {lam : ℝ} (hγ_pos : ∀ n, 0 < γ n) (hγ_le : ∀ n, γ n ≤ lam)
    (hlam : lam < 1 / (2 * μ * primalDualBeta v₀ L)) (hγ_liminf : 0 < Filter.liminf γ atTop)
    (x₀ : H) (v₀_init : PiLp 2 G) (p1_init : H) (p2_init : PiLp 2 G) :
    let x := primalDualInclusionX z A B L r C U U_dual γ 0 0 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) x₀ v₀_init p1_init p2_init
    let v := primalDualInclusionV z A B L r C U U_dual γ 0 0 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) x₀ v₀_init p1_init p2_init
    let p1 := primalDualInclusionP1 z A B L r C U U_dual γ 0 0 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) x₀ v₀_init p1_init p2_init
    let p2 := primalDualInclusionP2 z A B L r C U U_dual γ 0 0 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) x₀ v₀_init p1_init p2_init
    (Summable (fun n ↦ ‖x n - p1 n‖ ^ 2) ∧ ∀ i, Summable (fun n ↦ ‖v n i - p2 n i‖ ^ 2)) ∧
      ∃ (x_bar : H) (v_bar : PiLp 2 G),
        IsPrimalInclusionSol z A B L r C x_bar ∧ IsDualInclusionSol z A B L r C v_bar ∧
        (z - (∑ i, (L i).adjoint (v_bar i)) ∈ opAdd A (ofFun C) x_bar ∧
          ∀ i, v_bar i ∈ B i (L i x_bar - r i)) ∧
        (Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ H (p1 n)) atTop (𝓝 (toWeakSpace ℝ H x_bar))) ∧
        (∀ i, Tendsto (fun n ↦ toWeakSpace ℝ (G i) (v n i)) atTop
              (𝓝 (toWeakSpace ℝ (G i) (v_bar i))) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ (G i) (p2 n i)) atTop
              (𝓝 (toWeakSpace ℝ (G i) (v_bar i)))) := by
  let η : ℕ → ℝ := fun n ↦ Finset.univ.fold max (η₀ n) (fun i ↦ η_dual i n)
  have hη_nn : ∀ n, 0 ≤ η n := fun n ↦ (hη₀_nn n).trans (fold_max_ge_init _ _)
  have hη_sum : Summable η := Summable.of_nonneg_of_le hη_nn
    (fun n ↦ fold_max_le_add_sum (hη₀_nn n) fun i _ ↦ hηd_nn i n)
    (hη₀_sum.add (summable_sum fun i _ ↦ hηd_sum i))
  obtain ⟨⟨hsum_xp, _⟩, xw_bar, hxw_zer, hX_w, hP_w⟩ :=
    tsengEP_errorFree_convergence_of_opNorm_le
      (isMaximalMonotone_primalDualOpA z hA hB r) hα (primalDualBeta_pos hv₀ L) hμ
      (isMonotoneOperator_primalDualOpB L hC_mono) (norm_sub_primalDualOpB_le hv₀.le L hC_lip)
      (nonempty_zeroSet_primalDualOp_of_mem_range hz) hη_nn hη_sum
      (fun n ↦ inPosSelfAdjointCone_primalDualMetricOp (hU n) (fun i ↦ hUd i n))
      (fun n ↦ opNorm_primalDualMetricOp_le hμ.le (hU_norm n) (fun i ↦ hUd_norm i n))
      (fun n ↦ loewnerLE_primalDualMetricOp_step hα.le (hU (n + 1)) (fun i ↦ hUd i (n + 1))
        (hU_step n) (fun i ↦ hUd_step i n))
      hγ_pos hγ_le hlam hγ_liminf
      (WithLp.toLp 2 (x₀, v₀_init)) (WithLp.toLp 2 (p1_init, p2_init))
  have hzero_err : (fun _ : ℕ ↦ (WithLp.toLp 2 ((0 : H), WithLp.toLp 2 fun _ : ι ↦ -(0 : G _)) :
      PrimalDualSpace H G)) = 0 :=
    funext fun _ ↦ WithLp.ofLp_injective 2 (Prod.ext rfl (by ext i; simp))
  have hzero_err' : (fun _ : ℕ ↦ (WithLp.toLp 2 ((0 : H), WithLp.toLp 2 fun _ : ι ↦ (0 : G _)) :
      PrimalDualSpace H G)) = 0 :=
    funext fun _ ↦ WithLp.ofLp_injective 2 (Prod.ext rfl (by ext i; rfl))
  have heq := primalDualInclusion_eq_tsengEP z hA hB L r C hα hU hUd hγ_pos
    0 0 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) x₀ v₀_init p1_init p2_init
  simp only [Pi.zero_apply, hzero_err, hzero_err'] at heq
  exact primalDualInclusion_extract_conclusion (fun n ↦ (heq n).1) (fun n ↦ (heq n).2.2.2.1)
    hsum_xp hxw_zer hX_w hP_w

/-- Error-free convergence of the decoupled variable-metric primal-dual monotone inclusion solver
in supremum form under the relaxed step-size ceiling
$\lambda < (2 (\sup_n \max\{\|U_n\|, \|U_{i,n}\|\}) \beta)^{-1}$. -/
theorem primalDualInclusion_errorFree_convergence [Nontrivial H] {z : H} {A : H → Set H}
    (hA : IsMaximalMonotone A) {B : ∀ i, G i → Set (G i)} (hB : ∀ i, IsMaximalMonotone (B i))
    {L : ∀ i, H →L[ℝ] G i} {r : ∀ i, G i} {v₀ : ℝ} (hv₀ : 0 < v₀) {C : H → H}
    (hC_mono : IsMonotoneOperator C) (hC_lip : ∀ x y : H, ‖C x - C y‖ ≤ v₀ * ‖x - y‖)
    (hz : z ∈ operatorRange (compositeInclusionOp A B L r C))
    {α : ℝ} (hα : 0 < α)
    {η₀ : ℕ → ℝ} (hη₀_nn : ∀ n, 0 ≤ η₀ n) (hη₀_sum : Summable η₀)
    {η_dual : ∀ _ : ι, ℕ → ℝ} (hηd_nn : ∀ i n, 0 ≤ η_dual i n)
    (hηd_sum : ∀ i, Summable (η_dual i))
    {U : ℕ → H →L[ℝ] H} (hU : ∀ n, InPosSelfAdjointCone α (U n))
    (hU_step : ∀ n, LoewnerLE (U n) ((1 + η₀ n) • U (n + 1)))
    {U_dual : ∀ i, ℕ → G i →L[ℝ] G i} (hUd : ∀ i n, InPosSelfAdjointCone α (U_dual i n))
    (hUd_step : ∀ i n, LoewnerLE (U_dual i n) ((1 + η_dual i n) • U_dual i (n + 1)))
    (hU_bdd : BddAbove (Set.range fun n ↦ primalDualStepNorm (U n) (fun i ↦ U_dual i n)))
    {γ : ℕ → ℝ} {lam : ℝ} (hγ_pos : ∀ n, 0 < γ n) (hγ_le : ∀ n, γ n ≤ lam)
    (hlam : lam < 1 / (2 * primalDualMetricSupNorm U U_dual * primalDualBeta v₀ L))
    (hγ_liminf : 0 < Filter.liminf γ atTop)
    (x₀ : H) (v₀_init : PiLp 2 G) (p1_init : H) (p2_init : PiLp 2 G) :
    let x := primalDualInclusionX z A B L r C U U_dual γ 0 0 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) x₀ v₀_init p1_init p2_init
    let v := primalDualInclusionV z A B L r C U U_dual γ 0 0 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) x₀ v₀_init p1_init p2_init
    let p1 := primalDualInclusionP1 z A B L r C U U_dual γ 0 0 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) x₀ v₀_init p1_init p2_init
    let p2 := primalDualInclusionP2 z A B L r C U U_dual γ 0 0 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) x₀ v₀_init p1_init p2_init
    (Summable (fun n ↦ ‖x n - p1 n‖ ^ 2) ∧ ∀ i, Summable (fun n ↦ ‖v n i - p2 n i‖ ^ 2)) ∧
      ∃ (x_bar : H) (v_bar : PiLp 2 G),
        IsPrimalInclusionSol z A B L r C x_bar ∧ IsDualInclusionSol z A B L r C v_bar ∧
        (Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x_bar)) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ H (p1 n)) atTop (𝓝 (toWeakSpace ℝ H x_bar))) ∧
        ∀ i, Tendsto (fun n ↦ toWeakSpace ℝ (G i) (v n i)) atTop
              (𝓝 (toWeakSpace ℝ (G i) (v_bar i))) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ (G i) (p2 n i)) atTop
            (𝓝 (toWeakSpace ℝ (G i) (v_bar i))) := by
  obtain ⟨hμ_pos, hU_le, hUd_le⟩ := primalDualMetricSupNorm_pos_and_le hα hU hU_bdd
  obtain ⟨hsums, x_bar, v_bar, hp, hd, -, hw1, hw2⟩ :=
    primalDualInclusion_errorFree_convergence_of_opNorm_le hA hB hv₀ hC_mono hC_lip hz
      hα hμ_pos hη₀_nn hη₀_sum hηd_nn hηd_sum hU hU_le hU_step hUd hUd_le hUd_step
      hγ_pos hγ_le hlam hγ_liminf x₀ v₀_init p1_init p2_init
  exact ⟨hsums, x_bar, v_bar, hp, hd, hw1, hw2⟩

end MainConvergence

/-! ### Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Non-degenerate intended-domain witness instantiating `primalDualInclusion_convergence` on
$H = \mathbb{R}^2$, $\iota = \mathrm{Fin}\,1$, $G_0 = \mathbb{R}^2$ with non-cocoercive
$C = \mathrm{tsengSkewRot}$, set-valued normal cone $A = N_{\overline{B}(0,1)}$, maximally
monotone $B_0 = \mathrm{Id}$, nonzero coupling $L_0 = \mathrm{Id}$, nonzero shift $r_0 \ne 0$,
variable metrics $U_n, U_{0,n}$, non-constant step sizes $\gamma_n$, and nonzero summable errors. -/
theorem primalDualInclusion_noncocoercive_witness :
    (let H := EuclideanSpace ℝ (Fin 2)
    let G : Fin 1 → Type := fun _ ↦ H
    let e₀ : H := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 1 else 0
    let z : H := -e₀
    let A : H → Set H := VariationalAnalysis.convexNormalCone (Metric.closedBall 0 1)
    let B : ∀ i : Fin 1, G i → Set (G i) := fun _ ↦ ofFun id
    let L : ∀ i : Fin 1, H →L[ℝ] G i := fun _ ↦ ContinuousLinearMap.id ℝ H
    let r : ∀ i : Fin 1, G i := fun _ ↦ e₀
    let C : H → H := tsengSkewRot
    let U : ℕ → H →L[ℝ] H :=
      fun n ↦ (1 + (2⁻¹ : ℝ) ^ (n + 1)) • ContinuousLinearMap.id ℝ H
    let U_dual : ∀ i : Fin 1, ℕ → G i →L[ℝ] G i :=
      fun _ n ↦ (1 + (2⁻¹ : ℝ) ^ (n + 2)) • ContinuousLinearMap.id ℝ H
    let γ : ℕ → ℝ := fun n ↦ 1 / 20 - (1 / 40) * (2⁻¹ : ℝ) ^ n
    let a1 : ℕ → H := fun n ↦ (2⁻¹ : ℝ) ^ n • e₀
    let b1 : ℕ → H := fun n ↦ (2⁻¹ : ℝ) ^ (n + 1) • e₀
    let c1 : ℕ → H := fun n ↦ (2⁻¹ : ℝ) ^ (n + 2) • e₀
    let a2 : ∀ i : Fin 1, ℕ → G i := fun _ n ↦ (2⁻¹ : ℝ) ^ (n + 1) • e₀
    let b2 : ∀ i : Fin 1, ℕ → G i := fun _ n ↦ (2⁻¹ : ℝ) ^ (n + 2) • e₀
    let c2 : ∀ i : Fin 1, ℕ → G i := fun _ n ↦ (2⁻¹ : ℝ) ^ (n + 3) • e₀
    IsMaximalMonotone A ∧ (∀ i, IsMaximalMonotone (B i)) ∧ IsMonotoneOperator C ∧
      (∀ κ > 0, ¬ IsCocoercive κ C) ∧ L 0 ≠ 0 ∧ r 0 ≠ 0 ∧ U 0 ≠ U 1 ∧ U_dual 0 0 ≠ U_dual 0 1 ∧
      a1 0 ≠ 0 ∧ a2 0 0 ≠ 0 ∧
      ∀ (x₀ p1_init : H) (v₀ p2_init : PiLp 2 G),
        let x := primalDualInclusionX z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init
        let v := primalDualInclusionV z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2 x₀ v₀ p1_init p2_init
        let p1 := primalDualInclusionP1 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
          x₀ v₀ p1_init p2_init
        let p2 := primalDualInclusionP2 z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
          x₀ v₀ p1_init p2_init
        (Summable (fun n ↦ ‖x n - p1 n‖ ^ 2) ∧ ∀ i, Summable (fun n ↦ ‖v n i - p2 n i‖ ^ 2)) ∧
          ∃ (x_bar : H) (v_bar : PiLp 2 G),
            IsPrimalInclusionSol z A B L r C x_bar ∧ IsDualInclusionSol z A B L r C v_bar ∧
            IsExistentialDualInclusionSol z A B L r C v_bar ∧
            (Tendsto x atTop (𝓝 x_bar) ∧ Tendsto p1 atTop (𝓝 x_bar)) ∧
            ∀ i, Tendsto (fun n ↦ v n i) atTop (𝓝 (v_bar i)) ∧
              Tendsto (fun n ↦ p2 n i) atTop (𝓝 (v_bar i))) := by
  intro H G e₀ z A B L r C U U_dual γ a1 b1 c1 a2 b2 c2
  have ⟨hA_w, hC_mono, hC_lip, hC_not_coc, _⟩ := tsengEP_noncocoercive_witness
  have hB : ∀ i, IsMaximalMonotone (B i) := fun _ ↦ isMaximalMonotone_ofFun_id
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm
  have hL0 : L 0 ≠ 0 := fun h0 ↦ he₀_ne (by simpa [L] using DFunLike.congr_fun h0 e₀)
  have hU01 : U 0 ≠ U 1 := fun heq ↦ by
    have hv := DFunLike.congr_fun heq e₀
    simp only [U, smul_apply, ContinuousLinearMap.id_apply] at hv
    have hsub : ((1 + (2⁻¹ : ℝ) ^ 1) - (1 + (2⁻¹ : ℝ) ^ 2)) • e₀ = 0 := by
      rw [sub_smul, hv, sub_self]
    exact he₀_ne ((smul_eq_zero.mp hsub).resolve_left (by norm_num))
  have hUd01 : U_dual 0 0 ≠ U_dual 0 1 := fun heq ↦ by
    have hv := DFunLike.congr_fun heq e₀
    simp only [U_dual, smul_apply, ContinuousLinearMap.id_apply] at hv
    have hsub : ((1 + (2⁻¹ : ℝ) ^ 2) - (1 + (2⁻¹ : ℝ) ^ 3)) • e₀ = 0 := by
      rw [sub_smul, hv, sub_self]
    exact he₀_ne ((smul_eq_zero.mp hsub).resolve_left (by norm_num))
  have ha1_0 : a1 0 ≠ 0 := by simpa [a1] using he₀_ne
  have ha2_0 : a2 0 0 ≠ 0 := smul_ne_zero (by norm_num) he₀_ne
  have hz : z ∈ operatorRange (compositeInclusionOp A B L r C) := by
    rw [mem_operatorRange_compositeInclusionOp_iff]
    refine ⟨0, isPrimalInclusionSol_iff.mpr ⟨0, VariationalAnalysis.zero_mem_convexNormalCone
      (Metric.mem_closedBall_self zero_le_one), fun _ ↦ -e₀, fun _ ↦ by simp [B, L, r], ?_⟩⟩
    have hC0 : C 0 = 0 := by ext i; fin_cases i <;> simp [C]
    simp [z, L, hC0, ContinuousLinearMap.adjoint_id]; rfl
  have hgeom : Summable (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) := by
    simpa only [one_div] using summable_geometric_two
  let η₀ : ℕ → ℝ := fun n ↦ (2⁻¹ : ℝ) ^ (n + 1)
  let ηd : ∀ _ : Fin 1, ℕ → ℝ := fun _ n ↦ (2⁻¹ : ℝ) ^ (n + 2)
  have hη₀_sum : Summable η₀ := (hgeom.mul_left 2⁻¹).congr fun n ↦ by
    dsimp only [η₀]; rw [pow_succ, mul_comm]
  have hηd_sum : ∀ i, Summable (ηd i) := fun _ ↦
    (hη₀_sum.comp_injective Nat.succ_injective).congr fun n ↦ rfl
  have hU_cone : ∀ n, InPosSelfAdjointCone 1 (U n) := fun n ↦
    ((inPosSelfAdjointCone_id (H := H)).smul (by positivity)).mono
      (by linarith [show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (n + 1) by positivity])
  have hUd_cone : ∀ i n, InPosSelfAdjointCone 1 (U_dual i n) := fun _ n ↦
    ((inPosSelfAdjointCone_id (H := H)).smul (by positivity)).mono
      (by linarith [show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (n + 2) by positivity])
  have hU_norm : ∀ n, ‖U n‖ ≤ 3 / 2 := fun n ↦ by
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg (by positivity)]
    have hp : (2⁻¹ : ℝ) ^ (n + 1) ≤ (2⁻¹ : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ (Nat.zero_le n))
    norm_num at hp; linarith
  have hUd_norm : ∀ i n, ‖U_dual i n‖ ≤ 3 / 2 := fun _ n ↦ by
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_of_nonneg (by positivity)]
    have hp : (2⁻¹ : ℝ) ^ (n + 2) ≤ (2⁻¹ : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right (Nat.zero_le n) 2)
    norm_num at hp; linarith
  have hU_bdd : BddAbove (Set.range fun n ↦ primalDualStepNorm (U n) (fun i ↦ U_dual i n)) :=
    ⟨3 / 2, by rintro _ ⟨n, rfl⟩; exact primalDualStepNorm_le (hU_norm n) (fun i ↦ hUd_norm i n)⟩
  have hU_step : ∀ n, LoewnerLE (U n) ((1 + η₀ n) • U (n + 1)) := fun n x ↦ by
    simp only [U, η₀, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    have hc : 1 + (2⁻¹ : ℝ) ^ (n + 1) ≤
        (1 + (2⁻¹ : ℝ) ^ (n + 1)) * (1 + (2⁻¹ : ℝ) ^ (n + 1 + 1)) :=
      le_mul_of_one_le_right (by positivity)
        (by linarith [show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (n + 1 + 1) by positivity])
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg ‖x‖)).trans_eq (by ring)
  have hUd_step : ∀ i n, LoewnerLE (U_dual i n) ((1 + ηd i n) • U_dual i (n + 1)) := fun _ n x ↦ by
    change ⟪((1 + (2⁻¹ : ℝ) ^ (n + 2)) • ContinuousLinearMap.id ℝ H) x, x⟫_ℝ ≤
      ⟪((1 + (2⁻¹ : ℝ) ^ (n + 2)) •
        ((1 + (2⁻¹ : ℝ) ^ (n + 1 + 2)) • ContinuousLinearMap.id ℝ H)) x, x⟫_ℝ
    simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    have hc : 1 + (2⁻¹ : ℝ) ^ (n + 2) ≤
        (1 + (2⁻¹ : ℝ) ^ (n + 2)) * (1 + (2⁻¹ : ℝ) ^ (n + 1 + 2)) :=
      le_mul_of_one_le_right (by positivity)
        (by linarith [show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ (n + 1 + 2) by positivity])
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg ‖x‖)).trans_eq (by ring)
  have hγ_pos : ∀ n, 0 < γ n := fun n ↦ by
    dsimp only [γ]; linarith [pow_le_one₀ (a := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) (n := n)]
  have hγ_le : ∀ n, γ n ≤ 1 / 20 := fun n ↦ by
    dsimp only [γ]; linarith [show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ n by positivity]
  have hbeta : primalDualBeta 1 L = 2 := by
    rw [primalDualBeta_def, Fin.sum_univ_one]
    simp only [L, ContinuousLinearMap.norm_id]; norm_num
  have hlam : (1 / 20 : ℝ) <
      1 / (Real.sqrt 10 * primalDualMetricSupNorm U U_dual * primalDualBeta 1 L) := by
    rw [hbeta]
    have hsup_le : primalDualMetricSupNorm U U_dual ≤ 3 / 2 := by
      rw [primalDualMetricSupNorm_def]
      exact ciSup_le fun n ↦ primalDualStepNorm_le (hU_norm n) (fun i ↦ hUd_norm i n)
    have hsup_pos : 0 < primalDualMetricSupNorm U U_dual := by
      rw [primalDualMetricSupNorm_def]
      exact zero_lt_one.trans_le
        (((hU_cone 0).le_opNorm.trans (norm_le_primalDualStepNorm _ _)).trans (le_ciSup hU_bdd 0))
    have hsqrt10 : Real.sqrt 10 < 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  have hγ_liminf : 0 < Filter.liminf γ atTop := by
    have hlim : Tendsto γ atTop (𝓝 (1 / 20 : ℝ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 / 40 : ℝ) * (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).const_mul (1 / 40 : ℝ)
      simpa [γ] using (tendsto_const_nhds (x := (1 / 20 : ℝ))).sub h0
    rw [hlim.liminf_eq]; norm_num
  have ha1_sum : Summable (fun n ↦ ‖a1 n‖) :=
    hgeom.congr fun n ↦ by simp [a1, norm_smul, he₀_norm]
  have hb1_sum : Summable (fun n ↦ ‖b1 n‖) :=
    hη₀_sum.congr fun n ↦ by simp [b1, η₀, norm_smul, he₀_norm]
  have hc1_sum : Summable (fun n ↦ ‖c1 n‖) :=
    (hηd_sum 0).congr fun n ↦ by simp [c1, ηd, norm_smul, he₀_norm]
  have ha2_sum : ∀ i, Summable (fun n ↦ ‖a2 i n‖) := fun _ ↦
    hη₀_sum.congr fun n ↦ by simp [a2, η₀, norm_smul, he₀_norm]
  have hb2_sum : ∀ i, Summable (fun n ↦ ‖b2 i n‖) := fun _ ↦
    (hηd_sum 0).congr fun n ↦ by simp [b2, ηd, norm_smul, he₀_norm]
  have hc2_sum : ∀ i, Summable (fun n ↦ ‖c2 i n‖) := fun _ ↦
    ((hηd_sum 0).comp_injective Nat.succ_injective).congr fun n ↦ by
      simp [c2, ηd, norm_smul, he₀_norm]
  refine ⟨hA_w, hB, hC_mono, hC_not_coc, hL0, he₀_ne, hU01, hUd01, ha1_0, ha2_0,
    fun x₀ p1_init v₀ p2_init ↦ ?_⟩
  obtain ⟨hsums, x_bar, v_bar, hprimal, hdual, ⟨hx_w, hp1_w⟩, hdual_w⟩ :=
    primalDualInclusion_convergence hA_w hB zero_lt_one hC_mono hC_lip hz zero_lt_one
      (fun _ ↦ by positivity) hη₀_sum (fun _ _ ↦ by positivity) hηd_sum
      hU_cone hU_step hUd_cone hUd_step hU_bdd hγ_pos hγ_le hlam hγ_liminf
      ha1_sum hb1_sum hc1_sum ha2_sum hb2_sum hc2_sum x₀ v₀ p1_init p2_init
  exact ⟨hsums, x_bar, v_bar, hprimal, hdual, hdual.toExistential,
    ⟨tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_w,
      tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hp1_w⟩,
    fun i ↦ ⟨tendsto_of_tendsto_toWeakSpace_of_finiteDimensional (hdual_w i).1,
      tendsto_of_tendsto_toWeakSpace_of_finiteDimensional (hdual_w i).2⟩⟩

end NonVacuityWitness

end Papers.arxiv_2207_11107
