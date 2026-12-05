module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sinnu Susan Thomas, Jacopo Palandri, Mohsen
   Lakehal-ayat, Punarjay Chakravarty, Friedrich Wolf-Monheim, Matthew B. Blaschko, "Designing
   MacPherson Suspension Architectures using Bayesian Optimization", arXiv:2206.09022 (v1),
   https://arxiv.org/abs/2206.09022. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09022.ExpectedImprovementTermination

/-!
# Source Discrepancy Counterexamples and MacPherson Suspension Case Study

This module formalizes the genuine-carrier counterexamples documenting the statement discrepancies
in Section 2.3 (Proposition 1 and the strictness remark following Theorem 1) together with the
Section 3 MacPherson suspension generalized-inverse case study of Sinnu Susan Thomas, Jacopo
Palandri, Mohsen Lakehal-ayat, Punarjay Chakravarty, Friedrich Wolf-Monheim, and Matthew B.
Blaschko, *Designing MacPherson Suspension Architectures using Bayesian Optimization*
(`arXiv:2206.09022v1`):

1. **Counterexamples for `README.md#formalization-notes` (Section 2.3)**:
   - `not_satisfiesEICriterion_of_pos_xi` and `not_satisfiesEICriterion_gpPosterior_of_pos_xi`:
     when the exploration shift in Equation (5) satisfies $\xi > \varepsilon > 0$, any noiseless
     interpolating GP posterior with positive definite Gram matrix evaluates to
     $\mathrm{EI}_n(\mathbf{y}_n^+) = \xi > \varepsilon$ at the incumbent best design
     $\mathbf{y}_n^+ \in \mathcal{Y}$, so the termination criterion fails.
   - `macpherson_pos_xi_never_terminates`: concrete Algorithm 1 trajectory on the 3D MacPherson
     hardpoint domain $\mathcal{Y}_{\mathrm{HP}} = [0, 1]^3$ with `squaredExpKernel 1 1` and
     printed exploration shift $\xi = 10^{-2} > \varepsilon = 10^{-3}$ that never satisfies the
     Expected Improvement criterion at any iteration $n \in \mathbb{N}$.
   - `not_satisfiesEICriterion_of_std_lower_bound`: demonstrates the logical gap in the
     monotonicity-only proof argument of Proposition 1 (`main.tex`, lines 238–248).
   - `macpherson_strict_variance_counterexample`: concrete counterexample on
     $\mathcal{Y}_{\mathrm{HP}} = [0, 1]^3$ with `squaredExpKernel 1 1` refuting the literal
     strict-decrease remark following Theorem 1 (`main.tex`, line 227) at a previously observed
     noiseless training site.
2. **Intended-Domain Joint Non-Vacuity Witness (Section 3 MacPherson Suspension Design Problem)**:
   - Compactness of the 3D hardpoint design box
     `macphersonHardpointDomain` $= [0, 1]^3 \subset \mathrm{EuclideanSpace}\,\mathbb{R}\,
     (\mathrm{Fin}\,3)$ (`isCompact_macphersonHardpointDomain`).
   - `macpherson_suspension_joint_nonvacuity_witness`: simultaneously instantiates Theorem 1,
     Section 2.2 generalized-inverse feasibility and infeasibility, Tier-1 residual termination vs.
     non-termination at $\varepsilon = 10^{-3}$ (Equations (16)–(17)), an actual Algorithm 1
     Expected Improvement trajectory, Tier-2 finite-time termination (Proposition 1), and the
     quantitative suboptimality guarantee at termination on $\mathcal{Y}_{\mathrm{HP}} = [0, 1]^3$.

## Main declarations

* `Papers.arxiv_2206_09022.not_satisfiesEICriterion_of_pos_xi`,
  `Papers.arxiv_2206_09022.not_satisfiesEICriterion_gpPosterior_of_pos_xi`,
  `Papers.arxiv_2206_09022.not_satisfiesEICriterion_of_std_lower_bound`
* `Papers.arxiv_2206_09022.macphersonHardpointDomain`,
  `Papers.arxiv_2206_09022.isCompact_macphersonHardpointDomain`
* `Papers.arxiv_2206_09022.macpherson_pos_xi_never_terminates`,
  `Papers.arxiv_2206_09022.macpherson_strict_variance_counterexample`,
  `Papers.arxiv_2206_09022.macpherson_suspension_joint_nonvacuity_witness`

## Source correspondence

* Section 2.3, remark after Theorem 1 (`main.tex`, line 227):
  `macpherson_strict_variance_counterexample`.
* Section 2.3, Proposition 1 (`main.tex`, lines 231–248):
  `not_satisfiesEICriterion_of_pos_xi`, `not_satisfiesEICriterion_gpPosterior_of_pos_xi`,
  `macpherson_pos_xi_never_terminates`, `not_satisfiesEICriterion_of_std_lower_bound`.
* Section 3, Equations (16)–(17) (`main.tex`, lines 253–293):
  `macphersonHardpointDomain`, `isCompact_macphersonHardpointDomain`,
  `macpherson_suspension_joint_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2206_09022

open Filter Matrix MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set WithLp
open scoped BigOperators InnerProductSpace Matrix MatrixOrder NNReal Topology

/-! ### 1. Counterexamples for Proposition 1 Discrepancies -/

section Counterexamples

variable {T : Type*}

/-- **Counterexample 1 to Unqualified Proposition 1 (Positive Exploration Shift
$\xi > \varepsilon$)** (`main.tex`, Section 2.3, Proposition 1, lines 231–248): if the exploration
parameter $\xi$ in Equation (5) satisfies $\varepsilon < \xi$, and there exists a design point
$\mathbf{y}^+ \in \mathcal{Y}$ with $\mu(\mathbf{y}^+) \le f(\mathbf{y}^+)$ and
$\sigma(\mathbf{y}^+) \ge 0$, then $\mathrm{EI}(\mathbf{y}^+) \ge \xi > \varepsilon$, so
`SatisfiesEICriterion` fails. -/
theorem not_satisfiesEICriterion_of_pos_xi
    {fBest ξ ε : ℝ} {μ σ : T → ℝ} {Y : Set T} {yPlus : T}
    (hyPlus : yPlus ∈ Y) (hμ : μ yPlus ≤ fBest) (hσ : 0 ≤ σ yPlus) (hεξ : ε < ξ) :
    ¬ SatisfiesEICriterion fBest ξ μ σ Y ε := by
  intro hsat
  have hle := satisfiesEICriterion_iff.mp hsat yPlus hyPlus
  have hlow := max_le_expectedImprovementAcq fBest ξ μ σ yPlus hσ
  have hξ : ξ ≤ max (-μ yPlus + fBest + ξ) 0 :=
    le_trans (by linarith) (le_max_left _ _)
  linarith

/-- **GP Posterior Counterexample to Proposition 1 with Printed $+\xi$ Sign** (`main.tex`,
Equation (5), line 140, and Proposition 1, lines 231–248): for any noiseless GP posterior
(`gpStepMean`, `gpStepStd`) with positive definite Gram matrix on `gpPrefixSites ySeq n`, whenever
the printed exploration shift satisfies $\varepsilon < \xi$, the incumbent observed design point
$\mathbf{y}_n^+ \in \mathcal{Y}$ satisfies $\hat{f}_n(\mathbf{y}_n^+) = f(\mathbf{y}_n^+)$ and
$\sigma_n(\mathbf{y}_n^+) = 0$, hence $\mathrm{EI}_n(\mathbf{y}_n^+) = \xi > \varepsilon$ and the
Tier-2 termination criterion fails at step $n$. -/
theorem not_satisfiesEICriterion_gpPosterior_of_pos_xi
    {f μ₀ : T → ℝ} {k : T → T → ℝ} {Y : Set T} {ySeq : ℕ → T} {n : ℕ}
    (hy : ∀ m, ySeq m ∈ Y) (hK : (gpGramMatrix k (gpPrefixSites ySeq n)).PosDef)
    {ξ ε : ℝ} (hεξ : ε < ξ) :
    ¬ SatisfiesEICriterion (bestObservedValue f ySeq n) ξ
        (gpStepMean f μ₀ k ySeq n) (gpStepStd k ySeq n) Y ε := by
  obtain ⟨i, hi⟩ := exists_index_bestObservedPoint f ySeq n
  have hmean : gpStepMean f μ₀ k ySeq n (bestObservedPoint f ySeq n) =
      bestObservedValue f ySeq n := by
    rw [← hi, gpStepMean_def]
    have hev := gpPosteriorMean_eval_of_posDef μ₀ hK (fun j ↦ f (ySeq j)) i
    simpa [gpPrefixSites_apply, hi, apply_bestObservedPoint] using hev
  exact not_satisfiesEICriterion_of_pos_xi (bestObservedPoint_mem f hy n) hmean.le
    (by rw [gpStepStd_def]; exact gpPosteriorStd_nonneg _ _ _ _) hεξ

/-- **Proof-Argument Gap in Proposition 1 (Monotonicity Alone Does Not Force Termination)**
(`main.tex`, Section 2.3, lines 238–248): even at $\xi = 0$ with constant surplus
$-\mu_n(\mathbf{y}) + f(\mathbf{y}_n^+) = 0$ and a strictly decreasing predictive standard
deviation sequence $\sigma_n(\mathbf{y}) = \sigma_\infty + (n + 1)^{-1}$ (satisfying every
monotonicity property invoked in the paper's proof on lines 239–248), if
$\sigma_\infty \ge \varepsilon \sqrt{2\pi}$, then $\mathrm{EI}_n(\mathbf{y}) > \varepsilon$ for all
$n \in \mathbb{N}$ and the criterion never holds. -/
theorem not_satisfiesEICriterion_of_std_lower_bound
    {ε σInf : ℝ} (hε : 0 < ε) (hσInf : ε * √(2 * Real.pi) ≤ σInf) :
    let fBest : ℕ → ℝ := fun _ ↦ 0
    let μ : ℕ → ℝ → ℝ := fun _ _ ↦ 0
    let σ : ℕ → ℝ → ℝ := fun n _ ↦ σInf + 1 / ((n : ℝ) + 1)
    (Antitone fun n ↦ -μ n 0 + fBest n + 0) ∧
      StrictAnti (fun n ↦ σ n 0) ∧
      ∀ n : ℕ, ¬ SatisfiesEICriterion (fBest n) 0 (μ n) (σ n) (Set.Icc (0 : ℝ) 1) ε := by
  dsimp only
  refine ⟨fun _ _ _ ↦ le_rfl, ?_, fun n hsat ↦ ?_⟩
  · intro m n hmn
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlt : (m : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right hmn 1
    have hdiv := one_div_lt_one_div_of_lt hm hlt
    linarith
  · have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hle : expectedImprovementAcq 0 0 (fun _ ↦ 0)
        (fun _ ↦ σInf + 1 / ((n : ℝ) + 1)) (0 : ℝ) ≤ ε :=
      satisfiesEICriterion_iff.mp hsat 0 h0_mem
    have hsqrt_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hσInf_pos : 0 < σInf := lt_of_lt_of_le (mul_pos hε hsqrt_pos) hσInf
    have hσ_pos : 0 < σInf + 1 / ((n : ℝ) + 1) := by positivity
    rw [expectedImprovementAcq_def, add_zero,
      expectedImprovement_eq_mul_unitExpectedImprovement hσ_pos 0 0,
      standardizedImprovement_self, unitExpectedImprovement_zero,
      ← div_eq_mul_inv, div_le_iff₀ hsqrt_pos] at hle
    have h1_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

end Counterexamples

/-! ### 2. MacPherson Suspension Domain, Concrete Counterexamples, and Joint Witness -/

section MacPhersonIntendedDomainWitness

/-- Normalized 3D hardpoint coordinate box
$\mathcal{Y}_{\mathrm{HP}} = [0, 1]^3 \subset
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,3)$ representing the normalized coordinates of
a MacPherson suspension hardpoint (such as the Outer Tie Rod Ball in Section 3.1, `main.tex`,
lines 285–290). -/
def macphersonHardpointDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | ∀ i : Fin 3, y i ∈ Set.Icc (0 : ℝ) 1}

/-- Membership characterization for `macphersonHardpointDomain`. -/
@[simp, grind =]
theorem mem_macphersonHardpointDomain_iff {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ macphersonHardpointDomain ↔ ∀ i : Fin 3, y i ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- The normalized 3D MacPherson hardpoint design box $\mathcal{Y}_{\mathrm{HP}} = [0, 1]^3$ is
compact. -/
theorem isCompact_macphersonHardpointDomain : IsCompact macphersonHardpointDomain := by
  have hpi : IsCompact (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have himg : (EuclideanSpace.equiv (Fin 3) ℝ).symm ''
      (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) = macphersonHardpointDomain := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ i
      exact hx i (Set.mem_univ i)
    · intro hy
      refine ⟨fun i ↦ y i, fun i _ ↦ hy i, ?_⟩
      ext i
      rfl
  rw [← himg]
  exact hpi.image (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous

/-- The origin $0 \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,3)$ lies in
`macphersonHardpointDomain`. -/
theorem zero_mem_macphersonHardpointDomain :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ macphersonHardpointDomain :=
  fun _ ↦ ⟨le_rfl, zero_le_one⟩

/-- The unit-diagonal point $(1, 1, 1) \in \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,3)$
lies in `macphersonHardpointDomain`. -/
theorem ones_mem_macphersonHardpointDomain :
    toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ)) ∈ macphersonHardpointDomain :=
  fun _ ↦ ⟨zero_le_one, le_rfl⟩

/-- **Concrete Counterexample to the Strictness Remark Following Theorem 1** (`main.tex`,
Section 2.3, line 227): on the bounded MacPherson hardpoint domain
$\mathcal{Y}_{\mathrm{HP}} = [0, 1]^3$ with the strictly positive definite squared-exponential
kernel `squaredExpKernel 1 1` and distinct designs $y_0 = 0, y_1 = (1, 1, 1)$, the predictive
variance at the previously observed site $y_0$ is already $0$ and does not strictly decrease when
adding $y_1$. -/
theorem macpherson_strict_variance_counterexample :
    let Y := macphersonHardpointDomain
    let k := squaredExpKernel (V := EuclideanSpace ℝ (Fin 3)) 1 1
    let y0 : EuclideanSpace ℝ (Fin 3) := 0
    let y1 : EuclideanSpace ℝ (Fin 3) := toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))
    let yObs2 : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![y0, y1]
    y0 ∈ Y ∧ y1 ∈ Y ∧
      (gpGramMatrix k yObs2).PosDef ∧
      gpPosteriorVar k yObs2 0 y0 = 0 ∧
      gpPosteriorVar k (yObs2 ∘ Fin.castSucc) 0 y0 = 0 ∧
      ¬ (gpPosteriorVar k yObs2 0 y0 < gpPosteriorVar k (yObs2 ∘ Fin.castSucc) 0 y0) := by
  intro Y k y0 y1 yObs2
  have hy0 : y0 ∈ Y := zero_mem_macphersonHardpointDomain
  have hy1 : y1 ∈ Y := ones_mem_macphersonHardpointDomain
  have hne : y0 ≠ y1 := by
    intro h
    have h0 : y0 0 = y1 0 := congrFun (congrArg WithLp.ofLp h) 0
    norm_num [y0, y1] at h0
  have hinj : Function.Injective yObs2 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hne hij)
    · exact False.elim (hne hij.symm)
    · rfl
  have hPosDef : (gpGramMatrix k yObs2).PosDef :=
    posDef_gpGramMatrix_squaredExpKernel zero_lt_one one_ne_zero hinj
  have hPosDef1 : (gpGramMatrix k (yObs2 ∘ Fin.castSucc)).PosDef := by
    have hsub : gpGramMatrix k (yObs2 ∘ Fin.castSucc) =
        (gpGramMatrix k yObs2).submatrix Fin.castSucc Fin.castSucc := by
      ext i j; simp
    rw [hsub]
    exact hPosDef.submatrix (Fin.castSucc_injective 1)
  have hv2 : gpPosteriorVar k yObs2 0 y0 = 0 := by
    simpa [yObs2] using gpPosteriorVar_eval_of_posDef hPosDef (0 : Fin 2)
  have hv1 : gpPosteriorVar k (yObs2 ∘ Fin.castSucc) 0 y0 = 0 := by
    simpa [yObs2] using gpPosteriorVar_eval_of_posDef hPosDef1 (0 : Fin 1)
  exact ⟨hy0, hy1, hPosDef, hv2, hv1, by rw [hv2, hv1]; exact lt_irrefl 0⟩

/-- **Concrete Algorithm 1 Counterexample to Unqualified Proposition 1 with Printed $+\xi$ Sign**
(`main.tex`, Equation (5), line 140, and Proposition 1, lines 231–248): on the compact MacPherson
hardpoint box $\mathcal{Y}_{\mathrm{HP}} = [0, 1]^3$ with `squaredExpKernel 1 1`, zero prior mean,
zero residual objective $f(\mathbf{y}) = \|g(\mathbf{y}) - \mathbf{x}\|^2 = 0$, tolerance
$\varepsilon = 10^{-3}$, and printed exploration parameter $\xi = 10^{-2} > \varepsilon$, there
exists a complete Algorithm 1 Expected Improvement trajectory `IsAlgorithm1EIRun` that never
satisfies `SatisfiesEICriterion` at any iteration $n \in \mathbb{N}$. -/
theorem macpherson_pos_xi_never_terminates :
    let Y := macphersonHardpointDomain
    let k := squaredExpKernel (V := EuclideanSpace ℝ (Fin 3)) 1 1
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 0
    let μ₀ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 0
    let ξ : ℝ := (1 : ℝ) / 100
    let ε : ℝ := (1 : ℝ) / 1000
    ∃ ySeq : ℕ → EuclideanSpace ℝ (Fin 3),
      IsAlgorithm1EIRun f μ₀ k ξ Y 0 ySeq ∧
      ∀ n : ℕ, ¬ SatisfiesEICriterion (bestObservedValue f ySeq n) ξ
        (gpStepMean f μ₀ k ySeq n) (gpStepStd k ySeq n) Y ε := by
  intro Y k f μ₀ ξ ε
  have hk_cont : ContinuousOn (Function.uncurry k) (Y ×ˢ Y) :=
    (continuous_squaredExpKernel_uncurry (V := EuclideanSpace ℝ (Fin 3)) 1 1).continuousOn
  have hyInit : ∀ _ : Fin 1, (0 : EuclideanSpace ℝ (Fin 3)) ∈ Y :=
    fun _ ↦ zero_mem_macphersonHardpointDomain
  obtain ⟨ySeq, _, hrun⟩ := exists_algorithm1EIRun_of_isCompact f ξ
    isCompact_macphersonHardpointDomain ⟨0, zero_mem_macphersonHardpointDomain⟩
    continuousOn_const hk_cont (nInit := 0) (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 3)))
    hyInit (fun a b _ ↦ by fin_cases a; fin_cases b; rfl)
  refine ⟨ySeq, hrun, fun n ↦ ?_⟩
  have hbest : bestObservedValue f ySeq n = 0 := by
    obtain ⟨i, hi⟩ := exists_mem_eq_bestObservedValue f ySeq n
    exact hi.symm
  have hmean : gpStepMean f μ₀ k ySeq n (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
    rw [gpStepMean_def, gpPosteriorMean_apply]
    simp [f, μ₀]
  exact not_satisfiesEICriterion_of_pos_xi zero_mem_macphersonHardpointDomain
    (by rw [hmean, hbest]) (by rw [gpStepStd_def]; exact gpPosteriorStd_nonneg _ _ _ _)
    (by norm_num [ξ, ε])

/-- **Joint Intended-Domain Non-Vacuity Witness for MacPherson Suspension Bayesian Optimization**
(`main.tex`, Sections 2.1–3.1): on the compact 3D MacPherson hardpoint design domain
$\mathcal{Y}_{\mathrm{HP}} = [0, 1]^3 \subset
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,3)$ with 2D bump-steer / roll-steer target
space $\mathcal{X} = \mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,2)$ and
squared-exponential GP covariance kernel $k = \mathrm{squaredExpKernel}\,1\,1$:
1. Two distinct initial hardpoint designs $\mathbf{y}_0, \mathbf{y}_1 \in
   \mathcal{Y}_{\mathrm{HP}}$ yield a strictly positive definite $2 \times 2$ Gram matrix
   $\mathbf{K}_2$.
2. Theorem 1 holds across $\mathbb{R}^3$ with strict predictive
   standard deviation reduction at the newly added hardpoint $\mathbf{y}_1$:
   $0 = \sigma_2(f(\mathbf{y}_1)) < \sigma_1(f(\mathbf{y}_1))$.
3. For the smooth MacPherson forward map
   $g(\mathbf{y}) = (\sqrt{1 - k(\mathbf{y}, 0)}, 0)$ and feasible target
   $\mathbf{x}_{\mathrm{feas}} = (0, 0) \in g(\mathcal{Y}_{\mathrm{HP}})$, the generalized-inverse
   minimizer $\mathbf{y}_0 \in g^\dagger(\mathbf{x}_{\mathrm{feas}})$ achieves zero residual and
   satisfies the Section 3.1 Tier-1 tolerance criterion
   $\|g(\mathbf{y}_0) - \mathbf{x}_{\mathrm{feas}}\|^2 < 10^{-3}$ (Equation (17), line 286).
4. For the infeasible target $\mathbf{x}_{\mathrm{infeas}} = (0, 1) \notin
   g(\mathcal{Y}_{\mathrm{HP}})$ with minimum residual $\ge 1 > 10^{-3}$, the Tier-1 criterion
   never terminates on $\mathcal{Y}_{\mathrm{HP}}$, whereas an actual Algorithm 1 Expected
   Improvement trajectory (`IsAlgorithm1EIRun`, $\xi = 0$) starting from $(\mathbf{y}_0,
   \mathbf{y}_1)$ exists on $\mathcal{Y}_{\mathrm{HP}}$, terminates in finitely many iterations
   under the Tier-2 criterion $\max_{\mathbf{y} \in \mathcal{Y}_{\mathrm{HP}}}
   \mathrm{EI}_N(\mathbf{y}) \le 10^{-3}$ (Proposition 1, Equation (13)), and satisfies the
   quantitative optimality guarantee
   $f(\mathbf{y}_N^+) - \inf_{\mathbf{y} \in \mathcal{Y}_{\mathrm{HP}}} f(\mathbf{y}) \le
   \mathrm{bullEIRatio}(1) \cdot 10^{-3}$. -/
theorem macpherson_suspension_joint_nonvacuity_witness :
    let Y := macphersonHardpointDomain
    let k := squaredExpKernel (V := EuclideanSpace ℝ (Fin 3)) 1 1
    let y0 : EuclideanSpace ℝ (Fin 3) := 0
    let y1 : EuclideanSpace ℝ (Fin 3) := toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))
    let yObs2 : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![y0, y1]
    let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
      fun y ↦ toLp 2 ![√(1 - k y y0), 0]
    let xFeas : EuclideanSpace ℝ (Fin 2) := 0
    let xInfeas : EuclideanSpace ℝ (Fin 2) := toLp 2 ![(0 : ℝ), 1]
    let μ₀ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 2
    let ε : ℝ := (1 : ℝ) / 1000
    (y0 ∈ Y ∧ y1 ∈ Y ∧ y0 ≠ y1) ∧
      (gpGramMatrix k yObs2).PosDef ∧
      (gpPosteriorStd k yObs2 0 y1 < gpPosteriorStd k (yObs2 ∘ Fin.castSucc) 0 y1) ∧
      (∀ y : EuclideanSpace ℝ (Fin 3),
        gpPosteriorStd k yObs2 0 y ≤ gpPosteriorStd k (yObs2 ∘ Fin.castSucc) 0 y) ∧
      (IsGeneralizedInverseSolution g Y xFeas y0 ∧
        SatisfiesResidualCriterion g xFeas ε y0) ∧
      (∀ y ∈ Y, ¬ SatisfiesResidualCriterion g xInfeas ε y) ∧
      (∃ ySeq : ℕ → EuclideanSpace ℝ (Fin 3),
        (∀ i : Fin 2, ySeq i = yObs2 i) ∧
        IsAlgorithm1EIRun (inverseResidualObjective g xInfeas) μ₀ k 0 Y 1 ySeq ∧
        ∃ N ≥ 1,
          SatisfiesEICriterion
            (bestObservedValue (inverseResidualObjective g xInfeas) ySeq N) 0
            (gpStepMean (inverseResidualObjective g xInfeas) μ₀ k ySeq N)
            (gpStepStd k ySeq N) Y ε ∧
          bestObservedValue (inverseResidualObjective g xInfeas) ySeq N -
            sInf (inverseResidualObjective g xInfeas '' Y) ≤ bullEIRatio 1 * ε) := by
  intro Y k y0 y1 yObs2 g xFeas xInfeas μ₀ ε
  have hy0 : y0 ∈ Y := zero_mem_macphersonHardpointDomain
  have hy1 : y1 ∈ Y := ones_mem_macphersonHardpointDomain
  have hne : y0 ≠ y1 := by
    intro h
    have h0 : y0 0 = y1 0 := congrFun (congrArg WithLp.ofLp h) 0
    norm_num [y0, y1] at h0
  have hinj : Function.Injective yObs2 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hne hij)
    · exact False.elim (hne hij.symm)
    · rfl
  have hPosDef : (gpGramMatrix k yObs2).PosDef :=
    posDef_gpGramMatrix_squaredExpKernel zero_lt_one one_ne_zero hinj
  have hk_symm : ∀ a b : EuclideanSpace ℝ (Fin 3), k a b = k b a :=
    squaredExpKernel_comm 1 1
  have hk_cov : IsCovarianceKernel k :=
    isCovarianceKernel_squaredExpKernel (V := EuclideanSpace ℝ (Fin 3)) (lam := 1) (beta := 1)
      zero_le_one one_ne_zero
  have hk_strict : Matrix.IsStrictlyPosDef k :=
    isStrictlyPosDef_squaredExpKernel (V := EuclideanSpace ℝ (Fin 3)) (lam := 1) (beta := 1)
      zero_lt_one one_ne_zero
  have hcomp : yObs2 ∘ TauCeti.finSumUnitEquiv 1 =
      Sum.elim (yObs2 ∘ Fin.castSucc) (fun _ : Unit ↦ y1) := by
    ext (i | _)
    · fin_cases i
      rfl
    · rfl
  have hAug : (gpGramMatrix k
      (Sum.elim (yObs2 ∘ Fin.castSucc) (fun _ : Unit ↦ y1))).PosDef := by
    rw [← hcomp]
    have hsub : gpGramMatrix k (yObs2 ∘ TauCeti.finSumUnitEquiv 1) =
        (gpGramMatrix k yObs2).submatrix (TauCeti.finSumUnitEquiv 1)
          (TauCeti.finSumUnitEquiv 1) := by
      ext i j; simp
    rw [hsub]
    exact hPosDef.submatrix (TauCeti.finSumUnitEquiv 1).injective
  have hStrictVar := gpPosteriorVar_sumElim_lt_self_noiseless hk_symm hAug
  have hStrictStd : gpPosteriorStd k yObs2 0 y1 <
      gpPosteriorStd k (yObs2 ∘ Fin.castSucc) 0 y1 := by
    rw [gpPosteriorStd_apply, gpPosteriorStd_apply,
      gpPosteriorVar_fin_succ_eq_sumElim (n := 1) k yObs2 0 y1]
    change √(gpPosteriorVar k (Sum.elim (yObs2 ∘ Fin.castSucc) (fun _ : Unit ↦ y1)) 0 y1) <
      √(gpPosteriorVar k (yObs2 ∘ Fin.castSucc) 0 y1)
    rw [hStrictVar.1, Real.sqrt_zero, Real.sqrt_pos]
    linarith [hStrictVar.1, hStrictVar.2]
  have hThm1 : ∀ y : EuclideanSpace ℝ (Fin 3),
      gpPosteriorStd k yObs2 0 y ≤ gpPosteriorStd k (yObs2 ∘ Fin.castSucc) 0 y := by
    intro y
    have hPosDef' : (nuggetMatrix (gpGramMatrix k yObs2) ((0 : ℝ) ^ 2)).PosDef := by
      simpa [nuggetMatrix_zero] using hPosDef
    exact gpPosteriorStd_fin_succ_le hk_symm hPosDef' y
  have hk_le_one : ∀ y : EuclideanSpace ℝ (Fin 3), k y y0 ≤ 1 := fun y ↦
    squaredExpKernel_le (V := EuclideanSpace ℝ (Fin 3)) zero_le_one 1 y y0
  have hk_self : k y0 y0 = 1 :=
    squaredExpKernel_self (V := EuclideanSpace ℝ (Fin 3)) 1 1 y0
  have hg0 : g y0 = xFeas := by
    ext i
    fin_cases i
    · simp [g, xFeas, hk_self]
    · rfl
  have hGenInv : IsGeneralizedInverseSolution g Y xFeas y0 := by
    rw [isGeneralizedInverseSolution_iff]
    refine ⟨hy0, fun y _ ↦ ?_⟩
    simp [hg0]
  have hFeasSat : SatisfiesResidualCriterion g xFeas ε y0 := by
    rw [satisfiesResidualCriterion_iff, hg0, sub_self, norm_zero]
    norm_num [ε]
  have hInfeas_eq : ∀ y : EuclideanSpace ℝ (Fin 3),
      inverseResidualObjective g xInfeas y = 2 - k y y0 := by
    intro y
    rw [inverseResidualObjective_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, g, xInfeas, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero, zero_sub, neg_sq, one_pow]
    have hnn : 0 ≤ 1 - k y y0 := sub_nonneg.mpr (hk_le_one y)
    rw [Real.sq_sqrt hnn]
    ring
  have hInfeas : ∀ y ∈ Y, ¬ SatisfiesResidualCriterion g xInfeas ε y := by
    intro y _ hsat
    rw [satisfiesResidualCriterion_iff, ← inverseResidualObjective_def, hInfeas_eq y] at hsat
    have h1 := hk_le_one y
    norm_num [ε] at hsat
    linarith
  have hk_cont : ContinuousOn (Function.uncurry k) (Y ×ˢ Y) :=
    (continuous_squaredExpKernel_uncurry (V := EuclideanSpace ℝ (Fin 3)) 1 1).continuousOn
  have hyObs2_mem : ∀ i : Fin 2, yObs2 i ∈ Y := by
    intro i
    fin_cases i
    · exact hy0
    · exact hy1
  obtain ⟨ySeq, hinit, hrun⟩ := exists_algorithm1EIRun_of_isCompact
    (inverseResidualObjective g xInfeas) (μ₀ := μ₀) (k := k) 0
    isCompact_macphersonHardpointDomain ⟨y0, hy0⟩ continuousOn_const hk_cont
    (nInit := 1) yObs2 hyObs2_mem hinj
  have hpsd : (((1 : ℝ) ^ 2) • TauCeti.positiveDefiniteKernelOperator k -
      RKHS.outerKernel ℝ (fun y ↦ inverseResidualObjective g xInfeas y - μ₀ y)).PosSemidef := by
    refine posSemidef_sub_outerKernel_sum
      (PaperLib.ProbabilityTheory.IsCovarianceKernel.posSemidef hk_cov)
      (fun _ : Fin 1 ↦ y0) (fun _ : Fin 1 ↦ (-1 : ℝ)) ?_ ?_
    · intro z
      simp [hInfeas_eq z, μ₀]
    · simp [hk_self]
  obtain ⟨N, hN, hKN, hsat⟩ := algorithm1_ei_terminates_of_posSemidef hk_cov hk_strict
    isCompact_macphersonHardpointDomain ⟨y0, hy0⟩ continuousOn_const hk_cont
    zero_le_one hpsd le_rfl hrun (ε := ε) (by norm_num [ε])
  have hopt := bestObservedValue_sub_sInf_le_of_satisfiesEICriterion hk_symm ⟨y0, hy0⟩
    zero_le_one hpsd hKN hsat
  exact ⟨⟨hy0, hy1, hne⟩, hPosDef, hStrictStd, hThm1, ⟨hGenInv, hFeasSat⟩, hInfeas,
    ⟨ySeq, hinit, hrun, N, hN, hsat, hopt⟩⟩

end MacPhersonIntendedDomainWitness

end Papers.arxiv_2206_09022
