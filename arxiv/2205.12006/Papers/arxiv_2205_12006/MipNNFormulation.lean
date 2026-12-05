module

/-
Source paper attribution (adapted work):
Justin Dumouchelle, Rahul Patel, Elias B. Khalil, and Merve Bodur, "Neur2SP: Neural Two-Stage
Stochastic Programming," arXiv:2205.12006v2 (2022), https://arxiv.org/abs/2205.12006.
Copyright (c) 2022 Justin Dumouchelle, Rahul Patel, Elias B. Khalil, and Merve Bodur. Licensed
under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties;
see Section 5 disclaimer of warranties).
Modifications: This Lean 4 file is an AI-generated formalization adapted from the source paper.
No endorsement by the original authors or licensor is implied. See README.md.
-/

public import Papers.arxiv_2205_12006.ReluMipEncoding
public import Papers.arxiv_2205_12006.TwoStageProgram

/-!
# Neural-Network-Embedded Mixed-Integer Programming (`MIP-NN`)

Formalizes Sections 4.2 and 4.4 of Justin Dumouchelle, Rahul Patel, Elias B. Khalil, and Merve
Bodur, *Neur2SP: Neural Two-Stage Stochastic Programming* (`arXiv:2205.12006v2`):

1. **Unified `MIP-NN` surrogate formulation**: `Papers.arxiv_2205_12006.MipNNParams` and
   `MipNNSolution` represent the neural-network-embedded mixed-integer program
   for $\Lambda$ embedded network evaluations, unifying the Single-Cut ($\Lambda = 1$) and Multi-Cut
   ($\Lambda = K$) surrogate architectures with objective
   $c^\top x + \sum_{\lambda=1}^\Lambda p_\lambda \beta_\lambda$ (`MipNNParams.mipNNObj`) and
   exact first-stage surrogate objective
   $c^\top x + \sum_{\lambda=1}^\Lambda p_\lambda \Phi([x, \xi_\lambda])$
   (`MipNNParams.surrogateObj`).
2. **Exact ReLU propagation, canonical lifting, and surrogate equivalence**: repaired feasibility
   predicate `MipNNParams.IsMipNNFeasible` across all $\ell + 1$ hidden layers, equivalence with
   layerwise Fischetti–Jo indicator feasibility (`isMipNNFeasible_iff_indicator`), exact forward
   propagation of hidden activations and slacks, canonical lifting `MipNNParams.canonicalLift`,
   equivalence of global minimizers and infimal values between `MIP-NN` and `surrogateObj`,
   epigraph tightness $\beta_\lambda = \Phi([x, \xi_\lambda])$ at positive weights, Weierstrass
   attainment on compact first-stage domains, Big-$M$ equivalence under valid pre-activation
   bounds, and $2\varepsilon$ suboptimality transfer to the extensive form $\mathrm{EF}(K)$.
3. **Auxiliary variable counts and Multi-Cut vs. Single-Cut scaling**: genuine index carriers
   `MipNNBinaryVarIdx`, `MipNNHiddenContVarIdx`, and `MipNNOutputVarIdx` with exact cardinalities
   $\Lambda H$, $2 \Lambda H$, and $\Lambda$ (where $H = \sum_m d_m$) and exact $K$-fold scaling
   between Multi-Cut ($\Lambda = K$) and Single-Cut ($\Lambda = 1$).
4. **Equation (3) layer-index discrepancy counterexamples**: literal printed feasibility predicate
   `MipNNParams.IsLiteralPrintedMipNNFeasible` and concrete non-degenerate counterexamples on
   $\mathcal{X} = [0, 5]^2$ for both one hidden layer and two hidden layers showing that omitting
   the final hidden layer from the indicator, binarity, and nonnegativity constraints renders the
   literal printed program unbounded below while the repaired formulation attains a finite minimum.

## Main declarations

- **Unified `MIP-NN` problem, candidate solutions, and objectives**:
  `Papers.arxiv_2205_12006.MipNNParams`, `Papers.arxiv_2205_12006.MipNNSolution`,
  `Papers.arxiv_2205_12006.MipNNParams.mipNNObj`,
  `Papers.arxiv_2205_12006.MipNNParams.surrogateObj`,
  `Papers.arxiv_2205_12006.continuous_surrogateObj`.
- **Repaired `MIP-NN` feasibility and exact ReLU propagation**:
  `Papers.arxiv_2205_12006.MipNNParams.IsMipNNFeasible`,
  `Papers.arxiv_2205_12006.MipNNParams.feasibleSet`,
  `Papers.arxiv_2205_12006.isMipNNFeasible_iff_indicator`,
  `Papers.arxiv_2205_12006.MipNNParams.IsMipNNFeasible.x_mem_firstStageFeasible`,
  `Papers.arxiv_2205_12006.MipNNParams.IsMipNNFeasible.isIndicatorFeasible`,
  `Papers.arxiv_2205_12006.MipNNParams.IsMipNNFeasible.hHat_eq_evalHidden`,
  `Papers.arxiv_2205_12006.MipNNParams.IsMipNNFeasible.hCheck_eq_relu_neg_preAct`,
  `Papers.arxiv_2205_12006.MipNNParams.IsMipNNFeasible.eval_le_beta`,
  `Papers.arxiv_2205_12006.MipNNParams.IsMipNNFeasible.surrogateObj_le_mipNNObj`.
- **Canonical lift, surrogate equivalence, Big-$M$ equivalence, and `EF(K)` transfer**:
  `Papers.arxiv_2205_12006.MipNNParams.canonicalLift`, `Papers.arxiv_2205_12006.canonicalLift_x`,
  `Papers.arxiv_2205_12006.canonicalLift_beta`,
  `Papers.arxiv_2205_12006.isMipNNFeasible_canonicalLift`,
  `Papers.arxiv_2205_12006.mipNNObj_canonicalLift`,
  `Papers.arxiv_2205_12006.feasibleSet_nonempty_iff`,
  `Papers.arxiv_2205_12006.bddBelow_mipNNObj_iff_bddBelow_surrogateObj`,
  `Papers.arxiv_2205_12006.isMinOn_mipNNObj_iff`,
  `Papers.arxiv_2205_12006.beta_eq_eval_of_isMinOn_mipNNObj`,
  `Papers.arxiv_2205_12006.sInf_mipNNObj_eq_sInf_surrogateObj`,
  `Papers.arxiv_2205_12006.exists_isMinOn_mipNNObj_of_isCompact`,
  `Papers.arxiv_2205_12006.MipNNParams.IsBigMMipNNFeasible`,
  `Papers.arxiv_2205_12006.MipNNParams.bigMFeasibleSet`,
  `Papers.arxiv_2205_12006.MipNNParams.IsBigMMipNNFeasible.isMipNNFeasible`,
  `Papers.arxiv_2205_12006.isBigMMipNNFeasible_iff_of_bounds`,
  `Papers.arxiv_2205_12006.bigMFeasibleSet_eq_feasibleSet_of_bounds`,
  `Papers.arxiv_2205_12006.isMinOn_bigMMipNN_iff_of_bounds`,
  `Papers.arxiv_2205_12006.sInf_bigMMipNN_eq_sInf_surrogateObj_of_bounds`,
  `Papers.arxiv_2205_12006.efValueObj_sub_le_two_mul_of_isMinOn_mipNNObj`,
  `Papers.arxiv_2205_12006.isMinOn_efValueObj_of_isMinOn_mipNNObj`.
- **Auxiliary variable counts and Multi-Cut vs. Single-Cut scaling**:
  `Papers.arxiv_2205_12006.MipNNBinaryVarIdx`, `Papers.arxiv_2205_12006.MipNNHiddenContVarIdx`,
  `Papers.arxiv_2205_12006.MipNNOutputVarIdx`, `Papers.arxiv_2205_12006.MipNNSolution.equivVars`,
  `Papers.arxiv_2205_12006.card_mipNNBinaryVarIdx`,
  `Papers.arxiv_2205_12006.card_mipNNHiddenContVarIdx`,
  `Papers.arxiv_2205_12006.card_mipNNOutputVarIdx`,
  `Papers.arxiv_2205_12006.card_mipNNBinaryVarIdx_multiCut_eq_mul_singleCut`,
  `Papers.arxiv_2205_12006.card_mipNNHiddenContVarIdx_multiCut_eq_mul_singleCut`,
  `Papers.arxiv_2205_12006.card_mipNNOutputVarIdx_multiCut_eq_mul_singleCut`,
  `Papers.arxiv_2205_12006.card_mipNNAuxContVars_multiCut_eq_mul_singleCut`.
- **Equation (3) layer-index discrepancy counterexamples**:
  `Papers.arxiv_2205_12006.MipNNParams.IsLiteralPrintedMipNNFeasible`,
  `Papers.arxiv_2205_12006.MipNNParams.IsMipNNFeasible.isLiteralPrintedMipNNFeasible`,
  `Papers.arxiv_2205_12006.literal_eq3_unbounded_below_one_hidden_layer`,
  `Papers.arxiv_2205_12006.literal_eq3_unbounded_below_two_hidden_layers`.

## Source correspondence

Corresponds to `sections/04_methodology.tex`
(`\label{sec:methodology_embed}`, lines 97–146, and Section 4.4, lines 178–182, of
`arXiv:2205.12006v2`):
- Unified Single-Cut ($\Lambda = 1$) and Multi-Cut ($\Lambda = K$) `MIP-NN` formulation, Equations
  (3a)–(3i) (`\label{eq:relu_mip}`, `\label{eq:relu_obj}`, `\label{eq:relu_in}`,
  `\label{eq:relu_hl}`, `\label{eq:relu_out}`, `\label{eq:relu_h_z}`, `\label{eq:relu_s_z}`,
  `\label{eq:relu_z}`, `\label{eq:relu_h_s}`, `\label{eq:relu_x}`, lines 100–145): `MipNNParams`,
  `MipNNSolution`, `MipNNParams.mipNNObj`, `MipNNParams.surrogateObj`,
  `MipNNParams.IsMipNNFeasible`, `MipNNParams.feasibleSet`, `isMipNNFeasible_iff_indicator`,
  `MipNNParams.canonicalLift`, `isMinOn_mipNNObj_iff`, `beta_eq_eval_of_isMinOn_mipNNObj`,
  `sInf_mipNNObj_eq_sInf_surrogateObj`, `exists_isMinOn_mipNNObj_of_isCompact`,
  `MipNNParams.IsBigMMipNNFeasible`, `isMinOn_bigMMipNN_iff_of_bounds`,
  `sInf_bigMMipNN_eq_sInf_surrogateObj_of_bounds`,
  `efValueObj_sub_le_two_mul_of_isMinOn_mipNNObj`.
- Auxiliary binary, hidden continuous, and output variable counts ($\Lambda H$, $2\Lambda H$, and
  $\Lambda$, line 120) and $K$-fold Multi-Cut vs. Single-Cut variable scaling (Section 4.4, line
  179): `MipNNBinaryVarIdx`, `MipNNHiddenContVarIdx`, `MipNNOutputVarIdx`, `card_mipNNBinaryVarIdx`,
  `card_mipNNHiddenContVarIdx`, `card_mipNNOutputVarIdx`,
  `card_mipNNBinaryVarIdx_multiCut_eq_mul_singleCut`,
  `card_mipNNHiddenContVarIdx_multiCut_eq_mul_singleCut`,
  `card_mipNNOutputVarIdx_multiCut_eq_mul_singleCut`,
  `card_mipNNAuxContVars_multiCut_eq_mul_singleCut`.

## Formalization Notes

In `sections/04_methodology.tex` (lines 112–114 and Equations (3c)–(3h), lines 130–140 of
`arXiv:2205.12006v2`), three minor indexing discrepancies appear when passing from the $\ell$-layer
notation of Section 2.2 (`02_prelim.tex` line 73, where hidden layers are $h^1, \dots, h^\ell$ and
the scalar output is $\beta = W^\ell h^\ell + b^\ell$) to the embedded MIP (Equation (3)):
1. In Equation (3d) (`\label{eq:relu_out}`, line 131), the scalar output inequality writes
   $\sum_{i=1}^{d_\ell} w_{ij}^\ell \hat h_i^{\ell,\lambda} + b^\ell \le \beta_\lambda$ with an
   unbound subscript $j$ on $w_{ij}^\ell$; since $\beta_\lambda, b^\ell \in \mathbb{R}$ are scalars,
   the output weight is a single row vector in $\mathbb{R}^{d_\ell}$.
2. In Equation (3c) (`\label{eq:relu_hl}`, line 130), quantifying the hidden-layer affine transition
   over $m \in [\ell - 1]$ references an undefined $\hat h^{0,\lambda}$ at $m = 1$ (duplicating
   Equation (3b)) and omits $m = \ell$; the intended inter-hidden transitions run over
   $m \in \{2, \dots, \ell\}$ (`m.castSucc` to `m.succ` for `m : Fin ℓ` in `ReluMLPParams` with
   $\ell + 1$ hidden layers).
3. In lines 112–114 and Equations (3e)–(3h) (`\label{eq:relu_h_z}`–`\label{eq:relu_h_s}`, lines
   133–140), the indicator constraints, binary domain $z_j^{m,\lambda} \in \{0, 1\}$, and
   nonnegativity $\hat h_j^{m,\lambda}, \check h_j^{m,\lambda} \ge 0$ are quantified over
   $m \in [\ell - 1]$ rather than across all hidden layers up to $\hat h^{\ell,\lambda}$ entering
   Equation (3d) (consistent with the variable counts $\Lambda H$ and $2 \Lambda H$ on line 120).
   Omitting the final hidden layer leaves $\hat h^{\ell,\lambda}$ unconstrained in sign and
   complementarity, making the literal printed program unbounded below whenever the output weight
   vector is nonzero; this is witnessed on $\mathcal{X} = [0, 5]^2$ for both single-hidden-layer
   (`ℓ = 0`, matching Appendix E line 326) and two-hidden-layer (`ℓ = 1`) architectures by
   `literal_eq3_unbounded_below_one_hidden_layer` and
   `literal_eq3_unbounded_below_two_hidden_layers`, while `MipNNParams.IsMipNNFeasible` imposes the
   constraints across all $\ell + 1$ hidden layers.
-/

@[expose] public section

open Matrix Optimization

namespace Papers.arxiv_2205_12006

/-! ### 1. Unified `MIP-NN` Problem, Candidate Solutions, and Objectives -/

section ProblemAndObjectives

/-- Parameter bundle for the neural-network-embedded mixed-integer program (`MIP-NN`) with
first-stage dimension `n`, fixed context dimension `dCtx`, prediction count `Λ`, and a scalar-output
ReLU multilayer perceptron having `ℓ + 1` hidden layers of widths `d`. Specializing `Λ = 1` models
the Single-Cut surrogate (where `contexts 0` is the aggregated scenario-set embedding), while
specializing `Λ = K` models the Multi-Cut surrogate (where `contexts k` is the `k`-th scenario
realization). -/
@[ext]
structure MipNNParams (n dCtx Λ ℓ : ℕ) (d : Fin (ℓ + 1) → ℕ) where
  /-- First-stage linear objective cost vector `c : Fin n → ℝ`. -/
  firstStageCost : Fin n → ℝ
  /-- First-stage feasible set `𝒳 ⊆ ℝ^n`. -/
  firstStageFeasible : Set (Fin n → ℝ)
  /-- Scenario or prediction weights `p : Fin Λ → ℝ` in the objective `∑ lam, p lam * beta lam`. -/
  weights : Fin Λ → ℝ
  /-- Fixed context vectors `ξ : Fin Λ → Fin dCtx → ℝ` concatenated with `x` at network input. -/
  contexts : Fin Λ → Fin dCtx → ℝ
  /-- Embedded scalar-output ReLU multilayer perceptron parameters on input `[x, ξ_lam]`. -/
  network : ReluMLPParams (n + dCtx) ℓ d

/-- Candidate decision tuple `(x, hHat, hCheck, z, beta)` for the `MIP-NN` formulation over `n`
first-stage variables, `Λ` embedded network evaluations, and `ℓ + 1` hidden layers of widths `d`. -/
@[ext]
structure MipNNSolution (n Λ ℓ : ℕ) (d : Fin (ℓ + 1) → ℕ) where
  /-- First-stage decision vector `x : Fin n → ℝ`. -/
  x : Fin n → ℝ
  /-- Nonnegative ReLU post-activation variables `\hat h^{m, λ}_j`. -/
  hHat : Fin Λ → (m : Fin (ℓ + 1)) → Fin (d m) → ℝ
  /-- Nonnegative ReLU slack variables `\check h^{m, λ}_j`. -/
  hCheck : Fin Λ → (m : Fin (ℓ + 1)) → Fin (d m) → ℝ
  /-- Binary ReLU indicator variables `z^{m, λ}_j`. -/
  z : Fin Λ → (m : Fin (ℓ + 1)) → Fin (d m) → ℝ
  /-- Scalar epigraph output variables `β : Fin Λ → ℝ`. -/
  beta : Fin Λ → ℝ

variable {n dCtx Λ ℓ : ℕ} {d : Fin (ℓ + 1) → ℕ}

/-- Linear `MIP-NN` objective `c ⬝ᵥ x + ∑ lam, p_lam * β_lam`. -/
def MipNNParams.mipNNObj (M : MipNNParams n dCtx Λ ℓ d) (sol : MipNNSolution n Λ ℓ d) : ℝ :=
  M.firstStageCost ⬝ᵥ sol.x + ∑ lam : Fin Λ, M.weights lam * sol.beta lam

theorem MipNNParams.mipNNObj_def (M : MipNNParams n dCtx Λ ℓ d) (sol : MipNNSolution n Λ ℓ d) :
    M.mipNNObj sol = M.firstStageCost ⬝ᵥ sol.x + ∑ lam : Fin Λ, M.weights lam * sol.beta lam := rfl

/-- Exact neural-surrogate objective `c ⬝ᵥ x + ∑ lam, p_lam * Φ([x, ξ_lam])` on first-stage
decisions `x : Fin n → ℝ`. -/
noncomputable def MipNNParams.surrogateObj (M : MipNNParams n dCtx Λ ℓ d) (x : Fin n → ℝ) : ℝ :=
  M.firstStageCost ⬝ᵥ x +
    ∑ lam : Fin Λ, M.weights lam * M.network.eval (Fin.append x (M.contexts lam))

theorem MipNNParams.surrogateObj_def (M : MipNNParams n dCtx Λ ℓ d) (x : Fin n → ℝ) :
    M.surrogateObj x = M.firstStageCost ⬝ᵥ x +
      ∑ lam : Fin Λ, M.weights lam * M.network.eval (Fin.append x (M.contexts lam)) := rfl

private lemma continuous_fin_append_left {m k : ℕ} (c : Fin k → ℝ) :
    Continuous (fun x : Fin m → ℝ ↦ Fin.append x c) := by
  rw [continuous_pi_iff]; intro i
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
  · simpa only [Fin.append_left] using continuous_apply i₁
  · simpa only [Fin.append_right] using continuous_const

/-- The neural-surrogate first-stage objective `M.surrogateObj` is continuous on `Fin n → ℝ`. -/
@[fun_prop]
theorem continuous_surrogateObj (M : MipNNParams n dCtx Λ ℓ d) : Continuous M.surrogateObj := by
  have hEval : ∀ lam : Fin Λ,
      Continuous (fun x : Fin n → ℝ ↦ M.network.eval (Fin.append x (M.contexts lam))) :=
    fun lam ↦ M.network.continuous_eval.comp (continuous_fin_append_left (M.contexts lam))
  have hEq : M.surrogateObj = fun x ↦ (∑ i : Fin n, M.firstStageCost i * x i) +
      ∑ lam : Fin Λ, M.weights lam * M.network.eval (Fin.append x (M.contexts lam)) := by
    ext x; simp only [MipNNParams.surrogateObj_def, dotProduct]
  rw [hEq]; fun_prop

end ProblemAndObjectives

/-! ### 2. Repaired `MIP-NN` Feasibility and Exact Layerwise ReLU Propagation -/

section FeasibilityAndPropagation

variable {n dCtx Λ ℓ : ℕ} {d : Fin (ℓ + 1) → ℕ}

/-- Repaired `MIP-NN` feasibility predicate across all `ℓ + 1` hidden ReLU layers: input-layer
affine decomposition, inter-hidden-layer affine transitions `m.castSucc → m.succ`, scalar output
epigraph bound, equality-form indicator complementarity, binary integrality, hidden/slack
nonnegativity across all `ℓ + 1` hidden layers, and first-stage feasibility `sol.x ∈ 𝒳`. -/
def MipNNParams.IsMipNNFeasible (M : MipNNParams n dCtx Λ ℓ d)
    (sol : MipNNSolution n Λ ℓ d) : Prop :=
  (∀ (lam : Fin Λ) (j : Fin (d 0)),
    (M.network.inputWeight *ᵥ Fin.append sol.x (M.contexts lam) + M.network.inputBias) j =
      sol.hHat lam 0 j - sol.hCheck lam 0 j) ∧
  (∀ (lam : Fin Λ) (m : Fin ℓ) (j : Fin (d m.succ)),
    (M.network.hiddenWeight m *ᵥ sol.hHat lam m.castSucc + M.network.hiddenBias m) j =
      sol.hHat lam m.succ j - sol.hCheck lam m.succ j) ∧
  (∀ lam : Fin Λ,
    M.network.outputWeight ⬝ᵥ sol.hHat lam (Fin.last ℓ) + M.network.outputBias ≤ sol.beta lam) ∧
  (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)), sol.z lam m j = 1 → sol.hHat lam m j = 0) ∧
  (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)), sol.z lam m j = 0 → sol.hCheck lam m j = 0) ∧
  (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)), IsBinary (sol.z lam m j)) ∧
  (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
    0 ≤ sol.hHat lam m j ∧ 0 ≤ sol.hCheck lam m j) ∧
  sol.x ∈ M.firstStageFeasible

theorem MipNNParams.isMipNNFeasible_def (M : MipNNParams n dCtx Λ ℓ d)
    (sol : MipNNSolution n Λ ℓ d) :
    M.IsMipNNFeasible sol =
      ((∀ (lam : Fin Λ) (j : Fin (d 0)),
          (M.network.inputWeight *ᵥ Fin.append sol.x (M.contexts lam) + M.network.inputBias) j =
            sol.hHat lam 0 j - sol.hCheck lam 0 j) ∧
        (∀ (lam : Fin Λ) (m : Fin ℓ) (j : Fin (d m.succ)),
          (M.network.hiddenWeight m *ᵥ sol.hHat lam m.castSucc + M.network.hiddenBias m) j =
            sol.hHat lam m.succ j - sol.hCheck lam m.succ j) ∧
        (∀ lam : Fin Λ,
          M.network.outputWeight ⬝ᵥ sol.hHat lam (Fin.last ℓ) + M.network.outputBias ≤
            sol.beta lam) ∧
        (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
          sol.z lam m j = 1 → sol.hHat lam m j = 0) ∧
        (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
          sol.z lam m j = 0 → sol.hCheck lam m j = 0) ∧
        (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)), IsBinary (sol.z lam m j)) ∧
        (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
          0 ≤ sol.hHat lam m j ∧ 0 ≤ sol.hCheck lam m j) ∧
        sol.x ∈ M.firstStageFeasible) := rfl

@[simp, grind =]
theorem MipNNParams.isMipNNFeasible_iff {M : MipNNParams n dCtx Λ ℓ d}
    {sol : MipNNSolution n Λ ℓ d} :
    M.IsMipNNFeasible sol ↔
      (∀ (lam : Fin Λ) (j : Fin (d 0)),
        (M.network.inputWeight *ᵥ Fin.append sol.x (M.contexts lam) + M.network.inputBias) j =
          sol.hHat lam 0 j - sol.hCheck lam 0 j) ∧
      (∀ (lam : Fin Λ) (m : Fin ℓ) (j : Fin (d m.succ)),
        (M.network.hiddenWeight m *ᵥ sol.hHat lam m.castSucc + M.network.hiddenBias m) j =
          sol.hHat lam m.succ j - sol.hCheck lam m.succ j) ∧
      (∀ lam : Fin Λ,
        M.network.outputWeight ⬝ᵥ sol.hHat lam (Fin.last ℓ) + M.network.outputBias ≤
          sol.beta lam) ∧
      (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
        sol.z lam m j = 1 → sol.hHat lam m j = 0) ∧
      (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
        sol.z lam m j = 0 → sol.hCheck lam m j = 0) ∧
      (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)), IsBinary (sol.z lam m j)) ∧
      (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
        0 ≤ sol.hHat lam m j ∧ 0 ≤ sol.hCheck lam m j) ∧
      sol.x ∈ M.firstStageFeasible := Iff.rfl

/-- Feasible set `{sol | M.IsMipNNFeasible sol}` of the repaired `MIP-NN` formulation. -/
def MipNNParams.feasibleSet (M : MipNNParams n dCtx Λ ℓ d) : Set (MipNNSolution n Λ ℓ d) :=
  {sol | M.IsMipNNFeasible sol}

theorem MipNNParams.feasibleSet_def (M : MipNNParams n dCtx Λ ℓ d) :
    M.feasibleSet = {sol | M.IsMipNNFeasible sol} := rfl

@[simp, grind =]
theorem MipNNParams.mem_feasibleSet_iff {M : MipNNParams n dCtx Λ ℓ d}
    {sol : MipNNSolution n Λ ℓ d} : sol ∈ M.feasibleSet ↔ M.IsMipNNFeasible sol := Iff.rfl

/-- Equivalence of `MipNNParams.IsMipNNFeasible` with first-stage feasibility, layerwise
Fischetti–Jo indicator feasibility `ReluMLPParams.IsIndicatorFeasible` for each prediction index
`lam : Fin Λ`, and the scalar output epigraph inequalities. -/
theorem isMipNNFeasible_iff_indicator {M : MipNNParams n dCtx Λ ℓ d}
    {sol : MipNNSolution n Λ ℓ d} :
    M.IsMipNNFeasible sol ↔
      sol.x ∈ M.firstStageFeasible ∧
      (∀ lam : Fin Λ, M.network.IsIndicatorFeasible (Fin.append sol.x (M.contexts lam))
        (sol.hHat lam) (sol.hCheck lam) (sol.z lam)) ∧
      (∀ lam : Fin Λ, M.network.outputWeight ⬝ᵥ sol.hHat lam (Fin.last ℓ) +
        M.network.outputBias ≤ sol.beta lam) := by
  rw [MipNNParams.isMipNNFeasible_iff]; constructor
  · rintro ⟨hIn, hHl, hOut, hHz, hSz, hBin, hNonneg, hX⟩
    refine ⟨hX, fun lam ↦ ReluMLPParams.isIndicatorFeasible_iff.mpr ⟨fun j ↦
      isReluIndicatorNeuron_iff_eq_zero.mpr ⟨hIn lam j, hHz lam 0 j, hSz lam 0 j,
        (hNonneg lam 0 j).1, (hNonneg lam 0 j).2, hBin lam 0 j⟩,
      fun m j ↦ isReluIndicatorNeuron_iff_eq_zero.mpr ⟨hHl lam m j, hHz lam m.succ j,
        hSz lam m.succ j, (hNonneg lam m.succ j).1, (hNonneg lam m.succ j).2,
        hBin lam m.succ j⟩⟩, hOut⟩
  · rintro ⟨hX, hInd, hOut⟩
    have h0 := fun lam j ↦ isReluIndicatorNeuron_iff_eq_zero.mp
      ((ReluMLPParams.isIndicatorFeasible_iff.mp (hInd lam)).1 j)
    have hS := fun lam m j ↦ isReluIndicatorNeuron_iff_eq_zero.mp
      ((ReluMLPParams.isIndicatorFeasible_iff.mp (hInd lam)).2 m j)
    refine ⟨fun lam j ↦ (h0 lam j).1, fun lam m j ↦ (hS lam m j).1, hOut,
      fun lam m j ↦ ?_, fun lam m j ↦ ?_, fun lam m j ↦ ?_, fun lam m j ↦ ?_, hX⟩
    · cases m using Fin.cases with | zero => exact (h0 lam j).2.1 | succ m => exact (hS lam m j).2.1
    · cases m using Fin.cases with
      | zero => exact (h0 lam j).2.2.1 | succ m => exact (hS lam m j).2.2.1
    · cases m using Fin.cases with
      | zero => exact (h0 lam j).2.2.2.2.2 | succ m => exact (hS lam m j).2.2.2.2.2
    · cases m using Fin.cases with
      | zero => exact ⟨(h0 lam j).2.2.2.1, (h0 lam j).2.2.2.2.1⟩
      | succ m => exact ⟨(hS lam m j).2.2.2.1, (hS lam m j).2.2.2.2.1⟩

/-- Every `MIP-NN`-feasible candidate has a feasible first-stage decision `sol.x ∈ 𝒳`. -/
theorem MipNNParams.IsMipNNFeasible.x_mem_firstStageFeasible {M : MipNNParams n dCtx Λ ℓ d}
    {sol : MipNNSolution n Λ ℓ d} (h : M.IsMipNNFeasible sol) : sol.x ∈ M.firstStageFeasible :=
  (isMipNNFeasible_iff_indicator.mp h).1

/-- Every `MIP-NN`-feasible candidate satisfies layerwise indicator feasibility for each `lam`. -/
theorem MipNNParams.IsMipNNFeasible.isIndicatorFeasible {M : MipNNParams n dCtx Λ ℓ d}
    {sol : MipNNSolution n Λ ℓ d} (h : M.IsMipNNFeasible sol) (lam : Fin Λ) :
    M.network.IsIndicatorFeasible (Fin.append sol.x (M.contexts lam))
      (sol.hHat lam) (sol.hCheck lam) (sol.z lam) :=
  (isMipNNFeasible_iff_indicator.mp h).2.1 lam

/-- Exact forward hidden propagation: every `MIP-NN`-feasible candidate reproduces the exact ReLU
hidden-layer activations `sol.hHat lam m = M.network.evalHidden [sol.x, ξ_lam] m`. -/
theorem MipNNParams.IsMipNNFeasible.hHat_eq_evalHidden {M : MipNNParams n dCtx Λ ℓ d}
    {sol : MipNNSolution n Λ ℓ d} (h : M.IsMipNNFeasible sol) (lam : Fin Λ) (m : Fin (ℓ + 1)) :
    sol.hHat lam m = M.network.evalHidden (Fin.append sol.x (M.contexts lam)) m :=
  ReluMLPParams.evalHidden_eq_of_isIndicatorFeasible (h.isIndicatorFeasible lam) m

/-- Exact slack propagation: every `MIP-NN`-feasible candidate satisfies
`sol.hCheck lam m j = Real.relu (-(M.network.preAct [sol.x, ξ_lam] m j))`. -/
theorem MipNNParams.IsMipNNFeasible.hCheck_eq_relu_neg_preAct {M : MipNNParams n dCtx Λ ℓ d}
    {sol : MipNNSolution n Λ ℓ d} (h : M.IsMipNNFeasible sol)
    (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)) :
    sol.hCheck lam m j =
      Real.relu (-(M.network.preAct (Fin.append sol.x (M.contexts lam)) m j)) :=
  ReluMLPParams.slack_eq_of_isIndicatorFeasible (h.isIndicatorFeasible lam) m j

/-- Epigraph soundness: every `MIP-NN`-feasible candidate satisfies
`M.network.eval [sol.x, ξ_lam] ≤ sol.beta lam` for all `lam : Fin Λ`. -/
theorem MipNNParams.IsMipNNFeasible.eval_le_beta {M : MipNNParams n dCtx Λ ℓ d}
    {sol : MipNNSolution n Λ ℓ d} (h : M.IsMipNNFeasible sol) (lam : Fin Λ) :
    M.network.eval (Fin.append sol.x (M.contexts lam)) ≤ sol.beta lam := by
  rw [ReluMLPParams.eval_def, ← h.hHat_eq_evalHidden lam (Fin.last ℓ)]
  exact (isMipNNFeasible_iff_indicator.mp h).2.2 lam

/-- Under nonnegative prediction weights `0 ≤ M.weights lam`, the exact neural-surrogate objective
at `sol.x` lower-bounds the `MIP-NN` objective at any feasible candidate `sol`. -/
theorem MipNNParams.IsMipNNFeasible.surrogateObj_le_mipNNObj {M : MipNNParams n dCtx Λ ℓ d}
    {sol : MipNNSolution n Λ ℓ d} (h : M.IsMipNNFeasible sol)
    (hw : ∀ lam : Fin Λ, 0 ≤ M.weights lam) :
    M.surrogateObj sol.x ≤ M.mipNNObj sol := by
  rw [MipNNParams.surrogateObj_def, MipNNParams.mipNNObj_def]
  exact add_le_add (le_refl _)
    (Finset.sum_le_sum fun lam _ ↦ mul_le_mul_of_nonneg_left (h.eval_le_beta lam) (hw lam))

end FeasibilityAndPropagation

/-! ### 3. Canonical Lift, Surrogate Equivalence, Big-$M$ Equivalence, and `EF(K)` Bound -/

section EquivalenceAndOptimality

variable {n dCtx Λ ℓ : ℕ} {d : Fin (ℓ + 1) → ℕ}

/-- Canonical lifting of a first-stage vector `x : Fin n → ℝ` into `MipNNSolution n Λ ℓ d` by
evaluating forward ReLU activations, negated-pre-activation slacks, threshold binary indicators, and
tight scalar network predictions across all `lam : Fin Λ`. -/
noncomputable def MipNNParams.canonicalLift (M : MipNNParams n dCtx Λ ℓ d)
    (x : Fin n → ℝ) : MipNNSolution n Λ ℓ d where
  x := x
  hHat lam := M.network.evalHidden (Fin.append x (M.contexts lam))
  hCheck lam m j := Real.relu (-(M.network.preAct (Fin.append x (M.contexts lam)) m j))
  z lam m j := if 0 ≤ M.network.preAct (Fin.append x (M.contexts lam)) m j then 0 else 1
  beta lam := M.network.eval (Fin.append x (M.contexts lam))

theorem MipNNParams.canonicalLift_def (M : MipNNParams n dCtx Λ ℓ d) (x : Fin n → ℝ) :
    M.canonicalLift x =
      { x := x
        hHat := fun lam ↦ M.network.evalHidden (Fin.append x (M.contexts lam))
        hCheck := fun lam m j ↦ Real.relu (-(M.network.preAct (Fin.append x (M.contexts lam)) m j))
        z := fun lam m j ↦
          if 0 ≤ M.network.preAct (Fin.append x (M.contexts lam)) m j then 0 else 1
        beta := fun lam ↦ M.network.eval (Fin.append x (M.contexts lam)) } := rfl

@[simp, grind =]
theorem canonicalLift_x (M : MipNNParams n dCtx Λ ℓ d) (x : Fin n → ℝ) :
    (M.canonicalLift x).x = x := rfl

@[simp, grind =]
theorem canonicalLift_hHat (M : MipNNParams n dCtx Λ ℓ d) (x : Fin n → ℝ) (lam : Fin Λ) :
    (M.canonicalLift x).hHat lam = M.network.evalHidden (Fin.append x (M.contexts lam)) := rfl

@[simp, grind =]
theorem canonicalLift_hCheck (M : MipNNParams n dCtx Λ ℓ d) (x : Fin n → ℝ)
    (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)) :
    (M.canonicalLift x).hCheck lam m j =
      Real.relu (-(M.network.preAct (Fin.append x (M.contexts lam)) m j)) := rfl

@[simp, grind =]
theorem canonicalLift_z (M : MipNNParams n dCtx Λ ℓ d) (x : Fin n → ℝ)
    (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)) :
    (M.canonicalLift x).z lam m j =
      if 0 ≤ M.network.preAct (Fin.append x (M.contexts lam)) m j then 0 else 1 := rfl

@[simp, grind =]
theorem canonicalLift_beta (M : MipNNParams n dCtx Λ ℓ d) (x : Fin n → ℝ) (lam : Fin Λ) :
    (M.canonicalLift x).beta lam = M.network.eval (Fin.append x (M.contexts lam)) := rfl

private lemma isReluIndicatorNeuron_canonical (a : ℝ) :
    IsReluIndicatorNeuron a (Real.relu a) (Real.relu (-a)) (if 0 ≤ a then 0 else 1) := by
  rw [isReluIndicatorNeuron_iff]; split_ifs with ha
  · exact ⟨(Real.relu_sub_relu_neg a).symm, fun h1 ↦ by norm_num at h1,
      fun _ ↦ (Real.relu_of_nonpos (by linarith)).le, Real.relu_nonneg a,
      Real.relu_nonneg (-a), isBinary_zero⟩
  · push Not at ha
    exact ⟨(Real.relu_sub_relu_neg a).symm, fun _ ↦ (Real.relu_of_nonpos ha.le).le,
      fun h0 ↦ by norm_num at h0, Real.relu_nonneg a, Real.relu_nonneg (-a), isBinary_one⟩

/-- For every feasible first-stage decision `x ∈ M.firstStageFeasible`, `M.canonicalLift x` is
feasible for `MIP-NN`. -/
theorem isMipNNFeasible_canonicalLift {M : MipNNParams n dCtx Λ ℓ d} {x : Fin n → ℝ}
    (hx : x ∈ M.firstStageFeasible) : M.IsMipNNFeasible (M.canonicalLift x) := by
  rw [isMipNNFeasible_iff_indicator]
  refine ⟨hx, fun lam ↦ ReluMLPParams.isIndicatorFeasible_iff.mpr ⟨fun j ↦ ?_, fun m j ↦ ?_⟩,
    fun lam ↦ ?_⟩
  · have hc := isReluIndicatorNeuron_canonical
      (M.network.preAct (Fin.append x (M.contexts lam)) 0 j)
    simp only [canonicalLift_hHat, canonicalLift_hCheck, canonicalLift_z]
    rwa [← M.network.evalHidden_eq_relu_preAct _ 0 j, ReluMLPParams.preAct_zero] at hc
  · have hc := isReluIndicatorNeuron_canonical
      (M.network.preAct (Fin.append x (M.contexts lam)) m.succ j)
    simp only [canonicalLift_hHat, canonicalLift_hCheck, canonicalLift_z]
    rwa [← M.network.evalHidden_eq_relu_preAct _ m.succ j, ReluMLPParams.preAct_succ] at hc
  · simp only [canonicalLift_hHat, canonicalLift_beta, ← ReluMLPParams.eval_def]; exact le_refl _

@[simp, grind =]
theorem mipNNObj_canonicalLift (M : MipNNParams n dCtx Λ ℓ d) (x : Fin n → ℝ) :
    M.mipNNObj (M.canonicalLift x) = M.surrogateObj x := rfl

/-- The `MIP-NN` feasible set is nonempty if and only if `M.firstStageFeasible` is nonempty. -/
theorem feasibleSet_nonempty_iff (M : MipNNParams n dCtx Λ ℓ d) :
    M.feasibleSet.Nonempty ↔ M.firstStageFeasible.Nonempty :=
  ⟨fun ⟨sol, h⟩ ↦ ⟨sol.x, h.x_mem_firstStageFeasible⟩,
    fun ⟨x, hx⟩ ↦ ⟨M.canonicalLift x, isMipNNFeasible_canonicalLift hx⟩⟩

/-- Under nonnegative prediction weights, `M.mipNNObj` is bounded below on `M.feasibleSet` if and
only if `M.surrogateObj` is bounded below on `M.firstStageFeasible`. -/
theorem bddBelow_mipNNObj_iff_bddBelow_surrogateObj {M : MipNNParams n dCtx Λ ℓ d}
    (hw : ∀ lam : Fin Λ, 0 ≤ M.weights lam) :
    BddBelow (M.mipNNObj '' M.feasibleSet) ↔ BddBelow (M.surrogateObj '' M.firstStageFeasible) := by
  constructor
  · rintro ⟨m, hm⟩; refine ⟨m, ?_⟩; rintro _ ⟨x, hx, rfl⟩
    rw [← mipNNObj_canonicalLift M x]
    exact hm ⟨M.canonicalLift x, isMipNNFeasible_canonicalLift hx, rfl⟩
  · rintro ⟨m, hm⟩; refine ⟨m, ?_⟩; rintro _ ⟨sol, hsol, rfl⟩
    exact le_trans (hm ⟨sol.x, hsol.x_mem_firstStageFeasible, rfl⟩)
      (hsol.surrogateObj_le_mipNNObj hw)

/-- Exact characterization of global `MIP-NN` minimizers under nonnegative weights: `sol` is a
global minimizer of `M.mipNNObj` on `M.feasibleSet` if and only if `sol` is `MIP-NN`-feasible,
`sol.x` globally minimizes `M.surrogateObj` on `M.firstStageFeasible`, and `M.mipNNObj sol` equals
`M.surrogateObj sol.x`. -/
theorem isMinOn_mipNNObj_iff {M : MipNNParams n dCtx Λ ℓ d} {sol : MipNNSolution n Λ ℓ d}
    (hw : ∀ lam : Fin Λ, 0 ≤ M.weights lam) :
    (sol ∈ M.feasibleSet ∧ IsMinOn M.mipNNObj M.feasibleSet sol) ↔
      M.IsMipNNFeasible sol ∧ IsMinOn M.surrogateObj M.firstStageFeasible sol.x ∧
        M.mipNNObj sol = M.surrogateObj sol.x := by
  constructor
  · rintro ⟨hFeas, hMin⟩
    have hLeSurr : ∀ x' ∈ M.firstStageFeasible, M.mipNNObj sol ≤ M.surrogateObj x' :=
      fun x' hx' ↦ mipNNObj_canonicalLift M x' ▸ hMin (isMipNNFeasible_canonicalLift hx')
    have hObjEq : M.mipNNObj sol = M.surrogateObj sol.x :=
      le_antisymm (hLeSurr sol.x hFeas.x_mem_firstStageFeasible)
        (hFeas.surrogateObj_le_mipNNObj hw)
    exact ⟨hFeas, isMinOn_iff.mpr fun x' hx' ↦ hObjEq.symm.trans_le (hLeSurr x' hx'), hObjEq⟩
  · rintro ⟨hFeas, hMinX, hObjEq⟩
    refine ⟨hFeas, isMinOn_iff.mpr fun sol' hsol' ↦ ?_⟩
    exact hObjEq.trans_le ((hMinX hsol'.x_mem_firstStageFeasible).trans
      (hsol'.surrogateObj_le_mipNNObj hw))

/-- Epigraph tightness at optimality: at any global `MIP-NN` minimizer `sol` under nonnegative
weights, every prediction index `lam₀` with strictly positive weight `0 < M.weights lam₀` satisfies
`sol.beta lam₀ = M.network.eval [sol.x, ξ_{lam₀}]`. -/
theorem beta_eq_eval_of_isMinOn_mipNNObj {M : MipNNParams n dCtx Λ ℓ d}
    {sol : MipNNSolution n Λ ℓ d} {lam₀ : Fin Λ} (hw : ∀ lam : Fin Λ, 0 ≤ M.weights lam)
    (hFeas : sol ∈ M.feasibleSet) (hMin : IsMinOn M.mipNNObj M.feasibleSet sol)
    (hPos : 0 < M.weights lam₀) :
    sol.beta lam₀ = M.network.eval (Fin.append sol.x (M.contexts lam₀)) := by
  have hObjEq : M.mipNNObj sol = M.surrogateObj sol.x :=
    ((isMinOn_mipNNObj_iff hw).mp ⟨hFeas, hMin⟩).2.2
  have hSumZero : ∑ lam : Fin Λ, M.weights lam *
      (sol.beta lam - M.network.eval (Fin.append sol.x (M.contexts lam))) = 0 := by
    have hSub : M.mipNNObj sol - M.surrogateObj sol.x = 0 := sub_eq_zero.mpr hObjEq
    rw [MipNNParams.mipNNObj_def, MipNNParams.surrogateObj_def, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib] at hSub
    convert hSub using 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_sub _ _ _
  have hNonneg : ∀ lam ∈ (Finset.univ : Finset (Fin Λ)),
      0 ≤ M.weights lam * (sol.beta lam - M.network.eval (Fin.append sol.x (M.contexts lam))) :=
    fun lam _ ↦ mul_nonneg (hw lam) (sub_nonneg.mpr (hFeas.eval_le_beta lam))
  have hTermZero :=
    (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp hSumZero lam₀ (Finset.mem_univ lam₀)
  exact (mul_eq_zero.mp hTermZero).elim (fun hw0 ↦ absurd hw0 hPos.ne') sub_eq_zero.mp

/-- Exact optimal-value equality between `MIP-NN` and the first-stage neural-surrogate problem
under nonemptiness of `𝒳`, nonnegative weights, and boundedness below of `M.surrogateObj` on `𝒳`. -/
theorem sInf_mipNNObj_eq_sInf_surrogateObj {M : MipNNParams n dCtx Λ ℓ d}
    (hNe : M.firstStageFeasible.Nonempty) (hw : ∀ lam : Fin Λ, 0 ≤ M.weights lam)
    (hBdd : BddBelow (M.surrogateObj '' M.firstStageFeasible)) :
    sInf (M.mipNNObj '' M.feasibleSet) = sInf (M.surrogateObj '' M.firstStageFeasible) := by
  have hNeMip : M.feasibleSet.Nonempty := (feasibleSet_nonempty_iff M).mpr hNe
  have hBddMip : BddBelow (M.mipNNObj '' M.feasibleSet) :=
    (bddBelow_mipNNObj_iff_bddBelow_surrogateObj hw).mpr hBdd
  refine le_antisymm (le_csInf (hNe.image _) ?_) (le_csInf (hNeMip.image _) ?_)
  · rintro _ ⟨x, hx, rfl⟩; rw [← mipNNObj_canonicalLift M x]
    exact csInf_le hBddMip ⟨M.canonicalLift x, isMipNNFeasible_canonicalLift hx, rfl⟩
  · rintro _ ⟨sol, hsol, rfl⟩
    exact le_trans (csInf_le hBdd ⟨sol.x, hsol.x_mem_firstStageFeasible, rfl⟩)
      (hsol.surrogateObj_le_mipNNObj hw)

/-- Existence of a global `MIP-NN` minimizer on any nonempty compact first-stage feasible set `𝒳`
under nonnegative prediction weights, despite unboundedness of the epigraph coordinates `beta` in
`M.feasibleSet`. -/
theorem exists_isMinOn_mipNNObj_of_isCompact {M : MipNNParams n dCtx Λ ℓ d}
    (hCompact : IsCompact M.firstStageFeasible) (hNe : M.firstStageFeasible.Nonempty)
    (hw : ∀ lam : Fin Λ, 0 ≤ M.weights lam) :
    ∃ sol ∈ M.feasibleSet, IsMinOn M.mipNNObj M.feasibleSet sol ∧
      IsMinOn M.surrogateObj M.firstStageFeasible sol.x ∧
      M.mipNNObj sol = M.surrogateObj sol.x := by
  obtain ⟨x₀, hx₀, hMinX₀⟩ :=
    hCompact.exists_isMinOn hNe (continuous_surrogateObj M).continuousOn
  have hFeas : M.IsMipNNFeasible (M.canonicalLift x₀) := isMipNNFeasible_canonicalLift hx₀
  exact ⟨M.canonicalLift x₀, hFeas,
    ((isMinOn_mipNNObj_iff hw).mpr ⟨hFeas, hMinX₀, mipNNObj_canonicalLift M x₀⟩).2,
    hMinX₀, mipNNObj_canonicalLift M x₀⟩

/-- Big-$M$ `MIP-NN` feasibility predicate replacing the indicator implications across all `ℓ + 1`
hidden layers with the Fischetti–Jo linear Big-$M$ inequalities
`hHat ≤ MPlus * (1 - z)` and `hCheck ≤ MMinus * z`. -/
def MipNNParams.IsBigMMipNNFeasible (M : MipNNParams n dCtx Λ ℓ d)
    (MMinus MPlus : Fin Λ → (m : Fin (ℓ + 1)) → Fin (d m) → ℝ)
    (sol : MipNNSolution n Λ ℓ d) : Prop :=
  (∀ (lam : Fin Λ) (j : Fin (d 0)),
    (M.network.inputWeight *ᵥ Fin.append sol.x (M.contexts lam) + M.network.inputBias) j =
      sol.hHat lam 0 j - sol.hCheck lam 0 j) ∧
  (∀ (lam : Fin Λ) (m : Fin ℓ) (j : Fin (d m.succ)),
    (M.network.hiddenWeight m *ᵥ sol.hHat lam m.castSucc + M.network.hiddenBias m) j =
      sol.hHat lam m.succ j - sol.hCheck lam m.succ j) ∧
  (∀ lam : Fin Λ,
    M.network.outputWeight ⬝ᵥ sol.hHat lam (Fin.last ℓ) + M.network.outputBias ≤ sol.beta lam) ∧
  (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
    sol.hHat lam m j ≤ MPlus lam m j * (1 - sol.z lam m j)) ∧
  (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
    sol.hCheck lam m j ≤ MMinus lam m j * sol.z lam m j) ∧
  (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)), IsBinary (sol.z lam m j)) ∧
  (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
    0 ≤ sol.hHat lam m j ∧ 0 ≤ sol.hCheck lam m j) ∧
  sol.x ∈ M.firstStageFeasible

theorem MipNNParams.isBigMMipNNFeasible_def (M : MipNNParams n dCtx Λ ℓ d)
    (MMinus MPlus : Fin Λ → (m : Fin (ℓ + 1)) → Fin (d m) → ℝ)
    (sol : MipNNSolution n Λ ℓ d) :
    M.IsBigMMipNNFeasible MMinus MPlus sol =
      ((∀ (lam : Fin Λ) (j : Fin (d 0)),
          (M.network.inputWeight *ᵥ Fin.append sol.x (M.contexts lam) + M.network.inputBias) j =
            sol.hHat lam 0 j - sol.hCheck lam 0 j) ∧
        (∀ (lam : Fin Λ) (m : Fin ℓ) (j : Fin (d m.succ)),
          (M.network.hiddenWeight m *ᵥ sol.hHat lam m.castSucc + M.network.hiddenBias m) j =
            sol.hHat lam m.succ j - sol.hCheck lam m.succ j) ∧
        (∀ lam : Fin Λ,
          M.network.outputWeight ⬝ᵥ sol.hHat lam (Fin.last ℓ) + M.network.outputBias ≤
            sol.beta lam) ∧
        (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
          sol.hHat lam m j ≤ MPlus lam m j * (1 - sol.z lam m j)) ∧
        (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
          sol.hCheck lam m j ≤ MMinus lam m j * sol.z lam m j) ∧
        (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)), IsBinary (sol.z lam m j)) ∧
        (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
          0 ≤ sol.hHat lam m j ∧ 0 ≤ sol.hCheck lam m j) ∧
        sol.x ∈ M.firstStageFeasible) := rfl

@[simp, grind =]
theorem MipNNParams.isBigMMipNNFeasible_iff {M : MipNNParams n dCtx Λ ℓ d}
    {MMinus MPlus : Fin Λ → (m : Fin (ℓ + 1)) → Fin (d m) → ℝ}
    {sol : MipNNSolution n Λ ℓ d} :
    M.IsBigMMipNNFeasible MMinus MPlus sol ↔
      (∀ (lam : Fin Λ) (j : Fin (d 0)),
        (M.network.inputWeight *ᵥ Fin.append sol.x (M.contexts lam) + M.network.inputBias) j =
          sol.hHat lam 0 j - sol.hCheck lam 0 j) ∧
      (∀ (lam : Fin Λ) (m : Fin ℓ) (j : Fin (d m.succ)),
        (M.network.hiddenWeight m *ᵥ sol.hHat lam m.castSucc + M.network.hiddenBias m) j =
          sol.hHat lam m.succ j - sol.hCheck lam m.succ j) ∧
      (∀ lam : Fin Λ,
        M.network.outputWeight ⬝ᵥ sol.hHat lam (Fin.last ℓ) + M.network.outputBias ≤
          sol.beta lam) ∧
      (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
        sol.hHat lam m j ≤ MPlus lam m j * (1 - sol.z lam m j)) ∧
      (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
        sol.hCheck lam m j ≤ MMinus lam m j * sol.z lam m j) ∧
      (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)), IsBinary (sol.z lam m j)) ∧
      (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
        0 ≤ sol.hHat lam m j ∧ 0 ≤ sol.hCheck lam m j) ∧
      sol.x ∈ M.firstStageFeasible := Iff.rfl

/-- Feasible set `{sol | M.IsBigMMipNNFeasible MMinus MPlus sol}` of the Big-$M$ `MIP-NN`
formulation. -/
def MipNNParams.bigMFeasibleSet (M : MipNNParams n dCtx Λ ℓ d)
    (MMinus MPlus : Fin Λ → (m : Fin (ℓ + 1)) → Fin (d m) → ℝ) : Set (MipNNSolution n Λ ℓ d) :=
  {sol | M.IsBigMMipNNFeasible MMinus MPlus sol}

theorem MipNNParams.bigMFeasibleSet_def (M : MipNNParams n dCtx Λ ℓ d)
    (MMinus MPlus : Fin Λ → (m : Fin (ℓ + 1)) → Fin (d m) → ℝ) :
    M.bigMFeasibleSet MMinus MPlus = {sol | M.IsBigMMipNNFeasible MMinus MPlus sol} := rfl

@[simp, grind =]
theorem MipNNParams.mem_bigMFeasibleSet_iff {M : MipNNParams n dCtx Λ ℓ d}
    {MMinus MPlus : Fin Λ → (m : Fin (ℓ + 1)) → Fin (d m) → ℝ}
    {sol : MipNNSolution n Λ ℓ d} :
    sol ∈ M.bigMFeasibleSet MMinus MPlus ↔ M.IsBigMMipNNFeasible MMinus MPlus sol := Iff.rfl

/-- Unconditional Big-$M$ soundness: for arbitrary constants `MMinus` and `MPlus`, every
Big-$M$-feasible `MIP-NN` solution is indicator-feasible (`M.IsMipNNFeasible sol`). -/
theorem MipNNParams.IsBigMMipNNFeasible.isMipNNFeasible {M : MipNNParams n dCtx Λ ℓ d}
    {MMinus MPlus : Fin Λ → (m : Fin (ℓ + 1)) → Fin (d m) → ℝ} {sol : MipNNSolution n Λ ℓ d}
    (h : M.IsBigMMipNNFeasible MMinus MPlus sol) : M.IsMipNNFeasible sol := by
  obtain ⟨hIn, hHl, hOut, hhM, hsM, hBin, hNonneg, hX⟩ := MipNNParams.isBigMMipNNFeasible_iff.mp h
  refine ⟨hIn, hHl, hOut, fun lam m j hz1 ↦ ?_, fun lam m j hz0 ↦ ?_, hBin, hNonneg, hX⟩
  · exact le_antisymm (by simpa [hz1] using hhM lam m j) (hNonneg lam m j).1
  · exact le_antisymm (by simpa [hz0] using hsM lam m j) (hNonneg lam m j).2

/-- Under valid pre-activation bounds `-MMinus ≤ preAct ≤ MPlus` across `x ∈ M.firstStageFeasible`,
Big-$M$ `MIP-NN` feasibility is equivalent solution-by-solution to indicator feasibility. -/
theorem isBigMMipNNFeasible_iff_of_bounds {M : MipNNParams n dCtx Λ ℓ d}
    {MMinus MPlus : Fin Λ → (m : Fin (ℓ + 1)) → Fin (d m) → ℝ} {sol : MipNNSolution n Λ ℓ d}
    (hBounds : ∀ x ∈ M.firstStageFeasible, ∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
      -MMinus lam m j ≤ M.network.preAct (Fin.append x (M.contexts lam)) m j ∧
        M.network.preAct (Fin.append x (M.contexts lam)) m j ≤ MPlus lam m j) :
    M.IsBigMMipNNFeasible MMinus MPlus sol ↔ M.IsMipNNFeasible sol := by
  refine ⟨MipNNParams.IsBigMMipNNFeasible.isMipNNFeasible, fun h ↦ ?_⟩
  obtain ⟨hIn, hHl, hOut, _, _, hBin, hNonneg, hX⟩ := MipNNParams.isMipNNFeasible_iff.mp h
  have hNeuron : ∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
      IsFischettiJoBigMNeuron (MMinus lam m j) (MPlus lam m j)
        (M.network.preAct (Fin.append sol.x (M.contexts lam)) m j)
        (sol.hHat lam m j) (sol.hCheck lam m j) (sol.z lam m j) := by
    intro lam m j
    obtain ⟨hLow, hUp⟩ := hBounds sol.x hX lam m j
    rw [isFischettiJoBigMNeuron_iff_isReluIndicatorNeuron_of_bounds hLow hUp]
    have hInd := ReluMLPParams.isIndicatorFeasible_iff.mp (h.isIndicatorFeasible lam)
    cases m using Fin.cases with
    | zero => simpa only [ReluMLPParams.preAct_zero] using hInd.1 j
    | succ m =>
      have hj := hInd.2 m j; rw [h.hHat_eq_evalHidden lam m.castSucc] at hj
      simpa only [ReluMLPParams.preAct_succ] using hj
  exact ⟨hIn, hHl, hOut,
    fun lam m j ↦ (isFischettiJoBigMNeuron_iff.mp (hNeuron lam m j)).2.1,
    fun lam m j ↦ (isFischettiJoBigMNeuron_iff.mp (hNeuron lam m j)).2.2.1,
    hBin, hNonneg, hX⟩

/-- Under valid pre-activation bounds on `M.firstStageFeasible`, the Big-$M$ feasible set coincides
with `M.feasibleSet`. -/
theorem bigMFeasibleSet_eq_feasibleSet_of_bounds {M : MipNNParams n dCtx Λ ℓ d}
    {MMinus MPlus : Fin Λ → (m : Fin (ℓ + 1)) → Fin (d m) → ℝ}
    (hBounds : ∀ x ∈ M.firstStageFeasible, ∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
      -MMinus lam m j ≤ M.network.preAct (Fin.append x (M.contexts lam)) m j ∧
        M.network.preAct (Fin.append x (M.contexts lam)) m j ≤ MPlus lam m j) :
    M.bigMFeasibleSet MMinus MPlus = M.feasibleSet :=
  Set.ext fun _ ↦ isBigMMipNNFeasible_iff_of_bounds hBounds

/-- Equivalence of global minimizers and optimal objective values between the Big-$M$ `MIP-NN`
formulation and the first-stage neural surrogate under nonnegative weights and valid pre-activation
bounds across `M.firstStageFeasible`. -/
theorem isMinOn_bigMMipNN_iff_of_bounds {M : MipNNParams n dCtx Λ ℓ d}
    {MMinus MPlus : Fin Λ → (m : Fin (ℓ + 1)) → Fin (d m) → ℝ} {sol : MipNNSolution n Λ ℓ d}
    (hw : ∀ lam : Fin Λ, 0 ≤ M.weights lam)
    (hBounds : ∀ x ∈ M.firstStageFeasible, ∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
      -MMinus lam m j ≤ M.network.preAct (Fin.append x (M.contexts lam)) m j ∧
        M.network.preAct (Fin.append x (M.contexts lam)) m j ≤ MPlus lam m j) :
    (sol ∈ M.bigMFeasibleSet MMinus MPlus ∧
        IsMinOn M.mipNNObj (M.bigMFeasibleSet MMinus MPlus) sol) ↔
      M.IsMipNNFeasible sol ∧ IsMinOn M.surrogateObj M.firstStageFeasible sol.x ∧
        M.mipNNObj sol = M.surrogateObj sol.x := by
  rw [bigMFeasibleSet_eq_feasibleSet_of_bounds hBounds]
  exact isMinOn_mipNNObj_iff hw

/-- Infimal objective equivalence between the Big-$M$ `MIP-NN` formulation and the first-stage
neural surrogate under nonemptiness of `𝒳`, nonnegative weights, valid pre-activation bounds, and
boundedness below of `M.surrogateObj` on `𝒳`. -/
theorem sInf_bigMMipNN_eq_sInf_surrogateObj_of_bounds {M : MipNNParams n dCtx Λ ℓ d}
    {MMinus MPlus : Fin Λ → (m : Fin (ℓ + 1)) → Fin (d m) → ℝ}
    (hNe : M.firstStageFeasible.Nonempty) (hw : ∀ lam : Fin Λ, 0 ≤ M.weights lam)
    (hBounds : ∀ x ∈ M.firstStageFeasible, ∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
      -MMinus lam m j ≤ M.network.preAct (Fin.append x (M.contexts lam)) m j ∧
        M.network.preAct (Fin.append x (M.contexts lam)) m j ≤ MPlus lam m j)
    (hBdd : BddBelow (M.surrogateObj '' M.firstStageFeasible)) :
    sInf (M.mipNNObj '' M.bigMFeasibleSet MMinus MPlus) =
      sInf (M.surrogateObj '' M.firstStageFeasible) := by
  rw [bigMFeasibleSet_eq_feasibleSet_of_bounds hBounds]
  exact sInf_mipNNObj_eq_sInf_surrogateObj hNe hw hBdd

/-- Surrogate-to-`EF(K)` suboptimality transfer: if `M.surrogateObj` uniformly approximates the
true `K`-scenario extensive-form objective `P.efValueObj p ξ` within `ε` on `P.firstStageFeasible`,
then any global `MIP-NN` minimizer `sol` produces a feasible first-stage decision `sol.x` whose
true `EF(K)` cost exceeds that of any feasible `xOpt ∈ P.firstStageFeasible` by at most `2 * ε`. -/
theorem efValueObj_sub_le_two_mul_of_isMinOn_mipNNObj {K : ℕ} {Ξ Y : Type*}
    {M : MipNNParams n dCtx Λ ℓ d} {P : TwoStageRecourseModel n Ξ Y}
    {p : Fin K → ℝ} {ξ : Fin K → Ξ} {ε : ℝ} {sol : MipNNSolution n Λ ℓ d} {xOpt : Fin n → ℝ}
    (hFeasEq : M.firstStageFeasible = P.firstStageFeasible)
    (hw : ∀ lam : Fin Λ, 0 ≤ M.weights lam)
    (hApprox : ∀ x ∈ P.firstStageFeasible, |M.surrogateObj x - P.efValueObj p ξ x| ≤ ε)
    (hSolFeas : sol ∈ M.feasibleSet) (hSolMin : IsMinOn M.mipNNObj M.feasibleSet sol)
    (hxOpt : xOpt ∈ P.firstStageFeasible) :
    sol.x ∈ P.firstStageFeasible ∧ P.efValueObj p ξ sol.x - P.efValueObj p ξ xOpt ≤ 2 * ε := by
  obtain ⟨hMipFeas, hMinSurr, _⟩ := (isMinOn_mipNNObj_iff hw).mp ⟨hSolFeas, hSolMin⟩
  have hxSol : sol.x ∈ P.firstStageFeasible := hFeasEq ▸ hMipFeas.x_mem_firstStageFeasible
  have hSurrLe : M.surrogateObj sol.x ≤ M.surrogateObj xOpt := hMinSurr (hFeasEq.symm ▸ hxOpt)
  have hErrSol := (abs_le.mp (hApprox sol.x hxSol)).1
  have hErrOpt := (abs_le.mp (hApprox xOpt hxOpt)).2
  exact ⟨hxSol, by linarith⟩

/-- Exact `EF(K)` optimality of `MIP-NN` when `M.surrogateObj` agrees with `P.efValueObj p ξ` on
`P.firstStageFeasible`: every global `MIP-NN` minimizer `sol` projects to a global `EF(K)`
minimizer `sol.x` attaining the same objective value as any `EF(K)` minimizer `xOpt`. -/
theorem isMinOn_efValueObj_of_isMinOn_mipNNObj {K : ℕ} {Ξ Y : Type*}
    {M : MipNNParams n dCtx Λ ℓ d} {P : TwoStageRecourseModel n Ξ Y}
    {p : Fin K → ℝ} {ξ : Fin K → Ξ} {sol : MipNNSolution n Λ ℓ d} {xOpt : Fin n → ℝ}
    (hFeasEq : M.firstStageFeasible = P.firstStageFeasible)
    (hw : ∀ lam : Fin Λ, 0 ≤ M.weights lam)
    (hExact : ∀ x ∈ P.firstStageFeasible, M.surrogateObj x = P.efValueObj p ξ x)
    (hSolFeas : sol ∈ M.feasibleSet) (hSolMin : IsMinOn M.mipNNObj M.feasibleSet sol)
    (hxOpt : xOpt ∈ P.firstStageFeasible)
    (hxOptMin : IsMinOn (P.efValueObj p ξ) P.firstStageFeasible xOpt) :
    sol.x ∈ P.firstStageFeasible ∧ IsMinOn (P.efValueObj p ξ) P.firstStageFeasible sol.x ∧
      P.efValueObj p ξ sol.x = P.efValueObj p ξ xOpt := by
  have hApprox0 : ∀ x ∈ P.firstStageFeasible, |M.surrogateObj x - P.efValueObj p ξ x| ≤ 0 :=
    fun x hx ↦ by rw [hExact x hx, sub_self, abs_zero]
  have hBound := fun (x' : Fin n → ℝ) (hx' : x' ∈ P.firstStageFeasible) ↦
    efValueObj_sub_le_two_mul_of_isMinOn_mipNNObj hFeasEq hw hApprox0 hSolFeas hSolMin hx'
  have hxSol : sol.x ∈ P.firstStageFeasible := (hBound xOpt hxOpt).1
  have hMinEF : IsMinOn (P.efValueObj p ξ) P.firstStageFeasible sol.x :=
    isMinOn_iff.mpr fun x' hx' ↦ by linarith [(hBound x' hx').2]
  exact ⟨hxSol, hMinEF, le_antisymm (hMinEF hxOpt) (hxOptMin hxSol)⟩

end EquivalenceAndOptimality

/-! ### 4. Auxiliary Variable Counts and Multi-Cut vs. Single-Cut Scaling -/

section VariableScaling

/-- Index carrier `Fin Λ × Σ m, Fin (d m)` of the auxiliary binary indicator variables `z` in
`MipNNSolution n Λ ℓ d`. -/
abbrev MipNNBinaryVarIdx (Λ ℓ : ℕ) (d : Fin (ℓ + 1) → ℕ) : Type :=
  Fin Λ × Σ m : Fin (ℓ + 1), Fin (d m)

/-- Index carrier `Bool × Fin Λ × Σ m, Fin (d m)` of the auxiliary hidden-layer continuous
variables `(hHat, hCheck)` in `MipNNSolution n Λ ℓ d`. -/
abbrev MipNNHiddenContVarIdx (Λ ℓ : ℕ) (d : Fin (ℓ + 1) → ℕ) : Type :=
  Bool × Fin Λ × Σ m : Fin (ℓ + 1), Fin (d m)

/-- Index carrier `Fin Λ` of the auxiliary scalar network output variables `beta` in
`MipNNSolution n Λ ℓ d`. -/
abbrev MipNNOutputVarIdx (Λ : ℕ) : Type := Fin Λ

/-- Canonical coordinate equivalence decomposing `MipNNSolution n Λ ℓ d` into first-stage variables
`Fin n → ℝ`, binary variables `MipNNBinaryVarIdx Λ ℓ d → ℝ`, hidden continuous variables
`MipNNHiddenContVarIdx Λ ℓ d → ℝ`, and output variables `MipNNOutputVarIdx Λ → ℝ`. -/
def MipNNSolution.equivVars {n Λ ℓ : ℕ} {d : Fin (ℓ + 1) → ℕ} :
    MipNNSolution n Λ ℓ d ≃
      (Fin n → ℝ) × (MipNNBinaryVarIdx Λ ℓ d → ℝ) ×
        (MipNNHiddenContVarIdx Λ ℓ d → ℝ) × (MipNNOutputVarIdx Λ → ℝ) where
  toFun sol := (sol.x, fun ⟨lam, m, j⟩ ↦ sol.z lam m j,
    fun ⟨b, lam, m, j⟩ ↦ if b then sol.hHat lam m j else sol.hCheck lam m j, sol.beta)
  invFun v :=
    { x := v.1
      hHat := fun lam m j ↦ v.2.2.1 (true, lam, ⟨m, j⟩)
      hCheck := fun lam m j ↦ v.2.2.1 (false, lam, ⟨m, j⟩)
      z := fun lam m j ↦ v.2.1 (lam, ⟨m, j⟩)
      beta := v.2.2.2 }
  left_inv sol := by ext <;> rfl
  right_inv v := by
    rcases v with ⟨x, z, hc, beta⟩
    refine Prod.ext rfl (Prod.ext (funext fun ⟨lam, m, j⟩ ↦ rfl) (Prod.ext ?_ rfl))
    funext ⟨b, lam, m, j⟩; cases b <;> rfl

@[simp, grind =]
theorem MipNNSolution.equivVars_apply {n Λ ℓ : ℕ} {d : Fin (ℓ + 1) → ℕ}
    (sol : MipNNSolution n Λ ℓ d) :
    MipNNSolution.equivVars sol = (sol.x, fun ⟨lam, m, j⟩ ↦ sol.z lam m j,
      fun ⟨b, lam, m, j⟩ ↦ if b then sol.hHat lam m j else sol.hCheck lam m j, sol.beta) := rfl

@[simp, grind =]
theorem MipNNSolution.equivVars_symm_apply {n Λ ℓ : ℕ} {d : Fin (ℓ + 1) → ℕ}
    (v : (Fin n → ℝ) × (MipNNBinaryVarIdx Λ ℓ d → ℝ) ×
      (MipNNHiddenContVarIdx Λ ℓ d → ℝ) × (MipNNOutputVarIdx Λ → ℝ)) :
    MipNNSolution.equivVars.symm v =
      { x := v.1
        hHat := fun lam m j ↦ v.2.2.1 (true, lam, ⟨m, j⟩)
        hCheck := fun lam m j ↦ v.2.2.1 (false, lam, ⟨m, j⟩)
        z := fun lam m j ↦ v.2.1 (lam, ⟨m, j⟩)
        beta := v.2.2.2 } := rfl

/-- Total count of auxiliary binary indicator variables `z` in `MIP-NN` equals
`Λ * totalHiddenUnits d`. -/
theorem card_mipNNBinaryVarIdx (Λ ℓ : ℕ) (d : Fin (ℓ + 1) → ℕ) :
    Fintype.card (MipNNBinaryVarIdx Λ ℓ d) = Λ * totalHiddenUnits d := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma, totalHiddenUnits_def]
  simp only [Fintype.card_fin]

/-- Total count of auxiliary hidden-layer continuous variables `(hHat, hCheck)` in `MIP-NN` equals
`2 * Λ * totalHiddenUnits d`. -/
theorem card_mipNNHiddenContVarIdx (Λ ℓ : ℕ) (d : Fin (ℓ + 1) → ℕ) :
    Fintype.card (MipNNHiddenContVarIdx Λ ℓ d) = 2 * Λ * totalHiddenUnits d := by
  rw [Fintype.card_prod, Fintype.card_bool, card_mipNNBinaryVarIdx, mul_assoc]

/-- Total count of auxiliary network output variables `beta` in `MIP-NN` equals `Λ`. -/
theorem card_mipNNOutputVarIdx (Λ : ℕ) : Fintype.card (MipNNOutputVarIdx Λ) = Λ :=
  Fintype.card_fin Λ

/-- For `K` scenarios and a shared ReLU hidden-layer architecture `d`, the Multi-Cut `MIP-NN`
embedding (`Λ = K`) introduces `K` times as many binary variables as Single-Cut (`Λ = 1`). -/
theorem card_mipNNBinaryVarIdx_multiCut_eq_mul_singleCut (K ℓ : ℕ) (d : Fin (ℓ + 1) → ℕ) :
    Fintype.card (MipNNBinaryVarIdx K ℓ d) = K * Fintype.card (MipNNBinaryVarIdx 1 ℓ d) := by
  rw [card_mipNNBinaryVarIdx, card_mipNNBinaryVarIdx, one_mul]

/-- For `K` scenarios and a shared ReLU hidden-layer architecture `d`, the Multi-Cut `MIP-NN`
embedding (`Λ = K`) introduces `K` times as many hidden continuous variables `(hHat, hCheck)` as
Single-Cut (`Λ = 1`). -/
theorem card_mipNNHiddenContVarIdx_multiCut_eq_mul_singleCut (K ℓ : ℕ) (d : Fin (ℓ + 1) → ℕ) :
    Fintype.card (MipNNHiddenContVarIdx K ℓ d) =
      K * Fintype.card (MipNNHiddenContVarIdx 1 ℓ d) := by
  rw [card_mipNNHiddenContVarIdx, card_mipNNHiddenContVarIdx]; ring

/-- For `K` scenarios, the Multi-Cut `MIP-NN` embedding (`Λ = K`) introduces `K` times as many
output variables `beta` as Single-Cut (`Λ = 1`). -/
theorem card_mipNNOutputVarIdx_multiCut_eq_mul_singleCut (K : ℕ) :
    Fintype.card (MipNNOutputVarIdx K) = K * Fintype.card (MipNNOutputVarIdx 1) := by
  rw [card_mipNNOutputVarIdx, card_mipNNOutputVarIdx, mul_one]

/-- Combined auxiliary continuous variable count `(hHat, hCheck, beta)` scales by `K` from
Single-Cut (`Λ = 1`) to Multi-Cut (`Λ = K`) for a shared ReLU hidden-layer architecture `d`. -/
theorem card_mipNNAuxContVars_multiCut_eq_mul_singleCut (K ℓ : ℕ) (d : Fin (ℓ + 1) → ℕ) :
    Fintype.card (MipNNHiddenContVarIdx K ℓ d ⊕ MipNNOutputVarIdx K) =
      K * Fintype.card (MipNNHiddenContVarIdx 1 ℓ d ⊕ MipNNOutputVarIdx 1) := by
  rw [Fintype.card_sum, Fintype.card_sum, card_mipNNHiddenContVarIdx, card_mipNNOutputVarIdx,
    card_mipNNHiddenContVarIdx, card_mipNNOutputVarIdx]; ring

end VariableScaling

/-! ### 5. Literal Equation (3) Layer-Index Discrepancy Counterexamples -/

section LiteralEquation3Counterexamples

variable {n dCtx Λ ℓ : ℕ} {d : Fin (ℓ + 1) → ℕ}

/-- Literal printed feasibility predicate corresponding to imposing the indicator implications,
binary integrality, and hidden/slack nonnegativity strictly on layers `m : Fin (ℓ + 1)` with
`m.val + 1 < ℓ + 1` (omitting the final hidden layer `Fin.last ℓ` in the output inequality). -/
def MipNNParams.IsLiteralPrintedMipNNFeasible (M : MipNNParams n dCtx Λ ℓ d)
    (sol : MipNNSolution n Λ ℓ d) : Prop :=
  (∀ (lam : Fin Λ) (j : Fin (d 0)),
    (M.network.inputWeight *ᵥ Fin.append sol.x (M.contexts lam) + M.network.inputBias) j =
      sol.hHat lam 0 j - sol.hCheck lam 0 j) ∧
  (∀ (lam : Fin Λ) (m : Fin ℓ) (j : Fin (d m.succ)),
    (M.network.hiddenWeight m *ᵥ sol.hHat lam m.castSucc + M.network.hiddenBias m) j =
      sol.hHat lam m.succ j - sol.hCheck lam m.succ j) ∧
  (∀ lam : Fin Λ,
    M.network.outputWeight ⬝ᵥ sol.hHat lam (Fin.last ℓ) + M.network.outputBias ≤ sol.beta lam) ∧
  (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
    m.val + 1 < ℓ + 1 → sol.z lam m j = 1 → sol.hHat lam m j = 0) ∧
  (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
    m.val + 1 < ℓ + 1 → sol.z lam m j = 0 → sol.hCheck lam m j = 0) ∧
  (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
    m.val + 1 < ℓ + 1 → IsBinary (sol.z lam m j)) ∧
  (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
    m.val + 1 < ℓ + 1 → 0 ≤ sol.hHat lam m j ∧ 0 ≤ sol.hCheck lam m j) ∧
  sol.x ∈ M.firstStageFeasible

theorem MipNNParams.isLiteralPrintedMipNNFeasible_def (M : MipNNParams n dCtx Λ ℓ d)
    (sol : MipNNSolution n Λ ℓ d) :
    M.IsLiteralPrintedMipNNFeasible sol =
      ((∀ (lam : Fin Λ) (j : Fin (d 0)),
          (M.network.inputWeight *ᵥ Fin.append sol.x (M.contexts lam) + M.network.inputBias) j =
            sol.hHat lam 0 j - sol.hCheck lam 0 j) ∧
        (∀ (lam : Fin Λ) (m : Fin ℓ) (j : Fin (d m.succ)),
          (M.network.hiddenWeight m *ᵥ sol.hHat lam m.castSucc + M.network.hiddenBias m) j =
            sol.hHat lam m.succ j - sol.hCheck lam m.succ j) ∧
        (∀ lam : Fin Λ,
          M.network.outputWeight ⬝ᵥ sol.hHat lam (Fin.last ℓ) + M.network.outputBias ≤
            sol.beta lam) ∧
        (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
          m.val + 1 < ℓ + 1 → sol.z lam m j = 1 → sol.hHat lam m j = 0) ∧
        (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
          m.val + 1 < ℓ + 1 → sol.z lam m j = 0 → sol.hCheck lam m j = 0) ∧
        (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
          m.val + 1 < ℓ + 1 → IsBinary (sol.z lam m j)) ∧
        (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
          m.val + 1 < ℓ + 1 → 0 ≤ sol.hHat lam m j ∧ 0 ≤ sol.hCheck lam m j) ∧
        sol.x ∈ M.firstStageFeasible) := rfl

@[simp, grind =]
theorem MipNNParams.isLiteralPrintedMipNNFeasible_iff {M : MipNNParams n dCtx Λ ℓ d}
    {sol : MipNNSolution n Λ ℓ d} :
    M.IsLiteralPrintedMipNNFeasible sol ↔
      (∀ (lam : Fin Λ) (j : Fin (d 0)),
        (M.network.inputWeight *ᵥ Fin.append sol.x (M.contexts lam) + M.network.inputBias) j =
          sol.hHat lam 0 j - sol.hCheck lam 0 j) ∧
      (∀ (lam : Fin Λ) (m : Fin ℓ) (j : Fin (d m.succ)),
        (M.network.hiddenWeight m *ᵥ sol.hHat lam m.castSucc + M.network.hiddenBias m) j =
          sol.hHat lam m.succ j - sol.hCheck lam m.succ j) ∧
      (∀ lam : Fin Λ,
        M.network.outputWeight ⬝ᵥ sol.hHat lam (Fin.last ℓ) + M.network.outputBias ≤
          sol.beta lam) ∧
      (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
        m.val + 1 < ℓ + 1 → sol.z lam m j = 1 → sol.hHat lam m j = 0) ∧
      (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
        m.val + 1 < ℓ + 1 → sol.z lam m j = 0 → sol.hCheck lam m j = 0) ∧
      (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
        m.val + 1 < ℓ + 1 → IsBinary (sol.z lam m j)) ∧
      (∀ (lam : Fin Λ) (m : Fin (ℓ + 1)) (j : Fin (d m)),
        m.val + 1 < ℓ + 1 → 0 ≤ sol.hHat lam m j ∧ 0 ≤ sol.hCheck lam m j) ∧
      sol.x ∈ M.firstStageFeasible := Iff.rfl

/-- Every repaired `MIP-NN`-feasible candidate also satisfies the relaxed literal printed
constraints `IsLiteralPrintedMipNNFeasible`. -/
theorem MipNNParams.IsMipNNFeasible.isLiteralPrintedMipNNFeasible {M : MipNNParams n dCtx Λ ℓ d}
    {sol : MipNNSolution n Λ ℓ d} (h : M.IsMipNNFeasible sol) :
    M.IsLiteralPrintedMipNNFeasible sol := by
  obtain ⟨hIn, hHl, hOut, hHz, hSz, hBin, hNonneg, hX⟩ := MipNNParams.isMipNNFeasible_iff.mp h
  exact ⟨hIn, hHl, hOut, fun lam m j _ ↦ hHz lam m j, fun lam m j _ ↦ hSz lam m j,
    fun lam m j _ ↦ hBin lam m j, fun lam m j _ ↦ hNonneg lam m j, hX⟩

private lemma isCompact_box_zero_five :
    IsCompact {x : Fin 2 → ℝ | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 5} := by
  have hEq : {x : Fin 2 → ℝ | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 5} =
      Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 5) :=
    Set.ext fun _ ↦ ⟨fun h i _ ↦ h i, fun h i ↦ h i trivial⟩
  rw [hEq]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Single-hidden-layer (`ℓ = 0`, width `2`) counterexample on `𝒳 = [0, 5]^2` with unit weight:
repaired `IsMipNNFeasible` attains a finite global minimum on `M.feasibleSet`, whereas omitting the
final hidden layer in `IsLiteralPrintedMipNNFeasible` renders `M.mipNNObj` unbounded below. -/
theorem literal_eq3_unbounded_below_one_hidden_layer :
    ∃ M : MipNNParams 2 2 1 0 (fun _ ↦ 2),
      M.firstStageFeasible = {x | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 5} ∧
      M.weights = (fun _ ↦ 1) ∧ M.network.outputWeight ≠ 0 ∧
      (∃ sol ∈ M.feasibleSet, IsMinOn M.mipNNObj M.feasibleSet sol) ∧
      ∀ B : ℝ, ∃ sol : MipNNSolution 2 1 0 (fun _ ↦ 2),
        M.IsLiteralPrintedMipNNFeasible sol ∧ M.mipNNObj sol < B := by
  let M : MipNNParams 2 2 1 0 (fun _ ↦ 2) :=
    { firstStageCost := ![1, 1]
      firstStageFeasible := {x | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 5}
      weights := fun _ ↦ 1
      contexts := fun _ ↦ ![1, 2]
      network :=
        { inputWeight := Matrix.of fun _ _ ↦ 1
          inputBias := ![1, -1]
          hiddenWeight := Fin.elim0
          hiddenBias := Fin.elim0
          outputWeight := ![1, 2]
          outputBias := 0 } }
  have hZeroMem : (0 : Fin 2 → ℝ) ∈ M.firstStageFeasible := fun _ ↦ ⟨le_refl 0, by norm_num⟩
  have hOutNe : M.network.outputWeight ≠ 0 := fun h0 ↦ by
    have h00 : M.network.outputWeight 0 = 0 := congrFun h0 0; norm_num [M] at h00
  obtain ⟨solOpt, hOptFeas, hOptMin, _, _⟩ :=
    exists_isMinOn_mipNNObj_of_isCompact (M := M) isCompact_box_zero_five ⟨0, hZeroMem⟩
      (fun _ ↦ by norm_num [M])
  refine ⟨M, rfl, rfl, hOutNe, ⟨solOpt, hOptFeas, hOptMin⟩, fun B ↦ ?_⟩
  let t : ℝ := min B 0 - 1
  let a := M.network.inputWeight *ᵥ Fin.append (0 : Fin 2 → ℝ) (M.contexts 0) + M.network.inputBias
  let sol : MipNNSolution 2 1 0 (fun _ ↦ 2) :=
    { x := 0
      hHat := fun _ _ j ↦ if j = 0 then t else 0
      hCheck := fun _ _ j ↦ (if j = 0 then t else 0) - a j
      z := fun _ _ _ ↦ 0
      beta := fun _ ↦ t }
  refine ⟨sol, MipNNParams.isLiteralPrintedMipNNFeasible_iff.mpr
    ⟨fun lam j ↦ by fin_cases lam; simp only [sol, a]; ring,
      fun _ m ↦ Fin.elim0 m,
      fun lam ↦ by
        fin_cases lam
        simp only [sol, M, dotProduct, Fin.sum_univ_two, Fin.isValue]
        norm_num,
      fun _ m _ hm ↦ by omega, fun _ m _ hm ↦ by omega,
      fun _ m _ hm ↦ by omega, fun _ m _ hm ↦ by omega, hZeroMem⟩, ?_⟩
  have ht : t < B := lt_of_lt_of_le (sub_one_lt _) (min_le_left B 0)
  have hObj : M.mipNNObj sol = t := by simp [MipNNParams.mipNNObj_def, sol, M, dotProduct]
  linarith

/-- Two-hidden-layer (`ℓ = 1`, width `2` per layer) counterexample on `𝒳 = [0, 5]^2` with unit
weight: even when the first hidden layer `m = 0` satisfies all indicator, binarity, and
nonnegativity constraints, omitting the final hidden layer `m = 1` in
`IsLiteralPrintedMipNNFeasible` leaves `M.mipNNObj` unbounded below while repaired `IsMipNNFeasible`
attains a finite global minimum. -/
theorem literal_eq3_unbounded_below_two_hidden_layers :
    ∃ M : MipNNParams 2 2 1 1 (fun _ ↦ 2),
      M.firstStageFeasible = {x | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 5} ∧
      M.weights = (fun _ ↦ 1) ∧ M.network.outputWeight ≠ 0 ∧
      (∃ sol ∈ M.feasibleSet, IsMinOn M.mipNNObj M.feasibleSet sol) ∧
      ∀ B : ℝ, ∃ sol : MipNNSolution 2 1 1 (fun _ ↦ 2),
        M.IsLiteralPrintedMipNNFeasible sol ∧ M.mipNNObj sol < B := by
  let M : MipNNParams 2 2 1 1 (fun _ ↦ 2) :=
    { firstStageCost := ![1, 1]
      firstStageFeasible := {x | ∀ i : Fin 2, x i ∈ Set.Icc (0 : ℝ) 5}
      weights := fun _ ↦ 1
      contexts := fun _ ↦ ![1, 2]
      network :=
        { inputWeight := Matrix.of fun j i ↦
            if j = 0 then (if i = 0 then 1 else 0) else (if i = 1 then 1 else 0)
          inputBias := ![1, -1]
          hiddenWeight := fun _ ↦ Matrix.of fun j i ↦ if j = i then 1 else -1
          hiddenBias := fun _ ↦ ![0, 1]
          outputWeight := ![1, 2]
          outputBias := 0 } }
  have hZeroMem : (0 : Fin 2 → ℝ) ∈ M.firstStageFeasible := fun _ ↦ ⟨le_refl 0, by norm_num⟩
  have hOutNe : M.network.outputWeight ≠ 0 := fun h0 ↦ by
    have h00 : M.network.outputWeight 0 = 0 := congrFun h0 0; norm_num [M] at h00
  obtain ⟨solOpt, hOptFeas, hOptMin, _, _⟩ :=
    exists_isMinOn_mipNNObj_of_isCompact (M := M) isCompact_box_zero_five ⟨0, hZeroMem⟩
      (fun _ ↦ by norm_num [M])
  refine ⟨M, rfl, rfl, hOutNe, ⟨solOpt, hOptFeas, hOptMin⟩, fun B ↦ ?_⟩
  let base := M.canonicalLift 0
  obtain ⟨hBaseIn, _, _, hBaseHz, hBaseSz, hBaseBin, hBaseNonneg, _⟩ :=
    MipNNParams.isMipNNFeasible_iff.mp (isMipNNFeasible_canonicalLift (M := M) hZeroMem)
  let t : ℝ := min B 0 - 1
  let sol : MipNNSolution 2 1 1 (fun _ ↦ 2) :=
    { x := 0
      hHat := fun lam m ↦ Fin.cases (base.hHat lam 0) (fun _ j ↦ if j = 0 then t else 0) m
      hCheck := fun lam m ↦ Fin.cases (base.hCheck lam 0)
        (fun _ j ↦ (if j = 0 then t else 0) -
          (M.network.hiddenWeight 0 *ᵥ base.hHat lam 0 + M.network.hiddenBias 0) j) m
      z := base.z
      beta := fun _ ↦ t }
  have hm0 : ∀ {m : Fin 2}, m.val + 1 < 2 → m = 0 := fun {m} hm ↦ by fin_cases m <;> simp at hm ⊢
  refine ⟨sol, MipNNParams.isLiteralPrintedMipNNFeasible_iff.mpr
    ⟨fun lam j ↦ by simpa only [sol, base, canonicalLift_x, Fin.cases_zero] using hBaseIn lam j,
      fun lam m j ↦ by
        fin_cases m
        simp only [sol, Fin.zero_eta, Fin.castSucc_zero, Fin.cases_zero, Fin.cases_succ]; ring,
      fun lam ↦ by
        fin_cases lam
        have hLast : (Fin.last 1 : Fin 2) = (0 : Fin 1).succ := rfl
        simp only [sol, hLast, Fin.cases_succ, M, dotProduct, Fin.sum_univ_two, Fin.isValue]
        norm_num,
      fun lam m j hm ↦ by
        rcases hm0 hm with rfl; simpa only [sol, Fin.cases_zero] using hBaseHz lam 0 j,
      fun lam m j hm ↦ by
        rcases hm0 hm with rfl; simpa only [sol, Fin.cases_zero] using hBaseSz lam 0 j,
      fun lam m j hm ↦ by rcases hm0 hm with rfl; exact hBaseBin lam 0 j,
      fun lam m j hm ↦ by
        rcases hm0 hm with rfl; simpa only [sol, Fin.cases_zero] using hBaseNonneg lam 0 j,
      hZeroMem⟩, ?_⟩
  have ht : t < B := lt_of_lt_of_le (sub_one_lt _) (min_le_left B 0)
  have hObj : M.mipNNObj sol = t := by simp [MipNNParams.mipNNObj_def, sol, M, dotProduct]
  linarith

end LiteralEquation3Counterexamples

end Papers.arxiv_2205_12006
