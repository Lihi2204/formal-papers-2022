module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Vasal, "A dynamic program to
   achieve capacity of multiple access channel with noiseless feedback", arXiv:2202.02320 (v1),
   https://arxiv.org/abs/2202.02320. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2202_02320.ChannelModel

/-!
# Multi-Letter Directed Information and Kramer's MAC-NF Capacity Expressions

This module formalizes Section III.B (`Fact 1`, ) of `arXiv:2202.02320v1`:
causal feedback input distribution ensembles $\mathcal{P}_n$, the induced joint trajectory law on
$(X^1_{1:n}, X^2_{1:n}, Y_{1:n})$ and its conditional factorization property, stepwise and
normalized directed information quantities $I_n(X^1 \to Y \parallel X^2)$,
$I_n(X^2 \to Y \parallel X^1)$, and $I_n(X^1, X^2 \to Y)$, the memoryless Markov conditional
entropy reduction $H(Y_t \mid X^1_t, X^2_t, Z) = H(Y_t \mid X^1_t, X^2_t)$ and prefix-to-current
directed information identity $I(A_{1:t}; Y_t \mid C_{1:t}, Y_{1:t-1}) = I(A_t; Y_t \mid C_{1:t},
Y_{1:t-1})$, the directed information inner-bound rate regions $\mathcal{R}_n$,
$\mathcal{C}_n = \mathrm{co}(\mathcal{R}_n)$, and $\mathcal{C}_{\mathrm{FB}} =
\bigcup_{n=1}^\infty \mathcal{C}_n$, and the supporting-hyperplane scalarization
$I_n(\underline{\lambda})$ and $C_n(\underline{\lambda}) = \sup_{\mathcal{P}_n}
I_n(\underline{\lambda})$.

## Main declarations

- `Papers.arxiv_2202_02320.CausalInputKernel`, `Papers.arxiv_2202_02320.CausalInputPair`:
  causal feedback input distributions $(q^1_t, q^2_t)_{t=1}^n \in \mathcal{P}_n$.
- `Papers.arxiv_2202_02320.causalTrajectoryLikelihood`,
  `Papers.arxiv_2202_02320.causalTrajectoryLikelihood_snoc`,
  `Papers.arxiv_2202_02320.causalTrajectoryPMF`,
  `Papers.arxiv_2202_02320.causalTrajectoryMeasure`: induced joint distribution on
  $\mathcal{X}_1^n \times \mathcal{X}_2^n \times \mathcal{Y}^n$ (Equations (6)–(7)).
- `Papers.arxiv_2202_02320.condMutualInfoBase2`,
  `Papers.arxiv_2202_02320.condEntropyRVReal_of_channel_factorization`,
  `Papers.arxiv_2202_02320.condMutualInfoBase2_prefix_eq_current_of_channel_factorization`,
  `Papers.arxiv_2202_02320.stepDirectedInfoUser1`,
  `Papers.arxiv_2202_02320.stepDirectedInfoUser2`,
  `Papers.arxiv_2202_02320.stepDirectedInfoSum`,
  `Papers.arxiv_2202_02320.directedInfoUser1`,
  `Papers.arxiv_2202_02320.directedInfoUser2`,
  `Papers.arxiv_2202_02320.directedInfoSum`: stepwise and normalized directed informations and
  their memoryless chain-rule reduction (line 301).
- `Papers.arxiv_2202_02320.directedRatePentagon`,
  `Papers.arxiv_2202_02320.directedRateRegion`,
  `Papers.arxiv_2202_02320.directedInnerBoundRegion`,
  `Papers.arxiv_2202_02320.feedbackCapacityRegion`: rate regions $\mathcal{R}_n$,
  $\mathcal{C}_n = \mathrm{co}(\mathcal{R}_n)$, and $\mathcal{C}_{\mathrm{FB}}$.
- `Papers.arxiv_2202_02320.RateWeights`,
  `Papers.arxiv_2202_02320.weightedDirectedInfo`,
  `Papers.arxiv_2202_02320.weightedDirectedInfo_eq_sum_steps`,
  `Papers.arxiv_2202_02320.supWeightedDirectedInfo`,
  `Papers.arxiv_2202_02320.dualInnerBoundRegion`,
  `Papers.arxiv_2202_02320.mem_directedRatePentagon_iff_forall_lambda`,
  `Papers.arxiv_2202_02320.directedInnerBoundRegion_subset_dualInnerBoundRegion`:
  scalarized objective $I_n(\underline{\lambda})$, optimal value $C_n(\underline{\lambda})$, and
  supporting-hyperplane characterization (Equations (8)–(9c)).

## Source correspondence

In `main.tex`:
- Section III.B (`Fact 1`, , lines 284–342):
  - Lines 288–300 (Equation (5)): `directedRatePentagon`, `directedRateRegion`,
    `directedInnerBoundRegion`, `feedbackCapacityRegion`.
  - Line 301: `directedInfoUser1`, `directedInfoUser2`, `directedInfoSum`,
    `condEntropyRVReal_of_channel_factorization`,
    `condMutualInfoBase2_prefix_eq_current_of_channel_factorization`.
  - Lines 305–316 (Equations (6)–(7), ) and line 340 (Equation (10)):
    `CausalInputKernel`, `CausalInputPair`, `causalTrajectoryLikelihood`,
    `causalTrajectoryLikelihood_snoc`, `causalTrajectoryPMF`, `causalInputProductPMF_apply`.
  - Lines 320–337 (Equations (8)–(9c), , ):
    `RateWeights`, `weightedDirectedInfo`, `weightedDirectedInfo_eq_sum_steps`,
    `supWeightedDirectedInfo`, `dualInnerBoundRegion`,
    `mem_directedRatePentagon_iff_forall_lambda`, `convex_dualInnerBoundRegion`,
    `directedInnerBoundRegion_subset_dualInnerBoundRegion`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2202_02320

/-! ### Causal feedback input distributions $\mathcal{P}_n$ and joint trajectory laws -/

section CausalInputDistributions

variable {X₁ X₂ Y : Type*}

/-- A horizon-$n$ causal feedback input distribution $q^i = (q^i_t)_{t < n}$ for user $i$, where
$q^i_t : (\mathcal{X}^i)^t \times \mathcal{Y}^t \to \mathrm{PMF}\,\mathcal{X}^i$ assigns an input
symbol distribution given past inputs $x^i_{1:t-1}$ and past channel outputs $y_{1:t-1}$. -/
abbrev CausalInputKernel (Xᵢ Y : Type*) (n : ℕ) : Type _ :=
  ∀ t : Fin n, (Fin t.val → Xᵢ) → (Fin t.val → Y) → PMF Xᵢ

/-- An element $(q^1_t, q^2_t)_{t=1}^n \in \mathcal{P}_n$ of the causal feedback input distribution
ensemble (Equation (10), line 340). -/
@[ext]
structure CausalInputPair (X₁ X₂ Y : Type*) (n : ℕ) where
  /-- User 1 causal input kernel $q^1_t(x^1_t \mid x^1_{1:t-1}, y_{1:t-1})$. -/
  kernel₁ : CausalInputKernel X₁ Y n
  /-- User 2 causal input kernel $q^2_t(x^2_t \mid x^2_{1:t-1}, y_{1:t-1})$. -/
  kernel₂ : CausalInputKernel X₂ Y n

/-- Conditionally factorized input distribution $q^1_t(\cdot \mid x^1_{1:t-1}, y_{1:t-1}) \otimes
q^2_t(\cdot \mid x^2_{1:t-1}, y_{1:t-1})$ on $\mathcal{X}^1 \times \mathcal{X}^2$ at step $t$
(Equation (7), , lines 311–315). -/
def causalInputProductPMF {n : ℕ} (q : CausalInputPair X₁ X₂ Y n) (t : Fin n)
    (xPrev₁ : Fin t.val → X₁) (xPrev₂ : Fin t.val → X₂) (yPrev : Fin t.val → Y) :
    PMF (X₁ × X₂) :=
  (q.kernel₁ t xPrev₁ yPrev).bind fun x₁ ↦
    (q.kernel₂ t xPrev₂ yPrev).map (Prod.mk x₁)

/-- Definitional unfolding of `causalInputProductPMF`. -/
lemma causalInputProductPMF_def {n : ℕ} (q : CausalInputPair X₁ X₂ Y n) (t : Fin n)
    (xPrev₁ : Fin t.val → X₁) (xPrev₂ : Fin t.val → X₂) (yPrev : Fin t.val → Y) :
    causalInputProductPMF q t xPrev₁ xPrev₂ yPrev =
      (q.kernel₁ t xPrev₁ yPrev).bind fun x₁ ↦
        (q.kernel₂ t xPrev₂ yPrev).map (Prod.mk x₁) := by rfl

/-- **Conditional factorization formula (Equation (7), )**:
$\mathbb{P}(x^1_t, x^2_t \mid x^1_{1:t-1}, x^2_{1:t-1}, y_{1:t-1}) =
q^1_t(x^1_t \mid x^1_{1:t-1}, y_{1:t-1})\, q^2_t(x^2_t \mid x^2_{1:t-1}, y_{1:t-1})$. -/
@[simp, grind =]
theorem causalInputProductPMF_apply {n : ℕ} (q : CausalInputPair X₁ X₂ Y n) (t : Fin n)
    (xPrev₁ : Fin t.val → X₁) (xPrev₂ : Fin t.val → X₂) (yPrev : Fin t.val → Y)
    (x₁ : X₁) (x₂ : X₂) :
    causalInputProductPMF q t xPrev₁ xPrev₂ yPrev (x₁, x₂) =
      q.kernel₁ t xPrev₁ yPrev x₁ * q.kernel₂ t xPrev₂ yPrev x₂ := by
  classical
  rw [causalInputProductPMF_def, PMF.bind_apply, tsum_eq_single x₁]
  · rw [PMF.map_apply, tsum_eq_single x₂] <;> [simp; (intro x₂' hx₂'; simp [hx₂'.symm])]
  · intro x₁' hx₁'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun x₂' ↦ by simp [hx₁'.symm], mul_zero]

/-- Restricting a horizon-$(n+1)$ causal input kernel to the first $n$ steps. -/
@[expose]
def initCausalInputKernel {Xᵢ Y : Type*} {n : ℕ}
    (qᵢ : CausalInputKernel Xᵢ Y (n + 1)) : CausalInputKernel Xᵢ Y n :=
  fun t xPrev yPrev ↦ qᵢ t.castSucc xPrev yPrev

/-- Restricting a horizon-$(n+1)$ `CausalInputPair` to the first $n$ steps. -/
@[expose]
def initCausalInputPair {n : ℕ} (q : CausalInputPair X₁ X₂ Y (n + 1)) :
    CausalInputPair X₁ X₂ Y n where
  kernel₁ := initCausalInputKernel q.kernel₁
  kernel₂ := initCausalInputKernel q.kernel₂

/-- Joint trajectory probability mass (Equation (6), lines 305–307)
$\mathbb{P}(x^1_{1:n}, x^2_{1:n}, y_{1:n}) = \prod_{t=1}^n Q(y_t \mid x^1_t, x^2_t)\,
q^1_t(x^1_t \mid x^1_{1:t-1}, y_{1:t-1})\, q^2_t(x^2_t \mid x^2_{1:t-1}, y_{1:t-1})$. -/
def causalTrajectoryLikelihood {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y n)
    (w : (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)) : ℝ≥0∞ :=
  ∏ t : Fin n,
    Q (w.1 t, w.2.1 t) (w.2.2 t) *
      q.kernel₁ t (historyPrefix t w.1) (historyPrefix t w.2.2) (w.1 t) *
      q.kernel₂ t (historyPrefix t w.2.1) (historyPrefix t w.2.2) (w.2.1 t)

/-- Definitional unfolding of `causalTrajectoryLikelihood`. -/
lemma causalTrajectoryLikelihood_def {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y n)
    (w : (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)) :
    causalTrajectoryLikelihood Q q w =
      ∏ t : Fin n,
        Q (w.1 t, w.2.1 t) (w.2.2 t) *
          q.kernel₁ t (historyPrefix t w.1) (historyPrefix t w.2.2) (w.1 t) *
          q.kernel₂ t (historyPrefix t w.2.1) (historyPrefix t w.2.2) (w.2.1 t) := by rfl

/-- At horizon $n = 0$, `causalTrajectoryLikelihood` is identically $1$. -/
@[simp, grind =]
theorem causalTrajectoryLikelihood_zero (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y 0)
    (w : (Fin 0 → X₁) × (Fin 0 → X₂) × (Fin 0 → Y)) :
    causalTrajectoryLikelihood Q q w = 1 := by
  simp [causalTrajectoryLikelihood_def]

/-- **Recursive one-step factorization of `causalTrajectoryLikelihood`** (Equations (6)–(7)):
extending a length-$n$ trajectory $(x^1_{1:n}, x^2_{1:n}, y_{1:n})$ by $(x^1_{n+1}, x^2_{n+1},
y_{n+1})$ multiplies the probability by $Q(y_{n+1} \mid x^1_{n+1}, x^2_{n+1})\,
q^1_{n+1}(x^1_{n+1} \mid x^1_{1:n}, y_{1:n})\, q^2_{n+1}(x^2_{n+1} \mid x^2_{1:n}, y_{1:n})$. -/
theorem causalTrajectoryLikelihood_snoc {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y (n + 1))
    (xPrev₁ : Fin n → X₁) (xPrev₂ : Fin n → X₂) (yPrev : Fin n → Y)
    (xLast₁ : X₁) (xLast₂ : X₂) (yLast : Y) :
    causalTrajectoryLikelihood Q q
        (Fin.snoc xPrev₁ xLast₁, Fin.snoc xPrev₂ xLast₂, Fin.snoc yPrev yLast) =
      causalTrajectoryLikelihood Q (initCausalInputPair q) (xPrev₁, xPrev₂, yPrev) *
        (Q (xLast₁, xLast₂) yLast *
          q.kernel₁ (Fin.last n) xPrev₁ yPrev xLast₁ *
          q.kernel₂ (Fin.last n) xPrev₂ yPrev xLast₂) := by
  rw [causalTrajectoryLikelihood_def, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp [initCausalInputPair, initCausalInputKernel, historyPrefix_castSucc_snoc]
  · simp [historyPrefix_last_snoc]

private def tripleSnocEquiv (X₁ X₂ Y : Type*) (k : ℕ) :
    (((Fin k → X₁) × (Fin k → X₂) × (Fin k → Y)) × (X₁ × X₂ × Y)) ≃
      ((Fin (k + 1) → X₁) × (Fin (k + 1) → X₂) × (Fin (k + 1) → Y)) where
  toFun p :=
    (Fin.snoc p.1.1 p.2.1, Fin.snoc p.1.2.1 p.2.2.1, Fin.snoc p.1.2.2 p.2.2.2)
  invFun w :=
    ((Fin.init w.1, Fin.init w.2.1, Fin.init w.2.2),
     (w.1 (Fin.last k), w.2.1 (Fin.last k), w.2.2 (Fin.last k)))
  left_inv p := by
    rcases p with ⟨⟨x₁, x₂, y⟩, ⟨a₁, a₂, b⟩⟩
    ext1
    · ext1
      · exact @Fin.init_snoc k (fun _ ↦ X₁) a₁ x₁
      · ext1
        · exact @Fin.init_snoc k (fun _ ↦ X₂) a₂ x₂
        · exact @Fin.init_snoc k (fun _ ↦ Y) b y
    · ext1
      · exact @Fin.snoc_last k (fun _ ↦ X₁) a₁ x₁
      · ext1
        · exact @Fin.snoc_last k (fun _ ↦ X₂) a₂ x₂
        · exact @Fin.snoc_last k (fun _ ↦ Y) b y
  right_inv w := by
    rcases w with ⟨x₁, x₂, y⟩
    ext1
    · exact @Fin.snoc_init_self k (fun _ ↦ X₁) x₁
    · ext1
      · exact @Fin.snoc_init_self k (fun _ ↦ X₂) x₂
      · exact @Fin.snoc_init_self k (fun _ ↦ Y) y

/-- Normalization of `causalTrajectoryLikelihood Q q` over all length-$n$ input-output trajectories
on finite alphabets `X₁, X₂, Y`. -/
theorem sum_causalTrajectoryLikelihood_eq_one [Fintype X₁] [Fintype X₂] [Fintype Y] {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) :
    ∑ w : (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y),
      causalTrajectoryLikelihood Q q w = 1 := by
  induction n with
  | zero =>
    rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type, Fintype.sum_unique,
      Fintype.sum_unique, causalTrajectoryLikelihood_zero]
  | succ k ih =>
    rw [← (tripleSnocEquiv X₁ X₂ Y k).sum_comp, Fintype.sum_prod_type]
    have hstep : ∀ prev : (Fin k → X₁) × (Fin k → X₂) × (Fin k → Y),
        (∑ last : X₁ × X₂ × Y,
          causalTrajectoryLikelihood Q q (tripleSnocEquiv X₁ X₂ Y k (prev, last))) =
        causalTrajectoryLikelihood Q (initCausalInputPair q) prev := by
      rintro ⟨xPrev₁, xPrev₂, yPrev⟩
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hY : ∀ (xLast₁ : X₁) (xLast₂ : X₂),
          (∑ yLast : Y,
            causalTrajectoryLikelihood Q q
              (tripleSnocEquiv X₁ X₂ Y k ((xPrev₁, xPrev₂, yPrev), (xLast₁, xLast₂, yLast)))) =
          (causalTrajectoryLikelihood Q (initCausalInputPair q) (xPrev₁, xPrev₂, yPrev) *
            q.kernel₁ (Fin.last k) xPrev₁ yPrev xLast₁) *
            q.kernel₂ (Fin.last k) xPrev₂ yPrev xLast₂ := by
        intro xLast₁ xLast₂
        have hterm : ∀ yLast : Y,
            causalTrajectoryLikelihood Q q
              (tripleSnocEquiv X₁ X₂ Y k ((xPrev₁, xPrev₂, yPrev), (xLast₁, xLast₂, yLast))) =
            ((causalTrajectoryLikelihood Q (initCausalInputPair q) (xPrev₁, xPrev₂, yPrev) *
              q.kernel₁ (Fin.last k) xPrev₁ yPrev xLast₁) *
              q.kernel₂ (Fin.last k) xPrev₂ yPrev xLast₂) *
              Q (xLast₁, xLast₂) yLast := fun yLast ↦ by
          dsimp [tripleSnocEquiv]
          rw [causalTrajectoryLikelihood_snoc]
          ring
        simp_rw [hterm, ← Finset.mul_sum]
        have hQ : (∑ yLast : Y, Q (xLast₁, xLast₂) yLast) = 1 := by
          rw [← tsum_fintype (L := SummationFilter.unconditional _), (Q _).tsum_coe]
        rw [hQ, mul_one]
      simp_rw [hY, ← Finset.mul_sum]
      have hq2 : (∑ xLast₂ : X₂, q.kernel₂ (Fin.last k) xPrev₂ yPrev xLast₂) = 1 := by
        rw [← tsum_fintype (L := SummationFilter.unconditional _), (q.kernel₂ _ _ _).tsum_coe]
      have hq1 : (∑ xLast₁ : X₁, q.kernel₁ (Fin.last k) xPrev₁ yPrev xLast₁) = 1 := by
        rw [← tsum_fintype (L := SummationFilter.unconditional _), (q.kernel₁ _ _ _).tsum_coe]
      simp_rw [hq2, mul_one, ← Finset.mul_sum, hq1, mul_one]
    simp_rw [hstep]
    exact ih (initCausalInputPair q)

/-- Joint trajectory `PMF` on $\mathcal{X}_1^n \times \mathcal{X}_2^n \times \mathcal{Y}^n$ induced
by channel $Q$ and causal feedback input kernels $q \in \mathcal{P}_n$ (Equation (6)). -/
@[expose]
def causalTrajectoryPMF [Fintype X₁] [Fintype X₂] [Fintype Y] {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) :
    PMF ((Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)) :=
  PMF.ofFintype (causalTrajectoryLikelihood Q q) (sum_causalTrajectoryLikelihood_eq_one Q q)

/-- Definitional unfolding of `causalTrajectoryPMF`. -/
lemma causalTrajectoryPMF_def [Fintype X₁] [Fintype X₂] [Fintype Y] {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) :
    causalTrajectoryPMF Q q =
      PMF.ofFintype (causalTrajectoryLikelihood Q q)
        (sum_causalTrajectoryLikelihood_eq_one Q q) := by rfl

/-- Pointwise evaluation of `causalTrajectoryPMF Q q` at trajectory `w`. -/
@[simp, grind =]
theorem causalTrajectoryPMF_apply [Fintype X₁] [Fintype X₂] [Fintype Y] {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n)
    (w : (Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)) :
    causalTrajectoryPMF Q q w = causalTrajectoryLikelihood Q q w := by rfl

/-- Canonical discrete probability measure on $\mathcal{X}_1^n \times \mathcal{X}_2^n \times
\mathcal{Y}^n$ equipped with the discrete $\sigma$-algebra `⊤`, induced by `causalTrajectoryPMF`. -/
@[expose]
def causalTrajectoryMeasure [Fintype X₁] [Fintype X₂] [Fintype Y] {n : ℕ}
    (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) :
    @Measure ((Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)) ⊤ :=
  @PMF.toMeasure ((Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)) ⊤ (causalTrajectoryPMF Q q)

end CausalInputDistributions

/-! ### Stepwise and normalized directed information and memoryless prefix reduction -/

section DirectedInformation

variable {Ω α β γ δ X₁ X₂ Y : Type*}

/-- Base-$2$ conditional mutual information (in bits)
$I_2(U; V \mid W) = I_{P,\mathbb{R}}(U; V \mid W) / \log 2$ of three finite-valued random
variables $U, V, W$ under a measure $P$. -/
@[expose]
def condMutualInfoBase2 [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (U : Ω → α) (V : Ω → β) (W : Ω → γ) (P : Measure Ω) : ℝ :=
  condMutualInfoRVReal U V W P / Real.log 2

/-- Definitional unfolding of `condMutualInfoBase2`. -/
lemma condMutualInfoBase2_def [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (U : Ω → α) (V : Ω → β) (W : Ω → γ) (P : Measure Ω) :
    condMutualInfoBase2 U V W P = condMutualInfoRVReal U V W P / Real.log 2 := by rfl

/-- Nonnegativity of `condMutualInfoBase2` under a probability measure. -/
theorem condMutualInfoBase2_nonneg [MeasurableSpace Ω] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    0 ≤ condMutualInfoBase2 U V W P :=
  div_nonneg (condMutualInfoRVReal_nonneg hU hV hW) (Real.log_pos (by norm_num)).le

/-- **Memoryless channel conditional entropy reduction** (Section III.B line 301 & Section III.C
lines 405–406): when the conditional distribution of $V : \Omega \to \beta$ given $(U, W)$ factors
through a discrete channel $W_{\mathrm{ch}} : \alpha \to \mathrm{PMF}\,\beta$ depending only on
$U : \Omega \to \alpha$, the conditional entropy $H_{P,\mathbb{R}}(V \mid U, W)$ reduces to
$\sum_{a \in \alpha} \mathbb{P}(U = a)\, H_{\mathbb{R}}(W_{\mathrm{ch}}(a))$ and is independent of
the extra conditioning variable $W$. -/
theorem condEntropyRVReal_of_channel_factorization [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (Wch : DiscreteChannel α β) (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P)
    (hfac : ∀ (a : α) (c : γ) (b : β),
      (P.map fun ω ↦ (V ω, (U ω, W ω))).real {(b, (a, c))} =
        (P.map fun ω ↦ (U ω, W ω)).real {(a, c)} * (Wch a b).toReal) :
    condEntropyRVReal V (fun ω ↦ (U ω, W ω)) P =
      ∑ a : α, (P.map U).real {a} * pmfShannonEntropyReal (Wch a) := by
  rw [condEntropyRVReal_def, condEntropyReal_def,
    Measure.snd_map_prodMk₀ hV (hU.prodMk hW)]
  simp_rw [Fintype.sum_prod_type]
  have hcell : ∀ (a : α) (c : γ) (b : β),
      (P.map fun ω ↦ (V ω, (U ω, W ω))).real {(b, (a, c))} *
        Real.log ((P.map fun ω ↦ (U ω, W ω)).real {(a, c)} /
          (P.map fun ω ↦ (V ω, (U ω, W ω))).real {(b, (a, c))}) =
      (P.map fun ω ↦ (U ω, W ω)).real {(a, c)} * Real.negMulLog (Wch a b).toReal := by
    intro a c b
    rw [hfac a c b]
    set p := (P.map fun ω ↦ (U ω, W ω)).real {(a, c)}
    set q := (Wch a b).toReal
    by_cases hp : p = 0
    · simp [hp]
    · by_cases hq : q = 0
      · simp [hq]
      · rw [div_mul_eq_div_div, div_self hp, one_div, Real.log_inv, Real.negMulLog_def]
        ring
  simp_rw [hcell, ← Finset.mul_sum, ← pmfShannonEntropyReal_def, ← Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  have hfst : P.map U = (P.map fun ω ↦ (U ω, W ω)).fst :=
    (Measure.fst_map_prodMk₀ hU hW).symm
  rw [hfst, Measure.real, Measure.fst_apply (measurableSet_singleton a),
    show Prod.fst ⁻¹' ({a} : Set α) =
      (({a} : Finset α) ×ˢ (Finset.univ : Finset γ) : Finset (α × γ)) by
      ext ⟨a', c'⟩; simp [eq_comm],
    ← sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _,
    Finset.sum_product, Finset.sum_singleton]
  rfl

/-- **Memoryless prefix-to-current conditional mutual information reduction** (Section III.B,
line 301): whenever the channel output $V$ given $(U, U_{\mathrm{past}}, W)$ depends only on $U$
via a memoryless kernel $W_{\mathrm{ch}} : \alpha \to \mathrm{PMF}\,\beta$, one has
$I_2((U, U_{\mathrm{past}}); V \mid W) = I_2(U; V \mid W)$. -/
theorem condMutualInfoBase2_prefix_eq_current_of_channel_factorization [MeasurableSpace Ω]
    [Fintype α] [Fintype δ] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace δ] [MeasurableSingletonClass δ]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {U : Ω → α} {Upast : Ω → δ} {V : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (Wch : DiscreteChannel α β)
    (hU : AEMeasurable U P) (hUpast : AEMeasurable Upast P)
    (hV : AEMeasurable V P) (hW : AEMeasurable W P)
    (hfac_full : ∀ (a : α) (d : δ) (c : γ) (b : β),
      (P.map fun ω ↦ (V ω, (U ω, (Upast ω, W ω)))).real {(b, (a, (d, c)))} =
        (P.map fun ω ↦ (U ω, (Upast ω, W ω))).real {(a, (d, c))} * (Wch a b).toReal)
    (hfac_curr : ∀ (a : α) (c : γ) (b : β),
      (P.map fun ω ↦ (V ω, (U ω, W ω))).real {(b, (a, c))} =
        (P.map fun ω ↦ (U ω, W ω)).real {(a, c)} * (Wch a b).toReal) :
    condMutualInfoBase2 (fun ω ↦ (U ω, Upast ω)) V W P =
      condMutualInfoBase2 U V W P := by
  rw [condMutualInfoBase2_def, condMutualInfoBase2_def]
  congr 1
  rw [condMutualInfoRVReal_comm (hU.prodMk hUpast) hV hW,
    condMutualInfoRVReal_comm hU hV hW,
    condMutualInfoRVReal_eq_cond_sub hV (hU.prodMk hUpast) hW,
    condMutualInfoRVReal_eq_cond_sub hV hU hW]
  have hassoc : condEntropyRVReal V (fun ω ↦ ((U ω, Upast ω), W ω)) P =
      condEntropyRVReal V (fun ω ↦ (U ω, (Upast ω, W ω))) P := by
    change condEntropyRVReal V (fun ω ↦ ((U ω, Upast ω), W ω)) P =
      condEntropyRVReal V (MeasurableEquiv.prodAssoc ∘ fun ω ↦ ((U ω, Upast ω), W ω)) P
    exact (condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodAssoc hV
      ((hU.prodMk hUpast).prodMk hW)).symm
  rw [hassoc,
    condEntropyRVReal_of_channel_factorization Wch hU hV (hUpast.prodMk hW)
      (fun a ⟨d, c⟩ b ↦ hfac_full a d c b),
    condEntropyRVReal_of_channel_factorization Wch hU hV hW hfac_curr]

private lemma snd_real_singleton_eq_sum [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (ρ : Measure (α × β)) [IsFiniteMeasure ρ] (b : β) :
    ρ.snd.real {b} = ∑ a : α, ρ.real {(a, b)} := by
  rw [Measure.real, Measure.snd_apply (measurableSet_singleton b),
    show Prod.snd ⁻¹' ({b} : Set β) =
      ((Finset.univ ×ˢ ({b} : Finset β) : Finset (α × β)) : Set (α × β)) by
      ext ⟨a', b'⟩; simp [eq_comm],
    ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _,
    Finset.sum_product_right, Finset.sum_singleton]
  rfl

/-- **Disintegration of conditional Shannon entropy `condEntropyReal` along a conditioning factor**
(Section III.C, Fact 2): if a finite measure $\rho$ on $\alpha \times (\delta \times \gamma)$
disintegrates along $c \in \gamma$ with weights $w(c) \in \mathbb{R}$ and fiber measures
$\rho_c$ on $\alpha \times \delta$, then
$H_{\mathrm{cond}}(\rho) = \sum_{c \in \gamma} w(c)\, H_{\mathrm{cond}}(\rho_c)$. -/
theorem condEntropyReal_disintegration [Fintype α] [Fintype δ] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace δ] [MeasurableSingletonClass δ]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {ρ : Measure (α × (δ × γ))} [IsFiniteMeasure ρ]
    {ρ_c : γ → Measure (α × δ)} [∀ c, IsFiniteMeasure (ρ_c c)]
    {w : γ → ℝ}
    (h : ∀ (a : α) (d : δ) (c : γ), ρ.real {(a, (d, c))} = w c * (ρ_c c).real {(a, d)}) :
    condEntropyReal ρ = ∑ c : γ, w c * condEntropyReal (ρ_c c) := by
  have hsnd : ∀ (d : δ) (c : γ), ρ.snd.real {(d, c)} = w c * (ρ_c c).snd.real {d} := by
    intro d c
    rw [snd_real_singleton_eq_sum ρ (d, c), snd_real_singleton_eq_sum (ρ_c c) d, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ h a d c
  rw [condEntropyReal_def, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [condEntropyReal_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [h a d c, hsnd d c]
  by_cases hc : w c = 0
  · simp [hc]
  · rw [mul_div_mul_left _ _ hc, mul_assoc]

/-- **Disintegration of random-variable conditional Shannon entropy `condEntropyRVReal`**
(Section III.C, Fact 2): when $(V, (Z, C))$ under $P$ disintegrates along $c \in \gamma$ with
weights $w(c)$ and fiber random variables $(V_c(c), Z_c(c))$ under $P_c(c)$,
$H_{P,\mathbb{R}}(V \mid Z, C) = \sum_{c \in \gamma} w(c)\, H_{P_c(c),\mathbb{R}}(V_c(c) \mid
Z_c(c))$. -/
theorem condEntropyRVReal_disintegration [MeasurableSpace Ω]
    {Ω_c : γ → Type*} [∀ c, MeasurableSpace (Ω_c c)]
    [Fintype β] [Fintype δ] [Fintype γ]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace δ] [MeasurableSingletonClass δ]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {V : Ω → β} {Z : Ω → δ} {C : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    {V_c : ∀ c : γ, Ω_c c → β} {Z_c : ∀ c : γ, Ω_c c → δ}
    {P_c : ∀ c : γ, Measure (Ω_c c)} [∀ c, IsFiniteMeasure (P_c c)]
    {w : γ → ℝ}
    (h : ∀ (b : β) (d : δ) (c : γ),
      (P.map fun ω ↦ (V ω, (Z ω, C ω))).real {(b, (d, c))} =
        w c * ((P_c c).map fun ω_c ↦ (V_c c ω_c, Z_c c ω_c)).real {(b, d)}) :
    condEntropyRVReal V (fun ω ↦ (Z ω, C ω)) P =
      ∑ c : γ, w c * condEntropyRVReal (V_c c) (Z_c c) (P_c c) :=
  condEntropyReal_disintegration h

private lemma map_prod_drop_mid_real_singleton {Ω₁ α₁ β₁ η₁ : Type*} [MeasurableSpace Ω₁]
    [Fintype α₁] [MeasurableSpace α₁] [MeasurableSingletonClass α₁]
    [MeasurableSpace β₁] [MeasurableSingletonClass β₁]
    [MeasurableSpace η₁] [MeasurableSingletonClass η₁]
    {U₁ : Ω₁ → α₁} {V₁ : Ω₁ → β₁} {W₁ : Ω₁ → η₁} {μ : Measure Ω₁} [IsFiniteMeasure μ]
    (hU₁ : AEMeasurable U₁ μ) (hV₁ : AEMeasurable V₁ μ) (hW₁ : AEMeasurable W₁ μ)
    (b : β₁) (e : η₁) :
    (μ.map fun ω ↦ (V₁ ω, W₁ ω)).real {(b, e)} =
      ∑ a : α₁, (μ.map fun ω ↦ (V₁ ω, (U₁ ω, W₁ ω))).real {(b, (a, e))} := by
  rw [show μ.map (fun ω ↦ (V₁ ω, W₁ ω)) = (μ.map fun ω ↦ (U₁ ω, (V₁ ω, W₁ ω))).snd from
    (Measure.snd_map_prodMk₀ hU₁ (hV₁.prodMk hW₁)).symm,
    snd_real_singleton_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Measure.real, Measure.real,
    Measure.map_apply_of_aemeasurable (hU₁.prodMk (hV₁.prodMk hW₁)) (measurableSet_singleton _),
    Measure.map_apply_of_aemeasurable (hV₁.prodMk (hU₁.prodMk hW₁)) (measurableSet_singleton _)]
  congr 2
  ext ω
  simp [and_left_comm]

/-- **General conditional mutual information disintegration theorem** (Section III.C, Fact 2,
, lines 405–434): when the joint distribution of $(V, (U, (Z, C)))$ under a
finite measure $P$ disintegrates along $c \in \gamma$ with weights $w(c) \in \mathbb{R}$ and fiber
variables $(V_c(c), (U_c(c), Z_c(c)))$ under $P_c(c)$, one has
$I_2(U; V \mid Z, C) = \sum_{c \in \gamma} w(c)\, I_2(U_c(c); V_c(c) \mid Z_c(c))$. -/
theorem condMutualInfoBase2_disintegration [MeasurableSpace Ω]
    {Ω_c : γ → Type*} [∀ c, MeasurableSpace (Ω_c c)]
    [Fintype α] [Fintype β] [Fintype δ] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace δ] [MeasurableSingletonClass δ]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {U : Ω → α} {V : Ω → β} {Z : Ω → δ} {C : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    {U_c : ∀ c : γ, Ω_c c → α} {V_c : ∀ c : γ, Ω_c c → β} {Z_c : ∀ c : γ, Ω_c c → δ}
    {P_c : ∀ c : γ, Measure (Ω_c c)} [∀ c, IsFiniteMeasure (P_c c)]
    {w : γ → ℝ}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hZ : AEMeasurable Z P) (hC : AEMeasurable C P)
    (hU_c : ∀ c, AEMeasurable (U_c c) (P_c c))
    (hV_c : ∀ c, AEMeasurable (V_c c) (P_c c))
    (hZ_c : ∀ c, AEMeasurable (Z_c c) (P_c c))
    (hjoint : ∀ (a : α) (b : β) (d : δ) (c : γ),
      (P.map fun ω ↦ (V ω, (U ω, (Z ω, C ω)))).real {(b, (a, (d, c)))} =
        w c * ((P_c c).map fun ω_c ↦ (V_c c ω_c, (U_c c ω_c, Z_c c ω_c))).real {(b, (a, d))}) :
    condMutualInfoBase2 U V (fun ω ↦ (Z ω, C ω)) P =
      ∑ c : γ, w c * condMutualInfoBase2 (U_c c) (V_c c) (Z_c c) (P_c c) := by
  have hmarg : ∀ (b : β) (d : δ) (c : γ),
      (P.map fun ω ↦ (V ω, (Z ω, C ω))).real {(b, (d, c))} =
        w c * ((P_c c).map fun ω_c ↦ (V_c c ω_c, Z_c c ω_c)).real {(b, d)} := by
    intro b d c
    rw [map_prod_drop_mid_real_singleton hU hV (hZ.prodMk hC) b (d, c),
      map_prod_drop_mid_real_singleton (hU_c c) (hV_c c) (hZ_c c) b d, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ hjoint a b d c
  have hassoc : condEntropyRVReal V (fun ω ↦ (U ω, (Z ω, C ω))) P =
      condEntropyRVReal V (fun ω ↦ ((U ω, Z ω), C ω)) P := by
    change condEntropyRVReal V (MeasurableEquiv.prodAssoc ∘ fun ω ↦ ((U ω, Z ω), C ω)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodAssoc hV
      ((hU.prodMk hZ).prodMk hC)
  have hjoint' : ∀ (b : β) (ad : α × δ) (c : γ),
      (P.map fun ω ↦ (V ω, ((U ω, Z ω), C ω))).real {(b, (ad, c))} =
        w c * ((P_c c).map fun ω_c ↦ (V_c c ω_c, (U_c c ω_c, Z_c c ω_c))).real {(b, ad)} := by
    intro b ⟨a, d⟩ c
    rw [ ← hjoint a b d c, Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable (hV.prodMk ((hU.prodMk hZ).prodMk hC))
        (measurableSet_singleton _),
      Measure.map_apply_of_aemeasurable (hV.prodMk (hU.prodMk (hZ.prodMk hC)))
        (measurableSet_singleton _)]
    congr 2
    ext ω
    simp [and_assoc]
  rw [condMutualInfoBase2_def,
    condMutualInfoRVReal_comm hU hV (hZ.prodMk hC),
    condMutualInfoRVReal_eq_cond_sub hV hU (hZ.prodMk hC),
    hassoc,
    condEntropyRVReal_disintegration hmarg,
    condEntropyRVReal_disintegration hjoint',
    ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [condMutualInfoBase2_def,
    condMutualInfoRVReal_comm (hU_c c) (hV_c c) (hZ_c c),
    condMutualInfoRVReal_eq_cond_sub (hV_c c) (hU_c c) (hZ_c c)]
  ring

/-- **Single-variable conditional entropy disintegration** into fiber Shannon entropies:
when $\rho$ on $\beta \times \gamma$ disintegrates along $c \in \gamma$ with weights $w(c)$ and
probability measures $\rho_c$ on $\beta$,
$H_{\mathrm{cond}}(\rho) = \sum_{c \in \gamma} w(c)\, H_{\mathbb{R}}(\rho_c)$. -/
theorem condEntropyReal_disintegration_single [Fintype β] [Fintype γ]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {ρ : Measure (β × γ)} [IsFiniteMeasure ρ]
    {ρ_c : γ → Measure β} [∀ c, IsProbabilityMeasure (ρ_c c)]
    {w : γ → ℝ}
    (h : ∀ (b : β) (c : γ), ρ.real {(b, c)} = w c * (ρ_c c).real {b}) :
    condEntropyReal ρ = ∑ c : γ, w c * shannonEntropyReal (ρ_c c) := by
  have hsum1 : ∀ c : γ, (∑ b : β, (ρ_c c).real {b}) = 1 := fun c ↦ by
    have huniv : (ρ_c c).real ( ↑(Finset.univ : Finset β) : Set β) = 1 := by
      simp [probReal_univ]
    rw [← huniv, Measure.real, ← sum_measure_singleton,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top (ρ_c c) _]
    rfl
  have hsnd : ∀ c : γ, ρ.snd.real {c} = w c := fun c ↦ by
    rw [snd_real_singleton_eq_sum ρ c]
    simp_rw [h _ c, ← Finset.mul_sum, hsum1 c, mul_one]
  rw [condEntropyReal_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [shannonEntropyReal_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [h b c, hsnd c]
  by_cases hc : w c = 0
  · simp [hc]
  · by_cases hb : (ρ_c c).real {b} = 0
    · simp [hb]
    · rw [show w c / (w c * (ρ_c c).real {b}) = (w c * 1) / (w c * (ρ_c c).real {b}) by ring,
        mul_div_mul_left 1 _ hc, one_div, Real.log_inv, Real.negMulLog_def]
      ring

/-- **Single-conditioning disintegration of `condMutualInfoBase2`** without an auxiliary
conditioning variable $Z$: when $(V, (U, C))$ under $P$ disintegrates along $c \in \gamma$ with
weights $w(c)$ and fiber variables $(V_c(c), U_c(c))$ under probability measures $P_c(c)$,
$I_2(U; V \mid C) = \sum_{c \in \gamma} w(c)\, (I_{P_c(c)}(U_c(c); V_c(c)))_{\mathbb{R}} /
\log 2$. -/
theorem condMutualInfoBase2_disintegration_unit [MeasurableSpace Ω]
    {Ω_c : γ → Type*} [∀ c, MeasurableSpace (Ω_c c)]
    [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {U : Ω → α} {V : Ω → β} {C : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    {U_c : ∀ c : γ, Ω_c c → α} {V_c : ∀ c : γ, Ω_c c → β}
    {P_c : ∀ c : γ, Measure (Ω_c c)} [∀ c, IsProbabilityMeasure (P_c c)]
    {w : γ → ℝ}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hC : AEMeasurable C P)
    (hU_c : ∀ c, AEMeasurable (U_c c) (P_c c))
    (hV_c : ∀ c, AEMeasurable (V_c c) (P_c c))
    (hjoint : ∀ (a : α) (b : β) (c : γ),
      (P.map fun ω ↦ (V ω, (U ω, C ω))).real {(b, (a, c))} =
        w c * ((P_c c).map fun ω_c ↦ (V_c c ω_c, U_c c ω_c)).real {(b, a)}) :
    condMutualInfoBase2 U V C P =
      ∑ c : γ, w c * ((mutualInfoRV (U_c c) (V_c c) (P_c c)).toReal / Real.log 2) := by
  have hmarg : ∀ (b : β) (c : γ),
      (P.map fun ω ↦ (V ω, C ω)).real {(b, c)} =
        w c * ((P_c c).map (V_c c)).real {b} := by
    intro b c
    rw [map_prod_drop_mid_real_singleton hU hV hC b c]
    have hfst : (P_c c).map (V_c c) = ((P_c c).map fun ω_c ↦ (U_c c ω_c, V_c c ω_c)).snd :=
      (Measure.snd_map_prodMk₀ (hU_c c) (hV_c c)).symm
    rw [hfst, snd_real_singleton_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hjoint a b c]
    congr 1
    rw [Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable ((hV_c c).prodMk (hU_c c)) (measurableSet_singleton _),
      Measure.map_apply_of_aemeasurable ((hU_c c).prodMk (hV_c c)) (measurableSet_singleton _)]
    congr 2
    ext ω_c
    simp [and_comm]
  rw [condMutualInfoBase2_def,
    condMutualInfoRVReal_comm hU hV hC,
    condMutualInfoRVReal_eq_cond_sub hV hU hC,
    condEntropyRVReal_def,
    condEntropyReal_disintegration_single hmarg,
    condEntropyRVReal_disintegration (fun b a c ↦ hjoint a b c),
    ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hcomm : mutualInfoRV (U_c c) (V_c c) (P_c c) = mutualInfoRV (V_c c) (U_c c) (P_c c) :=
    mutualInfoRV_comm (hU_c c) (hV_c c)
  rw [hcomm, toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hV_c c) (hU_c c),
    shannonEntropyRVReal_def]
  ring

/-- **Disintegration of `condMutualInfoBase2` into `channelMutualInfo`** (Fact 2, Equation (20c)):
when $(V, (U, C))$ under $P$ disintegrates along $c \in \gamma$ with weights $w(c)$ and channel
joint distributions `channelJointPMF (p_c c) Wch`, one has
$I_2(U; V \mid C) = \sum_{c \in \gamma} w(c)\, I(p_c(c), W_{\mathrm{ch}})$. -/
theorem condMutualInfoBase2_disintegration_channelMutualInfo [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {U : Ω → α} {V : Ω → β} {C : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (p_c : γ → PMF α) (Wch : DiscreteChannel α β) {w : γ → ℝ}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hC : AEMeasurable C P)
    (hjoint : ∀ (a : α) (b : β) (c : γ),
      (P.map fun ω ↦ (V ω, (U ω, C ω))).real {(b, (a, c))} =
        w c * (channelJointPMF (p_c c) Wch (a, b)).toReal) :
    condMutualInfoBase2 U V C P =
      ∑ c : γ, w c * channelMutualInfo (p_c c) Wch := by
  rw [condMutualInfoBase2_disintegration_unit
    (Ω_c := fun _ ↦ α × β) (U_c := fun _ ↦ Prod.fst) (V_c := fun _ ↦ Prod.snd)
    (P_c := fun c ↦ (channelJointPMF (p_c c) Wch).toMeasure)
    hU hV hC (fun _ ↦ measurable_fst.aemeasurable) (fun _ ↦ measurable_snd.aemeasurable)]
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [mutualInfoRV_def, show (fun ω : α × β ↦ (ω.1, ω.2)) = id from rfl, Measure.map_id,
      toReal_mutualInfo_channelJointPMF]
  · intro a b c
    rw [hjoint a b c]
    congr 1
    rw [Measure.real,
      Measure.map_apply (measurable_snd.prodMk measurable_fst) (measurableSet_singleton (b, a)),
      show (fun z : α × β ↦ (z.2, z.1)) ⁻¹' ({(b, a)} : Set (β × α)) = {(a, b)} by
        ext ⟨a', b'⟩; simp [and_comm],
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (a, b))]

private lemma measurable_of_fintype {Ω₁ S : Type*} [Finite Ω₁]
    [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁] [MeasurableSpace S] (g : Ω₁ → S) :
    Measurable g := fun t _ ↦ by
  classical
  let _ : Fintype Ω₁ := Fintype.ofFinite Ω₁
  rw [show g ⁻¹' t = ↑(Finset.univ.filter fun ω ↦ g ω ∈ t) by ext ω; simp]
  exact Finset.measurableSet _

private lemma toMeasure_map_real_singleton {Ω₁ S : Type*} [Fintype Ω₁] [DecidableEq S]
    [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (p : PMF Ω₁) (g : Ω₁ → S) (s : S) :
    (p.toMeasure.map g).real {s} =
      (∑ ω : Ω₁, if g ω = s then p ω else 0).toReal := by
  rw [Measure.real, Measure.map_apply (measurable_of_fintype g) (measurableSet_singleton s),
    PMF.toMeasure_apply_fintype]
  congr 1
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases h : g ω = s <;> simp [Set.mem_preimage, h]

private lemma instMeasurableSpaceProd_top_eq_top (δ γ : Type*) [Finite δ] [Finite γ] :
    @Prod.instMeasurableSpace δ γ ⊤ ⊤ = ⊤ := by
  let _ : Fintype δ := Fintype.ofFinite δ
  let _ : Fintype γ := Fintype.ofFinite γ
  let _ : MeasurableSpace δ := ⊤
  let _ : MeasurableSpace γ := ⊤
  have _ : MeasurableSingletonClass δ := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass γ := ⟨fun _ ↦ trivial⟩
  ext s
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  classical
  rw [show s = ↑(Finset.univ.filter (· ∈ s)) by ext x; simp]
  exact Finset.measurableSet _

/-- **PMF-level conditional mutual information disintegration theorem** on discrete measurable
spaces (`⊤`): when the joint `PMF` $p$ on $\Omega$ satisfies
$\sum_{\omega} \mathbf{1}_{(U(\omega), V(\omega), Z(\omega), C(\omega)) = (a, b, d, c)}\, p(\omega)
= w(c) \cdot p_c(c)(a, b, d)$ in $\mathbb{R}_{\ge 0}^\infty$ for weights $w : \gamma \to
\mathbb{R}_{\ge 0}^\infty$ and fiber `PMF`s
$p_c(c) \in \mathrm{PMF}(\alpha \times \beta \times \delta)$, one has
$I_2(U; V \mid Z, C) = \sum_{c \in \gamma} w(c)_{\mathbb{R}}\,
I_2(\mathrm{fst}; \mathrm{snd.fst} \mid \mathrm{snd.snd})_{p_c(c)}$. -/
theorem condMutualInfoBase2_toMeasure_disintegration
    [Fintype Ω] [Fintype α] [Fintype β] [Fintype δ] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq δ] [DecidableEq γ]
    (p : PMF Ω) (U : Ω → α) (V : Ω → β) (Z : Ω → δ) (C : Ω → γ)
    (w : γ → ℝ≥0∞)
    (p_c : γ → PMF (α × β × δ))
    (hjoint : ∀ (a : α) (b : β) (d : δ) (c : γ),
      (∑ ω : Ω, if U ω = a ∧ V ω = b ∧ Z ω = d ∧ C ω = c then p ω else 0) =
        w c * p_c c (a, b, d)) :
    @condMutualInfoBase2 Ω α β (δ × γ) ⊤ _ _ _ ⊤ ⊤ ⊤
      U V (fun ω ↦ (Z ω, C ω)) (@PMF.toMeasure Ω ⊤ p) =
    ∑ c : γ, (w c).toReal *
      @condMutualInfoBase2 (α × β × δ) α β δ ⊤ _ _ _ ⊤ ⊤ ⊤
        (fun z ↦ z.1) (fun z ↦ z.2.1) (fun z ↦ z.2.2)
        (@PMF.toMeasure (α × β × δ) ⊤ (p_c c)) := by
  rw [← instMeasurableSpaceProd_top_eq_top δ γ]
  let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace (α × β × δ) := ⊤
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  let _ : MeasurableSpace δ := ⊤
  let _ : MeasurableSpace γ := ⊤
  have _ : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (α × β × δ) := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass δ := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass γ := ⟨fun _ ↦ trivial⟩
  refine condMutualInfoBase2_disintegration
    (Ω_c := fun _ ↦ α × β × δ)
    (U_c := fun _ z ↦ z.1) (V_c := fun _ z ↦ z.2.1) (Z_c := fun _ z ↦ z.2.2)
    (P_c := fun c ↦ @PMF.toMeasure (α × β × δ) ⊤ (p_c c))
    (w := fun c ↦ (w c).toReal)
    (measurable_of_fintype U).aemeasurable (measurable_of_fintype V).aemeasurable
    (measurable_of_fintype Z).aemeasurable (measurable_of_fintype C).aemeasurable
    (fun _ ↦ (measurable_of_fintype _).aemeasurable)
    (fun _ ↦ (measurable_of_fintype _).aemeasurable)
    (fun _ ↦ (measurable_of_fintype _).aemeasurable)
    (fun a b d c ↦ ?_)
  rw [toMeasure_map_real_singleton, toMeasure_map_real_singleton, ← ENNReal.toReal_mul]
  congr 1
  have hrhs : (∑ z : α × β × δ, if (z.2.1, z.1, z.2.2) = (b, a, d) then p_c c z else 0) =
      p_c c (a, b, d) := by
    rw [Finset.sum_eq_single (a, b, d)]
    · simp
    · intro ⟨a', b', d'⟩ _ hne
      refine ite_eq_right fun h ↦ hne ?_
      rcases Prod.ext_iff.mp h with ⟨hb, had⟩
      rcases Prod.ext_iff.mp had with ⟨ha, hd⟩
      subst ha hb hd; rfl
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  rw [hrhs, ← hjoint a b d c]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases h : U ω = a ∧ V ω = b ∧ Z ω = d ∧ C ω = c
  · rw [ite_eq_left (by simp [h.1, h.2.1, h.2.2.1, h.2.2.2]), ite_eq_left h]
  · rw [ite_eq_right (by intro h'; exact h ⟨(Prod.ext_iff.mp (Prod.ext_iff.mp h').2).1,
      (Prod.ext_iff.mp h').1,
      (Prod.ext_iff.mp (Prod.ext_iff.mp (Prod.ext_iff.mp h').2).2).1,
      (Prod.ext_iff.mp (Prod.ext_iff.mp (Prod.ext_iff.mp h').2).2).2⟩), ite_eq_right h]

/-- **PMF-level disintegration of `condMutualInfoBase2` into `channelMutualInfo`** on discrete
measurable spaces (`⊤`): when
$\sum_{\omega} \mathbf{1}_{(U(\omega), V(\omega), C(\omega)) = (a, b, c)}\, p(\omega) =
w(c) \cdot \mathrm{channelJointPMF}(p_c(c), W_{\mathrm{ch}})(a, b)$ in $\mathbb{R}_{\ge 0}^\infty$,
$I_2(U; V \mid C) = \sum_{c \in \gamma} w(c)_{\mathbb{R}}\, I(p_c(c), W_{\mathrm{ch}})$. -/
theorem condMutualInfoBase2_toMeasure_disintegration_channelMutualInfo
    [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (p : PMF Ω) (U : Ω → α) (V : Ω → β) (C : Ω → γ)
    (w : γ → ℝ≥0∞)
    (p_c : γ → PMF α) (Wch : DiscreteChannel α β)
    (hjoint : ∀ (a : α) (b : β) (c : γ),
      (∑ ω : Ω, if U ω = a ∧ V ω = b ∧ C ω = c then p ω else 0) =
        w c * channelJointPMF (p_c c) Wch (a, b)) :
    @condMutualInfoBase2 Ω α β γ ⊤ _ _ _ ⊤ ⊤ ⊤
      U V C (@PMF.toMeasure Ω ⊤ p) =
    ∑ c : γ, (w c).toReal * channelMutualInfo (p_c c) Wch := by
  let _ : MeasurableSpace Ω := ⊤
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  let _ : MeasurableSpace γ := ⊤
  have _ : MeasurableSingletonClass Ω := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass γ := ⟨fun _ ↦ trivial⟩
  refine condMutualInfoBase2_disintegration_channelMutualInfo p_c Wch
    (measurable_of_fintype U).aemeasurable (measurable_of_fintype V).aemeasurable
    (measurable_of_fintype C).aemeasurable (fun a b c ↦ ?_)
  rw [toMeasure_map_real_singleton, ← ENNReal.toReal_mul, ← hjoint a b c]
  congr 1
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases h : U ω = a ∧ V ω = b ∧ C ω = c
  · rw [ite_eq_left (by simp [h.1, h.2.1, h.2.2]), ite_eq_left h]
  · rw [ite_eq_right (by intro h'; exact h ⟨(Prod.ext_iff.mp (Prod.ext_iff.mp h').2).1,
      (Prod.ext_iff.mp h').1, (Prod.ext_iff.mp (Prod.ext_iff.mp h').2).2⟩), ite_eq_right h]

variable [Fintype X₁] [Fintype X₂] [Fintype Y]

/-- Inclusive prefix $w_{1:t} : \mathrm{Fin}(t + 1) \to \alpha$ of $w : \mathrm{Fin}\,n \to \alpha$
up to and including step $t : \mathrm{Fin}\,n$. -/
@[expose]
def inclusivePrefix {n : ℕ} (t : Fin n) (w : Fin n → α) : Fin (t.val + 1) → α :=
  fun j ↦ w ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩

/-- Definitional unfolding of `inclusivePrefix`. -/
lemma inclusivePrefix_def {n : ℕ} (t : Fin n) (w : Fin n → α) :
    inclusivePrefix t w = fun j ↦ w ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩ := by rfl

/-- Evaluating `inclusivePrefix t w` at `Fin.last t.val` returns the current symbol `w t`. -/
@[simp, grind =]
theorem inclusivePrefix_last {n : ℕ} (t : Fin n) (w : Fin n → α) :
    inclusivePrefix t w (Fin.last t.val) = w t := by rfl

/-- Evaluating `inclusivePrefix t w` at `j.castSucc` agrees with `historyPrefix t w j`. -/
@[simp, grind =]
theorem inclusivePrefix_castSucc {n : ℕ} (t : Fin n) (w : Fin n → α) (j : Fin t.val) :
    inclusivePrefix t w j.castSucc = historyPrefix t w j := by rfl

/-- Step-$t$ conditional mutual information $I(X^1_t; Y_t \mid X^2_{1:t}, Y_{1:t-1})$ (in bits)
for user 1 under $(Q, q)$ (Equations (9c), (20a), (27a)). -/
@[expose]
def stepDirectedInfoUser1 {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n)
    (t : Fin n) : ℝ :=
  @condMutualInfoBase2 ((Fin n → X₁) × (Fin n → X₂) × (Fin n → Y))
    X₁ Y ((Fin (t.val + 1) → X₂) × (Fin t.val → Y)) ⊤ _ _ _ ⊤ ⊤ ⊤
    (fun w ↦ w.1 t)
    (fun w ↦ w.2.2 t)
    (fun w ↦ (inclusivePrefix t w.2.1, historyPrefix t w.2.2))
    (causalTrajectoryMeasure Q q)

/-- Step-$t$ conditional mutual information $I(X^2_t; Y_t \mid X^1_{1:t}, Y_{1:t-1})$ (in bits)
for user 2 under $(Q, q)$ (Equations (9c), (20b), (27b)). -/
@[expose]
def stepDirectedInfoUser2 {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n)
    (t : Fin n) : ℝ :=
  @condMutualInfoBase2 ((Fin n → X₁) × (Fin n → X₂) × (Fin n → Y))
    X₂ Y ((Fin (t.val + 1) → X₁) × (Fin t.val → Y)) ⊤ _ _ _ ⊤ ⊤ ⊤
    (fun w ↦ w.2.1 t)
    (fun w ↦ w.2.2 t)
    (fun w ↦ (inclusivePrefix t w.1, historyPrefix t w.2.2))
    (causalTrajectoryMeasure Q q)

/-- Step-$t$ conditional mutual information $I(X^1_t, X^2_t; Y_t \mid Y_{1:t-1})$ (in bits)
for the joint inputs under $(Q, q)$ (Equations (9c), (20c), (27c)). -/
@[expose]
def stepDirectedInfoSum {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n)
    (t : Fin n) : ℝ :=
  @condMutualInfoBase2 ((Fin n → X₁) × (Fin n → X₂) × (Fin n → Y))
    (X₁ × X₂) Y (Fin t.val → Y) ⊤ _ _ _ ⊤ ⊤ ⊤
    (fun w ↦ (w.1 t, w.2.1 t))
    (fun w ↦ w.2.2 t)
    (fun w ↦ historyPrefix t w.2.2)
    (causalTrajectoryMeasure Q q)

/-- Normalized $n$-letter directed information $I_n(X^1 \to Y \parallel X^2) =
\frac{1}{n} \sum_{t=1}^n I(X^1_t; Y_t \mid X^2_{1:t}, Y_{1:t-1})$ (Fact 1, line 301). -/
def directedInfoUser1 {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) : ℝ :=
  (∑ t : Fin n, stepDirectedInfoUser1 Q q t) / (n : ℝ)

/-- Definitional unfolding of `directedInfoUser1`. -/
lemma directedInfoUser1_def {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) :
    directedInfoUser1 Q q = (∑ t : Fin n, stepDirectedInfoUser1 Q q t) / (n : ℝ) := by rfl

/-- Normalized $n$-letter directed information $I_n(X^2 \to Y \parallel X^1) =
\frac{1}{n} \sum_{t=1}^n I(X^2_t; Y_t \mid X^1_{1:t}, Y_{1:t-1})$ (Fact 1, line 301). -/
def directedInfoUser2 {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) : ℝ :=
  (∑ t : Fin n, stepDirectedInfoUser2 Q q t) / (n : ℝ)

/-- Definitional unfolding of `directedInfoUser2`. -/
lemma directedInfoUser2_def {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) :
    directedInfoUser2 Q q = (∑ t : Fin n, stepDirectedInfoUser2 Q q t) / (n : ℝ) := by rfl

/-- Normalized $n$-letter directed information $I_n(X^1, X^2 \to Y) =
\frac{1}{n} \sum_{t=1}^n I(X^1_t, X^2_t; Y_t \mid Y_{1:t-1})$ (Fact 1, line 301). -/
def directedInfoSum {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) : ℝ :=
  (∑ t : Fin n, stepDirectedInfoSum Q q t) / (n : ℝ)

/-- Definitional unfolding of `directedInfoSum`. -/
lemma directedInfoSum_def {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) :
    directedInfoSum Q q = (∑ t : Fin n, stepDirectedInfoSum Q q t) / (n : ℝ) := by rfl

/-- Nonnegativity of `stepDirectedInfoUser1 Q q t`. -/
theorem stepDirectedInfoUser1_nonneg {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y n) (t : Fin n) :
    0 ≤ stepDirectedInfoUser1 Q q t := by
  let _ : MeasurableSpace ((Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)) := ⊤
  let _ : MeasurableSpace X₁ := ⊤
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSpace ((Fin (t.val + 1) → X₂) × (Fin t.val → Y)) := ⊤
  have _ : MeasurableSingletonClass X₁ := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass ((Fin (t.val + 1) → X₂) × (Fin t.val → Y)) :=
    ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (causalTrajectoryMeasure Q q) := by
    dsimp [causalTrajectoryMeasure]; infer_instance
  exact condMutualInfoBase2_nonneg Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable

/-- Nonnegativity of `stepDirectedInfoUser2 Q q t`. -/
theorem stepDirectedInfoUser2_nonneg {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y n) (t : Fin n) :
    0 ≤ stepDirectedInfoUser2 Q q t := by
  let _ : MeasurableSpace ((Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)) := ⊤
  let _ : MeasurableSpace X₂ := ⊤
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSpace ((Fin (t.val + 1) → X₁) × (Fin t.val → Y)) := ⊤
  have _ : MeasurableSingletonClass X₂ := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass ((Fin (t.val + 1) → X₁) × (Fin t.val → Y)) :=
    ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (causalTrajectoryMeasure Q q) := by
    dsimp [causalTrajectoryMeasure]; infer_instance
  exact condMutualInfoBase2_nonneg Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable

/-- Nonnegativity of `stepDirectedInfoSum Q q t`. -/
theorem stepDirectedInfoSum_nonneg {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y n) (t : Fin n) :
    0 ≤ stepDirectedInfoSum Q q t := by
  let _ : MeasurableSpace ((Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)) := ⊤
  let _ : MeasurableSpace (X₁ × X₂) := ⊤
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSpace (Fin t.val → Y) := ⊤
  have _ : MeasurableSingletonClass (X₁ × X₂) := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (Fin t.val → Y) := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (causalTrajectoryMeasure Q q) := by
    dsimp [causalTrajectoryMeasure]; infer_instance
  exact condMutualInfoBase2_nonneg Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable

/-- Nonnegativity of `directedInfoUser1 Q q`. -/
theorem directedInfoUser1_nonneg {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y n) : 0 ≤ directedInfoUser1 Q q :=
  div_nonneg (Finset.sum_nonneg fun t _ ↦ stepDirectedInfoUser1_nonneg Q q t) (Nat.cast_nonneg n)

/-- Nonnegativity of `directedInfoUser2 Q q`. -/
theorem directedInfoUser2_nonneg {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y n) : 0 ≤ directedInfoUser2 Q q :=
  div_nonneg (Finset.sum_nonneg fun t _ ↦ stepDirectedInfoUser2_nonneg Q q t) (Nat.cast_nonneg n)

/-- Nonnegativity of `directedInfoSum Q q`. -/
theorem directedInfoSum_nonneg {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y n) : 0 ≤ directedInfoSum Q q :=
  div_nonneg (Finset.sum_nonneg fun t _ ↦ stepDirectedInfoSum_nonneg Q q t) (Nat.cast_nonneg n)

end DirectedInformation

/-! ### Rate regions $\mathcal{R}_n$, $\mathcal{C}_n$, $\mathcal{C}_{\mathrm{FB}}$, and
scalarization $C_n(\underline{\lambda})$ -/

section RateRegionsAndScalarization

variable {X₁ X₂ Y : Type*}

/-- Nonnegative multiplier triple $\underline{\lambda} = (\lambda_1, \lambda_2, \lambda_3) \in
\mathbb{R}^3_+$ for the supporting-hyperplane representation of $\mathcal{C}_n$ (Equation (8)). -/
@[ext]
structure RateWeights where
  /-- Weight $\lambda_1 \ge 0$ on $R_1$. -/
  lam₁ : ℝ
  /-- Weight $\lambda_2 \ge 0$ on $R_2$. -/
  lam₂ : ℝ
  /-- Weight $\lambda_3 \ge 0$ on the sum rate $R_1 + R_2$. -/
  lam₃ : ℝ
  /-- Nonnegativity of $\lambda_1$. -/
  lam₁_nonneg : 0 ≤ lam₁
  /-- Nonnegativity of $\lambda_2$. -/
  lam₂_nonneg : 0 ≤ lam₂
  /-- Nonnegativity of $\lambda_3$. -/
  lam₃_nonneg : 0 ≤ lam₃

/-- Linear rate functional $\lambda_1 R_1 + \lambda_2 R_2 + \lambda_3 (R_1 + R_2)$ appearing on the
left-hand side of Equation (8). -/
def weightedRate (lam : RateWeights) (R : ℝ × ℝ) : ℝ :=
  lam.lam₁ * R.1 + lam.lam₂ * R.2 + lam.lam₃ * (R.1 + R.2)

/-- Definitional unfolding of `weightedRate`. -/
lemma weightedRate_def (lam : RateWeights) (R : ℝ × ℝ) :
    weightedRate lam R = lam.lam₁ * R.1 + lam.lam₂ * R.2 + lam.lam₃ * (R.1 + R.2) := by rfl

variable [Fintype X₁] [Fintype X₂] [Fintype Y]

/-- Pentagon rate region for a single causal feedback input distribution pair $q \in \mathcal{P}_n$
(Equation (5), lines 293–299):
$\{(R_1, R_2) \in \mathbb{R}^2 : 0 \le R_1 \le I_n(X^1 \to Y \parallel X^2),\;
0 \le R_2 \le I_n(X^2 \to Y \parallel X^1),\; 0 \le R_1 + R_2 \le I_n(X^1, X^2 \to Y)\}$. -/
def directedRatePentagon {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n) :
    Set (ℝ × ℝ) :=
  {R : ℝ × ℝ |
    0 ≤ R.1 ∧ R.1 ≤ directedInfoUser1 Q q ∧
    0 ≤ R.2 ∧ R.2 ≤ directedInfoUser2 Q q ∧
    0 ≤ R.1 + R.2 ∧ R.1 + R.2 ≤ directedInfoSum Q q}

/-- Definitional unfolding of `directedRatePentagon`. -/
lemma directedRatePentagon_def {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y n) :
    directedRatePentagon Q q =
      {R : ℝ × ℝ |
        0 ≤ R.1 ∧ R.1 ≤ directedInfoUser1 Q q ∧
        0 ≤ R.2 ∧ R.2 ≤ directedInfoUser2 Q q ∧
        0 ≤ R.1 + R.2 ∧ R.1 + R.2 ≤ directedInfoSum Q q} := by rfl

/-- Membership characterization for `directedRatePentagon Q q`. -/
@[grind =]
theorem mem_directedRatePentagon_iff {n : ℕ} {Q : DiscreteMAC X₁ X₂ Y}
    {q : CausalInputPair X₁ X₂ Y n} {R : ℝ × ℝ} :
    R ∈ directedRatePentagon Q q ↔
      0 ≤ R.1 ∧ R.1 ≤ directedInfoUser1 Q q ∧
      0 ≤ R.2 ∧ R.2 ≤ directedInfoUser2 Q q ∧
      0 ≤ R.1 + R.2 ∧ R.1 + R.2 ≤ directedInfoSum Q q := Iff.rfl

/-- The zero rate pair `(0, 0)` always belongs to `directedRatePentagon Q q`. -/
theorem zero_mem_directedRatePentagon {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y n) :
    (0, 0) ∈ directedRatePentagon Q q := by
  simp [mem_directedRatePentagon_iff, directedInfoUser1_nonneg, directedInfoUser2_nonneg,
    directedInfoSum_nonneg]

/-- Union rate region $\mathcal{R}_n(Q) = \bigcup_{q \in \mathcal{P}_n}
\mathrm{directedRatePentagon}(Q, q)$ (Equation (5), lines 293–299). -/
def directedRateRegion (Q : DiscreteMAC X₁ X₂ Y) (n : ℕ) : Set (ℝ × ℝ) :=
  ⋃ q : CausalInputPair X₁ X₂ Y n, directedRatePentagon Q q

/-- Definitional unfolding of `directedRateRegion`. -/
lemma directedRateRegion_def (Q : DiscreteMAC X₁ X₂ Y) (n : ℕ) :
    directedRateRegion Q n = ⋃ q : CausalInputPair X₁ X₂ Y n, directedRatePentagon Q q := by rfl

/-- Directed information $n$-th inner bound region
$\mathcal{C}_n(Q) = \mathrm{co}(\mathcal{R}_n(Q))$ (Fact 1, line 290). -/
def directedInnerBoundRegion (Q : DiscreteMAC X₁ X₂ Y) (n : ℕ) : Set (ℝ × ℝ) :=
  convexHull ℝ (directedRateRegion Q n)

/-- Definitional unfolding of `directedInnerBoundRegion`. -/
lemma directedInnerBoundRegion_def (Q : DiscreteMAC X₁ X₂ Y) (n : ℕ) :
    directedInnerBoundRegion Q n = convexHull ℝ (directedRateRegion Q n) := by rfl

/-- Convexity of `directedInnerBoundRegion Q n`. -/
theorem convex_directedInnerBoundRegion (Q : DiscreteMAC X₁ X₂ Y) (n : ℕ) :
    Convex ℝ (directedInnerBoundRegion Q n) :=
  convex_convexHull ℝ (directedRateRegion Q n)

/-- Multi-letter feedback capacity region $\mathcal{C}_{\mathrm{FB}}(Q) =
\bigcup_{n=1}^\infty \mathcal{C}_n(Q)$ of the discrete memoryless MAC-NF (Fact 1, line 288). -/
def feedbackCapacityRegion (Q : DiscreteMAC X₁ X₂ Y) : Set (ℝ × ℝ) :=
  ⋃ n : {k : ℕ // 1 ≤ k}, directedInnerBoundRegion Q n.val

/-- Definitional unfolding of `feedbackCapacityRegion`. -/
lemma feedbackCapacityRegion_def (Q : DiscreteMAC X₁ X₂ Y) :
    feedbackCapacityRegion Q = ⋃ n : {k : ℕ // 1 ≤ k}, directedInnerBoundRegion Q n.val := by rfl

/-- Weighted directed information $I_n(\underline{\lambda}; q) =
\lambda_1 I_n(X^1 \to Y \parallel X^2) + \lambda_2 I_n(X^2 \to Y \parallel X^1) +
\lambda_3 I_n(X^1, X^2 \to Y)$ (Equation (9b), lines 329–332). -/
def weightedDirectedInfo {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n)
    (lam : RateWeights) : ℝ :=
  lam.lam₁ * directedInfoUser1 Q q +
    lam.lam₂ * directedInfoUser2 Q q +
    lam.lam₃ * directedInfoSum Q q

/-- Definitional unfolding of `weightedDirectedInfo`. -/
lemma weightedDirectedInfo_def {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y) (q : CausalInputPair X₁ X₂ Y n)
    (lam : RateWeights) :
    weightedDirectedInfo Q q lam =
      lam.lam₁ * directedInfoUser1 Q q +
        lam.lam₂ * directedInfoUser2 Q q +
        lam.lam₃ * directedInfoSum Q q := by rfl

/-- **Stepwise decomposition of `weightedDirectedInfo` (Equation (9c), lines 333–335)**:
$I_n(\underline{\lambda}; q) = \frac{1}{n} \sum_{t=1}^n [\lambda_1 I(X^1_t; Y_t \mid X^2_{1:t},
Y_{1:t-1}) + \lambda_2 I(X^2_t; Y_t \mid X^1_{1:t}, Y_{1:t-1}) + \lambda_3 I(X^1_t, X^2_t; Y_t
\mid Y_{1:t-1})]$. -/
theorem weightedDirectedInfo_eq_sum_steps {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y n) (lam : RateWeights) :
    weightedDirectedInfo Q q lam =
      (∑ t : Fin n,
        (lam.lam₁ * stepDirectedInfoUser1 Q q t +
          lam.lam₂ * stepDirectedInfoUser2 Q q t +
          lam.lam₃ * stepDirectedInfoSum Q q t)) / (n : ℝ) := by
  rw [weightedDirectedInfo_def, directedInfoUser1_def, directedInfoUser2_def, directedInfoSum_def]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Nonnegativity of `weightedDirectedInfo Q q lam`. -/
theorem weightedDirectedInfo_nonneg {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y n) (lam : RateWeights) :
    0 ≤ weightedDirectedInfo Q q lam := by
  rw [weightedDirectedInfo_def]
  have h1 := mul_nonneg lam.lam₁_nonneg (directedInfoUser1_nonneg Q q)
  have h2 := mul_nonneg lam.lam₂_nonneg (directedInfoUser2_nonneg Q q)
  have h3 := mul_nonneg lam.lam₃_nonneg (directedInfoSum_nonneg Q q)
  linarith

/-- **Exact supporting-hyperplane characterization of a single pentagon**: a rate pair
$(R_1, R_2)$ with $R_1, R_2 \ge 0$ lies in `directedRatePentagon Q q` if and only if
$\lambda_1 R_1 + \lambda_2 R_2 + \lambda_3 (R_1 + R_2) \le I_n(\underline{\lambda}; q)$ for all
$\underline{\lambda} \in \mathbb{R}^3_+$. -/
theorem mem_directedRatePentagon_iff_forall_lambda {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y n) (R : ℝ × ℝ) :
    R ∈ directedRatePentagon Q q ↔
      0 ≤ R.1 ∧ 0 ≤ R.2 ∧
        ∀ lam : RateWeights, weightedRate lam R ≤ weightedDirectedInfo Q q lam := by
  rw [mem_directedRatePentagon_iff]
  refine ⟨fun ⟨hR1_nn, hR1, hR2_nn, hR2, _, hRsum⟩ ↦ ⟨hR1_nn, hR2_nn, fun lam ↦ ?_⟩,
    fun ⟨hR1_nn, hR2_nn, hall⟩ ↦ ?_⟩
  · rw [weightedRate_def, weightedDirectedInfo_def]
    have h1 := mul_le_mul_of_nonneg_left hR1 lam.lam₁_nonneg
    have h2 := mul_le_mul_of_nonneg_left hR2 lam.lam₂_nonneg
    have h3 := mul_le_mul_of_nonneg_left hRsum lam.lam₃_nonneg
    linarith
  · have h1 := hall ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl⟩
    have h2 := hall ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl⟩
    have h3 := hall ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one⟩
    simp only [weightedRate_def, weightedDirectedInfo_def, one_mul, zero_mul, add_zero,
      zero_add] at h1 h2 h3
    exact ⟨hR1_nn, h1, hR2_nn, h2, add_nonneg hR1_nn hR2_nn, h3⟩

/-- Optimal scalarized directed information $C_n(\underline{\lambda}) =
\sup_{q \in \mathcal{P}_n} I_n(\underline{\lambda}; q)$ (Equation (9a), line 328). -/
@[expose]
def supWeightedDirectedInfo (Q : DiscreteMAC X₁ X₂ Y) (n : ℕ) (lam : RateWeights) : ℝ :=
  sSup (Set.range fun q : CausalInputPair X₁ X₂ Y n ↦ weightedDirectedInfo Q q lam)

/-- Definitional unfolding of `supWeightedDirectedInfo`. -/
lemma supWeightedDirectedInfo_def (Q : DiscreteMAC X₁ X₂ Y) (n : ℕ) (lam : RateWeights) :
    supWeightedDirectedInfo Q n lam =
      sSup (Set.range fun q : CausalInputPair X₁ X₂ Y n ↦ weightedDirectedInfo Q q lam) := by rfl

/-- Supporting-hyperplane dual representation of the $n$-th inner bound region
(Equation (8), , lines 320–323):
$\{(R_1, R_2) \ge 0 : \forall \underline{\lambda} \in \mathbb{R}^3_+,\;
\lambda_1 R_1 + \lambda_2 R_2 + \lambda_3 (R_1 + R_2) \le C_n(\underline{\lambda})\}$. -/
def dualInnerBoundRegion (Q : DiscreteMAC X₁ X₂ Y) (n : ℕ) : Set (ℝ × ℝ) :=
  {R : ℝ × ℝ |
    0 ≤ R.1 ∧ 0 ≤ R.2 ∧
      ∀ lam : RateWeights, weightedRate lam R ≤ supWeightedDirectedInfo Q n lam}

/-- Definitional unfolding of `dualInnerBoundRegion`. -/
lemma dualInnerBoundRegion_def (Q : DiscreteMAC X₁ X₂ Y) (n : ℕ) :
    dualInnerBoundRegion Q n =
      {R : ℝ × ℝ |
        0 ≤ R.1 ∧ 0 ≤ R.2 ∧
          ∀ lam : RateWeights, weightedRate lam R ≤ supWeightedDirectedInfo Q n lam} := by rfl

/-- Convexity of `dualInnerBoundRegion Q n`. -/
theorem convex_dualInnerBoundRegion (Q : DiscreteMAC X₁ X₂ Y) (n : ℕ) :
    Convex ℝ (dualInnerBoundRegion Q n) := by
  rintro ⟨R₁, R₂⟩ ⟨hR₁_1, hR₁_2, hR₁_lam⟩ ⟨S₁, S₂⟩ ⟨hS₁_1, hS₁_2, hS₁_lam⟩ a b ha hb hab
  refine ⟨by dsimp; positivity, by dsimp; positivity, fun lam ↦ ?_⟩
  have hlin : weightedRate lam (a • (R₁, R₂) + b • (S₁, S₂)) =
      a * weightedRate lam (R₁, R₂) + b * weightedRate lam (S₁, S₂) := by
    change weightedRate lam (a * R₁ + b * S₁, a * R₂ + b * S₂) = _
    simp only [weightedRate_def]
    ring
  rw [hlin]
  calc a * weightedRate lam (R₁, R₂) + b * weightedRate lam (S₁, S₂)
      ≤ a * supWeightedDirectedInfo Q n lam + b * supWeightedDirectedInfo Q n lam :=
        add_le_add (mul_le_mul_of_nonneg_left (hR₁_lam lam) ha)
          (mul_le_mul_of_nonneg_left (hS₁_lam lam) hb)
    _ = supWeightedDirectedInfo Q n lam := by rw [← add_mul, hab, one_mul]

private lemma condMutualInfoBase2_le_logb_card_right {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoBase2 U V W P ≤ Real.logb 2 (Fintype.card β) := by
  have _ : IsProbabilityMeasure (P.map V) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hV MeasurableSet.univ, Set.preimage_univ,
          measure_univ]⟩
  have h1 : condMutualInfoRVReal U V W P ≤ Real.log (Fintype.card β) := by
    rw [condMutualInfoRVReal_comm hU hV hW, condMutualInfoRVReal_eq_cond_sub hV hU hW]
    have hnn := condEntropyRVReal_nonneg V (fun ω ↦ (U ω, W ω)) P
    have hle1 := condEntropyRVReal_le_shannonEntropyRVReal hV hW
    have hle2 : shannonEntropyRVReal V P ≤ Real.log (Fintype.card β) := by
      rw [shannonEntropyRVReal_def]
      exact shannonEntropyReal_le_log_card (P.map V)
    linarith
  rw [condMutualInfoBase2_def, Real.logb]
  exact div_le_div_of_nonneg_right h1 (Real.log_pos (by norm_num)).le

private lemma stepDirectedInfo_le_logb_card {n : ℕ} (Q : DiscreteMAC X₁ X₂ Y)
    (q : CausalInputPair X₁ X₂ Y n) (t : Fin n) :
    stepDirectedInfoUser1 Q q t ≤ Real.logb 2 (Fintype.card Y) ∧
      stepDirectedInfoUser2 Q q t ≤ Real.logb 2 (Fintype.card Y) ∧
      stepDirectedInfoSum Q q t ≤ Real.logb 2 (Fintype.card Y) := by
  let _ : MeasurableSpace ((Fin n → X₁) × (Fin n → X₂) × (Fin n → Y)) := ⊤
  let _ : MeasurableSpace X₁ := ⊤
  let _ : MeasurableSpace X₂ := ⊤
  let _ : MeasurableSpace (X₁ × X₂) := ⊤
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSpace (Fin t.val → Y) := ⊤
  let _ : MeasurableSpace ((Fin (t.val + 1) → X₁) × (Fin t.val → Y)) := ⊤
  let _ : MeasurableSpace ((Fin (t.val + 1) → X₂) × (Fin t.val → Y)) := ⊤
  have _ : MeasurableSingletonClass X₁ := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass X₂ := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (X₁ × X₂) := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (Fin t.val → Y) := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass ((Fin (t.val + 1) → X₁) × (Fin t.val → Y)) :=
    ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass ((Fin (t.val + 1) → X₂) × (Fin t.val → Y)) :=
    ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (causalTrajectoryMeasure Q q) := by
    dsimp [causalTrajectoryMeasure]; infer_instance
  exact ⟨condMutualInfoBase2_le_logb_card_right Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
    condMutualInfoBase2_le_logb_card_right Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
    condMutualInfoBase2_le_logb_card_right Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable⟩

/-- Every `weightedDirectedInfo Q q lam` is bounded above by
`(lam.lam₁ + lam.lam₂ + lam.lam₃) * max 0 (Real.logb 2 (Fintype.card Y))`. -/
theorem bddAbove_range_weightedDirectedInfo (Q : DiscreteMAC X₁ X₂ Y) (n : ℕ)
    (lam : RateWeights) :
    BddAbove (Set.range fun q : CausalInputPair X₁ X₂ Y n ↦ weightedDirectedInfo Q q lam) := by
  set B := max 0 (Real.logb 2 (Fintype.card Y))
  have hB : 0 ≤ B := le_max_left 0 _
  have hlog : Real.logb 2 (Fintype.card Y) ≤ B := le_max_right 0 _
  refine ⟨(lam.lam₁ + lam.lam₂ + lam.lam₃) * B, ?_⟩
  rintro _ ⟨q, rfl⟩
  have havg : ∀ f : Fin n → ℝ, (∀ t, f t ≤ B) → (∑ t : Fin n, f t) / (n : ℝ) ≤ B :=
    fun f hf ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hB]
      · rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
        refine (Finset.sum_le_sum fun t _ ↦ hf t).trans_eq ?_
        simp [mul_comm]
  have h1 : directedInfoUser1 Q q ≤ B :=
    havg _ fun t ↦ (stepDirectedInfo_le_logb_card Q q t).1.trans hlog
  have h2 : directedInfoUser2 Q q ≤ B :=
    havg _ fun t ↦ (stepDirectedInfo_le_logb_card Q q t).2.1.trans hlog
  have h3 : directedInfoSum Q q ≤ B :=
    havg _ fun t ↦ (stepDirectedInfo_le_logb_card Q q t).2.2.trans hlog
  dsimp only
  rw [weightedDirectedInfo_def]
  have hm1 := mul_le_mul_of_nonneg_left h1 lam.lam₁_nonneg
  have hm2 := mul_le_mul_of_nonneg_left h2 lam.lam₂_nonneg
  have hm3 := mul_le_mul_of_nonneg_left h3 lam.lam₃_nonneg
  linarith

/-- **Supporting-hyperplane inclusion (Fact 1, Equation (8), )**:
$\mathcal{C}_n(Q) = \mathrm{co}(\mathcal{R}_n(Q)) \subseteq \mathcal{C}_n^{\mathrm{dual}}(Q)$. -/
theorem directedInnerBoundRegion_subset_dualInnerBoundRegion (Q : DiscreteMAC X₁ X₂ Y) (n : ℕ) :
    directedInnerBoundRegion Q n ⊆ dualInnerBoundRegion Q n := by
  rw [directedInnerBoundRegion_def]
  refine convexHull_min ?_ (convex_dualInnerBoundRegion Q n)
  rintro R ⟨_, ⟨q, rfl⟩, hR⟩
  rw [mem_directedRatePentagon_iff_forall_lambda] at hR
  exact ⟨hR.1, hR.2.1, fun lam ↦
    (hR.2.2 lam).trans (le_csSup (bddAbove_range_weightedDirectedInfo Q n lam) ⟨q, rfl⟩)⟩

end RateRegionsAndScalarization

end Papers.arxiv_2202_02320
