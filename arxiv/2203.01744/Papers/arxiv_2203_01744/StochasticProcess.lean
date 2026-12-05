module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Varre, Nicolas Flammarion,
   "Accelerated SGD for Non-Strongly-Convex Least Squares", arXiv:2203.01744 (v1),
   https://arxiv.org/abs/2203.01744. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01744.Setup
public import Papers.arxiv_2203_01744.Operators
public import Papers.arxiv_2203_01744.ProcessEngine
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

/-!
# Stochastic Process Recursions and Covariance Dynamics for AcSGD

This module formalizes the single-sample stochastic bias-variance decomposition, covariance
operator recursions, Duhamel expansions, cumulative variance covariance identities, finite-sum
variance bounds, and expected excess-risk bridges for Nesterov accelerated stochastic gradient
descent (AcSGD) on non-strongly-convex least squares under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2203.01744».biasTheta`, `Papers.«arxiv-2203.01744».varTheta`,
  `Papers.«arxiv-2203.01744».biasSumTheta`, `Papers.«arxiv-2203.01744».varSumTheta`,
  `Papers.«arxiv-2203.01744».randJProd`: pointwise bias/variance processes and transition products.
- `Papers.«arxiv-2203.01744».bias_variance_decomposition_avg`,
  `Papers.«arxiv-2203.01744».bias_variance_decomposition_last`: bias-variance covariance
  decompositions (Lemma 13, `\label{app:lemma:bias:variance}`).
- `Papers.«arxiv-2203.01744».bias_cov_recursion`, `Papers.«arxiv-2203.01744».var_cov_recursion`:
  covariance operator recursions (Lemma 14, `\label{lem:covariance:recursion}`).
- `Papers.«arxiv-2203.01744».bias_cov_duhamel_eq`, `Papers.«arxiv-2203.01744».bias_cov_duhamel`:
  bias Duhamel expansions (Lemma 18, `\label{lem:rec:last:iterate}`).
- `Papers.«arxiv-2203.01744».var_sum_cov_eq`,
  `Papers.«arxiv-2203.01744».var_cov_le_sum_opT_iterate_xiMat`: cumulative variance covariance
  identity (Lemma 24, `\label{lem:var:cov-athet}`) and finite-sum variance bound for Lemma 25
  (`\label{lem:covariance-t}`).
- `Papers.«arxiv-2203.01744».integral_popRisk_sub_acsgdAvg_eq`,
  `Papers.«arxiv-2203.01744».integral_popRisk_sub_acsgdX_eq`: expected excess-risk bridges.

## Source correspondence

- Appendix A.3 (`asgd.tex:249-303`): Lemma 13 (`\label{app:lemma:bias:variance}`), Lemma 14
  (`\label{lem:covariance:recursion}`).
- Appendix C.2 (`asgd.tex:514-532`): Lemma 18 (`\label{lem:rec:last:iterate}`).
- Appendix C.4 (`asgd.tex:721-875`): Definition 23 (`\label{eq:def-jt}`), Lemma 24
  (`\label{lem:var:cov-athet}`), and finite-sum bound for Lemma 25 (`\label{lem:covariance-t}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2203_01744

open Matrix MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {d : ℕ}

/-! ### Single-Sample Bias/Variance Processes and Transition Products -/

/-- Bias iterate process $\theta_{b,t}$ initialized at $\theta_0 = \begin{bmatrix} 0 \\ x_0 - x_*
\end{bmatrix}$ and evolving by $\theta_{b,t+1} = \mathbf{J}_t \theta_{b,t}$. -/
@[expose] def biasTheta {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (x₀ xStar : Vec d) : ℕ → BlockVec d
  | 0 => toBlockVec 0 (x₀ - xStar)
  | t + 1 => randJ α β (a t) *ᵥ biasTheta α β a x₀ xStar t

@[simp] theorem biasTheta_zero (α β : ℝ) (a : ℕ → Vec d) (x₀ xStar : Vec d) :
    biasTheta α β a x₀ xStar 0 = toBlockVec 0 (x₀ - xStar) := rfl

theorem biasTheta_succ (α β : ℝ) (a : ℕ → Vec d) (x₀ xStar : Vec d) (t : ℕ) :
    biasTheta α β a x₀ xStar (t + 1) = randJ α β (a t) *ᵥ biasTheta α β a x₀ xStar t := rfl

/-- Variance iterate process $\theta_{v,t}$ initialized at $0$ and evolving by
$\theta_{v,t+1} = \mathbf{J}_t \theta_{v,t} + \varepsilon_{t+1}$. -/
@[expose] def varTheta {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ) (xStar : Vec d) :
    ℕ → BlockVec d
  | 0 => 0
  | t + 1 => randJ α β (a t) *ᵥ varTheta α β a b xStar t + randEps α β xStar (a t) (b t) t

@[simp] theorem varTheta_zero (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ) (xStar : Vec d) :
    varTheta α β a b xStar 0 = 0 := rfl

theorem varTheta_succ (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ) (xStar : Vec d) (t : ℕ) :
    varTheta α β a b xStar (t + 1) =
      randJ α β (a t) *ᵥ varTheta α β a b xStar t + randEps α β xStar (a t) (b t) t := rfl

/-- Cumulative bias state sum $\bar{\theta}_{b,T} = \sum_{t=0}^T \theta_{b,t}$. -/
@[expose] def biasSumTheta {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (x₀ xStar : Vec d) (T : ℕ) :
    BlockVec d := ∑ t ∈ Finset.range (T + 1), biasTheta α β a x₀ xStar t

theorem biasSumTheta_def (α β : ℝ) (a : ℕ → Vec d) (x₀ xStar : Vec d) (T : ℕ) :
    biasSumTheta α β a x₀ xStar T = ∑ t ∈ Finset.range (T + 1), biasTheta α β a x₀ xStar t := rfl

/-- Cumulative variance state sum $\bar{\theta}_{v,T} = \sum_{t=0}^T \theta_{v,t}$. -/
@[expose] def varSumTheta {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ) (xStar : Vec d) (T : ℕ) :
    BlockVec d := ∑ t ∈ Finset.range (T + 1), varTheta α β a b xStar t

theorem varSumTheta_def (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ) (xStar : Vec d) (T : ℕ) :
    varSumTheta α β a b xStar T = ∑ t ∈ Finset.range (T + 1), varTheta α β a b xStar t := rfl

@[simp] theorem rescaledTheta_zero (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ) (x₀ xStar : Vec d) :
    rescaledTheta α β a b x₀ xStar 0 = toBlockVec 0 (x₀ - xStar) := by
  rw [rescaledTheta_def, rescaledV_def, rescaledW_def, Nat.cast_zero, zero_smul, acsgdZ_zero]

/-- Pointwise decomposition $\theta_t = \theta_{b,t} + \theta_{v,t}$ of the rescaled state into
bias and variance iterates. -/
theorem rescaledTheta_eq_biasTheta_add_varTheta (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ)
    (x₀ xStar : Vec d) (t : ℕ) :
    rescaledTheta α β a b x₀ xStar t = biasTheta α β a x₀ xStar t + varTheta α β a b xStar t := by
  induction t with
  | zero => simp
  | succ t ih => rw [rescaledTheta_succ, ih, Matrix.mulVec_add, biasTheta_succ, varTheta_succ]; abel

/-- Pointwise cumulative decomposition $\bar{\theta}_T = \bar{\theta}_{b,T} + \bar{\theta}_{v,T}$.
-/
theorem rescaledSumTheta_eq_biasSumTheta_add_varSumTheta (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ)
    (x₀ xStar : Vec d) (T : ℕ) :
    rescaledSumTheta α β a b x₀ xStar T =
      biasSumTheta α β a x₀ xStar T + varSumTheta α β a b xStar T := by
  rw [rescaledSumTheta_def, biasSumTheta_def, varSumTheta_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ ↦ rescaledTheta_eq_biasTheta_add_varTheta α β a b x₀ xStar t

/-- Ordered product $\mathcal{J}(j, i) = \mathbf{J}_{j-1} \cdots \mathbf{J}_i$ of random transition
matrices for $i \le j$, equal to the identity matrix when $j \le i$. -/
@[expose] def randJProd {d : ℕ} (α β : ℝ) (a : ℕ → Vec d) : ℕ → ℕ → BlockMat d
  | 0, _ => 1
  | j + 1, i => if i ≤ j then randJ α β (a j) * randJProd α β a j i else 1

private lemma randJProd_eq_genProd (α β : ℝ) (a : ℕ → Vec d) (j i : ℕ) :
    randJProd α β a j i = genProd (fun k ↦ randJ α β (a k)) j i := by
  induction j generalizing i with
  | zero => rw [randJProd, genProd_zero]
  | succ j ih => simp only [randJProd, genProd_succ_eq, ih]

private lemma biasTheta_eq_genBias (α β : ℝ) (a : ℕ → Vec d) (x₀ xStar : Vec d) (t : ℕ) :
    biasTheta α β a x₀ xStar t =
      genBias (fun k ↦ randJ α β (a k)) (toBlockVec 0 (x₀ - xStar)) t := by
  induction t with | zero => rfl | succ t ih => simp [biasTheta_succ, genBias_succ, ih]

private lemma varTheta_eq_genVar (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ) (xStar : Vec d) (t : ℕ) :
    varTheta α β a b xStar t =
      genVar (fun k ↦ randJ α β (a k)) (fun k ↦ randEps α β xStar (a k) (b k) k) t := by
  induction t with | zero => rfl | succ t ih => simp [varTheta_succ, genVar_succ, ih]

@[simp] theorem randJProd_self (α β : ℝ) (a : ℕ → Vec d) (i : ℕ) : randJProd α β a i i = 1 := by
  rw [randJProd_eq_genProd, genProd_self]

theorem randJProd_succ (α β : ℝ) (a : ℕ → Vec d) {i j : ℕ} (hij : i ≤ j) :
    randJProd α β a (j + 1) i = randJ α β (a j) * randJProd α β a j i := by
  simp only [randJProd_eq_genProd, genProd_succ _ hij]

theorem randJProd_succ_self (α β : ℝ) (a : ℕ → Vec d) (i : ℕ) :
    randJProd α β a (i + 1) i = randJ α β (a i) := by
  rw [randJProd_succ _ _ _ le_rfl, randJProd_self, Matrix.mul_one]

theorem randJProd_mul (α β : ℝ) (a : ℕ → Vec d) {i k j : ℕ} (hik : i ≤ k) (hkj : k ≤ j) :
    randJProd α β a j k * randJProd α β a k i = randJProd α β a j i := by
  simp only [randJProd_eq_genProd, genProd_mul _ hik hkj]

/-- Expansion of the variance iterate $\theta_{v,t}$ starting from an intermediate step $i \le t$
in terms of $\mathcal{J}(t, i)$ and $\mathcal{J}(t, k+1)$. -/
theorem varTheta_expansion (α β : ℝ) (a : ℕ → Vec d) (b : ℕ → ℝ) (xStar : Vec d)
    {i t : ℕ} (hit : i ≤ t) :
    varTheta α β a b xStar t = randJProd α β a t i *ᵥ varTheta α β a b xStar i +
      ∑ k ∈ Finset.Ico i t, randJProd α β a t (k + 1) *ᵥ randEps α β xStar (a k) (b k) k := by
  simp only [varTheta_eq_genVar, randJProd_eq_genProd]; exact genVar_expansion _ _ hit

/-! ### Single-Sample Stochastic Covariance Theorems -/

section
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω'} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]

section BiasSingle
variable {a : ℕ → Ω' → Vec d} {a₀ : Ω → Vec d}
  (hIndep : iIndepFun a P) (hIdent : ∀ k, IdentDistrib (a k) a₀ P μ)
  (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
  (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
include hIndep hIdent hCov hFourth

private lemma single_bias_bundle (α β : ℝ) (x₀ xStar : Vec d) :
    (∀ t, MatIntegrable P (fun ω ↦ outerBlock (biasTheta α β (fun k ↦ a k ω) x₀ xStar t)
        (biasTheta α β (fun k ↦ a k ω) x₀ xStar t))) ∧
      (∀ T, MatIntegrable P (fun ω ↦ outerBlock (biasSumTheta α β (fun k ↦ a k ω) x₀ xStar T)
        (biasSumTheta α β (fun k ↦ a k ω) x₀ xStar T))) ∧
      (∀ t, expectMat P (fun ω ↦ outerBlock (biasTheta α β (fun k ↦ a k ω) x₀ xStar (t + 1))
          (biasTheta α β (fun k ↦ a k ω) x₀ xStar (t + 1))) =
        opT μ a₀ α β (expectMat P (fun ω ↦ outerBlock (biasTheta α β (fun k ↦ a k ω) x₀ xStar t)
          (biasTheta α β (fun k ↦ a k ω) x₀ xStar t)))) := by
  simpa only [biasSumTheta_def, biasTheta_eq_genBias, stepJ_def] using
    bias_engine (S := fun t ↦ ({t} : Finset ℕ)) (JStep := fun t u ↦
      randJ α β (u ⟨t, Finset.mem_singleton_self t⟩)) (T_op := opT μ a₀ α β) hIndep
      (fun k ↦ (hIdent k).aemeasurable_fst) (fun _ _ h ↦ Finset.disjoint_singleton.mpr h)
      (fun t p q ↦ ((continuous_randJ_entry α β p q).comp
        (continuous_apply (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset ℕ)))).measurable)
      (fun t Θ ↦ ((single_randJ_moments (hIdent t) hCov hFourth α β).2.2 Θ).1)
      (fun t Θ ↦ ((single_randJ_moments (hIdent t) hCov hFourth α β).2.2 Θ).2)
      (toBlockVec 0 (x₀ - xStar))

/-- Entrywise integrability of the bias outer product $\theta_{b,t} \otimes \theta_{b,t}$. -/
theorem matIntegrable_outerBlock_biasTheta (α β : ℝ) (x₀ xStar : Vec d) (t : ℕ) :
    MatIntegrable P (fun ω ↦ outerBlock (biasTheta α β (fun k ↦ a k ω) x₀ xStar t)
      (biasTheta α β (fun k ↦ a k ω) x₀ xStar t)) :=
  (single_bias_bundle hIndep hIdent hCov hFourth α β x₀ xStar).1 t

/-- Entrywise integrability of the cumulative bias outer product
$\bar{\theta}_{b,T} \otimes \bar{\theta}_{b,T}$. -/
theorem matIntegrable_outerBlock_biasSumTheta (α β : ℝ) (x₀ xStar : Vec d) (T : ℕ) :
    MatIntegrable P (fun ω ↦ outerBlock (biasSumTheta α β (fun k ↦ a k ω) x₀ xStar T)
      (biasSumTheta α β (fun k ↦ a k ω) x₀ xStar T)) :=
  (single_bias_bundle hIndep hIdent hCov hFourth α β x₀ xStar).2.1 T

/-- Positive semidefiniteness of $\mathbb{E}[\theta_{b,t} \otimes \theta_{b,t}]$. -/
theorem posSemidef_expectMat_outerBlock_biasTheta (α β : ℝ) (x₀ xStar : Vec d) (t : ℕ) :
    (expectMat P (fun ω ↦ outerBlock (biasTheta α β (fun k ↦ a k ω) x₀ xStar t)
      (biasTheta α β (fun k ↦ a k ω) x₀ xStar t))).PosSemidef :=
  expectMat_posSemidef P (fun _ ↦ outerBlock_self_posSemidef _)
    (matIntegrable_outerBlock_biasTheta hIndep hIdent hCov hFourth α β x₀ xStar t)

/-- Bias covariance operator recursion $\mathbb{E}[\theta_{b,t+1} \otimes \theta_{b,t+1}] =
\mathcal{T} \circ \mathbb{E}[\theta_{b,t} \otimes \theta_{b,t}]$. -/
theorem bias_cov_recursion (α β : ℝ) (x₀ xStar : Vec d) (t : ℕ) :
    expectMat P (fun ω ↦ outerBlock (biasTheta α β (fun k ↦ a k ω) x₀ xStar (t + 1))
      (biasTheta α β (fun k ↦ a k ω) x₀ xStar (t + 1))) =
      opT μ a₀ α β (expectMat P (fun ω ↦ outerBlock (biasTheta α β (fun k ↦ a k ω) x₀ xStar t)
        (biasTheta α β (fun k ↦ a k ω) x₀ xStar t))) :=
  (single_bias_bundle hIndep hIdent hCov hFourth α β x₀ xStar).2.2 t

/-- Shifted bias Duhamel expansion for arbitrary $t \ge 0$. -/
theorem bias_cov_duhamel_eq (α β : ℝ) (x₀ xStar : Vec d) (t : ℕ) :
    expectMat P (fun ω ↦ outerBlock (biasTheta α β (fun k ↦ a k ω) x₀ xStar t)
      (biasTheta α β (fun k ↦ a k ω) x₀ xStar t)) =
      (opTil (covMatrix μ a₀) α β)^[t]
        (outerBlock (toBlockVec 0 (x₀ - xStar)) (toBlockVec 0 (x₀ - xStar))) +
      ∑ k ∈ Finset.range t, (opTil (covMatrix μ a₀) α β)^[t - 1 - k] (opM μ a₀ α β (expectMat P
        (fun ω ↦ outerBlock (biasTheta α β (fun k ↦ a k ω) x₀ xStar k)
          (biasTheta α β (fun k ↦ a k ω) x₀ xStar k)))) := by
  let C : ℕ → BlockMat d := fun s ↦ expectMat P (fun ω ↦
    outerBlock (biasTheta α β (fun k ↦ a k ω) x₀ xStar s)
      (biasTheta α β (fun k ↦ a k ω) x₀ xStar s))
  rw [← show C 0 = outerBlock (toBlockVec 0 (x₀ - xStar)) (toBlockVec 0 (x₀ - xStar)) by
    simp [C, expectMat_const]]
  exact duhamel_iterate_eq (opTil (covMatrix μ a₀) α β) (opM μ a₀ α β)
    (opTil_add (covMatrix μ a₀) α β) C (fun s ↦ by
      dsimp only [C]; rw [bias_cov_recursion hIndep hIdent hCov hFourth α β x₀ xStar s,
        opT_eq_opTil_add_opM μ α β hCov hFourth]) t

/-- Bias covariance Duhamel expansion
$\mathbf{C}_{t+1} = \widetilde{\mathcal{T}}^{t+1} \circ \mathbf{C}_0 +
\sum_{k=0}^t \widetilde{\mathcal{T}}^k \circ \mathcal{M} \circ \mathbf{C}_{t-k}$. -/
theorem bias_cov_duhamel (α β : ℝ) (x₀ xStar : Vec d) (t : ℕ) :
    expectMat P (fun ω ↦ outerBlock (biasTheta α β (fun k ↦ a k ω) x₀ xStar (t + 1))
      (biasTheta α β (fun k ↦ a k ω) x₀ xStar (t + 1))) =
      (opTil (covMatrix μ a₀) α β)^[t + 1]
        (outerBlock (toBlockVec 0 (x₀ - xStar)) (toBlockVec 0 (x₀ - xStar))) +
      ∑ k ∈ Finset.range (t + 1), (opTil (covMatrix μ a₀) α β)^[k] (opM μ a₀ α β (expectMat P
        (fun ω ↦ outerBlock (biasTheta α β (fun k ↦ a k ω) x₀ xStar (t - k))
          (biasTheta α β (fun k ↦ a k ω) x₀ xStar (t - k))))) :=
  duhamel_shift_of_opT (opT μ a₀ α β) (opTil (covMatrix μ a₀) α β) (opM μ a₀ α β)
    (opTil_add (covMatrix μ a₀) α β) (opT_eq_opTil_add_opM μ α β hCov hFourth)
    (fun s ↦ expectMat P (fun ω ↦ outerBlock (biasTheta α β (fun k ↦ a k ω) x₀ xStar s)
      (biasTheta α β (fun k ↦ a k ω) x₀ xStar s)))
    _ (by simp [expectMat_const]) (bias_cov_recursion hIndep hIdent hCov hFourth α β x₀ xStar) t
end BiasSingle

section FullSingle
variable {a : ℕ → Ω' → Vec d} {b : ℕ → Ω' → ℝ} {a₀ : Ω → Vec d} {b₀ : Ω → ℝ} {xStar : Vec d}
  (hIndep : iIndepFun (fun k ω ↦ (a k ω, b k ω)) P)
  (hIdent : ∀ k, IdentDistrib (fun ω ↦ (a k ω, b k ω)) (fun ω ↦ (a₀ ω, b₀ ω)) P μ)
  (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
  (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω)))
  (hNoiseInt : MatIntegrable μ (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω)))
include hIndep hIdent hCov hFourth hNoiseInt

private lemma single_var_bundle
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0) (α β : ℝ) :
    (∀ t, MatIntegrable P (fun ω ↦ outerBlock (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar t)
        (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar t))) ∧
      (∀ T, MatIntegrable P (fun ω ↦ outerBlock
        (varSumTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar T)
        (varSumTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar T))) ∧
      (∀ t, expectMat P (fun ω ↦
          outerBlock (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar (t + 1))
            (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar (t + 1))) =
        opT μ a₀ α β (expectMat P (fun ω ↦
          outerBlock (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar t)
            (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar t))) +
        expectMat P (fun ω ↦ outerBlock (randEps α β xStar (a t ω) (b t ω) t)
          (randEps α β xStar (a t ω) (b t ω) t))) ∧
      (∀ T, expectMat P (fun ω ↦ outerBlock
          (varSumTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar T)
          (varSumTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar T)) =
        ∑ m ∈ Finset.range T, (∑ j ∈ Finset.range (T - m), meanA α β (covMatrix μ a₀) ^ j) *
          (opM μ a₀ α β (expectMat P (fun ω ↦
            outerBlock (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar m)
              (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar m))) +
          expectMat P (fun ω ↦ outerBlock (randEps α β xStar (a m ω) (b m ω) m)
            (randEps α β xStar (a m ω) (b m ω) m))) *
          (∑ j ∈ Finset.range (T - m), meanA α β (covMatrix μ a₀) ^ j)ᵀ) := by
  have hE := single_eps_eq (a := a) (b := b) (xStar := xStar) α β
  have hM := fun t ↦ single_randJ_moments ((hIdent t).comp measurable_fst) hCov hFourth α β
  have hV := var_engine (S := fun t ↦ ({t} : Finset ℕ))
    (X := fun k ω ↦ (a k ω, b k ω))
    (JStep := fun t u ↦ randJ α β (u ⟨t, Finset.mem_singleton_self t⟩).1)
    (ξStep := fun t u ↦ singleXiVec α β xStar (u ⟨t, Finset.mem_singleton_self t⟩))
    (T_op := opT μ a₀ α β) (A := meanA α β (covMatrix μ a₀)) (M_op := opM μ a₀ α β)
    hIndep (fun k ↦ (hIdent k).aemeasurable_fst) (fun _ _ h ↦ Finset.disjoint_singleton.mpr h)
    (fun t p q ↦ ((continuous_randJ_entry α β p q).comp (continuous_fst.comp
      (continuous_apply (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset ℕ))))).measurable)
    (fun t Θ ↦ ((hM t).2.2 Θ).1) (fun t Θ ↦ ((hM t).2.2 Θ).2)
    (fun t p ↦ ((continuous_singleXiVec_entry α β xStar p).comp
      (continuous_apply (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset ℕ)))).measurable)
    (fun t ↦ (hM t).1)
    (fun t p ↦ (singleXiVec_mem_integrable_and_mean_zero (hIdent t) hNoiseInt hOpt α β p).1)
    (fun t p ↦ (singleXiVec_mem_integrable_and_mean_zero (hIdent t) hNoiseInt hOpt α β p).2)
    (fun t ↦ (single_xi_outer_integrable_and_expect (hIdent t) hNoiseInt α β).1)
    (fun t ↦ (hM t).2.1) (fun Θ ↦ by rw [opT_eq_opTil_add_opM μ α β hCov hFourth, opTil_def])
  simp only [stepJ_def] at hV; simp_rw [hE, ← varTheta_eq_genVar, ← varSumTheta_def] at hV
  exact hV

/-- Entrywise integrability of the variance outer product $\theta_{v,t} \otimes \theta_{v,t}$. -/
theorem matIntegrable_outerBlock_varTheta
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0) (α β : ℝ) (t : ℕ) :
    MatIntegrable P (fun ω ↦ outerBlock (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar t)
      (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar t)) :=
  (single_var_bundle hIndep hIdent hCov hFourth hNoiseInt hOpt α β).1 t

/-- Positive semidefiniteness of $\mathbb{E}[\theta_{v,t} \otimes \theta_{v,t}]$. -/
theorem posSemidef_expectMat_outerBlock_varTheta
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0) (α β : ℝ) (t : ℕ) :
    (expectMat P (fun ω ↦ outerBlock (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar t)
      (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar t))).PosSemidef :=
  expectMat_posSemidef P (fun _ ↦ outerBlock_self_posSemidef _)
    (matIntegrable_outerBlock_varTheta hIndep hIdent hCov hFourth hNoiseInt hOpt α β t)

/-- Entrywise integrability of the cumulative variance outer product
$\bar{\theta}_{v,T} \otimes \bar{\theta}_{v,T}$. -/
theorem matIntegrable_outerBlock_varSumTheta
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0) (α β : ℝ) (T : ℕ) :
    MatIntegrable P (fun ω ↦ outerBlock (varSumTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar T)
      (varSumTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar T)) :=
  (single_var_bundle hIndep hIdent hCov hFourth hNoiseInt hOpt α β).2.1 T

private lemma single_rescaled_int
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0) (α β : ℝ) (x₀ : Vec d) :
    (∀ t, MatIntegrable P (fun ω ↦
        outerBlock (rescaledTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ xStar t)
          (rescaledTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ xStar t))) ∧
      (∀ T, MatIntegrable P (fun ω ↦
        outerBlock (rescaledSumTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ xStar T)
          (rescaledSumTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ xStar T))) := by
  have hE := single_eps_eq (a := a) (b := b) (xStar := xStar) α β
  have hM := matIntegrable_genBias_add_genVar (S := fun t ↦ ({t} : Finset ℕ))
    (X := fun k ω ↦ (a k ω, b k ω))
    (JStep := fun t u ↦ randJ α β (u ⟨t, Finset.mem_singleton_self t⟩).1)
    (ξStep := fun t u ↦ singleXiVec α β xStar (u ⟨t, Finset.mem_singleton_self t⟩))
    (fun k ↦ (hIdent k).aemeasurable_fst)
    (fun t p q ↦ ((continuous_randJ_entry α β p q).comp (continuous_fst.comp
      (continuous_apply (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset ℕ))))).measurable)
    (fun t p ↦ ((continuous_singleXiVec_entry α β xStar p).comp
      (continuous_apply (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset ℕ)))).measurable)
    (toBlockVec 0 (x₀ - xStar))
  simp only [stepJ_def] at hM
  simp_rw [hE, ← biasTheta_eq_genBias, ← varTheta_eq_genVar, ← biasSumTheta_def,
    ← varSumTheta_def] at hM
  have hB := single_bias_bundle (a := a) (a₀ := a₀)
    (hIndep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst))
    (fun k ↦ (hIdent k).comp measurable_fst) hCov hFourth α β x₀ xStar
  have hV := single_var_bundle hIndep hIdent hCov hFourth hNoiseInt hOpt α β
  exact ⟨fun t ↦ by
      simp_rw [rescaledTheta_eq_biasTheta_add_varTheta]
      exact hM.1 t (hB.1 t) (hV.1 t),
    fun T ↦ by
      simp_rw [rescaledSumTheta_eq_biasSumTheta_add_varSumTheta]
      exact hM.2 T (hB.2.1 T) (hV.2.1 T)⟩

/-- Entrywise integrability of the rescaled state outer product $\theta_t \otimes \theta_t$. -/
theorem matIntegrable_outerBlock_rescaledTheta
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0)
    (α β : ℝ) (x₀ : Vec d) (t : ℕ) :
    MatIntegrable P (fun ω ↦
      outerBlock (rescaledTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ xStar t)
        (rescaledTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ xStar t)) :=
  (single_rescaled_int hIndep hIdent hCov hFourth hNoiseInt hOpt α β x₀).1 t

/-- Entrywise integrability of the cumulative rescaled state outer product
$\bar{\theta}_T \otimes \bar{\theta}_T$. -/
theorem matIntegrable_outerBlock_rescaledSumTheta
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0)
    (α β : ℝ) (x₀ : Vec d) (T : ℕ) :
    MatIntegrable P (fun ω ↦
      outerBlock (rescaledSumTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ xStar T)
        (rescaledSumTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ xStar T)) :=
  (single_rescaled_int hIndep hIdent hCov hFourth hNoiseInt hOpt α β x₀).2 T

/-- Expected bias-variance covariance inequality for the cumulative state sum
$\mathbb{E}[\bar{\theta}_T \otimes \bar{\theta}_T] \preccurlyeq
2 (\mathbb{E}[\bar{\theta}_{b,T} \otimes \bar{\theta}_{b,T}] +
\mathbb{E}[\bar{\theta}_{v,T} \otimes \bar{\theta}_{v,T}])$. -/
theorem bias_variance_decomposition_avg
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0)
    (α β : ℝ) (x₀ : Vec d) (T : ℕ) :
    LoewnerLE (expectMat P (fun ω ↦
        outerBlock (rescaledSumTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ xStar T)
          (rescaledSumTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ xStar T)))
      ((2 : ℝ) • (expectMat P (fun ω ↦
          outerBlock (biasSumTheta α β (fun k ↦ a k ω) x₀ xStar T)
            (biasSumTheta α β (fun k ↦ a k ω) x₀ xStar T)) +
        expectMat P (fun ω ↦ outerBlock (varSumTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar T)
          (varSumTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar T)))) := by
  have hR := matIntegrable_outerBlock_rescaledSumTheta hIndep hIdent hCov hFourth hNoiseInt
    hOpt α β x₀ T
  simp_rw [rescaledSumTheta_eq_biasSumTheta_add_varSumTheta] at hR ⊢
  exact expectMat_outerBlock_add_le_two_mul
    (matIntegrable_outerBlock_biasSumTheta (a := a) (a₀ := a₀)
      (hIndep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst))
      (fun k ↦ (hIdent k).comp measurable_fst) hCov hFourth α β x₀ xStar T)
    (matIntegrable_outerBlock_varSumTheta hIndep hIdent hCov hFourth hNoiseInt hOpt α β T) hR

/-- Expected bias-variance covariance inequality for the final iterate
$\mathbb{E}[\theta_t \otimes \theta_t] \preccurlyeq
2 (\mathbb{E}[\theta_{b,t} \otimes \theta_{b,t}] +
\mathbb{E}[\theta_{v,t} \otimes \theta_{v,t}])$. -/
theorem bias_variance_decomposition_last
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0)
    (α β : ℝ) (x₀ : Vec d) (t : ℕ) :
    LoewnerLE (expectMat P (fun ω ↦
        outerBlock (rescaledTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ xStar t)
          (rescaledTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ xStar t)))
      ((2 : ℝ) • (expectMat P (fun ω ↦
          outerBlock (biasTheta α β (fun k ↦ a k ω) x₀ xStar t)
            (biasTheta α β (fun k ↦ a k ω) x₀ xStar t)) +
        expectMat P (fun ω ↦ outerBlock (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar t)
          (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar t)))) := by
  have hR := matIntegrable_outerBlock_rescaledTheta hIndep hIdent hCov hFourth hNoiseInt
    hOpt α β x₀ t
  simp_rw [rescaledTheta_eq_biasTheta_add_varTheta] at hR ⊢
  exact expectMat_outerBlock_add_le_two_mul
    (matIntegrable_outerBlock_biasTheta (a := a) (a₀ := a₀)
      (hIndep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst))
      (fun k ↦ (hIdent k).comp measurable_fst) hCov hFourth α β x₀ xStar t)
    (matIntegrable_outerBlock_varTheta hIndep hIdent hCov hFourth hNoiseInt hOpt α β t) hR

/-- Variance covariance operator recursion $\mathbb{E}[\theta_{v,t+1} \otimes \theta_{v,t+1}] =
\mathcal{T} \circ \mathbb{E}[\theta_{v,t} \otimes \theta_{v,t}] +
\mathbb{E}[\varepsilon_{t+1} \otimes \varepsilon_{t+1}]$. -/
theorem var_cov_recursion
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0) (α β : ℝ) (t : ℕ) :
    expectMat P (fun ω ↦ outerBlock (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar (t + 1))
      (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar (t + 1))) =
      opT μ a₀ α β (expectMat P (fun ω ↦
        outerBlock (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar t)
          (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar t))) +
      expectMat P (fun ω ↦ outerBlock (randEps α β xStar (a t ω) (b t ω) t)
        (randEps α β xStar (a t ω) (b t ω) t)) :=
  (single_var_bundle hIndep hIdent hCov hFourth hNoiseInt hOpt α β).2.2.1 t

/-- Cumulative variance covariance identity
$\mathbb{E}[\bar{\theta}_{v,T} \otimes \bar{\theta}_{v,T}] =
\sum_{m=0}^{T-1} (\sum_{j=0}^{T-1-m} \mathcal{A}^j)
(\mathcal{M} \circ \mathbb{E}[\theta_{v,m} \otimes \theta_{v,m}] +
\mathbb{E}[\varepsilon_{m+1} \otimes \varepsilon_{m+1}])
(\sum_{j=0}^{T-1-m} \mathcal{A}^j)^\top$. -/
theorem var_sum_cov_eq
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0) (α β : ℝ) (T : ℕ) :
    expectMat P (fun ω ↦ outerBlock (varSumTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar T)
      (varSumTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar T)) =
      ∑ m ∈ Finset.range T, (∑ j ∈ Finset.range (T - m), meanA α β (covMatrix μ a₀) ^ j) *
        (opM μ a₀ α β (expectMat P (fun ω ↦
          outerBlock (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar m)
            (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar m))) +
        expectMat P (fun ω ↦ outerBlock (randEps α β xStar (a m ω) (b m ω) m)
          (randEps α β xStar (a m ω) (b m ω) m))) *
        (∑ j ∈ Finset.range (T - m), meanA α β (covMatrix μ a₀) ^ j)ᵀ :=
  (single_var_bundle hIndep hIdent hCov hFourth hNoiseInt hOpt α β).2.2.2 T

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] hIndep hCov hFourth in
/-- Additive noise covariance bound
$\mathbb{E}[\varepsilon_{k+1} \otimes \varepsilon_{k+1}] \preccurlyeq (k+1)^2 \sigma^2 \Xi$
under `HasNoiseCovariance`. -/
theorem expectMat_randEps_outerBlock_le {σ : ℝ} (hNoise : HasNoiseCovariance μ a₀ b₀ xStar σ)
    (α β : ℝ) (k : ℕ) :
    LoewnerLE (expectMat P (fun ω ↦ outerBlock (randEps α β xStar (a k ω) (b k ω) k)
        (randEps α β xStar (a k ω) (b k ω) k)))
      (((k + 1 : ℝ) ^ 2 * σ ^ 2) • xiMat α β (covMatrix μ a₀)) := by
  rw [show (fun ω ↦ outerBlock (randEps α β xStar (a k ω) (b k ω) k)
        (randEps α β xStar (a k ω) (b k ω) k)) = fun ω ↦ ((k + 1 : ℝ) ^ 2) •
        outerBlock (singleXiVec α β xStar (a k ω, b k ω))
          (singleXiVec α β xStar (a k ω, b k ω)) from funext fun ω ↦ by
      rw [← single_eps_eq (a := a) (b := b) (xStar := xStar) α β k ω,
        outerBlock_smul_left, outerBlock_smul_right, smul_smul, sq],
    expectMat_smul, (single_xi_outer_integrable_and_expect (hIdent k) hNoiseInt α β).2, mul_smul]
  exact LoewnerLE.smul_of_nonneg (expectMat_kron2_alephMat_noise_le hNoise α β) (sq_nonneg _)

/-- Exact finite-sum operator expansion of the variance covariance matrix
$\mathbb{E}[\theta_{v,t} \otimes \theta_{v,t}] =
\sum_{k=0}^{t-1} \mathcal{T}^k \circ \mathbb{E}[\varepsilon_{t-k} \otimes \varepsilon_{t-k}]$.
-/
theorem var_cov_eq_sum_opT_iterate
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0) (α β : ℝ) (t : ℕ) :
    expectMat P (fun ω ↦ outerBlock (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar t)
      (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar t)) =
      ∑ k ∈ Finset.range t, (opT μ a₀ α β)^[k] (expectMat P (fun ω ↦
        outerBlock (randEps α β xStar (a (t - 1 - k) ω) (b (t - 1 - k) ω) (t - 1 - k))
          (randEps α β xStar (a (t - 1 - k) ω) (b (t - 1 - k) ω) (t - 1 - k)))) :=
  affine_zero_iterate_eq (opT μ a₀ α β) (opT_add μ α β hCov hFourth)
    (fun s ↦ expectMat P (fun ω ↦ outerBlock (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar s)
      (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar s)))
    (fun s ↦ expectMat P (fun ω ↦ outerBlock (randEps α β xStar (a s ω) (b s ω) s)
      (randEps α β xStar (a s ω) (b s ω) s)))
    (by simp) (var_cov_recursion hIndep hIdent hCov hFourth hNoiseInt hOpt α β) t

/-- Finite-sum variance covariance bound
$\mathbb{E}[\theta_{v,t} \otimes \theta_{v,t}] \preccurlyeq
t^2 \sigma^2 \sum_{k=0}^{t-1} \mathcal{T}^k \circ \Xi$. -/
theorem var_cov_le_sum_opT_iterate_xiMat {σ : ℝ} (hNoise : HasNoiseCovariance μ a₀ b₀ xStar σ)
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0) (α β : ℝ) (t : ℕ) :
    LoewnerLE (expectMat P (fun ω ↦
        outerBlock (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar t)
          (varTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) xStar t)))
      (((t : ℝ) ^ 2 * σ ^ 2) •
        ∑ k ∈ Finset.range t, (opT μ a₀ α β)^[k] (xiMat α β (covMatrix μ a₀))) := by
  rw [var_cov_eq_sum_opT_iterate hIndep hIdent hCov hFourth hNoiseInt hOpt α β t]
  exact loewnerLE_sum_iterate_of_bound (opT μ a₀ α β) (opT_smul μ a₀ α β)
    (opT_posSemidef μ α β hCov hFourth) (opT_iterate_mono μ α β hCov hFourth 1)
    (fun s ↦ expectMat P (fun ω ↦ outerBlock (randEps α β xStar (a s ω) (b s ω) s)
      (randEps α β xStar (a s ω) (b s ω) s)))
    (xiMat α β (covMatrix μ a₀)) (posSemidef_xiMat α β (posSemidef_covMatrix μ a₀ hCov))
    (sq_nonneg σ) (expectMat_randEps_outerBlock_le hIdent hNoiseInt hNoise α β) t

/-- Expected excess-risk quadratic bridge for the tail-weighted averaged estimator $\bar{x}_T$:
$\mathbb{E}[\mathcal{R}(\bar{x}_T)] - \mathcal{R}(x_*) =
\frac{1}{2} (\sum_{t=0}^T (t+1))^{-2}
\langle \Upsilon(\mathbf{H}), \mathbb{E}[\bar{\theta}_T \otimes \bar{\theta}_T] \rangle$. -/
theorem integral_popRisk_sub_acsgdAvg_eq
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0)
    (hBSq : Integrable (fun ω ↦ (b₀ ω) ^ 2) μ) (α β : ℝ) (x₀ : Vec d) (T : ℕ) :
    ∫ ω, (popRisk μ a₀ b₀ (acsgdAvg α β (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ T) -
        popRisk μ a₀ b₀ xStar) ∂P =
      (1 / 2 : ℝ) * ((∑ t ∈ Finset.range (T + 1), (t + 1 : ℝ)) ^ 2)⁻¹ *
        frobInner (upsilonMat (covMatrix μ a₀)) (expectMat P (fun ω ↦
          outerBlock (rescaledSumTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ xStar T)
            (rescaledSumTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ xStar T))) :=
  integral_popRisk_sub_eq_of_upsilon hOpt hCov (vecIntegrable_b_smul_a (hIdent 0) hCov hNoiseInt)
    hBSq (pow_ne_zero 2 (sum_range_add_one_pos T).ne')
    (matIntegrable_outerBlock_rescaledSumTheta hIndep hIdent hCov hFourth hNoiseInt hOpt α β x₀ T)
    fun ω ↦ by
      have hSq := sq_sum_mul_half_quadForm_acsgdAvg_sub (covMatrix μ a₀) α β
        (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ xStar T
      rw [← upsilonMat_eq_fromBlocks] at hSq; exact hSq

/-- Expected excess-risk quadratic bridge for the final iterate $x_t$:
$\mathbb{E}[\mathcal{R}(x_t)] - \mathcal{R}(x_*) =
\frac{1}{2} (t+1)^{-2}
\langle \Upsilon(\mathbf{H}), \mathbb{E}[\theta_t \otimes \theta_t] \rangle$. -/
theorem integral_popRisk_sub_acsgdX_eq
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0)
    (hBSq : Integrable (fun ω ↦ (b₀ ω) ^ 2) μ) (α β : ℝ) (x₀ : Vec d) (t : ℕ) :
    ∫ ω, (popRisk μ a₀ b₀ (acsgdX α β (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ t) -
        popRisk μ a₀ b₀ xStar) ∂P =
      (1 / 2 : ℝ) * ((t + 1 : ℝ) ^ 2)⁻¹ *
        frobInner (upsilonMat (covMatrix μ a₀)) (expectMat P (fun ω ↦
          outerBlock (rescaledTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ xStar t)
            (rescaledTheta α β (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ xStar t))) :=
  integral_popRisk_sub_eq_of_upsilon hOpt hCov (vecIntegrable_b_smul_a (hIdent 0) hCov hNoiseInt)
    hBSq (by positivity)
    (matIntegrable_outerBlock_rescaledTheta hIndep hIdent hCov hFourth hNoiseInt hOpt α β x₀ t)
    fun ω ↦ by
      have hSq := sq_succ_mul_half_quadForm_acsgdX_sub (covMatrix μ a₀) α β
        (fun k ↦ a k ω) (fun k ↦ b k ω) x₀ xStar t
      rw [← upsilonMat_eq_fromBlocks] at hSq; exact hSq
end FullSingle
end

end Papers.arxiv_2203_01744

end
