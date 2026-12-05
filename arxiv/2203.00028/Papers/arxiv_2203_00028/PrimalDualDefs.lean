module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Sadeghi, Sebastian Banert, Pontus
   Giselsson, "DWIFOB: A Dynamically Weighted Inertial Forward-Backward Algorithm for Monotone
   Inclusions", arXiv:2203.00028 (v1), https://arxiv.org/abs/2203.00028. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.PrimalDual.ChambollePock
public import Papers.arxiv_2203_00028.Defs

/-!
# Primal-Dual DWIFOB Definitions and Recursive Evaluation Operators

Definitions, standing assumptions, primal-dual monotone operator translation, `PD-DWIFOB`
trajectory predicate, and recursive norm/operator evaluation formulas for Section 4 of
`arXiv:2203.00028v1`.

## Main declarations

- Standing assumptions: `PrimalDualAssumptions`.
- Primal-dual operators and metric: `pdOperatorA`, `pdOperatorC`, `pdMetricOp`.
- Primal-dual `DWIFOB` algorithm predicate: `IsPDDWIFOBSeq`.
- Recursive evaluation of $L$ and $\|\cdot\|_M^2$: `pdRecursiveEvalStep`, `pdMetricNormSqFormula`.

## Source correspondence

- `ms.tex` (`arXiv:2203.00028v1`):
  - Section 4:
    `PrimalDualAssumptions`, `pdOperatorA`, `pdOperatorC`, `pdMetricOp`, `IsPDDWIFOBSeq`.
  - Section 4.1:
    `pdRecursiveEvalStep`, `pdMetricNormSqFormula`.

## Formalization Notes

- In Section 4 (`ms.tex:430`, ), $\mathcal{C}(x, \mu) = (Cx, 0)$ is
  $\frac{1 - \sigma \tau \|L\|^2}{\beta}$-cocoercive with respect to $\|\cdot\|_M$ rather than
  $\frac{1}{\beta}$-cocoercive; `IsPDDWIFOBSeq` carries the cocoercivity parameter `βEff`
  explicitly so that Corollary 2 can be stated with
  $\tilde{\beta} = \beta / (1 - \sigma \tau \|L\|^2)$.
-/

@[expose] public section

open MonotoneOperator
open scoped InnerProductSpace

namespace Papers.arxiv_2203_00028

/-! ### Primal-Dual Standing Assumptions and Operators -/

section PrimalDualOperators

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Standing hypotheses for the primal-dual composite monotone inclusion
$0 \in A x + L^* B(L x) + C x$:
(i) $A$ is maximally monotone on $H$, (ii) $B$ is maximally monotone on $K$,
(iii) $L : H \to_L K$ is a bounded linear operator, (iv) $C : H \to H$ is $(1 / \beta)$-cocoercive
with respect to $\|\cdot\|_H$, and (v) $\mathrm{zer}(A + L^* B L + C)$ is nonempty. -/
structure PrimalDualAssumptions (A : H → Set H) (B : K → Set K)
    (L : H →L[ℝ] K) (C : H → H) (β : ℝ) : Prop where
  /-- The primal operator $A$ is maximally monotone. -/
  isMaximalMonotone_A : IsMaximalMonotone A
  /-- The dual operator $B$ is maximally monotone. -/
  isMaximalMonotone_B : IsMaximalMonotone B
  /-- Positivity of the inverse cocoercivity modulus $\beta$. -/
  beta_pos : 0 < β
  /-- The operator $C$ is $(1 / \beta)$-cocoercive with respect to the Hilbert norm on $H$. -/
  isCocoercive_C : ∀ x y : H, (1 / β) * ‖C x - C y‖ ^ 2 ≤ ⟪C x - C y, x - y⟫_ℝ
  /-- The primal solution set $\mathrm{zer}(A + L^* B L + C)$ is nonempty. -/
  nonempty_zeroSet :
    (zeroSet (opAdd A (opAdd (fun x ↦ L.adjoint '' B (L x)) (ofFun C)))).Nonempty

/-- The primal-dual maximally monotone saddle operator
$\mathcal{A}(x, \mu) = (A x + L^* \mu) \times (-L x + B^{-1} \mu)$ on $H \times K$. -/
def pdOperatorA (A : H → Set H) (B : K → Set K) (L : H →L[ℝ] K)
    (z : WithLp 2 (H × K)) : Set (WithLp 2 (H × K)) :=
  {w | w.ofLp.1 - L.adjoint z.ofLp.2 ∈ A z.ofLp.1 ∧
    w.ofLp.2 + L z.ofLp.1 ∈ opInv B z.ofLp.2}

/-- Definitional unfolding of `pdOperatorA`. -/
theorem pdOperatorA_def (A : H → Set H) (B : K → Set K) (L : H →L[ℝ] K)
    (z : WithLp 2 (H × K)) :
    pdOperatorA A B L z =
      {w | w.ofLp.1 - L.adjoint z.ofLp.2 ∈ A z.ofLp.1 ∧
        w.ofLp.2 + L z.ofLp.1 ∈ opInv B z.ofLp.2} :=
  rfl

/-- Membership characterization for `pdOperatorA`. -/
@[simp]
theorem mem_pdOperatorA_iff {A : H → Set H} {B : K → Set K} {L : H →L[ℝ] K}
    {z w : WithLp 2 (H × K)} :
    w ∈ pdOperatorA A B L z ↔
      w.ofLp.1 - L.adjoint z.ofLp.2 ∈ A z.ofLp.1 ∧
        w.ofLp.2 + L z.ofLp.1 ∈ opInv B z.ofLp.2 :=
  Iff.rfl

/-- The primal-dual preconditioning metric operator
$M(x, \mu) = (x - \tau L^* \mu, -\tau L x + (\tau / \sigma) \mu)$ on $H \times K$. -/
noncomputable def pdMetricOp (L : H →L[ℝ] K) (τ σ : ℝ) :
    WithLp 2 (H × K) →L[ℝ] WithLp 2 (H × K) :=
  τ • Optimization.chambollePockMetric L τ σ

/-- Definitional unfolding of `pdMetricOp`. -/
theorem pdMetricOp_def (L : H →L[ℝ] K) (τ σ : ℝ) :
    pdMetricOp L τ σ = τ • Optimization.chambollePockMetric L τ σ := rfl

/-- Evaluation lemma for `pdMetricOp` when $\tau \ne 0$. -/
@[simp]
theorem pdMetricOp_apply (L : H →L[ℝ] K) {τ σ : ℝ} (hτ : τ ≠ 0) (z : WithLp 2 (H × K)) :
    pdMetricOp L τ σ z =
      WithLp.toLp 2 (z.ofLp.1 - τ • L.adjoint z.ofLp.2,
        -(τ • L z.ofLp.1) + (τ / σ) • z.ofLp.2) := by
  apply WithLp.ofLp_injective
  ext <;> simp [pdMetricOp_def, Optimization.chambollePockMetric_apply, smul_sub, smul_add,
    smul_smul, mul_inv_cancel₀ hτ, div_eq_mul_inv]

end PrimalDualOperators

section PrimalDualForward

variable {H K : Type*} [Zero K]

/-- The primal-dual forward operator $\mathcal{C}(x, \mu) = (C x, 0)$ on $H \times K$. -/
def pdOperatorC (C : H → H) (z : WithLp 2 (H × K)) : WithLp 2 (H × K) :=
  WithLp.toLp 2 (C z.ofLp.1, 0)

/-- Definitional unfolding of `pdOperatorC`. -/
theorem pdOperatorC_def (C : H → H) (z : WithLp 2 (H × K)) :
    pdOperatorC C z = WithLp.toLp 2 (C z.ofLp.1, 0) := rfl

/-- Evaluation lemma for `pdOperatorC`. -/
@[simp]
theorem pdOperatorC_apply (C : H → H) (z : WithLp 2 (H × K)) :
    pdOperatorC C z = WithLp.toLp 2 (C z.ofLp.1, 0) := rfl

end PrimalDualForward

/-! ### Primal-Dual DWIFOB Sequence Predicate -/

section PDDWIFOB

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Sequence predicate for the primal-dual variant of `DWIFOB` (`PD-DWIFOB`):
initializes $(\widehat{x}_0, \widehat{\mu}_0) = (x_0, \mu_0)$ and $(u_{x,0}, u_{\mu,0}) = (0, 0)$,
and at each step updates $p_{x,n}$, $p_{\mu,n}$, $x_{n+1}$, $\mu_{n+1}$, solves the joint
Anderson least-squares problem for $\alpha^{(n)}$, computes $\widehat{u}_{x,n+1},
\widehat{u}_{\mu,n+1}$, scales by $\zeta_n |\ell_n| / (\varepsilon + \|(\widehat{u}_{x,n+1},
\widehat{u}_{\mu,n+1})\|_M)$, and updates $\widehat{x}_{n+1}, \widehat{\mu}_{n+1}$. -/
def IsPDDWIFOBSeq (A : H → Set H) (B : K → Set K) (L : H →L[ℝ] K) (C : H → H)
    (βEff : ℝ) (m : ℕ) (lam zeta : ℕ → ℝ) (ξ τ σ ε : ℝ) (x₀ : H) (μ₀ : K)
    (x xHat px ux uHatx : ℕ → H) (μ μHat pμ uμ uHatμ : ℕ → K)
    (α : ∀ n : ℕ, Fin (min m n + 1) → ℝ) : Prop :=
  1 ≤ m ∧ 0 < τ ∧ 0 < σ ∧ σ * τ * ‖L‖ ^ 2 < 1 ∧ 0 ≤ ε ∧
    x 0 = x₀ ∧ μ 0 = μ₀ ∧ xHat 0 = x₀ ∧ μHat 0 = μ₀ ∧ ux 0 = 0 ∧ uμ 0 = 0 ∧
    ∀ n : ℕ,
      px n = resolvent A τ (xHat n - τ • L.adjoint (μHat n) - τ • C (xHat n)) ∧
      pμ n = resolvent (opInv B) σ (μHat n + σ • L ((2 : ℝ) • px n - xHat n)) ∧
      x (n + 1) = x n + lam n • (px n - xHat n) ∧
      μ (n + 1) = μ n + lam n • (pμ n - μHat n) ∧
      IsSimplexMinimizer
        (fun i : Fin (min m n + 1) ↦
          WithLp.toLp 2
            (x (n - min m n + i.1 + 1) - xHat (n - min m n + i.1),
             μ (n - min m n + i.1 + 1) - μHat (n - min m n + i.1))) ξ (α n) ∧
      uHatx (n + 1) = x (n + 1) - ∑ i : Fin (min m n + 1), α n i • x (n - min m n + i.1 + 1) ∧
      uHatμ (n + 1) = μ (n + 1) - ∑ i : Fin (min m n + 1), α n i • μ (n - min m n + i.1 + 1) ∧
      WithLp.toLp 2 (ux (n + 1), uμ (n + 1)) =
        dwifobDeviation (pdMetricOp L τ σ) (zeta n)
          (dwifobBoundSq (pdMetricOp L τ σ) βEff (fun _ ↦ τ) lam
            (fun k ↦ WithLp.toLp 2 (px k, pμ k))
            (fun k ↦ WithLp.toLp 2 (x k, μ k))
            (fun k ↦ WithLp.toLp 2 (ux k, uμ k)) n)
          ε (WithLp.toLp 2 (uHatx (n + 1), uHatμ (n + 1))) ∧
      xHat (n + 1) = x (n + 1) + ux (n + 1) ∧
      μHat (n + 1) = μ (n + 1) + uμ (n + 1)

/-- Definitional unfolding of `IsPDDWIFOBSeq`. -/
theorem isPDDWIFOBSeq_def (A : H → Set H) (B : K → Set K) (L : H →L[ℝ] K) (C : H → H)
    (βEff : ℝ) (m : ℕ) (lam zeta : ℕ → ℝ) (ξ τ σ ε : ℝ) (x₀ : H) (μ₀ : K)
    (x xHat px ux uHatx : ℕ → H) (μ μHat pμ uμ uHatμ : ℕ → K)
    (α : ∀ n : ℕ, Fin (min m n + 1) → ℝ) :
    IsPDDWIFOBSeq A B L C βEff m lam zeta ξ τ σ ε x₀ μ₀ x xHat px ux uHatx μ μHat pμ uμ uHatμ α =
      (1 ≤ m ∧ 0 < τ ∧ 0 < σ ∧ σ * τ * ‖L‖ ^ 2 < 1 ∧ 0 ≤ ε ∧
        x 0 = x₀ ∧ μ 0 = μ₀ ∧ xHat 0 = x₀ ∧ μHat 0 = μ₀ ∧ ux 0 = 0 ∧ uμ 0 = 0 ∧
        ∀ n : ℕ,
          px n = resolvent A τ (xHat n - τ • L.adjoint (μHat n) - τ • C (xHat n)) ∧
          pμ n = resolvent (opInv B) σ (μHat n + σ • L ((2 : ℝ) • px n - xHat n)) ∧
          x (n + 1) = x n + lam n • (px n - xHat n) ∧
          μ (n + 1) = μ n + lam n • (pμ n - μHat n) ∧
          IsSimplexMinimizer
            (fun i : Fin (min m n + 1) ↦
              WithLp.toLp 2
                (x (n - min m n + i.1 + 1) - xHat (n - min m n + i.1),
                 μ (n - min m n + i.1 + 1) - μHat (n - min m n + i.1))) ξ (α n) ∧
          uHatx (n + 1) = x (n + 1) - ∑ i : Fin (min m n + 1), α n i • x (n - min m n + i.1 + 1) ∧
          uHatμ (n + 1) = μ (n + 1) - ∑ i : Fin (min m n + 1), α n i • μ (n - min m n + i.1 + 1) ∧
          WithLp.toLp 2 (ux (n + 1), uμ (n + 1)) =
            dwifobDeviation (pdMetricOp L τ σ) (zeta n)
              (dwifobBoundSq (pdMetricOp L τ σ) βEff (fun _ ↦ τ) lam
                (fun k ↦ WithLp.toLp 2 (px k, pμ k))
                (fun k ↦ WithLp.toLp 2 (x k, μ k))
                (fun k ↦ WithLp.toLp 2 (ux k, uμ k)) n)
              ε (WithLp.toLp 2 (uHatx (n + 1), uHatμ (n + 1))) ∧
          xHat (n + 1) = x (n + 1) + ux (n + 1) ∧
          μHat (n + 1) = μ (n + 1) + uμ (n + 1)) :=
  rfl

/-- Characterization of `IsPDDWIFOBSeq`. -/
@[simp]
theorem isPDDWIFOBSeq_iff {A : H → Set H} {B : K → Set K} {L : H →L[ℝ] K} {C : H → H}
    {βEff : ℝ} {m : ℕ} {lam zeta : ℕ → ℝ} {ξ τ σ ε : ℝ} {x₀ : H} {μ₀ : K}
    {x xHat px ux uHatx : ℕ → H} {μ μHat pμ uμ uHatμ : ℕ → K}
    {α : ∀ n : ℕ, Fin (min m n + 1) → ℝ} :
    IsPDDWIFOBSeq A B L C βEff m lam zeta ξ τ σ ε x₀ μ₀ x xHat px ux uHatx μ μHat pμ uμ uHatμ α ↔
      1 ≤ m ∧ 0 < τ ∧ 0 < σ ∧ σ * τ * ‖L‖ ^ 2 < 1 ∧ 0 ≤ ε ∧
        x 0 = x₀ ∧ μ 0 = μ₀ ∧ xHat 0 = x₀ ∧ μHat 0 = μ₀ ∧ ux 0 = 0 ∧ uμ 0 = 0 ∧
        ∀ n : ℕ,
          px n = resolvent A τ (xHat n - τ • L.adjoint (μHat n) - τ • C (xHat n)) ∧
          pμ n = resolvent (opInv B) σ (μHat n + σ • L ((2 : ℝ) • px n - xHat n)) ∧
          x (n + 1) = x n + lam n • (px n - xHat n) ∧
          μ (n + 1) = μ n + lam n • (pμ n - μHat n) ∧
          IsSimplexMinimizer
            (fun i : Fin (min m n + 1) ↦
              WithLp.toLp 2
                (x (n - min m n + i.1 + 1) - xHat (n - min m n + i.1),
                 μ (n - min m n + i.1 + 1) - μHat (n - min m n + i.1))) ξ (α n) ∧
          uHatx (n + 1) = x (n + 1) - ∑ i : Fin (min m n + 1), α n i • x (n - min m n + i.1 + 1) ∧
          uHatμ (n + 1) = μ (n + 1) - ∑ i : Fin (min m n + 1), α n i • μ (n - min m n + i.1 + 1) ∧
          WithLp.toLp 2 (ux (n + 1), uμ (n + 1)) =
            dwifobDeviation (pdMetricOp L τ σ) (zeta n)
              (dwifobBoundSq (pdMetricOp L τ σ) βEff (fun _ ↦ τ) lam
                (fun k ↦ WithLp.toLp 2 (px k, pμ k))
                (fun k ↦ WithLp.toLp 2 (x k, μ k))
                (fun k ↦ WithLp.toLp 2 (ux k, uμ k)) n)
              ε (WithLp.toLp 2 (uHatx (n + 1), uHatμ (n + 1))) ∧
          xHat (n + 1) = x (n + 1) + ux (n + 1) ∧
          μHat (n + 1) = μ (n + 1) + uμ (n + 1) :=
  Iff.rfl

end PDDWIFOB

/-! ### Recursive Evaluation of $L$ and $\|\cdot\|_M^2$ -/

section RecursiveEvaluation

variable {K : Type*} [AddCommGroup K] [Module ℝ K]

/-- One-step recursive update of the cached dual-space images $(L x_n, L \widehat{x}_n)$ using
only $L p_{x,n}$ without re-evaluating $L$ on $x_{n+1}$, $\widehat{u}_{x,n+1}$, or
$\widehat{x}_{n+1}$. -/
def pdRecursiveEvalStep (m n : ℕ) (lam_n scale_n : ℝ) (α_n : Fin (min m n + 1) → ℝ)
    (Lx : ℕ → K) (LxHat_n Lpx_n : K) : K × K × K :=
  let LxNext := Lx n + lam_n • (Lpx_n - LxHat_n)
  let LuHatNext := LxNext - ∑ i : Fin (min m n + 1), α_n i • Lx (n - min m n + i.1 + 1)
  let LxHatNext := LxNext + scale_n • LuHatNext
  (LxNext, LuHatNext, LxHatNext)

/-- Definitional unfolding of `pdRecursiveEvalStep`. -/
theorem pdRecursiveEvalStep_def (m n : ℕ) (lam_n scale_n : ℝ)
    (α_n : Fin (min m n + 1) → ℝ) (Lx : ℕ → K) (LxHat_n Lpx_n : K) :
    pdRecursiveEvalStep m n lam_n scale_n α_n Lx LxHat_n Lpx_n =
      let LxNext := Lx n + lam_n • (Lpx_n - LxHat_n)
      let LuHatNext := LxNext - ∑ i : Fin (min m n + 1), α_n i • Lx (n - min m n + i.1 + 1)
      let LxHatNext := LxNext + scale_n • LuHatNext
      (LxNext, LuHatNext, LxHatNext) :=
  rfl

/-- Evaluation lemma for `pdRecursiveEvalStep`. -/
@[simp]
theorem pdRecursiveEvalStep_apply (m n : ℕ) (lam_n scale_n : ℝ)
    (α_n : Fin (min m n + 1) → ℝ) (Lx : ℕ → K) (LxHat_n Lpx_n : K) :
    pdRecursiveEvalStep m n lam_n scale_n α_n Lx LxHat_n Lpx_n =
      (Lx n + lam_n • (Lpx_n - LxHat_n),
       (Lx n + lam_n • (Lpx_n - LxHat_n)) -
         ∑ i : Fin (min m n + 1), α_n i • Lx (n - min m n + i.1 + 1),
       (Lx n + lam_n • (Lpx_n - LxHat_n)) +
         scale_n • ((Lx n + lam_n • (Lpx_n - LxHat_n)) -
           ∑ i : Fin (min m n + 1), α_n i • Lx (n - min m n + i.1 + 1))) :=
  rfl

end RecursiveEvaluation

section RecursiveMetricNorm

variable {H K : Type*} [NormedAddCommGroup H] [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Expanded quadratic formula $\|u_x\|^2 + \frac{\tau}{\sigma} \|u_\mu\|^2 -
2\tau \langle u_\mu, L u_x \rangle$ for evaluating $\|(u_x, u_\mu)\|_M^2$ using a cached
vector $L u_x$. -/
noncomputable def pdMetricNormSqFormula (τ σ : ℝ) (ux : H) (uμ Lux : K) : ℝ :=
  ‖ux‖ ^ 2 + (τ / σ) * ‖uμ‖ ^ 2 - 2 * τ * ⟪uμ, Lux⟫_ℝ

/-- Definitional unfolding of `pdMetricNormSqFormula`. -/
theorem pdMetricNormSqFormula_def (τ σ : ℝ) (ux : H) (uμ Lux : K) :
    pdMetricNormSqFormula τ σ ux uμ Lux =
      ‖ux‖ ^ 2 + (τ / σ) * ‖uμ‖ ^ 2 - 2 * τ * ⟪uμ, Lux⟫_ℝ :=
  rfl

/-- Evaluation lemma for `pdMetricNormSqFormula`. -/
@[simp]
theorem pdMetricNormSqFormula_apply (τ σ : ℝ) (ux : H) (uμ Lux : K) :
    pdMetricNormSqFormula τ σ ux uμ Lux =
      ‖ux‖ ^ 2 + (τ / σ) * ‖uμ‖ ^ 2 - 2 * τ * ⟪uμ, Lux⟫_ℝ :=
  rfl

end RecursiveMetricNorm

end Papers.arxiv_2203_00028
