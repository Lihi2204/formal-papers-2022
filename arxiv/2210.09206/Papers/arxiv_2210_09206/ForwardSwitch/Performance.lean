module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kwangjun Ahn, Zakaria Mhammedi, Horia Mania, Zhang-Wei Hong, Ali Jadbabaie,
"Model Predictive Control via On-Policy Imitation Learning", arXiv:2210.09206 (v1),
https://arxiv.org/abs/2210.09206. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2210_09206.ForwardSwitch.Stability
public import Papers.arxiv_2210_09206.MPC.ReferenceValue

import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Sequences

/-!
# Forward-Switch Suboptimality Guarantee and Reference $Q$-Function Regularity

Formalization of Section 4.3 and Appendix C.4 of `arXiv:2210.09206v1`:

1. **Reference $Q$-function `refQ` and closed-loop cost `switchValueT`**:
   $\bar Q_t(x, u) = \ell(x, u) + \bar J_{T - 1 - t}(A x + B u)$ and
   $\tilde J_T(x_0) = \sum_{s=0}^{T-1} \ell(\tilde x_s, \tilde\pi_s(\tilde x_s))$.
2. **Erratum and sharp repair for Lemma  (`main.tex:803–813`)**:
   - `lem_lipschitzness_counterexample`: exhibits a concrete open-loop unstable `Fin 2` polyhedral
     linear MPC / DARE instance satisfying all standing and local assumptions of Section 4 and
     Appendix C.4 ($A = \frac{11}{10} I_2$, $B = R = I_2$, $Q = \frac{1}{100} I_2$, stabilizing
     DARE $P^{\mathrm{lqr}}$, compact convex polyhedra $\bar{\mathcal{X}} = \bar{\mathcal{O}}_\infty
     = \bar{\mathcal{X}}_0 = [-1, 1]^2$, $\bar{\mathcal{U}} = [-1, 1]^2$, sharp radii
     $B_x = B_u = \sqrt{2}$, $T = 2$, $t = 1$, and positive $L_{\bar J} = \frac{4}{5} > 0$
     uniformly bounding both Lipschitzness and quadratic gradient growth of $\bar J_s$ on
     $\bar{\mathcal{X}}_0$ for every $s \ge 1$) where the paper's constant
     `‖R‖ * Bu + L_{\bar J} * Bx * ‖B‖` strictly underestimates
     `|refQ ... u - refQ ... v| / ‖u - v‖` ($\frac{9}{25} = 0.36 < 0.38 = \frac{19}{50}$).
   - `refQ_control_lipschitz_repaired`: establishes the sharp control Lipschitz constant
     $2 B_u \|R\| + L_V \|B\|$ on $\bar{\mathcal{X}}_0$.
3. **Suboptimality bound `forwardSwitch_performance_guarantee`**:
   directly on the high-probability `Forward-Switch` training/validation event $\bar{\mathcal{E}}$
   of Theorem  (`forwardSwitch_stability`), via projected Performance
   Difference Lemma telescoping (`forwardSwitch_performance_of_trajectory`) onto
   $\bar{\mathcal{X}}_0$ and uniform horizon-independent value regularity
   (`exists_uniform_lipschitzOnWith_refValueT`), proves
   $$\tilde J_T(x_0) - \bar J_T(x_0) \le C_{\mathrm{sys}} \, \tau^\star \, \varepsilon$$
   for an explicit system constant $C_{\mathrm{sys}} \ge 0$ quantified outside
   $(T, \tau^\star, \varepsilon, \delta, \mathcal{D}, n_S, \ell, \Pi)$.

## Main declarations

- `Papers.arxiv_2210_09206.refQ`, `refQ_def`, `refValueT_sub_eq_refQ`,
  `switchValueT`, `switchValueT_def`.
- `Papers.arxiv_2210_09206.lem_lipschitzness_counterexample`,
  `Papers.arxiv_2210_09206.refQ_control_lipschitz_repaired`.
- `Papers.arxiv_2210_09206.forwardSwitch_performance_of_trajectory`,
  `Papers.arxiv_2210_09206.forwardSwitch_performance_guarantee`,
  `Papers.arxiv_2210_09206.exists_nontrivial_forwardSwitch_polyhedral_witness`.

## Source correspondence

In `main.tex` (`arXiv:2210.09206v1`):
- Section 4.3 (, `main.tex:408–417`): `refQ`, `switchValueT`.
- Appendix C.4 (, `main.tex:803–813`):
  `lem_lipschitzness_counterexample`, `refQ_control_lipschitz_repaired`.
- Theorem  (`main.tex:421–430`) & Appendix C.4 (,
  `main.tex:789–833`): `forwardSwitch_performance_of_trajectory`,
  `forwardSwitch_performance_guarantee`, `exists_nontrivial_forwardSwitch_polyhedral_witness`.

## Formalization Notes

- **Appendix C.4, Lemma  (`main.tex:806, 812`)**:
  The paper states $L_{Q_{\mathrm{ref}}} = \|R\| B_u + L_{\bar J} B_x \|B\|$ (and omits $\|B\|$ on
  line 812), whereas differentiating $u \mapsto u^\top R u$ on $\|u\| \le B_u$ yields
  $\|\nabla_u (u^\top R u)\| = \|2 R u\| \le 2 \|R\| B_u$. Furthermore, evaluating $\bar J_s$ at
  disturbed states $\tilde x_t \in (\bar{\mathcal{X}}_0 \oplus \Delta) \cap \mathcal{X}$ requires
  projecting onto $\bar{\mathcal{X}}_0$ (which shifts states by at most $\kappa \varepsilon$).
  `lem_lipschitzness_counterexample` constructs an explicit polyhedral DARE counterexample on
  `Fin 2` under all standing assumptions, and `refQ_control_lipschitz_repaired` /
  `forwardSwitch_performance_guarantee` prove the sharp repaired bounds.
-/

@[expose] public section

namespace Papers.arxiv_2210_09206

open Filter Matrix MeasureTheory Set Topology
open scoped BigOperators NNReal Pointwise

/-! ### Part 1: Reference $Q$-Function, Closed-Loop Cost, and Lemma  -/

section ReferenceQAndLipschitzness

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Reference state-action value function
$\bar Q_t(x, u) := \ell(x, u) + \bar J_{T - 1 - t}(A x + B u)$ (`main.tex:415`,
). -/
noncomputable def refQ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (Xbar : Set (EuclideanSpace ℝ n))
    (Ubar : Set (EuclideanSpace ℝ m)) (Obar : Set (EuclideanSpace ℝ n)) (N : ℕ)
    (T t : ℕ) (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) : ℝ :=
  stageCost Q R x u +
    refValueT A B Q R Pf Xbar Ubar Obar N (T - 1 - t) (matCLM A x + matCLM B u)

/-- Definitional unfolding of `refQ`. -/
theorem refQ_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (Xbar : Set (EuclideanSpace ℝ n))
    (Ubar : Set (EuclideanSpace ℝ m)) (Obar : Set (EuclideanSpace ℝ n)) (N : ℕ)
    (T t : ℕ) (x : EuclideanSpace ℝ n) (u : EuclideanSpace ℝ m) :
    refQ A B Q R Pf Xbar Ubar Obar N T t x u =
      stageCost Q R x u +
        refValueT A B Q R Pf Xbar Ubar Obar N (T - 1 - t) (matCLM A x + matCLM B u) := rfl

/-- Bellman identity $\bar J_{T - t}(x) = \bar Q_t(x, \bar\pi(x))$ for $t < T$. -/
theorem refValueT_sub_eq_refQ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (Xbar : Set (EuclideanSpace ℝ n))
    (Ubar : Set (EuclideanSpace ℝ m)) (Obar : Set (EuclideanSpace ℝ n)) (N : ℕ)
    {T t : ℕ} (ht : t < T) (x : EuclideanSpace ℝ n) :
    refValueT A B Q R Pf Xbar Ubar Obar N (T - t) x =
      refQ A B Q R Pf Xbar Ubar Obar N T t x (mpcPolicy A B Q R Pf Xbar Ubar Obar N x) := by
  have hsub : T - t = (T - 1 - t) + 1 := by omega
  rw [hsub, refValueT_succ, refQ_def]

/-- Total $t$-step closed-loop cost $\tilde J_t(x_0)$ incurred by the Forward-Switch controller
`forwardSwitchPolicy` (`main.tex:410`). -/
noncomputable def switchValueT (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) {T : ℕ}
    (πHat : Fin T → (EuclideanSpace ℝ n → EuclideanSpace ℝ m))
    (K : Matrix m n ℝ) (τHat t : ℕ) (x₀ : EuclideanSpace ℝ n) : ℝ :=
  ∑ s ∈ Finset.range t,
    stageCost Q R (switchTraj A B πHat K τHat x₀ 0 s)
      (forwardSwitchPolicy πHat K τHat s (switchTraj A B πHat K τHat x₀ 0 s))

/-- Definitional unfolding of `switchValueT`. -/
theorem switchValueT_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) {T : ℕ}
    (πHat : Fin T → (EuclideanSpace ℝ n → EuclideanSpace ℝ m))
    (K : Matrix m n ℝ) (τHat t : ℕ) (x₀ : EuclideanSpace ℝ n) :
    switchValueT A B Q R πHat K τHat t x₀ =
      ∑ s ∈ Finset.range t,
        stageCost Q R (switchTraj A B πHat K τHat x₀ 0 s)
          (forwardSwitchPolicy πHat K τHat s (switchTraj A B πHat K τHat x₀ 0 s)) := rfl

private lemma isConvexPolyhedron_linf_box_fin2 {r : ℝ} :
    TauCeti.IsConvexPolyhedron {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, |x.ofLp i| ≤ r} := by
  let g : Fin 2 × Bool → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ) := fun ⟨i, b⟩ ↦
    if b then
      (EuclideanSpace.proj i).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ r
    else
      -(EuclideanSpace.proj i).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ r
  have heq : {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, |x.ofLp i| ≤ r} =
      {x | ∀ p : Fin 2 × Bool, g p x ≤ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Prod.forall, Bool.forall_bool, g]
    constructor
    · intro hx i
      have hi := abs_le.mp (hx i)
      refine ⟨?_, ?_⟩ <;> simp <;> linarith
    · intro hx i
      have hf := (hx i).1
      have ht := (hx i).2
      simp at hf ht
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- **Counterexample to Lemma  (`main.tex:806`) under all standing
and local assumptions**:
on an open-loop unstable `Fin 2` linear MPC problem ($A = \frac{11}{10} I_2$, $B = I_2$,
$Q = \frac{1}{100} I_2 \succ 0$, $R = I_2 \succ 0$) with unique stabilizing DARE solution
$P^{\mathrm{lqr}} = \frac{11 + \sqrt{221}}{100} I_2$, compact convex polyhedra
$\bar{\mathcal{X}} = [-1, 1]^2$ and $\bar{\mathcal{U}} = [-1, 1]^2$ containing $0$ in their
interiors, maximal LQR invariant set $\bar{\mathcal{O}}_\infty = \bar{\mathcal{X}}$ and feasible
domain $\bar{\mathcal{X}}_0 = \bar{\mathcal{X}}$, sharp Euclidean radii $B_x = B_u = \sqrt{2}$,
horizon $T = 2$ and stage $t = 1$ (satisfying $1 \le t \le T$ as in `main.tex:806`), and
$L_{\bar J} = \frac{4}{5} > 0$ uniformly bounding **both** `LipschitzOnWith` and quadratic gradient
growth $|\bar J_s(z_1) - \bar J_s(z_2)| \le L_{\bar J} \max(\|z_1\|, \|z_2\|) \|z_1 - z_2\|$ on
$\bar{\mathcal{X}}_0$ for **every** $s \ge 1$, taking $x = 0 \in \bar{\mathcal{X}}_0$,
$u = (1, 1) \in \bar{\mathcal{U}}$, and $v = (\frac{9}{10}, \frac{9}{10}) \in \bar{\mathcal{U}}$
(with $A x + B u, A x + B v \in \bar{\mathcal{X}}_0$) yields
$$|\bar Q_1(0, u) - \bar Q_1(0, v)| = \frac{19}{50} = 0.38 > 0.36 = \frac{9}{25} =
(\|R\| B_u + L_{\bar J} B_x \|B\|) \|u - v\|.$$ -/
theorem lem_lipschitzness_counterexample :
    ∃ (A B Q R Plqr : Matrix (Fin 2) (Fin 2) ℝ)
      (Xbar Ubar : Set (EuclideanSpace ℝ (Fin 2)))
      (Bx Bu : ℝ) (LVref : ℝ≥0)
      (x u v : EuclideanSpace ℝ (Fin 2)),
      let K := klqr A B R Plqr
      let Obar := maxLQRPosInvariant A B K Xbar Ubar
      let X0bar := mpcFeasibleDom A B Xbar Ubar Obar 2
      ¬ A.IsSchurStable ∧ Q.PosDef ∧ R.PosDef ∧ Matrix.IsStabilizingDARE A B Q R Plqr ∧
      TauCeti.IsConvexPolyhedron Xbar ∧ Bornology.IsBounded Xbar ∧
      TauCeti.IsConvexPolyhedron Ubar ∧ Bornology.IsBounded Ubar ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior Xbar ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior Ubar ∧
      0 < Bx ∧ Xbar ⊆ Metric.closedBall 0 Bx ∧ (∃ z ∈ Xbar, ‖z‖ = Bx) ∧
      0 < Bu ∧ Ubar ⊆ Metric.closedBall 0 Bu ∧ (∃ w ∈ Ubar, ‖w‖ = Bu) ∧
      0 < (LVref : ℝ) ∧
      (∀ s ≥ 1, LipschitzOnWith LVref (refValueT A B Q R Plqr Xbar Ubar Obar 2 s) X0bar ∧
        ∀ z₁ ∈ X0bar, ∀ z₂ ∈ X0bar,
          |refValueT A B Q R Plqr Xbar Ubar Obar 2 s z₁ -
           refValueT A B Q R Plqr Xbar Ubar Obar 2 s z₂| ≤
            (LVref : ℝ) * max ‖z₁‖ ‖z₂‖ * ‖z₁ - z₂‖) ∧
      x ∈ X0bar ∧ u ∈ Ubar ∧ v ∈ Ubar ∧
      matCLM A x + matCLM B u ∈ X0bar ∧ matCLM A x + matCLM B v ∈ X0bar ∧
      (‖matCLM R‖ * Bu + (LVref : ℝ) * Bx * ‖matCLM B‖) * ‖u - v‖ <
        |refQ A B Q R Plqr Xbar Ubar Obar 2 2 1 x u -
         refQ A B Q R Plqr Xbar Ubar Obar 2 2 1 x v| := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (11 / 10 : ℝ) • 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Q : Matrix (Fin 2) (Fin 2) ℝ := (1 / 100 : ℝ) • 1
  let R : Matrix (Fin 2) (Fin 2) ℝ := 1
  let p : ℝ := (11 + √221) / 100
  let Plqr : Matrix (Fin 2) (Fin 2) ℝ := p • 1
  have hsqrt_gt : (14 : ℝ) < √221 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_lt : √221 < (15 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp_gt : 1 / 4 < p := by dsimp [p]; linarith
  have hp_lt : p < 26 / 100 := by dsimp [p]; linarith
  have hp_pos : 0 < p := by linarith
  have hp_sq : p ^ 2 - (22 / 100 : ℝ) * p - 1 / 100 = 0 := by
    dsimp [p]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 221)]
  have h1p_ne : 1 + p ≠ 0 := by linarith
  have hS : Matrix.lqrControlHessian B R Plqr = (1 + p) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.lqrControlHessian_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      add_smul, one_smul]
  let : Invertible (1 + p) := invertibleOfNonzero h1p_ne
  have hS_inv : (Matrix.lqrControlHessian B R Plqr)⁻¹ =
      (1 + p)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hS, Matrix.inv_smul (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 + p) (by simp), inv_one, invOf_eq_inv]
  have hdare : Matrix.riccatiStep A B Q R Plqr = Plqr := by
    rw [Matrix.riccatiStep_def, hS_inv]
    simp only [A, B, Q, Plqr, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul,
      smul_smul, mul_one, ← add_smul, ← sub_smul]
    congr 1; field_simp [h1p_ne]; linarith [hp_sq]
  let kgain : ℝ := -((1 + p)⁻¹ * (p * (11 / 10)))
  have hgain : Matrix.lqrGain A B R Plqr = (-kgain) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.lqrGain_def, hS_inv]
    simp only [A, B, Plqr, kgain, neg_neg, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_smul,
      smul_smul]
    congr 1; ring
  have hK_eq : klqr A B R Plqr = kgain • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [klqr_def, hgain, ← neg_smul, neg_neg]
  let c_cl : ℝ := 11 / (10 * (1 + p))
  have hcl : A + B * klqr A B R Plqr = c_cl • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [show B = 1 from rfl, Matrix.one_mul, hK_eq]
    simp only [A, c_cl, ← add_smul, kgain]
    congr 1; field_simp [h1p_ne]; ring
  have hc_pos : 0 < c_cl := by dsimp [c_cl]; positivity
  have hc_lt : c_cl < 88 / 100 := by
    dsimp [c_cl]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hkg_abs : |kgain| < 1 / 4 := by
    dsimp [kgain]
    rw [abs_neg, abs_of_pos (by positivity), inv_mul_eq_div,
      div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hcl_stab : (A - B * Matrix.lqrGain A B R Plqr).IsSchurStable := by
    rw [← add_mul_klqr, hcl]
    exact Matrix.isSchurStable_smul_one (by rw [abs_of_pos hc_pos]; linarith)
  have hDARE : Matrix.IsStabilizingDARE A B Q R Plqr :=
    ⟨(Matrix.PosDef.one.smul hp_pos).posSemidef, hdare, hcl_stab⟩
  have hQ_pos : Q.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hR_pos : R.PosDef := Matrix.PosDef.one
  have hA_not_stab : ¬ A.IsSchurStable := fun h ↦ by
    have hpow : ∀ k : ℕ, (A ^ k) 0 0 = (11 / 10 : ℝ) ^ k := fun k ↦ by simp [A, smul_pow]
    linarith [ge_of_tendsto (by simpa [hpow] using tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
      (Matrix.isSchurStable_iff.mp h) 0) 0 : Tendsto (fun k : ℕ ↦ (11 / 10 : ℝ) ^ k) atTop (𝓝 0))
      (Eventually.of_forall fun k : ℕ ↦ one_le_pow₀ (by norm_num))]
  let box1 : Set (EuclideanSpace ℝ (Fin 2)) := {z | ∀ i : Fin 2, |z.ofLp i| ≤ 1}
  have hbox_poly : TauCeti.IsConvexPolyhedron box1 := isConvexPolyhedron_linf_box_fin2
  have hbox_sub : box1 ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) √2 := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 ≤ (√2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
      have h0 : ‖z.ofLp 0‖ ≤ 1 := by simpa [Real.norm_eq_abs] using hz 0
      have h1 : ‖z.ofLp 1‖ ≤ 1 := by simpa [Real.norm_eq_abs] using hz 1
      nlinarith [norm_nonneg (z.ofLp 0), norm_nonneg (z.ofLp 1)]
    nlinarith [norm_nonneg z, Real.sqrt_nonneg 2]
  have hbox_bdd : Bornology.IsBounded box1 := Metric.isBounded_closedBall.subset hbox_sub
  have hbox_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior box1 := by
    refine mem_interior.mpr ⟨Metric.ball 0 (1 / 2), fun z hz i ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hi : ‖z.ofLp i‖ ≤ ‖z‖ := PiLp.norm_apply_le z i
    rw [Real.norm_eq_abs] at hi; linarith
  let K := klqr A B R Plqr
  let Obar := maxLQRPosInvariant A B K box1 box1
  let X0bar := mpcFeasibleDom A B box1 box1 Obar 2
  have hObar_eq : Obar = box1 := by
    apply Subset.antisymm (fun z hz ↦ by simpa [matCLM_one] using (hz 0).1)
    intro z hz k
    have hpow_z : matCLM ((A + B * K) ^ k) z = (c_cl ^ k) • z := by
      rw [show A + B * K = c_cl • (1 : Matrix (Fin 2) (Fin 2) ℝ) from hcl,
        smul_pow, one_pow, matCLM_smul, matCLM_one]
      rfl
    have hKz : ∀ w : EuclideanSpace ℝ (Fin 2), matCLM K w = kgain • w := fun w ↦ by
      rw [show K = kgain • (1 : Matrix (Fin 2) (Fin 2) ℝ) from hK_eq, matCLM_smul, matCLM_one]
      rfl
    have hck_le : c_cl ^ k ≤ 1 := pow_le_one₀ hc_pos.le (by linarith)
    have hck_nn : 0 ≤ c_cl ^ k := pow_nonneg hc_pos.le k
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hpow_z]
      change |(c_cl ^ k) * z.ofLp i| ≤ 1
      rw [abs_mul, abs_of_nonneg hck_nn]
      nlinarith [hz i, abs_nonneg (z.ofLp i)]
    · rw [hpow_z, hKz]
      change |kgain * ((c_cl ^ k) * z.ofLp i)| ≤ 1
      rw [abs_mul, abs_mul, abs_of_nonneg hck_nn]
      have h1 : (c_cl ^ k) * |z.ofLp i| ≤ 1 := by nlinarith [hz i, abs_nonneg (z.ofLp i)]
      nlinarith [abs_nonneg kgain]
  have hX0bar_eq : X0bar = box1 :=
    Subset.antisymm (fun z (hz : z ∈ mpcFeasibleDom _ _ _ _ _ (1 + 1)) ↦ hz.1)
      (hObar_eq.symm.subset.trans (maxLQRPosInvariant_subset_mpcFeasibleDom A B K box1 box1 2))
  have hmpc_on_box : ∀ z ∈ box1,
      mpcPolicy A B Q R Plqr box1 box1 Obar 2 z = kgain • z := fun z hz ↦ by
    have hzO : z ∈ Obar := hObar_eq.symm ▸ hz
    rw [mpcPolicy_eq_klqr_of_mem_maxLQRPosInvariant hbox_poly.isClosed hbox_poly.convex
      hbox_poly.isClosed hbox_poly.convex hQ_pos.posSemidef hR_pos hDARE zero_lt_two hzO]
    rw [hK_eq, matCLM_smul, matCLM_one]
    rfl
  have hrefTraj_eq : ∀ z ∈ box1, ∀ k : ℕ,
      refTraj A B Q R Plqr box1 box1 Obar 2 z k = (c_cl ^ k) • z := by
    intro z hz k
    induction k with
    | zero => simp
    | succ k ih =>
      have hzk_mem : (c_cl ^ k) • z ∈ box1 := fun i ↦ by
        change |(c_cl ^ k) * z.ofLp i| ≤ 1
        rw [abs_mul, abs_of_nonneg (pow_nonneg hc_pos.le k)]
        have hck : c_cl ^ k ≤ 1 := pow_le_one₀ hc_pos.le (by linarith)
        nlinarith [hz i, abs_nonneg (z.ofLp i)]
      rw [refTraj_succ, ih, hmpc_on_box _ hzk_mem]
      have hstep : matCLM A ((c_cl ^ k) • z) + matCLM B (kgain • ((c_cl ^ k) • z)) =
          matCLM (A + B * K) ((c_cl ^ k) • z) := by
        have hB1 : matCLM B (kgain • ((c_cl ^ k) • z)) = matCLM (B * K) ((c_cl ^ k) • z) := by
          rw [show B = 1 from rfl, Matrix.one_mul,
            show K = kgain • (1 : Matrix (Fin 2) (Fin 2) ℝ) from hK_eq, matCLM_smul, matCLM_one]
          rfl
        rw [hB1, ← add_apply, ← matCLM_add]
      rw [hstep, show A + B * K = c_cl • (1 : Matrix (Fin 2) (Fin 2) ℝ) from hcl,
        matCLM_smul, matCLM_one]
      change c_cl • ((c_cl ^ k) • z) = (c_cl ^ (k + 1)) • z
      rw [smul_smul, pow_succ']
  let α : ℕ → ℝ := fun s ↦ ∑ k ∈ Finset.range s, (1 / 100 + kgain ^ 2) * (c_cl ^ 2) ^ k
  have hrefVal_eq : ∀ s : ℕ, ∀ z ∈ box1,
      refValueT A B Q R Plqr box1 box1 Obar 2 s z = α s * ‖z‖ ^ 2 := by
    intro s z hz
    rw [refValueT_def]
    have hterm : ∀ k ∈ Finset.range s,
        stageCost Q R (refTraj A B Q R Plqr box1 box1 Obar 2 z k)
          (mpcPolicy A B Q R Plqr box1 box1 Obar 2
            (refTraj A B Q R Plqr box1 box1 Obar 2 z k)) =
          ((1 / 100 + kgain ^ 2) * (c_cl ^ 2) ^ k) * ‖z‖ ^ 2 := by
      intro k _
      have hzk_mem : (c_cl ^ k) • z ∈ box1 := fun i ↦ by
        change |(c_cl ^ k) * z.ofLp i| ≤ 1
        rw [abs_mul, abs_of_nonneg (pow_nonneg hc_pos.le k)]
        have hck : c_cl ^ k ≤ 1 := pow_le_one₀ hc_pos.le (by linarith)
        nlinarith [hz i, abs_nonneg (z.ofLp i)]
      rw [hrefTraj_eq z hz k, hmpc_on_box _ hzk_mem, stageCost_def]
      have hdot1 : ∀ w : EuclideanSpace ℝ (Fin 2), w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := fun w ↦ by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs, sq_abs]
        ring
      simp only [Q, R, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
        hdot1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hc_pos.le k)]
      rw [mul_pow, mul_pow, sq_abs]
      ring_nf
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hα_bound : ∀ s : ℕ, 0 ≤ α s ∧ α s ≤ p := by
    intro s
    have hnn : 0 ≤ α s := Finset.sum_nonneg fun k _ ↦ by positivity
    have hdare_sc : p = (1 / 100 + kgain ^ 2) + p * c_cl ^ 2 := by
      have hp1 : p * (1 + p) = 1 / 100 * (1 + p) + (11 / 10 : ℝ) ^ 2 * p := by linarith [hp_sq]
      dsimp only [kgain, c_cl]
      field_simp [h1p_ne]
      nlinarith [hp1]
    have hgeom : ∀ m : ℕ, α m + p * (c_cl ^ 2) ^ m = p := fun m ↦ by
      induction m with
      | zero => simp [α]
      | succ m ih =>
        have hstep_α : α (m + 1) = α m + (1 / 100 + kgain ^ 2) * (c_cl ^ 2) ^ m :=
          Finset.sum_range_succ _ m
        have hstep_p : p * (c_cl ^ 2) ^ (m + 1) = (p * c_cl ^ 2) * (c_cl ^ 2) ^ m := by ring
        rw [hstep_α, hstep_p]
        have hcomb : (1 / 100 + kgain ^ 2) * (c_cl ^ 2) ^ m + (p * c_cl ^ 2) * (c_cl ^ 2) ^ m =
            p * (c_cl ^ 2) ^ m := by
          calc (1 / 100 + kgain ^ 2) * (c_cl ^ 2) ^ m + (p * c_cl ^ 2) * (c_cl ^ 2) ^ m
              = ((1 / 100 + kgain ^ 2) + p * c_cl ^ 2) * (c_cl ^ 2) ^ m := by ring
            _ = p * (c_cl ^ 2) ^ m := by rw [← hdare_sc]
        linarith [ih, hcomb]
    have hterm_nn : 0 ≤ p * (c_cl ^ 2) ^ s := by positivity
    exact ⟨hnn, by linarith [hgeom s]⟩
  let LVref : ℝ≥0 := ⟨4 / 5, by norm_num⟩
  have hsqrt2_lt : √2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hLV_all : ∀ s ≥ 1,
      LipschitzOnWith LVref (refValueT A B Q R Plqr box1 box1 Obar 2 s) X0bar ∧
      ∀ z₁ ∈ X0bar, ∀ z₂ ∈ X0bar,
        |refValueT A B Q R Plqr box1 box1 Obar 2 s z₁ -
         refValueT A B Q R Plqr box1 box1 Obar 2 s z₂| ≤
          (LVref : ℝ) * max ‖z₁‖ ‖z₂‖ * ‖z₁ - z₂‖ := by
    intro s _
    have hquad_lip : ∀ z₁ ∈ X0bar, ∀ z₂ ∈ X0bar,
        |refValueT A B Q R Plqr box1 box1 Obar 2 s z₁ -
         refValueT A B Q R Plqr box1 box1 Obar 2 s z₂| ≤
          (2 * p) * max ‖z₁‖ ‖z₂‖ * ‖z₁ - z₂‖ := by
      intro z₁ hz₁ z₂ hz₂
      have hz1b : z₁ ∈ box1 := hX0bar_eq ▸ hz₁
      have hz2b : z₂ ∈ box1 := hX0bar_eq ▸ hz₂
      rw [hrefVal_eq s z₁ hz1b, hrefVal_eq s z₂ hz2b, ← mul_sub, abs_mul,
        abs_of_nonneg (hα_bound s).1]
      have hsq_diff : |‖z₁‖ ^ 2 - ‖z₂‖ ^ 2| ≤ 2 * max ‖z₁‖ ‖z₂‖ * ‖z₁ - z₂‖ := by
        have h1 : |‖z₁‖ - ‖z₂‖| ≤ ‖z₁ - z₂‖ := abs_norm_sub_norm_le z₁ z₂
        have h2 : ‖z₁‖ + ‖z₂‖ ≤ 2 * max ‖z₁‖ ‖z₂‖ := by
          linarith [le_max_left ‖z₁‖ ‖z₂‖, le_max_right ‖z₁‖ ‖z₂‖]
        calc |‖z₁‖ ^ 2 - ‖z₂‖ ^ 2|
            = (‖z₁‖ + ‖z₂‖) * |‖z₁‖ - ‖z₂‖| := by
              rw [show ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 = (‖z₁‖ + ‖z₂‖) * (‖z₁‖ - ‖z₂‖) by ring,
                abs_mul, abs_of_nonneg (by positivity)]
          _ ≤ (2 * max ‖z₁‖ ‖z₂‖) * ‖z₁ - z₂‖ := by gcongr
      calc α s * |‖z₁‖ ^ 2 - ‖z₂‖ ^ 2|
          ≤ p * (2 * max ‖z₁‖ ‖z₂‖ * ‖z₁ - z₂‖) :=
            mul_le_mul (hα_bound s).2 hsq_diff (abs_nonneg _) hp_pos.le
        _ = (2 * p) * max ‖z₁‖ ‖z₂‖ * ‖z₁ - z₂‖ := by ring
    refine ⟨LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    · rw [Real.dist_eq, dist_eq_norm]
      have hm_le : max ‖z₁‖ ‖z₂‖ ≤ √2 := max_le
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hbox_sub (hX0bar_eq ▸ hz₁))
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hbox_sub (hX0bar_eq ▸ hz₂))
      have h2p_le : (2 * p) * max ‖z₁‖ ‖z₂‖ ≤ (LVref : ℝ) := by
        change (2 * p) * max ‖z₁‖ ‖z₂‖ ≤ 4 / 5
        nlinarith [hp_lt, hm_le, hsqrt2_lt, le_max_left ‖z₁‖ ‖z₂‖, norm_nonneg z₁]
      exact (hquad_lip z₁ hz₁ z₂ hz₂).trans (mul_le_mul_of_nonneg_right h2p_le (norm_nonneg _))
    · have h2p_lt : 2 * p ≤ (LVref : ℝ) := by change 2 * p ≤ 4 / 5; linarith
      exact (hquad_lip z₁ hz₁ z₂ hz₂).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2p_lt (by positivity)) (norm_nonneg _))
  let x : EuclideanSpace ℝ (Fin 2) := 0
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![9 / 10, 9 / 10]
  have hu_box : u ∈ box1 := fun i ↦ by fin_cases i <;> simp [u]
  have hv_box : v ∈ box1 := fun i ↦ by fin_cases i <;> simp [v] <;> norm_num
  have hu_norm_sq : ‖u‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u]; norm_num
  have hv_norm_sq : ‖v‖ ^ 2 = 162 / 100 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v]; norm_num
  have hu_norm : ‖u‖ = √2 := by
    rw [← Real.sqrt_sq (norm_nonneg u), hu_norm_sq]
  have huv_norm : ‖u - v‖ = √2 / 10 := by
    have hsq : ‖u - v‖ ^ 2 = (√2 / 10) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, div_pow, Real.sq_sqrt (by norm_num)]
      simp [u, v]; norm_num
    nlinarith [norm_nonneg (u - v), Real.sqrt_nonneg 2]
  have hR_op : ‖matCLM R‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      rw [show matCLM R z = z by simp [R, matCLM_one], one_mul]
  have hB_op : ‖matCLM B‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      rw [show matCLM B z = z by simp [B, matCLM_one], one_mul]
  have hx_X0 : x ∈ X0bar := hX0bar_eq.symm ▸ (interior_subset hbox_int)
  have hnext_u : matCLM A x + matCLM B u = u := by simp [x, B, matCLM_one]
  have hnext_v : matCLM A x + matCLM B v = v := by simp [x, B, matCLM_one]
  let q_u := refQ A B Q R Plqr box1 box1 Obar 2 2 1 x u
  let q_v := refQ A B Q R Plqr box1 box1 Obar 2 2 1 x v
  have hQdiff : |q_u - q_v| = 19 / 50 := by
    have hqu : q_u = 2 := by
      dsimp only [q_u]
      rw [refQ_def, show 2 - 1 - 1 = 0 by rfl, refValueT_zero, add_zero, stageCost_def]
      have hxq : x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) = 0 := by simp [x]
      have hur : u.ofLp ⬝ᵥ (R *ᵥ u.ofLp) = 2 := by
        simp [R, u, dotProduct, Fin.sum_univ_two]; norm_num
      rw [hxq, zero_add, hur]
    have hqv : q_v = 162 / 100 := by
      dsimp only [q_v]
      rw [refQ_def, show 2 - 1 - 1 = 0 by rfl, refValueT_zero, add_zero, stageCost_def]
      have hxq : x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) = 0 := by simp [x]
      have hvr : v.ofLp ⬝ᵥ (R *ᵥ v.ofLp) = 162 / 100 := by
        simp [R, v, dotProduct, Fin.sum_univ_two]; norm_num
      rw [hxq, zero_add, hvr]
    rw [hqu, hqv]; norm_num
  have hrhs_le : (‖matCLM R‖ * √2 + (LVref : ℝ) * √2 * ‖matCLM B‖) * ‖u - v‖ ≤ 9 / 25 := by
    rw [huv_norm]
    have h1 : ‖matCLM R‖ * √2 ≤ 1 * √2 :=
      mul_le_mul_of_nonneg_right hR_op (Real.sqrt_nonneg 2)
    have h2 : (LVref : ℝ) * √2 * ‖matCLM B‖ ≤ (4 / 5) * √2 * 1 :=
      mul_le_mul_of_nonneg_left hB_op (mul_nonneg (by norm_num) (Real.sqrt_nonneg 2))
    have hsum : ‖matCLM R‖ * √2 + (LVref : ℝ) * √2 * ‖matCLM B‖ ≤ (9 / 5) * √2 := by
      change ‖matCLM R‖ * √2 + (4 / 5 : ℝ) * √2 * ‖matCLM B‖ ≤ (9 / 5) * √2
      linarith only [h1, h2]
    calc (‖matCLM R‖ * √2 + (LVref : ℝ) * √2 * ‖matCLM B‖) * (√2 / 10)
        ≤ ((9 / 5) * √2) * (√2 / 10) :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = 9 / 25 := by
          have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
          nlinarith only [hsq2]
  have hfinal_lt : (‖matCLM R‖ * √2 + (LVref : ℝ) * √2 * ‖matCLM B‖) * ‖u - v‖ < |q_u - q_v| := by
    rw [hQdiff]; exact lt_of_le_of_lt hrhs_le (by norm_num)
  have hu_X0 : matCLM A x + matCLM B u ∈ X0bar := by
    rw [hnext_u]; exact hX0bar_eq.symm ▸ hu_box
  have hv_X0 : matCLM A x + matCLM B v ∈ X0bar := by
    rw [hnext_v]; exact hX0bar_eq.symm ▸ hv_box
  refine ⟨A, B, Q, R, Plqr, box1, box1, √2, √2, LVref, x, u, v,
    hA_not_stab, hQ_pos, hR_pos, hDARE,
    hbox_poly, hbox_bdd, hbox_poly, hbox_bdd, hbox_int, hbox_int,
    by positivity, hbox_sub, ⟨u, hu_box, hu_norm⟩,
    by positivity, hbox_sub, ⟨u, hu_box, hu_norm⟩,
    show (0 : ℝ) < 4 / 5 by norm_num, hLV_all, hx_X0, hu_box, hv_box,
    hu_X0, hv_X0, hfinal_lt⟩

/-- **Repaired Lemma **:
when `R` is symmetric, `U ⊆ Metric.closedBall 0 Bu`, `refValueT ... (T - 1 - t)` is
`LV`-Lipschitz on `X0bar`, and the next states `A x + B u`, `A x + B v` lie in `X0bar`, we have
$$|\bar Q_t(x, u) - \bar Q_t(x, v)| \le (2 B_u \|R\| + L_V \|B\|) \|u - v\|.$$ -/
theorem refQ_control_lipschitz_repaired {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pf : Matrix n n ℝ}
    {Xbar : Set (EuclideanSpace ℝ n)} {Ubar : Set (EuclideanSpace ℝ m)}
    {Obar X0bar : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)}
    {Bu : ℝ} (hU_sub : U ⊆ Metric.closedBall 0 Bu)
    (hR_symm : R.IsSymm) {LV : ℝ≥0} {N T t : ℕ}
    (hLV : LipschitzOnWith LV (refValueT A B Q R Pf Xbar Ubar Obar N (T - 1 - t)) X0bar)
    (x : EuclideanSpace ℝ n) {u v : EuclideanSpace ℝ m} (hu : u ∈ U) (hv : v ∈ U)
    (hnext_u : matCLM A x + matCLM B u ∈ X0bar)
    (hnext_v : matCLM A x + matCLM B v ∈ X0bar) :
    |refQ A B Q R Pf Xbar Ubar Obar N T t x u - refQ A B Q R Pf Xbar Ubar Obar N T t x v| ≤
      (2 * Bu * ‖matCLM R‖ + (LV : ℝ) * ‖matCLM B‖) * ‖u - v‖ := by
  have hu_n : ‖u‖ ≤ Bu := by simpa [Metric.mem_closedBall, dist_zero_right] using hU_sub hu
  have hv_n : ‖v‖ ≤ Bu := by simpa [Metric.mem_closedBall, dist_zero_right] using hU_sub hv
  have hR_diff := quad_diff_le hR_symm hu_n hv_n
  have hJ_diff :
      |refValueT A B Q R Pf Xbar Ubar Obar N (T - 1 - t) (matCLM A x + matCLM B u) -
       refValueT A B Q R Pf Xbar Ubar Obar N (T - 1 - t) (matCLM A x + matCLM B v)| ≤
        (LV : ℝ) * ‖matCLM B‖ * ‖u - v‖ := by
    have h1 : ‖(matCLM A x + matCLM B u) - (matCLM A x + matCLM B v)‖ ≤ ‖matCLM B‖ * ‖u - v‖ := by
      rw [add_sub_add_left_eq_sub, ← map_sub]
      exact (matCLM B).le_opNorm (u - v)
    calc _ ≤ (LV : ℝ) * ‖(matCLM A x + matCLM B u) - (matCLM A x + matCLM B v)‖ := by
            simpa [dist_eq_norm] using hLV.dist_le_mul _ hnext_u _ hnext_v
      _ ≤ (LV : ℝ) * (‖matCLM B‖ * ‖u - v‖) :=
            mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg LV)
      _ = (LV : ℝ) * ‖matCLM B‖ * ‖u - v‖ := by ring
  rw [refQ_def, refQ_def, stageCost_def, stageCost_def,
    show ((x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) + u.ofLp ⬝ᵥ (R *ᵥ u.ofLp)) +
        refValueT A B Q R Pf Xbar Ubar Obar N (T - 1 - t) (matCLM A x + matCLM B u)) -
      ((x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) + v.ofLp ⬝ᵥ (R *ᵥ v.ofLp)) +
        refValueT A B Q R Pf Xbar Ubar Obar N (T - 1 - t) (matCLM A x + matCLM B v)) =
      (u.ofLp ⬝ᵥ (R *ᵥ u.ofLp) - v.ofLp ⬝ᵥ (R *ᵥ v.ofLp)) +
      (refValueT A B Q R Pf Xbar Ubar Obar N (T - 1 - t) (matCLM A x + matCLM B u) -
        refValueT A B Q R Pf Xbar Ubar Obar N (T - 1 - t) (matCLM A x + matCLM B v)) by ring]
  calc |(u.ofLp ⬝ᵥ (R *ᵥ u.ofLp) - v.ofLp ⬝ᵥ (R *ᵥ v.ofLp)) +
          (refValueT A B Q R Pf Xbar Ubar Obar N (T - 1 - t) (matCLM A x + matCLM B u) -
            refValueT A B Q R Pf Xbar Ubar Obar N (T - 1 - t) (matCLM A x + matCLM B v))|
      ≤ |u.ofLp ⬝ᵥ (R *ᵥ u.ofLp) - v.ofLp ⬝ᵥ (R *ᵥ v.ofLp)| +
          |refValueT A B Q R Pf Xbar Ubar Obar N (T - 1 - t) (matCLM A x + matCLM B u) -
            refValueT A B Q R Pf Xbar Ubar Obar N (T - 1 - t) (matCLM A x + matCLM B v)| :=
        abs_add_le _ _
    _ ≤ 2 * Bu * ‖matCLM R‖ * ‖u - v‖ + (LV : ℝ) * ‖matCLM B‖ * ‖u - v‖ :=
        add_le_add hR_diff hJ_diff
    _ = (2 * Bu * ‖matCLM R‖ + (LV : ℝ) * ‖matCLM B‖) * ‖u - v‖ := by ring

end ReferenceQAndLipschitzness

/-! ### Part 2: Suboptimality Guarantee of Forward-Switch -/

section SwitchPerformanceTheorem

variable {n m : Type*} [Fintype n] [Fintype m]

private lemma isClosed_mpcFeasibleDom {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)}
    {Xf : Set (EuclideanSpace ℝ n)}
    (hX_cl : IsClosed X) (hU_cl : IsClosed U) (hU_bdd : Bornology.IsBounded U)
    (hXf_cl : IsClosed Xf) (N : ℕ) :
    IsClosed (mpcFeasibleDom A B X U Xf N) := by
  induction N with
  | zero => exact hXf_cl
  | succ N ih =>
    rw [mpcFeasibleDom_succ]
    by_cases hUne : U.Nonempty
    · have hU_cpt : IsCompact U := Metric.isCompact_of_isClosed_isBounded hU_cl hU_bdd
      have hfib_cl : IsClosed {p : EuclideanSpace ℝ n × EuclideanSpace ℝ m |
          p.1 ∈ X ∧ p.2 ∈ U ∧ matCLM A p.1 + matCLM B p.2 ∈ mpcFeasibleDom A B X U Xf N} := by
        have heq : {p : EuclideanSpace ℝ n × EuclideanSpace ℝ m |
            p.1 ∈ X ∧ p.2 ∈ U ∧ matCLM A p.1 + matCLM B p.2 ∈ mpcFeasibleDom A B X U Xf N} =
            (Prod.fst ⁻¹' X) ∩ (Prod.snd ⁻¹' U) ∩
              ((fun p : EuclideanSpace ℝ n × EuclideanSpace ℝ m ↦
                matCLM A p.1 + matCLM B p.2) ⁻¹' mpcFeasibleDom A B X U Xf N) := by
          ext ⟨x, u⟩; simp [and_assoc]
        rw [heq]
        exact ((hX_cl.preimage continuous_fst).inter (hU_cl.preimage continuous_snd)).inter
          (ih.preimage (((matCLM A).continuous.comp continuous_fst).add
            ((matCLM B).continuous.comp continuous_snd)))
      rw [← isSeqClosed_iff_isClosed]
      intro seq x hmem hlim
      choose u huU huNext using fun k ↦ (hmem k).2
      obtain ⟨uStar, _, φ, hφ, hu_lim⟩ := hU_cpt.tendsto_subseq huU
      have hpair_lim : Tendsto (fun k ↦ (seq (φ k), u (φ k))) atTop (𝓝 (x, uStar)) :=
        (hlim.comp hφ.tendsto_atTop).prodMk_nhds hu_lim
      have hpair_mem : (x, uStar) ∈ {p : EuclideanSpace ℝ n × EuclideanSpace ℝ m |
          p.1 ∈ X ∧ p.2 ∈ U ∧ matCLM A p.1 + matCLM B p.2 ∈ mpcFeasibleDom A B X U Xf N} :=
        hfib_cl.mem_of_tendsto hpair_lim
          (Eventually.of_forall fun k ↦ ⟨(hmem (φ k)).1, huU (φ k), huNext (φ k)⟩)
      exact ⟨hpair_mem.1, uStar, hpair_mem.2.1, hpair_mem.2.2⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hUne
      subst hUne
      have hempty : {x ∈ X | ∃ u ∈ (∅ : Set (EuclideanSpace ℝ m)),
          matCLM A x + matCLM B u ∈ mpcFeasibleDom A B X ∅ Xf N} = ∅ := by
        ext x; simp
      rw [hempty]
      exact isClosed_empty

private lemma norm_sub_hilbertProjection_le_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (z : E) {w : E} (hw : w ∈ K) :
    ‖z - GameTheory.hilbertProjection K hne hcomp hconv z‖ ≤ ‖z - w‖ := by
  set p := GameTheory.hilbertProjection K hne hcomp hconv z
  have hob := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv z hw
  have hsplit : z - w = (z - p) + (p - w) := by abel
  have hneg : p - w = -(w - p) := by abel
  have hsq : ‖z - p‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, hneg, inner_neg_right, norm_neg]
    nlinarith [sq_nonneg ‖w - p‖]
  nlinarith [norm_nonneg (z - p), norm_nonneg (z - w)]

private lemma projected_pdl_telescoping {E U : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup U] [NormedSpace ℝ E] [NormedSpace ℝ U]
    (FA : E →L[ℝ] E) (FB : U →L[ℝ] E)
    (ℓ : E → U → ℝ) (V : ℕ → E → ℝ) (πRef : E → U) (proj : E → E)
    {X0bar : Set E} {Bx Bu LQ LR : ℝ} {LV : ℝ≥0}
    (hproj_mem : ∀ z, proj z ∈ X0bar)
    (hproj_id : ∀ {z}, z ∈ X0bar → proj z = z)
    (hproj_lip : LipschitzWith 1 proj)
    (hbellman : ∀ k z, V (k + 1) z = ℓ z (πRef z) + V k (FA z + FB (πRef z)))
    (hV0 : ∀ z, V 0 z = 0)
    (hpers : ∀ z ∈ X0bar, FA z + FB (πRef z) ∈ X0bar ∧ ‖z‖ ≤ Bx ∧ ‖πRef z‖ ≤ Bu)
    (hLV : ∀ k, LipschitzOnWith LV (V k) X0bar)
    (hℓ_lip : ∀ x₁ x₂ u₁ u₂, ‖x₁‖ ≤ Bx → ‖x₂‖ ≤ Bx → ‖u₁‖ ≤ Bu → ‖u₂‖ ≤ Bu →
      ℓ x₁ u₁ - ℓ x₂ u₂ ≤ 2 * Bx * LQ * ‖x₁ - x₂‖ + 2 * Bu * LR * ‖u₁ - u₂‖)
    (hBx : 0 ≤ Bx) (hBu : 0 ≤ Bu) (hLQ : 0 ≤ LQ) (hLR : 0 ≤ LR)
    {κ Cdu ε : ℝ} (hκ : 0 ≤ κ) (hCdu : 0 ≤ Cdu) (hε : 0 ≤ ε)
    {T τHat τStar : ℕ} (hτHat_star : τHat ≤ τStar)
    {x₀ : E} (hx₀ : x₀ ∈ X0bar)
    (xTilde : ℕ → E) (uTilde : ℕ → U)
    (hdyn : ∀ s, xTilde (s + 1) = FA (xTilde s) + FB (uTilde s))
    (hx_zero : xTilde 0 = x₀)
    (hXU_norm : ∀ s, ‖xTilde s‖ ≤ Bx ∧ ‖uTilde s‖ ≤ Bu)
    (hxp_pre : ∀ s < τHat, ‖xTilde s - proj (xTilde s)‖ ≤ κ * ε)
    (hu_pre : ∀ s < τHat, ‖uTilde s - πRef (proj (xTilde s))‖ ≤ Cdu * ε)
    (hx_post : ∀ s ≥ τHat, xTilde s ∈ X0bar ∧ uTilde s = πRef (xTilde s)) :
    let Cx := 2 * Bx * LQ + (LV : ℝ) * ‖FA‖
    let Cu := 2 * Bu * LR + (LV : ℝ) * ‖FB‖
    let Csys := Cx * κ + Cu * Cdu
    (∑ s ∈ Finset.range T, ℓ (xTilde s) (uTilde s)) - V T x₀ ≤
      Csys * (τStar : ℝ) * ε := by
  intro Cx Cu Csys
  have hCx_nn : 0 ≤ Cx := by dsimp [Cx]; positivity
  have hCu_nn : 0 ≤ Cu := by dsimp [Cu]; positivity
  have hCsys_nn : 0 ≤ Csys := by dsimp [Csys]; positivity
  let p : ℕ → E := fun s ↦ proj (xTilde s)
  have hp0 : p 0 = x₀ := by dsimp [p]; rw [hx_zero, hproj_id hx₀]
  have htele : V T x₀ = ∑ s ∈ Finset.range T, (V (T - s) (p s) - V (T - (s + 1)) (p (s + 1))) := by
    have hsum := Finset.sum_range_sub' (fun s ↦ V (T - s) (p s)) T
    simp only [Nat.sub_zero, Nat.sub_self, hV0, sub_zero, hp0] at hsum
    exact hsum.symm
  rw [htele, ← Finset.sum_sub_distrib]
  have hstep : ∀ s ∈ Finset.range T,
      ℓ (xTilde s) (uTilde s) - (V (T - s) (p s) - V (T - (s + 1)) (p (s + 1))) ≤
      if s < τHat then Csys * ε else 0 := by
    intro s hs
    have hsT : s < T := Finset.mem_range.mp hs
    have hsub1 : T - s = (T - 1 - s) + 1 := by omega
    have hsub2 : T - (s + 1) = T - 1 - s := by omega
    rw [hsub1, hsub2, hbellman]
    split_ifs with hst
    · obtain ⟨hzNext_mem, hps_n, hup_n⟩ := hpers (p s) (hproj_mem (xTilde s))
      set zNext := FA (p s) + FB (πRef (p s))
      have hcost : ℓ (xTilde s) (uTilde s) - ℓ (p s) (πRef (p s)) ≤
          2 * Bx * LQ * ‖xTilde s - p s‖ + 2 * Bu * LR * ‖uTilde s - πRef (p s)‖ :=
        hℓ_lip _ _ _ _ (hXU_norm s).1 hps_n (hXU_norm s).2 hup_n
      have hnext_diff : ‖p (s + 1) - zNext‖ ≤
          ‖FA‖ * ‖xTilde s - p s‖ + ‖FB‖ * ‖uTilde s - πRef (p s)‖ := by
        calc ‖p (s + 1) - zNext‖ = ‖proj (xTilde (s + 1)) - proj zNext‖ := by
              dsimp [p]; rw [hproj_id hzNext_mem]
          _ ≤ 1 * ‖xTilde (s + 1) - zNext‖ := by
              simpa [dist_eq_norm] using hproj_lip.dist_le_mul _ _
          _ = ‖FA (xTilde s - p s) + FB (uTilde s - πRef (p s))‖ := by
              rw [one_mul, hdyn s]; dsimp [zNext]
              rw [add_sub_add_comm, ← map_sub, ← map_sub]
          _ ≤ ‖FA‖ * ‖xTilde s - p s‖ + ‖FB‖ * ‖uTilde s - πRef (p s)‖ :=
              (norm_add_le _ _).trans (add_le_add (FA.le_opNorm _) (FB.le_opNorm _))
      have hval_diff : V (T - 1 - s) (p (s + 1)) - V (T - 1 - s) zNext ≤
          (LV : ℝ) * ‖p (s + 1) - zNext‖ := by
        have habs : |V (T - 1 - s) (p (s + 1)) - V (T - 1 - s) zNext| ≤
            (LV : ℝ) * ‖p (s + 1) - zNext‖ := by
          simpa [Real.dist_eq, dist_eq_norm] using
            (hLV (T - 1 - s)).dist_le_mul (p (s + 1)) (hproj_mem _) zNext hzNext_mem
        exact le_of_abs_le habs
      have hlv_next := mul_le_mul_of_nonneg_left hnext_diff (NNReal.coe_nonneg LV)
      have h1 := mul_le_mul_of_nonneg_left (hxp_pre s hst) hCx_nn
      have h2 := mul_le_mul_of_nonneg_left (hu_pre s hst) hCu_nn
      have hcs : Cx * (κ * ε) + Cu * (Cdu * ε) = Csys * ε := by dsimp [Csys]; ring
      have hdecomp : Cx * ‖xTilde s - p s‖ + Cu * ‖uTilde s - πRef (p s)‖ =
          (2 * Bx * LQ * ‖xTilde s - p s‖ + 2 * Bu * LR * ‖uTilde s - πRef (p s)‖) +
          (LV : ℝ) * (‖FA‖ * ‖xTilde s - p s‖ + ‖FB‖ * ‖uTilde s - πRef (p s)‖) := by
        dsimp [Cx, Cu]; ring
      linarith only [hcost, hval_diff, hlv_next, h1, h2, hcs, hdecomp]
    · have hge : τHat ≤ s := Nat.not_lt.mp hst
      obtain ⟨hxs_mem, hus_eq⟩ := hx_post s hge
      obtain ⟨hxsucc_mem, _⟩ := hx_post (s + 1) (Nat.le_succ_of_le hge)
      have hps_eq : p s = xTilde s := hproj_id hxs_mem
      have hpsucc_eq : p (s + 1) = xTilde (s + 1) := hproj_id hxsucc_mem
      have hxsucc_eq : xTilde (s + 1) = FA (xTilde s) + FB (πRef (xTilde s)) := by
        rw [hdyn s, hus_eq]
      rw [hps_eq, hpsucc_eq, hus_eq, ← hxsucc_eq]
      linarith
  have hCsys_eps : 0 ≤ Csys * ε := mul_nonneg hCsys_nn hε
  calc ∑ s ∈ Finset.range T,
        (ℓ (xTilde s) (uTilde s) - (V (T - s) (p s) - V (T - (s + 1)) (p (s + 1))))
      ≤ ∑ s ∈ Finset.range T, (if s < τHat then Csys * ε else 0) :=
        Finset.sum_le_sum hstep
    _ = (((Finset.range T).filter (· < τHat)).card : ℝ) * (Csys * ε) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (τHat : ℝ) * (Csys * ε) := by
        have hcard : ((Finset.range T).filter (· < τHat)).card ≤ τHat := by
          calc ((Finset.range T).filter (· < τHat)).card
              ≤ (Finset.range τHat).card := by
                apply Finset.card_le_card
                intro x hx
                simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
                exact hx.2
            _ = τHat := Finset.card_range τHat
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hCsys_eps
    _ ≤ (τStar : ℝ) * (Csys * ε) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hτHat_star) hCsys_eps
    _ = Csys * (τStar : ℝ) * ε := by ring

/-- **Deterministic Projected-PDL Trajectory Bound (Appendix C.4, )**:
under polyhedral state/input constraints `(X, U)` and stabilizing DARE `Plqr`, there exists a
**horizon- and $\varepsilon$-independent** system constant $C_{\mathrm{sys}} \ge 0$ (depending only
on $A, B, Q, R, P_{\mathrm{lqr}}, \mathcal{X}, \mathcal{U}, \Delta, N$, and $\kappa$) such that for
**every** $\varepsilon > 0$ with $\Delta \subseteq \overline{\mathcal{B}}(0, \kappa \varepsilon)$
and every feasible `Forward-Switch` rollout from $x_0 \in \bar{\mathcal{X}}_0$,
$$\tilde J_T(x_0) - \bar J_T(x_0) \le C_{\mathrm{sys}} \, \tau^\star \, \varepsilon.$$ -/
theorem forwardSwitch_performance_of_trajectory [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Plqr : Matrix n n ℝ} {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)}
    {Δ : Set (EuclideanSpace ℝ n)}
    (hX_poly : TauCeti.IsConvexPolyhedron X) (hX_bdd : Bornology.IsBounded X)
    (hU_poly : TauCeti.IsConvexPolyhedron U) (hU_bdd : Bornology.IsBounded U)
    (hΔ_cl : IsClosed Δ) (hΔ_cv : Convex ℝ Δ) (hΔ_bdd : Bornology.IsBounded Δ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hDARE : Matrix.IsStabilizingDARE A B Q R Plqr)
    (hXb0 : (0 : EuclideanSpace ℝ n) ∈ interior (pontryaginDiff X Δ))
    (hUb0 : (0 : EuclideanSpace ℝ m) ∈ interior (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ)))
    {κ : ℝ} (hκ : 0 ≤ κ) (hB_pos : 0 < ‖matCLM B‖) (N : ℕ) :
    let K := klqr A B R Plqr
    let Xbar := pontryaginDiff X Δ
    let Ubar := pontryaginDiff U (matCLM K '' Δ)
    let Obar := maxLQRPosInvariant A B K Xbar Ubar
    let X0bar := mpcFeasibleDom A B Xbar Ubar Obar (N + 1)
    ∃ Csys : ℝ, 0 ≤ Csys ∧
      ∀ {ε : ℝ}, 0 < ε →
        Δ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ n) (κ * ε) →
        ∀ {πExpert : EuclideanSpace ℝ n → EuclideanSpace ℝ m},
        EqOn πExpert (rmpcPolicy A B Q R Plqr K Xbar Ubar Obar Δ (N + 1))
          ((X0bar + Δ) ∩ X) →
        ∀ {T τHat τStar : ℕ}
          (πHat : Fin T → (EuclideanSpace ℝ n → EuclideanSpace ℝ m))
          (hτHat_le_star : τHat ≤ τStar) (hτStar_T : τStar ≤ T)
          {x₀ : EuclideanSpace ℝ n}, x₀ ∈ X0bar →
        (∀ t : ℕ, switchTraj A B πHat K τHat x₀ 0 t ∈ X ∧
          forwardSwitchPolicy πHat K τHat t (switchTraj A B πHat K τHat x₀ 0 t) ∈ U) →
        (∀ t < τHat, switchTraj A B πHat K τHat x₀ 0 t ∈ (X0bar + Δ) ∩ X) →
        (∀ t ≥ τHat, switchTraj A B πHat K τHat x₀ 0 t ∈ Obar) →
        (∀ t (ht : t < τHat),
          ‖πExpert (switchTraj A B πHat K τHat x₀ 0 t) -
            πHat ⟨t, lt_of_lt_of_le ht (hτHat_le_star.trans hτStar_T)⟩
              (switchTraj A B πHat K τHat x₀ 0 t)‖ ≤ ε / ‖matCLM B‖) →
        switchValueT A B Q R πHat K τHat T x₀ -
          refValueT A B Q R Plqr Xbar Ubar Obar (N + 1) T x₀ ≤
          Csys * (τStar : ℝ) * ε := by
  set K := klqr A B R Plqr
  set Xbar := pontryaginDiff X Δ
  set Ubar := pontryaginDiff U (matCLM K '' Δ)
  set Obar := maxLQRPosInvariant A B K Xbar Ubar
  set X0bar := mpcFeasibleDom A B Xbar Ubar Obar (N + 1)
  have hP_psd := (Matrix.isStabilizingDARE_iff.mp hDARE).1
  have hstab : (A + B * K).IsSchurStable := by
    simpa [K] using (Matrix.isStabilizingDARE_iff.mp hDARE).2.2
  have hXb_poly : TauCeti.IsConvexPolyhedron Xbar :=
    isConvexPolyhedron_pontryaginDiff hX_poly hΔ_bdd
  have hΔK_bdd : Bornology.IsBounded (matCLM K '' Δ) := by
    obtain ⟨BΔ, hBΔ⟩ := hΔ_bdd.subset_closedBall (0 : EuclideanSpace ℝ n)
    refine Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ m))
      (r := ‖matCLM K‖ * max BΔ 0) |>.subset ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hy_n : ‖y‖ ≤ max BΔ 0 :=
      (show ‖y‖ ≤ BΔ by simpa [dist_zero_right] using hBΔ hy).trans (le_max_left _ _)
    exact ((matCLM K).le_opNorm y).trans (mul_le_mul_of_nonneg_left hy_n (norm_nonneg _))
  have hUb_poly : TauCeti.IsConvexPolyhedron Ubar :=
    isConvexPolyhedron_pontryaginDiff hU_poly hΔK_bdd
  have hXb_sub : Xbar ⊆ X := fun _ hx ↦ hx.1
  have hUb_sub : Ubar ⊆ U := fun _ hu ↦ hu.1
  have hXb_bdd : Bornology.IsBounded Xbar := hX_bdd.subset hXb_sub
  have hUb_bdd : Bornology.IsBounded Ubar := hU_bdd.subset hUb_sub
  have hO_poly : TauCeti.IsConvexPolyhedron Obar :=
    isConvexPolyhedron_maxLQRPosInvariant hXb_poly hUb_poly hXb_bdd hXb0 hUb0 hstab
  have hO0 : (0 : EuclideanSpace ℝ n) ∈ interior Obar :=
    zero_mem_interior_maxLQRPosInvariant hXb0 hUb0 hstab
  obtain ⟨Lπ, hLπ⟩ := exists_lipschitzOnWith_mpcPolicy (A := A) (B := B)
    hXb_poly hUb_poly hO_poly hQ.posSemidef hR hP_psd (N + 1)
  obtain ⟨LV, hLV⟩ := exists_uniform_lipschitzOnWith_refValueT
    hXb_poly hXb_bdd hXb0 hUb_poly hUb_bdd hUb0 hQ hR hDARE N
  have hX0bar_cl : IsClosed X0bar :=
    isClosed_mpcFeasibleDom (A := A) (B := B) hXb_poly.isClosed hUb_poly.isClosed hUb_bdd
      hO_poly.isClosed (N + 1)
  have hX0bar_cv : Convex ℝ X0bar :=
    convex_mpcFeasibleDom (A := A) (B := B) hXb_poly.convex hUb_poly.convex hO_poly.convex (N + 1)
  have hX0bar_ne : X0bar.Nonempty :=
    ⟨0, zero_mem_mpcFeasibleDom (interior_subset hXb0) (interior_subset hUb0)
      (interior_subset hO0) (N + 1)⟩
  set projX0 : EuclideanSpace ℝ n → EuclideanSpace ℝ n :=
    GameTheory.hilbertProjection X0bar hX0bar_ne hX0bar_cl.isComplete hX0bar_cv
  set πRef : EuclideanSpace ℝ n → EuclideanSpace ℝ m :=
    mpcPolicy A B Q R Plqr Xbar Ubar Obar (N + 1)
  set VRef : ℕ → EuclideanSpace ℝ n → ℝ :=
    refValueT A B Q R Plqr Xbar Ubar Obar (N + 1)
  obtain ⟨BX, hBX⟩ := hX_bdd.subset_closedBall (0 : EuclideanSpace ℝ n)
  obtain ⟨BU, hBU⟩ := hU_bdd.subset_closedBall (0 : EuclideanSpace ℝ m)
  let Bx : ℝ := max BX 0 + 1
  let Bu : ℝ := max BU 0 + 1
  have hBx_pos : 0 < Bx := by dsimp [Bx]; linarith [le_max_right BX 0]
  have hBu_pos : 0 < Bu := by dsimp [Bu]; linarith [le_max_right BU 0]
  let Cdu : ℝ := 1 / ‖matCLM B‖ + ‖matCLM K‖ * κ + (Lπ : ℝ) * (2 * κ)
  have hCdu_nn : 0 ≤ Cdu := by dsimp [Cdu]; positivity
  let Csys : ℝ :=
    (2 * Bx * ‖matCLM Q‖ + (LV : ℝ) * ‖matCLM A‖) * κ +
    (2 * Bu * ‖matCLM R‖ + (LV : ℝ) * ‖matCLM B‖) * Cdu
  refine ⟨Csys, by dsimp [Csys]; positivity, ?_⟩
  intro ε hε hΔ_eps πExpert hExpert_eq T τHat τStar πHat hτHat_le_star hτStar_T
    x₀ hx₀ hx_X hx_tube hx_O hbound
  have hτHat_T : τHat ≤ T := hτHat_le_star.trans hτStar_T
  set xTilde : ℕ → EuclideanSpace ℝ n := switchTraj A B πHat K τHat x₀ 0
  set uTilde : ℕ → EuclideanSpace ℝ m := fun s ↦ forwardSwitchPolicy πHat K τHat s (xTilde s)
  have hpers_z : ∀ z ∈ X0bar, matCLM A z + matCLM B (πRef z) ∈ X0bar ∧
      ‖z‖ ≤ Bx ∧ ‖πRef z‖ ≤ Bu := by
    intro z hz
    have hp := mpc_persistent_feasibility hXb_poly.isClosed hXb_poly.convex
      hUb_poly.isClosed hUb_poly.convex hQ.posSemidef hR hP_psd N hz
    have hz_n : ‖z‖ ≤ BX := by simpa [dist_zero_right] using hBX (hXb_sub hp.1)
    have hpi_mem : πRef z ∈ Ubar := by simpa [πRef, mpcPolicy_succ] using hp.2.1
    have hu_n : ‖πRef z‖ ≤ BU := by simpa [dist_zero_right] using hBU (hUb_sub hpi_mem)
    exact ⟨hp.2.2, by dsimp [Bx]; linarith [le_max_left BX 0],
      by dsimp [Bu]; linarith [le_max_left BU 0]⟩
  have hstage_lip : ∀ x₁ x₂ u₁ u₂, ‖x₁‖ ≤ Bx → ‖x₂‖ ≤ Bx → ‖u₁‖ ≤ Bu → ‖u₂‖ ≤ Bu →
      stageCost Q R x₁ u₁ - stageCost Q R x₂ u₂ ≤
        2 * Bx * ‖matCLM Q‖ * ‖x₁ - x₂‖ + 2 * Bu * ‖matCLM R‖ * ‖u₁ - u₂‖ := by
    intro x₁ x₂ u₁ u₂ hx₁ hx₂ hu₁ hu₂
    have h1 := le_of_abs_le (quad_diff_le hQ.isHermitian.isSymm hx₁ hx₂)
    have h2 := le_of_abs_le (quad_diff_le hR.isHermitian.isSymm hu₁ hu₂)
    rw [stageCost_def, stageCost_def]
    linarith only [h1, h2]
  have hXU_norm : ∀ s : ℕ, ‖xTilde s‖ ≤ Bx ∧ ‖uTilde s‖ ≤ Bu := fun s ↦ by
    have h1 : ‖xTilde s‖ ≤ BX := by simpa [dist_zero_right] using hBX (hx_X s).1
    have h2 : ‖uTilde s‖ ≤ BU := by simpa [dist_zero_right] using hBU (hx_X s).2
    exact ⟨by dsimp [Bx]; linarith [le_max_left BX 0],
      by dsimp [Bu]; linarith [le_max_left BU 0]⟩
  have hpre_bounds : ∀ s < τHat,
      ‖xTilde s - projX0 (xTilde s)‖ ≤ κ * ε ∧
      ‖uTilde s - πRef (projX0 (xTilde s))‖ ≤ Cdu * ε := by
    intro s hst
    have hsT : s < T := lt_of_lt_of_le hst hτHat_T
    set xr := rmpcRefState A B Q R Plqr Xbar Ubar Obar Δ (N + 1) (xTilde s)
    obtain ⟨hadm_s, _⟩ := isRMPCAdmissible_and_isMinOn_rmpcOptPair
      hXb_poly.isClosed hXb_poly.convex hUb_poly.isClosed hUb_poly.convex
      hO_poly.isClosed hO_poly.convex hΔ_cl hΔ_cv hQ hR hP_psd N (hx_tube s hst).1
    have hxr_mem : xr ∈ X0bar :=
      (mem_mpcFeasibleDom_iff_exists_isMPCAdmissible A B Xbar Ubar Obar (N + 1) xr).mpr
        ⟨_, hadm_s.1⟩
    have hdiff_norm : ‖xTilde s - xr‖ ≤ κ * ε := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hΔ_eps hadm_s.2
    have hxp_le : ‖xTilde s - projX0 (xTilde s)‖ ≤ κ * ε :=
      (norm_sub_hilbertProjection_le_of_mem hX0bar_ne hX0bar_cl.isComplete hX0bar_cv
        (xTilde s) hxr_mem).trans hdiff_norm
    have hxrp_le : ‖xr - projX0 (xTilde s)‖ ≤ 2 * (κ * ε) := by
      have htri : ‖xr - projX0 (xTilde s)‖ ≤
          ‖xTilde s - projX0 (xTilde s)‖ + ‖xTilde s - xr‖ := by
        calc ‖xr - projX0 (xTilde s)‖ =
              ‖(xTilde s - projX0 (xTilde s)) - (xTilde s - xr)‖ := by congr 1; abel
          _ ≤ ‖xTilde s - projX0 (xTilde s)‖ + ‖xTilde s - xr‖ := norm_sub_le _ _
      linarith only [htri, hdiff_norm, hxp_le]
    refine ⟨hxp_le, ?_⟩
    have hut_eq : uTilde s = πHat ⟨s, hsT⟩ (xTilde s) :=
      forwardSwitchPolicy_of_lt πHat K hst hsT (xTilde s)
    have hexp_eq : πExpert (xTilde s) =
        rmpcPolicy A B Q R Plqr K Xbar Ubar Obar Δ (N + 1) (xTilde s) :=
      hExpert_eq (hx_tube s hst)
    have hrmpc_eq : rmpcPolicy A B Q R Plqr K Xbar Ubar Obar Δ (N + 1) (xTilde s) =
        πRef xr + matCLM K (xTilde s - xr) :=
      rmpcPolicy_eq_mpcPolicy_ref_add_klqr K
        hXb_poly.isClosed hXb_poly.convex hUb_poly.isClosed hUb_poly.convex
        hO_poly.isClosed hO_poly.convex hΔ_cl hΔ_cv hQ hR hP_psd N (hx_tube s hst).1
    have h1 : ‖uTilde s - πExpert (xTilde s)‖ ≤ (1 / ‖matCLM B‖) * ε := by
      rw [hut_eq, norm_sub_rev, one_div_mul_eq_div]
      exact hbound s hst
    have h2 : ‖matCLM K (xTilde s - xr)‖ ≤ (‖matCLM K‖ * κ) * ε := by
      calc ‖matCLM K (xTilde s - xr)‖ ≤ ‖matCLM K‖ * ‖xTilde s - xr‖ :=
            (matCLM K).le_opNorm _
        _ ≤ ‖matCLM K‖ * (κ * ε) :=
            mul_le_mul_of_nonneg_left hdiff_norm (norm_nonneg _)
        _ = (‖matCLM K‖ * κ) * ε := by ring
    have hp_mem : projX0 (xTilde s) ∈ X0bar :=
      GameTheory.hilbertProjection_mem X0bar hX0bar_ne hX0bar_cl.isComplete hX0bar_cv (xTilde s)
    have h3 : ‖πRef xr - πRef (projX0 (xTilde s))‖ ≤ ((Lπ : ℝ) * (2 * κ)) * ε := by
      calc ‖πRef xr - πRef (projX0 (xTilde s))‖ ≤ (Lπ : ℝ) * ‖xr - projX0 (xTilde s)‖ := by
            simpa [dist_eq_norm] using hLπ.dist_le_mul xr hxr_mem (projX0 (xTilde s)) hp_mem
        _ ≤ (Lπ : ℝ) * (2 * (κ * ε)) :=
            mul_le_mul_of_nonneg_left hxrp_le (NNReal.coe_nonneg Lπ)
        _ = ((Lπ : ℝ) * (2 * κ)) * ε := by ring
    have hdecomp : uTilde s - πRef (projX0 (xTilde s)) =
        (uTilde s - πExpert (xTilde s)) + matCLM K (xTilde s - xr) +
          (πRef xr - πRef (projX0 (xTilde s))) := by
      rw [hexp_eq, hrmpc_eq]; abel
    have htri_u : ‖uTilde s - πRef (projX0 (xTilde s))‖ ≤
        ‖uTilde s - πExpert (xTilde s)‖ + ‖matCLM K (xTilde s - xr)‖ +
          ‖πRef xr - πRef (projX0 (xTilde s))‖ := by
      rw [hdecomp]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hsum_u : (1 / ‖matCLM B‖) * ε + (‖matCLM K‖ * κ) * ε + ((Lπ : ℝ) * (2 * κ)) * ε =
        Cdu * ε := by dsimp [Cdu]; ring
    linarith only [htri_u, h1, h2, h3, hsum_u]
  have hx_post : ∀ s ≥ τHat, xTilde s ∈ X0bar ∧ uTilde s = πRef (xTilde s) := by
    intro s hs
    have hst : ¬ s < τHat := Nat.not_lt.mpr hs
    have hxs_O : xTilde s ∈ Obar := hx_O s hs
    have hxs_X0 : xTilde s ∈ X0bar :=
      maxLQRPosInvariant_subset_mpcFeasibleDom A B K Xbar Ubar (N + 1) hxs_O
    have hus_eq : uTilde s = matCLM K (xTilde s) :=
      forwardSwitchPolicy_of_not_lt πHat K hst (xTilde s)
    have hmpc_eq : πRef (xTilde s) = matCLM K (xTilde s) :=
      mpcPolicy_eq_klqr_of_mem_maxLQRPosInvariant hXb_poly.isClosed hXb_poly.convex
        hUb_poly.isClosed hUb_poly.convex hQ.posSemidef hR hDARE (Nat.succ_pos N) hxs_O
    exact ⟨hxs_X0, hus_eq.trans hmpc_eq.symm⟩
  rw [switchValueT_def]
  exact projected_pdl_telescoping (matCLM A) (matCLM B) (stageCost Q R) VRef πRef projX0
    (fun z ↦ GameTheory.hilbertProjection_mem X0bar hX0bar_ne hX0bar_cl.isComplete hX0bar_cv z)
    (fun hz ↦ GameTheory.hilbertProjection_eq_self hX0bar_ne hX0bar_cl.isComplete hX0bar_cv hz)
    (GameTheory.lipschitzWith_one_hilbertProjection X0bar hX0bar_ne hX0bar_cl.isComplete hX0bar_cv)
    (fun k z ↦ refValueT_succ A B Q R Plqr Xbar Ubar Obar (N + 1) k z)
    (fun z ↦ refValueT_zero A B Q R Plqr Xbar Ubar Obar (N + 1) z)
    hpers_z hLV hstage_lip hBx_pos.le hBu_pos.le (norm_nonneg _) (norm_nonneg _)
    hκ hCdu_nn hε.le hτHat_le_star hx₀ xTilde uTilde
    (fun s ↦ by simp [xTilde, uTilde, switchTraj_succ])
    (by simp [xTilde]) hXU_norm
    (fun s hs ↦ (hpre_bounds s hs).1) (fun s hs ↦ (hpre_bounds s hs).2) hx_post

/-- **Theorem  (Performance Guarantee of Forward-Switch)**:
under compact polyhedral state/input constraints `(X, U)`, stabilizing DARE `Plqr`, and closed
convex bounded tube $\Delta$, there exists a **horizon- and $\varepsilon$-independent** system
constant $C_{\mathrm{sys}} \ge 0$ (depending only on $A, B, Q, R, P_{\mathrm{lqr}}, \mathcal{X},
\mathcal{U}, \Delta, N$, and $\kappa$, quantified **outside** $T, \tau^\star, \varepsilon, \delta,
\mathcal{D}, n_S, \ell, \Pi$) such that under the exact hypotheses of
Theorem  (`forwardSwitch_stability`, with initial support
$S \subseteq \bar{\mathcal{X}}_0$), on the same high-probability event $\bar{\mathcal{E}}$
($\mathbb{P}(\bar{\mathcal{E}}) \ge 1 - 3\delta$), every initial state $x_0 \in S$ satisfying the
two test events in `\eqref{eq:gar}`--`\eqref{eq:specific}` achieves closed-loop suboptimality
$$\tilde J_T(x_0) - \bar J_T(x_0) \le C_{\mathrm{sys}} \, \tau^\star \, \varepsilon.$$ -/
theorem forwardSwitch_performance_guarantee [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Plqr : Matrix n n ℝ} {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)}
    {Δ : Set (EuclideanSpace ℝ n)}
    (hX_poly : TauCeti.IsConvexPolyhedron X) (hX_bdd : Bornology.IsBounded X)
    (hU_poly : TauCeti.IsConvexPolyhedron U) (hU_bdd : Bornology.IsBounded U)
    (hΔ_cl : IsClosed Δ) (hΔ_cv : Convex ℝ Δ) (hΔ_bdd : Bornology.IsBounded Δ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hDARE : Matrix.IsStabilizingDARE A B Q R Plqr)
    (hXb0 : (0 : EuclideanSpace ℝ n) ∈ interior (pontryaginDiff X Δ))
    (hUb0 : (0 : EuclideanSpace ℝ m) ∈ interior (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ)))
    {κ : ℝ} (hκ : 0 ≤ κ) (hB_pos : 0 < ‖matCLM B‖) (N : ℕ) :
    let K := klqr A B R Plqr
    let Xbar := pontryaginDiff X Δ
    let Ubar := pontryaginDiff U (matCLM K '' Δ)
    let Obar := maxLQRPosInvariant A B K Xbar Ubar
    let X0bar := mpcFeasibleDom A B Xbar Ubar Obar (N + 1)
    let F_nom : EuclideanSpace ℝ n → EuclideanSpace ℝ m → EuclideanSpace ℝ n :=
      fun x u ↦ matCLM A x + matCLM B u
    ∃ Csys : ℝ, 0 ≤ Csys ∧
      ∀ {D : Measure (EuclideanSpace ℝ n)} [IsProbabilityMeasure D]
        {W : Set (EuclideanSpace ℝ n)},
        IsDisturbanceInvariant (A + B * K) W Δ →
        ∀ {S : Set (EuclideanSpace ℝ n)}, MeasurableSet S →
        S ⊆ X0bar → (∀ᵐ x₀ ∂D, x₀ ∈ S) →
        ∀ {PiSet : Finset (EuclideanSpace ℝ n → EuclideanSpace ℝ m)}
          {πExpert : EuclideanSpace ℝ n → EuclideanSpace ℝ m} {Bu : ℝ},
        IsPolicyClass PiSet πExpert U Bu → (∀ π ∈ PiSet, Measurable π) →
        EqOn πExpert (rmpcPolicy A B Q R Plqr K Xbar Ubar Obar Δ (N + 1))
          ((X0bar + Δ) ∩ X) →
        ∀ {nS T ℓ : ℕ}, 1 ≤ nS → 1 ≤ T → 1 ≤ ℓ →
        ∀ {πHat : (∀ t : Fin T, Fin (forwardSampleSize nS t) → EuclideanSpace ℝ n) →
            Fin T → (EuclideanSpace ℝ n → EuclideanSpace ℝ m)},
        IsForwardERM F_nom PiSet πExpert nS T πHat →
        ∀ {δ ε : ℝ}, 0 < δ → δ < 1 → 0 < ε →
        Metric.closedBall (0 : EuclideanSpace ℝ n) ε ⊆ W →
        Δ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ n) (κ * ε) →
        14 * (ℓ : ℝ) * ‖matCLM B‖ * Bu *
          Real.log (2 * (T : ℝ) * (ℓ : ℝ) * (PiSet.card : ℝ) / δ) / (ε * δ) ≤ (nS : ℝ) →
        10 * Real.log ((T : ℝ) / δ) / δ ≤ (ℓ : ℝ) →
        ∀ {τStar : ℕ}, 1 ≤ τStar → τStar ≤ T →
        (∀ xInit ∈ S, ∀ w : ℕ → EuclideanSpace ℝ n, (∀ t, w t ∈ W) →
          ∀ t ≥ τStar,
            rmpcDisturbedTraj A B Q R Plqr K Xbar Ubar Obar Δ (N + 1) xInit w t ∈ Obar) →
        ∃ ℰbar, MeasurableSet ℰbar ∧
          1 - 3 * δ ≤ (trainSwitchMeasure D nS T ℓ).real ℰbar ∧
          ∀ p ∈ ℰbar,
            let τHat := switchStopTime F_nom πExpert Obar (πHat p.1) p.2
            let xTilde := switchTraj A B (πHat p.1) K τHat
            1 ≤ τHat ∧ τHat ≤ τStar ∧
            1 - δ ≤ D.real {x₀ | xTilde x₀ 0 τHat ∈ Obar} ∧
            1 - δ ≤ D.real {x₀ | ∀ t (ht : t < τHat),
              ‖πExpert (xTilde x₀ 0 t) -
                πHat p.1 ⟨t, lt_of_lt_of_le ht ((switchStopTime_le_T F_nom πExpert Obar _ _))⟩
                  (xTilde x₀ 0 t)‖ ≤ ε / ‖matCLM B‖} ∧
            ∀ x₀ ∈ S, xTilde x₀ 0 τHat ∈ Obar →
              (∀ t (ht : t < τHat),
                ‖πExpert (xTilde x₀ 0 t) -
                  πHat p.1 ⟨t, lt_of_lt_of_le ht ((switchStopTime_le_T F_nom πExpert Obar _ _))⟩
                    (xTilde x₀ 0 t)‖ ≤ ε / ‖matCLM B‖) →
              (∀ t : ℕ, xTilde x₀ 0 t ∈ X ∧
                forwardSwitchPolicy (πHat p.1) K τHat t (xTilde x₀ 0 t) ∈ U) ∧
              (∀ t ≥ τHat, xTilde x₀ 0 t ∈ Obar) ∧
              switchValueT A B Q R (πHat p.1) K τHat T x₀ -
                refValueT A B Q R Plqr Xbar Ubar Obar (N + 1) T x₀ ≤
                Csys * (τStar : ℝ) * ε := by
  intro K Xbar Ubar Obar X0bar F_nom
  obtain ⟨Csys, hCsys_nn, hTraj⟩ := forwardSwitch_performance_of_trajectory
    hX_poly hX_bdd hU_poly hU_bdd hΔ_cl hΔ_cv hΔ_bdd hQ hR hDARE hXb0 hUb0 hκ hB_pos N
  refine ⟨Csys, hCsys_nn, ?_⟩
  intro D _ W hΔ S hS_meas hS_X0 hD_S PiSet πExpert Bu hPiSet hPiSet_meas hExpert_eq
    nS T ℓ hn hT hℓ πHat herm δ ε hδ0 hδ1 hε0 hW_ball hΔ_eps hn_ge hℓ_ge τStar hτStar_pos
    hτStar_T hτStar_spec
  have h0_Δ : (0 : EuclideanSpace ℝ n) ∈ Δ := interior_subset hΔ.1
  have hS_sub : S ⊆ (X0bar + Δ) ∩ X := fun z hz ↦ by
    have hzX0 : z ∈ X0bar := hS_X0 hz
    exact ⟨⟨z, hzX0, 0, h0_Δ, add_zero z⟩, hzX0.1.1⟩
  obtain ⟨ℰbar, hℰ_meas, hℰ_prob, hℰ_spec⟩ := forwardSwitch_stability (D := D)
    hX_poly.isClosed hX_poly.convex hX_bdd hU_poly.isClosed hU_poly.convex hU_bdd
    hΔ_cl hΔ_cv hQ hR hDARE hΔ hXb0 hUb0 N hS_meas hS_sub hD_S
    hPiSet hPiSet_meas hExpert_eq hn hT hℓ herm hδ0 hδ1 hε0 hW_ball hB_pos
    hn_ge hℓ_ge hτStar_pos hτStar_T hτStar_spec
  refine ⟨ℰbar, hℰ_meas, hℰ_prob, fun p hp ↦ ?_⟩
  obtain ⟨hτ_ge1, hτ_le_star, hO_pr, herr_pr, htraj_all⟩ := hℰ_spec p hp
  refine ⟨hτ_ge1, hτ_le_star, hO_pr, herr_pr, fun x₀ hxS hxO hxErr ↦ ?_⟩
  obtain ⟨hXU_all, htube_pre, _, hO_post⟩ := htraj_all x₀ hxS hxO hxErr
  refine ⟨hXU_all, hO_post, ?_⟩
  exact hTraj hε0 hΔ_eps hExpert_eq (πHat p.1) hτ_le_star hτStar_T (hS_X0 hxS)
    hXU_all htube_pre hO_post hxErr

/-- **End-to-end non-vacuity witness on an unstable open-loop polyhedral system (`Fin 2`)**:
instantiates **both** `forwardSwitch_stability` (Theorem ) and
`forwardSwitch_performance_guarantee` (Theorem ) simultaneously using
non-Dirac probability measure `D = (1 / 2) • δ₀ + (1 / 2) • δ_{x₂}`, non-singleton two-policy
class `PiSet = {πExpert, 0}` (`1 < PiSet.card`), and `exists_time_to_posInvariant` on an
open-loop unstable 2D plant `A = (11 / 10) • 1` with polyhedral state/input/tube constraints
`X = U = [-10, 10]^2` and `Δ = [-1 / 2, 1 / 2]^2`, producing a concrete positive-probability
event `ℰbar` (`1 / 2 ≤ (trainSwitchMeasure D nS T ℓ).real ℰbar`) and an explicit sample `p ∈ ℰbar`
where both closed-loop stability and the suboptimality bound hold at a nonzero state `x₀ ≠ 0`. -/
theorem exists_nontrivial_forwardSwitch_polyhedral_witness :
    ∃ (A B Q R Plqr : Matrix (Fin 2) (Fin 2) ℝ)
      (X U W Δ : Set (EuclideanSpace ℝ (Fin 2))) (κ ε δ : ℝ)
      (D : Measure (EuclideanSpace ℝ (Fin 2))) (_ : IsProbabilityMeasure D)
      (PiSet : Finset (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
      (πExpert : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (nS T ℓ τStar : ℕ)
      (πHat : (∀ t : Fin T, Fin (forwardSampleSize nS t) → EuclideanSpace ℝ (Fin 2)) →
        Fin T → (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
      (Csys : ℝ) (ℰbar : Set ((∀ t : Fin T,
        Fin (forwardSampleSize nS t) → EuclideanSpace ℝ (Fin 2)) ×
        (Fin T → Fin ℓ → EuclideanSpace ℝ (Fin 2))))
      (x₀ : EuclideanSpace ℝ (Fin 2)),
      let K := klqr A B R Plqr
      let Xbar := pontryaginDiff X Δ
      let Ubar := pontryaginDiff U (matCLM K '' Δ)
      let Obar := maxLQRPosInvariant A B K Xbar Ubar
      ¬ A.IsSchurStable ∧
      TauCeti.IsConvexPolyhedron X ∧ Bornology.IsBounded X ∧
      TauCeti.IsConvexPolyhedron U ∧ Bornology.IsBounded U ∧
      TauCeti.IsConvexPolyhedron Δ ∧ Bornology.IsBounded Δ ∧
      Q.PosDef ∧ R.PosDef ∧ Matrix.IsStabilizingDARE A B Q R Plqr ∧
      Metric.closedBall 0 ε ⊆ W ∧
      IsDisturbanceInvariant (A + B * K) W Δ ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior Xbar ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior Ubar ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (pontryaginDiff Obar Δ) ∧
      0 ≤ κ ∧ 0 < ε ∧ 0 < δ ∧ δ < 1 ∧
      Δ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (κ * ε) ∧
      (∃ a b : EuclideanSpace ℝ (Fin 2), a ≠ b ∧ 0 < D {a} ∧ 0 < D {b}) ∧
      x₀ ≠ 0 ∧ 1 < PiSet.card ∧
      IsPolicyClass PiSet πExpert U 20 ∧
      (∀ π ∈ PiSet, Measurable π) ∧
      IsForwardERM (fun x u ↦ matCLM A x + matCLM B u) PiSet πExpert nS T πHat ∧
      0 ≤ Csys ∧ MeasurableSet ℰbar ∧
      1 / 2 ≤ (trainSwitchMeasure D nS T ℓ).real ℰbar ∧
      ∃ p ∈ ℰbar,
        let τHat := switchStopTime (fun x u ↦ matCLM A x + matCLM B u) πExpert Obar (πHat p.1) p.2
        1 ≤ τHat ∧ τHat ≤ τStar ∧
        (∀ t : ℕ, switchTraj A B (πHat p.1) K τHat x₀ 0 t ∈ X ∧
          forwardSwitchPolicy (πHat p.1) K τHat t
            (switchTraj A B (πHat p.1) K τHat x₀ 0 t) ∈ U) ∧
        switchValueT A B Q R (πHat p.1) K τHat T x₀ -
          refValueT A B Q R Plqr Xbar Ubar Obar 2 T x₀ ≤
          Csys * (τStar : ℝ) * ε := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (11 / 10 : ℝ) • 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R : Matrix (Fin 2) (Fin 2) ℝ := 1
  let p : ℝ := (121 + √54641) / 200
  let Plqr : Matrix (Fin 2) (Fin 2) ℝ := p • 1
  have hsqrt_gt : (233 : ℝ) < √54641 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_lt : √54641 < (234 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp_pos : 0 < p := by dsimp [p]; linarith
  have hp_gt : 3 / 2 < p := by dsimp [p]; linarith
  have hp_sq : p ^ 2 - (121 / 100 : ℝ) * p - 1 = 0 := by
    dsimp [p]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 54641)]
  have h1p_ne : 1 + p ≠ 0 := by linarith
  have hS : Matrix.lqrControlHessian B R Plqr = (1 + p) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.lqrControlHessian_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      add_smul, one_smul]
  let : Invertible (1 + p) := invertibleOfNonzero h1p_ne
  have hS_inv : (Matrix.lqrControlHessian B R Plqr)⁻¹ =
      (1 + p)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hS, Matrix.inv_smul (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 + p) (by simp), inv_one, invOf_eq_inv]
  have hdare : Matrix.riccatiStep A B Q R Plqr = Plqr := by
    rw [Matrix.riccatiStep_def, hS_inv]; simp only [A, B, Q, Plqr, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.mul_one, Matrix.mul_smul, smul_smul]
    rw [← one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ)]
    simp only [smul_smul, mul_one, ← add_smul, ← sub_smul]
    congr 1; field_simp [h1p_ne]; linarith [hp_sq]
  have hgain : Matrix.lqrGain A B R Plqr =
      ((1 + p)⁻¹ * (p * (11 / 10))) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.lqrGain_def, hS_inv]; simp only [A, B, Plqr, Matrix.transpose_one, Matrix.mul_one,
      Matrix.mul_smul, smul_smul]; congr 1; ring
  have hcl : A + B * klqr A B R Plqr = (11 / (10 * (1 + p))) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [add_mul_klqr, Matrix.one_mul, hgain]; simp only [A, ← sub_smul]
    congr 1; field_simp [h1p_ne]; ring
  have hcl_norm : |11 / (10 * (1 + p))| < 1 / 2 := by
    rw [abs_of_pos (by positivity), div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hcl_stab : (A - B * Matrix.lqrGain A B R Plqr).IsSchurStable := by
    rw [← add_mul_klqr, hcl]; exact Matrix.isSchurStable_smul_one (hcl_norm.trans (by norm_num))
  have hDARE : Matrix.IsStabilizingDARE A B Q R Plqr :=
    ⟨(Matrix.PosDef.one.smul hp_pos).posSemidef, hdare, hcl_stab⟩
  have hA_not_stab : ¬ A.IsSchurStable := fun h ↦ by
    have hpow : ∀ k : ℕ, (A ^ k) 0 0 = (11 / 10 : ℝ) ^ k := fun k ↦ by simp [A, smul_pow]
    linarith [ge_of_tendsto (by simpa [hpow] using tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
      (Matrix.isSchurStable_iff.mp h) 0) 0 : Tendsto (fun k : ℕ ↦ (11 / 10 : ℝ) ^ k) atTop (𝓝 0))
      (Eventually.of_forall fun k : ℕ ↦ one_le_pow₀ (by norm_num))]
  let X : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, |x.ofLp i| ≤ 10}
  let Δ : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, |x.ofLp i| ≤ 1 / 2}
  let W : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 (1 / 10)
  have hX_poly : TauCeti.IsConvexPolyhedron X := isConvexPolyhedron_linf_box_fin2
  have hΔ_poly : TauCeti.IsConvexPolyhedron Δ := isConvexPolyhedron_linf_box_fin2
  have hX_sub20 : X ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 20 := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 20 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : ‖x.ofLp 0‖ ≤ 10 := by simpa [Real.norm_eq_abs] using hx 0
      have h1 : ‖x.ofLp 1‖ ≤ 10 := by simpa [Real.norm_eq_abs] using hx 1
      nlinarith [norm_nonneg (x.ofLp 0), norm_nonneg (x.ofLp 1)]
    nlinarith [norm_nonneg x]
  have hΔ_sub1 : Δ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : ‖x.ofLp 0‖ ≤ 1 / 2 := by simpa [Real.norm_eq_abs] using hx 0
      have h1 : ‖x.ofLp 1‖ ≤ 1 / 2 := by simpa [Real.norm_eq_abs] using hx 1
      nlinarith [norm_nonneg (x.ofLp 0), norm_nonneg (x.ofLp 1)]
    nlinarith [norm_nonneg x]
  have hX_bdd : Bornology.IsBounded X := Metric.isBounded_closedBall.subset hX_sub20
  have hΔ_bdd : Bornology.IsBounded Δ := Metric.isBounded_closedBall.subset hΔ_sub1
  have hball_X : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10 ⊆ X := fun x hx i ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hi : ‖x.ofLp i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at hi; linarith
  have hΔ_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior Δ := by
    refine mem_interior.mpr ⟨Metric.ball 0 (1 / 4), fun x hx i ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hi : ‖x.ofLp i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at hi; linarith
  have hΔ_inv : IsDisturbanceInvariant (A + B * klqr A B R Plqr) W Δ := by
    refine ⟨hΔ_int, fun z hz w hw i ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hwi : |w.ofLp i| ≤ 1 / 10 := by
      have hi : ‖w.ofLp i‖ ≤ ‖w‖ := PiLp.norm_apply_le w i
      rw [Real.norm_eq_abs] at hi; linarith
    have hclz : (matCLM (A + B * klqr A B R Plqr) z).ofLp i =
        (11 / (10 * (1 + p))) * z.ofLp i := by
      rw [hcl, matCLM_smul, matCLM_one]; rfl
    change |(matCLM (A + B * klqr A B R Plqr) z).ofLp i + w.ofLp i| ≤ 1 / 2
    rw [hclz]
    have hmul : |(11 / (10 * (1 + p))) * z.ofLp i| ≤ (1 / 2) * (1 / 2) := by
      rw [abs_mul]
      exact mul_le_mul hcl_norm.le (hz i) (abs_nonneg _) (by norm_num)
    exact (abs_add_le _ _).trans (by linarith)
  have hK_op : ‖matCLM (klqr A B R Plqr)‖ ≤ 2 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ by
      rw [show matCLM (klqr A B R Plqr) x = (-((1 + p)⁻¹ * (p * (11 / 10)))) • x by
        rw [klqr_def, hgain, ← neg_smul, matCLM_smul, matCLM_one]; rfl, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (by rw [abs_neg, abs_of_pos (by positivity)]; field_simp [h1p_ne]; linarith)
        (norm_nonneg x)
  have hball_pdiff : ∀ {r₁ r₂ : ℝ} {S T : Set (EuclideanSpace ℝ (Fin 2))}, r₂ ≤ r₁ →
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ ⊆ S → (∀ y ∈ T, ‖y‖ ≤ r₁ - r₂) →
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₂ ⊆ pontryaginDiff S T :=
    fun hle hS hT x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      refine ⟨hS (by rw [Metric.mem_closedBall, dist_zero_right]; linarith), fun y hy ↦ ?_⟩
      apply hS; rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_add_le x y).trans (by linarith [hT y hy])
  let K := klqr A B R Plqr
  let Xbar := pontryaginDiff X Δ
  let Ubar := pontryaginDiff X (matCLM K '' Δ)
  let Obar := maxLQRPosInvariant A B K Xbar Ubar
  let X0bar := mpcFeasibleDom A B Xbar Ubar Obar 2
  have hXb_ball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 8 ⊆ Xbar :=
    hball_pdiff (by norm_num) hball_X fun y hy ↦ by
      have h1 : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hΔ_sub1 hy
      linarith
  have hUb_ball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 8 ⊆ Ubar :=
    hball_pdiff (by norm_num) hball_X fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ by
      have h1 : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hΔ_sub1 hy
      exact ((ContinuousLinearMap.le_opNorm _ y).trans
        (mul_le_mul hK_op h1 (norm_nonneg y) (by norm_num))).trans (by norm_num)
  have hO_ball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4 ⊆ Obar :=
    fun x hx t ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have hxt : ‖matCLM ((A + B * K) ^ t) x‖ ≤ 4 := by
        rw [show matCLM ((A + B * K) ^ t) x = (11 / (10 * (1 + p))) ^ t • x by
          rw [show A + B * K = (11 / (10 * (1 + p))) • 1 from hcl, smul_pow, one_pow,
            matCLM_smul, matCLM_one]; rfl, norm_smul, Real.norm_eq_abs, abs_pow]
        have hle1 : |11 / (10 * (1 + p))| ^ t ≤ 1 :=
          pow_le_one₀ (abs_nonneg _) (hcl_norm.le.trans (by norm_num))
        nlinarith [norm_nonneg x]
      refine ⟨hXb_ball (by rw [Metric.mem_closedBall, dist_zero_right]; linarith), hUb_ball ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hK_op hxt (norm_nonneg _)
        (by norm_num))).trans (by norm_num)
  have hOΔ_ball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 ⊆ pontryaginDiff Obar Δ :=
    hball_pdiff (by norm_num) hO_ball fun y hy ↦ by
      have h1 : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hΔ_sub1 hy
      linarith
  have hXb0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior Xbar :=
    mem_interior.mpr ⟨Metric.ball 0 8, Metric.ball_subset_closedBall.trans hXb_ball,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩
  have hUb0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior Ubar :=
    mem_interior.mpr ⟨Metric.ball 0 8, Metric.ball_subset_closedBall.trans hUb_ball,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩
  have hOΔ0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (pontryaginDiff Obar Δ) :=
    mem_interior.mpr ⟨Metric.ball 0 2, Metric.ball_subset_closedBall.trans hOΔ_ball,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩
  have hB_pos : 0 < ‖matCLM B‖ := by
    let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he0_norm : ‖e0‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e0, Fin.sum_univ_two]
    have hnorm : ‖matCLM B e0‖ = 1 := by simp [B, matCLM_one, he0_norm]
    have hle := (matCLM B).le_opNorm e0
    rw [hnorm, he0_norm, mul_one] at hle; linarith
  have hXb_poly : TauCeti.IsConvexPolyhedron Xbar :=
    isConvexPolyhedron_pontryaginDiff hX_poly hΔ_bdd
  have hΔK_bdd : Bornology.IsBounded (matCLM K '' Δ) := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hΔ_sub1 hy
    exact ((matCLM K).le_opNorm y).trans
      ((mul_le_mul hK_op h1 (norm_nonneg y) (by norm_num)).trans (by norm_num))
  have hUb_poly : TauCeti.IsConvexPolyhedron Ubar :=
    isConvexPolyhedron_pontryaginDiff hX_poly hΔK_bdd
  have hO_poly : TauCeti.IsConvexPolyhedron Obar :=
    isConvexPolyhedron_maxLQRPosInvariant hXb_poly hUb_poly
      (hX_bdd.subset fun _ hx ↦ hx.1) hXb0 hUb0 (by simpa [K] using hDARE.2.2)
  have hX0bar_cl : IsClosed X0bar :=
    isClosed_mpcFeasibleDom hXb_poly.isClosed hUb_poly.isClosed (hX_bdd.subset fun _ hx ↦ hx.1)
      hO_poly.isClosed 2
  have hX0bar_cv : Convex ℝ X0bar :=
    convex_mpcFeasibleDom hXb_poly.convex hUb_poly.convex hO_poly.convex 2
  have h0_X0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ X0bar :=
    zero_mem_mpcFeasibleDom (interior_subset hXb0) (interior_subset hUb0)
      (hO_ball (Metric.mem_closedBall_self (by norm_num))) 2
  have hdom_ne : ((X0bar + Δ) ∩ X).Nonempty :=
    ⟨0, ⟨0, h0_X0, 0, interior_subset hΔ_int, add_zero 0⟩, (interior_subset hXb0).1⟩
  have hsum_cl : IsClosed (X0bar + Δ) := by
    have hX0_cpt : IsCompact X0bar :=
      Metric.isCompact_of_isClosed_isBounded hX0bar_cl (hX_bdd.subset fun _ hz ↦ hz.1.1)
    have hΔ_cpt : IsCompact Δ :=
      Metric.isCompact_of_isClosed_isBounded hΔ_poly.isClosed hΔ_bdd
    exact (hX0_cpt.add hΔ_cpt).isClosed
  have hdom_comp : IsComplete ((X0bar + Δ) ∩ X) := (hsum_cl.inter hX_poly.isClosed).isComplete
  have hdom_conv : Convex ℝ ((X0bar + Δ) ∩ X) := (hX0bar_cv.add hΔ_poly.convex).inter hX_poly.convex
  let πExpert := rmpcProjectedExpert A B Q R Plqr K X Xbar Ubar Obar Δ 1 hdom_ne hdom_comp hdom_conv
  have hExpert_meas : Measurable πExpert :=
    measurable_rmpcProjectedExpert A B Q R Plqr K X Xbar Ubar Obar Δ 1
      hXb_poly hUb_poly hO_poly hΔ_poly Matrix.PosDef.one Matrix.PosDef.one hDARE.1
      hdom_ne hdom_comp hdom_conv
  have hExpert_eq : EqOn πExpert (rmpcPolicy A B Q R Plqr K Xbar Ubar Obar Δ 2)
      ((X0bar + Δ) ∩ X) :=
    fun _ hx ↦ rmpcProjectedExpert_eq_rmpcPolicy A B Q R Plqr K X Xbar Ubar Obar Δ 1
      hdom_ne hdom_comp hdom_conv hx
  let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 0]
  have hx₂_ne : x₂ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    norm_num [x₂] at h0
  have hx₂_Δ : x₂ ∈ Δ := fun i ↦ by fin_cases i <;> simp [x₂]; norm_num
  have hx₂_norm : ‖x₂‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]; simp [x₂, Fin.sum_univ_two]; norm_num
  have hx₂_O : x₂ ∈ Obar := hO_ball (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
  have hx₂_X0 : x₂ ∈ X0bar := maxLQRPosInvariant_subset_mpcFeasibleDom A B K Xbar Ubar 2 hx₂_O
  have hx₂_tube : x₂ ∈ (X0bar + Δ) ∩ X :=
    ⟨⟨x₂, hx₂_X0, 0, interior_subset hΔ_int, add_zero x₂⟩,
      hball_X (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)⟩
  have hExpert_ne_zero : πExpert ≠ (fun _ ↦ 0) := fun hEq ↦ by
    have hrmpc : rmpcPolicy A B Q R Plqr K Xbar Ubar Obar Δ 2 x₂ = matCLM K x₂ :=
      (rmpc_of_mem_disturbanceInvariant K hXb_poly.isClosed hXb_poly.convex (interior_subset hXb0)
        hUb_poly.isClosed hUb_poly.convex (interior_subset hUb0) hO_poly.isClosed hO_poly.convex
        (hO_ball (Metric.mem_closedBall_self (by norm_num))) hΔ_poly.isClosed hΔ_poly.convex
        Matrix.PosDef.one Matrix.PosDef.one hDARE.1 1 hx₂_Δ).2.2.2
    have hval : matCLM K x₂ = 0 := by
      rw [← hrmpc, ← hExpert_eq hx₂_tube]; exact congrFun hEq x₂
    have h0 : (matCLM K x₂).ofLp 0 = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hval
    have hK0 : (matCLM K x₂).ofLp 0 = -((1 + p)⁻¹ * (p * (11 / 10))) * (1 / 4) := by
      rw [show K = (-((1 + p)⁻¹ * (p * (11 / 10)))) • 1 by
        rw [show K = klqr A B R Plqr from rfl, klqr_def, hgain, neg_smul],
        matCLM_smul, matCLM_one]
      simp [x₂]
    rw [hK0] at h0
    have hpos : 0 < (1 + p)⁻¹ * (p * (11 / 10)) * (1 / 4) := by positivity
    linarith
  classical
  let πZero : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let PiSet : Finset (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := {πExpert, πZero}
  have hPiSet_card : 1 < PiSet.card := by
    rw [Finset.card_pair hExpert_ne_zero]; norm_num
  have hPiSet : IsPolicyClass PiSet πExpert X 20 := by
    refine ⟨Finset.mem_insert_self πExpert {πZero}, fun π hπ x ↦ ?_, fun u hu ↦ ?_, by norm_num⟩
    · rcases Finset.mem_insert.mp hπ with rfl | hπ0
      · exact rmpcProjectedExpert_mem_U hX_poly.isClosed hX_poly.convex hX_poly.isClosed
          hX_poly.convex hO_poly.isClosed hO_poly.convex hΔ_poly.isClosed hΔ_poly.convex
          Matrix.PosDef.one Matrix.PosDef.one hDARE.1 1 hdom_ne hdom_comp hdom_conv x
      · rw [Finset.mem_singleton.mp hπ0]
        exact (interior_subset hXb0).1
    · simpa [Metric.mem_closedBall, dist_zero_right] using hX_sub20 hu
  have hPiSet_meas : ∀ π ∈ PiSet, Measurable π := fun π hπ ↦ by
    rcases Finset.mem_insert.mp hπ with rfl | hπ0
    · exact hExpert_meas
    · rw [Finset.mem_singleton.mp hπ0]; exact measurable_const
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {0, x₂}
  let D : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (1 / 2 : ENNReal) • Measure.dirac 0 + (1 / 2 : ENNReal) • Measure.dirac x₂
  have hD_prob : IsProbabilityMeasure D := ⟨by
    simp only [D, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    exact ENNReal.add_halves 1⟩
  have hD_nonDirac : ∃ a b : EuclideanSpace ℝ (Fin 2), a ≠ b ∧ 0 < D {a} ∧ 0 < D {b} :=
    ⟨0, x₂, hx₂_ne.symm, by simp [D], by simp [D]⟩
  have hS_sub_X0 : S ⊆ X0bar := fun z hz ↦ by
    rcases Set.mem_insert_iff.mp hz with rfl | hz2
    · exact h0_X0
    · rwa [Set.mem_singleton_iff.mp hz2]
  have hS_sub_tube : S ⊆ (X0bar + Δ) ∩ X := fun z hz ↦ by
    rcases Set.mem_insert_iff.mp hz with rfl | hz2
    · exact ⟨⟨0, h0_X0, 0, interior_subset hΔ_int, add_zero 0⟩, (interior_subset hXb0).1⟩
    · rwa [Set.mem_singleton_iff.mp hz2]
  have hS_meas : MeasurableSet S := (Set.finite_singleton x₂ |>.insert 0).measurableSet
  have hS_ae : ∀ᵐ z ∂D, z ∈ S := by
    rw [ae_iff, show {z | z ∉ S} = Sᶜ from rfl, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ hS_meas.compl, Measure.dirac_apply' _ hS_meas.compl]
    have h0S : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S := Set.mem_insert 0 {x₂}
    have hx₂S : x₂ ∈ S := Set.mem_insert_of_mem 0 (Set.mem_singleton x₂)
    simp [h0S, hx₂S]
  have hS_bdd : Bornology.IsBounded S := (Set.finite_singleton x₂ |>.insert 0).isBounded
  obtain ⟨τStar, hτStar_pos, hτStar_spec0⟩ := exists_time_to_posInvariant
    hX_poly.isClosed hX_poly.convex hX_bdd hX_poly.isClosed hX_poly.convex hX_bdd
    hΔ_poly.isClosed hΔ_poly.convex hΔ_bdd Matrix.PosDef.one Matrix.PosDef.one hDARE hΔ_inv
    hXb0 hUb0 hOΔ0 1 hS_sub_tube hS_bdd
  let T : ℕ := τStar
  let δ : ℝ := 1 / 6
  let ε : ℝ := 1 / 10
  obtain ⟨ℓ, hℓ_pos, hℓ_ge⟩ : ∃ ℓ : ℕ, 1 ≤ ℓ ∧ 10 * Real.log ((T : ℝ) / δ) / δ ≤ (ℓ : ℝ) :=
    ⟨max 1 ⌈10 * Real.log ((T : ℝ) / δ) / δ⌉₊, le_max_left 1 _,
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)⟩
  obtain ⟨nS, hn_pos, hn_ge⟩ : ∃ nS : ℕ, 1 ≤ nS ∧
      14 * (ℓ : ℝ) * ‖matCLM B‖ * 20 *
        Real.log (2 * (T : ℝ) * (ℓ : ℝ) * (PiSet.card : ℝ) / δ) / (ε * δ) ≤ (nS : ℝ) :=
    ⟨max 1 ⌈14 * (ℓ : ℝ) * ‖matCLM B‖ * 20 *
      Real.log (2 * (T : ℝ) * (ℓ : ℝ) * (PiSet.card : ℝ) / δ) / (ε * δ)⌉₊,
      le_max_left 1 _, (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)⟩
  let F_nom : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x u ↦ matCLM A x + matCLM B u
  have hF_meas : Measurable (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      F_nom q.1 q.2) :=
    ((matCLM A).continuous.comp continuous_fst).add
      ((matCLM B).continuous.comp continuous_snd) |>.measurable
  obtain ⟨πHat, herm⟩ : ∃ πHat, IsForwardERM F_nom PiSet πExpert nS T πHat :=
    ⟨forwardPolicy F_nom πExpert PiSet nS T,
      isForwardERM_forwardPolicy hF_meas ⟨πExpert, Finset.mem_insert_self _ _⟩ hExpert_meas
        hPiSet_meas nS T⟩
  have hΔ_eps : Δ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (10 * ε) := by
    intro y hy
    have h1 := hΔ_sub1 hy
    simpa [ε] using h1
  obtain ⟨Csys, hCsys_nn, hPerf⟩ := forwardSwitch_performance_guarantee
    (A := A) (B := B) (Q := Q) (R := R) (Plqr := Plqr) (X := X) (U := X) (Δ := Δ)
    hX_poly hX_bdd hX_poly hX_bdd hΔ_poly.isClosed hΔ_poly.convex hΔ_bdd
    Matrix.PosDef.one Matrix.PosDef.one hDARE hXb0 hUb0
    (by norm_num : (0 : ℝ) ≤ 10) hB_pos 1
  obtain ⟨ℰbar, hℰ_meas, hℰ_prob, hℰ_all⟩ := hPerf (D := D) (W := W) (T := T) hΔ_inv
    hS_meas hS_sub_X0 hS_ae hPiSet hPiSet_meas hExpert_eq
    hn_pos hτStar_pos hℓ_pos herm
    (by norm_num : (0 : ℝ) < δ) (by norm_num : δ < 1) (by norm_num : (0 : ℝ) < ε)
    Subset.rfl hΔ_eps hn_ge hℓ_ge
    hτStar_pos le_rfl (fun xInit hxS w hw t ht ↦ (hτStar_spec0 xInit hxS w hw t ht).2)
  have hℰ_half : 1 / 2 ≤ (trainSwitchMeasure D nS T ℓ).real ℰbar := by
    have h1 : (1 : ℝ) - 3 * δ = 1 / 2 := by dsimp [δ]; norm_num
    exact h1 ▸ hℰ_prob
  have hℰ_ne : ℰbar.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measureReal_empty] at hℰ_half
    linarith
  obtain ⟨pSample, hpSample⟩ := hℰ_ne
  obtain ⟨hτ_ge1, hτ_le_star, hO_prob, herr_prob, hx₂_spec⟩ := hℰ_all pSample hpSample
  have hx₂_mem : ∀ {E : Set (EuclideanSpace ℝ (Fin 2))}, 1 - δ ≤ D.real E → x₂ ∈ E := by
    intro E hE
    by_contra hnot
    have hDE_le : D E ≤ (1 / 2 : ENNReal) := by
      dsimp only [D]
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply x₂ E, Set.indicator_of_notMem hnot, mul_zero, add_zero]
      exact mul_le_of_le_one_right (by positivity)
        ((measure_mono (Set.subset_univ E)).trans_eq measure_univ)
    have hDE_real : D.real E ≤ 1 / 2 := by
      rw [measureReal_def,
        show (1 / 2 : ℝ) = ((1 / 2 : ENNReal)).toReal by simp]
      exact ENNReal.toReal_mono (by simp) hDE_le
    change 1 - (1 / 6 : ℝ) ≤ D.real E at hE
    linarith [hE, hDE_real]
  have hx₂_in_O : switchTraj A B (πHat pSample.1) K
      (switchStopTime F_nom πExpert Obar (πHat pSample.1) pSample.2) x₂ 0
      (switchStopTime F_nom πExpert Obar (πHat pSample.1) pSample.2) ∈ Obar :=
    hx₂_mem hO_prob
  have hx₂_err : ∀ t (ht : t < switchStopTime F_nom πExpert Obar (πHat pSample.1) pSample.2),
      ‖πExpert (switchTraj A B (πHat pSample.1) K
          (switchStopTime F_nom πExpert Obar (πHat pSample.1) pSample.2) x₂ 0 t) -
        πHat pSample.1 ⟨t, lt_of_lt_of_le ht (switchStopTime_le_T F_nom πExpert Obar _ _)⟩
          (switchTraj A B (πHat pSample.1) K
            (switchStopTime F_nom πExpert Obar (πHat pSample.1) pSample.2) x₂ 0 t)‖ ≤
        ε / ‖matCLM B‖ :=
    hx₂_mem herr_prob
  obtain ⟨hx₂_XU, _, hx₂_val⟩ :=
    hx₂_spec x₂ (Set.mem_insert_of_mem 0 (Set.mem_singleton x₂)) hx₂_in_O hx₂_err
  refine ⟨A, B, Q, R, Plqr, X, X, W, Δ, 10, ε, δ, D, hD_prob, PiSet, πExpert,
    nS, T, ℓ, τStar, πHat, Csys, ℰbar, x₂,
    hA_not_stab, hX_poly, hX_bdd, hX_poly, hX_bdd, hΔ_poly, hΔ_bdd,
    Matrix.PosDef.one, Matrix.PosDef.one, hDARE, Subset.rfl, hΔ_inv,
    hXb0, hUb0, hOΔ0, by norm_num, by norm_num, by norm_num, by norm_num, hΔ_eps,
    hD_nonDirac, hx₂_ne, hPiSet_card, hPiSet, hPiSet_meas, herm, hCsys_nn, hℰ_meas, hℰ_half,
    pSample, hpSample, hτ_ge1, hτ_le_star, hx₂_XU, hx₂_val⟩

end SwitchPerformanceTheorem

end Papers.arxiv_2210_09206
