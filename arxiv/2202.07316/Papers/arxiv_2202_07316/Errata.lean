module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Jiang, R. Shen, Z. Q. Meng, C. Y. Dang,
   "Optimization Conditions and Decomposable Algorithms for Convertible Nonconvex Optimization",
   arXiv:2202.07316, https://arxiv.org/abs/2202.07316. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2202_07316.BasicProperties
public import Papers.arxiv_2202_07316.Defs
public import Papers.arxiv_2202_07316.OptimalityConditions

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Counterexamples for Verified Source Discrepancies (`arXiv:2202.07316`, Sections 2–3)

Compiling counterexamples on genuine `EuclideanSpace` and `Optimization.NonlinearProgram` carriers
for the Section 2–3 verified mathematical discrepancies in `main.tex`
(Section 4 counterexamples live in `Papers.arxiv_2202_07316.DecomposableErrata`):

1. `counterexample_prop2_1_converse`: converse of Proposition 2.1 fails for $g(x) = x^4$ with
   $B(x) = 12 x^2$.
2. `counterexample_example2_2_strongUniform`: $g(x, y) = x^4 + y^4$ in Example 2.2 is not strong
   uniform convex on $\mathbb{R}^2 \setminus \{0\}$ (nor on $\{x > 0\}$).
3. `counterexample_prop2_2_cnPointSet_not_closed`: in Proposition 2.2(2) for Example 2.7, the
   feasible set $X(\bm{g})$ is closed, whereas the CN point set $X(f)$ is not closed.
4. `counterexample_example2_4_second_form`: Example 2.4's literal second formula
   $[0.5 (x_1 + x_2)^2 - 0.5 y_1 : x_1^2 + x_2^2 - y_1]$ is not a CN form of $2 x_1 x_2$.
5. `counterexample_prop2_7_strongUniform`: Proposition 2.7 fails for strong uniform (exact) CN
   functions under constant monotone convex composition $\varphi(t) = 0$.
6. `counterexample_thm3_4_thm3_5_local_cno`: Theorems 3.4 and 3.5 establish local optimality for
   $(\mathrm{CNP})$ on $X(\bm{g})$ at $(\bm{x}^*, \bm{y}^*) \in X(f)$ without implying local
   optimality of $\bm{x}^*$ for $(\mathrm{CNO})$ when $f$ is not exact.
7. `counterexample_thm3_6_i_without_cq`: Theorem 3.6(i) fails without a constraint qualification.
8. `counterexample_thm3_2_remark_posDef`: the remark following Theorem 3.2 asserts that at a
   non-optimal point either $B(\bm{x}^*, \bm{y}^*)$ is not positive definite or
   $\bm{d}^{*\top} B(\bm{x}^*, \bm{y}^*) \bm{d}^* = 0$, whereas for $f(x) = x^2$ at $x^* = 1$
   with $B = 2$ and $\bar{d} = -1$, $B$ is positive definite and $\bar{d}^\top B \bar{d} = 2 > 0$.

## Source correspondence

- `main.tex`, Proposition 2.1, Example 2.2, Proposition 2.2(2),
  Example 2.4, Proposition 2.7, Remark after Theorem 3.2, Theorems 3.4–3.5, and Theorem 3.6(i).
-/

public section

namespace Papers.arxiv_2202_07316

open Filter Matrix Optimization Set
open scoped Gradient InnerProductSpace Topology

section Helpers

private lemma hasGradientAt_add' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun w ↦ f w + g w) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact hf.hasFDerivAt.add hg.hasFDerivAt

private lemma hasGradientAt_sub' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun w ↦ f w - g w) (f' - g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]
  exact hf.hasFDerivAt.sub hg.hasFDerivAt

private lemma hasGradientAt_coord {γ : Type*} [Fintype γ] [DecidableEq γ] (k : γ)
    (z : EuclideanSpace ℝ γ) :
    HasGradientAt (fun w : EuclideanSpace ℝ γ ↦ w k) (EuclideanSpace.single k (1 : ℝ)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : (fun w : EuclideanSpace ℝ γ ↦ w k) =
      ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ γ) (EuclideanSpace.single k (1 : ℝ))) := by
    ext w
    simp [EuclideanSpace.inner_single_left]
  rw [heq]
  exact ContinuousLinearMap.hasFDerivAt _

private lemma hasGradientAt_coord_pow {γ : Type*} [Fintype γ] [DecidableEq γ] (k : γ)
    (n : ℕ) (z : EuclideanSpace ℝ γ) :
    HasGradientAt (fun w : EuclideanSpace ℝ γ ↦ w k ^ n)
      (((n : ℝ) * z k ^ (n - 1)) • EuclideanSpace.single k (1 : ℝ)) z := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  simpa [mul_comm] using (hasGradientAt_coord k z).hasFDerivAt.pow n

private lemma contDiff_coord {γ : Type*} [Fintype γ] (k : γ) :
    ContDiff ℝ 2 (fun w : EuclideanSpace ℝ γ ↦ w k) := by
  classical
  have heq : (fun w : EuclideanSpace ℝ γ ↦ w k) =
      ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ γ) (EuclideanSpace.single k (1 : ℝ))) := by
    ext w
    simp [EuclideanSpace.inner_single_left]
  rw [heq]
  exact ContinuousLinearMap.contDiff _

private lemma continuous_coord {γ : Type*} (k : γ) :
    Continuous (fun w : EuclideanSpace ℝ γ ↦ w k) :=
  PiLp.continuous_apply 2 (fun _ : γ ↦ ℝ) k

private lemma convexOn_affine_sq {γ : Type*}
    (ℓ : EuclideanSpace ℝ γ →ₗ[ℝ] ℝ) (c : ℝ) :
    ConvexOn ℝ univ (fun w : EuclideanSpace ℝ γ ↦ (ℓ w + c) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hlin : ℓ (a • x + b • y) + c = a * (ℓ x + c) + b * (ℓ y + c) := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc a * ℓ x + b * ℓ y + c = a * ℓ x + b * ℓ y + (a + b) * c := by rw [hab, one_mul]
      _ = a * (ℓ x + c) + b * (ℓ y + c) := by ring
  rw [hlin, smul_eq_mul, smul_eq_mul]
  have hsq : 0 ≤ a * b * ((ℓ x + c) - (ℓ y + c)) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have hid : (a * (ℓ x + c) + b * (ℓ y + c)) ^ 2 + a * b * ((ℓ x + c) - (ℓ y + c)) ^ 2 =
      (a + b) * (a * (ℓ x + c) ^ 2 + b * (ℓ y + c) ^ 2) := by ring
  rw [hab, one_mul] at hid; linarith

private lemma posDef_quadratic_coercive {γ : Type*} [Fintype γ] [Nonempty γ]
    {M : Matrix γ γ ℝ} (hM : M.PosDef) :
    ∃ c > 0, ∀ w : EuclideanSpace ℝ γ, c * ‖w‖ ^ 2 ≤ w.ofLp ⬝ᵥ (M *ᵥ w.ofLp) := by
  classical
  let q : EuclideanSpace ℝ γ → ℝ := fun w ↦ w.ofLp ⬝ᵥ (M *ᵥ w.ofLp)
  have hq_cont : Continuous q := by simp only [q, dotProduct, mulVec]; fun_prop
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ γ) 1).exists_isMinOn
      ⟨EuclideanSpace.single (Classical.arbitrary γ) 1, by simp⟩ hq_cont.continuousOn
  have hw₀_ne : w₀.ofLp ≠ 0 := by
    intro h0
    have hw0 : w₀ = 0 := by ext i; exact congr_fun h0 i
    simp [hw0] at hw₀_mem
  have hc_pos : 0 < q w₀ := hM.dotProduct_mulVec_pos hw₀_ne
  refine ⟨q w₀, hc_pos, fun w ↦ ?_⟩
  by_cases hw : w = 0
  · simp [hw, q]
  · have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have hu_mem : (‖w‖⁻¹ • w) ∈ Metric.sphere (0 : EuclideanSpace ℝ γ) 1 := by
      simp [norm_smul, inv_mul_cancel₀ hnorm]
    have hle : q w₀ ≤ q (‖w‖⁻¹ • w) := hw₀_min hu_mem
    have hscale : q (‖w‖⁻¹ • w) = (‖w‖⁻¹) ^ 2 * q w := by
      simp only [q, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, dotProduct, mulVec,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hscale] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖w‖)
    have hcancel : (‖w‖⁻¹) ^ 2 * q w * ‖w‖ ^ 2 = q w := by
      calc
        (‖w‖⁻¹) ^ 2 * q w * ‖w‖ ^ 2 = (‖w‖⁻¹ * ‖w‖) ^ 2 * q w := by ring
        _ = q w := by rw [inv_mul_cancel₀ hnorm]; ring
    linarith

end Helpers

/-! ### 1. Converse of Proposition 2.1 -/

/-- **Counterexample to the converse of Proposition 2.1**: for $g(x) = x^4$ on $\mathbb{R}$ and
$B(x) = 12 x^2$, $g$ is $C^2$ and $0 \le d^\top B(x) d \le d^\top \nabla^2 g(x) d$ holds
everywhere, yet $g$ is not weak uniform convex with witness $B$ (failing at $x = 1, d = -1$). -/
theorem counterexample_prop2_1_converse :
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0 ^ 4
    let B : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun x ↦ Matrix.of fun _ _ ↦ 12 * x 0 ^ 2
    ContDiff ℝ 2 g ∧
    (∀ (x d : EuclideanSpace ℝ (Fin 1)),
      0 ≤ d.ofLp ⬝ᵥ (B x *ᵥ d.ofLp) ∧
      d.ofLp ⬝ᵥ (B x *ᵥ d.ofLp) ≤ d.ofLp ⬝ᵥ (Optimization.hessianMatrix g x *ᵥ d.ofLp)) ∧
    ¬ IsWeakUniformConvexWithOn univ g B := by
  intro g B
  have hg_cd : ContDiff ℝ 2 g := (contDiff_coord (0 : Fin 1)).pow 4
  have hg_grad : ∀ x : EuclideanSpace ℝ (Fin 1),
      ∇ g x = (4 * x 0 ^ 3) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    intro x
    simpa [g] using (hasGradientAt_coord_pow (0 : Fin 1) 4 x).gradient
  let pr : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hg_fderiv : ∀ x : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ g x = (4 * x 0 ^ 3) • pr := by
    intro x; ext v
    have h1 : fderiv ℝ g x v = ⟪∇ g x, v⟫_ℝ := (inner_gradient_left (f := g) (x := x) (y := v)).symm
    rw [h1, hg_grad x, real_inner_smul_left]
    simp [pr, EuclideanSpace.inner_single_left]
  have hg_snd : ∀ x d : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ (fderiv ℝ g) x d d = 12 * x 0 ^ 2 * d 0 ^ 2 := by
    intro x d
    have hfun : fderiv ℝ g = (fun y : EuclideanSpace ℝ (Fin 1) ↦ 4 * y 0 ^ 3) • fun _ ↦ pr :=
      funext hg_fderiv
    have hderiv_coeff : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ 4 * y 0 ^ 3)
        ((12 * x 0 ^ 2) • pr) x := by
      have hp := ((hasGradientAt_coord (0 : Fin 1) x).hasFDerivAt.pow 3).const_mul (4 : ℝ)
      convert hp using 1; ext v
      simp [pr, EuclideanSpace.inner_single_left]; ring
    have hderiv_map := hderiv_coeff.smul (hasFDerivAt_const pr x)
    rw [hfun, hderiv_map.fderiv]
    simp [pr, EuclideanSpace.inner_single_left]; ring
  refine ⟨hg_cd, fun x d ↦ ?_, fun hweak ↦ ?_⟩
  · have hB_val : d.ofLp ⬝ᵥ (B x *ᵥ d.ofLp) = 12 * x 0 ^ 2 * d 0 ^ 2 := by
      simp [B, dotProduct, mulVec]; ring
    have hH_val :
        d.ofLp ⬝ᵥ (Optimization.hessianMatrix g x *ᵥ d.ofLp) = 12 * x 0 ^ 2 * d 0 ^ 2 := by
      rw [← fderiv_fderiv_eq_dotProduct_mulVec]; exact hg_snd x d
    exact ⟨by rw [hB_val]; positivity, by rw [hB_val, hH_val]⟩
  · rw [isWeakUniformConvexWithOn_def] at hweak
    obtain ⟨_, _, _, hineq⟩ := hweak
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let d₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
    have h := hineq x₀ (mem_univ x₀) d₀ (mem_univ (x₀ + d₀))
    have hsum : x₀ + d₀ = 0 := by ext i; fin_cases i; simp [x₀, d₀]
    have hgrad_inner : ⟪∇ g x₀, d₀⟫_ℝ = -4 := by
      rw [hg_grad x₀, real_inner_smul_left, EuclideanSpace.inner_single_left]; simp [x₀, d₀]
    have hquad : d₀.ofLp ⬝ᵥ (B x₀ *ᵥ d₀.ofLp) = 12 := by simp [B, x₀, d₀, dotProduct, mulVec]
    have hg0 : g x₀ = 1 := by simp [g, x₀]
    have hg1 : g (x₀ + d₀) = 0 := by simp [g, hsum]
    linarith

/-! ### 2. Example 2.2 Strong Uniform Convexity -/

/-- **Counterexample to Example 2.2**: $g(x, y) = x^4 + y^4$ is not strong uniform convex on
$\mathbb{R}^2 \setminus \{0\}$ (which is nonconvex, and even on the convex half-space $\{x > 0\}$,
at $z_0 = (1, 0)$ any positive definite $B(z_0)$ has $B_{22}(z_0) > 0$, failing along $(0, t)$
for small $t > 0$). -/
theorem counterexample_example2_2_strongUniform :
    let g : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ :=
      fun z ↦ z (Sum.inl 0) ^ 4 + z (Sum.inr 0) ^ 4
    ¬ IsStrongUniformConvexOn {z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) | z ≠ 0} g ∧
    ¬ IsStrongUniformConvexOn {z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) | 0 < z (Sum.inl 0)} g := by
  intro g
  have hg_grad : ∀ z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      ∇ g z = (4 * z (Sum.inl 0) ^ 3) • EuclideanSpace.single (Sum.inl (0 : Fin 1)) (1 : ℝ) +
              (4 * z (Sum.inr 0) ^ 3) • EuclideanSpace.single (Sum.inr (0 : Fin 1)) (1 : ℝ) :=
    fun z ↦ (hasGradientAt_add' (hasGradientAt_coord_pow (Sum.inl (0 : Fin 1)) 4 z)
      (hasGradientAt_coord_pow (Sum.inr (0 : Fin 1)) 4 z)).gradient
  have hrefute : ∀ {S : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))},
      (∀ t : ℝ, pairEmb (WithLp.toLp 2 ![(1 : ℝ)]) (WithLp.toLp 2 ![t]) ∈ S) →
      ¬ IsStrongUniformConvexOn S g := by
    intro S hmem hstrong
    rw [isStrongUniformConvexOn_def] at hstrong
    obtain ⟨B, hsc⟩ := hstrong
    rw [isStrongUniformConvexWithOn_def] at hsc
    obtain ⟨_, _, hpos, hineq⟩ := hsc
    let z₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      pairEmb (WithLp.toLp 2 ![(1 : ℝ)]) (WithLp.toLp 2 ![(0 : ℝ)])
    have hz₀ : z₀ ∈ S := hmem 0
    let b : ℝ := (B z₀) (Sum.inr 0) (Sum.inr 0)
    have hb_pos : 0 < b := (hpos z₀ hz₀).diag_pos
    let t : ℝ := min 1 (b / 4)
    have ht_pos : 0 < t := lt_min zero_lt_one (by linarith)
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have ht_le_b4 : t ≤ b / 4 := min_le_right _ _
    let d : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      pairEmb (WithLp.toLp 2 ![(0 : ℝ)]) (WithLp.toLp 2 ![t])
    have hzd_eq : z₀ + d = pairEmb (WithLp.toLp 2 ![(1 : ℝ)]) (WithLp.toLp 2 ![t]) := by
      ext s; rcases s with i | j <;> [fin_cases i; fin_cases j] <;> simp [z₀, d]
    have hzd : z₀ + d ∈ S := by rw [hzd_eq]; exact hmem t
    have h := hineq z₀ hz₀ d hzd
    have hgrad_inner : ⟪∇ g z₀, d⟫_ℝ = 0 := by
      rw [hg_grad z₀, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]; simp [z₀, d]
    have hquad : d.ofLp ⬝ᵥ (B z₀ *ᵥ d.ofLp) = b * t ^ 2 := by
      have hd0 : d.ofLp (Sum.inl 0) = 0 := by simp [d]
      have hd1 : d.ofLp (Sum.inr 0) = t := by simp [d]
      simp only [dotProduct, mulVec, Fintype.sum_sum_type, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, hd0, hd1, b]; ring
    have hgz₀ : g z₀ = 1 := by simp [g, z₀]
    have hgzd : g (z₀ + d) = 1 + t ^ 4 := by rw [hzd_eq]; simp [g]
    have ht4_lt : t ^ 4 < (1 / 2 : ℝ) * (b * t ^ 2) := by
      have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
      have ht2_le_t : t ^ 2 ≤ t := by nlinarith
      nlinarith
    linarith
  refine ⟨hrefute fun t h0 ↦ ?_, hrefute fun t ↦ ?_⟩
  · have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ w (Sum.inl 0)) h0
    simp at h1
  · simp

/-! ### 3. Proposition 2.2(2): CN Point Set Need Not Be Closed -/

/-- **Counterexample to Proposition 2.2(2)**: for Example 2.7's CN form $P$ of
$f(x_1, x_2) = (x_1 + x_2 - 1)^2 + \|(x_1, x_2)\|_0$ ($\lambda = 1$) on $\mathbb{R}^2$,
$P$ is a valid CN form on $\mathbb{R}^2 \times \mathbb{R}^4$ and $X(\bm{g})$ is closed, yet
$X(f)$ is not closed: $z_k = ((1/(k+1), 0), (1, (1/(k+1))^2, 0, 1)) \in X(f)$ converges to
$z_\infty = ((0, 0), (1, 0, 0, 1)) \notin X(f)$ since $f(0, 0) = 1 \ne 2 = g(z_\infty)$. -/
theorem counterexample_prop2_2_cnPointSet_not_closed :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      (x 0 + x 1 - 1) ^ 2 + ((Finset.univ.filter fun i : Fin 2 ↦ x i ≠ 0).card : ℝ)
    let P : NonlinearProgram (EuclideanSpace ℝ (Fin 2 ⊕ Fin 4)) (Fin 6) Empty :=
      { obj := fun z ↦
          (z (Sum.inl 0) + z (Sum.inl 1) - 1) ^ 2 + (z (Sum.inr 0) ^ 2 + z (Sum.inr 2) ^ 2)
        eqCon := fun
          | 0 => fun z ↦ (z (Sum.inl 0) + z (Sum.inr 0) - 1) ^ 2 - z (Sum.inr 1)
          | 1 => fun z ↦ z (Sum.inl 0) ^ 2 + (z (Sum.inr 0) - 1) ^ 2 - z (Sum.inr 1)
          | 2 => fun z ↦ z (Sum.inr 0) ^ 2 - z (Sum.inr 0)
          | 3 => fun z ↦ (z (Sum.inl 1) + z (Sum.inr 2) - 1) ^ 2 - z (Sum.inr 3)
          | 4 => fun z ↦ z (Sum.inl 1) ^ 2 + (z (Sum.inr 2) - 1) ^ 2 - z (Sum.inr 3)
          | 5 => fun z ↦ z (Sum.inr 2) ^ 2 - z (Sum.inr 2)
        ineqCon := fun j ↦ j.elim }
    IsCNFormOn P univ univ f ∧
    IsClosed (cnFeasibleSet P univ univ) ∧
    ¬ IsClosed (cnPointSet P univ univ f) := by
  intro f P
  have hobj_conv : ConvexOn ℝ (jointSet univ univ) P.obj := by
    rw [jointSet_univ_univ]
    have h1 : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 4) ↦
        (z (Sum.inl 0) + z (Sum.inl 1) - 1) ^ 2) :=
      convexOn_affine_sq (EuclideanSpace.projₗ (Sum.inl 0) + EuclideanSpace.projₗ (Sum.inl 1)) (-1)
    have h2 : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 4) ↦ z (Sum.inr 0) ^ 2) := by
      simpa using convexOn_affine_sq (EuclideanSpace.projₗ (Sum.inr (0 : Fin 4))) 0
    have h3 : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 4) ↦ z (Sum.inr 2) ^ 2) := by
      simpa using convexOn_affine_sq (EuclideanSpace.projₗ (Sum.inr (2 : Fin 4))) 0
    exact h1.add (h2.add h3)
  have heq_conv : ∀ i : Fin 6, ConvexOn ℝ (jointSet univ univ) (P.eqCon i) := by
    rw [jointSet_univ_univ]
    intro i
    have hlin : ∀ k : Fin 2 ⊕ Fin 4,
        ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 4) ↦ -z k) := fun k ↦
      ((-EuclideanSpace.projₗ k)).convexOn convex_univ
    fin_cases i
    · exact (convexOn_affine_sq
        (EuclideanSpace.projₗ (Sum.inl 0) + EuclideanSpace.projₗ (Sum.inr 0)) (-1)).add
        (hlin (Sum.inr 1))
    · have ha : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 4) ↦ z (Sum.inl 0) ^ 2) := by
        simpa using convexOn_affine_sq (EuclideanSpace.projₗ (Sum.inl (0 : Fin 2))) 0
      have hb : ConvexOn ℝ univ
          (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 4) ↦ (z (Sum.inr 0) - 1) ^ 2) := by
        simpa [sub_eq_add_neg] using
          convexOn_affine_sq (EuclideanSpace.projₗ (Sum.inr (0 : Fin 4))) (-1)
      exact (ha.add hb).add (hlin (Sum.inr 1))
    · have ha : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 4) ↦ z (Sum.inr 0) ^ 2) := by
        simpa using convexOn_affine_sq (EuclideanSpace.projₗ (Sum.inr (0 : Fin 4))) 0
      exact ha.add (hlin (Sum.inr 0))
    · exact (convexOn_affine_sq
        (EuclideanSpace.projₗ (Sum.inl 1) + EuclideanSpace.projₗ (Sum.inr 2)) (-1)).add
        (hlin (Sum.inr 3))
    · have ha : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 4) ↦ z (Sum.inl 1) ^ 2) := by
        simpa using convexOn_affine_sq (EuclideanSpace.projₗ (Sum.inl (1 : Fin 2))) 0
      have hb : ConvexOn ℝ univ
          (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 4) ↦ (z (Sum.inr 2) - 1) ^ 2) := by
        simpa [sub_eq_add_neg] using
          convexOn_affine_sq (EuclideanSpace.projₗ (Sum.inr (2 : Fin 4))) (-1)
      exact (ha.add hb).add (hlin (Sum.inr 3))
    · have ha : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 4) ↦ z (Sum.inr 2) ^ 2) := by
        simpa using convexOn_affine_sq (EuclideanSpace.projₗ (Sum.inr (2 : Fin 4))) 0
      exact ha.add (hlin (Sum.inr 2))
  have hcard_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      ((Finset.univ.filter fun i : Fin 2 ↦ x i ≠ 0).card : ℝ) =
        (if x 0 = 0 then 0 else 1) + (if x 1 = 0 then 0 else 1) := by
    intro x
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_two]
    by_cases h0 : x 0 = 0 <;> by_cases h1 : x 1 = 0
    · simp [h0, h1]
    · simp [h0, h1]
    · simp [h0, h1]
    · simp [h0, h1]; norm_num
  have hcn : IsCNFormOn P univ univ f := by
    rw [isCNFormOn_def]
    refine ⟨convex_univ, convex_univ, inferInstance, hobj_conv, heq_conv, fun x _ ↦ ?_⟩
    let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![
      if x 0 = 0 then 0 else 1,
      if x 0 = 0 then 1 else x 0 ^ 2,
      if x 1 = 0 then 0 else 1,
      if x 1 = 0 then 1 else x 1 ^ 2
    ]
    refine ⟨y, ?_, ?_, ?_⟩
    · rw [mem_cnFeasibleSet_iff]
      refine ⟨mem_univ _, mem_univ _, fun i ↦ ?_⟩
      fin_cases i <;>
        (by_cases h0 : x 0 = 0 <;> by_cases h1 : x 1 = 0 <;> simp [P, y, h0, h1])
    · simp only [f, P, pairEmb_apply_inl, pairEmb_apply_inr, y, Matrix.cons_val_zero,
        Matrix.cons_val_two, hcard_eq]
      by_cases h0 : x 0 = 0 <;> by_cases h1 : x 1 = 0 <;> simp [h0, h1]
    · intro y' hy'
      rw [mem_cnFeasibleSet_iff] at hy'
      obtain ⟨_, _, heq'⟩ := hy'
      have hc0 := heq' 0; have hc1 := heq' 1; have hc2 := heq' 2
      have hc3 := heq' 3; have hc4 := heq' 4; have hc5 := heq' 5
      dsimp only [P] at hc0 hc1 hc2 hc3 hc4 hc5
      simp only [pairEmb_apply_inl, pairEmb_apply_inr] at hc0 hc1 hc2 hc3 hc4 hc5
      have hb0 : (if x 0 = 0 then (0 : ℝ) else 1) ≤ y' 0 ^ 2 := by
        by_cases h0 : x 0 = 0
        · simp [h0, sq_nonneg]
        · simp only [h0, ↓reduceIte]
          have hor : y' 0 = 0 ∨ y' 0 = 1 := by
            have hfac : y' 0 * (y' 0 - 1) = 0 := by linarith
            exact (mul_eq_zero.mp hfac).imp id sub_eq_zero.mp
          rcases hor with hy0 | hy0
          · rw [hy0] at hc0 hc1; exact False.elim (h0 (by linarith))
          · rw [hy0]; norm_num
      have hb1 : (if x 1 = 0 then (0 : ℝ) else 1) ≤ y' 2 ^ 2 := by
        by_cases h1 : x 1 = 0
        · simp [h1, sq_nonneg]
        · simp only [h1, ↓reduceIte]
          have hor : y' 2 = 0 ∨ y' 2 = 1 := by
            have hfac : y' 2 * (y' 2 - 1) = 0 := by linarith
            exact (mul_eq_zero.mp hfac).imp id sub_eq_zero.mp
          rcases hor with hy2 | hy2
          · rw [hy2] at hc3 hc4; exact False.elim (h1 (by linarith))
          · rw [hy2]; norm_num
      simp only [f, P, pairEmb_apply_inl, pairEmb_apply_inr, hcard_eq]
      linarith
  have hclosed_feas : IsClosed (cnFeasibleSet P univ univ) := by
    have hset : cnFeasibleSet P univ univ = ⋂ i : Fin 6, {z | P.eqCon i z = 0} := by
      ext z; simp [mem_cnFeasibleSet_iff]
    rw [hset]
    refine isClosed_iInter fun i ↦ ?_
    have hcont : Continuous (P.eqCon i) := by fin_cases i <;> (dsimp only [P]; fun_prop)
    exact isClosed_singleton.preimage hcont
  refine ⟨hcn, hclosed_feas, fun hclosed_pt ↦ ?_⟩
  let zSeq : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 4) := fun k ↦
    pairEmb (WithLp.toLp 2 ![1 / ((k : ℝ) + 1), 0])
      (WithLp.toLp 2 ![1, (1 / ((k : ℝ) + 1)) ^ 2, 0, 1])
  let zLim : EuclideanSpace ℝ (Fin 2 ⊕ Fin 4) :=
    pairEmb (WithLp.toLp 2 ![(0 : ℝ), 0]) (WithLp.toLp 2 ![1, 0, 0, 1])
  have hmem_seq : ∀ k : ℕ, zSeq k ∈ cnPointSet P univ univ f := by
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    rw [mem_cnPointSet_iff, mem_cnFeasibleSet_iff]
    refine ⟨⟨mem_univ _, mem_univ _, fun i ↦ ?_⟩, ?_⟩
    · fin_cases i <;> simp [P, zSeq]
    · simp only [f, P, zSeq, fstProj_pairEmb, pairEmb_apply_inl, pairEmb_apply_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hcard_eq, hk_pos.ne',
        ↓reduceIte]
      norm_num
  have htend_coord : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htend : Tendsto zSeq atTop (𝓝 zLim) := by
    have hpi : Tendsto (fun k : ℕ ↦ (zSeq k).ofLp) atTop (𝓝 zLim.ofLp) := by
      rw [tendsto_pi_nhds]; intro s
      rcases s with i | j
      · fin_cases i
        · simpa [zSeq, zLim] using htend_coord
        · simp [zSeq, zLim]
      · fin_cases j
        · simp [zSeq, zLim]
        · simpa [zSeq, zLim] using htend_coord.pow 2
        · simp [zSeq, zLim]
        · simp [zSeq, zLim]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ⊕ Fin 4 ↦ ℝ)).continuousAt.tendsto.comp hpi
  have hlim_mem := hclosed_pt.mem_of_tendsto htend (Eventually.of_forall hmem_seq)
  rw [mem_cnPointSet_iff] at hlim_mem
  have heq_val := hlim_mem.2
  simp only [f, P, zLim, fstProj_pairEmb, pairEmb_apply_inl, pairEmb_apply_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hcard_eq] at heq_val
  norm_num at heq_val

/-! ### 4. Example 2.4 Second CN Form Typo (`main.tex:293`) -/

/-- **Counterexample to Example 2.4 (`main.tex` line 293)**: the literal second form
$P_{2,\mathrm{lit}}$ with objective $0.5 (x_1 + x_2)^2 - 0.5 y_1$ and constraint
$x_1^2 + x_2^2 - y_1 = 0$ is not a CN form of $f(x_1, x_2) = 2 x_1 x_2$, since at $x = (1, 1)$
the unique feasible auxiliary point $y_1 = 2$ gives objective value $1 \ne 2 = f(1, 1)$. -/
theorem counterexample_example2_4_second_form :
    let P₂_lit : NonlinearProgram (EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) (Fin 1) Empty :=
      { obj := fun z ↦ (1 / 2 : ℝ) * (z (Sum.inl 0) + z (Sum.inl 1)) ^ 2 -
          (1 / 2 : ℝ) * z (Sum.inr 0)
        eqCon := ![fun z ↦ z (Sum.inl 0) ^ 2 + z (Sum.inl 1) ^ 2 - z (Sum.inr 0)]
        ineqCon := fun j ↦ j.elim }
    ¬ IsCNFormOn P₂_lit univ univ ex2_4_f := by
  intro P₂_lit hcn
  rw [isCNFormOn_def] at hcn
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  obtain ⟨y, hy_feas, hy_eq, _⟩ := hcn.2.2.2.2.2 x (mem_univ x)
  rw [mem_cnFeasibleSet_iff] at hy_feas
  have hcon := hy_feas.2.2 0
  simp only [P₂_lit, pairEmb_apply_inl, pairEmb_apply_inr, x, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hcon hy_eq
  have hf_val : ex2_4_f x = 2 := by
    rw [ex2_4_f_def]
    simp [x]
  linarith

/-! ### 5. Proposition 2.7 Strong Uniformity -/

/-- **Counterexample to Proposition 2.7 (strong uniform case)**: $f(x) = x^2$ on $\mathbb{R}$ is
both strong uniform CN and strong uniform exact CN (and uniform convex), and $\varphi(t) = 0$ is
convex and monotone increasing, yet $\varphi \circ f \equiv 0$ is not strong uniform CN. -/
theorem counterexample_prop2_7_strongUniform :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0 ^ 2
    let φ : ℝ → ℝ := fun _ ↦ 0
    IsStrongUniformCNOn univ f ∧
    IsStrongUniformExactCNOn univ f ∧
    IsUniformConvexOn univ f ∧
    ConvexOn ℝ univ φ ∧
    Monotone φ ∧
    ¬ IsStrongUniformCNOn univ (φ ∘ f) := by
  intro f φ
  have hf_unif : IsUniformConvexOn univ f := by
    rw [isUniformConvexOn_def]
    refine ⟨convex_univ, fun x _ ↦ (hasGradientAt_coord_pow (0 : Fin 1) 2 x).differentiableAt,
      2, zero_lt_two, fun x _ d _ ↦ ?_⟩
    have hgrad : ∇ f x = (2 * x 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      simpa [f] using (hasGradientAt_coord_pow (0 : Fin 1) 2 x).gradient
    have hinner : ⟪∇ f x, d⟫_ℝ = 2 * x 0 * d 0 := by
      rw [hgrad, real_inner_smul_left, EuclideanSpace.inner_single_left]; simp
    have hnorm : ‖d‖ ^ 2 = d 0 ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq]
    rw [hinner, hnorm]
    simp only [f, PiLp.add_apply]
    linarith
  let P₀ : NonlinearProgram (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (Fin 1) Empty :=
    { obj := fun z ↦ z (Sum.inl 0) ^ 2 + z (Sum.inr 0) ^ 2
      eqCon := ![fun z ↦ z (Sum.inr 0)]
      ineqCon := fun j ↦ j.elim }
  have hP₀_feas : ∀ z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      z ∈ cnFeasibleSet P₀ univ univ ↔ z (Sum.inr 0) = 0 := fun z ↦ by
    rw [mem_cnFeasibleSet_iff]
    exact ⟨fun ⟨_, _, he⟩ ↦ by simpa [P₀] using he 0,
      fun hy ↦ ⟨mem_univ _, mem_univ _, fun i ↦ by fin_cases i; simp [P₀, hy]⟩⟩
  have hP₀_ex : IsExactCNFormOn P₀ univ univ f := by
    rw [isExactCNFormOn_def, isCNFormOn_def, jointSet_univ_univ]
    refine ⟨⟨convex_univ, convex_univ, inferInstance, ?_, fun i ↦ ?_, fun x _ ↦ ?_⟩,
      fun z hz ↦ by simp [f, P₀, (hP₀_feas z).mp hz]⟩
    · have h1 : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ z (Sum.inl 0) ^ 2) := by
        simpa using convexOn_affine_sq (EuclideanSpace.projₗ (Sum.inl (0 : Fin 1))) 0
      have h2 : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ z (Sum.inr 0) ^ 2) := by
        simpa using convexOn_affine_sq (EuclideanSpace.projₗ (Sum.inr (0 : Fin 1))) 0
      exact h1.add h2
    · fin_cases i; exact (EuclideanSpace.projₗ (Sum.inr (0 : Fin 1))).convexOn convex_univ
    · refine ⟨0, (hP₀_feas _).mpr (by simp), by simp [f, P₀], fun y' hy' ↦ ?_⟩
      have hy0 := (hP₀_feas _).mp hy'; simp only [pairEmb_apply_inr] at hy0
      simp [f, P₀, hy0]
  have hP₀_unif : IsUniformConvexOn (jointSet univ univ) P₀.obj := by
    rw [jointSet_univ_univ, isUniformConvexOn_def]
    refine ⟨convex_univ, fun z _ ↦ (hasGradientAt_add'
        (hasGradientAt_coord_pow (Sum.inl (0 : Fin 1)) 2 z)
        (hasGradientAt_coord_pow (Sum.inr (0 : Fin 1)) 2 z)).differentiableAt,
      2, zero_lt_two, fun z _ d _ ↦ ?_⟩
    have hgrad : ∇ P₀.obj z = (2 * z (Sum.inl 0)) • EuclideanSpace.single (Sum.inl 0) (1 : ℝ) +
        (2 * z (Sum.inr 0)) • EuclideanSpace.single (Sum.inr 0) (1 : ℝ) := by
      simpa [P₀] using (hasGradientAt_add' (hasGradientAt_coord_pow (Sum.inl (0 : Fin 1)) 2 z)
        (hasGradientAt_coord_pow (Sum.inr (0 : Fin 1)) 2 z)).gradient
    rw [hgrad, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    have hnorm : ‖d‖ ^ 2 = d (Sum.inl 0) ^ 2 + d (Sum.inr 0) ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    rw [hnorm]; simp only [P₀, PiLp.add_apply, RCLike.conj_to_real]; linarith
  have hP₀_sc : IsStrongUniformConvexOn (jointSet univ univ) P₀.obj :=
    hP₀_unif.isStrongUniformConvexOn
  have hf_sc_ex : IsStrongUniformExactCNOn univ f := by
    rw [isStrongUniformExactCNOn_def]
    exact ⟨1, 1, univ, P₀, hP₀_ex, hP₀_sc⟩
  have hf_sc : IsStrongUniformCNOn univ f := by
    rw [isStrongUniformCNOn_def]
    refine ⟨1, 1, univ, P₀, ?_⟩
    rw [isStrongUniformCNFormOn_def]
    exact ⟨(isExactCNFormOn_def _ _ _ _ ▸ hP₀_ex).1, hP₀_sc⟩
  refine ⟨hf_sc, hf_sc_ex, hf_unif, convexOn_const 0 convex_univ, monotone_const, fun hstrong ↦ ?_⟩
  rw [isStrongUniformCNOn_def] at hstrong
  obtain ⟨m, r, S₂, P, hscform⟩ := hstrong
  rw [isStrongUniformCNFormOn_def] at hscform
  obtain ⟨hcn, hsc⟩ := hscform
  rw [isCNFormOn_def] at hcn
  obtain ⟨_, _, _, _, _, hatt⟩ := hcn
  rw [isStrongUniformConvexOn_def] at hsc
  obtain ⟨B, hscw⟩ := hsc
  rw [isStrongUniformConvexWithOn_def] at hscw
  obtain ⟨_, _, hpos, hineq⟩ := hscw
  obtain ⟨y₀, hy₀_feas, hy₀_val, _⟩ := hatt 0 (mem_univ 0)
  let z₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin m) := pairEmb 0 y₀
  have hz₀_joint : z₀ ∈ jointSet univ S₂ := by
    rw [mem_cnFeasibleSet_iff] at hy₀_feas
    exact mem_jointSet_iff.mpr ⟨mem_univ _, hy₀_feas.2.1⟩
  have hPz₀ : P.obj z₀ = 0 := by simpa [φ, z₀] using hy₀_val.symm
  obtain ⟨c, hc_pos, hcoerc⟩ := posDef_quadratic_coercive (hpos z₀ hz₀_joint)
  let v : EuclideanSpace ℝ (Fin 1 ⊕ Fin m) := ∇ P.obj z₀
  let R : ℝ := 2 * ‖v‖ / c + 1
  have hR_pos : 0 < R := by
    have : 0 ≤ 2 * ‖v‖ / c := div_nonneg (mul_nonneg (by norm_num) (norm_nonneg v)) hc_pos.le
    linarith
  let xR : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![R]
  obtain ⟨yR, hyR_feas, hyR_val, _⟩ := hatt xR (mem_univ xR)
  let zR : EuclideanSpace ℝ (Fin 1 ⊕ Fin m) := pairEmb xR yR
  have hzR_joint : zR ∈ jointSet univ S₂ := by
    rw [mem_cnFeasibleSet_iff] at hyR_feas
    exact mem_jointSet_iff.mpr ⟨mem_univ _, hyR_feas.2.1⟩
  have hPzR : P.obj zR = 0 := by simpa [φ, zR] using hyR_val.symm
  have hstep := hineq z₀ hz₀_joint (zR - z₀) (by simpa [add_sub_cancel] using hzR_joint)
  rw [add_sub_cancel, hPzR, hPz₀, sub_self] at hstep
  have hcs : -(‖v‖ * ‖zR - z₀‖) ≤ ⟪v, zR - z₀⟫_ℝ := by
    have habs := abs_real_inner_le_norm v (zR - z₀)
    linarith [(abs_le.mp habs).1]
  have hquad := hcoerc (zR - z₀)
  have hbound : (c / 2) * ‖zR - z₀‖ ^ 2 ≤ ‖v‖ * ‖zR - z₀‖ := by
    change ⟪v, zR - z₀⟫_ℝ + (1 / 2 : ℝ) * ((zR - z₀).ofLp ⬝ᵥ (B z₀ *ᵥ (zR - z₀).ofLp)) ≤ 0 at hstep
    linarith
  have hnorm_ge : R ≤ ‖zR - z₀‖ := by
    have hsq : R ^ 2 ≤ ‖zR - z₀‖ ^ 2 := by
      have hdiff_eq : zR - z₀ = pairEmb xR (yR - y₀) := by
        simpa [zR, z₀] using (pairEmb_sub xR 0 yR y₀).symm
      rw [hdiff_eq, norm_sq_pairEmb]
      have hxR_sq : ‖xR‖ ^ 2 = R ^ 2 := by simp [xR, EuclideanSpace.real_norm_sq_eq]
      linarith [sq_nonneg ‖yR - y₀‖]
    nlinarith [norm_nonneg (zR - z₀)]
  have hnorm_pos : 0 < ‖zR - z₀‖ := lt_of_lt_of_le hR_pos hnorm_ge
  have hcontra : R ≤ 2 * ‖v‖ / c := by
    have hdiv : (c / 2) * ‖zR - z₀‖ ≤ ‖v‖ := by nlinarith
    rw [le_div_iff₀ hc_pos]
    nlinarith
  linarith

/-! ### 6. Theorems 3.4 and 3.5: Local Optimality on X(g) vs (CNO) -/

/-- **Counterexample to Theorems 3.4 and 3.5**: for $f(x) = \min(x^2, x^2 + 2x)$ on $\mathbb{R}$
with weak uniform CN form $g(x, y) = (x + y)^2 - y$ and $g_1(x, y) = y^2 - y$, the point
$z^* = (0, 0) \in X(f)$ has a neighborhood $O = B(z^*, 1/2)$ on which $X(\bm{g}) \cap O$ has no
descent directions and $z^*$ is a local minimizer of $(\mathrm{CNP})$, yet $x^* = 0$ is not a
local minimizer of $(\mathrm{CNO})$ since $f(x) = x^2 + 2x < 0 = f(0)$ for $x \in (-1, 0)$. -/
theorem counterexample_thm3_4_thm3_5_local_cno :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ min (x 0 ^ 2) (x 0 ^ 2 + 2 * x 0)
    let P : NonlinearProgram (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (Fin 1) Empty :=
      { obj := fun z ↦ (z (Sum.inl 0) + z (Sum.inr 0)) ^ 2 - z (Sum.inr 0)
        eqCon := ![fun z ↦ z (Sum.inr 0) ^ 2 - z (Sum.inr 0)]
        ineqCon := fun j ↦ j.elim }
    let B : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      fun _ ↦ Matrix.of fun _ _ ↦ 2
    let zStar : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      pairEmb (WithLp.toLp 2 ![(0 : ℝ)]) (WithLp.toLp 2 ![(0 : ℝ)])
    IsWeakUniformCNFormWithOn P univ univ f B ∧
    zStar ∈ cnPointSet P univ univ f ∧
    (∃ O ∈ 𝓝 zStar,
      cnFeasibleSet P univ univ ∩ O ∩ {z | ⟪∇ P.obj zStar, z - zStar⟫_ℝ < 0} = ∅ ∧
      cnFeasibleSet P univ univ ∩ O ∩
        {z | ⟪∇ P.obj zStar, z - zStar⟫_ℝ +
          (1 / 2 : ℝ) * ((z - zStar).ofLp ⬝ᵥ (B zStar *ᵥ (z - zStar).ofLp)) < 0} = ∅) ∧
    IsLocalMinOn P.obj (cnFeasibleSet P univ univ) zStar ∧
    ¬ IsLocalMin f (WithLp.toLp 2 ![(0 : ℝ)]) := by
  intro f P B zStar
  have hobj_grad : ∀ z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      ∇ P.obj z =
        (2 * (z (Sum.inl 0) + z (Sum.inr 0))) •
          (EuclideanSpace.single (Sum.inl (0 : Fin 1)) (1 : ℝ) +
           EuclideanSpace.single (Sum.inr (0 : Fin 1)) (1 : ℝ)) -
        EuclideanSpace.single (Sum.inr (0 : Fin 1)) (1 : ℝ) := by
    intro z
    have hsum : HasGradientAt
        (fun w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ w (Sum.inl 0) + w (Sum.inr 0))
        (EuclideanSpace.single (Sum.inl (0 : Fin 1)) (1 : ℝ) +
         EuclideanSpace.single (Sum.inr (0 : Fin 1)) (1 : ℝ)) z :=
      hasGradientAt_add' (hasGradientAt_coord (Sum.inl 0) z) (hasGradientAt_coord (Sum.inr 0) z)
    have hsq : HasGradientAt (fun w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
        (w (Sum.inl 0) + w (Sum.inr 0)) ^ 2)
        ((2 * (z (Sum.inl 0) + z (Sum.inr 0))) •
          (EuclideanSpace.single (Sum.inl (0 : Fin 1)) (1 : ℝ) +
           EuclideanSpace.single (Sum.inr (0 : Fin 1)) (1 : ℝ))) z := by
      rw [hasGradientAt_iff_hasFDerivAt, map_smul]
      convert hsum.hasFDerivAt.pow 2 using 1
      ext v
      simp [map_add]
      ring
    exact (hasGradientAt_sub' hsq (hasGradientAt_coord (Sum.inr 0) z)).gradient
  have hobj_conv : ConvexOn ℝ (jointSet univ univ) P.obj := by
    rw [jointSet_univ_univ]
    have h1 := convexOn_affine_sq
      (EuclideanSpace.projₗ (Sum.inl (0 : Fin 1)) + EuclideanSpace.projₗ (Sum.inr (0 : Fin 1))) 0
    have h2 : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ -z (Sum.inr 0)) :=
      ((-EuclideanSpace.projₗ (Sum.inr (0 : Fin 1)))).convexOn convex_univ
    convert h1.add h2 using 1
    ext z
    simp [P, sub_eq_add_neg]
  have heq_conv : ∀ i : Fin 1, ConvexOn ℝ (jointSet univ univ) (P.eqCon i) := by
    rw [jointSet_univ_univ]
    intro i
    fin_cases i
    have h1 : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ z (Sum.inr 0) ^ 2) := by
      simpa using convexOn_affine_sq (EuclideanSpace.projₗ (Sum.inr (0 : Fin 1))) 0
    have h2 : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ -z (Sum.inr 0)) :=
      ((-EuclideanSpace.projₗ (Sum.inr (0 : Fin 1)))).convexOn convex_univ
    convert h1.add h2 using 1
    ext z
    simp [P, sub_eq_add_neg]
  have hfeas_char : ∀ z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      z ∈ cnFeasibleSet P univ univ ↔ z (Sum.inr 0) = 0 ∨ z (Sum.inr 0) = 1 := by
    intro z
    rw [mem_cnFeasibleSet_iff]
    refine ⟨fun ⟨_, _, heq⟩ ↦ ?_, fun hor ↦ ⟨mem_univ _, mem_univ _, fun i ↦ ?_⟩⟩
    · have h0 := heq 0
      simp only [P, Matrix.cons_val_zero] at h0
      have hfac : z (Sum.inr 0) * (z (Sum.inr 0) - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hy | hy
      · exact Or.inl hy
      · exact Or.inr (sub_eq_zero.mp hy)
    · fin_cases i
      rcases hor with hy | hy <;> simp [P, hy]
  have hcn : IsCNFormOn P univ univ f := by
    rw [isCNFormOn_def]
    refine ⟨convex_univ, convex_univ, inferInstance, hobj_conv, heq_conv, fun x _ ↦ ?_⟩
    by_cases hx : 0 ≤ x 0
    · refine ⟨WithLp.toLp 2 ![(0 : ℝ)], (hfeas_char _).mpr (Or.inl (by simp)), ?_, ?_⟩
      · have hmin : min (x 0 ^ 2) (x 0 ^ 2 + 2 * x 0) = x 0 ^ 2 := min_eq_left (by linarith)
        simp [f, P, hmin]
      · intro y' hy'
        rcases (hfeas_char _).mp hy' with hy0 | hy1
        · simp only [pairEmb_apply_inr] at hy0
          simp only [f, P, pairEmb_apply_inl, pairEmb_apply_inr, hy0]
          exact min_le_of_left_le (by linarith)
        · simp only [pairEmb_apply_inr] at hy1
          simp only [f, P, pairEmb_apply_inl, pairEmb_apply_inr, hy1]
          exact min_le_of_right_le (by linarith)
    · refine ⟨WithLp.toLp 2 ![(1 : ℝ)], (hfeas_char _).mpr (Or.inr (by simp)), ?_, ?_⟩
      · have hmin : min (x 0 ^ 2) (x 0 ^ 2 + 2 * x 0) = x 0 ^ 2 + 2 * x 0 :=
          min_eq_right (by linarith)
        simp only [f, P, pairEmb_apply_inl, pairEmb_apply_inr, Matrix.cons_val_zero, hmin]
        ring
      · intro y' hy'
        rcases (hfeas_char _).mp hy' with hy0 | hy1
        · simp only [pairEmb_apply_inr] at hy0
          simp only [f, P, pairEmb_apply_inl, pairEmb_apply_inr, hy0]
          exact min_le_of_left_le (by linarith)
        · simp only [pairEmb_apply_inr] at hy1
          simp only [f, P, pairEmb_apply_inl, pairEmb_apply_inr, hy1]
          exact min_le_of_right_le (by linarith)
  have hB_psd : ∀ z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1), (B z).PosSemidef := by
    intro z
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · ext i j
      simp [B]
    · simp only [B, dotProduct, mulVec, Fintype.sum_sum_type, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, Matrix.of_apply, star_trivial]
      have hsq : 0 ≤ 2 * (v (Sum.inl 0) + v (Sum.inr 0)) ^ 2 := by positivity
      linarith
  have hweak : IsWeakUniformCNFormWithOn P univ univ f B := by
    rw [isWeakUniformCNFormWithOn_def, isWeakUniformConvexWithOn_def, jointSet_univ_univ]
    refine ⟨hcn, convex_univ, fun z _ ↦ ?_, fun z _ ↦ hB_psd z, fun z _ d _ ↦ ?_⟩
    · have hsum := hasGradientAt_add' (hasGradientAt_coord (Sum.inl (0 : Fin 1)) z)
        (hasGradientAt_coord (Sum.inr (0 : Fin 1)) z)
      exact ((hsum.hasFDerivAt.pow 2).sub
        (hasGradientAt_coord (Sum.inr (0 : Fin 1)) z).hasFDerivAt).differentiableAt
    · have hgrad_d : ⟪∇ P.obj z, d⟫_ℝ =
          2 * (z (Sum.inl 0) + z (Sum.inr 0)) * (d (Sum.inl 0) + d (Sum.inr 0)) -
            d (Sum.inr 0) := by
        rw [hobj_grad z, inner_sub_left, real_inner_smul_left, inner_add_left,
          EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
        simp
      have hquad_d : d.ofLp ⬝ᵥ (B z *ᵥ d.ofLp) =
          2 * (d (Sum.inl 0) + d (Sum.inr 0)) ^ 2 := by
        simp only [B, dotProduct, mulVec, Fintype.sum_sum_type, Finset.univ_unique,
          Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, Matrix.of_apply]
        ring
      rw [hgrad_d, hquad_d]
      simp only [P, PiLp.add_apply]
      linarith
  have hzStar_pt : zStar ∈ cnPointSet P univ univ f := by
    rw [mem_cnPointSet_iff]
    refine ⟨(hfeas_char zStar).mpr (Or.inl (by simp [zStar])), ?_⟩
    simp [f, P, zStar]
  have hball_y0 : ∀ z ∈ cnFeasibleSet P univ univ ∩ Metric.ball zStar (1 / 2),
      z (Sum.inr 0) = 0 := by
    intro z ⟨hfeas, hball⟩
    rcases (hfeas_char z).mp hfeas with hy0 | hy1
    · exact hy0
    · exfalso
      rw [Metric.mem_ball, dist_eq_norm] at hball
      have hcoord_le : |z (Sum.inr 0) - zStar (Sum.inr 0)| ≤ ‖z - zStar‖ := by
        have hsq : |z (Sum.inr 0) - zStar (Sum.inr 0)| ^ 2 ≤ ‖z - zStar‖ ^ 2 := by
          rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
          simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
            Finset.sum_singleton, PiLp.sub_apply]
          linarith [sq_nonneg (z (Sum.inl 0) - zStar (Sum.inl 0))]
        nlinarith [abs_nonneg (z (Sum.inr 0) - zStar (Sum.inr 0)), norm_nonneg (z - zStar)]
      have hz0 : zStar (Sum.inr 0) = 0 := by simp [zStar]
      rw [hy1, hz0] at hcoord_le
      norm_num at hcoord_le
      linarith
  have hgrad_zStar : ∀ d : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      ⟪∇ P.obj zStar, d⟫_ℝ = -d (Sum.inr 0) := by
    intro d
    rw [hobj_grad zStar, inner_sub_left, real_inner_smul_left, EuclideanSpace.inner_single_left]
    simp [zStar]
  refine ⟨hweak, hzStar_pt, ⟨Metric.ball zStar (1 / 2), Metric.ball_mem_nhds zStar (by norm_num),
    ?_, ?_⟩, ?_, ?_⟩
  · ext z
    simp only [mem_empty_iff_false, iff_false, mem_inter_iff, mem_ofPred_eq, not_and, not_lt]
    intro ⟨hfeas, hball⟩
    have hy0 := hball_y0 z ⟨hfeas, hball⟩
    rw [hgrad_zStar (z - zStar)]
    simp [hy0, zStar]
  · ext z
    simp only [mem_empty_iff_false, iff_false, mem_inter_iff, mem_ofPred_eq, not_and, not_lt]
    intro ⟨hfeas, hball⟩
    have hy0 := hball_y0 z ⟨hfeas, hball⟩
    rw [hgrad_zStar (z - zStar)]
    have hlin : -(z - zStar) (Sum.inr 0) = 0 := by simp [hy0, zStar]
    have hpsd := (hB_psd zStar).dotProduct_mulVec_nonneg (z - zStar).ofLp
    simp only [star_trivial] at hpsd
    linarith
  · rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds zStar (by norm_num : (0 : ℝ) < 1 / 2)] with z hball hfeas
    have hy0 := hball_y0 z ⟨hfeas, hball⟩
    simp only [P, hy0, add_zero, sub_zero, zStar, pairEmb_apply_inl, pairEmb_apply_inr,
      Matrix.cons_val_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact sq_nonneg _
  · intro hloc
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hloc
    obtain ⟨r, hr_pos, hr_min⟩ := hloc
    let t : ℝ := min (1 / 2) (r / 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_lt_r : t < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-t]
    have hx_ball : x ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ)]) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hnorm : ‖x - WithLp.toLp 2 ![(0 : ℝ)]‖ = t := by
        rw [EuclideanSpace.norm_eq]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
          PiLp.sub_apply, x, Matrix.cons_val_zero, sub_zero, Real.norm_eq_abs, sq_abs, neg_sq]
        exact Real.sqrt_sq ht_pos.le
      rw [hnorm]; exact ht_lt_r
    have hle := hr_min hx_ball
    have hf0 : f (WithLp.toLp 2 ![(0 : ℝ)]) = 0 := by simp [f]
    have hfx : f x < 0 := by
      simp only [f, x, Matrix.cons_val_zero]
      exact min_lt_of_right_lt (by nlinarith)
    linarith

/-! ### 7. Theorem 3.6(i) Without Constraint Qualification -/

/-- **Counterexample to Theorem 3.6(i)**: for $f(x) = x^2$ on $\mathbb{R}$ with exact CN form
$g(x, y) = x^2 + y$ and $g_1(x, y) = y^2$, the point $z^* = (0, 0) \in X(f)$ is a global minimizer
of $(\mathrm{CNP})$ and $x^* = 0$ is a global minimizer of $(\mathrm{CNO})$, yet $d = (0, -1)$ has
$\langle \nabla g_1(z^*), d \rangle = 0$ while $\langle \nabla g(z^*), d \rangle = -1 < 0$. -/
theorem counterexample_thm3_6_i_without_cq :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0 ^ 2
    let P : NonlinearProgram (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (Fin 1) Empty :=
      { obj := fun z ↦ z (Sum.inl 0) ^ 2 + z (Sum.inr 0)
        eqCon := ![fun z ↦ z (Sum.inr 0) ^ 2]
        ineqCon := fun j ↦ j.elim }
    let zStar : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      pairEmb (WithLp.toLp 2 ![(0 : ℝ)]) (WithLp.toLp 2 ![(0 : ℝ)])
    let d : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      pairEmb (WithLp.toLp 2 ![(0 : ℝ)]) (WithLp.toLp 2 ![(-1 : ℝ)])
    IsExactCNFormOn P univ univ f ∧
    zStar ∈ cnPointSet P univ univ f ∧
    IsMinOn P.obj (cnFeasibleSet P univ univ) zStar ∧
    IsMinOn f univ (WithLp.toLp 2 ![(0 : ℝ)]) ∧
    ⟪∇ (P.eqCon 0) zStar, d⟫_ℝ = 0 ∧
    ⟪∇ P.obj zStar, d⟫_ℝ < 0 := by
  intro f P zStar d
  have hobj_conv : ConvexOn ℝ (jointSet univ univ) P.obj := by
    rw [jointSet_univ_univ]
    have h1 : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ z (Sum.inl 0) ^ 2) := by
      simpa using convexOn_affine_sq (EuclideanSpace.projₗ (Sum.inl (0 : Fin 1))) 0
    have h2 : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ z (Sum.inr 0)) :=
      (EuclideanSpace.projₗ (Sum.inr (0 : Fin 1))).convexOn convex_univ
    exact h1.add h2
  have heq_conv : ∀ i : Fin 1, ConvexOn ℝ (jointSet univ univ) (P.eqCon i) := by
    rw [jointSet_univ_univ]
    intro i
    fin_cases i
    simpa [P] using convexOn_affine_sq (EuclideanSpace.projₗ (Sum.inr (0 : Fin 1))) 0
  have hfeas_y0 : ∀ z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      z ∈ cnFeasibleSet P univ univ ↔ z (Sum.inr 0) = 0 := by
    intro z
    rw [mem_cnFeasibleSet_iff]
    refine ⟨fun ⟨_, _, heq⟩ ↦ ?_, fun hy0 ↦ ⟨mem_univ _, mem_univ _, fun i ↦ ?_⟩⟩
    · have h0 := heq 0
      simp only [P, Matrix.cons_val_zero, sq_eq_zero_iff] at h0
      exact h0
    · fin_cases i
      simp [P, hy0]
  have hcn : IsCNFormOn P univ univ f := by
    rw [isCNFormOn_def]
    refine ⟨convex_univ, convex_univ, inferInstance, hobj_conv, heq_conv, fun x _ ↦ ?_⟩
    refine ⟨WithLp.toLp 2 ![(0 : ℝ)], (hfeas_y0 _).mpr (by simp), by simp [f, P], fun y' hy' ↦ ?_⟩
    have hy0 := (hfeas_y0 _).mp hy'
    simp only [pairEmb_apply_inr] at hy0
    simp [f, P, hy0]
  have hexact : IsExactCNFormOn P univ univ f := by
    rw [isExactCNFormOn_def]
    refine ⟨hcn, fun z hz ↦ ?_⟩
    have hy0 := (hfeas_y0 z).mp hz
    simp [f, P, hy0]
  have hobj_grad : ∇ P.obj zStar = EuclideanSpace.single (Sum.inr (0 : Fin 1)) (1 : ℝ) := by
    have hg := hasGradientAt_add' (hasGradientAt_coord_pow (Sum.inl (0 : Fin 1)) 2 zStar)
      (hasGradientAt_coord (Sum.inr (0 : Fin 1)) zStar)
    simpa [P, zStar] using hg.gradient
  have heq_grad : ∇ (P.eqCon 0) zStar = 0 := by
    have hg := hasGradientAt_coord_pow (Sum.inr (0 : Fin 1)) 2 zStar
    simpa [P, zStar] using hg.gradient
  refine ⟨hexact, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_cnPointSet_iff]
    exact ⟨(hfeas_y0 zStar).mpr (by simp [zStar]), by simp [f, P, zStar]⟩
  · intro z hz
    have hy0 := (hfeas_y0 z).mp hz
    change P.obj zStar ≤ P.obj z
    have h0 : P.obj zStar = 0 := by simp [P, zStar]
    have h1 : P.obj z = z (Sum.inl 0) ^ 2 := by simp [P, hy0]
    rw [h0, h1]
    exact sq_nonneg _
  · intro x _
    change f (WithLp.toLp 2 ![(0 : ℝ)]) ≤ f x
    simp only [f, Matrix.cons_val_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact sq_nonneg _
  · rw [heq_grad, inner_zero_left]
  · rw [hobj_grad, EuclideanSpace.inner_single_left]
    simp [d]

/-! ### 8. Remark After Theorem 3.2: Positive Definiteness at a Non-Optimal Point -/

/-- **Counterexample to the Remark after Theorem 3.2 (`main.tex` line 508)**: for
$f(x) = x^2$ on $\mathbb{R}$ with strong uniform exact CN form $g(x, y) = x^2 + y^2$ and
$g_1(x, y) = y$, at the feasible non-optimal CN point $z^* = (1, 0) \in X(f)$ with constant
positive-definite witness $B = 2 I_2$, `(WCNP1)(z*)` is uniquely minimized at $\bar{z} = (0, 0)$ (so
$\bar{d} = (-1, 0)$) with $G_1(\bar{z}) = -1 < 0$, yet $B(z^*)$ is positive definite and
$\bar{d}^\top B(z^*) \bar{d} = 2 > 0$, contradicting both branches of the remark's claim that at any
non-optimal point $B(z^*)$ is not positive definite or $\bm{d}^{*\top} B(z^*) \bm{d}^* = 0$. -/
theorem counterexample_thm3_2_remark_posDef :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0 ^ 2
    let P : NonlinearProgram (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (Fin 1) Empty :=
      { obj := fun z ↦ z (Sum.inl 0) ^ 2 + z (Sum.inr 0) ^ 2
        eqCon := ![fun z ↦ z (Sum.inr 0)]
        ineqCon := fun j ↦ j.elim }
    let B : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    let zStar : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      pairEmb (WithLp.toLp 2 ![(1 : ℝ)]) (WithLp.toLp 2 ![(0 : ℝ)])
    let zBar : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := 0
    IsStrongUniformCNFormWithOn P univ univ f B ∧
    IsExactCNFormOn P univ univ f ∧
    zStar ∈ cnPointSet P univ univ f ∧
    ¬ IsGlobalOptCNP P zStar ∧
    ¬ IsGlobalOptCNO f (WithLp.toLp 2 ![(1 : ℝ)]) ∧
    IsMinOn (wcnp1Obj P B zStar) (shiftedTangentCone P zStar) zBar ∧
    (B zStar).PosDef ∧
    0 < (zBar - zStar).ofLp ⬝ᵥ (B zStar *ᵥ (zBar - zStar).ofLp) := by
  intro f P B zStar zBar
  have hobj_grad : ∀ z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      ∇ P.obj z = (2 * z (Sum.inl 0)) • EuclideanSpace.single (Sum.inl (0 : Fin 1)) (1 : ℝ) +
        (2 * z (Sum.inr 0)) • EuclideanSpace.single (Sum.inr (0 : Fin 1)) (1 : ℝ) := by
    intro z
    simpa [P] using (hasGradientAt_add' (hasGradientAt_coord_pow (Sum.inl (0 : Fin 1)) 2 z)
      (hasGradientAt_coord_pow (Sum.inr (0 : Fin 1)) 2 z)).gradient
  have hobj_conv : ConvexOn ℝ (jointSet univ univ) P.obj := by
    rw [jointSet_univ_univ]
    have h1 : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ z (Sum.inl 0) ^ 2) := by
      simpa using convexOn_affine_sq (EuclideanSpace.projₗ (Sum.inl (0 : Fin 1))) 0
    have h2 : ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ z (Sum.inr 0) ^ 2) := by
      simpa using convexOn_affine_sq (EuclideanSpace.projₗ (Sum.inr (0 : Fin 1))) 0
    exact h1.add h2
  have heq_conv : ∀ i : Fin 1, ConvexOn ℝ (jointSet univ univ) (P.eqCon i) := by
    rw [jointSet_univ_univ]; intro i; fin_cases i
    exact (EuclideanSpace.projₗ (Sum.inr (0 : Fin 1))).convexOn convex_univ
  have hfeas_y0 : ∀ z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      z ∈ cnFeasibleSet P univ univ ↔ z (Sum.inr 0) = 0 := by
    intro z; rw [mem_cnFeasibleSet_iff]
    refine ⟨fun ⟨_, _, heq⟩ ↦ by simpa [P] using heq 0, fun hy0 ↦
      ⟨mem_univ _, mem_univ _, fun i ↦ by fin_cases i; simp [P, hy0]⟩⟩
  have hcn : IsCNFormOn P univ univ f := by
    rw [isCNFormOn_def]
    refine ⟨convex_univ, convex_univ, inferInstance, hobj_conv, heq_conv, fun x _ ↦ ?_⟩
    refine ⟨WithLp.toLp 2 ![(0 : ℝ)], (hfeas_y0 _).mpr (by simp), by simp [f, P], fun y' hy' ↦ ?_⟩
    have hy0 := (hfeas_y0 _).mp hy'
    simp only [pairEmb_apply_inr] at hy0
    simp [f, P, hy0]
  have hexact : IsExactCNFormOn P univ univ f := by
    rw [isExactCNFormOn_def]
    refine ⟨hcn, fun z hz ↦ ?_⟩
    simp [f, P, (hfeas_y0 z).mp hz]
  have hB_pd : ∀ z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1), (B z).PosDef := by
    intro z
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · ext i j; simp [B, Matrix.one_apply, eq_comm]
    · simp only [B, Matrix.smul_mulVec, Matrix.one_mulVec, star_trivial, dotProduct,
        Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
      have hv_ne : v (Sum.inl 0) ≠ 0 ∨ v (Sum.inr 0) ≠ 0 := by
        by_contra h; push Not at h; apply hv
        ext s; rcases s with i | j <;> [fin_cases i; fin_cases j] <;> simp [h]
      rcases hv_ne with h1 | h2
      · have hpos : 0 < v (Sum.inl 0) * v (Sum.inl 0) := mul_self_pos.mpr h1
        nlinarith [sq_nonneg (v (Sum.inr 0))]
      · have hpos : 0 < v (Sum.inr 0) * v (Sum.inr 0) := mul_self_pos.mpr h2
        nlinarith [sq_nonneg (v (Sum.inl 0))]
  have hquad_eq : ∀ d : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      d.ofLp ⬝ᵥ (B zStar *ᵥ d.ofLp) = 2 * (d (Sum.inl 0) ^ 2 + d (Sum.inr 0) ^ 2) := by
    intro d
    simp only [B, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton]
    ring
  have hgrad_inner : ∀ d : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      ⟪∇ P.obj zStar, d⟫_ℝ = 2 * d (Sum.inl 0) := by
    intro d
    rw [hobj_grad zStar, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    simp [zStar]
  have hstrong : IsStrongUniformCNFormWithOn P univ univ f B := by
    rw [isStrongUniformCNFormWithOn_def, isStrongUniformConvexWithOn_def, jointSet_univ_univ]
    refine ⟨hcn, convex_univ, fun z _ ↦ ?_, fun z _ ↦ hB_pd z, fun z _ d _ ↦ ?_⟩
    · exact ((hasGradientAt_coord_pow (Sum.inl (0 : Fin 1)) 2 z).hasFDerivAt.add
        (hasGradientAt_coord_pow (Sum.inr (0 : Fin 1)) 2 z).hasFDerivAt).differentiableAt
    · rw [hobj_grad z, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
        show d.ofLp ⬝ᵥ (B z *ᵥ d.ofLp) = 2 * (d (Sum.inl 0) ^ 2 + d (Sum.inr 0) ^ 2) by
          simpa [B] using hquad_eq d]
      simp only [P, PiLp.add_apply, RCLike.conj_to_real]
      linarith
  refine ⟨hstrong, hexact, ?_, ?_, ?_, ?_, hB_pd zStar, ?_⟩
  · rw [mem_cnPointSet_iff]
    exact ⟨(hfeas_y0 zStar).mpr (by simp [zStar]), by simp [f, P, zStar]⟩
  · intro hopt
    rw [isGlobalOptCNP_iff] at hopt
    have hle := hopt.2 0 ((hfeas_y0 0).mpr rfl)
    simp only [P, zStar, pairEmb_apply_inl, pairEmb_apply_inr, PiLp.zero_apply,
      Matrix.cons_val_zero] at hle
    norm_num at hle
  · intro hopt
    rw [isGlobalOptCNO_iff] at hopt
    have hle := hopt 0
    simp only [f, PiLp.zero_apply, Matrix.cons_val_zero] at hle
    norm_num at hle
  · intro z _
    change wcnp1Obj P B zStar zBar ≤ wcnp1Obj P B zStar z
    rw [wcnp1Obj_apply, wcnpObj_apply, wcnp1Obj_apply, wcnpObj_apply,
      hgrad_inner, hgrad_inner, hquad_eq, hquad_eq]
    have hz0 : zBar (Sum.inl 0) = 0 := rfl
    have hz1 : zBar (Sum.inr 0) = 0 := rfl
    have hs0 : zStar (Sum.inl 0) = 1 := by simp [zStar]
    have hs1 : zStar (Sum.inr 0) = 0 := by simp [zStar]
    simp only [PiLp.sub_apply, hz0, hz1, hs0, hs1]
    nlinarith [sq_nonneg (z (Sum.inl 0)), sq_nonneg (z (Sum.inr 0))]
  · rw [hquad_eq]
    simp [zBar, zStar]

end Papers.arxiv_2202_07316
