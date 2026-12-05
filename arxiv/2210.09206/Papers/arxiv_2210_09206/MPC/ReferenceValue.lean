module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kwangjun Ahn, Zakaria Mhammedi, Horia Mania, Zhang-Wei Hong, Ali Jadbabaie,
"Model Predictive Control via On-Policy Imitation Learning", arXiv:2210.09206 (v1),
https://arxiv.org/abs/2210.09206. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2210_09206.MPC.ExplicitPiecewiseAffine
public import Papers.arxiv_2210_09206.MPC.RobustStability

/-!
# Closed-Loop Reference MPC Trajectory and Uniform-in-Horizon Value Regularity

Formalization of the closed-loop nominal MPC trajectory `refTraj`
($\bar x_s = \varphi_s(x_0; \bar\pi)$) and the $t$-step closed-loop reference cost-to-go
`refValueT` ($\bar J_t(x_0)$) from Section 4.3 (`main.tex:408–412`) and Appendix C.4
(, `main.tex:795–797`) of `arXiv:2210.09206v1`, proving a
**horizon-independent** Lipschitz bound `LV : ℝ≥0` valid simultaneously for every `t : ℕ` on
`mpcFeasibleDom`.

## Main declarations

- `Papers.arxiv_2210_09206.refTraj`, `Papers.arxiv_2210_09206.refTraj_def`,
  `Papers.arxiv_2210_09206.refTraj_zero`, `Papers.arxiv_2210_09206.refTraj_succ`,
  `Papers.arxiv_2210_09206.refTraj_mem_mpcFeasibleDom`.
- `Papers.arxiv_2210_09206.refValueT`, `Papers.arxiv_2210_09206.refValueT_def`,
  `Papers.arxiv_2210_09206.refValueT_zero`, `Papers.arxiv_2210_09206.refValueT_succ`,
  `Papers.arxiv_2210_09206.quad_diff_le`,
  `Papers.arxiv_2210_09206.exists_uniform_lipschitzOnWith_refValueT`.

## Source correspondence

In `main.tex` (`arXiv:2210.09206v1`):
- Section 4.3 (`main.tex:408–412`): `refTraj`, `refValueT`, `refValueT_succ`.
- Appendix C.4 (, `main.tex:796–797`):
  `exists_uniform_lipschitzOnWith_refValueT` (establishing one uniform constant `LV` independent of
  `t` via finite-time entry into `maxLQRPosInvariant` and exact LQR tail telescoping).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_09206

open Filter Matrix Set Topology
open scoped BigOperators NNReal Pointwise

section ReferenceValueRegularity

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Closed-loop nominal MPC trajectory $\bar x_s = \varphi_s(x_0; \bar\pi)$ evolving under
`mpcPolicy A B Q R Pf Xbar Ubar Obar N`. -/
noncomputable def refTraj (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (Xbar : Set (EuclideanSpace ℝ n))
    (Ubar : Set (EuclideanSpace ℝ m)) (Obar : Set (EuclideanSpace ℝ n)) (N : ℕ)
    (x₀ : EuclideanSpace ℝ n) : ℕ → EuclideanSpace ℝ n
  | 0 => x₀
  | s + 1 =>
    let xs := refTraj A B Q R Pf Xbar Ubar Obar N x₀ s
    matCLM A xs + matCLM B (mpcPolicy A B Q R Pf Xbar Ubar Obar N xs)

/-- Structural `Nat.rec` characterization of `refTraj`. -/
theorem refTraj_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (Xbar : Set (EuclideanSpace ℝ n))
    (Ubar : Set (EuclideanSpace ℝ m)) (Obar : Set (EuclideanSpace ℝ n)) (N : ℕ)
    (x₀ : EuclideanSpace ℝ n) :
    refTraj A B Q R Pf Xbar Ubar Obar N x₀ =
      Nat.rec x₀
        (fun _ xs ↦ matCLM A xs + matCLM B (mpcPolicy A B Q R Pf Xbar Ubar Obar N xs)) := by
  funext s; induction s with | zero => rfl | succ s ih => simp only [refTraj, ih]

@[simp, grind =] lemma refTraj_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (Xbar : Set (EuclideanSpace ℝ n))
    (Ubar : Set (EuclideanSpace ℝ m)) (Obar : Set (EuclideanSpace ℝ n)) (N : ℕ)
    (x₀ : EuclideanSpace ℝ n) :
    refTraj A B Q R Pf Xbar Ubar Obar N x₀ 0 = x₀ := rfl

@[simp, grind =] lemma refTraj_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (Xbar : Set (EuclideanSpace ℝ n))
    (Ubar : Set (EuclideanSpace ℝ m)) (Obar : Set (EuclideanSpace ℝ n)) (N : ℕ)
    (x₀ : EuclideanSpace ℝ n) (s : ℕ) :
    refTraj A B Q R Pf Xbar Ubar Obar N x₀ (s + 1) =
      matCLM A (refTraj A B Q R Pf Xbar Ubar Obar N x₀ s) +
        matCLM B (mpcPolicy A B Q R Pf Xbar Ubar Obar N
          (refTraj A B Q R Pf Xbar Ubar Obar N x₀ s)) := rfl

/-- Persistent feasibility of `refTraj` at every step `s : ℕ` when `Obar = maxLQRPosInvariant`. -/
theorem refTraj_mem_mpcFeasibleDom [DecidableEq n] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pf : Matrix n n ℝ} {K : Matrix m n ℝ}
    {Xbar : Set (EuclideanSpace ℝ n)} {Ubar : Set (EuclideanSpace ℝ m)}
    (hX_cl : IsClosed Xbar) (hX_cv : Convex ℝ Xbar)
    (hU_cl : IsClosed Ubar) (hU_cv : Convex ℝ Ubar)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hPf : Pf.PosSemidef) (N : ℕ)
    {x₀ : EuclideanSpace ℝ n}
    (hx₀ : x₀ ∈ mpcFeasibleDom A B Xbar Ubar (maxLQRPosInvariant A B K Xbar Ubar) (N + 1))
    (s : ℕ) :
    let Obar := maxLQRPosInvariant A B K Xbar Ubar
    let xs := refTraj A B Q R Pf Xbar Ubar Obar (N + 1) x₀ s
    xs ∈ mpcFeasibleDom A B Xbar Ubar Obar (N + 1) ∧ xs ∈ Xbar ∧
      mpcPolicy A B Q R Pf Xbar Ubar Obar (N + 1) xs ∈ Ubar := by
  intro Obar xs
  have hdom : ∀ k : ℕ, refTraj A B Q R Pf Xbar Ubar Obar (N + 1) x₀ k ∈
      mpcFeasibleDom A B Xbar Ubar Obar (N + 1) := fun k ↦ by
    induction k with
    | zero => exact hx₀
    | succ k ih =>
      exact (mpc_persistent_feasibility hX_cl hX_cv hU_cl hU_cv hQ hR hPf N ih).2.2
  have hk := mpc_persistent_feasibility hX_cl hX_cv hU_cl hU_cv hQ hR hPf N (hdom s)
  exact ⟨hdom s, hk.1, hk.2.1⟩

/-- $t$-step closed-loop reference cost-to-go
$\bar J_t(x_0) = \sum_{s=0}^{t-1} \ell(\bar x_s, \bar\pi(\bar x_s))$ (Section 4.3, `main.tex:410`).
-/
noncomputable def refValueT (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (Xbar : Set (EuclideanSpace ℝ n))
    (Ubar : Set (EuclideanSpace ℝ m)) (Obar : Set (EuclideanSpace ℝ n)) (N : ℕ)
    (t : ℕ) (x₀ : EuclideanSpace ℝ n) : ℝ :=
  ∑ s ∈ Finset.range t,
    stageCost Q R (refTraj A B Q R Pf Xbar Ubar Obar N x₀ s)
      (mpcPolicy A B Q R Pf Xbar Ubar Obar N (refTraj A B Q R Pf Xbar Ubar Obar N x₀ s))

/-- Definitional unfolding of `refValueT`. -/
theorem refValueT_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (Xbar : Set (EuclideanSpace ℝ n))
    (Ubar : Set (EuclideanSpace ℝ m)) (Obar : Set (EuclideanSpace ℝ n)) (N : ℕ)
    (t : ℕ) (x₀ : EuclideanSpace ℝ n) :
    refValueT A B Q R Pf Xbar Ubar Obar N t x₀ =
      ∑ s ∈ Finset.range t,
        stageCost Q R (refTraj A B Q R Pf Xbar Ubar Obar N x₀ s)
          (mpcPolicy A B Q R Pf Xbar Ubar Obar N (refTraj A B Q R Pf Xbar Ubar Obar N x₀ s)) :=
  rfl

@[simp, grind =] lemma refValueT_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (Xbar : Set (EuclideanSpace ℝ n))
    (Ubar : Set (EuclideanSpace ℝ m)) (Obar : Set (EuclideanSpace ℝ n)) (N : ℕ)
    (x₀ : EuclideanSpace ℝ n) :
    refValueT A B Q R Pf Xbar Ubar Obar N 0 x₀ = 0 := by simp [refValueT]

/-- Bellman one-step unfolding of `refValueT` along `refTraj`:
$\bar J_{t+1}(x_0) = \ell(x_0, \bar\pi(x_0)) + \bar J_t(A x_0 + B \bar\pi(x_0))$. -/
theorem refValueT_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (Xbar : Set (EuclideanSpace ℝ n))
    (Ubar : Set (EuclideanSpace ℝ m)) (Obar : Set (EuclideanSpace ℝ n)) (N : ℕ)
    (t : ℕ) (x₀ : EuclideanSpace ℝ n) :
    refValueT A B Q R Pf Xbar Ubar Obar N (t + 1) x₀ =
      stageCost Q R x₀ (mpcPolicy A B Q R Pf Xbar Ubar Obar N x₀) +
        refValueT A B Q R Pf Xbar Ubar Obar N t
          (matCLM A x₀ + matCLM B (mpcPolicy A B Q R Pf Xbar Ubar Obar N x₀)) := by
  have hshift : ∀ s : ℕ, refTraj A B Q R Pf Xbar Ubar Obar N x₀ (s + 1) =
      refTraj A B Q R Pf Xbar Ubar Obar N
        (matCLM A x₀ + matCLM B (mpcPolicy A B Q R Pf Xbar Ubar Obar N x₀)) s := fun s ↦ by
    induction s with
    | zero => simp
    | succ s ih => rw [refTraj_succ, ih]; rfl
  rw [refValueT_def, Finset.sum_range_succ', refTraj_zero, add_comm, refValueT_def]
  congr 1
  exact Finset.sum_congr rfl fun s _ ↦ by rw [hshift s]

/-- Sharp quadratic difference bound on a ball of radius `B`:
`|xᵀ S x - yᵀ S y| ≤ 2 * B * ‖matCLM S‖ * ‖x - y‖` for symmetric `S` and `‖x‖, ‖y‖ ≤ B`. -/
theorem quad_diff_le {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ} (hS : S.IsSymm)
    {x y : EuclideanSpace ℝ ι} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    |x.ofLp ⬝ᵥ (S *ᵥ x.ofLp) - y.ofLp ⬝ᵥ (S *ᵥ y.ofLp)| ≤ 2 * B * ‖matCLM S‖ * ‖x - y‖ := by
  have hcomm : y.ofLp ⬝ᵥ (S *ᵥ x.ofLp) = x.ofLp ⬝ᵥ (S *ᵥ y.ofLp) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hS.eq, dotProduct_comm]
  have hid : x.ofLp ⬝ᵥ (S *ᵥ x.ofLp) - y.ofLp ⬝ᵥ (S *ᵥ y.ofLp) =
      inner ℝ (x + y) (matCLM S (x - y)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, ofLp_matCLM, mulVec_sub, sub_dotProduct,
      dotProduct_add]
    rw [dotProduct_comm (S *ᵥ x.ofLp) x.ofLp, dotProduct_comm (S *ᵥ y.ofLp) x.ofLp,
      dotProduct_comm (S *ᵥ x.ofLp) y.ofLp, dotProduct_comm (S *ᵥ y.ofLp) y.ofLp, hcomm]
    ring
  rw [hid]
  have hxy : ‖x + y‖ ≤ 2 * B := (norm_add_le x y).trans (by linarith)
  calc |inner ℝ (x + y) (matCLM S (x - y))|
      ≤ ‖x + y‖ * ‖matCLM S (x - y)‖ := abs_real_inner_le_norm _ _
    _ ≤ (2 * B) * (‖matCLM S‖ * ‖x - y‖) :=
        mul_le_mul hxy ((matCLM S).le_opNorm (x - y)) (norm_nonneg _) (by linarith [norm_nonneg x])
    _ = 2 * B * ‖matCLM S‖ * ‖x - y‖ := by ring

/-- **Uniform-in-horizon Lipschitz regularity of $\bar J_t$ (`refValueT`)**:
when `Xbar` and `Ubar` are bounded convex polyhedra containing `0` in their interiors, `Q ≻ 0`,
`R ≻ 0`, and `Plqr` solves the stabilizing DARE, there exists a **single** constant `LV : ℝ≥0`
(independent of `t`) such that `LipschitzOnWith LV (refValueT ... (N + 1) t)` holds on
`mpcFeasibleDom A B Xbar Ubar Obar (N + 1)` for **all** `t : ℕ`. -/
theorem exists_uniform_lipschitzOnWith_refValueT [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Plqr : Matrix n n ℝ} {Xbar : Set (EuclideanSpace ℝ n)} {Ubar : Set (EuclideanSpace ℝ m)}
    (hX_poly : TauCeti.IsConvexPolyhedron Xbar) (hX_bdd : Bornology.IsBounded Xbar)
    (hX0 : (0 : EuclideanSpace ℝ n) ∈ interior Xbar)
    (hU_poly : TauCeti.IsConvexPolyhedron Ubar) (hU_bdd : Bornology.IsBounded Ubar)
    (hU0 : (0 : EuclideanSpace ℝ m) ∈ interior Ubar)
    (hQ : Q.PosDef) (hR : R.PosDef) (hDARE : Matrix.IsStabilizingDARE A B Q R Plqr)
    (N : ℕ) :
    let K := klqr A B R Plqr
    let Obar := maxLQRPosInvariant A B K Xbar Ubar
    let X0bar := mpcFeasibleDom A B Xbar Ubar Obar (N + 1)
    ∃ LV : ℝ≥0, ∀ t : ℕ,
      LipschitzOnWith LV (refValueT A B Q R Plqr Xbar Ubar Obar (N + 1) t) X0bar := by
  intro K Obar X0bar
  have hP_psd := (Matrix.isStabilizingDARE_iff.mp hDARE).1
  have hstab : (A + B * K).IsSchurStable := by
    simpa [K] using (Matrix.isStabilizingDARE_iff.mp hDARE).2.2
  have hO_poly : TauCeti.IsConvexPolyhedron Obar :=
    isConvexPolyhedron_maxLQRPosInvariant hX_poly hU_poly hX_bdd hX0 hU0 hstab
  have hO0 : (0 : EuclideanSpace ℝ n) ∈ interior Obar :=
    zero_mem_interior_maxLQRPosInvariant hX0 hU0 hstab
  obtain ⟨Lπ, hLπ⟩ := exists_lipschitzOnWith_mpcPolicy (A := A) (B := B)
    hX_poly hU_poly hO_poly hQ.posSemidef hR hP_psd (N + 1)
  have hpers : ∀ x₀ ∈ X0bar, ∀ s : ℕ,
      refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) x₀ s ∈ X0bar ∧
      refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) x₀ s ∈ Xbar ∧
      mpcPolicy A B Q R Plqr Xbar Ubar Obar (N + 1)
        (refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) x₀ s) ∈ Ubar :=
    fun x₀ hx₀ s ↦ refTraj_mem_mpcFeasibleDom hX_poly.isClosed hX_poly.convex
      hU_poly.isClosed hU_poly.convex hQ.posSemidef hR hP_psd N hx₀ s
  obtain ⟨c, hc, hstage_lb, hval_lb⟩ := exists_pos_quad_lower_bound_mpcValue
    (A := A) (B := B) (Pf := Plqr) Xbar Ubar Obar hQ hR.posSemidef hP_psd N
  obtain ⟨C₀, _, hval_ub⟩ := exists_pos_quad_upper_bound_mpcValue hX_poly.isClosed hX_poly.convex
    hX_bdd hU_poly.isClosed hU_poly.convex hU_bdd hQ.posSemidef hR hDARE hO0 N
  let C := max C₀ (c + 1)
  have hc_lt_C : c < C := by dsimp [C]; linarith [le_max_right C₀ (c + 1)]
  have hC_pos : 0 < C := hc.trans hc_lt_C
  let γV := 1 - c / C
  have hγV_pos : 0 < γV := by dsimp [γV]; rw [sub_pos, div_lt_one hC_pos]; exact hc_lt_C
  have hγV_lt : γV < 1 := by dsimp [γV]; linarith [div_pos hc hC_pos]
  obtain ⟨rO, hrO, hballO⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hO0)
  obtain ⟨BX, hBX⟩ := hX_bdd.subset_closedBall (0 : EuclideanSpace ℝ n)
  obtain ⟨BU, hBU⟩ := hU_bdd.subset_closedBall (0 : EuclideanSpace ℝ m)
  let Bx : ℝ := max BX 0 + 1
  let Bu : ℝ := max BU 0 + 1
  have htendV : Tendsto (fun s : ℕ ↦ (C / c) * γV ^ s * Bx ^ 2) atTop (𝓝 0) := by
    simpa [mul_assoc] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hγV_pos.le hγV_lt).const_mul (C / c)).mul_const
        (Bx ^ 2)
  obtain ⟨τ₀, hτ₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp htendV).2 (rO ^ 2) (sq_pos_of_pos hrO))
  have href_enter : ∀ x₀ ∈ X0bar, ∀ s ≥ τ₀,
      refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) x₀ s ∈ Obar := by
    intro x₀ hx₀ s hs
    let V := mpcValue A B Q R Plqr Xbar Ubar Obar (N + 1)
    let tr := refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) x₀
    have hV_pow : ∀ k : ℕ, V (tr k) ≤ γV ^ k * V x₀ := fun k ↦ by
      induction k with
      | zero => simp [tr]
      | succ k ih =>
        have hk_dom := (hpers x₀ hx₀ k).1
        have hstep := (mpcValue_step_le_sub_stageCost hX_poly.isClosed hX_poly.convex
          hU_poly.isClosed hU_poly.convex hQ.posSemidef hR hDARE N hk_dom).2
        have hub : V (tr k) ≤ C * ‖tr k‖ ^ 2 :=
          (hval_ub _ hk_dom).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
        have hst := hstage_lb (tr k) (mpcPolicy A B Q R Plqr Xbar Ubar Obar (N + 1) (tr k))
        have hdiv : (c / C) * V (tr k) ≤ c * ‖tr k‖ ^ 2 :=
          (mul_le_mul_of_nonneg_left hub (by positivity)).trans_eq (by field_simp [hC_pos.ne'])
        change V (tr (k + 1)) - V (tr k) ≤
          -stageCost Q R (tr k) (mpcPolicy A B Q R Plqr Xbar Ubar Obar (N + 1) (tr k)) at hstep
        have h1 : V (tr (k + 1)) ≤ γV * V (tr k) := by dsimp only [γV]; linarith
        exact h1.trans ((mul_le_mul_of_nonneg_left ih hγV_pos.le).trans_eq
          (by rw [pow_succ']; ring))
    have hx₀_norm : ‖x₀‖ ≤ Bx := by
      have h1 : ‖x₀‖ ≤ BX := by simpa [dist_zero_right] using hBX (hpers x₀ hx₀ 0).2.1
      dsimp only [Bx]; linarith [le_max_left BX 0]
    have hV0_le : V x₀ ≤ C * Bx ^ 2 := by
      have hub0 : V x₀ ≤ C * ‖x₀‖ ^ 2 :=
        (hval_ub x₀ hx₀).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      exact hub0.trans (by gcongr)
    have hlb_s : c * ‖tr s‖ ^ 2 ≤ V (tr s) := hval_lb _ (hpers x₀ hx₀ s).1
    have hsq_lt : ‖tr s‖ ^ 2 < rO ^ 2 := by
      have h1 := hlb_s.trans ((hV_pow s).trans
        (mul_le_mul_of_nonneg_left hV0_le (pow_nonneg hγV_pos.le s)))
      have h2 : ‖tr s‖ ^ 2 ≤ (C / c) * γV ^ s * Bx ^ 2 :=
        calc ‖tr s‖ ^ 2 = c⁻¹ * (c * ‖tr s‖ ^ 2) := by field_simp [hc.ne']
          _ ≤ c⁻¹ * (γV ^ s * (C * Bx ^ 2)) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
          _ = (C / c) * γV ^ s * Bx ^ 2 := by ring
      exact h2.trans_lt (hτ₀ s hs)
    apply hballO
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg (tr s), hrO]
  let Lstep : ℝ≥0 := ‖matCLM A‖₊ + ‖matCLM B‖₊ * Lπ
  have href_lip : ∀ s : ℕ,
      LipschitzOnWith (Lstep ^ s) (fun x₀ ↦ refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) x₀ s)
        X0bar := fun s ↦ by
    induction s with
    | zero =>
      exact LipschitzWith.id.lipschitzOnWith (s := X0bar)
    | succ s ih =>
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      simp only [refTraj_succ, dist_eq_norm]
      let xs := refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) x s
      let ys := refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) y s
      have hxs : xs ∈ X0bar := (hpers x hx s).1
      have hys : ys ∈ X0bar := (hpers y hy s).1
      have hpi_le : ‖mpcPolicy A B Q R Plqr Xbar Ubar Obar (N + 1) xs -
          mpcPolicy A B Q R Plqr Xbar Ubar Obar (N + 1) ys‖ ≤ (Lπ : ℝ) * ‖xs - ys‖ := by
        simpa [dist_eq_norm] using hLπ.dist_le_mul xs hxs ys hys
      have hs_le : ‖xs - ys‖ ≤ ((Lstep ^ s : ℝ≥0) : ℝ) * ‖x - y‖ := by
        simpa [dist_eq_norm, xs, ys] using ih.dist_le_mul x hx y hy
      calc ‖(matCLM A xs + matCLM B (mpcPolicy A B Q R Plqr Xbar Ubar Obar (N + 1) xs)) -
              (matCLM A ys + matCLM B (mpcPolicy A B Q R Plqr Xbar Ubar Obar (N + 1) ys))‖
          = ‖matCLM A (xs - ys) + matCLM B (mpcPolicy A B Q R Plqr Xbar Ubar Obar (N + 1) xs -
              mpcPolicy A B Q R Plqr Xbar Ubar Obar (N + 1) ys)‖ := by
            rw [add_sub_add_comm, ← map_sub, ← map_sub]
        _ ≤ ‖matCLM A‖ * ‖xs - ys‖ + ‖matCLM B‖ *
              ‖mpcPolicy A B Q R Plqr Xbar Ubar Obar (N + 1) xs -
                mpcPolicy A B Q R Plqr Xbar Ubar Obar (N + 1) ys‖ :=
            (norm_add_le _ _).trans (add_le_add ((matCLM A).le_opNorm _) ((matCLM B).le_opNorm _))
        _ ≤ (‖matCLM A‖ + ‖matCLM B‖ * (Lπ : ℝ)) * ‖xs - ys‖ := by
            have hBpi := mul_le_mul_of_nonneg_left hpi_le (norm_nonneg (matCLM B))
            linarith
        _ ≤ ((Lstep : ℝ) * ((Lstep ^ s : ℝ≥0) : ℝ)) * ‖x - y‖ := by
            have hLstep_eq : ‖matCLM A‖ + ‖matCLM B‖ * (Lπ : ℝ) = (Lstep : ℝ) := rfl
            rw [hLstep_eq, mul_assoc]
            exact mul_le_mul_of_nonneg_left hs_le (NNReal.coe_nonneg Lstep)
        _ = ↑(Lstep ^ (s + 1)) * ‖x - y‖ := by rw [pow_succ', NNReal.coe_mul]
  have htail_identity : ∀ z ∈ Obar, ∀ m : ℕ,
      ∑ k ∈ Finset.range m,
        stageCost Q R (refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) z k)
          (mpcPolicy A B Q R Plqr Xbar Ubar Obar (N + 1)
            (refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) z k)) =
      z.ofLp ⬝ᵥ (Plqr *ᵥ z.ofLp) -
        (matCLM ((A + B * K) ^ m) z).ofLp ⬝ᵥ (Plqr *ᵥ (matCLM ((A + B * K) ^ m) z).ofLp) := by
    intro z hz
    have htr_pow : ∀ k : ℕ,
        refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) z k = matCLM ((A + B * K) ^ k) z ∧
        matCLM ((A + B * K) ^ k) z ∈ Obar := fun k ↦ by
      induction k with
      | zero => simp [hz]
      | succ k ih =>
        have hk_mem : matCLM ((A + B * K) ^ k) z ∈ Obar := ih.2
        have hpi_eq := mpcPolicy_eq_klqr_of_mem_maxLQRPosInvariant
          hX_poly.isClosed hX_poly.convex hU_poly.isClosed hU_poly.convex
          hQ.posSemidef hR hDARE (Nat.zero_lt_succ N) hk_mem
        have hstep : refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) z (k + 1) =
            matCLM ((A + B * K) ^ (k + 1)) z := by
          rw [refTraj_succ, ih.1, hpi_eq, pow_succ', matCLM_mul_apply, matCLM_add,
            add_apply, matCLM_mul_apply]
        have hnext_mem : matCLM ((A + B * K) ^ (k + 1)) z ∈ Obar := by
          rw [pow_succ', matCLM_mul_apply]
          exact ((isGreatest_maxLQRPosInvariant A B K Xbar Ubar).1.2 _ hk_mem).1
        exact ⟨hstep, hnext_mem⟩
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, ihm]
      obtain ⟨hm_eq, hm_mem⟩ := htr_pow m
      have hpi_m := mpcPolicy_eq_klqr_of_mem_maxLQRPosInvariant
        hX_poly.isClosed hX_poly.convex hU_poly.isClosed hU_poly.convex
        hQ.posSemidef hR hDARE (Nat.zero_lt_succ N) hm_mem
      have hclf := (lqr_clf_decrease hR hDARE hm_mem).2.2
      have hnext_eq : matCLM A (matCLM ((A + B * K) ^ m) z) +
          matCLM B (matCLM K (matCLM ((A + B * K) ^ m) z)) =
          matCLM ((A + B * K) ^ (m + 1)) z := by
        rw [pow_succ', matCLM_mul_apply, matCLM_add, add_apply, matCLM_mul_apply]
      rw [hm_eq, hpi_m]
      dsimp only at hclf
      rw [hnext_eq] at hclf
      linarith
  let Cstage : ℝ := 2 * Bx * ‖matCLM Q‖ + 2 * Bu * ‖matCLM R‖ * (Lπ : ℝ)
  have hCstage_nn : 0 ≤ Cstage := by dsimp [Cstage]; positivity
  have hstage_diff : ∀ x ∈ X0bar, ∀ y ∈ X0bar,
      |stageCost Q R x (mpcPolicy A B Q R Plqr Xbar Ubar Obar (N + 1) x) -
        stageCost Q R y (mpcPolicy A B Q R Plqr Xbar Ubar Obar (N + 1) y)| ≤
        Cstage * ‖x - y‖ := by
    intro x hx y hy
    have hx_n : ‖x‖ ≤ Bx := by
      have h1 : ‖x‖ ≤ BX := by simpa [dist_zero_right] using hBX (hpers x hx 0).2.1
      dsimp [Bx]; linarith [le_max_left BX 0]
    have hy_n : ‖y‖ ≤ Bx := by
      have h1 : ‖y‖ ≤ BX := by simpa [dist_zero_right] using hBX (hpers y hy 0).2.1
      dsimp [Bx]; linarith [le_max_left BX 0]
    let ux := mpcPolicy A B Q R Plqr Xbar Ubar Obar (N + 1) x
    let uy := mpcPolicy A B Q R Plqr Xbar Ubar Obar (N + 1) y
    have hux_n : ‖ux‖ ≤ Bu := by
      have h1 : ‖ux‖ ≤ BU := by simpa [dist_zero_right, ux] using hBU (hpers x hx 0).2.2
      dsimp [Bu]; linarith [le_max_left BU 0]
    have huy_n : ‖uy‖ ≤ Bu := by
      have h1 : ‖uy‖ ≤ BU := by simpa [dist_zero_right, uy] using hBU (hpers y hy 0).2.2
      dsimp [Bu]; linarith [le_max_left BU 0]
    have huxy : ‖ux - uy‖ ≤ (Lπ : ℝ) * ‖x - y‖ := by
      simpa [dist_eq_norm, ux, uy] using hLπ.dist_le_mul x hx y hy
    have hQ_diff := quad_diff_le hQ.isHermitian.isSymm hx_n hy_n
    have hR_diff := quad_diff_le hR.isHermitian.isSymm hux_n huy_n
    rw [stageCost_def, stageCost_def,
      show (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) + ux.ofLp ⬝ᵥ (R *ᵥ ux.ofLp)) -
        (y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp) + uy.ofLp ⬝ᵥ (R *ᵥ uy.ofLp)) =
        (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) - y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp)) +
        (ux.ofLp ⬝ᵥ (R *ᵥ ux.ofLp) - uy.ofLp ⬝ᵥ (R *ᵥ uy.ofLp)) by ring]
    calc |(x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) - y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp)) +
            (ux.ofLp ⬝ᵥ (R *ᵥ ux.ofLp) - uy.ofLp ⬝ᵥ (R *ᵥ uy.ofLp))|
        ≤ |x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) - y.ofLp ⬝ᵥ (Q *ᵥ y.ofLp)| +
            |ux.ofLp ⬝ᵥ (R *ᵥ ux.ofLp) - uy.ofLp ⬝ᵥ (R *ᵥ uy.ofLp)| := abs_add_le _ _
      _ ≤ 2 * Bx * ‖matCLM Q‖ * ‖x - y‖ + 2 * Bu * ‖matCLM R‖ * ((Lπ : ℝ) * ‖x - y‖) :=
          add_le_add hQ_diff (hR_diff.trans
            (mul_le_mul_of_nonneg_left huxy (by dsimp [Bu]; positivity)))
      _ = Cstage * ‖x - y‖ := by dsimp [Cstage]; ring
  obtain ⟨MK, hMK, γK, hγK, hpowK⟩ := Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hstab
  have hPlqr_symm : Plqr.IsSymm := hP_psd.isHermitian.isSymm
  let Cpre : ℝ := ∑ s ∈ Finset.range τ₀, Cstage * ((Lstep ^ s : ℝ≥0) : ℝ)
  let Ctail : ℝ := 2 * Bx * ‖matCLM Plqr‖ * (1 + MK) * ((Lstep ^ τ₀ : ℝ≥0) : ℝ)
  let LV_real : ℝ := Cpre + Ctail
  have hLV_nn : 0 ≤ LV_real := by
    have h1 : 0 ≤ Cpre := Finset.sum_nonneg fun s _ ↦ mul_nonneg hCstage_nn (NNReal.coe_nonneg _)
    have h2 : 0 ≤ Ctail := by dsimp [Ctail, Bx]; positivity
    dsimp [LV_real]; positivity
  refine ⟨⟨LV_real, hLV_nn⟩, fun t ↦ LipschitzOnWith.of_dist_le_mul fun x₀ hx₀ y₀ hy₀ ↦ ?_⟩
  simp only [dist_eq_norm]
  by_cases ht : t ≤ τ₀
  · rw [refValueT_def, refValueT_def, ← Finset.sum_sub_distrib]
    calc |∑ s ∈ Finset.range t,
            (stageCost Q R (refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) x₀ s)
              (mpcPolicy A B Q R Plqr Xbar Ubar Obar (N + 1)
                (refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) x₀ s)) -
             stageCost Q R (refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) y₀ s)
              (mpcPolicy A B Q R Plqr Xbar Ubar Obar (N + 1)
                (refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) y₀ s)))|
        ≤ ∑ s ∈ Finset.range t,
            |stageCost Q R (refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) x₀ s)
              (mpcPolicy A B Q R Plqr Xbar Ubar Obar (N + 1)
                (refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) x₀ s)) -
             stageCost Q R (refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) y₀ s)
              (mpcPolicy A B Q R Plqr Xbar Ubar Obar (N + 1)
                (refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) y₀ s))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s ∈ Finset.range t, (Cstage * ((Lstep ^ s : ℝ≥0) : ℝ)) * ‖x₀ - y₀‖ := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          have h1 := hstage_diff _ (hpers x₀ hx₀ s).1 _ (hpers y₀ hy₀ s).1
          have h2 : ‖refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) x₀ s -
              refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) y₀ s‖ ≤
              ((Lstep ^ s : ℝ≥0) : ℝ) * ‖x₀ - y₀‖ := by
            simpa [dist_eq_norm] using (href_lip s).dist_le_mul x₀ hx₀ y₀ hy₀
          exact h1.trans ((mul_le_mul_of_nonneg_left h2 hCstage_nn).trans_eq (by ring))
      _ = (∑ s ∈ Finset.range t, Cstage * ((Lstep ^ s : ℝ≥0) : ℝ)) * ‖x₀ - y₀‖ := by
          rw [← Finset.sum_mul]
      _ ≤ Cpre * ‖x₀ - y₀‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht)
            fun _ _ _ ↦ mul_nonneg hCstage_nn (NNReal.coe_nonneg _)
      _ ≤ LV_real * ‖x₀ - y₀‖ := by
          have hCt_nn : 0 ≤ Ctail := by dsimp [Ctail, Bx]; positivity
          dsimp [LV_real]; nlinarith [norm_nonneg (x₀ - y₀)]
  · push Not at ht
    let mRem := t - τ₀
    have ht_split : t = τ₀ + mRem := (Nat.add_sub_of_le ht.le).symm
    have hshift_tr : ∀ (z₀ : EuclideanSpace ℝ n) (k : ℕ),
        refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) z₀ (τ₀ + k) =
          refTraj A B Q R Plqr Xbar Ubar Obar (N + 1)
            (refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) z₀ τ₀) k := fun z₀ k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) z₀ (τ₀ + (k + 1)) =
            matCLM A (refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) z₀ (τ₀ + k)) +
              matCLM B (mpcPolicy A B Q R Plqr Xbar Ubar Obar (N + 1)
                (refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) z₀ (τ₀ + k))) := by
          rw [← Nat.add_assoc]; rfl
        rw [hstep, ih]; rfl
    let z_x := refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) x₀ τ₀
    let z_y := refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) y₀ τ₀
    have hzx_O : z_x ∈ Obar := href_enter x₀ hx₀ τ₀ le_rfl
    have hzy_O : z_y ∈ Obar := href_enter y₀ hy₀ τ₀ le_rfl
    have hval_split : ∀ z₀ : EuclideanSpace ℝ n,
        refValueT A B Q R Plqr Xbar Ubar Obar (N + 1) t z₀ =
          refValueT A B Q R Plqr Xbar Ubar Obar (N + 1) τ₀ z₀ +
          ∑ k ∈ Finset.range mRem,
            stageCost Q R (refTraj A B Q R Plqr Xbar Ubar Obar (N + 1)
                (refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) z₀ τ₀) k)
              (mpcPolicy A B Q R Plqr Xbar Ubar Obar (N + 1)
                (refTraj A B Q R Plqr Xbar Ubar Obar (N + 1)
                  (refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) z₀ τ₀) k)) := fun z₀ ↦ by
      rw [ht_split, refValueT_def, Finset.sum_range_add, ← refValueT_def]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hshift_tr z₀ k]
    rw [hval_split x₀, hval_split y₀, htail_identity z_x hzx_O mRem, htail_identity z_y hzy_O mRem]
    have hpre_diff : |refValueT A B Q R Plqr Xbar Ubar Obar (N + 1) τ₀ x₀ -
        refValueT A B Q R Plqr Xbar Ubar Obar (N + 1) τ₀ y₀| ≤ Cpre * ‖x₀ - y₀‖ := by
      rw [refValueT_def, refValueT_def, ← Finset.sum_sub_distrib]
      calc |∑ s ∈ Finset.range τ₀, _|
          ≤ ∑ s ∈ Finset.range τ₀, _ := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s ∈ Finset.range τ₀, (Cstage * ((Lstep ^ s : ℝ≥0) : ℝ)) * ‖x₀ - y₀‖ := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            have h1 := hstage_diff _ (hpers x₀ hx₀ s).1 _ (hpers y₀ hy₀ s).1
            have h2 : ‖refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) x₀ s -
                refTraj A B Q R Plqr Xbar Ubar Obar (N + 1) y₀ s‖ ≤
                ((Lstep ^ s : ℝ≥0) : ℝ) * ‖x₀ - y₀‖ := by
              simpa [dist_eq_norm] using (href_lip s).dist_le_mul x₀ hx₀ y₀ hy₀
            exact h1.trans ((mul_le_mul_of_nonneg_left h2 hCstage_nn).trans_eq (by ring))
        _ = Cpre * ‖x₀ - y₀‖ := by rw [← Finset.sum_mul]
    have hzx_n : ‖z_x‖ ≤ Bx := by
      have h1 : ‖z_x‖ ≤ BX := by simpa [dist_zero_right, z_x] using hBX (hpers x₀ hx₀ τ₀).2.1
      dsimp [Bx]; linarith [le_max_left BX 0]
    have hzy_n : ‖z_y‖ ≤ Bx := by
      have h1 : ‖z_y‖ ≤ BX := by simpa [dist_zero_right, z_y] using hBX (hpers y₀ hy₀ τ₀).2.1
      dsimp [Bx]; linarith [le_max_left BX 0]
    have hzxy : ‖z_x - z_y‖ ≤ ((Lstep ^ τ₀ : ℝ≥0) : ℝ) * ‖x₀ - y₀‖ := by
      simpa [dist_eq_norm, z_x, z_y] using (href_lip τ₀).dist_le_mul x₀ hx₀ y₀ hy₀
    have h1_diff := quad_diff_le hPlqr_symm hzx_n hzy_n
    let w_x := matCLM ((A + B * K) ^ mRem) z_x
    let w_y := matCLM ((A + B * K) ^ mRem) z_y
    have hwx_n : ‖w_x‖ ≤ Bx := by
      have h1 : ‖w_x‖ ≤ BX := by simpa [dist_zero_right, w_x] using hBX (hzx_O mRem).1
      dsimp [Bx]; linarith [le_max_left BX 0]
    have hwy_n : ‖w_y‖ ≤ Bx := by
      have h1 : ‖w_y‖ ≤ BX := by simpa [dist_zero_right, w_y] using hBX (hzy_O mRem).1
      dsimp [Bx]; linarith [le_max_left BX 0]
    have hwxy : ‖w_x - w_y‖ ≤ MK * ‖z_x - z_y‖ := by
      have hsub : w_x - w_y = matCLM ((A + B * K) ^ mRem) (z_x - z_y) :=
        (map_sub (matCLM ((A + B * K) ^ mRem)) z_x z_y).symm
      rw [hsub]
      calc ‖matCLM ((A + B * K) ^ mRem) (z_x - z_y)‖
          ≤ MK * γK ^ mRem * ‖z_x - z_y‖ := hpowK mRem (z_x - z_y).ofLp
        _ ≤ MK * 1 * ‖z_x - z_y‖ := by
            gcongr; exact pow_le_one₀ hγK.1.le hγK.2.le
        _ = MK * ‖z_x - z_y‖ := by ring
    have h2_diff := quad_diff_le hPlqr_symm hwx_n hwy_n
    have htail_diff : |(z_x.ofLp ⬝ᵥ (Plqr *ᵥ z_x.ofLp) - w_x.ofLp ⬝ᵥ (Plqr *ᵥ w_x.ofLp)) -
        (z_y.ofLp ⬝ᵥ (Plqr *ᵥ z_y.ofLp) - w_y.ofLp ⬝ᵥ (Plqr *ᵥ w_y.ofLp))| ≤
        Ctail * ‖x₀ - y₀‖ := by
      rw [show (z_x.ofLp ⬝ᵥ (Plqr *ᵥ z_x.ofLp) - w_x.ofLp ⬝ᵥ (Plqr *ᵥ w_x.ofLp)) -
          (z_y.ofLp ⬝ᵥ (Plqr *ᵥ z_y.ofLp) - w_y.ofLp ⬝ᵥ (Plqr *ᵥ w_y.ofLp)) =
          (z_x.ofLp ⬝ᵥ (Plqr *ᵥ z_x.ofLp) - z_y.ofLp ⬝ᵥ (Plqr *ᵥ z_y.ofLp)) -
          (w_x.ofLp ⬝ᵥ (Plqr *ᵥ w_x.ofLp) - w_y.ofLp ⬝ᵥ (Plqr *ᵥ w_y.ofLp)) by ring]
      calc |(z_x.ofLp ⬝ᵥ (Plqr *ᵥ z_x.ofLp) - z_y.ofLp ⬝ᵥ (Plqr *ᵥ z_y.ofLp)) -
              (w_x.ofLp ⬝ᵥ (Plqr *ᵥ w_x.ofLp) - w_y.ofLp ⬝ᵥ (Plqr *ᵥ w_y.ofLp))|
          ≤ |z_x.ofLp ⬝ᵥ (Plqr *ᵥ z_x.ofLp) - z_y.ofLp ⬝ᵥ (Plqr *ᵥ z_y.ofLp)| +
              |w_x.ofLp ⬝ᵥ (Plqr *ᵥ w_x.ofLp) - w_y.ofLp ⬝ᵥ (Plqr *ᵥ w_y.ofLp)| :=
            abs_sub _ _
        _ ≤ 2 * Bx * ‖matCLM Plqr‖ * ‖z_x - z_y‖ +
              2 * Bx * ‖matCLM Plqr‖ * (MK * ‖z_x - z_y‖) :=
            add_le_add h1_diff (h2_diff.trans
              (mul_le_mul_of_nonneg_left hwxy (by dsimp [Bx]; positivity)))
        _ = 2 * Bx * ‖matCLM Plqr‖ * (1 + MK) * ‖z_x - z_y‖ := by ring
        _ ≤ 2 * Bx * ‖matCLM Plqr‖ * (1 + MK) * (((Lstep ^ τ₀ : ℝ≥0) : ℝ) * ‖x₀ - y₀‖) :=
            mul_le_mul_of_nonneg_left hzxy (by dsimp [Bx]; positivity)
        _ = Ctail * ‖x₀ - y₀‖ := by dsimp [Ctail]; ring
    let p_x := refValueT A B Q R Plqr Xbar Ubar Obar (N + 1) τ₀ x₀
    let p_y := refValueT A B Q R Plqr Xbar Ubar Obar (N + 1) τ₀ y₀
    let q_x := z_x.ofLp ⬝ᵥ (Plqr *ᵥ z_x.ofLp) - w_x.ofLp ⬝ᵥ (Plqr *ᵥ w_x.ofLp)
    let q_y := z_y.ofLp ⬝ᵥ (Plqr *ᵥ z_y.ofLp) - w_y.ofLp ⬝ᵥ (Plqr *ᵥ w_y.ofLp)
    change |(p_x + q_x) - (p_y + q_y)| ≤ LV_real * ‖x₀ - y₀‖
    rw [show (p_x + q_x) - (p_y + q_y) = (p_x - p_y) + (q_x - q_y) by ring]
    exact (abs_add_le _ _).trans ((add_le_add hpre_diff htail_diff).trans_eq
      (by dsimp [LV_real]; ring))

end ReferenceValueRegularity

end Papers.arxiv_2210_09206
