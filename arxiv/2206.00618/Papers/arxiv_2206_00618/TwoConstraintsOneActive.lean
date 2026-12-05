module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ewa M. Bednarczuk and Giovanni Bruccola, "Finding global solutions for a class of possibly
nonconvex QCQP problems through the S-lemma", arXiv:2206.00618 (v1),
https://arxiv.org/abs/2206.00618. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2206_00618.ProjectionP1

/-!
# One-Active-Constraint KKT Analysis for Two-Constraint Nonconvex `(P1)`

Formalization of the single-active-constraint case `I = {1}` (`γ₁ > 0, γ₂ = 0`) for two-constraint
`(P1)` from Section 6.1.1 of Bednarczuk and Bruccola (`arXiv:2206.00618v1`):

1. **Singular dual case `w = 0`**:
   - Exact equivalence `p1_isKKTZeroCenter_single_w_zero_iff` and global optimality
     `p1_one_active_w_zero` (`\label{w01con}`, Theorem 14).
   - Sphere–halfspace least-squares feasibility sufficiency `exists_solution_w0_system_of_le`,
     necessity for `α ≤ 0` `norm_sq_leastSquares_le_of_sphere_halfspace_nonpos` (Remark 7,
     `\eqref{w01consyst}`), combined optimality `p1_one_active_w_zero_of_leastSquares`, and witness
     `exists_w0_system_feasible_hyperplane_disjoint_pos` showing that when `α > 0`,
     `\eqref{w01consyst}` can be feasible even when the hyperplane `b₂ᵀ x = α` misses the sphere.
2. **Nonsingular dual case `w > 0`**:
   - Global optimality `p1_one_active_w_pos` (`\eqref{one-active}`).
   - Cleared quadratic root equivalence `p1_one_active_quadratic_roots_iff`, two distinct roots
     when `0 < b₁ ⬝ᵥ b₁ - 4 a₁ c₁` (`exists_one_active_distinct_roots_of_pos_discriminant`), and
     counterexample to the zero-discriminant claim (`exists_one_active_zero_discriminant_no_root`,
     lines 1136–1138).
   - Repaired linear case `a₁ = 0` (`p1_one_active_w_pos_of_quadCoeff_zero`), nonexistence of
     `γ₁ > 0` when `c₁ ≤ 0` (`no_pos_one_active_of_quadCoeff_zero_of_const_nonpos`), and
     counterexample to `\eqref{one-active1}` (`exists_one_active_linear_paper_counterexample`).
3. **Unconditional non-degenerate witnesses on `Fin 4`**:
   - `exists_one_active_w_zero_witness`, `exists_one_active_w_pos_witness`, and
     `exists_w0_system_feasible_hyperplane_disjoint_pos`.

See `Papers/arxiv_2206_00618/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_00618

/-! ### Single-Active-Constraint KKT Cases (`I = {1}`) -/

section OneActive

variable {n : Type*} [Fintype n]

private lemma isFeasible_zero_not_of_pos (P : P1Problem n (Fin 2))
    (k : Fin 2) (hk : 0 < P.const k) : ¬ P.IsFeasible 0 := fun h ↦ by
  have h0 := h k
  rw [P1Problem.conEval_def] at h0
  simp only [dotProduct_zero, mul_zero, zero_add] at h0
  linarith

private lemma dotProduct_self_pos_of_ne_zero {v : n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  by_contra! hle
  exact hv (dotProduct_self_eq_zero.mp (le_antisymm hle (dotProduct_self_star_nonneg v)))

private lemma hasSlater_fin4_of_witness (P : P1Problem (Fin 4) (Fin 2)) (x₀ : Fin 4 → ℝ)
    (h0 : P.conEval 0 x₀ < 0) (h1 : P.conEval 1 x₀ < 0) : P.HasSlater :=
  ⟨x₀, fun k ↦ by fin_cases k <;> assumption⟩

/-- Equivalence characterizing single-active zero-center KKT points in the singular case
`w = 1 + 2 γ₁ a₁ = 0` with `γ₁ > 0`. -/
theorem p1_isKKTZeroCenter_single_w_zero_iff (P : P1Problem n (Fin 2)) (xStar : n → ℝ)
    {γ₁ : ℝ} (hγ₁ : 0 < γ₁) (hw : 1 + 2 * γ₁ * P.quadCoeff 0 = 0) :
    P.IsKKTZeroCenter xStar ![γ₁, 0] ↔
      P.quadCoeff 0 < 0 ∧
        γ₁ = -1 / (2 * P.quadCoeff 0) ∧
        P.lin 0 = 0 ∧
        xStar ⬝ᵥ xStar = -P.const 0 / P.quadCoeff 0 ∧
        P.lin 1 ⬝ᵥ xStar ≤ P.quadCoeff 1 * (P.const 0 / P.quadCoeff 0) - P.const 1 := by
  have hw_sum : 1 + 2 * ∑ k : Fin 2, (![γ₁, 0] : Fin 2 → ℝ) k * P.quadCoeff k = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, add_zero]
    rw [← mul_assoc]; exact hw
  rw [P1Problem.isKKTZeroCenter_def]
  constructor
  · rintro ⟨_, _, hfeas, hcomp, hstat⟩
    have ha₁ : P.quadCoeff 0 < 0 := by by_contra! hle; nlinarith
    have ha₁_ne : P.quadCoeff 0 ≠ 0 := ne_of_lt ha₁
    have hγ₁_eq : γ₁ = -1 / (2 * P.quadCoeff 0) := by field_simp [ha₁_ne]; linarith
    have hb₁ : P.lin 0 = 0 := by
      rw [hw_sum, zero_smul, neg_zero] at hstat
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_smul, add_zero] at hstat
      exact (smul_eq_zero.mp hstat).resolve_left hγ₁.ne'
    have hnorm : xStar ⬝ᵥ xStar = -P.const 0 / P.quadCoeff 0 := by
      have hc0 := hcomp 0
      simp only [Matrix.cons_val_zero] at hc0
      have hf0 : P.conEval 0 xStar = 0 := (mul_eq_zero.mp hc0).resolve_left hγ₁.ne'
      rw [P1Problem.conEval_def, hb₁, zero_dotProduct, add_zero] at hf0
      field_simp [ha₁_ne]; linarith
    have hlin :
        P.lin 1 ⬝ᵥ xStar ≤ P.quadCoeff 1 * (P.const 0 / P.quadCoeff 0) - P.const 1 := by
      have hf1 := hfeas 1
      rw [P1Problem.conEval_def, hnorm] at hf1
      have hmul : P.quadCoeff 1 * (-P.const 0 / P.quadCoeff 0) =
          -(P.quadCoeff 1 * (P.const 0 / P.quadCoeff 0)) := by ring
      linarith
    exact ⟨ha₁, hγ₁_eq, hb₁, hnorm, hlin⟩
  · rintro ⟨ha₁, _, hb₁, hnorm, hlin⟩
    have ha₁_ne : P.quadCoeff 0 ≠ 0 := ne_of_lt ha₁
    have hf₀ : P.conEval 0 xStar = 0 := by
      rw [P1Problem.conEval_def, hb₁, zero_dotProduct, add_zero, hnorm]
      field_simp [ha₁_ne]; ring
    have hf₁ : P.conEval 1 xStar ≤ 0 := by
      rw [P1Problem.conEval_def, hnorm]
      have hmul : P.quadCoeff 1 * (-P.const 0 / P.quadCoeff 0) =
          -(P.quadCoeff 1 * (P.const 0 / P.quadCoeff 0)) := by ring
      linarith
    refine ⟨fun k ↦ ?_, le_of_eq hw_sum.symm, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
    · fin_cases k <;> [exact le_of_lt hγ₁; simp]
    · fin_cases k <;> [exact le_of_eq hf₀; exact hf₁]
    · fin_cases k
      · change γ₁ * P.conEval 0 xStar = 0; rw [hf₀, mul_zero]
      · simp
    · rw [hw_sum, zero_smul, neg_zero]
      simp [Fin.sum_univ_two, hb₁]

/-- One active constraint, singular dual case `w = 0`:
for a 2-constraint `P1Problem` with `z = 0`, if `a₁ < 0`, `b₁ = 0`, and `xStar` satisfies
`x* ⬝ᵥ x* = -c₁ / a₁` and `b₂ᵀ x* ≤ a₂ c₁ / a₁ - c₂`, then with `γ₁ = -1 / (2 a₁) > 0` and
`γ₂ = 0`, `(xStar, γ)` is a KKT point and hence `xStar` is a global minimizer of `(P1)`. -/
theorem p1_one_active_w_zero (P : P1Problem n (Fin 2)) (hz : P.center = 0)
    (ha₁ : P.quadCoeff 0 < 0) (hb₁ : P.lin 0 = 0) {xStar : n → ℝ}
    (hnorm : xStar ⬝ᵥ xStar = -P.const 0 / P.quadCoeff 0)
    (hlin : P.lin 1 ⬝ᵥ xStar ≤ P.quadCoeff 1 * (P.const 0 / P.quadCoeff 0) - P.const 1) :
    P.IsKKTZeroCenter xStar ![-1 / (2 * P.quadCoeff 0), 0] ∧ P.IsGlobalMin xStar := by
  let γ₁ : ℝ := -1 / (2 * P.quadCoeff 0)
  have ha₁_ne : P.quadCoeff 0 ≠ 0 := ne_of_lt ha₁
  have hγ₁_pos : 0 < γ₁ := div_pos_of_neg_of_neg (by norm_num) (by linarith)
  have hw0 : 1 + 2 * γ₁ * P.quadCoeff 0 = 0 := by dsimp [γ₁]; field_simp [ha₁_ne]; ring
  have hkkt0 : P.IsKKTZeroCenter xStar ![γ₁, 0] :=
    (p1_isKKTZeroCenter_single_w_zero_iff P xStar hγ₁_pos hw0).mpr
      ⟨ha₁, rfl, hb₁, hnorm, hlin⟩
  exact ⟨hkkt0, P.isGlobalMin_of_isKKT ((P.isKKTZeroCenter_iff_isKKT hz xStar _).mp hkkt0)⟩

/-- Sphere–halfspace feasibility via the least-squares solution:
for `b₂ ∈ ℝⁿ` (`b₂ ≠ 0`), `r ≥ 0`, and scalar `α`, if the minimum-norm solution
`x̄ = (α / (b₂ ⬝ᵥ b₂)) • b₂` of `b₂ᵀ x = α` satisfies `‖x̄‖² ≤ r`, then whenever
`2 ≤ Fintype.card n` there exists `x* ∈ ℝⁿ` with `x* ⬝ᵥ x* = r` and `b₂ ⬝ᵥ x* = α`
(in particular `b₂ ⬝ᵥ x* ≤ α`). -/
theorem exists_solution_w0_system_of_le (hdim : 2 ≤ Fintype.card n) (b₂ : n → ℝ) (hb₂ : b₂ ≠ 0)
    {r α : ℝ} (hnorm : ((α / (b₂ ⬝ᵥ b₂)) • b₂) ⬝ᵥ ((α / (b₂ ⬝ᵥ b₂)) • b₂) ≤ r) :
    ∃ xStar : n → ℝ, xStar ⬝ᵥ xStar = r ∧ b₂ ⬝ᵥ xStar = α := by
  classical
  have hb₂_pos : 0 < b₂ ⬝ᵥ b₂ := dotProduct_self_pos_of_ne_zero hb₂
  let xBar : n → ℝ := (α / (b₂ ⬝ᵥ b₂)) • b₂
  have hxBar_dot : b₂ ⬝ᵥ xBar = α := by
    simp only [xBar, dotProduct_smul, smul_eq_mul]
    field_simp [ne_of_gt hb₂_pos]
  let φ : (n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ b₂ ⬝ᵥ v
      map_add' := fun u v ↦ dotProduct_add b₂ u v
      map_smul' := fun s v ↦ by simp [dotProduct_smul] }
  have hlt : Module.finrank ℝ (LinearMap.range φ) < Module.finrank ℝ (n → ℝ) := by
    calc Module.finrank ℝ (LinearMap.range φ)
        ≤ Module.finrank ℝ ℝ := Submodule.finrank_le (LinearMap.range φ)
      _ = 1 := Module.finrank_self ℝ
      _ < Fintype.card n := by omega
      _ = Module.finrank ℝ (n → ℝ) := (Module.finrank_fintype_fun_eq_card ℝ).symm
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker φ) := by omega
  have hne_bot : LinearMap.ker φ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos; exact lt_irrefl 0 hker_pos
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hu_orth : b₂ ⬝ᵥ u = 0 := LinearMap.mem_ker.mp hu_mem
  have hu_pos : 0 < u ⬝ᵥ u := dotProduct_self_pos_of_ne_zero hu_ne
  have hxBar_orth : xBar ⬝ᵥ u = 0 := by
    simp only [xBar, smul_dotProduct, smul_eq_mul, hu_orth, mul_zero]
  let t : ℝ := Real.sqrt ((r - xBar ⬝ᵥ xBar) / (u ⬝ᵥ u))
  have ht_sq : t ^ 2 = (r - xBar ⬝ᵥ xBar) / (u ⬝ᵥ u) := by
    dsimp [t]; exact Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hnorm) hu_pos.le)
  refine ⟨xBar + t • u, ?_, ?_⟩
  · have hcomm : u ⬝ᵥ xBar = xBar ⬝ᵥ u := dotProduct_comm u xBar
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hcomm, hxBar_orth, mul_zero, add_zero, zero_add]
    have ht_mul : t * (t * (u ⬝ᵥ u)) = r - xBar ⬝ᵥ xBar := by
      have h1 : t * (t * (u ⬝ᵥ u)) = t ^ 2 * (u ⬝ᵥ u) := by ring
      rw [h1, ht_sq, div_mul_cancel₀ _ (ne_of_gt hu_pos)]
    linarith
  · simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hu_orth, mul_zero, add_zero,
      hxBar_dot]

/-- Necessity of the least-squares norm bound for sphere–halfspace feasibility when `α ≤ 0` and
`b₂ ≠ 0`. -/
theorem norm_sq_leastSquares_le_of_sphere_halfspace_nonpos (b₂ : n → ℝ) (hb₂ : b₂ ≠ 0)
    {r α : ℝ} (hα : α ≤ 0) {xStar : n → ℝ} (hnorm : xStar ⬝ᵥ xStar = r)
    (hle : b₂ ⬝ᵥ xStar ≤ α) :
    ((α / (b₂ ⬝ᵥ b₂)) • b₂) ⬝ᵥ ((α / (b₂ ⬝ᵥ b₂)) • b₂) ≤ r := by
  have hb₂_pos : 0 < b₂ ⬝ᵥ b₂ := dotProduct_self_pos_of_ne_zero hb₂
  have hcs : (b₂ ⬝ᵥ xStar) ^ 2 ≤ (b₂ ⬝ᵥ b₂) * (xStar ⬝ᵥ xStar) := by
    let u : n → ℝ := (b₂ ⬝ᵥ b₂) • xStar - (b₂ ⬝ᵥ xStar) • b₂
    have hu : 0 ≤ u ⬝ᵥ u := dotProduct_self_star_nonneg u
    have hcomm : xStar ⬝ᵥ b₂ = b₂ ⬝ᵥ xStar := dotProduct_comm xStar b₂
    have huid : u ⬝ᵥ u = (b₂ ⬝ᵥ b₂) * ((b₂ ⬝ᵥ b₂) * (xStar ⬝ᵥ xStar) - (b₂ ⬝ᵥ xStar) ^ 2) := by
      simp only [u, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, hcomm]
      ring
    rw [huid] at hu
    nlinarith
  have hsq : α ^ 2 ≤ (b₂ ⬝ᵥ xStar) ^ 2 := by nlinarith
  have hdiv : α ^ 2 / (b₂ ⬝ᵥ b₂) ≤ r := by
    rw [div_le_iff₀ hb₂_pos]
    nlinarith [hnorm]
  have hlhs :
      ((α / (b₂ ⬝ᵥ b₂)) • b₂) ⬝ᵥ ((α / (b₂ ⬝ᵥ b₂)) • b₂) = α ^ 2 / (b₂ ⬝ᵥ b₂) := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp [ne_of_gt hb₂_pos]
  rwa [hlhs]

/-- Combined least-squares solvability and global optimality for the `w = 0` singular case. -/
theorem p1_one_active_w_zero_of_leastSquares (P : P1Problem n (Fin 2)) (hz : P.center = 0)
    (hdim : 2 ≤ Fintype.card n) (ha₁ : P.quadCoeff 0 < 0) (hb₁ : P.lin 0 = 0)
    (hb₂ : P.lin 1 ≠ 0)
    (hnorm :
      (((P.quadCoeff 1 * (P.const 0 / P.quadCoeff 0) - P.const 1) / (P.lin 1 ⬝ᵥ P.lin 1)) •
          P.lin 1) ⬝ᵥ
        (((P.quadCoeff 1 * (P.const 0 / P.quadCoeff 0) - P.const 1) / (P.lin 1 ⬝ᵥ P.lin 1)) •
          P.lin 1) ≤ -P.const 0 / P.quadCoeff 0) :
    ∃ xStar : n → ℝ,
      P.IsKKTZeroCenter xStar ![-1 / (2 * P.quadCoeff 0), 0] ∧ P.IsGlobalMin xStar := by
  obtain ⟨xStar, hx_norm, hx_dot⟩ :=
    exists_solution_w0_system_of_le hdim (P.lin 1) hb₂ hnorm
  exact ⟨xStar, p1_one_active_w_zero P hz ha₁ hb₁ hx_norm (le_of_eq hx_dot)⟩

/-- One active constraint, nonsingular dual case `w > 0`:
if `γ₁ ≥ 0`, `w = 1 + 2 γ₁ a₁ > 0`, `x* = (-γ₁ / w) b₁`,
`a₁ (γ₁² / w²) (b₁ ⬝ᵥ b₁) - (γ₁ / w) (b₁ ⬝ᵥ b₁) + c₁ = 0`, and `f₂(x*) ≤ 0`, then `(x*, ![γ₁, 0])`
satisfies `P.IsKKTZeroCenter` and hence `x*` is a global minimizer of `(P1)`. -/
theorem p1_one_active_w_pos (P : P1Problem n (Fin 2)) (hz : P.center = 0)
    {γ₁ : ℝ} (hγ₁ : 0 ≤ γ₁) (hw : 0 < 1 + 2 * γ₁ * P.quadCoeff 0)
    (hquad :
      P.quadCoeff 0 * (γ₁ ^ 2 / (1 + 2 * γ₁ * P.quadCoeff 0) ^ 2) * (P.lin 0 ⬝ᵥ P.lin 0) -
        (γ₁ / (1 + 2 * γ₁ * P.quadCoeff 0)) * (P.lin 0 ⬝ᵥ P.lin 0) + P.const 0 = 0)
    (hf₂ : P.conEval 1 ((-γ₁ / (1 + 2 * γ₁ * P.quadCoeff 0)) • P.lin 0) ≤ 0) :
    let w : ℝ := 1 + 2 * γ₁ * P.quadCoeff 0
    let xStar : n → ℝ := (-γ₁ / w) • P.lin 0
    P.IsKKTZeroCenter xStar ![γ₁, 0] ∧ P.IsGlobalMin xStar := by
  let w : ℝ := 1 + 2 * γ₁ * P.quadCoeff 0
  let xStar : n → ℝ := (-γ₁ / w) • P.lin 0
  let γ : Fin 2 → ℝ := ![γ₁, 0]
  have hw_ne : w ≠ 0 := ne_of_gt hw
  have hw_sum : 1 + 2 * ∑ k : Fin 2, γ k * P.quadCoeff k = w := by
    simp only [Fin.sum_univ_two, γ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, add_zero, w]
    ring
  have hf₀ : P.conEval 0 xStar = 0 := by
    rw [P1Problem.conEval_def]
    simp only [xStar, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hw2 : (-γ₁ / w) * (-γ₁ / w) = γ₁ ^ 2 / w ^ 2 := by
      rw [div_mul_div_comm, neg_mul_neg, ← sq, ← sq]
    have hbb : P.quadCoeff 0 * ((-γ₁ / w) * ((-γ₁ / w) * (P.lin 0 ⬝ᵥ P.lin 0))) +
          (-γ₁ / w) * (P.lin 0 ⬝ᵥ P.lin 0) + P.const 0 =
        P.quadCoeff 0 * (γ₁ ^ 2 / w ^ 2) * (P.lin 0 ⬝ᵥ P.lin 0) -
          (γ₁ / w) * (P.lin 0 ⬝ᵥ P.lin 0) + P.const 0 := by
      rw [← mul_assoc (-γ₁ / w), hw2]
      ring
    rw [hbb]
    exact hquad
  have hkkt0 : P.IsKKTZeroCenter xStar γ := by
    rw [P1Problem.isKKTZeroCenter_def]
    refine ⟨fun k ↦ ?_, hw_sum ▸ le_of_lt hw, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
    · fin_cases k
      · exact hγ₁
      · simp [γ]
    · fin_cases k
      · exact le_of_eq hf₀
      · exact hf₂
    · fin_cases k
      · change γ 0 * P.conEval 0 xStar = 0; rw [hf₀, mul_zero]
      · simp [γ]
    · rw [hw_sum]
      simp only [Fin.sum_univ_two, γ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_smul, add_zero, xStar]
      ext i
      simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      field_simp [hw_ne]
  exact ⟨hkkt0, P.isGlobalMin_of_isKKT ((P.isKKTZeroCenter_iff_isKKT hz xStar γ).mp hkkt0)⟩

/-- Exact equivalence clearing `w² = (1 + 2 γ₁ a₁)²` in the single-active-constraint equation
when `w ≠ 0`. -/
theorem p1_one_active_quadratic_roots_iff (a₁ : ℝ) (b₁ : n → ℝ) (c₁ γ₁ : ℝ)
    (hw : 1 + 2 * γ₁ * a₁ ≠ 0) :
    a₁ * (γ₁ ^ 2 / (1 + 2 * γ₁ * a₁) ^ 2) * (b₁ ⬝ᵥ b₁) -
        (γ₁ / (1 + 2 * γ₁ * a₁)) * (b₁ ⬝ᵥ b₁) + c₁ = 0 ↔
      a₁ * (4 * a₁ * c₁ - b₁ ⬝ᵥ b₁) * γ₁ ^ 2 + (4 * a₁ * c₁ - b₁ ⬝ᵥ b₁) * γ₁ + c₁ = 0 := by
  let w : ℝ := 1 + 2 * γ₁ * a₁
  have hw' : w ≠ 0 := hw
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw'
  have hident :
      a₁ * (γ₁ ^ 2 / w ^ 2) * (b₁ ⬝ᵥ b₁) - (γ₁ / w) * (b₁ ⬝ᵥ b₁) + c₁ =
        (a₁ * (4 * a₁ * c₁ - b₁ ⬝ᵥ b₁) * γ₁ ^ 2 +
          (4 * a₁ * c₁ - b₁ ⬝ᵥ b₁) * γ₁ + c₁) / w ^ 2 := by
    field_simp [hw']
    dsimp [w]
    ring
  change a₁ * (γ₁ ^ 2 / w ^ 2) * (b₁ ⬝ᵥ b₁) - (γ₁ / w) * (b₁ ⬝ᵥ b₁) + c₁ = 0 ↔ _
  rw [hident, div_eq_zero_iff]
  simp [hw2]

/-- Existence of two distinct real roots with `w ≠ 0` for the single-active-constraint equation
under `a₁ ≠ 0`, `b₁ ≠ 0`, and strict positive discriminant `0 < b₁ ⬝ᵥ b₁ - 4 a₁ c₁`. -/
theorem exists_one_active_distinct_roots_of_pos_discriminant (a₁ : ℝ) (b₁ : n → ℝ) (c₁ : ℝ)
    (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) (hdisc : 0 < b₁ ⬝ᵥ b₁ - 4 * a₁ * c₁) :
    ∃ γ₁₁ γ₁₂ : ℝ,
      γ₁₁ ≠ γ₁₂ ∧
      1 + 2 * γ₁₁ * a₁ ≠ 0 ∧
      1 + 2 * γ₁₂ * a₁ ≠ 0 ∧
      a₁ * (γ₁₁ ^ 2 / (1 + 2 * γ₁₁ * a₁) ^ 2) * (b₁ ⬝ᵥ b₁) -
        (γ₁₁ / (1 + 2 * γ₁₁ * a₁)) * (b₁ ⬝ᵥ b₁) + c₁ = 0 ∧
      a₁ * (γ₁₂ ^ 2 / (1 + 2 * γ₁₂ * a₁) ^ 2) * (b₁ ⬝ᵥ b₁) -
        (γ₁₂ / (1 + 2 * γ₁₂ * a₁)) * (b₁ ⬝ᵥ b₁) + c₁ = 0 := by
  have hbb_pos : 0 < b₁ ⬝ᵥ b₁ := dotProduct_self_pos_of_ne_zero hb₁
  let D : ℝ := b₁ ⬝ᵥ b₁ - 4 * a₁ * c₁
  let s : ℝ := Real.sqrt (b₁ ⬝ᵥ b₁ / D)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hbb_pos hdisc)
  have hs_sq : s ^ 2 = b₁ ⬝ᵥ b₁ / D := Real.sq_sqrt (div_pos hbb_pos hdisc).le
  let γ₁₁ : ℝ := (-1 + s) / (2 * a₁)
  let γ₁₂ : ℝ := (-1 - s) / (2 * a₁)
  have hw₁ : 1 + 2 * γ₁₁ * a₁ = s := by dsimp [γ₁₁]; field_simp [ha₁]; ring
  have hw₂ : 1 + 2 * γ₁₂ * a₁ = -s := by dsimp [γ₁₂]; field_simp [ha₁]; ring
  have hw₁_ne : 1 + 2 * γ₁₁ * a₁ ≠ 0 := by rw [hw₁]; exact hs_pos.ne'
  have hw₂_ne : 1 + 2 * γ₁₂ * a₁ ≠ 0 := by rw [hw₂]; exact neg_ne_zero.mpr hs_pos.ne'
  have hne : γ₁₁ ≠ γ₁₂ := fun h ↦ by
    have hmul := congrArg ((2 * a₁) * ·) h
    have h1 : (2 * a₁) * γ₁₁ = -1 + s := by dsimp [γ₁₁]; field_simp [ha₁]
    have h2 : (2 * a₁) * γ₁₂ = -1 - s := by dsimp [γ₁₂]; field_simp [ha₁]
    linarith
  have hsolve : ∀ r : ℝ, r ^ 2 = b₁ ⬝ᵥ b₁ / D →
      a₁ * (4 * a₁ * c₁ - b₁ ⬝ᵥ b₁) * ((-1 + r) / (2 * a₁)) ^ 2 +
        (4 * a₁ * c₁ - b₁ ⬝ᵥ b₁) * ((-1 + r) / (2 * a₁)) + c₁ = 0 := by
    intro r hr_sq
    have hr_mul : r ^ 2 * D = b₁ ⬝ᵥ b₁ := by rw [hr_sq, div_mul_cancel₀ _ hdisc.ne']
    have hD_eq : 4 * a₁ * c₁ - b₁ ⬝ᵥ b₁ = -D := by dsimp [D]; ring
    have hident :
        a₁ * (-D) * ((-1 + r) / (2 * a₁)) ^ 2 + (-D) * ((-1 + r) / (2 * a₁)) + c₁ =
          (4 * a₁ * c₁ + D - r ^ 2 * D) / (4 * a₁) := by
      field_simp [ha₁]; ring
    have hnum : 4 * a₁ * c₁ + D - r ^ 2 * D = 0 := by
      have hD_def : D = b₁ ⬝ᵥ b₁ - 4 * a₁ * c₁ := rfl
      linarith
    rw [hD_eq, hident, hnum, zero_div]
  refine ⟨γ₁₁, γ₁₂, hne, hw₁_ne, hw₂_ne, ?_, ?_⟩
  · exact (p1_one_active_quadratic_roots_iff a₁ b₁ c₁ γ₁₁ hw₁_ne).mpr (hsolve s hs_sq)
  · have hneg_sq : (-s) ^ 2 = b₁ ⬝ᵥ b₁ / D := by simpa using hs_sq
    have hγ₂_eq : γ₁₂ = (-1 + (-s)) / (2 * a₁) := by dsimp [γ₁₂]; ring
    rw [p1_one_active_quadratic_roots_iff a₁ b₁ c₁ γ₁₂ hw₂_ne, hγ₂_eq]
    exact hsolve (-s) hneg_sq

/-- Concrete counterexample showing that zero discriminant `b₁ ⬝ᵥ b₁ - 4 a₁ c₁ = 0 ≥ 0` does not
yield a root with `w = 1 + 2 γ₁ a₁ ≠ 0` for the single-active-constraint equation. -/
theorem exists_one_active_zero_discriminant_no_root :
    ∃ (a₁ : ℝ) (b₁ : Fin 4 → ℝ) (c₁ : ℝ),
      a₁ ≠ 0 ∧ b₁ ≠ 0 ∧ 0 < c₁ ∧
      0 ≤ b₁ ⬝ᵥ b₁ - 4 * a₁ * c₁ ∧
      b₁ ⬝ᵥ b₁ - 4 * a₁ * c₁ = 0 ∧
      ∀ γ₁ : ℝ, 1 + 2 * γ₁ * a₁ ≠ 0 →
        a₁ * (γ₁ ^ 2 / (1 + 2 * γ₁ * a₁) ^ 2) * (b₁ ⬝ᵥ b₁) -
          (γ₁ / (1 + 2 * γ₁ * a₁)) * (b₁ ⬝ᵥ b₁) + c₁ ≠ 0 := by
  let b₁ : Fin 4 → ℝ := ![2, 0, 0, 0]
  have hb₁_ne : b₁ ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0
    simp [b₁] at h0
  have hbb₁ : b₁ ⬝ᵥ b₁ = 4 := by
    simp [b₁, dotProduct, Fin.sum_univ_four]
    norm_num
  refine ⟨1, b₁, 1, one_ne_zero, hb₁_ne, one_pos, ?_, ?_, fun γ₁ hw heq ↦ ?_⟩
  · rw [hbb₁]; norm_num
  · rw [hbb₁]; norm_num
  · rw [p1_one_active_quadratic_roots_iff 1 b₁ 1 γ₁ hw, hbb₁] at heq
    norm_num at heq

/-- One active constraint, linear first constraint `a₁ = 0` (repaired multiplier formula):
when `a₁ = 0` and `b₁ ≠ 0` with `c₁ ≥ 0`, setting `γ₁ = c₁ / (b₁ ⬝ᵥ b₁) ≥ 0` solves `w = 1` and
`c₁ = γ₁ (b₁ ⬝ᵥ b₁)`, so if `f₂(-γ₁ • b₁) ≤ 0`, `x* = -γ₁ • b₁` is a global minimizer. -/
theorem p1_one_active_w_pos_of_quadCoeff_zero (P : P1Problem n (Fin 2)) (hz : P.center = 0)
    (ha₁ : P.quadCoeff 0 = 0) (hb₁ : P.lin 0 ≠ 0) (hc₁ : 0 ≤ P.const 0)
    (hf₂ : P.conEval 1 ((-(P.const 0 / (P.lin 0 ⬝ᵥ P.lin 0))) • P.lin 0) ≤ 0) :
    let γ₁ : ℝ := P.const 0 / (P.lin 0 ⬝ᵥ P.lin 0)
    let xStar : n → ℝ := (-γ₁) • P.lin 0
    P.IsKKTZeroCenter xStar ![γ₁, 0] ∧ P.IsGlobalMin xStar := by
  let γ₁ : ℝ := P.const 0 / (P.lin 0 ⬝ᵥ P.lin 0)
  have hbb_pos : 0 < P.lin 0 ⬝ᵥ P.lin 0 := dotProduct_self_pos_of_ne_zero hb₁
  have hw1 : 1 + 2 * γ₁ * P.quadCoeff 0 = 1 := by simp [ha₁]
  have hquad :
      P.quadCoeff 0 * (γ₁ ^ 2 / (1 + 2 * γ₁ * P.quadCoeff 0) ^ 2) * (P.lin 0 ⬝ᵥ P.lin 0) -
        (γ₁ / (1 + 2 * γ₁ * P.quadCoeff 0)) * (P.lin 0 ⬝ᵥ P.lin 0) + P.const 0 = 0 := by
    rw [hw1, ha₁, zero_mul, zero_mul, zero_sub, div_one]
    dsimp [γ₁]
    rw [div_mul_cancel₀ _ (ne_of_gt hbb_pos), neg_add_cancel]
  have hf₂' : P.conEval 1 ((-γ₁ / (1 + 2 * γ₁ * P.quadCoeff 0)) • P.lin 0) ≤ 0 := by
    rwa [hw1, div_one]
  have hres := p1_one_active_w_pos P hz (div_nonneg hc₁ hbb_pos.le) (by linarith) hquad hf₂'
  dsimp at hres
  rw [hw1, div_one] at hres
  exact hres

/-- Nonexistence of a positive multiplier `γ₁ > 0` in the linear case `a₁ = 0` when `b₁ ≠ 0` and
`c₁ ≤ 0`: neither `\eqref{one-active}` (at `a₁ = 0`) nor `\eqref{one-active1}` admits a solution
`γ₁ > 0`. -/
theorem no_pos_one_active_of_quadCoeff_zero_of_const_nonpos (b₁ : n → ℝ) (c₁ : ℝ)
    (hb₁ : b₁ ≠ 0) (hc₁ : c₁ ≤ 0) :
    (¬ ∃ γ₁ : ℝ, 0 < γ₁ ∧
      0 * (γ₁ ^ 2 / (1 + 2 * γ₁ * 0) ^ 2) * (b₁ ⬝ᵥ b₁) -
        (γ₁ / (1 + 2 * γ₁ * 0)) * (b₁ ⬝ᵥ b₁) + c₁ = 0) ∧
      (¬ ∃ γ₁ : ℝ, 0 < γ₁ ∧ c₁ = γ₁ * (b₁ ⬝ᵥ b₁)) := by
  have hbb_pos : 0 < b₁ ⬝ᵥ b₁ := dotProduct_self_pos_of_ne_zero hb₁
  refine ⟨?_, ?_⟩
  · rintro ⟨γ₁, hγ₁, heq⟩
    have hw : (1 : ℝ) + 2 * γ₁ * 0 = 1 := by ring
    rw [hw, zero_mul, zero_mul, zero_sub, div_one] at heq
    nlinarith
  · rintro ⟨γ₁, hγ₁, heq⟩
    nlinarith

/-- Counterexample to the inverted formula `γ₁ = b₁ᵀ b₁ / c₁` in the linear `a₁ = 0` case:
for `n = 4, m = 2` with `z = 0`, `a₁ = 0, b₁ = (2, 0, 0, 0), c₁ = 1` and
`a₂ = 1, b₂ = (0, 1, 0, 0), c₂ = -1` (Slater holds at `(-3/4, 0, 0, 0)` and `0` is infeasible),
`γ₁ = c₁ / ‖b₁‖² = 1/4` gives the unique global minimizer `x* = (-1/2, 0, 0, 0)` satisfying
`f₁(x*) = 0`, whereas the written formula `γ₁' = ‖b₁‖² / c₁ = 4` produces `x' = (-8, 0, 0, 0)`
which violates `f₁(x') = 0` and `f₂(x') ≤ 0`. -/
theorem exists_one_active_linear_paper_counterexample :
    ∃ (P : P1Problem (Fin 4) (Fin 2)) (xStar : Fin 4 → ℝ),
      P.center = 0 ∧
      P.quadCoeff 0 = 0 ∧
      0 < P.const 0 ∧
      ¬ P.IsFeasible 0 ∧
      P.HasSlater ∧
      P.IsGlobalMin xStar ∧
      (let γPaper := (P.lin 0 ⬝ᵥ P.lin 0) / P.const 0
       let xPaper := (-γPaper / (1 + 2 * γPaper * P.quadCoeff 0)) • P.lin 0
       P.conEval 0 xPaper ≠ 0 ∧ ¬ P.IsFeasible xPaper) := by
  let b₁ : Fin 4 → ℝ := ![2, 0, 0, 0]
  let b₂ : Fin 4 → ℝ := ![0, 1, 0, 0]
  let P : P1Problem (Fin 4) (Fin 2) :=
    { center := 0
      quadCoeff := ![0, 1]
      lin := ![b₁, b₂]
      const := ![1, -1] }
  have h0_infeas : ¬ P.IsFeasible 0 :=
    isFeasible_zero_not_of_pos P 0 (by simp [P])
  have hSlater : P.HasSlater := hasSlater_fin4_of_witness P ![-3 / 4, 0, 0, 0]
    (by simp [P, b₁, P1Problem.conEval_def, dotProduct, Fin.sum_univ_four]; norm_num)
    (by simp [P, b₂, P1Problem.conEval_def, dotProduct, Fin.sum_univ_four]; norm_num)
  have hb₁_ne : P.lin 0 ≠ 0 := fun h ↦ by
    have := congr_fun h 0
    simp [P, b₁] at this
  have hbb₁ : b₁ ⬝ᵥ b₁ = 4 := by
    simp [b₁, dotProduct, Fin.sum_univ_four]; norm_num
  have hf₂ : P.conEval 1 ((-(P.const 0 / (P.lin 0 ⬝ᵥ P.lin 0))) • P.lin 0) ≤ 0 := by
    simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, P1Problem.conEval_def,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have h12 : b₂ ⬝ᵥ b₁ = 0 := by simp [b₁, b₂, dotProduct, Fin.sum_univ_four]
    rw [hbb₁, h12]
    norm_num
  have hres := p1_one_active_w_pos_of_quadCoeff_zero P rfl (by simp [P]) hb₁_ne
    (by simp [P]) hf₂
  refine ⟨P, _, rfl, by simp [P], by simp [P], h0_infeas, hSlater, hres.2, ?_⟩
  have hxp : (-(P.lin 0 ⬝ᵥ P.lin 0 / P.const 0) /
      (1 + 2 * (P.lin 0 ⬝ᵥ P.lin 0 / P.const 0) * P.quadCoeff 0)) • P.lin 0 = (-4 : ℝ) • b₁ := by
    simp [P, hbb₁]
  have hpaper_eval : P.conEval 0 ((-4 : ℝ) • b₁) = -15 := by
    simp [P, P1Problem.conEval_def, dotProduct_smul, smul_dotProduct, smul_eq_mul, hbb₁]
    norm_num
  have hpaper_f2 : P.conEval 1 ((-4 : ℝ) • b₁) = 63 := by
    have h12 : b₂ ⬝ᵥ b₁ = 0 := by simp [b₁, b₂, dotProduct, Fin.sum_univ_four]
    simp [P, P1Problem.conEval_def, dotProduct_smul, smul_dotProduct, smul_eq_mul, hbb₁, h12]
    norm_num
  change P.conEval 0 _ ≠ 0 ∧ ¬ P.IsFeasible _
  rw [hxp]
  refine ⟨by rw [hpaper_eval]; norm_num, fun hfeas ↦ ?_⟩
  have h1 := hfeas 1
  rw [hpaper_f2] at h1
  norm_num at h1

/-- Unconditional non-degenerate witness on `Fin 4` for the singular `w = 0` single-active
KKT case. -/
theorem exists_one_active_w_zero_witness :
    ∃ (P : P1Problem (Fin 4) (Fin 2)) (xStar : Fin 4 → ℝ) (γ₁ : ℝ),
      P.center = 0 ∧
      0 < γ₁ ∧
      1 + 2 * γ₁ * P.quadCoeff 0 = 0 ∧
      xStar ≠ 0 ∧
      ¬ P.IsFeasible 0 ∧
      P.HasSlater ∧
      P.IsKKTZeroCenter xStar ![γ₁, 0] ∧
      P.IsGlobalMin xStar := by
  let b₂ : Fin 4 → ℝ := ![2, 0, 0, 0]
  let P : P1Problem (Fin 4) (Fin 2) :=
    { center := 0
      quadCoeff := ![-1, 1]
      lin := ![0, b₂]
      const := ![1, 0] }
  let xStar : Fin 4 → ℝ := ![-1, 0, 0, 0]
  have hx_ne : xStar ≠ 0 := fun h ↦ by have h0 := congr_fun h 0; simp [xStar] at h0
  have h0_infeas : ¬ P.IsFeasible 0 := isFeasible_zero_not_of_pos P 0 (by simp [P])
  have hSlater : P.HasSlater := hasSlater_fin4_of_witness P ![-3 / 2, 0, 0, 0]
    (by simp [P, P1Problem.conEval_def, dotProduct, Fin.sum_univ_four]; norm_num)
    (by simp [P, b₂, P1Problem.conEval_def, dotProduct, Fin.sum_univ_four]; norm_num)
  have hnorm : xStar ⬝ᵥ xStar = -P.const 0 / P.quadCoeff 0 := by
    simp [P, xStar, dotProduct, Fin.sum_univ_four]
  have hlin : P.lin 1 ⬝ᵥ xStar ≤ P.quadCoeff 1 * (P.const 0 / P.quadCoeff 0) - P.const 1 := by
    simp [P, b₂, xStar, dotProduct, Fin.sum_univ_four]
  have hres := p1_one_active_w_zero P rfl (by simp [P]) (by simp [P]) hnorm hlin
  exact ⟨P, xStar, -1 / (2 * P.quadCoeff 0), rfl, by simp [P], by simp [P], hx_ne,
    h0_infeas, hSlater, hres.1, hres.2⟩

/-- Unconditional non-degenerate witness on `Fin 4` for the nonsingular `w > 0` single-active
KKT case with `a₁ ≠ 0`. -/
theorem exists_one_active_w_pos_witness :
    ∃ (P : P1Problem (Fin 4) (Fin 2)) (xStar : Fin 4 → ℝ) (γ₁ : ℝ),
      P.center = 0 ∧
      P.quadCoeff 0 ≠ 0 ∧
      0 < γ₁ ∧
      0 < 1 + 2 * γ₁ * P.quadCoeff 0 ∧
      xStar ≠ 0 ∧
      ¬ P.IsFeasible 0 ∧
      P.HasSlater ∧
      P.IsKKTZeroCenter xStar ![γ₁, 0] ∧
      P.IsGlobalMin xStar := by
  let b₁ : Fin 4 → ℝ := ![2, 0, 0, 0]
  let b₂ : Fin 4 → ℝ := ![0, 1, 0, 0]
  let P : P1Problem (Fin 4) (Fin 2) :=
    { center := 0, quadCoeff := ![1, 1], lin := ![b₁, b₂], const := ![3 / 4, -2] }
  let γ₁ : ℝ := 1 / 2
  have h0_infeas : ¬ P.IsFeasible 0 := isFeasible_zero_not_of_pos P 0 (by simp [P])
  have hSlater : P.HasSlater := hasSlater_fin4_of_witness P ![-1, 0, 0, 0]
    (by simp [P, b₁, P1Problem.conEval_def, dotProduct, Fin.sum_univ_four]; norm_num)
    (by simp [P, b₂, P1Problem.conEval_def, dotProduct, Fin.sum_univ_four])
  have hbb₁ : b₁ ⬝ᵥ b₁ = 4 := by simp [b₁, dotProduct, Fin.sum_univ_four]; norm_num
  have h12 : b₂ ⬝ᵥ b₁ = 0 := by simp [b₁, b₂, dotProduct, Fin.sum_univ_four]
  have hw_pos : 0 < 1 + 2 * γ₁ * P.quadCoeff 0 := by simp [P, γ₁]
  have hquad :
      P.quadCoeff 0 * (γ₁ ^ 2 / (1 + 2 * γ₁ * P.quadCoeff 0) ^ 2) * (P.lin 0 ⬝ᵥ P.lin 0) -
        (γ₁ / (1 + 2 * γ₁ * P.quadCoeff 0)) * (P.lin 0 ⬝ᵥ P.lin 0) + P.const 0 = 0 := by
    simp only [P, γ₁, Matrix.cons_val_zero, hbb₁]
    norm_num
  have hf₂ : P.conEval 1 ((-γ₁ / (1 + 2 * γ₁ * P.quadCoeff 0)) • P.lin 0) ≤ 0 := by
    simp only [P, γ₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      P1Problem.conEval_def, dotProduct_smul, smul_dotProduct, smul_eq_mul, hbb₁, h12]
    norm_num
  have hres := p1_one_active_w_pos P rfl (by norm_num [γ₁]) hw_pos hquad hf₂
  have hx_ne : (-γ₁ / (1 + 2 * γ₁ * P.quadCoeff 0)) • P.lin 0 ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0
    simp [P, γ₁, b₁] at h0
  exact ⟨P, _, γ₁, rfl, by simp [P], by norm_num [γ₁], hw_pos, hx_ne, h0_infeas, hSlater,
    hres.1, hres.2⟩

/-- Witness on `Fin 4` for the `α > 0` nuance in Remark 7 (`\eqref{w01consyst}`):
with `z = 0`, `a₁ = -1`, `b₁ = 0`, `c₁ = 1`, `a₂ = 0`, `b₂ = ![1, 0, 0, 0]`, and `c₂ = -2`,
the origin `0` is infeasible (`f₁(0) = 1 > 0`), Slater's condition holds at `![-2, 0, 0, 0]`,
`α = a₂ (c₁ / a₁) - c₂ = 2 > 0`, and `x* = ![1, 0, 0, 0]` solves `\eqref{w01consyst}` and is a
KKT global minimizer, yet the minimum-norm point `x̄ = (α / ‖b₂‖²) b₂ = ![2, 0, 0, 0]` of
`b₂ᵀ x = α` satisfies `‖x̄‖² = 4 > 1 = -c₁ / a₁` (and no point of `b₂ᵀ x = α` meets the sphere
`‖x‖² = -c₁ / a₁`, showing why `α ≤ 0` is needed in
`norm_sq_leastSquares_le_of_sphere_halfspace_nonpos`). -/
theorem exists_w0_system_feasible_hyperplane_disjoint_pos :
    ∃ (P : P1Problem (Fin 4) (Fin 2)) (xStar : Fin 4 → ℝ),
      let α : ℝ := P.quadCoeff 1 * (P.const 0 / P.quadCoeff 0) - P.const 1
      let xBar : Fin 4 → ℝ := (α / (P.lin 1 ⬝ᵥ P.lin 1)) • P.lin 1
      P.center = 0 ∧
      P.quadCoeff 0 < 0 ∧
      P.lin 0 = 0 ∧
      P.lin 1 ≠ 0 ∧
      ¬ P.IsFeasible 0 ∧
      P.HasSlater ∧
      0 < α ∧
      xStar ⬝ᵥ xStar = -P.const 0 / P.quadCoeff 0 ∧
      P.lin 1 ⬝ᵥ xStar ≤ α ∧
      P.IsKKTZeroCenter xStar ![-1 / (2 * P.quadCoeff 0), 0] ∧
      P.IsGlobalMin xStar ∧
      -P.const 0 / P.quadCoeff 0 < xBar ⬝ᵥ xBar ∧
      ∀ x : Fin 4 → ℝ, P.lin 1 ⬝ᵥ x = α → x ⬝ᵥ x ≠ -P.const 0 / P.quadCoeff 0 := by
  let b₂ : Fin 4 → ℝ := ![1, 0, 0, 0]
  let P : P1Problem (Fin 4) (Fin 2) :=
    { center := 0
      quadCoeff := ![-1, 0]
      lin := ![0, b₂]
      const := ![1, -2] }
  let xStar : Fin 4 → ℝ := ![1, 0, 0, 0]
  have hb₂_ne : P.lin 1 ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0
    simp [P, b₂] at h0
  have h0_infeas : ¬ P.IsFeasible 0 := isFeasible_zero_not_of_pos P 0 (by simp [P])
  have hSlater : P.HasSlater := hasSlater_fin4_of_witness P ![-2, 0, 0, 0]
    (by simp [P, P1Problem.conEval_def, dotProduct, Fin.sum_univ_four]; norm_num)
    (by simp [P, b₂, P1Problem.conEval_def, dotProduct, Fin.sum_univ_four])
  have hnorm : xStar ⬝ᵥ xStar = -P.const 0 / P.quadCoeff 0 := by
    simp [P, xStar, dotProduct, Fin.sum_univ_four]
  have hlin : P.lin 1 ⬝ᵥ xStar ≤ P.quadCoeff 1 * (P.const 0 / P.quadCoeff 0) - P.const 1 := by
    simp [P, b₂, xStar, dotProduct, Fin.sum_univ_four]
  have hres := p1_one_active_w_zero P rfl (by simp [P]) (by simp [P]) hnorm hlin
  refine ⟨P, xStar, ?_⟩
  dsimp only
  refine ⟨rfl, by simp [P], by simp [P], hb₂_ne, h0_infeas, hSlater,
    by simp [P], hnorm, hlin, hres.1, hres.2, ?_, ?_⟩
  · simp [P, b₂, dotProduct, Fin.sum_univ_four]
    norm_num
  · intro x hx heq
    have h0 : x 0 = 2 := by
      have hx' : x 0 = 2 := by
        simpa [P, b₂, dotProduct, Fin.sum_univ_four] using hx
      exact hx'
    have heq' : x 0 * x 0 + (x 1 * x 1 + (x 2 * x 2 + x 3 * x 3)) = 1 := by
      simpa [P, dotProduct, Fin.sum_univ_four, add_assoc] using heq
    have hsq : x 0 * x 0 = 4 := by rw [h0]; norm_num
    have h1 : 0 ≤ x 1 * x 1 := mul_self_nonneg (x 1)
    have h2 : 0 ≤ x 2 * x 2 := mul_self_nonneg (x 2)
    have h3 : 0 ≤ x 3 * x 3 := mul_self_nonneg (x 3)
    linarith

end OneActive

end Papers.arxiv_2206_00618
