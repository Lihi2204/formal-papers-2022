module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Othmane El Moize, Zouhaïr Mouayn, Khalid
   Ahbli, "$q$-deformed coherent states associated with the sequence $x_n^{q,\alpha }=(1+\alpha
   q^{n-1})[n]_q$", arXiv:2212.13601 (v1), https://arxiv.org/abs/2212.13601. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2212_13601.CoherentStates

/-!
# Shift, Position, and Momentum Operators on Fock Space

Formalization of the generalized annihilation, creation, position, and momentum operators from
Section 3 (--, Eqs. (232)--(247)) of El Moize, Mouayn,
and Ahbli (`arXiv:2212.13601v1`):

1. **Shift operators (`annihilationOp`, `creationOp`)**: bounded linear operators $a, a^* \in
   \mathcal{B}(\mathcal{H})$ defined on the orthonormal basis $\{\varphi_n^{(q)}\}_{n=0}^\infty$
   by $a\varphi_0^{(q)} = 0$, $a\varphi_n^{(q)} = \sqrt{2x_n^{q,\alpha}}\,\varphi_{n-1}^{(q)}$
   ($n \ge 1$), and $a^*\varphi_n^{(q)} = \sqrt{2x_{n+1}^{q,\alpha}}\,\varphi_{n+1}^{(q)}$.
2. **Position and momentum operators (`positionOp`, `momentumOp`)**:
   $Q = \frac{1}{\sqrt{2}}(a + a^*)$ and $P = \frac{1}{i\sqrt{2}}(a - a^*)$, satisfying the
   three-term action $Q\varphi_n^{(q)} = \sqrt{x_n^{q,\alpha}}\,\varphi_{n-1}^{(q)} +
   \sqrt{x_{n+1}^{q,\alpha}}\,\varphi_{n+1}^{(q)}$ (`positionOp_apply_basis_succ`) and
   self-adjointness `isSelfAdjoint_positionOp`.

## Main declarations

* `Papers.arxiv_2212_13601.annihilationOp`, `Papers.arxiv_2212_13601.creationOp`.
* `Papers.arxiv_2212_13601.positionOp`, `Papers.arxiv_2212_13601.momentumOp`.
* `Papers.arxiv_2212_13601.positionOp_apply_basis_zero`,
  `Papers.arxiv_2212_13601.positionOp_apply_basis_succ`,
  `Papers.arxiv_2212_13601.isSelfAdjoint_positionOp`.
-/

@[expose] public section

namespace Papers.arxiv_2212_13601

open scoped ENNReal InnerProductSpace

/-! ### Bounded weighted shift operators on $\ell^2(\mathbb{N})$ -/

section ShiftOperators

/-- Weighted left-shift sequence $x \mapsto (w_{n+1} x_{n+1})_{n \ge 0}$. -/
noncomputable def shiftLeftSeq (w : ℕ → ℝ) (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) : ℂ :=
  (w (n + 1) : ℂ) * x (n + 1)

/-- Weighted right-shift sequence $x \mapsto (0, w_1 x_0, w_2 x_1, \dots)$. -/
noncomputable def shiftRightSeq (w : ℕ → ℝ) (x : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ
  | 0 => 0
  | n + 1 => (w (n + 1) : ℂ) * x n

private lemma norm_lp_sq_eq_tsum (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
  rw [← Real.rpow_natCast, show ((2 : ℕ) : ℝ) = (2 : ℝ≥0∞).toReal by norm_num,
    lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x]
  simp

private lemma summable_norm_lp_sq (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Summable fun n : ℕ ↦ ‖x n‖ ^ 2 := by
  have hm := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp x.2
  simpa using hm

theorem memℓp_shiftLeftSeq {w : ℕ → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hw : ∀ n, |w n| ≤ C)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (shiftLeftSeq w x) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hs : Summable fun n : ℕ ↦ C ^ 2 * ‖x (n + 1)‖ ^ 2 :=
    ((summable_nat_add_iff 1).mpr (summable_norm_lp_sq x)).mul_left (C ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hs
  rw [shiftLeftSeq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  have hsq : |w (n + 1)| ^ 2 ≤ C ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg hC0]; exact hw (n + 1))
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

theorem memℓp_shiftRightSeq {w : ℕ → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hw : ∀ n, |w n| ≤ C)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (shiftRightSeq w x) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine (summable_nat_add_iff 1).mp ?_
  have hs : Summable fun n : ℕ ↦ C ^ 2 * ‖x n‖ ^ 2 := (summable_norm_lp_sq x).mul_left (C ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hs
  simp only [shiftRightSeq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  have hsq : |w (n + 1)| ^ 2 ≤ C ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg hC0]; exact hw (n + 1))
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Bounded weighted left-shift operator on $\ell^2(\mathbb{N})$. -/
noncomputable def shiftLeftLp {w : ℕ → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hw : ∀ n, |w n| ≤ C) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨shiftLeftSeq w x, memℓp_shiftLeftSeq hC0 hw x⟩
      map_add' := fun x y ↦ by
        ext n
        change shiftLeftSeq w (x + y) n = shiftLeftSeq w x n + shiftLeftSeq w y n
        simp [shiftLeftSeq, mul_add]
      map_smul' := fun c x ↦ by
        ext n
        change shiftLeftSeq w (c • x) n = c * shiftLeftSeq w x n
        simp [shiftLeftSeq]; ring }
    C
    (fun x ↦ by
      change ‖(⟨shiftLeftSeq w x, memℓp_shiftLeftSeq hC0 hw x⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖ ≤ C * ‖x‖
      have hsq : ‖(⟨shiftLeftSeq w x, memℓp_shiftLeftSeq hC0 hw x⟩ :
          lp (fun _ : ℕ ↦ ℂ) 2)‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
        rw [norm_lp_sq_eq_tsum, mul_pow, norm_lp_sq_eq_tsum]
        have hs1 := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp
          (memℓp_shiftLeftSeq hC0 hw x)
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs1
        have hs2 : Summable fun n : ℕ ↦ C ^ 2 * ‖x (n + 1)‖ ^ 2 :=
          ((summable_nat_add_iff 1).mpr (summable_norm_lp_sq x)).mul_left (C ^ 2)
        have hle : (∑' n : ℕ, ‖shiftLeftSeq w x n‖ ^ 2) ≤ ∑' n : ℕ, C ^ 2 * ‖x (n + 1)‖ ^ 2 :=
          hs1.tsum_le_tsum (fun n ↦ by
            rw [shiftLeftSeq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
            have hsq' : |w (n + 1)| ^ 2 ≤ C ^ 2 := by
              refine sq_le_sq.mpr ?_
              rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg hC0]
              exact hw (n + 1)
            exact mul_le_mul_of_nonneg_right hsq' (sq_nonneg _)) hs2
        refine hle.trans ?_
        rw [tsum_mul_left]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
        have hsplit := (summable_norm_lp_sq x).sum_add_tsum_nat_add 1
        simp only [Finset.sum_range_one] at hsplit
        linarith [sq_nonneg ‖x 0‖]
      nlinarith [norm_nonneg (⟨shiftLeftSeq w x, memℓp_shiftLeftSeq hC0 hw x⟩ :
        lp (fun _ : ℕ ↦ ℂ) 2), mul_nonneg hC0 (norm_nonneg x)])

/-- Bounded weighted right-shift operator on $\ell^2(\mathbb{N})$. -/
noncomputable def shiftRightLp {w : ℕ → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hw : ∀ n, |w n| ≤ C) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨shiftRightSeq w x, memℓp_shiftRightSeq hC0 hw x⟩
      map_add' := fun x y ↦ by
        ext n
        change shiftRightSeq w (x + y) n = shiftRightSeq w x n + shiftRightSeq w y n
        cases n <;> simp [shiftRightSeq, mul_add]
      map_smul' := fun c x ↦ by
        ext n
        change shiftRightSeq w (c • x) n = c * shiftRightSeq w x n
        cases n <;> simp [shiftRightSeq]; ring }
    C
    (fun x ↦ by
      change ‖(⟨shiftRightSeq w x, memℓp_shiftRightSeq hC0 hw x⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖ ≤ C * ‖x‖
      have hsq : ‖(⟨shiftRightSeq w x, memℓp_shiftRightSeq hC0 hw x⟩ :
          lp (fun _ : ℕ ↦ ℂ) 2)‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
        rw [norm_lp_sq_eq_tsum, mul_pow, norm_lp_sq_eq_tsum, ← tsum_mul_left]
        have hs1 := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp
          (memℓp_shiftRightSeq hC0 hw x)
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs1
        rw [hs1.tsum_eq_zero_add]
        simp only [shiftRightSeq, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_add]
        have hs1' : Summable fun n : ℕ ↦ ‖shiftRightSeq w x (n + 1)‖ ^ 2 :=
          (summable_nat_add_iff 1).mpr hs1
        have hs2 : Summable fun n : ℕ ↦ C ^ 2 * ‖x n‖ ^ 2 :=
          (summable_norm_lp_sq x).mul_left (C ^ 2)
        exact hs1'.tsum_le_tsum (fun n ↦ by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
          have hsq' : |w (n + 1)| ^ 2 ≤ C ^ 2 := by
            refine sq_le_sq.mpr ?_
            rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg hC0]
            exact hw (n + 1)
          exact mul_le_mul_of_nonneg_right hsq' (sq_nonneg _)) hs2
      nlinarith [norm_nonneg (⟨shiftRightSeq w x, memℓp_shiftRightSeq hC0 hw x⟩ :
        lp (fun _ : ℕ ↦ ℂ) 2), mul_nonneg hC0 (norm_nonneg x)])

/-- Shift-operator weight $\sqrt{2 x_n^{q,\alpha}}$. -/
noncomputable def shiftWeight (q α : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (2 * qAlphaSeq q α n)

theorem abs_shiftWeight_le {q α : ℝ} (h : IsValidParam q α) (n : ℕ) :
    |shiftWeight q α n| ≤ Real.sqrt (2 * max 1 ((1 + |α|) / (1 - q))) := by
  rw [shiftWeight, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (qAlphaSeq_le h n) (by norm_num))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The generalized annihilation operator $a$ on $\mathcal{H}$:
$a\varphi_0^{(q)} = 0$ and $a\varphi_n^{(q)} = \sqrt{2x_n^{q,\alpha}}\,\varphi_{n-1}^{(q)}$
for $n \ge 1$. -/
noncomputable def annihilationOp {q α : ℝ} (h : IsValidParam q α) (b : HilbertBasis ℕ ℂ H) :
    H →L[ℂ] H :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((shiftLeftLp (Real.sqrt_nonneg _) (abs_shiftWeight_le h)).comp
      b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- The generalized creation operator $a^*$ on $\mathcal{H}$:
$a^*\varphi_n^{(q)} = \sqrt{2x_{n+1}^{q,\alpha}}\,\varphi_{n+1}^{(q)}$. -/
noncomputable def creationOp {q α : ℝ} (h : IsValidParam q α) (b : HilbertBasis ℕ ℂ H) :
    H →L[ℂ] H :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((shiftRightLp (Real.sqrt_nonneg _) (abs_shiftWeight_le h)).comp
      b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- The generalized position operator $Q = \frac{1}{\sqrt{2}}(a + a^*)$ on $\mathcal{H}$. -/
noncomputable def positionOp {q α : ℝ} (h : IsValidParam q α) (b : HilbertBasis ℕ ℂ H) :
    H →L[ℂ] H :=
  (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (annihilationOp h b + creationOp h b)

/-- The generalized momentum operator $P = \frac{1}{i\sqrt{2}}(a - a^*)$ on $\mathcal{H}$. -/
noncomputable def momentumOp {q α : ℝ} (h : IsValidParam q α) (b : HilbertBasis ℕ ℂ H) :
    H →L[ℂ] H :=
  ((Complex.I * (Real.sqrt 2 : ℝ))⁻¹) • (annihilationOp h b - creationOp h b)

theorem annihilationOp_apply_basis_zero {q α : ℝ} (h : IsValidParam q α)
    (b : HilbertBasis ℕ ℂ H) :
    annihilationOp h b (b 0) = 0 := by
  have hshift : shiftLeftLp (Real.sqrt_nonneg _) (abs_shiftWeight_le h) (b.repr (b 0)) = 0 := by
    ext n
    change shiftLeftSeq (shiftWeight q α) (b.repr (b 0)) n = 0
    rw [shiftLeftSeq, b.repr_self, lp.single_apply]
    simp
  change b.repr.symm (shiftLeftLp (Real.sqrt_nonneg _) (abs_shiftWeight_le h) (b.repr (b 0))) = 0
  rw [hshift, map_zero]

theorem annihilationOp_apply_basis_succ {q α : ℝ} (h : IsValidParam q α)
    (b : HilbertBasis ℕ ℂ H) (n : ℕ) :
    annihilationOp h b (b (n + 1)) =
      ((Real.sqrt (2 * qAlphaSeq q α (n + 1)) : ℝ) : ℂ) • b n := by
  have hshift : shiftLeftLp (Real.sqrt_nonneg _) (abs_shiftWeight_le h) (b.repr (b (n + 1))) =
      ((Real.sqrt (2 * qAlphaSeq q α (n + 1)) : ℝ) : ℂ) • b.repr (b n) := by
    ext k
    change shiftLeftSeq (shiftWeight q α) (b.repr (b (n + 1))) k =
      ((Real.sqrt (2 * qAlphaSeq q α (n + 1)) : ℝ) : ℂ) * (b.repr (b n) k)
    rw [shiftLeftSeq, b.repr_self, b.repr_self, lp.single_apply, lp.single_apply]
    by_cases hkn : k = n
    · subst hkn; simp [shiftWeight]
    · simp [hkn]
  change b.repr.symm
    (shiftLeftLp (Real.sqrt_nonneg _) (abs_shiftWeight_le h) (b.repr (b (n + 1)))) = _
  rw [hshift, map_smul, b.repr.symm_apply_apply]

theorem creationOp_apply_basis {q α : ℝ} (h : IsValidParam q α)
    (b : HilbertBasis ℕ ℂ H) (n : ℕ) :
    creationOp h b (b n) =
      ((Real.sqrt (2 * qAlphaSeq q α (n + 1)) : ℝ) : ℂ) • b (n + 1) := by
  have hshift : shiftRightLp (Real.sqrt_nonneg _) (abs_shiftWeight_le h) (b.repr (b n)) =
      ((Real.sqrt (2 * qAlphaSeq q α (n + 1)) : ℝ) : ℂ) • b.repr (b (n + 1)) := by
    ext k
    change shiftRightSeq (shiftWeight q α) (b.repr (b n)) k =
      ((Real.sqrt (2 * qAlphaSeq q α (n + 1)) : ℝ) : ℂ) * (b.repr (b (n + 1)) k)
    rw [b.repr_self, b.repr_self]
    cases k with
    | zero => simp [shiftRightSeq, lp.single_apply]
    | succ m =>
      simp only [shiftRightSeq, lp.single_apply]
      by_cases hmn : m = n
      · subst hmn; simp [shiftWeight]
      · simp [hmn]
  change b.repr.symm
    (shiftRightLp (Real.sqrt_nonneg _) (abs_shiftWeight_le h) (b.repr (b n))) = _
  rw [hshift, map_smul, b.repr.symm_apply_apply]

theorem positionOp_apply_basis_zero {q α : ℝ} (h : IsValidParam q α)
    (b : HilbertBasis ℕ ℂ H) :
    positionOp h b (b 0) = ((Real.sqrt (qAlphaSeq q α 1) : ℝ) : ℂ) • b 1 := by
  change (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (annihilationOp h b (b 0) + creationOp h b (b 0)) = _
  rw [annihilationOp_apply_basis_zero, creationOp_apply_basis, zero_add, smul_smul,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 2
  rw [Real.sqrt_mul (by norm_num), inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (by norm_num)).ne']

/-- Action of the position operator $Q$ on the basis vectors $\varphi_n^{(q)}$:
$Q\varphi_{n+1}^{(q)} = \sqrt{x_{n+1}^{q,\alpha}}\,\varphi_n^{(q)} +
\sqrt{x_{n+2}^{q,\alpha}}\,\varphi_{n+2}^{(q)}$. -/
theorem positionOp_apply_basis_succ {q α : ℝ} (h : IsValidParam q α)
    (b : HilbertBasis ℕ ℂ H) (n : ℕ) :
    positionOp h b (b (n + 1)) =
      ((Real.sqrt (qAlphaSeq q α (n + 1)) : ℝ) : ℂ) • b n +
        ((Real.sqrt (qAlphaSeq q α (n + 2)) : ℝ) : ℂ) • b (n + 2) := by
  have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  change (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
    (annihilationOp h b (b (n + 1)) + creationOp h b (b (n + 1))) = _
  rw [annihilationOp_apply_basis_succ, creationOp_apply_basis, smul_add, smul_smul, smul_smul,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  · congr 2
    rw [Real.sqrt_mul (by norm_num), inv_mul_cancel_left₀ h2]
  · congr 2
    rw [Real.sqrt_mul (by norm_num), inv_mul_cancel_left₀ h2]

theorem isSymmetric_positionOp {q α : ℝ} (h : IsValidParam q α) (b : HilbertBasis ℕ ℂ H) :
    (positionOp h b : H →ₗ[ℂ] H).IsSymmetric := by
  intro u v
  have hinner : ∀ x y : lp (fun _ : ℕ ↦ ℂ) 2,
      ⟪shiftLeftLp (Real.sqrt_nonneg _) (abs_shiftWeight_le h) x +
        shiftRightLp (Real.sqrt_nonneg _) (abs_shiftWeight_le h) x, y⟫_ℂ =
      ⟪x, shiftLeftLp (Real.sqrt_nonneg _) (abs_shiftWeight_le h) y +
        shiftRightLp (Real.sqrt_nonneg _) (abs_shiftWeight_le h) y⟫_ℂ := by
    intro x y
    rw [inner_add_left, inner_add_right, lp.inner_eq_tsum, lp.inner_eq_tsum,
      lp.inner_eq_tsum, lp.inner_eq_tsum]
    have h1 : (∑' n : ℕ, ⟪(shiftLeftLp (Real.sqrt_nonneg _) (abs_shiftWeight_le h) x) n, y n⟫_ℂ) =
        ∑' n : ℕ, ⟪x (n + 1),
          (shiftRightLp (Real.sqrt_nonneg _) (abs_shiftWeight_le h) y) (n + 1)⟫_ℂ := by
      refine tsum_congr fun n ↦ ?_
      change ⟪(shiftWeight q α (n + 1) : ℂ) * x (n + 1), y n⟫_ℂ =
        ⟪x (n + 1), (shiftWeight q α (n + 1) : ℂ) * y n⟫_ℂ
      rw [RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      ring
    have h2 : (∑' n : ℕ, ⟪(shiftRightLp (Real.sqrt_nonneg _) (abs_shiftWeight_le h) x) n, y n⟫_ℂ) =
        ∑' n : ℕ, ⟪x n,
          (shiftLeftLp (Real.sqrt_nonneg _) (abs_shiftWeight_le h) y) n⟫_ℂ := by
      have hsL := lp.summable_inner (𝕜 := ℂ)
        (shiftRightLp (Real.sqrt_nonneg _) (abs_shiftWeight_le h) x) y
      rw [hsL.tsum_eq_zero_add]
      have h0 : ⟪(shiftRightLp (Real.sqrt_nonneg _) (abs_shiftWeight_le h) x) 0, y 0⟫_ℂ = 0 := by
        change ⟪(0 : ℂ), y 0⟫_ℂ = 0; simp
      rw [h0, zero_add]
      refine tsum_congr fun n ↦ ?_
      change ⟪(shiftWeight q α (n + 1) : ℂ) * x n, y (n + 1)⟫_ℂ =
        ⟪x n, (shiftWeight q α (n + 1) : ℂ) * y (n + 1)⟫_ℂ
      rw [RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      ring
    have hsR := lp.summable_inner (𝕜 := ℂ) x
      (shiftRightLp (Real.sqrt_nonneg _) (abs_shiftWeight_le h) y)
    rw [h1, h2, add_comm, hsR.tsum_eq_zero_add]
    have h0' : ⟪x 0, (shiftRightLp (Real.sqrt_nonneg _) (abs_shiftWeight_le h) y) 0⟫_ℂ = 0 := by
      change ⟪x 0, (0 : ℂ)⟫_ℂ = 0; simp
    rw [h0', zero_add]
  have hsymm : ∀ w₁ w₂ : H,
      ⟪(annihilationOp h b + creationOp h b) w₁, w₂⟫_ℂ =
        ⟪w₁, (annihilationOp h b + creationOp h b) w₂⟫_ℂ := by
    intro w₁ w₂
    rw [← b.repr.inner_map_map, ← b.repr.inner_map_map]
    simpa [annihilationOp, creationOp] using hinner (b.repr w₁) (b.repr w₂)
  change ⟪(((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (annihilationOp h b + creationOp h b) u, v⟫_ℂ =
    ⟪u, (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (annihilationOp h b + creationOp h b) v⟫_ℂ
  rw [inner_smul_left, inner_smul_right, hsymm u v, map_inv₀, Complex.conj_ofReal]

/-- Self-adjointness of the bounded position operator $Q$ on $\mathcal{H}$. -/
theorem isSelfAdjoint_positionOp [CompleteSpace H] {q α : ℝ} (h : IsValidParam q α)
    (b : HilbertBasis ℕ ℂ H) :
    IsSelfAdjoint (positionOp h b) :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mpr (isSymmetric_positionOp h b)

end ShiftOperators

end Papers.arxiv_2212_13601
