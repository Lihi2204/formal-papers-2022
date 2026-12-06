module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukuan Hu, Xin Liu, "The Exactness of the
   $\ell_1$ Penalty Function for a Class of Mathematical Programs with Generalized
   Complementarity Constraints", arXiv:2206.04844, https://arxiv.org/abs/2206.04844, DOI:
   https://doi.org/10.1016/j.fmre.2023.04.006. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2206_04844.MotInstance
/-!
# Multi-Marginal Optimal Transport Counterexample to the Luo–Pang–Ralph Error Bound

Formalization under standard Lean axioms of the counterexample perturbation family
$Z(\varepsilon) = (X_1(\varepsilon), X_2^*, X_3(\varepsilon))$ and the failure of the
Luo–Pang–Ralph error bound for the multi-marginal optimal transport MPGCC instance from
Section 2 (Theorem 1, Eqs. (2.6)–(2.8), `L1EP-submit.tex:267–313`) of Yukuan Hu and Xin
Liu, *The Exactness of the $\ell_1$ Penalty Function for a Class of Mathematical Programs with
Generalized Complementarity Constraints* (`arXiv:2206.04844v1`, `L1EP-submit.tex`).

## Main declarations

- **Perturbation family**:
  - `Papers.arxiv_2206_04844.motPerturbX1`, `Papers.arxiv_2206_04844.motPerturbX3`,
    `Papers.arxiv_2206_04844.motPerturbTriple`: perturbation family
    $Z(\varepsilon) = (X_1(\varepsilon), X_2^*, X_3(\varepsilon))$, together with `_def`, `_zero`,
    `_one`, and `_two` lemmas.
  - `Papers.arxiv_2206_04844.motPerturbTriple_mem_matrixOmega`,
    `Papers.arxiv_2206_04844.motVecPerturbTriple_mem_vecOmega`: membership $Z(\varepsilon) \in
    \Omega$ for $K > 4$, $4 \mid K$, and $\varepsilon \in [0, 1]$.
  - `Papers.arxiv_2206_04844.motMatrixPenalty_motPerturbTriple`,
    `Papers.arxiv_2206_04844.motVecPenalty_motPerturbTriple`,
    `Papers.arxiv_2206_04844.motMatrixPenalty_motPerturbTriple_four`: penalty formula
    $p(Z(\varepsilon)) = K \varepsilon^2$ for $K > 4$ with $4 \mid K$, and the $K = 4$ sharpness
    witness $p(Z(\varepsilon)) = 8\varepsilon + 4\varepsilon^2$.
  - `Papers.arxiv_2206_04844.dist_motVecOptTriple_motVecPerturbTriple`,
    `Papers.arxiv_2206_04844.tendsto_motVecPerturbTriple`: distance identity
    $\|Z^* - Z(\varepsilon)\| = 2\sqrt{K}|\varepsilon|$ and convergence $Z(\varepsilon) \to Z^*$
    as $\varepsilon \to 0^+$.
- **Failure of the Luo–Pang–Ralph error bound**:
  - `Papers.arxiv_2206_04844.sqrt_mul_le_dist_motPerturbTriple`,
    `Papers.arxiv_2206_04844.sqrt_mul_le_infDist_motPerturbTriple`,
    `Papers.arxiv_2206_04844.infDist_eq_of_nearest_motVecOptTriple`,
    `Papers.arxiv_2206_04844.pos_limsup_infDist_div_motPerturbTriple`: uniform distance lower
    bound $\sqrt{K}\varepsilon \le \mathrm{dist}(Z(\varepsilon), \mathcal{F})$, nearest-point
    identity, and asymptotic ratio bounds along $\varepsilon \to 0^+$.
  - `Papers.arxiv_2206_04844.not_exists_errorBound_motExample`,
    `Papers.arxiv_2206_04844.not_exists_errorBound_motExample_finSq`,
    `Papers.arxiv_2206_04844.not_exists_errorBound_motExample_eight`: nonexistence of $\tau > 0$
    such that $\mathrm{dist}(Z, \mathcal{F}) \le \tau p(Z)$ for all $Z \in \Omega$ whenever $K > 4$
    and $4 \mid K$, together with the `Fin (K * K)`-indexed form and $K = 8$ witness.
-/

public section

open Set Filter Topology
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2206_04844

/-! ### Perturbation family $Z(\varepsilon) = (X_1(\varepsilon), X_2^*, X_3(\varepsilon))$ -/

section PerturbationFamily

/-- First block $X_1(\varepsilon)$ of the counterexample perturbation $Z(\varepsilon)$. -/
@[expose, nolint defsWithUnderscore]
def motPerturbX1 (K : ℕ) (ε : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦
    if (i.1 : ℤ) - (j.1 : ℤ) = (3 * K / 4 : ℕ) ∨ (j.1 : ℤ) - (i.1 : ℤ) = (K / 4 : ℕ) then 1 - ε
    else if (i.1 : ℤ) - (j.1 : ℤ) = ((3 * K / 4 : ℕ) : ℤ) - 1 ∨
        (j.1 : ℤ) - (i.1 : ℤ) = (K / 4 + 1 : ℕ) then ε
    else 0

lemma motPerturbX1_def (K : ℕ) (ε : ℝ) : motPerturbX1 K ε = Matrix.of fun i j ↦
    if (i.1 : ℤ) - (j.1 : ℤ) = (3 * K / 4 : ℕ) ∨ (j.1 : ℤ) - (i.1 : ℤ) = (K / 4 : ℕ) then 1 - ε
    else if (i.1 : ℤ) - (j.1 : ℤ) = ((3 * K / 4 : ℕ) : ℤ) - 1 ∨
        (j.1 : ℤ) - (i.1 : ℤ) = (K / 4 + 1 : ℕ) then ε
    else 0 := rfl

/-- Third block $X_3(\varepsilon)$ of the counterexample perturbation $Z(\varepsilon)$. -/
@[expose, nolint defsWithUnderscore]
def motPerturbX3 (K : ℕ) (ε : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦
    if (i.1 : ℤ) - (j.1 : ℤ) = (K / 4 : ℕ) ∨ (j.1 : ℤ) - (i.1 : ℤ) = (3 * K / 4 : ℕ) then 1 - ε
    else if (i.1 : ℤ) - (j.1 : ℤ) = ((3 * K / 4 : ℕ) : ℤ) - 1 ∨
        (j.1 : ℤ) - (i.1 : ℤ) = (K / 4 + 1 : ℕ) then ε
    else 0

lemma motPerturbX3_def (K : ℕ) (ε : ℝ) : motPerturbX3 K ε = Matrix.of fun i j ↦
    if (i.1 : ℤ) - (j.1 : ℤ) = (K / 4 : ℕ) ∨ (j.1 : ℤ) - (i.1 : ℤ) = (3 * K / 4 : ℕ) then 1 - ε
    else if (i.1 : ℤ) - (j.1 : ℤ) = ((3 * K / 4 : ℕ) : ℤ) - 1 ∨
        (j.1 : ℤ) - (i.1 : ℤ) = (K / 4 + 1 : ℕ) then ε
    else 0 := rfl

/-- Counterexample perturbation triple $Z(\varepsilon) = (X_1(\varepsilon), X_2^*,
X_3(\varepsilon))$. -/
@[expose, nolint defsWithUnderscore]
def motPerturbTriple (K : ℕ) (ε : ℝ) : Fin 3 → Matrix (Fin K) (Fin K) ℝ :=
  ![motPerturbX1 K ε, motOptX2 K, motPerturbX3 K ε]

lemma motPerturbTriple_def (K : ℕ) (ε : ℝ) :
    motPerturbTriple K ε = ![motPerturbX1 K ε, motOptX2 K, motPerturbX3 K ε] := rfl
@[simp, grind =] lemma motPerturbTriple_zero (K : ℕ) (ε : ℝ) :
    motPerturbTriple K ε 0 = motPerturbX1 K ε := rfl
@[simp, grind =] lemma motPerturbTriple_one (K : ℕ) (ε : ℝ) :
    motPerturbTriple K ε 1 = motOptX2 K := rfl
@[simp, grind =] lemma motPerturbTriple_two (K : ℕ) (ε : ℝ) :
    motPerturbTriple K ε 2 = motPerturbX3 K ε := rfl

private lemma motPerturbX1_eq_shiftComb {K : ℕ} (hK : 4 < K) (hK4 : 4 ∣ K) (ε : ℝ) :
    motPerturbX1 K ε = (1 - ε) • motShiftMat K (K / 4) + ε • motShiftMat K (K / 4 + 1) := by
  have h2 : K / 4 < K := by omega
  have h3 : K - K / 4 = 3 * K / 4 := by omega
  have h2' : K / 4 + 1 < K := by omega
  have h3' : ((K - (K / 4 + 1) : ℕ) : ℤ) = ((3 * K / 4 : ℕ) : ℤ) - 1 := by omega
  exact of_ite_shift_eq_shiftComb h2 h2' (by omega) ε _ _
    (fun i j ↦ by rw [← h3]; exact motShiftIndex_iff h2 i j)
    (fun i j ↦ by rw [← h3']; exact motShiftIndex_iff h2' i j)

private lemma motPerturbX3_eq_shiftComb {K : ℕ} (hK : 4 < K) (hK4 : 4 ∣ K) (ε : ℝ) :
    motPerturbX3 K ε = (1 - ε) • motShiftMat K (3 * K / 4) + ε • motShiftMat K (K / 4 + 1) := by
  have h2 : 3 * K / 4 < K := by omega
  have h3 : K - 3 * K / 4 = K / 4 := by omega
  have h2' : K / 4 + 1 < K := by omega
  have h3' : ((K - (K / 4 + 1) : ℕ) : ℤ) = ((3 * K / 4 : ℕ) : ℤ) - 1 := by omega
  exact of_ite_shift_eq_shiftComb h2 h2' (by omega) ε _ _
    (fun i j ↦ by rw [← h3]; exact motShiftIndex_iff h2 i j)
    (fun i j ↦ by rw [← h3']; exact motShiftIndex_iff h2' i j)

/-- For $K > 4$ with $4 \mid K$ and $\varepsilon \in [0, 1]$, the perturbation $Z(\varepsilon)$
lies in $\Omega$. -/
theorem motPerturbTriple_mem_matrixOmega {K : ℕ} (hK : 4 < K) (hK4 : 4 ∣ K) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : motPerturbTriple K ε ∈ motMatrixOmega K := by
  have hK_pos : 0 < K := by omega
  have hcomb_mem : ∀ s₁ s₂ : ℕ, 0 < s₁ → s₁ < K → 0 < s₂ → s₂ < K →
      (1 - ε) • motShiftMat K s₁ + ε • motShiftMat K s₂ ∈ motMatrixBlockSet K :=
    fun s₁ s₂ h1p h1l h2p h2l ↦
    ⟨by rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        motShiftMat_mulVec_one hK_pos s₁, motShiftMat_mulVec_one hK_pos s₂]; ext i; simp,
     by rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.smul_mulVec, motShiftMat_transpose_mulVec_one hK_pos s₁,
        motShiftMat_transpose_mulVec_one hK_pos s₂]; ext i; simp,
     by rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        motShiftMat_trace_eq_zero h1p h1l, motShiftMat_trace_eq_zero h2p h2l]; simp,
     fun i j ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr hε1) (motShiftMat_nonneg K s₁ i j))
        (mul_nonneg hε0 (motShiftMat_nonneg K s₂ i j))⟩
  rw [mem_motMatrixOmega_iff, forall_fin_three]
  refine ⟨?_, ?_, ?_⟩
  · rw [motPerturbTriple_zero, motPerturbX1_eq_shiftComb hK hK4]
    exact hcomb_mem (K / 4) (K / 4 + 1) (by omega) (by omega) (by omega) (by omega)
  · rw [motPerturbTriple_one, motOptX2_eq_shiftMat hK_pos hK4]
    exact motShiftMat_mem_blockSet (by omega) (by omega)
  · rw [motPerturbTriple_two, motPerturbX3_eq_shiftComb hK hK4]
    exact hcomb_mem (3 * K / 4) (K / 4 + 1) (by omega) (by omega) (by omega) (by omega)

/-- For $K > 4$ with $4 \mid K$ and $\varepsilon \in [0, 1]$, the vectorized perturbation lies in
$\Omega$. -/
theorem motVecPerturbTriple_mem_vecOmega {K : ℕ} (hK : 4 < K) (hK4 : 4 ∣ K) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : motVecTripleEquiv K (motPerturbTriple K ε) ∈ motVecOmega K :=
  (motVecOmega_eq_image K).symm ▸
    ⟨motPerturbTriple K ε, motPerturbTriple_mem_matrixOmega hK hK4 hε0 hε1, rfl⟩

/-- Exact penalty formula $p(Z(\varepsilon)) = K \varepsilon^2$ for $K > 4$ and $4 \mid K$. -/
theorem motMatrixPenalty_motPerturbTriple {K : ℕ} (hK : 4 < K) (hK4 : 4 ∣ K) (ε : ℝ) :
    motMatrixPenalty (motPerturbTriple K ε) = (K : ℝ) * ε ^ 2 := by
  have hK_pos : 0 < K := by omega
  have h1_lt : K / 4 < K := by omega
  have hp_lt : K / 4 + 1 < K := by omega
  have h2_lt : K / 2 < K := by omega
  have h3_lt : 3 * K / 4 < K := by omega
  rw [motMatrixPenalty_apply, motPerturbTriple_zero, motPerturbTriple_one, motPerturbTriple_two,
    motPerturbX1_eq_shiftComb hK hK4, motOptX2_eq_shiftMat hK_pos hK4,
    motPerturbX3_eq_shiftComb hK hK4]
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    trace_shiftMat_transpose_mul_eq_zero h1_lt h2_lt (by omega),
    trace_shiftMat_transpose_mul_eq_zero hp_lt h2_lt (by omega),
    trace_shiftMat_transpose_mul_eq_zero h1_lt h3_lt (by omega),
    trace_shiftMat_transpose_mul_eq_zero h1_lt hp_lt (by omega),
    trace_shiftMat_transpose_mul_eq_zero hp_lt h3_lt (by omega),
    trace_shiftMat_transpose_mul_eq_zero h2_lt h3_lt (by omega),
    trace_shiftMat_transpose_mul_eq_zero h2_lt hp_lt (by omega),
    trace_shiftMat_transpose_mul_self]
  ring

theorem motVecPenalty_motPerturbTriple {K : ℕ} (hK : 4 < K) (hK4 : 4 ∣ K) (ε : ℝ) :
    motVecPenalty (motVecTripleEquiv K (motPerturbTriple K ε)) = (K : ℝ) * ε ^ 2 := by
  rw [motVecPenalty_vecTripleEquiv, motMatrixPenalty_motPerturbTriple hK hK4 ε]

/-- Sharpness of $K > 4$ in `motMatrixPenalty_motPerturbTriple`: at $K = 4$, the shifted block
shift $K/4 + 1 = 2$ coincides with $K/2$, yielding $p(Z(\varepsilon)) = 8\varepsilon +
4\varepsilon^2$ instead of $4\varepsilon^2$. -/
theorem motMatrixPenalty_motPerturbTriple_four (ε : ℝ) :
    motMatrixPenalty (motPerturbTriple 4 ε) = 8 * ε + 4 * ε ^ 2 := by
  have hx1 : motPerturbX1 4 ε = (1 - ε) • motShiftMat 4 1 + ε • motShiftMat 4 2 :=
    of_ite_shift_eq_shiftComb (K := 4) (s₁ := 1) (s₂ := 2) (by decide) (by decide)
      (by decide) ε _ _
      (fun i j ↦ by
        rw [show (3 * 4 / 4 : ℕ) = 4 - 1 from rfl, show (4 / 4 : ℕ) = 1 from rfl]
        exact motShiftIndex_iff (by decide) i j)
      (fun i j ↦ by
        rw [show (((3 * 4 / 4 : ℕ) : ℤ) - 1) = ((4 - 2 : ℕ) : ℤ) from rfl,
          show (4 / 4 + 1 : ℕ) = 2 from rfl]
        exact motShiftIndex_iff (by decide) i j)
  have hx2 : motOptX2 4 = motShiftMat 4 2 := motOptX2_eq_shiftMat (by decide) (by decide)
  have hx3 : motPerturbX3 4 ε = (1 - ε) • motShiftMat 4 3 + ε • motShiftMat 4 2 :=
    of_ite_shift_eq_shiftComb (K := 4) (s₁ := 3) (s₂ := 2) (by decide) (by decide)
      (by decide) ε _ _
      (fun i j ↦ by
        rw [show (4 / 4 : ℕ) = 4 - 3 from rfl, show (3 * 4 / 4 : ℕ) = 3 from rfl]
        exact motShiftIndex_iff (by decide) i j)
      (fun i j ↦ by
        rw [show (((3 * 4 / 4 : ℕ) : ℤ) - 1) = ((4 - 2 : ℕ) : ℤ) from rfl,
          show (4 / 4 + 1 : ℕ) = 2 from rfl]
        exact motShiftIndex_iff (by decide) i j)
  rw [motMatrixPenalty_apply, motPerturbTriple_zero, motPerturbTriple_one, motPerturbTriple_two,
    hx1, hx2, hx3]
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    trace_shiftMat_transpose_mul_eq_zero (by decide : (1 : ℕ) < 4) (by decide : (2 : ℕ) < 4)
      (by decide),
    trace_shiftMat_transpose_mul_eq_zero (by decide : (1 : ℕ) < 4) (by decide : (3 : ℕ) < 4)
      (by decide),
    trace_shiftMat_transpose_mul_eq_zero (by decide : (2 : ℕ) < 4) (by decide : (3 : ℕ) < 4)
      (by decide),
    trace_shiftMat_transpose_mul_self]
  norm_num; ring

/-- Exact distance formula $\|Z^* - Z(\varepsilon)\| = 2\sqrt{K}|\varepsilon|$ for $K > 4$
and $4 \mid K$. -/
theorem dist_motVecOptTriple_motVecPerturbTriple {K : ℕ} (hK : 4 < K) (hK4 : 4 ∣ K) (ε : ℝ) :
    dist (motVecTripleEquiv K (motOptTriple K)) (motVecTripleEquiv K (motPerturbTriple K ε)) =
      2 * √(K : ℝ) * |ε| := by
  have hK_pos : 0 < K := by omega
  have h1_lt : K / 4 < K := by omega
  have hp_lt : K / 4 + 1 < K := by omega
  have h3_lt : 3 * K / 4 < K := by omega
  have hsq : dist (motVecTripleEquiv K (motOptTriple K))
      (motVecTripleEquiv K (motPerturbTriple K ε)) ^ 2 = (2 * √(K : ℝ) * |ε|) ^ 2 := by
    rw [dist_sq_motVecTripleEquiv, Fin.sum_univ_three, motOptTriple_zero, motOptTriple_one,
      motOptTriple_two, motPerturbTriple_zero, motPerturbTriple_one, motPerturbTriple_two,
      motOptX1_eq_shiftMat hK_pos hK4, motOptX3_eq_shiftMat hK_pos hK4,
      motPerturbX1_eq_shiftComb hK hK4, motPerturbX3_eq_shiftComb hK hK4]
    have hd1 : motShiftMat K (K / 4) -
        ((1 - ε) • motShiftMat K (K / 4) + ε • motShiftMat K (K / 4 + 1)) =
        ε • motShiftMat K (K / 4) - ε • motShiftMat K (K / 4 + 1) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hd3 : motShiftMat K (3 * K / 4) -
        ((1 - ε) • motShiftMat K (3 * K / 4) + ε • motShiftMat K (K / 4 + 1)) =
        ε • motShiftMat K (3 * K / 4) - ε • motShiftMat K (K / 4 + 1) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hd1, sub_self, hd3]
    simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero, add_zero,
      Matrix.transpose_sub, Matrix.transpose_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      trace_shiftMat_transpose_mul_eq_zero h1_lt hp_lt (by omega),
      trace_shiftMat_transpose_mul_eq_zero hp_lt h1_lt (by omega),
      trace_shiftMat_transpose_mul_eq_zero h3_lt hp_lt (by omega),
      trace_shiftMat_transpose_mul_eq_zero hp_lt h3_lt (by omega),
      trace_shiftMat_transpose_mul_self]
    rw [mul_pow, mul_pow, pow_two (√(K : ℝ)), Real.mul_self_sqrt (Nat.cast_nonneg K), sq_abs]; ring
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq

/-- $Z(\varepsilon) \to Z^*$ as $\varepsilon \to 0^+$. -/
theorem tendsto_motVecPerturbTriple {K : ℕ} (hK : 4 < K) (hK4 : 4 ∣ K) :
    Tendsto (fun ε : ℝ ↦ motVecTripleEquiv K (motPerturbTriple K ε)) (𝓝[>] 0)
      (𝓝 (motVecTripleEquiv K (motOptTriple K))) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hsqrt_pos : 0 < 2 * √(K : ℝ) := by positivity
  refine nhdsWithin_le_nhds ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hδ hsqrt_pos)] with ε hε
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
  rw [dist_comm, dist_motVecOptTriple_motVecPerturbTriple hK hK4 ε]
  calc
    2 * √(K : ℝ) * |ε| < 2 * √(K : ℝ) * (δ / (2 * √(K : ℝ))) :=
      mul_lt_mul_of_pos_left hε hsqrt_pos
    _ = δ := mul_div_cancel₀ _ hsqrt_pos.ne'

end PerturbationFamily

/-! ### Failure of the Luo–Pang–Ralph error bound -/

section ErrorBoundFailure

/-- For every feasible triple $\tilde{Z} \in \mathcal{F}$ and $\varepsilon \ge 0$, the distance
between $Z(\varepsilon)$ and $\tilde{Z}$ is at least $\sqrt{K}\varepsilon$. -/
theorem sqrt_mul_le_dist_motPerturbTriple {K : ℕ} (hK : 4 < K) (hK4 : 4 ∣ K) {ε : ℝ}
    (hε : 0 ≤ ε) {W : Fin 3 → Matrix (Fin K) (Fin K) ℝ} (hW : W ∈ motMatrixFeasibleSet K) :
    √(K : ℝ) * ε ≤
      dist (motVecTripleEquiv K (motPerturbTriple K ε)) (motVecTripleEquiv K W) := by
  have hK_pos : 0 < K := by omega
  have hsq : (√(K : ℝ) * ε) ^ 2 ≤
      dist (motVecTripleEquiv K (motPerturbTriple K ε)) (motVecTripleEquiv K W) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg K), dist_sq_motVecTripleEquiv, Fin.sum_univ_three]
    have htr02 : ((W 0)ᵀ * W 2).trace = 0 := hW.2.2.1
    rw [trace_transpose_mul_eq_sum] at htr02
    have hprod_zero : ∀ a b : Fin K, W 0 a b * W 2 a b = 0 := fun a b ↦ by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦
        mul_nonneg ((hW.1 0).2.2.2 a' b') ((hW.1 2).2.2.2 a' b')).mp htr02
      exact (Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦
        mul_nonneg ((hW.1 0).2.2.2 a b') ((hW.1 2).2.2.2 a b')).mp
        (hall a (Finset.mem_univ a)) b (Finset.mem_univ b)
    have h1_nn :
        0 ≤ ((motPerturbTriple K ε 1 - W 1)ᵀ * (motPerturbTriple K ε 1 - W 1)).trace := by
      rw [trace_transpose_mul_eq_sum]
      exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_self_nonneg _
    let jOf (i : Fin K) : Fin K := ⟨(i.1 + (K / 4 + 1)) % K, Nat.mod_lt _ hK_pos⟩
    have hX1_val : ∀ i : Fin K, motPerturbX1 K ε i (jOf i) = ε := fun i ↦ by
      have hne1 := motShift_mod_ne (by omega : K / 4 + 1 < K) (by omega : K / 4 < K) (by omega) i
      rw [motPerturbX1_eq_shiftComb hK hK4, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        motShiftMat_apply, motShiftMat_apply, smul_eq_mul, smul_eq_mul]
      change (1 - ε) * (if (i.1 + (K / 4 + 1)) % K = (i.1 + K / 4) % K then 1 else 0) +
          ε * (if (i.1 + (K / 4 + 1)) % K = (i.1 + (K / 4 + 1)) % K then 1 else 0) = ε
      simp [hne1]
    have hX3_val : ∀ i : Fin K, motPerturbX3 K ε i (jOf i) = ε := fun i ↦ by
      have hne3 :=
        motShift_mod_ne (by omega : K / 4 + 1 < K) (by omega : 3 * K / 4 < K) (by omega) i
      rw [motPerturbX3_eq_shiftComb hK hK4, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        motShiftMat_apply, motShiftMat_apply, smul_eq_mul, smul_eq_mul]
      change (1 - ε) * (if (i.1 + (K / 4 + 1)) % K = (i.1 + 3 * K / 4) % K then 1 else 0) +
          ε * (if (i.1 + (K / 4 + 1)) % K = (i.1 + (K / 4 + 1)) % K then 1 else 0) = ε
      simp [hne3]
    have hrow_sq : ∀ i : Fin K, ε ^ 2 ≤
        (motPerturbX1 K ε i (jOf i) - W 0 i (jOf i)) ^ 2 +
          (motPerturbX3 K ε i (jOf i) - W 2 i (jOf i)) ^ 2 := fun i ↦ by
      rw [hX1_val i, hX3_val i]
      rcases mul_eq_zero.mp (hprod_zero i (jOf i)) with h0 | h2
      · rw [h0, sub_zero]; exact le_add_of_nonneg_right (sq_nonneg _)
      · rw [h2, sub_zero]; exact le_add_of_nonneg_left (sq_nonneg _)
    have hsum0 : ∑ i : Fin K, (motPerturbX1 K ε i (jOf i) - W 0 i (jOf i)) ^ 2 ≤
        ((motPerturbTriple K ε 0 - W 0)ᵀ * (motPerturbTriple K ε 0 - W 0)).trace := by
      rw [trace_transpose_mul_eq_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa only [motPerturbTriple_zero, Matrix.sub_apply, sq] using
        Finset.single_le_sum (f := fun j : Fin K ↦
          (motPerturbX1 K ε i j - W 0 i j) * (motPerturbX1 K ε i j - W 0 i j))
          (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ (jOf i))
    have hsum2 : ∑ i : Fin K, (motPerturbX3 K ε i (jOf i) - W 2 i (jOf i)) ^ 2 ≤
        ((motPerturbTriple K ε 2 - W 2)ᵀ * (motPerturbTriple K ε 2 - W 2)).trace := by
      rw [trace_transpose_mul_eq_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa only [motPerturbTriple_two, Matrix.sub_apply, sq] using
        Finset.single_le_sum (f := fun j : Fin K ↦
          (motPerturbX3 K ε i j - W 2 i j) * (motPerturbX3 K ε i j - W 2 i j))
          (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ (jOf i))
    calc
      (K : ℝ) * ε ^ 2 = ∑ _i : Fin K, ε ^ 2 := by simp
      _ ≤ ∑ i : Fin K, ((motPerturbX1 K ε i (jOf i) - W 0 i (jOf i)) ^ 2 +
            (motPerturbX3 K ε i (jOf i) - W 2 i (jOf i)) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hrow_sq i
      _ = (∑ i : Fin K, (motPerturbX1 K ε i (jOf i) - W 0 i (jOf i)) ^ 2) +
            ∑ i : Fin K, (motPerturbX3 K ε i (jOf i) - W 2 i (jOf i)) ^ 2 :=
        Finset.sum_add_distrib
      _ ≤ _ := by linarith
  exact (sq_le_sq₀ (by positivity) dist_nonneg).mp hsq

/-- Uniform distance lower bound $\sqrt{K}\varepsilon \le \mathrm{dist}(Z(\varepsilon),
\mathcal{F})$ for all $\varepsilon \ge 0$ when $K > 4$ and $4 \mid K$. -/
theorem sqrt_mul_le_infDist_motPerturbTriple {K : ℕ} (hK : 4 < K) (hK4 : 4 ∣ K) {ε : ℝ}
    (hε : 0 ≤ ε) :
    √(K : ℝ) * ε ≤
      Metric.infDist (motVecTripleEquiv K (motPerturbTriple K ε)) (motVecFeasibleSet K) := by
  have hne : (motVecFeasibleSet K).Nonempty :=
    ⟨motVecTripleEquiv K (motOptTriple K), motVecOptTriple_mem_vecFeasibleSet (by omega) hK4⟩
  rw [Metric.le_infDist hne]
  intro w hw; rw [motVecFeasibleSet_eq_image] at hw; obtain ⟨W, hW, rfl⟩ := hw
  exact sqrt_mul_le_dist_motPerturbTriple hK hK4 hε hW

/-- Case 1 identity from the error-bound counterexample proof: whenever $Z^*$ realizes
$\mathrm{dist}(Z(\varepsilon), \mathcal{F})$, one has
$\mathrm{dist}(Z(\varepsilon), \mathcal{F}) = 2\sqrt{K}\varepsilon =
\frac{2}{\sqrt{K}\varepsilon} p(Z(\varepsilon))$. -/
theorem infDist_eq_of_nearest_motVecOptTriple {K : ℕ} (hK : 4 < K) (hK4 : 4 ∣ K) {ε : ℝ}
    (hε : 0 < ε)
    (hnear :
      Metric.infDist (motVecTripleEquiv K (motPerturbTriple K ε)) (motVecFeasibleSet K) =
        dist (motVecTripleEquiv K (motPerturbTriple K ε)) (motVecTripleEquiv K (motOptTriple K))) :
    Metric.infDist (motVecTripleEquiv K (motPerturbTriple K ε)) (motVecFeasibleSet K) =
        2 * √(K : ℝ) * ε ∧
      Metric.infDist (motVecTripleEquiv K (motPerturbTriple K ε)) (motVecFeasibleSet K) =
        2 / (√(K : ℝ) * ε) * motVecPenalty (motVecTripleEquiv K (motPerturbTriple K ε)) := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hsqrt_ne : √(K : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hK_pos).ne'
  rw [hnear, dist_comm, dist_motVecOptTriple_motVecPerturbTriple hK hK4 ε, abs_of_pos hε]
  refine ⟨rfl, ?_⟩
  rw [motVecPenalty_motPerturbTriple hK hK4 ε]
  field_simp [hsqrt_ne, hε.ne']
  rw [Real.sq_sqrt hK_pos.le]

/-- Asymptotic distance-to-$\varepsilon$ ratio bounds along $\varepsilon \to 0^+$:
the ratio $\mathrm{dist}(Z(\varepsilon), \mathcal{F})/\varepsilon$ is bounded inside
$[\sqrt{K}, 2\sqrt{K}]$ on $\mathcal{N}_>(0)$, hence has strictly positive $\liminf$ and
$\limsup$. -/
theorem pos_limsup_infDist_div_motPerturbTriple {K : ℕ} (hK : 4 < K) (hK4 : 4 ∣ K) :
    √(K : ℝ) ≤
      Filter.liminf (fun ε : ℝ ↦
        Metric.infDist (motVecTripleEquiv K (motPerturbTriple K ε)) (motVecFeasibleSet K) / ε)
        (𝓝[>] 0) ∧
    0 <
      Filter.limsup (fun ε : ℝ ↦
        Metric.infDist (motVecTripleEquiv K (motPerturbTriple K ε)) (motVecFeasibleSet K) / ε)
        (𝓝[>] 0) := by
  have hK_pos : 0 < K := by omega
  have hK_real : (0 : ℝ) < K := by exact_mod_cast hK_pos
  have hsqrt_pos : 0 < √(K : ℝ) := Real.sqrt_pos.mpr hK_real
  let g : ℝ → ℝ := fun ε ↦
    Metric.infDist (motVecTripleEquiv K (motPerturbTriple K ε)) (motVecFeasibleSet K) / ε
  have hev_ge : ∀ᶠ ε in 𝓝[>] (0 : ℝ), √(K : ℝ) ≤ g ε := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
    have hε' : 0 < ε := hε
    exact (le_div_iff₀ hε').mpr (sqrt_mul_le_infDist_motPerturbTriple hK hK4 hε'.le)
  have hev_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g ε ≤ 2 * √(K : ℝ) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
    have hε' : 0 < ε := hε
    rw [div_le_iff₀ hε']
    calc
      Metric.infDist (motVecTripleEquiv K (motPerturbTriple K ε)) (motVecFeasibleSet K)
          ≤ dist (motVecTripleEquiv K (motPerturbTriple K ε))
              (motVecTripleEquiv K (motOptTriple K)) :=
        Metric.infDist_le_dist_of_mem (motVecOptTriple_mem_vecFeasibleSet hK_pos hK4)
      _ = 2 * √(K : ℝ) * ε := by
        rw [dist_comm, dist_motVecOptTriple_motVecPerturbTriple hK hK4 ε, abs_of_pos hε']
  have hcob_le : Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) g := ⟨2 * √(K : ℝ), hev_le⟩
  have hcob_ge : Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) g := ⟨√(K : ℝ), hev_ge⟩
  have hliminf : √(K : ℝ) ≤ Filter.liminf g (𝓝[>] 0) :=
    Filter.le_liminf_of_le hcob_le.isCoboundedUnder_ge hev_ge
  exact ⟨hliminf, lt_of_lt_of_le hsqrt_pos
    (hliminf.trans (Filter.liminf_le_limsup hcob_le hcob_ge))⟩

/-- **Failure of the Luo–Pang–Ralph error bound** for the multi-marginal optimal transport
MPGCC with $K > 4$ and $4 \mid K$: there exists no $\tau > 0$ such that
$\mathrm{dist}(Z, \mathcal{F}) \le \tau p(Z)$ for all $Z \in \Omega$. -/
theorem not_exists_errorBound_motExample {K : ℕ} (hK : 4 < K) (hK4 : 4 ∣ K) :
    ¬ ∃ τ : ℝ, 0 < τ ∧ ∀ z ∈ motVecOmega K,
      Metric.infDist z (motVecFeasibleSet K) ≤ τ * motVecPenalty z := by
  rintro ⟨τ, hτ, hbound⟩
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hsqrt_pos : 0 < √(K : ℝ) := Real.sqrt_pos.mpr hK_pos
  let ε : ℝ := min (1 / 2) (1 / (2 * τ * √(K : ℝ)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hlow := sqrt_mul_le_infDist_motPerturbTriple hK hK4 hε_pos.le
  have hupp := hbound _ (motVecPerturbTriple_mem_vecOmega hK hK4 hε_pos.le
    ((min_le_left _ _).trans (by norm_num)))
  rw [motVecPenalty_motPerturbTriple hK hK4 ε] at hupp
  have h1 : √(K : ℝ) ≤ τ * (K : ℝ) * ε :=
    (mul_le_mul_iff_left₀ hε_pos).mp (by linarith [hlow.trans hupp])
  have h2 : 1 ≤ τ * √(K : ℝ) * ε := by
    have h1' : √(K : ℝ) * 1 ≤ √(K : ℝ) * (τ * √(K : ℝ) * ε) := by
      calc
        √(K : ℝ) * 1 = √(K : ℝ) := mul_one _
        _ ≤ τ * (K : ℝ) * ε := h1
        _ = τ * (√(K : ℝ) ^ 2) * ε := by rw [Real.sq_sqrt hK_pos.le]
        _ = √(K : ℝ) * (τ * √(K : ℝ) * ε) := by ring
    exact (mul_le_mul_iff_right₀ hsqrt_pos).mp h1'
  have h3 : τ * √(K : ℝ) * ε ≤ 1 / 2 := by
    calc
      τ * √(K : ℝ) * ε ≤ τ * √(K : ℝ) * (1 / (2 * τ * √(K : ℝ))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = 1 / 2 := by field_simp [hτ.ne', hsqrt_pos.ne']
  linarith

/-- Equivalent `Fin (K * K)`-indexed formulation of `not_exists_errorBound_motExample` under the
canonical isometric reindexing `motVecTripleToFinSqEquiv K`. -/
theorem not_exists_errorBound_motExample_finSq {K : ℕ} (hK : 4 < K) (hK4 : 4 ∣ K) :
    ¬ ∃ τ : ℝ, 0 < τ ∧
      ∀ z ∈ motVecTripleToFinSqEquiv K '' motVecOmega K,
        Metric.infDist z (motVecTripleToFinSqEquiv K '' motVecFeasibleSet K) ≤
          τ * (⟪z 0, z 1⟫_ℝ + ⟪z 0, z 2⟫_ℝ + ⟪z 1, z 2⟫_ℝ) := by
  rintro ⟨τ, hτ, hbound⟩
  apply not_exists_errorBound_motExample hK hK4
  refine ⟨τ, hτ, fun z hz ↦ ?_⟩
  let Φ := motVecTripleToFinSqEquiv K
  have hinf : Metric.infDist (Φ z) (Φ '' motVecFeasibleSet K) =
      Metric.infDist z (motVecFeasibleSet K) := Metric.infDist_image Φ.isometry
  have hinner : ∀ i j : Fin 3, ⟪Φ z i, Φ z j⟫_ℝ = ⟪z i, z j⟫_ℝ := fun i j ↦
    (motVecToFinSqEquiv K).inner_map_map (z i) (z j)
  have hpen : ⟪Φ z 0, Φ z 1⟫_ℝ + ⟪Φ z 0, Φ z 2⟫_ℝ + ⟪Φ z 1, Φ z 2⟫_ℝ = motVecPenalty z := by
    rw [hinner 0 1, hinner 0 2, hinner 1 2, motVecPenalty_apply]
  have hb := hbound (Φ z) ⟨z, hz, rfl⟩
  rwa [hinf, hpen] at hb

/-- Concrete $K = 8$ non-vacuity witness for failure of the Luo–Pang–Ralph error bound. -/
theorem not_exists_errorBound_motExample_eight :
    ¬ ∃ τ : ℝ, 0 < τ ∧ ∀ z ∈ motVecOmega 8,
      Metric.infDist z (motVecFeasibleSet 8) ≤ τ * motVecPenalty z :=
  not_exists_errorBound_motExample (by decide) (by decide)

end ErrorBoundFailure

end Papers.arxiv_2206_04844
