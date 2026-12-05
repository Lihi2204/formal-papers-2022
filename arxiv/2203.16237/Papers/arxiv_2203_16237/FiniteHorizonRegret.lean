module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aren Karapetyan, Andrea Iannelli, John
   Lygeros, "On the Regret of $\mathcal{H}_{\infty}$ Control", arXiv:2203.16237,
   https://arxiv.org/abs/2203.16237. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16237.HInftyGame
public import Papers.arxiv_2203_16237.FiniteOfflineLQR

/-!
# Finite-Horizon Dynamic Regret Bound for $\mathcal{H}_{\infty}$ Control (Theorem 2)

Formalizes Theorem 2 (, `main.tex:423-518`) of Aren Karapetyan,
Andrea Iannelli, and John Lygeros, *On the Regret of $\mathcal{H}_{\infty}$ Control*
(`arXiv:2203.16237`): closed-loop exponential decay, seven-term disturbance-reality gap
expansion around $w^\star$, and finite-horizon regret bound
$\mathcal{R}_T(\mathcal{H}_\infty, w) \le k_1'\|\Delta w\|_T + k_2'\|\Delta w\|_T^2$
under standard Lean axioms.

## Source correspondence

- `main.tex:432-468`: extended quadratic representation of finite-horizon $\mathcal{H}_\infty$
  and offline optimal LQR cost-to-go and dynamic regret $\mathcal{R}_T(\mathcal{H}_\infty, w)$.
- `main.tex:472-477`: seven-term disturbance-reality gap expansion around $w^\star$.
- `main.tex:478-518`: exponential stability decay, termwise
  $\ell_2$ bounds, and finite-horizon dynamic regret bound with constants $k_1', k_2' \ge 0$.
-/

public section
namespace Papers.arxiv_2203_16237
open Matrix
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

section PrivateHelpers
open Finset

private lemma posSemidef_quad_nonneg {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.PosSemidef) (x : n → ℝ) : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg x
private lemma dotProduct_self_nonneg' {n : Type*} [Fintype n] (x : n → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simpa only [dotProduct] using sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
private lemma posSemidef_transpose_mul_mul {n m : Type*} [Finite n] [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact hS.conjTranspose_mul_mul_same M
private lemma posSemidef_lqrQuadCoupling {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hR : R.PosDef)
    (hP : P.PosSemidef) : (lqrQuadCoupling B R P).PosSemidef := by
  rw [lqrQuadCoupling_def]; simpa only [transpose_transpose] using
    posSemidef_transpose_mul_mul Bᵀ (Matrix.posDef_inv_lqrControlHessian B hR hP).posSemidef
private lemma isSymm_quad_add_sub {n : Type*} [Fintype n] {S : Matrix n n ℝ} (hS : S.IsSymm)
    (a b : n → ℝ) :
    (a + b) ⬝ᵥ (S *ᵥ (a + b)) - a ⬝ᵥ (S *ᵥ a) = b ⬝ᵥ (S *ᵥ b) + 2 * (b ⬝ᵥ (S *ᵥ a)) := by
  have hc : a ⬝ᵥ (S *ᵥ b) = b ⬝ᵥ (S *ᵥ a) := by
    rw [dotProduct_comm, dotProduct_mulVec, ← vecMul_transpose, hS.eq]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hc]; ring
private lemma opNorm_transpose_eq {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    ‖Mᵀ‖ = ‖M‖ := by rw [← conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
private lemma norm_le_of_posSemidef_sub {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) : ‖A‖ ≤ ‖B‖ := by
  have hq : ∀ u, u ⬝ᵥ (A *ᵥ u) ≤ ‖B‖ * (u ⬝ᵥ u) := fun u ↦ (sub_nonneg.mp (by
    simpa [sub_mulVec, dotProduct_sub] using posSemidef_quad_nonneg hBA u)).trans
      (dotProduct_mulVec_le_norm B u)
  have hlp (z : n → ℝ) : ‖WithLp.toLp 2 z‖ = √(z ⬝ᵥ z) := by
    simp [EuclideanSpace.norm_eq, dotProduct, sq]
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun xe ↦ ?_
  rcases xe with ⟨x⟩; set v := A *ᵥ x; rw [Matrix.toEuclideanCLM_toLp, hlp, hlp]
  have hx0 := dotProduct_self_nonneg' x; have hv0 := dotProduct_self_nonneg' v
  rcases eq_or_lt_of_le hv0 with hve | hvpos
  · rw [← hve, Real.sqrt_zero]; positivity
  · rcases eq_or_lt_of_le hx0 with hxe | hxpos
    · have := (le_abs_self _).trans (abs_dotProduct_mulVec_le A v x)
      rw [← hxe, Real.sqrt_zero, mul_zero] at this; linarith
    · set c := √(v ⬝ᵥ v) / √(x ⬝ᵥ x)
      have hc2 : c ^ 2 * (x ⬝ᵥ x) = v ⬝ᵥ v := by
        dsimp [c]; rw [div_pow, Real.sq_sqrt hv0, Real.sq_sqrt hx0]; field_simp [hxpos.ne']
      have hs := posSemidef_quad_nonneg hA (c • x - v)
      have hxv : x ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ v := by
        dsimp [v]; rw [dotProduct_comm, dotProduct_mulVec, ← vecMul_transpose,
          hA.isHermitian.isSymm.eq]
      simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, hxv, show v ⬝ᵥ (A *ᵥ x) = v ⬝ᵥ v from rfl] at hs
      have h1 : c ^ 2 * (x ⬝ᵥ (A *ᵥ x)) ≤ ‖B‖ * (v ⬝ᵥ v) :=
        (mul_le_mul_of_nonneg_left (hq x) (sq_nonneg c)).trans_eq (by rw [← hc2]; ring)
      have := hq v; exact (div_le_iff₀ (Real.sqrt_pos.mpr hxpos)).mp (by nlinarith)
private lemma geom_sum_eq_div {η : ℝ} (hη : η ≠ 1) (T : ℕ) :
    ∑ k ∈ range T, η ^ k = (1 - η ^ T) / (1 - η) := by
  have h1 : 1 - η ≠ 0 := sub_ne_zero.mpr hη.symm
  induction T with | zero => simp | succ T ih => rw [sum_range_succ, ih]; field_simp [h1]; ring
private lemma sqrt_sum_sq_le_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : √(∑ i ∈ s, f i ^ 2) ≤ ∑ i ∈ s, f i := by
  classical
  refine Real.sqrt_le_iff.mpr ⟨sum_nonneg hf, ?_⟩
  induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
    have := hf a (mem_insert_self a s); have := sum_nonneg fun i hi ↦ hf i (mem_insert_of_mem hi)
    have := ih fun i hi ↦ hf i (mem_insert_of_mem hi)
    rw [sum_insert ha, sum_insert ha, add_sq]; nlinarith
private lemma abs_sum_dotProduct_matrix_le {n : Type*} [Fintype n] [DecidableEq n] (T : ℕ)
    (M : ℕ → Matrix n n ℝ) {C : ℝ} (hC : 0 ≤ C) (hM : ∀ i < T, ‖M i‖ ≤ C) (u v : ℕ → n → ℝ) :
    |∑ i ∈ range T, u i ⬝ᵥ (M i *ᵥ v i)| ≤ C * finL2Norm T u * finL2Norm T v := by
  have h1 : |∑ i ∈ range T, u i ⬝ᵥ (M i *ᵥ v i)| ≤
      C * ∑ i ∈ range T, √(u i ⬝ᵥ u i) * √(v i ⬝ᵥ v i) := by
    rw [mul_sum]; refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦
      ((abs_dotProduct_mulVec_le (M i) (u i) (v i)).trans_eq (mul_assoc _ _ _)).trans
        (mul_le_mul_of_nonneg_right (hM i (mem_range.mp hi)) (by positivity)))
  have hcs := sum_mul_sq_le_sq_mul_sq (range T) (fun i ↦ √(u i ⬝ᵥ u i)) (fun i ↦ √(v i ⬝ᵥ v i))
  simp_rw [Real.sq_sqrt (dotProduct_self_nonneg' _)] at hcs
  have h2 : ∑ i ∈ range T, √(u i ⬝ᵥ u i) * √(v i ⬝ᵥ v i) ≤ finL2Norm T u * finL2Norm T v := by
    rw [finL2Norm_def, finL2Norm_def, ← Real.sqrt_mul (sum_nonneg fun _ _ ↦
      dotProduct_self_nonneg' _)]; exact Real.le_sqrt_of_sq_le hcs
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 hC)).trans_eq (by ring)
private lemma finL2Norm_shift_le {n : Type*} [Fintype n] (k T : ℕ) (u : ℕ → n → ℝ) :
    finL2Norm (T - k) (fun i ↦ u (i + k)) ≤ finL2Norm T u := by
  rw [finL2Norm_def, finL2Norm_def]; refine Real.sqrt_le_sqrt ?_
  rw [show ∑ i ∈ range (T - k), u (i + k) ⬝ᵥ u (i + k) = ∑ s ∈ Ico k T, u s ⬝ᵥ u s by
    rw [sum_Ico_eq_sum_range]; exact sum_congr rfl fun i _ ↦ by rw [add_comm i k],
    ← Nat.Ico_zero_eq_range]
  exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left (Nat.zero_le k))
    fun _ _ _ ↦ dotProduct_self_nonneg' _
private lemma finL2Norm_upperTriangular_geom_le {n : Type*} [Fintype n] [DecidableEq n]
    (T : ℕ) (K : ℕ → ℕ → Matrix n n ℝ) {C η : ℝ} (hC : 0 ≤ C) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hK : ∀ i s, i ≤ s → s < T → ‖K i s‖ ≤ C * η ^ (s - i)) (u : ℕ → n → ℝ) :
    finL2Norm T (fun i ↦ ∑ s ∈ Ico i T, K i s *ᵥ u s) ≤
      C * ((1 - η ^ T) / (1 - η)) * finL2Norm T u := by
  set z := fun i ↦ ∑ s ∈ Ico i T, K i s *ᵥ u s
  have hsum_α : ∑ k ∈ range T, C * η ^ k = C * ((1 - η ^ T) / (1 - η)) := by
    rw [← mul_sum, geom_sum_eq_div hη1.ne T]
  rcases eq_or_lt_of_le (finL2Norm_nonneg T z) with hz0 | hzpos
  · rw [← hz0, ← hsum_α]
    exact mul_nonneg (sum_nonneg fun _ _ ↦ by positivity) (finL2Norm_nonneg _ _)
  · have hre : ∑ i ∈ range T, z i ⬝ᵥ z i =
        ∑ k ∈ range T, ∑ i ∈ range (T - k), z i ⬝ᵥ (K i (i + k) *ᵥ u (i + k)) := by
      dsimp only [z]; simp_rw [dotProduct_sum]; rw [sum_sigma', sum_sigma']
      refine sum_nbij' (fun p : Σ _ : ℕ, ℕ ↦ ⟨p.2 - p.1, p.1⟩) (fun q ↦ ⟨q.2, q.2 + q.1⟩)
        (fun ⟨_, _⟩ h ↦ by simp only [mem_sigma, mem_range, mem_Ico] at h ⊢; omega)
        (fun ⟨_, _⟩ h ↦ by simp only [mem_sigma, mem_range, mem_Ico] at h ⊢; omega)
        (fun ⟨_, _⟩ h ↦ Sigma.ext rfl (heq_of_eq (by simp at h; dsimp; omega)))
        (fun ⟨_, _⟩ _ ↦ Sigma.ext (by dsimp; omega) (heq_of_eq rfl))
        (fun ⟨_, _⟩ h ↦ by simp only [mem_sigma, mem_Ico] at h; simp [Nat.add_sub_of_le h.2.1])
    have hd : ∀ k ∈ range T, |∑ i ∈ range (T - k), z i ⬝ᵥ (K i (i + k) *ᵥ u (i + k))| ≤
        (C * η ^ k) * finL2Norm T z * finL2Norm T u := fun k hk ↦
      (abs_sum_dotProduct_matrix_le (T - k) (fun i ↦ K i (i + k)) (by positivity)
        (fun i hi ↦ by have := mem_range.mp hk; simpa using hK i (i + k) (by omega) (by omega)) z
        (fun i ↦ u (i + k))).trans (mul_le_mul (mul_le_mul_of_nonneg_left
          (finL2Norm_mono (Nat.sub_le T k) z) (by positivity)) (finL2Norm_shift_le k T u)
          (finL2Norm_nonneg _ _) (by positivity))
    have hsq : finL2Norm T z * finL2Norm T z ≤
        (C * ((1 - η ^ T) / (1 - η)) * finL2Norm T u) * finL2Norm T z := by
      rw [← sq, finL2Norm_sq]; refine (le_abs_self _).trans ?_; rw [hre]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hd).trans_eq ?_)
      rw [← hsum_α, sum_mul, sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
    exact le_of_mul_le_mul_right hsq hzpos
end PrivateHelpers

/-! ### Finite-horizon $\mathcal{H}_{\infty}$ closed-loop sequences and regret constants -/
section FiniteHorizonHInfDefinitions
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Finite-horizon closed-loop $\mathcal{H}_{\infty}$ transition $F_t^\infty = A - B K_t^\infty$. -/
noncomputable def hinfClosedLoopFiniteSeq (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (γ : ℝ) (T t : ℕ) : Matrix n n ℝ :=
  A - B * hinfGainFinite A B Q R QT γ T t
/-- Definitional formula for `hinfClosedLoopFiniteSeq`. -/
theorem hinfClosedLoopFiniteSeq_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (γ : ℝ) (T t : ℕ) : hinfClosedLoopFiniteSeq A B Q R QT
      γ T t = A - B * hinfGainFinite A B Q R QT γ T t := by unfold hinfClosedLoopFiniteSeq; rfl
private lemma hinfClosedLoopFiniteSeq_eq_fun (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (γ : ℝ) (T : ℕ) :
    hinfClosedLoopFiniteSeq A B Q R QT γ T = fun t ↦ A - B * hinfGainFinite A B Q R QT γ T t :=
  funext fun t ↦ hinfClosedLoopFiniteSeq_def A B Q R QT γ T t
/-- Finite-horizon backward Lyapunov matrix sequence $P_t^\infty$ along $K_t^\infty$. -/
noncomputable def hinfBackwardSeq (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (γ : ℝ) (T t : ℕ) : Matrix n n ℝ :=
  lyapunovBackwardIter A B Q R QT (hinfGainFinite A B Q R QT γ T) T t
/-- Definitional formula for `hinfBackwardSeq`. -/
theorem hinfBackwardSeq_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (γ : ℝ) (T t : ℕ) : hinfBackwardSeq A B Q R QT γ T t =
      lyapunovBackwardIter A B Q R QT (hinfGainFinite A B Q R QT γ T) T t := by
  unfold hinfBackwardSeq; rfl
omit [DecidableEq n] in
private lemma lqrClosedLoopFiniteSeq_eq_fun (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (T : ℕ) :
    lqrClosedLoopFiniteSeq A B Q R QT T = fun t ↦ A - B * lqrGainFiniteSeq A B Q R QT T t :=
  funext fun t ↦ lqrClosedLoopFiniteSeq_def A B Q R QT T t
/-- At $t = T$, `hinfBackwardSeq` equals $Q_T$. -/
@[simp] lemma hinfBackwardSeq_self (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (γ : ℝ) (T : ℕ) : hinfBackwardSeq A B Q R QT γ T T =
      QT := hinfBackwardSeq_def A B Q R QT γ T T ▸ lyapunovBackwardIter_self A B Q R QT _ T
/-- Backward one-step recursion for `hinfBackwardSeq` when $t < T$. -/
lemma hinfBackwardSeq_of_lt (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (γ : ℝ) {T t : ℕ} (ht : t < T) :
    hinfBackwardSeq A B Q R QT γ T t = (hinfClosedLoopFiniteSeq A B Q R QT γ T t)ᵀ *
      hinfBackwardSeq A B Q R QT γ T (t + 1) * hinfClosedLoopFiniteSeq A B Q R QT γ T t +
        Q + (hinfGainFinite A B Q R QT γ T t)ᵀ * R * hinfGainFinite A B Q R QT γ T t := by
  rw [hinfBackwardSeq_def, hinfBackwardSeq_def, hinfClosedLoopFiniteSeq_def]
  exact lyapunovBackwardIter_of_lt A B Q R QT _ T ht
/-- Positive semidefiniteness of `hinfBackwardSeq` when $Q, Q_T \succeq 0$ and $R \succ 0$. -/
lemma posSemidef_hinfBackwardSeq (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q QT : Matrix n n ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hQT : QT.PosSemidef) (γ : ℝ)
    (T t : ℕ) : (hinfBackwardSeq A B Q R QT γ T t).PosSemidef :=
  hinfBackwardSeq_def A B Q R QT γ T t ▸ posSemidef_lyapunovBackwardIter A B hQ hR hQT _ T t
/-- Linear dynamic regret constant $k_1'$ in Theorem 2. -/
noncomputable def hinfRegretK1Finite (Pbar Hbar : Matrix n n ℝ) (τBar ηBar X : ℝ) (T : ℕ) : ℝ :=
  2 * ‖Pbar‖ * (2 + 2 * τBar * ηBar * (2 + X) * ((1 - ηBar ^ T) / (1 - ηBar)) +
    τBar ^ 2 * ‖Hbar‖ * ‖Pbar‖ * ((1 - ηBar ^ T) ^ 2 / (1 - ηBar) ^ 2))
/-- Definitional formula for `hinfRegretK1Finite`. -/
theorem hinfRegretK1Finite_def (Pbar Hbar : Matrix n n ℝ) (τBar ηBar X : ℝ) (T : ℕ) :
    hinfRegretK1Finite Pbar Hbar τBar ηBar X T =
      2 * ‖Pbar‖ * (2 + 2 * τBar * ηBar * (2 + X) * ((1 - ηBar ^ T) / (1 - ηBar)) +
        τBar ^ 2 * ‖Hbar‖ * ‖Pbar‖ * ((1 - ηBar ^ T) ^ 2 / (1 - ηBar) ^ 2)) := by
  unfold hinfRegretK1Finite; rfl
/-- Quadratic dynamic regret constant $k_2'$ in Theorem 2. -/
noncomputable def hinfRegretK2Finite (Pbar Hbar : Matrix n n ℝ) (τBar ηBar : ℝ) (T : ℕ) : ℝ :=
  ‖Pbar‖ * (2 + τBar ^ 2 * ‖Hbar‖ * ‖Pbar‖ * ((1 - ηBar ^ T) ^ 2 / (1 - ηBar) ^ 2))
/-- Definitional formula for `hinfRegretK2Finite`. -/
theorem hinfRegretK2Finite_def (Pbar Hbar : Matrix n n ℝ) (τBar ηBar : ℝ) (T : ℕ) :
    hinfRegretK2Finite Pbar Hbar τBar ηBar T = ‖Pbar‖ *
      (2 + τBar ^ 2 * ‖Hbar‖ * ‖Pbar‖ * ((1 - ηBar ^ T) ^ 2 / (1 - ηBar) ^ 2)) := by
  unfold hinfRegretK2Finite; rfl
/-- Nonnegativity of `hinfRegretK1Finite` for $\bar{\tau}, X \ge 0$ and $0 \le \bar{\eta} < 1$. -/
theorem hinfRegretK1Finite_nonneg (Pbar Hbar : Matrix n n ℝ) {τBar ηBar X : ℝ}
    (hτ : 0 ≤ τBar) (hη0 : 0 ≤ ηBar) (hη1 : ηBar < 1) (hX : 0 ≤ X) (T : ℕ) :
    0 ≤ hinfRegretK1Finite Pbar Hbar τBar ηBar X T := by
  have := sub_pos.mpr hη1; have := sub_nonneg.mpr (pow_le_one₀ (n := T) hη0 hη1.le)
  rw [hinfRegretK1Finite_def]; positivity
/-- Nonnegativity of `hinfRegretK2Finite` when $0 \le \bar{\eta} < 1$. -/
theorem hinfRegretK2Finite_nonneg (Pbar Hbar : Matrix n n ℝ) {τBar ηBar : ℝ}
    (hη0 : 0 ≤ ηBar) (hη1 : ηBar < 1) (T : ℕ) :
    0 ≤ hinfRegretK2Finite Pbar Hbar τBar ηBar T := by
  have := sub_pos.mpr hη1; have := sub_nonneg.mpr (pow_le_one₀ (n := T) hη0 hη1.le)
  rw [hinfRegretK2Finite_def]; positivity
end FiniteHorizonHInfDefinitions

/-! ### Finite-horizon exponential stability for closed-loop sequences -/
section FiniteHorizonHInfStability
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

omit [DecidableEq m] in
private lemma norm_stateTransition_backward_lyapunov [Nonempty n] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) {Q QT Pbar : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef)
    (hR : R.PosDef) (hQT : (QT - Q).PosSemidef) (hPbar : Pbar.PosSemidef) {T : ℕ}
    (K : ℕ → Matrix m n ℝ) (P : ℕ → Matrix n n ℝ) (hPT : P T = QT)
    (hrec : ∀ t < T, P t = (A - B * K t)ᵀ * P (t + 1) * (A - B * K t) + Q + (K t)ᵀ * R * K t)
    (hP_psd : ∀ t ≤ T, (P t).PosSemidef) (hhigh : ∀ t ≤ T, (Pbar - P t).PosSemidef) :
    let τBar := √(hPbar.isHermitian.maxEigenvalue / hQ.isHermitian.minEigenvalue)
    let ηBar := √(1 - 1 / τBar ^ 2)
    0 ≤ ηBar ∧ ηBar < 1 ∧ ∀ {i j : ℕ}, i ≤ j → j ≤ T →
      ‖stateTransition (fun t ↦ A - B * K t) j i‖ ≤ τBar * ηBar ^ (j - i) := by
  have hstep : ∀ t < T, (P t - (A - B * K t)ᵀ * P (t + 1) * (A - B * K t) - Q).PosSemidef :=
    fun t ht ↦ (show P t - (A - B * K t)ᵀ * P (t + 1) * (A - B * K t) - Q = (K t)ᵀ * R * K t by
      rw [hrec t ht]; abel) ▸ posSemidef_transpose_mul_mul _ hR.posSemidef
  refine norm_stateTransition_le_of_lyapunov_ineq hQ hPbar hstep (fun t ht ↦ ?_) hhigh
  by_cases heqT : t = T
  · subst heqT; rwa [hPT]
  · exact (show P t - (A - B * K t)ᵀ * P (t + 1) * (A - B * K t) - Q + (A - B * K t)ᵀ *
      P (t + 1) * (A - B * K t) = P t - Q by abel) ▸ (hstep t (Nat.lt_of_le_of_ne ht heqT)).add
        (posSemidef_transpose_mul_mul (A - B * K t) (hP_psd (t + 1) (by omega)))
/-- Exponential decay bound $\|\Phi^\infty(j, i)\| \le \bar{\tau} \bar{\eta}^{j - i}$ for the
finite-horizon $\mathcal{H}_{\infty}$ closed-loop state transition matrix. -/
theorem norm_stateTransition_hinf_le [Nonempty n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QT Pbar : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    (hQT : (QT - Q).PosSemidef) (hPbar : Pbar.PosSemidef) (γ : ℝ) {T : ℕ}
    (hhigh : ∀ t ≤ T, (Pbar - hinfBackwardSeq A B Q R QT γ T t).PosSemidef) :
    let τBar := √(hPbar.isHermitian.maxEigenvalue / hQ.isHermitian.minEigenvalue)
    let ηBar := √(1 - 1 / τBar ^ 2)
    0 ≤ ηBar ∧ ηBar < 1 ∧ ∀ {i j : ℕ}, i ≤ j → j ≤ T →
      ‖stateTransition (hinfClosedLoopFiniteSeq A B Q R QT γ T) j i‖ ≤ τBar * ηBar ^ (j - i) := by
  have hQT_psd : QT.PosSemidef := by simpa only [sub_add_cancel] using hQT.add hQ.posSemidef
  rw [hinfClosedLoopFiniteSeq_eq_fun]; exact norm_stateTransition_backward_lyapunov A B hQ hR hQT
    hPbar _ _ (hinfBackwardSeq_self A B Q R QT γ T) (fun t ht ↦ hinfClosedLoopFiniteSeq_def A B
      Q R QT γ T t ▸ hinfBackwardSeq_of_lt A B Q R QT γ ht)
    (fun t _ ↦ posSemidef_hinfBackwardSeq A B hQ.posSemidef hR hQT_psd γ T t) hhigh
end FiniteHorizonHInfStability

/-! ### Seven-term disturbance-reality gap decomposition of finite-horizon regret -/
section FiniteHorizonRegretDecomposition
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
open Finset

omit [DecidableEq n] in
private lemma lyapunovBackwardIter_lqr_eq (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QT : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hQT : QT.PosSemidef) (T i : ℕ) (hi : i ≤ T) :
    lyapunovBackwardIter A B Q R QT (lqrGainFiniteSeq A B Q R QT T) T i =
      riccatiBackwardSeq A B Q R QT T i := by
  obtain ⟨k, hk⟩ : ∃ k, T - i = k := ⟨T - i, rfl⟩
  induction k generalizing i with | zero => rw [show i = T by omega]; simp | succ k ih =>
    rw [lyapunovBackwardIter_of_lt A B Q R QT _ T (by omega), ih (i + 1) (by omega) (by omega),
      lqrGainFiniteSeq_of_lt A B Q R QT (t := i) (by omega), riccatiBackwardSeq_of_lt A B Q R QT
        (t := i) (by omega), Matrix.riccatiStep_eq_joseph A B hQ hR
        (posSemidef_riccatiBackwardSeq A B hQ hR hQT T _)]; abel
private lemma offlineCostToGoConstFinite_eq_sum (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (QT : Matrix n n ℝ) (T : ℕ) (w : ℕ → n → ℝ) :
    offlineCostToGoConstFinite A B Q R QT T w 0 = ∑ i ∈ Finset.range T,
      (w i ⬝ᵥ costToGoLinearFinite A B Q R QT (lqrGainFiniteSeq A B Q R QT T) T w (i + 1) +
        w i ⬝ᵥ (riccatiBackwardSeq A B Q R QT T (i + 1) *ᵥ w i) -
        offlineGFinite A B Q R QT T w i ⬝ᵥ (lqrQuadCoupling B R
          (riccatiBackwardSeq A B Q R QT T (i + 1)) *ᵥ offlineGFinite A B Q R QT T w i)) := by
  let g := fun i ↦ w i ⬝ᵥ costToGoLinearFinite A B Q R QT (lqrGainFiniteSeq A B Q R QT T) T w
    (i + 1) + w i ⬝ᵥ (riccatiBackwardSeq A B Q R QT T (i + 1) *ᵥ w i) -
    offlineGFinite A B Q R QT T w i ⬝ᵥ (lqrQuadCoupling B R (riccatiBackwardSeq A B Q R QT T
      (i + 1)) *ᵥ offlineGFinite A B Q R QT T w i)
  have haux : ∀ k ≤ T, offlineCostToGoConstFinite A B Q R QT T w (T - k) =
      ∑ j ∈ range k, g (T - k + j) := fun k hk ↦ by
    induction k with | zero => simp | succ k ih =>
      have hsucc : T - (k + 1) + 1 = T - k := by omega
      rw [offlineCostToGoConstFinite_of_lt A B Q R QT (by omega) w, hsucc,
        ih (Nat.le_of_lt hk), sum_range_succ',
        show ∑ j ∈ range k, g (T - (k + 1) + (j + 1)) = ∑ j ∈ range k, g (T - k + j) from
          sum_congr rfl fun _ _ ↦ congrArg g (by omega)]
      dsimp only [g]; simp only [Nat.add_zero, hsucc]; ring
  simpa [g] using haux T le_rfl

/-- Extended quadratic difference representation of finite-horizon dynamic regret
$\mathcal{R}_T(\mathcal{H}_\infty, w)$ for an arbitrary disturbance signal $w$. -/
theorem finDynamicRegret_hinf_eq_quadratic_diff (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QT : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hQT : QT.PosSemidef) (γ : ℝ) (T : ℕ) (x₀ : n → ℝ) (w : ℕ → n → ℝ) :
    let KInf := hinfGainFinite A B Q R QT γ T; let K := lqrGainFiniteSeq A B Q R QT T
    let PInf := hinfBackwardSeq A B Q R QT γ T; let P := riccatiBackwardSeq A B Q R QT T
    let vInf := costToGoLinearFinite A B Q R QT KInf T
    let v := costToGoLinearFinite A B Q R QT K T
    let G := offlineGFinite A B Q R QT T; let H := fun i ↦ lqrQuadCoupling B R (P (i + 1))
    let uInf := policyControl A B x₀ (timeFeedbackPolicy KInf) w
    finDynamicRegret A B Q R QT T x₀ uInf w = x₀ ⬝ᵥ ((PInf 0 - P 0) *ᵥ x₀) +
      ∑ i ∈ Finset.range T, (2 * (x₀ ⬝ᵥ (((stateTransition
          (hinfClosedLoopFiniteSeq A B Q R QT γ T) (i + 1) 0)ᵀ * PInf (i + 1) -
          (stateTransition (fun t ↦ A - B * K t) (i + 1) 0)ᵀ * P (i + 1)) *ᵥ w i)) +
        w i ⬝ᵥ (vInf w (i + 1) - v w (i + 1)) +
        w i ⬝ᵥ ((PInf (i + 1) - P (i + 1)) *ᵥ w i) + G w i ⬝ᵥ (H i *ᵥ G w i)) := by
  intro KInf K PInf P vInf v G H uInf
  rw [finDynamicRegret_def, finiteHorizonCost_timeFeedback_eq_quadratic A B hQ.isHermitian.isSymm
      hR.isHermitian.isSymm hQT.isHermitian.isSymm KInf T x₀ w,
    finOfflineOptimalCost_eq_offlineOptimalControl A B hQ hR hQT T x₀ w,
    finiteHorizonCost_offlineOptimalControl_eq_quadratic A B hQ hR hQT T x₀ w,
    costToGoConstFinite_eq_sum A B Q R QT KInf T w (Nat.zero_le T),
    offlineCostToGoConstFinite_eq_sum A B Q R QT T w]
  have hPInf : ∀ t, lyapunovBackwardIter A B Q R QT KInf T t = PInf t :=
    fun t ↦ (hinfBackwardSeq_def A B Q R QT γ T t).symm
  have hv0 : x₀ ⬝ᵥ (vInf w 0 - v w 0) = ∑ i ∈ range T, 2 * (x₀ ⬝ᵥ (((stateTransition
      (hinfClosedLoopFiniteSeq A B Q R QT γ T) (i + 1) 0)ᵀ * PInf (i + 1) -
      (stateTransition (fun t ↦ A - B * K t) (i + 1) 0)ᵀ * P (i + 1)) *ᵥ w i)) := by
    dsimp only [vInf, v]; rw [costToGoLinearFinite_def, costToGoLinearFinite_def, Nat.sub_zero,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_sum,
      dotProduct_sum, ← mul_sub, ← sum_sub_distrib, mul_sum]; refine sum_congr rfl fun i hi ↦ ?_
    simp only [Nat.zero_add, hPInf]; rw [lyapunovBackwardIter_lqr_eq A B hQ hR hQT T (i + 1)
      (mem_range.mp hi), hinfClosedLoopFiniteSeq_eq_fun, sub_mulVec, ← mulVec_mulVec,
      ← mulVec_mulVec, dotProduct_sub]
  have hsum_q : (∑ i ∈ range T, (w i ⬝ᵥ vInf w (i + 1) + w i ⬝ᵥ (PInf (i + 1) *ᵥ w i))) -
      (∑ i ∈ range T, (w i ⬝ᵥ v w (i + 1) + w i ⬝ᵥ (P (i + 1) *ᵥ w i) -
        G w i ⬝ᵥ (H i *ᵥ G w i))) = ∑ i ∈ range T, (w i ⬝ᵥ (vInf w (i + 1) - v w (i + 1)) +
        w i ⬝ᵥ ((PInf (i + 1) - P (i + 1)) *ᵥ w i) + G w i ⬝ᵥ (H i *ᵥ G w i)) := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun i _ ↦ ?_
    dsimp only [vInf, v, PInf, P, G, H]; rw [dotProduct_sub, sub_mulVec, dotProduct_sub]; ring
  simp only [Nat.sub_zero, Nat.zero_add, hPInf]; change (_ + _ + _) - (_ + _ + _) = _
  rw [show ∀ a b c d e f : ℝ, (a + b + c) - (d + e + f) = (a - d) + (b - e) + (c - f) by
      intros; ring, ← dotProduct_sub, ← sub_mulVec, ← dotProduct_sub, hv0, hsum_q, add_assoc,
    ← sum_add_distrib]
  exact congrArg (x₀ ⬝ᵥ ((PInf 0 - P 0) *ᵥ x₀) + ·) (sum_congr rfl fun _ _ ↦ by ring)

/-- Seven-term disturbance-reality gap expansion of finite-horizon dynamic regret
$\mathcal{R}_T(\mathcal{H}_\infty, w) = \sum_{i=0}^{T-1}(f_i + g_i + a_i + b_i + c_i + d_i + e_i)$
around $w^\star$ with $\Delta w = w - w^\star$. -/
theorem finDynamicRegret_hinf_seven_term_decomp (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QT : Matrix n n ℝ} {R : Matrix m m ℝ} {γ : ℝ} {T : ℕ}
    (hadm : IsHInfAdmissibleFinite A B Q R QT γ T)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hQT : QT.PosSemidef) (x₀ : n → ℝ) (w : ℕ → n → ℝ) :
    let wStar := hinfWorstDisturbanceFinite A B Q R QT γ T x₀; let dw := w - wStar
    let KInf := hinfGainFinite A B Q R QT γ T; let K := lqrGainFiniteSeq A B Q R QT T
    let PInf := hinfBackwardSeq A B Q R QT γ T; let P := riccatiBackwardSeq A B Q R QT T
    let vInf := costToGoLinearFinite A B Q R QT KInf T
    let v := costToGoLinearFinite A B Q R QT K T
    let G := offlineGFinite A B Q R QT T; let H := fun i ↦ lqrQuadCoupling B R (P (i + 1))
    let uInf := policyControl A B x₀ (timeFeedbackPolicy KInf) w
    finDynamicRegret A B Q R QT T x₀ uInf w = ∑ i ∈ Finset.range T,
      (G dw i ⬝ᵥ (H i *ᵥ G dw i) + 2 * (G dw i ⬝ᵥ (H i *ᵥ G wStar i)) +
        2 * (x₀ ⬝ᵥ (((stateTransition (hinfClosedLoopFiniteSeq A B Q R QT γ T) (i + 1) 0)ᵀ *
            PInf (i + 1) - (stateTransition (fun t ↦ A - B * K t) (i + 1) 0)ᵀ * P (i + 1)) *ᵥ
          dw i)) +
        wStar i ⬝ᵥ (vInf dw (i + 1) - v dw (i + 1)) + dw i ⬝ᵥ (vInf w (i + 1) - v w (i + 1)) +
        dw i ⬝ᵥ ((PInf (i + 1) - P (i + 1)) *ᵥ dw i) +
        2 * (dw i ⬝ᵥ ((PInf (i + 1) - P (i + 1)) *ᵥ wStar i))) := by
  intro wStar dw KInf K PInf P vInf v G H uInf
  have hzero := finDynamicRegret_hinf_worstDisturbance hadm hQ hR hQT x₀
  have hw_split : w = wStar + dw := (add_sub_cancel wStar w).symm
  rw [show finDynamicRegret A B Q R QT T x₀ uInf w = finDynamicRegret A B Q R QT T x₀ uInf w -
      finDynamicRegret A B Q R QT T x₀ (policyControl A B x₀ (timeFeedbackPolicy KInf) wStar)
        wStar by rw [hzero, sub_zero], finDynamicRegret_hinf_eq_quadratic_diff A B hQ hR hQT γ T
          x₀ w, finDynamicRegret_hinf_eq_quadratic_diff A B hQ hR hQT γ T x₀ wStar]
  dsimp only [KInf, K, PInf, P, vInf, v, G, H]
  rw [sub_add_eq_sub_sub, add_sub_cancel_left, ← sum_sub_distrib]; refine sum_congr rfl fun i _ ↦ ?_
  have hPsymm : (PInf (i + 1) - P (i + 1)).IsSymm := (posSemidef_hinfBackwardSeq A B hQ hR hQT
    γ T (i + 1)).isHermitian.isSymm.sub (posSemidef_riccatiBackwardSeq A B hQ hR hQT T
      (i + 1)).isHermitian.isSymm
  have hHsymm : (H i).IsSymm := (posSemidef_lqrQuadCoupling B hR
    (posSemidef_riccatiBackwardSeq A B hQ hR hQT T (i + 1))).isHermitian.isSymm
  have hw_i : w i = wStar i + dw i := by simp [hw_split]
  set Ma := (stateTransition (hinfClosedLoopFiniteSeq A B Q R QT γ T) (i + 1) 0)ᵀ * PInf (i + 1) -
    (stateTransition (fun t ↦ A - B * K t) (i + 1) 0)ᵀ * P (i + 1)
  have ha : 2 * (x₀ ⬝ᵥ (Ma *ᵥ w i)) - 2 * (x₀ ⬝ᵥ (Ma *ᵥ wStar i)) = 2 * (x₀ ⬝ᵥ (Ma *ᵥ dw i)) := by
    rw [hw_i, mulVec_add, dotProduct_add]; ring
  have hbc : w i ⬝ᵥ (vInf w (i + 1) - v w (i + 1)) -
        wStar i ⬝ᵥ (vInf wStar (i + 1) - v wStar (i + 1)) =
      wStar i ⬝ᵥ (vInf dw (i + 1) - v dw (i + 1)) + dw i ⬝ᵥ (vInf w (i + 1) - v w (i + 1)) := by
    have hv_add : vInf w (i + 1) - v w (i + 1) =
        (vInf wStar (i + 1) - v wStar (i + 1)) + (vInf dw (i + 1) - v dw (i + 1)) := by
      dsimp only [vInf, v]; simp only [costToGoLinearFinite_def, hw_split, Pi.add_apply,
        mulVec_add, sum_add_distrib, smul_add]; abel
    rw [hw_i, add_dotProduct, hv_add, dotProduct_add]; ring
  have hde := hw_i ▸ isSymm_quad_add_sub hPsymm (wStar i) (dw i)
  have hfg : G w i ⬝ᵥ (H i *ᵥ G w i) - G wStar i ⬝ᵥ (H i *ᵥ G wStar i) = G dw i ⬝ᵥ (H i *ᵥ
      G dw i) + 2 * (G dw i ⬝ᵥ (H i *ᵥ G wStar i)) := by
    rw [show G w i = G wStar i + G dw i by dsimp only [G]; simp only [offlineGFinite_def,
      hw_split, Pi.add_apply, mulVec_add, sum_add_distrib]]
    exact isSymm_quad_add_sub hHsymm (G wStar i) (G dw i)
  dsimp only [Ma, KInf, K, PInf, P, vInf, v, G, H] at ha hbc hde hfg; linarith
end FiniteHorizonRegretDecomposition

/-! ### Finite-horizon dynamic regret upper bound (Theorem 2) -/
section FiniteHorizonRegretBounds
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
open Finset

private lemma norm_transpose_mul_sub_le {Φ₁ Φ₂ P₁ P₂ : Matrix n n ℝ} (c₁ c₂ : ℝ) (hc₁ : 0 ≤ c₁)
    (hΦ₁ : ‖Φ₁‖ ≤ c₁) (hΦ₂ : ‖Φ₂‖ ≤ c₁) (hP₁ : ‖P₁‖ ≤ c₂) (hP₂ : ‖P₂‖ ≤ c₂) :
    ‖Φ₁ᵀ * P₁ - Φ₂ᵀ * P₂‖ ≤ 2 * c₂ * c₁ := by
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  rw [opNorm_transpose_eq, opNorm_transpose_eq]; exact (add_le_add (mul_le_mul hΦ₁ hP₁
    (norm_nonneg _) hc₁) (mul_le_mul hΦ₂ hP₂ (norm_nonneg _) hc₁)).trans_eq (by ring)
private lemma finL2Norm_offlineGFinite_le [Nonempty n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QT Pbar : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    (hQT : (QT - Q).PosSemidef) (hPbar : Pbar.PosSemidef) {T : ℕ}
    (hP_le : ∀ t ≤ T, (Pbar - riccatiBackwardSeq A B Q R QT T t).PosSemidef) (u : ℕ → n → ℝ) :
    let τBar := √(hPbar.isHermitian.maxEigenvalue / hQ.isHermitian.minEigenvalue)
    let ηBar := √(1 - 1 / τBar ^ 2)
    finL2Norm T (offlineGFinite A B Q R QT T u) ≤
      ‖Pbar‖ * τBar * ((1 - ηBar ^ T) / (1 - ηBar)) * finL2Norm T u := by
  intro τBar ηBar; have hQT_psd : QT.PosSemidef := by simpa using hQT.add hQ.posSemidef
  obtain ⟨hη0, hη1, hPhi⟩ := norm_stateTransition_lqr_le A B hQ hR hQT hPbar hP_le
  have hτ0 : 0 ≤ τBar := Real.sqrt_nonneg _
  set Kg : ℕ → ℕ → Matrix n n ℝ := fun i s ↦ (stateTransition
    (lqrClosedLoopFiniteSeq A B Q R QT T) (s + 1) (i + 1))ᵀ *
      riccatiBackwardSeq A B Q R QT T (s + 1)
  have hG_eq : ∀ i, offlineGFinite A B Q R QT T u i = ∑ s ∈ Ico i T, Kg i s *ᵥ u s := fun i ↦ by
    rw [offlineGFinite_def, sum_Ico_eq_sum_range]
    exact sum_congr rfl fun j _ ↦ by dsimp only [Kg]; rw [mulVec_mulVec]
  have hKg : ∀ i s, i ≤ s → s < T → ‖Kg i s‖ ≤ ‖Pbar‖ * τBar * ηBar ^ (s - i) :=
    fun i s his hsT ↦ (norm_mul_le _ _).trans (by
      have hP := norm_le_of_posSemidef_sub
        (posSemidef_riccatiBackwardSeq A B hQ.posSemidef hR hQT_psd T _) (hP_le (s + 1) hsT)
      rw [opNorm_transpose_eq, ← show s + 1 - (i + 1) = s - i by omega]
      exact (mul_le_mul (hPhi (by omega) hsT) hP (norm_nonneg _) (by positivity)).trans_eq
        (by ring))
  rw [show finL2Norm T (offlineGFinite A B Q R QT T u) =
    finL2Norm T (fun i ↦ ∑ s ∈ Ico i T, Kg i s *ᵥ u s) by simp only [finL2Norm_def, hG_eq]]
  exact finL2Norm_upperTriangular_geom_le T Kg (by positivity) hη0 hη1 hKg u
private lemma sum_offlineGFinite_quadCoupling_gen [Nonempty n] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) {Q QT Pbar Hbar : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef)
    (hR : R.PosDef) (hQT : (QT - Q).PosSemidef) (hPbar : Pbar.PosSemidef) {T : ℕ}
    (hP_le : ∀ t ≤ T, (Pbar - riccatiBackwardSeq A B Q R QT T t).PosSemidef)
    (hH_le : ∀ i < T,
      (Hbar - lqrQuadCoupling B R (riccatiBackwardSeq A B Q R QT T (i + 1))).PosSemidef)
    (u v : ℕ → n → ℝ) :
    let τBar := √(hPbar.isHermitian.maxEigenvalue / hQ.isHermitian.minEigenvalue)
    let ηBar := √(1 - 1 / τBar ^ 2)
    ∑ i ∈ range T, offlineGFinite A B Q R QT T u i ⬝ᵥ (lqrQuadCoupling B R
        (riccatiBackwardSeq A B Q R QT T (i + 1)) *ᵥ offlineGFinite A B Q R QT T v i) ≤
      τBar ^ 2 * ‖Hbar‖ * ‖Pbar‖ ^ 2 * ((1 - ηBar ^ T) ^ 2 / (1 - ηBar) ^ 2) *
        finL2Norm T u * finL2Norm T v := by
  intro τBar ηBar; have hQT_psd : QT.PosSemidef := by simpa using hQT.add hQ.posSemidef
  obtain ⟨hη0, hη1, _⟩ := norm_stateTransition_lqr_le A B hQ hR hQT hPbar hP_le
  have hτ0 : 0 ≤ τBar := Real.sqrt_nonneg _; have hu0 := finL2Norm_nonneg T u
  have hfrac0 : 0 ≤ (1 - ηBar ^ T) / (1 - ηBar) :=
    div_nonneg (sub_nonneg.mpr (pow_le_one₀ hη0 hη1.le)) (sub_pos.mpr hη1).le
  have hb := abs_sum_dotProduct_matrix_le T
    (fun i ↦ lqrQuadCoupling B R (riccatiBackwardSeq A B Q R QT T (i + 1))) (norm_nonneg _)
    (fun i hi ↦ norm_le_of_posSemidef_sub (posSemidef_lqrQuadCoupling B hR
      (posSemidef_riccatiBackwardSeq A B hQ.posSemidef hR hQT_psd T (i + 1))) (hH_le i hi))
    (offlineGFinite A B Q R QT T u) (offlineGFinite A B Q R QT T v)
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_left (finL2Norm_offlineGFinite_le A B hQ hR hQT
      hPbar hP_le u) (norm_nonneg Hbar)) (finL2Norm_offlineGFinite_le A B hQ hR hQT hPbar
        hP_le v) (finL2Norm_nonneg _ _) (by positivity)
  refine ((le_abs_self _).trans (hb.trans hmul)).trans_eq ?_; rw [← div_pow]; ring
/-- Bilinear preview bound for $g_i = 2 \underline{G}_i(\Delta w)^\top H_i \underline{G}_i(u)$
when $\|u\|_T \le 1$. -/
theorem sum_offlineGFinite_quadCoupling_le [Nonempty n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QT Pbar Hbar : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    (hQT : (QT - Q).PosSemidef) (hPbar : Pbar.PosSemidef) {T : ℕ}
    (hP_le : ∀ t ≤ T, (Pbar - riccatiBackwardSeq A B Q R QT T t).PosSemidef)
    (hH_le : ∀ i < T,
      (Hbar - lqrQuadCoupling B R (riccatiBackwardSeq A B Q R QT T (i + 1))).PosSemidef)
    (dw u : ℕ → n → ℝ) (hu : finL2Norm T u ≤ 1) :
    let τBar := √(hPbar.isHermitian.maxEigenvalue / hQ.isHermitian.minEigenvalue)
    let ηBar := √(1 - 1 / τBar ^ 2)
    ∑ i ∈ Finset.range T, 2 * (offlineGFinite A B Q R QT T dw i ⬝ᵥ (lqrQuadCoupling B R
        (riccatiBackwardSeq A B Q R QT T (i + 1)) *ᵥ offlineGFinite A B Q R QT T u i)) ≤
      2 * τBar ^ 2 * finL2Norm T dw * ‖Hbar‖ * ‖Pbar‖ ^ 2 *
        ((1 - ηBar ^ T) ^ 2 / (1 - ηBar) ^ 2) := by
  intro τBar ηBar; have hτ0 : 0 ≤ τBar := Real.sqrt_nonneg _
  have hdw0 := finL2Norm_nonneg T dw; have hfrac0 : 0 ≤ (1 - ηBar ^ T) ^ 2 / (1 - ηBar) ^ 2 :=
    div_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [← mul_sum]; exact ((mul_le_mul_of_nonneg_left (sum_offlineGFinite_quadCoupling_gen A B hQ
    hR hQT hPbar hP_le hH_le dw u) (by norm_num)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu (by positivity)) (by norm_num))).trans_eq (by ring)
private lemma sum_a_term_le [Nonempty n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QT Pbar : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    (hQT : (QT - Q).PosSemidef) (hPbar : Pbar.PosSemidef) {γ X : ℝ} {T : ℕ}
    (x₀ : n → ℝ) (hx₀ : √(x₀ ⬝ᵥ x₀) ≤ X) (dw : ℕ → n → ℝ)
    (hP_le : ∀ t ≤ T, (Pbar - riccatiBackwardSeq A B Q R QT T t).PosSemidef)
    (hPInf_le : ∀ t ≤ T, (Pbar - hinfBackwardSeq A B Q R QT γ T t).PosSemidef) :
    let τBar := √(hPbar.isHermitian.maxEigenvalue / hQ.isHermitian.minEigenvalue)
    let ηBar := √(1 - 1 / τBar ^ 2)
    ∑ i ∈ range T, 2 * (x₀ ⬝ᵥ (((stateTransition (hinfClosedLoopFiniteSeq A B Q R QT γ T)
          (i + 1) 0)ᵀ * hinfBackwardSeq A B Q R QT γ T (i + 1) -
        (stateTransition (fun t ↦ A - B * lqrGainFiniteSeq A B Q R QT T t) (i + 1) 0)ᵀ *
          riccatiBackwardSeq A B Q R QT T (i + 1)) *ᵥ dw i)) ≤
      4 * X * ‖Pbar‖ * τBar * ηBar * ((1 - ηBar ^ T) / (1 - ηBar)) * finL2Norm T dw := by
  intro τBar ηBar; have hQT_psd : QT.PosSemidef := by simpa using hQT.add hQ.posSemidef
  obtain ⟨hη0, hη1, hPhi⟩ := norm_stateTransition_lqr_le A B hQ hR hQT hPbar hP_le
  obtain ⟨_, _, hPhiInf⟩ := norm_stateTransition_hinf_le A B hQ hR hQT hPbar γ hPInf_le
  have hτ0 : 0 ≤ τBar := Real.sqrt_nonneg _; have hX0 : 0 ≤ X := (Real.sqrt_nonneg _).trans hx₀
  set Ma : ℕ → Matrix n n ℝ := fun i ↦ (stateTransition (hinfClosedLoopFiniteSeq A B Q R QT
    γ T) (i + 1) 0)ᵀ * hinfBackwardSeq A B Q R QT γ T (i + 1) - (stateTransition (fun t ↦ A -
    B * lqrGainFiniteSeq A B Q R QT T t) (i + 1) 0)ᵀ * riccatiBackwardSeq A B Q R QT T (i + 1)
  have hMa : ∀ i < T, ‖Ma i‖ ≤ 2 * ‖Pbar‖ * τBar * ηBar ^ (i + 1) := fun i hi ↦
    (norm_transpose_mul_sub_le (τBar * ηBar ^ (i + 1)) ‖Pbar‖ (by positivity)
      (by simpa only [Nat.sub_zero] using hPhiInf (Nat.zero_le _) hi)
      (by simpa only [Nat.sub_zero, lqrClosedLoopFiniteSeq_eq_fun] using hPhi (Nat.zero_le _) hi)
      (norm_le_of_posSemidef_sub (posSemidef_hinfBackwardSeq A B hQ.posSemidef hR hQT_psd γ T _)
        (hPInf_le (i + 1) hi)) (norm_le_of_posSemidef_sub (posSemidef_riccatiBackwardSeq A B
        hQ.posSemidef hR hQT_psd T _) (hP_le (i + 1) hi))).trans_eq (by ring)
  have h1 : ∑ i ∈ range T, 2 * (x₀ ⬝ᵥ (Ma i *ᵥ dw i)) ≤ 4 * X * ‖Pbar‖ * τBar * ηBar *
      ∑ i ∈ range T, ηBar ^ i * √(dw i ⬝ᵥ dw i) := by
    rw [mul_sum]; refine sum_le_sum fun i hi ↦ (mul_le_mul_of_nonneg_left (((le_abs_self _).trans
      (abs_dotProduct_mulVec_le (Ma i) x₀ (dw i))).trans (mul_le_mul_of_nonneg_right (mul_le_mul
      (hMa i (mem_range.mp hi)) hx₀ (Real.sqrt_nonneg _) (by positivity)) (Real.sqrt_nonneg _)))
      (by norm_num)).trans_eq (by rw [pow_succ']; ring)
  have h2 : ∑ i ∈ range T, ηBar ^ i * √(dw i ⬝ᵥ dw i) ≤ ((1 - ηBar ^ T) / (1 - ηBar)) *
      finL2Norm T dw := by
    have hcs := sum_mul_sq_le_sq_mul_sq (range T) (fun i ↦ ηBar ^ i) fun i ↦ √(dw i ⬝ᵥ dw i)
    simp_rw [Real.sq_sqrt (dotProduct_self_nonneg' _)] at hcs; have hsq := Real.le_sqrt_of_sq_le hcs
    rw [Real.sqrt_mul (sum_nonneg fun _ _ ↦ sq_nonneg _), ← finL2Norm_def] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_right ((sqrt_sum_sq_le_sum (range T) (fun i ↦ ηBar ^ i)
      fun _ _ ↦ pow_nonneg hη0 _).trans_eq (geom_sum_eq_div hη1.ne T)) (finL2Norm_nonneg T dw))
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)
private lemma sum_v_diff_term_le [Nonempty n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QT Pbar : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    (hQT : (QT - Q).PosSemidef) (hPbar : Pbar.PosSemidef) {γ : ℝ} {T : ℕ}
    (hP_le : ∀ t ≤ T, (Pbar - riccatiBackwardSeq A B Q R QT T t).PosSemidef)
    (hPInf_le : ∀ t ≤ T, (Pbar - hinfBackwardSeq A B Q R QT γ T t).PosSemidef)
    (u z : ℕ → n → ℝ) :
    let τBar := √(hPbar.isHermitian.maxEigenvalue / hQ.isHermitian.minEigenvalue)
    let ηBar := √(1 - 1 / τBar ^ 2)
    ∑ i ∈ range T, u i ⬝ᵥ (costToGoLinearFinite A B Q R QT (hinfGainFinite A B Q R QT γ T)
        T z (i + 1) - costToGoLinearFinite A B Q R QT (lqrGainFiniteSeq A B Q R QT T) T z
        (i + 1)) ≤ 4 * ‖Pbar‖ * τBar * ηBar * ((1 - ηBar ^ T) / (1 - ηBar)) *
          finL2Norm T u * finL2Norm T z := by
  intro τBar ηBar; have hQT_psd : QT.PosSemidef := by simpa using hQT.add hQ.posSemidef
  obtain ⟨hη0, hη1, hPhi⟩ := norm_stateTransition_lqr_le A B hQ hR hQT hPbar hP_le
  obtain ⟨_, _, hPhiInf⟩ := norm_stateTransition_hinf_le A B hQ hR hQT hPbar γ hPInf_le
  have hτ0 : 0 ≤ τBar := Real.sqrt_nonneg _
  cases T with | zero => simp | succ T' =>
    set Kv : ℕ → ℕ → Matrix n n ℝ := fun i s ↦ (stateTransition (hinfClosedLoopFiniteSeq A B Q
      R QT γ (T' + 1)) (s + 2) (i + 1))ᵀ * hinfBackwardSeq A B Q R QT γ (T' + 1) (s + 2) -
      (stateTransition (fun t ↦ A - B * lqrGainFiniteSeq A B Q R QT (T' + 1) t) (s + 2)
        (i + 1))ᵀ * riccatiBackwardSeq A B Q R QT (T' + 1) (s + 2)
    set z' : ℕ → n → ℝ := fun s ↦ z (s + 1); set C := 2 * ‖Pbar‖ * τBar * ηBar
    have hv_eq (i : ℕ) : costToGoLinearFinite A B Q R QT (hinfGainFinite A B Q R QT γ (T' + 1))
        (T' + 1) z (i + 1) - costToGoLinearFinite A B Q R QT (lqrGainFiniteSeq A B Q R QT
        (T' + 1)) (T' + 1) z (i + 1) = (2 : ℝ) • ∑ s ∈ Ico i T', Kv i s *ᵥ z' s := by
      rw [costToGoLinearFinite_def, costToGoLinearFinite_def, ← smul_sub, ← sum_sub_distrib]
      congr 1; rw [show T' + 1 - (i + 1) = T' - i by omega, sum_Ico_eq_sum_range]
      refine sum_congr rfl fun j hj ↦ ?_; have := mem_range.mp hj
      rw [show (i + 1) + j + 1 = i + j + 2 by omega, show (i + 1) + j = i + j + 1 by omega]
      dsimp only [Kv, z']; rw [sub_mulVec, mulVec_mulVec, mulVec_mulVec,
        ← hinfClosedLoopFiniteSeq_eq_fun, ← hinfBackwardSeq_def,
        lyapunovBackwardIter_lqr_eq A B hQ.posSemidef hR hQT_psd (T' + 1) (i + j + 2) (by omega)]
    have hC0 : 0 ≤ C := by dsimp [C]; positivity
    have hKv : ∀ i s, i ≤ s → s < T' → ‖Kv i s‖ ≤ C * ηBar ^ (s - i) := fun i s his hsT ↦
      (norm_transpose_mul_sub_le (τBar * ηBar ^ (s + 2 - (i + 1))) ‖Pbar‖ (by positivity)
        (hPhiInf (by omega) (by omega))
        (by simpa only [lqrClosedLoopFiniteSeq_eq_fun] using hPhi (by omega) (by omega))
        (norm_le_of_posSemidef_sub (posSemidef_hinfBackwardSeq A B hQ.posSemidef hR hQT_psd γ _ _)
          (hPInf_le (s + 2) (by omega))) (norm_le_of_posSemidef_sub
          (posSemidef_riccatiBackwardSeq A B hQ.posSemidef hR hQT_psd _ _)
          (hP_le (s + 2) (by omega)))).trans_eq (by
        rw [show s + 2 - (i + 1) = (s - i) + 1 by omega, pow_succ']; dsimp [C]; ring)
    have hfrac : (1 - ηBar ^ T') / (1 - ηBar) ≤ (1 - ηBar ^ (T' + 1)) / (1 - ηBar) :=
      div_le_div_of_nonneg_right (by have := mul_le_of_le_one_right (pow_nonneg hη0 T') hη1.le
                                     rw [← pow_succ] at this; linarith) (sub_pos.mpr hη1).le
    have hfrac0 : 0 ≤ (1 - ηBar ^ (T' + 1)) / (1 - ηBar) :=
      div_nonneg (sub_nonneg.mpr (pow_le_one₀ hη0 hη1.le)) (sub_pos.mpr hη1).le
    have hz' : finL2Norm T' z' ≤ finL2Norm (T' + 1) z := by
      simpa only [show T' + 1 - 1 = T' by omega] using finL2Norm_shift_le 1 (T' + 1) z
    simp_rw [hv_eq, dotProduct_smul, smul_eq_mul, ← mul_sum]
    rw [sum_range_succ, Ico_self, sum_empty, dotProduct_zero, add_zero]
    have hcs := ((le_abs_self _).trans (abs_sum_dotProduct_le_finL2Norm T' u _)).trans (mul_le_mul
      (finL2Norm_mono (Nat.le_succ T') u) ((finL2Norm_upperTriangular_geom_le T' Kv hC0 hη0 hη1 hKv
        z').trans (mul_le_mul (mul_le_mul_of_nonneg_left hfrac hC0) hz' (finL2Norm_nonneg _ _)
        (mul_nonneg hC0 hfrac0))) (finL2Norm_nonneg _ _) (finL2Norm_nonneg _ _))
    exact (mul_le_mul_of_nonneg_left hcs (by norm_num)).trans_eq (by dsimp [C]; ring)
/-- **Theorem 2 (, `main.tex:423-518`)**: under finite-horizon
$\gamma$-admissibility with $\|w^\star\|_T = 1$, $\|x_0\| \le X$, $\|w\|_T \le 1$, and uniform
Loewner bounds $P_t, P_t^\infty \preceq \bar{P}'$ and $H_i \preceq \bar{H}$,
$\mathcal{R}_T(\mathcal{H}_\infty, w) \le k_1' \|\Delta w\|_T + k_2' \|\Delta w\|_T^2$
with $k_1', k_2' \ge 0$. -/
theorem hinf_finiteHorizon_regret_bound [Nonempty n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q QT Pbar Hbar : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    (hQT : (QT - Q).PosSemidef) {γ X : ℝ} {T : ℕ} {x₀ : n → ℝ}
    (hadmInit : IsHInfAdmissibleInitFinite A B Q R QT T γ x₀) (hx₀ : √(x₀ ⬝ᵥ x₀) ≤ X)
    {w : ℕ → n → ℝ} (hw : finL2Norm T w ≤ 1) (hPbar : Pbar.PosSemidef)
    (hP_le : ∀ t ≤ T, (Pbar - riccatiBackwardSeq A B Q R QT T t).PosSemidef)
    (hPInf_le : ∀ t ≤ T, (Pbar - hinfBackwardSeq A B Q R QT γ T t).PosSemidef)
    (hH_le : ∀ i < T,
      (Hbar - lqrQuadCoupling B R (riccatiBackwardSeq A B Q R QT T (i + 1))).PosSemidef) :
    let τBar := √(hPbar.isHermitian.maxEigenvalue / hQ.isHermitian.minEigenvalue)
    let ηBar := √(1 - 1 / τBar ^ 2)
    let k₁' := hinfRegretK1Finite Pbar Hbar τBar ηBar X T
    let k₂' := hinfRegretK2Finite Pbar Hbar τBar ηBar T
    let wStar := hinfWorstDisturbanceFinite A B Q R QT γ T x₀
    let uInf := policyControl A B x₀ (timeFeedbackPolicy (hinfGainFinite A B Q R QT γ T)) w
    0 ≤ k₁' ∧ 0 ≤ k₂' ∧ finDynamicRegret A B Q R QT T x₀ uInf w ≤
      k₁' * finL2Norm T (w - wStar) + k₂' * finL2Norm T (w - wStar) ^ 2 := by
  intro τBar ηBar k₁' k₂' wStar uInf; rcases hadmInit with ⟨hadm, hwStar_norm⟩
  have hQT_psd : QT.PosSemidef := by simpa using hQT.add hQ.posSemidef
  obtain ⟨hη0, hη1, _⟩ := norm_stateTransition_lqr_le A B hQ hR hQT hPbar hP_le
  have hτ0 : 0 ≤ τBar := Real.sqrt_nonneg _; have hX0 : 0 ≤ X := (Real.sqrt_nonneg _).trans hx₀
  refine ⟨hinfRegretK1Finite_nonneg Pbar Hbar hτ0 hη0 hη1 hX0 T,
    hinfRegretK2Finite_nonneg Pbar Hbar hη0 hη1 T, ?_⟩
  set dw : ℕ → n → ℝ := w - wStar
  have hdP : ∀ t ≤ T, ‖hinfBackwardSeq A B Q R QT γ T t -
      riccatiBackwardSeq A B Q R QT T t‖ ≤ 2 * ‖Pbar‖ := fun t ht ↦ (norm_sub_le _ _).trans (by
    linarith [norm_le_of_posSemidef_sub (posSemidef_hinfBackwardSeq A B hQ.posSemidef hR hQT_psd γ
      T t) (hPInf_le t ht), norm_le_of_posSemidef_sub (posSemidef_riccatiBackwardSeq A B
      hQ.posSemidef hR hQT_psd T t) (hP_le t ht)])
  have hb_f := sum_offlineGFinite_quadCoupling_gen A B hQ hR hQT hPbar hP_le hH_le dw dw
  have hb_g := sum_offlineGFinite_quadCoupling_le A B hQ hR hQT hPbar hP_le hH_le dw wStar
    hwStar_norm.le; have hb_a := sum_a_term_le A B hQ hR hQT hPbar x₀ hx₀ dw hP_le hPInf_le
  have hb_b := sum_v_diff_term_le A B hQ hR hQT hPbar hP_le hPInf_le wStar dw
  have hb_c := sum_v_diff_term_le A B hQ hR hQT hPbar hP_le hPInf_le dw w
  have hb_d : ∑ i ∈ range T, dw i ⬝ᵥ ((hinfBackwardSeq A B Q R QT γ T (i + 1) -
      riccatiBackwardSeq A B Q R QT T (i + 1)) *ᵥ dw i) ≤ 2 * ‖Pbar‖ * finL2Norm T dw ^ 2 := by
    rw [finL2Norm_sq, mul_sum]; refine sum_le_sum fun i hi ↦ (dotProduct_mulVec_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hdP (i + 1) (mem_range.mp hi)) (dotProduct_self_nonneg' _))
  have hb_e : ∑ i ∈ range T, 2 * (dw i ⬝ᵥ ((hinfBackwardSeq A B Q R QT γ T (i + 1) -
      riccatiBackwardSeq A B Q R QT T (i + 1)) *ᵥ wStar i)) ≤ 4 * ‖Pbar‖ * finL2Norm T dw := by
    rw [← mul_sum]; exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (abs_sum_dotProduct_matrix_le T (fun i ↦ hinfBackwardSeq A B Q R QT γ T (i + 1) -
        riccatiBackwardSeq A B Q R QT T (i + 1)) (by positivity) (fun i hi ↦ hdP (i + 1) hi) dw
        wStar)) (by norm_num)).trans_eq (by rw [hwStar_norm]; ring)
  have hc' := hb_c.trans (mul_le_mul_of_nonneg_left hw (by
    have := sub_pos.mpr hη1; have := sub_nonneg.mpr (pow_le_one₀ (n := T) hη0 hη1.le)
    have := finL2Norm_nonneg T dw; positivity))
  rw [show finL2Norm T wStar = 1 from hwStar_norm] at hb_b
  have hdec := finDynamicRegret_hinf_seven_term_decomp A B hadm hQ.posSemidef hR hQT_psd x₀ w
  dsimp only at hdec hb_f hb_g hb_a ⊢; simp only [sum_add_distrib] at hdec
  obtain ⟨tB, htB⟩ : ∃ r : ℝ, r = _ := ⟨τBar, rfl⟩
  dsimp only [k₁', k₂', τBar, ηBar] at hb_b hc' htB ⊢
  rw [hinfRegretK1Finite_def, hinfRegretK2Finite_def]
  rw [← htB] at hb_f hb_g hb_a hb_b hc' ⊢
  obtain ⟨eB, heB⟩ : ∃ r : ℝ, r = √(1 - 1 / tB ^ 2) := ⟨_, rfl⟩
  rw [← heB] at hb_f hb_g hb_a hb_b hc' ⊢
  exact (hdec.trans_le (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add hb_f hb_g) hb_a) hb_b) hc') hb_d) hb_e)).trans_eq (by ring)

/-- Corollary of Theorem 2 for disturbances $w \in \bar{\mathcal{L}}_2$ (`UnitBallL2 w`). -/
theorem hinf_finiteHorizon_regret_bound_of_unitBallL2 [Nonempty n] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) {Q QT Pbar Hbar : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hQT : (QT - Q).PosSemidef) {γ X : ℝ} {T : ℕ}
    {x₀ : n → ℝ} (hadmInit : IsHInfAdmissibleInitFinite A B Q R QT T γ x₀)
    (hx₀ : √(x₀ ⬝ᵥ x₀) ≤ X) {w : ℕ → n → ℝ} (hw : UnitBallL2 w) (hPbar : Pbar.PosSemidef)
    (hP_le : ∀ t ≤ T, (Pbar - riccatiBackwardSeq A B Q R QT T t).PosSemidef)
    (hPInf_le : ∀ t ≤ T, (Pbar - hinfBackwardSeq A B Q R QT γ T t).PosSemidef)
    (hH_le : ∀ i < T,
      (Hbar - lqrQuadCoupling B R (riccatiBackwardSeq A B Q R QT T (i + 1))).PosSemidef) :
    let τBar := √(hPbar.isHermitian.maxEigenvalue / hQ.isHermitian.minEigenvalue)
    let ηBar := √(1 - 1 / τBar ^ 2)
    let k₁' := hinfRegretK1Finite Pbar Hbar τBar ηBar X T
    let k₂' := hinfRegretK2Finite Pbar Hbar τBar ηBar T
    let wStar := hinfWorstDisturbanceFinite A B Q R QT γ T x₀
    let uInf := policyControl A B x₀ (timeFeedbackPolicy (hinfGainFinite A B Q R QT γ T)) w
    0 ≤ k₁' ∧ 0 ≤ k₂' ∧ finDynamicRegret A B Q R QT T x₀ uInf w ≤
      k₁' * finL2Norm T (w - wStar) + k₂' * finL2Norm T (w - wStar) ^ 2 :=
  hinf_finiteHorizon_regret_bound A B hQ hR hQT hadmInit hx₀
    ((finL2Norm_le_infL2Norm_of_isL2Signal hw.1 T).trans hw.2) hPbar hP_le hPInf_le hH_le
end FiniteHorizonRegretBounds
end Papers.arxiv_2203_16237
end
