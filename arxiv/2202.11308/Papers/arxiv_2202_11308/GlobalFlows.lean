module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Guo Liu, Zibu Liu, "Convergence of
   Oja's online principal component flow", arXiv:2202.11308, https://arxiv.org/abs/2202.11308.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
public import Papers.arxiv_2202_11308.Defs

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Global Matrix Flows on `O(n)`

Formalization of global existence, uniqueness, orthogonality invariance, and semigroup flow
properties on `O(n)` for Oja's online PCA flow (`ojaFlowSol`) and the two generalized
Landau–Lifshitz–Gilbert flows (`ojaLLGSol` and `brockettLLGSol`) from Jian-Guo Liu and Zibu Liu,
*Convergence of Oja's online principal component flow* (`arXiv:2202.11308`).

## Source correspondence

- Global existence and uniqueness on `O(n)` (`\eqref{eq:finvODE}`, `\eqref{eq:LLGtildeg}`,
  `\eqref{eq:LLGg}`): `norm_sq_of_mem_orthogonalGroup`, `norm_of_mem_orthogonalGroup`,
  `mem_closedBall_of_mem_orthogonalGroup`, `exists_lipschitzOnWith_closedBall_of_contDiff`,
  `existsUnique_flow_of_lipschitzOn_mul_skew`, `existsUnique_flow_of_contDiff_mul_skew`,
  `ojaFlowSol`, `ojaLLGSol`, `brockettLLGSol`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix Filter Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace BigOperators NNReal

namespace Papers.arxiv_2202_11308

section GlobalFlows

variable {n : ℕ}

/-- Every orthogonal matrix `Q ∈ O(n)` has squared Frobenius norm `‖Q‖ ^ 2 = n`. -/
theorem norm_sq_of_mem_orthogonalGroup {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : ‖Q‖ ^ 2 = n := by
  have hQtQ := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, hQtQ]; simp [Matrix.trace]

/-- Every orthogonal matrix `Q ∈ O(n)` has Frobenius norm `‖Q‖ = √n`. -/
theorem norm_of_mem_orthogonalGroup {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : ‖Q‖ = Real.sqrt n := by
  rw [← Real.sqrt_sq (norm_nonneg Q), norm_sq_of_mem_orthogonalGroup hQ]

/-- Every orthogonal matrix lies in the Frobenius closed ball of radius `√n + 1`. -/
theorem mem_closedBall_of_mem_orthogonalGroup {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Q ∈ Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℝ) (Real.sqrt n + 1) := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_of_mem_orthogonalGroup hQ]; linarith

private lemma frobenius_inner_smul_right (r : ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]
private def radialCutoff (R : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if ‖Q‖ ≤ R then Q else (R / ‖Q‖) • Q
private lemma radialCutoff_eq_self {R : ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℝ) R) : radialCutoff R Q = Q := by
  simp [radialCutoff, show ‖Q‖ ≤ R by simpa [Metric.mem_closedBall, dist_zero_right] using hQ]
private lemma radialCutoff_mem_closedBall {R : ℝ} (hR : 0 ≤ R) (Q : Matrix (Fin n) (Fin n) ℝ) :
    radialCutoff R Q ∈ Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℝ) R := by
  rw [Metric.mem_closedBall, dist_zero_right]; by_cases h : ‖Q‖ ≤ R
  · simp [radialCutoff, h]
  · have hp : 0 < ‖Q‖ := hR.trans_lt (lt_of_not_ge h)
    rw [radialCutoff, ite_eq_right_iff.mpr fun h' ↦ absurd h' h, norm_smul, Real.norm_eq_abs,
      abs_div, abs_of_nonneg hR, abs_of_pos hp, div_mul_cancel₀ _ hp.ne']
private lemma inner_sub_radialCutoff_nonpos {R : ℝ} (hR : 0 ≤ R) {Q Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z ∈ Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℝ) R) :
    ⟪Q - radialCutoff R Q, Z - radialCutoff R Q⟫_ℝ ≤ 0 := by
  by_cases h : ‖Q‖ ≤ R
  · simp [radialCutoff, h]
  · have hlt := lt_of_not_ge h; have hp := hR.trans_lt hlt
    have hZn : ‖Z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hZ
    rw [show Q - radialCutoff R Q = (1 - R / ‖Q‖) • Q by simp [radialCutoff, h, sub_smul],
      show Z - radialCutoff R Q = Z - (R / ‖Q‖) • Q by simp [radialCutoff, h],
      Matrix.frobenius_inner_smul_left, conj_trivial]
    refine mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ((div_le_one hp).mpr hlt.le)) ?_
    rw [inner_sub_right, frobenius_inner_smul_right, real_inner_self_eq_norm_sq,
      show (R / ‖Q‖) * ‖Q‖ ^ 2 = R * ‖Q‖ by field_simp [hp.ne']]
    linarith [(real_inner_le_norm Q Z).trans (mul_le_mul_of_nonneg_left hZn (norm_nonneg Q))]
private lemma lipschitzWith_one_radialCutoff {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith 1 (radialCutoff (n := n) R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  set px := radialCutoff R x; set py := radialCutoff R y
  have h1 := inner_sub_radialCutoff_nonpos hR (radialCutoff_mem_closedBall hR y) (Q := x)
  have h2 := inner_sub_radialCutoff_nonpos hR (radialCutoff_mem_closedBall hR x) (Q := y)
  have heq : ⟪x - px, py - px⟫_ℝ + ⟪y - py, px - py⟫_ℝ =
      ⟪px - py, px - py⟫_ℝ - ⟪x - y, px - py⟫_ℝ := by
    rw [show py - px = -(px - py) by abel, inner_neg_right, ← inner_neg_left, ← inner_add_left,
      show -(x - px) + (y - py) = (px - py) - (x - y) by abel, inner_sub_left]
  have hsum : ‖px - py‖ ^ 2 ≤ ‖x - y‖ * ‖px - py‖ := by
    rw [← real_inner_self_eq_norm_sq]
    exact (by linarith : ⟪px - py, px - py⟫_ℝ ≤ _).trans (real_inner_le_norm _ _)
  rcases eq_or_ne ‖px - py‖ 0 with h0 | h0
  · simp [h0]
  · nlinarith [lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)]
private lemma radialCutoff_mul_inner_self_eq_zero (R : ℝ) (Q Ω : Matrix (Fin n) (Fin n) ℝ)
    (hΩ : Ωᵀ = -Ω) : ⟪Q, radialCutoff R Q * Ω⟫_ℝ = 0 := by
  have htr : ((Qᵀ * Q) * Ω).trace = 0 := by
    have h : ((Qᵀ * Q) * Ω).trace = -((Qᵀ * Q) * Ω).trace := calc
      ((Qᵀ * Q) * Ω).trace = (((Qᵀ * Q) * Ω)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = ((-Ω) * (Qᵀ * Q)).trace := by simp [Matrix.transpose_mul, hΩ]
      _ = -((Qᵀ * Q) * Ω).trace := by rw [Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm]
    linarith
  have him (c : ℝ) : ⟪Q, (c • Q) * Ω⟫_ℝ = 0 := by
    rw [Matrix.smul_mul, frobenius_inner_smul_right,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, htr, mul_zero]
  by_cases h : ‖Q‖ ≤ R
  · simpa [radialCutoff, h] using him 1
  · simpa [radialCutoff, h] using him (R / ‖Q‖)
private lemma mem_orthogonalGroup_of_hasDerivAt_mul_skew_all {Q Ω : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hQ0 : Q 0 ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hΩ : ∀ t, (Ω t)ᵀ = -Ω t)
    (hQ : ∀ t, HasDerivAt Q (Q t * Ω t) t) (t : ℝ) :
    Q t ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rcases le_total 0 t with ht | ht
  · exact mem_orthogonalGroup_of_hasDerivAt_mul_skew hQ0 (fun s _ ↦ hΩ s) (fun s _ ↦ hQ s) t ht
  · have hQrev : ∀ s ≥ 0, HasDerivAt (fun u ↦ Q (-u)) (Q (-s) * (-Ω (-s))) s := fun s _ ↦
      hasDerivAt_matrix_iff.mpr fun r c ↦ by
        simpa only [zero_sub, Matrix.mul_neg, Matrix.neg_apply, neg_mul] using
          ((hasDerivAt_matrix_iff.mp (hQ (0 - s))) r c).comp_const_sub (0 : ℝ) s
    simpa using mem_orthogonalGroup_of_hasDerivAt_mul_skew (by simpa using hQ0)
      (fun s _ ↦ by rw [Matrix.transpose_neg, hΩ (-s)]) hQrev (-t) (by linarith)

private def BoundedLipOn {β : Type*} [SeminormedAddCommGroup β]
    (f : Matrix (Fin n) (Fin n) ℝ → β) (s : Set (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  ∃ (B : ℝ) (K : ℝ≥0), 0 ≤ B ∧ (∀ Q ∈ s, ‖f Q‖ ≤ B) ∧ LipschitzOnWith K f s
section BoundedLip
variable {β γ δ : Type*} [SeminormedAddCommGroup β] [SeminormedAddCommGroup γ]
  [SeminormedAddCommGroup δ] {s : Set (Matrix (Fin n) (Fin n) ℝ)}
private lemma bl_const (c : β) : BoundedLipOn (fun _ : Matrix (Fin n) (Fin n) ℝ ↦ c) s :=
  ⟨‖c‖, 0, norm_nonneg c, fun _ _ ↦ le_rfl, (LipschitzWith.const' c).lipschitzOnWith⟩
private lemma bl_id {R : ℝ} (hR : 0 ≤ R) :
    BoundedLipOn (fun Q : Matrix (Fin n) (Fin n) ℝ ↦ Q) (Metric.closedBall 0 R) :=
  ⟨R, 1, hR, fun _ hQ ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hQ,
    LipschitzWith.id.lipschitzOnWith⟩
private lemma bl_of_lip {f : Matrix (Fin n) (Fin n) ℝ → β} {K : ℝ≥0} {R : ℝ} (hR : 0 ≤ R)
    (hf : LipschitzOnWith K f (Metric.closedBall 0 R)) :
    BoundedLipOn f (Metric.closedBall 0 R) :=
  ⟨‖f 0‖ + K * R, K, by positivity, fun Q hQ ↦ by
    have hd : ‖f Q - f 0‖ ≤ K * ‖Q‖ := by
      simpa [dist_eq_norm] using hf.dist_le_mul Q hQ 0 (Metric.mem_closedBall_self hR)
    have hQn : ‖Q‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hQ
    nlinarith [norm_sub_norm_le (f Q) (f 0), K.coe_nonneg], hf⟩
private lemma bl_sub {f g : Matrix (Fin n) (Fin n) ℝ → β} (hf : BoundedLipOn f s)
    (hg : BoundedLipOn g s) : BoundedLipOn (fun Q ↦ f Q - g Q) s :=
  let ⟨Bf, Kf, hBf, hfb, hfl⟩ := hf; let ⟨Bg, Kg, hBg, hgb, hgl⟩ := hg
  ⟨Bf + Bg, Kf + Kg, add_nonneg hBf hBg,
    fun Q hQ ↦ (norm_sub_le _ _).trans (add_le_add (hfb Q hQ) (hgb Q hQ)), hfl.sub hgl⟩
private lemma bl_add {f g : Matrix (Fin n) (Fin n) ℝ → β} (hf : BoundedLipOn f s)
    (hg : BoundedLipOn g s) : BoundedLipOn (fun Q ↦ f Q + g Q) s :=
  let ⟨Bf, Kf, hBf, hfb, hfl⟩ := hf; let ⟨Bg, Kg, hBg, hgb, hgl⟩ := hg
  ⟨Bf + Bg, Kf + Kg, add_nonneg hBf hBg,
    fun Q hQ ↦ (norm_add_le _ _).trans (add_le_add (hfb Q hQ) (hgb Q hQ)), hfl.add hgl⟩
private lemma bl_transpose {f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hf : BoundedLipOn f s) : BoundedLipOn (fun Q ↦ (f Q)ᵀ) s :=
  let ⟨B, K, hB, hb, hl⟩ := hf
  ⟨B, K, hB, fun Q hQ ↦ by simpa [Matrix.frobenius_norm_transpose] using hb Q hQ,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      simpa [dist_eq_norm, ← Matrix.transpose_sub, Matrix.frobenius_norm_transpose] using
        hl.dist_le_mul x hx y hy⟩
private lemma bl_bilin (op : β → γ → δ) (hL : ∀ x₁ x₂ y, op (x₁ - x₂) y = op x₁ y - op x₂ y)
    (hR : ∀ x y₁ y₂, op x (y₁ - y₂) = op x y₁ - op x y₂) (hn : ∀ x y, ‖op x y‖ ≤ ‖x‖ * ‖y‖)
    {f : Matrix (Fin n) (Fin n) ℝ → β} {g : Matrix (Fin n) (Fin n) ℝ → γ}
    (hf : BoundedLipOn f s) (hg : BoundedLipOn g s) : BoundedLipOn (fun Q ↦ op (f Q) (g Q)) s := by
  rcases hf with ⟨Bf, Kf, hBf, hfb, hfl⟩; rcases hg with ⟨Bg, Kg, hBg, hgb, hgl⟩
  refine ⟨Bf * Bg, ⟨(Kf : ℝ) * Bg + Bf * Kg, by positivity⟩, mul_nonneg hBf hBg,
    fun Q hQ ↦ (hn _ _).trans (mul_le_mul (hfb Q hQ) (hgb Q hQ) (norm_nonneg _) hBf),
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, show op (f x) (g x) - op (f y) (g y) =
    op (f x - f y) (g x) + op (f y) (g x - g y) by rw [hL, hR]; abel]
  have h1 := (hn (f x - f y) (g x)).trans (mul_le_mul
    (by simpa [dist_eq_norm] using hfl.dist_le_mul x hx y hy) (hgb x hx) (norm_nonneg _)
    (by positivity))
  have h2 := (hn (f y) (g x - g y)).trans (mul_le_mul (hfb y hy)
    (by simpa [dist_eq_norm] using hgl.dist_le_mul x hx y hy) (norm_nonneg _) hBf)
  exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq
    (by change _ = ((Kf : ℝ) * Bg + Bf * Kg) * ‖x - y‖; ring)
private lemma bl_mul {f g : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hf : BoundedLipOn f s) (hg : BoundedLipOn g s) : BoundedLipOn (fun Q ↦ f Q * g Q) s :=
  bl_bilin (· * ·) (fun _ _ _ ↦ Matrix.sub_mul _ _ _) (fun _ _ _ ↦ Matrix.mul_sub _ _ _)
    Matrix.frobenius_norm_mul hf hg
private lemma bl_smul [NormedSpace ℝ γ] {φ : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin n) (Fin n) ℝ → γ} (hφ : BoundedLipOn φ s) (hg : BoundedLipOn g s) :
    BoundedLipOn (fun Q ↦ φ Q • g Q) s :=
  bl_bilin (· • ·) (fun _ _ _ ↦ sub_smul _ _ _) (fun _ _ _ ↦ smul_sub _ _ _)
    (fun _ _ ↦ by rw [norm_smul]) hφ hg
private lemma bl_inner {f g : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hf : BoundedLipOn f s) (hg : BoundedLipOn g s) : BoundedLipOn (fun Q ↦ ⟪f Q, g Q⟫_ℝ) s :=
  bl_bilin (⟪·, ·⟫_ℝ) inner_sub_left inner_sub_right
    (fun x y ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm x y) hf hg
private lemma bl_trace {f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hf : BoundedLipOn f s) : BoundedLipOn (fun Q ↦ (f Q).trace) s := by
  simpa only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_one,
    Matrix.one_mul] using bl_inner (bl_const 1) hf
end BoundedLip

private lemma bl_ojaSkew (A : Matrix (Fin n) (Fin n) ℝ) (R : ℝ) (hR : 0 ≤ R) :
    BoundedLipOn (ojaSkew A) (Metric.closedBall 0 R) := by
  have hle (Q₁ Q₂ : Matrix (Fin n) (Fin n) ℝ) :
      ‖ojaSkew A Q₁ - ojaSkew A Q₂‖ ≤ ‖Q₁ᵀ * A * Q₁ - Q₂ᵀ * A * Q₂‖ := by
    have hsq : ‖ojaSkew A Q₁ - ojaSkew A Q₂‖ ^ 2 ≤ ‖Q₁ᵀ * A * Q₁ - Q₂ᵀ * A * Q₂‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
      refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
      simp only [Matrix.sub_apply, ojaSkew_apply]
      split_ifs <;> nlinarith [mul_self_nonneg ((Q₁ᵀ * A * Q₁) r c - (Q₂ᵀ * A * Q₂) r c)]
    nlinarith [norm_nonneg (ojaSkew A Q₁ - ojaSkew A Q₂), norm_nonneg (Q₁ᵀ * A * Q₁ - Q₂ᵀ * A * Q₂)]
  rcases bl_mul (bl_mul (bl_transpose (bl_id hR)) (bl_const A)) (bl_id hR) with ⟨B, K, hB, hb, hl⟩
  have h0 : ojaSkew A (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by ext r c; simp
  exact ⟨B, K, hB, fun Q hQ ↦ by
      have := (hle Q 0).trans (by simpa using hb Q hQ); rwa [h0, sub_zero] at this,
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      simpa only [dist_eq_norm] using (hle x y).trans (hl.dist_le_mul x hx y hy)⟩
private lemma lipschitzWith_mul_skew_cutoff
    {Ω : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ} {K : ℝ≥0}
    (hΩ : LipschitzOnWith K Ω (Metric.closedBall 0 (Real.sqrt n + 1))) :
    ∃ K' : ℝ≥0, LipschitzWith K' (fun Q ↦ radialCutoff (Real.sqrt n + 1) Q * ((1 / 2 : ℝ) •
      (Ω (radialCutoff (Real.sqrt n + 1) Q) - (Ω (radialCutoff (Real.sqrt n + 1) Q))ᵀ))) := by
  let R : ℝ := Real.sqrt n + 1; have hR : 0 ≤ R := by positivity
  let p := radialCutoff (n := n) R
  have hp_mem (Q) : p Q ∈ Metric.closedBall 0 R := radialCutoff_mem_closedBall hR Q
  have hp_bl : BoundedLipOn p Set.univ := ⟨R, 1, hR,
    fun Q _ ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hp_mem Q,
    (lipschitzWith_one_radialCutoff hR).lipschitzOnWith⟩
  have hΩp_bl : BoundedLipOn (fun Q ↦ Ω (p Q)) Set.univ :=
    let ⟨B, _, hB, hbd, _⟩ := bl_of_lip hR hΩ
    ⟨B, K, hB, fun Q _ ↦ hbd _ (hp_mem Q), LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦
      (hΩ.dist_le_mul _ (hp_mem x) _ (hp_mem y)).trans (mul_le_mul_of_nonneg_left
        (by simpa using (lipschitzWith_one_radialCutoff hR).dist_le_mul x y) K.coe_nonneg)⟩
  rcases bl_mul hp_bl (bl_smul (bl_const (1 / 2 : ℝ)) (bl_sub hΩp_bl (bl_transpose hΩp_bl))) with
    ⟨_, K', _, _, hK'⟩; exact ⟨K', lipschitzOnWith_univ.mp hK'⟩

/-- Every `C^1` map `S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ` is Lipschitz on any
closed Frobenius ball `Metric.closedBall c R`. -/
theorem exists_lipschitzOnWith_closedBall_of_contDiff
    {S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ} (hS : ContDiff ℝ 1 S)
    (c : Matrix (Fin n) (Fin n) ℝ) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K S (Metric.closedBall c R) := by
  rcases lt_or_ge R 0 with hR | hR
  · exact ⟨0, by simp [Metric.closedBall_eq_empty.mpr hR]⟩
  · obtain ⟨M, hM⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn
      (hS.continuous_fderiv one_ne_zero).norm.continuousOn
    have hMnn : 0 ≤ M := (norm_nonneg _).trans (hM c (Metric.mem_closedBall_self hR))
    refine ⟨M.toNNReal, Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun Q _ ↦ hS.differentiable one_ne_zero Q) (fun Q hQ ↦ ?_) (convex_closedBall c R)⟩
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M hMnn]; simpa using hM Q hQ

/-- **Global existence and uniqueness of flows on `O(n)`**: if `Ω` is Lipschitz on
`Metric.closedBall 0 (√n + 1)` and skew-symmetric on `O(n)`, then for every `Q₀ ∈ O(n)` there
exists a unique global curve `Q : ℝ → Matrix (Fin n) (Fin n) ℝ` with `Q 0 = Q₀`,
`∀ t, HasDerivAt Q (Q t * Ω (Q t)) t`, and `∀ t, Q t ∈ O(n)`. -/
theorem existsUnique_flow_of_lipschitzOn_mul_skew
    {Ω : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ} {K : ℝ≥0}
    (hΩ_lip : LipschitzOnWith K Ω (Metric.closedBall 0 (Real.sqrt n + 1)))
    (hΩ_skew : ∀ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, (Ω Q)ᵀ = -Ω Q)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃! Q : ℝ → Matrix (Fin n) (Fin n) ℝ,
      Q 0 = Q₀ ∧ (∀ t, HasDerivAt Q (Q t * Ω (Q t)) t) ∧
        (∀ t, Q t ∈ Matrix.orthogonalGroup (Fin n) ℝ) := by
  let R : ℝ := Real.sqrt n + 1
  let Ωs (Q : Matrix (Fin n) (Fin n) ℝ) :=
    (1 / 2 : ℝ) • (Ω (radialCutoff R Q) - (Ω (radialCutoff R Q))ᵀ)
  let v (Q : Matrix (Fin n) (Fin n) ℝ) := radialCutoff R Q * Ωs Q
  obtain ⟨K', hv⟩ := lipschitzWith_mul_skew_cutoff hΩ_lip; let Q := ODE.globalSolution v hv Q₀
  have hΩs_skew (Z) : (Ωs Z)ᵀ = -Ωs Z := by
    simp [Ωs, Matrix.transpose_smul, Matrix.transpose_sub, ← smul_neg]
  have hQ_deriv : ∀ t, HasDerivAt Q (v (Q t)) t := ODE.hasDerivAt_globalSolution v hv Q₀
  have hnorm_const (t : ℝ) : ‖Q t‖ ^ 2 = n := by
    have hd0 (s : ℝ) : HasDerivAt (fun u ↦ ‖Q u‖ ^ 2) 0 s := by
      have he (u) : ‖Q u‖ ^ 2 = ∑ r : Fin n, ∑ c : Fin n, Q u r c * Q u r c := by
        rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      have hin := radialCutoff_mul_inner_self_eq_zero R (Q s) (Ωs (Q s)) (hΩs_skew (Q s))
      rw [Matrix.frobenius_real_inner_eq_sum_mul] at hin
      have h0 : (∑ r : Fin n, ∑ c : Fin n, (v (Q s) r c * Q s r c + Q s r c * v (Q s) r c)) = 0 :=
        by simp_rw [Finset.sum_add_distrib, mul_comm (v (Q s) _ _) (Q s _ _)]; linarith
      simpa only [← he, Pi.mul_apply, h0] using HasDerivAt.fun_sum (u := Finset.univ) fun r _ ↦
        HasDerivAt.fun_sum (u := Finset.univ) fun c _ ↦
          ((hasDerivAt_matrix_iff.mp (hQ_deriv s)) r c).mul
            ((hasDerivAt_matrix_iff.mp (hQ_deriv s)) r c)
    rw [is_const_of_deriv_eq_zero (fun s ↦ (hd0 s).differentiableAt) (fun s ↦ (hd0 s).deriv) t 0]
    simpa [Q] using norm_sq_of_mem_orthogonalGroup hQ₀
  have hQ_skew_deriv (t : ℝ) : HasDerivAt Q (Q t * Ωs (Q t)) t := by
    have hb : Q t ∈ Metric.closedBall 0 R := by
      rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg _), hnorm_const t]
      linarith
    simpa [v, radialCutoff_eq_self hb] using hQ_deriv t
  have hQ_mem (t : ℝ) : Q t ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    mem_orthogonalGroup_of_hasDerivAt_mul_skew_all (by simp [Q, hQ₀])
      (fun s ↦ hΩs_skew (Q s)) hQ_skew_deriv t
  have hΩs_eq (Z) (hZ : Z ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Ωs Z = Ω Z := by
    dsimp only [Ωs]; rw [radialCutoff_eq_self (mem_closedBall_of_mem_orthogonalGroup hZ),
      hΩ_skew Z hZ, sub_neg_eq_add, ← two_smul ℝ, smul_smul]; norm_num
  refine ⟨Q, ⟨ODE.globalSolution_zero v hv Q₀,
    fun t ↦ by simpa [hΩs_eq (Q t) (hQ_mem t)] using hQ_skew_deriv t, hQ_mem⟩, ?_⟩
  rintro P ⟨hP0, hP_deriv, hP_mem⟩
  have heq := ODE.eq_globalSolution v hv (fun t ↦ (show v (P t) = P t * Ω (P t) by
    dsimp only [v, R]; rw [hΩs_eq (P t) (hP_mem t),
      radialCutoff_eq_self (mem_closedBall_of_mem_orthogonalGroup (hP_mem t))]) ▸ hP_deriv t)
  rwa [hP0] at heq

/-- Global existence and uniqueness of `\dot Q = Q Ω(Q)` on `O(n)` for skew-valued `C^1` `Ω`. -/
theorem existsUnique_flow_of_contDiff_mul_skew
    {Ω : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ} (hΩ : ContDiff ℝ 1 Ω)
    (hΩ_skew : ∀ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, (Ω Q)ᵀ = -Ω Q)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃! Q : ℝ → Matrix (Fin n) (Fin n) ℝ,
      Q 0 = Q₀ ∧ (∀ t, HasDerivAt Q (Q t * Ω (Q t)) t) ∧
        (∀ t, Q t ∈ Matrix.orthogonalGroup (Fin n) ℝ) :=
  existsUnique_flow_of_lipschitzOn_mul_skew
    (exists_lipschitzOnWith_closedBall_of_contDiff hΩ 0 (Real.sqrt n + 1)).choose_spec hΩ_skew hQ₀

section SkewFlow
variable {Ω : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
  (hL : ∃ K : ℝ≥0, LipschitzOnWith K Ω (Metric.closedBall 0 (Real.sqrt n + 1)))
  (hSk : ∀ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, (Ω Q)ᵀ = -Ω Q)
private noncomputable def skewFlow (Q₀ : Matrix (Fin n) (Fin n) ℝ)
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) : ℝ → Matrix (Fin n) (Fin n) ℝ :=
  (existsUnique_flow_of_lipschitzOn_mul_skew hL.choose_spec hSk hQ₀).choose
private lemma skewFlow_spec (Q₀ : Matrix (Fin n) (Fin n) ℝ)
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    skewFlow hL hSk Q₀ hQ₀ 0 = Q₀ ∧ (∀ t, HasDerivAt (skewFlow hL hSk Q₀ hQ₀)
      (skewFlow hL hSk Q₀ hQ₀ t * Ω (skewFlow hL hSk Q₀ hQ₀ t)) t) ∧
      (∀ t, skewFlow hL hSk Q₀ hQ₀ t ∈ Matrix.orthogonalGroup (Fin n) ℝ) :=
  (existsUnique_flow_of_lipschitzOn_mul_skew hL.choose_spec hSk hQ₀).choose_spec.1
private lemma eq_skewFlow {Q₀ : Matrix (Fin n) (Fin n) ℝ}
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) {Q : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h0 : Q 0 = Q₀) (hQ : ∀ t, HasDerivAt Q (Q t * Ω (Q t)) t)
    (hmem : ∀ t, Q t ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Q = skewFlow hL hSk Q₀ hQ₀ :=
  (existsUnique_flow_of_lipschitzOn_mul_skew hL.choose_spec hSk hQ₀).unique
    ⟨h0, hQ, hmem⟩ (skewFlow_spec hL hSk Q₀ hQ₀)
private lemma skewFlow_add (Q₀ : Matrix (Fin n) (Fin n) ℝ)
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (t s : ℝ) :
    skewFlow hL hSk Q₀ hQ₀ (t + s) = skewFlow hL hSk (skewFlow hL hSk Q₀ hQ₀ t)
      ((skewFlow_spec hL hSk Q₀ hQ₀).2.2 t) s :=
  have hs := skewFlow_spec hL hSk Q₀ hQ₀
  congrFun (eq_skewFlow hL hSk (hs.2.2 t) (by simp)
    (fun u ↦ (hs.2.1 (t + u)).comp_const_add t u) (fun u ↦ hs.2.2 (t + u))) s
end SkewFlow

private lemma ojaSkew_lip (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (ojaSkew A) (Metric.closedBall 0 (Real.sqrt n + 1)) :=
  ⟨_, (bl_ojaSkew A (Real.sqrt n + 1) (by positivity)).choose_spec.choose_spec.2.2⟩

/-- Canonical global solution of `\dot Q = ojaFlowField A Q` starting at `Q₀ ∈ O(n)`. -/
def ojaFlowSol (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ℝ → Matrix (Fin n) (Fin n) ℝ :=
  skewFlow (ojaSkew_lip A) (fun Q _ ↦ ojaSkew_transpose hA Q) Q₀ hQ₀
@[simp] theorem ojaFlowSol_zero (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ojaFlowSol A hA Q₀ hQ₀ 0 = Q₀ := (skewFlow_spec _ _ Q₀ hQ₀).1
/-- `ojaFlowSol A hA Q₀ hQ₀` solves `\dot Q = ojaFlowField A (Q t)` for all `t : ℝ`. -/
theorem hasDerivAt_ojaFlowSol (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (ojaFlowSol A hA Q₀ hQ₀) (ojaFlowField A (ojaFlowSol A hA Q₀ hQ₀ t)) t := by
  simpa only [ojaFlowSol, ojaFlowField_def] using (skewFlow_spec _ _ Q₀ hQ₀).2.1 t
/-- `ojaFlowSol A hA Q₀ hQ₀` stays in `O(n)` for all `t : ℝ`. -/
theorem mem_orthogonalGroup_ojaFlowSol (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (t : ℝ) :
    ojaFlowSol A hA Q₀ hQ₀ t ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  (skewFlow_spec _ _ Q₀ hQ₀).2.2 t
/-- `ojaFlowSol A hA Q₀ hQ₀` also solves the full Oja SGA ODE `\dot Q = ojaField A (Q t)`. -/
theorem hasDerivAt_ojaField_ojaFlowSol (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (ojaFlowSol A hA Q₀ hQ₀) (ojaField A (ojaFlowSol A hA Q₀ hQ₀ t)) t :=
  (ojaField_eq_ojaFlowField_of_mem_orthogonalGroup A
    (mem_orthogonalGroup_ojaFlowSol A hA Q₀ hQ₀ t)) ▸ hasDerivAt_ojaFlowSol A hA Q₀ hQ₀ t
/-- `ojaFlowSol A hA Q₀ hQ₀` is an integral curve of `ojaFlowField A`. -/
theorem isIntegralCurve_ojaFlowSol (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    IsIntegralCurve (ojaFlowSol A hA Q₀ hQ₀) (fun _ Q ↦ ojaFlowField A Q) :=
  hasDerivAt_ojaFlowSol A hA Q₀ hQ₀
/-- Uniqueness of global solutions to `\dot Q = ojaFlowField A (Q t)` starting at `Q₀ ∈ O(n)`. -/
theorem eq_ojaFlowSol {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t, HasDerivAt Q (ojaFlowField A (Q t)) t) : Q = ojaFlowSol A hA Q₀ hQ₀ :=
  eq_skewFlow (ojaSkew_lip A) (fun M _ ↦ ojaSkew_transpose hA M) hQ₀ h0
    (fun s ↦ by simpa only [ojaFlowField_def] using hQ s)
    (mem_orthogonalGroup_of_hasDerivAt_mul_skew_all (h0 ▸ hQ₀)
      (fun s ↦ ojaSkew_transpose hA (Q s)) (fun s ↦ by simpa only [ojaFlowField_def] using hQ s))
/-- Forward-time uniqueness on `[0, ∞)` for `\dot Q = ojaFlowField A (Q t)`. -/
theorem eqOn_Ici_ojaFlowSol {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t ≥ 0, HasDerivAt Q (ojaFlowField A (Q t)) t) :
    Set.EqOn Q (ojaFlowSol A hA Q₀ hQ₀) (Set.Ici 0) := by
  let R : ℝ := Real.sqrt n + 1; have hR : 0 ≤ R := by positivity
  rcases (show ojaFlowField A = fun M ↦ M * ojaSkew A M from funext (ojaFlowField_def A)) ▸
      bl_mul (bl_id hR) (bl_ojaSkew A R hR) with ⟨_, K, _, _, hK⟩
  exact fun t ht ↦ ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ ojaFlowField A)
    (s := fun _ ↦ Metric.closedBall 0 R) (K := K) (a := 0) (b := t) (fun _ _ ↦ hK)
    (fun s hs ↦ (hQ s hs.1).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hQ s hs.1).hasDerivWithinAt) (fun s hs ↦ mem_closedBall_of_mem_orthogonalGroup
      (mem_orthogonalGroup_of_hasDerivAt_ojaFlowField hA (h0 ▸ hQ₀) hQ s hs.1))
    (fun s _ ↦ (hasDerivAt_ojaFlowSol A hA Q₀ hQ₀ s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hasDerivAt_ojaFlowSol A hA Q₀ hQ₀ s).hasDerivWithinAt)
    (fun s _ ↦ mem_closedBall_of_mem_orthogonalGroup (mem_orthogonalGroup_ojaFlowSol A hA Q₀ hQ₀ s))
    (by simp [h0]) ⟨ht, le_rfl⟩
/-- Flow semigroup property `ojaFlowSol A hA Q₀ hQ₀ (t + s) = ojaFlowSol ... (Q t) ... s`. -/
theorem ojaFlowSol_add (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (t s : ℝ) :
    ojaFlowSol A hA Q₀ hQ₀ (t + s) = ojaFlowSol A hA (ojaFlowSol A hA Q₀ hQ₀ t)
      (mem_orthogonalGroup_ojaFlowSol A hA Q₀ hQ₀ t) s :=
  skewFlow_add (ojaSkew_lip A) (fun M _ ↦ ojaSkew_transpose hA M) Q₀ hQ₀ t s

private def ojaLLGSkew (A N : Matrix (Fin n) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (2 * (N * Qᵀ * A * (Q * ojaSkew A Q)).trace) • S Q +
    (1 - 2 * (N * Qᵀ * A * Q * S Q).trace) • ojaSkew A Q
private lemma ojaLLGSkew_eq_ojaLLGField (A N : Matrix (Fin n) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Q * ojaLLGSkew A N S Q = ojaLLGField A N S Q := by
  rw [ojaLLGSkew, ojaLLGField_def, ojaFlowField_def, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_smul, sub_smul, one_smul]; abel
private lemma ojaLLGSkew_transpose {A N : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    {S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hS : (S Q)ᵀ = -S Q) : (ojaLLGSkew A N S Q)ᵀ = -ojaLLGSkew A N S Q := by
  simp only [ojaLLGSkew, Matrix.transpose_add, Matrix.transpose_smul, hS,
    ojaSkew_transpose hA Q, smul_neg]; abel
private lemma lipschitzOnWith_ojaLLGSkew (A N : Matrix (Fin n) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ} {K : ℝ≥0}
    (hS : LipschitzOnWith K S (Metric.closedBall 0 (Real.sqrt n + 1))) :
    ∃ K' : ℝ≥0, LipschitzOnWith K' (ojaLLGSkew A N S) (Metric.closedBall 0 (Real.sqrt n + 1)) := by
  let R : ℝ := Real.sqrt n + 1; have hR : 0 ≤ R := by positivity
  have hId := bl_id (n := n) hR; have hS_bl := bl_of_lip hR hS; have hsk := bl_ojaSkew A R hR
  have hNQtA := bl_mul (bl_mul (bl_const N) (bl_transpose hId)) (bl_const A)
  have htr1 : BoundedLipOn (fun Q ↦ (2 : ℝ) * (N * Qᵀ * A * (Q * ojaSkew A Q)).trace)
      (Metric.closedBall 0 R) :=
    bl_smul (bl_const (2 : ℝ)) (bl_trace (bl_mul hNQtA (bl_mul hId hsk)))
  have htr2 : BoundedLipOn (fun Q ↦ (2 : ℝ) * (N * Qᵀ * A * Q * S Q).trace)
      (Metric.closedBall 0 R) :=
    bl_smul (bl_const (2 : ℝ)) (bl_trace (bl_mul (bl_mul hNQtA hId) hS_bl))
  rcases bl_add (bl_smul htr1 hS_bl) (bl_smul (bl_sub (bl_const 1) htr2) hsk) with ⟨_, K', _, _, h⟩
  exact ⟨K', h⟩

section OjaLLG
variable (A N : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
  (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
  (hS_lip : ∃ K : ℝ≥0, LipschitzOnWith K S (Metric.closedBall 0 (Real.sqrt n + 1)))
  (hS_skew : ∀ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, (S Q)ᵀ = -S Q)
/-- Canonical global solution of `\dot Q = ojaLLGField A N S Q` starting at `Q₀ ∈ O(n)`. -/
def ojaLLGSol (Q₀ : Matrix (Fin n) (Fin n) ℝ) (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ℝ → Matrix (Fin n) (Fin n) ℝ :=
  skewFlow (lipschitzOnWith_ojaLLGSkew A N hS_lip.choose_spec)
    (fun Q hQ ↦ ojaLLGSkew_transpose hA (hS_skew Q hQ)) Q₀ hQ₀
@[simp] theorem ojaLLGSol_zero (Q₀ : Matrix (Fin n) (Fin n) ℝ)
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ojaLLGSol A N hA S hS_lip hS_skew Q₀ hQ₀ 0 = Q₀ := (skewFlow_spec _ _ Q₀ hQ₀).1
/-- `ojaLLGSol` solves `\dot Q = ojaLLGField A N S (Q t)` for all `t : ℝ`. -/
theorem hasDerivAt_ojaLLGSol (Q₀ : Matrix (Fin n) (Fin n) ℝ)
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (ojaLLGSol A N hA S hS_lip hS_skew Q₀ hQ₀)
      (ojaLLGField A N S (ojaLLGSol A N hA S hS_lip hS_skew Q₀ hQ₀ t)) t := by
  dsimp only [ojaLLGSol]; rw [← ojaLLGSkew_eq_ojaLLGField]; exact (skewFlow_spec _ _ Q₀ hQ₀).2.1 t
/-- `ojaLLGSol` remains in `O(n)` for all `t : ℝ`. -/
theorem mem_orthogonalGroup_ojaLLGSol (Q₀ : Matrix (Fin n) (Fin n) ℝ)
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (t : ℝ) :
    ojaLLGSol A N hA S hS_lip hS_skew Q₀ hQ₀ t ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  (skewFlow_spec _ _ Q₀ hQ₀).2.2 t
/-- `ojaLLGSol` is an integral curve of `ojaLLGField A N S`. -/
theorem isIntegralCurve_ojaLLGSol (Q₀ : Matrix (Fin n) (Fin n) ℝ)
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    IsIntegralCurve (ojaLLGSol A N hA S hS_lip hS_skew Q₀ hQ₀) (fun _ Q ↦ ojaLLGField A N S Q) :=
  hasDerivAt_ojaLLGSol A N hA S hS_lip hS_skew Q₀ hQ₀
/-- Uniqueness on `O(n)` for `\dot Q = ojaLLGField A N S (Q t)`. -/
theorem eq_ojaLLGSol_of_mem_orthogonalGroup {A N S hS_lip hS_skew} (hA : A.IsSymm)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t, HasDerivAt Q (ojaLLGField A N S (Q t)) t)
    (hmem : ∀ t, Q t ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Q = ojaLLGSol A N hA S hS_lip hS_skew Q₀ hQ₀ :=
  eq_skewFlow (lipschitzOnWith_ojaLLGSkew A N hS_lip.choose_spec)
    (fun M hM ↦ ojaLLGSkew_transpose hA (hS_skew M hM)) hQ₀ h0
    (fun t ↦ by rw [ojaLLGSkew_eq_ojaLLGField]; exact hQ t) hmem
/-- Flow semigroup property for `ojaLLGSol`. -/
theorem ojaLLGSol_add (Q₀ : Matrix (Fin n) (Fin n) ℝ)
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (t s : ℝ) :
    ojaLLGSol A N hA S hS_lip hS_skew Q₀ hQ₀ (t + s) =
      ojaLLGSol A N hA S hS_lip hS_skew (ojaLLGSol A N hA S hS_lip hS_skew Q₀ hQ₀ t)
        (mem_orthogonalGroup_ojaLLGSol A N hA S hS_lip hS_skew Q₀ hQ₀ t) s :=
  skewFlow_add _ _ Q₀ hQ₀ t s
end OjaLLG

private def brockettLLGSkew (A N : Matrix (Fin n) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (‖brockettField A N Q‖ ^ 2) • S Q +
    (1 - ⟪brockettField A N Q, Q * S Q⟫_ℝ) • (Qᵀ * A * Q * N - N * Qᵀ * A * Q)
private lemma mul_brockettLLGSkew_eq_brockettLLGField {A N : Matrix (Fin n) (Fin n) ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Q * brockettLLGSkew A N S Q = brockettLLGField A N S Q := by
  rw [brockettLLGSkew, brockettLLGField_def, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    sub_smul, one_smul, ← brockettField_eq_mul_skew hQ]; abel
private lemma brockettLLGSkew_transpose {A N : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hN : N.IsSymm) {S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hS : (S Q)ᵀ = -S Q) :
    (brockettLLGSkew A N S Q)ᵀ = -brockettLLGSkew A N S Q := by
  simp only [brockettLLGSkew, Matrix.transpose_add, Matrix.transpose_smul, hS,
    brockettSkew_transpose hA hN Q, smul_neg]; abel
private lemma lipschitzOnWith_brockettLLGSkew (A N : Matrix (Fin n) (Fin n) ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ} {K : ℝ≥0}
    (hS : LipschitzOnWith K S (Metric.closedBall 0 (Real.sqrt n + 1))) :
    ∃ K' : ℝ≥0, LipschitzOnWith K' (brockettLLGSkew A N S)
      (Metric.closedBall 0 (Real.sqrt n + 1)) := by
  let R : ℝ := Real.sqrt n + 1; have hR : 0 ≤ R := by positivity
  have hId := bl_id (n := n) hR; have hS_bl := bl_of_lip hR hS
  have hQtAQ := bl_mul (bl_mul (bl_transpose hId) (bl_const A)) hId
  have hsk : BoundedLipOn (fun Q ↦ Qᵀ * A * Q * N - N * Qᵀ * A * Q) (Metric.closedBall 0 R) := by
    simpa only [Matrix.mul_assoc] using
      bl_sub (bl_mul hQtAQ (bl_const N)) (bl_mul (bl_const N) hQtAQ)
  have hB : BoundedLipOn (brockettField A N) (Metric.closedBall 0 R) :=
    (funext fun Q ↦ by simp only [brockettField_def, Matrix.mul_assoc] :
      (fun Q ↦ A * Q * N - Q * N * (Qᵀ * A * Q)) = brockettField A N) ▸
      bl_sub (bl_mul (bl_mul (bl_const A) hId) (bl_const N))
        (bl_mul (bl_mul hId (bl_const N)) hQtAQ)
  rcases bl_add (bl_smul (by simpa only [real_inner_self_eq_norm_sq] using bl_inner hB hB) hS_bl)
    (bl_smul (bl_sub (bl_const 1) (bl_inner hB (bl_mul hId hS_bl))) hsk) with ⟨_, K', _, _, hK'⟩
  exact ⟨K', hK'⟩

section BrockettLLG
variable (A N : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) (hN : N.IsSymm)
  (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
  (hS_lip : ∃ K : ℝ≥0, LipschitzOnWith K S (Metric.closedBall 0 (Real.sqrt n + 1)))
  (hS_skew : ∀ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, (S Q)ᵀ = -S Q)
/-- Canonical global solution of `\dot Q = brockettLLGField A N S Q` starting at `Q₀ ∈ O(n)`. -/
def brockettLLGSol (Q₀ : Matrix (Fin n) (Fin n) ℝ)
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) : ℝ → Matrix (Fin n) (Fin n) ℝ :=
  skewFlow (lipschitzOnWith_brockettLLGSkew A N hS_lip.choose_spec)
    (fun Q hQ ↦ brockettLLGSkew_transpose hA hN (hS_skew Q hQ)) Q₀ hQ₀
@[simp] theorem brockettLLGSol_zero (Q₀ : Matrix (Fin n) (Fin n) ℝ)
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    brockettLLGSol A N hA hN S hS_lip hS_skew Q₀ hQ₀ 0 = Q₀ := (skewFlow_spec _ _ Q₀ hQ₀).1
/-- `brockettLLGSol` solves `\dot Q = brockettLLGField A N S (Q t)` for all `t : ℝ`. -/
theorem hasDerivAt_brockettLLGSol (Q₀ : Matrix (Fin n) (Fin n) ℝ)
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (brockettLLGSol A N hA hN S hS_lip hS_skew Q₀ hQ₀)
      (brockettLLGField A N S (brockettLLGSol A N hA hN S hS_lip hS_skew Q₀ hQ₀ t)) t := by
  dsimp only [brockettLLGSol]
  rw [← mul_brockettLLGSkew_eq_brockettLLGField ((skewFlow_spec _ _ Q₀ hQ₀).2.2 t)]
  exact (skewFlow_spec _ _ Q₀ hQ₀).2.1 t
/-- `brockettLLGSol` remains in `O(n)` for all `t : ℝ`. -/
theorem mem_orthogonalGroup_brockettLLGSol (Q₀ : Matrix (Fin n) (Fin n) ℝ)
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (t : ℝ) :
    brockettLLGSol A N hA hN S hS_lip hS_skew Q₀ hQ₀ t ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  (skewFlow_spec _ _ Q₀ hQ₀).2.2 t
/-- `brockettLLGSol` is an integral curve of `brockettLLGField A N S`. -/
theorem isIntegralCurve_brockettLLGSol (Q₀ : Matrix (Fin n) (Fin n) ℝ)
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    IsIntegralCurve (brockettLLGSol A N hA hN S hS_lip hS_skew Q₀ hQ₀)
      (fun _ Q ↦ brockettLLGField A N S Q) :=
  hasDerivAt_brockettLLGSol A N hA hN S hS_lip hS_skew Q₀ hQ₀
/-- Uniqueness on `O(n)` for `\dot Q = brockettLLGField A N S (Q t)`. -/
theorem eq_brockettLLGSol_of_mem_orthogonalGroup {A N S hS_lip hS_skew}
    (hA : A.IsSymm) (hN : N.IsSymm)
    {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (h0 : Q 0 = Q₀)
    (hQ : ∀ t, HasDerivAt Q (brockettLLGField A N S (Q t)) t)
    (hmem : ∀ t, Q t ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Q = brockettLLGSol A N hA hN S hS_lip hS_skew Q₀ hQ₀ :=
  eq_skewFlow (lipschitzOnWith_brockettLLGSkew A N hS_lip.choose_spec)
    (fun M hM ↦ brockettLLGSkew_transpose hA hN (hS_skew M hM)) hQ₀ h0
    (fun t ↦ by rw [mul_brockettLLGSkew_eq_brockettLLGField (hmem t)]; exact hQ t) hmem
/-- Flow semigroup property for `brockettLLGSol`. -/
theorem brockettLLGSol_add (Q₀ : Matrix (Fin n) (Fin n) ℝ)
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ) (t s : ℝ) :
    brockettLLGSol A N hA hN S hS_lip hS_skew Q₀ hQ₀ (t + s) =
      brockettLLGSol A N hA hN S hS_lip hS_skew
        (brockettLLGSol A N hA hN S hS_lip hS_skew Q₀ hQ₀ t)
        (mem_orthogonalGroup_brockettLLGSol A N hA hN S hS_lip hS_skew Q₀ hQ₀ t) s :=
  skewFlow_add _ _ Q₀ hQ₀ t s
end BrockettLLG
end GlobalFlows

end Papers.arxiv_2202_11308
