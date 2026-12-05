module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Jian, Zhang Bangzhong, Li Jinlin,
   "Iterative Complexity and Its Applications of Linearized Generalized Alternating Direction
   Method of Multipliers with Multi-block Case", arXiv:2204.08273 (v1),
   https://arxiv.org/abs/2204.08273v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08273.Algorithm

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Linearized Generalized ADMM (Multi-Block): Global Convergence

Proves the contraction identity, variational characterizations, Fejér monotonicity, and global
convergence of Algorithm 1 (`L-GADMM`) for He–Zhang–Li (`arXiv:2204.08273v1`).

## Main declarations

* `isMinOn_convex_add_quad`: first-order variational inequality for convex-plus-quadratic
  subproblems.
* `wSeq_sub_succ_eq_matM_mul`: primal-dual update matrix relation
  `w^k - w^{k+1} = M (w^k - \bar{w}^k)`.
* `lemma_3_1`, `isVISol_of_wBar_eq_wSeq`, `remark_3_1`: VI characterization of `wBar k` and
  fixed-point optimality.
* `lemma_3_2`, `lemma_3_3_aux`, `lemma_3_3`: quadratic contraction identity and Fejér
  monotonicity with respect to `matH` and `matN`.
* `theorem_3_1`: global convergence of Algorithm 1 to a variational inequality solution.

## Source correspondence

`LGADMM-template.tex`:
- Section 3, eq. (14): `wSeq_sub_succ_eq_matM_mul`.
- Section 3, Lemma 3.1, eqs. (15)–(22), Remark 3.1: `lemma_3_1`, `isVISol_of_wBar_eq_wSeq`,
  `remark_3_1`.
- Section 3, Lemma 3.2, eqs. (23)–(25): `lemma_3_2`.
- Section 3, Lemma 3.3, eqs. (26)–(27): `lemma_3_3_aux`, `lemma_3_3`.
- Section 3, Theorem 3.1, eqs. (28)–(31): `theorem_3_1`.

## Formalization Notes

In `arXiv:2204.08273v1`, Theorem 3.1 relies on Lemma 2.1 under `P_m + (ρ / γ) A_mᵀ A_m ≻ 0` and
assumes without a constraint qualification that problem (1) having a minimizer makes `𝒲*` nonempty.
Even when `P_m + ρ A_mᵀ A_m ≻ 0` and `𝒲*` is nonempty, `P_m ⊁ 0` allows divergence
(`counterexample_divergence_and_monotone_failures` in `Errata.lean`); `theorem_3_1` repairs these
by assuming `(P (Fin.last r)).PosDef` and `∃ wStar, IsVISol ϑ X A b wStar`.
-/

noncomputable section

open Matrix Set Topology

namespace Papers.arxiv_2204_08273

section Helpers

private lemma continuous_quadForm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    Continuous (quadForm M) := by
  have heq : quadForm M = fun v : ι → ℝ ↦ ∑ i, v i * (M *ᵥ v) i :=
    funext fun v ↦ quadForm_def M v
  rw [heq]
  refine continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul ?_
  exact (continuous_apply i).comp (Continuous.matrix_mulVec continuous_const continuous_id)

private lemma posDef_coercive {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : ι → ℝ, c * ‖v‖ ^ 2 ≤ quadForm M v := by
  classical
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    have hS_ne : (Metric.sphere (0 : ι → ℝ) 1).Nonempty :=
      ⟨Pi.single i₀ 1, by simp [Pi.norm_single]⟩
    obtain ⟨v₀, hv₀S, hv₀_min⟩ :=
      (isCompact_sphere (0 : ι → ℝ) 1).exists_isMinOn hS_ne (continuous_quadForm M).continuousOn
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by simp [h0] at hv₀S
    refine ⟨quadForm M v₀, quadForm_pos_of_posDef hM hv₀_ne, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hs : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : ι → ℝ) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hn.ne']
      have hmin : quadForm M v₀ ≤ quadForm M (‖v‖⁻¹ • v) := hv₀_min hs
      rw [quadForm_smul, inv_pow] at hmin
      calc quadForm M v₀ * ‖v‖ ^ 2
        _ ≤ (‖v‖ ^ 2)⁻¹ * quadForm M v * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖v‖)
        _ = quadForm M v := by
            rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero 2 hn.ne'), one_mul]
  · refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    have hv : v = 0 := funext fun i ↦ (hne ⟨i⟩).elim
    simp [hv]

private lemma tendsto_zero_of_quadForm_tendsto {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c) (hcoerc : ∀ v : ι → ℝ, c * ‖v‖ ^ 2 ≤ quadForm M v)
    {f : ℕ → ι → ℝ}
    (hf : Filter.Tendsto (fun k ↦ quadForm M (f k)) Filter.atTop (nhds 0)) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  have hscaled : Filter.Tendsto (fun k ↦ c * ‖f k‖ ^ 2) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf
      (fun k ↦ mul_nonneg hc.le (sq_nonneg _)) (fun k ↦ hcoerc (f k))
  have hsq : Filter.Tendsto (fun k ↦ ‖f k‖ ^ 2) Filter.atTop (nhds 0) := by
    simpa [hc.ne'] using hscaled.const_mul c⁻¹
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

private lemma continuous_dotProduct {ι : Type*} [Fintype ι] :
    Continuous (fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 ⬝ᵥ p.2) := by
  have heq : (fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 ⬝ᵥ p.2) = fun p ↦ ∑ i : ι, p.1 i * p.2 i := rfl
  rw [heq]
  exact continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)

end Helpers

public section

section GlobalConvergence

variable {r : ℕ} {J : Fin (r + 1) → Type*} {L : Type*}

/-- First-order variational optimality condition for a convex function plus a linear-quadratic
and symmetric proximal term minimized on a convex set `S`. -/
theorem isMinOn_convex_add_quad {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : (ι → ℝ) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {S : Set (ι → ℝ)} (hS : Convex ℝ S)
    (C : Matrix κ ι ℝ) (r₀ : κ → ℝ) (ρ : ℝ)
    {P₀ : Matrix ι ι ℝ} (hP₀ : P₀.IsSymm) (z₀ xStar : ι → ℝ)
    (hxStar : xStar ∈ S)
    (hmin : IsMinOn (fun z ↦ f z + (ρ / 2) * ((C *ᵥ z + r₀) ⬝ᵥ (C *ᵥ z + r₀)) +
      (1 / 2 : ℝ) * quadForm P₀ (z - z₀)) S xStar) :
    ∀ x ∈ S, 0 ≤ f x - f xStar +
      (x - xStar) ⬝ᵥ (ρ • (Cᵀ *ᵥ (C *ᵥ xStar + r₀)) + P₀ *ᵥ (xStar - z₀)) := by
  intro x hxS
  let d : ι → ℝ := x - xStar
  let vC : κ → ℝ := C *ᵥ xStar + r₀
  let dC : κ → ℝ := C *ᵥ d
  let lin : ℝ := f x - f xStar + d ⬝ᵥ (ρ • (Cᵀ *ᵥ vC) + P₀ *ᵥ (xStar - z₀))
  let q₂ : ℝ := (ρ / 2) * (dC ⬝ᵥ dC) + (1 / 2 : ℝ) * quadForm P₀ d
  have hstep : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ lin + t * q₂ := by
    intro t ht0 ht1
    let xt : ι → ℝ := (1 - t) • xStar + t • x
    have hxtS : xt ∈ S := hS hxStar hxS (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
    have hxt_eq : xt = xStar + t • d := by
      ext i; simp only [xt, d, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    have hf_conv : f xt - f xStar ≤ t * (f x - f xStar) := by
      have h1 := hf.2 (Set.mem_univ xStar) (Set.mem_univ x)
        (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
      change f xt ≤ (1 - t) * f xStar + t * f x at h1; linarith
    have hC_eq : C *ᵥ xt + r₀ = vC + t • dC := by
      rw [hxt_eq, mulVec_add, mulVec_smul]; dsimp only [vC, dC]; abel
    have hdotC : (vC + t • dC) ⬝ᵥ (vC + t • dC) - vC ⬝ᵥ vC =
        2 * t * (d ⬝ᵥ (Cᵀ *ᵥ vC)) + t ^ 2 * (dC ⬝ᵥ dC) := by
      have hsym : vC ⬝ᵥ dC = d ⬝ᵥ (Cᵀ *ᵥ vC) := by
        rw [dotProduct_comm, show dC = C *ᵥ d from rfl, Matrix.dotProduct_transpose_mulVec,
          dotProduct_comm]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, dotProduct_comm dC vC, hsym]
      ring
    have hP_eq : xt - z₀ = (xStar - z₀) + t • d := by rw [hxt_eq]; abel
    have hqP : quadForm P₀ ((xStar - z₀) + t • d) - quadForm P₀ (xStar - z₀) =
        2 * t * (d ⬝ᵥ (P₀ *ᵥ (xStar - z₀))) + t ^ 2 * quadForm P₀ d := by
      have hdot : (xStar - z₀) ⬝ᵥ (P₀ *ᵥ (t • d)) = t * (d ⬝ᵥ (P₀ *ᵥ (xStar - z₀))) := by
        rw [mulVec_smul, dotProduct_smul, smul_eq_mul, dotProduct_mulVec,
          ← mulVec_transpose, hP₀.eq, dotProduct_comm]
      rw [quadForm_add_identity hP₀, hdot, quadForm_smul]; ring
    have hlin_dot : d ⬝ᵥ (ρ • (Cᵀ *ᵥ vC) + P₀ *ᵥ (xStar - z₀)) =
        ρ * (d ⬝ᵥ (Cᵀ *ᵥ vC)) + d ⬝ᵥ (P₀ *ᵥ (xStar - z₀)) := by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hm : f xStar + (ρ / 2) * (vC ⬝ᵥ vC) + (1 / 2 : ℝ) * quadForm P₀ (xStar - z₀) ≤
        f xt + (ρ / 2) * ((C *ᵥ xt + r₀) ⬝ᵥ (C *ᵥ xt + r₀)) +
          (1 / 2 : ℝ) * quadForm P₀ (xt - z₀) := hmin hxtS
    rw [hC_eq, hP_eq] at hm
    have h1 : (ρ / 2) * ((vC + t • dC) ⬝ᵥ (vC + t • dC)) - (ρ / 2) * (vC ⬝ᵥ vC) =
        t * (ρ * (d ⬝ᵥ (Cᵀ *ᵥ vC))) + t * (t * ((ρ / 2) * (dC ⬝ᵥ dC))) := by
      rw [← mul_sub, hdotC]; ring
    have h2 : (1 / 2 : ℝ) * quadForm P₀ ((xStar - z₀) + t • d) -
        (1 / 2 : ℝ) * quadForm P₀ (xStar - z₀) =
        t * (d ⬝ᵥ (P₀ *ᵥ (xStar - z₀))) + t * (t * ((1 / 2 : ℝ) * quadForm P₀ d)) := by
      rw [← mul_sub, hqP]; ring
    have hpos_t : 0 ≤ t * (lin + t * q₂) := by
      dsimp only [lin, q₂]; rw [hlin_dot]; linarith [hf_conv, h1, h2]
    exact nonneg_of_mul_nonneg_right hpos_t ht0
  by_contra hlt; push Not at hlt
  let t : ℝ := min 1 ((-lin) / (2 * (|q₂| + 1)))
  have hden : 0 < 2 * (|q₂| + 1) := by positivity
  have ht0 : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) hden)
  have hmul1 : t * |q₂| ≤ t * (|q₂| + 1) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
  have hmul2 : t * (|q₂| + 1) ≤ (-lin) / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_right 1 ((-lin) / (2 * (|q₂| + 1)))) hden.le
    rw [div_mul_cancel₀ _ hden.ne'] at this; linarith
  have hq : t * q₂ ≤ t * |q₂| := mul_le_mul_of_nonneg_left (le_abs_self q₂) ht0.le
  linarith [hstep t ht0 (min_le_left _ _)]

/-- Dual-primal iterate difference identity: `w^k - w^{k+1} = M (w^k - \bar{w}^k)`. -/
theorem wSeq_sub_succ_eq_matM_mul [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ}
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)}
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ}
    {ρ γ : ℝ} {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ}
    {x : ℕ → UVar r J} {y : ℕ → (L → ℝ)}
    (ht : IsLGADMMTraj ϑ X A b ρ γ P x y) (k : ℕ) :
    toBlockVec (wSeq x y k - wSeq x y (k + 1)) =
      matM (A (Fin.last r)) ρ γ *ᵥ toBlockVec (wSeq x y k - wBar A b ρ x y k) := by
  classical
  have hy_upd := (isLGADMMTraj_iff.mp ht k).2.2.2
  let d : WIdx r J L → ℝ := toBlockVec (wSeq x y k - wBar A b ρ x y k)
  let d₁ : RIdx r J → ℝ := fun p ↦ d (Sum.inl p)
  let d₂ : J (Fin.last r) ⊕ L → ℝ := fun p ↦ d (Sum.inr p)
  let d₂₁ : J (Fin.last r) → ℝ := fun j ↦ d₂ (Sum.inl j)
  let d₂₂ : L → ℝ := fun l ↦ d₂ (Sum.inr l)
  have hd : d = Sum.elim d₁ d₂ := funext fun | Sum.inl _ => rfl | Sum.inr _ => rfl
  have hd₂ : d₂ = Sum.elim d₂₁ d₂₂ := funext fun | Sum.inl _ => rfl | Sum.inr _ => rfl
  have hmul : matM (A (Fin.last r)) ρ γ *ᵥ d =
      Sum.elim d₁
        (Sum.elim d₂₁ (-(ρ • A (Fin.last r)) *ᵥ d₂₁ + (γ • (1 : Matrix L L ℝ)) *ᵥ d₂₂)) := by
    rw [matM_def, hd, Matrix.fromBlocks_mulVec, hd₂, Matrix.fromBlocks_mulVec]
    ext p
    rcases p with ⟨i, j⟩ | (j | l) <;> simp [Matrix.zero_mulVec, Matrix.one_mulVec]
  change toBlockVec (wSeq x y k - wSeq x y (k + 1)) = matM (A (Fin.last r)) ρ γ *ᵥ d
  rw [hmul]
  ext p
  rcases p with ⟨i, j⟩ | (j | l)
  · simp [d₁, d]
  · simp [d₂₁, d₂, d]
  · have hd₂₁ : d₂₁ = x k (Fin.last r) - x (k + 1) (Fin.last r) := by ext j'; simp [d₂₁, d₂, d]
    have hd₂₂ : d₂₂ = y k - yBar A b ρ x y k := by ext l'; simp [d₂₂, d₂, d]
    simp only [Prod.snd_sub, Pi.sub_apply, toBlockVec_apply_inr_inr, wSeq_snd, Sum.elim_inr,
      hd₂₁, hd₂₂, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    rw [hy_upd, yBar_def]
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mulVec_sub,
      Finset.sum_apply]
    ring

/-- Variational inequality relating `matQ *ᵥ (w^k - \bar{w}^k)` to the VI gap at `\bar{w}^k`. -/
theorem lemma_3_1 [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ} (hϑ : ∀ i, ConvexOn ℝ Set.univ (ϑ i))
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)} (hX_conv : ∀ i, Convex ℝ (X i))
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ}
    {ρ γ : ℝ} (hρ : 0 < ρ)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ} (hP : ∀ i, (P i).IsSymm)
    {x : ℕ → UVar r J} {y : ℕ → (L → ℝ)}
    (ht : IsLGADMMTraj ϑ X A b ρ γ P x y) :
    ∀ k : ℕ, ∀ w ∈ viConstraintSet X,
      toBlockVec (w - wBar A b ρ x y k) ⬝ᵥ
          (matQ A ρ γ P *ᵥ toBlockVec (wSeq x y k - wBar A b ρ x y k)) ≤
        totalObj ϑ w.1 - totalObj ϑ (wBar A b ρ x y k).1 +
          wPairing (w - wBar A b ρ x y k) (viMap A b (wBar A b ρ x y k)) := by
  classical
  intro k w hw
  rw [mem_viConstraintSet_iff] at hw
  have hk := isLGADMMTraj_iff.mp ht k
  let wb := wBar A b ρ x y k
  let d : WIdx r J L → ℝ := toBlockVec (wSeq x y k - wb)
  let d₁ : RIdx r J → ℝ := fun p ↦ d (Sum.inl p)
  let d₂ : J (Fin.last r) ⊕ L → ℝ := fun p ↦ d (Sum.inr p)
  let d₂₁ : J (Fin.last r) → ℝ := fun j ↦ d₂ (Sum.inl j)
  let d₂₂ : L → ℝ := fun l ↦ d₂ (Sum.inr l)
  have hd : d = Sum.elim d₁ d₂ := funext fun | Sum.inl _ => rfl | Sum.inr _ => rfl
  have hd₂ : d₂ = Sum.elim d₂₁ d₂₂ := funext fun | Sum.inl _ => rfl | Sum.inr _ => rfl
  have hd₁_eq : ∀ (i : Fin r) (j' : J i.castSucc),
      d₁ ⟨i, j'⟩ = x k i.castSucc j' - x (k + 1) i.castSucc j' := fun i j' ↦ by simp [d₁, d, wb]
  have hd₂₁_eq : d₂₁ = x k (Fin.last r) - x (k + 1) (Fin.last r) := by
    ext j; simp [d₂₁, d₂, d, wb]
  have hd₂₂_eq : d₂₂ = y k - yBar A b ρ x y k := by ext l; simp [d₂₂, d₂, d, wb]
  have hQmul : matQ A ρ γ P *ᵥ d = Sum.elim (matG₁ A ρ P *ᵥ d₁)
      (Sum.elim
        ((ρ • ((A (Fin.last r))ᵀ * A (Fin.last r)) + P (Fin.last r)) *ᵥ d₂₁ +
          ((1 - γ) • (A (Fin.last r))ᵀ) *ᵥ d₂₂)
        ((-(A (Fin.last r))) *ᵥ d₂₁ + ((1 / ρ) • (1 : Matrix L L ℝ)) *ᵥ d₂₂)) := by
    rw [matQ_def, hd, Matrix.fromBlocks_mulVec, hd₂, Matrix.fromBlocks_mulVec]
    ext p; rcases p with ⟨i, j⟩ | (j | l) <;> simp [Matrix.zero_mulVec]
  have hPar : ∀ j : Fin r,
      (w.1 j.castSucc - wb.1 j.castSucc) ⬝ᵥ (fun j' ↦ (matG₁ A ρ P *ᵥ d₁) ⟨j, j'⟩) ≤
        ϑ j.castSucc (w.1 j.castSucc) - ϑ j.castSucc (wb.1 j.castSucc) +
          (w.1 j.castSucc - wb.1 j.castSucc) ⬝ᵥ (viMap A b wb).1 j.castSucc := by
    intro j
    let rj : L → ℝ := (∑ i ∈ Finset.univ.erase j.castSucc, A i *ᵥ x k i) - b - ρ⁻¹ • y k
    have hmin_j : IsMinOn (fun z ↦ ϑ j.castSucc z +
        (ρ / 2) * ((A j.castSucc *ᵥ z + rj) ⬝ᵥ (A j.castSucc *ᵥ z + rj)) +
        (1 / 2 : ℝ) * quadForm (P j.castSucc) (z - x k j.castSucc))
        (X j.castSucc) (x (k + 1) j.castSucc) := by
      intro z hz
      have h0 := hk.2.1 j hz
      simp only [subprobObjPar_def] at h0
      have her :
          (@Finset.univ (Fin (r + 1)) _).erase j.castSucc =
            (@Finset.erase (Fin (r + 1)) (Classical.decEq _) Finset.univ j.castSucc) :=
        congr_arg₂ (fun dec s ↦ @Finset.erase (Fin (r + 1)) dec s j.castSucc)
          (Subsingleton.elim _ _) rfl
      simpa [rj, her, add_sub_assoc] using h0
    have hfo := isMinOn_convex_add_quad (hϑ j.castSucc) (hX_conv j.castSucc)
      (A j.castSucc) rj ρ (hP j.castSucc) (x k j.castSucc) (x (k + 1) j.castSucc)
      (ht.mem_X_succ k j.castSucc) hmin_j (w.1 j.castSucc) (hw j.castSucc)
    have htail : ρ • (A j.castSucc *ᵥ x (k + 1) j.castSucc + rj) =
        -yBar A b ρ x y k + ∑ i ∈ Finset.univ.erase j,
          ρ • (A i.castSucc *ᵥ (x k i.castSucc - x (k + 1) i.castSucc)) := by
      have hsum_er : (∑ i ∈ Finset.univ.erase j.castSucc, A i *ᵥ x k i) =
          (∑ i ∈ Finset.univ.erase j, A i.castSucc *ᵥ x k i.castSucc) +
            A (Fin.last r) *ᵥ x k (Fin.last r) := by
        have h1 := Finset.add_sum_erase Finset.univ
          (fun i : Fin (r + 1) ↦ A i *ᵥ x k i) (Finset.mem_univ j.castSucc)
        have h2 := Fin.sum_univ_castSucc (f := fun i : Fin (r + 1) ↦ A i *ᵥ x k i)
        have h3 := Finset.add_sum_erase Finset.univ
          (fun i : Fin r ↦ A i.castSucc *ᵥ x k i.castSucc) (Finset.mem_univ j)
        rw [← h3, add_assoc] at h2; exact add_left_cancel (h1.trans h2)
      have hsum_next : (∑ i : Fin r, A i.castSucc *ᵥ x (k + 1) i.castSucc) =
          A j.castSucc *ᵥ x (k + 1) j.castSucc +
            ∑ i ∈ Finset.univ.erase j, A i.castSucc *ᵥ x (k + 1) i.castSucc :=
        (Finset.add_sum_erase Finset.univ
          (fun i : Fin r ↦ A i.castSucc *ᵥ x (k + 1) i.castSucc) (Finset.mem_univ j)).symm
      ext l; rw [yBar_def]
      simp only [rj, hsum_er, hsum_next, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
        Pi.neg_apply, smul_eq_mul, Finset.sum_apply, mulVec_sub, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      linarith [show ρ * (ρ⁻¹ * y k l) = y k l by
        rw [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]]
    have hgrad : ρ • ((A j.castSucc)ᵀ *ᵥ (A j.castSucc *ᵥ x (k + 1) j.castSucc + rj)) +
        P j.castSucc *ᵥ (x (k + 1) j.castSucc - x k j.castSucc) =
        (viMap A b wb).1 j.castSucc - fun j' ↦ (matG₁ A ρ P *ᵥ d₁) ⟨j, j'⟩ := by
      rw [← Matrix.mulVec_smul, htail, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_sum]
      ext j'; dsimp only [wb]; simp only [Pi.sub_apply, viMap_fst, wBar_snd]; rw [matG₁_mulVec]
      have heq_fn : ∀ i : Fin r, (fun j'' ↦ x k i.castSucc j'' - x (k + 1) i.castSucc j'') =
          x k i.castSucc - x (k + 1) i.castSucc := fun _ ↦ rfl
      have hPneg : (P j.castSucc *ᵥ (x (k + 1) j.castSucc - x k j.castSucc)) j' =
          -(P j.castSucc *ᵥ (x k j.castSucc - x (k + 1) j.castSucc)) j' := by
        rw [← neg_sub (x k j.castSucc), Matrix.mulVec_neg, Pi.neg_apply]
      simp only [hd₁_eq, heq_fn, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul, Matrix.mulVec_smul, Matrix.neg_mulVec] at hPneg ⊢
      rw [hPneg]; ring
    rw [hgrad, dotProduct_sub] at hfo; simp only [wb, wBar_fst] at hfo ⊢; linarith
  have hLast :
      (w.1 (Fin.last r) - wb.1 (Fin.last r)) ⬝ᵥ
          (((ρ • ((A (Fin.last r))ᵀ * A (Fin.last r)) + P (Fin.last r)) *ᵥ d₂₁) +
            ((1 - γ) • (A (Fin.last r))ᵀ) *ᵥ d₂₂) ≤
        ϑ (Fin.last r) (w.1 (Fin.last r)) - ϑ (Fin.last r) (wb.1 (Fin.last r)) +
          (w.1 (Fin.last r) - wb.1 (Fin.last r)) ⬝ᵥ (viMap A b wb).1 (Fin.last r) := by
    let Am := A (Fin.last r)
    let Pm := P (Fin.last r)
    let rm : L → ℝ :=
      γ • (∑ j : Fin r, A j.castSucc *ᵥ x (k + 1) j.castSucc) +
        (1 - γ) • (b - Am *ᵥ x k (Fin.last r)) - b - ρ⁻¹ • y k
    have hmin_m : IsMinOn (fun z ↦ ϑ (Fin.last r) z +
        (ρ / 2) * ((Am *ᵥ z + rm) ⬝ᵥ (Am *ᵥ z + rm)) +
        (1 / 2 : ℝ) * quadForm Pm (z - x k (Fin.last r)))
        (X (Fin.last r)) (x (k + 1) (Fin.last r)) := by
      intro z hz
      have h0 := hk.2.2.1 hz
      change subprobObjLast ϑ A b ρ γ P (x k (Fin.last r)) (fun j ↦ x (k + 1) j.castSucc)
          (y k) (x (k + 1) (Fin.last r)) ≤
        subprobObjLast ϑ A b ρ γ P (x k (Fin.last r)) (fun j ↦ x (k + 1) j.castSucc)
          (y k) z at h0
      simp only [subprobObjLast_def] at h0
      have htail_eq : ∀ u : J (Fin.last r) → ℝ,
          γ • (∑ j : Fin r, A j.castSucc *ᵥ x (k + 1) j.castSucc) +
            (1 - γ) • (b - Am *ᵥ x k (Fin.last r)) + Am *ᵥ u - b - ρ⁻¹ • y k =
          Am *ᵥ u + rm := fun u ↦ by dsimp only [Am, rm]; abel
      rwa [htail_eq (x (k + 1) (Fin.last r)), htail_eq z] at h0
    have hfo := isMinOn_convex_add_quad (hϑ (Fin.last r)) (hX_conv (Fin.last r))
      Am rm ρ (hP (Fin.last r)) (x k (Fin.last r)) (x (k + 1) (Fin.last r))
      (ht.mem_X_succ k (Fin.last r)) hmin_m (w.1 (Fin.last r)) (hw (Fin.last r))
    have htail : ρ • (Am *ᵥ x (k + 1) (Fin.last r) + rm) =
        -yBar A b ρ x y k - (1 - γ) • (y k - yBar A b ρ x y k) -
          ρ • (Am *ᵥ (x k (Fin.last r) - x (k + 1) (Fin.last r))) := by
      ext l; rw [yBar_def]
      simp only [rm, Am, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
        mulVec_sub]
      have hinv : ρ * (ρ⁻¹ * y k l) = y k l := by
        rw [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
      linarith
    have hgrad : ρ • (Amᵀ *ᵥ (Am *ᵥ x (k + 1) (Fin.last r) + rm)) +
        Pm *ᵥ (x (k + 1) (Fin.last r) - x k (Fin.last r)) =
        (viMap A b wb).1 (Fin.last r) -
          ((ρ • (Amᵀ * Am) + Pm) *ᵥ d₂₁ + ((1 - γ) • Amᵀ) *ᵥ d₂₂) := by
      rw [← Matrix.mulVec_smul, htail, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_neg,
        Matrix.mulVec_smul, Matrix.mulVec_smul, hd₂₁_eq, hd₂₂_eq]
      have hAm_mul : (ρ • (Amᵀ * Am) + Pm) *ᵥ (x k (Fin.last r) - x (k + 1) (Fin.last r)) =
          ρ • (Amᵀ *ᵥ (Am *ᵥ (x k (Fin.last r) - x (k + 1) (Fin.last r)))) +
            Pm *ᵥ (x k (Fin.last r) - x (k + 1) (Fin.last r)) := by
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
      rw [hAm_mul, Matrix.smul_mulVec]
      ext j'
      simp only [wb, viMap_fst, wBar_snd, Am, mulVec_sub, Matrix.neg_mulVec, Pi.sub_apply,
        Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hgrad, dotProduct_sub] at hfo; simp only [wb, wBar_fst] at hfo ⊢; linarith
  have hDual :
      (-(A (Fin.last r))) *ᵥ d₂₁ + ((1 / ρ) • (1 : Matrix L L ℝ)) *ᵥ d₂₂ = (viMap A b wb).2 := by
    ext l; dsimp only [wb]
    rw [hd₂₁_eq, hd₂₂_eq, viMap_snd, wBar_fst, yBar_def, Fin.sum_univ_castSucc]
    simp only [Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mulVec_sub, Finset.sum_apply]
    have hinv : 1 / ρ * (ρ * ((∑ x_1 : Fin r, (A x_1.castSucc *ᵥ x (k + 1) x_1.castSucc) l) +
        (A (Fin.last r) *ᵥ x k (Fin.last r)) l - b l)) =
        (∑ x_1 : Fin r, (A x_1.castSucc *ᵥ x (k + 1) x_1.castSucc) l) +
          (A (Fin.last r) *ᵥ x k (Fin.last r)) l - b l := by
      rw [← mul_assoc, one_div_mul_cancel hρ.ne', one_mul]
    linarith
  have hlhs_eq : toBlockVec (w - wb) ⬝ᵥ (matQ A ρ γ P *ᵥ d) =
      (∑ j : Fin r, (w.1 j.castSucc - wb.1 j.castSucc) ⬝ᵥ
          (fun j' ↦ (matG₁ A ρ P *ᵥ d₁) ⟨j, j'⟩)) +
        (w.1 (Fin.last r) - wb.1 (Fin.last r)) ⬝ᵥ
          (((ρ • ((A (Fin.last r))ᵀ * A (Fin.last r)) + P (Fin.last r)) *ᵥ d₂₁) +
            ((1 - γ) • (A (Fin.last r))ᵀ) *ᵥ d₂₂) +
        (w.2 - wb.2) ⬝ᵥ (viMap A b wb).2 := by
    rw [hQmul, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma]
    simp only [Sum.elim_inl, Sum.elim_inr, hDual, Prod.fst_sub, Prod.snd_sub,
      Pi.sub_apply, toBlockVec_apply_inl, toBlockVec_apply_inr_inl, toBlockVec_apply_inr_inr]
    have hsum1 :
        (∑ x_1 : Fin r, ∑ x_2 : J x_1.castSucc,
          (w.1 x_1.castSucc x_2 - wb.1 x_1.castSucc x_2) * (matG₁ A ρ P *ᵥ d₁) ⟨x_1, x_2⟩) =
        ∑ j : Fin r, (w.1 j.castSucc - wb.1 j.castSucc) ⬝ᵥ
          (fun j' ↦ (matG₁ A ρ P *ᵥ d₁) ⟨j, j'⟩) := rfl
    rw [hsum1, add_assoc]; rfl
  have hrhs_eq : totalObj ϑ w.1 - totalObj ϑ wb.1 + wPairing (w - wb) (viMap A b wb) =
      (∑ j : Fin r, (ϑ j.castSucc (w.1 j.castSucc) - ϑ j.castSucc (wb.1 j.castSucc) +
          (w.1 j.castSucc - wb.1 j.castSucc) ⬝ᵥ (viMap A b wb).1 j.castSucc)) +
        (ϑ (Fin.last r) (w.1 (Fin.last r)) - ϑ (Fin.last r) (wb.1 (Fin.last r)) +
          (w.1 (Fin.last r) - wb.1 (Fin.last r)) ⬝ᵥ (viMap A b wb).1 (Fin.last r)) +
        (w.2 - wb.2) ⬝ᵥ (viMap A b wb).2 := by
    rw [totalObj_def, totalObj_def, wPairing_def, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc]
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    ring
  rw [hlhs_eq, hrhs_eq]
  linarith [Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hPar j, hLast]

/-- Fixed-point characterization: if `wBar k = wSeq k`, then `wBar k` solves `VI(W, F, ϑ)`. -/
theorem isVISol_of_wBar_eq_wSeq [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ} (hϑ : ∀ i, ConvexOn ℝ Set.univ (ϑ i))
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)} (hX_conv : ∀ i, Convex ℝ (X i))
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ}
    {ρ γ : ℝ} (hρ : 0 < ρ)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ} (hP : ∀ i, (P i).IsSymm)
    {x : ℕ → UVar r J} {y : ℕ → (L → ℝ)}
    (ht : IsLGADMMTraj ϑ X A b ρ γ P x y) {k : ℕ}
    (heq : wBar A b ρ x y k = wSeq x y k) :
    IsVISol ϑ X A b (wBar A b ρ x y k) := by
  rw [isVISol_iff]
  refine ⟨mem_viConstraintSet_iff.mp (ht.wBar_mem_viConstraintSet k), fun w hw ↦ ?_⟩
  have h31 := lemma_3_1 hϑ hX_conv hρ hP ht k w (mem_viConstraintSet_iff.mpr hw)
  rw [heq, sub_self, map_zero, Matrix.mulVec_zero, dotProduct_zero] at h31
  simpa [heq] using h31

/-- Under full column rank of each `A_i`, if `A_i x_i^k = A_i \bar{x}_i^k` for all `i` and
`y^k = \bar{y}^k`, then the next iterate `w^{k+1}` solves `VI(W, F, ϑ)`. -/
theorem remark_3_1 [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ} (hϑ : ∀ i, ConvexOn ℝ Set.univ (ϑ i))
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)} (hX_conv : ∀ i, Convex ℝ (X i))
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ}
    (hAinj : ∀ i, Function.Injective (A i).mulVec) {b : L → ℝ}
    {ρ γ : ℝ} (hρ : 0 < ρ)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ} (hP : ∀ i, (P i).IsSymm)
    {x : ℕ → UVar r J} {y : ℕ → (L → ℝ)}
    (ht : IsLGADMMTraj ϑ X A b ρ γ P x y) {k : ℕ}
    (hx : ∀ i, A i *ᵥ x k i = A i *ᵥ (wBar A b ρ x y k).1 i)
    (hy : y k = yBar A b ρ x y k) :
    IsVISol ϑ X A b (wSeq x y (k + 1)) := by
  have hx_eq : x k = (wBar A b ρ x y k).1 := funext fun i ↦ hAinj i (hx i)
  have hwb_eq : wBar A b ρ x y k = wSeq x y k :=
    Prod.ext (by simp [hx_eq]) (by simp [hy])
  have hstep := wSeq_sub_succ_eq_matM_mul ht k
  rw [← hwb_eq, sub_self, map_zero, Matrix.mulVec_zero] at hstep
  have h0 : wBar A b ρ x y k - wSeq x y (k + 1) = 0 := toBlockVec.injective (by simpa using hstep)
  rw [← sub_eq_zero.mp h0]; exact isVISol_of_wBar_eq_wSeq hϑ hX_conv hρ hP ht hwb_eq

/-- Quadratic expansion identity for `(w - \bar{w}^k)^T Q (w^k - \bar{w}^k)`. -/
theorem lemma_3_2 [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ}
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)}
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ}
    {ρ γ : ℝ} (hρ : 0 < ρ) (hγ0 : 0 < γ)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ} (hP : ∀ i, (P i).IsSymm)
    {x : ℕ → UVar r J} {y : ℕ → (L → ℝ)}
    (ht : IsLGADMMTraj ϑ X A b ρ γ P x y) :
    ∀ k : ℕ, ∀ w : WVar r J L,
      toBlockVec (w - wBar A b ρ x y k) ⬝ᵥ
          (matQ A ρ γ P *ᵥ toBlockVec (wSeq x y k - wBar A b ρ x y k)) =
        (1 / 2 : ℝ) *
          (quadForm (matH A ρ γ P) (toBlockVec (w - wSeq x y (k + 1))) -
            quadForm (matH A ρ γ P) (toBlockVec (w - wSeq x y k)) +
            quadForm (matN A ρ γ P) (toBlockVec (wSeq x y k - wBar A b ρ x y k))) := by
  intro k w
  let H := matH A ρ γ P; let Q := matQ A ρ γ P
  let M := matM (A (Fin.last r)) ρ γ; let N := matN A ρ γ P
  let vw := toBlockVec w; let vwb := toBlockVec (wBar A b ρ x y k)
  let vwk := toBlockVec (wSeq x y k); let vwk1 := toBlockVec (wSeq x y (k + 1))
  have hH_symm : H.IsSymm := matH_isSymm A ρ γ hP
  have hQM : Q = H * M := matQ_eq_matH_mul_matM A hρ.ne' hγ0.ne' P
  have hN_eq : Qᵀ + Q - Mᵀ * H * M = N := matQ_transpose_add_matQ_sub A hρ.ne' hγ0.ne' hP
  have hMdiff : vwk - vwk1 = M *ᵥ (vwk - vwb) := by
    simpa [vwk, vwk1, vwb, M] using wSeq_sub_succ_eq_matM_mul ht k
  have hQdiff : Q *ᵥ (vwk - vwb) = H *ᵥ (vwk - vwk1) := by
    rw [hQM, ← Matrix.mulVec_mulVec, ← hMdiff]
  have hdot := dot_sub_mulVec_sub_eq hH_symm vw vwb vwk vwk1
  have hquadN : quadForm H (vwk - vwb) - quadForm H (vwk1 - vwb) = quadForm N (vwk - vwb) := by
    let z := vwk - vwb
    have hzw : vwk1 - vwb = z - M *ᵥ z := by dsimp only [z]; rw [← hMdiff]; abel
    have hsub := quadForm_sub_identity hH_symm z (M *ᵥ z)
    have hN_form : quadForm N z = 2 * (z ⬝ᵥ (H *ᵥ (M *ᵥ z))) - quadForm H (M *ᵥ z) := by
      have hQt : z ⬝ᵥ (Qᵀ *ᵥ z) = z ⬝ᵥ (Q *ᵥ z) := by
        rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
      have hMHM : z ⬝ᵥ ((Mᵀ * H * M) *ᵥ z) = quadForm H (M *ᵥ z) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
          ← Matrix.mulVec_mulVec, quadForm_def, dotProduct_comm (H *ᵥ (M *ᵥ z))]
      rw [quadForm_def, ← hN_eq, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub,
        dotProduct_add, hQt, hMHM, hQM, ← Matrix.mulVec_mulVec]; ring
    rw [hzw, hsub, hN_form]; ring
  simp only [map_sub] at hdot hquadN ⊢
  change (vw - vwb) ⬝ᵥ (Q *ᵥ (vwk - vwb)) =
    (1 / 2 : ℝ) * (quadForm H (vw - vwk1) - quadForm H (vw - vwk) + quadForm N (vwk - vwb))
  rw [hQdiff, hdot, ← hquadN]; ring

/-- Auxiliary variational-metric inequality combining the iterate VI inequality with the
quadratic expansion identity. -/
theorem lemma_3_3_aux [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ} (hϑ : ∀ i, ConvexOn ℝ Set.univ (ϑ i))
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)} (hX_conv : ∀ i, Convex ℝ (X i))
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ}
    {ρ γ : ℝ} (hρ : 0 < ρ) (hγ0 : 0 < γ)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ} (hP : ∀ i, (P i).IsSymm)
    {x : ℕ → UVar r J} {y : ℕ → (L → ℝ)}
    (ht : IsLGADMMTraj ϑ X A b ρ γ P x y) :
    ∀ k : ℕ, ∀ w ∈ viConstraintSet X,
      0 ≤ totalObj ϑ w.1 - totalObj ϑ (wBar A b ρ x y k).1 +
          wPairing (w - wBar A b ρ x y k) (viMap A b w) -
        (1 / 2 : ℝ) *
          (quadForm (matH A ρ γ P) (toBlockVec (w - wSeq x y (k + 1))) -
            quadForm (matH A ρ γ P) (toBlockVec (w - wSeq x y k)) +
            quadForm (matN A ρ γ P) (toBlockVec (wSeq x y k - wBar A b ρ x y k))) := by
  intro k w hw
  have h31 := lemma_3_1 hϑ hX_conv hρ hP ht k w hw
  have h32 := lemma_3_2 hρ hγ0 hP ht k w
  have hmon : wPairing (w - wBar A b ρ x y k) (viMap A b w) =
      wPairing (w - wBar A b ρ x y k) (viMap A b (wBar A b ρ x y k)) := by
    have hz := wPairing_sub_viMap_eq_zero A b w (wBar A b ρ x y k)
    rw [wPairing_comm (w - wBar A b ρ x y k), wPairing_sub_left, wPairing_comm,
      wPairing_comm (viMap A b _)] at hz
    linarith
  linarith

/-- Fejér-type contraction inequality for `wSeq` with respect to any VI solution `wStar`. -/
theorem lemma_3_3 [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ} (hϑ : ∀ i, ConvexOn ℝ Set.univ (ϑ i))
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)} (hX_conv : ∀ i, Convex ℝ (X i))
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ}
    {ρ γ : ℝ} (hρ : 0 < ρ) (hγ0 : 0 < γ)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ} (hP : ∀ i, (P i).IsSymm)
    {x : ℕ → UVar r J} {y : ℕ → (L → ℝ)}
    (ht : IsLGADMMTraj ϑ X A b ρ γ P x y)
    {wStar : WVar r J L} (hwStar : IsVISol ϑ X A b wStar) (k : ℕ) :
    quadForm (matH A ρ γ P) (toBlockVec (wSeq x y (k + 1) - wStar)) ≤
      quadForm (matH A ρ γ P) (toBlockVec (wSeq x y k - wStar)) -
        quadForm (matN A ρ γ P) (toBlockVec (wSeq x y k - wBar A b ρ x y k)) := by
  rw [isVISol_iff] at hwStar
  have haux := lemma_3_3_aux hϑ hX_conv hρ hγ0 hP ht k wStar
    (mem_viConstraintSet_iff.mpr hwStar.1)
  have hvi := hwStar.2 (wBar A b ρ x y k)
    (mem_viConstraintSet_iff.mp (ht.wBar_mem_viConstraintSet k))
  have hpair : wPairing (wBar A b ρ x y k - wStar) (viMap A b wStar) =
      -wPairing (wStar - wBar A b ρ x y k) (viMap A b wStar) := by
    rw [← neg_sub wStar (wBar A b ρ x y k),
      show -(wStar - wBar A b ρ x y k) = (-1 : ℝ) • (wStar - wBar A b ρ x y k) by
        rw [neg_one_smul], wPairing_smul_left]; ring
  rw [hpair] at hvi
  rw [← neg_sub (wSeq x y (k + 1)) wStar, map_neg, quadForm_neg,
    ← neg_sub (wSeq x y k) wStar, map_neg, quadForm_neg] at haux
  linarith

/-- Global convergence of the L-GADMM sequence `wSeq x y` from any starting point `(x 0, y 0)`
to a variational inequality solution `wInf`, assuming `matG₁ ≻ 0`, `P_m ≻ 0`, and existence of a
VI solution. -/
theorem theorem_3_1 [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ} (hϑ : ∀ i, ConvexOn ℝ Set.univ (ϑ i))
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)}
    (hX_conv : ∀ i, Convex ℝ (X i)) (hX_closed : ∀ i, IsClosed (X i))
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ}
    {ρ γ : ℝ} (hρ : 0 < ρ) (hγ0 : 0 < γ) (hγ2 : γ < 2)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ}
    (hG₁ : (matG₁ A ρ P).PosDef) (hPm : (P (Fin.last r)).PosDef)
    {x : ℕ → UVar r J} {y : ℕ → (L → ℝ)}
    (ht : IsLGADMMTraj ϑ X A b ρ γ P x y)
    (hwStar : ∃ wStar, IsVISol ϑ X A b wStar) :
    ∃ wInf : WVar r J L,
      IsVISol ϑ X A b wInf ∧ Filter.Tendsto (wSeq x y) Filter.atTop (nhds wInf) := by
  obtain ⟨wStar, hwS⟩ := hwStar
  have hP : ∀ i : Fin (r + 1), (P i).IsSymm := fun i ↦ Fin.lastCases hPm.isHermitian.isSymm
    (fun j ↦ (posDef_diag_of_matG₁_posDef hG₁ j).isHermitian.isSymm) i
  let H := matH A ρ γ P; let N := matN A ρ γ P
  have hH_pos : H.PosDef := matH_posDef A hρ hγ0 hγ2 hP hG₁ (Or.inl hPm)
  have hN_pos : N.PosDef := matN_posDef A hρ hγ2 hG₁ hPm
  let q : ℕ → ℝ := fun k ↦ quadForm H (toBlockVec (wSeq x y k - wStar))
  let dN : ℕ → ℝ := fun k ↦ quadForm N (toBlockVec (wSeq x y k - wBar A b ρ x y k))
  have hfejer : ∀ k, q (k + 1) ≤ q k - dN k := fun k ↦ lemma_3_3 hϑ hX_conv hρ hγ0 hP ht hwS k
  have hdN_nonneg : ∀ k, 0 ≤ dN k := fun k ↦ quadForm_nonneg_of_posSemidef hN_pos.posSemidef _
  have hq_nonneg : ∀ k, 0 ≤ q k := fun k ↦ quadForm_nonneg_of_posSemidef hH_pos.posSemidef _
  have hq_anti : Antitone q :=
    antitone_nat_of_succ_le fun k ↦ by linarith [hfejer k, hdN_nonneg k]
  have hsum_le : ∀ K : ℕ, ∑ k ∈ Finset.range K, dN k ≤ q 0 := fun K ↦ by
    have hs : ∑ k ∈ Finset.range K, dN k ≤ q 0 - q K := by
      induction K with
      | zero => simp
      | succ K ih => rw [Finset.sum_range_succ]; linarith [hfejer K]
    linarith [hq_nonneg K]
  obtain ⟨cN, hcN, hcoercN⟩ := posDef_coercive hN_pos
  obtain ⟨cH, hcH, hcoercH⟩ := posDef_coercive hH_pos
  have hdiff_vec_tendsto : Filter.Tendsto
      (fun k ↦ toBlockVec (wSeq x y k - wBar A b ρ x y k)) Filter.atTop (nhds 0) :=
    tendsto_zero_of_quadForm_tendsto hcN hcoercN
      ((summable_of_sum_range_le hdN_nonneg hsum_le).tendsto_atTop_zero)
  have hdiff_norm_bdd : ∃ R₀ : ℝ, ∀ k, ‖toBlockVec (wSeq x y k - wBar A b ρ x y k)‖ ≤ R₀ := by
    obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp
      (tendsto_zero_iff_norm_tendsto_zero.mp hdiff_vec_tendsto)) 1 zero_lt_one
    refine ⟨1 + ∑ j ∈ Finset.range K₀, ‖toBlockVec (wSeq x y j - wBar A b ρ x y j)‖, fun k ↦ ?_⟩
    by_cases hk : K₀ ≤ k
    · have h1 := hK₀ k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      have hnn : 0 ≤ ∑ j ∈ Finset.range K₀, ‖toBlockVec (wSeq x y j - wBar A b ρ x y j)‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    · push Not at hk
      linarith [Finset.single_le_sum (s := Finset.range K₀)
        (fun j _ ↦ norm_nonneg (toBlockVec (wSeq x y j - wBar A b ρ x y j)))
        (Finset.mem_range.mpr hk)]
  obtain ⟨R₀, hR₀⟩ := hdiff_norm_bdd
  have hseq_bdd : ∀ k, ‖toBlockVec (wSeq x y k - wStar)‖ ≤ max 1 (q 0 / cH) := fun k ↦ by
    have h2 : ‖toBlockVec (wSeq x y k - wStar)‖ ^ 2 ≤ q 0 / cH :=
      (le_div_iff₀ hcH).mpr (by linarith [(hcoercH _).trans (hq_anti (Nat.zero_le k))])
    by_cases hn : ‖toBlockVec (wSeq x y k - wStar)‖ ≤ 1
    · exact hn.trans (le_max_left _ _)
    · push Not at hn
      exact ((by nlinarith : ‖toBlockVec (wSeq x y k - wStar)‖ ≤
        ‖toBlockVec (wSeq x y k - wStar)‖ ^ 2).trans h2).trans (le_max_right _ _)
  let R : ℝ := ‖toBlockVec wStar‖ + max 1 (q 0 / cH) + R₀
  have hwbar_mem :
      ∀ k, toBlockVec (wBar A b ρ x y k) ∈ Metric.closedBall (0 : WIdx r J L → ℝ) R :=
    fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [show toBlockVec (wBar A b ρ x y k) =
          toBlockVec wStar + toBlockVec (wSeq x y k - wStar) -
            toBlockVec (wSeq x y k - wBar A b ρ x y k) by
          simp only [← map_add, ← map_sub]; congr 1; abel]
      linarith [norm_add_le (toBlockVec wStar) (toBlockVec (wSeq x y k - wStar)),
        norm_sub_le (toBlockVec wStar + toBlockVec (wSeq x y k - wStar))
          (toBlockVec (wSeq x y k - wBar A b ρ x y k)), hseq_bdd k, hR₀ k]
  obtain ⟨vInf, _, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall (0 : WIdx r J L → ℝ) R).tendsto_subseq hwbar_mem
  have hφ_tend' : Filter.Tendsto (fun j ↦ toBlockVec (wBar A b ρ x y (φ j)))
      Filter.atTop (nhds vInf) := hφ_tend
  have hcont_tbv : Continuous (toBlockVec : WVar r J L → (WIdx r J L → ℝ)) :=
    (toBlockVec : WVar r J L ≃ₗ[ℝ] _).toLinearMap.continuous_of_finiteDimensional
  have hcont_tbvs : Continuous (toBlockVec.symm : (WIdx r J L → ℝ) → WVar r J L) :=
    (toBlockVec.symm : (WIdx r J L → ℝ) ≃ₗ[ℝ] _).toLinearMap.continuous_of_finiteDimensional
  let wInf : WVar r J L := toBlockVec.symm vInf
  have hwbar_sub_tend :
      Filter.Tendsto (fun j ↦ wBar A b ρ x y (φ j)) Filter.atTop (nhds wInf) := by
    have hcomp : (fun j ↦ wBar A b ρ x y (φ j)) =
        toBlockVec.symm ∘ (fun j ↦ toBlockVec (wBar A b ρ x y (φ j))) :=
      funext fun j ↦ (toBlockVec.symm_apply_apply _).symm
    rw [hcomp]; exact hcont_tbvs.continuousAt.tendsto.comp hφ_tend'
  have hdiff_sub : Filter.Tendsto
      (fun j ↦ toBlockVec (wSeq x y (φ j) - wBar A b ρ x y (φ j))) Filter.atTop (nhds 0) :=
    hdiff_vec_tendsto.comp hφ_mono.tendsto_atTop
  have hwInf_sol : IsVISol ϑ X A b wInf := by
    rw [isVISol_iff]
    refine ⟨mem_viConstraintSet_iff.mp ((isClosed_viConstraintSet hX_closed).mem_of_tendsto
      hwbar_sub_tend (Filter.Eventually.of_forall fun j ↦ ht.wBar_mem_viConstraintSet (φ j))),
      fun w hw ↦ ?_⟩
    have hlhs_tend : Filter.Tendsto
        (fun j ↦ toBlockVec (w - wBar A b ρ x y (φ j)) ⬝ᵥ
          (matQ A ρ γ P *ᵥ toBlockVec (wSeq x y (φ j) - wBar A b ρ x y (φ j))))
        Filter.atTop (nhds 0) := by
      have hvec1 := hcont_tbv.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := w)).sub hwbar_sub_tend)
      have hmul : Continuous (fun v : WIdx r J L → ℝ ↦ matQ A ρ γ P *ᵥ v) :=
        Continuous.matrix_mulVec continuous_const continuous_id
      have hvec2 : Filter.Tendsto
          (fun j ↦ matQ A ρ γ P *ᵥ toBlockVec (wSeq x y (φ j) - wBar A b ρ x y (φ j)))
          Filter.atTop (nhds 0) := by
        simpa only [Matrix.mulVec_zero, Function.comp_def] using
          hmul.continuousAt.tendsto.comp hdiff_sub
      simpa only [dotProduct_zero, Function.comp_def] using
        continuous_dotProduct.continuousAt.tendsto.comp (hvec1.prodMk_nhds hvec2)
    have hrhs_tend : Filter.Tendsto
        (fun j ↦ totalObj ϑ w.1 - totalObj ϑ (wBar A b ρ x y (φ j)).1 +
          wPairing (w - wBar A b ρ x y (φ j)) (viMap A b (wBar A b ρ x y (φ j))))
        Filter.atTop
        (nhds (totalObj ϑ w.1 - totalObj ϑ wInf.1 + wPairing (w - wInf) (viMap A b wInf))) := by
      have hobj := (continuous_totalObj hϑ).continuousAt.tendsto.comp
        (continuous_fst.continuousAt.tendsto.comp hwbar_sub_tend)
      have hvi := (continuous_viMap A b).continuousAt.tendsto.comp hwbar_sub_tend
      have hpair : Filter.Tendsto
          (fun j ↦ wPairing (w - wBar A b ρ x y (φ j)) (viMap A b (wBar A b ρ x y (φ j))))
          Filter.atTop (nhds (wPairing (w - wInf) (viMap A b wInf))) := by
        simp_rw [wPairing_eq_dotProduct]
        exact continuous_dotProduct.continuousAt.tendsto.comp
          ((hcont_tbv.continuousAt.tendsto.comp
            ((tendsto_const_nhds (x := w)).sub hwbar_sub_tend)).prodMk_nhds
            (hcont_tbv.continuousAt.tendsto.comp hvi))
      exact (tendsto_const_nhds.sub hobj).add hpair
    exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
      (Filter.Eventually.of_forall fun j ↦
        lemma_3_1 hϑ hX_conv hρ hP ht (φ j) w (mem_viConstraintSet_iff.mpr hw))
  let qInf : ℕ → ℝ := fun k ↦ quadForm H (toBlockVec (wSeq x y k - wInf))
  have hqInf_anti : Antitone qInf := antitone_nat_of_succ_le fun k ↦ by
    linarith [lemma_3_3 hϑ hX_conv hρ hγ0 hP ht hwInf_sol k, hdN_nonneg k]
  have hqInf_nonneg : ∀ k, 0 ≤ qInf k := fun k ↦ quadForm_nonneg_of_posSemidef hH_pos.posSemidef _
  have hqInf_sub : Filter.Tendsto (fun j ↦ qInf (φ j)) Filter.atTop (nhds 0) := by
    have heq : (fun j ↦ toBlockVec (wSeq x y (φ j) - wInf)) =
        fun j ↦ toBlockVec (wSeq x y (φ j) - wBar A b ρ x y (φ j)) +
          (toBlockVec (wBar A b ρ x y (φ j)) - vInf) := by
      ext j p; simp only [map_sub, Pi.add_apply, Pi.sub_apply, wInf, LinearEquiv.apply_symm_apply]
      ring
    have h2 : Filter.Tendsto (fun j ↦ toBlockVec (wBar A b ρ x y (φ j)) - vInf) Filter.atTop
        (nhds 0) := by simpa only [sub_self] using hφ_tend'.sub (tendsto_const_nhds (x := vInf))
    have hseq_sub : Filter.Tendsto (fun j ↦ toBlockVec (wSeq x y (φ j) - wInf))
        Filter.atTop (nhds 0) := by
      rw [heq, ← add_zero (0 : WIdx r J L → ℝ)]; exact hdiff_sub.add h2
    have hcomp : (fun j ↦ qInf (φ j)) =
        quadForm H ∘ (fun j ↦ toBlockVec (wSeq x y (φ j) - wInf)) := rfl
    rw [hcomp]; simpa only [quadForm_zero_vec] using
      (continuous_quadForm H).continuousAt.tendsto.comp hseq_sub
  have hqInf_tend : Filter.Tendsto qInf Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨J₀, hJ₀⟩ := (Metric.tendsto_atTop.mp hqInf_sub) ε hε
    refine ⟨φ J₀, fun k hk ↦ ?_⟩
    have h0 := hJ₀ J₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hqInf_nonneg (φ J₀))] at h0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hqInf_nonneg k)]; exact (hqInf_anti hk).trans_lt h0
  have hw_sub_tend : Filter.Tendsto (fun k ↦ wSeq x y k - wInf) Filter.atTop (nhds 0) := by
    have hcomp : (fun k ↦ wSeq x y k - wInf) =
        toBlockVec.symm ∘ (fun k ↦ toBlockVec (wSeq x y k - wInf)) :=
      funext fun k ↦ (toBlockVec.symm_apply_apply _).symm
    rw [hcomp]; simpa only [map_zero] using hcont_tbvs.continuousAt.tendsto.comp
      (tendsto_zero_of_quadForm_tendsto hcH hcoercH hqInf_tend)
  refine ⟨wInf, hwInf_sol, ?_⟩
  simpa only [sub_add_cancel, zero_add] using hw_sub_tend.add_const wInf

end GlobalConvergence

end

end Papers.arxiv_2204_08273
