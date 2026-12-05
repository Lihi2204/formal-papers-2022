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

public import Papers.arxiv_2204_08273.MatrixCalibrationUpdates

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

/-!
# Linearized Generalized ADMM (Multi-Block): Counterexamples and Errata

Formal counterexamples demonstrating mathematical gaps and errata in He–Zhang–Li
(`arXiv:2204.08273v1`) under all standing assumptions.

## Main declarations

* `counterexample_section2_vi_empty`: Section 2 constraint-qualification gap where problem (1)
  has a solution yet `IsVISol` is empty.
* `counterexample_lemma2_1_not_posDef_H_and_N`: Lemma 2.1 (II)–(III) failure under
  `P_m + (ρ / γ) A_mᵀ A_m ≻ 0` (`matH` and `matN` fail to be positive semidefinite).
* `counterexample_alg1_unbounded_subprob`: for `γ < 1` with `P_m + (ρ / γ) A_mᵀ A_m ≻ 0` and
  `P_m + ρ A_mᵀ A_m ⊁ 0`, the last-block subproblem is unbounded below and no trajectory exists.
* `counterexample_divergence_and_monotone_failures`: for `1 < γ < 2` with both
  `P_m + ρ A_mᵀ A_m ≻ 0` and `P_m + (ρ / γ) A_mᵀ A_m ≻ 0` (and a unique `IsVISol`), an explicit
  Algorithm 1 trajectory diverges exponentially and violates Lemma 4.4, Lemma 4.5, Lemma 3.3,
  Theorem 4.4, Theorem 4.1 (for all `t > 0`), Theorem 4.5 (under both `P_m` and padded `H`), and
  Theorem 3.1.
* `counterexample_section5_nonscalar_P`: for a non-scalar SPD proximal matrix `P₁` satisfying
  `G₁ ≻ 0`, `∀ i, Pᵢ ≻ 0`, `ρ = 1`, and `γ ∈ (0, 2)`, the unweighted Frobenius projection eq. (63)
  fails to minimize the `X₁`-subproblem of (62).

## Source correspondence

`LGADMM-template.tex`:
- Section 2 (paragraph after eq. (9)): `counterexample_section2_vi_empty`.
- Section 2 Lemma 2.1 (II)–(III): `counterexample_lemma2_1_not_posDef_H_and_N`.
- Section 1 (after eq. (6)) and Section 3 Algorithm 1: `counterexample_alg1_unbounded_subprob`.
- Sections 3–4 (Lemma 3.3, Theorem 3.1, Theorem 4.1, Lemma 4.4, Lemma 4.5, Theorems 4.4–4.5):
  `counterexample_divergence_and_monotone_failures`.
- Section 5, eqs. (62)–(63): `counterexample_section5_nonscalar_P`.

## Formalization Notes

All five counterexamples witness exact failures of unpatched source claims under all standing
hypotheses (`1 ≤ r` multi-block, nonempty finite block/constraint dimensions, convexity, closed
convex constraints, full column rank `A_i`), corresponding to Items 1, 2, 3, and 4 in
`README.md#formalization-notes`.
-/

noncomputable section

open Matrix Set Topology Filter

namespace Papers.arxiv_2204_08273

private lemma mulVec_fin1 (M : Matrix (Fin 1) (Fin 1) ℝ) (z : Fin 1 → ℝ) :
    (M *ᵥ z) 0 = M 0 0 * z 0 := by
  simp [mulVec, dotProduct]

private lemma posDef_fin1 {M : Matrix (Fin 1) (Fin 1) ℝ} (hM : 0 < M 0 0) : M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun v hv ↦ ?_⟩
  have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i; exact h)
  have hdot : star v ⬝ᵥ (M *ᵥ v) = M 0 0 * (v 0) ^ 2 := by simp [dotProduct, mulVec]; ring
  rw [hdot]
  exact mul_pos hM (sq_pos_iff.mpr hv0)

private lemma matG₁_posDef_fin1 {L : Type*} [Fintype L]
    (A : Fin 2 → Matrix L (Fin 1) ℝ) (ρ : ℝ) {P : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ}
    (hP0 : 0 < P 0 0 0) : (matG₁ A ρ P).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (matG₁_isSymm A ρ fun i ↦ by ext a b; fin_cases a; fin_cases b; rfl).eq
  · have hv0 : v ⟨0, 0⟩ ≠ 0 := fun h ↦ hv (funext fun ⟨i, j⟩ ↦ by
      fin_cases i; fin_cases j; exact h)
    have her : (Finset.univ.erase (0 : Fin 1) : Finset (Fin 1)) = ∅ := by
      ext i; simp [Fin.eq_zero i]
    have hmul : (matG₁ A ρ P *ᵥ v) ⟨0, 0⟩ = P 0 0 0 * v ⟨0, 0⟩ := by
      have hm := matG₁_mulVec A ρ P v 0 0
      rw [her, Finset.sum_empty, sub_zero] at hm
      simpa [show (0 : Fin 1).castSucc = 0 from rfl, mulVec_fin1] using hm
    have hdot : star v ⬝ᵥ (matG₁ A ρ P *ᵥ v) = P 0 0 0 * (v ⟨0, 0⟩) ^ 2 := by
      simp only [star_trivial, dotProduct, Fintype.sum_sigma, Fintype.sum_unique,
        Fin.default_eq_zero, hmul]
      ring
    rw [hdot]
    exact mul_pos hP0 (sq_pos_iff.mpr hv0)

private lemma matG₁_quadForm_fin1 (A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) (ρ : ℝ)
    (P : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) (w : WVar 1 (fun _ ↦ Fin 1) (Fin 1)) :
    (fun p ↦ toBlockVec w (Sum.inl p)) ⬝ᵥ
        (matG₁ A ρ P *ᵥ fun p ↦ toBlockVec w (Sum.inl p)) =
      P 0 0 0 * (w.1 0 0) ^ 2 := by
  have her : (Finset.univ.erase (0 : Fin 1) : Finset (Fin 1)) = ∅ := by
    ext i; simp [Fin.eq_zero i]
  have hmul : (matG₁ A ρ P *ᵥ fun p ↦ toBlockVec w (Sum.inl p)) ⟨0, 0⟩ = P 0 0 0 * w.1 0 0 := by
    have hm := matG₁_mulVec A ρ P (fun p ↦ toBlockVec w (Sum.inl p)) 0 0
    rw [her, Finset.sum_empty, sub_zero] at hm
    simpa [show (0 : Fin 1).castSucc = 0 from rfl, mulVec_fin1, toBlockVec_apply_inl] using hm
  simp only [dotProduct, Fintype.sum_sigma, Fintype.sum_unique, Fin.default_eq_zero, hmul,
    toBlockVec_apply_inl, Fin.castSucc_zero]
  ring

private lemma quadForm_matH_fin1 (A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) (ρ γ : ℝ)
    (P : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) (w : WVar 1 (fun _ ↦ Fin 1) (Fin 1)) :
    quadForm (matH A ρ γ P) (toBlockVec w) =
      P 0 0 0 * (w.1 0 0) ^ 2 +
        (P 1 0 0 + (ρ / γ) * (A 1 0 0) ^ 2) * (w.1 1 0) ^ 2 +
        2 * (((1 - γ) / γ) * A 1 0 0) * (w.1 1 0) * (w.2 0) +
        (1 / (γ * ρ)) * (w.2 0) ^ 2 := by
  let v₁ : RIdx 1 (fun _ ↦ Fin 1) → ℝ := fun p ↦ toBlockVec w (Sum.inl p)
  let v₂ : Fin 1 ⊕ Fin 1 → ℝ := fun q ↦ toBlockVec w (Sum.inr q)
  have hsplit : toBlockVec w = Sum.elim v₁ v₂ := funext fun | Sum.inl _ => rfl | Sum.inr _ => rfl
  have h2 : v₂ ⬝ᵥ
      (Matrix.fromBlocks (P (Fin.last 1) + (ρ / γ) • ((A (Fin.last 1))ᵀ * A (Fin.last 1)))
        (((1 - γ) / γ) • (A (Fin.last 1))ᵀ) (((1 - γ) / γ) • A (Fin.last 1))
        ((1 / (γ * ρ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ v₂) =
      (P 1 0 0 + (ρ / γ) * (A 1 0 0) ^ 2) * (w.1 1 0) ^ 2 +
        2 * (((1 - γ) / γ) * A 1 0 0) * (w.1 1 0) * (w.2 0) +
        (1 / (γ * ρ)) * (w.2 0) ^ 2 := by
    let u₁ : Fin 1 → ℝ := fun j ↦ v₂ (Sum.inl j)
    let u₂ : Fin 1 → ℝ := fun l ↦ v₂ (Sum.inr l)
    have hs2 : v₂ = Sum.elim u₁ u₂ := funext fun | Sum.inl _ => rfl | Sum.inr _ => rfl
    rw [hs2, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, dotProduct, Fintype.sum_unique,
      Fin.default_eq_zero, Matrix.add_mulVec, Matrix.smul_mulVec, mulVec_fin1, Pi.add_apply,
      Pi.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, smul_eq_mul,
      u₁, u₂, v₂, toBlockVec_apply_inr_inl, toBlockVec_apply_inr_inr]
    rw [hlast]
    ring
  rw [quadForm_def, matH_def, hsplit, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Function.comp_def, Sum.elim_inl,
    Sum.elim_inr]
  rw [matG₁_quadForm_fin1, h2]; ring

private lemma quadForm_matN_fin1 (A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) (ρ γ : ℝ)
    (P : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ) (w : WVar 1 (fun _ ↦ Fin 1) (Fin 1)) :
    quadForm (matN A ρ γ P) (toBlockVec w) =
      P 0 0 0 * (w.1 0 0) ^ 2 + P 1 0 0 * (w.1 1 0) ^ 2 + ((2 - γ) / ρ) * (w.2 0) ^ 2 := by
  let v₁ : RIdx 1 (fun _ ↦ Fin 1) → ℝ := fun p ↦ toBlockVec w (Sum.inl p)
  let v₂ : Fin 1 ⊕ Fin 1 → ℝ := fun q ↦ toBlockVec w (Sum.inr q)
  have hsplit : toBlockVec w = Sum.elim v₁ v₂ := funext fun | Sum.inl _ => rfl | Sum.inr _ => rfl
  have h2 : v₂ ⬝ᵥ
      (Matrix.fromBlocks (P (Fin.last 1)) 0 0 (((2 - γ) / ρ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ
        v₂) =
      P 1 0 0 * (w.1 1 0) ^ 2 + ((2 - γ) / ρ) * (w.2 0) ^ 2 := by
    let u₁ : Fin 1 → ℝ := fun j ↦ v₂ (Sum.inl j)
    let u₂ : Fin 1 → ℝ := fun l ↦ v₂ (Sum.inr l)
    have hs2 : v₂ = Sum.elim u₁ u₂ := funext fun | Sum.inl _ => rfl | Sum.inr _ => rfl
    rw [hs2, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
    simp only [Matrix.zero_mulVec, add_zero, zero_add, Function.comp_def, Sum.elim_inl,
      Sum.elim_inr, dotProduct, Fintype.sum_unique, Fin.default_eq_zero, Matrix.smul_mulVec,
      mulVec_fin1, Pi.smul_apply, Matrix.one_apply_eq, smul_eq_mul, u₁, u₂, v₂,
      toBlockVec_apply_inr_inl, toBlockVec_apply_inr_inr]
    rw [hlast]
    ring
  rw [quadForm_def, matN_def, hsplit, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Function.comp_def, Sum.elim_inl,
    Sum.elim_inr]
  rw [matG₁_quadForm_fin1, h2]
  ring

public section

/-- Under all standing convexity, nonemptiness, closedness, and full-column-rank assumptions,
a multi-block constrained minimization problem can admit a unique feasible optimal point while
the variational-inequality solution set `IsVISol` is empty. -/
theorem counterexample_section2_vi_empty :
    ∃ (r : ℕ) (J : Fin (r + 1) → Type) (L : Type)
      (_ : ∀ i, Fintype (J i)) (_ : Fintype L)
      (ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ) (X : (i : Fin (r + 1)) → Set (J i → ℝ))
      (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (b : L → ℝ),
      1 ≤ r ∧ (∀ i, Nonempty (J i)) ∧ Nonempty L ∧
      (∀ i, ConvexOn ℝ Set.univ (ϑ i)) ∧ (∀ i, (X i).Nonempty) ∧
      (∀ i, IsClosed (X i)) ∧ (∀ i, Convex ℝ (X i)) ∧
      (∀ i, Function.Injective (A i).mulVec) ∧
      (∃ u, IsProblemMin ϑ X A b u) ∧ ¬ ∃ w, IsVISol ϑ X A b w := by
  let J : Fin 2 → Type := fun i ↦ Fin (if i = 0 then 2 else 1)
  let ϑ : (i : Fin 2) → (J i → ℝ) → ℝ := fun i ↦ match i with
    | ⟨0, _⟩ => fun u ↦ u 0
    | ⟨1, _⟩ => fun _ ↦ 0
  let X : (i : Fin 2) → Set (J i → ℝ) := fun i ↦ match i with
    | ⟨0, _⟩ => {u : Fin 2 → ℝ | (u 0) ^ 2 ≤ u 1}
    | ⟨1, _⟩ => Set.univ
  let A : (i : Fin 2) → Matrix (Fin 2) (J i) ℝ := fun i ↦ match i with
    | ⟨0, _⟩ => (1 : Matrix (Fin 2) (Fin 2) ℝ)
    | ⟨1, _⟩ => Matrix.of ![![1], ![0]]
  have hsumJ0 : ∀ f : J 0 → ℝ, (∑ x, f x) = f 0 + f 1 := fun f ↦ Fin.sum_univ_two f
  have hsumJ1 : ∀ f : J 1 → ℝ, (∑ x, f x) = f 0 := fun f ↦ Fin.sum_univ_one f
  have hsumA : ∀ u : UVar 1 J,
      (∑ i, A i *ᵥ u i) 0 = u 0 0 + u 1 0 ∧ (∑ i, A i *ᵥ u i) 1 = u 0 1 := fun u ↦ by
    simp [Fin.sum_univ_succ, Fin.succ_zero_eq_one, A, mulVec, dotProduct, hsumJ0, hsumJ1]
  refine ⟨1, J, Fin 2, fun _ ↦ inferInstance, inferInstance, ϑ, X, A, 0,
    le_rfl, fun i ↦ by fin_cases i <;> exact ⟨0⟩, ⟨0⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ by simp [ϑ, smul_eq_mul]⟩
    · exact convexOn_const 0 convex_univ
  · intro i; fin_cases i
    · exact ⟨0, by change ((0 : Fin 2 → ℝ) 0) ^ 2 ≤ (0 : Fin 2 → ℝ) 1; norm_num⟩
    · exact Set.univ_nonempty
  · intro i; fin_cases i
    · have heq : X 0 = (fun u : Fin 2 → ℝ ↦ u 1 - (u 0) ^ 2) ⁻¹' Set.Ici 0 := by
        ext u; change (u 0) ^ 2 ≤ u 1 ↔ 0 ≤ u 1 - (u 0) ^ 2; exact sub_nonneg.symm
      rw [heq]
      exact isClosed_Ici.preimage ((continuous_apply 1).sub ((continuous_apply 0).pow 2))
    · exact isClosed_univ
  · intro i; fin_cases i
    · intro u hu v hv a b ha hb hab
      change (u 0) ^ 2 ≤ u 1 at hu
      change (v 0) ^ 2 ≤ v 1 at hv
      change ((a • u + b • v) 0) ^ 2 ≤ (a • u + b • v) 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hsq : (a * u 0 + b * v 0) ^ 2 ≤ a * (u 0) ^ 2 + b * (v 0) ^ 2 := by
        have hdiff : a * (u 0) ^ 2 + b * (v 0) ^ 2 - (a * u 0 + b * v 0) ^ 2 =
            a * b * (u 0 - v 0) ^ 2 := by
          calc a * (u 0) ^ 2 + b * (v 0) ^ 2 - (a * u 0 + b * v 0) ^ 2
            _ = (a + b) * (a * (u 0) ^ 2 + b * (v 0) ^ 2) - (a * u 0 + b * v 0) ^ 2 := by
                rw [hab, one_mul]
            _ = a * b * (u 0 - v 0) ^ 2 := by ring
        nlinarith [mul_nonneg ha hb, sq_nonneg (u 0 - v 0)]
      nlinarith
    · exact convex_univ
  · intro i; fin_cases i
    · intro u v h; simpa [A] using h
    · intro u v h
      have h0 : (A 1 *ᵥ u) 0 = (A 1 *ᵥ v) 0 := congr_fun h 0
      simp only [A, mulVec, dotProduct, hsumJ1, Matrix.of_apply, Matrix.cons_val_zero,
        one_mul] at h0
      ext j; fin_cases j; exact h0
  · refine ⟨fun i ↦ 0, ?_⟩
    rw [isProblemMin_iff]
    refine ⟨fun | ⟨0, _⟩ => by change (0 : ℝ) ^ 2 ≤ 0; norm_num | ⟨1, _⟩ => Set.mem_univ _,
      by simp [mulVec_zero], fun u' hu' hfeas' ↦ ?_⟩
    have h1 : u' 0 1 = 0 := by rw [← (hsumA u').2, hfeas']; rfl
    have hmem0 : (u' 0 0) ^ 2 ≤ u' 0 1 := hu' 0
    have hu00 : u' 0 0 = 0 := by nlinarith
    simp [totalObj_def, Fin.sum_univ_two, ϑ, hu00]
  · rintro ⟨w, hw⟩
    have hmin := hw.isProblemMin
    rw [isProblemMin_iff] at hmin
    have hfeas1 : w.1 0 1 = 0 := by rw [← (hsumA w.1).2, hmin.2.1]; rfl
    have hfeas0 : w.1 0 0 + w.1 1 0 = 0 := by rw [← (hsumA w.1).1, hmin.2.1]; rfl
    have hw00 : w.1 0 0 = 0 := by
      have hm : (w.1 0 0) ^ 2 ≤ w.1 0 1 := hmin.1 0; nlinarith
    have hw10 : w.1 1 0 = 0 := by linarith
    rw [isVISol_iff] at hw
    have hA0 : ∀ v : J 0 → ℝ,
        v ⬝ᵥ (-(A 0)ᵀ *ᵥ w.2) = -(v 0 * w.2 0 + v 1 * w.2 1) := fun v ↦ by
      simp [A, dotProduct, mulVec, hsumJ0, Fin.sum_univ_two]; ring
    have hA1 : ∀ v : J 1 → ℝ, v ⬝ᵥ (-(A 1)ᵀ *ᵥ w.2) = -(v 0 * w.2 0) := fun v ↦ by
      simp [A, dotProduct, mulVec, hsumJ1, Fin.sum_univ_two]
    have hy0_sgn : ∀ s : ℝ, 0 ≤ -(s * w.2 0) := fun s ↦ by
      let u' : ∀ i : Fin 2, J i → ℝ := fun i ↦ match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => fun _ ↦ s
      have htest := hw.2 (u', w.2) fun
        | ⟨0, _⟩ => by change (0 : ℝ) ^ 2 ≤ 0; norm_num
        | ⟨1, _⟩ => Set.mem_univ _
      simp only [totalObj_def, wPairing_def, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_self,
        viMap_fst] at htest
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at htest
      have h0 : ϑ 0 (u' 0) = 0 := rfl
      have h1 : ϑ 1 (u' 1) = 0 := rfl
      have hwϑ0 : ϑ 0 (w.1 0) = 0 := hw00
      have hd0 : (u' 0 - w.1 0) ⬝ᵥ (-(A 0)ᵀ *ᵥ w.2) = 0 := by
        rw [hA0]; change -((0 - w.1 0 0) * w.2 0 + (0 - w.1 0 1) * w.2 1) = 0
        rw [hw00, hfeas1]; ring
      have hd1 : (u' 1 - w.1 1) ⬝ᵥ (-(A 1)ᵀ *ᵥ w.2) = -(s * w.2 0) := by
        rw [hA1]; change -((s - w.1 1 0) * w.2 0) = -(s * w.2 0); rw [hw10]; ring
      have hdz : (0 : Fin 2 → ℝ) ⬝ᵥ (viMap A 0 w).2 = 0 := zero_dotProduct _
      rw [h0, h1, hwϑ0, hd0, hd1, hdz] at htest; linarith
    have hy0 : w.2 0 = 0 := by linarith [hy0_sgn 1, hy0_sgn (-1)]
    let t : ℝ := -(1 / (|w.2 1| + 1))
    let u' : ∀ i : Fin 2, J i → ℝ := fun i ↦ match i with
      | ⟨0, _⟩ => ![t, t ^ 2]
      | ⟨1, _⟩ => 0
    have htest := hw.2 (u', w.2) fun
      | ⟨0, _⟩ => by change (![t, t ^ 2] 0) ^ 2 ≤ ![t, t ^ 2] 1; simp
      | ⟨1, _⟩ => Set.mem_univ _
    simp only [totalObj_def, wPairing_def, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_self,
      viMap_fst] at htest
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at htest
    have h0 : ϑ 0 (u' 0) = t := rfl
    have h1 : ϑ 1 (u' 1) = 0 := rfl
    have hwϑ0 : ϑ 0 (w.1 0) = 0 := hw00
    have hd0 : (u' 0 - w.1 0) ⬝ᵥ (-(A 0)ᵀ *ᵥ w.2) = -(t ^ 2 * w.2 1) := by
      rw [hA0]; change -((t - w.1 0 0) * w.2 0 + (t ^ 2 - w.1 0 1) * w.2 1) = -(t ^ 2 * w.2 1)
      rw [hw00, hfeas1, hy0]; ring
    have hd1 : (u' 1 - w.1 1) ⬝ᵥ (-(A 1)ᵀ *ᵥ w.2) = 0 := by
      rw [hA1]; change -((0 - w.1 1 0) * w.2 0) = 0; rw [hw10]; ring
    have hdz : (0 : Fin 2 → ℝ) ⬝ᵥ (viMap A 0 w).2 = 0 := zero_dotProduct _
    rw [h0, h1, hwϑ0, hd0, hd1, hdz] at htest
    have hd : (0 : ℝ) < |w.2 1| + 1 := by positivity
    have ht_neg : t < 0 := by dsimp only [t]; linarith [div_pos one_pos hd]
    have hfac : 0 < 1 - t * w.2 1 := by
      have habs : |t * w.2 1| < 1 := by
        rw [abs_mul]; dsimp only [t]
        rw [abs_neg, abs_div, abs_one, abs_of_pos hd, div_mul_eq_mul_div, one_mul, div_lt_one hd]
        linarith
      linarith [(abs_lt.mp habs).2]
    linarith [mul_neg_of_neg_of_pos ht_neg hfac,
      show t * (1 - t * w.2 1) = t - t ^ 2 * w.2 1 by ring]

/-- Under `0 < ρ`, `0 < γ < 2`, full-column-rank `A_i`, symmetric `P_i`, `matG₁.PosDef`, and
`(P_m + (ρ / γ) A_mᵀ A_m).PosDef` (across non-degenerate multi-block dimensions), both `matH`
and `matN` can still fail to be positive semidefinite (hence fail to be positive definite) when
`P_m` is negative definite. -/
theorem counterexample_lemma2_1_not_posDef_H_and_N :
    ∃ (r : ℕ) (J : Fin (r + 1) → Type) (L : Type)
      (_ : ∀ i, Fintype (J i)) (_ : Fintype L)
      (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (ρ γ : ℝ)
      (P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ),
      1 ≤ r ∧ (∀ i, Nonempty (J i)) ∧ Nonempty L ∧
      (∀ i, Function.Injective (A i).mulVec) ∧ 0 < ρ ∧ 0 < γ ∧ γ < 2 ∧
      (∀ i, (P i).IsSymm) ∧ (matG₁ A ρ P).PosDef ∧
      (P (Fin.last r) + (ρ / γ) • ((A (Fin.last r))ᵀ * A (Fin.last r))).PosDef ∧
      ¬ (matH A ρ γ P).PosSemidef ∧ ¬ (matH A ρ γ P).PosDef ∧
      ¬ (matN A ρ γ P).PosSemidef ∧ ¬ (matN A ρ γ P).PosDef := by
  let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let ρ : ℝ := 1
  let γ : ℝ := 3 / 2
  let P : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun i ↦ if i = 0 then 1 else (-3 / 5 : ℝ) • 1
  have hnotH : ¬ (matH A ρ γ P).PosSemidef := fun hH ↦ by
    let w : WVar 1 (fun _ ↦ Fin 1) (Fin 1) :=
      (fun i ↦ if i = 0 then 0 else 1, fun _ ↦ 1 / 2)
    have hnn := quadForm_nonneg_of_posSemidef hH (toBlockVec w)
    rw [quadForm_matH_fin1] at hnn
    simp [w, A, P, ρ, γ] at hnn; norm_num at hnn
  have hnotN : ¬ (matN A ρ γ P).PosSemidef := fun hN ↦ by
    let w : WVar 1 (fun _ ↦ Fin 1) (Fin 1) := (fun i ↦ if i = 0 then 0 else 1, 0)
    have hnn := quadForm_nonneg_of_posSemidef hN (toBlockVec w)
    rw [quadForm_matN_fin1] at hnn
    simp [w, P, ρ, γ] at hnn; norm_num at hnn
  refine ⟨1, fun _ ↦ Fin 1, Fin 1, fun _ ↦ inferInstance, inferInstance, A, ρ, γ, P,
    le_rfl, fun _ ↦ ⟨0⟩, ⟨0⟩,
    fun i u v h ↦ by simpa [A] using h, by norm_num, by norm_num, by norm_num,
    fun i ↦ by ext a b; fin_cases a; fin_cases b; rfl,
    matG₁_posDef_fin1 A ρ (by simp [P]),
    posDef_fin1 (by simp [P, A, ρ, γ]; norm_num),
    hnotH, fun h ↦ hnotH h.posSemidef, hnotN, fun h ↦ hnotN h.posSemidef⟩

/-- Under `0 < ρ`, `0 < γ < 2`, `matG₁.PosDef`, `(P_m + (ρ / γ) A_mᵀ A_m).PosDef`, and a nonempty
`IsVISol` set (across non-degenerate multi-block dimensions), the `x_m`-subproblem can still be
unbounded below when `γ < 1` and `P_m + ρ A_mᵀ A_m` is not positive definite, so no L-GADMM
trajectory exists. -/
theorem counterexample_alg1_unbounded_subprob :
    ∃ (r : ℕ) (J : Fin (r + 1) → Type) (L : Type)
      (_ : ∀ i, Fintype (J i)) (_ : Fintype L)
      (ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ) (X : (i : Fin (r + 1)) → Set (J i → ℝ))
      (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (b : L → ℝ)
      (ρ γ : ℝ) (P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ),
      1 ≤ r ∧ (∀ i, Nonempty (J i)) ∧ Nonempty L ∧
      (∀ i, ConvexOn ℝ Set.univ (ϑ i)) ∧ (∀ i, (X i).Nonempty) ∧
      (∀ i, IsClosed (X i)) ∧ (∀ i, Convex ℝ (X i)) ∧
      (∀ i, Function.Injective (A i).mulVec) ∧ (∃ w, IsVISol ϑ X A b w) ∧
      0 < ρ ∧ 0 < γ ∧ γ < 2 ∧ (∀ i, (P i).IsSymm) ∧ (matG₁ A ρ P).PosDef ∧
      (P (Fin.last r) + (ρ / γ) • ((A (Fin.last r))ᵀ * A (Fin.last r))).PosDef ∧
      ¬ ∃ x y, IsLGADMMTraj ϑ X A b ρ γ P x y := by
  let ϑ : Fin 2 → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 0
  let X : Fin 2 → Set (Fin 1 → ℝ) := fun _ ↦ Set.univ
  let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let ρ : ℝ := 1
  let γ : ℝ := 1 / 3
  let P : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun i ↦ if i = 0 then 1 else (-2 : ℝ) • 1
  refine ⟨1, fun _ ↦ Fin 1, Fin 1, fun _ ↦ inferInstance, inferInstance, ϑ, X, A, 0, ρ, γ, P,
    le_rfl, fun _ ↦ ⟨0⟩, ⟨0⟩,
    fun _ ↦ convexOn_const 0 convex_univ, fun _ ↦ Set.univ_nonempty, fun _ ↦ isClosed_univ,
    fun _ ↦ convex_univ, fun i u v h ↦ by simpa [A] using h, ?_,
    by norm_num, by norm_num, by norm_num,
    fun i ↦ by ext a b; fin_cases a; fin_cases b; rfl,
    matG₁_posDef_fin1 A ρ (by simp [P]),
    posDef_fin1 (by simp [P, A, ρ, γ]; norm_num), ?_⟩
  · refine ⟨0, (isVISol_iff).mpr ⟨fun _ ↦ Set.mem_univ _, fun w' _ ↦ ?_⟩⟩
    simp [totalObj_def, ϑ, wPairing_def, viMap_fst, viMap_snd, mulVec_zero]
  · rintro ⟨x, y, ht⟩
    rw [isLGADMMTraj_iff] at ht
    have hmin := (ht 0).2.2.1
    let a₀ : ℝ := (1 / 3 : ℝ) * x 1 0 0 - (2 / 3 : ℝ) * x 0 1 0 - y 0 0
    let b₀ : ℝ := x 0 1 0
    let v₀ : ℝ := subprobObjLast ϑ A 0 ρ γ P (x 0 1) (fun j ↦ x 1 j.castSucc) (y 0) (x 1 1)
    let c₀ : ℝ := v₀ + b₀ ^ 2 - (1 / 2 : ℝ) * a₀ ^ 2
    let t : ℝ := 4 * |a₀ + 2 * b₀| + 4 * |c₀| + 10
    have hle : v₀ ≤ subprobObjLast ϑ A 0 ρ γ P (x 0 1) (fun j ↦ x 1 j.castSucc) (y 0)
        (fun _ ↦ t) := hmin (Set.mem_univ _)
    have heval : subprobObjLast ϑ A 0 ρ γ P (x 0 1) (fun j ↦ x 1 j.castSucc) (y 0)
        (fun _ ↦ t) =
        -(1 / 2 : ℝ) * t ^ 2 + (a₀ + 2 * b₀) * t + ((1 / 2 : ℝ) * a₀ ^ 2 - b₀ ^ 2) := by
      rw [subprobObjLast_def]
      have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
      simp only [ϑ, A, P, ρ, γ, hlast, zero_add, quadForm_def, dotProduct, Fintype.sum_unique,
        Fin.default_eq_zero, Fin.castSucc_zero, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply, Pi.zero_apply,
        Pi.smul_apply, smul_eq_mul, inv_one, one_smul]
      dsimp only [a₀, b₀]
      ring
    rw [heval] at hle
    have ht10 : 10 ≤ t := by dsimp only [t]; linarith [abs_nonneg (a₀ + 2 * b₀), abs_nonneg c₀]
    have hlin : (a₀ + 2 * b₀) * t ≤ (1 / 4 : ℝ) * t ^ 2 := by
      have ha : a₀ + 2 * b₀ ≤ (1 / 4 : ℝ) * t := by
        dsimp only [t]; linarith [le_abs_self (a₀ + 2 * b₀), abs_nonneg c₀]
      nlinarith
    have hc : -c₀ < (1 / 4 : ℝ) * t ^ 2 := by
      have hc1 : -c₀ ≤ |c₀| := neg_le_abs c₀
      have hc2 : |c₀| < (1 / 4 : ℝ) * t := by dsimp only [t]; linarith [abs_nonneg (a₀ + 2 * b₀)]
      nlinarith
    dsimp only [c₀] at hc
    linarith

private def divSeq : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | k + 1 => (-(11 / 4 : ℝ) * (divSeq k).1 + (5 / 2 : ℝ) * (divSeq k).2,
              (9 / 4 : ℝ) * (divSeq k).1 - (3 / 2 : ℝ) * (divSeq k).2)

private lemma divSeq_cone (k : ℕ) :
    (2 : ℝ) ^ k ≤ (-1 : ℝ) ^ k * (divSeq k).1 ∧ 0 ≤ -((-1 : ℝ) ^ k * (divSeq k).2) := by
  induction k with
  | zero => simp [divSeq]
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    simp only [divSeq]
    have hu : (-1 : ℝ) ^ (k + 1) *
        (-(11 / 4 : ℝ) * (divSeq k).1 + (5 / 2 : ℝ) * (divSeq k).2) =
        (11 / 4 : ℝ) * ((-1 : ℝ) ^ k * (divSeq k).1) +
          (5 / 2 : ℝ) * (-((-1 : ℝ) ^ k * (divSeq k).2)) := by rw [pow_succ]; ring
    have hv : -((-1 : ℝ) ^ (k + 1) *
        ((9 / 4 : ℝ) * (divSeq k).1 - (3 / 2 : ℝ) * (divSeq k).2)) =
        (9 / 4 : ℝ) * ((-1 : ℝ) ^ k * (divSeq k).1) +
          (3 / 2 : ℝ) * (-((-1 : ℝ) ^ k * (divSeq k).2)) := by rw [pow_succ]; ring
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    rw [hu, hv, pow_succ]
    refine ⟨by nlinarith, by nlinarith⟩

/-- Even with `1 < γ < 2`, `matG₁.PosDef`, `(P_m + (ρ / γ) A_mᵀ A_m).PosDef`, subproblem strong
convexity `(P_m + ρ A_mᵀ A_m).PosDef`, and a unique `IsVISol` at `0` (across non-degenerate
multi-block dimensions), when `P_m` is negative definite an explicit L-GADMM trajectory
starting from `(0, 1, 0)` violates the `matN`-lower bound at `k = 0`, `matH`-contraction at
`k = 0`, residual monotonicity at `k = 0`, last-block proximal monotonicity at `k = 1`, the
ergodic bound for every `t > 0`, the nonergodic `O(1 / t)` bound at `t = 1` (under both `P_m`
and padded `matH`), and iterate convergence. -/
theorem counterexample_divergence_and_monotone_failures :
    ∃ (r : ℕ) (J : Fin (r + 1) → Type) (L : Type)
      (_ : ∀ i, Fintype (J i)) (_ : Fintype L)
      (ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ) (X : (i : Fin (r + 1)) → Set (J i → ℝ))
      (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (b : L → ℝ)
      (ρ γ : ℝ) (P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ)
      (x : ℕ → UVar r J) (y : ℕ → (L → ℝ)) (wStar : WVar r J L),
      1 ≤ r ∧ (∀ i, Nonempty (J i)) ∧ Nonempty L ∧
      (∀ i, ConvexOn ℝ Set.univ (ϑ i)) ∧ (∀ i, (X i).Nonempty) ∧
      (∀ i, IsClosed (X i)) ∧ (∀ i, Convex ℝ (X i)) ∧
      (∀ i, Function.Injective (A i).mulVec) ∧ 0 < ρ ∧ 0 < γ ∧ γ < 2 ∧
      (∀ i, (P i).IsSymm) ∧ (matG₁ A ρ P).PosDef ∧
      (P (Fin.last r) + (ρ / γ) • ((A (Fin.last r))ᵀ * A (Fin.last r))).PosDef ∧
      (P (Fin.last r) + ρ • ((A (Fin.last r))ᵀ * A (Fin.last r))).PosDef ∧
      (IsVISol ϑ X A b wStar ∧ ∀ w, IsVISol ϑ X A b w → w = wStar) ∧
      IsLGADMMTraj ϑ X A b ρ γ P x y ∧
      (quadForm (matN A ρ γ P) (toBlockVec (wSeq x y 0 - wBar A b ρ x y 0)) < 0) ∧
      (quadForm (matH A ρ γ P) (toBlockVec (wSeq x y 0 - wStar)) <
        quadForm (matH A ρ γ P) (toBlockVec (wSeq x y 1 - wStar))) ∧
      (quadForm (matH A ρ γ P) (toBlockVec (wSeq x y 0 - wSeq x y 1)) <
        quadForm (matH A ρ γ P) (toBlockVec (wSeq x y 1 - wSeq x y 2))) ∧
      ((x 1 (Fin.last r) - x 2 (Fin.last r)) ⬝ᵥ ((A (Fin.last r))ᵀ *ᵥ (y 1 - y 2)) <
        (1 / 2 : ℝ) * quadForm (P (Fin.last r)) (x 1 (Fin.last r) - x 2 (Fin.last r)) -
          (1 / 2 : ℝ) * quadForm (P (Fin.last r)) (x 0 (Fin.last r) - x 1 (Fin.last r))) ∧
      (∀ t : ℕ, 0 < t → ∃ w ∈ viConstraintSet X,
        (1 / (2 * (t + 1 : ℝ))) * quadForm (matH A ρ γ P) (toBlockVec (w - wSeq x y 0)) <
          totalObj ϑ (ergodicIter A b ρ x y t).1 - totalObj ϑ w.1 +
            wPairing (ergodicIter A b ρ x y t - w) (viMap A b w)) ∧
      ((1 / min ((2 - γ) / γ) 1) * quadForm (matH A ρ γ P) (toBlockVec (wSeq x y 0 - wStar)) +
          quadForm (P (Fin.last r)) (x 0 (Fin.last r) - x 1 (Fin.last r)) <
        quadForm (matH A ρ γ P) (toBlockVec (wSeq x y 1 - wSeq x y 2)) ∧
       (1 / min ((2 - γ) / γ) 1) * quadForm (matH A ρ γ P) (toBlockVec (wSeq x y 0 - wStar)) +
          quadForm (matH A ρ γ P)
            (toBlockVec ((fun i ↦ if i = Fin.last r then x 0 i - x 1 i else 0, 0))) <
        quadForm (matH A ρ γ P) (toBlockVec (wSeq x y 1 - wSeq x y 2))) ∧
      (∀ wInf : WVar r J L, ¬ Tendsto (wSeq x y) atTop (nhds wInf)) := by
  let ϑ : Fin 2 → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 0
  let X : Fin 2 → Set (Fin 1 → ℝ) := fun i ↦ if i = 0 then {0} else Set.univ
  let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let ρ : ℝ := 1
  let γ : ℝ := 3 / 2
  let P : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun i ↦ if i = 0 then 1 else (-3 / 5 : ℝ) • 1
  let x : ℕ → UVar 1 (fun _ ↦ Fin 1) :=
    fun k i ↦ if i = 0 then 0 else fun _ ↦ (divSeq k).1
  let y : ℕ → (Fin 1 → ℝ) := fun k _ ↦ (divSeq k).2
  refine ⟨1, fun _ ↦ Fin 1, Fin 1, fun _ ↦ inferInstance, inferInstance,
    ϑ, X, A, 0, ρ, γ, P, x, y, 0,
    le_rfl, fun _ ↦ ⟨0⟩, ⟨0⟩,
    fun _ ↦ convexOn_const 0 convex_univ,
    fun | ⟨0, _⟩ => ⟨0, by simp [X]⟩ | ⟨1, _⟩ => Set.univ_nonempty,
    fun i ↦ by fin_cases i <;> simp [X],
    fun i ↦ by fin_cases i <;> simp [X, convex_singleton, convex_univ],
    fun i u v h ↦ by simpa [A] using h, by norm_num, by norm_num, by norm_num,
    fun i ↦ by ext a b; fin_cases a; fin_cases b; rfl,
    matG₁_posDef_fin1 A ρ (by simp [P]),
    posDef_fin1 (by simp [P, A, ρ, γ]; norm_num),
    posDef_fin1 (by simp [P, A, ρ]; norm_num),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨(isVISol_iff).mpr ⟨fun i ↦ by fin_cases i <;> simp [X], fun w' _ ↦ by
        simp [totalObj_def, ϑ, wPairing_def, viMap_fst, viMap_snd, mulVec_zero]⟩,
      fun w hw ↦ ?_⟩
    have hmin := hw.isProblemMin
    rw [isProblemMin_iff] at hmin
    have hw10 : w.1 0 = 0 := by simpa [X] using hmin.1 0
    have hw11 : w.1 1 = 0 := funext fun j ↦ by
      rw [Fin.eq_zero j]
      have hfeas := congr_fun hmin.2.1 0
      simp only [Finset.sum_apply, Fin.sum_univ_succ, Fintype.sum_unique, Fin.default_eq_zero,
        Fin.succ_zero_eq_one, A, Matrix.one_mulVec, hw10, Pi.zero_apply, zero_add] at hfeas
      exact hfeas
    rw [isVISol_iff] at hw
    have hy_sgn : ∀ s : ℝ, s * w.2 0 ≤ 0 := fun s ↦ by
      let u' : Fin 2 → (Fin 1 → ℝ) := fun i ↦ if i = 0 then 0 else fun _ ↦ s
      have htest := hw.2 (u', w.2) (fun i ↦ by fin_cases i <;> simp [u', X])
      simp [totalObj_def, ϑ, u', hw10, hw11, wPairing_def, viMap_fst, viMap_snd, A,
        Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct] at htest
      linarith
    have hy0 : w.2 = 0 := funext fun j ↦ by
      rw [Fin.eq_zero j]; change w.2 0 = 0; linarith [hy_sgn 1, hy_sgn (-1)]
    exact Prod.ext (funext fun i ↦ by fin_cases i <;> simp [hw10, hw11]) hy0
  · rw [isLGADMMTraj_iff]
    refine fun k ↦ ⟨fun i ↦ by fin_cases i <;> simp [x, X], ?_, ?_, ?_⟩
    · intro j; fin_cases j; intro z hz
      have hz0 : z = 0 := by simpa [X] using hz
      change subprobObjPar ϑ A 0 ρ P (x k) (y k) 0 (x (k + 1) 0) ≤
        subprobObjPar ϑ A 0 ρ P (x k) (y k) 0 z
      rw [hz0]; exact le_of_eq (congr_arg _ (by simp [x]))
    · intro z _
      have hdiff : subprobObjLast ϑ A 0 ρ γ P (x k 1) (fun j ↦ x (k + 1) j.castSucc) (y k) z -
          subprobObjLast ϑ A 0 ρ γ P (x k 1) (fun j ↦ x (k + 1) j.castSucc) (y k)
            (x (k + 1) 1) =
          (1 / 5 : ℝ) * (z 0 - x (k + 1) 1 0) ^ 2 := by
        rw [subprobObjLast_def, subprobObjLast_def]
        have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
        simp only [ϑ, A, P, ρ, γ, hlast, zero_add, quadForm_def, dotProduct, Fintype.sum_unique,
          Fin.default_eq_zero, Fin.castSucc_zero, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
          x, y, divSeq, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, inv_one, one_smul]
        ring
      change subprobObjLast ϑ A 0 ρ γ P (x k 1) (fun j ↦ x (k + 1) j.castSucc) (y k)
          (x (k + 1) 1) ≤
        subprobObjLast ϑ A 0 ρ γ P (x k 1) (fun j ↦ x (k + 1) j.castSucc) (y k) z
      linarith [hdiff, sq_nonneg (z 0 - x (k + 1) 1 0)]
    · ext l; fin_cases l; simp [y, x, divSeq, A, ρ, γ]; ring
  · rw [quadForm_matN_fin1]
    simp [wSeq_fst, wSeq_snd, wBar_fst, wBar_snd, yBar_def, x, y, divSeq, A, P, ρ, γ]; norm_num
  · rw [quadForm_matH_fin1, quadForm_matH_fin1]
    simp [wSeq_fst, wSeq_snd, x, y, divSeq, A, P, ρ, γ]; norm_num
  · rw [quadForm_matH_fin1, quadForm_matH_fin1]
    simp [wSeq_fst, wSeq_snd, x, y, divSeq, A, P, ρ, γ]; norm_num
  · have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
    simp only [hlast, x, y, divSeq, A, P, quadForm_def, dotProduct, Fintype.sum_unique,
      Fin.default_eq_zero, mulVec_fin1, Pi.sub_apply, Matrix.transpose_one, Matrix.one_apply_eq,
      Matrix.smul_apply, smul_eq_mul, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    norm_num
  · intro t _
    let e := ergodicIter A 0 ρ x y t
    let a : ℝ := e.2 0 - (e.1 0 0 + e.1 1 0) / 2
    let c₀ : ℝ := e.2 0
    let M : ℝ := 20 * (t + 1 : ℝ) * (|a| + |c₀| + 1)
    let w : WVar 1 (fun _ ↦ Fin 1) (Fin 1) :=
      (fun i ↦ if i = 0 then 0 else fun _ ↦ 1 + M, fun _ ↦ M / 2)
    refine ⟨w, (mem_viConstraintSet_iff).mpr fun i ↦ by fin_cases i <;> simp [w, X], ?_⟩
    have hq_eq : quadForm (matH A ρ γ P) (toBlockVec (w - wSeq x y 0)) =
        -(1 / 10 : ℝ) * M ^ 2 := by
      rw [quadForm_matH_fin1]
      have hd0 : divSeq 0 = (1, 0) := rfl
      simp [w, wSeq_fst, wSeq_snd, x, y, A, P, ρ, γ, hd0]
      ring
    have hwp_eq : wPairing (e - w) (viMap A 0 w) = a * M + c₀ := by
      simp only [wPairing_def, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Pi.neg_apply,
        viMap_fst, viMap_snd, Fin.sum_univ_succ, Fin.succ_zero_eq_one, Fin.default_eq_zero,
        sub_zero, dotProduct, Fintype.sum_unique, Matrix.neg_mulVec, Matrix.one_mulVec,
        Matrix.transpose_one, A, w, Pi.add_apply, Pi.zero_apply, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide]
      dsimp only [a, c₀]
      ring
    have hobj_eq : totalObj ϑ e.1 - totalObj ϑ w.1 = 0 := by
      simp [totalObj_def, ϑ]
    have hM1 : 1 ≤ M := by
      have ht1 : (1 : ℝ) ≤ (t + 1 : ℝ) := by exact_mod_cast Nat.succ_pos t
      dsimp only [M]
      nlinarith [abs_nonneg a, abs_nonneg c₀]
    have hlhs : (1 / (2 * (t + 1 : ℝ))) *
          quadForm (matH A ρ γ P) (toBlockVec (w - wSeq x y 0)) =
        -(|a| + |c₀| + 1) * M := by
      rw [hq_eq]
      dsimp only [M]
      have htne : (t + 1 : ℝ) ≠ 0 := by positivity
      field_simp [htne]
      ring
    rw [hobj_eq, hwp_eq, hlhs]
    have ha_nn : 0 ≤ (|a| + a) * M :=
      mul_nonneg (by linarith [neg_le_abs a]) (by linarith)
    have hc_nn : 0 ≤ |c₀| * M + c₀ := by
      have h1 : |c₀| ≤ |c₀| * M := le_mul_of_one_le_right (abs_nonneg c₀) hM1
      linarith [neg_le_abs c₀]
    linarith
  · have hsig : min ((2 - γ) / γ) 1 = 1 / 3 := by dsimp only [γ]; norm_num
    have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
    have hd0 : divSeq 0 = (1, 0) := rfl
    have hd1 : divSeq 1 = (-(11 / 4), 9 / 4) := by simp [divSeq]
    have hd2 : divSeq 2 = (211 / 16, -(153 / 16)) := by simp [divSeq]; norm_num
    rw [hsig, quadForm_matH_fin1, quadForm_matH_fin1, quadForm_matH_fin1]
    simp only [hlast, wSeq_fst, wSeq_snd, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
      Pi.zero_apply, x, y, A, P, ρ, γ, quadForm_def, dotProduct, Fintype.sum_unique,
      Fin.default_eq_zero, mulVec_fin1, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hd0, hd1, hd2]
    norm_num
  · intro wInf htend
    have hproj : Continuous (fun w : WVar 1 (fun _ ↦ Fin 1) (Fin 1) ↦ w.1 1 0) :=
      (continuous_apply 0).comp ((continuous_apply 1).comp continuous_fst)
    have htend0 : Tendsto (fun k ↦ (divSeq k).1) atTop (nhds (wInf.1 1 0)) := by
      simpa [Function.comp_def, wSeq_fst, x] using (hproj.tendsto wInf).comp htend
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend0 1 zero_lt_one
    obtain ⟨k, hkK, hk2⟩ : ∃ k : ℕ, K ≤ k ∧ |wInf.1 1 0| + 2 ≤ (2 : ℝ) ^ k := by
      obtain ⟨N, hN⟩ := exists_nat_gt (|wInf.1 1 0| + 2)
      refine ⟨max K N, le_max_left _ _, ?_⟩
      have h1 : (N : ℝ) ≤ ((max K N : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right K N)
      have h2 : ((max K N : ℕ) : ℝ) ≤ (2 : ℝ) ^ (max K N) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := max K N)).le
      linarith
    have hdist : dist (divSeq k).1 (wInf.1 1 0) < 1 := hK k hkK
    rw [Real.dist_eq] at hdist
    have habs : (2 : ℝ) ^ k ≤ |(divSeq k).1| := by
      calc (2 : ℝ) ^ k ≤ (-1 : ℝ) ^ k * (divSeq k).1 := (divSeq_cone k).1
        _ ≤ |(-1 : ℝ) ^ k * (divSeq k).1| := le_abs_self _
        _ = |(divSeq k).1| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have htri : |(divSeq k).1| ≤ |(divSeq k).1 - wInf.1 1 0| + |wInf.1 1 0| := by
      simpa [sub_add_cancel] using abs_add_le ((divSeq k).1 - wInf.1 1 0) (wInf.1 1 0)
    linarith

/-- For non-scalar symmetric positive definite proximal matrices `P`, the unweighted Frobenius
projection formula applied to a symmetric matrix `Z₁` fails to minimize the first block
subproblem even when `IsVISol` is nonempty, `xk` is primal-feasible, `matG₁.PosDef`,
`∀ i, (P i).IsSymm ∧ (P i).PosDef`, `(P_m + (ρ / γ) A_mᵀ A_m).PosDef`,
`(P_m + ρ A_mᵀ A_m).PosDef`, `0 < ρ`, `0 < γ < 2`, and `C, HL, HU` are symmetric with
`HL ≤ HU`. -/
theorem counterexample_section5_nonscalar_P :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (C HL HU : Matrix ι ι ℝ) (ρ γ : ℝ)
      (P : Fin 3 → Matrix (ι × ι) (ι × ι) ℝ)
      (xk : UVar 2 (fun _ : Fin 3 ↦ ι × ι)) (yk : (Fin 3 × (ι × ι)) → ℝ),
      Nonempty ι ∧ C.IsSymm ∧ HL.IsSymm ∧ HU.IsSymm ∧ (∀ i j, HL i j ≤ HU i j) ∧
      (∀ i, ConvexOn ℝ Set.univ (calibObj C i)) ∧
      (∀ i, (calibX ι HL HU i).Nonempty ∧ IsClosed (calibX ι HL HU i) ∧
        Convex ℝ (calibX ι HL HU i)) ∧
      (∀ i, Function.Injective (calibA ι i).mulVec) ∧
      (∃ w, IsVISol (calibObj C) (calibX ι HL HU) (calibA ι) 0 w) ∧
      (∀ i, xk i ∈ calibX ι HL HU i) ∧
      0 < ρ ∧ 0 < γ ∧ γ < 2 ∧
      (∀ i, (P i).IsSymm ∧ (P i).PosDef) ∧
      (matG₁ (calibA ι) ρ P).PosDef ∧
      (P (Fin.last 2) + (ρ / γ) • ((calibA ι 2)ᵀ * calibA ι 2)).PosDef ∧
      (P (Fin.last 2) + ρ • ((calibA ι 2)ᵀ * calibA ι 2)).PosDef ∧
      (P 0 + (1 + 2 * ρ) • (1 : Matrix (ι × ι) (ι × ι) ℝ)).PosDef ∧
      let Z₁ : Matrix ι ι ℝ :=
        matToVec.symm ((P 0 + (1 + 2 * ρ) • (1 : Matrix (ι × ι) (ι × ι) ℝ))⁻¹ *ᵥ
          (-(ρ • (((calibA ι 0)ᵀ * calibA ι 1) *ᵥ xk 1)) -
            ρ • (((calibA ι 0)ᵀ * calibA ι 2) *ᵥ xk 2) +
            (calibA ι 0)ᵀ *ᵥ yk + matToVec C + P 0 *ᵥ xk 0))
      Z₁.IsSymm ∧
      ¬ IsMinOn (subprobObjPar (calibObj C) (calibA ι) 0 ρ P xk yk 0)
          (psdConeVec ι) (matToVec (psdProj Z₁)) := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (-5 : ℝ) else 200
  let HU : Matrix (Fin 2) (Fin 2) ℝ := (1 / 10 : ℝ) • Matrix.of fun _ _ ↦ 1
  let HL : Matrix (Fin 2) (Fin 2) ℝ := -HU
  let ρ : ℝ := 1
  let γ : ℝ := 3 / 2
  let d₀ : (Fin 2 × Fin 2) → ℝ := fun q ↦ if q.1 = q.2 then 2 else 97
  let P : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := fun i ↦ match i with
    | ⟨0, _⟩ => Matrix.diagonal d₀
    | ⟨1, _⟩ => (2 : ℝ) • 1
    | ⟨2, _⟩ => 1
  have hHL_symm : HL.IsSymm := by ext i j; simp [HL, HU]
  have hHU_symm : HU.IsSymm := by ext i j; simp [HU]
  have hLU : ∀ i j, HL i j ≤ HU i j := fun i j ↦ by simp [HL, HU]
  have hP_pd : ∀ i, (P i).PosDef := fun i ↦ by
    fin_cases i
    · exact Matrix.PosDef.diagonal fun q ↦ by dsimp only [d₀]; split_ifs <;> norm_num
    · exact Matrix.PosDef.one.smul (by norm_num)
    · exact Matrix.PosDef.one
  have hP_symm : ∀ i, (P i).IsSymm := fun i ↦ (hP_pd i).isHermitian.isSymm
  have hG₁ : (matG₁ (calibA (Fin 2)) ρ P).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (matG₁_isSymm (calibA (Fin 2)) ρ fun i ↦ hP_symm i.castSucc).eq
    · let v0 : (Fin 2 × Fin 2) → ℝ := fun q ↦ v ⟨0, q⟩
      let v1 : (Fin 2 × Fin 2) → ℝ := fun q ↦ v ⟨1, q⟩
      have hmul0 : ∀ q : Fin 2 × Fin 2,
          (matG₁ (calibA (Fin 2)) ρ P *ᵥ v) ⟨0, q⟩ = d₀ q * v0 q + v1 q := fun q ↦ by
        have hm := matG₁_mulVec (calibA (Fin 2)) ρ P v 0 q
        have her : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by
          ext i; fin_cases i <;> simp
        rw [her, Finset.sum_singleton] at hm
        have hP0 : (P (0 : Fin 2).castSucc *ᵥ fun j' ↦ v ⟨0, j'⟩) q = d₀ q * v0 q := by
          simp [P, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, v0]
        have hA : (calibA (Fin 2) (0 : Fin 2).castSucc)ᵀ *ᵥ
            (calibA (Fin 2) (1 : Fin 2).castSucc *ᵥ fun j' ↦ v ⟨1, j'⟩) = -v1 := by
          rw [Matrix.mulVec_mulVec, calibA_transpose_mul_calibA]
          simp [Matrix.neg_mulVec, Matrix.one_mulVec, v1]
        rw [hm, hP0, hA]
        simp [ρ]
      have hmul1 : ∀ q : Fin 2 × Fin 2,
          (matG₁ (calibA (Fin 2)) ρ P *ᵥ v) ⟨1, q⟩ = v0 q + 2 * v1 q := fun q ↦ by
        have hm := matG₁_mulVec (calibA (Fin 2)) ρ P v 1 q
        have her : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by
          ext i; fin_cases i <;> simp
        rw [her, Finset.sum_singleton] at hm
        have hP1 : (P (1 : Fin 2).castSucc *ᵥ fun j' ↦ v ⟨1, j'⟩) q = 2 * v1 q := by
          simp [P, Matrix.smul_mulVec, Matrix.one_mulVec, v1]
        have hA : (calibA (Fin 2) (1 : Fin 2).castSucc)ᵀ *ᵥ
            (calibA (Fin 2) (0 : Fin 2).castSucc *ᵥ fun j' ↦ v ⟨0, j'⟩) = -v0 := by
          rw [Matrix.mulVec_mulVec, calibA_transpose_mul_calibA]
          simp [Matrix.neg_mulVec, Matrix.one_mulVec, v0]
        rw [hm, hP1, hA]
        simp [ρ]
        ring
      have hquad : star v ⬝ᵥ (matG₁ (calibA (Fin 2)) ρ P *ᵥ v) =
          ∑ q : Fin 2 × Fin 2,
            (d₀ q * (v0 q) ^ 2 + 2 * v0 q * v1 q + 2 * (v1 q) ^ 2) := by
        simp only [star_trivial, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [hmul0 q, hmul1 q]
        dsimp only [v0, v1]
        ring
      have hnn : ∀ q : Fin 2 × Fin 2,
          0 ≤ d₀ q * (v0 q) ^ 2 + 2 * v0 q * v1 q + 2 * (v1 q) ^ 2 := fun q ↦ by
        have hd2 : 2 ≤ d₀ q := by dsimp only [d₀]; split_ifs <;> norm_num
        nlinarith [sq_nonneg (v0 q), sq_nonneg (v0 q + v1 q), sq_nonneg (v1 q)]
      have hne : ∃ q : Fin 2 × Fin 2, v0 q ≠ 0 ∨ v1 q ≠ 0 := by
        by_contra h
        push Not at h
        exact hv (funext fun ⟨i, q⟩ ↦ by fin_cases i <;> [exact (h q).1; exact (h q).2])
      obtain ⟨q₀, hq₀⟩ := hne
      have hq_pos : 0 < d₀ q₀ * (v0 q₀) ^ 2 + 2 * v0 q₀ * v1 q₀ + 2 * (v1 q₀) ^ 2 := by
        have hd2 : 2 ≤ d₀ q₀ := by dsimp only [d₀]; split_ifs <;> norm_num
        have hpos_sq : 0 < (v0 q₀) ^ 2 + (v0 q₀ + v1 q₀) ^ 2 + (v1 q₀) ^ 2 := by
          rcases hq₀ with h0 | h1
          · positivity
          · positivity
        nlinarith [sq_nonneg (v0 q₀)]
      have hlt := Finset.single_le_sum (fun q _ ↦ hnn q) (Finset.mem_univ q₀)
      rw [hquad]
      linarith
  refine ⟨Fin 2, inferInstance, inferInstance, C, HL, HU, ρ, γ, P, 0, 0,
    ⟨0⟩, ?_, hHL_symm, hHU_symm, hLU, calibObj_convexOn C, fun i ↦ ?_,
    calibA_mulVec_injective, ?_, ?_, by norm_num, by norm_num, by norm_num,
    fun i ↦ ⟨hP_symm i, hP_pd i⟩, hG₁, ?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [C, Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : i = j <;> simp [h, eq_comm]
  · fin_cases i <;> simp [psdConeVec_nonempty, psdConeVec_isClosed, psdConeVec_convex,
      boxMatVec_nonempty hHL_symm hLU, boxMatVec_isClosed, boxMatVec_convex]
  · let HStar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 10 : ℝ)
    let uStar : UVar 2 (fun _ : Fin 3 ↦ Fin 2 × Fin 2) := fun _ ↦ matToVec HStar
    let s₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (10 : ℝ) else -10
    let yStar : (Fin 3 × (Fin 2 × Fin 2)) → ℝ := fun (k, q) ↦ match k with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => matToVec (HStar - C - s₀) q
      | ⟨2, _⟩ => matToVec (HStar - C - s₀) q
    have hHStar_psd : HStar.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v ↦ ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        ext i j; rfl
      · simp only [star_trivial, dotProduct, mulVec, HStar, Matrix.of_apply, Fin.sum_univ_two]
        nlinarith [sq_nonneg (v 0 + v 1)]
    have huStar_mem : uStar ∈ primalConstraintSet (calibX (Fin 2) HL HU) := by
      rw [mem_primalConstraintSet_iff]
      intro i
      fin_cases i
      · change matToVec HStar ∈ calibX (Fin 2) HL HU 0
        rw [calibX_zero, mem_psdConeVec_iff, LinearEquiv.symm_apply_apply]
        exact hHStar_psd
      · change matToVec HStar ∈ calibX (Fin 2) HL HU 1
        rw [calibX_one, mem_psdConeVec_iff, LinearEquiv.symm_apply_apply]
        exact hHStar_psd
      · change matToVec HStar ∈ calibX (Fin 2) HL HU 2
        rw [calibX_two, mem_boxMatVec_iff, LinearEquiv.symm_apply_apply]
        refine ⟨by ext i j; rfl, fun i j ↦ ?_⟩
        simp [HStar, HL, HU]
    have huStar_feas : ∑ i : Fin 3, calibA (Fin 2) i *ᵥ uStar i = 0 :=
      (calibA_sum_eq_zero_iff uStar).mpr ⟨rfl, rfl⟩
    refine ⟨(uStar, yStar), isVISol_of_lagrangeMultiplier huStar_mem huStar_feas fun u' hu' ↦ ?_⟩
    rw [mem_primalConstraintSet_iff] at hu'
    have hy_cross :
        yStar ⬝ᵥ (∑ i : Fin 3, calibA (Fin 2) i *ᵥ (u' i - uStar i)) =
          ∑ i : Fin 3, ((calibA (Fin 2) i)ᵀ *ᵥ yStar) ⬝ᵥ (u' i - uStar i) := by
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dotProduct_mulVec, ← mulVec_transpose]
    have hdiff : ∀ (i : Fin 3) (v : (Fin 2 × Fin 2) → ℝ),
        calibObj C i v - calibObj C i (matToVec HStar) =
          (1 / 2 : ℝ) * ((v - matToVec HStar) ⬝ᵥ (v - matToVec HStar)) +
            matToVec (HStar - C) ⬝ᵥ (v - matToVec HStar) := fun i v ↦ by
      simp only [calibObj_apply, dotProduct, Pi.sub_apply, matToVec_apply, map_sub,
        Fintype.sum_prod_type, Fin.sum_univ_two]
      ring
    have hAy0 : (calibA (Fin 2) 0)ᵀ *ᵥ yStar = matToVec (HStar - C - s₀) := by
      ext p
      rw [(calibA_transpose_mulVec_apply yStar p).1]
      simp [yStar]
    have hAy1 : (calibA (Fin 2) 1)ᵀ *ᵥ yStar = matToVec (HStar - C - s₀) := by
      ext p
      rw [(calibA_transpose_mulVec_apply yStar p).2.1]
      simp [yStar]
    let s₂ : Matrix (Fin 2) (Fin 2) ℝ := (3 : ℝ) • (HStar - C) - (2 : ℝ) • s₀
    have hAy2 : (calibA (Fin 2) 2)ᵀ *ᵥ yStar = matToVec (HStar - C - s₂) := by
      ext p
      rw [(calibA_transpose_mulVec_apply yStar p).2.2]
      simp only [yStar, s₂, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hpsd_lin : ∀ i : Fin 3, u' i ∈ psdConeVec (Fin 2) →
        0 ≤ matToVec s₀ ⬝ᵥ (u' i - matToVec HStar) := fun i hi ↦ by
      have hM : (matToVec.symm (u' i)).PosSemidef := mem_psdConeVec_iff.mp hi
      let w₀ : Fin 2 → ℝ := fun t ↦ if t = 0 then 1 else -1
      have hw₀ : 0 ≤ w₀ ⬝ᵥ (matToVec.symm (u' i) *ᵥ w₀) := by
        simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg w₀
      have hid : matToVec s₀ ⬝ᵥ (u' i - matToVec HStar) =
          (10 : ℝ) * (w₀ ⬝ᵥ (matToVec.symm (u' i) *ᵥ w₀)) := by
        simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.sub_apply,
          matToVec_apply, matToVec_symm_apply, s₀, HStar, w₀, Matrix.of_apply, ↓reduceIte,
          show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
        ring
      rw [hid]
      positivity
    have hbox_lin : 0 ≤ matToVec s₂ ⬝ᵥ (u' 2 - matToVec HStar) := by
      have hu'2 : u' 2 ∈ boxMatVec HL HU := by rw [← calibX_two HL HU]; exact hu' 2
      have hbd := (mem_boxMatVec_iff.mp hu'2).2
      have h00 : u' 2 (0, 0) ≤ 1 / 10 := by simpa [HU] using (hbd 0 0).2
      have h01 : u' 2 (0, 1) ≤ 1 / 10 := by simpa [HU] using (hbd 0 1).2
      have h10 : u' 2 (1, 0) ≤ 1 / 10 := by simpa [HU] using (hbd 1 0).2
      have h11 : u' 2 (1, 1) ≤ 1 / 10 := by simpa [HU] using (hbd 1 1).2
      have hid : matToVec s₂ ⬝ᵥ (u' 2 - matToVec HStar) =
          -(47 / 10 : ℝ) * (u' 2 (0, 0) - 1 / 10) -
            (5797 / 10 : ℝ) * (u' 2 (0, 1) - 1 / 10) -
            (5797 / 10 : ℝ) * (u' 2 (1, 0) - 1 / 10) -
            (47 / 10 : ℝ) * (u' 2 (1, 1) - 1 / 10) := by
        simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.sub_apply,
          matToVec_apply, s₂, HStar, C, s₀, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.of_apply, smul_eq_mul, ↓reduceIte,
          show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
        ring
      rw [hid]
      nlinarith
    have hquad_nn : ∀ v : (Fin 2 × Fin 2) → ℝ, 0 ≤ (1 / 2 : ℝ) * (v ⬝ᵥ v) := fun v ↦
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    have hl0 : 0 ≤ calibObj C 0 (u' 0) - calibObj C 0 (uStar 0) -
        ((calibA (Fin 2) 0)ᵀ *ᵥ yStar) ⬝ᵥ (u' 0 - uStar 0) := by
      dsimp only [uStar]
      rw [hdiff 0 (u' 0), hAy0]
      have hid : matToVec (HStar - C) ⬝ᵥ (u' 0 - matToVec HStar) -
          matToVec (HStar - C - s₀) ⬝ᵥ (u' 0 - matToVec HStar) =
          matToVec s₀ ⬝ᵥ (u' 0 - matToVec HStar) := by
        rw [← sub_dotProduct, ← map_sub, sub_sub_cancel]
      have h0mem : u' 0 ∈ psdConeVec (Fin 2) := by simpa [calibX_zero] using hu' 0
      linarith [hquad_nn (u' 0 - matToVec HStar), hpsd_lin 0 h0mem]
    have hl1 : 0 ≤ calibObj C 1 (u' 1) - calibObj C 1 (uStar 1) -
        ((calibA (Fin 2) 1)ᵀ *ᵥ yStar) ⬝ᵥ (u' 1 - uStar 1) := by
      dsimp only [uStar]
      rw [hdiff 1 (u' 1), hAy1]
      have hid : matToVec (HStar - C) ⬝ᵥ (u' 1 - matToVec HStar) -
          matToVec (HStar - C - s₀) ⬝ᵥ (u' 1 - matToVec HStar) =
          matToVec s₀ ⬝ᵥ (u' 1 - matToVec HStar) := by
        rw [← sub_dotProduct, ← map_sub, sub_sub_cancel]
      have h1mem : u' 1 ∈ psdConeVec (Fin 2) := by simpa [calibX_one] using hu' 1
      linarith [hquad_nn (u' 1 - matToVec HStar), hpsd_lin 1 h1mem]
    have hl2 : 0 ≤ calibObj C 2 (u' 2) - calibObj C 2 (uStar 2) -
        ((calibA (Fin 2) 2)ᵀ *ᵥ yStar) ⬝ᵥ (u' 2 - uStar 2) := by
      dsimp only [uStar]
      rw [hdiff 2 (u' 2), hAy2]
      have hid : matToVec (HStar - C) ⬝ᵥ (u' 2 - matToVec HStar) -
          matToVec (HStar - C - s₂) ⬝ᵥ (u' 2 - matToVec HStar) =
          matToVec s₂ ⬝ᵥ (u' 2 - matToVec HStar) := by
        rw [← sub_dotProduct, ← map_sub, sub_sub_cancel]
      linarith [hquad_nn (u' 2 - matToVec HStar), hbox_lin]
    rw [hy_cross, totalObj_def, totalObj_def, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three]
    linarith
  · intro i
    fin_cases i
    · change (0 : (Fin 2 × Fin 2) → ℝ) ∈ calibX (Fin 2) HL HU 0
      rw [calibX_zero, mem_psdConeVec_iff, map_zero]
      exact Matrix.PosSemidef.zero
    · change (0 : (Fin 2 × Fin 2) → ℝ) ∈ calibX (Fin 2) HL HU 1
      rw [calibX_one, mem_psdConeVec_iff, map_zero]
      exact Matrix.PosSemidef.zero
    · change (0 : (Fin 2 × Fin 2) → ℝ) ∈ calibX (Fin 2) HL HU 2
      rw [calibX_two, mem_boxMatVec_iff, map_zero]
      refine ⟨by ext _ _; rfl, fun i j ↦ ?_⟩
      simp [HL, HU]
  · exact (hP_pd 2).add_posSemidef
      ((Matrix.posSemidef_conjTranspose_mul_self (calibA (Fin 2) 2)).smul
        (div_pos (by norm_num) (by norm_num)).le)
  · exact (hP_pd 2).add_posSemidef
      ((Matrix.posSemidef_conjTranspose_mul_self (calibA (Fin 2) 2)).smul (by norm_num))
  · exact (hP_pd 0).add_posSemidef (Matrix.PosSemidef.one.smul (by norm_num))
  · dsimp only
    simp only [Pi.zero_apply, Matrix.mulVec_zero, smul_zero, neg_zero, sub_zero, add_zero,
      zero_add]
    let D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      P 0 + (1 + 2 * ρ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    let Dinv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      Matrix.diagonal fun q ↦ if q.1 = q.2 then (1 / 5 : ℝ) else 1 / 100
    have hD_inv : D⁻¹ = Dinv := by
      refine Matrix.inv_eq_right_inv ?_
      ext a b
      simp only [D, Dinv, P, d₀, ρ, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
      rw [Finset.sum_eq_single b (fun c _ hc ↦ by simp [hc]) (fun h ↦ absurd (Finset.mem_univ b) h)]
      by_cases hab : a = b
      · subst hab; by_cases ha : a.1 = a.2 <;> simp [ha] <;> norm_num
      · simp [hab]
    let Z₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (-1 : ℝ) else 2
    have hZ₁_eq : matToVec.symm (D⁻¹ *ᵥ matToVec C) = Z₁ := by
      rw [hD_inv]
      ext i j
      simp only [Dinv, Z₁, C, matToVec_symm_apply, Matrix.mulVec, dotProduct,
        Matrix.diagonal_apply, Matrix.of_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp <;> norm_num
    have hZ₁_symm : Z₁.IsSymm := by
      ext i j
      simp only [Z₁, Matrix.transpose_apply, Matrix.of_apply]
      by_cases h : i = j <;> simp [h, eq_comm]
    let HF : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    have hHF_mem : HF ∈ psdConeMat (Fin 2) := by
      rw [mem_psdConeMat_iff]
      refine ⟨by ext i j; rfl, Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v ↦ ?_⟩⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        ext i j; rfl
      · simp only [star_trivial, dotProduct, mulVec, HF, Matrix.of_apply, Fin.sum_univ_two]
        nlinarith [sq_nonneg (v 0 + v 1)]
    have hHF_min : IsMinOn (fun M ↦ (1 / 2 : ℝ) * frobNormSq (M - Z₁)) (psdConeMat (Fin 2)) HF := by
      intro M hM
      change (1 / 2 : ℝ) * frobNormSq (HF - Z₁) ≤ (1 / 2 : ℝ) * frobNormSq (M - Z₁)
      have hM_psd := (mem_psdConeMat_iff.mp hM).2
      let u : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
      have hMu : 0 ≤ u ⬝ᵥ (M *ᵥ u) := by
        simpa only [star_trivial] using hM_psd.dotProduct_mulVec_nonneg u
      have hid : frobNormSq (M - Z₁) - frobNormSq (HF - Z₁) =
          frobNormSq (M - HF) + 3 * (u ⬝ᵥ (M *ᵥ u)) := by
        simp only [frobNormSq_def, dotProduct, mulVec, Matrix.sub_apply, Fin.sum_univ_two,
          HF, Z₁, u, Matrix.of_apply]
        norm_num
        ring
      have hfn : 0 ≤ frobNormSq (M - HF) := frobNormSq_nonneg _
      linarith
    have hproj_eq : psdProj Z₁ = HF := (psdProj_unique_minimizer Z₁ hHF_mem hHF_min).symm
    refine ⟨by rw [hZ₁_eq]; exact hZ₁_symm, ?_⟩
    change ¬ IsMinOn (subprobObjPar (calibObj C) (calibA (Fin 2)) 0 ρ P 0 0 0)
        (psdConeVec (Fin 2)) (matToVec (psdProj (matToVec.symm (D⁻¹ *ᵥ matToVec C))))
    rw [hZ₁_eq, hproj_eq]
    intro hmin
    let H' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (2 : ℝ)
    have hH'_mem : matToVec H' ∈ psdConeVec (Fin 2) := by
      rw [mem_psdConeVec_iff, LinearEquiv.symm_apply_apply, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v ↦ ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        ext i j; rfl
      · simp only [star_trivial, dotProduct, mulVec, H', Matrix.of_apply, Fin.sum_univ_two]
        nlinarith [sq_nonneg (v 0 + v 1)]
    have hle := hmin hH'_mem
    change subprobObjPar (calibObj C) (calibA (Fin 2)) 0 ρ P 0 0 0 (matToVec HF) ≤
      subprobObjPar (calibObj C) (calibA (Fin 2)) 0 ρ P 0 0 0 (matToVec H') at hle
    have heval : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
        subprobObjPar (calibObj C) (calibA (Fin 2)) 0 ρ P 0 0 0 (matToVec M) =
          (1 / 2 : ℝ) *
              ((-5 - M 0 0) ^ 2 + (200 - M 0 1) ^ 2 + (200 - M 1 0) ^ 2 + (-5 - M 1 1) ^ 2) +
            ((M 0 0) ^ 2 + (M 0 1) ^ 2 + (M 1 0) ^ 2 + (M 1 1) ^ 2) +
            (1 / 2 : ℝ) *
              (2 * (M 0 0) ^ 2 + 97 * (M 0 1) ^ 2 + 97 * (M 1 0) ^ 2 + 2 * (M 1 1) ^ 2) := by
      intro M
      have hAA : (calibA (Fin 2) 0 *ᵥ matToVec M) ⬝ᵥ (calibA (Fin 2) 0 *ᵥ matToVec M) =
          2 * (matToVec M ⬝ᵥ matToVec M) := by
        rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, calibA_transpose_mul_calibA]
        simp [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
      have hP0_mul : ∀ v : (Fin 2 × Fin 2) → ℝ, v ⬝ᵥ (P 0 *ᵥ v) =
          2 * (v (0, 0)) ^ 2 + 97 * (v (0, 1)) ^ 2 + 97 * (v (1, 0)) ^ 2 + 2 * (v (1, 1)) ^ 2 :=
        fun v ↦ by
          simp [P, d₀, dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
            Fintype.sum_prod_type, Fin.sum_univ_two]
          ring
      rw [subprobObjPar_def]
      simp only [Fin.castSucc_zero, Pi.zero_apply, Matrix.mulVec_zero, Finset.sum_const_zero,
        smul_zero, sub_zero, add_zero, hAA, quadForm_def, hP0_mul, calibObj_apply, ρ]
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.sub_apply,
        matToVec_apply, C, Matrix.of_apply, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
      ring
    rw [heval HF, heval H'] at hle
    simp only [HF, H', Matrix.of_apply] at hle
    norm_num at hle

end

end Papers.arxiv_2204_08273
