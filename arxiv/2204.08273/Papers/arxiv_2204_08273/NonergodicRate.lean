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

public import Papers.arxiv_2204_08273.GlobalConvergence

import Mathlib.Algebra.Order.Star.Real

/-!
# Linearized Generalized ADMM (Multi-Block): Nonergodic O(1/t) Convergence Rate

Proves the nonergodic `O(1 / t)` convergence rate of Algorithm 1 (`L-GADMM`) in Section 4.2 of
He–Zhang–Li (`arXiv:2204.08273v1`), establishing residual monotonicity with respect to `matH` and
the `1 / t` decay bound on `‖w^t - w^{t+1}‖_H^2`.

## Main declarations

* `lemma_4_1_ineq`, `lemma_4_1`, `lemma_4_1_of_posDef`: variational bound in `matH` and
  optimality certificate when `‖w^k - w^{k+1}‖_H^2 = 0`.
* `lemma_4_2`, `lemma_4_3`: cross-term and `matMᵀ * matH * matM` estimates along successive
  iterates.
* `theorem_4_4`: monotonic decrease of `‖w^k - w^{k+1}‖_H^2`.
* `lemma_4_4`, `lemma_4_4_of_one_le`: last-block proximal optimality bound on
  `(x_m^{k+1} - x_m^{k+2})ᵀ A_mᵀ (y^{k+1} - y^{k+2})`.
* `sigmaGamma`, `lemma_4_5`, `quadForm_matH_wSeq_sub_succ`, `theorem_4_5`: lower bound on the
  `matN`-norm and the nonergodic `O(1 / t)` convergence rate of Algorithm 1.

## Source correspondence

`LGADMM-template.tex`:
- Section 4.2, Lemma 4.1, eq. (36): `lemma_4_1_ineq`, `lemma_4_1`.
- Section 4.2, Lemma 4.2, eqs. (37)–(39): `lemma_4_2`.
- Section 4.2, Lemma 4.3, eqs. (40)–(41): `lemma_4_3`.
- Section 4.2, Theorem 4.4, eqs. (42)–(44): `theorem_4_4`.
- Section 4.2, Lemma 4.4, eqs. (45)–(49): `lemma_4_4`, `lemma_4_4_of_one_le`.
- Section 4.2, Lemma 4.5, eqs. (50)–(52): `sigmaGamma`, `lemma_4_5`.
- Section 4.2, Theorem 4.5, eqs. (53)–(58): `quadForm_matH_wSeq_sub_succ`, `theorem_4_5`.

## Formalization Notes

In `LGADMM-template.tex` (Section 4.2, Theorem 4.5, eqs. (53) and (58)), the final term of the
`O(1 / t)` bound is printed as `‖x_m^0 - x_m^1‖_{\mathcal{H}}^2`, which does not match the
dimension of `\mathcal{H}`; the telescoping sum in eq. (57) yields `‖x_m^0 - x_m^1‖_{P_m}^2`,
formalized in `theorem_4_5`. Additionally, `lemma_4_1` uses the exact `matH ≻ 0` condition
`P_m + ρ (2 - γ) A_mᵀ A_m ≻ 0`, `theorem_4_4` and `lemma_4_4` require `P_m ⪰ 0` (`matN ⪰ 0`),
and `theorem_4_5` requires `P_m ≻ 0` (see `Errata.lean`).
-/

noncomputable section

open Matrix Set

namespace Papers.arxiv_2204_08273

section Helpers

private lemma isSymm_diag_of_matG₁_posSemidef {r : ℕ} {J : Fin (r + 1) → Type*} {L : Type*}
    [∀ i, Finite (J i)] [Fintype L]
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {ρ : ℝ}
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ}
    (hG₁ : (matG₁ A ρ P).PosSemidef) (i : Fin r) :
    (P i.castSucc).IsSymm := by
  classical
  let _ : ∀ k, Fintype (J k) := fun k ↦ Fintype.ofFinite (J k)
  ext j j'
  let ej : J i.castSucc → ℝ := fun k ↦ if k = j then 1 else 0
  let ej' : J i.castSucc → ℝ := fun k ↦ if k = j' then 1 else 0
  let u : RIdx r J → ℝ := fun ⟨i', k⟩ ↦ if h : i' = i then ej (h ▸ k) else 0
  let v : RIdx r J → ℝ := fun ⟨i', k⟩ ↦ if h : i' = i then ej' (h ▸ k) else 0
  have hmul : ∀ (w : J i.castSucc → ℝ) (j₀ : J i.castSucc),
      (matG₁ A ρ P *ᵥ (fun ⟨i', k⟩ ↦ if h : i' = i then w (h ▸ k) else 0)) ⟨i, j₀⟩ =
        (P i.castSucc *ᵥ w) j₀ := by
    intro w j₀
    rw [matG₁_mulVec]
    have hoff : (∑ i' ∈ Finset.univ.erase i,
        ρ * ((A i.castSucc)ᵀ *ᵥ (A i'.castSucc *ᵥ
          (fun k ↦ if h : i' = i then w (h ▸ k) else 0))) j₀) = 0 :=
      Finset.sum_eq_zero fun i' hi' ↦ by
        have hne : i' ≠ i := Finset.ne_of_mem_erase hi'
        have hz : (fun k ↦ if h : i' = i then w (h ▸ k) else 0) = 0 := funext fun k ↦ by
          simp [hne]
        simp [hz]
    rw [hoff, sub_zero]
    simp
  have hdot : ∀ (w₁ w₂ : J i.castSucc → ℝ),
      (fun ⟨i', k⟩ ↦ if h : i' = i then w₁ (h ▸ k) else 0) ⬝ᵥ
          (matG₁ A ρ P *ᵥ (fun ⟨i', k⟩ ↦ if h : i' = i then w₂ (h ▸ k) else 0)) =
        w₁ ⬝ᵥ (P i.castSucc *ᵥ w₂) := by
    intro w₁ w₂
    rw [dotProduct, Fintype.sum_sigma]
    rw [Finset.sum_eq_single i (fun i' _ hi' ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hi'])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [hmul w₂ k]
  have hsym : u ⬝ᵥ (matG₁ A ρ P *ᵥ v) = v ⬝ᵥ (matG₁ A ρ P *ᵥ u) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hG₁.isHermitian.isSymm.eq, dotProduct_comm]
  have huv := hdot ej ej'
  have hvu := hdot ej' ej
  have hl : ej ⬝ᵥ (P i.castSucc *ᵥ ej') = P i.castSucc j j' := by
    simp [ej, ej', dotProduct, mulVec]
  have hr : ej' ⬝ᵥ (P i.castSucc *ᵥ ej) = P i.castSucc j' j := by
    simp [ej, ej', dotProduct, mulVec]
  have heq : P i.castSucc j j' = P i.castSucc j' j := by
    rw [← hl, ← hr, ← huv, ← hvu]
    exact hsym
  exact heq.symm

private lemma isSymm_all_of_posSemidef {r : ℕ} {J : Fin (r + 1) → Type*} {L : Type*}
    [∀ i, Finite (J i)] [Fintype L]
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {ρ : ℝ}
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ}
    (hG₁ : (matG₁ A ρ P).PosSemidef) (hPm : (P (Fin.last r)).PosSemidef) :
    ∀ i, (P i).IsSymm := fun i ↦
  Fin.lastCases hPm.isHermitian.isSymm (isSymm_diag_of_matG₁_posSemidef hG₁) i

private lemma quadForm_matN_fromBlocks {r : ℕ} {J : Fin (r + 1) → Type*} {L : Type*}
    [∀ i, Fintype (J i)] [Fintype L]
    (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (ρ γ : ℝ)
    (P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ)
    (v₁ : RIdx r J → ℝ) (v₂₁ : J (Fin.last r) → ℝ) (v₂₂ : L → ℝ) :
    quadForm (matN A ρ γ P) (Sum.elim v₁ (Sum.elim v₂₁ v₂₂)) =
      quadForm (matG₁ A ρ P) v₁ + quadForm (P (Fin.last r)) v₂₁ +
        ((2 - γ) / ρ) * (v₂₂ ⬝ᵥ v₂₂) := by
  classical
  rw [quadForm_def, matN_def, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr]
  rw [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, Function.comp_def, Sum.elim_inl, Sum.elim_inr, ← quadForm_def]
  ring

end Helpers

public section

section NonergodicRate

variable {r : ℕ} {J : Fin (r + 1) → Type*} {L : Type*}

/-- Variational inequality along iterates expressed via `matH`. -/
theorem lemma_4_1_ineq [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ} (hϑ : ∀ i, ConvexOn ℝ Set.univ (ϑ i))
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)} (hX_conv : ∀ i, Convex ℝ (X i))
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ}
    {ρ γ : ℝ} (hρ : 0 < ρ) (hγ0 : 0 < γ)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ} (hP : ∀ i, (P i).IsSymm)
    {x : ℕ → UVar r J} {y : ℕ → (L → ℝ)}
    (ht : IsLGADMMTraj ϑ X A b ρ γ P x y) :
    ∀ k : ℕ, ∀ w ∈ viConstraintSet X,
      toBlockVec (w - wBar A b ρ x y k) ⬝ᵥ
          (matH A ρ γ P *ᵥ toBlockVec (wSeq x y k - wSeq x y (k + 1))) ≤
        totalObj ϑ w.1 - totalObj ϑ (wBar A b ρ x y k).1 +
          wPairing (w - wBar A b ρ x y k) (viMap A b (wBar A b ρ x y k)) := by
  intro k w hw
  have h31 := lemma_3_1 hϑ hX_conv hρ hP ht k w hw
  have hQM : matQ A ρ γ P = matH A ρ γ P * matM (A (Fin.last r)) ρ γ :=
    matQ_eq_matH_mul_matM A hρ.ne' hγ0.ne' P
  have hM := wSeq_sub_succ_eq_matM_mul ht k
  rwa [hQM, ← Matrix.mulVec_mulVec, ← hM] at h31

/-- Fixed-point optimality certificate: if `‖w^k - w^{k+1}‖_H^2 = 0` under positive definiteness
of `matH` (meaning `matG₁ ≻ 0` and `P_m + ρ (2 - γ) A_mᵀ A_m ≻ 0`), then `wBar k` is a
variational inequality solution. -/
theorem lemma_4_1 [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ} (hϑ : ∀ i, ConvexOn ℝ Set.univ (ϑ i))
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)} (hX_conv : ∀ i, Convex ℝ (X i))
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ}
    {ρ γ : ℝ} (hρ : 0 < ρ) (hγ0 : 0 < γ)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ}
    (hG₁ : (matG₁ A ρ P).PosDef) (hPm_symm : (P (Fin.last r)).IsSymm)
    (hPm_sub : (P (Fin.last r) + (ρ * (2 - γ)) • ((A (Fin.last r))ᵀ * A (Fin.last r))).PosDef)
    {x : ℕ → UVar r J} {y : ℕ → (L → ℝ)}
    (ht : IsLGADMMTraj ϑ X A b ρ γ P x y) {k : ℕ}
    (hzero : quadForm (matH A ρ γ P) (toBlockVec (wSeq x y k - wSeq x y (k + 1))) = 0) :
    IsVISol ϑ X A b (wBar A b ρ x y k) := by
  have hP : ∀ i, (P i).IsSymm := fun i ↦
    Fin.lastCases hPm_symm (fun j ↦ (posDef_diag_of_matG₁_posDef hG₁ j).isHermitian.isSymm) i
  have hH_pos : (matH A ρ γ P).PosDef :=
    (matH_posDef_iff A hρ hγ0 hP).mpr ⟨hG₁, hPm_sub⟩
  have hv0 : toBlockVec (wSeq x y k - wSeq x y (k + 1)) = 0 :=
    (quadForm_eq_zero_iff_of_posDef hH_pos _).mp hzero
  rw [isVISol_iff]
  refine ⟨mem_viConstraintSet_iff.mp (ht.wBar_mem_viConstraintSet k), fun w hw ↦ ?_⟩
  have h36 := lemma_4_1_ineq hϑ hX_conv hρ hγ0 hP ht k w (mem_viConstraintSet_iff.mpr hw)
  rw [hv0, Matrix.mulVec_zero, dotProduct_zero] at h36
  exact h36

/-- Variational-inequality optimality certificate for `wBar k` when `‖w^k - w^{k+1}‖_H^2 = 0`,
`matG₁ ≻ 0`, `P_m ≻ 0`, `ρ > 0`, and `0 < γ < 2`. -/
theorem lemma_4_1_of_posDef [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ} (hϑ : ∀ i, ConvexOn ℝ Set.univ (ϑ i))
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)} (hX_conv : ∀ i, Convex ℝ (X i))
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ}
    {ρ γ : ℝ} (hρ : 0 < ρ) (hγ0 : 0 < γ) (hγ2 : γ < 2)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ}
    (hG₁ : (matG₁ A ρ P).PosDef) (hPm : (P (Fin.last r)).PosDef)
    {x : ℕ → UVar r J} {y : ℕ → (L → ℝ)}
    (ht : IsLGADMMTraj ϑ X A b ρ γ P x y) {k : ℕ}
    (hzero : quadForm (matH A ρ γ P) (toBlockVec (wSeq x y k - wSeq x y (k + 1))) = 0) :
    IsVISol ϑ X A b (wBar A b ρ x y k) :=
  lemma_4_1 hϑ hX_conv hρ hγ0 hG₁ hPm.isHermitian.isSymm
    (hPm.add_posSemidef ((Matrix.posSemidef_conjTranspose_mul_self (A (Fin.last r))).smul
      (mul_pos hρ (sub_pos.mpr hγ2)).le))
    ht hzero

/-- Cross-product lower bound between `wBar^k - wBar^{k+1}` and
`(w^k - w^{k+1}) - (wBar^k - wBar^{k+1})`. -/
theorem lemma_4_2 [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ} (hϑ : ∀ i, ConvexOn ℝ Set.univ (ϑ i))
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)} (hX_conv : ∀ i, Convex ℝ (X i))
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ}
    {ρ γ : ℝ} (hρ : 0 < ρ)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ} (hP : ∀ i, (P i).IsSymm)
    {x : ℕ → UVar r J} {y : ℕ → (L → ℝ)}
    (ht : IsLGADMMTraj ϑ X A b ρ γ P x y) :
    ∀ k : ℕ,
      0 ≤ toBlockVec (wBar A b ρ x y k - wBar A b ρ x y (k + 1)) ⬝ᵥ
        (matQ A ρ γ P *ᵥ
          toBlockVec ((wSeq x y k - wSeq x y (k + 1)) -
            (wBar A b ρ x y k - wBar A b ρ x y (k + 1)))) := by
  intro k
  have hk := lemma_3_1 hϑ hX_conv hρ hP ht k (wBar A b ρ x y (k + 1))
    (ht.wBar_mem_viConstraintSet (k + 1))
  have hk1 := lemma_3_1 hϑ hX_conv hρ hP ht (k + 1) (wBar A b ρ x y k)
    (ht.wBar_mem_viConstraintSet k)
  have hpair :
      wPairing (wBar A b ρ x y (k + 1) - wBar A b ρ x y k) (viMap A b (wBar A b ρ x y k)) +
        wPairing (wBar A b ρ x y k - wBar A b ρ x y (k + 1))
          (viMap A b (wBar A b ρ x y (k + 1))) = 0 := by
    have hz := wPairing_sub_viMap_eq_zero A b (wBar A b ρ x y k) (wBar A b ρ x y (k + 1))
    have hneg : wBar A b ρ x y (k + 1) - wBar A b ρ x y k =
        (-1 : ℝ) • (wBar A b ρ x y k - wBar A b ρ x y (k + 1)) := by
      rw [neg_one_smul, neg_sub]
    rw [hneg, wPairing_smul_left]
    rw [wPairing_comm (wBar A b ρ x y k - wBar A b ρ x y (k + 1)), wPairing_sub_left,
      wPairing_comm (viMap A b (wBar A b ρ x y k)),
      wPairing_comm (viMap A b (wBar A b ρ x y (k + 1)))] at hz
    linarith
  have hsum :
      toBlockVec (wBar A b ρ x y (k + 1) - wBar A b ρ x y k) ⬝ᵥ
          (matQ A ρ γ P *ᵥ toBlockVec (wSeq x y k - wBar A b ρ x y k)) +
        toBlockVec (wBar A b ρ x y k - wBar A b ρ x y (k + 1)) ⬝ᵥ
          (matQ A ρ γ P *ᵥ toBlockVec (wSeq x y (k + 1) - wBar A b ρ x y (k + 1))) ≤ 0 := by
    linarith
  have hneg_vec : toBlockVec (wBar A b ρ x y (k + 1) - wBar A b ρ x y k) =
      -toBlockVec (wBar A b ρ x y k - wBar A b ρ x y (k + 1)) := by
    rw [← map_neg, neg_sub]
  have hdiff_vec :
      toBlockVec ((wSeq x y k - wSeq x y (k + 1)) -
          (wBar A b ρ x y k - wBar A b ρ x y (k + 1))) =
        toBlockVec (wSeq x y k - wBar A b ρ x y k) -
          toBlockVec (wSeq x y (k + 1) - wBar A b ρ x y (k + 1)) := by
    rw [← map_sub]
    congr 1
    abel
  rw [hneg_vec, neg_dotProduct] at hsum
  rw [hdiff_vec, Matrix.mulVec_sub, dotProduct_sub]
  linarith

/-- Lower bound on `(d_k)ᵀ (Mᵀ H M) (d_k - d_{k+1})` in terms of
`(1 / 2) ‖d_k - d_{k+1}‖_{Qᵀ + Q}^2`, where `d_k = w^k - wBar^k`. -/
theorem lemma_4_3 [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ} (hϑ : ∀ i, ConvexOn ℝ Set.univ (ϑ i))
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)} (hX_conv : ∀ i, Convex ℝ (X i))
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ}
    {ρ γ : ℝ} (hρ : 0 < ρ) (hγ0 : 0 < γ)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ} (hP : ∀ i, (P i).IsSymm)
    {x : ℕ → UVar r J} {y : ℕ → (L → ℝ)}
    (ht : IsLGADMMTraj ϑ X A b ρ γ P x y) (k : ℕ) :
    (1 / 2 : ℝ) *
        quadForm ((matQ A ρ γ P)ᵀ + matQ A ρ γ P)
          (toBlockVec (wSeq x y k - wBar A b ρ x y k) -
            toBlockVec (wSeq x y (k + 1) - wBar A b ρ x y (k + 1))) ≤
      toBlockVec (wSeq x y k - wBar A b ρ x y k) ⬝ᵥ
        (((matM (A (Fin.last r)) ρ γ)ᵀ * matH A ρ γ P * matM (A (Fin.last r)) ρ γ) *ᵥ
          (toBlockVec (wSeq x y k - wBar A b ρ x y k) -
            toBlockVec (wSeq x y (k + 1) - wBar A b ρ x y (k + 1)))) := by
  let Q := matQ A ρ γ P
  let M := matM (A (Fin.last r)) ρ γ
  let H := matH A ρ γ P
  let dk := toBlockVec (wSeq x y k - wBar A b ρ x y k)
  let Δd := dk - toBlockVec (wSeq x y (k + 1) - wBar A b ρ x y (k + 1))
  let wbDiff := toBlockVec (wBar A b ρ x y k - wBar A b ρ x y (k + 1))
  let wsDiff := toBlockVec (wSeq x y k - wSeq x y (k + 1))
  have hΔd_eq : Δd = wsDiff - wbDiff := by
    dsimp only [Δd, dk, wsDiff, wbDiff]
    simp only [← map_sub]
    congr 1
    abel
  have h42 := lemma_4_2 hϑ hX_conv hρ hP ht k
  have h42_vec :
      toBlockVec ((wSeq x y k - wSeq x y (k + 1)) -
        (wBar A b ρ x y k - wBar A b ρ x y (k + 1))) = Δd := by
    dsimp only [Δd, dk]
    rw [← map_sub]
    congr 1
    abel
  have h42' : 0 ≤ wbDiff ⬝ᵥ (Q *ᵥ Δd) := by
    dsimp only [wbDiff, Q]
    rwa [← h42_vec]
  have hQsym : Δd ⬝ᵥ (Q *ᵥ Δd) = (1 / 2 : ℝ) * quadForm (Qᵀ + Q) Δd := by
    have hQt : Δd ⬝ᵥ (Qᵀ *ᵥ Δd) = Δd ⬝ᵥ (Q *ᵥ Δd) := by
      rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
    rw [quadForm_def, Matrix.add_mulVec, dotProduct_add, hQt]
    ring
  have hws : wsDiff ⬝ᵥ (Q *ᵥ Δd) = dk ⬝ᵥ ((Mᵀ * H * M) *ᵥ Δd) := by
    have hM := wSeq_sub_succ_eq_matM_mul ht k
    have hQM : Q = H * M := matQ_eq_matH_mul_matM A hρ.ne' hγ0.ne' P
    change wsDiff ⬝ᵥ (Q *ᵥ Δd) = dk ⬝ᵥ ((Mᵀ * H * M) *ᵥ Δd)
    rw [show wsDiff = M *ᵥ dk from hM, hQM]
    conv_rhs => rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
      dotProduct_comm]
  have hadd : Δd ⬝ᵥ (Q *ᵥ Δd) ≤ wsDiff ⬝ᵥ (Q *ᵥ Δd) := by
    have hlin : wbDiff ⬝ᵥ (Q *ᵥ Δd) + Δd ⬝ᵥ (Q *ᵥ Δd) = wsDiff ⬝ᵥ (Q *ᵥ Δd) := by
      rw [← add_dotProduct, hΔd_eq]
      congr 1
      abel
    linarith
  rw [← hQsym, ← hws]
  exact hadd

/-- Monotonic decrease of `quadForm (matH A ρ γ P) (toBlockVec (wSeq x y k - wSeq x y (k + 1)))`
along an L-GADMM trajectory. -/
theorem theorem_4_4 [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ} (hϑ : ∀ i, ConvexOn ℝ Set.univ (ϑ i))
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)} (hX_conv : ∀ i, Convex ℝ (X i))
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ}
    {ρ γ : ℝ} (hρ : 0 < ρ) (hγ0 : 0 < γ) (hγ2 : γ < 2)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ}
    (hG₁ : (matG₁ A ρ P).PosSemidef) (hPm : (P (Fin.last r)).PosSemidef)
    {x : ℕ → UVar r J} {y : ℕ → (L → ℝ)}
    (ht : IsLGADMMTraj ϑ X A b ρ γ P x y) :
    ∀ k : ℕ,
      quadForm (matH A ρ γ P) (toBlockVec (wSeq x y (k + 1) - wSeq x y (k + 2))) ≤
        quadForm (matH A ρ γ P) (toBlockVec (wSeq x y k - wSeq x y (k + 1))) := by
  intro k
  have hP : ∀ i, (P i).IsSymm := isSymm_all_of_posSemidef hG₁ hPm
  let H := matH A ρ γ P
  let Q := matQ A ρ γ P
  let M := matM (A (Fin.last r)) ρ γ
  let N := matN A ρ γ P
  let dk := toBlockVec (wSeq x y k - wBar A b ρ x y k)
  let dk1 := toBlockVec (wSeq x y (k + 1) - wBar A b ρ x y (k + 1))
  let Δd := dk - dk1
  let c := M *ᵥ dk
  let d := M *ᵥ dk1
  have hc : toBlockVec (wSeq x y k - wSeq x y (k + 1)) = c := wSeq_sub_succ_eq_matM_mul ht k
  have hd : toBlockVec (wSeq x y (k + 1) - wSeq x y (k + 2)) = d :=
    wSeq_sub_succ_eq_matM_mul ht (k + 1)
  have hH_symm : H.IsSymm := matH_isSymm A ρ γ hP
  have hdiff := quadForm_diff_sq_identity hH_symm c d
  have hcd : c - d = M *ᵥ Δd := by dsimp only [c, d, Δd]; rw [Matrix.mulVec_sub]
  have hdot : c ⬝ᵥ (H *ᵥ (c - d)) = dk ⬝ᵥ ((Mᵀ * H * M) *ᵥ Δd) := by
    rw [hcd]
    dsimp only [c]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
      ← Matrix.mulVec_mulVec, dotProduct_comm]
  have hq : quadForm H (c - d) = quadForm (Mᵀ * H * M) Δd := by
    rw [hcd, quadForm_def, quadForm_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_transpose_mulVec, ← Matrix.mulVec_mulVec, dotProduct_comm]
  have h43 := lemma_4_3 hϑ hX_conv hρ hγ0 hP ht k
  have hN_eq : Qᵀ + Q - Mᵀ * H * M = N := matQ_transpose_add_matQ_sub A hρ.ne' hγ0.ne' hP
  have hN_quad : quadForm (Qᵀ + Q) Δd - quadForm (Mᵀ * H * M) Δd = quadForm N Δd := by
    rw [← hN_eq, quadForm_def, quadForm_def, quadForm_def, Matrix.sub_mulVec, dotProduct_sub]
  have hN_nonneg : 0 ≤ quadForm N Δd :=
    quadForm_nonneg_of_posSemidef (matN_posSemidef A hρ hγ2 hG₁ hPm) Δd
  rw [hc, hd]
  change quadForm H d ≤ quadForm H c
  linarith [hdiff, hdot, hq, h43, hN_quad, hN_nonneg]

/-- Last-block proximal monotonicity estimate between successive steps `k` and `k + 1`. -/
theorem lemma_4_4 [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ} (hϑ : ∀ i, ConvexOn ℝ Set.univ (ϑ i))
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)} (hX_conv : ∀ i, Convex ℝ (X i))
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ}
    {ρ γ : ℝ} (hρ : 0 < ρ)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ} (hPm : (P (Fin.last r)).PosSemidef)
    {x : ℕ → UVar r J} {y : ℕ → (L → ℝ)}
    (ht : IsLGADMMTraj ϑ X A b ρ γ P x y) :
    ∀ k : ℕ,
      (1 / 2 : ℝ) * quadForm (P (Fin.last r)) (x (k + 1) (Fin.last r) - x (k + 2) (Fin.last r)) -
          (1 / 2 : ℝ) * quadForm (P (Fin.last r)) (x k (Fin.last r) - x (k + 1) (Fin.last r)) ≤
        (x (k + 1) (Fin.last r) - x (k + 2) (Fin.last r)) ⬝ᵥ
          ((A (Fin.last r))ᵀ *ᵥ (y (k + 1) - y (k + 2))) := by
  let Am := A (Fin.last r)
  let Pm := P (Fin.last r)
  have hPm_symm : Pm.IsSymm := hPm.isHermitian.isSymm
  have hstep : ∀ m : ℕ, ∀ z ∈ X (Fin.last r),
      0 ≤ ϑ (Fin.last r) z - ϑ (Fin.last r) (x (m + 1) (Fin.last r)) +
        (z - x (m + 1) (Fin.last r)) ⬝ᵥ
          (-(Amᵀ *ᵥ y (m + 1)) + Pm *ᵥ (x (m + 1) (Fin.last r) - x m (Fin.last r))) := by
    intro m z hz
    have hm := isLGADMMTraj_iff.mp ht m
    let rm : L → ℝ :=
      γ • (∑ j : Fin r, A j.castSucc *ᵥ x (m + 1) j.castSucc) +
        (1 - γ) • (b - Am *ᵥ x m (Fin.last r)) - b - ρ⁻¹ • y m
    have hmin : IsMinOn (fun w ↦ ϑ (Fin.last r) w +
        (ρ / 2) * ((Am *ᵥ w + rm) ⬝ᵥ (Am *ᵥ w + rm)) +
        (1 / 2 : ℝ) * quadForm Pm (w - x m (Fin.last r)))
        (X (Fin.last r)) (x (m + 1) (Fin.last r)) := by
      intro w hw
      have h0 := hm.2.2.1 hw
      change subprobObjLast ϑ A b ρ γ P (x m (Fin.last r)) (fun j ↦ x (m + 1) j.castSucc)
          (y m) (x (m + 1) (Fin.last r)) ≤
        subprobObjLast ϑ A b ρ γ P (x m (Fin.last r)) (fun j ↦ x (m + 1) j.castSucc)
          (y m) w at h0
      simp only [subprobObjLast_def] at h0
      have htail_eq : ∀ u : J (Fin.last r) → ℝ,
          γ • (∑ j : Fin r, A j.castSucc *ᵥ x (m + 1) j.castSucc) +
            (1 - γ) • (b - Am *ᵥ x m (Fin.last r)) + Am *ᵥ u - b - ρ⁻¹ • y m =
          Am *ᵥ u + rm := fun u ↦ by dsimp only [Am, rm]; abel
      rwa [htail_eq (x (m + 1) (Fin.last r)), htail_eq w] at h0
    have hfo := isMinOn_convex_add_quad (hϑ (Fin.last r)) (hX_conv (Fin.last r))
      Am rm ρ hPm_symm (x m (Fin.last r)) (x (m + 1) (Fin.last r))
      (ht.mem_X_succ m (Fin.last r)) hmin z hz
    have hdual : ρ • (Am *ᵥ x (m + 1) (Fin.last r) + rm) = -y (m + 1) := by
      ext l
      rw [hm.2.2.2]
      simp only [rm, Am, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      have hinv : ρ * (ρ⁻¹ * y m l) = y m l := by
        rw [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
      linarith
    have hgrad : ρ • (Amᵀ *ᵥ (Am *ᵥ x (m + 1) (Fin.last r) + rm)) +
        Pm *ᵥ (x (m + 1) (Fin.last r) - x m (Fin.last r)) =
        -(Amᵀ *ᵥ y (m + 1)) + Pm *ᵥ (x (m + 1) (Fin.last r) - x m (Fin.last r)) := by
      rw [← Matrix.mulVec_smul, hdual, Matrix.mulVec_neg]
    rwa [hgrad] at hfo
  intro k
  have h1 := hstep k (x (k + 2) (Fin.last r)) (ht.mem_X_succ (k + 1) (Fin.last r))
  have h2 := hstep (k + 1) (x (k + 1) (Fin.last r)) (ht.mem_X_succ k (Fin.last r))
  let u : J (Fin.last r) → ℝ := x (k + 1) (Fin.last r) - x (k + 2) (Fin.last r)
  let v : J (Fin.last r) → ℝ := x k (Fin.last r) - x (k + 1) (Fin.last r)
  have hu1 : x (k + 2) (Fin.last r) - x (k + 1) (Fin.last r) = -u := by dsimp only [u]; abel
  have hv1 : x (k + 1) (Fin.last r) - x k (Fin.last r) = -v := by dsimp only [v]; abel
  have hu2 : x (k + 1 + 1) (Fin.last r) - x (k + 1) (Fin.last r) = -u := by
    dsimp only [u]; rw [show k + 1 + 1 = k + 2 from rfl]; abel
  have hu3 : x (k + 1) (Fin.last r) - x (k + 1 + 1) (Fin.last r) = u := rfl
  rw [hu1, hv1] at h1
  rw [hu2, hu3, show k + 1 + 1 = k + 2 from rfl] at h2
  simp only [Matrix.mulVec_neg, neg_dotProduct, dotProduct_add, dotProduct_neg] at h1 h2
  have hsum : 0 ≤ u ⬝ᵥ (Amᵀ *ᵥ (y (k + 1) - y (k + 2))) -
      quadForm Pm u + u ⬝ᵥ (Pm *ᵥ v) := by
    have hAy : -( -(u ⬝ᵥ (Amᵀ *ᵥ y (k + 1))) ) + -(u ⬝ᵥ (Amᵀ *ᵥ y (k + 2))) =
        u ⬝ᵥ (Amᵀ *ᵥ (y (k + 1) - y (k + 2))) := by
      rw [Matrix.mulVec_sub, dotProduct_sub]; ring
    have hPu : -(u ⬝ᵥ (Pm *ᵥ u)) = -quadForm Pm u := by rw [quadForm_def]
    linarith [h1, h2, hAy, hPu]
  have hcs : 0 ≤ quadForm Pm (u - v) := quadForm_nonneg_of_posSemidef hPm (u - v)
  rw [quadForm_sub_identity hPm_symm u v] at hcs
  linarith

/-- Last-block proximal monotonicity estimate at step `k` for `1 ≤ k`. -/
theorem lemma_4_4_of_one_le [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ} (hϑ : ∀ i, ConvexOn ℝ Set.univ (ϑ i))
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)} (hX_conv : ∀ i, Convex ℝ (X i))
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ}
    {ρ γ : ℝ} (hρ : 0 < ρ)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ} (hPm : (P (Fin.last r)).PosSemidef)
    {x : ℕ → UVar r J} {y : ℕ → (L → ℝ)}
    (ht : IsLGADMMTraj ϑ X A b ρ γ P x y) {k : ℕ} (hk : 1 ≤ k) :
    (1 / 2 : ℝ) * quadForm (P (Fin.last r)) (x k (Fin.last r) - x (k + 1) (Fin.last r)) -
        (1 / 2 : ℝ) * quadForm (P (Fin.last r)) (x (k - 1) (Fin.last r) - x k (Fin.last r)) ≤
      (x k (Fin.last r) - x (k + 1) (Fin.last r)) ⬝ᵥ
        ((A (Fin.last r))ᵀ *ᵥ (y k - y (k + 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using lemma_4_4 hϑ hX_conv hρ hPm ht m

/-- Scaling constant `σ_γ := min ((2 - γ) / γ) 1` used in the `matN`-norm lower bound. -/
def sigmaGamma (γ : ℝ) : ℝ :=
  min ((2 - γ) / γ) 1

theorem sigmaGamma_def (γ : ℝ) : sigmaGamma γ = min ((2 - γ) / γ) 1 := by
  rw [sigmaGamma]

/-- Positivity of `sigmaGamma γ` for `0 < γ < 2`. -/
theorem sigmaGamma_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) : 0 < sigmaGamma γ := by
  rw [sigmaGamma_def]
  exact lt_min (div_pos (sub_pos.mpr hγ2) hγ0) zero_lt_one

/-- Upper bound `sigmaGamma γ ≤ 1`. -/
theorem sigmaGamma_le_one (γ : ℝ) : sigmaGamma γ ≤ 1 := by
  rw [sigmaGamma_def]
  exact min_le_right _ _

/-- Upper bound `sigmaGamma γ ≤ (2 - γ) / γ`. -/
theorem sigmaGamma_le_div (γ : ℝ) : sigmaGamma γ ≤ (2 - γ) / γ := by
  rw [sigmaGamma_def]
  exact min_le_left _ _

/-- Block-diagonal decomposition of `quadForm (matN A ρ γ P) v`. -/
theorem quadForm_matN_eq [∀ i, Fintype (J i)] [Fintype L]
    (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) (ρ γ : ℝ)
    (P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ) (v : WIdx r J L → ℝ) :
    quadForm (matN A ρ γ P) v =
      quadForm (matG₁ A ρ P) (fun p ↦ v (Sum.inl p)) +
        quadForm (P (Fin.last r)) (fun j ↦ v (Sum.inr (Sum.inl j))) +
        ((2 - γ) / ρ) * ((fun l ↦ v (Sum.inr (Sum.inr l))) ⬝ᵥ
          (fun l ↦ v (Sum.inr (Sum.inr l)))) := by
  have hv : v = Sum.elim (fun p ↦ v (Sum.inl p))
      (Sum.elim (fun j ↦ v (Sum.inr (Sum.inl j))) (fun l ↦ v (Sum.inr (Sum.inr l)))) :=
    funext fun | Sum.inl _ => rfl | Sum.inr (Sum.inl _) => rfl | Sum.inr (Sum.inr _) => rfl
  conv_lhs => rw [hv]
  exact quadForm_matN_fromBlocks A ρ γ P _ _ _

/-- Lower bound on `quadForm (matN A ρ γ P) (toBlockVec (wSeq x y k - wBar A b ρ x y k))`
in terms of `sigmaGamma γ`. -/
theorem lemma_4_5 [∀ i, Fintype (J i)] [Fintype L]
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ}
    {ρ γ : ℝ} (hρ : 0 < ρ) (hγ0 : 0 < γ)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ}
    (hG₁ : (matG₁ A ρ P).PosSemidef) (hPm : (P (Fin.last r)).PosSemidef)
    (b : L → ℝ) (x : ℕ → UVar r J) (y : ℕ → (L → ℝ)) (k : ℕ) :
    sigmaGamma γ *
        (quadForm (matG₁ A ρ P)
            (fun p : RIdx r J ↦ x k p.1.castSucc p.2 - x (k + 1) p.1.castSucc p.2) +
          quadForm (P (Fin.last r)) (x k (Fin.last r) - x (k + 1) (Fin.last r)) +
          (γ / ρ) * ((y k - yBar A b ρ x y k) ⬝ᵥ (y k - yBar A b ρ x y k))) ≤
      quadForm (matN A ρ γ P) (toBlockVec (wSeq x y k - wBar A b ρ x y k)) := by
  let rDiff : RIdx r J → ℝ := fun p ↦ x k p.1.castSucc p.2 - x (k + 1) p.1.castSucc p.2
  let xmDiff : J (Fin.last r) → ℝ := x k (Fin.last r) - x (k + 1) (Fin.last r)
  let yDiff : L → ℝ := y k - yBar A b ρ x y k
  have hv_eq : quadForm (matN A ρ γ P) (toBlockVec (wSeq x y k - wBar A b ρ x y k)) =
      quadForm (matG₁ A ρ P) rDiff + quadForm (P (Fin.last r)) xmDiff +
        ((2 - γ) / ρ) * (yDiff ⬝ᵥ yDiff) := by
    rw [quadForm_matN_eq]
    have h1 : (fun p : RIdx r J ↦ toBlockVec (wSeq x y k - wBar A b ρ x y k) (Sum.inl p)) =
        rDiff := funext fun ⟨i, j⟩ ↦ by simp [rDiff]
    have h2 : (fun j : J (Fin.last r) ↦
        toBlockVec (wSeq x y k - wBar A b ρ x y k) (Sum.inr (Sum.inl j))) = xmDiff :=
      funext fun j ↦ by simp [xmDiff]
    have h3 : (fun l : L ↦
        toBlockVec (wSeq x y k - wBar A b ρ x y k) (Sum.inr (Sum.inr l))) = yDiff :=
      funext fun l ↦ by simp [yDiff]
    rw [h1, h2, h3]
  have hq1 : sigmaGamma γ * quadForm (matG₁ A ρ P) rDiff ≤ quadForm (matG₁ A ρ P) rDiff := by
    have := mul_le_mul_of_nonneg_right (sigmaGamma_le_one γ)
      (quadForm_nonneg_of_posSemidef hG₁ rDiff)
    simpa using this
  have hq2 : sigmaGamma γ * quadForm (P (Fin.last r)) xmDiff ≤
      quadForm (P (Fin.last r)) xmDiff := by
    have := mul_le_mul_of_nonneg_right (sigmaGamma_le_one γ)
      (quadForm_nonneg_of_posSemidef hPm xmDiff)
    simpa using this
  have hy_nonneg : 0 ≤ yDiff ⬝ᵥ yDiff := Finset.sum_nonneg fun l _ ↦ mul_self_nonneg (yDiff l)
  have hq3 : sigmaGamma γ * ((γ / ρ) * (yDiff ⬝ᵥ yDiff)) ≤
      ((2 - γ) / ρ) * (yDiff ⬝ᵥ yDiff) := by
    have hsc : sigmaGamma γ * (γ / ρ) ≤ (2 - γ) / ρ := by
      have hmul := mul_le_mul_of_nonneg_right (sigmaGamma_le_div γ) (div_pos hγ0 hρ).le
      have heq : (2 - γ) / γ * (γ / ρ) = (2 - γ) / ρ := by
        field_simp [hγ0.ne', hρ.ne']
      rwa [heq] at hmul
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsc hy_nonneg
  rw [hv_eq]
  change sigmaGamma γ * (quadForm (matG₁ A ρ P) rDiff + quadForm (P (Fin.last r)) xmDiff +
      (γ / ρ) * (yDiff ⬝ᵥ yDiff)) ≤
    quadForm (matG₁ A ρ P) rDiff + quadForm (P (Fin.last r)) xmDiff +
      ((2 - γ) / ρ) * (yDiff ⬝ᵥ yDiff)
  linarith [hq1, hq2, hq3]

/-- Exact expansion of `quadForm (matH A ρ γ P) (toBlockVec (wSeq x y k - wSeq x y (k + 1)))`
into `matG₁`, `P (Fin.last r)`, `y - yBar`, and the cross term
`-2 (x_m^k - x_m^{k+1})ᵀ A_mᵀ (y^k - y^{k+1})`. -/
theorem quadForm_matH_wSeq_sub_succ [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ}
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)}
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ}
    {ρ γ : ℝ} (hρ : 0 < ρ) (hγ0 : 0 < γ)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ}
    {x : ℕ → UVar r J} {y : ℕ → (L → ℝ)}
    (ht : IsLGADMMTraj ϑ X A b ρ γ P x y) (k : ℕ) :
    quadForm (matH A ρ γ P) (toBlockVec (wSeq x y k - wSeq x y (k + 1))) =
      quadForm (matG₁ A ρ P)
          (fun p : RIdx r J ↦ x k p.1.castSucc p.2 - x (k + 1) p.1.castSucc p.2) +
        quadForm (P (Fin.last r)) (x k (Fin.last r) - x (k + 1) (Fin.last r)) +
        (γ / ρ) * ((y k - yBar A b ρ x y k) ⬝ᵥ (y k - yBar A b ρ x y k)) -
        2 * ((x k (Fin.last r) - x (k + 1) (Fin.last r)) ⬝ᵥ
          ((A (Fin.last r))ᵀ *ᵥ (y k - y (k + 1)))) := by
  classical
  let Am := A (Fin.last r)
  let Pm := P (Fin.last r)
  let rDiff : RIdx r J → ℝ := fun p ↦ x k p.1.castSucc p.2 - x (k + 1) p.1.castSucc p.2
  let xmDiff : J (Fin.last r) → ℝ := x k (Fin.last r) - x (k + 1) (Fin.last r)
  let ySub : L → ℝ := y k - y (k + 1)
  let yDiff : L → ℝ := y k - yBar A b ρ x y k
  have hv_eq : toBlockVec (wSeq x y k - wSeq x y (k + 1)) =
      Sum.elim rDiff (Sum.elim xmDiff ySub) := by
    ext p
    rcases p with ⟨i, j⟩ | (j | l) <;> simp [rDiff, xmDiff, ySub]
  have hySub_eq : ySub = γ • yDiff - ρ • (Am *ᵥ xmDiff) := by
    have hupd := (isLGADMMTraj_iff.mp ht k).2.2.2
    ext l
    dsimp only [ySub, yDiff]
    rw [Pi.sub_apply, hupd, yBar_def]
    simp only [xmDiff, Am, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mulVec_sub]
    ring
  have hblk : quadForm (matH A ρ γ P) (Sum.elim rDiff (Sum.elim xmDiff ySub)) =
      quadForm (matG₁ A ρ P) rDiff + quadForm Pm xmDiff +
        (ρ / γ) * ((Am *ᵥ xmDiff) ⬝ᵥ (Am *ᵥ xmDiff)) +
        2 * ((1 - γ) / γ) * ((Am *ᵥ xmDiff) ⬝ᵥ ySub) +
        (1 / (γ * ρ)) * (ySub ⬝ᵥ ySub) := by
    rw [quadForm_def, matH_def, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, Function.comp_def,
      Sum.elim_inl, Sum.elim_inr]
    rw [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
    have htz : xmDiff ⬝ᵥ (Amᵀ *ᵥ ySub) = ySub ⬝ᵥ (Am *ᵥ xmDiff) :=
      Matrix.dotProduct_transpose_mulVec Am xmDiff ySub
    have hau : xmDiff ⬝ᵥ (Amᵀ *ᵥ (Am *ᵥ xmDiff)) = (Am *ᵥ xmDiff) ⬝ᵥ (Am *ᵥ xmDiff) :=
      Matrix.dotProduct_transpose_mulVec Am xmDiff (Am *ᵥ xmDiff)
    have hcomm : ySub ⬝ᵥ (Am *ᵥ xmDiff) = (Am *ᵥ xmDiff) ⬝ᵥ ySub := dotProduct_comm _ _
    rw [htz, hau, hcomm, ← quadForm_def, ← quadForm_def]
    ring
  have hcross : xmDiff ⬝ᵥ (Amᵀ *ᵥ ySub) = (Am *ᵥ xmDiff) ⬝ᵥ ySub := by
    rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
  have halg : (ρ / γ) * ((Am *ᵥ xmDiff) ⬝ᵥ (Am *ᵥ xmDiff)) +
      2 * ((1 - γ) / γ) * ((Am *ᵥ xmDiff) ⬝ᵥ ySub) + (1 / (γ * ρ)) * (ySub ⬝ᵥ ySub) =
      (γ / ρ) * (yDiff ⬝ᵥ yDiff) - 2 * ((Am *ᵥ xmDiff) ⬝ᵥ ySub) := by
    rw [hySub_eq]
    have hcomm_ay : yDiff ⬝ᵥ (Am *ᵥ xmDiff) = (Am *ᵥ xmDiff) ⬝ᵥ yDiff := dotProduct_comm _ _
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      hcomm_ay]
    field_simp [hρ.ne', hγ0.ne']
    ring
  change quadForm (matH A ρ γ P) (toBlockVec (wSeq x y k - wSeq x y (k + 1))) =
    quadForm (matG₁ A ρ P) rDiff + quadForm Pm xmDiff +
      (γ / ρ) * (yDiff ⬝ᵥ yDiff) - 2 * (xmDiff ⬝ᵥ (Amᵀ *ᵥ ySub))
  rw [hv_eq]
  linarith [hblk, hcross, halg]

/-- Nonergodic `O(1 / t)` convergence rate in the `matH`-norm of consecutive iterate
differences, using the `P (Fin.last r)` quadratic form on `x 0 (Fin.last r) - x 1 (Fin.last r)`.
-/
theorem theorem_4_5 [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ} (hϑ : ∀ i, ConvexOn ℝ Set.univ (ϑ i))
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)} (hX_conv : ∀ i, Convex ℝ (X i))
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ}
    {ρ γ : ℝ} (hρ : 0 < ρ) (hγ0 : 0 < γ) (hγ2 : γ < 2)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ}
    (hG₁ : (matG₁ A ρ P).PosDef) (hPm : (P (Fin.last r)).PosDef)
    {x : ℕ → UVar r J} {y : ℕ → (L → ℝ)}
    (ht : IsLGADMMTraj ϑ X A b ρ γ P x y)
    {wStar : WVar r J L} (hwStar : IsVISol ϑ X A b wStar) :
    ∀ t : ℕ, 0 < t →
      quadForm (matH A ρ γ P) (toBlockVec (wSeq x y t - wSeq x y (t + 1))) ≤
        (1 / (t : ℝ)) *
          ((1 / sigmaGamma γ) * quadForm (matH A ρ γ P) (toBlockVec (wSeq x y 0 - wStar)) +
            quadForm (P (Fin.last r)) (x 0 (Fin.last r) - x 1 (Fin.last r))) := by
  intro t ht_pos
  have hP : ∀ i, (P i).IsSymm := isSymm_all_of_posSemidef hG₁.posSemidef hPm.posSemidef
  have hH_pos : (matH A ρ γ P).PosDef := matH_posDef A hρ hγ0 hγ2 hP hG₁ (Or.inl hPm)
  have hN_pos : (matN A ρ γ P).PosDef := matN_posDef A hρ hγ2 hG₁ hPm
  have hsig_pos : 0 < sigmaGamma γ := sigmaGamma_pos hγ0 hγ2
  let H := matH A ρ γ P
  let N := matN A ρ γ P
  let hSeq : ℕ → ℝ := fun k ↦ quadForm H (toBlockVec (wSeq x y k - wSeq x y (k + 1)))
  let nSeq : ℕ → ℝ := fun k ↦ quadForm N (toBlockVec (wSeq x y k - wBar A b ρ x y k))
  let pmSeq : ℕ → ℝ := fun k ↦ quadForm (P (Fin.last r)) (x k (Fin.last r) - x (k + 1) (Fin.last r))
  have hfejer : ∀ K : ℕ, ∑ k ∈ Finset.range K, nSeq k ≤
      quadForm H (toBlockVec (wSeq x y 0 - wStar)) := by
    intro K
    have hs : ∑ k ∈ Finset.range K, nSeq k ≤
        quadForm H (toBlockVec (wSeq x y 0 - wStar)) -
          quadForm H (toBlockVec (wSeq x y K - wStar)) := by
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ]
        linarith [lemma_3_3 hϑ hX_conv hρ hγ0 hP ht hwStar K]
    have hqK : 0 ≤ quadForm H (toBlockVec (wSeq x y K - wStar)) :=
      quadForm_nonneg_of_posSemidef hH_pos.posSemidef _
    linarith
  have hsum_N : ∑ k ∈ Finset.range t, nSeq (k + 1) ≤
      quadForm H (toBlockVec (wSeq x y 0 - wStar)) := by
    have h0 : 0 ≤ nSeq 0 := quadForm_nonneg_of_posSemidef hN_pos.posSemidef _
    have hsplit : ∑ k ∈ Finset.range (t + 1), nSeq k =
        nSeq 0 + ∑ k ∈ Finset.range t, nSeq (k + 1) := by
      rw [Finset.sum_range_succ']; ring
    linarith [hfejer (t + 1)]
  have hstep : ∀ k : ℕ,
      hSeq (k + 1) ≤ (1 / sigmaGamma γ) * nSeq (k + 1) + (pmSeq k - pmSeq (k + 1)) := by
    intro k
    have h56 := quadForm_matH_wSeq_sub_succ hρ hγ0 ht (k + 1)
    have h45 := lemma_4_5 hρ hγ0 hG₁.posSemidef hPm.posSemidef b x y (k + 1)
    have h45' :
        quadForm (matG₁ A ρ P)
            (fun p : RIdx r J ↦ x (k + 1) p.1.castSucc p.2 - x (k + 2) p.1.castSucc p.2) +
          pmSeq (k + 1) +
          (γ / ρ) * ((y (k + 1) - yBar A b ρ x y (k + 1)) ⬝ᵥ
            (y (k + 1) - yBar A b ρ x y (k + 1))) ≤
          (1 / sigmaGamma γ) * nSeq (k + 1) := by
      have hmul := mul_le_mul_of_nonneg_left h45 (inv_pos.mpr hsig_pos).le
      rw [← mul_assoc, inv_mul_cancel₀ hsig_pos.ne', one_mul, ← one_div] at hmul
      exact hmul
    have h44 := lemma_4_4 hϑ hX_conv hρ hPm.posSemidef ht k
    have h44' : -2 * ((x (k + 1) (Fin.last r) - x (k + 2) (Fin.last r)) ⬝ᵥ
        ((A (Fin.last r))ᵀ *ᵥ (y (k + 1) - y (k + 2)))) ≤ pmSeq k - pmSeq (k + 1) := by
      dsimp only [pmSeq]; linarith
    change hSeq (k + 1) ≤ (1 / sigmaGamma γ) * nSeq (k + 1) + (pmSeq k - pmSeq (k + 1))
    dsimp only [hSeq]
    linarith [h56, h45', h44']
  have hsum_step : ∑ k ∈ Finset.range t, hSeq (k + 1) ≤
      (1 / sigmaGamma γ) * quadForm H (toBlockVec (wSeq x y 0 - wStar)) + pmSeq 0 := by
    have hs1 : ∑ k ∈ Finset.range t, hSeq (k + 1) ≤
        ∑ k ∈ Finset.range t, ((1 / sigmaGamma γ) * nSeq (k + 1) + (pmSeq k - pmSeq (k + 1))) :=
      Finset.sum_le_sum fun k _ ↦ hstep k
    have hs2 : ∑ k ∈ Finset.range t,
        ((1 / sigmaGamma γ) * nSeq (k + 1) + (pmSeq k - pmSeq (k + 1))) =
        (1 / sigmaGamma γ) * (∑ k ∈ Finset.range t, nSeq (k + 1)) +
          (pmSeq 0 - pmSeq t) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub' pmSeq t]
    have hN_bound : (1 / sigmaGamma γ) * (∑ k ∈ Finset.range t, nSeq (k + 1)) ≤
        (1 / sigmaGamma γ) * quadForm H (toBlockVec (wSeq x y 0 - wStar)) :=
      mul_le_mul_of_nonneg_left hsum_N (div_pos zero_lt_one hsig_pos).le
    have hpm_nonneg : 0 ≤ pmSeq t := quadForm_nonneg_of_posSemidef hPm.posSemidef _
    linarith
  have hAnti : Antitone hSeq :=
    antitone_nat_of_succ_le fun k ↦ theorem_4_4 hϑ hX_conv hρ hγ0 hγ2 hG₁.posSemidef
      hPm.posSemidef ht k
  have hlower : (t : ℝ) * hSeq t ≤ ∑ k ∈ Finset.range t, hSeq (k + 1) := by
    have hle : ∑ _k ∈ Finset.range t, hSeq t ≤ ∑ k ∈ Finset.range t, hSeq (k + 1) :=
      Finset.sum_le_sum fun k hk ↦ hAnti (by
        have hlt : k < t := Finset.mem_range.mp hk
        omega)
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hle
  have ht_real : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have hbound : (t : ℝ) * hSeq t ≤
      (1 / sigmaGamma γ) * quadForm H (toBlockVec (wSeq x y 0 - wStar)) + pmSeq 0 :=
    hlower.trans hsum_step
  have hmul := mul_le_mul_of_nonneg_left hbound (div_pos zero_lt_one ht_real).le
  rwa [← mul_assoc, one_div_mul_cancel ht_real.ne', one_mul] at hmul

end NonergodicRate

end

end Papers.arxiv_2204_08273
