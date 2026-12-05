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
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Linearized Generalized ADMM (Multi-Block): Ergodic `O(1/t)` Convergence Rate

Defines the ergodic averaged primal-dual sequence `ergodicIter` and proves the worst-case
`O(1/t)` ergodic convergence rate and compact-set `ε`-iteration complexity bound for Algorithm 1
(`L-GADMM`) from He–Zhang–Li (`arXiv:2204.08273v1`).

## Main declarations

* `ergodicIter`, `ergodicIter_def`, `ergodicIter_fst`, `ergodicIter_snd`: ergodic average
  `w_t = (1 / (t + 1)) ∑_{k=0}^t \bar{w}^k`.
* `ergodicIter_mem_viConstraintSet`: feasibility of `w_t` in `viConstraintSet X`.
* `theorem_4_1_of_posSemidef`, `theorem_4_1`: worst-case `O(1 / (t + 1))` ergodic VI gap bound
  (Theorem 4.1, eq. (32)).
* `theorem_4_1_eps_complexity`: uniform bound on compact `G ⊆ viConstraintSet X` and `ε`-iteration
  complexity `t ≥ g^2 / (2 ε)`.

## Source correspondence

`LGADMM-template.tex`:
- Section 4.1, Theorem 4.1, eqs. (32)–(35): `ergodicIter`, `ergodicIter_mem_viConstraintSet`,
  `theorem_4_1`.
- Section 4.1, compact-set `ε`-iteration complexity (after Theorem 4.1):
  `theorem_4_1_eps_complexity`.

## Formalization Notes

Under the paper's unpatched condition `P_m + (ρ / γ) A_mᵀ A_m ≻ 0`, the matrix `N` in Lemma 3.3
may fail positive semidefiniteness; accordingly, `theorem_4_1` uses the repaired condition
`(P (Fin.last r)).PosDef` (with `theorem_4_1_of_posSemidef` proving the sharp positive
semidefinite version). Theorem 4.1's `1 / (2 * (t + 1))` bound holds for all `t : ℕ`, giving the
paper's `g^2 / (2 * t)` bound for `0 < t`.
-/

noncomputable section

open Matrix Set Topology

namespace Papers.arxiv_2204_08273

section Helpers

private lemma isSymm_diag_of_matG₁_isSymm {r : ℕ} {J : Fin (r + 1) → Type*} {L : Type*}
    [∀ i, Finite (J i)] [Fintype L]
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {ρ : ℝ}
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ}
    (hG₁ : (matG₁ A ρ P).IsSymm) (i : Fin r) : (P i.castSucc).IsSymm := by
  classical
  let _ : ∀ k, Fintype (J k) := fun k ↦ Fintype.ofFinite (J k)
  have hdiag : ∀ j j' : J i.castSucc, matG₁ A ρ P ⟨i, j⟩ ⟨i, j'⟩ = P i.castSucc j j' := by
    intro j j'
    let v : RIdx r J → ℝ := Pi.single ⟨i, j'⟩ 1
    have hv1 : (matG₁ A ρ P *ᵥ v) ⟨i, j⟩ = matG₁ A ρ P ⟨i, j⟩ ⟨i, j'⟩ := by
      simp [v, mulVec_single]
    have hv2 := matG₁_mulVec A ρ P v i j
    have hpar : (fun k : J i.castSucc ↦ v ⟨i, k⟩) = Pi.single j' 1 := by
      ext k
      by_cases hk : k = j'
      · subst hk; simp [v]
      · have hne : (⟨i, k⟩ : RIdx r J) ≠ ⟨i, j'⟩ := fun h ↦
          hk (eq_of_heq (Sigma.ext_iff.mp h).2)
        simp [v, hk, hne]
    have hoff : ∀ i' ∈ Finset.univ.erase i,
        (fun k : J i'.castSucc ↦ v ⟨i', k⟩) = 0 := fun i' hi' ↦ by
      ext k
      have hne : (⟨i', k⟩ : RIdx r J) ≠ ⟨i, j'⟩ := fun h ↦
        Finset.ne_of_mem_erase hi' (Sigma.ext_iff.mp h).1
      simp [v, hne]
    rw [hpar] at hv2
    have hsum0 : (∑ i' ∈ Finset.univ.erase i,
        ρ * ((A i.castSucc)ᵀ *ᵥ (A i'.castSucc *ᵥ fun k ↦ v ⟨i', k⟩)) j) = 0 :=
      Finset.sum_eq_zero fun i' hi' ↦ by simp [hoff i' hi']
    rw [hsum0, sub_zero, mulVec_single] at hv2
    simpa [hv1] using hv2
  ext j j'
  rw [transpose_apply, ← hdiag j' j, ← hdiag j j']
  simpa [transpose_apply] using (congr_fun (congr_fun hG₁.eq ⟨i, j'⟩) ⟨i, j⟩).symm

private lemma matH_posSemidef {r : ℕ} {J : Fin (r + 1) → Type*} {L : Type*}
    [∀ i, Finite (J i)] [Fintype L]
    (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ) {ρ γ : ℝ}
    (hρ : 0 < ρ) (hγ0 : 0 < γ) (hγ2 : γ < 2)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ}
    (hG₁ : (matG₁ A ρ P).PosSemidef) (hPm : (P (Fin.last r)).PosSemidef) :
    (matH A ρ γ P).PosSemidef := by
  classical
  let _ : ∀ k, Fintype (J k) := fun k ↦ Fintype.ofFinite (J k)
  have hP : ∀ i : Fin (r + 1), (P i).IsSymm := fun i ↦
    Fin.lastCases hPm.isHermitian.isSymm
      (fun j ↦ isSymm_diag_of_matG₁_isSymm hG₁.isHermitian.isSymm j) i
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (matH_isSymm A ρ γ hP).eq
  · let A_m := A (Fin.last r)
    let P_m := P (Fin.last r)
    let v₁ : RIdx r J → ℝ := fun p ↦ v (Sum.inl p)
    let u : J (Fin.last r) → ℝ := fun j ↦ v (Sum.inr (Sum.inl j))
    let z : L → ℝ := fun l ↦ v (Sum.inr (Sum.inr l))
    have hv : v = Sum.elim v₁ (Sum.elim u z) := funext fun
      | Sum.inl _ => rfl
      | Sum.inr (Sum.inl _) => rfl
      | Sum.inr (Sum.inr _) => rfl
    have hdot : v ⬝ᵥ (matH A ρ γ P *ᵥ v) =
        v₁ ⬝ᵥ (matG₁ A ρ P *ᵥ v₁) +
          u ⬝ᵥ ((P_m + (ρ / γ) • (A_mᵀ * A_m)) *ᵥ u + (((1 - γ) / γ) • A_mᵀ) *ᵥ z) +
          z ⬝ᵥ ((((1 - γ) / γ) • A_m) *ᵥ u + ((1 / (γ * ρ)) • (1 : Matrix L L ℝ)) *ᵥ z) := by
      conv_lhs => rw [hv, matH_def]
      rw [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
      simp only [Matrix.zero_mulVec, add_zero, zero_add, Matrix.fromBlocks_mulVec,
        Matrix.dotProduct_block, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
      ring
    have hnorm : (z + ((1 - γ) * ρ) • (A_m *ᵥ u)) ⬝ᵥ (z + ((1 - γ) * ρ) • (A_m *ᵥ u)) =
        z ⬝ᵥ z + 2 * ((1 - γ) * ρ) * (z ⬝ᵥ (A_m *ᵥ u)) +
          ((1 - γ) * ρ) ^ 2 * ((A_m *ᵥ u) ⬝ᵥ (A_m *ᵥ u)) := by
      have hcomm : (A_m *ᵥ u) ⬝ᵥ z = z ⬝ᵥ (A_m *ᵥ u) := dotProduct_comm _ _
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hcomm]
      ring
    have hid : v ⬝ᵥ (matH A ρ γ P *ᵥ v) =
        v₁ ⬝ᵥ (matG₁ A ρ P *ᵥ v₁) + u ⬝ᵥ (P_m *ᵥ u) +
          (ρ * (2 - γ)) * ((A_m *ᵥ u) ⬝ᵥ (A_m *ᵥ u)) +
          (1 / (γ * ρ)) *
            ((z + ((1 - γ) * ρ) • (A_m *ᵥ u)) ⬝ᵥ (z + ((1 - γ) * ρ) • (A_m *ᵥ u))) := by
      rw [hdot, hnorm]
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.one_mulVec,
        Matrix.dotProduct_transpose_mulVec]
      field_simp [hγ0.ne', hρ.ne']
      ring
    have h1 : 0 ≤ v₁ ⬝ᵥ (matG₁ A ρ P *ᵥ v₁) := by
      simpa [star_trivial] using hG₁.dotProduct_mulVec_nonneg v₁
    have h2 : 0 ≤ u ⬝ᵥ (P_m *ᵥ u) := by
      simpa [star_trivial] using hPm.dotProduct_mulVec_nonneg u
    have h3 : 0 ≤ (ρ * (2 - γ)) * ((A_m *ᵥ u) ⬝ᵥ (A_m *ᵥ u)) :=
      mul_nonneg (mul_pos hρ (sub_pos.mpr hγ2)).le
        (Finset.sum_nonneg fun l _ ↦ mul_self_nonneg _)
    have h4 : 0 ≤ (1 / (γ * ρ)) *
        ((z + ((1 - γ) * ρ) • (A_m *ᵥ u)) ⬝ᵥ (z + ((1 - γ) * ρ) • (A_m *ᵥ u))) :=
      mul_nonneg (div_pos zero_lt_one (mul_pos hγ0 hρ)).le
        (Finset.sum_nonneg fun l _ ↦ mul_self_nonneg _)
    simp only [star_trivial]
    linarith

private lemma wPairing_sum_left {r : ℕ} {J : Fin (r + 1) → Type*} {L : Type*}
    [∀ i, Fintype (J i)] [Fintype L] {ι : Type*} (s : Finset ι)
    (f : ι → WVar r J L) (z : WVar r J L) :
    wPairing (∑ k ∈ s, f k) z = ∑ k ∈ s, wPairing (f k) z := by
  simp_rw [wPairing_eq_dotProduct, map_sum, sum_dotProduct]

private lemma continuous_quadForm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    Continuous (quadForm M) := by
  have heq : quadForm M = fun v : ι → ℝ ↦ ∑ i, v i * (M *ᵥ v) i :=
    funext fun v ↦ quadForm_def M v
  rw [heq]
  refine continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul ?_
  exact (continuous_apply i).comp (Continuous.matrix_mulVec continuous_const continuous_id)

end Helpers

public section

section ErgodicRate

variable {r : ℕ} {J : Fin (r + 1) → Type*} {L : Type*}

/-- Ergodic average iterate `w_t = (1 / (t + 1)) ∑_{k=0}^t \bar{w}^k`. -/
def ergodicIter [∀ i, Fintype (J i)] (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ)
    (b : L → ℝ) (ρ : ℝ) (x : ℕ → UVar r J) (y : ℕ → (L → ℝ)) (t : ℕ) : WVar r J L :=
  (1 / (t + 1 : ℝ)) • ∑ k ∈ Finset.range (t + 1), wBar A b ρ x y k

theorem ergodicIter_def [∀ i, Fintype (J i)] (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ)
    (b : L → ℝ) (ρ : ℝ) (x : ℕ → UVar r J) (y : ℕ → (L → ℝ)) (t : ℕ) :
    ergodicIter A b ρ x y t =
      (1 / (t + 1 : ℝ)) • ∑ k ∈ Finset.range (t + 1), wBar A b ρ x y k := by
  rw [ergodicIter]

@[simp]
theorem ergodicIter_fst [∀ i, Fintype (J i)] (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ)
    (b : L → ℝ) (ρ : ℝ) (x : ℕ → UVar r J) (y : ℕ → (L → ℝ)) (t : ℕ) :
    (ergodicIter A b ρ x y t).1 = (t + 1 : ℝ)⁻¹ • ∑ k ∈ Finset.range (t + 1), x (k + 1) := by
  simp only [ergodicIter_def, Prod.smul_fst, Prod.fst_sum, wBar_fst, one_div]

@[simp]
theorem ergodicIter_snd [∀ i, Fintype (J i)] (A : (i : Fin (r + 1)) → Matrix L (J i) ℝ)
    (b : L → ℝ) (ρ : ℝ) (x : ℕ → UVar r J) (y : ℕ → (L → ℝ)) (t : ℕ) :
    (ergodicIter A b ρ x y t).2 =
      (t + 1 : ℝ)⁻¹ • ∑ k ∈ Finset.range (t + 1), yBar A b ρ x y k := by
  simp only [ergodicIter_def, Prod.smul_snd, Prod.snd_sum, wBar_snd, one_div]

/-- Feasibility of the ergodic iterate `ergodicIter A b ρ x y t` in `viConstraintSet X`. -/
theorem ergodicIter_mem_viConstraintSet [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ}
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)} (hX_conv : ∀ i, Convex ℝ (X i))
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ}
    {ρ γ : ℝ} {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ}
    {x : ℕ → UVar r J} {y : ℕ → (L → ℝ)}
    (ht : IsLGADMMTraj ϑ X A b ρ γ P x y) (t : ℕ) :
    ergodicIter A b ρ x y t ∈ viConstraintSet X := by
  rw [ergodicIter_def, Finset.smul_sum]
  refine (convex_viConstraintSet (L := L) hX_conv).sum_mem
    (fun _ _ ↦ by positivity) ?_ (fun k _ ↦ ht.wBar_mem_viConstraintSet k)
  simp [Finset.card_range, mul_inv_cancel₀ (by positivity : (t + 1 : ℝ) ≠ 0)]

/-- Sharp positive-semidefinite ergodic `O(1 / (t + 1))` VI gap bound assuming
`(matG₁ A ρ P).PosSemidef` and `(P (Fin.last r)).PosSemidef`. -/
theorem theorem_4_1_of_posSemidef [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ} (hϑ : ∀ i, ConvexOn ℝ Set.univ (ϑ i))
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)} (hX_conv : ∀ i, Convex ℝ (X i))
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ}
    {ρ γ : ℝ} (hρ : 0 < ρ) (hγ0 : 0 < γ) (hγ2 : γ < 2)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ}
    (hG₁ : (matG₁ A ρ P).PosSemidef) (hPm : (P (Fin.last r)).PosSemidef)
    {x : ℕ → UVar r J} {y : ℕ → (L → ℝ)}
    (ht : IsLGADMMTraj ϑ X A b ρ γ P x y) :
    ∀ t : ℕ, ∀ w ∈ viConstraintSet X,
      totalObj ϑ (ergodicIter A b ρ x y t).1 - totalObj ϑ w.1 +
          wPairing (ergodicIter A b ρ x y t - w) (viMap A b w) ≤
        (1 / (2 * (t + 1 : ℝ))) * quadForm (matH A ρ γ P) (toBlockVec (w - wSeq x y 0)) := by
  intro t w hw
  have hP : ∀ i : Fin (r + 1), (P i).IsSymm := fun i ↦
    Fin.lastCases hPm.isHermitian.isSymm
      (fun j ↦ isSymm_diag_of_matG₁_isSymm hG₁.isHermitian.isSymm j) i
  let H := matH A ρ γ P
  let N := matN A ρ γ P
  have hH_psd : H.PosSemidef := matH_posSemidef A hρ hγ0 hγ2 hG₁ hPm
  have hN_psd : N.PosSemidef := matN_posSemidef A hρ hγ2 hG₁ hPm
  let q : ℕ → ℝ := fun k ↦ quadForm H (toBlockVec (w - wSeq x y k))
  have hstep : ∀ k : ℕ,
      0 ≤ totalObj ϑ w.1 - totalObj ϑ (wBar A b ρ x y k).1 +
        wPairing (w - wBar A b ρ x y k) (viMap A b w) +
        (1 / 2 : ℝ) * (q k - q (k + 1)) := fun k ↦ by
    have haux := lemma_3_3_aux hϑ hX_conv hρ hγ0 hP ht k w hw
    have hNnn : 0 ≤ quadForm N (toBlockVec (wSeq x y k - wBar A b ρ x y k)) :=
      quadForm_nonneg_of_posSemidef hN_psd _
    dsimp only [q, H]
    linarith
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range (t + 1),
      (totalObj ϑ w.1 - totalObj ϑ (wBar A b ρ x y k).1 +
        wPairing (w - wBar A b ρ x y k) (viMap A b w) +
        (1 / 2 : ℝ) * (q k - q (k + 1))) :=
    Finset.sum_nonneg fun k _ ↦ hstep k
  have htele : ∑ k ∈ Finset.range (t + 1), (1 / 2 : ℝ) * (q k - q (k + 1)) =
      (1 / 2 : ℝ) * (q 0 - q (t + 1)) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub' q (t + 1)]
  have hqt_nonneg : 0 ≤ q (t + 1) := quadForm_nonneg_of_posSemidef hH_psd _
  have hsum_ineq : 0 ≤ (t + 1 : ℝ) * totalObj ϑ w.1 -
      (∑ k ∈ Finset.range (t + 1), totalObj ϑ (wBar A b ρ x y k).1) +
      (∑ k ∈ Finset.range (t + 1), wPairing (w - wBar A b ρ x y k) (viMap A b w)) +
      (1 / 2 : ℝ) * q 0 := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, htele] at hsum_nonneg
    linarith
  have ht1_pos : (0 : ℝ) < (t + 1 : ℝ) := by positivity
  have hpair_sum :
      ∑ k ∈ Finset.range (t + 1), wPairing (w - wBar A b ρ x y k) (viMap A b w) =
        -((t + 1 : ℝ) * wPairing (ergodicIter A b ρ x y t - w) (viMap A b w)) := by
    have hsub : ∀ k, wPairing (w - wBar A b ρ x y k) (viMap A b w) =
        wPairing w (viMap A b w) - wPairing (wBar A b ρ x y k) (viMap A b w) :=
      fun k ↦ wPairing_sub_left w (wBar A b ρ x y k) (viMap A b w)
    simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, ← wPairing_sum_left]
    have herg : ∑ k ∈ Finset.range (t + 1), wBar A b ρ x y k =
        (t + 1 : ℝ) • ergodicIter A b ρ x y t := by
      rw [ergodicIter_def, smul_smul, mul_one_div_cancel ht1_pos.ne', one_smul]
    rw [herg, wPairing_smul_left, wPairing_sub_left]
    ring
  have hobj_conv : (t + 1 : ℝ) * totalObj ϑ (ergodicIter A b ρ x y t).1 ≤
      ∑ k ∈ Finset.range (t + 1), totalObj ϑ (wBar A b ρ x y k).1 := by
    have hmap := (convexOn_totalObj hϑ).map_sum_le
      (t := Finset.range (t + 1)) (w := fun _ ↦ (t + 1 : ℝ)⁻¹)
      (p := fun k ↦ (wBar A b ρ x y k).1)
      (fun _ _ ↦ by positivity)
      (by simp [Finset.card_range, mul_inv_cancel₀ ht1_pos.ne'])
      (fun _ _ ↦ Set.mem_univ _)
    have hsum_eq : ∑ k ∈ Finset.range (t + 1), (t + 1 : ℝ)⁻¹ • (wBar A b ρ x y k).1 =
        (ergodicIter A b ρ x y t).1 := by
      rw [← Finset.smul_sum, ergodicIter_fst]
      simp [wBar_fst]
    rw [hsum_eq] at hmap
    have hle : (t + 1 : ℝ) * totalObj ϑ (ergodicIter A b ρ x y t).1 ≤
        (t + 1 : ℝ) * ∑ k ∈ Finset.range (t + 1),
          (t + 1 : ℝ)⁻¹ * totalObj ϑ (wBar A b ρ x y k).1 := by
      simpa [smul_eq_mul] using mul_le_mul_of_nonneg_left hmap ht1_pos.le
    rw [Finset.mul_sum] at hle
    simpa [← mul_assoc, mul_inv_cancel₀ ht1_pos.ne'] using hle
  have hmul : (t + 1 : ℝ) * (totalObj ϑ (ergodicIter A b ρ x y t).1 - totalObj ϑ w.1 +
      wPairing (ergodicIter A b ρ x y t - w) (viMap A b w)) ≤ (1 / 2 : ℝ) * q 0 := by
    rw [hpair_sum] at hsum_ineq
    linarith
  have hdiv := div_le_div_of_nonneg_right hmul ht1_pos.le
  rw [mul_div_cancel_left₀ _ ht1_pos.ne'] at hdiv
  calc totalObj ϑ (ergodicIter A b ρ x y t).1 - totalObj ϑ w.1 +
        wPairing (ergodicIter A b ρ x y t - w) (viMap A b w)
    _ ≤ (1 / 2 : ℝ) * q 0 / (t + 1 : ℝ) := hdiv
    _ = (1 / (2 * (t + 1 : ℝ))) * quadForm H (toBlockVec (w - wSeq x y 0)) := by
        dsimp only [q, H]
        field_simp

/-- Worst-case `O(1 / (t + 1))` ergodic convergence rate of multi-block L-GADMM under
`matG₁ ≻ 0` and `P_m ≻ 0`. -/
theorem theorem_4_1 [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ} (hϑ : ∀ i, ConvexOn ℝ Set.univ (ϑ i))
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)} (hX_conv : ∀ i, Convex ℝ (X i))
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ}
    {ρ γ : ℝ} (hρ : 0 < ρ) (hγ0 : 0 < γ) (hγ2 : γ < 2)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ}
    (hG₁ : (matG₁ A ρ P).PosDef) (hPm : (P (Fin.last r)).PosDef)
    {x : ℕ → UVar r J} {y : ℕ → (L → ℝ)}
    (ht : IsLGADMMTraj ϑ X A b ρ γ P x y) :
    ∀ t : ℕ, ∀ w ∈ viConstraintSet X,
      totalObj ϑ (ergodicIter A b ρ x y t).1 - totalObj ϑ w.1 +
          wPairing (ergodicIter A b ρ x y t - w) (viMap A b w) ≤
        (1 / (2 * (t + 1 : ℝ))) * quadForm (matH A ρ γ P) (toBlockVec (w - wSeq x y 0)) :=
  theorem_4_1_of_posSemidef hϑ hX_conv hρ hγ0 hγ2 hG₁.posSemidef hPm.posSemidef ht

/-- Uniform compact-set ergodic `O(1 / t)` bound and `ε`-iteration complexity on
`G ⊆ viConstraintSet X`. -/
theorem theorem_4_1_eps_complexity [∀ i, Fintype (J i)] [Fintype L]
    {ϑ : (i : Fin (r + 1)) → (J i → ℝ) → ℝ} (hϑ : ∀ i, ConvexOn ℝ Set.univ (ϑ i))
    {X : (i : Fin (r + 1)) → Set (J i → ℝ)} (hX_conv : ∀ i, Convex ℝ (X i))
    {A : (i : Fin (r + 1)) → Matrix L (J i) ℝ} {b : L → ℝ}
    {ρ γ : ℝ} (hρ : 0 < ρ) (hγ0 : 0 < γ) (hγ2 : γ < 2)
    {P : (i : Fin (r + 1)) → Matrix (J i) (J i) ℝ}
    (hG₁ : (matG₁ A ρ P).PosDef) (hPm : (P (Fin.last r)).PosDef)
    {x : ℕ → UVar r J} {y : ℕ → (L → ℝ)}
    (ht : IsLGADMMTraj ϑ X A b ρ γ P x y)
    {G : Set (WVar r J L)} (hG_sub : G ⊆ viConstraintSet X) (hG_comp : IsCompact G) :
    let g : ℝ :=
      sSup ((fun w ↦ Real.sqrt (quadForm (matH A ρ γ P) (toBlockVec (w - wSeq x y 0)))) '' G)
    (∀ t : ℕ, ∀ w ∈ G,
      totalObj ϑ (ergodicIter A b ρ x y t).1 - totalObj ϑ w.1 +
        wPairing (ergodicIter A b ρ x y t - w) (viMap A b w) ≤ g ^ 2 / (2 * (t + 1 : ℝ))) ∧
    (∀ t : ℕ,
      sSup ((fun w ↦
        totalObj ϑ (ergodicIter A b ρ x y t).1 - totalObj ϑ w.1 +
          wPairing (ergodicIter A b ρ x y t - w) (viMap A b w)) '' G) ≤
        g ^ 2 / (2 * (t + 1 : ℝ))) ∧
    (∀ t : ℕ, 0 < t →
      sSup ((fun w ↦
        totalObj ϑ (ergodicIter A b ρ x y t).1 - totalObj ϑ w.1 +
          wPairing (ergodicIter A b ρ x y t - w) (viMap A b w)) '' G) ≤
        g ^ 2 / (2 * (t : ℝ))) ∧
    (∀ ε : ℝ, 0 < ε → ∀ t : ℕ, g ^ 2 / (2 * ε) ≤ (t : ℝ) →
      ∀ w ∈ G,
        totalObj ϑ (ergodicIter A b ρ x y t).1 - totalObj ϑ w.1 +
          wPairing (ergodicIter A b ρ x y t - w) (viMap A b w) ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ t : ℕ, (t : ℝ) < g ^ 2 / (2 * ε) + 1 ∧
      ∀ w ∈ G,
        totalObj ϑ (ergodicIter A b ρ x y t).1 - totalObj ϑ w.1 +
          wPairing (ergodicIter A b ρ x y t - w) (viMap A b w) ≤ ε) := by
  intro g
  have hP : ∀ i : Fin (r + 1), (P i).IsSymm := fun i ↦
    Fin.lastCases hPm.isHermitian.isSymm
      (fun j ↦ (posDef_diag_of_matG₁_posDef hG₁ j).isHermitian.isSymm) i
  have hH_pos : (matH A ρ γ P).PosDef := matH_posDef A hρ hγ0 hγ2 hP hG₁ (Or.inl hPm)
  let rFn : WVar r J L → ℝ :=
    fun w ↦ Real.sqrt (quadForm (matH A ρ γ P) (toBlockVec (w - wSeq x y 0)))
  have hcont_tbv : Continuous (toBlockVec : WVar r J L → (WIdx r J L → ℝ)) :=
    (toBlockVec : WVar r J L ≃ₗ[ℝ] _).toLinearMap.continuous_of_finiteDimensional
  have hcont_r : Continuous rFn :=
    Real.continuous_sqrt.comp
      ((continuous_quadForm _).comp (hcont_tbv.comp (continuous_id.sub continuous_const)))
  have hbdd_r : BddAbove (rFn '' G) := (hG_comp.image hcont_r).bddAbove
  have hquad_le : ∀ w ∈ G, quadForm (matH A ρ γ P) (toBlockVec (w - wSeq x y 0)) ≤ g ^ 2 := by
    intro w hwG
    have hnn : 0 ≤ quadForm (matH A ρ γ P) (toBlockVec (w - wSeq x y 0)) :=
      quadForm_nonneg_of_posSemidef hH_pos.posSemidef _
    have hr_le : rFn w ≤ g := le_csSup hbdd_r ⟨w, hwG, rfl⟩
    have hsq : (rFn w) ^ 2 ≤ g ^ 2 :=
      sq_le_sq' (by linarith [Real.sqrt_nonneg (quadForm (matH A ρ γ P)
        (toBlockVec (w - wSeq x y 0)))]) hr_le
    dsimp only [rFn] at hsq
    rwa [Real.sq_sqrt hnn] at hsq
  have hpt : ∀ t : ℕ, ∀ w ∈ G,
      totalObj ϑ (ergodicIter A b ρ x y t).1 - totalObj ϑ w.1 +
        wPairing (ergodicIter A b ρ x y t - w) (viMap A b w) ≤ g ^ 2 / (2 * (t + 1 : ℝ)) := by
    intro t w hwG
    have h41 := theorem_4_1 hϑ hX_conv hρ hγ0 hγ2 hG₁ hPm ht t w (hG_sub hwG)
    have hcoeff : 0 ≤ (1 / (2 * (t + 1 : ℝ))) := by positivity
    calc totalObj ϑ (ergodicIter A b ρ x y t).1 - totalObj ϑ w.1 +
          wPairing (ergodicIter A b ρ x y t - w) (viMap A b w)
      _ ≤ (1 / (2 * (t + 1 : ℝ))) * quadForm (matH A ρ γ P) (toBlockVec (w - wSeq x y 0)) := h41
      _ ≤ (1 / (2 * (t + 1 : ℝ))) * g ^ 2 := mul_le_mul_of_nonneg_left (hquad_le w hwG) hcoeff
      _ = g ^ 2 / (2 * (t + 1 : ℝ)) := by ring
  have hsup1 : ∀ t : ℕ,
      sSup ((fun w ↦
        totalObj ϑ (ergodicIter A b ρ x y t).1 - totalObj ϑ w.1 +
          wPairing (ergodicIter A b ρ x y t - w) (viMap A b w)) '' G) ≤
        g ^ 2 / (2 * (t + 1 : ℝ)) := by
    intro t
    by_cases hne : G.Nonempty
    · refine csSup_le (hne.image _) ?_
      rintro y ⟨w, hwG, rfl⟩
      exact hpt t w hwG
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp only [hne, Set.image_empty, Real.sSup_empty]
      positivity
  have hsup2 : ∀ t : ℕ, 0 < t →
      sSup ((fun w ↦
        totalObj ϑ (ergodicIter A b ρ x y t).1 - totalObj ϑ w.1 +
          wPairing (ergodicIter A b ρ x y t - w) (viMap A b w)) '' G) ≤
        g ^ 2 / (2 * (t : ℝ)) := by
    intro t ht0
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht0
    have hle : g ^ 2 / (2 * (t + 1 : ℝ)) ≤ g ^ 2 / (2 * (t : ℝ)) :=
      div_le_div_of_nonneg_left (sq_nonneg g) (by positivity) (by linarith)
    exact (hsup1 t).trans hle
  have heps : ∀ ε : ℝ, 0 < ε → ∀ t : ℕ, g ^ 2 / (2 * ε) ≤ (t : ℝ) →
      ∀ w ∈ G,
        totalObj ϑ (ergodicIter A b ρ x y t).1 - totalObj ϑ w.1 +
          wPairing (ergodicIter A b ρ x y t - w) (viMap A b w) ≤ ε := by
    intro ε hε t htle w hwG
    have h1 := hpt t w hwG
    have ht1_pos : (0 : ℝ) < (t + 1 : ℝ) := by positivity
    have hbound : g ^ 2 / (2 * (t + 1 : ℝ)) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      have hmul : g ^ 2 ≤ (t : ℝ) * (2 * ε) :=
        (div_le_iff₀ (show (0 : ℝ) < 2 * ε by positivity)).mp htle
      nlinarith
    exact h1.trans hbound
  refine ⟨hpt, hsup1, hsup2, heps, fun ε hε ↦ ?_⟩
  refine ⟨Nat.ceil (g ^ 2 / (2 * ε)), ?_, heps ε hε _ (Nat.le_ceil _)⟩
  exact Nat.ceil_lt_add_one (by positivity)

end ErgodicRate

end

end Papers.arxiv_2204_08273
