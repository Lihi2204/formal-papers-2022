module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omri Dalin, Ron Ofir, Eyal Bar Shalom,
   Alexander Ovseevich, Francesco Bullo, Michael Margaliot, "Verifying $k$-Contraction without
   Computing $k$-Compounds", arXiv:2209.01046, https://arxiv.org/abs/2209.01046. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01046.AdditiveCompound
public import Papers.arxiv_2209_01046.LogNormBasics

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Matrix Measures of Additive Compounds and Averaging Monotonicity

This module formalizes the closed-form $\ell^1$, $\ell^2$, and $\ell^\infty$ logarithmic norms of
$k$-additive compound matrices (Muldowney's formulas) and the monotonicity inequality for scaled
normalized compound logarithmic norms $\frac{1}{k}\mu_{p,T^{(k)}}(A^{[k]})$ together with its
tightness example and contraction-order consequences, all proved under standard Lean axioms.

## Main results

* `symmPart`, `sortedEigenvalues`: symmetric part $\frac{1}{2}(A + A^\top)$ and nonincreasingly
  ordered eigenvalues of a real symmetric matrix.
* `lpLogNorm_one_addCompound`, `lpLogNorm_two_addCompound`, `lpLogNorm_top_addCompound`,
  `prop_k_add_meas`: closed-form formulas for $\mu_1(A^{[k]})$, $\mu_2(A^{[k]})$, and
  $\mu_\infty(A^{[k]})$.
* `avg_antitone_step`, `avg_antitone_le`: prefix-average monotonicity for nonincreasing sequences.
* `lpLogNorm_one_addCompound_avg_le`, `lpLogNorm_two_addCompound_avg_le`,
  `lpLogNorm_top_addCompound_avg_le`, `scaledLpLogNorm_one_addCompound_avg_le`,
  `scaledLpLogNorm_two_addCompound_avg_le`, `scaledLpLogNorm_top_addCompound_avg_le`,
  `prop_meas_ub`: monotonicity of $\frac{1}{k}\mu_{p,T^{(k)}}(A^{[k]})$ for $p \in \{1, 2, \infty\}$
  and $1 \le \ell \le k \le n$.
* `scaledLpLogNorm_addCompound_le_mul`: the $\ell = 1$ bound
  $\mu_{p,T^{(k)}}(A^{[k]}) \le k\,\mu_{p,T}(A)$.
* `scaledLpLogNorm_multCompound_addCompound_one`, `example_meas_ub_equality`: equality attainment
  for $A = I_n$.
* `isInfinitesimalKContracting_of_le`, `trace_neg_of_isInfinitesimalKContracting`,
  `lpLogNorm_neg_pos_of_trace_neg`, `shiftedLogNorm_succ_le_of_trace_neg`: contraction-order
  monotonicity and trace consequences.
-/

public section

namespace Papers.arxiv_2209_01046

open scoped ENNReal Matrix

/-! ### Symmetric part and sorted eigenvalues -/

/-- Symmetric part `(1 / 2) • (A + Aᵀ)` of a real square matrix `A`. -/
noncomputable def symmPart {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

/-- Definitional equation for `symmPart`. -/
theorem symmPart_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    symmPart A = (1 / 2 : ℝ) • (A + Aᵀ) := by rfl

/-- Entrywise formula for `symmPart`. -/
@[simp]
theorem symmPart_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    symmPart A i j = (1 / 2 : ℝ) * (A i j + A j i) := by rfl

/-- The symmetric part `(1 / 2) • (A + Aᵀ)` is Hermitian. -/
theorem isHermitian_symmPart {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (symmPart A).IsHermitian := by
  rw [symmPart_def, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

/-- The `k`-additive compound commutes with taking the symmetric part. -/
theorem addCompound_symmPart (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    addCompound k (symmPart A) = symmPart (addCompound k A) := by
  rw [symmPart_def, symmPart_def, addCompound_smul, addCompound_add, addCompound_transpose]

/-- Eigenvalues of a real Hermitian `n × n` matrix `S` sorted in nonincreasing order,
indexed by `Fin n`. -/
noncomputable def sortedEigenvalues {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsHermitian) : Fin n → ℝ :=
  fun i ↦ hS.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

/-- Definitional equation for `sortedEigenvalues`. -/
theorem sortedEigenvalues_def {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) :
    sortedEigenvalues hS =
      fun i ↦ hS.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by rfl

/-- Pointwise evaluation of `sortedEigenvalues`. -/
@[simp]
theorem sortedEigenvalues_apply {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian)
    (i : Fin n) :
    sortedEigenvalues hS i = hS.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by rfl

/-- `sortedEigenvalues hS` is nonincreasing (`Antitone`). -/
theorem sortedEigenvalues_antitone {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsHermitian) : Antitone (sortedEigenvalues hS) := by
  intro i j hij
  exact hS.eigenvalues₀_antitone hij

/-- The multiset of `sortedEigenvalues hS` equals the multiset of `hS.eigenvalues`. -/
theorem map_sortedEigenvalues_eq_map_eigenvalues {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsHermitian) :
    Finset.univ.val.map (sortedEigenvalues hS) = Finset.univ.val.map hS.eigenvalues := by
  have h1 := hS.roots_charpoly_eq_eigenvalues
  have h2 := hS.roots_charpoly_eq_eigenvalues₀
  have h0 : Finset.univ.val.map hS.eigenvalues = Finset.univ.val.map hS.eigenvalues₀ := by
    simpa using h1.symm.trans h2
  rw [h0]
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  have hmap : Finset.univ.val.map (sortedEigenvalues hS) =
      (Finset.univ.val.map e).map hS.eigenvalues₀ := by
    rw [Multiset.map_map]
    rfl
  rw [hmap]
  congr 1
  change (Finset.univ.map e.toEmbedding).val = Finset.univ.val
  rw [Finset.map_univ_equiv]

/-! ### Closed-form $\ell^1$, $\ell^2$, and $\ell^\infty$ logarithmic norms of `addCompound` -/

/-- Closed-form $\ell^1$ logarithmic norm of the `k`-additive compound matrix `A^{[k]}`
(Muldowney). -/
theorem lpLogNorm_one_addCompound {k n : ℕ} (hk : k ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.lpLogNorm 1 (addCompound k A) =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.choose_pos hk⟩⟩)
        (fun i : Fin (n.choose k) ↦
          ∑ r : Fin k,
            (A (lexEmbEquiv k n i r) (lexEmbEquiv k n i r) +
              ∑ j ∈ Finset.univ \ Finset.image (lexEmbEquiv k n i) Finset.univ,
                |A j (lexEmbEquiv k n i r)|)) := by
  have : Nonempty (Fin (n.choose k)) := ⟨⟨0, Nat.choose_pos hk⟩⟩
  rw [lpLogNorm_one_eq_sup']
  congr 1
  funext i
  rw [addCompound_apply_diag, sum_abs_addCompound_offDiag_col, ← Finset.sum_add_distrib]

/-- Closed-form $\ell^\infty$ logarithmic norm of the `k`-additive compound matrix `A^{[k]}`
(Muldowney). -/
theorem lpLogNorm_top_addCompound {k n : ℕ} (hk : k ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.lpLogNorm ∞ (addCompound k A) =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.choose_pos hk⟩⟩)
        (fun i : Fin (n.choose k) ↦
          ∑ r : Fin k,
            (A (lexEmbEquiv k n i r) (lexEmbEquiv k n i r) +
              ∑ j ∈ Finset.univ \ Finset.image (lexEmbEquiv k n i) Finset.univ,
                |A (lexEmbEquiv k n i r) j|)) := by
  have : Nonempty (Fin (n.choose k)) := ⟨⟨0, Nat.choose_pos hk⟩⟩
  rw [Matrix.lpLogNorm_top_eq_sup']
  congr 1
  funext i
  rw [addCompound_apply_diag, sum_abs_addCompound_offDiag_row, ← Finset.sum_add_distrib]

private lemma lpLogNorm_two_eq_lpLogNorm_two_symmPart {n : ℕ} [Nonempty (Fin n)]
    (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.lpLogNorm 2 A = Matrix.lpLogNorm 2 (symmPart A) := by
  have hquad : ∀ v : Fin n → ℝ, v ⬝ᵥ (symmPart A *ᵥ v) = v ⬝ᵥ (A *ᵥ v) := fun v ↦ by
    have hT : v ⬝ᵥ (Aᵀ *ᵥ v) = v ⬝ᵥ (A *ᵥ v) := by
      calc v ⬝ᵥ (Aᵀ *ᵥ v)
          = (Aᵀ *ᵥ v) ⬝ᵥ v := dotProduct_comm _ _
        _ = (v ᵥ* A) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
        _ = v ⬝ᵥ (A *ᵥ v) := by rw [← Matrix.dotProduct_mulVec]
    rw [symmPart_def, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, hT,
      smul_eq_mul]
    ring
  refine le_antisymm ?_ ?_
  · rw [lpLogNorm_two_le_iff]
    intro v
    rw [← hquad v]
    exact (lpLogNorm_two_le_iff (symmPart A) _).mp le_rfl v
  · rw [lpLogNorm_two_le_iff]
    intro v
    rw [hquad v]
    exact (lpLogNorm_two_le_iff A _).mp le_rfl v

private lemma lpLogNorm_two_eq_maxEigenvalue {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {H : Matrix m m ℝ} (hH : H.IsHermitian) :
    Matrix.lpLogNorm 2 H = hH.maxEigenvalue := by
  refine le_antisymm ?_ ?_
  · rw [lpLogNorm_two_le_iff]
    intro v
    exact hH.dotProduct_le_maxEigenvalue_mul v
  · obtain ⟨i, hi⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
    rw [← hi]
    let v : m → ℝ := ⇑(hH.eigenvectorBasis i)
    have hv_norm : v ⬝ᵥ v = 1 := by
      have h1 : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
      have hsq : ‖hH.eigenvectorBasis i‖ ^ 2 = v ⬝ᵥ v := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [v, sq]
      rw [← hsq, h1, one_pow]
    have hmul : H *ᵥ v = (hH.eigenvalues i) • v := hH.mulVec_eigenvectorBasis i
    have hle := (lpLogNorm_two_le_iff H (Matrix.lpLogNorm 2 H)).mp le_rfl v
    rw [hmul, dotProduct_smul, smul_eq_mul, hv_norm, mul_one, mul_one] at hle
    exact hle

private lemma castLE_le_orderEmb {k n : ℕ} (hk : k ≤ n) (e : Fin k ↪o Fin n) (r : Fin k) :
    Fin.castLE hk r ≤ e r := by
  cases k with
  | zero => exact Fin.elim0 r
  | succ m =>
    induction r using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ r ih =>
      have hlt : e r.castSucc < e r.succ := e.strictMono Fin.castSucc_lt_succ
      have hval : (r.castSucc : ℕ) ≤ (e r.castSucc : ℕ) := ih
      have hlt_val : (e r.castSucc : ℕ) < (e r.succ : ℕ) := hlt
      exact Nat.succ_le_of_lt (lt_of_le_of_lt hval hlt_val)

private lemma sum_finset_le_sum_prefix_of_antitone {k n : ℕ} (hk : k ≤ n) {a : Fin n → ℝ}
    (ha : Antitone a) {T : Finset (Fin n)} (hT : T.card = k) :
    ∑ x ∈ T, a x ≤ ∑ r : Fin k, a (Fin.castLE hk r) := by
  let e : Fin k ↪o Fin n := T.orderEmbOfFin hT
  have hsum : ∑ x ∈ T, a x = ∑ r : Fin k, a (e r) := by
    have himg : Finset.image e Finset.univ = T := by
      ext x
      simp [e]
    rw [← himg, Finset.sum_image (fun x _ y _ h ↦ e.injective h)]
  rw [hsum]
  refine Finset.sum_le_sum fun r _ ↦ ha (castLE_le_orderEmb hk e r)

/-- Closed-form $\ell^2$ logarithmic norm of the `k`-additive compound matrix `A^{[k]}`
(Muldowney): the sum of the `k` largest eigenvalues of `(1 / 2) • (A + Aᵀ)`. -/
theorem lpLogNorm_two_addCompound {k n : ℕ} (hk : k ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.lpLogNorm 2 (addCompound k A) =
      ∑ r : Fin k, sortedEigenvalues (isHermitian_symmPart A) (Fin.castLE hk r) := by
  have : Nonempty (Fin (n.choose k)) := ⟨⟨0, Nat.choose_pos hk⟩⟩
  let hS : (symmPart A).IsHermitian := isHermitian_symmPart A
  let hSk : (addCompound k (symmPart A)).IsHermitian := isHermitian_addCompound (k := k) hS
  rw [lpLogNorm_two_eq_lpLogNorm_two_symmPart, ← addCompound_symmPart,
    lpLogNorm_two_eq_maxEigenvalue hSk]
  let σ : Equiv.Perm (Fin n) :=
    (finCongr (Fintype.card_fin n).symm).trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
  have hσ : ∀ x : Fin n, hS.eigenvalues (σ x) = sortedEigenvalues hS x := fun x ↦ by
    change hS.eigenvalues
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
        (Fin.cast (Fintype.card_fin n).symm x)) = sortedEigenvalues hS x
    rw [hS.eigenvalues_apply_equivOfCardEq, sortedEigenvalues_apply]
  have heig := eigenvalues_addCompound_isHermitian (k := k) hS
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi⟩ := hSk.isGreatest_range_eigenvalues_maxEigenvalue.1
    have hmem : hSk.eigenvalues i ∈
        Finset.univ.val.map
          (fun j : Fin (n.choose k) ↦ ∑ r : Fin k, hS.eigenvalues (lexEmbEquiv k n j r)) := by
      rw [← heig]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    rcases Multiset.mem_map.mp hmem with ⟨j, _, hj⟩
    rw [← hi, ← hj]
    let T : Finset (Fin n) := Finset.univ.image (fun r : Fin k ↦ σ.symm (lexEmbEquiv k n j r))
    have hTinj : Function.Injective (fun r : Fin k ↦ σ.symm (lexEmbEquiv k n j r)) :=
      σ.symm.injective.comp (lexEmbEquiv k n j).injective
    have hTcard : T.card = k := by
      rw [Finset.card_image_of_injective _ hTinj, Finset.card_univ, Fintype.card_fin]
    have hsumT : ∑ r : Fin k, hS.eigenvalues (lexEmbEquiv k n j r) =
        ∑ x ∈ T, sortedEigenvalues hS x := by
      rw [Finset.sum_image (fun a _ b _ h ↦ hTinj h)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← hσ, Equiv.apply_symm_apply]
    rw [hsumT]
    exact sum_finset_le_sum_prefix_of_antitone hk (sortedEigenvalues_antitone hS) hTcard
  · let T₀ : Finset (Fin n) := Finset.univ.image (fun r : Fin k ↦ σ (Fin.castLE hk r))
    have hT₀inj : Function.Injective (fun r : Fin k ↦ σ (Fin.castLE hk r)) :=
      σ.injective.comp (Fin.castLE_injective hk)
    have hT₀card : T₀.card = k := by
      rw [Finset.card_image_of_injective _ hT₀inj, Finset.card_univ, Fintype.card_fin]
    let j₀ : Fin (n.choose k) := (lexEmbEquiv k n).symm (T₀.orderEmbOfFin hT₀card)
    have himg₀ : Finset.image (lexEmbEquiv k n j₀) Finset.univ = T₀ := by
      have h1 : lexEmbEquiv k n j₀ = T₀.orderEmbOfFin hT₀card := Equiv.apply_symm_apply _ _
      rw [h1]
      ext x
      simp
    have hsum₀ : ∑ r : Fin k, hS.eigenvalues (lexEmbEquiv k n j₀ r) =
        ∑ r : Fin k, sortedEigenvalues hS (Fin.castLE hk r) := by
      rw [← Finset.sum_image (f := hS.eigenvalues)
        (fun a _ b _ h ↦ (lexEmbEquiv k n j₀).injective h), himg₀,
        Finset.sum_image (fun a _ b _ h ↦ hT₀inj h)]
      refine Finset.sum_congr rfl fun r _ ↦ hσ (Fin.castLE hk r)
    have hmem : (∑ r : Fin k, sortedEigenvalues hS (Fin.castLE hk r)) ∈
        Finset.univ.val.map hSk.eigenvalues := by
      rw [heig, ← hsum₀]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ j₀)
    rcases Multiset.mem_map.mp hmem with ⟨i, _, hi⟩
    rw [← hi]
    exact hSk.eigenvalues_le_maxEigenvalue i

/-- Combined closed-form $\ell^1$, $\ell^2$, and $\ell^\infty$ logarithmic norms of the
`k`-additive compound matrix `A^{[k]}` (Muldowney). -/
theorem prop_k_add_meas {k n : ℕ} (hk : k ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.lpLogNorm 1 (addCompound k A) =
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.choose_pos hk⟩⟩)
          (fun i : Fin (n.choose k) ↦
            ∑ r : Fin k,
              (A (lexEmbEquiv k n i r) (lexEmbEquiv k n i r) +
                ∑ j ∈ Finset.univ \ Finset.image (lexEmbEquiv k n i) Finset.univ,
                  |A j (lexEmbEquiv k n i r)|)) ∧
      Matrix.lpLogNorm 2 (addCompound k A) =
        ∑ r : Fin k, sortedEigenvalues (isHermitian_symmPart A) (Fin.castLE hk r) ∧
      Matrix.lpLogNorm ∞ (addCompound k A) =
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.choose_pos hk⟩⟩)
          (fun i : Fin (n.choose k) ↦
            ∑ r : Fin k,
              (A (lexEmbEquiv k n i r) (lexEmbEquiv k n i r) +
                ∑ j ∈ Finset.univ \ Finset.image (lexEmbEquiv k n i) Finset.univ,
                  |A (lexEmbEquiv k n i r) j|)) :=
  ⟨lpLogNorm_one_addCompound hk A, lpLogNorm_two_addCompound hk A,
    lpLogNorm_top_addCompound hk A⟩

/-! ### Prefix-average monotonicity for nonincreasing sequences -/

/-- One-step prefix-average monotonicity for a nonincreasing sequence `a : Fin n → ℝ`:
`(1 / k) ∑_{i < k} a_i - (1 / (k + 1)) ∑_{i < k + 1} a_i ≥ (a_{k - 1} - a_k) / (k + 1) ≥ 0`. -/
theorem avg_antitone_step {k n : ℕ} {a : Fin n → ℝ} (ha : Antitone a)
    (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) :
    0 ≤ (a ⟨k - 1, by omega⟩ - a ⟨k, by omega⟩) / ((k + 1 : ℕ) : ℝ) ∧
      (a ⟨k - 1, by omega⟩ - a ⟨k, by omega⟩) / ((k + 1 : ℕ) : ℝ) ≤
        (1 / (k : ℝ)) * (∑ i : Fin k, a (Fin.castLE (by omega) i)) -
          (1 / ((k + 1 : ℕ) : ℝ)) * (∑ i : Fin (k + 1), a (Fin.castLE hkn i)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hstep_nonneg : 0 ≤ a ⟨k - 1, by omega⟩ - a ⟨k, by omega⟩ :=
    sub_nonneg.mpr (ha (by change k - 1 ≤ k; omega))
  refine ⟨div_nonneg hstep_nonneg hk1_pos.le, ?_⟩
  set S : ℝ := ∑ i : Fin k, a (Fin.castLE (by omega) i)
  have hsum_succ : ∑ i : Fin (k + 1), a (Fin.castLE hkn i) = S + a ⟨k, by omega⟩ := by
    rw [Fin.sum_univ_castSucc]
    rfl
  have hS_ge : (k : ℝ) * a ⟨k - 1, by omega⟩ ≤ S := by
    calc (k : ℝ) * a ⟨k - 1, by omega⟩
        = ∑ _i : Fin k, a ⟨k - 1, by omega⟩ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin k, a (Fin.castLE (by omega) i) := by
          refine Finset.sum_le_sum fun i _ ↦ ha ?_
          change i.val ≤ k - 1
          omega
  rw [hsum_succ]
  have hdiff :
      (1 / (k : ℝ)) * S - (1 / ((k + 1 : ℕ) : ℝ)) * (S + a ⟨k, by omega⟩) =
        (S - (k : ℝ) * a ⟨k, by omega⟩) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := hk1_pos.ne'
    push_cast at hk1_ne ⊢
    field_simp [hk_ne, hk1_ne]
    ring
  rw [hdiff]
  have hnum : (k : ℝ) * (a ⟨k - 1, by omega⟩ - a ⟨k, by omega⟩) ≤
      S - (k : ℝ) * a ⟨k, by omega⟩ := by linarith
  have hdiv := div_le_div_of_nonneg_right hnum (mul_pos hk_pos hk1_pos).le
  have hcancel :
      (k : ℝ) * (a ⟨k - 1, by omega⟩ - a ⟨k, by omega⟩) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) =
        (a ⟨k - 1, by omega⟩ - a ⟨k, by omega⟩) / ((k + 1 : ℕ) : ℝ) :=
    mul_div_mul_left _ _ hk_pos.ne'
  rwa [hcancel] at hdiv

/-- Prefix-average monotonicity for a nonincreasing sequence `a : Fin n → ℝ`:
for `1 ≤ ℓ ≤ k ≤ n`, `(1 / k) ∑_{i < k} a_i ≤ (1 / ℓ) ∑_{i < ℓ} a_i`. -/
theorem avg_antitone_le {k ℓ n : ℕ} {a : Fin n → ℝ} (ha : Antitone a)
    (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hkn : k ≤ n) :
    (1 / (k : ℝ)) * (∑ i : Fin k, a (Fin.castLE hkn i)) ≤
      (1 / (ℓ : ℝ)) * (∑ i : Fin ℓ, a (Fin.castLE (hℓk.trans hkn) i)) := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hml : ℓ = m + 1
    · subst hml
      exact le_rfl
    · have hℓm : ℓ ≤ m := by omega
      have h1m : 1 ≤ m := hℓ.trans hℓm
      have hstep := avg_antitone_step ha h1m hkn
      have hstep_le :
          (1 / ((m + 1 : ℕ) : ℝ)) * (∑ i : Fin (m + 1), a (Fin.castLE hkn i)) ≤
            (1 / (m : ℝ)) * (∑ i : Fin m, a (Fin.castLE (by omega) i)) := by
        linarith [hstep.1, hstep.2]
      exact hstep_le.trans (ih hℓm (by omega))

/-! ### Monotonicity of normalized compound logarithmic norms -/

/-- Monotonicity of the unscaled normalized $\ell^2$ compound logarithmic norm:
`(1 / k) μ_2(A^{[k]}) ≤ (1 / ℓ) μ_2(A^{[ℓ]})` for `1 ≤ ℓ ≤ k ≤ n`. -/
theorem lpLogNorm_two_addCompound_avg_le {k ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (1 / (k : ℝ)) * Matrix.lpLogNorm 2 (addCompound k A) ≤
      (1 / (ℓ : ℝ)) * Matrix.lpLogNorm 2 (addCompound ℓ A) := by
  rw [lpLogNorm_two_addCompound hkn A, lpLogNorm_two_addCompound (hℓk.trans hkn) A]
  exact avg_antitone_le (sortedEigenvalues_antitone (isHermitian_symmPart A)) hℓ hℓk hkn

/-- Monotonicity of the unscaled normalized $\ell^1$ compound logarithmic norm:
`(1 / k) μ_1(A^{[k]}) ≤ (1 / ℓ) μ_1(A^{[ℓ]})` for `1 ≤ ℓ ≤ k ≤ n`. -/
theorem lpLogNorm_one_addCompound_avg_le {k ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (1 / (k : ℝ)) * Matrix.lpLogNorm 1 (addCompound k A) ≤
      (1 / (ℓ : ℝ)) * Matrix.lpLogNorm 1 (addCompound ℓ A) := by
  have hℓn : ℓ ≤ n := hℓk.trans hkn
  have hne_k : (Finset.univ : Finset (Fin (n.choose k))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.choose_pos hkn⟩⟩
  have hne_ℓ : (Finset.univ : Finset (Fin (n.choose ℓ))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.choose_pos hℓn⟩⟩
  rw [lpLogNorm_one_addCompound hkn A, lpLogNorm_one_addCompound hℓn A]
  let score {m : ℕ} (α : Fin m ↪o Fin n) (x : Fin n) : ℝ :=
    A x x + ∑ j ∈ Finset.univ \ Finset.image α Finset.univ, |A j x|
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne_k
    (fun i : Fin (n.choose k) ↦ ∑ r : Fin k, score (lexEmbEquiv k n i) (lexEmbEquiv k n i r))
  change (1 / (k : ℝ)) * Finset.univ.sup' hne_k
      (fun i : Fin (n.choose k) ↦ ∑ r : Fin k, score (lexEmbEquiv k n i) (lexEmbEquiv k n i r)) ≤
    (1 / (ℓ : ℝ)) * Finset.univ.sup' hne_ℓ
      (fun j : Fin (n.choose ℓ) ↦ ∑ r : Fin ℓ, score (lexEmbEquiv ℓ n j) (lexEmbEquiv ℓ n j r))
  rw [hi₀]
  let β : Fin k ↪o Fin n := lexEmbEquiv k n i₀
  let f : Fin k → ℝ := fun r ↦ score β (β r)
  let τ : Equiv.Perm (Fin k) := Tuple.sortDesc f
  have hf_sum : ∑ r : Fin k, f r = ∑ r : Fin k, (f ∘ τ) r :=
    (Equiv.sum_comp τ f).symm
  have havg : (1 / (k : ℝ)) * (∑ r : Fin k, (f ∘ τ) r) ≤
      (1 / (ℓ : ℝ)) * (∑ r : Fin ℓ, (f ∘ τ) (Fin.castLE hℓk r)) := by
    simpa using avg_antitone_le (a := f ∘ τ) (Tuple.antitone_sortDesc f) hℓ hℓk le_rfl
  let Sγ : Finset (Fin n) := Finset.univ.image (fun r : Fin ℓ ↦ β (τ (Fin.castLE hℓk r)))
  have hSγ_inj : Function.Injective (fun r : Fin ℓ ↦ β (τ (Fin.castLE hℓk r))) :=
    β.injective.comp (τ.injective.comp (Fin.castLE_injective hℓk))
  have hSγ_card : Sγ.card = ℓ := by
    rw [Finset.card_image_of_injective _ hSγ_inj, Finset.card_univ, Fintype.card_fin]
  let j₀ : Fin (n.choose ℓ) := (lexEmbEquiv ℓ n).symm (Sγ.orderEmbOfFin hSγ_card)
  let γ : Fin ℓ ↪o Fin n := lexEmbEquiv ℓ n j₀
  have hγ_img : Finset.image γ Finset.univ = Sγ := by
    have h1 : γ = Sγ.orderEmbOfFin hSγ_card := Equiv.apply_symm_apply _ _
    rw [h1]
    ext x
    simp
  have hγ_sub_β : Finset.image γ Finset.univ ⊆ Finset.image β Finset.univ := by
    rw [hγ_img]
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
    exact Finset.mem_image_of_mem β (Finset.mem_univ _)
  have hscore_le : ∀ x : Fin n, score β x ≤ score γ x := fun x ↦ by
    dsimp only [score]
    refine add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)) _
    exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hγ_sub_β
  have htop_le : ∑ r : Fin ℓ, (f ∘ τ) (Fin.castLE hℓk r) ≤
      ∑ r : Fin ℓ, score γ (γ r) := by
    have h1 : ∑ r : Fin ℓ, (f ∘ τ) (Fin.castLE hℓk r) = ∑ x ∈ Sγ, score β x := by
      rw [Finset.sum_image (fun a _ b _ h ↦ hSγ_inj h)]
      rfl
    have h2 : ∑ r : Fin ℓ, score γ (γ r) = ∑ x ∈ Sγ, score γ x := by
      rw [← hγ_img, Finset.sum_image (fun a _ b _ h ↦ γ.injective h)]
    rw [h1, h2]
    exact Finset.sum_le_sum fun x _ ↦ hscore_le x
  have hsup_le : ∑ r : Fin ℓ, score γ (γ r) ≤
      Finset.univ.sup' hne_ℓ
        (fun j : Fin (n.choose ℓ) ↦
          ∑ r : Fin ℓ, score (lexEmbEquiv ℓ n j) (lexEmbEquiv ℓ n j r)) :=
    Finset.le_sup' (f := fun j : Fin (n.choose ℓ) ↦
      ∑ r : Fin ℓ, score (lexEmbEquiv ℓ n j) (lexEmbEquiv ℓ n j r)) (Finset.mem_univ j₀)
  have hℓ_pos : (0 : ℝ) ≤ 1 / (ℓ : ℝ) := by positivity
  calc (1 / (k : ℝ)) * (∑ r : Fin k, f r)
      = (1 / (k : ℝ)) * (∑ r : Fin k, (f ∘ τ) r) := by rw [hf_sum]
    _ ≤ (1 / (ℓ : ℝ)) * (∑ r : Fin ℓ, (f ∘ τ) (Fin.castLE hℓk r)) := havg
    _ ≤ (1 / (ℓ : ℝ)) * (∑ r : Fin ℓ, score γ (γ r)) := mul_le_mul_of_nonneg_left htop_le hℓ_pos
    _ ≤ (1 / (ℓ : ℝ)) * Finset.univ.sup' hne_ℓ
          (fun j : Fin (n.choose ℓ) ↦
            ∑ r : Fin ℓ, score (lexEmbEquiv ℓ n j) (lexEmbEquiv ℓ n j r)) :=
        mul_le_mul_of_nonneg_left hsup_le hℓ_pos

/-- Monotonicity of the unscaled normalized $\ell^\infty$ compound logarithmic norm:
`(1 / k) μ_∞(A^{[k]}) ≤ (1 / ℓ) μ_∞(A^{[ℓ]})` for `1 ≤ ℓ ≤ k ≤ n`. -/
theorem lpLogNorm_top_addCompound_avg_le {k ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (1 / (k : ℝ)) * Matrix.lpLogNorm ∞ (addCompound k A) ≤
      (1 / (ℓ : ℝ)) * Matrix.lpLogNorm ∞ (addCompound ℓ A) := by
  have hpq : (∞ : ℝ≥0∞).HolderConjugate 1 := by
    rw [ENNReal.holderConjugate_iff]
    simp
  rw [lpLogNorm_eq_transpose hpq, lpLogNorm_eq_transpose hpq, ← addCompound_transpose,
    ← addCompound_transpose]
  exact lpLogNorm_one_addCompound_avg_le hℓ hℓk hkn Aᵀ

/-- Similarity reduction for scaled compound logarithmic norms:
`μ_{p, T^{(k)}}(A^{[k]}) = μ_p((T A T⁻¹)^{[k]})` for invertible `T`. -/
theorem scaledLpLogNorm_multCompound_addCompound (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) (A : Matrix (Fin n) (Fin n) ℝ) :
    scaledLpLogNorm p (multCompound k T) (addCompound k A) =
      Matrix.lpLogNorm p (addCompound k (T * A * T⁻¹)) := by
  rw [scaledLpLogNorm_def, ← addCompound_conj k hT A]

/-- Monotonicity of the scaled normalized $\ell^1$ compound logarithmic norm. -/
theorem scaledLpLogNorm_one_addCompound_avg_le {k ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hkn : k ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) (A : Matrix (Fin n) (Fin n) ℝ) :
    (1 / (k : ℝ)) * scaledLpLogNorm 1 (multCompound k T) (addCompound k A) ≤
      (1 / (ℓ : ℝ)) * scaledLpLogNorm 1 (multCompound ℓ T) (addCompound ℓ A) := by
  rw [scaledLpLogNorm_multCompound_addCompound 1 k hT A,
    scaledLpLogNorm_multCompound_addCompound 1 ℓ hT A]
  exact lpLogNorm_one_addCompound_avg_le hℓ hℓk hkn (T * A * T⁻¹)

/-- Monotonicity of the scaled normalized $\ell^2$ compound logarithmic norm. -/
theorem scaledLpLogNorm_two_addCompound_avg_le {k ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hkn : k ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) (A : Matrix (Fin n) (Fin n) ℝ) :
    (1 / (k : ℝ)) * scaledLpLogNorm 2 (multCompound k T) (addCompound k A) ≤
      (1 / (ℓ : ℝ)) * scaledLpLogNorm 2 (multCompound ℓ T) (addCompound ℓ A) := by
  rw [scaledLpLogNorm_multCompound_addCompound 2 k hT A,
    scaledLpLogNorm_multCompound_addCompound 2 ℓ hT A]
  exact lpLogNorm_two_addCompound_avg_le hℓ hℓk hkn (T * A * T⁻¹)

/-- Monotonicity of the scaled normalized $\ell^\infty$ compound logarithmic norm. -/
theorem scaledLpLogNorm_top_addCompound_avg_le {k ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hkn : k ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) (A : Matrix (Fin n) (Fin n) ℝ) :
    (1 / (k : ℝ)) * scaledLpLogNorm ∞ (multCompound k T) (addCompound k A) ≤
      (1 / (ℓ : ℝ)) * scaledLpLogNorm ∞ (multCompound ℓ T) (addCompound ℓ A) := by
  rw [scaledLpLogNorm_multCompound_addCompound ∞ k hT A,
    scaledLpLogNorm_multCompound_addCompound ∞ ℓ hT A]
  exact lpLogNorm_top_addCompound_avg_le hℓ hℓk hkn (T * A * T⁻¹)

/-- Monotonicity of the scaled normalized compound logarithmic norm for `p ∈ {1, 2, ∞}`:
`(1 / k) μ_{p, T^{(k)}}(A^{[k]}) ≤ (1 / ℓ) μ_{p, T^{(ℓ)}}(A^{[ℓ]})` whenever `1 ≤ ℓ ≤ k ≤ n`
and `T` is invertible. -/
theorem prop_meas_ub {k ℓ n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p = 1 ∨ p = 2 ∨ p = ∞) (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hkn : k ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) (A : Matrix (Fin n) (Fin n) ℝ) :
    (1 / (k : ℝ)) * scaledLpLogNorm p (multCompound k T) (addCompound k A) ≤
      (1 / (ℓ : ℝ)) * scaledLpLogNorm p (multCompound ℓ T) (addCompound ℓ A) := by
  rcases hp with rfl | rfl | rfl
  · exact scaledLpLogNorm_one_addCompound_avg_le hℓ hℓk hkn hT A
  · exact scaledLpLogNorm_two_addCompound_avg_le hℓ hℓk hkn hT A
  · exact scaledLpLogNorm_top_addCompound_avg_le hℓ hℓk hkn hT A

/-! ### First-order identification and the `ℓ = 1` specialization -/

private lemma norm_withLp_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ι ≃ κ) (x : WithLp p (κ → ℝ)) :
    ‖WithLp.toLp p (fun i ↦ x.ofLp (f i))‖ = ‖x‖ := by
  by_cases htop : p = ∞
  · subst htop
    rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    exact Equiv.iSup_comp (g := fun j ↦ ‖x.ofLp j‖) f
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one Fact.out).ne' htop
    rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
    congr 1
    exact Equiv.sum_comp f (fun j ↦ ‖x.ofLp j‖ ^ p.toReal)

private lemma norm_toLpCLM_reindex_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : ι ≃ κ) (B : Matrix ι ι ℝ) :
    ‖Matrix.toLpCLM p (Matrix.reindex f f B)‖ ≤ ‖Matrix.toLpCLM p B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let y : WithLp p (ι → ℝ) := WithLp.toLp p fun i ↦ x.ofLp (f i)
  have hy_norm : ‖y‖ = ‖x‖ := norm_withLp_comp_equiv p f x
  have hvec : Matrix.toLpCLM p (Matrix.reindex f f B) x =
      WithLp.toLp p fun j ↦ (Matrix.toLpCLM p B y).ofLp (f.symm j) := by
    ext j
    simp only [Matrix.toLpCLM_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Matrix.reindex_apply, Matrix.submatrix_apply, y]
    simpa [Equiv.symm_apply_apply] using
      (Equiv.sum_comp f (fun k : κ ↦ B (f.symm j) (f.symm k) * x.ofLp k)).symm
  rw [hvec, norm_withLp_comp_equiv p f.symm, ← hy_norm]
  exact ContinuousLinearMap.le_opNorm _ y

private lemma norm_toLpCLM_reindex {m m' : Type*} [Fintype m] [Fintype m'] [DecidableEq m]
    [DecidableEq m'] (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : m ≃ m') (M : Matrix m m ℝ) :
    ‖Matrix.toLpCLM p (Matrix.reindex e e M)‖ = ‖Matrix.toLpCLM p M‖ := by
  refine le_antisymm (norm_toLpCLM_reindex_le p e M) ?_
  have hback := norm_toLpCLM_reindex_le p e.symm (Matrix.reindex e e M)
  have hsimp : Matrix.reindex e.symm e.symm (Matrix.reindex e e M) = M := by
    ext i j
    simp [Matrix.reindex_apply]
  rwa [hsimp] at hback

/-- Reindexing a square matrix by an index equivalence preserves its `ℓ^p` logarithmic norm. -/
theorem lpLogNorm_reindex {m m' : Type*} [Fintype m] [Fintype m'] [DecidableEq m] [DecidableEq m']
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : m ≃ m') (M : Matrix m m ℝ) :
    Matrix.lpLogNorm p (Matrix.reindex e e M) = Matrix.lpLogNorm p M := by
  rw [Matrix.lpLogNorm_def, Matrix.lpLogNorm_def,
    ContinuousLinearMap.logNorm_eq_sInf, ContinuousLinearMap.logNorm_eq_sInf]
  have hone : ‖(1 : WithLp p (m' → ℝ) →L[ℝ] WithLp p (m' → ℝ))‖ =
      ‖(1 : WithLp p (m → ℝ) →L[ℝ] WithLp p (m → ℝ))‖ := by
    have h1 : Matrix.reindex e e (1 : Matrix m m ℝ) = 1 := by
      ext i j
      simp [Matrix.reindex_apply, Matrix.one_apply]
    rw [← Matrix.toLpCLM_one (p := p), ← Matrix.toLpCLM_one (p := p), ← h1,
      norm_toLpCLM_reindex p e]
  have hnorm : ∀ h : ℝ,
      ‖(1 : WithLp p (m' → ℝ) →L[ℝ] WithLp p (m' → ℝ)) +
          h • Matrix.toLpCLM p (Matrix.reindex e e M)‖ =
        ‖(1 : WithLp p (m → ℝ) →L[ℝ] WithLp p (m → ℝ)) + h • Matrix.toLpCLM p M‖ := fun h ↦ by
    have hmat : (1 : Matrix m' m' ℝ) + h • Matrix.reindex e e M =
        Matrix.reindex e e ((1 : Matrix m m ℝ) + h • M) := by
      ext i j
      simp [Matrix.reindex_apply, Matrix.one_apply]
    rw [← Matrix.toLpCLM_one, ← Matrix.toLpCLM_smul, ← Matrix.toLpCLM_add, hmat,
      norm_toLpCLM_reindex p e, Matrix.toLpCLM_add, Matrix.toLpCLM_one, Matrix.toLpCLM_smul]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_Ioi]
  constructor <;> rintro ⟨h, hh, rfl⟩ <;> exact ⟨h, hh, by rw [hnorm h, hone]⟩

/-- First-order scaled compound logarithmic norm equals the original scaled logarithmic norm:
`μ_{p, T^{(1)}}(A^{[1]}) = μ_{p, T}(A)`. -/
theorem scaledLpLogNorm_one_order (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) (A : Matrix (Fin n) (Fin n) ℝ) :
    scaledLpLogNorm p (multCompound 1 T) (addCompound 1 A) = scaledLpLogNorm p T A := by
  rw [scaledLpLogNorm_multCompound_addCompound p 1 hT A, addCompound_one_order,
    lpLogNorm_reindex, scaledLpLogNorm_def]

/-- The `ℓ = 1` specialization of compound logarithmic norm monotonicity:
`μ_{p, T^{(k)}}(A^{[k]}) ≤ k * μ_{p, T}(A)` for `p ∈ {1, 2, ∞}` and `1 ≤ k ≤ n`. -/
theorem scaledLpLogNorm_addCompound_le_mul {k n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p = 1 ∨ p = 2 ∨ p = ∞) (hk : 1 ≤ k) (hkn : k ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) (A : Matrix (Fin n) (Fin n) ℝ) :
    scaledLpLogNorm p (multCompound k T) (addCompound k A) ≤ (k : ℝ) * scaledLpLogNorm p T A := by
  have h := prop_meas_ub hp le_rfl hk hkn hT A
  rw [scaledLpLogNorm_one_order p hT A] at h
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul := mul_le_mul_of_nonneg_left h hk_pos.le
  simp only [Nat.cast_one, div_one, one_mul] at hmul
  have hcancel : (k : ℝ) * (1 / (k : ℝ) * scaledLpLogNorm p (multCompound k T) (addCompound k A)) =
      scaledLpLogNorm p (multCompound k T) (addCompound k A) := by
    field_simp [hk_pos.ne']
  rwa [hcancel] at hmul

/-! ### Equality attainment for the identity matrix and contraction-order remarks -/

/-- For the identity matrix `A = 1`, `μ_{p, T^{(k)}}(1^{[k]}) = k` for every `p ≥ 1`,
`k ≤ n`, and invertible `T`. -/
theorem scaledLpLogNorm_multCompound_addCompound_one {k n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hk : k ≤ n) {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) :
    scaledLpLogNorm p (multCompound k T) (addCompound k (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (k : ℝ) := by
  have : Nonempty (Fin (n.choose k)) := ⟨⟨0, Nat.choose_pos hk⟩⟩
  rw [scaledLpLogNorm_multCompound_addCompound p k hT, Matrix.mul_one,
    Matrix.mul_nonsing_inv T hT, addCompound_one, lpLogNorm_smul_one]

/-- Sharpness example: for `A = 1`, equality holds in the normalized compound logarithmic norm
inequality for every `1 ≤ ℓ ≤ k ≤ n`, `p ≥ 1`, and invertible `T`. -/
theorem example_meas_ub_equality {k ℓ n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hkn : k ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) :
    (1 / (k : ℝ)) *
        scaledLpLogNorm p (multCompound k T) (addCompound k (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (1 / (ℓ : ℝ)) *
        scaledLpLogNorm p (multCompound ℓ T) (addCompound ℓ (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [scaledLpLogNorm_multCompound_addCompound_one p hkn hT,
    scaledLpLogNorm_multCompound_addCompound_one p (hℓk.trans hkn) hT]
  field_simp [hk_ne, hℓ_ne]

/-- Infinitesimal `ℓ`-contraction with rate `η` with respect to `μ_{p, T^{(ℓ)}}` (`p ∈ {1, 2, ∞}`)
implies infinitesimal `k`-contraction with rate `(k / ℓ) * η` with respect to `μ_{p, T^{(k)}}`
for every `ℓ ≤ k ≤ n`. -/
theorem isInfinitesimalKContracting_of_le {k ℓ n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p = 1 ∨ p = 2 ∨ p = ∞) (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hkn : k ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det)
    {J : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {Ω : Set (Fin n → ℝ)} {η : ℝ}
    (hcont : IsInfinitesimalKContracting ℓ (scaledLpLogNorm p (multCompound ℓ T)) J Ω η) :
    IsInfinitesimalKContracting k (scaledLpLogNorm p (multCompound k T)) J Ω
      (((k : ℝ) / (ℓ : ℝ)) * η) := by
  rw [isInfinitesimalKContracting_iff] at hcont ⊢
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨mul_pos (div_pos hk_pos hℓ_pos) hcont.1, fun t ht x hx ↦ ?_⟩
  have hle := prop_meas_ub hp hℓ hℓk hkn hT (J t x)
  have hrate := hcont.2 t ht x hx
  have hmul := mul_le_mul_of_nonneg_left hle hk_pos.le
  have hcancel :
      (k : ℝ) * (1 / (k : ℝ) * scaledLpLogNorm p (multCompound k T) (addCompound k (J t x))) =
        scaledLpLogNorm p (multCompound k T) (addCompound k (J t x)) := by
    field_simp [hk_pos.ne']
  rw [hcancel] at hmul
  calc scaledLpLogNorm p (multCompound k T) (addCompound k (J t x))
      ≤ (k : ℝ) * (1 / (ℓ : ℝ) * scaledLpLogNorm p (multCompound ℓ T) (addCompound ℓ (J t x))) :=
        hmul
    _ = ((k : ℝ) / (ℓ : ℝ)) * scaledLpLogNorm p (multCompound ℓ T) (addCompound ℓ (J t x)) := by
        ring
    _ ≤ ((k : ℝ) / (ℓ : ℝ)) * (-η) := mul_le_mul_of_nonneg_left hrate (div_pos hk_pos hℓ_pos).le
    _ = -(((k : ℝ) / (ℓ : ℝ)) * η) := by ring

/-- If a system satisfies infinitesimal `k`-contraction with respect to `μ_p` (`p ∈ {1, 2, ∞}`),
then its Jacobian has strictly negative trace on `[0, ∞) × Ω`. -/
theorem trace_neg_of_isInfinitesimalKContracting {k n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p = 1 ∨ p = 2 ∨ p = ∞) (hk : 1 ≤ k) (hkn : k ≤ n)
    {J : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {Ω : Set (Fin n → ℝ)} {η : ℝ}
    (hcont : IsInfinitesimalKContracting k (Matrix.lpLogNorm p) J Ω η) :
    ∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω, (J t x).trace < 0 := by
  have : Nonempty (Fin (n.choose n)) := ⟨⟨0, Nat.choose_pos le_rfl⟩⟩
  have hT : IsUnit (1 : Matrix (Fin n) (Fin n) ℝ).det := by simp
  have hcont1 : IsInfinitesimalKContracting k
      (scaledLpLogNorm p (multCompound k (1 : Matrix (Fin n) (Fin n) ℝ))) J Ω η := by
    rw [isInfinitesimalKContracting_iff] at hcont ⊢
    refine ⟨hcont.1, fun t ht x hx ↦ ?_⟩
    simpa [multCompound_one, scaledLpLogNorm_one] using hcont.2 t ht x hx
  have hcontn := isInfinitesimalKContracting_of_le hp hk hkn le_rfl hT hcont1
  rw [isInfinitesimalKContracting_iff] at hcontn
  intro t ht x hx
  have hle := hcontn.2 t ht x hx
  rw [multCompound_one, scaledLpLogNorm_one, addCompound_self, lpLogNorm_smul_one] at hle
  linarith [hcontn.1]

/-- If `A` has strictly negative trace, then `μ_p(-A) > 0` for `p ∈ {1, 2, ∞}` when `1 ≤ n`. -/
theorem lpLogNorm_neg_pos_of_trace_neg {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p = 1 ∨ p = 2 ∨ p = ∞) (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (htr : A.trace < 0) :
    0 < Matrix.lpLogNorm p (-A) := by
  have : Nonempty (Fin (n.choose n)) := ⟨⟨0, Nat.choose_pos le_rfl⟩⟩
  have hT : IsUnit (1 : Matrix (Fin n) (Fin n) ℝ).det := by simp
  have hle := scaledLpLogNorm_addCompound_le_mul hp hn le_rfl hT (-A)
  rw [multCompound_one, scaledLpLogNorm_one, scaledLpLogNorm_one, addCompound_self,
    Matrix.trace_neg, lpLogNorm_smul_one] at hle
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  nlinarith

/-- When `A` has strictly negative trace and `q = conjExp p ∈ {1, 2, ∞}` (equivalently
`p ∈ {1, 2, ∞}`), the unscaled shifted logarithmic norm `τ_{p,k}(A)` is nonincreasing in `k`. -/
theorem shiftedLogNorm_succ_le_of_trace_neg {k n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p = 1 ∨ p = 2 ∨ p = ∞) (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (htr : A.trace < 0) :
    shiftedLogNorm p (k + 1) 1 A ≤ shiftedLogNorm p k 1 A := by
  have : Fact (1 ≤ conjExp p) := ⟨one_le_conjExp Fact.out⟩
  have hq : conjExp p = 1 ∨ conjExp p = 2 ∨ conjExp p = ∞ := by
    rcases hp with rfl | rfl | rfl
    · exact Or.inr (Or.inr conjExp_one)
    · exact Or.inr (Or.inl conjExp_two)
    · exact Or.inl conjExp_top
  have hpos : 0 < Matrix.lpLogNorm (conjExp p) (-A) :=
    lpLogNorm_neg_pos_of_trace_neg hq hn htr
  rw [shiftedLogNorm_def, shiftedLogNorm_def, scaledLpLogNorm_one]
  have hsub : ((n - (k + 1) : ℕ) : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le_sub_left (Nat.le_succ k) n
  nlinarith

end Papers.arxiv_2209_01046
