module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charo I. del Genio, Sergio Faci-Lázaro,
   Jesús Gómez-Gardeñes, Stefano Boccaletti, "Mean-field nature of synchronization stability in
   networks with multiple interaction layers", arXiv:2203.01673 (v1),
   https://arxiv.org/abs/2203.01673. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01673.Model
public import Papers.arxiv_2203_01673.MeanField
import Mathlib.Tactic.NormNum

/-!
# Pairwise Product Reduction and Mean-Field Master Stability Equations

Formalizes the pairwise product table, the first-order truncation
(`O(\varepsilon^2)` error bound), the algebraic reduction of the mean-field double sum
(`\eqref{MFMSF}`), the sorted-eigenvalue absolute-difference Master Stability Equations
(`\eqref{MFsync}`), the commuting-layer limit, and a concrete $N = 3$ connected 2-layer Rössler
network witness of del Genio et al. (`arXiv:2203.01673v1`).

## Main declarations

- `meanFieldGamma_entry_mul` & `meanFieldPairFirstOrder`: Pairwise product table
  and first-order truncation.
- `meanFieldGamma_entry_mul_sub_firstOrder`: Exact $O(\varepsilon^2)$ truncation error bound.
- `meanFieldInnerSum_eq_split`: Exact single-sum reduction (`\eqref{MFMSF}`).
- `meanFieldInnerSum_eq_abs_of_monotone` & `meanFieldMasterStability_eq_abs`: Sorted-eigenvalue
  absolute-difference Master Stability Equations (`\eqref{MFsync}`).
- `meanFieldMasterStability_eq_commuting_of_zero_dist`: Commuting-layer specialization.
- `exists_nondegenerate_multilayer_rossler_meanField`: Concrete $N = 3$ connected 2-layer
  Rössler network witness.

## Source correspondence

- `QIsynch.tex`, Results ("Mean-field theory", lines 297–351, Eqs.
  , `\eqref{MFMSF}`, and `\eqref{MFsync}`) and Methods ("Layer dynamics",
  lines 524–540).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2203_01673

open Matrix Finset PaperLib

public section

/-- Exact pairwise product table for $\Gamma^{(\alpha),\mathrm{MF}}_{r,k}
\Gamma^{(\alpha),\mathrm{MF}}_{r,j}$ (`Eq. `, lines 314–323) for transverse
indices $j, r, k > 0$. -/
theorem meanFieldGamma_entry_mul {N : ℕ} (ε : ℝ) {j r k : Fin N}
    (hj : 0 < j.val) (hr : 0 < r.val) (hk : 0 < k.val) :
    meanFieldGamma ε r k * meanFieldGamma ε r j =
      if r = k ∧ r = j then 1
      else if (r = k ∧ r.val < j.val) ∨ (r.val < k.val ∧ r = j) then -ε
      else if (r = k ∧ j.val < r.val) ∨ (k.val < r.val ∧ r = j) then ε
      else if (r.val < k.val ∧ r.val < j.val) ∨ (k.val < r.val ∧ j.val < r.val) then ε ^ 2
      else -ε ^ 2 := by
  simp only [meanFieldGamma_apply]
  by_cases hrk : r = k <;> by_cases hrj : r = j
  · subst hrk; subst hrj; simp
  · subst hrk
    have hne : r.val ≠ j.val := fun hv ↦ hrj (Fin.ext hv)
    by_cases hlt : r.val < j.val
    · simp [hrj, hlt, hr]
    · have hgt : j.val < r.val := by omega
      simp [hrj, hlt, hgt, hj]
  · subst hrj
    have hne : r.val ≠ k.val := fun hv ↦ hrk (Fin.ext hv)
    by_cases hlt : r.val < k.val
    · simp [hrk, hlt, hr]
    · have hgt : k.val < r.val := by omega
      simp [hrk, hlt, hgt, hk]
  · have hnek : r.val ≠ k.val := fun hv ↦ hrk (Fin.ext hv)
    have hnej : r.val ≠ j.val := fun hv ↦ hrj (Fin.ext hv)
    by_cases h1 : r.val < k.val <;> by_cases h2 : r.val < j.val
    · simp [hrk, hrj, h1, h2, hr]; ring
    · have h2' : j.val < r.val := by omega
      have hnk : ¬ k.val < r.val := by omega
      simp [hrk, hrj, h1, h2, h2', hnk, hr, hj]; ring
    · have h1' : k.val < r.val := by omega
      have hnj : ¬ j.val < r.val := by omega
      simp [hrk, hrj, h1, h1', h2, hnj, hk, hr]; ring
    · have h1' : k.val < r.val := by omega
      have h2' : j.val < r.val := by omega
      simp [hrk, hrj, h1, h1', h2, h2', hk, hj]; ring

/-- First-order truncation of $\Gamma^{(\alpha),\mathrm{MF}}_{r,k}
\Gamma^{(\alpha),\mathrm{MF}}_{r,j}$ obtained by retaining $O(1)$ and $O(\varepsilon)$ terms
and neglecting $O(\varepsilon^2)$ terms (`Results: Mean-field theory`, lines 314–323). -/
def meanFieldPairFirstOrder {N : ℕ} (ε : ℝ) (r k j : Fin N) : ℝ :=
  if r = k ∧ r = j then 1
  else if (r = k ∧ r.val < j.val) ∨ (r.val < k.val ∧ r = j) then -ε
  else if (r = k ∧ j.val < r.val) ∨ (k.val < r.val ∧ r = j) then ε
  else 0

lemma meanFieldPairFirstOrder_def {N : ℕ} (ε : ℝ) (r k j : Fin N) :
    meanFieldPairFirstOrder ε r k j =
      if r = k ∧ r = j then 1
      else if (r = k ∧ r.val < j.val) ∨ (r.val < k.val ∧ r = j) then -ε
      else if (r = k ∧ j.val < r.val) ∨ (k.val < r.val ∧ r = j) then ε
      else 0 := by
  rfl

/-- Error bound $|\Gamma^{\mathrm{MF}}_{r,k}\Gamma^{\mathrm{MF}}_{r,j} -
[\Gamma^{\mathrm{MF}}_{r,k}\Gamma^{\mathrm{MF}}_{r,j}]_{O(\varepsilon)}| \le \varepsilon^2$
for all transverse indices $j, r, k > 0$. -/
theorem meanFieldGamma_entry_mul_sub_firstOrder {N : ℕ} (ε : ℝ) {j r k : Fin N}
    (hj : 0 < j.val) (hr : 0 < r.val) (hk : 0 < k.val) :
    |meanFieldGamma ε r k * meanFieldGamma ε r j - meanFieldPairFirstOrder ε r k j| ≤ ε ^ 2 := by
  rw [meanFieldGamma_entry_mul ε hj hr hk, meanFieldPairFirstOrder_def]
  split_ifs
  · simpa using sq_nonneg ε
  · simpa using sq_nonneg ε
  · simpa using sq_nonneg ε
  · simp [abs_of_nonneg (sq_nonneg ε)]
  · simp [abs_of_nonneg (sq_nonneg ε)]

/-- Exact algebraic reduction of the mean-field double sum (`Eq. \eqref{MFMSF}`, lines 326–332):
for any transverse mode $j > 0$, eigenvalues $\lambda_r$, and vectors $v_k$,
$\sum_{k \neq 0} \sum_{r \neq 0} \lambda_r
[\Gamma^{\mathrm{MF}}_{r,k}\Gamma^{\mathrm{MF}}_{r,j}]_{O(\varepsilon)} v_k =
\lambda_j v_j + \sum_{0 < k < j} \varepsilon (\lambda_j - \lambda_k) v_k +
\sum_{j < k} \varepsilon (\lambda_k - \lambda_j) v_k$. -/
theorem meanFieldInnerSum_eq_split {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ε : ℝ) (lam : Fin N → ℝ) (v : Fin N → E) {j : Fin N} (hj : 0 < j.val) :
    (∑ k : Fin N, ∑ r : Fin N,
      if k.val ≠ 0 ∧ r.val ≠ 0 then (lam r * meanFieldPairFirstOrder ε r k j) • v k else 0) =
      lam j • v j +
        (∑ k : Fin N, if 0 < k.val ∧ k.val < j.val then (ε * (lam j - lam k)) • v k else 0) +
        (∑ k : Fin N, if j.val < k.val then (ε * (lam k - lam j)) • v k else 0) := by
  have hj0 : j.val ≠ 0 := by omega
  have hinner : ∀ k : Fin N,
      (∑ r : Fin N,
        if k.val ≠ 0 ∧ r.val ≠ 0 then (lam r * meanFieldPairFirstOrder ε r k j) • v k else 0) =
      if k = j then lam j • v j
      else if 0 < k.val ∧ k.val < j.val then (ε * (lam j - lam k)) • v k
      else if j.val < k.val then (ε * (lam k - lam j)) • v k
      else 0 := by
    intro k
    by_cases hk0 : k.val = 0
    · have hkj : k ≠ j := fun h ↦ hj0 (h ▸ hk0)
      simp [hk0, hkj]
    · by_cases hkj : k = j
      · subst hkj
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have hrest :
            (∑ r ∈ Finset.univ.erase k,
              if k.val ≠ 0 ∧ r.val ≠ 0 then (lam r * meanFieldPairFirstOrder ε r k k) • v k
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hrk : r ≠ k := Finset.ne_of_mem_erase hr
          simp [meanFieldPairFirstOrder, hrk]
        rw [hrest, add_zero]
        simp [hj0, meanFieldPairFirstOrder]
      · have hne : k.val ≠ j.val := fun hv ↦ hkj (Fin.ext hv)
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hkj h),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hkj, Finset.mem_univ j⟩)]
        have hrest :
            (∑ r ∈ (Finset.univ.erase k).erase j,
              if k.val ≠ 0 ∧ r.val ≠ 0 then (lam r * meanFieldPairFirstOrder ε r k j) • v k
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hrj : r ≠ j := Finset.ne_of_mem_erase hr
          have hrk : r ≠ k := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
          simp [meanFieldPairFirstOrder, hrk, hrj]
        rw [hrest, add_zero]
        by_cases hlt : k.val < j.val
        · have hpos : 0 < k.val := by omega
          have hngt : ¬ j.val < k.val := by omega
          have hp1 : meanFieldPairFirstOrder ε k k j = -ε := by
            simp [meanFieldPairFirstOrder, hkj, hlt]
          have hp2 : meanFieldPairFirstOrder ε j k j = ε := by
            simp [meanFieldPairFirstOrder, Ne.symm hkj, hlt, hngt]
          simp only [hk0, hj0, ne_eq, not_false_eq_true, and_self, ↓reduceIte, hpos, hlt, hp1, hp2]
          rw [← add_smul]
          congr 1
          ring
        · have hgt : j.val < k.val := by omega
          have hnlt : ¬ (0 < k.val ∧ k.val < j.val) := fun h ↦ hlt h.2
          have hp1 : meanFieldPairFirstOrder ε k k j = ε := by
            simp [meanFieldPairFirstOrder, hkj, hlt, hgt]
          have hp2 : meanFieldPairFirstOrder ε j k j = -ε := by
            simp [meanFieldPairFirstOrder, Ne.symm hkj, hgt]
          simp only [hk0, hj0, ne_eq, not_false_eq_true, and_self, ↓reduceIte, hnlt, hgt, hp1, hp2]
          rw [← add_smul]
          congr 1
          ring
  simp_rw [hinner]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), add_assoc]
  congr 1
  have hsplit : ∀ k ∈ Finset.univ.erase j,
      (if k = j then lam j • v j
        else if 0 < k.val ∧ k.val < j.val then (ε * (lam j - lam k)) • v k
        else if j.val < k.val then (ε * (lam k - lam j)) • v k
        else 0) =
      (if 0 < k.val ∧ k.val < j.val then (ε * (lam j - lam k)) • v k else 0) +
      (if j.val < k.val then (ε * (lam k - lam j)) • v k else 0) := by
    intro k hk
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    simp only [hkj, ↓reduceIte]
    by_cases hlt : 0 < k.val ∧ k.val < j.val
    · have hgt : ¬ j.val < k.val := by omega
      simp only [hlt, hgt, ↓reduceIte, add_zero]
    · simp only [hlt, ↓reduceIte, zero_add]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp

/-- Sorted-eigenvalue reduction (`Eq. \eqref{MFsync}`, lines 346–351): when $\lambda_0 \le \lambda_1
\le \dotsb \le \lambda_{N-1}$, the mean-field inner sum collapses into the single absolute-value
sum $\lambda_j v_j + \sum_{k \neq 0} \varepsilon |\lambda_j - \lambda_k| v_k$. -/
theorem meanFieldInnerSum_eq_abs_of_monotone {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ε : ℝ) {lam : Fin N → ℝ} (hmono : Monotone lam) (v : Fin N → E)
    {j : Fin N} (hj : 0 < j.val) :
    (∑ k : Fin N, ∑ r : Fin N,
      if k.val ≠ 0 ∧ r.val ≠ 0 then (lam r * meanFieldPairFirstOrder ε r k j) • v k else 0) =
      lam j • v j + ∑ k : Fin N, if k.val ≠ 0 then (ε * |lam j - lam k|) • v k else 0 := by
  rw [meanFieldInnerSum_eq_split ε lam v hj, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk0 : k.val = 0
  · simp [hk0]
  · have hkpos : 0 < k.val := by omega
    by_cases hkj : k = j
    · subst hkj
      simp [hk0]
    · have hne : k.val ≠ j.val := fun hv ↦ hkj (Fin.ext hv)
      by_cases hlt : k.val < j.val
      · have hgt : ¬ j.val < k.val := by omega
        have hle : lam k ≤ lam j := hmono (Fin.le_iff_val_le_val.mpr hlt.le)
        simp only [hk0, ne_eq, not_false_eq_true, hkpos, hlt, and_self, hgt, ↓reduceIte, add_zero,
          abs_of_nonneg (sub_nonneg.mpr hle)]
      · have hgt : j.val < k.val := by omega
        have hnlt : ¬ (0 < k.val ∧ k.val < j.val) := fun h ↦ hlt h.2
        have hle : lam j ≤ lam k := hmono (Fin.le_iff_val_le_val.mpr hgt.le)
        simp only [hk0, ne_eq, not_false_eq_true, hnlt, hgt, ↓reduceIte, zero_add,
          abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]

/-- Complete Mean-Field Master Stability Theorem (`Eq. \eqref{MFsync}`, lines 346–351):
for non-decreasing Laplacian eigenvalues $\lambda^{(\alpha)}_0 \le \dotsb \le
\lambda^{(\alpha)}_{N-1}$, replacing $\Gamma^{(\alpha)}_{r,k}\Gamma^{(\alpha)}_{r,j}$ in
Eq. `\eqref{maineq}` by its first-order mean-field truncation yields Eq. `\eqref{MFsync}`. -/
theorem meanFieldMasterStability_eq_abs {N M m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ)) (H : Fin (M + 1) → (Fin m → ℝ) → (Fin m → ℝ))
    (σ : Fin (M + 1) → ℝ) (V : Fin (M + 1) → Matrix (Fin N) (Fin N) ℝ)
    (lam : Fin (M + 1) → Fin N → ℝ) (hmono : ∀ α : Fin M, Monotone (lam α.succ))
    (s : Fin m → ℝ) (eta : Fin N → Fin m → ℝ) {j : Fin N} (hj : 0 < j.val) :
    (fderiv ℝ F s - (σ 0 * lam 0 j) • fderiv ℝ (H 0) s) (eta j) -
      ∑ α : Fin M, σ α.succ • ∑ k : Fin N, ∑ r : Fin N,
        (if k.val ≠ 0 ∧ r.val ≠ 0 then
          (lam α.succ r *
            meanFieldPairFirstOrder
              (meanFieldAngle (N := N) (dynamicalDistance (V α.succ) (V 0))) r k j) •
            fderiv ℝ (H α.succ) s (eta k)
        else 0) =
      (fderiv ℝ F s (eta j) -
        ∑ α : Fin (M + 1), (σ α * lam α j) • fderiv ℝ (H α) s (eta j)) -
        ∑ α : Fin M, (meanFieldAngle (N := N) (dynamicalDistance (V α.succ) (V 0)) * σ α.succ) •
          ∑ k : Fin N, if k.val ≠ 0 then
            |lam α.succ j - lam α.succ k| • fderiv ℝ (H α.succ) s (eta k)
          else 0 := by
  have hlayer : ∀ α : Fin M,
      σ α.succ • ∑ k : Fin N, ∑ r : Fin N,
        (if k.val ≠ 0 ∧ r.val ≠ 0 then
          (lam α.succ r *
            meanFieldPairFirstOrder
              (meanFieldAngle (N := N) (dynamicalDistance (V α.succ) (V 0))) r k j) •
            fderiv ℝ (H α.succ) s (eta k)
        else 0) =
      (σ α.succ * lam α.succ j) • fderiv ℝ (H α.succ) s (eta j) +
        (meanFieldAngle (N := N) (dynamicalDistance (V α.succ) (V 0)) * σ α.succ) •
          ∑ k : Fin N, if k.val ≠ 0 then
            |lam α.succ j - lam α.succ k| • fderiv ℝ (H α.succ) s (eta k)
          else 0 := by
    intro α
    rw [meanFieldInnerSum_eq_abs_of_monotone
      (meanFieldAngle (N := N) (dynamicalDistance (V α.succ) (V 0)))
      (hmono α) (fun k ↦ fderiv ℝ (H α.succ) s (eta k)) hj,
      smul_add, smul_smul, Finset.smul_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · rw [smul_smul, smul_smul]
      congr 1
      ring
    · simp
  simp_rw [hlayer, Finset.sum_add_distrib, Fin.sum_univ_succ]
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply]
  abel

/-- Commuting-layers specialization: when every layer has zero dynamical distance from layer `0`
($\ell_{\alpha,0} = 0$) and $N \ge 3$, every mean-field angle $\varepsilon^{(\alpha)}$ vanishes
and Eq. `\eqref{MFsync}` reduces to the decoupled commuting-Laplacian Master Stability
Equation. -/
theorem meanFieldMasterStability_eq_commuting_of_zero_dist {N M m : ℕ} (hN3 : 3 ≤ N)
    (F : (Fin m → ℝ) → (Fin m → ℝ)) (H : Fin (M + 1) → (Fin m → ℝ) → (Fin m → ℝ))
    (σ : Fin (M + 1) → ℝ) (V : Fin (M + 1) → Matrix (Fin N) (Fin N) ℝ)
    (lam : Fin (M + 1) → Fin N → ℝ) (hmono : ∀ α : Fin M, Monotone (lam α.succ))
    (hdist : ∀ α : Fin M, dynamicalDistance (V α.succ) (V 0) = 0)
    (s : Fin m → ℝ) (eta : Fin N → Fin m → ℝ) {j : Fin N} (hj : 0 < j.val) :
    (fderiv ℝ F s - (σ 0 * lam 0 j) • fderiv ℝ (H 0) s) (eta j) -
      ∑ α : Fin M, σ α.succ • ∑ k : Fin N, ∑ r : Fin N,
        (if k.val ≠ 0 ∧ r.val ≠ 0 then
          (lam α.succ r *
            meanFieldPairFirstOrder
              (meanFieldAngle (N := N) (dynamicalDistance (V α.succ) (V 0))) r k j) •
            fderiv ℝ (H α.succ) s (eta k)
        else 0) =
      fderiv ℝ F s (eta j) -
        ∑ α : Fin (M + 1), (σ α * lam α j) • fderiv ℝ (H α) s (eta j) := by
  rw [meanFieldMasterStability_eq_abs F H σ V lam hmono s eta hj]
  have hzero : ∀ α : Fin M,
      meanFieldAngle (N := N) (dynamicalDistance (V α.succ) (V 0)) = 0 := fun α ↦ by
    rw [hdist α, meanFieldAngle_zero_iff hN3 le_rfl]
  simp [hzero]

/-- Quantitative $O(\varepsilon^2)$ truncation bound (`Eqs. `, `\eqref{MFMSF}`,
`\eqref{MFsync}`): for any normed module `E` and non-decreasing eigenvalues $\lambda_0 \le \dotsb
\le \lambda_{N-1}$, replacing the exact product
$\Gamma^{\mathrm{MF}}_{r,k}\Gamma^{\mathrm{MF}}_{r,j}$ by its first-order mean-field form incurs an
error bounded by $\varepsilon^2 \sum_{k \neq 0, r \neq 0} |\lambda_r| \|v_k\|$. -/
theorem norm_meanFieldInnerSum_sub_abs_le {N : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (ε : ℝ) {lam : Fin N → ℝ} (hmono : Monotone lam) (v : Fin N → E)
    {j : Fin N} (hj : 0 < j.val) :
    ‖(∑ k : Fin N, ∑ r : Fin N,
        if k.val ≠ 0 ∧ r.val ≠ 0 then
          (lam r * (meanFieldGamma ε r k * meanFieldGamma ε r j)) • v k
        else 0) -
      (lam j • v j + ∑ k : Fin N, if k.val ≠ 0 then (ε * |lam j - lam k|) • v k else 0)‖ ≤
      ε ^ 2 * ∑ k : Fin N, ∑ r : Fin N,
        if k.val ≠ 0 ∧ r.val ≠ 0 then |lam r| * ‖v k‖ else 0 := by
  rw [← meanFieldInnerSum_eq_abs_of_monotone ε hmono v hj, ← Finset.sum_sub_distrib]
  calc
    ‖∑ k : Fin N,
        ((∑ r : Fin N,
            if k.val ≠ 0 ∧ r.val ≠ 0 then
              (lam r * (meanFieldGamma ε r k * meanFieldGamma ε r j)) • v k
            else 0) -
          ∑ r : Fin N,
            if k.val ≠ 0 ∧ r.val ≠ 0 then
              (lam r * meanFieldPairFirstOrder ε r k j) • v k
            else 0)‖
      ≤ ∑ k : Fin N,
          ‖(∑ r : Fin N,
              if k.val ≠ 0 ∧ r.val ≠ 0 then
                (lam r * (meanFieldGamma ε r k * meanFieldGamma ε r j)) • v k
              else 0) -
            ∑ r : Fin N,
              if k.val ≠ 0 ∧ r.val ≠ 0 then
                (lam r * meanFieldPairFirstOrder ε r k j) • v k
              else 0‖ := norm_sum_le _ _
    _ ≤ ∑ k : Fin N, ∑ r : Fin N,
          (if k.val ≠ 0 ∧ r.val ≠ 0 then ε ^ 2 * (|lam r| * ‖v k‖) else 0) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
          by_cases hkr : k.val ≠ 0 ∧ r.val ≠ 0
          · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hkr)),
              ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hkr)),
              ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hkr)), ← sub_smul, ← mul_sub,
              norm_smul, Real.norm_eq_abs, abs_mul]
            have hbound :
                |meanFieldGamma ε r k * meanFieldGamma ε r j - meanFieldPairFirstOrder ε r k j| ≤
                  ε ^ 2 :=
              meanFieldGamma_entry_mul_sub_firstOrder ε hj (Nat.pos_of_ne_zero hkr.2)
                (Nat.pos_of_ne_zero hkr.1)
            calc
              |lam r| *
                  |meanFieldGamma ε r k * meanFieldGamma ε r j - meanFieldPairFirstOrder ε r k j| *
                  ‖v k‖
                ≤ |lam r| * ε ^ 2 * ‖v k‖ := by
                  gcongr
              _ = ε ^ 2 * (|lam r| * ‖v k‖) := by ring
          · simp [hkr]
    _ = ε ^ 2 * ∑ k : Fin N, ∑ r : Fin N,
          if k.val ≠ 0 ∧ r.val ≠ 0 then |lam r| * ‖v k‖ else 0 := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          split_ifs <;> ring

/-- Direct variational ODE bridge (`\eqref{maineq}` → `\eqref{MFsync}`): for any variational
perturbation `δx` along a synchronized trajectory `s(t)` and transverse mode $j > 0$, the exact
projected derivative `HasDerivAt` from `projected_variational_ode_eq` equals the mean-field
Master Stability RHS plus the exact mismatch between the actual overlap products
$\Gamma^{(\alpha)}_{r,k}\Gamma^{(\alpha)}_{r,j}$ and their first-order mean-field approximation. -/
theorem hasDerivAt_projectedMode_meanField_decomposition {N M m : ℕ} (hN : 0 < N)
    (F : (Fin m → ℝ) → (Fin m → ℝ)) (H : Fin (M + 1) → (Fin m → ℝ) → (Fin m → ℝ))
    (σ : Fin (M + 1) → ℝ) (W : Fin (M + 1) → Matrix (Fin N) (Fin N) ℝ)
    (V : Fin (M + 1) → Matrix (Fin N) (Fin N) ℝ) (lam : Fin (M + 1) → Fin N → ℝ)
    (hV : ∀ α : Fin (M + 1), IsLaplacianEigenbasis (laplacianOfWeight (W α)) (V α) (lam α))
    (hmono : ∀ α : Fin M, Monotone (lam α.succ))
    (s : ℝ → Fin m → ℝ) (δx : ℝ → Fin N → Fin m → ℝ)
    (hvar : IsVariationalPerturbation F H σ W s δx)
    {j : Fin N} (hj : 0 < j.val) (t : ℝ) :
    HasDerivAt (fun τ ↦ projectedMode (V 0) (δx τ) j)
      (((fderiv ℝ F (s t) (projectedMode (V 0) (δx t) j) -
          ∑ α : Fin (M + 1),
            (σ α * lam α j) • fderiv ℝ (H α) (s t) (projectedMode (V 0) (δx t) j)) -
        ∑ α : Fin M,
          (meanFieldAngle (N := N) (dynamicalDistance (V α.succ) (V 0)) * σ α.succ) •
            ∑ k : Fin N, if k.val ≠ 0 then
              |lam α.succ j - lam α.succ k| •
                fderiv ℝ (H α.succ) (s t) (projectedMode (V 0) (δx t) k)
            else 0) -
        ∑ α : Fin M, σ α.succ • ∑ k : Fin N, ∑ r : Fin N,
          if k.val ≠ 0 ∧ r.val ≠ 0 then
            (lam α.succ r *
              (((V α.succ)ᵀ * V 0) r k * ((V α.succ)ᵀ * V 0) r j -
                meanFieldPairFirstOrder
                  (meanFieldAngle (N := N) (dynamicalDistance (V α.succ) (V 0))) r k j)) •
              fderiv ℝ (H α.succ) (s t) (projectedMode (V 0) (δx t) k)
          else 0) t := by
  have hbase := projected_variational_ode_eq hN F H σ W V lam hV s δx hvar j t
  have hmf :=
    meanFieldMasterStability_eq_abs F H σ V lam hmono (s t) (projectedMode (V 0) (δx t)) hj
  have heq :
      ((fderiv ℝ F (s t) - (σ 0 * lam 0 j) • fderiv ℝ (H 0) (s t))
          (projectedMode (V 0) (δx t) j) -
        ∑ α : Fin M, σ α.succ • ∑ k : Fin N, ∑ r : Fin N,
          if k ≠ ⟨0, hN⟩ ∧ r ≠ ⟨0, hN⟩ then
            (lam α.succ r * ((V α.succ)ᵀ * V 0) r k * ((V α.succ)ᵀ * V 0) r j) •
              fderiv ℝ (H α.succ) (s t) (projectedMode (V 0) (δx t) k)
          else 0) =
      (((fderiv ℝ F (s t) (projectedMode (V 0) (δx t) j) -
          ∑ α : Fin (M + 1),
            (σ α * lam α j) • fderiv ℝ (H α) (s t) (projectedMode (V 0) (δx t) j)) -
        ∑ α : Fin M,
          (meanFieldAngle (N := N) (dynamicalDistance (V α.succ) (V 0)) * σ α.succ) •
            ∑ k : Fin N, if k.val ≠ 0 then
              |lam α.succ j - lam α.succ k| •
                fderiv ℝ (H α.succ) (s t) (projectedMode (V 0) (δx t) k)
            else 0) -
        ∑ α : Fin M, σ α.succ • ∑ k : Fin N, ∑ r : Fin N,
          if k.val ≠ 0 ∧ r.val ≠ 0 then
            (lam α.succ r *
              (((V α.succ)ᵀ * V 0) r k * ((V α.succ)ᵀ * V 0) r j -
                meanFieldPairFirstOrder
                  (meanFieldAngle (N := N) (dynamicalDistance (V α.succ) (V 0))) r k j)) •
              fderiv ℝ (H α.succ) (s t) (projectedMode (V 0) (δx t) k)
          else 0) := by
    rw [← hmf, sub_sub]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← smul_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hk_iff : k ≠ ⟨0, hN⟩ ↔ k.val ≠ 0 :=
      ⟨fun h hv ↦ h (Fin.ext hv), fun hv h ↦ hv (congrArg Fin.val h)⟩
    have hr_iff : r ≠ ⟨0, hN⟩ ↔ r.val ≠ 0 :=
      ⟨fun h hv ↦ h (Fin.ext hv), fun hv h ↦ hv (congrArg Fin.val h)⟩
    by_cases hkr : k.val ≠ 0 ∧ r.val ≠ 0
    · have hkr' : k ≠ ⟨0, hN⟩ ∧ r ≠ ⟨0, hN⟩ := ⟨hk_iff.mpr hkr.1, hr_iff.mpr hkr.2⟩
      rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hkr')),
        ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hkr)),
        ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hkr)), ← add_smul]
      congr 1
      ring
    · have hkr' : ¬ (k ≠ ⟨0, hN⟩ ∧ r ≠ ⟨0, hN⟩) :=
        fun h ↦ hkr ⟨hk_iff.mp h.1, hr_iff.mp h.2⟩
      rw [ite_eq_right_iff.mpr (fun hy ↦ False.elim (hkr' hy)),
        ite_eq_right_iff.mpr (fun hy ↦ False.elim (hkr hy)),
        ite_eq_right_iff.mpr (fun hy ↦ False.elim (hkr hy)), add_zero]
  exact heq ▸ hbase

private noncomputable def witnessV₀ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / Real.sqrt 3
    | 0, 1 => 1 / Real.sqrt 2
    | 0, 2 => 1 / Real.sqrt 6
    | 1, 0 => 1 / Real.sqrt 3
    | 1, 1 => -(1 / Real.sqrt 2)
    | 1, 2 => 1 / Real.sqrt 6
    | 2, 0 => 1 / Real.sqrt 3
    | 2, 1 => 0
    | 2, 2 => -(2 / Real.sqrt 6)

private noncomputable def witnessV₁ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / Real.sqrt 3
    | 0, 1 => -(2 / Real.sqrt 6)
    | 0, 2 => 0
    | 1, 0 => 1 / Real.sqrt 3
    | 1, 1 => 1 / Real.sqrt 6
    | 1, 2 => 1 / Real.sqrt 2
    | 2, 0 => 1 / Real.sqrt 3
    | 2, 1 => 1 / Real.sqrt 6
    | 2, 2 => -(1 / Real.sqrt 2)

private def witnessGraph₀ : _root_.SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

private def witnessWeight₀ (i j : Fin 3) : ℝ :=
  match i, j with
  | 0, 2 => 1 | 2, 0 => 1
  | 1, 2 => 1 | 2, 1 => 1
  | _, _ => 0

private def witnessWeight₁ (i j : Fin 3) : ℝ :=
  match i, j with
  | 0, 1 => 1 | 1, 0 => 1
  | 0, 2 => 1 | 2, 0 => 1
  | 1, 2 => 2 | 2, 1 => 2
  | _, _ => 0

private def witnessLayer₀ : SimpleGraph.WeightedGraph (Fin 3) where
  graph := witnessGraph₀
  weight := witnessWeight₀
  weight_symm u v := by fin_cases u <;> fin_cases v <;> rfl
  weight_pos_of_adj {u v} h := by
    fin_cases u <;> fin_cases v <;> simp [witnessGraph₀, witnessWeight₀] at h ⊢
  weight_eq_zero_of_not_adj {u v} h := by
    fin_cases u <;> fin_cases v <;> simp [witnessGraph₀, witnessWeight₀] at h ⊢

private def witnessLayer₁ : SimpleGraph.WeightedGraph (Fin 3) where
  graph := ⊤
  weight := witnessWeight₁
  weight_symm u v := by fin_cases u <;> fin_cases v <;> rfl
  weight_pos_of_adj {u v} h := by
    fin_cases u <;> fin_cases v <;> simp [witnessWeight₁] at h ⊢
  weight_eq_zero_of_not_adj {u v} h := by
    fin_cases u <;> fin_cases v <;> simp [witnessWeight₁] at h ⊢

private lemma witnessLayer₀_laplacian :
    laplacianOfWeight witnessLayer₀.weightMatrix =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => -1
        | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => -1
        | 2, 0 => -1 | 2, 1 => -1 | 2, 2 => 2 := by
  rw [laplacianOfWeight_eq_outLaplacian]
  ext i j
  rw [Matrix.outLaplacian_apply, Matrix.outWeight_def]
  fin_cases i <;> fin_cases j <;>
    simp [witnessLayer₀, witnessWeight₀, Fin.sum_univ_three] ;
    norm_num

private lemma witnessLayer₁_laplacian :
    laplacianOfWeight witnessLayer₁.weightMatrix =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => 2 | 0, 1 => -1 | 0, 2 => -1
        | 1, 0 => -1 | 1, 1 => 3 | 1, 2 => -2
        | 2, 0 => -1 | 2, 1 => -2 | 2, 2 => 3 := by
  rw [laplacianOfWeight_eq_outLaplacian]
  ext i j
  rw [Matrix.outLaplacian_apply, Matrix.outWeight_def]
  fin_cases i <;> fin_cases j <;>
    simp [witnessLayer₁, witnessWeight₁, Fin.sum_univ_three] <;>
    norm_num

private lemma witnessV₀_orth : witnessV₀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hs6_ne : Real.sqrt 6 ≠ 0 := by positivity
  rw [Matrix.mem_orthogonalGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessV₀, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hs3_ne, hs2_ne, hs6_ne] <;>
    (try rw [hs3]) <;> (try rw [hs2]) <;> (try rw [hs6]) <;> ring

private lemma witnessV₁_orth : witnessV₁ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hs6_ne : Real.sqrt 6 ≠ 0 := by positivity
  rw [Matrix.mem_orthogonalGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessV₁, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hs3_ne, hs2_ne, hs6_ne] <;>
    (try rw [hs3]) <;> (try rw [hs2]) <;> (try rw [hs6]) <;> ring

private lemma witnessLayer₀_eigenbasis :
    IsLaplacianEigenbasis (laplacianOfWeight witnessLayer₀.weightMatrix) witnessV₀ ![0, 1, 3] := by
  refine ⟨witnessV₀_orth, ?_, fun _ ↦ rfl, fun _ i ↦ by fin_cases i <;> rfl⟩
  intro i r
  rw [witnessLayer₀_laplacian]
  fin_cases i <;> fin_cases r <;>
    simp [witnessV₀, Fin.sum_univ_three] <;> ring

private lemma witnessLayer₁_eigenbasis :
    IsLaplacianEigenbasis (laplacianOfWeight witnessLayer₁.weightMatrix) witnessV₁ ![0, 3, 5] := by
  refine ⟨witnessV₁_orth, ?_, fun _ ↦ rfl, fun _ i ↦ by fin_cases i <;> rfl⟩
  intro i r
  rw [witnessLayer₁_laplacian]
  fin_cases i <;> fin_cases r <;>
    simp [witnessV₁, Fin.sum_univ_three] <;> ring

private lemma witness_dynamicalDistance : dynamicalDistance witnessV₁ witnessV₀ = 1 / 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hs6_ne : Real.sqrt 6 ≠ 0 := by positivity
  rw [dynamicalDistance_def, dynamicalDistanceFunc_def]
  simp only [spectralOverlap_apply, Fin.sum_univ_three, witnessV₀, witnessV₁]
  norm_num
  field_simp [hs2_ne, hs6_ne]
  rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring,
    show Real.sqrt 6 ^ 4 = (Real.sqrt 6 ^ 2) ^ 2 by ring, hs2, hs6]
  norm_num

/-- Intended-domain non-vacuity witness: there exists a genuine $N = 3$ connected 2-layer
network of 3D Rössler oscillators ($a = b = 1/5$, $c = 9$, $\mathbf{H}_1(x) = (0, x_2, 0)$,
$\mathbf{H}_2(x) = (x_1, 0, 0)$) with distinct non-commuting layers ($\ell_{1,0} = 1/2 > 0$,
$\varepsilon^{(1)} > 0$) satisfying all connected-graph, eigenbasis, sorted-eigenvalue, and
mean-field calibration conditions jointly. -/
theorem exists_nondegenerate_multilayer_rossler_meanField :
    ∃ (X : Fin 2 → SimpleGraph.WeightedGraph (Fin 3))
      (V : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
      (lam : Fin 2 → Fin 3 → ℝ),
      (∀ α : Fin 2, (X α).graph.Connected) ∧
      (∀ α : Fin 2, IsLaplacianEigenbasis (laplacianOfWeight (X α).weightMatrix) (V α) (lam α)) ∧
      (∀ α : Fin 2, Monotone (lam α)) ∧
      (X 0).laplacian * (X 1).laplacian ≠ (X 1).laplacian * (X 0).laplacian ∧
      dynamicalDistance (V 1) (V 0) = 1 / 2 ∧
      0 < meanFieldAngle (N := 3) (dynamicalDistance (V 1) (V 0)) ∧
      fderiv ℝ (rosslerField (1 / 5) (1 / 5) 9) ![1, 2, 3] ![1, 1, 1] =
        ![-2, 6 / 5, -5] := by
  have hconn₀ : witnessLayer₀.graph.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h02 : witnessGraph₀.Adj 0 2 := by simp [witnessGraph₀]
    have h12 : witnessGraph₀.Adj 1 2 := by simp [witnessGraph₀]
    fin_cases u <;> fin_cases v
    · exact _root_.SimpleGraph.Reachable.refl _
    · exact h02.reachable.trans h12.symm.reachable
    · exact h02.reachable
    · exact h12.reachable.trans h02.symm.reachable
    · exact _root_.SimpleGraph.Reachable.refl _
    · exact h12.reachable
    · exact h02.symm.reachable
    · exact h12.symm.reachable
    · exact _root_.SimpleGraph.Reachable.refl _
  have hconn₁ : witnessLayer₁.graph.Connected := _root_.SimpleGraph.connected_top
  have hnoncomm :
      witnessLayer₀.laplacian * witnessLayer₁.laplacian ≠
        witnessLayer₁.laplacian * witnessLayer₀.laplacian := by
    rw [← laplacianOfWeight_eq_weightedGraph_laplacian,
      ← laplacianOfWeight_eq_weightedGraph_laplacian,
      witnessLayer₀_laplacian, witnessLayer₁_laplacian]
    intro h
    have hentry := congrFun (congrFun h 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply] at hentry
    norm_num at hentry
  refine ⟨![witnessLayer₀, witnessLayer₁], ![witnessV₀, witnessV₁], ![![0, 1, 3], ![0, 3, 5]],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α; fin_cases α <;> assumption
  · intro α; fin_cases α
    · exact witnessLayer₀_eigenbasis
    · exact witnessLayer₁_eigenbasis
  · intro α i j hij
    fin_cases α <;> fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num
  · simpa using hnoncomm
  · simpa using witness_dynamicalDistance
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, witness_dynamicalDistance,
      meanFieldAngle_def]
    positivity
  · rw [fderiv_rosslerField_apply]
    ext i
    fin_cases i <;> norm_num

end

end Papers.arxiv_2203_01673
