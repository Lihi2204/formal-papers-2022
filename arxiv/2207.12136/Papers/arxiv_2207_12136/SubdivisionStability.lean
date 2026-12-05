module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosa Donat, Sergio López Ureña, "A
   Multiresolution approach to solve large-scale optimization problems", arXiv:2207.12136,
   https://arxiv.org/abs/2207.12136. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12136.Interpolatory1D

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Finset.Max

/-!
# Subdivision Stability for 1D Interpolatory Multiresolution

Unconditional proof of Property S (, Appendix A of Donat and
López-Ureña, `arXiv:2207.12136`) for Harten's 1D interpolatory multiresolution framework
`interp1DMRF ord J₀ hJ` with odd degrees $n \in \{1, 3, 5\}$ and $J_0 \ge n$, proved under
standard Lean axioms without limit-function axioms:
* $n = 1$: one-step prediction preserves the $\ell_\infty$ norm ($\|P_k^{k+1} z\|_\infty =
  \|z\|_\infty$).
* $n = 3$: boundary-weighted forward differences with edge weight $3/2$ contract by $11/12$ at
  each subdivision step.
* $n = 5$: boundary-weighted forward differences with edge weight $2$ grow by at most $7/4$ in one
  step and contract by $7785/8192$ over every two subdivision steps.

## Main declarations

* `Papers.arxiv_2207_12136.interp1D_predIter_lower`: lower stability bound
  $\|z\|_\infty \le \|P_\ell^k z\|_\infty$ for $\ell \le k$.
* `Papers.arxiv_2207_12136.interp1D_predIter_upper`: uniform upper stability bound
  $\|P_\ell^k z\|_\infty \le C \|z\|_\infty$ for $\ell \le k$.
* `Papers.arxiv_2207_12136.interp1DMRF_hasPropertyS`: Property S (`HasPropertyS 1 d₂`) for
  `interp1DMRF ord J₀ hJ`.

## Source correspondence

`MRoptimization_final.tex` (Appendix A):
* : `interp1D_predIter_lower`, `interp1D_predIter_upper`,
  `interp1DMRF_hasPropertyS`.
-/

public section

namespace Papers.arxiv_2207_12136

section DifferencesAndWeights

private def castFin {m n : ℕ} (h : m = n) (z : Fin m → ℝ) : Fin n → ℝ :=
  fun i ↦ z (Fin.cast h.symm i)

private lemma castFin_castFin {m n p : ℕ} (h₁ : m = n) (h₂ : n = p) (z : Fin m → ℝ) :
    castFin h₂ (castFin h₁ z) = castFin (h₁.trans h₂) z := by
  subst h₁ h₂
  rfl

private def fwdDiff {J : ℕ} (z : Fin (J + 1) → ℝ) : Fin J → ℝ :=
  fun i ↦ z ⟨i.1 + 1, by have := i.isLt; omega⟩ - z ⟨i.1, by have := i.isLt; omega⟩

private lemma fwdDiff_castFin {J J' : ℕ} (h : J = J') (z : Fin (J + 1) → ℝ) :
    fwdDiff (castFin (congrArg (· + 1) h) z) = castFin h (fwdDiff z) := by
  ext i
  simp [fwdDiff, castFin]

private lemma norm_fwdDiff_le {J : ℕ} (z : Fin (J + 1) → ℝ) : ‖fwdDiff z‖ ≤ 2 * ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, fwdDiff]
  calc
    |z ⟨i.1 + 1, by have := i.isLt; omega⟩ - z ⟨i.1, by have := i.isLt; omega⟩|
        ≤ |z ⟨i.1 + 1, by have := i.isLt; omega⟩| + |z ⟨i.1, by have := i.isLt; omega⟩| :=
          abs_sub _ _
    _ ≤ ‖z‖ + ‖z‖ := add_le_add (norm_le_pi_norm z _) (norm_le_pi_norm z _)
    _ = 2 * ‖z‖ := by ring

private def revVec {N : ℕ} (z : Fin N → ℝ) : Fin N → ℝ :=
  fun j ↦ z ⟨N - 1 - j.1, by have := j.isLt; omega⟩

private lemma fwdDiff_revVec {J : ℕ} (z : Fin (J + 1) → ℝ) (r : Fin J) :
    fwdDiff (revVec z) r = -fwdDiff z ⟨J - 1 - r.1, by have := r.isLt; omega⟩ := by
  have hr := r.isLt
  simp only [fwdDiff, revVec]
  have h1 : (⟨J + 1 - 1 - (r.1 + 1), by omega⟩ : Fin (J + 1)) =
      ⟨J - 1 - r.1, by omega⟩ := Fin.ext (by dsimp; omega)
  have h2 : (⟨J + 1 - 1 - r.1, by omega⟩ : Fin (J + 1)) =
      ⟨J - 1 - r.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [h1, h2]
  ring

private def bdryWeight (w0 : ℝ) (J : ℕ) (r : Fin J) : ℝ :=
  if r.1 = 0 ∨ r.1 = J - 1 then w0 else 1

private lemma bdryWeight_pos {w0 : ℝ} (hw0 : 1 ≤ w0) {J : ℕ} (r : Fin J) :
    0 < bdryWeight w0 J r := by
  dsimp only [bdryWeight]
  split_ifs <;> linarith

private lemma one_le_bdryWeight {w0 : ℝ} (hw0 : 1 ≤ w0) {J : ℕ} (r : Fin J) :
    1 ≤ bdryWeight w0 J r := by
  dsimp only [bdryWeight]
  split_ifs <;> linarith

private lemma bdryWeight_le {w0 : ℝ} (hw0 : 1 ≤ w0) {J : ℕ} (r : Fin J) :
    bdryWeight w0 J r ≤ w0 := by
  dsimp only [bdryWeight]
  split_ifs <;> linarith

private lemma bdryWeight_zero (w0 : ℝ) {J : ℕ} (hJ : 0 < J) :
    bdryWeight w0 J ⟨0, hJ⟩ = w0 := by
  dsimp only [bdryWeight]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h

private lemma bdryWeight_eq_one_of (w0 : ℝ) {J : ℕ} {r : Fin J}
    (h1 : 0 < r.1) (h2 : r.1 + 1 < J) : bdryWeight w0 J r = 1 := by
  dsimp only [bdryWeight]
  exact ite_eq_right_iff.mpr fun h ↦ by omega

private lemma bdryWeight_rev (w0 : ℝ) {J : ℕ} (r : Fin J) :
    bdryWeight w0 J ⟨J - 1 - r.1, by have := r.isLt; omega⟩ = bdryWeight w0 J r := by
  have hr := r.isLt
  simp only [bdryWeight]
  have hcond : (J - 1 - r.1 = 0 ∨ J - 1 - r.1 = J - 1) ↔ (r.1 = 0 ∨ r.1 = J - 1) := by omega
  simp [hcond]

private noncomputable def bdryNorm (w0 : ℝ) {J : ℕ} (d : Fin J → ℝ) : ℝ :=
  if h : 0 < J then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun r ↦ |d r| / bdryWeight w0 J r
  else 0

private lemma bdryNorm_nonneg {w0 : ℝ} (hw0 : 1 ≤ w0) {J : ℕ} (d : Fin J → ℝ) :
    0 ≤ bdryNorm w0 d := by
  dsimp only [bdryNorm]
  split_ifs with h
  · refine le_trans ?_ (Finset.le_sup' (fun r ↦ |d r| / bdryWeight w0 J r)
      (Finset.mem_univ ⟨0, h⟩))
    exact div_nonneg (abs_nonneg _) (bdryWeight_pos hw0 _).le
  · exact le_rfl

private lemma abs_le_bdryWeight_mul_bdryNorm {w0 : ℝ} (hw0 : 1 ≤ w0) {J : ℕ}
    (d : Fin J → ℝ) (r : Fin J) : |d r| ≤ bdryWeight w0 J r * bdryNorm w0 d := by
  have hJ : 0 < J := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have hsup : |d r| / bdryWeight w0 J r ≤ bdryNorm w0 d := by
    dsimp only [bdryNorm]
    simp only [hJ, ↓reduceDIte]
    exact Finset.le_sup' (fun s ↦ |d s| / bdryWeight w0 J s) (Finset.mem_univ r)
  exact ((div_le_iff₀ (bdryWeight_pos hw0 r)).mp hsup).trans_eq (mul_comm _ _)

private lemma abs_le_mul_bdryNorm {w0 : ℝ} (hw0 : 1 ≤ w0) {J : ℕ}
    (d : Fin J → ℝ) (r : Fin J) : |d r| ≤ w0 * bdryNorm w0 d :=
  (abs_le_bdryWeight_mul_bdryNorm hw0 d r).trans
    (mul_le_mul_of_nonneg_right (bdryWeight_le hw0 r) (bdryNorm_nonneg hw0 d))

private lemma abs_le_bdryNorm_of_interior {w0 : ℝ} (hw0 : 1 ≤ w0) {J : ℕ}
    (d : Fin J → ℝ) (r : Fin J) (h1 : 0 < r.1) (h2 : r.1 + 1 < J) :
    |d r| ≤ bdryNorm w0 d := by
  have h := abs_le_bdryWeight_mul_bdryNorm hw0 d r
  rwa [bdryWeight_eq_one_of w0 h1 h2, one_mul] at h

private lemma bdryNorm_le_norm {w0 : ℝ} (hw0 : 1 ≤ w0) {J : ℕ} (d : Fin J → ℝ) :
    bdryNorm w0 d ≤ ‖d‖ := by
  dsimp only [bdryNorm]
  split_ifs with h
  · refine Finset.sup'_le _ _ fun r _ ↦ ?_
    refine (div_le_iff₀ (bdryWeight_pos hw0 r)).mpr ?_
    have hd : |d r| ≤ ‖d‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm d r
    exact hd.trans (le_mul_of_one_le_right (norm_nonneg d) (one_le_bdryWeight hw0 r))
  · exact norm_nonneg d

private lemma norm_le_mul_bdryNorm {w0 : ℝ} (hw0 : 1 ≤ w0) {J : ℕ} (d : Fin J → ℝ) :
    ‖d‖ ≤ w0 * bdryNorm w0 d :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (bdryNorm_nonneg hw0 d))).mpr fun r ↦
    (Real.norm_eq_abs _).symm ▸ abs_le_mul_bdryNorm hw0 d r

private lemma bdryNorm_le_of {w0 : ℝ} (hw0 : 1 ≤ w0) {J : ℕ} (d : Fin J → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ r : Fin J, |d r| ≤ C * bdryWeight w0 J r) :
    bdryNorm w0 d ≤ C := by
  dsimp only [bdryNorm]
  split_ifs with hJ
  · refine Finset.sup'_le _ _ fun r _ ↦ ?_
    exact (div_le_iff₀ (bdryWeight_pos hw0 r)).mpr (h r)
  · exact hC

private lemma bdryNorm_castFin {w0 : ℝ} (hw0 : 1 ≤ w0) {J J' : ℕ} (h : J = J')
    (d : Fin J → ℝ) : bdryNorm w0 (castFin h d) = bdryNorm w0 d := by
  subst h
  refine le_antisymm ?_ ?_
  · refine bdryNorm_le_of hw0 _ (bdryNorm_nonneg hw0 d) fun r ↦ ?_
    simpa [castFin, mul_comm] using abs_le_bdryWeight_mul_bdryNorm hw0 d r
  · refine bdryNorm_le_of hw0 _ (bdryNorm_nonneg hw0 (castFin rfl d)) fun r ↦ ?_
    simpa [castFin, mul_comm] using abs_le_bdryWeight_mul_bdryNorm hw0 (castFin rfl d) r

private lemma bdryNorm_neg_rev_fwdDiff {w0 : ℝ} (hw0 : 1 ≤ w0) {J : ℕ}
    (z : Fin (J + 1) → ℝ) : bdryNorm w0 (fwdDiff (revVec z)) = bdryNorm w0 (fwdDiff z) := by
  refine le_antisymm ?_ ?_
  · refine bdryNorm_le_of hw0 _ (bdryNorm_nonneg hw0 (fwdDiff z)) fun r ↦ ?_
    rw [fwdDiff_revVec, abs_neg, ← bdryWeight_rev w0 r, mul_comm]
    exact abs_le_bdryWeight_mul_bdryNorm hw0 (fwdDiff z) ⟨J - 1 - r.1, by have := r.isLt; omega⟩
  · refine bdryNorm_le_of hw0 _ (bdryNorm_nonneg hw0 (fwdDiff (revVec z))) fun r ↦ ?_
    have hr := r.isLt
    let r' : Fin J := ⟨J - 1 - r.1, by omega⟩
    have hrev := fwdDiff_revVec z r'
    have hidx : (⟨J - 1 - r'.1, by omega⟩ : Fin J) = r := Fin.ext (by dsimp [r']; omega)
    rw [hidx] at hrev
    have habs : |fwdDiff z r| = |fwdDiff (revVec z) r'| := by rw [hrev, abs_neg]
    rw [habs, ← bdryWeight_rev w0 r, mul_comm]
    exact abs_le_bdryWeight_mul_bdryNorm hw0 (fwdDiff (revVec z)) r'

end DifferencesAndWeights

section StepPrediction

private noncomputable def stepPred (ord : InterpOrder) (J : ℕ) (hJ : ord.deg ≤ J)
    (z : Fin (J + 1) → ℝ) : Fin (2 * J + 1) → ℝ :=
  fun j ↦ if hj : j.1 % 2 = 0 then z ⟨j.1 / 2, by have := j.isLt; omega⟩
    else interp1DOddVal ord J hJ z ⟨j.1 / 2, by have := j.isLt; omega⟩

private lemma stepPred_even (ord : InterpOrder) (J : ℕ) (hJ : ord.deg ≤ J)
    (z : Fin (J + 1) → ℝ) (i : Fin (J + 1)) :
    stepPred ord J hJ z ⟨2 * i.1, by have := i.isLt; omega⟩ = z i := by
  have hi := i.isLt
  dsimp only [stepPred]
  split_ifs with hp
  · exact congrArg z (Fin.ext (by dsimp; omega))
  · exfalso; omega

private lemma stepPred_odd (ord : InterpOrder) (J : ℕ) (hJ : ord.deg ≤ J)
    (z : Fin (J + 1) → ℝ) (i : Fin J) :
    stepPred ord J hJ z ⟨2 * i.1 + 1, by have := i.isLt; omega⟩ = interp1DOddVal ord J hJ z i := by
  have hi := i.isLt
  dsimp only [stepPred]
  split_ifs with hp
  · exfalso; omega
  · exact congrArg (interp1DOddVal ord J hJ z) (Fin.ext (by dsimp; omega))

private lemma interp1DPred_eq_castFin_stepPred (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (k : ℕ) (z : Fin (gridCount J₀ k + 1) → ℝ) :
    interp1DPred ord J₀ hJ k z =
      castFin (congrArg (· + 1) (gridCount_succ J₀ k).symm)
        (stepPred ord (gridCount J₀ k) (hJ.trans (le_gridCount J₀ k)) z) := by
  ext j
  have hj := j.isLt
  have hsucc := gridCount_succ J₀ k
  by_cases hev : j.1 % 2 = 0
  · let i : Fin (gridCount J₀ k + 1) := ⟨j.1 / 2, by omega⟩
    have hj_eq : j = ⟨2 * i.1, by dsimp [i]; omega⟩ := Fin.ext (by dsimp [i]; omega)
    rw [hj_eq, interp1DPred_even, castFin]
    have hcast : Fin.cast (congrArg (· + 1) (gridCount_succ J₀ k).symm).symm
        ⟨2 * i.1, by dsimp [i]; omega⟩ = ⟨2 * i.1, by dsimp [i]; omega⟩ :=
      Fin.ext (by dsimp)
    rw [hcast]
    exact (stepPred_even ord (gridCount J₀ k) (hJ.trans (le_gridCount J₀ k)) z i).symm
  · let i : Fin (gridCount J₀ k) := ⟨j.1 / 2, by omega⟩
    have hj_eq : j = ⟨2 * i.1 + 1, by dsimp [i]; omega⟩ := Fin.ext (by dsimp [i]; omega)
    rw [hj_eq, interp1DPred_odd, castFin]
    have hcast : Fin.cast (congrArg (· + 1) (gridCount_succ J₀ k).symm).symm
        ⟨2 * i.1 + 1, by dsimp [i]; omega⟩ = ⟨2 * i.1 + 1, by dsimp [i]; omega⟩ :=
      Fin.ext (by dsimp)
    rw [hcast]
    exact (stepPred_odd ord (gridCount J₀ k) (hJ.trans (le_gridCount J₀ k)) z i).symm

private lemma stepPred_castFin (ord : InterpOrder) {J₁ J₂ : ℕ} (h : J₁ = J₂)
    (h1 : ord.deg ≤ J₁) (h2 : ord.deg ≤ J₂) (z : Fin (J₁ + 1) → ℝ) :
    stepPred ord J₂ h2 (castFin (congrArg (· + 1) h) z) =
      castFin (congrArg (fun n ↦ 2 * n + 1) h) (stepPred ord J₁ h1 z) := by
  subst h
  ext j
  simp only [castFin]
  rfl

private lemma stepPred_rev_deg3 {J : ℕ} (hJ : InterpOrder.deg3.deg ≤ J)
    (z : Fin (J + 1) → ℝ) :
    revVec (stepPred .deg3 J hJ z) = stepPred .deg3 J hJ (revVec z) := by
  have hJ3 : 3 ≤ J := hJ
  ext j
  have hj := j.isLt
  dsimp only [revVec]
  by_cases hev : j.1 % 2 = 0
  · have hev' : (2 * J + 1 - 1 - j.1) % 2 = 0 := by omega
    dsimp only [stepPred]
    simp only [hev, hev', ↓reduceDIte, revVec]
    exact congrArg z (Fin.ext (by dsimp; omega))
  · let i₀ : Fin J := ⟨j.1 / 2, by omega⟩
    let i' : Fin J := ⟨J - 1 - i₀.1, by omega⟩
    have hL : (⟨2 * J + 1 - 1 - j.1, by omega⟩ : Fin (2 * J + 1)) =
        ⟨2 * i'.1 + 1, by dsimp [i', i₀]; omega⟩ := Fin.ext (by dsimp [i', i₀]; omega)
    have hR : j = ⟨2 * i₀.1 + 1, by dsimp [i₀]; omega⟩ := Fin.ext (by dsimp [i₀]; omega)
    rw [hL, stepPred_odd .deg3 J hJ]
    conv_rhs => rw [hR, stepPred_odd .deg3 J hJ]
    by_cases h0 : i₀.1 = 0
    · have hi' : i'.1 = J - 1 := by dsimp [i']; omega
      rw [interp1DOddVal_deg3_of_last hJ3 z hi', interp1DOddVal_deg3_of_zero hJ3 (revVec z) h0]
      simp only [revVec]
      have hz0 : z ⟨J + 1 - 1 - 0, by omega⟩ = z ⟨J, by omega⟩ := congrArg z (Fin.ext (by simp))
      have hz1 : z ⟨J + 1 - 1 - 1, by omega⟩ = z ⟨J - 1, by omega⟩ :=
        congrArg z (Fin.ext (by dsimp))
      have hz2 : z ⟨J + 1 - 1 - 2, by omega⟩ = z ⟨J - 2, by omega⟩ :=
        congrArg z (Fin.ext (by dsimp))
      have hz3 : z ⟨J + 1 - 1 - 3, by omega⟩ = z ⟨J - 3, by omega⟩ :=
        congrArg z (Fin.ext (by dsimp))
      rw [hz0, hz1, hz2, hz3]; ring
    · by_cases hL1 : i₀.1 = J - 1
      · have hi' : i'.1 = 0 := by dsimp [i']; omega
        rw [interp1DOddVal_deg3_of_zero hJ3 z hi', interp1DOddVal_deg3_of_last hJ3 (revVec z) hL1]
        simp only [revVec]
        have hz0 : z ⟨J + 1 - 1 - (J - 3), by omega⟩ = z ⟨3, by omega⟩ :=
          congrArg z (Fin.ext (by dsimp; omega))
        have hz1 : z ⟨J + 1 - 1 - (J - 2), by omega⟩ = z ⟨2, by omega⟩ :=
          congrArg z (Fin.ext (by dsimp; omega))
        have hz2 : z ⟨J + 1 - 1 - (J - 1), by omega⟩ = z ⟨1, by omega⟩ :=
          congrArg z (Fin.ext (by dsimp; omega))
        have hz3 : z ⟨J + 1 - 1 - J, by omega⟩ = z ⟨0, by omega⟩ :=
          congrArg z (Fin.ext (by dsimp; omega))
        rw [hz0, hz1, hz2, hz3]; ring
      · have h1 : 1 ≤ i₀.1 := Nat.pos_of_ne_zero h0
        have h2 : i₀.1 + 2 ≤ J := by have := i₀.isLt; omega
        have h1' : 1 ≤ i'.1 := by dsimp [i']; omega
        have h2' : i'.1 + 2 ≤ J := by dsimp [i']; omega
        rw [interp1DOddVal_deg3_of_interior hJ3 z h1' h2',
          interp1DOddVal_deg3_of_interior hJ3 (revVec z) h1 h2]
        simp only [revVec]
        have ha : z ⟨J + 1 - 1 - (i₀.1 + 1), by omega⟩ = z ⟨i'.1, by omega⟩ :=
          congrArg z (Fin.ext (by dsimp [i']; omega))
        have hb : z ⟨J + 1 - 1 - i₀.1, by omega⟩ = z ⟨i'.1 + 1, by omega⟩ :=
          congrArg z (Fin.ext (by dsimp [i']; omega))
        have hc : z ⟨J + 1 - 1 - (i₀.1 + 2), by omega⟩ = z ⟨i'.1 - 1, by omega⟩ :=
          congrArg z (Fin.ext (by dsimp [i']; omega))
        have hd : z ⟨J + 1 - 1 - (i₀.1 - 1), by omega⟩ = z ⟨i'.1 + 2, by omega⟩ :=
          congrArg z (Fin.ext (by dsimp [i']; omega))
        rw [ha, hb, hc, hd]; ring

private lemma stepPred_rev_deg5 {J : ℕ} (hJ : InterpOrder.deg5.deg ≤ J)
    (z : Fin (J + 1) → ℝ) :
    revVec (stepPred .deg5 J hJ z) = stepPred .deg5 J hJ (revVec z) := by
  have hJ5 : 5 ≤ J := hJ
  ext j
  have hj := j.isLt
  dsimp only [revVec]
  by_cases hev : j.1 % 2 = 0
  · have hev' : (2 * J + 1 - 1 - j.1) % 2 = 0 := by omega
    dsimp only [stepPred]
    simp only [hev, hev', ↓reduceDIte, revVec]
    exact congrArg z (Fin.ext (by dsimp; omega))
  · let i₀ : Fin J := ⟨j.1 / 2, by omega⟩
    let i' : Fin J := ⟨J - 1 - i₀.1, by omega⟩
    have hL : (⟨2 * J + 1 - 1 - j.1, by omega⟩ : Fin (2 * J + 1)) =
        ⟨2 * i'.1 + 1, by dsimp [i', i₀]; omega⟩ := Fin.ext (by dsimp [i', i₀]; omega)
    have hR : j = ⟨2 * i₀.1 + 1, by dsimp [i₀]; omega⟩ := Fin.ext (by dsimp [i₀]; omega)
    rw [hL, stepPred_odd .deg5 J hJ]
    conv_rhs => rw [hR, stepPred_odd .deg5 J hJ]
    by_cases h0 : i₀.1 = 0
    · have hi' : i'.1 = J - 1 := by dsimp [i']; omega
      rw [interp1DOddVal_deg5_of_last hJ5 z hi', interp1DOddVal_deg5_of_zero hJ5 (revVec z) h0]
      simp only [revVec]
      have hz0 : z ⟨J + 1 - 1 - 0, by omega⟩ = z ⟨J, by omega⟩ := congrArg z (Fin.ext (by simp))
      have hz1 : z ⟨J + 1 - 1 - 1, by omega⟩ = z ⟨J - 1, by omega⟩ :=
        congrArg z (Fin.ext (by dsimp))
      have hz2 : z ⟨J + 1 - 1 - 2, by omega⟩ = z ⟨J - 2, by omega⟩ :=
        congrArg z (Fin.ext (by dsimp))
      have hz3 : z ⟨J + 1 - 1 - 3, by omega⟩ = z ⟨J - 3, by omega⟩ :=
        congrArg z (Fin.ext (by dsimp))
      have hz4 : z ⟨J + 1 - 1 - 4, by omega⟩ = z ⟨J - 4, by omega⟩ :=
        congrArg z (Fin.ext (by dsimp))
      have hz5 : z ⟨J + 1 - 1 - 5, by omega⟩ = z ⟨J - 5, by omega⟩ :=
        congrArg z (Fin.ext (by dsimp))
      rw [hz0, hz1, hz2, hz3, hz4, hz5]; ring
    · by_cases h1 : i₀.1 = 1
      · have hi' : i'.1 = J - 2 := by dsimp [i']; omega
        rw [interp1DOddVal_deg5_of_penult hJ5 z hi', interp1DOddVal_deg5_of_one hJ5 (revVec z) h1]
        simp only [revVec]
        have hz0 : z ⟨J + 1 - 1 - 0, by omega⟩ = z ⟨J, by omega⟩ := congrArg z (Fin.ext (by simp))
        have hz1 : z ⟨J + 1 - 1 - 1, by omega⟩ = z ⟨J - 1, by omega⟩ :=
          congrArg z (Fin.ext (by dsimp))
        have hz2 : z ⟨J + 1 - 1 - 2, by omega⟩ = z ⟨J - 2, by omega⟩ :=
          congrArg z (Fin.ext (by dsimp))
        have hz3 : z ⟨J + 1 - 1 - 3, by omega⟩ = z ⟨J - 3, by omega⟩ :=
          congrArg z (Fin.ext (by dsimp))
        have hz4 : z ⟨J + 1 - 1 - 4, by omega⟩ = z ⟨J - 4, by omega⟩ :=
          congrArg z (Fin.ext (by dsimp))
        have hz5 : z ⟨J + 1 - 1 - 5, by omega⟩ = z ⟨J - 5, by omega⟩ :=
          congrArg z (Fin.ext (by dsimp))
        rw [hz0, hz1, hz2, hz3, hz4, hz5]; ring
      · by_cases hR2 : i₀.1 = J - 2
        · have hi' : i'.1 = 1 := by dsimp [i']; omega
          rw [interp1DOddVal_deg5_of_one hJ5 z hi',
            interp1DOddVal_deg5_of_penult hJ5 (revVec z) hR2]
          simp only [revVec]
          have hz0 : z ⟨J + 1 - 1 - (J - 5), by omega⟩ = z ⟨5, by omega⟩ :=
            congrArg z (Fin.ext (by dsimp; omega))
          have hz1 : z ⟨J + 1 - 1 - (J - 4), by omega⟩ = z ⟨4, by omega⟩ :=
            congrArg z (Fin.ext (by dsimp; omega))
          have hz2 : z ⟨J + 1 - 1 - (J - 3), by omega⟩ = z ⟨3, by omega⟩ :=
            congrArg z (Fin.ext (by dsimp; omega))
          have hz3 : z ⟨J + 1 - 1 - (J - 2), by omega⟩ = z ⟨2, by omega⟩ :=
            congrArg z (Fin.ext (by dsimp; omega))
          have hz4 : z ⟨J + 1 - 1 - (J - 1), by omega⟩ = z ⟨1, by omega⟩ :=
            congrArg z (Fin.ext (by dsimp; omega))
          have hz5 : z ⟨J + 1 - 1 - J, by omega⟩ = z ⟨0, by omega⟩ :=
            congrArg z (Fin.ext (by dsimp; omega))
          rw [hz0, hz1, hz2, hz3, hz4, hz5]; ring
        · by_cases hR1 : i₀.1 = J - 1
          · have hi' : i'.1 = 0 := by dsimp [i']; omega
            rw [interp1DOddVal_deg5_of_zero hJ5 z hi',
              interp1DOddVal_deg5_of_last hJ5 (revVec z) hR1]
            simp only [revVec]
            have hz0 : z ⟨J + 1 - 1 - (J - 5), by omega⟩ = z ⟨5, by omega⟩ :=
              congrArg z (Fin.ext (by dsimp; omega))
            have hz1 : z ⟨J + 1 - 1 - (J - 4), by omega⟩ = z ⟨4, by omega⟩ :=
              congrArg z (Fin.ext (by dsimp; omega))
            have hz2 : z ⟨J + 1 - 1 - (J - 3), by omega⟩ = z ⟨3, by omega⟩ :=
              congrArg z (Fin.ext (by dsimp; omega))
            have hz3 : z ⟨J + 1 - 1 - (J - 2), by omega⟩ = z ⟨2, by omega⟩ :=
              congrArg z (Fin.ext (by dsimp; omega))
            have hz4 : z ⟨J + 1 - 1 - (J - 1), by omega⟩ = z ⟨1, by omega⟩ :=
              congrArg z (Fin.ext (by dsimp; omega))
            have hz5 : z ⟨J + 1 - 1 - J, by omega⟩ = z ⟨0, by omega⟩ :=
              congrArg z (Fin.ext (by dsimp; omega))
            rw [hz0, hz1, hz2, hz3, hz4, hz5]; ring
          · have ha : 2 ≤ i₀.1 := by omega
            have hb : i₀.1 + 3 ≤ J := by have := i₀.isLt; omega
            have ha' : 2 ≤ i'.1 := by dsimp [i']; omega
            have hb' : i'.1 + 3 ≤ J := by dsimp [i']; omega
            rw [interp1DOddVal_deg5_of_interior hJ5 z ha' hb',
              interp1DOddVal_deg5_of_interior hJ5 (revVec z) ha hb]
            simp only [revVec]
            have hza : z ⟨J + 1 - 1 - (i₀.1 + 1), by omega⟩ = z ⟨i'.1, by omega⟩ :=
              congrArg z (Fin.ext (by dsimp [i']; omega))
            have hzb : z ⟨J + 1 - 1 - i₀.1, by omega⟩ = z ⟨i'.1 + 1, by omega⟩ :=
              congrArg z (Fin.ext (by dsimp [i']; omega))
            have hzc : z ⟨J + 1 - 1 - (i₀.1 + 2), by omega⟩ = z ⟨i'.1 - 1, by omega⟩ :=
              congrArg z (Fin.ext (by dsimp [i']; omega))
            have hzd : z ⟨J + 1 - 1 - (i₀.1 - 1), by omega⟩ = z ⟨i'.1 + 2, by omega⟩ :=
              congrArg z (Fin.ext (by dsimp [i']; omega))
            have hze : z ⟨J + 1 - 1 - (i₀.1 + 3), by omega⟩ = z ⟨i'.1 - 2, by omega⟩ :=
              congrArg z (Fin.ext (by dsimp [i']; omega))
            have hzf : z ⟨J + 1 - 1 - (i₀.1 - 2), by omega⟩ = z ⟨i'.1 + 3, by omega⟩ :=
              congrArg z (Fin.ext (by dsimp [i']; omega))
            rw [hza, hzb, hzc, hzd, hze, hzf]; ring

private lemma norm_interp1DPred_le_add_fwdDiff (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (k : ℕ) (z : Fin (gridCount J₀ k + 1) → ℝ) :
    ‖interp1DPred ord J₀ hJ k z‖ ≤ ‖z‖ + ‖fwdDiff (interp1DPred ord J₀ hJ k z)‖ := by
  let Pz := interp1DPred ord J₀ hJ k z
  refine (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg z) (norm_nonneg (fwdDiff Pz)))).mpr
    fun j ↦ ?_
  have hj := j.isLt
  have hsucc := gridCount_succ J₀ k
  rw [Real.norm_eq_abs]
  by_cases hev : j.1 % 2 = 0
  · let i : Fin (gridCount J₀ k + 1) := ⟨j.1 / 2, by omega⟩
    have hj_eq : j = ⟨2 * i.1, by dsimp [i]; omega⟩ := Fin.ext (by dsimp [i]; omega)
    rw [hj_eq]
    change |Pz ⟨2 * i.1, _⟩| ≤ _
    rw [show Pz ⟨2 * i.1, by dsimp [i]; omega⟩ = z i from interp1DPred_even ord J₀ hJ k z i]
    exact (norm_le_pi_norm z i).trans (le_add_of_nonneg_right (norm_nonneg _))
  · let i : Fin (gridCount J₀ k) := ⟨j.1 / 2, by omega⟩
    let r : Fin (gridCount J₀ (k + 1)) := ⟨2 * i.1, by dsimp [i]; omega⟩
    have hPzj : Pz j = Pz ⟨2 * i.1 + 1, by dsimp [i]; omega⟩ :=
      congrArg Pz (Fin.ext (by dsimp [i]; omega))
    have heven : Pz ⟨2 * i.1, by dsimp [i]; omega⟩ = z ⟨i.1, by dsimp [i]; omega⟩ :=
      interp1DPred_even ord J₀ hJ k z ⟨i.1, by dsimp [i]; omega⟩
    have hsplit : Pz j = z ⟨i.1, by dsimp [i]; omega⟩ + fwdDiff Pz r := by
      have hdr : fwdDiff Pz r = Pz ⟨2 * i.1 + 1, by dsimp [i]; omega⟩ -
          Pz ⟨2 * i.1, by dsimp [i]; omega⟩ := rfl
      rw [hPzj, hdr, heven]
      ring
    change |Pz j| ≤ _
    rw [hsplit]
    calc
      |z ⟨i.1, by dsimp [i]; omega⟩ + fwdDiff Pz r|
          ≤ |z ⟨i.1, by dsimp [i]; omega⟩| + |fwdDiff Pz r| := abs_add_le _ _
      _ ≤ ‖z‖ + ‖fwdDiff Pz‖ := add_le_add (norm_le_pi_norm z _) (norm_le_pi_norm (fwdDiff Pz) r)

end StepPrediction

section Degree1And3

private lemma interp1DPred_deg1_norm_le (J₀ : ℕ) (hJ : InterpOrder.deg1.deg ≤ J₀) (k : ℕ)
    (z : Fin (gridCount J₀ k + 1) → ℝ) :
    ‖interp1DPred .deg1 J₀ hJ k z‖ ≤ ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun j ↦ ?_
  have hj := j.isLt
  have hsucc := gridCount_succ J₀ k
  rw [Real.norm_eq_abs]
  by_cases hev : j.1 % 2 = 0
  · let i : Fin (gridCount J₀ k + 1) := ⟨j.1 / 2, by omega⟩
    have hj_eq : j = ⟨2 * i.1, by dsimp [i]; omega⟩ := Fin.ext (by dsimp [i]; omega)
    rw [hj_eq, interp1DPred_even]
    exact norm_le_pi_norm z i
  · let i : Fin (gridCount J₀ k) := ⟨j.1 / 2, by omega⟩
    have hj_eq : j = ⟨2 * i.1 + 1, by dsimp [i]; omega⟩ := Fin.ext (by dsimp [i]; omega)
    rw [hj_eq, interp1DPred_odd, interp1DOddVal_deg1]
    have h1 : |z ⟨i.1, by omega⟩| ≤ ‖z‖ := norm_le_pi_norm z _
    have h2 : |z ⟨i.1 + 1, by omega⟩| ≤ ‖z‖ := norm_le_pi_norm z _
    calc
      |(1 / 2 : ℝ) * (z ⟨i.1, by omega⟩ + z ⟨i.1 + 1, by omega⟩)|
          = (1 / 2 : ℝ) * |z ⟨i.1, by omega⟩ + z ⟨i.1 + 1, by omega⟩| := by
            rw [abs_mul, abs_of_pos (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * (|z ⟨i.1, by omega⟩| + |z ⟨i.1 + 1, by omega⟩|) := by
            gcongr; exact abs_add_le _ _
      _ ≤ (1 / 2 : ℝ) * (‖z‖ + ‖z‖) := by gcongr
      _ = ‖z‖ := by ring

private lemma deg3_step_zero {J : ℕ} (hJ : InterpOrder.deg3.deg ≤ J) (z : Fin (J + 1) → ℝ) :
    let d := fwdDiff z
    let e := fwdDiff (stepPred .deg3 J hJ z)
    e ⟨0, by have : 3 ≤ J := hJ; omega⟩ =
        (11 / 16 : ℝ) * d ⟨0, by have : 3 ≤ J := hJ; omega⟩ -
          (1 / 4 : ℝ) * d ⟨1, by have : 3 ≤ J := hJ; omega⟩ +
          (1 / 16 : ℝ) * d ⟨2, by have : 3 ≤ J := hJ; omega⟩ ∧
      e ⟨1, by have : 3 ≤ J := hJ; omega⟩ =
        (5 / 16 : ℝ) * d ⟨0, by have : 3 ≤ J := hJ; omega⟩ +
          (1 / 4 : ℝ) * d ⟨1, by have : 3 ≤ J := hJ; omega⟩ -
          (1 / 16 : ℝ) * d ⟨2, by have : 3 ≤ J := hJ; omega⟩ := by
  have hJ3 : 3 ≤ J := hJ
  intro d e
  have he0 : e ⟨0, by omega⟩ = interp1DOddVal .deg3 J hJ z ⟨0, by omega⟩ - z ⟨0, by omega⟩ := by
    simp only [e, fwdDiff]
    rw [show (⟨0 + 1, by omega⟩ : Fin (2 * J + 1)) = ⟨2 * 0 + 1, by omega⟩ from rfl,
      show (⟨0, by omega⟩ : Fin (2 * J + 1)) = ⟨2 * 0, by omega⟩ from rfl,
      stepPred_odd .deg3 J hJ z ⟨0, by omega⟩, stepPred_even .deg3 J hJ z ⟨0, by omega⟩]
  have he1 : e ⟨1, by omega⟩ = z ⟨1, by omega⟩ - interp1DOddVal .deg3 J hJ z ⟨0, by omega⟩ := by
    simp only [e, fwdDiff]
    rw [show (⟨1 + 1, by omega⟩ : Fin (2 * J + 1)) = ⟨2 * 1, by omega⟩ from rfl,
      show (⟨1, by omega⟩ : Fin (2 * J + 1)) = ⟨2 * 0 + 1, by omega⟩ from rfl,
      stepPred_even .deg3 J hJ z ⟨1, by omega⟩, stepPred_odd .deg3 J hJ z ⟨0, by omega⟩]
  rw [interp1DOddVal_deg3_of_zero hJ3 z rfl] at he0 he1
  simp only [d, fwdDiff]
  constructor <;> [rw [he0]; rw [he1]] <;> ring

private lemma deg3_step_interior {J : ℕ} (hJ : InterpOrder.deg3.deg ≤ J) (z : Fin (J + 1) → ℝ)
    {i : Fin J} (h1 : 1 ≤ i.1) (h2 : i.1 + 2 ≤ J) :
    let d := fwdDiff z
    let e := fwdDiff (stepPred .deg3 J hJ z)
    e ⟨2 * i.1, by have := i.isLt; omega⟩ =
        (1 / 16 : ℝ) * d ⟨i.1 - 1, by omega⟩ + (1 / 2 : ℝ) * d i -
          (1 / 16 : ℝ) * d ⟨i.1 + 1, by omega⟩ ∧
      e ⟨2 * i.1 + 1, by have := i.isLt; omega⟩ =
        -(1 / 16 : ℝ) * d ⟨i.1 - 1, by omega⟩ + (1 / 2 : ℝ) * d i +
          (1 / 16 : ℝ) * d ⟨i.1 + 1, by omega⟩ := by
  have hJ3 : 3 ≤ J := hJ
  intro d e
  have hi := i.isLt
  have he0 : e ⟨2 * i.1, by omega⟩ = interp1DOddVal .deg3 J hJ z i - z ⟨i.1, by omega⟩ := by
    simp only [e, fwdDiff]
    rw [show (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * J + 1)) = ⟨2 * i.1 + 1, by omega⟩ from rfl,
      show (⟨2 * i.1, by omega⟩ : Fin (2 * J + 1)) = ⟨2 * i.1, by omega⟩ from rfl,
      stepPred_odd .deg3 J hJ z i, stepPred_even .deg3 J hJ z ⟨i.1, by omega⟩]
  have he1 : e ⟨2 * i.1 + 1, by omega⟩ =
      z ⟨i.1 + 1, by omega⟩ - interp1DOddVal .deg3 J hJ z i := by
    simp only [e, fwdDiff]
    rw [show (⟨2 * i.1 + 1 + 1, by omega⟩ : Fin (2 * J + 1)) =
        ⟨2 * (i.1 + 1), by omega⟩ from Fin.ext (by dsimp; omega),
      show (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * J + 1)) = ⟨2 * i.1 + 1, by omega⟩ from rfl,
      stepPred_even .deg3 J hJ z ⟨i.1 + 1, by omega⟩, stepPred_odd .deg3 J hJ z i]
  rw [interp1DOddVal_deg3_of_interior hJ3 z h1 h2] at he0 he1
  simp only [d, fwdDiff]
  have hz : z ⟨i.1 - 1 + 1, by omega⟩ = z ⟨i.1, by omega⟩ :=
    congrArg z (Fin.ext (by dsimp; omega))
  rw [hz]
  constructor <;> [rw [he0]; rw [he1]] <;> ring

private lemma deg3_three_bound {a b c x y z p q r rhs : ℝ}
    (hx : |x| ≤ a) (hy : |y| ≤ b) (hz : |z| ≤ c)
    (hc : |p| * a + |q| * b + |r| * c ≤ rhs) :
    |p * x + q * y + r * z| ≤ rhs := by
  calc
    |p * x + q * y + r * z|
        ≤ |p * x + q * y| + |r * z| := abs_add_le _ _
    _ ≤ |p * x| + |q * y| + |r * z| := by gcongr; exact abs_add_le _ _
    _ = |p| * |x| + |q| * |y| + |r| * |z| := by simp only [abs_mul]
    _ ≤ |p| * a + |q| * b + |r| * c := by gcongr
    _ ≤ rhs := hc

private lemma bdryNorm3_step_le_of_left {J : ℕ} (hJ : InterpOrder.deg3.deg ≤ J)
    (z : Fin (J + 1) → ℝ) (r : Fin (2 * J)) (hr : r.1 ≤ 2 * J - 3) :
    |fwdDiff (stepPred .deg3 J hJ z) r| ≤
      (11 / 12 : ℝ) * bdryNorm (3 / 2) (fwdDiff z) * bdryWeight (3 / 2) (2 * J) r := by
  have hJ3 : 3 ≤ J := hJ
  let W := bdryNorm (3 / 2) (fwdDiff z)
  have hW : 0 ≤ W := bdryNorm_nonneg (by norm_num) _
  have hw0 : |fwdDiff z ⟨0, by omega⟩| ≤ (3 / 2 : ℝ) * W :=
    abs_le_mul_bdryNorm (by norm_num) (fwdDiff z) ⟨0, by omega⟩
  rcases Nat.lt_or_ge r.1 2 with hr2 | hr2
  · have ⟨h0, h1⟩ := deg3_step_zero hJ z
    have hw1 : |fwdDiff z ⟨1, by omega⟩| ≤ W :=
      abs_le_bdryNorm_of_interior (by norm_num) (fwdDiff z) ⟨1, by omega⟩ (by dsimp; omega)
        (by dsimp; omega)
    have hw2 : |fwdDiff z ⟨2, by omega⟩| ≤ (3 / 2 : ℝ) * W :=
      abs_le_mul_bdryNorm (by norm_num) (fwdDiff z) ⟨2, by omega⟩
    interval_cases hrv : r.1
    · have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hrv
      rw [hr_eq, bdryWeight_zero (3 / 2) (by omega), h0]
      rw [show (11 / 16 : ℝ) * fwdDiff z ⟨0, by omega⟩ - (1 / 4 : ℝ) * fwdDiff z ⟨1, by omega⟩ +
          (1 / 16 : ℝ) * fwdDiff z ⟨2, by omega⟩ =
          (11 / 16 : ℝ) * fwdDiff z ⟨0, by omega⟩ + (-(1 / 4 : ℝ)) * fwdDiff z ⟨1, by omega⟩ +
          (1 / 16 : ℝ) * fwdDiff z ⟨2, by omega⟩ from by ring]
      exact deg3_three_bound hw0 hw1 hw2 (by norm_num; linarith)
    · have hr_eq : r = ⟨1, by omega⟩ := Fin.ext hrv
      rw [hr_eq, bdryWeight_eq_one_of (3 / 2) (by dsimp; omega) (by omega), h1]
      rw [show (5 / 16 : ℝ) * fwdDiff z ⟨0, by omega⟩ + (1 / 4 : ℝ) * fwdDiff z ⟨1, by omega⟩ -
          (1 / 16 : ℝ) * fwdDiff z ⟨2, by omega⟩ =
          (5 / 16 : ℝ) * fwdDiff z ⟨0, by omega⟩ + (1 / 4 : ℝ) * fwdDiff z ⟨1, by omega⟩ +
          (-(1 / 16 : ℝ)) * fwdDiff z ⟨2, by omega⟩ from by ring]
      exact deg3_three_bound hw0 hw1 hw2 (by norm_num; linarith)
  · let i : Fin J := ⟨r.1 / 2, by omega⟩
    have hi1 : 1 ≤ i.1 := by dsimp [i]; omega
    have hi2 : i.1 + 2 ≤ J := by dsimp [i]; omega
    have ⟨heven, hodd⟩ := deg3_step_interior hJ z hi1 hi2
    have hbw_r : bdryWeight (3 / 2) (2 * J) r = 1 :=
      bdryWeight_eq_one_of (3 / 2) (by omega) (by omega)
    have hwm : |fwdDiff z ⟨i.1 - 1, by omega⟩| ≤ (3 / 2 : ℝ) * W :=
      abs_le_mul_bdryNorm (by norm_num) (fwdDiff z) ⟨i.1 - 1, by omega⟩
    have hwi : |fwdDiff z i| ≤ W :=
      abs_le_bdryNorm_of_interior (by norm_num) (fwdDiff z) i hi1 (by omega)
    have hwp : |fwdDiff z ⟨i.1 + 1, by omega⟩| ≤ (3 / 2 : ℝ) * W :=
      abs_le_mul_bdryNorm (by norm_num) (fwdDiff z) ⟨i.1 + 1, by omega⟩
    rw [hbw_r]
    by_cases hpar : r.1 % 2 = 0
    · have hr_eq : r = ⟨2 * i.1, by dsimp [i]; omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hr_eq, heven]
      rw [show (1 / 16 : ℝ) * fwdDiff z ⟨i.1 - 1, by omega⟩ + (1 / 2 : ℝ) * fwdDiff z i -
          (1 / 16 : ℝ) * fwdDiff z ⟨i.1 + 1, by omega⟩ =
          (1 / 16 : ℝ) * fwdDiff z ⟨i.1 - 1, by omega⟩ + (1 / 2 : ℝ) * fwdDiff z i +
          (-(1 / 16 : ℝ)) * fwdDiff z ⟨i.1 + 1, by omega⟩ from by ring]
      exact deg3_three_bound hwm hwi hwp (by norm_num; linarith)
    · have hr_eq : r = ⟨2 * i.1 + 1, by dsimp [i]; omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hr_eq, hodd]
      exact deg3_three_bound hwm hwi hwp (by norm_num; linarith)

private lemma bdryNorm3_stepPred_le {J : ℕ} (hJ : InterpOrder.deg3.deg ≤ J) (z : Fin (J + 1) → ℝ) :
    bdryNorm (3 / 2) (fwdDiff (stepPred .deg3 J hJ z)) ≤
      (11 / 12 : ℝ) * bdryNorm (3 / 2) (fwdDiff z) := by
  have hJ3 : 3 ≤ J := hJ
  have hW : 0 ≤ bdryNorm (3 / 2) (fwdDiff z) := bdryNorm_nonneg (by norm_num) _
  refine bdryNorm_le_of (by norm_num) _ (by positivity) fun r ↦ ?_
  by_cases hr : r.1 ≤ 2 * J - 3
  · exact bdryNorm3_step_le_of_left hJ z r hr
  · let r' : Fin (2 * J) := ⟨2 * J - 1 - r.1, by have := r.isLt; omega⟩
    have hr' : r'.1 ≤ 2 * J - 3 := by dsimp [r']; have := r.isLt; omega
    have hrev := fwdDiff_revVec (stepPred .deg3 J hJ z) r'
    have hidx : (⟨2 * J - 1 - r'.1, by omega⟩ : Fin (2 * J)) = r :=
      Fin.ext (by dsimp [r']; omega)
    rw [hidx, stepPred_rev_deg3 hJ z] at hrev
    have habs : |fwdDiff (stepPred .deg3 J hJ z) r| =
        |fwdDiff (stepPred .deg3 J hJ (revVec z)) r'| := by rw [hrev, abs_neg]
    have hbw : bdryWeight (3 / 2) (2 * J) r = bdryWeight (3 / 2) (2 * J) r' := by
      simpa [r'] using (bdryWeight_rev (3 / 2) r).symm
    rw [habs, hbw, ← bdryNorm_neg_rev_fwdDiff (by norm_num) z]
    exact bdryNorm3_step_le_of_left hJ (revVec z) r' hr'

end Degree1And3

section Degree5OneAndTwoStep

private lemma deg5_step_zero {J : ℕ} (hJ : InterpOrder.deg5.deg ≤ J) (z : Fin (J + 1) → ℝ) :
    let d := fwdDiff z
    let e := fwdDiff (stepPred .deg5 J hJ z)
    e ⟨0, by have : 5 ≤ J := hJ; omega⟩ =
        (193 / 256 : ℝ) * d ⟨0, by have : 5 ≤ J := hJ; omega⟩ -
          (122 / 256 : ℝ) * d ⟨1, by have : 5 ≤ J := hJ; omega⟩ +
          (88 / 256 : ℝ) * d ⟨2, by have : 5 ≤ J := hJ; omega⟩ -
          (38 / 256 : ℝ) * d ⟨3, by have : 5 ≤ J := hJ; omega⟩ +
          (7 / 256 : ℝ) * d ⟨4, by have : 5 ≤ J := hJ; omega⟩ ∧
      e ⟨1, by have : 5 ≤ J := hJ; omega⟩ =
        (63 / 256 : ℝ) * d ⟨0, by have : 5 ≤ J := hJ; omega⟩ +
          (122 / 256 : ℝ) * d ⟨1, by have : 5 ≤ J := hJ; omega⟩ -
          (88 / 256 : ℝ) * d ⟨2, by have : 5 ≤ J := hJ; omega⟩ +
          (38 / 256 : ℝ) * d ⟨3, by have : 5 ≤ J := hJ; omega⟩ -
          (7 / 256 : ℝ) * d ⟨4, by have : 5 ≤ J := hJ; omega⟩ := by
  have hJ5 : 5 ≤ J := hJ
  intro d e
  have he0 : e ⟨0, by omega⟩ = interp1DOddVal .deg5 J hJ z ⟨0, by omega⟩ - z ⟨0, by omega⟩ := by
    simp only [e, fwdDiff]
    rw [show (⟨0 + 1, by omega⟩ : Fin (2 * J + 1)) = ⟨2 * 0 + 1, by omega⟩ from rfl,
      show (⟨0, by omega⟩ : Fin (2 * J + 1)) = ⟨2 * 0, by omega⟩ from rfl,
      stepPred_odd .deg5 J hJ z ⟨0, by omega⟩, stepPred_even .deg5 J hJ z ⟨0, by omega⟩]
  have he1 : e ⟨1, by omega⟩ = z ⟨1, by omega⟩ - interp1DOddVal .deg5 J hJ z ⟨0, by omega⟩ := by
    simp only [e, fwdDiff]
    rw [show (⟨1 + 1, by omega⟩ : Fin (2 * J + 1)) = ⟨2 * 1, by omega⟩ from rfl,
      show (⟨1, by omega⟩ : Fin (2 * J + 1)) = ⟨2 * 0 + 1, by omega⟩ from rfl,
      stepPred_even .deg5 J hJ z ⟨1, by omega⟩, stepPred_odd .deg5 J hJ z ⟨0, by omega⟩]
  rw [interp1DOddVal_deg5_of_zero hJ5 z rfl] at he0 he1
  simp only [d, fwdDiff]
  constructor <;> [rw [he0]; rw [he1]] <;> ring

private lemma deg5_step_one {J : ℕ} (hJ : InterpOrder.deg5.deg ≤ J) (z : Fin (J + 1) → ℝ) :
    let d := fwdDiff z
    let e := fwdDiff (stepPred .deg5 J hJ z)
    e ⟨2, by have : 5 ≤ J := hJ; omega⟩ =
        (7 / 256 : ℝ) * d ⟨0, by have : 5 ≤ J := hJ; omega⟩ +
          (158 / 256 : ℝ) * d ⟨1, by have : 5 ≤ J := hJ; omega⟩ -
          (52 / 256 : ℝ) * d ⟨2, by have : 5 ≤ J := hJ; omega⟩ +
          (18 / 256 : ℝ) * d ⟨3, by have : 5 ≤ J := hJ; omega⟩ -
          (3 / 256 : ℝ) * d ⟨4, by have : 5 ≤ J := hJ; omega⟩ ∧
      e ⟨3, by have : 5 ≤ J := hJ; omega⟩ =
        -(7 / 256 : ℝ) * d ⟨0, by have : 5 ≤ J := hJ; omega⟩ +
          (98 / 256 : ℝ) * d ⟨1, by have : 5 ≤ J := hJ; omega⟩ +
          (52 / 256 : ℝ) * d ⟨2, by have : 5 ≤ J := hJ; omega⟩ -
          (18 / 256 : ℝ) * d ⟨3, by have : 5 ≤ J := hJ; omega⟩ +
          (3 / 256 : ℝ) * d ⟨4, by have : 5 ≤ J := hJ; omega⟩ := by
  have hJ5 : 5 ≤ J := hJ
  intro d e
  have he2 : e ⟨2, by omega⟩ = interp1DOddVal .deg5 J hJ z ⟨1, by omega⟩ - z ⟨1, by omega⟩ := by
    simp only [e, fwdDiff]
    rw [show (⟨2 + 1, by omega⟩ : Fin (2 * J + 1)) = ⟨2 * 1 + 1, by omega⟩ from rfl,
      show (⟨2, by omega⟩ : Fin (2 * J + 1)) = ⟨2 * 1, by omega⟩ from rfl,
      stepPred_odd .deg5 J hJ z ⟨1, by omega⟩, stepPred_even .deg5 J hJ z ⟨1, by omega⟩]
  have he3 : e ⟨3, by omega⟩ = z ⟨2, by omega⟩ - interp1DOddVal .deg5 J hJ z ⟨1, by omega⟩ := by
    simp only [e, fwdDiff]
    rw [show (⟨3 + 1, by omega⟩ : Fin (2 * J + 1)) = ⟨2 * 2, by omega⟩ from rfl,
      show (⟨3, by omega⟩ : Fin (2 * J + 1)) = ⟨2 * 1 + 1, by omega⟩ from rfl,
      stepPred_even .deg5 J hJ z ⟨2, by omega⟩, stepPred_odd .deg5 J hJ z ⟨1, by omega⟩]
  rw [interp1DOddVal_deg5_of_one hJ5 z rfl] at he2 he3
  simp only [d, fwdDiff]
  constructor <;> [rw [he2]; rw [he3]] <;> ring

private lemma deg5_step_interior {J : ℕ} (hJ : InterpOrder.deg5.deg ≤ J) (z : Fin (J + 1) → ℝ)
    {i : Fin J} (h1 : 2 ≤ i.1) (h2 : i.1 + 3 ≤ J) :
    let d := fwdDiff z
    let e := fwdDiff (stepPred .deg5 J hJ z)
    e ⟨2 * i.1, by have := i.isLt; omega⟩ =
        -(3 / 256 : ℝ) * d ⟨i.1 - 2, by omega⟩ + (22 / 256 : ℝ) * d ⟨i.1 - 1, by omega⟩ +
          (128 / 256 : ℝ) * d i - (22 / 256 : ℝ) * d ⟨i.1 + 1, by omega⟩ +
          (3 / 256 : ℝ) * d ⟨i.1 + 2, by omega⟩ ∧
      e ⟨2 * i.1 + 1, by have := i.isLt; omega⟩ =
        (3 / 256 : ℝ) * d ⟨i.1 - 2, by omega⟩ - (22 / 256 : ℝ) * d ⟨i.1 - 1, by omega⟩ +
          (128 / 256 : ℝ) * d i + (22 / 256 : ℝ) * d ⟨i.1 + 1, by omega⟩ -
          (3 / 256 : ℝ) * d ⟨i.1 + 2, by omega⟩ := by
  have hJ5 : 5 ≤ J := hJ
  intro d e
  have hi := i.isLt
  have he0 : e ⟨2 * i.1, by omega⟩ = interp1DOddVal .deg5 J hJ z i - z ⟨i.1, by omega⟩ := by
    simp only [e, fwdDiff]
    rw [show (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * J + 1)) = ⟨2 * i.1 + 1, by omega⟩ from rfl,
      show (⟨2 * i.1, by omega⟩ : Fin (2 * J + 1)) = ⟨2 * i.1, by omega⟩ from rfl,
      stepPred_odd .deg5 J hJ z i, stepPred_even .deg5 J hJ z ⟨i.1, by omega⟩]
  have he1 : e ⟨2 * i.1 + 1, by omega⟩ =
      z ⟨i.1 + 1, by omega⟩ - interp1DOddVal .deg5 J hJ z i := by
    simp only [e, fwdDiff]
    rw [show (⟨2 * i.1 + 1 + 1, by omega⟩ : Fin (2 * J + 1)) =
        ⟨2 * (i.1 + 1), by omega⟩ from Fin.ext (by dsimp; omega),
      show (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * J + 1)) = ⟨2 * i.1 + 1, by omega⟩ from rfl,
      stepPred_even .deg5 J hJ z ⟨i.1 + 1, by omega⟩, stepPred_odd .deg5 J hJ z i]
  rw [interp1DOddVal_deg5_of_interior hJ5 z h1 h2] at he0 he1
  simp only [d, fwdDiff]
  have hza : z ⟨i.1 - 2 + 1, by omega⟩ = z ⟨i.1 - 1, by omega⟩ :=
    congrArg z (Fin.ext (by dsimp; omega))
  have hzb : z ⟨i.1 - 1 + 1, by omega⟩ = z ⟨i.1, by omega⟩ :=
    congrArg z (Fin.ext (by dsimp; omega))
  rw [hza, hzb]
  constructor <;> [rw [he0]; rw [he1]] <;> ring

private lemma deg5_step_two {J : ℕ} (hJ : InterpOrder.deg5.deg ≤ J) (z : Fin (J + 1) → ℝ) :
    let d := fwdDiff z
    let e := fwdDiff (stepPred .deg5 J hJ z)
    e ⟨4, by have : 5 ≤ J := hJ; omega⟩ =
        -(3 / 256 : ℝ) * d ⟨0, by have : 5 ≤ J := hJ; omega⟩ +
          (22 / 256 : ℝ) * d ⟨1, by have : 5 ≤ J := hJ; omega⟩ +
          (128 / 256 : ℝ) * d ⟨2, by have : 5 ≤ J := hJ; omega⟩ -
          (22 / 256 : ℝ) * d ⟨3, by have : 5 ≤ J := hJ; omega⟩ +
          (3 / 256 : ℝ) * d ⟨4, by have : 5 ≤ J := hJ; omega⟩ ∧
      e ⟨5, by have : 5 ≤ J := hJ; omega⟩ =
        (3 / 256 : ℝ) * d ⟨0, by have : 5 ≤ J := hJ; omega⟩ -
          (22 / 256 : ℝ) * d ⟨1, by have : 5 ≤ J := hJ; omega⟩ +
          (128 / 256 : ℝ) * d ⟨2, by have : 5 ≤ J := hJ; omega⟩ +
          (22 / 256 : ℝ) * d ⟨3, by have : 5 ≤ J := hJ; omega⟩ -
          (3 / 256 : ℝ) * d ⟨4, by have : 5 ≤ J := hJ; omega⟩ := by
  have hJ5 : 5 ≤ J := hJ
  simpa using deg5_step_interior hJ z (i := ⟨2, by omega⟩) (by dsimp; omega) (by omega)

private lemma deg5_step_three {J : ℕ} (hJ : 6 ≤ J) (hJd : InterpOrder.deg5.deg ≤ J)
    (z : Fin (J + 1) → ℝ) :
    let d := fwdDiff z
    let e := fwdDiff (stepPred .deg5 J hJd z)
    e ⟨6, by omega⟩ = -(3 / 256 : ℝ) * d ⟨1, by omega⟩ + (22 / 256 : ℝ) * d ⟨2, by omega⟩ +
        (128 / 256 : ℝ) * d ⟨3, by omega⟩ - (22 / 256 : ℝ) * d ⟨4, by omega⟩ +
        (3 / 256 : ℝ) * d ⟨5, by omega⟩ ∧
      e ⟨7, by omega⟩ = (3 / 256 : ℝ) * d ⟨1, by omega⟩ - (22 / 256 : ℝ) * d ⟨2, by omega⟩ +
        (128 / 256 : ℝ) * d ⟨3, by omega⟩ + (22 / 256 : ℝ) * d ⟨4, by omega⟩ -
        (3 / 256 : ℝ) * d ⟨5, by omega⟩ := by
  simpa using deg5_step_interior hJd z (i := ⟨3, by omega⟩) (by dsimp; omega) (by omega)

private lemma deg5_five_bound {b0 b1 b2 b3 b4 x0 x1 x2 x3 x4 c0 c1 c2 c3 c4 rhs : ℝ}
    (h0 : |x0| ≤ b0) (h1 : |x1| ≤ b1) (h2 : |x2| ≤ b2) (h3 : |x3| ≤ b3) (h4 : |x4| ≤ b4)
    (hc : |c0| * b0 + |c1| * b1 + |c2| * b2 + |c3| * b3 + |c4| * b4 ≤ rhs) :
    |c0 * x0 + c1 * x1 + c2 * x2 + c3 * x3 + c4 * x4| ≤ rhs := by
  calc
    |c0 * x0 + c1 * x1 + c2 * x2 + c3 * x3 + c4 * x4|
        ≤ |c0 * x0 + c1 * x1 + c2 * x2 + c3 * x3| + |c4 * x4| := abs_add_le _ _
    _ ≤ |c0 * x0 + c1 * x1 + c2 * x2| + |c3 * x3| + |c4 * x4| := by gcongr; exact abs_add_le _ _
    _ ≤ |c0 * x0 + c1 * x1| + |c2 * x2| + |c3 * x3| + |c4 * x4| := by gcongr; exact abs_add_le _ _
    _ ≤ |c0 * x0| + |c1 * x1| + |c2 * x2| + |c3 * x3| + |c4 * x4| := by gcongr; exact abs_add_le _ _
    _ = |c0| * |x0| + |c1| * |x1| + |c2| * |x2| + |c3| * |x3| + |c4| * |x4| := by
          simp only [abs_mul]
    _ ≤ |c0| * b0 + |c1| * b1 + |c2| * b2 + |c3| * b3 + |c4| * b4 := by gcongr
    _ ≤ rhs := hc

private lemma deg5_bdryNorm2_five_entries {J : ℕ} (hJ : 5 ≤ J) (d : Fin J → ℝ) :
    |d ⟨0, by omega⟩| ≤ 2 * bdryNorm 2 d ∧
      |d ⟨1, by omega⟩| ≤ bdryNorm 2 d ∧
      |d ⟨2, by omega⟩| ≤ bdryNorm 2 d ∧
      |d ⟨3, by omega⟩| ≤ bdryNorm 2 d ∧
      |d ⟨4, by omega⟩| ≤ 2 * bdryNorm 2 d :=
  ⟨abs_le_mul_bdryNorm (by norm_num) d ⟨0, by omega⟩,
   abs_le_bdryNorm_of_interior (by norm_num) d ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega),
   abs_le_bdryNorm_of_interior (by norm_num) d ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega),
   abs_le_bdryNorm_of_interior (by norm_num) d ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega),
   abs_le_mul_bdryNorm (by norm_num) d ⟨4, by omega⟩⟩

private lemma deg5_step_interior_bound_left {J : ℕ} (hJ : InterpOrder.deg5.deg ≤ J)
    (z : Fin (J + 1) → ℝ) (c : Fin (2 * J)) (hc1 : 2 ≤ c.1) (hc2 : c.1 ≤ 2 * J - 5) :
    |fwdDiff (stepPred .deg5 J hJ z) c| ≤ (31 / 32 : ℝ) * bdryNorm 2 (fwdDiff z) := by
  have hJ5 : 5 ≤ J := hJ
  let d := fwdDiff z
  let W := bdryNorm 2 d
  have hW : 0 ≤ W := bdryNorm_nonneg (by norm_num) _
  rcases Nat.lt_or_ge c.1 4 with hc4 | hc4
  · have ⟨h2, h3⟩ := deg5_step_one hJ z
    obtain ⟨hw0, hw1, hw2, hw3, hw4⟩ := deg5_bdryNorm2_five_entries hJ5 d
    interval_cases hrv : c.1
    · have hc_eq : c = ⟨2, by omega⟩ := Fin.ext hrv
      rw [hc_eq, h2]
      rw [show (7 / 256 : ℝ) * d ⟨0, by omega⟩ + (158 / 256 : ℝ) * d ⟨1, by omega⟩ -
          (52 / 256 : ℝ) * d ⟨2, by omega⟩ + (18 / 256 : ℝ) * d ⟨3, by omega⟩ -
          (3 / 256 : ℝ) * d ⟨4, by omega⟩ =
          (7 / 256 : ℝ) * d ⟨0, by omega⟩ + (158 / 256 : ℝ) * d ⟨1, by omega⟩ +
          (-(52 / 256 : ℝ)) * d ⟨2, by omega⟩ + (18 / 256 : ℝ) * d ⟨3, by omega⟩ +
          (-(3 / 256 : ℝ)) * d ⟨4, by omega⟩ from by ring]
      exact deg5_five_bound hw0 hw1 hw2 hw3 hw4 (by norm_num; linarith)
    · have hc_eq : c = ⟨3, by omega⟩ := Fin.ext hrv
      rw [hc_eq, h3]
      rw [show -(7 / 256 : ℝ) * d ⟨0, by omega⟩ + (98 / 256 : ℝ) * d ⟨1, by omega⟩ +
          (52 / 256 : ℝ) * d ⟨2, by omega⟩ - (18 / 256 : ℝ) * d ⟨3, by omega⟩ +
          (3 / 256 : ℝ) * d ⟨4, by omega⟩ =
          (-(7 / 256 : ℝ)) * d ⟨0, by omega⟩ + (98 / 256 : ℝ) * d ⟨1, by omega⟩ +
          (52 / 256 : ℝ) * d ⟨2, by omega⟩ + (-(18 / 256 : ℝ)) * d ⟨3, by omega⟩ +
          (3 / 256 : ℝ) * d ⟨4, by omega⟩ from by ring]
      exact deg5_five_bound hw0 hw1 hw2 hw3 hw4 (by norm_num; linarith)
  · let i : Fin J := ⟨c.1 / 2, by omega⟩
    have hi1 : 2 ≤ i.1 := by dsimp [i]; omega
    have hi2 : i.1 + 3 ≤ J := by dsimp [i]; omega
    have ⟨heven, hodd⟩ := deg5_step_interior hJ z hi1 hi2
    have hwm2 : |d ⟨i.1 - 2, by omega⟩| ≤ 2 * W :=
      abs_le_mul_bdryNorm (by norm_num) d ⟨i.1 - 2, by omega⟩
    have hwm1 : |d ⟨i.1 - 1, by omega⟩| ≤ W :=
      abs_le_bdryNorm_of_interior (by norm_num) d ⟨i.1 - 1, by omega⟩
        (by dsimp; omega) (by dsimp; omega)
    have hwi : |d i| ≤ W :=
      abs_le_bdryNorm_of_interior (by norm_num) d i (by omega) (by omega)
    have hwp1 : |d ⟨i.1 + 1, by omega⟩| ≤ W :=
      abs_le_bdryNorm_of_interior (by norm_num) d ⟨i.1 + 1, by omega⟩
        (by dsimp; omega) (by dsimp; omega)
    have hwp2 : |d ⟨i.1 + 2, by omega⟩| ≤ 2 * W :=
      abs_le_mul_bdryNorm (by norm_num) d ⟨i.1 + 2, by omega⟩
    by_cases hpar : c.1 % 2 = 0
    · have hc_eq : c = ⟨2 * i.1, by dsimp [i]; omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hc_eq, heven]
      rw [show -(3 / 256 : ℝ) * d ⟨i.1 - 2, by omega⟩ + (22 / 256 : ℝ) * d ⟨i.1 - 1, by omega⟩ +
          (128 / 256 : ℝ) * d i - (22 / 256 : ℝ) * d ⟨i.1 + 1, by omega⟩ +
          (3 / 256 : ℝ) * d ⟨i.1 + 2, by omega⟩ =
          (-(3 / 256 : ℝ)) * d ⟨i.1 - 2, by omega⟩ + (22 / 256 : ℝ) * d ⟨i.1 - 1, by omega⟩ +
          (128 / 256 : ℝ) * d i + (-(22 / 256 : ℝ)) * d ⟨i.1 + 1, by omega⟩ +
          (3 / 256 : ℝ) * d ⟨i.1 + 2, by omega⟩ from by ring]
      exact deg5_five_bound hwm2 hwm1 hwi hwp1 hwp2 (by norm_num; linarith)
    · have hc_eq : c = ⟨2 * i.1 + 1, by dsimp [i]; omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hc_eq, hodd]
      rw [show (3 / 256 : ℝ) * d ⟨i.1 - 2, by omega⟩ - (22 / 256 : ℝ) * d ⟨i.1 - 1, by omega⟩ +
          (128 / 256 : ℝ) * d i + (22 / 256 : ℝ) * d ⟨i.1 + 1, by omega⟩ -
          (3 / 256 : ℝ) * d ⟨i.1 + 2, by omega⟩ =
          (3 / 256 : ℝ) * d ⟨i.1 - 2, by omega⟩ + (-(22 / 256 : ℝ)) * d ⟨i.1 - 1, by omega⟩ +
          (128 / 256 : ℝ) * d i + (22 / 256 : ℝ) * d ⟨i.1 + 1, by omega⟩ +
          (-(3 / 256 : ℝ)) * d ⟨i.1 + 2, by omega⟩ from by ring]
      exact deg5_five_bound hwm2 hwm1 hwi hwp1 hwp2 (by norm_num; linarith)

private lemma deg5_step_interior_bound {J : ℕ} (hJ : InterpOrder.deg5.deg ≤ J)
    (z : Fin (J + 1) → ℝ) (c : Fin (2 * J)) (hc1 : 2 ≤ c.1) (hc2 : c.1 ≤ 2 * J - 3) :
    |fwdDiff (stepPred .deg5 J hJ z) c| ≤ (31 / 32 : ℝ) * bdryNorm 2 (fwdDiff z) := by
  have hJ5 : 5 ≤ J := hJ
  by_cases hc : c.1 ≤ 2 * J - 5
  · exact deg5_step_interior_bound_left hJ z c hc1 hc
  · let c' : Fin (2 * J) := ⟨2 * J - 1 - c.1, by have := c.isLt; omega⟩
    have hc'1 : 2 ≤ c'.1 := by dsimp [c']; omega
    have hc'2 : c'.1 ≤ 2 * J - 5 := by dsimp [c']; omega
    have hrev := fwdDiff_revVec (stepPred .deg5 J hJ z) c'
    have hidx : (⟨2 * J - 1 - c'.1, by omega⟩ : Fin (2 * J)) = c := Fin.ext (by dsimp [c']; omega)
    rw [hidx, stepPred_rev_deg5 hJ z] at hrev
    have habs : |fwdDiff (stepPred .deg5 J hJ z) c| =
        |fwdDiff (stepPred .deg5 J hJ (revVec z)) c'| := by rw [hrev, abs_neg]
    rw [habs, ← bdryNorm_neg_rev_fwdDiff (by norm_num) z]
    exact deg5_step_interior_bound_left hJ (revVec z) c' hc'1 hc'2

private lemma bdryNorm5_step_le_left {J : ℕ} (hJ : InterpOrder.deg5.deg ≤ J)
    (z : Fin (J + 1) → ℝ) (r : Fin (2 * J)) (hr : r.1 ≤ 2 * J - 3) :
    |fwdDiff (stepPred .deg5 J hJ z) r| ≤
      (7 / 4 : ℝ) * bdryNorm 2 (fwdDiff z) * bdryWeight 2 (2 * J) r := by
  have hJ5 : 5 ≤ J := hJ
  let d := fwdDiff z
  let W := bdryNorm 2 d
  have hW : 0 ≤ W := bdryNorm_nonneg (by norm_num) _
  by_cases hr2 : r.1 ≤ 1
  · have ⟨h0, h1⟩ := deg5_step_zero hJ z
    obtain ⟨hw0, hw1, hw2, hw3, hw4⟩ := deg5_bdryNorm2_five_entries hJ5 d
    interval_cases hrv : r.1
    · have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hrv
      rw [hr_eq, bdryWeight_zero 2 (by omega), h0]
      rw [show (193 / 256 : ℝ) * d ⟨0, by omega⟩ - (122 / 256 : ℝ) * d ⟨1, by omega⟩ +
          (88 / 256 : ℝ) * d ⟨2, by omega⟩ - (38 / 256 : ℝ) * d ⟨3, by omega⟩ +
          (7 / 256 : ℝ) * d ⟨4, by omega⟩ =
          (193 / 256 : ℝ) * d ⟨0, by omega⟩ + (-(122 / 256 : ℝ)) * d ⟨1, by omega⟩ +
          (88 / 256 : ℝ) * d ⟨2, by omega⟩ + (-(38 / 256 : ℝ)) * d ⟨3, by omega⟩ +
          (7 / 256 : ℝ) * d ⟨4, by omega⟩ from by ring]
      exact deg5_five_bound hw0 hw1 hw2 hw3 hw4 (by norm_num; linarith)
    · have hr_eq : r = ⟨1, by omega⟩ := Fin.ext hrv
      rw [hr_eq, bdryWeight_eq_one_of 2 (by dsimp; omega) (by omega), h1]
      rw [show (63 / 256 : ℝ) * d ⟨0, by omega⟩ + (122 / 256 : ℝ) * d ⟨1, by omega⟩ -
          (88 / 256 : ℝ) * d ⟨2, by omega⟩ + (38 / 256 : ℝ) * d ⟨3, by omega⟩ -
          (7 / 256 : ℝ) * d ⟨4, by omega⟩ =
          (63 / 256 : ℝ) * d ⟨0, by omega⟩ + (122 / 256 : ℝ) * d ⟨1, by omega⟩ +
          (-(88 / 256 : ℝ)) * d ⟨2, by omega⟩ + (38 / 256 : ℝ) * d ⟨3, by omega⟩ +
          (-(7 / 256 : ℝ)) * d ⟨4, by omega⟩ from by ring]
      exact deg5_five_bound hw0 hw1 hw2 hw3 hw4 (by norm_num; linarith)
  · rw [bdryWeight_eq_one_of 2 (by omega) (by omega)]
    exact (deg5_step_interior_bound hJ z r (by omega) hr).trans (by nlinarith)

private lemma bdryNorm5_stepPred_le {J : ℕ} (hJ : InterpOrder.deg5.deg ≤ J)
    (z : Fin (J + 1) → ℝ) :
    bdryNorm 2 (fwdDiff (stepPred .deg5 J hJ z)) ≤ (7 / 4 : ℝ) * bdryNorm 2 (fwdDiff z) := by
  have hJ5 : 5 ≤ J := hJ
  have hW : 0 ≤ bdryNorm 2 (fwdDiff z) := bdryNorm_nonneg (by norm_num) _
  refine bdryNorm_le_of (by norm_num) _ (by positivity) fun r ↦ ?_
  by_cases hr : r.1 ≤ 2 * J - 3
  · exact bdryNorm5_step_le_left hJ z r hr
  · let r' : Fin (2 * J) := ⟨2 * J - 1 - r.1, by have := r.isLt; omega⟩
    have hr' : r'.1 ≤ 2 * J - 3 := by dsimp [r']; have := r.isLt; omega
    have hrev := fwdDiff_revVec (stepPred .deg5 J hJ z) r'
    have hidx : (⟨2 * J - 1 - r'.1, by omega⟩ : Fin (2 * J)) = r := Fin.ext (by dsimp [r']; omega)
    rw [hidx, stepPred_rev_deg5 hJ z] at hrev
    have habs : |fwdDiff (stepPred .deg5 J hJ z) r| =
        |fwdDiff (stepPred .deg5 J hJ (revVec z)) r'| := by rw [hrev, abs_neg]
    have hbw : bdryWeight 2 (2 * J) r = bdryWeight 2 (2 * J) r' := by
      simpa [r'] using (bdryWeight_rev 2 r).symm
    rw [habs, hbw, ← bdryNorm_neg_rev_fwdDiff (by norm_num) z]
    exact bdryNorm5_step_le_left hJ (revVec z) r' hr'

private lemma deg5_two_step_left {J : ℕ} (hJ : InterpOrder.deg5.deg ≤ J)
    (hJ2 : InterpOrder.deg5.deg ≤ 2 * J) (z : Fin (J + 1) → ℝ)
    (r : Fin (2 * (2 * J))) (hr : r.1 ≤ 4 * J - 9) :
    |fwdDiff (stepPred .deg5 (2 * J) hJ2 (stepPred .deg5 J hJ z)) r| ≤
      (7785 / 8192 : ℝ) * bdryNorm 2 (fwdDiff z) * bdryWeight 2 (2 * (2 * J)) r := by
  have hJ5 : 5 ≤ J := hJ
  let z₁ := stepPred .deg5 J hJ z
  let e := fwdDiff z₁
  let f := fwdDiff (stepPred .deg5 (2 * J) hJ2 z₁)
  let d := fwdDiff z
  let W := bdryNorm 2 d
  have hW : 0 ≤ W := bdryNorm_nonneg (by norm_num) _
  by_cases hr8 : r.1 ≤ 7
  · obtain ⟨hw0, hw1, hw2, hw3, hw4⟩ := deg5_bdryNorm2_five_entries hJ5 d
    have ⟨he0, he1⟩ := deg5_step_zero hJ z
    have ⟨he2, he3⟩ := deg5_step_one hJ z
    have ⟨he4, he5⟩ := deg5_step_two hJ z
    have ⟨hf0, hf1⟩ := deg5_step_zero hJ2 z₁
    have ⟨hf2, hf3⟩ := deg5_step_one hJ2 z₁
    have ⟨hf4, hf5⟩ := deg5_step_two hJ2 z₁
    have ⟨hf6, hf7⟩ := deg5_step_three (J := 2 * J) (by omega) hJ2 z₁
    change |f r| ≤ _
    interval_cases hrv : r.1
    · have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hrv
      rw [hr_eq, bdryWeight_zero 2 (by omega)]
      have h_eq : f ⟨0, by omega⟩ = (3803 / 8192 : ℝ) * d ⟨0, by omega⟩ +
          (-(439 / 1024 : ℝ)) * d ⟨1, by omega⟩ + (1379 / 4096 : ℝ) * d ⟨2, by omega⟩ +
          (-(77 / 512 : ℝ)) * d ⟨3, by omega⟩ + (231 / 8192 : ℝ) * d ⟨4, by omega⟩ := by
        dsimp only [f, d]; rw [hf0]; dsimp only [z₁]; rw [he0, he1, he2, he3, he4]; ring
      rw [h_eq]
      exact deg5_five_bound hw0 hw1 hw2 hw3 hw4 (by norm_num; linarith)
    · have hr_eq : r = ⟨1, by omega⟩ := Fin.ext hrv
      rw [hr_eq, bdryWeight_eq_one_of 2 (by dsimp; omega) (by omega)]
      have h_eq : f ⟨1, by omega⟩ = (2373 / 8192 : ℝ) * d ⟨0, by omega⟩ +
          (-(49 / 1024 : ℝ)) * d ⟨1, by omega⟩ + (29 / 4096 : ℝ) * d ⟨2, by omega⟩ +
          (1 / 512 : ℝ) * d ⟨3, by omega⟩ + (-(7 / 8192 : ℝ)) * d ⟨4, by omega⟩ := by
        dsimp only [f, d]; rw [hf1]; dsimp only [z₁]; rw [he0, he1, he2, he3, he4]; ring
      rw [h_eq]
      exact deg5_five_bound hw0 hw1 hw2 hw3 hw4 (by norm_num; linarith)
    · have hr_eq : r = ⟨2, by omega⟩ := Fin.ext hrv
      rw [hr_eq, bdryWeight_eq_one_of 2 (by dsimp; omega) (by omega)]
      have h_eq : f ⟨2, by omega⟩ = (1353 / 8192 : ℝ) * d ⟨0, by omega⟩ +
          (93 / 512 : ℝ) * d ⟨1, by omega⟩ + (-(627 / 4096 : ℝ)) * d ⟨2, by omega⟩ +
          (71 / 1024 : ℝ) * d ⟨3, by omega⟩ + (-(107 / 8192 : ℝ)) * d ⟨4, by omega⟩ := by
        dsimp only [f, d]; rw [hf2]; dsimp only [z₁]; rw [he0, he1, he2, he3, he4]; ring
      rw [h_eq]
      exact deg5_five_bound hw0 hw1 hw2 hw3 hw4 (by norm_num; linarith)
    · have hr_eq : r = ⟨3, by omega⟩ := Fin.ext hrv
      rw [hr_eq, bdryWeight_eq_one_of 2 (by dsimp; omega) (by omega)]
      have h_eq : f ⟨3, by omega⟩ = (663 / 8192 : ℝ) * d ⟨0, by omega⟩ +
          (151 / 512 : ℝ) * d ⟨1, by omega⟩ + (-(781 / 4096 : ℝ)) * d ⟨2, by omega⟩ +
          (81 / 1024 : ℝ) * d ⟨3, by omega⟩ + (-(117 / 8192 : ℝ)) * d ⟨4, by omega⟩ := by
        dsimp only [f, d]; rw [hf3]; dsimp only [z₁]; rw [he0, he1, he2, he3, he4]; ring
      rw [h_eq]
      exact deg5_five_bound hw0 hw1 hw2 hw3 hw4 (by norm_num; linarith)
    · have hr_eq : r = ⟨4, by omega⟩ := Fin.ext hrv
      rw [hr_eq, bdryWeight_eq_one_of 2 (by dsimp; omega) (by omega)]
      have h_eq : f ⟨4, by omega⟩ = (231 / 8192 : ℝ) * d ⟨0, by omega⟩ +
          (331 / 1024 : ℝ) * d ⟨1, by omega⟩ + (-(601 / 4096 : ℝ)) * d ⟨2, by omega⟩ +
          (7 / 128 : ℝ) * d ⟨3, by omega⟩ + (-(77 / 8192 : ℝ)) * d ⟨4, by omega⟩ := by
        dsimp only [f, d]; rw [hf4]; dsimp only [z₁]; rw [he0, he1, he2, he3, he4]; ring
      rw [h_eq]
      exact deg5_five_bound hw0 hw1 hw2 hw3 hw4 (by norm_num; linarith)
    · have hr_eq : r = ⟨5, by omega⟩ := Fin.ext hrv
      rw [hr_eq, bdryWeight_eq_one_of 2 (by dsimp; omega) (by omega)]
      have h_eq : f ⟨5, by omega⟩ = (-(7 / 8192 : ℝ)) * d ⟨0, by omega⟩ +
          (301 / 1024 : ℝ) * d ⟨1, by omega⟩ + (-(231 / 4096 : ℝ)) * d ⟨2, by omega⟩ +
          (1 / 64 : ℝ) * d ⟨3, by omega⟩ + (-(19 / 8192 : ℝ)) * d ⟨4, by omega⟩ := by
        dsimp only [f, d]; rw [hf5]; dsimp only [z₁]; rw [he0, he1, he2, he3, he4]; ring
      rw [h_eq]
      exact deg5_five_bound hw0 hw1 hw2 hw3 hw4 (by norm_num; linarith)
    · have hr_eq : r = ⟨6, by omega⟩ := Fin.ext hrv
      rw [hr_eq, bdryWeight_eq_one_of 2 (by dsimp; omega) (by omega)]
      have h_eq : f ⟨6, by omega⟩ = (-(107 / 8192 : ℝ)) * d ⟨0, by omega⟩ +
          (59 / 256 : ℝ) * d ⟨1, by omega⟩ + (209 / 4096 : ℝ) * d ⟨2, by omega⟩ +
          (-(23 / 1024 : ℝ)) * d ⟨3, by omega⟩ + (33 / 8192 : ℝ) * d ⟨4, by omega⟩ := by
        dsimp only [f, d]; rw [hf6]; dsimp only [z₁]; rw [he1, he2, he3, he4, he5]; ring
      rw [h_eq]
      exact deg5_five_bound hw0 hw1 hw2 hw3 hw4 (by norm_num; linarith)
    · have hr_eq : r = ⟨7, by omega⟩ := Fin.ext hrv
      rw [hr_eq, bdryWeight_eq_one_of 2 (by dsimp; omega) (by omega)]
      have h_eq : f ⟨7, by omega⟩ = (-(117 / 8192 : ℝ)) * d ⟨0, by omega⟩ +
          (39 / 256 : ℝ) * d ⟨1, by omega⟩ + (623 / 4096 : ℝ) * d ⟨2, by omega⟩ +
          (-(49 / 1024 : ℝ)) * d ⟨3, by omega⟩ + (63 / 8192 : ℝ) * d ⟨4, by omega⟩ := by
        dsimp only [f, d]; rw [hf7]; dsimp only [z₁]; rw [he1, he2, he3, he4, he5]; ring
      rw [h_eq]
      exact deg5_five_bound hw0 hw1 hw2 hw3 hw4 (by norm_num; linarith)
  · let i : Fin (2 * J) := ⟨r.1 / 2, by omega⟩
    have hi1 : 2 ≤ i.1 := by dsimp [i]; omega
    have hi2 : i.1 + 3 ≤ 2 * J := by dsimp [i]; omega
    have ⟨heven, hodd⟩ := deg5_step_interior hJ2 z₁ hi1 hi2
    have hbw_r : bdryWeight 2 (2 * (2 * J)) r = 1 :=
      bdryWeight_eq_one_of 2 (by omega) (by omega)
    have hm2 : |e ⟨i.1 - 2, by omega⟩| ≤ (31 / 32 : ℝ) * W :=
      deg5_step_interior_bound hJ z ⟨i.1 - 2, by omega⟩ (by dsimp [i]; omega) (by dsimp [i]; omega)
    have hm1 : |e ⟨i.1 - 1, by omega⟩| ≤ (31 / 32 : ℝ) * W :=
      deg5_step_interior_bound hJ z ⟨i.1 - 1, by omega⟩ (by dsimp [i]; omega) (by dsimp [i]; omega)
    have hmi : |e i| ≤ (31 / 32 : ℝ) * W :=
      deg5_step_interior_bound hJ z i (by dsimp [i]; omega) (by dsimp [i]; omega)
    have hp1 : |e ⟨i.1 + 1, by omega⟩| ≤ (31 / 32 : ℝ) * W :=
      deg5_step_interior_bound hJ z ⟨i.1 + 1, by omega⟩ (by dsimp [i]; omega) (by dsimp [i]; omega)
    have hp2 : |e ⟨i.1 + 2, by omega⟩| ≤ (31 / 32 : ℝ) * W :=
      deg5_step_interior_bound hJ z ⟨i.1 + 2, by omega⟩ (by dsimp [i]; omega) (by dsimp [i]; omega)
    change |f r| ≤ _
    rw [hbw_r]
    by_cases hpar : r.1 % 2 = 0
    · have hr_eq : r = ⟨2 * i.1, by dsimp [i]; omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hr_eq]
      have h_eq : f ⟨2 * i.1, by omega⟩ =
          (-(3 / 256 : ℝ)) * e ⟨i.1 - 2, by omega⟩ + (22 / 256 : ℝ) * e ⟨i.1 - 1, by omega⟩ +
            (128 / 256 : ℝ) * e i + (-(22 / 256 : ℝ)) * e ⟨i.1 + 1, by omega⟩ +
            (3 / 256 : ℝ) * e ⟨i.1 + 2, by omega⟩ := by
        dsimp only [f]; rw [heven]; dsimp only [e]; ring
      rw [h_eq]
      exact deg5_five_bound hm2 hm1 hmi hp1 hp2 (by norm_num; linarith)
    · have hr_eq : r = ⟨2 * i.1 + 1, by dsimp [i]; omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hr_eq]
      have h_eq : f ⟨2 * i.1 + 1, by omega⟩ =
          (3 / 256 : ℝ) * e ⟨i.1 - 2, by omega⟩ + (-(22 / 256 : ℝ)) * e ⟨i.1 - 1, by omega⟩ +
            (128 / 256 : ℝ) * e i + (22 / 256 : ℝ) * e ⟨i.1 + 1, by omega⟩ +
            (-(3 / 256 : ℝ)) * e ⟨i.1 + 2, by omega⟩ := by
        dsimp only [f]; rw [hodd]; dsimp only [e]; ring
      rw [h_eq]
      exact deg5_five_bound hm2 hm1 hmi hp1 hp2 (by norm_num; linarith)

private lemma bdryNorm5_two_stepPred_le {J : ℕ} (hJ : InterpOrder.deg5.deg ≤ J)
    (hJ2 : InterpOrder.deg5.deg ≤ 2 * J) (z : Fin (J + 1) → ℝ) :
    bdryNorm 2 (fwdDiff (stepPred .deg5 (2 * J) hJ2 (stepPred .deg5 J hJ z))) ≤
      (7785 / 8192 : ℝ) * bdryNorm 2 (fwdDiff z) := by
  have hJ5 : 5 ≤ J := hJ
  have hW : 0 ≤ bdryNorm 2 (fwdDiff z) := bdryNorm_nonneg (by norm_num) _
  refine bdryNorm_le_of (by norm_num) _ (by positivity) fun r ↦ ?_
  by_cases hr : r.1 ≤ 4 * J - 9
  · exact deg5_two_step_left hJ hJ2 z r hr
  · let r' : Fin (2 * (2 * J)) := ⟨2 * (2 * J) - 1 - r.1, by have := r.isLt; omega⟩
    have hr' : r'.1 ≤ 4 * J - 9 := by dsimp [r']; have := r.isLt; omega
    have hrev := fwdDiff_revVec (stepPred .deg5 (2 * J) hJ2 (stepPred .deg5 J hJ z)) r'
    have hidx : (⟨2 * (2 * J) - 1 - r'.1, by omega⟩ : Fin (2 * (2 * J))) = r :=
      Fin.ext (by dsimp [r']; omega)
    rw [hidx, stepPred_rev_deg5 hJ2, stepPred_rev_deg5 hJ] at hrev
    have habs : |fwdDiff (stepPred .deg5 (2 * J) hJ2 (stepPred .deg5 J hJ z)) r| =
        |fwdDiff (stepPred .deg5 (2 * J) hJ2 (stepPred .deg5 J hJ (revVec z))) r'| := by
      rw [hrev, abs_neg]
    have hbw : bdryWeight 2 (2 * (2 * J)) r = bdryWeight 2 (2 * (2 * J)) r' := by
      simpa [r'] using (bdryWeight_rev 2 r).symm
    rw [habs, hbw, ← bdryNorm_neg_rev_fwdDiff (by norm_num) z]
    exact deg5_two_step_left hJ hJ2 (revVec z) r' hr'

end Degree5OneAndTwoStep

section TransportAndPropertyS

private lemma bdryNorm_fwdDiff_interp1DPred (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (k : ℕ) (z : Fin (gridCount J₀ k + 1) → ℝ) (w0 : ℝ) (hw0 : 1 ≤ w0) :
    bdryNorm w0 (fwdDiff (interp1DPred ord J₀ hJ k z)) =
      bdryNorm w0 (fwdDiff (stepPred ord (gridCount J₀ k) (hJ.trans (le_gridCount J₀ k)) z)) := by
  rw [interp1DPred_eq_castFin_stepPred ord J₀ hJ k z, fwdDiff_castFin]
  exact bdryNorm_castFin hw0 (gridCount_succ J₀ k).symm _

private lemma bdryNorm_fwdDiff_two_interp1DPred (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (k : ℕ) (z : Fin (gridCount J₀ k + 1) → ℝ) (w0 : ℝ) (hw0 : 1 ≤ w0)
    (hJ2 : ord.deg ≤ 2 * gridCount J₀ k) :
    bdryNorm w0 (fwdDiff (interp1DPred ord J₀ hJ (k + 1) (interp1DPred ord J₀ hJ k z))) =
      bdryNorm w0 (fwdDiff (stepPred ord (2 * gridCount J₀ k) hJ2
        (stepPred ord (gridCount J₀ k) (hJ.trans (le_gridCount J₀ k)) z))) := by
  have h₁ : 2 * gridCount J₀ k = gridCount J₀ (k + 1) := (gridCount_succ J₀ k).symm
  have h₂ : 2 * gridCount J₀ (k + 1) = gridCount J₀ (k + 1 + 1) :=
    (gridCount_succ J₀ (k + 1)).symm
  have h₁₂ : 2 * (2 * gridCount J₀ k) = gridCount J₀ (k + 1 + 1) := by omega
  let s₁ := stepPred ord (gridCount J₀ k) (hJ.trans (le_gridCount J₀ k)) z
  let s₂ := stepPred ord (2 * gridCount J₀ k) hJ2 s₁
  have hpred1 : interp1DPred ord J₀ hJ k z = castFin (congrArg (· + 1) h₁) s₁ :=
    interp1DPred_eq_castFin_stepPred ord J₀ hJ k z
  have hpred2 : interp1DPred ord J₀ hJ (k + 1) (interp1DPred ord J₀ hJ k z) =
      castFin (congrArg (· + 1) h₁₂) s₂ := by
    rw [interp1DPred_eq_castFin_stepPred ord J₀ hJ (k + 1) _, hpred1,
      stepPred_castFin ord h₁ hJ2 (hJ.trans (le_gridCount J₀ (k + 1))) s₁, castFin_castFin]
  rw [hpred2, fwdDiff_castFin]
  exact bdryNorm_castFin hw0 h₁₂ _

private noncomputable def predSeq (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (ℓ : ℕ)
    (z : Fin (gridCount J₀ ℓ + 1) → ℝ) (m : ℕ) : Fin (gridCount J₀ (ℓ + m) + 1) → ℝ :=
  (interp1DMRF ord J₀ hJ).predIter ℓ (ℓ + m) (Nat.le_add_right ℓ m) z

private lemma predSeq_zero (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (ℓ : ℕ)
    (z : Fin (gridCount J₀ ℓ + 1) → ℝ) : predSeq ord J₀ hJ ℓ z 0 = z := by
  dsimp only [predSeq]
  exact (DFunLike.congr_fun ((interp1DMRF ord J₀ hJ).predIter_self ℓ) z).trans rfl

private lemma predSeq_succ (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (ℓ : ℕ)
    (z : Fin (gridCount J₀ ℓ + 1) → ℝ) (m : ℕ) :
    predSeq ord J₀ hJ ℓ z (m + 1) =
      interp1DPred ord J₀ hJ (ℓ + m) (predSeq ord J₀ hJ ℓ z m) :=
  (DFunLike.congr_fun
    ((interp1DMRF ord J₀ hJ).predIter_succ_right (Nat.le_add_right ℓ m)) z).trans
    (DFunLike.congr_fun (interp1DMRF_pred ord J₀ hJ (ℓ + m)) _)

private lemma norm_predSeq_congr (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (ℓ : ℕ)
    (z : Fin (gridCount J₀ ℓ + 1) → ℝ) {m₁ m₂ : ℕ} (hm : m₁ = m₂) :
    ‖predSeq ord J₀ hJ ℓ z m₁‖ = ‖predSeq ord J₀ hJ ℓ z m₂‖ := by
  subst hm; rfl

private lemma norm_fwdDiff_predSeq_congr (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (ℓ : ℕ) (z : Fin (gridCount J₀ ℓ + 1) → ℝ) {m₁ m₂ : ℕ} (hm : m₁ = m₂) :
    ‖fwdDiff (predSeq ord J₀ hJ ℓ z m₁)‖ = ‖fwdDiff (predSeq ord J₀ hJ ℓ z m₂)‖ := by
  subst hm; rfl

private lemma bdryNorm_fwdDiff_predSeq_congr (w0 : ℝ) (ord : InterpOrder) (J₀ : ℕ)
    (hJ : ord.deg ≤ J₀) (ℓ : ℕ) (z : Fin (gridCount J₀ ℓ + 1) → ℝ) {m₁ m₂ : ℕ} (hm : m₁ = m₂) :
    bdryNorm w0 (fwdDiff (predSeq ord J₀ hJ ℓ z m₁)) =
      bdryNorm w0 (fwdDiff (predSeq ord J₀ hJ ℓ z m₂)) := by
  subst hm; rfl

private lemma predSeq_deg1_norm_le (J₀ : ℕ) (hJ : InterpOrder.deg1.deg ≤ J₀) (ℓ : ℕ)
    (z : Fin (gridCount J₀ ℓ + 1) → ℝ) (m : ℕ) :
    ‖predSeq .deg1 J₀ hJ ℓ z m‖ ≤ ‖z‖ := by
  induction m with
  | zero => rw [predSeq_zero]
  | succ m ih =>
    rw [predSeq_succ]
    exact (interp1DPred_deg1_norm_le J₀ hJ (ℓ + m) _).trans ih

private lemma predSeq_deg3_upper (J₀ : ℕ) (hJ : InterpOrder.deg3.deg ≤ J₀) (ℓ : ℕ)
    (z : Fin (gridCount J₀ ℓ + 1) → ℝ) (m : ℕ) :
    ‖predSeq .deg3 J₀ hJ ℓ z m‖ ≤ (34 - 33 * (11 / 12 : ℝ) ^ m) * ‖z‖ := by
  have hdiff : ∀ n : ℕ, bdryNorm (3 / 2) (fwdDiff (predSeq .deg3 J₀ hJ ℓ z n)) ≤
      (11 / 12 : ℝ) ^ n * bdryNorm (3 / 2) (fwdDiff z) := by
    intro n
    induction n with
    | zero => rw [predSeq_zero, pow_zero, one_mul]
    | succ n ih =>
      rw [predSeq_succ, bdryNorm_fwdDiff_interp1DPred .deg3 J₀ hJ (ℓ + n) _ (3 / 2) (by norm_num)]
      have hstep := bdryNorm3_stepPred_le (hJ.trans (le_gridCount J₀ (ℓ + n)))
        (predSeq .deg3 J₀ hJ ℓ z n)
      calc
        bdryNorm (3 / 2) (fwdDiff (stepPred .deg3 (gridCount J₀ (ℓ + n)) _ _))
            ≤ (11 / 12 : ℝ) * bdryNorm (3 / 2) (fwdDiff (predSeq .deg3 J₀ hJ ℓ z n)) := hstep
        _ ≤ (11 / 12 : ℝ) * ((11 / 12 : ℝ) ^ n * bdryNorm (3 / 2) (fwdDiff z)) := by
              gcongr
        _ = (11 / 12 : ℝ) ^ (n + 1) * bdryNorm (3 / 2) (fwdDiff z) := by rw [pow_succ']; ring
  induction m with
  | zero => rw [predSeq_zero, pow_zero]; norm_num
  | succ m ih =>
    have h1 : ‖predSeq .deg3 J₀ hJ ℓ z (m + 1)‖ ≤
        ‖predSeq .deg3 J₀ hJ ℓ z m‖ + ‖fwdDiff (predSeq .deg3 J₀ hJ ℓ z (m + 1))‖ := by
      rw [predSeq_succ]
      exact norm_interp1DPred_le_add_fwdDiff .deg3 J₀ hJ (ℓ + m) (predSeq .deg3 J₀ hJ ℓ z m)
    have h2 : ‖fwdDiff (predSeq .deg3 J₀ hJ ℓ z (m + 1))‖ ≤
        (3 / 2 : ℝ) * bdryNorm (3 / 2) (fwdDiff (predSeq .deg3 J₀ hJ ℓ z (m + 1))) :=
      norm_le_mul_bdryNorm (by norm_num) _
    have h3 : bdryNorm (3 / 2) (fwdDiff z) ≤ 2 * ‖z‖ :=
      (bdryNorm_le_norm (by norm_num) (fwdDiff z)).trans (norm_fwdDiff_le z)
    have h4 : ‖fwdDiff (predSeq .deg3 J₀ hJ ℓ z (m + 1))‖ ≤
        3 * (11 / 12 : ℝ) ^ (m + 1) * ‖z‖ := by
      have hm := hdiff (m + 1)
      have hpow : (0 : ℝ) ≤ (11 / 12 : ℝ) ^ (m + 1) := by positivity
      calc
        ‖fwdDiff (predSeq .deg3 J₀ hJ ℓ z (m + 1))‖
            ≤ (3 / 2 : ℝ) * ((11 / 12 : ℝ) ^ (m + 1) * bdryNorm (3 / 2) (fwdDiff z)) :=
              h2.trans (by gcongr)
        _ ≤ (3 / 2 : ℝ) * ((11 / 12 : ℝ) ^ (m + 1) * (2 * ‖z‖)) := by gcongr
        _ = 3 * (11 / 12 : ℝ) ^ (m + 1) * ‖z‖ := by ring
    calc
      ‖predSeq .deg3 J₀ hJ ℓ z (m + 1)‖
          ≤ ‖predSeq .deg3 J₀ hJ ℓ z m‖ + ‖fwdDiff (predSeq .deg3 J₀ hJ ℓ z (m + 1))‖ := h1
      _ ≤ (34 - 33 * (11 / 12 : ℝ) ^ m) * ‖z‖ + 3 * (11 / 12 : ℝ) ^ (m + 1) * ‖z‖ :=
            add_le_add ih h4
      _ = (34 - 33 * (11 / 12 : ℝ) ^ (m + 1)) * ‖z‖ := by rw [pow_succ']; ring

private lemma predSeq_deg5_upper (J₀ : ℕ) (hJ : InterpOrder.deg5.deg ≤ J₀) (ℓ : ℕ)
    (z : Fin (gridCount J₀ ℓ + 1) → ℝ) (m : ℕ) :
    ‖predSeq .deg5 J₀ hJ ℓ z m‖ ≤ (88891 / 407 : ℝ) * ‖z‖ := by
  let r : ℝ := 7785 / 8192
  let S : ℝ := 88484 / 407
  have heven_diff : ∀ q : ℕ, bdryNorm 2 (fwdDiff (predSeq .deg5 J₀ hJ ℓ z (2 * q))) ≤
      r ^ q * bdryNorm 2 (fwdDiff z) := by
    intro q
    induction q with
    | zero => rw [mul_zero, predSeq_zero, pow_zero, one_mul]
    | succ q ih =>
      have hq2 : 2 * (q + 1) = 2 * q + 2 := by omega
      have hJ2 : InterpOrder.deg5.deg ≤ 2 * gridCount J₀ (ℓ + 2 * q) := by
        have hJk : 5 ≤ gridCount J₀ (ℓ + 2 * q) := hJ.trans (le_gridCount J₀ (ℓ + 2 * q))
        change 5 ≤ 2 * gridCount J₀ (ℓ + 2 * q)
        omega
      rw [bdryNorm_fwdDiff_predSeq_congr 2 .deg5 J₀ hJ ℓ z hq2, predSeq_succ, predSeq_succ]
      change bdryNorm 2 (fwdDiff (interp1DPred .deg5 J₀ hJ (ℓ + 2 * q + 1)
          (interp1DPred .deg5 J₀ hJ (ℓ + 2 * q) (predSeq .deg5 J₀ hJ ℓ z (2 * q))))) ≤ _
      rw [bdryNorm_fwdDiff_two_interp1DPred .deg5 J₀ hJ (ℓ + 2 * q) _ 2 (by norm_num) hJ2]
      have hstep := bdryNorm5_two_stepPred_le (hJ.trans (le_gridCount J₀ (ℓ + 2 * q))) hJ2
        (predSeq .deg5 J₀ hJ ℓ z (2 * q))
      calc
        bdryNorm 2 (fwdDiff (stepPred .deg5 (2 * gridCount J₀ (ℓ + 2 * q)) hJ2 _))
            ≤ r * bdryNorm 2 (fwdDiff (predSeq .deg5 J₀ hJ ℓ z (2 * q))) := hstep
        _ ≤ r * (r ^ q * bdryNorm 2 (fwdDiff z)) := by gcongr
        _ = r ^ (q + 1) * bdryNorm 2 (fwdDiff z) := by rw [pow_succ']; ring
  have hodd_diff : ∀ q : ℕ, bdryNorm 2 (fwdDiff (predSeq .deg5 J₀ hJ ℓ z (2 * q + 1))) ≤
      (7 / 4 : ℝ) * r ^ q * bdryNorm 2 (fwdDiff z) := by
    intro q
    rw [predSeq_succ, bdryNorm_fwdDiff_interp1DPred .deg5 J₀ hJ (ℓ + 2 * q) _ 2 (by norm_num)]
    have hstep := bdryNorm5_stepPred_le (hJ.trans (le_gridCount J₀ (ℓ + 2 * q)))
      (predSeq .deg5 J₀ hJ ℓ z (2 * q))
    have hev := heven_diff q
    calc
      bdryNorm 2 (fwdDiff (stepPred .deg5 (gridCount J₀ (ℓ + 2 * q)) _ _))
          ≤ (7 / 4 : ℝ) * bdryNorm 2 (fwdDiff (predSeq .deg5 J₀ hJ ℓ z (2 * q))) := hstep
      _ ≤ (7 / 4 : ℝ) * (r ^ q * bdryNorm 2 (fwdDiff z)) := by gcongr
      _ = (7 / 4 : ℝ) * r ^ q * bdryNorm 2 (fwdDiff z) := by ring
  have hW0 : bdryNorm 2 (fwdDiff z) ≤ 2 * ‖z‖ :=
    (bdryNorm_le_norm (by norm_num) (fwdDiff z)).trans (norm_fwdDiff_le z)
  have heven_norm_diff : ∀ q : ℕ, ‖fwdDiff (predSeq .deg5 J₀ hJ ℓ z (2 * q))‖ ≤
      4 * r ^ q * ‖z‖ := fun q ↦ by
    have h1 : ‖fwdDiff (predSeq .deg5 J₀ hJ ℓ z (2 * q))‖ ≤
        2 * bdryNorm 2 (fwdDiff (predSeq .deg5 J₀ hJ ℓ z (2 * q))) :=
      norm_le_mul_bdryNorm (by norm_num) _
    have hrq : (0 : ℝ) ≤ r ^ q := by positivity
    calc
      ‖fwdDiff (predSeq .deg5 J₀ hJ ℓ z (2 * q))‖
          ≤ 2 * (r ^ q * bdryNorm 2 (fwdDiff z)) := h1.trans (by gcongr; exact heven_diff q)
      _ ≤ 2 * (r ^ q * (2 * ‖z‖)) := by gcongr
      _ = 4 * r ^ q * ‖z‖ := by ring
  have hodd_norm_diff : ∀ q : ℕ, ‖fwdDiff (predSeq .deg5 J₀ hJ ℓ z (2 * q + 1))‖ ≤
      7 * r ^ q * ‖z‖ := fun q ↦ by
    have h1 : ‖fwdDiff (predSeq .deg5 J₀ hJ ℓ z (2 * q + 1))‖ ≤
        2 * bdryNorm 2 (fwdDiff (predSeq .deg5 J₀ hJ ℓ z (2 * q + 1))) :=
      norm_le_mul_bdryNorm (by norm_num) _
    have hrq : (0 : ℝ) ≤ r ^ q := by positivity
    calc
      ‖fwdDiff (predSeq .deg5 J₀ hJ ℓ z (2 * q + 1))‖
          ≤ 2 * ((7 / 4 : ℝ) * r ^ q * bdryNorm 2 (fwdDiff z)) :=
            h1.trans (by gcongr; exact hodd_diff q)
      _ ≤ 2 * ((7 / 4 : ℝ) * r ^ q * (2 * ‖z‖)) := by gcongr
      _ = 7 * r ^ q * ‖z‖ := by ring
  have heven_norm : ∀ q : ℕ, ‖predSeq .deg5 J₀ hJ ℓ z (2 * q)‖ ≤
      (1 + S - S * r ^ q) * ‖z‖ := by
    intro q
    induction q with
    | zero => rw [mul_zero, predSeq_zero, pow_zero]; norm_num
    | succ q ih =>
      have hq2 : 2 * (q + 1) = 2 * q + 2 := by omega
      rw [norm_predSeq_congr .deg5 J₀ hJ ℓ z hq2]
      have hstep2 : ‖predSeq .deg5 J₀ hJ ℓ z (2 * q + 2)‖ ≤
          ‖predSeq .deg5 J₀ hJ ℓ z (2 * q + 1)‖ +
            ‖fwdDiff (predSeq .deg5 J₀ hJ ℓ z (2 * q + 2))‖ := by
        have hp := norm_interp1DPred_le_add_fwdDiff .deg5 J₀ hJ (ℓ + (2 * q + 1))
          (predSeq .deg5 J₀ hJ ℓ z (2 * q + 1))
        rwa [← predSeq_succ] at hp
      have hstep1 : ‖predSeq .deg5 J₀ hJ ℓ z (2 * q + 1)‖ ≤
          ‖predSeq .deg5 J₀ hJ ℓ z (2 * q)‖ +
            ‖fwdDiff (predSeq .deg5 J₀ hJ ℓ z (2 * q + 1))‖ := by
        have hp := norm_interp1DPred_le_add_fwdDiff .deg5 J₀ hJ (ℓ + 2 * q)
          (predSeq .deg5 J₀ hJ ℓ z (2 * q))
        rwa [← predSeq_succ] at hp
      have hd1 := hodd_norm_diff q
      have hd2 : ‖fwdDiff (predSeq .deg5 J₀ hJ ℓ z (2 * q + 2))‖ ≤ 4 * r ^ (q + 1) * ‖z‖ := by
        rw [← norm_fwdDiff_predSeq_congr .deg5 J₀ hJ ℓ z hq2]
        exact heven_norm_diff (q + 1)
      have hSr : S - (7 + 4 * r) = S * r := by dsimp [S, r]; norm_num
      calc
        ‖predSeq .deg5 J₀ hJ ℓ z (2 * q + 2)‖
            ≤ ‖predSeq .deg5 J₀ hJ ℓ z (2 * q)‖ +
                ‖fwdDiff (predSeq .deg5 J₀ hJ ℓ z (2 * q + 1))‖ +
                ‖fwdDiff (predSeq .deg5 J₀ hJ ℓ z (2 * q + 2))‖ := by linarith
        _ ≤ (1 + S - S * r ^ q) * ‖z‖ + 7 * r ^ q * ‖z‖ + 4 * r ^ (q + 1) * ‖z‖ := by
              linarith
        _ = (1 + S - (S - (7 + 4 * r)) * r ^ q) * ‖z‖ := by rw [pow_succ']; ring
        _ = (1 + S - S * r ^ (q + 1)) * ‖z‖ := by rw [hSr, pow_succ']; ring
  let q := m / 2
  by_cases hm : m % 2 = 0
  · have hm_eq : m = 2 * q := by omega
    rw [norm_predSeq_congr .deg5 J₀ hJ ℓ z hm_eq]
    have hq := heven_norm q
    have hrq : 0 ≤ S * r ^ q * ‖z‖ := by positivity
    dsimp only [S] at *
    exact hq.trans (by linarith)
  · have hm_eq : m = 2 * q + 1 := by omega
    rw [norm_predSeq_congr .deg5 J₀ hJ ℓ z hm_eq]
    have hstep1 : ‖predSeq .deg5 J₀ hJ ℓ z (2 * q + 1)‖ ≤
        ‖predSeq .deg5 J₀ hJ ℓ z (2 * q)‖ +
          ‖fwdDiff (predSeq .deg5 J₀ hJ ℓ z (2 * q + 1))‖ := by
      have hp := norm_interp1DPred_le_add_fwdDiff .deg5 J₀ hJ (ℓ + 2 * q)
        (predSeq .deg5 J₀ hJ ℓ z (2 * q))
      rwa [← predSeq_succ] at hp
    have hq := heven_norm q
    have hd1 := hodd_norm_diff q
    have h7 : (7 : ℝ) ≤ S := by dsimp [S]; norm_num
    have hpos : 0 ≤ (S - 7) * r ^ q * ‖z‖ := by positivity
    calc
      ‖predSeq .deg5 J₀ hJ ℓ z (2 * q + 1)‖
          ≤ (1 + S - S * r ^ q) * ‖z‖ + 7 * r ^ q * ‖z‖ := by linarith
      _ = (1 + S) * ‖z‖ - (S - 7) * r ^ q * ‖z‖ := by ring
      _ ≤ (1 + S) * ‖z‖ := by linarith
      _ = (88891 / 407 : ℝ) * ‖z‖ := by dsimp [S]; norm_num

private lemma interp1DMRF_pred_apply (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) (k : ℕ)
    (z : Fin ((interp1DMRF ord J₀ hJ).dim k) → ℝ) :
    (interp1DMRF ord J₀ hJ).pred k z = interp1DPred ord J₀ hJ k z := rfl

private lemma interp1DMRF_predIter_self_apply (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    (ℓ : ℕ) (z : Fin (gridCount J₀ ℓ + 1) → ℝ) :
    (interp1DMRF ord J₀ hJ).predIter ℓ ℓ le_rfl z = z :=
  DFunLike.congr_fun ((interp1DMRF ord J₀ hJ).predIter_self ℓ) z

private lemma interp1DMRF_predIter_succ_right_apply (ord : InterpOrder) (J₀ : ℕ)
    (hJ : ord.deg ≤ J₀) {ℓ k : ℕ} (hℓk : ℓ ≤ k) (z : Fin (gridCount J₀ ℓ + 1) → ℝ) :
    (interp1DMRF ord J₀ hJ).predIter ℓ (k + 1) (hℓk.trans k.le_succ) z =
      interp1DPred ord J₀ hJ k ((interp1DMRF ord J₀ hJ).predIter ℓ k hℓk z) :=
  (DFunLike.congr_fun ((interp1DMRF ord J₀ hJ).predIter_succ_right hℓk) z).trans
    (interp1DMRF_pred_apply ord J₀ hJ k _)

/-- Lower stability bound `‖z‖ ≤ ‖P_ℓ^k z‖` for the 1D interpolatory MRF
(, first inequality). -/
theorem interp1D_predIter_lower (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k) (z : Fin (gridCount J₀ ℓ + 1) → ℝ) :
    ‖z‖ ≤ ‖(interp1DMRF ord J₀ hJ).predIter ℓ k hℓk z‖ := by
  induction k with
  | zero =>
    obtain rfl : ℓ = 0 := Nat.le_zero.mp hℓk
    exact (interp1DMRF_predIter_self_apply ord J₀ hJ 0 z).symm ▸ le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hℓk with rfl | hlt
    · exact (interp1DMRF_predIter_self_apply ord J₀ hJ (k + 1) z).symm ▸ le_rfl
    · have hℓk' : ℓ ≤ k := Nat.lt_succ_iff.mp hlt
      rw [interp1DMRF_predIter_succ_right_apply ord J₀ hJ hℓk' z]
      exact (ih hℓk').trans (norm_le_interp1DPred ord J₀ hJ k _)

/-- Uniform upper stability bound `‖P_ℓ^k z‖ ≤ C * ‖z‖` for the 1D interpolatory MRF
(, second inequality), proved unconditionally under standard Lean
axioms with `C` independent of `ℓ`, `k`, and `J₀`. -/
theorem interp1D_predIter_upper (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ℓ k : ℕ) (hℓk : ℓ ≤ k) (z : Fin (gridCount J₀ ℓ + 1) → ℝ),
      ‖(interp1DMRF ord J₀ hJ).predIter ℓ k hℓk z‖ ≤ C * ‖z‖ := by
  cases ord with
  | deg1 =>
    refine ⟨1, zero_lt_one, fun ℓ k hℓk z ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hℓk
    exact (predSeq_deg1_norm_le J₀ hJ ℓ z m).trans_eq (one_mul _).symm
  | deg3 =>
    refine ⟨34, by norm_num, fun ℓ k hℓk z ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hℓk
    have hm := predSeq_deg3_upper J₀ hJ ℓ z m
    have hpos : (0 : ℝ) ≤ 33 * (11 / 12 : ℝ) ^ m * ‖z‖ := by positivity
    exact hm.trans (by linarith)
  | deg5 =>
    refine ⟨88891 / 407, by norm_num, fun ℓ k hℓk z ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hℓk
    exact predSeq_deg5_upper J₀ hJ ℓ z m

/-- Property S holds unconditionally for `interp1DMRF ord J₀ hJ`
with `d₁ = 1` and explicit uniform `d₂ > 0`. -/
theorem interp1DMRF_hasPropertyS (ord : InterpOrder) (J₀ : ℕ) (hJ : ord.deg ≤ J₀) :
    ∃ d₂ : ℝ, 0 < d₂ ∧ (interp1DMRF ord J₀ hJ).HasPropertyS 1 d₂ := by
  obtain ⟨C, hC_pos, hC⟩ := interp1D_predIter_upper ord J₀ hJ
  refine ⟨C, hC_pos, (LinearMultiresolution.hasPropertyS_iff _ _ _).mpr
    ⟨zero_lt_one, hC_pos, fun ℓ k _ hℓk z ↦ ⟨?_, hC ℓ k hℓk z⟩⟩⟩
  rw [one_mul]
  exact interp1D_predIter_lower ord J₀ hJ hℓk z

end TransportAndPropertyS

end Papers.arxiv_2207_12136
