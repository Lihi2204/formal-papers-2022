module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seamus P. Albion, "Universal characters
   twisted by roots of unity", arXiv:2212.07343, https://arxiv.org/abs/2212.07343, DOI:
   https://doi.org/10.5802/alco.320. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.FrobeniusSplit
public import PaperLib.Combinatorics.SymmetricFunction.RationalCharacter
public import PaperLib.Combinatorics.Young.RibbonTiling
public import PaperLib.Combinatorics.Young.RowLens

/-!
# Shared Definitions for `arXiv:2212.07343v3`

This module defines the paper-specific sign exponents, supersymmetric hook Schur embeddings, and
row-shifted and row-sliced Young diagram constructors for Seamus P. Albion, *Universal characters
twisted by roots of unity*, `arXiv:2212.07343v3` (Algebr. Comb. 6 (2023), no. 6, 1653–1676), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2212_07343.epsOrthogonal`,
  `Papers.arxiv_2212_07343.epsSymplectic`,
  `Papers.arxiv_2212_07343.epsOddOrthogonal`:
  sign exponents $\varepsilon^{\mathrm{o}}_{\lambda; nt}$,
  $\varepsilon^{\mathrm{sp}}_{\lambda; nt}$, and $\varepsilon^{\mathrm{so}}_{\lambda; nt}$.
- `Papers.arxiv_2212_07343.supersymAlgHom`,
  `Papers.arxiv_2212_07343.supersymHsymmZ`,
  `Papers.arxiv_2212_07343.hookSkewSchur`:
  plethystic supersymmetric embedding $f \mapsto f[X - \varepsilon Y]$, complete homogeneous
  supersymmetric generators $h_m[X - \varepsilon Y]$, and skew hook Schur functions
  $s_{\lambda/\mu}[X - \varepsilon Y]$.
- `Papers.arxiv_2212_07343.shiftOnesDiagram`,
  `Papers.arxiv_2212_07343.takeRowsDiagram`,
  `Papers.arxiv_2212_07343.dropFirstRowDiagram`,
  `Papers.arxiv_2212_07343.predRowsTuple`,
  `Papers.arxiv_2212_07343.predRowsDiagram`:
  partition row-shift and row-slice operations $\lambda + 1^n$, $(\lambda_1, \dots, \lambda_n)$,
  $(\lambda_2, \dots, \lambda_{n+1})$, and $(\lambda_1 - 1, \dots, \lambda_m - 1)$.

## Source correspondence

Source file: `main.tex` (`arXiv:2212.07343v3`)

- Theorem `\label{Thm_AK_o}` (`main.tex:753–759`): `epsOrthogonal`.
- Theorem `\label{Thm_AK_sp}` (`main.tex:777–782`): `epsSymplectic`.
- Theorem `\label{Thm_AK_so}` (`main.tex:803–808`): `epsOddOrthogonal`.
- Section 6.2 (`main.tex:1690–1699`): `supersymAlgHom`, `supersymHsymmZ`, `hookSkewSchur`.
- Section 6.3 `\label{Sec_CK}` (`main.tex:1709–1734`): `shiftOnesDiagram`, `takeRowsDiagram`,
  `dropFirstRowDiagram`, `predRowsTuple`, `predRowsDiagram`.
-/

public section

namespace Papers.arxiv_2212_07343

open scoped BigOperators Finset
open TauCeti TauCeti.SymmetricFunction

/-! ### 1. Classical factorization sign exponents -/

/-- Orthogonal universal character sign exponent $\varepsilon^{\mathrm{o}}_{\lambda; nt}$:
$\sum_{r = \lfloor(t + 2)/2\rfloor}^{t - 1} \binom{m_r(\lambda; nt) + 1}{2}
+ \mathrm{rk}(\mathrm{core}_t(\lambda))$, plus
$\binom{n + 1}{2} + n\,\mathrm{rk}(\mathrm{core}_t(\lambda))$ when $t$ is even. -/
noncomputable def epsOrthogonal (t : ℕ) (lam : YoungDiagram) (n : ℕ) : ℕ :=
  (∑ r ∈ Finset.Ico ((t + 2) / 2) t, (lam.runnerCount t (n * t) r + 1).choose 2) +
    (lam.macdonaldCore t).durfee +
    if 2 ∣ t then (n + 1).choose 2 + n * (lam.macdonaldCore t).durfee else 0

theorem epsOrthogonal_def (t : ℕ) (lam : YoungDiagram) (n : ℕ) :
    epsOrthogonal t lam n =
      (∑ r ∈ Finset.Ico ((t + 2) / 2) t, (lam.runnerCount t (n * t) r + 1).choose 2) +
        (lam.macdonaldCore t).durfee +
        if 2 ∣ t then (n + 1).choose 2 + n * (lam.macdonaldCore t).durfee else 0 :=
  (rfl)

/-- Symplectic universal character sign exponent $\varepsilon^{\mathrm{sp}}_{\lambda; nt}$:
$\sum_{r = \lfloor t/2 \rfloor}^{t - 2} \binom{m_r(\lambda; nt) + 1}{2}$, plus
$\binom{n + 1}{2} + n\,\mathrm{rk}(\mathrm{core}_t(\lambda))$ when $t$ is even. -/
noncomputable def epsSymplectic (t : ℕ) (lam : YoungDiagram) (n : ℕ) : ℕ :=
  (∑ r ∈ Finset.Ico (t / 2) (t - 1), (lam.runnerCount t (n * t) r + 1).choose 2) +
    if 2 ∣ t then (n + 1).choose 2 + n * (lam.macdonaldCore t).durfee else 0

theorem epsSymplectic_def (t : ℕ) (lam : YoungDiagram) (n : ℕ) :
    epsSymplectic t lam n =
      (∑ r ∈ Finset.Ico (t / 2) (t - 1), (lam.runnerCount t (n * t) r + 1).choose 2) +
        if 2 ∣ t then (n + 1).choose 2 + n * (lam.macdonaldCore t).durfee else 0 :=
  (rfl)

/-- Odd-orthogonal universal character sign exponent $\varepsilon^{\mathrm{so}}_{\lambda; nt}$:
$\sum_{r = \lfloor(t + 1)/2\rfloor}^{t - 1} \binom{m_r(\lambda; nt) + 1}{2}$, plus
$n\,\mathrm{rk}(\mathrm{core}_t(\lambda))$ when $t$ is odd. -/
noncomputable def epsOddOrthogonal (t : ℕ) (lam : YoungDiagram) (n : ℕ) : ℕ :=
  (∑ r ∈ Finset.Ico ((t + 1) / 2) t, (lam.runnerCount t (n * t) r + 1).choose 2) +
    if 2 ∣ t then 0 else n * (lam.macdonaldCore t).durfee

theorem epsOddOrthogonal_def (t : ℕ) (lam : YoungDiagram) (n : ℕ) :
    epsOddOrthogonal t lam n =
      (∑ r ∈ Finset.Ico ((t + 1) / 2) t, (lam.runnerCount t (n * t) r + 1).choose 2) +
        if 2 ∣ t then 0 else n * (lam.macdonaldCore t).durfee :=
  (rfl)

/-! ### 2. Supersymmetric complete homogeneous and skew hook Schur functions -/

section Supersymmetric
variable (R : Type*) [CommRing R]

/-- Plethystic supersymmetric algebra homomorphism
$\Lambda_R \to \Lambda_R \otimes_R \Lambda_R$ sending $f \mapsto f[X - \varepsilon Y]$,
characterized on complete homogeneous generators by
$h_r \mapsto \sum_{j = 0}^r h_j(X) \otimes e_{r - j}(Y)$. -/
noncomputable def supersymAlgHom : SymmetricFunction R →ₐ[R] BiSym R :=
  plethysmAdd (inlX R) ((inrY R).comp (omega R).toAlgHom)

theorem supersymAlgHom_def :
    supersymAlgHom R = plethysmAdd (inlX R) ((inrY R).comp (omega R).toAlgHom) :=
  (rfl)

/-- Integer-indexed complete homogeneous supersymmetric function
$h_m[X - \varepsilon Y] \in \Lambda_R \otimes_R \Lambda_R$. -/
noncomputable def supersymHsymmZ (m : ℤ) : BiSym R :=
  supersymAlgHom R (hsymmZ R m)

theorem supersymHsymmZ_def (m : ℤ) :
    supersymHsymmZ R m = supersymAlgHom R (hsymmZ R m) :=
  (rfl)

/-- Supersymmetric skew hook Schur function
$s_{\lambda/\mu}[X - \varepsilon Y] \in \Lambda_R \otimes_R \Lambda_R$ for outer diagram `lam`
and inner diagram `mu`. -/
noncomputable def hookSkewSchur (lam mu : YoungDiagram) : BiSym R :=
  supersymAlgHom R (DirectSum.of _ (lam.card - mu.card) (stableSkewSchur R mu lam))

theorem hookSkewSchur_def (lam mu : YoungDiagram) :
    hookSkewSchur R lam mu =
      supersymAlgHom R (DirectSum.of _ (lam.card - mu.card) (stableSkewSchur R mu lam)) :=
  (rfl)

variable {R}

@[simp, grind =]
theorem supersymHsymmZ_zero : supersymHsymmZ R 0 = 1 := by
  rw [supersymHsymmZ_def, hsymmZ_zero, map_one]

@[simp, grind =]
theorem supersymHsymmZ_of_neg {m : ℤ} (hm : m < 0) : supersymHsymmZ R m = 0 := by
  rw [supersymHsymmZ_def, hsymmZ_of_neg hm, map_zero]

/-- Explicit expansion $h_r[X - \varepsilon Y] = \sum_{j = 0}^r h_j(X) \otimes e_{r - j}(Y)$. -/
theorem supersymHsymmZ_natCast (r : ℕ) :
    supersymHsymmZ R (r : ℤ) =
      ∑ j ∈ Finset.range (r + 1),
        inlX R (DirectSum.of _ j (stableHsymm R j)) *
          inrY R (DirectSum.of _ (r - j) (stableEsymm R (r - j))) := by
  rw [supersymHsymmZ_def, hsymmZ_natCast, supersymAlgHom_def,
    plethysmAdd_of_stableHsymm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [omega_of_stableHsymm]

/-- Jacobi–Trudi determinantal formula for $s_{\lambda/\mu}[X - \varepsilon Y]$ for all
$n \ge \max(\ell(\lambda), \ell(\mu))$. -/
theorem hookSkewSchur_eq_det (lam mu : YoungDiagram) {n : ℕ}
    (hlam : lam.colLen 0 ≤ n) (hmu : mu.colLen 0 ≤ n) :
    hookSkewSchur R lam mu =
      (Matrix.of fun i j : Fin n ↦
        supersymHsymmZ R ((lam.rowLen i : ℤ) - (mu.rowLen j : ℤ) - i + j)).det := by
  rw [hookSkewSchur_def, of_stableSkewSchur_eq_det_hsymmZ mu lam hmu hlam, AlgHom.map_det]
  congr 1
  ext i j
  rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply,
    supersymHsymmZ_def]
  exact congrArg (fun m ↦ supersymAlgHom R (hsymmZ R m)) (by ring)

end Supersymmetric

/-! ### 3. Row-shifted and row-sliced Young diagrams for rational factorizations -/

/-- The shifted Young diagram $\lambda + 1^n = (\lambda_0 + 1, \dots, \lambda_{n-1} + 1)$
obtained by adding $1$ to each of the first $n$ rows of `lam` (and $0$ thereafter). -/
def shiftOnesDiagram (n : ℕ) (lam : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin n ↦ lam.rowLen i.1 + 1)
    (fun _ _ hij ↦ Nat.add_le_add_right (lam.rowLen_anti _ _ hij) 1)

theorem shiftOnesDiagram_def (n : ℕ) (lam : YoungDiagram) :
    shiftOnesDiagram n lam =
      YoungDiagram.ofRowLensFin (fun i : Fin n ↦ lam.rowLen i.1 + 1)
        (fun _ _ hij ↦ Nat.add_le_add_right (lam.rowLen_anti _ _ hij) 1) :=
  (rfl)

@[simp, grind =]
theorem rowLen_shiftOnesDiagram (n : ℕ) (lam : YoungDiagram) (i : ℕ) :
    (shiftOnesDiagram n lam).rowLen i = if i < n then lam.rowLen i + 1 else 0 := by
  rw [shiftOnesDiagram_def]
  by_cases hi : i < n
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hi hnot]
    exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hi]
    exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.le_of_not_lt hi)

theorem colLen_shiftOnesDiagram_le (n : ℕ) (lam : YoungDiagram) :
    (shiftOnesDiagram n lam).colLen 0 ≤ n := by
  rw [shiftOnesDiagram_def]
  exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _

/-- The Young diagram $(\lambda_0, \dots, \lambda_{n-1})$ obtained by retaining the first $n$
rows of `lam`. -/
def takeRowsDiagram (n : ℕ) (lam : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin n ↦ lam.rowLen i.1)
    (fun _ _ hij ↦ lam.rowLen_anti _ _ hij)

theorem takeRowsDiagram_def (n : ℕ) (lam : YoungDiagram) :
    takeRowsDiagram n lam =
      YoungDiagram.ofRowLensFin (fun i : Fin n ↦ lam.rowLen i.1)
        (fun _ _ hij ↦ lam.rowLen_anti _ _ hij) :=
  (rfl)

@[simp, grind =]
theorem rowLen_takeRowsDiagram (n : ℕ) (lam : YoungDiagram) (i : ℕ) :
    (takeRowsDiagram n lam).rowLen i = if i < n then lam.rowLen i else 0 := by
  rw [takeRowsDiagram_def]
  by_cases hi : i < n
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hi hnot]
    exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hi]
    exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.le_of_not_lt hi)

theorem colLen_takeRowsDiagram_le (n : ℕ) (lam : YoungDiagram) :
    (takeRowsDiagram n lam).colLen 0 ≤ n := by
  rw [takeRowsDiagram_def]
  exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _

theorem takeRowsDiagram_eq_self {n : ℕ} {lam : YoungDiagram} (h : lam.colLen 0 ≤ n) :
    takeRowsDiagram n lam = lam := by
  rw [takeRowsDiagram_def]
  exact YoungDiagram.ofRowLensFin_rowLen lam h

/-- The Young diagram $(\lambda_1, \dots, \lambda_n)$ obtained by dropping row $0$ of `lam` and
retaining the next $n$ rows. -/
def dropFirstRowDiagram (n : ℕ) (lam : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin n ↦ lam.rowLen (i.1 + 1))
    (fun _ _ hij ↦ lam.rowLen_anti _ _ (Nat.add_le_add_right hij 1))

theorem dropFirstRowDiagram_def (n : ℕ) (lam : YoungDiagram) :
    dropFirstRowDiagram n lam =
      YoungDiagram.ofRowLensFin (fun i : Fin n ↦ lam.rowLen (i.1 + 1))
        (fun _ _ hij ↦ lam.rowLen_anti _ _ (Nat.add_le_add_right hij 1)) :=
  (rfl)

@[simp, grind =]
theorem rowLen_dropFirstRowDiagram (n : ℕ) (lam : YoungDiagram) (i : ℕ) :
    (dropFirstRowDiagram n lam).rowLen i = if i < n then lam.rowLen (i + 1) else 0 := by
  rw [dropFirstRowDiagram_def]
  by_cases hi : i < n
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hi hnot]
    exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hi]
    exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.le_of_not_lt hi)

theorem colLen_dropFirstRowDiagram_le (n : ℕ) (lam : YoungDiagram) :
    (dropFirstRowDiagram n lam).colLen 0 ≤ n := by
  rw [dropFirstRowDiagram_def]
  exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _

/-- The integer staircase tuple $(\lambda_0 - 1, \dots, \lambda_{m-1} - 1) \in \mathbb{Z}^m$. -/
def predRowsTuple (m : ℕ) (lam : YoungDiagram) : Fin m → ℤ :=
  fun i ↦ (lam.rowLen i.1 : ℤ) - 1

theorem predRowsTuple_def (m : ℕ) (lam : YoungDiagram) :
    predRowsTuple m lam = fun i ↦ (lam.rowLen i.1 : ℤ) - 1 :=
  (rfl)

@[simp, grind =]
theorem predRowsTuple_apply (m : ℕ) (lam : YoungDiagram) (i : Fin m) :
    predRowsTuple m lam i = (lam.rowLen i.1 : ℤ) - 1 :=
  (rfl)

/-- The Young diagram $(\max(\lambda_0 - 1, 0), \dots, \max(\lambda_{m-1} - 1, 0))$, which agrees
with `predRowsTuple m lam` whenever row $m - 1$ of `lam` is nonempty. -/
def predRowsDiagram (m : ℕ) (lam : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin m ↦ lam.rowLen i.1 - 1)
    (fun _ _ hij ↦ Nat.sub_le_sub_right (lam.rowLen_anti _ _ hij) 1)

theorem predRowsDiagram_def (m : ℕ) (lam : YoungDiagram) :
    predRowsDiagram m lam =
      YoungDiagram.ofRowLensFin (fun i : Fin m ↦ lam.rowLen i.1 - 1)
        (fun _ _ hij ↦ Nat.sub_le_sub_right (lam.rowLen_anti _ _ hij) 1) :=
  (rfl)

@[simp, grind =]
theorem rowLen_predRowsDiagram (m : ℕ) (lam : YoungDiagram) (i : ℕ) :
    (predRowsDiagram m lam).rowLen i = if i < m then lam.rowLen i - 1 else 0 := by
  rw [predRowsDiagram_def]
  by_cases hi : i < m
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hi hnot]
    exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hi]
    exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.le_of_not_lt hi)

theorem colLen_predRowsDiagram_le (m : ℕ) (lam : YoungDiagram) :
    (predRowsDiagram m lam).colLen 0 ≤ m := by
  rw [predRowsDiagram_def]
  exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _

end Papers.arxiv_2212_07343
