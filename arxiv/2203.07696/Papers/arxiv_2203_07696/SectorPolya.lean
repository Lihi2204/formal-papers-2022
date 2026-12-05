/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Filonov, Michael Levitin, Iosif
   Polterovich, David A. Sher, "Pólya’s conjecture for Euclidean balls", arXiv:2203.07696 (v4),
   https://arxiv.org/abs/2203.07696, DOI: https://doi.org/10.1007/s00222-023-01198-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07696.SectorDirichlet
public import Papers.arxiv_2203_07696.SectorNeumann

import Papers.arxiv_2203_07696.BallAndConePolya
import Papers.arxiv_2203_07696.DiskNeumann

/-!
# Pólya's Conjecture for Planar Circular Sectors (`arXiv:2203.07696v4`, §1, §9)

Assembles the combined Dirichlet and Neumann Pólya theorems for planar open unit circular sectors
$S_\alpha \subset \mathbb{R}^2$ ($0 < \alpha \le 2\pi$) from Section 1 and Section 9 of
N. Filonov, M. Levitin, I. Polterovich, and D. A. Sher, *Pólya's conjecture for Euclidean balls*
(`arXiv:2203.07696v4`):

1. **Combined sector Pólya theorem (`\label{thm:polyasector}`)**: simultaneous strict frequency
   inequalities $\mathcal{N}^{\mathrm{D}}_{S_\alpha}(\lambda) < \frac{\alpha \lambda^2}{8\pi} <
   \mathcal{N}^{\mathrm{N}}_{S_\alpha}(\lambda)$ for all $\alpha \in (0, 2\pi]$ and $\lambda > 0$,
   together with the canonical PaperLib conjunction
   `SatisfiesPolyaDirichlet (sectorOpen α) ∧ SatisfiesPolyaNeumann (sectorOpen α)` and the
   corresponding variational eigenvalue bounds.
2. **Rational-aperture tiling corollary (`\label{cor:polyasector}`)**: direct tiling proof for
   apertures $\alpha = 2\pi / \ell$ ($\ell \ge 2$) from the unit disk via
   `isCongruentOpenTiling_sectorOpen_unitDiskOpen`,
   `strict_freqPolyaDirichlet_of_isCongruentOpenTiling`, and
   `strict_freqPolyaNeumann_of_isCongruentOpenTiling`.
3. **Slit-disk bracketing remark (line 412)**: direct bracketing proof for $\alpha = 2\pi$ from the
   unit disk theorems `dirichletFreqCounting_unitBallOpen_lt_unitBallWeylTerm` and
   `unitBallWeylTerm_two_lt_neumannFreqCounting_unitDiskOpen`.

## Main declarations

* `Papers.«arxiv-2203.07696».polya_sectorOpen_strict`,
  `Papers.«arxiv-2203.07696».satisfiesPolya_sectorOpen`,
  `Papers.«arxiv-2203.07696».polya_sectorOpen_eigenvalue`.
* `Papers.«arxiv-2203.07696».polya_sectorOpen_two_pi_div_of_tiling`,
  `Papers.«arxiv-2203.07696».satisfiesPolya_sectorOpen_two_pi_div`.
* `Papers.«arxiv-2203.07696».polya_sectorOpen_two_pi_of_bracketing`.

## Source correspondence

Corresponds to `polya_balls_journal_arXiv_v4.tex`:
* Section 1 (`\label{cor:polyasector}`, lines 398–400):
  `polya_sectorOpen_two_pi_div_of_tiling`, `satisfiesPolya_sectorOpen_two_pi_div`.
* Section 1 (`\label{thm:polyasector}`, lines 404–410) and Section 9 (`\label{sec:sectors}`,
  lines 1655–1740): `polya_sectorOpen_strict`, `satisfiesPolya_sectorOpen`,
  `polya_sectorOpen_eigenvalue`.
* Section 1 (Remark on $\alpha = 2\pi$, line 412): `polya_sectorOpen_two_pi_of_bracketing`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_07696

open MeasureTheory PDE TauCeti.PDE

/-- **Strict Dirichlet and Neumann Pólya inequalities for circular sectors**: for every planar
open circular sector $S_\alpha$ of aperture $\alpha \in (0, 2\pi]$ and every $\lambda > 0$,
$$\mathcal{N}^{\mathrm{D}}_{S_\alpha}(\lambda) < \frac{\alpha \lambda^2}{8\pi} <
  \mathcal{N}^{\mathrm{N}}_{S_\alpha}(\lambda).$$ -/
theorem polya_sectorOpen_strict {α lam : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2 * Real.pi)
    (hlam : 0 < lam) :
    (dirichletFreqCounting (sectorOpen α) lam : ℝ) < α * lam ^ 2 / (8 * Real.pi) ∧
      α * lam ^ 2 / (8 * Real.pi) < (neumannFreqCounting (sectorOpen α) lam : ℝ) :=
  ⟨dirichletFreqCounting_sectorOpen_lt hα0 hα2 hlam,
    neumannFreqCounting_sectorOpen_gt hα0 hα2 hlam⟩

/-- Canonical `PaperLib` Pólya conjecture predicates for every planar open circular sector
$S_\alpha$ ($0 < \alpha \le 2\pi$). -/
theorem satisfiesPolya_sectorOpen {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2 * Real.pi) :
    SatisfiesPolyaDirichlet (sectorOpen α) ∧ SatisfiesPolyaNeumann (sectorOpen α) :=
  ⟨satisfiesPolyaDirichlet_sectorOpen hα0 hα2, satisfiesPolyaNeumann_sectorOpen hα0 hα2⟩

/-- Variational eigenvalue formulation of Pólya's conjecture on every planar open circular sector
$S_\alpha$ ($0 < \alpha \le 2\pi$): for every $n \ge 1$,
$$\mu_{n + 1}(S_\alpha) \le \frac{8\pi n}{\alpha} \le \lambda_n(S_\alpha),$$
using TauCeti's variational conventions `neumannEigenvalue Ω n` ($\mu_{n + 1}$) and
`dirichletVariationalEigenvalue Ω n` ($\lambda_n$, $n \ge 1$). -/
theorem polya_sectorOpen_eigenvalue {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2 * Real.pi) {n : ℕ}
    (hn : 1 ≤ n) :
    neumannEigenvalue (sectorOpen α) n ≤ 8 * Real.pi * (n : ℝ) / α ∧
      8 * Real.pi * (n : ℝ) / α ≤ dirichletVariationalEigenvalue (sectorOpen α) n := by
  have hbound :
      (weylConst 2 * volume.real (sectorOpen α : Set (EuclideanSpace ℝ (Fin 2)))) ^
          (-(2 : ℝ) / ((2 : ℕ) : ℝ)) * (n : ℝ) ^ ((2 : ℝ) / ((2 : ℕ) : ℝ)) =
        8 * Real.pi * (n : ℝ) / α := by
    rw [weylConst_two, volume_real_sectorOpen hα0.le hα2,
      show -(2 : ℝ) / ((2 : ℕ) : ℝ) = -1 by norm_num,
      show (2 : ℝ) / ((2 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_neg_one, Real.rpow_one]
    field_simp [hα0.ne', Real.pi_pos.ne']
    ring
  have hne := nonempty_sectorOpen_iff.mpr hα0
  have hb := isBounded_sectorOpen α
  have hD := (satisfiesPolyaDirichlet_iff_paperEigenvalue (by omega : 1 ≤ 2) hne hb).mp
    (satisfiesPolyaDirichlet_sectorOpen hα0 hα2) n hn
  have hN := (satisfiesPolyaNeumann_iff_paperEigenvalue (by omega : 1 ≤ 2) hne hb
    (isCompactOperator_valueL_sectorOpen hα0 hα2)).mp
    (satisfiesPolyaNeumann_sectorOpen hα0 hα2) n hn
  rw [hbound] at hD hN
  exact ⟨hN, hD⟩

/-- **Strict Pólya inequalities for rational-aperture circular sectors via congruent tiling**: for
every integer $\ell \ge 2$ and every $\lambda > 0$, tiling the unit disk with $\ell$ rotated
congruent copies yields the strict Dirichlet and Neumann Pólya inequalities on $S_{2\pi / \ell}$. -/
theorem polya_sectorOpen_two_pi_div_of_tiling {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {lam : ℝ} (hlam : 0 < lam) :
    (dirichletFreqCounting (sectorOpen (2 * Real.pi / (ℓ : ℝ))) lam : ℝ) <
        (2 * Real.pi / (ℓ : ℝ)) * lam ^ 2 / (8 * Real.pi) ∧
      (2 * Real.pi / (ℓ : ℝ)) * lam ^ 2 / (8 * Real.pi) <
        (neumannFreqCounting (sectorOpen (2 * Real.pi / (ℓ : ℝ))) lam : ℝ) := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα0 : 0 < 2 * Real.pi / (ℓ : ℝ) := div_pos (by positivity) hℓ_pos
  have hα2 : 2 * Real.pi / (ℓ : ℝ) ≤ 2 * Real.pi :=
    div_le_self (by positivity) (by exact_mod_cast hℓ1)
  have htil := isCongruentOpenTiling_sectorOpen_unitDiskOpen hℓ1
  have hb : Bornology.IsBounded (unitDiskOpen : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_unitBallOpen]; exact Metric.isBounded_ball
  have hDdisk : ∀ r : ℝ, 0 < r → (dirichletFreqCounting unitDiskOpen r : ℝ) <
      weylConst 2 * volume.real (unitDiskOpen : Set (EuclideanSpace ℝ (Fin 2))) * r ^ 2 :=
    fun r hr ↦ by
      rw [← unitBallWeylTerm_eq_weylConst_mul_volume (by omega)]
      exact dirichletFreqCounting_unitBallOpen_lt_unitBallWeylTerm le_rfl hr
  have hNdisk : ∀ r : ℝ, 0 < r →
      weylConst 2 * volume.real (unitDiskOpen : Set (EuclideanSpace ℝ (Fin 2))) * r ^ 2 <
        (neumannFreqCounting unitDiskOpen r : ℝ) :=
    fun r hr ↦ by
      rw [← unitBallWeylTerm_eq_weylConst_mul_volume (by omega)]
      exact unitBallWeylTerm_two_lt_neumannFreqCounting_unitDiskOpen hr
  have hD := strict_freqPolyaDirichlet_of_isCongruentOpenTiling (by omega) hb hDdisk htil lam hlam
  have hN := strict_freqPolyaNeumann_of_isCongruentOpenTiling (by omega) hb
    isCompactOperator_valueL_unitDiskOpen (isCompactOperator_valueL_sectorOpen hα0 hα2)
    hNdisk htil lam hlam
  rw [weylTerm_sectorOpen hα0.le hα2] at hD hN
  exact ⟨hD, hN⟩

/-- Canonical `PaperLib` Pólya conjecture predicates for rational-aperture sectors
$S_{2\pi / \ell}$ ($\ell \ge 2$). -/
theorem satisfiesPolya_sectorOpen_two_pi_div {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    SatisfiesPolyaDirichlet (sectorOpen (2 * Real.pi / (ℓ : ℝ))) ∧
      SatisfiesPolyaNeumann (sectorOpen (2 * Real.pi / (ℓ : ℝ))) := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα0 : 0 < 2 * Real.pi / (ℓ : ℝ) := div_pos (by positivity) hℓ_pos
  have hα2 : 2 * Real.pi / (ℓ : ℝ) ≤ 2 * Real.pi :=
    div_le_self (by positivity) (by exact_mod_cast hℓ1)
  refine ⟨satisfiesPolyaDirichlet_of_strict_freqCounting (by omega)
      (nonempty_sectorOpen_iff.mpr hα0) (isBounded_sectorOpen _) (fun lam hlam ↦ ?_),
    satisfiesPolyaNeumann_of_strict_freqCounting (by omega) (fun lam hlam ↦ ?_)⟩
  · rw [weylTerm_sectorOpen hα0.le hα2]
    exact (polya_sectorOpen_two_pi_div_of_tiling hℓ hlam).1
  · rw [weylTerm_sectorOpen hα0.le hα2]
    exact (polya_sectorOpen_two_pi_div_of_tiling hℓ hlam).2

/-- Direct Dirichlet–Neumann bracketing proof of the strict Dirichlet and Neumann Pólya inequalities
on the slit disk $S_{2\pi}$ from the corresponding inequalities on the unit disk $\mathbb{D}$. -/
theorem polya_sectorOpen_two_pi_of_bracketing {lam : ℝ} (hlam : 0 < lam) :
    (dirichletFreqCounting (sectorOpen (2 * Real.pi)) lam : ℝ) <
        2 * Real.pi * lam ^ 2 / (8 * Real.pi) ∧
      2 * Real.pi * lam ^ 2 / (8 * Real.pi) <
        (neumannFreqCounting (sectorOpen (2 * Real.pi)) lam : ℝ) :=
  ⟨dirichletFreqCounting_sectorOpen_two_pi_lt_of_bracketing hlam,
    neumannFreqCounting_sectorOpen_two_pi_gt_of_bracketing hlam⟩

end Papers.arxiv_2203_07696

end
