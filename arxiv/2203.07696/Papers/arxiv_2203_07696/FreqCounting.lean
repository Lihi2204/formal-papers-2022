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

public import PaperLib.Analysis.Spectral.DirichletMaxMin.Polya
public import Papers.arxiv_2203_07696.Defs

/-!
# Frequency-Normalized Eigenvalue Counting Functions (`arXiv:2203.07696v4`, §1)

Defines the frequency-normalized variational Dirichlet and Neumann eigenvalue counting functions
$\mathcal{N}^{\mathrm{D}}_\Omega(\lambda) = \#\{n \ge 1 : \lambda_n(\Omega) \le \lambda^2\}$ and
$\mathcal{N}^{\mathrm{N}}_\Omega(\lambda) = \#\{k \ge 0 : \mu_k(\Omega) \le \lambda^2\}$ from
Section 1 (line 235) of N. Filonov, M. Levitin, I. Polterovich, and D. A. Sher, *Pólya's
conjecture for Euclidean balls* (`arXiv:2203.07696v4`), together with their parity, boundary values,
Dirichlet–Neumann comparison, Euclidean isometry and dilation scaling laws, and equivalences with
the canonical `PaperLib` predicates `PDE.SatisfiesPolyaDirichlet` and
`TauCeti.PDE.SatisfiesPolyaNeumann`.

## Main declarations

* `Papers.arxiv_2203_07696.dirichletFreqCounting`,
  `Papers.arxiv_2203_07696.dirichletFreqCounting_def`,
  `Papers.arxiv_2203_07696.neumannFreqCounting`,
  `Papers.arxiv_2203_07696.neumannFreqCounting_def`.
* `Papers.arxiv_2203_07696.dirichletFreqCounting_neg`,
  `Papers.arxiv_2203_07696.neumannFreqCounting_neg`,
  `Papers.arxiv_2203_07696.dirichletFreqCounting_abs`,
  `Papers.arxiv_2203_07696.neumannFreqCounting_abs`,
  `Papers.arxiv_2203_07696.dirichletFreqCounting_zero`,
  `Papers.arxiv_2203_07696.one_le_neumannFreqCounting`,
  `Papers.arxiv_2203_07696.dirichletFreqCounting_le_neumannFreqCounting`.
* `Papers.arxiv_2203_07696.dirichletFreqCounting_mapOpen`,
  `Papers.arxiv_2203_07696.neumannFreqCounting_mapOpen`,
  `Papers.arxiv_2203_07696.dirichletFreqCounting_scaleOpen`,
  `Papers.arxiv_2203_07696.neumannFreqCounting_scaleOpen`.
* `Papers.arxiv_2203_07696.satisfiesPolyaDirichlet_iff_freqCounting`,
  `Papers.arxiv_2203_07696.satisfiesPolyaNeumann_iff_freqCounting`,
  `Papers.arxiv_2203_07696.satisfiesPolyaDirichlet_of_strict_freqCounting`,
  `Papers.arxiv_2203_07696.satisfiesPolyaNeumann_of_strict_freqCounting`.

## Source correspondence

Corresponds to `polya_balls_journal_arXiv_v4.tex`, Section 1:
* Line 235: `dirichletFreqCounting`, `neumannFreqCounting`.
* Line 240: `dirichletFreqCounting_le_neumannFreqCounting`.
* `\label{eq:polya}` (line 274): `satisfiesPolyaDirichlet_iff_freqCounting`,
  `satisfiesPolyaNeumann_iff_freqCounting`, `satisfiesPolyaDirichlet_of_strict_freqCounting`,
  `satisfiesPolyaNeumann_of_strict_freqCounting`.
* Line 370 (scale/isometry invariance): `dirichletFreqCounting_mapOpen`,
  `neumannFreqCounting_mapOpen`, `dirichletFreqCounting_scaleOpen`,
  `neumannFreqCounting_scaleOpen`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2203_07696

open Bornology MeasureTheory Metric PDE Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal

variable {d : ℕ}

/-- Frequency-normalized Dirichlet eigenvalue counting function
$\mathcal{N}^{\mathrm{D}}_\Omega(\lambda) := \#\{n \ge 1 : \lambda_n(\Omega) \le \lambda^2\}$. -/
def dirichletFreqCounting (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ) : ℕ :=
  dirichletCountingLe Ω (lam ^ 2)

/-- Definitional unfolding of `dirichletFreqCounting`. -/
theorem dirichletFreqCounting_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ) :
    dirichletFreqCounting Ω lam = dirichletCountingLe Ω (lam ^ 2) :=
  rfl

/-- Frequency-normalized Neumann eigenvalue counting function
$\mathcal{N}^{\mathrm{N}}_\Omega(\lambda) := \#\{k \ge 0 : \mu_k(\Omega) \le \lambda^2\}$. -/
def neumannFreqCounting (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ) : ℕ :=
  neumannCountingLe Ω (lam ^ 2)

/-- Definitional unfolding of `neumannFreqCounting`. -/
theorem neumannFreqCounting_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ) :
    neumannFreqCounting Ω lam = neumannCountingLe Ω (lam ^ 2) :=
  rfl

@[simp, grind =]
theorem dirichletFreqCounting_neg (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ) :
    dirichletFreqCounting Ω (-lam) = dirichletFreqCounting Ω lam := by
  simp [dirichletFreqCounting_def]

@[simp, grind =]
theorem neumannFreqCounting_neg (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ) :
    neumannFreqCounting Ω (-lam) = neumannFreqCounting Ω lam := by
  simp [neumannFreqCounting_def]

@[simp, grind =]
theorem dirichletFreqCounting_abs (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ) :
    dirichletFreqCounting Ω |lam| = dirichletFreqCounting Ω lam := by
  simp [dirichletFreqCounting_def]

@[simp, grind =]
theorem neumannFreqCounting_abs (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ) :
    neumannFreqCounting Ω |lam| = neumannFreqCounting Ω lam := by
  simp [neumannFreqCounting_def]

/-- At frequency $\lambda = 0$, $\mathcal{N}^{\mathrm{D}}_\Omega(0) = 0$ on bounded nonempty open
domains (`1 ≤ d`). -/
@[simp, grind =]
theorem dirichletFreqCounting_zero (hd : 1 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    dirichletFreqCounting Ω 0 = 0 := by
  have : NeZero d := ⟨by omega⟩
  rw [dirichletFreqCounting_def, zero_pow two_ne_zero, dirichletCountingLe_def,
    show {k : ℕ | 1 ≤ k ∧ dirichletVariationalEigenvalue Ω k ≤ 0} = ∅ from
      eq_empty_of_forall_notMem fun k hk ↦
        (dirichletVariationalEigenvalue_pos_of_isBounded hb hne hk.1).not_ge hk.2,
    Set.ncard_empty]

/-- Since $\mu_0(\Omega) = 0 \le \lambda^2$, $\mathcal{N}^{\mathrm{N}}_\Omega(\lambda) \ge 1$ for
every $\lambda \in \mathbb{R}$ on nonempty open domains of finite volume (`1 ≤ d`). -/
theorem one_le_neumannFreqCounting (hd : 1 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤)
    (hK : IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))) (lam : ℝ) :
    1 ≤ neumannFreqCounting Ω lam :=
  one_le_neumannCountingLe_of_nonneg hd hne hfin hK (sq_nonneg lam)

/-- Variational Dirichlet–Neumann counting comparison
$\mathcal{N}^{\mathrm{D}}_\Omega(\lambda) \le \mathcal{N}^{\mathrm{N}}_\Omega(\lambda)$
(`1 ≤ d`). -/
theorem dirichletFreqCounting_le_neumannFreqCounting (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hK : IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))) (lam : ℝ) :
    dirichletFreqCounting Ω lam ≤ neumannFreqCounting Ω lam :=
  dirichletCountingLe_le_neumannCountingLe hd hne hb hK (lam ^ 2)

/-- Monotonicity of `dirichletFreqCounting` on $[0, \infty)$. -/
theorem dirichletFreqCounting_mono_of_nonneg (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {lam₁ lam₂ : ℝ} (h₁ : 0 ≤ lam₁) (h₁₂ : lam₁ ≤ lam₂) :
    dirichletFreqCounting Ω lam₁ ≤ dirichletFreqCounting Ω lam₂ := by
  have : NeZero d := ⟨by omega⟩
  exact dirichletCountingLe_mono
    (finite_setOf_dirichletVariationalEigenvalue_le_of_isBounded hb hne (lam₂ ^ 2))
    (pow_le_pow_left₀ h₁ h₁₂ 2)

/-- Monotonicity of `neumannFreqCounting` on $[0, \infty)$. -/
theorem neumannFreqCounting_mono_of_nonneg (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hK : IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))
    {lam₁ lam₂ : ℝ} (h₁ : 0 ≤ lam₁) (h₁₂ : lam₁ ≤ lam₂) :
    neumannFreqCounting Ω lam₁ ≤ neumannFreqCounting Ω lam₂ :=
  neumannCountingLe_mono hd hne hK (pow_le_pow_left₀ h₁ h₁₂ 2)

/-- Rigid Euclidean isometry invariance of `dirichletFreqCounting`. -/
@[simp, grind =]
theorem dirichletFreqCounting_mapOpen
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ) :
    dirichletFreqCounting (mapOpen e Ω) lam = dirichletFreqCounting Ω lam :=
  dirichletCountingLe_mapOpen e Ω (lam ^ 2)

/-- Rigid Euclidean isometry invariance of `neumannFreqCounting`. -/
@[simp, grind =]
theorem neumannFreqCounting_mapOpen
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ) :
    neumannFreqCounting (mapOpen e Ω) lam = neumannFreqCounting Ω lam :=
  neumannCountingLe_mapOpen e Ω (lam ^ 2)

/-- Dilation scaling $\mathcal{N}^{\mathrm{D}}_{a\Omega}(\lambda) =
\mathcal{N}^{\mathrm{D}}_\Omega(a\lambda)$ for $a > 0$. -/
theorem dirichletFreqCounting_scaleOpen (a : ℝ) (ha : 0 < a)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ) :
    dirichletFreqCounting (scaleOpen a ha Ω) lam = dirichletFreqCounting Ω (a * lam) := by
  rw [dirichletFreqCounting_def, dirichletCountingLe_scaleOpen, ← mul_pow,
    dirichletFreqCounting_def]

/-- Dilation scaling $\mathcal{N}^{\mathrm{N}}_{a\Omega}(\lambda) =
\mathcal{N}^{\mathrm{N}}_\Omega(a\lambda)$ for $a > 0$. -/
theorem neumannFreqCounting_scaleOpen (a : ℝ) (ha : 0 < a)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ) :
    neumannFreqCounting (scaleOpen a ha Ω) lam = neumannFreqCounting Ω (a * lam) := by
  rw [neumannFreqCounting_def, neumannCountingLe_scaleOpen, ← mul_pow, neumannFreqCounting_def]

/-- Equivalence between `SatisfiesPolyaDirichlet Ω` and the frequency counting inequality
$\mathcal{N}^{\mathrm{D}}_\Omega(\lambda) \le C_d |\Omega|_d \lambda^d$ for all
$\lambda \ge 0$. -/
theorem satisfiesPolyaDirichlet_iff_freqCounting (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    SatisfiesPolyaDirichlet Ω ↔
      ∀ lam : ℝ, 0 ≤ lam →
        (dirichletFreqCounting Ω lam : ℝ) ≤
          weylConst d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) * lam ^ d := by
  rw [satisfiesPolyaDirichlet_iff_sq]
  rfl

/-- Equivalence between `SatisfiesPolyaNeumann Ω` and the frequency counting inequality
$C_d |\Omega|_d \lambda^d \le \mathcal{N}^{\mathrm{N}}_\Omega(\lambda)$ for all
$\lambda \ge 0$. -/
theorem satisfiesPolyaNeumann_iff_freqCounting (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    SatisfiesPolyaNeumann Ω ↔
      ∀ lam : ℝ, 0 ≤ lam →
        weylConst d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) * lam ^ d ≤
          (neumannFreqCounting Ω lam : ℝ) := by
  rw [satisfiesPolyaNeumann_iff_sq]
  rfl

/-- Strict positive-frequency Dirichlet Pólya bound implies `SatisfiesPolyaDirichlet Ω` on any
bounded nonempty open domain (`1 ≤ d`). -/
theorem satisfiesPolyaDirichlet_of_strict_freqCounting (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (h : ∀ lam : ℝ, 0 < lam →
      (dirichletFreqCounting Ω lam : ℝ) <
        weylConst d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) * lam ^ d) :
    SatisfiesPolyaDirichlet Ω := by
  rw [satisfiesPolyaDirichlet_iff_freqCounting]
  intro lam hlam
  rcases hlam.eq_or_lt with rfl | hpos
  · rw [dirichletFreqCounting_zero hd hne hb, zero_pow (by omega), mul_zero, Nat.cast_zero]
  · exact (h lam hpos).le

/-- Strict positive-frequency Neumann Pólya bound implies `SatisfiesPolyaNeumann Ω` (`1 ≤ d`). -/
theorem satisfiesPolyaNeumann_of_strict_freqCounting (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (h : ∀ lam : ℝ, 0 < lam →
      weylConst d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) * lam ^ d <
        (neumannFreqCounting Ω lam : ℝ)) :
    SatisfiesPolyaNeumann Ω := by
  rw [satisfiesPolyaNeumann_iff_freqCounting]
  intro lam hlam
  rcases hlam.eq_or_lt with rfl | hpos
  · rw [zero_pow (by omega), mul_zero]
    exact Nat.cast_nonneg _
  · exact (h lam hpos).le

end Papers.arxiv_2203_07696
