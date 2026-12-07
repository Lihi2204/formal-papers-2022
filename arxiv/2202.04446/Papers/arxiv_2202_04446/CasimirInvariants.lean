module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darryl D. Holm, Ruiao Hu, Oliver D. Street,
   "Coupling of waves to sea surface currents via horizontal density gradients",
   arXiv:2202.04446 (v2), https://arxiv.org/abs/2202.04446, DOI:
   https://doi.org/10.1007/978-3-031-18988-3_8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04446.HamiltonianCasimir

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Gradient.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Casimir Invariants for the Block-Diagonal TPV Poisson Bracket

Formalizes Theorem 4 (, lines 667–678) of Holm–Hu–Street
(`arXiv:2202.04446v2`) under standard Lean axioms: the Casimir functionals
$C_{\Phi,\Psi} = \int (\Phi(\rho) + Q\,\Psi(\rho))\,d^2r$, the printed and repaired
block-diagonal Lie–Poisson brackets and their skew-symmetry under channel or biperiodic boundary
conditions, the first variation and pointwise kernel property for both Poisson operators, bracket
vanishing $\{C_{\Phi,\Psi}, F\} = 0 = \{F, C_{\Phi,\Psi}\}$, dynamical conservation along smooth
solutions of `SatisfiesTpvSystem`, and a smooth nontrivial witness.

## Source correspondence

* Section 2.3, Theorem 4 (,
  `\eqref{WC-BlockDiag-brkt-Casimirs}`, lines 667–678) and `\eqref{FS-diag-brkt-tau-B}`
  (lines 616–645) of `main.tex` (`arXiv:2202.04446v2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_04446

open MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Gradient InnerProductSpace Topology

/-! ### Section 1: Casimir Functionals, Poisson Brackets, and Skew-Symmetry -/

/-- Casimir functional $C_{\Phi,\Psi}(Q, \rho) = \int_{[0,1]^2} (\Phi(\rho) + Q\,\Psi(\rho))\,
d^2r$ (`\eqref{WC-BlockDiag-brkt-Casimirs}`). -/
def tpvCasimir (Φ Ψ : ℝ → ℝ) (Q ρ : PlanarVec → ℝ) : ℝ :=
  boxIntegral (fun r ↦ Φ (ρ r) + Q r * Ψ (ρ r))

lemma tpvCasimir_def (Φ Ψ : ℝ → ℝ) (Q ρ : PlanarVec → ℝ) :
    tpvCasimir Φ Ψ Q ρ = boxIntegral (fun r ↦ Φ (ρ r) + Q r * Ψ (ρ r)) := (rfl)

@[simp, grind =] lemma tpvCasimir_apply (Φ Ψ : ℝ → ℝ) (Q ρ : PlanarVec → ℝ) :
    tpvCasimir Φ Ψ Q ρ = boxIntegral (fun r ↦ Φ (ρ r) + Q r * Ψ (ρ r)) := (rfl)

/-- Block-diagonal Poisson bracket printed in `\eqref{FS-diag-brkt-tau-B}` evaluated on two
functional gradient 4-tuples `(dFQ, dFρ, dFM, dFζ)` and `(dGQ, dGρ, dGM, dGζ)`. -/
def tpvPoissonBracketPaper (Q ρ dFQ dFρ dFM dFζ dGQ dGρ dGM dGζ : PlanarVec → ℝ) : ℝ :=
  boxIntegral (fun r ↦
    let op := tpvPoissonOpPaper Q ρ dGQ dGρ dGM dGζ r
    dFQ r * op.1 + dFρ r * op.2.1 + dFM r * op.2.2.1 + dFζ r * op.2.2.2)

lemma tpvPoissonBracketPaper_def (Q ρ dFQ dFρ dFM dFζ dGQ dGρ dGM dGζ : PlanarVec → ℝ) :
    tpvPoissonBracketPaper Q ρ dFQ dFρ dFM dFζ dGQ dGρ dGM dGζ =
      boxIntegral (fun r ↦
        let op := tpvPoissonOpPaper Q ρ dGQ dGρ dGM dGζ r
        dFQ r * op.1 + dFρ r * op.2.1 + dFM r * op.2.2.1 + dFζ r * op.2.2.2) := (rfl)

@[simp, grind =] lemma tpvPoissonBracketPaper_apply
    (Q ρ dFQ dFρ dFM dFζ dGQ dGρ dGM dGζ : PlanarVec → ℝ) :
    tpvPoissonBracketPaper Q ρ dFQ dFρ dFM dFζ dGQ dGρ dGM dGζ =
      boxIntegral (fun r ↦
        dFQ r * (tpvPoissonOpPaper Q ρ dGQ dGρ dGM dGζ r).1 +
        dFρ r * (tpvPoissonOpPaper Q ρ dGQ dGρ dGM dGζ r).2.1 +
        dFM r * (tpvPoissonOpPaper Q ρ dGQ dGρ dGM dGζ r).2.2.1 +
        dFζ r * (tpvPoissonOpPaper Q ρ dGQ dGρ dGM dGζ r).2.2.2) := (rfl)

/-- Repaired Lie–Poisson block-diagonal bracket (`tpvPoissonOpRepaired`) evaluated on two
functional gradient 4-tuples `(dFQ, dFρ, dFM, dFζ)` and `(dGQ, dGρ, dGM, dGζ)`. -/
def tpvPoissonBracketRepaired (Q ρ dFQ dFρ dFM dFζ dGQ dGρ dGM dGζ : PlanarVec → ℝ) : ℝ :=
  boxIntegral (fun r ↦
    let op := tpvPoissonOpRepaired Q ρ dGQ dGρ dGM dGζ r
    dFQ r * op.1 + dFρ r * op.2.1 + dFM r * op.2.2.1 + dFζ r * op.2.2.2)

lemma tpvPoissonBracketRepaired_def (Q ρ dFQ dFρ dFM dFζ dGQ dGρ dGM dGζ : PlanarVec → ℝ) :
    tpvPoissonBracketRepaired Q ρ dFQ dFρ dFM dFζ dGQ dGρ dGM dGζ =
      boxIntegral (fun r ↦
        let op := tpvPoissonOpRepaired Q ρ dGQ dGρ dGM dGζ r
        dFQ r * op.1 + dFρ r * op.2.1 + dFM r * op.2.2.1 + dFζ r * op.2.2.2) := (rfl)

@[simp, grind =] lemma tpvPoissonBracketRepaired_apply
    (Q ρ dFQ dFρ dFM dFζ dGQ dGρ dGM dGζ : PlanarVec → ℝ) :
    tpvPoissonBracketRepaired Q ρ dFQ dFρ dFM dFζ dGQ dGρ dGM dGζ =
      boxIntegral (fun r ↦
        dFQ r * (tpvPoissonOpRepaired Q ρ dGQ dGρ dGM dGζ r).1 +
        dFρ r * (tpvPoissonOpRepaired Q ρ dGQ dGρ dGM dGζ r).2.1 +
        dFM r * (tpvPoissonOpRepaired Q ρ dGQ dGρ dGM dGζ r).2.2.1 +
        dFζ r * (tpvPoissonOpRepaired Q ρ dGQ dGρ dGM dGζ r).2.2.2) := (rfl)

private lemma tpvPoissonBracketSigned_skew (ε : ℝ)
    {Q ρ dFQ dFρ dFM dFζ dGQ dGρ dGM dGζ : PlanarVec → ℝ}
    (hQ : ContDiff ℝ 2 Q) (hρ : ContDiff ℝ 2 ρ)
    (hdFQ : ContDiff ℝ 1 dFQ) (hdFρ : ContDiff ℝ 1 dFρ)
    (hdGQ : ContDiff ℝ 1 dGQ) (hdGρ : ContDiff ℝ 1 dGρ)
    (hdFM : Continuous dFM) (hdFζ : Continuous dFζ)
    (hdGM : Continuous dGM) (hdGζ : Continuous dGζ)
    (hQ_z : IsZonalPeriodic Q) (hρ_z : IsZonalPeriodic ρ)
    (hdFQ_z : IsZonalPeriodic dFQ) (hdFρ_z : IsZonalPeriodic dFρ)
    (hdGQ_z : IsZonalPeriodic dGQ) (hdGρ_z : IsZonalPeriodic dGρ)
    (hbc : (VanishesOnChannelWalls dFQ ∧ VanishesOnChannelWalls dGQ) ∨
      (VanishesOnChannelWalls dFQ ∧ VanishesOnChannelWalls dFρ) ∨
      (VanishesOnChannelWalls dGQ ∧ VanishesOnChannelWalls dGρ) ∨
      ((VanishesOnChannelWalls dFQ ∨ VanishesOnChannelWalls dGQ ∨ ConstOnChannelWalls Q) ∧
        ConstOnChannelWalls ρ) ∨
      (IsMeridionalPeriodic Q ∧ IsMeridionalPeriodic ρ ∧ IsMeridionalPeriodic dFQ ∧
        IsMeridionalPeriodic dFρ ∧ IsMeridionalPeriodic dGQ ∧ IsMeridionalPeriodic dGρ)) :
    boxIntegral (fun r ↦ ε * (dFQ r * (jacobian2D Q dGQ r + jacobian2D ρ dGρ r) +
        dFρ r * jacobian2D ρ dGQ r) + (dFM r * (-dGζ r) + dFζ r * dGM r)) =
      -boxIntegral (fun r ↦ ε * (dGQ r * (jacobian2D Q dFQ r + jacobian2D ρ dFρ r) +
        dGρ r * jacobian2D ρ dFQ r) + (dGM r * (-dFζ r) + dGζ r * dFM r)) := by
  have h1 := boxIntegral_mul_jacobian2D_eq_neg_swap hdFQ hQ hdGQ hdFQ_z hQ_z hdGQ_z (by
    rcases hbc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h1, _, h3, _, h5, _⟩
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h3, h1, h5⟩))))
  have h2 := boxIntegral_mul_jacobian2D_eq_neg_swap hdFQ hρ hdGρ hdFQ_z hρ_z hdGρ_z (by
    rcases hbc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h2, h3, _, _, h6⟩
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h3, h2, h6⟩))))
  have h3 := boxIntegral_mul_jacobian2D_eq_neg_swap hdFρ hρ hdGQ hdFρ_z hρ_z hdGQ_z (by
    rcases hbc with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h2, _, h4, h5, _⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h4, h2, h5⟩))))
  have hQc := hQ.of_le one_le_two; have hρc := hρ.of_le one_le_two
  have hcA1 : Continuous (fun r ↦ dFQ r * jacobian2D Q dGQ r) :=
    hdFQ.continuous.mul (continuous_jacobian2D_hc hQc hdGQ)
  have hcA2 : Continuous (fun r ↦ dFQ r * jacobian2D ρ dGρ r) :=
    hdFQ.continuous.mul (continuous_jacobian2D_hc hρc hdGρ)
  have hcA12 : Continuous (fun r ↦ dFQ r * jacobian2D Q dGQ r + dFQ r * jacobian2D ρ dGρ r) :=
    hcA1.add hcA2
  have hcA3 : Continuous (fun r ↦ dFρ r * jacobian2D ρ dGQ r) :=
    hdFρ.continuous.mul (continuous_jacobian2D_hc hρc hdGQ)
  have hcA : Continuous (fun r ↦ ε * (dFQ r * (jacobian2D Q dGQ r + jacobian2D ρ dGρ r) +
      dFρ r * jacobian2D ρ dGQ r)) :=
    continuous_const.mul ((hdFQ.continuous.mul ((continuous_jacobian2D_hc hQc hdGQ).add
      (continuous_jacobian2D_hc hρc hdGρ))).add hcA3)
  have hcB1 : Continuous (fun r ↦ dGQ r * jacobian2D Q dFQ r) :=
    hdGQ.continuous.mul (continuous_jacobian2D_hc hQc hdFQ)
  have hcB2 : Continuous (fun r ↦ dGQ r * jacobian2D ρ dFρ r) :=
    hdGQ.continuous.mul (continuous_jacobian2D_hc hρc hdFρ)
  have hcB12 : Continuous (fun r ↦ dGQ r * jacobian2D Q dFQ r + dGQ r * jacobian2D ρ dFρ r) :=
    hcB1.add hcB2
  have hcB3 : Continuous (fun r ↦ dGρ r * jacobian2D ρ dFQ r) :=
    hdGρ.continuous.mul (continuous_jacobian2D_hc hρc hdFQ)
  have hcB : Continuous (fun r ↦ ε * (dGQ r * (jacobian2D Q dFQ r + jacobian2D ρ dFρ r) +
      dGρ r * jacobian2D ρ dFQ r)) :=
    continuous_const.mul ((hdGQ.continuous.mul ((continuous_jacobian2D_hc hQc hdFQ).add
      (continuous_jacobian2D_hc hρc hdFρ))).add hcB3)
  have hcC1 : Continuous (fun r ↦ dFM r * (-dGζ r) + dFζ r * dGM r) :=
    (hdFM.mul hdGζ.neg).add (hdFζ.mul hdGM)
  have hcC2 : Continuous (fun r ↦ dGM r * (-dFζ r) + dGζ r * dFM r) :=
    (hdGM.mul hdFζ.neg).add (hdGζ.mul hdFM)
  have heqA : (fun r ↦ dFQ r * (jacobian2D Q dGQ r + jacobian2D ρ dGρ r) +
      dFρ r * jacobian2D ρ dGQ r) = fun r ↦
      (dFQ r * jacobian2D Q dGQ r + dFQ r * jacobian2D ρ dGρ r) + dFρ r * jacobian2D ρ dGQ r :=
    funext fun r ↦ by ring
  have heqB : (fun r ↦ dGQ r * (jacobian2D Q dFQ r + jacobian2D ρ dFρ r) +
      dGρ r * jacobian2D ρ dFQ r) = fun r ↦
      (dGQ r * jacobian2D Q dFQ r + dGQ r * jacobian2D ρ dFρ r) + dGρ r * jacobian2D ρ dFQ r :=
    funext fun r ↦ by ring
  have hcan : boxIntegral (fun r ↦ dFM r * (-dGζ r) + dFζ r * dGM r) =
      -boxIntegral (fun r ↦ dGM r * (-dFζ r) + dGζ r * dFM r) := by
    rw [← boxIntegral_neg]; exact boxIntegral_congr fun r ↦ by ring
  rw [boxIntegral_add hcA hcC1, boxIntegral_add hcB hcC2, boxIntegral_const_mul,
    boxIntegral_const_mul, heqA, heqB, boxIntegral_add hcA12 hcA3, boxIntegral_add hcA1 hcA2,
    boxIntegral_add hcB12 hcB3, boxIntegral_add hcB1 hcB2, h1, h2, h3, hcan]
  ring

/-- Skew-symmetry of `tpvPoissonBracketPaper` on $[0, 1]^2$ for $C^2$ state $(Q, \rho)$ and $C^1$
variational derivatives under channel or biperiodic boundary conditions. -/
theorem tpvPoissonBracketPaper_skew {Q ρ dFQ dFρ dFM dFζ dGQ dGρ dGM dGζ : PlanarVec → ℝ}
    (hQ : ContDiff ℝ 2 Q) (hρ : ContDiff ℝ 2 ρ)
    (hdFQ : ContDiff ℝ 1 dFQ) (hdFρ : ContDiff ℝ 1 dFρ)
    (hdGQ : ContDiff ℝ 1 dGQ) (hdGρ : ContDiff ℝ 1 dGρ)
    (hdFM : Continuous dFM) (hdFζ : Continuous dFζ)
    (hdGM : Continuous dGM) (hdGζ : Continuous dGζ)
    (hQ_z : IsZonalPeriodic Q) (hρ_z : IsZonalPeriodic ρ)
    (hdFQ_z : IsZonalPeriodic dFQ) (hdFρ_z : IsZonalPeriodic dFρ)
    (hdGQ_z : IsZonalPeriodic dGQ) (hdGρ_z : IsZonalPeriodic dGρ)
    (hbc : (VanishesOnChannelWalls dFQ ∧ VanishesOnChannelWalls dGQ) ∨
      (VanishesOnChannelWalls dFQ ∧ VanishesOnChannelWalls dFρ) ∨
      (VanishesOnChannelWalls dGQ ∧ VanishesOnChannelWalls dGρ) ∨
      ((VanishesOnChannelWalls dFQ ∨ VanishesOnChannelWalls dGQ ∨ ConstOnChannelWalls Q) ∧
        ConstOnChannelWalls ρ) ∨
      (IsMeridionalPeriodic Q ∧ IsMeridionalPeriodic ρ ∧ IsMeridionalPeriodic dFQ ∧
        IsMeridionalPeriodic dFρ ∧ IsMeridionalPeriodic dGQ ∧ IsMeridionalPeriodic dGρ)) :
    tpvPoissonBracketPaper Q ρ dFQ dFρ dFM dFζ dGQ dGρ dGM dGζ =
      -tpvPoissonBracketPaper Q ρ dGQ dGρ dGM dGζ dFQ dFρ dFM dFζ := by
  have hsk := tpvPoissonBracketSigned_skew 1 hQ hρ hdFQ hdFρ hdGQ hdGρ hdFM hdFζ hdGM hdGζ
    hQ_z hρ_z hdFQ_z hdFρ_z hdGQ_z hdGρ_z hbc
  have heq1 : (fun r ↦ dFQ r * (jacobian2D Q dGQ r + jacobian2D ρ dGρ r) +
      dFρ r * jacobian2D ρ dGQ r + dFM r * -dGζ r + dFζ r * dGM r) = fun r ↦
      1 * (dFQ r * (jacobian2D Q dGQ r + jacobian2D ρ dGρ r) + dFρ r * jacobian2D ρ dGQ r) +
        (dFM r * -dGζ r + dFζ r * dGM r) := funext fun r ↦ by ring
  have heq2 : (fun r ↦ dGQ r * (jacobian2D Q dFQ r + jacobian2D ρ dFρ r) +
      dGρ r * jacobian2D ρ dFQ r + dGM r * -dFζ r + dGζ r * dFM r) = fun r ↦
      1 * (dGQ r * (jacobian2D Q dFQ r + jacobian2D ρ dFρ r) + dGρ r * jacobian2D ρ dFQ r) +
        (dGM r * -dFζ r + dGζ r * dFM r) := funext fun r ↦ by ring
  simp only [tpvPoissonBracketPaper_apply, tpvPoissonOpPaper_apply]
  rw [heq1, heq2, hsk]

/-- Skew-symmetry of `tpvPoissonBracketRepaired` on $[0, 1]^2$ for $C^2$ state $(Q, \rho)$ and
$C^1$ variational derivatives under channel or biperiodic boundary conditions. -/
theorem tpvPoissonBracketRepaired_skew {Q ρ dFQ dFρ dFM dFζ dGQ dGρ dGM dGζ : PlanarVec → ℝ}
    (hQ : ContDiff ℝ 2 Q) (hρ : ContDiff ℝ 2 ρ)
    (hdFQ : ContDiff ℝ 1 dFQ) (hdFρ : ContDiff ℝ 1 dFρ)
    (hdGQ : ContDiff ℝ 1 dGQ) (hdGρ : ContDiff ℝ 1 dGρ)
    (hdFM : Continuous dFM) (hdFζ : Continuous dFζ)
    (hdGM : Continuous dGM) (hdGζ : Continuous dGζ)
    (hQ_z : IsZonalPeriodic Q) (hρ_z : IsZonalPeriodic ρ)
    (hdFQ_z : IsZonalPeriodic dFQ) (hdFρ_z : IsZonalPeriodic dFρ)
    (hdGQ_z : IsZonalPeriodic dGQ) (hdGρ_z : IsZonalPeriodic dGρ)
    (hbc : (VanishesOnChannelWalls dFQ ∧ VanishesOnChannelWalls dGQ) ∨
      (VanishesOnChannelWalls dFQ ∧ VanishesOnChannelWalls dFρ) ∨
      (VanishesOnChannelWalls dGQ ∧ VanishesOnChannelWalls dGρ) ∨
      ((VanishesOnChannelWalls dFQ ∨ VanishesOnChannelWalls dGQ ∨ ConstOnChannelWalls Q) ∧
        ConstOnChannelWalls ρ) ∨
      (IsMeridionalPeriodic Q ∧ IsMeridionalPeriodic ρ ∧ IsMeridionalPeriodic dFQ ∧
        IsMeridionalPeriodic dFρ ∧ IsMeridionalPeriodic dGQ ∧ IsMeridionalPeriodic dGρ)) :
    tpvPoissonBracketRepaired Q ρ dFQ dFρ dFM dFζ dGQ dGρ dGM dGζ =
      -tpvPoissonBracketRepaired Q ρ dGQ dGρ dGM dGζ dFQ dFρ dFM dFζ := by
  have hsk := tpvPoissonBracketSigned_skew (-1) hQ hρ hdFQ hdFρ hdGQ hdGρ hdFM hdFζ hdGM hdGζ
    hQ_z hρ_z hdFQ_z hdFρ_z hdGQ_z hdGρ_z hbc
  have heq1 : (fun r ↦ dFQ r * (-jacobian2D Q dGQ r - jacobian2D ρ dGρ r) +
      dFρ r * -jacobian2D ρ dGQ r + dFM r * -dGζ r + dFζ r * dGM r) = fun r ↦
      -1 * (dFQ r * (jacobian2D Q dGQ r + jacobian2D ρ dGρ r) + dFρ r * jacobian2D ρ dGQ r) +
        (dFM r * -dGζ r + dFζ r * dGM r) := funext fun r ↦ by ring
  have heq2 : (fun r ↦ dGQ r * (-jacobian2D Q dFQ r - jacobian2D ρ dFρ r) +
      dGρ r * -jacobian2D ρ dFQ r + dGM r * -dFζ r + dGζ r * dFM r) = fun r ↦
      -1 * (dGQ r * (jacobian2D Q dFQ r + jacobian2D ρ dFρ r) + dGρ r * jacobian2D ρ dFQ r) +
        (dGM r * -dFζ r + dGζ r * dFM r) := funext fun r ↦ by ring
  simp only [tpvPoissonBracketRepaired_apply, tpvPoissonOpRepaired_apply]
  rw [heq1, heq2, hsk]

/-! ### Section 2: First Variation, Pointwise Kernel, and Bracket Vanishing -/

/-- Exact first variation of `tpvCasimir`: along any $C^1$ family `(Q, ρ)` with `ρ` taking values
in an open set `U` where `Φ, Ψ` are $C^1$. -/
theorem tpvCasimir_firstVariation {Φ Ψ : ℝ → ℝ} {Q ρ : ℝ → PlanarVec → ℝ}
    {I U : Set ℝ} {t₀ : ℝ} (hI : IsOpen I) (ht₀ : t₀ ∈ I) (hU : IsOpen U)
    (hΦ : ContDiffOn ℝ 1 Φ U) (hΨ : ContDiffOn ℝ 1 Ψ U)
    (hQ : ContDiffOn ℝ 1 (Function.uncurry Q) (I ×ˢ univ))
    (hρ : ContDiffOn ℝ 1 (Function.uncurry ρ) (I ×ˢ univ))
    (hρ_in : ∀ s ∈ I, ∀ r, ρ s r ∈ U) :
    HasDerivAt (fun s ↦ tpvCasimir Φ Ψ (Q s) (ρ s))
      (boxIntegral (fun r ↦ Ψ (ρ t₀ r) * partialTime Q t₀ r +
        (deriv Φ (ρ t₀ r) + Q t₀ r * deriv Ψ (ρ t₀ r)) * partialTime ρ t₀ r)) t₀ := by
  let F : ℝ → PlanarVec → ℝ := fun s r ↦ Φ (ρ s r) + Q s r * Ψ (ρ s r)
  have hF_cd : ContDiffOn ℝ 1 (Function.uncurry F) (I ×ˢ univ) :=
    (hΦ.comp hρ fun q hq ↦ hρ_in q.1 hq.1 q.2).add
      (hQ.mul (hΨ.comp hρ fun q hq ↦ hρ_in q.1 hq.1 q.2))
  have hF_pt : ∀ r : PlanarVec, partialTime F t₀ r = Ψ (ρ t₀ r) * partialTime Q t₀ r +
      (deriv Φ (ρ t₀ r) + Q t₀ r * deriv Ψ (ρ t₀ r)) * partialTime ρ t₀ r := fun r ↦ by
    have hd_ρ := hasDerivAt_timeSlice_hc hI ht₀ hρ (r := r)
    have hd_Q := hasDerivAt_timeSlice_hc hI ht₀ hQ (r := r)
    have hd_Φ : HasDerivAt Φ (deriv Φ (ρ t₀ r)) (ρ t₀ r) :=
      ((hΦ.contDiffAt (hU.mem_nhds (hρ_in t₀ ht₀ r))).differentiableAt one_ne_zero).hasDerivAt
    have hd_Ψ : HasDerivAt Ψ (deriv Ψ (ρ t₀ r)) (ρ t₀ r) :=
      ((hΨ.contDiffAt (hU.mem_nhds (hρ_in t₀ ht₀ r))).differentiableAt one_ne_zero).hasDerivAt
    have hd : HasDerivAt (fun s ↦ F s r) (deriv Φ (ρ t₀ r) * partialTime ρ t₀ r +
        (partialTime Q t₀ r * Ψ (ρ t₀ r) +
          Q t₀ r * (deriv Ψ (ρ t₀ r) * partialTime ρ t₀ r))) t₀ :=
      (hd_Φ.comp t₀ hd_ρ).add (hd_Q.mul (hd_Ψ.comp t₀ hd_ρ))
    rw [partialTime_apply, hd.deriv]; ring
  simpa only [tpvCasimir_apply] using
    (boxIntegral_hasDerivAt hI ht₀ hF_cd).congr_deriv (boxIntegral_congr hF_pt)

private lemma contDiffAt_deriv_of_contDiffAt_two {Φ : ℝ → ℝ} {x : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ x) : ContDiffAt ℝ 1 (deriv Φ) x := by
  have heq : deriv Φ = fun z ↦ ContinuousLinearMap.apply ℝ ℝ (1 : ℝ) (fderiv ℝ Φ z) :=
    funext fun z ↦ by simp [fderiv_eq_smul_deriv]
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp x
    (hΦ.fderiv_right (m := 1) (by norm_num))

/-- Pointwise kernel property:
`(Ψ(ρ), Φ'(ρ) + Q Ψ'(ρ), 0, 0)` lies in the kernel of both `tpvPoissonOpPaper` and
`tpvPoissonOpRepaired`. -/
theorem tpvCasimir_in_kernel_pointwise {Φ Ψ : ℝ → ℝ} {Q ρ : PlanarVec → ℝ} {r : PlanarVec}
    (hQ : DifferentiableAt ℝ Q r) (hρ : DifferentiableAt ℝ ρ r)
    (hΦ : ContDiffAt ℝ 2 Φ (ρ r)) (hΨ : ContDiffAt ℝ 2 Ψ (ρ r)) :
    let dQ : PlanarVec → ℝ := fun y ↦ Ψ (ρ y)
    let dρ : PlanarVec → ℝ := fun y ↦ deriv Φ (ρ y) + Q y * deriv Ψ (ρ y)
    tpvPoissonOpPaper Q ρ dQ dρ (fun _ ↦ 0) (fun _ ↦ 0) r = (0, 0, 0, 0) ∧
      tpvPoissonOpRepaired Q ρ dQ dρ (fun _ ↦ 0) (fun _ ↦ 0) r = (0, 0, 0, 0) := by
  intro dQ dρ
  have hΨ_d : DifferentiableAt ℝ Ψ (ρ r) := hΨ.differentiableAt (by norm_num)
  have hΦ'_d : DifferentiableAt ℝ (deriv Φ) (ρ r) :=
    (contDiffAt_deriv_of_contDiffAt_two hΦ).differentiableAt one_ne_zero
  have hΨ'_d : DifferentiableAt ℝ (deriv Ψ) (ρ r) :=
    (contDiffAt_deriv_of_contDiffAt_two hΨ).differentiableAt one_ne_zero
  have hΦ'ρ_d : DifferentiableAt ℝ (fun y ↦ deriv Φ (ρ y)) r := hΦ'_d.comp r hρ
  have hΨ'ρ_d : DifferentiableAt ℝ (fun y ↦ deriv Ψ (ρ y)) r := hΨ'_d.comp r hρ
  have h1 : jacobian2D Q dQ r + jacobian2D ρ dρ r = 0 := by
    rw [show dQ = fun y ↦ Ψ (ρ y) from rfl,
      show dρ = fun y ↦ deriv Φ (ρ y) + Q y * deriv Ψ (ρ y) from rfl,
      jacobian2D_comp_real_right hΨ_d hρ, jacobian2D_add_right hΦ'ρ_d (hQ.fun_mul hΨ'ρ_d),
      jacobian2D_comp_real_right hΦ'_d hρ, jacobian2D_mul_right hQ hΨ'ρ_d,
      jacobian2D_comp_real_right hΨ'_d hρ, jacobian2D_self, jacobian2D_swap ρ Q r]
    ring
  have h1' : -jacobian2D Q dQ r - jacobian2D ρ dρ r = 0 := by linarith
  have h2 : jacobian2D ρ dQ r = 0 := by
    rw [show dQ = fun y ↦ Ψ (ρ y) from rfl, jacobian2D_comp_real_right hΨ_d hρ,
      jacobian2D_self, mul_zero]
  simp [tpvPoissonOpPaper_apply, tpvPoissonOpRepaired_apply, h1, h1', h2]

/-- Unconditional right-slot bracket vanishing `{F, C_{Φ,Ψ}} = 0` for any 4-tuple
`(dFQ, dFρ, dFM, dFζ)` under both `tpvPoissonBracketPaper` and `tpvPoissonBracketRepaired`. -/
theorem tpvCasimir_bracket_right_eq_zero {Φ Ψ : ℝ → ℝ} {Q ρ : PlanarVec → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hΦ : ContDiffOn ℝ 2 Φ U) (hΨ : ContDiffOn ℝ 2 Ψ U)
    (hQ : Differentiable ℝ Q) (hρ : Differentiable ℝ ρ) (hρ_in : ∀ r, ρ r ∈ U)
    (dFQ dFρ dFM dFζ : PlanarVec → ℝ) :
    let dQ : PlanarVec → ℝ := fun y ↦ Ψ (ρ y)
    let dρ : PlanarVec → ℝ := fun y ↦ deriv Φ (ρ y) + Q y * deriv Ψ (ρ y)
    tpvPoissonBracketPaper Q ρ dFQ dFρ dFM dFζ dQ dρ (fun _ ↦ 0) (fun _ ↦ 0) = 0 ∧
      tpvPoissonBracketRepaired Q ρ dFQ dFρ dFM dFζ dQ dρ (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
  intro dQ dρ
  have hker : ∀ r : PlanarVec,
      tpvPoissonOpPaper Q ρ dQ dρ (fun _ ↦ 0) (fun _ ↦ 0) r = (0, 0, 0, 0) ∧
        tpvPoissonOpRepaired Q ρ dQ dρ (fun _ ↦ 0) (fun _ ↦ 0) r = (0, 0, 0, 0) := fun r ↦
    tpvCasimir_in_kernel_pointwise (hQ r) (hρ r)
      (hΦ.contDiffAt (hU.mem_nhds (hρ_in r))) (hΨ.contDiffAt (hU.mem_nhds (hρ_in r)))
  constructor
  · rw [tpvPoissonBracketPaper_apply]
    simp only [fun r ↦ (hker r).1, mul_zero, add_zero, boxIntegral_apply,
      intervalIntegral.integral_zero]
  · rw [tpvPoissonBracketRepaired_apply]
    simp only [fun r ↦ (hker r).2, mul_zero, add_zero, boxIntegral_apply,
      intervalIntegral.integral_zero]

/-- Theorem 4 (, left-slot bracket vanishing):
`{C_{Φ,Ψ}, F} = 0` for both `tpvPoissonBracketPaper` and `tpvPoissonBracketRepaired`. -/
theorem tpvCasimir_bracket_eq_zero {Φ Ψ : ℝ → ℝ} {Q ρ dFQ dFρ dFM dFζ : PlanarVec → ℝ}
    {U : Set ℝ} (hU : IsOpen U) (hΦ : ContDiffOn ℝ 2 Φ U) (hΨ : ContDiffOn ℝ 2 Ψ U)
    (hQ : ContDiff ℝ 2 Q) (hρ : ContDiff ℝ 2 ρ) (hρ_in : ∀ r, ρ r ∈ U)
    (hdFQ : ContDiff ℝ 1 dFQ) (hdFρ : ContDiff ℝ 1 dFρ)
    (hQ_z : IsZonalPeriodic Q) (hρ_z : IsZonalPeriodic ρ)
    (hdFQ_z : IsZonalPeriodic dFQ) (hdFρ_z : IsZonalPeriodic dFρ)
    (hbc : (VanishesOnChannelWalls dFQ ∧ (ConstOnChannelWalls ρ ∨ VanishesOnChannelWalls dFρ)) ∨
      (IsMeridionalPeriodic Q ∧ IsMeridionalPeriodic ρ ∧ IsMeridionalPeriodic dFQ ∧
        IsMeridionalPeriodic dFρ)) :
    let dQ : PlanarVec → ℝ := fun y ↦ Ψ (ρ y)
    let dρ : PlanarVec → ℝ := fun y ↦ deriv Φ (ρ y) + Q y * deriv Ψ (ρ y)
    tpvPoissonBracketPaper Q ρ dQ dρ (fun _ ↦ 0) (fun _ ↦ 0) dFQ dFρ dFM dFζ = 0 ∧
      tpvPoissonBracketRepaired Q ρ dQ dρ (fun _ ↦ 0) (fun _ ↦ 0) dFQ dFρ dFM dFζ = 0 := by
  intro dQ dρ
  have hdQ_cd : ContDiff ℝ 1 dQ := contDiff_iff_contDiffAt.mpr fun r ↦
    ((hΨ.contDiffAt (hU.mem_nhds (hρ_in r))).of_le one_le_two).comp r
      ((hρ.of_le one_le_two).contDiffAt)
  have hdρ_cd : ContDiff ℝ 1 dρ := contDiff_iff_contDiffAt.mpr fun r ↦
    ((contDiffAt_deriv_of_contDiffAt_two (hΦ.contDiffAt (hU.mem_nhds (hρ_in r)))).comp r
      ((hρ.of_le one_le_two).contDiffAt)).add ((hQ.of_le one_le_two).contDiffAt.mul
        ((contDiffAt_deriv_of_contDiffAt_two (hΨ.contDiffAt (hU.mem_nhds (hρ_in r)))).comp r
          ((hρ.of_le one_le_two).contDiffAt)))
  have hdQ_z : IsZonalPeriodic dQ :=
    isZonalPeriodic_iff.mpr fun y ↦ by dsimp [dQ]; rw [isZonalPeriodic_iff.mp hρ_z y]
  have hdρ_z : IsZonalPeriodic dρ := isZonalPeriodic_iff.mpr fun y ↦ by
    dsimp [dρ]; rw [isZonalPeriodic_iff.mp hρ_z y, isZonalPeriodic_iff.mp hQ_z y]
  have hbc_sk : (VanishesOnChannelWalls dQ ∧ VanishesOnChannelWalls dFQ) ∨
      (VanishesOnChannelWalls dQ ∧ VanishesOnChannelWalls dρ) ∨
      (VanishesOnChannelWalls dFQ ∧ VanishesOnChannelWalls dFρ) ∨
      ((VanishesOnChannelWalls dQ ∨ VanishesOnChannelWalls dFQ ∨ ConstOnChannelWalls Q) ∧
        ConstOnChannelWalls ρ) ∨
      (IsMeridionalPeriodic Q ∧ IsMeridionalPeriodic ρ ∧ IsMeridionalPeriodic dQ ∧
        IsMeridionalPeriodic dρ ∧ IsMeridionalPeriodic dFQ ∧ IsMeridionalPeriodic dFρ) := by
    rcases hbc with ⟨h1, h2 | h2⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inl h1), h2⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2,
        isMeridionalPeriodic_iff.mpr fun x ↦ by dsimp [dQ]; rw [isMeridionalPeriodic_iff.mp h2 x],
        isMeridionalPeriodic_iff.mpr fun x ↦ by
          dsimp [dρ]; rw [isMeridionalPeriodic_iff.mp h1 x, isMeridionalPeriodic_iff.mp h2 x],
        h3, h4⟩)))
  have hzero := tpvCasimir_bracket_right_eq_zero hU hΦ hΨ (hQ.differentiable (by norm_num))
    (hρ.differentiable (by norm_num)) hρ_in dFQ dFρ (fun _ ↦ 0) (fun _ ↦ 0)
  have hred_p : tpvPoissonBracketPaper Q ρ dQ dρ (fun _ ↦ 0) (fun _ ↦ 0) dFQ dFρ dFM dFζ =
      tpvPoissonBracketPaper Q ρ dQ dρ (fun _ ↦ 0) (fun _ ↦ 0) dFQ dFρ (fun _ ↦ 0)
        (fun _ ↦ 0) := by
    simp only [tpvPoissonBracketPaper_apply, tpvPoissonOpPaper_apply]
    exact boxIntegral_congr fun r ↦ by ring
  have hred_r : tpvPoissonBracketRepaired Q ρ dQ dρ (fun _ ↦ 0) (fun _ ↦ 0) dFQ dFρ dFM dFζ =
      tpvPoissonBracketRepaired Q ρ dQ dρ (fun _ ↦ 0) (fun _ ↦ 0) dFQ dFρ (fun _ ↦ 0)
        (fun _ ↦ 0) := by
    simp only [tpvPoissonBracketRepaired_apply, tpvPoissonOpRepaired_apply]
    exact boxIntegral_congr fun r ↦ by ring
  refine ⟨?_, ?_⟩
  · rw [hred_p, tpvPoissonBracketPaper_skew hQ hρ hdQ_cd hdρ_cd hdFQ hdFρ continuous_const
      continuous_const continuous_const continuous_const hQ_z hρ_z hdQ_z hdρ_z hdFQ_z hdFρ_z
      hbc_sk, hzero.1, neg_zero]
  · rw [hred_r, tpvPoissonBracketRepaired_skew hQ hρ hdQ_cd hdρ_cd hdFQ hdFρ continuous_const
      continuous_const continuous_const continuous_const hQ_z hρ_z hdQ_z hdρ_z hdFQ_z hdFρ_z
      hbc_sk, hzero.2, neg_zero]

/-! ### Section 3: Dynamical Conservation and Non-Vacuity Witness -/

/-- Dynamical conservation of Casimir functionals: along
any smooth solution `(ψ, ρ, ζ, wTilde, qF, qW)` of `SatisfiesTpvSystem` with `Q = qF + qW` and
either channel-wall or biperiodic boundary conditions, `d/dt C_{Φ,Ψ}(Q(t), ρ(t)) = 0`. -/
theorem tpvCasimir_conserved (P : ComParams) {Φ Ψ : ℝ → ℝ}
    {ψ ρ ζ wTilde qF qW Q : ℝ → PlanarVec → ℝ} {I U : Set ℝ} {t₀ : ℝ}
    (hI : IsOpen I) (ht₀ : t₀ ∈ I) (hU : IsOpen U)
    (hΦ : ContDiffOn ℝ 1 Φ U) (hΨ : ContDiffOn ℝ 1 Ψ U)
    (hsyst : SatisfiesTpvSystem P ψ ρ ζ wTilde qF qW I)
    (hQ : ∀ s ∈ I, ∀ r, Q s r = qF s r + qW s r)
    (hψ_reg : ContDiffOn ℝ 3 (Function.uncurry ψ) (I ×ˢ univ))
    (hρ_reg : ContDiffOn ℝ 2 (Function.uncurry ρ) (I ×ˢ univ))
    (hw_reg : ContDiffOn ℝ 2 (Function.uncurry wTilde) (I ×ˢ univ))
    (hζ_reg : ContDiffOn ℝ 2 (Function.uncurry ζ) (I ×ˢ univ))
    (hρ_in : ∀ s ∈ I, ∀ r, ρ s r ∈ U)
    (hz_ψ : IsZonalPeriodic (ψ t₀))
    (hz_ψ0 : IsZonalPeriodic (partialSpace 0 (ψ t₀)))
    (hz_ρ : IsZonalPeriodic (ρ t₀))
    (hz_w : IsZonalPeriodic (wTilde t₀))
    (hz_Q : IsZonalPeriodic (Q t₀))
    (hbc : (VanishesOnChannelWalls (ψ t₀) ∧ ConstOnChannelWalls (ρ t₀)) ∨
      (IsMeridionalPeriodic (ρ t₀) ∧ IsMeridionalPeriodic (partialSpace 1 (ψ t₀)) ∧
        IsMeridionalPeriodic (ψ t₀) ∧ IsMeridionalPeriodic (wTilde t₀) ∧
        IsMeridionalPeriodic (Q t₀))) :
    HasDerivAt (fun s ↦ tpvCasimir Φ Ψ (Q s) (ρ s)) 0 t₀ := by
  have hsyst' := satisfiesTpvSystem_iff.mp hsyst
  have hM_reg : ContDiffOn ℝ 2
      (Function.uncurry (fun s y ↦ P.sigma ^ 2 * wTilde s y)) (I ×ˢ univ) :=
    (contDiffOn_const (c := P.sigma ^ 2)).mul hw_reg
  have hqF_reg : ContDiffOn ℝ 1 (Function.uncurry qF) (I ×ˢ univ) :=
    (contDiffOn_divRhoGrad_hc hI hρ_reg hψ_reg).congr fun q hq ↦
      (hsyst' q.1 hq.1 q.2).2.1.trans (fluidTpv_apply _ _ _)
  have hqW_reg : ContDiffOn ℝ 1 (Function.uncurry qW) (I ×ˢ univ) :=
    (contDiffOn_jacobian2D_hc hI hM_reg hζ_reg).congr fun q hq ↦
      (hsyst' q.1 hq.1 q.2).2.2.1.trans (waveTpv_apply _ _ _ _)
  have hQ_reg : ContDiffOn ℝ 1 (Function.uncurry Q) (I ×ˢ univ) :=
    (hqF_reg.add hqW_reg).congr fun q hq ↦ hQ q.1 hq.1 q.2
  have hfv := tpvCasimir_firstVariation hI ht₀ hU hΦ hΨ hQ_reg (hρ_reg.of_le one_le_two) hρ_in
  let varpi : PlanarVec → ℝ := fun y ↦
    (1 / 2 : ℝ) * ‖gradient (ψ t₀) y‖ ^ 2 + P.sigma ^ 2 * wTilde t₀ y ^ 2 / (2 * ρ t₀ y ^ 2)
  have hψ_cd2 : ContDiff ℝ 2 (ψ t₀) :=
    (contDiff_slice_hc (m := 3) hI ht₀ hψ_reg).of_le (by norm_num)
  have hρ_cd2 : ContDiff ℝ 2 (ρ t₀) := contDiff_slice_hc (m := 2) hI ht₀ hρ_reg
  have hρ_cd1 := hρ_cd2.of_le one_le_two
  have hw_cd1 := (contDiff_slice_hc (m := 2) hI ht₀ hw_reg).of_le one_le_two
  have hQ_cd1 := contDiff_slice_hc (m := 1) hI ht₀ hQ_reg
  have hqF_cd1 := contDiff_slice_hc (m := 1) hI ht₀ hqF_reg
  have hqW_cd1 := contDiff_slice_hc (m := 1) hI ht₀ hqW_reg
  have hgradψ_cd1 := (contDiff_slice_hc (m := 2) hI ht₀
    (contDiffOn_gradient_hc hI (m := 2) hψ_reg)).of_le one_le_two
  have hρ_ne : ∀ y : PlanarVec, ρ t₀ y ≠ 0 := fun y ↦ (hsyst' t₀ ht₀ y).1
  have h2_cd1 : ContDiff ℝ 1 (fun y ↦ P.sigma ^ 2 * wTilde t₀ y ^ 2 / (2 * ρ t₀ y ^ 2)) :=
    (contDiff_const.mul (hw_cd1.pow 2)).div (contDiff_const.mul (hρ_cd1.pow 2))
      fun y ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hρ_ne y))
  have hvarpi_cd1 : ContDiff ℝ 1 varpi := by
    rw [show varpi = fun y ↦ (1 / 2 : ℝ) * ⟪gradient (ψ t₀) y, gradient (ψ t₀) y⟫_ℝ +
        (P.sigma ^ 2 * wTilde t₀ y ^ 2) / (2 * ρ t₀ y ^ 2) from
      funext fun y ↦ by simp only [varpi, real_inner_self_eq_norm_sq]]
    exact (contDiff_const.mul (hgradψ_cd1.inner ℝ hgradψ_cd1)).add h2_cd1
  have hΦρ_cd1 : ContDiff ℝ 1 (fun y ↦ Φ (ρ t₀ y)) := contDiff_iff_contDiffAt.mpr fun y ↦
    (hΦ.contDiffAt (hU.mem_nhds (hρ_in t₀ ht₀ y))).comp y hρ_cd1.contDiffAt
  have hΨρ_cd1 : ContDiff ℝ 1 (fun y ↦ Ψ (ρ t₀ y)) := contDiff_iff_contDiffAt.mpr fun y ↦
    (hΨ.contDiffAt (hU.mem_nhds (hρ_in t₀ ht₀ y))).comp y hρ_cd1.contDiffAt
  have hpt_Q : ∀ r : PlanarVec, partialTime Q t₀ r =
      -jacobian2D (ψ t₀) (Q t₀) r + jacobian2D (ρ t₀) varpi r := fun r ↦ by
    have hqFd := (hasDerivAt_timeSlice_hc hI ht₀ hqF_reg (r := r)).differentiableAt
    have hqWd := (hasDerivAt_timeSlice_hc hI ht₀ hqW_reg (r := r)).differentiableAt
    have hev : (fun s ↦ Q s r) =ᶠ[𝓝 t₀] fun s ↦ qF s r + qW s r :=
      Filter.eventually_of_mem (hI.mem_nhds ht₀) fun s hs ↦ hQ s hs r
    have hpt_add : partialTime Q t₀ r = partialTime qF t₀ r + partialTime qW t₀ r := by
      rw [partialTime_apply, partialTime_apply, partialTime_apply, hev.deriv_eq,
        deriv_fun_add hqFd hqWd]
    have hJ_Q : jacobian2D (ψ t₀) (Q t₀) r =
        jacobian2D (ψ t₀) (qF t₀) r + jacobian2D (ψ t₀) (qW t₀) r := by
      rw [show Q t₀ = fun y ↦ qF t₀ y + qW t₀ y from funext (hQ t₀ ht₀)]
      exact jacobian2D_add_right (hqF_cd1.differentiable one_ne_zero r)
        (hqW_cd1.differentiable one_ne_zero r)
    have hJ_v : jacobian2D (ρ t₀) varpi r =
        jacobian2D (ρ t₀) (fun y ↦ (1 / 2 : ℝ) * ‖gradient (ψ t₀) y‖ ^ 2) r +
        jacobian2D (ρ t₀) (fun y ↦ P.sigma ^ 2 * wTilde t₀ y ^ 2 / (2 * ρ t₀ y ^ 2)) r := by
      have hd1 : DifferentiableAt ℝ (fun y ↦ (1 / 2 : ℝ) * ‖gradient (ψ t₀) y‖ ^ 2) r := by
        rw [show (fun y ↦ (1 / 2 : ℝ) * ‖gradient (ψ t₀) y‖ ^ 2) = fun y ↦
            (1 / 2 : ℝ) * ⟪gradient (ψ t₀) y, gradient (ψ t₀) y⟫_ℝ from
          funext fun y ↦ by rw [real_inner_self_eq_norm_sq]]
        have hg := hgradψ_cd1.differentiable one_ne_zero r
        exact (hg.inner ℝ hg).const_mul _
      exact jacobian2D_add_right hd1 (h2_cd1.differentiable one_ne_zero r)
    linarith [(hsyst' t₀ ht₀ r).2.2.2.1, (hsyst' t₀ ht₀ r).2.2.2.2.1]
  have hpt_ρ : ∀ r : PlanarVec, partialTime ρ t₀ r = -jacobian2D (ψ t₀) (ρ t₀) r := fun r ↦ by
    linarith [(hsyst' t₀ ht₀ r).2.2.2.2.2.1]
  have hgradsq_eq : ∀ r : PlanarVec,
      ‖gradient (ψ t₀) r‖ ^ 2 = partialSpace 0 (ψ t₀) r ^ 2 + partialSpace 1 (ψ t₀) r ^ 2 :=
    fun r ↦ by
      rw [← real_inner_self_eq_norm_sq, inner_planarVec_eq, gradient_coord, gradient_coord]; ring
  have hz_ψ1 := isZonalPeriodic_partialSpace_one (hψ_cd2.of_le one_le_two) hz_ψ
  have hz_varpi : IsZonalPeriodic varpi := isZonalPeriodic_iff.mpr fun y ↦ by
    dsimp [varpi]; simp only [hgradsq_eq]
    rw [isZonalPeriodic_iff.mp hz_ψ0 y, isZonalPeriodic_iff.mp hz_ψ1 y,
      isZonalPeriodic_iff.mp hz_w y, isZonalPeriodic_iff.mp hz_ρ y]
  have hz_Ψρ : IsZonalPeriodic (fun y ↦ Ψ (ρ t₀ y)) :=
    isZonalPeriodic_iff.mpr fun y ↦ by dsimp; rw [isZonalPeriodic_iff.mp hz_ρ y]
  have hz_Φρ : IsZonalPeriodic (fun y ↦ Φ (ρ t₀ y)) :=
    isZonalPeriodic_iff.mpr fun y ↦ by dsimp; rw [isZonalPeriodic_iff.mp hz_ρ y]
  have hbc1 : VanishesOnChannelWalls (fun y ↦ Ψ (ρ t₀ y)) ∨ VanishesOnChannelWalls (Q t₀) ∨
      VanishesOnChannelWalls (ψ t₀) ∨ ConstOnChannelWalls (ψ t₀) ∨
      (IsMeridionalPeriodic (fun y ↦ Ψ (ρ t₀ y)) ∧ IsMeridionalPeriodic (ψ t₀) ∧
        IsMeridionalPeriodic (Q t₀)) := by
    rcases hbc with ⟨hw, _⟩ | ⟨hm_ρ, _, hm_ψ, _, hm_Q⟩
    · exact Or.inr (Or.inr (Or.inl hw))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨isMeridionalPeriodic_iff.mpr fun x ↦ by dsimp; rw [isMeridionalPeriodic_iff.mp hm_ρ x],
          hm_ψ, hm_Q⟩)))
  have hbc2 : VanishesOnChannelWalls (fun y ↦ Ψ (ρ t₀ y)) ∨ VanishesOnChannelWalls varpi ∨
      VanishesOnChannelWalls (ρ t₀) ∨ ConstOnChannelWalls (ρ t₀) ∨
      (IsMeridionalPeriodic (fun y ↦ Ψ (ρ t₀ y)) ∧ IsMeridionalPeriodic (ρ t₀) ∧
        IsMeridionalPeriodic varpi) := by
    rcases hbc with ⟨_, hc⟩ | ⟨hm_ρ, hm_ψ1, hm_ψ, hm_w, _⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl hc)))
    · have hm_ψ0 := isMeridionalPeriodic_partialSpace_zero (hψ_cd2.of_le one_le_two) hm_ψ
      exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨isMeridionalPeriodic_iff.mpr fun x ↦ by dsimp; rw [isMeridionalPeriodic_iff.mp hm_ρ x],
          hm_ρ, isMeridionalPeriodic_iff.mpr fun x ↦ by
            dsimp [varpi]; simp only [hgradsq_eq]
            rw [isMeridionalPeriodic_iff.mp hm_ψ0 x, isMeridionalPeriodic_iff.mp hm_ψ1 x,
              isMeridionalPeriodic_iff.mp hm_w x, isMeridionalPeriodic_iff.mp hm_ρ x]⟩)))
  have hbc3 : VanishesOnChannelWalls (ψ t₀) ∨ VanishesOnChannelWalls (fun y ↦ Φ (ρ t₀ y)) ∨
      ConstOnChannelWalls (ψ t₀) ∨
      (IsMeridionalPeriodic (ψ t₀) ∧ IsMeridionalPeriodic (fun y ↦ Φ (ρ t₀ y))) ∨
      (IsMeridionalPeriodic (partialSpace 0 (ψ t₀)) ∧
        IsMeridionalPeriodic (fun y ↦ Φ (ρ t₀ y))) := by
    rcases hbc with ⟨hw, _⟩ | ⟨hm_ρ, _, hm_ψ, _, _⟩
    · exact Or.inl hw
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hm_ψ, isMeridionalPeriodic_iff.mpr fun x ↦ by
          dsimp; rw [isMeridionalPeriodic_iff.mp hm_ρ x]⟩)))
  have hibp1 := boxIntegral_mul_jacobian2D_eq_neg_swap hΨρ_cd1 hψ_cd2 hQ_cd1 hz_Ψρ hz_ψ hz_Q hbc1
  have hibp2 := boxIntegral_mul_jacobian2D_eq_neg_swap hΨρ_cd1 hρ_cd2 hvarpi_cd1 hz_Ψρ hz_ρ
    hz_varpi hbc2
  have hibp3 := boxIntegral_jacobian2D_eq_zero hψ_cd2 hΦρ_cd1 hz_ψ hz_Φρ hbc3
  have hpt_Ψ : ∀ r : PlanarVec, Q t₀ r * (deriv Ψ (ρ t₀ r) * jacobian2D (ψ t₀) (ρ t₀) r) =
      Q t₀ r * jacobian2D (ψ t₀) (fun y ↦ Ψ (ρ t₀ y)) r := fun r ↦ by
    have hΨ_d := (hΨ.contDiffAt (hU.mem_nhds (hρ_in t₀ ht₀ r))).differentiableAt one_ne_zero
    rw [jacobian2D_comp_real_right hΨ_d (hρ_cd1.differentiable one_ne_zero r)]
  have hpt_Φ : ∀ r : PlanarVec, deriv Φ (ρ t₀ r) * jacobian2D (ψ t₀) (ρ t₀) r =
      jacobian2D (ψ t₀) (fun y ↦ Φ (ρ t₀ y)) r := fun r ↦ by
    have hΦ_d := (hΦ.contDiffAt (hU.mem_nhds (hρ_in t₀ ht₀ r))).differentiableAt one_ne_zero
    rw [jacobian2D_comp_real_right hΦ_d (hρ_cd1.differentiable one_ne_zero r)]
  have hJ2_zero : boxIntegral (fun r ↦ varpi r * jacobian2D (ρ t₀) (fun y ↦ Ψ (ρ t₀ y)) r) =
      0 := by
    have heq : ∀ r : PlanarVec, varpi r * jacobian2D (ρ t₀) (fun y ↦ Ψ (ρ t₀ y)) r = 0 :=
      fun r ↦ by
        have hΨ_d := (hΨ.contDiffAt (hU.mem_nhds (hρ_in t₀ ht₀ r))).differentiableAt one_ne_zero
        rw [jacobian2D_comp_real_right hΨ_d (hρ_cd1.differentiable one_ne_zero r), jacobian2D_self,
          mul_zero, mul_zero]
    simp only [boxIntegral_apply, heq, intervalIntegral.integral_zero]
  rw [hJ2_zero, neg_zero] at hibp2
  have hc_1 : Continuous (fun r ↦ Ψ (ρ t₀ r) * jacobian2D (ψ t₀) (Q t₀) r) :=
    hΨρ_cd1.continuous.mul (continuous_jacobian2D_hc (hψ_cd2.of_le one_le_two) hQ_cd1)
  have hc_2 : Continuous (fun r ↦ Q t₀ r * jacobian2D (ψ t₀) (fun y ↦ Ψ (ρ t₀ y)) r) :=
    hQ_cd1.continuous.mul (continuous_jacobian2D_hc (hψ_cd2.of_le one_le_two) hΨρ_cd1)
  have hc_12 : Continuous (fun r ↦ Ψ (ρ t₀ r) * jacobian2D (ψ t₀) (Q t₀) r +
      Q t₀ r * jacobian2D (ψ t₀) (fun y ↦ Ψ (ρ t₀ y)) r) := hc_1.add hc_2
  have hc_neg12 : Continuous (fun r ↦ -(Ψ (ρ t₀ r) * jacobian2D (ψ t₀) (Q t₀) r +
      Q t₀ r * jacobian2D (ψ t₀) (fun y ↦ Ψ (ρ t₀ y)) r)) := hc_12.neg
  have hc_3 : Continuous (fun r ↦ Ψ (ρ t₀ r) * jacobian2D (ρ t₀) varpi r) :=
    hΨρ_cd1.continuous.mul (continuous_jacobian2D_hc hρ_cd1 hvarpi_cd1)
  have hc_4 : Continuous (fun r ↦ jacobian2D (ψ t₀) (fun y ↦ Φ (ρ t₀ y)) r) :=
    continuous_jacobian2D_hc (hψ_cd2.of_le one_le_two) hΦρ_cd1
  have hc_34 : Continuous (fun r ↦ Ψ (ρ t₀ r) * jacobian2D (ρ t₀) varpi r -
      jacobian2D (ψ t₀) (fun y ↦ Φ (ρ t₀ y)) r) := hc_3.sub hc_4
  have hint : (fun r ↦ Ψ (ρ t₀ r) * partialTime Q t₀ r +
        (deriv Φ (ρ t₀ r) + Q t₀ r * deriv Ψ (ρ t₀ r)) * partialTime ρ t₀ r) = fun r ↦
      -(Ψ (ρ t₀ r) * jacobian2D (ψ t₀) (Q t₀) r +
        Q t₀ r * jacobian2D (ψ t₀) (fun y ↦ Ψ (ρ t₀ y)) r) +
      (Ψ (ρ t₀ r) * jacobian2D (ρ t₀) varpi r -
        jacobian2D (ψ t₀) (fun y ↦ Φ (ρ t₀ y)) r) := funext fun r ↦ by
    rw [hpt_Q r, hpt_ρ r, ← hpt_Ψ r, ← hpt_Φ r]; ring
  refine hfv.congr_deriv ?_
  rw [hint, boxIntegral_add hc_neg12 hc_34, boxIntegral_neg, boxIntegral_add hc_1 hc_2,
    boxIntegral_sub hc_3 hc_4, hibp1, hibp2, hibp3]
  ring

/-- Non-vacuity and nontrivial conservation witness: for every `P : ComParams`, an explicit
smooth ($C^\infty$) resting-current wave solution `(0, ρ, ζ, wTilde, 0, qW, qW)` to
`SatisfiesTpvSystem` with nontrivial wave TPV ($q_W(0, 0) \ne 0$) preserves the strictly
positive Casimir `tpvCasimir (fun u ↦ u ^ 2 / 2) (fun u ↦ u) (Q t) (ρ t) > 0`. -/
theorem tpvCasimir_conserved_nonVacuity (P : ComParams) :
    let Φ : ℝ → ℝ := fun u ↦ u ^ 2 / 2
    let Ψ : ℝ → ℝ := fun u ↦ u
    ∃ (ψ ρ ζ wTilde qF qW Q : ℝ → PlanarVec → ℝ),
      SatisfiesTpvSystem P ψ ρ ζ wTilde qF qW univ ∧
      (∀ t r, Q t r = qF t r + qW t r) ∧
      (∀ t, IsZonalPeriodic (ψ t) ∧ IsZonalPeriodic (partialSpace 0 (ψ t)) ∧
        IsZonalPeriodic (ρ t) ∧ IsZonalPeriodic (wTilde t) ∧ IsZonalPeriodic (Q t)) ∧
      (∀ t, VanishesOnChannelWalls (ψ t) ∧ ConstOnChannelWalls (ρ t)) ∧
      (∃ r₀, qW 0 r₀ ≠ 0) ∧
      (∀ t, HasDerivAt (fun s ↦ tpvCasimir Φ Ψ (Q s) (ρ s)) 0 t) ∧
      (∀ t, tpvCasimir Φ Ψ (Q t) (ρ t) = tpvCasimir Φ Ψ (Q 0) (ρ 0)) ∧
      0 < tpvCasimir Φ Ψ (Q 0) (ρ 0) := by
  intro Φ Ψ
  let ρ₁ : ℝ → ℝ := fun r₁ ↦ 1 + 0.2 * Real.sin (2 * Real.pi * r₁)
  let C : ℝ := P.rhoRef / (P.sigma ^ 2 * P.froude ^ 2)
  let Ω : ℝ → ℝ := fun r₁ ↦ Real.sqrt (C / ρ₁ r₁)
  let g : ℝ → ℝ := fun r₁ ↦ Real.sqrt (C * ρ₁ r₁)
  let ψ : ℝ → PlanarVec → ℝ := fun _ _ ↦ 0
  let ρ : ℝ → PlanarVec → ℝ := fun _ r ↦ ρ₁ (r 1)
  let θ : ℝ → PlanarVec → ℝ := fun t r ↦ Ω (r 1) * t + 2 * Real.pi * r 0
  let ζ : ℝ → PlanarVec → ℝ := fun t r ↦ Real.sin (θ t r)
  let wTilde : ℝ → PlanarVec → ℝ := fun t r ↦ g (r 1) * Real.cos (θ t r)
  let qF : ℝ → PlanarVec → ℝ := fun _ _ ↦ 0
  let qW : ℝ → PlanarVec → ℝ := fun t r ↦ waveTpv P (wTilde t) (ζ t) r
  have hρ1_lb : ∀ r₁ : ℝ, 0.8 ≤ ρ₁ r₁ := fun r₁ ↦ by
    have hs := Real.abs_sin_le_one (2 * Real.pi * r₁); rw [abs_le] at hs; dsimp [ρ₁]; linarith
  have hρ1_pos : ∀ r₁ : ℝ, 0 < ρ₁ r₁ := fun r₁ ↦ by linarith [hρ1_lb r₁]
  have hC_pos : 0 < C :=
    div_pos P.hrhoRef (mul_pos (sq_pos_of_ne_zero P.hsigma) (sq_pos_of_ne_zero P.hfroude))
  have hΩ_sq : ∀ r₁ : ℝ, Ω r₁ ^ 2 = C / ρ₁ r₁ := fun r₁ ↦
    Real.sq_sqrt (div_nonneg (le_of_lt hC_pos) (le_of_lt (hρ1_pos r₁)))
  have hg_eq : ∀ r₁ : ℝ, ρ₁ r₁ * Ω r₁ = g r₁ := fun r₁ ↦ by
    refine (sq_eq_sq₀ (mul_nonneg (le_of_lt (hρ1_pos r₁)) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)).mp ?_
    rw [mul_pow, hΩ_sq r₁, Real.sq_sqrt (mul_nonneg (le_of_lt hC_pos) (le_of_lt (hρ1_pos r₁)))]
    field_simp [ne_of_gt (hρ1_pos r₁)]
  let p₀ : PlanarVec →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ : PlanarVec →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hρ1_cd : ContDiff ℝ ⊤ ρ₁ :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp
      (contDiff_const.mul contDiff_id)))
  have hΩ_cd : ContDiff ℝ ⊤ Ω :=
    (contDiff_const.div hρ1_cd fun r₁ ↦ ne_of_gt (hρ1_pos r₁)).sqrt
      fun r₁ ↦ ne_of_gt (div_pos hC_pos (hρ1_pos r₁))
  have hg_cd : ContDiff ℝ ⊤ g :=
    (contDiff_const.mul hρ1_cd).sqrt fun r₁ ↦ ne_of_gt (mul_pos hC_pos (hρ1_pos r₁))
  have hρ_cd : ContDiff ℝ ⊤ (Function.uncurry ρ) := hρ1_cd.comp (p₁.contDiff.comp contDiff_snd)
  have hθ_cd : ContDiff ℝ ⊤ (Function.uncurry θ) :=
    ((hΩ_cd.comp (p₁.contDiff.comp contDiff_snd)).mul contDiff_fst).add
      (contDiff_const.mul (p₀.contDiff.comp contDiff_snd))
  have hζ_cd : ContDiff ℝ ⊤ (Function.uncurry ζ) := Real.contDiff_sin.comp hθ_cd
  have hw_cd : ContDiff ℝ ⊤ (Function.uncurry wTilde) :=
    (hg_cd.comp (p₁.contDiff.comp contDiff_snd)).mul (Real.contDiff_cos.comp hθ_cd)
  have hρ1_x : ∀ r₁ : ℝ, HasDerivAt ρ₁ (0.4 * Real.pi * Real.cos (2 * Real.pi * r₁)) r₁ :=
    fun r₁ ↦ by
      have hs := (Real.hasDerivAt_sin (2 * Real.pi * r₁)).comp r₁
        (by simpa using (hasDerivAt_id r₁).const_mul (2 * Real.pi))
      exact ((hs.const_mul 0.2).const_add 1).congr_deriv (by ring)
  have hg_deriv : ∀ z : ℝ, HasDerivAt g (Real.sqrt C *
      (0.4 * Real.pi * Real.cos (2 * Real.pi * z) / (2 * Real.sqrt (ρ₁ z)))) z := fun z ↦ by
    have hsq := (Real.hasDerivAt_sqrt (ne_of_gt (mul_pos hC_pos (hρ1_pos z)))).comp z
      ((hρ1_x z).const_mul C)
    refine hsq.congr_deriv ?_
    rw [Real.sqrt_mul (le_of_lt hC_pos) (ρ₁ z)]
    have hne1 := ne_of_gt (Real.sqrt_pos.mpr hC_pos)
    have hne2 := ne_of_gt (Real.sqrt_pos.mpr (hρ1_pos z))
    field_simp [hne1, hne2]; rw [Real.sq_sqrt (le_of_lt hC_pos)]
  have hθ_t : ∀ t r, HasDerivAt (fun s ↦ θ s r) (Ω (r 1)) t := fun t r ↦
    (((hasDerivAt_id t).const_mul (Ω (r 1))).add_const (2 * Real.pi * r 0)).congr_deriv
      (mul_one _)
  have hθ_x : ∀ t r,
      HasFDerivAt (θ t) ((deriv Ω (r 1) * t) • p₁ + (2 * Real.pi) • p₀) r := fun t r ↦ by
    have h1 : HasFDerivAt (fun y : PlanarVec ↦ Ω (y 1) * t) ((deriv Ω (r 1) * t) • p₁) r := by
      have hc :=
        ((hΩ_cd.contDiffAt.differentiableAt (by simp)).hasDerivAt.mul_const t).comp_hasFDerivAt
          r p₁.hasFDerivAt
      simpa [Function.comp_def, p₁] using hc
    have h2 : HasFDerivAt (fun y : PlanarVec ↦ 2 * Real.pi * y 0) ((2 * Real.pi) • p₀) r :=
      (p₀.hasFDerivAt.const_mul (2 * Real.pi)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact h1.add h2
  have hζ_eq : ∀ t r, partialTime ζ t r + jacobian2D (ψ t) (ζ t) r = wTilde t r / ρ t r :=
    fun t r ↦ by
      have hd := (Real.hasDerivAt_sin (θ t r)).comp t (hθ_t t r)
      rw [partialTime_apply, show (fun s ↦ ζ s r) = Real.sin ∘ fun s ↦ θ s r from rfl,
        hd.deriv, jacobian2D_const_left, add_zero]
      dsimp [wTilde, ρ]; rw [← hg_eq (r 1)]; field_simp [ne_of_gt (hρ1_pos (r 1))]
  have hw_eq : ∀ t r, partialTime (fun s y ↦ P.sigma ^ 2 * wTilde s y) t r +
      jacobian2D (ψ t) (fun y ↦ P.sigma ^ 2 * wTilde t y) r =
      -(P.rhoRef * ζ t r / P.froude ^ 2) := fun t r ↦ by
    have hc := ((Real.hasDerivAt_cos (θ t r)).comp t (hθ_t t r)).const_mul (P.sigma ^ 2 * g (r 1))
    rw [partialTime_apply, show (fun s ↦ P.sigma ^ 2 * wTilde s r) =
        fun y ↦ P.sigma ^ 2 * g (r 1) * (Real.cos ∘ fun s ↦ θ s r) y from
        funext fun _ ↦ by dsimp [wTilde]; ring,
      hc.deriv, jacobian2D_const_left, add_zero]
    have hmul : P.sigma ^ 2 * g (r 1) * (-Real.sin (θ t r) * Ω (r 1)) =
        -(P.sigma ^ 2 * (ρ₁ (r 1) * Ω (r 1) ^ 2) * Real.sin (θ t r)) := by
      rw [← hg_eq (r 1)]; ring
    rw [hmul, hΩ_sq (r 1)]; dsimp [C, ζ]
    field_simp [P.hsigma, P.hfroude, ne_of_gt (hρ1_pos (r 1))]
  have hqF0 : ∀ t r, fluidTpv (ρ t) (ψ t) r = 0 := fun t r ↦ by
    rw [fluidTpv_apply, divRhoGrad_apply]
    have hg0 : gradient (ψ t) = fun _ ↦ 0 :=
      funext fun y ↦ gradient_eq_zero_iff.mpr (hasFDerivAt_const 0 y).fderiv
    simp [hg0]
  have hsyst : SatisfiesTpvSystem P ψ ρ ζ wTilde qF qW univ :=
    satisfiesTpvSystem_iff.mpr fun t _ r ↦ by
      refine ⟨ne_of_gt (hρ1_pos (r 1)), (hqF0 t r).symm, rfl, ?_, ?_, ?_, hζ_eq t r, hw_eq t r⟩
      · simp only [qF, partialTime_apply, deriv_const, zero_add]
        have hg0 : gradient (ψ t) = fun _ ↦ 0 :=
          funext fun y ↦ gradient_eq_zero_iff.mpr (hasFDerivAt_const 0 y).fderiv
        have h1 : (fun y ↦ (1 / 2 : ℝ) * ‖gradient (ψ t) y‖ ^ 2) = fun _ ↦ 0 := by simp [hg0]
        rw [jacobian2D_const_left, h1, jacobian2D_const_right]
      · exact jacobian2D_waveTpv_evolution P isOpen_univ (mem_univ t)
          contDiff_const.contDiffOn (hρ_cd.of_le (by norm_num)).contDiffOn
          (hζ_cd.of_le (by norm_num)).contDiffOn (hw_cd.of_le (by norm_num)).contDiffOn
          (fun y ↦ ne_of_gt (hρ1_pos (y 1))) (fun _ _ _ ↦ rfl) (hζ_eq t) (hw_eq t)
      · rw [partialTime_apply, deriv_const, jacobian2D_const_left, add_zero]
  have hz_all : ∀ t, IsZonalPeriodic (ψ t) ∧ IsZonalPeriodic (partialSpace 0 (ψ t)) ∧
      IsZonalPeriodic (ρ t) ∧ IsZonalPeriodic (wTilde t) ∧ IsZonalPeriodic (qW t) := fun t ↦ by
    have hθ_per : ∀ y : ℝ, θ t (WithLp.toLp 2 ![1, y]) =
        θ t (WithLp.toLp 2 ![0, y]) + 2 * Real.pi := fun y ↦ by dsimp [θ]; ring
    have hz_ζ : IsZonalPeriodic (ζ t) := isZonalPeriodic_iff.mpr fun y ↦ by
      dsimp [ζ]; rw [hθ_per y, Real.sin_add_two_pi]
    have hz_w : IsZonalPeriodic (wTilde t) := isZonalPeriodic_iff.mpr fun y ↦ by
      dsimp [wTilde]; rw [hθ_per y, Real.cos_add_two_pi]
    have hz_qW : IsZonalPeriodic (qW t) := isZonalPeriodic_iff.mpr fun y ↦ by
      have hw_d0 := (contDiffAt_slice (t := t) (r := WithLp.toLp 2 ![0, y])
        hw_cd.contDiffAt).differentiableAt (by simp)
      have hw_d1 := (contDiffAt_slice (t := t) (r := WithLp.toLp 2 ![1, y])
        hw_cd.contDiffAt).differentiableAt (by simp)
      have hz_M : IsZonalPeriodic (fun r ↦ P.sigma ^ 2 * wTilde t r) :=
        isZonalPeriodic_iff.mpr fun z ↦ by dsimp; rw [isZonalPeriodic_iff.mp hz_w z]
      have hM_cd : ContDiff ℝ 1 (fun r ↦ P.sigma ^ 2 * wTilde t r) := contDiff_const.mul
        (contDiff_slice_hc (m := 1) isOpen_univ (mem_univ t) (hw_cd.of_le (by norm_num)).contDiffOn)
      have hζ_cd1 : ContDiff ℝ 1 (ζ t) :=
        contDiff_slice_hc (m := 1) isOpen_univ (mem_univ t) (hζ_cd.of_le (by norm_num)).contDiffOn
      have hM1 := isZonalPeriodic_iff.mp (isZonalPeriodic_partialSpace_one hM_cd hz_M) y
      have hζ1 := isZonalPeriodic_iff.mp (isZonalPeriodic_partialSpace_one hζ_cd1 hz_ζ) y
      have hM0_1 : partialSpace 0 (fun r ↦ P.sigma ^ 2 * wTilde t r) (WithLp.toLp 2 ![1, y]) =
          P.sigma ^ 2 * partialSpace 0 (wTilde t) (WithLp.toLp 2 ![1, y]) :=
        partialSpace_const_mul _ hw_d1
      have hM0_0 : partialSpace 0 (fun r ↦ P.sigma ^ 2 * wTilde t r) (WithLp.toLp 2 ![0, y]) =
          P.sigma ^ 2 * partialSpace 0 (wTilde t) (WithLp.toLp 2 ![0, y]) :=
        partialSpace_const_mul _ hw_d0
      have hw0 : partialSpace 0 (wTilde t) (WithLp.toLp 2 ![1, y]) =
          partialSpace 0 (wTilde t) (WithLp.toLp 2 ![0, y]) := by
        have hg_d (r : PlanarVec) :=
          (hg_cd.contDiffAt.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt r
            p₁.hasFDerivAt
        have hc (r : PlanarVec) :=
          (hg_d r).fun_mul ((Real.hasDerivAt_cos (θ t r)).comp_hasFDerivAt r (hθ_x t r))
        have heq : wTilde t = fun i ↦ (g ∘ p₁) i * (Real.cos ∘ θ t) i := rfl
        rw [partialSpace_def, partialSpace_def, heq, (hc (WithLp.toLp 2 ![1, y])).fderiv,
          (hc (WithLp.toLp 2 ![0, y])).fderiv]
        simp [p₀, p₁, planarBasis_def, hθ_per y, Real.sin_add_two_pi]
      have hζ0 : partialSpace 0 (ζ t) (WithLp.toLp 2 ![1, y]) =
          partialSpace 0 (ζ t) (WithLp.toLp 2 ![0, y]) := by
        have hc (r : PlanarVec) := (Real.hasDerivAt_sin (θ t r)).comp_hasFDerivAt r (hθ_x t r)
        have heq : ζ t = Real.sin ∘ θ t := rfl
        rw [partialSpace_def, partialSpace_def, heq, (hc (WithLp.toLp 2 ![1, y])).fderiv,
          (hc (WithLp.toLp 2 ![0, y])).fderiv]
        simp [p₀, p₁, planarBasis_def, hθ_per y, Real.cos_add_two_pi]
      dsimp [qW]; rw [waveTpv_apply, waveTpv_apply, jacobian2D_eq_partials, jacobian2D_eq_partials,
        hM0_1, hM0_0, hw0, hζ0, hM1, hζ1]
    exact ⟨isZonalPeriodic_iff.mpr fun _ ↦ rfl,
      isZonalPeriodic_iff.mpr fun y ↦ by simp [partialSpace_apply, ψ],
      isZonalPeriodic_iff.mpr fun y ↦ by simp [ρ], hz_w, hz_qW⟩
  have hwall_all : ∀ t, VanishesOnChannelWalls (ψ t) ∧ ConstOnChannelWalls (ρ t) := fun t ↦
    ⟨vanishesOnChannelWalls_iff.mpr fun _ ↦ ⟨rfl, rfl⟩,
      constOnChannelWalls_iff.mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  have hΦ_cd : ContDiffOn ℝ 1 Φ univ :=
    ((contDiff_id.pow 2).div_const 2).contDiffOn.of_le le_top
  have hΨ_cd : ContDiffOn ℝ 1 Ψ univ := contDiff_id.contDiffOn.of_le le_top
  have hcons : ∀ t : ℝ, HasDerivAt (fun s ↦ tpvCasimir Φ Ψ (qW s) (ρ s)) 0 t := fun t ↦
    tpvCasimir_conserved P isOpen_univ (mem_univ t) isOpen_univ hΦ_cd hΨ_cd hsyst (fun _ _ _ ↦ by
        simp [qF])
      contDiff_const.contDiffOn (hρ_cd.of_le (by norm_num)).contDiffOn
      (hw_cd.of_le (by norm_num)).contDiffOn (hζ_cd.of_le (by norm_num)).contDiffOn
      (fun _ _ _ ↦ mem_univ _) (hz_all t).1 (hz_all t).2.1 (hz_all t).2.2.1 (hz_all t).2.2.2.1
      (hz_all t).2.2.2.2 (Or.inl (hwall_all t))
  have hconst : ∀ t : ℝ, tpvCasimir Φ Ψ (qW t) (ρ t) = tpvCasimir Φ Ψ (qW 0) (ρ 0) := fun t ↦
    is_const_of_deriv_eq_zero
      (fun s ↦ (hcons s).differentiableAt) (fun s ↦ (hcons s).deriv) t 0
  have hqW_val : ∀ x y : ℝ, qW 0 (WithLp.toLp 2 ![x, y]) =
      -2 * Real.pi * P.sigma ^ 2 * Real.cos (2 * Real.pi * x) ^ 2 * deriv g y := fun x y ↦ by
    let r := WithLp.toLp 2 ![x, y]
    have hw_d := (contDiffAt_slice (t := 0) (r := r) hw_cd.contDiffAt).differentiableAt (by simp)
    have hcos_d : HasFDerivAt (fun v : PlanarVec ↦ Real.cos (2 * Real.pi * v 0))
        (-(2 * Real.pi * Real.sin (2 * Real.pi * x)) • p₀) r := by
      have hc := ((Real.hasDerivAt_cos (2 * Real.pi * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul (2 * Real.pi))).comp_hasFDerivAt r
          p₀.hasFDerivAt
      simpa [r, Function.comp_def, p₀, mul_comm] using hc
    have hg_d : HasFDerivAt (fun v : PlanarVec ↦ g (v 1)) (deriv g y • p₁) r :=
      (show HasFDerivAt (g ∘ p₁) (deriv g y • p₁) r from
        (hg_deriv y).differentiableAt.hasDerivAt.comp_hasFDerivAt r p₁.hasFDerivAt)
    have hw_p1 : partialSpace 1 (wTilde 0) r = deriv g y * Real.cos (2 * Real.pi * x) := by
      have heq : wTilde 0 = fun v : PlanarVec ↦ g (v 1) * Real.cos (2 * Real.pi * v 0) :=
        funext fun v ↦ by simp [wTilde, θ]
      rw [partialSpace_def, heq, (hg_d.fun_mul hcos_d).fderiv]
      simp [r, p₀, p₁, planarBasis_def, mul_comm]
    have hζ_d : HasFDerivAt (ζ 0)
        (Real.cos (θ 0 r) • ((deriv Ω (r 1) * 0) • p₁ + (2 * Real.pi) • p₀)) r :=
      (Real.hasDerivAt_sin (θ 0 r)).comp_hasFDerivAt r (hθ_x 0 r)
    have hζ_p1 : partialSpace 1 (ζ 0) r = 0 := by
      rw [partialSpace_def, hζ_d.fderiv]; simp [r, p₀, p₁, planarBasis_def]
    have hζ_p0 : partialSpace 0 (ζ 0) r = Real.cos (2 * Real.pi * x) * (2 * Real.pi) := by
      rw [partialSpace_def, hζ_d.fderiv]; simp [r, p₀, p₁, θ, planarBasis_def]
    rw [show qW 0 r = waveTpv P (wTilde 0) (ζ 0) r from rfl, waveTpv_apply,
      jacobian2D_const_mul_left (P.sigma ^ 2) hw_d, jacobian2D_eq_partials, hζ_p1, hζ_p0, hw_p1]
    ring
  have hqW0_ne : qW 0 0 ≠ 0 := by
    rw [show (0 : PlanarVec) = WithLp.toLp 2 ![0, 0] from planarVec_ext rfl rfl, hqW_val,
      (hg_deriv 0).deriv]
    simp only [mul_zero, Real.cos_zero, one_pow, mul_one, ρ₁, Real.sin_zero, add_zero,
      Real.sqrt_one]
    have hσ : 0 < P.sigma ^ 2 := sq_pos_of_ne_zero P.hsigma
    have hC_sq : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC_pos
    have hpos : 0 < 2 * Real.pi * P.sigma ^ 2 * (Real.sqrt C * (0.4 * Real.pi / (2 * 1))) := by
      positivity
    linarith
  have hcas_pos : 0 < tpvCasimir Φ Ψ (qW 0) (ρ 0) := by
    have hqW_int : boxIntegral (fun r ↦ qW 0 r * ρ 0 r) = 0 := by
      let H : ℝ → ℝ := fun z ↦ (Real.sqrt C / 3) * (ρ₁ z * Real.sqrt (ρ₁ z))
      have hH : ∀ z, HasDerivAt H (deriv g z * ρ₁ z) z := fun z ↦ by
        have hsq : HasDerivAt (fun u ↦ Real.sqrt (ρ₁ u))
            (1 / (2 * Real.sqrt (ρ₁ z)) * (0.4 * Real.pi * Real.cos (2 * Real.pi * z))) z :=
          (Real.hasDerivAt_sqrt (ne_of_gt (hρ1_pos z))).comp z (hρ1_x z)
        rw [(hg_deriv z).deriv]
        refine (((hρ1_x z).mul hsq).const_mul (Real.sqrt C / 3)).congr_deriv ?_
        have hne := ne_of_gt (Real.sqrt_pos.mpr (hρ1_pos z))
        field_simp [hne]; rw [Real.sq_sqrt (le_of_lt (hρ1_pos z))]; ring
      have hH_c : Continuous (fun z ↦ deriv g z * ρ₁ z) := by
        rw [show (fun z ↦ deriv g z * ρ₁ z) = fun z ↦ Real.sqrt C *
            (0.4 * Real.pi * Real.cos (2 * Real.pi * z) / (2 * Real.sqrt (ρ₁ z))) * ρ₁ z from
          funext fun z ↦ by rw [(hg_deriv z).deriv]]
        exact ((continuous_const.mul ((continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).div (continuous_const.mul hρ1_cd.continuous.sqrt)
            fun z ↦ mul_ne_zero two_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (hρ1_pos z))))).mul
          hρ1_cd.continuous)
      have hy0 : (∫ y in (0 : ℝ)..1, deriv g y * ρ₁ y) = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hH z)
          (hH_c.intervalIntegrable 0 1)]
        have h10 : ρ₁ 1 = ρ₁ 0 := by simp [ρ₁]
        simp [H, h10]
      rw [boxIntegral_apply]
      have hx0 : ∀ x : ℝ, (∫ y in (0 : ℝ)..1,
          qW 0 (WithLp.toLp 2 ![x, y]) * ρ 0 (WithLp.toLp 2 ![x, y])) = 0 := fun x ↦ by
        have hy1 : ∀ y : ℝ, (![x, y] 1 : ℝ) = y := fun _ ↦ rfl
        simp only [hqW_val, ρ, hy1]
        rw [show (fun y : ℝ ↦ -2 * Real.pi * P.sigma ^ 2 * Real.cos (2 * Real.pi * x) ^ 2 *
            deriv g y * ρ₁ y) = fun y ↦
            (-2 * Real.pi * P.sigma ^ 2 * Real.cos (2 * Real.pi * x) ^ 2) * (deriv g y * ρ₁ y)
          from funext fun _ ↦ by ring, intervalIntegral.integral_const_mul, hy0, mul_zero]
      simp_rw [hx0, intervalIntegral.integral_zero]
    have hρ_sl := contDiff_slice_hc (m := 1) isOpen_univ (mem_univ 0)
      (hρ_cd.of_le (by norm_num)).contDiffOn
    have hcΦ : Continuous (fun r ↦ Φ (ρ 0 r)) := (hρ_sl.continuous.pow 2).div_const 2
    have hcqW : Continuous (fun r ↦ qW 0 r * ρ 0 r) := by
      have heq : (fun r ↦ qW 0 r * ρ 0 r) =
          fun r ↦ jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde 0 y) (ζ 0) r * ρ 0 r :=
        funext fun r ↦ by dsimp [qW]; rw [waveTpv_apply]
      rw [heq]
      exact (continuous_jacobian2D_hc (contDiff_const.mul (contDiff_slice_hc (m := 1) isOpen_univ
        (mem_univ 0) (hw_cd.of_le (by norm_num)).contDiffOn))
        (contDiff_slice_hc (m := 1) isOpen_univ (mem_univ 0)
          (hζ_cd.of_le (by norm_num)).contDiffOn)).mul hρ_sl.continuous
    have hΦ_pos : 0 < boxIntegral (fun r ↦ Φ (ρ 0 r)) :=
      boxIntegral_pos_of_nonneg_of_pos hcΦ (fun r ↦ by dsimp [Φ]; positivity)
        (x₀ := 0) (y₀ := 0) ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ (by
          dsimp [Φ, ρ, ρ₁]; norm_num)
    rw [tpvCasimir_apply, show (fun r ↦ Φ (ρ 0 r) + qW 0 r * Ψ (ρ 0 r)) =
        fun r ↦ Φ (ρ 0 r) + qW 0 r * ρ 0 r from rfl, boxIntegral_add hcΦ hcqW, hqW_int, add_zero]
    exact hΦ_pos
  exact ⟨ψ, ρ, ζ, wTilde, qF, qW, qW, hsyst, fun _ _ ↦ by simp [qF], hz_all, hwall_all,
    ⟨0, hqW0_ne⟩, hcons, hconst, hcas_pos⟩

end Papers.arxiv_2202_04446
