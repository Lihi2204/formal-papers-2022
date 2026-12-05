module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: K. Mahesh Krishna, "C*-algebraic Smale Mean Value
Conjecture and Dubinin-Sugawa Dual Mean Value Conjecture", arXiv:2206.08154
(2022-06-16; Vestnik KRAUNC 54(2), 2026, pp. 38-47, DOI:
10.26117/2079-6641-2026-54-2-38-47), https://arxiv.org/abs/2206.08154.
Original paper copyright (c) 2022 K. Mahesh Krishna, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Papers.arxiv_2206_08154.Defs

/-!
# C⋆-Algebraic and Banach-Algebraic Smale and Dubinin–Sugawa Conjectures

This module formalizes all six C⋆-algebraic conjectures proposed in Sections 2 and 3 of
K. Mahesh Krishna, *C\*-algebraic Smale Mean Value Conjecture and Dubinin-Sugawa Dual Mean Value
Conjecture* (`arXiv:2206.08154`, `SMALE.tex`), together with their
Banach-algebraic formulations noted in Remark 3.4(i):
1. C⋆-algebraic Smale Mean Value Conjecture (`Papers.arxiv_2206_08154.CStarSmaleConjectureWeak`,
   `Papers.arxiv_2206_08154.CStarSmaleConjectureSharp`) and its strong order form
   (`Papers.arxiv_2206_08154.CStarStrongSmaleConjectureWeak`,
   `Papers.arxiv_2206_08154.CStarStrongSmaleConjectureSharp`), together with Proposition 2.3
   (`strong → norm` and `sharp → weak`).
2. Higher Order C⋆-algebraic Smale Mean Value Conjecture
   (`Papers.arxiv_2206_08154.CStarHigherOrderSmaleConjecture`).
3. C⋆-algebraic Miles–Leighton–Pilgrim Dynamics Conjecture
   (`Papers.arxiv_2206_08154.CStarMilesLeightonPilgrimConjecture`).
4. C⋆-algebraic Dubinin–Sugawa Dual Mean Value Conjecture
   (`Papers.arxiv_2206_08154.CStarDubininSugawaConjecture`) and its strong order form
   (`Papers.arxiv_2206_08154.CStarStrongDubininSugawaConjecture`).
5. Banach-algebraic versions (`Papers.arxiv_2206_08154.BanachSmaleConjectureWeak`,
   `Papers.arxiv_2206_08154.BanachSmaleConjectureSharp`,
   `Papers.arxiv_2206_08154.BanachSmaleConjecture`,
   `Papers.arxiv_2206_08154.BanachHigherOrderSmaleConjecture`,
   `Papers.arxiv_2206_08154.BanachMilesLeightonPilgrimConjecture`,
   `Papers.arxiv_2206_08154.BanachDubininSugawaConjecture`) from Remark 3.4(i).

## Main declarations

* `Papers.arxiv_2206_08154.CStarSmaleConjectureWeak`,
  `Papers.arxiv_2206_08154.CStarSmaleConjectureSharp`,
  `Papers.arxiv_2206_08154.CStarSmaleConjecture`,
  `Papers.arxiv_2206_08154.CStarSmaleConjecturePointwise`: weak, sharp, combined, and
  pointwise-disjunction forms of Conjecture `\label{CSMALE}` (together with
  `cstarSmaleConjecturePointwise_iff_weak` and `cstarSmaleConjecturePointwise_iff`).
* `Papers.arxiv_2206_08154.CStarStrongSmaleConjectureWeak`,
  `Papers.arxiv_2206_08154.CStarStrongSmaleConjectureSharp`,
  `Papers.arxiv_2206_08154.CStarStrongSmaleConjecture`,
  `Papers.arxiv_2206_08154.CStarStrongSmaleConjecturePointwise`: strong order forms
  (`\label{STRONGERCSMALE}`, together with `cstarStrongSmaleConjecturePointwise_iff_weak` and
  `cstarStrongSmaleConjecturePointwise_iff`).
* `Papers.arxiv_2206_08154.cstarStrongSmaleWeak_implies_cstarSmaleWeak`,
  `Papers.arxiv_2206_08154.cstarStrongSmaleSharp_implies_cstarSmaleSharp`,
  `Papers.arxiv_2206_08154.cstarStrongSmale_implies_cstarSmale`,
  `Papers.arxiv_2206_08154.cstarStrongSmalePointwise_implies_cstarSmalePointwise`:
  Proposition 2.3.
* `Papers.arxiv_2206_08154.CStarHigherOrderSmaleConjecture`: Conjecture `\label{HIGHERMEAN}`.
* `Papers.arxiv_2206_08154.CStarMilesLeightonPilgrimConjecture`: Conjecture `\label{DYNAMIC}`.
* `Papers.arxiv_2206_08154.CStarDubininSugawaConjecture`: Conjecture `\label{DUALSMALE}`.
* `Papers.arxiv_2206_08154.CStarStrongDubininSugawaConjecture`: Conjecture
  `\label{STRONGERDUALSMALE}`.
* `Papers.arxiv_2206_08154.BanachSmaleConjectureWeak`,
  `Papers.arxiv_2206_08154.BanachSmaleConjectureSharp`,
  `Papers.arxiv_2206_08154.BanachSmaleConjecture`,
  `Papers.arxiv_2206_08154.BanachSmaleConjecturePointwise`,
  `Papers.arxiv_2206_08154.banachSmaleConjecturePointwise_iff_weak`,
  `Papers.arxiv_2206_08154.banachSmaleConjecturePointwise_iff`,
  `Papers.arxiv_2206_08154.BanachHigherOrderSmaleConjecture`,
  `Papers.arxiv_2206_08154.BanachMilesLeightonPilgrimConjecture`,
  `Papers.arxiv_2206_08154.BanachDubininSugawaConjecture`: Banach-algebra formulations
  (Remark 3.4(i)).

## Source correspondence

Corresponds to `SMALE.tex`:
* Conjecture 2.1 (`\label{CSMALE}`, lines 230–239): `CStarSmaleConjectureWeak`,
  `CStarSmaleConjectureSharp`, `CStarSmaleConjecture`, `CStarSmaleConjecturePointwise`.
* Conjecture 2.2 (`\label{STRONGERCSMALE}`, lines 241–251): `CStarStrongSmaleConjectureWeak`,
  `CStarStrongSmaleConjectureSharp`, `CStarStrongSmaleConjecture`,
  `CStarStrongSmaleConjecturePointwise`.
* Proposition 2.3 (lines 252–262): `cstarStrongSmaleWeak_implies_cstarSmaleWeak`,
  `cstarStrongSmaleSharp_implies_cstarSmaleSharp`, `cstarStrongSmale_implies_cstarSmale`,
  `cstarStrongSmalePointwise_implies_cstarSmalePointwise`.
* Conjecture 2.5 (`\label{HIGHERMEAN}`, lines 289–295): `CStarHigherOrderSmaleConjecture`.
* Conjecture 2.7 (`\label{DYNAMIC}`, lines 312–322): `CStarMilesLeightonPilgrimConjecture`.
* Conjecture 3.1 (`\label{DUALSMALE}`, lines 328–333): `CStarDubininSugawaConjecture`.
* Conjecture 3.2 (`\label{STRONGERDUALSMALE}`, lines 335–340):
  `CStarStrongDubininSugawaConjecture`.
* Remark 3.4(i) (lines 352–354): `BanachSmaleConjectureWeak`, `BanachSmaleConjectureSharp`,
  `BanachSmaleConjecture`, `BanachSmaleConjecturePointwise`, `BanachHigherOrderSmaleConjecture`,
  `BanachMilesLeightonPilgrimConjecture`, `BanachDubininSugawaConjecture`.

## Formalization notes

All six conjectures are open-formulated C⋆-algebraic conjectures; their refutation at degree
$n = 3$ over $C(\overline{\mathbb{D}}, \mathbb{C})$ and $\mathbb{C} \times \mathbb{C}$ is proved in
`Papers/arxiv_2206_08154/Counterexamples.lean` and `Papers/arxiv_2206_08154/README.md`
(`## Formalization Notes`). Both the global-disjunction and pointwise-disjunction quantifier-scope
readings of Conjecture `\label{CSMALE}`, Conjecture `\label{STRONGERCSMALE}`, and Remark 3.4(i) are
formalized and proved equivalent.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2206_08154

section Definitions

variable (A : Type*) [CommCStarAlgebra A]

/-- Weak form ($c = 1$) of the C⋆-algebraic Smale Mean Value Conjecture
for degree-$n$ factored polynomials over a commutative C⋆-algebra `A`. -/
def CStarSmaleConjectureWeak (n : ℕ) : Prop :=
  2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
    ∃ w : A, factoredPolyDeriv a w = 0 ∧
      ‖factoredPoly a z - factoredPoly a w‖ / ‖z - w‖ ≤ ‖factoredPolyDeriv a z‖

/-- Sharp form ($c = (n - 1)/n$) of the C⋆-algebraic Smale Mean Value Conjecture
for degree-$n$ factored polynomials over a commutative C⋆-algebra `A`. -/
def CStarSmaleConjectureSharp (n : ℕ) : Prop :=
  2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
    ∃ w : A, factoredPolyDeriv a w = 0 ∧
      ‖factoredPoly a z - factoredPoly a w‖ / ‖z - w‖ ≤
        ((n : ℝ) - 1) / (n : ℝ) * ‖factoredPolyDeriv a z‖

/-- Combined C⋆-algebraic Smale Mean Value Conjecture (`\label{CSMALE}`, weak or sharp form)
for degree-$n$ factored polynomials over `A`. -/
def CStarSmaleConjecture (n : ℕ) : Prop :=
  CStarSmaleConjectureWeak A n ∨ CStarSmaleConjectureSharp A n

/-- Pointwise-disjunction form of the C⋆-algebraic Smale Mean Value Conjecture
for degree-$n$ factored polynomials over a commutative C⋆-algebra `A`. -/
def CStarSmaleConjecturePointwise (n : ℕ) : Prop :=
  2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
    ∃ w : A, factoredPolyDeriv a w = 0 ∧
      (‖factoredPoly a z - factoredPoly a w‖ / ‖z - w‖ ≤ ‖factoredPolyDeriv a z‖ ∨
        ‖factoredPoly a z - factoredPoly a w‖ / ‖z - w‖ ≤
          ((n : ℝ) - 1) / (n : ℝ) * ‖factoredPolyDeriv a z‖)

/-- Weak strong-order form of the C⋆-algebraic Smale Mean Value Conjecture
(`\label{STRONGERCSMALE}`, Equation `\label{ST}`). -/
def CStarStrongSmaleConjectureWeak (n : ℕ) : Prop :=
  2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
    ∃ w : A, factoredPolyDeriv a w = 0 ∧
      @LE.le A (CStarAlgebra.spectralOrder A).toLE
        ((factoredPoly a z - factoredPoly a w) * star (factoredPoly a z - factoredPoly a w))
        ((z - w) * factoredPolyDeriv a z * star (factoredPolyDeriv a z) * star (z - w))

/-- Sharp strong-order form of the C⋆-algebraic Smale Mean Value Conjecture
(`\label{STRONGERCSMALE}`, Equation `\label{SST}`). -/
def CStarStrongSmaleConjectureSharp (n : ℕ) : Prop :=
  2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
    ∃ w : A, factoredPolyDeriv a w = 0 ∧
      @LE.le A (CStarAlgebra.spectralOrder A).toLE
        ((factoredPoly a z - factoredPoly a w) * star (factoredPoly a z - factoredPoly a w))
        (((((n : ℝ) - 1) / (n : ℝ)) ^ 2 : ℂ) •
          ((z - w) * factoredPolyDeriv a z * star (factoredPolyDeriv a z) * star (z - w)))

/-- Combined strong-order C⋆-algebraic Smale Mean Value Conjecture. -/
def CStarStrongSmaleConjecture (n : ℕ) : Prop :=
  CStarStrongSmaleConjectureWeak A n ∨ CStarStrongSmaleConjectureSharp A n

/-- Pointwise-disjunction strong-order form of the C⋆-algebraic Smale Mean Value Conjecture. -/
def CStarStrongSmaleConjecturePointwise (n : ℕ) : Prop :=
  2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
    ∃ w : A, factoredPolyDeriv a w = 0 ∧
      (@LE.le A (CStarAlgebra.spectralOrder A).toLE
          ((factoredPoly a z - factoredPoly a w) * star (factoredPoly a z - factoredPoly a w))
          ((z - w) * factoredPolyDeriv a z * star (factoredPolyDeriv a z) * star (z - w)) ∨
        @LE.le A (CStarAlgebra.spectralOrder A).toLE
          ((factoredPoly a z - factoredPoly a w) * star (factoredPoly a z - factoredPoly a w))
          (((((n : ℝ) - 1) / (n : ℝ)) ^ 2 : ℂ) •
            ((z - w) * factoredPolyDeriv a z * star (factoredPolyDeriv a z) * star (z - w))))

/-- Higher Order C⋆-algebraic Smale Mean Value Conjecture
for degree-$n$ factored polynomials over `A`. -/
def CStarHigherOrderSmaleConjecture (n : ℕ) : Prop :=
  2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
    ∃ w : A, factoredPolyDeriv a w = 0 ∧
      ∀ k : ℕ, 2 ≤ k → k ≤ n →
        (‖factoredPolyIterDeriv k a z‖ / (k.factorial : ℝ)) *
          (‖factoredPoly a z - factoredPoly a w‖ ^ (k - 1) /
            ‖factoredPolyDeriv a z‖ ^ k) ≤ (4 : ℝ) ^ (k - 1)

/-- C⋆-algebraic Miles–Leighton–Pilgrim Dynamics Conjecture
for normalized degree-$n$ factored polynomials over `A`. -/
def CStarMilesLeightonPilgrimConjecture (n : ℕ) : Prop :=
  2 ≤ n → ∀ (a : Fin n → A),
    factoredPoly a 0 = 0 → factoredPolyDeriv a 0 = 1 →
    ∃ w : A, factoredPolyDeriv a w = 0 ∧
      ‖factoredPoly a w‖ / ‖w‖ ≤ 1 ∧
      Tendsto (fun m : ℕ ↦ (factoredPoly a)^[m] w) atTop (𝓝 0)

/-- C⋆-algebraic Dubinin–Sugawa Dual Mean Value Conjecture
for degree-$n$ factored polynomials over `A`. -/
def CStarDubininSugawaConjecture (n : ℕ) : Prop :=
  2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
    ∃ w : A, factoredPolyDeriv a w = 0 ∧
      ‖factoredPolyDeriv a z‖ / (n : ℝ) ≤
        ‖factoredPoly a z - factoredPoly a w‖ / ‖z - w‖

/-- Strong-order C⋆-algebraic Dubinin–Sugawa Dual Mean Value Conjecture. -/
def CStarStrongDubininSugawaConjecture (n : ℕ) : Prop :=
  2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
    ∃ w : A, factoredPolyDeriv a w = 0 ∧
      @LE.le A (CStarAlgebra.spectralOrder A).toLE
        ((((n : ℝ) ^ 2 : ℂ)⁻¹) •
          ((z - w) * factoredPolyDeriv a z * star (factoredPolyDeriv a z) * star (z - w)))
        ((factoredPoly a z - factoredPoly a w) * star (factoredPoly a z - factoredPoly a w))

theorem cstarSmaleConjectureWeak_def (n : ℕ) :
    CStarSmaleConjectureWeak A n ↔
      (2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
        ∃ w : A, factoredPolyDeriv a w = 0 ∧
          ‖factoredPoly a z - factoredPoly a w‖ / ‖z - w‖ ≤ ‖factoredPolyDeriv a z‖) := by
  rw [CStarSmaleConjectureWeak]

theorem cstarSmaleConjectureSharp_def (n : ℕ) :
    CStarSmaleConjectureSharp A n ↔
      (2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
        ∃ w : A, factoredPolyDeriv a w = 0 ∧
          ‖factoredPoly a z - factoredPoly a w‖ / ‖z - w‖ ≤
            ((n : ℝ) - 1) / (n : ℝ) * ‖factoredPolyDeriv a z‖) := by
  rw [CStarSmaleConjectureSharp]

theorem cstarSmaleConjecture_def (n : ℕ) :
    CStarSmaleConjecture A n ↔
      (CStarSmaleConjectureWeak A n ∨ CStarSmaleConjectureSharp A n) := by
  rw [CStarSmaleConjecture]

theorem cstarSmaleConjecturePointwise_def (n : ℕ) :
    CStarSmaleConjecturePointwise A n ↔
      (2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
        ∃ w : A, factoredPolyDeriv a w = 0 ∧
          (‖factoredPoly a z - factoredPoly a w‖ / ‖z - w‖ ≤ ‖factoredPolyDeriv a z‖ ∨
            ‖factoredPoly a z - factoredPoly a w‖ / ‖z - w‖ ≤
              ((n : ℝ) - 1) / (n : ℝ) * ‖factoredPolyDeriv a z‖)) := by
  rw [CStarSmaleConjecturePointwise]

theorem cstarStrongSmaleConjectureWeak_def (n : ℕ) :
    CStarStrongSmaleConjectureWeak A n ↔
      (2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
        ∃ w : A, factoredPolyDeriv a w = 0 ∧
          @LE.le A (CStarAlgebra.spectralOrder A).toLE
            ((factoredPoly a z - factoredPoly a w) * star (factoredPoly a z - factoredPoly a w))
            ((z - w) * factoredPolyDeriv a z * star (factoredPolyDeriv a z) * star (z - w))) := by
  rw [CStarStrongSmaleConjectureWeak]

theorem cstarStrongSmaleConjectureSharp_def (n : ℕ) :
    CStarStrongSmaleConjectureSharp A n ↔
      (2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
        ∃ w : A, factoredPolyDeriv a w = 0 ∧
          @LE.le A (CStarAlgebra.spectralOrder A).toLE
            ((factoredPoly a z - factoredPoly a w) * star (factoredPoly a z - factoredPoly a w))
            (((((n : ℝ) - 1) / (n : ℝ)) ^ 2 : ℂ) •
              ((z - w) * factoredPolyDeriv a z * star (factoredPolyDeriv a z) * star (z -
                w)))) := by
  rw [CStarStrongSmaleConjectureSharp]

theorem cstarStrongSmaleConjecture_def (n : ℕ) :
    CStarStrongSmaleConjecture A n ↔
      (CStarStrongSmaleConjectureWeak A n ∨ CStarStrongSmaleConjectureSharp A n) := by
  rw [CStarStrongSmaleConjecture]

theorem cstarStrongSmaleConjecturePointwise_def (n : ℕ) :
    CStarStrongSmaleConjecturePointwise A n ↔
      (2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
        ∃ w : A, factoredPolyDeriv a w = 0 ∧
          (@LE.le A (CStarAlgebra.spectralOrder A).toLE
              ((factoredPoly a z - factoredPoly a w) * star (factoredPoly a z - factoredPoly a w))
              ((z - w) * factoredPolyDeriv a z * star (factoredPolyDeriv a z) * star (z - w)) ∨
            @LE.le A (CStarAlgebra.spectralOrder A).toLE
              ((factoredPoly a z - factoredPoly a w) * star (factoredPoly a z - factoredPoly a w))
              (((((n : ℝ) - 1) / (n : ℝ)) ^ 2 : ℂ) •
                ((z - w) * factoredPolyDeriv a z * star (factoredPolyDeriv a z) *
                  star (z - w))))) := by
  rw [CStarStrongSmaleConjecturePointwise]

theorem cstarHigherOrderSmaleConjecture_def (n : ℕ) :
    CStarHigherOrderSmaleConjecture A n ↔
      (2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
        ∃ w : A, factoredPolyDeriv a w = 0 ∧
          ∀ k : ℕ, 2 ≤ k → k ≤ n →
            (‖factoredPolyIterDeriv k a z‖ / (k.factorial : ℝ)) *
              (‖factoredPoly a z - factoredPoly a w‖ ^ (k - 1) /
                ‖factoredPolyDeriv a z‖ ^ k) ≤ (4 : ℝ) ^ (k - 1)) := by
  rw [CStarHigherOrderSmaleConjecture]

theorem cstarMilesLeightonPilgrimConjecture_def (n : ℕ) :
    CStarMilesLeightonPilgrimConjecture A n ↔
      (2 ≤ n → ∀ (a : Fin n → A),
        factoredPoly a 0 = 0 → factoredPolyDeriv a 0 = 1 →
        ∃ w : A, factoredPolyDeriv a w = 0 ∧
          ‖factoredPoly a w‖ / ‖w‖ ≤ 1 ∧
          Tendsto (fun m : ℕ ↦ (factoredPoly a)^[m] w) atTop (𝓝 0)) := by
  rw [CStarMilesLeightonPilgrimConjecture]

theorem cstarDubininSugawaConjecture_def (n : ℕ) :
    CStarDubininSugawaConjecture A n ↔
      (2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
        ∃ w : A, factoredPolyDeriv a w = 0 ∧
          ‖factoredPolyDeriv a z‖ / (n : ℝ) ≤
            ‖factoredPoly a z - factoredPoly a w‖ / ‖z - w‖) := by
  rw [CStarDubininSugawaConjecture]

theorem cstarStrongDubininSugawaConjecture_def (n : ℕ) :
    CStarStrongDubininSugawaConjecture A n ↔
      (2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
        ∃ w : A, factoredPolyDeriv a w = 0 ∧
          @LE.le A (CStarAlgebra.spectralOrder A).toLE
            ((((n : ℝ) ^ 2 : ℂ)⁻¹) •
              ((z - w) * factoredPolyDeriv a z * star (factoredPolyDeriv a z) * star (z - w)))
            ((factoredPoly a z - factoredPoly a w) *
              star (factoredPoly a z - factoredPoly a w))) := by
  rw [CStarStrongDubininSugawaConjecture]

private lemma spectralOrder_le_iff [po : PartialOrder A] [sor : StarOrderedRing A] (x y : A) :
    @LE.le A (CStarAlgebra.spectralOrder A).toLE x y ↔ x ≤ y :=
  (@StarOrderedRing.le_iff A _ (CStarAlgebra.spectralOrder A) _
      (CStarAlgebra.spectralOrderedRing A) x y).trans
    (@StarOrderedRing.le_iff A _ po _ sor x y).symm

/-- Equivalence between `CStarStrongSmaleConjectureWeak A n` and any explicit
`StarOrderedRing` partial order on `A`. -/
theorem cstarStrongSmaleConjectureWeak_iff_of_starOrderedRing
    [PartialOrder A] [StarOrderedRing A] (n : ℕ) :
    CStarStrongSmaleConjectureWeak A n ↔
      (2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
        ∃ w : A, factoredPolyDeriv a w = 0 ∧
          (factoredPoly a z - factoredPoly a w) * star (factoredPoly a z - factoredPoly a w) ≤
            (z - w) * factoredPolyDeriv a z * star (factoredPolyDeriv a z) * star (z - w)) := by
  rw [cstarStrongSmaleConjectureWeak_def]
  simp only [spectralOrder_le_iff]

/-- Equivalence between `CStarStrongSmaleConjectureSharp A n` and any explicit
`StarOrderedRing` partial order on `A`. -/
theorem cstarStrongSmaleConjectureSharp_iff_of_starOrderedRing
    [PartialOrder A] [StarOrderedRing A] (n : ℕ) :
    CStarStrongSmaleConjectureSharp A n ↔
      (2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
        ∃ w : A, factoredPolyDeriv a w = 0 ∧
          (factoredPoly a z - factoredPoly a w) * star (factoredPoly a z - factoredPoly a w) ≤
            ((((n : ℝ) - 1) / (n : ℝ)) ^ 2 : ℂ) •
              ((z - w) * factoredPolyDeriv a z * star (factoredPolyDeriv a z) * star (z - w))) := by
  rw [cstarStrongSmaleConjectureSharp_def]
  simp only [spectralOrder_le_iff]

/-- Equivalence between `CStarStrongDubininSugawaConjecture A n` and any explicit
`StarOrderedRing` partial order on `A`. -/
theorem cstarStrongDubininSugawaConjecture_iff_of_starOrderedRing
    [PartialOrder A] [StarOrderedRing A] (n : ℕ) :
    CStarStrongDubininSugawaConjecture A n ↔
      (2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
        ∃ w : A, factoredPolyDeriv a w = 0 ∧
          (((n : ℝ) ^ 2 : ℂ)⁻¹) •
              ((z - w) * factoredPolyDeriv a z * star (factoredPolyDeriv a z) * star (z - w)) ≤
            (factoredPoly a z - factoredPoly a w) *
              star (factoredPoly a z - factoredPoly a w)) := by
  rw [cstarStrongDubininSugawaConjecture_def]
  simp only [spectralOrder_le_iff]

end Definitions

section BanachDefinitions

variable (A : Type*) [NormedCommRing A]

/-- Weak form ($c = 1$) of the Banach-algebraic Smale Mean Value Conjecture
(`\label{CSMALE}`, Remark 3.4(i)) for degree-$n$ factored polynomials over a unital commutative
complex Banach algebra `A`. -/
def BanachSmaleConjectureWeak (n : ℕ) : Prop :=
  2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
    ∃ w : A, factoredPolyDeriv a w = 0 ∧
      ‖factoredPoly a z - factoredPoly a w‖ / ‖z - w‖ ≤ ‖factoredPolyDeriv a z‖

/-- Sharp form ($c = (n - 1)/n$) of the Banach-algebraic Smale Mean Value Conjecture
(`\label{CSMALE}`, Remark 3.4(i)) for degree-$n$ factored polynomials over a unital commutative
complex Banach algebra `A`. -/
def BanachSmaleConjectureSharp (n : ℕ) : Prop :=
  2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
    ∃ w : A, factoredPolyDeriv a w = 0 ∧
      ‖factoredPoly a z - factoredPoly a w‖ / ‖z - w‖ ≤
        ((n : ℝ) - 1) / (n : ℝ) * ‖factoredPolyDeriv a z‖

/-- Combined Banach-algebraic Smale Mean Value Conjecture (`\label{CSMALE}`, Remark 3.4(i),
weak or sharp form) for degree-$n$ factored polynomials over `A`. -/
def BanachSmaleConjecture (n : ℕ) : Prop :=
  BanachSmaleConjectureWeak A n ∨ BanachSmaleConjectureSharp A n

/-- Pointwise-disjunction form of the Banach-algebraic Smale Mean Value Conjecture
(`\label{CSMALE}`, Remark 3.4(i)) for degree-$n$ factored polynomials over `A`. -/
def BanachSmaleConjecturePointwise (n : ℕ) : Prop :=
  2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
    ∃ w : A, factoredPolyDeriv a w = 0 ∧
      (‖factoredPoly a z - factoredPoly a w‖ / ‖z - w‖ ≤ ‖factoredPolyDeriv a z‖ ∨
        ‖factoredPoly a z - factoredPoly a w‖ / ‖z - w‖ ≤
          ((n : ℝ) - 1) / (n : ℝ) * ‖factoredPolyDeriv a z‖)

/-- Higher Order Banach-algebraic Smale Mean Value Conjecture (`\label{HIGHERMEAN}`, Remark 3.4(i))
for degree-$n$ factored polynomials over a unital commutative complex Banach algebra `A`. -/
def BanachHigherOrderSmaleConjecture (n : ℕ) : Prop :=
  2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
    ∃ w : A, factoredPolyDeriv a w = 0 ∧
      ∀ k : ℕ, 2 ≤ k → k ≤ n →
        (‖factoredPolyIterDeriv k a z‖ / (k.factorial : ℝ)) *
          (‖factoredPoly a z - factoredPoly a w‖ ^ (k - 1) /
            ‖factoredPolyDeriv a z‖ ^ k) ≤ (4 : ℝ) ^ (k - 1)

/-- Banach-algebraic Miles–Leighton–Pilgrim Dynamics Conjecture (`\label{DYNAMIC}`, Remark 3.4(i))
for normalized degree-$n$ factored polynomials over a unital commutative complex Banach algebra
`A`. -/
def BanachMilesLeightonPilgrimConjecture (n : ℕ) : Prop :=
  2 ≤ n → ∀ (a : Fin n → A),
    factoredPoly a 0 = 0 → factoredPolyDeriv a 0 = 1 →
    ∃ w : A, factoredPolyDeriv a w = 0 ∧
      ‖factoredPoly a w‖ / ‖w‖ ≤ 1 ∧
      Tendsto (fun m : ℕ ↦ (factoredPoly a)^[m] w) atTop (𝓝 0)

/-- Banach-algebraic Dubinin–Sugawa Dual Mean Value Conjecture (`\label{DUALSMALE}`,
Remark 3.4(i)) for degree-$n$ factored polynomials over a unital commutative complex Banach algebra
`A`. -/
def BanachDubininSugawaConjecture (n : ℕ) : Prop :=
  2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
    ∃ w : A, factoredPolyDeriv a w = 0 ∧
      ‖factoredPolyDeriv a z‖ / (n : ℝ) ≤
        ‖factoredPoly a z - factoredPoly a w‖ / ‖z - w‖

theorem banachSmaleConjectureWeak_def (n : ℕ) :
    BanachSmaleConjectureWeak A n ↔
      (2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
        ∃ w : A, factoredPolyDeriv a w = 0 ∧
          ‖factoredPoly a z - factoredPoly a w‖ / ‖z - w‖ ≤ ‖factoredPolyDeriv a z‖) := by
  rw [BanachSmaleConjectureWeak]

theorem banachSmaleConjectureSharp_def (n : ℕ) :
    BanachSmaleConjectureSharp A n ↔
      (2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
        ∃ w : A, factoredPolyDeriv a w = 0 ∧
          ‖factoredPoly a z - factoredPoly a w‖ / ‖z - w‖ ≤
            ((n : ℝ) - 1) / (n : ℝ) * ‖factoredPolyDeriv a z‖) := by
  rw [BanachSmaleConjectureSharp]

theorem banachSmaleConjecture_def (n : ℕ) :
    BanachSmaleConjecture A n ↔
      (BanachSmaleConjectureWeak A n ∨ BanachSmaleConjectureSharp A n) := by
  rw [BanachSmaleConjecture]

theorem banachSmaleConjecturePointwise_def (n : ℕ) :
    BanachSmaleConjecturePointwise A n ↔
      (2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
        ∃ w : A, factoredPolyDeriv a w = 0 ∧
          (‖factoredPoly a z - factoredPoly a w‖ / ‖z - w‖ ≤ ‖factoredPolyDeriv a z‖ ∨
            ‖factoredPoly a z - factoredPoly a w‖ / ‖z - w‖ ≤
              ((n : ℝ) - 1) / (n : ℝ) * ‖factoredPolyDeriv a z‖)) := by
  rw [BanachSmaleConjecturePointwise]

theorem banachHigherOrderSmaleConjecture_def (n : ℕ) :
    BanachHigherOrderSmaleConjecture A n ↔
      (2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
        ∃ w : A, factoredPolyDeriv a w = 0 ∧
          ∀ k : ℕ, 2 ≤ k → k ≤ n →
            (‖factoredPolyIterDeriv k a z‖ / (k.factorial : ℝ)) *
              (‖factoredPoly a z - factoredPoly a w‖ ^ (k - 1) /
                ‖factoredPolyDeriv a z‖ ^ k) ≤ (4 : ℝ) ^ (k - 1)) := by
  rw [BanachHigherOrderSmaleConjecture]

theorem banachMilesLeightonPilgrimConjecture_def (n : ℕ) :
    BanachMilesLeightonPilgrimConjecture A n ↔
      (2 ≤ n → ∀ (a : Fin n → A),
        factoredPoly a 0 = 0 → factoredPolyDeriv a 0 = 1 →
        ∃ w : A, factoredPolyDeriv a w = 0 ∧
          ‖factoredPoly a w‖ / ‖w‖ ≤ 1 ∧
          Tendsto (fun m : ℕ ↦ (factoredPoly a)^[m] w) atTop (𝓝 0)) := by
  rw [BanachMilesLeightonPilgrimConjecture]

theorem banachDubininSugawaConjecture_def (n : ℕ) :
    BanachDubininSugawaConjecture A n ↔
      (2 ≤ n → ∀ (a : Fin n → A) (z : A), factoredPolyDeriv a z ≠ 0 →
        ∃ w : A, factoredPolyDeriv a w = 0 ∧
          ‖factoredPolyDeriv a z‖ / (n : ℝ) ≤
            ‖factoredPoly a z - factoredPoly a w‖ / ‖z - w‖) := by
  rw [BanachDubininSugawaConjecture]

end BanachDefinitions

section BanachImplications

variable {A : Type*} [NormedCommRing A]

/-- Sharp form implies weak form for `BanachSmaleConjecture`. -/
theorem banachSmaleSharp_implies_banachSmaleWeak {n : ℕ}
    (h : BanachSmaleConjectureSharp A n) : BanachSmaleConjectureWeak A n := by
  rw [banachSmaleConjectureWeak_def]
  intro hn a z hz
  obtain ⟨w, hw, hle⟩ := (banachSmaleConjectureSharp_def A n).mp h hn a z hz
  refine ⟨w, hw, hle.trans ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcoeff : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]; linarith
  exact mul_le_of_le_one_left (norm_nonneg _) hcoeff

/-- Combined `BanachSmaleConjecture` (`Weak ∨ Sharp`) is equivalent to
`BanachSmaleConjectureWeak`. -/
theorem banachSmaleConjecture_iff_weak {n : ℕ} :
    BanachSmaleConjecture A n ↔ BanachSmaleConjectureWeak A n := by
  rw [banachSmaleConjecture_def]
  exact ⟨fun h ↦ h.elim id banachSmaleSharp_implies_banachSmaleWeak, Or.inl⟩

/-- Pointwise-disjunction `BanachSmaleConjecturePointwise` is equivalent to
`BanachSmaleConjectureWeak`. -/
theorem banachSmaleConjecturePointwise_iff_weak {n : ℕ} :
    BanachSmaleConjecturePointwise A n ↔ BanachSmaleConjectureWeak A n := by
  rw [banachSmaleConjecturePointwise_def, banachSmaleConjectureWeak_def]
  constructor
  · intro h hn a z hz
    obtain ⟨w, hw, hdisj⟩ := h hn a z hz
    refine ⟨w, hw, hdisj.elim id fun hle ↦ hle.trans ?_⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hcoeff : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]; linarith
    exact mul_le_of_le_one_left (norm_nonneg _) hcoeff
  · intro h hn a z hz
    obtain ⟨w, hw, hle⟩ := h hn a z hz
    exact ⟨w, hw, Or.inl hle⟩

/-- Pointwise-disjunction `BanachSmaleConjecturePointwise` is equivalent to
`BanachSmaleConjecture`. -/
theorem banachSmaleConjecturePointwise_iff {n : ℕ} :
    BanachSmaleConjecturePointwise A n ↔ BanachSmaleConjecture A n :=
  banachSmaleConjecturePointwise_iff_weak.trans banachSmaleConjecture_iff_weak.symm

end BanachImplications

section PropositionTwoThree

variable {A : Type*} [CommCStarAlgebra A]

private lemma norm_div_le_mul_of_mul_star_le {c : ℝ} {p q : A}
    (hle : @LE.le A (CStarAlgebra.spectralOrder A).toLE
      (p * star p) (((c ^ 2 : ℝ) : ℂ) • (q * star q))) :
    ‖p‖ ^ 2 ≤ c ^ 2 * ‖q‖ ^ 2 := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  have h0 : 0 ≤ p * star p := mul_star_self_nonneg p
  have hnorm := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle h0
  rw [CStarRing.norm_self_mul_star, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg c),
    CStarRing.norm_self_mul_star] at hnorm
  linarith

private lemma div_le_mul_of_sq_le {c x y z : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hsq : x ^ 2 ≤ c ^ 2 * (y * z) ^ 2) :
    x / y ≤ c * z := by
  by_cases hy0 : y = 0
  · subst hy0; simp [mul_nonneg hc hz]
  have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
  rw [div_le_iff₀ hy_pos]
  have hsq' : x ^ 2 ≤ (c * z * y) ^ 2 := by
    calc x ^ 2 ≤ c ^ 2 * (y * z) ^ 2 := hsq
      _ = (c * z * y) ^ 2 := by ring
  nlinarith [mul_nonneg (mul_nonneg hc hz) hy]

/-- Sharp form implies weak form for `CStarSmaleConjecture`. -/
theorem cstarSmaleSharp_implies_cstarSmaleWeak {n : ℕ}
    (h : CStarSmaleConjectureSharp A n) : CStarSmaleConjectureWeak A n := by
  rw [cstarSmaleConjectureWeak_def]
  intro hn a z hz
  obtain ⟨w, hw, hle⟩ := (cstarSmaleConjectureSharp_def A n).mp h hn a z hz
  refine ⟨w, hw, hle.trans ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcoeff : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]; linarith
  exact mul_le_of_le_one_left (norm_nonneg _) hcoeff

/-- Combined `CStarSmaleConjecture` (`Weak ∨ Sharp`) is equivalent to `CStarSmaleConjectureWeak`. -/
theorem cstarSmaleConjecture_iff_weak {n : ℕ} :
    CStarSmaleConjecture A n ↔ CStarSmaleConjectureWeak A n := by
  rw [cstarSmaleConjecture_def]
  exact ⟨fun h ↦ h.elim id cstarSmaleSharp_implies_cstarSmaleWeak, Or.inl⟩

/-- Pointwise-disjunction `CStarSmaleConjecturePointwise` is equivalent to
`CStarSmaleConjectureWeak`. -/
theorem cstarSmaleConjecturePointwise_iff_weak {n : ℕ} :
    CStarSmaleConjecturePointwise A n ↔ CStarSmaleConjectureWeak A n := by
  rw [cstarSmaleConjecturePointwise_def, cstarSmaleConjectureWeak_def]
  constructor
  · intro h hn a z hz
    obtain ⟨w, hw, hdisj⟩ := h hn a z hz
    refine ⟨w, hw, hdisj.elim id fun hle ↦ hle.trans ?_⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hcoeff : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]; linarith
    exact mul_le_of_le_one_left (norm_nonneg _) hcoeff
  · intro h hn a z hz
    obtain ⟨w, hw, hle⟩ := h hn a z hz
    exact ⟨w, hw, Or.inl hle⟩

/-- Pointwise-disjunction `CStarSmaleConjecturePointwise` is equivalent to
`CStarSmaleConjecture`. -/
theorem cstarSmaleConjecturePointwise_iff {n : ℕ} :
    CStarSmaleConjecturePointwise A n ↔ CStarSmaleConjecture A n :=
  cstarSmaleConjecturePointwise_iff_weak.trans cstarSmaleConjecture_iff_weak.symm

/-- Sharp strong-order form implies weak strong-order form for `CStarStrongSmaleConjecture`. -/
theorem cstarStrongSmaleSharp_implies_cstarStrongSmaleWeak {n : ℕ}
    (h : CStarStrongSmaleConjectureSharp A n) :
    CStarStrongSmaleConjectureWeak A n := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  rw [cstarStrongSmaleConjectureWeak_def]
  intro hn a z hz
  obtain ⟨w, hw, hle⟩ := (cstarStrongSmaleConjectureSharp_def A n).mp h hn a z hz
  refine ⟨w, hw, hle.trans ?_⟩
  set X : A := (z - w) * factoredPolyDeriv a z * star (factoredPolyDeriv a z) * star (z - w)
  have hX_eq : X = ((z - w) * factoredPolyDeriv a z) * star ((z - w) * factoredPolyDeriv a z) := by
    dsimp [X]
    rw [star_mul]
    ring
  have hX_nonneg : 0 ≤ X := by
    rw [hX_eq]
    exact mul_star_self_nonneg _
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]
    linarith
  have h0 : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    exact div_nonneg (by linarith) hn_pos.le
  have hsq : (((n : ℝ) - 1) / (n : ℝ)) ^ 2 ≤ 1 := by nlinarith
  have hsmul : ((((n : ℝ) - 1) / (n : ℝ)) ^ 2 : ℝ) • X ≤ (1 : ℝ) • X :=
    smul_le_smul_of_nonneg_right hsq hX_nonneg
  have hnum : ((((n : ℝ) - 1) / (n : ℝ)) ^ 2 : ℂ) =
      algebraMap ℝ ℂ ((((n : ℝ) - 1) / (n : ℝ)) ^ 2) := by
    push_cast
    rfl
  rw [hnum, algebraMap_smul]
  simpa using hsmul

/-- Combined `CStarStrongSmaleConjecture` (`Weak ∨ Sharp`) is equivalent to
`CStarStrongSmaleConjectureWeak`. -/
theorem cstarStrongSmaleConjecture_iff_weak {n : ℕ} :
    CStarStrongSmaleConjecture A n ↔ CStarStrongSmaleConjectureWeak A n := by
  rw [cstarStrongSmaleConjecture_def]
  exact ⟨fun h ↦ h.elim id cstarStrongSmaleSharp_implies_cstarStrongSmaleWeak, Or.inl⟩

/-- Pointwise-disjunction `CStarStrongSmaleConjecturePointwise` is equivalent to
`CStarStrongSmaleConjectureWeak`. -/
theorem cstarStrongSmaleConjecturePointwise_iff_weak {n : ℕ} :
    CStarStrongSmaleConjecturePointwise A n ↔ CStarStrongSmaleConjectureWeak A n := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  rw [cstarStrongSmaleConjecturePointwise_def, cstarStrongSmaleConjectureWeak_def]
  constructor
  · intro h hn a z hz
    obtain ⟨w, hw, hdisj⟩ := h hn a z hz
    refine ⟨w, hw, hdisj.elim id fun hle ↦ hle.trans ?_⟩
    set X : A := (z - w) * factoredPolyDeriv a z * star (factoredPolyDeriv a z) * star (z - w)
    have hX_eq : X =
      ((z - w) * factoredPolyDeriv a z) * star ((z - w) * factoredPolyDeriv a z) := by
      dsimp [X]
      rw [star_mul]
      ring
    have hX_nonneg : 0 ≤ X := by
      rw [hX_eq]
      exact mul_star_self_nonneg _
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h1 : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      linarith
    have h0 : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      exact div_nonneg (by linarith) hn_pos.le
    have hsq : (((n : ℝ) - 1) / (n : ℝ)) ^ 2 ≤ 1 := by nlinarith
    have hsmul : ((((n : ℝ) - 1) / (n : ℝ)) ^ 2 : ℝ) • X ≤ (1 : ℝ) • X :=
      smul_le_smul_of_nonneg_right hsq hX_nonneg
    have hnum : ((((n : ℝ) - 1) / (n : ℝ)) ^ 2 : ℂ) =
        algebraMap ℝ ℂ ((((n : ℝ) - 1) / (n : ℝ)) ^ 2) := by
      push_cast
      rfl
    rw [hnum, algebraMap_smul]
    simpa using hsmul
  · intro h hn a z hz
    obtain ⟨w, hw, hle⟩ := h hn a z hz
    exact ⟨w, hw, Or.inl hle⟩

/-- Pointwise-disjunction `CStarStrongSmaleConjecturePointwise` is equivalent to
`CStarStrongSmaleConjecture`. -/
theorem cstarStrongSmaleConjecturePointwise_iff {n : ℕ} :
    CStarStrongSmaleConjecturePointwise A n ↔ CStarStrongSmaleConjecture A n :=
  cstarStrongSmaleConjecturePointwise_iff_weak.trans cstarStrongSmaleConjecture_iff_weak.symm

/-- Proposition 2.3 (weak form): the weak strong-order conjecture `CStarStrongSmaleConjectureWeak`
implies `CStarSmaleConjectureWeak`. -/
theorem cstarStrongSmaleWeak_implies_cstarSmaleWeak {n : ℕ}
    (h : CStarStrongSmaleConjectureWeak A n) : CStarSmaleConjectureWeak A n := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  rw [cstarSmaleConjectureWeak_def]
  intro hn a z hz
  obtain ⟨w, hw, hle⟩ := (cstarStrongSmaleConjectureWeak_def A n).mp h hn a z hz
  refine ⟨w, hw, ?_⟩
  have hle' : (factoredPoly a z - factoredPoly a w) * star (factoredPoly a z - factoredPoly a w) ≤
      ((1 ^ 2 : ℝ) : ℂ) •
        (((z - w) * factoredPolyDeriv a z) * star ((z - w) * factoredPolyDeriv a z)) := by
    simpa [star_mul, mul_assoc, mul_left_comm, mul_comm] using hle
  have hsq := norm_div_le_mul_of_mul_star_le hle'
  have hsq2 : ‖factoredPoly a z - factoredPoly a w‖ ^ 2 ≤
      1 ^ 2 * (‖z - w‖ * ‖factoredPolyDeriv a z‖) ^ 2 :=
    hsq.trans (by
      have hm := norm_mul_le (z - w) (factoredPolyDeriv a z)
      have h1 : ‖(z - w) * factoredPolyDeriv a z‖ ^ 2 ≤ (‖z - w‖ * ‖factoredPolyDeriv a z‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hm 2
      linarith)
  simpa using div_le_mul_of_sq_le zero_le_one (norm_nonneg _) (norm_nonneg _) hsq2

/-- Proposition 2.3 (sharp form): the sharp strong-order conjecture
`CStarStrongSmaleConjectureSharp` implies `CStarSmaleConjectureSharp`. -/
theorem cstarStrongSmaleSharp_implies_cstarSmaleSharp {n : ℕ}
    (h : CStarStrongSmaleConjectureSharp A n) : CStarSmaleConjectureSharp A n := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  rw [cstarSmaleConjectureSharp_def]
  intro hn a z hz
  obtain ⟨w, hw, hle⟩ := (cstarStrongSmaleConjectureSharp_def A n).mp h hn a z hz
  refine ⟨w, hw, ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hc_nonneg : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := div_nonneg (by linarith) (by linarith)
  have hle' : (factoredPoly a z - factoredPoly a w) * star (factoredPoly a z - factoredPoly a w) ≤
      (((((n : ℝ) - 1) / (n : ℝ)) ^ 2 : ℝ) : ℂ) •
        (((z - w) * factoredPolyDeriv a z) * star ((z - w) * factoredPolyDeriv a z)) := by
    simpa [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_natCast, star_mul, mul_assoc, mul_left_comm, mul_comm] using hle
  have hsq := norm_div_le_mul_of_mul_star_le hle'
  have hsq2 : ‖factoredPoly a z - factoredPoly a w‖ ^ 2 ≤
      (((n : ℝ) - 1) / (n : ℝ)) ^ 2 * (‖z - w‖ * ‖factoredPolyDeriv a z‖) ^ 2 :=
    hsq.trans (mul_le_mul_of_nonneg_left (by
      have hm := norm_mul_le (z - w) (factoredPolyDeriv a z)
      exact pow_le_pow_left₀ (norm_nonneg _) hm 2)
      (sq_nonneg _))
  exact div_le_mul_of_sq_le hc_nonneg (norm_nonneg _) (norm_nonneg _) hsq2

/-- Proposition 2.3: `CStarStrongSmaleConjecture` implies `CStarSmaleConjecture`. -/
theorem cstarStrongSmale_implies_cstarSmale {n : ℕ}
    (h : CStarStrongSmaleConjecture A n) : CStarSmaleConjecture A n :=
  ((cstarStrongSmaleConjecture_def A n).mp h).elim
    (fun hw ↦
      (cstarSmaleConjecture_def A n).mpr (Or.inl (cstarStrongSmaleWeak_implies_cstarSmaleWeak hw)))
    (fun hs ↦
      (cstarSmaleConjecture_def A n).mpr
        (Or.inr (cstarStrongSmaleSharp_implies_cstarSmaleSharp hs)))

/-- Proposition 2.3 (pointwise-disjunction form): `CStarStrongSmaleConjecturePointwise` implies
`CStarSmaleConjecturePointwise`. -/
theorem cstarStrongSmalePointwise_implies_cstarSmalePointwise {n : ℕ}
    (h : CStarStrongSmaleConjecturePointwise A n) : CStarSmaleConjecturePointwise A n :=
  cstarSmaleConjecturePointwise_iff.mpr
    (cstarStrongSmale_implies_cstarSmale (cstarStrongSmaleConjecturePointwise_iff.mp h))

end PropositionTwoThree

end Papers.arxiv_2206_08154
