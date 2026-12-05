module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayak Bhattacharjee, Vikash Kumar Dubey,
   Archan Mukhopadhyay, Sagar Chakraborty, "Periodic orbits in deterministic discrete-time
   evolutionary game dynamics: An information-theoretic perspective", arXiv:2210.00520 (v1),
   https://arxiv.org/abs/2210.00520, DOI: https://doi.org/10.1103/PhysRevE.107.064405. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Papers.arxiv_2210_00520.Defs

/-!
# Periodic-Orbit and Stability Definitions (HO, HSO, ISO)

This module defines two-strategy scalar evolutionary maps, prime periodic orbits, heterogeneity
orbits (HO), heterogeneity stable orbits (HSO), information stable orbits (ISO) for replicator,
incentive, and escort-incentive maps, and the compact ISO residual functional from
`arXiv:2210.00520v1`. Discrete-time local asymptotic stability is imported from the canonical
carrier `Dynamics.IsDiscreteLocallyAsymptoticallyStable`.

## Main declarations

- `Papers.arxiv_2210_00520.heterogeneity`: heterogeneity factor `2 x_0 x_1`.
- `Papers.arxiv_2210_00520.scalarReplicatorMap`,
  `Papers.arxiv_2210_00520.scalarIncentiveMap`,
  `Papers.arxiv_2210_00520.scalarEscortIncentiveMap`: scalar two-strategy maps.
- `Papers.arxiv_2210_00520.IsPrimePeriodicOrbit`: prime periodic orbits.
- `Papers.arxiv_2210_00520.IsHO`, `Papers.arxiv_2210_00520.IsHSO`: Definitions 1a–1b.
- `Papers.arxiv_2210_00520.IsReplicatorISO`,
  `Papers.arxiv_2210_00520.IsPeriodicReplicatorISO`,
  `Papers.arxiv_2210_00520.IsIncentiveISO`,
  `Papers.arxiv_2210_00520.IsEscortIncentiveISO`,
  `Papers.arxiv_2210_00520.isoResidual`: Definitions 2a–2c and Eq. .

## Source correspondence

Source file: `pre_resub2.tex` (`arXiv:2210.00520v1`):
- Sec. III, Def. 1a,
  Def. 1b, Def. 2a,
  Def. 2b, Def. 2c, Eq. .

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open ProbabilityTheory

namespace Papers.arxiv_2210_00520

section ScalarAndStability

/-- Heterogeneity factor `H_x = 2 x_0 x_1 = 2 x (1 - x)` for a two-strategy state `x`. -/
def heterogeneity (x : Fin 2 → ℝ) : ℝ :=
  2 * x 0 * x 1

/-- Unfolding formula for `heterogeneity`. -/
lemma heterogeneity_def (x : Fin 2 → ℝ) : heterogeneity x = 2 * x 0 * x 1 := by
  rfl

/-- Evaluation of `heterogeneity` on `binaryPrior x`. -/
@[simp]
lemma heterogeneity_binaryPrior (x : ℝ) : heterogeneity (binaryPrior x) = 2 * x * (1 - x) := by
  simp [heterogeneity]

/-- Scalar two-strategy replicator map `x ↦ (replicatorMap f (binaryPrior x)) 0`. -/
def scalarReplicatorMap (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : ℝ) : ℝ :=
  replicatorMap f (binaryPrior x) 0

/-- Unfolding formula for `scalarReplicatorMap`. -/
lemma scalarReplicatorMap_def (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : ℝ) :
    scalarReplicatorMap f x = replicatorMap f (binaryPrior x) 0 := by
  rfl

/-- Explicit two-strategy algebraic form `x + x (1 - x) (f_0(x) - f_1(x))` of
`scalarReplicatorMap`. -/
lemma scalarReplicatorMap_eq (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : ℝ) :
    scalarReplicatorMap f x =
      x + x * (1 - x) * (f (binaryPrior x) 0 - f (binaryPrior x) 1) := by
  simp only [scalarReplicatorMap, replicatorMap_apply, binaryPrior_zero, Fin.sum_univ_two,
    binaryPrior_one]
  ring

/-- Scalar two-strategy incentive map `x ↦ (incentiveMap φ (binaryPrior x)) 0`. -/
def scalarIncentiveMap (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : ℝ) : ℝ :=
  incentiveMap φ (binaryPrior x) 0

/-- Unfolding formula for `scalarIncentiveMap`. -/
lemma scalarIncentiveMap_def (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : ℝ) :
    scalarIncentiveMap φ x = incentiveMap φ (binaryPrior x) 0 := by
  rfl

/-- Explicit two-strategy form of `scalarIncentiveMap`. -/
lemma scalarIncentiveMap_eq (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : ℝ) :
    scalarIncentiveMap φ x =
      x + ((1 - x) * φ (binaryPrior x) 0 - x * φ (binaryPrior x) 1) := by
  simp only [scalarIncentiveMap, incentiveMap_apply, binaryPrior_zero, Fin.sum_univ_two]
  ring

/-- Scalar two-strategy escort-incentive map
`x ↦ (escortIncentiveMap φ σ (binaryPrior x)) 0`. -/
noncomputable def scalarEscortIncentiveMap (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (σ : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  escortIncentiveMap φ σ (binaryPrior x) 0

/-- Unfolding formula for `scalarEscortIncentiveMap`. -/
lemma scalarEscortIncentiveMap_def (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (σ : ℝ → ℝ) (x : ℝ) :
    scalarEscortIncentiveMap φ σ x = escortIncentiveMap φ σ (binaryPrior x) 0 := by
  rfl

/-- A prime `m`-periodic orbit of a discrete map `T` starting at `xHat`: `minimalPeriod T xHat = m`
(with `m ≥ 1`), so the `m` iterates `xHat, T xHat, ..., T^[m-1] xHat` are pairwise distinct and
`T^[m] xHat = xHat`. -/
def IsPrimePeriodicOrbit {α : Type*} (T : α → α) (m : ℕ) (xHat : α) : Prop :=
  0 < m ∧ Function.minimalPeriod T xHat = m

/-- Unfolding formula for `IsPrimePeriodicOrbit`. -/
lemma isPrimePeriodicOrbit_def {α : Type*} (T : α → α) (m : ℕ) (xHat : α) :
    IsPrimePeriodicOrbit T m xHat = (0 < m ∧ Function.minimalPeriod T xHat = m) := by
  rfl

end ScalarAndStability

section PeriodicOrbitCriteria

/-- Heterogeneity Orbit (HO) of order `m` for the two-strategy replicator map (Definition 1a):
a sequence `seq : Fin m → (Fin 2 → ℝ)` of `m` distinct states such that for all `j` and all
simplex states `x`, the heterogeneity-weighted payoff of `seq j` equals that of `x`. -/
def IsHO (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) {m : ℕ} (seq : Fin m → (Fin 2 → ℝ)) : Prop :=
  Function.Injective seq ∧
    (∀ k : Fin m, IsProbDist (seq k)) ∧
    ∀ j : Fin m, ∀ x : Fin 2 → ℝ, IsProbDist x →
      ∑ k : Fin m, heterogeneity (seq k) * (∑ i : Fin 2, seq j i * f (seq k) i) =
        ∑ k : Fin m, heterogeneity (seq k) * (∑ i : Fin 2, x i * f (seq k) i)

/-- Unfolding formula for `IsHO`. -/
lemma isHO_def (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) {m : ℕ} (seq : Fin m → (Fin 2 → ℝ)) :
    IsHO f seq =
      (Function.Injective seq ∧
        (∀ k : Fin m, IsProbDist (seq k)) ∧
        ∀ j : Fin m, ∀ x : Fin 2 → ℝ, IsProbDist x →
          ∑ k : Fin m, heterogeneity (seq k) * (∑ i : Fin 2, seq j i * f (seq k) i) =
            ∑ k : Fin m, heterogeneity (seq k) * (∑ i : Fin 2, x i * f (seq k) i)) := by
  rfl

/-- Heterogeneity Stable Orbit (HSO) of order `m` for the two-strategy replicator map starting at
`xHat` (Definition 1b): a sequence of `m` distinct simplex states satisfying the HSO inequality. -/
def IsHSO (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (m : ℕ) (xHat : Fin 2 → ℝ) : Prop :=
  0 < m ∧
    (∀ k : Fin m, IsProbDist ((replicatorMap f)^[k.1] xHat)) ∧
    (∀ j k : Fin m, (replicatorMap f)^[j.1] xHat = (replicatorMap f)^[k.1] xHat → j = k) ∧
    ∃ δ > 0, ∀ x : Fin 2 → ℝ, IsInteriorProbDist x → x ≠ xHat → dist x xHat < δ →
      ∑ k ∈ Finset.range m,
        heterogeneity ((replicatorMap f)^[k] x) *
          (∑ i : Fin 2, xHat i * f ((replicatorMap f)^[k] x) i) >
      ∑ k ∈ Finset.range m,
        heterogeneity ((replicatorMap f)^[k] x) *
          (∑ i : Fin 2, x i * f ((replicatorMap f)^[k] x) i)

/-- Unfolding formula for `IsHSO`. -/
lemma isHSO_def (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (m : ℕ) (xHat : Fin 2 → ℝ) :
    IsHSO f m xHat =
      (0 < m ∧
        (∀ k : Fin m, IsProbDist ((replicatorMap f)^[k.1] xHat)) ∧
        (∀ j k : Fin m, (replicatorMap f)^[j.1] xHat = (replicatorMap f)^[k.1] xHat → j = k) ∧
        ∃ δ > 0, ∀ x : Fin 2 → ℝ, IsInteriorProbDist x → x ≠ xHat → dist x xHat < δ →
          ∑ k ∈ Finset.range m,
            heterogeneity ((replicatorMap f)^[k] x) *
              (∑ i : Fin 2, xHat i * f ((replicatorMap f)^[k] x) i) >
          ∑ k ∈ Finset.range m,
            heterogeneity ((replicatorMap f)^[k] x) *
              (∑ i : Fin 2, x i * f ((replicatorMap f)^[k] x) i)) := by
  rfl

variable {ι : Type*}

/-- Information Stable Orbit (ISO) of order `m` for the replicator map anchored at `xHat`
(Definition 2a, valid for any finite strategy set `ι`). -/
def IsReplicatorISO [Fintype ι] (f : (ι → ℝ) → (ι → ℝ)) (m : ℕ) (xHat : ι → ℝ) : Prop :=
  0 < m ∧
    (∀ k : Fin m, IsProbDist ((replicatorMap f)^[k.1] xHat)) ∧
    (∀ j k : Fin m, (replicatorMap f)^[j.1] xHat = (replicatorMap f)^[k.1] xHat → j = k) ∧
    ∃ δ > 0, ∀ x : ι → ℝ, IsInteriorProbDist x → x ≠ xHat → dist x xHat < δ →
      ∑ k ∈ Finset.range m, ∑ i : ι, xHat i * f ((replicatorMap f)^[k] x) i >
        ∑ k ∈ Finset.range m, ∑ i : ι, (replicatorMap f)^[k] x i * f ((replicatorMap f)^[k] x) i

/-- Unfolding formula for `IsReplicatorISO`. -/
lemma isReplicatorISO_def [Fintype ι] (f : (ι → ℝ) → (ι → ℝ)) (m : ℕ) (xHat : ι → ℝ) :
    IsReplicatorISO f m xHat =
      (0 < m ∧
        (∀ k : Fin m, IsProbDist ((replicatorMap f)^[k.1] xHat)) ∧
        (∀ j k : Fin m, (replicatorMap f)^[j.1] xHat = (replicatorMap f)^[k.1] xHat → j = k) ∧
        ∃ δ > 0, ∀ x : ι → ℝ, IsInteriorProbDist x → x ≠ xHat → dist x xHat < δ →
          ∑ k ∈ Finset.range m, ∑ i : ι, xHat i * f ((replicatorMap f)^[k] x) i >
            ∑ k ∈ Finset.range m,
              ∑ i : ι, (replicatorMap f)^[k] x i * f ((replicatorMap f)^[k] x) i) := by
  rfl

/-- Periodic-orbit ISO condition for the replicator map: every state `(replicatorMap f)^[k] xHat`
of the `m`-periodic orbit satisfies `IsReplicatorISO`. -/
def IsPeriodicReplicatorISO [Fintype ι] (f : (ι → ℝ) → (ι → ℝ)) (m : ℕ) (xHat : ι → ℝ) : Prop :=
  IsPrimePeriodicOrbit (replicatorMap f) m xHat ∧
    ∀ k ∈ Finset.range m, IsReplicatorISO f m ((replicatorMap f)^[k] xHat)

/-- Unfolding formula for `IsPeriodicReplicatorISO`. -/
lemma isPeriodicReplicatorISO_def [Fintype ι] (f : (ι → ℝ) → (ι → ℝ)) (m : ℕ) (xHat : ι → ℝ) :
    IsPeriodicReplicatorISO f m xHat =
      (IsPrimePeriodicOrbit (replicatorMap f) m xHat ∧
        ∀ k ∈ Finset.range m, IsReplicatorISO f m ((replicatorMap f)^[k] xHat)) := by
  rfl

/-- Information Stable Orbit (ISO) of order `m` for the incentive map anchored at `xHat`
(Definition 2b). -/
def IsIncentiveISO [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (m : ℕ) (xHat : ι → ℝ) : Prop :=
  0 < m ∧
    (∀ k : Fin m, IsProbDist ((incentiveMap φ)^[k.1] xHat)) ∧
    (∀ j k : Fin m, (incentiveMap φ)^[j.1] xHat = (incentiveMap φ)^[k.1] xHat → j = k) ∧
    ∃ δ > 0, ∀ x : ι → ℝ, IsInteriorProbDist x → x ≠ xHat → dist x xHat < δ →
      ∑ k ∈ Finset.range m,
          ∑ i : ι, xHat i * (φ ((incentiveMap φ)^[k] x) i / (incentiveMap φ)^[k] x i) >
        ∑ k ∈ Finset.range m, ∑ i : ι, φ ((incentiveMap φ)^[k] x) i

/-- Unfolding formula for `IsIncentiveISO`. -/
lemma isIncentiveISO_def [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (m : ℕ) (xHat : ι → ℝ) :
    IsIncentiveISO φ m xHat =
      (0 < m ∧
        (∀ k : Fin m, IsProbDist ((incentiveMap φ)^[k.1] xHat)) ∧
        (∀ j k : Fin m, (incentiveMap φ)^[j.1] xHat = (incentiveMap φ)^[k.1] xHat → j = k) ∧
        ∃ δ > 0, ∀ x : ι → ℝ, IsInteriorProbDist x → x ≠ xHat → dist x xHat < δ →
          ∑ k ∈ Finset.range m,
              ∑ i : ι, xHat i * (φ ((incentiveMap φ)^[k] x) i / (incentiveMap φ)^[k] x i) >
            ∑ k ∈ Finset.range m, ∑ i : ι, φ ((incentiveMap φ)^[k] x) i) := by
  rfl

/-- Information Stable Orbit (ISO) of order `m` for the escort-incentive map anchored at `xHat`
(Definition 2c). -/
def IsEscortIncentiveISO [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (σ : ℝ → ℝ) (m : ℕ)
    (xHat : ι → ℝ) : Prop :=
  0 < m ∧
    (∀ k : Fin m, IsProbDist ((escortIncentiveMap φ σ)^[k.1] xHat)) ∧
    (∀ j k : Fin m,
      (escortIncentiveMap φ σ)^[j.1] xHat = (escortIncentiveMap φ σ)^[k.1] xHat → j = k) ∧
    ∃ δ > 0, ∀ x : ι → ℝ, IsInteriorProbDist x → x ≠ xHat → dist x xHat < δ →
      ∑ k ∈ Finset.range m,
          ∑ i : ι,
            xHat i * (φ ((escortIncentiveMap φ σ)^[k] x) i /
              σ ((escortIncentiveMap φ σ)^[k] x i)) >
        ∑ k ∈ Finset.range m,
          ∑ i : ι,
            (escortIncentiveMap φ σ)^[k] x i *
              (φ ((escortIncentiveMap φ σ)^[k] x) i / σ ((escortIncentiveMap φ σ)^[k] x i))

/-- Unfolding formula for `IsEscortIncentiveISO`. -/
lemma isEscortIncentiveISO_def [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (σ : ℝ → ℝ) (m : ℕ)
    (xHat : ι → ℝ) :
    IsEscortIncentiveISO φ σ m xHat =
      (0 < m ∧
        (∀ k : Fin m, IsProbDist ((escortIncentiveMap φ σ)^[k.1] xHat)) ∧
        (∀ j k : Fin m,
          (escortIncentiveMap φ σ)^[j.1] xHat = (escortIncentiveMap φ σ)^[k.1] xHat → j = k) ∧
        ∃ δ > 0, ∀ x : ι → ℝ, IsInteriorProbDist x → x ≠ xHat → dist x xHat < δ →
          ∑ k ∈ Finset.range m,
              ∑ i : ι,
                xHat i * (φ ((escortIncentiveMap φ σ)^[k] x) i /
                  σ ((escortIncentiveMap φ σ)^[k] x i)) >
            ∑ k ∈ Finset.range m,
              ∑ i : ι,
                (escortIncentiveMap φ σ)^[k] x i *
                  (φ ((escortIncentiveMap φ σ)^[k] x) i /
                    σ ((escortIncentiveMap φ σ)^[k] x i))) := by
  rfl

/-- Compact ISO residual functional
`δ^m_{φ,σ}(x̂, x) = ∑_{j=0}^{m-1} ∑_i (x̂_i - x^{(j)}_i) (φ_i(x^{(j)}) / σ(x^{(j)}_i))`
used in the numerical verification section. -/
noncomputable def isoResidual [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (σ : ℝ → ℝ) (m : ℕ)
    (xHat x : ι → ℝ) : ℝ :=
  ∑ k ∈ Finset.range m,
    ∑ i : ι,
      (xHat i - (escortIncentiveMap φ σ)^[k] x i) *
        (φ ((escortIncentiveMap φ σ)^[k] x) i / σ ((escortIncentiveMap φ σ)^[k] x i))

/-- Unfolding formula for `isoResidual`. -/
lemma isoResidual_def [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (σ : ℝ → ℝ) (m : ℕ)
    (xHat x : ι → ℝ) :
    isoResidual φ σ m xHat x =
      ∑ k ∈ Finset.range m,
        ∑ i : ι,
          (xHat i - (escortIncentiveMap φ σ)^[k] x i) *
            (φ ((escortIncentiveMap φ σ)^[k] x) i / σ ((escortIncentiveMap φ σ)^[k] x i)) := by
  rfl

end PeriodicOrbitCriteria

end Papers.arxiv_2210_00520

end
