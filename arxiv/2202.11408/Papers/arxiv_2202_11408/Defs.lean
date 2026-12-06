module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Siemianowski, "Brezis--Kato Type
   Regularity Results for Higher Order Elliptic Operators", arXiv:2202.11408 (arXiv:2202.11408v1),
   https://arxiv.org/abs/2202.11408. Original paper copyright (c) 2022 Jakub Siemianowski,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HigherOrderElliptic.EllipticOperator
public import PaperLib.Analysis.HigherOrderElliptic.SobolevEmbeddings

/-!
# Definitions for Higher-Order Elliptic Operators and Solutions

This module defines the linear differential operators, ellipticity conditions, coefficient
regularity classes, Carathéodory nonlinearities, nonlinear growth conditions, real-exponent local
Sobolev membership, and strong, very weak, divergence-form weak, and polyharmonic weak solution
notions from Sections 1–3 of Jakub Siemianowski, *Brezis--Kato Type Regularity Results for Higher
Order Elliptic Operators* (`arXiv:2202.11408v1`).

## Main declarations

* `Papers.arxiv_2202_11408.monomialMultiIndex`,
  `Papers.arxiv_2202_11408.characteristicForm`,
  `Papers.arxiv_2202_11408.IsStronglyElliptic`,
  `Papers.arxiv_2202_11408.IsCaratheodoryOn`,
  `Papers.arxiv_2202_11408.HasStandingCoeffAssumptions`,
  `Papers.arxiv_2202_11408.HasSmoothCoeffAssumptions`,
  `Papers.arxiv_2202_11408.HasDivFormCoeffAssumptions`.
* `Papers.arxiv_2202_11408.diffOpLocalApply`,
  `Papers.arxiv_2202_11408.MemComplexWkpRealLoc`,
  `Papers.arxiv_2202_11408.IsStrongSolution`,
  `Papers.arxiv_2202_11408.HasBrezisKatoPotentialBound`,
  `Papers.arxiv_2202_11408.HasPolynomialGrowth`.
* `Papers.arxiv_2202_11408.IsVeryWeakSolution`,
  `Papers.arxiv_2202_11408.IsDivFormElliptic`,
  `Papers.arxiv_2202_11408.IsDivFormWeakSolution`,
  `Papers.arxiv_2202_11408.iteratedLaplacian`,
  `Papers.arxiv_2202_11408.weakIteratedLaplacian`,
  `Papers.arxiv_2202_11408.IsPolyharmonicWeakSolution`,
  `Papers.arxiv_2202_11408.not_exists_divForm_elliptic_two_mul_degree`.

## Source correspondence

Corresponds to `main.tex` Section 1 (`\eqref{elliticity}`,
standing coefficient assumptions `(i)`–`(ii)`, and the standing Carathéodory nonlinearity
assumption on line 287), Section 2 (`\eqref{eq:13}`, `\eqref{eq:1}`, `\eqref{poplynomial:1}`),
and Section 3 (`\eqref{coeff_reg}`, `\eqref{divergence}`, `\label{lem_weak}`, `\label{thm:2}`,
`\label{thm:3}`, Corollary 3.4).

## Formalization notes

In `main.tex` line 855, the display formula defining ellipticity
for a `2m`-order divergence-form operator writes the summation range as `|\alpha| = |\beta| = 2m`
(`\mathfrak{Re}(\sum_{|\alpha| = |\beta| = 2m} a_{\alpha\beta}(x)\xi^{\alpha+\beta}) \geq
\lambda |\xi|^{2m}`), a typographical slip for `|\alpha| = |\beta| = m` as confirmed in the proof
of Theorem 3.3 on line 891 (`\sum_{|\alpha| = |\beta| = m} a_{\alpha\beta}(x)\xi^{\alpha+\beta}`).
Indeed, summing over `|\alpha| = |\beta| = 2m` produces a homogeneous polynomial of degree `4m`,
which cannot dominate `\lambda |\xi|^{2m}` near `\xi = 0` for any `\lambda > 0`
(`not_exists_divForm_elliptic_two_mul_degree`). `IsDivFormElliptic` formalizes the intended
principal-part condition `|\alpha| = |\beta| = m`.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_11408

open HigherOrderElliptic MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal Topology

section Operators

variable {N : ℕ}

/-- Monomial `ξ^α = ∏ i : Fin N, ξ i ^ α i` for a multi-index `α : MultiIndex N` and
`ξ : EuclideanSpace ℝ (Fin N)`. -/
def monomialMultiIndex (α : MultiIndex N) (ξ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∏ i : Fin N, (ξ i) ^ (α i)

theorem monomialMultiIndex_def (α : MultiIndex N) (ξ : EuclideanSpace ℝ (Fin N)) :
    monomialMultiIndex α ξ = ∏ i : Fin N, (ξ i) ^ (α i) := by rfl

@[simp]
theorem monomialMultiIndex_zero (ξ : EuclideanSpace ℝ (Fin N)) :
    monomialMultiIndex (0 : MultiIndex N) ξ = 1 := by
  simp [monomialMultiIndex_def]

/-- Identification of `monomialMultiIndex` with `HigherOrderElliptic.monomialSymbol`. -/
theorem monomialMultiIndex_eq_monomialSymbol (α : MultiIndex N)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    monomialMultiIndex α ξ = HigherOrderElliptic.monomialSymbol α ξ := by
  rw [monomialMultiIndex_def, HigherOrderElliptic.monomialSymbol_def]

/-- Characteristic form `l(x, ξ) = ∑_{|α| = 2m} a_α(x) ξ^α` of a `2m`-order differential
operator `L = (-1)^m ∑_{|α| ≤ 2m} a_α(x) D^α`. -/
def characteristicForm (m : ℕ) (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (x ξ : EuclideanSpace ℝ (Fin N)) : ℂ :=
  ∑ α ∈ multiIndicesEq N (2 * m), a α x * (monomialMultiIndex α ξ : ℂ)

theorem characteristicForm_def (m : ℕ) (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (x ξ : EuclideanSpace ℝ (Fin N)) :
    characteristicForm m a x ξ =
      ∑ α ∈ multiIndicesEq N (2 * m), a α x * (monomialMultiIndex α ξ : ℂ) := by rfl

/-- Identification of `characteristicForm` with `HigherOrderElliptic.principalSymbol`. -/
theorem characteristicForm_eq_principalSymbol (m : ℕ)
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ) (x ξ : EuclideanSpace ℝ (Fin N)) :
    characteristicForm m a x ξ = HigherOrderElliptic.principalSymbol m a x ξ := by
  simp only [characteristicForm_def, HigherOrderElliptic.principalSymbol_def,
    monomialMultiIndex_eq_monomialSymbol]

/-- Uniform strong ellipticity condition `\mathrm{Re} l(x, ξ) ≥ λ ‖ξ‖^{2m}` for all `x ∈ Ω` and
`ξ ∈ ℝ^N`, with ellipticity constant `λ > 0`. -/
def IsStronglyElliptic (Ω : Opens (EuclideanSpace ℝ (Fin N))) (m : ℕ)
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin N),
    lam * ‖ξ‖ ^ (2 * m) ≤ (characteristicForm m a x ξ).re

theorem isStronglyElliptic_def (Ω : Opens (EuclideanSpace ℝ (Fin N))) (m : ℕ)
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ) :
    IsStronglyElliptic Ω m a ↔
      ∃ lam : ℝ, 0 < lam ∧ ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin N),
        lam * ‖ξ‖ ^ (2 * m) ≤ (characteristicForm m a x ξ).re := by rfl

/-- Equivalence between `IsStronglyElliptic` on an open set `Ω` and
`HigherOrderElliptic.IsStronglyEllipticOn` on its underlying carrier `(Ω : Set _)`. -/
theorem isStronglyElliptic_iff_isStronglyEllipticOn
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) (m : ℕ)
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ) :
    IsStronglyElliptic Ω m a ↔
      HigherOrderElliptic.IsStronglyEllipticOn (Ω : Set (EuclideanSpace ℝ (Fin N))) m a := by
  simp only [isStronglyElliptic_def, HigherOrderElliptic.isStronglyEllipticOn_def,
    characteristicForm_eq_principalSymbol]
  rfl

/-- Carathéodory condition on a nonlinearity `g : ℝ^N → ℂ → ℂ` over `Ω`: measurable in the
spatial variable `x ∈ Ω` for every `s ∈ ℂ` and continuous in the state variable `s ∈ ℂ` for
every `x ∈ Ω`. -/
def IsCaratheodoryOn (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ) : Prop :=
  (∀ s : ℂ, AEStronglyMeasurable (fun x ↦ g x s) (volume.restrict (Ω : Set _))) ∧
    (∀ x ∈ Ω, Continuous (fun s ↦ g x s))

theorem isCaratheodoryOn_def (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ) :
    IsCaratheodoryOn Ω g ↔
      (∀ s : ℂ, AEStronglyMeasurable (fun x ↦ g x s) (volume.restrict (Ω : Set _))) ∧
        (∀ x ∈ Ω, Continuous (fun s ↦ g x s)) := by rfl

@[simp]
theorem isCaratheodoryOn_iff (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ) :
    IsCaratheodoryOn Ω g ↔
      (∀ s : ℂ, AEStronglyMeasurable (fun x ↦ g x s) (volume.restrict (Ω : Set _))) ∧
        (∀ x ∈ Ω, Continuous (fun s ↦ g x s)) := by rfl

/-- Standing coefficient regularity assumptions for a non-divergence `2m`-order operator:
(i) `a_α ∈ L^∞_loc(Ω)` for all `|α| ≤ 2m`, and
(ii) top-order coefficients `a_α` for `|α| = 2m` are continuous on `Ω`. -/
def HasStandingCoeffAssumptions (Ω : Opens (EuclideanSpace ℝ (Fin N))) (m : ℕ)
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ) : Prop :=
  (∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m → MemComplexLpLoc Ω ⊤ (a α)) ∧
    (∀ α : MultiIndex N, MultiIndex.degree α = 2 * m → ContinuousOn (a α) Ω)

theorem hasStandingCoeffAssumptions_def (Ω : Opens (EuclideanSpace ℝ (Fin N))) (m : ℕ)
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ) :
    HasStandingCoeffAssumptions Ω m a ↔
      (∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m → MemComplexLpLoc Ω ⊤ (a α)) ∧
        (∀ α : MultiIndex N, MultiIndex.degree α = 2 * m → ContinuousOn (a α) Ω) := by rfl

@[simp]
theorem hasStandingCoeffAssumptions_iff (Ω : Opens (EuclideanSpace ℝ (Fin N))) (m : ℕ)
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ) :
    HasStandingCoeffAssumptions Ω m a ↔
      (∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m → MemComplexLpLoc Ω ⊤ (a α)) ∧
        (∀ α : MultiIndex N, MultiIndex.degree α = 2 * m → ContinuousOn (a α) Ω) := by rfl

/-- Enhanced coefficient smoothness `a_α ∈ C^{|α|}(Ω)` for `0 < |α| ≤ 2m` together with the
standing `L^∞_loc` and continuity assumptions, used for very weak solutions. -/
def HasSmoothCoeffAssumptions (Ω : Opens (EuclideanSpace ℝ (Fin N))) (m : ℕ)
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ) : Prop :=
  HasStandingCoeffAssumptions Ω m a ∧
    ∀ α : MultiIndex N, 0 < MultiIndex.degree α → MultiIndex.degree α ≤ 2 * m →
      ContDiffOn ℝ (MultiIndex.degree α) (a α) Ω

theorem hasSmoothCoeffAssumptions_def (Ω : Opens (EuclideanSpace ℝ (Fin N))) (m : ℕ)
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ) :
    HasSmoothCoeffAssumptions Ω m a ↔
      HasStandingCoeffAssumptions Ω m a ∧
        ∀ α : MultiIndex N, 0 < MultiIndex.degree α → MultiIndex.degree α ≤ 2 * m →
          ContDiffOn ℝ (MultiIndex.degree α) (a α) Ω := by rfl

@[simp]
theorem hasSmoothCoeffAssumptions_iff (Ω : Opens (EuclideanSpace ℝ (Fin N))) (m : ℕ)
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ) :
    HasSmoothCoeffAssumptions Ω m a ↔
      HasStandingCoeffAssumptions Ω m a ∧
        ∀ α : MultiIndex N, 0 < MultiIndex.degree α → MultiIndex.degree α ≤ 2 * m →
          ContDiffOn ℝ (MultiIndex.degree α) (a α) Ω := by rfl

/-- Coefficient smoothness `a_{αβ} ∈ C^{|α| + |β|}(Ω)` for all `|α|, |β| ≤ m` of a `2m`-order
divergence-form operator `Lu = (-1)^m ∑_{|α|, |β| ≤ m} D^β(a_{αβ}(x) D^α u)`. -/
def HasDivFormCoeffAssumptions (Ω : Opens (EuclideanSpace ℝ (Fin N))) (m : ℕ)
    (a : MultiIndex N → MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ) : Prop :=
  ∀ α β : MultiIndex N, MultiIndex.degree α ≤ m → MultiIndex.degree β ≤ m →
    ContDiffOn ℝ (MultiIndex.degree α + MultiIndex.degree β) (a α β) Ω

theorem hasDivFormCoeffAssumptions_def (Ω : Opens (EuclideanSpace ℝ (Fin N))) (m : ℕ)
    (a : MultiIndex N → MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ) :
    HasDivFormCoeffAssumptions Ω m a ↔
      ∀ α β : MultiIndex N, MultiIndex.degree α ≤ m → MultiIndex.degree β ≤ m →
        ContDiffOn ℝ (MultiIndex.degree α + MultiIndex.degree β) (a α β) Ω := by rfl

@[simp]
theorem hasDivFormCoeffAssumptions_iff (Ω : Opens (EuclideanSpace ℝ (Fin N))) (m : ℕ)
    (a : MultiIndex N → MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ) :
    HasDivFormCoeffAssumptions Ω m a ↔
      ∀ α β : MultiIndex N, MultiIndex.degree α ≤ m → MultiIndex.degree β ≤ m →
        ContDiffOn ℝ (MultiIndex.degree α + MultiIndex.degree β) (a α β) Ω := by rfl

/-- Pointwise application `(Lu)(x) = (-1)^m ∑_{|α| ≤ 2m} a_α(x) D^α u(x)` for
`u ∈ W^{2m, p}_loc(Ω; ℂ)` using the glued local weak derivatives `localWeakMultiDeriv`. -/
def diffOpLocalApply {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (m : ℕ) (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : MemComplexWkpLoc Ω p (2 * m) u)
    (x : EuclideanSpace ℝ (Fin N)) : ℂ :=
  (-1 : ℂ) ^ m * ∑ α ∈ (multiIndicesLe N (2 * m)).attach,
    a α.1 x * localWeakMultiDeriv α.1 (mem_multiIndicesLe.1 α.2) hu x

theorem diffOpLocalApply_def {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (m : ℕ) (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : MemComplexWkpLoc Ω p (2 * m) u)
    (x : EuclideanSpace ℝ (Fin N)) :
    diffOpLocalApply m a hu x =
      (-1 : ℂ) ^ m * ∑ α ∈ (multiIndicesLe N (2 * m)).attach,
        a α.1 x * localWeakMultiDeriv α.1 (mem_multiIndicesLe.1 α.2) hu x := by rfl

/-- Real-exponent local complex Sobolev membership `u ∈ W^{k, p}_loc(Ω; ℂ)` for finite real
integrability exponent `p ≥ 1`, bundling `1 ≤ p` with `MemComplexWkpLoc Ω (ENNReal.ofReal p) k u`
without external `Fact` typeclass obligations. -/
def MemComplexWkpRealLoc (Ω : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin N) → ℂ) : Prop :=
  ∃ hp : 1 ≤ p,
    @MemComplexWkpLoc N Ω (ENNReal.ofReal p) ⟨ENNReal.one_le_ofReal.2 hp⟩ k u

theorem memComplexWkpRealLoc_def (Ω : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin N) → ℂ) :
    MemComplexWkpRealLoc Ω p k u ↔
      ∃ hp : 1 ≤ p,
        @MemComplexWkpLoc N Ω (ENNReal.ofReal p) ⟨ENNReal.one_le_ofReal.2 hp⟩ k u := by rfl

/-- Projection extracting `1 ≤ p` from `MemComplexWkpRealLoc Ω p k u`. -/
theorem MemComplexWkpRealLoc.one_le {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : MemComplexWkpRealLoc Ω p k u) : 1 ≤ p := by
  exact hu.1

/-- Characterization of `MemComplexWkpRealLoc Ω p k u` when `1 ≤ p` is known. -/
theorem memComplexWkpRealLoc_iff_of_one_le {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ}
    (hp : 1 ≤ p) {k : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℂ} :
    MemComplexWkpRealLoc Ω p k u ↔
      @MemComplexWkpLoc N Ω (ENNReal.ofReal p) ⟨ENNReal.one_le_ofReal.2 hp⟩ k u := by
  exact ⟨fun ⟨_, hu⟩ ↦ hu, fun hu ↦ ⟨hp, hu⟩⟩

/-- Domain monotonicity of `MemComplexWkpRealLoc`. -/
theorem MemComplexWkpRealLoc.mono_set {Ω V : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : MemComplexWkpRealLoc Ω p k u) (hV : V ≤ Ω) :
    MemComplexWkpRealLoc V p k u := by
  rcases hu with ⟨hp, hu⟩
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
  exact ⟨hp, hu.mono_set hV⟩

/-- Order monotonicity of `MemComplexWkpRealLoc`. -/
theorem MemComplexWkpRealLoc.mono_order {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ}
    {m k : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : MemComplexWkpRealLoc Ω p k u)
    (hm : m ≤ k) : MemComplexWkpRealLoc Ω p m u := by
  rcases hu with ⟨hp, hu⟩
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp⟩
  exact ⟨hp, hu.mono_order hm⟩

/-- Strong solution `u ∈ W^{2m, p}_loc(Ω; ℂ)` (`p ≥ 1`) of `Lu = g(x, u)` a.e. in `Ω`. -/
def IsStrongSolution (Ω : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ)
    (m : ℕ) (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ) (u : EuclideanSpace ℝ (Fin N) → ℂ) : Prop :=
  ∃ (hp : 1 ≤ p)
    (hu : @MemComplexWkpLoc N Ω (ENNReal.ofReal p) ⟨ENNReal.one_le_ofReal.2 hp⟩ (2 * m) u),
    @diffOpLocalApply N Ω (ENNReal.ofReal p) ⟨ENNReal.one_le_ofReal.2 hp⟩ m a u hu
      =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ g x (u x)

theorem isStrongSolution_def (Ω : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ)
    (m : ℕ) (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ) (u : EuclideanSpace ℝ (Fin N) → ℂ) :
    IsStrongSolution Ω p m a g u ↔
      ∃ (hp : 1 ≤ p)
        (hu : @MemComplexWkpLoc N Ω (ENNReal.ofReal p) ⟨ENNReal.one_le_ofReal.2 hp⟩ (2 * m) u),
        @diffOpLocalApply N Ω (ENNReal.ofReal p) ⟨ENNReal.one_le_ofReal.2 hp⟩ m a u hu
          =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ g x (u x) := by rfl

/-- Projection extracting `1 ≤ p` from `IsStrongSolution Ω p m a g u`. -/
theorem IsStrongSolution.one_le {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ} {m : ℕ}
    {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    {g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ} {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (h : IsStrongSolution Ω p m a g u) : 1 ≤ p := by
  exact h.1

/-- Every strong solution `IsStrongSolution Ω p m a g u` belongs to
`MemComplexWkpRealLoc Ω p (2 * m) u`. -/
theorem IsStrongSolution.memComplexWkpRealLoc {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ}
    {m : ℕ} {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    {g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ} {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (h : IsStrongSolution Ω p m a g u) : MemComplexWkpRealLoc Ω p (2 * m) u := by
  rcases h with ⟨hp, hu, _⟩
  exact ⟨hp, hu⟩

/-- Characterization of `IsStrongSolution Ω p m a g u` when `1 ≤ p` is known. -/
theorem isStrongSolution_iff_of_one_le {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ}
    (hp : 1 ≤ p) {m : ℕ} {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    {g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ} {u : EuclideanSpace ℝ (Fin N) → ℂ} :
    IsStrongSolution Ω p m a g u ↔
      ∃ hu : @MemComplexWkpLoc N Ω (ENNReal.ofReal p) ⟨ENNReal.one_le_ofReal.2 hp⟩ (2 * m) u,
        @diffOpLocalApply N Ω (ENNReal.ofReal p) ⟨ENNReal.one_le_ofReal.2 hp⟩ m a u hu
          =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ g x (u x) := by
  exact ⟨fun ⟨_, hu, heq⟩ ↦ ⟨hu, heq⟩, fun ⟨hu, heq⟩ ↦ ⟨hp, hu, heq⟩⟩

/-- Brezis–Kato potential growth bound: there exists a non-negative potential
`pot ∈ L^{N/(2m)}_loc(Ω)` such that `‖g(x, u(x))‖ ≤ pot(x)(1 + ‖u(x)‖)` a.e. in `Ω`. -/
def HasBrezisKatoPotentialBound (Ω : Opens (EuclideanSpace ℝ (Fin N))) (m : ℕ)
    (g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ) (u : EuclideanSpace ℝ (Fin N) → ℂ) : Prop :=
  ∃ pot : EuclideanSpace ℝ (Fin N) → ℝ,
    (∀ x : EuclideanSpace ℝ (Fin N), 0 ≤ pot x) ∧
    MemComplexLpLoc Ω (ENNReal.ofReal ((N : ℝ) / (2 * (m : ℝ))))
      (fun x ↦ (pot x : ℂ)) ∧
    ∀ᵐ x ∂volume.restrict (Ω : Set _), ‖g x (u x)‖ ≤ pot x * (1 + ‖u x‖)

theorem hasBrezisKatoPotentialBound_def (Ω : Opens (EuclideanSpace ℝ (Fin N))) (m : ℕ)
    (g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ) (u : EuclideanSpace ℝ (Fin N) → ℂ) :
    HasBrezisKatoPotentialBound Ω m g u ↔
      ∃ pot : EuclideanSpace ℝ (Fin N) → ℝ,
        (∀ x : EuclideanSpace ℝ (Fin N), 0 ≤ pot x) ∧
        MemComplexLpLoc Ω (ENNReal.ofReal ((N : ℝ) / (2 * (m : ℝ))))
          (fun x ↦ (pot x : ℂ)) ∧
        ∀ᵐ x ∂volume.restrict (Ω : Set _), ‖g x (u x)‖ ≤ pot x * (1 + ‖u x‖) := by rfl

/-- Polynomial growth condition `‖g(x, s)‖ ≤ C (1 + ‖s‖^r)` for all `x ∈ Ω` and `s ∈ ℂ`. -/
def HasPolynomialGrowth (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ) (r : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ω, ∀ s : ℂ, ‖g x s‖ ≤ C * (1 + ‖s‖ ^ r)

theorem hasPolynomialGrowth_def (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ) (r : ℝ) :
    HasPolynomialGrowth Ω g r ↔
      ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ω, ∀ s : ℂ, ‖g x s‖ ≤ C * (1 + ‖s‖ ^ r) := by rfl

/-- Very weak solution `u ∈ L^1_loc(Ω; ℂ)` of `Lu = f` (`f ∈ L^1_loc(Ω; ℂ)`) in `Ω`: for every
`φ ∈ 𝓓(Ω, ℂ)`, `∫ x, u(x) ∑_{|α| ≤ 2m} (-1)^{m + |α|} D^α(a_α φ)(x) dx = ∫ x, f(x) φ(x) dx`. -/
def IsVeryWeakSolution (Ω : Opens (EuclideanSpace ℝ (Fin N))) (m : ℕ)
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (f u : EuclideanSpace ℝ (Fin N) → ℂ) : Prop :=
  MemComplexLpLoc Ω 1 f ∧
    MemComplexLpLoc Ω 1 u ∧
    ∀ φ : 𝓓(Ω, ℂ),
      (∫ x, u x * ∑ α ∈ multiIndicesLe N (2 * m),
        (-1 : ℂ) ^ (m + MultiIndex.degree α) *
          coordMultiDeriv α (fun y ↦ a α y * φ y) x) =
      ∫ x, f x * φ x

theorem isVeryWeakSolution_def (Ω : Opens (EuclideanSpace ℝ (Fin N))) (m : ℕ)
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (f u : EuclideanSpace ℝ (Fin N) → ℂ) :
    IsVeryWeakSolution Ω m a f u ↔
      MemComplexLpLoc Ω 1 f ∧
        MemComplexLpLoc Ω 1 u ∧
        ∀ φ : 𝓓(Ω, ℂ),
          (∫ x, u x * ∑ α ∈ multiIndicesLe N (2 * m),
            (-1 : ℂ) ^ (m + MultiIndex.degree α) *
              coordMultiDeriv α (fun y ↦ a α y * φ y) x) =
          ∫ x, f x * φ x := by rfl

/-- Uniform strong ellipticity for a `2m`-order divergence-form operator
`Lu = (-1)^m ∑_{|α|, |β| ≤ m} D^β(a_{αβ}(x) D^α u)` over principal indices `|α| = |β| = m`. -/
def IsDivFormElliptic (Ω : Opens (EuclideanSpace ℝ (Fin N))) (m : ℕ)
    (a : MultiIndex N → MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin N),
    lam * ‖ξ‖ ^ (2 * m) ≤
      (∑ α ∈ multiIndicesEq N m, ∑ β ∈ multiIndicesEq N m,
        a α β x * (monomialMultiIndex (α + β) ξ : ℂ)).re

theorem isDivFormElliptic_def (Ω : Opens (EuclideanSpace ℝ (Fin N))) (m : ℕ)
    (a : MultiIndex N → MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ) :
    IsDivFormElliptic Ω m a ↔
      ∃ lam : ℝ, 0 < lam ∧ ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin N),
        lam * ‖ξ‖ ^ (2 * m) ≤
          (∑ α ∈ multiIndicesEq N m, ∑ β ∈ multiIndicesEq N m,
            a α β x * (monomialMultiIndex (α + β) ξ : ℂ)).re := by rfl

/-- Weak solution `u ∈ W^{m, 1}_loc(Ω; ℂ)` of the divergence-form equation `Lu = f`
(`f ∈ L^1_loc(Ω; ℂ)`) in `Ω`. -/
def IsDivFormWeakSolution (Ω : Opens (EuclideanSpace ℝ (Fin N))) (m : ℕ)
    (a : MultiIndex N → MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (f u : EuclideanSpace ℝ (Fin N) → ℂ) : Prop :=
  MemComplexLpLoc Ω 1 f ∧
    ∃ hu : MemComplexWkpLoc Ω 1 m u,
      ∀ φ : 𝓓(Ω, ℂ),
        (∫ x, ∑ α ∈ (multiIndicesLe N m).attach, ∑ β ∈ multiIndicesLe N m,
          (-1 : ℂ) ^ (m + MultiIndex.degree β) * a α.1 β x *
            localWeakMultiDeriv α.1 (mem_multiIndicesLe.1 α.2) hu x *
            coordMultiDeriv β (φ : _ → ℂ) x) =
        ∫ x, f x * φ x

theorem isDivFormWeakSolution_def (Ω : Opens (EuclideanSpace ℝ (Fin N))) (m : ℕ)
    (a : MultiIndex N → MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (f u : EuclideanSpace ℝ (Fin N) → ℂ) :
    IsDivFormWeakSolution Ω m a f u ↔
      MemComplexLpLoc Ω 1 f ∧
        ∃ hu : MemComplexWkpLoc Ω 1 m u,
          ∀ φ : 𝓓(Ω, ℂ),
            (∫ x, ∑ α ∈ (multiIndicesLe N m).attach, ∑ β ∈ multiIndicesLe N m,
              (-1 : ℂ) ^ (m + MultiIndex.degree β) * a α.1 β x *
                localWeakMultiDeriv α.1 (mem_multiIndicesLe.1 α.2) hu x *
                coordMultiDeriv β (φ : _ → ℂ) x) =
            ∫ x, f x * φ x := by rfl

/-- Classical `k`-th iterate of the Euclidean Laplacian `Δ^k` on `EuclideanSpace ℝ (Fin N) → ℂ`. -/
def iteratedLaplacian : ℕ → (EuclideanSpace ℝ (Fin N) → ℂ) → (EuclideanSpace ℝ (Fin N) → ℂ)
  | 0, φ => φ
  | k + 1, φ =>
    iteratedLaplacian k fun x ↦ ∑ i : Fin N, coordMultiDeriv (Pi.single i 2) φ x

@[simp]
theorem iteratedLaplacian_zero (φ : EuclideanSpace ℝ (Fin N) → ℂ) :
    iteratedLaplacian 0 φ = φ := by rfl

@[simp]
theorem iteratedLaplacian_succ (k : ℕ) (φ : EuclideanSpace ℝ (Fin N) → ℂ) :
    iteratedLaplacian (k + 1) φ =
      iteratedLaplacian k fun x ↦ ∑ i : Fin N, coordMultiDeriv (Pi.single i 2) φ x := by rfl

/-- Weak `k`-th iterate of the Laplacian `Δ^k u = ∑_{|α| = k} (k! / α!) D^{2α} u` for
`u ∈ W^{2k, p}_loc(Ω; ℂ)`. -/
def weakIteratedLaplacian {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (k : ℕ) {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : MemComplexWkpLoc Ω p (2 * k) u)
    (x : EuclideanSpace ℝ (Fin N)) : ℂ :=
  ∑ α ∈ (multiIndicesEq N k).attach,
    ((Nat.factorial k / ∏ i : Fin N, Nat.factorial (α.1 i) : ℕ) : ℂ) *
      localWeakMultiDeriv (2 • α.1)
        (by
          have hdeg : MultiIndex.degree α.1 = k := mem_multiIndicesEq.1 α.2
          rw [MultiIndex.degree_def] at hdeg
          simp [MultiIndex.degree_def, ← Finset.mul_sum, hdeg]) hu x

theorem weakIteratedLaplacian_def {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (k : ℕ) {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hu : MemComplexWkpLoc Ω p (2 * k) u) (x : EuclideanSpace ℝ (Fin N)) :
    weakIteratedLaplacian k hu x =
      ∑ α ∈ (multiIndicesEq N k).attach,
        ((Nat.factorial k / ∏ i : Fin N, Nat.factorial (α.1 i) : ℕ) : ℂ) *
          localWeakMultiDeriv (2 • α.1)
            (by
              have hdeg : MultiIndex.degree α.1 = k := mem_multiIndicesEq.1 α.2
              rw [MultiIndex.degree_def] at hdeg
              simp [MultiIndex.degree_def, ← Finset.mul_sum, hdeg]) hu x := by rfl

/-- Weak solution `u ∈ W^{m, 2}_loc(Ω; ℂ)` of the polyharmonic equation `(-Δ)^m u = g(x, u)`
in `Ω`, split according to whether `m = 2k` is even or `m = 2k + 1` is odd. -/
def IsPolyharmonicWeakSolution (Ω : Opens (EuclideanSpace ℝ (Fin N))) (m : ℕ)
    (g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ) (u : EuclideanSpace ℝ (Fin N) → ℂ) : Prop :=
  ∃ hu : MemComplexWkpLoc Ω 2 m u,
    (∀ k : ℕ, ∀ hk : m = 2 * k, ∀ φ : 𝓓(Ω, ℂ),
      (∫ x, weakIteratedLaplacian k (hk ▸ hu) x * iteratedLaplacian k (φ : _ → ℂ) x) =
        ∫ x, g x (u x) * φ x) ∧
    (∀ k : ℕ, ∀ hk : m = 2 * k + 1, ∀ φ : 𝓓(Ω, ℂ),
      (∫ x, ∑ i : Fin N,
        (∑ α ∈ (multiIndicesEq N k).attach,
          ((Nat.factorial k / ∏ j : Fin N, Nat.factorial (α.1 j) : ℕ) : ℂ) *
            localWeakMultiDeriv (Pi.single i 1 + 2 • α.1)
              (by
                have hdeg : MultiIndex.degree α.1 = k := mem_multiIndicesEq.1 α.2
                rw [MultiIndex.degree_def] at hdeg
                have h2 : MultiIndex.degree (2 • α.1) = 2 * k := by
                  simp [MultiIndex.degree_def, ← Finset.mul_sum, hdeg]
                rw [MultiIndex.degree_add, MultiIndex.degree_single, h2, hk]
                omega) hu x) *
          coordMultiDeriv (Pi.single i 1) (iteratedLaplacian k (φ : _ → ℂ)) x) =
        ∫ x, g x (u x) * φ x)

theorem isPolyharmonicWeakSolution_def (Ω : Opens (EuclideanSpace ℝ (Fin N))) (m : ℕ)
    (g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ) (u : EuclideanSpace ℝ (Fin N) → ℂ) :
    IsPolyharmonicWeakSolution Ω m g u ↔
      ∃ hu : MemComplexWkpLoc Ω 2 m u,
        (∀ k : ℕ, ∀ hk : m = 2 * k, ∀ φ : 𝓓(Ω, ℂ),
          (∫ x, weakIteratedLaplacian k (hk ▸ hu) x * iteratedLaplacian k (φ : _ → ℂ) x) =
            ∫ x, g x (u x) * φ x) ∧
        (∀ k : ℕ, ∀ hk : m = 2 * k + 1, ∀ φ : 𝓓(Ω, ℂ),
          (∫ x, ∑ i : Fin N,
            (∑ α ∈ (multiIndicesEq N k).attach,
              ((Nat.factorial k / ∏ j : Fin N, Nat.factorial (α.1 j) : ℕ) : ℂ) *
                localWeakMultiDeriv (Pi.single i 1 + 2 • α.1)
                  (by
                    have hdeg : MultiIndex.degree α.1 = k := mem_multiIndicesEq.1 α.2
                    rw [MultiIndex.degree_def] at hdeg
                    have h2 : MultiIndex.degree (2 • α.1) = 2 * k := by
                      simp [MultiIndex.degree_def, ← Finset.mul_sum, hdeg]
                    rw [MultiIndex.degree_add, MultiIndex.degree_single, h2, hk]
                    omega) hu x) *
              coordMultiDeriv (Pi.single i 1) (iteratedLaplacian k (φ : _ → ℂ)) x) =
            ∫ x, g x (u x) * φ x) := by rfl

end Operators

section ErrataDisproof

/-- Homogeneity obstruction showing that for `N ≥ 1` and `m ≥ 1`, no complex coefficient array
`z` can satisfy a uniform `2m`-order coercivity lower bound `λ ‖ξ‖^{2m}` when the double sum is
taken over multi-indices of degree `2m` (`|α| = |β| = 2m`, total degree `4m`) rather than degree
`m` (`|α| = |β| = m`, total degree `2m`). -/
theorem not_exists_divForm_elliptic_two_mul_degree {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    (z : MultiIndex N → MultiIndex N → ℂ) :
    ¬ ∃ lam : ℝ, 0 < lam ∧ ∀ ξ : EuclideanSpace ℝ (Fin N),
      lam * ‖ξ‖ ^ (2 * m) ≤
        (∑ α ∈ multiIndicesEq N (2 * m), ∑ β ∈ multiIndicesEq N (2 * m),
          z α β * (monomialMultiIndex (α + β) ξ : ℂ)).re := by
  rintro ⟨lam, hlam, hbound⟩
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let c : ℝ :=
    (∑ α ∈ multiIndicesEq N (2 * m), ∑ β ∈ multiIndicesEq N (2 * m),
      z α β * (monomialMultiIndex (α + β) e₀ : ℂ)).re
  have hscale : ∀ t : ℝ, 0 < t → lam ≤ t ^ (2 * m) * c := by
    intro t ht
    have hξ := hbound (t • e₀)
    have hnorm : ‖t • e₀‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht.le, he₀_norm, mul_one]
    rw [hnorm] at hξ
    have hsum :
        (∑ α ∈ multiIndicesEq N (2 * m), ∑ β ∈ multiIndicesEq N (2 * m),
          z α β * (monomialMultiIndex (α + β) (t • e₀) : ℂ)) =
        ((t ^ (4 * m) : ℝ) : ℂ) *
          ∑ α ∈ multiIndicesEq N (2 * m), ∑ β ∈ multiIndicesEq N (2 * m),
            z α β * (monomialMultiIndex (α + β) e₀ : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      have hdeg : MultiIndex.degree (α + β) = 4 * m := by
        rw [MultiIndex.degree_add, mem_multiIndicesEq.1 hα, mem_multiIndicesEq.1 hβ]
        omega
      rw [monomialMultiIndex_eq_monomialSymbol, HigherOrderElliptic.monomialSymbol_smul,
        ← monomialMultiIndex_eq_monomialSymbol, hdeg]
      push_cast
      ring
    rw [hsum, Complex.re_ofReal_mul] at hξ
    have h4 : t ^ (4 * m) * c = t ^ (2 * m) * (t ^ (2 * m) * c) := by
      have : 4 * m = 2 * m + 2 * m := by omega
      rw [this, pow_add, mul_assoc]
    rw [h4] at hξ
    have ht_pow : 0 < t ^ (2 * m) := pow_pos ht (2 * m)
    exact le_of_mul_le_mul_left (by linarith) ht_pow
  by_cases hc : c ≤ 0
  · have h1 := hscale 1 zero_lt_one
    rw [one_pow, one_mul] at h1
    linarith
  · push Not at hc
    let t : ℝ := min 1 (lam / (2 * c))
    have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have ht_le_div : t ≤ lam / (2 * c) := min_le_right _ _
    have hpow_le : t ^ (2 * m) ≤ t := pow_le_of_le_one ht_pos.le ht_le_one (by omega)
    have hmul_le : t ^ (2 * m) * c ≤ lam / 2 := by
      calc t ^ (2 * m) * c
          ≤ t * c := mul_le_mul_of_nonneg_right hpow_le hc.le
        _ ≤ (lam / (2 * c)) * c := mul_le_mul_of_nonneg_right ht_le_div hc.le
        _ = lam / 2 := by field_simp [hc.ne']
    have h2 := hscale t ht_pos
    linarith

end ErrataDisproof

end Papers.arxiv_2202_11408
