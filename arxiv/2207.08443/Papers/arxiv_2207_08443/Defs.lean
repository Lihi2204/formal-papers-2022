module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Arnold, C. Coine, "Growth rate of
   eventually positive Kreiss bounded $C_0$-semigroups on $L^p$ and $\mathcal{C}(K)$",
   arXiv:2207.08443, https://arxiv.org/abs/2207.08443, DOI:
   https://doi.org/10.1007/s00028-022-00860-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.Complexification
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
public import TauCeti.Analysis.Semigroups.Similarity
public import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars

import TauCeti.Analysis.Semigroups.Generator.Similarity
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Kreiss, Cesàro, and Eventual Positivity Definitions for Semigroups and Operators

This module formalizes the core boundedness and eventual positivity notions from `arXiv:2207.08443`
(L. Arnold and C. Coine, *Growth rate of eventually positive Kreiss bounded $C_0$-semigroups on
$L^p$ and $\mathcal{C}(K)$*, J. Evol. Equ. 2022), proved under standard Lean axioms:

1. **Continuous-time Kreiss and Cesàro notions** (`Definition 2.1`, , and
   `Remark 3.6`, ):
   - `IsKreissBounded`, `IsAbelBounded`, `IsUniformlyKreissBounded`, `IsCesaroBounded`,
     `IsStronglyCesaroBounded`, and `IsAlphaKreissBounded` for complex-linear $C_0$-semigroups.
   - Generator sign convention: in `main.tex`, the semigroup is written $T_t = \mathrm{e}^{-tA}$
     with generator $-A$, so $\mathbb{C}_- \subseteq \rho(A)$ and
     $\|R(-\lambda, A)\| \le C / \mathrm{Re}(\lambda)$ for $\mathrm{Re}(\lambda) > 0$ correspond
     under $B = -A$ (`S.complexGenerator hS`) via `LinearPMap.resolvent_neg` to
     $\mathbb{C}_+ \subseteq \rho(B)$ and $\|R(\lambda, B)\| \le C / \mathrm{Re}(\lambda)$. Both
     formulations are provided and proved equivalent (`isKreissBounded_iff_neg_generator`,
     `isAbelBounded_iff_neg_generator`).
2. **Eventual positivity on complexified, real, $L^p$, and $\mathcal{C}(K)$ Banach lattices**:
   - `IsPositiveSemigroup`, `IsIndividuallyEventuallyPositive`, `IsUniformlyEventuallyPositive` on
     `TauCeti.Complexification E` (with respect to `BanachLattice.nonnegCone E`).
   - `IsRealIndividuallyEventuallyPositive`, `IsRealUniformlyEventuallyPositive` on real ordered
     normed spaces (`Remark 4.5`, ).
   - Concrete a.e. / pointwise eventual positivity predicates on `MeasureTheory.Lp ℂ p μ` and
     `C(K, ℂ)`, together with equivalence transport along `MeasureTheory.Lp.complexificationEquiv`
     and `ContinuousMap.complexificationEquiv`.
3. **Discrete single-operator analogues** (Sections 3 and 4):
   - `IsDiscreteKreissBounded`, `IsDiscreteCesaroBounded`, and individual/uniform eventual
     positivity for complexified, real, and $L^p$ bounded operators.
4. **Continuous linear equivalence (`≃L[ℂ]`) invariance**:
   - `isComplexLinear_similar` and similarity invariance of `IsKreissBounded`, `IsAbelBounded`,
     `IsUniformlyKreissBounded`, `IsCesaroBounded`, `IsStronglyCesaroBounded`,
     `IsAlphaKreissBounded`, `IsDiscreteKreissBounded`, and `IsDiscreteCesaroBounded`.

## Main declarations

- `Papers.arxiv_2207_08443.IsKreissBounded`, `IsAbelBounded`, `IsUniformlyKreissBounded`,
  `IsCesaroBounded`, `IsStronglyCesaroBounded`, `IsAlphaKreissBounded`
- `Papers.arxiv_2207_08443.IsPositiveSemigroup`, `IsIndividuallyEventuallyPositive`,
  `IsUniformlyEventuallyPositive`, `IsLpUniformlyEventuallyPositive`,
  `IsContinuousMapUniformlyEventuallyPositive`
- `Papers.arxiv_2207_08443.IsDiscreteKreissBounded`, `IsDiscreteCesaroBounded`,
  `IsDiscreteIndividuallyEventuallyPositive`, `IsDiscreteUniformlyEventuallyPositive`,
  `IsLpDiscreteUniformlyEventuallyPositive`

## Source correspondence

In `main.tex` (`arXiv:2207.08443`):
- Introduction (`main.tex:127-148`): positive, individually eventually positive, and uniformly
  eventually positive semigroups on Banach lattice complexifications.
-  (`main.tex:199-224`): `IsKreissBounded`, `IsAbelBounded`,
  `IsUniformlyKreissBounded`, `IsCesaroBounded`, `IsStronglyCesaroBounded`.
-  (`main.tex:527-531`): `IsAlphaKreissBounded`.
- Discrete boundedness & positivity (`main.tex:543-553`, `main.tex:688-702`):
  `IsDiscreteCesaroBounded`, `IsDiscreteKreissBounded`,
  `IsDiscreteIndividuallyEventuallyPositive`, `IsDiscreteUniformlyEventuallyPositive`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_08443

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal
open TauCeti.Semigroups

/-! ### 1. Continuous-Time Kreiss and Cesàro Boundedness Notions -/

section SemigroupBoundedness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A complex-linear $C_0$-semigroup `S` on a complex normed space `X` (with generator $B$,
written $-A$ in the convention $T_t = \mathrm{e}^{-tA}$) is **Kreiss bounded** if every
$\lambda \in \mathbb{C}$ with $\mathrm{Re}(\lambda) > 0$ belongs to the resolvent set of $B$ and
satisfies $\|R(\lambda, B)\| \le C / \mathrm{Re}(\lambda)$ for a constant $C > 0$. -/
def IsKreissBounded (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    (∀ lam : ℂ, 0 < lam.re → lam ∈ LinearPMap.resolventSet (S.complexGenerator hS)) ∧
    ∀ lam : ℂ, 0 < lam.re →
      ‖LinearPMap.resolvent (S.complexGenerator hS) lam‖ ≤ C / lam.re

theorem isKreissBounded_def (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    IsKreissBounded S hS =
      ∃ C : ℝ, 0 < C ∧
        (∀ lam : ℂ, 0 < lam.re → lam ∈ LinearPMap.resolventSet (S.complexGenerator hS)) ∧
        ∀ lam : ℂ, 0 < lam.re →
          ‖LinearPMap.resolvent (S.complexGenerator hS) lam‖ ≤ C / lam.re := by
  rfl

@[simp, grind =]
theorem isKreissBounded_iff {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear} :
    IsKreissBounded S hS ↔
      ∃ C : ℝ, 0 < C ∧
        (∀ lam : ℂ, 0 < lam.re → lam ∈ LinearPMap.resolventSet (S.complexGenerator hS)) ∧
        ∀ lam : ℂ, 0 < lam.re →
          ‖LinearPMap.resolvent (S.complexGenerator hS) lam‖ ≤ C / lam.re := by
  rfl

/-- Equivalence between `IsKreissBounded` and the negated-generator formulation
$\mathbb{C}_- \subseteq \rho(A)$, $\|R(-\lambda, A)\| \le C / \mathrm{Re}(\lambda)$ with
$A = -S.\mathrm{complexGenerator}$. -/
theorem isKreissBounded_iff_neg_generator (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) :
    IsKreissBounded S hS ↔
      ∃ C : ℝ, 0 < C ∧
        (∀ z : ℂ, z.re < 0 → z ∈ LinearPMap.resolventSet (-S.complexGenerator hS)) ∧
        ∀ lam : ℂ, 0 < lam.re →
          ‖LinearPMap.resolvent (-S.complexGenerator hS) (-lam)‖ ≤ C / lam.re := by
  rw [isKreissBounded_iff]
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ ?_
  have hres : (∀ lam : ℂ, 0 < lam.re → lam ∈ LinearPMap.resolventSet (S.complexGenerator hS)) ↔
      (∀ z : ℂ, z.re < 0 → z ∈ LinearPMap.resolventSet (-S.complexGenerator hS)) := by
    constructor
    · intro h z hz
      have hpos : 0 < (-z).re := by simpa using hz
      have hm := h (-z) hpos
      rwa [← LinearPMap.mem_resolventSet_neg_iff, neg_neg] at hm
    · intro h lam hlam
      have hneg : (-lam).re < 0 := by simpa using hlam
      exact LinearPMap.mem_resolventSet_neg_iff.mp (h (-lam) hneg)
  refine ⟨fun ⟨hm, hb⟩ ↦ ⟨hres.mp hm, fun lam hlam ↦ ?_⟩,
    fun ⟨hm, hb⟩ ↦ ⟨hres.mpr hm, fun lam hlam ↦ ?_⟩⟩
  · rw [LinearPMap.resolvent_neg (hm lam hlam), norm_neg]
    exact hb lam hlam
  · have hm' := hres.mpr hm lam hlam
    have hb' := hb lam hlam
    rwa [LinearPMap.resolvent_neg hm', norm_neg] at hb'

/-- A complex-linear $C_0$-semigroup `S` is **Abel bounded** if every real $\mu > 0$ belongs to
the resolvent set of its complex generator $B$ and satisfies $\|R(\mu, B)\| \le C / \mu$. -/
def IsAbelBounded (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    (∀ μ : ℝ, 0 < μ → (μ : ℂ) ∈ LinearPMap.resolventSet (S.complexGenerator hS)) ∧
    ∀ μ : ℝ, 0 < μ →
      ‖LinearPMap.resolvent (S.complexGenerator hS) (μ : ℂ)‖ ≤ C / μ

theorem isAbelBounded_def (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    IsAbelBounded S hS =
      ∃ C : ℝ, 0 < C ∧
        (∀ μ : ℝ, 0 < μ → (μ : ℂ) ∈ LinearPMap.resolventSet (S.complexGenerator hS)) ∧
        ∀ μ : ℝ, 0 < μ →
          ‖LinearPMap.resolvent (S.complexGenerator hS) (μ : ℂ)‖ ≤ C / μ := by
  rfl

@[simp, grind =]
theorem isAbelBounded_iff {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear} :
    IsAbelBounded S hS ↔
      ∃ C : ℝ, 0 < C ∧
        (∀ μ : ℝ, 0 < μ → (μ : ℂ) ∈ LinearPMap.resolventSet (S.complexGenerator hS)) ∧
        ∀ μ : ℝ, 0 < μ →
          ‖LinearPMap.resolvent (S.complexGenerator hS) (μ : ℂ)‖ ≤ C / μ := by
  rfl

/-- Equivalence between `IsAbelBounded` and the negated-generator formulation
$\mathbb{R}_- \subseteq \rho(A)$, $\|R(-\mu, A)\| \le C / \mu$ with
$A = -S.\mathrm{complexGenerator}$. -/
theorem isAbelBounded_iff_neg_generator (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) :
    IsAbelBounded S hS ↔
      ∃ C : ℝ, 0 < C ∧
        (∀ r : ℝ, r < 0 → (r : ℂ) ∈ LinearPMap.resolventSet (-S.complexGenerator hS)) ∧
        ∀ μ : ℝ, 0 < μ →
          ‖LinearPMap.resolvent (-S.complexGenerator hS) (-(μ : ℂ))‖ ≤ C / μ := by
  rw [isAbelBounded_iff]
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ ?_
  have hres : (∀ μ : ℝ, 0 < μ → (μ : ℂ) ∈ LinearPMap.resolventSet (S.complexGenerator hS)) ↔
      (∀ r : ℝ, r < 0 → (r : ℂ) ∈ LinearPMap.resolventSet (-S.complexGenerator hS)) := by
    constructor
    · intro h r hr
      have hm := h (-r) (neg_pos.mpr hr)
      rw [Complex.ofReal_neg, ← LinearPMap.mem_resolventSet_neg_iff, neg_neg] at hm
      exact hm
    · intro h μ hμ
      have hm := h (-μ) (neg_lt_zero.mpr hμ)
      rw [Complex.ofReal_neg] at hm
      exact LinearPMap.mem_resolventSet_neg_iff.mp hm
  refine ⟨fun ⟨hm, hb⟩ ↦ ⟨hres.mp hm, fun μ hμ ↦ ?_⟩,
    fun ⟨hm, hb⟩ ↦ ⟨hres.mpr hm, fun μ hμ ↦ ?_⟩⟩
  · rw [LinearPMap.resolvent_neg (hm μ hμ), norm_neg]
    exact hb μ hμ
  · have hm' := hres.mpr hm μ hμ
    have hb' := hb μ hμ
    rwa [LinearPMap.resolvent_neg hm', norm_neg] at hb'

/-- Every Kreiss bounded $C_0$-semigroup is Abel bounded. -/
theorem IsKreissBounded.isAbelBounded {S : StronglyContinuousSemigroup X}
    {hS : S.IsComplexLinear} (h : IsKreissBounded S hS) : IsAbelBounded S hS := by
  rcases h with ⟨C, hC, hmem, hbound⟩
  refine ⟨C, hC, fun μ hμ ↦ hmem (μ : ℂ) (by simpa using hμ), fun μ hμ ↦ ?_⟩
  simpa using hbound (μ : ℂ) (by simpa using hμ)

/-- A $C_0$-semigroup `S` on a complex normed space `X` is **uniformly Kreiss bounded** if there
exists $C > 0$ such that for all $\alpha > 0$, $\beta \in \mathbb{R}$, $t > 0$, and $x \in X$,
$\left\|\int_0^t \mathrm{e}^{\mathrm{i}\beta s}\mathrm{e}^{-\alpha s} T_s x\,\mathrm{d}s\right\|
\le C \|x\| / \alpha$. -/
def IsUniformlyKreissBounded (S : StronglyContinuousSemigroup X) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ), 0 < α → ∀ (β : ℝ) (t : ℝ), 0 < t → ∀ x : X,
    ‖∫ s in (0 : ℝ)..t,
      Complex.exp (Complex.I * (β : ℂ) * (s : ℂ)) •
        Real.exp (-α * s) • S.realOperator s x‖ ≤ C * ‖x‖ / α

theorem isUniformlyKreissBounded_def (S : StronglyContinuousSemigroup X) :
    IsUniformlyKreissBounded S =
      ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ), 0 < α → ∀ (β : ℝ) (t : ℝ), 0 < t → ∀ x : X,
        ‖∫ s in (0 : ℝ)..t,
          Complex.exp (Complex.I * (β : ℂ) * (s : ℂ)) •
            Real.exp (-α * s) • S.realOperator s x‖ ≤ C * ‖x‖ / α := by
  rfl

@[simp, grind =]
theorem isUniformlyKreissBounded_iff {S : StronglyContinuousSemigroup X} :
    IsUniformlyKreissBounded S ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ), 0 < α → ∀ (β : ℝ) (t : ℝ), 0 < t → ∀ x : X,
        ‖∫ s in (0 : ℝ)..t,
          Complex.exp (Complex.I * (β : ℂ) * (s : ℂ)) •
            Real.exp (-α * s) • S.realOperator s x‖ ≤ C * ‖x‖ / α := by
  rfl

/-- A $C_0$-semigroup `S` on a real or complex normed space `Y` is **Cesàro bounded** if there
exists $C > 0$ such that $\frac{1}{t}\left\|\int_0^t T_s x\,\mathrm{d}s\right\| \le C \|x\|$ for
all $t > 0$ and $x \in Y$. -/
def IsCesaroBounded {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : StronglyContinuousSemigroup Y) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ), 0 < t → ∀ x : Y,
    t⁻¹ * ‖∫ s in (0 : ℝ)..t, S.realOperator s x‖ ≤ C * ‖x‖

theorem isCesaroBounded_def {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : StronglyContinuousSemigroup Y) :
    IsCesaroBounded S =
      ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ), 0 < t → ∀ x : Y,
        t⁻¹ * ‖∫ s in (0 : ℝ)..t, S.realOperator s x‖ ≤ C * ‖x‖ := by
  rfl

@[simp, grind =]
theorem isCesaroBounded_iff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : StronglyContinuousSemigroup Y} :
    IsCesaroBounded S ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ), 0 < t → ∀ x : Y,
        t⁻¹ * ‖∫ s in (0 : ℝ)..t, S.realOperator s x‖ ≤ C * ‖x‖ := by
  rfl

/-- Equivalent un-divided integral form $\left\|\int_0^t T_s x\,\mathrm{d}s\right\| \le C t \|x\|$
of `IsCesaroBounded`. -/
theorem isCesaroBounded_iff_norm_integral_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : StronglyContinuousSemigroup Y} :
    IsCesaroBounded S ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ), 0 < t → ∀ x : Y,
        ‖∫ s in (0 : ℝ)..t, S.realOperator s x‖ ≤ C * t * ‖x‖ := by
  rw [isCesaroBounded_iff]
  refine exists_congr fun C ↦ and_congr_right fun _ ↦
    forall_congr' fun t ↦ imp_congr_right fun ht ↦ forall_congr' fun x ↦ ?_
  rw [inv_mul_le_iff₀ ht]
  ring_nf

/-- A $C_0$-semigroup `S` on a complex normed space `X` is **strongly Cesàro bounded** if there
exists $C > 0$ such that $\frac{1}{t}\int_0^t |\langle T_s x, x^*\rangle|\,\mathrm{d}s \le
C \|x\|\|x^*\|$ for all $t > 0$, $x \in X$, and $x^* \in X^*$. -/
def IsStronglyCesaroBounded (S : StronglyContinuousSemigroup X) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ), 0 < t → ∀ (x : X) (φ : StrongDual ℂ X),
    t⁻¹ * (∫ s in (0 : ℝ)..t, ‖φ (S.realOperator s x)‖) ≤ C * ‖x‖ * ‖φ‖

theorem isStronglyCesaroBounded_def (S : StronglyContinuousSemigroup X) :
    IsStronglyCesaroBounded S =
      ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ), 0 < t → ∀ (x : X) (φ : StrongDual ℂ X),
        t⁻¹ * (∫ s in (0 : ℝ)..t, ‖φ (S.realOperator s x)‖) ≤ C * ‖x‖ * ‖φ‖ := by
  rfl

@[simp, grind =]
theorem isStronglyCesaroBounded_iff {S : StronglyContinuousSemigroup X} :
    IsStronglyCesaroBounded S ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ), 0 < t → ∀ (x : X) (φ : StrongDual ℂ X),
        t⁻¹ * (∫ s in (0 : ℝ)..t, ‖φ (S.realOperator s x)‖) ≤ C * ‖x‖ * ‖φ‖ := by
  rfl

/-- For $\alpha \ge 0$, a complex-linear $C_0$-semigroup `S` is **$\alpha$-Kreiss bounded** if
$\mathbb{C}_+ \subseteq \rho(B)$ and $\|R(\lambda, B)\| \le C (\mathrm{Re}(\lambda)^{-\alpha} + 1)$
for all $\mathrm{Re}(\lambda) > 0$. -/
def IsAlphaKreissBounded (α : ℝ) (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    (∀ lam : ℂ, 0 < lam.re → lam ∈ LinearPMap.resolventSet (S.complexGenerator hS)) ∧
    ∀ lam : ℂ, 0 < lam.re →
      ‖LinearPMap.resolvent (S.complexGenerator hS) lam‖ ≤ C * (1 / lam.re ^ α + 1)

theorem isAlphaKreissBounded_def (α : ℝ) (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) :
    IsAlphaKreissBounded α S hS =
      ∃ C : ℝ, 0 < C ∧
        (∀ lam : ℂ, 0 < lam.re → lam ∈ LinearPMap.resolventSet (S.complexGenerator hS)) ∧
        ∀ lam : ℂ, 0 < lam.re →
          ‖LinearPMap.resolvent (S.complexGenerator hS) lam‖ ≤ C * (1 / lam.re ^ α + 1) := by
  rfl

@[simp, grind =]
theorem isAlphaKreissBounded_iff {α : ℝ} {S : StronglyContinuousSemigroup X}
    {hS : S.IsComplexLinear} :
    IsAlphaKreissBounded α S hS ↔
      ∃ C : ℝ, 0 < C ∧
        (∀ lam : ℂ, 0 < lam.re → lam ∈ LinearPMap.resolventSet (S.complexGenerator hS)) ∧
        ∀ lam : ℂ, 0 < lam.re →
          ‖LinearPMap.resolvent (S.complexGenerator hS) lam‖ ≤ C * (1 / lam.re ^ α + 1) := by
  rfl

end SemigroupBoundedness

/-! ### 2. Eventual Positivity for Semigroups (Complexified, Real, `Lp`, and `C(K)`) -/

section SemigroupPositivity

/-- A $C_0$-semigroup `S` on the Banach lattice complexification `TauCeti.Complexification E` is
**positive** if `S t` preserves `BanachLattice.nonnegCone E` for every $t \ge 0$. -/
def IsPositiveSemigroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
    (S : StronglyContinuousSemigroup (TauCeti.Complexification E)) : Prop :=
  ∀ (t : ℝ≥0) ⦃z : TauCeti.Complexification E⦄,
    z ∈ BanachLattice.nonnegCone E → S t z ∈ BanachLattice.nonnegCone E

theorem isPositiveSemigroup_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
    (S : StronglyContinuousSemigroup (TauCeti.Complexification E)) :
    IsPositiveSemigroup S =
      ∀ (t : ℝ≥0) ⦃z : TauCeti.Complexification E⦄,
        z ∈ BanachLattice.nonnegCone E → S t z ∈ BanachLattice.nonnegCone E := by
  rfl

@[simp, grind =]
theorem isPositiveSemigroup_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
    {S : StronglyContinuousSemigroup (TauCeti.Complexification E)} :
    IsPositiveSemigroup S ↔
      ∀ (t : ℝ≥0) ⦃z : TauCeti.Complexification E⦄,
        z ∈ BanachLattice.nonnegCone E → S t z ∈ BanachLattice.nonnegCone E := by
  rfl

/-- A $C_0$-semigroup `S` on `TauCeti.Complexification E` is **individually eventually positive**
if for every $z \in X_+$, there exists $t_z \ge 0$ such that $S_t z \in X_+$ for all $t \ge t_z$.
-/
def IsIndividuallyEventuallyPositive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] (S : StronglyContinuousSemigroup (TauCeti.Complexification E)) : Prop :=
  ∀ z ∈ BanachLattice.nonnegCone E, ∃ t₀ : ℝ≥0, ∀ t : ℝ≥0, t₀ ≤ t →
    S t z ∈ BanachLattice.nonnegCone E

theorem isIndividuallyEventuallyPositive_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] (S : StronglyContinuousSemigroup (TauCeti.Complexification E)) :
    IsIndividuallyEventuallyPositive S =
      ∀ z ∈ BanachLattice.nonnegCone E, ∃ t₀ : ℝ≥0, ∀ t : ℝ≥0, t₀ ≤ t →
        S t z ∈ BanachLattice.nonnegCone E := by
  rfl

@[simp, grind =]
theorem isIndividuallyEventuallyPositive_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] {S : StronglyContinuousSemigroup (TauCeti.Complexification E)} :
    IsIndividuallyEventuallyPositive S ↔
      ∀ z ∈ BanachLattice.nonnegCone E, ∃ t₀ : ℝ≥0, ∀ t : ℝ≥0, t₀ ≤ t →
        S t z ∈ BanachLattice.nonnegCone E := by
  rfl

/-- A $C_0$-semigroup `S` on `TauCeti.Complexification E` is **uniformly eventually positive** if
there exists $t_0 \ge 0$ such that $S_t(X_+) \subseteq X_+$ for all $t \ge t_0$. -/
def IsUniformlyEventuallyPositive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] (S : StronglyContinuousSemigroup (TauCeti.Complexification E)) : Prop :=
  ∃ t₀ : ℝ≥0, ∀ t : ℝ≥0, t₀ ≤ t → ∀ ⦃z : TauCeti.Complexification E⦄,
    z ∈ BanachLattice.nonnegCone E → S t z ∈ BanachLattice.nonnegCone E

theorem isUniformlyEventuallyPositive_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] (S : StronglyContinuousSemigroup (TauCeti.Complexification E)) :
    IsUniformlyEventuallyPositive S =
      ∃ t₀ : ℝ≥0, ∀ t : ℝ≥0, t₀ ≤ t → ∀ ⦃z : TauCeti.Complexification E⦄,
        z ∈ BanachLattice.nonnegCone E → S t z ∈ BanachLattice.nonnegCone E := by
  rfl

@[simp, grind =]
theorem isUniformlyEventuallyPositive_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] {S : StronglyContinuousSemigroup (TauCeti.Complexification E)} :
    IsUniformlyEventuallyPositive S ↔
      ∃ t₀ : ℝ≥0, ∀ t : ℝ≥0, t₀ ≤ t → ∀ ⦃z : TauCeti.Complexification E⦄,
        z ∈ BanachLattice.nonnegCone E → S t z ∈ BanachLattice.nonnegCone E := by
  rfl

/-- Every positive semigroup on `TauCeti.Complexification E` is uniformly eventually positive
(with $t_0 = 0$). -/
theorem IsPositiveSemigroup.isUniformlyEventuallyPositive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Preorder E]
    {S : StronglyContinuousSemigroup (TauCeti.Complexification E)}
    (h : IsPositiveSemigroup S) : IsUniformlyEventuallyPositive S :=
  ⟨0, fun t _ _ hz ↦ h t hz⟩

/-- Every uniformly eventually positive semigroup on `TauCeti.Complexification E` is individually
eventually positive. -/
theorem IsUniformlyEventuallyPositive.isIndividuallyEventuallyPositive {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
    {S : StronglyContinuousSemigroup (TauCeti.Complexification E)}
    (h : IsUniformlyEventuallyPositive S) : IsIndividuallyEventuallyPositive S := by
  rcases h with ⟨t₀, ht₀⟩
  exact fun z hz ↦ ⟨t₀, fun t ht ↦ ht₀ t ht hz⟩

/-- Real-space individual eventual positivity: for every $0 \le x \in E$, there exists $t_x \ge 0$
such that $0 \le S_t x$ for all $t \ge t_x$. -/
def IsRealIndividuallyEventuallyPositive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] (S : StronglyContinuousSemigroup E) : Prop :=
  ∀ x : E, 0 ≤ x → ∃ t₀ : ℝ≥0, ∀ t : ℝ≥0, t₀ ≤ t → 0 ≤ S t x

theorem isRealIndividuallyEventuallyPositive_def {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Preorder E] (S : StronglyContinuousSemigroup E) :
    IsRealIndividuallyEventuallyPositive S =
      ∀ x : E, 0 ≤ x → ∃ t₀ : ℝ≥0, ∀ t : ℝ≥0, t₀ ≤ t → 0 ≤ S t x := by
  rfl

@[simp, grind =]
theorem isRealIndividuallyEventuallyPositive_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Preorder E] {S : StronglyContinuousSemigroup E} :
    IsRealIndividuallyEventuallyPositive S ↔
      ∀ x : E, 0 ≤ x → ∃ t₀ : ℝ≥0, ∀ t : ℝ≥0, t₀ ≤ t → 0 ≤ S t x := by
  rfl

/-- Real-space uniform eventual positivity: there exists $t_0 \ge 0$ such that $0 \le x \implies
0 \le S_t x$ for all $t \ge t_0$. -/
def IsRealUniformlyEventuallyPositive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] (S : StronglyContinuousSemigroup E) : Prop :=
  ∃ t₀ : ℝ≥0, ∀ t : ℝ≥0, t₀ ≤ t → ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ S t x

theorem isRealUniformlyEventuallyPositive_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] (S : StronglyContinuousSemigroup E) :
    IsRealUniformlyEventuallyPositive S =
      ∃ t₀ : ℝ≥0, ∀ t : ℝ≥0, t₀ ≤ t → ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ S t x := by
  rfl

@[simp, grind =]
theorem isRealUniformlyEventuallyPositive_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] {S : StronglyContinuousSemigroup E} :
    IsRealUniformlyEventuallyPositive S ↔
      ∃ t₀ : ℝ≥0, ∀ t : ℝ≥0, t₀ ≤ t → ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ S t x := by
  rfl

/-- Positivity of a $C_0$-semigroup on `Lp ℂ p μ`: every a.e. real nonnegative function is mapped
to an a.e. real nonnegative function at every time $t \ge 0$. -/
def IsLpPositiveSemigroup {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (S : StronglyContinuousSemigroup (Lp ℂ p μ)) : Prop :=
  ∀ (t : ℝ≥0) ⦃f : Lp ℂ p μ⦄,
    (∀ᵐ ω ∂μ, (f ω).im = 0 ∧ 0 ≤ (f ω).re) →
      ∀ᵐ ω ∂μ, (S t f ω).im = 0 ∧ 0 ≤ (S t f ω).re

theorem isLpPositiveSemigroup_def {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (S : StronglyContinuousSemigroup (Lp ℂ p μ)) :
    IsLpPositiveSemigroup S =
      ∀ (t : ℝ≥0) ⦃f : Lp ℂ p μ⦄,
        (∀ᵐ ω ∂μ, (f ω).im = 0 ∧ 0 ≤ (f ω).re) →
          ∀ᵐ ω ∂μ, (S t f ω).im = 0 ∧ 0 ≤ (S t f ω).re := by
  rfl

@[simp, grind =]
theorem isLpPositiveSemigroup_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {S : StronglyContinuousSemigroup (Lp ℂ p μ)} :
    IsLpPositiveSemigroup S ↔
      ∀ (t : ℝ≥0) ⦃f : Lp ℂ p μ⦄,
        (∀ᵐ ω ∂μ, (f ω).im = 0 ∧ 0 ≤ (f ω).re) →
          ∀ᵐ ω ∂μ, (S t f ω).im = 0 ∧ 0 ≤ (S t f ω).re := by
  rfl

/-- Individual eventual positivity of a $C_0$-semigroup on `Lp ℂ p μ`. -/
def IsLpIndividuallyEventuallyPositive {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (S : StronglyContinuousSemigroup (Lp ℂ p μ)) : Prop :=
  ∀ f : Lp ℂ p μ, (∀ᵐ ω ∂μ, (f ω).im = 0 ∧ 0 ≤ (f ω).re) →
    ∃ t₀ : ℝ≥0, ∀ t : ℝ≥0, t₀ ≤ t → ∀ᵐ ω ∂μ, (S t f ω).im = 0 ∧ 0 ≤ (S t f ω).re

theorem isLpIndividuallyEventuallyPositive_def {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (S : StronglyContinuousSemigroup (Lp ℂ p μ)) :
    IsLpIndividuallyEventuallyPositive S =
      ∀ f : Lp ℂ p μ, (∀ᵐ ω ∂μ, (f ω).im = 0 ∧ 0 ≤ (f ω).re) →
        ∃ t₀ : ℝ≥0, ∀ t : ℝ≥0, t₀ ≤ t → ∀ᵐ ω ∂μ, (S t f ω).im = 0 ∧ 0 ≤ (S t f ω).re := by
  rfl

@[simp, grind =]
theorem isLpIndividuallyEventuallyPositive_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : StronglyContinuousSemigroup (Lp ℂ p μ)} :
    IsLpIndividuallyEventuallyPositive S ↔
      ∀ f : Lp ℂ p μ, (∀ᵐ ω ∂μ, (f ω).im = 0 ∧ 0 ≤ (f ω).re) →
        ∃ t₀ : ℝ≥0, ∀ t : ℝ≥0, t₀ ≤ t → ∀ᵐ ω ∂μ, (S t f ω).im = 0 ∧ 0 ≤ (S t f ω).re := by
  rfl

/-- Uniform eventual positivity of a $C_0$-semigroup on `Lp ℂ p μ`: there exists $t_0 \ge 0$ such
that for all $t \ge t_0$, `S t` preserves a.e. real nonnegativity. -/
def IsLpUniformlyEventuallyPositive {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (S : StronglyContinuousSemigroup (Lp ℂ p μ)) : Prop :=
  ∃ t₀ : ℝ≥0, ∀ t : ℝ≥0, t₀ ≤ t → ∀ ⦃f : Lp ℂ p μ⦄,
    (∀ᵐ ω ∂μ, (f ω).im = 0 ∧ 0 ≤ (f ω).re) →
      ∀ᵐ ω ∂μ, (S t f ω).im = 0 ∧ 0 ≤ (S t f ω).re

theorem isLpUniformlyEventuallyPositive_def {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (S : StronglyContinuousSemigroup (Lp ℂ p μ)) :
    IsLpUniformlyEventuallyPositive S =
      ∃ t₀ : ℝ≥0, ∀ t : ℝ≥0, t₀ ≤ t → ∀ ⦃f : Lp ℂ p μ⦄,
        (∀ᵐ ω ∂μ, (f ω).im = 0 ∧ 0 ≤ (f ω).re) →
          ∀ᵐ ω ∂μ, (S t f ω).im = 0 ∧ 0 ≤ (S t f ω).re := by
  rfl

@[simp, grind =]
theorem isLpUniformlyEventuallyPositive_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : StronglyContinuousSemigroup (Lp ℂ p μ)} :
    IsLpUniformlyEventuallyPositive S ↔
      ∃ t₀ : ℝ≥0, ∀ t : ℝ≥0, t₀ ≤ t → ∀ ⦃f : Lp ℂ p μ⦄,
        (∀ᵐ ω ∂μ, (f ω).im = 0 ∧ 0 ≤ (f ω).re) →
          ∀ᵐ ω ∂μ, (S t f ω).im = 0 ∧ 0 ≤ (S t f ω).re := by
  rfl

/-- Every `IsLpPositiveSemigroup` is uniformly eventually positive on `Lp ℂ p μ`. -/
theorem IsLpPositiveSemigroup.isLpUniformlyEventuallyPositive {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : StronglyContinuousSemigroup (Lp ℂ p μ)}
    (h : IsLpPositiveSemigroup S) : IsLpUniformlyEventuallyPositive S :=
  ⟨0, fun t _ _ hf ↦ h t hf⟩

/-- Every uniformly eventually positive semigroup on `Lp ℂ p μ` is individually eventually
positive. -/
theorem IsLpUniformlyEventuallyPositive.isLpIndividuallyEventuallyPositive {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {S : StronglyContinuousSemigroup (Lp ℂ p μ)}
    (h : IsLpUniformlyEventuallyPositive S) : IsLpIndividuallyEventuallyPositive S := by
  rcases h with ⟨t₀, ht₀⟩
  exact fun f hf ↦ ⟨t₀, fun t ht ↦ ht₀ t ht hf⟩

/-- Pointwise uniform eventual positivity of a $C_0$-semigroup on `C(K, ℂ)` (`[CompactSpace K]`):
there exists $t_0 \ge 0$ such that for all $t \ge t_0$, `S t` maps pointwise real nonnegative
functions to pointwise real nonnegative functions. -/
def IsContinuousMapUniformlyEventuallyPositive {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (S : StronglyContinuousSemigroup C(K, ℂ)) : Prop :=
  ∃ t₀ : ℝ≥0, ∀ t : ℝ≥0, t₀ ≤ t → ∀ ⦃f : C(K, ℂ)⦄,
    (∀ x : K, (f x).im = 0 ∧ 0 ≤ (f x).re) →
      ∀ x : K, (S t f x).im = 0 ∧ 0 ≤ (S t f x).re

theorem isContinuousMapUniformlyEventuallyPositive_def {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (S : StronglyContinuousSemigroup C(K, ℂ)) :
    IsContinuousMapUniformlyEventuallyPositive S =
      ∃ t₀ : ℝ≥0, ∀ t : ℝ≥0, t₀ ≤ t → ∀ ⦃f : C(K, ℂ)⦄,
        (∀ x : K, (f x).im = 0 ∧ 0 ≤ (f x).re) →
          ∀ x : K, (S t f x).im = 0 ∧ 0 ≤ (S t f x).re := by
  rfl

@[simp, grind =]
theorem isContinuousMapUniformlyEventuallyPositive_iff {K : Type*} [TopologicalSpace K]
    [CompactSpace K] {S : StronglyContinuousSemigroup C(K, ℂ)} :
    IsContinuousMapUniformlyEventuallyPositive S ↔
      ∃ t₀ : ℝ≥0, ∀ t : ℝ≥0, t₀ ≤ t → ∀ ⦃f : C(K, ℂ)⦄,
        (∀ x : K, (f x).im = 0 ∧ 0 ≤ (f x).re) →
          ∀ x : K, (S t f x).im = 0 ∧ 0 ≤ (S t f x).re := by
  rfl

end SemigroupPositivity

/-! ### 3. Discrete Single-Operator Boundedness and Positivity Notions -/

section DiscreteNotions

/-- A bounded complex-linear operator $T \colon X \to X$ on a complex Banach space is **Kreiss
bounded** if every $\lambda \in \mathbb{C}$ with $\|\lambda\| > 1$ lies in the resolvent set of
$T$ and satisfies $\|(\lambda I - T)^{-1}\| \le C / (\|\lambda\| - 1)$. -/
def IsDiscreteKreissBounded {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    (∀ lam : ℂ, 1 < ‖lam‖ → lam ∈ resolventSet ℂ T) ∧
    ∀ lam : ℂ, 1 < ‖lam‖ → ‖resolvent T lam‖ ≤ C / (‖lam‖ - 1)

theorem isDiscreteKreissBounded_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) :
    IsDiscreteKreissBounded T =
      ∃ C : ℝ, 0 < C ∧
        (∀ lam : ℂ, 1 < ‖lam‖ → lam ∈ resolventSet ℂ T) ∧
        ∀ lam : ℂ, 1 < ‖lam‖ → ‖resolvent T lam‖ ≤ C / (‖lam‖ - 1) := by
  rfl

@[simp, grind =]
theorem isDiscreteKreissBounded_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : X →L[ℂ] X} :
    IsDiscreteKreissBounded T ↔
      ∃ C : ℝ, 0 < C ∧
        (∀ lam : ℂ, 1 < ‖lam‖ → lam ∈ resolventSet ℂ T) ∧
        ∀ lam : ℂ, 1 < ‖lam‖ → ‖resolvent T lam‖ ≤ C / (‖lam‖ - 1) := by
  rfl

/-- A bounded linear operator $T \colon Y \to Y$ over $\mathbb{K}$ (`RCLike 𝕜`) is **Cesàro
bounded** if $\sup_{n \ge 1} \frac{1}{n} \left\|\sum_{k=0}^{n-1} T^k\right\| < \infty$. -/
def IsDiscreteCesaroBounded {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : Y →L[𝕜] Y) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, T ^ k‖ ≤ C

theorem isDiscreteCesaroBounded_def {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] (T : Y →L[𝕜] Y) :
    IsDiscreteCesaroBounded T =
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, T ^ k‖ ≤ C := by
  rfl

@[simp, grind =]
theorem isDiscreteCesaroBounded_iff {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] {T : Y →L[𝕜] Y} :
    IsDiscreteCesaroBounded T ↔
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
        (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, T ^ k‖ ≤ C := by
  rfl

/-- Pointwise characterization $\left\|\sum_{k=0}^{n-1} T^k y\right\| \le C n \|y\|$ of
`IsDiscreteCesaroBounded`. -/
theorem isDiscreteCesaroBounded_iff_forall_apply {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] {T : Y →L[𝕜] Y} :
    IsDiscreteCesaroBounded T ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ y : Y,
        ‖∑ k ∈ Finset.range n, (T ^ k) y‖ ≤ C * (n : ℝ) * ‖y‖ := by
  rw [isDiscreteCesaroBounded_iff]
  refine exists_congr fun C ↦ and_congr_right fun hC ↦ ?_
  constructor
  · intro h n hn y
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hsum : (∑ k ∈ Finset.range n, T ^ k) y = ∑ k ∈ Finset.range n, (T ^ k) y := by
      simp
    have hop := (inv_mul_le_iff₀ hn_pos).mp (h n hn)
    calc ‖∑ k ∈ Finset.range n, (T ^ k) y‖
        = ‖(∑ k ∈ Finset.range n, T ^ k) y‖ := by rw [hsum]
      _ ≤ ‖∑ k ∈ Finset.range n, T ^ k‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ y
      _ ≤ ((n : ℝ) * C) * ‖y‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg y)
      _ = C * (n : ℝ) * ‖y‖ := by ring
  · intro h n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    rw [inv_mul_le_iff₀ hn_pos, mul_comm (n : ℝ) C]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    simpa [mul_assoc] using h n hn y

/-- Individual eventual positivity of a bounded complex-linear operator $T$ on
`TauCeti.Complexification E`. -/
def IsDiscreteIndividuallyEventuallyPositive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] (T : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E) : Prop :=
  ∀ z ∈ BanachLattice.nonnegCone E, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    (T ^ n) z ∈ BanachLattice.nonnegCone E

theorem isDiscreteIndividuallyEventuallyPositive_def {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Preorder E]
    (T : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E) :
    IsDiscreteIndividuallyEventuallyPositive T =
      ∀ z ∈ BanachLattice.nonnegCone E, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        (T ^ n) z ∈ BanachLattice.nonnegCone E := by
  rfl

@[simp, grind =]
theorem isDiscreteIndividuallyEventuallyPositive_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Preorder E]
    {T : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E} :
    IsDiscreteIndividuallyEventuallyPositive T ↔
      ∀ z ∈ BanachLattice.nonnegCone E, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        (T ^ n) z ∈ BanachLattice.nonnegCone E := by
  rfl

/-- Uniform eventual positivity of a bounded complex-linear operator $T$ on
`TauCeti.Complexification E`. -/
def IsDiscreteUniformlyEventuallyPositive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] (T : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E) : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ ⦃z : TauCeti.Complexification E⦄,
    z ∈ BanachLattice.nonnegCone E → (T ^ n) z ∈ BanachLattice.nonnegCone E

theorem isDiscreteUniformlyEventuallyPositive_def {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Preorder E]
    (T : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E) :
    IsDiscreteUniformlyEventuallyPositive T =
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ ⦃z : TauCeti.Complexification E⦄,
        z ∈ BanachLattice.nonnegCone E → (T ^ n) z ∈ BanachLattice.nonnegCone E := by
  rfl

@[simp, grind =]
theorem isDiscreteUniformlyEventuallyPositive_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Preorder E]
    {T : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E} :
    IsDiscreteUniformlyEventuallyPositive T ↔
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ ⦃z : TauCeti.Complexification E⦄,
        z ∈ BanachLattice.nonnegCone E → (T ^ n) z ∈ BanachLattice.nonnegCone E := by
  rfl

/-- Every uniformly eventually positive bounded operator on `TauCeti.Complexification E` is
individually eventually positive. -/
theorem IsDiscreteUniformlyEventuallyPositive.isDiscreteIndividuallyEventuallyPositive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
    {T : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E}
    (h : IsDiscreteUniformlyEventuallyPositive T) :
    IsDiscreteIndividuallyEventuallyPositive T := by
  rcases h with ⟨n₀, hn₀⟩
  exact fun z hz ↦ ⟨n₀, fun n hn ↦ hn₀ n hn hz⟩

/-- Real-space individual eventual positivity of a bounded real-linear operator $T \colon E \to E$.
-/
def IsRealDiscreteIndividuallyEventuallyPositive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Preorder E] (T : E →L[ℝ] E) : Prop :=
  ∀ x : E, 0 ≤ x → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 ≤ (T ^ n) x

theorem isRealDiscreteIndividuallyEventuallyPositive_def {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Preorder E] (T : E →L[ℝ] E) :
    IsRealDiscreteIndividuallyEventuallyPositive T =
      ∀ x : E, 0 ≤ x → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 ≤ (T ^ n) x := by
  rfl

@[simp, grind =]
theorem isRealDiscreteIndividuallyEventuallyPositive_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Preorder E] {T : E →L[ℝ] E} :
    IsRealDiscreteIndividuallyEventuallyPositive T ↔
      ∀ x : E, 0 ≤ x → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 ≤ (T ^ n) x := by
  rfl

/-- Individual eventual positivity of a bounded complex-linear operator $T$ on `Lp ℂ p μ`. -/
def IsLpDiscreteIndividuallyEventuallyPositive {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : Lp ℂ p μ →L[ℂ] Lp ℂ p μ) : Prop :=
  ∀ f : Lp ℂ p μ, (∀ᵐ ω ∂μ, (f ω).im = 0 ∧ 0 ≤ (f ω).re) →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ᵐ ω ∂μ, ((T ^ n) f ω).im = 0 ∧ 0 ≤ ((T ^ n) f ω).re

theorem isLpDiscreteIndividuallyEventuallyPositive_def {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : Lp ℂ p μ →L[ℂ] Lp ℂ p μ) :
    IsLpDiscreteIndividuallyEventuallyPositive T =
      ∀ f : Lp ℂ p μ, (∀ᵐ ω ∂μ, (f ω).im = 0 ∧ 0 ≤ (f ω).re) →
        ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ᵐ ω ∂μ, ((T ^ n) f ω).im = 0 ∧ 0 ≤ ((T ^ n) f ω).re := by
  rfl

@[simp, grind =]
theorem isLpDiscreteIndividuallyEventuallyPositive_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : Lp ℂ p μ →L[ℂ] Lp ℂ p μ} :
    IsLpDiscreteIndividuallyEventuallyPositive T ↔
      ∀ f : Lp ℂ p μ, (∀ᵐ ω ∂μ, (f ω).im = 0 ∧ 0 ≤ (f ω).re) →
        ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ᵐ ω ∂μ, ((T ^ n) f ω).im = 0 ∧ 0 ≤ ((T ^ n) f ω).re := by
  rfl

/-- Uniform eventual positivity of a bounded complex-linear operator $T$ on `Lp ℂ p μ`. -/
def IsLpDiscreteUniformlyEventuallyPositive {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : Lp ℂ p μ →L[ℂ] Lp ℂ p μ) : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ ⦃f : Lp ℂ p μ⦄,
    (∀ᵐ ω ∂μ, (f ω).im = 0 ∧ 0 ≤ (f ω).re) →
      ∀ᵐ ω ∂μ, ((T ^ n) f ω).im = 0 ∧ 0 ≤ ((T ^ n) f ω).re

theorem isLpDiscreteUniformlyEventuallyPositive_def {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : Lp ℂ p μ →L[ℂ] Lp ℂ p μ) :
    IsLpDiscreteUniformlyEventuallyPositive T =
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ ⦃f : Lp ℂ p μ⦄,
        (∀ᵐ ω ∂μ, (f ω).im = 0 ∧ 0 ≤ (f ω).re) →
          ∀ᵐ ω ∂μ, ((T ^ n) f ω).im = 0 ∧ 0 ≤ ((T ^ n) f ω).re := by
  rfl

@[simp, grind =]
theorem isLpDiscreteUniformlyEventuallyPositive_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : Lp ℂ p μ →L[ℂ] Lp ℂ p μ} :
    IsLpDiscreteUniformlyEventuallyPositive T ↔
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ ⦃f : Lp ℂ p μ⦄,
        (∀ᵐ ω ∂μ, (f ω).im = 0 ∧ 0 ≤ (f ω).re) →
          ∀ᵐ ω ∂μ, ((T ^ n) f ω).im = 0 ∧ 0 ≤ ((T ^ n) f ω).re := by
  rfl

/-- Every uniformly eventually positive bounded operator on `Lp ℂ p μ` is individually eventually
positive. -/
theorem IsLpDiscreteUniformlyEventuallyPositive.isLpDiscreteIndividuallyEventuallyPositive
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : Lp ℂ p μ →L[ℂ] Lp ℂ p μ} (h : IsLpDiscreteUniformlyEventuallyPositive T) :
    IsLpDiscreteIndividuallyEventuallyPositive T := by
  rcases h with ⟨n₀, hn₀⟩
  exact fun f hf ↦ ⟨n₀, fun n hn ↦ hn₀ n hn hf⟩

end DiscreteNotions

/-! ### 4. Equivalence Transport (`≃L[ℂ]`) for Boundedness and Positivity -/

section SimilarityTransport

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Transporting a complex-linear $C_0$-semigroup along `e : X ≃L[ℂ] Y` (viewed over `ℝ` via
`e.restrictScalars' ℝ`) preserves `IsComplexLinear`. -/
theorem isComplexLinear_similar {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    (e : X ≃L[ℂ] Y) : (S.similar (e.restrictScalars' ℝ)).IsComplexLinear := by
  rw [StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t c y
  rw [StronglyContinuousSemigroup.similar_apply_apply,
    StronglyContinuousSemigroup.similar_apply_apply]
  simp only [ContinuousLinearEquiv.coe_restrictScalars',
    ContinuousLinearEquiv.coe_restrictScalars'_symm]
  rw [e.symm.map_smul, hS.map_smul, e.map_smul]

private lemma isResolventAt_similar_complexGenerator {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) (e : X ≃L[ℂ] Y) {lam : ℂ} {R : X →L[ℂ] X}
    (hR : LinearPMap.IsResolventAt (S.complexGenerator hS) lam R) :
    LinearPMap.IsResolventAt
      ((S.similar (e.restrictScalars' ℝ)).complexGenerator (isComplexLinear_similar hS e)) lam
      (e.toContinuousLinearMap.comp (R.comp e.symm.toContinuousLinearMap)) := by
  set S' := S.similar (e.restrictScalars' ℝ)
  set hS' := isComplexLinear_similar hS e
  set R' : Y →L[ℂ] Y := e.toContinuousLinearMap.comp (R.comp e.symm.toContinuousLinearMap)
  have hmem_iff : ∀ y : Y, y ∈ (S'.complexGenerator hS').domain ↔
      e.symm y ∈ (S.complexGenerator hS).domain := fun y ↦ by
    rw [S'.complexGenerator_domain hS', S.complexGenerator_domain hS,
      S'.mem_complexDomain_iff hS', S.mem_complexDomain_iff hS, S.mem_similar_domain_iff]
    simp
  have happly : ∀ (y : Y) (hy : y ∈ (S'.complexGenerator hS').domain),
      S'.complexGenerator hS' ⟨y, hy⟩ =
        e (S.complexGenerator hS ⟨e.symm y, (hmem_iff y).mp hy⟩) := fun y hy ↦ by
    have hy_dom : y ∈ S'.domain := by
      rwa [← S'.mem_complexDomain_iff hS', ← S'.complexGenerator_domain hS']
    rw [S'.complexGenerator_apply hS', S.complexGenerator_apply hS,
      S.similar_generator_apply (e.restrictScalars' ℝ) hy_dom]
    simp only [ContinuousLinearEquiv.coe_restrictScalars']
    congr 2
    exact Subtype.ext (by simp)
  refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
  · rw [hmem_iff]
    change e.symm (e (R (e.symm y))) ∈ (S.complexGenerator hS).domain
    rw [e.symm_apply_apply]
    exact hR.mem_domain (e.symm y)
  · have hdom_y : R' y ∈ (S'.complexGenerator hS').domain := by
      rw [hmem_iff]
      change e.symm (e (R (e.symm y))) ∈ (S.complexGenerator hS).domain
      rw [e.symm_apply_apply]
      exact hR.mem_domain (e.symm y)
    rw [happly (R' y) hdom_y]
    have hsub : (⟨e.symm (R' y), (hmem_iff (R' y)).mp hdom_y⟩ : (S.complexGenerator hS).domain) =
        ⟨R (e.symm y), hR.mem_domain (e.symm y)⟩ :=
      Subtype.ext (e.symm_apply_apply _)
    rw [hsub]
    calc lam • R' y - e (S.complexGenerator hS ⟨R (e.symm y), hR.mem_domain (e.symm y)⟩)
        = e (lam • R (e.symm y) -
            S.complexGenerator hS ⟨R (e.symm y), hR.mem_domain (e.symm y)⟩) := by
          rw [map_sub, map_smul]; rfl
      _ = e (e.symm y) := congrArg e (hR.smul_sub_apply (e.symm y))
      _ = y := e.apply_symm_apply y
  · rw [happly y.1 y.2]
    let x' : (S.complexGenerator hS).domain := ⟨e.symm y.1, (hmem_iff y.1).mp y.2⟩
    change e (R (e.symm (lam • (y : Y) - e (S.complexGenerator hS x')))) = y.1
    rw [map_sub, map_smul, e.symm_apply_apply]
    change e (R (lam • (x' : X) - S.complexGenerator hS x')) = y.1
    rw [hR.apply_smul_sub x']
    exact e.apply_symm_apply y.1

private lemma opNorm_bound_equiv (e : X ≃L[ℂ] Y) :
    ∃ K : ℝ, 1 ≤ K ∧ ‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖ ≤ K :=
  ⟨max 1 (‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖), le_max_left _ _,
    le_max_right _ _⟩

private lemma norm_conj_le_of_bound (e : X ≃L[ℂ] Y) (T : X →L[ℂ] X) {K : ℝ}
    (hK : ‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖ ≤ K) :
    ‖e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap)‖ ≤ K * ‖T‖ := by
  have h1 := ContinuousLinearMap.opNorm_comp_le e.toContinuousLinearMap
    (T.comp e.symm.toContinuousLinearMap)
  have h2 := ContinuousLinearMap.opNorm_comp_le T e.symm.toContinuousLinearMap
  calc ‖e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap)‖
      ≤ ‖e.toContinuousLinearMap‖ * (‖T‖ * ‖e.symm.toContinuousLinearMap‖) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    _ = (‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖) * ‖T‖ := by ring
    _ ≤ K * ‖T‖ := mul_le_mul_of_nonneg_right hK (norm_nonneg T)

/-- `IsKreissBounded` is preserved under transport along any `e : X ≃L[ℂ] Y`. -/
theorem IsKreissBounded.similar {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    (h : IsKreissBounded S hS) (e : X ≃L[ℂ] Y) :
    IsKreissBounded (S.similar (e.restrictScalars' ℝ)) (isComplexLinear_similar hS e) := by
  rcases h with ⟨C, hC, hmem, hbound⟩
  obtain ⟨K, hK1, hK⟩ := opNorm_bound_equiv e
  refine ⟨K * C, mul_pos (zero_lt_one.trans_le hK1) hC, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
  · exact LinearPMap.mem_resolventSet_iff.mpr ⟨_, isResolventAt_similar_complexGenerator hS e
      (LinearPMap.isResolventAt_resolvent (hmem lam hlam))⟩
  · have hres := LinearPMap.resolvent_eq_of_isResolventAt
      (isResolventAt_similar_complexGenerator hS e
        (LinearPMap.isResolventAt_resolvent (hmem lam hlam)))
    rw [hres]
    exact (norm_conj_le_of_bound e _ hK).trans
      ((mul_le_mul_of_nonneg_left (hbound lam hlam) (zero_le_one.trans hK1)).trans_eq
        (mul_div_assoc K C lam.re).symm)

/-- `IsAbelBounded` is preserved under transport along any `e : X ≃L[ℂ] Y`. -/
theorem IsAbelBounded.similar {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    (h : IsAbelBounded S hS) (e : X ≃L[ℂ] Y) :
    IsAbelBounded (S.similar (e.restrictScalars' ℝ)) (isComplexLinear_similar hS e) := by
  rcases h with ⟨C, hC, hmem, hbound⟩
  obtain ⟨K, hK1, hK⟩ := opNorm_bound_equiv e
  refine ⟨K * C, mul_pos (zero_lt_one.trans_le hK1) hC, fun μ hμ ↦ ?_, fun μ hμ ↦ ?_⟩
  · exact LinearPMap.mem_resolventSet_iff.mpr ⟨_, isResolventAt_similar_complexGenerator hS e
      (LinearPMap.isResolventAt_resolvent (hmem μ hμ))⟩
  · have hres := LinearPMap.resolvent_eq_of_isResolventAt
      (isResolventAt_similar_complexGenerator hS e
        (LinearPMap.isResolventAt_resolvent (hmem μ hμ)))
    rw [hres]
    exact (norm_conj_le_of_bound e _ hK).trans
      ((mul_le_mul_of_nonneg_left (hbound μ hμ) (zero_le_one.trans hK1)).trans_eq
        (mul_div_assoc K C μ).symm)

/-- `IsAlphaKreissBounded` is preserved under transport along any `e : X ≃L[ℂ] Y`. -/
theorem IsAlphaKreissBounded.similar {α : ℝ} {S : StronglyContinuousSemigroup X}
    {hS : S.IsComplexLinear} (h : IsAlphaKreissBounded α S hS) (e : X ≃L[ℂ] Y) :
    IsAlphaKreissBounded α (S.similar (e.restrictScalars' ℝ)) (isComplexLinear_similar hS e) := by
  rcases h with ⟨C, hC, hmem, hbound⟩
  obtain ⟨K, hK1, hK⟩ := opNorm_bound_equiv e
  refine ⟨K * C, mul_pos (zero_lt_one.trans_le hK1) hC, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
  · exact LinearPMap.mem_resolventSet_iff.mpr ⟨_, isResolventAt_similar_complexGenerator hS e
      (LinearPMap.isResolventAt_resolvent (hmem lam hlam))⟩
  · have hres := LinearPMap.resolvent_eq_of_isResolventAt
      (isResolventAt_similar_complexGenerator hS e
        (LinearPMap.isResolventAt_resolvent (hmem lam hlam)))
    rw [hres]
    exact (norm_conj_le_of_bound e _ hK).trans
      ((mul_le_mul_of_nonneg_left (hbound lam hlam) (zero_le_one.trans hK1)).trans_eq
        (mul_assoc K C _).symm)

/-- `IsCesaroBounded` is preserved under transport along any real continuous linear equivalence
`e : X' ≃L[ℝ] Y'` between Banach spaces. -/
theorem IsCesaroBounded.similar {X' Y' : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [CompleteSpace X'] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']
    {S : StronglyContinuousSemigroup X'} (h : IsCesaroBounded S) (e : X' ≃L[ℝ] Y') :
    IsCesaroBounded (S.similar e) := by
  rcases h with ⟨C, hC, hbound⟩
  let K : ℝ := max 1 (‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK : ‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖ ≤ K := le_max_right _ _
  refine ⟨K * C, mul_pos (zero_lt_one.trans_le hK1) hC, fun t ht y ↦ ?_⟩
  have hint : IntervalIntegrable (fun s : ℝ ↦ S.realOperator s (e.symm y)) volume 0 t :=
    (S.continuous_realOperator_apply (e.symm y)).intervalIntegrable 0 t
  have hcomm : ∫ s in (0 : ℝ)..t, (S.similar e).realOperator s y =
      e.toContinuousLinearMap (∫ s in (0 : ℝ)..t, S.realOperator s (e.symm y)) := by
    have hcongr : (fun s : ℝ ↦ (S.similar e).realOperator s y) =
        fun s : ℝ ↦ e.toContinuousLinearMap (S.realOperator s (e.symm y)) :=
      funext fun s ↦ S.similar_realOperator_apply e s y
    rw [hcongr]
    exact e.toContinuousLinearMap.intervalIntegral_comp_comm hint
  rw [hcomm]
  calc t⁻¹ * ‖e.toContinuousLinearMap (∫ s in (0 : ℝ)..t, S.realOperator s (e.symm y))‖
      ≤ t⁻¹ * (‖e.toContinuousLinearMap‖ * ‖∫ s in (0 : ℝ)..t, S.realOperator s (e.symm y)‖) :=
        mul_le_mul_of_nonneg_left (e.toContinuousLinearMap.le_opNorm _) (inv_nonneg.mpr ht.le)
    _ = ‖e.toContinuousLinearMap‖ *
          (t⁻¹ * ‖∫ s in (0 : ℝ)..t, S.realOperator s (e.symm y)‖) := by ring
    _ ≤ ‖e.toContinuousLinearMap‖ * (C * ‖e.symm y‖) :=
        mul_le_mul_of_nonneg_left (hbound t ht (e.symm y)) (norm_nonneg _)
    _ ≤ ‖e.toContinuousLinearMap‖ * (C * (‖e.symm.toContinuousLinearMap‖ * ‖y‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (e.symm.toContinuousLinearMap.le_opNorm y) hC.le)
          (norm_nonneg _)
    _ = (‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖) * C * ‖y‖ := by ring
    _ ≤ K * C * ‖y‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hC.le) (norm_nonneg y)

/-- `IsUniformlyKreissBounded` is preserved under transport along `e : X ≃L[ℂ] Y` on Banach spaces.
-/
theorem IsUniformlyKreissBounded.similar [CompleteSpace X] [CompleteSpace Y]
    {S : StronglyContinuousSemigroup X} (h : IsUniformlyKreissBounded S) (e : X ≃L[ℂ] Y) :
    IsUniformlyKreissBounded (S.similar (e.restrictScalars' ℝ)) := by
  rcases h with ⟨C, hC, hbound⟩
  obtain ⟨K, hK1, hK⟩ := opNorm_bound_equiv e
  refine ⟨K * C, mul_pos (zero_lt_one.trans_le hK1) hC, fun α hα β t ht y ↦ ?_⟩
  let g : ℝ → X := fun s ↦
    Complex.exp (Complex.I * (β : ℂ) * (s : ℂ)) • Real.exp (-α * s) • S.realOperator s (e.symm y)
  have hg_cont : Continuous g := by
    have h1 : Continuous fun s : ℝ ↦ Complex.exp (Complex.I * (β : ℂ) * (s : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have h2 : Continuous fun s : ℝ ↦ Real.exp (-α * s) • S.realOperator s (e.symm y) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        (S.continuous_realOperator_apply (e.symm y))
    exact h1.smul h2
  have hcongr : (fun s : ℝ ↦
      Complex.exp (Complex.I * (β : ℂ) * (s : ℂ)) • Real.exp (-α * s) •
        (S.similar (e.restrictScalars' ℝ)).realOperator s y) =
      fun s : ℝ ↦ e.toContinuousLinearMap (g s) := funext fun s ↦ by
    dsimp [g]
    rw [S.similar_realOperator_apply (e.restrictScalars' ℝ) s y]
    simp only [ContinuousLinearEquiv.coe_restrictScalars',
      ContinuousLinearEquiv.coe_restrictScalars'_symm]
    rw [← Complex.coe_smul, ← Complex.coe_smul, e.map_smul, e.map_smul]
  rw [hcongr, e.toContinuousLinearMap.intervalIntegral_comp_comm (hg_cont.intervalIntegrable 0 t)]
  calc ‖e.toContinuousLinearMap (∫ s in (0 : ℝ)..t, g s)‖
      ≤ ‖e.toContinuousLinearMap‖ * ‖∫ s in (0 : ℝ)..t, g s‖ :=
        e.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖e.toContinuousLinearMap‖ * (C * ‖e.symm y‖ / α) :=
        mul_le_mul_of_nonneg_left (hbound α hα β t ht (e.symm y)) (norm_nonneg _)
    _ ≤ ‖e.toContinuousLinearMap‖ * (C * (‖e.symm.toContinuousLinearMap‖ * ‖y‖) / α) := by
        gcongr
        exact e.symm.toContinuousLinearMap.le_opNorm y
    _ = (‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖) * C * ‖y‖ / α := by ring
    _ ≤ K * C * ‖y‖ / α := by
        gcongr

/-- `IsStronglyCesaroBounded` is preserved under transport along `e : X ≃L[ℂ] Y`. -/
theorem IsStronglyCesaroBounded.similar {S : StronglyContinuousSemigroup X}
    (h : IsStronglyCesaroBounded S) (e : X ≃L[ℂ] Y) :
    IsStronglyCesaroBounded (S.similar (e.restrictScalars' ℝ)) := by
  rcases h with ⟨C, hC, hbound⟩
  obtain ⟨K, hK1, hK⟩ := opNorm_bound_equiv e
  refine ⟨K * C, mul_pos (zero_lt_one.trans_le hK1) hC, fun t ht y ψ ↦ ?_⟩
  let φ : StrongDual ℂ X := ψ.comp e.toContinuousLinearMap
  have hφ_norm : ‖φ‖ ≤ ‖ψ‖ * ‖e.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
  have hcongr : (fun s : ℝ ↦ ‖ψ ((S.similar (e.restrictScalars' ℝ)).realOperator s y)‖) =
      fun s : ℝ ↦ ‖φ (S.realOperator s (e.symm y))‖ := funext fun s ↦ by
    rw [S.similar_realOperator_apply]
    simp only [ContinuousLinearEquiv.coe_restrictScalars',
      ContinuousLinearEquiv.coe_restrictScalars'_symm]
    rfl
  rw [hcongr]
  calc t⁻¹ * (∫ s in (0 : ℝ)..t, ‖φ (S.realOperator s (e.symm y))‖)
      ≤ C * ‖e.symm y‖ * ‖φ‖ := hbound t ht (e.symm y) φ
    _ ≤ C * (‖e.symm.toContinuousLinearMap‖ * ‖y‖) * (‖ψ‖ * ‖e.toContinuousLinearMap‖) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (e.symm.toContinuousLinearMap.le_opNorm y)
          hC.le) hφ_norm (norm_nonneg φ) (by positivity)
    _ = (‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖) * C * ‖y‖ * ‖ψ‖ := by ring
    _ ≤ K * C * ‖y‖ * ‖ψ‖ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hK hC.le) (norm_nonneg y)) (norm_nonneg ψ)

/-- `IsDiscreteCesaroBounded` is preserved under conjugation by `e : X' ≃L[𝕜] Y'`. -/
theorem IsDiscreteCesaroBounded.conj {𝕜 X' Y' : Type*} [RCLike 𝕜] [NormedAddCommGroup X']
    [NormedSpace 𝕜 X'] [NormedAddCommGroup Y'] [NormedSpace 𝕜 Y']
    {T : X' →L[𝕜] X'} (h : IsDiscreteCesaroBounded T) (e : X' ≃L[𝕜] Y') :
    IsDiscreteCesaroBounded (e.conjContinuousAlgEquiv T) := by
  rcases h with ⟨C, hC, hbound⟩
  let K : ℝ := max 1 (‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK : ‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖ ≤ K := le_max_right _ _
  refine ⟨K * C, mul_pos (zero_lt_one.trans_le hK1) hC, fun n hn ↦ ?_⟩
  have hsum : (∑ k ∈ Finset.range n, (e.conjContinuousAlgEquiv T) ^ k) =
      e.conjContinuousAlgEquiv (∑ k ∈ Finset.range n, T ^ k) := by
    simp [map_sum, map_pow]
  rw [hsum]
  have hconj_norm : ‖e.conjContinuousAlgEquiv (∑ k ∈ Finset.range n, T ^ k)‖ ≤
      K * ‖∑ k ∈ Finset.range n, T ^ k‖ := by
    have heq : e.conjContinuousAlgEquiv (∑ k ∈ Finset.range n, T ^ k) =
        e.toContinuousLinearMap.comp
          ((∑ k ∈ Finset.range n, T ^ k).comp e.symm.toContinuousLinearMap) := rfl
    rw [heq]
    have h1 := ContinuousLinearMap.opNorm_comp_le e.toContinuousLinearMap
      ((∑ k ∈ Finset.range n, T ^ k).comp e.symm.toContinuousLinearMap)
    have h2 := ContinuousLinearMap.opNorm_comp_le (∑ k ∈ Finset.range n, T ^ k)
      e.symm.toContinuousLinearMap
    calc ‖e.toContinuousLinearMap.comp
            ((∑ k ∈ Finset.range n, T ^ k).comp e.symm.toContinuousLinearMap)‖
        ≤ ‖e.toContinuousLinearMap‖ *
            (‖∑ k ∈ Finset.range n, T ^ k‖ * ‖e.symm.toContinuousLinearMap‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ = (‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖) *
            ‖∑ k ∈ Finset.range n, T ^ k‖ := by ring
      _ ≤ K * ‖∑ k ∈ Finset.range n, T ^ k‖ :=
          mul_le_mul_of_nonneg_right hK (norm_nonneg _)
  have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  calc (n : ℝ)⁻¹ * ‖e.conjContinuousAlgEquiv (∑ k ∈ Finset.range n, T ^ k)‖
      ≤ (n : ℝ)⁻¹ * (K * ‖∑ k ∈ Finset.range n, T ^ k‖) :=
        mul_le_mul_of_nonneg_left hconj_norm hn0
    _ = K * ((n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, T ^ k‖) := by ring
    _ ≤ K * C := mul_le_mul_of_nonneg_left (hbound n hn) (zero_le_one.trans hK1)

/-- `IsDiscreteKreissBounded` is preserved under conjugation by `e : X ≃L[ℂ] Y`. -/
theorem IsDiscreteKreissBounded.conj {T : X →L[ℂ] X} (h : IsDiscreteKreissBounded T)
    (e : X ≃L[ℂ] Y) : IsDiscreteKreissBounded (e.conjContinuousAlgEquiv T) := by
  rcases h with ⟨C, hC, hmem, hbound⟩
  obtain ⟨K, hK1, hK⟩ := opNorm_bound_equiv e
  set Φ := e.conjContinuousAlgEquiv
  refine ⟨K * C, mul_pos (zero_lt_one.trans_le hK1) hC, fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
  · have hu : IsUnit (algebraMap ℂ (X →L[ℂ] X) lam - T) := hmem lam hlam
    have hmap : Φ (algebraMap ℂ (X →L[ℂ] X) lam - T) =
        algebraMap ℂ (Y →L[ℂ] Y) lam - Φ T := by
      rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
        Algebra.algebraMap_eq_smul_one]
    rw [spectrum.mem_resolventSet_iff, ← hmap]
    exact hu.map Φ.toAlgHom.toMonoidHom
  · have hu : IsUnit (algebraMap ℂ (X →L[ℂ] X) lam - T) := hmem lam hlam
    have hmap : Φ (algebraMap ℂ (X →L[ℂ] X) lam - T) =
        algebraMap ℂ (Y →L[ℂ] Y) lam - Φ T := by
      rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
        Algebra.algebraMap_eq_smul_one]
    have hmul : (algebraMap ℂ (Y →L[ℂ] Y) lam - Φ T) * Φ (resolvent T lam) = 1 := by
      have h1 : (algebraMap ℂ (X →L[ℂ] X) lam - T) * resolvent T lam = 1 := by
        rw [spectrum.resolvent_eq hu]
        exact hu.mul_val_inv
      rw [← hmap, ← map_mul, h1, map_one]
    have hmul' : Φ (resolvent T lam) * (algebraMap ℂ (Y →L[ℂ] Y) lam - Φ T) = 1 := by
      have h1 : resolvent T lam * (algebraMap ℂ (X →L[ℂ] X) lam - T) = 1 := by
        rw [spectrum.resolvent_eq hu]
        exact hu.val_inv_mul
      rw [← hmap, ← map_mul, h1, map_one]
    have hres_eq : resolvent (Φ T) lam = Φ (resolvent T lam) := by
      have hu' : lam ∈ resolventSet ℂ (Φ T) :=
        spectrum.mem_resolventSet_of_left_right_inverse hmul hmul'
      have hisu : IsUnit (algebraMap ℂ (Y →L[ℂ] Y) lam - Φ T) := hu'
      calc resolvent (Φ T) lam
          = resolvent (Φ T) lam * 1 := (mul_one _).symm
        _ = resolvent (Φ T) lam *
              ((algebraMap ℂ (Y →L[ℂ] Y) lam - Φ T) * Φ (resolvent T lam)) := by rw [hmul]
        _ = (resolvent (Φ T) lam * (algebraMap ℂ (Y →L[ℂ] Y) lam - Φ T)) *
              Φ (resolvent T lam) := (mul_assoc _ _ _).symm
        _ = 1 * Φ (resolvent T lam) := by
              rw [spectrum.resolvent_eq hu']
              exact congrArg (· * Φ (resolvent T lam)) hisu.val_inv_mul
        _ = Φ (resolvent T lam) := one_mul _
    rw [hres_eq]
    exact (norm_conj_le_of_bound e (resolvent T lam) hK).trans
      ((mul_le_mul_of_nonneg_left (hbound lam hlam) (zero_le_one.trans hK1)).trans_eq
        (mul_div_assoc K C _).symm)

private lemma similar_mem_cone_iff {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] (S : StronglyContinuousSemigroup A) (e : B ≃L[ℂ] A)
    {CA : Set A} {CB : Set B} (hcone : ∀ a : A, e.symm a ∈ CB ↔ a ∈ CA) (t : ℝ≥0) :
    (∀ ⦃a : A⦄, a ∈ CA → S t a ∈ CA) ↔
      (∀ ⦃b : B⦄, b ∈ CB → S.similar (e.symm.restrictScalars' ℝ) t b ∈ CB) := by
  have happly : ∀ b : B, S.similar (e.symm.restrictScalars' ℝ) t b = e.symm (S t (e b)) := by
    intro b
    rw [StronglyContinuousSemigroup.similar_apply_apply]
    simp only [ContinuousLinearEquiv.coe_restrictScalars',
      ContinuousLinearEquiv.coe_restrictScalars'_symm, ContinuousLinearEquiv.symm_symm]
  constructor
  · intro h b hb
    rw [happly, hcone]
    have hb' : e.symm (e b) ∈ CB := by rwa [e.symm_apply_apply]
    exact h ((hcone (e b)).mp hb')
  · intro h a ha
    have hb := h ((hcone a).mpr ha)
    rwa [happly, e.apply_symm_apply, hcone] at hb

/-- Equivalence between `IsLpPositiveSemigroup S` and `IsPositiveSemigroup` of the transported
semigroup on `TauCeti.Complexification (Lp ℝ p μ)`. -/
theorem isLpPositiveSemigroup_iff_similar {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] (S : StronglyContinuousSemigroup (Lp ℂ p μ)) :
    IsLpPositiveSemigroup S ↔
      IsPositiveSemigroup
        (S.similar ((MeasureTheory.Lp.complexificationEquiv p μ).symm.restrictScalars' ℝ)) := by
  rw [isLpPositiveSemigroup_iff, isPositiveSemigroup_iff]
  exact forall_congr' fun t ↦
    similar_mem_cone_iff S (MeasureTheory.Lp.complexificationEquiv p μ)
      (CA := {f | ∀ᵐ ω ∂μ, (f ω).im = 0 ∧ 0 ≤ (f ω).re})
      MeasureTheory.Lp.symm_mem_nonnegCone_iff_ae t

/-- Equivalence between `IsLpIndividuallyEventuallyPositive S` and
`IsIndividuallyEventuallyPositive` of the transported semigroup on
`TauCeti.Complexification (Lp ℝ p μ)`. -/
theorem isLpIndividuallyEventuallyPositive_iff_similar {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] (S : StronglyContinuousSemigroup (Lp ℂ p μ)) :
    IsLpIndividuallyEventuallyPositive S ↔
      IsIndividuallyEventuallyPositive
        (S.similar ((MeasureTheory.Lp.complexificationEquiv p μ).symm.restrictScalars' ℝ)) := by
  set e := MeasureTheory.Lp.complexificationEquiv p μ
  have happly : ∀ (t : ℝ≥0) (z : TauCeti.Complexification (Lp ℝ p μ)),
      S.similar (e.symm.restrictScalars' ℝ) t z = e.symm (S t (e z)) := fun t z ↦ by
    rw [StronglyContinuousSemigroup.similar_apply_apply]
    simp only [ContinuousLinearEquiv.coe_restrictScalars',
      ContinuousLinearEquiv.coe_restrictScalars'_symm, ContinuousLinearEquiv.symm_symm]
  rw [isLpIndividuallyEventuallyPositive_iff, isIndividuallyEventuallyPositive_iff]
  refine ⟨fun h z hz ↦ ?_, fun h f hf ↦ ?_⟩
  · have hz' : e.symm (e z) ∈ BanachLattice.nonnegCone (Lp ℝ p μ) := by
      rwa [e.symm_apply_apply]
    have hf : ∀ᵐ ω ∂μ, (e z ω).im = 0 ∧ 0 ≤ (e z ω).re :=
      (MeasureTheory.Lp.symm_mem_nonnegCone_iff_ae (e z)).mp hz'
    obtain ⟨t₀, ht₀⟩ := h (e z) hf
    exact ⟨t₀, fun t ht ↦ (happly t z).symm ▸
      (MeasureTheory.Lp.symm_mem_nonnegCone_iff_ae _).mpr (ht₀ t ht)⟩
  · obtain ⟨t₀, ht₀⟩ := h (e.symm f) ((MeasureTheory.Lp.symm_mem_nonnegCone_iff_ae f).mpr hf)
    refine ⟨t₀, fun t ht ↦ ?_⟩
    have hSt := ht₀ t ht
    rwa [happly t (e.symm f), e.apply_symm_apply,
      MeasureTheory.Lp.symm_mem_nonnegCone_iff_ae] at hSt

/-- Equivalence between `IsLpUniformlyEventuallyPositive S` and `IsUniformlyEventuallyPositive`
of the transported semigroup on `TauCeti.Complexification (Lp ℝ p μ)`. -/
theorem isLpUniformlyEventuallyPositive_iff_similar {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] (S : StronglyContinuousSemigroup (Lp ℂ p μ)) :
    IsLpUniformlyEventuallyPositive S ↔
      IsUniformlyEventuallyPositive
        (S.similar ((MeasureTheory.Lp.complexificationEquiv p μ).symm.restrictScalars' ℝ)) := by
  rw [isLpUniformlyEventuallyPositive_iff, isUniformlyEventuallyPositive_iff]
  exact exists_congr fun _ ↦ forall_congr' fun t ↦ imp_congr_right fun _ ↦
    similar_mem_cone_iff S (MeasureTheory.Lp.complexificationEquiv p μ)
      (CA := {f | ∀ᵐ ω ∂μ, (f ω).im = 0 ∧ 0 ≤ (f ω).re})
      MeasureTheory.Lp.symm_mem_nonnegCone_iff_ae t

/-- Equivalence between `IsLpDiscreteIndividuallyEventuallyPositive T` and
`IsDiscreteIndividuallyEventuallyPositive` of the conjugated operator on
`TauCeti.Complexification (Lp ℝ p μ)`. -/
theorem isLpDiscreteIndividuallyEventuallyPositive_iff_conj {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : Lp ℂ p μ →L[ℂ] Lp ℂ p μ) :
    IsLpDiscreteIndividuallyEventuallyPositive T ↔
      IsDiscreteIndividuallyEventuallyPositive
        ((MeasureTheory.Lp.complexificationEquiv p μ).symm.conjContinuousAlgEquiv T) := by
  set e := MeasureTheory.Lp.complexificationEquiv p μ
  have hpow : ∀ (n : ℕ) (z : TauCeti.Complexification (Lp ℝ p μ)),
      ((e.symm.conjContinuousAlgEquiv T) ^ n) z = e.symm ((T ^ n) (e z)) := fun n z ↦ by
    rw [← map_pow]
    exact e.symm.conjContinuousAlgEquiv_apply_apply (T ^ n) z
  rw [isLpDiscreteIndividuallyEventuallyPositive_iff, isDiscreteIndividuallyEventuallyPositive_iff]
  refine ⟨fun h z hz ↦ ?_, fun h f hf ↦ ?_⟩
  · have hz' : e.symm (e z) ∈ BanachLattice.nonnegCone (Lp ℝ p μ) := by rwa [e.symm_apply_apply]
    obtain ⟨n₀, hn₀⟩ := h (e z) ((MeasureTheory.Lp.symm_mem_nonnegCone_iff_ae (e z)).mp hz')
    exact ⟨n₀, fun n hn ↦ (hpow n z).symm ▸
      (MeasureTheory.Lp.symm_mem_nonnegCone_iff_ae _).mpr (hn₀ n hn)⟩
  · obtain ⟨n₀, hn₀⟩ := h (e.symm f) ((MeasureTheory.Lp.symm_mem_nonnegCone_iff_ae f).mpr hf)
    refine ⟨n₀, fun n hn ↦ ?_⟩
    have hTn := hn₀ n hn
    rwa [hpow n (e.symm f), e.apply_symm_apply,
      MeasureTheory.Lp.symm_mem_nonnegCone_iff_ae] at hTn

/-- Equivalence between `IsLpDiscreteUniformlyEventuallyPositive T` and
`IsDiscreteUniformlyEventuallyPositive` of the conjugated operator on
`TauCeti.Complexification (Lp ℝ p μ)`. -/
theorem isLpDiscreteUniformlyEventuallyPositive_iff_conj {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : Lp ℂ p μ →L[ℂ] Lp ℂ p μ) :
    IsLpDiscreteUniformlyEventuallyPositive T ↔
      IsDiscreteUniformlyEventuallyPositive
        ((MeasureTheory.Lp.complexificationEquiv p μ).symm.conjContinuousAlgEquiv T) := by
  set e := MeasureTheory.Lp.complexificationEquiv p μ
  rw [isLpDiscreteUniformlyEventuallyPositive_iff, isDiscreteUniformlyEventuallyPositive_iff]
  refine exists_congr fun _ ↦ forall_congr' fun n ↦ imp_congr_right fun _ ↦
    ⟨fun h z hz ↦ ?_, fun h f hf ↦ ?_⟩
  · have hpow : ((e.symm.conjContinuousAlgEquiv T) ^ n) z = e.symm ((T ^ n) (e z)) := by
      rw [← map_pow]
      exact e.symm.conjContinuousAlgEquiv_apply_apply (T ^ n) z
    rw [hpow, MeasureTheory.Lp.symm_mem_nonnegCone_iff_ae]
    have hz' : e.symm (e z) ∈ BanachLattice.nonnegCone (Lp ℝ p μ) := by
      rwa [e.symm_apply_apply]
    exact h ((MeasureTheory.Lp.symm_mem_nonnegCone_iff_ae (e z)).mp hz')
  · have hpow : ((e.symm.conjContinuousAlgEquiv T) ^ n) (e.symm f) = e.symm ((T ^ n) f) := by
      rw [← map_pow, e.symm.conjContinuousAlgEquiv_apply_apply, ContinuousLinearEquiv.symm_symm,
        e.apply_symm_apply]
    have hTn := h ((MeasureTheory.Lp.symm_mem_nonnegCone_iff_ae f).mpr hf)
    rwa [hpow, MeasureTheory.Lp.symm_mem_nonnegCone_iff_ae] at hTn

/-- Equivalence between `IsContinuousMapUniformlyEventuallyPositive S` and
`IsUniformlyEventuallyPositive` of the transported semigroup on
`TauCeti.Complexification C(K, ℝ)`. -/
theorem isContinuousMapUniformlyEventuallyPositive_iff_similar {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (S : StronglyContinuousSemigroup C(K, ℂ)) :
    IsContinuousMapUniformlyEventuallyPositive S ↔
      IsUniformlyEventuallyPositive
        (S.similar
          ((ContinuousMap.complexificationEquiv K).toContinuousLinearEquiv.symm.restrictScalars'
            ℝ)) := by
  rw [isContinuousMapUniformlyEventuallyPositive_iff, isUniformlyEventuallyPositive_iff]
  exact exists_congr fun _ ↦ forall_congr' fun t ↦ imp_congr_right fun _ ↦
    similar_mem_cone_iff S (ContinuousMap.complexificationEquiv K).toContinuousLinearEquiv
      (CA := {f | ∀ x : K, (f x).im = 0 ∧ 0 ≤ (f x).re})
      (fun f ↦ ContinuousMap.symm_mem_nonnegCone_iff f) t

end SimilarityTransport

end Papers.arxiv_2207_08443

end
