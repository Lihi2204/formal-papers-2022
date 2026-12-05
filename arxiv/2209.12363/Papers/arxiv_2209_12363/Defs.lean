module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram de Piro, "Equilibria in
   Electrochemistry and Maximal Rates of Reaction", arXiv:2209.12363,
   https://arxiv.org/abs/2209.12363. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Thermodynamic, Electrochemical, and Reaction-Path Definitions

Definitions and foundational API lemmas inside `Papers.arxiv_2209_12363`, matching Definitions
`\label{constants}`, and Remark `\label{zero}`
of Tristram de Piro, *Equilibria in Electrochemistry and Maximal Rates of Reaction*
(`arXiv:2209.12363`).

## Main declarations

* `gibbsEnergy`, `enthalpy`, `stdGibbsEnergy`, `chemPotential`, `extentDeriv`, `stdGibbsChange`:
  Gibbs free energy $G = U + PV - TS$, enthalpy $H = U + PV$, standard-pressure Gibbs energy
  $G^\circ$, chemical potentials $\mu_i$, extent derivative $(\partial G / \partial \xi)_{T,P}$,
  and standard Gibbs energy of reaction $\Delta G^\circ$.
* `moleCount`, `moleFraction`, `molality`, `activityQuotient`, `solventActivityQuotient`,
  `idealChemPotential`: composition variables and activity quotients $Q, W, Z$.
* `electrostaticEnergy`, `electrochemInternalEnergy`: electrostatic potential energy
  $U_{el} = \sum_j \phi_j F z_j n_j$ and total internal energy $U_{chem} + U_{el}$.
* `IsChemicalEquilibrium`, `levelSetC`, `levelSetD`, `chemEqLocus`: chemical equilibrium and
  level curves $C_c$, $D_c$, $D$.
* `IsFeasiblePath`, `IsChemicalEquilibriumPath`, `IsQuasiChemicalEquilibriumPath`,
  `IsDynamicEquilibriumPath`, `IsStraightLineFeasiblePath`, `IsSimpleDynamicEquilibriumPoint`:
  feasible chemical paths and equilibrium path classes on $\mathbb{R}_{>0}^{2+c}$.
* `solventMoleFraction`, `solventSelfFraction`, `IsSolventFeasiblePath`,
  `IsSolventDynamicEquilibriumPath`: fixed-solvent paths with $c$ solutes and non-reacting
  solvent $n_0 > 0$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2209_12363

section EnergyPotentials

variable {ι : Type*}

/-- Gibbs free energy $G(T, P, n) = U(T, P, n) + P \cdot V(T, P, n) - T \cdot S(T, P, n)$. -/
def gibbsEnergy (U V S : ℝ × ℝ × (ι → ℝ) → ℝ) (p : ℝ × ℝ × (ι → ℝ)) : ℝ :=
  U p + p.2.1 * V p - p.1 * S p

theorem gibbsEnergy_def (U V S : ℝ × ℝ × (ι → ℝ) → ℝ) (p : ℝ × ℝ × (ι → ℝ)) :
    gibbsEnergy U V S p = U p + p.2.1 * V p - p.1 * S p :=
  rfl

@[simp, grind =]
theorem gibbsEnergy_apply (U V S : ℝ × ℝ × (ι → ℝ) → ℝ) (T P : ℝ) (n : ι → ℝ) :
    gibbsEnergy U V S (T, P, n) = U (T, P, n) + P * V (T, P, n) - T * S (T, P, n) :=
  rfl

/-- Enthalpy $H(T, P, n) = U(T, P, n) + P \cdot V(T, P, n)$. -/
def enthalpy (U V : ℝ × ℝ × (ι → ℝ) → ℝ) (p : ℝ × ℝ × (ι → ℝ)) : ℝ :=
  U p + p.2.1 * V p

theorem enthalpy_def (U V : ℝ × ℝ × (ι → ℝ) → ℝ) (p : ℝ × ℝ × (ι → ℝ)) :
    enthalpy U V p = U p + p.2.1 * V p :=
  rfl

@[simp, grind =]
theorem enthalpy_apply (U V : ℝ × ℝ × (ι → ℝ) → ℝ) (T P : ℝ) (n : ι → ℝ) :
    enthalpy U V (T, P, n) = U (T, P, n) + P * V (T, P, n) :=
  rfl

/-- Thermodynamic identity $H = G + T S$. -/
theorem gibbsEnergy_add_mul_entropy (U V S : ℝ × ℝ × (ι → ℝ) → ℝ)
    (T P : ℝ) (n : ι → ℝ) :
    gibbsEnergy U V S (T, P, n) + T * S (T, P, n) = enthalpy U V (T, P, n) := by
  simp [gibbsEnergy, enthalpy]

/-- Standard-pressure Gibbs free energy $G^\circ(T, n) = G(T, P^\circ, n)$. -/
def stdGibbsEnergy (G : ℝ × ℝ × (ι → ℝ) → ℝ) (P₀ T : ℝ) (n : ι → ℝ) : ℝ :=
  G (T, P₀, n)

theorem stdGibbsEnergy_def (G : ℝ × ℝ × (ι → ℝ) → ℝ) (P₀ T : ℝ) (n : ι → ℝ) :
    stdGibbsEnergy G P₀ T n = G (T, P₀, n) :=
  rfl

/-- Chemical potential $\mu_i(T, P, n) = (\partial G / \partial n_i)_{T,P,n'}$. -/
noncomputable def chemPotential [DecidableEq ι] (G : ℝ × ℝ × (ι → ℝ) → ℝ) (i : ι)
    (p : ℝ × ℝ × (ι → ℝ)) : ℝ :=
  deriv (fun x ↦ G (p.1, p.2.1, Function.update p.2.2 i x)) (p.2.2 i)

theorem chemPotential_def [DecidableEq ι] (G : ℝ × ℝ × (ι → ℝ) → ℝ) (i : ι)
    (p : ℝ × ℝ × (ι → ℝ)) :
    chemPotential G i p = deriv (fun x ↦ G (p.1, p.2.1, Function.update p.2.2 i x)) (p.2.2 i) :=
  rfl

/-- Reaction extent derivative $(\partial G / \partial \xi)_{T,P}$ evaluated at extent $\xi$
starting from initial composition $n_0$ along stoichiometric vector $\nu$. -/
noncomputable def extentDeriv (G : ℝ × ℝ × (ι → ℝ) → ℝ) (ν : ι → ℝ)
    (T P : ℝ) (n₀ : ι → ℝ) (ξ : ℝ) : ℝ :=
  deriv (fun t ↦ G (T, P, fun i ↦ n₀ i + t * ν i)) ξ

theorem extentDeriv_def (G : ℝ × ℝ × (ι → ℝ) → ℝ) (ν : ι → ℝ)
    (T P : ℝ) (n₀ : ι → ℝ) (ξ : ℝ) :
    extentDeriv G ν T P n₀ ξ = deriv (fun t ↦ G (T, P, fun i ↦ n₀ i + t * ν i)) ξ :=
  rfl

/-- Standard Gibbs energy change $\Delta G^\circ(T)$ for $1$ mole of reaction at standard pressure
$P^\circ$, expressed as $\int_0^1 (\partial G / \partial \xi)_{T, P^\circ}\,d\xi$. -/
noncomputable def stdGibbsChange (G : ℝ × ℝ × (ι → ℝ) → ℝ) (ν : ι → ℝ)
    (P₀ T : ℝ) (n₀ : ι → ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..1, extentDeriv G ν T P₀ n₀ ξ

theorem stdGibbsChange_def (G : ℝ × ℝ × (ι → ℝ) → ℝ) (ν : ι → ℝ)
    (P₀ T : ℝ) (n₀ : ι → ℝ) :
    stdGibbsChange G ν P₀ T n₀ = ∫ ξ in (0 : ℝ)..1, extentDeriv G ν T P₀ n₀ ξ :=
  rfl

/-- Total molar amount $n = \sum_{i} n_i$. -/
def moleCount [Fintype ι] (n : ι → ℝ) : ℝ := ∑ i : ι, n i

theorem moleCount_def [Fintype ι] (n : ι → ℝ) : moleCount n = ∑ i : ι, n i := rfl

@[simp, grind =]
theorem moleCount_smul [Fintype ι] (t : ℝ) (n : ι → ℝ) :
    moleCount (t • n) = t * moleCount n := by
  simp [moleCount, Finset.mul_sum]

/-- Total molar amount is positive when at least one species is present in positive quantity and
all species are positive. -/
theorem moleCount_pos [Fintype ι] [Nonempty ι] {n : ι → ℝ} (hn : ∀ i, 0 < n i) :
    0 < moleCount n :=
  Finset.sum_pos (fun i _ ↦ hn i) Finset.univ_nonempty

/-- Mole fraction $x_i = n_i / \sum_{j} n_j$. -/
noncomputable def moleFraction [Fintype ι] (n : ι → ℝ) (i : ι) : ℝ :=
  n i / moleCount n

theorem moleFraction_def [Fintype ι] (n : ι → ℝ) (i : ι) :
    moleFraction n i = n i / moleCount n :=
  rfl

/-- Positivity of mole fractions when all molar amounts are positive. -/
theorem moleFraction_pos [Fintype ι] [Nonempty ι] {n : ι → ℝ} (hn : ∀ i, 0 < n i) (i : ι) :
    0 < moleFraction n i :=
  div_pos (hn i) (moleCount_pos hn)

/-- Mole fractions sum to $1$ whenever the total molar amount is nonzero. -/
@[simp]
theorem sum_moleFraction_eq_one [Fintype ι] {n : ι → ℝ} (hpos : moleCount n ≠ 0) :
    ∑ i : ι, moleFraction n i = 1 := by
  simp only [moleFraction_def, ← Finset.sum_div, moleCount_def]
  exact div_self hpos

/-- Mole fractions are invariant under nonzero rescaling of molar amounts. -/
@[simp]
theorem moleFraction_smul [Fintype ι] {t : ℝ} (ht : t ≠ 0) (n : ι → ℝ) (i : ι) :
    moleFraction (t • n) i = moleFraction n i := by
  simp [moleFraction_def, mul_div_mul_left _ _ ht]

/-- Molality $m_i = n_i / w_1$ with solvent mass $w_1 > 0$. -/
noncomputable def molality (n : ι → ℝ) (w₁ : ℝ) (i : ι) : ℝ :=
  n i / w₁

theorem molality_def (n : ι → ℝ) (w₁ : ℝ) (i : ι) :
    molality n w₁ i = n i / w₁ :=
  rfl

/-- Reaction activity quotient $Q = \prod_{i} a_i^{\nu_i}$. -/
noncomputable def activityQuotient [Fintype ι] (a ν : ι → ℝ) : ℝ :=
  ∏ i : ι, (a i) ^ (ν i)

theorem activityQuotient_def [Fintype ι] (a ν : ι → ℝ) :
    activityQuotient a ν = ∏ i : ι, (a i) ^ (ν i) :=
  rfl

/-- Positivity of the activity quotient for strictly positive activities. -/
theorem activityQuotient_pos [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) (ν : ι → ℝ) :
    0 < activityQuotient a ν :=
  Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (ha i) (ν i)

/-- The activity quotient equals $1$ when every species has unit activity. -/
@[simp]
theorem activityQuotient_one [Fintype ι] (ν : ι → ℝ) :
    activityQuotient (fun _ ↦ (1 : ℝ)) ν = 1 := by
  simp [activityQuotient_def]

/-- Logarithm of the activity quotient for strictly positive activities. -/
theorem log_activityQuotient [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) (ν : ι → ℝ) :
    Real.log (activityQuotient a ν) = ∑ i : ι, ν i * Real.log (a i) := by
  rw [activityQuotient_def, Real.log_prod]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Real.log_rpow (ha i) (ν i)
  · intro i _
    exact (Real.rpow_pos_of_pos (ha i) (ν i)).ne'

/-- Idealized chemical potential $\mu_i = \mu_i^\circ + R T \ln(a_i)$. -/
noncomputable def idealChemPotential (μ₀ R T a : ℝ) : ℝ :=
  μ₀ + R * T * Real.log a

theorem idealChemPotential_def (μ₀ R T a : ℝ) :
    idealChemPotential μ₀ R T a = μ₀ + R * T * Real.log a :=
  rfl

@[simp]
theorem idealChemPotential_one (μ₀ R T : ℝ) :
    idealChemPotential μ₀ R T 1 = μ₀ := by
  simp [idealChemPotential_def]

/-- No-solvent-interaction activity quotient $Q = a_0 \prod_{i} a_i^{\nu_i}$. -/
noncomputable def solventActivityQuotient [Fintype ι] (a₀ : ℝ) (a ν : ι → ℝ) : ℝ :=
  a₀ * activityQuotient a ν

theorem solventActivityQuotient_def [Fintype ι] (a₀ : ℝ) (a ν : ι → ℝ) :
    solventActivityQuotient a₀ a ν = a₀ * activityQuotient a ν :=
  rfl

/-- Positivity of `solventActivityQuotient` when $a_0 > 0$ and every $a_i > 0$. -/
theorem solventActivityQuotient_pos [Fintype ι] {a₀ : ℝ} (ha₀ : 0 < a₀) {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (ν : ι → ℝ) :
    0 < solventActivityQuotient a₀ a ν :=
  mul_pos ha₀ (activityQuotient_pos ha ν)

end EnergyPotentials

section ElectrochemistryDefs

variable {ι' ι : Type*}

/-- Electrostatic potential energy $U_{el} = \sum_{j} \phi_j F z_j n_j$ of charged species
indexed by `ι'` within a combined species vector `ι' ⊕ ι → ℝ`. -/
def electrostaticEnergy [Fintype ι'] (φ : ι' → ℝ) (F : ℝ) (z : ι' → ℝ)
    (n : ι' ⊕ ι → ℝ) : ℝ :=
  ∑ j : ι', φ j * F * z j * n (Sum.inl j)

theorem electrostaticEnergy_def [Fintype ι'] (φ : ι' → ℝ) (F : ℝ) (z : ι' → ℝ)
    (n : ι' ⊕ ι → ℝ) :
    electrostaticEnergy φ F z n = ∑ j : ι', φ j * F * z j * n (Sum.inl j) :=
  rfl

/-- Total internal energy $U = U_{chem} + U_{el}$ combining chemical internal energy and
electrostatic energy on `ℝ × ℝ × (ι' ⊕ ι → ℝ)`. -/
def electrochemInternalEnergy [Fintype ι'] (Uchem : ℝ × ℝ × (ι' ⊕ ι → ℝ) → ℝ)
    (φ : ι' → ℝ) (F : ℝ) (z : ι' → ℝ) (p : ℝ × ℝ × (ι' ⊕ ι → ℝ)) : ℝ :=
  Uchem p + electrostaticEnergy φ F z p.2.2

theorem electrochemInternalEnergy_def [Fintype ι'] (Uchem : ℝ × ℝ × (ι' ⊕ ι → ℝ) → ℝ)
    (φ : ι' → ℝ) (F : ℝ) (z : ι' → ℝ) (p : ℝ × ℝ × (ι' ⊕ ι → ℝ)) :
    electrochemInternalEnergy Uchem φ F z p = Uchem p + electrostaticEnergy φ F z p.2.2 :=
  rfl

/-- Total electrochemical Gibbs energy decomposes as $G_{chem} + U_{el}$. -/
@[simp, grind =]
theorem gibbsEnergy_electrochemInternalEnergy [Fintype ι']
    (Uchem V S : ℝ × ℝ × (ι' ⊕ ι → ℝ) → ℝ) (φ : ι' → ℝ) (F : ℝ) (z : ι' → ℝ)
    (p : ℝ × ℝ × (ι' ⊕ ι → ℝ)) :
    gibbsEnergy (electrochemInternalEnergy Uchem φ F z) V S p =
      gibbsEnergy Uchem V S p + electrostaticEnergy φ F z p.2.2 := by
  simp [gibbsEnergy, electrochemInternalEnergy]
  ring

end ElectrochemistryDefs

section EquilibriumAndPaths

variable {ι : Type*}

/-- Chemical (or electrical-chemical) equilibrium condition $(\partial G / \partial \xi)_{T,P} = 0$
at state $(T, P)$. -/
def IsChemicalEquilibrium (dGdξ : ℝ → ℝ → ℝ) (T P : ℝ) : Prop :=
  dGdξ T P = 0

theorem isChemicalEquilibrium_def (dGdξ : ℝ → ℝ → ℝ) (T P : ℝ) :
    IsChemicalEquilibrium dGdξ T P ↔ dGdξ T P = 0 :=
  Iff.rfl

/-- Level set $C_c = \{(T, P) \mid Q(T, P) = c\}$ of the activity quotient. -/
def levelSetC (Q : ℝ → ℝ → ℝ) (f : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | Q p.1 p.2 = f}

@[simp, grind =]
theorem mem_levelSetC {Q : ℝ → ℝ → ℝ} {f : ℝ} {p : ℝ × ℝ} :
    p ∈ levelSetC Q f ↔ Q p.1 p.2 = f :=
  Iff.rfl

/-- Level set $D_c = \{(T, P) \mid (\partial G / \partial \xi)_{T, P} = c\}$. -/
def levelSetD (dGdξ : ℝ → ℝ → ℝ) (f : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | dGdξ p.1 p.2 = f}

@[simp, grind =]
theorem mem_levelSetD {dGdξ : ℝ → ℝ → ℝ} {f : ℝ} {p : ℝ × ℝ} :
    p ∈ levelSetD dGdξ f ↔ dGdξ p.1 p.2 = f :=
  Iff.rfl

/-- Chemical equilibrium locus $D = D_0$. -/
def chemEqLocus (dGdξ : ℝ → ℝ → ℝ) : Set (ℝ × ℝ) :=
  levelSetD dGdξ 0

@[simp, grind =]
theorem mem_chemEqLocus {dGdξ : ℝ → ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ chemEqLocus dGdξ ↔ IsChemicalEquilibrium dGdξ p.1 p.2 :=
  Iff.rfl

/-- Simple dynamic equilibrium point $(T, P)$ defined by $Q(T, P) = 1$. -/
def IsSimpleDynamicEquilibriumPoint (Q : ℝ → ℝ → ℝ) (T P : ℝ) : Prop :=
  Q T P = 1

theorem isSimpleDynamicEquilibriumPoint_def (Q : ℝ → ℝ → ℝ) (T P : ℝ) :
    IsSimpleDynamicEquilibriumPoint Q T P ↔ Q T P = 1 :=
  Iff.rfl

/-- Shared helper: a differentiable family `n : ℝ → ι → ℝ` on `[0, 1]` whose derivative within
`[0, 1]` is always a scalar multiple of `ν` evolves affine-linearly along `ν` with `ξ 0 = 0`. -/
private lemma exists_extent_of_derivWithin (ν : ι → ℝ) (n : ℝ → ι → ℝ)
    (hn : DifferentiableOn ℝ n (Set.Icc 0 1))
    (hrate : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ ξ' : ℝ, ∀ i, derivWithin (fun s ↦ n s i) (Set.Icc 0 1) t = ν i * ξ') :
    ∃ ξ : ℝ → ℝ, ξ 0 = 0 ∧ DifferentiableOn ℝ ξ (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, n t i = n 0 i + ξ t * ν i := by
  classical
  have const_of_zero : ∀ f : ℝ → ℝ, DifferentiableOn ℝ f (Set.Icc 0 1) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f 0 (Set.Icc 0 1) s) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = f 0 := by
    intro f hf hfd t ht
    refine (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero hf ?_ ht
      (left_mem_Icc.mpr zero_le_one)
    intro s hs
    rw [(hfd s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
    ext
    simp
  by_cases hzero : ∀ i, ν i = 0
  · refine ⟨fun _ ↦ 0, rfl, differentiableOn_const 0, fun t ht i ↦ ?_⟩
    rw [zero_mul, add_zero]
    refine const_of_zero (fun s ↦ n s i)
      (fun s hs ↦ (differentiableWithinAt_pi.mp (hn s hs)) i) (fun s hs ↦ ?_) t ht
    obtain ⟨ξ', hξ'⟩ := hrate s hs
    have hd : HasDerivWithinAt (fun u ↦ n u i)
        (derivWithin (fun u ↦ n u i) (Set.Icc 0 1) s) (Set.Icc 0 1) s :=
      ((differentiableWithinAt_pi.mp (hn s hs)) i).hasDerivWithinAt
    rwa [hξ' i, hzero i, zero_mul] at hd
  · push Not at hzero
    obtain ⟨i₀, hi₀⟩ := hzero
    let ξ : ℝ → ℝ := fun t ↦ (n t i₀ - n 0 i₀) / ν i₀
    have hd_i₀ : DifferentiableOn ℝ (fun s ↦ n s i₀) (Set.Icc 0 1) := fun s hs ↦
      (differentiableWithinAt_pi.mp (hn s hs)) i₀
    have hξd : DifferentiableOn ℝ ξ (Set.Icc 0 1) :=
      (hd_i₀.sub (differentiableOn_const _)).div_const (ν i₀)
    refine ⟨ξ, by simp [ξ], hξd, fun t ht i ↦ ?_⟩
    let g : ℝ → ℝ := fun s ↦ n s i - (n 0 i + ξ s * ν i)
    have hd_i : DifferentiableOn ℝ (fun s ↦ n s i) (Set.Icc 0 1) := fun s hs ↦
      (differentiableWithinAt_pi.mp (hn s hs)) i
    have hgd : DifferentiableOn ℝ g (Set.Icc 0 1) :=
      hd_i.sub ((differentiableOn_const _).add (hξd.mul_const (ν i)))
    have hconst : g t = g 0 := by
      refine const_of_zero g hgd (fun s hs ↦ ?_) t ht
      obtain ⟨ξ', hξ'⟩ := hrate s hs
      have hds_i : HasDerivWithinAt (fun u ↦ n u i) (ν i * ξ') (Set.Icc 0 1) s := by
        rw [← hξ' i]
        exact ((differentiableWithinAt_pi.mp (hn s hs)) i).hasDerivWithinAt
      have hds_i₀ : HasDerivWithinAt (fun u ↦ n u i₀) (ν i₀ * ξ') (Set.Icc 0 1) s := by
        rw [← hξ' i₀]
        exact (hd_i₀ s hs).hasDerivWithinAt
      have hds_ξ : HasDerivWithinAt ξ ξ' (Set.Icc 0 1) s := by
        have h1 : HasDerivWithinAt (fun u ↦ (n u i₀ - n 0 i₀) / ν i₀)
            ((ν i₀ * ξ' - 0) / ν i₀) (Set.Icc 0 1) s :=
          (hds_i₀.sub (hasDerivWithinAt_const s (Set.Icc 0 1) (n 0 i₀))).div_const (ν i₀)
        simpa [ξ, mul_div_cancel_left₀ _ hi₀] using h1
      have hdg := hds_i.sub
        ((hasDerivWithinAt_const s (Set.Icc (0 : ℝ) 1) (n 0 i)).add (hds_ξ.mul_const (ν i)))
      convert hdg using 1
      ring
    have hg0 : g 0 = 0 := by simp [g, ξ]
    linarith

/-- A feasible chemical path $\gamma : [0,1] \to \mathbb{R}_{>0}^{2+|\iota|}$ in coordinates
$(T, P, n)$: differentiable on $[0,1]$, strictly positive on $[0,1]$, with reaction-proportional
species rates $n_i'(t) = \nu_i \xi'(t)$ and ideal-solution activity quotient consistency
$Q(T(t), P(t)) = \prod_{i} x_i(t)^{\nu_i}$. -/
def IsFeasiblePath [Fintype ι] (ν : ι → ℝ) (Q : ℝ → ℝ → ℝ)
    (γ : ℝ → ℝ × ℝ × (ι → ℝ)) : Prop :=
  DifferentiableOn ℝ γ (Set.Icc 0 1) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (γ t).1 ∧ 0 < (γ t).2.1 ∧ ∀ i, 0 < (γ t).2.2 i) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ ξ' : ℝ,
    ∀ i, derivWithin (fun s ↦ (γ s).2.2 i) (Set.Icc 0 1) t = ν i * ξ') ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1,
    Q (γ t).1 (γ t).2.1 = activityQuotient (moleFraction (γ t).2.2) ν)

theorem isFeasiblePath_def [Fintype ι] (ν : ι → ℝ) (Q : ℝ → ℝ → ℝ)
    (γ : ℝ → ℝ × ℝ × (ι → ℝ)) :
    IsFeasiblePath ν Q γ ↔
      DifferentiableOn ℝ γ (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (γ t).1 ∧ 0 < (γ t).2.1 ∧ ∀ i, 0 < (γ t).2.2 i) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ ξ' : ℝ,
        ∀ i, derivWithin (fun s ↦ (γ s).2.2 i) (Set.Icc 0 1) t = ν i * ξ') ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        Q (γ t).1 (γ t).2.1 = activityQuotient (moleFraction (γ t).2.2) ν) :=
  Iff.rfl

/-- Equivalence between `∃ ξ', ∀ i, n_i'(t) = ν_i * ξ'` and `n_i'(t)/ν_i = n_j'(t)/ν_j` when
every stoichiometric coefficient is nonzero and `ι` is nonempty. -/
theorem exists_rate_eq_iff_div_eq [Nonempty ι] {ν : ι → ℝ} (hν : ∀ i, ν i ≠ 0)
    (r : ι → ℝ) :
    (∃ ξ' : ℝ, ∀ i, r i = ν i * ξ') ↔ ∀ i j, r i / ν i = r j / ν j := by
  constructor
  · rintro ⟨ξ', h⟩ i j
    rw [h i, h j, mul_div_cancel_left₀ _ (hν i), mul_div_cancel_left₀ _ (hν j)]
  · intro h
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨r i₀ / ν i₀, fun i ↦ ?_⟩
    rw [← h i i₀, mul_div_cancel₀ _ (hν i)]

section FeasibleFintype

variable [Fintype ι]

/-- On a feasible path, every species amount evolves affine-linearly in a single extent function
$\xi(t)$ with $\xi(0) = 0$. -/
theorem IsFeasiblePath.exists_extent {ν : ι → ℝ} {Q : ℝ → ℝ → ℝ}
    {γ : ℝ → ℝ × ℝ × (ι → ℝ)} (hγ : IsFeasiblePath ν Q γ) :
    ∃ ξ : ℝ → ℝ, ξ 0 = 0 ∧ DifferentiableOn ℝ ξ (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, (γ t).2.2 i = (γ 0).2.2 i + ξ t * ν i :=
  exists_extent_of_derivWithin ν (fun s ↦ (γ s).2.2)
    (fun s hs ↦ ((hγ.1 s hs).snd).snd) hγ.2.2.1

/-- A chemical equilibrium path: feasible path lying in the chemical equilibrium locus `D`. -/
def IsChemicalEquilibriumPath (dGdξ : ℝ → ℝ → ℝ) (ν : ι → ℝ) (Q : ℝ → ℝ → ℝ)
    (γ : ℝ → ℝ × ℝ × (ι → ℝ)) : Prop :=
  IsFeasiblePath ν Q γ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, IsChemicalEquilibrium dGdξ (γ t).1 (γ t).2.1

theorem isChemicalEquilibriumPath_def (dGdξ : ℝ → ℝ → ℝ) (ν : ι → ℝ) (Q : ℝ → ℝ → ℝ)
    (γ : ℝ → ℝ × ℝ × (ι → ℝ)) :
    IsChemicalEquilibriumPath dGdξ ν Q γ ↔
      IsFeasiblePath ν Q γ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, IsChemicalEquilibrium dGdξ (γ t).1 (γ t).2.1 :=
  Iff.rfl

/-- A quasi-chemical equilibrium path: feasible path along which `dGdξ` is constant. -/
def IsQuasiChemicalEquilibriumPath (dGdξ : ℝ → ℝ → ℝ) (ν : ι → ℝ) (Q : ℝ → ℝ → ℝ)
    (γ : ℝ → ℝ × ℝ × (ι → ℝ)) : Prop :=
  IsFeasiblePath ν Q γ ∧ ∃ f : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, dGdξ (γ t).1 (γ t).2.1 = f

theorem isQuasiChemicalEquilibriumPath_def (dGdξ : ℝ → ℝ → ℝ) (ν : ι → ℝ) (Q : ℝ → ℝ → ℝ)
    (γ : ℝ → ℝ × ℝ × (ι → ℝ)) :
    IsQuasiChemicalEquilibriumPath dGdξ ν Q γ ↔
      IsFeasiblePath ν Q γ ∧ ∃ f : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, dGdξ (γ t).1 (γ t).2.1 = f :=
  Iff.rfl

/-- A dynamic equilibrium path: feasible path with zero species formation rate `n_i'(t) = 0`. -/
def IsDynamicEquilibriumPath (ν : ι → ℝ) (Q : ℝ → ℝ → ℝ)
    (γ : ℝ → ℝ × ℝ × (ι → ℝ)) : Prop :=
  IsFeasiblePath ν Q γ ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, derivWithin (fun s ↦ (γ s).2.2 i) (Set.Icc 0 1) t = 0

theorem isDynamicEquilibriumPath_def (ν : ι → ℝ) (Q : ℝ → ℝ → ℝ)
    (γ : ℝ → ℝ × ℝ × (ι → ℝ)) :
    IsDynamicEquilibriumPath ν Q γ ↔
      IsFeasiblePath ν Q γ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, derivWithin (fun s ↦ (γ s).2.2 i) (Set.Icc 0 1) t = 0 :=
  Iff.rfl

/-- Along a dynamic equilibrium path, all species amounts remain constant on `[0, 1]`. -/
theorem IsDynamicEquilibriumPath.const_mole {ν : ι → ℝ} {Q : ℝ → ℝ → ℝ}
    {γ : ℝ → ℝ × ℝ × (ι → ℝ)} (hγ : IsDynamicEquilibriumPath ν Q γ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, (γ t).2.2 i = (γ 0).2.2 i := by
  intro t ht i
  have hd : DifferentiableOn ℝ (fun s ↦ (γ s).2.2 i) (Set.Icc 0 1) := fun s hs ↦
    (differentiableWithinAt_pi.mp (((hγ.1.1 s hs).snd).snd)) i
  refine (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero hd ?_ ht
    (left_mem_Icc.mpr zero_le_one)
  intro s hs
  have hfw : HasFDerivWithinAt (fun u ↦ (γ u).2.2 i)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (derivWithin (fun u ↦ (γ u).2.2 i) (Set.Icc 0 1) s))
      (Set.Icc 0 1) s :=
    ((hd s hs).hasDerivWithinAt).hasFDerivWithinAt
  rw [hfw.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs), hγ.2 s hs i]
  ext
  simp

/-- A straight-line feasible path from `(T, P₀)` to `(T, P₁)` at constant temperature `T`. -/
def IsStraightLineFeasiblePath (ν : ι → ℝ) (Q : ℝ → ℝ → ℝ) (P₀ T P₁ : ℝ)
    (γ : ℝ → ℝ × ℝ × (ι → ℝ)) : Prop :=
  IsFeasiblePath ν Q γ ∧
  (γ 0).1 = T ∧ (γ 0).2.1 = P₀ ∧
  (γ 1).1 = T ∧ (γ 1).2.1 = P₁ ∧
  ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).1 = T

theorem isStraightLineFeasiblePath_def (ν : ι → ℝ) (Q : ℝ → ℝ → ℝ) (P₀ T P₁ : ℝ)
    (γ : ℝ → ℝ × ℝ × (ι → ℝ)) :
    IsStraightLineFeasiblePath ν Q P₀ T P₁ γ ↔
      IsFeasiblePath ν Q γ ∧
      (γ 0).1 = T ∧ (γ 0).2.1 = P₀ ∧
      (γ 1).1 = T ∧ (γ 1).2.1 = P₁ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).1 = T :=
  Iff.rfl

/-- Solute mole fraction $x_i = n_i / (n_0 + \sum_{j} n_j)$ in the presence of fixed solvent
amount $n_0 > 0$. -/
noncomputable def solventMoleFraction (n₀ : ℝ) (n : ι → ℝ) (i : ι) : ℝ :=
  n i / (n₀ + moleCount n)

theorem solventMoleFraction_def (n₀ : ℝ) (n : ι → ℝ) (i : ι) :
    solventMoleFraction n₀ n i = n i / (n₀ + moleCount n) :=
  rfl

/-- Solvent mole fraction $x_0 = n_0 / (n_0 + \sum_{j} n_j)$. -/
noncomputable def solventSelfFraction (n₀ : ℝ) (n : ι → ℝ) : ℝ :=
  n₀ / (n₀ + moleCount n)

theorem solventSelfFraction_def (n₀ : ℝ) (n : ι → ℝ) :
    solventSelfFraction n₀ n = n₀ / (n₀ + moleCount n) :=
  rfl

/-- Positivity of solute mole fractions when `n₀ > 0` and `∀ i, n i > 0`. -/
theorem solventMoleFraction_pos {n₀ : ℝ} (hn₀ : 0 < n₀) {n : ι → ℝ}
    (hn : ∀ i, 0 < n i) (i : ι) :
    0 < solventMoleFraction n₀ n i :=
  div_pos (hn i) (add_pos_of_pos_of_nonneg hn₀ (Finset.sum_nonneg fun j _ ↦ (hn j).le))

/-- Positivity of the solvent mole fraction when `n₀ > 0` and `∀ i, n i > 0`. -/
theorem solventSelfFraction_pos {n₀ : ℝ} (hn₀ : 0 < n₀) {n : ι → ℝ}
    (hn : ∀ i, 0 < n i) :
    0 < solventSelfFraction n₀ n :=
  div_pos hn₀ (add_pos_of_pos_of_nonneg hn₀ (Finset.sum_nonneg fun j _ ↦ (hn j).le))

/-- Feasible path with a fixed non-reacting solvent amount `n₀ > 0` (Sections 5, 9, 10).
When `includeSolvent = true`, `Q(T, P) = x_0 \prod_{i} x_i^{\nu_i}`; when `false`,
`Q(T, P) = \prod_{i} x_i^{\nu_i}` (`W`). -/
def IsSolventFeasiblePath (includeSolvent : Bool) (ν : ι → ℝ) (Q : ℝ → ℝ → ℝ)
    (γ : ℝ → ℝ × ℝ × ℝ × (ι → ℝ)) : Prop :=
  DifferentiableOn ℝ γ (Set.Icc 0 1) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1,
    0 < (γ t).1 ∧ 0 < (γ t).2.1 ∧ 0 < (γ t).2.2.1 ∧ ∀ i, 0 < (γ t).2.2.2 i) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).2.2.1 = (γ 0).2.2.1) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ ξ' : ℝ,
    ∀ i, derivWithin (fun s ↦ (γ s).2.2.2 i) (Set.Icc 0 1) t = ν i * ξ') ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1,
    Q (γ t).1 (γ t).2.1 =
      (if includeSolvent then solventSelfFraction (γ t).2.2.1 (γ t).2.2.2 else 1) *
        activityQuotient (solventMoleFraction (γ t).2.2.1 (γ t).2.2.2) ν)

theorem isSolventFeasiblePath_def (includeSolvent : Bool) (ν : ι → ℝ) (Q : ℝ → ℝ → ℝ)
    (γ : ℝ → ℝ × ℝ × ℝ × (ι → ℝ)) :
    IsSolventFeasiblePath includeSolvent ν Q γ ↔
      DifferentiableOn ℝ γ (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        0 < (γ t).1 ∧ 0 < (γ t).2.1 ∧ 0 < (γ t).2.2.1 ∧ ∀ i, 0 < (γ t).2.2.2 i) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).2.2.1 = (γ 0).2.2.1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ ξ' : ℝ,
        ∀ i, derivWithin (fun s ↦ (γ s).2.2.2 i) (Set.Icc 0 1) t = ν i * ξ') ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        Q (γ t).1 (γ t).2.1 =
          (if includeSolvent then solventSelfFraction (γ t).2.2.1 (γ t).2.2.2 else 1) *
            activityQuotient (solventMoleFraction (γ t).2.2.1 (γ t).2.2.2) ν) :=
  Iff.rfl

/-- Dynamic equilibrium path in the fixed-solvent setting: solvent-feasible path along which all
solute rates vanish on `[0, 1]`. -/
def IsSolventDynamicEquilibriumPath (includeSolvent : Bool) (ν : ι → ℝ) (Q : ℝ → ℝ → ℝ)
    (γ : ℝ → ℝ × ℝ × ℝ × (ι → ℝ)) : Prop :=
  IsSolventFeasiblePath includeSolvent ν Q γ ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, derivWithin (fun s ↦ (γ s).2.2.2 i) (Set.Icc 0 1) t = 0

theorem isSolventDynamicEquilibriumPath_def (includeSolvent : Bool) (ν : ι → ℝ)
    (Q : ℝ → ℝ → ℝ) (γ : ℝ → ℝ × ℝ × ℝ × (ι → ℝ)) :
    IsSolventDynamicEquilibriumPath includeSolvent ν Q γ ↔
      IsSolventFeasiblePath includeSolvent ν Q γ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, derivWithin (fun s ↦ (γ s).2.2.2 i) (Set.Icc 0 1) t = 0 :=
  Iff.rfl

/-- Every fixed-solvent feasible path admits a single extent function $\xi(t)$ with $\xi(0) = 0$. -/
theorem IsSolventFeasiblePath.exists_extent {includeSolvent : Bool} {ν : ι → ℝ}
    {Q : ℝ → ℝ → ℝ} {γ : ℝ → ℝ × ℝ × ℝ × (ι → ℝ)}
    (hγ : IsSolventFeasiblePath includeSolvent ν Q γ) :
    ∃ ξ : ℝ → ℝ, ξ 0 = 0 ∧ DifferentiableOn ℝ ξ (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, (γ t).2.2.2 i = (γ 0).2.2.2 i + ξ t * ν i :=
  exists_extent_of_derivWithin ν (fun s ↦ (γ s).2.2.2)
    (fun s hs ↦ (((hγ.1 s hs).snd).snd).snd) hγ.2.2.2.1

end FeasibleFintype

end EquilibriumAndPaths

end Papers.arxiv_2209_12363
