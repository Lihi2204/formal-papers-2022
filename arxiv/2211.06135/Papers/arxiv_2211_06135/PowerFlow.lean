module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Du, Shijie Zhu, Yifei Wang, Boyu Han,
   Xiaohe He, "Optimal Demand Shut-offs of AC Microgrid using AO-SBQP Method", arXiv:2211.06135,
   https://arxiv.org/abs/2211.06135. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06135.PowerGrid

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.LinearCombination

/-!
# AC Line Power Flows, Nodal Outflows, Network Losses, and IEEE 5-Bus Benchmark

Transmission-line active and reactive power flows $\Pi_{k,l}(x)$, nodal power outflows $P_k(x)$,
slack-bus angle gauge invariance, full-network admittance-Laplacian representations, complex
phasor power-injection identities, network ohmic active and reactive power-loss formulas, and the
modified IEEE 5-bus benchmark network from Section 2 of Xu Du, Shijie Zhu, Yifei Wang, Boyu Han,
and Xiaohe He, *Optimal Demand Shut-offs of AC Microgrid using AO-SBQP Method* (`arXiv:2211.06135`,
`ifacconf.tex`).

## Main declarations

- **Transmission-line flows and nodal outflows**:
  - `Papers.«arxiv-2211.06135».ACPowerNetwork.lineActiveFlow`,
    `Papers.«arxiv-2211.06135».ACPowerNetwork.lineReactiveFlow`,
    `Papers.«arxiv-2211.06135».ACPowerNetwork.linePowerFlow`.
  - `Papers.«arxiv-2211.06135».ACPowerNetwork.nodalActiveFlow`,
    `Papers.«arxiv-2211.06135».ACPowerNetwork.nodalReactiveFlow`,
    `Papers.«arxiv-2211.06135».ACPowerNetwork.nodalPowerFlow`.
- **Gauge invariance, Laplacian sums, phasor identity, and network power losses**:
  - `Papers.«arxiv-2211.06135».linePowerFlow_shiftAngle`,
    `Papers.«arxiv-2211.06135».nodalPowerFlow_shiftAngle`,
    `Papers.«arxiv-2211.06135».isSlackFixed_and_nodalPowerFlow_shiftAngle_neg`.
  - `Papers.«arxiv-2211.06135».nodalActiveFlow_eq_split`,
    `Papers.«arxiv-2211.06135».nodalReactiveFlow_eq_split`,
    `Papers.«arxiv-2211.06135».nodalActiveFlow_eq_laplacian_sum`,
    `Papers.«arxiv-2211.06135».nodalReactiveFlow_eq_laplacian_sum`,
    `Papers.«arxiv-2211.06135».complexPowerInjection_eq_nodalFlow`.
  - `Papers.«arxiv-2211.06135».continuous_nodalActiveFlow`,
    `Papers.«arxiv-2211.06135».continuous_nodalReactiveFlow`,
    `Papers.«arxiv-2211.06135».continuous_nodalPowerFlow`.
  - `Papers.«arxiv-2211.06135».lineActiveFlow_add_swap_eq`,
    `Papers.«arxiv-2211.06135».lineReactiveFlow_add_swap_eq`,
    `Papers.«arxiv-2211.06135».two_mul_sum_nodalActiveFlow_eq`,
    `Papers.«arxiv-2211.06135».two_mul_sum_nodalReactiveFlow_eq`,
    `Papers.«arxiv-2211.06135».sum_nodalActiveFlow_nonneg`,
    `Papers.«arxiv-2211.06135».sum_nodalActiveFlow_eq_zero_of_cond_zero`,
    `Papers.«arxiv-2211.06135».sum_nodalReactiveFlow_nonneg_of_inductive`,
    `Papers.«arxiv-2211.06135».nodalActiveFlow_const_volt_const_angle`,
    `Papers.«arxiv-2211.06135».nodalReactiveFlow_const_volt_const_angle`.
- **Modified IEEE 5-bus benchmark network**:
  - `Papers.«arxiv-2211.06135».ieee5BusLines`,
    `Papers.«arxiv-2211.06135».ieee5BusNetwork`,
    `Papers.«arxiv-2211.06135».isLineSupported_ieee5BusNetwork`,
    `Papers.«arxiv-2211.06135».isSymmetricNetwork_ieee5BusNetwork`,
    `Papers.«arxiv-2211.06135».card_genBuses_ieee5BusNetwork`,
    `Papers.«arxiv-2211.06135».card_demBuses_ieee5BusNetwork`,
    `Papers.«arxiv-2211.06135».ieee5BusSampleState`,
    `Papers.«arxiv-2211.06135».sum_nodalActiveFlow_ieee5BusSampleState_pos`.

## Source correspondence

- Section 2 (`\label{sec: power system}`, lines 204–211, `\label{fig:ieee5bus}`): modified IEEE
  5-bus network topology with $\mathcal{N} = \{1,\dots,5\}$, $\mathcal{G} = \{1,3,4,5\}$, and
  $\mathcal{D} = \{2,3,4\}$ (`ieee5BusLines`, `ieee5BusNetwork`,
  `card_genBuses_ieee5BusNetwork`, `card_demBuses_ieee5BusNetwork`).
- Section 2 (`\label{sec: power system}`, lines 252–296): transmission-line power flow
  $\Pi_{k,l}(x)$ and nodal power outflow $P_k(x) = \sum_{l \in \mathcal{N}_k} \Pi_{k,l}(x)$
  (`ACPowerNetwork.linePowerFlow`, `ACPowerNetwork.nodalPowerFlow`, `nodalActiveFlow_eq_split`,
  `nodalReactiveFlow_eq_split`, `nodalActiveFlow_eq_laplacian_sum`,
  `complexPowerInjection_eq_nodalFlow`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2211_06135

/-! ### 1. Line Power Flows, Nodal Outflows, Phasor Identity, and Network Loss -/

section PowerFlow

/-- Active power flow
$v_k^2 g_{k,l} - v_k v_l (g_{k,l} \cos \theta_{k,l} + b_{k,l} \sin \theta_{k,l})$
from bus $k$ toward bus $l$. -/
noncomputable def ACPowerNetwork.lineActiveFlow {V : Type*}
    (net : ACPowerNetwork V) (x : ACBusState V) (k l : V) : ℝ :=
  x.volt k ^ 2 * net.cond k l -
    x.volt k * x.volt l *
      (net.cond k l * Real.cos (x.angleDiff k l) + net.susc k l * Real.sin (x.angleDiff k l))

lemma lineActiveFlow_def {V : Type*}
    (net : ACPowerNetwork V) (x : ACBusState V) (k l : V) :
    net.lineActiveFlow x k l =
      x.volt k ^ 2 * net.cond k l -
        x.volt k * x.volt l *
          (net.cond k l * Real.cos (x.angleDiff k l) +
            net.susc k l * Real.sin (x.angleDiff k l)) := rfl

/-- Reactive power flow
$-v_k^2 b_{k,l} - v_k v_l (-b_{k,l} \cos \theta_{k,l} + g_{k,l} \sin \theta_{k,l})$
from bus $k$ toward bus $l$. -/
noncomputable def ACPowerNetwork.lineReactiveFlow {V : Type*}
    (net : ACPowerNetwork V) (x : ACBusState V) (k l : V) : ℝ :=
  -(x.volt k ^ 2 * net.susc k l) -
    x.volt k * x.volt l *
      (-(net.susc k l) * Real.cos (x.angleDiff k l) + net.cond k l * Real.sin (x.angleDiff k l))

lemma lineReactiveFlow_def {V : Type*}
    (net : ACPowerNetwork V) (x : ACBusState V) (k l : V) :
    net.lineReactiveFlow x k l =
      -(x.volt k ^ 2 * net.susc k l) -
        x.volt k * x.volt l *
          (-(net.susc k l) * Real.cos (x.angleDiff k l) +
            net.cond k l * Real.sin (x.angleDiff k l)) := rfl

/-- Two-component active/reactive line power-flow vector $\Pi_{k,l}(x) \in \mathbb{R}^2$. -/
noncomputable def ACPowerNetwork.linePowerFlow {V : Type*}
    (net : ACPowerNetwork V) (x : ACBusState V) (k l : V) : Fin 2 → ℝ :=
  ![net.lineActiveFlow x k l, net.lineReactiveFlow x k l]

lemma linePowerFlow_def {V : Type*}
    (net : ACPowerNetwork V) (x : ACBusState V) (k l : V) :
    net.linePowerFlow x k l = ![net.lineActiveFlow x k l, net.lineReactiveFlow x k l] := rfl

@[simp, grind =]
lemma linePowerFlow_apply_zero {V : Type*}
    (net : ACPowerNetwork V) (x : ACBusState V) (k l : V) :
    net.linePowerFlow x k l 0 = net.lineActiveFlow x k l := rfl

@[simp, grind =]
lemma linePowerFlow_apply_one {V : Type*}
    (net : ACPowerNetwork V) (x : ACBusState V) (k l : V) :
    net.linePowerFlow x k l 1 = net.lineReactiveFlow x k l := rfl

/-- Total nodal active power outflow $\sum_{l \in \mathcal{N}_k} \Pi_{k,l}^{(p)}(x)$ from
bus $k$. -/
noncomputable def ACPowerNetwork.nodalActiveFlow {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (x : ACBusState V) (k : V) : ℝ :=
  ∑ l ∈ net.neighbors k, net.lineActiveFlow x k l

lemma nodalActiveFlow_def {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (x : ACBusState V) (k : V) :
    net.nodalActiveFlow x k = ∑ l ∈ net.neighbors k, net.lineActiveFlow x k l := rfl

/-- Total nodal reactive power outflow $\sum_{l \in \mathcal{N}_k} \Pi_{k,l}^{(q)}(x)$ from
bus $k$. -/
noncomputable def ACPowerNetwork.nodalReactiveFlow {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (x : ACBusState V) (k : V) : ℝ :=
  ∑ l ∈ net.neighbors k, net.lineReactiveFlow x k l

lemma nodalReactiveFlow_def {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (x : ACBusState V) (k : V) :
    net.nodalReactiveFlow x k = ∑ l ∈ net.neighbors k, net.lineReactiveFlow x k l := rfl

/-- Total nodal active/reactive power outflow vector
$P_k(x) = \sum_{l \in \mathcal{N}_k} \Pi_{k,l}(x)$ from bus $k$. -/
noncomputable def ACPowerNetwork.nodalPowerFlow {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (x : ACBusState V) (k : V) : Fin 2 → ℝ :=
  ∑ l ∈ net.neighbors k, net.linePowerFlow x k l

lemma nodalPowerFlow_def {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (x : ACBusState V) (k : V) :
    net.nodalPowerFlow x k = ∑ l ∈ net.neighbors k, net.linePowerFlow x k l := rfl

@[simp, grind =]
lemma nodalPowerFlow_apply_zero {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (x : ACBusState V) (k : V) :
    net.nodalPowerFlow x k 0 = net.nodalActiveFlow x k := by
  simp [nodalPowerFlow_def, nodalActiveFlow_def]

@[simp, grind =]
lemma nodalPowerFlow_apply_one {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (x : ACBusState V) (k : V) :
    net.nodalPowerFlow x k 1 = net.nodalReactiveFlow x k := by
  simp [nodalPowerFlow_def, nodalReactiveFlow_def]

@[simp]
theorem lineActiveFlow_self {V : Type*}
    (net : ACPowerNetwork V) (x : ACBusState V) (k : V) :
    net.lineActiveFlow x k k = 0 := by
  simp only [lineActiveFlow_def, angleDiff_self, Real.cos_zero, Real.sin_zero]
  ring

@[simp]
theorem lineReactiveFlow_self {V : Type*}
    (net : ACPowerNetwork V) (x : ACBusState V) (k : V) :
    net.lineReactiveFlow x k k = 0 := by
  simp only [lineReactiveFlow_def, angleDiff_def, sub_self, Real.cos_zero, Real.sin_zero]
  ring

@[simp]
theorem linePowerFlow_self {V : Type*}
    (net : ACPowerNetwork V) (x : ACBusState V) (k : V) :
    net.linePowerFlow x k k = 0 := by
  ext i
  fin_cases i <;> simp

@[simp]
lemma lineActiveFlow_shiftAngle {V : Type*}
    (net : ACPowerNetwork V) (x : ACBusState V) (c : ℝ) (k l : V) :
    net.lineActiveFlow (x.shiftAngle c) k l = net.lineActiveFlow x k l := by
  simp [lineActiveFlow_def]

@[simp]
lemma lineReactiveFlow_shiftAngle {V : Type*}
    (net : ACPowerNetwork V) (x : ACBusState V) (c : ℝ) (k l : V) :
    net.lineReactiveFlow (x.shiftAngle c) k l = net.lineReactiveFlow x k l := by
  simp [lineReactiveFlow_def]

/-- Uniform phase-angle shifts leave every line power-flow vector invariant. -/
@[simp]
theorem linePowerFlow_shiftAngle {V : Type*}
    (net : ACPowerNetwork V) (x : ACBusState V) (c : ℝ) (k l : V) :
    net.linePowerFlow (x.shiftAngle c) k l = net.linePowerFlow x k l := by
  ext i
  fin_cases i <;> simp

@[simp]
lemma nodalActiveFlow_shiftAngle {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (x : ACBusState V) (c : ℝ) (k : V) :
    net.nodalActiveFlow (x.shiftAngle c) k = net.nodalActiveFlow x k := by
  simp [nodalActiveFlow_def]

@[simp]
lemma nodalReactiveFlow_shiftAngle {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (x : ACBusState V) (c : ℝ) (k : V) :
    net.nodalReactiveFlow (x.shiftAngle c) k = net.nodalReactiveFlow x k := by
  simp [nodalReactiveFlow_def]

/-- Uniform phase-angle shifts leave every nodal power-outflow vector invariant. -/
@[simp]
theorem nodalPowerFlow_shiftAngle {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (x : ACBusState V) (c : ℝ) (k : V) :
    net.nodalPowerFlow (x.shiftAngle c) k = net.nodalPowerFlow x k := by
  ext i
  fin_cases i <;> simp

/-- Every bus state `x` can be shifted by `-x.angle s` to enforce the slack-bus angle gauge at `s`
without altering any nodal power flow. -/
theorem isSlackFixed_and_nodalPowerFlow_shiftAngle_neg {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (x : ACBusState V) (s : V) :
    (x.shiftAngle (-x.angle s)).IsSlackFixed (x.volt s) s ∧
      ∀ k, net.nodalPowerFlow (x.shiftAngle (-x.angle s)) k = net.nodalPowerFlow x k :=
  ⟨isSlackFixed_shiftAngle_neg x s, fun k ↦ nodalPowerFlow_shiftAngle net x (-x.angle s) k⟩

/-- Split-sum representation of the nodal active power outflow separating the local shunt-like
quadratic voltage term from neighbor-coupling terms. -/
theorem nodalActiveFlow_eq_split {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (x : ACBusState V) (k : V) :
    net.nodalActiveFlow x k =
      x.volt k ^ 2 * (∑ l ∈ net.neighbors k, net.cond k l) -
        x.volt k * ∑ l ∈ net.neighbors k, x.volt l *
          (net.cond k l * Real.cos (x.angleDiff k l) +
            net.susc k l * Real.sin (x.angleDiff k l)) := by
  rw [nodalActiveFlow_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [lineActiveFlow_def]
  ring

/-- Split-sum representation of the nodal reactive power outflow separating the local quadratic
voltage term from neighbor-coupling terms. -/
theorem nodalReactiveFlow_eq_split {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (x : ACBusState V) (k : V) :
    net.nodalReactiveFlow x k =
      -(x.volt k ^ 2 * ∑ l ∈ net.neighbors k, net.susc k l) -
        x.volt k * ∑ l ∈ net.neighbors k, x.volt l *
          (-(net.susc k l) * Real.cos (x.angleDiff k l) +
            net.cond k l * Real.sin (x.angleDiff k l)) := by
  rw [nodalReactiveFlow_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [lineReactiveFlow_def]
  ring

private lemma nodalActiveFlow_eq_sum_erase {V : Type*} [Fintype V] [DecidableEq V]
    {net : ACPowerNetwork V} (hSup : net.IsLineSupported) (x : ACBusState V) (k : V) :
    net.nodalActiveFlow x k = ∑ l ∈ Finset.univ.erase k, net.lineActiveFlow x k l := by
  rw [nodalActiveFlow_def]
  have hfull :
      ∑ l ∈ net.neighbors k, net.lineActiveFlow x k l =
        ∑ l : V, net.lineActiveFlow x k l := by
    refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_
    rw [mem_neighbors_iff] at hl
    by_cases hkl : k = l
    · subst hkl; exact lineActiveFlow_self net x k
    · obtain ⟨hg, hb⟩ := hSup k l hkl hl
      simp [lineActiveFlow_def, hg, hb]
  rw [hfull, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), lineActiveFlow_self, zero_add]

private lemma nodalReactiveFlow_eq_sum_erase {V : Type*} [Fintype V] [DecidableEq V]
    {net : ACPowerNetwork V} (hSup : net.IsLineSupported) (x : ACBusState V) (k : V) :
    net.nodalReactiveFlow x k = ∑ l ∈ Finset.univ.erase k, net.lineReactiveFlow x k l := by
  rw [nodalReactiveFlow_def]
  have hfull :
      ∑ l ∈ net.neighbors k, net.lineReactiveFlow x k l =
        ∑ l : V, net.lineReactiveFlow x k l := by
    refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_
    rw [mem_neighbors_iff] at hl
    by_cases hkl : k = l
    · subst hkl; exact lineReactiveFlow_self net x k
    · obtain ⟨hg, hb⟩ := hSup k l hkl hl
      simp [lineReactiveFlow_def, hg, hb]
  rw [hfull, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), lineReactiveFlow_self, zero_add]

/-- Under `net.IsLineSupported`, nodal active power outflow equals the full-network Laplacian sum
$v_k \sum_l v_l (G_{k,l} \cos \theta_{k,l} + B_{k,l} \sin \theta_{k,l})$. -/
theorem nodalActiveFlow_eq_laplacian_sum {V : Type*} [Fintype V] [DecidableEq V]
    {net : ACPowerNetwork V} (hSup : net.IsLineSupported) (x : ACBusState V) (k : V) :
    net.nodalActiveFlow x k =
      x.volt k * ∑ l : V, x.volt l *
        (net.condLaplacian k l * Real.cos (x.angleDiff k l) +
          net.suscLaplacian k l * Real.sin (x.angleDiff k l)) := by
  rw [nodalActiveFlow_eq_sum_erase hSup, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  simp only [angleDiff_self, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero,
    condLaplacian_apply_diag, mul_add, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hkl : k ≠ l := (Finset.ne_of_mem_erase hl).symm
  rw [condLaplacian_apply_of_ne net hkl, suscLaplacian_apply_of_ne net hkl, lineActiveFlow_def]
  ring

/-- Under `net.IsLineSupported`, nodal reactive power outflow equals the full-network Laplacian sum
$v_k \sum_l v_l (G_{k,l} \sin \theta_{k,l} - B_{k,l} \cos \theta_{k,l})$. -/
theorem nodalReactiveFlow_eq_laplacian_sum {V : Type*} [Fintype V] [DecidableEq V]
    {net : ACPowerNetwork V} (hSup : net.IsLineSupported) (x : ACBusState V) (k : V) :
    net.nodalReactiveFlow x k =
      x.volt k * ∑ l : V, x.volt l *
        (net.condLaplacian k l * Real.sin (x.angleDiff k l) -
          net.suscLaplacian k l * Real.cos (x.angleDiff k l)) := by
  rw [nodalReactiveFlow_eq_sum_erase hSup, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  simp only [angleDiff_self, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_sub,
    suscLaplacian_apply_diag, mul_add, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hkl : k ≠ l := (Finset.ne_of_mem_erase hl).symm
  rw [condLaplacian_apply_of_ne net hkl, suscLaplacian_apply_of_ne net hkl, lineReactiveFlow_def]
  ring

/-- Complex power-balance phasor identity $V_k \overline{(Y V)_k} = P_k(x) + \mathfrak{i} Q_k(x)$
relating the complex admittance matrix product to real active and reactive nodal outflows. -/
theorem complexPowerInjection_eq_nodalFlow {V : Type*} [Fintype V] [DecidableEq V]
    {net : ACPowerNetwork V} (hSup : net.IsLineSupported) (x : ACBusState V) (k : V) :
    x.busPhasor k * star ((net.admittanceMatrix *ᵥ x.busPhasor) k) =
      (net.nodalActiveFlow x k : ℂ) + Complex.I * (net.nodalReactiveFlow x k : ℂ) := by
  have hPhasorProd : ∀ l : V,
      x.busPhasor k * star (x.busPhasor l) =
        (x.volt k : ℂ) * (x.volt l : ℂ) *
          ((Real.cos (x.angleDiff k l) : ℂ) + Complex.I * (Real.sin (x.angleDiff k l) : ℂ)) := by
    intro l
    rw [busPhasor_def, busPhasor_def, star_mul', Complex.star_def, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hexp :
        Complex.exp (Complex.I * (x.angle k : ℂ)) *
          Complex.exp (-Complex.I * (x.angle l : ℂ)) =
            Complex.exp ((x.angleDiff k l : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      rw [angleDiff_def]
      push_cast
      ring
    calc
      (x.volt k : ℂ) * Complex.exp (Complex.I * (x.angle k : ℂ)) *
          ((x.volt l : ℂ) * Complex.exp (-Complex.I * (x.angle l : ℂ)))
        = (x.volt k : ℂ) * (x.volt l : ℂ) *
            (Complex.exp (Complex.I * (x.angle k : ℂ)) *
              Complex.exp (-Complex.I * (x.angle l : ℂ))) := by ring
      _ = (x.volt k : ℂ) * (x.volt l : ℂ) *
            Complex.exp ((x.angleDiff k l : ℂ) * Complex.I) := by rw [hexp]
      _ = (x.volt k : ℂ) * (x.volt l : ℂ) *
            ((Real.cos (x.angleDiff k l) : ℂ) +
              Complex.I * (Real.sin (x.angleDiff k l) : ℂ)) := by
            rw [Complex.exp_ofReal_mul_I, mul_comm _ Complex.I]
  rw [nodalActiveFlow_eq_laplacian_sum hSup, nodalReactiveFlow_eq_laplacian_sum hSup]
  simp only [Matrix.mulVec, dotProduct, star_sum, Finset.mul_sum, Complex.ofReal_mul,
    Complex.ofReal_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hYstar :
      star (net.admittanceMatrix k l) =
        (net.condLaplacian k l : ℂ) - Complex.I * (net.suscLaplacian k l : ℂ) := by
    rw [admittanceMatrix_apply, star_add, star_mul', Complex.star_def,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  calc
    x.busPhasor k * star (net.admittanceMatrix k l * x.busPhasor l)
      = star (net.admittanceMatrix k l) * (x.busPhasor k * star (x.busPhasor l)) := by
          rw [star_mul']
          ring
    _ = ((net.condLaplacian k l : ℂ) - Complex.I * (net.suscLaplacian k l : ℂ)) *
          ((x.volt k : ℂ) * (x.volt l : ℂ) *
            ((Real.cos (x.angleDiff k l) : ℂ) +
              Complex.I * (Real.sin (x.angleDiff k l) : ℂ))) := by
          rw [hYstar, hPhasorProd l]
    _ = (x.volt k : ℂ) * ((x.volt l : ℂ) *
          ↑(net.condLaplacian k l * Real.cos (x.angleDiff k l) +
            net.suscLaplacian k l * Real.sin (x.angleDiff k l))) +
        Complex.I * ((x.volt k : ℂ) * ((x.volt l : ℂ) *
          ↑(net.condLaplacian k l * Real.sin (x.angleDiff k l) -
            net.suscLaplacian k l * Real.cos (x.angleDiff k l)))) := by
          apply Complex.ext <;> simp <;> ring

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have ha_cont := hf a (Finset.mem_insert_self a s)
    have hs_cont := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    fun_prop

private lemma continuous_lineActiveFlow {V : Type*} (net : ACPowerNetwork V) (k l : V) :
    Continuous fun x : ACBusState V ↦ net.lineActiveFlow x k l := by
  have hvK := continuous_volt_apply (V := V) k
  have hvL := continuous_volt_apply (V := V) l
  have hθ : Continuous fun x : ACBusState V ↦ x.angleDiff k l :=
    (continuous_angle_apply k).sub (continuous_angle_apply l)
  simp only [lineActiveFlow_def]
  fun_prop

private lemma continuous_lineReactiveFlow {V : Type*} (net : ACPowerNetwork V) (k l : V) :
    Continuous fun x : ACBusState V ↦ net.lineReactiveFlow x k l := by
  have hvK := continuous_volt_apply (V := V) k
  have hvL := continuous_volt_apply (V := V) l
  have hθ : Continuous fun x : ACBusState V ↦ x.angleDiff k l :=
    (continuous_angle_apply k).sub (continuous_angle_apply l)
  simp only [lineReactiveFlow_def]
  fun_prop

/-- Nodal active power outflow at bus `k` is continuous on `ACBusState V`. -/
theorem continuous_nodalActiveFlow {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (k : V) :
    Continuous fun x : ACBusState V ↦ net.nodalActiveFlow x k :=
  continuous_sum_finset _ fun l _ ↦ continuous_lineActiveFlow net k l

/-- Nodal reactive power outflow at bus `k` is continuous on `ACBusState V`. -/
theorem continuous_nodalReactiveFlow {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (k : V) :
    Continuous fun x : ACBusState V ↦ net.nodalReactiveFlow x k :=
  continuous_sum_finset _ fun l _ ↦ continuous_lineReactiveFlow net k l

/-- Nodal active/reactive power-outflow vector at bus `k` is continuous on `ACBusState V`. -/
theorem continuous_nodalPowerFlow {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (k : V) :
    Continuous fun x : ACBusState V ↦ net.nodalPowerFlow x k := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · simpa using continuous_nodalActiveFlow net k
  · simpa using continuous_nodalReactiveFlow net k

private lemma phasor_dist_sq_eq {V : Type*} (x : ACBusState V) (k l : V) :
    (x.volt k * Real.cos (x.angle k) - x.volt l * Real.cos (x.angle l)) ^ 2 +
      (x.volt k * Real.sin (x.angle k) - x.volt l * Real.sin (x.angle l)) ^ 2 =
        x.volt k ^ 2 + x.volt l ^ 2 - 2 * x.volt k * x.volt l * Real.cos (x.angleDiff k l) := by
  rw [angleDiff_def, Real.cos_sub]
  linear_combination
    x.volt k ^ 2 * Real.cos_sq_add_sin_sq (x.angle k) +
      x.volt l ^ 2 * Real.cos_sq_add_sin_sq (x.angle l)

/-- Pairwise active transmission loss over an undirected line $(k, l)$:
$\Pi_{k,l}^{(p)}(x) + \Pi_{l,k}^{(p)}(x) = g_{k,l} |V_k - V_l|^2$. -/
theorem lineActiveFlow_add_swap_eq {V : Type*}
    (net : ACPowerNetwork V) (x : ACBusState V) {k l : V}
    (hCond : net.cond k l = net.cond l k) (hSusc : net.susc k l = net.susc l k) :
    net.lineActiveFlow x k l + net.lineActiveFlow x l k =
      net.cond k l *
        ((x.volt k * Real.cos (x.angle k) - x.volt l * Real.cos (x.angle l)) ^ 2 +
          (x.volt k * Real.sin (x.angle k) - x.volt l * Real.sin (x.angle l)) ^ 2) := by
  rw [phasor_dist_sq_eq, lineActiveFlow_def, lineActiveFlow_def, angleDiff_anticomm x k l,
    Real.cos_neg, Real.sin_neg, ← hCond, ← hSusc]
  ring

/-- Pairwise reactive power loss over an undirected line $(k, l)$:
$\Pi_{k,l}^{(q)}(x) + \Pi_{l,k}^{(q)}(x) = -b_{k,l} |V_k - V_l|^2$. -/
theorem lineReactiveFlow_add_swap_eq {V : Type*}
    (net : ACPowerNetwork V) (x : ACBusState V) {k l : V}
    (hCond : net.cond k l = net.cond l k) (hSusc : net.susc k l = net.susc l k) :
    net.lineReactiveFlow x k l + net.lineReactiveFlow x l k =
      -net.susc k l *
        ((x.volt k * Real.cos (x.angle k) - x.volt l * Real.cos (x.angle l)) ^ 2 +
          (x.volt k * Real.sin (x.angle k) - x.volt l * Real.sin (x.angle l)) ^ 2) := by
  rw [phasor_dist_sq_eq, lineReactiveFlow_def, lineReactiveFlow_def, angleDiff_anticomm x k l,
    Real.cos_neg, Real.sin_neg, ← hCond, ← hSusc]
  ring

private lemma sum_neighbors_eq_sum_lines {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (f : V → V → ℝ) :
    ∑ k : V, ∑ l ∈ net.neighbors k, f k l = ∑ p ∈ net.lines, f p.1 p.2 := by
  have hlines :
      net.lines =
        (Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ p ∈ net.lines := by
    ext p
    simp
  rw [hlines, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neighbors_def, Finset.sum_filter]

/-- Twice the sum of nodal active outflows over a symmetric network equals the sum of branch
conductances times squared voltage-phasor differences across `net.lines`. -/
theorem two_mul_sum_nodalActiveFlow_eq {V : Type*} [Fintype V] [DecidableEq V]
    {net : ACPowerNetwork V} (hSymm : net.IsSymmetricNetwork) (x : ACBusState V) :
    2 * ∑ k : V, net.nodalActiveFlow x k =
      ∑ p ∈ net.lines, net.cond p.1 p.2 *
        ((x.volt p.1 * Real.cos (x.angle p.1) - x.volt p.2 * Real.cos (x.angle p.2)) ^ 2 +
          (x.volt p.1 * Real.sin (x.angle p.1) - x.volt p.2 * Real.sin (x.angle p.2)) ^ 2) := by
  obtain ⟨hLines, hCond, hSusc⟩ := hSymm
  have hsum :
      ∑ k : V, net.nodalActiveFlow x k = ∑ p ∈ net.lines, net.lineActiveFlow x p.1 p.2 :=
    sum_neighbors_eq_sum_lines net (net.lineActiveFlow x)
  have hswap :
      ∑ p ∈ net.lines, net.lineActiveFlow x p.1 p.2 =
        ∑ p ∈ net.lines, net.lineActiveFlow x p.2 p.1 := by
    refine Finset.sum_equiv (Equiv.prodComm V V) ?_ fun _ _ ↦ rfl
    intro ⟨k, l⟩
    exact hLines k l
  calc
    2 * ∑ k : V, net.nodalActiveFlow x k
      = (∑ p ∈ net.lines, net.lineActiveFlow x p.1 p.2) +
          ∑ p ∈ net.lines, net.lineActiveFlow x p.2 p.1 := by
            rw [hsum, ← hswap]
            ring
    _ = ∑ p ∈ net.lines, (net.lineActiveFlow x p.1 p.2 + net.lineActiveFlow x p.2 p.1) :=
          Finset.sum_add_distrib.symm
    _ = ∑ p ∈ net.lines, net.cond p.1 p.2 *
          ((x.volt p.1 * Real.cos (x.angle p.1) - x.volt p.2 * Real.cos (x.angle p.2)) ^ 2 +
            (x.volt p.1 * Real.sin (x.angle p.1) - x.volt p.2 * Real.sin (x.angle p.2)) ^ 2) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          exact lineActiveFlow_add_swap_eq net x (hCond.apply p.2 p.1) (hSusc.apply p.2 p.1)

/-- Twice the sum of nodal reactive outflows over a symmetric network equals the sum of negated
branch susceptances times squared voltage-phasor differences across `net.lines`. -/
theorem two_mul_sum_nodalReactiveFlow_eq {V : Type*} [Fintype V] [DecidableEq V]
    {net : ACPowerNetwork V} (hSymm : net.IsSymmetricNetwork) (x : ACBusState V) :
    2 * ∑ k : V, net.nodalReactiveFlow x k =
      ∑ p ∈ net.lines, -net.susc p.1 p.2 *
        ((x.volt p.1 * Real.cos (x.angle p.1) - x.volt p.2 * Real.cos (x.angle p.2)) ^ 2 +
          (x.volt p.1 * Real.sin (x.angle p.1) - x.volt p.2 * Real.sin (x.angle p.2)) ^ 2) := by
  obtain ⟨hLines, hCond, hSusc⟩ := hSymm
  have hsum :
      ∑ k : V, net.nodalReactiveFlow x k = ∑ p ∈ net.lines, net.lineReactiveFlow x p.1 p.2 :=
    sum_neighbors_eq_sum_lines net (net.lineReactiveFlow x)
  have hswap :
      ∑ p ∈ net.lines, net.lineReactiveFlow x p.1 p.2 =
        ∑ p ∈ net.lines, net.lineReactiveFlow x p.2 p.1 := by
    refine Finset.sum_equiv (Equiv.prodComm V V) ?_ fun _ _ ↦ rfl
    intro ⟨k, l⟩
    exact hLines k l
  calc
    2 * ∑ k : V, net.nodalReactiveFlow x k
      = (∑ p ∈ net.lines, net.lineReactiveFlow x p.1 p.2) +
          ∑ p ∈ net.lines, net.lineReactiveFlow x p.2 p.1 := by
            rw [hsum, ← hswap]
            ring
    _ = ∑ p ∈ net.lines, (net.lineReactiveFlow x p.1 p.2 + net.lineReactiveFlow x p.2 p.1) :=
          Finset.sum_add_distrib.symm
    _ = ∑ p ∈ net.lines, -net.susc p.1 p.2 *
          ((x.volt p.1 * Real.cos (x.angle p.1) - x.volt p.2 * Real.cos (x.angle p.2)) ^ 2 +
            (x.volt p.1 * Real.sin (x.angle p.1) - x.volt p.2 * Real.sin (x.angle p.2)) ^ 2) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          exact lineReactiveFlow_add_swap_eq net x (hCond.apply p.2 p.1) (hSusc.apply p.2 p.1)

/-- In any symmetric network with nonnegative branch conductances, total nodal active power outflow
(net ohmic active loss) is nonnegative. -/
theorem sum_nodalActiveFlow_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {net : ACPowerNetwork V} (hSymm : net.IsSymmetricNetwork)
    (hCond : ∀ k l, 0 ≤ net.cond k l) (x : ACBusState V) :
    0 ≤ ∑ k : V, net.nodalActiveFlow x k := by
  have h2 : 0 ≤ 2 * ∑ k : V, net.nodalActiveFlow x k := by
    rw [two_mul_sum_nodalActiveFlow_eq hSymm]
    refine Finset.sum_nonneg fun p _ ↦ mul_nonneg (hCond p.1 p.2) ?_
    positivity
  linarith

/-- In a lossless (`cond = 0`) symmetric network, nodal active power outflows sum to zero. -/
theorem sum_nodalActiveFlow_eq_zero_of_cond_zero {V : Type*} [Fintype V] [DecidableEq V]
    {net : ACPowerNetwork V} (hSymm : net.IsSymmetricNetwork)
    (hCond : net.cond = 0) (x : ACBusState V) :
    ∑ k : V, net.nodalActiveFlow x k = 0 := by
  have h2 := two_mul_sum_nodalActiveFlow_eq hSymm x
  simp only [hCond, Matrix.zero_apply, zero_mul, Finset.sum_const_zero] at h2
  linarith

/-- In a symmetric inductive network (`∀ k l, net.susc k l ≤ 0`), total nodal reactive power
outflow is nonnegative. -/
theorem sum_nodalReactiveFlow_nonneg_of_inductive {V : Type*} [Fintype V] [DecidableEq V]
    {net : ACPowerNetwork V} (hSymm : net.IsSymmetricNetwork)
    (hSusc : ∀ k l, net.susc k l ≤ 0) (x : ACBusState V) :
    0 ≤ ∑ k : V, net.nodalReactiveFlow x k := by
  have h2 : 0 ≤ 2 * ∑ k : V, net.nodalReactiveFlow x k := by
    rw [two_mul_sum_nodalReactiveFlow_eq hSymm]
    refine Finset.sum_nonneg fun p _ ↦ mul_nonneg (neg_nonneg.mpr (hSusc p.1 p.2)) ?_
    positivity
  linarith

@[simp]
lemma lineActiveFlow_const_volt_const_angle {V : Type*}
    (net : ACPowerNetwork V) (v₀ θ₀ : ℝ) (k l : V) :
    net.lineActiveFlow ⟨fun _ ↦ v₀, fun _ ↦ θ₀⟩ k l = 0 := by
  simp only [lineActiveFlow_def, angleDiff_def, sub_self, Real.cos_zero, Real.sin_zero]
  ring

@[simp]
lemma lineReactiveFlow_const_volt_const_angle {V : Type*}
    (net : ACPowerNetwork V) (v₀ θ₀ : ℝ) (k l : V) :
    net.lineReactiveFlow ⟨fun _ ↦ v₀, fun _ ↦ θ₀⟩ k l = 0 := by
  simp only [lineReactiveFlow_def, angleDiff_def, sub_self, Real.cos_zero, Real.sin_zero]
  ring

/-- At uniform voltage magnitude $v_0$ and uniform phase angle $\theta_0$, all nodal active power
outflows equal zero. -/
@[simp]
theorem nodalActiveFlow_const_volt_const_angle {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (v₀ θ₀ : ℝ) (k : V) :
    net.nodalActiveFlow ⟨fun _ ↦ v₀, fun _ ↦ θ₀⟩ k = 0 := by
  simp [nodalActiveFlow_def]

/-- At uniform voltage magnitude $v_0$ and uniform phase angle $\theta_0$, all nodal reactive power
outflows equal zero. -/
@[simp]
theorem nodalReactiveFlow_const_volt_const_angle {V : Type*} [Fintype V] [DecidableEq V]
    (net : ACPowerNetwork V) (v₀ θ₀ : ℝ) (k : V) :
    net.nodalReactiveFlow ⟨fun _ ↦ v₀, fun _ ↦ θ₀⟩ k = 0 := by
  simp [nodalReactiveFlow_def]

end PowerFlow

/-! ### 2. Modified IEEE 5-Bus Benchmark Network -/

section IEEE5Bus

/-- Directed transmission-line set of the modified IEEE 5-bus network (six undirected branches
`(0,1), (1,2), (2,3), (3,4), (0,4), (0,3)` together with their reversals). -/
def ieee5BusLines : Finset (Fin 5 × Fin 5) :=
  {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2),
   (3, 4), (4, 3), (0, 4), (4, 0), (0, 3), (3, 0)}

lemma ieee5BusLines_def :
    ieee5BusLines =
      {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2),
       (3, 4), (4, 3), (0, 4), (4, 0), (0, 3), (3, 0)} := rfl

/-- Modified IEEE 5-bus AC power network (`Fin 5` indexing buses `{1, ..., 5}` as `{0, ..., 4}`),
with generator set `{0, 2, 3, 4}`, demand set `{1, 2, 3}`, six undirected transmission lines, unit
branch conductances `1`, and inductive branch susceptances `-2`. -/
def ieee5BusNetwork : ACPowerNetwork (Fin 5) where
  lines := ieee5BusLines
  cond := Matrix.of fun k l ↦ if (k, l) ∈ ieee5BusLines then 1 else 0
  susc := Matrix.of fun k l ↦ if (k, l) ∈ ieee5BusLines then -2 else 0
  genBuses := {0, 2, 3, 4}
  demBuses := {1, 2, 3}

lemma ieee5BusNetwork_def :
    ieee5BusNetwork =
      { lines := ieee5BusLines
        cond := Matrix.of fun k l ↦ if (k, l) ∈ ieee5BusLines then 1 else 0
        susc := Matrix.of fun k l ↦ if (k, l) ∈ ieee5BusLines then -2 else 0
        genBuses := {0, 2, 3, 4}
        demBuses := {1, 2, 3} } := rfl

/-- Branch conductances and susceptances of `ieee5BusNetwork` vanish off `ieee5BusNetwork.lines`. -/
theorem isLineSupported_ieee5BusNetwork : ieee5BusNetwork.IsLineSupported := by
  intro k l _ hnot
  have hnot' : (k, l) ∉ ieee5BusLines := hnot
  simp [ieee5BusNetwork, hnot']

/-- `ieee5BusNetwork` is an undirected symmetric AC power network. -/
theorem isSymmetricNetwork_ieee5BusNetwork : ieee5BusNetwork.IsSymmetricNetwork := by
  have hLines :
      ∀ k l : Fin 5, (k, l) ∈ ieee5BusLines ↔ (l, k) ∈ ieee5BusLines := by decide
  refine ⟨hLines, ?_, ?_⟩
  · ext k l
    simp only [ieee5BusNetwork, Matrix.transpose_apply, Matrix.of_apply, hLines l k]
  · ext k l
    simp only [ieee5BusNetwork, Matrix.transpose_apply, Matrix.of_apply, hLines l k]

/-- `ieee5BusNetwork` has `4` generator buses. -/
theorem card_genBuses_ieee5BusNetwork : ieee5BusNetwork.genBuses.card = 4 := by decide

/-- `ieee5BusNetwork` has `3` demand buses. -/
theorem card_demBuses_ieee5BusNetwork : ieee5BusNetwork.demBuses.card = 3 := by decide

/-- All branch conductances in `ieee5BusNetwork` are nonnegative. -/
theorem cond_nonneg_ieee5BusNetwork (k l : Fin 5) :
    0 ≤ ieee5BusNetwork.cond k l := by
  simp only [ieee5BusNetwork, Matrix.of_apply]
  split_ifs <;> norm_num

/-- All branch susceptances in `ieee5BusNetwork` are nonpositive (inductive). -/
theorem susc_nonpos_ieee5BusNetwork (k l : Fin 5) :
    ieee5BusNetwork.susc k l ≤ 0 := by
  simp only [ieee5BusNetwork, Matrix.of_apply]
  split_ifs <;> norm_num

/-- Slack-normalized voltage-angle state on `ieee5BusNetwork` with voltage `2` at bus `1` and `1`
at all other buses, and zero phase angle everywhere. -/
def ieee5BusSampleState : ACBusState (Fin 5) where
  volt k := if k = 1 then 2 else 1
  angle _ := 0

/-- `ieee5BusSampleState` satisfies the slack-bus reference condition at bus `0` with unit
reference voltage. -/
theorem isSlackFixed_ieee5BusSampleState :
    ieee5BusSampleState.IsSlackFixed 1 0 := by
  simp [ieee5BusSampleState]

/-- `ieee5BusSampleState` incurs strictly positive total active power loss across
`ieee5BusNetwork`. -/
theorem sum_nodalActiveFlow_ieee5BusSampleState_pos :
    0 < ∑ k : Fin 5, ieee5BusNetwork.nodalActiveFlow ieee5BusSampleState k := by
  have h2 := two_mul_sum_nodalActiveFlow_eq isSymmetricNetwork_ieee5BusNetwork ieee5BusSampleState
  have hmem : ((0 : Fin 5), (1 : Fin 5)) ∈ ieee5BusNetwork.lines := by decide
  let lossTerm : Fin 5 × Fin 5 → ℝ := fun p ↦
    ieee5BusNetwork.cond p.1 p.2 *
      ((ieee5BusSampleState.volt p.1 * Real.cos (ieee5BusSampleState.angle p.1) -
          ieee5BusSampleState.volt p.2 * Real.cos (ieee5BusSampleState.angle p.2)) ^ 2 +
        (ieee5BusSampleState.volt p.1 * Real.sin (ieee5BusSampleState.angle p.1) -
          ieee5BusSampleState.volt p.2 * Real.sin (ieee5BusSampleState.angle p.2)) ^ 2)
  have hle : lossTerm ((0 : Fin 5), (1 : Fin 5)) ≤ ∑ p ∈ ieee5BusNetwork.lines, lossTerm p :=
    Finset.single_le_sum
      (fun p _ ↦ mul_nonneg (cond_nonneg_ieee5BusNetwork p.1 p.2) (by positivity)) hmem
  have hterm : lossTerm ((0 : Fin 5), (1 : Fin 5)) = 1 := by
    have hmem' : ((0 : Fin 5), (1 : Fin 5)) ∈ ieee5BusLines := hmem
    simp only [lossTerm, ieee5BusNetwork, Matrix.of_apply, hmem', ↓reduceIte,
      ieee5BusSampleState, Real.cos_zero, Real.sin_zero]
    norm_num
  change 2 * ∑ k : Fin 5, ieee5BusNetwork.nodalActiveFlow ieee5BusSampleState k =
      ∑ p ∈ ieee5BusNetwork.lines, lossTerm p at h2
  linarith

end IEEE5Bus

end Papers.arxiv_2211_06135
