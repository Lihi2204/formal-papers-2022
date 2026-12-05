module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lizuo Liu, Wei Cai, "DeepPropNet -- A
   Recursive Deep Propagator Neural Network for Learning Evolution PDE Operators",
   arXiv:2202.13429, https://arxiv.org/abs/2202.13429v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Causality-DeepONet, Spatial Fourier POD Basis, and Modal Wave PDE Decoupling

This module formalizes the Causality-DeepONet and Causality POD-DeepONet (CPOD-DeepONet)
architectures from Liu and Cai (*DeepPropNet -- A Recursive Deep Propagator Neural Network for
Learning Evolution PDE Operators*, `arXiv:2202.13429`, Section 2 `\label{sec:cpod}`), together with
spatial trigonometric expansions and modal harmonic-oscillator decoupling for the constant-speed
one-dimensional inhomogeneous wave equation.

## Main declarations

1. **Causal step count, retarded sampling, and `CausalityDeepONet`**:
   - `causalStepCount` and its properties (`causalStepCount_nonpos`, `causalStepCount_zero`,
     `causalStepCount_pos`, `causalStepCount_mono`, `causalStepCount_le_iff`,
     `causalStepCount_eq_of_mem_Ioc`);
   - `causalInputSum`, `causalInputSum_congr_prefix`, `causalInputSum_eq_of_causalStepCount_eq`;
   - `CausalityDeepONet`, `CausalityDeepONet.eval`, `CausalityDeepONet.eval_eq_of_eq_prefix`
     (causal invariance under future perturbations), `CausalityDeepONet.continuousOn_eval_Ioc`
     (piecewise continuity on each step interval `(r * h, (r + 1) * h]`), and the ReLU witness
     `exists_causalityDeepONet_nontrivial`.
2. **Spatial 1-periodic Fourier/POD basis and expansions**:
   - `fourierBasisVec`, `fourierBasisVec_periodic`, `contDiff_fourierBasisVec`;
   - `fourierSeriesEval`, `fourierCoeffVec`, `fourierSeriesEval_eq_dotProduct`,
     `fourierSeriesEval_periodic_x`, `contDiff_fourierSeriesEval_x`.
3. **CPOD-DeepONet and Algorithm 1 Einstein summation**:
   - `CPODDeepONet`, `CPODDeepONet.reluNet`, `CPODDeepONet.branchNet`,
     `CPODDeepONet.trunkNet`, `CPODDeepONet.eval`, `einsumBxnBtn`, `CPODDeepONet.einsumEval`;
   - `CPODDeepONet.einsumEval_eq_eval`, `CPODDeepONet.eval_eq_of_eq_prefix`,
     `CPODDeepONet.eval_periodic_x`, `CPODDeepONet.contDiff_eval_x`,
     `CPODDeepONet.continuousOn_eval_t_Ioc`, and the ReLU witness `exists_cpodDeepONet_nontrivial`.
4. **Fourier modal decoupling for the constant-speed 1D wave equation**:
   - `wave_pde_residual_eq_fourierSeries`: explicit Fourier expansion of
     `\partial_t^2 u - c^2 \partial_x^2 u - f`;
   - `wave_pde_fourier_coeff_ode`: modal harmonic-oscillator ODEs imply `u` solves the wave PDE
     everywhere;
   - `wave_pde_modal_witness`: concrete trigonometric solution witness.

## Source correspondence

From `DeepPropNet6.tex`, Section 2:

- `\eqref{operator_appro}`: `causalStepCount`, `causalInputSum`, `CausalityDeepONet`,
  `CausalityDeepONet.eval`, `CausalityDeepONet.eval_eq_of_eq_prefix`,
  `CausalityDeepONet.continuousOn_eval_Ioc`.
- `\eqref{1drhs}`, `\eqref{1dsol}`, `\eqref{basis}`: `fourierBasisVec`, `fourierCoeffVec`,
  `fourierSeriesEval`, `fourierSeriesEval_eq_dotProduct`.
- `\eqref{cpod}`, `\eqref{branch_cpod}`, `\eqref{trunk_cpod}`, `\ref{alg:CPOD-DeepONet}`:
  `CPODDeepONet`, `CPODDeepONet.branchNet`, `CPODDeepONet.trunkNet`, `CPODDeepONet.eval`,
  `CPODDeepONet.einsumEval`, `CPODDeepONet.einsumEval_eq_eval`.
- Constant-speed 1D wave equation `\eqref{1dwave}` on Fourier expansions `\eqref{1drhs}` and
  `\eqref{1dsol}`: `wave_pde_residual_eq_fourierSeries`, `wave_pde_fourier_coeff_ode`.

## Formalization Notes

None for the architectural definitions and modal decoupling identities in this module. (Display
subscripts in `\eqref{basis}` and Algorithm 1 use `N` or omit `\pi` in one final term where
`2 * M + 1` modes with frequency `2 * m * \pi` are used consistently in `\eqref{1dsol}` and the
numerical sections.)
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2202_13429

/-! ### Part 1: Causal Step Count, Retarded Sampling, and Causality-DeepONet -/

section CausalStep

/-- Number of retarded sampling steps `Int.toNat ⌈t / h⌉` active at evaluation time `t` for
time step `h`. -/
def causalStepCount (h t : ℝ) : ℕ := Int.toNat ⌈t / h⌉

lemma causalStepCount_def (h t : ℝ) : causalStepCount h t = Int.toNat ⌈t / h⌉ := rfl

/-- For positive step size `h > 0` and nonpositive evaluation time `t ≤ 0`, zero sampling steps
are active. -/
theorem causalStepCount_nonpos {h t : ℝ} (hh : 0 < h) (ht : t ≤ 0) :
    causalStepCount h t = 0 := by
  rw [causalStepCount_def]
  exact Int.toNat_of_nonpos (Int.ceil_nonpos.mpr (div_nonpos_of_nonpos_of_nonneg ht hh.le))

/-- At evaluation time `t = 0`, zero sampling steps are active. -/
@[simp, grind =]
theorem causalStepCount_zero (h : ℝ) : causalStepCount h 0 = 0 := by
  simp [causalStepCount_def]

/-- For `h > 0` and strictly positive evaluation time `t > 0`, at least one sampling step is
active. -/
theorem causalStepCount_pos {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    0 < causalStepCount h t := by
  rw [causalStepCount_def]
  have hceil : (0 : ℤ) < ⌈t / h⌉ := Int.ceil_pos.mpr (div_pos ht hh)
  omega

/-- Monotonicity of `causalStepCount h` with respect to evaluation time `t` when `0 < h`. -/
theorem causalStepCount_mono {h : ℝ} (hh : 0 < h) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    causalStepCount h t₁ ≤ causalStepCount h t₂ := by
  rw [causalStepCount_def, causalStepCount_def]
  exact Int.toNat_le_toNat (Int.ceil_mono (div_le_div_of_nonneg_right ht hh.le))

/-- Characterization `causalStepCount h t ≤ k ↔ t ≤ k * h` for positive step size `0 < h`. -/
theorem causalStepCount_le_iff {h t : ℝ} (hh : 0 < h) (k : ℕ) :
    causalStepCount h t ≤ k ↔ t ≤ (k : ℝ) * h := by
  rw [causalStepCount_def, Int.toNat_le, Int.ceil_le, Int.cast_natCast, div_le_iff₀ hh]

/-- On each half-open time-step interval `(r * h, (r + 1) * h]` with `0 < h`, the active causal
step count equals `r + 1`. -/
theorem causalStepCount_eq_of_mem_Ioc {h t : ℝ} (hh : 0 < h) (r : ℕ)
    (ht : t ∈ Set.Ioc ((r : ℝ) * h) (((r : ℝ) + 1) * h)) :
    causalStepCount h t = r + 1 := by
  have hlt : ((r + 1 : ℤ) : ℝ) - 1 < t / h := by
    rw [lt_div_iff₀ hh]
    simpa [Int.cast_add, Int.cast_natCast] using ht.1
  have hle : t / h ≤ ((r + 1 : ℤ) : ℝ) := by
    rw [div_le_iff₀ hh]
    simpa [Int.cast_add, Int.cast_natCast] using ht.2
  have hceil : ⌈t / h⌉ = (r + 1 : ℤ) := Int.ceil_eq_iff.mpr ⟨hlt, hle⟩
  rw [causalStepCount_def, hceil]
  omega

/-- Retarded convolution input sum `∑_{j=1}^K w_{m - K + j} f(s_j)` truncated at
`K = min (causalStepCount h t) m`, indexed with 0-based `Fin m` weights `w` and sampling nodes
`nodes`. -/
def causalInputSum {m : ℕ} (h t : ℝ) (w : Fin m → ℝ) (nodes : Fin m → ℝ)
    (f : ℝ → ℝ) : ℝ :=
  ∑ j : Fin (min (causalStepCount h t) m),
    w ⟨m - min (causalStepCount h t) m + j.1,
      by have hm : min (causalStepCount h t) m ≤ m := Nat.min_le_right _ _; omega⟩ *
      f (nodes ⟨j.1, by have hm : min (causalStepCount h t) m ≤ m := Nat.min_le_right _ _; omega⟩)

lemma causalInputSum_def {m : ℕ} (h t : ℝ) (w : Fin m → ℝ) (nodes : Fin m → ℝ)
    (f : ℝ → ℝ) :
    causalInputSum h t w nodes f =
      ∑ j : Fin (min (causalStepCount h t) m),
        w ⟨m - min (causalStepCount h t) m + j.1,
          by have hm : min (causalStepCount h t) m ≤ m := Nat.min_le_right _ _; omega⟩ *
          f (nodes ⟨j.1,
            by have hm : min (causalStepCount h t) m ≤ m := Nat.min_le_right _ _; omega⟩) :=
  rfl

private lemma causalInputSum_unit_of_eq {m K : ℕ} (hK : K ≤ m) {h t : ℝ}
    (hc : causalStepCount h t = K) (nodes : Fin m → ℝ) (f : ℝ → ℝ) :
    causalInputSum h t (fun _ ↦ 1) nodes f =
      ∑ j : Fin K, f (nodes ⟨j.1, lt_of_lt_of_le j.2 hK⟩) := by
  have hmin : min (causalStepCount h t) m = K := by rw [hc, min_eq_left hK]
  rw [causalInputSum_def]
  refine Fintype.sum_equiv (finCongr hmin) _ _ fun j ↦ ?_
  simp [finCongr_apply]

/-- At nonpositive time `t ≤ 0` (for `0 < h`), the retarded convolution sum vanishes. -/
theorem causalInputSum_nonpos {m : ℕ} {h t : ℝ} (hh : 0 < h) (ht : t ≤ 0)
    (w : Fin m → ℝ) (nodes : Fin m → ℝ) (f : ℝ → ℝ) :
    causalInputSum h t w nodes f = 0 := by
  have hcnt : causalStepCount h t = 0 := causalStepCount_nonpos hh ht
  rw [causalInputSum_def]
  have hmin : min (causalStepCount h t) m = 0 := by simp [hcnt]
  rw [Fintype.sum_equiv (finCongr hmin) _ (fun _ ↦ (0 : ℝ)) (fun j ↦ Fin.elim0 (j.cast hmin))]
  simp

/-- Retarded sampling congruence: if `f₁` and `f₂` agree at all active prefix nodes
`j.1 < min (causalStepCount h t) m`, then their retarded convolution sums agree. -/
theorem causalInputSum_congr_prefix {m : ℕ} {h t : ℝ} (w : Fin m → ℝ)
    (nodes : Fin m → ℝ) {f₁ f₂ : ℝ → ℝ}
    (hf : ∀ j : Fin m, j.1 < min (causalStepCount h t) m → f₁ (nodes j) = f₂ (nodes j)) :
    causalInputSum h t w nodes f₁ = causalInputSum h t w nodes f₂ := by
  rw [causalInputSum_def, causalInputSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hm : min (causalStepCount h t) m ≤ m := Nat.min_le_right _ _
  have hj := hf ⟨j.1, by omega⟩ j.2
  rw [hj]

/-- If two evaluation times `t₁` and `t₂` yield the same active causal step count, then their
retarded convolution sums are equal. -/
theorem causalInputSum_eq_of_causalStepCount_eq {m : ℕ} {h t₁ t₂ : ℝ}
    (hc : causalStepCount h t₁ = causalStepCount h t₂) (w : Fin m → ℝ)
    (nodes : Fin m → ℝ) (f : ℝ → ℝ) :
    causalInputSum h t₁ w nodes f = causalInputSum h t₂ w nodes f := by
  have hmin : min (causalStepCount h t₁) m = min (causalStepCount h t₂) m := by rw [hc]
  rw [causalInputSum_def, causalInputSum_def]
  refine Fintype.sum_equiv (finCongr hmin) _ _ fun j ↦ ?_
  simp [finCongr_apply, hmin]

end CausalStep

section CausalityDeepONetSection

/-- Single-channel Causality-DeepONet operator architecture mapping a scalar history `f` and
evaluation time `t` to a scalar prediction using `N` trunk modes, `M` branch units, and `m`
retarded sampling nodes. -/
@[ext]
structure CausalityDeepONet (N M m : ℕ) where
  /-- Sampling time step size `h > 0`. -/
  h : ℝ
  /-- Positivity of the sampling time step size `h`. -/
  h_pos : 0 < h
  /-- Sensor sampling nodes `s_j` for `j : Fin m`. -/
  nodes : Fin m → ℝ
  /-- Linear branch readout coefficients `c_i^k`. -/
  c : Fin N → Fin M → ℝ
  /-- Retarded branch kernel weights `\xi_{ij}^k`. -/
  xi : Fin N → Fin M → Fin m → ℝ
  /-- Trunk frequency weights `\omega_k`. -/
  omega : Fin N → ℝ
  /-- Trunk bias weights `\zeta_k`. -/
  zeta : Fin N → ℝ
  /-- Branch activation function `\sigma_b`. -/
  sigmaB : ℝ → ℝ
  /-- Trunk activation function `\sigma_{trk}`. -/
  sigmaTrk : ℝ → ℝ

namespace CausalityDeepONet

/-- Pointwise evaluation of a `CausalityDeepONet` on input function `f : ℝ → ℝ` at time
`t : ℝ`. -/
def eval {N M m : ℕ} (net : CausalityDeepONet N M m) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin N,
    (∑ i : Fin M,
      net.c k i * net.sigmaB (causalInputSum net.h t (net.xi k i) net.nodes f)) *
    net.sigmaTrk (net.omega k * t + net.zeta k)

lemma eval_def {N M m : ℕ} (net : CausalityDeepONet N M m) (f : ℝ → ℝ) (t : ℝ) :
    net.eval f t =
      ∑ k : Fin N,
        (∑ i : Fin M,
          net.c k i * net.sigmaB (causalInputSum net.h t (net.xi k i) net.nodes f)) *
        net.sigmaTrk (net.omega k * t + net.zeta k) :=
  rfl

/-- Expanded double-sum form of `CausalityDeepONet.eval`. -/
theorem eval_eq_double_sum {N M m : ℕ} (net : CausalityDeepONet N M m)
    (f : ℝ → ℝ) (t : ℝ) :
    net.eval f t =
      ∑ k : Fin N, ∑ i : Fin M,
        net.c k i * net.sigmaB (causalInputSum net.h t (net.xi k i) net.nodes f) *
          net.sigmaTrk (net.omega k * t + net.zeta k) := by
  rw [eval_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]

/-- **Causality theorem for `CausalityDeepONet`**: if two input functions `f₁` and `f₂` agree at
all prefix nodes `j` with `j.1 < min (causalStepCount net.h t) m`, then `net.eval f₁ t` equals
`net.eval f₂ t`. -/
theorem eval_eq_of_eq_prefix {N M m : ℕ} (net : CausalityDeepONet N M m)
    {f₁ f₂ : ℝ → ℝ} {t : ℝ}
    (hf : ∀ j : Fin m, j.1 < min (causalStepCount net.h t) m →
      f₁ (net.nodes j) = f₂ (net.nodes j)) :
    net.eval f₁ t = net.eval f₂ t := by
  rw [eval_def, eval_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [causalInputSum_congr_prefix (net.xi k i) net.nodes hf]

/-- **Piecewise-step continuity of `CausalityDeepONet`**: whenever `net.sigmaTrk` is continuous,
`t ↦ net.eval f t` is continuous on every half-open step interval `(r * net.h, (r + 1) * net.h]`.
-/
theorem continuousOn_eval_Ioc {N M m : ℕ} (net : CausalityDeepONet N M m)
    (f : ℝ → ℝ) (r : ℕ) (hTrk : Continuous net.sigmaTrk) :
    ContinuousOn (net.eval f)
      (Set.Ioc ((r : ℝ) * net.h) (((r : ℝ) + 1) * net.h)) := by
  let tRef : ℝ := ((r : ℝ) + 1) * net.h
  have htRef : tRef ∈ Set.Ioc ((r : ℝ) * net.h) (((r : ℝ) + 1) * net.h) := by
    refine ⟨?_, le_rfl⟩
    nlinarith [net.h_pos]
  have hRefCnt : causalStepCount net.h tRef = r + 1 :=
    causalStepCount_eq_of_mem_Ioc net.h_pos r htRef
  let g : ℝ → ℝ := fun t ↦
    ∑ k : Fin N,
      (∑ i : Fin M,
        net.c k i * net.sigmaB (causalInputSum net.h tRef (net.xi k i) net.nodes f)) *
      net.sigmaTrk (net.omega k * t + net.zeta k)
  have hg_cont : Continuous g := by
    refine continuous_finsetSum Finset.univ fun k _ ↦ Continuous.mul continuous_const ?_
    exact hTrk.comp (by fun_prop)
  refine hg_cont.continuousOn.congr fun t ht ↦ ?_
  have htCnt : causalStepCount net.h t = causalStepCount net.h tRef :=
    (causalStepCount_eq_of_mem_Ioc net.h_pos r ht).trans hRefCnt.symm
  rw [eval_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [causalInputSum_eq_of_causalStepCount_eq htCnt]

/-- Continuity of `CausalityDeepONet.eval` on `(r * net.h, (r + 1) * net.h]` for ReLU trunk
activations. -/
theorem continuousOn_eval_Ioc_relu {N M m : ℕ} (net : CausalityDeepONet N M m)
    (f : ℝ → ℝ) (r : ℕ) (hTrk : net.sigmaTrk = NeuralNetwork.relu) :
    ContinuousOn (net.eval f)
      (Set.Ioc ((r : ℝ) * net.h) (((r : ℝ) + 1) * net.h)) :=
  net.continuousOn_eval_Ioc f r (hTrk ▸ NeuralNetwork.continuous_relu)

/-- Continuity of `CausalityDeepONet.eval` on the nonpositive half-line `(-∞, 0]` when
`net.sigmaTrk` is continuous. -/
theorem continuousOn_eval_Iic_zero {N M m : ℕ} (net : CausalityDeepONet N M m)
    (f : ℝ → ℝ) (hTrk : Continuous net.sigmaTrk) :
    ContinuousOn (net.eval f) (Set.Iic (0 : ℝ)) := by
  let g : ℝ → ℝ := fun t ↦
    ∑ k : Fin N,
      (∑ i : Fin M, net.c k i * net.sigmaB 0) *
        net.sigmaTrk (net.omega k * t + net.zeta k)
  have hg_cont : Continuous g := by
    refine continuous_finsetSum Finset.univ fun k _ ↦ Continuous.mul continuous_const ?_
    exact hTrk.comp (by fun_prop)
  refine hg_cont.continuousOn.congr fun t ht ↦ ?_
  rw [eval_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [causalInputSum_nonpos net.h_pos ht]

end CausalityDeepONet

private lemma causalStepCount_one_nat (n : ℕ) : causalStepCount 1 (n : ℝ) = n := by
  simp [causalStepCount_def]

/-- Nontrivial witness instantiating `CausalityDeepONet` with `NeuralNetwork.relu` activations,
demonstrating nonzero output, exact causal invariance when two signals agree on past prefix nodes
and differ at a future node, and sensitivity once evaluation time reaches the future node. -/
theorem exists_causalityDeepONet_nontrivial :
    ∃ (net : CausalityDeepONet 2 2 3) (f₁ f₂ : ℝ → ℝ) (t₁ t₂ : ℝ),
      net.sigmaB = NeuralNetwork.relu ∧
      net.sigmaTrk = NeuralNetwork.relu ∧
      (∀ j : Fin 3, j.1 < min (causalStepCount net.h t₁) 3 →
        f₁ (net.nodes j) = f₂ (net.nodes j)) ∧
      f₁ (net.nodes 2) ≠ f₂ (net.nodes 2) ∧
      net.eval f₁ t₁ ≠ 0 ∧
      net.eval f₁ t₁ = net.eval f₂ t₁ ∧
      net.eval f₁ t₂ ≠ net.eval f₂ t₂ := by
  classical
  let net : CausalityDeepONet 2 2 3 := {
    h := 1
    h_pos := zero_lt_one
    nodes := fun j ↦ (j.1 : ℝ)
    c := fun _ _ ↦ 1
    xi := fun _ _ _ ↦ 1
    omega := fun _ ↦ 1
    zeta := fun _ ↦ 0
    sigmaB := NeuralNetwork.relu
    sigmaTrk := NeuralNetwork.relu
  }
  let f₁ : ℝ → ℝ := fun _ ↦ 1
  let f₂ : ℝ → ℝ := fun x ↦ if x ≤ (3 : ℝ) / 2 then 1 else 5
  have hcnt2 : causalStepCount 1 (2 : ℝ) = 2 := causalStepCount_one_nat 2
  have hcnt3 : causalStepCount 1 (3 : ℝ) = 3 := causalStepCount_one_nat 3
  have hagree : ∀ j : Fin 3, j.1 < min (causalStepCount net.h 2) 3 →
      f₁ (net.nodes j) = f₂ (net.nodes j) := by
    intro j hj
    have hj_lt : j.1 < 2 := by simpa [net, hcnt2] using hj
    have hj_le : (j.1 : ℝ) ≤ (3 : ℝ) / 2 := by
      have h1 : (j.1 : ℝ) ≤ 1 := by exact_mod_cast (by omega : j.1 ≤ 1)
      linarith
    simp [net, f₁, f₂, hj_le]
  refine ⟨net, f₁, f₂, 2, 3, rfl, rfl, hagree, ?_, ?_, ?_, ?_⟩
  · simp [net, f₁, f₂]; norm_num
  · have hs1 : causalInputSum 1 2 (fun _ ↦ 1) net.nodes f₁ = 2 := by
      rw [causalInputSum_unit_of_eq (by decide : 2 ≤ 3) hcnt2 net.nodes f₁]
      simp [f₁]
    rw [CausalityDeepONet.eval_def]
    simp only [net] at hs1 ⊢
    simp only [hs1, NeuralNetwork.relu_eq_self_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul, add_zero]
    norm_num
  · exact net.eval_eq_of_eq_prefix hagree
  · have hs1 : causalInputSum 1 3 (fun _ ↦ 1) net.nodes f₁ = 3 := by
      rw [causalInputSum_unit_of_eq (le_refl 3) hcnt3 net.nodes f₁]
      simp [f₁]
    have hs2 : causalInputSum 1 3 (fun _ ↦ 1) net.nodes f₂ = 7 := by
      rw [causalInputSum_unit_of_eq (le_refl 3) hcnt3 net.nodes f₂, Fin.sum_univ_three]
      simp only [net, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, f₂]
      norm_num
    rw [CausalityDeepONet.eval_def, CausalityDeepONet.eval_def]
    simp only [net] at hs1 hs2 ⊢
    simp only [hs1, hs2,
      NeuralNetwork.relu_eq_self_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      NeuralNetwork.relu_eq_self_of_nonneg (by norm_num : (0 : ℝ) ≤ 7),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul, add_zero]
    norm_num

end CausalityDeepONetSection

/-! ### Part 2: Spatial 1-Periodic Fourier/POD Basis and Expansions -/

section FourierBasis

private lemma sum_fin_two_mul_succ (M : ℕ) (g : Fin (2 * M + 1) → ℝ) :
    ∑ p : Fin (2 * M + 1), g p =
      g 0 + ∑ k : Fin M, (g ⟨2 * k.1 + 1, by omega⟩ + g ⟨2 * k.1 + 2, by omega⟩) := by
  induction M with
  | zero =>
    simp
  | succ M ih =>
    have hstep1 := Fin.sum_univ_castSucc (n := 2 * M + 2) (fun p ↦ g ⟨p.1, by omega⟩)
    have hstep2 := Fin.sum_univ_castSucc (n := 2 * M + 1) (fun p ↦ g ⟨p.1, by omega⟩)
    have ih' := ih (fun p ↦ g ⟨p.1, by omega⟩)
    have hrhs := Fin.sum_univ_castSucc (n := M)
      (fun k ↦ g ⟨2 * k.1 + 1, by omega⟩ + g ⟨2 * k.1 + 2, by omega⟩)
    have hlhs : ∑ p : Fin (2 * (M + 1) + 1), g p =
        ∑ p : Fin (2 * M + 2 + 1), g ⟨p.1, by omega⟩ :=
      Fintype.sum_equiv (finCongr (by omega : 2 * (M + 1) + 1 = 2 * M + 2 + 1)) _ _
        fun p ↦ rfl
    rw [hlhs, hstep1]
    have hcast2 : (∑ i : Fin (2 * M + 2), g ⟨i.castSucc.1, by omega⟩) =
        ∑ p : Fin (2 * M + 2), g ⟨p.1, by omega⟩ := rfl
    rw [hcast2, hstep2]
    have hcast1 : (∑ i : Fin (2 * M + 1), g ⟨i.castSucc.1, by omega⟩) =
        ∑ p : Fin (2 * M + 1), g ⟨p.1, by omega⟩ := rfl
    rw [hcast1, ih', hrhs]
    have h0 : g ⟨(0 : Fin (2 * M + 1)).1, by omega⟩ = g 0 := congrArg g (Fin.ext rfl)
    have hl1 : g ⟨(Fin.last (2 * M + 1)).1, by omega⟩ = g ⟨2 * M + 1, by omega⟩ :=
      congrArg g (Fin.ext (by simp))
    have hl2 : g ⟨(Fin.last (2 * M + 2)).1, by omega⟩ = g ⟨2 * M + 2, by omega⟩ :=
      congrArg g (Fin.ext (by simp))
    have hm1 : g ⟨2 * (Fin.last M).1 + 1, by omega⟩ = g ⟨2 * M + 1, by omega⟩ :=
      congrArg g (Fin.ext (by simp))
    have hm2 : g ⟨2 * (Fin.last M).1 + 2, by omega⟩ = g ⟨2 * M + 2, by omega⟩ :=
      congrArg g (Fin.ext (by simp))
    have hsum : (∑ k : Fin M,
        (g ⟨(⟨2 * k.1 + 1, by omega⟩ : Fin (2 * M + 1)).1, by omega⟩ +
         g ⟨(⟨2 * k.1 + 2, by omega⟩ : Fin (2 * M + 1)).1, by omega⟩)) =
        ∑ k : Fin M, (g ⟨2 * k.1 + 1, by omega⟩ + g ⟨2 * k.1 + 2, by omega⟩) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hs1 : g ⟨(⟨2 * k.1 + 1, by omega⟩ : Fin (2 * M + 1)).1, by omega⟩ =
          g ⟨2 * k.1 + 1, by omega⟩ := congrArg g (Fin.ext rfl)
      have hs2 : g ⟨(⟨2 * k.1 + 2, by omega⟩ : Fin (2 * M + 1)).1, by omega⟩ =
          g ⟨2 * k.1 + 2, by omega⟩ := congrArg g (Fin.ext rfl)
      rw [hs1, hs2]
    have hcastk : (∑ k : Fin M,
        (g ⟨2 * k.castSucc.1 + 1, by omega⟩ + g ⟨2 * k.castSucc.1 + 2, by omega⟩)) =
        ∑ k : Fin M, (g ⟨2 * k.1 + 1, by omega⟩ + g ⟨2 * k.1 + 2, by omega⟩) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 : g ⟨2 * k.castSucc.1 + 1, by omega⟩ = g ⟨2 * k.1 + 1, by omega⟩ :=
        congrArg g (Fin.ext (by simp))
      have hk2 : g ⟨2 * k.castSucc.1 + 2, by omega⟩ = g ⟨2 * k.1 + 2, by omega⟩ :=
        congrArg g (Fin.ext (by simp))
      rw [hk1, hk2]
    rw [h0, hl1, hl2, hm1, hm2, hsum, hcastk]
    ring

/-- Spatial 1-periodic Fourier POD basis vector of length `2 * M + 1`:
`[1, cos(2π x), sin(2π x), ..., cos(2Mπ x), sin(2Mπ x)]`. -/
def fourierBasisVec (M : ℕ) (x : ℝ) : Fin (2 * M + 1) → ℝ := fun p ↦
  if p.1 = 0 then 1
  else if p.1 % 2 = 1 then
    Real.cos (2 * (((p.1 - 1) / 2 : ℕ) + 1 : ℝ) * Real.pi * x)
  else
    Real.sin (2 * (((p.1 - 1) / 2 : ℕ) + 1 : ℝ) * Real.pi * x)

lemma fourierBasisVec_def (M : ℕ) (x : ℝ) :
    fourierBasisVec M x = fun p ↦
      if p.1 = 0 then 1
      else if p.1 % 2 = 1 then
        Real.cos (2 * (((p.1 - 1) / 2 : ℕ) + 1 : ℝ) * Real.pi * x)
      else
        Real.sin (2 * (((p.1 - 1) / 2 : ℕ) + 1 : ℝ) * Real.pi * x) :=
  rfl

/-- Constant-mode component `0` of `fourierBasisVec M x` equals `1`. -/
@[simp, grind =]
lemma fourierBasisVec_zero (M : ℕ) (x : ℝ) : fourierBasisVec M x 0 = 1 := by
  simp [fourierBasisVec]

/-- Odd index `2 * k + 1` of `fourierBasisVec M x` equals `Real.cos (2 * (k + 1) * π * x)`. -/
@[simp, grind =]
lemma fourierBasisVec_odd {M : ℕ} (x : ℝ) (k : Fin M) :
    fourierBasisVec M x ⟨2 * k.1 + 1, by omega⟩ =
      Real.cos (2 * ((k.1 : ℝ) + 1) * Real.pi * x) := by
  have h1 : (2 * k.1 + 1) % 2 = 1 := by omega
  simp [fourierBasisVec, h1]

/-- Even nonzero index `2 * k + 2` of `fourierBasisVec M x` equals
`Real.sin (2 * (k + 1) * π * x)`. -/
@[simp, grind =]
lemma fourierBasisVec_even_succ {M : ℕ} (x : ℝ) (k : Fin M) :
    fourierBasisVec M x ⟨2 * k.1 + 2, by omega⟩ =
      Real.sin (2 * ((k.1 : ℝ) + 1) * Real.pi * x) := by
  have h0 : 2 * k.1 + 2 ≠ 0 := by omega
  have h1 : (2 * k.1 + 2) % 2 ≠ 1 := by omega
  have h2 : (2 * k.1 + 1) / 2 = k.1 := by omega
  simp only [fourierBasisVec, h0, ↓reduceIte, h1, show 2 * k.1 + 2 - 1 = 2 * k.1 + 1 by omega, h2]

/-- The spatial Fourier basis vector `fourierBasisVec M` is 1-periodic in `x`. -/
theorem fourierBasisVec_periodic (M : ℕ) (x : ℝ) :
    fourierBasisVec M (x + 1) = fourierBasisVec M x := by
  ext p
  simp only [fourierBasisVec_def]
  split_ifs with hp0 hp1
  · rfl
  · set m : ℕ := (p.1 - 1) / 2 + 1
    have hm_cast : (((p.1 - 1) / 2 : ℕ) + 1 : ℝ) = (m : ℝ) := by push_cast [m]; rfl
    have harg : 2 * (m : ℝ) * Real.pi * (x + 1) =
        2 * (m : ℝ) * Real.pi * x + (m : ℝ) * (2 * Real.pi) := by ring
    rw [hm_cast, harg, Real.cos_add_nat_mul_two_pi]
  · set m : ℕ := (p.1 - 1) / 2 + 1
    have hm_cast : (((p.1 - 1) / 2 : ℕ) + 1 : ℝ) = (m : ℝ) := by push_cast [m]; rfl
    have harg : 2 * (m : ℝ) * Real.pi * (x + 1) =
        2 * (m : ℝ) * Real.pi * x + (m : ℝ) * (2 * Real.pi) := by ring
    rw [hm_cast, harg, Real.sin_add_nat_mul_two_pi]

/-- The spatial Fourier basis vector `x ↦ fourierBasisVec M x` is infinitely differentiable
(`ContDiff ℝ ⊤`). -/
theorem contDiff_fourierBasisVec (M : ℕ) : ContDiff ℝ ⊤ (fourierBasisVec M) := by
  rw [contDiff_pi]
  intro p
  simp only [fourierBasisVec_def]
  split_ifs with hp0 hp1
  · exact contDiff_const
  · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

/-- Truncated spatial 1-periodic Fourier series evaluation
`c₀(t) + ∑_{k=0}^{M-1} (cCos_k(t) cos(2(k+1)πx) + cSin_k(t) sin(2(k+1)πx))`. -/
def fourierSeriesEval (M : ℕ) (c₀ : ℝ → ℝ) (cCos cSin : Fin M → ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  c₀ t + ∑ k : Fin M,
    (cCos k t * Real.cos (2 * ((k.1 : ℝ) + 1) * Real.pi * x) +
     cSin k t * Real.sin (2 * ((k.1 : ℝ) + 1) * Real.pi * x))

lemma fourierSeriesEval_def (M : ℕ) (c₀ : ℝ → ℝ) (cCos cSin : Fin M → ℝ → ℝ)
    (x t : ℝ) :
    fourierSeriesEval M c₀ cCos cSin x t =
      c₀ t + ∑ k : Fin M,
        (cCos k t * Real.cos (2 * ((k.1 : ℝ) + 1) * Real.pi * x) +
         cSin k t * Real.sin (2 * ((k.1 : ℝ) + 1) * Real.pi * x)) :=
  rfl

/-- Packed `(2 * M + 1)`-dimensional Fourier coefficient vector at time `t`:
`[c₀(t), cCos_0(t), cSin_0(t), ..., cCos_{M-1}(t), cSin_{M-1}(t)]`. -/
def fourierCoeffVec (M : ℕ) (c₀ : ℝ → ℝ) (cCos cSin : Fin M → ℝ → ℝ) (t : ℝ) :
    Fin (2 * M + 1) → ℝ := fun p ↦
  if hp0 : p.1 = 0 then c₀ t
  else if p.1 % 2 = 1 then
    cCos ⟨(p.1 - 1) / 2, by omega⟩ t
  else
    cSin ⟨(p.1 - 1) / 2, by omega⟩ t

@[simp, grind =]
lemma fourierCoeffVec_zero (M : ℕ) (c₀ : ℝ → ℝ) (cCos cSin : Fin M → ℝ → ℝ) (t : ℝ) :
    fourierCoeffVec M c₀ cCos cSin t 0 = c₀ t := by
  simp [fourierCoeffVec]

@[simp, grind =]
lemma fourierCoeffVec_odd {M : ℕ} (c₀ : ℝ → ℝ) (cCos cSin : Fin M → ℝ → ℝ) (t : ℝ)
    (k : Fin M) :
    fourierCoeffVec M c₀ cCos cSin t ⟨2 * k.1 + 1, by omega⟩ = cCos k t := by
  have h1 : (2 * k.1 + 1) % 2 = 1 := by omega
  simp only [fourierCoeffVec, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, h1]
  exact congrArg (fun idx ↦ cCos idx t) (Fin.ext (by dsimp; omega))

@[simp, grind =]
lemma fourierCoeffVec_even_succ {M : ℕ} (c₀ : ℝ → ℝ) (cCos cSin : Fin M → ℝ → ℝ)
    (t : ℝ) (k : Fin M) :
    fourierCoeffVec M c₀ cCos cSin t ⟨2 * k.1 + 2, by omega⟩ = cSin k t := by
  have h0 : 2 * k.1 + 2 ≠ 0 := by omega
  have h1 : (2 * k.1 + 2) % 2 ≠ 1 := by omega
  simp only [fourierCoeffVec, h0, ↓reduceIte, h1]
  exact congrArg (fun idx ↦ cSin idx t) (Fin.ext (by dsimp; omega))

/-- Dot-product factorization of `fourierSeriesEval`: the truncated Fourier expansion equals the
Euclidean inner product of `fourierCoeffVec` and `fourierBasisVec`. -/
theorem fourierSeriesEval_eq_dotProduct (M : ℕ) (c₀ : ℝ → ℝ)
    (cCos cSin : Fin M → ℝ → ℝ) (x t : ℝ) :
    fourierSeriesEval M c₀ cCos cSin x t =
      ∑ p : Fin (2 * M + 1),
        fourierCoeffVec M c₀ cCos cSin t p * fourierBasisVec M x p := by
  rw [sum_fin_two_mul_succ, fourierCoeffVec_zero, fourierBasisVec_zero, mul_one,
    fourierSeriesEval_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fourierCoeffVec_odd, fourierBasisVec_odd, fourierCoeffVec_even_succ,
    fourierBasisVec_even_succ]

/-- Spatial 1-periodicity of `fourierSeriesEval`. -/
theorem fourierSeriesEval_periodic_x (M : ℕ) (c₀ : ℝ → ℝ)
    (cCos cSin : Fin M → ℝ → ℝ) (x t : ℝ) :
    fourierSeriesEval M c₀ cCos cSin (x + 1) t =
      fourierSeriesEval M c₀ cCos cSin x t := by
  rw [fourierSeriesEval_eq_dotProduct, fourierSeriesEval_eq_dotProduct,
    fourierBasisVec_periodic]

/-- Spatial smoothness (`ContDiff ℝ ⊤`) of `x ↦ fourierSeriesEval M c₀ cCos cSin x t` for every
fixed time `t`. -/
theorem contDiff_fourierSeriesEval_x (M : ℕ) (c₀ : ℝ → ℝ)
    (cCos cSin : Fin M → ℝ → ℝ) (t : ℝ) :
    ContDiff ℝ ⊤ (fun x ↦ fourierSeriesEval M c₀ cCos cSin x t) := by
  simp_rw [fourierSeriesEval_eq_dotProduct]
  refine ContDiff.sum fun p _ ↦ ?_
  exact contDiff_const.mul (contDiff_pi.mp (contDiff_fourierBasisVec M) p)

private lemma sum_fin_pad (N d : ℕ) (g : Fin N → ℝ) :
    (∑ n : Fin N, g n) =
      ∑ m : Fin (N + d), if hm : m.1 < N then g ⟨m.1, hm⟩ else 0 := by
  induction d with
  | zero =>
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [n.2]
  | succ d ih =>
    rw [ih, show N + (d + 1) = (N + d) + 1 by omega, Fin.sum_univ_castSucc]
    simp

/-- Zero-padding an `N`-mode Fourier series to `M ≥ N` modes preserves its pointwise value. -/
theorem fourierSeriesEval_pad {N M : ℕ} (hNM : N ≤ M) (a₀ : ℝ → ℝ)
    (a b : Fin N → ℝ → ℝ) (x t : ℝ) :
    fourierSeriesEval N a₀ a b x t =
      fourierSeriesEval M a₀
        (fun m s ↦ if hm : m.1 < N then a ⟨m.1, hm⟩ s else 0)
        (fun m s ↦ if hm : m.1 < N then b ⟨m.1, hm⟩ s else 0) x t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNM
  rw [fourierSeriesEval_def, fourierSeriesEval_def]
  congr 1
  rw [sum_fin_pad N d]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : m.1 < N
  · simp [hm]
  · simp [hm]

end FourierBasis

/-! ### Part 3: CPOD-DeepONet and Algorithm 1 Einstein Summation -/

section CPODDeepONetSection

/-- Causality POD-DeepONet (CPOD-DeepONet) architecture mapping `2 * N + 1` forcing Fourier
coefficient time series `(a₀, a, b)` and evaluation point `(x, t)` to a scalar field via
`2 * M + 1` spatial Fourier POD modes and `m` retarded sampling nodes. -/
@[ext]
structure CPODDeepONet (N M m : ℕ) where
  /-- Sampling time step size `h > 0`. -/
  h : ℝ
  /-- Positivity of the sampling time step size `h`. -/
  h_pos : 0 < h
  /-- Sensor sampling nodes `s_j` for `j : Fin m`. -/
  nodes : Fin m → ℝ
  /-- Retarded branch weights `\xi_{i, j}^0` for the constant spatial forcing mode `a_0`. -/
  xi0 : Fin (2 * M + 1) → Fin m → ℝ
  /-- Retarded branch weights `\xi_{i, j}^{n, a}` for the cosine forcing modes `a_n`. -/
  xiCos : Fin (2 * M + 1) → Fin N → Fin m → ℝ
  /-- Retarded branch weights `\xi_{i, j}^{n, b}` for the sine forcing modes `b_n`. -/
  xiSin : Fin (2 * M + 1) → Fin N → Fin m → ℝ
  /-- Trunk frequency weights `\omega_i`. -/
  omega : Fin (2 * M + 1) → ℝ
  /-- Trunk bias weights `\zeta_i`. -/
  zeta : Fin (2 * M + 1) → ℝ
  /-- Branch activation function `\sigma_b`. -/
  sigmaB : ℝ → ℝ
  /-- Trunk activation function `\sigma_{trk}`. -/
  sigmaTrk : ℝ → ℝ

namespace CPODDeepONet

/-- Constructor for a ReLU-activated `CPODDeepONet` (`sigmaB = NeuralNetwork.relu` and
`sigmaTrk = NeuralNetwork.relu`). -/
def reluNet {N M m : ℕ} (h : ℝ) (h_pos : 0 < h) (nodes : Fin m → ℝ)
    (xi0 : Fin (2 * M + 1) → Fin m → ℝ)
    (xiCos xiSin : Fin (2 * M + 1) → Fin N → Fin m → ℝ)
    (omega zeta : Fin (2 * M + 1) → ℝ) : CPODDeepONet N M m where
  h := h
  h_pos := h_pos
  nodes := nodes
  xi0 := xi0
  xiCos := xiCos
  xiSin := xiSin
  omega := omega
  zeta := zeta
  sigmaB := NeuralNetwork.relu
  sigmaTrk := NeuralNetwork.relu

@[simp, grind =]
lemma reluNet_h {N M m : ℕ} (h : ℝ) (h_pos : 0 < h) (nodes : Fin m → ℝ)
    (xi0 : Fin (2 * M + 1) → Fin m → ℝ)
    (xiCos xiSin : Fin (2 * M + 1) → Fin N → Fin m → ℝ)
    (omega zeta : Fin (2 * M + 1) → ℝ) :
    (reluNet h h_pos nodes xi0 xiCos xiSin omega zeta).h = h := rfl

@[simp, grind =]
lemma reluNet_nodes {N M m : ℕ} (h : ℝ) (h_pos : 0 < h) (nodes : Fin m → ℝ)
    (xi0 : Fin (2 * M + 1) → Fin m → ℝ)
    (xiCos xiSin : Fin (2 * M + 1) → Fin N → Fin m → ℝ)
    (omega zeta : Fin (2 * M + 1) → ℝ) :
    (reluNet h h_pos nodes xi0 xiCos xiSin omega zeta).nodes = nodes := rfl

@[simp, grind =]
lemma reluNet_sigmaB {N M m : ℕ} (h : ℝ) (h_pos : 0 < h) (nodes : Fin m → ℝ)
    (xi0 : Fin (2 * M + 1) → Fin m → ℝ)
    (xiCos xiSin : Fin (2 * M + 1) → Fin N → Fin m → ℝ)
    (omega zeta : Fin (2 * M + 1) → ℝ) :
    (reluNet h h_pos nodes xi0 xiCos xiSin omega zeta).sigmaB = NeuralNetwork.relu := rfl

@[simp, grind =]
lemma reluNet_sigmaTrk {N M m : ℕ} (h : ℝ) (h_pos : 0 < h) (nodes : Fin m → ℝ)
    (xi0 : Fin (2 * M + 1) → Fin m → ℝ)
    (xiCos xiSin : Fin (2 * M + 1) → Fin N → Fin m → ℝ)
    (omega zeta : Fin (2 * M + 1) → ℝ) :
    (reluNet h h_pos nodes xi0 xiCos xiSin omega zeta).sigmaTrk = NeuralNetwork.relu := rfl

/-- Retarded multi-channel branch network output `\overrightarrow{\sigma}_{br}` in
`ℝ^{2 * M + 1}` evaluated on the forcing Fourier coefficients `(a₀, a, b)` at time `t`. -/
def branchNet {N M m : ℕ} (net : CPODDeepONet N M m)
    (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (t : ℝ) : Fin (2 * M + 1) → ℝ :=
  fun i ↦
    net.sigmaB
      (causalInputSum net.h t (net.xi0 i) net.nodes a₀ +
        ∑ n : Fin N,
          (causalInputSum net.h t (net.xiCos i n) net.nodes (a n) +
           causalInputSum net.h t (net.xiSin i n) net.nodes (b n)))

lemma branchNet_def {N M m : ℕ} (net : CPODDeepONet N M m)
    (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (t : ℝ) :
    net.branchNet a₀ a b t = fun i ↦
      net.sigmaB
        (causalInputSum net.h t (net.xi0 i) net.nodes a₀ +
          ∑ n : Fin N,
            (causalInputSum net.h t (net.xiCos i n) net.nodes (a n) +
             causalInputSum net.h t (net.xiSin i n) net.nodes (b n))) :=
  rfl

/-- Temporal trunk network output `\overrightarrow{\sigma}_{trk}(t)` in `ℝ^{2 * M + 1}`. -/
def trunkNet {N M m : ℕ} (net : CPODDeepONet N M m) (t : ℝ) :
    Fin (2 * M + 1) → ℝ :=
  fun i ↦ net.sigmaTrk (net.omega i * t + net.zeta i)

lemma trunkNet_def {N M m : ℕ} (net : CPODDeepONet N M m) (t : ℝ) :
    net.trunkNet t = fun i ↦ net.sigmaTrk (net.omega i * t + net.zeta i) :=
  rfl

/-- Pointwise CPOD-DeepONet evaluation
`(\overrightarrow{\sigma}_{br}(\overrightarrow{f}) \odot \overrightarrow{\sigma}_{trk}(t))
\cdot \overrightarrow{\sigma}_{basis}(x)`. -/
def eval {N M m : ℕ} (net : CPODDeepONet N M m)
    (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∑ i : Fin (2 * M + 1),
    (net.branchNet a₀ a b t i * net.trunkNet t i) * fourierBasisVec M x i

lemma eval_def {N M m : ℕ} (net : CPODDeepONet N M m)
    (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (x t : ℝ) :
    net.eval a₀ a b x t =
      ∑ i : Fin (2 * M + 1),
        (net.branchNet a₀ a b t i * net.trunkNet t i) * fourierBasisVec M x i :=
  rfl

/-- Generic Einstein summation contraction `Einsum('bxn,btn->bxt', yX, yT)` contracting a
`[B × Nx × K]` spatial tensor with a `[B × Nt × K]` temporal tensor along the mode axis `K`. -/
def einsumBxnBtn {B Nx Nt K : ℕ}
    (yX : Fin B → Fin Nx → Fin K → ℝ)
    (yT : Fin B → Fin Nt → Fin K → ℝ) :
    Fin B → Fin Nx → Fin Nt → ℝ :=
  fun batch ix it ↦ ∑ n : Fin K, yX batch ix n * yT batch it n

lemma einsumBxnBtn_def {B Nx Nt K : ℕ}
    (yX : Fin B → Fin Nx → Fin K → ℝ) (yT : Fin B → Fin Nt → Fin K → ℝ)
    (batch : Fin B) (ix : Fin Nx) (it : Fin Nt) :
    einsumBxnBtn yX yT batch ix it =
      ∑ n : Fin K, yX batch ix n * yT batch it n :=
  rfl

/-- Batched CPOD-DeepONet evaluation via outer-product Einstein summation
`Einsum('bxn,btn->bxt', y_x, y_t)` over batch size `B`, spatial grid count `Nx`, and time step
count `Nt`. -/
def einsumEval {N M m B Nx Nt : ℕ} (net : CPODDeepONet N M m)
    (a₀ : Fin B → ℝ → ℝ) (a b : Fin B → Fin N → ℝ → ℝ)
    (xGrid : Fin B → Fin Nx → ℝ) (tGrid : Fin B → Fin Nt → ℝ)
    (batch : Fin B) (ix : Fin Nx) (it : Fin Nt) : ℝ :=
  let yX : Fin B → Fin Nx → Fin (2 * M + 1) → ℝ :=
    fun batch' ix' ↦ fourierBasisVec M (xGrid batch' ix')
  let yT : Fin B → Fin Nt → Fin (2 * M + 1) → ℝ :=
    fun batch' it' i ↦
      net.branchNet (a₀ batch') (a batch') (b batch') (tGrid batch' it') i *
        net.trunkNet (tGrid batch' it') i
  einsumBxnBtn yX yT batch ix it

/-- Equivalence between batched Einstein-summation evaluation and pointwise CPOD-DeepONet
evaluation. -/
theorem einsumEval_eq_eval {N M m B Nx Nt : ℕ} (net : CPODDeepONet N M m)
    (a₀ : Fin B → ℝ → ℝ) (a b : Fin B → Fin N → ℝ → ℝ)
    (xGrid : Fin B → Fin Nx → ℝ) (tGrid : Fin B → Fin Nt → ℝ)
    (batch : Fin B) (ix : Fin Nx) (it : Fin Nt) :
    net.einsumEval a₀ a b xGrid tGrid batch ix it =
      net.eval (a₀ batch) (a batch) (b batch) (xGrid batch ix) (tGrid batch it) := by
  rw [einsumEval, einsumBxnBtn_def, eval_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Branch causality for `CPODDeepONet`: agreement of the forcing coefficient histories
`(a₀, a, b)` on all prefix nodes `j.1 < min (causalStepCount net.h t) m` implies identical
branch outputs at time `t`. -/
theorem branchNet_eq_of_eq_prefix {N M m : ℕ} (net : CPODDeepONet N M m)
    {a₀₁ a₀₂ : ℝ → ℝ} {a₁ a₂ b₁ b₂ : Fin N → ℝ → ℝ} (t : ℝ)
    (ha₀ : ∀ j : Fin m, j.1 < min (causalStepCount net.h t) m →
      a₀₁ (net.nodes j) = a₀₂ (net.nodes j))
    (hab : ∀ (n : Fin N) (j : Fin m), j.1 < min (causalStepCount net.h t) m →
      a₁ n (net.nodes j) = a₂ n (net.nodes j) ∧
      b₁ n (net.nodes j) = b₂ n (net.nodes j)) :
    net.branchNet a₀₁ a₁ b₁ t = net.branchNet a₀₂ a₂ b₂ t := by
  ext i
  rw [branchNet_def, branchNet_def]
  dsimp only
  congr 1
  rw [causalInputSum_congr_prefix (net.xi0 i) net.nodes ha₀]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [causalInputSum_congr_prefix (net.xiCos i n) net.nodes
        (fun j hj ↦ (hab n j hj).1),
      causalInputSum_congr_prefix (net.xiSin i n) net.nodes
        (fun j hj ↦ (hab n j hj).2)]

/-- **Causality theorem for `CPODDeepONet`**: if two forcing coefficient histories `(a₀₁, a₁, b₁)`
and `(a₀₂, a₂, b₂)` agree at all active prefix nodes `j.1 < min (causalStepCount net.h t) m`, then
their CPOD-DeepONet evaluations at `(x, t)` are equal. -/
theorem eval_eq_of_eq_prefix {N M m : ℕ} (net : CPODDeepONet N M m)
    {a₀₁ a₀₂ : ℝ → ℝ} {a₁ a₂ b₁ b₂ : Fin N → ℝ → ℝ} (x t : ℝ)
    (ha₀ : ∀ j : Fin m, j.1 < min (causalStepCount net.h t) m →
      a₀₁ (net.nodes j) = a₀₂ (net.nodes j))
    (hab : ∀ (n : Fin N) (j : Fin m), j.1 < min (causalStepCount net.h t) m →
      a₁ n (net.nodes j) = a₂ n (net.nodes j) ∧
      b₁ n (net.nodes j) = b₂ n (net.nodes j)) :
    net.eval a₀₁ a₁ b₁ x t = net.eval a₀₂ a₂ b₂ x t := by
  rw [eval_def, eval_def, net.branchNet_eq_of_eq_prefix t ha₀ hab]

/-- Spatial 1-periodicity of `CPODDeepONet.eval` in `x`. -/
theorem eval_periodic_x {N M m : ℕ} (net : CPODDeepONet N M m)
    (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (x t : ℝ) :
    net.eval a₀ a b (x + 1) t = net.eval a₀ a b x t := by
  rw [eval_def, eval_def, fourierBasisVec_periodic]

/-- Spatial smoothness (`ContDiff ℝ ⊤`) of `x ↦ net.eval a₀ a b x t` for every fixed time `t`.
-/
theorem contDiff_eval_x {N M m : ℕ} (net : CPODDeepONet N M m)
    (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (t : ℝ) :
    ContDiff ℝ ⊤ (fun x ↦ net.eval a₀ a b x t) := by
  simp_rw [eval_def]
  refine ContDiff.sum fun i _ ↦ ?_
  exact contDiff_const.mul (contDiff_pi.mp (contDiff_fourierBasisVec M) i)

/-- Piecewise-step continuity in `t` of `CPODDeepONet.eval` on `(r * net.h, (r + 1) * net.h]`
whenever `net.sigmaTrk` is continuous. -/
theorem continuousOn_eval_t_Ioc {N M m : ℕ} (net : CPODDeepONet N M m)
    (a₀ : ℝ → ℝ) (a b : Fin N → ℝ → ℝ) (x : ℝ) (r : ℕ)
    (hTrk : Continuous net.sigmaTrk) :
    ContinuousOn (fun t ↦ net.eval a₀ a b x t)
      (Set.Ioc ((r : ℝ) * net.h) (((r : ℝ) + 1) * net.h)) := by
  let tRef : ℝ := ((r : ℝ) + 1) * net.h
  have htRef : tRef ∈ Set.Ioc ((r : ℝ) * net.h) (((r : ℝ) + 1) * net.h) := by
    refine ⟨?_, le_rfl⟩
    nlinarith [net.h_pos]
  have hRefCnt : causalStepCount net.h tRef = r + 1 :=
    causalStepCount_eq_of_mem_Ioc net.h_pos r htRef
  let g : ℝ → ℝ := fun t ↦
    ∑ i : Fin (2 * M + 1),
      (net.branchNet a₀ a b tRef i * net.trunkNet t i) * fourierBasisVec M x i
  have hg_cont : Continuous g := by
    refine continuous_finsetSum Finset.univ fun i _ ↦ Continuous.mul ?_ continuous_const
    refine Continuous.mul continuous_const ?_
    exact hTrk.comp (by fun_prop)
  refine hg_cont.continuousOn.congr fun t ht ↦ ?_
  have htCnt : causalStepCount net.h t = causalStepCount net.h tRef :=
    (causalStepCount_eq_of_mem_Ioc net.h_pos r ht).trans hRefCnt.symm
  rw [eval_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  rw [branchNet_def, branchNet_def]
  dsimp only
  congr 1
  rw [causalInputSum_eq_of_causalStepCount_eq htCnt]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [causalInputSum_eq_of_causalStepCount_eq htCnt,
    causalInputSum_eq_of_causalStepCount_eq htCnt]

end CPODDeepONet

/-- Nontrivial witness instantiating `CPODDeepONet.reluNet` (`NeuralNetwork.relu` activations),
verifying nonzero prediction, spatial 1-periodicity, causal invariance under future perturbation
of forcing coefficients, and sensitivity once evaluation time advances to the future node. -/
theorem exists_cpodDeepONet_nontrivial :
    ∃ (net : CPODDeepONet 1 1 3) (a₀₁ a₀₂ : ℝ → ℝ) (a₁ a₂ b₁ b₂ : Fin 1 → ℝ → ℝ)
      (x t₁ t₂ : ℝ),
      net.sigmaB = NeuralNetwork.relu ∧
      net.sigmaTrk = NeuralNetwork.relu ∧
      (∀ j : Fin 3, j.1 < min (causalStepCount net.h t₁) 3 →
        a₀₁ (net.nodes j) = a₀₂ (net.nodes j)) ∧
      (∀ (n : Fin 1) (j : Fin 3), j.1 < min (causalStepCount net.h t₁) 3 →
        a₁ n (net.nodes j) = a₂ n (net.nodes j) ∧
        b₁ n (net.nodes j) = b₂ n (net.nodes j)) ∧
      a₀₁ (net.nodes 2) ≠ a₀₂ (net.nodes 2) ∧
      net.eval a₀₁ a₁ b₁ x t₁ ≠ 0 ∧
      net.eval a₀₁ a₁ b₁ (x + 1) t₁ = net.eval a₀₁ a₁ b₁ x t₁ ∧
      net.eval a₀₁ a₁ b₁ x t₁ = net.eval a₀₂ a₂ b₂ x t₁ ∧
      net.eval a₀₁ a₁ b₁ x t₂ ≠ net.eval a₀₂ a₂ b₂ x t₂ := by
  classical
  let nodes : Fin 3 → ℝ := fun j ↦ (j.1 : ℝ)
  let net : CPODDeepONet 1 1 3 :=
    CPODDeepONet.reluNet 1 zero_lt_one nodes
      (fun _ _ ↦ 1) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
  let a₀₁ : ℝ → ℝ := fun _ ↦ 1
  let a₀₂ : ℝ → ℝ := fun s ↦ if s ≤ (3 : ℝ) / 2 then 1 else 5
  let a₁ : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
  let b₁ : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
  have hcnt2 : causalStepCount 1 (2 : ℝ) = 2 := causalStepCount_one_nat 2
  have hcnt3 : causalStepCount 1 (3 : ℝ) = 3 := causalStepCount_one_nat 3
  have ha₀_agree : ∀ j : Fin 3, j.1 < min (causalStepCount net.h 2) 3 →
      a₀₁ (net.nodes j) = a₀₂ (net.nodes j) := by
    intro j hj
    have hj_lt : j.1 < 2 := by simpa [net, hcnt2] using hj
    have hj_le : (j.1 : ℝ) ≤ (3 : ℝ) / 2 := by
      have h1 : (j.1 : ℝ) ≤ 1 := by exact_mod_cast (by omega : j.1 ≤ 1)
      linarith
    simp [net, nodes, a₀₁, a₀₂, hj_le]
  have hab_agree : ∀ (n : Fin 1) (j : Fin 3), j.1 < min (causalStepCount net.h 2) 3 →
      a₁ n (net.nodes j) = a₁ n (net.nodes j) ∧
      b₁ n (net.nodes j) = b₁ n (net.nodes j) := fun _ _ _ ↦ ⟨rfl, rfl⟩
  have hzero_sum : ∀ (t : ℝ) (w : Fin 3 → ℝ),
      causalInputSum 1 t w nodes (fun _ ↦ 0) = 0 := by
    intro t w
    simp [causalInputSum_def]
  have hcos0 : fourierBasisVec 1 0 1 = 1 := by
    simpa using fourierBasisVec_odd (M := 1) 0 0
  have hsin0 : fourierBasisVec 1 0 2 = 0 := by
    simpa using fourierBasisVec_even_succ (M := 1) 0 0
  refine ⟨net, a₀₁, a₀₂, a₁, a₁, b₁, b₁, 0, 2, 3, rfl, rfl, ha₀_agree, hab_agree, ?_, ?_, ?_,
    ?_, ?_⟩
  · simp [net, nodes, a₀₁, a₀₂]; norm_num
  · have hsum : causalInputSum 1 2 (fun _ ↦ 1) nodes a₀₁ = 2 := by
      rw [causalInputSum_unit_of_eq (by decide : 2 ≤ 3) hcnt2 nodes a₀₁]
      simp [a₀₁]
    have hr2 : NeuralNetwork.relu 2 = 2 := NeuralNetwork.relu_eq_self_of_nonneg (by norm_num)
    simp only [CPODDeepONet.eval_def, CPODDeepONet.branchNet_def, CPODDeepONet.trunkNet_def,
      net, CPODDeepONet.reluNet, a₁, b₁, Fin.sum_univ_one, one_mul, hzero_sum, hsum, add_zero]
    rw [Fin.sum_univ_three]
    simp only [Fin.isValue, fourierBasisVec_zero, hcos0, hsin0]
    rw [hr2]
    norm_num
  · exact net.eval_periodic_x a₀₁ a₁ b₁ 0 2
  · exact net.eval_eq_of_eq_prefix 0 2 ha₀_agree hab_agree
  · have hsum1 : causalInputSum 1 3 (fun _ ↦ 1) nodes a₀₁ = 3 := by
      rw [causalInputSum_unit_of_eq (le_refl 3) hcnt3 nodes a₀₁]
      simp [a₀₁]
    have hsum2 : causalInputSum 1 3 (fun _ ↦ 1) nodes a₀₂ = 7 := by
      rw [causalInputSum_unit_of_eq (le_refl 3) hcnt3 nodes a₀₂, Fin.sum_univ_three]
      simp only [nodes, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, a₀₂]
      norm_num
    have hr3 : NeuralNetwork.relu 3 = 3 := NeuralNetwork.relu_eq_self_of_nonneg (by norm_num)
    have hr7 : NeuralNetwork.relu 7 = 7 := NeuralNetwork.relu_eq_self_of_nonneg (by norm_num)
    simp only [CPODDeepONet.eval_def, CPODDeepONet.branchNet_def, CPODDeepONet.trunkNet_def,
      net, CPODDeepONet.reluNet, a₁, b₁, Fin.sum_univ_one, one_mul, hzero_sum, hsum1, hsum2,
      add_zero]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.isValue, fourierBasisVec_zero, hcos0, hsin0]
    rw [hr3, hr7]
    norm_num

end CPODDeepONetSection

/-! ### Part 4: Fourier Modal Decoupling for the Constant-Speed 1D Wave Equation -/

section WaveModalDecoupling

private lemma hasDerivAt_fourierSeriesEval_t (M : ℕ) {ψ₀ : ℝ → ℝ}
    {ψ φ : Fin M → ℝ → ℝ}
    (hψ₀ : Differentiable ℝ ψ₀) (hψ : ∀ m : Fin M, Differentiable ℝ (ψ m))
    (hφ : ∀ m : Fin M, Differentiable ℝ (φ m)) (x t : ℝ) :
    HasDerivAt (fun s ↦ fourierSeriesEval M ψ₀ ψ φ x s)
      (fourierSeriesEval M (deriv ψ₀) (fun m ↦ deriv (ψ m)) (fun m ↦ deriv (φ m)) x t) t := by
  simp only [fourierSeriesEval_def]
  refine (hψ₀ t).hasDerivAt.add (HasDerivAt.fun_sum fun k _ ↦ ?_)
  exact (((hψ k t).hasDerivAt.mul_const _).add (((hφ k t).hasDerivAt.mul_const _)))

private lemma deriv_deriv_fourierSeriesEval_t (M : ℕ) {ψ₀ : ℝ → ℝ}
    {ψ φ : Fin M → ℝ → ℝ}
    (hψ₀ : ContDiff ℝ 2 ψ₀) (hψ : ∀ m : Fin M, ContDiff ℝ 2 (ψ m))
    (hφ : ∀ m : Fin M, ContDiff ℝ 2 (φ m)) (x t : ℝ) :
    deriv (deriv (fun s ↦ fourierSeriesEval M ψ₀ ψ φ x s)) t =
      fourierSeriesEval M (deriv (deriv ψ₀))
        (fun m ↦ deriv (deriv (ψ m))) (fun m ↦ deriv (deriv (φ m))) x t := by
  have hfirst : deriv (fun s ↦ fourierSeriesEval M ψ₀ ψ φ x s) =
      fun s ↦ fourierSeriesEval M (deriv ψ₀)
        (fun m ↦ deriv (ψ m)) (fun m ↦ deriv (φ m)) x s := by
    ext s
    exact (hasDerivAt_fourierSeriesEval_t M (hψ₀.differentiable two_ne_zero)
      (fun m ↦ (hψ m).differentiable two_ne_zero)
      (fun m ↦ (hφ m).differentiable two_ne_zero) x s).deriv
  rw [hfirst]
  exact (hasDerivAt_fourierSeriesEval_t M hψ₀.differentiable_deriv_two
    (fun m ↦ (hψ m).differentiable_deriv_two)
    (fun m ↦ (hφ m).differentiable_deriv_two) x t).deriv

private lemma hasDerivAt_const_mul_cos (a ω y : ℝ) :
    HasDerivAt (fun z ↦ a * Real.cos (ω * z)) (-ω * a * Real.sin (ω * y)) y := by
  have harg : HasDerivAt (fun z ↦ ω * z) ω y := by
    simpa using (hasDerivAt_id y).const_mul ω
  have hmul := harg.cos.const_mul a
  convert hmul using 1
  ring

private lemma hasDerivAt_const_mul_sin (b ω y : ℝ) :
    HasDerivAt (fun z ↦ b * Real.sin (ω * z)) (ω * b * Real.cos (ω * y)) y := by
  have harg : HasDerivAt (fun z ↦ ω * z) ω y := by
    simpa using (hasDerivAt_id y).const_mul ω
  have hmul := harg.sin.const_mul b
  convert hmul using 1
  ring

private lemma deriv_deriv_fourierSeriesEval_x (M : ℕ) (ψ₀ : ℝ → ℝ)
    (ψ φ : Fin M → ℝ → ℝ) (x t : ℝ) :
    deriv (deriv (fun y ↦ fourierSeriesEval M ψ₀ ψ φ y t)) x =
      fourierSeriesEval M (fun _ ↦ 0)
        (fun m s ↦ -((2 * ((m.1 : ℝ) + 1) * Real.pi) ^ 2 * ψ m s))
        (fun m s ↦ -((2 * ((m.1 : ℝ) + 1) * Real.pi) ^ 2 * φ m s)) x t := by
  have hfirst : deriv (fun y ↦ fourierSeriesEval M ψ₀ ψ φ y t) = fun y ↦
      fourierSeriesEval M (fun _ ↦ 0)
        (fun m s ↦ 2 * ((m.1 : ℝ) + 1) * Real.pi * φ m s)
        (fun m s ↦ -(2 * ((m.1 : ℝ) + 1) * Real.pi * ψ m s)) y t := by
    ext y
    have hd : HasDerivAt (fun z ↦ fourierSeriesEval M ψ₀ ψ φ z t)
        (0 + ∑ k : Fin M,
          (-(2 * ((k.1 : ℝ) + 1) * Real.pi) * ψ k t *
              Real.sin (2 * ((k.1 : ℝ) + 1) * Real.pi * y) +
            (2 * ((k.1 : ℝ) + 1) * Real.pi) * φ k t *
              Real.cos (2 * ((k.1 : ℝ) + 1) * Real.pi * y))) y := by
      refine (hasDerivAt_const y (ψ₀ t)).add (HasDerivAt.fun_sum fun k _ ↦ ?_)
      exact (hasDerivAt_const_mul_cos (ψ k t) (2 * ((k.1 : ℝ) + 1) * Real.pi) y).add
        (hasDerivAt_const_mul_sin (φ k t) (2 * ((k.1 : ℝ) + 1) * Real.pi) y)
    rw [hd.deriv, fourierSeriesEval_def]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hfirst]
  have hsecond : HasDerivAt (fun y ↦ fourierSeriesEval M (fun _ ↦ 0)
        (fun m s ↦ 2 * ((m.1 : ℝ) + 1) * Real.pi * φ m s)
        (fun m s ↦ -(2 * ((m.1 : ℝ) + 1) * Real.pi * ψ m s)) y t)
      (0 + ∑ k : Fin M,
        (-(2 * ((k.1 : ℝ) + 1) * Real.pi) *
            (2 * ((k.1 : ℝ) + 1) * Real.pi * φ k t) *
            Real.sin (2 * ((k.1 : ℝ) + 1) * Real.pi * x) +
          (2 * ((k.1 : ℝ) + 1) * Real.pi) *
            (-(2 * ((k.1 : ℝ) + 1) * Real.pi * ψ k t)) *
            Real.cos (2 * ((k.1 : ℝ) + 1) * Real.pi * x))) x := by
    refine (hasDerivAt_const x (0 : ℝ)).add (HasDerivAt.fun_sum fun k _ ↦ ?_)
    exact (hasDerivAt_const_mul_cos (2 * ((k.1 : ℝ) + 1) * Real.pi * φ k t)
        (2 * ((k.1 : ℝ) + 1) * Real.pi) x).add
      (hasDerivAt_const_mul_sin (-(2 * ((k.1 : ℝ) + 1) * Real.pi * ψ k t))
        (2 * ((k.1 : ℝ) + 1) * Real.pi) x)
  rw [hsecond.deriv, fourierSeriesEval_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma fourierSeriesEval_const_mul (M : ℕ) (r : ℝ) (c₀ : ℝ → ℝ)
    (cCos cSin : Fin M → ℝ → ℝ) (x t : ℝ) :
    r * fourierSeriesEval M c₀ cCos cSin x t =
      fourierSeriesEval M (fun s ↦ r * c₀ s)
        (fun m s ↦ r * cCos m s) (fun m s ↦ r * cSin m s) x t := by
  rw [fourierSeriesEval_def, fourierSeriesEval_def, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma fourierSeriesEval_sub (M : ℕ) (c₀ d₀ : ℝ → ℝ)
    (cCos cSin dCos dSin : Fin M → ℝ → ℝ) (x t : ℝ) :
    fourierSeriesEval M c₀ cCos cSin x t - fourierSeriesEval M d₀ dCos dSin x t =
      fourierSeriesEval M (fun s ↦ c₀ s - d₀ s)
        (fun m s ↦ cCos m s - dCos m s) (fun m s ↦ cSin m s - dSin m s) x t := by
  rw [fourierSeriesEval_def, fourierSeriesEval_def, fourierSeriesEval_def]
  have hsum : ∑ k : Fin M,
        (cCos k t * Real.cos (2 * ((k.1 : ℝ) + 1) * Real.pi * x) +
         cSin k t * Real.sin (2 * ((k.1 : ℝ) + 1) * Real.pi * x)) -
      ∑ k : Fin M,
        (dCos k t * Real.cos (2 * ((k.1 : ℝ) + 1) * Real.pi * x) +
         dSin k t * Real.sin (2 * ((k.1 : ℝ) + 1) * Real.pi * x)) =
      ∑ k : Fin M,
        ((cCos k t - dCos k t) * Real.cos (2 * ((k.1 : ℝ) + 1) * Real.pi * x) +
         (cSin k t - dSin k t) * Real.sin (2 * ((k.1 : ℝ) + 1) * Real.pi * x)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  linarith

/-- **Explicit Fourier expansion of the 1D wave PDE residual**: for `N ≤ M` and `C²` temporal
coefficients `ψ₀, ψ, φ`, the residual `\partial_t^2 u - c^2 \partial_x^2 u - f` expands as a
truncated `M`-mode spatial Fourier series whose coefficients are the modal harmonic-oscillator
ODE residuals. -/
theorem wave_pde_residual_eq_fourierSeries {N M : ℕ} (hNM : N ≤ M) (c : ℝ)
    (ψ₀ a₀ : ℝ → ℝ) (ψ φ : Fin M → ℝ → ℝ) (a b : Fin N → ℝ → ℝ)
    (hψ₀ : ContDiff ℝ 2 ψ₀) (hψ : ∀ m : Fin M, ContDiff ℝ 2 (ψ m))
    (hφ : ∀ m : Fin M, ContDiff ℝ 2 (φ m)) (x t : ℝ) :
    deriv (deriv (fun s ↦ fourierSeriesEval M ψ₀ ψ φ x s)) t -
      c ^ 2 * deriv (deriv (fun y ↦ fourierSeriesEval M ψ₀ ψ φ y t)) x -
      fourierSeriesEval N a₀ a b x t =
      fourierSeriesEval M
        (fun s ↦ deriv (deriv ψ₀) s - a₀ s)
        (fun m s ↦
          deriv (deriv (ψ m)) s + (2 * ((m.1 : ℝ) + 1) * Real.pi * c) ^ 2 * ψ m s -
            if hm : m.1 < N then a ⟨m.1, hm⟩ s else 0)
        (fun m s ↦
          deriv (deriv (φ m)) s + (2 * ((m.1 : ℝ) + 1) * Real.pi * c) ^ 2 * φ m s -
            if hm : m.1 < N then b ⟨m.1, hm⟩ s else 0)
        x t := by
  rw [deriv_deriv_fourierSeriesEval_t M hψ₀ hψ hφ x t,
    deriv_deriv_fourierSeriesEval_x M ψ₀ ψ φ x t,
    fourierSeriesEval_pad hNM a₀ a b x t,
    fourierSeriesEval_const_mul, fourierSeriesEval_sub, fourierSeriesEval_sub,
    fourierSeriesEval_def, fourierSeriesEval_def]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- **Fourier modal decoupling for the constant-speed 1D wave equation**: if `N ≤ M`, the
temporal coefficients `ψ₀, ψ, φ` are `C²`, and they solve the decoupled modal harmonic-oscillator
ODEs (with zero forcing coefficients for modes `m ≥ N`), then `u = fourierSeriesEval M ψ₀ ψ φ`
solves `\partial_t^2 u - c^2 \partial_x^2 u = f` everywhere on `ℝ × ℝ`. -/
theorem wave_pde_fourier_coeff_ode {N M : ℕ} (hNM : N ≤ M) (c : ℝ)
    {ψ₀ a₀ : ℝ → ℝ} {ψ φ : Fin M → ℝ → ℝ} {a b : Fin N → ℝ → ℝ}
    (hψ₀ : ContDiff ℝ 2 ψ₀) (hψ : ∀ m : Fin M, ContDiff ℝ 2 (ψ m))
    (hφ : ∀ m : Fin M, ContDiff ℝ 2 (φ m))
    (hode₀ : ∀ t : ℝ, deriv (deriv ψ₀) t = a₀ t)
    (hodeCos : ∀ (m : Fin M) (t : ℝ),
      deriv (deriv (ψ m)) t + (2 * ((m.1 : ℝ) + 1) * Real.pi * c) ^ 2 * ψ m t =
        if hm : m.1 < N then a ⟨m.1, hm⟩ t else 0)
    (hodeSin : ∀ (m : Fin M) (t : ℝ),
      deriv (deriv (φ m)) t + (2 * ((m.1 : ℝ) + 1) * Real.pi * c) ^ 2 * φ m t =
        if hm : m.1 < N then b ⟨m.1, hm⟩ t else 0) :
    ∀ x t : ℝ,
      deriv (deriv (fun s ↦ fourierSeriesEval M ψ₀ ψ φ x s)) t -
        c ^ 2 * deriv (deriv (fun y ↦ fourierSeriesEval M ψ₀ ψ φ y t)) x =
        fourierSeriesEval N a₀ a b x t := by
  intro x t
  have hres := wave_pde_residual_eq_fourierSeries hNM c ψ₀ a₀ ψ φ a b hψ₀ hψ hφ x t
  have hzero :
      fourierSeriesEval M
        (fun s ↦ deriv (deriv ψ₀) s - a₀ s)
        (fun m s ↦
          deriv (deriv (ψ m)) s + (2 * ((m.1 : ℝ) + 1) * Real.pi * c) ^ 2 * ψ m s -
            if hm : m.1 < N then a ⟨m.1, hm⟩ s else 0)
        (fun m s ↦
          deriv (deriv (φ m)) s + (2 * ((m.1 : ℝ) + 1) * Real.pi * c) ^ 2 * φ m s -
            if hm : m.1 < N then b ⟨m.1, hm⟩ s else 0)
        x t = 0 := by
    rw [fourierSeriesEval_def]
    simp [hode₀ t, hodeCos _ t, hodeSin _ t]
  linarith

/-- Non-degenerate oscillatory witness for `wave_pde_fourier_coeff_ode` at `M = 1`, `N = 1`, and
wave speed `c = 2`, solving `\partial_t^2 u - 4 \partial_x^2 u = f` via modal decoupling. -/
theorem wave_pde_modal_witness :
    let ψ₀ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ 2
    let ψ : Fin 1 → ℝ → ℝ := fun _ t ↦ Real.cos (2 * Real.pi * t)
    let φ : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
    let a₀ : ℝ → ℝ := fun _ ↦ 1
    let a : Fin 1 → ℝ → ℝ := fun _ t ↦ 12 * Real.pi ^ 2 * Real.cos (2 * Real.pi * t)
    let b : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
    ∀ x t : ℝ,
      deriv (deriv (fun s ↦ fourierSeriesEval 1 ψ₀ ψ φ x s)) t -
        (2 : ℝ) ^ 2 * deriv (deriv (fun y ↦ fourierSeriesEval 1 ψ₀ ψ φ y t)) x =
        fourierSeriesEval 1 a₀ a b x t := by
  intro ψ₀ ψ φ a₀ a b
  refine wave_pde_fourier_coeff_ode (le_refl 1) 2 ?_ ?_ ?_ ?_ ?_ ?_
  · exact contDiff_const.mul (contDiff_id.pow 2)
  · intro _
    exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · intro _
    exact contDiff_const
  · intro t
    have hd1 : deriv ψ₀ = fun s ↦ s := by
      ext s
      have h : HasDerivAt ψ₀ s s := by
        have hp := ((hasDerivAt_id s).pow 2).const_mul ((1 : ℝ) / 2)
        have hderiv : ((1 : ℝ) / 2) * (↑(2 : ℕ) * id s ^ (2 - 1) * 1) = s := by
          simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
          ring
        rw [hderiv] at hp
        exact hp
      exact h.deriv
    rw [hd1]
    simp [a₀]
  · intro m t
    fin_cases m
    have hd1 : deriv (fun s ↦ Real.cos (2 * Real.pi * s)) =
        fun s ↦ -(2 * Real.pi) * Real.sin (2 * Real.pi * s) := by
      ext s
      have hd := (hasDerivAt_const_mul_cos 1 (2 * Real.pi) s).deriv
      simpa [one_mul, mul_one] using hd
    have hd2 : deriv (deriv (fun s ↦ Real.cos (2 * Real.pi * s))) t =
        -(2 * Real.pi) ^ 2 * Real.cos (2 * Real.pi * t) := by
      rw [hd1]
      have hd := (hasDerivAt_const_mul_sin (-(2 * Real.pi)) (2 * Real.pi) t).deriv
      linarith [hd, show (2 * Real.pi) * -(2 * Real.pi) * Real.cos (2 * Real.pi * t) =
        -(2 * Real.pi) ^ 2 * Real.cos (2 * Real.pi * t) by ring]
    change deriv (deriv (fun s ↦ Real.cos (2 * Real.pi * s))) t +
        (2 * (((0 : Fin 1).1 : ℝ) + 1) * Real.pi * 2) ^ 2 * Real.cos (2 * Real.pi * t) =
      a 0 t
    rw [hd2]
    simp only [Fin.val_zero, a]
    ring
  · intro m t
    fin_cases m
    simp [φ, b]

end WaveModalDecoupling

end Papers.arxiv_2202_13429
