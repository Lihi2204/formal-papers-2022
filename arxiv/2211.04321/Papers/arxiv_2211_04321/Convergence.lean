module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tirthankar Bhattacharyya, Sushil Singla,
   "Sequences of operator algebras converging to odd spheres in the quantum Gromov-Hausdorff
   distance", arXiv:2211.04321, https://arxiv.org/abs/2211.04321. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.MatricialQuantumMetric
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2211_04321.ToeplitzCQMS

import Mathlib.Analysis.PSeries

/-!
# Convergence of Toeplitz Algebras to Odd Spheres in Quantum Gromov-Hausdorff Distances

Completes Sections 3 and 4 of `arXiv:2211.04321v2`:
1. Evaluates the Schur tail $\sum_{m=0}^\infty (m + 2)^{-p}$ via $\zeta(p) - 1$ for $p > 1$, proving
   positivity, strict monotonicity, and convergence to $0$ as $p \to \infty$.
2. Proves **Lemma 3.2** (`\label{22}`, `main.tex:144--152`) and **Theorem 3.1** (`\label{3}`,
   `main.tex:139, 154--169`): $(\mathcal{T}_n, L_n)$ converges to $(C(S^{2d-1}), L)$ in Rieffel's
   quantum Gromov-Hausdorff distance as $n \to \infty$ ($n \ge d$).
3. Proves **Remark 4.1** (`main.tex:174`): $\pi_\alpha$ and $\sigma_{\mathrm{rad}}$ lift to UCP
   maps via Paulsen's Theorems 3.9 and 3.11, the splitting error and pullback bridge bounds hold at
   every matrix level $k$, and $(\mathcal{T}_n, L_n) \to (C(S^{2d-1}), L)$ in Kerr's complete and
   order-$k$ matricial quantum Gromov-Hausdorff distances.
4. Proves **Remark 4.3** (`main.tex:178`): continuous-weight net convergence as $\alpha \to \infty$
   on $[d, \infty)$ across all three quantum Gromov-Hausdorff distances, together with a
   standard-axiom disproof of the displayed density misprint $(1 - |z|)^{n - \alpha}$ in
   `main.tex:178`.

## Main declarations

* `Papers.«arxiv-2211.04321».tsum_add_two_rpow_inv_eq_riemannZeta_sub_one`: exact identity
  $\sum_{m=0}^\infty (m + 2)^{-p} = \zeta(p) - 1$.
* `Papers.«arxiv-2211.04321».lemma3_2_splitting_error_le`,
  `Papers.«arxiv-2211.04321».lemma3_2_splitting_error_le_nat`: Lemma 3.2 (`\label{22}`).
* `Papers.«arxiv-2211.04321».theorem3_1_toeplitzCQMS_tendsto_qgh`: Theorem 3.1 (`\label{3}`).
* `Papers.«arxiv-2211.04321».toeplitzQuotientHomUCP`,
  `Papers.«arxiv-2211.04321».toeplitzRadialSplittingUCP`,
  `Papers.«arxiv-2211.04321».remark4_1_toeplitzCQMS_tendsto_complete_and_matricial`: Remark 4.1.
* `Papers.«arxiv-2211.04321».remark4_3_realWeight_toeplitzCQMS_tendsto`,
  `Papers.«arxiv-2211.04321».erratum3_disproof_remark4_3_density`: Remark 4.3 and density
  counterexample disproof.

## Source correspondence

Formalizes `arXiv:2211.04321v2` (`main.tex`):
* Lemma `\label{22}` (`main.tex:144--152`), Theorem `\label{3}` (`main.tex:139, 154--169`).
* Remark 4.1 (`main.tex:174`) and Remark 4.3 (`main.tex:178`).

## Formalization notes

* (`main.tex:178`, Remark 4.3): `erratum3_disproof_remark4_3_density` refutes probability
  normalization of the displayed literal density $c_\alpha (1 - |z|)^{n - \alpha}$ at
  $d = 1, n = 2, \alpha = 2$ (yielding mass $2 \neq 1$), confirming the sharp correction
  $c_\alpha (1 - |z|^2)^{\alpha - d}$ formalized in `BergmanMeasure.lean`.

All declarations in this module depend only on standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2211_04321

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators CStarAlgebra ComplexOrder ENNReal NNReal

/-! ### 1. Zeta Tail $\gamma(p) = \zeta(p) - 1$ (`main.tex:144--152`) -/

private lemma summable_add_one_rpow_inv {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ p)⁻¹) := by
  have h0 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp
  simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h0

/-- Exact evaluation $\sum_{m=0}^\infty (m + 2)^{-p} = \zeta(p) - 1$ for real $p > 1$. -/
theorem tsum_add_two_rpow_inv_eq_riemannZeta_sub_one {p : ℝ} (hp : 1 < p) :
    (∑' m : ℕ, (((m : ℝ) + 2) ^ p)⁻¹) = (riemannZeta (p : ℂ)).re - 1 := by
  have hre : 1 < (p : ℂ).re := by simpa using hp
  have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow hre
  have hterm (n : ℕ) :
      (1 / ((n : ℂ) + 1) ^ (p : ℂ)) = (((((n : ℝ) + 1) ^ p)⁻¹ : ℝ) : ℂ) := by
    have hnn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have hbase : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hbase, ← Complex.ofReal_cpow hnn p, one_div, ← Complex.ofReal_inv]
  have hzeta' : riemannZeta (p : ℂ) = ∑' n : ℕ, (((((n : ℝ) + 1) ^ p)⁻¹ : ℝ) : ℂ) := by
    rw [hzeta]
    exact tsum_congr hterm
  have hsum : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ p)⁻¹) := summable_add_one_rpow_inv hp
  have hre_zeta : (riemannZeta (p : ℂ)).re = ∑' n : ℕ, (((n : ℝ) + 1) ^ p)⁻¹ := by
    have h1 := congrArg Complex.re hzeta'
    have hsumC : Summable (fun n : ℕ ↦ (((((n : ℝ) + 1) ^ p)⁻¹ : ℝ) : ℂ)) :=
      (Complex.ofRealCLM.summable hsum)
    have h2 := Complex.reCLM.map_tsum hsumC
    change (∑' n : ℕ, (((((n : ℝ) + 1) ^ p)⁻¹ : ℝ) : ℂ)).re = _ at h2
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at h2
    exact h1.trans h2
  have hsplit := hsum.tsum_eq_zero_add
  have h0 : (((((0 : ℕ) : ℝ) + 1) ^ p)⁻¹) = 1 := by simp
  have hshift : (∑' m : ℕ, ((((m + 1 : ℕ) : ℝ) + 1) ^ p)⁻¹) =
      ∑' m : ℕ, (((m : ℝ) + 2) ^ p)⁻¹ := by
    refine tsum_congr fun m ↦ ?_
    push_cast
    ring_nf
  rw [h0, hshift] at hsplit
  linarith

/-- Integer-exponent specialization $\sum_{m=0}^\infty (m + 2)^{-k} = \zeta(k) - 1$ for $k \ge 2$.
-/
theorem tsum_add_two_rpow_inv_eq_riemannZeta_sub_one_nat {k : ℕ} (hk : 2 ≤ k) :
    (∑' m : ℕ, (((m : ℝ) + 2) ^ (k : ℝ))⁻¹) = (riemannZeta (k : ℂ)).re - 1 := by
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  simpa using tsum_add_two_rpow_inv_eq_riemannZeta_sub_one hk1

/-- Positivity of $\zeta(p) - 1$ for real $p > 1$. -/
theorem riemannZeta_sub_one_pos {p : ℝ} (hp : 1 < p) :
    0 < (riemannZeta (p : ℂ)).re - 1 := by
  rw [← tsum_add_two_rpow_inv_eq_riemannZeta_sub_one hp]
  have hterm0 : (0 : ℝ) < ((((0 : ℕ) : ℝ) + 2) ^ p)⁻¹ := by positivity
  exact hterm0.trans_le ((summable_add_two_rpow_inv hp).le_tsum 0 fun _ _ ↦ by positivity)

/-- Strict decreasing monotonicity of $p \mapsto \zeta(p) - 1$ on $(1, \infty)$. -/
theorem strictAntiOn_riemannZeta_sub_one :
    StrictAntiOn (fun p : ℝ ↦ (riemannZeta (p : ℂ)).re - 1) (Set.Ioi 1) := by
  intro p hp q hq hpq
  dsimp only
  rw [← tsum_add_two_rpow_inv_eq_riemannZeta_sub_one hp,
    ← tsum_add_two_rpow_inv_eq_riemannZeta_sub_one hq]
  refine (summable_add_two_rpow_inv hq).tsum_lt_tsum (fun m ↦ ?_) (i := 0) ?_
    (summable_add_two_rpow_inv hp)
  · have hm : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hlt : ((m : ℝ) + 2) ^ p < ((m : ℝ) + 2) ^ q :=
      Real.rpow_lt_rpow_of_exponent_lt hm hpq
    exact (inv_strictAnti₀ (by positivity) hlt).le
  · have hm : (1 : ℝ) < ((0 : ℕ) : ℝ) + 2 := by norm_num
    have hlt : (((0 : ℕ) : ℝ) + 2) ^ p < (((0 : ℕ) : ℝ) + 2) ^ q :=
      Real.rpow_lt_rpow_of_exponent_lt hm hpq
    exact inv_strictAnti₀ (by positivity) hlt

/-- Convergence $\lim_{p \to \infty} (\zeta(p) - 1) = 0$. -/
theorem tendsto_riemannZeta_sub_one_atTop :
    Tendsto (fun p : ℝ ↦ (riemannZeta (p : ℂ)).re - 1) atTop (𝓝 0) := by
  let C : ℝ := ∑' m : ℕ, (((m : ℝ) + 2) ^ (2 : ℝ))⁻¹
  have hC : Summable (fun m : ℕ ↦ (((m : ℝ) + 2) ^ (2 : ℝ))⁻¹) :=
    summable_add_two_rpow_inv (by norm_num)
  have hupp : Tendsto (fun p : ℝ ↦ (2 : ℝ) ^ (-(p - 2)) * C) atTop (𝓝 0) := by
    have hsub : Tendsto (fun p : ℝ ↦ p - 2) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    have hmul : Tendsto (fun p : ℝ ↦ Real.log 2 * (p - 2)) atTop atTop :=
      hsub.const_mul_atTop (Real.log_pos one_lt_two)
    have hexp : Tendsto (fun p : ℝ ↦ Real.exp (-(Real.log 2 * (p - 2)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul)
    have h2 : Tendsto (fun p : ℝ ↦ (2 : ℝ) ^ (-(p - 2))) atTop (𝓝 0) :=
      hexp.congr fun p ↦ by rw [Real.rpow_def_of_pos zero_lt_two, mul_neg]
    simpa using h2.mul_const C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
    exact (riemannZeta_sub_one_pos hp).le
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp
    have hp1 : 1 < p := by linarith
    rw [← tsum_add_two_rpow_inv_eq_riemannZeta_sub_one hp1]
    have hterm (m : ℕ) : (((m : ℝ) + 2) ^ p)⁻¹ ≤
        (2 : ℝ) ^ (-(p - 2)) * (((m : ℝ) + 2) ^ (2 : ℝ))⁻¹ := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hsub : 0 ≤ p - 2 := sub_nonneg.mpr hp
      have hpow : (2 : ℝ) ^ (p - 2) ≤ ((m : ℝ) + 2) ^ (p - 2) :=
        Real.rpow_le_rpow (by norm_num) hm2 hsub
      have hadd : ((m : ℝ) + 2) ^ p =
          ((m : ℝ) + 2) ^ (p - 2) * ((m : ℝ) + 2) ^ (2 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]
        congr 1; ring
      rw [hadd, mul_inv, Real.rpow_neg (by norm_num)]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hpow) (by positivity)
    calc ∑' m : ℕ, (((m : ℝ) + 2) ^ p)⁻¹
        ≤ ∑' m : ℕ, (2 : ℝ) ^ (-(p - 2)) * (((m : ℝ) + 2) ^ (2 : ℝ))⁻¹ :=
          (summable_add_two_rpow_inv hp1).tsum_le_tsum hterm (hC.mul_left _)
      _ = (2 : ℝ) ^ (-(p - 2)) * C := tsum_mul_left

/-- Strict decreasing monotonicity of the integer-indexed sequence
$\gamma_n = \zeta(n + 2) - 1$. -/
theorem strictAnti_gammaSeq :
    StrictAnti (fun n : ℕ ↦ (riemannZeta ((n : ℂ) + 2)).re - 1) := by
  intro m n hmn
  have hm : ((m : ℝ) + 2) ∈ Set.Ioi (1 : ℝ) := by
    dsimp [Set.Ioi]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hn : ((n : ℝ) + 2) ∈ Set.Ioi (1 : ℝ) := by
    dsimp [Set.Ioi]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlt : ((m : ℝ) + 2) < ((n : ℝ) + 2) := by
    have : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    linarith
  simpa [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ofNat] using
    strictAntiOn_riemannZeta_sub_one hm hn hlt

/-- Convergence $\lim_{n \to \infty} (\zeta(n + 2) - 1) = 0$. -/
theorem tendsto_gammaSeq_zero :
    Tendsto (fun n : ℕ ↦ (riemannZeta ((n : ℂ) + 2)).re - 1) atTop (𝓝 0) := by
  have harg : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact (tendsto_riemannZeta_sub_one_atTop.comp harg).congr fun n ↦
    congrArg (fun z : ℂ ↦ (riemannZeta z).re - 1) (by push_cast; rfl)

/-! ### 2. Lemma 3.2 (`\label{22}`) and Theorem 3.1 (`\label{3}`, `main.tex:139--169`) -/

private lemma nontrivial_unitSphere_continuousMap {d : ℕ} (hd : 0 < d) :
    Nontrivial C(unitSphere d, ℂ) :=
  ⟨⟨(0 : C(unitSphere d, ℂ)), (1 : C(unitSphere d, ℂ)), fun h ↦ zero_ne_one (α := ℂ) (by
    simpa using congrArg (fun f : C(unitSphere d, ℂ) ↦ f (baseSpherePoint hd)) h)⟩⟩

private lemma nontrivial_toeplitzAlgebra {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    Nontrivial (toeplitzAlgebra hd hdα) :=
  ⟨⟨(0 : toeplitzAlgebra hd hdα), (1 : toeplitzAlgebra hd hdα), fun h ↦ by
    have hq := congrArg (toeplitzQuotientHom hd hdα) h
    rw [map_zero, map_one] at hq
    exact zero_ne_one (α := ℂ) (by
      simpa using congrArg (fun f : C(unitSphere d, ℂ) ↦ f (baseSpherePoint hd)) hq)⟩⟩

/-- Real-weight **Lemma 3.2** (`\label{22}`, `main.tex:144--152`, Remark 4.3 `main.tex:178`):
for $d \ge 1$, $\alpha \ge d$, and $T \in \mathrm{Lip}(\mathcal{T}_\alpha)$,
$\lVert T - \sigma_{\mathrm{rad}}(\pi_\alpha(T)) \rVert \le$
$(\zeta(\alpha + 2) - 1)\,L_\alpha(T)$. -/
theorem lemma3_2_splitting_error_le {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    {T : toeplitzAlgebra hd hdα} (hT : toeplitzLipSeminorm hd hdα (α + 2) T < ⊤) :
    ‖T - toeplitzRadialSplitting hd hdα (toeplitzQuotientHom hd hdα T)‖ ≤
      ((riemannZeta ((α + 2 : ℝ) : ℂ)).re - 1) *
        (toeplitzLipSeminorm hd hdα (α + 2) T).toReal := by
  have hp : 1 < α + 2 := by linarith [show (1 : ℝ) ≤ d from by exact_mod_cast hd]
  have hbd := norm_sub_toeplitzRadialSplitting_le hd hdα hp hT
  have hzeta := tsum_add_two_rpow_inv_eq_riemannZeta_sub_one hp
  exact le_trans hbd
    ((congrArg ((toeplitzLipSeminorm hd hdα (α + 2) T).toReal * ·) hzeta).trans
      (mul_comm _ _)).le

/-- Integer-weight **Lemma 3.2** (`\label{22}`, `main.tex:144--152`) for all $n \ge d \ge 1$,
with $\gamma_n = \zeta(n + 2) - 1$ strictly decreasing to $0$. -/
theorem lemma3_2_splitting_error_le_nat {d n : ℕ} (hd : 0 < d) (hdn : d ≤ n)
    {T : toeplitzAlgebra hd (Nat.cast_le.mpr hdn)}
    (hT : toeplitzLipSeminorm hd (Nat.cast_le.mpr hdn) ((n : ℝ) + 2) T < ⊤) :
    ‖T - toeplitzRadialSplitting hd (Nat.cast_le.mpr hdn)
        (toeplitzQuotientHom hd (Nat.cast_le.mpr hdn) T)‖ ≤
      ((riemannZeta ((n : ℂ) + 2)).re - 1) *
        (toeplitzLipSeminorm hd (Nat.cast_le.mpr hdn) ((n : ℝ) + 2) T).toReal := by
  have hp : 1 < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbd := norm_sub_toeplitzRadialSplitting_le hd (Nat.cast_le.mpr hdn) hp hT
  have hzeta := tsum_add_two_rpow_inv_eq_riemannZeta_sub_one_nat (by omega : 2 ≤ n + 2)
  have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; rfl
  have hcastC : ((n + 2 : ℕ) : ℂ) = (n : ℂ) + 2 := by push_cast; rfl
  rw [hcast, hcastC] at hzeta
  exact le_trans hbd
    ((congrArg ((toeplitzLipSeminorm hd (Nat.cast_le.mpr hdn) ((n : ℝ) + 2) T).toReal * ·)
      hzeta).trans (mul_comm _ _)).le

/-- Explicit splitting bound in Rieffel's quantum Gromov-Hausdorff distance:
$\mathrm{dist}_q((\mathcal{T}_\alpha, L_\alpha), (C(S^{2d-1}), L)) \le 2(\zeta(\alpha + 2) - 1)$.
-/
theorem quantumGromovHausdorffDist_toeplitz_le {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) :
    CStarAlgebra.quantumGromovHausdorffDist (toeplitzLipSeminorm hd hdα (α + 2))
        (ContinuousMap.lipSeminorm (X := unitSphere d)) ≤
      2 * ((riemannZeta ((α + 2 : ℝ) : ℂ)).re - 1) := by
  have : Nonempty (unitSphere d) := nonempty_unitSphere hd
  have : Nontrivial C(unitSphere d, ℂ) := nontrivial_unitSphere_continuousMap hd
  have : Nontrivial (toeplitzAlgebra hd hdα) := nontrivial_toeplitzAlgebra hd hdα
  have hp : 1 < α + 2 := by linarith [show (1 : ℝ) ≤ d from by exact_mod_cast hd]
  exact CStarAlgebra.quantumGromovHausdorffDist_le_of_splitting
    (isLipNorm_toeplitzLipSeminorm hd hdα hp) ContinuousMap.isLipNorm_lipSeminorm
    (toeplitzQuotientHom hd hdα) (toeplitzRadialSplitting hd hdα)
    (toeplitzRadialSplitting_one hd hdα) (toeplitzQuotientHom_toeplitzRadialSplitting hd hdα)
    (le_toeplitzLipSeminorm_quotient hd hdα (α + 2))
    (fun f ↦ (toeplitzLipSeminorm_toeplitzRadialSplitting hd hdα (α + 2) f).le)
    (riemannZeta_sub_one_pos hp)
    (fun _ hT ↦ lemma3_2_splitting_error_le hd hdα hT)

/-- **Theorem 3.1** (`\label{3}`, `main.tex:139, 154--169`): for any fixed $d \ge 1$, the sequence
$(\mathcal{T}_n, L_n)_{n \ge d}$ converges to $(C(S^{2d-1}), L)$ in Rieffel's quantum
Gromov-Hausdorff distance as $n \to \infty$. -/
theorem theorem3_1_toeplitzCQMS_tendsto_qgh {d : ℕ} (hd : 0 < d) :
    Tendsto
      (fun k : ℕ ↦
        CStarAlgebra.quantumGromovHausdorffDist
          (toeplitzLipSeminorm hd (Nat.cast_le.mpr (Nat.le_add_right d k)) (((d + k : ℕ) : ℝ) + 2))
          (ContinuousMap.lipSeminorm (X := unitSphere d)))
      atTop (𝓝 0) := by
  refine squeeze_zero (fun k ↦ by
      rw [CStarAlgebra.quantumGromovHausdorffDist_def]
      exact ENNReal.toReal_nonneg)
    (fun k ↦ quantumGromovHausdorffDist_toeplitz_le hd (Nat.cast_le.mpr (Nat.le_add_right d k)))
    ?_
  have hlim : Tendsto (fun k : ℕ ↦ (riemannZeta ((((d + k : ℕ) : ℝ) + 2 : ℝ) : ℂ)).re - 1)
      atTop (𝓝 0) := by
    have hshift : Tendsto (fun k : ℕ ↦ d + k) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ hk.trans (Nat.le_add_left k d)⟩
    exact (tendsto_gammaSeq_zero.comp hshift).congr fun k ↦
      congrArg (fun z : ℂ ↦ (riemannZeta z).re - 1) (by push_cast; rfl)
  simpa using hlim.const_mul 2

/-- Explicit $\varepsilon$-$n_0$ formulation of **Theorem 3.1** (`\label{3}`, `main.tex:154--169`)
for all $n \ge d$. -/
theorem theorem3_1_toeplitzCQMS_tendsto_qgh_eps {d : ℕ} (hd : 0 < d) :
    ∀ ε : ℝ, 0 < ε →
      ∃ n₀ : ℕ, d ≤ n₀ ∧
        ∀ (n : ℕ) (hdn : d ≤ n), n₀ ≤ n →
          CStarAlgebra.quantumGromovHausdorffDist
            (toeplitzLipSeminorm hd (Nat.cast_le.mpr hdn) ((n : ℝ) + 2))
            (ContinuousMap.lipSeminorm (X := unitSphere d)) < ε := by
  intro ε hε
  have h2γ : Tendsto (fun n : ℕ ↦ 2 * ((riemannZeta ((n : ℂ) + 2)).re - 1)) atTop (𝓝 0) := by
    simpa using tendsto_gammaSeq_zero.const_mul 2
  obtain ⟨N, hN⟩ := (h2γ.eventually (Iio_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨max d N, le_max_left d N, fun n hdn hn ↦ ?_⟩
  have hle := quantumGromovHausdorffDist_toeplitz_le hd (Nat.cast_le.mpr hdn)
  have hlt := hN n ((le_max_right d N).trans hn)
  have hcast : ((riemannZeta (((n : ℝ) + 2 : ℝ) : ℂ)).re - 1) =
      (riemannZeta ((n : ℂ) + 2)).re - 1 :=
    congrArg (fun z : ℂ ↦ (riemannZeta z).re - 1) (by push_cast; rfl)
  rw [hcast] at hle
  exact hle.trans_lt hlt

/-! ### 3. Remark 4.1 (`main.tex:174`): UCP Lifting, Matrix Levels, and Complete Convergence -/

/-- Unital completely positive quotient $*$-homomorphism $\pi_\alpha : \mathcal{T}_\alpha \to
C(S^{2d-1}, \mathbb{C})$ (`main.tex:174`, Paulsen Theorem 3.9). -/
def toeplitzQuotientHomUCP {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    CStarAlgebra.UCPMap (toeplitzAlgebra hd hdα) C(unitSphere d, ℂ) :=
  CStarAlgebra.UCPMap.ofStarAlgHom (toeplitzQuotientHom hd hdα)

@[simp, grind =]
theorem toeplitzQuotientHomUCP_apply {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (T : toeplitzAlgebra hd hdα) :
    toeplitzQuotientHomUCP hd hdα T = toeplitzQuotientHom hd hdα T := by rfl

/-- Unital completely positive radial splitting $\sigma_{\mathrm{rad}} : C(S^{2d-1}, \mathbb{C})
\to \mathcal{T}_\alpha$, obtained from positivity and commutativity of $C(S^{2d-1}, \mathbb{C})$
(`main.tex:174`, Paulsen Theorem 3.11). -/
def toeplitzRadialSplittingUCP {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    CStarAlgebra.UCPMap C(unitSphere d, ℂ) (toeplitzAlgebra hd hdα) :=
  CStarAlgebra.UCPMap.ofPositiveLinearMapContinuousMap (toeplitzRadialSplitting hd hdα)
    (toeplitzRadialSplitting_one hd hdα)

@[simp, grind =]
theorem toeplitzRadialSplittingUCP_apply {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (f : C(unitSphere d, ℂ)) :
    toeplitzRadialSplittingUCP hd hdα f = toeplitzRadialSplitting hd hdα f :=
  CStarAlgebra.UCPMap.ofPositiveLinearMapContinuousMap_apply
    (toeplitzRadialSplitting hd hdα) (toeplitzRadialSplitting_one hd hdα) f

/-- Matrix-level Lemma 3.2 pullback and bridge estimate (`main.tex:174`, Kerr Example 3.12):
for every matrix level $k \in \mathbb{N}$ and every matrix state $\nu \in
\mathrm{UCP}(\mathcal{T}_\alpha, M_k(\mathbb{C}))$, both the operator-norm splitting error under
$\nu$ and the level-$k$ Monge-Kantorovich pullback bridge distance to $\nu \circ
\sigma_{\mathrm{rad}}$ are controlled by $\zeta(\alpha + 2) - 1$. -/
theorem remark4_1_matrix_level_ucp_pullback_error {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) (k : ℕ)
    (ν : CStarAlgebra.UCPMap (toeplitzAlgebra hd hdα) (CStarMatrix (Fin k) (Fin k) ℂ)) :
    (∀ T : toeplitzAlgebra hd hdα,
        toeplitzLipSeminorm hd hdα (α + 2) T < ⊤ →
          ‖ν T - ν (toeplitzRadialSplittingUCP hd hdα (toeplitzQuotientHomUCP hd hdα T))‖ ≤
            ((riemannZeta ((α + 2 : ℝ) : ℂ)).re - 1) *
              (toeplitzLipSeminorm hd hdα (α + 2) T).toReal) ∧
      (CStarAlgebra.bridgeLipSeminorm
          (toeplitzLipSeminorm hd hdα (α + 2)) ContinuousMap.lipSeminorm
          (CStarAlgebra.surjectiveBridgeSeminorm
            (toeplitzQuotientHom hd hdα) ((riemannZeta ((α + 2 : ℝ) : ℂ)).re - 1))
        ).ucpMongeKantorovichEDist k
          (CStarAlgebra.prodFstUCP (toeplitzAlgebra hd hdα) C(unitSphere d, ℂ) ν)
          (CStarAlgebra.prodSndUCP (toeplitzAlgebra hd hdα) C(unitSphere d, ℂ)
            (ν.comp (toeplitzRadialSplittingUCP hd hdα))) ≤
        ENNReal.ofReal (2 * ((riemannZeta ((α + 2 : ℝ) : ℂ)).re - 1)) := by
  have hp : 1 < α + 2 := by linarith [show (1 : ℝ) ≤ d from by exact_mod_cast hd]
  refine ⟨fun T hT ↦ ?_, ?_⟩
  · rw [← map_sub]
    refine (ν.norm_apply_le _).trans ?_
    simpa [toeplitzRadialSplittingUCP_apply, toeplitzQuotientHomUCP_apply] using
      lemma3_2_splitting_error_le hd hdα hT
  · exact CStarAlgebra.ucpMongeKantorovichEDist_bridge_pullback_splitting_le
      (toeplitzLipSeminorm hd hdα (α + 2)) ContinuousMap.lipSeminorm
      (toeplitzQuotientHom hd hdα) (toeplitzRadialSplittingUCP hd hdα)
      (riemannZeta_sub_one_pos hp)
      (fun _ hT ↦ by
        simpa [toeplitzRadialSplittingUCP_apply] using lemma3_2_splitting_error_le hd hdα hT)
      k ν

/-- Explicit splitting bound in Kerr's complete quantum Gromov-Hausdorff distance
(`main.tex:174`): $\mathrm{dist}_{\mathrm{cq}}((\mathcal{T}_\alpha, L_\alpha),
(C(S^{2d-1}), L)) \le 2(\zeta(\alpha + 2) - 1)$. -/
theorem completeQuantumGromovHausdorffDist_toeplitz_le {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) :
    CStarAlgebra.completeQuantumGromovHausdorffDist (toeplitzLipSeminorm hd hdα (α + 2))
        (ContinuousMap.lipSeminorm (X := unitSphere d)) ≤
      2 * ((riemannZeta ((α + 2 : ℝ) : ℂ)).re - 1) := by
  have : Nonempty (unitSphere d) := nonempty_unitSphere hd
  have : Nontrivial (toeplitzAlgebra hd hdα) := nontrivial_toeplitzAlgebra hd hdα
  have hp : 1 < α + 2 := by linarith [show (1 : ℝ) ≤ d from by exact_mod_cast hd]
  exact CStarAlgebra.completeQuantumGromovHausdorffDist_le_of_continuousMap_splitting
    (isLipNorm_toeplitzLipSeminorm hd hdα hp) ContinuousMap.isLipNorm_lipSeminorm
    (toeplitzQuotientHom hd hdα) (toeplitzRadialSplitting hd hdα)
    (toeplitzRadialSplitting_one hd hdα) (toeplitzQuotientHom_toeplitzRadialSplitting hd hdα)
    (le_toeplitzLipSeminorm_quotient hd hdα (α + 2))
    (fun f ↦ (toeplitzLipSeminorm_toeplitzRadialSplitting hd hdα (α + 2) f).le)
    (riemannZeta_sub_one_pos hp)
    (fun _ hT ↦ lemma3_2_splitting_error_le hd hdα hT)

/-- Explicit splitting bound in Kerr's order-$k$ matricial quantum Gromov-Hausdorff distance
(`main.tex:174`). -/
theorem matricialQuantumGromovHausdorffDist_toeplitz_le {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) (k : ℕ) :
    CStarAlgebra.matricialQuantumGromovHausdorffDist (toeplitzLipSeminorm hd hdα (α + 2))
        (ContinuousMap.lipSeminorm (X := unitSphere d)) k ≤
      2 * ((riemannZeta ((α + 2 : ℝ) : ℂ)).re - 1) := by
  have : Nonempty (unitSphere d) := nonempty_unitSphere hd
  have : Nontrivial C(unitSphere d, ℂ) := nontrivial_unitSphere_continuousMap hd
  have : Nontrivial (toeplitzAlgebra hd hdα) := nontrivial_toeplitzAlgebra hd hdα
  have hp : 1 < α + 2 := by linarith [show (1 : ℝ) ≤ d from by exact_mod_cast hd]
  exact (CStarAlgebra.matricialQuantumGromovHausdorffDist_le_complete
      (isLipNorm_toeplitzLipSeminorm hd hdα hp) ContinuousMap.isLipNorm_lipSeminorm k).trans
    (completeQuantumGromovHausdorffDist_toeplitz_le hd hdα)

/-- **Remark 4.1** (`main.tex:174`): for any fixed $d \ge 1$, the sequence $(\mathcal{T}_n, L_n)$
converges to $(C(S^{2d-1}), L)$ as $n \to \infty$ in Kerr's complete quantum Gromov-Hausdorff
distance and in every order-$k$ matricial quantum Gromov-Hausdorff distance. -/
theorem remark4_1_toeplitzCQMS_tendsto_complete_and_matricial {d : ℕ} (hd : 0 < d) :
    Tendsto
        (fun k : ℕ ↦
          CStarAlgebra.completeQuantumGromovHausdorffDist
            (toeplitzLipSeminorm hd (Nat.cast_le.mpr (Nat.le_add_right d k))
              (((d + k : ℕ) : ℝ) + 2))
            (ContinuousMap.lipSeminorm (X := unitSphere d)))
        atTop (𝓝 0) ∧
      (∀ m : ℕ, Tendsto
        (fun k : ℕ ↦
          CStarAlgebra.matricialQuantumGromovHausdorffDist
            (toeplitzLipSeminorm hd (Nat.cast_le.mpr (Nat.le_add_right d k))
              (((d + k : ℕ) : ℝ) + 2))
            (ContinuousMap.lipSeminorm (X := unitSphere d)) m)
        atTop (𝓝 0)) := by
  have hlim : Tendsto (fun k : ℕ ↦ 2 * ((riemannZeta ((((d + k : ℕ) : ℝ) + 2 : ℝ) : ℂ)).re - 1))
      atTop (𝓝 0) := by
    have hshift : Tendsto (fun k : ℕ ↦ d + k) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ hk.trans (Nat.le_add_left k d)⟩
    have hz : Tendsto (fun k : ℕ ↦ (riemannZeta ((((d + k : ℕ) : ℝ) + 2 : ℝ) : ℂ)).re - 1)
        atTop (𝓝 0) :=
      (tendsto_gammaSeq_zero.comp hshift).congr fun k ↦
        congrArg (fun z : ℂ ↦ (riemannZeta z).re - 1) (by push_cast; rfl)
    simpa using hz.const_mul 2
  refine ⟨squeeze_zero (fun _ ↦ CStarAlgebra.completeQuantumGromovHausdorffDist_nonneg _ _)
    (fun k ↦ completeQuantumGromovHausdorffDist_toeplitz_le hd
      (Nat.cast_le.mpr (Nat.le_add_right d k))) hlim, fun m ↦ ?_⟩
  exact squeeze_zero (fun _ ↦ CStarAlgebra.matricialQuantumGromovHausdorffDist_nonneg _ _ m)
    (fun k ↦ matricialQuantumGromovHausdorffDist_toeplitz_le hd
      (Nat.cast_le.mpr (Nat.le_add_right d k)) m) hlim

/-! ### 4. Remark 4.3 (`main.tex:178`): Continuous-Weight Net Convergence and Erratum #3 -/

/-- **Remark 4.3** (`main.tex:178`): for fixed $d \ge 1$, the continuous-weight net
$(\mathcal{T}_\alpha, L_\alpha)_{\alpha \in [d, \infty)}$ converges to $(C(S^{2d-1}), L)$ as
$\alpha \to \infty$ in Rieffel's quantum Gromov-Hausdorff distance, Kerr's complete distance, and
every order-$k$ matricial distance. -/
theorem remark4_3_realWeight_toeplitzCQMS_tendsto {d : ℕ} (hd : 0 < d) :
    Tendsto
        (fun α : Set.Ici (d : ℝ) ↦
          let _ := instIsClosedToeplitzAlgebra hd (Set.mem_Ici.mp α.2)
          CStarAlgebra.quantumGromovHausdorffDist
            (toeplitzLipSeminorm hd (Set.mem_Ici.mp α.2) (α.1 + 2))
            (ContinuousMap.lipSeminorm (X := unitSphere d)))
        atTop (𝓝 0) ∧
      Tendsto
        (fun α : Set.Ici (d : ℝ) ↦
          let _ := instIsClosedToeplitzAlgebra hd (Set.mem_Ici.mp α.2)
          CStarAlgebra.completeQuantumGromovHausdorffDist
            (toeplitzLipSeminorm hd (Set.mem_Ici.mp α.2) (α.1 + 2))
            (ContinuousMap.lipSeminorm (X := unitSphere d)))
        atTop (𝓝 0) ∧
      (∀ k : ℕ, Tendsto
        (fun α : Set.Ici (d : ℝ) ↦
          let _ := instIsClosedToeplitzAlgebra hd (Set.mem_Ici.mp α.2)
          CStarAlgebra.matricialQuantumGromovHausdorffDist
            (toeplitzLipSeminorm hd (Set.mem_Ici.mp α.2) (α.1 + 2))
            (ContinuousMap.lipSeminorm (X := unitSphere d)) k)
        atTop (𝓝 0)) := by
  have harg : Tendsto (fun α : Set.Ici (d : ℝ) ↦ α.1 + 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun R ↦
      ⟨⟨max (d : ℝ) R, le_max_left _ _⟩, fun α hα ↦ by
        have h1 : max (d : ℝ) R ≤ α.1 := hα
        linarith [le_max_right (d : ℝ) R]⟩
  have hlim : Tendsto (fun α : Set.Ici (d : ℝ) ↦ 2 * ((riemannZeta ((α.1 + 2 : ℝ) : ℂ)).re - 1))
      atTop (𝓝 0) := by
    simpa using (tendsto_riemannZeta_sub_one_atTop.comp harg).const_mul 2
  refine ⟨squeeze_zero (fun _ ↦ by
      rw [CStarAlgebra.quantumGromovHausdorffDist_def]
      exact ENNReal.toReal_nonneg)
    (fun α ↦ quantumGromovHausdorffDist_toeplitz_le hd (Set.mem_Ici.mp α.2)) hlim, ?_, fun k ↦ ?_⟩
  · exact squeeze_zero (fun _ ↦ CStarAlgebra.completeQuantumGromovHausdorffDist_nonneg _ _)
      (fun α ↦ completeQuantumGromovHausdorffDist_toeplitz_le hd (Set.mem_Ici.mp α.2)) hlim
  · exact squeeze_zero (fun _ ↦ CStarAlgebra.matricialQuantumGromovHausdorffDist_nonneg _ _ k)
      (fun α ↦ matricialQuantumGromovHausdorffDist_toeplitz_le hd (Set.mem_Ici.mp α.2) k) hlim

/-- **Erratum #3 disproof** (`main.tex:178`, Remark 4.3): the literal displayed density
$\frac{\Gamma(\alpha+1)}{\Gamma(\alpha-d+1)\pi^d}(1-|z|)^{n-\alpha}\,dV$ at $d = 1$, $n = 2$,
$\alpha = 2$ equals $\frac{2}{\pi}\,dV$ on $B^2$, integrating over `unitBall 1` (area $\pi$) to
mass $2 \neq 1$, whereas the repaired density `bergmanDensity 1 2` (`c_2 (1 - ‖z‖^2)^{2 - 1}`) gives
probability measure `weightedBergmanMeasure 1 2 (unitBall 1) = 1`. -/
theorem erratum3_disproof_remark4_3_density :
    (MeasureTheory.volume.restrict (unitBall 1)).withDensity
        (fun z : EuclideanSpace ℂ (Fin 1) ↦
          ENNReal.ofReal (bergmanConst 1 2 * (1 - ‖z‖) ^ (((2 : ℕ) : ℝ) - 2)))
        Set.univ = 2 ∧
      (MeasureTheory.volume.restrict (unitBall 1)).withDensity
          (fun z : EuclideanSpace ℂ (Fin 1) ↦
            ENNReal.ofReal (bergmanConst 1 2 * (1 - ‖z‖) ^ (((2 : ℕ) : ℝ) - 2)))
          Set.univ ≠ 1 ∧
      weightedBergmanMeasure 1 2 (unitBall 1) = 1 := by
  have hvol : MeasureTheory.volume (unitBall 1) = ENNReal.ofReal Real.pi := by
    have h := lintegral_unitBall_monomial_sq_mul_one_sub_norm_sq (d := 1) Nat.one_pos (α := 1)
      (by norm_num) 0
    simp only [monomial_zero, norm_one, one_pow, pow_one] at h
    rw [Fin.prod_univ_one, Fin.sum_univ_one] at h
    have h0 : (((0 : Fin 1 → ℕ) 0).factorial : ℝ) = 1 := by simp
    have hsub : (1 : ℝ) - (1 : ℕ) = 0 := by norm_num
    have hlhs : (∫⁻ (z : EuclideanSpace ℂ (Fin 1)) in unitBall 1,
        ENNReal.ofReal (1 * (1 - ‖z‖ ^ 2) ^ ((1 : ℝ) - (1 : ℕ)))) =
        MeasureTheory.volume (unitBall 1) := by
      simp
    have hg1 : Real.Gamma ((1 : ℝ) - (1 : ℕ) + 1) = 1 := by
      rw [hsub, zero_add, Real.Gamma_one]
    have hg2 : Real.Gamma ((((0 : Fin 1 → ℕ) 0 : ℝ) + (1 : ℝ) + 1)) = 1 := by
      have harg : ((((0 : Fin 1 → ℕ) 0 : ℝ) + (1 : ℝ) + 1)) = 2 := by simp; norm_num
      rw [harg, Real.Gamma_two]
    rw [hlhs, h0, hg1, hg2] at h
    simp only [mul_one, div_one] at h
    exact h
  have hconst : bergmanConst 1 2 = 2 / Real.pi := by
    rw [bergmanConst_def]
    have hg3 : Real.Gamma ((2 : ℝ) + 1) = 2 := by
      rw [Real.Gamma_add_one (by norm_num), Real.Gamma_two, mul_one]
    have hg2 : Real.Gamma (2 - ((1 : ℕ) : ℝ) + 1) = 1 := by
      have harg : (2 : ℝ) - ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
      rw [harg, Real.Gamma_two]
    rw [hg3, hg2, pow_one, one_mul]
  let w : EuclideanSpace ℂ (Fin 1) → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (bergmanConst 1 2 * (1 - ‖z‖) ^ (((2 : ℕ) : ℝ) - 2))
  have hw : w = fun _ ↦ ENNReal.ofReal (2 / Real.pi) := by
    ext z
    dsimp [w]
    rw [hconst, sub_self, Real.rpow_zero, mul_one]
  have hmass : (MeasureTheory.volume.restrict (unitBall 1)).withDensity w Set.univ = 2 := by
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hw,
      lintegral_const, Measure.restrict_apply_univ, hvol,
      ← ENNReal.ofReal_mul (div_nonneg zero_le_two Real.pi_pos.le),
      div_mul_cancel₀ 2 Real.pi_pos.ne']
    norm_num
  refine ⟨hmass, ?_, weightedBergmanMeasure_unitBall Nat.one_pos (by norm_num)⟩
  rw [hmass]
  norm_num

theorem erratum3_nonvacuity :
    ∃ (d n : ℕ) (α : ℝ) (_hd : 0 < d) (_ : d ≤ n) (_hdα : (d : ℝ) ≤ α),
      α = (n : ℝ) ∧
      weightedBergmanMeasure d α (unitBall d) = 1 ∧
      IsProbabilityMeasure (weightedBergmanMeasure d α) :=
  ⟨1, 2, 2, Nat.one_pos, by omega, by norm_num, by norm_num,
    weightedBergmanMeasure_unitBall Nat.one_pos (by norm_num),
    isProbabilityMeasure_weightedBergmanMeasure Nat.one_pos (by norm_num)⟩

/-- Non-vacuity of **Remark 4.2** (`main.tex:176`): the Toeplitz split exact sequences for
$d = 1$ and $n_k = 1 + k$ satisfy all typeclass and exactness hypotheses of
`remark4_2_splitExact_cqms_tendsto_qgh` simultaneously. -/
theorem remark4_2_nonvacuity :
    ∃ L : ∀ k : ℕ, CStarAlgebra.ExtendedLipSeminorm
        (toeplitzAlgebra Nat.one_pos (Nat.cast_le.mpr (Nat.le_add_right 1 k))),
      (∀ k : ℕ, (L k).IsLipNorm) ∧
      Tendsto (fun k : ℕ ↦
        CStarAlgebra.quantumGromovHausdorffDist (L k)
          (ContinuousMap.lipSeminorm (X := unitSphere 1))) atTop (𝓝 0) := by
  have hd : 0 < (1 : ℕ) := Nat.one_pos
  let hdn : ∀ k : ℕ, ((1 : ℕ) : ℝ) ≤ ((1 + k : ℕ) : ℝ) :=
    fun k ↦ Nat.cast_le.mpr (Nat.le_add_right 1 k)
  have : Nontrivial C(unitSphere 1, ℂ) := nontrivial_unitSphere_continuousMap hd
  have : ∀ k : ℕ, CompleteSpace (weightedBergmanSpace 1 (((1 + k : ℕ) : ℝ))) :=
    fun k ↦ completeSpace_weightedBergmanSpace (by
      have hk : ((1 : ℕ) : ℝ) ≤ ((1 + k : ℕ) : ℝ) := by exact_mod_cast (Nat.le_add_right 1 k)
      linarith)
  have : ∀ k : ℕ, TopologicalSpace.SeparableSpace
      (weightedBergmanSpace 1 (((1 + k : ℕ) : ℝ))) :=
    fun k ↦ separableSpace_weightedBergmanSpace hd (hdn k)
  let _ (k : ℕ) := instIsClosedToeplitzAlgebra hd (hdn k)
  let _ (k : ℕ) : PartialOrder (toeplitzAlgebra hd (hdn k)) :=
    instPartialOrderToeplitzAlgebra hd (hdn k)
  let _ (k : ℕ) : StarOrderedRing (toeplitzAlgebra hd (hdn k)) :=
    instStarOrderedRingToeplitzAlgebra hd (hdn k)
  exact @remark4_2_splitExact_cqms_tendsto_qgh
    C(unitSphere 1, ℂ) _ _ _ _ ContinuousMap.lipSeminorm
    (ContinuousMap.isLipNorm_lipSeminorm (X := unitSphere 1))
    (fun k ↦ weightedBergmanSpace 1 (((1 + k : ℕ) : ℝ))) _ _ _ _
    (fun k ↦ toeplitzAlgebra hd (hdn k)) _ _ _
    (fun k ↦ toeplitzQuotientHom hd (hdn k))
    (fun k ↦ toeplitzRadialSplitting hd (hdn k))
    (fun k ↦ toeplitzRadialSplitting_one hd (hdn k))
    (fun k ↦ toeplitzCompactInclusion hd (hdn k))
    (fun k ↦ toeplitzCompactInclusion_injective hd (hdn k))
    (fun k c ↦ toeplitzQuotientHom_toeplitzCompactInclusion hd (hdn k) c)
    (fun k f ↦ toeplitzQuotientHom_toeplitzRadialSplitting hd (hdn k) f)
    (fun k T hT ↦ ker_toeplitzQuotientHom_subset_range hd (hdn k) T hT)

end Papers.arxiv_2211_04321
