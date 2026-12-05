module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjie Zhao, "Minimal subsystems of given
   mean dimension in Bernstein spaces", arXiv:2204.03902v1, https://arxiv.org/abs/2204.03902v1, DOI:
   https://doi.org/10.1007/s10884-022-10245-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03902.SubshiftTower
public import PaperLib.Analysis.Fourier.BernsteinSampling

/-!
# Oversampled Uniqueness, Lattice Interpolation, and Interpolation Kernels

This module formalizes §2.3 (`main.tex:479-504`) and the lattice interpolation kernel interface
used in §3 Part 1–2 (`main.tex:630-635`) of Jianjie Zhao, *Minimal subsystems of given mean
dimension in Bernstein spaces* (`arXiv:2204.03902`):

1. **Oversampled uniqueness (`thm2_2_sampling`)**: `RealBernsteinSpace (Set.Icc (-a) a)` vanishes
   identically when sampled to zero on $d \mathbb{Z}$ with $2 a d < 1$.
2. **Cardinal and lattice Schwartz interpolation (`thm2_3_interpolation`, `cor2_4_interpolation`,
   `cor2_4_interpolation_paper`)**: real-valued cardinal interpolation and complex-valued lattice
   interpolation on $[t_1, t_2]$, together with the real-codomain counterexample
   `cor2_4_real_counterexample` on $[1, 4]$.
3. **Interpolation kernels (`InterpolationKernel`, `exists_interpolationKernel`)**: bundled
   Schwartz lattice interpolants on $[a + \varepsilon_0, b]$ adapted to `SignalParams`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_03902

open Filter Function Set Topology
open scoped SchwartzMap Pointwise

/-! ### 1. Sampling, Interpolation, and Real-Codomain Counterexample -/

/-- Oversampled uniqueness on real Bernstein spaces: if $d > 0$, $2 a d < 1$, and
$f \in \mathcal{B}_{\mathbb{R}}([-a, a])$ vanishes on $d \mathbb{Z}$, then $f = 0$. -/
theorem thm2_2_sampling {a d : ℝ} (hd : 0 < d) (had : 2 * a * d < 1)
    {f : BoundedContinuousFunction.RealBernsteinSpace (Set.Icc (-a) a)}
    (h0 : ∀ n : ℤ, f.1 (d * (n : ℝ)) = 0) : f = 0 :=
  BoundedContinuousFunction.RealBernsteinSpace.eq_of_samples_eq hd had fun n ↦ by
    simp [h0 n]

/-- Existence of a rapidly decreasing real-valued cardinal interpolant band-limited to
$[-(1 + \varepsilon)/2, (1 + \varepsilon)/2]$ with $f(0) = 1$ and $f(n) = 0$ for
nonzero $n \in \mathbb{Z}$. -/
theorem thm2_3_interpolation {ε : ℝ} (hε : 0 < ε) :
    ∃ f : 𝓢(ℝ, ℝ),
      f.toBoundedContinuousFunction.IsRealBandLimitedOn
        (Set.Icc (-(1 + ε) / 2) ((1 + ε) / 2)) ∧
      f 0 = 1 ∧ ∀ n : ℤ, n ≠ 0 → f (n : ℝ) = 0 :=
  SchwartzMap.exists_real_bandLimited_cardinal_interpolation hε

/-- Complex-valued lattice Schwartz interpolation on $[t_1, t_2]$ whenever $u, v > 0$ and
$v / u < t_2 - t_1$. -/
theorem cor2_4_interpolation {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {t₁ t₂ : ℝ}
    (ht : (v : ℝ) / (u : ℝ) < t₂ - t₁) :
    ∃ f : 𝓢(ℝ, ℂ),
      f.toBoundedContinuousFunction.IsBandLimitedOn (Set.Icc t₁ t₂) ∧
      f 0 = 1 ∧
      (∀ n : ℤ, n ≠ 0 → f (((u : ℝ) / (v : ℝ)) * (n : ℝ)) = 0) ∧
      ∃ C₁ > 0, ∀ x : ℝ, ‖f x‖ ≤ C₁ / (1 + x ^ 2) := by
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hδ : (0 : ℝ) < (u : ℝ) / (v : ℝ) := div_pos hu_pos hv_pos
  have ht' : 1 / ((u : ℝ) / (v : ℝ)) < t₂ - t₁ := by rwa [one_div_div]
  exact SchwartzMap.exists_complex_bandLimited_lattice_interpolation hδ ht'

/-- Lattice Schwartz interpolation specialization under the margin $v / u + 1 < t_2 - t_1$. -/
theorem cor2_4_interpolation_paper {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {t₁ t₂ : ℝ}
    (ht : (v : ℝ) / (u : ℝ) + 1 < t₂ - t₁) :
    ∃ f : 𝓢(ℝ, ℂ),
      f.toBoundedContinuousFunction.IsBandLimitedOn (Set.Icc t₁ t₂) ∧
      f 0 = 1 ∧
      (∀ n : ℤ, n ≠ 0 → f (((u : ℝ) / (v : ℝ)) * (n : ℝ)) = 0) ∧
      ∃ C₁ > 0, ∀ x : ℝ, ‖f x‖ ≤ C₁ / (1 + x ^ 2) :=
  cor2_4_interpolation hu hv (by linarith)

/-- Counterexample showing necessity of complex-valued functions for positive spectral intervals:
for $u = v = 1$ and $[t_1, t_2] = [1, 4]$, $1 / 1 + 1 < 4 - 1$ holds, yet every real-valued
Schwartz function band-limited to $[1, 4]$ vanishes identically and hence cannot satisfy $f(0) = 1$.
-/
theorem cor2_4_real_counterexample :
    0 < (1 : ℕ) ∧ 0 < (1 : ℕ) ∧ ((1 : ℝ) / (1 : ℝ) + 1 < 4 - 1) ∧
      ∀ f : 𝓢(ℝ, ℝ),
        f.toBoundedContinuousFunction.IsRealBandLimitedOn (Set.Icc 1 4) →
          f = 0 ∧ f 0 ≠ 1 := by
  refine ⟨Nat.one_pos, Nat.one_pos, by norm_num, fun f hf ↦ ?_⟩
  have hdj : Disjoint (Set.Icc (1 : ℝ) 4) (-(Set.Icc (1 : ℝ) 4)) := by
    refine Set.disjoint_left.mpr fun ξ h1 h2 ↦ ?_
    rw [Set.mem_neg, Set.mem_Icc] at h2
    linarith [h1.1, h2.1]
  have hbcf : f.toBoundedContinuousFunction = 0 :=
    hf.eq_zero_of_disjoint_neg isCompact_Icc hdj
  have hf0 : f = 0 := by
    ext x
    exact congrFun (congrArg DFunLike.coe hbcf) x
  refine ⟨hf0, ?_⟩
  simp [hf0]

/-! ### 2. Bundled Interpolation Kernel -/

/-- Bundled Schwartz lattice interpolation kernel on $[a + \varepsilon_0, b]$ adapted to `P`. -/
structure InterpolationKernel {a b s : ℝ} (P : SignalParams a b s) where
  /-- Rapidly decreasing complex interpolant function. -/
  fn : 𝓢(ℝ, ℂ)
  /-- Distributional spectral support inside $[a + \varepsilon_0, b]$. -/
  hbl : fn.toBoundedContinuousFunction.IsBandLimitedOn (Set.Icc (a + P.ε₀) b)
  /-- Cardinal normalization `fn 0 = 1`. -/
  hzero : fn 0 = 1
  /-- Lattice vanishing at nonzero multiples of $p / q$. -/
  hlattice : ∀ n : ℤ, n ≠ 0 → fn (((P.p : ℝ) / (P.q : ℝ)) * (n : ℝ)) = 0
  /-- Positive quadratic decay constant. -/
  C₁ : ℝ
  /-- Strict positivity of `C₁`. -/
  hC₁_pos : 0 < C₁
  /-- Pointwise quadratic decay bound `‖fn x‖ ≤ C₁ / (1 + x ^ 2)`. -/
  hdecay : ∀ x : ℝ, ‖fn x‖ ≤ C₁ / (1 + x ^ 2)

/-- Existence of an `InterpolationKernel P` for any admissible `SignalParams`. -/
theorem exists_interpolationKernel {a b s : ℝ} (P : SignalParams a b s) :
    Nonempty (InterpolationKernel P) := by
  have hq : 0 < P.q := by have := P.hq_pos; omega
  have ht : (P.q : ℝ) / (P.p : ℝ) < b - (a + P.ε₀) := by linarith [P.hqp_lt]
  obtain ⟨fn, hbl, hzero, hlattice, C₁, hC₁, hdecay⟩ :=
    cor2_4_interpolation P.p_pos hq ht
  exact ⟨⟨fn, hbl, hzero, hlattice, C₁, hC₁, hdecay⟩⟩

end Papers.arxiv_2204_03902
