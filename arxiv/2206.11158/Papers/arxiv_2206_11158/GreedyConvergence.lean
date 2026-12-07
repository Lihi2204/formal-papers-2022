module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Andres Rivero, Pierluigi Vellucci, "A
   Solution for the Greedy Approximation of a Step Function with a Waveform Dictionary",
   arXiv:2206.11158, https://arxiv.org/abs/2206.11158, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106890. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.WeakGreedy
public import Papers.arxiv_2206_11158.Algorithm

import Mathlib.Analysis.PSeries

/-!
# Weak Greedy Convergence Criterion and Rectangular Wavelet Matching Pursuit Convergence

This module connects the matching pursuit dictionaries and discrete consecutive-subarray wavelet
greedy algorithm in $L^2(\mathbb{R})$ and $L^2(\mathbb{R}; \mathbb{C})$ to the general
Hilbert-space weak greedy characterization, establishing Hilbert-dictionary instances for all
three rectangular dictionaries, the necessary and sufficient monotone weakness convergence
criterion, and unconditional $L^2(\mathbb{R})$, coefficient-wise, and Parseval-energy
convergence of iterated rectangular wavelet matching pursuit on arbitrary step functions under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_11158.isHilbertDictionary_waveletDictLp`,
  `Papers.arxiv_2206_11158.isHilbertDictionary_waveletDictLpℂ`,
  `Papers.arxiv_2206_11158.isHilbertDictionary_waveformDictLp`: unit-norm and dense-span
  Hilbert-dictionary proofs for the real wavelet, complex-embedded wavelet, and full
  time-frequency waveform dictionaries in $L^2(\mathbb{R})$ and $L^2(\mathbb{R}; \mathbb{C})$.
* `Papers.arxiv_2206_11158.theorem_weak_greedy_convergence`,
  `Papers.arxiv_2206_11158.theorem_weak_greedy_residual_tendsto_zero_iff`,
  `Papers.arxiv_2206_11158.theorem_weak_greedy_convergence_oneIndexed`: necessary and sufficient
  series divergence criterion `¬ Summable (fun k ↦ τ k / (k + 1))` for convergence of weak greedy
  algorithms across complete inner product spaces and Hilbert dictionaries.
* `Papers.arxiv_2206_11158.isWeakGreedyRealization_mpIterResidual`,
  `Papers.arxiv_2206_11158.mpIterResidual_tendsto_zero_of_not_summable`,
  `Papers.arxiv_2206_11158.tendsto_sum_mpIterResidual_of_not_summable`: bridge from
  `mpIterResidual` on $L^2(\mathbb{R}; \mathbb{K})$ to `InnerProductSpace.IsWeakGreedyRealization`
  and strong $L^2$ convergence under `¬ Summable (fun k ↦ τ k / (k + 1))`.
* `Papers.arxiv_2206_11158.isWeakGreedyRealization_iterGreedy`,
  `Papers.arxiv_2206_11158.tendsto_stepFunLp_iterGreedyCoeffs_zero`,
  `Papers.arxiv_2206_11158.tendsto_iterGreedyApproxLp`,
  `Papers.arxiv_2206_11158.tendsto_iterGreedyCoeffs_zero`,
  `Papers.arxiv_2206_11158.hasSum_iterGreedy_energy`: unconditional convergence of the discrete
  rectangular wavelet greedy algorithm in $L^2(\mathbb{R})$, entrywise on `Fin N → ℝ`, pointwise
  on `ℝ`, and in Parseval energy.

## Source correspondence

* Formalized version: `arXiv:2206.11158v2` (`0templateArxiv.tex`, Section 2.1 lines 352–372 and
  Section 4 lines 772–789).
* Weak greedy convergence criterion (Theorem 2.2, lines 352–368):
  `theorem_weak_greedy_convergence`, `theorem_weak_greedy_residual_tendsto_zero_iff`,
  `theorem_weak_greedy_convergence_oneIndexed`, `mpIterResidual_tendsto_zero_of_not_summable`,
  `tendsto_sum_mpIterResidual_of_not_summable`.
* Harmonic-series convergence guarantee for rectangular wavelet matching pursuit on step functions
  (lines 370–372, 772–789): `isHilbertDictionary_waveletDictLp`, `not_summable_one_div_succ`,
  `isWeakGreedyRealization_iterGreedy`, `tendsto_stepFunLp_iterGreedyCoeffs_zero`,
  `tendsto_iterGreedyApproxLp`, `tendsto_iterGreedyCoeffs_zero`, `hasSum_iterGreedy_energy`.
-/

public section

open MeasureTheory Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2206_11158

/-! ### 1. Hilbert-Dictionary Instances in $L^2(\mathbb{R})$ and $L^2(\mathbb{R}; \mathbb{C})$ -/

/-- The rectangular real wavelet dictionary `waveletDictLp` is a Hilbert dictionary in
$L^2(\mathbb{R})$: every atom has unit norm and its real linear span is dense. -/
theorem isHilbertDictionary_waveletDictLp :
    InnerProductSpace.IsHilbertDictionary ℝ waveletDictLp := by
  rw [InnerProductSpace.isHilbertDictionary_iff_forall_inner_eq_zero]
  refine ⟨?_, fun f hf ↦ eq_zero_of_forall_inner_waveletAtomLp_eq_zero fun t ht u ↦
    hf (waveletAtomLp t ht u) (mem_waveletDictLp_iff.mpr ⟨t, ht, u, rfl⟩)⟩
  rintro g hg
  obtain ⟨t, ht, u, rfl⟩ := mem_waveletDictLp_iff.mp hg
  exact norm_waveletAtomLp t ht u

/-- The real linear span of `waveletDictLp` is topologically dense in $L^2(\mathbb{R})$. -/
theorem topologicalClosure_span_waveletDictLp :
    (Submodule.span ℝ waveletDictLp).topologicalClosure = ⊤ :=
  (InnerProductSpace.isHilbertDictionary_iff.mp isHilbertDictionary_waveletDictLp).2

/-- The complex-embedded rectangular wavelet dictionary `waveletDictLpℂ` is a Hilbert dictionary
in $L^2(\mathbb{R}; \mathbb{C})$. -/
theorem isHilbertDictionary_waveletDictLpℂ :
    InnerProductSpace.IsHilbertDictionary ℂ waveletDictLpℂ := by
  rw [InnerProductSpace.isHilbertDictionary_iff_forall_inner_eq_zero]
  refine ⟨?_, fun f hf ↦ eq_zero_of_forall_inner_waveletDictLpℂ_eq_zero fun t ht u ↦
    hf (waveformAtomLp t ht 0 u) (mem_waveletDictLpℂ_iff.mpr ⟨t, ht, u, rfl⟩)⟩
  rintro g hg
  obtain ⟨t, ht, u, rfl⟩ := mem_waveletDictLpℂ_iff.mp hg
  exact norm_waveformAtomLp t ht 0 u

/-- The complex linear span of `waveletDictLpℂ` is topologically dense in
$L^2(\mathbb{R}; \mathbb{C})$. -/
theorem topologicalClosure_span_waveletDictLpℂ :
    (Submodule.span ℂ waveletDictLpℂ).topologicalClosure = ⊤ :=
  (InnerProductSpace.isHilbertDictionary_iff.mp isHilbertDictionary_waveletDictLpℂ).2

/-- The full rectangular time-frequency waveform dictionary `waveformDictLp` is a Hilbert
dictionary in $L^2(\mathbb{R}; \mathbb{C})$. -/
theorem isHilbertDictionary_waveformDictLp :
    InnerProductSpace.IsHilbertDictionary ℂ waveformDictLp := by
  rw [InnerProductSpace.isHilbertDictionary_iff_forall_inner_eq_zero]
  refine ⟨?_, fun f hf ↦ eq_zero_of_forall_inner_waveformAtomLp_eq_zero fun t ht ξ u ↦
    hf (waveformAtomLp t ht ξ u) (mem_waveformDictLp_iff.mpr ⟨t, ht, ξ, u, rfl⟩)⟩
  rintro g hg
  obtain ⟨t, ht, ξ, u, rfl⟩ := mem_waveformDictLp_iff.mp hg
  exact norm_waveformAtomLp t ht ξ u

/-- The complex linear span of `waveformDictLp` is topologically dense in
$L^2(\mathbb{R}; \mathbb{C})$. -/
theorem topologicalClosure_span_waveformDictLp :
    (Submodule.span ℂ waveformDictLp).topologicalClosure = ⊤ :=
  (InnerProductSpace.isHilbertDictionary_iff.mp isHilbertDictionary_waveformDictLp).2

/-! ### 2. Weak Greedy Convergence Criterion and $L^2(\mathbb{R})$ Residual Bridge -/

section WeakGreedyCriterion

universe u

/-- Necessary and sufficient condition for universal strong convergence of weak greedy partial
sums across all complete `𝕜`-inner product spaces and Hilbert dictionaries for a monotone or
antitone weakness sequence `τ : ℕ → ℝ` valued in `[0, 1]`. -/
theorem theorem_weak_greedy_convergence (𝕜 : Type*) [RCLike 𝕜] {τ : ℕ → ℝ}
    (hτ₀ : ∀ k, 0 ≤ τ k) (hτ₁ : ∀ k, τ k ≤ 1) (hmono : Monotone τ ∨ Antitone τ) :
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
      (D : Set H), InnerProductSpace.IsHilbertDictionary 𝕜 D → ∀ (f : H) (r φ : ℕ → H),
        InnerProductSpace.IsWeakGreedyRealization 𝕜 D τ f r φ →
          Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ⟪φ j, r j⟫_𝕜 • φ j) atTop (nhds f)) ↔
      ¬ Summable (fun k : ℕ ↦ τ k / (k + 1 : ℝ)) :=
  InnerProductSpace.weakGreedy_converges_iff_not_summable 𝕜 hτ₀ hτ₁ hmono

/-- Residual-convergence form of the necessary and sufficient weak greedy criterion: universal
convergence `r n → 0` holds if and only if `∑ (τ k / (k + 1))` diverges. -/
theorem theorem_weak_greedy_residual_tendsto_zero_iff (𝕜 : Type*) [RCLike 𝕜] {τ : ℕ → ℝ}
    (hτ₀ : ∀ k, 0 ≤ τ k) (hτ₁ : ∀ k, τ k ≤ 1) (hmono : Monotone τ ∨ Antitone τ) :
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
      (D : Set H), InnerProductSpace.IsHilbertDictionary 𝕜 D → ∀ (f : H) (r φ : ℕ → H),
        InnerProductSpace.IsWeakGreedyRealization 𝕜 D τ f r φ →
          Tendsto r atTop (nhds 0)) ↔
      ¬ Summable (fun k : ℕ ↦ τ k / (k + 1 : ℝ)) :=
  InnerProductSpace.weakGreedy_tendsto_zero_iff_not_summable 𝕜 hτ₀ hτ₁ hmono

/-- One-indexed formulation of the weak greedy convergence criterion for a sequence `t : ℕ → ℝ`
sampled at positive indices `k + 1` (`k ≥ 0`), matching `∑_{m ≥ 1} t_m / m = ∞`. -/
theorem theorem_weak_greedy_convergence_oneIndexed (𝕜 : Type*) [RCLike 𝕜] {t : ℕ → ℝ}
    (ht₀ : ∀ k, 0 ≤ t (k + 1)) (ht₁ : ∀ k, t (k + 1) ≤ 1)
    (hmono : Monotone (fun k ↦ t (k + 1)) ∨ Antitone (fun k ↦ t (k + 1))) :
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
      (D : Set H), InnerProductSpace.IsHilbertDictionary 𝕜 D → ∀ (f : H) (r φ : ℕ → H),
        InnerProductSpace.IsWeakGreedyRealization 𝕜 D (fun k ↦ t (k + 1)) f r φ →
          Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ⟪φ j, r j⟫_𝕜 • φ j) atTop (nhds f)) ↔
      ¬ Summable (fun k : ℕ ↦ t (k + 1) / (k + 1 : ℝ)) :=
  theorem_weak_greedy_convergence 𝕜 ht₀ ht₁ hmono

end WeakGreedyCriterion

/-- The single-step matching pursuit residual `mpResidual` on $L^2(\mathbb{R}; \mathbb{K})$ agrees
with `InnerProductSpace.weakGreedyResidual`. -/
@[simp, grind =]
theorem mpResidual_eq_weakGreedyResidual {𝕜 : Type*} [RCLike 𝕜]
    (f g : Lp 𝕜 2 (volume : Measure ℝ)) :
    mpResidual f g = InnerProductSpace.weakGreedyResidual 𝕜 f g := by
  rw [mpResidual_def, InnerProductSpace.weakGreedyResidual_apply]

/-- Equivalence between `IsWeakGreedyStep D f g α` on $L^2(\mathbb{R}; \mathbb{K})$ and
`0 ≤ α ∧ α ≤ 1 ∧ InnerProductSpace.IsWeakGreedyStep 𝕜 D α f g`. -/
theorem isWeakGreedyStep_iff_innerProductSpace {𝕜 : Type*} [RCLike 𝕜]
    {D : Set (Lp 𝕜 2 (volume : Measure ℝ))} {f g : Lp 𝕜 2 (volume : Measure ℝ)} {α : ℝ} :
    IsWeakGreedyStep D f g α ↔
      0 ≤ α ∧ α ≤ 1 ∧ InnerProductSpace.IsWeakGreedyStep 𝕜 D α f g := by
  rw [isWeakGreedyStep_iff, dictSupInner_def, InnerProductSpace.isWeakGreedyStep_iff]
  tauto

/-- Every `IsWeakGreedyStep` in $L^2(\mathbb{R}; \mathbb{K})$ yields an
`InnerProductSpace.IsWeakGreedyStep`. -/
theorem IsWeakGreedyStep.to_innerProductSpace {𝕜 : Type*} [RCLike 𝕜]
    {D : Set (Lp 𝕜 2 (volume : Measure ℝ))} {f g : Lp 𝕜 2 (volume : Measure ℝ)} {α : ℝ}
    (h : IsWeakGreedyStep D f g α) :
    InnerProductSpace.IsWeakGreedyStep 𝕜 D α f g :=
  (isWeakGreedyStep_iff_innerProductSpace.mp h).2.2

/-- Iterated matching pursuit residuals `mpIterResidual f atoms` form an
`InnerProductSpace.IsWeakGreedyRealization` whenever each step satisfies `IsWeakGreedyStep`. -/
theorem isWeakGreedyRealization_mpIterResidual {𝕜 : Type*} [RCLike 𝕜]
    {D : Set (Lp 𝕜 2 (volume : Measure ℝ))} {τ : ℕ → ℝ} {f : Lp 𝕜 2 (volume : Measure ℝ)}
    {atoms : ℕ → Lp 𝕜 2 (volume : Measure ℝ)}
    (hstep : ∀ n, IsWeakGreedyStep D (mpIterResidual f atoms n) (atoms n) (τ n)) :
    InnerProductSpace.IsWeakGreedyRealization 𝕜 D τ f (mpIterResidual f atoms) atoms := by
  rw [InnerProductSpace.isWeakGreedyRealization_iff]
  refine ⟨mpIterResidual_zero f atoms, fun n ↦ ⟨(hstep n).to_innerProductSpace, ?_⟩⟩
  rw [mpIterResidual_succ, mpResidual_eq_weakGreedyResidual]

/-- For any Hilbert dictionary `D` in $L^2(\mathbb{R}; \mathbb{K})$ and non-summable weighted
harmonic sequence `τ k / (k + 1)`, every weak greedy sequence `mpIterResidual f atoms n` converges
strongly to `0`. -/
theorem mpIterResidual_tendsto_zero_of_not_summable {𝕜 : Type*} [RCLike 𝕜]
    {D : Set (Lp 𝕜 2 (volume : Measure ℝ))} (hD : InnerProductSpace.IsHilbertDictionary 𝕜 D)
    {τ : ℕ → ℝ} (hτ₀ : ∀ k, 0 ≤ τ k) (hdiv : ¬ Summable (fun k : ℕ ↦ τ k / (k + 1 : ℝ)))
    {f : Lp 𝕜 2 (volume : Measure ℝ)} {atoms : ℕ → Lp 𝕜 2 (volume : Measure ℝ)}
    (hstep : ∀ n, IsWeakGreedyStep D (mpIterResidual f atoms n) (atoms n) (τ n)) :
    Tendsto (mpIterResidual f atoms) atTop (nhds 0) :=
  (isWeakGreedyRealization_mpIterResidual hstep).tendsto_zero_of_not_summable hD hτ₀ hdiv

/-- Partial-sum convergence `∑_{j < n} ⟪atoms j, R^j f⟫_𝕜 • atoms j → f` in
$L^2(\mathbb{R}; \mathbb{K})$ under `¬ Summable (fun k ↦ τ k / (k + 1))`. -/
theorem tendsto_sum_mpIterResidual_of_not_summable {𝕜 : Type*} [RCLike 𝕜]
    {D : Set (Lp 𝕜 2 (volume : Measure ℝ))} (hD : InnerProductSpace.IsHilbertDictionary 𝕜 D)
    {τ : ℕ → ℝ} (hτ₀ : ∀ k, 0 ≤ τ k) (hdiv : ¬ Summable (fun k : ℕ ↦ τ k / (k + 1 : ℝ)))
    {f : Lp 𝕜 2 (volume : Measure ℝ)} {atoms : ℕ → Lp 𝕜 2 (volume : Measure ℝ)}
    (hstep : ∀ n, IsWeakGreedyStep D (mpIterResidual f atoms n) (atoms n) (τ n)) :
    Tendsto
      (fun n ↦ ∑ j ∈ Finset.range n, ⟪atoms j, mpIterResidual f atoms j⟫_𝕜 • atoms j)
      atTop (nhds f) :=
  (isWeakGreedyRealization_mpIterResidual hstep).tendsto_sum_of_not_summable hD hτ₀ hdiv

/-! ### 3. Unconditional Convergence of Rectangular Wavelet Matching Pursuit -/

/-- Divergence of the shifted harmonic series `∑ (1 / (k + 1))`, corresponding to constant optimal
greedy parameter `τ = 1`. -/
theorem not_summable_one_div_succ : ¬ Summable (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ)) := by
  intro hsum
  have hshift : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
    hsum.congr fun k ↦ by push_cast; rfl
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hshift)

/-- The discrete consecutive-subarray wavelet greedy algorithm produces an optimal (`τ = 1`)
`InnerProductSpace.IsWeakGreedyRealization` for `stepFunLp a` with respect to `waveletDictLp`. -/
theorem isWeakGreedyRealization_iterGreedy {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) :
    InnerProductSpace.IsWeakGreedyRealization ℝ waveletDictLp (fun _ ↦ 1) (stepFunLp a)
      (fun m ↦ stepFunLp (iterGreedyCoeffs a hN m)) (iterGreedyAtom a hN) := by
  have hres : (fun m ↦ stepFunLp (iterGreedyCoeffs a hN m)) =
      mpIterResidual (stepFunLp a) (iterGreedyAtom a hN) :=
    funext (stepFunLp_iterGreedyCoeffs_eq_mpIterResidual a hN)
  rw [hres]
  refine isWeakGreedyRealization_mpIterResidual fun m ↦ ?_
  rw [← stepFunLp_iterGreedyCoeffs_eq_mpIterResidual a hN m]
  exact isWeakGreedyStep_iterGreedy a hN m

/-- The step-function residuals `stepFunLp (iterGreedyCoeffs a hN m)` converge strongly to `0` in
$L^2(\mathbb{R})$ as `m → ∞`. -/
theorem tendsto_stepFunLp_iterGreedyCoeffs_zero {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) :
    Tendsto (fun m ↦ stepFunLp (iterGreedyCoeffs a hN m)) atTop (nhds 0) :=
  (isWeakGreedyRealization_iterGreedy a hN).tendsto_zero_of_not_summable
    isHilbertDictionary_waveletDictLp (fun _ ↦ zero_le_one) not_summable_one_div_succ

/-- The $L^2(\mathbb{R})$ residual norms `‖stepFunLp (iterGreedyCoeffs a hN m)‖` converge to `0`
monotonically as `m → ∞`. -/
theorem tendsto_norm_stepFunLp_iterGreedyCoeffs_zero {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) :
    Tendsto (fun m ↦ ‖stepFunLp (iterGreedyCoeffs a hN m)‖) atTop (nhds 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_stepFunLp_iterGreedyCoeffs_zero a hN)

/-- The `m`-term discrete wavelet greedy approximations `iterGreedyApproxLp a hN m` converge
strongly in $L^2(\mathbb{R})$ to `stepFunLp a` as `m → ∞`. -/
theorem tendsto_iterGreedyApproxLp {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) :
    Tendsto (iterGreedyApproxLp a hN) atTop (nhds (stepFunLp a)) := by
  have h := (isWeakGreedyRealization_iterGreedy a hN).tendsto_sum_of_not_summable
    isHilbertDictionary_waveletDictLp (fun _ ↦ zero_le_one) not_summable_one_div_succ
  simpa only [← iterGreedyApproxLp_def] using h

/-- Parseval coordinate bound: every entry `|b i|` of a finite real sequence is bounded above by
the $L^2(\mathbb{R})$ norm `‖stepFunLp b‖`. -/
theorem abs_apply_le_norm_stepFunLp {N : ℕ} (b : Fin N → ℝ) (i : Fin N) :
    |b i| ≤ ‖stepFunLp b‖ := by
  have hsq : |b i| ^ 2 ≤ ‖stepFunLp b‖ ^ 2 := by
    rw [sq_abs, norm_stepFunLp_sq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (b j)) (Finset.mem_univ i)
  nlinarith [abs_nonneg (b i), norm_nonneg (stepFunLp b)]

/-- Every coordinate `iterGreedyCoeffs a hN m i` of the transformed residual sequence converges to
`0` as `m → ∞`. -/
theorem tendsto_iterGreedyCoeffs_zero {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) (i : Fin N) :
    Tendsto (fun m ↦ iterGreedyCoeffs a hN m i) atTop (nhds 0) :=
  squeeze_zero_norm
    (fun m ↦ by simpa only [Real.norm_eq_abs] using
      abs_apply_le_norm_stepFunLp (iterGreedyCoeffs a hN m) i)
    (tendsto_norm_stepFunLp_iterGreedyCoeffs_zero a hN)

/-- The transformed coefficient vectors `iterGreedyCoeffs a hN m` converge to `0` in
`Fin N → ℝ`. -/
theorem tendsto_iterGreedyCoeffs_pi_zero {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) :
    Tendsto (iterGreedyCoeffs a hN) atTop (nhds 0) :=
  tendsto_pi_nhds.mpr (tendsto_iterGreedyCoeffs_zero a hN)

/-- Pointwise convergence of the reconstructed step functions
`stepFun (a - iterGreedyCoeffs a hN m) x → stepFun a x` for every `x : ℝ`. -/
theorem tendsto_stepFun_sub_iterGreedyCoeffs {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) (x : ℝ) :
    Tendsto (fun m ↦ stepFun (a - iterGreedyCoeffs a hN m) x) atTop (nhds (stepFun a x)) := by
  classical
  have hsum : ∀ s : Finset (Fin N),
      Tendsto (fun m ↦ ∑ i ∈ s, (a i - iterGreedyCoeffs a hN m i) * rect (x - ((i : ℕ) + 1 : ℝ)))
        atTop (nhds (∑ i ∈ s, a i * rect (x - ((i : ℕ) + 1 : ℝ)))) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      refine Tendsto.add ?_ ih
      simpa only [sub_zero] using
        (tendsto_const_nhds.sub (tendsto_iterGreedyCoeffs_zero a hN i)).mul_const _
  simpa only [stepFun_apply, Pi.sub_apply] using hsum Finset.univ

/-- Infinite Parseval energy identity for the discrete wavelet greedy algorithm:
`∑' i, |⟪g_i, stepFunLp (R^i a)⟫_ℝ| ^ 2 = ‖stepFunLp a‖ ^ 2`. -/
theorem hasSum_iterGreedy_energy {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) :
    HasSum
      (fun i : ℕ ↦
        |⟪iterGreedyAtom a hN i, stepFunLp (iterGreedyCoeffs a hN i)⟫_ℝ| ^ 2)
      (‖stepFunLp a‖ ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun i ↦ sq_nonneg _]
  have hdecom :
      (fun m : ℕ ↦ ∑ i ∈ Finset.range m,
        |⟪iterGreedyAtom a hN i, stepFunLp (iterGreedyCoeffs a hN i)⟫_ℝ| ^ 2) =
      fun m : ℕ ↦ ‖stepFunLp a‖ ^ 2 - ‖stepFunLp (iterGreedyCoeffs a hN m)‖ ^ 2 := by
    ext m
    linarith [norm_stepFunLp_sq_eq_sum_iterGreedy a hN m]
  rw [hdecom]
  have hsq : Tendsto (fun m ↦ ‖stepFunLp (iterGreedyCoeffs a hN m)‖ ^ 2) atTop (nhds 0) := by
    simpa using (tendsto_norm_stepFunLp_iterGreedyCoeffs_zero a hN).pow 2
  simpa only [sub_zero] using tendsto_const_nhds.sub hsq

end Papers.arxiv_2206_11158
