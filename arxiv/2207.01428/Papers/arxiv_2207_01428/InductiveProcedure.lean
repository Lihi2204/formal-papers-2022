module

/- Source paper attribution (adapted work):
Filippo Dell'Oro and Vittorino Pata, "A hierarchy of heat conduction laws",
arXiv:2207.01428 (2022-07-04), https://arxiv.org/abs/2207.01428.
Copyright © 2022 Filippo Dell'Oro and Vittorino Pata.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Papers.arxiv_2207_01428.Foundations
public import Papers.arxiv_2207_01428.MemoryHierarchy

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Inductive Procedure for Heat Laws of Order $n$ (Section 6)

Formalizes Section 6 of Filippo Dell'Oro and Vittorino Pata, *A hierarchy of heat conduction laws*
(`arXiv:2207.01428v1`, `main.tex`, lines 775–816): deriving the
heat conduction law of order `n + 1` (`HeatLawOrderOn ... (n + 1)`) from the memory-relaxed law
of order `n` (`HeatLawOrderMemOn ... n`) via both exponential memory kernels
`g_{n+1}(s) = ε_{n+1}⁻¹ exp(-s / ε_{n+1})` (`ε_{n+1} > 0`) and the Dirac limit `ε_{n+1} = 0`,
together with the full induction `heatLawOrderOn_of_memChain` and non-degenerate joint
Fourier-mode witnesses.

## Main declarations

* **Section 6 — Inductive procedure**:
  `Papers.arxiv_2207_01428.HeatConduction.heatLawOrderMemOn_expMemoryKernel_succ`,
  `Papers.arxiv_2207_01428.HeatConduction.heatLawOrderMemOn_dirac_succ`,
  `Papers.arxiv_2207_01428.HeatConduction.heatLawOrderOn_of_memChain`.
* **Fourier-mode calculus helpers & non-degenerate joint witnesses**:
  `Papers.arxiv_2207_01428.HeatConduction.iteratedDeriv_witnessThermalChain`,
  `Papers.arxiv_2207_01428.HeatConduction.gradient_witnessThermalChain_eq`,
  `Papers.arxiv_2207_01428.HeatConduction.iteratedDeriv_witnessHeatFlux`,
  `Papers.arxiv_2207_01428.HeatConduction.witness_joint_orderOne_orderTwo_mem_npiu`,
  `Papers.arxiv_2207_01428.HeatConduction.witness_joint_orderOne_nmeno`,
  `Papers.arxiv_2207_01428.HeatConduction.witness_joint_orderTwo_hyperbolicMGT_nmeno`.

## Source correspondence

* Section 6 (`main.tex`, lines 775–816):
  `HeatConduction.heatLawOrderMemOn_expMemoryKernel_succ`,
  `HeatConduction.heatLawOrderMemOn_dirac_succ`,
  `HeatConduction.heatLawOrderOn_of_memChain`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_01428

namespace HeatConduction

open Filter MeasureTheory Set
open scoped BigOperators Gradient InnerProductSpace Topology

section Section6Induction

private lemma gradient_time_slice_continuousAt {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu : ContDiffOn ℝ (k + 2 : ℕ) (Function.uncurry u) (Ω ×ˢ I))
    {x : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hx : x ∈ Ω) (ht : t ∈ I) :
    ContinuousAt (fun τ ↦ gradient (fun y ↦ iteratedDeriv k (u y) τ) x) t := by
  let e : StrongDual ℝ (EuclideanSpace ℝ (Fin N)) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.toContinuousLinearEquiv
  have hcomm : ∀ τ ∈ I,
      gradient (fun y ↦ iteratedDeriv k (u y) τ) x =
        iteratedDeriv k (fun s ↦ gradient (fun y ↦ u y s) x) τ :=
    fun τ hτ ↦ gradient_iteratedDeriv_time_comm hΩ hI (hu.of_le (by norm_cast; omega)) hx hτ
  have hslice_u : ContDiffOn ℝ (k + 2 : ℕ) (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ u p.2 p.1)
      (I ×ˢ Ω) :=
    hu.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun p hp ↦ ⟨hp.2, hp.1⟩
  have hgrad_cd : ContDiffOn ℝ (k + 1 : ℕ) (fun s ↦ gradient (fun y ↦ u y s) x) I := by
    have hfderiv_cd : ContDiffOn ℝ (k + 1 : ℕ)
        (fun s ↦ fderiv ℝ (fun y ↦ u y s) x) I := by
      let pre : ((ℝ × EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ) →L[ℝ]
          (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) :=
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin N))).precomp ℝ
      have hcd : ContDiffOn ℝ (k + 1 : ℕ)
          (pre ∘ fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ u p.2 p.1)) (I ×ˢ Ω) :=
        pre.contDiff.comp_contDiffOn
          (hslice_u.fderiv_of_isOpen (hI.prod hΩ) (by norm_cast))
      have hcomp := hcd.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun s hs ↦ ⟨hs, hx⟩)
      refine hcomp.congr fun s hs ↦ ?_
      have hdiff :
          DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ u p.2 p.1) (s, x) :=
        ((hslice_u.contDiffAt ((hI.prod hΩ).mem_nhds ⟨hs, hx⟩)).of_le
          (by exact_mod_cast Nat.succ_pos (k + 1))).differentiableAt one_ne_zero
      ext v
      have h1 := (hdiff.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) s x)).fderiv
      simp only [pre, Function.comp_def, ContinuousLinearMap.precomp_apply]
      exact congrArg (fun T : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦ T v) h1
    exact e.contDiff.comp_contDiffOn hfderiv_cd
  have hiter_cd : ContDiffOn ℝ 1
      (fun τ ↦ iteratedDeriv k (fun s ↦ gradient (fun y ↦ u y s) x) τ) I :=
    contDiffOn_time_iteratedDeriv (E := EuclideanSpace ℝ (Fin 1))
      (F := EuclideanSpace ℝ (Fin N))
      (Ω := (Set.univ : Set (EuclideanSpace ℝ (Fin 1))))
      (f := fun (_ : EuclideanSpace ℝ (Fin 1)) s ↦ gradient (fun y ↦ u y s) x)
      isOpen_univ hI (m := ((k + 1 : ℕ) : WithTop ℕ∞)) (n := (1 : WithTop ℕ∞))
      (k := k) (by norm_cast; omega)
      (hgrad_cd.comp contDiff_snd.contDiffOn fun p hp ↦ hp.2) (Set.mem_univ 0)
  have hcont_iter : ContinuousAt
      (fun τ ↦ iteratedDeriv k (fun s ↦ gradient (fun y ↦ u y s) x) τ) t :=
    ((hiter_cd.contDiffAt (hI.mem_nhds ht)).differentiableAt one_ne_zero).continuousAt
  refine hcont_iter.congr ?_
  filter_upwards [hI.mem_nhds ht] with τ hτ
  exact (hcomm τ hτ).symm

private lemma hasDerivAt_gradient_iteratedDeriv {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) {k : ℕ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu : ContDiffOn ℝ (k + 2 : ℕ) (Function.uncurry u) (Ω ×ˢ I))
    {x : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hx : x ∈ Ω) (ht : t ∈ I) :
    HasDerivAt (fun τ ↦ gradient (fun y ↦ iteratedDeriv k (u y) τ) x)
      (gradient (fun y ↦ iteratedDeriv (k + 1) (u y) t) x) t := by
  let e : StrongDual ℝ (EuclideanSpace ℝ (Fin N)) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.toContinuousLinearEquiv
  have hslice_u : ContDiffOn ℝ (k + 2 : ℕ) (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ u p.2 p.1)
      (I ×ˢ Ω) :=
    hu.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun p hp ↦ ⟨hp.2, hp.1⟩
  have hgrad_cd : ContDiffOn ℝ (k + 1 : ℕ) (fun s ↦ gradient (fun y ↦ u y s) x) I := by
    let pre : ((ℝ × EuclideanSpace ℝ (Fin N)) →L[ℝ] ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin N))).precomp ℝ
    have hcd : ContDiffOn ℝ (k + 1 : ℕ)
        (pre ∘ fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ u p.2 p.1)) (I ×ˢ Ω) :=
      pre.contDiff.comp_contDiffOn
        (hslice_u.fderiv_of_isOpen (hI.prod hΩ) (by norm_cast))
    have hcomp := hcd.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun s hs ↦ ⟨hs, hx⟩)
    refine e.contDiff.comp_contDiffOn (hcomp.congr fun s hs ↦ ?_)
    have hdiff :
        DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ u p.2 p.1) (s, x) :=
      ((hslice_u.contDiffAt ((hI.prod hΩ).mem_nhds ⟨hs, hx⟩)).of_le
        (by exact_mod_cast Nat.succ_pos (k + 1))).differentiableAt one_ne_zero
    ext v
    have h1 := (hdiff.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) s x)).fderiv
    simp only [pre, Function.comp_def, ContinuousLinearMap.precomp_apply]
    exact congrArg (fun T : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ ↦ T v) h1
  have hiter_cd : ContDiffOn ℝ 1
      (fun τ ↦ iteratedDeriv k (fun s ↦ gradient (fun y ↦ u y s) x) τ) I :=
    contDiffOn_time_iteratedDeriv (E := EuclideanSpace ℝ (Fin 1))
      (F := EuclideanSpace ℝ (Fin N))
      (Ω := (Set.univ : Set (EuclideanSpace ℝ (Fin 1))))
      (f := fun (_ : EuclideanSpace ℝ (Fin 1)) s ↦ gradient (fun y ↦ u y s) x)
      isOpen_univ hI (m := ((k + 1 : ℕ) : WithTop ℕ∞)) (n := (1 : WithTop ℕ∞))
      (k := k) (by norm_cast; omega)
      (hgrad_cd.comp contDiff_snd.contDiffOn fun p hp ↦ hp.2) (Set.mem_univ 0)
  have hdiff_iter : DifferentiableAt ℝ
      (fun τ ↦ iteratedDeriv k (fun s ↦ gradient (fun y ↦ u y s) x) τ) t :=
    (hiter_cd.contDiffAt (hI.mem_nhds ht)).differentiableAt one_ne_zero
  have hev : (fun τ ↦ gradient (fun y ↦ iteratedDeriv k (u y) τ) x) =ᶠ[𝓝 t]
      fun τ ↦ iteratedDeriv k (fun s ↦ gradient (fun y ↦ u y s) x) τ := by
    filter_upwards [hI.mem_nhds ht] with τ hτ
    exact gradient_iteratedDeriv_time_comm hΩ hI (hu.of_le (by norm_cast; omega)) hx hτ
  refine (hdiff_iter.hasDerivAt.congr_of_eventuallyEq hev).congr_deriv ?_
  change deriv (iteratedDeriv k (fun s ↦ gradient (fun y ↦ u y s) x)) t =
    gradient (fun y ↦ iteratedDeriv (k + 1) (u y) t) x
  rw [← iteratedDeriv_succ, ← gradient_iteratedDeriv_time_comm hΩ hI hu hx ht]

/-- **Inductive step with exponential memory kernel (Section 6)**: for `1 ≤ n` and
`0 < ε (n + 1)`, taking `\eqref{ordernmem} + ε_{n+1} ∂_t \eqref{ordernmem}` with
`g_{n+1} = expMemoryKernel (ε (n + 1))` derives `HeatLawOrderOn` at order `n + 1`. -/
theorem heatLawOrderMemOn_expMemoryKernel_succ {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I J : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hJ : IsOpen J)
    {ε ω κ : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) (hε : 0 < ε (n + 1))
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hun : ContDiffOn ℝ (2 * n + 2 : ℕ) (Function.uncurry (uSeq n)) (Ω ×ˢ I))
    (hun1 : ContDiffOn ℝ 2 (Function.uncurry (uSeq (n + 1))) (Ω ×ˢ I))
    (hq : ContDiffOn ℝ (n + 1 : ℕ) (Function.uncurry q) (Ω ×ˢ I))
    (hint_mem : ∀ x ∈ Ω, ∀ t ∈ I, ∀ᶠ τ in 𝓝 t,
      IntegrableOn
        (fun s ↦ expMemoryKernel (ε (n + 1)) s • gradient (fun y ↦ uSeq n y (τ - s)) x)
        (Set.Ioi 0))
    (hchain : IsThermalChainOn Ω J uSeq)
    (hlaw : HeatLawOrderMemOn Ω I ε ω κ (fun k ↦ expMemoryKernel (ε k)) uSeq q n) :
    HeatLawOrderOn Ω (I ∩ J) ε ω κ uSeq q (n + 1) := by
  refine heatLawOrderOn_iff.mpr fun x hx t ht ↦ ?_
  rcases ht with ⟨htI, htJ⟩
  set ε₁ : ℝ := ε (n + 1)
  have hε₁_ne : ε₁ ≠ 0 := hε.ne'
  have hq0_diff : DifferentiableAt ℝ (q x) t :=
    ((contDiffOn_time_slice hq hx).contDiffAt (hI.mem_nhds htI) |>.of_le
      (by exact_mod_cast Nat.succ_pos n)).differentiableAt one_ne_zero
  have hqi_deriv : ∀ i ∈ Finset.Icc 1 n,
      HasDerivAt (iteratedDeriv i (q x)) (iteratedDeriv (i + 1) (q x) t) t := by
    intro i hi
    have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
    have hcd : ContDiffOn ℝ 1 (iteratedDeriv i (q x)) I :=
      contDiffOn_time_iteratedDeriv hΩ hI (m := ((n + 1 : ℕ) : WithTop ℕ∞))
        (n := (1 : WithTop ℕ∞)) (k := i) (by norm_cast; omega) hq hx
    have hdiff := (hcd.contDiffAt (hI.mem_nhds htI)).differentiableAt one_ne_zero
    rw [iteratedDeriv_succ]
    exact hdiff.hasDerivAt
  have hLHS_deriv :
      HasDerivAt
        (fun τ ↦ q x τ + ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i • iteratedDeriv i (q x) τ)
        (iteratedDeriv 1 (q x) t +
          ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i • iteratedDeriv (i + 1) (q x) t) t := by
    have hsum : HasDerivAt
        (fun τ ↦ ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i • iteratedDeriv i (q x) τ)
        (∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i • iteratedDeriv (i + 1) (q x) t) t := by
      have hsum' := HasDerivAt.sum fun i hi ↦ (hqi_deriv i hi).const_smul (alphaCoeff ε n i)
      refine hsum'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)
      simp only [Finset.sum_apply, Pi.smul_apply]
    rw [iteratedDeriv_one]
    exact hq0_diff.hasDerivAt.add hsum
  have hgrad_un0 :
      HasDerivAt (fun τ ↦ gradient (fun y ↦ uSeq n y τ) x)
        (gradient (fun y ↦ iteratedDeriv 1 (uSeq n y) t) x) t := by
    simpa only [iteratedDeriv_zero, zero_add] using
      hasDerivAt_gradient_iteratedDeriv hΩ hI (k := 0) (hun.of_le (by norm_cast; omega)) hx htI
  have hmem_deriv :
      HasDerivAt
        (fun τ ↦ ∫ s in Set.Ioi 0, expMemoryKernel ε₁ s • gradient (fun y ↦ uSeq n y (τ - s)) x)
        (ε₁⁻¹ • gradient (fun y ↦ uSeq n y t) x -
          ε₁⁻¹ • ∫ s in Set.Ioi 0,
            expMemoryKernel ε₁ s • gradient (fun y ↦ uSeq n y (t - s)) x) t :=
    hasDerivAt_integral_Ioi_expMemoryKernel hε hgrad_un0.continuousAt (hint_mem x hx t htI)
  have hgrad_uni : ∀ i ∈ Finset.Icc 1 (2 * n),
      HasDerivAt (fun τ ↦ gradient (fun y ↦ iteratedDeriv i (uSeq n y) τ) x)
        (gradient (fun y ↦ iteratedDeriv (i + 1) (uSeq n y) t) x) t := by
    intro i hi
    have hi2n : i ≤ 2 * n := (Finset.mem_Icc.mp hi).2
    exact hasDerivAt_gradient_iteratedDeriv hΩ hI (hun.of_le (by norm_cast; omega)) hx htI
  have hgrad_un1 :
      HasDerivAt (fun τ ↦ gradient (fun y ↦ uSeq (n + 1) y τ) x)
        (gradient (fun y ↦ deriv (uSeq (n + 1) y) t) x) t := by
    simpa only [iteratedDeriv_zero, zero_add, iteratedDeriv_one] using
      hasDerivAt_gradient_iteratedDeriv hΩ hI (k := 0) hun1 hx htI
  have hRHS_deriv :
      HasDerivAt
        (fun τ ↦ -(ω (n + 1) * κ n) • gradient (fun y ↦ uSeq n y τ) x -
          ((1 - ω (n + 1)) * κ n) •
            (∫ s in Set.Ioi 0, expMemoryKernel ε₁ s • gradient (fun y ↦ uSeq n y (τ - s)) x) -
          ∑ i ∈ Finset.Icc 1 (2 * n),
            betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv i (uSeq n y) τ) x -
          κ (n + 1) • gradient (fun y ↦ uSeq (n + 1) y τ) x)
        (-(ω (n + 1) * κ n) • gradient (fun y ↦ iteratedDeriv 1 (uSeq n y) t) x -
          ((1 - ω (n + 1)) * κ n) •
            (ε₁⁻¹ • gradient (fun y ↦ uSeq n y t) x -
              ε₁⁻¹ • (∫ s in Set.Ioi 0,
                expMemoryKernel ε₁ s • gradient (fun y ↦ uSeq n y (t - s)) x)) -
          ∑ i ∈ Finset.Icc 1 (2 * n),
            betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv (i + 1) (uSeq n y) t) x -
          κ (n + 1) • gradient (fun y ↦ deriv (uSeq (n + 1) y) t) x) t := by
    have h1 := hgrad_un0.const_smul (-(ω (n + 1) * κ n))
    have h2 := hmem_deriv.const_smul ((1 - ω (n + 1)) * κ n)
    have h3 : HasDerivAt
        (fun τ ↦ ∑ i ∈ Finset.Icc 1 (2 * n),
          betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv i (uSeq n y) τ) x)
        (∑ i ∈ Finset.Icc 1 (2 * n),
          betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv (i + 1) (uSeq n y) t) x) t := by
      have h3' := HasDerivAt.sum fun i hi ↦ (hgrad_uni i hi).const_smul (betaCoeff ε ω κ n i)
      refine h3'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)
      simp only [Finset.sum_apply, Pi.smul_apply]
    have h4 := hgrad_un1.const_smul (κ (n + 1))
    refine (((h1.sub h2).sub h3).sub h4).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ ?_)
    simp only [Pi.sub_apply, Pi.smul_apply]
  have hev_eq :
      (fun τ ↦ q x τ + ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i • iteratedDeriv i (q x) τ) =ᶠ[𝓝 t]
        fun τ ↦ -(ω (n + 1) * κ n) • gradient (fun y ↦ uSeq n y τ) x -
          ((1 - ω (n + 1)) * κ n) •
            (∫ s in Set.Ioi 0, expMemoryKernel ε₁ s • gradient (fun y ↦ uSeq n y (τ - s)) x) -
          ∑ i ∈ Finset.Icc 1 (2 * n),
            betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv i (uSeq n y) τ) x -
          κ (n + 1) • gradient (fun y ↦ uSeq (n + 1) y τ) x := by
    filter_upwards [hI.mem_nhds htI] with τ hτ
    simpa only [ε₁] using (heatLawOrderMemOn_iff.mp hlaw) x hx τ hτ
  have hderiv_eq :
      iteratedDeriv 1 (q x) t +
          ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i • iteratedDeriv (i + 1) (q x) t =
        -(ω (n + 1) * κ n) • gradient (fun y ↦ iteratedDeriv 1 (uSeq n y) t) x -
          ((1 - ω (n + 1)) * κ n) •
            (ε₁⁻¹ • gradient (fun y ↦ uSeq n y t) x -
              ε₁⁻¹ • (∫ s in Set.Ioi 0,
                expMemoryKernel ε₁ s • gradient (fun y ↦ uSeq n y (t - s)) x)) -
          ∑ i ∈ Finset.Icc 1 (2 * n),
            betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv (i + 1) (uSeq n y) t) x -
          κ (n + 1) • gradient (fun y ↦ deriv (uSeq (n + 1) y) t) x :=
    (hLHS_deriv.congr_of_eventuallyEq hev_eq.symm).unique hRHS_deriv
  have h0_eq :
      q x t + ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i • iteratedDeriv i (q x) t =
        -(ω (n + 1) * κ n) • gradient (fun y ↦ uSeq n y t) x -
          ((1 - ω (n + 1)) * κ n) •
            (∫ s in Set.Ioi 0, expMemoryKernel ε₁ s • gradient (fun y ↦ uSeq n y (t - s)) x) -
          ∑ i ∈ Finset.Icc 1 (2 * n),
            betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv i (uSeq n y) t) x -
          κ (n + 1) • gradient (fun y ↦ uSeq (n + 1) y t) x := by
    simpa only [ε₁] using (heatLawOrderMemOn_iff.mp hlaw) x hx t htI
  have hcomb :
      (q x t + ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i • iteratedDeriv i (q x) t) +
        ε₁ • (iteratedDeriv 1 (q x) t +
          ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i • iteratedDeriv (i + 1) (q x) t) =
      (-(ω (n + 1) * κ n) • gradient (fun y ↦ uSeq n y t) x -
        ((1 - ω (n + 1)) * κ n) •
          (∫ s in Set.Ioi 0, expMemoryKernel ε₁ s • gradient (fun y ↦ uSeq n y (t - s)) x) -
        ∑ i ∈ Finset.Icc 1 (2 * n),
          betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv i (uSeq n y) t) x -
        κ (n + 1) • gradient (fun y ↦ uSeq (n + 1) y t) x) +
      ε₁ • (-(ω (n + 1) * κ n) • gradient (fun y ↦ iteratedDeriv 1 (uSeq n y) t) x -
        ((1 - ω (n + 1)) * κ n) •
          (ε₁⁻¹ • gradient (fun y ↦ uSeq n y t) x -
            ε₁⁻¹ • (∫ s in Set.Ioi 0,
              expMemoryKernel ε₁ s • gradient (fun y ↦ uSeq n y (t - s)) x)) -
        ∑ i ∈ Finset.Icc 1 (2 * n),
          betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv (i + 1) (uSeq n y) t) x -
        κ (n + 1) • gradient (fun y ↦ deriv (uSeq (n + 1) y) t) x) := by
    rw [h0_eq, hderiv_eq]
  have hLHS_id :
      (q x t + ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i • iteratedDeriv i (q x) t) +
          ε₁ • (iteratedDeriv 1 (q x) t +
            ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i • iteratedDeriv (i + 1) (q x) t) =
        q x t + ∑ i ∈ Finset.Icc 1 (n + 1), alphaCoeff ε (n + 1) i • iteratedDeriv i (q x) t := by
    have hsplit_bot : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 (n + 1) := by simp
    have hsplit_top : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_top : n + 1 ∉ Finset.Icc 2 n := by simp
    have hsplit_n : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1_n : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
    have hshift_sum :
        ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i • iteratedDeriv (i + 1) (q x) t =
          ∑ j ∈ Finset.Icc 2 (n + 1), alphaCoeff ε n (j - 1) • iteratedDeriv j (q x) t := by
      have himg : Finset.Icc 2 (n + 1) = (Finset.Icc 1 n).image (· + 1) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨hj2, hjn⟩
          exact ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨i, ⟨hi1, hin⟩, rfl⟩
          omega
      rw [himg, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    rw [hsplit_bot, Finset.sum_insert hnot1, hsplit_top, Finset.sum_insert hnot_top,
      alphaCoeff_succ_one ε hn, alphaCoeff_succ_top ε hn, hshift_sum, hsplit_top,
      Finset.sum_insert hnot_top, hsplit_n, Finset.sum_insert hnot1_n]
    have hinner :
        ∑ i ∈ Finset.Icc 2 n, alphaCoeff ε (n + 1) i • iteratedDeriv i (q x) t =
          (∑ i ∈ Finset.Icc 2 n, alphaCoeff ε n i • iteratedDeriv i (q x) t) +
            ε₁ • ∑ i ∈ Finset.Icc 2 n, alphaCoeff ε n (i - 1) • iteratedDeriv i (q x) t := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rcases Finset.mem_Icc.mp hi with ⟨hi2, hin⟩
      rw [alphaCoeff_succ_inner ε hi2 hin, add_smul, mul_smul, add_comm]
    rw [hinner]
    simp only [add_smul, mul_smul, smul_add]
    dsimp only [ε₁]
    simp only [Nat.add_sub_cancel, add_assoc, add_left_comm]
  have hRHS_id :
      (-(ω (n + 1) * κ n) • gradient (fun y ↦ uSeq n y t) x -
        ((1 - ω (n + 1)) * κ n) •
          (∫ s in Set.Ioi 0, expMemoryKernel ε₁ s • gradient (fun y ↦ uSeq n y (t - s)) x) -
        ∑ i ∈ Finset.Icc 1 (2 * n),
          betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv i (uSeq n y) t) x -
        κ (n + 1) • gradient (fun y ↦ uSeq (n + 1) y t) x) +
      ε₁ • (-(ω (n + 1) * κ n) • gradient (fun y ↦ iteratedDeriv 1 (uSeq n y) t) x -
        ((1 - ω (n + 1)) * κ n) •
          (ε₁⁻¹ • gradient (fun y ↦ uSeq n y t) x -
            ε₁⁻¹ • (∫ s in Set.Ioi 0,
              expMemoryKernel ε₁ s • gradient (fun y ↦ uSeq n y (t - s)) x)) -
        ∑ i ∈ Finset.Icc 1 (2 * n),
          betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv (i + 1) (uSeq n y) t) x -
        κ (n + 1) • gradient (fun y ↦ deriv (uSeq (n + 1) y) t) x) =
      -κ (n + 1) • gradient (fun y ↦ uSeq (n + 1) y t) x -
        ∑ i ∈ Finset.Icc 1 (2 * (n + 1)),
          betaCoeff ε ω κ (n + 1) i • gradient (fun y ↦ iteratedDeriv i (uSeq (n + 1) y) t) x := by
    have hgrad_chain : ∀ k : ℕ,
        gradient (fun y ↦ iteratedDeriv k (uSeq n y) t) x =
          gradient (fun y ↦ iteratedDeriv (k + 1) (uSeq (n + 1) y) t) x := by
      intro k
      have hslice : (fun y ↦ iteratedDeriv k (uSeq n y) t) =ᶠ[𝓝 x]
          (fun y ↦ iteratedDeriv (k + 1) (uSeq (n + 1) y) t) := by
        filter_upwards [hΩ.mem_nhds hx] with y hy
        exact (iteratedDeriv_thermalChain_step hJ hchain k n hy htJ).symm
      rw [gradient, gradient, hslice.fderiv_eq]
    have hmem_cancel :
        -(((1 - ω (n + 1)) * κ n) •
            (∫ s in Set.Ioi 0, expMemoryKernel ε₁ s • gradient (fun y ↦ uSeq n y (t - s)) x)) -
          ε₁ • (((1 - ω (n + 1)) * κ n) •
            (ε₁⁻¹ • gradient (fun y ↦ uSeq n y t) x -
              ε₁⁻¹ • (∫ s in Set.Ioi 0,
                expMemoryKernel ε₁ s • gradient (fun y ↦ uSeq n y (t - s)) x))) =
        -((1 - ω (n + 1)) * κ n) • gradient (fun y ↦ uSeq n y t) x := by
      have hscal : ε₁ * ((1 - ω (n + 1)) * κ n) * ε₁⁻¹ = (1 - ω (n + 1)) * κ n := by
        field_simp
      have hvec : ∀ u v : EuclideanSpace ℝ (Fin N), -u - (v - u) = -v := fun _ _ ↦ by abel
      rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, hscal, hvec, neg_smul]
    have hg0 : gradient (fun y ↦ uSeq n y t) x =
        gradient (fun y ↦ iteratedDeriv 1 (uSeq (n + 1) y) t) x := by
      simpa using hgrad_chain 0
    have hg1 : gradient (fun y ↦ iteratedDeriv 1 (uSeq n y) t) x =
        gradient (fun y ↦ iteratedDeriv 2 (uSeq (n + 1) y) t) x :=
      hgrad_chain 1
    have hderiv_1 : gradient (fun y ↦ deriv (uSeq (n + 1) y) t) x =
        gradient (fun y ↦ iteratedDeriv 1 (uSeq (n + 1) y) t) x := by
      simp [iteratedDeriv_one]
    have hIcc_rhs : Finset.Icc 1 (2 * (n + 1)) =
        insert 1 (insert 2 (insert (2 * (n + 1)) (Finset.Icc 3 (2 * n + 1)))) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_r1 : (1 : ℕ) ∉ insert 2 (insert (2 * (n + 1)) (Finset.Icc 3 (2 * n + 1))) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot_r2 : (2 : ℕ) ∉ insert (2 * (n + 1)) (Finset.Icc 3 (2 * n + 1)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot_rtop : 2 * (n + 1) ∉ Finset.Icc 3 (2 * n + 1) := by
      simp only [Finset.mem_Icc]
      omega
    have hIcc_s1 : Finset.Icc 1 (2 * n) = insert 1 (Finset.Icc 2 (2 * n)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_s1 : (1 : ℕ) ∉ Finset.Icc 2 (2 * n) := by simp
    have hIcc_s2 : Finset.Icc 1 (2 * n) = insert (2 * n) (Finset.Icc 1 (2 * n - 1)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_s2 : 2 * n ∉ Finset.Icc 1 (2 * n - 1) := by
      simp only [Finset.mem_Icc]
      omega
    have hshift_b1 :
        ∑ i ∈ Finset.Icc 2 (2 * n),
            betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv i (uSeq n y) t) x =
          ∑ j ∈ Finset.Icc 3 (2 * n + 1),
            betaCoeff ε ω κ n (j - 1) •
              gradient (fun y ↦ iteratedDeriv j (uSeq (n + 1) y) t) x := by
      have himg : Finset.Icc 3 (2 * n + 1) = (Finset.Icc 2 (2 * n)).image (· + 1) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨hj3, hjn⟩
          exact ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨i, ⟨hi2, hin⟩, rfl⟩
          omega
      rw [himg, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [hgrad_chain i]
    have hshift_b2 :
        ∑ i ∈ Finset.Icc 1 (2 * n - 1),
            betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv (i + 1) (uSeq n y) t) x =
          ∑ j ∈ Finset.Icc 3 (2 * n + 1),
            betaCoeff ε ω κ n (j - 2) •
              gradient (fun y ↦ iteratedDeriv j (uSeq (n + 1) y) t) x := by
      have himg : Finset.Icc 3 (2 * n + 1) = (Finset.Icc 1 (2 * n - 1)).image (· + 2) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨hj3, hjn⟩
          exact ⟨j - 2, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨i, ⟨hi1, hin⟩, rfl⟩
          omega
      rw [himg, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hidx : i + 2 - 2 = i := by omega
      rw [hidx, hgrad_chain (i + 1)]
    have hinner_b :
        ∑ j ∈ Finset.Icc 3 (2 * n + 1),
            betaCoeff ε ω κ (n + 1) j • gradient (fun y ↦ iteratedDeriv j (uSeq (n + 1) y) t) x =
          (∑ j ∈ Finset.Icc 3 (2 * n + 1),
            betaCoeff ε ω κ n (j - 1) •
              gradient (fun y ↦ iteratedDeriv j (uSeq (n + 1) y) t) x) +
          ε₁ • ∑ j ∈ Finset.Icc 3 (2 * n + 1),
            betaCoeff ε ω κ n (j - 2) •
              gradient (fun y ↦ iteratedDeriv j (uSeq (n + 1) y) t) x := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases Finset.mem_Icc.mp hj with ⟨hj3, hjn⟩
      rw [betaCoeff_succ_inner ε ω κ hj3 hjn, add_smul, mul_smul, add_comm]
    rw [hIcc_rhs, Finset.sum_insert hnot_r1, Finset.sum_insert hnot_r2,
      Finset.sum_insert hnot_rtop, betaCoeff_succ_one, betaCoeff_succ_two,
      betaCoeff_succ_top ε ω κ hn, hinner_b, ← hshift_b1, ← hshift_b2]
    calc
      (-(ω (n + 1) * κ n) • gradient (fun y ↦ uSeq n y t) x -
          ((1 - ω (n + 1)) * κ n) •
            (∫ s in Set.Ioi 0, expMemoryKernel ε₁ s • gradient (fun y ↦ uSeq n y (t - s)) x) -
          ∑ i ∈ Finset.Icc 1 (2 * n),
            betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv i (uSeq n y) t) x -
          κ (n + 1) • gradient (fun y ↦ uSeq (n + 1) y t) x) +
        ε₁ • (-(ω (n + 1) * κ n) • gradient (fun y ↦ iteratedDeriv 1 (uSeq n y) t) x -
          ((1 - ω (n + 1)) * κ n) •
            (ε₁⁻¹ • gradient (fun y ↦ uSeq n y t) x -
              ε₁⁻¹ • (∫ s in Set.Ioi 0,
                expMemoryKernel ε₁ s • gradient (fun y ↦ uSeq n y (t - s)) x)) -
          ∑ i ∈ Finset.Icc 1 (2 * n),
            betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv (i + 1) (uSeq n y) t) x -
          κ (n + 1) • gradient (fun y ↦ deriv (uSeq (n + 1) y) t) x)
        = (-(ω (n + 1) * κ n) • gradient (fun y ↦ uSeq n y t) x +
            (-(((1 - ω (n + 1)) * κ n) •
              (∫ s in Set.Ioi 0, expMemoryKernel ε₁ s • gradient (fun y ↦ uSeq n y (t - s)) x)) -
            ε₁ • (((1 - ω (n + 1)) * κ n) •
              (ε₁⁻¹ • gradient (fun y ↦ uSeq n y t) x -
                ε₁⁻¹ • (∫ s in Set.Ioi 0,
                  expMemoryKernel ε₁ s • gradient (fun y ↦ uSeq n y (t - s)) x))))) -
          (∑ i ∈ Finset.Icc 1 (2 * n),
            betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv i (uSeq n y) t) x) -
          κ (n + 1) • gradient (fun y ↦ uSeq (n + 1) y t) x +
          ε₁ • (-(ω (n + 1) * κ n) • gradient (fun y ↦ iteratedDeriv 1 (uSeq n y) t) x) -
          ε₁ • (∑ i ∈ Finset.Icc 1 (2 * n),
            betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv (i + 1) (uSeq n y) t) x) -
          ε₁ • (κ (n + 1) • gradient (fun y ↦ deriv (uSeq (n + 1) y) t) x) := by
          have h_rearr : ∀ (A B C D E0 F0 G0 H0 : EuclideanSpace ℝ (Fin N)),
              (A - B - C - D) + ε₁ • (E0 - F0 - G0 - H0) =
                (A + (-B - ε₁ • F0)) - C - D + ε₁ • E0 - ε₁ • G0 - ε₁ • H0 := by
            intro A B C D E0 F0 G0 H0
            simp only [smul_sub]
            abel
          exact h_rearr _ _ _ _ _ _ _ _
      _ = (-(ω (n + 1) * κ n) • gradient (fun y ↦ uSeq n y t) x -
            ((1 - ω (n + 1)) * κ n) • gradient (fun y ↦ uSeq n y t) x) -
          (betaCoeff ε ω κ n 1 • gradient (fun y ↦ iteratedDeriv 1 (uSeq n y) t) x +
            ∑ i ∈ Finset.Icc 2 (2 * n),
              betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv i (uSeq n y) t) x) -
          κ (n + 1) • gradient (fun y ↦ uSeq (n + 1) y t) x +
          ε₁ • (-(ω (n + 1) * κ n) • gradient (fun y ↦ iteratedDeriv 1 (uSeq n y) t) x) -
          ε₁ • (betaCoeff ε ω κ n (2 * n) •
              gradient (fun y ↦ iteratedDeriv (2 * n + 1) (uSeq n y) t) x +
            ∑ i ∈ Finset.Icc 1 (2 * n - 1),
              betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv (i + 1) (uSeq n y) t) x) -
          ε₁ • (κ (n + 1) • gradient (fun y ↦ deriv (uSeq (n + 1) y) t) x) := by
          have hsum_s1 :
              (∑ i ∈ Finset.Icc 1 (2 * n),
                betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv i (uSeq n y) t) x) =
                betaCoeff ε ω κ n 1 • gradient (fun y ↦ iteratedDeriv 1 (uSeq n y) t) x +
                  ∑ i ∈ Finset.Icc 2 (2 * n),
                    betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv i (uSeq n y) t) x := by
            rw [hIcc_s1, Finset.sum_insert hnot_s1]
          have hsum_s2 :
              (∑ i ∈ Finset.Icc 1 (2 * n),
                betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv (i + 1) (uSeq n y) t) x) =
                betaCoeff ε ω κ n (2 * n) •
                    gradient (fun y ↦ iteratedDeriv (2 * n + 1) (uSeq n y) t) x +
                  ∑ i ∈ Finset.Icc 1 (2 * n - 1),
                    betaCoeff ε ω κ n i •
                      gradient (fun y ↦ iteratedDeriv (i + 1) (uSeq n y) t) x := by
            rw [hIcc_s2, Finset.sum_insert hnot_s2]
          rw [hmem_cancel, hsum_s1, hsum_s2, neg_smul ((1 - ω (n + 1)) * κ n), ← sub_eq_add_neg]
      _ = -κ (n + 1) • gradient (fun y ↦ uSeq (n + 1) y t) x -
          ((ε₁ * κ (n + 1) + κ n) • gradient (fun y ↦ iteratedDeriv 1 (uSeq (n + 1) y) t) x +
            ((ε₁ * ω (n + 1) * κ n + betaCoeff ε ω κ n 1) •
              gradient (fun y ↦ iteratedDeriv 2 (uSeq (n + 1) y) t) x +
              ((ε₁ * betaCoeff ε ω κ n (2 * n)) •
                gradient (fun y ↦ iteratedDeriv (2 * (n + 1)) (uSeq (n + 1) y) t) x +
                ((∑ i ∈ Finset.Icc 2 (2 * n),
                  betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv i (uSeq n y) t) x) +
                  ε₁ • ∑ i ∈ Finset.Icc 1 (2 * n - 1),
                    betaCoeff ε ω κ n i •
                      gradient (fun y ↦ iteratedDeriv (i + 1) (uSeq n y) t) x)))) := by
          rw [hg0, hg1, hderiv_1, hgrad_chain (2 * n + 1)]
          have htop_idx : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
          rw [htop_idx]
          simp only [add_smul, sub_smul, sub_mul, one_mul, mul_smul, smul_add, smul_neg, neg_smul]
          abel
  rw [hLHS_id, hRHS_id] at hcomb
  exact hcomb

/-- **Dirac-limit step (Section 6)**: for `1 ≤ n` and `ε (n + 1) = 0`, when the memory integral
collapses to the Dirac limit `-(1 - ω (n + 1)) * κ n • gradient (fun y ↦ uSeq n y t) x`,
the order-`n` memory law immediately yields `HeatLawOrderOn` at order `n + 1`. -/
theorem heatLawOrderMemOn_dirac_succ {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I J : Set ℝ}
    (hΩ : IsOpen Ω) (hJ : IsOpen J)
    {ε ω κ : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) (hε : ε (n + 1) = 0)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hchain : IsThermalChainOn Ω J uSeq)
    (hlaw : ∀ x ∈ Ω, ∀ t ∈ I,
      q x t + ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i • iteratedDeriv i (q x) t =
        -(ω (n + 1) * κ n) • gradient (fun y ↦ uSeq n y t) x -
          ((1 - ω (n + 1)) * κ n) • gradient (fun y ↦ uSeq n y t) x -
          ∑ i ∈ Finset.Icc 1 (2 * n),
            betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv i (uSeq n y) t) x -
          κ (n + 1) • gradient (fun y ↦ uSeq (n + 1) y t) x) :
    HeatLawOrderOn Ω (I ∩ J) ε ω κ uSeq q (n + 1) := by
  refine heatLawOrderOn_iff.mpr fun x hx t ht ↦ ?_
  rcases ht with ⟨htI, htJ⟩
  have h0 := hlaw x hx t htI
  have hLHS :
      ∑ i ∈ Finset.Icc 1 (n + 1), alphaCoeff ε (n + 1) i • iteratedDeriv i (q x) t =
        ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i • iteratedDeriv i (q x) t := by
    have hsplit_top : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot_top : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hsplit_top, Finset.sum_insert hnot_top, alphaCoeff_succ_top ε hn, hε, zero_mul,
      zero_smul, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
    rcases eq_or_lt_of_le hi1 with rfl | hi2
    · rw [alphaCoeff_succ_one ε hn, hε, zero_add]
    · rw [alphaCoeff_succ_inner ε hi2 hin, hε, zero_mul, zero_add]
  have hgrad_chain : ∀ k : ℕ,
      gradient (fun y ↦ iteratedDeriv k (uSeq n y) t) x =
        gradient (fun y ↦ iteratedDeriv (k + 1) (uSeq (n + 1) y) t) x := by
    intro k
    have hslice : (fun y ↦ iteratedDeriv k (uSeq n y) t) =ᶠ[𝓝 x]
        (fun y ↦ iteratedDeriv (k + 1) (uSeq (n + 1) y) t) := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact (iteratedDeriv_thermalChain_step hJ hchain k n hy htJ).symm
    rw [gradient, gradient, hslice.fderiv_eq]
  have hRHS :
      ∑ i ∈ Finset.Icc 1 (2 * (n + 1)),
          betaCoeff ε ω κ (n + 1) i • gradient (fun y ↦ iteratedDeriv i (uSeq (n + 1) y) t) x =
        κ n • gradient (fun y ↦ uSeq n y t) x +
          ∑ i ∈ Finset.Icc 1 (2 * n),
            betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv i (uSeq n y) t) x := by
    have hsplit_bot : Finset.Icc 1 (2 * (n + 1)) =
        insert 1 (insert (2 * (n + 1)) (Finset.Icc 2 (2 * n + 1))) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : (1 : ℕ) ∉ insert (2 * (n + 1)) (Finset.Icc 2 (2 * n + 1)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot_top : 2 * (n + 1) ∉ Finset.Icc 2 (2 * n + 1) := by
      simp only [Finset.mem_Icc]
      omega
    have himg : Finset.Icc 2 (2 * n + 1) = (Finset.Icc 1 (2 * n)).image (· + 1) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨hj2, hjn⟩
        exact ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨i, ⟨hi1, hin⟩, rfl⟩
        omega
    rw [hsplit_bot, Finset.sum_insert hnot1, Finset.sum_insert hnot_top,
      betaCoeff_succ_one, betaCoeff_succ_top ε ω κ hn, hε, zero_mul, zero_mul, zero_add,
      zero_smul, zero_add, himg, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
    have hg0 : gradient (fun y ↦ iteratedDeriv 1 (uSeq (n + 1) y) t) x =
        gradient (fun y ↦ uSeq n y t) x := by
      simpa using (hgrad_chain 0).symm
    rw [hg0]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2n⟩
    rw [hgrad_chain i]
    congr 1
    rcases eq_or_lt_of_le hi1 with rfl | hi2
    · rw [betaCoeff_succ_two, hε]
      ring
    · rw [betaCoeff_succ_inner ε ω κ (by omega) (by omega), hε]
      simp
  rw [hLHS, hRHS, h0]
  simp only [sub_mul, sub_smul]
  module

/-- **Full inductive hierarchy theorem (Section 6)**: for every `n ≥ 1`, if the base law of order
`1` holds and each step `1 ≤ k < n` admits an exponential-memory relaxation with `ε_{k+1} > 0`,
then `HeatLawOrderOn` holds at order `n`. -/
theorem heatLawOrderOn_of_memChain {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I J : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hJ : IsOpen J)
    {ε ω κ : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hε : ∀ k ∈ Finset.Icc 2 n, 0 < ε k)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : ∀ k ∈ Finset.Icc 1 n,
      ContDiffOn ℝ (2 * k + 2 : ℕ) (Function.uncurry (uSeq k)) (Ω ×ˢ I))
    (hq : ContDiffOn ℝ (n + 1 : ℕ) (Function.uncurry q) (Ω ×ˢ I))
    (hchain : IsThermalChainOn Ω J uSeq)
    (hbase : HeatLawOrderOneIndexedOn Ω (I ∩ J) ε ω κ uSeq q)
    (hstep : ∀ k, 1 ≤ k → k < n →
      HeatLawOrderOn Ω (I ∩ J) ε ω κ uSeq q k →
      HeatLawOrderMemOn Ω (I ∩ J) ε ω κ (fun m ↦ expMemoryKernel (ε m)) uSeq q k)
    (hint_step : ∀ k, 1 ≤ k → k < n → ∀ x ∈ Ω, ∀ t ∈ I ∩ J, ∀ᶠ τ in 𝓝 t,
      IntegrableOn
        (fun s ↦ expMemoryKernel (ε (k + 1)) s • gradient (fun y ↦ uSeq k y (τ - s)) x)
        (Set.Ioi 0)) :
    HeatLawOrderOn Ω (I ∩ J) ε ω κ uSeq q n := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact heatLawOrderOn_one_iff_indexed.mpr hbase
  | succ k hk ih =>
    have hε' : ∀ j ∈ Finset.Icc 2 k, 0 < ε j :=
      fun j hj ↦ hε j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ k)⟩)
    have hu' : ∀ j ∈ Finset.Icc 1 k,
        ContDiffOn ℝ (2 * j + 2 : ℕ) (Function.uncurry (uSeq j)) (Ω ×ˢ I) :=
      fun j hj ↦ hu j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ k)⟩)
    have hq' : ContDiffOn ℝ (k + 1 : ℕ) (Function.uncurry q) (Ω ×ˢ I) :=
      hq.of_le (by norm_cast; omega)
    have hprev := ih hε' hu' hq'
      (fun j hj1 hjk ↦ hstep j hj1 (Nat.lt_succ_of_lt hjk))
      (fun j hj1 hjk ↦ hint_step j hj1 (Nat.lt_succ_of_lt hjk))
    have hmem := hstep k hk (Nat.lt_succ_self k) hprev
    have huk : ContDiffOn ℝ (2 * k + 2 : ℕ) (Function.uncurry (uSeq k)) (Ω ×ˢ (I ∩ J)) :=
      (hu k (Finset.mem_Icc.mpr ⟨hk, Nat.le_succ k⟩)).mono
        (Set.prod_mono_right Set.inter_subset_left)
    have huk1 : ContDiffOn ℝ 2 (Function.uncurry (uSeq (k + 1))) (Ω ×ˢ (I ∩ J)) :=
      ((hu (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).of_le (by norm_cast; omega)).mono
        (Set.prod_mono_right Set.inter_subset_left)
    have hqk : ContDiffOn ℝ (k + 1 : ℕ) (Function.uncurry q) (Ω ×ˢ (I ∩ J)) :=
      hq'.mono (Set.prod_mono_right Set.inter_subset_left)
    have hεk1 : 0 < ε (k + 1) := hε (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hsucc := heatLawOrderMemOn_expMemoryKernel_succ hΩ (hI.inter hJ) hJ hk hεk1
      huk huk1 hqk (hint_step k hk (Nat.lt_succ_self k)) hchain hmem
    simpa only [Set.inter_assoc, Set.inter_self] using hsucc

end Section6Induction

/-! ### Concrete Non-Degenerate Joint Witnesses on `witnessThermalChain` -/

section Witness

/-- Iterated time derivative of the Fourier-mode thermal chain `witnessThermalChain`. -/
theorem iteratedDeriv_witnessThermalChain {N : ℕ} (hN : 0 < N) (k i : ℕ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    iteratedDeriv i (witnessThermalChain hN k x) t =
      (-1 : ℝ) ^ i * witnessThermalChain hN k x t := by
  induction i generalizing t with
  | zero => simp
  | succ i ih =>
    have hderiv_eq :
        deriv (iteratedDeriv i (witnessThermalChain hN k x)) t =
          deriv (fun s ↦ (-1 : ℝ) ^ i * witnessThermalChain hN k x s) t :=
      congrArg (fun f ↦ deriv f t) (funext ih)
    rw [iteratedDeriv_succ, hderiv_eq]
    have hd : HasDerivAt (fun s ↦ (-1 : ℝ) ^ i * witnessThermalChain hN k x s)
        ((-1 : ℝ) ^ i * (-witnessThermalChain hN k x t)) t := by
      have h0 : HasDerivAt (witnessThermalChain hN k x) (-witnessThermalChain hN k x t) t := by
        have hfun : witnessThermalChain hN k x =
            fun s ↦ ((-1 : ℝ) ^ k * Real.cos (x ⟨0, hN⟩)) * Real.exp (-s) := by
          ext s
          simp [witnessThermalChain_apply]
          ring
        rw [hfun]
        have h1 := ((hasDerivAt_neg t).exp.const_mul ((-1 : ℝ) ^ k * Real.cos (x ⟨0, hN⟩)))
        refine h1.congr_deriv ?_
        simp
      exact h0.const_mul ((-1 : ℝ) ^ i)
    rw [hd.deriv, pow_succ]
    ring

/-- Spatial gradient of `witnessThermalChain hN k` expressed in terms of `witnessHeatFlux hN`. -/
theorem gradient_witnessThermalChain_eq {N : ℕ} (hN : 0 < N) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    gradient (fun y ↦ witnessThermalChain hN k y t) x =
      (-1 : ℝ) ^ (k + 1) • witnessHeatFlux hN x t := by
  have hfun : (fun y ↦ witnessThermalChain hN k y t) =
      fun y ↦ (-1 : ℝ) ^ k * witnessThermalChain hN 0 y t := by
    ext y
    simp [witnessThermalChain_apply]
    ring
  rw [hfun, gradient_const_smul_real, witnessHeatFlux_apply, pow_succ', neg_one_mul, neg_smul,
    smul_neg, neg_neg]

private lemma witnessHeatFlux_formula {N : ℕ} (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    witnessHeatFlux hN x r =
      (Real.exp (-r) * Real.sin (x ⟨0, hN⟩)) • EuclideanSpace.single (⟨0, hN⟩ : Fin N) (1 : ℝ) := by
  let i₀ : Fin N := ⟨0, hN⟩
  let e₀ := EuclideanSpace.single i₀ (1 : ℝ)
  have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ y i₀) (innerSL ℝ e₀) x := by
    have hL : HasFDerivAt (innerSL ℝ e₀) (innerSL ℝ e₀) x := (innerSL ℝ e₀).hasFDerivAt
    refine hL.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    simp [e₀, EuclideanSpace.inner_single_left]
  have hcos : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ Real.exp (-r) * Real.cos (y i₀))
      ((Real.exp (-r) * (-Real.sin (x i₀))) • innerSL ℝ e₀) x := by
    have h0 := ((Real.hasDerivAt_cos (x i₀)).comp_hasFDerivAt x hcoord).const_mul (Real.exp (-r))
    exact h0.congr_fderiv (by rw [smul_smul])
  have hdual : (Real.exp (-r) * (-Real.sin (x i₀))) • innerSL ℝ e₀ =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
        ((Real.exp (-r) * (-Real.sin (x i₀))) • e₀) := by
    ext v
    simp [e₀, EuclideanSpace.inner_single_left]
  rw [hdual] at hcos
  have hg : gradient (fun y ↦ witnessThermalChain hN 0 y r) x =
      (Real.exp (-r) * (-Real.sin (x i₀))) • e₀ := by
    have hfun0 : (fun y ↦ witnessThermalChain hN 0 y r) =
        fun y ↦ Real.exp (-r) * Real.cos (y i₀) := by
      ext y
      simp [witnessThermalChain_apply, i₀]
    rw [hfun0]
    simpa using hcos.hasGradientAt.gradient
  rw [witnessHeatFlux_apply, hg, ← neg_smul, mul_neg, neg_neg]

private lemma witnessHeatFlux_time_shift {N : ℕ} (hN : 0 < N)
    (x : EuclideanSpace ℝ (Fin N)) (t s : ℝ) :
    witnessHeatFlux hN x (t - s) = Real.exp s • witnessHeatFlux hN x t := by
  rw [witnessHeatFlux_formula hN x (t - s), witnessHeatFlux_formula hN x t, smul_smul]
  refine congrArg (fun c : ℝ ↦ c • EuclideanSpace.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) ?_
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Iterated time derivative of the Fourier-mode heat flux `witnessHeatFlux`. -/
theorem iteratedDeriv_witnessHeatFlux {N : ℕ} (hN : 0 < N) (i : ℕ)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    iteratedDeriv i (witnessHeatFlux hN x) t = (-1 : ℝ) ^ i • witnessHeatFlux hN x t := by
  induction i generalizing t with
  | zero => simp
  | succ i ih =>
    have hderiv_eq :
        deriv (iteratedDeriv i (witnessHeatFlux hN x)) t =
          deriv (fun s ↦ (-1 : ℝ) ^ i • witnessHeatFlux hN x s) t :=
      congrArg (fun f ↦ deriv f t) (funext ih)
    rw [iteratedDeriv_succ, hderiv_eq]
    have hd : HasDerivAt (fun s ↦ (-1 : ℝ) ^ i • witnessHeatFlux hN x s)
        ((-1 : ℝ) ^ i • (-witnessHeatFlux hN x t)) t := by
      have h0 : HasDerivAt (witnessHeatFlux hN x) (-witnessHeatFlux hN x t) t := by
        have hfun : witnessHeatFlux hN x =
            fun s ↦ Real.exp (-s) •
              (Real.sin (x ⟨0, hN⟩) • EuclideanSpace.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) := by
          funext s
          rw [witnessHeatFlux_formula hN x s, smul_smul]
        rw [hfun]
        have h1 := (hasDerivAt_neg t).exp.smul_const
          (Real.sin (x ⟨0, hN⟩) • EuclideanSpace.single (⟨0, hN⟩ : Fin N) (1 : ℝ))
        refine h1.congr_deriv ?_
        dsimp only
        rw [← neg_smul, smul_smul, smul_smul]
        refine congrArg (fun c : ℝ ↦ c • EuclideanSpace.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) ?_
        ring
      exact h0.const_smul ((-1 : ℝ) ^ i)
    rw [hd.deriv, pow_succ, smul_neg, ← neg_smul]
    refine congrArg (fun c : ℝ ↦ c • witnessHeatFlux hN x t) ?_
    ring

private lemma integrableOn_expMemoryKernel_witnessGradient {N : ℕ} (hN : 0 < N) (k : ℕ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    IntegrableOn
      (fun s ↦ expMemoryKernel ε s • gradient (fun y ↦ witnessThermalChain hN k y (t - s)) x)
      (Set.Ioi 0) := by
  have hc_neg : -(ε⁻¹ - 1) < 0 := by
    have : 1 < ε⁻¹ := one_lt_inv₀ hε0 |>.mpr hε1
    linarith
  have hint_exp : IntegrableOn (fun s ↦ Real.exp (-(ε⁻¹ - 1) * s)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi hc_neg 0
  have hfun :
      (fun s ↦ expMemoryKernel ε s • gradient (fun y ↦ witnessThermalChain hN k y (t - s)) x) =
        fun s ↦ Real.exp (-(ε⁻¹ - 1) * s) •
          ((ε⁻¹ * (-1 : ℝ) ^ (k + 1)) • witnessHeatFlux hN x t) := by
    funext s
    rw [gradient_witnessThermalChain_eq, expMemoryKernel_apply,
      witnessHeatFlux_time_shift hN x t s, smul_smul, smul_smul, smul_smul]
    refine congrArg (fun c : ℝ ↦ c • witnessHeatFlux hN x t) ?_
    calc
      ε⁻¹ * Real.exp (-s / ε) * (-1 : ℝ) ^ (k + 1) * Real.exp s
          = (Real.exp (-s / ε) * Real.exp s) * (ε⁻¹ * (-1 : ℝ) ^ (k + 1)) := by ring
      _ = Real.exp (-(ε⁻¹ - 1) * s) * (ε⁻¹ * (-1 : ℝ) ^ (k + 1)) := by
          rw [← Real.exp_add]
          congr 2
          field_simp
          ring
  rw [hfun]
  exact hint_exp.smul_const _

private lemma integral_Ioi_expMemoryKernel_witnessGradient {N : ℕ} (hN : 0 < N) (k : ℕ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    (∫ s in Set.Ioi 0,
        expMemoryKernel ε s • gradient (fun y ↦ witnessThermalChain hN k y (t - s)) x) =
      (1 - ε)⁻¹ • gradient (fun y ↦ witnessThermalChain hN k y t) x := by
  have hc_neg : -(ε⁻¹ - 1) < 0 := by
    have : 1 < ε⁻¹ := one_lt_inv₀ hε0 |>.mpr hε1
    linarith
  have hfun :
      (fun s ↦ expMemoryKernel ε s • gradient (fun y ↦ witnessThermalChain hN k y (t - s)) x) =
        fun s ↦ Real.exp (-(ε⁻¹ - 1) * s) •
          ((ε⁻¹ * (-1 : ℝ) ^ (k + 1)) • witnessHeatFlux hN x t) := by
    funext s
    rw [gradient_witnessThermalChain_eq, expMemoryKernel_apply,
      witnessHeatFlux_time_shift hN x t s, smul_smul, smul_smul, smul_smul]
    refine congrArg (fun c : ℝ ↦ c • witnessHeatFlux hN x t) ?_
    calc
      ε⁻¹ * Real.exp (-s / ε) * (-1 : ℝ) ^ (k + 1) * Real.exp s
          = (Real.exp (-s / ε) * Real.exp s) * (ε⁻¹ * (-1 : ℝ) ^ (k + 1)) := by ring
      _ = Real.exp (-(ε⁻¹ - 1) * s) * (ε⁻¹ * (-1 : ℝ) ^ (k + 1)) := by
          rw [← Real.exp_add]
          congr 2
          field_simp
          ring
  rw [hfun, integral_smul_const, integral_exp_mul_Ioi hc_neg 0]
  simp only [mul_zero, Real.exp_zero]
  rw [gradient_witnessThermalChain_eq, smul_smul, smul_smul]
  refine congrArg (fun c : ℝ ↦ c • witnessHeatFlux hN x t) ?_
  have h1e : 1 - ε ≠ 0 := by linarith
  have hε_ne : ε ≠ 0 := hε0.ne'
  field_simp

/-- **Non-degenerate joint witness for orders 1 and 2, memory relaxation, and `\eqref{npiu}`**:
on `witnessThermalChain hN` (`0 < N`), with strictly positive parameters
`ε = ![0, 1/2, 1/3]`, `ω = ![0, 1/2, 1/2]`, and `κ = ![8/9, 1/3, 1/12]`, `HeatLawOrderOneIndexedOn`,
`HeatLawOrderOn ... 1`, `EvolutionOrderEqOn ... 1`, `HeatLawOrderMemOn ... 1` (with exponential
kernel `expMemoryKernel (ε 2)`), `HeatLawOrderOn ... 2` (derived via
`heatLawOrderMemOn_expMemoryKernel_succ`), and `EvolutionOrderEqOn ... 2` hold jointly. -/
theorem witness_joint_orderOne_orderTwo_mem_npiu {N : ℕ} (hN : 0 < N) :
    let ε : ℕ → ℝ := fun j ↦ if h : j < 3 then (![0, 1 / 2, 1 / 3] : Fin 3 → ℝ) ⟨j, h⟩ else 0
    let ω : ℕ → ℝ := fun j ↦ if h : j < 3 then (![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) ⟨j, h⟩ else 0
    let κ : ℕ → ℝ :=
      fun m ↦ if h : m < 3 then (![8 / 9, 1 / 3, 1 / 12] : Fin 3 → ℝ) ⟨m, h⟩ else 0
    (∀ j ∈ Finset.Icc 1 2, 0 < ε j) ∧
    (∀ j ∈ Finset.Icc 1 2, 0 ≤ ω j ∧ ω j < 1) ∧
    (∀ m ≤ 2, 0 < κ m) ∧
    HeatLawOrderOneIndexedOn Set.univ Set.univ ε ω κ
      (witnessThermalChain hN) (witnessHeatFlux hN) ∧
    HeatLawOrderOn Set.univ Set.univ ε ω κ
      (witnessThermalChain hN) (witnessHeatFlux hN) 1 ∧
    EvolutionOrderEqOn Set.univ Set.univ ε ω κ
      (witnessThermalChain hN) 1 ∧
    HeatLawOrderMemOn Set.univ Set.univ ε ω κ (fun k ↦ expMemoryKernel (ε k))
      (witnessThermalChain hN) (witnessHeatFlux hN) 1 ∧
    HeatLawOrderOn Set.univ Set.univ ε ω κ
      (witnessThermalChain hN) (witnessHeatFlux hN) 2 ∧
    EvolutionOrderEqOn Set.univ Set.univ ε ω κ
      (witnessThermalChain hN) 2 ∧
    Laplacian.laplacian (fun y ↦ witnessThermalChain hN 0 y 0) 0 ≠ 0 := by
  intro ε ω κ
  have hε_pos : ∀ j ∈ Finset.Icc 1 2, 0 < ε j := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    interval_cases j <;> simp [ε]
  have hω_unit : ∀ j ∈ Finset.Icc 1 2, 0 ≤ ω j ∧ ω j < 1 := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    interval_cases j <;> simp [ω] <;> norm_num
  have hκ_pos : ∀ m ≤ 2, 0 < κ m := by
    intro m hm
    interval_cases m <;> simp [κ]
  have hord1_idx : HeatLawOrderOneIndexedOn Set.univ Set.univ ε ω κ
      (witnessThermalChain hN) (witnessHeatFlux hN) := by
    refine heatLawOrderOneIndexedOn_iff.mpr fun x _ t _ ↦ ?_
    rw [← iteratedDeriv_one (f := witnessHeatFlux hN x), iteratedDeriv_witnessHeatFlux hN 1 x t,
      gradient_witnessThermalChain_eq hN 1 x t]
    have hg1 : gradient (fun y ↦ deriv (witnessThermalChain hN 1 y) t) x =
        (-1 : ℝ) • witnessHeatFlux hN x t := by
      have hfun : (fun y ↦ deriv (witnessThermalChain hN 1 y) t) =
          fun y ↦ iteratedDeriv 1 (witnessThermalChain hN 1 y) t := by
        ext y
        rw [iteratedDeriv_one]
      rw [hfun]
      have hslice : (fun y ↦ iteratedDeriv 1 (witnessThermalChain hN 1 y) t) =
          fun y ↦ (-1 : ℝ) ^ 1 * witnessThermalChain hN 1 y t :=
        funext fun y ↦ iteratedDeriv_witnessThermalChain hN 1 1 y t
      rw [hslice, gradient_const_smul_real, gradient_witnessThermalChain_eq hN 1 x t, smul_smul]
      norm_num
    have hg2 : gradient (fun y ↦ iteratedDeriv 2 (witnessThermalChain hN 1 y) t) x =
        (1 : ℝ) • witnessHeatFlux hN x t := by
      have hslice : (fun y ↦ iteratedDeriv 2 (witnessThermalChain hN 1 y) t) =
          fun y ↦ (-1 : ℝ) ^ 2 * witnessThermalChain hN 1 y t :=
        funext fun y ↦ iteratedDeriv_witnessThermalChain hN 1 2 y t
      rw [hslice, gradient_const_smul_real, gradient_witnessThermalChain_eq hN 1 x t, smul_smul]
      norm_num
    rw [hg1, hg2, ← one_smul ℝ (witnessHeatFlux hN x t)]
    simp only [smul_smul, ← add_smul, ← sub_smul]
    refine congrArg (fun c : ℝ ↦ c • witnessHeatFlux hN x t) ?_
    dsimp only [ε, ω, κ]
    norm_num
  have hord1 : HeatLawOrderOn Set.univ Set.univ ε ω κ
      (witnessThermalChain hN) (witnessHeatFlux hN) 1 :=
    heatLawOrderOn_one_iff_indexed.mpr hord1_idx
  have hmem1 : HeatLawOrderMemOn Set.univ Set.univ ε ω κ (fun k ↦ expMemoryKernel (ε k))
      (witnessThermalChain hN) (witnessHeatFlux hN) 1 := by
    refine heatLawOrderMemOn_iff.mpr fun x _ t _ ↦ ?_
    have h0 := (heatLawOrderOn_iff.mp hord1) x trivial t trivial
    have hIcc1 : Finset.Icc 1 1 = {1} := by decide
    have hIcc2 : Finset.Icc 1 (2 * 1) = {1, 2} := by decide
    rw [hIcc1, hIcc2, Finset.sum_singleton, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at h0 ⊢
    rw [h0, integral_Ioi_expMemoryKernel_witnessGradient hN 1 (by simp [ε]) (by simp [ε]; norm_num),
      gradient_witnessThermalChain_eq hN 1 x t, gradient_witnessThermalChain_eq hN 2 x t]
    set B :=
      betaCoeff ε ω κ 1 1 • gradient (fun y ↦ iteratedDeriv 1 (witnessThermalChain hN 1 y) t) x +
      betaCoeff ε ω κ 1 2 • gradient (fun y ↦ iteratedDeriv 2 (witnessThermalChain hN 1 y) t) x
    rw [sub_right_comm _ B _]
    congr 1
    simp only [smul_smul, ← sub_smul]
    refine congrArg (fun c : ℝ ↦ c • witnessHeatFlux hN x t) ?_
    dsimp only [ε, ω, κ]
    norm_num
  have hord2 : HeatLawOrderOn Set.univ Set.univ ε ω κ
      (witnessThermalChain hN) (witnessHeatFlux hN) 2 := by
    have hsucc := heatLawOrderMemOn_expMemoryKernel_succ isOpen_univ isOpen_univ isOpen_univ
      (uSeq := witnessThermalChain hN) (n := 1) le_rfl (by simp [ε])
      ((contDiff_witnessThermalChain hN 1).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
      ((contDiff_witnessThermalChain hN 2).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
      ((contDiff_witnessHeatFlux hN).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
      (fun x _ t _ ↦ Filter.Eventually.of_forall fun τ ↦
        integrableOn_expMemoryKernel_witnessGradient hN 1 (by simp [ε]) (by simp [ε]; norm_num) x τ)
      (isThermalChainOn_witnessThermalChain hN) hmem1
    simpa only [Set.inter_self] using hsucc
  have hnpiu1 : EvolutionOrderEqOn Set.univ Set.univ ε ω κ (witnessThermalChain hN) 1 := by
    simpa only [Set.inter_self] using
      heatLawOrderOn_npiu isOpen_univ isOpen_univ isOpen_univ
        (uSeq := witnessThermalChain hN) (n := 1)
        ((contDiff_witnessThermalChain hN 0).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
        ((contDiff_witnessThermalChain hN 1).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
        ((contDiff_witnessHeatFlux hN).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
        (energyBalanceOn_witnessThermalChain hN)
        (isThermalChainOn_witnessThermalChain hN) hord1
  have hnpiu2 : EvolutionOrderEqOn Set.univ Set.univ ε ω κ (witnessThermalChain hN) 2 := by
    simpa only [Set.inter_self] using
      heatLawOrderOn_npiu isOpen_univ isOpen_univ isOpen_univ
        (uSeq := witnessThermalChain hN) (n := 2)
        ((contDiff_witnessThermalChain hN 0).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
        ((contDiff_witnessThermalChain hN 2).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
        ((contDiff_witnessHeatFlux hN).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
        (energyBalanceOn_witnessThermalChain hN)
        (isThermalChainOn_witnessThermalChain hN) hord2
  exact ⟨hε_pos, hω_unit, hκ_pos, hord1_idx, hord1, hnpiu1, hmem1, hord2, hnpiu2,
    laplacian_witnessThermalChain_zero_ne_zero hN⟩

/-- **Non-degenerate joint witness for order-1 `\eqref{ordern}` and `\eqref{nmeno}` (`κ_1 = 0`)**:
on `witnessThermalChain hN` (`0 < N`), with `ε_1 = 1/2 > 0`, `ω_1 = 1/2 ∈ (0, 1)`, `κ_0 = 2/3 > 0`,
and `κ_1 = 0`, both `HeatLawOrderOn ... 1` and `EvolutionOrderPredEqOn ... 1` hold jointly. -/
theorem witness_joint_orderOne_nmeno {N : ℕ} (hN : 0 < N) :
    let ε : ℕ → ℝ := fun j ↦ if j = 1 then 1 / 2 else 0
    let ω : ℕ → ℝ := fun j ↦ if j = 1 then 1 / 2 else 0
    let κ : ℕ → ℝ := fun m ↦ if m = 0 then 2 / 3 else 0
    0 < ε 1 ∧ (0 ≤ ω 1 ∧ ω 1 < 1) ∧ 0 < κ 0 ∧ κ 1 = 0 ∧
    HeatLawOrderOn Set.univ Set.univ ε ω κ
      (witnessThermalChain hN) (witnessHeatFlux hN) 1 ∧
    EvolutionOrderPredEqOn Set.univ Set.univ ε ω κ
      (witnessThermalChain hN) 1 ∧
    Laplacian.laplacian (fun y ↦ witnessThermalChain hN 0 y 0) 0 ≠ 0 := by
  intro ε ω κ
  have hord1 : HeatLawOrderOn Set.univ Set.univ ε ω κ
      (witnessThermalChain hN) (witnessHeatFlux hN) 1 := by
    refine heatLawOrderOn_one_iff_indexed.mpr (heatLawOrderOneIndexedOn_iff.mpr fun x _ t _ ↦ ?_)
    rw [← iteratedDeriv_one (f := witnessHeatFlux hN x), iteratedDeriv_witnessHeatFlux hN 1 x t,
      gradient_witnessThermalChain_eq hN 1 x t]
    have hg1 : gradient (fun y ↦ deriv (witnessThermalChain hN 1 y) t) x =
        (-1 : ℝ) • witnessHeatFlux hN x t := by
      have hfun : (fun y ↦ deriv (witnessThermalChain hN 1 y) t) =
          fun y ↦ (-1 : ℝ) ^ 1 * witnessThermalChain hN 1 y t := by
        ext y
        rw [← iteratedDeriv_one]
        exact iteratedDeriv_witnessThermalChain hN 1 1 y t
      rw [hfun, gradient_const_smul_real, gradient_witnessThermalChain_eq hN 1 x t, smul_smul]
      norm_num
    have hg2 : gradient (fun y ↦ iteratedDeriv 2 (witnessThermalChain hN 1 y) t) x =
        (1 : ℝ) • witnessHeatFlux hN x t := by
      have hfun : (fun y ↦ iteratedDeriv 2 (witnessThermalChain hN 1 y) t) =
          fun y ↦ (-1 : ℝ) ^ 2 * witnessThermalChain hN 1 y t :=
        funext fun y ↦ iteratedDeriv_witnessThermalChain hN 1 2 y t
      rw [hfun, gradient_const_smul_real, gradient_witnessThermalChain_eq hN 1 x t, smul_smul]
      norm_num
    rw [hg1, hg2, ← one_smul ℝ (witnessHeatFlux hN x t)]
    simp only [smul_smul, ← add_smul, ← sub_smul]
    refine congrArg (fun c : ℝ ↦ c • witnessHeatFlux hN x t) ?_
    dsimp only [ε, ω, κ]
    norm_num
  have hnmeno1 : EvolutionOrderPredEqOn Set.univ Set.univ ε ω κ (witnessThermalChain hN) 1 := by
    simpa only [Set.inter_self] using
      heatLawOrderOn_nmeno isOpen_univ isOpen_univ isOpen_univ
        (uSeq := witnessThermalChain hN) (n := 1) le_rfl (by simp [κ])
        ((contDiff_witnessThermalChain hN 0).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
        ((contDiff_witnessThermalChain hN 0).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
        ((contDiff_witnessHeatFlux hN).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
        (energyBalanceOn_witnessThermalChain hN)
        (isThermalChainOn_witnessThermalChain hN) hord1
  exact ⟨by simp [ε], ⟨by simp [ω], by simp [ω]; norm_num⟩, by simp [κ], by simp [κ],
    hord1, hnmeno1, laplacian_witnessThermalChain_zero_ne_zero hN⟩

/-- **Non-degenerate joint witness for order-2 `\eqref{ordern}`, `\eqref{nmeno}`, and the
fourth-order hyperbolic MGT equation (`κ_2 = 0`, `β_2^4 = 0`)**: on `witnessThermalChain hN`
(`0 < N`), with `ε = ![0, 1/2, 1/3]`, `ω = ![0, 0, 1/2]`, and `κ = ![1, 2/3, 0]`, all lower
coefficients `α_2^1, α_2^2, β_2^1, β_2^2, β_2^3` are strictly positive while `β_2^4 = 0`, and
`HeatLawOrderOn ... 2`, `EvolutionOrderPredEqOn ... 2`, and `EvolutionOrderTwoHyperbolicMGTOn`
hold jointly. -/
theorem witness_joint_orderTwo_hyperbolicMGT_nmeno {N : ℕ} (hN : 0 < N) :
    let ε : ℕ → ℝ := fun j ↦ if h : j < 3 then (![0, 1 / 2, 1 / 3] : Fin 3 → ℝ) ⟨j, h⟩ else 0
    let ω : ℕ → ℝ := fun j ↦ if h : j < 3 then (![0, 0, 1 / 2] : Fin 3 → ℝ) ⟨j, h⟩ else 0
    let κ : ℕ → ℝ := fun m ↦ if h : m < 3 then (![1, 2 / 3, 0] : Fin 3 → ℝ) ⟨m, h⟩ else 0
    0 < alphaCoeff ε 2 1 ∧ 0 < alphaCoeff ε 2 2 ∧
    0 < betaCoeff ε ω κ 2 1 ∧ 0 < betaCoeff ε ω κ 2 2 ∧ 0 < betaCoeff ε ω κ 2 3 ∧
    betaCoeff ε ω κ 2 4 = 0 ∧
    HeatLawOrderOn Set.univ Set.univ ε ω κ
      (witnessThermalChain hN) (witnessHeatFlux hN) 2 ∧
    EvolutionOrderPredEqOn Set.univ Set.univ ε ω κ
      (witnessThermalChain hN) 2 ∧
    EvolutionOrderTwoHyperbolicMGTOn Set.univ Set.univ ε ω κ
      (witnessThermalChain hN) ∧
    Laplacian.laplacian (fun y ↦ witnessThermalChain hN 0 y 0) 0 ≠ 0 := by
  intro ε ω κ
  have ha1 : 0 < alphaCoeff ε 2 1 := by
    rw [alphaCoeff_two_one]
    simp [ε]
    norm_num
  have ha2 : 0 < alphaCoeff ε 2 2 := by
    rw [alphaCoeff_two_two]
    simp [ε]
  have hb1 : 0 < betaCoeff ε ω κ 2 1 := by
    rw [betaCoeff_two_one]
    simp [ε, κ]
  have hb2 : 0 < betaCoeff ε ω κ 2 2 := by
    rw [betaCoeff_two_two]
    simp [ε, ω, κ]
    norm_num
  have hb3 : 0 < betaCoeff ε ω κ 2 3 := by
    rw [betaCoeff_two_three]
    simp [ε, ω, κ]
    norm_num
  have hb4 : betaCoeff ε ω κ 2 4 = 0 := by
    rw [betaCoeff_two_four]
    simp [ω]
  have hord2 : HeatLawOrderOn Set.univ Set.univ ε ω κ
      (witnessThermalChain hN) (witnessHeatFlux hN) 2 := by
    refine heatLawOrderOn_iff.mpr fun x _ t _ ↦ ?_
    have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
    have hIcc4 : Finset.Icc 1 (2 * 2) = {1, 2, 3, 4} := by decide
    simp only [hIcc2, hIcc4, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
      Finset.sum_singleton]
    have hgi : ∀ i : ℕ,
        gradient (fun y ↦ iteratedDeriv i (witnessThermalChain hN 2 y) t) x =
          (-1 : ℝ) ^ (i + 3) • witnessHeatFlux hN x t := by
      intro i
      have hslice : (fun y ↦ iteratedDeriv i (witnessThermalChain hN 2 y) t) =
          fun y ↦ (-1 : ℝ) ^ i * witnessThermalChain hN 2 y t :=
        funext fun y ↦ iteratedDeriv_witnessThermalChain hN 2 i y t
      rw [hslice, gradient_const_smul_real, gradient_witnessThermalChain_eq hN 2 x t, smul_smul,
        ← pow_add]
    rw [iteratedDeriv_witnessHeatFlux hN 1 x t, iteratedDeriv_witnessHeatFlux hN 2 x t,
      gradient_witnessThermalChain_eq hN 2 x t, hgi 1, hgi 2, hgi 3, hgi 4,
      alphaCoeff_two_one, alphaCoeff_two_two, betaCoeff_two_one, betaCoeff_two_two,
      betaCoeff_two_three, betaCoeff_two_four,
      ← one_smul ℝ (witnessHeatFlux hN x t)]
    simp only [smul_smul, ← add_smul, ← sub_smul]
    refine congrArg (fun c : ℝ ↦ c • witnessHeatFlux hN x t) ?_
    dsimp only [ε, ω, κ]
    norm_num
  have hnmeno2 : EvolutionOrderPredEqOn Set.univ Set.univ ε ω κ (witnessThermalChain hN) 2 := by
    simpa only [Set.inter_self] using
      heatLawOrderOn_nmeno isOpen_univ isOpen_univ isOpen_univ
        (uSeq := witnessThermalChain hN) (n := 2) (by omega) (by simp [κ])
        ((contDiff_witnessThermalChain hN 0).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
        ((contDiff_witnessThermalChain hN 1).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
        ((contDiff_witnessHeatFlux hN).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top))
        (energyBalanceOn_witnessThermalChain hN)
        (isThermalChainOn_witnessThermalChain hN) hord2
  have hmgt4 : EvolutionOrderTwoHyperbolicMGTOn Set.univ Set.univ ε ω κ
      (witnessThermalChain hN) :=
    (evolutionOrderPredEqOn_two_of_beta_four_eq_zero hb4).mp hnmeno2
  exact ⟨ha1, ha2, hb1, hb2, hb3, hb4, hord2, hnmeno2, hmgt4,
    laplacian_witnessThermalChain_zero_ne_zero hN⟩

end Witness

end HeatConduction

end Papers.arxiv_2207_01428

end
