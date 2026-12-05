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
public import Papers.arxiv_2207_01428.HierarchyCoeffs

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Hierarchy of Heat Conduction Laws of Order $n$ (Section 4)

Formalizes Section 4 of Filippo Dell'Oro and Vittorino Pata, *A hierarchy of heat conduction laws*
(`arXiv:2207.01428v1`, `main.tex`, lines 544–688): the constitutive
laws of order `1` and general order `n`, and the induced temperature evolution equations in
`u_{n-1}` when `κ_n = 0` (`\eqref{nmeno}`, including the fourth-order hyperbolic MGT equation at
`n = 2`, `β_2^4 = 0`) and in `u_n` (`\eqref{npiu}`).

## Main declarations

* `Papers.arxiv_2207_01428.HeatConduction.HeatLawOrderOneIndexedOn`,
  `Papers.arxiv_2207_01428.HeatConduction.heatLawOrderOneIndexedOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.HeatLawOrderOn`,
  `Papers.arxiv_2207_01428.HeatConduction.heatLawOrderOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.heatLawOrderOn_one_iff_indexed`.
* `Papers.arxiv_2207_01428.HeatConduction.heatLawOrderOn_rewrite_pred_of_kappa_eq_zero`,
  `Papers.arxiv_2207_01428.HeatConduction.EvolutionOrderPredEqOn`,
  `Papers.arxiv_2207_01428.HeatConduction.evolutionOrderPredEqOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.heatLawOrderOn_nmeno`,
  `Papers.arxiv_2207_01428.HeatConduction.EvolutionOrderTwoHyperbolicMGTOn`,
  `Papers.arxiv_2207_01428.HeatConduction.evolutionOrderTwoHyperbolicMGTOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.evolutionOrderPredEqOn_two_of_beta_four_eq_zero`.
* `Papers.arxiv_2207_01428.HeatConduction.EvolutionOrderEqOn`,
  `Papers.arxiv_2207_01428.HeatConduction.evolutionOrderEqOn_iff`,
  `Papers.arxiv_2207_01428.HeatConduction.heatLawOrderOn_npiu`.

## Source correspondence

* Section 4 (`\eqref{order1new}`, `\eqref{ordern}`, `\eqref{nmeno}`, `\eqref{npiu}`):
  `HeatConduction.HeatLawOrderOneIndexedOn`, `HeatConduction.HeatLawOrderOn`,
  `HeatConduction.heatLawOrderOn_one_iff_indexed`,
  `HeatConduction.heatLawOrderOn_rewrite_pred_of_kappa_eq_zero`,
  `HeatConduction.EvolutionOrderPredEqOn`, `HeatConduction.heatLawOrderOn_nmeno`,
  `HeatConduction.EvolutionOrderTwoHyperbolicMGTOn`,
  `HeatConduction.evolutionOrderPredEqOn_two_of_beta_four_eq_zero`,
  `HeatConduction.EvolutionOrderEqOn`, `HeatConduction.heatLawOrderOn_npiu`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_01428

namespace HeatConduction

open Filter MeasureTheory Set
open scoped BigOperators Gradient InnerProductSpace Topology

/-! ### Higher-order linear combinations of energy balance and gradient sums -/

section Helpers

/-- Higher-order linear combination `\eqref{BASE} + ∑_{i=1}^n α_n^i ∂_t^i \eqref{BASE}` of the
energy balance equation on `Ω ×ˢ I`. -/
theorem energyBalance_order_linear_comb {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) {ε : ℕ → ℝ} {n : ℕ}
    {u0 : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hu0 : ContDiffOn ℝ (n + 1 : ℕ) (Function.uncurry u0) (Ω ×ˢ I))
    (hq : ContDiffOn ℝ (n + 1 : ℕ) (Function.uncurry q) (Ω ×ˢ I))
    (hbal : EnergyBalanceOn Ω I u0 q)
    {x : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hx : x ∈ Ω) (ht : t ∈ I) :
    (deriv (u0 x) t + ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i * iteratedDeriv (i + 1) (u0 x) t) +
      spatialDiv
        (fun y ↦ q y t + ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i • iteratedDeriv i (q y) t) x =
      0 := by
  have hq0_diff : DifferentiableAt ℝ (fun y ↦ q y t) x :=
    ((contDiffOn_space_slice hq ht).contDiffAt (hΩ.mem_nhds hx) |>.of_le
      (by exact_mod_cast Nat.succ_pos n)).differentiableAt one_ne_zero
  have hqi_diff : ∀ i ∈ Finset.Icc 1 n,
      DifferentiableAt ℝ (fun y ↦ alphaCoeff ε n i • iteratedDeriv i (q y) t) x := by
    intro i hi
    have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
    have hcd : ContDiffOn ℝ 1 (fun y ↦ iteratedDeriv i (q y) t) Ω :=
      contDiffOn_space_iteratedDeriv hΩ hI (m := ((n + 1 : ℕ) : WithTop ℕ∞))
        (n := (1 : WithTop ℕ∞)) (k := i) (by norm_cast; omega) hq ht
    exact ((hcd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).const_smul
      (alphaCoeff ε n i)
  have hsum_diff : DifferentiableAt ℝ
      (fun y ↦ ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i • iteratedDeriv i (q y) t) x :=
    DifferentiableAt.fun_sum hqi_diff
  have hdiv :
      spatialDiv
          (fun y ↦ q y t + ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i • iteratedDeriv i (q y) t) x =
        spatialDiv (fun y ↦ q y t) x +
          ∑ i ∈ Finset.Icc 1 n,
            alphaCoeff ε n i * spatialDiv (fun y ↦ iteratedDeriv i (q y) t) x := by
    rw [spatialDiv_fun_add hq0_diff hsum_diff, spatialDiv_fun_sum _ _ hqi_diff]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact spatialDiv_fun_const_smul _ _ x
  rw [hdiv]
  have h0 := (energyBalanceOn_iff.mp hbal) x hx t ht
  have hi_eq : ∀ i ∈ Finset.Icc 1 n,
      alphaCoeff ε n i * iteratedDeriv (i + 1) (u0 x) t +
        alphaCoeff ε n i * spatialDiv (fun y ↦ iteratedDeriv i (q y) t) x = 0 := by
    intro i hi
    have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
    have hu0i : ContDiffOn ℝ (i + 1 : ℕ) (Function.uncurry u0) (Ω ×ˢ I) :=
      hu0.of_le (by norm_cast; omega)
    have hqi : ContDiffOn ℝ (i + 1 : ℕ) (Function.uncurry q) (Ω ×ˢ I) :=
      hq.of_le (by norm_cast; omega)
    have hstep := iteratedDeriv_energyBalanceOn hΩ hI hu0i hqi hbal hx ht
    calc
      alphaCoeff ε n i * iteratedDeriv (i + 1) (u0 x) t +
          alphaCoeff ε n i * spatialDiv (fun y ↦ iteratedDeriv i (q y) t) x
          = alphaCoeff ε n i *
              (iteratedDeriv (i + 1) (u0 x) t + spatialDiv (fun y ↦ iteratedDeriv i (q y) t) x) :=
            by ring
      _ = alphaCoeff ε n i * 0 := by rw [hstep]
      _ = 0 := mul_zero _
  calc
    (deriv (u0 x) t + ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i * iteratedDeriv (i + 1) (u0 x) t) +
        (spatialDiv (fun y ↦ q y t) x +
          ∑ i ∈ Finset.Icc 1 n,
            alphaCoeff ε n i * spatialDiv (fun y ↦ iteratedDeriv i (q y) t) x)
        = (deriv (u0 x) t + spatialDiv (fun y ↦ q y t) x) +
            ((∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i * iteratedDeriv (i + 1) (u0 x) t) +
              ∑ i ∈ Finset.Icc 1 n,
                alphaCoeff ε n i * spatialDiv (fun y ↦ iteratedDeriv i (q y) t) x) := by
          abel
    _ = (deriv (u0 x) t + spatialDiv (fun y ↦ q y t) x) +
          ∑ i ∈ Finset.Icc 1 n,
            (alphaCoeff ε n i * iteratedDeriv (i + 1) (u0 x) t +
              alphaCoeff ε n i * spatialDiv (fun y ↦ iteratedDeriv i (q y) t) x) := by
          rw [← Finset.sum_add_distrib]
    _ = 0 + ∑ i ∈ Finset.Icc 1 n, (0 : ℝ) := by
          rw [h0]
          congr 1
          exact Finset.sum_congr rfl hi_eq
    _ = 0 := by simp

private lemma differentiableAt_gradient_of_contDiffOn {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContDiffOn ℝ 2 f Ω)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Ω) :
    DifferentiableAt ℝ (gradient f) x := by
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.differentiableAt.comp x hfderiv

/-- Spatial differentiability of `y ↦ c • gradient (fun z ↦ iteratedDeriv i (u z) t) y` at `x`
when `u` is `C^{2n+2}` on `Ω ×ˢ I` and `i ≤ 2n`. -/
theorem differentiableAt_beta_gradient_iteratedDeriv {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) {n : ℕ} (c : ℝ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu : ContDiffOn ℝ (2 * n + 2 : ℕ) (Function.uncurry u) (Ω ×ˢ I))
    {i : ℕ} (hi : i ∈ Finset.Icc 1 (2 * n))
    {x : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hx : x ∈ Ω) (ht : t ∈ I) :
    DifferentiableAt ℝ
      (fun y ↦ c • gradient (fun z ↦ iteratedDeriv i (u z) t) y) x := by
  have hi2n : i ≤ 2 * n := (Finset.mem_Icc.mp hi).2
  have hcd : ContDiffOn ℝ 2 (fun y ↦ iteratedDeriv i (u y) t) Ω :=
    contDiffOn_space_iteratedDeriv hΩ hI (m := ((2 * n + 2 : ℕ) : WithTop ℕ∞))
      (n := (2 : WithTop ℕ∞)) (k := i) (by norm_cast; omega) hu ht
  exact (differentiableAt_gradient_of_contDiffOn hΩ hcd hx).const_smul c

/-- Spatial divergence of `-∑_{i ∈ s} c_i • ∇(∂_t^{k_i} u)` on open `Ω ×ˢ I`. -/
theorem spatialDiv_neg_sum_smul_gradient {N : ℕ} {ι : Type*} (s : Finset ι)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) {m : ℕ} (c : ι → ℝ) (k : ι → ℕ)
    (hk : ∀ i ∈ s, k i + 2 ≤ m)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hu : ContDiffOn ℝ m (Function.uncurry u) (Ω ×ˢ I))
    {x : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hx : x ∈ Ω) (ht : t ∈ I) :
    spatialDiv
        (fun y ↦ -∑ i ∈ s, c i • gradient (fun z ↦ iteratedDeriv (k i) (u z) t) y) x =
      -∑ i ∈ s, c i * Laplacian.laplacian (fun z ↦ iteratedDeriv (k i) (u z) t) x := by
  have hdiff : ∀ i ∈ s,
      DifferentiableAt ℝ (fun y ↦ c i • gradient (fun z ↦ iteratedDeriv (k i) (u z) t) y) x := by
    intro i hi
    have hki := hk i hi
    have hcd : ContDiffOn ℝ 2 (fun y ↦ iteratedDeriv (k i) (u y) t) Ω :=
      contDiffOn_space_iteratedDeriv hΩ hI (m := (m : WithTop ℕ∞)) (n := (2 : WithTop ℕ∞))
        (k := k i) (by norm_cast; omega) hu ht
    exact (differentiableAt_gradient_of_contDiffOn hΩ hcd hx).const_smul (c i)
  rw [spatialDiv_fun_neg, spatialDiv_fun_sum s _ hdiff]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [spatialDiv_fun_const_smul, spatialDiv_gradient]

end Helpers

/-! ### Section 4: Heat Laws of Order $n$ and Evolution Equations -/

section Section4HeatLaws

/-- The indexed heat conduction law of order `1` (`\eqref{order1new}`):
`q + ε_1 ∂_t q = -κ_1 ∇ u_1 - (ε_1 κ_1 + κ_0) ∇ ∂_t u_1 - ε_1 ω_1 κ_0 ∇ ∂_t^2 u_1`. -/
def HeatLawOrderOneIndexedOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (ε ω κ : ℕ → ℝ) (uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    q x t + ε 1 • deriv (q x) t =
      -κ 1 • gradient (fun y ↦ uSeq 1 y t) x -
        (ε 1 * κ 1 + κ 0) • gradient (fun y ↦ deriv (uSeq 1 y) t) x -
        (ε 1 * ω 1 * κ 0) • gradient (fun y ↦ iteratedDeriv 2 (uSeq 1 y) t) x

/-- Pointwise characterization of `HeatLawOrderOneIndexedOn`. -/
@[simp, grind =]
theorem heatLawOrderOneIndexedOn_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {ε ω κ : ℕ → ℝ} {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)} :
    HeatLawOrderOneIndexedOn Ω I ε ω κ uSeq q ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        q x t + ε 1 • deriv (q x) t =
          -κ 1 • gradient (fun y ↦ uSeq 1 y t) x -
            (ε 1 * κ 1 + κ 0) • gradient (fun y ↦ deriv (uSeq 1 y) t) x -
            (ε 1 * ω 1 * κ 0) • gradient (fun y ↦ iteratedDeriv 2 (uSeq 1 y) t) x :=
  Iff.rfl

/-- The heat conduction law of order `n` (`\eqref{ordern}`):
`q + ∑_{i=1}^n α_n^i ∂_t^i q = -κ_n ∇ u_n - ∑_{i=1}^{2n} β_n^i ∇ ∂_t^i u_n`. -/
def HeatLawOrderOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (ε ω κ : ℕ → ℝ) (uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)) (n : ℕ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    q x t + ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i • iteratedDeriv i (q x) t =
      -κ n • gradient (fun y ↦ uSeq n y t) x -
        ∑ i ∈ Finset.Icc 1 (2 * n),
          betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv i (uSeq n y) t) x

/-- Pointwise characterization of `HeatLawOrderOn`. -/
@[simp, grind =]
theorem heatLawOrderOn_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {ε ω κ : ℕ → ℝ} {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)} {n : ℕ} :
    HeatLawOrderOn Ω I ε ω κ uSeq q n ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        q x t + ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i • iteratedDeriv i (q x) t =
          -κ n • gradient (fun y ↦ uSeq n y t) x -
            ∑ i ∈ Finset.Icc 1 (2 * n),
              betaCoeff ε ω κ n i • gradient (fun y ↦ iteratedDeriv i (uSeq n y) t) x :=
  Iff.rfl

/-- For `n = 1`, `HeatLawOrderOn` is equivalent to `HeatLawOrderOneIndexedOn`. -/
theorem heatLawOrderOn_one_iff_indexed {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {ε ω κ : ℕ → ℝ} {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)} :
    HeatLawOrderOn Ω I ε ω κ uSeq q 1 ↔ HeatLawOrderOneIndexedOn Ω I ε ω κ uSeq q := by
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  have hIcc2 : Finset.Icc 1 (2 * 1) = {1, 2} := by decide
  refine forall₂_congr fun x _ ↦ forall₂_congr fun t _ ↦ ?_
  simp only [hIcc1, hIcc2, Finset.sum_singleton, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    alphaCoeff_one_one, betaCoeff_one_one, betaCoeff_one_two, iteratedDeriv_one,
    sub_add_eq_sub_sub]

private lemma finset_Icc_one_eq_image_range_succ (m : ℕ) :
    Finset.Icc 1 m = (Finset.range m).image (· + 1) := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hk1, hkm⟩
    exact ⟨k - 1, by omega, by omega⟩
  · rintro ⟨i, him, rfl⟩
    omega

/-- When `1 ≤ n` and `κ n = 0`, the heat law of order `n` rewrites in terms of `uSeq (n - 1)`
along a thermal chain on open `Ω` and `J`. -/
theorem heatLawOrderOn_rewrite_pred_of_kappa_eq_zero {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I J : Set ℝ}
    (hΩ : IsOpen Ω) (hJ : IsOpen J) {ε ω κ : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) (hκn : κ n = 0)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hchain : IsThermalChainOn Ω J uSeq)
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hlaw : HeatLawOrderOn Ω I ε ω κ uSeq q n)
    {x : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hx : x ∈ Ω) (htI : t ∈ I) (htJ : t ∈ J) :
    q x t + ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i • iteratedDeriv i (q x) t =
      -∑ i ∈ Finset.range (2 * n),
        betaCoeff ε ω κ n (i + 1) • gradient (fun y ↦ iteratedDeriv i (uSeq (n - 1) y) t) x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := hlaw x hx t htI
  simp only [hκn, neg_zero, zero_smul, zero_sub, Nat.add_sub_cancel] at h1 ⊢
  rw [h1]
  congr 1
  rw [finset_Icc_one_eq_image_range_succ (2 * (m + 1)),
    Finset.sum_image (fun a _ b _ hab ↦ by omega)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hslice : (fun y ↦ iteratedDeriv (i + 1) (uSeq (m + 1) y) t) =ᶠ[𝓝 x]
      (fun y ↦ iteratedDeriv i (uSeq m y) t) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact iteratedDeriv_thermalChain_step hJ hchain i m hy htJ
  rw [gradient, gradient, hslice.fderiv_eq]

/-- The temperature evolution equation `\eqref{nmeno}` in `u_{n-1}` when `κ_n = 0`:
`∑_{i=1}^n α_n^i ∂_t^{i+n} u_{n-1} + ∂_t^n u_{n-1}
- ∑_{i=0}^{2n-1} β_n^{i+1} Δ ∂_t^i u_{n-1} = 0`. -/
def EvolutionOrderPredEqOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (ε ω κ : ℕ → ℝ) (uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i * iteratedDeriv (i + n) (uSeq (n - 1) x) t +
      iteratedDeriv n (uSeq (n - 1) x) t -
      ∑ i ∈ Finset.range (2 * n),
        betaCoeff ε ω κ n (i + 1) *
          Laplacian.laplacian (fun y ↦ iteratedDeriv i (uSeq (n - 1) y) t) x = 0

/-- Pointwise characterization of `EvolutionOrderPredEqOn`. -/
@[simp, grind =]
theorem evolutionOrderPredEqOn_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {ε ω κ : ℕ → ℝ} {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {n : ℕ} :
    EvolutionOrderPredEqOn Ω I ε ω κ uSeq n ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i * iteratedDeriv (i + n) (uSeq (n - 1) x) t +
          iteratedDeriv n (uSeq (n - 1) x) t -
          ∑ i ∈ Finset.range (2 * n),
            betaCoeff ε ω κ n (i + 1) *
              Laplacian.laplacian (fun y ↦ iteratedDeriv i (uSeq (n - 1) y) t) x = 0 :=
  Iff.rfl

/-- Combining `\eqref{BASE} + ∑_{i=1}^n α_n^i ∂_t^i \eqref{BASE}` with `\eqref{ordern}` when
`1 ≤ n` and `κ n = 0` yields the evolution equation `\eqref{nmeno}` for `u_{n-1}`. -/
theorem heatLawOrderOn_nmeno {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I J : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hJ : IsOpen J)
    {ε ω κ : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) (hκn : κ n = 0)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hu0 : ContDiffOn ℝ (n + 1 : ℕ) (Function.uncurry (uSeq 0)) (Ω ×ˢ I))
    (hupred : ContDiffOn ℝ (2 * n + 1 : ℕ) (Function.uncurry (uSeq (n - 1))) (Ω ×ˢ I))
    (hq : ContDiffOn ℝ (n + 1 : ℕ) (Function.uncurry q) (Ω ×ˢ I))
    (hbal : EnergyBalanceOn Ω I (uSeq 0) q)
    (hchain : IsThermalChainOn Ω J uSeq)
    (hlaw : HeatLawOrderOn Ω I ε ω κ uSeq q n) :
    EvolutionOrderPredEqOn Ω (I ∩ J) ε ω κ uSeq n := by
  intro x hx t ⟨htI, htJ⟩
  have hcomb := energyBalance_order_linear_comb hΩ hI (ε := ε) hu0 hq hbal hx htI
  have hrew :
      (fun y ↦ q y t + ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i • iteratedDeriv i (q y) t) =ᶠ[𝓝 x]
        fun y ↦ -∑ i ∈ Finset.range (2 * n),
          betaCoeff ε ω κ n (i + 1) • gradient (fun z ↦ iteratedDeriv i (uSeq (n - 1) z) t) y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact heatLawOrderOn_rewrite_pred_of_kappa_eq_zero hΩ hJ hn hκn hchain hlaw hy htI htJ
  rw [spatialDiv_congr_nhds hrew,
    spatialDiv_neg_sum_smul_gradient (Finset.range (2 * n)) hΩ hI
      (fun i ↦ betaCoeff ε ω κ n (i + 1)) (fun i ↦ i)
      (fun i hi ↦ by have := Finset.mem_range.mp hi; omega) hupred hx htI] at hcomb
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hcomb ⊢
  have hu0_d1 : deriv (uSeq 0 x) t = iteratedDeriv (m + 1) (uSeq m x) t := by
    rw [← iteratedDeriv_one]
    simpa [Nat.add_comm] using (iteratedDeriv_thermalChain_add hJ hchain 1 0 m hx htJ).symm
  have hu0_di : ∀ i ∈ Finset.Icc 1 (m + 1),
      iteratedDeriv (i + 1) (uSeq 0 x) t = iteratedDeriv (i + (m + 1)) (uSeq m x) t := by
    intro i _
    have hshift := iteratedDeriv_thermalChain_add hJ hchain (i + 1) 0 m hx htJ
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hshift.symm
  rw [hu0_d1] at hcomb
  have hsum_eq :
      ∑ i ∈ Finset.Icc 1 (m + 1), alphaCoeff ε (m + 1) i * iteratedDeriv (i + 1) (uSeq 0 x) t =
        ∑ i ∈ Finset.Icc 1 (m + 1),
          alphaCoeff ε (m + 1) i * iteratedDeriv (i + (m + 1)) (uSeq m x) t := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hu0_di i hi]
  rw [hsum_eq, ← sub_eq_add_neg, add_comm (iteratedDeriv (m + 1) (uSeq m x) t)] at hcomb
  exact hcomb

/-- The fourth-order hyperbolic MGT-type equation (`n = 2`, `β_2^4 = 0`):
`α_2^2 ∂_t^4 u_1 + α_2^1 ∂_t^3 u_1 + ∂_t^2 u_1
- β_2^3 Δ ∂_t^2 u_1 - β_2^2 Δ ∂_t u_1 - β_2^1 Δ u_1 = 0`. -/
def EvolutionOrderTwoHyperbolicMGTOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (ε ω κ : ℕ → ℝ) (uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    alphaCoeff ε 2 2 * iteratedDeriv 4 (uSeq 1 x) t +
      alphaCoeff ε 2 1 * iteratedDeriv 3 (uSeq 1 x) t +
      iteratedDeriv 2 (uSeq 1 x) t -
      betaCoeff ε ω κ 2 3 * Laplacian.laplacian (fun y ↦ iteratedDeriv 2 (uSeq 1 y) t) x -
      betaCoeff ε ω κ 2 2 * Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) t) x -
      betaCoeff ε ω κ 2 1 * Laplacian.laplacian (fun y ↦ uSeq 1 y t) x = 0

/-- Pointwise characterization of `EvolutionOrderTwoHyperbolicMGTOn`. -/
@[simp, grind =]
theorem evolutionOrderTwoHyperbolicMGTOn_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {I : Set ℝ} {ε ω κ : ℕ → ℝ} {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ} :
    EvolutionOrderTwoHyperbolicMGTOn Ω I ε ω κ uSeq ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        alphaCoeff ε 2 2 * iteratedDeriv 4 (uSeq 1 x) t +
          alphaCoeff ε 2 1 * iteratedDeriv 3 (uSeq 1 x) t +
          iteratedDeriv 2 (uSeq 1 x) t -
          betaCoeff ε ω κ 2 3 * Laplacian.laplacian (fun y ↦ iteratedDeriv 2 (uSeq 1 y) t) x -
          betaCoeff ε ω κ 2 2 * Laplacian.laplacian (fun y ↦ deriv (uSeq 1 y) t) x -
          betaCoeff ε ω κ 2 1 * Laplacian.laplacian (fun y ↦ uSeq 1 y t) x = 0 :=
  Iff.rfl

/-- For `n = 2` and `β_2^4 = 0`, `EvolutionOrderPredEqOn` reduces to the fourth-order hyperbolic
MGT-type equation `EvolutionOrderTwoHyperbolicMGTOn`. -/
theorem evolutionOrderPredEqOn_two_of_beta_four_eq_zero {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ} {ε ω κ : ℕ → ℝ}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hb4 : betaCoeff ε ω κ 2 4 = 0) :
    EvolutionOrderPredEqOn Ω I ε ω κ uSeq 2 ↔ EvolutionOrderTwoHyperbolicMGTOn Ω I ε ω κ uSeq := by
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  refine forall₂_congr fun x _ ↦ forall₂_congr fun t _ ↦ ?_
  simp only [Nat.reduceSubDiff, Nat.reduceMul, hIcc2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceAdd,
    iteratedDeriv_zero, iteratedDeriv_one, hb4, zero_mul, add_zero]
  constructor <;> intro h <;> linarith

/-- The temperature evolution equation `\eqref{npiu}` in `u_n`:
`∑_{i=1}^n α_n^i ∂_t^{i+n+1} u_n + ∂_t^{n+1} u_n
- ∑_{i=1}^{2n} β_n^i Δ ∂_t^i u_n - κ_n Δ u_n = 0`. -/
def EvolutionOrderEqOn {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (I : Set ℝ)
    (ε ω κ : ℕ → ℝ) (uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i * iteratedDeriv (i + n + 1) (uSeq n x) t +
      iteratedDeriv (n + 1) (uSeq n x) t -
      ∑ i ∈ Finset.Icc 1 (2 * n),
        betaCoeff ε ω κ n i * Laplacian.laplacian (fun y ↦ iteratedDeriv i (uSeq n y) t) x -
      κ n * Laplacian.laplacian (fun y ↦ uSeq n y t) x = 0

/-- Pointwise characterization of `EvolutionOrderEqOn`. -/
@[simp, grind =]
theorem evolutionOrderEqOn_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I : Set ℝ}
    {ε ω κ : ℕ → ℝ} {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {n : ℕ} :
    EvolutionOrderEqOn Ω I ε ω κ uSeq n ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i * iteratedDeriv (i + n + 1) (uSeq n x) t +
          iteratedDeriv (n + 1) (uSeq n x) t -
          ∑ i ∈ Finset.Icc 1 (2 * n),
            betaCoeff ε ω κ n i * Laplacian.laplacian (fun y ↦ iteratedDeriv i (uSeq n y) t) x -
          κ n * Laplacian.laplacian (fun y ↦ uSeq n y t) x = 0 :=
  Iff.rfl

/-- Combining `\eqref{BASE} + ∑_{i=1}^n α_n^i ∂_t^i \eqref{BASE}` with `\eqref{ordern}` yields the
evolution equation `\eqref{npiu}` in `u_n`. -/
theorem heatLawOrderOn_npiu {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I J : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hJ : IsOpen J)
    {ε ω κ : ℕ → ℝ} {n : ℕ}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hu0 : ContDiffOn ℝ (n + 1 : ℕ) (Function.uncurry (uSeq 0)) (Ω ×ˢ I))
    (hun : ContDiffOn ℝ (2 * n + 2 : ℕ) (Function.uncurry (uSeq n)) (Ω ×ˢ I))
    (hq : ContDiffOn ℝ (n + 1 : ℕ) (Function.uncurry q) (Ω ×ˢ I))
    (hbal : EnergyBalanceOn Ω I (uSeq 0) q)
    (hchain : IsThermalChainOn Ω J uSeq)
    (hlaw : HeatLawOrderOn Ω I ε ω κ uSeq q n) :
    EvolutionOrderEqOn Ω (I ∩ J) ε ω κ uSeq n := by
  intro x hx t ⟨htI, htJ⟩
  have hcomb := energyBalance_order_linear_comb hΩ hI (ε := ε) hu0 hq hbal hx htI
  have hrew :
      (fun y ↦ q y t + ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i • iteratedDeriv i (q y) t) =ᶠ[𝓝 x]
        fun y ↦ -(κ n • gradient (fun z ↦ uSeq n z t) y +
          ∑ i ∈ Finset.Icc 1 (2 * n),
            betaCoeff ε ω κ n i • gradient (fun z ↦ iteratedDeriv i (uSeq n z) t) y) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    rw [hlaw y hy t htI, neg_add, sub_eq_add_neg, neg_smul]
  have hu_diff : DifferentiableAt ℝ (fun y ↦ κ n • gradient (fun z ↦ uSeq n z t) y) x := by
    have hcd : ContDiffOn ℝ 2 (fun y ↦ uSeq n y t) Ω :=
      (contDiffOn_space_slice hun htI).of_le (by norm_cast; omega)
    exact (differentiableAt_gradient_of_contDiffOn hΩ hcd hx).fun_const_smul _
  have hsum_diff : DifferentiableAt ℝ
      (fun y ↦ ∑ i ∈ Finset.Icc 1 (2 * n),
        betaCoeff ε ω κ n i • gradient (fun z ↦ iteratedDeriv i (uSeq n z) t) y) x :=
    DifferentiableAt.fun_sum fun i hi ↦
      differentiableAt_beta_gradient_iteratedDeriv hΩ hI (betaCoeff ε ω κ n i) hun hi hx htI
  have hdiv_rhs :
      spatialDiv (fun y ↦ -(κ n • gradient (fun z ↦ uSeq n z t) y +
          ∑ i ∈ Finset.Icc 1 (2 * n),
            betaCoeff ε ω κ n i • gradient (fun z ↦ iteratedDeriv i (uSeq n z) t) y)) x =
        -(κ n * Laplacian.laplacian (fun z ↦ uSeq n z t) x +
          ∑ i ∈ Finset.Icc 1 (2 * n),
            betaCoeff ε ω κ n i *
              Laplacian.laplacian (fun z ↦ iteratedDeriv i (uSeq n z) t) x) := by
    rw [spatialDiv_fun_neg, spatialDiv_fun_add hu_diff hsum_diff, spatialDiv_fun_const_smul,
      spatialDiv_gradient, spatialDiv_fun_sum]
    · congr 2
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [spatialDiv_fun_const_smul, spatialDiv_gradient]
    · intro i hi
      exact differentiableAt_beta_gradient_iteratedDeriv hΩ hI (betaCoeff ε ω κ n i) hun hi hx htI
  rw [spatialDiv_congr_nhds hrew, hdiv_rhs] at hcomb
  have hu0_d1 : deriv (uSeq 0 x) t = iteratedDeriv (n + 1) (uSeq n x) t := by
    rw [← iteratedDeriv_one]
    simpa [Nat.add_comm] using (iteratedDeriv_thermalChain_add hJ hchain 1 0 n hx htJ).symm
  have hu0_di : ∀ i ∈ Finset.Icc 1 n,
      iteratedDeriv (i + 1) (uSeq 0 x) t = iteratedDeriv (i + n + 1) (uSeq n x) t := by
    intro i _
    have hshift := iteratedDeriv_thermalChain_add hJ hchain (i + 1) 0 n hx htJ
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hshift.symm
  rw [hu0_d1] at hcomb
  have hsum_eq :
      ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i * iteratedDeriv (i + 1) (uSeq 0 x) t =
        ∑ i ∈ Finset.Icc 1 n, alphaCoeff ε n i * iteratedDeriv (i + n + 1) (uSeq n x) t := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hu0_di i hi]
  rw [hsum_eq] at hcomb
  linarith

end Section4HeatLaws

end HeatConduction

end Papers.arxiv_2207_01428

end
