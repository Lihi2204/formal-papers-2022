module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Di Donato, Enrico Le Donne,
   "Intrinsically Lipschitz sections and applications to metric groups", arXiv:2205.02086v2,
   https://arxiv.org/abs/2205.02086v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02086.Defs
public import Papers.arxiv_2205_02086.RelativeAndExamples
public import Papers.arxiv_2205_02086.InfimaAndInducedDist
public import Papers.arxiv_2205_02086.LevelSetsAndExtensions
public import Papers.arxiv_2205_02086.MetricGroups
public import Papers.arxiv_2205_02086.FSSCAndQuotient
public import Papers.arxiv_2205_02086.GroupAhlfors

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verified Counterexamples to Literal Source Claims (`arXiv:2205.02086`)

Self-contained counterexamples on canonical metric spaces and Carnot groups verifying all five
mathematical errata in `2023_10_02-DD_LD.tex` (`arXiv:2205.02086`), under standard Lean axioms:

1. `\label{defintrlipnuova}` (line 575): `d(\hat x, \psi(\pi(\hat x)))` vanishes identically
   (`erratum_defintrlipnuova_counterexample`).
2. Section 2.6 Observation 1 (line 742): for a `k`-Lipschitz quotient `π`, `infDist` to a fiber
   scales by `k ^ 2` rather than `k` (`erratum_obs1_infDist_counterexample`,
   `erratum_obs1_infDist_counterexample_metric`).
3. `\label{thm3}` part `(ii)` proof `\eqref{int}` and line 1048 (lines 1015–1054): the literal
   formula `2 * (τ x - τ x₀) - α * δ x` can be strictly positive at `xbar₀ ∈ Set.range φ`, and
   omitting `k_ρ` in line 1048 breaks cone membership (`erratum_thm3_int_counterexample`,
   `erratum_thm3_missing_krho_counterexample`,
   `erratum_thm3_missing_krho_single_k_counterexample`).
4. `\label{propEQUIVprop.0}` (lines 1790–1796): in `HeisenbergGroupN 1 = N ⋊ H` with `N` proper
   and `π_H` `1`-Lipschitz, an intrinsically `2`-Lipschitz section of `π_N` need not be Lipschitz
   (`erratum_propEQUIVprop0_counterexample`).
5. `\label{corol8.8}` (lines 1885–1900): in `Multiplicative (EuclideanSpace ℝ (Fin 2))`, cone
   disjointness for all `Lhat ≥ (L + 1) * k` does not imply `IsFSSCIntrinsicallyLipschitzAt` with
   constant `L` (`erratum_corol8_8_counterexample`).
-/

public section

namespace Papers.arxiv_2205_02086

open Filter Function Metric Set Topology
open scoped ENNReal NNReal

/-! ### Erratum 1: Literal Display `\label{defintrlipnuova}` -/

section Erratum1

private lemma withLp_fst_dist_le
    (p q : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :
    dist p.fst q.fst ≤ dist p q := by
  rw [WithLp.prod_dist_eq_of_L2]
  exact (Real.sqrt_sq dist_nonneg).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

/-- Counterexample to `\label{defintrlipnuova}` (`2023_10_02-DD_LD.tex:575`): on
`WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))` with projection `π = fst`,
`ψ y = (y, 0)` is intrinsically `1`-Lipschitz and `φ y = (y, y)` is intrinsically `2`-Lipschitz
(and `2`-Lipschitz relative to `ψ` at `(0, 0)`), yet the literal display
`dist x (ψ (π x)) ≤ L * dist (φ 0) (ψ (π (φ 0)))` fails for every `L : ℝ`. -/
theorem erratum_defintrlipnuova_counterexample :
    let X := WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    let π : X → EuclideanSpace ℝ (Fin 1) := fun p ↦ (WithLp.equiv 2 _ p).1
    let ψ : EuclideanSpace ℝ (Fin 1) → X := fun y ↦ WithLp.toLp 2 (y, 0)
    let φ : EuclideanSpace ℝ (Fin 1) → X := fun y ↦ WithLp.toLp 2 (y, y)
    IsOpenQuotientMap π ∧ IsIntrinsicallyLipschitz π ψ 1 ∧ IsIntrinsicallyLipschitz π φ 2 ∧
      IsIntrinsicallyLipschitzWrt π φ ψ (φ 0) 2 ∧ φ 0 = ψ 0 ∧
      ∀ L : ℝ, ¬ (∀ x ∈ Set.range φ, dist x (ψ (π x)) ≤ L * dist (φ 0) (ψ (π (φ 0)))) := by
  intro X π ψ φ
  have hπ_open : IsOpenQuotientMap π := (baby_example 1 1 (fun _ ↦ 0)).1
  have hdist_ψ : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin 1), dist (ψ y₁) (ψ y₂) = dist y₁ y₂ := by
    intro y₁ y₂; rw [WithLp.prod_dist_eq_of_L2]
    change Real.sqrt (dist y₁ y₂ ^ 2 + dist (0 : EuclideanSpace ℝ (Fin 1)) 0 ^ 2) = dist y₁ y₂
    rw [dist_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq dist_nonneg]
  have hdist_φ : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin 1), dist (φ y₁) (φ y₂) ≤ 2 * dist y₁ y₂ := by
    intro y₁ y₂; rw [WithLp.prod_dist_eq_of_L2]
    change Real.sqrt (dist y₁ y₂ ^ 2 + dist y₁ y₂ ^ 2) ≤ 2 * dist y₁ y₂
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (dist y₁ y₂)]⟩
  have hle_inf : ∀ (s : EuclideanSpace ℝ (Fin 1) → X) (y₁ y₂ : EuclideanSpace ℝ (Fin 1)),
      LeftInverse π s → dist y₁ y₂ ≤ infDist (s y₁) (π ⁻¹' {y₂}) := fun s y₁ y₂ hs ↦
    (le_infDist ⟨s y₂, hs y₂⟩).mpr fun z hz ↦ by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hz
      have hfst₁ : (s y₁).fst = y₁ := hs y₁
      have hfst₂ : z.fst = y₂ := hz
      simpa only [hfst₁, hfst₂] using withLp_fst_dist_le (s y₁) z
  have hψ_ils : IsIntrinsicallyLipschitz π ψ 1 := isIntrinsicallyLipschitz_iff.mpr
    ⟨fun _ ↦ rfl, le_rfl, fun y₁ y₂ ↦ by rw [hdist_ψ, one_mul]; exact hle_inf ψ y₁ y₂ fun _ ↦ rfl⟩
  have hφ_ils : IsIntrinsicallyLipschitz π φ 2 := isIntrinsicallyLipschitz_iff.mpr
    ⟨fun _ ↦ rfl, by norm_num, fun y₁ y₂ ↦
      (hdist_φ y₁ y₂).trans
        (mul_le_mul_of_nonneg_left (hle_inf φ y₁ y₂ fun _ ↦ rfl) (by norm_num))⟩
  have hφ_wrt : IsIntrinsicallyLipschitzWrt π φ ψ (φ 0) 2 := by
    rw [isIntrinsicallyLipschitzWrt_iff_mem_range]
    refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, by norm_num, 0, rfl, rfl, fun y ↦ ?_⟩
    have hd : dist (φ y) (ψ y) = dist y 0 := by
      rw [WithLp.prod_dist_eq_of_L2]
      change Real.sqrt (dist y y ^ 2 + dist y 0 ^ 2) = dist y 0
      rw [dist_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq dist_nonneg]
    rw [hd, hdist_ψ 0 y, dist_comm 0 y]
    linarith [dist_nonneg (x := y) (y := (0 : EuclideanSpace ℝ (Fin 1)))]
  have hneg : ∀ L : ℝ,
      ¬ (∀ x ∈ Set.range φ, dist x (ψ (π x)) ≤ L * dist (φ 0) (ψ (π (φ 0)))) := by
    intro L hL
    let e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have hbound := hL (φ e₁) ⟨e₁, rfl⟩
    have hlhs : dist (φ e₁) (ψ (π (φ e₁))) = 1 := by
      rw [WithLp.prod_dist_eq_of_L2]
      change Real.sqrt (dist e₁ e₁ ^ 2 + dist e₁ 0 ^ 2) = 1
      simp only [dist_self, zero_pow two_ne_zero, zero_add, dist_zero_right, e₁, PiLp.norm_single,
        Real.norm_eq_abs, abs_one, one_pow, Real.sqrt_one]
    have hrhs : dist (φ 0) (ψ (π (φ 0))) = 0 := by rw [show ψ (π (φ 0)) = φ 0 by rfl, dist_self]
    rw [hlhs, hrhs, mul_zero] at hbound; linarith
  exact ⟨hπ_open, hψ_ils, hφ_ils, hφ_wrt, rfl, hneg⟩

end Erratum1

/-! ### Erratum 2: Observation 1 of Section 2.6 (`k` vs. `k ^ 2`) -/

section Erratum2

/-- Counterexample to Section 2.6 Observation 1 (`2023_10_02-DD_LD.tex:742`): a `k`-Lipschitz
quotient `π : X → Y` need not satisfy `infDist g₁ (π ⁻¹' {π g₂}) ≤ k * setInfDist` (at `k = 2`),
since the sharp inequality requires `k ^ 2`. -/
theorem erratum_obs1_infDist_counterexample :
    ¬ (∀ {X Y : Type} [PseudoMetricSpace X] [PseudoMetricSpace Y] (k : ℝ≥0) (π : X → Y),
      IsLipschitzQuotientWith k π → ∀ g₁ g₂ : X,
        infDist g₁ (π ⁻¹' {π g₂}) ≤
          (k : ℝ) * Metric.setInfDist (π ⁻¹' {π g₁}) (π ⁻¹' {π g₂})) := by
  intro h; obtain ⟨π, hπ, g₁, g₂, _, hlt⟩ := isLipschitzQuotientWith_infDist_sq_sharp
  exact hlt.not_ge (h 2 π hπ g₁ g₂)

/-- Metric-space strengthening of `erratum_obs1_infDist_counterexample` (at `k = 2`). -/
theorem erratum_obs1_infDist_counterexample_metric :
    ¬ (∀ {X Y : Type} [MetricSpace X] [MetricSpace Y] (k : ℝ≥0) (π : X → Y),
      IsLipschitzQuotientWith k π → ∀ g₁ g₂ : X,
        infDist g₁ (π ⁻¹' {π g₂}) ≤
          (k : ℝ) * Metric.setInfDist (π ⁻¹' {π g₁}) (π ⁻¹' {π g₂})) := by
  intro h; obtain ⟨π, hπ, g₁, g₂, _, hlt⟩ := isLipschitzQuotientWith_infDist_sq_sharp
  exact hlt.not_ge (h 2 π hπ g₁ g₂)

end Erratum2

/-! ### Erratum 3: Proof of `\label{thm3}` Part `(ii)` (`\eqref{int}` and Missing `k_ρ`) -/

section Erratum3

private lemma isOpenQuotientMap_prod_fst : IsOpenQuotientMap (Prod.fst : ℝ × ℝ → ℝ) :=
  ⟨fun y ↦ ⟨(y, 0), rfl⟩, continuous_fst, isOpenMap_fst⟩

private lemma isBiLipschitzOnFibers_prod_fst_snd :
    IsBiLipschitzOnFibers (Prod.fst : ℝ × ℝ → ℝ) Prod.snd 1 := by
  rw [isBiLipschitzOnFibers_iff]
  refine ⟨le_rfl, fun y ↦ ⟨fun z ↦ ⟨⟨(y, z), rfl⟩, rfl⟩, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hx₁ hx₂
  rw [Prod.dist_eq, hx₁, hx₂, dist_self, max_eq_right dist_nonneg, inv_one, one_mul]
  exact ⟨le_rfl, le_rfl⟩

private lemma isIntrinsicallyLipschitz_prod_const (τ₀ : ℝ) :
    IsIntrinsicallyLipschitz (Prod.fst : ℝ × ℝ → ℝ) (fun y : ℝ ↦ (y, τ₀)) 1 := by
  refine isIntrinsicallyLipschitz_iff.mpr ⟨fun _ ↦ rfl, le_rfl, fun y₁ y₂ ↦ ?_⟩
  rw [one_mul]; refine (le_infDist ⟨(y₂, τ₀), rfl⟩).mpr fun z hz ↦ ?_
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hz
  rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, ← hz]; exact le_max_left _ _

private lemma isIntrinsicallyLipschitz_prod_diag :
    IsIntrinsicallyLipschitz (Prod.fst : ℝ × ℝ → ℝ) (fun y : ℝ ↦ (y, y)) 1 := by
  refine isIntrinsicallyLipschitz_iff.mpr ⟨fun _ ↦ rfl, le_rfl, fun y₁ y₂ ↦ ?_⟩
  rw [one_mul]; refine (le_infDist ⟨(y₂, y₂), rfl⟩).mpr fun z hz ↦ ?_
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hz
  rw [Prod.dist_eq, Prod.dist_eq, max_self, ← hz]; exact le_max_left _ _

private lemma prod_dist_fst_lipschitz (c : ℝ) (z₀ x₁ x₂ : ℝ × ℝ) :
    |dist z₀ (x₁.1, c) - dist z₀ (x₂.1, c)| ≤ dist x₁ x₂ := by
  rw [dist_comm z₀ (x₁.1, c), dist_comm z₀ (x₂.1, c)]
  refine (abs_dist_sub_le (x₁.1, c) (x₂.1, c) z₀).trans ?_
  rw [Prod.dist_eq, Prod.dist_eq, dist_self]
  exact max_le (le_max_left _ _) (le_trans dist_nonneg (le_max_left _ _))

/-- Counterexample to `\eqref{int}` and line 1052 (`2023_10_02-DD_LD.tex:1015–1054`): on the
geodesic metric space `ℝ × ℝ` (`ℓ_∞` metric) with `π = Prod.fst`, `τ = Prod.snd`,
`φ_level τ₀ y = (y, τ₀)`, `φ y = (y, y)`, and `k = L = 1`, all hypotheses of `\label{thm3}`
part `(ii)` hold (`ρ = dist`), yet at `x₀ = (0, 0)` and `xbar₀ = (1, 1)` we have
`|τ xbar₀ - τ x₀| = 1 ≤ δ xbar₀` and `extensionAtom τ δ (τ x₀) 1 xbar₀ = 1 > 0`. -/
theorem erratum_thm3_int_counterexample :
    let X := ℝ × ℝ; let π : X → ℝ := Prod.fst; let τ : X → ℝ := Prod.snd
    let φ_level : ℝ → ℝ → X := fun τ₀ y ↦ (y, τ₀); let φ : ℝ → X := fun y ↦ (y, y)
    let x₀ : X := (0, 0); let xbar₀ : X := (1, 1)
    let δ : X → ℝ := fun x ↦ dist x₀ (φ_level (τ x₀) (π x))
    TauCeti.IsGeodesicSpace X ∧ IsOpenQuotientMap π ∧
      (∀ x₁ x₂ : X, |τ x₁ - τ x₂| ≤ 1 * dist x₁ x₂) ∧ IsBiLipschitzOnFibers π τ 1 ∧
      (∀ τ₀ : ℝ,
        IsIntrinsicallyLipschitz π (φ_level τ₀) 1 ∧ Set.range (φ_level τ₀) = τ ⁻¹' {τ₀}) ∧
      (∀ (τ₀ : ℝ) (z₀ : X), τ z₀ = τ₀ → ∀ x₁ x₂ : X,
        |dist z₀ (φ_level τ₀ (π x₁)) - dist z₀ (φ_level τ₀ (π x₂))| ≤ 1 * dist x₁ x₂) ∧
      IsIntrinsicallyLipschitz π φ 1 ∧ x₀ ∈ Set.range φ ∧ xbar₀ ∈ Set.range φ ∧
      |τ xbar₀ - τ x₀| ≤ (1 * 1) * δ xbar₀ ∧ 2 * (τ xbar₀ - τ x₀) - (1 * 1) * δ xbar₀ = 1 ∧
      0 < extensionAtom τ δ (τ x₀) (1 * 1) xbar₀ := by
  intro X π τ φ_level φ x₀ xbar₀ δ
  have hτ_lip : ∀ x₁ x₂ : X, |τ x₁ - τ x₂| ≤ 1 * dist x₁ x₂ := fun x₁ x₂ ↦ by
    rw [one_mul, ← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
  have hlevel : ∀ τ₀ : ℝ, IsIntrinsicallyLipschitz π (φ_level τ₀) 1 ∧
      Set.range (φ_level τ₀) = τ ⁻¹' {τ₀} := fun τ₀ ↦
    ⟨isIntrinsicallyLipschitz_prod_const τ₀, Set.ext fun ⟨y, z⟩ ↦
      ⟨fun ⟨y', hy'⟩ ↦ (Prod.ext_iff.mp hy').2.symm, fun hz ↦ ⟨y, Prod.ext rfl hz.symm⟩⟩⟩
  have hδ_val : δ xbar₀ = 1 := by
    change dist (0 : ℝ × ℝ) (1, 0) = 1; rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; norm_num
  have hcone : |τ xbar₀ - τ x₀| ≤ (1 * 1) * δ xbar₀ := by rw [hδ_val]; norm_num [τ, x₀, xbar₀]
  have heval : 2 * (τ xbar₀ - τ x₀) - (1 * 1) * δ xbar₀ = 1 := by
    rw [hδ_val]; norm_num [τ, x₀, xbar₀]
  have hatom : 0 < extensionAtom τ δ (τ x₀) (1 * 1) xbar₀ := by
    rw [extensionAtom_of_abs_le hcone, heval]; exact zero_lt_one
  exact ⟨inferInstance, isOpenQuotientMap_prod_fst, hτ_lip, isBiLipschitzOnFibers_prod_fst_snd,
    hlevel, fun τ₀ z₀ _ x₁ x₂ ↦ (prod_dist_fst_lipschitz τ₀ z₀ x₁ x₂).trans_eq (one_mul _).symm,
    isIntrinsicallyLipschitz_prod_diag, ⟨0, rfl⟩, ⟨1, rfl⟩, hcone, heval, hatom⟩

/-- Counterexample to the omitted `k_ρ` factor in line 1048 (`2023_10_02-DD_LD.tex:1048`): on
`ℝ × ℝ` with `k = 1`, `L = 1`, `k_ρ = 2`, and `ρ x y = (1 / 2) * dist x y`, every hypothesis of
`exists_extension_levelSet_of_cone` holds, yet
`1 * 1 * ρ x₀ (φ_level (τ x₀) (π xbar₀)) = 1 / 2 < 1 = |τ xbar₀ - τ x₀|`. -/
theorem erratum_thm3_missing_krho_counterexample :
    let X := ℝ × ℝ; let π : X → ℝ := Prod.fst; let τ : X → ℝ := Prod.snd
    let φ_level : ℝ → ℝ → X := fun τ₀ y ↦ (y, τ₀); let φ : ℝ → X := fun y ↦ (y, y)
    let ρ : X → X → ℝ := fun x y ↦ (1 / 2) * dist x y
    let x₀ : X := (0, 0); let xbar₀ : X := (1, 1)
    (∀ x y : X, (2 : ℝ)⁻¹ * dist x y ≤ ρ x y ∧ ρ x y ≤ 2 * dist x y) ∧
      (∀ x₁ x₂ : X, |τ x₁ - τ x₂| ≤ 1 * dist x₁ x₂) ∧ IsBiLipschitzOnFibers π τ 1 ∧
      (∀ τ₀ : ℝ, IsIntrinsicallyLipschitz π (φ_level τ₀) 1) ∧
      (∀ (τ₀ : ℝ) (z₀ x₁ x₂ : X),
        |ρ z₀ (φ_level τ₀ (π x₁)) - ρ z₀ (φ_level τ₀ (π x₂))| ≤ 1 * dist x₁ x₂) ∧
      IsIntrinsicallyLipschitz π φ 1 ∧
      (1 * 1) * ρ x₀ (φ_level (τ x₀) (π xbar₀)) < |τ xbar₀ - τ x₀| := by
  intro X π τ φ_level φ ρ x₀ xbar₀
  refine ⟨fun x y ↦ ⟨by dsimp [ρ]; nlinarith [dist_nonneg (x := x) (y := y)],
      by dsimp [ρ]; nlinarith [dist_nonneg (x := x) (y := y)]⟩,
    fun x₁ x₂ ↦ by rw [one_mul, ← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _,
    isBiLipschitzOnFibers_prod_fst_snd, isIntrinsicallyLipschitz_prod_const, fun τ₀ z₀ x₁ x₂ ↦ ?_,
    isIntrinsicallyLipschitz_prod_diag, ?_⟩
  · dsimp [ρ]; rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), one_mul]
    linarith [prod_dist_fst_lipschitz τ₀ z₀ x₁ x₂, dist_nonneg (x := x₁) (y := x₂)]
  · have hρ_val : ρ x₀ (φ_level (τ x₀) (π xbar₀)) = 1 / 2 := by
      dsimp [ρ, φ_level, τ, π, x₀, xbar₀]; rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; norm_num
    rw [hρ_val]; norm_num [τ, x₀, xbar₀]

/-- Single-constant (`k = 2`, `L = 1`) variant of `erratum_thm3_missing_krho_counterexample` for
Theorem `\label{thm3}` part `(ii)`, using `τ(y, z) = 2 * z` and `ρ = (1 / 2) * dist`. -/
theorem erratum_thm3_missing_krho_single_k_counterexample :
    let X := ℝ × ℝ; let π : X → ℝ := Prod.fst; let τ : X → ℝ := fun p ↦ 2 * p.2
    let φ_level : ℝ → ℝ → X := fun τ₀ y ↦ (y, τ₀ / 2); let φ : ℝ → X := fun y ↦ (y, y)
    let ρ : X → X → ℝ := fun x y ↦ (1 / 2) * dist x y
    let x₀ : X := (0, 0); let xbar₀ : X := (1, 1)
    (∀ x y : X, (2 : ℝ)⁻¹ * dist x y ≤ ρ x y ∧ ρ x y ≤ 2 * dist x y) ∧
      (∀ x₁ x₂ : X, |τ x₁ - τ x₂| ≤ 2 * dist x₁ x₂) ∧ IsBiLipschitzOnFibers π τ 2 ∧
      (∀ τ₀ : ℝ,
        IsIntrinsicallyLipschitz π (φ_level τ₀) 2 ∧ Set.range (φ_level τ₀) = τ ⁻¹' {τ₀}) ∧
      (∀ (τ₀ : ℝ) (z₀ x₁ x₂ : X),
        |ρ z₀ (φ_level τ₀ (π x₁)) - ρ z₀ (φ_level τ₀ (π x₂))| ≤ 2 * dist x₁ x₂) ∧
      IsIntrinsicallyLipschitz π φ 1 ∧
      (2 * 1) * ρ x₀ (φ_level (τ x₀) (π xbar₀)) < |τ xbar₀ - τ x₀| := by
  intro X π τ φ_level φ ρ x₀ xbar₀
  refine ⟨fun x y ↦ ⟨by dsimp [ρ]; nlinarith [dist_nonneg (x := x) (y := y)],
      by dsimp [ρ]; nlinarith [dist_nonneg (x := x) (y := y)]⟩, ?_, ?_, ?_, ?_,
    isIntrinsicallyLipschitz_prod_diag, ?_⟩
  · intro x₁ x₂; dsimp [τ]
    rw [← mul_sub, abs_mul, abs_of_nonneg zero_le_two, ← Real.dist_eq, Prod.dist_eq]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two
  · rw [isBiLipschitzOnFibers_iff]
    refine ⟨by norm_num, fun y ↦ ⟨fun z ↦ ⟨⟨(y, z / 2), rfl⟩, by dsimp [τ]; ring⟩,
      fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx₁ hx₂; dsimp [π] at hx₁ hx₂
    rw [Prod.dist_eq, hx₁, hx₂, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
    have hτdist : dist (τ x₁) (τ x₂) = 2 * |x₁.2 - x₂.2| := by
      dsimp [τ]; rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg zero_le_two]
    rw [hτdist]; exact ⟨by nlinarith [abs_nonneg (x₁.2 - x₂.2)], le_rfl⟩
  · intro τ₀
    refine ⟨(isIntrinsicallyLipschitz_prod_const (τ₀ / 2)).mono (by norm_num), ?_⟩
    ext ⟨y, z⟩; constructor
    · rintro ⟨y', hy'⟩; rw [Prod.ext_iff] at hy'
      rw [Set.mem_preimage, Set.mem_singleton_iff]; dsimp [φ_level, τ] at hy' ⊢; linarith [hy'.2]
    · intro hz; rw [Set.mem_preimage, Set.mem_singleton_iff] at hz; dsimp [τ] at hz
      refine ⟨y, Prod.ext rfl ?_⟩; dsimp [φ_level]; linarith
  · intro τ₀ z₀ x₁ x₂; dsimp [ρ]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [prod_dist_fst_lipschitz (τ₀ / 2) z₀ x₁ x₂, dist_nonneg (x := x₁) (y := x₂)]
  · have hρ_val : ρ x₀ (φ_level (τ x₀) (π xbar₀)) = 1 / 2 := by
      dsimp [ρ, φ_level, τ, π, x₀, xbar₀]; rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; norm_num
    rw [hρ_val]; norm_num [τ, x₀, xbar₀]

end Erratum3

/-! ### Erratum 4: Swapped Roles of `N` and `H` in `\label{propEQUIVprop.0}` -/

section Erratum4

/-- Complementary horizontal subgroup `H = {g ∈ HeisenbergGroupN 1 | g.y 0 = 0 ∧ g.τ = 0}`. -/
def heisenbergOneHoriz : Subgroup (HeisenbergGroupN 1) where
  carrier := {g : HeisenbergGroupN 1 | g.y 0 = 0 ∧ g.τ = 0}
  mul_mem' {a b} ha hb := by
    change a.y 0 = 0 ∧ a.τ = 0 at ha; change b.y 0 = 0 ∧ b.τ = 0 at hb
    refine ⟨by simp [ha.1, hb.1], ?_⟩
    change a.τ + b.τ + 2 * (inner ℝ a.x b.y - inner ℝ b.x a.y) = 0
    have hya : a.y = 0 := by ext i; fin_cases i; exact ha.1
    have hyb : b.y = 0 := by ext i; fin_cases i; exact hb.1
    simp [ha.2, hb.2, hya, hyb]
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' {a} ha := by change a.y 0 = 0 ∧ a.τ = 0 at ha; exact ⟨by simp [ha.1], by simp [ha.2]⟩

/-- Membership characterization for `heisenbergOneHoriz`. -/
@[simp, grind =]
theorem mem_heisenbergOneHoriz_iff {g : HeisenbergGroupN 1} :
    g ∈ heisenbergOneHoriz ↔ g.y 0 = 0 ∧ g.τ = 0 := Iff.rfl

private lemma heisenbergOne_inner_eq (u v : EuclideanSpace ℝ (Fin 1)) :
    inner ℝ u v = u 0 * v 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]; simp [mul_comm]

/-- `heisenbergOneNormal` is closed in `HeisenbergGroupN 1`. -/
theorem isClosed_heisenbergOneNormal :
    IsClosed (heisenbergOneNormal : Set (HeisenbergGroupN 1)) := by
  have hset : (heisenbergOneNormal : Set (HeisenbergGroupN 1)) =
      (fun g : HeisenbergGroupN 1 ↦ g.x 0) ⁻¹' {0} := by
    ext g; simp
  rw [hset]
  exact isClosed_singleton.preimage <| LipschitzWith.continuous <|
    LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, HeisenbergGroupN.dist_eq]
      exact (by
        simpa [sub_eq_add_neg, add_comm] using PiLp.norm_apply_le (b⁻¹ * a).x (0 : Fin 1) :
        |a.x 0 - b.x 0| ≤ ‖(b⁻¹ * a).x‖).trans (HeisenbergGroupN.norm_x_le_koranyiNorm _)

/-- `heisenbergOneNormal` is boundedly compact (`ProperSpace`). -/
theorem properSpace_heisenbergOneNormal : ProperSpace heisenbergOneNormal :=
  ProperSpace.of_isClosed isClosed_heisenbergOneNormal

private lemma heisenbergOne_factor_eq (g : HeisenbergGroupN 1) :
    g = ⟨0, g.y, g.τ + 2 * g.x 0 * g.y 0⟩ * ⟨EuclideanSpace.single 0 (g.x 0), 0, 0⟩ := by
  ext i
  · fin_cases i; simp
  · fin_cases i; simp
  · simp only [HeisenbergGroupN.mul_τ, heisenbergOne_inner_eq, PiLp.zero_apply,
      PiLp.single_apply, ↓reduceIte]; ring

/-- `HeisenbergGroupN 1` splits as `heisenbergOneNormal · heisenbergOneHoriz`. -/
theorem isGroupSplitting_heisenbergOne :
    IsGroupSplitting heisenbergOneNormal heisenbergOneHoriz := by
  rw [isGroupSplitting_iff]
  refine ⟨fun g ↦ ⟨_, mem_heisenbergOneNormal_iff.mpr rfl, _, ⟨rfl, rfl⟩,
    heisenbergOne_factor_eq g⟩, ?_⟩
  rw [eq_bot_iff]; rintro g ⟨hn, hh⟩; rw [Subgroup.mem_bot]
  change g ∈ heisenbergOneNormal at hn; change g ∈ heisenbergOneHoriz at hh
  rw [mem_heisenbergOneNormal_iff] at hn; rw [mem_heisenbergOneHoriz_iff] at hh
  ext i
  · fin_cases i; simp [hn]
  · fin_cases i; simp [hh.1]
  · simp [hh.2]

private lemma heisenbergOne_koranyi_conj_le {u h : HeisenbergGroupN 1}
    (hu : u ∈ heisenbergOneNormal) (hh : h ∈ heisenbergOneHoriz) :
    let h₀ : HeisenbergGroupN 1 := ⟨EuclideanSpace.single 0 1, 0, 0⟩
    HeisenbergGroupN.koranyiNorm (h₀⁻¹ * u * h₀) ≤
      2 * HeisenbergGroupN.koranyiNorm (h₀⁻¹ * u * h) := by
  intro h₀
  rw [mem_heisenbergOneNormal_iff] at hu; rw [mem_heisenbergOneHoriz_iff] at hh
  set a : ℝ := u.y 0; set b : ℝ := u.τ; set s : ℝ := h.x 0
  have hnorm_x : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ ^ 2 = v 0 ^ 2 := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  have hp4_h : HeisenbergGroupN.koranyiNorm (h₀⁻¹ * u * h) ^ 4 =
      ((s - 1) ^ 2 + a ^ 2) ^ 2 + (b - 2 * (1 + s) * a) ^ 2 := by
    rw [HeisenbergGroupN.koranyiNorm_pow_four, hnorm_x, hnorm_x]
    have hx : (h₀⁻¹ * u * h).x 0 = s - 1 := by simp [h₀, s, hu]; ring
    have hy : (h₀⁻¹ * u * h).y 0 = a := by simp [h₀, a, hh.1]
    have hτ : (h₀⁻¹ * u * h).τ = b - 2 * (1 + s) * a := by
      simp only [HeisenbergGroupN.mul_τ, HeisenbergGroupN.mul_x, HeisenbergGroupN.mul_y,
        HeisenbergGroupN.inv_x, HeisenbergGroupN.inv_y, HeisenbergGroupN.inv_τ,
        heisenbergOne_inner_eq, PiLp.add_apply, PiLp.neg_apply, PiLp.zero_apply,
        PiLp.single_apply, ↓reduceIte, h₀, hu, hh.1, hh.2, a, b, s]; ring
    rw [hx, hy, hτ]
  have hp4_h0 : HeisenbergGroupN.koranyiNorm (h₀⁻¹ * u * h₀) ^ 4 = a ^ 4 + (b - 4 * a) ^ 2 := by
    rw [HeisenbergGroupN.koranyiNorm_pow_four, hnorm_x, hnorm_x]
    have hx : (h₀⁻¹ * u * h₀).x 0 = 0 := by simp [h₀, hu]
    have hy : (h₀⁻¹ * u * h₀).y 0 = a := by simp [h₀, a]
    have hτ : (h₀⁻¹ * u * h₀).τ = b - 4 * a := by
      simp only [HeisenbergGroupN.mul_τ, HeisenbergGroupN.mul_x, HeisenbergGroupN.mul_y,
        HeisenbergGroupN.inv_x, HeisenbergGroupN.inv_y, HeisenbergGroupN.inv_τ,
        heisenbergOne_inner_eq, PiLp.add_apply, PiLp.neg_apply, PiLp.zero_apply,
        PiLp.single_apply, ↓reduceIte, h₀, hu, a, b]; ring
    rw [hx, hy, hτ]; ring
  have hident : b - 4 * a = (b - 2 * (1 + s) * a) + 2 * (s - 1) * a := by ring
  have hpow4 : HeisenbergGroupN.koranyiNorm (h₀⁻¹ * u * h₀) ^ 4 ≤
      (2 * HeisenbergGroupN.koranyiNorm (h₀⁻¹ * u * h)) ^ 4 := by
    rw [hp4_h0, show (2 * HeisenbergGroupN.koranyiNorm (h₀⁻¹ * u * h)) ^ 4 =
        16 * HeisenbergGroupN.koranyiNorm (h₀⁻¹ * u * h) ^ 4 by ring, hp4_h]
    have hX : a ^ 4 ≤ ((s - 1) ^ 2 + a ^ 2) ^ 2 := by nlinarith [sq_nonneg (s - 1), sq_nonneg a]
    have hcross : (2 * (s - 1) * a) ^ 2 ≤ ((s - 1) ^ 2 + a ^ 2) ^ 2 := by
      nlinarith [sq_nonneg ((s - 1) ^ 2 - a ^ 2)]
    have htau : (b - 4 * a) ^ 2 ≤
        2 * (b - 2 * (1 + s) * a) ^ 2 + 2 * (2 * (s - 1) * a) ^ 2 := by
      rw [hident]; nlinarith [sq_nonneg ((b - 2 * (1 + s) * a) - 2 * (s - 1) * a)]
    linarith [sq_nonneg ((s - 1) ^ 2 + a ^ 2), sq_nonneg (b - 2 * (1 + s) * a)]
  exact le_of_pow_le_pow_left₀ (n := 4) (by norm_num)
    (mul_nonneg zero_le_two (HeisenbergGroupN.koranyiNorm_nonneg _)) hpow4

/-- Counterexample to `\label{propEQUIVprop.0}` (`2023_10_02-DD_LD.tex:1790–1796`): in
`HeisenbergGroupN 1` splitting as `heisenbergOneNormal ⋊ heisenbergOneHoriz` with
`heisenbergOneNormal` normal and `ProperSpace`, `splitProjRight` is `1`-Lipschitz, and the
right-translated section `ψ n = (n : G) * h₀` of `π_N = splitProjLeftSub` is intrinsically
`2`-Lipschitz, yet `ψ` is not Lipschitz (nor bi-Lipschitz). -/
theorem erratum_propEQUIVprop0_counterexample :
    let hsplit := isGroupSplitting_heisenbergOne
    let h₀ : HeisenbergGroupN 1 := ⟨EuclideanSpace.single 0 1, 0, 0⟩
    let ψ : heisenbergOneNormal → HeisenbergGroupN 1 := fun n ↦ (n : HeisenbergGroupN 1) * h₀
    heisenbergOneNormal.Normal ∧ ProperSpace heisenbergOneNormal ∧ h₀ ∈ heisenbergOneHoriz ∧
      LipschitzWith 1 (splitProjRightSub hsplit) ∧
      (∀ g p : HeisenbergGroupN 1,
        dist (splitProjRight hsplit g) (splitProjRight hsplit p) ≤ 1 * dist g p) ∧
      IsIntrinsicallyLipschitz (splitProjLeftSub hsplit) ψ 2 ∧
      (¬ ∃ C : ℝ, ∀ n₁ n₂ : heisenbergOneNormal, dist (ψ n₁) (ψ n₂) ≤ C * dist n₁ n₂) ∧
      (¬ ∃ K₁ K₂ : ℝ≥0, BiLipschitzWith K₁ K₂ ψ) := by
  intro hsplit h₀ ψ
  have hh₀ : h₀ ∈ heisenbergOneHoriz := ⟨rfl, rfl⟩
  have hR_eq : ∀ g, splitProjRight hsplit g = ⟨EuclideanSpace.single 0 (g.x 0), 0, 0⟩ := fun g ↦
    (splitProj_unique hsplit (mem_heisenbergOneNormal_iff.mpr rfl) ⟨rfl, rfl⟩
      (heisenbergOne_factor_eq g)).2
  have hπH_lip : ∀ g p : HeisenbergGroupN 1,
      dist (splitProjRight hsplit g) (splitProjRight hsplit p) ≤ 1 * dist g p := fun g p ↦ by
    rw [hR_eq g, hR_eq p, HeisenbergGroupN.dist_eq, HeisenbergGroupN.dist_eq, one_mul]
    let d := (⟨EuclideanSpace.single 0 (p.x 0), 0, 0⟩⁻¹ *
      ⟨EuclideanSpace.single 0 (g.x 0), 0, 0⟩ : HeisenbergGroupN 1)
    have hx_eq : ‖d.x‖ = ‖(p⁻¹ * g).x‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_one, Fin.sum_univ_one]
      simp [d]
    have hzero : HeisenbergGroupN.koranyiNorm d = ‖d.x‖ := by
      rw [HeisenbergGroupN.koranyiNorm_def, show d.y = 0 by simp [d],
        show d.τ = 0 by simp [d, HeisenbergGroupN.mul_τ], norm_zero, zero_pow two_ne_zero,
        add_zero, add_zero, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    rw [hzero, hx_eq]; exact HeisenbergGroupN.norm_x_le_koranyiNorm _
  have hπH_sub_lip : LipschitzWith 1 (splitProjRightSub hsplit) :=
    LipschitzWith.of_dist_le_mul fun g p ↦ by
      simpa only [NNReal.coe_one, Subtype.dist_eq, coe_splitProjRightSub] using hπH_lip g p
  have hψ_ils : IsIntrinsicallyLipschitz (splitProjLeftSub hsplit) ψ 2 := by
    refine isIntrinsicallyLipschitz_iff.mpr ⟨fun n ↦ Subtype.ext
        (by rw [coe_splitProjLeftSub]; exact (splitProj_unique hsplit n.2 hh₀ rfl).1),
      by norm_num, fun n₁ n₂ ↦ ?_⟩
    rw [preimage_splitProjLeftSub_singleton]
    have hne : (((n₂ : HeisenbergGroupN 1) * ·) '' (heisenbergOneHoriz : Set _)).Nonempty :=
      ⟨(n₂ : HeisenbergGroupN 1), 1, heisenbergOneHoriz.one_mem, mul_one _⟩
    rw [← div_le_iff₀' zero_lt_two, le_infDist hne]
    rintro _ ⟨h, hh, rfl⟩
    rw [div_le_iff₀' zero_lt_two]
    have hd1 : dist (ψ n₁) (ψ n₂) =
        HeisenbergGroupN.koranyiNorm
          (h₀⁻¹ * ((n₁ : HeisenbergGroupN 1)⁻¹ * (n₂ : HeisenbergGroupN 1)) * h₀) := by
      rw [dist_comm, HeisenbergGroupN.dist_eq]; congr 1; simp only [ψ]; group
    have hd2 : dist (ψ n₁) ((n₂ : HeisenbergGroupN 1) * h) =
        HeisenbergGroupN.koranyiNorm
          (h₀⁻¹ * ((n₁ : HeisenbergGroupN 1)⁻¹ * (n₂ : HeisenbergGroupN 1)) * h) := by
      rw [dist_comm, HeisenbergGroupN.dist_eq]; congr 1; simp only [ψ]; group
    rw [hd1, hd2]
    exact heisenbergOne_koranyi_conj_le
      (heisenbergOneNormal.mul_mem (heisenbergOneNormal.inv_mem n₁.2) n₂.2) hh
  have hnot_lip : ¬ ∃ C : ℝ, ∀ n₁ n₂ : heisenbergOneNormal,
      dist (ψ n₁) (ψ n₂) ≤ C * dist n₁ n₂ := by
    rintro ⟨C, hC⟩
    let M : ℝ := max C 1; let t : ℝ := 1 / (M + 1) ^ 2
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have ht_pos : 0 < t := by positivity
    let n₂ : heisenbergOneNormal :=
      ⟨⟨0, EuclideanSpace.single 0 t, 0⟩, mem_heisenbergOneNormal_iff.mpr rfl⟩
    have hn₂_dist : dist (1 : heisenbergOneNormal) n₂ = t := by
      rw [Subtype.dist_eq, Subgroup.coe_one, HeisenbergGroupN.dist_one_left,
        HeisenbergGroupN.koranyiNorm_def]
      have hnorm : ‖(EuclideanSpace.single (0 : Fin 1) t : EuclideanSpace ℝ (Fin 1))‖ = t := by
        rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos ht_pos]
      change Real.sqrt (Real.sqrt ((‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 +
        ‖EuclideanSpace.single (0 : Fin 1) t‖ ^ 2) ^ 2 + 0 ^ 2)) = t
      rw [hnorm, norm_zero, zero_pow two_ne_zero, zero_add, add_zero,
        Real.sqrt_sq (sq_nonneg t), Real.sqrt_sq ht_pos.le]
    have hψ_lb : 2 * Real.sqrt t ≤ dist (ψ 1) (ψ n₂) := by
      have hd : dist (ψ 1) (ψ n₂) =
          HeisenbergGroupN.koranyiNorm (h₀⁻¹ * (n₂ : HeisenbergGroupN 1) * h₀) := by
        rw [dist_comm, HeisenbergGroupN.dist_eq]; congr 1
        simp only [ψ, Subgroup.coe_one, one_mul]; group
      rw [hd]
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num)
        (HeisenbergGroupN.koranyiNorm_nonneg _) ?_
      have hp4 : HeisenbergGroupN.koranyiNorm (h₀⁻¹ * (n₂ : HeisenbergGroupN 1) * h₀) ^ 4 =
          t ^ 4 + 16 * t ^ 2 := by
        rw [HeisenbergGroupN.koranyiNorm_pow_four]
        have hx : (h₀⁻¹ * (n₂ : HeisenbergGroupN 1) * h₀).x = 0 := by
          ext i; fin_cases i; simp [h₀, n₂]
        have hy : (h₀⁻¹ * (n₂ : HeisenbergGroupN 1) * h₀).y = EuclideanSpace.single 0 t := by
          ext i; fin_cases i; simp [h₀, n₂]
        have hτ : (h₀⁻¹ * (n₂ : HeisenbergGroupN 1) * h₀).τ = -4 * t := by
          simp only [HeisenbergGroupN.mul_τ, HeisenbergGroupN.mul_x, HeisenbergGroupN.mul_y,
            HeisenbergGroupN.inv_x, HeisenbergGroupN.inv_y, HeisenbergGroupN.inv_τ,
            heisenbergOne_inner_eq, PiLp.add_apply, PiLp.neg_apply, PiLp.single_apply, ↓reduceIte,
            h₀, n₂, PiLp.zero_apply]; ring
        rw [hx, hy, hτ, norm_zero, zero_pow two_ne_zero, zero_add, PiLp.norm_single,
          Real.norm_eq_abs, sq_abs]; ring
      have hlhs : (2 * Real.sqrt t) ^ 4 = 16 * t ^ 2 := by
        rw [mul_pow, show (2 : ℝ) ^ 4 = 16 by norm_num,
          show Real.sqrt t ^ 4 = (Real.sqrt t ^ 2) ^ 2 by ring, Real.sq_sqrt ht_pos.le]
      rw [hp4, hlhs]; nlinarith [sq_nonneg (t ^ 2)]
    have hsqrt : Real.sqrt t = 1 / (M + 1) := by
      dsimp [t]; rw [one_div, Real.sqrt_inv, Real.sqrt_sq (by linarith)]; ring
    have hbad : 2 / (M + 1) ≤ M / (M + 1) ^ 2 := by
      have h1 : 2 * Real.sqrt t ≤ M * t := (hψ_lb.trans (hn₂_dist ▸ hC 1 n₂)).trans
        (mul_le_mul_of_nonneg_right (le_max_left C 1) ht_pos.le)
      rw [hsqrt] at h1; simpa only [t, mul_one_div] using h1
    have hcross := (div_le_div_iff₀ (by positivity : (0 : ℝ) < M + 1)
      (by positivity : (0 : ℝ) < (M + 1) ^ 2)).mp hbad
    nlinarith
  exact ⟨heisenbergOneNormal_normal, properSpace_heisenbergOneNormal, hh₀, hπH_sub_lip, hπH_lip,
    hψ_ils, hnot_lip, fun ⟨_, K₂, hbi⟩ ↦
      hnot_lip ⟨(K₂ : ℝ), fun n₁ n₂ ↦ (biLipschitzWith_iff_dist.mp hbi n₁ n₂).2⟩⟩

end Erratum4

/-! ### Erratum 5: Converse Constant in `\label{corol8.8}` -/

section Erratum5

private abbrev Euc2Mul := Multiplicative (EuclideanSpace ℝ (Fin 2))

/-- Horizontal subgroup `H₁ = {g ∈ Multiplicative (EuclideanSpace ℝ (Fin 2)) | g.toAdd 1 = 0}`. -/
def euclideanTwoHoriz : Subgroup (Multiplicative (EuclideanSpace ℝ (Fin 2))) where
  carrier := {g | Multiplicative.toAdd g 1 = 0}
  mul_mem' {a b} ha hb := by
    change Multiplicative.toAdd a 1 + Multiplicative.toAdd b 1 = 0
    change Multiplicative.toAdd a 1 = 0 at ha; change Multiplicative.toAdd b 1 = 0 at hb; linarith
  one_mem' := by simp
  inv_mem' {a} ha := by
    change -(Multiplicative.toAdd a 1) = 0; change Multiplicative.toAdd a 1 = 0 at ha; linarith

/-- Membership characterization for `euclideanTwoHoriz`. -/
@[simp, grind =]
theorem mem_euclideanTwoHoriz_iff {g : Multiplicative (EuclideanSpace ℝ (Fin 2))} :
    g ∈ euclideanTwoHoriz ↔ Multiplicative.toAdd g 1 = 0 := Iff.rfl

/-- Vertical subgroup `H₂ = {g ∈ Multiplicative (EuclideanSpace ℝ (Fin 2)) | g.toAdd 0 = 0}`. -/
def euclideanTwoVert : Subgroup (Multiplicative (EuclideanSpace ℝ (Fin 2))) where
  carrier := {g | Multiplicative.toAdd g 0 = 0}
  mul_mem' {a b} ha hb := by
    change Multiplicative.toAdd a 0 + Multiplicative.toAdd b 0 = 0
    change Multiplicative.toAdd a 0 = 0 at ha; change Multiplicative.toAdd b 0 = 0 at hb; linarith
  one_mem' := by simp
  inv_mem' {a} ha := by
    change -(Multiplicative.toAdd a 0) = 0; change Multiplicative.toAdd a 0 = 0 at ha; linarith

/-- Membership characterization for `euclideanTwoVert`. -/
@[simp, grind =]
theorem mem_euclideanTwoVert_iff {g : Multiplicative (EuclideanSpace ℝ (Fin 2))} :
    g ∈ euclideanTwoVert ↔ Multiplicative.toAdd g 0 = 0 := Iff.rfl

/-- Orthogonal coordinate splitting of `Multiplicative (EuclideanSpace ℝ (Fin 2))`. -/
theorem euclideanTwo_isGroupSplitting : IsGroupSplitting euclideanTwoHoriz euclideanTwoVert := by
  rw [isGroupSplitting_iff]
  refine ⟨fun g ↦
    ⟨Multiplicative.ofAdd (EuclideanSpace.single 0 (Multiplicative.toAdd g 0)), by simp,
      Multiplicative.ofAdd (EuclideanSpace.single 1 (Multiplicative.toAdd g 1)), by simp,
      Multiplicative.toAdd.injective (by ext i; fin_cases i <;> simp)⟩, ?_⟩
  rw [eq_bot_iff]; rintro g ⟨h1, h2⟩; rw [Subgroup.mem_bot]
  change g ∈ euclideanTwoHoriz at h1; change g ∈ euclideanTwoVert at h2
  rw [mem_euclideanTwoHoriz_iff] at h1; rw [mem_euclideanTwoVert_iff] at h2
  apply Multiplicative.toAdd.injective; ext i; fin_cases i <;> simp [h1, h2]

/-- Linear map `ψ : euclideanTwoHoriz → euclideanTwoVert` of slope `3 / 2`. -/
noncomputable def euclideanTwoSlopeMap (n : euclideanTwoHoriz) : euclideanTwoVert :=
  ⟨Multiplicative.ofAdd
    (EuclideanSpace.single 1 ((3 / 2 : ℝ) * Multiplicative.toAdd (n : Euc2Mul) 0)), by simp⟩

/-- Additive-coordinate characterization of `euclideanTwoSlopeMap`. -/
@[simp, grind =]
theorem toAdd_coe_euclideanTwoSlopeMap (n : euclideanTwoHoriz) :
    Multiplicative.toAdd (euclideanTwoSlopeMap n : Multiplicative (EuclideanSpace ℝ (Fin 2))) =
      EuclideanSpace.single 1
        ((3 / 2 : ℝ) * Multiplicative.toAdd (n : Multiplicative (EuclideanSpace ℝ (Fin 2))) 0) :=
  by rw [euclideanTwoSlopeMap]; rfl

private lemma euclideanTwo_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]

private lemma euclideanTwo_dist_one_eq (g : Euc2Mul) :
    dist (1 : Euc2Mul) g =
      Real.sqrt (Multiplicative.toAdd g 0 ^ 2 + Multiplicative.toAdd g 1 ^ 2) := by
  change dist (0 : EuclideanSpace ℝ (Fin 2)) (Multiplicative.toAdd g) = _
  rw [dist_zero_left, ← Real.sqrt_sq (norm_nonneg _), euclideanTwo_norm_sq]

private lemma euclideanTwoSlopeMap_graph_coords (n : euclideanTwoHoriz) :
    let x : Euc2Mul := (n : Euc2Mul) * (euclideanTwoSlopeMap n : Euc2Mul)
    Multiplicative.toAdd x 0 = Multiplicative.toAdd (n : Euc2Mul) 0 ∧
      Multiplicative.toAdd x 1 = (3 / 2) * Multiplicative.toAdd (n : Euc2Mul) 0 := by
  have hn : Multiplicative.toAdd (n : Euc2Mul) 1 = 0 := mem_euclideanTwoHoriz_iff.mp n.2
  exact ⟨by simp, by simp [hn]⟩

/-- Counterexample to the literal `(2) ⇒ (1)` converse in `\label{corol8.8}`
(`2023_10_02-DD_LD.tex:1885–1900`): on `G = Multiplicative (EuclideanSpace ℝ (Fin 2))`,
`splitProjLeft` is `1`-Lipschitz at `1` (`k = 1`), and for `ψ (x, 0) = (0, (3/2) x)` at
`h₁ = 1` the translated cone `fsscCone euclideanTwoVert Lhat⁻¹` is disjoint from
`intrinsicGraph ψ` for all `Lhat ≥ (1 + 1) * 1 = 2`, yet `ψ` is not FSSC `1`-Lipschitz at `1`
(its sharp FSSC constant is `3 / 2`). -/
theorem erratum_corol8_8_counterexample :
    let hsplit := euclideanTwo_isGroupSplitting
    let ψ := euclideanTwoSlopeMap
    IsLipschitzAtOne (splitProjLeft hsplit) 1 ∧
      (∀ Lhat : ℝ, (1 + 1) * 1 ≤ Lhat →
        Disjoint ((((1 : euclideanTwoHoriz) : Multiplicative (EuclideanSpace ℝ (Fin 2))) *
            (ψ 1 : Multiplicative (EuclideanSpace ℝ (Fin 2))) * ·) ''
            fsscCone euclideanTwoVert Lhat⁻¹)
          (intrinsicGraph ψ)) ∧
      ¬ IsFSSCIntrinsicallyLipschitzAt hsplit ψ 1 1 ∧
      IsFSSCIntrinsicallyLipschitzAt hsplit ψ 1 (3 / 2) := by
  intro hsplit ψ
  have hproj : ∀ g : Euc2Mul,
      splitProjLeft hsplit g =
        Multiplicative.ofAdd (EuclideanSpace.single 0 (Multiplicative.toAdd g 0)) ∧
      splitProjRight hsplit g =
        Multiplicative.ofAdd (EuclideanSpace.single 1 (Multiplicative.toAdd g 1)) := fun g ↦
    splitProj_unique hsplit (by simp) (by simp)
      (Multiplicative.toAdd.injective (by ext i; fin_cases i <;> simp))
  have hψ1 : ψ 1 = 1 := Subtype.ext (Multiplicative.toAdd.injective (by ext i; simp [ψ]))
  have hk : IsLipschitzAtOne (splitProjLeft hsplit) 1 := isLipschitzAtOne_iff.mpr fun g ↦ by
    rw [(hproj g).1, euclideanTwo_dist_one_eq, euclideanTwo_dist_one_eq, one_mul]
    simp only [toAdd_ofAdd, PiLp.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
      zero_pow two_ne_zero, add_zero]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hcone : ∀ Lhat : ℝ, (1 + 1) * 1 ≤ Lhat →
      Disjoint ((((1 : euclideanTwoHoriz) : Euc2Mul) * (ψ 1 : Euc2Mul) * ·) ''
          fsscCone euclideanTwoVert Lhat⁻¹) (intrinsicGraph ψ) := by
    intro Lhat hLhat
    have hLhat_ge : (2 : ℝ) ≤ Lhat := by linarith
    rw [Subgroup.coe_one, hψ1, Subgroup.coe_one, mul_one, Set.disjoint_left]
    rintro x ⟨g, hg_cone, hg_eq⟩ hx_graph
    rw [mem_intrinsicGraph_iff] at hx_graph; obtain ⟨n, hn_eq⟩ := hx_graph
    simp only [one_mul] at hg_eq; rw [hg_eq] at hg_cone; rw [mem_fsscCone_iff] at hg_cone
    set t : ℝ := Multiplicative.toAdd (n : Euc2Mul) 0
    have ⟨hx0, hx1⟩ := hn_eq ▸ euclideanTwoSlopeMap_graph_coords n
    have hdist_x : dist (1 : Euc2Mul) x = Real.sqrt (13 / 4) * |t| := by
      rw [euclideanTwo_dist_one_eq, hx0, hx1,
        show t ^ 2 + ((3 / 2 : ℝ) * t) ^ 2 = (13 / 4) * t ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]
    have hinf_le : |t| ≤ infDist x⁻¹ (euclideanTwoVert : Set _) := by
      refine (le_infDist ⟨1, euclideanTwoVert.one_mem⟩).mpr fun q hq ↦ ?_
      rw [SetLike.mem_coe, mem_euclideanTwoVert_iff] at hq
      change |t| ≤ dist (Multiplicative.toAdd x⁻¹) (Multiplicative.toAdd q)
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), euclideanTwo_norm_sq]
      simp only [PiLp.sub_apply, toAdd_inv, PiLp.neg_apply, hx0, hq, sub_zero, neg_sq]
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have hinv_le : Lhat⁻¹ * Real.sqrt (13 / 4) ≤ 1 := by
      have h1 : Lhat⁻¹ ≤ 1 / 2 := by simpa only [one_div] using inv_anti₀ zero_lt_two hLhat_ge
      have h2 : (1 / 2 : ℝ) * Real.sqrt (13 / 4) ≤ 1 := by
        refine le_of_pow_le_pow_left₀ two_ne_zero zero_le_one ?_
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      exact (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans h2
    have hle : Lhat⁻¹ * dist (1 : Euc2Mul) x ≤ infDist x⁻¹ (euclideanTwoVert : Set _) := calc
      Lhat⁻¹ * dist (1 : Euc2Mul) x = (Lhat⁻¹ * Real.sqrt (13 / 4)) * |t| := by rw [hdist_x]; ring
      _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right hinv_le (abs_nonneg t)
      _ = |t| := one_mul _
      _ ≤ infDist x⁻¹ (euclideanTwoVert : Set _) := hinf_le
    exact hle.not_gt hg_cone
  have hnot_one : ¬ IsFSSCIntrinsicallyLipschitzAt hsplit ψ 1 1 := by
    intro h1; rw [isFSSCIntrinsicallyLipschitzAt_iff] at h1
    let n' : euclideanTwoHoriz := ⟨Multiplicative.ofAdd (EuclideanSpace.single 0 1), by simp⟩
    let x' : Euc2Mul := (n' : Euc2Mul) * (ψ n' : Euc2Mul)
    have hbound := h1.2 x' (mem_intrinsicGraph_iff.mpr ⟨n', rfl⟩)
    rw [Subgroup.coe_one, hψ1, Subgroup.coe_one, mul_one, inv_one, one_mul] at hbound
    have ⟨hx'0, hx'1⟩ := euclideanTwoSlopeMap_graph_coords n'
    simp only [n', toAdd_ofAdd, PiLp.single_apply, Fin.isValue, ↓reduceIte, mul_one] at hx'0 hx'1
    rw [(hproj x').1, (hproj x').2, hx'0, hx'1,
      euclideanTwo_dist_one_eq, euclideanTwo_dist_one_eq] at hbound
    simp only [toAdd_ofAdd, PiLp.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
      zero_pow two_ne_zero, zero_add, add_zero, one_mul] at hbound
    rw [Real.sqrt_sq (by norm_num), Real.sqrt_sq zero_le_one] at hbound; linarith
  have his_three_halves : IsFSSCIntrinsicallyLipschitzAt hsplit ψ 1 (3 / 2) := by
    rw [isFSSCIntrinsicallyLipschitzAt_iff]; refine ⟨by norm_num, fun x' hx' ↦ ?_⟩
    rw [mem_intrinsicGraph_iff] at hx'; obtain ⟨n, rfl⟩ := hx'
    rw [Subgroup.coe_one, hψ1, Subgroup.coe_one, mul_one, inv_one, one_mul]
    have ⟨h0, h1⟩ := euclideanTwoSlopeMap_graph_coords n
    rw [(hproj _).1, (hproj _).2, h0, h1, euclideanTwo_dist_one_eq, euclideanTwo_dist_one_eq]
    simp only [toAdd_ofAdd, PiLp.single_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
      zero_pow two_ne_zero, zero_add, add_zero, Real.sqrt_sq_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact le_rfl
  exact ⟨hk, hcone, hnot_one, his_three_halves⟩

end Erratum5

end Papers.arxiv_2205_02086
