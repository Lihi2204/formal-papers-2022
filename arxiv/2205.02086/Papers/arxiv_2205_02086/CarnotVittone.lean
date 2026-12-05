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

public import Papers.arxiv_2205_02086.GroupAhlfors
public import Papers.arxiv_2205_02086.FSSCAndQuotient
public import Papers.arxiv_2205_02086.LevelSetsAndExtensions
import TauCeti.Geometry.Lie.AutomaticSmoothness
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Vittone's Level Set and Extension Theorem in Carnot Groups

This module formalizes Theorem `Level sets and extensions in groups` (`Theorem [Vittone]`) from
Section 6.8 of Daniela Di Donato and Enrico Le Donne, *Intrinsically Lipschitz sections and
applications to metric groups* (`arXiv:2205.02086`, `2023_10_02-DD_LD.tex`, lines 2222–2271),
under standard Lean axioms.

## Main declarations

- `smoothHomNorm` and its basic API (`smoothHomNorm_nonneg`, `smoothHomNorm_inv`,
  `smoothHomNorm_one`, `smoothHomNorm_eq_zero_iff`, `smoothHomNorm_dilation`,
  `continuous_smoothHomNorm`, `exists_biLipschitz_smoothHomNorm`,
  `contDiffAt_smoothHomNorm_coords`): a symmetric homogeneous norm on any `CarnotGroup G` that
  is bi-Lipschitz equivalent to `dist 1 ·` and $C^\infty$ away from `1`.
- `exists_extension_levelSet_of_cone_dep`: geodesic extension theorem allowing the cone Lipschitz
  constant `k_δ` of the surrogate distance `ρ` to depend on the cone aperture `β`.
- `theorem_vittone`: Vittone's characterization of graphs of partial FSSC intrinsically Lipschitz
  maps `ψ : U ⊆ N → H` as subsets of zero level sets of Lipschitz maps `f : G → ℝ` that are
  bi-Lipschitz on `H`-cosets.
- `vittone_euclidean_witness`: concrete non-degenerate instantiation of `theorem_vittone` on
  `Multiplicative (EuclideanSpace ℝ (Fin 2))`.

## Source correspondence

In `2023_10_02-DD_LD.tex` (`arXiv:2205.02086`):
- Smooth homogeneous norm on Carnot groups (lines 2260, 2266–2269): `smoothHomNorm`.
- Theorem `[Vittone]` / `\label{Level sets and extensions in groups}` (lines 2222–2271):
  `theorem_vittone`.
-/

public section

namespace Papers.arxiv_2205_02086

open Filter Function Metric Set Topology TopologicalGroup
open scoped ContDiff ENNReal Manifold NNReal

/-! ### Smooth Homogeneous Norm on Carnot Groups -/

section SmoothHomNorm

private def smoothStepFact (G : Type*) [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G] : ℕ :=
  Nat.factorial (CarnotGroup.step G)

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

private lemma one_le_smoothStepFact : 1 ≤ smoothStepFact G :=
  Nat.factorial_pos (CarnotGroup.step G)

private noncomputable def smoothWeightNat (i : Fin (HomogeneousGroup.dim G)) : ℕ :=
  (CarnotGroup.weights_mem_Icc (G := G) i).choose

private lemma smoothWeightNat_spec (i : Fin (HomogeneousGroup.dim G)) :
    1 ≤ smoothWeightNat i ∧ smoothWeightNat i ≤ CarnotGroup.step G ∧
      HomogeneousGroup.weights (G := G) i = (smoothWeightNat i : ℝ) :=
  (CarnotGroup.weights_mem_Icc (G := G) i).choose_spec

private noncomputable def smoothExpNat (i : Fin (HomogeneousGroup.dim G)) : ℕ :=
  2 * (smoothStepFact G / smoothWeightNat i)

private lemma smoothExpNat_pos (i : Fin (HomogeneousGroup.dim G)) : 0 < smoothExpNat i := by
  obtain ⟨h1, hs, _⟩ := smoothWeightNat_spec (G := G) i
  have hdvd : smoothWeightNat i ∣ smoothStepFact G := by
    dsimp [smoothStepFact]
    exact Nat.dvd_factorial h1 hs
  have hdiv : 1 ≤ smoothStepFact G / smoothWeightNat i :=
    Nat.div_pos (Nat.le_of_dvd (one_le_smoothStepFact (G := G)) hdvd) h1
  dsimp [smoothExpNat]
  omega

private lemma smoothWeightNat_mul_smoothExpNat (i : Fin (HomogeneousGroup.dim G)) :
    smoothWeightNat i * smoothExpNat i = 2 * smoothStepFact G := by
  obtain ⟨h1, hs, _⟩ := smoothWeightNat_spec (G := G) i
  have hdvd : smoothWeightNat i ∣ smoothStepFact G := by
    dsimp [smoothStepFact]
    exact Nat.dvd_factorial h1 hs
  dsimp [smoothExpNat]
  rw [mul_left_comm, Nat.mul_div_cancel' hdvd]

private noncomputable def smoothSymPow (x : G) : ℝ :=
  (∑ i : Fin (HomogeneousGroup.dim G), HomogeneousGroup.coords x i ^ smoothExpNat i) +
    (∑ i : Fin (HomogeneousGroup.dim G), HomogeneousGroup.coords x⁻¹ i ^ smoothExpNat i)

private lemma smoothSymPow_nonneg (x : G) : 0 ≤ smoothSymPow x := by
  have hterm : ∀ (y : G) (i : Fin (HomogeneousGroup.dim G)),
      0 ≤ HomogeneousGroup.coords y i ^ smoothExpNat i := fun y i ↦ by
    dsimp [smoothExpNat]
    rw [mul_comm 2, pow_mul]
    exact sq_nonneg _
  exact add_nonneg (Finset.sum_nonneg fun i _ ↦ hterm x i)
    (Finset.sum_nonneg fun i _ ↦ hterm x⁻¹ i)

private lemma smoothSymPow_inv (x : G) : smoothSymPow x⁻¹ = smoothSymPow x := by
  simp [smoothSymPow, add_comm]

private lemma smoothSymPow_one : smoothSymPow (1 : G) = 0 := by
  have hne : ∀ i : Fin (HomogeneousGroup.dim G), smoothExpNat i ≠ 0 :=
    fun i ↦ (smoothExpNat_pos i).ne'
  simp [smoothSymPow, zero_pow (hne _)]

private lemma smoothSymPow_eq_zero_iff {x : G} : smoothSymPow x = 0 ↔ x = 1 := by
  refine ⟨fun h ↦ ?_, fun hx ↦ hx ▸ smoothSymPow_one⟩
  have hterm : ∀ (y : G) (i : Fin (HomogeneousGroup.dim G)),
      0 ≤ HomogeneousGroup.coords y i ^ smoothExpNat i := fun y i ↦ by
    dsimp [smoothExpNat]
    rw [mul_comm 2, pow_mul]
    exact sq_nonneg _
  have hsum1 : ∑ i : Fin (HomogeneousGroup.dim G),
      HomogeneousGroup.coords x i ^ smoothExpNat i = 0 := by
    have hs1 : 0 ≤ ∑ i : Fin (HomogeneousGroup.dim G),
        HomogeneousGroup.coords x i ^ smoothExpNat i := Finset.sum_nonneg fun i _ ↦ hterm x i
    have hs2 : 0 ≤ ∑ i : Fin (HomogeneousGroup.dim G),
        HomogeneousGroup.coords x⁻¹ i ^ smoothExpNat i := Finset.sum_nonneg fun i _ ↦ hterm x⁻¹ i
    rw [smoothSymPow] at h
    linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm x i] at hsum1
  apply HomogeneousGroup.coords.injective
  ext i
  have hi : HomogeneousGroup.coords x i ^ smoothExpNat i = 0 := hsum1 i (Finset.mem_univ i)
  rw [eq_zero_of_pow_eq_zero hi, HomogeneousGroup.coords_apply_one]

private lemma smoothSymPow_dilation {r : ℝ} (hr : 0 ≤ r) (x : G) :
    smoothSymPow (HomogeneousGroup.dilation r x) =
      r ^ (2 * smoothStepFact G) * smoothSymPow x := by
  have hdil_inv : (HomogeneousGroup.dilation r x)⁻¹ = HomogeneousGroup.dilation r x⁻¹ := by
    rcases hr.eq_or_lt with rfl | hpos
    · simp
    · exact (HomogeneousGroup.dilation_inv hpos x).symm
  have hsum : ∀ y : G,
      ∑ i : Fin (HomogeneousGroup.dim G),
          HomogeneousGroup.coords (HomogeneousGroup.dilation r y) i ^ smoothExpNat i =
        r ^ (2 * smoothStepFact G) *
          ∑ i : Fin (HomogeneousGroup.dim G), HomogeneousGroup.coords y i ^ smoothExpNat i := by
    intro y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨_, _, hwi⟩ := smoothWeightNat_spec (G := G) i
    rw [HomogeneousGroup.coords_dilation, hwi, Real.rpow_natCast, mul_pow, ← pow_mul,
      smoothWeightNat_mul_smoothExpNat]
  rw [smoothSymPow, hdil_inv, hsum x, hsum x⁻¹, ← mul_add, ← smoothSymPow]

/-- Smooth symmetric homogeneous norm on a Carnot group `G`:
`((∑ i, x_i ^ (2 * P / d_i)) + (∑ i, (x⁻¹)_i ^ (2 * P / d_i))) ^ (1 / (2 * P))`,
where `P = step!`. -/
noncomputable def smoothHomNorm (x : G) : ℝ :=
  smoothSymPow x ^ (1 / (2 * (smoothStepFact G : ℝ)))

private lemma smoothHomNorm_eq_symPow (x : G) :
    smoothHomNorm x = smoothSymPow x ^ (1 / (2 * (smoothStepFact G : ℝ))) := by
  rw [smoothHomNorm]

/-- Nonnegativity of `smoothHomNorm`. -/
theorem smoothHomNorm_nonneg (x : G) : 0 ≤ smoothHomNorm x := by
  rw [smoothHomNorm_eq_symPow]
  exact Real.rpow_nonneg (smoothSymPow_nonneg x) _

/-- Inversion symmetry `smoothHomNorm x⁻¹ = smoothHomNorm x`. -/
@[simp]
theorem smoothHomNorm_inv (x : G) : smoothHomNorm x⁻¹ = smoothHomNorm x := by
  rw [smoothHomNorm_eq_symPow, smoothHomNorm_eq_symPow, smoothSymPow_inv]

/-- Vanishing of `smoothHomNorm` at the group identity `1`. -/
@[simp]
theorem smoothHomNorm_one : smoothHomNorm (1 : G) = 0 := by
  have hexp_ne : 1 / (2 * (smoothStepFact G : ℝ)) ≠ 0 := by
    have hP : (0 : ℝ) < smoothStepFact G := by exact_mod_cast one_le_smoothStepFact (G := G)
    positivity
  rw [smoothHomNorm_eq_symPow, smoothSymPow_one, Real.zero_rpow hexp_ne]

/-- Definiteness of `smoothHomNorm`: `smoothHomNorm x = 0 ↔ x = 1`. -/
@[simp]
theorem smoothHomNorm_eq_zero_iff {x : G} : smoothHomNorm x = 0 ↔ x = 1 := by
  have hexp_ne : 1 / (2 * (smoothStepFact G : ℝ)) ≠ 0 := by
    have hP : (0 : ℝ) < smoothStepFact G := by exact_mod_cast one_le_smoothStepFact (G := G)
    positivity
  rw [smoothHomNorm_eq_symPow, Real.rpow_eq_zero (smoothSymPow_nonneg x) hexp_ne,
    smoothSymPow_eq_zero_iff]

/-- Positivity of `smoothHomNorm` away from `1`. -/
theorem smoothHomNorm_pos_iff {x : G} : 0 < smoothHomNorm x ↔ x ≠ 1 := by
  rw [lt_iff_le_and_ne, and_iff_right (smoothHomNorm_nonneg x), ne_comm, Ne,
    smoothHomNorm_eq_zero_iff]

/-- Degree-one homogeneity of `smoothHomNorm` under nonnegative Carnot dilations. -/
theorem smoothHomNorm_dilation {r : ℝ} (hr : 0 ≤ r) (x : G) :
    smoothHomNorm (HomogeneousGroup.dilation r x) = r * smoothHomNorm x := by
  have hP : (0 : ℝ) < smoothStepFact G := by exact_mod_cast one_le_smoothStepFact (G := G)
  rw [smoothHomNorm_eq_symPow, smoothSymPow_dilation hr,
    Real.mul_rpow (pow_nonneg hr _) (smoothSymPow_nonneg x), ← Real.rpow_natCast,
    ← Real.rpow_mul hr, Nat.cast_mul, Nat.cast_ofNat,
    mul_one_div_cancel (by positivity : 2 * (smoothStepFact G : ℝ) ≠ 0), Real.rpow_one,
    ← smoothHomNorm_eq_symPow]

/-- Continuity of `smoothHomNorm : G → ℝ`. -/
theorem continuous_smoothHomNorm : Continuous (smoothHomNorm : G → ℝ) := by
  have hsym : Continuous (smoothSymPow : G → ℝ) := by
    have h1 : ∀ i : Fin (HomogeneousGroup.dim G),
        Continuous (fun x : G ↦ HomogeneousGroup.coords x i ^ smoothExpNat i) := fun i ↦
      ((continuous_apply i).comp HomogeneousGroup.coords.continuous).pow _
    have h2 : ∀ i : Fin (HomogeneousGroup.dim G),
        Continuous (fun x : G ↦ HomogeneousGroup.coords x⁻¹ i ^ smoothExpNat i) := fun i ↦
      ((continuous_apply i).comp (HomogeneousGroup.coords.continuous.comp continuous_inv)).pow _
    change Continuous (fun x : G ↦
      (∑ i : Fin (HomogeneousGroup.dim G), HomogeneousGroup.coords x i ^ smoothExpNat i) +
        (∑ i : Fin (HomogeneousGroup.dim G), HomogeneousGroup.coords x⁻¹ i ^ smoothExpNat i))
    fun_prop
  rw [show (smoothHomNorm : G → ℝ) =
        fun x ↦ smoothSymPow x ^ (1 / (2 * (smoothStepFact G : ℝ)))
      from funext smoothHomNorm_eq_symPow]
  exact hsym.rpow_const fun _ ↦ Or.inr (by positivity)

/-- Bi-Lipschitz equivalence between `smoothHomNorm` and the Carnot distance `dist 1 ·`. -/
theorem exists_biLipschitz_smoothHomNorm :
    ∃ k_ρ : ℝ, 1 ≤ k_ρ ∧ ∀ x : G,
      k_ρ⁻¹ * dist (1 : G) x ≤ smoothHomNorm x ∧ smoothHomNorm x ≤ k_ρ * dist (1 : G) x := by
  let S : Set G := Metric.sphere (1 : G) 1
  have hS_comp : IsCompact S := isCompact_sphere (1 : G) 1
  obtain ⟨x₀, hx₀⟩ := CarnotGroup.exists_homNorm_eq (G := G) zero_le_one
  have hx₀_mem : x₀ ∈ S := by
    change dist x₀ 1 = 1
    rw [dist_comm, ← CarnotGroup.homNorm_def]
    exact hx₀
  obtain ⟨xmin, hxmin_S, hxmin⟩ := hS_comp.exists_isMinOn ⟨x₀, hx₀_mem⟩
    continuous_smoothHomNorm.continuousOn
  obtain ⟨xmax, hxmax_S, hxmax⟩ := hS_comp.exists_isMaxOn ⟨x₀, hx₀_mem⟩
    continuous_smoothHomNorm.continuousOn
  have hxmin_ne : xmin ≠ 1 := fun h1 ↦ by
    have : dist (1 : G) xmin = 1 := by rw [dist_comm]; exact hxmin_S
    rw [h1, dist_self] at this
    exact zero_ne_one this
  have hmin_pos : 0 < smoothHomNorm xmin := smoothHomNorm_pos_iff.mpr hxmin_ne
  let k_ρ : ℝ := max 1 (max (smoothHomNorm xmin)⁻¹ (smoothHomNorm xmax))
  have hk_ge : 1 ≤ k_ρ := le_max_left _ _
  have hk_lo : k_ρ⁻¹ ≤ smoothHomNorm xmin :=
    inv_le_of_inv_le₀ hmin_pos ((le_max_left _ _).trans (le_max_right _ _))
  have hk_hi : smoothHomNorm xmax ≤ k_ρ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨k_ρ, hk_ge, fun x ↦ ?_⟩
  by_cases hx : x = 1
  · simp [hx]
  · have hr_pos : 0 < dist (1 : G) x := dist_pos.mpr (Ne.symm hx)
    let r : ℝ := dist (1 : G) x
    let u : G := HomogeneousGroup.dilation r⁻¹ x
    have hu_S : u ∈ S := by
      change dist u 1 = 1
      rw [dist_comm, ← HomogeneousGroup.dilation_apply_one (G := G) r⁻¹,
        CarnotGroup.dist_dilation (inv_pos.mpr hr_pos).le, inv_mul_cancel₀ hr_pos.ne']
    have hx_dil : x = HomogeneousGroup.dilation r u :=
      (HomogeneousGroup.dilation_dilation_inv hr_pos x).symm
    have hlo_u : k_ρ⁻¹ ≤ smoothHomNorm u := hk_lo.trans (hxmin hu_S)
    have hhi_u : smoothHomNorm u ≤ k_ρ := (hxmax hu_S).trans hk_hi
    have hsm_eq : smoothHomNorm x = r * smoothHomNorm u := by
      nth_rw 1 [hx_dil]
      exact smoothHomNorm_dilation hr_pos.le u
    rw [hsm_eq]
    exact ⟨by rw [mul_comm k_ρ⁻¹ r]; exact mul_le_mul_of_nonneg_left hlo_u hr_pos.le,
      by rw [mul_comm k_ρ r]; exact mul_le_mul_of_nonneg_left hhi_u hr_pos.le⟩

/-- Smoothness of `smoothHomNorm ∘ coords.symm` away from the origin `0`. -/
theorem contDiffAt_smoothHomNorm_coords {u : Fin (HomogeneousGroup.dim G) → ℝ} (hu : u ≠ 0) :
    ContDiffAt ℝ ⊤ (fun v ↦ smoothHomNorm (HomogeneousGroup.coords.symm v)) u := by
  let proj : Fin (HomogeneousGroup.dim G) → (Fin (HomogeneousGroup.dim G) → ℝ) →L[ℝ] ℝ :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) i
  have h1 : ContDiff ℝ ⊤ (fun v : Fin (HomogeneousGroup.dim G) → ℝ ↦
      ∑ i : Fin (HomogeneousGroup.dim G), v i ^ smoothExpNat i) :=
    ContDiff.sum fun i _ ↦ (proj i).contDiff.pow _
  have h2 : ContDiff ℝ ⊤ (fun v : Fin (HomogeneousGroup.dim G) → ℝ ↦
      ∑ i : Fin (HomogeneousGroup.dim G),
        HomogeneousGroup.coords (HomogeneousGroup.coords.symm v)⁻¹ i ^ smoothExpNat i) :=
    ContDiff.sum fun i _ ↦
      ((proj i).contDiff.comp SmoothHomogeneousGroup.contDiff_inv_coords).pow _
  have hsym : ContDiff ℝ ⊤
      (fun v : Fin (HomogeneousGroup.dim G) → ℝ ↦
        smoothSymPow (G := G) (HomogeneousGroup.coords.symm v)) := by
    simpa [smoothSymPow] using h1.add h2
  have hne : smoothSymPow (HomogeneousGroup.coords.symm u) ≠ 0 := fun h0 ↦ by
    have h1u := smoothSymPow_eq_zero_iff.mp h0
    have := congrArg HomogeneousGroup.coords h1u
    rw [HomogeneousGroup.coords.apply_symm_apply, HomogeneousGroup.coords_one] at this
    exact hu this
  rw [show (fun v ↦ smoothHomNorm (HomogeneousGroup.coords.symm v)) =
      fun v ↦ smoothSymPow (HomogeneousGroup.coords.symm v) ^ (1 / (2 * (smoothStepFact G : ℝ)))
      from funext fun v ↦ smoothHomNorm_eq_symPow _]
  exact hsym.contDiffAt.rpow_const_of_ne hne

end SmoothHomNorm

/-! ### Lie Smoothness of Continuous Real Homomorphisms -/

section LieAutomaticSmoothness

@[instance_reducible]
private noncomputable def carnotChartedSpace (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G] :
    ChartedSpace (Fin (HomogeneousGroup.dim G) → ℝ) G :=
  HomogeneousGroup.coords.isOpenEmbedding.singletonChartedSpace

private theorem carnotLieGroup (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SmoothHomogeneousGroup G] :
    let _ : ChartedSpace (Fin (HomogeneousGroup.dim G) → ℝ) G := carnotChartedSpace G
    LieGroup 𝓘(ℝ, Fin (HomogeneousGroup.dim G) → ℝ) ∞ G := by
  let _ : ChartedSpace (Fin (HomogeneousGroup.dim G) → ℝ) G := carnotChartedSpace G
  let E := Fin (HomogeneousGroup.dim G) → ℝ
  have _ : Nonempty G := ⟨1⟩
  have hman : IsManifold 𝓘(ℝ, E) ∞ G :=
    HomogeneousGroup.coords.isOpenEmbedding.isManifold_singleton
  have hcoords : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (HomogeneousGroup.coords : G → E) :=
    contMDiff_isOpenEmbedding HomogeneousGroup.coords.isOpenEmbedding
  have hmul : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : G × G ↦ p.1 * p.2) := by
    apply ContMDiff.of_comp_isOpenEmbedding HomogeneousGroup.coords.isOpenEmbedding
    have heq : (HomogeneousGroup.coords : G → E) ∘ (fun p : G × G ↦ p.1 * p.2) =
        (fun q : E × E ↦ HomogeneousGroup.coords
          (HomogeneousGroup.coords.symm q.1 * HomogeneousGroup.coords.symm q.2)) ∘
          (fun p : G × G ↦ (HomogeneousGroup.coords p.1, HomogeneousGroup.coords p.2)) := by
      ext p i
      simp
    rw [heq]
    have houter : ContMDiff 𝓘(ℝ, E × E) 𝓘(ℝ, E) ∞ (fun q : E × E ↦
        HomogeneousGroup.coords
          (HomogeneousGroup.coords.symm q.1 * HomogeneousGroup.coords.symm q.2)) :=
      (SmoothHomogeneousGroup.contDiff_mul_coords.of_le le_top).contMDiff
    have hinner : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E × E) ∞
        (fun p : G × G ↦ (HomogeneousGroup.coords p.1, HomogeneousGroup.coords p.2)) :=
      (hcoords.comp contMDiff_fst).prodMk_space (hcoords.comp contMDiff_snd)
    exact houter.comp hinner
  have hinv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun a : G ↦ a⁻¹) := by
    apply ContMDiff.of_comp_isOpenEmbedding HomogeneousGroup.coords.isOpenEmbedding
    have heq : (HomogeneousGroup.coords : G → E) ∘ (fun a : G ↦ a⁻¹) =
        (fun u : E ↦ HomogeneousGroup.coords (HomogeneousGroup.coords.symm u)⁻¹) ∘
          HomogeneousGroup.coords := by
      ext a i
      simp
    rw [heq]
    exact (SmoothHomogeneousGroup.contDiff_inv_coords.of_le le_top).contMDiff.comp hcoords
  exact
    { toIsManifold := hman
      contMDiff_mul := hmul
      contMDiff_inv := hinv }

@[instance_reducible]
private noncomputable def mulRealChartedSpace : ChartedSpace ℝ (Multiplicative ℝ) :=
  (Homeomorph.ofAdd : ℝ ≃ₜ Multiplicative ℝ).symm.isOpenEmbedding.singletonChartedSpace

private theorem mulRealLieGroup :
    let _ : ChartedSpace ℝ (Multiplicative ℝ) := mulRealChartedSpace
    LieGroup 𝓘(ℝ) ∞ (Multiplicative ℝ) := by
  let _ : ChartedSpace ℝ (Multiplicative ℝ) := mulRealChartedSpace
  let e : Multiplicative ℝ ≃ₜ ℝ := (Homeomorph.ofAdd : ℝ ≃ₜ Multiplicative ℝ).symm
  have _ : Nonempty (Multiplicative ℝ) := ⟨1⟩
  have hman : IsManifold 𝓘(ℝ) ∞ (Multiplicative ℝ) := e.isOpenEmbedding.isManifold_singleton
  have he : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ e := contMDiff_isOpenEmbedding e.isOpenEmbedding
  have hmul : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun p : Multiplicative ℝ × Multiplicative ℝ ↦ p.1 * p.2) := by
    apply ContMDiff.of_comp_isOpenEmbedding e.isOpenEmbedding
    have heq : (e : Multiplicative ℝ → ℝ) ∘
          (fun p : Multiplicative ℝ × Multiplicative ℝ ↦ p.1 * p.2) =
        (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ (fun p ↦ (e p.1, e p.2)) := by
      ext p
      rfl
    rw [heq]
    exact contDiff_add.contMDiff.comp ((he.comp contMDiff_fst).prodMk_space (he.comp contMDiff_snd))
  have hinv : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun a : Multiplicative ℝ ↦ a⁻¹) := by
    apply ContMDiff.of_comp_isOpenEmbedding e.isOpenEmbedding
    have heq : (e : Multiplicative ℝ → ℝ) ∘ (fun a : Multiplicative ℝ ↦ a⁻¹) =
        (fun x : ℝ ↦ -x) ∘ e := by
      ext a
      rfl
    rw [heq]
    exact contDiff_neg.contMDiff.comp he
  exact
    { toIsManifold := hman
      contMDiff_mul := hmul
      contMDiff_inv := hinv }

private theorem contDiff_coords_of_continuous_monoidHom_real {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [SmoothHomogeneousGroup G] (f : G →* Multiplicative ℝ) (hf : Continuous f) :
    ContDiff ℝ ∞ (fun u ↦ Multiplicative.toAdd (f (HomogeneousGroup.coords.symm u))) := by
  let E := Fin (HomogeneousGroup.dim G) → ℝ
  let _ : ChartedSpace E G := carnotChartedSpace G
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := carnotLieGroup G
  let _ : ChartedSpace ℝ (Multiplicative ℝ) := mulRealChartedSpace
  let _ : LieGroup 𝓘(ℝ) ∞ (Multiplicative ℝ) := mulRealLieGroup
  have hf_md : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom f hf
  let e : Multiplicative ℝ ≃ₜ ℝ := (Homeomorph.ofAdd : ℝ ≃ₜ Multiplicative ℝ).symm
  have he_md : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ e := contMDiff_isOpenEmbedding e.isOpenEmbedding
  have hsymm_md : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (HomogeneousGroup.coords.symm : E → G) := by
    have _ : Nonempty G := ⟨1⟩
    have hon := contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℝ, E)) (n := ∞)
      HomogeneousGroup.coords.isOpenEmbedding
    rw [HomogeneousGroup.coords.range_coe, contMDiffOn_univ] at hon
    exact hon.congr fun u ↦ by
      change HomogeneousGroup.coords.symm u =
        (HomogeneousGroup.coords.isOpenEmbedding.toOpenPartialHomeomorph
          HomogeneousGroup.coords).symm u
      exact (HomogeneousGroup.coords.injective <| by
        have hu : u ∈ Set.range (HomogeneousGroup.coords (G := G)) := by
          rw [HomogeneousGroup.coords.range_coe]; exact mem_univ u
        rw [HomogeneousGroup.coords.apply_symm_apply,
          HomogeneousGroup.coords.isOpenEmbedding.toOpenPartialHomeomorph_right_inv _ hu]).symm
  rw [← contMDiff_iff_contDiff]
  exact (he_md.comp (hf_md.comp hsymm_md)).congr fun _ ↦ rfl

private theorem exists_coords_lip_on_closedBall_one {G : Type*} [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CarnotGroup G] :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ u₁ ∈ closedBall (1 : G) 1, ∀ u₂ ∈ closedBall (1 : G) 1,
      ‖HomogeneousGroup.coords u₁ - HomogeneousGroup.coords u₂‖ ≤ C₀ * dist u₁ u₂ := by
  let E := Fin (HomogeneousGroup.dim G) → ℝ
  obtain ⟨c₁, _, hc₁, _, hbi⟩ := CarnotGroup.exists_biLipschitz_homNorm (G := G)
  obtain ⟨M₀, hM₀⟩ := ((isCompact_closedBall (1 : G) 2).image
    HomogeneousGroup.coords.continuous).isBounded.subset_closedBall 0
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  let m : E × E → E := fun p ↦
    HomogeneousGroup.coords (HomogeneousGroup.coords.symm p.1 * HomogeneousGroup.coords.symm p.2)
  have hm_smooth : ContDiff ℝ ⊤ m := SmoothHomogeneousGroup.contDiff_mul_coords
  obtain ⟨Lm, hLm⟩ := hm_smooth.contDiffOn.exists_lipschitzOnWith (by simp)
    ((convex_closedBall 0 M).prod (convex_closedBall 0 M))
    ((isCompact_closedBall 0 M).prod (isCompact_closedBall 0 M))
  have hmem_M : ∀ z : G, z ∈ closedBall (1 : G) 2 →
      HomogeneousGroup.coords z ∈ closedBall (0 : E) M :=
    fun z hz ↦ closedBall_subset_closedBall (le_max_left M₀ 1) (hM₀ ⟨z, hz, rfl⟩)
  let C₀ : ℝ := max ((Lm : ℝ) * (2 * c₁⁻¹)) (4 * M / c₁)
  refine ⟨C₀, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
  let w : G := u₁⁻¹ * u₂
  have hw_dist : dist (1 : G) w = dist u₁ u₂ := by
    rw [CarnotGroup.dist_one_left, ← CarnotGroup.dist_eq_homNorm]
  have hw_ball : w ∈ closedBall (1 : G) 2 := by
    rw [mem_closedBall, dist_comm, hw_dist]
    have h1 : dist u₁ 1 ≤ 1 := mem_closedBall.mp hu₁
    have h2 : dist 1 u₂ ≤ 1 := by rw [dist_comm]; exact mem_closedBall.mp hu₂
    linarith [dist_triangle u₁ 1 u₂]
  have hu₁_ball : u₁ ∈ closedBall (1 : G) 2 := closedBall_subset_closedBall (by norm_num) hu₁
  by_cases hsmall : 2 * c₁⁻¹ * dist u₁ u₂ ≤ 1
  · have hcoord_w : ‖HomogeneousGroup.coords w‖ ≤ 2 * c₁⁻¹ * dist u₁ u₂ := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      obtain ⟨h1, _, hwi⟩ :=
        (CarnotGroup.weights_mem_Icc (G := G) i).choose_spec
      let k : ℕ := (CarnotGroup.weights_mem_Icc (G := G) i).choose
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast h1
      have hraw_le : HomogeneousGroup.rawHomNorm w ≤ 2 * c₁⁻¹ * dist u₁ u₂ := by
        have hraw1 : HomogeneousGroup.rawHomNorm w ≤ 2 * HomogeneousGroup.homNorm w :=
          HomogeneousGroup.rawHomNorm_le_two_mul_homNorm w
        have hbi_w := (hbi w).1
        rw [CarnotGroup.homNorm_def, hw_dist] at hbi_w
        have hhom_le : HomogeneousGroup.homNorm w ≤ c₁⁻¹ * dist u₁ u₂ :=
          (le_inv_mul_iff₀ hc₁).mpr hbi_w
        linarith
      have hi_pow : |HomogeneousGroup.coords w i| ^ (k : ℝ)⁻¹ ≤ 2 * c₁⁻¹ * dist u₁ u₂ := by
        have h0 : |HomogeneousGroup.coords w i| ^ (HomogeneousGroup.weights (G := G) i)⁻¹ ≤
            HomogeneousGroup.rawHomNorm w := by
          rw [HomogeneousGroup.rawHomNorm_def]
          exact Finset.single_le_sum (f := fun j ↦ |HomogeneousGroup.coords w j| ^
            (HomogeneousGroup.weights (G := G) j)⁻¹) (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            (Finset.mem_univ i)
        rw [hwi] at h0
        exact h0.trans hraw_le
      have hi_le : |HomogeneousGroup.coords w i| ≤ (2 * c₁⁻¹ * dist u₁ u₂) ^ k := by
        calc |HomogeneousGroup.coords w i|
          _ = (|HomogeneousGroup.coords w i| ^ (k : ℝ)⁻¹) ^ (k : ℝ) := by
              rw [← Real.rpow_mul (abs_nonneg _), inv_mul_cancel₀ hk_pos.ne', Real.rpow_one]
          _ ≤ (2 * c₁⁻¹ * dist u₁ u₂) ^ (k : ℝ) :=
              Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hi_pow hk_pos.le
          _ = (2 * c₁⁻¹ * dist u₁ u₂) ^ k := Real.rpow_natCast _ k
      rw [Real.norm_eq_abs]
      exact hi_le.trans (pow_le_of_le_one (by positivity) hsmall (by omega))
    have h0_mem : (0 : E) ∈ closedBall (0 : E) M := by
      rw [mem_closedBall, dist_self]; exact hM_pos.le
    have hdist_m := hLm.dist_le_mul
      (HomogeneousGroup.coords u₁, HomogeneousGroup.coords w)
      ⟨hmem_M u₁ hu₁_ball, hmem_M w hw_ball⟩
      (HomogeneousGroup.coords u₁, 0) ⟨hmem_M u₁ hu₁_ball, h0_mem⟩
    have hm1 : m (HomogeneousGroup.coords u₁, HomogeneousGroup.coords w) =
        HomogeneousGroup.coords u₂ := by
      simp [m, w]
    have hm2 : m (HomogeneousGroup.coords u₁, 0) = HomogeneousGroup.coords u₁ := by
      simp [m]
    have hdp : dist (HomogeneousGroup.coords u₁, HomogeneousGroup.coords w)
        (HomogeneousGroup.coords u₁, 0) = ‖HomogeneousGroup.coords w‖ := by
      simp [Prod.dist_eq, dist_zero_right]
    rw [hm1, hm2, hdp, dist_eq_norm, norm_sub_rev] at hdist_m
    calc ‖HomogeneousGroup.coords u₁ - HomogeneousGroup.coords u₂‖
      _ ≤ (Lm : ℝ) * ‖HomogeneousGroup.coords w‖ := hdist_m
      _ ≤ (Lm : ℝ) * (2 * c₁⁻¹ * dist u₁ u₂) :=
          mul_le_mul_of_nonneg_left hcoord_w Lm.coe_nonneg
      _ = ((Lm : ℝ) * (2 * c₁⁻¹)) * dist u₁ u₂ := by ring
      _ ≤ C₀ * dist u₁ u₂ := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
  · push Not at hsmall
    have hu₁_norm : ‖HomogeneousGroup.coords u₁‖ ≤ M := by
      simpa [mem_closedBall, dist_zero_right] using hmem_M u₁ hu₁_ball
    have hu₂_norm : ‖HomogeneousGroup.coords u₂‖ ≤ M := by
      simpa [mem_closedBall, dist_zero_right] using
        hmem_M u₂ (closedBall_subset_closedBall (by norm_num) hu₂)
    have hsub_le : ‖HomogeneousGroup.coords u₁ - HomogeneousGroup.coords u₂‖ ≤ 2 * M :=
      (norm_sub_le _ _).trans (by linarith)
    have h2M_le : 2 * M ≤ (4 * M / c₁) * dist u₁ u₂ := by
      have hdiv : c₁ / 2 < dist u₁ u₂ := by
        rw [div_lt_iff₀ zero_lt_two]
        calc c₁ = c₁ * 1 := (mul_one c₁).symm
          _ < c₁ * (2 * c₁⁻¹ * dist u₁ u₂) := mul_lt_mul_of_pos_left hsmall hc₁
          _ = 2 * dist u₁ u₂ := by field_simp [hc₁.ne']
          _ = dist u₁ u₂ * 2 := mul_comm _ _
      have hc1_div : (4 * M / c₁) * (c₁ / 2) = 2 * M := by field_simp [hc₁.ne']; ring
      calc 2 * M = (4 * M / c₁) * (c₁ / 2) := hc1_div.symm
        _ ≤ (4 * M / c₁) * dist u₁ u₂ :=
            mul_le_mul_of_nonneg_left hdiv.le (by positivity)
    exact hsub_le.trans (h2M_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))

end LieAutomaticSmoothness

/-! ### Dependent-Cone Extension Theorem -/

section DependentConeExtension

/-- Geodesic extension theorem mirroring `exists_extension_levelSet_of_cone` while allowing the
cone Lipschitz constant `k_δ` of the surrogate distance `ρ` to exceed `k`. -/
theorem exists_extension_levelSet_of_cone_dep {X Y : Type*} [MetricSpace X]
    [TauCeti.IsGeodesicSpace X] [TopologicalSpace Y] {π : X → Y} {k k_δ L : ℝ} {τ : X → ℝ}
    {Y' : Set Y} {φ : Y' → (π ⁻¹' Y')} (hπ : IsOpenQuotientMap π)
    {k_ρ : ℝ} (hk_ρ : 1 ≤ k_ρ) {ρ : X → X → ℝ} (hρ_cont : ∀ x₀ : X, Continuous (ρ x₀))
    (hρ_bilip : ∀ x y : X, k_ρ⁻¹ * dist x y ≤ ρ x y ∧ ρ x y ≤ k_ρ * dist x y)
    (hτ_lip : ∀ x₁ x₂ : X, |τ x₁ - τ x₂| ≤ k * dist x₁ x₂)
    (hτ_fib : IsBiLipschitzOnFibers π τ k) (φ_level : ℝ → Y → X)
    (hlevel_ils : ∀ τ₀ : ℝ, IsIntrinsicallyLipschitz π (φ_level τ₀) k)
    (hlevel_range : ∀ τ₀ : ℝ, Set.range (φ_level τ₀) = τ ⁻¹' {τ₀})
    (hδ_lip : ∀ (τ₀ : ℝ) (x₀ : X), τ x₀ = τ₀ → ∀ x₁ x₂ : X,
      |τ x₁ - τ₀| ≤ 2 * k * k_ρ * L * ρ x₀ (φ_level τ₀ (π x₁)) →
      |τ x₂ - τ₀| ≤ 2 * k * k_ρ * L * ρ x₀ (φ_level τ₀ (π x₂)) →
      |ρ x₀ (φ_level τ₀ (π x₁)) - ρ x₀ (φ_level τ₀ (π x₂))| ≤ k_δ * dist x₁ x₂)
    (hφ : IsIntrinsicallyLipschitz (restrictProj π Y') φ L) (hY'_ne : Y'.Nonempty) :
    ∃ f : X → ℝ,
      (∀ x₁ x₂ : X, |f x₁ - f x₂| ≤ 2 * max k k_δ * (k * k_ρ * L + 2) * dist x₁ x₂) ∧
      IsBiLipschitzOnFibers π f (2 * max k k_δ * (k * k_ρ * L + 2)) ∧
      Set.range (fun y : Y' ↦ (φ y : X)) ⊆ f ⁻¹' {0} := by
  have hk := hτ_fib.one_le
  have hk_pos := hτ_fib.pos
  have hk_ρ_pos : 0 < k_ρ := zero_lt_one.trans_le hk_ρ
  have hL := hφ.one_le
  set M : ℝ := max k k_δ
  set β : ℝ := 2 * k * k_ρ * L
  set K : ℝ := 2 * M * (k * k_ρ * L + 2)
  have hk_le_M : k ≤ M := le_max_left k k_δ
  have hkδ_le_M : k_δ ≤ M := le_max_right k k_δ
  have hM_nonneg : 0 ≤ M := hk_pos.le.trans hk_le_M
  have hβ_nonneg : 0 ≤ β := by positivity
  have hkkρ : 1 ≤ k * k_ρ := by nlinarith
  have hkkρL : 1 ≤ k * k_ρ * L := by nlinarith
  have hk_le_K : k ≤ K := by dsimp [K]; nlinarith
  have h3k_le_K : 3 * k ≤ K := by dsimp [K]; nlinarith
  have hmax_le_K : max (3 * M) (2 * M + β * M) ≤ K :=
    max_le (by dsimp [K]; nlinarith) (by dsimp [β, K]; nlinarith)
  have : Nonempty Y' := hY'_ne.to_subtype
  let δ : Y' → X → ℝ := fun y z ↦ ρ (φ y).1 (φ_level (τ (φ y).1) (π z))
  let atom : Y' → X → ℝ := fun y ↦ extensionAtom τ (δ y) (τ (φ y).1) β
  have hδ_nonneg : ∀ (y : Y') (z : X), 0 ≤ δ y z := fun y z ↦
    (mul_nonneg (inv_nonneg.mpr hk_ρ_pos.le) dist_nonneg).trans (hρ_bilip _ _).1
  have hδ_cont : ∀ y : Y', Continuous (δ y) := fun y ↦
    (hρ_cont (φ y).1).comp (((hlevel_ils (τ (φ y).1)).continuous hπ).comp hπ.continuous)
  have hδ_self : ∀ y : Y', δ y (φ y).1 = 0 := fun y ↦ by
    have hfix : φ_level (τ (φ y).1) (π (φ y).1) = (φ y).1 :=
      (hlevel_ils (τ (φ y).1)).mem_range_iff.mp (by rw [hlevel_range]; exact rfl)
    have hb := hρ_bilip (φ y).1 (φ y).1
    rw [dist_self, mul_zero, mul_zero] at hb
    change ρ (φ y).1 (φ_level (τ (φ y).1) (π (φ y).1)) = 0
    rw [hfix]
    exact le_antisymm hb.2 hb.1
  have hatom_lip : ∀ (y : Y') (x₁ x₂ : X), |atom y x₁ - atom y x₂| ≤ K * dist x₁ x₂ :=
    fun y x₁ x₂ ↦ (extensionAtom_lipschitz hM_nonneg hβ_nonneg
      (fun a b ↦ (hτ_lip a b).trans (mul_le_mul_of_nonneg_right hk_le_M dist_nonneg))
      (hδ_cont y) (hδ_nonneg y)
      (fun a b ha hb ↦ (hδ_lip (τ (φ y).1) (φ y).1 rfl a b ha hb).trans
        (mul_le_mul_of_nonneg_right hkδ_le_M dist_nonneg))
      x₁ x₂).trans (mul_le_mul_of_nonneg_right hmax_le_K dist_nonneg)
  have hatom_nonpos : ∀ y₁ y₂ : Y', atom y₁ (φ y₂).1 ≤ 0 := fun y₁ y₂ ↦ by
    refine extensionAtom_nonpos_of_two_mul_abs_le ?_
    have hdist_φ := hφ.restrictProj_dist_le y₁ y₂ (z := φ_level (τ (φ y₁).1) (π (φ y₂).1))
      (by rw [(hlevel_ils (τ (φ y₁).1)).leftInverse, hφ.restrictProj_map y₂])
    have hdist_ρ : dist (φ y₁).1 (φ_level (τ (φ y₁).1) (π (φ y₂).1)) ≤ k_ρ * δ y₁ (φ y₂).1 :=
      (inv_mul_le_iff₀ hk_ρ_pos).mp (hρ_bilip _ _).1
    calc
      2 * |τ (φ y₂).1 - τ (φ y₁).1| ≤ 2 * (k * dist (φ y₂).1 (φ y₁).1) :=
          mul_le_mul_of_nonneg_left (hτ_lip _ _) (by norm_num)
      _ = 2 * k * dist (φ y₁).1 (φ y₂).1 := by rw [dist_comm]; ring
      _ ≤ 2 * k * (L * (k_ρ * δ y₁ (φ y₂).1)) := mul_le_mul_of_nonneg_left
          (hdist_φ.trans (mul_le_mul_of_nonneg_left hdist_ρ hφ.pos.le)) (by positivity)
      _ = β * δ y₁ (φ y₂).1 := by dsimp [β]; ring
  let f : X → ℝ := fun x ↦ ⨆ y : Y', atom y x
  have hf_bdd : ∀ x : X, BddAbove (Set.range fun y : Y' ↦ atom y x) := fun x ↦ by
    obtain ⟨y₀⟩ := ‹Nonempty Y'›
    refine ⟨K * dist x (φ y₀).1, ?_⟩
    rintro _ ⟨y, rfl⟩
    linarith [hatom_nonpos y y₀, hatom_lip y x (φ y₀).1,
      le_abs_self (atom y x - atom y (φ y₀).1)]
  have hf_lip : ∀ x₁ x₂ : X, |f x₁ - f x₂| ≤ K * dist x₁ x₂ := by
    have hhalf : ∀ x₁ x₂ : X, f x₁ - f x₂ ≤ K * dist x₁ x₂ := fun x₁ x₂ ↦
      sub_le_iff_le_add'.mpr (ciSup_le fun y ↦ by
        linarith [le_ciSup (hf_bdd x₂) y, hatom_lip y x₁ x₂,
          le_abs_self (atom y x₁ - atom y x₂)])
    exact fun x₁ x₂ ↦
      abs_sub_le_iff.mpr ⟨hhalf x₁ x₂, by simpa only [dist_comm] using hhalf x₂ x₁⟩
  have hf_fiber_mono : ∀ {y : Y} {x₁ x₂ : X}, x₁ ∈ π ⁻¹' {y} → x₂ ∈ π ⁻¹' {y} →
      τ x₁ ≤ τ x₂ → τ x₂ - τ x₁ ≤ f x₂ - f x₁ ∧ f x₂ - f x₁ ≤ 3 * (τ x₂ - τ x₁) := by
    intro y x₁ x₂ hx₁ hx₂ hτ_le
    have hb : ∀ y' : Y', τ x₂ - τ x₁ ≤ atom y' x₂ - atom y' x₁ ∧
        atom y' x₂ - atom y' x₁ ≤ 3 * (τ x₂ - τ x₁) := fun y' ↦
      extensionAtom_fiber_bounds (by dsimp [δ]; rw [hx₁.trans hx₂.symm])
        (mul_nonneg hβ_nonneg (hδ_nonneg y' x₁)) hτ_le
    have h1 : f x₁ ≤ f x₂ - (τ x₂ - τ x₁) := ciSup_le fun y' ↦ by
      linarith [(hb y').1, le_ciSup (hf_bdd x₂) y']
    have h2 : f x₂ ≤ f x₁ + 3 * (τ x₂ - τ x₁) := ciSup_le fun y' ↦ by
      linarith [(hb y').2, le_ciSup (hf_bdd x₁) y']
    exact ⟨by linarith, by linarith⟩
  have hf_cont : Continuous f :=
    (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun x₁ x₂ ↦ by
      rw [Real.dist_eq, Real.coe_toNNReal _ (hk_pos.le.trans hk_le_K)]
      exact hf_lip x₁ x₂).continuous
  refine ⟨f, hf_lip, isBiLipschitzOnFibers_iff.mpr ⟨hk.trans hk_le_K, fun y ↦ ⟨?_, ?_⟩⟩, ?_⟩
  · intro c
    let e : (π ⁻¹' {y}) ≃ₜ ℝ := hτ_fib.fiberHomeomorph y
    let g : ℝ → ℝ := fun t ↦ f (e.symm t).1
    have hg_cont : Continuous g := hf_cont.comp (continuous_subtype_val.comp e.symm.continuous)
    have hg_mono : ∀ {s t : ℝ}, s ≤ t → t - s ≤ g t - g s := fun {s t} hst ↦ by
      have hτe : ∀ r : ℝ, τ (e.symm r).1 = r := fun r ↦ hτ_fib.apply_fiberHomeomorph_symm y r
      simpa only [g, hτe] using (hf_fiber_mono (e.symm s).2 (e.symm t).2 (by rwa [hτe, hτe])).1
    have hc_mem : c ∈ Icc (g (min 0 (c - g 0))) (g (max 0 (c - g 0))) :=
      ⟨by linarith [hg_mono (min_le_left 0 (c - g 0)), min_le_right 0 (c - g 0)],
       by linarith [hg_mono (le_max_left 0 (c - g 0)), le_max_right 0 (c - g 0)]⟩
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc
      ((min_le_left 0 (c - g 0)).trans (le_max_left _ _)) hg_cont.continuousOn hc_mem
    exact ⟨e.symm t, ht⟩
  · intro x₁ hx₁ x₂ hx₂
    have hord : ∀ {a b : X}, a ∈ π ⁻¹' {y} → b ∈ π ⁻¹' {y} → τ a ≤ τ b →
        |τ a - τ b| ≤ |f a - f b| ∧ |f a - f b| ≤ 3 * |τ a - τ b| := fun {a b} ha hb hle ↦ by
      obtain ⟨h1, h2⟩ := hf_fiber_mono ha hb hle
      rw [abs_sub_comm (τ a), abs_of_nonneg (sub_nonneg.mpr hle),
        abs_sub_comm (f a), abs_of_nonneg (by linarith)]
      exact ⟨h1, h2⟩
    have habs : |τ x₁ - τ x₂| ≤ |f x₁ - f x₂| ∧ |f x₁ - f x₂| ≤ 3 * |τ x₁ - τ x₂| :=
      (le_total (τ x₁) (τ x₂)).elim (hord hx₁ hx₂)
        (fun h ↦ by simpa only [abs_sub_comm] using hord hx₂ hx₁ h)
    rw [Real.dist_eq]
    have hτ_lo := hτ_fib.inv_mul_dist_le hx₁ hx₂
    have hτ_hi := hτ_fib.dist_le_mul hx₁ hx₂
    rw [Real.dist_eq] at hτ_lo hτ_hi
    refine ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ hk_pos hk_le_K) dist_nonneg).trans
      (hτ_lo.trans habs.1), ?_⟩
    have h1 := mul_le_mul_of_nonneg_left hτ_hi (by norm_num : (0 : ℝ) ≤ 3)
    have h2 := mul_le_mul_of_nonneg_right h3k_le_K (dist_nonneg (x := x₁) (y := x₂))
    linarith [habs.2]
  · rintro _ ⟨y, rfl⟩
    change f (φ y).1 = 0
    refine le_antisymm (ciSup_le fun y' ↦ hatom_nonpos y' y) ?_
    linarith [le_ciSup (hf_bdd (φ y).1) y, extensionAtom_self (τ := τ) (δ := δ y)
      (τ₀ := τ (φ y).1) (β := β) rfl (hδ_self y)]

end DependentConeExtension

/-! ### Vittone's Level Set and Extension Theorem in Carnot Groups -/

section VittoneTheorem

private noncomputable def horizontalRay {G : Type*} [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]
    (e : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) (t : ℝ) : G :=
  CarnotGroup.horizontalEmbed (t • e)

private lemma horizontalRay_isometry {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]
    {e : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))} (he_norm : ‖e‖ = 1) :
    Isometry (horizontalRay e) := by
  refine Isometry.of_dist_eq fun t₁ t₂ ↦ ?_
  have hsub : (horizontalRay e t₁)⁻¹ * horizontalRay e t₂ = horizontalRay e (t₂ - t₁) := by
    rw [horizontalRay, horizontalRay, horizontalRay, ← CarnotGroup.horizontalEmbed_neg,
      ← neg_smul, ← CarnotGroup.horizontalEmbed_add_smul (-t₁) t₂ e, neg_add_eq_sub]
  rw [CarnotGroup.dist_eq_homNorm, hsub, horizontalRay, CarnotGroup.homNorm_horizontalEmbed,
    norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_sub_comm, Real.dist_eq]

private lemma isClosed_and_hom_of_horizontalRay {G : Type*} [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]
    {H : Subgroup G} {e : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))} (he_norm : ‖e‖ = 1)
    (hH_eq : (H : Set G) = Set.range (horizontalRay e)) :
    IsClosed (H : Set G) ∧ IsHomogeneousSubgroup H := by
  refine ⟨hH_eq ▸ (Isometry.isClosedEmbedding (horizontalRay_isometry he_norm)).isClosed_range,
    isHomogeneousSubgroup_iff.mpr fun r hr x hx ↦ ?_⟩
  change x ∈ (H : Set G) at hx
  rw [hH_eq] at hx
  obtain ⟨t, rfl⟩ := hx
  change HomogeneousGroup.dilation r (horizontalRay e t) ∈ (H : Set G)
  rw [hH_eq]
  refine ⟨r * t, ?_⟩
  simp only [horizontalRay, mul_smul]
  exact CarnotGroup.horizontalEmbed_smul hr.le (t • e)

private lemma exists_splitting_coord_clm {G : Type*} [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]
    {N H : Subgroup G} [N.Normal] (hN_closed : IsClosed (N : Set G))
    (hsplit : IsGroupSplitting N H) {e : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))}
    (he_norm : ‖e‖ = 1) (hH_eq : (H : Set G) = Set.range (horizontalRay e)) :
    ∃ (τ : G → ℝ) (ℓ : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) →L[ℝ] ℝ),
      (∀ g : G, horizontalRay e (τ g) = splitProjRight hsplit g) ∧
      (∀ t : ℝ, τ (horizontalRay e t) = t) ∧
      (∀ g₁ g₂ : G, τ (g₁ * g₂) = τ g₁ + τ g₂) ∧
      (∀ g : G, τ g = 0 ↔ g ∈ N) ∧
      (∀ g : G, τ g = ℓ (CarnotGroup.piOne g)) := by
  have hisom := horizontalRay_isometry he_norm
  have hmem : ∀ g : G, ∃ t : ℝ, horizontalRay e t = splitProjRight hsplit g := fun g ↦ by
    have hs := splitProjRight_mem hsplit g
    rwa [← SetLike.mem_coe, hH_eq] at hs
  let τ : G → ℝ := fun g ↦ (hmem g).choose
  have hτ_eq : ∀ g : G, horizontalRay e (τ g) = splitProjRight hsplit g :=
    fun g ↦ (hmem g).choose_spec
  have hτ_ray : ∀ t : ℝ, τ (horizontalRay e t) = t := fun t ↦ by
    apply hisom.injective
    have ht_H : horizontalRay e t ∈ H := by
      rw [← SetLike.mem_coe, hH_eq]
      exact ⟨t, rfl⟩
    rw [hτ_eq, splitProjRight_of_mem_right hsplit ht_H]
  have hτ_mul : ∀ g₁ g₂ : G, τ (g₁ * g₂) = τ g₁ + τ g₂ := fun g₁ g₂ ↦ by
    apply hisom.injective
    rw [hτ_eq, splitProjRight_mul hsplit, ← hτ_eq g₁, ← hτ_eq g₂,
      horizontalRay, horizontalRay, horizontalRay,
      ← CarnotGroup.horizontalEmbed_add_smul (τ g₁) (τ g₂) e]
  have hτ_one : τ 1 = 0 := by
    have h0 := hτ_mul 1 1
    rw [mul_one] at h0
    linarith
  have hτ_inv : ∀ g : G, τ g⁻¹ = -τ g := fun g ↦ by
    have h0 := hτ_mul g g⁻¹
    rw [mul_inv_cancel, hτ_one] at h0
    linarith
  have hτ_ker : ∀ g : G, τ g = 0 ↔ g ∈ N := fun g ↦ by
    rw [← splitProjRight_eq_one_iff hsplit, ← hτ_eq g]
    refine ⟨fun h ↦ by rw [h, horizontalRay, zero_smul, CarnotGroup.horizontalEmbed_zero],
      fun h ↦ hisom.injective ?_⟩
    simpa [horizontalRay, CarnotGroup.horizontalEmbed_zero] using h
  let τHom : G →* Multiplicative ℝ :=
    { toFun := fun g ↦ Multiplicative.ofAdd (τ g)
      map_one' := by rw [hτ_one, ofAdd_zero]
      map_mul' := fun a b ↦ by rw [hτ_mul, ofAdd_add] }
  have hcomm_ker : ∀ x ∈ commutator G, τ x = 0 := fun x hx ↦ by
    have hle : commutator G ≤ τHom.ker := Subgroup.commutator_le.mpr fun a _ b _ ↦ by
      rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
      change Multiplicative.ofAdd
        (τ a + τ b + (-τ a) + (-τ b)) = 1
      rw [show τ a + τ b + (-τ a) + (-τ b) = 0 by ring, ofAdd_zero]
    have hmem_ker := hle hx
    rw [MonoidHom.mem_ker] at hmem_ker
    simpa [τHom] using hmem_ker
  let ℓ₀ : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) → ℝ :=
    fun v ↦ τ (CarnotGroup.horizontalEmbed v)
  have hτ_pi : ∀ g : G, τ g = ℓ₀ (CarnotGroup.piOne g) := fun g ↦ by
    let x : G := (CarnotGroup.horizontalEmbed (CarnotGroup.piOne g))⁻¹ * g
    have hx_pi : CarnotGroup.piOne x = 0 := by
      simp [x, CarnotGroup.piOne_mul, CarnotGroup.piOne_inv, CarnotGroup.piOne_horizontalEmbed]
    have hx_0 := hcomm_ker x (CarnotGroup.ker_piOne_le_commutator hx_pi)
    rw [hτ_mul, hτ_inv] at hx_0
    change -ℓ₀ (CarnotGroup.piOne g) + τ g = 0 at hx_0
    linarith
  have hℓ₀_add : ∀ u v, ℓ₀ (u + v) = ℓ₀ u + ℓ₀ v := fun u v ↦ by
    have h1 := hτ_pi (CarnotGroup.horizontalEmbed u * CarnotGroup.horizontalEmbed v)
    rw [CarnotGroup.piOne_mul, CarnotGroup.piOne_horizontalEmbed,
      CarnotGroup.piOne_horizontalEmbed, hτ_mul] at h1
    exact h1.symm
  let ℓAdd : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) →+ ℝ :=
    { toFun := ℓ₀
      map_zero' := by
        have h0 := hℓ₀_add 0 0
        rw [zero_add] at h0
        linarith
      map_add' := hℓ₀_add }
  have hker_closed : IsClosed {v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) | ℓ₀ v = 0} := by
    have heq : {v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) | ℓ₀ v = 0} =
        CarnotGroup.horizontalEmbed ⁻¹' (N : Set G) := by
      ext v
      exact hτ_ker (CarnotGroup.horizontalEmbed v)
    rw [heq]
    exact hN_closed.preimage CarnotGroup.continuous_horizontalEmbed
  have hℓ₀_smul_ray : ∀ c : ℝ, ℓ₀ (c • e) = c := fun c ↦ hτ_ray c
  have hker_smul : ∀ (r : ℝ) (v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))),
      ℓ₀ v = 0 → ℓ₀ (r • v) = 0 := fun r v hv ↦ by
    have hrat : ∀ q : ℚ, ℓ₀ ((q : ℝ) • v) = 0 := fun q ↦ by
      have hq := map_rat_smul ℓAdd q v
      change ℓ₀ ((q : ℝ) • v) = q • ℓ₀ v at hq
      rw [hq, hv, Rat.smul_def, mul_zero]
    have hr_cl : r ∈ closure (Set.range ((↑) : ℚ → ℝ)) := by
      rw [Rat.denseRange_cast.closure_range]
      exact mem_univ r
    have hcont : Continuous (fun t : ℝ ↦ t • v) := continuous_id.smul continuous_const
    have himg : r • v ∈ closure (Set.range fun q : ℚ ↦ (q : ℝ) • v) := by
      have h1 := image_closure_subset_closure_image hcont ⟨r, hr_cl, rfl⟩
      rw [← Set.range_comp] at h1
      exact h1
    have hsub : closure (Set.range fun q : ℚ ↦ (q : ℝ) • v) ⊆
        {w : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) | ℓ₀ w = 0} :=
      hker_closed.closure_subset_iff.mpr (Set.range_subset_iff.mpr hrat)
    exact hsub himg
  have hℓ₀_smul : ∀ (r : ℝ) (v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))),
      ℓ₀ (r • v) = r * ℓ₀ v := fun r v ↦ by
    have hker_v : ℓ₀ (v - ℓ₀ v • e) = 0 := by
      rw [sub_eq_add_neg, hℓ₀_add]
      have hneg := ℓAdd.map_neg (ℓ₀ v • e)
      change ℓ₀ (-(ℓ₀ v • e)) = -ℓ₀ (ℓ₀ v • e) at hneg
      rw [hneg, hℓ₀_smul_ray, add_neg_cancel]
    have hdecomp : r • v = r • (v - ℓ₀ v • e) + (r * ℓ₀ v) • e := by
      rw [smul_sub, smul_smul, sub_add_cancel]
    rw [hdecomp, hℓ₀_add, hker_smul r _ hker_v, zero_add, hℓ₀_smul_ray]
  let ℓLin : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) →ₗ[ℝ] ℝ :=
    { toFun := ℓ₀
      map_add' := hℓ₀_add
      map_smul' := fun r v ↦ by simpa [smul_eq_mul] using hℓ₀_smul r v }
  exact ⟨τ, ℓLin.toContinuousLinearMap, hτ_eq, hτ_ray, hτ_mul, hτ_ker, hτ_pi⟩

private lemma isBiLipschitzOnFibers_splitting_coord {G : Type*} [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]
    {H : Subgroup G} {e : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))} (he_norm : ‖e‖ = 1)
    (hH_eq : (H : Set G) = Set.range (horizontalRay e)) (τ : G → ℝ)
    (hτ_ray : ∀ t : ℝ, τ (horizontalRay e t) = t)
    (hτ_mul : ∀ g₁ g₂ : G, τ (g₁ * g₂) = τ g₁ + τ g₂) :
    IsBiLipschitzOnFibers (QuotientGroup.mk : G → G ⧸ H) τ 1 := by
  have hisom := horizontalRay_isometry he_norm
  have hτ_inv : ∀ g : G, τ g⁻¹ = -τ g := fun g ↦ by
    have h1 : τ (1 : G) = 0 := by
      have hh := hτ_mul 1 1
      rw [mul_one] at hh
      linarith
    have h0 := hτ_mul g g⁻¹
    rw [mul_inv_cancel, h1] at h0
    linarith
  rw [isBiLipschitzOnFibers_iff]
  refine ⟨le_rfl, fun q ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    intro c
    have hmem : horizontalRay e (c - τ g) ∈ H := by
      rw [← SetLike.mem_coe, hH_eq]
      exact ⟨c - τ g, rfl⟩
    refine ⟨⟨g * horizontalRay e (c - τ g), ?_⟩, ?_⟩
    · change (QuotientGroup.mk : G → G ⧸ H) _ = QuotientGroup.mk g
      rw [QuotientGroup.eq]
      simpa only [mul_inv_rev, inv_mul_cancel_right] using H.inv_mem hmem
    · dsimp only
      rw [hτ_mul, hτ_ray, add_sub_cancel]
  · intro x₁ hx₁ x₂ hx₂
    have hmk : (QuotientGroup.mk : G → G ⧸ H) x₁ = QuotientGroup.mk x₂ := hx₁.trans hx₂.symm
    have hmem : x₁⁻¹ * x₂ ∈ (H : Set G) := QuotientGroup.eq.mp hmk
    rw [hH_eq] at hmem
    obtain ⟨t, ht⟩ := hmem
    have hdist : dist x₁ x₂ = |t| := by
      calc dist x₁ x₂
        _ = dist (1 : G) (x₁⁻¹ * x₂) := by
            rw [CarnotGroup.dist_one_left, ← CarnotGroup.dist_eq_homNorm]
        _ = dist (horizontalRay e 0) (horizontalRay e t) := by
            rw [ht, horizontalRay, zero_smul, CarnotGroup.horizontalEmbed_zero]
        _ = dist (0 : ℝ) t := hisom.dist_eq 0 t
        _ = |t| := by rw [Real.dist_eq, zero_sub, abs_neg]
    have hτ_diff : dist (τ x₁) (τ x₂) = |t| := by
      rw [Real.dist_eq, abs_sub_comm]
      have hτt : τ x₂ - τ x₁ = t := by
        calc τ x₂ - τ x₁ = -τ x₁ + τ x₂ := by ring
          _ = τ x₁⁻¹ + τ x₂ := by rw [hτ_inv]
          _ = τ (x₁⁻¹ * x₂) := (hτ_mul _ _).symm
          _ = τ (horizontalRay e t) := by rw [ht]
          _ = t := hτ_ray t
      rw [hτt]
    rw [inv_one, one_mul, hdist, hτ_diff]
    exact ⟨le_rfl, le_rfl⟩

private lemma smoothHomNorm_splitProjLeft_cone_lip {G : Type*} [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]
    {N H : Subgroup G} (hN_hom : IsHomogeneousSubgroup N)
    (hH_hom : IsHomogeneousSubgroup H) (hsplit : IsGroupSplitting N H)
    {e : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))} (he_norm : ‖e‖ = 1)
    (τ : G → ℝ) (ℓ : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) →L[ℝ] ℝ)
    (hτ_eq : ∀ g : G, horizontalRay e (τ g) = splitProjRight hsplit g)
    (hτ_mul : ∀ g₁ g₂ : G, τ (g₁ * g₂) = τ g₁ + τ g₂)
    (hτ_pi : ∀ g : G, τ g = ℓ (CarnotGroup.piOne g))
    {k₀ k_ρ β : ℝ} (hk₀ : 1 ≤ k₀) (hπ₁ : IsLipschitzAtOne (splitProjLeft hsplit) k₀)
    (hk_ρ : 1 ≤ k_ρ)
    (hsm_bilip : ∀ x : G,
      k_ρ⁻¹ * dist (1 : G) x ≤ smoothHomNorm x ∧ smoothHomNorm x ≤ k_ρ * dist (1 : G) x)
    (hβ : 0 ≤ β) :
    ∃ k_δ : ℝ, 0 ≤ k_δ ∧ ∀ w₁ w₂ : G,
      |τ w₁| ≤ β * smoothHomNorm (splitProjLeft hsplit w₁) →
      |τ w₂| ≤ β * smoothHomNorm (splitProjLeft hsplit w₂) →
      |smoothHomNorm (splitProjLeft hsplit w₁) - smoothHomNorm (splitProjLeft hsplit w₂)| ≤
        k_δ * dist w₁ w₂ := by
  let δ₀ : G → ℝ := fun w ↦ smoothHomNorm (splitProjLeft hsplit w)
  have hτ_cont : Continuous τ := by
    rw [show τ = fun g ↦ ℓ (CarnotGroup.piOne g) from funext hτ_pi]
    exact ℓ.continuous.comp CarnotGroup.continuous_piOne
  have hτ_one : τ 1 = 0 := by simp [hτ_pi]
  have hτ_dil : ∀ {r : ℝ}, 0 ≤ r → ∀ w : G, τ (HomogeneousGroup.dilation r w) = r * τ w := by
    intro r hr w
    rw [hτ_pi, CarnotGroup.piOne_dilation hr, map_smul, smul_eq_mul, ← hτ_pi]
  have hδ_dil : ∀ {r : ℝ}, 0 ≤ r → ∀ w : G,
      δ₀ (HomogeneousGroup.dilation r w) = r * δ₀ w := by
    intro r hr w
    rcases hr.eq_or_lt with rfl | hpos
    · simp [δ₀]
    · simp only [δ₀, splitProjLeft_dilation hN_hom hH_hom hsplit hpos, smoothHomNorm_dilation hr]
  have hray_neg : ∀ t : ℝ, horizontalRay e (-t) = (horizontalRay e t)⁻¹ := fun t ↦ by
    rw [horizontalRay, horizontalRay, neg_smul, CarnotGroup.horizontalEmbed_neg]
  have hsplitL_eq : ∀ w : G, splitProjLeft hsplit w = w * horizontalRay e (-τ w) := fun w ↦ by
    rw [hray_neg, hτ_eq]
    nth_rw 2 [← splitProjLeft_mul_splitProjRight hsplit w]
    rw [mul_inv_cancel_right]
  have hδ_cont : Continuous δ₀ := by
    rw [show δ₀ = fun w ↦ smoothHomNorm (w * horizontalRay e (-τ w)) from
      funext fun w ↦ by simp [δ₀, hsplitL_eq]]
    exact continuous_smoothHomNorm.comp
      (continuous_id.mul ((horizontalRay_isometry he_norm).continuous.comp hτ_cont.neg))
  let E := Fin (HomogeneousGroup.dim G) → ℝ
  let τHom : G →* Multiplicative ℝ :=
    { toFun := fun g ↦ Multiplicative.ofAdd (τ g)
      map_one' := by rw [hτ_one, ofAdd_zero]
      map_mul' := fun a b ↦ by rw [hτ_mul, ofAdd_add] }
  have hτHom_cont : Continuous τHom :=
    (Homeomorph.ofAdd : ℝ ≃ₜ Multiplicative ℝ).continuous.comp hτ_cont
  have hτ_cd : ContDiff ℝ ∞ (fun u : E ↦ τ (HomogeneousGroup.coords.symm u)) :=
    contDiff_coords_of_continuous_monoidHom_real τHom hτHom_cont
  let m : E × E → E := fun p ↦
    HomogeneousGroup.coords (HomogeneousGroup.coords.symm p.1 * HomogeneousGroup.coords.symm p.2)
  let rCoords : ℝ → E := fun t ↦ HomogeneousGroup.coords (horizontalRay e t)
  let splitLeftCoords : E → E := fun u ↦ m (u, rCoords (-τ (HomogeneousGroup.coords.symm u)))
  have hm_cd : ContDiff ℝ ∞ m := SmoothHomogeneousGroup.contDiff_mul_coords.of_le le_top
  have hrCoords_cd : ContDiff ℝ ∞ rCoords :=
    (CarnotGroup.contDiff_coords_horizontalEmbed.of_le le_top).comp
      (contDiff_id.smul contDiff_const)
  have hsL_cd : ContDiff ℝ ∞ splitLeftCoords :=
    hm_cd.comp (contDiff_id.prodMk (hrCoords_cd.comp hτ_cd.neg))
  have hsL_eq : ∀ u : E,
      HomogeneousGroup.coords.symm (splitLeftCoords u) =
        splitProjLeft hsplit (HomogeneousGroup.coords.symm u) := fun u ↦ by
    simp [splitLeftCoords, m, rCoords, hsplitL_eq]
  have hδ_cd_at : ∀ u : E, splitProjLeft hsplit (HomogeneousGroup.coords.symm u) ≠ 1 →
      ContDiffAt ℝ 1 (fun v : E ↦ δ₀ (HomogeneousGroup.coords.symm v)) u := by
    intro u hu
    have hne : splitLeftCoords u ≠ 0 := fun h0 ↦ hu <| by
      rw [← hsL_eq u, h0, HomogeneousGroup.coords_symm_zero]
    have houter : ContDiffAt ℝ ∞
        (fun v : E ↦ smoothHomNorm (HomogeneousGroup.coords.symm v)) (splitLeftCoords u) :=
      (contDiffAt_smoothHomNorm_coords hne).of_le le_top
    have hcomp : ContDiffAt ℝ ∞
        ((fun v : E ↦ smoothHomNorm (HomogeneousGroup.coords.symm v)) ∘ splitLeftCoords) u :=
      houter.comp u hsL_cd.contDiffAt
    have heq : (fun v : E ↦ δ₀ (HomogeneousGroup.coords.symm v)) =
        (fun v : E ↦ smoothHomNorm (HomogeneousGroup.coords.symm v)) ∘ splitLeftCoords :=
      funext fun v ↦ by simp [δ₀, hsL_eq]
    rw [heq]
    exact hcomp.of_le (by simp)
  let A : Set G :=
    {w : G | |τ w| ≤ β * δ₀ w ∧ 1 / 2 ≤ dist (1 : G) w ∧ dist (1 : G) w ≤ 1}
  have hA_closed : IsClosed A :=
    (isClosed_le hτ_cont.abs (continuous_const.mul hδ_cont)).inter
      ((isClosed_le continuous_const (continuous_const.dist continuous_id)).inter
        (isClosed_le (continuous_const.dist continuous_id) continuous_const))
  have hA_comp : IsCompact A :=
    (isCompact_closedBall (1 : G) 1).of_isClosed_subset hA_closed fun w hw ↦ by
      rw [mem_closedBall, dist_comm]; exact hw.2.2
  have hA_ne : ∀ w ∈ A, splitProjLeft hsplit w ≠ 1 := fun w hw h1 ↦ by
    have hδ0 : δ₀ w = 0 := by simp [δ₀, h1]
    have hτ0 : τ w = 0 := abs_nonpos_iff.mp (by nlinarith [hw.1])
    have hR1 : splitProjRight hsplit w = 1 := by
      rw [← hτ_eq w, hτ0, horizontalRay, zero_smul, CarnotGroup.horizontalEmbed_zero]
    have hw1 : w = 1 := by rw [← splitProjLeft_mul_splitProjRight hsplit w, h1, hR1, mul_one]
    have hd0 : dist (1 : G) w = 0 := by rw [hw1, dist_self]
    linarith [hw.2.1]
  let S_c : Set E := HomogeneousGroup.coords '' A
  have hSc_comp : IsCompact S_c := hA_comp.image HomogeneousGroup.coords.continuous
  have hloc : LocallyLipschitzOn S_c (fun v : E ↦ δ₀ (HomogeneousGroup.coords.symm v)) := by
    rintro u ⟨w, hwA, rfl⟩
    obtain ⟨K_u, t, ht, hft⟩ :=
      (hδ_cd_at (HomogeneousGroup.coords w) (by simpa using hA_ne w hwA)).exists_lipschitzOnWith
    exact ⟨K_u, t, nhdsWithin_le_nhds ht, hft⟩
  obtain ⟨K_c, hK_c⟩ := hloc.exists_lipschitzOnWith_of_compact hSc_comp
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_coords_lip_on_closedBall_one (G := G)
  let K_A : ℝ := (K_c : ℝ) * C₀
  have hA_lip : ∀ u₁ ∈ A, ∀ u₂ ∈ A, |δ₀ u₁ - δ₀ u₂| ≤ K_A * dist u₁ u₂ := by
    intro u₁ hu₁ u₂ hu₂
    have h1 := hK_c.dist_le_mul (HomogeneousGroup.coords u₁) ⟨u₁, hu₁, rfl⟩
      (HomogeneousGroup.coords u₂) ⟨u₂, hu₂, rfl⟩
    simp only [HomogeneousGroup.coords.symm_apply_apply, dist_eq_norm, Real.norm_eq_abs] at h1
    have h2 := hC₀ u₁ (mem_closedBall.mpr (by rw [dist_comm]; exact hu₁.2.2))
      u₂ (mem_closedBall.mpr (by rw [dist_comm]; exact hu₂.2.2))
    calc |δ₀ u₁ - δ₀ u₂|
      _ ≤ (K_c : ℝ) * ‖HomogeneousGroup.coords u₁ - HomogeneousGroup.coords u₂‖ := h1
      _ ≤ (K_c : ℝ) * (C₀ * dist u₁ u₂) := mul_le_mul_of_nonneg_left h2 K_c.coe_nonneg
      _ = K_A * dist u₁ u₂ := by ring
  let C_δ : ℝ := k_ρ * k₀
  have hC_δ_pos : 0 < C_δ := by positivity
  have hδ_le : ∀ w : G, δ₀ w ≤ C_δ * dist (1 : G) w := fun w ↦ by
    calc δ₀ w ≤ k_ρ * dist (1 : G) (splitProjLeft hsplit w) := (hsm_bilip _).2
      _ ≤ k_ρ * (k₀ * dist (1 : G) w) :=
          mul_le_mul_of_nonneg_left (isLipschitzAtOne_iff.mp hπ₁ w) (by positivity)
      _ = C_δ * dist (1 : G) w := by ring
  let k_δ : ℝ := max K_A (2 * C_δ)
  have hk_δ_nn : 0 ≤ k_δ := le_trans (by positivity) (le_max_right _ _)
  have hle : ∀ w₁ w₂ : G, dist (1 : G) w₂ ≤ dist (1 : G) w₁ →
      |τ w₁| ≤ β * δ₀ w₁ → |τ w₂| ≤ β * δ₀ w₂ → |δ₀ w₁ - δ₀ w₂| ≤ k_δ * dist w₁ w₂ := by
    intro w₁ w₂ hdist_le hcone₁ hcone₂
    by_cases hw₁ : w₁ = 1
    · have hd2 : dist (1 : G) w₂ = 0 :=
        le_antisymm (by rw [hw₁, dist_self] at hdist_le; exact hdist_le) dist_nonneg
      have hw₂ : w₂ = 1 := (dist_eq_zero.mp hd2).symm
      simp [hw₁, hw₂]
    · have hr₁_pos : 0 < dist (1 : G) w₁ := dist_pos.mpr (Ne.symm hw₁)
      let r₁ : ℝ := dist (1 : G) w₁
      let u₁ : G := HomogeneousGroup.dilation r₁⁻¹ w₁
      let u₂ : G := HomogeneousGroup.dilation r₁⁻¹ w₂
      have hu₁_dist : dist (1 : G) u₁ = 1 := by
        change CarnotGroup.homNorm (HomogeneousGroup.dilation r₁⁻¹ w₁) = 1
        rw [CarnotGroup.homNorm_dilation (inv_pos.mpr hr₁_pos).le, CarnotGroup.homNorm_def,
          inv_mul_cancel₀ hr₁_pos.ne']
      have hu₂_dist : dist (1 : G) u₂ ≤ 1 := by
        change CarnotGroup.homNorm (HomogeneousGroup.dilation r₁⁻¹ w₂) ≤ 1
        rw [CarnotGroup.homNorm_dilation (inv_pos.mpr hr₁_pos).le, CarnotGroup.homNorm_def]
        exact (inv_mul_le_iff₀ hr₁_pos).mpr (by simpa only [mul_one] using hdist_le)
      have hu₁_cone : |τ u₁| ≤ β * δ₀ u₁ := by
        dsimp [u₁]
        rw [hτ_dil (inv_pos.mpr hr₁_pos).le, hδ_dil (inv_pos.mpr hr₁_pos).le, abs_mul,
          abs_of_pos (inv_pos.mpr hr₁_pos)]
        nlinarith [inv_pos.mpr hr₁_pos]
      have hu₂_cone : |τ u₂| ≤ β * δ₀ u₂ := by
        dsimp [u₂]
        rw [hτ_dil (inv_pos.mpr hr₁_pos).le, hδ_dil (inv_pos.mpr hr₁_pos).le, abs_mul,
          abs_of_pos (inv_pos.mpr hr₁_pos)]
        nlinarith [inv_pos.mpr hr₁_pos]
      have hu₁_A : u₁ ∈ A := ⟨hu₁_cone, by linarith, hu₁_dist.le⟩
      have hscale_diff : |δ₀ w₁ - δ₀ w₂| = r₁ * |δ₀ u₁ - δ₀ u₂| := by
        have hw₁' : w₁ = HomogeneousGroup.dilation r₁ u₁ :=
          (HomogeneousGroup.dilation_dilation_inv hr₁_pos w₁).symm
        have hw₂' : w₂ = HomogeneousGroup.dilation r₁ u₂ :=
          (HomogeneousGroup.dilation_dilation_inv hr₁_pos w₂).symm
        nth_rw 1 [hw₁', hw₂']
        rw [hδ_dil hr₁_pos.le, hδ_dil hr₁_pos.le, ← mul_sub, abs_mul, abs_of_pos hr₁_pos]
      have hscale_dist : dist u₁ u₂ = r₁⁻¹ * dist w₁ w₂ := by
        dsimp [u₁, u₂]
        exact CarnotGroup.dist_dilation (inv_pos.mpr hr₁_pos).le w₁ w₂
      have hu_bound : |δ₀ u₁ - δ₀ u₂| ≤ k_δ * dist u₁ u₂ := by
        by_cases hhalf : 1 / 2 ≤ dist (1 : G) u₂
        · exact (hA_lip u₁ hu₁_A u₂ ⟨hu₂_cone, hhalf, hu₂_dist⟩).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
        · push Not at hhalf
          have hdu : 1 / 2 ≤ dist u₁ u₂ := by
            have htri := dist_triangle (1 : G) u₂ u₁
            rw [hu₁_dist, dist_comm u₂ u₁] at htri
            linarith
          have h1_le : δ₀ u₁ ≤ C_δ := (hδ_le u₁).trans (by rw [hu₁_dist, mul_one])
          have h2_le : δ₀ u₂ ≤ C_δ :=
            (hδ_le u₂).trans
              ((mul_le_mul_of_nonneg_left hu₂_dist hC_δ_pos.le).trans (by rw [mul_one]))
          have hdiff_le : |δ₀ u₁ - δ₀ u₂| ≤ C_δ :=
            abs_sub_le_iff.mpr ⟨by linarith [smoothHomNorm_nonneg (splitProjLeft hsplit u₂)],
              by linarith [smoothHomNorm_nonneg (splitProjLeft hsplit u₁)]⟩
          calc |δ₀ u₁ - δ₀ u₂| ≤ C_δ := hdiff_le
            _ = (2 * C_δ) * (1 / 2) := by ring
            _ ≤ (2 * C_δ) * dist u₁ u₂ := mul_le_mul_of_nonneg_left hdu (by positivity)
            _ ≤ k_δ * dist u₁ u₂ := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
      rw [hscale_diff]
      calc r₁ * |δ₀ u₁ - δ₀ u₂| ≤ r₁ * (k_δ * dist u₁ u₂) :=
            mul_le_mul_of_nonneg_left hu_bound hr₁_pos.le
        _ = k_δ * (r₁ * (r₁⁻¹ * dist w₁ w₂)) := by rw [hscale_dist]; ring
        _ = k_δ * dist w₁ w₂ := by
            rw [← mul_assoc r₁ r₁⁻¹ (dist w₁ w₂), mul_inv_cancel₀ hr₁_pos.ne', one_mul]
  exact ⟨k_δ, hk_δ_nn, fun w₁ w₂ h1 h2 ↦
    (le_total (dist (1 : G) w₂) (dist (1 : G) w₁)).elim
      (fun h ↦ hle w₁ w₂ h h1 h2)
      (fun h ↦ by simpa only [abs_sub_comm, dist_comm] using hle w₂ w₁ h h2 h1)⟩

/-- **Theorem `[Vittone]`** (`2023_10_02-DD_LD.tex`, `\label{Level sets and extensions in groups}`):
in a Carnot group `G = N ⋊ H` splitting into a closed normal subgroup `N` and a one-dimensional
horizontal subgroup `H = {horizontalEmbed (t • e) | t ∈ ℝ}` (`‖e‖ = 1`), a nonempty subset
`S ⊆ G` is the graph `partialIntrinsicGraph ψ` of a partial FSSC intrinsically Lipschitz map
`ψ : U ⊆ N → H` if and only if `S ⊆ f ⁻¹' {0}` for some Lipschitz map `f : G → ℝ` that is
bi-Lipschitz on `H`-fibers `QuotientGroup.mk ⁻¹' {q}`. -/
theorem theorem_vittone {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G] [TauCeti.IsGeodesicSpace G]
    {N H : Subgroup G} [N.Normal] (hN_closed : IsClosed (N : Set G))
    (hsplit : IsGroupSplitting N H)
    {e : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))} (he_norm : ‖e‖ = 1)
    (hH_eq : (H : Set G) = Set.range (fun t : ℝ ↦ CarnotGroup.horizontalEmbed (t • e)))
    {S : Set G} (hS_ne : S.Nonempty) :
    (∃ (U : Set N) (ψ : U → H) (K : ℝ),
        IsPartialFSSCIntrinsicallyLipschitz hsplit ψ K ∧ S = partialIntrinsicGraph ψ) ↔
      (∃ (f : G → ℝ) (K : ℝ),
        (∀ x₁ x₂ : G, |f x₁ - f x₂| ≤ K * dist x₁ x₂) ∧
        IsBiLipschitzOnFibers (QuotientGroup.mk : G → G ⧸ H) f K ∧
        S ⊆ f ⁻¹' {0}) := by
  have hd : IsLeftInvariantDist (dist : G → G → ℝ) :=
    isLeftInvariantDist_iff.mpr fun x y g ↦ CarnotGroup.dist_mul_left g x y
  constructor
  · rintro ⟨U, ψ, L, hψ, hS_eq⟩
    obtain ⟨hH_closed, hH_hom⟩ := isClosed_and_hom_of_horizontalRay he_norm hH_eq
    obtain ⟨τ, ℓ, hτ_eq, hτ_ray, hτ_mul, hτ_ker, hτ_pi⟩ :=
      exists_splitting_coord_clm hN_closed hsplit he_norm hH_eq
    have hN_hom : IsHomogeneousSubgroup N := isHomogeneousSubgroup_iff.mpr fun r hr n hn ↦
      (hτ_ker _).mp <| by
        rw [hτ_pi, CarnotGroup.piOne_dilation hr.le, map_smul, smul_eq_mul, ← hτ_pi,
          (hτ_ker _).mpr hn, mul_zero]
    obtain ⟨_, ⟨k₀, hk₀, hπ₁⟩⟩ := ideaCarnot_i hN_closed hH_closed hN_hom hH_hom hsplit
    let k : ℝ := max k₀ (max 1 ‖ℓ‖)
    have hk_ge : 1 ≤ k := (le_max_left 1 ‖ℓ‖).trans (le_max_right _ _)
    have hk₀_le : k₀ ≤ k := le_max_left _ _
    have hτ_lip : ∀ x₁ x₂ : G, |τ x₁ - τ x₂| ≤ k * dist x₁ x₂ := fun x₁ x₂ ↦ by
      have h1 : |τ x₁ - τ x₂| ≤ ‖ℓ‖ * ‖CarnotGroup.piOne x₁ - CarnotGroup.piOne x₂‖ := by
        rw [hτ_pi, hτ_pi, ← map_sub, ← Real.norm_eq_abs]
        exact ℓ.le_opNorm _
      have h2 : ‖CarnotGroup.piOne x₁ - CarnotGroup.piOne x₂‖ ≤ dist x₁ x₂ := by
        have hp := CarnotGroup.lipschitzWith_piOne.dist_le_mul x₁ x₂
        rwa [NNReal.coe_one, one_mul, dist_eq_norm] at hp
      calc |τ x₁ - τ x₂| ≤ ‖ℓ‖ * dist x₁ x₂ :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        _ ≤ k * dist x₁ x₂ := mul_le_mul_of_nonneg_right
            ((le_max_right 1 ‖ℓ‖).trans (le_max_right _ _)) dist_nonneg
    have hτ_fib : IsBiLipschitzOnFibers (QuotientGroup.mk : G → G ⧸ H) τ k :=
      (isBiLipschitzOnFibers_splitting_coord he_norm hH_eq τ hτ_ray hτ_mul).mono hk_ge
    let φ_level : ℝ → G ⧸ H → G := fun τ₀ ↦ standardSection hsplit (horizontalRay e τ₀)
    have hlevel_ils : ∀ τ₀ : ℝ,
        IsIntrinsicallyLipschitz (QuotientGroup.mk : G → G ⧸ H) (φ_level τ₀) k := fun τ₀ ↦
      (ideaCarnot_ii_of_isLipschitzAtOne hd hsplit hk₀ hπ₁ (horizontalRay e τ₀)).1.mono hk₀_le
    have hτ_inv : ∀ g : G, τ g⁻¹ = -τ g := fun g ↦ by
      have h1 : τ (1 : G) = 0 := by simp [hτ_pi]
      have h0 := hτ_mul g g⁻¹
      rw [mul_inv_cancel, h1] at h0
      linarith
    have hlevel_range : ∀ τ₀ : ℝ, Set.range (φ_level τ₀) = τ ⁻¹' {τ₀} := fun τ₀ ↦ by
      dsimp [φ_level]
      rw [range_standardSection hsplit (horizontalRay e τ₀)]
      ext x
      simp only [Set.mem_image, SetLike.mem_coe, Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨?_, fun hx ↦ ⟨(horizontalRay e τ₀)⁻¹ * x, ?_, mul_inv_cancel_left _ _⟩⟩
      · rintro ⟨n, hn, rfl⟩
        rw [hτ_mul, hτ_ray, (hτ_ker n).mpr hn, add_zero]
      · exact (hτ_ker _).mp (by rw [hτ_mul, hτ_inv, hτ_ray, hx, neg_add_cancel])
    obtain ⟨hφ_ils, hφ_range⟩ := partial_ideaCarnot_iii_of_isLipschitzAtOne hd hsplit hk₀ hπ₁ hψ
    let L_ext : ℝ := (L + 1) * k₀
    have hL_ext_nn : 0 ≤ L_ext := by positivity [hψ.pos]
    obtain ⟨k_ρ, hk_ρ, hsm_bilip⟩ := exists_biLipschitz_smoothHomNorm (G := G)
    let ρ : G → G → ℝ := fun x y ↦ smoothHomNorm (x⁻¹ * y)
    have hρ_cont : ∀ x₀ : G, Continuous (ρ x₀) := fun x₀ ↦
      continuous_smoothHomNorm.comp (continuous_const.mul continuous_id)
    have hρ_bilip : ∀ x y : G, k_ρ⁻¹ * dist x y ≤ ρ x y ∧ ρ x y ≤ k_ρ * dist x y := fun x y ↦ by
      simpa only [CarnotGroup.dist_one_left, ← CarnotGroup.dist_eq_homNorm] using
        hsm_bilip (x⁻¹ * y)
    obtain ⟨k_δ, _, hcone⟩ := smoothHomNorm_splitProjLeft_cone_lip hN_hom hH_hom hsplit he_norm
      τ ℓ hτ_eq hτ_mul hτ_pi hk₀ hπ₁ hk_ρ hsm_bilip (by positivity : 0 ≤ 2 * k * k_ρ * L_ext)
    have hshift : ∀ (τ₀ : ℝ) (x₀ : G), τ x₀ = τ₀ → ∀ x : G,
        x₀⁻¹ * φ_level τ₀ (QuotientGroup.mk x) = splitProjLeft hsplit (x₀⁻¹ * x) := by
      intro τ₀ x₀ hx₀ x
      let h₀ : G := horizontalRay e τ₀
      let n₀ : G := splitProjLeft hsplit x₀
      have hh₀ : splitProjRight hsplit x₀ = h₀ := by rw [← hτ_eq x₀, hx₀]
      have hx₀_eq : n₀ * h₀ = x₀ := by
        simpa only [n₀, hh₀] using splitProjLeft_mul_splitProjRight hsplit x₀
      have hn₀ : n₀ ∈ N := splitProjLeft_mem hsplit x₀
      let n₁ : G := splitProjLeft hsplit (x₀⁻¹ * x)
      let h₁ : G := splitProjRight hsplit (x₀⁻¹ * x)
      have hN_norm : N.Normal := inferInstance
      have hconj_N : h₀⁻¹ * n₀ * h₀ ∈ N := by
        simpa only [inv_inv] using hN_norm.conj_mem n₀ hn₀ h₀⁻¹
      have hfac : h₀⁻¹ * x = ((h₀⁻¹ * n₀ * h₀) * n₁) * h₁ := by
        have hx1 : x = n₀ * h₀ * (n₁ * h₁) := by
          rw [hx₀_eq, splitProjLeft_mul_splitProjRight, mul_inv_cancel_left]
        nth_rw 1 [hx1]
        group
      have hsL_h₀ : splitProjLeft hsplit (h₀⁻¹ * x) = (h₀⁻¹ * n₀ * h₀) * n₁ :=
        (splitProj_unique hsplit (N.mul_mem hconj_N (splitProjLeft_mem hsplit _))
          (splitProjRight_mem hsplit _) hfac).1
      dsimp [φ_level]
      rw [standardSection_mk]
      change x₀⁻¹ * (h₀ * splitProjLeft hsplit (h₀⁻¹ * x)) = n₁
      rw [hsL_h₀, ← hx₀_eq]
      group
    have hδ_lip : ∀ (τ₀ : ℝ) (x₀ : G), τ x₀ = τ₀ → ∀ x₁ x₂ : G,
        |τ x₁ - τ₀| ≤ 2 * k * k_ρ * L_ext * ρ x₀ (φ_level τ₀ (QuotientGroup.mk x₁)) →
        |τ x₂ - τ₀| ≤ 2 * k * k_ρ * L_ext * ρ x₀ (φ_level τ₀ (QuotientGroup.mk x₂)) →
        |ρ x₀ (φ_level τ₀ (QuotientGroup.mk x₁)) - ρ x₀ (φ_level τ₀ (QuotientGroup.mk x₂))| ≤
          k_δ * dist x₁ x₂ := by
      intro τ₀ x₀ hx₀ x₁ x₂ h1 h2
      have hτ_sub : ∀ x : G, τ (x₀⁻¹ * x) = τ x - τ₀ := fun x ↦ by
        rw [hτ_mul, hτ_inv, hx₀]; ring
      have hρ_eq : ∀ x : G,
          ρ x₀ (φ_level τ₀ (QuotientGroup.mk x)) =
            smoothHomNorm (splitProjLeft hsplit (x₀⁻¹ * x)) := fun x ↦ by
        dsimp [ρ]
        rw [hshift τ₀ x₀ hx₀ x]
      rw [hρ_eq x₁, hρ_eq x₂, ← CarnotGroup.dist_mul_left x₀⁻¹ x₁ x₂]
      exact hcone (x₀⁻¹ * x₁) (x₀⁻¹ * x₂)
        (by rwa [hτ_sub, ← hρ_eq x₁]) (by rwa [hτ_sub, ← hρ_eq x₂])
    have hY'_ne : ((splitQuotientEquiv hsplit) ⁻¹' U).Nonempty := by
      obtain ⟨s, hs⟩ := hS_ne
      rw [hS_eq, mem_partialIntrinsicGraph_iff] at hs
      obtain ⟨n, _⟩ := hs
      exact ⟨(splitQuotientEquiv hsplit).symm n.1,
        by simpa only [Set.mem_preimage, Equiv.apply_symm_apply] using n.2⟩
    obtain ⟨f, hf_lip, hf_fib, hf_sub⟩ := exists_extension_levelSet_of_cone_dep
      QuotientGroup.isOpenQuotientMap_mk hk_ρ hρ_cont hρ_bilip hτ_lip hτ_fib φ_level hlevel_ils
      hlevel_range hδ_lip hφ_ils hY'_ne
    have hS_sub : S ⊆ f ⁻¹' {0} := by
      rw [hS_eq, ← hφ_range]
      exact hf_sub
    exact ⟨f, 2 * max k k_δ * (k * k_ρ * L_ext + 2), hf_lip, hf_fib, hS_sub⟩
  · rintro ⟨f, K, hf_lip, hf_fib, hS_sub⟩
    obtain ⟨φ, hφ, hφ_range⟩ := exists_section_range_eq_preimage (0 : ℝ)
      (fun x₁ x₂ ↦ by simpa only [Real.dist_eq] using hf_lip x₁ x₂) hf_fib
    obtain ⟨hψ₀, hψ₀_graph⟩ := ideaCarnot_iv hd hsplit hφ
    let ψ₀ := mapOfSection N φ hφ.leftInverse
    let U : Set N := {n : N | (n : G) * (ψ₀ n : G) ∈ S}
    let ψ : U → H := fun n ↦ ψ₀ n.1
    have hS_sub_graph : S ⊆ intrinsicGraph ψ₀ := hS_sub.trans (by rw [← hφ_range, hψ₀_graph])
    refine ⟨U, ψ, (1 + K ^ 2) + 1, hψ₀.restrict U, ?_⟩
    exact (partialIntrinsicGraph_restrict_eq hS_sub_graph).symm

/-- Non-degenerate concrete instantiation of `theorem_vittone` on
`Multiplicative (EuclideanSpace ℝ (Fin 2))` with a diagonal intrinsic graph. -/
theorem vittone_euclidean_witness :
    let _ : Fact (1 ≤ 2) := ⟨by omega⟩
    let G := Multiplicative (EuclideanSpace ℝ (Fin 2))
    ∃ (N H : Subgroup G) (_ : N.Normal) (hN : IsClosed (N : Set G))
      (hsplit : IsGroupSplitting N H) (e : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)))
      (he : ‖e‖ = 1)
      (hH : (H : Set G) = Set.range (fun t : ℝ ↦ CarnotGroup.horizontalEmbed (t • e)))
      (S : Set G) (hS : S.Nonempty) (f : G → ℝ) (K : ℝ),
      (∀ x₁ x₂ : G, |f x₁ - f x₂| ≤ K * dist x₁ x₂) ∧
      IsBiLipschitzOnFibers (QuotientGroup.mk : G → G ⧸ H) f K ∧
      S ⊆ f ⁻¹' {0} := by
  let _ : Fact (1 ≤ 2) := ⟨by omega⟩
  let G := Multiplicative (EuclideanSpace ℝ (Fin 2))
  let eIso : EuclideanSpace ℝ (Fin 2) ≃ᵢ G :=
    { toFun := Multiplicative.ofAdd
      invFun := Multiplicative.toAdd
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl }
  let _ : TauCeti.IsGeodesicSpace G := TauCeti.IsGeodesicSpace.of_isometryEquiv eIso
  have htoAdd_mul : ∀ x y : G,
      Multiplicative.toAdd (x * y) = Multiplicative.toAdd x + Multiplicative.toAdd y :=
    fun _ _ ↦ rfl
  have htoAdd_inv : ∀ x : G, Multiplicative.toAdd x⁻¹ = -Multiplicative.toAdd x :=
    fun _ ↦ rfl
  let N : Subgroup G :=
    { carrier := {g : G | (Multiplicative.toAdd g) 1 = 0}
      mul_mem' := fun {a b} ha hb ↦ by
        change (Multiplicative.toAdd (a * b)) 1 = 0
        have ha' : (Multiplicative.toAdd a) 1 = 0 := ha
        have hb' : (Multiplicative.toAdd b) 1 = 0 := hb
        simp [htoAdd_mul, ha', hb']
      one_mem' := rfl
      inv_mem' := fun {a} ha ↦ by
        change (Multiplicative.toAdd a⁻¹) 1 = 0
        have ha' : (Multiplicative.toAdd a) 1 = 0 := ha
        simp [htoAdd_inv, ha'] }
  let H : Subgroup G :=
    { carrier := {g : G | (Multiplicative.toAdd g) 0 = 0}
      mul_mem' := fun {a b} ha hb ↦ by
        change (Multiplicative.toAdd (a * b)) 0 = 0
        have ha' : (Multiplicative.toAdd a) 0 = 0 := ha
        have hb' : (Multiplicative.toAdd b) 0 = 0 := hb
        simp [htoAdd_mul, ha', hb']
      one_mem' := rfl
      inv_mem' := fun {a} ha ↦ by
        change (Multiplicative.toAdd a⁻¹) 0 = 0
        have ha' : (Multiplicative.toAdd a) 0 = 0 := ha
        simp [htoAdd_inv, ha'] }
  have hmemN : ∀ x : G, x ∈ N ↔ (Multiplicative.toAdd x) 1 = 0 := fun _ ↦ Iff.rfl
  have hmemH : ∀ x : G, x ∈ H ↔ (Multiplicative.toAdd x) 0 = 0 := fun _ ↦ Iff.rfl
  have hN_closed : IsClosed (N : Set G) :=
    isClosed_eq ((continuous_apply 1).comp
      ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
        (Homeomorph.ofAdd : EuclideanSpace ℝ (Fin 2) ≃ₜ G).symm.continuous)) continuous_const
  have hsplit : IsGroupSplitting N H := by
    rw [isGroupSplitting_iff]
    refine ⟨fun g ↦ ?_, ?_⟩
    · let v := Multiplicative.toAdd g
      let n : G := Multiplicative.ofAdd (EuclideanSpace.single 0 (v 0))
      let h : G := Multiplicative.ofAdd (EuclideanSpace.single 1 (v 1))
      refine ⟨n, (hmemN n).mpr (by simp [n]), h, (hmemH h).mpr (by simp [h]), ?_⟩
      apply Multiplicative.toAdd.injective
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [n, h, v, htoAdd_mul]
    · rw [eq_bot_iff]
      rintro g ⟨hgN, hgH⟩
      rw [Subgroup.mem_bot]
      apply Multiplicative.toAdd.injective
      apply PiLp.ext
      intro i
      fin_cases i
      · exact (hmemH g).mp hgH
      · exact (hmemN g).mp hgN
  let e : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) := EuclideanSpace.single 1 1
  have he_norm : ‖e‖ = 1 := by
    simp [e, PiLp.norm_single]
  have hce : ∀ u : EuclideanSpace ℝ (Fin 2),
      CarnotGroup.horizontalEmbed u = Multiplicative.ofAdd u := fun _ ↦ rfl
  have hH_eq : (H : Set G) = Set.range (fun t : ℝ ↦ CarnotGroup.horizontalEmbed (t • e)) := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_range]
    refine ⟨fun hg ↦ ⟨(Multiplicative.toAdd g) 1, ?_⟩, fun ⟨t, ht⟩ ↦ ?_⟩
    · apply Multiplicative.toAdd.injective
      apply PiLp.ext
      intro i
      rw [hce]
      fin_cases i
      · simpa [e] using ((hmemH g).mp hg).symm
      · simp [e]
    · rw [← ht, hce]
      exact (hmemH _).mpr (by simp [e])
  let S : Set G := {g : G | (Multiplicative.toAdd g) 1 = (Multiplicative.toAdd g) 0}
  have hS_ne : S.Nonempty := ⟨1, rfl⟩
  let U : Set N := Set.univ
  let ψ : U → H := fun n ↦ ⟨Multiplicative.ofAdd (EuclideanSpace.single 1
      ((Multiplicative.toAdd (n.1 : G)) 0)),
    (hmemH _).mpr (by simp)⟩
  have hψ : IsPartialFSSCIntrinsicallyLipschitz hsplit ψ 1 := by
    rw [isPartialFSSCIntrinsicallyLipschitz_iff]
    refine ⟨one_pos, ?_⟩
    intro x hx x' hx'
    rw [mem_partialIntrinsicGraph_iff] at hx hx'
    obtain ⟨n₁, rfl⟩ := hx
    obtain ⟨n₂, rfl⟩ := hx'
    let d : ℝ := (Multiplicative.toAdd (n₂.1 : G)) 0 - (Multiplicative.toAdd (n₁.1 : G)) 0
    have hdiff : ((n₁.1 : G) * (ψ n₁ : G))⁻¹ * ((n₂.1 : G) * (ψ n₂ : G)) =
        Multiplicative.ofAdd (EuclideanSpace.single 0 d) *
          Multiplicative.ofAdd (EuclideanSpace.single 1 d) := by
      apply Multiplicative.toAdd.injective
      apply PiLp.ext
      intro i
      have hn₁ : (Multiplicative.toAdd (n₁.1 : G)) 1 = 0 := (hmemN _).mp n₁.1.2
      have hn₂ : (Multiplicative.toAdd (n₂.1 : G)) 1 = 0 := (hmemN _).mp n₂.1.2
      fin_cases i
      · simp [d, ψ, htoAdd_mul, htoAdd_inv, sub_eq_add_neg, add_comm]
      · simp [d, ψ, htoAdd_mul, htoAdd_inv, hn₁, hn₂, sub_eq_add_neg, add_comm]
    have hsp := splitProj_unique hsplit
      ((hmemN _).mpr (by simp))
      ((hmemH _).mpr (by simp))
      hdiff
    rw [hsp.1, hsp.2, one_mul]
    change dist (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 1 d) ≤
      dist (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 d)
    rw [dist_zero_left, dist_zero_left, PiLp.norm_single, PiLp.norm_single]
  have hS_eq : S = partialIntrinsicGraph ψ := by
    ext g
    simp only [S, Set.mem_ofPred_eq, mem_partialIntrinsicGraph_iff]
    refine ⟨fun hg ↦ ?_, ?_⟩
    · let n₀ : N := ⟨Multiplicative.ofAdd (EuclideanSpace.single 0 ((Multiplicative.toAdd g) 0)),
        (hmemN _).mpr (by simp)⟩
      refine ⟨⟨n₀, mem_univ _⟩, ?_⟩
      apply Multiplicative.toAdd.injective
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [n₀, ψ, hg, htoAdd_mul]
    · rintro ⟨n, rfl⟩
      have hn : (Multiplicative.toAdd (n.1 : G)) 1 = 0 := (hmemN _).mp n.1.2
      change (Multiplicative.toAdd ((n.1 : G) * (ψ n : G))) 1 =
        (Multiplicative.toAdd ((n.1 : G) * (ψ n : G))) 0
      simp [ψ, hn, htoAdd_mul]
  obtain ⟨f, K, hf_lip, hf_fib, hS_sub⟩ :=
    (theorem_vittone hN_closed hsplit he_norm hH_eq hS_ne).mp ⟨U, ψ, 1, hψ, hS_eq⟩
  exact ⟨N, H, inferInstance, hN_closed, hsplit, e, he_norm, hH_eq, S, hS_ne,
    f, K, hf_lip, hf_fib, hS_sub⟩

end VittoneTheorem

end Papers.arxiv_2205_02086
