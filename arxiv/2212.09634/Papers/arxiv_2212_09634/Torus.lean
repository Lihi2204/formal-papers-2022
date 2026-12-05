module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yemi Ojo, Khaled Laib, and Ioannis Lestas, "On the synchronization of the Kuramoto-type model of
oscillators with lossy couplings", arXiv:2212.09634 (v1), https://arxiv.org/abs/2212.09634.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.ODE.CompactExit
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Papers.arxiv_2212_09634.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2212_09634.Laplacian
import Papers.arxiv_2212_09634.Synchronization

/-!
# Compact Phase-Torus Dynamics and Synchronization

Quotient formulation of the lossy Kuramoto dynamics and synchronization manifold on the compact
phase torus `PhaseTorus V = V → AddCircle (2 * Real.pi)` for `arXiv:2212.09634v1`, formalized under
standard Lean axioms:

1. **Quotient projection and vector field (`toPhaseTorus`, `LossyKuramotoNetwork.torusRhs`)**:
   coordinatewise `2π`-periodicity of `net.rhs` (`rhs_add_int_mul_two_pi`) and descent to the
   compact torus `PhaseTorus V`.
2. **Compact torus synchronization manifold (`torusSyncManifold`)**:
   `torusSyncManifold (toPhaseTorus δ*)` equals both `toPhaseTorus '' syncManifold δ*` and the
   image of `[-π, π]` shifts (`torusSyncManifold_eq_image_Icc`), and is compact
   (`isCompact_torusSyncManifold`).
3. **Global forward existence and exponential synchronization on the compact torus
   (`LossyKuramotoNetwork.exists_nhd_torus_pointwiseExpConv_syncManifold`)**:
   every initial torus state `θ₀` in an open neighborhood `Ξ_T` of
   `torusSyncManifold (toPhaseTorus δ*)` admits a global forward ODE trajectory `δ` of `net.rhs`
   with `toPhaseTorus (δ 0) = θ₀`, and every global forward trajectory starting in `Ξ_T` converges
   exponentially on `PhaseTorus V` to a synchronized point `θ_dag ∈ torusSyncManifold` with
   `net.torusRhs (toPhaseTorus (δ t)) → 0`.

## Main declarations

- `PhaseTorus`, `toPhaseTorus`, `norm_toPhaseTorus_le`
- `torusSyncManifold`, `torusSyncManifold_eq_image_syncManifold`,
  `torusSyncManifold_eq_image_Icc`, `isCompact_torusSyncManifold`
- `LossyKuramotoNetwork.torusRhs`, `LossyKuramotoNetwork.torusRhs_toPhaseTorus`,
  `LossyKuramotoNetwork.rhs_add_int_mul_two_pi`
- `LossyKuramotoNetwork.exists_nhd_torus_pointwiseExpConv_syncManifold`

## Source correspondence

- `Revised_Root_Sync_LCSS_30-Nov-2022.tex` (`arXiv:2212.09634v1`):
  - `\label{nota}` (`\mathbb{T}^n` vs `[-π, π]` notation), `\label{synch-manifold}`:
    `PhaseTorus`, `torusSyncManifold`, `torusSyncManifold_eq_image_Icc`,
    `LossyKuramotoNetwork.torusRhs`,
    `LossyKuramotoNetwork.exists_nhd_torus_pointwiseExpConv_syncManifold`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2212_09634

/-- The compact `2π`-periodic phase torus `V → AddCircle (2 * π)`. -/
abbrev PhaseTorus (V : Type*) : Type _ := V → AddCircle (2 * Real.pi)

/-- Coordinatewise quotient map `(V → ℝ) → (V → AddCircle (2 * π))` reducing phases modulo `2π`. -/
noncomputable def toPhaseTorus {V : Type*} (δ : V → ℝ) : PhaseTorus V :=
  fun i ↦ (δ i : AddCircle (2 * Real.pi))

lemma toPhaseTorus_def {V : Type*} (δ : V → ℝ) :
    toPhaseTorus δ = fun i ↦ (δ i : AddCircle (2 * Real.pi)) := by
  rfl

@[simp, grind =]
theorem toPhaseTorus_apply {V : Type*} (δ : V → ℝ) (i : V) :
    toPhaseTorus δ i = (δ i : AddCircle (2 * Real.pi)) := by
  rfl

@[simp]
theorem toPhaseTorus_add {V : Type*} (δ₁ δ₂ : V → ℝ) :
    toPhaseTorus (δ₁ + δ₂) = toPhaseTorus δ₁ + toPhaseTorus δ₂ := by
  ext i
  simp [QuotientAddGroup.mk_add]

@[simp]
theorem toPhaseTorus_sub {V : Type*} (δ₁ δ₂ : V → ℝ) :
    toPhaseTorus (δ₁ - δ₂) = toPhaseTorus δ₁ - toPhaseTorus δ₂ := by
  ext i
  simp [QuotientAddGroup.mk_sub]

/-- Quotient norm contraction `‖toPhaseTorus u‖ ≤ ‖u‖` on `V → ℝ`. -/
theorem norm_toPhaseTorus_le {V : Type*} [Fintype V] (u : V → ℝ) :
    ‖toPhaseTorus u‖ ≤ ‖u‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg u)]
  intro i
  exact QuotientAddGroup.norm_mk_le_norm.trans (norm_le_pi_norm u i)

/-- The synchronization manifold `{θ* + θ₀ · 1 | θ₀ ∈ AddCircle (2 * π)}` on the compact phase
torus `PhaseTorus V`. -/
def torusSyncManifold {V : Type*} (θStar : PhaseTorus V) : Set (PhaseTorus V) :=
  {θ : PhaseTorus V | ∃ θ₀ : AddCircle (2 * Real.pi), θ = θStar + fun _ ↦ θ₀}

lemma torusSyncManifold_def {V : Type*} (θStar : PhaseTorus V) :
    torusSyncManifold θStar =
      {θ : PhaseTorus V | ∃ θ₀ : AddCircle (2 * Real.pi), θ = θStar + fun _ ↦ θ₀} := by
  rfl

@[simp, grind =]
theorem mem_torusSyncManifold_iff {V : Type*} {θStar θ : PhaseTorus V} :
    θ ∈ torusSyncManifold θStar ↔
      ∃ θ₀ : AddCircle (2 * Real.pi), θ = θStar + fun _ ↦ θ₀ := by
  rfl

/-- `torusSyncManifold (toPhaseTorus δ*)` is the image of `syncManifold δ*` under `toPhaseTorus`. -/
theorem torusSyncManifold_eq_image_syncManifold {V : Type*} (δStar : V → ℝ) :
    torusSyncManifold (toPhaseTorus δStar) = toPhaseTorus '' syncManifold δStar := by
  ext θ
  rw [mem_torusSyncManifold_iff, Set.mem_image]
  refine ⟨fun ⟨θ₀, hθ⟩ ↦ ?_, fun ⟨δ, hδ, hθ⟩ ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective θ₀
    refine ⟨δStar + fun _ ↦ c, (mem_syncManifold_iff).mpr ⟨c, rfl⟩, ?_⟩
    rw [toPhaseTorus_add, hθ]
    rfl
  · rw [mem_syncManifold_iff] at hδ
    obtain ⟨c, rfl⟩ := hδ
    refine ⟨(c : AddCircle (2 * Real.pi)), ?_⟩
    rw [← hθ, toPhaseTorus_add]
    rfl

/-- On `PhaseTorus V`, shifts over `[-π, π]` cover the entire torus synchronization manifold
`torusSyncManifold (toPhaseTorus δ*)`. -/
theorem torusSyncManifold_eq_image_Icc {V : Type*} (δStar : V → ℝ) :
    torusSyncManifold (toPhaseTorus δStar) =
      (fun c : ℝ ↦ toPhaseTorus (δStar + fun _ ↦ c)) '' Set.Icc (-Real.pi) Real.pi := by
  ext θ
  rw [mem_torusSyncManifold_iff, Set.mem_image]
  refine ⟨fun ⟨θ₀, hθ⟩ ↦ ?_, fun ⟨c, _, hc⟩ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ₀
    have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    let c : ℝ := x - round ((2 * Real.pi)⁻¹ * x) * (2 * Real.pi)
    have hc_abs : |c| ≤ Real.pi := by
      have hnorm :=
        AddCircle.norm_le_half_period (p := 2 * Real.pi) (x := (x : AddCircle (2 * Real.pi))) hp
      rw [AddCircle.norm_eq] at hnorm
      have hhalf : |2 * Real.pi| / 2 = Real.pi := by
        rw [abs_of_pos (by positivity)]
        ring
      simpa [c, hhalf] using hnorm
    have hc_coe : (c : AddCircle (2 * Real.pi)) = (x : AddCircle (2 * Real.pi)) := by
      rw [QuotientAddGroup.eq]
      refine ⟨round ((2 * Real.pi)⁻¹ * x), ?_⟩
      simp [c, zsmul_eq_mul]
    refine ⟨c, abs_le.mp hc_abs, ?_⟩
    rw [toPhaseTorus_add, hθ]
    ext i
    simp [hc_coe]
  · refine ⟨(c : AddCircle (2 * Real.pi)), ?_⟩
    rw [← hc, toPhaseTorus_add]
    rfl

/-- `torusSyncManifold θ*` is compact in `PhaseTorus V`. -/
theorem isCompact_torusSyncManifold {V : Type*} (θStar : PhaseTorus V) :
    IsCompact (torusSyncManifold θStar) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hcont : Continuous (fun θ₀ : AddCircle (2 * Real.pi) ↦ θStar + fun _ : V ↦ θ₀) :=
    continuous_const.add (continuous_pi fun _ ↦ continuous_id)
  have hrange : torusSyncManifold θStar =
      Set.range (fun θ₀ : AddCircle (2 * Real.pi) ↦ θStar + fun _ : V ↦ θ₀) := by
    ext θ
    simp [mem_torusSyncManifold_iff, eq_comm]
  rw [hrange]
  exact isCompact_range hcont

namespace LossyKuramotoNetwork

variable {V : Type*} [Fintype V]

/-- The `2π`-periodic vector field descended to the compact phase torus `PhaseTorus V`. -/
noncomputable def torusRhs (net : LossyKuramotoNetwork V) (θ : PhaseTorus V) (i : V) : ℝ :=
  net.gain i * net.naturalFreq i -
    net.gain i * ∑ j ∈ net.neighborFinset i,
      (net.losslessWeight i j * Real.sin_periodic.lift (θ i - θ j) -
        net.lossyWeight i j * Real.cos_periodic.lift (θ i - θ j))

lemma torusRhs_def (net : LossyKuramotoNetwork V) (θ : PhaseTorus V) (i : V) :
    net.torusRhs θ i = net.gain i * net.naturalFreq i -
      net.gain i * ∑ j ∈ net.neighborFinset i,
        (net.losslessWeight i j * Real.sin_periodic.lift (θ i - θ j) -
          net.lossyWeight i j * Real.cos_periodic.lift (θ i - θ j)) := by
  rfl

/-- Evaluating `torusRhs` on the torus projection `toPhaseTorus δ` recovers `rhs δ`. -/
@[simp, grind =]
theorem torusRhs_toPhaseTorus (net : LossyKuramotoNetwork V) (δ : V → ℝ) :
    net.torusRhs (toPhaseTorus δ) = net.rhs δ := by
  ext i
  rw [torusRhs_def, rhs_def]
  congr 1

/-- Coordinatewise `2πℤ`-periodicity of `rhs`. -/
theorem rhs_add_int_mul_two_pi (net : LossyKuramotoNetwork V) (δ : V → ℝ) (k : V → ℤ) :
    net.rhs (δ + fun i ↦ (k i : ℝ) * (2 * Real.pi)) = net.rhs δ := by
  rw [← net.torusRhs_toPhaseTorus, ← net.torusRhs_toPhaseTorus δ]
  congr 1
  ext i
  simp only [toPhaseTorus_apply, Pi.add_apply, QuotientAddGroup.mk_add]
  have hzero : (((k i : ℝ) * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨k i, by simp [zsmul_eq_mul]⟩
  rw [hzero, add_zero]

/-- Global forward trajectory existence, pointwise exponential convergence, and local attraction on
the compact phase torus `PhaseTorus V = V → AddCircle (2 * π)`: there exist an open neighborhood
`Ξ_T` of `torusSyncManifold (toPhaseTorus δ*)`, `r_T > 0`, `K ≥ 1`, and `α > 0` such that every
initial torus state `θ₀ ∈ Ξ_T` lifts to a global forward ODE solution `δ` of `net.rhs` with
`toPhaseTorus (δ 0) = θ₀`, and every global forward ODE solution `δ` of `net.rhs` whose torus
projection `toPhaseTorus (δ 0)` lies in `Ξ_T` converges exponentially on `PhaseTorus V` to some
`θ_dag ∈ torusSyncManifold (toPhaseTorus δ*)` with `net.torusRhs (toPhaseTorus (δ t)) → 0`. -/
theorem exists_nhd_torus_pointwiseExpConv_syncManifold (net : LossyKuramotoNetwork V) {γ : ℝ}
    {δStar : V → ℝ} (hγ : γ < Real.pi / 2 - net.maxPhaseShift) (heq : net.rhs δStar = 0)
    (hδ : δStar ∈ net.syncSet γ) :
    let S_T : Set (PhaseTorus V) := torusSyncManifold (toPhaseTorus δStar)
    ∃ Ξ_T : Set (PhaseTorus V), IsOpen Ξ_T ∧ S_T ⊆ Ξ_T ∧
      ∃ r_T > (0 : ℝ), {θ : PhaseTorus V | Metric.infDist θ S_T < r_T} = Ξ_T ∧
      (∀ θ₀ ∈ Ξ_T, ∃ δ : ℝ → V → ℝ,
        ODE.IsGlobalForwardODESol net.rhs Set.univ (δ 0) δ ∧ toPhaseTorus (δ 0) = θ₀) ∧
      ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ δ : ℝ → V → ℝ, ODE.IsGlobalForwardODESol net.rhs Set.univ (δ 0) δ →
          toPhaseTorus (δ 0) ∈ Ξ_T →
          ∃ θ_dag ∈ S_T,
            (∀ t ≥ (0 : ℝ), ‖toPhaseTorus (δ t) - θ_dag‖ ≤
              K * Real.exp (-α * t) * Metric.infDist (toPhaseTorus (δ 0)) S_T) ∧
            (∀ t ≥ (0 : ℝ), Metric.infDist (toPhaseTorus (δ t)) S_T ≤
              K * Real.exp (-α * t) * Metric.infDist (toPhaseTorus (δ 0)) S_T) ∧
            Filter.Tendsto (fun t ↦ toPhaseTorus (δ t)) Filter.atTop (𝓝 θ_dag) ∧
            Filter.Tendsto (fun t ↦ net.torusRhs (toPhaseTorus (δ t)))
              Filter.atTop (𝓝 0) := by
  classical
  intro S_T
  obtain ⟨Ξ, _, _, r, hr_pos, hr_sub, hexist, K, hK, α, hα, hconv⟩ :=
    net.exists_nhd_pointwiseExpConv_syncManifold hγ heq hδ
  let Ξ_T : Set (PhaseTorus V) := {θ : PhaseTorus V | Metric.infDist θ S_T < r}
  have hΞT_open : IsOpen Ξ_T := isOpen_lt (Metric.continuous_infDist_pt S_T) continuous_const
  have hST_sub : S_T ⊆ Ξ_T := fun θ hθ ↦ by
    change Metric.infDist θ S_T < r
    rw [Metric.infDist_zero_of_mem hθ]
    exact hr_pos
  have hST_ne : S_T.Nonempty :=
    ⟨toPhaseTorus δStar, (mem_torusSyncManifold_iff).mpr ⟨0, by ext; simp⟩⟩
  have hshift_zero : ∀ (m : V → ℤ) (u : V → ℝ),
      toPhaseTorus (u + fun i ↦ (-(m i) : ℤ) * (2 * Real.pi)) = toPhaseTorus u := fun m u ↦ by
    ext i
    simp only [toPhaseTorus_apply, Pi.add_apply, QuotientAddGroup.mk_add]
    have hz : (((-(m i) : ℤ) * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨-(m i), by simp [zsmul_eq_mul]⟩
    rw [hz, add_zero]
  have hlift_inf : ∀ δ_init : V → ℝ,
      ∃ m : V → ℤ,
        Metric.infDist (δ_init + fun i ↦ (-(m i) : ℤ) * (2 * Real.pi)) (syncManifold δStar) ≤
          Metric.infDist (toPhaseTorus δ_init) S_T := fun δ_init ↦ by
    obtain ⟨θ', hθ'_mem, hd₀⟩ :=
      (isCompact_torusSyncManifold (toPhaseTorus δStar)).exists_infDist_eq_dist hST_ne
        (toPhaseTorus δ_init)
    have hθ'_img : θ' ∈ toPhaseTorus '' syncManifold δStar := by
      rwa [← torusSyncManifold_eq_image_syncManifold]
    obtain ⟨δ', hδ'_mem, rfl⟩ := hθ'_img
    let m : V → ℤ := fun i ↦ round ((2 * Real.pi)⁻¹ * (δ_init i - δ' i))
    let δ₀_tilde : V → ℝ := δ_init + fun i ↦ (-(m i) : ℤ) * (2 * Real.pi)
    refine ⟨m, ?_⟩
    have hnorm_diff : ‖δ₀_tilde - δ'‖ = dist (toPhaseTorus δ_init) (toPhaseTorus δ') := by
      rw [dist_eq_norm]
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro i
        have hcoord : δ₀_tilde i - δ' i =
            (δ_init i - δ' i) - round ((2 * Real.pi)⁻¹ * (δ_init i - δ' i)) * (2 * Real.pi) := by
          simp only [δ₀_tilde, m, Pi.add_apply, Int.cast_neg, neg_mul]
          ring
        have hmod : |δ₀_tilde i - δ' i| =
            ‖(toPhaseTorus δ_init - toPhaseTorus δ') i‖ := by
          have hsub : (toPhaseTorus δ_init - toPhaseTorus δ') i =
              ((δ_init i - δ' i : ℝ) : AddCircle (2 * Real.pi)) := by
            simp [QuotientAddGroup.mk_sub]
          rw [hsub, AddCircle.norm_eq, hcoord]
        rw [Real.norm_eq_abs, Pi.sub_apply, hmod]
        exact norm_le_pi_norm (toPhaseTorus δ_init - toPhaseTorus δ') i
      · have heq_p : toPhaseTorus δ_init - toPhaseTorus δ' = toPhaseTorus (δ₀_tilde - δ') := by
          rw [toPhaseTorus_sub, hshift_zero m δ_init]
        rw [heq_p]
        exact norm_toPhaseTorus_le (δ₀_tilde - δ')
    have h1 := Metric.infDist_le_dist_of_mem (x := δ₀_tilde) hδ'_mem
    rwa [dist_eq_norm, hnorm_diff, ← hd₀] at h1
  have hexist_T : ∀ θ₀ ∈ Ξ_T, ∃ δ : ℝ → V → ℝ,
      ODE.IsGlobalForwardODESol net.rhs Set.univ (δ 0) δ ∧ toPhaseTorus (δ 0) = θ₀ := by
    intro θ₀ hθ₀
    have hsurj : ∀ i : V, ∃ x : ℝ, (x : AddCircle (2 * Real.pi)) = θ₀ i :=
      fun i ↦ QuotientAddGroup.mk_surjective (θ₀ i)
    choose δ_raw hδ_raw using hsurj
    have hproj_raw : toPhaseTorus δ_raw = θ₀ := funext hδ_raw
    obtain ⟨m, hinf_le⟩ := hlift_inf δ_raw
    let δ₀_tilde : V → ℝ := δ_raw + fun i ↦ (-(m i) : ℤ) * (2 * Real.pi)
    have htilde_mem : δ₀_tilde ∈ Ξ := by
      apply hr_sub
      rw [hproj_raw] at hinf_le
      exact hinf_le.trans_lt hθ₀
    obtain ⟨δ, hδ_glob⟩ := hexist δ₀_tilde htilde_mem
    refine ⟨δ, ?_, ?_⟩
    · rwa [hδ_glob.apply_zero]
    · rw [hδ_glob.apply_zero, hshift_zero m δ_raw, hproj_raw]
  refine ⟨Ξ_T, hΞT_open, hST_sub, r, hr_pos, rfl, hexist_T, K, hK, α, hα,
    fun δ hδ_glob hδ0 ↦ ?_⟩
  obtain ⟨m, hinf_le⟩ := hlift_inf (δ 0)
  let shift : V → ℝ := fun i ↦ (-(m i) : ℤ) * (2 * Real.pi)
  let δ_tilde : ℝ → V → ℝ := fun t ↦ δ t + shift
  have hproj_eq : ∀ t : ℝ, toPhaseTorus (δ_tilde t) = toPhaseTorus (δ t) :=
    fun t ↦ hshift_zero m (δ t)
  have htilde_glob : ODE.IsGlobalForwardODESol net.rhs Set.univ (δ_tilde 0) δ_tilde := by
    refine ⟨rfl, fun _ _ ↦ Set.mem_univ _, fun t ht ↦ ?_⟩
    have hd := (hδ_glob.hasDerivWithinAt ht).fun_add
      (hasDerivWithinAt_const t (Set.Ici 0) shift)
    have hrhs_eq : net.rhs (δ_tilde t) = net.rhs (δ t) :=
      net.rhs_add_int_mul_two_pi (δ t) (fun i ↦ -(m i))
    simpa only [δ_tilde, add_zero, hrhs_eq] using hd
  have htilde0_mem : δ_tilde 0 ∈ Ξ := hr_sub (hinf_le.trans_lt hδ0)
  obtain ⟨δ_dag, hδ_dag_mem, hnorm_dag, _, _, hlim, _⟩ :=
    hconv δ_tilde htilde_glob htilde0_mem
  let θ_dag : PhaseTorus V := toPhaseTorus δ_dag
  have hθ_dag_mem : θ_dag ∈ S_T := by
    rw [show S_T = toPhaseTorus '' syncManifold δStar from
      torusSyncManifold_eq_image_syncManifold δStar]
    exact ⟨δ_dag, hδ_dag_mem, rfl⟩
  have htorus_norm : ∀ t ≥ (0 : ℝ),
      ‖toPhaseTorus (δ t) - θ_dag‖ ≤
        K * Real.exp (-α * t) * Metric.infDist (toPhaseTorus (δ 0)) S_T := by
    intro t ht
    have hsub : toPhaseTorus (δ t) - θ_dag = toPhaseTorus (δ_tilde t - δ_dag) := by
      rw [toPhaseTorus_sub, hproj_eq t]
    have hK_nonneg : 0 ≤ K := by linarith
    calc ‖toPhaseTorus (δ t) - θ_dag‖
        = ‖toPhaseTorus (δ_tilde t - δ_dag)‖ := by rw [hsub]
      _ ≤ ‖δ_tilde t - δ_dag‖ := norm_toPhaseTorus_le _
      _ ≤ K * Real.exp (-α * t) * Metric.infDist (δ_tilde 0) (syncManifold δStar) :=
          hnorm_dag t ht
      _ ≤ K * Real.exp (-α * t) * Metric.infDist (toPhaseTorus (δ 0)) S_T := by gcongr
  have htorus_inf : ∀ t ≥ (0 : ℝ),
      Metric.infDist (toPhaseTorus (δ t)) S_T ≤
        K * Real.exp (-α * t) * Metric.infDist (toPhaseTorus (δ 0)) S_T := by
    intro t ht
    have hle : Metric.infDist (toPhaseTorus (δ t)) S_T ≤ ‖toPhaseTorus (δ t) - θ_dag‖ := by
      simpa only [dist_eq_norm] using
        Metric.infDist_le_dist_of_mem (x := toPhaseTorus (δ t)) hθ_dag_mem
    exact hle.trans (htorus_norm t ht)
  have htorus_lim : Filter.Tendsto (fun t ↦ toPhaseTorus (δ t)) Filter.atTop (𝓝 θ_dag) := by
    have hcont_proj : Continuous (toPhaseTorus (V := V)) :=
      continuous_pi fun i ↦ continuous_quot_mk.comp (continuous_apply i)
    have hcomp := (hcont_proj.tendsto δ_dag).comp hlim
    exact hcomp.congr fun t ↦ hproj_eq t
  have htorus_rhs_lim :
      Filter.Tendsto (fun t ↦ net.torusRhs (toPhaseTorus (δ t))) Filter.atTop (𝓝 0) := by
    have hrhs_cont : ContinuousAt net.rhs δ_dag := (net.hasFDerivAt_rhs δ_dag).continuousAt
    have hrhs0 : net.rhs δ_dag = 0 := net.rhs_eq_zero_of_mem_syncManifold heq hδ_dag_mem
    have h1 : Filter.Tendsto (fun t ↦ net.rhs (δ_tilde t)) Filter.atTop (𝓝 0) := by
      rw [← hrhs0]
      exact hrhs_cont.tendsto.comp hlim
    refine h1.congr fun t ↦ ?_
    rw [net.torusRhs_toPhaseTorus, net.rhs_add_int_mul_two_pi (δ t) (fun i ↦ -(m i))]
  exact ⟨θ_dag, hθ_dag_mem, htorus_norm, htorus_inf, htorus_lim, htorus_rhs_lim⟩

end LossyKuramotoNetwork

end Papers.arxiv_2212_09634
