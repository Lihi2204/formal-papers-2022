module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Akshay Kumar and Varun Jindal, "The finest locally convex topology of an extended locally convex
space", arXiv:2208.00389 (v1), https://arxiv.org/abs/2208.00389. Original paper copyright (c) 2022
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Topology.Bornology.Base
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.MetricSpace.Thickening
public import Papers.arxiv_2208_00389.FinestTopology

import Mathlib.Topology.UrysohnsLemma

/-!
# Function Spaces $C(X)$ with Uniform and Strong Uniform Convergence on a Bornology

This module formalizes the function-space application at the end of Section 3 of Kumar and Jindal
(Theorem 3.15): for a metric space $(X, d)$ and a bornology $\mathcal{B}$ on $X$ with a closed
base $\mathcal{B}_0$ (`Bornology.IsBase`), the finest locally convex topologies $\tau_F$ and
$\tau_F^s$ corresponding to the topology $\tau_{\mathcal{B}}$ of uniform convergence on
$\mathcal{B}$ and the topology $\tau_{\mathcal{B}}^s$ of strong uniform convergence on
$\mathcal{B}$ on $C(X, \mathbb{R})$ coincide if and only if $\tau_{\mathcal{B}} =
\tau_{\mathcal{B}}^s$, if and only if $\mathcal{B}$ is shielded from closed sets.

## Main declarations

- `ExtendedLocallyConvex.IsShield`, `ExtendedLocallyConvex.IsShieldedFromClosedSets`: shields of
  subsets and bornologies shielded from closed sets (Beer--Costantini--Levi).
- `ExtendedLocallyConvex.uniformExtendedSeminorm`,
  `ExtendedLocallyConvex.strongUniformExtendedSeminorm`: the extended seminorms
  $\rho_B(f) = \sup_{x \in B} |f(x)|$ and
  $\rho_B^s(f) = \inf_{\delta > 0} \sup_{x \in B^\delta} |f(x)|$ on $C(X, \mathbb{R})$.
- `ExtendedLocallyConvex.uniformBornologyTopology`,
  `ExtendedLocallyConvex.strongUniformBornologyTopology`: the elcs topologies $\tau_{\mathcal{B}}$
  and $\tau_{\mathcal{B}}^s$ on $C(X, \mathbb{R})$.
- `ExtendedLocallyConvex.flc_uniform_eq_strong_tfae`: Theorem 3.15 characterizing coincidence of
  $\tau_F$, $\tau_F^s$, $\tau_{\mathcal{B}}$, $\tau_{\mathcal{B}}^s$, and shielding of
  $\mathcal{B}$ from closed sets.

## Source correspondence

`reference_file.tex` (`arXiv:2208.00389v1`):
- Section 3, Theorem 3.15 (lines 383--417): `ExtendedLocallyConvex.IsShield`,
  `ExtendedLocallyConvex.IsShieldedFromClosedSets`,
  `ExtendedLocallyConvex.uniformExtendedSeminorm`,
  `ExtendedLocallyConvex.strongUniformExtendedSeminorm`,
  `ExtendedLocallyConvex.uniformBornologyTopology`,
  `ExtendedLocallyConvex.strongUniformBornologyTopology`,
  `ExtendedLocallyConvex.flc_uniform_eq_strong_tfae` (using `Bornology.IsBase` from
  `PaperLib.Topology.Bornology.Base`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology Metric
open scoped ENNReal

namespace Papers.arxiv_2208_00389

namespace ExtendedLocallyConvex

section BornologyShields

variable {X : Type*} [MetricSpace X]

/-- A superset `A₁` of `A` is a *shield* for `A` in `(X, d)` if every closed set `C` disjoint from
`A₁` stays at positive distance from `A`, i.e., `∃ δ > 0, Disjoint C (thickening δ A)`. -/
def IsShield (A A₁ : Set X) : Prop :=
  A ⊆ A₁ ∧ ∀ C : Set X, IsClosed C → Disjoint C A₁ → ∃ δ : ℝ, 0 < δ ∧ Disjoint C (thickening δ A)

theorem isShield_def (A A₁ : Set X) :
    IsShield A A₁ =
      (A ⊆ A₁ ∧ ∀ C : Set X, IsClosed C → Disjoint C A₁ →
        ∃ δ : ℝ, 0 < δ ∧ Disjoint C (thickening δ A)) :=
  rfl

/-- A bornology `ℬ` on `(X, d)` is *shielded from closed sets* if every bounded set `B` in `ℬ`
admits a shield `B₁` in `ℬ` (`IsBounded B₁`). -/
def IsShieldedFromClosedSets (ℬ : Bornology X) : Prop :=
  ∀ B : Set X, @Bornology.IsBounded X ℬ B →
    ∃ B₁ : Set X, @Bornology.IsBounded X ℬ B₁ ∧ IsShield B B₁

theorem isShieldedFromClosedSets_def (ℬ : Bornology X) :
    IsShieldedFromClosedSets ℬ =
      (∀ B : Set X, @Bornology.IsBounded X ℬ B →
        ∃ B₁ : Set X, @Bornology.IsBounded X ℬ B₁ ∧ IsShield B B₁) :=
  rfl

end BornologyShields

section FunctionSpaceTopologies

variable {X : Type*} [MetricSpace X]

/-- The extended seminorm `ρ_B(f) = sup_{x ∈ B} |f x|` on `C(X, ℝ)`. -/
noncomputable def uniformExtendedSeminorm (B : Set X) : ExtendedSeminorm ℝ C(X, ℝ) where
  toFun f := ⨆ x ∈ B, ENNReal.ofReal |f x|
  map_smul' a f := by
    by_cases ha : a = 0
    · simp [ha]
    · have ha_ne : ‖a‖ₑ ≠ 0 := by simp [ha]
      have hmul : ∀ x : X, ENNReal.ofReal |a * f x| = ‖a‖ₑ * ENNReal.ofReal |f x| := by
        intro x
        rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg a), ← Real.norm_eq_abs a, ofReal_norm]
      change (⨆ x ∈ B, ENNReal.ofReal |a * f x|) = ‖a‖ₑ * ⨆ x ∈ B, ENNReal.ofReal |f x|
      simp_rw [hmul, ← ENNReal.mul_iSup]
  map_add_le' f g := by
    refine iSup₂_le fun x hx ↦ ?_
    change ENNReal.ofReal |f x + g x| ≤
      (⨆ y ∈ B, ENNReal.ofReal |f y|) + (⨆ y ∈ B, ENNReal.ofReal |g y|)
    calc ENNReal.ofReal |f x + g x|
        ≤ ENNReal.ofReal (|f x| + |g x|) := ENNReal.ofReal_le_ofReal (abs_add_le _ _)
      _ = ENNReal.ofReal |f x| + ENNReal.ofReal |g x| :=
            ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ (⨆ y ∈ B, ENNReal.ofReal |f y|) + (⨆ y ∈ B, ENNReal.ofReal |g y|) :=
            add_le_add (le_biSup (fun y ↦ ENNReal.ofReal |f y|) hx)
              (le_biSup (fun y ↦ ENNReal.ofReal |g y|) hx)

@[simp]
theorem uniformExtendedSeminorm_apply (B : Set X) (f : C(X, ℝ)) :
    uniformExtendedSeminorm B f = ⨆ x ∈ B, ENNReal.ofReal |f x| :=
  rfl

/-- The strong-uniform extended seminorm `ρ_B^s(f) = inf_{δ > 0} sup_{x ∈ B^δ} |f x|` on
`C(X, ℝ)`. -/
noncomputable def strongUniformExtendedSeminorm (B : Set X) : ExtendedSeminorm ℝ C(X, ℝ) where
  toFun f := ⨅ (δ : ℝ) (_ : 0 < δ), ⨆ x ∈ thickening δ B, ENNReal.ofReal |f x|
  map_smul' a f := by
    by_cases ha : a = 0
    · simp only [ha, zero_smul, ContinuousMap.coe_zero, Pi.zero_apply, abs_zero,
        ENNReal.ofReal_zero, eNorm_zero, zero_mul]
      refine le_antisymm ?_ zero_le
      exact iInf₂_le_of_le (1 : ℝ) zero_lt_one (by simp)
    · have ha_ne : ‖a‖ₑ ≠ 0 := by simp [ha]
      have hmul : ∀ x : X, ENNReal.ofReal |a * f x| = ‖a‖ₑ * ENNReal.ofReal |f x| := by
        intro x
        rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg a), ← Real.norm_eq_abs a, ofReal_norm]
      change (⨅ (δ : ℝ) (_ : 0 < δ), ⨆ x ∈ thickening δ B, ENNReal.ofReal |a * f x|) =
        ‖a‖ₑ * (⨅ (δ : ℝ) (_ : 0 < δ), ⨆ x ∈ thickening δ B, ENNReal.ofReal |f x|)
      simp_rw [hmul, ← ENNReal.mul_iSup]
      rw [ENNReal.mul_iInf (by simp)]
      refine iInf_congr fun δ ↦ ?_
      by_cases hδ : 0 < δ
      · simp [hδ]
      · simp [hδ, ENNReal.mul_top ha_ne]
  map_add_le' f g := by
    by_cases hf : (⨅ (δ : ℝ) (_ : 0 < δ), ⨆ x ∈ thickening δ B, ENNReal.ofReal |f x|) = ⊤
    · simp [hf]
    by_cases hg : (⨅ (δ : ℝ) (_ : 0 < δ), ⨆ x ∈ thickening δ B, ENNReal.ofReal |g x|) = ⊤
    · simp [hg]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_pos.mpr hε).ne'
    have hlt1 : (⨅ (δ : ℝ) (_ : 0 < δ), ⨆ x ∈ thickening δ B, ENNReal.ofReal |f x|) <
        (⨅ (δ : ℝ) (_ : 0 < δ), ⨆ x ∈ thickening δ B, ENNReal.ofReal |f x|) + (ε : ℝ≥0∞) / 2 :=
      ENNReal.lt_add_right hf hε2.ne'
    have hlt2 : (⨅ (δ : ℝ) (_ : 0 < δ), ⨆ x ∈ thickening δ B, ENNReal.ofReal |g x|) <
        (⨅ (δ : ℝ) (_ : 0 < δ), ⨆ x ∈ thickening δ B, ENNReal.ofReal |g x|) + (ε : ℝ≥0∞) / 2 :=
      ENNReal.lt_add_right hg hε2.ne'
    simp only [iInf_lt_iff] at hlt1 hlt2
    rcases hlt1 with ⟨δ₁, hδ₁, h1⟩
    rcases hlt2 with ⟨δ₂, hδ₂, h2⟩
    let δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hle_δ : (⨅ (d : ℝ) (_ : 0 < d), ⨆ x ∈ thickening d B, ENNReal.ofReal |(f + g) x|) ≤
        ⨆ x ∈ thickening δ B, ENNReal.ofReal |(f + g) x| :=
      iInf₂_le δ hδ
    refine hle_δ.trans ?_
    have hsup_le : (⨆ x ∈ thickening δ B, ENNReal.ofReal |(f + g) x|) ≤
        (⨆ x ∈ thickening δ₁ B, ENNReal.ofReal |f x|) +
        (⨆ x ∈ thickening δ₂ B, ENNReal.ofReal |g x|) := by
      refine iSup₂_le fun x hx ↦ ?_
      have hx1 : x ∈ thickening δ₁ B := thickening_mono (min_le_left _ _) B hx
      have hx2 : x ∈ thickening δ₂ B := thickening_mono (min_le_right _ _) B hx
      calc ENNReal.ofReal |f x + g x|
          ≤ ENNReal.ofReal (|f x| + |g x|) := ENNReal.ofReal_le_ofReal (abs_add_le _ _)
        _ = ENNReal.ofReal |f x| + ENNReal.ofReal |g x| :=
              ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
        _ ≤ (⨆ y ∈ thickening δ₁ B, ENNReal.ofReal |f y|) +
              (⨆ y ∈ thickening δ₂ B, ENNReal.ofReal |g y|) :=
              add_le_add (le_biSup (fun y ↦ ENNReal.ofReal |f y|) hx1)
                (le_biSup (fun y ↦ ENNReal.ofReal |g y|) hx2)
    calc (⨆ x ∈ thickening δ B, ENNReal.ofReal |(f + g) x|)
        ≤ (⨆ x ∈ thickening δ₁ B, ENNReal.ofReal |f x|) +
            (⨆ x ∈ thickening δ₂ B, ENNReal.ofReal |g x|) := hsup_le
      _ ≤ ((⨅ (d : ℝ) (_ : 0 < d), ⨆ x ∈ thickening d B, ENNReal.ofReal |f x|) +
              (ε : ℝ≥0∞) / 2) +
            ((⨅ (d : ℝ) (_ : 0 < d), ⨆ x ∈ thickening d B, ENNReal.ofReal |g x|) +
              (ε : ℝ≥0∞) / 2) := add_le_add h1.le h2.le
      _ = (⨅ (d : ℝ) (_ : 0 < d), ⨆ x ∈ thickening d B, ENNReal.ofReal |f x|) +
            (⨅ (d : ℝ) (_ : 0 < d), ⨆ x ∈ thickening d B, ENNReal.ofReal |g x|) +
            ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by abel
      _ = (⨅ (d : ℝ) (_ : 0 < d), ⨆ x ∈ thickening d B, ENNReal.ofReal |f x|) +
            (⨅ (d : ℝ) (_ : 0 < d), ⨆ x ∈ thickening d B, ENNReal.ofReal |g x|) + ε := by
            rw [ENNReal.add_halves]

@[simp]
theorem strongUniformExtendedSeminorm_apply (B : Set X) (f : C(X, ℝ)) :
    strongUniformExtendedSeminorm B f =
      ⨅ (δ : ℝ) (_ : 0 < δ), ⨆ x ∈ thickening δ B, ENNReal.ofReal |f x| :=
  rfl

/-- `uniformExtendedSeminorm B ≤ strongUniformExtendedSeminorm B`. -/
theorem uniformExtendedSeminorm_le_strong (B : Set X) :
    uniformExtendedSeminorm B ≤ strongUniformExtendedSeminorm B := by
  intro f
  refine le_iInf₂ fun δ hδ ↦ iSup₂_le fun x hx ↦ ?_
  exact le_biSup (fun y ↦ ENNReal.ofReal |f y|) (self_subset_thickening hδ B hx)

/-- The topology `τ_ℬ` of uniform convergence on a base `ℬ₀` on `C(X, ℝ)`. -/
@[instance_reducible]
noncomputable def uniformBornologyTopology (ℬ₀ : Set (Set X)) : TopologicalSpace C(X, ℝ) :=
  ⨅ p ∈ (uniformExtendedSeminorm '' ℬ₀), p.topology

theorem uniformBornologyTopology_def (ℬ₀ : Set (Set X)) :
    uniformBornologyTopology ℬ₀ = ⨅ p ∈ (uniformExtendedSeminorm '' ℬ₀), p.topology :=
  rfl

/-- The topology `τ_ℬ^s` of strong uniform convergence on a closed base `ℬ₀` on `C(X, ℝ)`. -/
@[instance_reducible]
noncomputable def strongUniformBornologyTopology (ℬ₀ : Set (Set X)) : TopologicalSpace C(X, ℝ) :=
  ⨅ p ∈ (strongUniformExtendedSeminorm '' ℬ₀), p.topology

theorem strongUniformBornologyTopology_def (ℬ₀ : Set (Set X)) :
    strongUniformBornologyTopology ℬ₀ =
      ⨅ p ∈ (strongUniformExtendedSeminorm '' ℬ₀), p.topology :=
  rfl

/-- `(C(X, ℝ), τ_ℬ)` is an extended locally convex space. -/
theorem isExtendedLocallyConvex_uniformBornologyTopology (ℬ₀ : Set (Set X)) :
    @IsExtendedLocallyConvex ℝ C(X, ℝ) _ _ _ _ _ (uniformBornologyTopology ℬ₀) := by
  let _ : TopologicalSpace C(X, ℝ) := uniformBornologyTopology ℬ₀
  have _ : IsTopologicalAddGroup C(X, ℝ) :=
    isTopologicalAddGroup_iInf_extendedSeminorm (uniformExtendedSeminorm '' ℬ₀)
  rw [isExtendedLocallyConvex_iff_isExtendedSeminormedSpace]
  exact ⟨uniformExtendedSeminorm '' ℬ₀, rfl⟩

/-- `(C(X, ℝ), τ_ℬ^s)` is an extended locally convex space. -/
theorem isExtendedLocallyConvex_strongUniformBornologyTopology (ℬ₀ : Set (Set X)) :
    @IsExtendedLocallyConvex ℝ C(X, ℝ) _ _ _ _ _ (strongUniformBornologyTopology ℬ₀) := by
  let _ : TopologicalSpace C(X, ℝ) := strongUniformBornologyTopology ℬ₀
  have _ : IsTopologicalAddGroup C(X, ℝ) :=
    isTopologicalAddGroup_iInf_extendedSeminorm (strongUniformExtendedSeminorm '' ℬ₀)
  rw [isExtendedLocallyConvex_iff_isExtendedSeminormedSpace]
  exact ⟨strongUniformExtendedSeminorm '' ℬ₀, rfl⟩

/-- Always `τ_ℬ^s` is finer than `τ_ℬ` (`strongUniformBornologyTopology ℬ₀ ≤
uniformBornologyTopology ℬ₀`). -/
theorem strongUniformBornologyTopology_le_uniform (ℬ₀ : Set (Set X)) :
    strongUniformBornologyTopology ℬ₀ ≤ uniformBornologyTopology ℬ₀ := by
  refine le_iInf₂ fun p hp ↦ ?_
  rcases hp with ⟨B, hB, rfl⟩
  have h1 : strongUniformBornologyTopology ℬ₀ ≤ (strongUniformExtendedSeminorm B).topology :=
    iInf₂_le (strongUniformExtendedSeminorm B) ⟨B, hB, rfl⟩
  exact h1.trans (ExtendedSeminorm.topology_anti (uniformExtendedSeminorm_le_strong B))

/-- If `B₁` is a shield for `B`, then the strong-uniform extended seminorm on `B` is bounded above
by the uniform extended seminorm on `B₁`. -/
private lemma strongUniformExtendedSeminorm_le_of_isShield {B B₁ : Set X} (hsh : IsShield B B₁)
    (f : C(X, ℝ)) :
    strongUniformExtendedSeminorm B f ≤ uniformExtendedSeminorm B₁ f := by
  by_cases htop : uniformExtendedSeminorm B₁ f = ⊤
  · simp [htop]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let r : ℝ := (uniformExtendedSeminorm B₁ f).toReal + (ε : ℝ)
  have hr_pos : 0 < r := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (NNReal.coe_pos.mpr hε)
  let C : Set X := {x : X | r ≤ |f x|}
  have hC_closed : IsClosed C :=
    isClosed_Ici.preimage (continuous_abs.comp f.continuous)
  have hdisj : Disjoint C B₁ := by
    rw [Set.disjoint_left]
    intro x hxC hxB₁
    have hfx : ENNReal.ofReal |f x| ≤ uniformExtendedSeminorm B₁ f :=
      le_biSup (fun y ↦ ENNReal.ofReal |f y|) hxB₁
    have hfx_real : |f x| ≤ (uniformExtendedSeminorm B₁ f).toReal := by
      have h1 := ENNReal.toReal_mono htop hfx
      simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using h1
    have hxr : r ≤ |f x| := hxC
    linarith [NNReal.coe_pos.mpr hε]
  obtain ⟨δ, hδ_pos, hδ_disj⟩ := hsh.2 C hC_closed hdisj
  have hle : strongUniformExtendedSeminorm B f ≤
      ⨆ x ∈ thickening δ B, ENNReal.ofReal |f x| := iInf₂_le δ hδ_pos
  refine hle.trans ?_
  refine iSup₂_le fun x hx ↦ ?_
  have hx_notC : x ∉ C := Set.disjoint_right.mp hδ_disj hx
  have hfx_lt : |f x| < r := not_le.mp hx_notC
  calc ENNReal.ofReal |f x| ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hfx_lt.le
    _ = ENNReal.ofReal (uniformExtendedSeminorm B₁ f).toReal + ENNReal.ofReal (ε : ℝ) :=
          ENNReal.ofReal_add ENNReal.toReal_nonneg (NNReal.coe_nonneg ε)
    _ = uniformExtendedSeminorm B₁ f + ε := by
          rw [ENNReal.ofReal_toReal htop, ENNReal.ofReal_coe_nnreal]

/-- Let `(X, d)` be a metric space and `ℬ` a bornology on `(X, d)` admitting a closed bornology
base `ℬ₀` (`@Bornology.IsBase X ℬ ℬ₀` and `∀ B ∈ ℬ₀, IsClosed B`). Let `τ_F` and `τ_F^s` be the
finest locally convex topologies for `(C(X, ℝ), τ_ℬ)` and `(C(X, ℝ), τ_ℬ^s)`, respectively. Then
the following are equivalent:
1. `τ_F = τ_F^s`;
2. `τ_ℬ = τ_ℬ^s`;
3. `ℬ` is shielded from closed sets. -/
theorem flc_uniform_eq_strong_tfae (ℬ : Bornology X) (ℬ₀ : Set (Set X))
    (hbase : @Bornology.IsBase X ℬ ℬ₀) (hclosed : ∀ B ∈ ℬ₀, IsClosed B) :
    List.TFAE [
      @flcTopology ℝ C(X, ℝ) _ _ _ (uniformBornologyTopology ℬ₀) =
        @flcTopology ℝ C(X, ℝ) _ _ _ (strongUniformBornologyTopology ℬ₀),
      uniformBornologyTopology ℬ₀ = strongUniformBornologyTopology ℬ₀,
      IsShieldedFromClosedSets ℬ
    ] := by
  tfae_have 3 → 2 := by
    intro hsh
    refine le_antisymm ?_ (strongUniformBornologyTopology_le_uniform ℬ₀)
    refine le_iInf₂ fun p hp ↦ ?_
    rcases hp with ⟨B, hB, rfl⟩
    have hB_bdd : @Bornology.IsBounded X ℬ B := hbase.1 B hB
    obtain ⟨B₁, hB₁_bdd, hB₁_sh⟩ := hsh B hB_bdd
    obtain ⟨B₂, hB₂_mem, hB₁_sub⟩ := hbase.2 hB₁_bdd
    have hB₂_sh : IsShield B B₂ :=
      ⟨hB₁_sh.1.trans hB₁_sub, fun C hC hdisj ↦ hB₁_sh.2 C hC (hdisj.mono_right hB₁_sub)⟩
    have hle1 : uniformBornologyTopology ℬ₀ ≤ (uniformExtendedSeminorm B₂).topology :=
      iInf₂_le (uniformExtendedSeminorm B₂) ⟨B₂, hB₂_mem, rfl⟩
    exact hle1.trans
      (ExtendedSeminorm.topology_anti (strongUniformExtendedSeminorm_le_of_isShield hB₂_sh))
  tfae_have 2 → 1 := fun h ↦ by rw [h]
  tfae_have 1 → 3 := by
    intro hflc_eq
    by_contra hnot_sh
    rw [isShieldedFromClosedSets_def] at hnot_sh
    push Not at hnot_sh
    rcases hnot_sh with ⟨B', hB'_bdd, hB'_nosh⟩
    obtain ⟨B₀, hB₀_mem, hB'_sub⟩ := hbase.2 hB'_bdd
    have hB₀_nosh : ∀ B : Set X, @Bornology.IsBounded X ℬ B → ¬ IsShield B₀ B := by
      intro B hB_bdd hsh
      refine hB'_nosh B hB_bdd ⟨hB'_sub.trans hsh.1, fun C hC hdisj ↦ ?_⟩
      obtain ⟨δ, hδ, hδ_disj⟩ := hsh.2 C hC hdisj
      exact ⟨δ, hδ, hδ_disj.mono_right (thickening_subset_of_subset δ hB'_sub)⟩
    -- For every `B ∈ ℬ₀` with `B₀ ⊆ B`, since `B` is not a shield for `B₀`, obtain closed `C_B`
    -- disjoint from `B` meeting `thickening δ B₀` for every `δ > 0`, and apply Urysohn's lemma.
    let J := {B : Set X // B ∈ ℬ₀ ∧ B₀ ⊆ B}
    have hC_exists : ∀ j : J, ∃ C : Set X, IsClosed C ∧ Disjoint C j.1 ∧
        ∀ δ : ℝ, 0 < δ → (C ∩ thickening δ B₀).Nonempty := by
      intro j
      have hnosh := hB₀_nosh j.1 (hbase.1 j.1 j.2.1)
      rw [isShield_def] at hnosh
      push Not at hnosh
      obtain ⟨C, hC_cl, hC_disj, hC_near⟩ := hnosh j.2.2
      refine ⟨C, hC_cl, hC_disj, fun δ hδ ↦ ?_⟩
      exact Set.not_disjoint_iff_nonempty_inter.mp (hC_near δ hδ)
    choose C hC_closed hC_disj hC_near using hC_exists
    have hf_exists : ∀ j : J, ∃ f : C(X, ℝ),
        (∀ x ∈ j.1, f x = 0) ∧ (∀ x ∈ C j, f x = 1) ∧ ∀ x : X, f x ∈ Icc (0 : ℝ) 1 := by
      intro j
      have hj_cl : IsClosed j.1 := hclosed j.1 j.2.1
      exact exists_continuous_zero_one_of_isClosed hj_cl (hC_closed j) (hC_disj j).symm
    choose f hf_zero hf_one hf_range using hf_exists
    -- Construct a seminorm `ρ` on `C(X, ℝ)` bounded by `ρ_{B₀}^s` (hence `τ_F^s`-continuous,
    -- hence `τ_F`-continuous) with `ρ (f j) ≥ 1` for every `j : J`.
    let p₀ : ExtendedSeminorm ℝ C(X, ℝ) := strongUniformExtendedSeminorm B₀
    obtain ⟨M, hPM⟩ := Submodule.exists_isCompl p₀.finiteSubmodule
    let e := Submodule.prodEquivOfIsCompl p₀.finiteSubmodule M hPM
    let ρ : Seminorm ℝ C(X, ℝ) :=
      p₀.toSeminormOnFinite.comp (LinearMap.fst ℝ p₀.finiteSubmodule M ∘ₗ e.symm.toLinearMap) +
      (0 : Seminorm ℝ M).comp (LinearMap.snd ℝ p₀.finiteSubmodule M ∘ₗ e.symm.toLinearMap)
    have hp₀_cont_s : @Continuous C(X, ℝ) ℝ≥0∞ (strongUniformBornologyTopology ℬ₀) _ p₀ := by
      have hadd_s := (isExtendedLocallyConvex_strongUniformBornologyTopology ℬ₀).1
      rw [p₀.continuous_iff_le_topology hadd_s]
      exact iInf₂_le p₀ ⟨B₀, hB₀_mem, rfl⟩
    have hρ_cont_s : @Continuous C(X, ℝ) ℝ (strongUniformBornologyTopology ℬ₀) _ ρ :=
      (@continuous_directSum_seminorm ℝ C(X, ℝ) _ _ _ (strongUniformBornologyTopology ℬ₀)
        (isExtendedLocallyConvex_strongUniformBornologyTopology ℬ₀).1 p₀ hp₀_cont_s M hPM 0).1
    have hρ_cont_Fs : @Continuous C(X, ℝ) ℝ
        (@flcTopology ℝ C(X, ℝ) _ _ _ (strongUniformBornologyTopology ℬ₀)) _ ρ :=
      (@continuous_seminorm_iff_flc ℝ C(X, ℝ) _ _ _ _ _ (strongUniformBornologyTopology ℬ₀)
        (isExtendedLocallyConvex_strongUniformBornologyTopology ℬ₀) ρ).mp hρ_cont_s
    have hρ_cont_F : @Continuous C(X, ℝ) ℝ
        (@flcTopology ℝ C(X, ℝ) _ _ _ (uniformBornologyTopology ℬ₀)) _ ρ :=
      hflc_eq ▸ hρ_cont_Fs
    have hρ_cont_u : @Continuous C(X, ℝ) ℝ (uniformBornologyTopology ℬ₀) _ ρ :=
      (@continuous_seminorm_iff_flc ℝ C(X, ℝ) _ _ _ _ _ (uniformBornologyTopology ℬ₀)
        (isExtendedLocallyConvex_uniformBornologyTopology ℬ₀) ρ).mpr hρ_cont_F
    -- Since `ρ` is continuous for `τ_ℬ`, `ρ ⁻¹' Iio 1` is a `τ_ℬ`-neighborhood of `0`, so it
    -- contains a finite intersection of balls `{g | ρ_{B_k}(g) < r_k}` for `B_1, …, B_m ∈ ℬ₀`.
    have h0_nhds : ρ ⁻¹' Iio 1 ∈ @nhds C(X, ℝ) (uniformBornologyTopology ℬ₀) 0 := by
      have hopen : @IsOpen C(X, ℝ) (uniformBornologyTopology ℬ₀) (ρ ⁻¹' Iio 1) :=
        @Continuous.isOpen_preimage C(X, ℝ) ℝ (uniformBornologyTopology ℬ₀) _ ρ hρ_cont_u
          (Iio 1) isOpen_Iio
      exact @IsOpen.mem_nhds C(X, ℝ) (uniformBornologyTopology ℬ₀) 0 _ hopen (by simp)
    have h0_nhds' : ρ ⁻¹' Iio 1 ∈
        ⨅ B : ℬ₀, @nhds C(X, ℝ) (uniformExtendedSeminorm B.1).topology 0 := by
      have htop_eq : uniformBornologyTopology ℬ₀ =
          ⨅ B : ℬ₀, (uniformExtendedSeminorm B.1).topology := by
        rw [uniformBornologyTopology_def, iInf_image, iInf_subtype']
      rwa [htop_eq, nhds_iInf] at h0_nhds
    rw [Filter.mem_iInf] at h0_nhds'
    rcases h0_nhds' with ⟨I, hIfin, W, hW, hWU⟩
    -- Take a closed base superset `B* ∈ ℬ₀` containing `B₀ ∪ ⋃_{B ∈ I} B`.
    have hunion_bdd : @Bornology.IsBounded X ℬ (B₀ ∪ ⋃ B ∈ I, B.1) := by
      let _ : Bornology X := ℬ
      refine (hbase.1 B₀ hB₀_mem).union ?_
      exact (Bornology.isBounded_biUnion hIfin).mpr fun B _ ↦ hbase.1 B.1 B.2
    obtain ⟨Bstar, hBstar_mem, hBstar_sub⟩ := hbase.2 hunion_bdd
    let jstar : J := ⟨Bstar, hBstar_mem, subset_union_left.trans hBstar_sub⟩
    -- `f jstar` vanishes on every `B ∈ I`, hence `f jstar ∈ W B` for all `B ∈ I`.
    have hf_in_ball : f jstar ∈ ρ ⁻¹' Iio 1 := by
      rw [hWU, mem_iInter]
      intro B
      obtain ⟨r, hr_pos, hr_sub⟩ :=
        ((uniformExtendedSeminorm B.1.1).hasBasis_nhds_zero).mem_iff.mp (hW B)
      refine hr_sub ?_
      rw [ExtendedSeminorm.mem_ball_zero, uniformExtendedSeminorm_apply]
      have hzero_B : ∀ x ∈ B.1.1, f jstar x = 0 := fun x hx ↦
        hf_zero jstar x (hBstar_sub (Or.inr (mem_biUnion B.2 hx)))
      have hsup0 : (⨆ x ∈ B.1.1, ENNReal.ofReal |f jstar x|) = 0 := by
        refine le_antisymm (iSup₂_le fun x hx ↦ ?_) zero_le
        simp [hzero_B x hx]
      rw [hsup0]
      exact hr_pos
    have hρ_lt1 : ρ (f jstar) < 1 := hf_in_ball
    -- On the other hand, `0 ≤ f jstar ≤ 1`, so `p₀ (f jstar) ≤ 1 < ⊤`,
    -- and `C jstar` meets `thickening δ B₀` for every `δ > 0`, yielding `ρ (f jstar) = 1`.
    have hp₀_le1 : p₀ (f jstar) ≤ 1 := by
      refine iInf₂_le_of_le (1 : ℝ) zero_lt_one (iSup₂_le fun x _ ↦ ?_)
      have hmem := hf_range jstar x
      have habs : |f jstar x| ≤ 1 := abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
      exact (ENNReal.ofReal_le_ofReal habs).trans (by simp)
    have hp₀_ge1 : (1 : ℝ≥0∞) ≤ p₀ (f jstar) := by
      refine le_iInf₂ fun δ hδ ↦ ?_
      obtain ⟨x, hxC, hxthick⟩ := hC_near jstar δ hδ
      have hfx1 : f jstar x = 1 := hf_one jstar x hxC
      calc (1 : ℝ≥0∞) = ENNReal.ofReal |f jstar x| := by simp [hfx1]
        _ ≤ ⨆ y ∈ thickening δ B₀, ENNReal.ofReal |f jstar y| :=
            le_biSup (fun y ↦ ENNReal.ofReal |f jstar y|) hxthick
    have hp₀_eq1 : p₀ (f jstar) = 1 := le_antisymm hp₀_le1 hp₀_ge1
    have hf_fin : f jstar ∈ p₀.finiteSubmodule := by
      change p₀ (f jstar) < ⊤
      rw [hp₀_eq1]
      exact ENNReal.one_lt_top
    have heq_symm : e.symm (f jstar) = (⟨f jstar, hf_fin⟩, 0) := by
      apply e.injective
      rw [e.apply_symm_apply]
      change f jstar = f jstar + 0
      rw [add_zero]
    have hρ_eq1 : ρ (f jstar) = 1 := by
      simp [ρ, heq_symm, hp₀_eq1]
    linarith
  tfae_finish

end FunctionSpaceTopologies

end ExtendedLocallyConvex

end Papers.arxiv_2208_00389
