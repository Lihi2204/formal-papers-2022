module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Hickman, James Wright, "A
   non-archimedean variant of Littlewood--Paley theory for curves", arXiv:2203.13644v1,
   https://arxiv.org/abs/2203.13644v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LocalField.Classification
public import TauCeti.NumberTheory.LocalField.Eisenstein.TotallyRamified
public import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.RingTheory.Polynomial.Eisenstein.DiscreteValuationRing
import TauCeti.RingTheory.Polynomial.Eisenstein.Minpoly

/-!
# Totally Ramified Extensions and Residue-Field Ball Pigeonhole

This module formalizes the Section 2.2 construction of totally ramified finite extensions of
arbitrary positive degree `d ≥ 1` over a nonarchimedean local field `K` (by adjoining a root of
`X ^ d - π_K`), together with the two structural consequences used in Step 4 of Proposition 1.3 of
Hickman–Wright (`arXiv:2203.13644`):

1. **Residue-field cardinality pigeonhole**: if `n < residueChar K`, then no closed ball in `K`
   (under `normalizedNormedField K`) can be covered by at most `n` strictly smaller closed balls.
2. **Value-group radius rigidity in degree `n!`**: in a totally ramified extension `K_∘ / K` of
   degree `n!`, every Phong–Stein–Sturm radius `localPssRadius` attached to roots in `𝒪[K]` at
   level `q_K ^ (-n * a)` belongs to the value group `{q_K ^ (-ν) : ν ∈ ℤ}` of `K_∘`, so equal
   closed balls in `K_∘` have identical radii.

## Main declarations

- `Papers.«arxiv-2203.13644».exists_totallyRamified_intermediateField`: existence of a finite
  intermediate field `L : IntermediateField K (AlgebraicClosure K)` of degree `d` (`1 ≤ d`) that is
  totally ramified over `K`.
- `Papers.«arxiv-2203.13644».normalizedAbsoluteValue_algebraMap_of_isTotallyRamified`: in a
  totally ramified extension `L / K`, `|algebraMap K L x|_L = |x|_K ^ [L : K]`.
- `Papers.«arxiv-2203.13644».not_closedBall_subset_biUnion_ssubset`: residue-field pigeonhole bound
  preventing a closed ball from being covered by `< Nat.card 𝓀[K]` strictly smaller closed balls.
- `Papers.«arxiv-2203.13644».eq_of_closedBall_eq_of_mem_valueGroup`: equality of value-group radii
  for identical closed balls.

## Source correspondence

- Section 2.2 (`\label{sec: background}`, lines 256–259):
  `exists_totallyRamified_intermediateField`,
  `normalizedAbsoluteValue_algebraMap_of_isTotallyRamified`.
- Section 3, Step 4 (`\label{sec: proof}`, lines 473–486):
  `not_closedBall_subset_biUnion_ssubset`, `eq_of_closedBall_eq_of_mem_valueGroup`.
-/

@[expose] public section

namespace Papers.arxiv_2203_13644

noncomputable section

open ValuativeRel IsLocalRing IsNonarchimedeanLocalField Polynomial TauCeti
open scoped IntermediateField NNRat

section TotallyRamifiedConstruction

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- **Section 2.2 construction**: for every nonarchimedean local field `K` and every `d ≥ 1`,
there exists a finite intermediate field `L` of `AlgebraicClosure K / K` of degree `d` which,
equipped with its canonical spectral-norm valuative relation and topology, is a totally ramified
nonarchimedean local field extension of `K`. -/
theorem exists_totallyRamified_intermediateField {d : ℕ} (hd : 1 ≤ d) :
    ∃ (L : IntermediateField K (AlgebraicClosure K)) (_ : Module.Finite K L),
      Module.finrank K L = d ∧
      @IsNonarchimedeanLocalField L _ (finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L)
        (finiteIntermediateFieldTopology K (AlgebraicClosure K) L) ∧
      (let _ : ValuativeRel L := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L
       let _ : TopologicalSpace L := finiteIntermediateFieldTopology K (AlgebraicClosure K) L
       let _ : IsNonarchimedeanLocalField L :=
         finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) L
       ValuativeExtension K L ∧ IsTotallyRamified K L) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hd0 : d ≠ 0 := by omega
  let f : 𝒪[K][X] := X ^ d - C ϖ
  have hf_eis : f.IsEisensteinAt 𝓂[K] :=
    isEisensteinAt_X_pow_sub_C_of_irreducible hϖ hd
  have hf_monic : f.Monic := monic_X_pow_sub_C ϖ hd0
  have hf_deg : f.natDegree = d := by
    dsimp [f]
    exact natDegree_X_pow_sub_C ϖ
  let fK : K[X] := f.map (algebraMap 𝒪[K] K)
  have hfK_monic : fK.Monic := hf_monic.map (algebraMap 𝒪[K] K)
  have hfK_deg : fK.natDegree = d := by
    dsimp [fK]
    rw [hf_monic.natDegree_map, hf_deg]
  have hfK_deg_ne : fK.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hfK_monic.ne_zero, hfK_deg]
    exact Nat.cast_ne_zero.mpr hd0
  obtain ⟨ζ, hζ_root⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) fK hfK_deg_ne
  have hζ_intK : IsIntegral K ζ := ⟨fK, hfK_monic, hζ_root⟩
  let L : IntermediateField K (AlgebraicClosure K) := K⟮ζ⟯
  have hL_fin : Module.Finite K L := IntermediateField.adjoin.finiteDimensional hζ_intK
  let : ValuativeRel L := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L
  let : TopologicalSpace L := finiteIntermediateFieldTopology K (AlgebraicClosure K) L
  have hL_loc : IsNonarchimedeanLocalField L :=
    finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) L
  have hL_ext : ValuativeExtension K L :=
    finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) L
  let ξ : L := IntermediateField.AdjoinSimple.gen K ζ
  have hξ_pow : ξ ^ d = algebraMap K L (ϖ : K) := by
    apply (algebraMap L (AlgebraicClosure K)).injective
    have hval : (algebraMap L (AlgebraicClosure K)) ξ = ζ := rfl
    rw [map_pow, hval, ← IsScalarTower.algebraMap_apply K L (AlgebraicClosure K)]
    have h0 : aeval ζ fK = 0 := hζ_root
    dsimp [fK, f] at h0
    simp only [aeval_map_algebraMap, aeval_sub, aeval_X_pow, aeval_C, sub_eq_zero] at h0
    exact h0
  have hξ_mem : ξ ∈ 𝒪[L] := by
    rw [Valuation.mem_integer_iff]
    have hpow_le : valuation L ξ ^ d ≤ 1 := by
      rw [← map_pow, hξ_pow, ← map_one (valuation L),
        ← Valuation.Compatible.vle_iff_le (v := valuation L),
        ← map_one (algebraMap K L), ValuativeExtension.vle_iff_vle (A := K) (B := L),
        Valuation.Compatible.vle_iff_le (v := valuation K), map_one]
      exact (Valuation.mem_integer_iff (valuation K) (ϖ : K)).mp ϖ.2
    by_contra hgt
    push Not at hgt
    exact not_lt_of_ge hpow_le (one_lt_pow₀ hgt hd0)
  let ξO : 𝒪[L] := ⟨ξ, hξ_mem⟩
  have hξO_root : (f.map (algebraMap 𝒪[K] 𝒪[L])).IsRoot ξO := by
    rw [IsRoot, eval_map]
    apply Subtype.ext
    dsimp [f]
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C, AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow,
      sub_eq_zero]
    exact hξ_pow
  have hassoc : Associated (minpoly 𝒪[K] ξO) f :=
    hf_eis.associated_minpoly hf_eis.isUnit_leadingCoeff hξO_root
  have hξ_intK : IsIntegral K ξ := IsIntegral.of_finite K ξ
  have hξO_int : IsIntegral 𝒪[K] ξO := IsIntegral.of_finite 𝒪[K] ξO
  have hmin_ξ : minpoly K ξ = (minpoly 𝒪[K] ξO).map (algebraMap 𝒪[K] K) := by
    have : IsScalarTower 𝒪[K] 𝒪[L] L := IsScalarTower.of_algebraMap_eq' rfl
    exact minpoly.isIntegrallyClosed_eq_field_fractions K L hξO_int
  have hmin_deg : (minpoly K ξ).natDegree = d := by
    rw [hmin_ξ, (minpoly.monic hξO_int).natDegree_map,
      natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hassoc), hf_deg]
  have hgen : K⟮ξ⟯ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hsub : L ≤ K⟮ξ⟯.map (IsScalarTower.toAlgHom K L (AlgebraicClosure K)) := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨ξ, IntermediateField.mem_adjoin_simple_self K ξ, rfl⟩
    obtain ⟨y, hy, hy_eq⟩ := hsub x.2
    have hyx : y = x := Subtype.ext hy_eq
    exact hyx ▸ hy
  have hL_rank : Module.finrank K L = d := by
    have h1 := IntermediateField.adjoin.finrank hξ_intK
    rw [hgen, IntermediateField.finrank_top', hmin_deg] at h1
    exact h1
  have hgenO : K⟮(ξO : L)⟯ = ⊤ :=
    adjoin_eq_top_of_eisenstein_of_natDegree_eq_finrank hf_eis (hf_deg.trans hL_rank.symm) hξO_root
  have htot : IsTotallyRamified K L :=
    isTotallyRamified_of_eisenstein_adjoin_eq_top hf_eis hξO_root hgenO
  exact ⟨L, hL_fin, hL_rank, hL_loc, hL_ext, htot⟩

end TotallyRamifiedConstruction

section TotallyRamifiedProperties

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

private lemma natCard_residueField_eq_of_isTotallyRamified (h : IsTotallyRamified K L) :
    Nat.card 𝓀[L] = Nat.card 𝓀[K] := by
  rw [natCard_residueField K L, h.inertiaDegree_eq_one, pow_one]

/-- In a totally ramified extension `L / K` of nonarchimedean local fields, the normalized
absolute value on `L` satisfies `|algebraMap K L x|_L = |x|_K ^ [L : K]` for every `x : K`. -/
theorem normalizedAbsoluteValue_algebraMap_of_isTotallyRamified (h : IsTotallyRamified K L)
    (x : K) :
    normalizedAbsoluteValue L (algebraMap K L x) =
      normalizedAbsoluteValue K x ^ Module.finrank K L := by
  have := finite_of_valuativeExtension K L
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [map_zero, map_zero, map_zero, zero_pow (Module.finrank_pos (R := K) (M := L)).ne']
  · let u : Kˣ := Units.mk0 x hx0
    have huL : Units.map (algebraMap K L : K →* L) u =
        Units.mk0 (algebraMap K L x) (map_ne_zero_of_mem_nonZeroDivisors _
          (algebraMap K L).injective (mem_nonZeroDivisors_iff_ne_zero.mpr hx0)) := by
      ext; rfl
    have he : ramificationIndex K L = Module.finrank K L :=
      (isTotallyRamified_iff_ramificationIndex_eq_finrank K L).mp h
    rw [normalizedAbsoluteValue_apply_ne_zero (algebraMap K L x)
        (map_ne_zero_of_mem_nonZeroDivisors _ (algebraMap K L).injective
          (mem_nonZeroDivisors_iff_ne_zero.mpr hx0)),
      normalizedAbsoluteValue_apply_ne_zero x hx0, ← huL,
      toAdd_normalizedValuation_algebraMap, natCard_residueField_eq_of_isTotallyRamified h,
      he, ← zpow_natCast, ← zpow_mul]
    congr 1
    ring

end TotallyRamifiedProperties

section UltrametricBallGeometry

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Every nonzero element `x : K` has normalized absolute value of the form `q_K ^ (-ν)` for some
`ν : ℤ`. -/
theorem exists_normalizedAbsoluteValue_eq_zpow {x : K} (hx : x ≠ 0) :
    ∃ ν : ℤ, (normalizedAbsoluteValue K x : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ (-ν) := by
  refine ⟨(normalizedValuation K (Units.mk0 x hx)).toAdd, ?_⟩
  rw [normalizedAbsoluteValue_apply_ne_zero x hx]
  push_cast
  rfl

/-- Inside an ultrametric normed field, if two closed balls `Metric.closedBall c₁ r₁` and
`Metric.closedBall c₂ r₂` intersect and `r₁ ≤ r₂`, then `Metric.closedBall c₁ r₁ ⊆
Metric.closedBall c₂ r₂`. -/
theorem closedBall_subset_of_nonempty_inter_of_le {F : Type*} [NormedField F]
    [IsUltrametricDist F] {c₁ c₂ : F} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (hne : (Metric.closedBall c₁ r₁ ∩ Metric.closedBall c₂ r₂).Nonempty) :
    Metric.closedBall c₁ r₁ ⊆ Metric.closedBall c₂ r₂ := by
  obtain ⟨w, hw₁, hw₂⟩ := hne
  rw [Metric.mem_closedBall, dist_eq_norm] at hw₁ hw₂
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
  have h1 : ‖z - c₂‖ ≤ max ‖z - c₁‖ ‖c₁ - c₂‖ := by
    simpa [sub_add_sub_cancel] using IsUltrametricDist.norm_add_le_max (z - c₁) (c₁ - c₂)
  have h2 : ‖c₁ - c₂‖ ≤ max ‖w - c₁‖ ‖w - c₂‖ := by
    simpa [sub_add_sub_cancel, norm_sub_rev] using
      IsUltrametricDist.norm_add_le_max (c₁ - w) (w - c₂)
  exact h1.trans (max_le (hz.trans hr) (h2.trans (max_le (hw₁.trans hr) hw₂)))

/-- **Value-group radius rigidity**: if `r₁, r₂` both belong to `{q_K ^ (-ν) : ν ∈ ℤ}` and
`Metric.closedBall c₁ r₁ = Metric.closedBall c₂ r₂` in `(K, normalizedNormedField K)`, then
`r₁ = r₂`. -/
theorem eq_of_closedBall_eq_of_mem_valueGroup {c₁ c₂ : K} {r₁ r₂ : ℝ}
    (hr₁ : ∃ ν : ℤ, r₁ = (Nat.card 𝓀[K] : ℝ) ^ (-ν))
    (hr₂ : ∃ ν : ℤ, r₂ = (Nat.card 𝓀[K] : ℝ) ^ (-ν))
    (hball : let _ := normalizedNormedField K
      Metric.closedBall c₁ r₁ = Metric.closedBall c₂ r₂) :
    r₁ = r₂ := by
  let _ := normalizedNormedField K
  have hq_gt : (1 : ℝ) < Nat.card 𝓀[K] := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  obtain ⟨ν₁, rfl⟩ := hr₁
  obtain ⟨ν₂, rfl⟩ := hr₂
  suffices hle : ∀ (a b : K) (μ₁ μ₂ : ℤ),
      Metric.closedBall a ((Nat.card 𝓀[K] : ℝ) ^ (-μ₁)) ⊆
        Metric.closedBall b ((Nat.card 𝓀[K] : ℝ) ^ (-μ₂)) →
      (Nat.card 𝓀[K] : ℝ) ^ (-μ₁) ≤ (Nat.card 𝓀[K] : ℝ) ^ (-μ₂) from
    le_antisymm (hle c₁ c₂ ν₁ ν₂ hball.le) (hle c₂ c₁ ν₂ ν₁ hball.symm.le)
  intro a b μ₁ μ₂ hsub
  obtain ⟨u, hu⟩ := normalizedValuation_surjective (K := K) (Multiplicative.ofAdd μ₁)
  have ha_mem : a ∈ Metric.closedBall a ((Nat.card 𝓀[K] : ℝ) ^ (-μ₁)) := by
    rw [Metric.mem_closedBall, dist_self]
    positivity
  have hau_mem : a + (u : K) ∈ Metric.closedBall a ((Nat.card 𝓀[K] : ℝ) ^ (-μ₁)) := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, normalizedNormedField_norm_def,
      normalizedAbsoluteValue_coe, hu, toAdd_ofAdd]
    push_cast
    exact le_rfl
  have hb₁ := hsub ha_mem
  have hb₂ := hsub hau_mem
  rw [Metric.mem_closedBall, dist_eq_norm] at hb₁ hb₂
  have hu_le : ‖(u : K)‖ ≤ (Nat.card 𝓀[K] : ℝ) ^ (-μ₂) := by
    have h_ultra : IsUltrametricDist K := normalizedNormedField_isUltrametricDist K
    have htri' : ‖(u : K)‖ ≤ max ‖(a + (u : K)) - b‖ ‖a - b‖ := by
      have h1 := IsUltrametricDist.norm_add_le_max ((a + (u : K)) - b) (b - a)
      simpa [add_sub_sub_cancel, norm_sub_rev] using h1
    exact htri'.trans (max_le hb₂ hb₁)
  rw [normalizedNormedField_norm_def, normalizedAbsoluteValue_coe, hu, toAdd_ofAdd] at hu_le
  simpa using hu_le

/-- **Residue-field cardinality pigeonhole**: under `normalizedNormedField K`, a closed ball
`Metric.closedBall x r` (`0 < r`) cannot be covered by a finite family of strictly smaller closed
balls `Metric.closedBall (c i) (ρ i)` (`i ∈ I`) whenever `I.card < Nat.card 𝓀[K]`. -/
theorem not_closedBall_subset_biUnion_ssubset {ι : Type*} (I : Finset ι)
    (hcard : I.card < Nat.card 𝓀[K]) {x : K} {r : ℝ} (hr : 0 < r)
    (c : ι → K) (ρ : ι → ℝ)
    (hstrict : ∀ i ∈ I, let _ := normalizedNormedField K
      Metric.closedBall (c i) (ρ i) ⊂ Metric.closedBall x r) :
    let _ := normalizedNormedField K
    ¬ (Metric.closedBall x r ⊆ ⋃ i ∈ I, Metric.closedBall (c i) (ρ i)) := by
  classical
  let _ := Fintype.ofFinite 𝓀[K]
  let _ := normalizedNormedField K
  have _ := normalizedNormedField_isUltrametricDist K
  dsimp only
  intro hcov
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  let π : Kˣ := Units.mk0 (ϖ : K) (fun h ↦ hϖ.ne_zero (Subtype.ext h))
  have hπ_norm : ‖(π : K)‖ = (Nat.card 𝓀[K] : ℝ)⁻¹ := by
    rw [normalizedNormedField_norm_def, show (π : K) = (ϖ : K) from rfl,
      normalizedAbsoluteValue_irreducible hϖ]
    push_cast
    rfl
  have hq_gt : (1 : ℝ) < Nat.card 𝓀[K] := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hq_pos : (0 : ℝ) < Nat.card 𝓀[K] := by linarith
  -- Choose `m : ℤ` so that `q_K ^ (-m) ≤ r < q_K ^ (-(m - 1))`.
  let m : ℤ := -⌊Real.log r / Real.log (Nat.card 𝓀[K])⌋
  have hm_le : (Nat.card 𝓀[K] : ℝ) ^ (-m) ≤ r := by
    have h1 : (⌊Real.log r / Real.log (Nat.card 𝓀[K])⌋ : ℝ) ≤
        Real.log r / Real.log (Nat.card 𝓀[K]) := Int.floor_le _
    have h2 : (⌊Real.log r / Real.log (Nat.card 𝓀[K])⌋ : ℝ) * Real.log (Nat.card 𝓀[K]) ≤
        Real.log r := (le_div_iff₀ (Real.log_pos hq_gt)).mp h1
    rw [show (-m : ℤ) = ⌊Real.log r / Real.log (Nat.card 𝓀[K])⌋ by simp [m],
      ← Real.rpow_intCast]
    calc
      (Nat.card 𝓀[K] : ℝ) ^ (⌊Real.log r / Real.log (Nat.card 𝓀[K])⌋ : ℝ)
        = Real.exp (Real.log (Nat.card 𝓀[K]) *
            (⌊Real.log r / Real.log (Nat.card 𝓀[K])⌋ : ℝ)) := by
          rw [Real.rpow_def_of_pos hq_pos]
      _ ≤ Real.exp (Real.log r) := Real.exp_le_exp.mpr (by linarith)
      _ = r := Real.exp_log hr
  have hlt_m_sub : r < (Nat.card 𝓀[K] : ℝ) ^ (-(m - 1)) := by
    have h1 : Real.log r / Real.log (Nat.card 𝓀[K]) <
        (⌊Real.log r / Real.log (Nat.card 𝓀[K])⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h2 : Real.log r <
        ((⌊Real.log r / Real.log (Nat.card 𝓀[K])⌋ : ℝ) + 1) * Real.log (Nat.card 𝓀[K]) :=
      (div_lt_iff₀ (Real.log_pos hq_gt)).mp h1
    have h3 : (-(m - 1) : ℤ) = ⌊Real.log r / Real.log (Nat.card 𝓀[K])⌋ + 1 := by
      simp [m]; ring
    rw [h3, ← Real.rpow_intCast]
    calc
      r = Real.exp (Real.log r) := (Real.exp_log hr).symm
      _ < Real.exp (Real.log (Nat.card 𝓀[K]) *
            ((⌊Real.log r / Real.log (Nat.card 𝓀[K])⌋ + 1 : ℤ) : ℝ)) := by
          refine Real.exp_lt_exp.mpr ?_
          push_cast
          linarith
      _ = (Nat.card 𝓀[K] : ℝ) ^ ((⌊Real.log r / Real.log (Nat.card 𝓀[K])⌋ + 1 : ℤ) : ℝ) := by
          rw [Real.rpow_def_of_pos hq_pos]
  -- Pick a finite set `liftSet : Finset 𝒪[K]` of cardinality `Nat.card 𝓀[K]` lifting `𝓀[K]`.
  choose s_lift hs_lift using residue_surjective (R := 𝒪[K])
  let liftSet : Finset 𝒪[K] := Finset.univ.image s_lift
  have hlift_inj : Set.InjOn s_lift (Finset.univ : Finset 𝓀[K]) := by
    intro a _ b _ hab
    have h1 := congrArg (residue 𝒪[K]) hab
    rwa [hs_lift a, hs_lift b] at h1
  have hlift_card : liftSet.card = Nat.card 𝓀[K] := by
    rw [Finset.card_image_of_injOn hlift_inj, Finset.card_univ, Nat.card_eq_fintype_card]
  -- Map each `a ∈ liftSet` to `x + π^m * a ∈ Metric.closedBall x r`.
  let pts : Finset K := liftSet.image fun a : 𝒪[K] ↦ x + ((π ^ m : Kˣ) : K) * (a : K)
  have hpts_inj : Set.InjOn (fun a : 𝒪[K] ↦ x + ((π ^ m : Kˣ) : K) * (a : K)) liftSet := by
    intro a _ b _ hab
    have h1 : ((π ^ m : Kˣ) : K) * (a : K) = ((π ^ m : Kˣ) : K) * (b : K) :=
      add_left_cancel hab
    have h2 : (a : K) = (b : K) := mul_left_cancel₀ (π ^ m).ne_zero h1
    exact Subtype.ext h2
  have hpts_card : pts.card = Nat.card 𝓀[K] := by
    rw [Finset.card_image_of_injOn hpts_inj, hlift_card]
  have hpts_mem : ∀ z ∈ pts, z ∈ Metric.closedBall x r := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨a, _, rfl⟩ := hz
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Units.val_zpow_eq_zpow_val, norm_zpow, hπ_norm, inv_zpow, ← zpow_neg]
    have ha_le : ‖(a : K)‖ ≤ 1 := by
      rw [normalizedNormedField_norm_def]
      exact_mod_cast (mem_integer_iff_normalizedAbsoluteValue_le_one (a : K)).mp a.2
    exact (mul_le_of_le_one_right (by positivity) ha_le).trans hm_le
  -- By pigeonhole (`I.card < pts.card`), two distinct points `z₁ ≠ z₂` of `pts` fall in the
  -- same ball `Metric.closedBall (c i) (ρ i)` for some `i ∈ I`.
  have hpig : ∃ i ∈ I, ∃ z₁ ∈ pts, ∃ z₂ ∈ pts, z₁ ≠ z₂ ∧
      z₁ ∈ Metric.closedBall (c i) (ρ i) ∧ z₂ ∈ Metric.closedBall (c i) (ρ i) := by
    by_contra hno
    push Not at hno
    have h_le_one : ∀ i ∈ I, (pts.filter fun z ↦ z ∈ Metric.closedBall (c i) (ρ i)).card ≤ 1 := by
      intro i hi
      rw [Finset.card_le_one]
      intro z₁ hz₁ z₂ hz₂
      rw [Finset.mem_filter] at hz₁ hz₂
      by_contra hne
      exact hno i hi z₁ hz₁.1 z₂ hz₂.1 hne hz₁.2 hz₂.2
    have hpts_sub : pts ⊆
        I.biUnion fun i ↦ pts.filter fun z ↦ z ∈ Metric.closedBall (c i) (ρ i) := by
      intro z hz
      have hmem := hcov (hpts_mem z hz)
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨i, hi, hzi⟩ := hmem
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hz, hzi⟩⟩
    have hcard_le : pts.card ≤ I.card := by
      calc
        pts.card ≤ (I.biUnion fun i ↦
            pts.filter fun z ↦ z ∈ Metric.closedBall (c i) (ρ i)).card :=
          Finset.card_le_card hpts_sub
        _ ≤ ∑ i ∈ I, (pts.filter fun z ↦ z ∈ Metric.closedBall (c i) (ρ i)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ I, 1 := Finset.sum_le_sum h_le_one
        _ = I.card := by simp
    omega
  obtain ⟨i, hi, z₁, hz₁, z₂, hz₂, hne, hz₁_ball, hz₂_ball⟩ := hpig
  -- For `z₁ ≠ z₂` in `pts`, `‖z₁ - z₂‖ = q_K ^ (-m)`.
  rw [Finset.mem_image] at hz₁ hz₂
  obtain ⟨a₁, ha₁, rfl⟩ := hz₁
  obtain ⟨a₂, ha₂, rfl⟩ := hz₂
  have ha_ne : a₁ ≠ a₂ := fun h ↦ hne (by simp [h])
  have hres_ne : residue 𝒪[K] a₁ ≠ residue 𝒪[K] a₂ := by
    rw [Finset.mem_image] at ha₁ ha₂
    obtain ⟨k₁, _, rfl⟩ := ha₁
    obtain ⟨k₂, _, rfl⟩ := ha₂
    intro hres
    rw [hs_lift k₁, hs_lift k₂] at hres
    exact ha_ne (congrArg s_lift hres)
  have hdiff_unit : IsUnit (a₁ - a₂) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit (a₁ - a₂)).mp (by rwa [map_sub, sub_ne_zero])
  have hdiff_norm : ‖(x + ((π ^ m : Kˣ) : K) * (a₁ : K)) -
      (x + ((π ^ m : Kˣ) : K) * (a₂ : K))‖ = (Nat.card 𝓀[K] : ℝ) ^ (-m) := by
    have hfactor : (x + ((π ^ m : Kˣ) : K) * (a₁ : K)) - (x + ((π ^ m : Kˣ) : K) * (a₂ : K)) =
        ((π ^ m : Kˣ) : K) * ((a₁ - a₂ : 𝒪[K]) : K) := by
      simp only [AddSubgroupClass.coe_sub]; ring
    rw [hfactor, norm_mul, Units.val_zpow_eq_zpow_val, norm_zpow, hπ_norm, inv_zpow, ← zpow_neg]
    have hu1 : ‖((a₁ - a₂ : 𝒪[K]) : K)‖ = 1 := by
      obtain ⟨u, hu_eq⟩ := hdiff_unit
      rw [← hu_eq, normalizedNormedField_norm_def, normalizedAbsoluteValue_coe_unit]
      norm_num
    rw [hu1, mul_one]
  -- Hence `(Nat.card 𝓀[K] : ℝ) ^ (-m) ≤ ρ i`, so
  -- `Metric.closedBall x r ⊆ Metric.closedBall (c i) (ρ i)`, contradicting strict inclusion.
  rw [Metric.mem_closedBall, dist_eq_norm] at hz₁_ball hz₂_ball
  have hρ_ge : (Nat.card 𝓀[K] : ℝ) ^ (-m) ≤ ρ i := by
    rw [← hdiff_norm]
    have htri : ‖(x + ((π ^ m : Kˣ) : K) * (a₁ : K)) - (x + ((π ^ m : Kˣ) : K) * (a₂ : K))‖ ≤
        max ‖(x + ((π ^ m : Kˣ) : K) * (a₁ : K)) - c i‖
            ‖(x + ((π ^ m : Kˣ) : K) * (a₂ : K)) - c i‖ := by
      have h1 := IsUltrametricDist.norm_add_le_max
        ((x + ((π ^ m : Kˣ) : K) * (a₁ : K)) - c i)
        (c i - (x + ((π ^ m : Kˣ) : K) * (a₂ : K)))
      simpa [add_sub_sub_cancel, norm_sub_rev] using h1
    exact htri.trans (max_le hz₁_ball hz₂_ball)
  have hsub_back : Metric.closedBall x r ⊆ Metric.closedBall (c i) (ρ i) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
    have hyx_le : ‖y - x‖ ≤ (Nat.card 𝓀[K] : ℝ) ^ (-m) := by
      rcases eq_or_ne (y - x) 0 with hy0 | hy0
      · rw [hy0, norm_zero]; positivity
      · obtain ⟨ν, hν⟩ := exists_normalizedAbsoluteValue_eq_zpow (K := K) hy0
        rw [normalizedNormedField_norm_def, hν] at hy ⊢
        have hlt_exp : -(m - 1) > -ν := by
          by_contra hge
          push Not at hge
          exact not_lt_of_ge (zpow_le_zpow_right₀ hq_gt.le hge) (hy.trans_lt hlt_m_sub)
        exact zpow_le_zpow_right₀ hq_gt.le (by omega)
    have htri : ‖y - (x + ((π ^ m : Kˣ) : K) * (a₁ : K))‖ ≤
        max ‖y - x‖ ‖x - (x + ((π ^ m : Kˣ) : K) * (a₁ : K))‖ := by
      have h1 := IsUltrametricDist.norm_add_le_max (y - x)
        (x - (x + ((π ^ m : Kˣ) : K) * (a₁ : K)))
      rwa [sub_add_sub_cancel] at h1
    have htri2 : ‖y - c i‖ ≤
        max (max ‖y - x‖ ‖x - (x + ((π ^ m : Kˣ) : K) * (a₁ : K))‖)
            ‖(x + ((π ^ m : Kˣ) : K) * (a₁ : K)) - c i‖ := by
      have h1 := IsUltrametricDist.norm_add_le_max
        (y - (x + ((π ^ m : Kˣ) : K) * (a₁ : K)))
        ((x + ((π ^ m : Kˣ) : K) * (a₁ : K)) - c i)
      rw [sub_add_sub_cancel] at h1
      exact h1.trans (max_le_max_right _ htri)
    have hx_pt : ‖x - (x + ((π ^ m : Kˣ) : K) * (a₁ : K))‖ ≤ (Nat.card 𝓀[K] : ℝ) ^ (-m) := by
      rw [sub_add_cancel_left, norm_neg, norm_mul, Units.val_zpow_eq_zpow_val, norm_zpow,
        hπ_norm, inv_zpow, ← zpow_neg]
      have ha1_le : ‖(a₁ : K)‖ ≤ 1 := by
        rw [normalizedNormedField_norm_def]
        exact_mod_cast (mem_integer_iff_normalizedAbsoluteValue_le_one (a₁ : K)).mp a₁.2
      exact mul_le_of_le_one_right (by positivity) ha1_le
    exact htri2.trans (max_le (max_le (hyx_le.trans hρ_ge) (hx_pt.trans hρ_ge)) hz₁_ball)
  exact (hstrict i hi).2 hsub_back

end UltrametricBallGeometry

end

end Papers.arxiv_2203_13644
