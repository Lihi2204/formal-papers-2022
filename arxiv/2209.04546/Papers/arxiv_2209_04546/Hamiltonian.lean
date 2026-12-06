/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masao Hirokawa, "Can quantum Rabi model
   with A^2-term avoid no-go theorem for spontaneous SUSY breaking?", arXiv:2209.04546 (v1),
   https://arxiv.org/abs/2209.04546. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.FormPerturbation
public import Papers.arxiv_2209_04546.RabiOperators
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

import TauCeti.Analysis.Normed.Operator.Resolvent.Perturbation

/-!
# Self-Adjointness, Hopfield–Bogoliubov, and Displacement Transformations of the Rabi Hamiltonian

Establishes the unitary displacement transformation `(3)` for `C = 0`, the Hopfield–Bogoliubov
transformation `(2)` for arbitrary `C ≥ 0`, essential self-adjointness on `schwartzSpinSubmodule`,
self-adjointness, lower semiboundedness, compact resolvent of `rabiHamiltonian`, and the
effective-mass field identity `m[r]² = 4 ħ² C ω r² g₀²`.

## Main declarations

* `Papers.«arxiv-2209.04546».utInteractionOp`: bounded interaction
  `-(ħ ω_a / 2) (σ₊ D(2α) + σ₋ D(-2α))` from eq. `(3)`, with self-adjointness and norm bound.
* `Papers.«arxiv-2209.04546».rabiHamiltonian_C_zero_eq_ut`: unitary displacement identity `(3)`.
* `Papers.«arxiv-2209.04546».rabiHamiltonian_hb_trans`: Hopfield–Bogoliubov transformation `(2)`.
* `Papers.«arxiv-2209.04546».isEssentiallySelfAdjoint_rabiCoreH`, `isSelfAdjoint_rabiHamiltonian`,
  `hasLowerBound_rabiHamiltonian`, `hasCompactResolvent_rabiHamiltonian`: spectral foundations.
* `Papers.«arxiv-2209.04546».bosonFieldPhiSchwartz`, `effectiveMassSq`,
  `effectiveMassSq_field_identity`: mass-squared identity from lines 402–406.

## Source correspondence

* `hirokawa_comment_rev2.tex` (`arXiv:2209.04546v1`):
  lines 148–197 (`eq:hb-trans`, `eq:ut`), lines 402–406 (`m[r]²`).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory SchwartzMap
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap Topology

namespace Papers.arxiv_2209_04546

private lemma rabi_ext {ψ φ : RabiHilbert} (h1 : ψ.fst = φ.fst) (h2 : ψ.snd = φ.snd) :
    ψ = φ :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-! ### 1. Displacement Interaction Operator `(3)` and Core Algebra -/

/-- Bounded spin-displacement interaction term `-(ħ ω_a / 2) (σ₊ D(2α) + σ₋ D(-2α))` appearing on
the right-hand side of equation `(3)`. -/
def utInteractionOp (hbar ω_a α : ℝ) : RabiHilbert →L[ℂ] RabiHilbert :=
  -((hbar * ω_a / 2 : ℝ) : ℂ) •
    (spinTensorOp sigmaPlusMat
        (bosonDisplacementOp (2 * α)).toContinuousLinearEquiv.toContinuousLinearMap +
      spinTensorOp sigmaMinusMat
        (bosonDisplacementOp (-(2 * α))).toContinuousLinearEquiv.toContinuousLinearMap)

theorem utInteractionOp_def (hbar ω_a α : ℝ) :
    utInteractionOp hbar ω_a α =
      -((hbar * ω_a / 2 : ℝ) : ℂ) •
        (spinTensorOp sigmaPlusMat
            (bosonDisplacementOp (2 * α)).toContinuousLinearEquiv.toContinuousLinearMap +
          spinTensorOp sigmaMinusMat
            (bosonDisplacementOp (-(2 * α))).toContinuousLinearEquiv.toContinuousLinearMap) :=
  by rfl

@[simp]
theorem utInteractionOp_apply (hbar ω_a α : ℝ) (ψ : RabiHilbert) :
    utInteractionOp hbar ω_a α ψ =
      -((hbar * ω_a / 2 : ℝ) : ℂ) •
        WithLp.toLp 2
          (bosonDisplacementOp (2 * α) ψ.snd, bosonDisplacementOp (-(2 * α)) ψ.fst) := by
  refine rabi_ext ?_ ?_ <;> simp [utInteractionOp_def]

@[simp]
theorem utInteractionOp_zero (hbar ω_a : ℝ) :
    utInteractionOp hbar ω_a 0 = -((hbar * ω_a / 2 : ℝ) : ℂ) • sigmaXOp := by
  refine ContinuousLinearMap.ext fun ψ ↦ rabi_ext ?_ ?_ <;> simp

theorem isSelfAdjoint_utInteractionOp (hbar ω_a α : ℝ) :
    IsSelfAdjoint (utInteractionOp hbar ω_a α) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪utInteractionOp hbar ω_a α x, y⟫_ℂ = ⟪x, utInteractionOp hbar ω_a α y⟫_ℂ
  rw [utInteractionOp_apply, utInteractionOp_apply, inner_smul_left, inner_smul_right,
    map_neg, Complex.conj_ofReal, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  have hf1 : (WithLp.toLp 2 (bosonDisplacementOp (2 * α) x.snd,
      bosonDisplacementOp (-(2 * α)) x.fst)).fst = bosonDisplacementOp (2 * α) x.snd := rfl
  have hs1 : (WithLp.toLp 2 (bosonDisplacementOp (2 * α) x.snd,
      bosonDisplacementOp (-(2 * α)) x.fst)).snd = bosonDisplacementOp (-(2 * α)) x.fst := rfl
  have hf2 : (WithLp.toLp 2 (bosonDisplacementOp (2 * α) y.snd,
      bosonDisplacementOp (-(2 * α)) y.fst)).fst = bosonDisplacementOp (2 * α) y.snd := rfl
  have hs2 : (WithLp.toLp 2 (bosonDisplacementOp (2 * α) y.snd,
      bosonDisplacementOp (-(2 * α)) y.fst)).snd = bosonDisplacementOp (-(2 * α)) y.fst := rfl
  have h1 : ⟪x.fst, bosonDisplacementOp (2 * α) y.snd⟫_ℂ =
      ⟪bosonDisplacementOp (-(2 * α)) x.fst, y.snd⟫_ℂ := by
    have hin :=
      (bosonDisplacementOp (-(2 * α))).inner_map_map x.fst (bosonDisplacementOp (2 * α) y.snd)
    have hid : bosonDisplacementOp (-(2 * α)) (bosonDisplacementOp (2 * α) y.snd) = y.snd := by
      rw [← bosonDisplacementOp_add, neg_add_cancel, bosonDisplacementOp_zero]; rfl
    rw [hid] at hin
    exact hin.symm
  have h2 : ⟪x.snd, bosonDisplacementOp (-(2 * α)) y.fst⟫_ℂ =
      ⟪bosonDisplacementOp (2 * α) x.snd, y.fst⟫_ℂ := by
    have hin :=
      (bosonDisplacementOp (2 * α)).inner_map_map x.snd (bosonDisplacementOp (-(2 * α)) y.fst)
    have hid : bosonDisplacementOp (2 * α) (bosonDisplacementOp (-(2 * α)) y.fst) = y.fst := by
      rw [← bosonDisplacementOp_add, add_neg_cancel, bosonDisplacementOp_zero]; rfl
    rw [hid] at hin
    exact hin.symm
  change -((hbar * ω_a / 2 : ℝ) : ℂ) *
      (⟪(WithLp.toLp 2 _).fst, y.fst⟫_ℂ + ⟪(WithLp.toLp 2 _).snd, y.snd⟫_ℂ) =
    -((hbar * ω_a / 2 : ℝ) : ℂ) *
      (⟪x.fst, (WithLp.toLp 2 _).fst⟫_ℂ + ⟪x.snd, (WithLp.toLp 2 _).snd⟫_ℂ)
  rw [hf1, hs1, hf2, hs2, h1, h2]
  ring

theorem norm_utInteractionOp_le (hbar ω_a α : ℝ) :
    ‖utInteractionOp hbar ω_a α‖ ≤ |hbar * ω_a / 2| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun ψ ↦ ?_
  rw [utInteractionOp_apply, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have hnorm : ‖WithLp.toLp 2 (bosonDisplacementOp (2 * α) ψ.snd,
      bosonDisplacementOp (-(2 * α)) ψ.fst)‖ = ‖ψ‖ := by
    simp only [WithLp.prod_norm_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
      LinearIsometryEquiv.norm_map, add_comm]
  rw [hnorm]

private lemma rabiDisplacementUnitary_toLp (α : ℝ) (f k : 𝓢(ℝ, ℂ)) :
    rabiDisplacementUnitary α (WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume)) =
      WithLp.toLp 2
        ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
            (bosonDisplacementSchwartz (-α) f - bosonDisplacementSchwartz α k)).toLp 2 volume,
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
            (bosonDisplacementSchwartz (-α) f + bosonDisplacementSchwartz α k)).toLp 2 volume) := by
  have hsub : ∀ (c : ℂ) (a b : 𝓢(ℝ, ℂ)),
      c • (a.toLp 2 volume - b.toLp 2 volume) = (c • (a - b)).toLp 2 volume := fun c a b ↦ by
    rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
      ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
      ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume), ← map_sub, ← map_smul]
  have hadd : ∀ (c : ℂ) (a b : 𝓢(ℝ, ℂ)),
      c • (a.toLp 2 volume + b.toLp 2 volume) = (c • (a + b)).toLp 2 volume := fun c a b ↦ by
    rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
      ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
      ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume), ← map_add, ← map_smul]
  simp only [rabiDisplacementUnitary_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    bosonDisplacementOp_toLp, hsub, hadd]

private lemma rabiDisplacementUnitary_symm_toLp (α : ℝ) (a b : 𝓢(ℝ, ℂ)) :
    (rabiDisplacementUnitary α).symm (WithLp.toLp 2 (a.toLp 2 volume, b.toLp 2 volume)) =
      WithLp.toLp 2
        ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • bosonDisplacementSchwartz α (a + b)).toLp 2 volume,
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • bosonDisplacementSchwartz (-α) (b - a)).toLp 2 volume) := by
  have hsub : ∀ a' b' : 𝓢(ℝ, ℂ),
      a'.toLp 2 volume - b'.toLp 2 volume = (a' - b').toLp 2 volume := fun a' b' ↦ by
    rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
      ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
      ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume), ← map_sub]
  have hadd : ∀ a' b' : 𝓢(ℝ, ℂ),
      a'.toLp 2 volume + b'.toLp 2 volume = (a' + b').toLp 2 volume := fun a' b' ↦ by
    rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
      ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
      ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume), ← map_add]
  have hsmul : ∀ (c : ℂ) (a' : 𝓢(ℝ, ℂ)),
      c • a'.toLp 2 volume = (c • a').toLp 2 volume := fun c a' ↦ by
    rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
      ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume), map_smul]
  simp only [rabiDisplacementUnitary_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    hadd, hsub, bosonDisplacementOp_toLp, hsmul]

private lemma bosonDisplacementSchwartz_comp (α β : ℝ) (f : 𝓢(ℝ, ℂ)) :
    bosonDisplacementSchwartz α (bosonDisplacementSchwartz β f) =
      bosonDisplacementSchwartz (α + β) f := by
  ext x; simp only [bosonDisplacementSchwartz_apply]; ring_nf

private lemma rabiCoreH_C_zero_unitaryConj_schwartz (hbar ω_a ω_c g : ℝ) (hω : ω_c ≠ 0) :
    LinearPMap.unitaryConj (rabiDisplacementUnitary (g / ω_c)).symm
        ((rabiCoreH hbar ω_a ω_c g 0).subScalar (-((hbar * g ^ 2 / ω_c : ℝ) : ℂ))) =
      ((utInteractionOp hbar ω_a (g / ω_c) : RabiHilbert →ₗ[ℂ] RabiHilbert)) +ᵥ
        (((hbar * ω_c : ℝ) : ℂ) • rabiBosonNumberHalfOp.domRestrict schwartzSpinSubmodule) := by
  let α : ℝ := g / ω_c
  let U := rabiDisplacementUnitary α
  have hdom_rhs :
      (((utInteractionOp hbar ω_a α : RabiHilbert →ₗ[ℂ] RabiHilbert)) +ᵥ
        (((hbar * ω_c : ℝ) : ℂ) • rabiBosonNumberHalfOp.domRestrict schwartzSpinSubmodule)).domain =
      schwartzSpinSubmodule := by
    ext ψ
    rw [LinearPMap.vadd_domain, LinearPMap.smul_domain, LinearPMap.domRestrict_domain,
      Submodule.mem_inf, mem_schwartzSpinSubmodule_iff, mem_rabiBosonNumberHalfOp_domain_iff]
    refine ⟨fun ⟨h1, _⟩ ↦ h1, ?_⟩
    rintro ⟨f, k, rfl⟩
    exact ⟨⟨f, k, rfl⟩, toLp_mem_bosonNumberHalfOp_domain f, toLp_mem_bosonNumberHalfOp_domain k⟩
  have hdom_lhs :
      (LinearPMap.unitaryConj U.symm
        ((rabiCoreH hbar ω_a ω_c g 0).subScalar (-((hbar * g ^ 2 / ω_c : ℝ) : ℂ)))).domain =
      schwartzSpinSubmodule := by
    ext ψ
    rw [LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
      LinearPMap.subScalar_domain, rabiCoreH_domain]
    refine ⟨fun hUψ ↦ ?_, fun hψ ↦ (rabiDisplacementUnitary_mem_schwartzSpinSubmodule α hψ).1⟩
    simpa only [U, (rabiDisplacementUnitary α).symm_apply_apply] using
      (rabiDisplacementUnitary_mem_schwartzSpinSubmodule α hUψ).2
  refine LinearPMap.ext (hdom_lhs.trans hdom_rhs.symm) fun ψ hψL hψR ↦ ?_
  have hψS : ψ ∈ schwartzSpinSubmodule := hdom_lhs ▸ hψL
  rw [mem_schwartzSpinSubmodule_iff] at hψS
  obtain ⟨f, k, rfl⟩ := hψS
  let u : 𝓢(ℝ, ℂ) := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
    (bosonDisplacementSchwartz (-α) f - bosonDisplacementSchwartz α k)
  let v : 𝓢(ℝ, ℂ) := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
    (bosonDisplacementSchwartz (-α) f + bosonDisplacementSchwartz α k)
  let sw := rabiSchwartzLin hbar ω_a ω_c g 0 (u, v)
  let a : 𝓢(ℝ, ℂ) := sw.1 + ((hbar * g ^ 2 / ω_c : ℝ) : ℂ) • u
  let b : 𝓢(ℝ, ℂ) := sw.2 + ((hbar * g ^ 2 / ω_c : ℝ) : ℂ) • v
  have hs_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hs_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hinv2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 2 = ((Real.sqrt 2 : ℝ) : ℂ) := by
    field_simp [hs_ne]; rw [hs_sq]
  have huv_add : u + v = ((Real.sqrt 2 : ℝ) : ℂ) • bosonDisplacementSchwartz (-α) f := by
    ext x
    simp only [u, v, add_apply, sub_apply, smul_apply, smul_eq_mul]
    linear_combination (2 * bosonDisplacementSchwartz (-α) f x) * hinv2 / 2
  have huv_sub : u - v = -(((Real.sqrt 2 : ℝ) : ℂ) • bosonDisplacementSchwartz α k) := by
    ext x
    simp only [u, v, sub_apply, add_apply, neg_apply, smul_apply, smul_eq_mul]
    linear_combination -(2 * bosonDisplacementSchwartz α k x) * hinv2 / 2
  have hvu_add_eq : v + u = ((Real.sqrt 2 : ℝ) : ℂ) • bosonDisplacementSchwartz (-α) f :=
    (add_comm v u).trans huv_add
  have ha_add_b : a + b =
      ((Real.sqrt 2 : ℝ) : ℂ) • (
        -((hbar * ω_a / 2 : ℝ) : ℂ) • bosonDisplacementSchwartz α k +
        ((hbar * ω_c : ℝ) : ℂ) • bosonNumberHalfSchwartz (bosonDisplacementSchwartz (-α) f) +
        ((hbar * g : ℝ) : ℂ) • bosonFieldSchwartz (bosonDisplacementSchwartz (-α) f) +
        ((hbar * g ^ 2 / ω_c : ℝ) : ℂ) • bosonDisplacementSchwartz (-α) f) := by
    ext x
    have hadd1 := DFunLike.congr_fun huv_add x
    have hsub1 := DFunLike.congr_fun huv_sub x
    have hN := DFunLike.congr_fun ((map_add bosonNumberHalfSchwartz u v).symm.trans
      (congrArg bosonNumberHalfSchwartz huv_add)) x
    have hX := DFunLike.congr_fun ((map_add bosonFieldSchwartz v u).symm.trans
      (congrArg bosonFieldSchwartz hvu_add_eq)) x
    simp only [a, b, sw, rabiSchwartzLin_fst, rabiSchwartzLin_snd, mul_zero, zero_mul,
      Complex.ofReal_zero, zero_smul, add_zero] at *
    simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul, map_smul]
      at hadd1 hsub1 hN hX ⊢
    linear_combination ((hbar * ω_a / 2 : ℝ) : ℂ) * hsub1 +
      ((hbar * ω_c : ℝ) : ℂ) * hN + ((hbar * g : ℝ) : ℂ) * hX +
      ((hbar * g ^ 2 / ω_c : ℝ) : ℂ) * hadd1
  have hb_sub_a : b - a =
      ((Real.sqrt 2 : ℝ) : ℂ) • (
        -((hbar * ω_a / 2 : ℝ) : ℂ) • bosonDisplacementSchwartz (-α) f +
        ((hbar * ω_c : ℝ) : ℂ) • bosonNumberHalfSchwartz (bosonDisplacementSchwartz α k) -
        ((hbar * g : ℝ) : ℂ) • bosonFieldSchwartz (bosonDisplacementSchwartz α k) +
        ((hbar * g ^ 2 / ω_c : ℝ) : ℂ) • bosonDisplacementSchwartz α k) := by
    have hvu_sub : v - u = ((Real.sqrt 2 : ℝ) : ℂ) • bosonDisplacementSchwartz α k := by
      have h := congrArg Neg.neg huv_sub; simpa [neg_sub] using h
    have hvu_add : -(u + v) = -(((Real.sqrt 2 : ℝ) : ℂ) • bosonDisplacementSchwartz (-α) f) :=
      congrArg Neg.neg huv_add
    have huv_field : bosonFieldSchwartz u - bosonFieldSchwartz v =
        -(((Real.sqrt 2 : ℝ) : ℂ) • bosonFieldSchwartz (bosonDisplacementSchwartz α k)) := by
      rw [← map_sub, huv_sub, map_neg, map_smul]
    ext x
    have hsub1 := DFunLike.congr_fun hvu_sub x
    have hadd1 := DFunLike.congr_fun hvu_add x
    have hN := DFunLike.congr_fun ((map_sub bosonNumberHalfSchwartz v u).symm.trans
      (congrArg bosonNumberHalfSchwartz hvu_sub)) x
    have hX := DFunLike.congr_fun huv_field x
    simp only [a, b, sw, rabiSchwartzLin_fst, rabiSchwartzLin_snd, mul_zero, zero_mul,
      Complex.ofReal_zero, zero_smul, add_zero] at *
    simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul, map_smul]
      at hsub1 hadd1 hN hX ⊢
    linear_combination ((hbar * ω_a / 2 : ℝ) : ℂ) * hadd1 +
      ((hbar * ω_c : ℝ) : ℂ) * hN + ((hbar * g : ℝ) : ℂ) * hX +
      ((hbar * g ^ 2 / ω_c : ℝ) : ℂ) * hsub1
  have hf_comp :
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • bosonDisplacementSchwartz α (a + b) =
        ((hbar * ω_c : ℝ) : ℂ) • bosonNumberHalfSchwartz f -
          ((hbar * ω_a / 2 : ℝ) : ℂ) • bosonDisplacementSchwartz (2 * α) k := by
    rw [ha_add_b, map_smul, smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
    simp only [map_add, map_smul]
    have hD1 := bosonDisplacementSchwartz_symm_bosonNumberHalfSchwartz (-α) f
    have hD2 := bosonDisplacementSchwartz_symm_bosonFieldSchwartz (-α) f
    have hD3 : (bosonDisplacementSchwartz (-α)).symm (bosonDisplacementSchwartz (-α) f) = f :=
      (bosonDisplacementSchwartz (-α)).symm_apply_apply f
    simp only [bosonDisplacementSchwartz_symm, neg_neg] at hD1 hD2 hD3
    rw [hD1, hD2, hD3, bosonDisplacementSchwartz_comp, ← two_mul]
    ext x
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, α]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hω]; ring
  have hk_comp :
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • bosonDisplacementSchwartz (-α) (b - a) =
        ((hbar * ω_c : ℝ) : ℂ) • bosonNumberHalfSchwartz k -
          ((hbar * ω_a / 2 : ℝ) : ℂ) • bosonDisplacementSchwartz (-(2 * α)) f := by
    rw [hb_sub_a, map_smul, smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
    simp only [map_add, map_sub, map_smul]
    have hD1 := bosonDisplacementSchwartz_symm_bosonNumberHalfSchwartz α k
    have hD2 := bosonDisplacementSchwartz_symm_bosonFieldSchwartz α k
    have hD3 : (bosonDisplacementSchwartz α).symm (bosonDisplacementSchwartz α k) = k :=
      (bosonDisplacementSchwartz α).symm_apply_apply k
    simp only [bosonDisplacementSchwartz_symm] at hD1 hD2 hD3
    rw [hD1, hD2, hD3, bosonDisplacementSchwartz_comp, show -α + -α = -(2 * α) by ring]
    ext x
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, α]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hω]; ring
  have hU_mem : U (WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume)) ∈
      (rabiCoreH hbar ω_a ω_c g 0).domain := by
    rw [rabiCoreH_domain, rabiDisplacementUnitary_toLp]
    exact mem_schwartzSpinSubmodule_iff.mpr ⟨u, v, rfl⟩
  have hL_eval :
      LinearPMap.unitaryConj U.symm
          ((rabiCoreH hbar ω_a ω_c g 0).subScalar (-((hbar * g ^ 2 / ω_c : ℝ) : ℂ)))
          ⟨WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume), hψL⟩ =
        WithLp.toLp 2
          ((((hbar * ω_c : ℝ) : ℂ) • bosonNumberHalfSchwartz f -
              ((hbar * ω_a / 2 : ℝ) : ℂ) • bosonDisplacementSchwartz (2 * α) k).toLp 2 volume,
            (((hbar * ω_c : ℝ) : ℂ) • bosonNumberHalfSchwartz k -
              ((hbar * ω_a / 2 : ℝ) : ℂ) • bosonDisplacementSchwartz (-(2 * α)) f).toLp 2
              volume) := by
    rw [LinearPMap.unitaryConj_apply]
    have hU_mem_sub : U (WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume)) ∈
        ((rabiCoreH hbar ω_a ω_c g 0).subScalar (-((hbar * g ^ 2 / ω_c : ℝ) : ℂ))).domain := by
      rw [LinearPMap.subScalar_domain]
      exact hU_mem
    have hinner :
        ((rabiCoreH hbar ω_a ω_c g 0).subScalar (-((hbar * g ^ 2 / ω_c : ℝ) : ℂ)))
          ⟨U (WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume)), hU_mem_sub⟩ =
          WithLp.toLp 2 (a.toLp 2 volume, b.toLp 2 volume) := by
      rw [LinearPMap.subScalar_apply]
      have hsub1 : (rabiCoreH hbar ω_a ω_c g 0)
          ⟨U (WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume)), hU_mem⟩ =
          WithLp.toLp 2 (sw.1.toLp 2 volume, sw.2.toLp 2 volume) := by
        have harg : (⟨U (WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume)), hU_mem⟩ :
            (rabiCoreH hbar ω_a ω_c g 0).domain) =
            ⟨WithLp.toLp 2 (u.toLp 2 volume, v.toLp 2 volume),
              toLp_mem_rabiCoreH_domain hbar ω_a ω_c g 0 u v⟩ :=
          Subtype.ext (rabiDisplacementUnitary_toLp α f k)
        rw [harg, rabiCoreH_apply_toLp]
      have hsub_arg : (⟨U (WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume)),
          (LinearPMap.subScalar_domain (rabiCoreH hbar ω_a ω_c g 0)
            (-((hbar * g ^ 2 / ω_c : ℝ) : ℂ))) ▸ hU_mem_sub⟩ :
          (rabiCoreH hbar ω_a ω_c g 0).domain) =
          ⟨U (WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume)), hU_mem⟩ := Subtype.ext rfl
      rw [hsub_arg, hsub1, neg_smul, sub_neg_eq_add]
      have hU_uv : U (WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume)) =
          WithLp.toLp 2 (u.toLp 2 volume, v.toLp 2 volume) := rabiDisplacementUnitary_toLp α f k
      change WithLp.toLp 2 (sw.1.toLp 2 volume, sw.2.toLp 2 volume) +
          ((hbar * g ^ 2 / ω_c : ℝ) : ℂ) • U (WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume)) =
        WithLp.toLp 2 (a.toLp 2 volume, b.toLp 2 volume)
      rw [hU_uv]
      refine rabi_ext ?_ ?_
      · change sw.1.toLp 2 volume + ((hbar * g ^ 2 / ω_c : ℝ) : ℂ) • u.toLp 2 volume =
          a.toLp 2 volume
        rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
          ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
          ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume), ← map_smul, ← map_add]
      · change sw.2.toLp 2 volume + ((hbar * g ^ 2 / ω_c : ℝ) : ℂ) • v.toLp 2 volume =
          b.toLp 2 volume
        rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
          ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
          ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume), ← map_smul, ← map_add]
    have harg_u :
        (⟨(U.symm).symm (WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume)),
          LinearPMap.mem_unitaryConj_domain_iff.mp hψL⟩ :
          ((rabiCoreH hbar ω_a ω_c g 0).subScalar (-((hbar * g ^ 2 / ω_c : ℝ) : ℂ))).domain) =
          ⟨U (WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume)), hU_mem_sub⟩ := by
      apply Subtype.ext
      dsimp only
      rw [LinearIsometryEquiv.symm_symm]
    change U.symm (((rabiCoreH hbar ω_a ω_c g 0).subScalar (-((hbar * g ^ 2 / ω_c : ℝ) : ℂ)))
        ⟨(U.symm).symm (WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume)),
          LinearPMap.mem_unitaryConj_domain_iff.mp hψL⟩) = _
    rw [harg_u, hinner, rabiDisplacementUnitary_symm_toLp α a b, hf_comp, hk_comp]
  have hR_eval :
      (((utInteractionOp hbar ω_a α : RabiHilbert →ₗ[ℂ] RabiHilbert)) +ᵥ
        (((hbar * ω_c : ℝ) : ℂ) • rabiBosonNumberHalfOp.domRestrict schwartzSpinSubmodule))
          ⟨WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume), hψR⟩ =
        WithLp.toLp 2
          ((((hbar * ω_c : ℝ) : ℂ) • bosonNumberHalfSchwartz f -
              ((hbar * ω_a / 2 : ℝ) : ℂ) • bosonDisplacementSchwartz (2 * α) k).toLp 2 volume,
            (((hbar * ω_c : ℝ) : ℂ) • bosonNumberHalfSchwartz k -
              ((hbar * ω_a / 2 : ℝ) : ℂ) • bosonDisplacementSchwartz (-(2 * α)) f).toLp 2
              volume) := by
    rw [LinearPMap.vadd_apply, LinearPMap.smul_apply]
    have hN_eq :
        (rabiBosonNumberHalfOp.domRestrict schwartzSpinSubmodule)
          ⟨WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume), hψR⟩ =
        WithLp.toLp 2 ((bosonNumberHalfSchwartz f).toLp 2 volume,
          (bosonNumberHalfSchwartz k).toLp 2 volume) := by
      have hdom1 : WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume) ∈
          rabiBosonNumberHalfOp.domain :=
        mem_rabiBosonNumberHalfOp_domain_iff.mpr
          ⟨toLp_mem_bosonNumberHalfOp_domain f, toLp_mem_bosonNumberHalfOp_domain k⟩
      rw [LinearPMap.domRestrict_apply
        (x := (⟨WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume), hψR⟩ :
          (rabiBosonNumberHalfOp.domRestrict schwartzSpinSubmodule).domain))
        (y := ⟨WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume), hdom1⟩) rfl]
      refine rabi_ext ?_ ?_
      · rw [rabiBosonNumberHalfOp_apply_fst]
        have hf_sub : (⟨(WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume)).fst,
            (mem_rabiBosonNumberHalfOp_domain_iff.mp hdom1).1⟩ : bosonNumberHalfOp.domain) =
            ⟨f.toLp 2 volume, toLp_mem_bosonNumberHalfOp_domain f⟩ := Subtype.ext rfl
        rw [hf_sub, bosonNumberHalfOp_toLp f]
        rfl
      · rw [rabiBosonNumberHalfOp_apply_snd]
        have hk_sub : (⟨(WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume)).snd,
            (mem_rabiBosonNumberHalfOp_domain_iff.mp hdom1).2⟩ : bosonNumberHalfOp.domain) =
            ⟨k.toLp 2 volume, toLp_mem_bosonNumberHalfOp_domain k⟩ := Subtype.ext rfl
        rw [hk_sub, bosonNumberHalfOp_toLp k]
        rfl
    dsimp only
    rw [hN_eq]
    change utInteractionOp hbar ω_a α (WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume)) +
        ((hbar * ω_c : ℝ) : ℂ) •
          WithLp.toLp 2 ((bosonNumberHalfSchwartz f).toLp 2 volume,
            (bosonNumberHalfSchwartz k).toLp 2 volume) = _
    rw [utInteractionOp_apply]
    refine rabi_ext ?_ ?_
    · change -((hbar * ω_a / 2 : ℝ) : ℂ) •
          bosonDisplacementOp (2 * α) (k.toLp 2 (volume : Measure ℝ)) +
          ((hbar * ω_c : ℝ) : ℂ) • (bosonNumberHalfSchwartz f).toLp 2 (volume : Measure ℝ) =
        (((hbar * ω_c : ℝ) : ℂ) • bosonNumberHalfSchwartz f -
          ((hbar * ω_a / 2 : ℝ) : ℂ) • bosonDisplacementSchwartz (2 * α) k).toLp 2
          (volume : Measure ℝ)
      rw [bosonDisplacementOp_toLp,
        ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
        ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
        ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
        neg_smul,
        ← (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume).map_smul,
        ← (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume).map_neg,
        ← (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume).map_smul,
        ← (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume).map_add, neg_add_eq_sub]
    · change -((hbar * ω_a / 2 : ℝ) : ℂ) •
          bosonDisplacementOp (-(2 * α)) (f.toLp 2 (volume : Measure ℝ)) +
          ((hbar * ω_c : ℝ) : ℂ) • (bosonNumberHalfSchwartz k).toLp 2 (volume : Measure ℝ) =
        (((hbar * ω_c : ℝ) : ℂ) • bosonNumberHalfSchwartz k -
          ((hbar * ω_a / 2 : ℝ) : ℂ) • bosonDisplacementSchwartz (-(2 * α)) f).toLp 2
          (volume : Measure ℝ)
      rw [bosonDisplacementOp_toLp,
        ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
        ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
        ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (p := 2) (μ := volume),
        neg_smul,
        ← (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume).map_smul,
        ← (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume).map_neg,
        ← (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume).map_smul,
        ← (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume).map_add, neg_add_eq_sub]
  exact hL_eval.trans hR_eval.symm

/-! ### 2. Closure, Self-Adjointness, Compact Resolvent, and Lower Bound Helpers -/

private lemma closure_real_smul_of_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T A : H →ₗ.[ℂ] H} (hT_esa : T.IsEssentiallySelfAdjoint)
    (hT_le : T ≤ A) (hA_sa : IsSelfAdjoint A) {c : ℝ} (hc : c ≠ 0) :
    ((c : ℂ) • T).IsEssentiallySelfAdjoint ∧ ((c : ℂ) • T).closure = (c : ℂ) • A := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hT_eq : A = T.closure := hT_esa.eq_closure_of_le_of_isSelfAdjoint hA_sa hT_le
  have hT_adj : T† = A := hT_esa.closure_eq_adjoint.symm.trans hT_eq.symm
  have hcA_sa : IsSelfAdjoint ((c : ℂ) • A) := LinearPMap.isSelfAdjoint_real_smul hA_sa hc
  have hsym : ((c : ℂ) • T).IsFormalAdjoint ((c : ℂ) • T) := fun x y ↦ by
    change ⟪((c : ℂ) • T) x, (y : H)⟫_ℂ = ⟪(x : H), ((c : ℂ) • T) y⟫_ℂ
    rw [LinearPMap.smul_apply, LinearPMap.smul_apply, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    have hx : (x : H) ∈ T.domain := x.2
    have hy : (y : H) ∈ T.domain := y.2
    have hxy := hT_esa.isFormalAdjoint ⟨(x : H), hx⟩ ⟨(y : H), hy⟩
    change ⟪T x, (y : H)⟫_ℂ = ⟪(x : H), T y⟫_ℂ at hxy
    rw [hxy]
  have hdense : Dense (((c : ℂ) • T).domain : Set H) := by
    simpa only [LinearPMap.smul_domain] using hT_esa.dense_domain
  have hadj_sa : IsSelfAdjoint (((c : ℂ) • T)†) := by
    rw [LinearPMap.adjoint_smul T hc', Complex.conj_ofReal, hT_adj]
    exact hcA_sa
  have hesa : ((c : ℂ) • T).IsEssentiallySelfAdjoint :=
    (LinearPMap.isEssentiallySelfAdjoint_iff_isSelfAdjoint_adjoint hdense hsym).mpr hadj_sa
  have hle : (c : ℂ) • T ≤ (c : ℂ) • A :=
    ⟨fun x hx ↦ hT_le.1 hx, fun {x y} hxy ↦ by
      change (c : ℂ) • T x = (c : ℂ) • A y
      rw [hT_le.2 hxy]⟩
  exact ⟨hesa, (hesa.eq_closure_of_le_of_isSelfAdjoint hcA_sa hle).symm⟩

theorem closure_subScalar {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗ.[ℂ] H) (ω : ℂ) :
    (T.subScalar ω).closure = T.closure.subScalar ω := by
  have h1 : T.subScalar ω = T + (-ω • (1 : H →L[ℂ] H)).toPMap ⊤ := by
    rw [LinearPMap.add_toPMap_top_eq_vadd]
    refine LinearPMap.ext (by simp) fun x _ _ ↦ ?_
    simp [LinearPMap.subScalar_apply, LinearPMap.vadd_apply, sub_eq_add_neg, add_comm]
  have h2 : T.closure.subScalar ω = T.closure + (-ω • (1 : H →L[ℂ] H)).toPMap ⊤ := by
    rw [LinearPMap.add_toPMap_top_eq_vadd]
    refine LinearPMap.ext (by simp) fun x _ _ ↦ ?_
    simp [LinearPMap.subScalar_apply, LinearPMap.vadd_apply, sub_eq_add_neg, add_comm]
  rw [h1, h2, LinearPMap.closure_add_toPMap_top]

theorem isEssentiallySelfAdjoint_subScalar_ofReal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →ₗ.[ℂ] H) (r : ℝ) :
    (T.subScalar (r : ℂ)).IsEssentiallySelfAdjoint ↔ T.IsEssentiallySelfAdjoint := by
  have h1 : T.subScalar (r : ℂ) = T + (-(r : ℂ) • (1 : H →L[ℂ] H)).toPMap ⊤ := by
    rw [LinearPMap.add_toPMap_top_eq_vadd]
    refine LinearPMap.ext (by simp) fun x _ _ ↦ ?_
    simp [LinearPMap.subScalar_apply, LinearPMap.vadd_apply, sub_eq_add_neg, add_comm]
  have hsa : IsSelfAdjoint (-(r : ℂ) • (1 : H →L[ℂ] H)) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪(-(r : ℂ)) • x, y⟫_ℂ = ⟪x, (-(r : ℂ)) • y⟫_ℂ
    rw [inner_smul_left, inner_smul_right, map_neg, Complex.conj_ofReal]
  rw [h1, LinearPMap.isEssentiallySelfAdjoint_add_bounded_iff _ hsa]

theorem hasCompactResolvent_of_vadd {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hcomp : A.HasCompactResolvent)
    (B : H →L[ℂ] H) : ((B : H →ₗ[ℂ] H) +ᵥ A).HasCompactResolvent := by
  let r : ℝ := ‖B‖ + 1
  have hr : 0 < r := by positivity
  have hr_ne : r ≠ 0 := hr.ne'
  have hmem := hA.mem_resolventSet_I_mul hr_ne
  have hbd : ‖A.resolvent (Complex.I * (r : ℂ))‖ ≤ r⁻¹ := by
    simpa only [abs_of_pos hr] using hA.norm_resolvent_I_mul_le hr_ne
  have hlt : ‖B‖ * r⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hr]
    linarith
  have hmem_v := ContinuousLinearMap.mem_resolventSet_vadd B hmem hbd hlt
  have hres_v := ContinuousLinearMap.resolvent_vadd B hmem hbd hlt
  refine LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent hmem_v ?_
  rw [hres_v]
  exact (hcomp.isCompactOperator_resolvent hmem).comp_clm _

theorem hasCompactResolvent_subScalar {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →ₗ.[ℂ] H} (hcomp : A.HasCompactResolvent) (c : ℂ) :
    (A.subScalar c).HasCompactResolvent := by
  obtain ⟨z, hz⟩ := hcomp.nonempty_resolventSet
  have hz' : z - c ∈ (A.subScalar c).resolventSet := by
    rw [TauCeti.LinearPMap.mem_resolventSet_subScalar_iff, sub_add_cancel]
    exact hz
  have hz'' : (z - c) + c ∈ A.resolventSet := by simpa only [sub_add_cancel] using hz
  refine LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent hz' ?_
  rw [TauCeti.LinearPMap.resolvent_subScalar hz'', sub_add_cancel]
  exact hcomp.isCompactOperator_resolvent hz

theorem hasCompactResolvent_unitaryConj {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (U : H ≃ₗᵢ[ℂ] H') {A : H →ₗ.[ℂ] H} (hcomp : A.HasCompactResolvent) :
    (LinearPMap.unitaryConj U A).HasCompactResolvent := by
  obtain ⟨z, hz⟩ := hcomp.nonempty_resolventSet
  have hz' : z ∈ (LinearPMap.unitaryConj U A).resolventSet :=
    (LinearPMap.mem_resolventSet_unitaryConj_iff U A z).mpr hz
  refine LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent hz' ?_
  rw [LinearPMap.resolvent_unitaryConj U hz]
  exact (((hcomp.isCompactOperator_resolvent hz).comp_clm _).clm_comp _)

theorem hasLowerBound_real_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →ₗ.[ℂ] H} {γ c : ℝ} (hA : A.HasLowerBound γ) (hc : 0 ≤ c) :
    ((c : ℂ) • A).HasLowerBound (c * γ) := by
  intro x
  change (c * γ) * ‖(x : H)‖ ^ 2 ≤ RCLike.re ⟪(x : H), (c : ℂ) • A ⟨(x : H), x.2⟩⟫_ℂ
  rw [inner_smul_right, RCLike.re_eq_complex_re, Complex.re_ofReal_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA.le_re_inner ⟨(x : H), x.2⟩) hc

theorem hasLowerBound_subScalar_ofReal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →ₗ.[ℂ] H} {γ c : ℝ} (hA : A.HasLowerBound γ) :
    (A.subScalar (c : ℂ)).HasLowerBound (γ - c) := by
  intro x
  change (γ - c) * ‖(x : H)‖ ^ 2 ≤ RCLike.re ⟪(x : H), A.subScalar (c : ℂ) x⟫_ℂ
  rw [LinearPMap.subScalar_apply, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
    map_sub]
  simp only [RCLike.re_eq_complex_re, Complex.coe_algebraMap, ← Complex.ofReal_pow]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hlb := hA.le_re_inner ⟨(x : H), (LinearPMap.subScalar_domain A (c : ℂ)) ▸ x.2⟩
  rw [RCLike.re_eq_complex_re] at hlb
  have hsub : (⟨(x : H), (LinearPMap.subScalar_domain A (c : ℂ)) ▸ x.2⟩ : A.domain) =
      ⟨(x : H), (LinearPMap.subScalar_domain A (c : ℂ)) ▸ x.2⟩ := rfl
  linarith [hlb]

theorem isEssentiallySelfAdjoint_rabiCoreH_C_zero {hbar ω_c : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω_c) (ω_a g : ℝ) :
    (rabiCoreH hbar ω_a ω_c g 0).IsEssentiallySelfAdjoint := by
  let U := rabiDisplacementUnitary (g / ω_c)
  let B := utInteractionOp hbar ω_a (g / ω_c)
  let T := rabiBosonNumberHalfOp.domRestrict schwartzSpinSubmodule
  have hsmul := closure_real_smul_of_eq isEssentiallySelfAdjoint_rabiBosonNumberHalfCore
    LinearPMap.domRestrict_le isSelfAdjoint_rabiBosonNumberHalfOp (mul_pos hh hω).ne'
  have hpert : ((B : RabiHilbert →ₗ[ℂ] RabiHilbert) +ᵥ
      (((hbar * ω_c : ℝ) : ℂ) • T)).IsEssentiallySelfAdjoint := by
    rw [← LinearPMap.add_toPMap_top_eq_vadd]
    exact hsmul.1.add_bounded (isSelfAdjoint_utInteractionOp hbar ω_a (g / ω_c))
  rw [← rabiCoreH_C_zero_unitaryConj_schwartz hbar ω_a ω_c g hω.ne',
    LinearPMap.isEssentiallySelfAdjoint_unitaryConj_iff] at hpert
  exact (isEssentiallySelfAdjoint_subScalar_ofReal _ (-(hbar * g ^ 2 / ω_c))).mp
    (by simpa only [Complex.ofReal_neg] using hpert)

theorem isSelfAdjoint_rabiHamiltonian_C_zero {hbar ω_c : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω_c) (ω_a g : ℝ) :
    IsSelfAdjoint (rabiHamiltonian hbar ω_a ω_c g 0) := by
  rw [rabiHamiltonian_def]
  exact (isEssentiallySelfAdjoint_rabiCoreH_C_zero hh hω ω_a g).isSelfAdjoint_closure

/-- Unitary displacement identity `(3)` for the closed self-adjoint Hamiltonian `H(ω_a, ω_c, g, 0)`.
States `U(g/ω_c)^* (H(ω_a, ω_c, g, 0) + ħ g² / ω_c) U(g/ω_c) =
ħ ω_c (a†a + 1/2) - (ħ ω_a / 2) (σ₊ D(2g/ω_c) + σ₋ D(-2g/ω_c))`. -/
theorem rabiHamiltonian_C_zero_eq_ut {hbar ω_c : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω_c) (ω_a g : ℝ) :
    LinearPMap.unitaryConj (rabiDisplacementUnitary (g / ω_c)).symm
        ((rabiHamiltonian hbar ω_a ω_c g 0).subScalar (-((hbar * g ^ 2 / ω_c : ℝ) : ℂ))) =
      ((utInteractionOp hbar ω_a (g / ω_c) : RabiHilbert →ₗ[ℂ] RabiHilbert)) +ᵥ
        (((hbar * ω_c : ℝ) : ℂ) • rabiBosonNumberHalfOp) := by
  let T := rabiBosonNumberHalfOp.domRestrict schwartzSpinSubmodule
  have hsmul := closure_real_smul_of_eq isEssentiallySelfAdjoint_rabiBosonNumberHalfCore
    LinearPMap.domRestrict_le isSelfAdjoint_rabiBosonNumberHalfOp (mul_pos hh hω).ne'
  rw [rabiHamiltonian_def, ← closure_subScalar, ← LinearPMap.closure_unitaryConj,
    rabiCoreH_C_zero_unitaryConj_schwartz hbar ω_a ω_c g hω.ne',
    ← LinearPMap.add_toPMap_top_eq_vadd, LinearPMap.closure_add_toPMap_top, hsmul.2,
    LinearPMap.add_toPMap_top_eq_vadd]

theorem hasLowerBound_rabiHamiltonian_C_zero {hbar ω_c : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω_c) (ω_a g : ℝ) :
    (rabiHamiltonian hbar ω_a ω_c g 0).HasLowerBound
      (hbar * ω_c / 2 - |hbar * ω_a / 2| - hbar * g ^ 2 / ω_c) := by
  let α : ℝ := g / ω_c
  let U := rabiDisplacementUnitary α
  let H_ut := ((utInteractionOp hbar ω_a α : RabiHilbert →ₗ[ℂ] RabiHilbert)) +ᵥ
    (((hbar * ω_c : ℝ) : ℂ) • rabiBosonNumberHalfOp)
  have hbos_lb : (((hbar * ω_c : ℝ) : ℂ) • rabiBosonNumberHalfOp).HasLowerBound
      (hbar * ω_c / 2) := by
    have h1 := hasLowerBound_real_smul hasLowerBound_rabiBosonNumberHalfOp (mul_pos hh hω).le
    rwa [show hbar * ω_c * (1 / 2) = hbar * ω_c / 2 by ring] at h1
  have hut_lb : H_ut.HasLowerBound (hbar * ω_c / 2 - |hbar * ω_a / 2|) := by
    change (((utInteractionOp hbar ω_a α : RabiHilbert →ₗ[ℂ] RabiHilbert)) +ᵥ
      (((hbar * ω_c : ℝ) : ℂ) • rabiBosonNumberHalfOp)).HasLowerBound _
    rw [← LinearPMap.add_toPMap_top_eq_vadd]
    exact (hbos_lb.add_bounded (utInteractionOp hbar ω_a α)).mono
      (sub_le_sub_left (norm_utInteractionOp_le hbar ω_a α) _)
  have hconj_lb :
      ((rabiHamiltonian hbar ω_a ω_c g 0).subScalar (-((hbar * g ^ 2 / ω_c : ℝ) : ℂ))).HasLowerBound
        (hbar * ω_c / 2 - |hbar * ω_a / 2|) := by
    rw [← LinearPMap.hasLowerBound_unitaryConj_iff U.symm]
    exact (rabiHamiltonian_C_zero_eq_ut hh hω ω_a g).symm ▸ hut_lb
  have hsub : rabiHamiltonian hbar ω_a ω_c g 0 =
      ((rabiHamiltonian hbar ω_a ω_c g 0).subScalar (-((hbar * g ^ 2 / ω_c : ℝ) : ℂ))).subScalar
        ((hbar * g ^ 2 / ω_c : ℝ) : ℂ) := by
    rw [LinearPMap.subScalar_subScalar, neg_add_cancel, LinearPMap.subScalar_zero]
  rw [hsub]
  exact hasLowerBound_subScalar_ofReal hconj_lb

theorem hasCompactResolvent_rabiHamiltonian_C_zero {hbar ω_c : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω_c) (ω_a g : ℝ) :
    (rabiHamiltonian hbar ω_a ω_c g 0).HasCompactResolvent := by
  let U := rabiDisplacementUnitary (g / ω_c)
  have hsmul_sa : IsSelfAdjoint (((hbar * ω_c : ℝ) : ℂ) • rabiBosonNumberHalfOp) :=
    LinearPMap.isSelfAdjoint_real_smul isSelfAdjoint_rabiBosonNumberHalfOp (mul_pos hh hω).ne'
  have hsmul_comp : (((hbar * ω_c : ℝ) : ℂ) • rabiBosonNumberHalfOp).HasCompactResolvent :=
    hasCompactResolvent_real_smul isSelfAdjoint_rabiBosonNumberHalfOp
      hasCompactResolvent_rabiBosonNumberHalfOp (mul_pos hh hω).ne'
  have hut_comp := hasCompactResolvent_of_vadd hsmul_sa hsmul_comp
    (utInteractionOp hbar ω_a (g / ω_c))
  rw [← rabiHamiltonian_C_zero_eq_ut hh hω ω_a g] at hut_comp
  have hshift_comp :
      ((rabiHamiltonian hbar ω_a ω_c g 0).subScalar
        (-((hbar * g ^ 2 / ω_c : ℝ) : ℂ))).HasCompactResolvent := by
    have hconj := hasCompactResolvent_unitaryConj U hut_comp
    rwa [LinearPMap.unitaryConj_unitaryConj_symm] at hconj
  have hsub : rabiHamiltonian hbar ω_a ω_c g 0 =
      ((rabiHamiltonian hbar ω_a ω_c g 0).subScalar (-((hbar * g ^ 2 / ω_c : ℝ) : ℂ))).subScalar
        ((hbar * g ^ 2 / ω_c : ℝ) : ℂ) := by
    rw [LinearPMap.subScalar_subScalar, neg_add_cancel, LinearPMap.subScalar_zero]
  rw [hsub]
  exact hasCompactResolvent_subScalar hshift_comp _

/-! ### 3. Hopfield–Bogoliubov Transformation `(2)` (`C ≥ 0`) -/

private lemma scaleCLE_symm_bosonFieldSchwartz (b : ℝ) (hb : b ≠ 0) (f : 𝓢(ℝ, ℂ)) :
    (MeasureTheory.scaleCLE b hb).symm (bosonFieldSchwartz (MeasureTheory.scaleCLE b hb f)) =
      (b : ℂ) • bosonFieldSchwartz f := by
  have h1 := bosonFieldSchwartz_eq_sqrt_two_position
  rw [h1, smul_apply, smul_apply, map_smul,
    MeasureTheory.scaleCLE_symm_positionSchwartzCLM b hb f, smul_comm]

private lemma scaleCLE_symm_bosonFieldSqSchwartz (b : ℝ) (hb : b ≠ 0) (f : 𝓢(ℝ, ℂ)) :
    (MeasureTheory.scaleCLE b hb).symm (bosonFieldSqSchwartz (MeasureTheory.scaleCLE b hb f)) =
      ((b ^ 2 : ℝ) : ℂ) • bosonFieldSqSchwartz f := by
  have h1 := bosonFieldSqSchwartz_eq_two_position_sq
  rw [h1, smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, map_smul]
  have hq : ∀ g : 𝓢(ℝ, ℂ),
      (MeasureTheory.scaleCLE b hb).symm
          (MeasureTheory.positionSchwartzCLM (MeasureTheory.scaleCLE b hb g)) =
        (b : ℂ) • MeasureTheory.positionSchwartzCLM g :=
    MeasureTheory.scaleCLE_symm_positionSchwartzCLM b hb
  calc (2 : ℂ) • (MeasureTheory.scaleCLE b hb).symm
        (MeasureTheory.positionSchwartzCLM
          (MeasureTheory.positionSchwartzCLM (MeasureTheory.scaleCLE b hb f)))
      = (2 : ℂ) • (MeasureTheory.scaleCLE b hb).symm
          (MeasureTheory.positionSchwartzCLM ((MeasureTheory.scaleCLE b hb)
            ((MeasureTheory.scaleCLE b hb).symm
              (MeasureTheory.positionSchwartzCLM (MeasureTheory.scaleCLE b hb f))))) := by
        rw [(MeasureTheory.scaleCLE b hb).apply_symm_apply]
    _ = (2 : ℂ) • (b : ℂ) • MeasureTheory.positionSchwartzCLM
          ((MeasureTheory.scaleCLE b hb).symm
            (MeasureTheory.positionSchwartzCLM (MeasureTheory.scaleCLE b hb f))) := by
        rw [hq]
    _ = (2 : ℂ) • (b : ℂ) • (b : ℂ) •
          MeasureTheory.positionSchwartzCLM (MeasureTheory.positionSchwartzCLM f) := by
        rw [hq f, map_smul]
    _ = ((b ^ 2 : ℝ) : ℂ) • ((2 : ℂ) •
          MeasureTheory.positionSchwartzCLM (MeasureTheory.positionSchwartzCLM f)) := by
        rw [smul_smul, smul_smul, smul_smul]; congr 1; push_cast; ring

private lemma scaleCLE_symm_bosonNumberHalfSchwartz (b : ℝ) (hb : b ≠ 0) (f : 𝓢(ℝ, ℂ)) :
    (MeasureTheory.scaleCLE b hb).symm
        (bosonNumberHalfSchwartz (MeasureTheory.scaleCLE b hb f)) =
      (1 / 2 : ℂ) • (((b ^ 2 : ℝ) : ℂ) •
          MeasureTheory.positionSchwartzCLM (MeasureTheory.positionSchwartzCLM f) +
        ((b ^ (-2 : ℤ) : ℝ) : ℂ) •
          MeasureTheory.momentumSchwartzCLM (MeasureTheory.momentumSchwartzCLM f)) := by
  have h1 := bosonNumberHalfSchwartz_eq_half_oscillator
  rw [h1, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, map_smul, map_add]
  have hq : ∀ g : 𝓢(ℝ, ℂ),
      (MeasureTheory.scaleCLE b hb).symm
          (MeasureTheory.positionSchwartzCLM (MeasureTheory.scaleCLE b hb g)) =
        (b : ℂ) • MeasureTheory.positionSchwartzCLM g :=
    MeasureTheory.scaleCLE_symm_positionSchwartzCLM b hb
  have hp : ∀ g : 𝓢(ℝ, ℂ),
      (MeasureTheory.scaleCLE b hb).symm
          (MeasureTheory.momentumSchwartzCLM (MeasureTheory.scaleCLE b hb g)) =
        ((b⁻¹ : ℝ) : ℂ) • MeasureTheory.momentumSchwartzCLM g := fun g ↦ by
    simpa [Complex.ofReal_inv] using MeasureTheory.scaleCLE_symm_momentumSchwartzCLM b hb g
  have hqq : (MeasureTheory.scaleCLE b hb).symm
      (MeasureTheory.positionSchwartzCLM
        (MeasureTheory.positionSchwartzCLM (MeasureTheory.scaleCLE b hb f))) =
      ((b ^ 2 : ℝ) : ℂ) •
        MeasureTheory.positionSchwartzCLM (MeasureTheory.positionSchwartzCLM f) := by
    calc (MeasureTheory.scaleCLE b hb).symm
          (MeasureTheory.positionSchwartzCLM
            (MeasureTheory.positionSchwartzCLM (MeasureTheory.scaleCLE b hb f)))
        = (MeasureTheory.scaleCLE b hb).symm
            (MeasureTheory.positionSchwartzCLM ((MeasureTheory.scaleCLE b hb)
              ((MeasureTheory.scaleCLE b hb).symm
                (MeasureTheory.positionSchwartzCLM (MeasureTheory.scaleCLE b hb f))))) := by
          rw [(MeasureTheory.scaleCLE b hb).apply_symm_apply]
      _ = (b : ℂ) • MeasureTheory.positionSchwartzCLM
            ((MeasureTheory.scaleCLE b hb).symm
              (MeasureTheory.positionSchwartzCLM (MeasureTheory.scaleCLE b hb f))) := hq _
      _ = ((b ^ 2 : ℝ) : ℂ) •
            MeasureTheory.positionSchwartzCLM (MeasureTheory.positionSchwartzCLM f) := by
          rw [hq f, map_smul, smul_smul]; congr 1; push_cast; ring
  have hpp : (MeasureTheory.scaleCLE b hb).symm
      (MeasureTheory.momentumSchwartzCLM
        (MeasureTheory.momentumSchwartzCLM (MeasureTheory.scaleCLE b hb f))) =
      ((b ^ (-2 : ℤ) : ℝ) : ℂ) •
        MeasureTheory.momentumSchwartzCLM (MeasureTheory.momentumSchwartzCLM f) := by
    calc (MeasureTheory.scaleCLE b hb).symm
          (MeasureTheory.momentumSchwartzCLM
            (MeasureTheory.momentumSchwartzCLM (MeasureTheory.scaleCLE b hb f)))
        = (MeasureTheory.scaleCLE b hb).symm
            (MeasureTheory.momentumSchwartzCLM ((MeasureTheory.scaleCLE b hb)
              ((MeasureTheory.scaleCLE b hb).symm
                (MeasureTheory.momentumSchwartzCLM (MeasureTheory.scaleCLE b hb f))))) := by
          rw [(MeasureTheory.scaleCLE b hb).apply_symm_apply]
      _ = ((b⁻¹ : ℝ) : ℂ) • MeasureTheory.momentumSchwartzCLM
            ((MeasureTheory.scaleCLE b hb).symm
              (MeasureTheory.momentumSchwartzCLM (MeasureTheory.scaleCLE b hb f))) := hp _
      _ = ((b ^ (-2 : ℤ) : ℝ) : ℂ) •
            MeasureTheory.momentumSchwartzCLM (MeasureTheory.momentumSchwartzCLM f) := by
          rw [hp f, map_smul, smul_smul]
          congr 1; rw [zpow_neg, zpow_two, mul_inv]; push_cast; ring
  rw [hqq, hpp]

private lemma hopfieldBogoliubovUnitary_toLp {ω_c C : ℝ} (hω : 0 < ω_c) (hC : 0 ≤ C)
    (g : ℝ) (f k : 𝓢(ℝ, ℂ)) :
    hopfieldBogoliubovUnitary ω_c g C (WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume)) =
      WithLp.toLp 2
        ((MeasureTheory.scaleCLE (hbScale ω_c g C) (hbScale_ne_zero hω hC g) f).toLp 2 volume,
          (MeasureTheory.scaleCLE (hbScale ω_c g C) (hbScale_ne_zero hω hC g) k).toLp 2
            volume) := by
  rw [hopfieldBogoliubovUnitary_of_pos hω hC g, spinDiagLIE_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, MeasureTheory.scaleLIE_toLp]

private lemma hopfieldBogoliubovUnitary_symm_toLp {ω_c C : ℝ} (hω : 0 < ω_c) (hC : 0 ≤ C)
    (g : ℝ) (f k : 𝓢(ℝ, ℂ)) :
    (hopfieldBogoliubovUnitary ω_c g C).symm (WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume)) =
      WithLp.toLp 2
        (((MeasureTheory.scaleCLE (hbScale ω_c g C) (hbScale_ne_zero hω hC g)).symm f).toLp 2
            volume,
          ((MeasureTheory.scaleCLE (hbScale ω_c g C) (hbScale_ne_zero hω hC g)).symm k).toLp 2
            volume) := by
  rw [hopfieldBogoliubovUnitary_of_pos hω hC g, spinDiagLIE_symm, spinDiagLIE_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, MeasureTheory.scaleLIE_symm,
    MeasureTheory.scaleCLE_symm, MeasureTheory.scaleLIE_toLp]

private lemma rabiCoreH_hb_trans_schwartz {hbar ω_c C : ℝ} (hω : 0 < ω_c) (hC : 0 ≤ C)
    (ω_a g : ℝ) :
    LinearPMap.unitaryConj (hopfieldBogoliubovUnitary ω_c g C).symm
        (rabiCoreH hbar ω_a ω_c g C) =
      rabiCoreH hbar ω_a (hbOmega ω_c g C) (hbCoupling ω_c g C) 0 := by
  let U := hopfieldBogoliubovUnitary ω_c g C
  let s := hbScale ω_c g C
  let hs := hbScale_ne_zero hω hC g
  let S := MeasureTheory.scaleCLE s hs
  have hdom_lhs :
      (LinearPMap.unitaryConj U.symm (rabiCoreH hbar ω_a ω_c g C)).domain =
      schwartzSpinSubmodule := by
    ext ψ
    rw [LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm, rabiCoreH_domain]
    refine ⟨fun hUψ ↦ ?_,
      fun hψ ↦ (hopfieldBogoliubovUnitary_mem_schwartzSpinSubmodule hω hC g hψ).1⟩
    simpa only [U, (hopfieldBogoliubovUnitary ω_c g C).symm_apply_apply] using
      (hopfieldBogoliubovUnitary_mem_schwartzSpinSubmodule hω hC g hUψ).2
  refine LinearPMap.ext (hdom_lhs.trans (rabiCoreH_domain _ _ _ _ _).symm) fun ψ hψL hψR ↦ ?_
  have hψS : ψ ∈ schwartzSpinSubmodule := hdom_lhs ▸ hψL
  rw [mem_schwartzSpinSubmodule_iff] at hψS
  obtain ⟨f, k, rfl⟩ := hψS
  have hω_pos := hbOmega_pos hω hC g
  have hω_sq := hbOmega_sq hω hC g
  have hs_sq : s ^ 2 = ω_c / hbOmega ω_c g C := by
    rw [show s = hbScale ω_c g C from rfl, hbScale_def,
      Real.sq_sqrt (div_pos hω hω_pos).le]
  have hs_inv_sq : s ^ (-2 : ℤ) = hbOmega ω_c g C / ω_c := by
    rw [show s ^ (-2 : ℤ) = (s ^ 2)⁻¹ by norm_num [zpow_neg], hs_sq, inv_div]
  have hcomb : ∀ h : 𝓢(ℝ, ℂ),
      ((hbar * ω_c : ℝ) : ℂ) • S.symm (bosonNumberHalfSchwartz (S h)) +
        ((hbar * C * g ^ 2 : ℝ) : ℂ) • S.symm (bosonFieldSqSchwartz (S h)) =
      ((hbar * hbOmega ω_c g C : ℝ) : ℂ) • bosonNumberHalfSchwartz h := fun h ↦ by
    rw [scaleCLE_symm_bosonNumberHalfSchwartz s hs h,
      scaleCLE_symm_bosonFieldSqSchwartz s hs h, bosonFieldSqSchwartz_eq_two_position_sq,
      bosonNumberHalfSchwartz_eq_half_oscillator, hs_sq, hs_inv_sq]
    ext x
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    push_cast
    have hsq_c : (hbOmega ω_c g C : ℂ) ^ 2 =
        (ω_c : ℂ) ^ 2 + 4 * (C : ℂ) * (ω_c : ℂ) * (g : ℂ) ^ 2 := by exact_mod_cast hω_sq
    have hω_ne : (ω_c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
    have hωg_ne : (hbOmega ω_c g C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω_pos.ne'
    have hq_eq :
        ((hbar : ℂ) * (ω_c : ℂ)) * ((1 / 2 : ℂ) * ((ω_c : ℂ) / (hbOmega ω_c g C : ℂ))) +
          ((hbar : ℂ) * (C : ℂ) * (g : ℂ) ^ 2) * (((ω_c : ℂ) / (hbOmega ω_c g C : ℂ)) * 2) =
        ((hbar : ℂ) * (hbOmega ω_c g C : ℂ)) * (1 / 2 : ℂ) := by
      field_simp [hωg_ne]
      linear_combination -(hbar : ℂ) * hsq_c
    have hp_eq :
        ((hbar : ℂ) * (ω_c : ℂ)) * ((1 / 2 : ℂ) * ((hbOmega ω_c g C : ℂ) / (ω_c : ℂ))) =
        ((hbar : ℂ) * (hbOmega ω_c g C : ℂ)) * (1 / 2 : ℂ) := by
      field_simp [hω_ne]
    linear_combination
      (MeasureTheory.positionSchwartzCLM (MeasureTheory.positionSchwartzCLM h) x) * hq_eq +
      (MeasureTheory.momentumSchwartzCLM (MeasureTheory.momentumSchwartzCLM h) x) * hp_eq
  have hcomp : ∀ p q : 𝓢(ℝ, ℂ),
      S.symm (rabiSchwartzLin hbar ω_a ω_c g C (S p, S q)).1 =
        (rabiSchwartzLin hbar ω_a (hbOmega ω_c g C) (hbCoupling ω_c g C) 0 (p, q)).1 ∧
      S.symm (rabiSchwartzLin hbar ω_a ω_c g C (S p, S q)).2 =
        (rabiSchwartzLin hbar ω_a (hbOmega ω_c g C) (hbCoupling ω_c g C) 0 (p, q)).2 := by
    intro p q
    simp only [rabiSchwartzLin_fst, rabiSchwartzLin_snd, map_add, map_smul,
      S.symm_apply_apply, mul_zero, zero_mul, Complex.ofReal_zero, zero_smul, add_zero]
    have hsf : ∀ r : 𝓢(ℝ, ℂ), S.symm (bosonFieldSchwartz (S r)) =
        (s : ℂ) • bosonFieldSchwartz r := scaleCLE_symm_bosonFieldSchwartz s hs
    have hg_eq : (hbar * g : ℂ) * (s : ℂ) = (hbar * hbCoupling ω_c g C : ℂ) := by
      rw [show s = hbScale ω_c g C from rfl, hbScale_def, hbCoupling_def]
      push_cast; ring
    constructor
    · rw [hsf q]
      have hp := hcomb p
      calc ((hbar * ω_a / 2 : ℝ) : ℂ) • p +
            ((hbar * ω_c : ℝ) : ℂ) • S.symm (bosonNumberHalfSchwartz (S p)) +
            ((hbar * g : ℝ) : ℂ) • (s : ℂ) • bosonFieldSchwartz q +
            ((hbar * C * g ^ 2 : ℝ) : ℂ) • S.symm (bosonFieldSqSchwartz (S p))
          = ((hbar * ω_a / 2 : ℝ) : ℂ) • p +
              (((hbar * ω_c : ℝ) : ℂ) • S.symm (bosonNumberHalfSchwartz (S p)) +
                ((hbar * C * g ^ 2 : ℝ) : ℂ) • S.symm (bosonFieldSqSchwartz (S p))) +
              ((hbar * g : ℝ) : ℂ) • (s : ℂ) • bosonFieldSchwartz q := by abel
        _ = ((hbar * ω_a / 2 : ℝ) : ℂ) • p +
              ((hbar * hbOmega ω_c g C : ℝ) : ℂ) • bosonNumberHalfSchwartz p +
              ((hbar * hbCoupling ω_c g C : ℝ) : ℂ) • bosonFieldSchwartz q := by
            rw [hp, smul_smul]; push_cast; rw [hg_eq]
    · rw [hsf p]
      have hq := hcomb q
      calc -((hbar * ω_a / 2 : ℝ) : ℂ) • q +
            ((hbar * ω_c : ℝ) : ℂ) • S.symm (bosonNumberHalfSchwartz (S q)) +
            ((hbar * g : ℝ) : ℂ) • (s : ℂ) • bosonFieldSchwartz p +
            ((hbar * C * g ^ 2 : ℝ) : ℂ) • S.symm (bosonFieldSqSchwartz (S q))
          = -((hbar * ω_a / 2 : ℝ) : ℂ) • q +
              (((hbar * ω_c : ℝ) : ℂ) • S.symm (bosonNumberHalfSchwartz (S q)) +
                ((hbar * C * g ^ 2 : ℝ) : ℂ) • S.symm (bosonFieldSqSchwartz (S q))) +
              ((hbar * g : ℝ) : ℂ) • (s : ℂ) • bosonFieldSchwartz p := by abel
        _ = -((hbar * ω_a / 2 : ℝ) : ℂ) • q +
              ((hbar * hbOmega ω_c g C : ℝ) : ℂ) • bosonNumberHalfSchwartz q +
              ((hbar * hbCoupling ω_c g C : ℝ) : ℂ) • bosonFieldSchwartz p := by
            rw [hq, smul_smul]; push_cast; rw [hg_eq]
  rw [LinearPMap.unitaryConj_apply]
  have harg : (⟨(U.symm).symm (WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume)),
      LinearPMap.mem_unitaryConj_domain_iff.mp hψL⟩ :
      (rabiCoreH hbar ω_a ω_c g C).domain) =
      ⟨WithLp.toLp 2 ((S f).toLp 2 volume, (S k).toLp 2 volume),
        toLp_mem_rabiCoreH_domain hbar ω_a ω_c g C (S f) (S k)⟩ := by
    apply Subtype.ext
    dsimp only
    rw [LinearIsometryEquiv.symm_symm]
    exact hopfieldBogoliubovUnitary_toLp hω hC g f k
  rw [harg, rabiCoreH_apply_toLp, hopfieldBogoliubovUnitary_symm_toLp hω hC g,
    (hcomp f k).1, (hcomp f k).2]
  have hargR : (⟨WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume), hψR⟩ :
      (rabiCoreH hbar ω_a (hbOmega ω_c g C) (hbCoupling ω_c g C) 0).domain) =
      ⟨WithLp.toLp 2 (f.toLp 2 volume, k.toLp 2 volume),
        toLp_mem_rabiCoreH_domain hbar ω_a (hbOmega ω_c g C) (hbCoupling ω_c g C) 0 f k⟩ := rfl
  rw [hargR, rabiCoreH_apply_toLp]

/-- Hopfield–Bogoliubov unitary transformation `(2)`:
`U_{A²}^* H(ω_a, ω_c, g, C) U_{A²} = H(ω_a, ω(g), g̃, 0)` for all `0 ≤ C`, `0 < ω_c`. -/
theorem rabiHamiltonian_hb_trans {ω_c C : ℝ} (hω : 0 < ω_c) (hC : 0 ≤ C)
    (hbar ω_a g : ℝ) :
    LinearPMap.unitaryConj (hopfieldBogoliubovUnitary ω_c g C).symm
        (rabiHamiltonian hbar ω_a ω_c g C) =
      rabiHamiltonian hbar ω_a (hbOmega ω_c g C) (hbCoupling ω_c g C) 0 := by
  rw [rabiHamiltonian_def, rabiHamiltonian_def, ← LinearPMap.closure_unitaryConj,
    rabiCoreH_hb_trans_schwartz hω hC ω_a g]

theorem isEssentiallySelfAdjoint_rabiCoreH {hbar ω_c C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω_c) (hC : 0 ≤ C) (ω_a g : ℝ) :
    (rabiCoreH hbar ω_a ω_c g C).IsEssentiallySelfAdjoint := by
  rw [← LinearPMap.isEssentiallySelfAdjoint_unitaryConj_iff
      (hopfieldBogoliubovUnitary ω_c g C).symm,
    rabiCoreH_hb_trans_schwartz hω hC ω_a g]
  exact isEssentiallySelfAdjoint_rabiCoreH_C_zero hh (hbOmega_pos hω hC g) ω_a (hbCoupling ω_c g C)

theorem isSelfAdjoint_rabiHamiltonian {hbar ω_c C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω_c) (hC : 0 ≤ C) (ω_a g : ℝ) :
    IsSelfAdjoint (rabiHamiltonian hbar ω_a ω_c g C) := by
  rw [rabiHamiltonian_def]
  exact (isEssentiallySelfAdjoint_rabiCoreH hh hω hC ω_a g).isSelfAdjoint_closure

theorem hasLowerBound_rabiHamiltonian {hbar ω_c C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω_c) (hC : 0 ≤ C) (ω_a g : ℝ) :
    (rabiHamiltonian hbar ω_a ω_c g C).HasLowerBound
      (hbar * hbOmega ω_c g C / 2 - |hbar * ω_a / 2| -
        hbar * hbCoupling ω_c g C ^ 2 / hbOmega ω_c g C) := by
  rw [← LinearPMap.hasLowerBound_unitaryConj_iff (hopfieldBogoliubovUnitary ω_c g C).symm,
    rabiHamiltonian_hb_trans hω hC hbar ω_a g]
  exact hasLowerBound_rabiHamiltonian_C_zero hh (hbOmega_pos hω hC g) ω_a (hbCoupling ω_c g C)

theorem hasCompactResolvent_rabiHamiltonian {hbar ω_c C : ℝ}
    (hh : 0 < hbar) (hω : 0 < ω_c) (hC : 0 ≤ C) (ω_a g : ℝ) :
    (rabiHamiltonian hbar ω_a ω_c g C).HasCompactResolvent := by
  have hcomp := hasCompactResolvent_rabiHamiltonian_C_zero hh (hbOmega_pos hω hC g) ω_a
    (hbCoupling ω_c g C)
  rw [← rabiHamiltonian_hb_trans hω hC hbar ω_a g] at hcomp
  have hback := hasCompactResolvent_unitaryConj (hopfieldBogoliubovUnitary ω_c g C) hcomp
  rwa [LinearPMap.unitaryConj_unitaryConj_symm] at hback

/-! ### 4. Effective-Mass Quadratic Field Identity (`m[r]² = 4 ħ² C ω r² g₀²`) -/

/-- Scaled 1-mode Bose field `φ = √(ħ / (2ω)) (a + a†)` on `𝓢(ℝ, ℂ)` from line 404. -/
def bosonFieldPhiSchwartz (hbar ω : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((Real.sqrt (hbar / (2 * ω)) : ℝ) : ℂ) • bosonFieldSchwartz

/-- Effective boson mass squared `m[r]² = 4 ħ² C ω r² g₀²` from line 406. -/
def effectiveMassSq (hbar ω C r g₀ : ℝ) : ℝ :=
  4 * hbar ^ 2 * C * ω * r ^ 2 * g₀ ^ 2

theorem bosonFieldPhiSchwartz_def (hbar ω : ℝ) :
    bosonFieldPhiSchwartz hbar ω =
      ((Real.sqrt (hbar / (2 * ω)) : ℝ) : ℂ) • bosonFieldSchwartz := by rfl

theorem effectiveMassSq_def (hbar ω C r g₀ : ℝ) :
    effectiveMassSq hbar ω C r g₀ = 4 * hbar ^ 2 * C * ω * r ^ 2 * g₀ ^ 2 := by rfl

/-- Mass-term identity from lines 402–406:
`(m[r]² / (2 ħ²)) φ² = ħ C r² g₀² (a + a†)²` for `0 < ħ` and `0 < ω`. -/
theorem effectiveMassSq_field_identity {hbar ω : ℝ} (hh : 0 < hbar) (hω : 0 < ω)
    (C r g₀ : ℝ) :
    ((effectiveMassSq hbar ω C r g₀ / (2 * hbar ^ 2) : ℝ) : ℂ) •
        (bosonFieldPhiSchwartz hbar ω ∘L bosonFieldPhiSchwartz hbar ω) =
      ((hbar * C * (r * g₀) ^ 2 : ℝ) : ℂ) • bosonFieldSqSchwartz := by
  rw [bosonFieldPhiSchwartz_def, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    smul_smul, smul_smul, ← bosonFieldSqSchwartz_def, effectiveMassSq_def]
  congr 1
  have hsq : Real.sqrt (hbar / (2 * ω)) * Real.sqrt (hbar / (2 * ω)) = hbar / (2 * ω) :=
    Real.mul_self_sqrt (div_nonneg hh.le (by positivity))
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc, hsq]
  congr 1
  field_simp [hh.ne', hω.ne']; ring

end Papers.arxiv_2209_04546

end
