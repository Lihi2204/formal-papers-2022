/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupam Das, Zdzislaw E. Musielak, "General
   Null Lagrangians and Their Novel Role in Classical Dynamics", arXiv:2203.04470 (v2),
   https://arxiv.org/abs/2203.04470, DOI: https://doi.org/10.1088/1402-4896/aca2fe. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04470.Formalism

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Construction of Standard Null Lagrangians and Higher Harmonics

This module formalizes the generating-function construction of standard null Lagrangians and
their higher harmonics:

1. **Null condition and Proposition 1**:
   equivalence of `eulerLagrangeOp L q t = 0` with `d/dt (lagMom L) = lagPosDeriv L`, total
   time-derivative chain rule along planar curves, equivalence of the generating compatibility
   equation with `partialSnd B = partialFst (fun p ↦ p.1 * C p)`, characterization of
   `genNullLagrangian B C f` as a null Lagrangian, and rectangular gauge-potential existence via
   `exists_potential_of_closed_rect`.
2. **Standard null Lagrangian examples**:
   constant-generating simplification on open convex rectangles, linear-in-`x`
   (`stdNull1Lagrangian`), quadratic-in-`x` (`stdNull2Lagrangian`), and trigonometric-exponential
   (`stdNull3Lagrangian`) null Lagrangians, proved globally null under minimal differentiability
   of `f₁, f₂, f₃`.
3. **Higher harmonics and Proposition 2**:
   iterated spatial partial derivatives `iteratedPartialFst`, harmonic binomial operators
   `harmonicOp` (`B_n` and `[x C]_n`), Pascal recurrence `harmonicOp_succ`, commuting partial
   derivatives, higher-harmonic Lagrangians `harmonicAffineLagrangian` and
   `harmonicNullLagrangian`, the inductive step `harmonicNullLagrangian_succ`, the higher-harmonic
   null characterization and smooth sufficiency theorems, explicit first and second harmonics
   (`stdNull1Harmonic1Lagrangian`, `stdNull1Harmonic2Lagrangian`, `stdNull3Harmonic1Lagrangian`),
   and concrete trajectory witnesses.

## Main declarations

* **Null condition and Proposition 1**:
  `eulerLagrangeOp_eq_zero_iff_deriv_lagMom_eq`, `isNullLagrangianOn_iff_deriv_lagMom_eq`,
  `hasDerivAt_along_curve_gen`, `partialFst_mul_fst`, `bcCondition_iff_partialSnd_eq`,
  `bcCondition_iff_partialSnd_eq_expanded`, `isNullLagrangianOn_of_bcCondition`,
  `isNullLagrangianOn_genNullLagrangian_bc_iff`, `exists_gauge_potential_of_bcCondition`.
* **Standard null Lagrangian examples**:
  `eq_of_const_generating_bcCondition`, `genNullLagrangian_const_eq_of_bcCondition`,
  `isNullLagrangianOn_const_genNullLagrangian`, `stdNull1Gen`, `stdNull1C`, `stdNull1Lagrangian`,
  `stdNull2Gen`, `stdNull2C`, `stdNull2Lagrangian`, `stdNull3Gen`, `stdNull3Q`, `stdNull3C`,
  `stdNull3Lagrangian`, with `eulerLagrangeOp = 0` and global `IsNullLagrangian` theorems.
* **Higher harmonics and Proposition 2**:
  `iteratedPartialFst`, `harmonicOp`, `harmonicAffineLagrangian`, `harmonicNullLagrangian`,
  `contDiffOn_iteratedPartialFst`, `partialSnd_iteratedPartialFst`, `contDiffOn_harmonicOp`,
  `harmonicOp_succ`, `partialFst_harmonicOp`, `partialSnd_harmonicOp`,
  `partialSnd_harmonicOp_eq_partialFst_harmonicOp`, `harmonicNullLagrangian_succ`,
  `eulerLagrangeOp_harmonicAffineLagrangian`, `isNullLagrangianOn_harmonicAffineLagrangian_iff`,
  `isNullLagrangianOn_harmonicAffineLagrangian`, `isNullLagrangianOn_harmonicNullLagrangian`,
  `isNullLagrangianOn_harmonicNullLagrangian_of_smooth`.
* **Harmonic examples and witnesses**:
  `stdNull1Harmonic1Lagrangian`, `stdNull1Harmonic2Lagrangian`, `stdNull3Harmonic1Lagrangian`,
  `stdNull1Lagrangian_witness`, `stdNull3Harmonic1Lagrangian_witness`,
  `harmonicNullLagrangian_witness`.

## Source correspondence

Read against `Paper_rd_zm_v20.tex` (`arXiv:2203.04470v2`,
, Section 3.1, lines 289–486):

*  (lines 296–306): `eulerLagrangeOp_eq_zero_iff_deriv_lagMom_eq`,
  `isNullLagrangianOn_iff_deriv_lagMom_eq`.
* ,  (lines 308–333): `hasDerivAt_along_curve_gen`,
  `bcCondition_iff_partialSnd_eq`, `bcCondition_iff_partialSnd_eq_expanded`,
  `isNullLagrangianOn_of_bcCondition`, `isNullLagrangianOn_genNullLagrangian_bc_iff`,
  `exists_gauge_potential_of_bcCondition`.
* Item 1 (lines 337–341): `eq_of_const_generating_bcCondition`,
  `genNullLagrangian_const_eq_of_bcCondition`, `isNullLagrangianOn_const_genNullLagrangian`.
*  (lines 343–359): `stdNull1Gen`, `stdNull1C`, `stdNull1Lagrangian`,
  `eulerLagrangeOp_stdNull1Lagrangian_eq_zero`, `isNullLagrangianOn_stdNull1Lagrangian`,
  `isNullLagrangian_stdNull1Lagrangian`.
*  (lines 361–374): `stdNull2Gen`, `stdNull2C`, `stdNull2Lagrangian`,
  `eulerLagrangeOp_stdNull2Lagrangian_eq_zero`, `isNullLagrangianOn_stdNull2Lagrangian`,
  `isNullLagrangian_stdNull2Lagrangian`.
*  (lines 376–391): `stdNull3Gen`, `stdNull3Q`, `stdNull3C`,
  `stdNull3Lagrangian`, `stdNull3Lagrangian_eq_genNullLagrangian`,
  `eulerLagrangeOp_stdNull3Lagrangian_eq_zero`, `isNullLagrangianOn_stdNull3Lagrangian`,
  `isNullLagrangian_stdNull3Lagrangian`.
* , , ,
   (lines 402–442): `iteratedPartialFst`, `harmonicOp`,
  `harmonicAffineLagrangian`, `harmonicNullLagrangian`, `harmonicOp_succ`,
  `partialSnd_harmonicOp_eq_partialFst_harmonicOp`, `harmonicNullLagrangian_succ`,
  `eulerLagrangeOp_harmonicAffineLagrangian`, `isNullLagrangianOn_harmonicAffineLagrangian`,
  `isNullLagrangianOn_harmonicNullLagrangian`,
  `isNullLagrangianOn_harmonicNullLagrangian_of_smooth`.
* , ,
  (lines 444–483): `stdNull1Harmonic1Lagrangian`, `stdNull1Harmonic2Lagrangian`,
  `stdNull3Harmonic1Lagrangian`, `stdNull1Lagrangian_witness`,
  `stdNull3Harmonic1Lagrangian_witness`, `harmonicNullLagrangian_witness`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2203_04470

/-! ### 1. Null Condition and Generating-Function Compatibility -/

section GeneratingCondition

/-- Vanishing of `eulerLagrangeOp L q t` is equivalent to the momentum balance
`d/dt (lagMom L t (q t) (deriv q t)) = lagPosDeriv L t (q t) (deriv q t)`. -/
theorem eulerLagrangeOp_eq_zero_iff_deriv_lagMom_eq (L : ℝ × ℝ × ℝ → ℝ) (q : ℝ → ℝ) (t : ℝ) :
    eulerLagrangeOp L q t = 0 ↔
      deriv (fun s ↦ lagMom L s (q s) (deriv q s)) t = lagPosDeriv L t (q t) (deriv q t) := by
  rw [eulerLagrangeOp_def, sub_eq_zero]

/-- `L` is a null Lagrangian on `Ω` if and only if `d/dt (lagMom L) = lagPosDeriv L` holds at
every `C²` curve jet in `Ω`. -/
theorem isNullLagrangianOn_iff_deriv_lagMom_eq (L : ℝ × ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ × ℝ)) :
    IsNullLagrangianOn L Ω ↔
      ∀ (q : ℝ → ℝ) (t : ℝ), ContDiffAt ℝ 2 q t → (t, q t, deriv q t) ∈ Ω →
        deriv (fun s ↦ lagMom L s (q s) (deriv q s)) t = lagPosDeriv L t (q t) (deriv q t) := by
  simp only [isNullLagrangianOn_iff, eulerLagrangeOp_eq_zero_iff_deriv_lagMom_eq]

/-- Total time derivative of a `C¹` planar generating function `B : ℝ × ℝ → ℝ` along a
differentiable trajectory `s ↦ (q s, s)` inside an open planar domain `U`. -/
theorem hasDerivAt_along_curve_gen {U : Set (ℝ × ℝ)} (hU : IsOpen U) {B : ℝ × ℝ → ℝ}
    (hB : ContDiffOn ℝ 1 B U) {q : ℝ → ℝ} {t : ℝ} (hq : DifferentiableAt ℝ q t)
    (hmem : (q t, t) ∈ U) :
    HasDerivAt (fun s ↦ B (q s, s))
      (partialFst B (q t, t) * deriv q t + partialSnd B (q t, t)) t := by
  simpa [smul_eq_mul, mul_comm] using
    hasDerivAt_comp_curve hU hB hmem hq.hasDerivAt (hasDerivAt_id t)

/-- Product expansion `∂_x (x * C (x, t)) = ∂_x C (x, t) * x + C (x, t)` for horizontally
differentiable `C`. -/
theorem partialFst_mul_fst {C : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hC : DifferentiableAt ℝ (fun x ↦ C (x, p.2)) p.1) :
    partialFst (fun q ↦ q.1 * C q) p = partialFst C p * p.1 + C p := by
  have h := partialFst_mul (F := Prod.fst) (G := C) (p := p) differentiableAt_id hC
  rw [h, partialFst_fst]
  ring

/-- Along a differentiable curve `q` at `t` with `(q t, t) ∈ U`, the generating-function
compatibility condition `d/dt B (q t, t) = ∂_x B * q' t + ∂_x (x * C)` is equivalent to
`partialSnd B (q t, t) = partialFst (fun p ↦ p.1 * C p) (q t, t)`. -/
theorem bcCondition_iff_partialSnd_eq {U : Set (ℝ × ℝ)} (hU : IsOpen U) {B C : ℝ × ℝ → ℝ}
    (hB : ContDiffOn ℝ 1 B U) {q : ℝ → ℝ} {t : ℝ} (hq : DifferentiableAt ℝ q t)
    (hmem : (q t, t) ∈ U) :
    (deriv (fun s ↦ B (q s, s)) t =
        partialFst B (q t, t) * deriv q t + partialFst (fun p ↦ p.1 * C p) (q t, t)) ↔
      partialSnd B (q t, t) = partialFst (fun p ↦ p.1 * C p) (q t, t) := by
  rw [(hasDerivAt_along_curve_gen hU hB hq hmem).deriv]
  constructor <;> intro h <;> linarith

/-- Expanded form of `bcCondition_iff_partialSnd_eq` for `C¹` planar functions `B, C` on an open
set `U`. -/
theorem bcCondition_iff_partialSnd_eq_expanded {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {B C : ℝ × ℝ → ℝ} (hB : ContDiffOn ℝ 1 B U) (hC : ContDiffOn ℝ 1 C U)
    {q : ℝ → ℝ} {t : ℝ} (hq : DifferentiableAt ℝ q t) (hmem : (q t, t) ∈ U) :
    (deriv (fun s ↦ B (q s, s)) t =
        partialFst B (q t, t) * deriv q t + partialFst (fun p ↦ p.1 * C p) (q t, t)) ↔
      partialSnd B (q t, t) = partialFst C (q t, t) * q t + C (q t, t) := by
  rw [bcCondition_iff_partialSnd_eq hU hB hq hmem,
    partialFst_mul_fst (hC.differentiableAt_fst hU le_rfl hmem)]

/-- Equivalence between `genNullLagrangian B C f` being null on `{z | (z.2.1, z.1) ∈ U}` and
the planar compatibility identity `partialSnd B p = partialFst (fun q ↦ q.1 * C q) p` on `U`
(with no regularity assumed on `f`). -/
theorem isNullLagrangianOn_genNullLagrangian_bc_iff {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {B C : ℝ × ℝ → ℝ} (f : ℝ → ℝ) (hB : ContDiffOn ℝ 1 B U) (hC : ContDiffOn ℝ 1 C U) :
    IsNullLagrangianOn (genNullLagrangian B C f) {z | (z.2.1, z.1) ∈ U} ↔
      ∀ p ∈ U, partialSnd B p = partialFst (fun q ↦ q.1 * C q) p := by
  rw [isNullLagrangianOn_genNullLagrangian_iff hU f hB hC]
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · rw [partialFst_mul_fst (hC.differentiableAt_fst hU le_rfl hp)]
    exact h p hp
  · rw [← partialFst_mul_fst (hC.differentiableAt_fst hU le_rfl hp)]
    exact h p hp

/-- For `C¹` functions `B, C` on an open planar domain `U` satisfying the curve-wise compatibility
equation along every `C²` curve in `U`, `genNullLagrangian B C f` is a null Lagrangian on
`{z | (z.2.1, z.1) ∈ U}` for any `f : ℝ → ℝ`. -/
theorem isNullLagrangianOn_of_bcCondition {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {B C : ℝ × ℝ → ℝ} (f : ℝ → ℝ) (hB : ContDiffOn ℝ 1 B U) (hC : ContDiffOn ℝ 1 C U)
    (hbc : ∀ (q : ℝ → ℝ) (t : ℝ), ContDiffAt ℝ 2 q t → (q t, t) ∈ U →
      deriv (fun s ↦ B (q s, s)) t =
        partialFst B (q t, t) * deriv q t + partialFst (fun p ↦ p.1 * C p) (q t, t)) :
    IsNullLagrangianOn (genNullLagrangian B C f) {z | (z.2.1, z.1) ∈ U} := by
  rw [isNullLagrangianOn_genNullLagrangian_bc_iff hU f hB hC]
  intro ⟨x, t⟩ hp
  exact (bcCondition_iff_partialSnd_eq hU hB (differentiableAt_const x) hp).mp
    (hbc (fun _ ↦ x) t contDiffAt_const hp)

/-- On an open convex rectangle `I ×ˢ J`, any `C¹` generating pair `(B, C)` satisfying
`partialSnd B p = partialFst (fun q ↦ q.1 * C q) p` together with a `C¹` pure-time term `f` on `J`
admits a `C²` gauge potential `Φ` on `I ×ˢ J` whose `gaugeLagrangian Φ` equals
`genNullLagrangian B C f` on `J ×ˢ I ×ˢ univ`. -/
theorem exists_gauge_potential_of_bcCondition {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    (hJ : IsOpen J) (hJc : Convex ℝ J) {B C : ℝ × ℝ → ℝ} {f : ℝ → ℝ}
    (hB : ContDiffOn ℝ 1 B (I ×ˢ J)) (hC : ContDiffOn ℝ 1 C (I ×ˢ J))
    (hf : ContDiffOn ℝ 1 f J)
    (hbc : ∀ p ∈ I ×ˢ J, partialSnd B p = partialFst (fun q ↦ q.1 * C q) p) :
    ∃ Φ : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 Φ (I ×ˢ J) ∧
      ∀ t ∈ J, ∀ x ∈ I, ∀ v : ℝ,
        genNullLagrangian B C f (t, x, v) = gaugeLagrangian Φ (t, x, v) := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, contDiffOn_const, fun _ _ _ hx ↦ False.elim hx⟩
  rcases J.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨0, contDiffOn_const, fun _ ht _ _ ↦ False.elim ht⟩
  let Q : ℝ × ℝ → ℝ := fun p ↦ C p * p.1 + f p.2
  have hQ : ContDiffOn ℝ 1 Q (I ×ˢ J) :=
    (hC.mul contDiffOn_fst).add (hf.comp contDiffOn_snd fun _ hp ↦ hp.2)
  have hclosed : ∀ p ∈ I ×ˢ J, partialSnd B p = partialFst Q p := by
    intro p hp
    have hQfst : partialFst Q p = partialFst (fun q ↦ q.1 * C q) p := by
      have hc : DifferentiableAt ℝ (fun x ↦ C (x, p.2)) p.1 :=
        hC.differentiableAt_fst (hI.prod hJ) le_rfl hp
      have h1 := partialFst_add (F := fun q ↦ C q * q.1) (G := fun q ↦ f q.2)
        (hc.mul differentiableAt_id) (differentiableAt_const (f p.2))
      rw [partialFst_comp_snd, add_zero] at h1
      have h2 : (fun q : ℝ × ℝ ↦ C q * q.1) = fun q : ℝ × ℝ ↦ q.1 * C q := by
        ext q; ring
      rw [show Q = fun q ↦ C q * q.1 + (fun r : ℝ × ℝ ↦ f r.2) q from rfl, h1, h2]
    rw [hQfst, hbc p hp]
  obtain ⟨Φ, hΦ_cd, _, hΦ_fst, hΦ_snd⟩ :=
    exists_potential_of_closed_rect (n := (1 : ℕ∞)) le_rfl hI hIc hJ hJc hx₀ ht₀ (c₀ := 0)
      hB hQ hclosed
  refine ⟨Φ, (by norm_num : ((1 + 1 : ℕ∞) : WithTop ℕ∞) = 2) ▸ hΦ_cd, fun t ht x hx v ↦ ?_⟩
  rw [genNullLagrangian_apply, gaugeLagrangian_apply, hΦ_fst (x, t) ⟨hx, ht⟩,
    hΦ_snd (x, t) ⟨hx, ht⟩]
  dsimp only [Q]
  ring

end GeneratingCondition

/-! ### 2. Standard Null Lagrangian Examples -/

section StandardExamples

/-- When the generating function `B = fun _ ↦ b₀` is constant on an open convex rectangle `I ×ˢ J`
and `C` is `C¹` satisfying the compatibility condition, `x * C (x, t)` is independent of `x`. -/
theorem eq_of_const_generating_bcCondition {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    (hJ : IsOpen J) (b₀ : ℝ) {C : ℝ × ℝ → ℝ} (hC : ContDiffOn ℝ 1 C (I ×ˢ J))
    (hbc : ∀ p ∈ I ×ˢ J, partialSnd (fun _ ↦ b₀) p = partialFst (fun q ↦ q.1 * C q) p)
    {x₁ x₂ t : ℝ} (hx₁ : x₁ ∈ I) (hx₂ : x₂ ∈ I) (ht : t ∈ J) :
    x₁ * C (x₁, t) = x₂ * C (x₂, t) := by
  refine eq_of_partialFst_eq_zero hI hIc hJ (contDiffOn_fst.mul hC) (fun p hp ↦ ?_) hx₁ hx₂ ht
  simpa [partialSnd_const] using (hbc p hp).symm

/-- For a constant generating function `B = fun _ ↦ b₀` on an open convex rectangle `I ×ˢ J`,
`genNullLagrangian (fun _ ↦ b₀) C f (t, x, v)` is independent of `x`. -/
theorem genNullLagrangian_const_eq_of_bcCondition {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    (hJ : IsOpen J) (b₀ : ℝ) {C : ℝ × ℝ → ℝ} (f : ℝ → ℝ) (hC : ContDiffOn ℝ 1 C (I ×ˢ J))
    (hbc : ∀ p ∈ I ×ˢ J, partialSnd (fun _ ↦ b₀) p = partialFst (fun q ↦ q.1 * C q) p)
    {x₁ x₂ t : ℝ} (hx₁ : x₁ ∈ I) (hx₂ : x₂ ∈ I) (ht : t ∈ J) (v : ℝ) :
    genNullLagrangian (fun _ ↦ b₀) C f (t, x₁, v) =
      genNullLagrangian (fun _ ↦ b₀) C f (t, x₂, v) := by
  have heq := eq_of_const_generating_bcCondition hI hIc hJ b₀ hC hbc hx₁ hx₂ ht
  simp only [genNullLagrangian_apply]
  linarith

/-- Any compatible generalized null Lagrangian with constant generating function `fun _ ↦ b₀` is
null on `{z | (z.2.1, z.1) ∈ I ×ˢ J}`. -/
theorem isNullLagrangianOn_const_genNullLagrangian {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    (b₀ : ℝ) {C : ℝ × ℝ → ℝ} (f : ℝ → ℝ) (hC : ContDiffOn ℝ 1 C (I ×ˢ J))
    (hbc : ∀ p ∈ I ×ˢ J, partialSnd (fun _ ↦ b₀) p = partialFst (fun q ↦ q.1 * C q) p) :
    IsNullLagrangianOn (genNullLagrangian (fun _ ↦ b₀) C f) {z | (z.2.1, z.1) ∈ I ×ˢ J} :=
  (isNullLagrangianOn_genNullLagrangian_bc_iff (hI.prod hJ) f contDiffOn_const hC).mpr hbc

private lemma eulerLagrangeOp_affine_slice_eq_zero (L : ℝ × ℝ × ℝ → ℝ) (B Q : ℝ × ℝ → ℝ)
    (f₄ : ℝ → ℝ) {q : ℝ → ℝ} {t d₁ d₂ : ℝ}
    (hL : ∀ s x v, L (s, x, v) = B (x, s) * v + Q (x, s) + f₄ s)
    (hm : HasDerivAt (fun s ↦ B (q s, s)) d₁ t)
    (hp : HasDerivAt (fun y ↦ B (y, t) * deriv q t + Q (y, t)) d₂ (q t))
    (hd : d₁ = d₂) :
    eulerLagrangeOp L q t = 0 := by
  have hmom : ∀ s x v, lagMom L s x v = B (x, s) := fun s x v ↦ by
    rw [lagMom_def, show (fun w ↦ L (s, x, w)) = fun w ↦ B (x, s) * w + (Q (x, s) + f₄ s) from
      funext fun w ↦ by rw [hL, add_assoc]]
    exact (((hasDerivAt_id' v).const_mul (B (x, s))).add_const (Q (x, s) + f₄ s)).deriv.trans
      (mul_one _)
  have hpos : lagPosDeriv L t (q t) (deriv q t) = d₂ := by
    rw [lagPosDeriv_def, show (fun y ↦ L (t, y, deriv q t)) =
        fun y ↦ (B (y, t) * deriv q t + Q (y, t)) + f₄ t from
      funext fun y ↦ hL t y (deriv q t)]
    exact (hp.add_const (f₄ t)).deriv
  exact eulerLagrangeOp_eq_zero_of_hasDerivAt (hpos ▸ hd ▸ hm.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ hmom s (q s) (deriv q s)))

private lemma eulerLagrangeOp_linearGen_eq_zero (L : ℝ × ℝ × ℝ → ℝ) (f₁ f₂ f₃ f₄ : ℝ → ℝ)
    (c k : ℝ) {q : ℝ → ℝ} {t : ℝ} (hf₁ : DifferentiableAt ℝ f₁ t)
    (hf₂ : DifferentiableAt ℝ f₂ t) (hf₃ : DifferentiableAt ℝ f₃ t) (hq : DifferentiableAt ℝ q t)
    (hL : ∀ s x v, L (s, x, v) = (f₁ s * (x + c) + f₂ s * s + f₃ s) * v +
      (deriv f₁ s * (x ^ 2 / 2 + c * x + k) +
        (deriv f₂ s * s + f₂ s + deriv f₃ s) * (x + c)) + f₄ s) :
    eulerLagrangeOp L q t = 0 := by
  let B : ℝ × ℝ → ℝ := fun p ↦ f₁ p.2 * (p.1 + c) + f₂ p.2 * p.2 + f₃ p.2
  let Q : ℝ × ℝ → ℝ := fun p ↦ deriv f₁ p.2 * (p.1 ^ 2 / 2 + c * p.1 + k) +
    (deriv f₂ p.2 * p.2 + f₂ p.2 + deriv f₃ p.2) * (p.1 + c)
  have h1 := hf₁.hasDerivAt.fun_mul (hq.hasDerivAt.add_const c)
  have h2 := hf₂.hasDerivAt.fun_mul (hasDerivAt_id' t)
  have hB := (((hasDerivAt_id' (q t)).add_const c).const_mul (f₁ t)).add_const
    (f₂ t * t + f₃ t) |>.mul_const (deriv q t)
  have hQ1 := (((hasDerivAt_pow 2 (q t)).div_const 2).fun_add
    ((hasDerivAt_id' (q t)).const_mul c) |>.add_const k).const_mul (deriv f₁ t)
  have hQ2 := ((hasDerivAt_id' (q t)).add_const c).const_mul
    (deriv f₂ t * t + f₂ t + deriv f₃ t)
  refine eulerLagrangeOp_affine_slice_eq_zero L B Q f₄ hL
    ((h1.fun_add h2).fun_add hf₃.hasDerivAt)
    ((hB.fun_add (hQ1.fun_add hQ2)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp [B, Q]; ring))
    (by norm_num; ring)

private lemma eulerLagrangeOp_trigExpGen_eq_zero (L : ℝ × ℝ × ℝ → ℝ) (f₁ f₂ f₃ f₄ : ℝ → ℝ)
    (a b m c : ℝ) {q : ℝ → ℝ} {t : ℝ} (hf₁ : DifferentiableAt ℝ f₁ t)
    (hf₂ : DifferentiableAt ℝ f₂ t) (hf₃ : DifferentiableAt ℝ f₃ t) (hq : DifferentiableAt ℝ q t)
    (hL : ∀ s x v, L (s, x, v) =
      (f₁ s * (a * Real.sin x + b * Real.cos x) + m * f₂ s * Real.exp x * s + f₃ s) * v +
        (deriv f₁ s * (b * Real.sin x - a * Real.cos x) +
          m * deriv f₂ s * Real.exp x * s + m * f₂ s * Real.exp x + deriv f₃ s * (x + c)) +
        f₄ s) :
    eulerLagrangeOp L q t = 0 := by
  let B : ℝ × ℝ → ℝ := fun p ↦
    f₁ p.2 * (a * Real.sin p.1 + b * Real.cos p.1) + m * f₂ p.2 * Real.exp p.1 * p.2 + f₃ p.2
  let Q : ℝ × ℝ → ℝ := fun p ↦
    deriv f₁ p.2 * (b * Real.sin p.1 - a * Real.cos p.1) +
      m * deriv f₂ p.2 * Real.exp p.1 * p.2 + m * f₂ p.2 * Real.exp p.1 + deriv f₃ p.2 * (p.1 + c)
  have hsc := ((Real.hasDerivAt_sin (q t)).comp t hq.hasDerivAt |>.const_mul a).fun_add
    ((Real.hasDerivAt_cos (q t)).comp t hq.hasDerivAt |>.const_mul b)
  have hexp := (Real.hasDerivAt_exp (q t)).comp t hq.hasDerivAt
  have h1 := hf₁.hasDerivAt.fun_mul hsc
  have h2 := ((hf₂.hasDerivAt.const_mul m).fun_mul hexp).fun_mul (hasDerivAt_id' t)
  have hm := ((h1.fun_add h2).fun_add hf₃.hasDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by dsimp [B])
  have hB := ((((Real.hasDerivAt_sin (q t)).const_mul a).fun_add
      ((Real.hasDerivAt_cos (q t)).const_mul b)).const_mul (f₁ t)).fun_add
    (((Real.hasDerivAt_exp (q t)).const_mul (m * f₂ t)).mul_const t) |>.add_const (f₃ t)
    |>.mul_const (deriv q t)
  have hQ1 := (((Real.hasDerivAt_sin (q t)).const_mul b).fun_sub
    ((Real.hasDerivAt_cos (q t)).const_mul a)).const_mul (deriv f₁ t)
  have hQ2 := ((Real.hasDerivAt_exp (q t)).const_mul (m * deriv f₂ t)).mul_const t
  have hQ3 := (Real.hasDerivAt_exp (q t)).const_mul (m * f₂ t)
  have hQ4 := ((hasDerivAt_id' (q t)).add_const c).const_mul (deriv f₃ t)
  have hp := (hB.fun_add (((hQ1.fun_add hQ2).fun_add hQ3).fun_add hQ4)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by dsimp [B, Q])
  exact eulerLagrangeOp_affine_slice_eq_zero L B Q f₄ hL hm hp
    (by simp only [Function.comp_apply]; ring)

/-- Linear-in-`x` generating function `B (x, t) = f₁ t * x + f₂ t * t + f₃ t`. -/
def stdNull1Gen (f₁ f₂ f₃ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  f₁ p.2 * p.1 + f₂ p.2 * p.2 + f₃ p.2

/-- Compatible planar coefficient `C (x, t) = (1 / 2) * deriv f₁ t * x + deriv f₂ t * t + f₂ t +
deriv f₃ t` for `stdNull1Gen`. -/
noncomputable def stdNull1C (f₁ f₂ f₃ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2) * deriv f₁ p.2 * p.1 + deriv f₂ p.2 * p.2 + f₂ p.2 + deriv f₃ p.2

/-- First standard null Lagrangian generated by `stdNull1Gen` and `stdNull1C` with pure-time
gauge term `f₄`. -/
noncomputable def stdNull1Lagrangian (f₁ f₂ f₃ f₄ : ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  genNullLagrangian (stdNull1Gen f₁ f₂ f₃) (stdNull1C f₁ f₂ f₃) f₄

/-- Definitional unfolding of `stdNull1Gen`. -/
theorem stdNull1Gen_def (f₁ f₂ f₃ : ℝ → ℝ) (p : ℝ × ℝ) :
    stdNull1Gen f₁ f₂ f₃ p = f₁ p.2 * p.1 + f₂ p.2 * p.2 + f₃ p.2 := (rfl)

@[simp, grind =]
theorem stdNull1Gen_apply (f₁ f₂ f₃ : ℝ → ℝ) (x t : ℝ) :
    stdNull1Gen f₁ f₂ f₃ (x, t) = f₁ t * x + f₂ t * t + f₃ t := (rfl)

/-- Definitional unfolding of `stdNull1C`. -/
theorem stdNull1C_def (f₁ f₂ f₃ : ℝ → ℝ) (p : ℝ × ℝ) :
    stdNull1C f₁ f₂ f₃ p =
      (1 / 2) * deriv f₁ p.2 * p.1 + deriv f₂ p.2 * p.2 + f₂ p.2 + deriv f₃ p.2 := (rfl)

@[simp, grind =]
theorem stdNull1C_apply (f₁ f₂ f₃ : ℝ → ℝ) (x t : ℝ) :
    stdNull1C f₁ f₂ f₃ (x, t) =
      (1 / 2) * deriv f₁ t * x + deriv f₂ t * t + f₂ t + deriv f₃ t := (rfl)

/-- Definitional unfolding of `stdNull1Lagrangian`. -/
theorem stdNull1Lagrangian_def (f₁ f₂ f₃ f₄ : ℝ → ℝ) :
    stdNull1Lagrangian f₁ f₂ f₃ f₄ =
      genNullLagrangian (stdNull1Gen f₁ f₂ f₃) (stdNull1C f₁ f₂ f₃) f₄ := (rfl)

@[simp, grind =]
theorem stdNull1Lagrangian_apply (f₁ f₂ f₃ f₄ : ℝ → ℝ) (t x v : ℝ) :
    stdNull1Lagrangian f₁ f₂ f₃ f₄ (t, x, v) =
      (f₁ t * x + f₂ t * t + f₃ t) * v +
        ((1 / 2) * deriv f₁ t * x + deriv f₂ t * t + f₂ t + deriv f₃ t) * x + f₄ t := by
  rw [stdNull1Lagrangian_def, genNullLagrangian_apply, stdNull1Gen_apply, stdNull1C_apply]

/-- Vanishing of `eulerLagrangeOp` on `stdNull1Lagrangian f₁ f₂ f₃ f₄` along any differentiable
curve `q` at `t` where `f₁, f₂, f₃` are differentiable (with no assumptions on `f₄`). -/
theorem eulerLagrangeOp_stdNull1Lagrangian_eq_zero {f₁ f₂ f₃ : ℝ → ℝ} (f₄ : ℝ → ℝ)
    {q : ℝ → ℝ} {t : ℝ} (hf₁ : DifferentiableAt ℝ f₁ t) (hf₂ : DifferentiableAt ℝ f₂ t)
    (hf₃ : DifferentiableAt ℝ f₃ t) (hq : DifferentiableAt ℝ q t) :
    eulerLagrangeOp (stdNull1Lagrangian f₁ f₂ f₃ f₄) q t = 0 :=
  eulerLagrangeOp_linearGen_eq_zero (stdNull1Lagrangian f₁ f₂ f₃ f₄) f₁ f₂ f₃ f₄ 0 0 hf₁ hf₂ hf₃ hq
    fun s x v ↦ by simp only [stdNull1Lagrangian_apply]; ring

/-- On any time set `J` where `f₁, f₂, f₃` are differentiable, `stdNull1Lagrangian f₁ f₂ f₃ f₄`
is a null Lagrangian on `{z | z.1 ∈ J}`. -/
theorem isNullLagrangianOn_stdNull1Lagrangian {J : Set ℝ} {f₁ f₂ f₃ : ℝ → ℝ} (f₄ : ℝ → ℝ)
    (hf₁ : ∀ t ∈ J, DifferentiableAt ℝ f₁ t) (hf₂ : ∀ t ∈ J, DifferentiableAt ℝ f₂ t)
    (hf₃ : ∀ t ∈ J, DifferentiableAt ℝ f₃ t) :
    IsNullLagrangianOn (stdNull1Lagrangian f₁ f₂ f₃ f₄) {z | z.1 ∈ J} :=
  fun _ t hq hmem ↦ eulerLagrangeOp_stdNull1Lagrangian_eq_zero f₄ (hf₁ t hmem) (hf₂ t hmem)
    (hf₃ t hmem) (hq.differentiableAt two_ne_zero)

/-- Global nullity of `stdNull1Lagrangian f₁ f₂ f₃ f₄` for globally differentiable `f₁, f₂, f₃`
(and arbitrary `f₄`). -/
theorem isNullLagrangian_stdNull1Lagrangian {f₁ f₂ f₃ : ℝ → ℝ} (f₄ : ℝ → ℝ)
    (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂) (hf₃ : Differentiable ℝ f₃) :
    IsNullLagrangian (stdNull1Lagrangian f₁ f₂ f₃ f₄) := by
  simpa [isNullLagrangian_def] using
    isNullLagrangianOn_stdNull1Lagrangian (J := Set.univ) f₄ (fun t _ ↦ hf₁ t)
      (fun t _ ↦ hf₂ t) (fun t _ ↦ hf₃ t)

/-- Quadratic-in-`x` generating function `B (x, t) = f₁ t * x ^ 2 + f₂ t * t + f₃ t`. -/
def stdNull2Gen (f₁ f₂ f₃ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  f₁ p.2 * p.1 ^ 2 + f₂ p.2 * p.2 + f₃ p.2

/-- Compatible planar coefficient `C (x, t) = (1 / 3) * deriv f₁ t * x ^ 2 + deriv f₂ t * t +
f₂ t + deriv f₃ t` for `stdNull2Gen`. -/
noncomputable def stdNull2C (f₁ f₂ f₃ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 3) * deriv f₁ p.2 * p.1 ^ 2 + deriv f₂ p.2 * p.2 + f₂ p.2 + deriv f₃ p.2

/-- Second standard null Lagrangian generated by `stdNull2Gen` and `stdNull2C` with pure-time
gauge term `f₄`. -/
noncomputable def stdNull2Lagrangian (f₁ f₂ f₃ f₄ : ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  genNullLagrangian (stdNull2Gen f₁ f₂ f₃) (stdNull2C f₁ f₂ f₃) f₄

/-- Definitional unfolding of `stdNull2Gen`. -/
theorem stdNull2Gen_def (f₁ f₂ f₃ : ℝ → ℝ) (p : ℝ × ℝ) :
    stdNull2Gen f₁ f₂ f₃ p = f₁ p.2 * p.1 ^ 2 + f₂ p.2 * p.2 + f₃ p.2 := (rfl)

@[simp, grind =]
theorem stdNull2Gen_apply (f₁ f₂ f₃ : ℝ → ℝ) (x t : ℝ) :
    stdNull2Gen f₁ f₂ f₃ (x, t) = f₁ t * x ^ 2 + f₂ t * t + f₃ t := (rfl)

/-- Definitional unfolding of `stdNull2C`. -/
theorem stdNull2C_def (f₁ f₂ f₃ : ℝ → ℝ) (p : ℝ × ℝ) :
    stdNull2C f₁ f₂ f₃ p =
      (1 / 3) * deriv f₁ p.2 * p.1 ^ 2 + deriv f₂ p.2 * p.2 + f₂ p.2 + deriv f₃ p.2 := (rfl)

@[simp, grind =]
theorem stdNull2C_apply (f₁ f₂ f₃ : ℝ → ℝ) (x t : ℝ) :
    stdNull2C f₁ f₂ f₃ (x, t) =
      (1 / 3) * deriv f₁ t * x ^ 2 + deriv f₂ t * t + f₂ t + deriv f₃ t := (rfl)

/-- Definitional unfolding of `stdNull2Lagrangian`. -/
theorem stdNull2Lagrangian_def (f₁ f₂ f₃ f₄ : ℝ → ℝ) :
    stdNull2Lagrangian f₁ f₂ f₃ f₄ =
      genNullLagrangian (stdNull2Gen f₁ f₂ f₃) (stdNull2C f₁ f₂ f₃) f₄ := (rfl)

@[simp, grind =]
theorem stdNull2Lagrangian_apply (f₁ f₂ f₃ f₄ : ℝ → ℝ) (t x v : ℝ) :
    stdNull2Lagrangian f₁ f₂ f₃ f₄ (t, x, v) =
      (f₁ t * x ^ 2 + f₂ t * t + f₃ t) * v +
        ((1 / 3) * deriv f₁ t * x ^ 2 + deriv f₂ t * t + f₂ t + deriv f₃ t) * x + f₄ t := by
  rw [stdNull2Lagrangian_def, genNullLagrangian_apply, stdNull2Gen_apply, stdNull2C_apply]

/-- Vanishing of `eulerLagrangeOp` on `stdNull2Lagrangian f₁ f₂ f₃ f₄` along any differentiable
curve `q` at `t` where `f₁, f₂, f₃` are differentiable (with no assumptions on `f₄`). -/
theorem eulerLagrangeOp_stdNull2Lagrangian_eq_zero {f₁ f₂ f₃ : ℝ → ℝ} (f₄ : ℝ → ℝ)
    {q : ℝ → ℝ} {t : ℝ} (hf₁ : DifferentiableAt ℝ f₁ t) (hf₂ : DifferentiableAt ℝ f₂ t)
    (hf₃ : DifferentiableAt ℝ f₃ t) (hq : DifferentiableAt ℝ q t) :
    eulerLagrangeOp (stdNull2Lagrangian f₁ f₂ f₃ f₄) q t = 0 := by
  let B : ℝ × ℝ → ℝ := fun p ↦ f₁ p.2 * p.1 ^ 2 + f₂ p.2 * p.2 + f₃ p.2
  let Q : ℝ × ℝ → ℝ := fun p ↦
    ((1 / 3) * deriv f₁ p.2 * p.1 ^ 2 + deriv f₂ p.2 * p.2 + f₂ p.2 + deriv f₃ p.2) * p.1
  have h1 := hf₁.hasDerivAt.fun_mul (hq.hasDerivAt.fun_pow 2)
  have h2 := hf₂.hasDerivAt.fun_mul (hasDerivAt_id' t)
  have hB := (((hasDerivAt_pow 2 (q t)).const_mul (f₁ t)).add_const
    (f₂ t * t + f₃ t)).mul_const (deriv q t)
  have hQ := (((hasDerivAt_pow 3 (q t)).const_mul ((1 / 3) * deriv f₁ t)).fun_add
    ((hasDerivAt_id' (q t)).const_mul (deriv f₂ t * t + f₂ t + deriv f₃ t)))
  refine eulerLagrangeOp_affine_slice_eq_zero (stdNull2Lagrangian f₁ f₂ f₃ f₄) B Q f₄
    (fun s x v ↦ by simp only [stdNull2Lagrangian_apply]; dsimp [B, Q])
    ((h1.fun_add h2).fun_add hf₃.hasDerivAt)
    ((hB.fun_add hQ).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp [B, Q]; ring))
    (by norm_num; ring)

/-- On any time set `J` where `f₁, f₂, f₃` are differentiable, `stdNull2Lagrangian f₁ f₂ f₃ f₄`
is a null Lagrangian on `{z | z.1 ∈ J}`. -/
theorem isNullLagrangianOn_stdNull2Lagrangian {J : Set ℝ} {f₁ f₂ f₃ : ℝ → ℝ} (f₄ : ℝ → ℝ)
    (hf₁ : ∀ t ∈ J, DifferentiableAt ℝ f₁ t) (hf₂ : ∀ t ∈ J, DifferentiableAt ℝ f₂ t)
    (hf₃ : ∀ t ∈ J, DifferentiableAt ℝ f₃ t) :
    IsNullLagrangianOn (stdNull2Lagrangian f₁ f₂ f₃ f₄) {z | z.1 ∈ J} :=
  fun _ t hq hmem ↦ eulerLagrangeOp_stdNull2Lagrangian_eq_zero f₄ (hf₁ t hmem) (hf₂ t hmem)
    (hf₃ t hmem) (hq.differentiableAt two_ne_zero)

/-- Global nullity of `stdNull2Lagrangian f₁ f₂ f₃ f₄` for globally differentiable `f₁, f₂, f₃`
(and arbitrary `f₄`). -/
theorem isNullLagrangian_stdNull2Lagrangian {f₁ f₂ f₃ : ℝ → ℝ} (f₄ : ℝ → ℝ)
    (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂) (hf₃ : Differentiable ℝ f₃) :
    IsNullLagrangian (stdNull2Lagrangian f₁ f₂ f₃ f₄) := by
  simpa [isNullLagrangian_def] using
    isNullLagrangianOn_stdNull2Lagrangian (J := Set.univ) f₄ (fun t _ ↦ hf₁ t)
      (fun t _ ↦ hf₂ t) (fun t _ ↦ hf₃ t)

/-- Trigonometric-exponential generating function
`B (x, t) = f₁ t * sin x + f₂ t * exp x * t + f₃ t`. -/
noncomputable def stdNull3Gen (f₁ f₂ f₃ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  f₁ p.2 * Real.sin p.1 + f₂ p.2 * Real.exp p.1 * p.2 + f₃ p.2

/-- Compatible velocity-independent planar term for `stdNull3Gen`, smooth everywhere including
`x = 0`. -/
noncomputable def stdNull3Q (f₁ f₂ f₃ f₄ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -deriv f₁ p.2 * Real.cos p.1 + deriv f₂ p.2 * Real.exp p.1 * p.2 +
    f₂ p.2 * Real.exp p.1 + deriv f₃ p.2 * p.1 + f₄ p.2

/-- Reduced coefficient `C (x, t) = (stdNull3Q ... (x, t) - f₄ t) / x` representing
`stdNull3Lagrangian` in `genNullLagrangian` form away from `x = 0`. -/
noncomputable def stdNull3C (f₁ f₂ f₃ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  stdNull3Q f₁ f₂ f₃ (fun _ ↦ 0) p / p.1

/-- Third standard null Lagrangian `affineVelLagrangian (stdNull3Gen f₁ f₂ f₃)
(stdNull3Q f₁ f₂ f₃ f₄)`, smooth globally including at `x = 0`. -/
noncomputable def stdNull3Lagrangian (f₁ f₂ f₃ f₄ : ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  affineVelLagrangian (stdNull3Gen f₁ f₂ f₃) (stdNull3Q f₁ f₂ f₃ f₄)

/-- Definitional unfolding of `stdNull3Gen`. -/
theorem stdNull3Gen_def (f₁ f₂ f₃ : ℝ → ℝ) (p : ℝ × ℝ) :
    stdNull3Gen f₁ f₂ f₃ p = f₁ p.2 * Real.sin p.1 + f₂ p.2 * Real.exp p.1 * p.2 + f₃ p.2 := (rfl)

@[simp, grind =]
theorem stdNull3Gen_apply (f₁ f₂ f₃ : ℝ → ℝ) (x t : ℝ) :
    stdNull3Gen f₁ f₂ f₃ (x, t) = f₁ t * Real.sin x + f₂ t * Real.exp x * t + f₃ t := (rfl)

/-- Definitional unfolding of `stdNull3Q`. -/
theorem stdNull3Q_def (f₁ f₂ f₃ f₄ : ℝ → ℝ) (p : ℝ × ℝ) :
    stdNull3Q f₁ f₂ f₃ f₄ p = -deriv f₁ p.2 * Real.cos p.1 + deriv f₂ p.2 * Real.exp p.1 * p.2 +
      f₂ p.2 * Real.exp p.1 + deriv f₃ p.2 * p.1 + f₄ p.2 := (rfl)

@[simp, grind =]
theorem stdNull3Q_apply (f₁ f₂ f₃ f₄ : ℝ → ℝ) (x t : ℝ) :
    stdNull3Q f₁ f₂ f₃ f₄ (x, t) = -deriv f₁ t * Real.cos x + deriv f₂ t * Real.exp x * t +
      f₂ t * Real.exp x + deriv f₃ t * x + f₄ t := (rfl)

/-- Definitional unfolding of `stdNull3Lagrangian`. -/
theorem stdNull3Lagrangian_def (f₁ f₂ f₃ f₄ : ℝ → ℝ) :
    stdNull3Lagrangian f₁ f₂ f₃ f₄ =
      affineVelLagrangian (stdNull3Gen f₁ f₂ f₃) (stdNull3Q f₁ f₂ f₃ f₄) := (rfl)

@[simp, grind =]
theorem stdNull3Lagrangian_apply (f₁ f₂ f₃ f₄ : ℝ → ℝ) (t x v : ℝ) :
    stdNull3Lagrangian f₁ f₂ f₃ f₄ (t, x, v) =
      (f₁ t * Real.sin x + f₂ t * Real.exp x * t + f₃ t) * v +
        (-deriv f₁ t * Real.cos x + deriv f₂ t * Real.exp x * t +
          f₂ t * Real.exp x + deriv f₃ t * x + f₄ t) := by
  rw [stdNull3Lagrangian_def, affineVelLagrangian_apply, stdNull3Gen_apply, stdNull3Q_apply]

/-- Away from `x = 0`, `stdNull3Lagrangian f₁ f₂ f₃ f₄` coincides with `genNullLagrangian`
using `stdNull3C`. -/
theorem stdNull3Lagrangian_eq_genNullLagrangian (f₁ f₂ f₃ f₄ : ℝ → ℝ) {t x v : ℝ} (hx : x ≠ 0) :
    stdNull3Lagrangian f₁ f₂ f₃ f₄ (t, x, v) =
      genNullLagrangian (stdNull3Gen f₁ f₂ f₃) (stdNull3C f₁ f₂ f₃) f₄ (t, x, v) := by
  rw [stdNull3Lagrangian_apply, genNullLagrangian_apply, stdNull3Gen_apply, stdNull3C]
  simp only [stdNull3Q_apply, add_zero]
  have hdiv : (-deriv f₁ t * Real.cos x + deriv f₂ t * Real.exp x * t +
      f₂ t * Real.exp x + deriv f₃ t * x) / x * x =
      -deriv f₁ t * Real.cos x + deriv f₂ t * Real.exp x * t +
        f₂ t * Real.exp x + deriv f₃ t * x := by
    field_simp [hx]
  rw [hdiv]
  ring

/-- Vanishing of `eulerLagrangeOp` on `stdNull3Lagrangian f₁ f₂ f₃ f₄` along any differentiable
curve `q` at `t` where `f₁, f₂, f₃` are differentiable (including at `q t = 0`). -/
theorem eulerLagrangeOp_stdNull3Lagrangian_eq_zero {f₁ f₂ f₃ : ℝ → ℝ} (f₄ : ℝ → ℝ)
    {q : ℝ → ℝ} {t : ℝ} (hf₁ : DifferentiableAt ℝ f₁ t) (hf₂ : DifferentiableAt ℝ f₂ t)
    (hf₃ : DifferentiableAt ℝ f₃ t) (hq : DifferentiableAt ℝ q t) :
    eulerLagrangeOp (stdNull3Lagrangian f₁ f₂ f₃ f₄) q t = 0 :=
  eulerLagrangeOp_trigExpGen_eq_zero (stdNull3Lagrangian f₁ f₂ f₃ f₄) f₁ f₂ f₃ f₄ 1 0 1 0
    hf₁ hf₂ hf₃ hq fun s x v ↦ by simp only [stdNull3Lagrangian_apply]; ring

/-- On any time set `J` where `f₁, f₂, f₃` are differentiable, `stdNull3Lagrangian f₁ f₂ f₃ f₄`
is a null Lagrangian on `{z | z.1 ∈ J}`. -/
theorem isNullLagrangianOn_stdNull3Lagrangian {J : Set ℝ} {f₁ f₂ f₃ : ℝ → ℝ} (f₄ : ℝ → ℝ)
    (hf₁ : ∀ t ∈ J, DifferentiableAt ℝ f₁ t) (hf₂ : ∀ t ∈ J, DifferentiableAt ℝ f₂ t)
    (hf₃ : ∀ t ∈ J, DifferentiableAt ℝ f₃ t) :
    IsNullLagrangianOn (stdNull3Lagrangian f₁ f₂ f₃ f₄) {z | z.1 ∈ J} :=
  fun _ t hq hmem ↦ eulerLagrangeOp_stdNull3Lagrangian_eq_zero f₄ (hf₁ t hmem) (hf₂ t hmem)
    (hf₃ t hmem) (hq.differentiableAt two_ne_zero)

/-- Global nullity of `stdNull3Lagrangian f₁ f₂ f₃ f₄` for globally differentiable `f₁, f₂, f₃`
(and arbitrary `f₄`). -/
theorem isNullLagrangian_stdNull3Lagrangian {f₁ f₂ f₃ : ℝ → ℝ} (f₄ : ℝ → ℝ)
    (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂) (hf₃ : Differentiable ℝ f₃) :
    IsNullLagrangian (stdNull3Lagrangian f₁ f₂ f₃ f₄) := by
  simpa [isNullLagrangian_def] using
    isNullLagrangianOn_stdNull3Lagrangian (J := Set.univ) f₄ (fun t _ ↦ hf₁ t)
      (fun t _ ↦ hf₂ t) (fun t _ ↦ hf₃ t)

end StandardExamples

/-! ### 3. Higher Harmonics and Proposition 2 -/

section HigherHarmonics

/-- `i`-th iterated partial derivative of a planar function `F : ℝ × ℝ → ℝ` with respect to its
first coordinate `x`. -/
noncomputable def iteratedPartialFst (i : ℕ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  iteratedDeriv i (fun x ↦ F (x, p.2)) p.1

/-- Definitional unfolding of `iteratedPartialFst`. -/
theorem iteratedPartialFst_def (i : ℕ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    iteratedPartialFst i F p = iteratedDeriv i (fun x ↦ F (x, p.2)) p.1 := (rfl)

@[simp, grind =]
theorem iteratedPartialFst_zero (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    iteratedPartialFst 0 F p = F p := by
  simp [iteratedPartialFst_def]

@[simp]
theorem iteratedPartialFst_one (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    iteratedPartialFst 1 F p = partialFst F p := by
  simp [iteratedPartialFst_def, partialFst_def]

/-- Inductive step `iteratedPartialFst (i + 1) F = partialFst (iteratedPartialFst i F)`. -/
theorem iteratedPartialFst_succ (i : ℕ) (F : ℝ × ℝ → ℝ) :
    iteratedPartialFst (i + 1) F = partialFst (iteratedPartialFst i F) := by
  ext ⟨x, t⟩
  simp only [iteratedPartialFst_def, iteratedDeriv_succ, partialFst_def]

/-- Pointwise evaluation of `iteratedPartialFst_succ`. -/
theorem iteratedPartialFst_succ_apply (i : ℕ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    iteratedPartialFst (i + 1) F p = partialFst (iteratedPartialFst i F) p := by
  rw [iteratedPartialFst_succ]

/-- Commuted step `iteratedPartialFst (i + 1) F = iteratedPartialFst i (partialFst F)`. -/
theorem iteratedPartialFst_succ' (i : ℕ) (F : ℝ × ℝ → ℝ) :
    iteratedPartialFst (i + 1) F = iteratedPartialFst i (partialFst F) := by
  ext ⟨x, t⟩
  simp only [iteratedPartialFst_def, iteratedDeriv_succ', partialFst_def]

/-- Congruence of `iteratedPartialFst i F` on an open planar set `U`. -/
theorem iteratedPartialFst_congrOn {U : Set (ℝ × ℝ)} (hU : IsOpen U) {F G : ℝ × ℝ → ℝ}
    (h : EqOn F G U) (i : ℕ) {p : ℝ × ℝ} (hp : p ∈ U) :
    iteratedPartialFst i F p = iteratedPartialFst i G p := by
  induction i generalizing p with
  | zero => simpa using h hp
  | succ i ih =>
    rw [iteratedPartialFst_succ_apply, iteratedPartialFst_succ_apply]
    exact partialFst_congrOn hU hp fun q hq ↦ ih hq

/-- Regularity of `iteratedPartialFst i F`: if `F` is `C^(m + i)` on an open set `U`, then
`iteratedPartialFst i F` is `C^m` on `U`. -/
theorem contDiffOn_iteratedPartialFst {m : WithTop ℕ∞} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {F : ℝ × ℝ → ℝ} (i : ℕ) (hF : ContDiffOn ℝ (m + i) F U) :
    ContDiffOn ℝ m (iteratedPartialFst i F) U := by
  induction i generalizing m with
  | zero =>
    have heq : iteratedPartialFst 0 F = F := funext (iteratedPartialFst_zero F)
    rw [heq]
    simpa using hF
  | succ i ih =>
    have hcast : m + ((i + 1 : ℕ) : WithTop ℕ∞) = (m + 1) + (i : ℕ) := by
      rw [Nat.cast_add, Nat.cast_one, add_comm (i : WithTop ℕ∞) 1, ← add_assoc]
    rw [hcast] at hF
    have hGi : ContDiffOn ℝ (m + 1) (iteratedPartialFst i F) U := ih hF
    rw [iteratedPartialFst_succ]
    exact hGi.partialFst hU

/-- Mixed-partial commutation `∂_t ∂_x^i F = ∂_x^i ∂_t F` on an open set `U` for `C^(i + 1)`
planar functions `F`. -/
theorem partialSnd_iteratedPartialFst {i : ℕ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ (i + 1 : ℕ) F U) {p : ℝ × ℝ} (hp : p ∈ U) :
    partialSnd (iteratedPartialFst i F) p = iteratedPartialFst i (partialSnd F) p := by
  induction i generalizing p with
  | zero => simp [partialSnd_def]
  | succ i ih =>
    have hle : ((i + 1 : ℕ) : WithTop ℕ∞) ≤ ((i + 1 + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.le_succ (i + 1)
    have hGi : ContDiffOn ℝ 2 (iteratedPartialFst i F) U := by
      have hcast : (2 : WithTop ℕ∞) + (i : ℕ) = ((i + 1 + 1 : ℕ) : WithTop ℕ∞) := by
        norm_cast; ring
      exact contDiffOn_iteratedPartialFst hU i (hcast ▸ hF)
    conv_lhs => rw [iteratedPartialFst_succ]
    conv_rhs => rw [iteratedPartialFst_succ_apply]
    rw [← partialFst_partialSnd_eq_partialSnd_partialFst hU hGi hp]
    exact partialFst_congrOn hU hp fun q hq ↦ ih (hF.of_le hle) hq

/-- Binomial harmonic operator `F ↦ ∑ i ∈ Finset.range (n + 1), C(n, n - i) * ∂_x^i F`. -/
noncomputable def harmonicOp (n : ℕ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (Nat.choose n (n - i) : ℝ) * iteratedPartialFst i F p

/-- Definitional unfolding of `harmonicOp`. -/
theorem harmonicOp_def (n : ℕ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    harmonicOp n F p =
      ∑ i ∈ Finset.range (n + 1), (Nat.choose n (n - i) : ℝ) * iteratedPartialFst i F p := (rfl)

@[simp, grind =]
theorem harmonicOp_apply (n : ℕ) (F : ℝ × ℝ → ℝ) (x t : ℝ) :
    harmonicOp n F (x, t) =
      ∑ i ∈ Finset.range (n + 1),
        (Nat.choose n (n - i) : ℝ) * iteratedPartialFst i F (x, t) := (rfl)

/-- Zero-th harmonic operator equals the identity. -/
theorem harmonicOp_zero (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : harmonicOp 0 F p = F p := by
  simp [harmonicOp_def]

/-- First harmonic operator equals `F + ∂_x F`. -/
theorem harmonicOp_one (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    harmonicOp 1 F p = F p + partialFst F p := by
  simp [harmonicOp_def, Finset.sum_range_succ]

/-- Second harmonic operator equals `F + 2 * ∂_x F + ∂_x^2 F`. -/
theorem harmonicOp_two (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    harmonicOp 2 F p = F p + 2 * partialFst F p + iteratedPartialFst 2 F p := by
  rw [harmonicOp_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty]
  norm_num [iteratedPartialFst_zero, iteratedPartialFst_one]

/-- Symmetric-binomial index form of `harmonicOp`. -/
theorem harmonicOp_eq_choose_symm (n : ℕ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    harmonicOp n F p =
      ∑ i ∈ Finset.range (n + 1), (Nat.choose n i : ℝ) * iteratedPartialFst i F p := by
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

/-- Congruence of `harmonicOp n F` on an open planar set `U`. -/
theorem harmonicOp_congrOn {U : Set (ℝ × ℝ)} (hU : IsOpen U) {F G : ℝ × ℝ → ℝ}
    (h : EqOn F G U) (n : ℕ) {p : ℝ × ℝ} (hp : p ∈ U) :
    harmonicOp n F p = harmonicOp n G p :=
  Finset.sum_congr rfl fun i _ ↦ by rw [iteratedPartialFst_congrOn hU h i hp]

/-- Regularity of `harmonicOp n F`: if `F` is `C^(m + n)` on an open set `U`, then
`harmonicOp n F` is `C^m` on `U`. -/
theorem contDiffOn_harmonicOp {m : WithTop ℕ∞} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {F : ℝ × ℝ → ℝ} (n : ℕ) (hF : ContDiffOn ℝ (m + n) F U) :
    ContDiffOn ℝ m (harmonicOp n F) U := by
  have heq : harmonicOp n F = fun p ↦
      ∑ i ∈ Finset.range (n + 1),
        (Nat.choose n (n - i) : ℝ) * iteratedPartialFst i F p := (rfl)
  rw [heq]
  refine ContDiffOn.sum fun i hi ↦ ?_
  have hin : (i : WithTop ℕ∞) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hle : m + i ≤ m + n := add_le_add_right hin m
  exact contDiffOn_const.mul (contDiffOn_iteratedPartialFst hU i (hF.of_le hle))

/-- Spatial partial derivative commutes with `harmonicOp` on an open set `U` for `C^(n + 1)`
planar functions `F`. -/
theorem partialFst_harmonicOp {n : ℕ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ (n + 1 : ℕ) F U) {p : ℝ × ℝ} (hp : p ∈ U) :
    partialFst (harmonicOp n F) p = harmonicOp n (partialFst F) p := by
  have heq : harmonicOp n F = fun q ↦
      ∑ i ∈ Finset.range (n + 1), (Nat.choose n (n - i) : ℝ) * iteratedPartialFst i F q := (rfl)
  have hd : HasDerivAt (fun x ↦ harmonicOp n F (x, p.2))
      (∑ i ∈ Finset.range (n + 1),
        (Nat.choose n (n - i) : ℝ) * iteratedPartialFst i (partialFst F) p) p.1 := by
    rw [heq]
    refine HasDerivAt.fun_sum fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcast : (1 : WithTop ℕ∞) + (i : ℕ) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by
      norm_cast; lia
    have hGi : ContDiffOn ℝ 1 (iteratedPartialFst i F) U :=
      contDiffOn_iteratedPartialFst hU i (hF.of_le hcast)
    have hdiff := (hGi.differentiableAt_fst hU le_rfl hp).hasDerivAt.const_mul
      (Nat.choose n (n - i) : ℝ)
    convert hdiff using 1
    rw [← partialFst_def, ← iteratedPartialFst_succ_apply, iteratedPartialFst_succ']
  rw [partialFst_def, hd.deriv, harmonicOp_def]

/-- Time partial derivative commutes with `harmonicOp` on an open set `U` for `C^(n + 1)`
planar functions `F`. -/
theorem partialSnd_harmonicOp {n : ℕ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ (n + 1 : ℕ) F U) {p : ℝ × ℝ} (hp : p ∈ U) :
    partialSnd (harmonicOp n F) p = harmonicOp n (partialSnd F) p := by
  have heq : harmonicOp n F = fun q ↦
      ∑ i ∈ Finset.range (n + 1), (Nat.choose n (n - i) : ℝ) * iteratedPartialFst i F q := (rfl)
  have hd : HasDerivAt (fun y ↦ harmonicOp n F (p.1, y))
      (∑ i ∈ Finset.range (n + 1),
        (Nat.choose n (n - i) : ℝ) * iteratedPartialFst i (partialSnd F) p) p.2 := by
    rw [heq]
    refine HasDerivAt.fun_sum fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcast : (1 : WithTop ℕ∞) + (i : ℕ) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by
      norm_cast; lia
    have hGi : ContDiffOn ℝ 1 (iteratedPartialFst i F) U :=
      contDiffOn_iteratedPartialFst hU i (hF.of_le hcast)
    have hle : ((i + 1 : ℕ) : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.add_le_add_right hin 1
    have hdiff := (hGi.differentiableAt_snd hU le_rfl hp).hasDerivAt.const_mul
      (Nat.choose n (n - i) : ℝ)
    convert hdiff using 1
    rw [← partialSnd_def, partialSnd_iteratedPartialFst hU (hF.of_le hle) hp]
  rw [partialSnd_def, hd.deriv, harmonicOp_def]

/-- **Pascal recurrence for `harmonicOp`**: on an open set `U` where `F` is `C^(n + 1)`,
`harmonicOp (n + 1) F p = harmonicOp n F p + partialFst (harmonicOp n F) p`. -/
theorem harmonicOp_succ {n : ℕ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ (n + 1 : ℕ) F U) {p : ℝ × ℝ} (hp : p ∈ U) :
    harmonicOp (n + 1) F p = harmonicOp n F p + partialFst (harmonicOp n F) p := by
  rw [partialFst_harmonicOp hU hF hp, harmonicOp_eq_choose_symm n F p,
    harmonicOp_eq_choose_symm n (partialFst F) p, harmonicOp_eq_choose_symm (n + 1) F p]
  simp_rw [← iteratedPartialFst_succ']
  rw [Finset.sum_range_succ' (fun i ↦ (Nat.choose n i : ℝ) * iteratedPartialFst i F p) n,
    Finset.sum_range_succ (fun i ↦ (Nat.choose n i : ℝ) * iteratedPartialFst (i + 1) F p) n,
    Finset.sum_range_succ' (fun i ↦ (Nat.choose (n + 1) i : ℝ) * iteratedPartialFst i F p) (n + 1),
    Finset.sum_range_succ (fun i ↦ (Nat.choose (n + 1) (i + 1) : ℝ) *
      iteratedPartialFst (i + 1) F p) n]
  have hmid : ∑ i ∈ Finset.range n,
      (Nat.choose (n + 1) (i + 1) : ℝ) * iteratedPartialFst (i + 1) F p =
      (∑ i ∈ Finset.range n, (Nat.choose n (i + 1) : ℝ) * iteratedPartialFst (i + 1) F p) +
        ∑ i ∈ Finset.range n, (Nat.choose n i : ℝ) * iteratedPartialFst (i + 1) F p := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.choose_succ_succ n i, Nat.cast_add]
    ring
  rw [hmid]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]
  ring

/-- Propagation of generating compatibility to higher harmonics: if `B, Q` are `C^(n + 1)` on an
open set `U` and satisfy `partialSnd B = partialFst Q` on `U`, then
`partialSnd (harmonicOp n B) = partialFst (harmonicOp n Q)` on `U`. -/
theorem partialSnd_harmonicOp_eq_partialFst_harmonicOp {n : ℕ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {B Q : ℝ × ℝ → ℝ} (hB : ContDiffOn ℝ (n + 1 : ℕ) B U)
    (hQ : ContDiffOn ℝ (n + 1 : ℕ) Q U)
    (hbc : ∀ p ∈ U, partialSnd B p = partialFst Q p) {p : ℝ × ℝ} (hp : p ∈ U) :
    partialSnd (harmonicOp n B) p = partialFst (harmonicOp n Q) p := by
  rw [partialSnd_harmonicOp hU hB hp, partialFst_harmonicOp hU hQ hp]
  exact harmonicOp_congrOn hU hbc n hp

/-- Higher-harmonic velocity-affine Lagrangian
`(t, x, v) ↦ harmonicOp n B (x, t) * v + harmonicOp n Q (x, t) + f t`. -/
noncomputable def harmonicAffineLagrangian (n : ℕ) (B Q : ℝ × ℝ → ℝ) (f : ℝ → ℝ) :
    ℝ × ℝ × ℝ → ℝ :=
  affineVelLagrangian (harmonicOp n B) (fun p ↦ harmonicOp n Q p + f p.2)

/-- `n`-th harmonic of the generalized null Lagrangian `(B, C, f)`:
`(t, x, v) ↦ harmonicOp n B (x, t) * v + harmonicOp n (fun p ↦ p.1 * C p) (x, t) + f t`. -/
noncomputable def harmonicNullLagrangian (n : ℕ) (B C : ℝ × ℝ → ℝ) (f : ℝ → ℝ) :
    ℝ × ℝ × ℝ → ℝ :=
  harmonicAffineLagrangian n B (fun p ↦ p.1 * C p) f

/-- Definitional unfolding of `harmonicAffineLagrangian`. -/
theorem harmonicAffineLagrangian_def (n : ℕ) (B Q : ℝ × ℝ → ℝ) (f : ℝ → ℝ) :
    harmonicAffineLagrangian n B Q f =
      affineVelLagrangian (harmonicOp n B) (fun p ↦ harmonicOp n Q p + f p.2) := (rfl)

@[simp, grind =]
theorem harmonicAffineLagrangian_apply (n : ℕ) (B Q : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (t x v : ℝ) :
    harmonicAffineLagrangian n B Q f (t, x, v) =
      harmonicOp n B (x, t) * v + harmonicOp n Q (x, t) + f t := by
  rw [harmonicAffineLagrangian_def, affineVelLagrangian_apply]
  ring

/-- Definitional unfolding of `harmonicNullLagrangian`. -/
theorem harmonicNullLagrangian_def (n : ℕ) (B C : ℝ × ℝ → ℝ) (f : ℝ → ℝ) :
    harmonicNullLagrangian n B C f = harmonicAffineLagrangian n B (fun p ↦ p.1 * C p) f := (rfl)

@[simp, grind =]
theorem harmonicNullLagrangian_apply (n : ℕ) (B C : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (t x v : ℝ) :
    harmonicNullLagrangian n B C f (t, x, v) =
      harmonicOp n B (x, t) * v + harmonicOp n (fun p ↦ p.1 * C p) (x, t) + f t := by
  rw [harmonicNullLagrangian_def, harmonicAffineLagrangian_apply]

/-- Zero-th harmonic `harmonicNullLagrangian 0 B C f` equals `genNullLagrangian B C f`. -/
theorem harmonicNullLagrangian_zero (B C : ℝ × ℝ → ℝ) (f : ℝ → ℝ) :
    harmonicNullLagrangian 0 B C f = genNullLagrangian B C f := by
  ext ⟨t, x, v⟩
  rw [harmonicNullLagrangian_apply, genNullLagrangian_apply, harmonicOp_zero, harmonicOp_zero]
  ring

/-- Inductive total-time-derivative step for `harmonicAffineLagrangian`: when `B, Q` are `C^(n + 1)`
on open `U` and satisfy `partialSnd (harmonicOp n B) = partialFst (harmonicOp n Q)` at `(q t, t)`,
evaluating `harmonicAffineLagrangian (n + 1)` along `(t, q t, deriv q t)` adds
`deriv (fun s ↦ harmonicOp n B (q s, s)) t`. -/
theorem harmonicAffineLagrangian_succ {n : ℕ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {B Q : ℝ × ℝ → ℝ} (f : ℝ → ℝ) (hB : ContDiffOn ℝ (n + 1 : ℕ) B U)
    (hQ : ContDiffOn ℝ (n + 1 : ℕ) Q U) {q : ℝ → ℝ} {t : ℝ}
    (hbc : partialSnd (harmonicOp n B) (q t, t) = partialFst (harmonicOp n Q) (q t, t))
    (hq : DifferentiableAt ℝ q t) (hmem : (q t, t) ∈ U) :
    harmonicAffineLagrangian (n + 1) B Q f (t, q t, deriv q t) =
      harmonicAffineLagrangian n B Q f (t, q t, deriv q t) +
        deriv (fun s ↦ harmonicOp n B (q s, s)) t := by
  have hBn : ContDiffOn ℝ 1 (harmonicOp n B) U := by
    have hcast : (1 : WithTop ℕ∞) + (n : ℕ) = ((n + 1 : ℕ) : WithTop ℕ∞) := by
      norm_cast; ring
    exact contDiffOn_harmonicOp hU n (hcast ▸ hB)
  have hcurve := (hasDerivAt_along_curve_gen hU hBn hq hmem).deriv
  rw [harmonicAffineLagrangian_apply, harmonicAffineLagrangian_apply,
    harmonicOp_succ hU hB hmem, harmonicOp_succ hU hQ hmem, hcurve, hbc]
  ring

/-- Inductive total-time-derivative step for `harmonicNullLagrangian`: when `B, C` are `C^(n + 1)`
on open `U` and satisfy `partialSnd B = partialFst (fun p ↦ p.1 * C p)` on `U`,
`harmonicNullLagrangian (n + 1)` along `(t, q t, deriv q t)` equals `harmonicNullLagrangian n`
plus `d/dt (harmonicOp n B (q t, t))`. -/
theorem harmonicNullLagrangian_succ {n : ℕ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {B C : ℝ × ℝ → ℝ} (f : ℝ → ℝ) (hB : ContDiffOn ℝ (n + 1 : ℕ) B U)
    (hC : ContDiffOn ℝ (n + 1 : ℕ) C U)
    (hbc : ∀ p ∈ U, partialSnd B p = partialFst (fun r ↦ r.1 * C r) p)
    {q : ℝ → ℝ} {t : ℝ} (hq : DifferentiableAt ℝ q t) (hmem : (q t, t) ∈ U) :
    harmonicNullLagrangian (n + 1) B C f (t, q t, deriv q t) =
      harmonicNullLagrangian n B C f (t, q t, deriv q t) +
        deriv (fun s ↦ harmonicOp n B (q s, s)) t := by
  have hQ : ContDiffOn ℝ (n + 1 : ℕ) (fun r : ℝ × ℝ ↦ r.1 * C r) U :=
    contDiffOn_fst.mul hC
  exact harmonicAffineLagrangian_succ hU f hB hQ
    (partialSnd_harmonicOp_eq_partialFst_harmonicOp hU hB hQ hbc hmem) hq hmem

/-- Euler–Lagrange operator on `harmonicAffineLagrangian n B Q f`: for `C^(n + 1)` planar
functions `B, Q` on an open set `U`, `f` drops out identically without any regularity assumption on
`f`. -/
theorem eulerLagrangeOp_harmonicAffineLagrangian {n : ℕ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {B Q : ℝ × ℝ → ℝ} (f : ℝ → ℝ) (hB : ContDiffOn ℝ (n + 1 : ℕ) B U)
    (hQ : ContDiffOn ℝ (n + 1 : ℕ) Q U) {q : ℝ → ℝ} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) (hmem : (q t, t) ∈ U) :
    eulerLagrangeOp (harmonicAffineLagrangian n B Q f) q t =
      partialSnd (harmonicOp n B) (q t, t) - partialFst (harmonicOp n Q) (q t, t) := by
  have hcast : (1 : WithTop ℕ∞) + (n : ℕ) = ((n + 1 : ℕ) : WithTop ℕ∞) := by
    norm_cast; ring
  have hBn : ContDiffOn ℝ 1 (harmonicOp n B) U := contDiffOn_harmonicOp hU n (hcast ▸ hB)
  have hQn : ContDiffOn ℝ 1 (harmonicOp n Q) U := contDiffOn_harmonicOp hU n (hcast ▸ hQ)
  have hm : HasDerivAt (fun s ↦ lagMom (harmonicAffineLagrangian n B Q f) s (q s) (deriv q s))
      (partialFst (harmonicOp n B) (q t, t) * deriv q t +
        partialSnd (harmonicOp n B) (q t, t)) t := by
    simp only [harmonicAffineLagrangian_def, lagMom_affineVelLagrangian]
    exact hasDerivAt_along_curve_gen hU hBn hq hmem
  have hQ_fst : DifferentiableAt ℝ (fun y ↦ harmonicOp n Q (y, t) + f t) (q t) :=
    (hQn.differentiableAt_fst hU le_rfl hmem).add_const (f t)
  have hQ_deriv : partialFst (fun p ↦ harmonicOp n Q p + f p.2) (q t, t) =
      partialFst (harmonicOp n Q) (q t, t) := by
    rw [partialFst_add (F := harmonicOp n Q) (G := fun p ↦ f p.2)
      (hQn.differentiableAt_fst hU le_rfl hmem) (differentiableAt_const (f t)),
      partialFst_comp_snd, add_zero]
  rw [eulerLagrangeOp_eq_of_hasDerivAt hm, harmonicAffineLagrangian_def,
    lagPosDeriv_affineVelLagrangian (hBn.differentiableAt_fst hU le_rfl hmem) hQ_fst, hQ_deriv]
  ring

/-- Euler–Lagrange operator on `harmonicNullLagrangian n B C f` for `C^(n + 1)` functions `B, C` on
open `U` (without regularity assumptions on `f`). -/
theorem eulerLagrangeOp_harmonicNullLagrangian {n : ℕ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {B C : ℝ × ℝ → ℝ} (f : ℝ → ℝ) (hB : ContDiffOn ℝ (n + 1 : ℕ) B U)
    (hC : ContDiffOn ℝ (n + 1 : ℕ) C U) {q : ℝ → ℝ} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) (hmem : (q t, t) ∈ U) :
    eulerLagrangeOp (harmonicNullLagrangian n B C f) q t =
      partialSnd (harmonicOp n B) (q t, t) -
        partialFst (harmonicOp n (fun p ↦ p.1 * C p)) (q t, t) :=
  eulerLagrangeOp_harmonicAffineLagrangian hU f hB (contDiffOn_fst.mul hC) hq hmem

/-- Characterization of `harmonicAffineLagrangian n B Q f` as a null Lagrangian on
`{z | (z.2.1, z.1) ∈ U}` when `B, Q` are `C^(n + 1)` on open `U`. -/
theorem isNullLagrangianOn_harmonicAffineLagrangian_iff {n : ℕ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {B Q : ℝ × ℝ → ℝ} (f : ℝ → ℝ)
    (hB : ContDiffOn ℝ (n + 1 : ℕ) B U) (hQ : ContDiffOn ℝ (n + 1 : ℕ) Q U) :
    IsNullLagrangianOn (harmonicAffineLagrangian n B Q f) {z | (z.2.1, z.1) ∈ U} ↔
      ∀ p ∈ U, partialSnd (harmonicOp n B) p = partialFst (harmonicOp n Q) p := by
  constructor
  · intro hnull ⟨x, t⟩ hp
    have hel := hnull (fun _ ↦ x) t contDiffAt_const (by simpa using hp)
    rw [eulerLagrangeOp_harmonicAffineLagrangian hU f hB hQ (differentiableAt_const x) hp] at hel
    exact sub_eq_zero.mp hel
  · intro hclosed q t hq hmem
    rw [eulerLagrangeOp_harmonicAffineLagrangian hU f hB hQ (hq.differentiableAt two_ne_zero) hmem,
      hclosed _ hmem, sub_self]

/-- Characterization of `harmonicNullLagrangian n B C f` as a null Lagrangian on
`{z | (z.2.1, z.1) ∈ U}` via the harmonic compatibility equation. -/
theorem isNullLagrangianOn_harmonicNullLagrangian_bc_iff {n : ℕ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {B C : ℝ × ℝ → ℝ} (f : ℝ → ℝ)
    (hB : ContDiffOn ℝ (n + 1 : ℕ) B U) (hC : ContDiffOn ℝ (n + 1 : ℕ) C U) :
    IsNullLagrangianOn (harmonicNullLagrangian n B C f) {z | (z.2.1, z.1) ∈ U} ↔
      ∀ p ∈ U, partialSnd (harmonicOp n B) p =
        partialFst (harmonicOp n (fun r ↦ r.1 * C r)) p :=
  isNullLagrangianOn_harmonicAffineLagrangian_iff hU f hB (contDiffOn_fst.mul hC)

/-- Higher-harmonic velocity-affine Lagrangians generated from a compatible `C^(n + 1)` pair
`B, Q` on an open set `U` are null on `{z | (z.2.1, z.1) ∈ U}` for every `n : ℕ`. -/
theorem isNullLagrangianOn_harmonicAffineLagrangian {n : ℕ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {B Q : ℝ × ℝ → ℝ} (f : ℝ → ℝ) (hB : ContDiffOn ℝ (n + 1 : ℕ) B U)
    (hQ : ContDiffOn ℝ (n + 1 : ℕ) Q U) (hbc : ∀ p ∈ U, partialSnd B p = partialFst Q p) :
    IsNullLagrangianOn (harmonicAffineLagrangian n B Q f) {z | (z.2.1, z.1) ∈ U} :=
  (isNullLagrangianOn_harmonicAffineLagrangian_iff hU f hB hQ).mpr fun _ hp ↦
    partialSnd_harmonicOp_eq_partialFst_harmonicOp hU hB hQ hbc hp

/-- Any `n`-th harmonic `harmonicNullLagrangian n B C f` of a compatible `C^(n + 1)` generating pair
`(B, C)` on open `U` is a null Lagrangian on `{z | (z.2.1, z.1) ∈ U}` (for arbitrary `f`). -/
theorem isNullLagrangianOn_harmonicNullLagrangian {n : ℕ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {B C : ℝ × ℝ → ℝ} (f : ℝ → ℝ) (hB : ContDiffOn ℝ (n + 1 : ℕ) B U)
    (hC : ContDiffOn ℝ (n + 1 : ℕ) C U)
    (hbc : ∀ p ∈ U, partialSnd B p = partialFst (fun r ↦ r.1 * C r) p) :
    IsNullLagrangianOn (harmonicNullLagrangian n B C f) {z | (z.2.1, z.1) ∈ U} :=
  isNullLagrangianOn_harmonicAffineLagrangian hU f hB (contDiffOn_fst.mul hC) hbc

/-- Smooth (`C^∞`) specialization of `isNullLagrangianOn_harmonicNullLagrangian` for all `n : ℕ`. -/
theorem isNullLagrangianOn_harmonicNullLagrangian_of_smooth (n : ℕ) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {B C : ℝ × ℝ → ℝ} (f : ℝ → ℝ) (hB : ContDiffOn ℝ ⊤ B U)
    (hC : ContDiffOn ℝ ⊤ C U)
    (hbc : ∀ p ∈ U, partialSnd B p = partialFst (fun r ↦ r.1 * C r) p) :
    IsNullLagrangianOn (harmonicNullLagrangian n B C f) {z | (z.2.1, z.1) ∈ U} :=
  isNullLagrangianOn_harmonicNullLagrangian hU f (hB.of_le le_top) (hC.of_le le_top) hbc

end HigherHarmonics

/-! ### 4. Harmonic Examples and Non-Vacuity Witnesses -/

section HarmonicExamplesAndWitnesses

/-- First harmonic of the linear standard null Lagrangian `stdNull1Lagrangian`. -/
noncomputable def stdNull1Harmonic1Lagrangian (f₁ f₂ f₃ f₄ : ℝ → ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  (f₁ z.1 * (z.2.1 + 1) + f₂ z.1 * z.1 + f₃ z.1) * z.2.2 +
    deriv f₁ z.1 * (z.2.1 / 2 + 1) * z.2.1 +
    (deriv f₂ z.1 * z.1 + f₂ z.1 + deriv f₃ z.1) * (z.2.1 + 1) + f₄ z.1

/-- Definitional unfolding of `stdNull1Harmonic1Lagrangian`. -/
theorem stdNull1Harmonic1Lagrangian_def (f₁ f₂ f₃ f₄ : ℝ → ℝ) (z : ℝ × ℝ × ℝ) :
    stdNull1Harmonic1Lagrangian f₁ f₂ f₃ f₄ z =
      (f₁ z.1 * (z.2.1 + 1) + f₂ z.1 * z.1 + f₃ z.1) * z.2.2 +
        deriv f₁ z.1 * (z.2.1 / 2 + 1) * z.2.1 +
        (deriv f₂ z.1 * z.1 + f₂ z.1 + deriv f₃ z.1) * (z.2.1 + 1) + f₄ z.1 := (rfl)

@[simp, grind =]
theorem stdNull1Harmonic1Lagrangian_apply (f₁ f₂ f₃ f₄ : ℝ → ℝ) (t x v : ℝ) :
    stdNull1Harmonic1Lagrangian f₁ f₂ f₃ f₄ (t, x, v) =
      (f₁ t * (x + 1) + f₂ t * t + f₃ t) * v +
        deriv f₁ t * (x / 2 + 1) * x +
        (deriv f₂ t * t + f₂ t + deriv f₃ t) * (x + 1) + f₄ t := (rfl)

/-- Second harmonic of the linear standard null Lagrangian `stdNull1Lagrangian`. -/
noncomputable def stdNull1Harmonic2Lagrangian (f₁ f₂ f₃ f₄ : ℝ → ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  (f₁ z.1 * (z.2.1 + 2) + f₂ z.1 * z.1 + f₃ z.1) * z.2.2 +
    deriv f₁ z.1 * (z.2.1 ^ 2 / 2 + 2 * z.2.1 + 1) +
    (deriv f₂ z.1 * z.1 + f₂ z.1 + deriv f₃ z.1) * (z.2.1 + 2) + f₄ z.1

/-- Definitional unfolding of `stdNull1Harmonic2Lagrangian`. -/
theorem stdNull1Harmonic2Lagrangian_def (f₁ f₂ f₃ f₄ : ℝ → ℝ) (z : ℝ × ℝ × ℝ) :
    stdNull1Harmonic2Lagrangian f₁ f₂ f₃ f₄ z =
      (f₁ z.1 * (z.2.1 + 2) + f₂ z.1 * z.1 + f₃ z.1) * z.2.2 +
        deriv f₁ z.1 * (z.2.1 ^ 2 / 2 + 2 * z.2.1 + 1) +
        (deriv f₂ z.1 * z.1 + f₂ z.1 + deriv f₃ z.1) * (z.2.1 + 2) + f₄ z.1 := (rfl)

@[simp, grind =]
theorem stdNull1Harmonic2Lagrangian_apply (f₁ f₂ f₃ f₄ : ℝ → ℝ) (t x v : ℝ) :
    stdNull1Harmonic2Lagrangian f₁ f₂ f₃ f₄ (t, x, v) =
      (f₁ t * (x + 2) + f₂ t * t + f₃ t) * v +
        deriv f₁ t * (x ^ 2 / 2 + 2 * x + 1) +
        (deriv f₂ t * t + f₂ t + deriv f₃ t) * (x + 2) + f₄ t := (rfl)

/-- First harmonic of the trigonometric-exponential standard null Lagrangian `stdNull3Lagrangian`.
-/
noncomputable def stdNull3Harmonic1Lagrangian (f₁ f₂ f₃ f₄ : ℝ → ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  (f₁ z.1 * (Real.sin z.2.1 + Real.cos z.2.1) + 2 * f₂ z.1 * Real.exp z.2.1 * z.1 + f₃ z.1) *
      z.2.2 +
    deriv f₁ z.1 * (Real.sin z.2.1 - Real.cos z.2.1) +
    2 * deriv f₂ z.1 * Real.exp z.2.1 * z.1 + 2 * f₂ z.1 * Real.exp z.2.1 +
    deriv f₃ z.1 * (z.2.1 + 1) + f₄ z.1

/-- Definitional unfolding of `stdNull3Harmonic1Lagrangian`. -/
theorem stdNull3Harmonic1Lagrangian_def (f₁ f₂ f₃ f₄ : ℝ → ℝ) (z : ℝ × ℝ × ℝ) :
    stdNull3Harmonic1Lagrangian f₁ f₂ f₃ f₄ z =
      (f₁ z.1 * (Real.sin z.2.1 + Real.cos z.2.1) + 2 * f₂ z.1 * Real.exp z.2.1 * z.1 +
          f₃ z.1) * z.2.2 +
        deriv f₁ z.1 * (Real.sin z.2.1 - Real.cos z.2.1) +
        2 * deriv f₂ z.1 * Real.exp z.2.1 * z.1 + 2 * f₂ z.1 * Real.exp z.2.1 +
        deriv f₃ z.1 * (z.2.1 + 1) + f₄ z.1 := (rfl)

@[simp, grind =]
theorem stdNull3Harmonic1Lagrangian_apply (f₁ f₂ f₃ f₄ : ℝ → ℝ) (t x v : ℝ) :
    stdNull3Harmonic1Lagrangian f₁ f₂ f₃ f₄ (t, x, v) =
      (f₁ t * (Real.sin x + Real.cos x) + 2 * f₂ t * Real.exp x * t + f₃ t) * v +
        deriv f₁ t * (Real.sin x - Real.cos x) +
        2 * deriv f₂ t * Real.exp x * t + 2 * f₂ t * Real.exp x +
        deriv f₃ t * (x + 1) + f₄ t := (rfl)

private lemma partialFst_stdNull1Gen_eq (f₁ f₂ f₃ : ℝ → ℝ) :
    partialFst (stdNull1Gen f₁ f₂ f₃) = fun p ↦ f₁ p.2 := by
  ext ⟨x, t⟩
  rw [partialFst_def]
  exact (((hasDerivAt_id x).const_mul (f₁ t)).add_const (f₂ t * t) |>.add_const
    (f₃ t)).deriv.trans (by ring)

private lemma partialFst_mul_stdNull1C_eq (f₁ f₂ f₃ : ℝ → ℝ) :
    partialFst (fun p ↦ p.1 * stdNull1C f₁ f₂ f₃ p) =
      fun p ↦ deriv f₁ p.2 * p.1 + deriv f₂ p.2 * p.2 + f₂ p.2 + deriv f₃ p.2 := by
  ext ⟨x, t⟩
  rw [partialFst_def]
  have hlin : HasDerivAt
      (fun y ↦ (1 / 2) * deriv f₁ t * y + deriv f₂ t * t + f₂ t + deriv f₃ t)
      ((1 / 2) * deriv f₁ t) x := by
    simpa [mul_assoc] using ((((hasDerivAt_id x).const_mul ((1 / 2) * deriv f₁ t)).add_const
      (deriv f₂ t * t)).add_const (f₂ t)).add_const (deriv f₃ t)
  have hd : HasDerivAt
      (fun y ↦ y * ((1 / 2) * deriv f₁ t * y + deriv f₂ t * t + f₂ t + deriv f₃ t))
      (deriv f₁ t * x + deriv f₂ t * t + f₂ t + deriv f₃ t) x := by
    convert (hasDerivAt_id' x).fun_mul hlin using 1
    ring
  exact hd.deriv

/-- `stdNull1Harmonic1Lagrangian f₁ f₂ f₃ f₄` coincides unconditionally with
`harmonicNullLagrangian 1 (stdNull1Gen f₁ f₂ f₃) (stdNull1C f₁ f₂ f₃) f₄`. -/
theorem stdNull1Harmonic1Lagrangian_eq_harmonicNullLagrangian (f₁ f₂ f₃ f₄ : ℝ → ℝ) :
    stdNull1Harmonic1Lagrangian f₁ f₂ f₃ f₄ =
      harmonicNullLagrangian 1 (stdNull1Gen f₁ f₂ f₃) (stdNull1C f₁ f₂ f₃) f₄ := by
  ext ⟨t, x, v⟩
  rw [stdNull1Harmonic1Lagrangian_apply, harmonicNullLagrangian_apply, harmonicOp_one,
    harmonicOp_one, partialFst_stdNull1Gen_eq, partialFst_mul_stdNull1C_eq]
  simp only [stdNull1Gen_apply, stdNull1C_apply]
  ring

/-- `stdNull1Harmonic2Lagrangian f₁ f₂ f₃ f₄` coincides unconditionally with
`harmonicNullLagrangian 2 (stdNull1Gen f₁ f₂ f₃) (stdNull1C f₁ f₂ f₃) f₄`. -/
theorem stdNull1Harmonic2Lagrangian_eq_harmonicNullLagrangian (f₁ f₂ f₃ f₄ : ℝ → ℝ) :
    stdNull1Harmonic2Lagrangian f₁ f₂ f₃ f₄ =
      harmonicNullLagrangian 2 (stdNull1Gen f₁ f₂ f₃) (stdNull1C f₁ f₂ f₃) f₄ := by
  ext ⟨t, x, v⟩
  have hp2B : iteratedPartialFst 2 (stdNull1Gen f₁ f₂ f₃) (x, t) = 0 := by
    rw [iteratedPartialFst_succ', iteratedPartialFst_one, partialFst_stdNull1Gen_eq,
      partialFst_comp_snd]
  have hp2Q : iteratedPartialFst 2 (fun p ↦ p.1 * stdNull1C f₁ f₂ f₃ p) (x, t) =
      deriv f₁ t := by
    rw [iteratedPartialFst_succ', iteratedPartialFst_one, partialFst_mul_stdNull1C_eq,
      partialFst_def]
    exact ((((hasDerivAt_id x).const_mul (deriv f₁ t)).add_const (deriv f₂ t * t)).add_const
      (f₂ t) |>.add_const (deriv f₃ t)).deriv.trans (by ring)
  rw [stdNull1Harmonic2Lagrangian_apply, harmonicNullLagrangian_apply, harmonicOp_two,
    harmonicOp_two, partialFst_stdNull1Gen_eq, partialFst_mul_stdNull1C_eq, hp2B, hp2Q]
  simp only [stdNull1Gen_apply, stdNull1C_apply]
  ring

/-- `stdNull3Harmonic1Lagrangian f₁ f₂ f₃ f₄` coincides unconditionally with
`harmonicAffineLagrangian 1 (stdNull3Gen f₁ f₂ f₃) (stdNull3Q f₁ f₂ f₃ (fun _ ↦ 0)) f₄`. -/
theorem stdNull3Harmonic1Lagrangian_eq_harmonicAffineLagrangian (f₁ f₂ f₃ f₄ : ℝ → ℝ) :
    stdNull3Harmonic1Lagrangian f₁ f₂ f₃ f₄ =
      harmonicAffineLagrangian 1 (stdNull3Gen f₁ f₂ f₃) (stdNull3Q f₁ f₂ f₃ (fun _ ↦ 0)) f₄ := by
  ext ⟨t, x, v⟩
  have hpB : partialFst (stdNull3Gen f₁ f₂ f₃) (x, t) =
      f₁ t * Real.cos x + f₂ t * Real.exp x * t := by
    rw [partialFst_def]
    have h1 := (Real.hasDerivAt_sin x).const_mul (f₁ t)
    have h2 := ((Real.hasDerivAt_exp x).const_mul (f₂ t)).mul_const t
    simpa [stdNull3Gen_apply, mul_assoc] using ((h1.fun_add h2).add_const (f₃ t)).deriv
  have hpQ : partialFst (stdNull3Q f₁ f₂ f₃ (fun _ ↦ 0)) (x, t) =
      deriv f₁ t * Real.sin x + deriv f₂ t * Real.exp x * t +
        f₂ t * Real.exp x + deriv f₃ t := by
    rw [partialFst_def]
    have h1 := (Real.hasDerivAt_cos x).const_mul (-deriv f₁ t)
    have h2 := ((Real.hasDerivAt_exp x).const_mul (deriv f₂ t)).mul_const t
    have h3 := (Real.hasDerivAt_exp x).const_mul (f₂ t)
    have h4 := (hasDerivAt_id x).const_mul (deriv f₃ t)
    simpa [stdNull3Q_apply, mul_assoc] using
      ((((h1.fun_add h2).fun_add h3).fun_add h4).add_const (0 : ℝ)).deriv
  rw [stdNull3Harmonic1Lagrangian_apply, harmonicAffineLagrangian_apply, harmonicOp_one,
    harmonicOp_one, hpB, hpQ, stdNull3Gen_apply, stdNull3Q_apply]
  ring

/-- Vanishing of `eulerLagrangeOp` on `stdNull1Harmonic1Lagrangian f₁ f₂ f₃ f₄` along any
differentiable curve `q` at `t` where `f₁, f₂, f₃` are differentiable. -/
theorem eulerLagrangeOp_stdNull1Harmonic1Lagrangian_eq_zero {f₁ f₂ f₃ : ℝ → ℝ} (f₄ : ℝ → ℝ)
    {q : ℝ → ℝ} {t : ℝ} (hf₁ : DifferentiableAt ℝ f₁ t) (hf₂ : DifferentiableAt ℝ f₂ t)
    (hf₃ : DifferentiableAt ℝ f₃ t) (hq : DifferentiableAt ℝ q t) :
    eulerLagrangeOp (stdNull1Harmonic1Lagrangian f₁ f₂ f₃ f₄) q t = 0 :=
  eulerLagrangeOp_linearGen_eq_zero (stdNull1Harmonic1Lagrangian f₁ f₂ f₃ f₄) f₁ f₂ f₃ f₄ 1 0
    hf₁ hf₂ hf₃ hq fun s x v ↦ by simp only [stdNull1Harmonic1Lagrangian_apply]; ring

/-- Global nullity of `stdNull1Harmonic1Lagrangian f₁ f₂ f₃ f₄` for globally differentiable
`f₁, f₂, f₃` (and arbitrary `f₄`). -/
theorem isNullLagrangian_stdNull1Harmonic1Lagrangian {f₁ f₂ f₃ : ℝ → ℝ} (f₄ : ℝ → ℝ)
    (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂) (hf₃ : Differentiable ℝ f₃) :
    IsNullLagrangian (stdNull1Harmonic1Lagrangian f₁ f₂ f₃ f₄) :=
  fun _ t hq _ ↦ eulerLagrangeOp_stdNull1Harmonic1Lagrangian_eq_zero f₄ (hf₁ t) (hf₂ t) (hf₃ t)
    (hq.differentiableAt two_ne_zero)

/-- Vanishing of `eulerLagrangeOp` on `stdNull1Harmonic2Lagrangian f₁ f₂ f₃ f₄` along any
differentiable curve `q` at `t` where `f₁, f₂, f₃` are differentiable. -/
theorem eulerLagrangeOp_stdNull1Harmonic2Lagrangian_eq_zero {f₁ f₂ f₃ : ℝ → ℝ} (f₄ : ℝ → ℝ)
    {q : ℝ → ℝ} {t : ℝ} (hf₁ : DifferentiableAt ℝ f₁ t) (hf₂ : DifferentiableAt ℝ f₂ t)
    (hf₃ : DifferentiableAt ℝ f₃ t) (hq : DifferentiableAt ℝ q t) :
    eulerLagrangeOp (stdNull1Harmonic2Lagrangian f₁ f₂ f₃ f₄) q t = 0 :=
  eulerLagrangeOp_linearGen_eq_zero (stdNull1Harmonic2Lagrangian f₁ f₂ f₃ f₄) f₁ f₂ f₃ f₄ 2 1
    hf₁ hf₂ hf₃ hq fun s x v ↦ by simp only [stdNull1Harmonic2Lagrangian_apply]; ring

/-- Global nullity of `stdNull1Harmonic2Lagrangian f₁ f₂ f₃ f₄` for globally differentiable
`f₁, f₂, f₃` (and arbitrary `f₄`). -/
theorem isNullLagrangian_stdNull1Harmonic2Lagrangian {f₁ f₂ f₃ : ℝ → ℝ} (f₄ : ℝ → ℝ)
    (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂) (hf₃ : Differentiable ℝ f₃) :
    IsNullLagrangian (stdNull1Harmonic2Lagrangian f₁ f₂ f₃ f₄) :=
  fun _ t hq _ ↦ eulerLagrangeOp_stdNull1Harmonic2Lagrangian_eq_zero f₄ (hf₁ t) (hf₂ t) (hf₃ t)
    (hq.differentiableAt two_ne_zero)

/-- Vanishing of `eulerLagrangeOp` on `stdNull3Harmonic1Lagrangian f₁ f₂ f₃ f₄` along any
differentiable curve `q` at `t` where `f₁, f₂, f₃` are differentiable. -/
theorem eulerLagrangeOp_stdNull3Harmonic1Lagrangian_eq_zero {f₁ f₂ f₃ : ℝ → ℝ} (f₄ : ℝ → ℝ)
    {q : ℝ → ℝ} {t : ℝ} (hf₁ : DifferentiableAt ℝ f₁ t) (hf₂ : DifferentiableAt ℝ f₂ t)
    (hf₃ : DifferentiableAt ℝ f₃ t) (hq : DifferentiableAt ℝ q t) :
    eulerLagrangeOp (stdNull3Harmonic1Lagrangian f₁ f₂ f₃ f₄) q t = 0 :=
  eulerLagrangeOp_trigExpGen_eq_zero (stdNull3Harmonic1Lagrangian f₁ f₂ f₃ f₄) f₁ f₂ f₃ f₄ 1 1 2 1
    hf₁ hf₂ hf₃ hq fun s x v ↦ by simp only [stdNull3Harmonic1Lagrangian_apply]; ring

/-- Global nullity of `stdNull3Harmonic1Lagrangian f₁ f₂ f₃ f₄` for globally differentiable
`f₁, f₂, f₃` (and arbitrary `f₄`). -/
theorem isNullLagrangian_stdNull3Harmonic1Lagrangian {f₁ f₂ f₃ : ℝ → ℝ} (f₄ : ℝ → ℝ)
    (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂) (hf₃ : Differentiable ℝ f₃) :
    IsNullLagrangian (stdNull3Harmonic1Lagrangian f₁ f₂ f₃ f₄) :=
  fun _ t hq _ ↦ eulerLagrangeOp_stdNull3Harmonic1Lagrangian_eq_zero f₄ (hf₁ t) (hf₂ t) (hf₃ t)
    (hq.differentiableAt two_ne_zero)

/-- Non-vacuity witness for `stdNull1Lagrangian`: along `q = Real.exp` with
`(f₁, f₂, f₃, f₄) = (Real.exp, Real.sin, Real.cos, id)`, the Lagrangian is nonzero at
`(0, Real.exp 0, deriv Real.exp 0)` (`= 5 / 2`) while `eulerLagrangeOp` vanishes at all `t`. -/
theorem stdNull1Lagrangian_witness :
    stdNull1Lagrangian Real.exp Real.sin Real.cos id
        (0, Real.exp 0, deriv Real.exp 0) ≠ 0 ∧
      ∀ t : ℝ, eulerLagrangeOp (stdNull1Lagrangian Real.exp Real.sin Real.cos id)
        Real.exp t = 0 := by
  refine ⟨?_, fun t ↦ ?_⟩
  · simp [stdNull1Lagrangian_apply, Real.deriv_exp, Real.deriv_sin, Real.deriv_cos]
    norm_num
  · exact isNullLagrangian_stdNull1Lagrangian id Real.differentiable_exp Real.differentiable_sin
      Real.differentiable_cos Real.exp t Real.contDiff_exp.contDiffAt (mem_univ _)

/-- Non-vacuity witness for `stdNull3Harmonic1Lagrangian`: along `q = id` with
`(f₁, f₂, f₃, f₄) = (Real.sin, Real.exp, id, fun _ ↦ 0)`, the Lagrangian is nonzero at
`(0, id 0, deriv id 0)` (`= 2`) while `eulerLagrangeOp` vanishes at all `t`. -/
theorem stdNull3Harmonic1Lagrangian_witness :
    stdNull3Harmonic1Lagrangian Real.sin Real.exp id (fun _ ↦ 0)
        (0, id 0, deriv id 0) ≠ 0 ∧
      ∀ t : ℝ, eulerLagrangeOp (stdNull3Harmonic1Lagrangian Real.sin Real.exp id (fun _ ↦ 0))
        id t = 0 := by
  refine ⟨?_, fun t ↦ ?_⟩
  · simp [stdNull3Harmonic1Lagrangian_apply, Real.deriv_sin, Real.deriv_exp]
  · exact isNullLagrangian_stdNull3Harmonic1Lagrangian (fun _ ↦ 0) Real.differentiable_sin
      Real.differentiable_exp differentiable_id id t contDiff_id.contDiffAt (mem_univ _)

/-- Non-vacuity witness for third-order higher harmonics `harmonicNullLagrangian 3`: for
`B (x, t) = t * x ^ 2`, `C (x, t) = (1 / 3) * x ^ 2`, and `f = id`, the third harmonic is nonzero
at `(1, 1, 1)` (`= 76 / 3`) while `eulerLagrangeOp` vanishes identically along `Real.sin`. -/
theorem harmonicNullLagrangian_witness :
    let B : ℝ × ℝ → ℝ := fun p ↦ p.2 * p.1 ^ 2
    let C : ℝ × ℝ → ℝ := fun p ↦ (1 / 3) * p.1 ^ 2
    harmonicNullLagrangian 3 B C id (1, 1, 1) ≠ 0 ∧
      ∀ t : ℝ, eulerLagrangeOp (harmonicNullLagrangian 3 B C id) Real.sin t = 0 := by
  dsimp only
  let B : ℝ × ℝ → ℝ := fun p ↦ p.2 * p.1 ^ 2
  let C : ℝ × ℝ → ℝ := fun p ↦ (1 / 3) * p.1 ^ 2
  have hB1 : partialFst B = fun p ↦ 2 * p.2 * p.1 := by
    ext ⟨x, t⟩
    rw [partialFst_def]
    convert ((hasDerivAt_pow 2 x).const_mul t).deriv using 1
    ring
  have hB2 : iteratedPartialFst 2 B = fun p ↦ 2 * p.2 := by
    ext ⟨x, t⟩
    rw [iteratedPartialFst_succ', iteratedPartialFst_one, hB1, partialFst_def]
    exact ((hasDerivAt_id x).const_mul (2 * t)).deriv.trans (by ring)
  have hB3 : iteratedPartialFst 3 B = fun _ ↦ 0 := by
    ext ⟨x, t⟩
    rw [iteratedPartialFst_succ_apply, hB2, partialFst_comp_snd]
  have hQ1 : partialFst (fun p ↦ p.1 * C p) = fun p ↦ p.1 ^ 2 := by
    ext ⟨x, t⟩
    rw [partialFst_def]
    have hd : HasDerivAt (fun y ↦ y * ((1 / 3) * y ^ 2)) (x ^ 2) x := by
      convert (hasDerivAt_pow 3 x).const_mul (1 / 3 : ℝ) using 1
      · ext y; ring
      · ring
    exact hd.deriv
  have hQ2 : iteratedPartialFst 2 (fun p ↦ p.1 * C p) = fun p ↦ 2 * p.1 := by
    ext ⟨x, t⟩
    rw [iteratedPartialFst_succ', iteratedPartialFst_one, hQ1, partialFst_def]
    simp [(hasDerivAt_pow 2 x).deriv]
  have hQ3 : iteratedPartialFst 3 (fun p ↦ p.1 * C p) = fun _ ↦ 2 := by
    ext ⟨x, t⟩
    rw [iteratedPartialFst_succ_apply, hQ2, partialFst_def]
    exact ((hasDerivAt_id x).const_mul 2).deriv.trans (by ring)
  refine ⟨?_, fun t ↦ ?_⟩
  · rw [harmonicNullLagrangian_apply, harmonicOp_def, harmonicOp_def,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty]
    simp only [iteratedPartialFst_zero, iteratedPartialFst_one]
    rw [hB1, hB2, hB3, hQ1, hQ2, hQ3]
    norm_num [B, C]
  · have hB_cd : ContDiffOn ℝ (3 + 1 : ℕ) B Set.univ :=
      (contDiff_snd.mul (contDiff_fst.pow 2)).contDiffOn
    have hC_cd : ContDiffOn ℝ (3 + 1 : ℕ) C Set.univ :=
      (contDiff_const.mul (contDiff_fst.pow 2)).contDiffOn
    have hbc : ∀ p ∈ (Set.univ : Set (ℝ × ℝ)),
        partialSnd B p = partialFst (fun r ↦ r.1 * C r) p := by
      intro ⟨x, t⟩ _
      have hs : partialSnd B (x, t) = x ^ 2 := by
        rw [partialSnd_def]
        exact ((hasDerivAt_id t).mul_const (x ^ 2)).deriv.trans (by ring)
      have hf : partialFst (fun r ↦ r.1 * C r) (x, t) = x ^ 2 := by rw [hQ1]
      rw [hs, hf]
    exact isNullLagrangianOn_harmonicNullLagrangian isOpen_univ id hB_cd hC_cd hbc
      Real.sin t Real.contDiff_sin.contDiffAt (mem_univ _)

end HarmonicExamplesAndWitnesses

end Papers.arxiv_2203_04470

end
