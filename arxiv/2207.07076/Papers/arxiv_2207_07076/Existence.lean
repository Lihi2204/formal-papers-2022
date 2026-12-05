/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunru Bai, Nicusor Costea, Shengda Zeng,
   "Existence results for variational-hemivariational inequality systems with nonlinear
   couplings", arXiv:2207.07076, https://arxiv.org/abs/2207.07076, DOI:
   https://doi.org/10.1016/j.cnsns.2024.108026. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07076.Preliminaries

import PaperLib.Analysis.Variational.DirectMethod
import PaperLib.Topology.FixedPoint.MoscoEquilibrium
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Existence Results for Coupled Variational-Quasi-Hemivariational Inequality Systems

In Lean with standard axioms, this module formalizes Section 2 ("Existence results for bounded
and unbounded constraint sets") of Yunru Bai, Nicușor Costea, and Shengda Zeng, *Existence results
for variational-quasi-hemivariational inequality systems with nonlinear couplings*
(`arXiv:2207.07076v2`, `ERVHIS.tex`, lines 441–980).

## Main declarations
* Hypotheses: `Papers.arxiv_2207_07076.CondH0`, `Papers.arxiv_2207_07076.CondHB`,
  `Papers.arxiv_2207_07076.CondHF1`, `Papers.arxiv_2207_07076.CondHG1`,
  `Papers.arxiv_2207_07076.CondHF2`, `Papers.arxiv_2207_07076.CondHG2`,
  `Papers.arxiv_2207_07076.CondHF3`, `Papers.arxiv_2207_07076.CondHG3`,
  `Papers.arxiv_2207_07076.CondH0'`, `Papers.arxiv_2207_07076.CondC`,
  `Papers.arxiv_2207_07076.CondH0'.toCondH0`, `Papers.arxiv_2207_07076.condHF1_const`,
  `Papers.arxiv_2207_07076.condHG1_zero`, `Papers.arxiv_2207_07076.condH0'_of_lipschitzWith`.
* Product reflexivity: `Papers.arxiv_2207_07076.surjective_inclusionInDoubleDual_prod`.
* Existence theorems: `Papers.arxiv_2207_07076.exists_coupledVHVI_bounded_case1`,
  `Papers.arxiv_2207_07076.exists_coupledVHVI_bounded`,
  `Papers.arxiv_2207_07076.exists_coupledVHVI`.

## Source correspondence
`ERVHIS.tex` (`arXiv:2207.07076v2`, Section 2, lines 441–980):
* `(H_0)`–`(H_G^1)` & `\label{BoundedCase1}` (447–584): `exists_coupledVHVI_bounded_case1`.
* `(H_F^2)`–`(H_G^3)` & `\label{BoundedSol2}` (590–880): `exists_coupledVHVI_bounded`.
* `(C)`, `(H_0')` & `\label{C-Z_MainRes1}` (884–980): `exists_coupledVHVI`.

## Formalization Notes
None in Section 2 statements (proof exposition uses the repaired domain-restricted Mosco
equilibrium alternative from `Papers.arxiv_2207_07076.exists_mosco_equilibrium_repaired`).
-/

public section
noncomputable section

namespace Papers.arxiv_2207_07076

open Filter Function Metric Set Topology
open scoped NNReal
open TauCeti FixedPoint VariationalAnalysis

/-! ### Hypotheses for bounded and unbounded existence theorems -/
section Hypotheses
variable {X Y Z₁ Z₂ : Type*}
  [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
  [SeminormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [SeminormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]

/-- Standing hypothesis `(H_0)` on $\phi$, $J$, $L$, $\gamma_1$, $\gamma_2$, and $H$. -/
def CondH0 (K : Set X) (φ : X → EReal) (γ₁ : X →L[ℝ] Z₁) (γ₂ : Y →L[ℝ] Z₂)
    (J : Z₁ → ℝ) (L : Z₂ → ℝ) (H : Y → ℝ) : Prop :=
  IsProperExtended φ ∧ Convex ℝ {p : X × ℝ | φ p.1 ≤ (p.2 : EReal)} ∧
    LowerSemicontinuous φ ∧ (effectiveDom φ ∩ K).Nonempty ∧ LocallyLipschitz J ∧
    LocallyLipschitz L ∧ IsCompactOperator γ₁ ∧ IsCompactOperator γ₂ ∧ ∃ mH > 0,
      (∀ σ : Y, 0 < H σ ∧ H σ < mH) ∧
        Continuous (fun w : WeakSpace ℝ Y ↦ H ((toWeakSpace ℝ Y).symm w))
theorem condH0_def (K : Set X) (φ : X → EReal) (γ₁ : X →L[ℝ] Z₁) (γ₂ : Y →L[ℝ] Z₂)
    (J : Z₁ → ℝ) (L : Z₂ → ℝ) (H : Y → ℝ) : CondH0 K φ γ₁ γ₂ J L H =
      (IsProperExtended φ ∧ Convex ℝ {p : X × ℝ | φ p.1 ≤ (p.2 : EReal)} ∧
        LowerSemicontinuous φ ∧ (effectiveDom φ ∩ K).Nonempty ∧ LocallyLipschitz J ∧
        LocallyLipschitz L ∧ IsCompactOperator γ₁ ∧ IsCompactOperator γ₂ ∧ ∃ mH > 0,
          (∀ σ : Y, 0 < H σ ∧ H σ < mH) ∧
            Continuous (fun w : WeakSpace ℝ Y ↦ H ((toWeakSpace ℝ Y).symm w))) := by rfl
@[simp, grind =] theorem condH0_iff {K : Set X} {φ : X → EReal} {γ₁ : X →L[ℝ] Z₁}
    {γ₂ : Y →L[ℝ] Z₂} {J : Z₁ → ℝ} {L : Z₂ → ℝ} {H : Y → ℝ} : CondH0 K φ γ₁ γ₂ J L H ↔
      IsProperExtended φ ∧ Convex ℝ {p : X × ℝ | φ p.1 ≤ (p.2 : EReal)} ∧
        LowerSemicontinuous φ ∧ (effectiveDom φ ∩ K).Nonempty ∧ LocallyLipschitz J ∧
        LocallyLipschitz L ∧ IsCompactOperator γ₁ ∧ IsCompactOperator γ₂ ∧ ∃ mH > 0,
          (∀ σ : Y, 0 < H σ ∧ H σ < mH) ∧
            Continuous (fun w : WeakSpace ℝ Y ↦ H ((toWeakSpace ℝ Y).symm w)) := Iff.rfl

/-- Coupling hypothesis `(H_B)`: $B$ is convex and lower semicontinuous on $X \times Y$. -/
def CondHB (B : X → Y → ℝ) : Prop :=
  ConvexOn ℝ Set.univ (fun p : X × Y ↦ B p.1 p.2) ∧
    LowerSemicontinuous (fun p : X × Y ↦ B p.1 p.2)
theorem condHB_def (B : X → Y → ℝ) : CondHB B =
    (ConvexOn ℝ Set.univ (fun p : X × Y ↦ B p.1 p.2) ∧
      LowerSemicontinuous (fun p : X × Y ↦ B p.1 p.2)) := by rfl
@[simp, grind =] theorem condHB_iff {B : X → Y → ℝ} : CondHB B ↔
    ConvexOn ℝ Set.univ (fun p : X × Y ↦ B p.1 p.2) ∧
      LowerSemicontinuous (fun p : X × Y ↦ B p.1 p.2) := Iff.rfl

/-- Hypothesis `(H_F^1)`: sequential weak lower semicontinuity of $u \mapsto F(u)(v - u)$. -/
def CondHF1 (F : X → StrongDual ℝ X) : Prop :=
  ∀ (v : X) (u_seq : ℕ → X) (u : X),
    Tendsto (fun n ↦ toWeakSpace ℝ X (u_seq n)) atTop (𝓝 (toWeakSpace ℝ X u)) →
      (F u (v - u) : EReal) ≤
        Filter.liminf (fun n ↦ (F (u_seq n) (v - u_seq n) : EReal)) atTop
theorem condHF1_def (F : X → StrongDual ℝ X) : CondHF1 F =
    (∀ (v : X) (u_seq : ℕ → X) (u : X),
      Tendsto (fun n ↦ toWeakSpace ℝ X (u_seq n)) atTop (𝓝 (toWeakSpace ℝ X u)) →
        (F u (v - u) : EReal) ≤
          Filter.liminf (fun n ↦ (F (u_seq n) (v - u_seq n) : EReal)) atTop) := by rfl
@[simp, grind =] theorem condHF1_iff {F : X → StrongDual ℝ X} : CondHF1 F ↔
    ∀ (v : X) (u_seq : ℕ → X) (u : X),
      Tendsto (fun n ↦ toWeakSpace ℝ X (u_seq n)) atTop (𝓝 (toWeakSpace ℝ X u)) →
        (F u (v - u) : EReal) ≤
          Filter.liminf (fun n ↦ (F (u_seq n) (v - u_seq n) : EReal)) atTop := Iff.rfl

/-- Hypothesis `(H_G^1)`: sequential weak l.s.c. of $\sigma \mapsto G(\sigma)(\mu - \sigma)$. -/
def CondHG1 (G : Y → StrongDual ℝ Y) : Prop :=
  ∀ (μ : Y) (σ_seq : ℕ → Y) (σ : Y),
    Tendsto (fun n ↦ toWeakSpace ℝ Y (σ_seq n)) atTop (𝓝 (toWeakSpace ℝ Y σ)) →
      (G σ (μ - σ) : EReal) ≤
        Filter.liminf (fun n ↦ (G (σ_seq n) (μ - σ_seq n) : EReal)) atTop
theorem condHG1_def (G : Y → StrongDual ℝ Y) : CondHG1 G =
    (∀ (μ : Y) (σ_seq : ℕ → Y) (σ : Y),
      Tendsto (fun n ↦ toWeakSpace ℝ Y (σ_seq n)) atTop (𝓝 (toWeakSpace ℝ Y σ)) →
        (G σ (μ - σ) : EReal) ≤
          Filter.liminf (fun n ↦ (G (σ_seq n) (μ - σ_seq n) : EReal)) atTop) := by rfl
@[simp, grind =] theorem condHG1_iff {G : Y → StrongDual ℝ Y} : CondHG1 G ↔
    ∀ (μ : Y) (σ_seq : ℕ → Y) (σ : Y),
      Tendsto (fun n ↦ toWeakSpace ℝ Y (σ_seq n)) atTop (𝓝 (toWeakSpace ℝ Y σ)) →
        (G σ (μ - σ) : EReal) ≤
          Filter.liminf (fun n ↦ (G (σ_seq n) (μ - σ_seq n) : EReal)) atTop := Iff.rfl

/-- Hypothesis `(H_F^2)`: $F$ is hemicontinuous and $\beta_F$-relaxed dissipative. -/
def CondHF2 (F : X → StrongDual ℝ X) : Prop := IsHemicontinuousOp F ∧
  ∃ βF : X → ℝ, ConcaveOn ℝ Set.univ βF ∧ βF 0 ≤ 0 ∧ IsSingleRelaxedDissipative βF F
theorem condHF2_def (F : X → StrongDual ℝ X) : CondHF2 F = (IsHemicontinuousOp F ∧
    ∃ βF : X → ℝ, ConcaveOn ℝ Set.univ βF ∧ βF 0 ≤ 0 ∧ IsSingleRelaxedDissipative βF F) := by
  rfl
@[simp, grind =] theorem condHF2_iff {F : X → StrongDual ℝ X} : CondHF2 F ↔
    IsHemicontinuousOp F ∧ ∃ βF : X → ℝ,
      ConcaveOn ℝ Set.univ βF ∧ βF 0 ≤ 0 ∧ IsSingleRelaxedDissipative βF F := Iff.rfl

/-- Hypothesis `(H_G^2)`: $G$ is hemicontinuous and $\beta_G$-relaxed dissipative. -/
def CondHG2 (G : Y → StrongDual ℝ Y) : Prop := IsHemicontinuousOp G ∧
  ∃ βG : Y → ℝ, ConcaveOn ℝ Set.univ βG ∧ βG 0 ≤ 0 ∧ IsSingleRelaxedDissipative βG G
theorem condHG2_def (G : Y → StrongDual ℝ Y) : CondHG2 G = (IsHemicontinuousOp G ∧
    ∃ βG : Y → ℝ, ConcaveOn ℝ Set.univ βG ∧ βG 0 ≤ 0 ∧ IsSingleRelaxedDissipative βG G) := by
  rfl
@[simp, grind =] theorem condHG2_iff {G : Y → StrongDual ℝ Y} : CondHG2 G ↔
    IsHemicontinuousOp G ∧ ∃ βG : Y → ℝ,
      ConcaveOn ℝ Set.univ βG ∧ βG 0 ≤ 0 ∧ IsSingleRelaxedDissipative βG G := Iff.rfl

/-- Hypothesis `(H_F^3)`: $F$ is hemicontinuous and $F - \gamma_1^* \partial_C J(\gamma_1(\cdot))$
is $\beta_T$-relaxed dissipative. -/
def CondHF3 (γ₁ : X →L[ℝ] Z₁) (J : Z₁ → ℝ) (F : X → StrongDual ℝ X) : Prop :=
  IsHemicontinuousOp F ∧ ∃ βT : X → ℝ, ConcaveOn ℝ Set.univ βT ∧ βT 0 ≤ 0 ∧
    IsRelaxedDissipative βT (fun u ↦
      {η : StrongDual ℝ X | ∃ ξ ∈ TauCeti.clarkeSubdiff J (γ₁ u), η = F u - ξ.comp γ₁})
theorem condHF3_def (γ₁ : X →L[ℝ] Z₁) (J : Z₁ → ℝ) (F : X → StrongDual ℝ X) :
    CondHF3 γ₁ J F = (IsHemicontinuousOp F ∧ ∃ βT : X → ℝ, ConcaveOn ℝ Set.univ βT ∧ βT 0 ≤ 0 ∧
      IsRelaxedDissipative βT (fun u ↦ {η : StrongDual ℝ X |
        ∃ ξ ∈ TauCeti.clarkeSubdiff J (γ₁ u), η = F u - ξ.comp γ₁})) := by rfl
@[simp, grind =] theorem condHF3_iff {γ₁ : X →L[ℝ] Z₁} {J : Z₁ → ℝ}
    {F : X → StrongDual ℝ X} : CondHF3 γ₁ J F ↔
      IsHemicontinuousOp F ∧ ∃ βT : X → ℝ, ConcaveOn ℝ Set.univ βT ∧ βT 0 ≤ 0 ∧
        IsRelaxedDissipative βT (fun u ↦ {η : StrongDual ℝ X |
          ∃ ξ ∈ TauCeti.clarkeSubdiff J (γ₁ u), η = F u - ξ.comp γ₁}) := Iff.rfl

/-- Hypothesis `(H_G^3)`: $G$ is hemicontinuous and
$G - H(\cdot)\gamma_2^* \partial_C L(\gamma_2(\cdot))$ is $\beta_S$-relaxed dissipative. -/
def CondHG3 (γ₂ : Y →L[ℝ] Z₂) (L : Z₂ → ℝ) (H : Y → ℝ) (G : Y → StrongDual ℝ Y) : Prop :=
  IsHemicontinuousOp G ∧ ∃ βS : Y → ℝ, ConcaveOn ℝ Set.univ βS ∧ βS 0 ≤ 0 ∧
    IsRelaxedDissipative βS (fun σ ↦ {η : StrongDual ℝ Y |
      ∃ ξ ∈ TauCeti.clarkeSubdiff L (γ₂ σ), η = G σ - H σ • (ξ.comp γ₂)})
theorem condHG3_def (γ₂ : Y →L[ℝ] Z₂) (L : Z₂ → ℝ) (H : Y → ℝ) (G : Y → StrongDual ℝ Y) :
    CondHG3 γ₂ L H G = (IsHemicontinuousOp G ∧ ∃ βS : Y → ℝ, ConcaveOn ℝ Set.univ βS ∧ βS 0 ≤ 0 ∧
      IsRelaxedDissipative βS (fun σ ↦ {η : StrongDual ℝ Y |
        ∃ ξ ∈ TauCeti.clarkeSubdiff L (γ₂ σ), η = G σ - H σ • (ξ.comp γ₂)})) := by rfl
@[simp, grind =] theorem condHG3_iff {γ₂ : Y →L[ℝ] Z₂} {L : Z₂ → ℝ} {H : Y → ℝ}
    {G : Y → StrongDual ℝ Y} : CondHG3 γ₂ L H G ↔
      IsHemicontinuousOp G ∧ ∃ βS : Y → ℝ, ConcaveOn ℝ Set.univ βS ∧ βS 0 ≤ 0 ∧
        IsRelaxedDissipative βS (fun σ ↦ {η : StrongDual ℝ Y |
          ∃ ξ ∈ TauCeti.clarkeSubdiff L (γ₂ σ), η = G σ - H σ • (ξ.comp γ₂)}) := Iff.rfl

/-- Strengthened hypothesis `(H_0')` with uniform neighborhood Lipschitz constants. -/
def CondH0' (K : Set X) (φ : X → EReal) (γ₁ : X →L[ℝ] Z₁) (γ₂ : Y →L[ℝ] Z₂)
    (J : Z₁ → ℝ) (L : Z₂ → ℝ) (H : Y → ℝ) : Prop :=
  IsProperExtended φ ∧ Convex ℝ {p : X × ℝ | φ p.1 ≤ (p.2 : EReal)} ∧
    LowerSemicontinuous φ ∧ (effectiveDom φ ∩ K).Nonempty ∧
    (∃ αJ > 0, ∀ x : Z₁, ∃ U ∈ 𝓝 x, ∀ z ∈ U, ∀ w ∈ U, |J z - J w| ≤ αJ * ‖z - w‖) ∧
    (∃ αL > 0, ∀ y : Z₂, ∃ V ∈ 𝓝 y, ∀ z ∈ V, ∀ w ∈ V, |L z - L w| ≤ αL * ‖z - w‖) ∧
    IsCompactOperator γ₁ ∧ IsCompactOperator γ₂ ∧ ∃ mH > 0,
      (∀ σ : Y, 0 < H σ ∧ H σ < mH) ∧
        Continuous (fun w : WeakSpace ℝ Y ↦ H ((toWeakSpace ℝ Y).symm w))
theorem condH0'_def (K : Set X) (φ : X → EReal) (γ₁ : X →L[ℝ] Z₁) (γ₂ : Y →L[ℝ] Z₂)
    (J : Z₁ → ℝ) (L : Z₂ → ℝ) (H : Y → ℝ) : CondH0' K φ γ₁ γ₂ J L H =
      (IsProperExtended φ ∧ Convex ℝ {p : X × ℝ | φ p.1 ≤ (p.2 : EReal)} ∧
        LowerSemicontinuous φ ∧ (effectiveDom φ ∩ K).Nonempty ∧
        (∃ αJ > 0, ∀ x : Z₁, ∃ U ∈ 𝓝 x, ∀ z ∈ U, ∀ w ∈ U, |J z - J w| ≤ αJ * ‖z - w‖) ∧
        (∃ αL > 0, ∀ y : Z₂, ∃ V ∈ 𝓝 y, ∀ z ∈ V, ∀ w ∈ V, |L z - L w| ≤ αL * ‖z - w‖) ∧
        IsCompactOperator γ₁ ∧ IsCompactOperator γ₂ ∧ ∃ mH > 0,
          (∀ σ : Y, 0 < H σ ∧ H σ < mH) ∧
            Continuous (fun w : WeakSpace ℝ Y ↦ H ((toWeakSpace ℝ Y).symm w))) := by rfl
@[simp, grind =] theorem condH0'_iff {K : Set X} {φ : X → EReal} {γ₁ : X →L[ℝ] Z₁}
    {γ₂ : Y →L[ℝ] Z₂} {J : Z₁ → ℝ} {L : Z₂ → ℝ} {H : Y → ℝ} : CondH0' K φ γ₁ γ₂ J L H ↔
      IsProperExtended φ ∧ Convex ℝ {p : X × ℝ | φ p.1 ≤ (p.2 : EReal)} ∧
        LowerSemicontinuous φ ∧ (effectiveDom φ ∩ K).Nonempty ∧
        (∃ αJ > 0, ∀ x : Z₁, ∃ U ∈ 𝓝 x, ∀ z ∈ U, ∀ w ∈ U, |J z - J w| ≤ αJ * ‖z - w‖) ∧
        (∃ αL > 0, ∀ y : Z₂, ∃ V ∈ 𝓝 y, ∀ z ∈ V, ∀ w ∈ V, |L z - L w| ≤ αL * ‖z - w‖) ∧
        IsCompactOperator γ₁ ∧ IsCompactOperator γ₂ ∧ ∃ mH > 0,
          (∀ σ : Y, 0 < H σ ∧ H σ < mH) ∧
            Continuous (fun w : WeakSpace ℝ Y ↦ H ((toWeakSpace ℝ Y).symm w)) := Iff.rfl

private lemma locallyLipschitz_of_uniform_nhds {E : Type*} [SeminormedAddCommGroup E]
    {Φ : E → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hΦ : ∀ x : E, ∃ U ∈ 𝓝 x, ∀ z ∈ U, ∀ w ∈ U, |Φ z - Φ w| ≤ α * ‖z - w‖) :
    LocallyLipschitz Φ := fun x ↦ by
  obtain ⟨U, hUx, hlip⟩ := hΦ x
  refine ⟨α.toNNReal, U, hUx, LipschitzOnWith.of_dist_le_mul fun z hz w hw ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal α hα]; exact hlip z hz w hw

/-- Hypothesis `(H_0')` implies `(H_0)`. -/
theorem CondH0'.toCondH0 {K : Set X} {φ : X → EReal} {γ₁ : X →L[ℝ] Z₁} {γ₂ : Y →L[ℝ] Z₂}
    {J : Z₁ → ℝ} {L : Z₂ → ℝ} {H : Y → ℝ} (h : CondH0' K φ γ₁ γ₂ J L H) :
    CondH0 K φ γ₁ γ₂ J L H := by
  rcases h with ⟨h1, h2, h3, h4, ⟨αJ, hαJ, hJ⟩, ⟨αL, hαL, hL⟩, h7, h8, h9⟩
  exact ⟨h1, h2, h3, h4, locallyLipschitz_of_uniform_nhds hαJ.le hJ,
    locallyLipschitz_of_uniform_nhds hαL.le hL, h7, h8, h9⟩

/-- Coercivity condition `(C)` for unbounded constraint sets $K$ and $\Lambda$. -/
def CondC (K : Set X) (Λ : Set Y) (B : X → Y → ℝ) (φ : X → EReal)
    (F : X → StrongDual ℝ X) (G : Y → StrongDual ℝ Y) : Prop :=
  ∃ w₀ ∈ effectiveDom φ ∩ K, ∃ τ₀ ∈ Λ, ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
    ∀ u ∈ effectiveDom φ ∩ K, ∀ σ ∈ Λ, R ≤ √(‖u‖ ^ 2 + ‖σ‖ ^ 2) →
      M ≤ (2 * B u σ - B w₀ σ - B u τ₀ + F u (w₀ - u) + G σ (τ₀ - σ)) /
        √(‖u‖ ^ 2 + ‖σ‖ ^ 2)
theorem condC_def (K : Set X) (Λ : Set Y) (B : X → Y → ℝ) (φ : X → EReal)
    (F : X → StrongDual ℝ X) (G : Y → StrongDual ℝ Y) : CondC K Λ B φ F G =
      (∃ w₀ ∈ effectiveDom φ ∩ K, ∃ τ₀ ∈ Λ, ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
        ∀ u ∈ effectiveDom φ ∩ K, ∀ σ ∈ Λ, R ≤ √(‖u‖ ^ 2 + ‖σ‖ ^ 2) →
          M ≤ (2 * B u σ - B w₀ σ - B u τ₀ + F u (w₀ - u) + G σ (τ₀ - σ)) /
            √(‖u‖ ^ 2 + ‖σ‖ ^ 2)) := by rfl
@[simp, grind =] theorem condC_iff {K : Set X} {Λ : Set Y} {B : X → Y → ℝ} {φ : X → EReal}
    {F : X → StrongDual ℝ X} {G : Y → StrongDual ℝ Y} : CondC K Λ B φ F G ↔
      ∃ w₀ ∈ effectiveDom φ ∩ K, ∃ τ₀ ∈ Λ, ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
        ∀ u ∈ effectiveDom φ ∩ K, ∀ σ ∈ Λ, R ≤ √(‖u‖ ^ 2 + ‖σ‖ ^ 2) →
          M ≤ (2 * B u σ - B w₀ σ - B u τ₀ + F u (w₀ - u) + G σ (τ₀ - σ)) /
            √(‖u‖ ^ 2 + ‖σ‖ ^ 2) := Iff.rfl

/-- Constant operators $u \mapsto f$ satisfy `(H_F^1)`. -/
theorem condHF1_const (f : StrongDual ℝ X) : CondHF1 (fun _ : X ↦ f) := fun v u_seq u hlim ↦ by
  have hev := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim) f
  have hlim_sub : Tendsto (fun n ↦ (f (v - u_seq n) : EReal)) atTop
      (𝓝 (f (v - u) : EReal)) :=
    EReal.tendsto_coe.mpr (by simpa only [map_sub] using tendsto_const_nhds.sub hev)
  exact hlim_sub.liminf_eq.ge

/-- The zero operator satisfies `(H_G^1)`. -/
theorem condHG1_zero : CondHG1 (0 : Y → StrongDual ℝ Y) := fun _ _ _ _ ↦ by simp [liminf_const]

/-- Global Lipschitz functionals satisfy `(H_0')`. -/
theorem condH0'_of_lipschitzWith {K : Set X} {φ : X → EReal}
    {γ₁ : X →L[ℝ] Z₁} {γ₂ : Y →L[ℝ] Z₂} {J : Z₁ → ℝ} {L : Z₂ → ℝ} {H : Y → ℝ}
    {KJ KL : ℝ≥0} (hφ_proper : IsProperExtended φ)
    (hφ_conv : Convex ℝ {p : X × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuous φ) (hdom : (effectiveDom φ ∩ K).Nonempty)
    (hJ : LipschitzWith KJ J) (hL : LipschitzWith KL L)
    (hγ₁ : IsCompactOperator γ₁) (hγ₂ : IsCompactOperator γ₂)
    (hH : ∃ mH > 0, (∀ σ : Y, 0 < H σ ∧ H σ < mH) ∧
      Continuous (fun w : WeakSpace ℝ Y ↦ H ((toWeakSpace ℝ Y).symm w))) :
    CondH0' K φ γ₁ γ₂ J L H := by
  refine ⟨hφ_proper, hφ_conv, hφ_lsc, hdom, ⟨max (KJ : ℝ) 1, by positivity, fun _ ↦ ?_⟩,
    ⟨max (KL : ℝ) 1, by positivity, fun _ ↦ ?_⟩, hγ₁, hγ₂, hH⟩ <;>
    refine ⟨Set.univ, univ_mem, fun z _ w _ ↦ ?_⟩ <;> rw [← Real.dist_eq, ← dist_eq_norm]
  · exact (hJ.dist_le_mul z w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · exact (hL.dist_le_mul z w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
end Hypotheses

/-! ### Reflexivity of product Banach spaces -/
section ReflexiveProd
/-- Product of reflexive real seminormed spaces is reflexive. -/
theorem surjective_inclusionInDoubleDual_prod {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hX : Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hY : Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)) :
    Surjective (NormedSpace.inclusionInDoubleDual ℝ (X × Y)) := fun Φ ↦ by
  let preFst : StrongDual ℝ X →L[ℝ] StrongDual ℝ (X × Y) :=
    ContinuousLinearMap.compL ℝ (X × Y) X ℝ |>.flip (.fst ℝ X Y)
  let preSnd : StrongDual ℝ Y →L[ℝ] StrongDual ℝ (X × Y) :=
    ContinuousLinearMap.compL ℝ (X × Y) Y ℝ |>.flip (.snd ℝ X Y)
  obtain ⟨x, hx⟩ := hX (Φ.comp preFst)
  obtain ⟨y, hy⟩ := hY (Φ.comp preSnd)
  refine ⟨(x, y), ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hf_eq : f = preFst (f.comp (.inl ℝ X Y)) + preSnd (f.comp (.inr ℝ X Y)) := by
    refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
    simp only [preFst, preSnd, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
    rw [← map_add]; simp
  calc NormedSpace.inclusionInDoubleDual ℝ (X × Y) (x, y) f
      = f (x, y) := rfl
    _ = f (x, 0) + f (0, y) := by rw [← map_add]; simp
    _ = (NormedSpace.inclusionInDoubleDual ℝ X x) (f.comp (.inl ℝ X Y)) +
          (NormedSpace.inclusionInDoubleDual ℝ Y y) (f.comp (.inr ℝ X Y)) := rfl
    _ = Φ (preFst (f.comp (.inl ℝ X Y))) + Φ (preSnd (f.comp (.inr ℝ X Y))) := by
          rw [hx, hy]; rfl
    _ = Φ f := by rw [← map_add, ← hf_eq]
end ReflexiveProd

/-! ### Bounded existence lemmas (`Lemma BoundedCase1` and `Lemma BoundedSol2`) -/
section BoundedExistence

private lemma ereal_le_coe_of_forall_pos {L : EReal} {C : ℝ}
    (h : ∀ ε > 0, L ≤ ((C + ε : ℝ) : EReal)) : L ≤ (C : EReal) := by
  induction L using EReal.rec with
  | bot => exact bot_le
  | coe r =>
    exact EReal.coe_le_coe_iff.mpr
      (le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (h ε hε))
  | top => exact False.elim (not_le_of_gt (EReal.coe_lt_top (C + 1)) (h 1 zero_lt_one))

private lemma limsup_coe_le_of_forall_pos {α : Type*} {l : Filter α} {a : α → ℝ} {A : ℝ}
    (h : ∀ ε > 0, ∀ᶠ i in l, a i ≤ A + ε) :
    Filter.limsup (fun i ↦ (a i : EReal)) l ≤ (A : EReal) :=
  ereal_le_coe_of_forall_pos fun ε hε ↦ Filter.limsup_le_of_le (by isBoundedDefault)
    ((h ε hε).mono fun _ hi ↦ EReal.coe_le_coe_iff.mpr hi)

private lemma limsup_coe_add_le_of_le {a b : ℕ → ℝ} {A B : ℝ}
    (ha : Filter.limsup (fun n ↦ (a n : EReal)) atTop ≤ (A : EReal))
    (hb : Filter.limsup (fun n ↦ (b n : EReal)) atTop ≤ (B : EReal)) :
    Filter.limsup (fun n ↦ ((a n + b n : ℝ) : EReal)) atTop ≤ ((A + B : ℝ) : EReal) := by
  refine limsup_coe_le_of_forall_pos fun ε hε ↦ ?_
  have ha' : ∀ᶠ n in atTop, (a n : EReal) < ((A + ε / 2 : ℝ) : EReal) :=
    Filter.eventually_lt_of_limsup_lt
      (ha.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))) (by isBoundedDefault)
  have hb' : ∀ᶠ n in atTop, (b n : EReal) < ((B + ε / 2 : ℝ) : EReal) :=
    Filter.eventually_lt_of_limsup_lt
      (hb.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))) (by isBoundedDefault)
  filter_upwards [ha', hb'] with n hna hnb
  linarith [EReal.coe_lt_coe_iff.mp hna, EReal.coe_lt_coe_iff.mp hnb]

private lemma limsup_coe_neg_le_of_le_liminf {a : ℕ → ℝ} {A : ℝ}
    (ha : (A : EReal) ≤ Filter.liminf (fun n ↦ (a n : EReal)) atTop) :
    Filter.limsup (fun n ↦ ((-a n : ℝ) : EReal)) atTop ≤ ((-A : ℝ) : EReal) := by
  refine limsup_coe_le_of_forall_pos fun ε hε ↦ ?_
  have ha' : ∀ᶠ n in atTop, ((A - ε : ℝ) : EReal) < (a n : EReal) :=
    Filter.eventually_lt_of_lt_liminf
      ((EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le ha) (by isBoundedDefault)
  exact ha'.mono fun _ hn ↦ by linarith [EReal.coe_lt_coe_iff.mp hn]

private lemma limsup_clarkeDirDeriv_seq_le {Z : Type*} [SeminormedAddCommGroup Z]
    [NormedSpace ℝ Z] {Φ : Z → ℝ} (hΦ : LocallyLipschitz Φ)
    {x_seq y_seq : ℕ → Z} {x y : Z}
    (hx : Tendsto x_seq atTop (𝓝 x)) (hy : Tendsto y_seq atTop (𝓝 y)) :
    Filter.limsup (fun n ↦ (clarkeDirDeriv Φ (x_seq n) (y_seq n) : EReal)) atTop ≤
      (clarkeDirDeriv Φ x y : EReal) :=
  limsup_coe_le_of_forall_pos fun ε hε ↦
    ((hx.prodMk_nhds hy).eventually
      ((upperSemicontinuous_clarkeDirDeriv_of_locallyLipschitz hΦ) (x, y)
        (clarkeDirDeriv Φ x y + ε) (by linarith))).mono fun _ h ↦ h.le

private lemma limsup_neg_dual_sub_seq_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {u_seq : ℕ → E} {u v : E}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ E (u_seq n)) atTop (𝓝 (toWeakSpace ℝ E u)))
    (ℓ : StrongDual ℝ E) :
    Filter.limsup (fun n ↦ (-ℓ (v - u_seq n) : EReal)) atTop ≤ (-ℓ (v - u) : EReal) := by
  have hev := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim) ℓ
  have hlin : Tendsto (fun n ↦ (-ℓ (v - u_seq n) : EReal)) atTop (𝓝 (-ℓ (v - u) : EReal)) :=
    EReal.tendsto_coe.mpr (by simpa only [map_sub, neg_sub] using hev.sub tendsto_const_nhds)
  exact hlin.limsup_eq.le

private lemma lowerSemicontinuous_coe_of_lowerSemicontinuous {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun x ↦ (f x : EReal)) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.mpr fun a ↦ ?_
  induction a using EReal.rec with
  | bot =>
    have hbot : (fun x ↦ (f x : EReal)) ⁻¹' Set.Iic ⊥ = ∅ := by ext x; simp [EReal.coe_ne_bot]
    exact hbot ▸ isClosed_empty
  | coe r =>
    have hpre : (fun x ↦ (f x : EReal)) ⁻¹' Set.Iic (r : EReal) = f ⁻¹' Set.Iic r := by
      ext x; simp [EReal.coe_le_coe_iff]
    exact hpre ▸ lowerSemicontinuous_iff_isClosed_preimage.mp hf r
  | top =>
    have htop : (fun x ↦ (f x : EReal)) ⁻¹' Set.Iic ⊤ = Set.univ := by ext x; simp
    exact htop ▸ isClosed_univ

private lemma convexOn_hAux {E Z : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z] {γ : E →L[ℝ] Z} {Φ : Z → ℝ}
    (hΦ : LocallyLipschitz Φ) {A : E → StrongDual ℝ E} {β : E → ℝ}
    (hβ : ConcaveOn ℝ Set.univ β) {c : ℝ} (hc : 0 ≤ c) (u : E) :
    ConvexOn ℝ Set.univ
      (fun v ↦ c * clarkeDirDeriv Φ (γ u) (γ (v - u)) - A u (v - u) - β (v - u)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsub : a • x + b • y - u = a • (x - u) + b • (y - u) := by
    calc a • x + b • y - u = a • x + b • y - (a + b) • u := by rw [hab, one_smul]
      _ = a • (x - u) + b • (y - u) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hcl : clarkeDirDeriv Φ (γ u) (γ (a • x + b • y - u)) ≤
      a * clarkeDirDeriv Φ (γ u) (γ (x - u)) + b * clarkeDirDeriv Φ (γ u) (γ (y - u)) := by
    rw [hsub, map_add, map_smul, map_smul]
    refine (clarkeDirDeriv_add_le_of_locallyLipschitz hΦ (γ u) _ _).trans_eq ?_
    have hsmul (w : Z) {r : ℝ} (hr : 0 ≤ r) :
        clarkeDirDeriv Φ (γ u) (r • w) = r * clarkeDirDeriv Φ (γ u) w := by
      rcases hr.eq_or_lt with rfl | hpos
      · simp [clarkeDirDeriv_zero_right]
      · exact clarkeDirDeriv_smul_pos_of_locallyLipschitz hΦ _ _ hpos
    rw [hsmul _ ha, hsmul _ hb]
  have hA : A u (a • x + b • y - u) = a * A u (x - u) + b * A u (y - u) := by
    rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hβ_le := hβ.2 (mem_univ (x - u)) (mem_univ (y - u)) ha hb hab
  rw [← hsub] at hβ_le
  simp only [smul_eq_mul] at hβ_le ⊢
  nlinarith [mul_le_mul_of_nonneg_left hcl hc]

private lemma eventually_mul_clarkeDirDeriv_lt {ι Y Z₂ : Type*} {l : Filter ι}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [SeminormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    {L : Z₂ → ℝ} (hL : LocallyLipschitz L) {H : Y → ℝ} {γ₂ : Y →L[ℝ] Z₂}
    {σ_α : ι → Y} {μ_α : ι → Z₂} {σ : Y} {ν : Z₂}
    (hH_pos : 0 < H σ) (hH_tend : Tendsto (fun i ↦ H (σ_α i)) l (𝓝 (H σ)))
    (hγ_tend : Tendsto (fun i ↦ γ₂ (σ_α i)) l (𝓝 (γ₂ σ))) (hμ_tend : Tendsto μ_α l (𝓝 ν)) :
    ∀ ε > 0, ∀ᶠ i in l,
      H (σ_α i) * clarkeDirDeriv L (γ₂ (σ_α i)) (μ_α i) <
        H σ * clarkeDirDeriv L (γ₂ σ) ν + ε := by
  intro ε hε
  obtain ⟨K, U, hU, hlip⟩ := hL (γ₂ σ)
  let M : ℝ := (K : ℝ) * (‖ν‖ + 1) + 1
  have hM_pos : 0 < M := by positivity
  have h_inV : ∀ᶠ i in l, γ₂ (σ_α i) ∈ interior U :=
    hγ_tend.eventually (interior_mem_nhds.mpr hU)
  have h_norm : ∀ᶠ i in l, ‖μ_α i‖ ≤ ‖ν‖ + 1 :=
    ((hμ_tend.norm).eventually (Iio_mem_nhds (by linarith))).mono fun _ h ↦ h.le
  have h_H : ∀ᶠ i in l, |H (σ_α i) - H σ| < ε / (2 * M) :=
    (Metric.tendsto_nhds.mp hH_tend (ε / (2 * M)) (by positivity)).mono fun _ h ↦ by
      simpa [Real.dist_eq] using h
  have h_cl : ∀ᶠ i in l,
      clarkeDirDeriv L (γ₂ (σ_α i)) (μ_α i) < clarkeDirDeriv L (γ₂ σ) ν + ε / (2 * H σ) :=
    (hγ_tend.prodMk_nhds hμ_tend).eventually
      ((upperSemicontinuous_clarkeDirDeriv_of_locallyLipschitz hL) (γ₂ σ, ν) _
        (by linarith [div_pos hε (by positivity : 0 < 2 * H σ)]))
  filter_upwards [h_inV, h_norm, h_H, h_cl] with i hiV hi_norm hiH hi_cl
  have habs : |clarkeDirDeriv L (γ₂ (σ_α i)) (μ_α i)| ≤ (K : ℝ) * ‖μ_α i‖ :=
    abs_clarkeDirDeriv_le_of_nhds_lipschitzOnWith
      ⟨interior U, isOpen_interior.mem_nhds hiV, hlip.mono interior_subset⟩ (μ_α i)
  have hbdd : |clarkeDirDeriv L (γ₂ (σ_α i)) (μ_α i)| ≤ M :=
    habs.trans ((mul_le_mul_of_nonneg_left hi_norm K.coe_nonneg).trans (by dsimp [M]; linarith))
  have h1 : (H (σ_α i) - H σ) * clarkeDirDeriv L (γ₂ (σ_α i)) (μ_α i) < ε / 2 := by
    calc (H (σ_α i) - H σ) * clarkeDirDeriv L (γ₂ (σ_α i)) (μ_α i)
        ≤ |H (σ_α i) - H σ| * |clarkeDirDeriv L (γ₂ (σ_α i)) (μ_α i)| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |H (σ_α i) - H σ| * M := mul_le_mul_of_nonneg_left hbdd (abs_nonneg _)
      _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hiH hM_pos
      _ = ε / 2 := by field_simp [hM_pos.ne']
  have h2 : H σ * (clarkeDirDeriv L (γ₂ (σ_α i)) (μ_α i) - clarkeDirDeriv L (γ₂ σ) ν) <
      ε / 2 := by
    calc H σ * (clarkeDirDeriv L (γ₂ (σ_α i)) (μ_α i) - clarkeDirDeriv L (γ₂ σ) ν)
        < H σ * (ε / (2 * H σ)) := mul_lt_mul_of_pos_left (by linarith) hH_pos
      _ = ε / 2 := by field_simp [hH_pos.ne']
  linarith

private lemma exists_coupledVHVI_of_separable {X Y Z₁ Z₂ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    (hX : Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hY : Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {K : Set X} {Λ : Set Y}
    (hK_ne : K.Nonempty) (hK_bdd : Bornology.IsBounded K) (hK_cl : IsClosed K)
    (hK_conv : Convex ℝ K)
    (hΛ_ne : Λ.Nonempty) (hΛ_bdd : Bornology.IsBounded Λ) (hΛ_cl : IsClosed Λ)
    (hΛ_conv : Convex ℝ Λ)
    {B : X → Y → ℝ} {φ : X → EReal} {γ₁ : X →L[ℝ] Z₁} {γ₂ : Y →L[ℝ] Z₂}
    {J : Z₁ → ℝ} {L : Z₂ → ℝ} {H : Y → ℝ} {F : X → StrongDual ℝ X} {G : Y → StrongDual ℝ Y}
    (hH0 : CondH0 K φ γ₁ γ₂ J L H) (hB : CondHB B)
    {gF hF : X → X → ℝ} {gG hG : Y → Y → ℝ}
    (hF_le : ∀ u ∈ K, ∀ v ∈ K, hF u v ≤ gF u v) (hF_diag : ∀ u ∈ K, 0 ≤ hF u u)
    (hF_conv : ∀ u ∈ K, ConvexOn ℝ Set.univ (hF u))
    (hF_usc : ∀ v ∈ K, ∀ (u_seq : ℕ → X) (u : X), u ∈ K → (∀ n, u_seq n ∈ K) →
      Tendsto (fun n ↦ toWeakSpace ℝ X (u_seq n)) atTop (𝓝 (toWeakSpace ℝ X u)) →
      Filter.limsup (fun n ↦ (gF (u_seq n) v : EReal)) atTop ≤ (gF u v : EReal))
    (hF_zero : ∀ u ∈ K, gF u u = 0)
    (hF_dir : ∀ u ∈ K, ∀ v ∈ K, ∀ ε > 0, ∀ᶠ t : ℝ in 𝓝[>] 0,
      gF u (u + t • (v - u)) / t < clarkeDirDeriv J (γ₁ u) (γ₁ (v - u)) - F u (v - u) + ε)
    (hG_le : ∀ σ ∈ Λ, ∀ μ ∈ Λ, hG σ μ ≤ gG σ μ) (hG_diag : ∀ σ ∈ Λ, 0 ≤ hG σ σ)
    (hG_conv : ∀ σ ∈ Λ, ConvexOn ℝ Set.univ (hG σ))
    (hG_usc : ∀ μ ∈ Λ, ∀ (σ_seq : ℕ → Y) (σ : Y), σ ∈ Λ → (∀ n, σ_seq n ∈ Λ) →
      Tendsto (fun n ↦ toWeakSpace ℝ Y (σ_seq n)) atTop (𝓝 (toWeakSpace ℝ Y σ)) →
      Filter.limsup (fun n ↦ (gG (σ_seq n) μ : EReal)) atTop ≤ (gG σ μ : EReal))
    (hG_zero : ∀ σ ∈ Λ, gG σ σ = 0)
    (hG_dir : ∀ σ ∈ Λ, ∀ μ ∈ Λ, ∀ ε > 0, ∀ᶠ t : ℝ in 𝓝[>] 0,
      gG σ (σ + t • (μ - σ)) / t <
        H σ * clarkeDirDeriv L (γ₂ σ) (γ₂ (μ - σ)) - G σ (μ - σ) + ε) :
    ∃ u ∈ K, ∃ σ ∈ Λ, IsCoupledVHVISolution K Λ B φ γ₁ γ₂ J L H F G u σ := by
  rcases condH0_iff.mp hH0 with ⟨hφ_proper, hφ_conv, hφ_lsc, ⟨w₀, hw₀_dom, hw₀K⟩, _⟩
  rcases condHB_iff.mp hB with ⟨hB_conv, hB_lsc⟩
  let Kw : Set (WeakSpace ℝ (X × Y)) := toWeakSpace ℝ (X × Y) '' (K ×ˢ Λ)
  have hKw_cpt : IsCompact Kw := TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
    (surjective_inclusionInDoubleDual_prod hX hY)
    (hK_cl.prod hΛ_cl) (hK_conv.prod hΛ_conv) (hK_bdd.prod hΛ_bdd)
  have hKw_conv : Convex ℝ Kw :=
    (hK_conv.prod hΛ_conv).linear_image (toWeakSpace ℝ (X × Y)).toLinearMap
  let Φn : X × Y → EReal := fun p ↦ φ p.1
  let Φw : WeakSpace ℝ (X × Y) → EReal := fun w ↦ Φn ((toWeakSpace ℝ (X × Y)).symm w)
  have hΦn_conv : Convex ℝ {p : (X × Y) × ℝ | Φn p.1 ≤ (p.2 : EReal)} := by
    rintro ⟨p₁, r₁⟩ hp₁ ⟨p₂, r₂⟩ hp₂ a b ha hb hab
    exact hφ_conv (x := (p₁.1, r₁)) (y := (p₂.1, r₂)) hp₁ hp₂ ha hb hab
  have hΦw_conv : Convex ℝ {p : WeakSpace ℝ (X × Y) × ℝ | Φw p.1 ≤ (p.2 : EReal)} := by
    rintro ⟨w₁, r₁⟩ hw₁ ⟨w₂, r₂⟩ hw₂ a b ha hb hab
    exact hΦn_conv (x := ((toWeakSpace ℝ (X × Y)).symm w₁, r₁))
      (y := ((toWeakSpace ℝ (X × Y)).symm w₂, r₂)) hw₁ hw₂ ha hb hab
  obtain ⟨τ₀, hτ₀Λ⟩ := hΛ_ne
  let gn : X × Y → X × Y → ℝ := fun p q ↦ B q.1 q.2 - B p.1 p.2 + gF p.1 q.1 + gG p.2 q.2
  let hn : X × Y → X × Y → ℝ := fun p q ↦ B q.1 q.2 - B p.1 p.2 + hF p.1 q.1 + hG p.2 q.2
  let gw : WeakSpace ℝ (X × Y) → WeakSpace ℝ (X × Y) → ℝ :=
    fun w z ↦ gn ((toWeakSpace ℝ (X × Y)).symm w) ((toWeakSpace ℝ (X × Y)).symm z)
  let hw : WeakSpace ℝ (X × Y) → WeakSpace ℝ (X × Y) → ℝ :=
    fun w z ↦ hn ((toWeakSpace ℝ (X × Y)).symm w) ((toWeakSpace ℝ (X × Y)).symm z)
  have hgh : ∀ w ∈ Kw, ∀ z ∈ Kw, hw w z ≤ gw w z := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    dsimp [hw, gw, hn, gn]; simp only [LinearEquiv.symm_apply_apply]
    linarith [hF_le p.1 hp.1 q.1 hq.1, hG_le p.2 hp.2 q.2 hq.2]
  have hh_conv : ∀ w ∈ Kw, ConvexOn ℝ Kw (hw w) := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨hKw_conv, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    set q₁ := (toWeakSpace ℝ (X × Y)).symm z₁
    set q₂ := (toWeakSpace ℝ (X × Y)).symm z₂
    have hq_lin : (toWeakSpace ℝ (X × Y)).symm (a • z₁ + b • z₂) = a • q₁ + b • q₂ := by
      simp [q₁, q₂, map_add, map_smul]
    dsimp [hw, hn]; simp only [LinearEquiv.symm_apply_apply, hq_lin]
    have hB_le := hB_conv.2 (mem_univ q₁) (mem_univ q₂) ha hb hab
    have hF_c := (hF_conv p.1 hp.1).2 (mem_univ q₁.1) (mem_univ q₂.1) ha hb hab
    have hG_c := (hG_conv p.2 hp.2).2 (mem_univ q₁.2) (mem_univ q₂.2) ha hb hab
    dsimp only [q₁, q₂] at hB_le hF_c hG_c ⊢
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hB_le hF_c hG_c ⊢
    have hBp : (a + b) * B p.1 p.2 = B p.1 p.2 := by rw [hab, one_mul]
    linarith
  have hg_usc : ∀ z ∈ Kw, UpperSemicontinuousOn (fun w ↦ gw w z) Kw := by
    rintro _ ⟨q, hq, rfl⟩
    refine (upperSemicontinuousOn_toWeakSpace_iff_seq hKw_cpt (fun p ↦ gn p q)).mpr
      fun p_seq p hp hp_mem hlim ↦ ?_
    have hlimF : Tendsto (fun n ↦ toWeakSpace ℝ X (p_seq n).1) atTop (𝓝 (toWeakSpace ℝ X p.1)) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim) (f.comp (.fst ℝ X Y))
    have hlimG : Tendsto (fun n ↦ toWeakSpace ℝ Y (p_seq n).2) atTop (𝓝 (toWeakSpace ℝ Y p.2)) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun g ↦
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim) (g.comp (.snd ℝ X Y))
    have hB_epi : Convex ℝ {r : (X × Y) × ℝ | (B r.1.1 r.1.2 : EReal) ≤ (r.2 : EReal)} := by
      rintro ⟨x₁, t₁⟩ hx₁ ⟨x₂, t₂⟩ hx₂ a b ha hb hab
      have h1 := EReal.coe_le_coe_iff.mp hx₁
      have h2 := EReal.coe_le_coe_iff.mp hx₂
      exact EReal.coe_le_coe_iff.mpr <|
        (hB_conv.2 (mem_univ x₁) (mem_univ x₂) ha hb hab).trans (by
          simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; nlinarith)
    have hB_lsc_weak :=
      (lowerSemicontinuous_coe_of_lowerSemicontinuous hB_lsc
        ).isWeakSeqLowerSemicontinuous_of_convex_epigraph hB_epi
    have hB_weak : (B p.1 p.2 : EReal) ≤
        Filter.liminf (fun n ↦ (B (p_seq n).1 (p_seq n).2 : EReal)) atTop :=
      (TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hB_lsc_weak) hlim
    have h1 : Filter.limsup (fun n ↦ ((B q.1 q.2 - B (p_seq n).1 (p_seq n).2 : ℝ) : EReal)) atTop ≤
        ((B q.1 q.2 - B p.1 p.2 : ℝ) : EReal) := by
      have h1' := limsup_coe_add_le_of_le
        (limsup_const (B q.1 q.2 : EReal)).le (limsup_coe_neg_le_of_le_liminf hB_weak)
      simpa only [← sub_eq_add_neg] using h1'
    have h2 := hF_usc q.1 hq.1 (fun n ↦ (p_seq n).1) p.1 hp.1 (fun n ↦ (hp_mem n).1) hlimF
    have h3 := hG_usc q.2 hq.2 (fun n ↦ (p_seq n).2) p.2 hp.2 (fun n ↦ (hp_mem n).2) hlimG
    simpa only [gw, gn, LinearEquiv.symm_apply_apply] using
      limsup_coe_add_le_of_le (limsup_coe_add_le_of_le h1 h2) h3
  have hh_diag : ∀ w ∈ effectiveDom Φw ∩ Kw, 0 ≤ hw w w := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩⟩
    dsimp [hw, hn]; simp only [LinearEquiv.symm_apply_apply]
    linarith [hF_diag p.1 hp.1, hG_diag p.2 hp.2]
  have hw₀_mem : toWeakSpace ℝ (X × Y) (w₀, τ₀) ∈ effectiveDom Φw := by
    rw [mem_effectiveDom_iff]
    dsimp [Φw, Φn]
    simp only [LinearEquiv.symm_apply_apply]
    exact mem_effectiveDom_iff.mp hw₀_dom
  obtain ⟨_, ⟨hx₀_dom, ⟨⟨u₀, σ₀⟩, ⟨hu₀K, hσ₀Λ⟩, rfl⟩⟩, hx₀_eq⟩ := exists_mosco_equilibrium_repaired
    ((hK_ne.prod ⟨τ₀, hτ₀Λ⟩).image _) hKw_cpt hKw_conv
    ⟨⟨toWeakSpace ℝ (X × Y) (w₀, τ₀), hw₀_mem⟩, fun _ ↦ hφ_proper.2 _⟩
    hΦw_conv ((TauCeti.lowerSemicontinuous_iff_weakSpace_of_convex_epigraph hΦn_conv).mp
      (hφ_lsc.comp continuous_fst))
    ⟨toWeakSpace ℝ (X × Y) (w₀, τ₀), hw₀_mem, mem_image_of_mem _ ⟨hw₀K, hτ₀Λ⟩⟩
    hgh hh_conv hg_usc hh_diag
  have hu₀_bot : φ u₀ ≠ ⊥ := hφ_proper.2 u₀
  have hu₀_top : φ u₀ ≠ ⊤ := lt_top_iff_ne_top.mp <| by
    have hx₀_lt := mem_effectiveDom_iff.mp hx₀_dom
    dsimp [Φw, Φn] at hx₀_lt
    simpa only [LinearEquiv.symm_apply_apply] using hx₀_lt
  refine ⟨u₀, hu₀K, σ₀, hσ₀Λ, ?_⟩
  rw [isCoupledVHVISolution_iff_toReal (fun v _ ↦ hφ_proper.2 v)]
  refine ⟨hu₀K, hu₀_top, hσ₀Λ, fun v hvK hv_top ↦ ?_, fun μ hμΛ ↦ ?_⟩
  · have hstep : ∀ᶠ t : ℝ in 𝓝[>] 0,
        0 ≤ B v σ₀ - B u₀ σ₀ + (φ v).toReal - (φ u₀).toReal +
          gF u₀ (u₀ + t • (v - u₀)) / t := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      let wt : X := u₀ + t • (v - u₀)
      have hwt_eq : wt = (1 - t) • u₀ + t • v := by
        dsimp [wt]; rw [sub_smul, one_smul, smul_sub]; abel
      have hwtK : wt ∈ K := hwt_eq ▸ hK_conv hu₀K hvK (sub_nonneg.mpr ht.2.le) ht.1.le
        (sub_add_cancel 1 t)
      have hmos := hx₀_eq (toWeakSpace ℝ (X × Y) (wt, σ₀)) (mem_image_of_mem _ ⟨hwtK, hσ₀Λ⟩)
      have hφ_wt_le : φ wt ≤ (((1 - t) * (φ u₀).toReal + t * (φ v).toReal : ℝ) : EReal) :=
        hwt_eq ▸ le_coe_of_convex_epigraph hφ_conv hu₀_top hv_top (sub_nonneg.mpr ht.2.le)
          ht.1.le (sub_add_cancel 1 t)
      have hφ_wt_real : (φ wt).toReal ≤ (1 - t) * (φ u₀).toReal + t * (φ v).toReal := by
        simpa only [EReal.toReal_coe] using
          EReal.toReal_le_toReal hφ_wt_le (hφ_proper.2 wt) (EReal.coe_ne_top _)
      have hmos' : (0 : EReal) ≤ (gn (u₀, σ₀) (wt, σ₀) : EReal) + φ wt - φ u₀ := by
        simpa only [gw, Φw, Φn, LinearEquiv.symm_apply_apply] using hmos
      have hmos_real : 0 ≤ gn (u₀, σ₀) (wt, σ₀) + (φ wt).toReal - (φ u₀).toReal := by
        have h' := (le_coe_add_sub_ereal_iff_toReal hu₀_bot hu₀_top (hφ_proper.2 wt)).mp
          hmos' (ne_top_of_le_ne_top (EReal.coe_ne_top _) hφ_wt_le)
        linarith
      have hB_wt : B wt σ₀ - B u₀ σ₀ ≤ t * (B v σ₀ - B u₀ σ₀) := by
        have hbc := hB_conv.2 (mem_univ (u₀, σ₀)) (mem_univ (v, σ₀))
          (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
        have hpt : (1 - t) • (u₀, σ₀) + t • (v, σ₀) = (wt, σ₀) := by
          ext <;> simp [hwt_eq, ← add_smul, sub_add_cancel 1 t]
        rw [hpt] at hbc; simp only [smul_eq_mul] at hbc; linarith
      dsimp [gn] at hmos_real; rw [hG_zero σ₀ hσ₀Λ] at hmos_real
      change 0 ≤ B wt σ₀ - B u₀ σ₀ + gF u₀ wt + 0 + (φ wt).toReal - (φ u₀).toReal at hmos_real
      rw [← mul_le_mul_iff_right₀ ht.1, mul_zero, mul_add, mul_div_cancel₀ _ ht.1.ne']
      linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨t, ht1, ht2⟩ := (hstep.and (hF_dir u₀ hu₀K v hvK ε hε)).exists; linarith
  · have hstep : ∀ᶠ t : ℝ in 𝓝[>] 0,
        0 ≤ B u₀ μ - B u₀ σ₀ + gG σ₀ (σ₀ + t • (μ - σ₀)) / t := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      let μt : Y := σ₀ + t • (μ - σ₀)
      have hμt_eq : μt = (1 - t) • σ₀ + t • μ := by
        dsimp [μt]; rw [sub_smul, one_smul, smul_sub]; abel
      have hμtΛ : μt ∈ Λ := hμt_eq ▸ hΛ_conv hσ₀Λ hμΛ (sub_nonneg.mpr ht.2.le) ht.1.le
        (sub_add_cancel 1 t)
      have hmos := hx₀_eq (toWeakSpace ℝ (X × Y) (u₀, μt)) (mem_image_of_mem _ ⟨hu₀K, hμtΛ⟩)
      have hmos' : (0 : EReal) ≤ (gn (u₀, σ₀) (u₀, μt) : EReal) + φ u₀ - φ u₀ := by
        simpa only [gw, Φw, Φn, LinearEquiv.symm_apply_apply] using hmos
      have hmos_real : 0 ≤ gn (u₀, σ₀) (u₀, μt) := by
        have h' := (le_coe_add_sub_ereal_iff_toReal hu₀_bot hu₀_top hu₀_bot).mp hmos' hu₀_top
        linarith
      have hB_μt : B u₀ μt - B u₀ σ₀ ≤ t * (B u₀ μ - B u₀ σ₀) := by
        have hbc := hB_conv.2 (mem_univ (u₀, σ₀)) (mem_univ (u₀, μ))
          (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
        have hpt : (1 - t) • (u₀, σ₀) + t • (u₀, μ) = (u₀, μt) := by
          ext <;> simp [hμt_eq, ← add_smul, sub_add_cancel 1 t]
        rw [hpt] at hbc; simp only [smul_eq_mul] at hbc; linarith
      dsimp [gn] at hmos_real; rw [hF_zero u₀ hu₀K] at hmos_real
      change 0 ≤ B u₀ μt - B u₀ σ₀ + 0 + gG σ₀ μt at hmos_real
      rw [← mul_le_mul_iff_right₀ ht.1, mul_zero, mul_add, mul_div_cancel₀ _ ht.1.ne']
      linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨t, ht1, ht2⟩ := (hstep.and (hG_dir σ₀ hσ₀Λ μ hμΛ ε hε)).exists; linarith

private lemma exists_separableF_of_condHF {X Z₁ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁]
    {K : Set X} (hK_bdd : Bornology.IsBounded K) {γ₁ : X →L[ℝ] Z₁} (hγ₁ : IsCompactOperator γ₁)
    {J : Z₁ → ℝ} (hJ : LocallyLipschitz J) {F : X → StrongDual ℝ X}
    (hF : CondHF1 F ∨ CondHF2 F ∨ CondHF3 γ₁ J F) :
    ∃ gF hF : X → X → ℝ,
      (∀ u ∈ K, ∀ v ∈ K, hF u v ≤ gF u v) ∧ (∀ u ∈ K, 0 ≤ hF u u) ∧
      (∀ u ∈ K, ConvexOn ℝ Set.univ (hF u)) ∧
      (∀ v ∈ K, ∀ (u_seq : ℕ → X) (u : X), u ∈ K → (∀ n, u_seq n ∈ K) →
        Tendsto (fun n ↦ toWeakSpace ℝ X (u_seq n)) atTop (𝓝 (toWeakSpace ℝ X u)) →
        Filter.limsup (fun n ↦ (gF (u_seq n) v : EReal)) atTop ≤ (gF u v : EReal)) ∧
      (∀ u ∈ K, gF u u = 0) ∧
      (∀ u ∈ K, ∀ v ∈ K, ∀ ε > 0, ∀ᶠ t : ℝ in 𝓝[>] 0,
        gF u (u + t • (v - u)) / t <
          clarkeDirDeriv J (γ₁ u) (γ₁ (v - u)) - F u (v - u) + ε) := by
  have hγ_tend : ∀ {u_seq : ℕ → X} {u : X}, u ∈ K → (∀ n, u_seq n ∈ K) →
      Tendsto (fun n ↦ toWeakSpace ℝ X (u_seq n)) atTop (𝓝 (toWeakSpace ℝ X u)) →
      Tendsto (fun n ↦ γ₁ (u_seq n)) atTop (𝓝 (γ₁ u)) := by
    intro u_seq u hu huK hlim
    have hlimW : Tendsto (fun n ↦ toWeakSpace ℝ X (u_seq n)) atTop
        (𝓝[toWeakSpace ℝ X '' K] (toWeakSpace ℝ X u)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun n ↦ mem_image_of_mem _ (huK n)⟩
    have hcomp := ((continuousOn_comp_toWeakSpace_symm_of_isCompactOperator hγ₁ hK_bdd) _
      (mem_image_of_mem _ hu)).tendsto.comp hlimW
    simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using hcomp
  rcases hF with hF1 | hF2 | hF3
  · rw [condHF1_iff] at hF1
    refine ⟨fun u v ↦ clarkeDirDeriv J (γ₁ u) (γ₁ (v - u)) - F u (v - u),
      fun u v ↦ clarkeDirDeriv J (γ₁ u) (γ₁ (v - u)) - F u (v - u),
      fun _ _ _ _ ↦ le_rfl, fun u _ ↦ by simp [clarkeDirDeriv_zero_right],
      fun u _ ↦ ?_,
      fun v _ u_seq u hu huK hlim ↦ ?_, fun u _ ↦ by simp [clarkeDirDeriv_zero_right],
      fun u _ v _ ε hε ↦ ?_⟩
    · simpa using convexOn_hAux hJ (γ := γ₁) (A := F) (β := fun _ ↦ 0)
        (concaveOn_const 0 convex_univ) zero_le_one u
    · have hg := hγ_tend hu huK hlim
      have hg_sub : Tendsto (fun n ↦ γ₁ (v - u_seq n)) atTop (𝓝 (γ₁ (v - u))) := by
        simpa only [map_sub] using tendsto_const_nhds.sub hg
      simpa only [sub_eq_add_neg] using limsup_coe_add_le_of_le
        (limsup_clarkeDirDeriv_seq_le hJ hg hg_sub)
        (limsup_coe_neg_le_of_le_liminf (hF1 v u_seq u hlim))
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hsub : u + t • (v - u) - u = t • (v - u) := by abel
      rw [hsub, map_smul, clarkeDirDeriv_smul_pos_of_locallyLipschitz hJ _ _ ht,
        map_smul, smul_eq_mul, ← mul_sub, mul_div_cancel_left₀ _ ht.ne']; linarith
  · rcases condHF2_iff.mp hF2 with ⟨hF_hemi, βF, hβF_conc, hβF_zero, hF_diss⟩
    refine ⟨fun u v ↦ clarkeDirDeriv J (γ₁ u) (γ₁ (v - u)) - F v (v - u),
      fun u v ↦ clarkeDirDeriv J (γ₁ u) (γ₁ (v - u)) - F u (v - u) - βF (v - u),
      fun u _ v _ ↦ by
        have hd := isSingleRelaxedDissipative_iff.mp hF_diss u v
        rw [sub_apply] at hd; linarith,
      fun u _ ↦ by simp [clarkeDirDeriv_zero_right]; linarith,
      fun u _ ↦ by simpa using convexOn_hAux hJ hβF_conc zero_le_one u,
      fun v _ u_seq u hu huK hlim ↦ ?_, fun u _ ↦ by simp [clarkeDirDeriv_zero_right],
      fun u _ v _ ε hε ↦ ?_⟩
    · have hg := hγ_tend hu huK hlim
      have hg_sub : Tendsto (fun n ↦ γ₁ (v - u_seq n)) atTop (𝓝 (γ₁ (v - u))) := by
        simpa only [map_sub] using tendsto_const_nhds.sub hg
      simpa only [sub_eq_add_neg] using limsup_coe_add_le_of_le
        (limsup_clarkeDirDeriv_seq_le hJ hg hg_sub) (limsup_neg_dual_sub_seq_le hlim (F v))
    · have hF_lt : ∀ᶠ t : ℝ in 𝓝[>] 0, F u (v - u) - ε < F (u + t • (v - u)) (v - u) :=
        (isHemicontinuousOp_iff.mp hF_hemi u v (v - u)).eventually (Ioi_mem_nhds (by linarith))
      filter_upwards [self_mem_nhdsWithin, hF_lt] with t (ht : 0 < t) hFt
      have hsub : u + t • (v - u) - u = t • (v - u) := by abel
      rw [hsub, map_smul, clarkeDirDeriv_smul_pos_of_locallyLipschitz hJ _ _ ht,
        map_smul, smul_eq_mul, ← mul_sub, mul_div_cancel_left₀ _ ht.ne']; linarith
  · rcases condHF3_iff.mp hF3 with ⟨hF_hemi, βT, hβT_conc, hβT_zero, hT_diss⟩
    refine ⟨fun u v ↦ clarkeDirDeriv J (γ₁ v) (γ₁ (v - u)) - F v (v - u),
      fun u v ↦ clarkeDirDeriv J (γ₁ u) (γ₁ (v - u)) - F u (v - u) - βT (v - u),
      fun u _ v _ ↦ ?_, fun u _ ↦ by simp [clarkeDirDeriv_zero_right]; linarith,
      fun u _ ↦ by simpa using convexOn_hAux hJ hβT_conc zero_le_one u,
      fun v _ u_seq u hu huK hlim ↦ ?_, fun u _ ↦ by simp [clarkeDirDeriv_zero_right],
      fun u _ v _ ε hε ↦ ?_⟩
    · obtain ⟨ξu, hξu, hξu_eq⟩ := exists_mem_clarkeSubdiff_apply_eq_of_locallyLipschitz hJ
        (γ₁ u) (γ₁ (v - u))
      obtain ⟨ξv, hξv, hξv_eq⟩ := exists_mem_clarkeSubdiff_apply_eq_of_locallyLipschitz hJ
        (γ₁ v) (γ₁ (v - u))
      have hd := (isRelaxedDissipative_iff.mp hT_diss) (x := u) (y := v) ⟨ξu, hξu, rfl⟩
        ⟨ξv, hξv, rfl⟩
      simp only [sub_apply, ContinuousLinearMap.comp_apply] at hd; linarith
    · have hg_sub : Tendsto (fun n ↦ γ₁ (v - u_seq n)) atTop (𝓝 (γ₁ (v - u))) := by
        simpa only [map_sub] using tendsto_const_nhds.sub (hγ_tend hu huK hlim)
      simpa only [sub_eq_add_neg] using limsup_coe_add_le_of_le
        (limsup_clarkeDirDeriv_seq_le hJ tendsto_const_nhds hg_sub)
        (limsup_neg_dual_sub_seq_le hlim (F v))
    · have hcont : Tendsto (fun t : ℝ ↦ (γ₁ (u + t • (v - u)), γ₁ (v - u))) (𝓝[>] 0)
          (𝓝 (γ₁ u, γ₁ (v - u))) := by
        refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
        have hc : Continuous (fun t : ℝ ↦ γ₁ (u + t • (v - u))) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hJ_lt : ∀ᶠ t : ℝ in 𝓝[>] 0,
          clarkeDirDeriv J (γ₁ (u + t • (v - u))) (γ₁ (v - u)) <
            clarkeDirDeriv J (γ₁ u) (γ₁ (v - u)) + ε / 2 :=
        hcont.eventually ((upperSemicontinuous_clarkeDirDeriv_of_locallyLipschitz hJ)
          (γ₁ u, γ₁ (v - u)) _ (by linarith))
      have hF_lt : ∀ᶠ t : ℝ in 𝓝[>] 0, F u (v - u) - ε / 2 < F (u + t • (v - u)) (v - u) :=
        (isHemicontinuousOp_iff.mp hF_hemi u v (v - u)).eventually (Ioi_mem_nhds (by linarith))
      filter_upwards [self_mem_nhdsWithin, hJ_lt, hF_lt] with t (ht : 0 < t) hJt hFt
      have hsub : u + t • (v - u) - u = t • (v - u) := by abel
      rw [hsub, map_smul, clarkeDirDeriv_smul_pos_of_locallyLipschitz hJ _ _ ht,
        map_smul, smul_eq_mul, ← mul_sub, mul_div_cancel_left₀ _ ht.ne']; linarith

private lemma exists_separableG_of_condHG {Y Z₂ : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    {Λ : Set Y} (hΛ_bdd : Bornology.IsBounded Λ) {γ₂ : Y →L[ℝ] Z₂} (hγ₂ : IsCompactOperator γ₂)
    {L : Z₂ → ℝ} (hL : LocallyLipschitz L) {H : Y → ℝ}
    (hH_pos : ∀ σ : Y, 0 < H σ)
    (hH_cont : Continuous (fun w : WeakSpace ℝ Y ↦ H ((toWeakSpace ℝ Y).symm w)))
    {G : Y → StrongDual ℝ Y} (hG : CondHG1 G ∨ CondHG2 G ∨ CondHG3 γ₂ L H G) :
    ∃ gG hG : Y → Y → ℝ,
      (∀ σ ∈ Λ, ∀ μ ∈ Λ, hG σ μ ≤ gG σ μ) ∧ (∀ σ ∈ Λ, 0 ≤ hG σ σ) ∧
      (∀ σ ∈ Λ, ConvexOn ℝ Set.univ (hG σ)) ∧
      (∀ μ ∈ Λ, ∀ (σ_seq : ℕ → Y) (σ : Y), σ ∈ Λ → (∀ n, σ_seq n ∈ Λ) →
        Tendsto (fun n ↦ toWeakSpace ℝ Y (σ_seq n)) atTop (𝓝 (toWeakSpace ℝ Y σ)) →
        Filter.limsup (fun n ↦ (gG (σ_seq n) μ : EReal)) atTop ≤ (gG σ μ : EReal)) ∧
      (∀ σ ∈ Λ, gG σ σ = 0) ∧
      (∀ σ ∈ Λ, ∀ μ ∈ Λ, ∀ ε > 0, ∀ᶠ t : ℝ in 𝓝[>] 0,
        gG σ (σ + t • (μ - σ)) / t <
          H σ * clarkeDirDeriv L (γ₂ σ) (γ₂ (μ - σ)) - G σ (μ - σ) + ε) := by
  have hγ_tend : ∀ {σ_seq : ℕ → Y} {σ : Y}, σ ∈ Λ → (∀ n, σ_seq n ∈ Λ) →
      Tendsto (fun n ↦ toWeakSpace ℝ Y (σ_seq n)) atTop (𝓝 (toWeakSpace ℝ Y σ)) →
      Tendsto (fun n ↦ γ₂ (σ_seq n)) atTop (𝓝 (γ₂ σ)) := by
    intro σ_seq σ hσ hσΛ hlim
    have hlimW : Tendsto (fun n ↦ toWeakSpace ℝ Y (σ_seq n)) atTop
        (𝓝[toWeakSpace ℝ Y '' Λ] (toWeakSpace ℝ Y σ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun n ↦ mem_image_of_mem _ (hσΛ n)⟩
    have hcomp := ((continuousOn_comp_toWeakSpace_symm_of_isCompactOperator hγ₂ hΛ_bdd) _
      (mem_image_of_mem _ hσ)).tendsto.comp hlimW
    simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using hcomp
  have hH_tend : ∀ {σ_seq : ℕ → Y} {σ : Y},
      Tendsto (fun n ↦ toWeakSpace ℝ Y (σ_seq n)) atTop (𝓝 (toWeakSpace ℝ Y σ)) →
      Tendsto (fun n ↦ H (σ_seq n)) atTop (𝓝 (H σ)) := fun {σ_seq σ} hlim ↦ by
    have hcomp := (hH_cont.tendsto (toWeakSpace ℝ Y σ)).comp hlim
    simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using hcomp
  rcases hG with hG1 | hG2 | hG3
  · rw [condHG1_iff] at hG1
    refine ⟨fun σ μ ↦ H σ * clarkeDirDeriv L (γ₂ σ) (γ₂ (μ - σ)) - G σ (μ - σ),
      fun σ μ ↦ H σ * clarkeDirDeriv L (γ₂ σ) (γ₂ (μ - σ)) - G σ (μ - σ),
      fun _ _ _ _ ↦ le_rfl, fun σ _ ↦ by simp [clarkeDirDeriv_zero_right],
      fun σ _ ↦ ?_,
      fun μ _ σ_seq σ hσ hσΛ hlim ↦ ?_, fun σ _ ↦ by simp [clarkeDirDeriv_zero_right],
      fun σ _ μ _ ε hε ↦ ?_⟩
    · simpa using convexOn_hAux hL (γ := γ₂) (A := G) (β := fun _ ↦ 0)
        (concaveOn_const 0 convex_univ) (hH_pos σ).le σ
    · have hg := hγ_tend hσ hσΛ hlim
      have hg_sub : Tendsto (fun n ↦ γ₂ (μ - σ_seq n)) atTop (𝓝 (γ₂ (μ - σ))) := by
        simpa only [map_sub] using tendsto_const_nhds.sub hg
      have hHL : Filter.limsup (fun n ↦
          (H (σ_seq n) * clarkeDirDeriv L (γ₂ (σ_seq n)) (γ₂ (μ - σ_seq n)) : EReal)) atTop ≤
          (H σ * clarkeDirDeriv L (γ₂ σ) (γ₂ (μ - σ)) : EReal) :=
        limsup_coe_le_of_forall_pos fun ε hε ↦
          (eventually_mul_clarkeDirDeriv_lt hL (hH_pos σ) (hH_tend hlim) hg hg_sub ε hε).mono
            fun _ h ↦ h.le
      simpa only [sub_eq_add_neg] using limsup_coe_add_le_of_le hHL
        (limsup_coe_neg_le_of_le_liminf (hG1 μ σ_seq σ hlim))
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hsub : σ + t • (μ - σ) - σ = t • (μ - σ) := by abel
      rw [hsub, map_smul, clarkeDirDeriv_smul_pos_of_locallyLipschitz hL _ _ ht,
        map_smul, smul_eq_mul, ← mul_left_comm, ← mul_sub, mul_div_cancel_left₀ _ ht.ne']; linarith
  · rcases condHG2_iff.mp hG2 with ⟨hG_hemi, βG, hβG_conc, hβG_zero, hG_diss⟩
    refine ⟨fun σ μ ↦ H σ * clarkeDirDeriv L (γ₂ σ) (γ₂ (μ - σ)) - G μ (μ - σ),
      fun σ μ ↦ H σ * clarkeDirDeriv L (γ₂ σ) (γ₂ (μ - σ)) - G σ (μ - σ) - βG (μ - σ),
      fun σ _ μ _ ↦ by
        have hd := isSingleRelaxedDissipative_iff.mp hG_diss σ μ
        rw [sub_apply] at hd; linarith,
      fun σ _ ↦ by simp [clarkeDirDeriv_zero_right]; linarith,
      fun σ _ ↦ by simpa using convexOn_hAux hL hβG_conc (hH_pos σ).le σ,
      fun μ _ σ_seq σ hσ hσΛ hlim ↦ ?_, fun σ _ ↦ by simp [clarkeDirDeriv_zero_right],
      fun σ _ μ _ ε hε ↦ ?_⟩
    · have hg := hγ_tend hσ hσΛ hlim
      have hg_sub : Tendsto (fun n ↦ γ₂ (μ - σ_seq n)) atTop (𝓝 (γ₂ (μ - σ))) := by
        simpa only [map_sub] using tendsto_const_nhds.sub hg
      have hHL : Filter.limsup (fun n ↦
          (H (σ_seq n) * clarkeDirDeriv L (γ₂ (σ_seq n)) (γ₂ (μ - σ_seq n)) : EReal)) atTop ≤
          (H σ * clarkeDirDeriv L (γ₂ σ) (γ₂ (μ - σ)) : EReal) :=
        limsup_coe_le_of_forall_pos fun ε hε ↦
          (eventually_mul_clarkeDirDeriv_lt hL (hH_pos σ) (hH_tend hlim) hg hg_sub ε hε).mono
            fun _ h ↦ h.le
      simpa only [sub_eq_add_neg] using limsup_coe_add_le_of_le hHL
        (limsup_neg_dual_sub_seq_le hlim (G μ))
    · have hG_lt : ∀ᶠ t : ℝ in 𝓝[>] 0, G σ (μ - σ) - ε < G (σ + t • (μ - σ)) (μ - σ) :=
        (isHemicontinuousOp_iff.mp hG_hemi σ μ (μ - σ)).eventually (Ioi_mem_nhds (by linarith))
      filter_upwards [self_mem_nhdsWithin, hG_lt] with t (ht : 0 < t) hGt
      have hsub : σ + t • (μ - σ) - σ = t • (μ - σ) := by abel
      rw [hsub, map_smul, clarkeDirDeriv_smul_pos_of_locallyLipschitz hL _ _ ht,
        map_smul, smul_eq_mul, ← mul_left_comm, ← mul_sub, mul_div_cancel_left₀ _ ht.ne']; linarith
  · rcases condHG3_iff.mp hG3 with ⟨hG_hemi, βS, hβS_conc, hβS_zero, hS_diss⟩
    refine ⟨fun σ μ ↦ H μ * clarkeDirDeriv L (γ₂ μ) (γ₂ (μ - σ)) - G μ (μ - σ),
      fun σ μ ↦ H σ * clarkeDirDeriv L (γ₂ σ) (γ₂ (μ - σ)) - G σ (μ - σ) - βS (μ - σ),
      fun σ _ μ _ ↦ ?_, fun σ _ ↦ by simp [clarkeDirDeriv_zero_right]; linarith,
      fun σ _ ↦ by simpa using convexOn_hAux hL hβS_conc (hH_pos σ).le σ,
      fun μ _ σ_seq σ hσ hσΛ hlim ↦ ?_, fun σ _ ↦ by simp [clarkeDirDeriv_zero_right],
      fun σ _ μ _ ε hε ↦ ?_⟩
    · obtain ⟨ξσ, hξσ, hξσ_eq⟩ := exists_mem_clarkeSubdiff_apply_eq_of_locallyLipschitz hL
        (γ₂ σ) (γ₂ (μ - σ))
      obtain ⟨ξμ, hξμ, hξμ_eq⟩ := exists_mem_clarkeSubdiff_apply_eq_of_locallyLipschitz hL
        (γ₂ μ) (γ₂ (μ - σ))
      have hd := (isRelaxedDissipative_iff.mp hS_diss) (x := σ) (y := μ) ⟨ξσ, hξσ, rfl⟩
        ⟨ξμ, hξμ, rfl⟩
      simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul] at hd
      dsimp only
      rw [← hξσ_eq, ← hξμ_eq]
      linarith
    · have hg_sub : Tendsto (fun n ↦ γ₂ (μ - σ_seq n)) atTop (𝓝 (γ₂ (μ - σ))) := by
        simpa only [map_sub] using tendsto_const_nhds.sub (hγ_tend hσ hσΛ hlim)
      have hL_lim := limsup_clarkeDirDeriv_seq_le hL (tendsto_const_nhds (x := γ₂ μ)) hg_sub
      have hHL : Filter.limsup (fun n ↦
          (H μ * clarkeDirDeriv L (γ₂ μ) (γ₂ (μ - σ_seq n)) : EReal)) atTop ≤
          (H μ * clarkeDirDeriv L (γ₂ μ) (γ₂ (μ - σ)) : EReal) := by
        refine limsup_coe_le_of_forall_pos fun ε hε ↦ ?_
        have hlt : ∀ᶠ n in atTop, (clarkeDirDeriv L (γ₂ μ) (γ₂ (μ - σ_seq n)) : EReal) <
            ((clarkeDirDeriv L (γ₂ μ) (γ₂ (μ - σ)) + ε / H μ : ℝ) : EReal) :=
          Filter.eventually_lt_of_limsup_lt (hL_lim.trans_lt
            (EReal.coe_lt_coe_iff.mpr (by linarith [div_pos hε (hH_pos μ)]))) (by isBoundedDefault)
        refine hlt.mono fun n hn ↦ ?_
        have hn' := EReal.coe_lt_coe_iff.mp hn
        nlinarith [hH_pos μ, show H μ * (ε / H μ) = ε by field_simp [(hH_pos μ).ne']]
      simpa only [sub_eq_add_neg] using limsup_coe_add_le_of_le hHL
        (limsup_neg_dual_sub_seq_le hlim (G μ))
    · have hσ_t : Tendsto (fun t : ℝ ↦ σ + t • (μ - σ)) (𝓝[>] 0) (𝓝 σ) := by
        have hc : Continuous (fun t : ℝ ↦ σ + t • (μ - σ)) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hHt : Tendsto (fun t : ℝ ↦ H (σ + t • (μ - σ))) (𝓝[>] 0) (𝓝 (H σ)) := by
        have hw : Tendsto (fun t : ℝ ↦ toWeakSpace ℝ Y (σ + t • (μ - σ))) (𝓝[>] 0)
            (𝓝 (toWeakSpace ℝ Y σ)) :=
          ((toWeakSpaceCLM ℝ Y).continuous.tendsto σ).comp hσ_t
        have hcomp := (hH_cont.tendsto (toWeakSpace ℝ Y σ)).comp hw
        simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using hcomp
      have hHL_lt := eventually_mul_clarkeDirDeriv_lt hL (hH_pos σ) hHt
        ((γ₂.continuous.tendsto σ).comp hσ_t) (tendsto_const_nhds (x := γ₂ (μ - σ)))
        (ε / 2) (by linarith)
      have hG_lt : ∀ᶠ t : ℝ in 𝓝[>] 0, G σ (μ - σ) - ε / 2 < G (σ + t • (μ - σ)) (μ - σ) :=
        (isHemicontinuousOp_iff.mp hG_hemi σ μ (μ - σ)).eventually (Ioi_mem_nhds (by linarith))
      filter_upwards [self_mem_nhdsWithin, hHL_lt, hG_lt] with t (ht : 0 < t) hHLt hGt
      have hsub : σ + t • (μ - σ) - σ = t • (μ - σ) := by abel
      rw [hsub, map_smul, clarkeDirDeriv_smul_pos_of_locallyLipschitz hL _ _ ht,
        map_smul, smul_eq_mul, ← mul_left_comm, ← mul_sub, mul_div_cancel_left₀ _ ht.ne']; linarith

/-- Existence of solutions on bounded closed convex subsets under `(H_0)`, `(H_B)`, `(H_F^1)`,
and `(H_G^1)`. -/
theorem exists_coupledVHVI_bounded_case1 {X Y Z₁ Z₂ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    (hX : Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hY : Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {K : Set X} {Λ : Set Y}
    (hK_ne : K.Nonempty) (hK_bdd : Bornology.IsBounded K) (hK_cl : IsClosed K)
    (hK_conv : Convex ℝ K)
    (hΛ_ne : Λ.Nonempty) (hΛ_bdd : Bornology.IsBounded Λ) (hΛ_cl : IsClosed Λ)
    (hΛ_conv : Convex ℝ Λ)
    {B : X → Y → ℝ} {φ : X → EReal} {γ₁ : X →L[ℝ] Z₁} {γ₂ : Y →L[ℝ] Z₂}
    {J : Z₁ → ℝ} {L : Z₂ → ℝ} {H : Y → ℝ} {F : X → StrongDual ℝ X} {G : Y → StrongDual ℝ Y}
    (hH0 : CondH0 K φ γ₁ γ₂ J L H) (hB : CondHB B) (hF : CondHF1 F) (hG : CondHG1 G) :
    ∃ u ∈ K, ∃ σ ∈ Λ, IsCoupledVHVISolution K Λ B φ γ₁ γ₂ J L H F G u σ := by
  rcases condH0_iff.mp hH0 with ⟨_, _, _, _, hJ, hL, hγ₁, hγ₂, _, _, hH_pos, hH_cont⟩
  obtain ⟨_, _, hF1, hF2, hF3, hF4, hF5, hF6⟩ :=
    exists_separableF_of_condHF hK_bdd hγ₁ hJ (Or.inl hF)
  obtain ⟨_, _, hG1, hG2, hG3, hG4, hG5, hG6⟩ :=
    exists_separableG_of_condHG hΛ_bdd hγ₂ hL (fun σ ↦ (hH_pos σ).1) hH_cont (Or.inl hG)
  exact exists_coupledVHVI_of_separable hX hY hK_ne hK_bdd hK_cl hK_conv hΛ_ne hΛ_bdd hΛ_cl
    hΛ_conv hH0 hB hF1 hF2 hF3 hF4 hF5 hF6 hG1 hG2 hG3 hG4 hG5 hG6

/-- Existence of solutions on bounded closed convex subsets for all nine combinations
`(H_F^j)`, `(H_G^k)` with $j, k \in \{1, 2, 3\}$. -/
theorem exists_coupledVHVI_bounded {X Y Z₁ Z₂ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    (hX : Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hY : Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {K : Set X} {Λ : Set Y}
    (hK_ne : K.Nonempty) (hK_bdd : Bornology.IsBounded K) (hK_cl : IsClosed K)
    (hK_conv : Convex ℝ K)
    (hΛ_ne : Λ.Nonempty) (hΛ_bdd : Bornology.IsBounded Λ) (hΛ_cl : IsClosed Λ)
    (hΛ_conv : Convex ℝ Λ)
    {B : X → Y → ℝ} {φ : X → EReal} {γ₁ : X →L[ℝ] Z₁} {γ₂ : Y →L[ℝ] Z₂}
    {J : Z₁ → ℝ} {L : Z₂ → ℝ} {H : Y → ℝ} {F : X → StrongDual ℝ X} {G : Y → StrongDual ℝ Y}
    (hH0 : CondH0 K φ γ₁ γ₂ J L H) (hB : CondHB B)
    (hF : CondHF1 F ∨ CondHF2 F ∨ CondHF3 γ₁ J F)
    (hG : CondHG1 G ∨ CondHG2 G ∨ CondHG3 γ₂ L H G) :
    ∃ u ∈ K, ∃ σ ∈ Λ, IsCoupledVHVISolution K Λ B φ γ₁ γ₂ J L H F G u σ := by
  rcases condH0_iff.mp hH0 with ⟨_, _, _, _, hJ, hL, hγ₁, hγ₂, _, _, hH_pos, hH_cont⟩
  obtain ⟨_, _, hF1, hF2, hF3, hF4, hF5, hF6⟩ :=
    exists_separableF_of_condHF hK_bdd hγ₁ hJ hF
  obtain ⟨_, _, hG1, hG2, hG3, hG4, hG5, hG6⟩ :=
    exists_separableG_of_condHG hΛ_bdd hγ₂ hL (fun σ ↦ (hH_pos σ).1) hH_cont hG
  exact exists_coupledVHVI_of_separable hX hY hK_ne hK_bdd hK_cl hK_conv hΛ_ne hΛ_bdd hΛ_cl
    hΛ_conv hH0 hB hF1 hF2 hF3 hF4 hF5 hF6 hG1 hG2 hG3 hG4 hG5 hG6

end BoundedExistence

section UnboundedExistence

private lemma exists_affine_norm_le_of_proper_convex_lsc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → EReal}
    (hφ_proper : IsProperExtended φ) (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuous φ) :
    ∃ (α β : ℝ), 0 ≤ α ∧ 0 ≤ β ∧ ∀ u : E, ((-α * ‖u‖ - β : ℝ) : EReal) ≤ φ u := by
  obtain ⟨u₀, hu₀⟩ := hφ_proper.1
  have hu₀_top : φ u₀ ≠ ⊤ := lt_top_iff_ne_top.mp (mem_effectiveDom_iff.mp hu₀)
  have hu₀_bot : φ u₀ ≠ ⊥ := hφ_proper.2 u₀
  have hlt : (((φ u₀).toReal - 1 : ℝ) : EReal) < φ u₀ := by
    rw [← EReal.coe_toReal hu₀_top hu₀_bot]
    exact EReal.coe_lt_coe_iff.mpr (sub_one_lt _)
  obtain ⟨ℓ, c, haff⟩ := TauCeti.exists_affine_le_of_lt hφ_conv hφ_lsc hφ_proper.2 hlt
  refine ⟨‖ℓ‖, |c|, norm_nonneg ℓ, abs_nonneg c, fun u ↦ ?_⟩
  have h1 : -ℓ u ≤ ‖ℓ‖ * ‖u‖ := (neg_le_abs (ℓ u)).trans (ℓ.le_opNorm u)
  have h2 : -c ≤ |c| := neg_le_abs c
  exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans (haff.1 u)

/-- Existence of solutions to the coupled variational-hemivariational inequality system on
bounded or unbounded closed convex constraint sets in reflexive Banach spaces under `(C)` and
`(H_0')`. -/
theorem exists_coupledVHVI {X Y Z₁ Z₂ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    (hX : Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hY : Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {K : Set X} {Λ : Set Y}
    (hK_ne : K.Nonempty) (hK_cl : IsClosed K) (hK_conv : Convex ℝ K)
    (hΛ_ne : Λ.Nonempty) (hΛ_cl : IsClosed Λ) (hΛ_conv : Convex ℝ Λ)
    {B : X → Y → ℝ} {φ : X → EReal} {γ₁ : X →L[ℝ] Z₁} {γ₂ : Y →L[ℝ] Z₂}
    {J : Z₁ → ℝ} {L : Z₂ → ℝ} {H : Y → ℝ} {F : X → StrongDual ℝ X} {G : Y → StrongDual ℝ Y}
    (h_bdd_or_C : (Bornology.IsBounded K ∧ Bornology.IsBounded Λ) ∨ CondC K Λ B φ F G)
    (hH0' : CondH0' K φ γ₁ γ₂ J L H) (hB : CondHB B)
    (hF : CondHF1 F ∨ CondHF2 F ∨ CondHF3 γ₁ J F)
    (hG : CondHG1 G ∨ CondHG2 G ∨ CondHG3 γ₂ L H G) :
    ∃ u ∈ K, ∃ σ ∈ Λ, IsCoupledVHVISolution K Λ B φ γ₁ γ₂ J L H F G u σ := by
  rcases h_bdd_or_C with ⟨hK_bdd, hΛ_bdd⟩ | hC
  · exact exists_coupledVHVI_bounded hX hY hK_ne hK_bdd hK_cl hK_conv hΛ_ne hΛ_bdd hΛ_cl
      hΛ_conv hH0'.toCondH0 hB hF hG
  · rcases condC_iff.mp hC with ⟨w₀, ⟨hw₀_dom, hw₀K⟩, τ₀, hτ₀Λ, hcoerc⟩
    rcases condH0'_iff.mp hH0' with
      ⟨hφ_proper, hφ_conv, hφ_lsc, _, ⟨αJ, hαJ, hJ⟩, ⟨αL, hαL, hL⟩, hγ₁, hγ₂,
        mH, hmH, hH_pos, hH_cont⟩
    rcases condHB_iff.mp hB with ⟨hB_conv, _⟩
    have hw₀_top : φ w₀ ≠ ⊤ := lt_top_iff_ne_top.mp (mem_effectiveDom_iff.mp hw₀_dom)
    obtain ⟨αφ, βφ, hαφ, hβφ, hφ_aff⟩ :=
      exists_affine_norm_le_of_proper_convex_lsc hφ_proper hφ_conv hφ_lsc
    let M : ℝ := αφ + αJ * ‖γ₁‖ + αL * mH * ‖γ₂‖ + 1
    obtain ⟨R, hR_pos, hR_coerc⟩ := hcoerc M
    let B₀ : ℝ :=
      |(φ w₀).toReal| + βφ + αJ * ‖γ₁‖ * ‖w₀‖ + αL * mH * ‖γ₂‖ * ‖τ₀‖ + ‖w₀‖ + ‖τ₀‖ + 1
    let r : ℝ := max (max (R + ‖w₀‖ + ‖τ₀‖) B₀) 1
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let Kr : Set X := K ∩ Metric.closedBall w₀ r
    let Λr : Set Y := Λ ∩ Metric.closedBall τ₀ r
    have hw₀Kr : w₀ ∈ Kr := ⟨hw₀K, Metric.mem_closedBall_self hr_pos.le⟩
    have hτ₀Λr : τ₀ ∈ Λr := ⟨hτ₀Λ, Metric.mem_closedBall_self hr_pos.le⟩
    have hH0r : CondH0 Kr φ γ₁ γ₂ J L H := by
      rcases condH0_iff.mp hH0'.toCondH0 with ⟨h1, h2, h3, _, h5, h6, h7, h8, h9⟩
      exact condH0_iff.mpr ⟨h1, h2, h3, ⟨w₀, hw₀_dom, hw₀Kr⟩, h5, h6, h7, h8, h9⟩
    obtain ⟨ur, ⟨hurK, hur_ball⟩, σr, ⟨hσrΛ, hσr_ball⟩, hsol_r⟩ := exists_coupledVHVI_bounded
      hX hY ⟨w₀, hw₀Kr⟩ (Metric.isBounded_closedBall.subset Set.inter_subset_right)
      (hK_cl.inter Metric.isClosed_closedBall) (hK_conv.inter (convex_closedBall w₀ r))
      ⟨τ₀, hτ₀Λr⟩ (Metric.isBounded_closedBall.subset Set.inter_subset_right)
      (hΛ_cl.inter Metric.isClosed_closedBall) (hΛ_conv.inter (convex_closedBall τ₀ r))
      hH0r hB hF hG
    rcases (isCoupledVHVISolution_iff_toReal (fun v _ ↦ hφ_proper.2 v)).mp hsol_r with
      ⟨_, hur_top, _, hvar1, hvar2⟩
    have hur_bot : φ ur ≠ ⊥ := hφ_proper.2 ur
    have hur_dom : ur ∈ effectiveDom φ :=
      mem_effectiveDom_iff.mpr (lt_top_iff_ne_top.mpr hur_top)
    have hint : ‖ur - w₀‖ < r ∧ ‖σr - τ₀‖ < r := by
      by_contra hnot
      have hge : r ≤ ‖ur - w₀‖ ∨ r ≤ ‖σr - τ₀‖ := by
        push Not at hnot
        by_cases h1 : r ≤ ‖ur - w₀‖
        · exact Or.inl h1
        · exact Or.inr (hnot (lt_of_not_ge h1))
      let S : ℝ := √(‖ur‖ ^ 2 + ‖σr‖ ^ 2)
      have hur_S : ‖ur‖ ≤ S := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
      have hσr_S : ‖σr‖ ≤ S := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
      have hr_S : r ≤ S + ‖w₀‖ + ‖τ₀‖ := by
        rcases hge with h1 | h2
        · have htr : ‖ur - w₀‖ ≤ ‖ur‖ + ‖w₀‖ := norm_sub_le ur w₀
          have hτ : 0 ≤ ‖τ₀‖ := norm_nonneg τ₀
          linarith
        · have htr : ‖σr - τ₀‖ ≤ ‖σr‖ + ‖τ₀‖ := norm_sub_le σr τ₀
          have hw : 0 ≤ ‖w₀‖ := norm_nonneg w₀
          linarith
      have hR_le_r : R + ‖w₀‖ + ‖τ₀‖ ≤ r :=
        (le_max_left _ _).trans (le_max_left _ _)
      have hRS : R ≤ S := by linarith
      have hS_pos : 0 < S := lt_of_lt_of_le hR_pos hRS
      have hcoerc_S : M * S ≤
          2 * B ur σr - B w₀ σr - B ur τ₀ + F ur (w₀ - ur) + G σr (τ₀ - σr) :=
        (le_div_iff₀ hS_pos).mp (hR_coerc ur ⟨hur_dom, hurK⟩ σr hσrΛ hRS)
      have hφ_low : -(φ ur).toReal ≤ αφ * ‖ur‖ + βφ := by
        have hle := hφ_aff ur
        rw [← EReal.coe_toReal hur_top hur_bot, EReal.coe_le_coe_iff] at hle
        linarith
      have hcl1 : clarkeDirDeriv J (γ₁ ur) (γ₁ (w₀ - ur)) ≤ αJ * ‖γ₁‖ * ‖w₀ - ur‖ := by
        have h1 := (le_abs_self _).trans
          (abs_clarkeDirDeriv_le_of_nhds_norm_sub hαJ.le (hJ (γ₁ ur)) (γ₁ (w₀ - ur)))
        calc clarkeDirDeriv J (γ₁ ur) (γ₁ (w₀ - ur))
          _ ≤ αJ * ‖γ₁ (w₀ - ur)‖ := h1
          _ ≤ αJ * (‖γ₁‖ * ‖w₀ - ur‖) :=
              mul_le_mul_of_nonneg_left (γ₁.le_opNorm _) hαJ.le
          _ = αJ * ‖γ₁‖ * ‖w₀ - ur‖ := (mul_assoc _ _ _).symm
      have hcl2 : H σr * clarkeDirDeriv L (γ₂ σr) (γ₂ (τ₀ - σr)) ≤
          αL * mH * ‖γ₂‖ * ‖τ₀ - σr‖ := by
        have hH0_le : 0 ≤ H σr := (hH_pos σr).1.le
        have hHm_le : H σr ≤ mH := (hH_pos σr).2.le
        have h1 := (le_abs_self _).trans
          (abs_clarkeDirDeriv_le_of_nhds_norm_sub hαL.le (hL (γ₂ σr)) (γ₂ (τ₀ - σr)))
        calc H σr * clarkeDirDeriv L (γ₂ σr) (γ₂ (τ₀ - σr))
          _ ≤ H σr * (αL * ‖γ₂ (τ₀ - σr)‖) := mul_le_mul_of_nonneg_left h1 hH0_le
          _ ≤ mH * (αL * (‖γ₂‖ * ‖τ₀ - σr‖)) := mul_le_mul hHm_le
              (mul_le_mul_of_nonneg_left (γ₂.le_opNorm _) hαL.le)
              (mul_nonneg hαL.le (norm_nonneg _)) (le_trans hH0_le hHm_le)
          _ = αL * mH * ‖γ₂‖ * ‖τ₀ - σr‖ := by ring
      have hv1 := hvar1 w₀ hw₀Kr hw₀_top
      have hv2 := hvar2 τ₀ hτ₀Λr
      have hsub1 : ‖w₀ - ur‖ ≤ ‖w₀‖ + S := (norm_sub_le w₀ ur).trans (by linarith)
      have hsub2 : ‖τ₀ - σr‖ ≤ ‖τ₀‖ + S := (norm_sub_le τ₀ σr).trans (by linarith)
      have hc1 : 0 ≤ αJ * ‖γ₁‖ := mul_nonneg hαJ.le (norm_nonneg _)
      have hc2 : 0 ≤ αL * mH * ‖γ₂‖ :=
        mul_nonneg (mul_nonneg hαL.le hmH.le) (norm_nonneg _)
      have hnum_le : 2 * B ur σr - B w₀ σr - B ur τ₀ + F ur (w₀ - ur) + G σr (τ₀ - σr) ≤
          (φ w₀).toReal + αφ * S + βφ +
            αJ * ‖γ₁‖ * (‖w₀‖ + S) + αL * mH * ‖γ₂‖ * (‖τ₀‖ + S) := by
        nlinarith
      have hM_expand : M * S = αφ * S + αJ * ‖γ₁‖ * S + αL * mH * ‖γ₂‖ * S + S := by
        dsimp [M]; ring
      have hB₀_le : B₀ ≤ r := (le_max_right _ _).trans (le_max_left _ _)
      have hφw₀_abs : (φ w₀).toReal ≤ |(φ w₀).toReal| := le_abs_self _
      dsimp [B₀] at hB₀_le
      nlinarith
    rcases hint with ⟨hur_lt, hσr_lt⟩
    refine ⟨ur, hurK, σr, hσrΛ,
      (isCoupledVHVISolution_iff_toReal (fun v _ ↦ hφ_proper.2 v)).mpr
        ⟨hurK, hur_top, hσrΛ, fun v hvK hv_top ↦ ?_, fun μ hμΛ ↦ ?_⟩⟩
    · let t : ℝ := min (1 / 2) ((r - ‖ur - w₀‖) / (‖v - ur‖ + 1))
      have ht_pos : 0 < t := lt_min (by norm_num)
        (div_pos (sub_pos.mpr hur_lt) (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one))
      have ht_lt : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have ht_norm : t * ‖v - ur‖ ≤ r - ‖ur - w₀‖ := by
        have h1 : t ≤ (r - ‖ur - w₀‖) / (‖v - ur‖ + 1) := min_le_right _ _
        have hpos : 0 < ‖v - ur‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
        calc t * ‖v - ur‖
          _ ≤ ((r - ‖ur - w₀‖) / (‖v - ur‖ + 1)) * ‖v - ur‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ ≤ ((r - ‖ur - w₀‖) / (‖v - ur‖ + 1)) * (‖v - ur‖ + 1) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
                (div_nonneg (sub_pos.mpr hur_lt).le hpos.le)
          _ = r - ‖ur - w₀‖ := div_mul_cancel₀ _ hpos.ne'
      let wt : X := ur + t • (v - ur)
      have hwt_eq : wt = (1 - t) • ur + t • v := by
        dsimp [wt]; rw [sub_smul, one_smul, smul_sub]; abel
      have hwtKr : wt ∈ Kr := by
        refine ⟨hwt_eq ▸ hK_conv hurK hvK (sub_nonneg.mpr ht_lt.le) ht_pos.le
          (sub_add_cancel 1 t), ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub : wt - w₀ = (ur - w₀) + t • (v - ur) := by dsimp [wt]; abel
        rw [hsub]
        calc ‖(ur - w₀) + t • (v - ur)‖
          _ ≤ ‖ur - w₀‖ + ‖t • (v - ur)‖ := norm_add_le _ _
          _ = ‖ur - w₀‖ + t * ‖v - ur‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
          _ ≤ r := by linarith
      have hφ_wt_le : φ wt ≤ (((1 - t) * (φ ur).toReal + t * (φ v).toReal : ℝ) : EReal) :=
        hwt_eq ▸ le_coe_of_convex_epigraph hφ_conv hur_top hv_top (sub_nonneg.mpr ht_lt.le)
          ht_pos.le (sub_add_cancel 1 t)
      have hwt_top : φ wt ≠ ⊤ := lt_top_iff_ne_top.mp (hφ_wt_le.trans_lt (EReal.coe_lt_top _))
      have hv1 := hvar1 wt hwtKr hwt_top
      have hwt_sub : wt - ur = t • (v - ur) := add_sub_cancel_left ur (t • (v - ur))
      have hF_smul : F ur (wt - ur) = t * F ur (v - ur) := by
        rw [hwt_sub, map_smul, smul_eq_mul]
      have hB_seg : B wt σr - B ur σr ≤ t * (B v σr - B ur σr) := by
        have hσ_comb : (1 - t) • σr + t • σr = σr := by
          rw [← add_smul, sub_add_cancel, one_smul]
        have hbc := hB_conv.2 (mem_univ (ur, σr)) (mem_univ (v, σr))
          (sub_nonneg.mpr ht_lt.le) ht_pos.le (sub_add_cancel 1 t)
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hbc
        rw [hwt_eq]; rw [hσ_comb] at hbc
        linarith
      have hφ_seg : (φ wt).toReal - (φ ur).toReal ≤ t * ((φ v).toReal - (φ ur).toReal) := by
        have hle := hφ_wt_le
        rw [← EReal.coe_toReal hwt_top (hφ_proper.2 wt), EReal.coe_le_coe_iff] at hle
        linarith
      have hcl_seg : clarkeDirDeriv J (γ₁ ur) (γ₁ (wt - ur)) =
          t * clarkeDirDeriv J (γ₁ ur) (γ₁ (v - ur)) := by
        rw [hwt_sub, map_smul]
        exact clarkeDirDeriv_smul_pos_of_locallyLipschitz
          (locallyLipschitz_of_uniform_nhds hαJ.le hJ) (γ₁ ur) (γ₁ (v - ur)) ht_pos
      rw [hF_smul, hcl_seg] at hv1
      exact le_of_mul_le_mul_left (by linarith) ht_pos
    · let s : ℝ := min (1 / 2) ((r - ‖σr - τ₀‖) / (‖μ - σr‖ + 1))
      have hs_pos : 0 < s := lt_min (by norm_num)
        (div_pos (sub_pos.mpr hσr_lt) (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one))
      have hs_lt : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hs_norm : s * ‖μ - σr‖ ≤ r - ‖σr - τ₀‖ := by
        have h1 : s ≤ (r - ‖σr - τ₀‖) / (‖μ - σr‖ + 1) := min_le_right _ _
        have hpos : 0 < ‖μ - σr‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
        calc s * ‖μ - σr‖
          _ ≤ ((r - ‖σr - τ₀‖) / (‖μ - σr‖ + 1)) * ‖μ - σr‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ ≤ ((r - ‖σr - τ₀‖) / (‖μ - σr‖ + 1)) * (‖μ - σr‖ + 1) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
                (div_nonneg (sub_pos.mpr hσr_lt).le hpos.le)
          _ = r - ‖σr - τ₀‖ := div_mul_cancel₀ _ hpos.ne'
      let μs : Y := σr + s • (μ - σr)
      have hμs_eq : μs = (1 - s) • σr + s • μ := by
        dsimp [μs]; rw [sub_smul, one_smul, smul_sub]; abel
      have hμsΛr : μs ∈ Λr := by
        refine ⟨hμs_eq ▸ hΛ_conv hσrΛ hμΛ (sub_nonneg.mpr hs_lt.le) hs_pos.le
          (sub_add_cancel 1 s), ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub : μs - τ₀ = (σr - τ₀) + s • (μ - σr) := by dsimp [μs]; abel
        rw [hsub]
        calc ‖(σr - τ₀) + s • (μ - σr)‖
          _ ≤ ‖σr - τ₀‖ + ‖s • (μ - σr)‖ := norm_add_le _ _
          _ = ‖σr - τ₀‖ + s * ‖μ - σr‖ := by rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
          _ ≤ r := by linarith
      have hv2 := hvar2 μs hμsΛr
      have hμs_sub : μs - σr = s • (μ - σr) := add_sub_cancel_left σr (s • (μ - σr))
      have hG_smul : G σr (μs - σr) = s * G σr (μ - σr) := by
        rw [hμs_sub, map_smul, smul_eq_mul]
      have hB_seg : B ur μs - B ur σr ≤ s * (B ur μ - B ur σr) := by
        have hu_comb : (1 - s) • ur + s • ur = ur := by
          rw [← add_smul, sub_add_cancel, one_smul]
        have hbc := hB_conv.2 (mem_univ (ur, σr)) (mem_univ (ur, μ))
          (sub_nonneg.mpr hs_lt.le) hs_pos.le (sub_add_cancel 1 s)
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hbc
        rw [hμs_eq]; rw [hu_comb] at hbc
        linarith
      have hcl_seg : clarkeDirDeriv L (γ₂ σr) (γ₂ (μs - σr)) =
          s * clarkeDirDeriv L (γ₂ σr) (γ₂ (μ - σr)) := by
        rw [hμs_sub, map_smul]
        exact clarkeDirDeriv_smul_pos_of_locallyLipschitz
          (locallyLipschitz_of_uniform_nhds hαL.le hL) (γ₂ σr) (γ₂ (μ - σr)) hs_pos
      rw [hG_smul, hcl_seg] at hv2
      exact le_of_mul_le_mul_left (by nlinarith) hs_pos

end UnboundedExistence

end Papers.arxiv_2207_07076
