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

public import PaperLib.Analysis.Convex.Bipotential
public import PaperLib.Analysis.Variational.AubinClarke

import PaperLib.Topology.FixedPoint.MoscoEquilibrium
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Preliminaries for Coupled Variational-Quasi-Hemivariational Inequality Systems

In Lean with standard axioms, this module formalizes Section 1 ("Introduction and preliminaries") of
Yunru Bai, Nicușor Costea, and Shengda Zeng, *Existence results for
variational-quasi-hemivariational inequality systems with nonlinear couplings*
(`arXiv:2207.07076v2`, `ERVHIS.tex`, lines 153–436).

## Main declarations
* `Papers.arxiv_2207_07076.IsCoupledVHVISolution`,
  `Papers.arxiv_2207_07076.isCoupledVHVISolution_def`,
  `Papers.arxiv_2207_07076.isCoupledVHVISolution_iff`,
  `Papers.arxiv_2207_07076.isCoupledVHVISolution_iff_toReal`,
  `Papers.arxiv_2207_07076.isCoupledVHVISolution_bilinear_iff`.
* `Papers.arxiv_2207_07076.multifunctionDom`, `Papers.arxiv_2207_07076.multifunctionRange`,
  `Papers.arxiv_2207_07076.multifunctionGraph`, `Papers.arxiv_2207_07076.multifunctionInv`,
  `Papers.arxiv_2207_07076.mem_multifunctionGraph_iff_mem_and_dom`,
  `Papers.arxiv_2207_07076.multifunctionDom_singleton`,
  `Papers.arxiv_2207_07076.multifunctionRange_singleton`,
  `Papers.arxiv_2207_07076.mem_multifunctionGraph_singleton_iff`,
  `Papers.arxiv_2207_07076.multifunctionInv_singleton`.
* `Papers.arxiv_2207_07076.IsRelaxedDissipative`,
  `Papers.arxiv_2207_07076.IsSingleRelaxedDissipative`,
  `Papers.arxiv_2207_07076.isRelaxedDissipative_singleton_iff`,
  `Papers.arxiv_2207_07076.IsStronglyDissipative`,
  `Papers.arxiv_2207_07076.IsDissipativeMultifunction`,
  `Papers.arxiv_2207_07076.IsRelaxedMonotone`,
  `Papers.arxiv_2207_07076.IsStronglyMonotoneMultifunction`,
  `Papers.arxiv_2207_07076.IsMonotoneMultifunction`,
  `Papers.arxiv_2207_07076.IsRelaxedMonotoneWith`,
  `Papers.arxiv_2207_07076.isRelaxedDissipative_neg_iff_isRelaxedMonotone`,
  `Papers.arxiv_2207_07076.isStronglyDissipative_neg_iff_isStronglyMonotoneMultifunction`,
  `Papers.arxiv_2207_07076.isDissipativeMultifunction_neg_iff_isMonotoneMultifunction`,
  `Papers.arxiv_2207_07076.isRelaxedDissipative_pos_norm_sq_neg_iff_isRelaxedMonotoneWith`,
  `Papers.arxiv_2207_07076.IsHemicontinuousOp`,
  `Papers.arxiv_2207_07076.isHemicontinuousOp_const`.
* `Papers.arxiv_2207_07076.effectiveDom`, `Papers.arxiv_2207_07076.IsProperExtended`,
  `Papers.arxiv_2207_07076.HasRightGateauxDerivAt`,
  `Papers.arxiv_2207_07076.HasExtendedGateauxDerivAt`,
  `Papers.arxiv_2207_07076.hasExtendedGateauxDerivAt_coe_iff`,
  `Papers.arxiv_2207_07076.gateaux_convex_tfae`,
  `Papers.arxiv_2207_07076.convexOn_univ_iff_gateaux_subgradient`,
  `Papers.arxiv_2207_07076.convexOn_univ_iff_gateaux_monotone`,
  `Papers.arxiv_2207_07076.gateaux_subgradient_iff_gateaux_monotone`,
  `Papers.arxiv_2207_07076.lowerSemicontinuous_of_convexOn_of_hasRightGateauxDerivAt`,
  `Papers.arxiv_2207_07076.mem_subdifferential_topDualPairing_iff`,
  `Papers.arxiv_2207_07076.subdifferential_topDualPairing_eq_empty_of_notMem_effectiveDom`,
  `Papers.arxiv_2207_07076.subdifferential_eq_singleton_of_hasExtendedGateauxDerivAt`,
  `Papers.arxiv_2207_07076.isMonotoneMultifunction_subdifferential`,
  `Papers.arxiv_2207_07076.fenchelConjugate_dual_isProperExtended_convex_lsc`,
  `Papers.arxiv_2207_07076.le_add_fenchelConjugate_dual`,
  `Papers.arxiv_2207_07076.subdifferential_dual_fenchelConjugate_iff`,
  `Papers.arxiv_2207_07076.isDualBipotential_iff_effectiveDom`.
* `Papers.arxiv_2207_07076.partialClarkeDirDeriv`,
  `Papers.arxiv_2207_07076.partialClarkeSubdiff`,
  `Papers.arxiv_2207_07076.partialClarkeDirDerivSnd`,
  `Papers.arxiv_2207_07076.partialClarkeSubdiffSnd`,
  `Papers.arxiv_2207_07076.abs_clarkeDirDeriv_le_of_nhds_norm_sub`,
  `Papers.arxiv_2207_07076.clarkeDirDeriv_locallyLipschitz_properties`,
  `Papers.arxiv_2207_07076.norm_le_of_mem_clarkeSubdiff_of_nhds_norm_sub`,
  `Papers.arxiv_2207_07076.exists_mem_clarkeSubdiff_apply_eq_of_locallyLipschitz`,
  `Papers.arxiv_2207_07076.clarkeSubdiff_locallyLipschitz_properties`,
  `Papers.arxiv_2207_07076.mosco_alternative_repaired`,
  `Papers.arxiv_2207_07076.mosco_alternative_repaired_toReal`,
  `Papers.arxiv_2207_07076.mosco_alternative_global_of_dom_subset`,
  `Papers.arxiv_2207_07076.exists_mosco_equilibrium_repaired`,
  `Papers.arxiv_2207_07076.not_mosco_alternative_unrestricted_global`.

## Source correspondence
`ERVHIS.tex` (`arXiv:2207.07076v2`, Section 1, lines 153–436):
* `\label{eqn1}` (156–166), `\label{eqn3}` (185–194):
  `Papers.arxiv_2207_07076.IsCoupledVHVISolution`,
  `Papers.arxiv_2207_07076.isCoupledVHVISolution_iff_toReal`,
  `Papers.arxiv_2207_07076.isCoupledVHVISolution_bilinear_iff`.
* Multifunctions (219–238), `\label{C-ZDissipative}` & Remark (241–272), `\label{C-ZHemicont}`
  (274–279): `Papers.arxiv_2207_07076.multifunctionDom`,
  `Papers.arxiv_2207_07076.multifunctionRange`, `Papers.arxiv_2207_07076.multifunctionGraph`,
  `Papers.arxiv_2207_07076.multifunctionInv`, `Papers.arxiv_2207_07076.IsRelaxedDissipative`,
  `Papers.arxiv_2207_07076.IsRelaxedMonotone`, `Papers.arxiv_2207_07076.IsHemicontinuousOp`.
* `\label{C-ZFunctionals}` (283–305), `\label{Prop1}` (310–318), `\label{Defin1}` (320–329),
  `\label{prop2}` (331–343), `\label{Defin2}` (346–353):
  `Papers.arxiv_2207_07076.effectiveDom`, `Papers.arxiv_2207_07076.IsProperExtended`,
  `Papers.arxiv_2207_07076.HasRightGateauxDerivAt`,
  `Papers.arxiv_2207_07076.HasExtendedGateauxDerivAt`,
  `Papers.arxiv_2207_07076.gateaux_convex_tfae`,
  `Papers.arxiv_2207_07076.subdifferential_eq_singleton_of_hasExtendedGateauxDerivAt`,
  `Papers.arxiv_2207_07076.fenchelConjugate_dual_isProperExtended_convex_lsc`,
  `Papers.arxiv_2207_07076.le_add_fenchelConjugate_dual`,
  `Papers.arxiv_2207_07076.subdifferential_dual_fenchelConjugate_iff`,
  `ConvexAnalysis.IsDualBipotential`,
  `Papers.arxiv_2207_07076.isDualBipotential_iff_effectiveDom`.
* `\label{Defin3}`, `\label{CCV-Prop2}` (355–411),
  `\label{Mosco}` (414–435): `Papers.arxiv_2207_07076.partialClarkeDirDeriv`,
  `Papers.arxiv_2207_07076.partialClarkeSubdiff`,
  `Papers.arxiv_2207_07076.partialClarkeDirDerivSnd`,
  `Papers.arxiv_2207_07076.partialClarkeSubdiffSnd`,
  `Papers.arxiv_2207_07076.clarkeDirDeriv_locallyLipschitz_properties`,
  `Papers.arxiv_2207_07076.clarkeSubdiff_locallyLipschitz_properties`,
  `Papers.arxiv_2207_07076.mosco_alternative_repaired`,
  `Papers.arxiv_2207_07076.mosco_alternative_global_of_dom_subset`,
  `Papers.arxiv_2207_07076.not_mosco_alternative_unrestricted_global`.

## Formalization Notes
1. **Theorem 1.1 (`\label{Mosco}`, `ERVHIS.tex` lines 414–435, `arXiv:2207.07076v2`)**:
   In the printed statement of Mosco's equilibrium alternative, the first branch quantifies over all
   $y \in E$ ($g(x_0, y) + \varphi(y) - \varphi(x_0) \ge a$ for all $y \in E$) under only
   $D(\varphi) \cap \mathcal{K} \neq \emptyset$ rather than $D(\varphi) \subseteq \mathcal{K}$
   (alongside minor variable-label slips `for each y \in E` in (b), `for each x \in E` in (c), and
   `h(x_0, x_0) < a` in the second branch). When $D(\varphi) \not\subseteq \mathcal{K}$, global-$E$
   quantification fails: `Papers.arxiv_2207_07076.not_mosco_alternative_unrestricted_global` gives
   $E = \mathbb{R}$, $\mathcal{K} = [0, 1]$, $\varphi \equiv 0$, $g(x, y) = h(x, y) = y - x$, and
   $a = 0$, satisfying all hypotheses with $h(y, y) = 0$ while failing at $y = -1$ for every
   $x_0 \in [0, 1]$. Restricting to $y \in \mathcal{K}$ and $y_0 \in D(\varphi) \cap \mathcal{K}$
   resolves this statement discrepancy in
   `Papers.arxiv_2207_07076.mosco_alternative_repaired`; when $\varphi(y) = \top$ off
   $\mathcal{K}$ (as in Section 2 for $\varphi(u, \sigma) = \phi(u) + I_K(u) + I_\Lambda(\sigma)$),
   global-$E$ quantification holds by
   `Papers.arxiv_2207_07076.mosco_alternative_global_of_dom_subset`.
2. **Partial Clarke subdifferential display (`ERVHIS.tex` line 396)**:
   The printed formula writes $\langle \xi_k, x_k \rangle \le h^0_{,k}(x_1, \dots, x_n; y_k)$ for
   all $y_k \in E_k$, a typographical note for $\langle \xi_k, y_k \rangle$ matching Definition 1.7
   (line 391); `Papers.arxiv_2207_07076.partialClarkeSubdiff` pairs $\xi_k$ with the direction
   variable $y_k$.
-/
@[expose] public section
noncomputable section
open Filter Metric Set Topology
open scoped NNReal Pointwise
open TauCeti FixedPoint VariationalAnalysis ConvexAnalysis

namespace Papers.arxiv_2207_07076

/-! ### Coupled variational-hemivariational / quasi-hemivariational inequality system -/
section CoupledVHVI
variable {X Y Z₁ Z₂ : Type*}
  [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
  [SeminormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [SeminormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
/-- Solution predicate for a coupled nonlinear variational-hemivariational inequality on
$K \subseteq X$ and quasi-hemivariational inequality on $\Lambda \subseteq Y$. -/
def IsCoupledVHVISolution (K : Set X) (Λ : Set Y) (B : X → Y → ℝ) (φ : X → EReal)
    (γ₁ : X →L[ℝ] Z₁) (γ₂ : Y →L[ℝ] Z₂) (J : Z₁ → ℝ) (L : Z₂ → ℝ) (H : Y → ℝ)
    (F : X → StrongDual ℝ X) (G : Y → StrongDual ℝ Y) (u : X) (σ : Y) : Prop :=
  u ∈ K ∧ φ u ≠ ⊥ ∧ φ u ≠ ⊤ ∧ σ ∈ Λ ∧
    (∀ v ∈ K, ((F u (v - u) : ℝ) : EReal) ≤
      ((B v σ - B u σ + clarkeDirDeriv J (γ₁ u) (γ₁ (v - u)) : ℝ) : EReal) + φ v - φ u) ∧
    (∀ μ ∈ Λ, G σ (μ - σ) ≤ B u μ - B u σ + H σ * clarkeDirDeriv L (γ₂ σ) (γ₂ (μ - σ)))
theorem isCoupledVHVISolution_def (K : Set X) (Λ : Set Y) (B : X → Y → ℝ) (φ : X → EReal)
    (γ₁ : X →L[ℝ] Z₁) (γ₂ : Y →L[ℝ] Z₂) (J : Z₁ → ℝ) (L : Z₂ → ℝ) (H : Y → ℝ)
    (F : X → StrongDual ℝ X) (G : Y → StrongDual ℝ Y) (u : X) (σ : Y) :
    IsCoupledVHVISolution K Λ B φ γ₁ γ₂ J L H F G u σ = (u ∈ K ∧ φ u ≠ ⊥ ∧ φ u ≠ ⊤ ∧ σ ∈ Λ ∧
      (∀ v ∈ K, ((F u (v - u) : ℝ) : EReal) ≤
        ((B v σ - B u σ + clarkeDirDeriv J (γ₁ u) (γ₁ (v - u)) : ℝ) : EReal) + φ v - φ u) ∧
      (∀ μ ∈ Λ, G σ (μ - σ) ≤ B u μ - B u σ + H σ * clarkeDirDeriv L (γ₂ σ) (γ₂ (μ - σ)))) := rfl
@[simp, grind =] theorem isCoupledVHVISolution_iff {K : Set X} {Λ : Set Y} {B : X → Y → ℝ}
    {φ : X → EReal} {γ₁ : X →L[ℝ] Z₁} {γ₂ : Y →L[ℝ] Z₂} {J : Z₁ → ℝ} {L : Z₂ → ℝ}
    {H : Y → ℝ} {F : X → StrongDual ℝ X} {G : Y → StrongDual ℝ Y} {u : X} {σ : Y} :
    IsCoupledVHVISolution K Λ B φ γ₁ γ₂ J L H F G u σ ↔ u ∈ K ∧ φ u ≠ ⊥ ∧ φ u ≠ ⊤ ∧ σ ∈ Λ ∧
      (∀ v ∈ K, ((F u (v - u) : ℝ) : EReal) ≤
        ((B v σ - B u σ + clarkeDirDeriv J (γ₁ u) (γ₁ (v - u)) : ℝ) : EReal) + φ v - φ u) ∧
      (∀ μ ∈ Λ, G σ (μ - σ) ≤ B u μ - B u σ + H σ * clarkeDirDeriv L (γ₂ σ) (γ₂ (μ - σ))) := Iff.rfl

namespace IsCoupledVHVISolution
variable {K : Set X} {Λ : Set Y} {B : X → Y → ℝ} {φ : X → EReal}
  {γ₁ : X →L[ℝ] Z₁} {γ₂ : Y →L[ℝ] Z₂} {J : Z₁ → ℝ} {L : Z₂ → ℝ}
  {H : Y → ℝ} {F : X → StrongDual ℝ X} {G : Y → StrongDual ℝ Y} {u : X} {σ : Y}
theorem mem_left (h : IsCoupledVHVISolution K Λ B φ γ₁ γ₂ J L H F G u σ) : u ∈ K := h.1
theorem ne_bot (h : IsCoupledVHVISolution K Λ B φ γ₁ γ₂ J L H F G u σ) : φ u ≠ ⊥ := h.2.1
theorem ne_top (h : IsCoupledVHVISolution K Λ B φ γ₁ γ₂ J L H F G u σ) : φ u ≠ ⊤ := h.2.2.1
theorem mem_right (h : IsCoupledVHVISolution K Λ B φ γ₁ γ₂ J L H F G u σ) : σ ∈ Λ := h.2.2.2.1
theorem vhvi_le (h : IsCoupledVHVISolution K Λ B φ γ₁ γ₂ J L H F G u σ) {v : X} (hv : v ∈ K) :
    ((F u (v - u) : ℝ) : EReal) ≤
      ((B v σ - B u σ + clarkeDirDeriv J (γ₁ u) (γ₁ (v - u)) : ℝ) : EReal) + φ v - φ u :=
  h.2.2.2.2.1 v hv
theorem qhvi_le (h : IsCoupledVHVISolution K Λ B φ γ₁ γ₂ J L H F G u σ) {μ : Y} (hμ : μ ∈ Λ) :
    G σ (μ - σ) ≤ B u μ - B u σ + H σ * clarkeDirDeriv L (γ₂ σ) (γ₂ (μ - σ)) := h.2.2.2.2.2 μ hμ
end IsCoupledVHVISolution

/-- Real-representative (`toReal`) characterization of `IsCoupledVHVISolution` under
$\forall v \in K, \varphi(v) \ne \bot$. -/
theorem isCoupledVHVISolution_iff_toReal {K : Set X} {Λ : Set Y} {B : X → Y → ℝ} {φ : X → EReal}
    {γ₁ : X →L[ℝ] Z₁} {γ₂ : Y →L[ℝ] Z₂} {J : Z₁ → ℝ} {L : Z₂ → ℝ} {H : Y → ℝ}
    {F : X → StrongDual ℝ X} {G : Y → StrongDual ℝ Y} {u : X} {σ : Y} (hφ_bot : ∀ v ∈ K, φ v ≠ ⊥) :
    IsCoupledVHVISolution K Λ B φ γ₁ γ₂ J L H F G u σ ↔ u ∈ K ∧ φ u ≠ ⊤ ∧ σ ∈ Λ ∧
      (∀ v ∈ K, φ v ≠ ⊤ → F u (v - u) ≤ B v σ - B u σ + (φ v).toReal - (φ u).toReal +
        clarkeDirDeriv J (γ₁ u) (γ₁ (v - u))) ∧
      (∀ μ ∈ Λ, G σ (μ - σ) ≤ B u μ - B u σ + H σ * clarkeDirDeriv L (γ₂ σ) (γ₂ (μ - σ))) := by
  rw [isCoupledVHVISolution_iff]
  refine ⟨fun ⟨huK, _, hu_top, hσΛ, hvhvi, hqhvi⟩ ↦
    ⟨huK, hu_top, hσΛ, fun v hvK hv_top ↦ ?_, hqhvi⟩,
    fun ⟨huK, hu_top, hσΛ, hvhvi, hqhvi⟩ ↦ ⟨huK, hφ_bot u huK, hu_top, hσΛ, fun v hvK ↦ ?_, hqhvi⟩⟩
  · linarith [(le_coe_add_sub_ereal_iff_toReal (hφ_bot u huK) hu_top (hφ_bot v hvK)).mp
      (hvhvi v hvK) hv_top]
  · rw [le_coe_add_sub_ereal_iff_toReal (hφ_bot u huK) hu_top (hφ_bot v hvK)]
    exact fun hv_top ↦ by linarith [hvhvi v hvK hv_top]

/-- Specialization of `IsCoupledVHVISolution` to continuous bilinear $B(x, y) = b(x, y)$ with
$K = X$, $\varphi \equiv 0$, $H \equiv 0$, $F(u) = f - A(u)$, and $G \equiv 0$. -/
theorem isCoupledVHVISolution_bilinear_iff {Λ : Set Y} {b : X →L[ℝ] Y →L[ℝ] ℝ}
    {γ₁ : X →L[ℝ] Z₁} {γ₂ : Y →L[ℝ] Z₂} {J : Z₁ → ℝ} {L : Z₂ → ℝ}
    {f : StrongDual ℝ X} {A : X → StrongDual ℝ X} {u : X} {σ : Y} :
    IsCoupledVHVISolution Set.univ Λ (fun x y ↦ b x y) (fun _ ↦ 0) γ₁ γ₂ J L
        (fun _ ↦ 0) (fun x ↦ f - A x) (fun _ ↦ 0) u σ ↔
      σ ∈ Λ ∧ (∀ v : X, f (v - u) ≤ A u (v - u) + b (v - u) σ +
        clarkeDirDeriv J (γ₁ u) (γ₁ (v - u))) ∧ (∀ μ ∈ Λ, 0 ≤ b u (μ - σ)) := by
  rw [isCoupledVHVISolution_iff]
  simp only [mem_univ, ne_eq, EReal.zero_ne_bot, EReal.zero_ne_top, not_false_eq_true, true_and,
    forall_const, add_zero, sub_zero, EReal.coe_le_coe_iff, sub_apply, zero_apply, zero_mul]
  refine and_congr_right fun _ ↦ and_congr (forall_congr' fun v ↦ ?_)
    (forall_congr' fun μ ↦ imp_congr_right fun _ ↦ (b u).map_sub μ σ ▸ Iff.rfl)
  rw [show b v σ - b u σ = b (v - u) σ by rw [b.map_sub, sub_apply]]
  constructor <;> intro h <;> linarith
end CoupledVHVI

/-! ### Set-valued mappings (multifunctions) -/
section Multifunctions
variable {E F : Type*}
/-- Domain $D(A) = \{x \in E \mid A(x) \ne \emptyset\}$ of $A : E \to \mathrm{Set}\,F$. -/
def multifunctionDom (A : E → Set F) : Set E := {x | (A x).Nonempty}
theorem multifunctionDom_def (A : E → Set F) : multifunctionDom A = {x | (A x).Nonempty} := rfl
@[simp, grind =] theorem mem_multifunctionDom_iff {A : E → Set F} {x : E} :
    x ∈ multifunctionDom A ↔ (A x).Nonempty := Iff.rfl
/-- Range $R(A) = \bigcup_{x \in E} A(x)$ of $A : E \to \mathrm{Set}\,F$. -/
def multifunctionRange (A : E → Set F) : Set F := ⋃ x, A x
theorem multifunctionRange_def (A : E → Set F) : multifunctionRange A = ⋃ x, A x := rfl
@[simp, grind =] theorem mem_multifunctionRange_iff {A : E → Set F} {y : F} :
    y ∈ multifunctionRange A ↔ ∃ x, y ∈ A x := Set.mem_iUnion
/-- Graph $\mathrm{Gr}(A) = \{(x, y) \mid y \in A(x)\}$ of $A : E \to \mathrm{Set}\,F$. -/
def multifunctionGraph (A : E → Set F) : Set (E × F) := {p | p.2 ∈ A p.1}
theorem multifunctionGraph_def (A : E → Set F) : multifunctionGraph A = {p | p.2 ∈ A p.1} := rfl
@[simp, grind =] theorem mem_multifunctionGraph_iff {A : E → Set F} {p : E × F} :
    p ∈ multifunctionGraph A ↔ p.2 ∈ A p.1 := Iff.rfl
/-- Membership in `multifunctionGraph` is equivalent to $p.2 \in A(p.1) \land p.1 \in D(A)$. -/
theorem mem_multifunctionGraph_iff_mem_and_dom {A : E → Set F} {p : E × F} :
    p ∈ multifunctionGraph A ↔ p.2 ∈ A p.1 ∧ p.1 ∈ multifunctionDom A :=
  ⟨fun h ↦ ⟨h, ⟨p.2, h⟩⟩, fun h ↦ h.1⟩
/-- Set equality $\mathrm{Gr}(A) = \{(x, y) \mid y \in A(x) \land x \in D(A)\}$. -/
theorem multifunctionGraph_eq_setOf_mem_and_dom (A : E → Set F) :
    multifunctionGraph A = {p : E × F | p.2 ∈ A p.1 ∧ p.1 ∈ multifunctionDom A} :=
  Set.ext fun _ ↦ mem_multifunctionGraph_iff_mem_and_dom
/-- Inverse multifunction $A^{-1}(y) = \{x \in E \mid y \in A(x)\}$. -/
def multifunctionInv (A : E → Set F) (y : F) : Set E := {x | y ∈ A x}
theorem multifunctionInv_def (A : E → Set F) (y : F) : multifunctionInv A y = {x | y ∈ A x} := rfl
@[simp, grind =] theorem mem_multifunctionInv_iff {A : E → Set F} {y : F} {x : E} :
    x ∈ multifunctionInv A y ↔ y ∈ A x := Iff.rfl
@[simp] theorem multifunctionInv_multifunctionInv (A : E → Set F) :
    multifunctionInv (multifunctionInv A) = A := rfl
@[simp] theorem multifunctionDom_multifunctionInv (A : E → Set F) :
    multifunctionDom (multifunctionInv A) = multifunctionRange A := by ext y; simp [Set.Nonempty]
@[simp] theorem multifunctionDom_singleton (f : E → F) :
    multifunctionDom (fun x ↦ ({f x} : Set F)) = Set.univ := by ext x; simp
@[simp] theorem multifunctionRange_singleton (f : E → F) :
    multifunctionRange (fun x ↦ ({f x} : Set F)) = Set.range f := by ext y; simp [eq_comm]
/-- Membership in the graph of a singleton-valued map reduces to pointwise equality. -/
theorem mem_multifunctionGraph_singleton_iff {f : E → F} {p : E × F} :
    p ∈ multifunctionGraph (fun x ↦ ({f x} : Set F)) ↔ p.2 = f p.1 := by simp
@[simp] theorem multifunctionInv_singleton (f : E → F) (y : F) :
    multifunctionInv (fun x ↦ ({f x} : Set F)) y = f ⁻¹' {y} := by ext x; simp [eq_comm]
end Multifunctions

/-! ### Relaxed dissipative, monotone, and hemicontinuous operators -/
section DissipativeAndMonotone
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
/-- $\beta$-relaxed dissipativity: $\langle \zeta_y - \zeta_x, y - x \rangle \le \beta(y - x)$. -/
def IsRelaxedDissipative (β : E → ℝ) (A : E → Set (StrongDual ℝ E)) : Prop :=
  ∀ ⦃x y : E⦄ ⦃ζx ζy : StrongDual ℝ E⦄, ζx ∈ A x → ζy ∈ A y → (ζy - ζx) (y - x) ≤ β (y - x)
theorem isRelaxedDissipative_def (β : E → ℝ) (A : E → Set (StrongDual ℝ E)) :
    IsRelaxedDissipative β A = (∀ ⦃x y : E⦄ ⦃ζx ζy : StrongDual ℝ E⦄,
      ζx ∈ A x → ζy ∈ A y → (ζy - ζx) (y - x) ≤ β (y - x)) := rfl
@[simp, grind =] theorem isRelaxedDissipative_iff {β : E → ℝ} {A : E → Set (StrongDual ℝ E)} :
    IsRelaxedDissipative β A ↔ ∀ ⦃x y : E⦄ ⦃ζx ζy : StrongDual ℝ E⦄,
      ζx ∈ A x → ζy ∈ A y → (ζy - ζx) (y - x) ≤ β (y - x) := Iff.rfl
/-- Graph formulation of `IsRelaxedDissipative` over pairs in `multifunctionGraph`. -/
theorem isRelaxedDissipative_iff_graph {β : E → ℝ} {A : E → Set (StrongDual ℝ E)} :
    IsRelaxedDissipative β A ↔
      ∀ ⦃p q : E × StrongDual ℝ E⦄, p ∈ multifunctionGraph A → q ∈ multifunctionGraph A →
        (q.2 - p.2) (q.1 - p.1) ≤ β (q.1 - p.1) :=
  ⟨fun h _ _ hp hq ↦ h hp hq, fun h x y ζx ζy hx hy ↦ h (p := (x, ζx)) (q := (y, ζy)) hx hy⟩
/-- Single-valued $\beta$-relaxed dissipativity on $\mathrm{StrongDual}\,\mathbb{R}\,E$. -/
def IsSingleRelaxedDissipative (β : E → ℝ) (A : E → StrongDual ℝ E) : Prop :=
  ∀ x y : E, (A y - A x) (y - x) ≤ β (y - x)
theorem isSingleRelaxedDissipative_def (β : E → ℝ) (A : E → StrongDual ℝ E) :
    IsSingleRelaxedDissipative β A = (∀ x y : E, (A y - A x) (y - x) ≤ β (y - x)) := rfl
@[simp, grind =] theorem isSingleRelaxedDissipative_iff {β : E → ℝ} {A : E → StrongDual ℝ E} :
    IsSingleRelaxedDissipative β A ↔ ∀ x y : E, (A y - A x) (y - x) ≤ β (y - x) := Iff.rfl
/-- Singleton-valued $\beta$-relaxed dissipativity coincides with `IsSingleRelaxedDissipative`. -/
theorem isRelaxedDissipative_singleton_iff {β : E → ℝ} {A : E → StrongDual ℝ E} :
    IsRelaxedDissipative β (fun x ↦ ({A x} : Set (StrongDual ℝ E))) ↔
      IsSingleRelaxedDissipative β A := by simp
/-- Strong dissipativity with constant $m > 0$: $A$ is $(-m \|\cdot\|^2)$-relaxed dissipative. -/
def IsStronglyDissipative (m : ℝ) (A : E → Set (StrongDual ℝ E)) : Prop :=
  0 < m ∧ IsRelaxedDissipative (fun x ↦ -m * ‖x‖ ^ 2) A
theorem isStronglyDissipative_def (m : ℝ) (A : E → Set (StrongDual ℝ E)) :
    IsStronglyDissipative m A = (0 < m ∧ IsRelaxedDissipative (fun x ↦ -m * ‖x‖ ^ 2) A) := rfl
@[simp, grind =] theorem isStronglyDissipative_iff {m : ℝ} {A : E → Set (StrongDual ℝ E)} :
    IsStronglyDissipative m A ↔ 0 < m ∧ ∀ ⦃x y : E⦄ ⦃ζx ζy : StrongDual ℝ E⦄,
      ζx ∈ A x → ζy ∈ A y → (ζy - ζx) (y - x) ≤ -m * ‖y - x‖ ^ 2 := by
  simp [isStronglyDissipative_def]
/-- Dissipativity ($\beta \equiv 0$) on $\mathrm{Gr}(A)$. -/
def IsDissipativeMultifunction (A : E → Set (StrongDual ℝ E)) : Prop :=
  IsRelaxedDissipative (fun _ ↦ 0) A
theorem isDissipativeMultifunction_def (A : E → Set (StrongDual ℝ E)) :
    IsDissipativeMultifunction A = IsRelaxedDissipative (fun _ ↦ 0) A := rfl
@[simp, grind =] theorem isDissipativeMultifunction_iff {A : E → Set (StrongDual ℝ E)} :
    IsDissipativeMultifunction A ↔ ∀ ⦃x y : E⦄ ⦃ζx ζy : StrongDual ℝ E⦄,
      ζx ∈ A x → ζy ∈ A y → (ζy - ζx) (y - x) ≤ 0 := by simp [isDissipativeMultifunction_def]
/-- $\beta$-relaxed monotonicity: $\beta(y - x) \le \langle \zeta_y - \zeta_x, y - x \rangle$. -/
def IsRelaxedMonotone (β : E → ℝ) (A : E → Set (StrongDual ℝ E)) : Prop :=
  ∀ ⦃x y : E⦄ ⦃ζx ζy : StrongDual ℝ E⦄, ζx ∈ A x → ζy ∈ A y → β (y - x) ≤ (ζy - ζx) (y - x)
theorem isRelaxedMonotone_def (β : E → ℝ) (A : E → Set (StrongDual ℝ E)) :
    IsRelaxedMonotone β A = (∀ ⦃x y : E⦄ ⦃ζx ζy : StrongDual ℝ E⦄,
      ζx ∈ A x → ζy ∈ A y → β (y - x) ≤ (ζy - ζx) (y - x)) := rfl
@[simp, grind =] theorem isRelaxedMonotone_iff {β : E → ℝ} {A : E → Set (StrongDual ℝ E)} :
    IsRelaxedMonotone β A ↔ ∀ ⦃x y : E⦄ ⦃ζx ζy : StrongDual ℝ E⦄,
      ζx ∈ A x → ζy ∈ A y → β (y - x) ≤ (ζy - ζx) (y - x) := Iff.rfl
/-- Strong monotonicity with constant $m > 0$ on $\mathrm{Gr}(A)$. -/
def IsStronglyMonotoneMultifunction (m : ℝ) (A : E → Set (StrongDual ℝ E)) : Prop :=
  0 < m ∧ IsRelaxedMonotone (fun x ↦ m * ‖x‖ ^ 2) A
theorem isStronglyMonotoneMultifunction_def (m : ℝ) (A : E → Set (StrongDual ℝ E)) :
    IsStronglyMonotoneMultifunction m A = (0 < m ∧ IsRelaxedMonotone (fun x ↦ m * ‖x‖ ^ 2) A) := rfl
@[simp, grind =] theorem isStronglyMonotoneMultifunction_iff {m : ℝ}
    {A : E → Set (StrongDual ℝ E)} : IsStronglyMonotoneMultifunction m A ↔ 0 < m ∧
      ∀ ⦃x y : E⦄ ⦃ζx ζy : StrongDual ℝ E⦄, ζx ∈ A x → ζy ∈ A y →
        m * ‖y - x‖ ^ 2 ≤ (ζy - ζx) (y - x) := by simp [isStronglyMonotoneMultifunction_def]
/-- Monotonicity ($\beta \equiv 0$) on $\mathrm{Gr}(A)$. -/
def IsMonotoneMultifunction (A : E → Set (StrongDual ℝ E)) : Prop := IsRelaxedMonotone (fun _ ↦ 0) A
theorem isMonotoneMultifunction_def (A : E → Set (StrongDual ℝ E)) :
    IsMonotoneMultifunction A = IsRelaxedMonotone (fun _ ↦ 0) A := rfl
@[simp, grind =] theorem isMonotoneMultifunction_iff {A : E → Set (StrongDual ℝ E)} :
    IsMonotoneMultifunction A ↔ ∀ ⦃x y : E⦄ ⦃ζx ζy : StrongDual ℝ E⦄,
      ζx ∈ A x → ζy ∈ A y → 0 ≤ (ζy - ζx) (y - x) := by simp [isMonotoneMultifunction_def]
/-- Relaxed monotonicity with constant $m > 0$ on $\mathrm{Gr}(A)$. -/
def IsRelaxedMonotoneWith (m : ℝ) (A : E → Set (StrongDual ℝ E)) : Prop :=
  0 < m ∧ IsRelaxedMonotone (fun x ↦ -m * ‖x‖ ^ 2) A
theorem isRelaxedMonotoneWith_def (m : ℝ) (A : E → Set (StrongDual ℝ E)) :
    IsRelaxedMonotoneWith m A = (0 < m ∧ IsRelaxedMonotone (fun x ↦ -m * ‖x‖ ^ 2) A) := rfl
@[simp, grind =] theorem isRelaxedMonotoneWith_iff {m : ℝ} {A : E → Set (StrongDual ℝ E)} :
    IsRelaxedMonotoneWith m A ↔ 0 < m ∧ ∀ ⦃x y : E⦄ ⦃ζx ζy : StrongDual ℝ E⦄,
      ζx ∈ A x → ζy ∈ A y → -m * ‖y - x‖ ^ 2 ≤ (ζy - ζx) (y - x) := by
  simp [isRelaxedMonotoneWith_def]
/-- Sign duality: $-A$ is $(-\beta)$-relaxed dissipative iff $A$ is $\beta$-relaxed monotone. -/
theorem isRelaxedDissipative_neg_iff_isRelaxedMonotone {β : E → ℝ} {A : E → Set (StrongDual ℝ E)} :
    IsRelaxedDissipative (-β) (fun x ↦ -A x) ↔ IsRelaxedMonotone β A := by
  rw [isRelaxedDissipative_iff, isRelaxedMonotone_iff]
  refine ⟨fun h x y ζx ζy hζx hζy ↦ ?_, fun h x y ζx ζy hζx hζy ↦ ?_⟩
  · have hneg := h (Set.neg_mem_neg.mpr hζx) (Set.neg_mem_neg.mpr hζy)
    simp only [sub_apply, neg_apply, Pi.neg_apply] at hneg ⊢; linarith
  · have hpos := h (Set.mem_neg.mp hζx) (Set.mem_neg.mp hζy)
    simp only [sub_apply, neg_apply, Pi.neg_apply] at hpos ⊢; linarith
/-- Sign duality: $-A$ is strongly dissipative with constant $m$ iff $A$ is strongly monotone. -/
theorem isStronglyDissipative_neg_iff_isStronglyMonotoneMultifunction {m : ℝ}
    {A : E → Set (StrongDual ℝ E)} :
    IsStronglyDissipative m (fun x ↦ -A x) ↔ IsStronglyMonotoneMultifunction m A := by
  rw [isStronglyDissipative_def, isStronglyMonotoneMultifunction_def,
    ← isRelaxedDissipative_neg_iff_isRelaxedMonotone,
    show (fun x : E ↦ -m * ‖x‖ ^ 2) = -(fun x : E ↦ m * ‖x‖ ^ 2) by ext x; simp [neg_mul]]
/-- Sign duality: $-A$ is dissipative iff $A$ is monotone. -/
theorem isDissipativeMultifunction_neg_iff_isMonotoneMultifunction {A : E → Set (StrongDual ℝ E)} :
    IsDissipativeMultifunction (fun x ↦ -A x) ↔ IsMonotoneMultifunction A := by
  rw [isDissipativeMultifunction_def, isMonotoneMultifunction_def,
    ← isRelaxedDissipative_neg_iff_isRelaxedMonotone]; simp
/-- Sign duality for relaxed monotonicity with constant $m > 0$. -/
theorem isRelaxedDissipative_pos_norm_sq_neg_iff_isRelaxedMonotoneWith {m : ℝ}
    {A : E → Set (StrongDual ℝ E)} :
    (0 < m ∧ IsRelaxedDissipative (-(fun x : E ↦ -m * ‖x‖ ^ 2)) (fun x ↦ -A x)) ↔
      IsRelaxedMonotoneWith m A := by
  rw [isRelaxedMonotoneWith_def, isRelaxedDissipative_neg_iff_isRelaxedMonotone]
/-- Directional hemicontinuity of $A : E \to \mathrm{StrongDual}\,\mathbb{R}\,E$. -/
def IsHemicontinuousOp (A : E → StrongDual ℝ E) : Prop :=
  ∀ u v w : E, Filter.Tendsto (fun t : ℝ ↦ A (u + t • (v - u)) w) (𝓝[>] 0) (𝓝 (A u w))
theorem isHemicontinuousOp_def (A : E → StrongDual ℝ E) : IsHemicontinuousOp A =
    (∀ u v w : E, Filter.Tendsto (fun t : ℝ ↦ A (u + t • (v - u)) w) (𝓝[>] 0) (𝓝 (A u w))) := rfl
@[simp, grind =] theorem isHemicontinuousOp_iff {A : E → StrongDual ℝ E} : IsHemicontinuousOp A ↔
    ∀ u v w : E, Filter.Tendsto (fun t : ℝ ↦ A (u + t • (v - u)) w) (𝓝[>] 0) (𝓝 (A u w)) := Iff.rfl
/-- Every constant operator $x \mapsto f$ is hemicontinuous. -/
theorem isHemicontinuousOp_const (f : StrongDual ℝ E) : IsHemicontinuousOp (fun _ : E ↦ f) :=
  fun _ _ _ ↦ tendsto_const_nhds
theorem IsHemicontinuousOp.neg {A : E → StrongDual ℝ E} (hA : IsHemicontinuousOp A) :
    IsHemicontinuousOp (fun x ↦ -A x) := fun u v w ↦ (hA u v w).neg
theorem IsHemicontinuousOp.add {A B : E → StrongDual ℝ E} (hA : IsHemicontinuousOp A)
    (hB : IsHemicontinuousOp B) : IsHemicontinuousOp (fun x ↦ A x + B x) :=
  fun u v w ↦ (hA u v w).add (hB u v w)
theorem IsHemicontinuousOp.sub {A B : E → StrongDual ℝ E} (hA : IsHemicontinuousOp A)
    (hB : IsHemicontinuousOp B) : IsHemicontinuousOp (fun x ↦ A x - B x) :=
  fun u v w ↦ (hA u v w).sub (hB u v w)
end DissipativeAndMonotone

/-! ### Effective domains, properness, and Gâteaux differentiability of convex functionals -/
section EffectiveDomain
variable {E : Type*}
/-- Effective domain $D(\varphi) = \{x \mid \varphi(x) < \top\}$ of an extended-real functional. -/
def effectiveDom (φ : E → EReal) : Set E := {x | φ x < ⊤}
theorem effectiveDom_def (φ : E → EReal) : effectiveDom φ = {x | φ x < ⊤} := rfl
@[simp, grind =] theorem mem_effectiveDom_iff {φ : E → EReal} {x : E} :
    x ∈ effectiveDom φ ↔ φ x < ⊤ := Iff.rfl
@[grind =] theorem mem_effectiveDom_iff_ne_top {φ : E → EReal} {x : E} :
    x ∈ effectiveDom φ ↔ φ x ≠ ⊤ := mem_effectiveDom_iff.trans lt_top_iff_ne_top
theorem effectiveDom_eq_setOf_ne_top (φ : E → EReal) : effectiveDom φ = {x | φ x ≠ ⊤} :=
  Set.ext fun _ ↦ mem_effectiveDom_iff_ne_top
@[simp] theorem effectiveDom_coe (f : E → ℝ) :
    effectiveDom (fun x ↦ (f x : EReal)) = Set.univ := by ext x; simp [EReal.coe_lt_top]
/-- Properness of $\varphi : E \to \mathrm{EReal}$: $D(\varphi) \ne \emptyset$ and never $\bot$. -/
def IsProperExtended (φ : E → EReal) : Prop := (effectiveDom φ).Nonempty ∧ ∀ x, φ x ≠ ⊥
theorem isProperExtended_def (φ : E → EReal) :
    IsProperExtended φ = ((effectiveDom φ).Nonempty ∧ ∀ x, φ x ≠ ⊥) := rfl
@[simp, grind =] theorem isProperExtended_iff {φ : E → EReal} :
    IsProperExtended φ ↔ (effectiveDom φ).Nonempty ∧ ∀ x, φ x ≠ ⊥ := Iff.rfl
/-- Characterization of `IsProperExtended` via `(∃ x, φ x ≠ ⊤) ∧ ∀ x, φ x ≠ ⊥`. -/
theorem isProperExtended_iff_exists_ne_top {φ : E → EReal} :
    IsProperExtended φ ↔ (∃ x, φ x ≠ ⊤) ∧ ∀ x, φ x ≠ ⊥ := by
  simp only [isProperExtended_iff, Set.Nonempty, mem_effectiveDom_iff, lt_top_iff_ne_top]
end EffectiveDomain

section GateauxAndConvexity
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
/-- Right-sided Gâteaux differentiability of $\varphi : E \to \mathbb{R}$ at $x$. -/
def HasRightGateauxDerivAt (φ : E → ℝ) (g : StrongDual ℝ E) (x : E) : Prop :=
  ∀ y : E, Filter.Tendsto (fun t : ℝ ↦ (φ (x + t • y) - φ x) / t) (𝓝[>] 0) (𝓝 (g y))
theorem hasRightGateauxDerivAt_def (φ : E → ℝ) (g : StrongDual ℝ E) (x : E) :
    HasRightGateauxDerivAt φ g x =
      (∀ y : E, Filter.Tendsto (fun t : ℝ ↦ (φ (x + t • y) - φ x) / t) (𝓝[>] 0) (𝓝 (g y))) := rfl
@[simp, grind =] theorem hasRightGateauxDerivAt_iff {φ : E → ℝ} {g : StrongDual ℝ E} {x : E} :
    HasRightGateauxDerivAt φ g x ↔
      ∀ y : E, Filter.Tendsto (fun t : ℝ ↦ (φ (x + t • y) - φ x) / t) (𝓝[>] 0) (𝓝 (g y)) := Iff.rfl
/-- Right-sided Gâteaux differentiability of $\varphi : E \to \mathrm{EReal}$ at $x$. -/
def HasExtendedGateauxDerivAt (φ : E → EReal) (g : StrongDual ℝ E) (x : E) : Prop :=
  x ∈ effectiveDom φ ∧ φ x ≠ ⊥ ∧ ∀ y : E,
    Filter.Tendsto (fun t : ℝ ↦ (φ (x + t • y) - φ x) / (t : EReal)) (𝓝[>] 0) (𝓝 (g y : EReal))
theorem hasExtendedGateauxDerivAt_def (φ : E → EReal) (g : StrongDual ℝ E) (x : E) :
    HasExtendedGateauxDerivAt φ g x = (x ∈ effectiveDom φ ∧ φ x ≠ ⊥ ∧ ∀ y : E, Filter.Tendsto
      (fun t : ℝ ↦ (φ (x + t • y) - φ x) / (t : EReal)) (𝓝[>] 0) (𝓝 (g y : EReal))) := rfl
@[simp, grind =] theorem hasExtendedGateauxDerivAt_iff {φ : E → EReal} {g : StrongDual ℝ E}
    {x : E} : HasExtendedGateauxDerivAt φ g x ↔ x ∈ effectiveDom φ ∧ φ x ≠ ⊥ ∧ ∀ y : E,
      Filter.Tendsto (fun t : ℝ ↦ (φ (x + t • y) - φ x) / (t : EReal)) (𝓝[>] 0) (𝓝 (g y : EReal)) :=
  Iff.rfl
/-- Coincidence of `HasExtendedGateauxDerivAt` and `HasRightGateauxDerivAt` on real functionals. -/
theorem hasExtendedGateauxDerivAt_coe_iff {f : E → ℝ} {g : StrongDual ℝ E} {x : E} :
    HasExtendedGateauxDerivAt (fun z ↦ (f z : EReal)) g x ↔ HasRightGateauxDerivAt f g x := by
  rw [hasExtendedGateauxDerivAt_iff, hasRightGateauxDerivAt_iff]
  simp only [mem_effectiveDom_iff, EReal.coe_lt_top, ne_eq, EReal.coe_ne_bot, not_false_eq_true,
    true_and, ← EReal.coe_sub, ← EReal.coe_div, EReal.tendsto_coe]

private lemma hasDerivAt_line_of_forall_hasRightGateauxDerivAt {φ : E → ℝ}
    {g : E → StrongDual ℝ E} (hg : ∀ x : E, HasRightGateauxDerivAt φ (g x) x) (x y : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ φ (x + s • (y - x))) (g (x + t • (y - x)) (y - x)) t := by
  set z : E := x + t • (y - x)
  rw [hasDerivAt_iff_tendsto_slope_zero, ← nhdsLT_sup_nhdsGT 0, tendsto_sup]
  have hshift (h : ℝ) : x + (t + h) • (y - x) = z + h • (y - x) := by
    dsimp only [z]; rw [add_smul, add_assoc]
  refine ⟨?_, (hg z (y - x)).congr fun h ↦ by rw [hshift, smul_eq_mul, inv_mul_eq_div]⟩
  have hneg_tend : Tendsto (fun h : ℝ ↦ -h) (𝓝[<] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨(continuous_neg.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans_eq (by simp),
      Filter.Eventually.mono self_mem_nhdsWithin fun h (hh : h < 0) ↦ neg_pos.mpr hh⟩
  have hleft := ((hg z (x - y)).comp hneg_tend).neg
  rw [← (g z).map_neg, neg_sub] at hleft
  refine hleft.congr fun h ↦ ?_; dsimp only [Function.comp_apply]
  rw [show z + (-h) • (x - y) = x + (t + h) • (y - x) by rw [hshift, neg_smul, ← smul_neg, neg_sub],
    smul_eq_mul, inv_mul_eq_div, div_neg, neg_neg]

/-- Three-way characterization of convexity for right-Gâteaux differentiable functionals. -/
theorem gateaux_convex_tfae {φ : E → ℝ} {g : E → StrongDual ℝ E}
    (hg : ∀ x : E, HasRightGateauxDerivAt φ (g x) x) :
    List.TFAE [ConvexOn ℝ Set.univ φ, ∀ x y : E, g x (y - x) ≤ φ y - φ x,
      ∀ x y : E, 0 ≤ (g y - g x) (y - x)] := by
  tfae_have 1 → 2 := fun hconv x y ↦ le_of_tendsto (hg x (y - x)) <| by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hle := hconv.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    rw [show (1 - t) • x + t • y = x + t • (y - x) by rw [sub_smul, one_smul, smul_sub]; abel,
      smul_eq_mul, smul_eq_mul] at hle
    rw [div_le_iff₀ ht.1]; nlinarith
  tfae_have 2 → 3 := fun hsub x y ↦ by
    have h2 := hsub y x; rw [show x - y = -(y - x) by abel, (g y).map_neg] at h2
    rw [sub_apply]; linarith [hsub x y]
  tfae_have 3 → 2 := fun hmono x y ↦ by
    let ψ : ℝ → ℝ := fun t ↦ φ (x + t • (y - x))
    let ψ' : ℝ → ℝ := fun t ↦ g (x + t • (y - x)) (y - x)
    have hderiv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t :=
      hasDerivAt_line_of_forall_hasRightGateauxDerivAt hg x y
    obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope ψ ψ' zero_lt_one
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) (fun t _ ↦ hderiv t)
    rw [show ψ 1 = φ y by simp [ψ], show ψ 0 = φ x by simp [ψ], sub_zero, div_one] at heq
    set zc : E := x + c • (y - x); have hm := hmono x zc
    rw [show zc - x = c • (y - x) by simp [zc], ContinuousLinearMap.map_smul, smul_eq_mul] at hm
    have hdiff := nonneg_of_mul_nonneg_right hm hc.1
    rw [sub_apply] at hdiff; dsimp only [ψ'] at heq; linarith
  tfae_have 2 → 1 := fun hsub ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    set z : E := a • x + b • y
    have hvec : a • (x - z) + b • (y - z) = 0 := by
      rw [smul_sub, smul_sub]
      calc a • x - a • z + (b • y - b • z) = (a • x + b • y) - (a + b) • z := by rw [add_smul]; abel
        _ = 0 := by rw [hab, one_smul]; dsimp only [z]; exact sub_self _
    have hlin : a * g z (x - z) + b * g z (y - z) = 0 := by
      calc a * g z (x - z) + b * g z (y - z) = g z (a • (x - z) + b • (y - z)) := by simp
        _ = 0 := by rw [hvec, map_zero]
    simp only [smul_eq_mul]
    have hcz : a * φ z + b * φ z = φ z := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hsub z x) ha, mul_le_mul_of_nonneg_left (hsub z y) hb]⟩
  tfae_finish

/-- Equivalence between convexity and the first-order Gâteaux subgradient inequality. -/
theorem convexOn_univ_iff_gateaux_subgradient {φ : E → ℝ} {g : E → StrongDual ℝ E}
    (hg : ∀ x : E, HasRightGateauxDerivAt φ (g x) x) :
    ConvexOn ℝ Set.univ φ ↔ ∀ x y : E, g x (y - x) ≤ φ y - φ x := (gateaux_convex_tfae hg).out 1 2
/-- Equivalence between convexity of $\varphi$ and monotonicity of its right-Gâteaux gradient. -/
theorem convexOn_univ_iff_gateaux_monotone {φ : E → ℝ} {g : E → StrongDual ℝ E}
    (hg : ∀ x : E, HasRightGateauxDerivAt φ (g x) x) :
    ConvexOn ℝ Set.univ φ ↔ ∀ x y : E, 0 ≤ (g y - g x) (y - x) := (gateaux_convex_tfae hg).out 1 3
/-- Equivalence between the first-order Gâteaux inequality and gradient monotonicity. -/
theorem gateaux_subgradient_iff_gateaux_monotone {φ : E → ℝ} {g : E → StrongDual ℝ E}
    (hg : ∀ x : E, HasRightGateauxDerivAt φ (g x) x) :
    (∀ x y : E, g x (y - x) ≤ φ y - φ x) ↔ ∀ x y : E, 0 ≤ (g y - g x) (y - x) :=
  (gateaux_convex_tfae hg).out 2 3
/-- Every globally convex right-Gâteaux differentiable $\varphi : E \to \mathbb{R}$ is lower
semicontinuous. -/
theorem lowerSemicontinuous_of_convexOn_of_hasRightGateauxDerivAt {φ : E → ℝ}
    {g : E → StrongDual ℝ E} (hconv : ConvexOn ℝ Set.univ φ)
    (hg : ∀ x : E, HasRightGateauxDerivAt φ (g x) x) : LowerSemicontinuous φ := fun x₀ a ha ↦ by
  have hsub := (convexOn_univ_iff_gateaux_subgradient hg).mp hconv
  have hcont : Continuous (fun y : E ↦ φ x₀ + g x₀ (y - x₀)) :=
    continuous_const.add ((g x₀).continuous.comp (continuous_id.sub continuous_const))
  have hat : a < φ x₀ + g x₀ (x₀ - x₀) := by simpa using ha
  filter_upwards [(isOpen_Ioi.preimage hcont).mem_nhds hat] with y (hy : a < φ x₀ + g x₀ (y - x₀))
  linarith [hsub x₀ y]
end GateauxAndConvexity

/-! ### Convex subdifferentials, Fenchel conjugates, and bipotentials -/
section SubdifferentialAndBipotential
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
/-- Normed-dual subdifferential membership: $\xi \in \partial \varphi(x)$ iff $\varphi(x) \ne \bot$,
$x \in D(\varphi)$, and $\langle \xi, y - x \rangle \le \varphi(y) - \varphi(x)$ for all $y$. -/
@[grind =] theorem mem_subdifferential_topDualPairing_iff {φ : E → EReal} {x : E}
    {ξ : StrongDual ℝ E} : ξ ∈ subdifferential (topDualPairing ℝ E).flip φ x ↔
      φ x ≠ ⊥ ∧ x ∈ effectiveDom φ ∧ ∀ y : E, (ξ (y - x) : EReal) ≤ φ y - φ x := by
  rw [mem_subdifferential_iff, mem_effectiveDom_iff_ne_top]
  refine and_congr_right fun hx_bot ↦ and_congr_right fun hx_top ↦ forall_congr' fun y ↦ ?_
  simp only [LinearMap.flip_apply, topDualPairing_apply]
  rw [(EReal.coe_toReal hx_top hx_bot).symm]; generalize φ y = z
  induction z using EReal.rec with
  | bot => rw [EReal.bot_sub, ← EReal.coe_add]; simp
  | coe s =>
    rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith
  | top => rw [EReal.top_sub_coe, ← EReal.coe_add]; simp
/-- Outside $D(\varphi)$, the convex subdifferential $\partial \varphi(x)$ is empty. -/
theorem subdifferential_topDualPairing_eq_empty_of_notMem_effectiveDom {φ : E → EReal} {x : E}
    (hx : x ∉ effectiveDom φ) : subdifferential (topDualPairing ℝ E).flip φ x = ∅ :=
  subdifferential_eq_empty_of_eq_top (topDualPairing ℝ E).flip (not_lt.mp hx |> top_le_iff.mp)
private lemma eventually_add_smul_mem_effectiveDom {φ : E → EReal} {x : E}
    (hx_int : x ∈ interior (effectiveDom φ)) (v : E) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ effectiveDom φ := by
  have hcont : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 := by fun_prop
  exact (by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds :
    Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x)).eventually (mem_interior_iff_mem_nhds.mp hx_int)
private lemma apply_ne_bot_of_convex_epigraph_of_mem_interior_effectiveDom {φ : E → EReal} {x : E}
    (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hx_int : x ∈ interior (effectiveDom φ)) (hx_bot : φ x ≠ ⊥) (z : E) : φ z ≠ ⊥ := by
  intro hz_bot; have hx_top : φ x ≠ ⊤ := lt_top_iff_ne_top.mp (interior_subset hx_int)
  obtain ⟨s, hsw, hs_pos⟩ := ((eventually_add_smul_mem_effectiveDom hx_int (x - z)).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  set w : E := x + s • (x - z)
  set rx : ℝ := (φ x).toReal; set M : ℝ := (φ w).toReal; set R : ℝ := ((1 + s) * (rx - 1) - M) / s
  have hs1 : 0 < 1 + s := by linarith [show 0 < s from hs_pos]
  have hab : s / (1 + s) + 1 / (1 + s) = 1 := by field_simp [hs1.ne']; ring
  have hcomb := hφ_conv (x := (z, R)) (y := (w, M)) (by simp [hz_bot] : φ z ≤ (R : EReal))
    (EReal.le_coe_toReal (lt_top_iff_ne_top.mp hsw))
    (div_nonneg (show 0 < s from hs_pos).le hs1.le) (div_nonneg zero_le_one hs1.le) hab
  have hpt : (s / (1 + s)) • z + (1 / (1 + s)) • w = x := by
    dsimp only [w]; rw [smul_add, smul_smul, show (1 / (1 + s)) * s = s / (1 + s) by ring, smul_sub]
    calc (s / (1 + s)) • z + ((1 / (1 + s)) • x + ((s / (1 + s)) • x - (s / (1 + s)) • z))
        = (s / (1 + s) + 1 / (1 + s)) • x := by rw [add_smul]; abel
      _ = x := by rw [hab, one_smul]
  have hval : (s / (1 + s)) * R + (1 / (1 + s)) * M = rx - 1 := by
    dsimp only [R]; field_simp [(show 0 < s from hs_pos).ne', hs1.ne']; ring
  change φ ((s / (1 + s)) • z + (1 / (1 + s)) • w) ≤
    (((s / (1 + s)) * R + (1 / (1 + s)) * M : ℝ) : EReal) at hcomb
  rw [hpt, hval, ← EReal.coe_toReal hx_top hx_bot, EReal.coe_le_coe_iff] at hcomb; linarith
/-- If $\varphi : E \to \mathrm{EReal}$ has convex real epigraph and is right-Gâteaux differentiable
at $x \in \mathrm{interior}(D(\varphi))$ with gradient $g$, then $\partial \varphi(x) = \{g\}$. -/
theorem subdifferential_eq_singleton_of_hasExtendedGateauxDerivAt {φ : E → EReal}
    {g : StrongDual ℝ E} {x : E} (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hx_int : x ∈ interior (effectiveDom φ)) (hderiv : HasExtendedGateauxDerivAt φ g x) :
    subdifferential (topDualPairing ℝ E).flip φ x = {g} := by
  have hx_bot : φ x ≠ ⊥ := hderiv.2.1; have hx_top : φ x ≠ ⊤ := lt_top_iff_ne_top.mp hderiv.1
  have hbot := apply_ne_bot_of_convex_epigraph_of_mem_interior_effectiveDom hφ_conv hx_int hx_bot
  have htend_real : ∀ v : E,
      Tendsto (fun t : ℝ ↦ ((φ (x + t • v)).toReal - (φ x).toReal) / t) (𝓝[>] 0) (𝓝 (g v)) :=
    fun v ↦ EReal.tendsto_coe.mp <| (hderiv.2.2 v).congr' <| by
      filter_upwards [eventually_add_smul_mem_effectiveDom hx_int v] with t ht
      rw [EReal.coe_div, EReal.coe_sub, EReal.coe_toReal (lt_top_iff_ne_top.mp ht) (hbot _),
        EReal.coe_toReal hx_top hx_bot]
  have hg_mem : g ∈ subdifferential (topDualPairing ℝ E).flip φ x := by
    rw [mem_subdifferential_iff_forall_toReal_add_le (topDualPairing ℝ E).flip hbot hx_top]
    intro y hy_top; simp only [LinearMap.flip_apply, topDualPairing_apply]
    have hev_le : ∀ᶠ t : ℝ in 𝓝[>] 0,
        ((φ (x + t • (y - x))).toReal - (φ x).toReal) / t ≤ (φ y).toReal - (φ x).toReal := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hcomb : (1 - t) • x + t • y = x + t • (y - x) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      have hc := hcomb ▸ le_coe_of_convex_epigraph hφ_conv hx_top hy_top (sub_nonneg.mpr ht.2.le)
        ht.1.le (sub_add_cancel 1 t)
      have hreal : (φ (x + t • (y - x))).toReal ≤ (1 - t) * (φ x).toReal + t * (φ y).toReal := by
        simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal hc (hbot _) (EReal.coe_ne_top _)
      rw [div_le_iff₀ ht.1]; nlinarith
    linarith [le_of_tendsto (htend_real (y - x)) hev_le]
  ext ξ; rw [Set.mem_singleton_iff]
  refine ⟨fun hξ ↦ ContinuousLinearMap.ext fun v ↦ ?_, fun h ↦ h ▸ hg_mem⟩
  have hle_dir : ∀ u : E, ξ u ≤ g u := fun u ↦ ge_of_tendsto (htend_real u) <| by
    filter_upwards [eventually_add_smul_mem_effectiveDom hx_int u,
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)] with t ht ht_pos
    have hle := toReal_add_le_toReal_of_mem_subdifferential (topDualPairing ℝ E).flip hξ
      (lt_top_iff_ne_top.mp ht)
    simp only [LinearMap.flip_apply, topDualPairing_apply, add_sub_cancel_left,
      ContinuousLinearMap.map_smul, smul_eq_mul] at hle
    rw [le_div_iff₀ (show 0 < t from ht_pos)]; linarith
  have h2 := hle_dir (-v); rw [ξ.map_neg, g.map_neg] at h2; linarith [hle_dir v]

/-- The convex subdifferential $\partial \varphi$ is a monotone multifunction. -/
theorem isMonotoneMultifunction_subdifferential (φ : E → EReal) :
    IsMonotoneMultifunction (subdifferential (topDualPairing ℝ E).flip φ) := by
  rw [isMonotoneMultifunction_iff]; intro x y ζx ζy hζx hζy
  have hmono := apply_le_apply_of_mem_subdifferential (topDualPairing ℝ E).flip hζx hζy
  simp only [LinearMap.flip_apply, topDualPairing_apply, sub_apply] at hmono ⊢; linarith
/-- Equivalently, $-\partial \varphi$ is a dissipative multifunction. -/
theorem isDissipativeMultifunction_neg_subdifferential (φ : E → EReal) :
    IsDissipativeMultifunction (fun x ↦ -subdifferential (topDualPairing ℝ E).flip φ x) :=
  isDissipativeMultifunction_neg_iff_isMonotoneMultifunction.mpr
    (isMonotoneMultifunction_subdifferential φ)
/-- Properness, convex epigraph, and lower semicontinuity of $\varphi^*$ on $E^*$. -/
theorem fenchelConjugate_dual_isProperExtended_convex_lsc {φ : E → EReal}
    (hφ_proper : IsProperExtended φ) (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuous φ) :
    IsProperExtended (fenchelConjugate (topDualPairing ℝ E).flip φ) ∧
      Convex ℝ {p : StrongDual ℝ E × ℝ |
        fenchelConjugate (topDualPairing ℝ E).flip φ p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous (fenchelConjugate (topDualPairing ℝ E).flip φ) :=
  let ⟨hp, hc, hl⟩ := fenchelConjugate_topDualPairing_proper_convex_lsc
    (isProperExtended_iff_exists_ne_top.mp hφ_proper) hφ_conv hφ_lsc
  ⟨isProperExtended_iff_exists_ne_top.mpr hp, hc, hl⟩
/-- Fenchel–Young inequality $\langle \xi, x \rangle \le \varphi(x) + \varphi^*(\xi)$. -/
theorem le_add_fenchelConjugate_dual {φ : E → EReal} (hφ_proper : IsProperExtended φ)
    (x : E) (ξ : StrongDual ℝ E) :
    (ξ x : EReal) ≤ φ x + fenchelConjugate (topDualPairing ℝ E).flip φ ξ :=
  le_add_fenchelConjugate_topDualPairing_of_proper
    (isProperExtended_iff_exists_ne_top.mp hφ_proper) x ξ
/-- Three-way Fenchel–Young subdifferential reciprocity for proper, convex, l.s.c. $\varphi$. -/
theorem subdifferential_dual_fenchelConjugate_iff {φ : E → EReal}
    (hφ_proper : IsProperExtended φ) (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuous φ) (x : E) (ξ : StrongDual ℝ E) :
    (ξ ∈ subdifferential (topDualPairing ℝ E).flip φ x ↔ NormedSpace.inclusionInDoubleDual ℝ E x ∈
        subdifferential (topDualPairing ℝ (StrongDual ℝ E)).flip
          (fenchelConjugate (topDualPairing ℝ E).flip φ) ξ) ∧
      (NormedSpace.inclusionInDoubleDual ℝ E x ∈ subdifferential
          (topDualPairing ℝ (StrongDual ℝ E)).flip
          (fenchelConjugate (topDualPairing ℝ E).flip φ) ξ ↔
        φ x + fenchelConjugate (topDualPairing ℝ E).flip φ ξ = (ξ x : EReal)) :=
  subdifferential_fenchelConjugate_topDualPairing_reciprocity hφ_conv hφ_lsc hφ_proper.2 x ξ
/-- Characterization of `IsDualBipotential` phrased via `effectiveDom`. -/
theorem isDualBipotential_iff_effectiveDom {b : E → StrongDual ℝ E → EReal} :
    IsDualBipotential E b ↔ ((∀ x ξ, b x ξ ≠ ⊥) ∧
      (∀ x, (effectiveDom (b x)).Nonempty →
        Convex ℝ {p : StrongDual ℝ E × ℝ | b x p.1 ≤ (p.2 : EReal)} ∧ LowerSemicontinuous (b x)) ∧
      (∀ ξ, (effectiveDom (fun x ↦ b x ξ)).Nonempty →
        Convex ℝ {p : E × ℝ | b p.1 ξ ≤ (p.2 : EReal)} ∧ LowerSemicontinuous (fun x ↦ b x ξ))) ∧
      (∀ x ξ, (ξ x : EReal) ≤ b x ξ) ∧ (∀ x ξ,
        (ξ ∈ subdifferential (topDualPairing ℝ E).flip (fun x' ↦ b x' ξ) x ↔
          NormedSpace.inclusionInDoubleDual ℝ E x ∈
            subdifferential (topDualPairing ℝ (StrongDual ℝ E)).flip (fun ξ' ↦ b x ξ') ξ) ∧
        (NormedSpace.inclusionInDoubleDual ℝ E x ∈
            subdifferential (topDualPairing ℝ (StrongDual ℝ E)).flip (fun ξ' ↦ b x ξ') ξ ↔
          b x ξ = (ξ x : EReal))) := by
  rw [isDualBipotential_iff]; simp only [Set.Nonempty, mem_effectiveDom_iff, lt_top_iff_ne_top]
end SubdifferentialAndBipotential

/-! ### Partial Clarke generalized derivatives, Clarke subdifferentials, and weak-$^*$ properties -/
section PartialClarkePi
variable {ι : Type*} [DecidableEq ι] {E : ι → Type*}
section DirDeriv
variable [∀ i, TopologicalSpace (E i)] [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
/-- Partial Clarke generalized directional derivative $h^0_{,k}(x; y_k)$ in the $k$-th variable. -/
def partialClarkeDirDeriv (h : (∀ i, E i) → ℝ) (k : ι) (x : ∀ i, E i) (yk : E k) : ℝ :=
  clarkeDirDeriv (fun zk ↦ h (Function.update x k zk)) (x k) yk
theorem partialClarkeDirDeriv_def (h : (∀ i, E i) → ℝ) (k : ι) (x : ∀ i, E i) (yk : E k) :
    partialClarkeDirDeriv h k x yk =
      clarkeDirDeriv (fun zk ↦ h (Function.update x k zk)) (x k) yk := rfl
@[simp, grind =] theorem partialClarkeDirDeriv_zero_right (h : (∀ i, E i) → ℝ) (k : ι)
    (x : ∀ i, E i) : partialClarkeDirDeriv h k x 0 = 0 := by
  rw [partialClarkeDirDeriv_def, clarkeDirDeriv_zero_right]
end DirDeriv
section Subdiff
variable [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
/-- Partial Clarke subdifferential $\partial_C^k h(x)$ with respect to the $k$-th variable. -/
def partialClarkeSubdiff (h : (∀ i, E i) → ℝ) (k : ι) (x : ∀ i, E i) : Set (StrongDual ℝ (E k)) :=
  clarkeSubdiff (fun zk ↦ h (Function.update x k zk)) (x k)
theorem partialClarkeSubdiff_def (h : (∀ i, E i) → ℝ) (k : ι) (x : ∀ i, E i) :
    partialClarkeSubdiff h k x = clarkeSubdiff (fun zk ↦ h (Function.update x k zk)) (x k) := rfl
@[simp, grind =] theorem mem_partialClarkeSubdiff_iff {h : (∀ i, E i) → ℝ} {k : ι} {x : ∀ i, E i}
    {ξ : StrongDual ℝ (E k)} : ξ ∈ partialClarkeSubdiff h k x ↔
      ∀ yk : E k, ξ yk ≤ partialClarkeDirDeriv h k x yk := by
  rw [partialClarkeSubdiff_def, mem_clarkeSubdiff_iff]; rfl
end Subdiff
end PartialClarkePi

section PartialClarkeSnd
variable {E₁ E₂ : Type*}
section DirDeriv
variable [TopologicalSpace E₂] [AddCommGroup E₂] [Module ℝ E₂]
/-- Partial Clarke generalized directional derivative $h^0_{,2}(x_1, x_2; y_2)$ in $E_2$. -/
def partialClarkeDirDerivSnd (h : E₁ → E₂ → ℝ) (x₁ : E₁) (x₂ y₂ : E₂) : ℝ :=
  clarkeDirDeriv (h x₁) x₂ y₂
theorem partialClarkeDirDerivSnd_def (h : E₁ → E₂ → ℝ) (x₁ : E₁) (x₂ y₂ : E₂) :
    partialClarkeDirDerivSnd h x₁ x₂ y₂ = clarkeDirDeriv (h x₁) x₂ y₂ := rfl
@[simp, grind =] theorem partialClarkeDirDerivSnd_zero_right (h : E₁ → E₂ → ℝ) (x₁ : E₁) (x₂ : E₂) :
    partialClarkeDirDerivSnd h x₁ x₂ 0 = 0 := by
  rw [partialClarkeDirDerivSnd_def, clarkeDirDeriv_zero_right]
end DirDeriv
section Subdiff
variable [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
/-- Partial Clarke subdifferential $\partial_C^2 h(x_1, x_2)$ in the second variable $E_2$. -/
def partialClarkeSubdiffSnd (h : E₁ → E₂ → ℝ) (x₁ : E₁) (x₂ : E₂) : Set (StrongDual ℝ E₂) :=
  clarkeSubdiff (h x₁) x₂
theorem partialClarkeSubdiffSnd_def (h : E₁ → E₂ → ℝ) (x₁ : E₁) (x₂ : E₂) :
    partialClarkeSubdiffSnd h x₁ x₂ = clarkeSubdiff (h x₁) x₂ := rfl
@[simp, grind =] theorem mem_partialClarkeSubdiffSnd_iff {h : E₁ → E₂ → ℝ} {x₁ : E₁} {x₂ : E₂}
    {ξ : StrongDual ℝ E₂} : ξ ∈ partialClarkeSubdiffSnd h x₁ x₂ ↔
      ∀ y₂ : E₂, ξ y₂ ≤ partialClarkeDirDerivSnd h x₁ x₂ y₂ := by
  rw [partialClarkeSubdiffSnd_def, mem_clarkeSubdiff_iff]; rfl
end Subdiff
end PartialClarkeSnd

section ClarkeProperties
variable {E : Type*} [SeminormedAddCommGroup E]
private lemma lipschitzOnWith_toNNReal_of_norm_sub {h : E → ℝ} {U : Set E} {c : ℝ}
    (hc : 0 ≤ c) (hlip : ∀ z ∈ U, ∀ y ∈ U, |h z - h y| ≤ c * ‖z - y‖) :
    LipschitzOnWith c.toNNReal h U :=
  LipschitzOnWith.of_dist_le_mul fun z hz y hy ↦ by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal c hc]; exact hlip z hz y hy
variable [NormedSpace ℝ E]
/-- Local norm-Lipschitz bound $|h^0(x; y)| \le c_x \|y\|$ near $x$ with $0 \le c_x$. -/
theorem abs_clarkeDirDeriv_le_of_nhds_norm_sub {h : E → ℝ} {x : E} {c : ℝ} (hc : 0 ≤ c)
    (hU : ∃ U ∈ 𝓝 x, ∀ z ∈ U, ∀ w ∈ U, |h z - h w| ≤ c * ‖z - w‖) (y : E) :
    |clarkeDirDeriv h x y| ≤ c * ‖y‖ :=
  let ⟨U, hUx, hlip⟩ := hU; Real.coe_toNNReal c hc ▸ abs_clarkeDirDeriv_le_of_nhds_lipschitzOnWith
    ⟨U, hUx, lipschitzOnWith_toNNReal_of_norm_sub hc hlip⟩ y
/-- Combined properties of $h^0(x; y)$ for locally Lipschitz $h : E \to \mathbb{R}$. -/
theorem clarkeDirDeriv_locallyLipschitz_properties {h : E → ℝ} (hh : LocallyLipschitz h) :
    (∀ (x y : E) {c : ℝ}, 0 < c → clarkeDirDeriv h x (c • y) = c * clarkeDirDeriv h x y) ∧
      (∀ x y₁ y₂ : E,
        clarkeDirDeriv h x (y₁ + y₂) ≤ clarkeDirDeriv h x y₁ + clarkeDirDeriv h x y₂) ∧
      (∀ {x : E} {cx : ℝ}, 0 ≤ cx → (∃ U ∈ 𝓝 x, ∀ z ∈ U, ∀ w ∈ U, |h z - h w| ≤ cx * ‖z - w‖) →
        ∀ y : E, |clarkeDirDeriv h x y| ≤ cx * ‖y‖) ∧
      UpperSemicontinuous (fun p : E × E ↦ clarkeDirDeriv h p.1 p.2) ∧
      (∀ x y : E, clarkeDirDeriv (-h) x y = clarkeDirDeriv h x (-y)) :=
  ⟨fun x y _ hc ↦ clarkeDirDeriv_smul_pos_of_locallyLipschitz hh x y hc,
    clarkeDirDeriv_add_le_of_locallyLipschitz hh,
    fun hc hU y ↦ abs_clarkeDirDeriv_le_of_nhds_norm_sub hc hU y,
    upperSemicontinuous_clarkeDirDeriv_of_locallyLipschitz hh, clarkeDirDeriv_neg_left h⟩
/-- Dual norm bound $\|\zeta\| \le c_x$ for $\zeta \in \partial_C h(x)$ near $x$ ($0 \le c_x$). -/
theorem norm_le_of_mem_clarkeSubdiff_of_nhds_norm_sub {h : E → ℝ} {x : E} {c : ℝ} (hc : 0 ≤ c)
    (hU : ∃ U ∈ 𝓝 x, ∀ z ∈ U, ∀ w ∈ U, |h z - h w| ≤ c * ‖z - w‖)
    {ζ : StrongDual ℝ E} (hζ : ζ ∈ clarkeSubdiff h x) : ‖ζ‖ ≤ c :=
  let ⟨U, hUx, hlip⟩ := hU; Real.coe_toNNReal c hc ▸
    norm_le_of_mem_clarkeSubdiff_of_nhds_lipschitzOnWith
      ⟨U, hUx, lipschitzOnWith_toNNReal_of_norm_sub hc hlip⟩ hζ
/-- Existence of $\zeta \in \partial_C h(x)$ attaining $\langle \zeta, y \rangle = h^0(x; y)$. -/
theorem exists_mem_clarkeSubdiff_apply_eq_of_locallyLipschitz {h : E → ℝ} (hh : LocallyLipschitz h)
    (x y : E) : ∃ ζ ∈ clarkeSubdiff h x, ζ y = clarkeDirDeriv h x y :=
  exists_mem_clarkeSubdiff_apply_eq isOpen_univ (locallyLipschitzOn_univ.mpr hh) (mem_univ x) y
/-- Combined properties of $\partial_C h(x)$ for locally Lipschitz $h : E \to \mathbb{R}$. -/
theorem clarkeSubdiff_locallyLipschitz_properties {h : E → ℝ} (hh : LocallyLipschitz h) :
    (∀ x : E, (clarkeSubdiff h x).Nonempty ∧ Convex ℝ (clarkeSubdiff h x) ∧
        IsCompact (StrongDual.toWeakDual '' clarkeSubdiff h x)) ∧
      (∀ {x : E} {cx : ℝ}, 0 ≤ cx → (∃ U ∈ 𝓝 x, ∀ z ∈ U, ∀ w ∈ U, |h z - h w| ≤ cx * ‖z - w‖) →
        ∀ ζ ∈ clarkeSubdiff h x, ‖ζ‖ ≤ cx) ∧
      (∀ x y : E, IsGreatest ((fun ζ : StrongDual ℝ E ↦ ζ y) '' clarkeSubdiff h x)
        (clarkeDirDeriv h x y)) ∧
      IsClosed {p : E × WeakDual ℝ E | p.2.toStrongDual ∈ clarkeSubdiff h p.1} ∧
      (∀ {x : E} {W : Set (WeakDual ℝ E)}, IsOpen W →
        StrongDual.toWeakDual '' clarkeSubdiff h x ⊆ W →
        ∀ᶠ z in 𝓝 x, StrongDual.toWeakDual '' clarkeSubdiff h z ⊆ W) :=
  ⟨fun x ↦ ⟨nonempty_clarkeSubdiff isOpen_univ (locallyLipschitzOn_univ.mpr hh) (mem_univ x),
      convex_clarkeSubdiff h x, isCompact_toWeakDual_clarkeSubdiff_of_locallyLipschitz hh x⟩,
    fun hc hU _ hζ ↦ norm_le_of_mem_clarkeSubdiff_of_nhds_norm_sub hc hU hζ,
    isGreatest_eval_clarkeSubdiff_of_locallyLipschitz hh,
    isClosed_graph_toWeakDual_clarkeSubdiff hh,
    fun hW hxW ↦ eventually_toWeakDual_clarkeSubdiff_subset_of_isOpen hh hW hxW⟩
end ClarkeProperties

/-! ### Mosco's equilibrium alternative: repaired theorem and global-domain counterexample -/
section MoscoAlternative
private lemma nonempty_inter_ne_top_of_effectiveDom {E : Type*} {K : Set E} {φ : E → EReal}
    (hdom : (effectiveDom φ ∩ K).Nonempty) : (K ∩ {x | φ x ≠ ⊤}).Nonempty :=
  let ⟨x, hxφ, hxK⟩ := hdom; ⟨x, hxK, lt_top_iff_ne_top.mp hxφ⟩
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]
/-- Repaired Mosco equilibrium alternative on a nonempty compact convex subset $K \subseteq E$. -/
theorem mosco_alternative_repaired {K : Set E} {φ : E → EReal} {g h : E → E → ℝ}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hφ_proper : IsProperExtended φ) (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuous φ) (hdom : (effectiveDom φ ∩ K).Nonempty)
    (hgh : ∀ x ∈ K, ∀ y ∈ K, h x y ≤ g x y) (hconv : ∀ x ∈ K, ConvexOn ℝ K (h x))
    (husc : ∀ y ∈ K, UpperSemicontinuousOn (fun x ↦ g x y) K) (a : ℝ) :
    (∃ x₀ ∈ effectiveDom φ ∩ K, ∀ y ∈ K, (a : EReal) ≤ (g x₀ y : EReal) + φ y - φ x₀) ∨
      (∃ y₀ ∈ effectiveDom φ ∩ K, h y₀ y₀ < a) :=
  (mosco_equilibrium_alternative hK_ne hK_comp hK_conv hφ_proper.2 hφ_conv hφ_lsc
    (nonempty_inter_ne_top_of_effectiveDom hdom) hgh hconv husc a).imp
    (fun ⟨x₀, hx₀K, hx₀_top, hall⟩ ↦ ⟨x₀, ⟨lt_top_iff_ne_top.mpr hx₀_top, hx₀K⟩, hall⟩)
    (fun ⟨y₀, hy₀K, hy₀_top, hlt⟩ ↦ ⟨y₀, ⟨lt_top_iff_ne_top.mpr hy₀_top, hy₀K⟩, hlt⟩)
/-- Real-representative (`toReal`) form of `mosco_alternative_repaired` on $D(\varphi) \cap K$. -/
theorem mosco_alternative_repaired_toReal {K : Set E} {φ : E → EReal} {g h : E → E → ℝ}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hφ_proper : IsProperExtended φ) (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuous φ) (hdom : (effectiveDom φ ∩ K).Nonempty)
    (hgh : ∀ x ∈ K, ∀ y ∈ K, h x y ≤ g x y) (hconv : ∀ x ∈ K, ConvexOn ℝ K (h x))
    (husc : ∀ y ∈ K, UpperSemicontinuousOn (fun x ↦ g x y) K) (a : ℝ) :
    (∃ x₀ ∈ effectiveDom φ ∩ K,
        ∀ y ∈ effectiveDom φ ∩ K, a ≤ g x₀ y + (φ y).toReal - (φ x₀).toReal) ∨
      (∃ y₀ ∈ effectiveDom φ ∩ K, h y₀ y₀ < a) :=
  (mosco_equilibrium_alternative_toReal hK_ne hK_comp hK_conv hφ_proper.2 hφ_conv hφ_lsc
    (nonempty_inter_ne_top_of_effectiveDom hdom) hgh hconv husc a).imp
    (fun ⟨x₀, hx₀K, hx₀_top, hall⟩ ↦ ⟨x₀, ⟨lt_top_iff_ne_top.mpr hx₀_top, hx₀K⟩,
      fun y ⟨hy_dom, hyK⟩ ↦ hall y hyK (lt_top_iff_ne_top.mp hy_dom)⟩)
    (fun ⟨y₀, hy₀K, hy₀_top, hlt⟩ ↦ ⟨y₀, ⟨lt_top_iff_ne_top.mpr hy₀_top, hy₀K⟩, hlt⟩)
/-- Global-$E$ Mosco equilibrium alternative when $\varphi(y) = \top$ for every $y \notin K$. -/
theorem mosco_alternative_global_of_dom_subset {K : Set E} {φ : E → EReal} {g h : E → E → ℝ}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hφ_proper : IsProperExtended φ) (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuous φ) (hdom : (effectiveDom φ ∩ K).Nonempty)
    (hcompl : ∀ y, y ∉ K → φ y = ⊤) (hgh : ∀ x ∈ K, ∀ y ∈ K, h x y ≤ g x y)
    (hconv : ∀ x ∈ K, ConvexOn ℝ K (h x))
    (husc : ∀ y ∈ K, UpperSemicontinuousOn (fun x ↦ g x y) K) (a : ℝ) :
    (∃ x₀ ∈ effectiveDom φ ∩ K, ∀ y : E, (a : EReal) ≤ (g x₀ y : EReal) + φ y - φ x₀) ∨
      (∃ y₀ ∈ effectiveDom φ ∩ K, h y₀ y₀ < a) :=
  (mosco_equilibrium_alternative_of_eq_top_compl hK_ne hK_comp hK_conv hφ_proper.2 hφ_conv hφ_lsc
    (nonempty_inter_ne_top_of_effectiveDom hdom) hcompl hgh hconv husc a).imp
    (fun ⟨x₀, hx₀K, hx₀_top, hall⟩ ↦ ⟨x₀, ⟨lt_top_iff_ne_top.mpr hx₀_top, hx₀K⟩, hall⟩)
    (fun ⟨y₀, hy₀K, hy₀_top, hlt⟩ ↦ ⟨y₀, ⟨lt_top_iff_ne_top.mpr hy₀_top, hy₀K⟩, hlt⟩)
/-- Equilibrium existence on $K$ at $a = 0$ when $0 \le h(x, x)$ on $D(\varphi) \cap K$. -/
theorem exists_mosco_equilibrium_repaired {K : Set E} {φ : E → EReal} {g h : E → E → ℝ}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hφ_proper : IsProperExtended φ) (hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hφ_lsc : LowerSemicontinuous φ) (hdom : (effectiveDom φ ∩ K).Nonempty)
    (hgh : ∀ x ∈ K, ∀ y ∈ K, h x y ≤ g x y) (hconv : ∀ x ∈ K, ConvexOn ℝ K (h x))
    (husc : ∀ y ∈ K, UpperSemicontinuousOn (fun x ↦ g x y) K)
    (hdiag : ∀ x ∈ effectiveDom φ ∩ K, 0 ≤ h x x) :
    ∃ x₀ ∈ effectiveDom φ ∩ K, ∀ y ∈ K, (0 : EReal) ≤ (g x₀ y : EReal) + φ y - φ x₀ :=
  (mosco_alternative_repaired hK_ne hK_comp hK_conv hφ_proper hφ_conv hφ_lsc hdom
    hgh hconv husc 0).resolve_right fun ⟨y₀, hy₀, hlt⟩ ↦ not_lt_of_ge (hdiag y₀ hy₀) hlt
end MoscoAlternative

section MoscoErrataCounterexample
/-- Counterexample refuting unrestricted global quantification (`∀ y : E`) in Mosco's equilibrium
alternative when $D(\varphi) \not\subseteq K$: on $E = \mathbb{R}$, $K = [0, 1]$,
$\varphi \equiv 0$, $g(x, y) = h(x, y) = y - x$, and $a = 0$, every global convexity and
semicontinuity hypothesis holds, yet neither branch of the unrestricted global alternative holds. -/
theorem not_mosco_alternative_unrestricted_global :
    let K : Set ℝ := Set.Icc 0 1; let φ : ℝ → EReal := fun _ ↦ 0
    let g : ℝ → ℝ → ℝ := fun x y ↦ y - x; let h : ℝ → ℝ → ℝ := fun x y ↦ y - x
    K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ IsProperExtended φ ∧
      Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ (p.2 : EReal)} ∧ LowerSemicontinuous φ ∧
      (effectiveDom φ ∩ K).Nonempty ∧ (∀ x y : ℝ, h x y ≤ g x y) ∧
      (∀ x : ℝ, ConvexOn ℝ Set.univ (h x)) ∧ (∀ y : ℝ, UpperSemicontinuous (fun x ↦ g x y)) ∧
      ¬ ((∃ x₀ ∈ effectiveDom φ ∩ K, ∀ y : ℝ, (0 : EReal) ≤ (g x₀ y : EReal) + φ y - φ x₀) ∨
          (∃ y₀ : ℝ, h y₀ y₀ < 0)) := by
  obtain ⟨hK_ne, hK_comp, hK_conv, hbot, hφ_conv, hlsc, _, hgh, hconv, husc, hdiag, hno_eq⟩ :=
    not_mosco_equilibrium_global_without_domain_subset
  refine ⟨hK_ne, hK_comp, hK_conv, ⟨⟨0, EReal.coe_lt_top 0⟩, hbot⟩, hφ_conv, hlsc,
    ⟨0, EReal.coe_lt_top 0, Set.left_mem_Icc.mpr zero_le_one⟩, hgh, hconv, husc, ?_⟩
  rintro (⟨x₀, ⟨_, hx₀K⟩, hall⟩ | ⟨y₀, hlt⟩)
  · exact hno_eq ⟨x₀, hx₀K, hall⟩
  · exact hdiag y₀ hlt
end MoscoErrataCounterexample

end Papers.arxiv_2207_07076
