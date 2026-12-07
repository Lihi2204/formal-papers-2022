module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maali Alkadhem, Misha Feigin,
   "Commutativity equations and their trigonometric solutions", arXiv:2210.03111,
   https://arxiv.org/abs/2210.03111, DOI: https://doi.org/10.1098/rspa.2024.0168. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Papers.arxiv_2210_03111.PrepotentialDefs
public import Papers.arxiv_2210_03111.VSystemRelations

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Relation Between Euclidean Trigonometric V-Systems and Complex Euclidean V-Systems

This module formalizes Subsection 4.2 (together with two-dimensional reducible-subsystem
orthogonality and unit-multiplicity collinear-weight positivity) of Maali Alkadhem and Misha
Feigin, *Commutativity equations and their trigonometric solutions* (`arXiv:2210.03111v1`),
under standard Lean axioms:

1. Unit multiplicities $c \equiv 1$ satisfy $C_\delta^{\alpha_0} \neq 0$ whenever $\mathcal{A}$
   belongs to a full-rank lattice (or whenever collinear vectors differ at most by a sign).
2. Any reducible two-dimensional subsystem $\mathcal{A} \cap \pi = \mathcal{B}_1 \sqcup
   \mathcal{B}_2$ satisfying the two-plane exterior-bivector identity splits into orthogonal lines.
3. If $F(x) = \sum_{\alpha \in \mathcal{A}} (\alpha, x)^2 \log(\alpha, x)$ satisfies the
   commutativity equations and $\mathcal{A}$ is irreducible and spans $\mathbb{C}^N$, then
   $\mathcal{A}$ is a (rational) complex Euclidean $\vee$-system and reducible two-dimensional
   subsystems have orthogonal component lines.
4. Rescaling an irreducible Euclidean trigonometric $\vee$-system $(\mathcal{A}, c)$ by
   $\sqrt{c_\alpha}$ yields a (rational) complex Euclidean $\vee$-system.

## Source correspondence

- Lattice collinear weights (`main.tex:233-249`)
- Subsection `\label{section.Euclid+Complex.1}`, logarithmic prepotential proposition, two-plane
  identity, and reducible two-plane orthogonality (`main.tex:1021-1055`)
- Rescaling proposition $\sqrt{c_\alpha}\, \alpha$ (`main.tex:1063-1076`)
-/

public section

namespace Papers.arxiv_2210_03111

open Filter Topology
open scoped BigOperators Matrix

noncomputable section

/-! ### Unit Collinear Weights and Two-Dimensional Subsystem Orthogonality -/

section TwoDimOrthogonality

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- When $0 \notin \mathcal{A}$ and $\mathcal{A}$ belongs to a full-rank lattice of $V$, unit
multiplicities $c \equiv 1$ have non-vanishing collinear weights $C_\delta^{\alpha_0} \neq 0$. -/
theorem hasNonzeroCollinearWeights_one_of_belongsToFullRankLattice {A : Finset V}
    (h0 : ∀ α ∈ A, α ≠ 0) (hlat : BelongsToFullRankLattice A) :
    HasNonzeroCollinearWeights A (fun _ ↦ 1) := by
  rcases (belongsToFullRankLattice_iff A).mp hlat with ⟨b, hb⟩
  rw [hasNonzeroCollinearWeights_iff]
  intro α _ δ hδ hδne α₀ hα₀mem
  rcases mem_collinearSet.mp hα₀mem with ⟨hα₀A, hα₀col⟩
  have hα₀ : α₀ ≠ 0 := h0 α₀ hα₀A
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.mp
    (fun h : b.repr α₀ = 0 ↦ hα₀ (b.repr.injective (by simpa using h)))
  obtain ⟨m₀, hm₀⟩ := hb α₀ hα₀A i
  have hm₀C : (m₀ : ℂ) ≠ 0 := hm₀ ▸ hi
  let r : V → ℝ := fun γ ↦ (collinearRatio α₀ γ).re
  have hr : ∀ γ ∈ δ, collinearRatio α₀ γ = (r γ : ℂ) ∧ r γ ≠ 0 := by
    intro γ hγ
    rcases mem_collinearSet.mp (hδ hγ) with ⟨hγA, hγcol⟩
    rcases (isCollinear_iff γ α₀).mp (hγcol.trans hα₀col.symm) with ⟨k, hk0, hγeq⟩
    obtain ⟨mγ, hmγ⟩ := hb γ hγA i
    have hcoord : (mγ : ℂ) = k * (m₀ : ℂ) := by
      simpa [hmγ, hm₀] using congrArg (fun v ↦ b.repr v i) hγeq
    have hk_eq : k = (((mγ : ℝ) / (m₀ : ℝ) : ℝ) : ℂ) := by
      push_cast; exact eq_div_of_mul_eq hm₀C hcoord.symm
    have hcr : collinearRatio α₀ γ = (((mγ : ℝ) / (m₀ : ℝ) : ℝ) : ℂ) := by
      rw [collinearRatio_spec hα₀ hγeq, hk_eq]
    have hre : r γ = (mγ : ℝ) / (m₀ : ℝ) := by simp [r, hcr]
    exact ⟨by rw [hcr, hre], fun h0r ↦ hk0 (by rw [hk_eq, ← hre, h0r, Complex.ofReal_zero])⟩
  rw [collinearWeight_apply, show ∑ γ ∈ δ, (1 : ℂ) * (collinearRatio α₀ γ) ^ 2 =
      ((∑ γ ∈ δ, r γ ^ 2 : ℝ) : ℂ) by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun γ hγ ↦ by rw [(hr γ hγ).1, one_mul, Complex.ofReal_pow]]
  exact Complex.ofReal_ne_zero.mpr
    (Finset.sum_pos (fun γ hγ ↦ sq_pos_of_ne_zero (hr γ hγ).2) hδne).ne'

/-- When $0 \notin \mathcal{A}$ and collinear vectors in $\mathcal{A}$ differ at most by a sign,
unit multiplicities satisfy $C_\delta^{\alpha_0} = |\delta| \neq 0$. -/
theorem hasNonzeroCollinearWeights_one_of_pm_collinear {A : Finset V} (h0 : ∀ α ∈ A, α ≠ 0)
    (hcol : ∀ α ∈ A, ∀ β ∈ A, IsCollinear α β → α = β ∨ α = -β) :
    HasNonzeroCollinearWeights A (fun _ ↦ 1) := by
  rw [hasNonzeroCollinearWeights_iff]
  intro α _ δ hδ hδne α₀ hα₀mem
  rcases mem_collinearSet.mp hα₀mem with ⟨hα₀A, hα₀col⟩
  have hα₀ : α₀ ≠ 0 := h0 α₀ hα₀A
  have hsq : ∀ γ ∈ δ, (1 : ℂ) * (collinearRatio α₀ γ) ^ 2 = 1 := fun γ hγ ↦ by
    rcases mem_collinearSet.mp (hδ hγ) with ⟨hγA, hγcol⟩
    rcases hcol γ hγA α₀ hα₀A (hγcol.trans hα₀col.symm) with rfl | rfl
    · rw [collinearRatio_spec hα₀ (one_smul ℂ γ).symm]; ring
    · rw [collinearRatio_spec hα₀ (neg_one_smul ℂ α₀).symm]; ring
  rw [collinearWeight_apply, Finset.sum_congr rfl hsq, Finset.sum_const, nsmul_one]
  exact Nat.cast_ne_zero.mpr hδne.card_ne_zero

/-- On a two-dimensional subspace $\pi$, if $\mathcal{A} \cap \pi = \mathcal{B}_1 \sqcup
\mathcal{B}_2$ is a reducible decomposition into nonempty subsystems, $\sum_{\beta \in (\mathcal{A}
\cap \pi) \setminus \delta_\alpha} c_\beta B(\alpha, \beta)\, (\alpha \wedge \beta) = 0$ holds for
all $\alpha \in \mathcal{A} \cap \pi$, and $(\mathcal{A}, c)$ has non-vanishing collinear weights,
then $\langle \mathcal{B}_1 \rangle$ and $\langle \mathcal{B}_2 \rangle$ are $B$-orthogonal. -/
theorem reducible_twoDim_subsystem_orthogonal (B : LinearMap.BilinForm ℂ V)
    {A : Finset V} (h0 : ∀ α ∈ A, α ≠ 0) {c : V → ℂ} (hw : HasNonzeroCollinearWeights A c)
    {π : Submodule ℂ V} (hdim : Module.finrank ℂ π = 2)
    {B₁ B₂ : Finset V} (hsub₁ : IsSubsystem A B₁) (hsub₂ : IsSubsystem A B₂)
    (hne₁ : B₁.Nonempty) (hne₂ : B₂.Nonempty) (hdisj : Disjoint B₁ B₂)
    (hunion : (by classical exact subsystemOfSubspace A π = B₁ ∪ B₂))
    (hplane : ∀ α ∈ subsystemOfSubspace A π,
      (by classical exact (∑ β ∈ subsystemOfSubspace A π \ collinearSet A α,
        c β • B α β • wedge2 α β : ⋀[ℂ]^2 V) = 0)) :
    ∀ u ∈ Submodule.span ℂ (B₁ : Set V), ∀ v ∈ Submodule.span ℂ (B₂ : Set V), B u v = 0 := by
  classical
  have _ : FiniteDimensional ℂ π := Module.finite_of_finrank_pos (by omega)
  rcases (isSubsystem_iff A B₁).mp hsub₁ with ⟨W₁, hW₁⟩
  rcases (isSubsystem_iff A B₂).mp hsub₂ with ⟨W₂, hW₂⟩
  have hB₁_sub : B₁ ⊆ subsystemOfSubspace A π := fun x hx ↦ hunion ▸ Finset.mem_union_left B₂ hx
  have hB₂_sub : B₂ ⊆ subsystemOfSubspace A π := fun x hx ↦ hunion ▸ Finset.mem_union_right B₁ hx
  have hline : ∀ {W : Submodule ℂ V} {C₁ C₂ : Finset V},
      (∀ x, x ∈ C₁ ↔ x ∈ A ∧ x ∈ W) → C₁ ⊆ subsystemOfSubspace A π →
      C₂ ⊆ subsystemOfSubspace A π → C₂.Nonempty → Disjoint C₁ C₂ →
      ∀ α ∈ C₁, ∀ γ ∈ π, γ ∈ W ↔ ∃ k : ℂ, γ = k • α := by
    intro W C₁ C₂ hCW hC₁ hC₂ ⟨δ, hδ⟩ hCdisj α hα γ hγ
    let W' : Submodule ℂ π := Submodule.comap π.subtype W
    let a : π := ⟨α, (mem_subsystemOfSubspace.mp (hC₁ hα)).2⟩
    have ha0 : a ≠ 0 := fun h ↦ h0 α ((hCW α).mp hα).1 (congrArg Subtype.val h)
    have hδsub := mem_subsystemOfSubspace.mp (hC₂ hδ)
    have hW'_ne : W' ≠ ⊤ := fun htop ↦ Finset.disjoint_left.mp hCdisj
      ((hCW δ).mpr ⟨hδsub.1, (htop ▸ Submodule.mem_top : (⟨δ, hδsub.2⟩ : π) ∈ W')⟩) hδ
    have hlt : Module.finrank ℂ W' < 2 := hdim ▸ Submodule.finrank_lt hW'_ne
    have hspan_le : (ℂ ∙ a) ≤ W' := (Submodule.span_singleton_le_iff_mem a W').mpr ((hCW α).mp hα).2
    have hle_dim : 1 ≤ Module.finrank ℂ W' :=
      (finrank_span_singleton (K := ℂ) ha0) ▸ Submodule.finrank_mono hspan_le
    have hW'_eq : (ℂ ∙ a) = W' := Submodule.eq_of_le_of_finrank_eq hspan_le
      ((finrank_span_singleton (K := ℂ) ha0).trans (by omega))
    change (⟨γ, hγ⟩ : π) ∈ W' ↔ _
    rw [← hW'_eq, Submodule.mem_span_singleton]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, (congrArg Subtype.val hk).symm⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext hk.symm⟩⟩
  rcases hne₁ with ⟨α₁, hα₁⟩; rcases hne₂ with ⟨α₂, hα₂⟩
  have hα₁A : α₁ ∈ A := (mem_subsystemOfSubspace.mp (hB₁_sub hα₁)).1
  have hα₂A : α₂ ∈ A := (mem_subsystemOfSubspace.mp (hB₂_sub hα₂)).1
  have hline₁ := hline hW₁ hB₁_sub hB₂_sub ⟨α₂, hα₂⟩ hdisj α₁ hα₁
  have hline₂ := hline hW₂ hB₂_sub hB₁_sub ⟨α₁, hα₁⟩ hdisj.symm α₂ hα₂
  have hnotcol : ∀ β ∈ B₂, ¬IsCollinear β α₁ := fun β hβ hcol ↦ by
    rcases (isCollinear_iff β α₁).mp hcol with ⟨k, _, hβeq⟩
    have hβW₁ : β ∈ W₁ := (hline₁ β (mem_subsystemOfSubspace.mp (hB₂_sub hβ)).2).mpr ⟨k, hβeq⟩
    exact Finset.disjoint_left.mp hdisj ((hW₁ β).mpr ⟨(hW₂ β).mp hβ |>.1, hβW₁⟩) hβ
  have hsdiff_eq : subsystemOfSubspace A π \ collinearSet A α₁ = B₂ := by
    ext β; simp only [Finset.mem_sdiff, mem_collinearSet, not_and]
    refine ⟨fun ⟨hβπ, hβncol⟩ ↦ (Finset.mem_union.mp (hunion ▸ hβπ)).resolve_left fun hβ₁ ↦ ?_,
      fun hβ₂ ↦ ⟨hB₂_sub hβ₂, fun _ ↦ hnotcol β hβ₂⟩⟩
    have hβA : β ∈ A := (hW₁ β).mp hβ₁ |>.1
    rcases (hline₁ β (mem_subsystemOfSubspace.mp hβπ).2).mp ((hW₁ β).mp hβ₁).2 with ⟨k, hk⟩
    exact hβncol hβA ((isCollinear_iff β α₁).mpr ⟨k, fun h ↦ h0 β hβA (by simp [hk, h]), hk⟩)
  have hB₂_col : B₂ ⊆ collinearSet A α₂ := fun β hβ ↦ by
    have hβA : β ∈ A := (hW₂ β).mp hβ |>.1
    rcases (hline₂ β (mem_subsystemOfSubspace.mp (hB₂_sub hβ)).2).mp ((hW₂ β).mp hβ).2 with ⟨k, hk⟩
    exact mem_collinearSet.mpr
      ⟨hβA, (isCollinear_iff β α₂).mpr ⟨k, fun h ↦ h0 β hβA (by simp [hk, h]), hk⟩⟩
  have hsum0 := hplane α₁ (hB₁_sub hα₁); rw [hsdiff_eq] at hsum0
  have hsum_rw : (∑ β ∈ B₂, c β • B α₁ β • wedge2 α₁ β) =
      (collinearWeight c B₂ α₂ * B α₁ α₂) • wedge2 α₁ α₂ := by
    rw [collinearWeight_apply, Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    rcases (isCollinear_iff β α₂).mp (mem_collinearSet.mp (hB₂_col hβ)).2 with ⟨k, _, hβeq⟩
    rw [collinearRatio_spec (h0 α₂ hα₂A) hβeq, hβeq, LinearMap.BilinForm.smul_right,
      wedge2_smul_right, smul_smul, smul_smul]; congr 1; ring
  rw [hsum_rw] at hsum0
  have hw2_ne : wedge2 α₁ α₂ ≠ 0 := fun hw0 ↦ by
    rcases (wedge2_eq_zero_iff (h0 α₁ hα₁A)).mp hw0 with ⟨μ, hμ⟩
    exact hnotcol α₂ hα₂ ((isCollinear_iff α₂ α₁).mpr ⟨μ, fun h ↦ h0 α₂ hα₂A (by simp [hμ, h]), hμ⟩)
  have hcw_ne : collinearWeight c B₂ α₂ ≠ 0 :=
    (hasNonzeroCollinearWeights_iff A c).mp hw α₂ hα₂A B₂ hB₂_col ⟨α₂, hα₂⟩ α₂
      (mem_collinearSet.mpr ⟨hα₂A, IsCollinear.refl α₂⟩)
  have hB12 : B α₁ α₂ = 0 :=
    (mul_eq_zero.mp ((smul_eq_zero.mp hsum0).resolve_right hw2_ne)).resolve_left hcw_ne
  intro u hu v hv
  have hu' : u ∈ (ℂ ∙ α₁) := Submodule.span_le.mpr (fun β hβ ↦ by
    rcases (hline₁ β (mem_subsystemOfSubspace.mp (hB₁_sub hβ)).2).mp ((hW₁ β).mp hβ).2 with ⟨k, hk⟩
    exact Submodule.mem_span_singleton.mpr ⟨k, hk.symm⟩) hu
  have hv' : v ∈ (ℂ ∙ α₂) := Submodule.span_le.mpr (fun β hβ ↦ by
    rcases (hline₂ β (mem_subsystemOfSubspace.mp (hB₂_sub hβ)).2).mp ((hW₂ β).mp hβ).2 with ⟨k, hk⟩
    exact Submodule.mem_span_singleton.mpr ⟨k, hk.symm⟩) hv
  rcases Submodule.mem_span_singleton.mp hu' with ⟨r₁, rfl⟩
  rcases Submodule.mem_span_singleton.mp hv' with ⟨r₂, rfl⟩
  rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hB12, mul_zero, mul_zero]

/-- In any Euclidean trigonometric $\vee$-system $(\mathcal{A}, c)$ with non-vanishing collinear
weights, the two component lines of any reducible two-dimensional subsystem are $B$-orthogonal. -/
theorem reducible_twoDim_euclideanTrig_orthogonal {B : LinearMap.BilinForm ℂ V}
    {A : Finset V} {c : V → ℂ} (hV : IsEuclideanTrigVSystem B A c)
    (hw : HasNonzeroCollinearWeights A c) {π : Submodule ℂ V} (hdim : Module.finrank ℂ π = 2)
    {B₁ B₂ : Finset V} (hsub₁ : IsSubsystem A B₁) (hsub₂ : IsSubsystem A B₂)
    (hne₁ : B₁.Nonempty) (hne₂ : B₂.Nonempty) (hdisj : Disjoint B₁ B₂)
    (hunion : (by classical exact subsystemOfSubspace A π = B₁ ∪ B₂)) :
    ∀ u ∈ Submodule.span ℂ (B₁ : Set V), ∀ v ∈ Submodule.span ℂ (B₂ : Set V), B u v = 0 := by
  classical
  have hVπ := (isEuclideanTrigVSystem_iff B (subsystemOfSubspace A π) c).mp
    (hV.subsystemOfSubspace π)
  refine reducible_twoDim_subsystem_orthogonal B ((isEuclideanTrigVSystem_iff B A c).mp hV).1
    hw hdim hsub₁ hsub₂ hne₁ hne₂ hdisj hunion fun α hα ↦ ?_
  let S := subsystemOfSubspace A π \ collinearSet A α
  let strings := S.image (alphaString (subsystemOfSubspace A π) α)
  have hdisj_str : (strings : Set (Finset V)).PairwiseDisjoint id := fun Γ₁ h₁ Γ₂ h₂ hne ↦ by
    rcases Finset.mem_image.mp h₁ with ⟨β₁, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨β₂, _, rfl⟩
    exact (alphaString_eq_or_disjoint _ α β₁ β₂).resolve_left hne
  have hbiU : strings.biUnion id = S := by
    ext γ; simp only [strings, S, id, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff,
      mem_collinearSet, mem_subsystemOfSubspace, not_and]
    exact ⟨fun ⟨_, ⟨_, _, rfl⟩, hm⟩ ↦ ⟨mem_subsystemOfSubspace.mp (mem_alphaString.mp hm).1,
        fun _ ↦ (mem_alphaString.mp hm).2.1⟩,
      fun ⟨hγπ, hγc⟩ ↦ ⟨_, ⟨γ, ⟨hγπ, hγc⟩, rfl⟩,
        mem_alphaString.mpr ⟨mem_subsystemOfSubspace.mpr hγπ, hγc hγπ.1,
          InSameAlphaString.refl α γ⟩⟩⟩
  change ∑ γ ∈ S, c γ • B α γ • wedge2 α γ = 0
  rw [← hbiU, Finset.sum_biUnion hdisj_str]
  refine Finset.sum_eq_zero fun Γ hΓ ↦ ?_
  rcases Finset.mem_image.mp hΓ with ⟨β, hβS, rfl⟩
  rw [Finset.mem_sdiff, mem_collinearSet, not_and] at hβS
  exact hVπ.2 α hα β hβS.1 (hβS.2 (mem_subsystemOfSubspace.mp hβS.1).1)

end TwoDimOrthogonality

/-! ### Holomorphic Calculus of the Logarithmic Rational Prepotential -/

section LogPrepotentialCalculus

/-- Regular complement $\{x \in V \mid \forall \alpha \in \mathcal{A},\, B(\alpha, x) \neq 0\}$ of
all rational hyperplanes $B(\alpha, x) = 0$. -/
def RationalRegDomain {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : LinearMap.BilinForm ℂ V) (A : Finset V) : Set V :=
  {x : V | ∀ α ∈ A, B α x ≠ 0}

@[simp]
theorem mem_rationalRegDomain {V : Type*} [AddCommGroup V] [Module ℂ V]
    {B : LinearMap.BilinForm ℂ V} {A : Finset V} {x : V} :
    x ∈ RationalRegDomain B A ↔ ∀ α ∈ A, B α x ≠ 0 := by rfl

/-- Coordinate logarithmic prepotential $F(x) = \sum_{\alpha \in \mathcal{A}} (\alpha, x)^2
\log(\alpha, x)$ on $\mathbb{C}^N$. -/
def coordRationalLogPrepotential {N : ℕ} (A : Finset (Fin N → ℂ)) (x : Fin N → ℂ) : ℂ :=
  rationalLogPrepotential (stdComplexBilin N) A x

@[simp]
theorem coordRationalLogPrepotential_apply {N : ℕ} (A : Finset (Fin N → ℂ)) (x : Fin N → ℂ) :
    coordRationalLogPrepotential A x =
      ∑ α ∈ A, (stdComplexBilin N α x) ^ 2 * Complex.log (stdComplexBilin N α x) := by
  simp [coordRationalLogPrepotential]

theorem coordRationalLogPrepotential_def {N : ℕ} (A : Finset (Fin N → ℂ)) :
    coordRationalLogPrepotential A = rationalLogPrepotential (stdComplexBilin N) A := by
  funext x; rfl

/-- Openness of `RationalAnalyticDomain (stdComplexBilin N) A` in $\mathbb{C}^N$. -/
theorem isOpen_rationalAnalyticDomain {N : ℕ} (A : Finset (Fin N → ℂ)) :
    IsOpen (RationalAnalyticDomain (stdComplexBilin N) A) := by
  rw [show RationalAnalyticDomain (stdComplexBilin N) A =
    ⋂ α ∈ A, {x | stdComplexBilin N α x ∈ Complex.slitPlane} by ext; simp]
  exact A.finite_toSet.isOpen_biInter fun _ _ ↦
    Complex.isOpen_slitPlane.preimage (LinearMap.continuous_of_finiteDimensional _)

/-- Openness of `RationalRegDomain (stdComplexBilin N) A` in $\mathbb{C}^N$. -/
theorem isOpen_rationalRegDomain {N : ℕ} (A : Finset (Fin N → ℂ)) :
    IsOpen (RationalRegDomain (stdComplexBilin N) A) := by
  rw [show RationalRegDomain (stdComplexBilin N) A =
    ⋂ α ∈ A, {x | stdComplexBilin N α x ≠ 0} by ext; simp]
  exact A.finite_toSet.isOpen_biInter fun _ _ ↦
    isOpen_compl_singleton.preimage (LinearMap.continuous_of_finiteDimensional _)

/-- Inclusion `RationalAnalyticDomain B A ⊆ RationalRegDomain B A`. -/
theorem rationalAnalyticDomain_subset_rationalRegDomain {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : LinearMap.BilinForm ℂ V) (A : Finset V) :
    RationalAnalyticDomain B A ⊆ RationalRegDomain B A :=
  fun _ hx α hα ↦ Complex.slitPlane_ne_zero (mem_rationalAnalyticDomain.mp hx α hα)

private lemma exists_forall_apply_ne_zero {K M : Type*} [Field K] [Infinite K]
    [AddCommGroup M] [Module K M] (S : Finset (M →ₗ[K] K)) (hS : ∀ f ∈ S, f ≠ 0) :
    ∃ x : M, ∀ f ∈ S, f x ≠ 0 := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert f₀ S _ ih =>
    obtain ⟨w, hw⟩ := ih (fun f hf ↦ hS f (Finset.mem_insert_of_mem hf))
    obtain ⟨v, hv⟩ : ∃ v : M, f₀ v ≠ 0 := by
      by_contra! hall; exact hS f₀ (Finset.mem_insert_self f₀ S) (LinearMap.ext hall)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
      (insert (-f₀ w / f₀ v) (S.image fun f ↦ -f w / f v))
    refine ⟨w + t • v, fun f hf ↦ ?_⟩
    rw [map_add, map_smul, smul_eq_mul]
    rcases Finset.mem_insert.mp hf with rfl | hfS
    · exact fun h0 ↦ ht (Finset.mem_insert.mpr
        (Or.inl (eq_div_of_mul_eq hv (eq_neg_of_add_eq_zero_right h0))))
    · refine fun h0 ↦ ht (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨f, hfS, ?_⟩)))
      exact (eq_div_of_mul_eq (fun hfv0 ↦ hw f hfS (by simpa [hfv0] using h0))
        (eq_neg_of_add_eq_zero_right h0)).symm

/-- Nonemptiness of `RationalAnalyticDomain (stdComplexBilin N) A` whenever
$0 \notin \mathcal{A}$. -/
theorem rationalAnalyticDomain_nonempty {N : ℕ} {A : Finset (Fin N → ℂ)}
    (h0 : ∀ α ∈ A, α ≠ 0) :
    (RationalAnalyticDomain (stdComplexBilin N) A).Nonempty := by
  classical
  let toReLin : (Fin N → ℂ) → ((Fin N → ℂ) →ₗ[ℝ] ℝ) := fun α ↦
    Complex.reLm.comp ((stdComplexBilin N α).restrictScalars ℝ)
  have hne : ∀ f ∈ A.image toReLin, f ≠ 0 := fun f hf hf0 ↦ by
    rcases Finset.mem_image.mp hf with ⟨α, hα, rfl⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (h0 α hα)
    have hval := LinearMap.congr_fun hf0 (Pi.single i (star (α i)))
    dsimp only [toReLin, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      Complex.reLm_coe, LinearMap.zero_apply] at hval
    rw [stdComplexBilin_apply, Finset.sum_eq_single i
      (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp), Pi.single_eq_same,
      RCLike.star_def, Complex.mul_conj, Complex.ofReal_re] at hval
    exact (Complex.normSq_pos.mpr hi).ne' hval
  obtain ⟨u, hu⟩ := exists_forall_apply_ne_zero (A.image toReLin) hne
  refine ⟨Complex.I • u, mem_rationalAnalyticDomain.mpr fun α hα ↦
    Complex.mem_slitPlane_iff.mpr (Or.inr ?_)⟩
  rw [map_smul, smul_eq_mul, Complex.I_mul_im]
  exact hu (toReLin α) (Finset.mem_image_of_mem toReLin hα)

private def logSqKernel (z : ℂ) : ℂ := z ^ 2 * Complex.log z

private lemma hasDerivAt_logSqKernel {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt logSqKernel (2 * z * Complex.log z + z) z := by
  have hz0 := Complex.slitPlane_ne_zero hz
  exact ((hasDerivAt_pow 2 z).mul (Complex.hasDerivAt_log hz)).congr_deriv (by field_simp; ring)

private lemma hasDerivAt_deriv_logSqKernel {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (deriv logSqKernel) (2 * Complex.log z + 3) z := by
  have hz0 := Complex.slitPlane_ne_zero hz
  have hev : deriv logSqKernel =ᶠ[𝓝 z] fun w ↦ 2 * w * Complex.log w + w := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
    exact (hasDerivAt_logSqKernel hw).deriv
  have h1 : HasDerivAt (fun w : ℂ ↦ 2 * w) 2 z := by simpa using (hasDerivAt_id z).const_mul 2
  exact (((h1.mul (Complex.hasDerivAt_log hz)).add (hasDerivAt_id z)).congr_deriv
    (by field_simp; ring)).congr_of_eventuallyEq hev

private lemma iteratedDeriv_three_logSqKernel {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    iteratedDeriv 3 logSqKernel z = 2 / z := by
  have hev : iteratedDeriv 2 logSqKernel =ᶠ[𝓝 z] fun w ↦ 2 * Complex.log w + 3 := by
    rw [iteratedDeriv_eq_iterate]
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
    simpa [Function.iterate_succ_apply'] using (hasDerivAt_deriv_logSqKernel hw).deriv
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
  exact (((((Complex.hasDerivAt_log hz).const_mul 2).add_const 3).congr_deriv
    (by ring)).congr_of_eventuallyEq hev).deriv

private lemma contDiffOn_logSqKernel : ContDiffOn ℂ ⊤ logSqKernel Complex.slitPlane :=
  DifferentiableOn.contDiffOn
    (fun _ hz ↦ (hasDerivAt_logSqKernel hz).differentiableAt.differentiableWithinAt)
    Complex.isOpen_slitPlane

private lemma contDiffAt_logSqKernel_comp {N : ℕ} {α x : Fin N → ℂ}
    (hx : stdComplexBilin N α x ∈ Complex.slitPlane) :
    ContDiffAt ℂ (3 : ℕ) (fun y : Fin N → ℂ ↦ logSqKernel (stdComplexBilin N α y)) x :=
  ((contDiffOn_logSqKernel.contDiffAt (Complex.isOpen_slitPlane.mem_nhds hx)).of_le
    (by simp)).comp x (LinearMap.toContinuousLinearMap (stdComplexBilin N α)).contDiff.contDiffAt

/-- Smoothness (`ContDiffAt ℂ 3`) of `coordRationalLogPrepotential A` at every point of
`RationalAnalyticDomain (stdComplexBilin N) A`. -/
theorem contDiffAt_coordRationalLogPrepotential {N : ℕ} (A : Finset (Fin N → ℂ))
    {x : Fin N → ℂ} (hx : x ∈ RationalAnalyticDomain (stdComplexBilin N) A) :
    ContDiffAt ℂ 3 (coordRationalLogPrepotential A) x := by
  rw [show coordRationalLogPrepotential A =
    fun y ↦ ∑ α ∈ A, logSqKernel (stdComplexBilin N α y) by
      ext; simp [coordRationalLogPrepotential_apply, logSqKernel]]
  exact ContDiffAt.sum fun α hα ↦
    contDiffAt_logSqKernel_comp (mem_rationalAnalyticDomain.mp hx α hα)

/-- Explicit formula for the third-order partial derivatives of `coordRationalLogPrepotential`:
$F_{ijk}(x) = 2 \sum_{\alpha \in \mathcal{A}} \frac{\alpha^i \alpha^j \alpha^k}{(\alpha, x)}$ on
`RationalAnalyticDomain`. -/
theorem thirdPartial_rationalLogPrepotential {N : ℕ} (A : Finset (Fin N → ℂ))
    {x : Fin N → ℂ} (hx : x ∈ RationalAnalyticDomain (stdComplexBilin N) A) (i j k : Fin N) :
    thirdPartial (coordRationalLogPrepotential A) x i j k =
      2 * ∑ α ∈ A, α i * α j * α k / stdComplexBilin N α x := by
  classical
  let f : (Fin N → ℂ) → (Fin N → ℂ) → ℂ := fun α y ↦ logSqKernel (stdComplexBilin N α y)
  have hsum_fderiv : ∀ S : Finset (Fin N → ℂ), (∀ α ∈ S, ContDiffAt ℂ (3 : ℕ) (f α) x) →
      iteratedFDeriv ℂ 3 (fun y ↦ ∑ α ∈ S, f α y) x = ∑ α ∈ S, iteratedFDeriv ℂ 3 (f α) x := by
    intro S; induction S using Finset.induction with
    | empty => intro _; simp [iteratedFDeriv_const_of_ne (by decide : (3 : ℕ) ≠ 0)]
    | insert β S hβ ih =>
      intro hS
      have hfn : (fun y ↦ ∑ α ∈ insert β S, f α y) = f β + fun y ↦ ∑ α ∈ S, f α y := by
        ext y; simp [Finset.sum_insert hβ]
      rw [hfn, iteratedFDeriv_add_apply (hS β (Finset.mem_insert_self β S))
        (ContDiffAt.sum fun α hα ↦ hS α (Finset.mem_insert_of_mem hα)),
        ih (fun α hα ↦ hS α (Finset.mem_insert_of_mem hα)), Finset.sum_insert hβ]
  rw [thirdPartial_def, show coordRationalLogPrepotential A = fun y ↦ ∑ α ∈ A, f α y by
      ext; simp [coordRationalLogPrepotential_apply, f, logSqKernel],
    hsum_fderiv A (fun α hα ↦
      contDiffAt_logSqKernel_comp (mem_rationalAnalyticDomain.mp hx α hα)),
    sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  let L : (Fin N → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (stdComplexBilin N α)
  have hxL : L x ∈ Complex.slitPlane := mem_rationalAnalyticDomain.mp hx α hα
  have hL_open : IsOpen (L ⁻¹' Complex.slitPlane) :=
    Complex.isOpen_slitPlane.preimage L.continuous
  have hcomp := L.iteratedFDerivWithin_comp_right
    (contDiffOn_logSqKernel.of_le (m := (3 : ℕ)) (by simp))
    Complex.isOpen_slitPlane.uniqueDiffOn hL_open.uniqueDiffOn (i := 3) (x := x) hxL le_rfl
  rw [iteratedFDerivWithin_of_isOpen 3 hL_open hxL,
    iteratedFDerivWithin_of_isOpen 3 Complex.isOpen_slitPlane hxL] at hcomp
  change iteratedFDeriv ℂ 3 (logSqKernel ∘ L) x ![stdBasisVec i, stdBasisVec j, stdBasisVec k] = _
  rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Fin.prod_univ_three]
  have hLb : ∀ m : Fin N, L (stdBasisVec m) = α m := fun m ↦ by
    simp [L, stdComplexBilin_apply, stdBasisVec_apply]
  have h0 : (![stdBasisVec i, stdBasisVec j, stdBasisVec k] : Fin 3 → _) 0 = stdBasisVec i := rfl
  have h1 : (![stdBasisVec i, stdBasisVec j, stdBasisVec k] : Fin 3 → _) 1 = stdBasisVec j := rfl
  have h2 : (![stdBasisVec i, stdBasisVec j, stdBasisVec k] : Fin 3 → _) 2 = stdBasisVec k := rfl
  have hd3 : iteratedDeriv 3 logSqKernel (L x) = 2 / stdComplexBilin N α x :=
    iteratedDeriv_three_logSqKernel hxL
  rw [h0, h1, h2, hLb, hLb, hLb, hd3, smul_eq_mul]; ring

end LogPrepotentialCalculus

/-! ### Logarithmic Commutativity, Residue Identity, and Rational Complex Euclidean V-Systems -/

section RationalCommutativity

/-- Rational exterior-bivector commutator sum
$\sum_{\alpha, \beta \in \mathcal{A}} \frac{B(\alpha, \beta)}{B(\alpha, x) B(\beta, x)}
B_{\alpha, \beta}(a, b)\, (\alpha \wedge \beta) \in \bigwedge^2_{\mathbb{C}} V$. -/
def rationalBivectorSum {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : LinearMap.BilinForm ℂ V) (A : Finset V) (x a b : V) : ⋀[ℂ]^2 V :=
  ∑ α ∈ A, ∑ β ∈ A, (B α β / (B α x * B β x) * wedgeForm B α β a b) • wedge2 α β

@[simp]
theorem rationalBivectorSum_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : LinearMap.BilinForm ℂ V) (A : Finset V) (x a b : V) :
    rationalBivectorSum B A x a b =
      ∑ α ∈ A, ∑ β ∈ A, (B α β / (B α x * B β x) * wedgeForm B α β a b) • wedge2 α β := by rfl

private lemma eq_zero_of_wedgeEvalLinear_basis_eq_zero {N : ℕ} {ω : ⋀[ℂ]^2 (Fin N → ℂ)}
    (h : ∀ i j : Fin N,
      wedgeEvalLinear (stdComplexBilin N) (stdBasisVec i) (stdBasisVec j) ω = 0) :
    ω = 0 := by
  let b := Pi.basisFun ℂ (Fin N)
  refine (b.exteriorPower 2).repr.injective ?_
  ext s; simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply, exteriorPower.basis_repr_apply]
  let i₀ := Set.powersetCard.ofFinEmbEquiv.symm s 0
  let i₁ := Set.powersetCard.ofFinEmbEquiv.symm s 1
  have hfun : exteriorPower.ιMultiDual ℂ 2 b s =
      wedgeEvalLinear (stdComplexBilin N) (stdBasisVec i₀) (stdBasisVec i₁) := by
    apply exteriorPower.linearMap_ext; ext v
    simp only [LinearMap.compAlternatingMap_apply, exteriorPower.ιMultiDual_apply_ιMulti]
    conv_rhs => rw [show v = ![v 0, v 1] by ext r; fin_cases r <;> rfl, ← wedge2_def,
      wedgeEvalLinear_wedge2]
    rw [Matrix.det_fin_two]
    simp [b, i₀, i₁, wedgeForm_apply, stdComplexBilin_apply, stdBasisVec_apply]
  rw [hfun]; exact h i₀ i₁

/-- On `RationalAnalyticDomain`, the commutativity equations $F_i(x) F_j(x) = F_j(x) F_i(x)$ for
`coordRationalLogPrepotential A` are equivalent to the vanishing of `rationalBivectorSum`. -/
theorem rationalLogPrepotential_commutator_wedge {N : ℕ} (A : Finset (Fin N → ℂ))
    {x : Fin N → ℂ} (hx : x ∈ RationalAnalyticDomain (stdComplexBilin N) A) :
    SatisfiesCommutativityAt (coordRationalLogPrepotential A) x ↔
      ∀ a b : Fin N → ℂ, rationalBivectorSum (stdComplexBilin N) A x a b = 0 := by
  have hentry : ∀ i j p q : Fin N,
      (thirdDerivMatrix (coordRationalLogPrepotential A) x i *
          thirdDerivMatrix (coordRationalLogPrepotential A) x j) p q -
        (thirdDerivMatrix (coordRationalLogPrepotential A) x j *
          thirdDerivMatrix (coordRationalLogPrepotential A) x i) p q =
        2 * wedgeEvalLinear (stdComplexBilin N) (stdBasisVec i) (stdBasisVec j)
          (rationalBivectorSum (stdComplexBilin N) A x (stdBasisVec p) (stdBasisVec q)) := by
    intro i j p q
    have hprod : ∀ r s : Fin N,
        (thirdDerivMatrix (coordRationalLogPrepotential A) x r *
          thirdDerivMatrix (coordRationalLogPrepotential A) x s) p q =
        4 * ∑ α ∈ A, ∑ β ∈ A,
          (stdComplexBilin N α β / (stdComplexBilin N α x * stdComplexBilin N β x)) *
            (α r * β s * α p * β q) := by
      intro r s
      simp only [Matrix.mul_apply, thirdDerivMatrix_apply]
      simp_rw [show ∀ m : Fin N,
          thirdPartial (coordRationalLogPrepotential A) x r p m *
            thirdPartial (coordRationalLogPrepotential A) x s m q =
          4 * ((∑ α ∈ A, α r * α p * α m / stdComplexBilin N α x) *
            (∑ β ∈ A, β s * β m * β q / stdComplexBilin N β x)) from fun m ↦ by
        rw [thirdPartial_rationalLogPrepotential A hx, thirdPartial_rationalLogPrepotential A hx]
        ring]
      rw [← Finset.mul_sum]; congr 1
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [stdComplexBilin_apply α β, Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    let K : (Fin N → ℂ) → (Fin N → ℂ) → ℂ := fun α β ↦
      stdComplexBilin N α β / (stdComplexBilin N α x * stdComplexBilin N β x)
    have hK_symm (α β : Fin N → ℂ) : K β α = K α β := by
      dsimp only [K]; rw [(stdComplexBilin_isSymm N).eq β α]; ring
    have hdiff : (thirdDerivMatrix (coordRationalLogPrepotential A) x i *
          thirdDerivMatrix (coordRationalLogPrepotential A) x j) p q -
        (thirdDerivMatrix (coordRationalLogPrepotential A) x j *
          thirdDerivMatrix (coordRationalLogPrepotential A) x i) p q =
        4 * ∑ α ∈ A, ∑ β ∈ A, K α β * (α i * β j - α j * β i) * (α p * β q) := by
      rw [hprod i j, hprod j i, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun β _ ↦ by dsimp only [K]; ring
    have hswap : ∑ α ∈ A, ∑ β ∈ A, K α β * (α i * β j - α j * β i) * (α p * β q) =
        ∑ α ∈ A, ∑ β ∈ A, K α β * (α i * β j - α j * β i) * (-(α q * β p)) := by
      conv_lhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
        rw [hK_symm β α]; ring
    have hwf (α β : Fin N → ℂ) (r s : Fin N) :
        wedgeForm (stdComplexBilin N) α β (stdBasisVec r) (stdBasisVec s) =
          α r * β s - α s * β r := by
      simp [wedgeForm_apply, stdComplexBilin_apply, stdBasisVec_apply]
    have hfour : 4 * ∑ α ∈ A, ∑ β ∈ A, K α β * (α i * β j - α j * β i) * (α p * β q) =
        2 * ((∑ α ∈ A, ∑ β ∈ A, K α β * (α i * β j - α j * β i) * (α p * β q)) +
          ∑ α ∈ A, ∑ β ∈ A, K α β * (α i * β j - α j * β i) * (-(α q * β p))) := by
      rw [← hswap]; ring
    rw [hdiff, hfour, rationalBivectorSum_apply, map_sum]
    congr 1
    simp_rw [map_sum, map_smul, wedgeEvalLinear_wedge2, smul_eq_mul, hwf]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun β _ ↦ by dsimp only [K]; ring
  rw [satisfiesCommutativityAt_iff]
  constructor
  · rintro ⟨_, hcomm⟩ a b
    refine eq_zero_of_wedgeEvalLinear_basis_eq_zero fun i j ↦ ?_
    let φ := wedgeEvalLinear (stdComplexBilin N) (stdBasisVec i) (stdBasisVec j)
    have hbasis_zero : ∀ p q : Fin N,
        φ (rationalBivectorSum (stdComplexBilin N) A x (stdBasisVec p) (stdBasisVec q)) = 0 :=
      fun p q ↦ (mul_eq_zero.mp
        ((hentry i j p q).symm.trans (by rw [hcomm i j, sub_self]))).resolve_left two_ne_zero
    have hwf : ∀ α β : Fin N → ℂ, wedgeForm (stdComplexBilin N) α β a b =
        ∑ p : Fin N, ∑ q : Fin N, a p * b q *
          wedgeForm (stdComplexBilin N) α β (stdBasisVec p) (stdBasisVec q) := fun α β ↦ by
      have ha : a = ∑ p : Fin N, a p • stdBasisVec p := by ext m; simp [stdBasisVec_apply]
      have hb : b = ∑ q : Fin N, b q • stdBasisVec q := by ext m; simp [stdBasisVec_apply]
      conv_lhs => rw [ha, hb]
      simp_rw [wedgeForm_apply, map_sum, map_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => rhs; rw [Finset.sum_comm]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun q _ ↦ by ring
    have hexp : φ (rationalBivectorSum (stdComplexBilin N) A x a b) =
        ∑ p : Fin N, ∑ q : Fin N, a p * b q *
          φ (rationalBivectorSum (stdComplexBilin N) A x (stdBasisVec p) (stdBasisVec q)) := by
      simp only [rationalBivectorSum_apply, map_sum, map_smul, smul_eq_mul, hwf,
        Finset.mul_sum, Finset.sum_mul]
      have hs₁ : ∀ α ∈ A, (∑ β ∈ A, ∑ p : Fin N, ∑ q : Fin N,
          stdComplexBilin N α β / (stdComplexBilin N α x * stdComplexBilin N β x) *
            (a p * b q * wedgeForm (stdComplexBilin N) α β (stdBasisVec p) (stdBasisVec q)) *
            φ (wedge2 α β)) =
          ∑ p : Fin N, ∑ q : Fin N, ∑ β ∈ A, a p * b q *
            (stdComplexBilin N α β / (stdComplexBilin N α x * stdComplexBilin N β x) *
              wedgeForm (stdComplexBilin N) α β (stdBasisVec p) (stdBasisVec q) *
              φ (wedge2 α β)) := fun α _ ↦ by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
      rw [Finset.sum_congr rfl hs₁, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_comm]
    rw [hexp]; simp only [hbasis_zero, mul_zero, Finset.sum_const_zero]
  · intro hall
    refine ⟨contDiffAt_coordRationalLogPrepotential A hx, fun i j ↦ ?_⟩
    ext p q
    exact sub_eq_zero.mp (by rw [hentry i j p q, hall (stdBasisVec p) (stdBasisVec q),
      map_zero, mul_zero])

/-- Analytic continuation of `rationalBivectorSum = 0` from any nonempty open subset of
`RationalAnalyticDomain` to `RationalRegDomain`. -/
theorem rationalBivectorSum_eq_zero_on_rationalRegDomain {N : ℕ} {A : Finset (Fin N → ℂ)}
    {U : Set (Fin N → ℂ)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_sub : U ⊆ RationalAnalyticDomain (stdComplexBilin N) A)
    (hcomm : SatisfiesCommutativityOn (coordRationalLogPrepotential A) U)
    {x : Fin N → ℂ} (hx : x ∈ RationalRegDomain (stdComplexBilin N) A) (a b : Fin N → ℂ) :
    rationalBivectorSum (stdComplexBilin N) A x a b = 0 := by
  classical
  rcases hU_ne with ⟨x₀, hx₀⟩
  refine eq_zero_of_wedgeEvalLinear_basis_eq_zero fun i j ↦ ?_
  let d := x - x₀
  let l : (Fin N → ℂ) → ℂ → ℂ := fun γ t ↦ stdComplexBilin N γ x₀ + t * stdComplexBilin N γ d
  have hl_eq : ∀ γ t, l γ t = stdComplexBilin N γ (x₀ + t • d) := fun γ t ↦ by
    simp [l, map_add, map_smul, smul_eq_mul]
  let Φ : ℂ → ℂ := fun t ↦ ∑ α ∈ A, ∑ β ∈ A,
    stdComplexBilin N α β * wedgeForm (stdComplexBilin N) α β a b *
      wedgeForm (stdComplexBilin N) α β (stdBasisVec i) (stdBasisVec j) *
      (∏ γ ∈ A.erase α, l γ t) * (∏ δ ∈ A.erase β, l δ t)
  have hΦ_eval : ∀ t : ℂ, x₀ + t • d ∈ RationalRegDomain (stdComplexBilin N) A →
      Φ t = (∏ γ ∈ A, stdComplexBilin N γ (x₀ + t • d)) ^ 2 *
        wedgeEvalLinear (stdComplexBilin N) (stdBasisVec i) (stdBasisVec j)
          (rationalBivectorSum (stdComplexBilin N) A (x₀ + t • d) a b) := by
    intro t ht
    simp only [Φ, rationalBivectorSum_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ Finset.sum_congr rfl fun β hβ ↦ ?_
    rw [map_smul, wedgeEvalLinear_wedge2, smul_eq_mul]
    have h₁ : stdComplexBilin N α (x₀ + t • d) * ∏ γ ∈ A.erase α, l γ t =
        ∏ γ ∈ A, stdComplexBilin N γ (x₀ + t • d) := by
      simp_rw [hl_eq]; exact Finset.mul_prod_erase A (fun γ ↦ stdComplexBilin N γ (x₀ + t • d)) hα
    have h₂ : stdComplexBilin N β (x₀ + t • d) * ∏ δ ∈ A.erase β, l δ t =
        ∏ γ ∈ A, stdComplexBilin N γ (x₀ + t • d) := by
      simp_rw [hl_eq]; exact Finset.mul_prod_erase A (fun γ ↦ stdComplexBilin N γ (x₀ + t • d)) hβ
    have hα_ne := mem_rationalRegDomain.mp ht α hα
    have hβ_ne := mem_rationalRegDomain.mp ht β hβ
    have hprod2 : (stdComplexBilin N α (x₀ + t • d) * ∏ γ ∈ A.erase α, l γ t) *
        (stdComplexBilin N β (x₀ + t • d) * ∏ δ ∈ A.erase β, l δ t) =
        (∏ γ ∈ A, stdComplexBilin N γ (x₀ + t • d)) ^ 2 := by rw [h₁, h₂, sq]
    rw [← hprod2]; field_simp [hα_ne, hβ_ne]
  have hΦ_diff : Differentiable ℂ Φ := by unfold Φ l; fun_prop
  have hcont : Continuous (fun t : ℂ ↦ x₀ + t • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev : Φ =ᶠ[𝓝 (0 : ℂ)] (fun _ ↦ 0) := by
    filter_upwards [(hU_open.preimage hcont).mem_nhds (by simpa using hx₀)] with t htU
    have htAn := hU_sub htU
    rw [hΦ_eval t (rationalAnalyticDomain_subset_rationalRegDomain _ A htAn),
      (rationalLogPrepotential_commutator_wedge A htAn).mp
        ((satisfiesCommutativityOn_iff _ _).mp hcomm _ htU) a b, map_zero, mul_zero]
  have hΦ_zero : Φ = fun _ ↦ 0 :=
    (hΦ_diff.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
      analyticOnNhd_const hev
  have hx1 : x₀ + (1 : ℂ) • d = x := by simp [d]
  have heval1 := hΦ_eval 1 (hx1.symm ▸ hx)
  rw [congrFun hΦ_zero 1, hx1] at heval1
  exact (mul_eq_zero.mp heval1.symm).resolve_left
    (pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun γ hγ ↦ mem_rationalRegDomain.mp hx γ hγ))

private lemma exists_stdComplexBilin_eq_one_and_mem_orth {N : ℕ}
    (p : Submodule ℂ (Fin N → ℂ)) {u : Fin N → ℂ} (hu : u ∉ p) :
    ∃ z : Fin N → ℂ, stdComplexBilin N u z = 1 ∧ ∀ w ∈ p, stdComplexBilin N w z = 0 := by
  obtain ⟨f, hfu, hfp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hu inferInstance
  let z₀ : Fin N → ℂ := fun i ↦ f (stdBasisVec i)
  have hz₀ : ∀ w : Fin N → ℂ, stdComplexBilin N w z₀ = f w := fun w ↦ by
    conv_rhs => rw [show w = ∑ i : Fin N, w i • stdBasisVec i by ext m; simp [stdBasisVec_apply],
      map_sum]
    simp [z₀, stdComplexBilin_apply]
  refine ⟨(f u)⁻¹ • z₀, by rw [map_smul, hz₀ u, smul_eq_mul, inv_mul_cancel₀ hfu], fun w hw ↦ ?_⟩
  have hfw : f w = 0 := by
    have hm : f w ∈ Submodule.map f p := Submodule.mem_map_of_mem hw
    rwa [hfp, Submodule.mem_bot] at hm
  rw [map_smul, hz₀ w, hfw, smul_zero]

/-- Mirror residue identity along $(\alpha, y) = 0$ for `coordRationalLogPrepotential`. -/
theorem rationalLogPrepotential_mirror_wedge_eq_zero {N : ℕ} {A : Finset (Fin N → ℂ)}
    (h0 : ∀ α ∈ A, α ≠ 0) (hw : HasNonzeroCollinearWeights A (fun _ ↦ 1))
    (hcomm : SatisfiesCommutativityOn (coordRationalLogPrepotential A)
      (RationalAnalyticDomain (stdComplexBilin N) A))
    {α y : Fin N → ℂ} (hα : α ∈ A) (hαy : stdComplexBilin N α y = 0)
    (hβy : ∀ β ∈ A, ¬IsCollinear β α → stdComplexBilin N β y ≠ 0) (a b : Fin N → ℂ) :
    (by classical exact (∑ β ∈ A \ collinearSet A α,
      (stdComplexBilin N α β / stdComplexBilin N β y *
        wedgeForm (stdComplexBilin N) α β a b) • wedge2 α β : ⋀[ℂ]^2 (Fin N → ℂ)) = 0) := by
  classical
  obtain ⟨w, hαw, _⟩ := exists_stdComplexBilin_eq_one_and_mem_orth ⊥
    (show α ∉ (⊥ : Submodule ℂ (Fin N → ℂ)) by simp [h0 α hα])
  let δ := collinearSet A α
  let A' := A \ δ
  have hδ_sub : δ ⊆ A := fun γ hγ ↦ (mem_collinearSet.mp hγ).1
  refine eq_zero_of_wedgeEvalLinear_basis_eq_zero fun i j ↦ ?_
  let φ := wedgeEvalLinear (stdComplexBilin N) (stdBasisVec i) (stdBasisVec j)
  let x : ℂ → Fin N → ℂ := fun ε ↦ y + ε • w
  let l : (Fin N → ℂ) → ℂ → ℂ := fun ν ε ↦ stdComplexBilin N ν y + ε * stdComplexBilin N ν w
  have hl_eq : ∀ ν ε, l ν ε = stdComplexBilin N ν (x ε) := fun ν ε ↦ by
    simp [l, x, map_add, map_smul]
  have hx_δ : ∀ γ ∈ δ, ∀ ε : ℂ, stdComplexBilin N γ (x ε) = collinearRatio α γ * ε :=
    fun γ hγ ε ↦ by
      rcases (isCollinear_iff γ α).mp (mem_collinearSet.mp hγ).2 with ⟨k, _, hγeq⟩
      rw [collinearRatio_spec (h0 α hα) hγeq, hγeq, LinearMap.BilinForm.smul_left]
      simp [x, map_add, map_smul, hαy, hαw]
  have hA'_ne : ∀ β ∈ A', stdComplexBilin N β y ≠ 0 := fun β hβ ↦ by
    rw [Finset.mem_sdiff, mem_collinearSet, not_and] at hβ; exact hβy β hβ.1 (hβ.2 hβ.1)
  have hev_reg : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), x ε ∈ RationalRegDomain (stdComplexBilin N) A := by
    have hall : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ β ∈ A', l β ε ≠ 0 :=
      (eventually_all_finset A').mpr fun β hβ ↦
        (by unfold l; fun_prop : Continuous (l β)).continuousAt.eventually_ne
          (by simpa [l] using hA'_ne β hβ)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hall,
      self_mem_nhdsWithin] with ε hε_A' hε0
    refine mem_rationalRegDomain.mpr fun γ hγ ↦ ?_
    by_cases hγδ : γ ∈ δ
    · rcases (isCollinear_iff γ α).mp (mem_collinearSet.mp hγδ).2 with ⟨k, hk0, hγeq⟩
      rw [hx_δ γ hγδ ε, collinearRatio_spec (h0 α hα) hγeq]; exact mul_ne_zero hk0 hε0
    · rw [← hl_eq]; exact hε_A' γ (Finset.mem_sdiff.mpr ⟨hγ, hγδ⟩)
  let Ψ : ℂ → ℂ := fun ε ↦
    2 * collinearWeight (fun _ ↦ 1) δ α *
      (∑ β ∈ A', stdComplexBilin N α β * wedgeForm (stdComplexBilin N) α β a b * φ (wedge2 α β) *
        (∏ ν ∈ A', l ν ε) * (∏ μ ∈ A'.erase β, l μ ε)) +
    ε * ∑ γ ∈ A', ∑ β ∈ A',
      stdComplexBilin N γ β * wedgeForm (stdComplexBilin N) γ β a b * φ (wedge2 γ β) *
        (∏ ν ∈ A'.erase γ, l ν ε) * (∏ μ ∈ A'.erase β, l μ ε)
  have hΨ_ev : Ψ =ᶠ[𝓝[≠] (0 : ℂ)] 0 := by
    filter_upwards [hev_reg, self_mem_nhdsWithin] with ε hreg hε0
    have hε : ε ≠ 0 := hε0
    let D := ∏ ν ∈ A', l ν ε
    have hprod_er : ∀ {β : Fin N → ℂ}, β ∈ A' → stdComplexBilin N β (x ε) *
        ∏ μ ∈ A'.erase β, l μ ε = D := fun {β} hβ ↦ by
      rw [← hl_eq]; exact Finset.mul_prod_erase A' (fun μ ↦ l μ ε) hβ
    have hzero : D ^ 2 * ε * φ (rationalBivectorSum (stdComplexBilin N) A (x ε) a b) = 0 := by
      rw [rationalBivectorSum_eq_zero_on_rationalRegDomain (isOpen_rationalAnalyticDomain A)
        (rationalAnalyticDomain_nonempty h0) Set.Subset.rfl hcomm hreg a b, map_zero, mul_zero]
    rw [Pi.zero_apply, ← hzero, rationalBivectorSum_apply, map_sum, ← Finset.sum_sdiff hδ_sub]
    simp_rw [map_sum, ← Finset.sum_sdiff hδ_sub]
    have hδδ : ∑ γ ∈ δ, ∑ β ∈ δ,
        φ ((stdComplexBilin N γ β / (stdComplexBilin N γ (x ε) * stdComplexBilin N β (x ε)) *
          wedgeForm (stdComplexBilin N) γ β a b) • wedge2 γ β) = 0 :=
      Finset.sum_eq_zero fun γ hγ ↦ Finset.sum_eq_zero fun β hβ ↦ by
        rw [wedge2_eq_zero_of_collinear
          ((mem_collinearSet.mp hβ).2.trans (mem_collinearSet.mp hγ).2.symm), smul_zero, map_zero]
    have hδA' : ∀ γ ∈ δ, ∀ β ∈ A',
        D ^ 2 * ε * φ ((stdComplexBilin N γ β /
            (stdComplexBilin N γ (x ε) * stdComplexBilin N β (x ε)) *
          wedgeForm (stdComplexBilin N) γ β a b) • wedge2 γ β) =
        (1 * collinearRatio α γ ^ 2) * (stdComplexBilin N α β *
          wedgeForm (stdComplexBilin N) α β a b * φ (wedge2 α β) * D *
          ∏ μ ∈ A'.erase β, l μ ε) := by
      intro γ hγ β hβ
      rcases (isCollinear_iff γ α).mp (mem_collinearSet.mp hγ).2 with ⟨k, hk0, hγeq⟩
      have hBβ0 : stdComplexBilin N β (x ε) ≠ 0 :=
        mem_rationalRegDomain.mp hreg β (Finset.mem_sdiff.mp hβ).1
      rw [map_smul, smul_eq_mul, hx_δ γ hγ ε, collinearRatio_spec (h0 α hα) hγeq, hγeq]
      simp only [map_smul, LinearMap.smul_apply, wedgeForm_apply, wedge2_smul_left, smul_eq_mul]
      have hD2 : (stdComplexBilin N β (x ε) * ∏ μ ∈ A'.erase β, l μ ε) * D = D ^ 2 := by
        rw [hprod_er hβ, sq]
      rw [← hD2]; field_simp [hk0, hε, hBβ0]
    have hA'δ : ∀ γ ∈ A', ∀ β ∈ δ,
        D ^ 2 * ε * φ ((stdComplexBilin N γ β /
            (stdComplexBilin N γ (x ε) * stdComplexBilin N β (x ε)) *
          wedgeForm (stdComplexBilin N) γ β a b) • wedge2 γ β) =
        (1 * collinearRatio α β ^ 2) * (stdComplexBilin N α γ *
          wedgeForm (stdComplexBilin N) α γ a b * φ (wedge2 α γ) * D *
          ∏ μ ∈ A'.erase γ, l μ ε) := fun γ hγ β hβ ↦ by
      rw [(stdComplexBilin_isSymm N).eq γ β,
        mul_comm (stdComplexBilin N γ (x ε)) (stdComplexBilin N β (x ε)),
        wedgeForm_swap_left, wedge2_swap, smul_neg, mul_neg, neg_smul, neg_neg]
      exact hδA' β hβ γ hγ
    have hA'A' : ∀ γ ∈ A', ∀ β ∈ A',
        D ^ 2 * ε * φ ((stdComplexBilin N γ β /
            (stdComplexBilin N γ (x ε) * stdComplexBilin N β (x ε)) *
          wedgeForm (stdComplexBilin N) γ β a b) • wedge2 γ β) =
        ε * (stdComplexBilin N γ β * wedgeForm (stdComplexBilin N) γ β a b * φ (wedge2 γ β) *
          (∏ ν ∈ A'.erase γ, l ν ε) * (∏ μ ∈ A'.erase β, l μ ε)) := fun γ hγ β hβ ↦ by
      have hBγ0 := mem_rationalRegDomain.mp hreg γ (Finset.mem_sdiff.mp hγ).1
      have hBβ0 := mem_rationalRegDomain.mp hreg β (Finset.mem_sdiff.mp hβ).1
      have hD2 : (stdComplexBilin N γ (x ε) * ∏ ν ∈ A'.erase γ, l ν ε) *
          (stdComplexBilin N β (x ε) * ∏ μ ∈ A'.erase β, l μ ε) = D ^ 2 := by
        rw [hprod_er hγ, hprod_er hβ, sq]
      rw [map_smul, smul_eq_mul, ← hD2]; field_simp [hBγ0, hBβ0]
    dsimp only [Ψ]
    simp only [Finset.sum_add_distrib, hδδ, add_zero, mul_add]
    have hb₁ : D ^ 2 * ε * ∑ x_1 ∈ δ, ∑ x_2 ∈ A',
        φ ((stdComplexBilin N x_1 x_2 /
          (stdComplexBilin N x_1 (x ε) * stdComplexBilin N x_2 (x ε)) *
          wedgeForm (stdComplexBilin N) x_1 x_2 a b) • wedge2 x_1 x_2) =
        collinearWeight (fun _ ↦ 1) δ α *
          ∑ β ∈ A', stdComplexBilin N α β * wedgeForm (stdComplexBilin N) α β a b *
            φ (wedge2 α β) * D * ∏ μ ∈ A'.erase β, l μ ε := by
      rw [Finset.mul_sum, collinearWeight_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun β hβ ↦ hδA' γ hγ β hβ
    have hb₂ : D ^ 2 * ε * ∑ x_1 ∈ A', ∑ x_2 ∈ δ,
        φ ((stdComplexBilin N x_1 x_2 /
          (stdComplexBilin N x_1 (x ε) * stdComplexBilin N x_2 (x ε)) *
          wedgeForm (stdComplexBilin N) x_1 x_2 a b) • wedge2 x_1 x_2) =
        collinearWeight (fun _ ↦ 1) δ α *
          ∑ β ∈ A', stdComplexBilin N α β * wedgeForm (stdComplexBilin N) α β a b *
            φ (wedge2 α β) * D * ∏ μ ∈ A'.erase β, l μ ε := by
      rw [Finset.mul_sum, Finset.sum_congr rfl (fun _ _ ↦ Finset.mul_sum _ _ _),
        Finset.sum_comm, collinearWeight_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun γ hγ ↦ hA'δ γ hγ β hβ
    have hb₃ : D ^ 2 * ε * ∑ x_1 ∈ A', ∑ x_2 ∈ A',
        φ ((stdComplexBilin N x_1 x_2 /
          (stdComplexBilin N x_1 (x ε) * stdComplexBilin N x_2 (x ε)) *
          wedgeForm (stdComplexBilin N) x_1 x_2 a b) • wedge2 x_1 x_2) =
        ε * ∑ γ ∈ A', ∑ β ∈ A',
          stdComplexBilin N γ β * wedgeForm (stdComplexBilin N) γ β a b * φ (wedge2 γ β) *
            (∏ ν ∈ A'.erase γ, l ν ε) * (∏ μ ∈ A'.erase β, l μ ε) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun β hβ ↦ hA'A' γ hγ β hβ
    dsimp only [A'] at hb₁ hb₂ hb₃
    rw [hb₁, hb₂, hb₃]; dsimp only [D, A']; ring
  have hΨ_cont : Continuous Ψ := by unfold Ψ l; fun_prop
  have hΨ0 : Ψ 0 = 0 := tendsto_nhds_unique
    (tendsto_nhdsWithin_of_tendsto_nhds hΨ_cont.continuousAt.tendsto)
    (tendsto_const_nhds.congr' hΨ_ev.symm)
  let D₀ := ∏ ν ∈ A', stdComplexBilin N ν y
  have hl0 : ∀ ν, l ν 0 = stdComplexBilin N ν y := fun ν ↦ by simp [l]
  have hΨ0_eq : Ψ 0 = 2 * collinearWeight (fun _ ↦ 1) δ α * D₀ ^ 2 *
      φ (∑ β ∈ A', (stdComplexBilin N α β / stdComplexBilin N β y *
        wedgeForm (stdComplexBilin N) α β a b) • wedge2 α β) := by
    dsimp only [Ψ]
    rw [zero_mul, add_zero]
    simp only [hl0, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have her : stdComplexBilin N β y * ∏ μ ∈ A'.erase β, stdComplexBilin N μ y = D₀ :=
      Finset.mul_prod_erase A' (fun μ ↦ stdComplexBilin N μ y) hβ
    have hBy0 := hA'_ne β hβ
    have hD0_2 : (stdComplexBilin N β y * ∏ μ ∈ A'.erase β, stdComplexBilin N μ y) * D₀ =
        D₀ ^ 2 := by rw [her, sq]
    rw [map_smul, smul_eq_mul, ← hD0_2]
    dsimp only [D₀]; field_simp [hBy0]
  rw [hΨ0_eq] at hΨ0
  have hαδ : α ∈ δ := mem_collinearSet.mpr ⟨hα, IsCollinear.refl α⟩
  have hcw_ne : collinearWeight (fun _ ↦ 1) δ α ≠ 0 :=
    (hasNonzeroCollinearWeights_iff A (fun _ ↦ 1)).mp hw α hα δ Finset.Subset.rfl ⟨α, hαδ⟩ α hαδ
  have hD₀_ne : D₀ ^ 2 ≠ 0 := pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr hA'_ne)
  have hR0 := (mul_eq_zero.mp hΨ0).resolve_left
    (mul_ne_zero (mul_ne_zero two_ne_zero hcw_ne) hD₀_ne)
  exact hR0

private lemma finrank_span_pair_of_not_collinear {V : Type*} [AddCommGroup V] [Module ℂ V]
    {α β : V} (hα : α ≠ 0) (hβ : β ≠ 0) (hncol : ¬IsCollinear β α) :
    Module.finrank ℂ (Submodule.span ℂ ({α, β} : Set V)) = 2 := by
  have hli : LinearIndependent ℂ (![α, β] : Fin 2 → V) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hsum : g 0 • α + g 1 • β = 0 := by simpa [Fin.sum_univ_two] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have hβeq : β = (-(g 1)⁻¹ * g 0) • α := by
        calc β = (g 1)⁻¹ • (g 1 • β) := (inv_smul_smul₀ h1 β).symm
          _ = (g 1)⁻¹ • (-(g 0 • α)) := by rw [eq_neg_of_add_eq_zero_right hsum]
          _ = (-(g 1)⁻¹ * g 0) • α := by module
      by_cases hc0 : -(g 1)⁻¹ * g 0 = 0
      · exact hβ (by rw [hβeq, hc0, zero_smul])
      · exact hncol ((isCollinear_iff β α).mpr ⟨_, hc0, hβeq⟩)
    rw [hg1, zero_smul, add_zero] at hsum
    have hg0 : g 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hα
    intro r; fin_cases r <;> assumption
  have hrange : Set.range (![α, β] : Fin 2 → V) = {α, β} := by ext x; simp [or_comm, eq_comm]
  rw [← hrange, finrank_span_eq_card hli]; simp

/-- Two-plane exterior-bivector identity: for every two-dimensional subspace $\pi \subseteq
\mathbb{C}^N$ and every $\alpha \in \mathcal{A} \cap \pi$,
$\sum_{\beta \in \mathcal{A} \cap \pi} (\alpha, \beta)\, (\alpha \wedge \beta) = 0$. -/
theorem rationalLogPrepotential_twoPlane_wedge_eq_zero {N : ℕ} {A : Finset (Fin N → ℂ)}
    (h0 : ∀ α ∈ A, α ≠ 0) (hw : HasNonzeroCollinearWeights A (fun _ ↦ 1))
    (hcomm : SatisfiesCommutativityOn (coordRationalLogPrepotential A)
      (RationalAnalyticDomain (stdComplexBilin N) A))
    {π : Submodule ℂ (Fin N → ℂ)} (hdim : Module.finrank ℂ π = 2)
    {α : Fin N → ℂ} (hαπ : α ∈ subsystemOfSubspace A π) :
    ∑ β ∈ subsystemOfSubspace A π, stdComplexBilin N α β • wedge2 α β = 0 := by
  classical
  have hαA : α ∈ A := (mem_subsystemOfSubspace.mp hαπ).1
  have hα_mem_π : α ∈ π := (mem_subsystemOfSubspace.mp hαπ).2
  let δπ := collinearSet (subsystemOfSubspace A π) α
  rw [← Finset.sum_sdiff (show δπ ⊆ subsystemOfSubspace A π from
    fun γ hγ ↦ (mem_collinearSet.mp hγ).1)]
  rw [Finset.sum_eq_zero (s := δπ) (fun β hβ ↦ by
    rw [wedge2_eq_zero_of_collinear (mem_collinearSet.mp hβ).2, smul_zero]), add_zero]
  have hsdiff_eq : subsystemOfSubspace A π \ δπ = subsystemOfSubspace A π \ collinearSet A α := by
    ext β; simp only [δπ, Finset.mem_sdiff, mem_collinearSet, mem_subsystemOfSubspace]; tauto
  rw [hsdiff_eq]
  let S := subsystemOfSubspace A π \ collinearSet A α
  rcases S.eq_empty_or_nonempty with hemp | ⟨β₀, hβ₀S⟩
  · simp [S, hemp]
  · rw [Finset.mem_sdiff, mem_collinearSet, mem_subsystemOfSubspace, not_and] at hβ₀S
    have hβ₀A : β₀ ∈ A := hβ₀S.1.1
    have hβ₀ncol : ¬IsCollinear β₀ α := hβ₀S.2 hβ₀A
    have hspan_π : Submodule.span ℂ ({α, β₀} : Set (Fin N → ℂ)) = π :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (by
          rintro x (rfl | rfl)
          · exact hα_mem_π
          · exact hβ₀S.1.2))
        ((finrank_span_pair_of_not_collinear (h0 α hαA) (h0 β₀ hβ₀A) hβ₀ncol).trans hdim.symm)
    obtain ⟨v, hβ₀v, hαv_sp⟩ := exists_stdComplexBilin_eq_one_and_mem_orth (ℂ ∙ α)
      (fun (hm : β₀ ∈ (ℂ ∙ α)) ↦ by
        rcases Submodule.mem_span_singleton.mp hm with ⟨k, hkeq⟩
        exact hβ₀ncol ((isCollinear_iff β₀ α).mpr
          ⟨k, fun hk ↦ h0 β₀ hβ₀A (by simp [← hkeq, hk]), hkeq.symm⟩))
    obtain ⟨a, hαa, _⟩ := exists_stdComplexBilin_eq_one_and_mem_orth (ℂ ∙ β₀)
      (fun (hm : α ∈ (ℂ ∙ β₀)) ↦ by
        rcases Submodule.mem_span_singleton.mp hm with ⟨k, hkeq⟩
        exact hβ₀ncol (IsCollinear.symm ((isCollinear_iff α β₀).mpr
          ⟨k, fun hk ↦ h0 α hαA (by simp [← hkeq, hk]), hkeq.symm⟩)))
    have hαv : stdComplexBilin N α v = 0 := hαv_sp α (Submodule.mem_span_singleton_self α)
    let πperp : Submodule ℂ (Fin N → ℂ) :=
      { carrier := {z | ∀ w ∈ π, stdComplexBilin N w z = 0}
        add_mem' := fun ha hb w hw ↦ by simp [map_add, ha w hw, hb w hw]
        zero_mem' := fun w _ ↦ by simp
        smul_mem' := fun c _ hz w hw ↦ by simp [map_smul, hz w hw] }
    let outForms :=
      (A.filter (fun γ ↦ γ ∉ π)).image (fun γ ↦ (stdComplexBilin N γ).comp πperp.subtype)
    obtain ⟨yperp, hyperp⟩ := exists_forall_apply_ne_zero outForms (fun f hf hf0 ↦ by
      rcases Finset.mem_image.mp hf with ⟨γ, hγf, rfl⟩
      obtain ⟨z, hγz, hzπ⟩ := exists_stdComplexBilin_eq_one_and_mem_orth π
        (Finset.mem_filter.mp hγf).2
      exact one_ne_zero (hγz.symm.trans (LinearMap.congr_fun hf0 ⟨z, hzπ⟩)))
    have hy_in_π : ∀ w ∈ π, stdComplexBilin N w yperp.1 = 0 := yperp.2
    have hy_out : ∀ γ ∈ A, γ ∉ π → stdComplexBilin N γ yperp.1 ≠ 0 := fun γ hγA hγnot ↦
      hyperp ((stdComplexBilin N γ).comp πperp.subtype)
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hγA, hγnot⟩))
    have hBv_ne : ∀ β ∈ S, stdComplexBilin N β v ≠ 0 := fun β hβS hBv0 ↦ by
      have hβ_sp : β ∈ Submodule.span ℂ ({α, β₀} : Set (Fin N → ℂ)) :=
        hspan_π.symm ▸ (mem_subsystemOfSubspace.mp (Finset.mem_sdiff.mp hβS).1).2
      rcases Submodule.mem_span_pair.mp hβ_sp with ⟨p, q, rfl⟩
      rw [LinearMap.BilinForm.add_left, LinearMap.BilinForm.smul_left,
        LinearMap.BilinForm.smul_left, hαv, hβ₀v, mul_zero, zero_add, mul_one] at hBv0
      rw [hBv0, zero_smul, add_zero] at hβS
      have hpA : p • α ∈ A := (mem_subsystemOfSubspace.mp (Finset.mem_sdiff.mp hβS).1).1
      exact (Finset.mem_sdiff.mp hβS).2 (mem_collinearSet.mpr
        ⟨hpA, (isCollinear_iff _ α).mpr ⟨p, fun hp ↦ h0 _ hpA (by simp [hp]), rfl⟩⟩)
    refine eq_zero_of_wedgeEvalLinear_basis_eq_zero fun i j ↦ ?_
    let φ := wedgeEvalLinear (stdComplexBilin N) (stdBasisVec i) (stdBasisVec j)
    let A' := A \ collinearSet A α
    let O := A'.filter (fun γ ↦ γ ∉ π)
    have hSO_union : S ∪ O = A' := by
      ext β; simp only [S, O, A', Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
        mem_subsystemOfSubspace, mem_collinearSet]; tauto
    have hSO_disj : Disjoint S O := Finset.disjoint_left.mpr fun β hS hO ↦
      (Finset.mem_filter.mp hO).2 (mem_subsystemOfSubspace.mp (Finset.mem_sdiff.mp hS).1).2
    let y : ℂ → Fin N → ℂ := fun ε ↦ yperp.1 + ε • v
    let l : (Fin N → ℂ) → ℂ → ℂ := fun ν ε ↦
      stdComplexBilin N ν yperp.1 + ε * stdComplexBilin N ν v
    have hl_eq : ∀ ν ε, l ν ε = stdComplexBilin N ν (y ε) := fun ν ε ↦ by
      simp [l, y, map_add, map_smul]
    have hO_ne : ∀ γ ∈ O, stdComplexBilin N γ yperp.1 ≠ 0 := fun γ hγ ↦
      hy_out γ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).1 (Finset.mem_filter.mp hγ).2
    have hev_valid : ∀ᶠ ε in 𝓝[≠] (0 : ℂ),
        ∀ β ∈ A, ¬IsCollinear β α → stdComplexBilin N β (y ε) ≠ 0 := by
      have hout_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ γ ∈ O, l γ ε ≠ 0 :=
        (eventually_all_finset O).mpr fun γ hγ ↦
          (by unfold l; fun_prop : Continuous (l γ)).continuousAt.eventually_ne
            (by simpa [l] using hO_ne γ hγ)
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hout_ev,
        self_mem_nhdsWithin] with ε hε_O hε0 β hβA hβncol
      by_cases hβπ : β ∈ π
      · have hβS : β ∈ S := Finset.mem_sdiff.mpr
          ⟨mem_subsystemOfSubspace.mpr ⟨hβA, hβπ⟩, fun hm ↦ hβncol (mem_collinearSet.mp hm).2⟩
        simp only [y, map_add, map_smul, hy_in_π β hβπ, zero_add, smul_eq_mul]
        exact mul_ne_zero hε0 (hBv_ne β hβS)
      · rw [← hl_eq]
        exact hε_O β (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
          ⟨hβA, fun hm ↦ hβncol (mem_collinearSet.mp hm).2⟩, hβπ⟩)
    let Ψ : ℂ → ℂ := fun ε ↦
      (∏ ν ∈ O, l ν ε) * (∑ β ∈ S, stdComplexBilin N α β * φ (wedge2 α β)) +
      ε * ∑ γ ∈ O, stdComplexBilin N α γ * wedgeForm (stdComplexBilin N) α γ a v *
        φ (wedge2 α γ) * (∏ ν ∈ O.erase γ, l ν ε)
    have hΨ_ev : Ψ =ᶠ[𝓝[≠] (0 : ℂ)] 0 := by
      filter_upwards [hev_valid, self_mem_nhdsWithin] with ε hval hε0
      have hε : ε ≠ 0 := hε0
      have hαyε : stdComplexBilin N α (y ε) = 0 := by
        simp [y, map_add, map_smul, hy_in_π α hα_mem_π, hαv]
      have hm := rationalLogPrepotential_mirror_wedge_eq_zero h0 hw hcomm hαA hαyε hval a v
      let D := ∏ ν ∈ O, l ν ε
      have hzero : D * ε * φ (∑ β ∈ A', (stdComplexBilin N α β / stdComplexBilin N β (y ε) *
          wedgeForm (stdComplexBilin N) α β a v) • wedge2 α β) = 0 := by
        rw [hm, map_zero, mul_zero]
      rw [Pi.zero_apply, ← hzero, ← hSO_union, Finset.sum_union hSO_disj, map_add, mul_add]
      dsimp only [Ψ]
      congr 1
      · rw [map_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β hβS ↦ ?_
        have hβπ : β ∈ π := (mem_subsystemOfSubspace.mp (Finset.mem_sdiff.mp hβS).1).2
        have hwf : wedgeForm (stdComplexBilin N) α β a v = stdComplexBilin N β v := by
          rw [wedgeForm_apply, hαa, hαv, one_mul, zero_mul, sub_zero]
        have hBy : stdComplexBilin N β (y ε) = ε * stdComplexBilin N β v := by
          simp [y, map_add, map_smul, hy_in_π β hβπ]
        have hBv0 := hBv_ne β hβS
        rw [map_smul, smul_eq_mul, hwf, hBy]
        dsimp only [D]; field_simp [hε, hBv0]
      · rw [map_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ hγO ↦ ?_
        have hγA' : γ ∈ A' := (Finset.mem_filter.mp hγO).1
        have hBγ0 : stdComplexBilin N γ (y ε) ≠ 0 := hval γ (Finset.mem_sdiff.mp hγA').1
          (fun hc ↦ (Finset.mem_sdiff.mp hγA').2
            (mem_collinearSet.mpr ⟨(Finset.mem_sdiff.mp hγA').1, hc⟩))
        have her : stdComplexBilin N γ (y ε) * ∏ ν ∈ O.erase γ, l ν ε = D := by
          rw [← hl_eq]; exact Finset.mul_prod_erase O (fun ν ↦ l ν ε) hγO
        rw [map_smul, smul_eq_mul, ← her]
        field_simp [hBγ0]
    have hΨ_cont : Continuous Ψ := by unfold Ψ l; fun_prop
    have hΨ0 : Ψ 0 = 0 := tendsto_nhds_unique
      (tendsto_nhdsWithin_of_tendsto_nhds hΨ_cont.continuousAt.tendsto)
      (tendsto_const_nhds.congr' hΨ_ev.symm)
    have hl0 : ∀ ν, l ν 0 = stdComplexBilin N ν yperp.1 := fun ν ↦ by simp [l]
    dsimp only [Ψ] at hΨ0
    simp only [zero_mul, add_zero, hl0] at hΨ0
    have hsum0 := (mul_eq_zero.mp hΨ0).resolve_left (Finset.prod_ne_zero_iff.mpr hO_ne)
    rw [map_sum]
    simpa only [map_smul, smul_eq_mul] using hsum0

private lemma subspace_wedge_eq_zero_of_twoPlane {V : Type*} [AddCommGroup V] [Module ℂ V]
    {B : LinearMap.BilinForm ℂ V} {A : Finset V} (h0 : ∀ α ∈ A, α ≠ 0)
    (hplane : ∀ π : Submodule ℂ V, Module.finrank ℂ π = 2 →
      ∀ α ∈ subsystemOfSubspace A π, ∑ β ∈ subsystemOfSubspace A π, B α β • wedge2 α β = 0)
    (U : Submodule ℂ V) {α : V} (hαU : α ∈ subsystemOfSubspace A U) :
    ∑ β ∈ subsystemOfSubspace A U, B α β • wedge2 α β = 0 := by
  classical
  have hαA : α ∈ A := (mem_subsystemOfSubspace.mp hαU).1
  have hα_mem : α ∈ U := (mem_subsystemOfSubspace.mp hαU).2
  let AU := subsystemOfSubspace A U
  rw [← Finset.sum_sdiff (show collinearSet AU α ⊆ AU from fun γ hγ ↦ (mem_collinearSet.mp hγ).1),
    Finset.sum_eq_zero (s := collinearSet AU α) (fun β hβ ↦ by
      rw [wedge2_eq_zero_of_collinear (mem_collinearSet.mp hβ).2, smul_zero]), add_zero]
  let S := AU \ collinearSet AU α
  let span2 : V → Submodule ℂ V := fun β ↦ Submodule.span ℂ ({α, β} : Set V)
  let planes := S.image span2
  let fib : Submodule ℂ V → Finset V := fun π ↦ S.filter (fun γ ↦ γ ∈ π)
  have hdim_S : ∀ γ ∈ S, Module.finrank ℂ (span2 γ) = 2 := fun γ hγ ↦ by
    rw [Finset.mem_sdiff, mem_collinearSet, mem_subsystemOfSubspace, not_and] at hγ
    exact finrank_span_pair_of_not_collinear (h0 α hαA) (h0 γ hγ.1.1) (hγ.2 ⟨hγ.1.1, hγ.1.2⟩)
  have hdisj : (planes : Set (Submodule ℂ V)).PairwiseDisjoint fib := by
    intro π₁ h₁ π₂ h₂ hne; change Disjoint (fib π₁) (fib π₂)
    rw [Finset.disjoint_left]; intro γ hγ₁ hγ₂
    rcases Finset.mem_image.mp h₁ with ⟨β₁, hβ₁S, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨β₂, hβ₂S, rfl⟩
    have hγS : γ ∈ S := (Finset.mem_filter.mp hγ₁).1
    have _ : FiniteDimensional ℂ (span2 β₁) :=
      Module.finite_of_finrank_pos (by have := hdim_S β₁ hβ₁S; omega)
    have _ : FiniteDimensional ℂ (span2 β₂) :=
      Module.finite_of_finrank_pos (by have := hdim_S β₂ hβ₂S; omega)
    have hle₁ : span2 γ ≤ span2 β₁ := Submodule.span_le.mpr (by
      rintro x (rfl | rfl)
      · exact Submodule.subset_span (by simp)
      · exact (Finset.mem_filter.mp hγ₁).2)
    have hle₂ : span2 γ ≤ span2 β₂ := Submodule.span_le.mpr (by
      rintro x (rfl | rfl)
      · exact Submodule.subset_span (by simp)
      · exact (Finset.mem_filter.mp hγ₂).2)
    exact hne ((Submodule.eq_of_le_of_finrank_eq hle₁
      ((hdim_S γ hγS).trans (hdim_S β₁ hβ₁S).symm)).symm.trans
      (Submodule.eq_of_le_of_finrank_eq hle₂ ((hdim_S γ hγS).trans (hdim_S β₂ hβ₂S).symm)))
  have hbiU : planes.biUnion fib = S := by
    ext γ; simp only [planes, fib, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hγS, _⟩ ↦ hγS, fun hγS ↦
      ⟨span2 γ, ⟨γ, hγS, rfl⟩, hγS, Submodule.subset_span (by simp)⟩⟩
  change ∑ γ ∈ S, B α γ • wedge2 α γ = 0
  rw [← hbiU, Finset.sum_biUnion hdisj]
  refine Finset.sum_eq_zero fun π hπ ↦ ?_
  rcases Finset.mem_image.mp hπ with ⟨β, hβS, rfl⟩
  have hβU : β ∈ U := (mem_subsystemOfSubspace.mp (Finset.mem_sdiff.mp hβS).1).2
  have hπU : span2 β ≤ U := Submodule.span_le.mpr (by rintro x (rfl | rfl) <;> assumption)
  have hfib_eq : fib (span2 β) =
      subsystemOfSubspace A (span2 β) \ collinearSet (subsystemOfSubspace A (span2 β)) α := by
    ext γ; simp only [fib, S, AU, Finset.mem_filter, Finset.mem_sdiff, mem_collinearSet,
      mem_subsystemOfSubspace]; tauto
  rw [hfib_eq]
  have htot := hplane (span2 β) (hdim_S β hβS) α
    (mem_subsystemOfSubspace.mpr ⟨hαA, Submodule.subset_span (Set.mem_insert α {β})⟩)
  rw [← Finset.sum_sdiff (show collinearSet (subsystemOfSubspace A (span2 β)) α ⊆
      subsystemOfSubspace A (span2 β) from fun γ hγ ↦ (mem_collinearSet.mp hγ).1),
    Finset.sum_eq_zero (s := collinearSet (subsystemOfSubspace A (span2 β)) α) (fun γ hγ ↦ by
      rw [wedge2_eq_zero_of_collinear (mem_collinearSet.mp hγ).2, smul_zero]), add_zero] at htot
  exact htot

private lemma isWellDistributedOn_or_isReducible_of_subspace_wedge {V : Type*} [AddCommGroup V]
    [Module ℂ V] {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm) {A : Finset V}
    (h0 : ∀ α ∈ A, α ≠ 0) (U : Submodule ℂ V)
    (hU : Submodule.span ℂ (subsystemOfSubspace A U : Set V) = U)
    (hwedge : ∀ α ∈ subsystemOfSubspace A U,
      ∑ β ∈ subsystemOfSubspace A U, B α β • wedge2 α β = 0) :
    IsWellDistributedOn B (subsystemOfSubspace A U) (fun _ ↦ 1) U ∨
      IsReducibleSubsystem A (subsystemOfSubspace A U) := by
  classical
  let BU := subsystemOfSubspace A U
  let MU := canonicalOp B BU (fun _ ↦ 1)
  let SpecU := canonicalSpectrum B BU (fun _ ↦ 1)
  have heig : ∀ α ∈ BU, α ∈ Module.End.eigenspace MU (canonicalEigenvalue B BU (fun _ ↦ 1) α) := by
    intro α hα
    have hα0 : α ≠ 0 := h0 α (mem_subsystemOfSubspace.mp hα).1
    have hw0 : wedge2 α (MU α) = 0 := by
      rw [canonicalOp_apply, wedge2_sum_right, Finset.sum_congr rfl (fun β _ ↦ by
        rw [one_mul, hB.eq β α, wedge2_smul_right]), hwedge α hα]
    rcases (wedge2_eq_zero_iff hα0).mp hw0 with ⟨μ, hμ⟩
    rw [Module.End.mem_eigenspace_iff, canonicalEigenvalue_def, collinearRatio_spec hα0 hμ, hμ]
  by_cases hcard : SpecU.card ≤ 1
  · left; rw [isWellDistributedOn_iff]
    rcases SpecU.eq_empty_or_nonempty with hemp | hne
    · refine ⟨0, fun u hu _ _ ↦ ?_⟩
      have hBU0 : BU = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun α hα ↦ by
        have hm : canonicalEigenvalue B BU (fun _ ↦ 1) α ∈ SpecU :=
          mem_canonicalSpectrum.mpr ⟨α, hα, rfl⟩
        rw [hemp] at hm; exact Finset.notMem_empty _ hm
      dsimp only [BU] at hBU0
      have hU_bot : U = ⊥ := by rw [← hU, hBU0, Finset.coe_empty, Submodule.span_empty]
      have hu0 : u = 0 := (Submodule.mem_bot ℂ).mp (by rwa [hU_bot] at hu)
      rw [hu0, map_zero, LinearMap.zero_apply, zero_mul]
    · rcases Finset.card_eq_one.mp (le_antisymm hcard (Finset.card_pos.mpr hne)) with ⟨μ, hSpecμ⟩
      have hU_le : U ≤ Module.End.eigenspace MU μ := by
        rw [← hU, Submodule.span_le]; intro α hα
        have hm : canonicalEigenvalue B BU (fun _ ↦ 1) α ∈ SpecU :=
          mem_canonicalSpectrum.mpr ⟨α, hα, rfl⟩
        rw [hSpecμ, Finset.mem_singleton] at hm
        exact hm ▸ heig α hα
      exact ⟨μ, fun u hu v _ ↦ canonicalForm_eq_smul_on_eigenspace B BU _ (hU_le hu) v⟩
  · right
    rcases Finset.one_lt_card.mp (Nat.lt_of_not_ge hcard) with ⟨μ₁, hμ₁, μ₂, hμ₂, hμ₁₂⟩
    let W₁ : Submodule ℂ V := Module.End.eigenspace MU μ₁ ⊓ U
    let W₂ : Submodule ℂ V := (SpecU.erase μ₁).sup (Module.End.eigenspace MU) ⊓ U
    rw [isReducibleSubsystem_iff]
    refine ⟨subsystemOfSubspace A W₁, subsystemOfSubspace A W₂,
      isSubsystem_subsystemOfSubspace A W₁, isSubsystem_subsystemOfSubspace A W₂, ?_, ?_, ?_, ?_⟩
    · rcases mem_canonicalSpectrum.mp hμ₁ with ⟨α₁, hα₁, rfl⟩
      exact ⟨α₁, mem_subsystemOfSubspace.mpr
        ⟨(mem_subsystemOfSubspace.mp hα₁).1, heig α₁ hα₁, (mem_subsystemOfSubspace.mp hα₁).2⟩⟩
    · rcases mem_canonicalSpectrum.mp hμ₂ with ⟨α₂, hα₂, rfl⟩
      exact ⟨α₂, mem_subsystemOfSubspace.mpr ⟨(mem_subsystemOfSubspace.mp hα₂).1,
        Finset.le_sup (f := Module.End.eigenspace MU) (Finset.mem_erase.mpr ⟨hμ₁₂.symm, hμ₂⟩)
          (heig α₂ hα₂), (mem_subsystemOfSubspace.mp hα₂).2⟩⟩
    · rw [Finset.disjoint_left]; intro α h₁ h₂; rw [mem_subsystemOfSubspace] at h₁ h₂
      have hdisj := (Finset.supIndep_iff_disjoint_erase.mp
        (iSupIndep_iff_supIndep.mp (Module.End.eigenspaces_iSupIndep MU) SpecU)) μ₁ hμ₁
      exact h0 α h₁.1 ((Submodule.mem_bot ℂ).mp (hdisj.le_bot ⟨h₁.2.1, h₂.2.1⟩))
    · ext α; simp only [Finset.mem_union, mem_subsystemOfSubspace]
      refine ⟨fun ⟨hαA, hαU⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨hA, hW⟩ ↦ ⟨hA, hW.2⟩)
        (fun ⟨hA, hW⟩ ↦ ⟨hA, hW.2⟩)⟩
      have hαBU : α ∈ BU := mem_subsystemOfSubspace.mpr ⟨hαA, hαU⟩
      by_cases h : canonicalEigenvalue B BU (fun _ ↦ 1) α = μ₁
      · exact Or.inl ⟨hαA, h ▸ heig α hαBU, hαU⟩
      · exact Or.inr ⟨hαA, Finset.le_sup (f := Module.End.eigenspace MU)
          (Finset.mem_erase.mpr ⟨h, mem_canonicalSpectrum.mpr ⟨α, hαBU, rfl⟩⟩) (heig α hαBU), hαU⟩

/-- If $F(x) = \sum_{\alpha \in \mathcal{A}} (\alpha, x)^2 \log(\alpha, x)$ satisfies the
commutativity equations on `RationalAnalyticDomain`, $0 \notin \mathcal{A}$, unit collinear weights
do not vanish, and $\mathcal{A}$ is irreducible and spans $\mathbb{C}^N$, then $\mathcal{A}$ is a
(rational) complex Euclidean $\vee$-system. -/
theorem isRationalComplexEuclideanVSystem_of_logPrepotential {N : ℕ} {A : Finset (Fin N → ℂ)}
    (h0 : ∀ α ∈ A, α ≠ 0) (hw : HasNonzeroCollinearWeights A (fun _ ↦ 1))
    (hspan : Submodule.span ℂ (A : Set (Fin N → ℂ)) = ⊤) (hirred : IsIrreducibleSubsystem A A)
    (hcomm : SatisfiesCommutativityOn (coordRationalLogPrepotential A)
      (RationalAnalyticDomain (stdComplexBilin N) A)) :
    IsRationalComplexEuclideanVSystem (stdComplexBilin N) A := by
  have hplane := fun (π : Submodule ℂ (Fin N → ℂ)) (hdim : Module.finrank ℂ π = 2)
    (α : Fin N → ℂ) (hα : α ∈ subsystemOfSubspace A π) ↦
    rationalLogPrepotential_twoPlane_wedge_eq_zero h0 hw hcomm hdim hα
  have htop_eq : subsystemOfSubspace A (⊤ : Submodule ℂ (Fin N → ℂ)) = A := by
    ext α; simp [mem_subsystemOfSubspace]
  have hdich_top := isWellDistributedOn_or_isReducible_of_subspace_wedge
    (stdComplexBilin_isSymm N) h0 ⊤ (by rwa [htop_eq])
    (fun α hα ↦ subspace_wedge_eq_zero_of_twoPlane h0 hplane ⊤ hα)
  rw [htop_eq] at hdich_top; rw [isRationalComplexEuclideanVSystem_iff]
  refine ⟨?_, fun π hdim hπspan ↦ ?_⟩
  · rcases (isWellDistributedOn_iff (stdComplexBilin N) A (fun _ ↦ 1) ⊤).mp
      (hdich_top.resolve_right ((isIrreducibleSubsystem_iff A A).mp hirred).2) with ⟨μ, hμ⟩
    exact (isWellDistributed_iff _ A _).mpr ⟨μ, fun u v ↦ hμ u trivial v trivial⟩
  · exact (isWellDistributedOn_or_isReducible_of_subspace_wedge (stdComplexBilin_isSymm N) h0 π
      hπspan (fun α hα ↦ hplane π hdim α hα)).symm

/-- Lattice-hypothesis corollary: if $\mathcal{A}$ belongs to a full-rank lattice of $\mathbb{C}^N$,
$0 \notin \mathcal{A}$, $\mathcal{A}$ is irreducible and spans $\mathbb{C}^N$, and
`coordRationalLogPrepotential A` satisfies the commutativity equations, then $\mathcal{A}$ is a
(rational) complex Euclidean $\vee$-system. -/
theorem isRationalComplexEuclideanVSystem_of_logPrepotential_fullRankLattice {N : ℕ}
    {A : Finset (Fin N → ℂ)} (h0 : ∀ α ∈ A, α ≠ 0) (hlat : BelongsToFullRankLattice A)
    (hspan : Submodule.span ℂ (A : Set (Fin N → ℂ)) = ⊤) (hirred : IsIrreducibleSubsystem A A)
    (hcomm : SatisfiesCommutativityOn (coordRationalLogPrepotential A)
      (RationalAnalyticDomain (stdComplexBilin N) A)) :
    IsRationalComplexEuclideanVSystem (stdComplexBilin N) A :=
  isRationalComplexEuclideanVSystem_of_logPrepotential h0
    (hasNonzeroCollinearWeights_one_of_belongsToFullRankLattice h0 hlat) hspan hirred hcomm

/-- Orthogonality of reducible two-plane subsystems for logarithmic prepotential solutions of the
commutativity equations. -/
theorem rationalLogPrepotential_reducible_twoPlane_orthogonal {N : ℕ} {A : Finset (Fin N → ℂ)}
    (h0 : ∀ α ∈ A, α ≠ 0) (hw : HasNonzeroCollinearWeights A (fun _ ↦ 1))
    (hcomm : SatisfiesCommutativityOn (coordRationalLogPrepotential A)
      (RationalAnalyticDomain (stdComplexBilin N) A))
    {π : Submodule ℂ (Fin N → ℂ)} (hdim : Module.finrank ℂ π = 2)
    {B₁ B₂ : Finset (Fin N → ℂ)} (hsub₁ : IsSubsystem A B₁) (hsub₂ : IsSubsystem A B₂)
    (hne₁ : B₁.Nonempty) (hne₂ : B₂.Nonempty) (hdisj : Disjoint B₁ B₂)
    (hunion : (by classical exact subsystemOfSubspace A π = B₁ ∪ B₂)) :
    ∀ u ∈ Submodule.span ℂ (B₁ : Set (Fin N → ℂ)),
      ∀ v ∈ Submodule.span ℂ (B₂ : Set (Fin N → ℂ)), stdComplexBilin N u v = 0 := by
  refine reducible_twoDim_subsystem_orthogonal (stdComplexBilin N) h0 hw hdim
    hsub₁ hsub₂ hne₁ hne₂ hdisj (by classical convert hunion)
    fun α hα ↦ ?_
  classical
  have htot := rationalLogPrepotential_twoPlane_wedge_eq_zero h0 hw hcomm hdim hα
  rw [← Finset.sum_sdiff (show collinearSet (subsystemOfSubspace A π) α ⊆ subsystemOfSubspace A π
      from fun γ hγ ↦ (mem_collinearSet.mp hγ).1),
    Finset.sum_eq_zero (s := collinearSet (subsystemOfSubspace A π) α) (fun β hβ ↦ by
      rw [wedge2_eq_zero_of_collinear (mem_collinearSet.mp hβ).2, smul_zero]), add_zero] at htot
  rw [← htot]
  refine Finset.sum_congr ?_ fun _ _ ↦ one_smul ℂ _
  ext β; simp only [Finset.mem_sdiff, mem_collinearSet, mem_subsystemOfSubspace]; tauto

/-- Lattice-hypothesis corollary of `rationalLogPrepotential_reducible_twoPlane_orthogonal`. -/
theorem rationalLogPrepotential_reducible_twoPlane_orthogonal_fullRankLattice {N : ℕ}
    {A : Finset (Fin N → ℂ)} (h0 : ∀ α ∈ A, α ≠ 0) (hlat : BelongsToFullRankLattice A)
    (hcomm : SatisfiesCommutativityOn (coordRationalLogPrepotential A)
      (RationalAnalyticDomain (stdComplexBilin N) A))
    {π : Submodule ℂ (Fin N → ℂ)} (hdim : Module.finrank ℂ π = 2)
    {B₁ B₂ : Finset (Fin N → ℂ)} (hsub₁ : IsSubsystem A B₁) (hsub₂ : IsSubsystem A B₂)
    (hne₁ : B₁.Nonempty) (hne₂ : B₂.Nonempty) (hdisj : Disjoint B₁ B₂)
    (hunion : (by classical exact subsystemOfSubspace A π = B₁ ∪ B₂)) :
    ∀ u ∈ Submodule.span ℂ (B₁ : Set (Fin N → ℂ)),
      ∀ v ∈ Submodule.span ℂ (B₂ : Set (Fin N → ℂ)), stdComplexBilin N u v = 0 :=
  rationalLogPrepotential_reducible_twoPlane_orthogonal h0
    (hasNonzeroCollinearWeights_one_of_belongsToFullRankLattice h0 hlat)
    hcomm hdim hsub₁ hsub₂ hne₁ hne₂ hdisj hunion

end RationalCommutativity

/-! ### Rescaling Irreducible Euclidean Trigonometric V-Systems -/

section SqrtRescaling

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Every irreducible Euclidean trigonometric $\vee$-system $(\mathcal{A}, c)$ spanning $V$ with
symmetric $B$ is well-distributed on $V$, and on every subspace $U = \langle \mathcal{A} \cap U
\rangle$ the subsystem $\mathcal{A} \cap U$ is either reducible or well-distributed on $U$. -/
theorem irreducible_isEuclideanTrigVSystem_isWellDistributed {B : LinearMap.BilinForm ℂ V}
    (hB : B.IsSymm) {A : Finset V} {c : V → ℂ} (hV : IsEuclideanTrigVSystem B A c)
    (hspan : Submodule.span ℂ (A : Set V) = ⊤) (hirred : IsIrreducibleSubsystem A A) :
    IsWellDistributed B A c ∧
      ∀ U : Submodule ℂ V,
        Submodule.span ℂ (subsystemOfSubspace A U : Set V) = U →
        IsReducibleSubsystem A (subsystemOfSubspace A U) ∨
          IsWellDistributedOn B (subsystemOfSubspace A U) c U := by
  have htop_eq : subsystemOfSubspace A (⊤ : Submodule ℂ V) = A := by
    ext α; simp [mem_subsystemOfSubspace]
  have hdich := isWellDistributedOn_or_isReducibleSubsystem hB hV ⊤ (by rwa [htop_eq])
  rw [htop_eq] at hdich
  rcases (isWellDistributedOn_iff B A c ⊤).mp
      (hdich.resolve_right ((isIrreducibleSubsystem_iff A A).mp hirred).2) with ⟨μ, hμ⟩
  exact ⟨(isWellDistributed_iff B A c).mpr ⟨μ, fun u v ↦ hμ u trivial v trivial⟩,
    fun U hUspan ↦ (isWellDistributedOn_or_isReducibleSubsystem hB hV U hUspan).symm⟩

/-- If $(\mathcal{A}, c)$ is an irreducible Euclidean trigonometric $\vee$-system spanning $V$ with
nonzero multiplicities $c_\alpha = s_\alpha^2 \neq 0$ such that $\alpha \mapsto s_\alpha \alpha$ is
injective on $\mathcal{A}$, then $\{s_\alpha \alpha \mid \alpha \in \mathcal{A}\}$ is a (rational)
complex Euclidean $\vee$-system. -/
theorem isRationalComplexEuclideanVSystem_image_sqrt {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm)
    {A : Finset V} {c s : V → ℂ} (hV : IsEuclideanTrigVSystem B A c)
    (hspan : Submodule.span ℂ (A : Set V) = ⊤) (hirred : IsIrreducibleSubsystem A A)
    (hc : ∀ α ∈ A, c α ≠ 0) (hs : ∀ α ∈ A, s α ^ 2 = c α)
    (hinj : Set.InjOn (fun α ↦ s α • α) (A : Set V)) :
    IsRationalComplexEuclideanVSystem B (by classical exact A.image fun α ↦ s α • α) := by
  classical
  let f : V → V := fun α ↦ s α • α
  let A' : Finset V := A.image f
  have hs0 : ∀ α ∈ A, s α ≠ 0 := fun α hα h0 ↦ hc α hα (by rw [← hs α hα, h0, sq, zero_mul])
  have hsub_img : ∀ W : Submodule ℂ V,
      subsystemOfSubspace A' W = (subsystemOfSubspace A W).image f := fun W ↦ by
    ext γ; simp only [A', mem_subsystemOfSubspace, Finset.mem_image]
    constructor
    · rintro ⟨⟨α, hαA, rfl⟩, hW⟩
      exact ⟨α, ⟨hαA, (Submodule.smul_mem_iff W (hs0 α hαA)).mp hW⟩, rfl⟩
    · rintro ⟨α, ⟨hαA, hαW⟩, rfl⟩
      exact ⟨⟨α, hαA, rfl⟩, W.smul_mem (s α) hαW⟩
  have hform_img : ∀ {S : Finset V}, S ⊆ A → ∀ x y : V,
      canonicalForm B (S.image f) (fun _ ↦ 1) x y = canonicalForm B S c x y := by
    intro S hSA x y
    rw [canonicalForm_apply, canonicalForm_apply,
      Finset.sum_image (hinj.mono (Finset.coe_subset.mpr hSA))]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    simp only [one_mul, LinearMap.BilinForm.smul_left]; rw [← hs α (hSA hα)]; ring
  have hspan_img : ∀ W : Submodule ℂ V,
      Submodule.span ℂ (subsystemOfSubspace A' W : Set V) =
        Submodule.span ℂ (subsystemOfSubspace A W : Set V) := fun W ↦ by
    rw [hsub_img W, Finset.coe_image]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨α, hα, rfl⟩; exact Submodule.smul_mem _ (s α) (Submodule.subset_span hα)
    · intro α hα
      have hmem : s α • α ∈ Submodule.span ℂ (f '' (subsystemOfSubspace A W : Set V)) :=
        Submodule.subset_span ⟨α, hα, rfl⟩
      simpa [inv_smul_smul₀ (hs0 α (mem_subsystemOfSubspace.mp hα).1)] using
        Submodule.smul_mem _ (s α)⁻¹ hmem
  rcases irreducible_isEuclideanTrigVSystem_isWellDistributed hB hV hspan hirred with ⟨hwd, h2⟩
  rw [isRationalComplexEuclideanVSystem_iff]
  refine ⟨?_, fun π _ hπspan' ↦ ?_⟩
  · rcases (isWellDistributed_iff B A c).mp hwd with ⟨μ, hμ⟩
    exact (isWellDistributed_iff B A' _).mpr ⟨μ, fun u v ↦ by
      rw [hform_img Finset.Subset.rfl u v, hμ u v]⟩
  · rcases h2 π (by rwa [← hspan_img π]) with hred | hwdπ
    · left
      rcases (isReducibleSubsystem_iff A (subsystemOfSubspace A π)).mp hred with
        ⟨B₁, B₂, hB₁, hB₂, hne₁, hne₂, hdisj, hunion⟩
      rcases (isSubsystem_iff A B₁).mp hB₁ with ⟨W₁, hW₁⟩
      rcases (isSubsystem_iff A B₂).mp hB₂ with ⟨W₂, hW₂⟩
      have hB₁_eq : B₁ = subsystemOfSubspace A W₁ := by ext α; simp [mem_subsystemOfSubspace, hW₁]
      have hB₂_eq : B₂ = subsystemOfSubspace A W₂ := by ext α; simp [mem_subsystemOfSubspace, hW₂]
      rw [isReducibleSubsystem_iff]
      refine ⟨subsystemOfSubspace A' W₁, subsystemOfSubspace A' W₂,
        isSubsystem_subsystemOfSubspace A' W₁, isSubsystem_subsystemOfSubspace A' W₂,
        by rw [hsub_img W₁, ← hB₁_eq]; exact hne₁.image f,
        by rw [hsub_img W₂, ← hB₂_eq]; exact hne₂.image f, ?_,
        by rw [hsub_img π, hsub_img W₁, hsub_img W₂, ← hB₁_eq, ← hB₂_eq, hunion,
          Finset.image_union]⟩
      rw [hsub_img W₁, hsub_img W₂, ← hB₁_eq, ← hB₂_eq, Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨α₁, hα₁, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨α₂, hα₂, hfeq⟩
      exact Finset.disjoint_left.mp hdisj hα₁
        (hinj ((hW₁ α₁).mp hα₁).1 ((hW₂ α₂).mp hα₂).1 hfeq.symm ▸ hα₂)
    · right
      rcases (isWellDistributedOn_iff B _ c π).mp hwdπ with ⟨μ, hμ⟩
      exact (isWellDistributedOn_iff B _ _ π).mpr ⟨μ, fun u hu v hv ↦ by
        rw [hsub_img π, hform_img (fun α hα ↦ (mem_subsystemOfSubspace.mp hα).1) u v,
          hμ u hu v hv]⟩

/-- When all collinear pairs in $\mathcal{A}$ are of the form $\pm \alpha$ with equal
multiplicities $c_{-\alpha} = c_\alpha \neq 0$ and $0 \notin \mathcal{A}$, the square-root choice
$s(\alpha) = \exp(\frac{1}{2} \log c_\alpha)$ satisfies $s(\alpha)^2 = c_\alpha$ and makes
$\alpha \mapsto s(\alpha)\alpha$ injective on $\mathcal{A}$. -/
theorem exists_sqrt_injOn_of_pm_collinear {A : Finset V} {c : V → ℂ}
    (h0 : ∀ α ∈ A, α ≠ 0) (hc : ∀ α ∈ A, c α ≠ 0)
    (hcol : ∀ α ∈ A, ∀ β ∈ A, IsCollinear α β → α = β ∨ α = -β)
    (heven : ∀ α ∈ A, -α ∈ A → c (-α) = c α) :
    ∃ s : V → ℂ, (∀ α ∈ A, s α ^ 2 = c α) ∧ Set.InjOn (fun α ↦ s α • α) (A : Set V) := by
  let s : V → ℂ := fun α ↦ Complex.exp (Complex.log (c α) / 2)
  refine ⟨s, fun α hα ↦ ?_, fun α hα β hβ heq ↦ ?_⟩
  · dsimp [s]
    rw [← Complex.exp_nat_mul, show (2 : ℕ) * (Complex.log (c α) / 2) = Complex.log (c α) by ring,
      Complex.exp_log (hc α hα)]
  · dsimp only at heq
    have hs0 : s α ≠ 0 := Complex.exp_ne_zero _
    have hsβ0 : s β ≠ 0 := Complex.exp_ne_zero _
    have hαβ : α = ((s α)⁻¹ * s β) • β := by
      calc α = (s α)⁻¹ • (s α • α) := (inv_smul_smul₀ hs0 α).symm
        _ = (s α)⁻¹ • (s β • β) := by rw [heq]
        _ = ((s α)⁻¹ * s β) • β := (mul_smul (s α)⁻¹ (s β) β).symm
    have hcolαβ := (isCollinear_iff α β).mpr ⟨(s α)⁻¹ * s β,
      mul_ne_zero (inv_ne_zero hs0) hsβ0, hαβ⟩
    rcases hcol α hα β hβ hcolαβ with h | hneg
    · exact h
    · have hβ_eq : β = -α := by rw [hneg, neg_neg]
      have hs_eq : s β = s α := by dsimp [s]; rw [hβ_eq, heven α hα (hβ_eq ▸ hβ)]
      have hzero : ((2 : ℂ) * s α) • β = 0 := by
        calc ((2 : ℂ) * s α) • β = -(s α • (-β)) + s α • β := by module
          _ = -(s α • α) + s β • β := by rw [← hneg, hs_eq]
          _ = 0 := by rw [heq, neg_add_cancel]
      exact False.elim
        (h0 β hβ ((smul_eq_zero.mp hzero).resolve_left (mul_ne_zero two_ne_zero hs0)))

end SqrtRescaling

end

end Papers.arxiv_2210_03111
