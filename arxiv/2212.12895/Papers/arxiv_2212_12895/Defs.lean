module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wenhua Qian, Dandan Xiao, Tanghong Tao, Wenming Wu, and Xin Yi, "Joint spectrum shrinking maps
on projections", arXiv:2212.12895 (arXiv:2212.12895v1), https://arxiv.org/abs/2212.12895.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Spectral.JointSpectrum.Basic
public import PaperLib.Analysis.Spectral.JointSpectrum.ProjectionLattice
public import PaperLib.Analysis.Spectral.JointSpectrum.TwoProjections
public import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Domain Definitions for Joint Spectrum Maps on Orthogonal Projections

Canonical operator-theoretic carriers, lattice operations, joint-spectrum shrinking and preserving
predicates, and ring-automorphism-induced projection maps on complex Hilbert spaces.

## Main declarations

* `Papers.arxiv_2212_12895.StarProj`: the space `𝒫(H)` of orthogonal projections
  `{P : H →L[ℂ] H // IsStarProjection P}` on a complex Hilbert space `H`.
* `Papers.arxiv_2212_12895.GrassmannProj`: the order-`r` Grassmann space `𝒫_r(H)` of rank-`r`
  orthogonal projections `{P : StarProj H // P.1.projRank = r}`.
* `Papers.arxiv_2212_12895.projCompl`, `Papers.arxiv_2212_12895.rankOneStarProj`,
  `Papers.arxiv_2212_12895.rankOneGrassmannProj`,
  `Papers.arxiv_2212_12895.starProjOfSubmodule`: orthocomplement, rank-one projections, and
  orthogonal projection onto a submodule.
* `Papers.arxiv_2212_12895.projJoinS`, `Papers.arxiv_2212_12895.projMeetS`,
  `Papers.arxiv_2212_12895.projISupS`, `Papers.arxiv_2212_12895.projIInfS`: binary and indexed
  lattice operations on `StarProj H`.
* `Papers.arxiv_2212_12895.unitaryConjStarProj`,
  `Papers.arxiv_2212_12895.antiunitaryConjStarProj`,
  `Papers.arxiv_2212_12895.unitaryConjGrassmannProj`,
  `Papers.arxiv_2212_12895.antiunitaryConjGrassmannProj`: unitary and antiunitary conjugation on
  `StarProj H` and `GrassmannProj H r`.
* `Papers.arxiv_2212_12895.IsJointSpectrumShrinking`,
  `Papers.arxiv_2212_12895.IsJointSpectrumPreserving`,
  `Papers.arxiv_2212_12895.IsJointSpectrumShrinkingRankOne`,
  `Papers.arxiv_2212_12895.IsJointSpectrumPreservingRankOne`: `k`-tuple joint-spectrum shrinking
  and preserving predicates on `StarProj H` and `GrassmannProj H 1`, together with arity
  monotonicity (`IsJointSpectrumShrinking.mono`, `IsJointSpectrumShrinkingRankOne.mono`).
* `Papers.arxiv_2212_12895.semilinearBasisEquiv`: the `f`-semilinear equivalence `H ≃ₛₗ[f] H`
  sending `∑ i, z i • α i` to `∑ i, f (z i) • β i` for an orthonormal basis `α`, a basis `β`, and
  a ring automorphism `f : ℂ ≃+* ℂ`.
* `Papers.arxiv_2212_12895.inducedProjMap`, `Papers.arxiv_2212_12895.inducedProjEquiv`,
  `Papers.arxiv_2212_12895.inducedRankOneProjMap`,
  `Papers.arxiv_2212_12895.isJointSpectrumPreserving_two_inducedProjMap`: the projection map
  `ψ : StarProj H → StarProj H` determined by `(ψ P)(H) = {f̂(P ξ) | ξ ∈ H}` and its rank,
  lattice, and pairwise joint-spectrum preservation properties.

## Source correspondence

* Standing projection-space and joint-spectrum definitions: Section 1 and Section 2 of
  `main.tex` (`arXiv:2212.12895v1`).
* `Papers.arxiv_2212_12895.semilinearBasisEquiv`: `\label{def 2.18}`.
* `Papers.arxiv_2212_12895.inducedProjMap`,
  `Papers.arxiv_2212_12895.inducedProjEquiv`,
  `Papers.arxiv_2212_12895.projRank_inducedProjMap`,
  `Papers.arxiv_2212_12895.inducedProjMap_projJoinS`,
  `Papers.arxiv_2212_12895.inducedProjMap_projMeetS`,
  `Papers.arxiv_2212_12895.isJointSpectrumPreserving_two_inducedProjMap`: `\label{rem 2.19}`.
-/

public section

open scoped InnerProductSpace ComplexOrder

namespace Papers.arxiv_2212_12895

/-! ### Part 1: Projection spaces `StarProj` and `GrassmannProj` -/

/-- The space `𝒫(H)` of orthogonal projections (`IsStarProjection`) on a complex Hilbert space
`H`. -/
abbrev StarProj (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Type _ := {P : H →L[ℂ] H // IsStarProjection P}

/-- The order-`r` Grassmann space `𝒫_r(H)` of orthogonal projections on `H` of rank `r`. -/
abbrev GrassmannProj (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (r : ℕ) : Type _ := {P : StarProj H // P.1.projRank = r}

section StarProjBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The zero orthogonal projection `0 ∈ 𝒫(H)`. -/
scoped instance instZeroStarProj : Zero (StarProj H) := ⟨⟨0, .zero (H →L[ℂ] H)⟩⟩

/-- The identity orthogonal projection `1 ∈ 𝒫(H)`. -/
scoped instance instOneStarProj : One (StarProj H) := ⟨⟨1, .one (H →L[ℂ] H)⟩⟩

/-- Default inhabitant `0` of `StarProj H`. -/
scoped instance instInhabitedStarProj : Inhabited (StarProj H) := ⟨0⟩

@[simp] theorem val_zero_starProj : ((0 : StarProj H) : H →L[ℂ] H) = 0 := rfl

@[simp] theorem val_one_starProj : ((1 : StarProj H) : H →L[ℂ] H) = 1 := rfl

/-- Extensionality for `StarProj H` via underlying operators. -/
theorem starProj_ext {P Q : StarProj H} (h : P.1 = Q.1) : P = Q := Subtype.ext h

@[simp] theorem starProj_ext_iff {P Q : StarProj H} : P = Q ↔ P.1 = Q.1 := Subtype.ext_iff

theorem starProj_le_iff {P Q : StarProj H} : P ≤ Q ↔ P.1 ≤ Q.1 := Iff.rfl

/-- Two orthogonal projections in `StarProj H` are equal iff their ranges coincide. -/
theorem starProj_ext_projRange {P Q : StarProj H} :
    P = Q ↔ P.1.projRange = Q.1.projRange :=
  ⟨fun h ↦ by rw [h], fun h ↦ starProj_ext (P.2.projRange_injective Q.2 h)⟩

/-- Extensionality for `GrassmannProj H r` via underlying operators. -/
theorem grassmannProj_ext {r : ℕ} {P Q : GrassmannProj H r} (h : P.1.1 = Q.1.1) : P = Q :=
  Subtype.ext (Subtype.ext h)

@[simp] theorem grassmannProj_ext_iff {r : ℕ} {P Q : GrassmannProj H r} : P = Q ↔ P.1 = Q.1 :=
  Subtype.ext_iff

/-- Every orthogonal projection satisfies `0 ≤ P` in the Loewner order. -/
theorem zero_le_starProj (P : StarProj H) : (0 : StarProj H) ≤ P := P.2.nonneg

/-- Every orthogonal projection satisfies `P ≤ 1` in the Loewner order. -/
theorem starProj_le_one (P : StarProj H) : P ≤ (1 : StarProj H) := by
  rw [starProj_le_iff]; exact sub_nonneg.mp P.2.one_sub.nonneg

/-- In a nontrivial Hilbert space, `(0 : StarProj H) ≠ 1`. -/
theorem zero_ne_one_starProj [Nontrivial H] : (0 : StarProj H) ≠ 1 :=
  fun h ↦ zero_ne_one (congrArg Subtype.val h)

/-- The orthocomplement `1 - P` of an orthogonal projection `P ∈ 𝒫(H)`. -/
@[expose] def projCompl (P : StarProj H) : StarProj H := ⟨1 - P.1, P.2.one_sub⟩

/-- Definitional unfolding of `projCompl`. -/
theorem projCompl_def (P : StarProj H) : projCompl P = ⟨1 - P.1, P.2.one_sub⟩ := rfl

@[simp, grind =] theorem val_projCompl (P : StarProj H) : (projCompl P).1 = 1 - P.1 := rfl

@[simp] theorem projCompl_projCompl (P : StarProj H) : projCompl (projCompl P) = P := by
  apply starProj_ext; simp

@[simp] theorem projCompl_zero : projCompl (0 : StarProj H) = 1 := by apply starProj_ext; simp

@[simp] theorem projCompl_one : projCompl (1 : StarProj H) = 0 := by apply starProj_ext; simp

/-- The orthogonal projection onto `ℂ ∙ v` packaged in `StarProj H`. -/
@[expose] noncomputable def rankOneStarProj (v : H) : StarProj H :=
  ⟨ContinuousLinearMap.spanSingletonProj v,
    ContinuousLinearMap.spanSingletonProj_isStarProjection v⟩

/-- Definitional unfolding of `rankOneStarProj`. -/
theorem rankOneStarProj_def (v : H) :
    rankOneStarProj v =
      ⟨ContinuousLinearMap.spanSingletonProj v,
        ContinuousLinearMap.spanSingletonProj_isStarProjection v⟩ :=
  rfl

@[simp, grind =] theorem val_rankOneStarProj (v : H) :
    (rankOneStarProj v).1 = ContinuousLinearMap.spanSingletonProj v := rfl

@[simp] theorem rankOneStarProj_zero : rankOneStarProj (0 : H) = 0 := by apply starProj_ext; simp

/-- Scaling `v` by a nonzero scalar leaves `rankOneStarProj v` unchanged. -/
theorem rankOneStarProj_smul {c : ℂ} (hc : c ≠ 0) (v : H) :
    rankOneStarProj (c • v) = rankOneStarProj v :=
  starProj_ext (ContinuousLinearMap.spanSingletonProj_smul hc v)

/-- For a nonzero vector `v`, `rankOneStarProj v` has rank `1`. -/
theorem projRank_rankOneStarProj {v : H} (hv : v ≠ 0) :
    (rankOneStarProj v).1.projRank = 1 :=
  ContinuousLinearMap.projRank_spanSingletonProj hv

/-- The rank-one orthogonal projection onto `ℂ ∙ v` (`v ≠ 0`) packaged in `GrassmannProj H 1`. -/
@[expose] noncomputable def rankOneGrassmannProj (v : H) (hv : v ≠ 0) : GrassmannProj H 1 :=
  ⟨rankOneStarProj v, projRank_rankOneStarProj hv⟩

/-- Definitional unfolding of `rankOneGrassmannProj`. -/
theorem rankOneGrassmannProj_def (v : H) (hv : v ≠ 0) :
    rankOneGrassmannProj v hv = ⟨rankOneStarProj v, projRank_rankOneStarProj hv⟩ := rfl

@[simp, grind =] theorem val_rankOneGrassmannProj (v : H) (hv : v ≠ 0) :
    (rankOneGrassmannProj v hv).1 = rankOneStarProj v := rfl

/-- Unitary conjugation `P ↦ U^* P U` on `StarProj H`. -/
@[expose] noncomputable def unitaryConjStarProj (U : H ≃ₗᵢ[ℂ] H) (P : StarProj H) : StarProj H :=
  ⟨ContinuousLinearMap.unitaryStarConj U P.1,
    ContinuousLinearMap.isStarProjection_unitaryStarConj U P.2⟩

/-- Definitional unfolding of `unitaryConjStarProj`. -/
theorem unitaryConjStarProj_def (U : H ≃ₗᵢ[ℂ] H) (P : StarProj H) :
    unitaryConjStarProj U P =
      ⟨ContinuousLinearMap.unitaryStarConj U P.1,
        ContinuousLinearMap.isStarProjection_unitaryStarConj U P.2⟩ := rfl

@[simp, grind =] theorem val_unitaryConjStarProj (U : H ≃ₗᵢ[ℂ] H) (P : StarProj H) :
    (unitaryConjStarProj U P).1 = ContinuousLinearMap.unitaryStarConj U P.1 := rfl

/-- Unitary conjugation `P ↦ U^* P U` on `GrassmannProj H r`. -/
@[expose] noncomputable def unitaryConjGrassmannProj (U : H ≃ₗᵢ[ℂ] H) {r : ℕ}
    (P : GrassmannProj H r) : GrassmannProj H r :=
  ⟨unitaryConjStarProj U P.1, (ContinuousLinearMap.projRank_unitaryStarConj U P.1.1).trans P.2⟩

/-- Definitional unfolding of `unitaryConjGrassmannProj`. -/
theorem unitaryConjGrassmannProj_def (U : H ≃ₗᵢ[ℂ] H) {r : ℕ} (P : GrassmannProj H r) :
    unitaryConjGrassmannProj U P =
      ⟨unitaryConjStarProj U P.1,
        (ContinuousLinearMap.projRank_unitaryStarConj U P.1.1).trans P.2⟩ := rfl

@[simp, grind =] theorem val_unitaryConjGrassmannProj (U : H ≃ₗᵢ[ℂ] H) {r : ℕ}
    (P : GrassmannProj H r) :
    (unitaryConjGrassmannProj U P).1 = unitaryConjStarProj U P.1 := rfl

/-- Antiunitary conjugation `P ↦ U^* P U` on `StarProj H`. -/
@[expose] noncomputable def antiunitaryConjStarProj (U : H ≃ₗᵢ⋆[ℂ] H) (P : StarProj H) :
    StarProj H :=
  ⟨ContinuousLinearMap.antiunitaryConj U P.1,
    ContinuousLinearMap.isStarProjection_antiunitaryConj U P.2⟩

/-- Definitional unfolding of `antiunitaryConjStarProj`. -/
theorem antiunitaryConjStarProj_def (U : H ≃ₗᵢ⋆[ℂ] H) (P : StarProj H) :
    antiunitaryConjStarProj U P =
      ⟨ContinuousLinearMap.antiunitaryConj U P.1,
        ContinuousLinearMap.isStarProjection_antiunitaryConj U P.2⟩ := rfl

@[simp, grind =] theorem val_antiunitaryConjStarProj (U : H ≃ₗᵢ⋆[ℂ] H) (P : StarProj H) :
    (antiunitaryConjStarProj U P).1 = ContinuousLinearMap.antiunitaryConj U P.1 := rfl

/-- Antiunitary conjugation `P ↦ U^* P U` on `GrassmannProj H r`. -/
@[expose] noncomputable def antiunitaryConjGrassmannProj (U : H ≃ₗᵢ⋆[ℂ] H) {r : ℕ}
    (P : GrassmannProj H r) : GrassmannProj H r :=
  ⟨antiunitaryConjStarProj U P.1,
    (ContinuousLinearMap.projRank_antiunitaryConj U P.1.1).trans P.2⟩

/-- Definitional unfolding of `antiunitaryConjGrassmannProj`. -/
theorem antiunitaryConjGrassmannProj_def (U : H ≃ₗᵢ⋆[ℂ] H) {r : ℕ} (P : GrassmannProj H r) :
    antiunitaryConjGrassmannProj U P =
      ⟨antiunitaryConjStarProj U P.1,
        (ContinuousLinearMap.projRank_antiunitaryConj U P.1.1).trans P.2⟩ := rfl

@[simp, grind =] theorem val_antiunitaryConjGrassmannProj (U : H ≃ₗᵢ⋆[ℂ] H) {r : ℕ}
    (P : GrassmannProj H r) :
    (antiunitaryConjGrassmannProj U P).1 = antiunitaryConjStarProj U P.1 := rfl

end StarProjBasic

/-! ### Part 2: Finite-dimensional lattice operations on `StarProj H` -/

section StarProjLattice

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

/-- The orthogonal projection onto a submodule `U : Submodule ℂ H` packaged in `StarProj H`. -/
@[expose] noncomputable def starProjOfSubmodule (U : Submodule ℂ H) : StarProj H :=
  ⟨U.starProjection, isStarProjection_starProjection⟩

/-- Definitional unfolding of `starProjOfSubmodule`. -/
theorem starProjOfSubmodule_def (U : Submodule ℂ H) :
    starProjOfSubmodule U = ⟨U.starProjection, isStarProjection_starProjection⟩ := rfl

@[simp, grind =] theorem val_starProjOfSubmodule (U : Submodule ℂ H) :
    (starProjOfSubmodule U).1 = U.starProjection := rfl

@[simp] theorem starProjOfSubmodule_bot : starProjOfSubmodule (⊥ : Submodule ℂ H) = 0 :=
  starProj_ext Submodule.starProjection_bot

@[simp] theorem starProjOfSubmodule_top : starProjOfSubmodule (⊤ : Submodule ℂ H) = 1 :=
  starProj_ext Submodule.starProjection_top'

@[simp] theorem starProjOfSubmodule_projRange (P : StarProj H) :
    starProjOfSubmodule P.1.projRange = P :=
  starProj_ext P.2.eq_starProjection_projRange.symm

/-- Order on `StarProj H` coincides with inclusion of range submodules. -/
theorem starProj_le_iff_projRange_le {P Q : StarProj H} :
    P ≤ Q ↔ P.1.projRange ≤ Q.1.projRange :=
  P.2.le_iff_projRange_le Q.2

/-- Two comparable orthogonal projections with equal rank are equal. -/
theorem eq_of_le_of_projRank_eq {P Q : StarProj H} (hle : P ≤ Q)
    (hrank : P.1.projRank = Q.1.projRank) : P = Q :=
  starProj_ext (P.2.eq_of_le_of_projRank_eq Q.2 hle hrank)

/-- An orthogonal projection in `StarProj H` has rank `0` iff it is `0`. -/
@[simp] theorem projRank_eq_zero_iff_starProj (P : StarProj H) :
    P.1.projRank = 0 ↔ P = 0 := by
  rw [ContinuousLinearMap.projRank_eq_zero_iff, starProj_ext_iff]
  rfl

/-- An orthogonal projection in `StarProj H` has full rank `finrank ℂ H` iff it is `1`. -/
@[simp] theorem projRank_eq_finrank_iff_starProj (P : StarProj H) :
    P.1.projRank = Module.finrank ℂ H ↔ P = 1 := by
  rw [P.2.projRank_eq_finrank_iff, starProj_ext_iff]
  rfl

/-- Binary lattice join `P ∨ Q` on `StarProj H`. -/
@[expose] noncomputable def projJoinS (P Q : StarProj H) : StarProj H :=
  ⟨ContinuousLinearMap.projJoin P.1 Q.1, ContinuousLinearMap.projJoin_isStarProjection P.1 Q.1⟩

/-- Definitional unfolding of `projJoinS`. -/
theorem projJoinS_def (P Q : StarProj H) :
    projJoinS P Q =
      ⟨ContinuousLinearMap.projJoin P.1 Q.1,
        ContinuousLinearMap.projJoin_isStarProjection P.1 Q.1⟩ := rfl

@[simp, grind =] theorem val_projJoinS (P Q : StarProj H) :
    (projJoinS P Q).1 = ContinuousLinearMap.projJoin P.1 Q.1 := rfl

/-- Binary lattice meet `P ∧ Q` on `StarProj H`. -/
@[expose] noncomputable def projMeetS (P Q : StarProj H) : StarProj H :=
  ⟨ContinuousLinearMap.projMeet P.1 Q.1, ContinuousLinearMap.projMeet_isStarProjection P.1 Q.1⟩

/-- Definitional unfolding of `projMeetS`. -/
theorem projMeetS_def (P Q : StarProj H) :
    projMeetS P Q =
      ⟨ContinuousLinearMap.projMeet P.1 Q.1,
        ContinuousLinearMap.projMeet_isStarProjection P.1 Q.1⟩ := rfl

@[simp, grind =] theorem val_projMeetS (P Q : StarProj H) :
    (projMeetS P Q).1 = ContinuousLinearMap.projMeet P.1 Q.1 := rfl

/-- Indexed lattice supremum `⨆ i, P i` on `StarProj H`. -/
@[expose] noncomputable def projISupS {ι : Type*} (P : ι → StarProj H) : StarProj H :=
  ⟨ContinuousLinearMap.projISup (fun i ↦ (P i).1),
    ContinuousLinearMap.projISup_isStarProjection _⟩

/-- Definitional unfolding of `projISupS`. -/
theorem projISupS_def {ι : Type*} (P : ι → StarProj H) :
    projISupS P =
      ⟨ContinuousLinearMap.projISup (fun i ↦ (P i).1),
        ContinuousLinearMap.projISup_isStarProjection _⟩ := rfl

@[simp, grind =] theorem val_projISupS {ι : Type*} (P : ι → StarProj H) :
    (projISupS P).1 = ContinuousLinearMap.projISup (fun i ↦ (P i).1) := rfl

/-- Indexed lattice infimum `⨅ i, P i` on `StarProj H`. -/
@[expose] noncomputable def projIInfS {ι : Type*} (P : ι → StarProj H) : StarProj H :=
  ⟨ContinuousLinearMap.projIInf (fun i ↦ (P i).1),
    ContinuousLinearMap.projIInf_isStarProjection _⟩

/-- Definitional unfolding of `projIInfS`. -/
theorem projIInfS_def {ι : Type*} (P : ι → StarProj H) :
    projIInfS P =
      ⟨ContinuousLinearMap.projIInf (fun i ↦ (P i).1),
        ContinuousLinearMap.projIInf_isStarProjection _⟩ := rfl

@[simp, grind =] theorem val_projIInfS {ι : Type*} (P : ι → StarProj H) :
    (projIInfS P).1 = ContinuousLinearMap.projIInf (fun i ↦ (P i).1) := rfl

/-- Commutativity of `projJoinS`. -/
theorem projJoinS_comm (P Q : StarProj H) : projJoinS P Q = projJoinS Q P :=
  starProj_ext (ContinuousLinearMap.projJoin_comm P.1 Q.1)

/-- Associativity of `projJoinS`. -/
theorem projJoinS_assoc (P Q R : StarProj H) :
    projJoinS (projJoinS P Q) R = projJoinS P (projJoinS Q R) :=
  starProj_ext (ContinuousLinearMap.projJoin_assoc P.1 Q.1 R.1)

@[simp] theorem projJoinS_idem (P : StarProj H) : projJoinS P P = P := by
  rw [starProj_ext_projRange]; simp

@[simp] theorem projJoinS_zero_left (P : StarProj H) : projJoinS 0 P = P := by
  rw [starProj_ext_projRange]; simp

@[simp] theorem projJoinS_zero_right (P : StarProj H) : projJoinS P 0 = P := by
  rw [starProj_ext_projRange]; simp

@[simp] theorem projJoinS_one_left (P : StarProj H) : projJoinS 1 P = 1 := by
  rw [starProj_ext_projRange]; simp

@[simp] theorem projJoinS_one_right (P : StarProj H) : projJoinS P 1 = 1 := by
  rw [starProj_ext_projRange]; simp

/-- Commutativity of `projMeetS`. -/
theorem projMeetS_comm (P Q : StarProj H) : projMeetS P Q = projMeetS Q P :=
  starProj_ext (ContinuousLinearMap.projMeet_comm P.1 Q.1)

/-- Associativity of `projMeetS`. -/
theorem projMeetS_assoc (P Q R : StarProj H) :
    projMeetS (projMeetS P Q) R = projMeetS P (projMeetS Q R) :=
  starProj_ext (ContinuousLinearMap.projMeet_assoc P.1 Q.1 R.1)

@[simp] theorem projMeetS_idem (P : StarProj H) : projMeetS P P = P := by
  rw [starProj_ext_projRange]; simp

@[simp] theorem projMeetS_zero_left (P : StarProj H) : projMeetS 0 P = 0 := by
  rw [starProj_ext_projRange]; simp

@[simp] theorem projMeetS_zero_right (P : StarProj H) : projMeetS P 0 = 0 := by
  rw [starProj_ext_projRange]; simp

@[simp] theorem projMeetS_one_left (P : StarProj H) : projMeetS 1 P = P := by
  rw [starProj_ext_projRange]; simp

@[simp] theorem projMeetS_one_right (P : StarProj H) : projMeetS P 1 = P := by
  rw [starProj_ext_projRange]; simp

/-- Universal property of `projJoinS`. -/
theorem projJoinS_le_iff {P Q R : StarProj H} :
    projJoinS P Q ≤ R ↔ P ≤ R ∧ Q ≤ R := P.2.projJoin_le_iff Q.2 R.2

/-- Left inclusion into `projJoinS`. -/
theorem le_projJoinS_left (P Q : StarProj H) : P ≤ projJoinS P Q := P.2.le_projJoin_left

/-- Right inclusion into `projJoinS`. -/
theorem le_projJoinS_right (P Q : StarProj H) : Q ≤ projJoinS P Q := Q.2.le_projJoin_right

/-- Universal property of `projMeetS`. -/
theorem le_projMeetS_iff {P Q R : StarProj H} :
    R ≤ projMeetS P Q ↔ R ≤ P ∧ R ≤ Q := P.2.le_projMeet_iff Q.2 R.2

/-- Left projection from `projMeetS`. -/
theorem projMeetS_le_left (P Q : StarProj H) : projMeetS P Q ≤ P := P.2.projMeet_le_left

/-- Right projection from `projMeetS`. -/
theorem projMeetS_le_right (P Q : StarProj H) : projMeetS P Q ≤ Q := Q.2.projMeet_le_right

/-- Universal property of `projISupS`. -/
theorem projISupS_le_iff {ι : Type*} {P : ι → StarProj H} {R : StarProj H} :
    projISupS P ≤ R ↔ ∀ i, P i ≤ R :=
  IsStarProjection.projISup_le_iff (fun i ↦ (P i).2) R.2

/-- Upper-bound property of `projISupS`. -/
theorem le_projISupS {ι : Type*} (P : ι → StarProj H) (i : ι) : P i ≤ projISupS P :=
  IsStarProjection.le_projISup (fun j ↦ (P j).2) i

/-- Universal property of `projIInfS`. -/
theorem le_projIInfS_iff {ι : Type*} {P : ι → StarProj H} {R : StarProj H} :
    R ≤ projIInfS P ↔ ∀ i, R ≤ P i :=
  IsStarProjection.le_projIInf_iff (fun i ↦ (P i).2) R.2

/-- Lower-bound property of `projIInfS`. -/
theorem projIInfS_le {ι : Type*} (P : ι → StarProj H) (i : ι) : projIInfS P ≤ P i :=
  IsStarProjection.projIInf_le (fun j ↦ (P j).2) i

/-- `P ≤ Q` iff `projJoinS P Q = Q`. -/
theorem le_iff_projJoinS_eq_right {P Q : StarProj H} :
    P ≤ Q ↔ projJoinS P Q = Q := by
  rw [starProj_le_iff_projRange_le, starProj_ext_projRange]; simp [sup_eq_right]

/-- `P ≤ Q` iff `projMeetS P Q = P`. -/
theorem le_iff_projMeetS_eq_left {P Q : StarProj H} :
    P ≤ Q ↔ projMeetS P Q = P := by
  rw [starProj_le_iff_projRange_le, starProj_ext_projRange]; simp [inf_eq_left]

/-- De Morgan duality `projCompl (projJoinS P Q) = projMeetS (projCompl P) (projCompl Q)`. -/
theorem projCompl_projJoinS (P Q : StarProj H) :
    projCompl (projJoinS P Q) = projMeetS (projCompl P) (projCompl Q) :=
  starProj_ext (P.2.one_sub_projJoin Q.2)

/-- De Morgan duality `projCompl (projMeetS P Q) = projJoinS (projCompl P) (projCompl Q)`. -/
theorem projCompl_projMeetS (P Q : StarProj H) :
    projCompl (projMeetS P Q) = projJoinS (projCompl P) (projCompl Q) :=
  starProj_ext (P.2.one_sub_projMeet Q.2)

/-- Modular rank identity `rank(P ∨ Q) + rank(P ∧ Q) = rank(P) + rank(Q)` on `StarProj H`. -/
theorem projRank_projJoinS_add_projRank_projMeetS (P Q : StarProj H) :
    (projJoinS P Q).1.projRank + (projMeetS P Q).1.projRank = P.1.projRank + Q.1.projRank :=
  ContinuousLinearMap.projRank_projJoin_add_projRank_projMeet P.1 Q.1

/-- An orthogonal projection `P` and its orthocomplement `projCompl P` satisfy
`projJoinS P (projCompl P) = 1` and `projMeetS P (projCompl P) = 0`. -/
theorem projJoinS_and_projMeetS_projCompl (P : StarProj H) :
    projJoinS P (projCompl P) = 1 ∧ projMeetS P (projCompl P) = 0 := by
  constructor
  · rw [starProj_ext_projRange]
    simp [P.2.one_sub_projRange, Submodule.sup_orthogonal_of_hasOrthogonalProjection]
  · rw [starProj_ext_projRange]
    simp [P.2.one_sub_projRange, Submodule.inf_orthogonal_eq_bot]

end StarProjLattice

/-! ### Part 3: Joint-spectrum shrinking and preserving predicates -/

private lemma padded_sum_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {k m : ℕ} (hkm : k ≤ m) (A : Fin m → H →L[ℂ] H) (c : Fin k → ℂ) :
    (∑ j : Fin m, (if h : j.1 < k then c ⟨j.1, h⟩ else 0) • A j) =
      ∑ i : Fin k, c i • A (Fin.castLE hkm i) := by
  classical
  have hsub : Finset.map (Fin.castLEEmb hkm) Finset.univ ⊆ (Finset.univ : Finset (Fin m)) :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Fin.castLEEmb]
  · intro j _ hj
    have hnot : ¬ j.1 < k := fun hlt ↦
      hj (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [hnot]

section JointSpectrumPredicates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A map `φ : StarProj H → StarProj H` shrinks the joint spectrum of any `k` orthogonal
projections if `σ(φ(P₁), …, φ(Pₖ)) ⊆ σ(P₁, …, Pₖ)` for every `k`-tuple `P`. -/
@[expose] def IsJointSpectrumShrinking (k : ℕ) (φ : StarProj H → StarProj H) : Prop :=
  ∀ P : Fin k → StarProj H,
    Algebra.jointSpectrum ℂ (fun i ↦ (φ (P i)).1) ⊆ Algebra.jointSpectrum ℂ (fun i ↦ (P i).1)

/-- Definitional unfolding of `IsJointSpectrumShrinking`. -/
theorem isJointSpectrumShrinking_def (k : ℕ) (φ : StarProj H → StarProj H) :
    IsJointSpectrumShrinking k φ =
      ∀ P : Fin k → StarProj H,
        Algebra.jointSpectrum ℂ (fun i ↦ (φ (P i)).1) ⊆
          Algebra.jointSpectrum ℂ (fun i ↦ (P i).1) := rfl

@[simp, grind =] theorem isJointSpectrumShrinking_iff (k : ℕ) (φ : StarProj H → StarProj H) :
    IsJointSpectrumShrinking k φ ↔
      ∀ P : Fin k → StarProj H,
        Algebra.jointSpectrum ℂ (fun i ↦ (φ (P i)).1) ⊆
          Algebra.jointSpectrum ℂ (fun i ↦ (P i).1) := Iff.rfl

/-- A map `φ : StarProj H → StarProj H` preserves the joint spectrum of any `k` orthogonal
projections if `σ(φ(P₁), …, φ(Pₖ)) = σ(P₁, …, Pₖ)` for every `k`-tuple `P`. -/
@[expose] def IsJointSpectrumPreserving (k : ℕ) (φ : StarProj H → StarProj H) : Prop :=
  ∀ P : Fin k → StarProj H,
    Algebra.jointSpectrum ℂ (fun i ↦ (φ (P i)).1) = Algebra.jointSpectrum ℂ (fun i ↦ (P i).1)

/-- Definitional unfolding of `IsJointSpectrumPreserving`. -/
theorem isJointSpectrumPreserving_def (k : ℕ) (φ : StarProj H → StarProj H) :
    IsJointSpectrumPreserving k φ =
      ∀ P : Fin k → StarProj H,
        Algebra.jointSpectrum ℂ (fun i ↦ (φ (P i)).1) =
          Algebra.jointSpectrum ℂ (fun i ↦ (P i).1) := rfl

@[simp, grind =] theorem isJointSpectrumPreserving_iff (k : ℕ) (φ : StarProj H → StarProj H) :
    IsJointSpectrumPreserving k φ ↔
      ∀ P : Fin k → StarProj H,
        Algebra.jointSpectrum ℂ (fun i ↦ (φ (P i)).1) =
          Algebra.jointSpectrum ℂ (fun i ↦ (P i).1) := Iff.rfl

/-- A map `ϕ : GrassmannProj H 1 → GrassmannProj H 1` shrinks the joint spectrum of any `k`
rank-one orthogonal projections. -/
@[expose] def IsJointSpectrumShrinkingRankOne (k : ℕ)
    (ϕ : GrassmannProj H 1 → GrassmannProj H 1) : Prop :=
  ∀ P : Fin k → GrassmannProj H 1,
    Algebra.jointSpectrum ℂ (fun i ↦ (ϕ (P i)).1.1) ⊆
      Algebra.jointSpectrum ℂ (fun i ↦ (P i).1.1)

/-- Definitional unfolding of `IsJointSpectrumShrinkingRankOne`. -/
theorem isJointSpectrumShrinkingRankOne_def (k : ℕ)
    (ϕ : GrassmannProj H 1 → GrassmannProj H 1) :
    IsJointSpectrumShrinkingRankOne k ϕ =
      ∀ P : Fin k → GrassmannProj H 1,
        Algebra.jointSpectrum ℂ (fun i ↦ (ϕ (P i)).1.1) ⊆
          Algebra.jointSpectrum ℂ (fun i ↦ (P i).1.1) := rfl

@[simp, grind =] theorem isJointSpectrumShrinkingRankOne_iff (k : ℕ)
    (ϕ : GrassmannProj H 1 → GrassmannProj H 1) :
    IsJointSpectrumShrinkingRankOne k ϕ ↔
      ∀ P : Fin k → GrassmannProj H 1,
        Algebra.jointSpectrum ℂ (fun i ↦ (ϕ (P i)).1.1) ⊆
          Algebra.jointSpectrum ℂ (fun i ↦ (P i).1.1) := Iff.rfl

/-- A map `ϕ : GrassmannProj H 1 → GrassmannProj H 1` preserves the joint spectrum of any `k`
rank-one orthogonal projections. -/
@[expose] def IsJointSpectrumPreservingRankOne (k : ℕ)
    (ϕ : GrassmannProj H 1 → GrassmannProj H 1) : Prop :=
  ∀ P : Fin k → GrassmannProj H 1,
    Algebra.jointSpectrum ℂ (fun i ↦ (ϕ (P i)).1.1) =
      Algebra.jointSpectrum ℂ (fun i ↦ (P i).1.1)

/-- Definitional unfolding of `IsJointSpectrumPreservingRankOne`. -/
theorem isJointSpectrumPreservingRankOne_def (k : ℕ)
    (ϕ : GrassmannProj H 1 → GrassmannProj H 1) :
    IsJointSpectrumPreservingRankOne k ϕ =
      ∀ P : Fin k → GrassmannProj H 1,
        Algebra.jointSpectrum ℂ (fun i ↦ (ϕ (P i)).1.1) =
          Algebra.jointSpectrum ℂ (fun i ↦ (P i).1.1) := rfl

@[simp, grind =] theorem isJointSpectrumPreservingRankOne_iff (k : ℕ)
    (ϕ : GrassmannProj H 1 → GrassmannProj H 1) :
    IsJointSpectrumPreservingRankOne k ϕ ↔
      ∀ P : Fin k → GrassmannProj H 1,
        Algebra.jointSpectrum ℂ (fun i ↦ (ϕ (P i)).1.1) =
          Algebra.jointSpectrum ℂ (fun i ↦ (P i).1.1) := Iff.rfl

/-- Pairwise characterization of `IsJointSpectrumShrinking 2 φ` via `![P, Q]` tuples. -/
theorem isJointSpectrumShrinking_two_iff (φ : StarProj H → StarProj H) :
    IsJointSpectrumShrinking 2 φ ↔
      ∀ P Q : StarProj H,
        Algebra.jointSpectrum ℂ ![(φ P).1, (φ Q).1] ⊆ Algebra.jointSpectrum ℂ ![P.1, Q.1] := by
  constructor
  · intro h P Q
    have h1 : (fun i : Fin 2 ↦ (φ (![P, Q] i)).1) = ![(φ P).1, (φ Q).1] := by
      ext i; fin_cases i <;> rfl
    have h2 : (fun i : Fin 2 ↦ (![P, Q] i).1) = ![P.1, Q.1] := by ext i; fin_cases i <;> rfl
    simpa only [h1, h2] using h ![P, Q]
  · intro h P
    have h1 : (fun i : Fin 2 ↦ (φ (P i)).1) = ![(φ (P 0)).1, (φ (P 1)).1] := by
      ext i; fin_cases i <;> rfl
    have h2 : (fun i : Fin 2 ↦ (P i).1) = ![(P 0).1, (P 1).1] := by ext i; fin_cases i <;> rfl
    simpa only [h1, h2] using h (P 0) (P 1)

/-- Pairwise characterization of `IsJointSpectrumPreserving 2 φ` via `![P, Q]` tuples. -/
theorem isJointSpectrumPreserving_two_iff (φ : StarProj H → StarProj H) :
    IsJointSpectrumPreserving 2 φ ↔
      ∀ P Q : StarProj H,
        Algebra.jointSpectrum ℂ ![(φ P).1, (φ Q).1] = Algebra.jointSpectrum ℂ ![P.1, Q.1] := by
  constructor
  · intro h P Q
    have h1 : (fun i : Fin 2 ↦ (φ (![P, Q] i)).1) = ![(φ P).1, (φ Q).1] := by
      ext i; fin_cases i <;> rfl
    have h2 : (fun i : Fin 2 ↦ (![P, Q] i).1) = ![P.1, Q.1] := by ext i; fin_cases i <;> rfl
    simpa only [h1, h2] using h ![P, Q]
  · intro h P
    have h1 : (fun i : Fin 2 ↦ (φ (P i)).1) = ![(φ (P 0)).1, (φ (P 1)).1] := by
      ext i; fin_cases i <;> rfl
    have h2 : (fun i : Fin 2 ↦ (P i).1) = ![(P 0).1, (P 1).1] := by ext i; fin_cases i <;> rfl
    simpa only [h1, h2] using h (P 0) (P 1)

/-- Joint-spectrum preservation implies joint-spectrum shrinking. -/
theorem IsJointSpectrumPreserving.isJointSpectrumShrinking {k : ℕ} {φ : StarProj H → StarProj H}
    (h : IsJointSpectrumPreserving k φ) : IsJointSpectrumShrinking k φ := fun P ↦ (h P).subset

/-- Joint-spectrum preservation on rank-one projections implies joint-spectrum shrinking. -/
theorem IsJointSpectrumPreservingRankOne.isJointSpectrumShrinkingRankOne {k : ℕ}
    {ϕ : GrassmannProj H 1 → GrassmannProj H 1} (h : IsJointSpectrumPreservingRankOne k ϕ) :
    IsJointSpectrumShrinkingRankOne k ϕ := fun P ↦ (h P).subset

/-- The inverse of a joint-spectrum-preserving equivalence on `StarProj H` also preserves joint
spectra. -/
theorem IsJointSpectrumPreserving.symm_of_equiv {k : ℕ} (e : StarProj H ≃ StarProj H)
    (h : IsJointSpectrumPreserving k e) : IsJointSpectrumPreserving k e.symm := by
  intro P; simpa only [Equiv.apply_symm_apply] using (h (fun i ↦ e.symm (P i))).symm

/-- The inverse of a joint-spectrum-preserving equivalence on `GrassmannProj H 1` also preserves
joint spectra. -/
theorem IsJointSpectrumPreservingRankOne.symm_of_equiv {k : ℕ}
    (e : GrassmannProj H 1 ≃ GrassmannProj H 1) (h : IsJointSpectrumPreservingRankOne k e) :
    IsJointSpectrumPreservingRankOne k e.symm := by
  intro P; simpa only [Equiv.apply_symm_apply] using (h (fun i ↦ e.symm (P i))).symm

/-- Monotonicity of `IsJointSpectrumShrinking` in the tuple length: shrinking on `m`-tuples
implies shrinking on `k`-tuples for all `k ≤ m`. -/
theorem IsJointSpectrumShrinking.mono {k m : ℕ} (hkm : k ≤ m) {φ : StarProj H → StarProj H}
    (h : IsJointSpectrumShrinking m φ) : IsJointSpectrumShrinking k φ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro P c hc; simpa using hc
  · intro P c hc
    let Q : Fin m → StarProj H := fun j ↦ if hj : j.1 < k then P ⟨j.1, hj⟩ else P ⟨0, hk⟩
    let d : Fin m → ℂ := fun j ↦ if hj : j.1 < k then c ⟨j.1, hj⟩ else 0
    have hQcast : ∀ i : Fin k, Q (Fin.castLE hkm i) = P i := fun i ↦ by simp [Q, i.2]
    have hd_mem : d ∈ Algebra.jointSpectrum ℂ (fun j ↦ (φ (Q j)).1) := by
      rw [Algebra.mem_jointSpectrum_iff, padded_sum_eq hkm (fun j ↦ (φ (Q j)).1) c]
      simpa [hQcast] using hc
    have hd_mem' := h Q hd_mem
    rw [Algebra.mem_jointSpectrum_iff, padded_sum_eq hkm (fun j ↦ (Q j).1) c] at hd_mem'
    simpa [hQcast] using hd_mem'

/-- Monotonicity of `IsJointSpectrumPreserving` in the tuple length: preserving on `m`-tuples
implies preserving on `k`-tuples for all `k ≤ m`. -/
theorem IsJointSpectrumPreserving.mono {k m : ℕ} (hkm : k ≤ m) {φ : StarProj H → StarProj H}
    (h : IsJointSpectrumPreserving m φ) : IsJointSpectrumPreserving k φ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro P; ext c; simp
  · intro P
    let Q : Fin m → StarProj H := fun j ↦ if hj : j.1 < k then P ⟨j.1, hj⟩ else P ⟨0, hk⟩
    have hQcast : ∀ i : Fin k, Q (Fin.castLE hkm i) = P i := fun i ↦ by simp [Q, i.2]
    ext c
    let d : Fin m → ℂ := fun j ↦ if hj : j.1 < k then c ⟨j.1, hj⟩ else 0
    have hd := Set.ext_iff.mp (h Q) d
    simp only [Algebra.mem_jointSpectrum_iff, d, padded_sum_eq hkm _ c, hQcast] at hd
    exact hd

/-- Monotonicity of `IsJointSpectrumShrinkingRankOne` in the tuple length: shrinking on `m`-tuples
of rank-one projections implies shrinking on `k`-tuples for all `k ≤ m`. -/
theorem IsJointSpectrumShrinkingRankOne.mono {k m : ℕ} (hkm : k ≤ m)
    {ϕ : GrassmannProj H 1 → GrassmannProj H 1} (h : IsJointSpectrumShrinkingRankOne m ϕ) :
    IsJointSpectrumShrinkingRankOne k ϕ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro P c hc; simpa using hc
  · intro P c hc
    let Q : Fin m → GrassmannProj H 1 := fun j ↦ if hj : j.1 < k then P ⟨j.1, hj⟩ else P ⟨0, hk⟩
    let d : Fin m → ℂ := fun j ↦ if hj : j.1 < k then c ⟨j.1, hj⟩ else 0
    have hQcast : ∀ i : Fin k, Q (Fin.castLE hkm i) = P i := fun i ↦ by simp [Q, i.2]
    have hd_mem : d ∈ Algebra.jointSpectrum ℂ (fun j ↦ (ϕ (Q j)).1.1) := by
      rw [Algebra.mem_jointSpectrum_iff, padded_sum_eq hkm (fun j ↦ (ϕ (Q j)).1.1) c]
      simpa [hQcast] using hc
    have hd_mem' := h Q hd_mem
    rw [Algebra.mem_jointSpectrum_iff, padded_sum_eq hkm (fun j ↦ (Q j).1.1) c] at hd_mem'
    simpa [hQcast] using hd_mem'

/-- Monotonicity of `IsJointSpectrumPreservingRankOne` in the tuple length: preserving on
`m`-tuples of rank-one projections implies preserving on `k`-tuples for all `k ≤ m`. -/
theorem IsJointSpectrumPreservingRankOne.mono {k m : ℕ} (hkm : k ≤ m)
    {ϕ : GrassmannProj H 1 → GrassmannProj H 1} (h : IsJointSpectrumPreservingRankOne m ϕ) :
    IsJointSpectrumPreservingRankOne k ϕ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro P; ext c; simp
  · intro P
    let Q : Fin m → GrassmannProj H 1 := fun j ↦ if hj : j.1 < k then P ⟨j.1, hj⟩ else P ⟨0, hk⟩
    have hQcast : ∀ i : Fin k, Q (Fin.castLE hkm i) = P i := fun i ↦ by simp [Q, i.2]
    ext c
    let d : Fin m → ℂ := fun j ↦ if hj : j.1 < k then c ⟨j.1, hj⟩ else 0
    have hd := Set.ext_iff.mp (h Q) d
    simp only [Algebra.mem_jointSpectrum_iff, d, padded_sum_eq hkm _ c, hQcast] at hd
    exact hd

/-- Unitary conjugation preserves the joint spectrum of any `k`-tuple of orthogonal projections. -/
theorem isJointSpectrumPreserving_unitaryConjStarProj (k : ℕ) (U : H ≃ₗᵢ[ℂ] H) :
    IsJointSpectrumPreserving k (unitaryConjStarProj U) :=
  fun P ↦ ContinuousLinearMap.jointSpectrum_unitaryStarConj U (fun i ↦ (P i).1)

/-- Antiunitary conjugation preserves the joint spectrum of any `k`-tuple of orthogonal
projections. -/
theorem isJointSpectrumPreserving_antiunitaryConjStarProj (k : ℕ) (U : H ≃ₗᵢ⋆[ℂ] H) :
    IsJointSpectrumPreserving k (antiunitaryConjStarProj U) := fun P ↦
  ContinuousLinearMap.jointSpectrum_antiunitaryConj_of_isSelfAdjoint U
    (fun i ↦ (P i).2.isSelfAdjoint)

/-- Unitary conjugation preserves the joint spectrum of any `k`-tuple of rank-one orthogonal
projections. -/
theorem isJointSpectrumPreservingRankOne_unitaryConjGrassmannProj (k : ℕ) (U : H ≃ₗᵢ[ℂ] H) :
    IsJointSpectrumPreservingRankOne k (unitaryConjGrassmannProj U) :=
  fun P ↦ ContinuousLinearMap.jointSpectrum_unitaryStarConj U (fun i ↦ (P i).1.1)

/-- Antiunitary conjugation preserves the joint spectrum of any `k`-tuple of rank-one orthogonal
projections. -/
theorem isJointSpectrumPreservingRankOne_antiunitaryConjGrassmannProj (k : ℕ) (U : H ≃ₗᵢ⋆[ℂ] H) :
    IsJointSpectrumPreservingRankOne k (antiunitaryConjGrassmannProj U) := fun P ↦
  ContinuousLinearMap.jointSpectrum_antiunitaryConj_of_isSelfAdjoint U
    (fun i ↦ (P i).1.2.isSelfAdjoint)

end JointSpectrumPredicates

/-! ### Part 4: Ring-automorphism-induced semilinear equivalences and projection maps -/

/-- Scoped low-priority `RingHomInvPair` instance for `f : ℂ ≃+* ℂ` and `f.symm`. -/
scoped instance (priority := 50) instRingHomInvPairComplexRingEquiv (f : ℂ ≃+* ℂ) :
    RingHomInvPair (f : ℂ →+* ℂ) (f.symm : ℂ →+* ℂ) :=
  RingHomInvPair.of_ringEquiv f

/-- Scoped low-priority symmetric `RingHomInvPair` instance for `f.symm` and `f : ℂ ≃+* ℂ`. -/
scoped instance (priority := 50) instRingHomInvPairComplexRingEquivSymm (f : ℂ ≃+* ℂ) :
    RingHomInvPair (f.symm : ℂ →+* ℂ) (f : ℂ →+* ℂ) :=
  RingHomInvPair.of_ringEquiv_symm f

section SemilinearInducedMap

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

/-- Given an orthonormal basis `α`, a basis `β` indexed by `ι`, and a ring automorphism
`f : ℂ ≃+* ℂ`, `semilinearBasisEquiv α β f` is the `f`-semilinear equivalence `H ≃ₛₗ[f] H`
mapping `∑ i, z i • α i` to `∑ i, f (z i) • β i`. -/
@[expose] noncomputable def semilinearBasisEquiv (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) : H ≃ₛₗ[(f : ℂ →+* ℂ)] H :=
  { α.toBasis.semilinearMap (f : ℂ →+* ℂ) β with
    invFun := β.semilinearMap (f.symm : ℂ →+* ℂ) α.toBasis
    left_inv := fun x ↦ α.toBasis.repr.injective <| Finsupp.ext fun i ↦ by simp
    right_inv := fun y ↦ β.repr.injective <| Finsupp.ext fun i ↦ by simp }

/-- Definitional unfolding of `semilinearBasisEquiv` on vectors via `Module.Basis.semilinearMap`. -/
theorem semilinearBasisEquiv_apply_eq (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) (x : H) :
    semilinearBasisEquiv α β f x = α.toBasis.semilinearMap (f : ℂ →+* ℂ) β x := rfl

@[simp, grind =] theorem semilinearBasisEquiv_apply_basis (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) (i : ι) :
    semilinearBasisEquiv α β f (α i) = β i := by
  change α.toBasis.semilinearMap (f : ℂ →+* ℂ) β (α.toBasis i) = β i
  exact Module.Basis.semilinearMap_apply_self (f : ℂ →+* ℂ) α.toBasis β i

@[simp] theorem semilinearBasisEquiv_symm_apply_basis (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) (i : ι) :
    (semilinearBasisEquiv α β f).symm (β i) = α i := by
  change β.semilinearMap (f.symm : ℂ →+* ℂ) α.toBasis (β i) = α.toBasis i
  exact Module.Basis.semilinearMap_apply_self (f.symm : ℂ →+* ℂ) β α.toBasis i

@[simp] theorem repr_semilinearBasisEquiv (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) (x : H) (i : ι) :
    β.repr (semilinearBasisEquiv α β f x) i = f (α.toBasis.repr x i) :=
  Module.Basis.repr_semilinearMap_apply (f : ℂ →+* ℂ) α.toBasis β x i

/-- Explicit coordinate-expansion formula
`semilinearBasisEquiv α β f (∑ i, z i • α i) = ∑ i, f (z i) • β i`. -/
theorem semilinearBasisEquiv_sum (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) (z : ι → ℂ) :
    semilinearBasisEquiv α β f (∑ i, z i • α i) = ∑ i, f (z i) • β i := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearEquiv.map_smulₛₗ, RingEquiv.coe_toRingHom, semilinearBasisEquiv_apply_basis]

end SemilinearInducedMap

section InducedProjMap

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] [Fintype ι]

/-- The orthogonal projection map `ψ : StarProj H → StarProj H` induced by an orthonormal basis
`α`, a basis `β`, and a ring automorphism `f : ℂ ≃+* ℂ`, characterized by
`ψ(P)(H) = {semilinearBasisEquiv α β f (P ξ) | ξ ∈ H}`. -/
@[expose] noncomputable def inducedProjMap (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) (P : StarProj H) : StarProj H :=
  starProjOfSubmodule
    (P.1.projRange.map (semilinearBasisEquiv α β f : H →ₛₗ[(f : ℂ →+* ℂ)] H))

/-- Definitional unfolding of `inducedProjMap`. -/
theorem inducedProjMap_def (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) (P : StarProj H) :
    inducedProjMap α β f P =
      starProjOfSubmodule
        (P.1.projRange.map (semilinearBasisEquiv α β f : H →ₛₗ[(f : ℂ →+* ℂ)] H)) := rfl

@[simp, grind =] theorem projRange_inducedProjMap (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) (P : StarProj H) :
    (inducedProjMap α β f P).1.projRange =
      P.1.projRange.map (semilinearBasisEquiv α β f : H →ₛₗ[(f : ℂ →+* ℂ)] H) := by
  rw [inducedProjMap_def, val_starProjOfSubmodule, ContinuousLinearMap.projRange_starProjection]

/-- Pointwise range characterization: `y` lies in the range of `inducedProjMap α β f P` iff
`y = semilinearBasisEquiv α β f (P.1 ξ)` for some `ξ : H`. -/
@[grind =] theorem mem_projRange_inducedProjMap_iff (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) (P : StarProj H) (y : H) :
    y ∈ (inducedProjMap α β f P).1.projRange ↔
      ∃ ξ : H, semilinearBasisEquiv α β f (P.1 ξ) = y := by
  rw [projRange_inducedProjMap, Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨ξ, rfl⟩, rfl⟩; exact ⟨ξ, rfl⟩
  · rintro ⟨ξ, rfl⟩; exact ⟨P.1 ξ, ⟨ξ, rfl⟩, rfl⟩

/-- Set-level range identity `(inducedProjMap α β f P)(H) = {f̂(P ξ) | ξ ∈ H}`. -/
theorem coe_projRange_inducedProjMap (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) (P : StarProj H) :
    ((inducedProjMap α β f P).1.projRange : Set H) =
      {y : H | ∃ ξ : H, semilinearBasisEquiv α β f (P.1 ξ) = y} := by
  ext y; exact mem_projRange_inducedProjMap_iff α β f P y

/-- An orthogonal projection `Q` equals `inducedProjMap α β f P` iff its range is
`{semilinearBasisEquiv α β f (P.1 ξ) | ξ ∈ H}`. -/
theorem eq_inducedProjMap_iff (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) (P Q : StarProj H) :
    Q = inducedProjMap α β f P ↔
      ((Q.1.projRange : Set H) = {y : H | ∃ ξ : H, semilinearBasisEquiv α β f (P.1 ξ) = y}) := by
  rw [starProj_ext_projRange, ← SetLike.coe_set_eq, coe_projRange_inducedProjMap]

@[simp] theorem inducedProjMap_zero (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) :
    inducedProjMap α β f 0 = 0 := by
  rw [starProj_ext_projRange]; simp

@[simp] theorem inducedProjMap_one (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) :
    inducedProjMap α β f 1 = 1 := by
  rw [starProj_ext_projRange, projRange_inducedProjMap, val_one_starProj,
    ContinuousLinearMap.projRange_one, Submodule.map_top, LinearEquiv.range]

/-- `inducedProjMap α β f` maps `rankOneStarProj v` to
`rankOneStarProj (semilinearBasisEquiv α β f v)`. -/
@[simp] theorem inducedProjMap_rankOneStarProj (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) (v : H) :
    inducedProjMap α β f (rankOneStarProj v) =
      rankOneStarProj (semilinearBasisEquiv α β f v) := by
  rw [starProj_ext_projRange, projRange_inducedProjMap, val_rankOneStarProj, val_rankOneStarProj,
    ContinuousLinearMap.projRange_spanSingletonProj,
    ContinuousLinearMap.projRange_spanSingletonProj]
  ext y
  rw [Submodule.mem_map, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨f c, by simp⟩
  · rintro ⟨c, rfl⟩
    exact ⟨f.symm c • v, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v), by simp⟩

/-- `inducedProjMap α β f` preserves binary joins `P ∨ Q`. -/
theorem inducedProjMap_projJoinS (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) (P Q : StarProj H) :
    inducedProjMap α β f (projJoinS P Q) =
      projJoinS (inducedProjMap α β f P) (inducedProjMap α β f Q) := by
  rw [starProj_ext_projRange]; simp [Submodule.map_sup]

/-- `inducedProjMap α β f` preserves indexed suprema `⨆ i, P i`. -/
theorem inducedProjMap_projISupS {κ : Type*} (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) (P : κ → StarProj H) :
    inducedProjMap α β f (projISupS P) = projISupS (fun i ↦ inducedProjMap α β f (P i)) := by
  rw [starProj_ext_projRange]; simp [Submodule.map_iSup]

/-- `inducedProjMap α β f` preserves binary meets `P ∧ Q`. -/
theorem inducedProjMap_projMeetS (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) (P Q : StarProj H) :
    inducedProjMap α β f (projMeetS P Q) =
      projMeetS (inducedProjMap α β f P) (inducedProjMap α β f Q) := by
  rw [starProj_ext_projRange]; simp [Submodule.map_inf _ (semilinearBasisEquiv α β f).injective]

/-- `inducedProjMap α β f` preserves projection rank `r(ψ(P)) = r(P)`. -/
@[simp] theorem projRank_inducedProjMap (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) (P : StarProj H) :
    (inducedProjMap α β f P).1.projRank = P.1.projRank := by
  rw [ContinuousLinearMap.projRank_def, ContinuousLinearMap.projRank_def,
    projRange_inducedProjMap]
  exact ((semilinearBasisEquiv α β f).submoduleMap P.1.projRange).finrank_eqₛₗ.symm

/-- `inducedProjMap α β f` upgraded to a bijection `StarProj H ≃ StarProj H`, with inverse
determined by `(semilinearBasisEquiv α β f).symm`. -/
@[expose] noncomputable def inducedProjEquiv (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) : StarProj H ≃ StarProj H where
  toFun := inducedProjMap α β f
  invFun P :=
    starProjOfSubmodule
      (P.1.projRange.map ((semilinearBasisEquiv α β f).symm : H →ₛₗ[(f.symm : ℂ →+* ℂ)] H))
  left_inv P := by
    rw [starProj_ext_projRange]
    simp only [val_starProjOfSubmodule, ContinuousLinearMap.projRange_starProjection,
      projRange_inducedProjMap]
    ext x; simp only [Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
    · intro hx; exact ⟨semilinearBasisEquiv α β f x, ⟨x, hx, rfl⟩, by simp⟩
  right_inv P := by
    rw [starProj_ext_projRange]
    simp only [projRange_inducedProjMap, val_starProjOfSubmodule,
      ContinuousLinearMap.projRange_starProjection]
    ext y; simp only [Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
    · intro hy; exact ⟨(semilinearBasisEquiv α β f).symm y, ⟨y, hy, rfl⟩, by simp⟩

@[simp] theorem inducedProjEquiv_apply (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) (P : StarProj H) :
    inducedProjEquiv α β f P = inducedProjMap α β f P := rfl

/-- `inducedProjMap α β f` is bijective on `StarProj H`. -/
theorem inducedProjMap_bijective (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) :
    Function.Bijective (inducedProjMap α β f) :=
  (inducedProjEquiv α β f).bijective

/-- Restriction of `inducedProjMap α β f` to rank-one projections `GrassmannProj H 1`. -/
@[expose] noncomputable def inducedRankOneProjMap (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) (P : GrassmannProj H 1) : GrassmannProj H 1 :=
  ⟨inducedProjMap α β f P.1, (projRank_inducedProjMap α β f P.1).trans P.2⟩

/-- Definitional unfolding of `inducedRankOneProjMap`. -/
theorem inducedRankOneProjMap_def (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) (P : GrassmannProj H 1) :
    inducedRankOneProjMap α β f P =
      ⟨inducedProjMap α β f P.1, (projRank_inducedProjMap α β f P.1).trans P.2⟩ := rfl

@[simp, grind =] theorem val_inducedRankOneProjMap (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) (P : GrassmannProj H 1) :
    (inducedRankOneProjMap α β f P).1 = inducedProjMap α β f P.1 := rfl

/-- Restriction of `inducedProjEquiv α β f` to a bijection on `GrassmannProj H 1`. -/
@[expose] noncomputable def inducedRankOneProjEquiv (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) : GrassmannProj H 1 ≃ GrassmannProj H 1 where
  toFun := inducedRankOneProjMap α β f
  invFun P :=
    ⟨(inducedProjEquiv α β f).symm P.1, by
      have h := projRank_inducedProjMap α β f ((inducedProjEquiv α β f).symm P.1)
      rw [← inducedProjEquiv_apply, Equiv.apply_symm_apply] at h
      exact h.symm.trans P.2⟩
  left_inv P := grassmannProj_ext (congrArg Subtype.val ((inducedProjEquiv α β f).left_inv P.1))
  right_inv P := grassmannProj_ext (congrArg Subtype.val ((inducedProjEquiv α β f).right_inv P.1))

@[simp] theorem inducedRankOneProjEquiv_apply (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) (P : GrassmannProj H 1) :
    inducedRankOneProjEquiv α β f P = inducedRankOneProjMap α β f P := rfl

/-- `inducedRankOneProjMap α β f` is bijective on `GrassmannProj H 1`. -/
theorem inducedRankOneProjMap_bijective (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) :
    Function.Bijective (inducedRankOneProjMap α β f) :=
  (inducedRankOneProjEquiv α β f).bijective

/-- Every map `inducedProjMap α β f` preserves the joint spectrum of any pair of orthogonal
projections on `H`. -/
theorem isJointSpectrumPreserving_two_inducedProjMap (α : OrthonormalBasis ι ℂ H)
    (β : Module.Basis ι ℂ H) (f : ℂ ≃+* ℂ) :
    IsJointSpectrumPreserving 2 (inducedProjMap α β f) := by
  rw [isJointSpectrumPreserving_two_iff]
  intro P Q
  by_cases hnt : Nontrivial H
  · let e := inducedProjEquiv α β f
    have he1 : ∀ R : StarProj H, (e R).1 = 1 ↔ R.1 = 1 := by
      intro R
      rw [← val_one_starProj, ← starProj_ext_iff, ← starProj_ext_iff]
      exact ⟨fun h ↦ e.injective (h.trans (inducedProjMap_one α β f).symm),
        fun h ↦ by rw [h]; exact inducedProjMap_one α β f⟩
    have he0 : ∀ R : StarProj H, (e R).1 = 0 ↔ R.1 = 0 := by
      intro R
      rw [← val_zero_starProj, ← starProj_ext_iff, ← starProj_ext_iff]
      exact ⟨fun h ↦ e.injective (h.trans (inducedProjMap_zero α β f).symm),
        fun h ↦ by rw [h]; exact inducedProjMap_zero α β f⟩
    exact (e P).2.jointSpectrum_pair_eq_of_iff (e Q).2 P.2 Q.2 (he1 P) (he1 Q)
      (by
        change (projJoinS (inducedProjMap α β f P) (inducedProjMap α β f Q)).1 = 1 ↔
          (projJoinS P Q).1 = 1
        rw [← inducedProjMap_projJoinS]
        exact he1 (projJoinS P Q))
      (fun _ ↦ by
        change (projMeetS (inducedProjMap α β f P) (inducedProjMap α β f Q)).1 = 0 ↔
          (projMeetS P Q).1 = 0
        rw [← inducedProjMap_projMeetS]
        exact he0 (projMeetS P Q))
  · have hsub : Subsingleton H := not_nontrivial_iff_subsingleton.mp hnt
    have hu : ∀ T : H →L[ℂ] H, IsUnit T :=
      fun T ↦ ⟨⟨T, T, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩
    ext c; simp only [Algebra.mem_jointSpectrum_iff]; exact not_congr ⟨fun _ ↦ hu _, fun _ ↦ hu _⟩

end InducedProjMap

end Papers.arxiv_2212_12895
