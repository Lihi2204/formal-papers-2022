module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wenhua Qian, Dandan Xiao, Tanghong Tao, Wenming Wu, and Xin Yi, "Joint spectrum shrinking maps
on projections", arXiv:2212.12895 (arXiv:2212.12895v1), https://arxiv.org/abs/2212.12895.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2212_12895.LatticeIso
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Semilinear Characterization of Pairwise Joint-Spectrum Shrinking Maps

Complete characterization of surjective maps `φ : StarProj H → StarProj H` on orthogonal projections
of a finite-dimensional complex Hilbert space `H` shrinking or preserving pairwise joint spectra:

* For `Module.finrank ℂ H = 2`, any bijection fixing `0` and `1` preserves pairwise joint spectra.
* For `3 ≤ Module.finrank ℂ H`, a surjective map `φ : StarProj H → StarProj H` shrinks pairwise
  joint spectra iff it preserves pairwise joint spectra, iff `φ = inducedProjMap α β f` (i.e.
  `((φ P).1.projRange : Set H) = {y : H | ∃ ξ : H, semilinearBasisEquiv α β f (P.1 ξ) = y}` for
  all `P : StarProj H`) for an orthonormal basis `α`, a basis `β`, and `f : ℂ ≃+* ℂ`.

## Main declarations

* `Papers.arxiv_2212_12895.isJointSpectrumPreserving_two_of_finrank_eq_two`,
  `Papers.arxiv_2212_12895.isJointSpectrumPreserving_two_iff_of_finrank_eq_two`
* `Papers.arxiv_2212_12895.vBasisRaw`, `Papers.arxiv_2212_12895.vBasisRaw_linearIndependent`,
  `Papers.arxiv_2212_12895.rawBasis`, `Papers.arxiv_2212_12895.rescalingScalar`,
  `Papers.arxiv_2212_12895.map_rankOneStarProj_add_eq_rescaled`,
  `Papers.arxiv_2212_12895.rescaledBasis`
* `Papers.arxiv_2212_12895.inducedScalarMap`, `Papers.arxiv_2212_12895.inducedScalarMap_add`,
  `Papers.arxiv_2212_12895.inducedScalarMap_mul`, `Papers.arxiv_2212_12895.inducedRingAut`
* `Papers.arxiv_2212_12895.map_rankOneStarProj_zero_add_smul`,
  `Papers.arxiv_2212_12895.map_rankOneStarProj_add_smul`,
  `Papers.arxiv_2212_12895.map_rankOneStarProj_perm_add_sum`,
  `Papers.arxiv_2212_12895.map_rankOneStarProj_sum`,
  `Papers.arxiv_2212_12895.eq_inducedProjMap_rescaledBasis`
* `Papers.arxiv_2212_12895.exists_semilinear_basis_data_of_isJointSpectrumShrinking`,
  `Papers.arxiv_2212_12895.exists_semilinear_basis_data_of_isJointSpectrumPreserving_two`,
  `Papers.arxiv_2212_12895.tfae_of_surjective_finrank_ge_three`,
  `Papers.arxiv_2212_12895.tfae_inducedProjMap_of_surjective_finrank_ge_three`

## Source correspondence

* `isJointSpectrumPreserving_two_of_finrank_eq_two`,
  `isJointSpectrumPreserving_two_iff_of_finrank_eq_two`, `vBasisRaw`, `vBasisRaw_linearIndependent`,
  `rawBasis`, `rescalingScalar`, `map_rankOneStarProj_zero_add_eq_rescalingScalar`: Section 1 and
  `\label{rem 2.10}` of `main.tex` (`arXiv:2212.12895v1`).
* `map_rankOneStarProj_add_eq_rescaled`, `rescaledBasis`: `\label{lem 2.11}`.
* `inducedScalarMap`, `inducedScalarMap_zero`, `inducedScalarMap_one`, `inducedScalarMap_bijective`:
  `\label{rem def f}`.
* `map_rankOneStarProj_zero_add_smul`: `\label{lem 2.13}`.
* `inducedScalarMap_add`, `inducedScalarMap_mul`, `inducedRingAut`: `\label{lem 2.16}`.
* `map_rankOneStarProj_add_smul`: `\label{cor 2.14}`.
* `map_rankOneStarProj_perm_add_sum`: `\label{lem 2.15}`.
* `map_rankOneStarProj_sum`: `\label{cor 2.17}`.
* `tfae_of_surjective_finrank_ge_three`, `tfae_inducedProjMap_of_surjective_finrank_ge_three`,
  `exists_semilinear_basis_data_of_isJointSpectrumShrinking`,
  `exists_semilinear_basis_data_of_isJointSpectrumPreserving_two`: `\label{main thm 1}`.
-/

public section

open scoped InnerProductSpace ComplexOrder

namespace Papers.arxiv_2212_12895

/-! ### Part 1: Two-dimensional edge case -/

section DimTwo

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

omit [FiniteDimensional ℂ H] in
private lemma projCompl_inj {P Q : StarProj H} : projCompl P = projCompl Q ↔ P = Q :=
  ⟨fun h ↦ by simpa using congrArg projCompl h, fun h ↦ congrArg projCompl h⟩

private lemma projRank_eq_one_of_ne_zero_ne_one (hdim : Module.finrank ℂ H = 2)
    {P : StarProj H} (h0 : P ≠ 0) (h1 : P ≠ 1) : P.1.projRank = 1 := by
  have hle : P.1.projRank ≤ 2 := hdim ▸ ContinuousLinearMap.projRank_le_finrank P.1
  have hne0 : P.1.projRank ≠ 0 := fun h ↦ h0 ((projRank_eq_zero_iff_starProj P).mp h)
  have hne2 : P.1.projRank ≠ 2 :=
    fun h ↦ h1 ((projRank_eq_finrank_iff_starProj P).mp (h.trans hdim.symm))
  omega

private lemma projJoinS_eq_one_iff_of_finrank_eq_two (hdim : Module.finrank ℂ H = 2)
    (P Q : StarProj H) :
    projJoinS P Q = 1 ↔ P = 1 ∨ Q = 1 ∨ (P ≠ 0 ∧ Q ≠ 0 ∧ P ≠ Q) := by
  have hnt : Nontrivial H := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℂ H)
  rcases eq_or_ne P 1 with rfl | hP1; · simp
  rcases eq_or_ne Q 1 with rfl | hQ1; · simp
  rcases eq_or_ne P 0 with rfl | hP0; · simp [hQ1]
  rcases eq_or_ne Q 0 with rfl | hQ0; · simp [hP1]
  rcases eq_or_ne P Q with rfl | hPQ; · simp [hP1]
  simp only [hP1, hQ1, hP0, hQ0, hPQ, ne_eq, not_false_eq_true, and_self, or_true, iff_true]
  have hrP := projRank_eq_one_of_ne_zero_ne_one hdim hP0 hP1
  have hrQ := projRank_eq_one_of_ne_zero_ne_one hdim hQ0 hQ1
  have hleP : P ≤ projJoinS P Q := le_projJoinS_left P Q
  have hleQ : Q ≤ projJoinS P Q := le_projJoinS_right P Q
  have hr_ge : 1 ≤ (projJoinS P Q).1.projRank :=
    hrP ▸ Submodule.finrank_mono (starProj_le_iff_projRange_le.mp hleP)
  have hr_le : (projJoinS P Q).1.projRank ≤ 2 :=
    hdim ▸ ContinuousLinearMap.projRank_le_finrank (projJoinS P Q).1
  have hr_ne1 : (projJoinS P Q).1.projRank ≠ 1 := fun hr1 ↦ hPQ <|
    (eq_of_le_of_projRank_eq hleP (hrP.trans hr1.symm)).trans
      (eq_of_le_of_projRank_eq hleQ (hrQ.trans hr1.symm)).symm
  exact (projRank_eq_finrank_iff_starProj (projJoinS P Q)).mp (by omega)

private lemma projMeetS_eq_zero_iff_of_finrank_eq_two (hdim : Module.finrank ℂ H = 2)
    (P Q : StarProj H) :
    projMeetS P Q = 0 ↔ P = 0 ∨ Q = 0 ∨ (P ≠ 1 ∧ Q ≠ 1 ∧ P ≠ Q) := by
  have hc0 : ∀ R : StarProj H, projCompl R = 0 ↔ R = 1 :=
    fun R ↦ by rw [← projCompl_one, projCompl_inj]
  have hc1 : ∀ R : StarProj H, projCompl R = 1 ↔ R = 0 :=
    fun R ↦ by rw [← projCompl_zero, projCompl_inj]
  rw [← hc1 (projMeetS P Q), projCompl_projMeetS, projJoinS_eq_one_iff_of_finrank_eq_two hdim]
  simp only [hc1, hc0, ne_eq, projCompl_inj]

/-- On a `2`-dimensional complex Hilbert space, any bijection `φ : StarProj H → StarProj H` fixing
`0` and `1` preserves the joint spectrum of every pair of orthogonal projections. -/
theorem isJointSpectrumPreserving_two_of_finrank_eq_two (hdim : Module.finrank ℂ H = 2)
    {φ : StarProj H → StarProj H} (hbij : Function.Bijective φ)
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) : IsJointSpectrumPreserving 2 φ := by
  have hnt : Nontrivial H := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℂ H)
  have hφ0 : ∀ R : StarProj H, φ R = 0 ↔ R = 0 :=
    fun R ↦ ⟨fun h ↦ hbij.1 (h.trans h0.symm), fun h ↦ h ▸ h0⟩
  have hφ1 : ∀ R : StarProj H, φ R = 1 ↔ R = 1 :=
    fun R ↦ ⟨fun h ↦ hbij.1 (h.trans h1.symm), fun h ↦ h ▸ h1⟩
  have hφ1' : ∀ R : StarProj H, (φ R).1 = 1 ↔ R.1 = 1 := fun R ↦ by
    rw [← val_one_starProj, ← starProj_ext_iff, ← starProj_ext_iff]; exact hφ1 R
  rw [isJointSpectrumPreserving_two_iff]; intro P Q
  refine (φ P).2.jointSpectrum_pair_eq_of_iff (φ Q).2 P.2 Q.2 (hφ1' P) (hφ1' Q) ?_ (fun _ ↦ ?_)
  · change (projJoinS (φ P) (φ Q)).1 = 1 ↔ (projJoinS P Q).1 = 1
    rw [← val_one_starProj, ← starProj_ext_iff, ← starProj_ext_iff,
      projJoinS_eq_one_iff_of_finrank_eq_two hdim, projJoinS_eq_one_iff_of_finrank_eq_two hdim]
    simp only [hφ1, hφ0, ne_eq, hbij.1.eq_iff]
  · change (projMeetS (φ P) (φ Q)).1 = 0 ↔ (projMeetS P Q).1 = 0
    rw [← val_zero_starProj, ← starProj_ext_iff, ← starProj_ext_iff,
      projMeetS_eq_zero_iff_of_finrank_eq_two hdim, projMeetS_eq_zero_iff_of_finrank_eq_two hdim]
    simp only [hφ1, hφ0, ne_eq, hbij.1.eq_iff]

/-- On a `2`-dimensional complex Hilbert space, a surjective map `φ : StarProj H → StarProj H`
preserves pairwise joint spectra if and only if `φ` is bijective with `φ 1 = 1` and `φ 0 = 0`. -/
theorem isJointSpectrumPreserving_two_iff_of_finrank_eq_two (hdim : Module.finrank ℂ H = 2)
    {φ : StarProj H → StarProj H} (hsurj : Function.Surjective φ) :
    IsJointSpectrumPreserving 2 φ ↔ Function.Bijective φ ∧ φ 1 = 1 ∧ φ 0 = 0 :=
  ⟨fun h ↦ ⟨bijective_of_isJointSpectrumShrinking hsurj h.isJointSpectrumShrinking,
      map_one_of_isJointSpectrumShrinking h.isJointSpectrumShrinking,
      map_zero_of_isJointSpectrumShrinking h.isJointSpectrumShrinking⟩,
    fun ⟨hbij, h1, h0⟩ ↦ isJointSpectrumPreserving_two_of_finrank_eq_two hdim hbij h0 h1⟩

end DimTwo

/-! ### Part 2: Basis-coordinate and rank-one subprojection helpers -/

private lemma fin_zero_ne_one {n : ℕ} (hn : 3 ≤ n) : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
  simp
private lemma fin_zero_ne_two {n : ℕ} (hn : 3 ≤ n) : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by
  simp
private lemma fin_one_ne_two {n : ℕ} (hn : 3 ≤ n) : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by
  simp

section BasisCoordHelpers
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma repr_finset_sum {ι : Type*} (b : Module.Basis ι ℂ H)
    (s : Finset ι) (g : ι → H) (k : ι) : b.repr (∑ j ∈ s, g j) k = ∑ j ∈ s, b.repr (g j) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, map_add, Finsupp.add_apply, ih]

private lemma repr_sum_smul_of_notMem {ι : Type*} (b : Module.Basis ι ℂ H)
    {s : Finset ι} {k : ι} (hk : k ∉ s) (w : ι → ℂ) : b.repr (∑ j ∈ s, w j • b j) k = 0 := by
  classical
  rw [repr_finset_sum, Finset.sum_eq_zero]; intro j hj
  simp [show j ≠ k from fun h ↦ hk (h ▸ hj)]

private lemma repr_sum_smul_of_mem {ι : Type*} (b : Module.Basis ι ℂ H)
    {s : Finset ι} {k : ι} (hk : k ∈ s) (w : ι → ℂ) : b.repr (∑ j ∈ s, w j • b j) k = w k := by
  classical
  rw [repr_finset_sum, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk]
  · intro hnot; exact False.elim (hnot hk)

private lemma sum_smul_eq_smul_add_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → H) (w : ι → ℂ) {p : ι} (hp0 : w p ≠ 0) :
    ∑ i, w i • v i = w p • (v p + ∑ j ∈ Finset.univ.erase p, ((w p)⁻¹ * w j) • v j) := by
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ w i • v i) (Finset.mem_univ p),
    smul_add, Finset.smul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, mul_inv_cancel_left₀ hp0]

private lemma mem_sup_span_singleton (u v : H) (a c : ℂ) : a • u + c • v ∈ (ℂ ∙ u) ⊔ (ℂ ∙ v) :=
  Submodule.add_mem_sup (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self u))
    (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v))

private lemma ne_zero_of_repr_ne_zero {ι : Type*} (b : Module.Basis ι ℂ H)
    {u : H} {i : ι} (hu : b.repr u i ≠ 0) : u ≠ 0 := fun h0 ↦ hu (by simp [h0])

private lemma add_smul_ne_zero {ι : Type*} (b : Module.Basis ι ℂ H)
    {i j : ι} (hij : i ≠ j) (z : ℂ) : b i + z • b j ≠ 0 :=
  ne_zero_of_repr_ne_zero b (i := i) (by classical simp [Ne.symm hij])

private lemma three_ne_zero {ι : Type*} (b : Module.Basis ι ℂ H)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (y z : ℂ) : b i + y • b j + z • b k ≠ 0 :=
  ne_zero_of_repr_ne_zero b (i := i) (by classical simp [Ne.symm hij, Ne.symm hik])
end BasisCoordHelpers

section CompleteRankOneHelpers
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma rankOneStarProj_ne_of_repr_ne_zero {ι : Type*} (b : Module.Basis ι ℂ H)
    {u v : H} {i : ι} (hu : b.repr u i ≠ 0) (hv : b.repr v i = 0) :
    rankOneStarProj u ≠ rankOneStarProj v := by
  intro hEq
  have hmem : u ∈ (rankOneStarProj v).1.projRange := by
    rw [← hEq, val_rankOneStarProj, ContinuousLinearMap.projRange_spanSingletonProj]
    exact Submodule.mem_span_singleton_self u
  rw [val_rankOneStarProj, ContinuousLinearMap.projRange_spanSingletonProj,
    Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  exact hu (by simpa only [map_smul, Finsupp.smul_apply, hv, smul_zero] using
    (congrArg (fun x ↦ b.repr x i) hc).symm)

private lemma rankOneStarProj_add_smul_ne_right {ι : Type*} (b : Module.Basis ι ℂ H)
    {i j : ι} (hij : i ≠ j) (z : ℂ) : rankOneStarProj (b i + z • b j) ≠ rankOneStarProj (b j) :=
  rankOneStarProj_ne_of_repr_ne_zero b (i := i)
    (by classical simp [Ne.symm hij]) (by classical simp [Ne.symm hij])

private lemma rankOneStarProj_three_ne_single {ι : Type*} (b : Module.Basis ι ℂ H)
    {i j k m : ι} (hij : i ≠ j) (hik : i ≠ k) (him : i ≠ m) (y z : ℂ) :
    rankOneStarProj (b i + y • b j + z • b k) ≠ rankOneStarProj (b m) :=
  rankOneStarProj_ne_of_repr_ne_zero b (i := i)
    (by classical simp [Ne.symm hij, Ne.symm hik]) (by classical simp [Ne.symm him])

private lemma rankOneStarProj_three_ne_add_smul {ι : Type*} (b : Module.Basis ι ℂ H)
    {i j k m l : ι} (hij : i ≠ j) (hik : i ≠ k) (him : i ≠ m) (hil : i ≠ l) (y z w : ℂ) :
    rankOneStarProj (b i + y • b j + z • b k) ≠ rankOneStarProj (b m + w • b l) :=
  rankOneStarProj_ne_of_repr_ne_zero b (i := i)
    (by classical simp [Ne.symm hij, Ne.symm hik]) (by classical simp [Ne.symm him, Ne.symm hil])

private lemma eq_of_rankOneStarProj_eq_of_repr_eq {ι : Type*}
    (b : Module.Basis ι ℂ H) {i₀ : ι} {u v : H} (hu : b.repr u i₀ = 1) (hv : b.repr v i₀ = 1)
    (hproj : rankOneStarProj u = rankOneStarProj v) : u = v := by
  have hmem : v ∈ (rankOneStarProj u).1.projRange := by
    rw [hproj, val_rankOneStarProj, ContinuousLinearMap.projRange_spanSingletonProj]
    exact Submodule.mem_span_singleton_self v
  rw [val_rankOneStarProj, ContinuousLinearMap.projRange_spanSingletonProj,
    Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hc1 : c = 1 := by
    simpa only [map_smul, Finsupp.smul_apply, hu, hv, smul_eq_mul, mul_one] using
      congrArg (fun x ↦ b.repr x i₀) hc
  simpa only [hc1, one_smul] using hc

private lemma smul_right_inj_of_rankOneStarProj_eq {ι : Type*}
    (b : Module.Basis ι ℂ H) {i j : ι} (hij : i ≠ j) {c₁ c₂ : ℂ}
    (h : rankOneStarProj (b i + c₁ • b j) = rankOneStarProj (b i + c₂ • b j)) : c₁ = c₂ := by
  have hEq := eq_of_rankOneStarProj_eq_of_repr_eq b (i₀ := i)
    (by classical simp [Ne.symm hij]) (by classical simp [Ne.symm hij]) h
  classical simpa [hij] using congrArg (fun x ↦ b.repr x j) hEq

private lemma coeff_eq_of_rankOneStarProj_three_eq {ι : Type*}
    (b : Module.Basis ι ℂ H) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {u v : H} (y₁ z₁ y₂ z₂ : ℂ)
    (hu : u = b i + y₁ • b j + z₁ • b k) (hv : v = b i + y₂ • b j + z₂ • b k)
    (h : rankOneStarProj u = rankOneStarProj v) : y₁ = y₂ ∧ z₁ = z₂ := by
  subst hu; subst hv
  have hEq := eq_of_rankOneStarProj_eq_of_repr_eq b (i₀ := i)
    (by classical simp [Ne.symm hij, Ne.symm hik])
    (by classical simp [Ne.symm hij, Ne.symm hik]) h
  classical
  exact ⟨by simpa [hij, Ne.symm hjk] using congrArg (fun x ↦ b.repr x j) hEq,
    by simpa [hik, hjk] using congrArg (fun x ↦ b.repr x k) hEq⟩
end CompleteRankOneHelpers

section RankOneSubprojHelpers
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

private lemma rankOneStarProj_le_iff_mem {v : H} {Q : StarProj H} :
    rankOneStarProj v ≤ Q ↔ v ∈ Q.1.projRange := by
  rw [starProj_le_iff_projRange_le, val_rankOneStarProj,
    ContinuousLinearMap.projRange_spanSingletonProj, Submodule.span_singleton_le_iff_mem]

private lemma exists_eq_rankOneStarProj_add_smul {Q : StarProj H} {u v : H}
    (hQ : Q.1.projRank = 1) (hle : Q ≤ projJoinS (rankOneStarProj u) (rankOneStarProj v))
    (hne : Q ≠ rankOneStarProj v) : ∃ c : ℂ, Q = rankOneStarProj (u + c • v) := by
  obtain ⟨w, hw0, hwQ⟩ := Q.2.projRank_eq_one_iff.mp hQ
  have hQw : Q = rankOneStarProj w := starProj_ext hwQ
  have hw_mem : w ∈ (ℂ ∙ u) ⊔ (ℂ ∙ v) := by
    have hle' := hQw ▸ hle
    rwa [rankOneStarProj_le_iff_mem, val_projJoinS, ContinuousLinearMap.projRange_projJoin,
      val_rankOneStarProj, val_rankOneStarProj, ContinuousLinearMap.projRange_spanSingletonProj,
      ContinuousLinearMap.projRange_spanSingletonProj] at hle'
  obtain ⟨u', hu', v', hv', rfl⟩ := Submodule.mem_sup.mp hw_mem
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu'
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv'
  have ha : a ≠ 0 := fun ha0 ↦ by
    subst ha0; rw [zero_smul, zero_add] at hw0 hQw
    exact hne (hQw.trans (rankOneStarProj_smul (fun hb0 ↦ hw0 (by simp [hb0])) v))
  exact ⟨a⁻¹ * b, by rw [hQw, ← rankOneStarProj_smul (inv_ne_zero ha) (a • u + b • v), smul_add,
    inv_smul_smul₀ ha, smul_smul]⟩

private lemma exists_map_rankOneStarProj_eq_add_smul {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ)
    {ξ a b u v : H} (hξ0 : ξ ≠ 0) (hξ_mem : ξ ∈ (ℂ ∙ a) ⊔ (ℂ ∙ b))
    (hξ_ne : rankOneStarProj ξ ≠ rankOneStarProj b)
    (hφa : φ (rankOneStarProj a) = rankOneStarProj u)
    (hφb : φ (rankOneStarProj b) = rankOneStarProj v) :
    ∃ c : ℂ, φ (rankOneStarProj ξ) = rankOneStarProj (u + c • v) := by
  have hrank : (φ (rankOneStarProj ξ)).1.projRank = 1 :=
    (projRank_map_eq_of_isJointSpectrumShrinking hsurj hφ _).trans (projRank_rankOneStarProj hξ0)
  have hle : φ (rankOneStarProj ξ) ≤ projJoinS (rankOneStarProj u) (rankOneStarProj v) := by
    rw [← hφa, ← hφb, ← map_projJoinS_of_isJointSpectrumShrinking hsurj hφ,
      map_le_map_iff_of_isJointSpectrumShrinking hsurj hφ, rankOneStarProj_le_iff_mem,
      val_projJoinS, ContinuousLinearMap.projRange_projJoin, val_rankOneStarProj,
      val_rankOneStarProj, ContinuousLinearMap.projRange_spanSingletonProj,
      ContinuousLinearMap.projRange_spanSingletonProj]
    exact hξ_mem
  refine exists_eq_rankOneStarProj_add_smul hrank hle ?_
  rw [← hφb]; exact fun hEq ↦ hξ_ne ((bijective_of_isJointSpectrumShrinking hsurj hφ).1 hEq)

private lemma exists_map_two {n : ℕ} {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ)
    (α : OrthonormalBasis (Fin n) ℂ H) {i j : Fin n} (hij : i ≠ j) (z : ℂ) {u v : H}
    (hu : φ (rankOneStarProj (α i)) = rankOneStarProj u)
    (hv : φ (rankOneStarProj (α j)) = rankOneStarProj v) :
    ∃ c : ℂ, φ (rankOneStarProj (α i + z • α j)) = rankOneStarProj (u + c • v) := by
  have hα_eq : α i + z • α j = α.toBasis i + z • α.toBasis j := by rw [OrthonormalBasis.coe_toBasis]
  exact exists_map_rankOneStarProj_eq_add_smul hsurj hφ
    (hα_eq ▸ add_smul_ne_zero α.toBasis hij z)
    (by simpa only [one_smul] using mem_sup_span_singleton (α i) (α j) 1 z)
    (by rw [hα_eq, ← α.coe_toBasis]; exact rankOneStarProj_add_smul_ne_right α.toBasis hij z) hu hv

private lemma exists_map_three_single {n : ℕ} {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ)
    (α : OrthonormalBasis (Fin n) ℂ H) {i j k m : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (him : i ≠ m) (y z w : ℂ) {a u v : H}
    (hdecomp : α i + y • α j + z • α k = a + w • α m)
    (ha : φ (rankOneStarProj a) = rankOneStarProj u)
    (hm : φ (rankOneStarProj (α m)) = rankOneStarProj v) :
    ∃ c : ℂ, φ (rankOneStarProj (α i + y • α j + z • α k)) = rankOneStarProj (u + c • v) := by
  have hα_eq : α i + y • α j + z • α k = α.toBasis i + y • α.toBasis j + z • α.toBasis k := by
    rw [OrthonormalBasis.coe_toBasis]
  exact exists_map_rankOneStarProj_eq_add_smul hsurj hφ
    (hα_eq ▸ three_ne_zero α.toBasis hij hik y z)
    (by rw [hdecomp]; simpa only [one_smul] using mem_sup_span_singleton a (α m) 1 w)
    (by
      rw [hα_eq, ← α.coe_toBasis]
      exact rankOneStarProj_three_ne_single α.toBasis hij hik him y z) ha hm

private lemma exists_map_three_comb {n : ℕ} {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ)
    (α : OrthonormalBasis (Fin n) ℂ H) {i j k m l : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (him : i ≠ m) (hil : i ≠ l) (y z w s : ℂ) {a b u v : H}
    (hdecomp : α i + y • α j + z • α k = a + w • b) (hb_eq : b = α m + s • α l)
    (ha : φ (rankOneStarProj a) = rankOneStarProj u)
    (hb : φ (rankOneStarProj b) = rankOneStarProj v) :
    ∃ c : ℂ, φ (rankOneStarProj (α i + y • α j + z • α k)) = rankOneStarProj (u + c • v) := by
  have hα_eq : α i + y • α j + z • α k = α.toBasis i + y • α.toBasis j + z • α.toBasis k := by
    rw [OrthonormalBasis.coe_toBasis]
  have hb_bas : b = α.toBasis m + s • α.toBasis l := by rw [hb_eq, OrthonormalBasis.coe_toBasis]
  exact exists_map_rankOneStarProj_eq_add_smul hsurj hφ
    (hα_eq ▸ three_ne_zero α.toBasis hij hik y z)
    (by rw [hdecomp]; simpa only [one_smul] using mem_sup_span_singleton a b 1 w)
    (by rw [hα_eq, hb_bas]; exact rankOneStarProj_three_ne_add_smul α.toBasis hij hik him hil y z s)
    ha hb
end RankOneSubprojHelpers

/-! ### Part 3: Raw image basis -/

section RawBasis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

private lemma exists_vBasisRaw {n : ℕ} {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ)
    (α : OrthonormalBasis (Fin n) ℂ H) (i : Fin n) :
    ∃ v : H, v ≠ 0 ∧ φ (rankOneStarProj (α i)) = rankOneStarProj v := by
  have hrank : (φ (rankOneStarProj (α i))).1.projRank = 1 :=
    (projRank_map_eq_of_isJointSpectrumShrinking hsurj hφ _).trans
      (projRank_rankOneStarProj (α.toBasis.ne_zero i))
  obtain ⟨v, hv0, hv⟩ := (φ (rankOneStarProj (α i))).2.projRank_eq_one_iff.mp hrank
  exact ⟨v, hv0, starProj_ext hv⟩

/-- Raw nonzero vectors `β₀ i` chosen so that
`φ (rankOneStarProj (α i)) = rankOneStarProj (vBasisRaw hsurj hφ α i)` for each basis index `i`. -/
noncomputable def vBasisRaw {n : ℕ} {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ)
    (α : OrthonormalBasis (Fin n) ℂ H) (i : Fin n) : H :=
  Classical.choose (exists_vBasisRaw hsurj hφ α i)

section RawBasisProps
variable {n : ℕ} {φ : StarProj H → StarProj H} (hsurj : Function.Surjective φ)
  (hφ : IsJointSpectrumShrinking 2 φ) (α : OrthonormalBasis (Fin n) ℂ H)

/-- Every raw image vector `vBasisRaw hsurj hφ α i` is nonzero. -/
theorem vBasisRaw_ne_zero (i : Fin n) : vBasisRaw hsurj hφ α i ≠ 0 :=
  (Classical.choose_spec (exists_vBasisRaw hsurj hφ α i)).1

/-- `φ` maps `rankOneStarProj (α i)` to `rankOneStarProj (vBasisRaw hsurj hφ α i)`. -/
theorem map_rankOneStarProj_eq_vBasisRaw (i : Fin n) :
    φ (rankOneStarProj (α i)) = rankOneStarProj (vBasisRaw hsurj hφ α i) :=
  (Classical.choose_spec (exists_vBasisRaw hsurj hφ α i)).2

private lemma span_range_vBasisRaw_eq_top :
    Submodule.span ℂ (Set.range (vBasisRaw hsurj hφ α)) = ⊤ := by
  have hsup_α : projISupS (fun i ↦ rankOneStarProj (α i)) = 1 := by
    rw [starProj_ext_projRange, val_projISupS, ContinuousLinearMap.projRange_projISup,
      val_one_starProj, ContinuousLinearMap.projRange_one]
    simpa only [val_rankOneStarProj, ContinuousLinearMap.projRange_spanSingletonProj,
      ← Submodule.span_range_eq_iSup, OrthonormalBasis.coe_toBasis] using α.toBasis.span_eq
  have hsup_β : projISupS (fun i ↦ rankOneStarProj (vBasisRaw hsurj hφ α i)) = 1 := by
    have hmap := map_projISupS_of_isJointSpectrumShrinking hsurj hφ (fun i ↦ rankOneStarProj (α i))
    rw [hsup_α, map_one_of_isJointSpectrumShrinking hφ] at hmap
    simpa only [map_rankOneStarProj_eq_vBasisRaw hsurj hφ α] using hmap.symm
  simpa only [val_projISupS, ContinuousLinearMap.projRange_projISup, val_rankOneStarProj,
    ContinuousLinearMap.projRange_spanSingletonProj, ← Submodule.span_range_eq_iSup,
    val_one_starProj, ContinuousLinearMap.projRange_one] using
      congrArg (fun P : StarProj H ↦ P.1.projRange) hsup_β

/-- The raw image vectors `vBasisRaw hsurj hφ α` are linearly independent over `ℂ`. -/
theorem vBasisRaw_linearIndependent : LinearIndependent ℂ (vBasisRaw hsurj hφ α) :=
  linearIndependent_of_top_le_span_of_card_eq_finrank
    (span_range_vBasisRaw_eq_top hsurj hφ α).ge (Module.finrank_eq_card_basis α.toBasis).symm
end RawBasisProps

/-- The unnormalized basis of `H` formed by `vBasisRaw hsurj hφ α`. -/
noncomputable def rawBasis {n : ℕ} {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ)
    (α : OrthonormalBasis (Fin n) ℂ H) : Module.Basis (Fin n) ℂ H :=
  Module.Basis.mk (vBasisRaw_linearIndependent hsurj hφ α)
    (span_range_vBasisRaw_eq_top hsurj hφ α).ge

/-- Evaluation of `rawBasis` on an index `i : Fin n` yields `vBasisRaw hsurj hφ α i`. -/
theorem rawBasis_apply {n : ℕ} {φ : StarProj H → StarProj H} (hsurj : Function.Surjective φ)
    (hφ : IsJointSpectrumShrinking 2 φ) (α : OrthonormalBasis (Fin n) ℂ H) (i : Fin n) :
    rawBasis hsurj hφ α i = vBasisRaw hsurj hφ α i := Module.Basis.mk_apply _ _ i

end RawBasis

/-! ### Part 4: Normalized basis, induced ring automorphism, and coordinate expansion -/

section SemilinearConstruction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

private lemma exists_rescalingScalar {n : ℕ} (hn : 3 ≤ n) {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ)
    (α : OrthonormalBasis (Fin n) ℂ H) {i : Fin n} (hi : i ≠ ⟨0, by omega⟩) :
    ∃ t : ℂ, φ (rankOneStarProj (α ⟨0, by omega⟩ + α i)) =
      rankOneStarProj (vBasisRaw hsurj hφ α ⟨0, by omega⟩ + t • vBasisRaw hsurj hφ α i) := by
  simpa only [one_smul] using exists_map_two hsurj hφ α (Ne.symm hi) 1
    (map_rankOneStarProj_eq_vBasisRaw hsurj hφ α _) (map_rankOneStarProj_eq_vBasisRaw hsurj hφ α i)

/-- Rescaling scalars `t : Fin n → ℂ` normalizing `vBasisRaw hsurj hφ α` relative to index `0`:
`t 0 = 1`, and for `i ≠ 0`, `φ` maps `rankOneStarProj (α 0 + α i)` to
`rankOneStarProj (β₀ 0 + t i • β₀ i)`. -/
noncomputable def rescalingScalar {n : ℕ} (hn : 3 ≤ n) {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ)
    (α : OrthonormalBasis (Fin n) ℂ H) (i : Fin n) : ℂ :=
  if hi : i = ⟨0, by omega⟩ then 1 else Classical.choose (exists_rescalingScalar hn hsurj hφ α hi)

section RescalingProps
variable {n : ℕ} (hn : 3 ≤ n) {φ : StarProj H → StarProj H} (hsurj : Function.Surjective φ)
  (hφ : IsJointSpectrumShrinking 2 φ) (α : OrthonormalBasis (Fin n) ℂ H)

/-- At index `0`, `rescalingScalar` equals `1`. -/
@[simp] theorem rescalingScalar_zero : rescalingScalar hn hsurj hφ α ⟨0, by omega⟩ = 1 := by
  simp [rescalingScalar]

/-- Defining projection identity for `rescalingScalar` on `α 0 + α i` (`i ≠ 0`). -/
theorem map_rankOneStarProj_zero_add_eq_rescalingScalar {i : Fin n} (hi : i ≠ ⟨0, by omega⟩) :
    φ (rankOneStarProj (α ⟨0, by omega⟩ + α i)) =
      rankOneStarProj (vBasisRaw hsurj hφ α ⟨0, by omega⟩ +
        rescalingScalar hn hsurj hφ α i • vBasisRaw hsurj hφ α i) := by
  have hdef : rescalingScalar hn hsurj hφ α i =
      Classical.choose (exists_rescalingScalar hn hsurj hφ α hi) := by simp [rescalingScalar, hi]
  rw [hdef]; exact Classical.choose_spec (exists_rescalingScalar hn hsurj hφ α hi)

/-- Every rescaling scalar `rescalingScalar hn hsurj hφ α i` is nonzero. -/
theorem rescalingScalar_ne_zero (i : Fin n) : rescalingScalar hn hsurj hφ α i ≠ 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  by_cases hi : i = i₀
  · rw [hi, rescalingScalar_zero]; exact one_ne_zero
  · intro ht0
    have hmap := map_rankOneStarProj_zero_add_eq_rescalingScalar hn hsurj hφ α hi
    rw [ht0, zero_smul, add_zero, ← map_rankOneStarProj_eq_vBasisRaw hsurj hφ α i₀] at hmap
    have hEq := (bijective_of_isJointSpectrumShrinking hsurj hφ).1 hmap
    have hα_eq : α i₀ + α i = α.toBasis i + (1 : ℂ) • α.toBasis i₀ := by
      rw [one_smul, OrthonormalBasis.coe_toBasis, add_comm]
    have hne := rankOneStarProj_add_smul_ne_right α.toBasis hi 1
    rw [← hα_eq, OrthonormalBasis.coe_toBasis] at hne; exact hne hEq

/-- Compatibility of rescaling scalars on all pairwise sums `α i + α j`: for every `i, j : Fin n`,
`φ (rankOneStarProj (α i + α j)) = rankOneStarProj (t i • β₀ i + t j • β₀ j)`. -/
theorem map_rankOneStarProj_add_eq_rescaled (i j : Fin n) :
    φ (rankOneStarProj (α i + α j)) =
      rankOneStarProj (rescalingScalar hn hsurj hφ α i • vBasisRaw hsurj hφ α i +
        rescalingScalar hn hsurj hφ α j • vBasisRaw hsurj hφ α j) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let β₀ := rawBasis hsurj hφ α
  let t := rescalingScalar hn hsurj hφ α
  have hmap_β₀ : ∀ k : Fin n, φ (rankOneStarProj (α k)) = rankOneStarProj (β₀ k) :=
    fun k ↦ by rw [rawBasis_apply]; exact map_rankOneStarProj_eq_vBasisRaw hsurj hφ α k
  have hmap_0add : ∀ {k : Fin n} (hk : k ≠ i₀),
      φ (rankOneStarProj (α i₀ + α k)) = rankOneStarProj (β₀ i₀ + t k • β₀ k) := fun {k} hk ↦ by
    rw [rawBasis_apply, rawBasis_apply]
    exact map_rankOneStarProj_zero_add_eq_rescalingScalar hn hsurj hφ α hk
  by_cases hij : i = j
  · subst hij
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    have h2t : (2 : ℂ) * t i ≠ 0 := mul_ne_zero h2 (rescalingScalar_ne_zero hn hsurj hφ α i)
    have hβ2 : t i • vBasisRaw hsurj hφ α i + t i • vBasisRaw hsurj hφ α i =
        ((2 : ℂ) * t i) • vBasisRaw hsurj hφ α i := by
      rw [← add_smul, ← two_smul ℂ (t i), smul_eq_mul]
    rw [(two_smul ℂ (α i)).symm, rankOneStarProj_smul h2,
      map_rankOneStarProj_eq_vBasisRaw hsurj hφ α i, hβ2, rankOneStarProj_smul h2t]
  · by_cases hi0 : i = i₀
    · subst hi0; dsimp only [i₀]; rw [rescalingScalar_zero, one_smul]
      exact map_rankOneStarProj_zero_add_eq_rescalingScalar hn hsurj hφ α (Ne.symm hij)
    · by_cases hj0 : j = i₀
      · rw [hj0, rescalingScalar_zero, one_smul, add_comm (α i), add_comm (t i • _)]
        exact map_rankOneStarProj_zero_add_eq_rescalingScalar hn hsurj hφ α hi0
      · have h0i : i₀ ≠ i := Ne.symm hi0
        have h0j : i₀ ≠ j := Ne.symm hj0
        obtain ⟨c₁, hc₁⟩ := exists_map_three_single hsurj hφ α h0i h0j h0j 1 1 1
          (by simp only [one_smul]) (hmap_0add hi0) (hmap_β₀ j)
        obtain ⟨c₂, hc₂⟩ := exists_map_three_single hsurj hφ α h0i h0j h0i 1 1 1
          (by simp only [one_smul]; abel) (hmap_0add hj0) (hmap_β₀ i)
        have hc₁_eq : c₁ = t j :=
          (coeff_eq_of_rankOneStarProj_three_eq β₀ h0i h0j hij (t i) c₁ c₂ (t j) rfl (by abel)
            (hc₁.symm.trans hc₂)).2
        rw [hc₁_eq] at hc₁
        obtain ⟨d, hd⟩ : ∃ d : ℂ, φ (rankOneStarProj (α i + α j)) =
            rankOneStarProj (β₀ i + d • β₀ j) := by
          simpa only [one_smul] using exists_map_two hsurj hφ α hij 1 (hmap_β₀ i) (hmap_β₀ j)
        obtain ⟨c₃, hc₃⟩ := exists_map_three_comb hsurj hφ α h0i h0j h0i h0j 1 1 1 1
          (by simp only [one_smul, add_assoc]) (by rw [one_smul]) (hmap_β₀ i₀) hd
        obtain ⟨hc₃_eq, htd_eq⟩ := coeff_eq_of_rankOneStarProj_three_eq β₀ h0i h0j hij
          (t i) (t j) c₃ (c₃ * d) rfl (by rw [smul_add, smul_smul, add_assoc]) (hc₁.symm.trans hc₃)
        have htd : t i * d = t j := by rw [hc₃_eq, htd_eq]
        rw [hd, ← rankOneStarProj_smul (rescalingScalar_ne_zero hn hsurj hφ α i) (β₀ i + d • β₀ j),
          smul_add, smul_smul, htd]
        simp only [β₀, t, rawBasis_apply]
end RescalingProps

/-- Normalized image basis `β i = t i • β₀ i` satisfying `φ(P_{α_i}) = P_{β_i}` and
`φ(P_{α_i + α_j}) = P_{β_i + β_j}` for all `i, j : Fin n`. -/
noncomputable def rescaledBasis {n : ℕ} (hn : 3 ≤ n) {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ)
    (α : OrthonormalBasis (Fin n) ℂ H) : Module.Basis (Fin n) ℂ H :=
  (rawBasis hsurj hφ α).unitsSMul
    (fun i ↦ Units.mk0 (rescalingScalar hn hsurj hφ α i)
      (rescalingScalar_ne_zero hn hsurj hφ α i))

section RescaledBasisProps
variable {n : ℕ} (hn : 3 ≤ n) {φ : StarProj H → StarProj H} (hsurj : Function.Surjective φ)
  (hφ : IsJointSpectrumShrinking 2 φ) (α : OrthonormalBasis (Fin n) ℂ H)

/-- Evaluation of `rescaledBasis` on an index `i : Fin n`. -/
theorem rescaledBasis_apply (i : Fin n) :
    rescaledBasis hn hsurj hφ α i =
      rescalingScalar hn hsurj hφ α i • vBasisRaw hsurj hφ α i := by
  rw [rescaledBasis, Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, rawBasis_apply]

/-- `φ` maps each `rankOneStarProj (α i)` to `rankOneStarProj (rescaledBasis hn hsurj hφ α i)`. -/
theorem map_rankOneStarProj_eq_rescaledBasis (i : Fin n) :
    φ (rankOneStarProj (α i)) = rankOneStarProj (rescaledBasis hn hsurj hφ α i) := by
  rw [rescaledBasis_apply, rankOneStarProj_smul (rescalingScalar_ne_zero hn hsurj hφ α i)]
  exact map_rankOneStarProj_eq_vBasisRaw hsurj hφ α i

/-- `φ` maps `rankOneStarProj (α i + α j)` to
`rankOneStarProj (rescaledBasis hn hsurj hφ α i + rescaledBasis hn hsurj hφ α j)` for all `i, j`. -/
theorem map_rankOneStarProj_add_eq_rescaledBasis (i j : Fin n) :
    φ (rankOneStarProj (α i + α j)) =
      rankOneStarProj (rescaledBasis hn hsurj hφ α i + rescaledBasis hn hsurj hφ α j) := by
  simpa only [rescaledBasis_apply] using map_rankOneStarProj_add_eq_rescaled hn hsurj hφ α i j

private lemma exists_inducedScalarMap (z : ℂ) :
    ∃ w : ℂ, φ (rankOneStarProj (α ⟨0, by omega⟩ + z • α ⟨1, by omega⟩)) =
      rankOneStarProj (rescaledBasis hn hsurj hφ α ⟨0, by omega⟩ +
        w • rescaledBasis hn hsurj hφ α ⟨1, by omega⟩) :=
  exists_map_two hsurj hφ α (fin_zero_ne_one hn) z
    (map_rankOneStarProj_eq_rescaledBasis hn hsurj hφ α _)
    (map_rankOneStarProj_eq_rescaledBasis hn hsurj hφ α _)
end RescaledBasisProps

/-- Scalar map `f : ℂ → ℂ` determined by
`φ (rankOneStarProj (α 0 + z • α 1)) = rankOneStarProj (β 0 + f z • β 1)`. -/
noncomputable def inducedScalarMap {n : ℕ} (hn : 3 ≤ n) {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ)
    (α : OrthonormalBasis (Fin n) ℂ H) (z : ℂ) : ℂ :=
  Classical.choose (exists_inducedScalarMap hn hsurj hφ α z)

section ScalarMapProps
variable {n : ℕ} (hn : 3 ≤ n) {φ : StarProj H → StarProj H} (hsurj : Function.Surjective φ)
  (hφ : IsJointSpectrumShrinking 2 φ) (α : OrthonormalBasis (Fin n) ℂ H)

/-- Defining action of `φ` on `rankOneStarProj (α 0 + z • α 1)` via `inducedScalarMap`. -/
theorem map_rankOneStarProj_zero_add_smul_one (z : ℂ) :
    φ (rankOneStarProj (α ⟨0, by omega⟩ + z • α ⟨1, by omega⟩)) =
      rankOneStarProj (rescaledBasis hn hsurj hφ α ⟨0, by omega⟩ +
        inducedScalarMap hn hsurj hφ α z • rescaledBasis hn hsurj hφ α ⟨1, by omega⟩) :=
  Classical.choose_spec (exists_inducedScalarMap hn hsurj hφ α z)

/-- `inducedScalarMap` maps `0` to `0`. -/
@[simp] theorem inducedScalarMap_zero : inducedScalarMap hn hsurj hφ α 0 = 0 := by
  let β := rescaledBasis hn hsurj hφ α
  have h := map_rankOneStarProj_zero_add_smul_one hn hsurj hφ α 0
  rw [zero_smul, add_zero, map_rankOneStarProj_eq_rescaledBasis hn hsurj hφ α] at h
  have h0 : rankOneStarProj (β ⟨0, by omega⟩) =
      rankOneStarProj (β ⟨0, by omega⟩ + (0 : ℂ) • β ⟨1, by omega⟩) := by rw [zero_smul, add_zero]
  exact smul_right_inj_of_rankOneStarProj_eq β (fin_zero_ne_one hn) (h.symm.trans h0)

/-- `inducedScalarMap` maps `1` to `1`. -/
@[simp] theorem inducedScalarMap_one : inducedScalarMap hn hsurj hφ α 1 = 1 := by
  let β := rescaledBasis hn hsurj hφ α
  have h := map_rankOneStarProj_zero_add_smul_one hn hsurj hφ α 1
  rw [one_smul, map_rankOneStarProj_add_eq_rescaledBasis hn hsurj hφ α] at h
  have h1 : rankOneStarProj (β ⟨0, by omega⟩ + β ⟨1, by omega⟩) =
      rankOneStarProj (β ⟨0, by omega⟩ + (1 : ℂ) • β ⟨1, by omega⟩) := by rw [one_smul]
  exact smul_right_inj_of_rankOneStarProj_eq β (fin_zero_ne_one hn) (h.symm.trans h1)

/-- `inducedScalarMap` is bijective on `ℂ`. -/
theorem inducedScalarMap_bijective : Function.Bijective (inducedScalarMap hn hsurj hφ α) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fin_zero_ne_one hn
  let β := rescaledBasis hn hsurj hφ α
  refine ⟨fun z₁ z₂ hfz ↦ ?_, fun w ↦ ?_⟩
  · have hmap1 := map_rankOneStarProj_zero_add_smul_one hn hsurj hφ α z₁
    have hmap2 := map_rankOneStarProj_zero_add_smul_one hn hsurj hφ α z₂
    rw [hfz, ← hmap2] at hmap1
    have hEq := (bijective_of_isJointSpectrumShrinking hsurj hφ).1 hmap1
    rw [← α.coe_toBasis] at hEq
    exact smul_right_inj_of_rankOneStarProj_eq α.toBasis h01 hEq
  · let Q : StarProj H := rankOneStarProj (β i₀ + w • β i₁)
    let e := shrinkingEquiv hsurj hφ
    have hP_rank : (e.symm Q).1.projRank = 1 :=
      (projRank_shrinkingEquiv_symm hsurj hφ Q).trans
        (projRank_rankOneStarProj (add_smul_ne_zero β h01 w))
    have hP_le : e.symm Q ≤ projJoinS (rankOneStarProj (α i₀)) (rankOneStarProj (α i₁)) := by
      rw [← map_le_map_iff_of_isJointSpectrumShrinking hsurj hφ,
        apply_shrinkingEquiv_symm hsurj hφ Q,
        map_projJoinS_of_isJointSpectrumShrinking hsurj hφ,
        map_rankOneStarProj_eq_rescaledBasis hn hsurj hφ α i₀,
        map_rankOneStarProj_eq_rescaledBasis hn hsurj hφ α i₁,
        rankOneStarProj_le_iff_mem, val_projJoinS, ContinuousLinearMap.projRange_projJoin,
        val_rankOneStarProj, val_rankOneStarProj, ContinuousLinearMap.projRange_spanSingletonProj,
        ContinuousLinearMap.projRange_spanSingletonProj]
      simpa only [one_smul] using mem_sup_span_singleton (β i₀) (β i₁) 1 w
    have hQ_ne : Q ≠ rankOneStarProj (β i₁) := rankOneStarProj_add_smul_ne_right β h01 w
    have hP_ne : e.symm Q ≠ rankOneStarProj (α i₁) := fun hEq ↦ hQ_ne <| by
      have hm := congrArg φ hEq
      rwa [apply_shrinkingEquiv_symm hsurj hφ Q,
        map_rankOneStarProj_eq_rescaledBasis hn hsurj hφ α i₁] at hm
    obtain ⟨z, hz⟩ := exists_eq_rankOneStarProj_add_smul hP_rank hP_le hP_ne
    refine ⟨z, ?_⟩
    have hm := congrArg φ hz
    rw [apply_shrinkingEquiv_symm hsurj hφ Q,
      map_rankOneStarProj_zero_add_smul_one hn hsurj hφ α z] at hm
    exact smul_right_inj_of_rankOneStarProj_eq β h01 hm.symm

/-- For every `i ≠ 0` and `z : ℂ`,
`φ (rankOneStarProj (α 0 + z • α i)) = rankOneStarProj (β 0 + f z • β i)`. -/
theorem map_rankOneStarProj_zero_add_smul {i : Fin n} (hi : i ≠ ⟨0, by omega⟩) (z : ℂ) :
    φ (rankOneStarProj (α ⟨0, by omega⟩ + z • α i)) =
      rankOneStarProj (rescaledBasis hn hsurj hφ α ⟨0, by omega⟩ +
        inducedScalarMap hn hsurj hφ α z • rescaledBasis hn hsurj hφ α i) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fin_zero_ne_one hn
  have h0i : i₀ ≠ i := Ne.symm hi
  let β := rescaledBasis hn hsurj hφ α
  let f := inducedScalarMap hn hsurj hφ α
  by_cases hi1 : i = i₁
  · subst hi1; exact map_rankOneStarProj_zero_add_smul_one hn hsurj hφ α z
  · have h1i : i₁ ≠ i := Ne.symm hi1
    obtain ⟨c₁, hc₁⟩ := exists_map_three_comb hsurj hφ α h01 h0i h01 h0i z z z 1
      (by simp only [smul_add, add_assoc]) (by rw [one_smul])
      (map_rankOneStarProj_eq_rescaledBasis hn hsurj hφ α i₀)
      (map_rankOneStarProj_add_eq_rescaledBasis hn hsurj hφ α i₁ i)
    obtain ⟨c₂, hc₂⟩ := exists_map_three_single hsurj hφ α h01 h0i h0i z z z rfl
      (map_rankOneStarProj_zero_add_smul_one hn hsurj hφ α z)
      (map_rankOneStarProj_eq_rescaledBasis hn hsurj hφ α i)
    have hc₁_eq : c₁ = f z :=
      (coeff_eq_of_rankOneStarProj_three_eq β h01 h0i h1i c₁ c₁ (f z) c₂
        (by rw [smul_add, add_assoc]) rfl (hc₁.symm.trans hc₂)).1
    rw [hc₁_eq] at hc₁
    obtain ⟨d, hd⟩ := exists_map_two hsurj hφ α h0i z
      (map_rankOneStarProj_eq_rescaledBasis hn hsurj hφ α i₀)
      (map_rankOneStarProj_eq_rescaledBasis hn hsurj hφ α i)
    obtain ⟨c₃, hc₃⟩ := exists_map_three_single hsurj hφ α h01 h0i h01 z z z (by abel) hd
      (map_rankOneStarProj_eq_rescaledBasis hn hsurj hφ α i₁)
    have hd_eq : f z = d :=
      (coeff_eq_of_rankOneStarProj_three_eq β h01 h0i h1i (f z) (f z) c₃ d
        (by rw [smul_add, add_assoc]) (by abel) (hc₁.symm.trans hc₃)).2
    rw [hd, ← hd_eq]

private lemma map_rankOneStarProj_add_smul_of_ne_zero {i j : Fin n}
    (hi : i ≠ ⟨0, by omega⟩) (hj : j ≠ ⟨0, by omega⟩) (hij : i ≠ j) (z : ℂ) :
    φ (rankOneStarProj (α i + z • α j)) =
      rankOneStarProj (rescaledBasis hn hsurj hφ α i +
        inducedScalarMap hn hsurj hφ α z • rescaledBasis hn hsurj hφ α j) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have h0i : i₀ ≠ i := Ne.symm hi
  have h0j : i₀ ≠ j := Ne.symm hj
  let β := rescaledBasis hn hsurj hφ α
  let f := inducedScalarMap hn hsurj hφ α
  obtain ⟨c₁, hc₁⟩ := exists_map_three_single hsurj hφ α h0i h0j h0i 1 z 1
    (by simp only [one_smul]; abel)
    (map_rankOneStarProj_zero_add_smul hn hsurj hφ α hj z)
    (map_rankOneStarProj_eq_rescaledBasis hn hsurj hφ α i)
  obtain ⟨c₂, hc₂⟩ := exists_map_three_single hsurj hφ α h0i h0j h0j 1 z z
    (by simp only [one_smul])
    (map_rankOneStarProj_add_eq_rescaledBasis hn hsurj hφ α i₀ i)
    (map_rankOneStarProj_eq_rescaledBasis hn hsurj hφ α j)
  have hc₂_eq : f z = c₂ :=
    (coeff_eq_of_rankOneStarProj_three_eq β h0i h0j hij c₁ (f z) 1 c₂
      (by abel) (by rw [one_smul]) (hc₁.symm.trans hc₂)).2
  rw [← hc₂_eq] at hc₂
  obtain ⟨d, hd⟩ := exists_map_two hsurj hφ α hij z
    (map_rankOneStarProj_eq_rescaledBasis hn hsurj hφ α i)
    (map_rankOneStarProj_eq_rescaledBasis hn hsurj hφ α j)
  obtain ⟨c₃, hc₃⟩ := exists_map_three_comb hsurj hφ α h0i h0j h0i h0j 1 z 1 z
    (by simp only [one_smul, add_assoc]) rfl
    (map_rankOneStarProj_eq_rescaledBasis hn hsurj hφ α i₀) hd
  obtain ⟨hc₃_eq, hd_eq⟩ := coeff_eq_of_rankOneStarProj_three_eq β h0i h0j hij
    1 (f z) c₃ (c₃ * d) (by rw [one_smul]) (by rw [smul_add, smul_smul, add_assoc])
    (hc₂.symm.trans hc₃)
  rw [← hc₃_eq, one_mul] at hd_eq; rw [hd, hd_eq.symm]

/-- `inducedScalarMap` is additive on `ℂ`: `f (z₁ + z₂) = f z₁ + f z₂`. -/
theorem inducedScalarMap_add (z₁ z₂ : ℂ) :
    inducedScalarMap hn hsurj hφ α (z₁ + z₂) =
      inducedScalarMap hn hsurj hφ α z₁ + inducedScalarMap hn hsurj hφ α z₂ := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have h01 := fin_zero_ne_one hn
  have h02 := fin_zero_ne_two hn
  have h12 := fin_one_ne_two hn
  let β := rescaledBasis hn hsurj hφ α
  let f := inducedScalarMap hn hsurj hφ α
  obtain ⟨c₁, hc₁⟩ := exists_map_three_single hsurj hφ α h01 h02 h02 (z₁ + z₂) 1 1 rfl
    (map_rankOneStarProj_zero_add_smul_one hn hsurj hφ α (z₁ + z₂))
    (map_rankOneStarProj_eq_rescaledBasis hn hsurj hφ α i₂)
  obtain ⟨c₂, hc₂⟩ := exists_map_three_comb hsurj hφ α h01 h02 h02 h01 (z₁ + z₂) 1 1 z₂
    (by simp only [one_smul, add_smul]; abel) rfl
    (map_rankOneStarProj_zero_add_smul_one hn hsurj hφ α z₁)
    (map_rankOneStarProj_add_smul_of_ne_zero hn hsurj hφ α
      (Ne.symm h02) (Ne.symm h01) (Ne.symm h12) z₂)
  obtain ⟨c₃, hc₃⟩ := exists_map_three_single hsurj hφ α h01 h02 h01 (z₁ + z₂) 1 (z₁ + z₂)
    (by simp only [one_smul]; abel)
    (map_rankOneStarProj_add_eq_rescaledBasis hn hsurj hφ α i₀ i₂)
    (map_rankOneStarProj_eq_rescaledBasis hn hsurj hφ α _)
  have hc₂_eq : c₂ = 1 :=
    (coeff_eq_of_rankOneStarProj_three_eq β h01 h02 h12 (f z₁ + c₂ * f z₂) c₂ c₃ 1
      (by rw [smul_add, smul_smul, add_smul]; abel) (by rw [one_smul]; abel)
      (hc₂.symm.trans hc₃)).2
  have h12_eq := (coeff_eq_of_rankOneStarProj_three_eq β h01 h02 h12
    (f (z₁ + z₂)) c₁ (f z₁ + c₂ * f z₂) c₂
    rfl (by rw [smul_add, smul_smul, add_smul]; abel) (hc₁.symm.trans hc₂)).1
  rw [hc₂_eq, one_mul] at h12_eq; exact h12_eq

/-- `inducedScalarMap` is multiplicative on `ℂ`: `f (z₁ * z₂) = f z₁ * f z₂`. -/
theorem inducedScalarMap_mul (z₁ z₂ : ℂ) :
    inducedScalarMap hn hsurj hφ α (z₁ * z₂) =
      inducedScalarMap hn hsurj hφ α z₁ * inducedScalarMap hn hsurj hφ α z₂ := by
  have h01 := fin_zero_ne_one hn
  have h02 := fin_zero_ne_two hn
  have h12 := fin_one_ne_two hn
  let β := rescaledBasis hn hsurj hφ α
  let f := inducedScalarMap hn hsurj hφ α
  obtain ⟨c₁, hc₁⟩ := exists_map_three_single hsurj hφ α h01 h02 h02 (z₁ * z₂) z₁ z₁ rfl
    (map_rankOneStarProj_zero_add_smul_one hn hsurj hφ α (z₁ * z₂))
    (map_rankOneStarProj_eq_rescaledBasis hn hsurj hφ α _)
  obtain ⟨c₂, hc₂⟩ := exists_map_three_comb hsurj hφ α h01 h02 h02 h01 (z₁ * z₂) z₁ z₁ z₂
    (by simp only [smul_add, smul_smul]; abel) rfl
    (map_rankOneStarProj_eq_rescaledBasis hn hsurj hφ α _)
    (map_rankOneStarProj_add_smul_of_ne_zero hn hsurj hφ α
      (Ne.symm h02) (Ne.symm h01) (Ne.symm h12) z₂)
  obtain ⟨c₃, hc₃⟩ := exists_map_three_single hsurj hφ α h01 h02 h01 (z₁ * z₂) z₁ (z₁ * z₂)
    (by abel)
    (map_rankOneStarProj_zero_add_smul hn hsurj hφ α (Ne.symm h02) z₁)
    (map_rankOneStarProj_eq_rescaledBasis hn hsurj hφ α _)
  have hc₂_eq :=
    (coeff_eq_of_rankOneStarProj_three_eq β h01 h02 h12 (c₂ * f z₂) c₂ c₃ (f z₁)
      (by rw [smul_add, smul_smul]; abel) (by abel) (hc₂.symm.trans hc₃)).2
  have h12_eq := (coeff_eq_of_rankOneStarProj_three_eq β h01 h02 h12
    (f (z₁ * z₂)) c₁ (c₂ * f z₂) c₂
    rfl (by rw [smul_add, smul_smul]; abel) (hc₁.symm.trans hc₂)).1
  rw [hc₂_eq] at h12_eq; exact h12_eq
end ScalarMapProps

/-- Bundled ring automorphism `f : ℂ ≃+* ℂ` induced by `φ` and `α` when `3 ≤ n`. -/
@[expose] noncomputable def inducedRingAut {n : ℕ} (hn : 3 ≤ n) {φ : StarProj H → StarProj H}
    (hsurj : Function.Surjective φ) (hφ : IsJointSpectrumShrinking 2 φ)
    (α : OrthonormalBasis (Fin n) ℂ H) : ℂ ≃+* ℂ :=
  { Equiv.ofBijective (inducedScalarMap hn hsurj hφ α) (inducedScalarMap_bijective hn hsurj hφ α)
    with
    map_mul' := inducedScalarMap_mul hn hsurj hφ α
    map_add' := inducedScalarMap_add hn hsurj hφ α }

section CoordinateExpansion
variable {n : ℕ} (hn : 3 ≤ n) {φ : StarProj H → StarProj H} (hsurj : Function.Surjective φ)
  (hφ : IsJointSpectrumShrinking 2 φ) (α : OrthonormalBasis (Fin n) ℂ H)

/-- Coercion of `inducedRingAut` to a function agrees with `inducedScalarMap`. -/
@[simp] theorem inducedRingAut_apply (z : ℂ) :
    inducedRingAut hn hsurj hφ α z = inducedScalarMap hn hsurj hφ α z := rfl

/-- For any two distinct basis indices `i ≠ j` and any scalar `z : ℂ`,
`φ (rankOneStarProj (α i + z • α j)) = rankOneStarProj (β i + f z • β j)`. -/
theorem map_rankOneStarProj_add_smul {i j : Fin n} (hij : i ≠ j) (z : ℂ) :
    φ (rankOneStarProj (α i + z • α j)) =
      rankOneStarProj (rescaledBasis hn hsurj hφ α i +
        inducedRingAut hn hsurj hφ α z • rescaledBasis hn hsurj hφ α j) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let β := rescaledBasis hn hsurj hφ α
  let f := inducedRingAut hn hsurj hφ α
  by_cases hi0 : i = i₀
  · subst hi0; rw [inducedRingAut_apply]
    exact map_rankOneStarProj_zero_add_smul hn hsurj hφ α (Ne.symm hij) z
  · by_cases hj0 : j = i₀
    · rw [hj0]
      by_cases hz : z = 0
      · rw [hz, map_zero, zero_smul, zero_smul, add_zero, add_zero]
        exact map_rankOneStarProj_eq_rescaledBasis hn hsurj hφ α i
      · have hα_eq : α i + z • α i₀ = z • (α i₀ + z⁻¹ • α i) := by
          rw [smul_add, smul_inv_smul₀ hz, add_comm]
        have hfz : f z ≠ 0 := (map_ne_zero f).mpr hz
        rw [hα_eq, rankOneStarProj_smul hz,
          map_rankOneStarProj_zero_add_smul hn hsurj hφ α hi0 z⁻¹,
          ← inducedRingAut_apply, map_inv₀ f,
          ← rankOneStarProj_smul hfz (β i₀ + (f z)⁻¹ • β i), smul_add, smul_inv_smul₀ hfz, add_comm]
    · exact map_rankOneStarProj_add_smul_of_ne_zero hn hsurj hφ α hi0 hj0 hij z

private lemma map_rankOneStarProj_add_sum_of_notMem (p : Fin n) (z : Fin n → ℂ) :
    ∀ (m : ℕ) (s : Finset (Fin n)), s.card = m → p ∉ s →
      φ (rankOneStarProj (α p + ∑ j ∈ s, z j • α j)) =
        rankOneStarProj (rescaledBasis hn hsurj hφ α p +
          ∑ j ∈ s, inducedRingAut hn hsurj hφ α (z j) • rescaledBasis hn hsurj hφ α j)
  | 0, s, hm, _ => by
    rw [Finset.card_eq_zero.mp hm, Finset.sum_empty, Finset.sum_empty, add_zero, add_zero]
    exact map_rankOneStarProj_eq_rescaledBasis hn hsurj hφ α p
  | 1, s, hm, hp => by
    obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hm
    rw [Finset.sum_singleton, Finset.sum_singleton]
    exact map_rankOneStarProj_add_smul hn hsurj hφ α (fun h ↦ hp (by simp [h])) (z q)
  | m + 2, s, hm, hp => by
    let β := rescaledBasis hn hsurj hφ α
    let f := inducedRingAut hn hsurj hφ α
    obtain ⟨q, hqs, r, hrs, hqr⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
    let ξ : H := α p + ∑ j ∈ s, z j • α j
    have hξ_p : α.toBasis.repr ξ p = 1 := by
      change α.toBasis.repr (α.toBasis p + ∑ j ∈ s, z j • α.toBasis j) p = 1
      rw [map_add, Finsupp.add_apply, repr_sum_smul_of_notMem α.toBasis hp]; simp
    have hξ0 : ξ ≠ 0 := ne_zero_of_repr_ne_zero α.toBasis (by rw [hξ_p]; exact one_ne_zero)
    have step : ∀ {x : Fin n}, x ∈ s → ∃ c : ℂ, φ (rankOneStarProj ξ) =
        rankOneStarProj ((β p + ∑ j ∈ s.erase x, f (z j) • β j) + c • β x) := fun {x} hxs ↦ by
      have hcard : (s.erase x).card = m + 1 := by rw [Finset.card_erase_of_mem hxs, hm]; rfl
      have hpx : p ≠ x := fun h ↦ hp (h ▸ hxs)
      have ih := map_rankOneStarProj_add_sum_of_notMem p z (m + 1) (s.erase x) hcard
        (fun h ↦ hp (Finset.mem_of_mem_erase h))
      refine exists_map_rankOneStarProj_eq_add_smul hsurj hφ hξ0 ?_ ?_ ih
        (map_rankOneStarProj_eq_rescaledBasis hn hsurj hφ α x)
      · have hEq : ξ = (1 : ℂ) • (α p + ∑ j ∈ s.erase x, z j • α j) + z x • α x := by
          dsimp only [ξ]; rw [one_smul, ← Finset.add_sum_erase s (fun j ↦ z j • α j) hxs]; abel
        rw [hEq]; exact mem_sup_span_singleton _ _ 1 (z x)
      · refine rankOneStarProj_ne_of_repr_ne_zero α.toBasis (i := p)
          (by rw [hξ_p]; exact one_ne_zero) ?_
        change α.toBasis.repr (α.toBasis x) p = 0; simp [Ne.symm hpx]
    obtain ⟨c₁, hc₁⟩ := step hqs
    obtain ⟨c₂, hc₂⟩ := step hrs
    have hrepr_p : ∀ {x : Fin n} (hxs : x ∈ s) (c : ℂ),
        β.repr ((β p + ∑ j ∈ s.erase x, f (z j) • β j) + c • β x) p = 1 := fun {x} hxs c ↦ by
      rw [map_add, map_add, map_smul, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply,
        repr_sum_smul_of_notMem β (fun h ↦ hp (Finset.mem_of_mem_erase h))]
      simp [show x ≠ p from fun h ↦ hp (h ▸ hxs)]
    have hv12 := eq_of_rankOneStarProj_eq_of_repr_eq β (i₀ := p)
      (hrepr_p hqs c₁) (hrepr_p hrs c₂) (hc₁.symm.trans hc₂)
    have hpq : p ≠ q := fun h ↦ hp (h ▸ hqs)
    have hc₁_eq : c₁ = f (z q) := by
      have hr := congrArg (fun x ↦ β.repr x q) hv12
      have hlhs : β.repr ((β p + ∑ j ∈ s.erase q, f (z j) • β j) + c₁ • β q) q = c₁ := by
        rw [map_add, map_add, map_smul, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply,
          repr_sum_smul_of_notMem β (Finset.notMem_erase q s)]; simp [hpq]
      have hrhs : β.repr ((β p + ∑ j ∈ s.erase r, f (z j) • β j) + c₂ • β r) q = f (z q) := by
        rw [map_add, map_add, map_smul, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply,
          repr_sum_smul_of_mem β (Finset.mem_erase.mpr ⟨hqr, hqs⟩)]; simp [hpq, Ne.symm hqr]
      exact hlhs.symm.trans (hr.trans hrhs)
    rw [hc₁, hc₁_eq]; congr 1
    rw [← Finset.add_sum_erase s (fun j ↦ f (z j) • β j) hqs]; abel

/-- For any permutation `π : Equiv.Perm (Fin n)` and scalars `z : Fin n → ℂ`, `φ` maps
`rankOneStarProj (α (π 0) + ∑ k ≠ 0, z k • α (π k))` to
`rankOneStarProj (β (π 0) + ∑ k ≠ 0, f (z k) • β (π k))`. -/
theorem map_rankOneStarProj_perm_add_sum (π : Equiv.Perm (Fin n)) (z : Fin n → ℂ) :
    φ (rankOneStarProj (α (π ⟨0, by omega⟩) +
        ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, z k • α (π k))) =
      rankOneStarProj (rescaledBasis hn hsurj hφ α (π ⟨0, by omega⟩) +
        ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩,
          inducedRingAut hn hsurj hφ α (z k) • rescaledBasis hn hsurj hφ α (π k)) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let s : Finset (Fin n) := (Finset.univ.erase i₀).map π.toEmbedding
  have hsum_α : ∑ k ∈ Finset.univ.erase i₀, z k • α (π k) = ∑ j ∈ s, z (π.symm j) • α j := by
    rw [Finset.sum_map]; exact Finset.sum_congr rfl fun k _ ↦ by simp
  have hsum_β : ∑ k ∈ Finset.univ.erase i₀,
      inducedRingAut hn hsurj hφ α (z k) • rescaledBasis hn hsurj hφ α (π k) =
      ∑ j ∈ s, inducedRingAut hn hsurj hφ α (z (π.symm j)) • rescaledBasis hn hsurj hφ α j := by
    rw [Finset.sum_map]; exact Finset.sum_congr rfl fun k _ ↦ by simp
  rw [hsum_α, hsum_β]
  exact map_rankOneStarProj_add_sum_of_notMem hn hsurj hφ α (π i₀) (fun j ↦ z (π.symm j))
    s.card s rfl (by simp [s])

/-- For any family of scalars `z : Fin n → ℂ` not all zero,
`φ (rankOneStarProj (∑ i, z i • α i)) = rankOneStarProj (∑ i, f (z i) • β i)`. -/
theorem map_rankOneStarProj_sum {z : Fin n → ℂ} (hz : ∃ i, z i ≠ 0) :
    φ (rankOneStarProj (∑ i, z i • α i)) =
      rankOneStarProj (∑ i,
        inducedRingAut hn hsurj hφ α (z i) • rescaledBasis hn hsurj hφ α i) := by
  let β := rescaledBasis hn hsurj hφ α
  let f := inducedRingAut hn hsurj hφ α
  obtain ⟨p, hp0⟩ := hz
  have hf_ne0 : f (z p) ≠ 0 := (map_ne_zero f).mpr hp0
  have hβ_split : ∑ i, f (z i) • β i =
      f (z p) • (β p + ∑ j ∈ Finset.univ.erase p, f ((z p)⁻¹ * z j) • β j) := by
    simpa only [map_mul, map_inv₀] using sum_smul_eq_smul_add_erase β (fun i ↦ f (z i)) hf_ne0
  rw [sum_smul_eq_smul_add_erase α z hp0, rankOneStarProj_smul hp0,
    hβ_split, rankOneStarProj_smul hf_ne0]
  exact map_rankOneStarProj_add_sum_of_notMem hn hsurj hφ α p (fun j ↦ (z p)⁻¹ * z j)
    (Finset.univ.erase p).card (Finset.univ.erase p) rfl (Finset.notMem_erase p _)

private lemma eq_inducedProjMap_of_projRank_eq_one {P : StarProj H} (hP : P.1.projRank = 1) :
    φ P = inducedProjMap α (rescaledBasis hn hsurj hφ α) (inducedRingAut hn hsurj hφ α) P := by
  obtain ⟨v, hv0, hvP⟩ := P.2.projRank_eq_one_iff.mp hP
  have hPv : P = rankOneStarProj v := starProj_ext hvP
  have hv_sum : v = ∑ i, (α.toBasis.repr v i) • α i := by
    simpa only [OrthonormalBasis.coe_toBasis] using (α.toBasis.sum_repr v).symm
  have hz : ∃ i, α.toBasis.repr v i ≠ 0 := by
    by_contra hnot; push Not at hnot; exact hv0 (by rw [hv_sum]; simp [hnot])
  rw [hPv, inducedProjMap_rankOneStarProj, hv_sum, semilinearBasisEquiv_sum,
    map_rankOneStarProj_sum hn hsurj hφ α hz]

/-- Given any orthonormal basis `α : OrthonormalBasis (Fin n) ℂ H` with `3 ≤ n`, every surjective
pairwise joint-spectrum shrinking map `φ` coincides globally on `StarProj H` with
`inducedProjMap α (rescaledBasis hn hsurj hφ α) (inducedRingAut hn hsurj hφ α)`. -/
theorem eq_inducedProjMap_rescaledBasis (P : StarProj H) :
    φ P = inducedProjMap α (rescaledBasis hn hsurj hφ α) (inducedRingAut hn hsurj hφ α) P := by
  obtain ⟨Qraw, hQproj, hQrank, hQorth, hPsum⟩ := P.2.exists_sum_rankOneProj
  let Q : Fin P.1.projRank → StarProj H := fun i ↦ ⟨Qraw i, hQproj i⟩
  have hP_sup : P = projISupS Q := starProj_ext <|
    hPsum.trans (IsStarProjection.projISup_eq_sum_of_pairwise_mul_eq_zero hQproj hQorth).symm
  have hQ_eq : (fun i ↦ φ (Q i)) =
      fun i ↦ inducedProjMap α (rescaledBasis hn hsurj hφ α) (inducedRingAut hn hsurj hφ α)
        (Q i) :=
    funext fun i ↦ eq_inducedProjMap_of_projRank_eq_one hn hsurj hφ α (hQrank i)
  rw [hP_sup, map_projISupS_of_isJointSpectrumShrinking hsurj hφ Q, hQ_eq,
    ← inducedProjMap_projISupS]
end CoordinateExpansion

end SemilinearConstruction

/-! ### Part 5: Main characterization theorem -/

section MainCharacterization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

/-- When `3 ≤ Module.finrank ℂ H`, every surjective map `φ : StarProj H → StarProj H` shrinking
pairwise joint spectra is of the form `inducedProjMap α β f` for an orthonormal basis `α`, a basis
`β`, and a ring automorphism `f : ℂ ≃+* ℂ`. -/
theorem exists_semilinear_basis_data_of_isJointSpectrumShrinking (hn : 3 ≤ Module.finrank ℂ H)
    {φ : StarProj H → StarProj H} (hsurj : Function.Surjective φ)
    (hφ : IsJointSpectrumShrinking 2 φ) :
    ∃ (α : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H)
      (β : Module.Basis (Fin (Module.finrank ℂ H)) ℂ H) (f : ℂ ≃+* ℂ),
      ∀ P : StarProj H, φ P = inducedProjMap α β f P :=
  let α := stdOrthonormalBasis ℂ H
  ⟨α, rescaledBasis hn hsurj hφ α, inducedRingAut hn hsurj hφ α,
    eq_inducedProjMap_rescaledBasis hn hsurj hφ α⟩

/-- When `3 ≤ Module.finrank ℂ H`, every surjective map `φ : StarProj H → StarProj H` preserving
pairwise joint spectra is of the form `inducedProjMap α β f` for an orthonormal basis `α`, a basis
`β`, and a ring automorphism `f : ℂ ≃+* ℂ`. -/
theorem exists_semilinear_basis_data_of_isJointSpectrumPreserving_two (hn : 3 ≤ Module.finrank ℂ H)
    {φ : StarProj H → StarProj H} (hsurj : Function.Surjective φ)
    (hφ : IsJointSpectrumPreserving 2 φ) :
    ∃ (α : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H)
      (β : Module.Basis (Fin (Module.finrank ℂ H)) ℂ H) (f : ℂ ≃+* ℂ),
      ∀ P : StarProj H, φ P = inducedProjMap α β f P :=
  exists_semilinear_basis_data_of_isJointSpectrumShrinking hn hsurj hφ.isJointSpectrumShrinking

/-- Main characterization of surjective pairwise joint-spectrum shrinking maps on orthogonal
projections of a finite-dimensional complex Hilbert space of dimension `3 ≤ Module.finrank ℂ H`:
pairwise joint-spectrum shrinking, pairwise joint-spectrum preservation, and representation of
ranges via `semilinearBasisEquiv α β f` for an orthonormal basis `α`, a basis `β`, and a ring
automorphism `f : ℂ ≃+* ℂ` are equivalent. -/
theorem tfae_of_surjective_finrank_ge_three (hn : 3 ≤ Module.finrank ℂ H)
    {φ : StarProj H → StarProj H} (hsurj : Function.Surjective φ) :
    [ IsJointSpectrumShrinking 2 φ,
      IsJointSpectrumPreserving 2 φ,
      ∃ (α : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H)
        (β : Module.Basis (Fin (Module.finrank ℂ H)) ℂ H) (f : ℂ ≃+* ℂ),
        ∀ P : StarProj H,
          ((φ P).1.projRange : Set H) =
            {y : H | ∃ ξ : H, semilinearBasisEquiv α β f (P.1 ξ) = y} ].TFAE := by
  tfae_have 1 → 2 := isJointSpectrumPreserving_two_of_isJointSpectrumShrinking hsurj
  tfae_have 2 → 3 := fun h ↦ by
    obtain ⟨α, β, f, hφ⟩ :=
      exists_semilinear_basis_data_of_isJointSpectrumPreserving_two hn hsurj h
    exact ⟨α, β, f, fun P ↦ (eq_inducedProjMap_iff α β f P (φ P)).mp (hφ P)⟩
  tfae_have 3 → 1 := by
    rintro ⟨α, β, f, hrange⟩
    have hφ_eq : φ = inducedProjMap α β f :=
      funext fun P ↦ (eq_inducedProjMap_iff α β f P (φ P)).mpr (hrange P)
    rw [hφ_eq]; exact (isJointSpectrumPreserving_two_inducedProjMap α β f).isJointSpectrumShrinking
  tfae_finish

/-- Operator-level `TFAE` characterization of surjective pairwise joint-spectrum shrinking maps via
`inducedProjMap α β f` when `3 ≤ Module.finrank ℂ H`. -/
theorem tfae_inducedProjMap_of_surjective_finrank_ge_three (hn : 3 ≤ Module.finrank ℂ H)
    {φ : StarProj H → StarProj H} (hsurj : Function.Surjective φ) :
    [ IsJointSpectrumShrinking 2 φ,
      IsJointSpectrumPreserving 2 φ,
      ∃ (α : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H)
        (β : Module.Basis (Fin (Module.finrank ℂ H)) ℂ H) (f : ℂ ≃+* ℂ),
        ∀ P : StarProj H, φ P = inducedProjMap α β f P ].TFAE := by
  tfae_have 1 → 2 := isJointSpectrumPreserving_two_of_isJointSpectrumShrinking hsurj
  tfae_have 2 → 3 := exists_semilinear_basis_data_of_isJointSpectrumPreserving_two hn hsurj
  tfae_have 3 → 1 := by
    rintro ⟨α, β, f, hφ⟩
    rw [funext hφ]
    exact (isJointSpectrumPreserving_two_inducedProjMap α β f).isJointSpectrumShrinking
  tfae_finish

/-- When `3 ≤ Module.finrank ℂ H`, a surjective map `φ : StarProj H → StarProj H` shrinks pairwise
joint spectra if and only if `φ = inducedProjMap α β f` for some `(α, β, f)`. -/
theorem isJointSpectrumShrinking_two_iff_exists_inducedProjMap (hn : 3 ≤ Module.finrank ℂ H)
    {φ : StarProj H → StarProj H} (hsurj : Function.Surjective φ) :
    IsJointSpectrumShrinking 2 φ ↔
      ∃ (α : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H)
        (β : Module.Basis (Fin (Module.finrank ℂ H)) ℂ H) (f : ℂ ≃+* ℂ),
        ∀ P : StarProj H, φ P = inducedProjMap α β f P :=
  ⟨exists_semilinear_basis_data_of_isJointSpectrumShrinking hn hsurj,
    fun ⟨α, β, f, hφ⟩ ↦
      funext hφ ▸ (isJointSpectrumPreserving_two_inducedProjMap α β f).isJointSpectrumShrinking⟩

/-- When `3 ≤ Module.finrank ℂ H`, a surjective map `φ : StarProj H → StarProj H` preserves
pairwise joint spectra if and only if `φ = inducedProjMap α β f` for some `(α, β, f)`. -/
theorem isJointSpectrumPreserving_two_iff_exists_inducedProjMap (hn : 3 ≤ Module.finrank ℂ H)
    {φ : StarProj H → StarProj H} (hsurj : Function.Surjective φ) :
    IsJointSpectrumPreserving 2 φ ↔
      ∃ (α : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H)
        (β : Module.Basis (Fin (Module.finrank ℂ H)) ℂ H) (f : ℂ ≃+* ℂ),
        ∀ P : StarProj H, φ P = inducedProjMap α β f P :=
  ⟨exists_semilinear_basis_data_of_isJointSpectrumPreserving_two hn hsurj,
    fun ⟨α, β, f, hφ⟩ ↦ funext hφ ▸ isJointSpectrumPreserving_two_inducedProjMap α β f⟩

end MainCharacterization

end Papers.arxiv_2212_12895
