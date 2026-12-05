module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehui Liang, Sergei Treil, "A Dynamical
   System Approach to the Inverse Spectral Problem for Hankel Operators: A Model Case",
   arXiv:2203.10650 (v1), https://arxiv.org/abs/2203.10650. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2203_10650.AbstractInverseProblem
public import TauCeti.Algebra.Module.LinearMap.FiniteRank

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Papers.arxiv_2203_10650.AsymptoticStability
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# The Finite-Rank Inverse Spectral Problem for Self-Adjoint Hankel Operators

Inverse spectral theorem and non-trivial kernel property for finite-rank self-adjoint Hankel
operators on $\ell^2(\mathbb{N}, \mathbb{C})$ from finite intertwining eigenvalue sequences
$(\lambda_n)_{n=0}^{N-1}$ and $(\mu_n)_{n=0}^{N-1}$, following Section 1 of Zhehui Liang and Sergei
Treil (`arXiv:2203.10650v1`), proved under standard Lean axioms.

## Main declarations

* `IsFiniteIntertwiningPair`, `HasFiniteNonzeroEigenvalues`, `HasSimpleFiniteNonzeroEigenvalues`.
* `finiteBorgWeight`, `finiteBorgWeight_pos`, `prod_sub_sq_div_eq_one_sub_sum_finiteBorgWeight`,
  `exists_finiteBorgModel`, `areTriplesUnitarilyEquivalent_of_finiteDimensional`.
* `existsUnique_finiteRank_hankel_of_isFiniteIntertwiningPair`, `ker_ne_bot_of_finiteRank_hankel`,
  `existsUnique_finiteRank_hankel_example_zero_mu`,
  `existsUnique_finiteRank_hankel_example_nonzero_mu`.

## Source correspondence

* Section 1, Remark 1.2 (lines 273–288 of `main.tex`) and : all results.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2203_10650
open ContinuousLinearMap Polynomial
open scoped ComplexOrder InnerProduct InnerProductSpace Topology lp

/-! ### Finite intertwining pairs and finite nonzero eigenvalue predicates -/

/-- Finite sequences `(lam k)_{k : Fin N}` and `(μ k)_{k : Fin N}` form a *finite intertwining pair*
if `|lam 0| > |μ 0| > |lam 1| > ⋯ > |lam (N - 1)| > |μ (N - 1)| ≥ 0`. -/
def IsFiniteIntertwiningPair {N : ℕ} (lam μ : Fin N → ℝ) : Prop :=
  (∀ k : Fin N, |μ k| < |lam k|) ∧
    ∀ (k : ℕ) (hk : k + 1 < N), |lam ⟨k + 1, hk⟩| < |μ ⟨k, Nat.lt_of_succ_lt hk⟩|
theorem isFiniteIntertwiningPair_def {N : ℕ} (lam μ : Fin N → ℝ) :
    IsFiniteIntertwiningPair lam μ = ((∀ k : Fin N, |μ k| < |lam k|) ∧
      ∀ (k : ℕ) (hk : k + 1 < N), |lam ⟨k + 1, hk⟩| < |μ ⟨k, Nat.lt_of_succ_lt hk⟩|) := by rfl
@[simp, grind =] theorem isFiniteIntertwiningPair_iff {N : ℕ} {lam μ : Fin N → ℝ} :
    IsFiniteIntertwiningPair lam μ ↔ (∀ k : Fin N, |μ k| < |lam k|) ∧
      ∀ (k : ℕ) (hk : k + 1 < N), |lam ⟨k + 1, hk⟩| < |μ ⟨k, Nat.lt_of_succ_lt hk⟩| := by rfl

private lemma strictAnti_fin_of_lt_succ {N : ℕ} {f : Fin N → ℝ}
    (h : ∀ (k : ℕ) (hk : k + 1 < N), f ⟨k + 1, hk⟩ < f ⟨k, Nat.lt_of_succ_lt hk⟩) :
    StrictAnti f := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hab; change a < b at hab; induction b with
  | zero => omega
  | succ b ih =>
    exact (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hab)).elim
      (fun heq ↦ by subst heq; exact h a hb)
      fun hlt ↦ (h b hb).trans (ih (Nat.lt_of_succ_lt hb) hlt)

namespace IsFiniteIntertwiningPair
variable {N : ℕ} {lam μ : Fin N → ℝ}
theorem abs_mu_lt_abs_lam (h : IsFiniteIntertwiningPair lam μ) (k : Fin N) :
    |μ k| < |lam k| := h.1 k
theorem abs_lam_succ_lt_abs_mu (h : IsFiniteIntertwiningPair lam μ) {k : ℕ} (hk : k + 1 < N) :
    |lam ⟨k + 1, hk⟩| < |μ ⟨k, Nat.lt_of_succ_lt hk⟩| := h.2 k hk
theorem abs_lam_pos (h : IsFiniteIntertwiningPair lam μ) (k : Fin N) : 0 < |lam k| :=
  (abs_nonneg (μ k)).trans_lt (h.abs_mu_lt_abs_lam k)
theorem lam_ne_zero (h : IsFiniteIntertwiningPair lam μ) (k : Fin N) : lam k ≠ 0 :=
  abs_pos.mp (h.abs_lam_pos k)
theorem sq_lam_pos (h : IsFiniteIntertwiningPair lam μ) (k : Fin N) : 0 < lam k ^ 2 :=
  sq_pos_of_ne_zero (h.lam_ne_zero k)
theorem mu_ne_zero_of_lt_pred (h : IsFiniteIntertwiningPair lam μ) {k : Fin N}
    (hk : (k : ℕ) < N - 1) : μ k ≠ 0 :=
  have hk' : (k : ℕ) + 1 < N := by omega
  abs_pos.mp ((h.abs_lam_pos ⟨(k : ℕ) + 1, hk'⟩).trans (h.abs_lam_succ_lt_abs_mu hk'))
theorem sq_mu_lt_sq_lam (h : IsFiniteIntertwiningPair lam μ) (k : Fin N) : μ k ^ 2 < lam k ^ 2 :=
  sq_lt_sq.mpr (h.abs_mu_lt_abs_lam k)
theorem sq_lam_succ_lt_sq_mu (h : IsFiniteIntertwiningPair lam μ) {k : ℕ} (hk : k + 1 < N) :
    lam ⟨k + 1, hk⟩ ^ 2 < μ ⟨k, Nat.lt_of_succ_lt hk⟩ ^ 2 :=
  sq_lt_sq.mpr (h.abs_lam_succ_lt_abs_mu hk)
theorem strictAnti_abs_lam (h : IsFiniteIntertwiningPair lam μ) :
    StrictAnti (fun k : Fin N ↦ |lam k|) := strictAnti_fin_of_lt_succ fun i hi ↦
  (h.abs_lam_succ_lt_abs_mu hi).trans (h.abs_mu_lt_abs_lam ⟨i, Nat.lt_of_succ_lt hi⟩)
theorem strictAnti_abs_mu (h : IsFiniteIntertwiningPair lam μ) :
    StrictAnti (fun k : Fin N ↦ |μ k|) := strictAnti_fin_of_lt_succ fun i hi ↦
  (h.abs_mu_lt_abs_lam ⟨i + 1, hi⟩).trans (h.abs_lam_succ_lt_abs_mu hi)
theorem strictAnti_sq_lam (h : IsFiniteIntertwiningPair lam μ) :
    StrictAnti (fun k : Fin N ↦ lam k ^ 2) := fun _ _ hij ↦ sq_lt_sq.mpr (h.strictAnti_abs_lam hij)
theorem strictAnti_sq_mu (h : IsFiniteIntertwiningPair lam μ) :
    StrictAnti (fun k : Fin N ↦ μ k ^ 2) := fun _ _ hij ↦ sq_lt_sq.mpr (h.strictAnti_abs_mu hij)
theorem abs_lam_ne_abs_mu (h : IsFiniteIntertwiningPair lam μ) (j k : Fin N) : |lam j| ≠ |μ k| := by
  by_cases hjk : j ≤ k
  · exact ((h.abs_mu_lt_abs_lam k).trans_le (h.strictAnti_abs_lam.antitone hjk)).ne'
  · have hlt : (k : ℕ) < (j : ℕ) := Fin.not_le.mp hjk
    have hk' : (k : ℕ) + 1 < N := (Nat.succ_le_of_lt hlt).trans_lt j.2
    exact ((h.strictAnti_abs_lam.antitone (Fin.le_def.mpr (Nat.succ_le_of_lt hlt) :
      (⟨(k : ℕ) + 1, hk'⟩ : Fin N) ≤ j)).trans_lt (h.abs_lam_succ_lt_abs_mu hk')).ne
theorem sq_lam_ne_sq_mu (h : IsFiniteIntertwiningPair lam μ) (j k : Fin N) : lam j ^ 2 ≠ μ k ^ 2 :=
  (lt_or_gt_of_ne (h.abs_lam_ne_abs_mu j k)).elim (fun hlt ↦ (sq_lt_sq.mpr hlt).ne)
    fun hgt ↦ (sq_lt_sq.mpr hgt).ne'
theorem injective_lam (h : IsFiniteIntertwiningPair lam μ) : Function.Injective lam :=
  fun _ _ hij ↦ h.strictAnti_abs_lam.injective (congrArg abs hij)
theorem injective_mu (h : IsFiniteIntertwiningPair lam μ) : Function.Injective μ :=
  fun _ _ hij ↦ h.strictAnti_abs_mu.injective (congrArg abs hij)
end IsFiniteIntertwiningPair

section FiniteEigenvalues
variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- The nonzero eigenvalues of `T : H →L[ℂ] H` coincide with the nonzero entries of `ν`. -/
def HasFiniteNonzeroEigenvalues {N : ℕ} (T : H →L[ℂ] H) (ν : Fin N → ℝ) : Prop :=
  ∀ z : ℂ, z ≠ 0 →
    (Module.End.HasEigenvalue (T : Module.End ℂ H) z ↔ ∃ k : Fin N, ν k ≠ 0 ∧ z = (ν k : ℂ))
theorem hasFiniteNonzeroEigenvalues_def {N : ℕ} (T : H →L[ℂ] H) (ν : Fin N → ℝ) :
    HasFiniteNonzeroEigenvalues T ν = ∀ z : ℂ, z ≠ 0 →
      (Module.End.HasEigenvalue (T : Module.End ℂ H) z ↔
        ∃ k : Fin N, ν k ≠ 0 ∧ z = (ν k : ℂ)) := by rfl
@[simp, grind =] theorem hasFiniteNonzeroEigenvalues_iff {N : ℕ} {T : H →L[ℂ] H} {ν : Fin N → ℝ} :
    HasFiniteNonzeroEigenvalues T ν ↔ ∀ z : ℂ, z ≠ 0 →
      (Module.End.HasEigenvalue (T : Module.End ℂ H) z ↔
        ∃ k : Fin N, ν k ≠ 0 ∧ z = (ν k : ℂ)) := by rfl

/-- The nonzero eigenvalues of `T : H →L[ℂ] H` are *simple* and coincide with the nonzero entries
of `(ν k)_{k : Fin N}`. -/
def HasSimpleFiniteNonzeroEigenvalues {N : ℕ} (T : H →L[ℂ] H) (ν : Fin N → ℝ) : Prop :=
  HasFiniteNonzeroEigenvalues T ν ∧ ∀ z : ℂ, z ≠ 0 →
    Module.End.HasEigenvalue (T : Module.End ℂ H) z →
      Module.finrank ℂ (Module.End.eigenspace (T : Module.End ℂ H) z) = 1
theorem hasSimpleFiniteNonzeroEigenvalues_def {N : ℕ} (T : H →L[ℂ] H) (ν : Fin N → ℝ) :
    HasSimpleFiniteNonzeroEigenvalues T ν = (HasFiniteNonzeroEigenvalues T ν ∧ ∀ z : ℂ, z ≠ 0 →
      Module.End.HasEigenvalue (T : Module.End ℂ H) z →
        Module.finrank ℂ (Module.End.eigenspace (T : Module.End ℂ H) z) = 1) := by rfl
@[simp, grind =] theorem hasSimpleFiniteNonzeroEigenvalues_iff
    {N : ℕ} {T : H →L[ℂ] H} {ν : Fin N → ℝ} :
    HasSimpleFiniteNonzeroEigenvalues T ν ↔ HasFiniteNonzeroEigenvalues T ν ∧ ∀ z : ℂ, z ≠ 0 →
      Module.End.HasEigenvalue (T : Module.End ℂ H) z →
        Module.finrank ℂ (Module.End.eigenspace (T : Module.End ℂ H) z) = 1 := by rfl
theorem HasSimpleFiniteNonzeroEigenvalues.hasFiniteNonzeroEigenvalues
    {N : ℕ} {T : H →L[ℂ] H} {ν : Fin N → ℝ} (h : HasSimpleFiniteNonzeroEigenvalues T ν) :
    HasFiniteNonzeroEigenvalues T ν := h.1
theorem HasSimpleFiniteNonzeroEigenvalues.finrank_eigenspace_eq_one
    {N : ℕ} {T : H →L[ℂ] H} {ν : Fin N → ℝ} (h : HasSimpleFiniteNonzeroEigenvalues T ν) {z : ℂ}
    (hz : z ≠ 0) (heig : Module.End.HasEigenvalue (T : Module.End ℂ H) z) :
    Module.finrank ℂ (Module.End.eigenspace (T : Module.End ℂ H) z) = 1 := h.2 z hz heig

private lemma hasEigenvalue_iff_of_equiv {S : Module.End ℂ H} {S' : Module.End ℂ H'} {z : ℂ}
    (e : S.eigenspace z ≃ₗ[ℂ] S'.eigenspace z) : S'.HasEigenvalue z ↔ S.HasEigenvalue z := by
  rw [Module.End.hasEigenvalue_iff, Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff,
    Submodule.ne_bot_iff]
  exact ⟨fun ⟨y, hy, hy0⟩ ↦ ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2, fun h0 ↦ hy0 <|
      congrArg Subtype.val (e.symm.injective ((Subtype.ext h0).trans (map_zero e.symm).symm))⟩,
    fun ⟨x, hx, hx0⟩ ↦ ⟨(e ⟨x, hx⟩).1, (e ⟨x, hx⟩).2, fun h0 ↦ hx0 <|
      congrArg Subtype.val (e.injective ((Subtype.ext h0).trans (map_zero e).symm))⟩⟩
private def eigenspaceLeftInvConjEquiv {A : H →L[ℂ] H'} {B : H' →L[ℂ] H} (S : H →L[ℂ] H)
    (hBA : ∀ u : H, B (A u) = u) {z : ℂ} (hz : z ≠ 0) :
    Module.End.eigenspace (S : Module.End ℂ H) z ≃ₗ[ℂ]
      Module.End.eigenspace ((A ∘L S ∘L B) : Module.End ℂ H') z :=
  LinearEquiv.ofLinearMap
    { toFun := fun u ↦ ⟨A u.1, Module.End.mem_eigenspace_iff.mpr <| by
        change A (S (B (A u.1))) = z • A u.1; rw [hBA u.1, ← map_smul A z u.1]
        exact congrArg A (Module.End.mem_eigenspace_iff.mp u.2)⟩
      map_add' := fun u v ↦ Subtype.ext (map_add A u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smul A c u.1) }
    { toFun := fun x ↦ ⟨B x.1, Module.End.mem_eigenspace_iff.mpr <| by
        have hx : A (S (B x.1)) = z • x.1 := Module.End.mem_eigenspace_iff.mp x.2
        simpa [hBA, map_smul] using congrArg B hx⟩
      map_add' := fun x y ↦ Subtype.ext (map_add B x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul B c x.1) }
    (LinearMap.ext fun x ↦ Subtype.ext <| by
      have hx : A (S (B x.1)) = z • x.1 := Module.End.mem_eigenspace_iff.mp x.2
      have hB : S (B x.1) = z • B x.1 := by simpa [hBA, map_smul] using congrArg B hx
      have hz_eq : z • A (B x.1) = z • x.1 := by rw [← map_smul A, ← hB, hx]
      exact (inv_smul_smul₀ hz _).symm.trans
        ((congrArg (z⁻¹ • ·) hz_eq).trans (inv_smul_smul₀ hz _)))
    (LinearMap.ext fun u ↦ Subtype.ext (hBA u.1))
private lemma hasFiniteNonzeroEigenvalues_leftInv_conj_iff {A : H →L[ℂ] H'} {B : H' →L[ℂ] H}
    {S : H →L[ℂ] H} (hBA : ∀ u : H, B (A u) = u) {N : ℕ} {ν : Fin N → ℝ} :
    HasFiniteNonzeroEigenvalues (A ∘L S ∘L B) ν ↔ HasFiniteNonzeroEigenvalues S ν :=
  forall_congr' fun _ ↦ imp_congr_right fun hz ↦
    iff_congr (hasEigenvalue_iff_of_equiv (eigenspaceLeftInvConjEquiv S hBA hz)) Iff.rfl
private lemma hasSimpleFiniteNonzeroEigenvalues_leftInv_conj_iff {A : H →L[ℂ] H'}
    {B : H' →L[ℂ] H} {S : H →L[ℂ] H} (hBA : ∀ u : H, B (A u) = u) {N : ℕ} {ν : Fin N → ℝ} :
    HasSimpleFiniteNonzeroEigenvalues (A ∘L S ∘L B) ν ↔ HasSimpleFiniteNonzeroEigenvalues S ν := by
  rw [hasSimpleFiniteNonzeroEigenvalues_iff, hasSimpleFiniteNonzeroEigenvalues_iff]
  refine and_congr (hasFiniteNonzeroEigenvalues_leftInv_conj_iff hBA)
    (forall_congr' fun z ↦ imp_congr_right fun hz ↦ ?_)
  let e := eigenspaceLeftInvConjEquiv S hBA hz
  exact imp_congr (hasEigenvalue_iff_of_equiv e) (by rw [e.finrank_eq])

/-- Having finite nonzero eigenvalues `ν` is invariant under unitary conjugation. -/
theorem hasFiniteNonzeroEigenvalues_conj_iff {N : ℕ} {T : H →L[ℂ] H} {ν : Fin N → ℝ}
    (U : H ≃ₗᵢ[ℂ] H') :
    HasFiniteNonzeroEigenvalues ((U : H →L[ℂ] H') ∘L T ∘L (U.symm : H' →L[ℂ] H)) ν ↔
      HasFiniteNonzeroEigenvalues T ν :=
  hasFiniteNonzeroEigenvalues_leftInv_conj_iff U.symm_apply_apply

/-- Having simple finite nonzero eigenvalues `ν` is invariant under unitary conjugation. -/
theorem hasSimpleFiniteNonzeroEigenvalues_conj_iff {N : ℕ} {T : H →L[ℂ] H} {ν : Fin N → ℝ}
    (U : H ≃ₗᵢ[ℂ] H') :
    HasSimpleFiniteNonzeroEigenvalues ((U : H →L[ℂ] H') ∘L T ∘L (U.symm : H' →L[ℂ] H)) ν ↔
      HasSimpleFiniteNonzeroEigenvalues T ν :=
  hasSimpleFiniteNonzeroEigenvalues_leftInv_conj_iff U.symm_apply_apply

private lemma adjoint_subtypeL_apply_coe [CompleteSpace H] (K : Submodule ℂ H) [CompleteSpace K]
    (u : K) : (K.subtypeL†) (u : H) = u := ext_inner_right ℂ fun _ ↦ by rw [adjoint_inner_left]; rfl
private lemma eq_subtypeL_conj_of_ker_orthogonal [CompleteSpace H] {T : H →L[ℂ] H}
    {K : Submodule ℂ H} [CompleteSpace K] (hinv : ∀ x ∈ K, T x ∈ K)
    (hker : ∀ x : H, T (Kᗮ.starProjection x) = 0) :
    T = K.subtypeL ∘L T.restrict hinv ∘L K.subtypeL† := ContinuousLinearMap.ext fun x ↦ by
  have hsum := (Submodule.starProjection_add_starProjection_orthogonal (K := K) x).symm
  have hproj : K.starProjection x = ((K.subtypeL†) x : H) := by rw [K.adjoint_subtypeL]; rfl
  calc T x = T (K.starProjection x) + T (Kᗮ.starProjection x) := by rw [← map_add, ← hsum]
    _ = _ := by rw [hker x, add_zero, hproj]; rfl
private lemma orth_ker_starProj_mem_ker [CompleteSpace H] (T : H →L[ℂ] H) (x : H) :
    (LinearMap.ker (T : H →ₗ[ℂ] H))ᗮᗮ.starProjection x ∈ LinearMap.ker (T : H →ₗ[ℂ] H) := by
  let N := LinearMap.ker (T : H →ₗ[ℂ] H); let : CompleteSpace N := T.isClosed_ker.completeSpace_coe
  exact (SetLike.ext_iff.mp N.orthogonal_orthogonal _).mp (Nᗮᗮ.orthogonalProjectionOnto x).2
private lemma eq_subtypeL_conj_orth_ker [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    let K := (LinearMap.ker (T : H →ₗ[ℂ] H))ᗮ
    let : CompleteSpace K := Submodule.instOrthogonalCompleteSpace _
    T = K.subtypeL ∘L T.restrict (fun x _ ↦ apply_mem_orthogonal_ker_of_isSelfAdjoint hT x) ∘L
      K.subtypeL† :=
  eq_subtypeL_conj_of_ker_orthogonal _ (orth_ker_starProj_mem_ker T)

/-- Equivalence of `HasFiniteNonzeroEigenvalues` with the restriction of self-adjoint `T` to
`(ker T)ᗮ`. -/
theorem hasFiniteNonzeroEigenvalues_restrict_orthogonal_ker_iff [CompleteSpace H] {N : ℕ}
    {T : H →L[ℂ] H} {ν : Fin N → ℝ} (hT : IsSelfAdjoint T) :
    HasFiniteNonzeroEigenvalues
      (T.restrict (fun x _ ↦ apply_mem_orthogonal_ker_of_isSelfAdjoint hT x)) ν ↔
      HasFiniteNonzeroEigenvalues T ν := by
  let K := (LinearMap.ker (T : H →ₗ[ℂ] H))ᗮ
  let : CompleteSpace K := Submodule.instOrthogonalCompleteSpace _
  conv_rhs => rw [eq_subtypeL_conj_orth_ker hT]
  exact (hasFiniteNonzeroEigenvalues_leftInv_conj_iff (adjoint_subtypeL_apply_coe K)).symm

/-- Equivalence of `HasSimpleFiniteNonzeroEigenvalues` with the restriction of self-adjoint `T` to
`(ker T)ᗮ`. -/
theorem hasSimpleFiniteNonzeroEigenvalues_restrict_orthogonal_ker_iff [CompleteSpace H] {N : ℕ}
    {T : H →L[ℂ] H} {ν : Fin N → ℝ} (hT : IsSelfAdjoint T) :
    HasSimpleFiniteNonzeroEigenvalues
      (T.restrict (fun x _ ↦ apply_mem_orthogonal_ker_of_isSelfAdjoint hT x)) ν ↔
      HasSimpleFiniteNonzeroEigenvalues T ν := by
  let K := (LinearMap.ker (T : H →ₗ[ℂ] H))ᗮ
  let : CompleteSpace K := Submodule.instOrthogonalCompleteSpace _
  conv_rhs => rw [eq_subtypeL_conj_orth_ker hT]
  exact (hasSimpleFiniteNonzeroEigenvalues_leftInv_conj_iff (adjoint_subtypeL_apply_coe K)).symm
end FiniteEigenvalues

/-! ### Finite Borg weights, partial fractions, and finite-rank Borg uniqueness -/

/-- The `n`-th finite Borg residue weight
`(lam n ^ 2 - μ n ^ 2) * ∏ k ≠ n, ((lam n ^ 2 - μ k ^ 2) / (lam n ^ 2 - lam k ^ 2))`. -/
def finiteBorgWeight {N : ℕ} (lam μ : Fin N → ℝ) (n : Fin N) : ℝ :=
  (lam n ^ 2 - μ n ^ 2) *
    ∏ k ∈ Finset.univ.erase n, ((lam n ^ 2 - μ k ^ 2) / (lam n ^ 2 - lam k ^ 2))
theorem finiteBorgWeight_def {N : ℕ} (lam μ : Fin N → ℝ) (n : Fin N) :
    finiteBorgWeight lam μ n = (lam n ^ 2 - μ n ^ 2) *
      ∏ k ∈ Finset.univ.erase n, ((lam n ^ 2 - μ k ^ 2) / (lam n ^ 2 - lam k ^ 2)) := by rfl
@[simp, grind =] theorem finiteBorgWeight_fin_one (lam μ : Fin 1 → ℝ) (n : Fin 1) :
    finiteBorgWeight lam μ n = lam n ^ 2 - μ n ^ 2 := by
  rw [finiteBorgWeight_def]; fin_cases n; simp

/-- For any finite intertwining pair `(lam, μ)`, every `finiteBorgWeight lam μ n` is positive. -/
theorem finiteBorgWeight_pos {N : ℕ} {lam μ : Fin N → ℝ} (h : IsFiniteIntertwiningPair lam μ)
    (n : Fin N) : 0 < finiteBorgWeight lam μ n := by
  rw [finiteBorgWeight_def]
  refine mul_pos (sub_pos.mpr (h.sq_mu_lt_sq_lam n)) (Finset.prod_pos fun k hk ↦ ?_)
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with hlt | hgt
  · have hlt' : (k : ℕ) < (n : ℕ) := Fin.lt_def.mp hlt
    have hk' : (k : ℕ) + 1 < N := (Nat.succ_le_of_lt hlt').trans_lt n.2
    have hle := h.strictAnti_sq_lam.antitone (Fin.le_def.mpr (Nat.succ_le_of_lt hlt') :
      (⟨(k : ℕ) + 1, hk'⟩ : Fin N) ≤ n)
    exact div_pos_of_neg_of_neg (by linarith [h.sq_lam_succ_lt_sq_mu hk'])
      (by linarith [h.strictAnti_sq_lam hlt])
  · exact div_pos (by linarith [h.sq_mu_lt_sq_lam k, h.strictAnti_sq_lam hgt])
      (sub_pos.mpr (h.strictAnti_sq_lam hgt))

section PolynomialPartialFractions
private def borgNumeratorPoly {N : ℕ} (a w : Fin N → ℂ) : ℂ[X] :=
  (∏ k : Fin N, (X - C (a k))) + ∑ n : Fin N, C (w n) * ∏ k ∈ Finset.univ.erase n, (X - C (a k))
private lemma poly_eq_of_degree_sub_lt_of_eval_eq {N : ℕ} {P Q : ℂ[X]} {s : Fin N → ℂ}
    (hs : Function.Injective s) (hdeg : (P - Q).degree < (N : WithBot ℕ))
    (heval : ∀ k : Fin N, P.eval (s k) = Q.eval (s k)) : P = Q := by
  by_contra hne; have hR0 : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hsub : (Finset.univ.image s).val ≤ (P - Q).roots :=
    Finset.val_le_iff_val_subset.mpr fun z hz ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hz)
      exact (Polynomial.mem_roots hR0).mpr (by simp [Polynomial.IsRoot, heval k])
  have hcard : N ≤ (P - Q).natDegree := ((Finset.card_fin N).symm.trans
    (Finset.card_image_of_injective _ hs).symm).trans_le
    ((Multiset.card_le_card hsub).trans (Polynomial.card_roots' (P - Q)))
  rw [Polynomial.degree_eq_natDegree hR0, Nat.cast_lt] at hdeg; omega
private lemma degree_borgNumeratorPoly_sub_prod_lt {N : ℕ} (a b w : Fin N → ℂ) :
    (borgNumeratorPoly a w - ∏ k : Fin N, (X - C (b k))).degree < (N : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]; intro m hm
  have hmon (f : Fin N → ℂ) : (∏ k : Fin N, (X - C (f k))).Monic ∧
      (∏ k : Fin N, (X - C (f k))).natDegree = N :=
    ⟨Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _, by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp⟩
  have hsum_coeff :
      (∑ n : Fin N, C (w n) * ∏ k ∈ Finset.univ.erase n, (X - C (a k))).coeff m = 0 := by
    change Polynomial.lcoeff ℂ m _ = 0; rw [map_sum]; refine Finset.sum_eq_zero fun n _ ↦ ?_
    change (C (w n) * ∏ k ∈ Finset.univ.erase n, (X - C (a k))).coeff m = 0
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have hnd : (∏ k ∈ Finset.univ.erase n, (X - C (a k))).natDegree = N - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
      simp [Finset.card_erase_of_mem (Finset.mem_univ n)]
    have := n.2; have hmul := Polynomial.natDegree_mul_le (p := C (w n))
      (q := ∏ k ∈ Finset.univ.erase n, (X - C (a k)))
    rw [Polynomial.natDegree_C, zero_add, hnd] at hmul; omega
  rw [borgNumeratorPoly, add_sub_right_comm, Polynomial.coeff_add, hsum_coeff, add_zero,
    Polynomial.coeff_sub]
  rcases eq_or_lt_of_le hm with rfl | hlt
  · have hc (f : Fin N → ℂ) : (∏ k : Fin N, (X - C (f k))).coeff N = 1 := by
      rw [← (hmon f).1.leadingCoeff, Polynomial.leadingCoeff, (hmon f).2]
    rw [hc a, hc b, sub_self]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hmon a).2.trans_lt hlt),
      Polynomial.coeff_eq_zero_of_natDegree_lt ((hmon b).2.trans_lt hlt), sub_self]
private lemma eval_borgNumeratorPoly_at_pole {N : ℕ} (a w : Fin N → ℂ) (n : Fin N) :
    (borgNumeratorPoly a w).eval (a n) = w n * ∏ k ∈ Finset.univ.erase n, (a n - a k) := by
  have hs (f : Fin N → ℂ[X]) : (∑ j : Fin N, f j).eval (a n) = ∑ j : Fin N, (f j).eval (a n) :=
    map_sum (evalRingHom (a n)) f _
  rw [borgNumeratorPoly, Polynomial.eval_add, Polynomial.eval_prod,
    Finset.prod_eq_zero (Finset.mem_univ n) (by simp), zero_add, hs, Finset.sum_eq_single n]
  · simp [Polynomial.eval_mul, Polynomial.eval_prod]
  · intro j _ hjn; rw [Polynomial.eval_mul, Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjn.symm, Finset.mem_univ n⟩) (by simp), mul_zero]
  · intro hn; exact (hn (Finset.mem_univ n)).elim
private lemma eval_borgNumeratorPoly_away {N : ℕ} (a w : Fin N → ℂ) {z : ℂ}
    (hz : ∀ k : Fin N, z ≠ a k) : (borgNumeratorPoly a w).eval z =
      (∏ k : Fin N, (z - a k)) * (1 - ∑ n : Fin N, w n / (a n - z)) := by
  have hs (f : Fin N → ℂ[X]) : (∑ j : Fin N, f j).eval z = ∑ j : Fin N, (f j).eval z :=
    map_sum (evalRingHom z) f _
  rw [borgNumeratorPoly, Polynomial.eval_add, Polynomial.eval_prod, hs]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, mul_sub, mul_one, Finset.mul_sum]
  have hterm (n : Fin N) : w n * ∏ k ∈ Finset.univ.erase n, (z - a k) =
      -((∏ k : Fin N, (z - a k)) * (w n / (a n - z))) := by
    have hne : a n - z ≠ 0 := sub_ne_zero.mpr (hz n).symm
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ z - a k) (Finset.mem_univ n),
      show z - a n = -(a n - z) by ring]; field_simp [hne]
  simp_rw [hterm, Finset.sum_neg_distrib, ← sub_eq_add_neg]
private lemma inj_ofReal_sq {N : ℕ} {f : Fin N → ℝ} (hf : Function.Injective fun k ↦ f k ^ 2) :
    Function.Injective (fun k : Fin N ↦ (f k ^ 2 : ℂ)) := fun _ _ hij ↦
  hf (Complex.ofReal_injective (by simpa [← Complex.ofReal_pow] using hij))
private lemma borgNumeratorPoly_eq_prod {N : ℕ} {lam μ : Fin N → ℝ}
    (ha : Function.Injective (fun k : Fin N ↦ lam k ^ 2)) :
    borgNumeratorPoly (fun k ↦ (lam k ^ 2 : ℂ)) (fun n ↦ (finiteBorgWeight lam μ n : ℂ)) =
      ∏ k : Fin N, (X - C (μ k ^ 2 : ℂ)) := by
  let a : Fin N → ℂ := fun k ↦ (lam k ^ 2 : ℂ)
  have ha_inj : Function.Injective a := inj_ofReal_sq ha
  refine poly_eq_of_degree_sub_lt_of_eval_eq ha_inj
    (degree_borgNumeratorPoly_sub_prod_lt a (fun k ↦ (μ k ^ 2 : ℂ)) _) fun n ↦ ?_
  rw [eval_borgNumeratorPoly_at_pole, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ a n - (μ k ^ 2 : ℂ)) (Finset.mem_univ n),
    finiteBorgWeight_def]; push_cast; rw [mul_assoc]; congr 1; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k hk ↦ div_mul_cancel₀ _ <|
    sub_ne_zero.mpr (ha_inj.ne (Finset.ne_of_mem_erase hk).symm)

/-- **Rational partial-fraction decomposition of the finite Borg product.** -/
theorem prod_sub_sq_div_eq_one_sub_sum_finiteBorgWeight {N : ℕ} {lam μ : Fin N → ℝ}
    (h : IsFiniteIntertwiningPair lam μ) {z : ℂ} (hz : ∀ k : Fin N, z ≠ (lam k ^ 2 : ℂ)) :
    ∏ k : Fin N, ((z - (μ k ^ 2 : ℂ)) / (z - (lam k ^ 2 : ℂ))) =
      1 - ∑ n : Fin N, (finiteBorgWeight lam μ n : ℂ) / ((lam n ^ 2 : ℂ) - z) := by
  have hpoly := congrArg (Polynomial.eval z)
    (borgNumeratorPoly_eq_prod (μ := μ) h.strictAnti_sq_lam.injective)
  rw [eval_borgNumeratorPoly_away _ _ hz, Polynomial.eval_prod] at hpoly
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hpoly
  have hden : ∏ k : Fin N, (z - (lam k ^ 2 : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (hz k)
  rw [Finset.prod_div_distrib, div_eq_iff hden, mul_comm]; exact hpoly.symm

private lemma eq_finiteBorgWeight_of_sum_div_eq_one {N : ℕ} {lam μ c : Fin N → ℝ}
    (h : IsFiniteIntertwiningPair lam μ)
    (hsum : ∀ m : Fin N, ∑ n : Fin N, (c n : ℂ) / ((lam n ^ 2 : ℂ) - (μ m ^ 2 : ℂ)) = 1)
    (n : Fin N) : c n = finiteBorgWeight lam μ n := by
  let a : Fin N → ℂ := fun k ↦ (lam k ^ 2 : ℂ); let b : Fin N → ℂ := fun k ↦ (μ k ^ 2 : ℂ)
  have hbm_ne (m k : Fin N) : b m ≠ a k := fun heq ↦ h.sq_lam_ne_sq_mu k m
    (Complex.ofReal_injective (by simpa [a, b, ← Complex.ofReal_pow] using heq.symm))
  have hpoly_c : borgNumeratorPoly a (fun j ↦ (c j : ℂ)) = ∏ k : Fin N, (X - C (b k)) :=
    poly_eq_of_degree_sub_lt_of_eval_eq (inj_ofReal_sq h.strictAnti_sq_mu.injective)
      (degree_borgNumeratorPoly_sub_prod_lt a b _) fun m ↦ by
        rw [eval_borgNumeratorPoly_away a _ (hbm_ne m), hsum m, sub_self, mul_zero,
          Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ m) (by simp [b])]
  have heq_pole := congrArg (Polynomial.eval (a n))
    (hpoly_c.trans (borgNumeratorPoly_eq_prod (μ := μ) h.strictAnti_sq_lam.injective).symm)
  rw [eval_borgNumeratorPoly_at_pole, eval_borgNumeratorPoly_at_pole] at heq_pole
  have ha_inj := inj_ofReal_sq h.strictAnti_sq_lam.injective
  have hprod_ne : ∏ k ∈ Finset.univ.erase n, (a n - a k) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    fun k hk ↦ sub_ne_zero.mpr (ha_inj.ne (Finset.ne_of_mem_erase hk).symm)
  exact Complex.ofReal_injective (mul_right_cancel₀ hprod_ne heq_pole)
end PolynomialPartialFractions

section DiagonalOperatorsAndBorgModel
section DiagHelpers
variable {N : ℕ} {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
private lemma clm_ext_of_orthonormalBasis (b : OrthonormalBasis (Fin N) ℂ E) {A B : E →L[ℂ] F}
    (h : ∀ k : Fin N, A (b k) = B (b k)) : A = B := ContinuousLinearMap.ext fun x ↦ by
  rw [← b.sum_repr x, map_sum, map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [h k]
private lemma exists_inner_ne_zero_of_ne_zero (b : OrthonormalBasis (Fin N) ℂ E) {x : E}
    (hx0 : x ≠ 0) : ∃ k : Fin N, ⟪b k, x⟫_ℂ ≠ 0 := by
  by_contra! hall; refine hx0 ?_; rw [← b.sum_repr x]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [OrthonormalBasis.repr_apply_apply, hall k, zero_smul]
private lemma isSelfAdjoint_rankOne [CompleteSpace E] (v : E) :
    IsSelfAdjoint (InnerProductSpace.rankOne ℂ v v) :=
  isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
    change ⟪InnerProductSpace.rankOne ℂ v v x, y⟫_ℂ = ⟪x, InnerProductSpace.rankOne ℂ v v y⟫_ℂ
    rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, inner_smul_left,
      inner_smul_right, inner_conj_symm x v]; ring
private def diagCLM (b : OrthonormalBasis (Fin N) ℂ E) (ν : Fin N → ℝ) : E →L[ℂ] E :=
  ∑ k : Fin N, ((ν k : ℂ) • InnerProductSpace.rankOne ℂ (b k) (b k))
private lemma inner_diagCLM_right (b : OrthonormalBasis (Fin N) ℂ E) (ν : Fin N → ℝ) (m : Fin N)
    (x : E) : ⟪b m, diagCLM b ν x⟫_ℂ = (ν m : ℂ) * ⟪b m, x⟫_ℂ := by
  simp only [diagCLM, sum_apply, smul_apply, InnerProductSpace.rankOne_apply, inner_sum,
    inner_smul_right, orthonormal_iff_ite.mp b.orthonormal m]; simp
private lemma diagCLM_basis (b : OrthonormalBasis (Fin N) ℂ E) (ν : Fin N → ℝ) (m : Fin N) :
    diagCLM b ν (b m) = (ν m : ℂ) • b m := by
  simp only [diagCLM, sum_apply, smul_apply, InnerProductSpace.rankOne_apply]
  rw [Finset.sum_eq_single m]
  · rw [orthonormal_iff_ite.mp b.orthonormal m m]; simp
  · intro k _ hkm; rw [orthonormal_iff_ite.mp b.orthonormal k m]; simp [hkm]
  · intro hm; exact (hm (Finset.mem_univ m)).elim
private lemma diagCLM_conj (U : E ≃ₗᵢ[ℂ] F) (b : OrthonormalBasis (Fin N) ℂ E) (ν : Fin N → ℝ) :
    (U : E →L[ℂ] F) ∘L diagCLM b ν ∘L (U.symm : F →L[ℂ] E) = diagCLM (b.map U) ν :=
  clm_ext_of_orthonormalBasis (b.map U) fun k ↦ by
    rw [diagCLM_basis, OrthonormalBasis.map_apply]
    change U (diagCLM b ν (U.symm (U (b k)))) = (ν k : ℂ) • U (b k)
    rw [U.symm_apply_apply, diagCLM_basis, map_smul]
private lemma isSelfAdjoint_diagCLM [CompleteSpace E] (b : OrthonormalBasis (Fin N) ℂ E)
    (ν : Fin N → ℝ) : IsSelfAdjoint (diagCLM b ν) := by
  rw [isSelfAdjoint_iff', diagCLM, map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_smulₛₗ, Complex.conj_ofReal, (isSelfAdjoint_rankOne (b k)).adjoint_eq]
private lemma diagCLM_pow (b : OrthonormalBasis (Fin N) ℂ E) (ν : Fin N → ℝ) (k : ℕ) :
    diagCLM b ν ^ k = diagCLM b (fun j ↦ ν j ^ k) := clm_ext_of_orthonormalBasis b fun j ↦ by
  induction k with
  | zero => rw [pow_zero, one_apply_eq_self, diagCLM_basis]; simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, diagCLM_basis, map_smul, diagCLM_basis,
      diagCLM_basis, smul_smul, Complex.ofReal_pow, pow_succ]; push_cast; rfl
private lemma ker_diagCLM_eq_bot (b : OrthonormalBasis (Fin N) ℂ E) {ν : Fin N → ℝ}
    (hν : ∀ k : Fin N, ν k ≠ 0) : LinearMap.ker (diagCLM b ν : E →ₗ[ℂ] E) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker, coe_coe] at hx
  rw [← b.sum_repr x]; refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hm : (ν m : ℂ) * ⟪b m, x⟫_ℂ = 0 := by rw [← inner_diagCLM_right, hx, inner_zero_right]
  rw [OrthonormalBasis.repr_apply_apply,
    (mul_eq_zero.mp hm).resolve_left (Complex.ofReal_ne_zero.mpr (hν m)), zero_smul]
private lemma eigenspace_diagCLM_eq_span (b : OrthonormalBasis (Fin N) ℂ E) {ν : Fin N → ℝ}
    (hinj : Function.Injective ν) (k : Fin N) :
    Module.End.eigenspace (diagCLM b ν : Module.End ℂ E) (ν k : ℂ) = ℂ ∙ b k := by
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · rw [Module.End.mem_eigenspace_iff] at hx; change diagCLM b ν x = (ν k : ℂ) • x at hx
    rw [← b.sum_repr x, Finset.sum_eq_single k]
    · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · intro m _ hmk
      have hm := congrArg (fun w ↦ ⟪b m, w⟫_ℂ) hx; rw [inner_diagCLM_right, inner_smul_right] at hm
      have hne : (ν m : ℂ) - (ν k : ℂ) ≠ 0 :=
        sub_ne_zero.mpr fun hc ↦ hmk (hinj (Complex.ofReal_injective hc))
      rw [OrthonormalBasis.repr_apply_apply,
        (mul_eq_zero.mp ((sub_mul (ν m : ℂ) (ν k : ℂ) _).trans
          (sub_eq_zero.mpr hm))).resolve_left hne, zero_smul]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      Module.End.mem_eigenspace_iff]; exact diagCLM_basis b ν k
private lemma hasSimpleFiniteNonzeroEigenvalues_diagCLM (b : OrthonormalBasis (Fin N) ℂ E)
    {ν : Fin N → ℝ} (hinj : Function.Injective ν) :
    HasSimpleFiniteNonzeroEigenvalues (diagCLM b ν) ν := by
  have hhas (z : ℂ) : Module.End.HasEigenvalue (diagCLM b ν : Module.End ℂ E) z ↔
      ∃ k : Fin N, z = (ν k : ℂ) := ⟨fun hz ↦ by
      obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hz)
      rw [Module.End.mem_eigenspace_iff] at hx; change diagCLM b ν x = z • x at hx
      obtain ⟨k, hk⟩ := exists_inner_ne_zero_of_ne_zero b hx0
      have hm := congrArg (fun w ↦ ⟪b k, w⟫_ℂ) hx; rw [inner_diagCLM_right, inner_smul_right] at hm
      exact ⟨k, mul_right_cancel₀ hk hm.symm⟩, fun ⟨k, hk⟩ ↦ hk ▸ by
      rw [Module.End.hasEigenvalue_iff, eigenspace_diagCLM_eq_span b hinj k, Submodule.ne_bot_iff]
      exact ⟨b k, Submodule.mem_span_singleton_self _, b.orthonormal.ne_zero k⟩⟩
  refine ⟨fun z hz0 ↦ (hhas z).trans ⟨fun ⟨k, hk⟩ ↦ ⟨k, fun h0 ↦ hz0 (by simp [hk, h0]), hk⟩,
    fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩⟩, fun z _ hz ↦ ?_⟩
  obtain ⟨k, rfl⟩ := (hhas z).mp hz
  rw [eigenspace_diagCLM_eq_span b hinj k]; exact finrank_span_singleton (b.orthonormal.ne_zero k)
private def orthonormalBasisOfFinrankEq [FiniteDimensional ℂ E] (hdim : Module.finrank ℂ E = N)
    {u : Fin N → E} (hu : Orthonormal ℂ u) : OrthonormalBasis (Fin N) ℂ E :=
  match N, hdim, u, hu with
  | 0, hdim, _, _ => LinearMap.IsSymmetric.zero.eigenvectorBasis hdim
  | _ + 1, hdim, _, hu => (basisOfOrthonormalOfCardEqFinrank hu (by simp [hdim])).toOrthonormalBasis
      ((coe_basisOfOrthonormalOfCardEqFinrank hu (by simp [hdim])).symm ▸ hu)
private lemma coe_orthonormalBasisOfFinrankEq [FiniteDimensional ℂ E]
    (hdim : Module.finrank ℂ E = N) {u : Fin N → E} (hu : Orthonormal ℂ u) :
    (orthonormalBasisOfFinrankEq hdim hu : Fin N → E) = u := by
  cases N with
  | zero => exact funext fun i ↦ i.elim0
  | succ _ => dsimp [orthonormalBasisOfFinrankEq]; rw [Module.Basis.coe_toOrthonormalBasis,
      coe_basisOfOrthonormalOfCardEqFinrank]
end DiagHelpers

/-- **Existence of the finite-rank Borg model on `EuclideanSpace ℂ (Fin N)`.** -/
theorem exists_finiteBorgModel {N : ℕ} {lam μ : Fin N → ℝ} (h : IsFiniteIntertwiningPair lam μ) :
    ∃ (R R₁ : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
      (p q : EuclideanSpace ℂ (Fin N)),
      IsSelfAdjoint R ∧ IsSelfAdjoint R₁ ∧
      LinearMap.ker (R : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)) = ⊥ ∧
      R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p ∧ p = R q ∧
      ‖q‖ ^ 2 = 1 - ∏ k : Fin N, (μ k ^ 2 / lam k ^ 2) ∧
      HasSimpleFiniteNonzeroEigenvalues R lam ∧ HasSimpleFiniteNonzeroEigenvalues R₁ μ ∧
      IsAsymptoticallyStable (douglasSigmaAdj R R₁) := by
  let E := EuclideanSpace ℂ (Fin N)
  let e : OrthonormalBasis (Fin N) ℂ E := EuclideanSpace.basisFun (Fin N) ℂ
  let w : Fin N → ℝ := finiteBorgWeight lam μ; have hw_pos := finiteBorgWeight_pos h
  let R : E →L[ℂ] E := diagCLM e lam; let p : E := ∑ n : Fin N, (Real.sqrt (w n) : ℂ) • e n
  let q : E := ∑ n : Fin N, ((Real.sqrt (w n) / lam n : ℝ) : ℂ) • e n
  have hR_sa : IsSelfAdjoint R := isSelfAdjoint_diagCLM e lam
  have hR_ker : LinearMap.ker (R : E →ₗ[ℂ] E) = ⊥ := ker_diagCLM_eq_bot e h.lam_ne_zero
  have hp_repr (n : Fin N) : ⟪e n, p⟫_ℂ = (Real.sqrt (w n) : ℂ) := by
    simp only [p, inner_sum, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal n]; simp
  have hp_eq : p = R q := by
    simp only [p, q, map_sum, map_smul, R, diagCLM_basis, smul_smul]
    exact Finset.sum_congr rfl fun n _ ↦ by
      congr 1; push_cast; field_simp [Complex.ofReal_ne_zero.mpr (h.lam_ne_zero n)]
  have hq_norm_sq : ‖q‖ ^ 2 = 1 - ∏ k : Fin N, (μ k ^ 2 / lam k ^ 2) := by
    have hz0 : ∀ k : Fin N, (0 : ℂ) ≠ (lam k ^ 2 : ℂ) := fun k hk ↦
      h.lam_ne_zero k (sq_eq_zero_iff.mp (Complex.ofReal_injective (by exact_mod_cast hk.symm)))
    have hpf0 := prod_sub_sq_div_eq_one_sub_sum_finiteBorgWeight h hz0
    have hlhs : ∏ k : Fin N, (((0 : ℂ) - (μ k ^ 2 : ℂ)) / ((0 : ℂ) - (lam k ^ 2 : ℂ))) =
        ((∏ k : Fin N, (μ k ^ 2 / lam k ^ 2) : ℝ) : ℂ) := by
      push_cast; exact Finset.prod_congr rfl fun _ _ ↦ by ring
    have hrhs : (1 : ℂ) - ∑ n : Fin N, (w n : ℂ) / ((lam n ^ 2 : ℂ) - 0) =
        ((1 - ∑ n : Fin N, w n / lam n ^ 2 : ℝ) : ℂ) := by push_cast; simp only [sub_zero]
    have hq_eq : q = e.repr.symm ((WithLp.equiv 2 (Fin N → ℂ)).symm
        fun n ↦ ((Real.sqrt (w n) / lam n : ℝ) : ℂ)) := by
      rw [← OrthonormalBasis.sum_repr_symm]; rfl
    rw [hq_eq, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
    have hsum_norm : ∑ i : Fin N, ‖((WithLp.equiv 2 (Fin N → ℂ)).symm
          fun n ↦ ((Real.sqrt (w n) / lam n : ℝ) : ℂ)).ofLp i‖ ^ 2 =
        ∑ n : Fin N, w n / lam n ^ 2 := Finset.sum_congr rfl fun n _ ↦ by
      change ‖((Real.sqrt (w n) / lam n : ℝ) : ℂ)‖ ^ 2 = _
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (hw_pos n).le]
    rw [hsum_norm]; linarith [Complex.ofReal_injective (hlhs.symm.trans (hpf0.trans hrhs))]
  let W₁ : E →L[ℂ] E := R ^ 2 - InnerProductSpace.rankOne ℂ p p
  have hW₁_symm : (W₁ : E →ₗ[ℂ] E).IsSymmetric :=
    isSelfAdjoint_iff_isSymmetric.mp ((hR_sa.pow 2).sub (isSelfAdjoint_rankOne p))
  let v : Fin N → E :=
    fun m ↦ ∑ n : Fin N, ((Real.sqrt (w n) / (lam n ^ 2 - μ m ^ 2) : ℝ) : ℂ) • e n
  have hv_repr (m n : Fin N) :
      ⟪e n, v m⟫_ℂ = ((Real.sqrt (w n) / (lam n ^ 2 - μ m ^ 2) : ℝ) : ℂ) := by
    simp only [v, inner_sum, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal n]; simp
  have hpv (m : Fin N) : ⟪p, v m⟫_ℂ = 1 := by
    have hzm : ∀ k : Fin N, (μ m ^ 2 : ℂ) ≠ (lam k ^ 2 : ℂ) := fun k hk ↦
      h.sq_lam_ne_sq_mu k m (Complex.ofReal_injective (by exact_mod_cast hk.symm))
    have hpf := prod_sub_sq_div_eq_one_sub_sum_finiteBorgWeight h hzm
    rw [Finset.prod_eq_zero (Finset.mem_univ m) (by simp)] at hpf
    conv_lhs => rw [← e.sum_repr p]
    rw [sum_inner]; simp_rw [OrthonormalBasis.repr_apply_apply, hp_repr, inner_smul_left, hv_repr]
    refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans (sub_eq_zero.mp hpf.symm).symm
    rw [Complex.conj_ofReal]; push_cast
    have hsq : (Real.sqrt (w n) : ℂ) * (Real.sqrt (w n) : ℂ) = (w n : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hw_pos n).le
    rw [mul_div_assoc', hsq]
  have hW₁_v (m : Fin N) : W₁ (v m) = (μ m ^ 2 : ℂ) • v m := by
    rw [← e.sum_repr (W₁ (v m)), ← e.sum_repr ((μ m ^ 2 : ℂ) • v m)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]; congr 1
    have hR2 : R ^ 2 = diagCLM e (fun k ↦ lam k ^ 2) := diagCLM_pow e lam 2
    simp only [W₁, sub_apply, InnerProductSpace.rankOne_apply, hpv m, one_smul, inner_sub_right,
      hR2, inner_diagCLM_right, hv_repr, hp_repr, inner_smul_right]
    have hne : (lam n ^ 2 : ℂ) - (μ m ^ 2 : ℂ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr (h.sq_lam_ne_sq_mu n m)
    push_cast; field_simp [hne]; ring
  let u_vec : Fin N → E := fun m ↦ ((‖v m‖⁻¹ : ℝ) : ℂ) • v m
  have hu_eig (m : Fin N) : u_vec m ∈ Module.End.eigenspace (W₁ : Module.End ℂ E) (μ m ^ 2 : ℂ) :=
    Module.End.mem_eigenspace_iff.mpr
      (by change W₁ (u_vec m) = _; rw [map_smul, hW₁_v m, smul_comm])
  have hu_ortho : Orthonormal ℂ u_vec := orthonormal_iff_ite.mpr fun i j ↦ by
    split_ifs with hij
    · subst hij; rw [inner_self_eq_norm_sq_to_K]
      have hvi : v i ≠ 0 := fun h0 ↦ one_ne_zero ((hpv i).symm.trans (h0 ▸ inner_zero_right p))
      simp [u_vec, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvi)]
    · exact hW₁_symm.orthogonalFamily_eigenspaces
        (fun hc ↦ hij <| inj_ofReal_sq h.strictAnti_sq_mu.injective hc)
        ⟨u_vec i, hu_eig i⟩ ⟨u_vec j, hu_eig j⟩
  let u := orthonormalBasisOfFinrankEq (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := N)) hu_ortho
  have hu_coe :=
    coe_orthonormalBasisOfFinrankEq (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := N)) hu_ortho
  let R₁ : E →L[ℂ] E := diagCLM u μ; have hR₁_sa : IsSelfAdjoint R₁ := isSelfAdjoint_diagCLM u μ
  have hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p := by
    suffices hW₁_eq : R₁ ^ 2 = W₁ by rw [hW₁_eq]; simp [W₁]
    rw [diagCLM_pow u μ 2]; refine clm_ext_of_orthonormalBasis u fun m ↦ ?_
    rw [diagCLM_basis, congrFun hu_coe m]
    exact (by simpa [← Complex.ofReal_pow] using Module.End.mem_eigenspace_iff.mp (hu_eig m) :
      W₁ (u_vec m) = _).symm
  have hH₀_top : modulusCyclicSubspace R q = ⊤ := by
    have hR2_mod : R ^ 2 = R.modulus ^ 2 := by
      rw [sq, sq, mul_def, mul_def, R.modulus_comp_modulus, hR_sa.adjoint_eq]
    have hc : selfAdjointPolarSign R ∘L R.modulus = R.modulus ∘L selfAdjointPolarSign R :=
      commute_selfAdjointPolarSign_modulus hR_sa
    have hp_mod : p = R.modulus (selfAdjointPolarSign R q) := by
      rw [← comp_apply, ← hc, selfAdjointPolarSign_comp_modulus, hp_eq]
    have hmem_pow (k : ℕ) : ((R ^ 2) ^ k) p ∈ modulusCyclicSubspace R q := by
      rw [hR2_mod, ← pow_mul, hp_mod, ← mul_apply_eq_comp, ← pow_succ, modulusCyclicSubspace_def]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨2 * k + 1, rfl⟩)
    have horth_bot : (modulusCyclicSubspace R q)ᗮ = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
      have hpow0 (k : ℕ) :
          ∑ n : Fin N, ((lam n ^ 2 : ℂ) ^ k) * ((Real.sqrt (w n) : ℂ) * ⟪e n, x⟫_ℂ) = 0 := by
        have h0 : ⟪((R ^ 2) ^ k) p, x⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hx _ (hmem_pow k)
        conv_lhs at h0 => rw [← e.sum_repr (((R ^ 2) ^ k) p)]
        rw [sum_inner] at h0; refine (Finset.sum_congr rfl fun n _ ↦ ?_).symm.trans h0
        rw [OrthonormalBasis.repr_apply_apply, show (R ^ 2) ^ k = diagCLM e fun n ↦ (lam n ^ 2) ^ k
          by rw [show R ^ 2 = diagCLM e fun n ↦ lam n ^ 2 from diagCLM_pow e lam 2, diagCLM_pow],
          inner_diagCLM_right, hp_repr n, inner_smul_left]
        simp [Complex.conj_ofReal, mul_assoc]
      have hpoly0 (P : ℂ[X]) :
          ∑ n : Fin N, P.eval (lam n ^ 2 : ℂ) * ((Real.sqrt (w n) : ℂ) * ⟪e n, x⟫_ℂ) = 0 := by
        induction P using Polynomial.induction_on' with
        | add P Q ihP ihQ =>
          simp only [Polynomial.eval_add, add_mul, Finset.sum_add_distrib, ihP, ihQ, add_zero]
        | monomial k c =>
          simp only [Polynomial.eval_monomial, mul_assoc, ← Finset.mul_sum]; rw [hpow0 k, mul_zero]
      rw [← e.sum_repr x]; refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hPm := hpoly0 (∏ j ∈ Finset.univ.erase m, (X - C (lam j ^ 2 : ℂ)))
      rw [Finset.sum_eq_single m] at hPm
      · simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C] at hPm
        have hprod_ne : ∏ j ∈ Finset.univ.erase m, ((lam m ^ 2 : ℂ) - (lam j ^ 2 : ℂ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr
            ((inj_ofReal_sq h.strictAnti_sq_lam.injective).ne (Finset.ne_of_mem_erase hj).symm)
        have hsq_ne := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hw_pos m)).ne'
        rw [OrthonormalBasis.repr_apply_apply,
          (mul_eq_zero.mp ((mul_eq_zero.mp hPm).resolve_left hprod_ne)).resolve_left hsq_ne,
          zero_smul]
      · intro n _ hnm; rw [Polynomial.eval_prod,
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hnm, Finset.mem_univ n⟩) (by simp), zero_mul]
      · intro hm; exact (hm (Finset.mem_univ m)).elim
    rw [← (modulusCyclicSubspace R q).orthogonal_orthogonal, horth_bot,
      Submodule.bot_orthogonal_eq_top]
  have hstab : IsAsymptoticallyStable (douglasSigmaAdj R R₁) := by
    obtain ⟨_, _, _, hQ₀_strict⟩ := structure_of_modulusSqrtFactor hR_sa hR₁_sa hR_ker hdiff hp_eq
    have hQ_strict : IsStrictContraction (modulusSqrtFactor R R₁) :=
      isStrictContraction_iff.mpr fun x hx0 ↦
        hQ₀_strict.norm_lt (x := ⟨x, hH₀_top ▸ Submodule.mem_top⟩) fun hc ↦
          hx0 (congrArg Subtype.val hc)
    have hA_strict : IsStrictContraction (modulusSqrtContraction R R₁) :=
      isStrictContraction_iff.mpr fun x hx0 ↦ by
        rw [modulusSqrtContraction_eq hR_sa hR₁_sa hR_ker hdiff]
        let J := selfAdjointPolarSign R; let J₁ := selfAdjointPolarSign R₁
        let Q := modulusSqrtFactor R R₁; change ‖(Q†) (J₁ (Q (J x)))‖ < ‖x‖
        have hJx_norm : ‖J x‖ = ‖x‖ := norm_selfAdjointPolarSign_apply hR_sa x
        have hJx_ne : J x ≠ 0 := fun hc ↦ hx0 (norm_eq_zero.mp (by rw [← hJx_norm, hc, norm_zero]))
        have hop : ‖Q†‖ ≤ 1 := (LinearIsometryEquiv.norm_map _ _).trans_le
          (opNorm_modulusSqrtFactor_le_one hR_sa hR₁_sa hdiff)
        have hQadj_le : ‖(Q†) (J₁ (Q (J x)))‖ ≤ ‖J₁ (Q (J x))‖ := by
          simpa only [one_mul] using (Q†).le_of_opNorm_le hop _
        exact (hQadj_le.trans_eq (norm_selfAdjointPolarSign_apply hR₁_sa _)).trans_lt
          (by simpa only [hJx_norm] using hQ_strict.norm_lt hJx_ne)
    exact isAsymptoticallyStable_of_intertwining_compact
      (opNorm_douglasSigmaAdj_le_one hR_sa hR₁_sa hdiff)
      (isCompactOperator_of_locallyCompactSpace_dom R.modulus.posSqrt)
      (denseRange_posSqrt_modulus hR_ker) (douglasSigmaAdj_comp_posSqrt_modulus hR_sa hR₁_sa hdiff)
      hA_strict.isWeaklyAsymptoticallyStable
  exact ⟨R, R₁, p, q, hR_sa, hR₁_sa, hR_ker, hdiff, hp_eq, hq_norm_sq,
    hasSimpleFiniteNonzeroEigenvalues_diagCLM e h.injective_lam,
    hasSimpleFiniteNonzeroEigenvalues_diagCLM u h.injective_mu, hstab⟩

private lemma exists_eq_eigenvalue_of_hasEigenvalue {M : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (b : OrthonormalBasis (Fin M) ℂ H) {ev : Fin M → ℝ}
    (hb : ∀ j : Fin M, T (b j) = (ev j : ℂ) • b j) {c : ℝ}
    (heig : Module.End.HasEigenvalue (T : Module.End ℂ H) (c : ℂ)) : ∃ j : Fin M, ev j = c := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp heig)
  rw [Module.End.mem_eigenspace_iff] at hx; change T x = (c : ℂ) • x at hx
  obtain ⟨j, hj⟩ := exists_inner_ne_zero_of_ne_zero b hx0
  have h1 : ⟪T (b j), x⟫_ℂ = ⟪b j, T x⟫_ℂ := by rw [← adjoint_inner_left T, hT.adjoint_eq]
  rw [hb j, hx, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
  exact ⟨j, Complex.ofReal_injective (mul_right_cancel₀ hj h1)⟩
private lemma exists_canonicalBases_of_finiteDimensional {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] {N : ℕ} {lam μ : Fin N → ℝ}
    {R R₁ : H →L[ℂ] H} {p : H} (h : IsFiniteIntertwiningPair lam μ) (hR : IsSelfAdjoint R)
    (hR₁ : IsSelfAdjoint R₁) (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p)
    (hlam : HasSimpleFiniteNonzeroEigenvalues R lam)
    (hμ : HasSimpleFiniteNonzeroEigenvalues R₁ μ) :
    Module.finrank ℂ H = N ∧ ∃ g f : OrthonormalBasis (Fin N) ℂ H, R = diagCLM g lam ∧
      R₁ = diagCLM f μ ∧ p = ∑ n : Fin N, (Real.sqrt (finiteBorgWeight lam μ n) : ℂ) • g n := by
  let M := Module.finrank ℂ H
  have hsym : (R : H →ₗ[ℂ] H).IsSymmetric := isSelfAdjoint_iff_isSymmetric.mp hR
  let b : OrthonormalBasis (Fin M) ℂ H := hsym.eigenvectorBasis rfl
  let ev : Fin M → ℝ := hsym.eigenvalues rfl
  have hb_app : ∀ j : Fin M, R (b j) = (ev j : ℂ) • b j := hsym.apply_eigenvectorBasis rfl
  have hev_ne : ∀ j : Fin M, ev j ≠ 0 := hsym.eigenvalues_ne_zero_of_ker_eq_bot rfl hker
  have hev_ex (j : Fin M) : ∃ n : Fin N, ev j = lam n := by
    have heig := Module.End.hasEigenvalue_iff.mpr <| (Submodule.ne_bot_iff _).mpr
      ⟨b j, Module.End.mem_eigenspace_iff.mpr (hb_app j), b.orthonormal.ne_zero j⟩
    exact ((hlam.1 _ (Complex.ofReal_ne_zero.mpr (hev_ne j))).mp heig).imp
      fun _ hn ↦ Complex.ofReal_injective hn.2
  let φ : Fin M → Fin N := fun j ↦ (hev_ex j).choose
  have hφ_spec : ∀ j : Fin M, ev j = lam (φ j) := fun j ↦ (hev_ex j).choose_spec
  have hφ_inj : Function.Injective φ := fun i j hij ↦ by
    by_contra hne
    have hbi : b i ∈ Module.End.eigenspace (R : Module.End ℂ H) (lam (φ i) : ℂ) :=
      Module.End.mem_eigenspace_iff.mpr (by change R (b i) = _; rw [hb_app i, hφ_spec i])
    have hbj : b j ∈ Module.End.eigenspace (R : Module.End ℂ H) (lam (φ i) : ℂ) :=
      Module.End.mem_eigenspace_iff.mpr (by change R (b j) = _; rw [hb_app j, hφ_spec j, hij])
    have heig := Module.End.hasEigenvalue_iff.mpr <|
      (Submodule.ne_bot_iff _).mpr ⟨b i, hbi, b.orthonormal.ne_zero i⟩
    have hfr := hlam.2 _ (Complex.ofReal_ne_zero.mpr (h.lam_ne_zero (φ i))) heig
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨b i, hbi⟩
      fun h0 ↦ b.orthonormal.ne_zero i (congrArg Subtype.val h0)).mp hfr ⟨b j, hbj⟩
    have hbj_eq : b j = c • b i := (congrArg Subtype.val hc).symm
    have h0 : ⟪b i, b j⟫_ℂ = 0 := b.orthonormal.2 hne
    rw [hbj_eq, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at h0
    exact b.orthonormal.ne_zero j (by rw [hbj_eq, (by simpa using h0 : c = 0), zero_smul])
  have hφ_surj : Function.Surjective φ := fun n ↦ by
    obtain ⟨j, hj⟩ := exists_eq_eigenvalue_of_hasEigenvalue hR b hb_app <|
      (hlam.1 (lam n : ℂ) (Complex.ofReal_ne_zero.mpr (h.lam_ne_zero n))).mpr
        ⟨n, h.lam_ne_zero n, rfl⟩
    exact ⟨j, h.injective_lam ((hφ_spec j).symm.trans hj)⟩
  let eφ : Fin M ≃ Fin N := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  have hdim : Module.finrank ℂ H = N := by simpa [M] using Fintype.card_eq.mpr ⟨eφ⟩
  refine ⟨hdim, ?_⟩
  let g₀ : OrthonormalBasis (Fin N) ℂ H := b.reindex eφ
  have hR_eq0 : R = diagCLM g₀ lam := clm_ext_of_orthonormalBasis g₀ fun n ↦ by
    rw [diagCLM_basis]; dsimp only [g₀]; rw [b.reindex_apply, hb_app, hφ_spec]
    change (lam (eφ (eφ.symm n)) : ℂ) • _ = _; simp
  have hsym₁ : (R₁ : H →ₗ[ℂ] H).IsSymmetric := isSelfAdjoint_iff_isSymmetric.mp hR₁
  let f₀ : OrthonormalBasis (Fin N) ℂ H := hsym₁.eigenvectorBasis hdim
  let ν : Fin N → ℝ := hsym₁.eigenvalues hdim
  have hf₀_app : ∀ k : Fin N, R₁ (f₀ k) = (ν k : ℂ) • f₀ k := hsym₁.apply_eigenvectorBasis hdim
  have hν_mem (k : Fin N) (hk : ν k ≠ 0) : ∃ m : Fin N, μ m ≠ 0 ∧ ν k = μ m := by
    have heig := Module.End.hasEigenvalue_iff.mpr <| (Submodule.ne_bot_iff _).mpr
      ⟨f₀ k, Module.End.mem_eigenspace_iff.mpr (hf₀_app k), f₀.orthonormal.ne_zero k⟩
    exact ((hμ.1 _ (Complex.ofReal_ne_zero.mpr hk)).mp heig).imp
      fun _ hm ↦ ⟨hm.1, Complex.ofReal_injective hm.2⟩
  have hν_sq_ne (k n : Fin N) : ν k ^ 2 ≠ lam n ^ 2 := fun heq ↦ by
    have hk0 : ν k ≠ 0 := fun h0 ↦ (h.sq_lam_pos n).ne' (by rw [← heq, h0, sq, zero_mul])
    obtain ⟨m, _, hm⟩ := hν_mem k hk0; exact h.sq_lam_ne_sq_mu n m (hm ▸ heq.symm)
  have hcauchy (k n : Fin N) :
      ((lam n ^ 2 : ℂ) - (ν k ^ 2 : ℂ)) * ⟪g₀ n, f₀ k⟫_ℂ = ⟪p, f₀ k⟫_ℂ * ⟪g₀ n, p⟫_ℂ := by
    have hd := congrArg (fun w ↦ ⟪g₀ n, w⟫_ℂ) (DFunLike.congr_fun hdiff (f₀ k))
    have hR2 : ⟪g₀ n, (R ^ 2) (f₀ k)⟫_ℂ = (lam n ^ 2 : ℂ) * ⟪g₀ n, f₀ k⟫_ℂ := by
      rw [hR_eq0, diagCLM_pow, inner_diagCLM_right]; push_cast; rfl
    have hR₁2 : (R₁ ^ 2) (f₀ k) = (ν k ^ 2 : ℂ) • f₀ k := by
      rw [sq, mul_apply_eq_comp, hf₀_app, map_smul, hf₀_app, smul_smul, ← sq]
    rw [sub_apply, InnerProductSpace.rankOne_apply, inner_sub_right, hR2, hR₁2,
      inner_smul_right, inner_smul_right] at hd; linear_combination hd
  have hpf₀_ne (k : Fin N) : ⟪p, f₀ k⟫_ℂ ≠ 0 := fun hp0 ↦ f₀.orthonormal.ne_zero k <| by
    rw [← g₀.sum_repr (f₀ k)]; refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hc := hcauchy k n; rw [hp0, zero_mul] at hc
    have hne : (lam n ^ 2 : ℂ) - (ν k ^ 2 : ℂ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr (hν_sq_ne k n).symm
    rw [OrthonormalBasis.repr_apply_apply, (mul_eq_zero.mp hc).resolve_left hne, zero_smul]
  have hν_sq_inj : Function.Injective (fun k : Fin N ↦ ν k ^ 2) := fun i j hij ↦ by
    by_contra hne; let w : H := ⟪p, f₀ j⟫_ℂ • f₀ i - ⟪p, f₀ i⟫_ℂ • f₀ j
    have hij_c : (ν i ^ 2 : ℂ) = (ν j ^ 2 : ℂ) := by exact_mod_cast hij
    have hw0 : w = 0 := by
      rw [← g₀.sum_repr w]; refine Finset.sum_eq_zero fun n _ ↦ ?_
      have hcj := hcauchy j n; rw [← hij_c] at hcj
      have hmul : ((lam n ^ 2 : ℂ) - (ν i ^ 2 : ℂ)) * ⟪g₀ n, w⟫_ℂ = 0 := by
        simp only [w, inner_sub_right, inner_smul_right]
        linear_combination ⟪p, f₀ j⟫_ℂ * hcauchy i n - ⟪p, f₀ i⟫_ℂ * hcj
      have hsub_ne : (lam n ^ 2 : ℂ) - (ν i ^ 2 : ℂ) ≠ 0 := by
        exact_mod_cast sub_ne_zero.mpr (hν_sq_ne i n).symm
      rw [OrthonormalBasis.repr_apply_apply, (mul_eq_zero.mp hmul).resolve_left hsub_ne, zero_smul]
    have h0 : ⟪f₀ i, w⟫_ℂ = 0 := by rw [hw0, inner_zero_right]
    simp only [w, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      f₀.orthonormal.1 i, f₀.orthonormal.2 hne] at h0
    exact hpf₀_ne j (by simpa using h0)
  have hμ_in_ν (m : Fin N) (hm0 : μ m ≠ 0) : ∃ k : Fin N, ν k = μ m :=
    exists_eq_eigenvalue_of_hasEigenvalue hR₁ f₀ hf₀_app <|
      (hμ.1 (μ m : ℂ) (Complex.ofReal_ne_zero.mpr hm0)).mpr ⟨m, hm0, rfl⟩
  have hν_all (k : Fin N) : ∃ m : Fin N, ν k = μ m := by
    by_cases hk0 : ν k = 0
    · by_contra! hne; have hm0 (m : Fin N) : μ m ≠ 0 := fun h0 ↦ hne m (hk0.trans h0.symm)
      have hinj : Function.Injective fun m ↦ (hμ_in_ν m (hm0 m)).choose := fun m₁ m₂ heq ↦
        h.injective_mu <| ((hμ_in_ν m₁ (hm0 m₁)).choose_spec.symm.trans (congrArg ν heq)).trans
          (hμ_in_ν m₂ (hm0 m₂)).choose_spec
      obtain ⟨m, hm⟩ := (Finite.injective_iff_bijective.mp hinj).2 k
      exact hm0 m (((hμ_in_ν m (hm0 m)).choose_spec.symm.trans (congrArg ν hm)).trans hk0)
    · exact (hν_mem k hk0).imp fun _ hm ↦ hm.2
  let τ : Fin N → Fin N := fun k ↦ (hν_all k).choose
  have hτ_spec : ∀ k : Fin N, ν k = μ (τ k) := fun k ↦ (hν_all k).choose_spec
  have hτ_inj : Function.Injective τ := fun i j hij ↦
    hν_sq_inj (by dsimp; rw [hτ_spec i, hτ_spec j, hij])
  let eτ : Fin N ≃ Fin N := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj)
  let f : OrthonormalBasis (Fin N) ℂ H := f₀.reindex eτ
  have hR₁_eq : R₁ = diagCLM f μ := clm_ext_of_orthonormalBasis f fun m ↦ by
    rw [diagCLM_basis]; dsimp only [f]; rw [f₀.reindex_apply, hf₀_app, hτ_spec]
    change (μ (eτ (eτ.symm m)) : ℂ) • _ = _; simp
  have hsum_c (m : Fin N) :
      ∑ n : Fin N, ((‖⟪g₀ n, p⟫_ℂ‖ ^ 2 : ℝ) : ℂ) / ((lam n ^ 2 : ℂ) - (μ m ^ 2 : ℂ)) = 1 := by
    let k := eτ.symm m
    have hνk : ν k = μ m := (hτ_spec k).trans (congrArg μ (eτ.apply_symm_apply m))
    refine mul_left_cancel₀ (hpf₀_ne k) (Eq.symm ?_); rw [mul_one]; conv_lhs => rw [← g₀.sum_repr p]
    rw [sum_inner, Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hsub_ne : (lam n ^ 2 : ℂ) - (μ m ^ 2 : ℂ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr (h.sq_lam_ne_sq_mu n m)
    have hc := hcauchy k n; rw [hνk] at hc
    have hgfn : ⟪g₀ n, f₀ k⟫_ℂ = ⟪p, f₀ k⟫_ℂ * ⟪g₀ n, p⟫_ℂ / ((lam n ^ 2 : ℂ) - (μ m ^ 2 : ℂ)) :=
      (eq_div_iff hsub_ne).mpr (by linear_combination hc)
    rw [OrthonormalBasis.repr_apply_apply, inner_smul_left, hgfn,
      show starRingEnd ℂ ⟪g₀ n, p⟫_ℂ *
          (⟪p, f₀ k⟫_ℂ * ⟪g₀ n, p⟫_ℂ / ((lam n ^ 2 : ℂ) - (μ m ^ 2 : ℂ))) =
        ⟪p, f₀ k⟫_ℂ * (starRingEnd ℂ ⟪g₀ n, p⟫_ℂ * ⟪g₀ n, p⟫_ℂ) /
          ((lam n ^ 2 : ℂ) - (μ m ^ 2 : ℂ)) by ring,
      Complex.conj_mul', Complex.ofReal_pow, mul_div_assoc]
  have hc_eq (n : Fin N) : ‖⟪g₀ n, p⟫_ℂ‖ = Real.sqrt (finiteBorgWeight lam μ n) := by
    rw [← Real.sqrt_sq (norm_nonneg _), eq_finiteBorgWeight_of_sum_div_eq_one h hsum_c n]
  have hgp_ne (n : Fin N) : ⟪g₀ n, p⟫_ℂ ≠ 0 := fun h0 ↦
    (Real.sqrt_pos.mpr (finiteBorgWeight_pos h n)).ne' (by simpa [h0] using (hc_eq n).symm)
  let α : Fin N → ℂ := fun n ↦ ⟪g₀ n, p⟫_ℂ / (‖⟪g₀ n, p⟫_ℂ‖ : ℂ)
  have hα_norm (n : Fin N) : ‖α n‖ = 1 := by simp [α, div_self (norm_ne_zero_iff.mpr (hgp_ne n))]
  let g_vec : Fin N → H := fun n ↦ α n • g₀ n
  have hg_ortho : Orthonormal ℂ g_vec := orthonormal_iff_ite.mpr fun i j ↦ by
    simp only [g_vec, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp g₀.orthonormal i j]
    split_ifs with hij
    · subst hij; rw [mul_one, mul_comm, Complex.conj_mul', hα_norm i]; norm_num
    · simp
  let g : OrthonormalBasis (Fin N) ℂ H := orthonormalBasisOfFinrankEq hdim hg_ortho
  have hg_coe : (g : Fin N → H) = g_vec := coe_orthonormalBasisOfFinrankEq hdim hg_ortho
  have hR_eq : R = diagCLM g lam := by
    rw [hR_eq0]; refine clm_ext_of_orthonormalBasis g fun n ↦ ?_
    rw [diagCLM_basis, congrFun hg_coe n]
    change diagCLM g₀ lam (α n • g₀ n) = (lam n : ℂ) • (α n • g₀ n)
    rw [map_smul, diagCLM_basis, smul_comm]
  have hp_eq : p = ∑ n : Fin N, (Real.sqrt (finiteBorgWeight lam μ n) : ℂ) • g n := by
    conv_lhs => rw [← g.sum_repr p]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [OrthonormalBasis.repr_apply_apply, congrFun hg_coe n]; congr 1
    simp only [g_vec, α, inner_smul_left, map_div₀, Complex.conj_ofReal]
    have hne := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hgp_ne n))
    rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _ hne, hc_eq n]
  exact ⟨g, f, hR_eq, hR₁_eq, hp_eq⟩

/-- **Finite-dimensional uniqueness of Borg operator triples.** -/
theorem areTriplesUnitarilyEquivalent_of_finiteDimensional {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [FiniteDimensional ℂ H']
    {N : ℕ} {lam μ : Fin N → ℝ} {R R₁ : H →L[ℂ] H} {p : H} {R' R₁' : H' →L[ℂ] H'} {p' : H'}
    (h : IsFiniteIntertwiningPair lam μ) (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁)
    (hker : LinearMap.ker (R : H →ₗ[ℂ] H) = ⊥)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p)
    (hlam : HasSimpleFiniteNonzeroEigenvalues R lam)
    (hμ : HasSimpleFiniteNonzeroEigenvalues R₁ μ) (hR' : IsSelfAdjoint R')
    (hR₁' : IsSelfAdjoint R₁') (hker' : LinearMap.ker (R' : H' →ₗ[ℂ] H') = ⊥)
    (hdiff' : R' ^ 2 - R₁' ^ 2 = InnerProductSpace.rankOne ℂ p' p')
    (hlam' : HasSimpleFiniteNonzeroEigenvalues R' lam)
    (hμ' : HasSimpleFiniteNonzeroEigenvalues R₁' μ) :
    Module.finrank ℂ H = N ∧ Module.finrank ℂ H' = N ∧
      AreTriplesUnitarilyEquivalent R R₁ p R' R₁' p' := by
  obtain ⟨hdim, g, f, hR_g, hR₁_f, hp_g⟩ :=
    exists_canonicalBases_of_finiteDimensional h hR hR₁ hker hdiff hlam hμ
  obtain ⟨hdim', g', f', hR'_g, hR₁'_f, hp'_g⟩ :=
    exists_canonicalBases_of_finiteDimensional h hR' hR₁' hker' hdiff' hlam' hμ'
  refine ⟨hdim, hdim', areTriplesUnitarilyEquivalent_iff.mpr ?_⟩
  let U : H ≃ₗᵢ[ℂ] H' := g.repr.trans g'.repr.symm
  have hUg (n : Fin N) : U (g n) = g' n := by simp [U]
  have hU_R : R' = (U : H →L[ℂ] H') ∘L R ∘L (U.symm : H' →L[ℂ] H) :=
    clm_ext_of_orthonormalBasis g' fun n ↦ by
      rw [hR'_g, hR_g, diagCLM_conj, diagCLM_basis, ← hUg n, ← OrthonormalBasis.map_apply,
        diagCLM_basis, OrthonormalBasis.map_apply, hUg n]
  have hU_p : p' = U p := by rw [hp'_g, hp_g, map_sum]; simp_rw [map_smul, hUg]
  refine ⟨U, hU_R, ?_, hU_p⟩
  let S₁ : H' →L[ℂ] H' := (U : H →L[ℂ] H') ∘L R₁ ∘L (U.symm : H' →L[ℂ] H)
  have hS₁_eq : S₁ = diagCLM (f.map U) μ := by dsimp [S₁]; rw [hR₁_f]; exact diagCLM_conj U f μ
  have hS₁_sq : R₁' ^ 2 = S₁ ^ 2 := ContinuousLinearMap.ext fun y ↦ by
    have hR'y (z : H') : R' z = U (R (U.symm z)) := by rw [hU_R]; rfl
    have h1 : (R₁' ^ 2) y = (R' ^ 2) y - ⟪p', y⟫_ℂ • p' := by
      rw [← sub_sub_cancel (R' ^ 2) (R₁' ^ 2), hdiff']; rfl
    have h2 : (R₁ ^ 2) (U.symm y) = (R ^ 2) (U.symm y) - ⟪p, U.symm y⟫_ℂ • p := by
      rw [← sub_sub_cancel (R ^ 2) (R₁ ^ 2), hdiff]; rfl
    have hin : ⟪p', y⟫_ℂ = ⟪p, U.symm y⟫_ℂ := by
      rw [hU_p, ← U.inner_map_map p (U.symm y), U.apply_symm_apply]
    rw [h1, sq, mul_apply_eq_comp, hR'y, hR'y, U.symm_apply_apply, hin, hU_p, ← map_smul,
      ← map_sub, ← mul_apply_eq_comp, ← sq, ← h2]
    simp [S₁, sq, mul_apply_eq_comp]
  refine clm_ext_of_orthonormalBasis f' fun m ↦ ?_
  rw [hR₁'_f, diagCLM_basis]
  have hmem : f' m ∈ Module.End.eigenspace (diagCLM (f.map U) (fun k ↦ μ k ^ 2) : Module.End ℂ H')
      ((μ m ^ 2 : ℝ) : ℂ) := Module.End.mem_eigenspace_iff.mpr <| by
    change (diagCLM (f.map U) fun k ↦ μ k ^ 2) (f' m) = _
    rw [← diagCLM_pow, ← hS₁_eq, ← hS₁_sq, hR₁'_f, diagCLM_pow, diagCLM_basis]
  rw [eigenspace_diagCLM_eq_span (f.map U) h.strictAnti_sq_mu.injective m,
    Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem; change _ = S₁ (f' m)
  rw [← hc, hS₁_eq, map_smul, diagCLM_basis, smul_comm]
end DiagonalOperatorsAndBorgModel

/-! ### Main finite-rank inverse spectral theorem and non-trivial kernel -/

section MainFiniteRankTheorem
local notation "ℓ²" => lp (fun _ : ℕ ↦ ℂ) 2

private lemma isSelfAdjoint_restrict_submodule {T : ℓ² →L[ℂ] ℓ²} (hT : IsSelfAdjoint T)
    {K : Submodule ℂ ℓ²} [CompleteSpace K] (hinv : ∀ x ∈ K, T x ∈ K) :
    IsSelfAdjoint (T.restrict hinv) := isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
  change ⟪T x.1, y.1⟫_ℂ = ⟪x.1, T y.1⟫_ℂ; rw [← adjoint_inner_left T, hT.adjoint_eq]
private lemma eq_constructedHankel_of_finiteRank {N : ℕ} {lam μ : Fin N → ℝ}
    (h : IsFiniteIntertwiningPair lam μ)
    {R R₁ : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    {p q : EuclideanSpace ℂ (Fin N)} (hR : IsSelfAdjoint R) (hR₁ : IsSelfAdjoint R₁)
    (hker : LinearMap.ker (R : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)) = ⊥)
    (hdiff : R ^ 2 - R₁ ^ 2 = InnerProductSpace.rankOne ℂ p p) (hp : p = R q)
    (hlam_R : HasSimpleFiniteNonzeroEigenvalues R lam)
    (hμ_R₁ : HasSimpleFiniteNonzeroEigenvalues R₁ μ)
    (hstab : IsAsymptoticallyStable (douglasSigmaAdj R R₁)) {Γ' : ℓ² →L[ℂ] ℓ²}
    (hsa' : IsSelfAdjoint Γ') (hfin' : (Γ' : ℓ² →ₗ[ℂ] ℓ²).IsFiniteRank) (hΓ' : IsHankel Γ')
    (hlam' : HasSimpleFiniteNonzeroEigenvalues Γ' lam)
    (hμ' : HasSimpleFiniteNonzeroEigenvalues (Γ' ∘L forwardShift) μ) :
    Γ' = constructedHankel R R₁ q hR hR₁ hker hdiff hp hstab := by
  let K' := (LinearMap.ker (Γ' : ℓ² →ₗ[ℂ] ℓ²))ᗮ
  let : CompleteSpace K' := Submodule.instOrthogonalCompleteSpace _
  let hinv' : ∀ x ∈ K', Γ' x ∈ K' := fun x _ ↦ apply_mem_orthogonal_ker_of_isSelfAdjoint hsa' x
  let hinv₁' : ∀ x ∈ K', (Γ' ∘L forwardShift) x ∈ K' :=
    fun x _ ↦ hΓ'.comp_forwardShift_apply_mem_orthogonal_ker hsa' x
  let R' : K' →L[ℂ] K' := Γ'.restrict hinv'
  let R₁' : K' →L[ℂ] K' := (Γ' ∘L forwardShift).restrict hinv₁'
  let p' : K' := ⟨Γ' (stdBasisVec 0), apply_mem_orthogonal_ker_of_isSelfAdjoint hsa' _⟩
  have hker' : LinearMap.ker (R' : K' →ₗ[ℂ] K') = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
    rw [LinearMap.mem_ker, coe_coe] at hx
    have hmem : x.1 ∈ LinearMap.ker (Γ' : ℓ² →ₗ[ℂ] ℓ²) ⊓ K' := ⟨congrArg Subtype.val hx, x.2⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem; exact Subtype.ext hmem
  obtain ⟨Q, hQ_fg, hQ_mem⟩ := LinearMap.isFiniteRank_iff_forall_mem.mp hfin'
  have : Module.Finite ℂ Q := Module.Finite.iff_fg.mpr hQ_fg
  let toQ : K' →ₗ[ℂ] Q :=
    { toFun := fun x ↦ ⟨Γ' x.1, hQ_mem x.1⟩,
      map_add' := fun x y ↦ Subtype.ext (map_add Γ' x.1 y.1),
      map_smul' := fun c x ↦ Subtype.ext (map_smul Γ' c x.1) }
  have : FiniteDimensional ℂ K' := FiniteDimensional.of_injective toQ fun x y hxy ↦ by
    have hval : Γ' x.1 = Γ' y.1 := congrArg Subtype.val hxy
    have hsub : x - y ∈ LinearMap.ker (R' : K' →ₗ[ℂ] K') := by
      rw [LinearMap.mem_ker, coe_coe, map_sub, sub_eq_zero]; exact Subtype.ext hval
    rwa [hker', Submodule.mem_bot, sub_eq_zero] at hsub
  have hdiff' : R' ^ 2 - R₁' ^ 2 = InnerProductSpace.rankOne ℂ p' p' :=
    ContinuousLinearMap.ext fun x ↦ Subtype.ext <| by
      have hsq1 : ((R' ^ 2) x : ℓ²) = (Γ' ^ 2) x.1 := by simp [R', sq, mul_apply_eq_comp]
      have hsq2 : ((R₁' ^ 2) x : ℓ²) = ((Γ' ∘L forwardShift) ^ 2) x.1 := by
        simp [R₁', sq, mul_apply_eq_comp]
      change ((R' ^ 2) x : ℓ²) - ((R₁' ^ 2) x : ℓ²) = ⟪p', x⟫_ℂ • p'.1
      rw [hsq1, hsq2, hΓ'.comp_forwardShift_sq hsa', sub_apply, InnerProductSpace.rankOne_apply,
        sub_sub_cancel]; rfl
  have hΓ₁_conj : Γ' ∘L forwardShift = K'.subtypeL ∘L R₁' ∘L K'.subtypeL† :=
    eq_subtypeL_conj_of_ker_orthogonal hinv₁' fun x ↦
      hΓ'.ker_le_ker_comp_forwardShift (orth_ker_starProj_mem_ker Γ' x)
  have hμ_R₁' : HasSimpleFiniteNonzeroEigenvalues R₁' μ := by
    rw [hΓ₁_conj] at hμ'
    exact (hasSimpleFiniteNonzeroEigenvalues_leftInv_conj_iff
      (adjoint_subtypeL_apply_coe K')).mp hμ'
  obtain ⟨_, _, htr⟩ := areTriplesUnitarilyEquivalent_of_finiteDimensional h hR hR₁ hker hdiff
    hlam_R hμ_R₁ (isSelfAdjoint_restrict_submodule hsa' hinv')
    (isSelfAdjoint_restrict_submodule (hΓ'.isSelfAdjoint_comp_forwardShift hsa') hinv₁')
    hker' hdiff' ((hasSimpleFiniteNonzeroEigenvalues_restrict_orthogonal_ker_iff hsa').mpr hlam')
    hμ_R₁'
  obtain ⟨U, hUR, hUR₁, _⟩ := areTriplesUnitarilyEquivalent_iff.mp htr
  exact eq_constructedHankel_of_isHankelCoreUnitary hR hR₁ hker hdiff hp hstab hΓ'
    (isHankelCoreUnitary_iff.mpr ⟨hinv', hinv₁', hUR, hUR₁⟩)

/-- **Existence and uniqueness of a finite-rank self-adjoint Hankel operator with prescribed
intertwining eigenvalues.** -/
theorem existsUnique_finiteRank_hankel_of_isFiniteIntertwiningPair
    {N : ℕ} {lam μ : Fin N → ℝ} (h : IsFiniteIntertwiningPair lam μ) :
    ∃! Γ : ℓ² →L[ℂ] ℓ², IsSelfAdjoint Γ ∧ (Γ : ℓ² →ₗ[ℂ] ℓ²).IsFiniteRank ∧ IsHankel Γ ∧
      HasSimpleFiniteNonzeroEigenvalues Γ lam ∧
      HasSimpleFiniteNonzeroEigenvalues (Γ ∘L forwardShift) μ := by
  obtain ⟨R, R₁, p, q, hR, hR₁, hker, hdiff, hp, _, hlam_R, hμ_R₁, hstab⟩ :=
    exists_finiteBorgModel h
  let Γ₀ := constructedHankel R R₁ q hR hR₁ hker hdiff hp hstab
  let V₀ := constructedHankelUnitary R R₁ q hR hR₁ hker hdiff hp hstab
  have hΓ₀ : IsHankel Γ₀ := isHankel_constructedHankel hR hR₁ hker hdiff hp hstab
  have hsa₀ : IsSelfAdjoint Γ₀ := isSelfAdjoint_constructedHankel hR hR₁ hker hdiff hp hstab
  have hV₀ : IsHankelCoreUnitary Γ₀ R R₁ V₀ :=
    isHankelCoreUnitary_constructedHankel hR hR₁ hker hdiff hp hstab
  let K₀ := (LinearMap.ker (Γ₀ : ℓ² →ₗ[ℂ] ℓ²))ᗮ
  let : CompleteSpace K₀ := Submodule.instOrthogonalCompleteSpace _
  have : FiniteDimensional ℂ K₀ :=
    FiniteDimensional.of_injective V₀.symm.toLinearEquiv.toLinearMap V₀.symm.injective
  have hfin₀ : (Γ₀ : ℓ² →ₗ[ℂ] ℓ²).IsFiniteRank := LinearMap.isFiniteRank_iff_forall_mem.mpr
    ⟨K₀, Module.Finite.iff_fg.mp inferInstance, fun x ↦
      apply_mem_orthogonal_ker_of_isSelfAdjoint hsa₀ x⟩
  have hΓ₀_eq : Γ₀ = K₀.subtypeL ∘L ((V₀ : _ →L[ℂ] K₀) ∘L R ∘L (V₀.symm : K₀ →L[ℂ] _)) ∘L
      K₀.subtypeL† := by rw [show Γ₀ = _ from hV₀.eq_subtypeL_conj]; ext; rfl
  have hΓ₀_S_eq : Γ₀ ∘L forwardShift =
      K₀.subtypeL ∘L ((V₀ : _ →L[ℂ] K₀) ∘L R₁ ∘L (V₀.symm : K₀ →L[ℂ] _)) ∘L K₀.subtypeL† := by
    rw [show Γ₀ ∘L forwardShift = _ from hV₀.comp_forwardShift_eq_subtypeL_conj hΓ₀]; ext; rfl
  have hlam₀ : HasSimpleFiniteNonzeroEigenvalues Γ₀ lam := by
    rw [hΓ₀_eq]; exact (hasSimpleFiniteNonzeroEigenvalues_leftInv_conj_iff
      (adjoint_subtypeL_apply_coe K₀)).mpr ((hasSimpleFiniteNonzeroEigenvalues_conj_iff V₀).mpr
        hlam_R)
  have hμ₀ : HasSimpleFiniteNonzeroEigenvalues (Γ₀ ∘L forwardShift) μ := by
    rw [hΓ₀_S_eq]; exact (hasSimpleFiniteNonzeroEigenvalues_leftInv_conj_iff
      (adjoint_subtypeL_apply_coe K₀)).mpr ((hasSimpleFiniteNonzeroEigenvalues_conj_iff V₀).mpr
        hμ_R₁)
  exact ⟨Γ₀, ⟨hsa₀, hfin₀, hΓ₀, hlam₀, hμ₀⟩, fun _ ⟨hsa', hfin', hΓ', hlam', hμ'⟩ ↦
    eq_constructedHankel_of_finiteRank h hR hR₁ hker hdiff hp hlam_R hμ_R₁ hstab hsa' hfin' hΓ'
      hlam' hμ'⟩

/-- **Non-triviality of the kernel.** Every finite-rank self-adjoint Hankel operator realizing a
finite intertwining pair `(lam, μ)` has non-trivial kernel `ker Γ ≠ ⊥`. -/
theorem ker_ne_bot_of_finiteRank_hankel {N : ℕ} {lam μ : Fin N → ℝ} {Γ : ℓ² →L[ℂ] ℓ²}
    (h : IsFiniteIntertwiningPair lam μ) (hsa : IsSelfAdjoint Γ)
    (hfin : (Γ : ℓ² →ₗ[ℂ] ℓ²).IsFiniteRank) (hΓ : IsHankel Γ)
    (hlam : HasSimpleFiniteNonzeroEigenvalues Γ lam)
    (hμ : HasSimpleFiniteNonzeroEigenvalues (Γ ∘L forwardShift) μ) :
    LinearMap.ker (Γ : ℓ² →ₗ[ℂ] ℓ²) ≠ ⊥ := by
  obtain ⟨R, R₁, p, q, hR, hR₁, hker, hdiff, hp, _, hlam_R, hμ_R₁, hstab⟩ :=
    exists_finiteBorgModel h
  rw [eq_constructedHankel_of_finiteRank h hR hR₁ hker hdiff hp hlam_R hμ_R₁ hstab hsa hfin hΓ hlam
    hμ]
  intro hbot
  have hsurj : Function.Surjective (R : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)) :=
    LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker)
  exact ((ker_constructedHankel_eq_bot_iff hR hR₁ hker hdiff hp hstab).mp hbot).2 (hsurj q)

private lemma existsUnique_with_ker_ne_bot {N : ℕ} {lam μ : Fin N → ℝ}
    (h : IsFiniteIntertwiningPair lam μ) :
    IsFiniteIntertwiningPair lam μ ∧ ∃! Γ : ℓ² →L[ℂ] ℓ², IsSelfAdjoint Γ ∧
      (Γ : ℓ² →ₗ[ℂ] ℓ²).IsFiniteRank ∧ IsHankel Γ ∧ HasSimpleFiniteNonzeroEigenvalues Γ lam ∧
      HasSimpleFiniteNonzeroEigenvalues (Γ ∘L forwardShift) μ ∧
      LinearMap.ker (Γ : ℓ² →ₗ[ℂ] ℓ²) ≠ ⊥ := by
  obtain ⟨Γ, ⟨hsa, hfin, hΓ, hlam, hμ⟩, huniq⟩ :=
    existsUnique_finiteRank_hankel_of_isFiniteIntertwiningPair h
  exact ⟨h, Γ, ⟨hsa, hfin, hΓ, hlam, hμ, ker_ne_bot_of_finiteRank_hankel h hsa hfin hΓ hlam hμ⟩,
    fun Γ' ⟨hsa', hfin', hΓ', hlam', hμ', _⟩ ↦ huniq Γ' ⟨hsa', hfin', hΓ', hlam', hμ'⟩⟩

/-- Concrete rank-`2` witness with `μ 1 = 0` (`lam = ![4, 2]`, `μ = ![3, 0]`). -/
theorem existsUnique_finiteRank_hankel_example_zero_mu :
    IsFiniteIntertwiningPair (![4, 2] : Fin 2 → ℝ) ![3, 0] ∧ ∃! Γ : ℓ² →L[ℂ] ℓ²,
      IsSelfAdjoint Γ ∧ (Γ : ℓ² →ₗ[ℂ] ℓ²).IsFiniteRank ∧ IsHankel Γ ∧
      HasSimpleFiniteNonzeroEigenvalues Γ (![4, 2] : Fin 2 → ℝ) ∧
      HasSimpleFiniteNonzeroEigenvalues (Γ ∘L forwardShift) (![3, 0] : Fin 2 → ℝ) ∧
      LinearMap.ker (Γ : ℓ² →ₗ[ℂ] ℓ²) ≠ ⊥ :=
  existsUnique_with_ker_ne_bot ⟨fun k ↦ by fin_cases k <;> norm_num,
    fun k hk ↦ by match k, hk with | 0, _ => norm_num⟩

/-- Concrete rank-`2` witness with all `μ k ≠ 0` (`lam = ![4, 2]`, `μ = ![3, 1]`). -/
theorem existsUnique_finiteRank_hankel_example_nonzero_mu :
    IsFiniteIntertwiningPair (![4, 2] : Fin 2 → ℝ) ![3, 1] ∧ ∃! Γ : ℓ² →L[ℂ] ℓ²,
      IsSelfAdjoint Γ ∧ (Γ : ℓ² →ₗ[ℂ] ℓ²).IsFiniteRank ∧ IsHankel Γ ∧
      HasSimpleFiniteNonzeroEigenvalues Γ (![4, 2] : Fin 2 → ℝ) ∧
      HasSimpleFiniteNonzeroEigenvalues (Γ ∘L forwardShift) (![3, 1] : Fin 2 → ℝ) ∧
      LinearMap.ker (Γ : ℓ² →ₗ[ℂ] ℓ²) ≠ ⊥ :=
  existsUnique_with_ker_ne_bot ⟨fun k ↦ by fin_cases k <;> norm_num,
    fun k hk ↦ by match k, hk with | 0, _ => norm_num⟩

end MainFiniteRankTheorem
end Papers.arxiv_2203_10650
end
