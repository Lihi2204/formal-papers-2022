module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Aguilera, C. Cabrelli, D. Carbajal, V.
   Paternostro, "Frames by orbits of two operators that commute", arXiv:2206.11660,
   https://arxiv.org/abs/2206.11660, DOI: https://doi.org/10.1016/j.acha.2023.04.006. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11660.BilateralIterations

/-!
# Bilateral Synthesis Operator and Frame-, Parseval-, and Riesz-Tuple Characterizations

Formalizes the multi-generator bilateral synthesis operator and characterizations of bilateral
frame-tuples, Parseval-tuples, and Riesz-tuples in Section 3.3 (Theorem 3.13, Corollary 3.15, and
Proposition 3.16) of Aguilera, Cabrelli, Carbajal, and Paternostro, *Frames by orbits of two
operators that commute* (`arXiv:2206.11660`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_11660.bilateralSynthesisCLM`: bilateral synthesis operator on
  $L^2(\mathbb{T}^2, \ell^2(I))$ for bilateral Bessel families.
* `Papers.arxiv_2206_11660.isBilateralFrame_iff_exists_isBilateralBasicSubspace`,
  `Papers.arxiv_2206_11660.isBilateralFrame_iff_existsUnique_isBilateralBasicSubspace`:
  characterization of bilateral frame-tuples (Theorem 3.13).
* `Papers.arxiv_2206_11660.isBilateralParseval_iff_exists_areUnitarilyEquivalent_bilateralBasic`,
  `isBilateralParseval_iff_existsUnique_areUnitarilyEquivalent_bilateralBasic`:
  bilateral Parseval-tuple characterization (Corollary 3.15).
* `Papers.arxiv_2206_11660.isBilateralRiesz_iff_areSimilar_torusShift`: bilateral Riesz-tuple
  characterization (Proposition 3.16).

## Source correspondence

* `main.tex` (`arXiv:2206.11660`):
  * Section 3.3 (bilateral synthesis operator): `Papers.arxiv_2206_11660.bilateralSynthesisCLM`.
  * Theorem 3.13:
    `Papers.arxiv_2206_11660.isBilateralFrame_iff_exists_isBilateralBasicSubspace`,
    `Papers.arxiv_2206_11660.isBilateralFrame_iff_existsUnique_isBilateralBasicSubspace`.
  * Corollary 3.15:
    `Papers.arxiv_2206_11660.isBilateralParseval_iff_exists_areUnitarilyEquivalent_bilateralBasic`.
  * Proposition 3.16:
    `Papers.arxiv_2206_11660.isBilateralRiesz_iff_areSimilar_torusShift`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_11660

open MeasureTheory Filter Submodule InnerProductSpace UnitAddTorus
open VectorHardy hiding hardySubmodule HardySpace mem_hardySubmodule_iff isClosed_hardySubmodule
open scoped ComplexConjugate ENNReal InnerProductSpace

/-! ### 1. Bilateral Synthesis Operator and Frame-Tuple Characterization -/

section BilateralImplications

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {T L : H →L[ℂ] H} {hT : IsUnit T} {hL : IsUnit L} {w : I → H}

/-- Frame-tuple implies Bessel-tuple in the bilateral setting. -/
theorem IsBilateralFrame.isBilateralBessel (hf : IsBilateralFrame T hT L hL w) :
    IsBilateralBessel T hT L hL w := by
  rcases isBilateralFrame_iff.mp hf with ⟨A, B, hframe⟩
  exact isBilateralBessel_iff.mpr ⟨B, hframe.isBesselFamily⟩

/-- Riesz-tuple implies Bessel-tuple in the bilateral setting. -/
theorem IsBilateralRiesz.isBilateralBessel (hr : IsBilateralRiesz T hT L hL w) :
    IsBilateralBessel T hT L hL w := by
  rcases isBilateralRiesz_iff.mp hr with ⟨A, B, hriesz⟩
  rcases isRieszBasis_iff.mp hriesz with ⟨hrseq, _⟩
  exact isBilateralBessel_iff.mpr ⟨B, hrseq.isBesselFamily⟩

/-- Parseval-tuple implies frame-tuple in the bilateral setting. -/
theorem IsBilateralParseval.isBilateralFrame (hp : IsBilateralParseval T hT L hL w) :
    IsBilateralFrame T hT L hL w :=
  isBilateralFrame_iff.mpr ⟨1, 1, isParsevalFrame_iff.mp (isBilateralParseval_iff.mp hp)⟩

end BilateralImplications

section BilateralSynthesis

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T L : H →L[ℂ] H} {hT : IsUnit T} {hL : IsUnit L} {w : I → H}

/-- Riesz-tuple implies frame-tuple in the bilateral setting. -/
theorem IsBilateralRiesz.isBilateralFrame (hr : IsBilateralRiesz T hT L hL w) :
    IsBilateralFrame T hT L hL w := by
  rcases isBilateralRiesz_iff.mp hr with ⟨A, B, hriesz⟩
  exact isBilateralFrame_iff.mpr ⟨A, B, hriesz.isHilbertFrame⟩

/-- The bilateral synthesis operator $C : L^2(\mathbb{T}^2, \ell^2(I)) \to \mathcal{H}$ sending
$f \mapsto \sum_{k,j,i} \langle f, U_1^k U_2^j \varepsilon_i \rangle T^k L^j w_i$
(Section 3.3). -/
def bilateralSynthesisCLM (hb : IsBilateralBessel T hT L hL w) : L2TorusSeq I →L[ℂ] H :=
  (Classical.choose_spec (isBilateralBessel_iff.mp hb)).synthesisCLM ∘L
    (torusHilbertBasis I).repr.toContinuousLinearEquiv.toContinuousLinearMap

theorem bilateralSynthesisCLM_def (hb : IsBilateralBessel T hT L hL w) :
    bilateralSynthesisCLM hb =
      (Classical.choose_spec (isBilateralBessel_iff.mp hb)).synthesisCLM ∘L
        (torusHilbertBasis I).repr.toContinuousLinearEquiv.toContinuousLinearMap := by
  rfl

/-- Unconditional `HasSum` expansion of the bilateral synthesis operator on
$L^2(\mathbb{T}^2, \ell^2(I))$. -/
theorem hasSum_bilateralSynthesisCLM (hb : IsBilateralBessel T hT L hL w) (f : L2TorusSeq I) :
    HasSum (fun p : ℤ × ℤ × I ↦ ⟪torusHilbertBasis I p, f⟫_ℂ • bilateralOrbit T hT L hL w p)
      (bilateralSynthesisCLM hb f) := by
  rw [bilateralSynthesisCLM_def, ContinuousLinearMap.comp_apply]
  have hs := (Classical.choose_spec (isBilateralBessel_iff.mp hb)).hasSum_synthesisCLM
    ((torusHilbertBasis I).repr f)
  simp only [(torusHilbertBasis I).repr_apply_apply] at hs
  exact hs

/-- Unconditional `tsum` formula for the bilateral synthesis operator. -/
theorem bilateralSynthesisCLM_apply_eq_tsum (hb : IsBilateralBessel T hT L hL w)
    (f : L2TorusSeq I) :
    bilateralSynthesisCLM hb f =
      ∑' p : ℤ × ℤ × I, ⟪torusHilbertBasis I p, f⟫_ℂ • bilateralOrbit T hT L hL w p :=
  (hasSum_bilateralSynthesisCLM hb f).tsum_eq.symm

/-- Action of `bilateralSynthesisCLM` on the shift-orbit Hilbert basis
$U_1^k U_2^j \varepsilon_i$. -/
theorem bilateralSynthesisCLM_basis (hb : IsBilateralBessel T hT L hL w) (k j : ℤ) (i : I) :
    bilateralSynthesisCLM hb (torusHilbertBasis I (k, j, i)) =
      zpowCLM T hT k (zpowCLM L hL j (w i)) := by
  classical
  rw [bilateralSynthesisCLM_def, ContinuousLinearMap.comp_apply]
  change (Classical.choose_spec (isBilateralBessel_iff.mp hb)).synthesisCLM
    ((torusHilbertBasis I).repr (torusHilbertBasis I (k, j, i))) = _
  rw [(torusHilbertBasis I).repr_self,
    (Classical.choose_spec (isBilateralBessel_iff.mp hb)).synthesisCLM_single]
  simp [bilateralOrbit_apply]

/-- Action of `bilateralSynthesisCLM` on `U_1^k U_2^j ε_i` in shifted form. -/
@[simp, grind =]
theorem bilateralSynthesisCLM_torusShiftPow (hb : IsBilateralBessel T hT L hL w)
    (k j : ℤ) (i : I) :
    bilateralSynthesisCLM hb
        (torusShiftPow (d := Fin 2) 0 k
          (torusShiftPow (d := Fin 2) 1 j (constTorusLp (seqBasis I i)))) =
      zpowCLM T hT k (zpowCLM L hL j (w i)) := by
  rw [← torusHilbertBasis_apply, bilateralSynthesisCLM_basis]

/-- Action of `bilateralSynthesisCLM` on the constant generator vector $\varepsilon_i$. -/
theorem bilateralSynthesisCLM_constTorusLp (hb : IsBilateralBessel T hT L hL w) (i : I) :
    bilateralSynthesisCLM hb (constTorusLp (seqBasis I i)) = w i := by
  have h00 : constTorusLp (seqBasis I i) = torusHilbertBasis I (0, 0, i) := by
    rw [torusHilbertBasis_apply, torusShiftPow_zero, torusShiftPow_zero,
      one_apply_eq_self, one_apply_eq_self]
  rw [h00, bilateralSynthesisCLM_basis, zpowCLM_zero, zpowCLM_zero,
    one_apply_eq_self, one_apply_eq_self]

/-- Intertwining $T C = C U_1$ for the bilateral synthesis operator. -/
theorem comp_torusShift₀_bilateralSynthesisCLM (hb : IsBilateralBessel T hT L hL w) :
    T ∘L bilateralSynthesisCLM hb =
      bilateralSynthesisCLM hb ∘L
        torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 0 := by
  refine ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (torusHilbertBasis I).dense_span) ?_
  rintro _ ⟨⟨k, j, i⟩, rfl⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    bilateralSynthesisCLM_basis]
  have hU : torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 0
      (torusHilbertBasis I (k, j, i)) = torusHilbertBasis I (k + 1, j, i) := by
    rw [torusHilbertBasis_apply, torusHilbertBasis_apply, ← torusShiftPow_one,
      ← ContinuousLinearMap.comp_apply, torusShiftPow_comp_torusShiftPow, add_comm 1 k]
  rw [hU, bilateralSynthesisCLM_basis]
  have hTk := congrArg (fun A : H →L[ℂ] H ↦ A (zpowCLM L hL j (w i))) (zpowCLM_add T hT 1 k)
  rw [zpowCLM_one, ContinuousLinearMap.comp_apply] at hTk
  rw [add_comm k 1, hTk]

/-- Intertwining $L C = C U_2$ for the bilateral synthesis operator when $T$ and $L$ commute. -/
theorem comp_torusShift₁_bilateralSynthesisCLM (hb : IsBilateralBessel T hT L hL w)
    (hComm : Commute T L) :
    L ∘L bilateralSynthesisCLM hb =
      bilateralSynthesisCLM hb ∘L
        torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 1 := by
  refine ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (torusHilbertBasis I).dense_span) ?_
  rintro _ ⟨⟨k, j, i⟩, rfl⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    bilateralSynthesisCLM_basis]
  have hU : torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 1
      (torusHilbertBasis I (k, j, i)) = torusHilbertBasis I (k, j + 1, i) := by
    rw [torusHilbertBasis_apply, torusHilbertBasis_apply, ← torusShiftPow_one]
    have hcommU :
        torusShiftPow (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 1 1 ∘L torusShiftPow 0 k =
          torusShiftPow 0 k ∘L torusShiftPow 1 1 :=
      (commute_torusShiftPow (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 1 0 1 k).eq
    have h1 := congrArg (fun A : L2TorusSeq I →L[ℂ] L2TorusSeq I ↦
        A (torusShiftPow (d := Fin 2) 1 j (constTorusLp (seqBasis I i)))) hcommU
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at h1
    rw [h1, ← ContinuousLinearMap.comp_apply (torusShiftPow 1 1) (torusShiftPow 1 j),
      torusShiftPow_comp_torusShiftPow, add_comm 1 j]
  rw [hU, bilateralSynthesisCLM_basis]
  have hcommL : L (zpowCLM T hT k (zpowCLM L hL j (w i))) =
      zpowCLM T hT k (L (zpowCLM L hL j (w i))) :=
    (congrArg (fun A : H →L[ℂ] H ↦ A (zpowCLM L hL j (w i)))
      (commute_zpowCLM_left hT hComm k).eq).symm
  have hLj := congrArg (fun A : H →L[ℂ] H ↦ A (w i)) (zpowCLM_add L hL 1 j)
  rw [zpowCLM_one, ContinuousLinearMap.comp_apply] at hLj
  rw [hcommL, add_comm j 1, hLj]

/-- Integer-power intertwining $T^k C = C U_1^k$ for the bilateral synthesis operator. -/
theorem comp_torusShiftPow₀_bilateralSynthesisCLM (hb : IsBilateralBessel T hT L hL w) (k : ℤ) :
    zpowCLM T hT k ∘L bilateralSynthesisCLM hb =
      bilateralSynthesisCLM hb ∘L
        torusShiftPow (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 0 k := by
  rw [← zpowCLM_torusShift_eq_torusShiftPow]
  exact intertwine_zpowCLM (isUnit_torusShift 0) hT (bilateralSynthesisCLM hb)
    (comp_torusShift₀_bilateralSynthesisCLM hb) k

/-- Integer-power intertwining $L^j C = C U_2^j$ for the bilateral synthesis operator. -/
theorem comp_torusShiftPow₁_bilateralSynthesisCLM (hb : IsBilateralBessel T hT L hL w)
    (hComm : Commute T L) (j : ℤ) :
    zpowCLM L hL j ∘L bilateralSynthesisCLM hb =
      bilateralSynthesisCLM hb ∘L
        torusShiftPow (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 1 j := by
  rw [← zpowCLM_torusShift_eq_torusShiftPow]
  exact intertwine_zpowCLM (isUnit_torusShift 1) hL (bilateralSynthesisCLM hb)
    (comp_torusShift₁_bilateralSynthesisCLM hb hComm) j

/-- Adjoint intertwining $T^{-1} C = C U_1^*$ for the bilateral synthesis operator. -/
theorem comp_adjoint_torusShift₀_bilateralSynthesisCLM (hb : IsBilateralBessel T hT L hL w) :
    zpowCLM T hT (-1) ∘L bilateralSynthesisCLM hb =
      bilateralSynthesisCLM hb ∘L
        (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 0).adjoint := by
  rw [adjoint_torusShift]
  exact comp_torusShiftPow₀_bilateralSynthesisCLM hb (-1)

/-- Adjoint intertwining $L^{-1} C = C U_2^*$ for the bilateral synthesis operator. -/
theorem comp_adjoint_torusShift₁_bilateralSynthesisCLM (hb : IsBilateralBessel T hT L hL w)
    (hComm : Commute T L) :
    zpowCLM L hL (-1) ∘L bilateralSynthesisCLM hb =
      bilateralSynthesisCLM hb ∘L
        (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 1).adjoint := by
  rw [adjoint_torusShift]
  exact comp_torusShiftPow₁_bilateralSynthesisCLM hb hComm (-1)

/-- For commuting $T$ and $L$, $(\ker C)^\perp$ is reducing for $U_1$ and $U_2$, hence is a
bilateral basic subspace. -/
theorem ker_bilateralSynthesisCLM_orthogonal_isBilateralBasicSubspace
    (hb : IsBilateralBessel T hT L hL w) (hComm : Commute T L) :
    IsBilateralBasicSubspace ((ClosedSubmodule.comap (bilateralSynthesisCLM hb) ⊥)ᗮ) := by
  let K : ClosedSubmodule ℂ (L2TorusSeq I) := ClosedSubmodule.comap (bilateralSynthesisCLM hb) ⊥
  rw [isBilateralBasicSubspace_iff]
  change (Kᗮ).toSubmodule.IsReducing _ ∧ (Kᗮ).toSubmodule.IsReducing _
  rw [ClosedSubmodule.toSubmodule_orthogonal_eq, Submodule.isReducing_orthogonal_iff,
    Submodule.isReducing_orthogonal_iff,
    ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint,
    ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint]
  refine ⟨⟨(Module.End.mem_invtSubmodule _).mpr fun f hf ↦ ?_,
      (Module.End.mem_invtSubmodule _).mpr fun f hf ↦ ?_⟩,
    ⟨(Module.End.mem_invtSubmodule _).mpr fun f hf ↦ ?_,
      (Module.End.mem_invtSubmodule _).mpr fun f hf ↦ ?_⟩⟩
  · change torusShift (d := Fin 2) 0 f ∈ K
    change f ∈ K at hf
    rw [ClosedSubmodule.mem_comap, ClosedSubmodule.mem_bot] at hf ⊢
    have h := congrArg (fun A : L2TorusSeq I →L[ℂ] H ↦ A f)
      (comp_torusShift₀_bilateralSynthesisCLM hb)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at h
    rw [← h, hf, map_zero]
  · change (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 0).adjoint f ∈ K
    change f ∈ K at hf
    rw [ClosedSubmodule.mem_comap, ClosedSubmodule.mem_bot] at hf ⊢
    have h := congrArg (fun A : L2TorusSeq I →L[ℂ] H ↦ A f)
      (comp_adjoint_torusShift₀_bilateralSynthesisCLM hb)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at h
    rw [← h, hf, map_zero]
  · change torusShift (d := Fin 2) 1 f ∈ K
    change f ∈ K at hf
    rw [ClosedSubmodule.mem_comap, ClosedSubmodule.mem_bot] at hf ⊢
    have h := congrArg (fun A : L2TorusSeq I →L[ℂ] H ↦ A f)
      (comp_torusShift₁_bilateralSynthesisCLM hb hComm)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at h
    rw [← h, hf, map_zero]
  · change (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 1).adjoint f ∈ K
    change f ∈ K at hf
    rw [ClosedSubmodule.mem_comap, ClosedSubmodule.mem_bot] at hf ⊢
    have h := congrArg (fun A : L2TorusSeq I →L[ℂ] H ↦ A f)
      (comp_adjoint_torusShift₁_bilateralSynthesisCLM hb hComm)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at h
    rw [← h, hf, map_zero]

private lemma surjective_bilateralSynthesisCLM_of_isBilateralFrame
    (hf : IsBilateralFrame T hT L hL w) :
    Function.Surjective (bilateralSynthesisCLM hf.isBilateralBessel) := by
  intro y
  rcases isBilateralFrame_iff.mp hf with ⟨A, B, hframe⟩
  let c := hframe.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM y
  let f : L2TorusSeq I := (torusHilbertBasis I).repr.symm c
  refine ⟨f, ?_⟩
  have hs₁ :=
    (Classical.choose_spec (isBilateralBessel_iff.mp hf.isBilateralBessel)).hasSum_synthesisCLM c
  have hs₂ := hframe.isBesselFamily.hasSum_synthesisCLM c
  have hsyn_eq : (Classical.choose_spec
      (isBilateralBessel_iff.mp hf.isBilateralBessel)).synthesisCLM c =
      hframe.isBesselFamily.synthesisCLM c := hs₁.unique hs₂
  rw [bilateralSynthesisCLM_def, ContinuousLinearMap.comp_apply]
  change (Classical.choose_spec
    (isBilateralBessel_iff.mp hf.isBilateralBessel)).synthesisCLM
    ((torusHilbertBasis I).repr ((torusHilbertBasis I).repr.symm c)) = y
  rw [LinearIsometryEquiv.apply_symm_apply, hsyn_eq]
  exact hframe.synthesisCLM_dualFamily_analysisCLM y

private lemma bilateralSynthesisCLM_orthogonalProjectionOnto_ker_orth
    (hb : IsBilateralBessel T hT L hL w) (f : L2TorusSeq I) :
    let K : ClosedSubmodule ℂ (L2TorusSeq I) := ClosedSubmodule.comap (bilateralSynthesisCLM hb) ⊥
    bilateralSynthesisCLM hb ((Kᗮ).toSubmodule.orthogonalProjectionOnto f : L2TorusSeq I) =
      bilateralSynthesisCLM hb f := by
  intro K
  have hsub : f - ((Kᗮ).toSubmodule.orthogonalProjectionOnto f : L2TorusSeq I) ∈ K := by
    have horth := Submodule.sub_starProjection_mem_orthogonal (K := (Kᗮ).toSubmodule) f
    rw [← ClosedSubmodule.toSubmodule_orthogonal_eq, ClosedSubmodule.orthogonal_orthogonal_eq]
      at horth
    exact horth
  rw [ClosedSubmodule.mem_comap, ClosedSubmodule.mem_bot, map_sub, sub_eq_zero] at hsub
  exact hsub.symm

/-- **Theorem 3.13**: for invertible commuting operators $T, L \in \mathcal{B}(\mathcal{H})$,
a tuple $(\mathcal{H}, T, L, \{w_i\}_{i \in I})$ is a bilateral frame-tuple iff it is similar to
a bilateral basic tuple. -/
theorem isBilateralFrame_iff_exists_isBilateralBasicSubspace (hComm : Commute T L) :
    IsBilateralFrame T hT L hL w ↔
      ∃ (N : ClosedSubmodule ℂ (L2TorusSeq I)) (hN : IsBilateralBasicSubspace N),
        AreSimilar T L w (bilateralBasicShift₀ N hN) (bilateralBasicShift₁ N hN)
          (bilateralBasicGen N) := by
  constructor
  · intro hf
    have hb := hf.isBilateralBessel
    let K : ClosedSubmodule ℂ (L2TorusSeq I) := ClosedSubmodule.comap (bilateralSynthesisCLM hb) ⊥
    let N : ClosedSubmodule ℂ (L2TorusSeq I) := Kᗮ
    have hN : IsBilateralBasicSubspace N :=
      ker_bilateralSynthesisCLM_orthogonal_isBilateralBasicSubspace hb hComm
    let C_N : N →L[ℂ] H := (bilateralSynthesisCLM hb).comp N.toSubmodule.subtypeL
    have hker : C_N.ker = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
      have hxK : (x : L2TorusSeq I) ∈ K := by
        rw [ClosedSubmodule.mem_comap, ClosedSubmodule.mem_bot]
        exact hx
      apply Subtype.ext
      have hmem : (x : L2TorusSeq I) ∈ (K ⊓ Kᗮ) := ⟨hxK, x.2⟩
      rwa [ClosedSubmodule.inf_orthogonal_eq_bot, ClosedSubmodule.mem_bot] at hmem
    have hrange : C_N.range = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro y
      obtain ⟨f, rfl⟩ := surjective_bilateralSynthesisCLM_of_isBilateralFrame hf y
      refine ⟨N.toSubmodule.orthogonalProjectionOnto f, ?_⟩
      exact bilateralSynthesisCLM_orthogonalProjectionOnto_ker_orth hb f
    let Φ : N ≃L[ℂ] H := ContinuousLinearEquiv.ofBijective C_N hker hrange
    have hΦ : ∀ x : N, Φ x = bilateralSynthesisCLM hb (x : L2TorusSeq I) := fun _ ↦ rfl
    have hgen : ∀ i : I, Φ (bilateralBasicGen N i) = w i := fun i ↦ by
      have hb1 := hΦ (bilateralBasicGen N i)
      rw [coe_bilateralBasicGen_apply] at hb1
      have horth : bilateralSynthesisCLM hb
          (N.toSubmodule.starProjection (constTorusLp (seqBasis I i))) =
          bilateralSynthesisCLM hb (constTorusLp (seqBasis I i)) :=
        bilateralSynthesisCLM_orthogonalProjectionOnto_ker_orth hb (constTorusLp (seqBasis I i))
      exact hb1.trans (horth.trans (bilateralSynthesisCLM_constTorusLp hb i))
    have hS0 : T ∘L Φ.toContinuousLinearMap =
        Φ.toContinuousLinearMap ∘L bilateralBasicShift₀ N hN := by
      ext x
      exact (congrArg T (hΦ x)).trans
        ((congrArg (fun A : L2TorusSeq I →L[ℂ] H ↦ A (x : L2TorusSeq I))
            (comp_torusShift₀_bilateralSynthesisCLM hb)).trans
          ((congrArg (bilateralSynthesisCLM hb)
              (coe_bilateralBasicShift₀_apply N hN x).symm).trans
            (hΦ _).symm))
    have hS1 : L ∘L Φ.toContinuousLinearMap =
        Φ.toContinuousLinearMap ∘L bilateralBasicShift₁ N hN := by
      ext x
      exact (congrArg L (hΦ x)).trans
        ((congrArg (fun A : L2TorusSeq I →L[ℂ] H ↦ A (x : L2TorusSeq I))
            (comp_torusShift₁_bilateralSynthesisCLM hb hComm)).trans
          ((congrArg (bilateralSynthesisCLM hb)
              (coe_bilateralBasicShift₁_apply N hN x).symm).trans
            (hΦ _).symm))
    exact ⟨N, hN, (areSimilar_iff.mpr ⟨Φ, hgen, hS0, hS1⟩).symm⟩
  · rintro ⟨N, hN, hSim⟩
    exact (hSim.isBilateralFrame_iff (hT₁ := hT) (hL₁ := hL)
      (hT₂ := isUnit_bilateralBasicShift₀ N hN) (hL₂ := isUnit_bilateralBasicShift₁ N hN)).mpr
      hN.isBilateralFrame

/-- Uniqueness-packaged form of **Theorem 3.13**: for invertible commuting
$T, L \in \mathcal{B}(\mathcal{H})$, $(\mathcal{H}, T, L, \{w_i\}_{i \in I})$ is a bilateral
frame-tuple iff it is similar to a unique bilateral basic tuple. -/
theorem isBilateralFrame_iff_existsUnique_isBilateralBasicSubspace (hComm : Commute T L) :
    IsBilateralFrame T hT L hL w ↔
      ∃! N : ClosedSubmodule ℂ (L2TorusSeq I), ∃ hN : IsBilateralBasicSubspace N,
        AreSimilar T L w (bilateralBasicShift₀ N hN) (bilateralBasicShift₁ N hN)
          (bilateralBasicGen N) := by
  rw [isBilateralFrame_iff_exists_isBilateralBasicSubspace hComm]
  refine ⟨fun ⟨N, hN, hSim⟩ ↦ ⟨N, ⟨hN, hSim⟩, fun N' ⟨hN', hSim'⟩ ↦ ?_⟩,
    fun ⟨N, ⟨hN, hSim⟩, _⟩ ↦ ⟨N, hN, hSim⟩⟩
  exact eq_of_isBilateralBasicSubspace_areSimilar hN' hN (hSim'.symm.trans hSim)

end BilateralSynthesis

/-! ### 2. Bilateral Parseval-Tuple and Riesz-Tuple Characterizations -/

section BilateralParsevalAndRiesz

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T L : H →L[ℂ] H} {hT : IsUnit T} {hL : IsUnit L} {w : I → H}

/-- **Corollary 3.15**: for invertible commuting operators $T, L \in
\mathcal{B}(\mathcal{H})$, $(\mathcal{H}, T, L, \{w_i\}_{i \in I})$ is a bilateral Parseval-tuple
iff it is unitarily equivalent to a bilateral basic tuple. -/
theorem isBilateralParseval_iff_exists_areUnitarilyEquivalent_bilateralBasic
    (hComm : Commute T L) :
    IsBilateralParseval T hT L hL w ↔
      ∃ (N : ClosedSubmodule ℂ (L2TorusSeq I)) (hN : IsBilateralBasicSubspace N),
        AreUnitarilyEquivalent T L w (bilateralBasicShift₀ N hN) (bilateralBasicShift₁ N hN)
          (bilateralBasicGen N) := by
  constructor
  · intro hp
    obtain ⟨N, hN, hSim⟩ :=
      (isBilateralFrame_iff_exists_isBilateralBasicSubspace hComm).mp hp.isBilateralFrame
    exact ⟨N, hN, hSim.areUnitarilyEquivalent_of_isBilateralParseval hp hN.isBilateralParseval⟩
  · rintro ⟨N, hN, hUnit⟩
    exact (hUnit.isBilateralParseval_iff (hT₁ := hT) (hL₁ := hL)
      (hT₂ := isUnit_bilateralBasicShift₀ N hN)
      (hL₂ := isUnit_bilateralBasicShift₁ N hN)).mpr hN.isBilateralParseval

/-- Uniqueness-packaged form of **Corollary 3.15** (bilateral Parseval-tuple characterization). -/
theorem isBilateralParseval_iff_existsUnique_areUnitarilyEquivalent_bilateralBasic
    (hComm : Commute T L) :
    IsBilateralParseval T hT L hL w ↔
      ∃! N : ClosedSubmodule ℂ (L2TorusSeq I), ∃ hN : IsBilateralBasicSubspace N,
        AreUnitarilyEquivalent T L w (bilateralBasicShift₀ N hN) (bilateralBasicShift₁ N hN)
          (bilateralBasicGen N) := by
  rw [isBilateralParseval_iff_exists_areUnitarilyEquivalent_bilateralBasic hComm]
  refine ⟨fun ⟨N, hN, hUnit⟩ ↦ ⟨N, ⟨hN, hUnit⟩, fun N' ⟨hN', hUnit'⟩ ↦ ?_⟩,
    fun ⟨N, ⟨hN, hUnit⟩, _⟩ ↦ ⟨N, hN, hUnit⟩⟩
  exact eq_of_isBilateralBasicSubspace_areSimilar hN' hN
    (hUnit'.areSimilar.symm.trans hUnit.areSimilar)

/-- **Proposition 3.16**: for invertible commuting operators $T, L \in
\mathcal{B}(\mathcal{H})$, $(\mathcal{H}, T, L, \{w_i\}_{i \in I})$ is a bilateral Riesz-tuple
iff it is similar to $(L^2(\mathbb{T}^2, \ell^2(I)), U_1, U_2, \{\varepsilon_i\}_{i \in I})$. -/
theorem isBilateralRiesz_iff_areSimilar_torusShift (hComm : Commute T L) :
    IsBilateralRiesz T hT L hL w ↔
      AreSimilar T L w
        (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 0)
        (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 1)
        (fun i ↦ constTorusLp (seqBasis I i)) := by
  constructor
  · intro hr
    have hb := hr.isBilateralBessel
    have hf := hr.isBilateralFrame
    rcases isBilateralRiesz_iff.mp hr with ⟨A, B, hriesz⟩
    rcases isRieszBasis_iff.mp hriesz with ⟨hrseq, _⟩
    let C := bilateralSynthesisCLM hb
    have hker : C.ker = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro f hf0
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf0
      have hlow := hrseq.le_norm_synthesisCLM_sq ((torusHilbertBasis I).repr f)
      have hs₁ :=
        (Classical.choose_spec (isBilateralBessel_iff.mp hb)).hasSum_synthesisCLM
          ((torusHilbertBasis I).repr f)
      have hs₂ := hrseq.isBesselFamily.hasSum_synthesisCLM ((torusHilbertBasis I).repr f)
      have hsyn_eq : hrseq.isBesselFamily.synthesisCLM ((torusHilbertBasis I).repr f) =
          C f := by
        rw [hs₂.unique hs₁]
        rfl
      have hA := (isRieszSequence_iff.mp hrseq).1
      rw [hsyn_eq, hf0, norm_zero, zero_pow two_ne_zero] at hlow
      have hnorm0 : ‖(torusHilbertBasis I).repr f‖ ^ 2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hlow hA) (sq_nonneg _)
      have hrepr0 : (torusHilbertBasis I).repr f = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
      exact (torusHilbertBasis I).repr.injective (hrepr0.trans (map_zero _).symm)
    have hrange : C.range = ⊤ :=
      LinearMap.range_eq_top.mpr (surjective_bilateralSynthesisCLM_of_isBilateralFrame hf)
    let Φ : L2TorusSeq I ≃L[ℂ] H := ContinuousLinearEquiv.ofBijective C hker hrange
    have hΦ : ∀ f : L2TorusSeq I, Φ f = C f := fun _ ↦ rfl
    have hgen : ∀ i : I, Φ (constTorusLp (seqBasis I i)) = w i := fun i ↦
      (hΦ _).trans (bilateralSynthesisCLM_constTorusLp hb i)
    have hS0 : T ∘L Φ.toContinuousLinearMap =
        Φ.toContinuousLinearMap ∘L torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 0 := by
      ext f
      exact (congrArg T (hΦ f)).trans
        ((congrArg (fun A : L2TorusSeq I →L[ℂ] H ↦ A f)
            (comp_torusShift₀_bilateralSynthesisCLM hb)).trans
          (hΦ _).symm)
    have hS1 : L ∘L Φ.toContinuousLinearMap =
        Φ.toContinuousLinearMap ∘L torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 1 := by
      ext f
      exact (congrArg L (hΦ f)).trans
        ((congrArg (fun A : L2TorusSeq I →L[ℂ] H ↦ A f)
            (comp_torusShift₁_bilateralSynthesisCLM hb hComm)).trans
          (hΦ _).symm)
    exact (areSimilar_iff.mpr ⟨Φ, hgen, hS0, hS1⟩).symm
  · intro hSim
    have hfull : IsBilateralRiesz
        (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 0) (isUnit_torusShift 0)
        (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 1) (isUnit_torusShift 1)
        (fun i ↦ constTorusLp (seqBasis I i)) := by
      rw [isBilateralRiesz_iff]
      have horb : bilateralOrbit
          (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 0) (isUnit_torusShift 0)
          (torusShift (d := Fin 2) (K := lp (fun _ : I ↦ ℂ) 2) 1) (isUnit_torusShift 1)
          (fun i ↦ constTorusLp (seqBasis I i)) = ⇑(torusHilbertBasis I) :=
        funext fun p ↦ (torusHilbertBasis_eq_bilateralOrbit I p).symm
      rw [horb]
      exact ⟨1, 1, (torusHilbertBasis I).isRieszBasis⟩
    exact (hSim.isBilateralRiesz_iff (hT₁ := hT) (hL₁ := hL)
      (hT₂ := isUnit_torusShift 0) (hL₂ := isUnit_torusShift 1)).mpr hfull

end BilateralParsevalAndRiesz

end Papers.arxiv_2206_11660
