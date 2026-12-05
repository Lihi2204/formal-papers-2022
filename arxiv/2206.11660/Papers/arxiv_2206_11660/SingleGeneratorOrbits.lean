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

public import Papers.arxiv_2206_11660.BilateralScalarModel

/-!
# Single-Generator Bilateral Frame Orbits and Gathage–Mandrekar Reducing Subspaces

Formalizes the Gathage–Mandrekar characterization of jointly reducing subspaces of
$L^2(\mathbb{T}^2)$, the scalar bilateral shift-intertwining rigidity
lemma, and the single-generator bilateral frame-set characterization of Aguilera, Cabrelli,
Carbajal, and Paternostro,
*Frames by orbits of two operators that commute* (`arXiv:2206.11660`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_11660.isBilateralBasicSubspaceScalar_iff_exists_indicatorSubmodule`:
  characterization of scalar bilateral basic subspaces via measurable indicator subspaces
  $\chi_E L^2(\mathbb{T}^2)$.
* `Papers.arxiv_2206_11660.eq_of_equiv_intertwining_scalarBilateralBasic`: scalar bilateral
  rigidity from shift-intertwining equivalence of reducing subspaces.
* `Papers.arxiv_2206_11660.bilateralFrameSet`: the set $\mathcal{V}$ of single generators of
  bilateral frame-tuples for $(T, L)$.
* `Papers.arxiv_2206_11660.mem_bilateralFrameSet_iff_areSimilar`,
  `Papers.arxiv_2206_11660.mem_bilateralFrameSet_iff_exists_commutingEquiv`,
  `Papers.arxiv_2206_11660.bilateralFrameSet_eq_commutingEquiv_orbit`: single-generator
  bilateral frame-set characterization.

## Source correspondence

* `main.tex` (`arXiv:2206.11660`):
  * `\label{M_reducingU1U2}` (L973–975):
    `Papers.arxiv_2206_11660.isBilateralBasicSubspaceScalar_iff_exists_indicatorSubmodule`.
  * Scalar bilateral rigidity (L980–1009):
    `Papers.arxiv_2206_11660.eq_of_equiv_intertwining_scalarBilateralBasic`.
  * `\label{chracterization_U1U2}` (L959–967, proof L977–1014):
    `Papers.arxiv_2206_11660.bilateralFrameSet`,
    `Papers.arxiv_2206_11660.mem_bilateralFrameSet_iff_areSimilar`,
    `Papers.arxiv_2206_11660.mem_bilateralFrameSet_iff_exists_commutingEquiv`,
    `Papers.arxiv_2206_11660.bilateralFrameSet_eq_commutingEquiv_orbit`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_11660

open MeasureTheory Filter Submodule InnerProductSpace UnitAddTorus
open scoped ENNReal InnerProductSpace

/-! ### 1. Reducing Subspaces of `L²(𝕋²)` and Scalar Bilateral Rigidity -/

section ScalarBilateralRigidity

/-- A closed subspace $\mathcal{N} \subseteq L^2(\mathbb{T}^2)$ is a scalar bilateral basic
subspace iff it equals $\chi_E L^2(\mathbb{T}^2)$ for a measurable subset
$E \subseteq \mathbb{T}^2$. -/
theorem isBilateralBasicSubspaceScalar_iff_exists_indicatorSubmodule
    (N : ClosedSubmodule ℂ L2TorusScalar) :
    IsBilateralBasicSubspaceScalar N ↔
      ∃ E : Set (UnitAddTorus (Fin 2)), MeasurableSet E ∧
        N.toSubmodule = UnitAddTorus.indicatorSubmodule E := by
  have : CompleteSpace N.toSubmodule := N.isClosed.completeSpace_coe
  exact (isBilateralBasicSubspaceScalar_iff N).trans
    (UnitAddTorus.isReducing_finTwo_torusShift_iff N.toSubmodule)

private lemma equiv_intertwining_symm
    {N₁ N₂ : ClosedSubmodule ℂ L2TorusScalar}
    {S₁ : N₁ →L[ℂ] N₁} {S₂ : N₂ →L[ℂ] N₂}
    (V : N₁ ≃L[ℂ] N₂) (hU : V.toContinuousLinearMap ∘L S₁ = S₂ ∘L V.toContinuousLinearMap) :
    V.symm.toContinuousLinearMap ∘L S₂ = S₁ ∘L V.symm.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro x
  have hx := congrArg (fun A : N₁ →L[ℂ] N₂ ↦ V.symm (A (V.symm x))) hU
  simpa using hx.symm

private lemma commute_torusShift_coord
    {N₁ N₂ : ClosedSubmodule ℂ L2TorusScalar}
    (V : N₁ ≃L[ℂ] N₂) (k : Fin 2)
    (S₁ : N₁ →L[ℂ] N₁) (S₂ : N₂ →L[ℂ] N₂)
    (hRed₁ : N₁.toSubmodule.IsReducing (torusShift (d := Fin 2) (K := ℂ) k : Module.End ℂ _))
    (hS₁ : ∀ x : N₁,
      (S₁ x : L2TorusScalar) = torusShift (d := Fin 2) (K := ℂ) k (x : L2TorusScalar))
    (hS₂ : ∀ x : N₂,
      (S₂ x : L2TorusScalar) = torusShift (d := Fin 2) (K := ℂ) k (x : L2TorusScalar))
    (hU : V.toContinuousLinearMap ∘L S₁ = S₂ ∘L V.toContinuousLinearMap) :
    Commute
      (N₂.toSubmodule.subtypeL ∘L V.toContinuousLinearMap ∘L
        N₁.toSubmodule.orthogonalProjectionOnto)
      (torusShift (d := Fin 2) (K := ℂ) k) := by
  rw [Commute, SemiconjBy]
  apply ContinuousLinearMap.ext
  intro f
  have hP : Commute N₁.toSubmodule.starProjection (torusShift (d := Fin 2) (K := ℂ) k) :=
    Submodule.isReducing_coe_iff_commute_starProjection.mp hRed₁
  have hproj : N₁.toSubmodule.orthogonalProjectionOnto
      (torusShift (d := Fin 2) (K := ℂ) k f) =
      S₁ (N₁.toSubmodule.orthogonalProjectionOnto f) := by
    apply Subtype.ext
    rw [hS₁]
    change N₁.toSubmodule.starProjection (torusShift (d := Fin 2) (K := ℂ) k f) =
      torusShift (d := Fin 2) (K := ℂ) k (N₁.toSubmodule.starProjection f)
    exact congrArg (fun A : L2TorusScalar →L[ℂ] L2TorusScalar ↦ A f) hP.eq
  have hinter := congrArg (fun A : N₁ →L[ℂ] N₂ ↦
    (A (N₁.toSubmodule.orthogonalProjectionOnto f) : L2TorusScalar)) hU
  change (V (S₁ (N₁.toSubmodule.orthogonalProjectionOnto f)) : L2TorusScalar) =
    (S₂ (V (N₁.toSubmodule.orthogonalProjectionOnto f)) : L2TorusScalar) at hinter
  rw [hS₂] at hinter
  change (V (N₁.toSubmodule.orthogonalProjectionOnto
      (torusShift (d := Fin 2) (K := ℂ) k f)) : L2TorusScalar) =
    torusShift (d := Fin 2) (K := ℂ) k
      (V (N₁.toSubmodule.orthogonalProjectionOnto f) : L2TorusScalar)
  exact (congrArg (fun x : N₁ ↦ (V x : L2TorusScalar)) hproj).trans hinter

private lemma commute_torusShift_of_equiv_intertwining
    {N₁ N₂ : ClosedSubmodule ℂ L2TorusScalar}
    (hN₁ : IsBilateralBasicSubspaceScalar N₁) (hN₂ : IsBilateralBasicSubspaceScalar N₂)
    (V : N₁ ≃L[ℂ] N₂)
    (hU0 : V.toContinuousLinearMap ∘L scalarBilateralBasicShift₀ N₁ hN₁ =
      scalarBilateralBasicShift₀ N₂ hN₂ ∘L V.toContinuousLinearMap)
    (hU1 : V.toContinuousLinearMap ∘L scalarBilateralBasicShift₁ N₁ hN₁ =
      scalarBilateralBasicShift₁ N₂ hN₂ ∘L V.toContinuousLinearMap) :
    ∀ k : Fin 2, Commute
      (N₂.toSubmodule.subtypeL ∘L V.toContinuousLinearMap ∘L
        N₁.toSubmodule.orthogonalProjectionOnto)
      (torusShift (d := Fin 2) (K := ℂ) k) := by
  intro k
  fin_cases k
  · exact commute_torusShift_coord V 0 (scalarBilateralBasicShift₀ N₁ hN₁)
      (scalarBilateralBasicShift₀ N₂ hN₂) hN₁.isReducing₀
      (coe_scalarBilateralBasicShift₀_apply N₁ hN₁)
      (coe_scalarBilateralBasicShift₀_apply N₂ hN₂) hU0
  · exact commute_torusShift_coord V 1 (scalarBilateralBasicShift₁ N₁ hN₁)
      (scalarBilateralBasicShift₁ N₂ hN₂) hN₁.isReducing₁
      (coe_scalarBilateralBasicShift₁_apply N₁ hN₁)
      (coe_scalarBilateralBasicShift₁_apply N₂ hN₂) hU1

private lemma volume_diff_eq_zero_of_equiv_intertwining
    {N₁ N₂ : ClosedSubmodule ℂ L2TorusScalar}
    (hN₁ : IsBilateralBasicSubspaceScalar N₁) (hN₂ : IsBilateralBasicSubspaceScalar N₂)
    {E₁ E₂ : Set (UnitAddTorus (Fin 2))} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (hN₁_eq : N₁.toSubmodule = UnitAddTorus.indicatorSubmodule E₁)
    (hN₂_eq : N₂.toSubmodule = UnitAddTorus.indicatorSubmodule E₂)
    (V : N₁ ≃L[ℂ] N₂)
    (hU0 : V.toContinuousLinearMap ∘L scalarBilateralBasicShift₀ N₁ hN₁ =
      scalarBilateralBasicShift₀ N₂ hN₂ ∘L V.toContinuousLinearMap)
    (hU1 : V.toContinuousLinearMap ∘L scalarBilateralBasicShift₁ N₁ hN₁ =
      scalarBilateralBasicShift₁ N₂ hN₂ ∘L V.toContinuousLinearMap) :
    (volume : Measure (UnitAddTorus (Fin 2))) (E₁ \ E₂) = 0 := by
  let W : L2TorusScalar →L[ℂ] L2TorusScalar :=
    N₂.toSubmodule.subtypeL ∘L V.toContinuousLinearMap ∘L
      N₁.toSubmodule.orthogonalProjectionOnto
  have hWcomm : ∀ k : Fin 2, Commute W (torusShift (d := Fin 2) (K := ℂ) k) :=
    commute_torusShift_of_equiv_intertwining hN₁ hN₂ V hU0 hU1
  obtain ⟨a, ha⟩ :=
    (UnitAddTorus.commute_torusShift_iff_exists_multiplicationOperator W).mp hWcomm
  let g : L2TorusScalar := indicatorConstLp 2 (hE₁.diff hE₂) (measure_ne_top _ _) (1 : ℂ)
  have hg : g ∈ N₁ := by
    change g ∈ N₁.toSubmodule
    rw [hN₁_eq, UnitAddTorus.mem_indicatorSubmodule_iff]
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hE₁.diff hE₂)
      (hμs := measure_ne_top _ _) (c := (1 : ℂ))] with z hz hnot
    have hnot' : z ∉ E₁ \ E₂ := fun h ↦ hnot h.1
    rw [hz, Set.indicator_of_notMem hnot']
  have hWg_eq : W g = (V ⟨g, hg⟩ : L2TorusScalar) := by
    change (V (N₁.toSubmodule.orthogonalProjectionOnto g) : L2TorusScalar) = _
    have hproj : N₁.toSubmodule.orthogonalProjectionOnto g = ⟨g, hg⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨g, hg⟩
    rw [hproj]
  have hWg_mem : ∀ᵐ z ∂(volume : Measure (UnitAddTorus (Fin 2))), z ∉ E₂ → (W g) z = 0 := by
    rw [← UnitAddTorus.mem_indicatorSubmodule_iff, ← hN₂_eq, hWg_eq]
    exact (V ⟨g, hg⟩).2
  have hWg_mul : (W g : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume] fun z ↦ a z • g z := by
    rw [ha]
    exact Lp.multiplicationOperator_ae a g
  have hg_ae : (g : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume]
      (E₁ \ E₂).indicator fun _ ↦ (1 : ℂ) :=
    indicatorConstLp_coeFn
  have hWg0 : W g = 0 := by
    apply Lp.ext
    filter_upwards [hWg_mem, hWg_mul, hg_ae,
      Lp.coeFn_zero ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))]
      with z hz_out hz_mul hz_g hz0
    rw [hz0, Pi.zero_apply]
    by_cases hz : z ∈ E₂
    · have hnot : z ∉ E₁ \ E₂ := fun h ↦ h.2 hz
      rw [hz_mul, hz_g, Set.indicator_of_notMem hnot, smul_zero]
    · exact hz_out hz
  have hVg0 : V ⟨g, hg⟩ = 0 := Subtype.ext (hWg_eq.symm.trans hWg0)
  have hg_sub0 : (⟨g, hg⟩ : N₁) = 0 := V.map_eq_zero_iff.mp hVg0
  have hg0 : g = 0 := congrArg Subtype.val hg_sub0
  have hg0_ae : (g : UnitAddTorus (Fin 2) → ℂ) =ᵐ[volume] 0 := by
    rw [hg0]
    exact Lp.coeFn_zero ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))
  have hae_not : ∀ᵐ z ∂(volume : Measure (UnitAddTorus (Fin 2))), z ∉ E₁ \ E₂ := by
    filter_upwards [hg_ae, hg0_ae] with z h1 h0 hz
    rw [Set.indicator_of_mem hz] at h1
    rw [h0, Pi.zero_apply] at h1
    exact one_ne_zero h1.symm
  have hset : {z : UnitAddTorus (Fin 2) | ¬ z ∉ E₁ \ E₂} = E₁ \ E₂ := by
    ext z
    simp
  rw [← hset]
  exact ae_iff.mp hae_not

/-- If two scalar bilateral basic subspaces of $L^2(\mathbb{T}^2)$ admit a bounded linear
isomorphism intertwining $(U_1|_{\mathcal{N}_1}, U_2|_{\mathcal{N}_1})$ with
$(U_1|_{\mathcal{N}_2}, U_2|_{\mathcal{N}_2})$, then the subspaces coincide. -/
theorem eq_of_equiv_intertwining_scalarBilateralBasic
    {N₁ N₂ : ClosedSubmodule ℂ L2TorusScalar}
    (hN₁ : IsBilateralBasicSubspaceScalar N₁) (hN₂ : IsBilateralBasicSubspaceScalar N₂)
    (hSim : ∃ V : N₁ ≃L[ℂ] N₂,
      V.toContinuousLinearMap ∘L scalarBilateralBasicShift₀ N₁ hN₁ =
        scalarBilateralBasicShift₀ N₂ hN₂ ∘L V.toContinuousLinearMap ∧
      V.toContinuousLinearMap ∘L scalarBilateralBasicShift₁ N₁ hN₁ =
        scalarBilateralBasicShift₁ N₂ hN₂ ∘L V.toContinuousLinearMap) :
    N₁ = N₂ := by
  obtain ⟨E₁, hE₁, hN₁_eq⟩ :=
    (isBilateralBasicSubspaceScalar_iff_exists_indicatorSubmodule N₁).mp hN₁
  obtain ⟨E₂, hE₂, hN₂_eq⟩ :=
    (isBilateralBasicSubspaceScalar_iff_exists_indicatorSubmodule N₂).mp hN₂
  rcases hSim with ⟨V, hU0, hU1⟩
  have h12 : (volume : Measure (UnitAddTorus (Fin 2))) (E₁ \ E₂) = 0 :=
    volume_diff_eq_zero_of_equiv_intertwining hN₁ hN₂ hE₁ hE₂ hN₁_eq hN₂_eq V hU0 hU1
  have h21 : (volume : Measure (UnitAddTorus (Fin 2))) (E₂ \ E₁) = 0 :=
    volume_diff_eq_zero_of_equiv_intertwining hN₂ hN₁ hE₂ hE₁ hN₂_eq hN₁_eq V.symm
      (equiv_intertwining_symm V hU0) (equiv_intertwining_symm V hU1)
  have hsymm : (volume : Measure (UnitAddTorus (Fin 2))) (symmDiff E₁ E₂) = 0 := by
    rw [Set.symmDiff_def]
    exact measure_union_null h12 h21
  have hInd : UnitAddTorus.indicatorSubmodule E₁ = UnitAddTorus.indicatorSubmodule E₂ :=
    (UnitAddTorus.indicatorSubmodule_eq_iff_ae_symmDiff hE₁ hE₂).mpr hsymm
  have hSub : N₁.toSubmodule = N₂.toSubmodule := hN₁_eq.trans (hInd.trans hN₂_eq.symm)
  exact SetLike.ext fun x ↦ by
    change x ∈ N₁.toSubmodule ↔ x ∈ N₂.toSubmodule
    rw [hSub]

end ScalarBilateralRigidity

/-! ### 2. Single-Generator Bilateral Frame-Set Characterization -/

section BilateralFrameSet

/-- The set $\mathcal{V}$ of single generators $v \in \mathcal{H}$ for which
$(\mathcal{H}, T, L, v)$ is a bilateral frame-tuple. -/
def bilateralFrameSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (hL : IsUnit L) : Set H :=
  { v : H | IsBilateralFrame T hT L hL (fun _ : Fin 1 ↦ v) }

theorem bilateralFrameSet_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (hT : IsUnit T) (L : H →L[ℂ] H) (hL : IsUnit L) :
    bilateralFrameSet T hT L hL = { v : H | IsBilateralFrame T hT L hL (fun _ : Fin 1 ↦ v) } := by
  rfl

@[simp, grind =]
theorem mem_bilateralFrameSet_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} {hL : IsUnit L} {v : H} :
    v ∈ bilateralFrameSet T hT L hL ↔ IsBilateralFrame T hT L hL (fun _ : Fin 1 ↦ v) :=
  Iff.rfl

private lemma equiv_intertwining_from_similar
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} {N₁ N₂ : ClosedSubmodule ℂ L2TorusScalar}
    {S₁ : N₁ →L[ℂ] N₁} {S₂ : N₂ →L[ℂ] N₂}
    (C₁ : H ≃L[ℂ] N₁) (C₂ : H ≃L[ℂ] N₂)
    (h1 : S₁ ∘L C₁.toContinuousLinearMap = C₁.toContinuousLinearMap ∘L A)
    (h2 : S₂ ∘L C₂.toContinuousLinearMap = C₂.toContinuousLinearMap ∘L A) :
    (C₁.symm.trans C₂).toContinuousLinearMap ∘L S₁ =
      S₂ ∘L (C₁.symm.trans C₂).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro x
  have hx1 := congrArg (fun M : H →L[ℂ] N₁ ↦ C₁.symm (M (C₁.symm x))) h1
  have hx1' : C₁.symm (S₁ x) = A (C₁.symm x) := by simpa using hx1
  have hx2 := congrArg (fun M : H →L[ℂ] N₂ ↦ M (C₁.symm x)) h2
  change C₂ (C₁.symm (S₁ x)) = S₂ (C₂ (C₁.symm x))
  rw [hx1']
  exact hx2.symm

/-- **Single-generator bilateral frame characterization**: if
$w \in \mathcal{V}$, then $v \in \mathcal{V}$ iff $(\mathcal{H}, T, L, v)$ is similar to
$(\mathcal{H}, T, L, w)$. -/
theorem mem_bilateralFrameSet_iff_areSimilar
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} {hL : IsUnit L} (hComm : Commute T L)
    {w v : H} (hw : w ∈ bilateralFrameSet T hT L hL) :
    v ∈ bilateralFrameSet T hT L hL ↔
      AreSimilar T L (fun _ : Fin 1 ↦ v) T L (fun _ : Fin 1 ↦ w) := by
  constructor
  · intro hv
    obtain ⟨N₁, hN₁, hSim₁⟩ :=
      (isBilateralFrame_single_iff_exists_isBilateralBasicSubspaceScalar hComm).mp
        (mem_bilateralFrameSet_iff.mp hw)
    obtain ⟨N₂, hN₂, hSim₂⟩ :=
      (isBilateralFrame_single_iff_exists_isBilateralBasicSubspaceScalar hComm).mp
        (mem_bilateralFrameSet_iff.mp hv)
    rcases areSimilar_iff.mp hSim₁ with ⟨C₁, _, hT₁, hL₁⟩
    rcases areSimilar_iff.mp hSim₂ with ⟨C₂, _, hT₂, hL₂⟩
    have hEq : N₁ = N₂ := eq_of_equiv_intertwining_scalarBilateralBasic hN₁ hN₂
      ⟨C₁.symm.trans C₂,
        equiv_intertwining_from_similar C₁ C₂ hT₁ hT₂,
        equiv_intertwining_from_similar C₁ C₂ hL₁ hL₂⟩
    subst hEq
    exact hSim₂.trans hSim₁.symm
  · intro hSim
    rw [mem_bilateralFrameSet_iff]
    exact (hSim.isBilateralFrame_iff (hT₁ := hT) (hL₁ := hL) (hT₂ := hT) (hL₂ := hL)).mpr
      (mem_bilateralFrameSet_iff.mp hw)

/-- Explicit commuting-invertible-operator orbit form of `\label{chracterization_U1U2}`: for
$w \in \mathcal{V}$, $v \in \mathcal{V}$ iff $v = B w$ for some invertible operator
$B \in \mathcal{B}(\mathcal{H})$ commuting with both $T$ and $L$. -/
theorem mem_bilateralFrameSet_iff_exists_commutingEquiv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} {hL : IsUnit L} (hComm : Commute T L)
    {w v : H} (hw : w ∈ bilateralFrameSet T hT L hL) :
    v ∈ bilateralFrameSet T hT L hL ↔
      ∃ B : H ≃L[ℂ] H, Commute B.toContinuousLinearMap T ∧
        Commute B.toContinuousLinearMap L ∧ B w = v := by
  rw [mem_bilateralFrameSet_iff_areSimilar hComm hw]
  constructor
  · intro hSim
    rcases areSimilar_iff.mp hSim.symm with ⟨B, hBw, hBT, hBL⟩
    refine ⟨B, ?_, ?_, hBw 0⟩
    · rw [Commute, SemiconjBy, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
      exact hBT.symm
    · rw [Commute, SemiconjBy, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
      exact hBL.symm
  · rintro ⟨B, hBT, hBL, hBw⟩
    refine AreSimilar.symm (areSimilar_iff.mpr ⟨B, fun _ ↦ hBw, ?_, ?_⟩)
    · rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def]
      exact hBT.eq.symm
    · rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def]
      exact hBL.eq.symm

/-- Set-equality form of `\label{chracterization_U1U2}`: $\mathcal{V}$ equals the orbit of any
$w \in \mathcal{V}$ under bounded linear automorphisms of $\mathcal{H}$ commuting with $T$ and
$L$. -/
theorem bilateralFrameSet_eq_commutingEquiv_orbit
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} {hT : IsUnit T} {L : H →L[ℂ] H} {hL : IsUnit L} (hComm : Commute T L)
    {w : H} (hw : w ∈ bilateralFrameSet T hT L hL) :
    bilateralFrameSet T hT L hL =
      { v : H | ∃ B : H ≃L[ℂ] H, Commute B.toContinuousLinearMap T ∧
        Commute B.toContinuousLinearMap L ∧ B w = v } :=
  Set.ext fun _ ↦ mem_bilateralFrameSet_iff_exists_commutingEquiv hComm hw

end BilateralFrameSet

end Papers.arxiv_2206_11660
