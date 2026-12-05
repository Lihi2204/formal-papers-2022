module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nikos Tsirivas,
"Simultaneous approximation of translation operators", arXiv:2202.09654 (v1),
https://arxiv.org/abs/2202.09654v1. Original paper copyright (c) 2022 Nikos Tsirivas,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.Complex.EntireOperators.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.GDelta.Basic

import PaperLib.Topology.CompactOpen.CompactSeminorm
import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.Instances.Rat

/-!
# Directional Translation Operators, Approximation Sets, and the Baire Intersection Equality

This module formalizes the operator-theoretic definitions, closed-disc approximation neighborhoods,
Gaussian-rational polynomial density, and the Baire-intersection equivalence $SA = V$ on the
Fréchet algebra $\mathcal{H}(\mathbb{C}) =
\mathrm{TauCeti.holomorphicFunctions}\ (\top : \mathrm{Opens}\ \mathbb{C})$ of entire functions
endowed with the compact-open topology, from Nikos Tsirivas, *Simultaneous approximation of
translation operators* (`arXiv:2202.09654v1`).

1. **Directional translation shifts and operators**:
   `dirTranslationShift w θ = w * exp(2πiθ)` and the continuous linear translation operator
   `dirTranslationOp w θ : H(ℂ) →L[ℂ] H(ℂ)` sending $f(z) \mapsto f(z + w e^{2\pi i \theta})$.
2. **Closed-disc approximation sets and openness**:
   the single-direction open neighborhood `singleDirApproxSet g w v₀ N₀ θ` ($V_g(w, v_0, N_0, j)$),
   the finite-direction open neighborhood `multiDirApproxSet g w v₀ N₀ θ`
   ($V_g(w, v_0, N_0, n_0)$), their finite-intersection identity `multiDirApproxSet_eq_iInter`,
   and openness of single sets, finite intersections, and countable unions.
3. **Separability and Gaussian-rational polynomials**:
   separability of $\mathcal{H}(\mathbb{C})$ (`separableSpace_entire`), countability and
   compact-open density of complex polynomials with coefficients in $\mathbb{Q} + i\mathbb{Q}$
   (`gaussianRatPolySet`, `countable_gaussianRatPolySet`, `dense_gaussianRatPolySet`), and an
   explicit dense enumeration `gaussianRatPolySeq`.
4. **Universal sets, the countable intersection $V$, and equality $SA = V$**:
   the individual and common universal translation sets `singleAngleUniversalSet` ($E_v$) and
   `commonIndividualUniversalSet` ($E = \bigcap_v E_v$), the $G_\delta$ countable intersection
   `baireIntersectionSet` ($V$), the simultaneous approximation set `simultaneousApproxSet` ($SA$)
   together with its compact-supremum and operator-convergence characterizations, the inclusion
   $SA \subseteq E$, and the double inclusion establishing $SA = V$ whenever $(p_k)$ is dense in
   $\mathcal{H}(\mathbb{C})$.

## Main declarations

* `Papers.arxiv_2202_09654.dirTranslationShift`,
  `Papers.arxiv_2202_09654.dirTranslationOp`:
  directional complex shifts $w e^{2\pi i \theta}$ and continuous linear translation operators on
  $\mathcal{H}(\mathbb{C})$.
* `Papers.arxiv_2202_09654.singleDirApproxSet`,
  `Papers.arxiv_2202_09654.multiDirApproxSet`,
  `Papers.arxiv_2202_09654.multiDirApproxSet_eq_iInter`,
  `Papers.arxiv_2202_09654.isOpen_singleDirApproxSet`,
  `Papers.arxiv_2202_09654.isOpen_multiDirApproxSet`,
  `Papers.arxiv_2202_09654.isOpen_biUnion_nat_multiDirApproxSet`,
  `Papers.arxiv_2202_09654.isOpen_iUnion_seq_multiDirApproxSet`:
  closed-disc uniform approximation neighborhoods and their openness in $\mathcal{H}(\mathbb{C})$.
* `Papers.arxiv_2202_09654.separableSpace_entire`,
  `Papers.arxiv_2202_09654.gaussianRatPolySet`,
  `Papers.arxiv_2202_09654.countable_gaussianRatPolySet`,
  `Papers.arxiv_2202_09654.dense_gaussianRatPolySet`,
  `Papers.arxiv_2202_09654.gaussianRatPolySeq`,
  `Papers.arxiv_2202_09654.denseRange_gaussianRatPolySeq`:
  separability of $\mathcal{H}(\mathbb{C})$ and dense countable enumeration of polynomials over
  $\mathbb{Q} + i\mathbb{Q}$.
* `Papers.arxiv_2202_09654.singleAngleUniversalSet`,
  `Papers.arxiv_2202_09654.commonIndividualUniversalSet`,
  `Papers.arxiv_2202_09654.baireIntersectionSet`,
  `Papers.arxiv_2202_09654.isGδ_baireIntersectionSet`,
  `Papers.arxiv_2202_09654.simultaneousApproxSet`,
  `Papers.arxiv_2202_09654.simultaneousApproxSet_subset_commonIndividualUniversalSet`,
  `Papers.arxiv_2202_09654.simultaneousApproxSet_subset_baireIntersectionSet`,
  `Papers.arxiv_2202_09654.baireIntersectionSet_subset_simultaneousApproxSet`,
  `Papers.arxiv_2202_09654.simultaneousApproxSet_eq_baireIntersectionSet`:
  the sets $E_v$, $E$, $V$, and $SA$, $G_\delta$ regularity of $V$, and the equality $SA = V$.

## Source correspondence

In Nikos Tsirivas, *Simultaneous approximation of translation operators*, `arXiv:2202.09654v1`
(`main.tex`):

* Abstract (lines 138–158): `dirTranslationShift`, `dirTranslationOp`,
  `mem_simultaneousApproxSet_iff_tendsto_dirTranslationOp`.
* Section 1 (lines 176–208): `singleAngleUniversalSet` ($E_v$),
  `commonIndividualUniversalSet` ($E = \bigcap_v E_v$), `simultaneousApproxSet` ($SA$),
  `simultaneousApproxSet_subset_commonIndividualUniversalSet` ($SA \subseteq E$).
* Section 2 (lines 228–251, 404–413, 429–435) and equation (1) (line 243):
  `singleDirApproxSet` ($V_g(m, v_0, N_0, j)$), `multiDirApproxSet`
  ($V_g(m, v_0, N_0, n_0)$), `multiDirApproxSet_eq_iInter` (equation (1)),
  `isOpen_singleDirApproxSet`, `isOpen_multiDirApproxSet`,
  `isOpen_biUnion_nat_multiDirApproxSet`, `isOpen_iUnion_seq_multiDirApproxSet`.
* Section 2 (lines 425–427, 542): `separableSpace_entire`, `gaussianRatPolySet`,
  `countable_gaussianRatPolySet`, `dense_gaussianRatPolySet`, `gaussianRatPolySeq`,
  `denseRange_gaussianRatPolySeq`.
* Section 2 (lines 439–452, 470–601, 610): `baireIntersectionSet` ($V$),
  `isGδ_baireIntersectionSet`, Proposition 2.4
  (`simultaneousApproxSet_subset_baireIntersectionSet`), Proposition 2.5
  (`baireIntersectionSet_subset_simultaneousApproxSet`), and equality $SA = V$
  (`simultaneousApproxSet_eq_baireIntersectionSet`).
-/

@[expose] public section

open Filter Metric Set TopologicalSpace Topology
open TauCeti TauCeti.HolomorphicFunctions

namespace Papers.arxiv_2202_09654

/-! ### Section 1: Directional Translation Shifts and Continuous Linear Operators -/

section DirectionalTranslations

/-- The directional complex shift `w * Complex.exp (2 * Real.pi * Complex.I * θ)` obtained by
rotating `w : ℂ` by angle `2πθ`. -/
noncomputable def dirTranslationShift (w : ℂ) (θ : ℝ) : ℂ :=
  w * Complex.exp (2 * Real.pi * Complex.I * θ)

/-- Definitional unfolding of `Papers.arxiv_2202_09654.dirTranslationShift`. -/
theorem dirTranslationShift_def (w : ℂ) (θ : ℝ) :
    dirTranslationShift w θ = w * Complex.exp (2 * Real.pi * Complex.I * θ) :=
  rfl

/-- Rotating `w : ℂ` by `exp (2πiθ)` preserves its complex norm:
`‖dirTranslationShift w θ‖ = ‖w‖`. -/
@[simp, grind =]
theorem norm_dirTranslationShift (w : ℂ) (θ : ℝ) :
    ‖dirTranslationShift w θ‖ = ‖w‖ := by
  rw [dirTranslationShift_def, norm_mul]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) =
      ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- At `w = 0`, the directional shift `dirTranslationShift 0 θ` vanishes for every angle `θ`. -/
@[simp]
theorem dirTranslationShift_zero_left (θ : ℝ) :
    dirTranslationShift 0 θ = 0 := by
  simp [dirTranslationShift_def]

/-- At angle `θ = 0`, `dirTranslationShift w 0` equals `w`. -/
@[simp]
theorem dirTranslationShift_zero_right (w : ℂ) :
    dirTranslationShift w 0 = w := by
  simp [dirTranslationShift_def]

/-- The continuous linear directional translation operator
`f ↦ (z ↦ f (z + w * exp (2πiθ)))` on `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
noncomputable def dirTranslationOp (w : ℂ) (θ : ℝ) :
    holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ) :=
  translationOp (dirTranslationShift w θ)

/-- Definitional unfolding of `Papers.arxiv_2202_09654.dirTranslationOp`. -/
theorem dirTranslationOp_def (w : ℂ) (θ : ℝ) :
    dirTranslationOp w θ = translationOp (dirTranslationShift w θ) :=
  rfl

/-- Pointwise evaluation of `dirTranslationOp w θ f` on `↥(⊤ : Opens ℂ)`. -/
@[simp, grind =]
theorem dirTranslationOp_apply (w : ℂ) (θ : ℝ) (f : holomorphicFunctions (⊤ : Opens ℂ))
    (z : (⊤ : Opens ℂ)) :
    (dirTranslationOp w θ f).val z = extend f ((z : ℂ) + dirTranslationShift w θ) := by
  rw [dirTranslationOp_def, translationOp_apply]

/-- Evaluating `extend` on `dirTranslationOp w θ f` shifts the argument by
`dirTranslationShift w θ`. -/
@[simp, grind =]
theorem extend_dirTranslationOp (w : ℂ) (θ : ℝ) (f : holomorphicFunctions (⊤ : Opens ℂ))
    (z : ℂ) :
    extend (dirTranslationOp w θ f) z = extend f (z + dirTranslationShift w θ) := by
  rw [dirTranslationOp_def, extend_translationOp]

/-- At `w = 0`, `dirTranslationOp 0 θ` is the identity continuous linear operator on
`TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
@[simp]
theorem dirTranslationOp_zero_left (θ : ℝ) :
    dirTranslationOp 0 θ = ContinuousLinearMap.id ℂ (holomorphicFunctions (⊤ : Opens ℂ)) := by
  rw [dirTranslationOp_def, dirTranslationShift_zero_left, translationOp_zero]

end DirectionalTranslations

/-! ### Section 2: Closed-Disc Approximation Sets, Finite Intersection, and Openness -/

section ApproxSets

private lemma isCompact_sSup_lt_iff {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    {φ : ℂ → ℝ} (hφ : ContinuousOn φ K) (c : ℝ) :
    sSup (φ '' K) < c ↔ ∀ z ∈ K, φ z < c := by
  obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne hφ
  have himg_ne : (φ '' K).Nonempty := hne.image φ
  have himg_bdd : BddAbove (φ '' K) := (hK.image_of_continuousOn hφ).bddAbove
  have hsup : sSup (φ '' K) = φ z₀ :=
    le_antisymm
      (csSup_le himg_ne (by rintro _ ⟨z, hz, rfl⟩; exact hmax hz))
      (le_csSup himg_bdd ⟨z₀, hz₀, rfl⟩)
  rw [hsup]
  exact ⟨fun h z hz ↦ (hmax hz).trans_lt h, fun h ↦ h z₀ hz₀⟩

/-- Single-direction closed-disc uniform approximation neighborhood: entire functions `f` whose
directional translate `dirTranslationOp w θ f` approximates `g` strictly within `1 / N₀` on the
closed disc `Metric.closedBall (0 : ℂ) v₀`. -/
noncomputable def singleDirApproxSet (g : holomorphicFunctions (⊤ : Opens ℂ)) (w : ℂ)
    (v₀ N₀ : ℕ) (θ : ℝ) : Set (holomorphicFunctions (⊤ : Opens ℂ)) :=
  {f | sSup ((fun z : ℂ ↦ ‖extend (dirTranslationOp w θ f) z - extend g z‖) ''
    Metric.closedBall (0 : ℂ) (v₀ : ℝ)) < (1 : ℝ) / (N₀ : ℝ)}

/-- Definitional unfolding of `Papers.arxiv_2202_09654.singleDirApproxSet`. -/
theorem singleDirApproxSet_def (g : holomorphicFunctions (⊤ : Opens ℂ)) (w : ℂ)
    (v₀ N₀ : ℕ) (θ : ℝ) :
    singleDirApproxSet g w v₀ N₀ θ =
      {f | sSup ((fun z : ℂ ↦ ‖extend (dirTranslationOp w θ f) z - extend g z‖) ''
        Metric.closedBall (0 : ℂ) (v₀ : ℝ)) < (1 : ℝ) / (N₀ : ℝ)} :=
  rfl

/-- Pointwise closed-disc characterization of membership in `singleDirApproxSet g w v₀ N₀ θ`,
valid for all `v₀ N₀ : ℕ` by compactness and nonemptiness of `Metric.closedBall (0 : ℂ) v₀`. -/
@[simp, grind =]
theorem mem_singleDirApproxSet_iff (g : holomorphicFunctions (⊤ : Opens ℂ)) (w : ℂ)
    (v₀ N₀ : ℕ) (θ : ℝ) (f : holomorphicFunctions (⊤ : Opens ℂ)) :
    f ∈ singleDirApproxSet g w v₀ N₀ θ ↔
      ∀ z ∈ Metric.closedBall (0 : ℂ) (v₀ : ℝ),
        ‖extend f (z + dirTranslationShift w θ) - extend g z‖ < (1 : ℝ) / (N₀ : ℝ) := by
  rw [singleDirApproxSet_def, Set.mem_ofPred_eq]
  have hcont : Continuous (fun z : ℂ ↦ ‖extend (dirTranslationOp w θ f) z - extend g z‖) :=
    ((differentiable_extend _).continuous.sub (differentiable_extend g).continuous).norm
  have hne : (Metric.closedBall (0 : ℂ) (v₀ : ℝ)).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (Nat.cast_nonneg v₀)⟩
  rw [isCompact_sSup_lt_iff (isCompact_closedBall (0 : ℂ) (v₀ : ℝ)) hne hcont.continuousOn]
  simp only [extend_dirTranslationOp]

/-- Multi-direction closed-disc uniform approximation neighborhood: entire functions `f` whose
directional translates `dirTranslationOp w (θ j) f` simultaneously approximate `g` strictly within
`1 / N₀` on `Metric.closedBall (0 : ℂ) v₀` for all `j : Fin n₀`. -/
noncomputable def multiDirApproxSet (g : holomorphicFunctions (⊤ : Opens ℂ)) (w : ℂ)
    {n₀ : ℕ} (v₀ N₀ : ℕ) (θ : Fin n₀ → ℝ) : Set (holomorphicFunctions (⊤ : Opens ℂ)) :=
  {f | ∀ j : Fin n₀,
    sSup ((fun z : ℂ ↦ ‖extend (dirTranslationOp w (θ j) f) z - extend g z‖) ''
      Metric.closedBall (0 : ℂ) (v₀ : ℝ)) < (1 : ℝ) / (N₀ : ℝ)}

/-- Definitional unfolding of `Papers.arxiv_2202_09654.multiDirApproxSet`. -/
theorem multiDirApproxSet_def (g : holomorphicFunctions (⊤ : Opens ℂ)) (w : ℂ)
    {n₀ : ℕ} (v₀ N₀ : ℕ) (θ : Fin n₀ → ℝ) :
    multiDirApproxSet g w v₀ N₀ θ =
      {f | ∀ j : Fin n₀,
        sSup ((fun z : ℂ ↦ ‖extend (dirTranslationOp w (θ j) f) z - extend g z‖) ''
          Metric.closedBall (0 : ℂ) (v₀ : ℝ)) < (1 : ℝ) / (N₀ : ℝ)} :=
  rfl

/-- The multi-direction approximation set `multiDirApproxSet g w v₀ N₀ θ` equals the finite
intersection of `singleDirApproxSet g w v₀ N₀ (θ j)` over `j : Fin n₀`. -/
theorem multiDirApproxSet_eq_iInter (g : holomorphicFunctions (⊤ : Opens ℂ)) (w : ℂ)
    {n₀ : ℕ} (v₀ N₀ : ℕ) (θ : Fin n₀ → ℝ) :
    multiDirApproxSet g w v₀ N₀ θ = ⋂ j : Fin n₀, singleDirApproxSet g w v₀ N₀ (θ j) := by
  ext f
  simp [multiDirApproxSet_def, singleDirApproxSet_def]

/-- Pointwise closed-disc characterization of membership in `multiDirApproxSet g w v₀ N₀ θ`. -/
@[simp, grind =]
theorem mem_multiDirApproxSet_iff (g : holomorphicFunctions (⊤ : Opens ℂ)) (w : ℂ)
    {n₀ : ℕ} (v₀ N₀ : ℕ) (θ : Fin n₀ → ℝ) (f : holomorphicFunctions (⊤ : Opens ℂ)) :
    f ∈ multiDirApproxSet g w v₀ N₀ θ ↔
      ∀ (j : Fin n₀), ∀ z ∈ Metric.closedBall (0 : ℂ) (v₀ : ℝ),
        ‖extend f (z + dirTranslationShift w (θ j)) - extend g z‖ < (1 : ℝ) / (N₀ : ℝ) := by
  rw [multiDirApproxSet_eq_iInter, Set.mem_iInter]
  simp only [mem_singleDirApproxSet_iff]

/-- Every single-direction approximation set `singleDirApproxSet g w v₀ N₀ θ` is open in
`TauCeti.holomorphicFunctions (⊤ : Opens ℂ)` with respect to the compact-open topology. -/
theorem isOpen_singleDirApproxSet (g : holomorphicFunctions (⊤ : Opens ℂ)) (w : ℂ)
    (v₀ N₀ : ℕ) (θ : ℝ) : IsOpen (singleDirApproxSet g w v₀ N₀ θ) := by
  rcases Nat.eq_zero_or_pos N₀ with rfl | hN₀
  · convert isOpen_empty
    ext f
    rw [mem_singleDirApproxSet_iff]
    simp only [Nat.cast_zero, div_zero, Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨0, Metric.mem_closedBall_self (Nat.cast_nonneg v₀), not_lt_of_ge (norm_nonneg _)⟩
  · have : LocallyCompactSpace (⊤ : Opens ℂ) := (⊤ : Opens ℂ).isOpen.locallyCompactSpace
    let ι : ℂ → (⊤ : Opens ℂ) := fun z ↦ ⟨z, Opens.mem_top z⟩
    have hι : Continuous ι := continuous_id.subtype_mk _
    let Φ : holomorphicFunctions (⊤ : Opens ℂ) × ℂ → ℝ := fun p ↦
      ‖(dirTranslationOp w θ p.1 - g).val (ι p.2)‖
    have hΦ : Continuous Φ := by
      refine Continuous.norm ?_
      have h1 : Continuous (fun p : holomorphicFunctions (⊤ : Opens ℂ) × ℂ ↦
          (dirTranslationOp w θ p.1 - g).val) :=
        continuous_subtype_val.comp
          (((dirTranslationOp w θ).continuous.comp continuous_fst).sub continuous_const)
      exact continuous_eval.comp (h1.prodMk (hι.comp continuous_snd))
    have hW : IsOpen (Φ ⁻¹' Set.Iio ((1 : ℝ) / (N₀ : ℝ))) := isOpen_Iio.preimage hΦ
    rw [isOpen_iff_mem_nhds]
    intro f hf
    rw [mem_singleDirApproxSet_iff] at hf
    have hsub : ∀ z ∈ Metric.closedBall (0 : ℂ) (v₀ : ℝ),
        ∃ u v, IsOpen u ∧ IsOpen v ∧ f ∈ u ∧ z ∈ v ∧
          u ×ˢ v ⊆ Φ ⁻¹' Set.Iio ((1 : ℝ) / (N₀ : ℝ)) := by
      intro z hz
      have hmem : (f, z) ∈ Φ ⁻¹' Set.Iio ((1 : ℝ) / (N₀ : ℝ)) := by
        simp only [Set.mem_preimage, Set.mem_Iio, Φ]
        have hval : (dirTranslationOp w θ f - g).val (ι z) =
            extend (dirTranslationOp w θ f - g) z :=
          (extend_apply (dirTranslationOp w θ f - g) (ι z)).symm
        rw [hval, extend_sub, extend_dirTranslationOp]
        exact hf z hz
      exact isOpen_prod_iff.mp hW f z hmem
    choose u v hu hv hfu hzv huv using hsub
    have hcov : Metric.closedBall (0 : ℂ) (v₀ : ℝ) ⊆
        ⋃ z : Metric.closedBall (0 : ℂ) (v₀ : ℝ), v z.1 z.2 := by
      intro z hz
      exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hzv z hz⟩
    obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : ℂ) (v₀ : ℝ)).elim_finite_subcover
      (fun z : Metric.closedBall (0 : ℂ) (v₀ : ℝ) ↦ v z.1 z.2)
      (fun z ↦ hv z.1 z.2) hcov
    let U : Set (holomorphicFunctions (⊤ : Opens ℂ)) := ⋂ z : t, u z.1.1 z.1.2
    have hUo : IsOpen U := isOpen_iInter_of_finite fun z ↦ hu z.1.1 z.1.2
    have hfU : f ∈ U := Set.mem_iInter.mpr fun z ↦ hfu z.1.1 z.1.2
    have hUS : U ⊆ singleDirApproxSet g w v₀ N₀ θ := by
      intro f' hf'
      rw [mem_singleDirApproxSet_iff]
      intro z' hz'
      obtain ⟨z, hzt, hz'v⟩ := Set.mem_iUnion₂.mp (ht hz')
      have hf'u : f' ∈ u z.1 z.2 := Set.mem_iInter.mp hf' ⟨z, hzt⟩
      have hlt : Φ (f', z') < (1 : ℝ) / (N₀ : ℝ) := huv z.1 z.2 ⟨hf'u, hz'v⟩
      simp only [Φ] at hlt
      have hval : (dirTranslationOp w θ f' - g).val (ι z') =
          extend (dirTranslationOp w θ f' - g) z' :=
        (extend_apply (dirTranslationOp w θ f' - g) (ι z')).symm
      rwa [hval, extend_sub, extend_dirTranslationOp] at hlt
    exact Filter.mem_of_superset (hUo.mem_nhds hfU) hUS

/-- Every multi-direction approximation set `multiDirApproxSet g w v₀ N₀ θ` is open in
`TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
theorem isOpen_multiDirApproxSet (g : holomorphicFunctions (⊤ : Opens ℂ)) (w : ℂ)
    {n₀ : ℕ} (v₀ N₀ : ℕ) (θ : Fin n₀ → ℝ) :
    IsOpen (multiDirApproxSet g w v₀ N₀ θ) := by
  rw [multiDirApproxSet_eq_iInter]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_singleDirApproxSet g w v₀ N₀ (θ j)

/-- The union `⋃ (m : ℕ) (_ : 1 ≤ m), multiDirApproxSet g (m : ℂ) v₀ N₀ θ` over positive natural
shifts is open in `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
theorem isOpen_biUnion_nat_multiDirApproxSet (g : holomorphicFunctions (⊤ : Opens ℂ))
    {n₀ : ℕ} (v₀ N₀ : ℕ) (θ : Fin n₀ → ℝ) :
    IsOpen (⋃ (m : ℕ) (_ : 1 ≤ m), multiDirApproxSet g (m : ℂ) v₀ N₀ θ) :=
  isOpen_iUnion fun m ↦ isOpen_iUnion fun _ ↦ isOpen_multiDirApproxSet g (m : ℂ) v₀ N₀ θ

/-- For any complex sequence `m : ℕ → ℂ`, the countable union
`⋃ s : ℕ, multiDirApproxSet g (m s) v₀ N₀ θ` is open in
`TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
theorem isOpen_iUnion_seq_multiDirApproxSet (g : holomorphicFunctions (⊤ : Opens ℂ))
    {n₀ : ℕ} (v₀ N₀ : ℕ) (θ : Fin n₀ → ℝ) (m : ℕ → ℂ) :
    IsOpen (⋃ s : ℕ, multiDirApproxSet g (m s) v₀ N₀ θ) :=
  isOpen_iUnion fun s ↦ isOpen_multiDirApproxSet g (m s) v₀ N₀ θ

end ApproxSets

/-! ### Section 3: Separability of `H(ℂ)` and Gaussian-Rational Polynomials -/

section GaussianRationalPolynomials

/-- The Fréchet algebra `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)` is separable under the
compact-open topology. -/
theorem separableSpace_entire :
    TopologicalSpace.SeparableSpace (holomorphicFunctions (⊤ : Opens ℂ)) := by
  have := secondCountableTopology_entire
  infer_instance

/-- The subset of `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)` consisting of complex polynomials
whose coefficients all belong to `ℚ + iℚ`. -/
def gaussianRatPolySet : Set (holomorphicFunctions (⊤ : Opens ℂ)) :=
  {f | ∃ P : Polynomial ℂ,
    (∀ d : ℕ, ∃ q₁ q₂ : ℚ, P.coeff d = (q₁ : ℂ) + (q₂ : ℂ) * Complex.I) ∧ ofPoly P = f}

/-- Definitional unfolding of `Papers.arxiv_2202_09654.gaussianRatPolySet`. -/
theorem gaussianRatPolySet_def :
    gaussianRatPolySet =
      {f | ∃ P : Polynomial ℂ,
        (∀ d : ℕ, ∃ q₁ q₂ : ℚ, P.coeff d = (q₁ : ℂ) + (q₂ : ℂ) * Complex.I) ∧ ofPoly P = f} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2202_09654.gaussianRatPolySet`. -/
@[simp, grind =]
theorem mem_gaussianRatPolySet_iff {f : holomorphicFunctions (⊤ : Opens ℂ)} :
    f ∈ gaussianRatPolySet ↔
      ∃ P : Polynomial ℂ,
        (∀ d : ℕ, ∃ q₁ q₂ : ℚ, P.coeff d = (q₁ : ℂ) + (q₂ : ℂ) * Complex.I) ∧ ofPoly P = f :=
  Iff.rfl

/-- The zero entire function belongs to `gaussianRatPolySet`. -/
theorem zero_mem_gaussianRatPolySet :
    (0 : holomorphicFunctions (⊤ : Opens ℂ)) ∈ gaussianRatPolySet :=
  ⟨0, fun _ ↦ ⟨0, 0, by simp⟩, map_zero ofPoly⟩

private noncomputable def polyOfRatList (l : List (ℚ × ℚ)) :
    holomorphicFunctions (⊤ : Opens ℂ) :=
  ofPoly (∑ i : Fin l.length,
    Polynomial.C (((l.get i).1 : ℂ) + ((l.get i).2 : ℂ) * Complex.I) *
      Polynomial.X ^ (i : ℕ))

/-- The set `gaussianRatPolySet` of polynomials with coefficients in `ℚ + iℚ` is countable. -/
theorem countable_gaussianRatPolySet : gaussianRatPolySet.Countable := by
  refine (Set.countable_range polyOfRatList).mono ?_
  rintro _ ⟨P, hP, rfl⟩
  choose q₁ q₂ hq using hP
  let l : List (ℚ × ℚ) := List.ofFn fun i : Fin (P.natDegree + 1) ↦ (q₁ i, q₂ i)
  refine ⟨l, ?_⟩
  simp only [polyOfRatList]
  congr 1
  have hlen : l.length = P.natDegree + 1 := List.length_ofFn
  calc
    ∑ i : Fin l.length,
        Polynomial.C (((l.get i).1 : ℂ) + ((l.get i).2 : ℂ) * Complex.I) *
          Polynomial.X ^ (i : ℕ)
      = ∑ i : Fin (P.natDegree + 1),
          Polynomial.C ((q₁ i : ℂ) + (q₂ i : ℂ) * Complex.I) * Polynomial.X ^ (i : ℕ) := by
        refine Finset.sum_bij (fun i _ ↦ i.cast hlen) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro i₁ _ i₂ _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j _
          exact ⟨j.cast hlen.symm, Finset.mem_univ _, Fin.ext rfl⟩
        · intro i _
          have hget : l.get i = (q₁ i, q₂ i) := by
            rw [List.get_eq_getElem, List.getElem_ofFn]
          rw [hget]
          rfl
    _ = ∑ i : Fin (P.natDegree + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ (i : ℕ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hq i]
    _ = ∑ d ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff d) * Polynomial.X ^ d :=
        Fin.sum_univ_eq_sum_range
          (fun d ↦ Polynomial.C (P.coeff d) * Polynomial.X ^ d) (P.natDegree + 1)
    _ = P := P.as_sum_range_C_mul_X_pow.symm

private lemma exists_gaussianRat_close (w : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q₁ q₂ : ℚ, ‖((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) - w‖ < δ := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  obtain ⟨q₁, hq₁⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast w.re (δ / 2) hδ2
  obtain ⟨q₂, hq₂⟩ := Metric.denseRange_iff.mp Rat.denseRange_cast w.im (δ / 2) hδ2
  refine ⟨q₁, q₂, ?_⟩
  rw [Real.dist_eq, abs_sub_comm] at hq₁ hq₂
  have hdecomp : ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) - w =
      (((q₁ : ℝ) - w.re : ℝ) : ℂ) + (((q₂ : ℝ) - w.im : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im w]
    push_cast
    ring
  rw [hdecomp]
  calc
    ‖(((q₁ : ℝ) - w.re : ℝ) : ℂ) + (((q₂ : ℝ) - w.im : ℝ) : ℂ) * Complex.I‖
      ≤ ‖(((q₁ : ℝ) - w.re : ℝ) : ℂ)‖ +
          ‖(((q₂ : ℝ) - w.im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |(q₁ : ℝ) - w.re| + |(q₂ : ℝ) - w.im| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ < δ / 2 + δ / 2 := add_lt_add hq₁ hq₂
    _ = δ := add_halves δ

private lemma exists_gaussianRatPoly_approx_on_closedBall
    (f : holomorphicFunctions (⊤ : Opens ℂ)) (k : ℕ) :
    ∃ F ∈ gaussianRatPolySet, ∀ z ∈ Metric.closedBall (0 : ℂ) (k : ℝ),
      ‖extend F z - extend f z‖ < (1 : ℝ) / ((k : ℝ) + 1) := by
  have hopen : IsOpen (singleDirApproxSet f 0 k (2 * (k + 1)) 0) :=
    isOpen_singleDirApproxSet f 0 k (2 * (k + 1)) 0
  have hf_mem : f ∈ singleDirApproxSet f 0 k (2 * (k + 1)) 0 := by
    rw [mem_singleDirApproxSet_iff]
    intro z _
    rw [dirTranslationShift_zero_left, add_zero, sub_self, norm_zero]
    positivity
  obtain ⟨g, hgU, hgP⟩ := dense_polySubalgebra.inter_open_nonempty
    (singleDirApproxSet f 0 k (2 * (k + 1)) 0) hopen ⟨f, hf_mem⟩
  rw [SetLike.mem_coe, mem_polySubalgebra_iff] at hgP
  obtain ⟨P, rfl⟩ := hgP
  rw [mem_singleDirApproxSet_iff] at hgU
  let M : ℕ := P.natDegree + 1
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  let R₁ : ℝ := (k : ℝ) + 1
  have hR₁_ge_one : 1 ≤ R₁ := by
    dsimp only [R₁]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  let δ : ℝ := (1 : ℝ) / (2 * R₁ * (M : ℝ) * R₁ ^ M)
  have hδ : 0 < δ := by positivity
  choose q₁ q₂ hq using fun d : ℕ ↦ exists_gaussianRat_close (P.coeff d) hδ
  let Q : Polynomial ℂ :=
    ∑ d ∈ Finset.range M,
      Polynomial.monomial d ((q₁ d : ℂ) + (q₂ d : ℂ) * Complex.I)
  have hQ_mem : ofPoly Q ∈ gaussianRatPolySet := by
    refine ⟨Q, fun d ↦ ?_, rfl⟩
    dsimp only [Q]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_range]
    split_ifs
    · exact ⟨q₁ d, q₂ d, rfl⟩
    · exact ⟨0, 0, by simp⟩
  refine ⟨ofPoly Q, hQ_mem, fun z hz ↦ ?_⟩
  have hz_norm : ‖z‖ ≤ R₁ := by
    have hzk : ‖z‖ ≤ (k : ℝ) := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    dsimp only [R₁]
    linarith
  have hQP_eval : Q.eval z - P.eval z =
      ∑ d ∈ Finset.range M,
        (((q₁ d : ℂ) + (q₂ d : ℂ) * Complex.I) - P.coeff d) * z ^ d := by
    conv_lhs => rw [P.as_sum_range]
    simp only [Q, M, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
      ← Finset.sum_sub_distrib, sub_mul]
  have hQP_bound : ‖Q.eval z - P.eval z‖ ≤ (1 : ℝ) / (2 * R₁) := by
    rw [hQP_eval]
    calc
      ‖∑ d ∈ Finset.range M,
          (((q₁ d : ℂ) + (q₂ d : ℂ) * Complex.I) - P.coeff d) * z ^ d‖
        ≤ ∑ d ∈ Finset.range M,
            ‖(((q₁ d : ℂ) + (q₂ d : ℂ) * Complex.I) - P.coeff d) * z ^ d‖ := norm_sum_le _ _
      _ = ∑ d ∈ Finset.range M,
            ‖((q₁ d : ℂ) + (q₂ d : ℂ) * Complex.I) - P.coeff d‖ * ‖z‖ ^ d := by
          simp only [norm_mul, norm_pow]
      _ ≤ ∑ _d ∈ Finset.range M, δ * R₁ ^ M := by
          gcongr with d hd
          · exact (hq d).le
          · calc
              ‖z‖ ^ d ≤ R₁ ^ d := pow_le_pow_left₀ (norm_nonneg z) hz_norm d
              _ ≤ R₁ ^ M := pow_le_pow_right₀ hR₁_ge_one (Finset.mem_range.mp hd).le
      _ = (M : ℝ) * (δ * R₁ ^ M) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (1 : ℝ) / (2 * R₁) := by
          dsimp only [δ]
          field_simp
  have hPf_bound : ‖P.eval z - extend f z‖ < (1 : ℝ) / (2 * R₁) := by
    have h := hgU z hz
    rw [dirTranslationShift_zero_left, add_zero, extend_ofPoly] at h
    convert h using 2
    dsimp only [R₁]
    push_cast
    ring
  rw [extend_ofPoly]
  calc
    ‖Q.eval z - extend f z‖
      = ‖(Q.eval z - P.eval z) + (P.eval z - extend f z)‖ := by ring_nf
    _ ≤ ‖Q.eval z - P.eval z‖ + ‖P.eval z - extend f z‖ := norm_add_le _ _
    _ < (1 : ℝ) / (2 * R₁) + (1 : ℝ) / (2 * R₁) := add_lt_add_of_le_of_lt hQP_bound hPf_bound
    _ = (1 : ℝ) / R₁ := by
        dsimp only [R₁]
        field_simp
        ring

/-- Complex polynomials with coefficients in `ℚ + iℚ` are dense in
`TauCeti.holomorphicFunctions (⊤ : Opens ℂ)` with respect to the compact-open topology. -/
theorem dense_gaussianRatPolySet : Dense gaussianRatPolySet := by
  intro f
  choose F hF_mem hF_approx using exists_gaussianRatPoly_approx_on_closedBall f
  have htend : Tendsto F atTop (𝓝 f) := by
    rw [tendsto_atTop_entire_iff_forall_closedBall]
    intro R _hR ε hε
    refine ⟨max ⌈R⌉₊ ⌈1 / ε⌉₊, fun n hn z hz ↦ ?_⟩
    have hRn : R ≤ (n : ℝ) := by
      have h1 : ⌈R⌉₊ ≤ n := (le_max_left _ _).trans hn
      exact (Nat.le_ceil R).trans (by exact_mod_cast h1)
    have hzn : z ∈ Metric.closedBall (0 : ℂ) (n : ℝ) :=
      Metric.closedBall_subset_closedBall hRn hz
    have hεn : (1 : ℝ) / ((n : ℝ) + 1) < ε := by
      have h2 : ⌈1 / ε⌉₊ ≤ n := (le_max_right _ _).trans hn
      have hlt : 1 / ε < (n : ℝ) + 1 := by
        have hle : 1 / ε ≤ (n : ℝ) := (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast h2)
        linarith
      exact (div_lt_comm₀ hε (by positivity)).mp hlt
    exact (hF_approx n z hzn).trans hεn
  exact mem_closure_of_tendsto htend (Eventually.of_forall hF_mem)

/-- An explicit sequence `ℕ → TauCeti.holomorphicFunctions (⊤ : Opens ℂ)` enumerating all complex
polynomials with coefficients in `ℚ + iℚ`. -/
noncomputable def gaussianRatPolySeq : ℕ → holomorphicFunctions (⊤ : Opens ℂ) :=
  (countable_gaussianRatPolySet.exists_eq_range ⟨0, zero_mem_gaussianRatPolySet⟩).choose

/-- The range of `gaussianRatPolySeq` is precisely `gaussianRatPolySet`. -/
theorem range_gaussianRatPolySeq : Set.range gaussianRatPolySeq = gaussianRatPolySet :=
  (countable_gaussianRatPolySet.exists_eq_range ⟨0, zero_mem_gaussianRatPolySet⟩).choose_spec.symm

/-- Every term `gaussianRatPolySeq k` is a polynomial with coefficients in `ℚ + iℚ`. -/
theorem gaussianRatPolySeq_mem (k : ℕ) : gaussianRatPolySeq k ∈ gaussianRatPolySet := by
  rw [← range_gaussianRatPolySeq]
  exact Set.mem_range_self k

/-- The enumeration `gaussianRatPolySeq` of polynomials over `ℚ + iℚ` has dense range in
`TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
theorem denseRange_gaussianRatPolySeq : DenseRange gaussianRatPolySeq := by
  rw [DenseRange, range_gaussianRatPolySeq]
  exact dense_gaussianRatPolySet

end GaussianRationalPolynomials

/-! ### Section 4: Universal Sets, Baire Intersection `V`, and Simultaneous Approximation `SA` -/

section SimultaneousApproximation

/-- Countable Baire intersection set `V` of entire functions whose directional translates along
`m` approximate every `p k` on `Metric.closedBall 0 v` within `1 / N` simultaneously across the
first `n` angles of `θ`, for all `v ≥ 1`, `N ≥ 1`, `k : ℕ`, and `n ≥ 2`. -/
noncomputable def baireIntersectionSet (p : ℕ → holomorphicFunctions (⊤ : Opens ℂ))
    (m : ℕ → ℂ) (θ : ℕ → ℝ) : Set (holomorphicFunctions (⊤ : Opens ℂ)) :=
  ⋂ (v : ℕ) (_ : 1 ≤ v) (N : ℕ) (_ : 1 ≤ N) (k : ℕ) (n : ℕ) (_ : 2 ≤ n),
    ⋃ s : ℕ, multiDirApproxSet (p k) (m s) v N (fun j : Fin n ↦ θ j)

/-- Definitional unfolding of `Papers.arxiv_2202_09654.baireIntersectionSet`. -/
theorem baireIntersectionSet_def (p : ℕ → holomorphicFunctions (⊤ : Opens ℂ))
    (m : ℕ → ℂ) (θ : ℕ → ℝ) :
    baireIntersectionSet p m θ =
      ⋂ (v : ℕ) (_ : 1 ≤ v) (N : ℕ) (_ : 1 ≤ N) (k : ℕ) (n : ℕ) (_ : 2 ≤ n),
        ⋃ s : ℕ, multiDirApproxSet (p k) (m s) v N (fun j : Fin n ↦ θ j) :=
  rfl

/-- The countable intersection set `baireIntersectionSet p m θ` is a `Gδ` subset of
`TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
theorem isGδ_baireIntersectionSet (p : ℕ → holomorphicFunctions (⊤ : Opens ℂ))
    (m : ℕ → ℂ) (θ : ℕ → ℝ) : IsGδ (baireIntersectionSet p m θ) := by
  rw [baireIntersectionSet_def]
  refine .iInter fun v ↦ ?_
  have : Countable (1 ≤ v) := Subsingleton.to_countable
  refine .iInter fun _ ↦ .iInter fun N ↦ ?_
  have : Countable (1 ≤ N) := Subsingleton.to_countable
  refine .iInter fun _ ↦ .iInter fun k ↦ .iInter fun n ↦ ?_
  have : Countable (2 ≤ n) := Subsingleton.to_countable
  exact .iInter fun _ ↦
    (isOpen_iUnion_seq_multiDirApproxSet (p k) v N (fun j : Fin n ↦ θ j) m).isGδ

/-- The simultaneous approximation set `SA`: entire functions `f` such that for every target
`g : H(ℂ)`, some sequence `lam` taking values in `Set.range m` yields uniform convergence on
compacta `dirTranslationOp (lam n) a f → g` simultaneously for all angles `a ∈ Set.range θ`. -/
noncomputable def simultaneousApproxSet (m : ℕ → ℂ) (θ : ℕ → ℝ) :
    Set (holomorphicFunctions (⊤ : Opens ℂ)) :=
  {f | ∀ g : holomorphicFunctions (⊤ : Opens ℂ), ∃ lam : ℕ → ℂ,
    (∀ n : ℕ, lam n ∈ Set.range m) ∧
      ∀ a ∈ Set.range θ, ∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn (fun n z ↦ extend (dirTranslationOp (lam n) a f) z)
          (extend g) Filter.atTop K}

/-- Definitional unfolding of `Papers.arxiv_2202_09654.simultaneousApproxSet`. -/
theorem simultaneousApproxSet_def (m : ℕ → ℂ) (θ : ℕ → ℝ) :
    simultaneousApproxSet m θ =
      {f | ∀ g : holomorphicFunctions (⊤ : Opens ℂ), ∃ lam : ℕ → ℂ,
        (∀ n : ℕ, lam n ∈ Set.range m) ∧
          ∀ a ∈ Set.range θ, ∀ K : Set ℂ, IsCompact K →
            TendstoUniformlyOn (fun n z ↦ extend (dirTranslationOp (lam n) a f) z)
              (extend g) Filter.atTop K} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2202_09654.simultaneousApproxSet`. -/
@[simp, grind =]
theorem mem_simultaneousApproxSet_iff (m : ℕ → ℂ) (θ : ℕ → ℝ)
    (f : holomorphicFunctions (⊤ : Opens ℂ)) :
    f ∈ simultaneousApproxSet m θ ↔
      ∀ g : holomorphicFunctions (⊤ : Opens ℂ), ∃ lam : ℕ → ℂ,
        (∀ n : ℕ, lam n ∈ Set.range m) ∧
          ∀ a ∈ Set.range θ, ∀ K : Set ℂ, IsCompact K →
            TendstoUniformlyOn (fun n z ↦ extend (dirTranslationOp (lam n) a f) z)
              (extend g) Filter.atTop K :=
  Iff.rfl

/-- Compact-supremum (`sSup`) characterization of `simultaneousApproxSet m θ` over nonempty
compact subsets `K ⊆ ℂ`. -/
theorem mem_simultaneousApproxSet_iff_sSup (m : ℕ → ℂ) (θ : ℕ → ℝ)
    (f : holomorphicFunctions (⊤ : Opens ℂ)) :
    f ∈ simultaneousApproxSet m θ ↔
      ∀ g : holomorphicFunctions (⊤ : Opens ℂ), ∃ lam : ℕ → ℂ,
        (∀ n : ℕ, lam n ∈ Set.range m) ∧
          ∀ a ∈ Set.range θ, ∀ K : Set ℂ, IsCompact K → K.Nonempty →
            Filter.Tendsto
              (fun n ↦ sSup ((fun z : ℂ ↦
                ‖extend f (z + dirTranslationShift (lam n) a) - extend g z‖) '' K))
              Filter.atTop (nhds 0) := by
  rw [mem_simultaneousApproxSet_iff]
  refine forall_congr' fun g ↦ exists_congr fun lam ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun a _ ↦ ?_
  have hcont : ∀ n : ℕ,
      Continuous (fun z : ℂ ↦ ‖extend f (z + dirTranslationShift (lam n) a) - extend g z‖) :=
    fun n ↦ (((differentiable_extend f).continuous.comp
      (continuous_id.add continuous_const)).sub (differentiable_extend g).continuous).norm
  constructor
  · intro h K hK hne
    have hKconv := Metric.tendstoUniformlyOn_iff.mp (h K hK)
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hKconv ε hε] with n hn
    have ⟨z₀, hz₀⟩ := hne
    have hbdd : BddAbove ((fun z : ℂ ↦
        ‖extend f (z + dirTranslationShift (lam n) a) - extend g z‖) '' K) :=
      (hK.image (hcont n)).bddAbove
    have hnonneg : 0 ≤ sSup ((fun z : ℂ ↦
        ‖extend f (z + dirTranslationShift (lam n) a) - extend g z‖) '' K) :=
      (norm_nonneg _).trans (le_csSup hbdd ⟨z₀, hz₀, rfl⟩)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg,
      isCompact_sSup_lt_iff hK hne (hcont n).continuousOn]
    intro z hz
    simpa only [dist_eq_norm, norm_sub_rev, extend_dirTranslationOp] using hn z hz
  · intro h K hK
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact tendstoUniformlyOn_empty
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have htend := (Metric.tendsto_nhds.mp (h K hK hne)) ε hε
      filter_upwards [htend] with n hn z hz
      have ⟨z₀, hz₀⟩ := hne
      have hbdd : BddAbove ((fun w : ℂ ↦
          ‖extend f (w + dirTranslationShift (lam n) a) - extend g w‖) '' K) :=
        (hK.image (hcont n)).bddAbove
      have hnonneg : 0 ≤ sSup ((fun w : ℂ ↦
          ‖extend f (w + dirTranslationShift (lam n) a) - extend g w‖) '' K) :=
        (norm_nonneg _).trans (le_csSup hbdd ⟨z₀, hz₀, rfl⟩)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg,
        isCompact_sSup_lt_iff hK hne (hcont n).continuousOn] at hn
      simpa only [dist_eq_norm, norm_sub_rev, extend_dirTranslationOp] using hn z hz

/-- Operator-convergence characterization of `simultaneousApproxSet m θ`: membership is equivalent
to the existence, for each target `g : H(ℂ)`, of a common index sequence `s : ℕ → ℕ` along which
`dirTranslationOp (m (s n)) (θ v) f` converges to `g` in `H(ℂ)` for every `v : ℕ`. -/
theorem mem_simultaneousApproxSet_iff_tendsto_dirTranslationOp (m : ℕ → ℂ) (θ : ℕ → ℝ)
    (f : holomorphicFunctions (⊤ : Opens ℂ)) :
    f ∈ simultaneousApproxSet m θ ↔
      ∀ g : holomorphicFunctions (⊤ : Opens ℂ), ∃ s : ℕ → ℕ,
        ∀ v : ℕ, Filter.Tendsto
          (fun n ↦ dirTranslationOp (m (s n)) (θ v) f) Filter.atTop (nhds g) := by
  rw [mem_simultaneousApproxSet_iff]
  refine forall_congr' fun g ↦ ?_
  constructor
  · rintro ⟨lam, hlam, hconv⟩
    choose s hs using hlam
    refine ⟨s, fun v ↦ ?_⟩
    rw [tendsto_entire_iff_tendstoLocallyUniformly, tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    simpa only [hs] using hconv (θ v) ⟨v, rfl⟩ K hK
  · rintro ⟨s, hs⟩
    refine ⟨fun n ↦ m (s n), fun n ↦ ⟨s n, rfl⟩, ?_⟩
    rintro _ ⟨v, rfl⟩ K hK
    have hv := hs v
    rw [tendsto_entire_iff_tendstoLocallyUniformly,
      tendstoLocallyUniformly_iff_forall_isCompact] at hv
    exact hv K hK

/-- Single-angle universal translation set `E_θ`: entire functions `f` whose directional
translates `{dirTranslationOp (m n) θ f | n : ℕ}` are dense in `H(ℂ)`. -/
noncomputable def singleAngleUniversalSet (m : ℕ → ℂ) (θ : ℝ) :
    Set (holomorphicFunctions (⊤ : Opens ℂ)) :=
  {f | Dense (Set.range fun n : ℕ ↦ dirTranslationOp (m n) θ f)}

/-- Definitional unfolding of `Papers.arxiv_2202_09654.singleAngleUniversalSet`. -/
theorem singleAngleUniversalSet_def (m : ℕ → ℂ) (θ : ℝ) :
    singleAngleUniversalSet m θ =
      {f | Dense (Set.range fun n : ℕ ↦ dirTranslationOp (m n) θ f)} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2202_09654.singleAngleUniversalSet`. -/
@[simp, grind =]
theorem mem_singleAngleUniversalSet_iff (m : ℕ → ℂ) (θ : ℝ)
    (f : holomorphicFunctions (⊤ : Opens ℂ)) :
    f ∈ singleAngleUniversalSet m θ ↔
      Dense (Set.range fun n : ℕ ↦ dirTranslationOp (m n) θ f) :=
  Iff.rfl

/-- Common individual universal set `E = ⋂ v, E_{θ v}`: entire functions `f` that are individually
universal along `(m n e^{2πi θ_v})_n` for every `v : ℕ` (allowing the approximating index sequence
to depend on `v`). -/
noncomputable def commonIndividualUniversalSet (m : ℕ → ℂ) (θ : ℕ → ℝ) :
    Set (holomorphicFunctions (⊤ : Opens ℂ)) :=
  ⋂ v : ℕ, singleAngleUniversalSet m (θ v)

/-- Definitional unfolding of `Papers.arxiv_2202_09654.commonIndividualUniversalSet`. -/
theorem commonIndividualUniversalSet_def (m : ℕ → ℂ) (θ : ℕ → ℝ) :
    commonIndividualUniversalSet m θ = ⋂ v : ℕ, singleAngleUniversalSet m (θ v) :=
  rfl

/-- Membership characterization for `Papers.arxiv_2202_09654.commonIndividualUniversalSet`. -/
@[simp, grind =]
theorem mem_commonIndividualUniversalSet_iff (m : ℕ → ℂ) (θ : ℕ → ℝ)
    (f : holomorphicFunctions (⊤ : Opens ℂ)) :
    f ∈ commonIndividualUniversalSet m θ ↔
      ∀ v : ℕ, Dense (Set.range fun n : ℕ ↦ dirTranslationOp (m n) (θ v) f) := by
  simp [commonIndividualUniversalSet_def]

/-- Every simultaneously approximating entire function in `simultaneousApproxSet m θ` belongs to
the common individual universal set `commonIndividualUniversalSet m θ` (`SA ⊆ E`). -/
theorem simultaneousApproxSet_subset_commonIndividualUniversalSet
    (m : ℕ → ℂ) (θ : ℕ → ℝ) :
    simultaneousApproxSet m θ ⊆ commonIndividualUniversalSet m θ := by
  intro f hf
  rw [mem_commonIndividualUniversalSet_iff]
  intro v g
  obtain ⟨s, hs⟩ := (mem_simultaneousApproxSet_iff_tendsto_dirTranslationOp m θ f).mp hf g
  exact mem_closure_of_tendsto (hs v) (Eventually.of_forall fun n ↦ ⟨s n, rfl⟩)

/-- Every entire function in `simultaneousApproxSet m θ` belongs to the countable intersection
`baireIntersectionSet p m θ` (`SA ⊆ V`) for any sequence `p : ℕ → H(ℂ)`. -/
theorem simultaneousApproxSet_subset_baireIntersectionSet
    (p : ℕ → holomorphicFunctions (⊤ : Opens ℂ)) (m : ℕ → ℂ) (θ : ℕ → ℝ) :
    simultaneousApproxSet m θ ⊆ baireIntersectionSet p m θ := by
  intro f hf
  rw [baireIntersectionSet_def]
  simp only [Set.mem_iInter, Set.mem_iUnion]
  intro v _hv N hN k n _hn
  obtain ⟨s, hs⟩ := (mem_simultaneousApproxSet_iff_tendsto_dirTranslationOp m θ f).mp hf (p k)
  have hε : 0 < (1 : ℝ) / (N : ℝ) := by positivity
  have hev : ∀ j : Fin n, ∀ᶠ t in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) (v : ℝ),
      ‖extend f (z + dirTranslationShift (m (s t)) (θ j)) - extend (p k) z‖ <
        (1 : ℝ) / (N : ℝ) := by
    intro j
    obtain ⟨T, hT⟩ := (tendsto_atTop_entire_iff_forall_closedBall.mp (hs j))
      (v : ℝ) (Nat.cast_nonneg v) ((1 : ℝ) / (N : ℝ)) hε
    filter_upwards [Filter.eventually_ge_atTop T] with t ht z hz
    simpa only [extend_dirTranslationOp] using hT t ht z hz
  obtain ⟨t₀, ht₀⟩ := (Filter.eventually_all.mpr hev).exists
  refine ⟨s t₀, ?_⟩
  rw [mem_multiDirApproxSet_iff]
  exact ht₀

/-- Whenever `p : ℕ → H(ℂ)` has dense range in `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`, every
entire function in `baireIntersectionSet p m θ` achieves simultaneous approximation across all
angles in `Set.range θ` (`V ⊆ SA`). -/
theorem baireIntersectionSet_subset_simultaneousApproxSet
    {p : ℕ → holomorphicFunctions (⊤ : Opens ℂ)} (hp : DenseRange p)
    (m : ℕ → ℂ) (θ : ℕ → ℝ) :
    baireIntersectionSet p m θ ⊆ simultaneousApproxSet m θ := by
  intro f hf
  rw [baireIntersectionSet_def] at hf
  simp only [Set.mem_iInter, Set.mem_iUnion] at hf
  rw [mem_simultaneousApproxSet_iff_tendsto_dirTranslationOp]
  intro g
  have hexists : ∀ n : ℕ, ∃ s₀ : ℕ,
      ∀ (j : Fin (max n 2)), ∀ z ∈ Metric.closedBall (0 : ℂ) ((max n 2 : ℕ) : ℝ),
        ‖extend (dirTranslationOp (m s₀) (θ j) f) z - extend g z‖ <
          (1 : ℝ) / ((max n 2 : ℕ) : ℝ) := by
    intro n
    let n' : ℕ := max n 2
    have hn'2 : 2 ≤ n' := le_max_right n 2
    have hn'1 : 1 ≤ n' := by omega
    have h2n'1 : 1 ≤ 2 * n' := by omega
    have hopen : IsOpen (singleDirApproxSet g 0 n' (2 * n') 0) :=
      isOpen_singleDirApproxSet g 0 n' (2 * n') 0
    have hg_mem : g ∈ singleDirApproxSet g 0 n' (2 * n') 0 := by
      rw [mem_singleDirApproxSet_iff]
      intro z _
      rw [dirTranslationShift_zero_left, add_zero, sub_self, norm_zero]
      positivity
    obtain ⟨k₀, hk₀⟩ := hp.exists_mem_open hopen ⟨g, hg_mem⟩
    rw [mem_singleDirApproxSet_iff] at hk₀
    obtain ⟨s₀, hs₀⟩ := hf n' hn'1 (2 * n') h2n'1 k₀ n' hn'2
    rw [mem_multiDirApproxSet_iff] at hs₀
    refine ⟨s₀, fun j z hz ↦ ?_⟩
    have hfp := hs₀ j z hz
    have hpg := hk₀ z hz
    rw [dirTranslationShift_zero_left, add_zero] at hpg
    rw [extend_dirTranslationOp]
    calc
      ‖extend f (z + dirTranslationShift (m s₀) (θ j)) - extend g z‖
        = ‖(extend f (z + dirTranslationShift (m s₀) (θ j)) - extend (p k₀) z) +
            (extend (p k₀) z - extend g z)‖ := by ring_nf
      _ ≤ ‖extend f (z + dirTranslationShift (m s₀) (θ j)) - extend (p k₀) z‖ +
            ‖extend (p k₀) z - extend g z‖ := norm_add_le _ _
      _ < (1 : ℝ) / ((2 * n' : ℕ) : ℝ) + (1 : ℝ) / ((2 * n' : ℕ) : ℝ) :=
          add_lt_add hfp hpg
      _ = (1 : ℝ) / (n' : ℝ) := by
          push_cast
          field_simp
          ring
  choose s hs using hexists
  refine ⟨s, fun v ↦ ?_⟩
  rw [tendsto_atTop_entire_iff_forall_closedBall]
  intro R hR ε hε
  refine ⟨max (v + 1) (max ⌈R⌉₊ (⌈1 / ε⌉₊ + 1)), fun n hn z hz ↦ ?_⟩
  let n' : ℕ := max n 2
  have hvn' : v < n' := by
    have hv1 : v + 1 ≤ n := (le_max_left _ _).trans hn
    dsimp only [n']
    omega
  have hRn' : R ≤ (n' : ℝ) := by
    have h1 : ⌈R⌉₊ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have h2 : n ≤ n' := le_max_left n 2
    exact (Nat.le_ceil R).trans (by exact_mod_cast h1.trans h2)
  have hzn' : z ∈ Metric.closedBall (0 : ℂ) (n' : ℝ) :=
    Metric.closedBall_subset_closedBall hRn' hz
  have hεn' : (1 : ℝ) / (n' : ℝ) < ε := by
    have h1 : ⌈1 / ε⌉₊ + 1 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have h2 : n ≤ n' := le_max_left n 2
    have hn'pos : (0 : ℝ) < (n' : ℝ) := by
      have : 2 ≤ n' := le_max_right n 2
      positivity
    have hlt : 1 / ε < (n' : ℝ) := by
      have hceil : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil (1 / ε)
      have hnat : (⌈1 / ε⌉₊ : ℝ) + 1 ≤ (n' : ℝ) := by exact_mod_cast h1.trans h2
      linarith
    exact (div_lt_comm₀ hε hn'pos).mp hlt
  have hj := hs n ⟨v, hvn'⟩ z hzn'
  exact hj.trans hεn'

/-- Whenever `p : ℕ → H(ℂ)` has dense range in `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`, the
simultaneous approximation set `simultaneousApproxSet m θ` coincides with the countable Baire
intersection `baireIntersectionSet p m θ` (`SA = V`). -/
theorem simultaneousApproxSet_eq_baireIntersectionSet
    {p : ℕ → holomorphicFunctions (⊤ : Opens ℂ)} (hp : DenseRange p)
    (m : ℕ → ℂ) (θ : ℕ → ℝ) :
    simultaneousApproxSet m θ = baireIntersectionSet p m θ :=
  Set.Subset.antisymm
    (simultaneousApproxSet_subset_baireIntersectionSet p m θ)
    (baireIntersectionSet_subset_simultaneousApproxSet hp m θ)

end SimultaneousApproximation

end Papers.arxiv_2202_09654
