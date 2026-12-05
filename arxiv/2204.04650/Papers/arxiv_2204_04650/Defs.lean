module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lele Liu, Shengming Hu, Changxiang He,
   "Maximum principal ratio of the signless Laplacian of graphs", arXiv:2204.04650,
   https://arxiv.org/abs/2204.04650, DOI: https://doi.org/10.1016/j.laa.2022.08.026. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import Mathlib.Analysis.Real.Sqrt

/-!
# Core Definitions for the Maximum Signless Laplacian Principal Ratio

This module sets up the canonical definitions and basic Perron–Frobenius, Rayleigh-quotient,
path, and kite-graph API for the formalization of Lele Liu, Shengming Hu, and Changxiang He,
*Maximum principal ratio of the signless Laplacian of graphs* (`arXiv:2204.04650`).

## Main declarations

- **Perron–Frobenius for `Q(G)`**: `isIrreducible_signlessLapMatrix`, `principalQVec`,
  `normalizedQVec`, `principalRatio`, `principalRatio_ge_one`, `principalRatio_eq_one_iff`,
  `Iso.principalRatio_eq`, `signlessLapSpectralRadius_lt_of_lt`,
  `dotProduct_signlessLapMatrix_sup_edge`, `dotProduct_signlessLapMatrix_sub_of_le`.
- **Kite (lollipop) graphs**: `kiteGraph`, `IsKiteGraph`, `kiteGraph_connected`,
  `kiteGraph_degree_zero`, `kiteGraph_degree_internal`, `kiteGraph_degree_attach`,
  `kiteGraph_degree_clique`, `kiteGraph_signlessLapSpectralRadius_gt`.
- **Paths and recurrence quantities**: `IsShortestPath`, `IsPendantPath`, `sigma`, `USeq`,
  `IsMaxPrincipalRatio`.
-/

public section

open SimpleGraph Matrix
open scoped BigOperators Matrix

namespace Papers.arxiv_2204_04650

/-! ### 1. Perron–Frobenius Theory for the Signless Laplacian -/

section PerronFrobenius

variable {V : Type*} [Fintype V]

omit [Fintype V] in
private lemma quiverPath_mono {A B : Matrix V V ℝ} (hAB : ∀ i j, A i j ≤ B i j)
    {u v : V} (p : @Quiver.Path V A.toQuiver u v) :
    ∃ q : @Quiver.Path V B.toQuiver u v,
      @Quiver.Path.length V B.toQuiver u v q = @Quiver.Path.length V A.toQuiver u v p := by
  let _ : Quiver V := A.toQuiver
  induction p with
  | nil => exact ⟨@Quiver.Path.nil V B.toQuiver u, rfl⟩
  | cons p h ih =>
      obtain ⟨q, hq⟩ := ih
      have hpos : 0 < B _ _ := lt_of_lt_of_le h.down (hAB _ _)
      refine ⟨@Quiver.Path.cons V B.toQuiver _ _ _ q ⟨hpos⟩, ?_⟩
      change @Quiver.Path.length V B.toQuiver _ _ q + 1 =
        @Quiver.Path.length V A.toQuiver _ _ p + 1
      omega

/-- For a connected finite simple graph on a nontrivial vertex type, `G.signlessLapMatrix ℝ` is
irreducible. -/
theorem isIrreducible_signlessLapMatrix [Nontrivial V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    (G.signlessLapMatrix ℝ).IsIrreducible := by
  have hadj := hG.isIrreducible_adjMatrix
  have hle : ∀ i j, G.adjMatrix ℝ i j ≤ G.signlessLapMatrix ℝ i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte,
        SimpleGraph.signlessLapMatrix_apply_eq]
      positivity
    · simp [SimpleGraph.adjMatrix_apply, SimpleGraph.signlessLapMatrix_apply_ne, hij]
  refine ⟨G.signlessLapMatrix_nonneg, fun i j ↦ ?_⟩
  obtain ⟨p, hp⟩ := hadj.2 i j
  obtain ⟨q, hq⟩ := quiverPath_mono hle p
  exact ⟨q, hq.symm ▸ hp⟩

/-- Every nonzero nonnegative eigenvector of `G.signlessLapMatrix ℝ` for a connected graph `G` has
strictly positive entries. -/
theorem pos_of_signlessLapMatrix_mulVec_eq_smul [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (hw0 : w ≠ 0)
    {r : ℝ} (heig : G.signlessLapMatrix ℝ *ᵥ w = r • w) (i : V) :
    0 < w i := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hw0
    have hwj : 0 < w j := (hw j).lt_of_ne' hj
    exact Subsingleton.elim i j ▸ hwj
  · exact (isIrreducible_signlessLapMatrix hG).pos_of_mulVec_eq_smul hw hw0 heig i

/-- Every connected finite simple graph admits a unique strictly positive unit eigenvector for
`G.signlessLapSpectralRadius`. -/
theorem existsUnique_pos_unit_QVec [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    ∃! x : V → ℝ, (∀ v, 0 < x v) ∧ x ⬝ᵥ x = 1 ∧
      G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v, hv_nn, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_signlessLapSpectralRadius
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  have hv_pos : ∀ i, 0 < v i := pos_of_signlessLapMatrix_mulVec_eq_smul hG hv_nn hv_ne heig
  refine ⟨v, ⟨hv_pos, hv1, heig⟩, fun w ⟨hw_pos, hw1, hweig⟩ ↦ ?_⟩
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · obtain ⟨i₀⟩ := hG.nonempty
    let : Unique V := uniqueOfSubsingleton i₀
    have hvi : v default * v default = 1 := by
      simpa [dotProduct, Fintype.sum_unique] using hv1
    have hwi : w default * w default = 1 := by
      simpa [dotProduct, Fintype.sum_unique] using hw1
    have hv_eq : v default = 1 := by nlinarith [hv_pos default]
    have hw_eq : w default = 1 := by nlinarith [hw_pos default]
    ext i
    rw [Subsingleton.elim i default, hv_eq, hw_eq]
  · have hirr := isIrreducible_signlessLapMatrix hG
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw1
    obtain ⟨c, hc_pos, hwc⟩ := hirr.exists_pos_eq_smul_of_mulVec_eq_smul hv_pos heig
      (fun i ↦ (hw_pos i).le) hw_ne hweig
    have hc_sq : c * c = 1 := by
      have : (c • v) ⬝ᵥ (c • v) = 1 := hwc ▸ hw1
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hv1] at this
      linarith
    have hc1 : c = 1 := by nlinarith
    rw [hwc, hc1, one_smul]

/-- The unique positive unit Perron eigenvector of `Q(G)` for a connected finite simple graph `G`.
-/
noncomputable def principalQVec (G : SimpleGraph V) (hG : G.Connected) : V → ℝ := by
  classical exact (existsUnique_pos_unit_QVec hG).choose

/-- Every entry of `principalQVec G hG` is strictly positive. -/
theorem principalQVec_pos {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    0 < principalQVec G hG v := by
  classical
  simpa only [principalQVec] using (existsUnique_pos_unit_QVec hG).choose_spec.1.1 v

/-- `principalQVec G hG` has Euclidean norm `1`. -/
theorem principalQVec_dotProduct_self {G : SimpleGraph V} (hG : G.Connected) :
    principalQVec G hG ⬝ᵥ principalQVec G hG = 1 := by
  classical
  simpa only [principalQVec] using (existsUnique_pos_unit_QVec hG).choose_spec.1.2.1

/-- `principalQVec G hG` satisfies the signless Laplacian eigenvalue equation. -/
theorem signlessLapMatrix_mulVec_principalQVec [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.signlessLapMatrix ℝ *ᵥ principalQVec G hG =
      G.signlessLapSpectralRadius • principalQVec G hG := by
  have hspec := (existsUnique_pos_unit_QVec (G := G) hG).choose_spec.1.2.2
  have heq : principalQVec G hG = (existsUnique_pos_unit_QVec (G := G) hG).choose := by
    refine (existsUnique_pos_unit_QVec (G := G) hG).unique ?_
      (existsUnique_pos_unit_QVec (G := G) hG).choose_spec.1
    refine ⟨principalQVec_pos hG, principalQVec_dotProduct_self hG, ?_⟩
    have h1 := (@existsUnique_pos_unit_QVec V _ (Classical.decEq V) G (Classical.decRel G.Adj) hG)
      |>.choose_spec.1.2.2
    have hmat : G.signlessLapMatrix ℝ =
        @SimpleGraph.signlessLapMatrix V G ℝ _ _ (Classical.decEq V) (Classical.decRel G.Adj) := by
      have hde : ‹DecidableEq V› = Classical.decEq V := Subsingleton.elim _ _
      have hdr : ‹DecidableRel G.Adj› = Classical.decRel G.Adj :=
        funext₂ fun _ _ ↦ Subsingleton.elim _ _
      cases hde; cases hdr; rfl
    rw [hmat, SimpleGraph.signlessLapSpectralRadius_congr _ (Classical.decRel G.Adj)]
    exact h1
  rw [heq]
  exact hspec

/-- Any positive eigenvector of `Q(G)` for a connected graph `G` is a positive scalar multiple of
`principalQVec G hG`. -/
theorem exists_pos_smul_principalQVec [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {w : V → ℝ} (hw : ∀ v, 0 < w v) {r : ℝ}
    (heig : G.signlessLapMatrix ℝ *ᵥ w = r • w) :
    ∃ c : ℝ, 0 < c ∧ w = c • principalQVec G hG := by
  have : Nonempty V := hG.nonempty
  have hnorm_pos : 0 < w ⬝ᵥ w := by
    obtain ⟨v₀⟩ := hG.nonempty
    refine lt_of_lt_of_le (mul_pos (hw v₀) (hw v₀)) ?_
    exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (hw i).le (hw i).le) (Finset.mem_univ v₀)
  let c := Real.sqrt (w ⬝ᵥ w)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hnorm_pos
  have hr_eq : r = G.signlessLapSpectralRadius := by
    rw [G.signlessLapSpectralRadius_def]
    exact (Matrix.realSpectralRadius_eq_of_mulVec_eq_smul G.signlessLapMatrix_nonneg hw heig).symm
  have hu : (c⁻¹ • w) = principalQVec G hG := by
    have h1 : (∀ v, 0 < (c⁻¹ • w) v) ∧ (c⁻¹ • w) ⬝ᵥ (c⁻¹ • w) = 1 ∧
        G.signlessLapMatrix ℝ *ᵥ (c⁻¹ • w) = G.signlessLapSpectralRadius • (c⁻¹ • w) := by
      refine ⟨fun v ↦ mul_pos (inv_pos.mpr hc_pos) (hw v), ?_, ?_⟩
      · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
          ← mul_inv, Real.mul_self_sqrt hnorm_pos.le, inv_mul_cancel₀ hnorm_pos.ne']
      · rw [Matrix.mulVec_smul, heig, hr_eq, smul_comm]
    have h2 : (∀ v, 0 < principalQVec G hG v) ∧
        principalQVec G hG ⬝ᵥ principalQVec G hG = 1 ∧
        G.signlessLapMatrix ℝ *ᵥ principalQVec G hG =
          G.signlessLapSpectralRadius • principalQVec G hG :=
      ⟨principalQVec_pos hG, principalQVec_dotProduct_self hG,
        signlessLapMatrix_mulVec_principalQVec hG⟩
    exact (existsUnique_pos_unit_QVec (G := G) hG).unique h1 h2
  refine ⟨c, hc_pos, ?_⟩
  rw [← hu, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]

/-- Maximum entry of a real vector on a nonempty finite type. -/
noncomputable def maxEntry [Nonempty V] (x : V → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x

/-- Minimum entry of a real vector on a nonempty finite type. -/
noncomputable def minEntry [Nonempty V] (x : V → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty x

/-- Every entry is at most `maxEntry x`. -/
theorem le_maxEntry [Nonempty V] (x : V → ℝ) (v : V) : x v ≤ maxEntry x :=
  Finset.le_sup' x (Finset.mem_univ v)

/-- `minEntry x` is at most every entry. -/
theorem minEntry_le [Nonempty V] (x : V → ℝ) (v : V) : minEntry x ≤ x v :=
  Finset.inf'_le x (Finset.mem_univ v)

/-- Some vertex attains `maxEntry x`. -/
theorem exists_eq_maxEntry [Nonempty V] (x : V → ℝ) : ∃ v : V, x v = maxEntry x := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  exact ⟨v, hv.symm⟩

/-- Some vertex attains `minEntry x`. -/
theorem exists_eq_minEntry [Nonempty V] (x : V → ℝ) : ∃ v : V, x v = minEntry x := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
  exact ⟨v, hv.symm⟩

/-- `maxEntry x ≤ c` if every entry is at most `c`. -/
theorem maxEntry_le [Nonempty V] {x : V → ℝ} {c : ℝ} (h : ∀ v, x v ≤ c) : maxEntry x ≤ c :=
  Finset.sup'_le _ _ fun v _ ↦ h v

/-- `c ≤ minEntry x` if `c` is at most every entry. -/
theorem le_minEntry [Nonempty V] {x : V → ℝ} {c : ℝ} (h : ∀ v, c ≤ x v) : c ≤ minEntry x :=
  Finset.le_inf' _ _ fun v _ ↦ h v

/-- `minEntry x ≤ maxEntry x`. -/
theorem minEntry_le_maxEntry [Nonempty V] (x : V → ℝ) : minEntry x ≤ maxEntry x := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact (minEntry_le x v).trans (le_maxEntry x v)

/-- Positive scaling of `maxEntry`. -/
theorem maxEntry_smul_pos [Nonempty V] {c : ℝ} (hc : 0 < c) (x : V → ℝ) :
    maxEntry (c • x) = c * maxEntry x := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun v _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (le_maxEntry x v) hc.le
  · obtain ⟨v, hv⟩ := exists_eq_maxEntry x
    rw [← hv]
    exact le_maxEntry (c • x) v

/-- Positive scaling of `minEntry`. -/
theorem minEntry_smul_pos [Nonempty V] {c : ℝ} (hc : 0 < c) (x : V → ℝ) :
    minEntry (c • x) = c * minEntry x := by
  apply le_antisymm
  · obtain ⟨v, hv⟩ := exists_eq_minEntry x
    rw [← hv]
    exact minEntry_le (c • x) v
  · refine Finset.le_inf' _ _ fun v _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (minEntry_le x v) hc.le

/-- The principal `Q`-eigenvector of a connected graph `G`, normalized so its maximum entry is `1`.
-/
noncomputable def normalizedQVec (G : SimpleGraph V) (hG : G.Connected) : V → ℝ :=
  have : Nonempty V := hG.nonempty
  (maxEntry (principalQVec G hG))⁻¹ • principalQVec G hG

/-- Entrywise formula for `normalizedQVec G hG`. -/
theorem normalizedQVec_apply {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    normalizedQVec G hG v =
      (@maxEntry V _ hG.nonempty (principalQVec G hG))⁻¹ * principalQVec G hG v := by
  rfl

/-- Every entry of `normalizedQVec G hG` is strictly positive. -/
theorem normalizedQVec_pos {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    0 < normalizedQVec G hG v := by
  have : Nonempty V := hG.nonempty
  have hmax : 0 < maxEntry (principalQVec G hG) :=
    lt_of_lt_of_le (principalQVec_pos hG v) (le_maxEntry _ v)
  exact mul_pos (inv_pos.mpr hmax) (principalQVec_pos hG v)

/-- Every entry of `normalizedQVec G hG` is at most `1`. -/
theorem normalizedQVec_le_one {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    normalizedQVec G hG v ≤ 1 := by
  have : Nonempty V := hG.nonempty
  have hmax : 0 < maxEntry (principalQVec G hG) :=
    lt_of_lt_of_le (principalQVec_pos hG v) (le_maxEntry _ v)
  change (maxEntry (principalQVec G hG))⁻¹ * principalQVec G hG v ≤ 1
  rw [inv_mul_le_iff₀ hmax, mul_one]
  exact le_maxEntry _ v

/-- The maximum entry of `normalizedQVec G hG` is `1`. -/
theorem maxEntry_normalizedQVec {G : SimpleGraph V} (hG : G.Connected) :
    @maxEntry V _ hG.nonempty (normalizedQVec G hG) = 1 := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v₀⟩ := hG.nonempty
  have hmax : 0 < maxEntry (principalQVec G hG) :=
    lt_of_lt_of_le (principalQVec_pos hG v₀) (le_maxEntry _ v₀)
  change maxEntry ((maxEntry (principalQVec G hG))⁻¹ • principalQVec G hG) = 1
  rw [maxEntry_smul_pos (inv_pos.mpr hmax), inv_mul_cancel₀ hmax.ne']

/-- `normalizedQVec G hG` satisfies the signless Laplacian eigenvalue equation. -/
theorem signlessLapMatrix_mulVec_normalizedQVec [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.signlessLapMatrix ℝ *ᵥ normalizedQVec G hG =
      G.signlessLapSpectralRadius • normalizedQVec G hG := by
  have : Nonempty V := hG.nonempty
  change G.signlessLapMatrix ℝ *ᵥ ((maxEntry (principalQVec G hG))⁻¹ • principalQVec G hG) =
    G.signlessLapSpectralRadius • ((maxEntry (principalQVec G hG))⁻¹ • principalQVec G hG)
  rw [Matrix.mulVec_smul, signlessLapMatrix_mulVec_principalQVec hG, smul_comm]

/-- Coordinatewise eigenvalue equation for `normalizedQVec G hG`:
`q_1(G) * x v = d_G(v) * x v + ∑ u ∈ N_G(v), x u`. -/
theorem normalizedQVec_eig_eq {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (v : V) :
    G.signlessLapSpectralRadius * normalizedQVec G hG v =
      (G.degree v : ℝ) * normalizedQVec G hG v +
        ∑ u ∈ G.neighborFinset v, normalizedQVec G hG u := by
  classical
  have h := congrFun (signlessLapMatrix_mulVec_normalizedQVec hG) v
  rw [G.signlessLapMatrix_mulVec_apply v (normalizedQVec G hG), Pi.smul_apply, smul_eq_mul] at h
  exact h.symm

/-- The principal ratio `γ(G) := x_max / x_min` of the signless Laplacian `Q(G)` of a connected
finite simple graph `G`. -/
noncomputable def principalRatio (G : SimpleGraph V) (hG : G.Connected) : ℝ :=
  have : Nonempty V := hG.nonempty
  maxEntry (principalQVec G hG) / minEntry (principalQVec G hG)

/-- `principalRatio G hG` is unchanged when computed from any positive eigenvector of `Q(G)`. -/
theorem principalRatio_eq_of_eigenvector [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {w : V → ℝ} (hw : ∀ v, 0 < w v) {r : ℝ}
    (heig : G.signlessLapMatrix ℝ *ᵥ w = r • w) :
    principalRatio G hG = @maxEntry V _ hG.nonempty w / @minEntry V _ hG.nonempty w := by
  have : Nonempty V := hG.nonempty
  obtain ⟨c, hc_pos, hwc⟩ := exists_pos_smul_principalQVec hG hw heig
  change principalRatio G hG = maxEntry w / minEntry w
  rw [hwc, maxEntry_smul_pos hc_pos, minEntry_smul_pos hc_pos,
    mul_div_mul_left _ _ hc_pos.ne']
  rfl

/-- `principalRatio G hG` equals `(minEntry (normalizedQVec G hG))⁻¹`. -/
theorem principalRatio_eq_inv_minEntry_normalizedQVec {G : SimpleGraph V} (hG : G.Connected) :
    principalRatio G hG = (@minEntry V _ hG.nonempty (normalizedQVec G hG))⁻¹ := by
  classical
  have : Nonempty V := hG.nonempty
  rw [principalRatio_eq_of_eigenvector hG (normalizedQVec_pos hG)
    (signlessLapMatrix_mulVec_normalizedQVec hG), maxEntry_normalizedQVec hG, one_div]

/-- For every vertex `v`, `principalRatio G hG ≥ (normalizedQVec G hG v)⁻¹`. -/
theorem inv_normalizedQVec_le_principalRatio {G : SimpleGraph V} (hG : G.Connected) (v : V) :
    (normalizedQVec G hG v)⁻¹ ≤ principalRatio G hG := by
  have : Nonempty V := hG.nonempty
  rw [principalRatio_eq_inv_minEntry_normalizedQVec hG]
  obtain ⟨u, hu⟩ := exists_eq_minEntry (normalizedQVec G hG)
  have hmin_pos : 0 < minEntry (normalizedQVec G hG) := hu ▸ normalizedQVec_pos hG u
  exact inv_anti₀ hmin_pos (minEntry_le _ v)

/-- `principalRatio G hG ≥ 1` for every connected graph `G`. -/
theorem principalRatio_ge_one {G : SimpleGraph V} (hG : G.Connected) :
    1 ≤ principalRatio G hG := by
  have : Nonempty V := hG.nonempty
  obtain ⟨u, hu⟩ := exists_eq_minEntry (principalQVec G hG)
  have hmin_pos : 0 < minEntry (principalQVec G hG) := hu ▸ principalQVec_pos hG u
  exact (one_le_div hmin_pos).mpr (minEntry_le_maxEntry _)

/-- `principalRatio G hG > 0`. -/
theorem principalRatio_pos {G : SimpleGraph V} (hG : G.Connected) :
    0 < principalRatio G hG :=
  lt_of_lt_of_le zero_lt_one (principalRatio_ge_one hG)

/-- `principalRatio G hG = 1` if and only if `G` is regular. -/
theorem principalRatio_eq_one_iff {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    principalRatio G hG = 1 ↔ ∃ d : ℕ, G.IsRegularOfDegree d := by
  classical
  have : Nonempty V := hG.nonempty
  constructor
  · intro h1
    rw [principalRatio_eq_inv_minEntry_normalizedQVec hG] at h1
    have hmin1 : minEntry (normalizedQVec G hG) = 1 := by
      have := congrArg Inv.inv h1
      simpa using this
    have hall1 : ∀ v : V, normalizedQVec G hG v = 1 := fun v ↦
      le_antisymm (normalizedQVec_le_one hG v) (hmin1 ▸ minEntry_le _ v)
    obtain ⟨v₀⟩ := hG.nonempty
    refine ⟨G.degree v₀, fun v ↦ ?_⟩
    have hv := normalizedQVec_eig_eq hG v
    have hv0 := normalizedQVec_eig_eq hG v₀
    simp only [hall1, mul_one, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
      nsmul_eq_mul] at hv hv0
    have hdeg_real : (G.degree v : ℝ) = (G.degree v₀ : ℝ) := by linarith
    exact_mod_cast hdeg_real
  · rintro ⟨d, hreg⟩
    have heig := hreg.signlessLapMatrix_mulVec_one ℝ
    rw [principalRatio_eq_of_eigenvector hG (fun _ ↦ zero_lt_one) heig]
    have hmax : maxEntry (fun _ : V ↦ (1 : ℝ)) = 1 := by
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun _ _ ↦ le_rfl
      · obtain ⟨v₀⟩ := hG.nonempty; exact le_maxEntry (fun _ : V ↦ (1 : ℝ)) v₀
    have hmin : minEntry (fun _ : V ↦ (1 : ℝ)) = 1 := by
      apply le_antisymm
      · obtain ⟨v₀⟩ := hG.nonempty; exact minEntry_le (fun _ : V ↦ (1 : ℝ)) v₀
      · exact Finset.le_inf' _ _ fun _ _ ↦ le_rfl
    change maxEntry (fun _ : V ↦ (1 : ℝ)) / minEntry (fun _ : V ↦ (1 : ℝ)) = 1
    rw [hmax, hmin, div_one]

/-- Isomorphic connected graphs have equal signless Laplacian principal ratios. -/
theorem Iso.principalRatio_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (e : G ≃g H) :
    principalRatio G hG = principalRatio H hH := by
  classical
  have : Nonempty V := hG.nonempty
  have : Nonempty W := hH.nonempty
  let x := principalQVec G hG
  let y : W → ℝ := fun w ↦ x (e.symm w)
  have hy_pos : ∀ w, 0 < y w := fun w ↦ principalQVec_pos hG (e.symm w)
  have hy_eig : H.signlessLapMatrix ℝ *ᵥ y = G.signlessLapSpectralRadius • y := by
    ext w
    rw [← e.reindex_signlessLapMatrix ℝ, Matrix.mulVec, dotProduct]
    have h1 : ∑ b : W, ((G.signlessLapMatrix ℝ).reindex e e) w b * y b =
        ∑ a : V, G.signlessLapMatrix ℝ (e.symm w) a * x a := by
      refine Fintype.sum_equiv e.toEquiv.symm _ _ fun b ↦ ?_
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, y]
      rfl
    rw [h1]
    have h2 := congrFun (signlessLapMatrix_mulVec_principalQVec hG) (e.symm w)
    simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, y] using h2
  rw [principalRatio_eq_of_eigenvector hH hy_pos hy_eig]
  have hmax : maxEntry x = maxEntry y := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun v _ ↦ ?_
      have : x v = y (e v) := by simp [y]
      rw [this]; exact le_maxEntry y (e v)
    · refine Finset.sup'_le _ _ fun w _ ↦ le_maxEntry x (e.symm w)
  have hmin : minEntry x = minEntry y := by
    apply le_antisymm
    · refine Finset.le_inf' _ _ fun w _ ↦ minEntry_le x (e.symm w)
    · refine Finset.le_inf' _ _ fun v _ ↦ ?_
      have : x v = y (e v) := by simp [y]
      rw [this]; exact minEntry_le y (e v)
  rw [principalRatio, hmax, hmin]

/-- Strict subgraph monotonicity of `signlessLapSpectralRadius`: if `G` is connected and `G < H`,
then `G.signlessLapSpectralRadius < H.signlessLapSpectralRadius`. -/
theorem signlessLapSpectralRadius_lt_of_lt {G H : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hG : G.Connected) (hGH : G < H) :
    G.signlessLapSpectralRadius < H.signlessLapSpectralRadius := by
  classical
  have hle : G ≤ H := hGH.le
  have hne : G ≠ H := hGH.ne
  have hex : ∃ u v : V, H.Adj u v ∧ ¬ G.Adj u v := by
    by_contra hall
    push Not at hall
    apply hne
    ext u v
    exact ⟨fun h ↦ hle h, fun h ↦ hall u v h⟩
  obtain ⟨u₀, v₀, hHuv, hGuv⟩ := hex
  let x := principalQVec G hG
  have hx1 : x ⬝ᵥ x = 1 := principalQVec_dotProduct_self hG
  have hxQ : x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) = G.signlessLapSpectralRadius := by
    rw [signlessLapMatrix_mulVec_principalQVec hG, dotProduct_smul, smul_eq_mul, hx1, mul_one]
  have hdiff : x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) < x ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ x) := by
    rw [G.dotProduct_signlessLapMatrix_mulVec, H.dotProduct_signlessLapMatrix_mulVec]
    refine div_lt_div_of_pos_right ?_ two_pos
    refine Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) ⟨u₀, Finset.mem_univ _, ?_⟩
    · split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (hle h1) h2
      · exact sq_nonneg _
      · exact le_rfl
    · refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨v₀, Finset.mem_univ _, ?_⟩
      · split_ifs with h1 h2 h2
        · exact le_rfl
        · exact absurd (hle h1) h2
        · exact sq_nonneg _
        · exact le_rfl
      · simp only [hGuv, hHuv, ↓reduceIte]
        exact sq_pos_of_pos (add_pos (principalQVec_pos hG u₀) (principalQVec_pos hG v₀))
  have hray := H.signlessLapSpectralRadius_dotProduct_mulVec_le x
  rw [hx1, mul_one] at hray
  linarith

/-- Adding a single non-edge `{u, v}` to `G` increases `x ⬝ᵥ (Q(G) *ᵥ x)` by `(x u + x v) ^ 2`.
-/
theorem dotProduct_signlessLapMatrix_sup_edge [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    [DecidableRel (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj] (x : V → ℝ) :
    x ⬝ᵥ ((G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).signlessLapMatrix ℝ *ᵥ x) -
      x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) = (x u + x v) ^ 2 := by
  let G' := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  rw [G'.dotProduct_signlessLapMatrix_mulVec, G.dotProduct_signlessLapMatrix_mulVec, ← sub_div]
  have hsum :
      (∑ i : V, ∑ j : V, if G'.Adj i j then (x i + x j) ^ 2 else 0) -
        (∑ i : V, ∑ j : V, if G.Adj i j then (x i + x j) ^ 2 else 0) =
        2 * (x u + x v) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    have hinner : ∀ i : V,
        (∑ j : V, if G'.Adj i j then (x i + x j) ^ 2 else 0) -
          (∑ j : V, if G.Adj i j then (x i + x j) ^ 2 else 0) =
          (if i = u then (x u + x v) ^ 2 else 0) + (if i = v then (x v + x u) ^ 2 else 0) := by
      intro i
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j : V,
          (if G'.Adj i j then (x i + x j) ^ 2 else 0) -
            (if G.Adj i j then (x i + x j) ^ 2 else 0) =
            if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then (x i + x j) ^ 2 else 0 := by
        intro j
        have hG' : G'.Adj i j ↔ G.Adj i j ∨ ((i = u ∧ j = v) ∨ (i = v ∧ j = u)) := by
          simp only [G', SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
            Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
          constructor
          · rintro (h | ⟨h | h, -⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact Or.inl h
            · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
            · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩
        by_cases h1 : (i = u ∧ j = v) ∨ (i = v ∧ j = u)
        · have hng : ¬ G.Adj i j := by
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnadj
            · exact fun h ↦ hnadj h.symm
          have hg' : G'.Adj i j := hG'.mpr (Or.inr h1)
          simp [hg', hng, h1]
        · have hiff : G'.Adj i j ↔ G.Adj i j := by simpa [h1] using hG'
          by_cases hg : G.Adj i j
          · simp [h1, hg, hiff.mpr hg]
          · simp [h1, hg, mt hiff.mp hg]
      simp_rw [hterm]
      by_cases hiu : i = u
      · subst hiu
        simp only [↓reduceIte, huv, add_zero]
        rw [Finset.sum_eq_single v]
        · simp
        · intro j _ hjv; simp [hjv]
        · intro hv; exact absurd (Finset.mem_univ v) hv
      · by_cases hiv : i = v
        · subst hiv
          simp only [hiu, ↓reduceIte, zero_add]
          rw [Finset.sum_eq_single u]
          · simp
          · intro j _ hju; simp [hju]
          · intro hu; exact absurd (Finset.mem_univ u) hu
        · simp only [hiu, hiv, ↓reduceIte, add_zero]
          exact Finset.sum_eq_zero fun j _ ↦ by
            split_ifs with h
            · tauto
            · rfl
    simp_rw [hinner]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [hsum]
  ring

/-- For any subgraph `H ≤ G`, the difference of signless Laplacian quadratic forms equals half the
sum of `(x i + x j) ^ 2` over all ordered edges `(i, j)` in `G \ H`. -/
theorem dotProduct_signlessLapMatrix_sub_of_le [DecidableEq V] {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G) (x : V → ℝ) :
    x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) - x ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ x) =
      (∑ i : V, ∑ j : V, if G.Adj i j ∧ ¬ H.Adj i j then (x i + x j) ^ 2 else 0) / 2 := by
  rw [G.dotProduct_signlessLapMatrix_mulVec, H.dotProduct_signlessLapMatrix_mulVec, ← sub_div]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hH : H.Adj i j
  · have hG : G.Adj i j := hHG hH
    simp [hH, hG]
  · by_cases hG : G.Adj i j <;> simp [hH, hG]

end PerronFrobenius

/-! ### 2. Kite (Lollipop) Graphs -/

section KiteGraph

/-- The kite (lollipop) graph `P_r · K_s` on `r + s - 1` vertices, obtained by identifying the
last vertex `r - 1` of the path `0 - 1 - ... - (r - 1)` with a vertex of the clique
`{r - 1, r, ..., r + s - 2}`. -/
def kiteGraph (r s : ℕ) : SimpleGraph (Fin (r + s - 1)) where
  Adj u v := u ≠ v ∧
    ((u.val < r ∧ v.val < r ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
      (r - 1 ≤ u.val ∧ r - 1 ≤ v.val))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hne, ⟨hu, hv, h1 | h2⟩ | ⟨hu, hv⟩⟩
    · exact ⟨hne.symm, Or.inl ⟨hv, hu, Or.inr h1⟩⟩
    · exact ⟨hne.symm, Or.inl ⟨hv, hu, Or.inl h2⟩⟩
    · exact ⟨hne.symm, Or.inr ⟨hv, hu⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `kiteGraph r s`. -/
scoped instance instDecidableRelKiteGraphAdj (r s : ℕ) : DecidableRel (kiteGraph r s).Adj :=
  fun u v ↦
    inferInstanceAs (Decidable (u ≠ v ∧
      ((u.val < r ∧ v.val < r ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
        (r - 1 ≤ u.val ∧ r - 1 ≤ v.val))))

/-- Adjacency characterization for `kiteGraph r s`. -/
@[simp]
theorem kiteGraph_adj {r s : ℕ} {u v : Fin (r + s - 1)} :
    (kiteGraph r s).Adj u v ↔
      u ≠ v ∧ ((u.val < r ∧ v.val < r ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
        (r - 1 ≤ u.val ∧ r - 1 ≤ v.val)) := by
  rfl

/-- A graph `G` is a kite graph if it is isomorphic to `kiteGraph r s` for some `r ≥ 1`, `s ≥ 1`.
-/
def IsKiteGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ r s : ℕ, 1 ≤ r ∧ 1 ≤ s ∧ Nonempty (G ≃g kiteGraph r s)

/-- Definitional characterization of `IsKiteGraph`. -/
theorem isKiteGraph_iff {V : Type*} (G : SimpleGraph V) :
    IsKiteGraph G ↔ ∃ r s : ℕ, 1 ≤ r ∧ 1 ≤ s ∧ Nonempty (G ≃g kiteGraph r s) := by
  rfl

private lemma card_fin_filter_ge (n a : ℕ) :
    (Finset.univ.filter fun v : Fin n ↦ a ≤ v.val).card = n - a := by
  have hbij : (Finset.univ.filter fun v : Fin n ↦ a ≤ v.val).card = (Finset.Ico a n).card := by
    refine Finset.card_bij (fun v _ ↦ v.val) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_Ico.mpr ⟨hv, v.isLt⟩
    · intro b hb
      rw [Finset.mem_Ico] at hb
      exact ⟨⟨b, hb.2⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hb.1,
        rfl⟩
  rw [hbij, Nat.card_Ico]

/-- `kiteGraph r s` is connected whenever `1 ≤ r` and `1 ≤ s`. -/
theorem kiteGraph_connected {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    (kiteGraph r s).Connected := by
  have hattach_lt : r - 1 < r + s - 1 := by omega
  let a : Fin (r + s - 1) := ⟨r - 1, hattach_lt⟩
  have : Nonempty (Fin (r + s - 1)) := ⟨a⟩
  have hreach_a : ∀ u : Fin (r + s - 1), (kiteGraph r s).Reachable u a := by
    intro u
    by_cases hu : r - 1 ≤ u.val
    · by_cases heq : u = a
      · rw [heq]
      · exact SimpleGraph.Adj.reachable ⟨heq, Or.inr ⟨hu, le_rfl⟩⟩
    · suffices ∀ m : ℕ, (hm : m ≤ r - 1) →
          (kiteGraph r s).Reachable ⟨r - 1 - m, by omega⟩ a by
        have h1 := this (r - 1 - u.val) (Nat.sub_le _ _)
        have h2 : (⟨r - 1 - (r - 1 - u.val), by omega⟩ : Fin (r + s - 1)) = u := by
          ext; dsimp; omega
        rwa [h2] at h1
      intro m
      induction m with
      | zero =>
          intro _
          have : (⟨r - 1 - 0, by omega⟩ : Fin (r + s - 1)) = a := by ext; simp [a]
          rw [this]
      | succ m ih =>
          intro hm
          let x : Fin (r + s - 1) := ⟨r - 1 - (m + 1), by omega⟩
          let y : Fin (r + s - 1) := ⟨r - 1 - m, by omega⟩
          have hadj : (kiteGraph r s).Adj x y := by
            refine ⟨?_, Or.inl ⟨by dsimp [x]; omega, by dsimp [y]; omega,
              Or.inl (by dsimp [x, y]; omega)⟩⟩
            intro h
            have := congrArg Fin.val h
            dsimp [x, y] at this
            omega
          exact hadj.reachable.trans (ih (by omega))
  exact ⟨fun u v ↦ (hreach_a u).trans (hreach_a v).symm⟩

/-- Degree of the endpoint `0` in `kiteGraph r s` for `2 ≤ r`, `1 ≤ s`: it has degree `1`. -/
theorem kiteGraph_degree_zero {r s : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s) :
    (kiteGraph r s).degree ⟨0, by omega⟩ = 1 := by
  have hnb : (kiteGraph r s).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, kiteGraph_adj, ne_eq,
      Fin.ext_iff]
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

/-- Degree of an internal path vertex `i` (`0 < i < r - 1`) in `kiteGraph r s`: it has degree `2`.
-/
theorem kiteGraph_degree_internal {r s : ℕ} (hs : 1 ≤ s) {i : ℕ} (hi0 : 0 < i) (hir : i + 1 < r) :
    (kiteGraph r s).degree ⟨i, by omega⟩ = 2 := by
  have hnb : (kiteGraph r s).neighborFinset ⟨i, by omega⟩ =
      {⟨i - 1, by omega⟩, ⟨i + 1, by omega⟩} := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
      kiteGraph_adj, ne_eq, Fin.ext_iff]
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_pair]
  intro h
  have := congrArg Fin.val h
  dsimp at this
  omega

/-- Degree of the attachment vertex `r - 1` in `kiteGraph r s` for `2 ≤ r`, `1 ≤ s`: degree `s`.
-/
theorem kiteGraph_degree_attach {r s : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s) :
    (kiteGraph r s).degree ⟨r - 1, by omega⟩ = s := by
  have hnb : (kiteGraph r s).neighborFinset ⟨r - 1, by omega⟩ =
      (Finset.univ.filter fun v : Fin (r + s - 1) ↦ r - 2 ≤ v.val).erase ⟨r - 1, by omega⟩ := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, true_and, kiteGraph_adj, ne_eq, Fin.ext_iff]
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
    Finset.card_erase_of_mem (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega),
    card_fin_filter_ge]
  omega

/-- Degree of a non-attachment clique vertex `i` (`r ≤ i`) in `kiteGraph r s`: degree `s - 1`. -/
theorem kiteGraph_degree_clique {r s : ℕ} (hr : 1 ≤ r) {i : ℕ} (hir : r ≤ i)
    (hilt : i < r + s - 1) :
    (kiteGraph r s).degree ⟨i, hilt⟩ = s - 1 := by
  have hnb : (kiteGraph r s).neighborFinset ⟨i, hilt⟩ =
      (Finset.univ.filter fun v : Fin (r + s - 1) ↦ r - 1 ≤ v.val).erase ⟨i, hilt⟩ := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_univ, true_and, kiteGraph_adj, ne_eq, Fin.ext_iff]
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
    Finset.card_erase_of_mem (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega),
    card_fin_filter_ge]
  omega

/-- For `2 ≤ r` and `2 ≤ s`, the signless Laplacian spectral radius of `kiteGraph r s` strictly
exceeds `2 * (s - 1)` (the spectral radius of the clique `K_s`). -/
theorem kiteGraph_signlessLapSpectralRadius_gt {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    2 * ((s : ℝ) - 1) < (kiteGraph r s).signlessLapSpectralRadius := by
  let H := kiteGraph r s
  let c : Fin (r + s - 1) → ℝ := fun v ↦ if r - 1 ≤ v.val then 1 else 0
  have hcard_s : (Finset.univ.filter fun v : Fin (r + s - 1) ↦ r - 1 ≤ v.val).card = s := by
    rw [card_fin_filter_ge]; omega
  have hdot : c ⬝ᵥ c = (s : ℝ) := by
    have hterm : ∀ v : Fin (r + s - 1), c v * c v = if r - 1 ≤ v.val then (1 : ℝ) else 0 := by
      intro v
      dsimp only [c]
      split_ifs <;> norm_num
    simp only [dotProduct, hterm, Finset.sum_boole, hcard_s]
  have hQc : c ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ c) = 2 * (s : ℝ) * ((s : ℝ) - 1) + 1 := by
    have hmul : ∀ v : Fin (r + s - 1),
        c v * (H.signlessLapMatrix ℝ *ᵥ c) v =
          (if r - 1 ≤ v.val then 2 * ((s : ℝ) - 1) else 0) +
            (if v = ⟨r - 1, by omega⟩ then (1 : ℝ) else 0) := by
      intro v
      by_cases hv : r - 1 ≤ v.val
      · have hcv : c v = 1 := by simp only [c, hv, ↓reduceIte]
        rw [hcv, one_mul, H.signlessLapMatrix_mulVec_apply, hcv, mul_one]
        by_cases hva : v.val = r - 1
        · have hv_eq : v = ⟨r - 1, by omega⟩ := Fin.ext hva
          have hdeg : H.degree v = s := hv_eq ▸ kiteGraph_degree_attach hr (by omega)
          have hsum_nb : ∑ u ∈ H.neighborFinset v, c u = (s : ℝ) - 1 := by
            rw [hv_eq]
            have hfilt : (H.neighborFinset ⟨r - 1, by omega⟩).filter
                (fun u : Fin (r + s - 1) ↦ r - 1 ≤ u.val) =
                Finset.univ.filter (fun u : Fin (r + s - 1) ↦ r ≤ u.val) := by
              ext u
              simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_univ,
                true_and, H, kiteGraph_adj, ne_eq, Fin.ext_iff]
              omega
            have hterm : ∀ u ∈ H.neighborFinset ⟨r - 1, by omega⟩,
                c u = if r - 1 ≤ u.val then (1 : ℝ) else 0 := fun _ _ ↦ rfl
            rw [Finset.sum_congr rfl hterm, Finset.sum_boole, hfilt,
              card_fin_filter_ge, show r + s - 1 - r = s - 1 by omega,
              Nat.cast_sub (by omega), Nat.cast_one]
          rw [hdeg, hsum_nb]
          simp only [hv_eq, le_refl, ↓reduceIte]
          ring
        · have hvr : r ≤ v.val := by omega
          have hv_ne : v ≠ ⟨r - 1, by omega⟩ := fun h ↦ hva (congrArg Fin.val h)
          have hdeg : H.degree v = s - 1 := kiteGraph_degree_clique (by omega) hvr v.isLt
          have hsum_nb : ∑ u ∈ H.neighborFinset v, c u = (s : ℝ) - 1 := by
            have hall : ∀ u ∈ H.neighborFinset v, c u = 1 := by
              intro u hu
              simp only [SimpleGraph.mem_neighborFinset, H, kiteGraph_adj] at hu
              have hu_ge : r - 1 ≤ u.val := by omega
              simp only [c, hu_ge, ↓reduceIte]
            rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, mul_one,
              SimpleGraph.card_neighborFinset_eq_degree, hdeg, Nat.cast_sub (by omega),
              Nat.cast_one]
          rw [hdeg, hsum_nb, Nat.cast_sub (by omega), Nat.cast_one]
          simp only [hv, hv_ne, ↓reduceIte, add_zero]
          ring
      · have hcv : c v = 0 := by simp only [c, hv, ↓reduceIte]
        have hv_ne : v ≠ ⟨r - 1, by omega⟩ := fun h ↦ hv (by rw [h])
        simp only [hcv, zero_mul, hv, hv_ne, ↓reduceIte, add_zero]
    simp only [dotProduct, hmul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, hcard_s]
    ring
  have hray := H.signlessLapSpectralRadius_dotProduct_mulVec_le c
  rw [hQc, hdot] at hray
  have : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  nlinarith

end KiteGraph

/-! ### 3. Shortest Paths, Pendant Paths, Extremality, and Recurrence Sequences -/

section PathsAndSequences

variable {V : Type*}

/-- `v : Fin k → V` is a shortest path in `G` (of length `k - 1` between `v 0` and `v (k - 1)`):
it is injective, consecutive vertices are adjacent, and every walk from `v 0` to `v (k - 1)` has
length at least `k - 1`. -/
def IsShortestPath (G : SimpleGraph V) {k : ℕ} (v : Fin k → V) : Prop :=
  Function.Injective v ∧
  (∀ (i : ℕ) (hi : i + 1 < k), G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩)) ∧
  (∀ (hk : 0 < k) (p : G.Walk (v ⟨0, hk⟩) (v ⟨k - 1, by omega⟩)), k - 1 ≤ p.length)

/-- Definitional unfolding of `IsShortestPath`. -/
theorem isShortestPath_def (G : SimpleGraph V) {k : ℕ} (v : Fin k → V) :
    IsShortestPath G v ↔
      Function.Injective v ∧
      (∀ (i : ℕ) (hi : i + 1 < k), G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩)) ∧
      (∀ (hk : 0 < k) (p : G.Walk (v ⟨0, hk⟩) (v ⟨k - 1, by omega⟩)), k - 1 ≤ p.length) := by
  rfl

/-- Prefix walk along a path `v : Fin k → V` from index `0` to index `i`. -/
def pathWalkPrefix {G : SimpleGraph V} {k : ℕ} {v : Fin k → V}
    (hadj : ∀ (i : ℕ) (hi : i + 1 < k), G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩)) :
    ∀ (i : ℕ) (hi : i < k), G.Walk (v ⟨0, by omega⟩) (v ⟨i, hi⟩)
  | 0, _ => .nil
  | i + 1, hi => (pathWalkPrefix hadj i (by omega)).append (.cons (hadj i hi) .nil)

/-- Length of `pathWalkPrefix` equals `i`. -/
theorem pathWalkPrefix_length {G : SimpleGraph V} {k : ℕ} {v : Fin k → V}
    (hadj : ∀ (i : ℕ) (hi : i + 1 < k), G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩))
    (i : ℕ) (hi : i < k) :
    (pathWalkPrefix hadj i hi).length = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      simp only [pathWalkPrefix, Walk.length_append, Walk.length_cons, Walk.length_nil]
      rw [ih (by omega)]

/-- Suffix walk along a path `v : Fin k → V` from index `i` to index `k - 1`. -/
def pathWalkSuffix {G : SimpleGraph V} {k : ℕ} {v : Fin k → V}
    (hadj : ∀ (i : ℕ) (hi : i + 1 < k), G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩))
    (i : ℕ) (hi : i < k) : G.Walk (v ⟨i, hi⟩) (v ⟨k - 1, by omega⟩) :=
  if h : i + 1 < k then
    .cons (hadj i h) (pathWalkSuffix hadj (i + 1) h)
  else
    Walk.copy .nil (by congr 1; ext; dsimp; omega) rfl
termination_by k - i

/-- Length of `pathWalkSuffix` equals `k - 1 - i`. -/
theorem pathWalkSuffix_length {G : SimpleGraph V} {k : ℕ} {v : Fin k → V}
    (hadj : ∀ (i : ℕ) (hi : i + 1 < k), G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩))
    (i : ℕ) (hi : i < k) :
    (pathWalkSuffix hadj i hi).length = k - 1 - i := by
  unfold pathWalkSuffix
  split_ifs with h
  · rw [Walk.length_cons, pathWalkSuffix_length hadj (i + 1) h]
    omega
  · rw [Walk.length_copy, Walk.length_nil]
    omega
termination_by k - i

/-- Non-consecutive vertices on a shortest path are not adjacent. -/
theorem IsShortestPath.not_adj_of_add_two_le {G : SimpleGraph V} {k : ℕ} {v : Fin k → V}
    (hv : IsShortestPath G v) {i j : ℕ} (hij : i + 2 ≤ j) (hj : j < k) :
    ¬ G.Adj (v ⟨i, by omega⟩) (v ⟨j, hj⟩) := by
  intro hadj
  have hk : 0 < k := by omega
  let w₁ := pathWalkPrefix hv.2.1 i (by omega)
  let w₂ := Walk.cons hadj (pathWalkSuffix hv.2.1 j hj)
  have hlen := hv.2.2 hk (w₁.append w₂)
  rw [Walk.length_append, pathWalkPrefix_length, Walk.length_cons, pathWalkSuffix_length] at hlen
  omega

/-- If `w` is adjacent to `v (k - 1)` on a shortest path, then `w` is not adjacent to `v i` for
any `i + 3 < k`. -/
theorem IsShortestPath.not_adj_of_adj_last {G : SimpleGraph V} {k : ℕ} {v : Fin k → V}
    (hv : IsShortestPath G v) {w : V} {i : ℕ} (hi : i + 3 < k)
    (hw_last : G.Adj w (v ⟨k - 1, by omega⟩)) :
    ¬ G.Adj (v ⟨i, by omega⟩) w := by
  intro hadj
  have hk : 0 < k := by omega
  let p := (pathWalkPrefix hv.2.1 i (by omega)).append (.cons hadj (.cons hw_last .nil))
  have hlen := hv.2.2 hk p
  rw [Walk.length_append, pathWalkPrefix_length, Walk.length_cons, Walk.length_cons,
    Walk.length_nil] at hlen
  omega

/-- Every connected graph contains a shortest path between any two vertices `u` and `w`. -/
theorem exists_isShortestPath {G : SimpleGraph V} (hG : G.Connected) (u w : V) :
    ∃ (k : ℕ) (hk : 0 < k) (v : Fin k → V),
      IsShortestPath G v ∧ v ⟨0, hk⟩ = u ∧ v ⟨k - 1, by omega⟩ = w := by
  classical
  obtain ⟨p₀, hp₀⟩ := (hG u w).exists_walk_length_eq_dist
  let p : G.Walk u w := p₀.bypass
  have hp_len : p.length = G.dist u w :=
    le_antisymm (p₀.length_bypass_le_length.trans hp₀.le) (G.dist_le p)
  have hp_path : p.IsPath := p₀.bypass_isPath
  let k := p.length + 1
  have hk : 0 < k := Nat.succ_pos _
  let v : Fin k → V := fun i ↦ p.getVert i.val
  have hv0 : v ⟨0, hk⟩ = u := p.getVert_zero
  have hvlast : v ⟨k - 1, by omega⟩ = w := by
    change p.getVert p.length = w
    exact p.getVert_length
  have hadj : ∀ (i : ℕ) (hi : i + 1 < k), G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩) := by
    intro i hi
    change G.Adj (p.getVert i) (p.getVert (i + 1))
    exact p.adj_getVert_succ (by omega)
  have hmin : ∀ (hk' : 0 < k) (q : G.Walk (v ⟨0, hk'⟩) (v ⟨k - 1, by omega⟩)), k - 1 ≤ q.length :=
    by
    intro hk' q
    let q' : G.Walk u w := q.copy hv0 hvlast
    have hlen_eq : q'.length = q.length := q.length_copy hv0 hvlast
    rw [← hlen_eq, show k - 1 = p.length from rfl, hp_len]
    exact G.dist_le q'
  have hinj : Function.Injective v := by
    intro i j hij
    have hnodup := hp_path.support_nodup
    have hlen_supp : p.support.length = p.length + 1 := Walk.length_support p
    have hi_le : i.val ≤ p.length := by omega
    have hj_le : j.val ≤ p.length := by omega
    have hget_i : p.support[i.val]'(by omega) = v i := (p.getVert_eq_support_getElem hi_le).symm
    have hget_j : p.support[j.val]'(by omega) = v j := (p.getVert_eq_support_getElem hj_le).symm
    have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (hget_i.trans (hij.trans hget_j.symm))
    exact Fin.ext hidx
  exact ⟨k, hk, v, ⟨hinj, hadj, hmin⟩, hv0, hvlast⟩

/-- `v : Fin j → V` forms a pendant path in `G` starting at the degree-1 vertex `v 0` (when
`j ≥ 2`): it is injective, consecutive vertices are adjacent, `G.degree (v 0) = 1` (for `j ≥ 2`),
and `G.degree (v i) = 2` for every internal vertex `0 < i < j - 1`. -/
def IsPendantPath [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {j : ℕ}
    (v : Fin j → V) : Prop :=
  Function.Injective v ∧
  (∀ (i : ℕ) (hi : i + 1 < j), G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩)) ∧
  (∀ (hj : 2 ≤ j), G.degree (v ⟨0, by omega⟩) = 1) ∧
  (∀ (i : ℕ) (_hi0 : 0 < i) (hij : i + 1 < j), G.degree (v ⟨i, by omega⟩) = 2)

/-- Definitional unfolding of `IsPendantPath`. -/
theorem isPendantPath_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {j : ℕ}
    (v : Fin j → V) :
    IsPendantPath G v ↔
      Function.Injective v ∧
      (∀ (i : ℕ) (hi : i + 1 < j), G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, hi⟩)) ∧
      (∀ (hj : 2 ≤ j), G.degree (v ⟨0, by omega⟩) = 1) ∧
      (∀ (i : ℕ) (_hi0 : 0 < i) (hij : i + 1 < j), G.degree (v ⟨i, by omega⟩) = 2) := by
  rfl

/-- `G` maximizes the signless Laplacian principal ratio among all connected graphs on `V`. -/
def IsMaxPrincipalRatio [Fintype V] (G : SimpleGraph V) (hG : G.Connected) : Prop :=
  ∀ (H : SimpleGraph V) (hH : H.Connected), principalRatio H hH ≤ principalRatio G hG

/-- Definitional unfolding of `IsMaxPrincipalRatio`. -/
theorem isMaxPrincipalRatio_def [Fintype V] (G : SimpleGraph V) (hG : G.Connected) :
    IsMaxPrincipalRatio G hG ↔
      ∀ (H : SimpleGraph V) (hH : H.Connected), principalRatio H hH ≤ principalRatio G hG := by
  rfl

/-- The spectral parameter `σ(q) = (q - 2 + √(q² - 4q)) / 2` defined for `q > 4`. -/
noncomputable def sigma (q : ℝ) : ℝ :=
  (q - 2 + Real.sqrt (q ^ 2 - 4 * q)) / 2

/-- Definitional unfolding of `sigma`. -/
theorem sigma_def (q : ℝ) : sigma q = (q - 2 + Real.sqrt (q ^ 2 - 4 * q)) / 2 := by
  rfl

/-- The Chebyshev-like sequence
`U_i(q) = (σ(q)^(i+1) - σ(q)^(-(i+1)) + σ(q)^i - σ(q)^(-i)) / (σ(q) - σ(q)⁻¹)`. -/
noncomputable def USeq (q : ℝ) (i : ℕ) : ℝ :=
  (sigma q ^ (i + 1) - (sigma q)⁻¹ ^ (i + 1) + sigma q ^ i - (sigma q)⁻¹ ^ i) /
    (sigma q - (sigma q)⁻¹)

/-- Definitional unfolding of `USeq`. -/
theorem USeq_def (q : ℝ) (i : ℕ) :
    USeq q i =
      (sigma q ^ (i + 1) - (sigma q)⁻¹ ^ (i + 1) + sigma q ^ i - (sigma q)⁻¹ ^ i) /
        (sigma q - (sigma q)⁻¹) := by
  rfl

end PathsAndSequences

end Papers.arxiv_2204_04650
