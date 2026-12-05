/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Morozov, Matvey Smirnov, Nikolai
   Zamarashkin, "On the optimal rank-1 approximation of matrices in the Chebyshev norm",
   arXiv:2212.01438, https://arxiv.org/abs/2212.01438, DOI:
   https://doi.org/10.1016/j.laa.2023.09.007. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01438.Alternance
public import Papers.arxiv_2212_01438.SignComponents

/-!
# Orthant Energy Invariance, Global Rank-1 Chebyshev Approximation, and Iterate Convergence

This module establishes the local optimality of two-dimensional alternances, limit-point sign
stabilization, orthant invariance of the limiting energy $E(A, v)$, the global rank-1 Chebyshev
distance formula over loop sign vertices, antipodal-half reduction, starting-point independence on
rank-1 components of $\mathrm{PC}_{m,n}$, boundedness of alternating minimization sequences from
two-dimensional alternances, and iterate convergence on $\mathrm{PC}_{2,2}$ and on the identity
matrix (`Convergence.tex`, lines 1–211;
`introduction.tex`, line 16; and
`related.tex`, lines 33–38).

## Main declarations

* `Matrix.isLocalMin_norm_sub_vecMulVec_of_hasTwoDimAlternance`,
  `Matrix.chebyshevSign_eq_stabilizedSign_of_tendsto_subseq`,
  `Matrix.chebyshevSign_eq_stabilizedSign_of_mapClusterPt`,
  `Matrix.toSignVec_eq_stabilizedSign_of_mapClusterPt`,
  `Matrix.isLoopVertex_toSignVec_of_mapClusterPt`:
  local optimality of two-dimensional alternance pairs and sign stabilization of cluster points.
* `Matrix.altMinEnergy_eq_of_chebyshevSign_eq`, `Matrix.altMinEnergy_eq_of_toSignVec_eq`,
  `Matrix.altMinEnergy_eq_altMinEnergy_stabilizedSign`:
  orthant invariance of the limiting energy $E(A, v)$ and reduction to terminal sign vectors.
* `Matrix.loopSignSet`, `Matrix.card_loopSignSet`,
  `Matrix.sInf_norm_sub_vecMulVec_eq_inf'_loopSignSet`,
  `Matrix.sInf_norm_sub_vecMulVec_eq_sInf_loopSignSet`,
  `Matrix.exists_tendsto_subseq_vecMulVec_altMin`,
  `Matrix.exists_chebyshevVec_norm_sub_vecMulVec_eq_sInf`:
  loop vertices $L$ of $G_A$, global rank-1 Chebyshev distance formula $\min_{t \in L} E(A, t)$,
  rank-1 iterate compactness, and global minimum attainment at a Chebyshev alternance pair.
* `Matrix.sInf_norm_sub_vecMulVec_eq_inf'_of_antipodal_cover`,
  `Matrix.exists_antipodal_half_loopSignSet`,
  `Matrix.sInf_norm_sub_vecMulVec_eq_altMinEnergy_of_rank_one_component`,
  `Matrix.isBounded_range_altMinU_and_altMinV_of_hasTwoDimAlternance`,
  `Matrix.altMinU_and_altMinV_eq_of_ge_two_fin_two`, `Matrix.exists_tendsto_altMin_fin_two`,
  `Matrix.preservesChebyshev_one`, `Matrix.exists_tendsto_altMin_one`:
  antipodal-half reduction, starting-point independence on rank-1 components of $\mathrm{PC}_{m,n}$,
  boundedness from a two-dimensional alternance, and iterate convergence on $\mathrm{PC}_{2,2}$ and
  on the $n \times n$ identity matrix.

## Source correspondence

* Local optimality and limit-point sign stabilization (`related.tex:33–38`, `Convergence.tex:144`):
  `Matrix.isLocalMin_norm_sub_vecMulVec_of_hasTwoDimAlternance`,
  `Matrix.chebyshevSign_eq_stabilizedSign_of_tendsto_subseq`,
  `Matrix.chebyshevSign_eq_stabilizedSign_of_mapClusterPt`,
  `Matrix.toSignVec_eq_stabilizedSign_of_mapClusterPt`,
  `Matrix.isLoopVertex_toSignVec_of_mapClusterPt`.
*  (`Convergence.tex:2–5`, `139–153`):
  `Matrix.altMinEnergy_eq_of_chebyshevSign_eq`, `Matrix.altMinEnergy_eq_of_toSignVec_eq`,
  `Matrix.altMinEnergy_eq_altMinEnergy_stabilizedSign`.
*  and rank-1 iterate compactness (`Convergence.tex:157–190`,
  `introduction.tex:16`):
  `Matrix.loopSignSet`, `Matrix.card_loopSignSet`,
  `Matrix.sInf_norm_sub_vecMulVec_eq_sInf_chebyshevVecSet`,
  `Matrix.sInf_norm_sub_vecMulVec_eq_sInf_altMinEnergy`,
  `Matrix.sInf_altMinEnergy_chebyshevVecSet_eq_inf'_signVec`,
  `Matrix.sInf_norm_sub_vecMulVec_eq_inf'_loopSignSet`,
  `Matrix.sInf_norm_sub_vecMulVec_eq_sInf_loopSignSet`,
  `Matrix.exists_tendsto_subseq_vecMulVec_altMin`,
  `Matrix.exists_chebyshevVec_norm_sub_vecMulVec_eq_sInf`.
* Antipodal reduction, rank-1 components, bounded iterates, and special-case iterate convergence
  (`Convergence.tex:193–203`, `209`):
  `Matrix.sInf_norm_sub_vecMulVec_eq_inf'_of_antipodal_cover`,
  `Matrix.exists_antipodal_half_loopSignSet`,
  `Matrix.sInf_norm_sub_vecMulVec_eq_altMinEnergy_of_rank_one_component`,
  `Matrix.isBounded_range_altMinU_and_altMinV_of_hasTwoDimAlternance`,
  `Matrix.altMinU_and_altMinV_eq_of_ge_two_fin_two`,
  `Matrix.exists_tendsto_altMin_fin_two`,
  `Matrix.preservesChebyshev_one`,
  `Matrix.exists_tendsto_altMin_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_01438

open _root_.Matrix _root_.Digraph
open scoped _root_.Matrix _root_.Matrix.Norms.Elementwise

namespace Matrix

open _root_.Papers.arxiv_2212_01438.Digraph

/-! ### Part 1: Local minimum property and limit-point sign stabilization -/

section LocalMinAndSign

variable {m n : ℕ}

private lemma eventually_isChebyshevVec_and_chebyshevSign_eq {k : ℕ} {u : Fin k → ℝ}
    (hu : IsChebyshevVec u) :
    ∀ᶠ w : Fin k → ℝ in nhds u, IsChebyshevVec w ∧ chebyshevSign w = chebyshevSign u := by
  have hall : ∀ᶠ w : Fin k → ℝ in nhds u,
      ∀ i : Fin k, w i ≠ 0 ∧ Real.sign (w i) = Real.sign (u i) := by
    rw [Filter.eventually_all]
    intro i
    rcases lt_or_gt_of_ne (hu.apply_ne_zero i) with hlt | hgt
    · have hmem : {w : Fin k → ℝ | w i < 0} ∈ nhds u :=
        (isOpen_Iio.preimage (continuous_apply i)).mem_nhds hlt
      exact Filter.Eventually.mono hmem fun w (hw : w i < 0) ↦
        ⟨hw.ne, by rw [Real.sign_of_neg hw, Real.sign_of_neg hlt]⟩
    · have hmem : {w : Fin k → ℝ | 0 < w i} ∈ nhds u :=
        (isOpen_Ioi.preimage (continuous_apply i)).mem_nhds hgt
      exact Filter.Eventually.mono hmem fun w (hw : 0 < w i) ↦
        ⟨hw.ne', by rw [Real.sign_of_pos hw, Real.sign_of_pos hgt]⟩
  refine hall.mono fun w hw ↦ ⟨(isChebyshevVec_def w).mpr fun i ↦ (hw i).1, ?_⟩
  ext i; rw [chebyshevSign_apply, chebyshevSign_apply, (hw i).2]

/-- Any pair `(u, v)` admitting a two-dimensional alternance for `A` is a local minimum of the
rank-1 Chebyshev approximation objective `(p.1, p.2) ↦ ‖A - vecMulVec p.1 p.2‖`. -/
theorem isLocalMin_norm_sub_vecMulVec_of_hasTwoDimAlternance {A : Matrix (Fin m) (Fin n) ℝ}
    {u : Fin m → ℝ} {v : Fin n → ℝ} (hAlt : HasTwoDimAlternance A u v) :
    IsLocalMin (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ ‖A - vecMulVec p.1 p.2‖) (u, v) := by
  obtain ⟨k, rowSeq, colSeq, h⟩ := (hasTwoDimAlternance_def A u v).mp hAlt
  have hu : IsChebyshevVec u := ((isTwoDimAlternance_def A u v rowSeq colSeq).mp h).1
  have hev := (continuous_fst.tendsto (u, v)).eventually
    (eventually_isChebyshevVec_and_chebyshevSign_eq hu)
  refine hev.mono fun p hp ↦ daugavet_of_hasTwoDimAlternance hAlt p.1 p.2 (Or.inl fun i ↦ ?_)
  simpa only [chebyshevSign_apply] using congrFun hp.2.symm i

/-- Along any strictly increasing index subsequence `φ` on which `normalizedAltMinV A v ∘ φ`
converges to `w` (with `1 < m`, `1 < n`, `PreservesChebyshev A`, and Chebyshev `v`), the sign of `w`
equals the terminal sign vector `stabilizedSign A hv.toSignVec`. -/
theorem chebyshevSign_eq_stabilizedSign_of_tendsto_subseq (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v : Fin n → ℝ}
    (hv : IsChebyshevVec v) {w : Fin n → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hw : Filter.Tendsto (normalizedAltMinV A v ∘ φ) Filter.atTop (nhds w)) :
    chebyshevSign w = stabilizedSign A hv.toSignVec := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hw_cheb := (isChebyshevVec_and_altMinEnergy_eq_of_tendsto_subseq hm hn hA hv hφ hw).1
  have hev_sign : ∀ᶠ k : ℕ in Filter.atTop,
      chebyshevSign (normalizedAltMinV A v (φ k)) = chebyshevSign w :=
    (hw.eventually (eventually_isChebyshevVec_and_chebyshevSign_eq hw_cheb)).mono fun _ hk ↦ hk.2
  obtain ⟨k, hsign_k, hk_ge⟩ :=
    (hev_sign.and (Filter.eventually_ge_atTop (depth (signDepDigraph A) - 1))).exists
  have hvk : IsChebyshevVec (altMinV A v (φ k)) := hA.isChebyshevVec_altMinV hv (φ k)
  have hpos : 0 < (‖altMinV A v (φ k)‖)⁻¹ := inv_pos.mpr (hvk.norm_pos (by omega))
  have hstab := toSignVec_altMinV_eq_stabilizedSign hm hn hA hv (le_trans hk_ge (hφ.id_le k))
  rw [← hsign_k, normalizedAltMinV_def, chebyshevSign_smul_of_pos hpos, ← hvk.coe_toSignVec,
    congrArg Subtype.val hstab]

/-- For `1 < m`, `1 < n`, `PreservesChebyshev A`, Chebyshev `v`, and any cluster point `w` of
`normalizedAltMinV A v`, `chebyshevSign w` equals `stabilizedSign A hv.toSignVec`. -/
theorem chebyshevSign_eq_stabilizedSign_of_mapClusterPt (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v : Fin n → ℝ}
    (hv : IsChebyshevVec v) {w : Fin n → ℝ}
    (hw : MapClusterPt w Filter.atTop (normalizedAltMinV A v)) :
    chebyshevSign w = stabilizedSign A hv.toSignVec :=
  let ⟨_, hφ, hlim⟩ := hw.tendsto_subseq
  chebyshevSign_eq_stabilizedSign_of_tendsto_subseq hm hn hA hv hφ hlim

/-- Bundled `SignVec` form of limit-point sign stabilization: the sign vector of any cluster point
`w` of `normalizedAltMinV A v` equals `stabilizedSign A hv.toSignVec`. -/
theorem toSignVec_eq_stabilizedSign_of_mapClusterPt (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v : Fin n → ℝ}
    (hv : IsChebyshevVec v) {w : Fin n → ℝ}
    (hw : MapClusterPt w Filter.atTop (normalizedAltMinV A v)) :
    (isChebyshevVec_and_altMinEnergy_eq_of_mapClusterPt hm hn hA hv hw).1.toSignVec =
      stabilizedSign A hv.toSignVec :=
  SignVec.coe_inj.mp
    ((isChebyshevVec_and_altMinEnergy_eq_of_mapClusterPt hm hn hA hv hw).1.coe_toSignVec.trans
      (chebyshevSign_eq_stabilizedSign_of_mapClusterPt hm hn hA hv hw))

/-- The sign vector of any cluster point `w` of `normalizedAltMinV A v` is a loop vertex of
`signTransitionDigraph A`. -/
theorem isLoopVertex_toSignVec_of_mapClusterPt (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v : Fin n → ℝ}
    (hv : IsChebyshevVec v) {w : Fin n → ℝ}
    (hw : MapClusterPt w Filter.atTop (normalizedAltMinV A v)) :
    IsLoopVertex (signTransitionDigraph A)
      (isChebyshevVec_and_altMinEnergy_eq_of_mapClusterPt hm hn hA hv hw).1.toSignVec :=
  toSignVec_eq_stabilizedSign_of_mapClusterPt hm hn hA hv hw ▸
    isLoopVertex_stabilizedSign hm hn hA hv.toSignVec

end LocalMinAndSign

/-! ### Part 2: Orthant invariance of limiting energy -/

section OrthantInvariance

variable {m n : ℕ}

/-- If `1 < m`, `1 < n`, `A` preserves Chebyshev systems, and two Chebyshev vectors `v` and `v'`
have the same coordinatewise signs, then `altMinEnergy A v = altMinEnergy A v'`. -/
theorem altMinEnergy_eq_of_chebyshevSign_eq (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v v' : Fin n → ℝ}
    (hv : IsChebyshevVec v) (hv' : IsChebyshevVec v')
    (hsign : chebyshevSign v = chebyshevSign v') : altMinEnergy A v = altMinEnergy A v' := by
  obtain ⟨w, hw_cl, -, -, -, hnorm_w, hAlt_w⟩ :=
    exists_limit_chebyshevVec_hasTwoDimAlternance hm hn hA hv
  obtain ⟨w', hw'_cl, -, -, -, hnorm_w', hAlt_w'⟩ :=
    exists_limit_chebyshevVec_hasTwoDimAlternance hm hn hA hv'
  have hto := SignVec.coe_inj.mp (hv.coe_toSignVec.trans (hsign.trans hv'.coe_toSignVec.symm))
  have hsw : chebyshevSign w = chebyshevSign w' := by
    rw [chebyshevSign_eq_stabilizedSign_of_mapClusterPt hm hn hA hv hw_cl,
      chebyshevSign_eq_stabilizedSign_of_mapClusterPt hm hn hA hv' hw'_cl, hto]
  have hcoord : ∀ j : Fin n, Real.sign (w j) = Real.sign (w' j) := fun j ↦ by
    simpa only [chebyshevSign_apply] using congrFun hsw j
  linarith [daugavet_of_hasTwoDimAlternance hAlt_w (chebyshevPhi A w') w' (Or.inr hcoord),
    daugavet_of_hasTwoDimAlternance hAlt_w' (chebyshevPhi A w) w (Or.inr fun j ↦ (hcoord j).symm)]

/-- Bundled `SignVec` form of orthant invariance of `altMinEnergy`. -/
theorem altMinEnergy_eq_of_toSignVec_eq (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v v' : Fin n → ℝ}
    (hv : IsChebyshevVec v) (hv' : IsChebyshevVec v') (hsign : hv.toSignVec = hv'.toSignVec) :
    altMinEnergy A v = altMinEnergy A v' :=
  altMinEnergy_eq_of_chebyshevSign_eq hm hn hA hv hv'
    (hv.coe_toSignVec.symm.trans ((congrArg Subtype.val hsign).trans hv'.coe_toSignVec))

/-- For `1 < m`, `1 < n`, `PreservesChebyshev A`, and Chebyshev `v`, the limiting energy
`altMinEnergy A v` coincides with `altMinEnergy A (stabilizedSign A hv.toSignVec)`. -/
theorem altMinEnergy_eq_altMinEnergy_stabilizedSign (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v : Fin n → ℝ}
    (hv : IsChebyshevVec v) :
    altMinEnergy A v = altMinEnergy A (stabilizedSign A hv.toSignVec) := by
  rw [← altMinEnergy_altMinV hm hn hA hv n]
  refine altMinEnergy_eq_of_toSignVec_eq hm hn hA (hA.isChebyshevVec_altMinV hv n)
    (stabilizedSign A hv.toSignVec).isChebyshevVec ?_
  rw [toSignVec_altMinV_eq_iterate_signMapV hm hn hA hv n, ← stabilizedSign_def,
    SignVec.toSignVec_isChebyshevVec]

end OrthantInvariance

/-! ### Part 3: Loop sign vertices, global rank-1 approximation, and attainment -/

section GlobalMinimum

variable {m n : ℕ}

/-- The finite set $L \subseteq \{-1, 1\}^n$ of all loop vertices of `signTransitionDigraph A`. -/
noncomputable def loopSignSet (A : Matrix (Fin m) (Fin n) ℝ) : Finset (SignVec n) :=
  Finset.univ.filter fun t ↦ IsLoopVertex (signTransitionDigraph A) t

theorem loopSignSet_def (A : Matrix (Fin m) (Fin n) ℝ) :
    loopSignSet A = Finset.univ.filter fun t ↦ IsLoopVertex (signTransitionDigraph A) t := by rfl

@[simp, grind =]
theorem mem_loopSignSet_iff {A : Matrix (Fin m) (Fin n) ℝ} {t : SignVec n} :
    t ∈ loopSignSet A ↔ IsLoopVertex (signTransitionDigraph A) t := by simp [loopSignSet]

/-- For `1 < m`, `1 < n`, and `PreservesChebyshev A`, `loopSignSet A` is nonempty. -/
theorem loopSignSet_nonempty (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) :
    (loopSignSet A).Nonempty :=
  ⟨stabilizedSign A 1, mem_loopSignSet_iff.mpr (isLoopVertex_stabilizedSign hm hn hA 1)⟩

/-- When `A` preserves Chebyshev systems, `loopSignSet A` is symmetric under negation ($L = -L$). -/
theorem neg_mem_loopSignSet_iff {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    {t : SignVec n} : -t ∈ loopSignSet A ↔ t ∈ loopSignSet A := by
  rw [mem_loopSignSet_iff, mem_loopSignSet_iff, Digraph.isLoopVertex_def,
    Digraph.isLoopVertex_def, signTransitionDigraph_adj, signTransitionDigraph_adj,
    signMapV_neg hA, neg_inj]

/-- For `1 < m`, `1 < n`, and `PreservesChebyshev A`, `loopSignSet A` has cardinality
`2 ^ (loopCols A).card`. -/
theorem card_loopSignSet [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) :
    (loopSignSet A).card = 2 ^ (loopCols A).card := by
  let e : {t : SignVec n // t ∈ loopSignSet A} ≃
      (toSimpleGraphInclusive (signTransitionDigraph A)).ConnectedComponent :=
    { toFun := fun x ↦ (toSimpleGraphInclusive (signTransitionDigraph A)).connectedComponentMk x.1
      invFun := SimpleGraph.ConnectedComponent.lift
        (fun s ↦ ⟨stabilizedSign A s,
          mem_loopSignSet_iff.mpr (isLoopVertex_stabilizedSign hm hn hA s)⟩)
        (fun s₁ s₂ p _ ↦ Subtype.ext
          ((reachable_signTransitionDigraph_iff hm hn hA s₁ s₂).mp p.reachable))
      left_inv := fun x ↦ Subtype.ext
        ((isLoopVertex_signTransitionDigraph_iff_eq_stabilizedSign hm hn hA x.1).mp
          (mem_loopSignSet_iff.mp x.2)).symm
      right_inv := fun c ↦ c.ind fun s ↦ by
        dsimp only [SimpleGraph.ConnectedComponent.lift_mk]
        rw [connectedComponentMk_signTransitionDigraph_eq_iff hm hn hA]
        exact ((isLoopVertex_signTransitionDigraph_iff_eq_stabilizedSign hm hn hA _).mp
          (isLoopVertex_stabilizedSign hm hn hA s)).symm }
  rw [← Fintype.card_coe, Fintype.card_congr e]
  exact card_connectedComponents_signTransitionDigraph hm hn hA

private lemma bddBelow_norm_sub_vecMulVec_univ (A : Matrix (Fin m) (Fin n) ℝ) :
    BddBelow ((fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ ‖A - vecMulVec p.1 p.2‖) '' Set.univ) :=
  ⟨0, by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _⟩

private lemma continuous_vecMulVec_uncurry :
    Continuous (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ vecMulVec p.1 p.2) :=
  (continuous_id (X := Fin m → Fin n → ℝ)).comp <| continuous_pi fun i ↦ continuous_pi fun j ↦
    ((continuous_apply i).comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)

/-- Because Chebyshev vectors are dense in `Fin n → ℝ`, the infimum of `‖A - vecMulVec u v‖` over
all pairs `(u, v)` equals its infimum over `Set.univ ×ˢ chebyshevVecSet n`. -/
theorem sInf_norm_sub_vecMulVec_eq_sInf_chebyshevVecSet (A : Matrix (Fin m) (Fin n) ℝ) :
    sInf ((fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ ‖A - vecMulVec p.1 p.2‖) '' Set.univ) =
      sInf ((fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ ‖A - vecMulVec p.1 p.2‖) ''
        (Set.univ ×ˢ chebyshevVecSet n)) := by
  set f : (Fin m → ℝ) × (Fin n → ℝ) → ℝ := fun p ↦ ‖A - vecMulVec p.1 p.2‖
  have hbdd_c : BddBelow (f '' (Set.univ ×ˢ chebyshevVecSet n)) :=
    (bddBelow_norm_sub_vecMulVec_univ A).mono (Set.image_mono (Set.subset_univ _))
  have hne_c : (f '' (Set.univ ×ˢ chebyshevVecSet n)).Nonempty :=
    ⟨_, (0, (1 : SignVec n)),
      ⟨Set.mem_univ 0, mem_chebyshevVecSet_iff.mpr (1 : SignVec n).isChebyshevVec⟩, rfl⟩
  refine le_antisymm (csInf_le_csInf (bddBelow_norm_sub_vecMulVec_univ A) hne_c
    (Set.image_mono (Set.subset_univ _))) (le_csInf ⟨f 0, 0, Set.mem_univ 0, rfl⟩ ?_)
  rintro _ ⟨⟨u, v⟩, -, rfl⟩
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hcont : Continuous (fun w : Fin n → ℝ ↦ f (u, w)) :=
    (continuous_const.sub (continuous_vecMulVec_uncurry.comp (Continuous.prodMk_right u))).norm
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ε hε
  obtain ⟨w, hw_dist, hw_cheb⟩ := (Metric.dense_iff.mp (dense_chebyshevVecSet n)) v δ hδ
  have hle := csInf_le hbdd_c ⟨(u, w), ⟨Set.mem_univ u, hw_cheb⟩, rfl⟩
  have hlt : |f (u, w) - f (u, v)| < ε := by
    simpa only [Real.dist_eq] using hball (Metric.mem_ball.mp hw_dist)
  linarith [(abs_lt.mp hlt).2]

/-- For `1 < m`, `1 < n`, and `PreservesChebyshev A`, the global rank-1 Chebyshev distance equals
the infimum of `altMinEnergy A` over `chebyshevVecSet n`. -/
theorem sInf_norm_sub_vecMulVec_eq_sInf_altMinEnergy (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) :
    sInf ((fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ ‖A - vecMulVec p.1 p.2‖) '' Set.univ) =
      sInf (altMinEnergy A '' chebyshevVecSet n) := by
  have hne : (altMinEnergy A '' chebyshevVecSet n).Nonempty :=
    ⟨_, (1 : SignVec n), mem_chebyshevVecSet_iff.mpr (1 : SignVec n).isChebyshevVec, rfl⟩
  have hbdd : BddBelow (altMinEnergy A '' chebyshevVecSet n) :=
    ⟨0, by rintro _ ⟨v, -, rfl⟩; exact altMinEnergy_nonneg A v⟩
  refine le_antisymm (le_csInf hne fun _ ⟨v, _, h⟩ ↦ h ▸ sInf_rank_one_le_altMinEnergy A v) ?_
  rw [sInf_norm_sub_vecMulVec_eq_sInf_chebyshevVecSet]
  refine le_csInf ⟨_, (0, (1 : SignVec n)),
    ⟨Set.mem_univ 0, mem_chebyshevVecSet_iff.mpr (1 : SignVec n).isChebyshevVec⟩, rfl⟩ ?_
  rintro _ ⟨⟨u, v⟩, ⟨-, hv_mem⟩, rfl⟩
  have hv := mem_chebyshevVecSet_iff.mp hv_mem
  exact (csInf_le hbdd ⟨v, hv_mem, rfl⟩).trans
    ((altMinEnergy_le_norm_sub_chebyshevPhi hm hA hv).trans
      (norm_sub_vecMulVec_chebyshevPhi_le hn A hv u))

/-- For `1 < m`, `1 < n`, and `PreservesChebyshev A`, the infimum of `altMinEnergy A` over all
Chebyshev vectors coincides with its finite minimum over `SignVec n`. -/
theorem sInf_altMinEnergy_chebyshevVecSet_eq_inf'_signVec (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) :
    sInf (altMinEnergy A '' chebyshevVecSet n) =
      Finset.univ.inf' Finset.univ_nonempty (fun t : SignVec n ↦ altMinEnergy A t) := by
  have hbdd : BddBelow (altMinEnergy A '' chebyshevVecSet n) :=
    ⟨0, by rintro _ ⟨v, -, rfl⟩; exact altMinEnergy_nonneg A v⟩
  refine le_antisymm ((Finset.le_inf'_iff _ _).mpr fun t _ ↦
    csInf_le hbdd ⟨t, mem_chebyshevVecSet_iff.mpr t.isChebyshevVec, rfl⟩) ?_
  refine le_csInf ⟨_, (1 : SignVec n),
    mem_chebyshevVecSet_iff.mpr (1 : SignVec n).isChebyshevVec, rfl⟩ ?_
  rintro _ ⟨v, hv_mem, rfl⟩
  have hv := mem_chebyshevVecSet_iff.mp hv_mem
  rw [altMinEnergy_eq_of_toSignVec_eq hm hn hA hv hv.toSignVec.isChebyshevVec
    (SignVec.toSignVec_isChebyshevVec hv.toSignVec).symm]
  exact Finset.inf'_le (fun t : SignVec n ↦ altMinEnergy A t) (Finset.mem_univ hv.toSignVec)

/-- Global rank-1 Chebyshev approximation theorem (`Finset.inf'` form): for `1 < m`, `1 < n`, and
`PreservesChebyshev A`, the distance from `A` to the set of rank-1 matrices in the Chebyshev norm
equals the minimum of `altMinEnergy A t` over `t ∈ loopSignSet A`. -/
theorem sInf_norm_sub_vecMulVec_eq_inf'_loopSignSet (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) :
    sInf ((fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ ‖A - vecMulVec p.1 p.2‖) '' Set.univ) =
      (loopSignSet A).inf' (loopSignSet_nonempty hm hn hA) (fun t ↦ altMinEnergy A t) := by
  rw [sInf_norm_sub_vecMulVec_eq_sInf_altMinEnergy hm hn hA,
    sInf_altMinEnergy_chebyshevVecSet_eq_inf'_signVec hm hn hA]
  refine le_antisymm ((Finset.le_inf'_iff _ _).mpr fun t _ ↦
    Finset.inf'_le (fun s : SignVec n ↦ altMinEnergy A s) (Finset.mem_univ t))
    ((Finset.le_inf'_iff _ _).mpr fun t _ ↦ ?_)
  have hstab : altMinEnergy A t = altMinEnergy A (stabilizedSign A t) := by
    simpa only [SignVec.toSignVec_isChebyshevVec] using
      altMinEnergy_eq_altMinEnergy_stabilizedSign hm hn hA t.isChebyshevVec
  exact hstab ▸ Finset.inf'_le (fun s : SignVec n ↦ altMinEnergy A s)
    (mem_loopSignSet_iff.mpr (isLoopVertex_stabilizedSign hm hn hA t))

/-- Global rank-1 Chebyshev approximation theorem (`sInf` form): for `1 < m`, `1 < n`, and
`PreservesChebyshev A`, the distance from `A` to the set of rank-1 matrices in the Chebyshev norm
equals `sInf` of `altMinEnergy A` over `loopSignSet A`. -/
theorem sInf_norm_sub_vecMulVec_eq_sInf_loopSignSet (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) :
    sInf ((fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ ‖A - vecMulVec p.1 p.2‖) '' Set.univ) =
      sInf ((fun t : SignVec n ↦ altMinEnergy A t) '' (loopSignSet A : Set (SignVec n))) := by
  rw [sInf_norm_sub_vecMulVec_eq_inf'_loopSignSet hm hn hA]
  obtain ⟨t₀, ht₀, hmin⟩ := Finset.exists_mem_eq_inf' (loopSignSet_nonempty hm hn hA)
    (fun t : SignVec n ↦ altMinEnergy A t)
  refine le_antisymm (le_csInf ⟨_, t₀, ht₀, rfl⟩ fun _ ⟨t, ht, h⟩ ↦
    h ▸ Finset.inf'_le (fun s : SignVec n ↦ altMinEnergy A s) ht) ?_
  exact hmin ▸ csInf_le ⟨0, by rintro _ ⟨t, -, rfl⟩; exact altMinEnergy_nonneg A t⟩ ⟨t₀, ht₀, rfl⟩

private lemma rank_vecMulVec_le_one (u : Fin m → ℝ) (v : Fin n → ℝ) :
    (vecMulVec u v).rank ≤ 1 := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have hsub : Submodule.span ℝ (Set.range (vecMulVec u v).col) ≤ Submodule.span ℝ {u} :=
    Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸
      Submodule.mem_span_singleton.mpr ⟨v j, by ext i; simp [vecMulVec_apply, mul_comm]⟩
  classical
  exact (Submodule.finrank_mono hsub).trans
    ((finrank_span_le_card ({u} : Set (Fin m → ℝ))).trans (by simp))

/-- Sequential compactness of the alternating minimization rank-1 matrix iterates: for `1 < m`,
`1 < n`, `PreservesChebyshev A`, and Chebyshev `v`, the sequence
`fun k ↦ vecMulVec (altMinU A v (k + 1)) (altMinV A v (k + 1))` admits a convergent subsequence
whose limit `M` satisfies `M.rank ≤ 1` and `‖A - M‖ = altMinEnergy A v`. -/
theorem exists_tendsto_subseq_vecMulVec_altMin (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v : Fin n → ℝ}
    (hv : IsChebyshevVec v) :
    ∃ (M : Matrix (Fin m) (Fin n) ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Filter.Tendsto ((fun k : ℕ ↦ vecMulVec (altMinU A v (k + 1)) (altMinV A v (k + 1))) ∘ φ)
        Filter.atTop (nhds M) ∧ M.rank ≤ 1 ∧ ‖A - M‖ = altMinEnergy A v := by
  let uScaled : ℕ → Fin m → ℝ := fun k ↦ ‖altMinV A v (k + 1)‖ • altMinU A v (k + 1)
  let wScaled : ℕ → Fin n → ℝ := fun k ↦ normalizedAltMinV A v (k + 1)
  have hK : IsCompact (Metric.closedBall (0 : Fin m → ℝ) (2 * ‖A‖) ×ˢ
      Metric.closedBall (0 : Fin n → ℝ) 1) :=
    (isCompact_closedBall 0 (2 * ‖A‖)).prod (isCompact_closedBall 0 1)
  have hmem : ∀ k : ℕ, (uScaled k, wScaled k) ∈
      Metric.closedBall (0 : Fin m → ℝ) (2 * ‖A‖) ×ˢ Metric.closedBall (0 : Fin n → ℝ) 1 :=
    fun k ↦ ⟨by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_norm, mul_comm]
        exact norm_altMinU_mul_norm_altMinV_le hm hA hv (by omega),
      by rw [Metric.mem_closedBall, dist_zero_right,
        norm_normalizedAltMinV_eq_one (by omega) hA hv (k + 1)]⟩
  obtain ⟨⟨u, w⟩, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  have hfac : ∀ k : ℕ, vecMulVec (altMinU A v (k + 1)) (altMinV A v (k + 1)) =
      vecMulVec (uScaled k) (wScaled k) := fun k ↦ by
    have hnz := ((hA.isChebyshevVec_altMinV hv (k + 1)).norm_pos (by omega)).ne'
    ext i j; dsimp only [uScaled, wScaled]
    rw [vecMulVec_apply, vecMulVec_apply, normalizedAltMinV_def, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    field_simp [hnz]
  have hM : Filter.Tendsto ((fun k : ℕ ↦ vecMulVec (altMinU A v (k + 1)) (altMinV A v (k + 1))) ∘ φ)
      Filter.atTop (nhds (vecMulVec u w)) := by
    have heq : ((fun k : ℕ ↦ vecMulVec (altMinU A v (k + 1)) (altMinV A v (k + 1))) ∘ φ) =
        (fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ vecMulVec p.1 p.2) ∘
          ((fun k ↦ (uScaled k, wScaled k)) ∘ φ) := funext fun k ↦ hfac (φ k)
    exact heq ▸ (continuous_vecMulVec_uncurry.tendsto (u, w)).comp hlim
  exact ⟨vecMulVec u w, φ, hφ, hM, rank_vecMulVec_le_one u w,
    tendsto_nhds_unique (tendsto_const_nhds.sub hM).norm
      ((tendsto_norm_sub_altMin_atTop hm hn hA hv).comp hφ.tendsto_atTop)⟩

/-- Global rank-1 Chebyshev minimum attainment: for `1 < m`, `1 < n`, and `PreservesChebyshev A`,
there exist a loop vertex `t ∈ loopSignSet A` and a unit-norm Chebyshev cluster point `w` of
`normalizedAltMinV A t` such that `(chebyshevPhi A w, w)` attains the global rank-1 Chebyshev
distance and admits a two-dimensional alternance. -/
theorem exists_chebyshevVec_norm_sub_vecMulVec_eq_sInf (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) :
    ∃ t ∈ loopSignSet A, ∃ w : Fin n → ℝ,
      MapClusterPt w Filter.atTop (normalizedAltMinV A t) ∧ IsChebyshevVec w ∧ ‖w‖ = 1 ∧
      ‖A - vecMulVec (chebyshevPhi A w) w‖ =
        sInf ((fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ ‖A - vecMulVec p.1 p.2‖) '' Set.univ) ∧
      HasTwoDimAlternance A (chebyshevPhi A w) w := by
  obtain ⟨t, ht, hmin⟩ :=
    Finset.exists_mem_eq_inf' (loopSignSet_nonempty hm hn hA) (fun s ↦ altMinEnergy A s)
  obtain ⟨w, hw_cl, hw_cheb, hw_norm, -, hnorm_E, hAlt⟩ :=
    exists_limit_chebyshevVec_hasTwoDimAlternance hm hn hA t.isChebyshevVec
  exact ⟨t, ht, w, hw_cl, hw_cheb, hw_norm, by
    rw [hnorm_E, ← hmin, ← sInf_norm_sub_vecMulVec_eq_inf'_loopSignSet hm hn hA], hAlt⟩

end GlobalMinimum

/-! ### Part 4: Antipodal covers, rank-1 components, and iterate boundedness -/

section AntipodalAndBoundedness

variable {m n : ℕ}

/-- Any finite subset `L'` that covers `loopSignSet A` up to negation is nonempty when `1 < m`,
`1 < n`, and `A` preserves Chebyshev systems. -/
theorem nonempty_of_antipodal_cover_loopSignSet (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {L' : Finset (SignVec n)}
    (hcov : ∀ t ∈ loopSignSet A, t ∈ L' ∨ -t ∈ L') : L'.Nonempty := by
  obtain ⟨t, ht⟩ := loopSignSet_nonempty hm hn hA
  exact (hcov t ht).elim (fun h ↦ ⟨t, h⟩) (fun h ↦ ⟨-t, h⟩)

/-- Antipodal reduction of the global minimum formula: for any `L' ⊆ loopSignSet A` covering
`loopSignSet A` up to sign negation (`∀ t ∈ loopSignSet A, t ∈ L' ∨ -t ∈ L'`), the global rank-1
Chebyshev distance equals the minimum of `altMinEnergy A` over `L'`. -/
theorem sInf_norm_sub_vecMulVec_eq_inf'_of_antipodal_cover (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {L' : Finset (SignVec n)}
    (hsub : L' ⊆ loopSignSet A) (hcov : ∀ t ∈ loopSignSet A, t ∈ L' ∨ -t ∈ L') :
    sInf ((fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ ‖A - vecMulVec p.1 p.2‖) '' Set.univ) =
      L'.inf' (nonempty_of_antipodal_cover_loopSignSet hm hn hA hcov)
        (fun t ↦ altMinEnergy A t) := by
  rw [sInf_norm_sub_vecMulVec_eq_inf'_loopSignSet hm hn hA]
  refine le_antisymm ((Finset.le_inf'_iff _ _).mpr fun t ht ↦
    Finset.inf'_le (fun s : SignVec n ↦ altMinEnergy A s) (hsub ht))
    ((Finset.le_inf'_iff _ _).mpr fun t ht ↦ ?_)
  rcases hcov t ht with ht' | hnegt'
  · exact Finset.inf'_le (fun s : SignVec n ↦ altMinEnergy A s) ht'
  · have hle := Finset.inf'_le (fun s : SignVec n ↦ altMinEnergy A s) hnegt'
    have hneg : ((-t : SignVec n) : Fin n → ℝ) = -(t : Fin n → ℝ) := by ext j; rfl
    rwa [hneg, altMinEnergy_neg] at hle

/-- For `0 < n` and `PreservesChebyshev A`, there exists an antipodal cover `L' ⊆ loopSignSet A`
of exact half-cardinality `2 * L'.card = (loopSignSet A).card`. -/
theorem exists_antipodal_half_loopSignSet (hn : 0 < n) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : PreservesChebyshev A) :
    ∃ L' ⊆ loopSignSet A,
      (∀ t ∈ loopSignSet A, t ∈ L' ∨ -t ∈ L') ∧ 2 * L'.card = (loopSignSet A).card := by
  classical
  let j₀ : Fin n := ⟨0, hn⟩
  let L' := (loopSignSet A).filter fun t ↦ t j₀ = 1
  let L'' := (loopSignSet A).filter fun t ↦ ¬ (t j₀ = 1)
  have hcov : ∀ t ∈ loopSignSet A, t ∈ L' ∨ -t ∈ L' := fun t ht ↦ by
    rcases t.apply_eq_neg_one_or_one j₀ with hneg | hpos
    · exact Or.inr (Finset.mem_filter.mpr
        ⟨(neg_mem_loopSignSet_iff hA).mpr ht, by rw [SignVec.neg_apply, hneg]; norm_num⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨ht, hpos⟩)
  have hcard_eq : L'.card = L''.card := by
    refine Finset.card_bij (fun t _ ↦ -t) (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun s hs ↦ ?_)
    · obtain ⟨ht_mem, ht1⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr
        ⟨(neg_mem_loopSignSet_iff hA).mpr ht_mem, by rw [SignVec.neg_apply, ht1]; norm_num⟩
    · obtain ⟨hs_mem, hs_not1⟩ := Finset.mem_filter.mp hs
      have hs_neg1 := (s.apply_eq_neg_one_or_one j₀).resolve_right hs_not1
      exact ⟨-s, Finset.mem_filter.mpr ⟨(neg_mem_loopSignSet_iff hA).mpr hs_mem,
        by rw [SignVec.neg_apply, hs_neg1]; norm_num⟩, neg_neg s⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := loopSignSet A)
    (p := fun t : SignVec n ↦ t j₀ = 1)
  change L'.card + L''.card = (loopSignSet A).card at hsum
  exact ⟨L', Finset.filter_subset _ _, hcov, by omega⟩

/-- If `A ∈ PC_{m,n}` belongs to the same connected component of `preservesChebyshevSet m n` as a
rank-1 matrix (`1 < m`, `1 < n`), then for *every* Chebyshev vector `v` the limiting energy
`altMinEnergy A v` equals the global rank-1 Chebyshev distance. -/
theorem sInf_norm_sub_vecMulVec_eq_altMinEnergy_of_rank_one_component (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A)
    (hrank : ∃ R ∈ connectedComponentIn (preservesChebyshevSet m n) A, R.rank = 1)
    {v : Fin n → ℝ} (hv : IsChebyshevVec v) :
    sInf ((fun p : (Fin m → ℝ) × (Fin n → ℝ) ↦ ‖A - vecMulVec p.1 p.2‖) '' Set.univ) =
      altMinEnergy A v := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hconst := (exists_rank_one_mem_connectedComponentIn_iff hm hn
    (mem_preservesChebyshevSet_iff.mpr hA)).mp hrank
  let j_star : Fin n := rowDomIdx A ⟨0, by omega⟩
  have hrow_A : ∀ i : Fin m, rowDomIdx A i = j_star := fun i ↦ hconst.1 i ⟨0, by omega⟩
  let f : SignVec n := stabilizedSign A hv.toSignVec
  have hf_loop := isLoopVertex_stabilizedSign hm hn hA hv.toSignVec
  have hsub : ({f} : Finset (SignVec n)) ⊆ loopSignSet A :=
    Finset.singleton_subset_iff.mpr (mem_loopSignSet_iff.mpr hf_loop)
  have heq_f : ∀ {s : SignVec n}, IsLoopVertex (signTransitionDigraph A) s →
      s j_star = f j_star → s = f := fun hs hsf ↦
    eq_of_isLoopVertex_of_eq_on_loopCols hm hn hA hs hf_loop fun l hl ↦ by
      have hl_eq : l = j_star := ((isLoopVertex_signDepDigraph_iff A l).mp hl).symm.trans
        (hrow_A (colDomIdx A l))
      exact hl_eq ▸ hsf
  have hcov : ∀ t ∈ loopSignSet A,
      t ∈ ({f} : Finset (SignVec n)) ∨ -t ∈ ({f} : Finset (SignVec n)) := fun t ht ↦ by
    by_cases htf : t j_star = f j_star
    · exact Or.inl (Finset.mem_singleton.mpr (heq_f (mem_loopSignSet_iff.mp ht) htf))
    · refine Or.inr (Finset.mem_singleton.mpr (heq_f
        (mem_loopSignSet_iff.mp ((neg_mem_loopSignSet_iff hA).mpr ht)) ?_))
      rcases t.apply_eq_neg_one_or_one j_star with h1 | h1 <;>
        rcases f.apply_eq_neg_one_or_one j_star with h2 | h2
      · exact absurd (h1.trans h2.symm) htf
      · rw [SignVec.neg_apply, h1, h2]; norm_num
      · rw [SignVec.neg_apply, h1, h2]
      · exact absurd (h1.trans h2.symm) htf
  rw [sInf_norm_sub_vecMulVec_eq_inf'_of_antipodal_cover hm hn hA hsub hcov, Finset.inf'_singleton,
    ← altMinEnergy_eq_altMinEnergy_stabilizedSign hm hn hA hv]

private lemma exists_cyclicSucc_eq {k : ℕ} (s : Fin k) : ∃ s' : Fin k, cyclicSucc s' = s := by
  have hs_pos := s.pos; have hs_lt := s.isLt
  refine ⟨⟨(s.1 + k - 1) % k, Nat.mod_lt _ hs_pos⟩, ?_⟩
  ext; rw [cyclicSucc_def]; dsimp only
  by_cases h0 : s.1 = 0
  · have hk1 : k - 1 < k := by omega
    rw [h0, zero_add, Nat.mod_eq_of_lt hk1, show k - 1 + 1 = k by omega, Nat.mod_self]
  · have hk2 : s.1 - 1 < k := by omega
    rw [show s.1 + k - 1 = (s.1 - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk2,
      show s.1 - 1 + 1 = s.1 by omega, Nat.mod_eq_of_lt hs_lt]

private lemma isTwoDimAlternance_and_eq_chebyshevPsi_of_isTwoDimAlternance (hm : 1 < m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {u : Fin m → ℝ} {w : Fin n → ℝ}
    {k : ℕ} {rowSeq : Fin k → Fin m} {colSeq : Fin k → Fin n}
    (hAlt : IsTwoDimAlternance A u w rowSeq colSeq) :
    IsTwoDimAlternance A u (chebyshevPsi A u) rowSeq colSeq ∧
      ∀ s : Fin k, chebyshevPsi A u (colSeq s) = w (colSeq s) := by
  obtain ⟨hu, hw, hk, hinj, hmem, htau⟩ :=
    (isTwoDimAlternance_def A u w rowSeq colSeq).mp hAlt
  set w' := chebyshevPsi A u
  have hw' : IsChebyshevVec w' := hA.chebyshevPsi hu
  have hnorm : ‖A - vecMulVec u w‖ = ‖A - vecMulVec u w'‖ :=
    le_antisymm (daugavet_of_sign_u_eq hAlt u w' fun _ ↦ rfl)
      (norm_sub_vecMulVec_chebyshevPsi_le hm A hu w)
  have heq_col : ∀ s : Fin k, w' (colSeq s) = w (colSeq s) := fun s ↦ by
    obtain ⟨s', hs'⟩ := exists_cyclicSucc_eq s
    have hrow_ne : rowSeq s ≠ rowSeq s' := fun hreq ↦ by
      have hs_lt := s.isLt; have hs'_lt := s'.isLt
      let r₁ : Fin (2 * k) := ⟨2 * s.1, by omega⟩
      let r₂ : Fin (2 * k) := ⟨2 * s'.1 + 1, by omega⟩
      have hp : alternancePoint rowSeq colSeq r₁ = alternancePoint rowSeq colSeq r₂ := by
        rw [alternancePoint_two_mul, alternancePoint_two_mul_add_one, hreq, hs']
      have hr := Fin.val_eq_of_eq (hinj hp)
      dsimp only [r₁, r₂] at hr; omega
    have h0_eq : (⟨0, s'.pos⟩ : Fin k) = ⟨0, s.pos⟩ := Fin.ext rfl
    have hopp : chebyshevSignTensor A u w (rowSeq s) (colSeq s) =
        -chebyshevSignTensor A u w (rowSeq s') (colSeq s) := by
      have ht2 : chebyshevSignTensor A u w (rowSeq s') (colSeq s) =
          -chebyshevSignTensor A u w (rowSeq ⟨0, s.pos⟩) (colSeq ⟨0, s.pos⟩) := by
        rw [← hs', ← h0_eq]; exact (htau s').2
      linarith [(htau s).1]
    exact ((mem_chebyshevStencilCols_and_eq_chebyshevPsi_iff hm hu hw (colSeq s)).mpr
      ⟨rowSeq s, rowSeq s', hrow_ne, (hmem s).1, hs' ▸ (hmem s').2, hopp⟩).2.symm
  refine ⟨(isTwoDimAlternance_def A u w' rowSeq colSeq).mpr ⟨hu, hw', hk, hinj, fun s ↦ ?_,
    fun s ↦ ?_⟩, heq_col⟩
  · obtain ⟨hm1, hm2⟩ := hmem s
    rw [mem_chebyshevStencil_iff] at hm1 hm2
    exact ⟨mem_chebyshevStencil_iff.mpr (by dsimp only at hm1 ⊢; rw [heq_col s, hm1, hnorm]),
      mem_chebyshevStencil_iff.mpr
        (by dsimp only at hm2 ⊢; rw [heq_col (cyclicSucc s), hm2, hnorm])⟩
  · have htau_eq : ∀ r c, w' c = w c →
        chebyshevSignTensor A u w' r c = chebyshevSignTensor A u w r c := fun r c hc ↦ by
      rw [chebyshevSignTensor_def, chebyshevSignTensor_def, hc]
    rw [htau_eq _ _ (heq_col s), htau_eq _ _ (heq_col (cyclicSucc s)),
      htau_eq _ _ (heq_col ⟨0, s.pos⟩)]
    exact htau s

private lemma isTwoDimAlternance_and_eq_chebyshevPhi_of_isTwoDimAlternance (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {u : Fin m → ℝ} {w : Fin n → ℝ}
    {k : ℕ} {rowSeq : Fin k → Fin m} {colSeq : Fin k → Fin n}
    (hAlt : IsTwoDimAlternance A u w rowSeq colSeq) :
    IsTwoDimAlternance A (chebyshevPhi A w) w rowSeq colSeq ∧
      ∀ s : Fin k, chebyshevPhi A w (rowSeq s) = u (rowSeq s) := by
  obtain ⟨hu, hw, hk, hinj, hmem, htau⟩ :=
    (isTwoDimAlternance_def A u w rowSeq colSeq).mp hAlt
  have hT := isTwoDimAlternance_and_eq_chebyshevPsi_of_isTwoDimAlternance hn
    (preservesChebyshev_transpose_iff.mpr hA) hAlt.transpose
  have hpsiT : chebyshevPsi Aᵀ w = chebyshevPhi A w := by
    rw [chebyshevPsi_eq_chebyshevPhi_transpose, transpose_transpose]
  have heq_row : ∀ s : Fin k, chebyshevPhi A w (rowSeq s) = u (rowSeq s) := by
    simpa only [hpsiT] using hT.2
  set u' := chebyshevPhi A w
  have hnorm : ‖A - vecMulVec u w‖ = ‖A - vecMulVec u' w‖ :=
    le_antisymm (daugavet_of_sign_v_eq hAlt u' w fun _ ↦ rfl)
      (norm_sub_vecMulVec_chebyshevPhi_le hn A hw u)
  refine ⟨(isTwoDimAlternance_def A u' w rowSeq colSeq).mpr ⟨hA.chebyshevPhi hw, hw, hk, hinj,
    fun s ↦ ?_, fun s ↦ ?_⟩, heq_row⟩
  · obtain ⟨hm1, hm2⟩ := hmem s
    rw [mem_chebyshevStencil_iff] at hm1 hm2
    exact ⟨mem_chebyshevStencil_iff.mpr (by dsimp only at hm1 ⊢; rw [heq_row s, hm1, hnorm]),
      mem_chebyshevStencil_iff.mpr (by dsimp only at hm2 ⊢; rw [heq_row s, hm2, hnorm])⟩
  · have htau_eq : ∀ r c, u' r = u r →
        chebyshevSignTensor A u' w r c = chebyshevSignTensor A u w r c := fun r c hr ↦ by
      rw [chebyshevSignTensor_def, chebyshevSignTensor_def, hr]
    rw [htau_eq _ _ (heq_row s), htau_eq _ _ (heq_row s), htau_eq _ _ (heq_row ⟨0, s.pos⟩)]
    exact htau s

/-- If `1 < m`, `1 < n`, `A` preserves Chebyshev systems, `v` is Chebyshev, and
`(A, chebyshevPhi A v, v)` admits a two-dimensional alternance, then both alternating minimization
sequences `altMinV A v` and `fun k ↦ altMinU A v (k + 1)` are bounded. -/
theorem isBounded_range_altMinU_and_altMinV_of_hasTwoDimAlternance (hm : 1 < m) (hn : 1 < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : PreservesChebyshev A) {v : Fin n → ℝ}
    (hv : IsChebyshevVec v) (hAlt : HasTwoDimAlternance A (chebyshevPhi A v) v) :
    Bornology.IsBounded (Set.range fun k : ℕ ↦ altMinV A v k) ∧
      Bornology.IsBounded (Set.range fun k : ℕ ↦ altMinU A v (k + 1)) := by
  obtain ⟨k, rowSeq, colSeq, hAlt0⟩ :=
    (hasTwoDimAlternance_def A (chebyshevPhi A v) v).mp hAlt
  have hk_ge : 2 ≤ k :=
    ((isTwoDimAlternance_def A (chebyshevPhi A v) v rowSeq colSeq).mp hAlt0).2.2.1
  have hinv : ∀ t : ℕ,
      IsTwoDimAlternance A (altMinU A v (t + 1)) (altMinV A v t) rowSeq colSeq ∧
        (∀ s : Fin k, altMinV A v t (colSeq s) = v (colSeq s)) := fun t ↦ by
    induction t with
    | zero =>
      exact ⟨by simpa only [altMinU_succ, altMinV_zero] using hAlt0, fun _ ↦ by rw [altMinV_zero]⟩
    | succ t ih =>
      obtain ⟨hAlt_mid, hv_next⟩ :=
        isTwoDimAlternance_and_eq_chebyshevPsi_of_isTwoDimAlternance hm hA ih.1
      rw [← altMinV_succ] at hAlt_mid hv_next
      obtain ⟨hAlt_next, -⟩ :=
        isTwoDimAlternance_and_eq_chebyshevPhi_of_isTwoDimAlternance hn hA hAlt_mid
      rw [← altMinU_succ] at hAlt_next
      exact ⟨hAlt_next, fun s ↦ (hv_next s).trans (ih.2 s)⟩
  let s₀ : Fin k := ⟨0, by omega⟩
  have hvs₀_pos : 0 < |v (colSeq s₀)| := abs_pos.mpr (hv.apply_ne_zero (colSeq s₀))
  refine ⟨isBounded_iff_forall_norm_le.mpr ?_, isBounded_iff_forall_norm_le.mpr ?_⟩
  · refine ⟨max ‖v‖ (|v (colSeq s₀)| * (4 * ‖A‖ / colMinGap A)), fun _ ⟨t, ht⟩ ↦ ht ▸ ?_⟩
    cases t with
    | zero => dsimp only; rw [altMinV_zero]; exact le_max_left _ _
    | succ t =>
      have hvt := hA.isChebyshevVec_altMinV hv (t + 1)
      have hdiv_le : ‖altMinV A v (t + 1)‖ / vecAmplitude (altMinV A v (t + 1)) ≤
          |v (colSeq s₀)| :=
        (hinv (t + 1)).2 s₀ ▸ abs_apply_ge_norm_div_vecAmplitude (by omega) hvt (colSeq s₀)
      exact (((div_le_iff₀ (vecAmplitude_pos (by omega) hvt)).mp hdiv_le).trans
        (mul_le_mul_of_nonneg_left (vecAmplitude_altMinV_le hm hn hA hv (by omega))
          hvs₀_pos.le)).trans (le_max_right _ _)
  · refine ⟨2 * ‖A‖ / |v (colSeq s₀)|, fun _ ⟨t, ht⟩ ↦ ht ▸ (le_div_iff₀ hvs₀_pos).mpr ?_⟩
    have hv_ge : |v (colSeq s₀)| ≤ ‖altMinV A v t‖ := (hinv t).2 s₀ ▸
      by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (altMinV A v t) (colSeq s₀)
    have hprod := norm_altMinU_mul_norm_altMinV_sub_one_le hn hA hv (t + 1)
    rw [Nat.add_sub_cancel] at hprod
    exact (mul_le_mul_of_nonneg_left hv_ge (norm_nonneg _)).trans hprod

private lemma sign_mul_self_eq_abs (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
    [rw [Real.sign_of_neg hx, abs_of_neg hx]; simp; rw [Real.sign_of_pos hx, abs_of_pos hx]] <;>
    ring

private lemma sign_mul_abs (x : ℝ) : Real.sign x * |x| = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
    [rw [Real.sign_of_neg hx, abs_of_neg hx]; simp; rw [Real.sign_of_pos hx, abs_of_pos hx]] <;>
    ring

private lemma sign_mul_pos {c : ℝ} (hc : 0 < c) (x : ℝ) : Real.sign (c * x) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc hx), Real.sign_of_neg hx]
  · simp
  · rw [Real.sign_of_pos (mul_pos hc hx), Real.sign_of_pos hx]

private lemma sign_sign (x : ℝ) : Real.sign (Real.sign x) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, Real.sign_of_neg (by norm_num)]
  · simp
  · rw [Real.sign_of_pos hx, Real.sign_of_pos zero_lt_one]

private lemma abs_sign_of_ne_zero {x : ℝ} (hx : x ≠ 0) : |Real.sign x| = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero x hx with h | h <;> rw [h] <;> norm_num

private lemma chebyshevMu_fin_two (a : Fin 2 → ℝ) {v : Fin 2 → ℝ} (hv : IsChebyshevVec v) :
    chebyshevMu a v = (Real.sign (v 0) * a 0 + Real.sign (v 1) * a 1) / (|v 0| + |v 1|) := by
  have hv0 := hv.apply_ne_zero 0; have hv1 := hv.apply_ne_zero 1
  have hden : 0 < |v 0| + |v 1| := add_pos (abs_pos.mpr hv0) (abs_pos.mpr hv1)
  set t := (Real.sign (v 0) * a 0 + Real.sign (v 1) * a 1) / (|v 0| + |v 1|)
  set r₀ := Real.sign (v 0) * (a 0 - t * v 0)
  have hr₀_eq : r₀ = Real.sign (v 0) * a 0 - t * |v 0| := by
    dsimp only [r₀]; rw [mul_sub, ← mul_assoc, mul_comm (Real.sign (v 0)) t, mul_assoc,
      sign_mul_self_eq_abs]
  have hr₁ : Real.sign (v 1) * (a 1 - t * v 1) = -r₀ := by
    rw [mul_sub, ← mul_assoc, mul_comm (Real.sign (v 1)) t, mul_assoc, sign_mul_self_eq_abs, hr₀_eq]
    linarith [div_mul_cancel₀ (Real.sign (v 0) * a 0 + Real.sign (v 1) * a 1) hden.ne']
  have habs0 : |a 0 - t * v 0| = |r₀| := by
    rw [← one_mul |a 0 - t * v 0|, ← abs_sign_of_ne_zero hv0, ← abs_mul]
  have habs1 : |a 1 - t * v 1| = |r₀| := by
    rw [← one_mul |a 1 - t * v 1|, ← abs_sign_of_ne_zero hv1, ← abs_mul, hr₁, abs_neg]
  have hnorm : ‖a - t • v‖ = |r₀| := le_antisymm
    ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j ↦ by
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      fin_cases j <;> [exact habs0.le; exact habs1.le])
    (habs0 ▸ by simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] using
      norm_le_pi_norm (a - t • v) 0)
  symm
  refine (eq_chebyshevMu_iff_exists_alternance (by decide) a hv t).mpr
    ⟨0, 1, by decide, habs0.trans hnorm.symm, habs1.trans hnorm.symm, ?_⟩
  have hm0 : v 0 * (a 0 - t * v 0) = |v 0| * r₀ :=
    (congrArg (· * (a 0 - t * v 0)) (sign_mul_abs (v 0)).symm).trans (by dsimp only [r₀]; ring)
  have hm1 : v 1 * (a 1 - t * v 1) = |v 1| * (-r₀) :=
    (congrArg (· * (a 1 - t * v 1)) (sign_mul_abs (v 1)).symm).trans
      (by rw [mul_comm (Real.sign (v 1)), mul_assoc, hr₁])
  rw [hm0, hm1, sign_mul_pos (abs_pos.mpr hv0), sign_mul_pos (abs_pos.mpr hv1), Real.sign_neg,
    neg_neg]

/-- For a $2 \times 2$ matrix `A` preserving Chebyshev systems and any Chebyshev initial vector
`v₀`, the alternating minimization sequences `altMinU A v₀` and `altMinV A v₀` are stationary from
step `k = 2` onward. -/
theorem altMinU_and_altMinV_eq_of_ge_two_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : PreservesChebyshev A) {v₀ : Fin 2 → ℝ} (hv₀ : IsChebyshevVec v₀) {k : ℕ}
    (hk : 2 ≤ k) :
    altMinU A v₀ k = altMinU A v₀ 2 ∧ altMinV A v₀ k = altMinV A v₀ 2 := by
  let s : SignVec 2 := stabilizedSign A hv₀.toSignVec
  let τ : SignVec 2 := signMapT A s
  have hdepth : depth (signDepDigraph A) ≤ 2 := by
    simpa only [Fintype.card_fin] using depth_le_card (signDepDigraph A)
  have hsignV : ∀ m ≥ 1, ∀ j : Fin 2, Real.sign (altMinV A v₀ m j) = s j := fun m hm j ↦ by
    simpa only [IsChebyshevVec.toSignVec_apply] using congrArg (fun x : SignVec 2 ↦ x j)
      (toSignVec_altMinV_eq_stabilizedSign (by decide) (by decide) hA hv₀ (k := m) (by omega))
  have hsignU : ∀ m ≥ 1, ∀ i : Fin 2, Real.sign (altMinU A v₀ (m + 1) i) = τ i := fun m hm i ↦ by
    have hvm := hA.isChebyshevVec_altMinV hv₀ m
    have hst : hvm.toSignVec = s.isChebyshevVec.toSignVec :=
      (toSignVec_altMinV_eq_stabilizedSign (by decide) (by decide) hA hv₀ (by omega)).trans
        (SignVec.toSignVec_isChebyshevVec s).symm
    have hphi := congrArg (fun x : SignVec 2 ↦ x i)
      (toSignVec_chebyshevPhi_eq_of_toSignVec_eq (by decide) hA hvm s.isChebyshevVec hst)
    have hcoe := congrFun (coe_signMapT_of_preservesChebyshev hA s) i
    rw [chebyshevSign_apply] at hcoe
    simpa only [altMinU_succ, IsChebyshevVec.toSignVec_apply, ← hcoe] using hphi
  let α : ℕ → ℝ := fun m ↦ |altMinV A v₀ m 0| + |altMinV A v₀ m 1|
  let c : Fin 2 → ℝ := fun i ↦ s 0 * A i 0 + s 1 * A i 1
  have hα_pos : ∀ m : ℕ, 0 < α m := fun m ↦
    add_pos (abs_pos.mpr ((hA.isChebyshevVec_altMinV hv₀ m).apply_ne_zero 0))
      (abs_pos.mpr ((hA.isChebyshevVec_altMinV hv₀ m).apply_ne_zero 1))
  have hu_eq : ∀ m ≥ 1, ∀ i : Fin 2, altMinU A v₀ (m + 1) i = c i / α m := fun m hm i ↦ by
    rw [altMinU_succ, chebyshevPhi_apply, chebyshevMu_fin_two (A i)
      (hA.isChebyshevVec_altMinV hv₀ m), hsignV m hm 0, hsignV m hm 1]
  have hτc : ∀ i : Fin 2, τ i * c i = |c i| := fun i ↦ by
    have hs := hsignU 1 le_rfl i
    rw [hu_eq 1 le_rfl i, div_eq_inv_mul, sign_mul_pos (inv_pos.mpr (hα_pos 1))] at hs
    rw [← hs, sign_mul_self_eq_abs]
  have hc_pos : 0 < |c 0| + |c 1| := add_pos_of_pos_of_nonneg (abs_pos.mpr fun h0 ↦
    (hA.isChebyshevVec_altMinU hv₀ 2).apply_ne_zero 0 (by rw [hu_eq 1 le_rfl 0, h0, zero_div]))
    (abs_nonneg _)
  have hα_step : ∀ m ≥ 1, α (m + 1) = α m := fun m hm ↦ by
    have hsum_u : |altMinU A v₀ (m + 1) 0| + |altMinU A v₀ (m + 1) 1| = (|c 0| + |c 1|) / α m := by
      rw [hu_eq m hm 0, hu_eq m hm 1, abs_div, abs_div, abs_of_pos (hα_pos m), add_div]
    have hv_next : ∀ j : Fin 2, altMinV A v₀ (m + 1) j =
        (τ 0 * A 0 j + τ 1 * A 1 j) / ((|c 0| + |c 1|) / α m) := fun j ↦ by
      rw [altMinV_succ, chebyshevPsi_apply, chebyshevMu_fin_two (Aᵀ j)
        (hA.isChebyshevVec_altMinU hv₀ (m + 1)), hsignU m hm 0, hsignU m hm 1, hsum_u]
      simp only [transpose_apply]
    have habs_v : ∀ j : Fin 2, |altMinV A v₀ (m + 1) j| = s j * altMinV A v₀ (m + 1) j :=
      fun j ↦ by rw [← hsignV (m + 1) (by omega) j, sign_mul_self_eq_abs]
    have hnum : s 0 * (τ 0 * A 0 0 + τ 1 * A 1 0) + s 1 * (τ 0 * A 0 1 + τ 1 * A 1 1) =
        |c 0| + |c 1| :=
      (by dsimp only [c]; ring : _ = τ 0 * c 0 + τ 1 * c 1).trans (by rw [hτc 0, hτc 1])
    calc α (m + 1) = s 0 * altMinV A v₀ (m + 1) 0 + s 1 * altMinV A v₀ (m + 1) 1 := by
          simp only [α, habs_v 0, habs_v 1]
      _ = (|c 0| + |c 1|) / ((|c 0| + |c 1|) / α m) := by
          rw [hv_next 0, hv_next 1, ← mul_div_assoc, ← mul_div_assoc, ← add_div, hnum]
      _ = α m := div_div_cancel₀ hc_pos.ne'
  have hα_const : ∀ d : ℕ, α (d + 1) = α 1 := fun d ↦ by
    induction d with
    | zero => rfl
    | succ d ih => exact (hα_step (d + 1) (by omega)).trans ih
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hu_r : altMinU A v₀ (r + 2) = altMinU A v₀ 2 := by
    ext i; rw [hu_eq (r + 1) (by omega) i, hu_eq 1 le_rfl i, hα_const r]
  exact ⟨hu_r, by rw [altMinV_succ, altMinV_succ, hu_r]⟩

/-- For any $2 \times 2$ matrix `A` preserving Chebyshev systems and any Chebyshev initial vector
`v₀`, both alternating minimization sequences `altMinU A v₀` and `altMinV A v₀` converge to
Chebyshev vectors. -/
theorem exists_tendsto_altMin_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : PreservesChebyshev A) {v₀ : Fin 2 → ℝ} (hv₀ : IsChebyshevVec v₀) :
    ∃ (u v : Fin 2 → ℝ),
      IsChebyshevVec u ∧ IsChebyshevVec v ∧
      Filter.Tendsto (altMinU A v₀) Filter.atTop (nhds u) ∧
      Filter.Tendsto (altMinV A v₀) Filter.atTop (nhds v) :=
  ⟨altMinU A v₀ 2, altMinV A v₀ 2, hA.isChebyshevVec_altMinU hv₀ 2,
    hA.isChebyshevVec_altMinV hv₀ 2,
    tendsto_atTop_of_eventually_const fun _ hk ↦
      (altMinU_and_altMinV_eq_of_ge_two_fin_two hA hv₀ hk).1,
    tendsto_atTop_of_eventually_const fun _ hk ↦
      (altMinU_and_altMinV_eq_of_ge_two_fin_two hA hv₀ hk).2⟩

/-- For `1 < n`, the $n \times n$ identity matrix `1` preserves Chebyshev systems. -/
theorem preservesChebyshev_one (hn : 1 < n) :
    PreservesChebyshev (1 : Matrix (Fin n) (Fin n) ℝ) := by
  let I : Matrix (Fin n) (Fin n) ℝ := 1
  have hentry : ∀ i j : Fin n, I i j = if i = j then 1 else 0 := fun _ _ ↦ Matrix.one_apply
  have hrow : ∀ i : Fin n, IsAlternanceFree (I i) := fun i ↦ by
    have hii : |I i i| = 1 := by simp [hentry]
    have hnorm : |I i i| = ‖I i‖ := le_antisymm
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (I i) i)
      ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j ↦ by
        rw [Real.norm_eq_abs, hii, hentry]; split_ifs <;> norm_num)
    refine (isAlternanceFree_def (I i)).mpr ⟨i, hnorm, fun j hj ↦ by_contra fun hne ↦ ?_⟩
    dsimp only at hj; simp [hentry, Ne.symm hne, ← hnorm] at hj
  rw [preservesChebyshev_iff_row_col_isAlternanceFree hn hn, transpose_one]
  exact ⟨hrow, hrow⟩

private lemma chebyshevPhi_one_apply (hn : 1 < n) {v : Fin n → ℝ} (hv : IsChebyshevVec v)
    (i : Fin n) (hne : (Finset.univ.erase i).Nonempty) :
    chebyshevPhi (1 : Matrix (Fin n) (Fin n) ℝ) v i =
      Real.sign (v i) / (|v i| + (Finset.univ.erase i).sup' hne (fun j ↦ |v j|)) := by
  set M := (Finset.univ.erase i).sup' hne (fun j ↦ |v j|)
  obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_sup' hne (fun j ↦ |v j|)
  have hM_eq : M = |v j₀| := hj₀_eq
  have hj₀_ne : j₀ ≠ i := Finset.ne_of_mem_erase hj₀_mem
  have hM_pos : 0 < M := hM_eq.symm ▸ abs_pos.mpr (hv.apply_ne_zero j₀)
  have hden : 0 < |v i| + M := add_pos (abs_pos.mpr (hv.apply_ne_zero i)) hM_pos
  set t := Real.sign (v i) / (|v i| + M)
  set a : Fin n → ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) i
  have hres_i : a i - t * v i = M / (|v i| + M) := by
    have ht_mul : t * v i = |v i| / (|v i| + M) := by
      dsimp only [t]; rw [div_mul_eq_mul_div, sign_mul_self_eq_abs]
    rw [show a i = 1 from one_apply_eq i, ht_mul, ← div_self hden.ne', ← sub_div,
      add_sub_cancel_left]
  have habs_ne : ∀ j : Fin n, j ≠ i → |a j - t * v j| = |v j| / (|v i| + M) := fun j hj ↦ by
    rw [show a j = 0 from one_apply_ne (Ne.symm hj), zero_sub, abs_neg, abs_mul, abs_div,
      abs_sign_of_ne_zero (hv.apply_ne_zero i), abs_of_pos hden, one_div_mul_eq_div]
  have hpos_q : 0 < M / (|v i| + M) := div_pos hM_pos hden
  have hnorm : ‖a - t • v‖ = M / (|v i| + M) := le_antisymm
    ((pi_norm_le_iff_of_nonneg hpos_q.le).mpr fun j ↦ by
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
      by_cases hj : j = i
      · rw [hj, hres_i, abs_of_pos hpos_q]
      · rw [habs_ne j hj]
        exact div_le_div_of_nonneg_right
          (Finset.le_sup' (fun k ↦ |v k|) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)) hden.le)
    (by
      have hi_le : |(a - t • v) i| ≤ ‖a - t • v‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (a - t • v) i
      simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hres_i, abs_of_pos hpos_q] using hi_le)
  rw [chebyshevPhi_apply]; symm
  refine (eq_chebyshevMu_iff_exists_alternance hn a hv t).mpr ⟨i, j₀, hj₀_ne.symm,
    by rw [hres_i, abs_of_pos hpos_q, hnorm],
    by rw [habs_ne j₀ hj₀_ne, ← hM_eq, hnorm], ?_⟩
  have hsq_pos : 0 < v j₀ * v j₀ / (|v i| + M) :=
    div_pos (mul_self_pos.mpr (hv.apply_ne_zero j₀)) hden
  have hj₀_mul : v j₀ * (a j₀ - t * v j₀) = (v j₀ * v j₀ / (|v i| + M)) * (-Real.sign (v i)) := by
    rw [show a j₀ = 0 from one_apply_ne hj₀_ne.symm]; dsimp only [t]; ring
  rw [hres_i, mul_comm (v i), sign_mul_pos hpos_q, hj₀_mul, sign_mul_pos hsq_pos, Real.sign_neg,
    neg_neg, sign_sign]

/-- For `1 < n` and any Chebyshev initial vector `v₀`, both alternating minimization sequences
`altMinU (1 : Matrix (Fin n) (Fin n) ℝ) v₀` and `altMinV (1 : Matrix (Fin n) (Fin n) ℝ) v₀`
converge to Chebyshev vectors. -/
theorem exists_tendsto_altMin_one (hn : 1 < n) {v₀ : Fin n → ℝ} (hv₀ : IsChebyshevVec v₀) :
    ∃ (u v : Fin n → ℝ),
      IsChebyshevVec u ∧ IsChebyshevVec v ∧
      Filter.Tendsto (altMinU (1 : Matrix (Fin n) (Fin n) ℝ) v₀) Filter.atTop (nhds u) ∧
      Filter.Tendsto (altMinV (1 : Matrix (Fin n) (Fin n) ℝ) v₀) Filter.atTop (nhds v) := by
  let I : Matrix (Fin n) (Fin n) ℝ := 1
  have hI : PreservesChebyshev I := preservesChebyshev_one hn
  have hpsi_eq : chebyshevPsi I = chebyshevPhi I := by
    ext u i; rw [chebyshevPsi_eq_chebyshevPhi_transpose, transpose_one]
  let i₀ : Fin n := ⟨0, by omega⟩
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  have herase : ∀ i : Fin n, (Finset.univ.erase i).Nonempty :=
    fun i ↦ Finset.card_pos.mp (by simp; omega)
  let minAbs : (Fin n → ℝ) → ℝ := fun x ↦ Finset.univ.inf' huniv (fun i ↦ |x i|)
  have hmin_pos : ∀ {x : Fin n → ℝ}, IsChebyshevVec x → 0 < minAbs x := fun hx ↦
    (Finset.lt_inf'_iff huniv).mpr fun i _ ↦ abs_pos.mpr (hx.apply_ne_zero i)
  have hmin_le : ∀ x : Fin n → ℝ, minAbs x ≤ ‖x‖ := fun x ↦
    (Finset.inf'_le (fun i : Fin n ↦ |x i|) (Finset.mem_univ i₀)).trans
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i₀)
  have hphi_prop : ∀ {x : Fin n → ℝ} (hx : IsChebyshevVec x),
      (∀ i : Fin n, Real.sign (chebyshevPhi I x i) = Real.sign (x i)) ∧
      (∀ i : Fin n, 1 / (2 * ‖x‖) ≤ |chebyshevPhi I x i| ∧
        |chebyshevPhi I x i| ≤ 1 / (minAbs x + ‖x‖)) ∧
      ‖chebyshevPhi I x‖ = 1 / (minAbs x + ‖x‖) := by
    intro x hx
    have hsum_pos : 0 < minAbs x + ‖x‖ := add_pos (hmin_pos hx) (hx.norm_pos (by omega))
    have hden_bounds : ∀ i : Fin n,
        minAbs x + ‖x‖ ≤ |x i| + (Finset.univ.erase i).sup' (herase i) (fun j ↦ |x j|) ∧
          |x i| + (Finset.univ.erase i).sup' (herase i) (fun j ↦ |x j|) ≤ 2 * ‖x‖ := fun i ↦ by
      set Mi := (Finset.univ.erase i).sup' (herase i) (fun j ↦ |x j|)
      have hxi_le : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
      have hMi_le : Mi ≤ ‖x‖ := (Finset.sup'_le_iff _ _).mpr fun j _ ↦ by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j
      obtain ⟨imax, -, himax⟩ := Finset.exists_mem_eq_sup' huniv (fun j ↦ |x j|)
      have himax_norm : |x imax| = ‖x‖ := le_antisymm
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x imax)
        ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j ↦ by
          rw [Real.norm_eq_abs, ← himax]; exact Finset.le_sup' (fun k ↦ |x k|) (Finset.mem_univ j))
      refine ⟨?_, by linarith⟩
      by_cases h_eq : imax = i
      · obtain ⟨j, hj⟩ := herase i
        have hmin_j := (Finset.inf'_le (fun k ↦ |x k|) (Finset.mem_univ j)).trans
          (Finset.le_sup' (fun k ↦ |x k|) hj)
        rw [h_eq] at himax_norm; linarith
      · have hmax_Mi : ‖x‖ ≤ Mi := himax_norm ▸
          Finset.le_sup' (fun k ↦ |x k|) (Finset.mem_erase.mpr ⟨h_eq, Finset.mem_univ imax⟩)
        linarith [Finset.inf'_le (fun k ↦ |x k|) (Finset.mem_univ i)]
    have habs_phi : ∀ i : Fin n, |chebyshevPhi I x i| =
        1 / (|x i| + (Finset.univ.erase i).sup' (herase i) (fun j ↦ |x j|)) := fun i ↦ by
      rw [chebyshevPhi_one_apply hn hx i (herase i), abs_div,
        abs_sign_of_ne_zero (hx.apply_ne_zero i),
        abs_of_pos (lt_of_lt_of_le hsum_pos (hden_bounds i).1)]
    have hcoord_bd : ∀ i : Fin n, 1 / (2 * ‖x‖) ≤ |chebyshevPhi I x i| ∧
        |chebyshevPhi I x i| ≤ 1 / (minAbs x + ‖x‖) := fun i ↦ by
      rw [habs_phi i]
      exact ⟨one_div_le_one_div_of_le (lt_of_lt_of_le hsum_pos (hden_bounds i).1)
        (hden_bounds i).2, one_div_le_one_div_of_le hsum_pos (hden_bounds i).1⟩
    refine ⟨fun i ↦ ?_, hcoord_bd, le_antisymm ?_ ?_⟩
    · rw [chebyshevPhi_one_apply hn hx i (herase i), div_eq_inv_mul,
        sign_mul_pos (inv_pos.mpr (lt_of_lt_of_le hsum_pos (hden_bounds i).1)), sign_sign]
    · exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
        rw [Real.norm_eq_abs]; exact (hcoord_bd i).2
    · obtain ⟨imin, -, himin⟩ := Finset.exists_mem_eq_inf' huniv (fun j ↦ |x j|)
      have himin' : minAbs x = |x imin| := himin
      have hMi_le : (Finset.univ.erase imin).sup' (herase imin) (fun j ↦ |x j|) ≤ ‖x‖ :=
        (Finset.sup'_le_iff _ _).mpr fun j _ ↦ by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j
      have hi_le : |chebyshevPhi I x imin| ≤ ‖chebyshevPhi I x‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (chebyshevPhi I x) imin
      rw [habs_phi imin] at hi_le
      exact (one_div_le_one_div_of_le
        (lt_of_lt_of_le hsum_pos (hden_bounds imin).1) (by linarith)).trans hi_le
  let a : ℕ → ℝ := fun k ↦ minAbs (altMinV I v₀ k)
  let b : ℕ → ℝ := fun k ↦ ‖altMinV I v₀ k‖
  have hstep : ∀ k : ℕ, (a k + b k) / 2 ≤ a (k + 1) ∧ b (k + 1) ≤ b k := fun k ↦ by
    have hvk := hI.isChebyshevVec_altMinV hv₀ k
    obtain ⟨-, hu_bd, hu_norm⟩ := hphi_prop hvk
    rw [← altMinU_succ] at hu_bd hu_norm
    obtain ⟨-, hv_bd, hv_norm⟩ := hphi_prop (hI.isChebyshevVec_altMinU hv₀ (k + 1))
    have hv_eq : altMinV I v₀ (k + 1) = chebyshevPhi I (altMinU I v₀ (k + 1)) := by
      rw [altMinV_succ, hpsi_eq]
    rw [← hv_eq] at hv_bd hv_norm
    have hak_pos : 0 < a k := hmin_pos hvk
    have hab : a k ≤ b k := hmin_le _
    have hbk_pos : 0 < b k := lt_of_lt_of_le hak_pos hab
    have hu_min : 1 / (2 * b k) ≤ minAbs (altMinU I v₀ (k + 1)) :=
      (Finset.le_inf'_iff _ _).mpr fun i _ ↦ (hu_bd i).1
    have hu_norm_ge : 1 / (2 * b k) ≤ ‖altMinU I v₀ (k + 1)‖ :=
      hu_norm ▸ one_div_le_one_div_of_le (by linarith) (by linarith)
    refine ⟨(Finset.le_inf'_iff _ _).mpr fun i _ ↦ ?_, ?_⟩
    · have h1 := (hv_bd i).1; rw [hu_norm] at h1
      change 1 / (2 * (1 / (a k + b k))) ≤ |altMinV I v₀ (k + 1) i| at h1
      have hpos_ab : a k + b k ≠ 0 := by linarith
      have h2 : 1 / (2 * (1 / (a k + b k))) = (a k + b k) / 2 := by field_simp [hpos_ab]
      linarith
    · change ‖altMinV I v₀ (k + 1)‖ ≤ b k; rw [hv_norm]
      have hhalf : 1 / (2 * b k) + 1 / (2 * b k) = 1 / b k := by field_simp [hbk_pos.ne']; ring
      exact (one_div_le_one_div_of_le (div_pos one_pos hbk_pos) (by linarith)).trans
        (by rw [one_div_one_div])
  have ha_mono : Monotone a := monotone_nat_of_le_succ fun k ↦ by
    linarith [(hstep k).1, hmin_le (altMinV I v₀ k)]
  have hb_anti : Antitone b := antitone_nat_of_succ_le fun k ↦ (hstep k).2
  have ha_bdd : BddAbove (Set.range a) :=
    ⟨b 0, Set.forall_mem_range.mpr fun k ↦ (hmin_le _).trans (hb_anti (Nat.zero_le k))⟩
  set c : ℝ := ⨆ k, a k
  have hc_pos : 0 < c := lt_of_lt_of_le
    (by dsimp only [a]; rw [altMinV_zero]; exact hmin_pos hv₀) (le_ciSup ha_bdd 0)
  have ha_lim : Filter.Tendsto a Filter.atTop (nhds c) := tendsto_atTop_ciSup ha_mono ha_bdd
  have hdiff_le : ∀ k : ℕ, b k - a k ≤ (b 0 - a 0) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : b (k + 1) - a (k + 1) ≤ (b k - a k) / 2 := by linarith [(hstep k).1, (hstep k).2]
      linarith [show (b 0 - a 0) * (1 / 2 : ℝ) ^ k / 2 = (b 0 - a 0) * (1 / 2 : ℝ) ^ (k + 1) by
        rw [pow_succ]; ring]
  have hdiff_lim : Filter.Tendsto (fun k ↦ b k - a k) Filter.atTop (nhds 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (b 0 - a 0)
    rw [mul_zero] at hpow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun k ↦ sub_nonneg.mpr (hmin_le _)) hdiff_le
  have hb_lim : Filter.Tendsto b Filter.atTop (nhds c) := by
    simpa only [add_zero, add_sub_cancel] using ha_lim.add hdiff_lim
  have hsignV : ∀ k : ℕ, ∀ i : Fin n, Real.sign (altMinV I v₀ k i) = Real.sign (v₀ i) := fun k ↦ by
    induction k with
    | zero => intro _; rw [altMinV_zero]
    | succ k ih => intro i; rw [altMinV_succ, hpsi_eq, altMinU_succ,
        (hphi_prop (hI.chebyshevPhi (hI.isChebyshevVec_altMinV hv₀ k))).1 i,
        (hphi_prop (hI.isChebyshevVec_altMinV hv₀ k)).1 i, ih i]
  let vLim : Fin n → ℝ := fun i ↦ Real.sign (v₀ i) * c
  let uLim : Fin n → ℝ := fun i ↦ Real.sign (v₀ i) * (1 / (2 * c))
  refine ⟨uLim, vLim, (isChebyshevVec_def uLim).mpr fun i ↦
      mul_ne_zero (Real.sign_eq_zero_iff.not.mpr (hv₀.apply_ne_zero i)) (by positivity),
    (isChebyshevVec_def vLim).mpr fun i ↦
      mul_ne_zero (Real.sign_eq_zero_iff.not.mpr (hv₀.apply_ne_zero i)) hc_pos.ne',
    tendsto_pi_nhds.mpr fun i ↦ ?_, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
  · refine (Filter.tendsto_add_atTop_iff_nat 1).mp ?_
    have hlow : Filter.Tendsto (fun k ↦ 1 / (2 * b k)) Filter.atTop (nhds (1 / (2 * c))) :=
      tendsto_const_nhds.div (hb_lim.const_mul 2) (by positivity)
    have hhigh : Filter.Tendsto (fun k ↦ 1 / (a k + b k)) Filter.atTop (nhds (1 / (2 * c))) := by
      convert tendsto_const_nhds.div (ha_lim.add hb_lim) (by linarith) using 2; ring
    have hbd_u : ∀ k : ℕ, 1 / (2 * b k) ≤ |altMinU I v₀ (k + 1) i| ∧
        |altMinU I v₀ (k + 1) i| ≤ 1 / (a k + b k) := fun k ↦ by
      rw [altMinU_succ]; exact (hphi_prop (hI.isChebyshevVec_altMinV hv₀ k)).2.1 i
    have habs_u : Filter.Tendsto (fun k ↦ |altMinU I v₀ (k + 1) i|) Filter.atTop
        (nhds (1 / (2 * c))) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh (fun k ↦ (hbd_u k).1)
        (fun k ↦ (hbd_u k).2)
    have hsu : ∀ k : ℕ, altMinU I v₀ (k + 1) i = Real.sign (v₀ i) * |altMinU I v₀ (k + 1) i| :=
      fun k ↦ (sign_mul_abs _).symm.trans (by
        rw [altMinU_succ, (hphi_prop (hI.isChebyshevVec_altMinV hv₀ k)).1 i, hsignV k i])
    simpa only [← hsu] using habs_u.const_mul (Real.sign (v₀ i))
  · have habs_v := tendsto_of_tendsto_of_tendsto_of_le_of_le ha_lim hb_lim
      (fun k ↦ Finset.inf'_le (fun j ↦ |altMinV I v₀ k j|) (Finset.mem_univ i))
      (fun k ↦ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (altMinV I v₀ k) i)
    have hsv : ∀ k : ℕ, altMinV I v₀ k i = Real.sign (v₀ i) * |altMinV I v₀ k i| :=
      fun k ↦ (sign_mul_abs _).symm.trans (by rw [hsignV k i])
    simpa only [← hsv] using habs_v.const_mul (Real.sign (v₀ i))

end AntipodalAndBoundedness

end Matrix

end Papers.arxiv_2212_01438

end
