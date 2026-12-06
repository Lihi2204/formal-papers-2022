module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Almaraz, Piotr Kalita, José A. Langa,
   Fernando Soler-Toscano, "Structural stability of invasion graphs for Lotka--Volterra
   systems", arXiv:2209.09802, https://arxiv.org/abs/2209.09802. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09802.InvasionDefs

import PaperLib.Optimization.Complementarity.PositivelyBounded
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2209_09802.InvariantManifolds

/-! # Invasion Graphs, Information Structures, and Heteroclinic Attractor Equivalence
Formalizes the equivalence between `invasionDigraph`, `informationStructureDigraph`, and
`attractorConnectionDigraph` (Lemma 16, Theorem 18, Corollary 22, Theorem 23, Corollary 24), the
invasion-rate sign invariance bridge, conditional gradient-attractor structure, and cooperative
acyclicity under standard Lean axioms (`ecology_v03_03_24_submit_PK.tex`, `arXiv:2209.09802v6`). -/

public section
namespace Papers.arxiv_2209_09802
open Filter Function Matrix MeasureTheory Metric Set Topology
open scoped ContDiff NNReal
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private lemma extendByZero_subvector_of_eq_zero {u : ι → ℝ} {K : Finset ι}
    (h0 : ∀ i ∉ K, u i = 0) : extendByZero K (subvector u K) = u := by
  classical
  ext i; exact if hi : i ∈ K then by simp [hi] else by
    rw [extendByZero_apply_of_notMem _ hi, h0 i hi]
/-! ### 1. Bounded Complete Trajectories and Global Attractor Membership -/
private lemma isBounded_image_Ici_of_continuous_tendsto {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {u : E} (hf : Continuous f) (hlim : Tendsto f atTop (𝓝 u)) :
    Bornology.IsBounded (f '' Ici 0) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim 1 one_pos)
  refine (((isCompact_Icc (a := 0) (b := max T 0)).image hf).isBounded.union
    (isBounded_ball (x := u) (r := 1))).subset fun _ ⟨t, ht, hft⟩ ↦ hft ▸ if htT : T ≤ t then
      Or.inr (hT t htT) else Or.inl ⟨t, ⟨mem_Ici.mp ht, (not_le.mp htT).le.trans (le_max_left T 0)⟩,
        rfl⟩
omit [DecidableEq ι] in
/-- Any complete Lotka–Volterra trajectory converging to limits at `-∞` and `+∞` is bounded. -/
theorem isBounded_range_of_isLVCompleteTrajectory_tendsto {A : Matrix ι ι ℝ} {b : ι → ℝ}
    {γ : ℝ → ι → ℝ} {u₁ u₂ : ι → ℝ} (hγ : IsLVCompleteTrajectory A b γ)
    (hbot : Tendsto γ atBot (𝓝 u₁)) (htop : Tendsto γ atTop (𝓝 u₂)) :
    Bornology.IsBounded (Set.range γ) := by
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦
    ((Eq.mp (isLVCompleteTrajectory_def A b γ) hγ).2 t).continuousAt
  refine ((isBounded_image_Ici_of_continuous_tendsto (hc.comp continuous_neg)
    (hbot.comp tendsto_neg_atTop_atBot)).union
    (isBounded_image_Ici_of_continuous_tendsto hc htop)).subset fun _ ⟨t, hgt⟩ ↦ hgt ▸
      (le_total t 0).elim (fun ht ↦ Or.inl ⟨-t, neg_nonneg.mpr ht, by simp⟩) fun ht ↦
        Or.inr ⟨t, ht, rfl⟩
/-- Every bounded complete trajectory of a Volterra–Lyapunov stable system lies in
`lvGlobalAttractor A b hA`. -/
theorem range_subset_lvGlobalAttractor_of_bounded_isLVCompleteTrajectory {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) {b : ι → ℝ} {γ : ℝ → ι → ℝ}
    (hγ : IsLVCompleteTrajectory A b γ) (hbdd : Bornology.IsBounded (Set.range γ)) :
    ∀ t : ℝ, (⟨γ t, (Eq.mp (isLVCompleteTrajectory_def A b γ) hγ).1 t⟩ : nonnegCone ι) ∈
      lvGlobalAttractor A b hA := by
  let γc : ℝ → nonnegCone ι := fun t ↦ ⟨γ t, (Eq.mp (isLVCompleteTrajectory_def A b γ) hγ).1 t⟩
  have hγ_ct := (isLVCompleteTrajectory_iff_isCompleteTrajectory_lvSemiflow hA b γc).mpr hγ
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbdd; have hbdd_c := (Metric.isBounded_iff
    (s := Set.range γc)).mpr ⟨C, by rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩; exact hC ⟨s, rfl⟩ ⟨t, rfl⟩⟩
  exact fun t ↦ (lvGlobalAttractor_isCompactGlobalAttractor
    hA b).isGlobalAttractor.range_subset_of_isCompleteTrajectory hγ_ct hbdd_c ⟨t, rfl⟩

/-! ### 2. Hofbauer's Lemma and Outer Inclusion -/
private lemma hofbauer_pos_atBot {A : Matrix ι ι ℝ} {b : ι → ℝ} {γ : ℝ → ι → ℝ} {u₁ u₂ : ι → ℝ}
    (hγ : IsLVCompleteTrajectory A b γ) (hbot : Tendsto γ atBot (𝓝 u₁))
    (htop : Tendsto γ atTop (𝓝 u₂)) (hne₁ : ∀ j ∉ supportFinset u₁, b j + (A *ᵥ u₁) j ≠ 0) :
    ∀ i ∈ supportFinset u₂ \ supportFinset u₁, 0 < b i + (A *ᵥ u₁) i := by
  rcases Eq.mp (isLVCompleteTrajectory_def A b γ) hγ with ⟨hγ_nn, hγ_der⟩
  have hu₁_nn := (isClosed_nonnegCone ι).mem_of_tendsto hbot (Filter.Eventually.of_forall hγ_nn)
  have hγ_w (t) (_ : t ∈ (univ : Set ℝ)) := (hγ_der t).hasDerivWithinAt (s := univ)
  intro i hi; rcases Finset.mem_sdiff.mp hi with ⟨hi₂, hi₁⟩
  have hu₁_0 := le_antisymm (not_lt.mp fun hp ↦ hi₁ (mem_supportFinset_iff.mpr hp)) (hu₁_nn i)
  obtain ⟨t₀, ht₀⟩ := ((tendsto_order.mp (((continuous_apply i).tendsto u₂).comp htop)).1 0
    (mem_supportFinset_iff.mp hi₂)).exists; have hpos_all (t : ℝ) : 0 < γ t i :=
    (lv_coord_pos_iff convex_univ hγ_w (mem_univ t₀) (mem_univ t) i).mpr ht₀
  by_contra hnp; have hrc : Continuous (fun v : ι → ℝ ↦ b i + (A *ᵥ v) i) :=
    continuous_const.add ((continuous_apply i).comp A.mulVecLin.toContinuousLinearMap.continuous)
  obtain ⟨T, hT⟩ := eventually_atBot.mp ((tendsto_order.mp ((hrc.tendsto u₁).comp hbot)).2 0
    (lt_of_le_of_ne (not_lt.mp hnp) (hne₁ i hi₁)))
  have hle_T (t) (ht : t ≤ T) : γ T i ≤ γ t i := by
    rw [lv_coord_eq_mul_exp_integral convex_univ hγ_w (mem_univ t) (mem_univ T) i]
    have h0 : 0 ≤ ∫ s in t..T, -(b i + (A *ᵥ γ s) i) :=
      intervalIntegral.integral_nonneg ht fun s hs ↦ neg_nonneg.mpr (hT s hs.2).le
    rw [intervalIntegral.integral_neg] at h0
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonneg.mp h0))
      (hγ_nn t i)).trans_eq (mul_one _)
  linarith [hpos_all T,
    ge_of_tendsto (((continuous_apply i).tendsto u₁).comp hbot) (eventually_atBot.mpr ⟨T, hle_T⟩)]
/-- General Hofbauer–Schreiber sign conditions along a heteroclinic Lotka–Volterra trajectory. -/
theorem hofbauer_invasion_signs_of_heteroclinic {A : Matrix ι ι ℝ} {b : ι → ℝ} {γ : ℝ → ι → ℝ}
    {u₁ u₂ : ι → ℝ} (hγ : IsLVCompleteTrajectory A b γ) (hbot : Tendsto γ atBot (𝓝 u₁))
    (htop : Tendsto γ atTop (𝓝 u₂)) (hne₁ : ∀ j ∉ supportFinset u₁, b j + (A *ᵥ u₁) j ≠ 0)
    (hne₂ : ∀ j ∉ supportFinset u₂, b j + (A *ᵥ u₂) j ≠ 0) :
    (∀ i ∈ supportFinset u₂ \ supportFinset u₁, 0 < b i + (A *ᵥ u₁) i) ∧
      (∀ i ∈ supportFinset u₁ \ supportFinset u₂, b i + (A *ᵥ u₂) i < 0) := by
  refine ⟨hofbauer_pos_atBot hγ hbot htop hne₁, fun i hi ↦ ?_⟩
  rcases Eq.mp (isLVCompleteTrajectory_def A b γ) hγ with ⟨hγ_nn, hγ_der⟩
  have hrev : IsLVCompleteTrajectory (-A) (-b) (fun t ↦ γ (-t)) := by
    rw [isLVCompleteTrajectory_def]; refine ⟨fun t ↦ hγ_nn (-t), fun t ↦ ?_⟩
    refine ((hγ_der (-t)).scomp t (hasDerivAt_id' t).neg).congr_deriv (funext fun j ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, lvField_apply, Pi.neg_apply, Matrix.neg_mulVec]; ring
  have hpos_rev := hofbauer_pos_atBot hrev (htop.comp tendsto_neg_atBot_atTop)
    (hbot.comp tendsto_neg_atTop_atBot) (fun j hj ↦ by
      simp only [Pi.neg_apply, Matrix.neg_mulVec, ← neg_add, neg_ne_zero]; exact hne₂ j hj) i hi
  simp only [Pi.neg_apply, Matrix.neg_mulVec] at hpos_rev; linarith
private lemma eq_equilibriumOfCommunity_of_det_ne_zero {A : Matrix ι ι ℝ} {b u : ι → ℝ}
    {I : Finset ι} (hdet : (principalSubmatrix A I).det ≠ 0) (hu_nn : u ∈ nonnegCone ι)
    (hu_eq : lvField A b u = 0) (hsupp : supportFinset u = I) :
    u = equilibriumOfCommunity A b I := by
  subst hsupp; let J := supportFinset u
  have hu_ext := (extendByZero_subvector_of_eq_zero (K := J) fun i hi ↦
    le_antisymm (not_lt.mp fun hp ↦ hi (mem_supportFinset_iff.mpr hp)) (hu_nn i)).symm
  have hsys : principalSubmatrix A J *ᵥ subvector u J = -subvector b J := funext fun ⟨i, hi⟩ ↦ by
    have h0 := (mul_eq_zero.mp (congrFun hu_eq i)).resolve_left (mem_supportFinset_iff.mp hi).ne'
    rw [show (principalSubmatrix A J *ᵥ subvector u J) ⟨i, hi⟩ = (A *ᵥ u) i by
      rw [← mulVec_extendByZero_of_mem A J (subvector u J) hi, ← hu_ext],
      Pi.neg_apply, subvector_apply]; linarith
  have hsol : subvector u J = -((principalSubmatrix A J)⁻¹ *ᵥ subvector b J) := by
    rw [← Matrix.one_mulVec (subvector u J),
      ← Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), ← Matrix.mulVec_mulVec, hsys,
      Matrix.mulVec_neg]
  exact hu_ext.trans (by rw [hsol, ← equilibriumOfCommunity_def])
/-- Hofbauer's heteroclinic edge lemma for admissible endpoints `I₁` and `I₂` whose principal
submatrices `A(I₁)` and `A(I₂)` are nonsingular. -/
theorem hofbauer_lemma_gradient {A : Matrix ι ι ℝ} {b : ι → ℝ} {I₁ I₂ : Finset ι} {γ : ℝ → ι → ℝ}
    (hdet₁ : (principalSubmatrix A I₁).det ≠ 0) (hdet₂ : (principalSubmatrix A I₂).det ≠ 0)
    (hI₁ : I₁ ∈ admissibleCommunities A b) (hI₂ : I₂ ∈ admissibleCommunities A b) (hne : I₁ ≠ I₂)
    (hγ : IsLVCompleteTrajectory A b γ)
    (hbot : Tendsto γ atBot (𝓝 (equilibriumOfCommunity A b I₁)))
    (htop : Tendsto γ atTop (𝓝 (equilibriumOfCommunity A b I₂)))
    (hhyp₁ : ∀ i ∉ I₁, invasionRate A b I₁ i ≠ 0) (hhyp₂ : ∀ i ∉ I₂, invasionRate A b I₂ i ≠ 0) :
    (invasionDigraph A b).Adj I₁ I₂ := by
  obtain ⟨u₁, hu₁_nn, hu₁_eq, hu₁_supp⟩ :=
    isAdmissibleCommunity_iff.mp (mem_admissibleCommunities_iff.mp hI₁)
  obtain ⟨u₂, hu₂_nn, hu₂_eq, hu₂_supp⟩ :=
    isAdmissibleCommunity_iff.mp (mem_admissibleCommunities_iff.mp hI₂)
  have hsupp₁ : supportFinset (equilibriumOfCommunity A b I₁) = I₁ :=
    eq_equilibriumOfCommunity_of_det_ne_zero hdet₁ hu₁_nn hu₁_eq hu₁_supp ▸ hu₁_supp
  have hsupp₂ : supportFinset (equilibriumOfCommunity A b I₂) = I₂ :=
    eq_equilibriumOfCommunity_of_det_ne_zero hdet₂ hu₂_nn hu₂_eq hu₂_supp ▸ hu₂_supp
  have hsigns := hofbauer_invasion_signs_of_heteroclinic hγ hbot htop
    (fun j hj ↦ by rw [hsupp₁] at hj; rw [← invasionRate_def]; exact hhyp₁ j hj)
    (fun j hj ↦ by rw [hsupp₂] at hj; rw [← invasionRate_def]; exact hhyp₂ j hj)
  rw [hsupp₁, hsupp₂] at hsigns; exact invasionDigraph_adj_iff.mpr ⟨hI₁, hI₂, hne,
    fun i hi ↦ by rw [invasionRate_def]; exact hsigns.1 i hi,
    fun i hi ↦ by rw [invasionRate_def]; exact hsigns.2 i hi⟩
private lemma hyperbolic_equilibrium_data {A : Matrix ι ι ℝ} {b u : ι → ℝ}
    (hu_nn : u ∈ nonnegCone ι) (hu_eq : lvField A b u = 0)
    (hhyp : (lvJacobianMatrix A b u).IsSpectrallyHyperbolic) :
    let I := supportFinset u
    (principalSubmatrix A I).det ≠ 0 ∧ I ∈ admissibleCommunities A b ∧
      u = equilibriumOfCommunity A b I ∧ ∀ j ∉ I, invasionRate A b I j ≠ 0 := by
  intro I
  have hu_on : ∀ i ∈ I, b i + (A *ᵥ u) i = 0 := fun i hi ↦
    (mul_eq_zero.mp (congrFun hu_eq i)).resolve_left (mem_supportFinset_iff.mp hi).ne'
  have hu_off : ∀ i ∉ I, u i = 0 := fun i hi ↦
    le_antisymm (not_lt.mp fun hp ↦ hi (mem_supportFinset_iff.mpr hp)) (hu_nn i)
  have hchar : (lvJacobianMatrix A b u).charpoly =
      (lvBlock11 A u I).charpoly *
        ∏ j : {k : ι // k ∉ I}, (Polynomial.X - Polynomial.C (b j.1 + (A *ᵥ u) j.1)) := by
    have hre := lvJacobianMatrix_reindex_equilibrium hu_on hu_off
    rw [← Matrix.charpoly_reindex (communityEquiv I), hre,
      Matrix.charpoly_fromBlocks_zero₂₁, lvBlock22_def, Matrix.charpoly_diagonal]
  have haeval0 : Polynomial.aeval (0 : ℂ) (lvJacobianMatrix A b u).charpoly ≠ 0 := fun h0 ↦
    Matrix.isSpectrallyHyperbolic_iff.mp hhyp 0 h0 Complex.zero_re
  rw [hchar, map_mul, mul_ne_zero_iff] at haeval0
  have hB11_eval : (lvBlock11 A u I).charpoly.eval 0 ≠ 0 := fun h0 ↦ haeval0.1 <| by
    have hcast : Polynomial.aeval (algebraMap ℝ ℂ (0 : ℝ)) (lvBlock11 A u I).charpoly =
        algebraMap ℝ ℂ ((lvBlock11 A u I).charpoly.eval 0) := by
      rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
        Polynomial.eval₂_id]
    simpa [h0] using hcast
  have hB11_det : (lvBlock11 A u I).det ≠ 0 := by
    intro hdet0; apply hB11_eval
    rw [Matrix.eval_charpoly (lvBlock11 A u I) 0, map_zero, zero_sub, Matrix.det_neg, hdet0,
      mul_zero]
  have hdet : (principalSubmatrix A I).det ≠ 0 := by
    rw [lvBlock11_def, Matrix.det_mul] at hB11_det; exact right_ne_zero_of_mul hB11_det
  have hu_comm : u = equilibriumOfCommunity A b I :=
    eq_equilibriumOfCommunity_of_det_ne_zero hdet hu_nn hu_eq rfl
  have hI_adm : I ∈ admissibleCommunities A b :=
    mem_admissibleCommunities_iff.mpr (isAdmissibleCommunity_iff.mpr ⟨u, hu_nn, hu_eq, rfl⟩)
  refine ⟨hdet, hI_adm, hu_comm, fun j hj hrate ↦ haeval0.2 ?_⟩
  rw [map_prod, Finset.prod_eq_zero_iff]
  refine ⟨⟨j, hj⟩, Finset.mem_univ _, ?_⟩
  rw [invasionRate_def, ← hu_comm] at hrate; simp [hrate]
/-- Hofbauer's heteroclinic edge lemma for spectrally hyperbolic Lotka–Volterra equilibria,
without any separate nonsingularity assumption on principal submatrices of `A`. -/
theorem hofbauer_lemma_gradient_of_isSpectrallyHyperbolic {A : Matrix ι ι ℝ} {b : ι → ℝ}
    {u₁ u₂ : ι → ℝ} {γ : ℝ → ι → ℝ} (hu₁_nn : u₁ ∈ nonnegCone ι) (hu₁_eq : lvField A b u₁ = 0)
    (hhyp₁ : (lvJacobianMatrix A b u₁).IsSpectrallyHyperbolic) (hu₂_nn : u₂ ∈ nonnegCone ι)
    (hu₂_eq : lvField A b u₂ = 0) (hhyp₂ : (lvJacobianMatrix A b u₂).IsSpectrallyHyperbolic)
    (hne : u₁ ≠ u₂) (hγ : IsLVCompleteTrajectory A b γ) (hbot : Tendsto γ atBot (𝓝 u₁))
    (htop : Tendsto γ atTop (𝓝 u₂)) :
    (invasionDigraph A b).Adj (supportFinset u₁) (supportFinset u₂) := by
  obtain ⟨hdet₁, hI₁, hu₁_comm, hrate₁⟩ := hyperbolic_equilibrium_data hu₁_nn hu₁_eq hhyp₁
  obtain ⟨hdet₂, hI₂, hu₂_comm, hrate₂⟩ := hyperbolic_equilibrium_data hu₂_nn hu₂_eq hhyp₂
  have hneI : supportFinset u₁ ≠ supportFinset u₂ := fun h ↦
    hne (hu₁_comm.trans (h ▸ hu₂_comm.symm))
  exact hofbauer_lemma_gradient hdet₁ hdet₂ hI₁ hI₂ hneI hγ
    (hu₁_comm ▸ hbot) (hu₂_comm ▸ htop) hrate₁ hrate₂
private lemma continuousAt_gohTakeuchiLyapunov_self {α : Type*} [Fintype α] (h ustar : α → ℝ) :
    ContinuousAt (gohTakeuchiLyapunov h ustar) ustar := by
  classical
  rw [funext (gohTakeuchiLyapunov_def h ustar)]; refine Finset.induction_on Finset.univ
    (by simp only [Finset.sum_empty]; exact continuousAt_const) fun k s hk ih ↦ ?_
  simp only [Finset.sum_insert hk]; refine (continuousAt_const.mul ?_).add ih
  have hck : ContinuousAt (fun w : α → ℝ ↦ w k) ustar := (continuous_apply k).continuousAt
  split_ifs with hk₀
  · exact (hck.sub continuousAt_const).sub
      (continuousAt_const.mul ((hck.div_const (ustar k)).log (div_ne_zero hk₀.ne' hk₀.ne')))
  · exact hck
/-- Every homoclinic complete trajectory of a Volterra–Lyapunov stable system is constant. -/
theorem eq_const_of_homoclinic_vlStable {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable)
    {b : ι → ℝ} {γ : ℝ → ι → ℝ} {u : ι → ℝ} (hγ : IsLVCompleteTrajectory A b γ)
    (hbot : Tendsto γ atBot (𝓝 u)) (htop : Tendsto γ atTop (𝓝 u)) : ∀ t : ℝ, γ t = u := by
  rcases Eq.mp (isLVCompleteTrajectory_def A b γ) hγ with ⟨hγ_nn, hγ_der⟩
  let K : Finset ι := supportFinset (γ 0)
  have hsupp (t : ℝ) : supportFinset (γ t) = K := lv_supportFinset_eq convex_univ
    (fun s _ ↦ (hγ_der s).hasDerivWithinAt) (mem_univ 0) (mem_univ t)
  have hu : u = subcommunityGASS A b hA K := tendsto_nhds_unique htop
    ((tendsto_lvSol_subcommunityGASS b hA (hγ_nn 0) rfl).congr' (eventually_atTop.mpr ⟨0,
      fun s hs ↦ (lvSol_eq_of_hasDerivWithinAt hA (hγ_nn 0) rfl
        (fun τ _ ↦ (hγ_der τ).hasDerivWithinAt) hs).symm⟩))
  let AK := principalSubmatrix A K; let bK := subvector b K
  let hAK := appendixC_vlStable_principalSubmatrix hA K
  let gstar : K → ℝ := gassOf AK bK hAK; let γK : ℝ → K → ℝ := fun t ↦ subvector (γ t) K
  have hγ_ext (t : ℝ) : extendByZero K (γK t) = γ t := extendByZero_subvector_of_eq_zero
    fun i hi ↦ le_antisymm (not_lt.mp fun hp ↦ (hsupp t ▸ hi) (mem_supportFinset_iff.mpr hp))
      (hγ_nn t i)
  have hγK_cone (t : ℝ) : γK t ∈ posConeOn (supportFinset gstar : Set K) :=
    ⟨fun k ↦ ((mem_supportFinset_iff (x := γ t)).mp ((hsupp t).symm ▸ k.2)).le,
      fun k _ ↦ (mem_supportFinset_iff (x := γ t)).mp ((hsupp t).symm ▸ k.2)⟩
  have hγK_der (t : ℝ) : HasDerivAt γK (lvField AK bK (γK t)) t := hasDerivAt_pi.mpr fun k ↦ by
    have hf_eq : lvField A b (γ t) k.1 = lvField AK bK (γK t) k := by
      conv_lhs => rw [← hγ_ext t, lvField_extendByZero]; exact extendByZero_apply_of_mem _ k.2
    simpa only [γK, subvector_apply, hf_eq] using (hasDerivAt_pi.mp (hγ_der t)) k.1
  have hγK_shift (t₀ s : ℝ) (hs : 0 ≤ s) :
      γK (t₀ + s) = lvSol AK bK hAK (γK t₀) (hγK_cone t₀).1 s :=
    lvSol_eq_of_hasDerivWithinAt hAK (hγK_cone t₀).1 (δ := fun τ ↦ γK (t₀ + τ)) (by simp)
      (fun τ _ ↦ by simpa only [Function.comp_def, one_smul] using
        ((hγK_der (t₀ + τ)).scomp τ ((hasDerivAt_id' τ).const_add t₀)).hasDerivWithinAt) hs
  obtain ⟨h, hh, hP⟩ := Matrix.isVolterraLyapunovStable_iff.mp hAK
  obtain ⟨μ, hμ, hcoerc⟩ := exists_pos_dotProduct_mulVec_ge_sum_sq hP
  let φ : ℝ → ℝ := fun t ↦ gohTakeuchiLyapunov h gstar (γK t)
  have hφ_anti : Antitone φ := fun t₁ t₂ ht ↦ by
    let V := fun s ↦ gohTakeuchiLyapunov h gstar (lvSol AK bK hAK (γK t₁) (hγK_cone t₁).1 s)
    have hVd (s) (hs : 0 ≤ s) :=
      gohTakeuchiLyapunov_deriv_le hAK (fun k ↦ (hh k).le) hcoerc (hγK_cone t₁) hs
    have hantiV := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s hs ↦ (hVd s hs).1.continuousAt.continuousWithinAt)
      (fun s hs ↦ (hVd s (interior_subset hs)).1.hasDerivWithinAt) fun s hs ↦
        (hVd s (interior_subset hs)).2.trans
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hV_sub : V (t₂ - t₁) = φ t₂ := by
      dsimp [V, φ]; rw [← hγK_shift t₁ (t₂ - t₁) (sub_nonneg.mpr ht), add_sub_cancel]
    have hV_0 : V 0 = φ t₁ := by dsimp [V, φ]; rw [lvSol_zero]
    exact hV_sub ▸ hV_0 ▸ hantiV (mem_Ici.mpr le_rfl) (sub_nonneg.mpr ht) (sub_nonneg.mpr ht)
  have hγK_bot : Tendsto γK atBot (𝓝 gstar) := by
    rw [show gstar = subvector u K by rw [hu, subcommunityGASS_def, subvector_extendByZero],
      tendsto_pi_nhds]; exact fun k ↦ ((continuous_apply k.1).tendsto u).comp hbot
  have hφ_bot : Tendsto φ atBot (𝓝 0) := by
    have h1 := (continuousAt_gohTakeuchiLyapunov_self h gstar).tendsto.comp hγK_bot
    rwa [gohTakeuchiLyapunov_self (gassOf_mem_nonnegCone hAK bK)] at h1
  have hφ_zero (t : ℝ) : φ t = 0 :=
    le_antisymm (ge_of_tendsto hφ_bot (eventually_atBot.mpr ⟨t, fun _ hs ↦ hφ_anti hs⟩))
      (gohTakeuchiLyapunov_nonneg (fun k ↦ (hh k).le) (hγK_cone t))
  intro t; have hsd := gohTakeuchiLyapunov_deriv_le hAK (fun k ↦ (hh k).le) hcoerc
    (hγK_cone (t - 1)) zero_le_one; have hd0 : HasDerivAt (fun s ↦ gohTakeuchiLyapunov h gstar
      (lvSol AK bK hAK (γK (t - 1)) (hγK_cone (t - 1)).1 s)) 0 1 :=
    (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun s hs ↦ by
        dsimp only; rw [← hγK_shift (t - 1) s (mem_Ioi.mp hs).le]; exact hφ_zero _)
  have h_eq1 : lvSol AK bK hAK (γK (t - 1)) (hγK_cone (t - 1)).1 1 = γK t := by
    rw [← hγK_shift (t - 1) 1 zero_le_one, sub_add_cancel]
  have hsum_le : ∑ k : K, (γK t k - gstar k) ^ 2 ≤ 0 := by
    have hb := hsd.2; rw [hsd.1.unique hd0, h_eq1] at hb; nlinarith
  have hγK_eq : γK t = gstar := funext fun k ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    ((Finset.single_le_sum (f := fun j : K ↦ (γK t j - gstar j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans hsum_le) (sq_nonneg _)))
  rw [← hγ_ext t, hγK_eq, hu, subcommunityGASS_def]
/-- Outer inclusion `attractorConnectionDigraph ≤ invasionDigraph` under hyperbolic equilibria. -/
theorem attractorConnectionDigraph_le_invasionDigraph {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) {b : ι → ℝ}
    (hhyp : ∀ J ∈ admissibleCommunities A b, ∀ i ∉ J, invasionRate A b J i ≠ 0) :
    attractorConnectionDigraph A b ≤ invasionDigraph A b := by
  intro I₁ I₂ hadj; rcases attractorConnectionDigraph_adj_iff.mp hadj with
    ⟨hI₁, hI₂, γ, hγ, ⟨t₁, t₂, hnc⟩, hbot, htop⟩
  refine hofbauer_lemma_gradient (appendixC_vlStable_principalSubmatrix hA I₁).det_ne_zero
    (appendixC_vlStable_principalSubmatrix hA I₂).det_ne_zero hI₁ hI₂ (fun h ↦ ?_) hγ hbot htop
    (hhyp I₁ hI₁) (hhyp I₂ hI₂)
  subst h; have hc := eq_const_of_homoclinic_vlStable hA hγ hbot htop
  exact hnc ((hc t₁).trans (hc t₂).symm)

/-! ### 3. Unstable Manifold Entry into the Positive Sub-Cone and Inner Inclusion -/
private lemma restrict_admissible_equilibrium {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable)
    {b : ι → ℝ} {I K : Finset ι} (hI : I ∈ admissibleCommunities A b) (hIK : I ⊆ K) :
    let AK := principalSubmatrix A K; let bK := subvector b K
    let IK : Finset K := Finset.univ.filter (fun k : K ↦ k.1 ∈ I)
    IsAdmissibleCommunity AK bK IK ∧
      equilibriumOfCommunity AK bK IK = subvector (equilibriumOfCommunity A b I) K ∧
      extendByZero K (equilibriumOfCommunity AK bK IK) = equilibriumOfCommunity A b I ∧
      ∀ k : K, invasionRate AK bK IK k = invasionRate A b I k.1 := by
  intro AK bK IK; have hAK := appendixC_vlStable_principalSubmatrix hA K
  have hI_adm := mem_admissibleCommunities_iff.mp hI
  let u := equilibriumOfCommunity A b I; let v : K → ℝ := subvector u K
  have hv_ext : extendByZero K v = u := extendByZero_subvector_of_eq_zero fun i hi ↦
    equilibriumOfCommunity_eq_zero_of_notMem A b fun hiI ↦ hi (hIK hiI)
  have hv_nn : v ∈ nonnegCone K := fun k ↦ equilibriumOfCommunity_mem_nonnegCone hA hI_adm k.1
  have hv_eq : lvField AK bK v = 0 := by
    have h0 : extendByZero K (lvField AK bK v) = 0 := by
      rw [← lvField_extendByZero A b K v, hv_ext]
      exact lvField_equilibriumOfCommunity_eq_zero hA b I
    ext k; simpa only [extendByZero_apply_of_mem _ k.2, Pi.zero_apply] using congrFun h0 k.1
  have hv_supp : supportFinset v = IK := Finset.ext fun k ↦ by
    rw [mem_supportFinset_iff, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, v, u,
      subvector_apply, ← mem_supportFinset_iff, supportFinset_equilibriumOfCommunity hA hI_adm]
  have hIK_adm : IsAdmissibleCommunity AK bK IK :=
    isAdmissibleCommunity_iff.mpr ⟨v, hv_nn, hv_eq, hv_supp⟩
  have hv_eq_comm : v = equilibriumOfCommunity AK bK IK :=
    (hIK_adm.existsUnique_equilibrium hAK).unique ⟨hv_nn, hv_eq, hv_supp⟩
      ⟨equilibriumOfCommunity_mem_nonnegCone hAK hIK_adm,
        lvField_equilibriumOfCommunity_eq_zero hAK bK IK,
        supportFinset_equilibriumOfCommunity hAK hIK_adm⟩
  refine ⟨hIK_adm, hv_eq_comm.symm, hv_eq_comm ▸ hv_ext, fun k ↦ ?_⟩
  rw [invasionRate_def, invasionRate_def, ← hv_eq_comm]
  dsimp only [bK, AK, u]; rw [subvector_apply, ← mulVec_extendByZero_of_mem A K v k.2, hv_ext]
/-- For Volterra–Lyapunov stable `A`, admissible `I`, and `K ⊇ I` with positive invasion rates on
`K \ I`, there exists a complete trajectory supported on `K` from `u*(I)` to `subcommunityGASS`. -/
theorem exists_heteroclinic_to_subcommunityGASS {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) {b : ι → ℝ} {I K : Finset ι}
    (hI : I ∈ admissibleCommunities A b) (hIK : I ⊆ K)
    (hpos : ∀ j ∈ K \ I, 0 < invasionRate A b I j) :
    ∃ γ : ℝ → ι → ℝ, IsLVCompleteTrajectory A b γ ∧ (∀ t : ℝ, supportFinset (γ t) = K) ∧
      Tendsto γ atBot (𝓝 (equilibriumOfCommunity A b I)) ∧
      Tendsto γ atTop (𝓝 (subcommunityGASS A b hA K)) := by
  let AK := principalSubmatrix A K; let bK := subvector b K
  let hAK := appendixC_vlStable_principalSubmatrix hA K
  let IK : Finset K := Finset.univ.filter (fun k : K ↦ k.1 ∈ I)
  obtain ⟨hIK_adm, _, huI_ext, hrate_eq⟩ := restrict_admissible_equilibrium hA hI hIK
  let uI : K → ℝ := equilibriumOfCommunity AK bK IK
  let f : (K → ℝ) → (K → ℝ) := fun v ↦ lvField AK bK (uI + v); have hf0 : f 0 = 0 := by
    dsimp [f]; rw [add_zero]; exact lvField_equilibriumOfCommunity_eq_zero hAK bK IK
  have hf_cd : ContDiffAt ℝ (3 : ℕ) f 0 :=
    (((contDiff_lvField AK bK).comp (contDiff_const.add contDiff_id)).of_le (by simp)).contDiffAt
  have hf_der : fderiv ℝ f 0 =
      LinearMap.toContinuousLinearMap (lvJacobianMatrix AK bK uI).mulVecLin :=
    ((by rw [add_zero]; exact hasFDerivAt_lvField AK bK uI : HasFDerivAt (lvField AK bK) _
      (uI + 0)).comp (0 : K → ℝ) ((hasFDerivAt_id 0).const_add uI)).fderiv
  obtain ⟨_, _, Pu, _, _, _, _, _, heig, V₀, _, Φ, hV₀_open, h0V₀, _, _, hΦ0, hΦ_der, _, _, _,
    hcurve⟩ := local_unstable_manifold_thm (le_rfl : 3 ≤ 3) hf_cd hf0
  have heig_spec := (spectrum_lvJacobian_equilibrium hAK hIK_adm).2
  have hex_vec (j : {k : K // k ∉ IK}) :
      ∃ x : K → ℝ, x j.1 = 1 ∧ (∀ k ∉ IK, k ≠ j.1 → x k = 0) ∧ Pu x = x := by
    have hμ_pos : 0 < bK j.1 + (AK *ᵥ uI) j.1 := by
      rw [← invasionRate_def AK bK IK j.1, hrate_eq j.1]; exact hpos j.1.1 (Finset.mem_sdiff.mpr
        ⟨j.1.2, fun hiI ↦ j.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiI⟩)⟩)
    obtain ⟨x, hxj, hx_other, hx_eig⟩ := heig_spec j.1 j.2 hμ_pos.le
    exact ⟨x, hxj, hx_other, (heig _ x hμ_pos (by rw [hf_der]; exact hx_eig)).1⟩
  choose x_vec hx_diag hx_off hx_Pu using hex_vec; let w : K → ℝ := ∑ j : {k : K // k ∉ IK}, x_vec j
  have hPu_w : Pu w = w := by dsimp [w]; rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ hx_Pu j
  have hw_out (k : K) (hk : k ∉ IK) : w k = 1 := by
    dsimp [w]; rw [Finset.sum_apply, Finset.sum_eq_single (⟨k, hk⟩ : {m : K // m ∉ IK})]
    · exact hx_diag ⟨k, hk⟩
    · exact fun j _ hne ↦ hx_off j k hk fun heq ↦ hne (Subtype.ext heq.symm)
    · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
  have hsmul_tend : Tendsto (fun ε : ℝ ↦ ε • w) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ ↦ ε • w) := continuous_id.smul continuous_const
    simpa only [zero_smul] using hc.tendsto (0 : ℝ)
  have hev_V₀ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε • w ∈ V₀ :=
    nhdsWithin_le_nhds (hsmul_tend (hV₀_open.mem_nhds h0V₀))
  have hev_pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ k : K, 0 < (uI + ε • w + Φ (ε • w)) k := by
    rw [Filter.eventually_all]; intro k; by_cases hk : k ∈ IK
    · have hΦ_tend : Tendsto (fun ε : ℝ ↦ Φ (ε • w)) (𝓝 0) (𝓝 0) := by
        have h1 := hΦ_der.continuousAt.tendsto.comp hsmul_tend; rwa [hΦ0] at h1
      have htot : Tendsto (fun ε : ℝ ↦ uI + ε • w + Φ (ε • w)) (𝓝 0) (𝓝 uI) := by
        simpa only [add_zero] using (tendsto_const_nhds.add hsmul_tend).add hΦ_tend
      exact nhdsWithin_le_nhds ((tendsto_order.mp (((continuous_apply k).tendsto uI).comp htot)).1
        0 (equilibriumOfCommunity_pos_of_mem hAK hIK_adm hk))
    · let c : ℝ := 1 / (2 * (‖w‖ + 1)); have hlittle := Asymptotics.isLittleO_iff.mp
        (hasFDerivAt_iff_isLittleO_nhds_zero.mp hΦ_der) (div_pos one_pos (by positivity) : 0 < c)
      have hev_o : ∀ᶠ ε : ℝ in 𝓝 0, ‖Φ (ε • w)‖ ≤ c * ‖ε • w‖ := by
        filter_upwards [hsmul_tend.eventually hlittle] with ε hε
        simpa only [zero_add, hΦ0, sub_zero, zero_apply] using hε
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev_o] with ε hε_pos hε_o
      rw [mem_Ioi] at hε_pos; have hcw : c * (ε * ‖w‖) ≤ ε / 2 := by
        dsimp [c]; rw [show 1 / (2 * (‖w‖ + 1)) * (ε * ‖w‖) = ε * ‖w‖ / (2 * (‖w‖ + 1)) by ring]
        rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [norm_nonneg w]
      have hΦ_bound : |Φ (ε • w) k| ≤ ε / 2 := (norm_le_pi_norm (Φ (ε • w)) k).trans
        (hε_o.trans (by rwa [norm_smul, Real.norm_of_nonneg hε_pos.le]))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, uI,
        equilibriumOfCommunity_eq_zero_of_notMem AK bK hk, hw_out k hk, mul_one, zero_add]
      linarith [(abs_le.mp hΦ_bound).1]
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨ε, hε_V₀, hε_cone⟩ := (hev_V₀.and hev_pos).exists
  obtain ⟨z, hz0, hz_le, hz_lt, _, _, hz_bot, _⟩ := hcurve (ε • w)
    ⟨hε_V₀, ⟨ε • w, by change Pu (ε • w) = ε • w; rw [map_smul, hPu_w]⟩⟩
  let y₀ : K → ℝ := uI + (ε • w + Φ (ε • w))
  have hy₀_pos (k : K) : 0 < y₀ k := by simpa only [y₀, add_assoc] using hε_cone k
  have hy₀_nn : y₀ ∈ nonnegCone K := fun k ↦ (hy₀_pos k).le
  let γ_minus : ℝ → K → ℝ := fun t ↦ uI + z t
  have hγ_minus_0 : γ_minus 0 = y₀ := by dsimp [γ_minus, y₀]; rw [hz0]
  have hγ_minus_le (t) (ht : t ∈ Iic (0 : ℝ)) :
      HasDerivWithinAt γ_minus (lvField AK bK (γ_minus t)) (Iic 0) t := by
    simpa only [γ_minus, f] using (hz_le t ht).const_add uI
  let γK : ℝ → K → ℝ := fun t ↦ if t ≤ 0 then γ_minus t else lvSol AK bK hAK y₀ hy₀_nn t
  have hγK_le (s : ℝ) (hs : s ≤ 0) : γK s = γ_minus s := ite_eq_left_iff.mpr (absurd hs)
  have hγK_gt (s : ℝ) (hs : 0 < s) : γK s = lvSol AK bK hAK y₀ hy₀_nn s :=
    ite_eq_right_iff.mpr fun h ↦ absurd h hs.not_ge
  have h0_eq : γK 0 = y₀ := (hγK_le 0 le_rfl).trans hγ_minus_0
  have hγK_der (t : ℝ) : HasDerivAt γK (lvField AK bK (γK t)) t := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [hγK_le t ht.le]; exact (by simpa only [γ_minus, f] using (hz_lt t ht).const_add uI :
        HasDerivAt γ_minus _ t).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ hγK_le s (mem_Iio.mp hs).le)
    · have hleft : HasDerivWithinAt γK (lvField AK bK y₀) (Iic 0) 0 := by
        have hd := hγ_minus_le 0 (mem_Iic.mpr le_rfl); rw [hγ_minus_0] at hd
        exact hd.congr (fun s hs ↦ hγK_le s (mem_Iic.mp hs)) (hγK_le 0 le_rfl)
      have hright : HasDerivWithinAt γK (lvField AK bK y₀) (Ici 0) 0 := by
        have hd := (lvSol_hasDerivAt (b := bK) hAK hy₀_nn le_rfl).hasDerivWithinAt (s := Ici 0)
        rw [lvSol_zero] at hd
        refine hd.congr (fun s hs ↦ ?_) (h0_eq.trans (lvSol_zero hAK hy₀_nn).symm)
        exact (eq_or_lt_of_le (mem_Ici.mp hs)).elim
          (fun h ↦ h ▸ h0_eq.trans (lvSol_zero hAK hy₀_nn).symm) (hγK_gt s)
      have hu := hleft.union hright; rwa [Iic_union_Ici, hasDerivWithinAt_univ, ← h0_eq] at hu
    · rw [hγK_gt t ht]; exact (lvSol_hasDerivAt hAK hy₀_nn ht.le).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ hγK_gt s (mem_Ioi.mp hs))
  have hγK_pos (t : ℝ) (k : K) : 0 < γK t k :=
    (lv_coord_pos_iff convex_univ (fun s _ ↦ (hγK_der s).hasDerivWithinAt)
      (mem_univ 0) (mem_univ t) k).mpr (h0_eq.symm ▸ hy₀_pos k)
  let γ : ℝ → ι → ℝ := fun t ↦ extendByZero K (γK t)
  have hcont_ext : Continuous (extendByZero K : (K → ℝ) → (ι → ℝ)) := continuous_pi fun i ↦
    if hi : i ∈ K then by
      rw [funext fun v : K → ℝ ↦ extendByZero_apply_of_mem v hi]; exact continuous_apply _
    else by rw [funext fun v : K → ℝ ↦ extendByZero_apply_of_notMem v hi]; exact continuous_const
  refine ⟨γ, (isLVCompleteTrajectory_def A b γ).symm ▸ ⟨fun t i ↦ ?_, fun t ↦ ?_⟩, fun t ↦ ?_,
    ?_, ?_⟩
  · dsimp only [γ]; exact if hi : i ∈ K then by
      rw [extendByZero_apply_of_mem _ hi]; exact (hγK_pos t ⟨i, hi⟩).le
    else by rw [extendByZero_apply_of_notMem _ hi]
  · have hextd : HasDerivAt γ (extendByZero K (lvField AK bK (γK t))) t :=
      hasDerivAt_pi.mpr fun i ↦ if hi : i ∈ K then by
        dsimp only [γ]; rw [funext fun s ↦ extendByZero_apply_of_mem (γK s) hi,
          extendByZero_apply_of_mem _ hi]; exact (hasDerivAt_pi.mp (hγK_der t)) ⟨i, hi⟩
      else by dsimp only [γ]; rw [funext fun s ↦ extendByZero_apply_of_notMem (γK s) hi,
          extendByZero_apply_of_notMem _ hi]; exact hasDerivAt_const t (0 : ℝ)
    rwa [← lvField_extendByZero] at hextd
  · ext i; rw [mem_supportFinset_iff]; dsimp only [γ]; exact if hi : i ∈ K then by
      rw [extendByZero_apply_of_mem _ hi]; exact ⟨fun _ ↦ hi, fun _ ↦ hγK_pos t ⟨i, hi⟩⟩
    else by rw [extendByZero_apply_of_notMem _ hi]; exact ⟨fun h ↦ (lt_irrefl 0 h).elim,
      fun h ↦ (hi h).elim⟩
  · have hγK_bot : Tendsto γK atBot (𝓝 uI) :=
      (by simpa only [γ_minus, add_zero] using tendsto_const_nhds.add hz_bot :
        Tendsto γ_minus atBot (𝓝 uI)).congr'
        (eventually_atBot.mpr ⟨0, fun t ht ↦ (hγK_le t ht).symm⟩)
    rw [← huI_ext]; exact (hcont_ext.tendsto uI).comp hγK_bot
  · have hγK_top : Tendsto γK atTop (𝓝 (gassOf AK bK hAK)) :=
      (tendsto_lvSol_gassOf hAK bK ⟨hy₀_nn, fun k _ ↦ hy₀_pos k⟩).congr'
        (eventually_atTop.mpr ⟨1, fun t ht ↦ (hγK_gt t (by linarith)).symm⟩)
    rw [subcommunityGASS_def]; exact (hcont_ext.tendsto _).comp hγK_top
/-- Inner inclusion `informationStructureDigraph ≤ attractorConnectionDigraph`. -/
theorem informationStructureDigraph_le_attractorConnectionDigraph {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) :
    informationStructureDigraph A b hA ≤ attractorConnectionDigraph A b := by
  intro I₁ I₂ hadj; rcases informationStructureDigraph_adj_iff.mp hadj with ⟨hI₁, K, hIK, hpos, rfl⟩
  obtain ⟨γ, hγ, hsupp, hbot, htop⟩ :=
    exists_heteroclinic_to_subcommunityGASS hA hI₁ hIK.subset hpos
  rw [subcommunityGASS_eq_equilibriumOfCommunity b hA K] at htop
  have hnc : ∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂ := by
    by_contra hconst; push Not at hconst
    have hγ0_eq : γ 0 = equilibriumOfCommunity A b I₁ := tendsto_nhds_unique
      (by rw [show γ = fun _ ↦ γ 0 from funext fun t ↦ hconst t 0]; exact tendsto_const_nhds) hbot
    exact hIK.ne (by rw [← hsupp 0, hγ0_eq,
      supportFinset_equilibriumOfCommunity hA (mem_admissibleCommunities_iff.mp hI₁)] : K = I₁).symm
  exact attractorConnectionDigraph_adj_iff.mpr
    ⟨hI₁, subcommunityGASSCommunity_mem_admissibleCommunities b hA K, γ, hγ, hnc, hbot, htop⟩

/-! ### 4. Three-Way Coincidence and Invasion-Rate Sign Bridge -/
private lemma subcommunityGASS_eq_of_subset_of_invasionRate_nonpos {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) {b : ι → ℝ} {J K : Finset ι}
    (hJ : J ∈ admissibleCommunities A b) (hJK : J ⊆ K)
    (hle : ∀ i ∈ K \ J, invasionRate A b J i ≤ 0) :
    subcommunityGASS A b hA K = equilibriumOfCommunity A b J ∧
      subcommunityGASSCommunity A b hA K = J := by
  let AK := principalSubmatrix A K; let bK := subvector b K
  let hAK := appendixC_vlStable_principalSubmatrix hA K
  have hJ_adm := mem_admissibleCommunities_iff.mp hJ
  let uJ := equilibriumOfCommunity A b J; let vJ : K → ℝ := subvector uJ K
  have hvJ_ext : extendByZero K vJ = uJ := extendByZero_subvector_of_eq_zero fun i hi ↦
    equilibriumOfCommunity_eq_zero_of_notMem A b fun hiJ ↦ hi (hJK hiJ)
  have hmv (k : K) : (-AK *ᵥ vJ + -bK) k = -invasionRate A b J k.1 := by
    simp only [Pi.add_apply, Pi.neg_apply, Matrix.neg_mulVec, bK, subvector_apply, invasionRate_def]
    rw [show (AK *ᵥ vJ) k = (A *ᵥ uJ) k.1 by
      rw [← mulVec_extendByZero_of_mem A K vJ k.2, hvJ_ext]]; ring
  have hlcp : Complementarity.IsLCPSolution (-AK) (-bK) vJ := Complementarity.isLCPSolution_iff.mpr
    ⟨fun k ↦ equilibriumOfCommunity_mem_nonnegCone hA hJ_adm k.1, fun k ↦ by
      rw [hmv k]; exact if hk : k.1 ∈ J then by rw [invasionRate_eq_zero_of_mem hA b hk, neg_zero]
        else neg_nonneg.mpr (hle k.1 (Finset.mem_sdiff.mpr ⟨k.2, hk⟩)), fun k ↦ by
      rw [hmv k]; exact if hk : k.1 ∈ J then by
          rw [invasionRate_eq_zero_of_mem hA b hk, neg_zero, mul_zero]
        else by rw [show vJ k = 0 from equilibriumOfCommunity_eq_zero_of_notMem A b hk, zero_mul]⟩
  have hsub : subcommunityGASS A b hA K = uJ := by
    rw [subcommunityGASS_def, (gassOf_unique_lcp hAK bK hlcp).symm, hvJ_ext]
  exact ⟨hsub, by rw [subcommunityGASSCommunity_def, hsub,
    supportFinset_equilibriumOfCommunity hA hJ_adm]⟩
/-- Inclusion `invasionDigraph ≤ informationStructureDigraph` for Volterra–Lyapunov stable `A`. -/
theorem invasionDigraph_le_informationStructureDigraph {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) :
    invasionDigraph A b ≤ informationStructureDigraph A b hA := by
  intro I₁ I₂ hadj; rcases invasionDigraph_adj_iff.mp hadj with ⟨hI₁, hI₂, hne, hpos, hneg⟩
  let K : Finset ι := I₁ ∪ I₂
  have hIK_ssub : I₁ ⊂ K := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq ↦
    hne ((subcommunityGASS_eq_of_subset_of_invasionRate_nonpos hA hI₁ Finset.Subset.rfl
      fun i hi ↦ absurd (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2).2.symm.trans
      (subcommunityGASS_eq_of_subset_of_invasionRate_nonpos hA hI₂ (heq ▸ Finset.subset_union_right)
        fun i hi ↦ (hneg i hi).le).2)⟩
  have hpos_K (j) (hj : j ∈ K \ I₁) : 0 < invasionRate A b I₁ j :=
    (Finset.mem_union.mp (Finset.mem_sdiff.mp hj).1).elim
      (fun hj₁ ↦ absurd hj₁ (Finset.mem_sdiff.mp hj).2)
      (fun hj₂ ↦ hpos j (Finset.mem_sdiff.mpr ⟨hj₂, (Finset.mem_sdiff.mp hj).2⟩))
  have hgass_K : subcommunityGASSCommunity A b hA K = I₂ :=
    (subcommunityGASS_eq_of_subset_of_invasionRate_nonpos hA hI₂ Finset.subset_union_right
      fun i hi ↦ (Finset.mem_union.mp (Finset.mem_sdiff.mp hi).1).elim
        (fun hi₁ ↦ (hneg i (Finset.mem_sdiff.mpr ⟨hi₁, (Finset.mem_sdiff.mp hi).2⟩)).le)
        (fun hi₂ ↦ absurd hi₂ (Finset.mem_sdiff.mp hi).2)).2
  exact informationStructureDigraph_adj_iff.mpr ⟨hI₁, K, hIK_ssub, hpos_K, hgass_K⟩
/-- Hurwitz stability of the restricted Jacobian at `I₂` on `I₁ ∪ I₂` when `I₁ → I₂`. -/
theorem isHurwitzStable_restricted_lvJacobian_of_invasionDigraph_adj {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) {b : ι → ℝ} {I₁ I₂ : Finset ι}
    (hadj : (invasionDigraph A b).Adj I₁ I₂) :
    (lvJacobianMatrix (principalSubmatrix A (I₁ ∪ I₂)) (subvector b (I₁ ∪ I₂))
      (subvector (equilibriumOfCommunity A b I₂) (I₁ ∪ I₂))).IsHurwitzStable := by
  let K := I₁ ∪ I₂; rcases invasionDigraph_adj_iff.mp hadj with ⟨_, hI₂, _, _, hneg⟩
  let AK := principalSubmatrix A K; let bK := subvector b K
  let hAK := appendixC_vlStable_principalSubmatrix hA K; obtain ⟨hI₂K_adm, hu₂_eq, _, hrate_eq⟩ :=
    restrict_admissible_equilibrium hA hI₂ (Finset.subset_union_right : I₂ ⊆ K)
  rw [← hu₂_eq, Matrix.isHurwitzStable_iff]; intro z hz
  rcases (aeval_charpoly_lvJacobian_equilibrium_iff hAK bK _ z).mp hz with h11 | ⟨j, rfl⟩
  · exact Matrix.isHurwitzStable_iff.mp (isHurwitzStable_lvBlock11 hAK hI₂K_adm) z h11
  · simp only [Complex.ofReal_re]; rw [← invasionRate_def AK bK _ j.1, hrate_eq j.1]
    have hj_not : j.1.1 ∉ I₂ := fun hi₂ ↦ j.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₂⟩)
    exact (Finset.mem_union.mp j.1.2).elim
      (fun hj₁ ↦ hneg j.1.1 (Finset.mem_sdiff.mpr ⟨hj₁, hj_not⟩)) (fun hj₂ ↦ absurd hj₂ hj_not)
/-- Unconditional inclusion `invasionDigraph ≤ attractorConnectionDigraph`. -/
theorem invasionDigraph_le_attractorConnectionDigraph {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) :
    invasionDigraph A b ≤ attractorConnectionDigraph A b :=
  (invasionDigraph_le_informationStructureDigraph hA b).trans
    (informationStructureDigraph_le_attractorConnectionDigraph hA b)
/-- Coincidence `invasionDigraph = attractorConnectionDigraph` under hyperbolic equilibria. -/
theorem invasionDigraph_eq_attractorConnectionDigraph {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) {b : ι → ℝ}
    (hhyp : ∀ J ∈ admissibleCommunities A b, ∀ i ∉ J, invasionRate A b J i ≠ 0) :
    invasionDigraph A b = attractorConnectionDigraph A b :=
  le_antisymm (invasionDigraph_le_attractorConnectionDigraph hA b)
    (attractorConnectionDigraph_le_invasionDigraph hA hhyp)
/-- Coincidence `informationStructureDigraph = invasionDigraph` under hyperbolic equilibria. -/
theorem informationStructureDigraph_eq_invasionDigraph {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) {b : ι → ℝ}
    (hhyp : ∀ J ∈ admissibleCommunities A b, ∀ i ∉ J, invasionRate A b J i ≠ 0) :
    informationStructureDigraph A b hA = invasionDigraph A b :=
  le_antisymm ((informationStructureDigraph_le_attractorConnectionDigraph hA b).trans
    (attractorConnectionDigraph_le_invasionDigraph hA hhyp))
    (invasionDigraph_le_informationStructureDigraph hA b)
/-- Coincidence `informationStructureDigraph = attractorConnectionDigraph` under hyperbolicity. -/
theorem informationStructureDigraph_eq_attractorConnectionDigraph {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) {b : ι → ℝ}
    (hhyp : ∀ J ∈ admissibleCommunities A b, ∀ i ∉ J, invasionRate A b J i ≠ 0) :
    informationStructureDigraph A b hA = attractorConnectionDigraph A b :=
  (informationStructureDigraph_eq_invasionDigraph hA hhyp).trans
    (invasionDigraph_eq_attractorConnectionDigraph hA hhyp)
private lemma invasionRate_pos_imp_of_invasionDigraph_le {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) {b₁ b₂ : ι → ℝ}
    (hhyp₁ : ∀ J ∈ admissibleCommunities A b₁, ∀ j ∉ J, invasionRate A b₁ J j ≠ 0)
    (hle : invasionDigraph A b₁ ≤ invasionDigraph A b₂) {I : Finset ι}
    (hI : I ∈ admissibleCommunities A b₁) {i : ι} (hi : i ∉ I) (hpos : 0 < invasionRate A b₁ I i) :
    0 < invasionRate A b₂ I i := by
  let K : Finset ι := insert i I; let J₁ : Finset ι := subcommunityGASSCommunity A b₁ hA K
  have hIS : (informationStructureDigraph A b₁ hA).Adj I J₁ :=
    informationStructureDigraph_adj_iff.mpr ⟨hI, K, Finset.ssubset_insert hi, fun j hj ↦
      (Finset.mem_insert.mp (Finset.mem_sdiff.mp hj).1).elim (fun h ↦ h ▸ hpos)
        (fun hjI ↦ absurd hjI (Finset.mem_sdiff.mp hj).2), rfl⟩
  have hIG₁ : (invasionDigraph A b₁).Adj I J₁ :=
    informationStructureDigraph_eq_invasionDigraph hA hhyp₁ ▸ hIS; have hiJ₁ : i ∈ J₁ := by
    by_contra hni; have hJ₁_sub_I : J₁ ⊆ I := fun m hm ↦
      (Finset.mem_insert.mp (subcommunityGASSCommunity_subset b₁ hA K hm)).elim
        (fun h ↦ absurd (h ▸ hm) hni) id
    have h1 := (subcommunityGASS_eq_of_subset_of_invasionRate_nonpos hA
      (subcommunityGASSCommunity_mem_admissibleCommunities b₁ hA K) hJ₁_sub_I fun m hm ↦
      invasionRate_subcommunityGASSCommunity_nonpos b₁ hA
        (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hm).1)).2
    have h2 := (subcommunityGASS_eq_of_subset_of_invasionRate_nonpos hA hI Finset.Subset.rfl
      fun m hm ↦ absurd (Finset.mem_sdiff.mp hm).1 (Finset.mem_sdiff.mp hm).2).2
    exact (invasionDigraph_adj_iff.mp hIG₁).2.2.1 (h2.symm.trans h1)
  exact (invasionDigraph_adj_iff.mp (hle hIG₁)).2.2.2.1 i (Finset.mem_sdiff.mpr ⟨hiJ₁, hi⟩)
/-- For fixed Volterra–Lyapunov stable `A` and hyperbolic `b₁, b₂` with identical admissible
communities and Invasion Graph, external invasion rates have identical signs. -/
theorem invasionRate_pos_iff_of_invasionDigraph_eq {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) {b₁ b₂ : ι → ℝ}
    (hhyp₁ : ∀ J ∈ admissibleCommunities A b₁, ∀ j ∉ J, invasionRate A b₁ J j ≠ 0)
    (hhyp₂ : ∀ J ∈ admissibleCommunities A b₂, ∀ j ∉ J, invasionRate A b₂ J j ≠ 0)
    (hE : admissibleCommunities A b₁ = admissibleCommunities A b₂)
    (hIG : invasionDigraph A b₁ = invasionDigraph A b₂) :
    ∀ I ∈ admissibleCommunities A b₁, ∀ i ∉ I,
      (0 < invasionRate A b₁ I i ↔ 0 < invasionRate A b₂ I i) :=
  fun _ hI _ hi ↦ ⟨invasionRate_pos_imp_of_invasionDigraph_le hA hhyp₁ hIG.le hI hi,
    invasionRate_pos_imp_of_invasionDigraph_le hA hhyp₂ hIG.ge (hE ▸ hI) hi⟩

/-! ### 5. Conditional Gradient Attractor Structure and Cooperative Acyclicity -/
/-- Stationary points of `lvSemiflow A b hA` in `nonnegCone ι` are the admissible equilibria. -/
theorem mem_stationarySet_lvSemiflow_iff {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable)
    {b : ι → ℝ} (x : nonnegCone ι) : x ∈ Dynamics.Semigroup.stationarySet (lvSemiflow A b hA) ↔
      ∃ I ∈ admissibleCommunities A b, (x : ι → ℝ) = equilibriumOfCommunity A b I := by
  rw [Dynamics.Semigroup.mem_stationarySet_iff, Dynamics.Semigroup.isStationaryPoint_iff]
  refine ⟨fun hstat ↦ ?_, fun ⟨I, _, hx_eq⟩ t ht ↦ ?_⟩
  · have hsol_const (t : ℝ) (ht : 0 ≤ t) : lvSol A b hA x.1 x.2 t = x.1 := by
      rw [← coe_lvSemiflow_of_nonneg hA ht x, hstat ht]
    have hd₁ := lvSol_hasDerivAt (b := b) hA x.2 zero_le_one; rw [hsol_const 1 zero_le_one] at hd₁
    have hfield_zero : lvField A b x.1 = 0 := hd₁.unique
      ((hasDerivAt_const (1 : ℝ) x.1).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one)
          fun t ht ↦ hsol_const t (mem_Ioi.mp ht).le))
    have hadm : IsAdmissibleCommunity A b (supportFinset x.1) :=
      isAdmissibleCommunity_iff.mpr ⟨x.1, x.2, hfield_zero, rfl⟩
    exact ⟨supportFinset x.1, mem_admissibleCommunities_iff.mpr hadm,
      (hadm.existsUnique_equilibrium hA).unique ⟨x.2, hfield_zero, rfl⟩
        ⟨equilibriumOfCommunity_mem_nonnegCone hA hadm,
          lvField_equilibriumOfCommunity_eq_zero hA b _,
          supportFinset_equilibriumOfCommunity hA hadm⟩⟩
  · apply Subtype.ext; rw [coe_lvSemiflow_of_nonneg hA ht x]
    have hfield : lvField A b x.1 = 0 := hx_eq ▸ lvField_equilibriumOfCommunity_eq_zero hA b I
    exact (lvSol_eq_of_hasDerivWithinAt hA x.2 (δ := fun _ ↦ x.1) rfl fun s _ ↦ by
      rw [hfield]; exact (hasDerivAt_const s x.1).hasDerivWithinAt) ht |>.symm
/-- Bijective correspondence between `admissibleCommunities A b` and `stationarySet` via
`equilibriumOfCommunity A b`, and finiteness of the stationary set. -/
theorem stationarySet_lvSemiflow_eq_admissibleCommunities {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) (b : ι → ℝ) :
    Subtype.val '' Dynamics.Semigroup.stationarySet (lvSemiflow A b hA) =
      equilibriumOfCommunity A b '' (admissibleCommunities A b : Set (Finset ι)) ∧
    Set.InjOn (equilibriumOfCommunity A b) (admissibleCommunities A b : Set (Finset ι)) ∧
    (Dynamics.Semigroup.stationarySet (lvSemiflow A b hA)).Finite := by
  have himg : Subtype.val '' Dynamics.Semigroup.stationarySet (lvSemiflow A b hA) =
      equilibriumOfCommunity A b '' (admissibleCommunities A b : Set (Finset ι)) := by
    ext u; refine ⟨fun ⟨x, hx, hxu⟩ ↦ ?_, fun ⟨I, hI, huI⟩ ↦ ?_⟩
    · obtain ⟨I, hI, hx_eq⟩ := (mem_stationarySet_lvSemiflow_iff hA x).mp hx
      exact ⟨I, hI, hxu ▸ hx_eq.symm⟩
    · let x : nonnegCone ι := ⟨equilibriumOfCommunity A b I,
        equilibriumOfCommunity_mem_nonnegCone hA (mem_admissibleCommunities_iff.mp hI)⟩
      exact ⟨x, (mem_stationarySet_lvSemiflow_iff hA x).mpr ⟨I, hI, rfl⟩, huI⟩
  have hinj : Set.InjOn (equilibriumOfCommunity A b) (admissibleCommunities A b : Set (Finset ι)) :=
    fun I₁ hI₁ I₂ hI₂ heq ↦ by
      rw [← supportFinset_equilibriumOfCommunity hA (mem_admissibleCommunities_iff.mp hI₁),
        ← supportFinset_equilibriumOfCommunity hA (mem_admissibleCommunities_iff.mp hI₂), heq]
  refine ⟨himg, hinj, Set.Finite.of_finite_image ?_ Subtype.coe_injective.injOn⟩
  rw [himg]; exact (admissibleCommunities A b).finite_toSet.image _
private lemma strict_lyapunov_lt_of_heteroclinic {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) {b : ι → ℝ} {Φ : nonnegCone ι → ℝ}
    (hΦ : Dynamics.Semigroup.IsStrictLyapunovFunction (lvSemiflow A b hA) univ Φ)
    {γ : ℝ → ι → ℝ} {z₁ z₂ : nonnegCone ι} (hγ : IsLVCompleteTrajectory A b γ)
    (hnc : ∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂) (hbot : Tendsto γ atBot (𝓝 z₁.1))
    (htop : Tendsto γ atTop (𝓝 z₂.1)) : Φ z₂ < Φ z₁ := by
  let γc : ℝ → nonnegCone ι := fun t ↦ ⟨γ t, (Eq.mp (isLVCompleteTrajectory_def A b γ) hγ).1 t⟩
  have hγ_ct := (isLVCompleteTrajectory_iff_isCompleteTrajectory_lvSemiflow hA b γc).mpr hγ
  have hΦ_cont : Continuous Φ := continuousOn_univ.mp hΦ.continuousOn
  have hanti : Antitone (Φ ∘ γc) :=
    Dynamics.Semigroup.antitone_comp_of_isStrictLyapunovFunction hΦ hγ_ct (subset_univ _)
  have hle_z₁ (t : ℝ) : Φ (γc t) ≤ Φ z₁ :=
    ge_of_tendsto ((hΦ_cont.tendsto z₁).comp ((tendsto_subtype_rng (f := γc)).mpr hbot))
      (eventually_atBot.mpr ⟨t, fun _ hs ↦ hanti hs⟩)
  have hge_z₂ (t : ℝ) : Φ z₂ ≤ Φ (γc t) :=
    le_of_tendsto ((hΦ_cont.tendsto z₂).comp ((tendsto_subtype_rng (f := γc)).mpr htop))
      (eventually_atTop.mpr ⟨t, fun _ hs ↦ hanti hs⟩)
  refine lt_of_le_of_ne ((hge_z₂ 0).trans (hle_z₁ 0)) fun heq ↦ ?_
  have hconst_Φ (t : ℝ) : Φ (γc t) = Φ z₁ := le_antisymm (hle_z₁ t) (heq ▸ hge_z₂ t)
  rcases hnc with ⟨t₁, t₂, hne⟩; let s₀ : ℝ := min t₁ t₂
  have hstat := Dynamics.Semigroup.isStationaryPoint_iff.mp
    (hΦ.isStationaryPoint_of_forall_eq (mem_univ (γc s₀)) fun τ hτ ↦ by
      rw [← hγ_ct s₀ hτ, hconst_Φ, hconst_Φ])
  have heq_at (t : ℝ) (ht : s₀ ≤ t) : γc t = γc s₀ := by
    have h1 := hγ_ct s₀ (sub_nonneg.mpr ht); rw [add_sub_cancel] at h1
    exact h1.trans (hstat (sub_nonneg.mpr ht))
  exact hne (congrArg Subtype.val ((heq_at t₁ (min_le_left _ _)).trans
    (heq_at t₂ (min_le_right _ _)).symm))
/-- Conditional gradient-attractor decomposition, acyclicity, and topological ordering of
admissible communities when `lvSemiflow A b hA` is a gradient system. -/
theorem lvGlobalAttractor_structure_of_isGradientSystem {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) {b : ι → ℝ}
    (hG : Dynamics.Semigroup.IsGradientSystem (lvSemiflow A b hA)) :
    (∀ x ∈ lvGlobalAttractor A b hA,
      (∃ I ∈ admissibleCommunities A b, (x : ι → ℝ) = equilibriumOfCommunity A b I) ∨
      ∃ I₁ ∈ admissibleCommunities A b, ∃ I₂ ∈ admissibleCommunities A b, I₁ ≠ I₂ ∧
        ∃ γ : ℝ → ι → ℝ, IsLVCompleteTrajectory A b γ ∧ Bornology.IsBounded (Set.range γ) ∧
          γ 0 = x.1 ∧ (∃ t₁ t₂ : ℝ, γ t₁ ≠ γ t₂) ∧
          Tendsto γ atBot (𝓝 (equilibriumOfCommunity A b I₁)) ∧
          Tendsto γ atTop (𝓝 (equilibriumOfCommunity A b I₂))) ∧
    (∀ I : Finset ι, ¬ Relation.TransGen (attractorConnectionDigraph A b).Adj I I) ∧
    (∀ I : Finset ι, ¬ Relation.TransGen (invasionDigraph A b).Adj I I) ∧
    (∃ L : List (Finset ι), L.Nodup ∧ (∀ I : Finset ι, I ∈ L ↔ I ∈ admissibleCommunities A b) ∧
      ∀ {I₁ I₂ : Finset ι}, (attractorConnectionDigraph A b).Adj I₁ I₂ →
        ∃ (i j : Fin L.length), i < j ∧ L[i] = I₁ ∧ L[j] = I₂) := by
  classical
  obtain ⟨Φ, hΦ⟩ := hG.exists_isStrictLyapunovFunction
  let valΦ : Finset ι → ℝ := fun I ↦ if hI : IsAdmissibleCommunity A b I then
    Φ ⟨equilibriumOfCommunity A b I, equilibriumOfCommunity_mem_nonnegCone hA hI⟩ else 0
  have hadj_lt {I₁ I₂ : Finset ι} (hadj : (attractorConnectionDigraph A b).Adj I₁ I₂) :
      valΦ I₂ < valΦ I₁ := by
    rcases attractorConnectionDigraph_adj_iff.mp hadj with ⟨hI₁, hI₂, γ, hγ, hnc, hbot, htop⟩
    have hadm₁ := mem_admissibleCommunities_iff.mp hI₁
    have hadm₂ := mem_admissibleCommunities_iff.mp hI₂
    simpa [valΦ, hadm₁, hadm₂] using strict_lyapunov_lt_of_heteroclinic hA hΦ hγ hnc
      (z₁ := ⟨equilibriumOfCommunity A b I₁, equilibriumOfCommunity_mem_nonnegCone hA hadm₁⟩)
      (z₂ := ⟨equilibriumOfCommunity A b I₂, equilibriumOfCommunity_mem_nonnegCone hA hadm₂⟩)
      hbot htop
  have htrans_lt {I₁ I₂ : Finset ι}
      (htr : Relation.TransGen (attractorConnectionDigraph A b).Adj I₁ I₂) : valΦ I₂ < valΦ I₁ := by
    induction htr with
    | single h => exact hadj_lt h
    | tail _ h ih => exact (hadj_lt h).trans ih
  have hacyc_A (I : Finset ι) (htr : Relation.TransGen (attractorConnectionDigraph A b).Adj I I) :
      False := lt_irrefl (valΦ I) (htrans_lt htr)
  have htrans_IG {I₁ I₂ : Finset ι} (htr : Relation.TransGen (invasionDigraph A b).Adj I₁ I₂) :
      Relation.TransGen (attractorConnectionDigraph A b).Adj I₁ I₂ := by induction htr with
    | single h => exact .single (invasionDigraph_le_attractorConnectionDigraph hA b h)
    | tail _ h ih => exact ih.tail (invasionDigraph_le_attractorConnectionDigraph hA b h)
  refine ⟨fun x hx ↦ ?_, hacyc_A, fun I htr ↦ hacyc_A I (htrans_IG htr), ?_⟩
  · obtain ⟨z₁, hz₁, z₂, hz₂, γ_c, _, hγ_ct, _, hγ0, hbot_c, htop_c⟩ :=
      hG.exists_heteroclinic_isCompleteTrajectory (lvGlobalAttractor_isCompactGlobalAttractor hA b)
        (stationarySet_lvSemiflow_eq_admissibleCommunities hA b).2.2
        (fun y _ ↦ continuousOn_time_lvSemiflow hA y) hx
    obtain ⟨I₁, hI₁, hz₁_eq⟩ := (mem_stationarySet_lvSemiflow_iff hA z₁).mp hz₁
    obtain ⟨I₂, hI₂, hz₂_eq⟩ := (mem_stationarySet_lvSemiflow_iff hA z₂).mp hz₂
    let γ : ℝ → ι → ℝ := fun t ↦ (γ_c t).1
    have hγ := (isLVCompleteTrajectory_iff_isCompleteTrajectory_lvSemiflow hA b γ_c).mp hγ_ct
    have hbot : Tendsto γ atBot (𝓝 (equilibriumOfCommunity A b I₁)) :=
      hz₁_eq ▸ (continuous_subtype_val.tendsto z₁).comp hbot_c
    have htop : Tendsto γ atTop (𝓝 (equilibriumOfCommunity A b I₂)) :=
      hz₂_eq ▸ (continuous_subtype_val.tendsto z₂).comp htop_c
    by_cases hconst : ∀ t₁ t₂ : ℝ, γ t₁ = γ t₂
    · left; have hx_eq : γ 0 = equilibriumOfCommunity A b I₁ := tendsto_nhds_unique
        (by rw [show γ = fun _ ↦ γ 0 from funext fun t ↦ hconst t 0]; exact tendsto_const_nhds) hbot
      exact ⟨I₁, hI₁, by dsimp [γ] at hx_eq; rwa [hγ0] at hx_eq⟩
    · right; push Not at hconst; have hlt := strict_lyapunov_lt_of_heteroclinic hA hΦ hγ hconst
        (hz₁_eq.symm ▸ hbot) (hz₂_eq.symm ▸ htop)
      exact ⟨I₁, hI₁, I₂, hI₂, fun h ↦ lt_irrefl _
        (Subtype.ext (hz₁_eq.trans (h ▸ hz₂_eq).symm) ▸ hlt), γ, hγ,
        isBounded_range_of_isLVCompleteTrajectory_tendsto hγ hbot htop,
        congrArg Subtype.val hγ0, hconst, hbot, htop⟩
  · let r : Finset ι → Finset ι → Bool := fun I J ↦ decide (valΦ J ≤ valΦ I)
    let L : List (Finset ι) := (admissibleCommunities A b).toList.mergeSort r
    have hL_perm := List.mergeSort_perm (admissibleCommunities A b).toList r
    have hL_mem (I : Finset ι) : I ∈ L ↔ I ∈ admissibleCommunities A b :=
      hL_perm.mem_iff.trans Finset.mem_toList
    have hL_pair : L.Pairwise (fun I J ↦ valΦ J ≤ valΦ I) := (List.pairwise_mergeSort (le := r)
      (fun _ _ _ h₁ h₂ ↦ decide_eq_true (le_trans (of_decide_eq_true h₂) (of_decide_eq_true h₁)))
      (fun I J ↦ by rcases le_total (valΦ J) (valΦ I) with h | h <;> simp [r, h])
      (admissibleCommunities A b).toList).imp fun h ↦ of_decide_eq_true h
    refine ⟨L, hL_perm.nodup_iff.mpr (Finset.nodup_toList _), hL_mem, fun {I₁ I₂} hadj ↦ ?_⟩
    have hlt := hadj_lt hadj; rw [attractorConnectionDigraph_adj_iff] at hadj
    obtain ⟨i, hi_eq⟩ := List.mem_iff_get.mp ((hL_mem I₁).mpr hadj.1)
    obtain ⟨j, hj_eq⟩ := List.mem_iff_get.mp ((hL_mem I₂).mpr hadj.2.1)
    refine ⟨i, j, lt_of_not_ge fun hji ↦ ?_, hi_eq, hj_eq⟩; rcases eq_or_lt_of_le hji with hij | hji
    · exact lt_irrefl _ ((by rw [← hi_eq, ← hj_eq, hij] : I₁ = I₂) ▸ hlt)
    · have hle_pair := List.pairwise_iff_get.mp hL_pair j i hji
      rw [hi_eq, hj_eq] at hle_pair; linarith
/-- For cooperative (`A i j ≥ 0` for `i ≠ j`) Volterra–Lyapunov stable `A`, every directed edge
`I₁ → I₂` in `invasionDigraph A b` strictly enlarges the community (`I₁ ⊂ I₂`). -/
theorem ssubset_of_invasionDigraph_adj_of_offDiag_nonneg {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) {b : ι → ℝ} (hcoop : ∀ i j : ι, i ≠ j → 0 ≤ A i j)
    {I₁ I₂ : Finset ι} (hadj : (invasionDigraph A b).Adj I₁ I₂) : I₁ ⊂ I₂ := by
  rcases invasionDigraph_adj_iff.mp hadj with ⟨hI₁, hI₂, hne, _, hneg⟩
  have hadm₁ := mem_admissibleCommunities_iff.mp hI₁
  have hadm₂ := mem_admissibleCommunities_iff.mp hI₂
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, hne⟩
  let u₁ := equilibriumOfCommunity A b I₁; let u₂ := equilibriumOfCommunity A b I₂
  let v : ι → ℝ := u₁ - u₂; have hsum_I₁ (i) (hi : i ∈ I₁) : 0 ≤ ∑ j ∈ I₁, A i j * v j := by
    have hr₁ : b i + ∑ j ∈ I₁, A i j * u₁ j = 0 :=
      invasionRate_eq_sum A b I₁ i ▸ invasionRate_eq_zero_of_mem hA b hi
    have hr₂ : invasionRate A b I₂ i ≤ 0 := if hi₂ : i ∈ I₂ then
      (invasionRate_eq_zero_of_mem hA b hi₂).le else (hneg i (Finset.mem_sdiff.mpr ⟨hi, hi₂⟩)).le
    rw [invasionRate_def] at hr₂
    have hsplit : (A *ᵥ u₂) i = (∑ j ∈ Finset.univ \ I₁, A i j * u₂ j) + ∑ j ∈ I₁, A i j * u₂ j :=
      (Finset.sum_sdiff (f := fun j ↦ A i j * u₂ j) (Finset.subset_univ I₁)).symm
    have hnn : 0 ≤ ∑ j ∈ Finset.univ \ I₁, A i j * u₂ j := Finset.sum_nonneg fun j hj ↦
      mul_nonneg (hcoop i j fun heq ↦ (Finset.mem_sdiff.mp hj).2 (heq ▸ hi))
        (equilibriumOfCommunity_mem_nonnegCone hA hadm₂ j)
    have hsub : ∑ j ∈ I₁, A i j * v j = (∑ j ∈ I₁, A i j * u₁ j) - ∑ j ∈ I₁, A i j * u₂ j := by
      dsimp [v]; simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  let w : I₁ → ℝ := fun i ↦ max (v i.1) 0; have hw_zero : w = 0 := by
    by_contra hw_ne; obtain ⟨p, hp_pos⟩ := Matrix.isPMatrix_iff_forall_exists_mul_mulVec_pos.mp
      (appendixC_vlStable_principalSubmatrix hA I₁).neg_isPMatrix w hw_ne
    have hwp_nn : 0 ≤ w p := le_max_right _ _
    have hwp_pos : 0 < w p := lt_of_le_of_ne hwp_nn fun h0 ↦ by
      rw [← h0, zero_mul] at hp_pos; exact lt_irrefl 0 hp_pos
    have hvp_pos : 0 < v p.1 := by
      by_contra hnp; have : w p = 0 := max_eq_right (not_lt.mp hnp); linarith
    have hAp_ge : ∑ j ∈ I₁, A p.1 j * v j ≤ (principalSubmatrix A I₁ *ᵥ w) p := by
      rw [← Finset.sum_coe_sort I₁ fun j ↦ A p.1 j * v j]
      refine Finset.sum_le_sum fun q _ ↦ if hqp : q = p then by
        subst hqp; simp [w, max_eq_left hvp_pos.le]
      else mul_le_mul_of_nonneg_left (le_max_left _ _)
        (hcoop p.1 q.1 fun heq ↦ hqp (Subtype.ext heq.symm))
    rw [Matrix.neg_mulVec, Pi.neg_apply] at hp_pos
    linarith [hsum_I₁ p.1 p.2, neg_pos.mp (pos_of_mul_pos_right hp_pos hwp_nn)]
  intro i hi; have hvi_le : v i ≤ 0 := (le_max_left (v i) 0).trans_eq (congrFun hw_zero ⟨i, hi⟩)
  rw [← supportFinset_equilibriumOfCommunity hA hadm₂, mem_supportFinset_iff]
  dsimp [v] at hvi_le; linarith [equilibriumOfCommunity_pos_of_mem hA hadm₁ hi]
/-- For cooperative (`A i j ≥ 0` for `i ≠ j`) Volterra–Lyapunov stable `A`, `invasionDigraph A b`
is acyclic. -/
theorem acyclic_invasionDigraph_of_offDiag_nonneg {A : Matrix ι ι ℝ}
    (hA : A.IsVolterraLyapunovStable) {b : ι → ℝ} (hcoop : ∀ i j : ι, i ≠ j → 0 ≤ A i j) :
    ∀ I : Finset ι, ¬ Relation.TransGen (invasionDigraph A b).Adj I I := by
  have htrans {I₁ I₂ : Finset ι} (htr : Relation.TransGen (invasionDigraph A b).Adj I₁ I₂) :
      I₁ ⊂ I₂ := by induction htr with
    | single h => exact ssubset_of_invasionDigraph_adj_of_offDiag_nonneg hA hcoop h
    | tail _ h ih => exact ih.trans (ssubset_of_invasionDigraph_adj_of_offDiag_nonneg hA hcoop h)
  exact fun I htr ↦ lt_irrefl I (htrans htr)
end Papers.arxiv_2209_09802
end
