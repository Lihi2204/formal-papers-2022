module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Cai, Zhuoran Yang, Zhaoran Wang,
   "Reinforcement Learning from Partial Observation: Linear Function Approximation with Provable
   Sample Efficiency", arXiv:2204.09787 (v2), https://arxiv.org/abs/2204.09787. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09787.Concentration

/-!
# Concrete Non-Uniform Stochastic Inhabitant of `Algorithm1Run`

This module constructs a concrete non-uniform two-state, two-observation, two-action,
horizon-two episodic POMDP witness (`concretePOMDP`) together with explicit Assumptions 2.1, 2.2,
and 3.4 witnesses (`concreteAsmp1`, `concreteAsmp2`, `concreteAsmp3`) and a genuinely stochastic
one-round inhabitant `concreteAlgorithm1Run : concretePOMDP.Algorithm1Run ... ConcreteOmega` of
Algorithm 1 from Cai, Yang, and Wang (`arXiv:2204.09787v2`), under standard Lean axioms.

## Main declarations

* `concretePOMDP`, `concreteAsmp1`, `concreteAsmp2`, `concreteAsmp3`: concrete non-uniform
  POMDP (`3/4, 1/4` transitions and emissions) satisfying Assumptions 2.1, 2.2, and 3.4.
* `ConcreteOmega`, `concreteAlgorithm1Run`, `exists_concrete_algorithm1Run`: product sample space,
  one-round stochastic `Algorithm1Run` inhabitant, and joint non-vacuity theorem.
-/

public section

noncomputable section

open MeasureTheory Filter Finset Set Matrix
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2204_09787

open scoped EpisodicPOMDP

/-! ### Concrete Non-Uniform Stochastic Inhabitant of `Algorithm1Run` -/

section ConcreteAlgorithm1Run

private def concInit (s : Bool) : ℝ := if s then 2 / 3 else 1 / 3

private def concTrans (θ : Bool) (h : ℕ) (s' s a : Bool) : ℝ :=
  if h = 1 then
    if a then (if s' = s then 3 / 4 else 1 / 4) else (if s' = !s then 2 / 3 else 1 / 3)
  else if θ then
    if a then (if s' = s then 3 / 4 else 1 / 4) else (if s' = !s then 3 / 5 else 2 / 5)
  else
    if a then (if s' = s then 4 / 5 else 1 / 5) else (if s' = !s then 2 / 3 else 1 / 3)

private def concEmit (o s : Bool) : ℝ := if o = s then 3 / 4 else 1 / 4

private def concReward (o a : Bool) : ℝ := if o = a then 1 else 0

/-- Concrete non-uniform two-state, two-observation, two-action, horizon-two POMDP with two
distinct parameters (`Θ = Bool`) and `3/4, 1/4` transitions and emissions. -/
def concretePOMDP : EpisodicPOMDP Bool Bool Bool Bool where
  μS := Measure.count
  μO := Measure.count
  sigmaFinite_μS := inferInstance
  sigmaFinite_μO := inferInstance
  H := 2
  H_pos := by norm_num
  initDensity := concInit
  measurable_init := measurable_of_finite _
  init_nonneg s := by cases s <;> norm_num [concInit]
  init_integral := by rw [integral_count]; simp [concInit]; norm_num
  transDensity := concTrans
  measurable_trans _ _ _ := measurable_of_finite _
  trans_nonneg θ h s' s a := by
    by_cases hh : h = 1 <;> cases θ <;> cases a <;> cases s' <;> cases s <;>
      norm_num [concTrans, hh]
  trans_integral θ h s a := by
    rw [integral_count]
    by_cases hh : h = 1 <;> cases θ <;> cases a <;> cases s <;> simp [concTrans, hh] <;> norm_num
  emitDensity _ _ := concEmit
  measurable_emit _ _ := measurable_of_finite _
  emit_nonneg _ _ o s := by cases o <;> cases s <;> norm_num [concEmit]
  emit_integral _ _ s := by rw [integral_count]; cases s <;> simp [concEmit] <;> norm_num
  reward := concReward
  measurable_reward := measurable_of_finite _
  reward_nonneg o a := by cases o <;> cases a <;> norm_num [concReward]
  reward_le_one o a := by cases o <;> cases a <;> norm_num [concReward]
  thetaStar := true
  trans_one_eq θ := by ext s' s a; simp [concTrans]
  emit_one_eq _ := rfl
  emit_two_eq _ := rfl

private lemma integral_count_triple (f : Bool × Bool × Bool → ℝ) :
    ∫ x : Bool × Bool × Bool, f x ∂(Measure.count.prod (Measure.count.prod Measure.count)) =
      ∑ x : Bool × Bool × Bool, f x := by
  rw [integral_prod _ Integrable.of_finite]
  simp_rw [integral_prod _ (Integrable.of_finite (μ := Measure.count.prod Measure.count)),
    integral_count]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ ↦ (Fintype.sum_prod_type (fun p : Bool × Bool ↦ f (a, p))).symm

private lemma mem_indicator_hull {X : Type*} [Fintype X]
    {n : ℕ} (e : X ≃ Fin n) {f : X → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_sum : ∑ x, f x = 1) :
    f ∈ convexHull ℝ (Set.range fun i : Fin n ↦ fun x : X ↦ if e x = i then (1 : ℝ) else 0) := by
  let φ : Fin n → X → ℝ := fun i x ↦ if e x = i then (1 : ℝ) else 0
  have heq : f = ∑ i : Fin n, f (e.symm i) • φ i := by
    ext x; rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul, φ]
    rw [Finset.sum_eq_single (e x)]
    · simp
    · intro i _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_univ (e x)) hnot
  rw [heq]
  exact (convex_convexHull ℝ (Set.range φ)).sum_mem (fun i _ ↦ hf_nn _)
    (by rw [Equiv.sum_comp e.symm f]; exact hf_sum) (fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩)

private def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 0 else 1
  invFun i := i = 0
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def tripleEquivFin8 : (Bool × Bool × Bool) ≃ Fin 8 :=
  Fintype.equivFin (Bool × Bool × Bool)

private def concLK : LinearKernelPOMDP Bool Bool Bool Bool :=
  LinearKernelPOMDP.ofCountingPOMDP concretePOMDP rfl rfl

private lemma concLK_M : concLK.M = concretePOMDP :=
  LinearKernelPOMDP.ofCountingPOMDP_M concretePOMDP rfl rfl

private def concA1Base := concLK.hasLinearApprox

private lemma concSubPsi :
    convexHull ℝ (Set.range concA1Base.ψ) ⊆
      convexHull ℝ (Set.range fun (i : Fin 2) (s : Bool) ↦
        if boolEquivFin2 s = i then (1 : ℝ) else 0) := by
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  rintro _ ⟨j, rfl⟩
  refine mem_indicator_hull boolEquivFin2 (concA1Base.ψ_nonneg j) ?_
  have h := concA1Base.ψ_integral j
  rwa [show concLK.M.μS = Measure.count by rw [concLK_M]; rfl, integral_count] at h

private lemma concSubPhi :
    convexHull ℝ (Set.range concA1Base.φ) ⊆
      convexHull ℝ (Set.range fun (i : Fin 8) (x : Bool × Bool × Bool) ↦
        if tripleEquivFin8 x = i then (1 : ℝ) else 0) := by
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  rintro _ ⟨j, rfl⟩
  refine mem_indicator_hull tripleEquivFin8 (concA1Base.φ_nonneg j) ?_
  have h := concA1Base.φ_integral j
  rwa [show concLK.M.μO = Measure.count by rw [concLK_M]; rfl, integral_count_triple] at h

/-- Assumption 2.1 witness (`HasLinearApprox 2 8`) on `concretePOMDP` using indicator bases. -/
def concreteAsmp1 : concretePOMDP.HasLinearApprox 2 8 where
  ds_pos := by norm_num
  do_pos := by norm_num
  ψ i s := if boolEquivFin2 s = i then 1 else 0
  measurable_ψ _ := measurable_of_finite _
  ψ_nonneg i s := by split_ifs <;> norm_num
  ψ_integral i := by
    change ∫ s, (if boolEquivFin2 s = i then (1 : ℝ) else 0) ∂Measure.count = 1
    rw [integral_count]; fin_cases i <;> simp [boolEquivFin2]
  φ i x := if tripleEquivFin8 x = i then 1 else 0
  measurable_φ _ := measurable_of_finite _
  φ_nonneg i x := by split_ifs <;> norm_num
  φ_integral i := by
    change ∫ x : Bool × Bool × Bool, (if tripleEquivFin8 x = i then (1 : ℝ) else 0)
      ∂(Measure.count.prod (Measure.count.prod Measure.count)) = 1
    rw [integral_count_triple, Finset.sum_eq_single (tripleEquivFin8.symm i)]
    · simp
    · intro x _ hne
      simp [show tripleEquivFin8 x ≠ i from fun h ↦
        hne (tripleEquivFin8.injective (h.trans (tripleEquivFin8.apply_symm_apply i).symm))]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  forward_mem_hull := by
    have h := concA1Base.forward_mem_hull.trans concSubPsi; rwa [concLK_M] at h
  backward_mem_hull := by
    intro f hf
    rw [← concLK_M] at hf
    obtain ⟨g, hg, hfg⟩ := concA1Base.backward_mem_hull f hf
    exact ⟨g, concSubPsi hg, concLK_M ▸ hfg⟩
  obsTriple_mem_hull := by
    have h := concA1Base.obsTriple_mem_hull.trans concSubPhi; rwa [concLK_M] at h

/-- Assumption 2.2 witness (`HasInvertibleEmission`) on `concretePOMDP` via the explicit
inverse bridge kernel $Z(s, o) = \frac{3}{2}$ if $s = o$, $-\frac{1}{2}$ otherwise
($\gamma = 2$). -/
def concreteAsmp2 : concretePOMDP.HasInvertibleEmission concreteAsmp1 where
  Z _ _ s o := if s = o then 3 / 2 else -(1 / 2)
  γ := 2
  γ_pos := by norm_num
  measurable_Z _ _ := measurable_of_finite _
  integrable_Z_left _ _ _ := by change Integrable _ Measure.count; exact Integrable.of_finite
  l1_Z_le _ _ o := by
    change ∫ s : Bool, |if s = o then (3 / 2 : ℝ) else -(1 / 2)| ∂Measure.count ≤ 2
    rw [integral_count]; cases o <;> simp <;> norm_num
  left_inv_on_span _ _ _ _ f _ s := by
    simp_rw [concretePOMDP.emissionFun_apply]
    change ∫ o : Bool, (if s = o then (3 / 2 : ℝ) else -(1 / 2)) *
      (∫ s' : Bool, concEmit o s' * f s' ∂Measure.count) ∂Measure.count = f s
    simp_rw [integral_count]; cases s <;> simp [concEmit] <;> ring

private lemma isPsdKernel_eq {X : Type*} [Finite X] [DecidableEq X] :
    RKHS.IsPsdKernel (fun x y : X ↦ if x = y then (1 : ℝ) else 0) := by
  let _ := Fintype.ofFinite X
  rw [RKHS.isPsdKernel_iff]
  refine ⟨fun z₁ z₂ ↦ by by_cases h : z₁ = z₂ <;> simp [h, eq_comm], fun T z ↦ ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [RKHS.gramMatrix_apply, eq_comm], fun x ↦ ?_⟩
  have hquad : star x ⬝ᵥ
      RKHS.gramMatrix (fun a b : X ↦ if a = b then (1 : ℝ) else 0) z *ᵥ x =
      ∑ c : X, (∑ i : Fin T, if z i = c then x i else 0) ^ 2 := by
    have h1 : star x ⬝ᵥ
        RKHS.gramMatrix (fun a b : X ↦ if a = b then (1 : ℝ) else 0) z *ᵥ x =
        ∑ i : Fin T, ∑ j : Fin T, x i * ((if z i = z j then (1 : ℝ) else 0) * x j) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial,
        RKHS.gramMatrix_apply, Finset.mul_sum]
    have h2 : ∑ c : X, (∑ i : Fin T, if z i = c then x i else 0) ^ 2 =
        ∑ i : Fin T, ∑ j : Fin T, ∑ c : X,
          (if z i = c then x i else 0) * (if z j = c then x j else 0) := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [h1, h2]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single (z i)]
    · by_cases hij : z i = z j <;> simp [hij, eq_comm]
    · intro c _ hc; simp [Ne.symm hc]
    · intro hnot; exact absurd (Finset.mem_univ (z i)) hnot
  rw [hquad]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Assumption 3.4 witness (`HasRKHSKernel`) on `concretePOMDP` using the discrete Kronecker kernel
on `Bool × Bool × Bool`, for which $G = I_8$ and $\alpha = 1$. -/
def concreteAsmp3 : concretePOMDP.HasRKHSKernel concreteAsmp1 where
  k x y := if x = y then 1 else 0
  psd_k := isPsdKernel_eq
  cont_k := continuous_of_discreteTopology
  abs_k_le_one x y := by split_ifs <;> norm_num
  α := 1
  α_pos := zero_lt_one
  eigenvalues_ge := by
    intro _ i
    let k : (Bool × Bool × Bool) → (Bool × Bool × Bool) → ℝ := fun x y ↦ if x = y then 1 else 0
    have hG_eq : concretePOMDP.gramG concreteAsmp1 k = 1 := by
      ext r c
      rw [concretePOMDP.gramG_apply, concretePOMDP.embedK_def, concretePOMDP.embedK_def]
      have hint_φ : ∀ j : Fin 8, Integrable (fun z ↦ concreteAsmp1.φ j z •
          RKHS.kerFun (RKHS.OfKernel (RKHS.toOpKernel k)) z 1)
          (concretePOMDP.μO.prod (concretePOMDP.μO.prod concretePOMDP.μO)) := fun j ↦
        RKHS.integrable_smul_kerFun_one_of_abs_le (C := (1 : ℝ)) continuous_of_discreteTopology
          (integrable_of_integral_eq_one (concreteAsmp1.φ_integral j))
          fun x y ↦ by dsimp [k]; split_ifs <;> norm_num
      rw [RKHS.inner_kernelMeanEmbed (hint_φ r) (hint_φ c)]
      change ∫ x, (∫ y, _ ∂(Measure.count.prod (Measure.count.prod Measure.count)))
        ∂(Measure.count.prod (Measure.count.prod Measure.count)) = _
      rw [integral_count_triple]; simp_rw [integral_count_triple]
      rw [Finset.sum_eq_single (tripleEquivFin8.symm r)]
      · rw [Finset.sum_eq_single (tripleEquivFin8.symm r)]
        · by_cases hrc : r = c <;> simp [concreteAsmp1, k, hrc, Matrix.one_apply]
        · intro y _ hy; simp [k, Ne.symm hy]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · intro x _ hx
        simp [concreteAsmp1, show tripleEquivFin8 x ≠ r from fun h ↦
          hx (tripleEquivFin8.injective (h.trans (tripleEquivFin8.apply_symm_apply r).symm))]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    let hH := concretePOMDP.isHermitian_gramG concreteAsmp1 k
    have hspec := hH.eigenvalues_eq i
    have hmul : concretePOMDP.gramG concreteAsmp1 k *ᵥ ⇑(hH.eigenvectorBasis i) =
        ⇑(hH.eigenvectorBasis i) :=
      (congrArg (fun M ↦ M *ᵥ ⇑(hH.eigenvectorBasis i)) hG_eq).trans (Matrix.one_mulVec _)
    rw [hmul] at hspec
    have hinner := real_inner_self_eq_norm_sq (hH.eigenvectorBasis i)
    rw [hH.eigenvectorBasis.orthonormal.1 i, one_pow,
      EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simp only [star_trivial] at hinner hspec
    exact (show hH.eigenvalues i = 1 by simpa [hinner] using hspec).ge

private def concPiZero : DetPolicy Bool Bool where
  act _ _ := false
  measurable_act _ := measurable_const

private abbrev PolicyKey := ((Fin 1 → Bool) → Bool) × ((Fin 2 → Bool) → Bool)

private def policyKey (π : DetPolicy Bool Bool) : PolicyKey := (π.act 1, π.act 2)

private def liftPolicyKey (k : PolicyKey) : DetPolicy Bool Bool where
  act h obs :=
    if h1 : h = 1 then k.1 (obs ∘ Fin.cast h1.symm)
    else if h2 : h = 2 then k.2 (obs ∘ Fin.cast h2.symm)
    else false
  measurable_act _ := measurable_of_finite _

private lemma totalRewardValue_eq_of_act12 (θ : Bool) (π₁ π₂ : DetPolicy Bool Bool)
    (h1 : π₁.act 1 = π₂.act 1) (h2 : π₁.act 2 = π₂.act 2) :
    concretePOMDP.totalRewardValue θ π₁ = concretePOMDP.totalRewardValue θ π₂ := by
  have hdens : ∀ ω : Traj Bool Bool 3,
      concretePOMDP.trajJointDensityDo θ π₁ (fun _ ↦ none) ω =
        concretePOMDP.trajJointDensityDo θ π₂ (fun _ ↦ none) ω := fun ω ↦ by
    simp only [concretePOMDP.trajJointDensityDo_succ_succ, concretePOMDP.trajJointDensityDo_one,
      Option.getD_none, h1, h2]
  have hmeas : concretePOMDP.trajMeasure θ π₁ 3 = concretePOMDP.trajMeasure θ π₂ 3 := by
    simp only [concretePOMDP.trajMeasure_def, concretePOMDP.trajMeasureDo_def, hdens]
  have hhist : ∀ ω : Traj Bool Bool 3,
      Traj.toFullHist π₁ (fun _ ↦ none) ω = Traj.toFullHist π₂ (fun _ ↦ none) ω := fun ω ↦ by
    ext i
    · simp
    · fin_cases i <;> simp [h1, h2]
  rw [concretePOMDP.totalRewardValue_apply, concretePOMDP.totalRewardValue_apply]
  change ∫ ω : Traj Bool Bool 3,
      fullHistTotalReward concretePOMDP.reward 2 (Traj.toFullHist π₁ (fun _ ↦ none) ω)
        ∂(concretePOMDP.trajMeasure θ π₁ 3) =
    ∫ ω : Traj Bool Bool 3,
      fullHistTotalReward concretePOMDP.reward 2 (Traj.toFullHist π₂ (fun _ ↦ none) ω)
        ∂(concretePOMDP.trajMeasure θ π₂ 3)
  simp_rw [hhist, hmeas]

section OptPair

private def optFinset (S : Set Bool) : Finset (Bool × PolicyKey) := by
  classical
  exact (Finset.univ.filter (· ∈ S)) ×ˢ Finset.univ

private lemma optFinset_nonempty {S : Set Bool} (hS : S.Nonempty) : (optFinset S).Nonempty := by
  classical
  obtain ⟨θ₀, hθ₀⟩ := hS
  exact ⟨(θ₀, policyKey concPiZero), Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ₀⟩, Finset.mem_univ _⟩⟩

private def optPair (S : Set Bool) : Bool × DetPolicy Bool Bool := by
  classical
  exact if h : S.Nonempty then
    let hex := Finset.exists_max_image (optFinset S)
      (fun p ↦ concretePOMDP.totalRewardValue p.1 (liftPolicyKey p.2)) (optFinset_nonempty h)
    (hex.choose.1, liftPolicyKey hex.choose.2)
  else (concretePOMDP.thetaStar, concPiZero)

private lemma optPair_spec {S : Set Bool} (hS : S.Nonempty) :
    (optPair S).1 ∈ S ∧
      ∀ θ' ∈ S, ∀ π' : DetPolicy Bool Bool,
        concretePOMDP.totalRewardValue θ' π' ≤
          concretePOMDP.totalRewardValue (optPair S).1 (optPair S).2 := by
  classical
  let hex := Finset.exists_max_image (optFinset S)
    (fun p ↦ concretePOMDP.totalRewardValue p.1 (liftPolicyKey p.2)) (optFinset_nonempty hS)
  have hopt : optPair S = (hex.choose.1, liftPolicyKey hex.choose.2) := by simp [optPair, hS]
  rw [hopt]
  refine ⟨(Finset.mem_filter.mp (Finset.mem_product.mp hex.choose_spec.1).1).2,
    fun θ' hθ' π' ↦ ?_⟩
  rw [totalRewardValue_eq_of_act12 θ' π' (liftPolicyKey (policyKey π'))
    (by ext obs; simp [liftPolicyKey, policyKey]) (by ext obs; simp [liftPolicyKey, policyKey])]
  exact hex.choose_spec.2 (θ', policyKey π') (Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ'⟩, Finset.mem_univ _⟩)

end OptPair

/-- Sample space for the one-round concrete `Algorithm1Run` witness: one observation triple per
interventional action pair `(a, a') : Bool × Bool`. -/
abbrev ConcreteOmega := Bool → Bool → Bool × Bool × Bool

private lemma measurableSingletonClass_concreteOmega : MeasurableSingletonClass ConcreteOmega :=
  ⟨fun ω₀ ↦ by
    rw [show ({ω₀} : Set ConcreteOmega) =
        ⋂ a : Bool, ⋂ a' : Bool, (fun ω : ConcreteOmega ↦ ω a a') ⁻¹' {ω₀ a a'} from by
      ext ω; simp [funext_iff]]
    exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun a' ↦
      ((measurable_pi_apply a').comp (measurable_pi_apply a)) (MeasurableSet.singleton _)⟩

private def concreteMeasure : Measure ConcreteOmega :=
  Measure.pi fun a : Bool ↦ Measure.pi fun a' : Bool ↦
    concretePOMDP.obsTripleMeasure concretePOMDP.thetaStar concPiZero.toMixing 2 a a'

private instance : IsProbabilityMeasure concreteMeasure := by
  have : ∀ a a' : Bool, IsProbabilityMeasure
      (concretePOMDP.obsTripleMeasure concretePOMDP.thetaStar concPiZero.toMixing 2 a a') :=
    fun a a' ↦
      concretePOMDP.isProbabilityMeasure_obsTripleMeasure concreteAsmp1 le_rfl le_rfl a a' _
  have : ∀ a : Bool, IsProbabilityMeasure (Measure.pi fun a' : Bool ↦
      concretePOMDP.obsTripleMeasure concretePOMDP.thetaStar concPiZero.toMixing 2 a a') :=
    fun _ ↦ inferInstance
  dsimp [concreteMeasure]; infer_instance

private def concreteFiltration : Filtration ℕ (inferInstance : MeasurableSpace ConcreteOmega) where
  seq n := if n = 0 then ⊥ else inferInstance
  mono' i j hij := by
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi, show j ≠ 0 by omega]
  le' n := by by_cases hn : n = 0 <;> simp [hn]

private def concreteConfSet (β : ℝ) (k : ℕ) (ω : ConcreteOmega) : Set Bool :=
  concretePOMDP.confidenceSet concreteAsmp1 concreteAsmp2 concreteAsmp3
    (fun h a a' ↦ EpisodicPOMDP.empTripleMeasure (fun _ _ a a' ω ↦ ω a a') k h a a' ω) β k

/-- Concrete non-vacuous stochastic inhabitant of `Algorithm1Run` on `concretePOMDP` for
`K = 1`, `H = 2`, `A = Bool`, arbitrary confidence level `β > 0`, with product sample law
`concreteMeasure`. -/
def concreteAlgorithm1RunWithBeta (β : ℝ) (hβ : 0 < β) :
    concretePOMDP.Algorithm1Run concreteAsmp1 concreteAsmp2 concreteAsmp3 ConcreteOmega where
  K := 1
  K_pos := zero_lt_one
  β := β
  β_pos := hβ
  ℙ := concreteMeasure
  prob := inferInstance
  ℱ := concreteFiltration
  sample _ _ a a' ω := ω a a'
  measurable_sample i _ a a' := by
    change Measurable[if i + 1 = 0 then ⊥ else inferInstance] _
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero i)]
    exact (measurable_pi_apply a').comp (measurable_pi_apply a)
  pi n ω := if n = 0 then concPiZero else (optPair (concreteConfSet β n ω)).2
  theta k ω := (optPair (concreteConfSet β k ω)).1
  pi_zero_const _ _ := rfl
  obsTripleMeasure_adapted i h a a' g _ _ := by
    by_cases hi : i = 0
    · subst hi
      change Measurable[⊥] (fun _ ↦ ∫ y, g y ∂(concretePOMDP.obsTripleMeasure
        concretePOMDP.thetaStar concPiZero.toMixing h a a'))
      exact measurable_const
    · change Measurable[if i = 0 then ⊥ else inferInstance] _
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      have _ := measurableSingletonClass_concreteOmega
      exact measurable_of_finite _
  condLaw i hi h hh a a' s hs g hg _ := by
    have hi0 : i = 0 := by omega
    subst hi0
    have hh2 : h = 2 := by
      obtain ⟨h2, hle⟩ := Finset.mem_Icc.mp hh
      have hH : concretePOMDP.H = 2 := rfl; omega
    subst hh2
    have hs_bot : MeasurableSet[⊥] s := hs
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs_bot with rfl | rfl
    · simp
    · simp only [Measure.restrict_univ, ite_true]
      have : ∀ b b' : Bool, IsProbabilityMeasure
          (concretePOMDP.obsTripleMeasure concretePOMDP.thetaStar concPiZero.toMixing 2 b b') :=
        fun b b' ↦
          concretePOMDP.isProbabilityMeasure_obsTripleMeasure concreteAsmp1 le_rfl le_rfl b b' _
      have hmp : MeasurePreserving (fun ω : ConcreteOmega ↦ ω a a') concreteMeasure
          (concretePOMDP.obsTripleMeasure concretePOMDP.thetaStar concPiZero.toMixing 2 a a') :=
        (measurePreserving_eval _ a').comp (measurePreserving_eval _ a)
      have hmeas : Measurable (fun ω : ConcreteOmega ↦ ω a a') :=
        (measurable_pi_apply a').comp (measurable_pi_apply a)
      rw [← hmp.map_eq, integral_map hmeas.aemeasurable hg.aestronglyMeasurable]
      simp
  optimistic k hk ω hne := by
    have hk1 : k = 1 := by obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk; omega
    subst hk1; simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]; exact optPair_spec hne

@[simp] lemma concreteAlgorithm1RunWithBeta_K (β : ℝ) (hβ : 0 < β) :
    (concreteAlgorithm1RunWithBeta β hβ).K = 1 := by rfl

@[simp] lemma concreteAlgorithm1RunWithBeta_β (β : ℝ) (hβ : 0 < β) :
    (concreteAlgorithm1RunWithBeta β hβ).β = β := by rfl

/-- Concrete non-vacuous stochastic inhabitant of `Algorithm1Run` on `concretePOMDP` for
`K = 1`, `H = 2`, `A = Bool`, `β = 1`, with product sample law `concreteMeasure`. -/
def concreteAlgorithm1Run :
    concretePOMDP.Algorithm1Run concreteAsmp1 concreteAsmp2 concreteAsmp3 ConcreteOmega :=
  concreteAlgorithm1RunWithBeta 1 zero_lt_one

/-- Non-vacuity witness: `concretePOMDP` has non-uniform `3/4, 1/4` emissions and transitions and
admits the genuinely stochastic inhabitant `concreteAlgorithm1Run`. -/
theorem exists_concrete_algorithm1Run :
    concretePOMDP.emitDensity concretePOMDP.thetaStar 1 true true = 3 / 4 ∧
      concretePOMDP.transDensity concretePOMDP.thetaStar 1 true true true = 3 / 4 ∧
      Nonempty (concretePOMDP.Algorithm1Run concreteAsmp1 concreteAsmp2 concreteAsmp3
        ConcreteOmega) :=
  ⟨by simp [concretePOMDP, concEmit], by simp [concretePOMDP, concTrans], ⟨concreteAlgorithm1Run⟩⟩

end ConcreteAlgorithm1Run

end Papers.arxiv_2204_09787
