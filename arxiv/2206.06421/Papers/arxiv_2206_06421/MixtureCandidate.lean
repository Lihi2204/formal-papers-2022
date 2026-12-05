module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min-ge Xie, Peng Wang, "Repro Samples
   Method for Finite- and Large-Sample Inferences", arXiv:2206.06421 (v1),
   https://arxiv.org/abs/2206.06421. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.SetBernoulli.Divisibility
public import Papers.arxiv_2206_06421.Defs
public import Papers.arxiv_2206_06421.MixtureGeometry
public import Papers.arxiv_2206_06421.MixtureInference
public import Papers.arxiv_2206_06421.NuisanceCandidate

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Normal Mixture Modified-BIC Candidate Screening and Coverage (`arXiv:2206.06421v1`, Sec. 4.3)

Section 4.3 and Appendix I-C (`\label{eq:modefied_BIC}`, Lemma 9
`\label{lem:bound_single_ustar}` [cluster-wise modified-BIC form], Lemma 10
`\label{lemma:bound_of_C_d_mixture}`, and Theorem 6 `\label{thm:bound_of_C_d_mixture}`) of Xie &
Wang (`arXiv:2206.06421v1`), under standard Lean axioms.
-/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2206_06421
open Asymptotics Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open MembershipAssignment (expandClusterVec_apply finrank_clusterSpan mixtureDataVec_apply
  mixtureNoiseVec_apply mixtureNoiseVec_const)
open scoped ENNReal NNReal RealInnerProductSpace Topology
local notation:max "Euc(" n ")" => EuclideanSpace ℝ (Fin n)
local notation:max "stdG(" n ")" => stdGaussian (EuclideanSpace ℝ (Fin n))
local notation:max "MA(" n ", " τ ")" => MembershipAssignment n τ
private lemma reindex_assign {n τ} (M : MA(n, τ)) (e i) :
    (M.reindex e).assign i = e (M.assign i) := rfl
private lemma mixtureA_def {n τ} (M : MA(n, τ)) (y : Euc(n)) (k : Fin τ) :
    mixtureA M y k = (∑ i ∈ M.clusterSet k, y i) / (M.clusterSet k).card := rfl
private lemma mixtureB_def {n τ} (M : MA(n, τ)) (y : Euc(n)) (k : Fin τ) :
    mixtureB M y k = ‖clusterResidVec M k y‖ := rfl
private lemma sqCos_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v₁ v₂ : E) :
    sqCos v₁ v₂ = ⟪v₁, v₂⟫ ^ 2 / (‖v₁‖ ^ 2 * ‖v₂‖ ^ 2) := rfl
private lemma condTauProb_def {n τ} (M : MA(n, τ)) (τ_hat : Euc(n) → ℕ) (a b : Fin τ → ℝ) (k) :
    condTauProb M τ_hat a b k =
      (stdG(n)).real {u | τ_hat (mixtureReconstruct M a b (mixtureC M u)) = k} := rfl
private lemma mixtureTailF_def {n τ} (M : MA(n, τ)) (τ_hat : Euc(n) → ℕ) (a b : Fin τ → ℝ) (w) :
    mixtureTailF M τ_hat a b w = ∑' k, if condTauProb M τ_hat a b w < condTauProb M τ_hat a b k
      then condTauProb M τ_hat a b k else 0 := rfl
private lemma mixtureBorelSet_def {n τ} (M : MA(n, τ)) (τ_hat : Euc(n) → ℕ) (α : ℝ) (t) :
    t ∈ mixtureBorelSet M τ_hat α ↔
      mixtureTailF M τ_hat t.1 t.2.1 (τ_hat (mixtureReconstruct M t.1 t.2.1 t.2.2)) ≤ α := Iff.rfl
/-! ### Section 4.3: Discrete mixture candidates, modified BIC, and screened confidence sets -/
/-- Discrete normal mixture structure candidate `(τ, M_τ)` pairing cluster count and assignment. -/
abbrev MixtureDiscreteParam (n : ℕ) := Σ τ : ℕ, MA(n, τ)
private lemma pRm {α} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {s} (t : Set α)
    (h : s ⊆ t) : μ.real s ≤ μ.real t := measureReal_mono h (measure_ne_top _ _)
open Submodule hiding ext
open Finset hiding mem_univ Ioo Ioc
local notation:max "MDP(" n ")" => MixtureDiscreteParam n
local notation:max "mcG(" n ", " N ")" => Measure.pi fun _ : Fin N ↦ stdG(n)
local notation:max "mDV" => MembershipAssignment.mixtureDataVec
local notation:max "mNV" => MembershipAssignment.mixtureNoiseVec
local notation:max "eCV" => MembershipAssignment.expandClusterVec
local notation:max "cRV" => clusterResidVec
local notation:max "sP" => Submodule.starProjection
local notation:max "mRn" => measureReal_nonneg
local notation:max "mLeL" => mul_le_mul_of_nonneg_left
local notation:max "mLeR" => mul_le_mul_of_nonneg_right
local notation:max "pLeL" => pow_le_pow_left₀
local notation:max "rInL" => real_inner_smul_left
local notation:max "rInR" => real_inner_smul_right
local notation:max "spOV" => starProjection_orthogonal_val
local notation:max "spAM" => starProjection_apply_mem
local notation:max "mC" => measurable_const
local notation:max "mPA" => measurable_pi_apply
local notation:max "gR1" => gaussianReal 0 1
local notation:max "sR(" n ")" => Measure.real stdG(n)
local notation:max "mRU" => measureReal_union_le
local notation:max "eS" => EuclideanSpace.single
local notation "sqLe" => le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
local notation "bp" => by positivity
local notation "bo" => by omega
private lemma stdGLaw (n) : HasLaw id stdG(n) stdG(n) := ⟨aemeasurable_id, Measure.map_id⟩
private lemma finMDP (n) : Finite MDP(n) := Finite.of_injective (fun κ ↦ (⟨⟨κ.1,
  Nat.lt_succ_of_le κ.2.le_sample_size⟩, κ.2⟩ : Σ τ : Fin (n + 1), MA(n, τ.1))) fun ⟨_, _⟩
  ⟨_, _⟩ h ↦ by cases congrArg (·.1.1) h; exact Sigma.ext rfl (Sigma.ext_iff.mp h).2
private lemma cRV_smul {n τ} (M : MA(n, τ)) k (c : ℝ) x : cRV M k (c • x) = c • cRV M k x := by
  ext i; by_cases h : M.assign i = k <;> simp [mixtureA_def, h, ← mul_sum, mul_div_assoc]; ring
private lemma cRV_add {n τ} (M : MA(n, τ)) k x y : cRV M k (x + y) = cRV M k x + cRV M k y := by
  ext i; by_cases h : M.assign i = k <;> simp [mixtureA_def, h, sum_add_distrib, add_div]; ring
private lemma cRV_sub {n τ} (M : MA(n, τ)) k x y : cRV M k (x - y) = cRV M k x - cRV M k y := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ, cRV_add, cRV_smul, neg_one_smul, ← sub_eq_add_neg]
/-- Heteroscedastic cluster-wise residual sum of squares minimized over `(μ, σ)`. -/
def mixtureClusterRSS {n τ : ℕ} (M : MA(n, τ)) (y u_star : Euc(n)) : ℝ :=
  ⨅ (μ : Fin τ → ℝ) (σ : Fin τ → ℝ), ‖y - mDV M μ σ u_star‖ ^ 2
local notation:max "mRSS" => mixtureClusterRSS
private lemma mRSS_le {n τ} (M : MA(n, τ)) (y u_s : Euc(n)) (μ σ : Fin τ → ℝ) : mRSS M y u_s ≤
    ‖y - mDV M μ σ u_s‖ ^ 2 := (ciInf_le ⟨0, fun _ ⟨_, h⟩ ↦ h ▸ le_ciInf fun _ ↦ bp⟩ μ).trans
  (ciInf_le ⟨0, fun _ ⟨_, h⟩ ↦ h ▸ bp⟩ σ)
/-- Linear parameterization `(μ, σ) ↦ M μ + diag(M σ) u*` from `ℝ^τ × ℝ^τ` into `Euc(n)`. -/
def clusterDataLinearMap {n τ : ℕ} (M : MA(n, τ)) (u_star : Euc(n)) : ((Fin τ → ℝ) × (Fin τ →
    ℝ)) →ₗ[ℝ] Euc(n) := ⟨⟨fun p ↦ mDV M p.1 p.2 u_star, fun _ _ ↦ by ext; simp; ring⟩,
  fun _ _ ↦ by ext; simp; ring⟩
/-- The `2τ`-dimensional linear span `{M μ + diag(M σ) u*}` spanned by cluster means and `u*`. -/
def clusterModelSpan {n τ : ℕ} (M : MA(n, τ)) (u_star : Euc(n)) : Submodule ℝ Euc(n) :=
  LinearMap.range (clusterDataLinearMap M u_star)
/-- `mixtureClusterRSS` is always nonnegative. -/
theorem mixtureClusterRSS_nonneg {n τ : ℕ} (M : MA(n, τ)) (y u_star : Euc(n)) : 0 ≤
    mixtureClusterRSS M y u_star := le_ciInf fun _ ↦ le_ciInf fun _ ↦ bp
local notation:max "mNR" => mixtureClusterRSS_nonneg
/-- `mixtureClusterRSS` equals the squared norm onto `(clusterModelSpan M u*)ᗮ`. -/
theorem mixtureClusterRSS_eq_norm_sq_starProjection {n τ : ℕ} (M : MA(n, τ)) (y u_star : Euc(n)) :
    mixtureClusterRSS M y u_star = ‖(clusterModelSpan M u_star)ᗮ.starProjection y‖ ^ 2 := by
  let K := clusterModelSpan M u_star; obtain ⟨⟨μ₀, σ₀⟩, h₀⟩ := spAM K y
  change mDV M μ₀ σ₀ u_star = sP K y at h₀
  refine le_antisymm ((mRSS_le M y u_star μ₀ σ₀).trans_eq (by rw [h₀, spOV])) <| le_ciInf fun μ ↦
    le_ciInf fun σ ↦ by
    have ho : ⟪sP K y - mDV M μ σ u_star, sP Kᗮ y⟫ = 0 := (mem_orthogonal K _).mp (spAM Kᗮ y) _
      (K.sub_mem (spAM K y) ⟨(μ, σ), rfl⟩)
    rw [show y - mDV M μ σ u_star = sP K y - mDV M μ σ u_star + sP Kᗮ y from by rw [spOV]; abel,
      norm_add_sq_real, ho, mul_zero, add_zero]; exact le_add_of_nonneg_left bp
/-- Continuity of `y ↦ mixtureClusterRSS M y u_star` for any fixed `u_star`. -/
@[fun_prop] theorem continuous_mixtureClusterRSS_left {n τ : ℕ} (M : MA(n, τ)) (u_star : Euc(n)) :
    Continuous (fun y ↦ mixtureClusterRSS M y u_star) := by
  simp_rw [mixtureClusterRSS_eq_norm_sq_starProjection]; fun_prop
private lemma sqCos_pos_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v : E}
    (h : 0 < sqCos u v) : 0 < ‖u‖ ∧ 0 < ‖v‖ := ⟨norm_pos_iff.mpr fun e ↦ by
  simp [sqCos_def, e] at h, norm_pos_iff.mpr fun e ↦ by simp [sqCos_def, e] at h⟩
private lemma spSpan {n} (u w : Euc(n)) : sP (ℝ ∙ u) w = (⟪u, w⟫ / ‖u‖ ^ 2) • u :=
  eq_starProjection_of_mem_orthogonal (Submodule.smul_mem _ _ (mem_span_singleton_self u))
    ((mem_orthogonal _ _).mpr fun z hz ↦ by
      obtain ⟨c, rfl⟩ := mem_span_singleton.mp hz; rcases eq_or_ne u 0 with rfl | hu; · simp
      rw [rInL, inner_sub_right, rInR, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hu]; ring)
private lemma nSqOrth {n} (u w : Euc(n)) :
    ‖sP (ℝ ∙ u)ᗮ w‖ ^ 2 = ‖w‖ ^ 2 - ⟪u, w⟫ ^ 2 / ‖u‖ ^ 2 := by
  rw [spOV, spSpan]; rcases eq_or_ne u 0 with rfl | hu; · simp
  rw [norm_sub_sq_real, rInR, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm w u]
  field_simp [norm_ne_zero_iff.mpr hu]; ring
private lemma nSqOrth_le {n} {w u_s : Euc(n)} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ : γ ≤ 1) (hcos : 1 - γ ^ 2
    < sqCos w u_s) : ‖sP (ℝ ∙ u_s)ᗮ w‖ ^ 2 ≤ γ ^ 2 * ‖w‖ ^ 2 := by
  have hne := sqCos_pos_norm (by nlinarith only [hγ₀, hγ, hcos] : 0 < sqCos w u_s)
  rw [nSqOrth, show ‖w‖ ^ 2 - ⟪u_s, w⟫ ^ 2 / ‖u_s‖ ^ 2 = (1 - sqCos w u_s) * ‖w‖ ^ 2 from by
    rw [sqCos_def, real_inner_comm u_s w]; field_simp [hne.1.ne', hne.2.ne']]
  exact mLeR (by linarith only [hcos]) bp
private lemma nSqRes {n τ} (M : MA(n, τ)) (x : Euc(n)) :
    ‖M.residProj x‖ ^ 2 = ∑ m : Fin τ, ‖cRV M m x‖ ^ 2 := by
  rw [← sum_clusterResidVec M x]; exact Finset.univ.induction_on (by simp) fun a s ha ih ↦ by
    rw [sum_insert ha, sum_insert ha, norm_add_sq_real, ih, inner_sum, sum_eq_zero fun m hm ↦
      inner_clusterResidVec_eq_zero_of_ne M (ne_of_mem_of_not_mem hm ha).symm x]; ring
/-- Closed-form cluster-wise block residual decomposition of `mixtureClusterRSS`. -/
theorem mixtureClusterRSS_eq_sum {n τ : ℕ} (M : MA(n, τ)) (y u_star : Euc(n)) : mixtureClusterRSS
    M y u_star = ∑ k : Fin τ, (‖clusterResidVec M k y‖ ^ 2 - ⟪clusterResidVec M k u_star,
    clusterResidVec M k y⟫ ^ 2 / ‖clusterResidVec M k u_star‖ ^ 2) := by
  let σ₀ k := ⟪cRV M k u_star, cRV M k y⟫ / ‖cRV M k u_star‖ ^ 2
  let μ₀ k := mixtureA M y k - σ₀ k * mixtureA M u_star k; let d₀ := y - mDV M μ₀ σ₀ u_star
  have hd₀ : M.hatProj d₀ = 0 := by
    ext i; rw [M.hatProj_apply, PiLp.zero_apply, div_eq_zero_iff]; left
    rw [sum_congr rfl fun j hj ↦ show d₀ j = y j - (μ₀ (M.assign i) + σ₀ (M.assign i) * u_star
      j) from by simp [d₀, (M.mem_clusterSet _ j).mp hj], sum_sub_distrib, sum_add_distrib,
      sum_const, nsmul_eq_mul, ← mul_sum]; dsimp [μ₀]; simp_rw [mixtureA_def]
    field_simp [Nat.cast_ne_zero.mpr (M.clusterSet_nonempty _).card_pos.ne']; ring
  refine le_antisymm ((mRSS_le M y u_star μ₀ σ₀).trans_eq <| by
    rw [M.norm_sq_eq_hatProj_add_residProj d₀, hd₀, norm_zero, zero_pow two_ne_zero, zero_add,
      nSqRes]
    exact sum_congr rfl fun k _ ↦ by
      rw [cRV_sub, clusterResidVec_mixtureDataVec, ← spSpan, ← spOV, nSqOrth])
    (le_ciInf fun μ ↦ le_ciInf fun σ ↦ by
      let d := y - mDV M μ σ u_star; simp_rw [← nSqOrth]
      refine (sum_le_sum fun k _ ↦ pLeL bp ((by
        rw [cRV_sub, clusterResidVec_mixtureDataVec, map_sub, map_smul,
          starProjection_orthogonal_apply_eq_zero (mem_span_singleton_self (cRV M k u_star)),
          smul_zero, sub_zero] : sP (ℝ ∙ cRV M k u_star)ᗮ (cRV M k d) = sP (ℝ ∙ cRV M k u_star)ᗮ
          (cRV M k y)) ▸ norm_starProjection_apply_le _ _) 2).trans <| by
        rw [← nSqRes]; linarith [M.norm_sq_eq_hatProj_add_residProj d, sq_nonneg ‖M.hatProj d‖])
/-- Scale invariance `mixtureClusterRSS M y (c • u_star) = mixtureClusterRSS M y u_star`. -/
theorem mixtureClusterRSS_smul_right {n τ : ℕ} (M : MA(n, τ)) (y u_star : Euc(n)) {c : ℝ} (hc : c ≠
    0) : mixtureClusterRSS M y (c • u_star) = mixtureClusterRSS M y u_star := by
  simp only [mixtureClusterRSS_eq_sum]; exact sum_congr rfl fun k _ ↦ by rw [cRV_smul, rInL,
    norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]
/-- Relabeling invariance `mixtureClusterRSS (M.reindex e) y u_star`. -/
theorem mixtureClusterRSS_reindex {n τ : ℕ} (M : MA(n, τ)) (e : Fin τ ≃ Fin τ) (y u_star : Euc(n)) :
    mixtureClusterRSS (M.reindex e) y u_star = mixtureClusterRSS M y u_star :=
  le_antisymm (le_ciInf fun μ ↦ le_ciInf fun σ ↦ (mRSS_le (M.reindex e) y u_star (μ ∘ e.symm) (σ ∘
    e.symm)).trans_eq (by congr 2; ext i; simp [reindex_assign])) (le_ciInf fun μ ↦ le_ciInf fun σ ↦
    (mRSS_le M y u_star (μ ∘ e) (σ ∘ e)).trans_eq (by congr 2))
/-- Modified BIC objective `n log ((RSS_M + 1) / n) + 2 λ τ log n`. -/
def modifiedBICObj {n τ : ℕ} (lam : ℝ) (M : MA(n, τ)) (y u_star : Euc(n)) : ℝ :=
  (n : ℝ) * log ((mRSS M y u_star + 1) / (n : ℝ)) + 2 * lam * (τ : ℝ) * log n
/-- Relabeling invariance of `modifiedBICObj` under `M.reindex e`. -/
theorem modifiedBICObj_reindex {n τ : ℕ} (lam : ℝ) (M : MA(n, τ)) (e : Fin τ ≃ Fin τ) (y u_star :
    Euc(n)) : modifiedBICObj lam (M.reindex e) y u_star = modifiedBICObj lam M y u_star := by
  simp [modifiedBICObj, mixtureClusterRSS_reindex]
/-- Equivalence-class tie: assignments with identical `clusterSpan` tie in `modifiedBICObj`. -/
theorem modifiedBICObj_eq_of_clusterSpan_eq {n τ₁ τ₂ : ℕ} (lam : ℝ) (M₁ : MA(n, τ₁)) (M₂ : MA(n,
    τ₂)) (hspan : M₁.clusterSpan = M₂.clusterSpan) (y u_star : Euc(n)) : modifiedBICObj lam M₁ y
    u_star = modifiedBICObj lam M₂ y u_star := by
  have htau : τ₁ = τ₂ := by rw [← M₁.finrank_clusterSpan, hspan, M₂.finrank_clusterSpan]
  have hle {ta tb} (Ma : MA(n, ta)) (Mb : MA(n, tb)) (hab : Ma.clusterSpan = Mb.clusterSpan) :
      clusterModelSpan Ma u_star ≤ clusterModelSpan Mb u_star := by
    have hdir i j (hij : Mb.assign i = Mb.assign j) : Ma.assign i = Ma.assign j := by
      by_contra h
      have h1 : (if Ma.assign i = Ma.assign i then (1 : ℝ) else 0) = if Ma.assign j = Ma.assign i
        then 1 else 0 := (hab ▸ Ma.expandClusterVec_mem_clusterSpan fun k ↦ if k = Ma.assign i then
        1 else 0) i j hij
      simp [Ne.symm h] at h1
    exact fun _ ⟨⟨μ, σ⟩, hx⟩ ↦ ⟨(fun k ↦ μ (Ma.assign (Mb.surjective k).choose), fun k ↦ σ
      (Ma.assign (Mb.surjective k).choose)), hx ▸ (by
      ext i; simp [clusterDataLinearMap, hdir _ _ (Mb.surjective _).choose_spec])⟩
  simp only [modifiedBICObj, mixtureClusterRSS_eq_norm_sq_starProjection, htau, le_antisymm (hle M₁
    M₂ hspan) (hle M₂ M₁ hspan.symm)]
/-- Relabeling invariance of `mixtureTailF` under `M.reindex e`. -/
theorem mixtureTailF_reindex {n τ : ℕ} (M : MA(n, τ)) (e : Fin τ ≃ Fin τ) (τ_hat : Euc(n) → ℕ) (a b
    : Fin τ → ℝ) (w : ℕ) : mixtureTailF (M.reindex e) τ_hat a b w = mixtureTailF M τ_hat (a ∘ e) (b
    ∘ e) w := by
  have hA k u : mixtureA (M.reindex e) u k = mixtureA M u (e.symm k) := by
    simp [mixtureA_def, show (M.reindex e).clusterSet k = M.clusterSet (e.symm k) from by
      ext i; simp [M.mem_clusterSet, reindex_assign, ← e.eq_symm_apply]]
  have hC u : mixtureC (M.reindex e) u = mixtureC M u := by
    ext i; rw [mixtureC_apply, mixtureC_apply, reindex_assign, hA, e.symm_apply_apply]; congr 1
    simp only [mixtureB_def]; congr 1; ext j; simp [reindex_assign, ← e.eq_symm_apply, hA]
  simp_rw [mixtureTailF_def, condTauProb_def, show ∀ u, mixtureReconstruct (M.reindex e) a b
    (mixtureC (M.reindex e) u) = mixtureReconstruct M (a ∘ e) (b ∘ e) (mixtureC M u) from fun u ↦
    by rw [hC]; ext; rfl]; rfl
/-- Data-driven modified-BIC candidate set `Υ̂_{𝒱_c}(y_obs)` over an admissible pool `Υ`. -/
def mixtureCandidateSet {n : ℕ} (Υ : Set (MixtureDiscreteParam n)) (lam : ℝ) (y_obs : Euc(n))
    (N : ℕ) (v : Fin N → Euc(n)) : Set (MixtureDiscreteParam n) := {κ ∈ Υ | ∃ j : Fin N, ∀ κ' ∈ Υ,
  modifiedBICObj lam κ.2 y_obs (v j) ≤ modifiedBICObj lam κ'.2 y_obs (v j)}
/-- Membership characterization for `mixtureCandidateSet`. -/
@[simp, grind =] lemma mem_mixtureCandidateSet_iff {n : ℕ} {Υ : Set (MixtureDiscreteParam n)}
    {lam : ℝ} {y_obs : Euc(n)} {N : ℕ} {v : Fin N → Euc(n)} {κ : MixtureDiscreteParam n} : κ ∈
    mixtureCandidateSet Υ lam y_obs N v ↔ κ ∈ Υ ∧ ∃ j : Fin N, ∀ κ' ∈ Υ, modifiedBICObj lam κ.2
    y_obs (v j) ≤ modifiedBICObj lam κ'.2 y_obs (v j) := Iff.rfl
/-- Candidate-screened repro confidence set `Ξ'_α(y_obs)` for the component count `τ₀`. -/
def mixtureScreenedConfidenceSet {n : ℕ} (Υ : Set (MixtureDiscreteParam n)) (τ_hat : Euc(n) → ℕ)
    (lam α : ℝ) (N : ℕ) (v : Fin N → Euc(n)) (y_obs : Euc(n)) : Set ℕ := {τ : ℕ | ∃ M_tilde :
  MA(n, τ), (⟨τ, M_tilde⟩ : MDP(n)) ∈ mixtureCandidateSet Υ lam y_obs N v ∧ mixtureTailF M_tilde
  τ_hat (mixtureA M_tilde y_obs) (mixtureB M_tilde y_obs) (τ_hat y_obs) ≤ α}
/-- Membership characterization for `mixtureScreenedConfidenceSet`. -/
@[simp, grind =] lemma mem_mixtureScreenedConfidenceSet_iff {n : ℕ} {Υ : Set (MixtureDiscreteParam
    n)} {τ_hat : Euc(n) → ℕ} {lam α : ℝ} {N : ℕ} {v : Fin N → Euc(n)} {y_obs : Euc(n)} {τ : ℕ} : τ ∈
    mixtureScreenedConfidenceSet Υ τ_hat lam α N v y_obs ↔ ∃ M_tilde : MA(n, τ), (⟨τ, M_tilde⟩ :
    MixtureDiscreteParam n) ∈ mixtureCandidateSet Υ lam y_obs N v ∧ mixtureTailF M_tilde τ_hat
    (mixtureA M_tilde y_obs) (mixtureB M_tilde y_obs) (τ_hat y_obs) ≤ α := Iff.rfl
/-- Modified-BIC penalty interval `Λ_δ` for positive-width candidate screening. -/
def mixturePenaltyInterval (n τ₀ : ℕ) (C_min σ_min σ_max γ_δ : ℝ) : Set ℝ := Set.Icc (γ_δ ^ (3 / 2
  : ℝ) / (log n / n)) (log (0.5 * C_min ^ 2 * σ_max * γ_δ / σ_min + 1) / (2 * τ₀ * log n / n))
/-- Minimum residual signal separation `C_min` over non-equivalent competing partitions `τ ≤ τ₀`. -/
def mixtureSeparationMin {n τ₀ : ℕ} (Υ : Set (MixtureDiscreteParam n)) (M₀ : MA(n, τ₀)) (μ₀ :
    Fin τ₀ → ℝ) : ℝ := sInf ((fun κ : MDP(n) ↦ ‖κ.2.residProj (eCV M₀ μ₀)‖) '' {κ ∈ Υ | κ.1 ≤ τ₀ ∧
  κ.2.clusterSpan ≠ M₀.clusterSpan})
/-- `mixtureSeparationMin` lower-bounds every non-equivalent competing partition `τ ≤ τ₀` in `Υ`. -/
theorem mixtureSeparationMin_le {n τ₀ : ℕ} {Υ : Set (MixtureDiscreteParam n)} {M₀ : MA(n, τ₀)}
    {μ₀ : Fin τ₀ → ℝ} {κ : MixtureDiscreteParam n} (hκ : κ ∈ Υ) (hτ : κ.1 ≤ τ₀) (hspan :
    κ.2.clusterSpan ≠ M₀.clusterSpan) : mixtureSeparationMin Υ M₀ μ₀ ≤ ‖κ.2.residProj
    (M₀.expandClusterVec μ₀)‖ := csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨κ, ⟨hκ,
  hτ, hspan⟩, rfl⟩
/-- When `μ₀` is injective, every competing partition `κ` (`κ.1 ≤ τ₀`, `κ.2.clusterSpan ≠
M₀.clusterSpan`) has nonzero residual signal `κ.2.residProj (M₀.expandClusterVec μ₀) ≠ 0`. -/
theorem residProj_ne_zero_of_clusterSpan_ne {n τ₀ : ℕ} {M₀ : MA(n, τ₀)} {μ₀ : Fin τ₀ → ℝ} (hinj :
    Function.Injective μ₀) {κ : MixtureDiscreteParam n} (hτ : κ.1 ≤ τ₀) (hspan : κ.2.clusterSpan ≠
    M₀.clusterSpan) : κ.2.residProj (M₀.expandClusterVec μ₀) ≠ 0 := by
  intro h0; have hm : eCV M₀ μ₀ ∈ κ.2.clusterSpan := (κ.2.hatProj_add_residProj _ ▸ h0 ▸ (add_zero
    _).symm) ▸ spAM _ _; have hfac i j (hij : κ.2.assign i = κ.2.assign j) := hinj (hm i j hij)
  let f : Fin κ.1 → Fin τ₀ := fun k ↦ M₀.assign (κ.2.surjective k).choose
  have hfs : Function.Surjective f := fun c ↦ let ⟨i, hi⟩ := M₀.surjective c; ⟨κ.2.assign i,
    (hfac _ i (κ.2.surjective _).choose_spec).trans hi⟩
  have hfi := ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hfs, by simp [le_antisymm hτ
    (by simpa using Fintype.card_le_of_surjective f hfs)]⟩).injective
  exact hspan (Submodule.ext fun x ↦ ⟨fun hx i j hij ↦ hx i j (hfi ((hfac _ i (κ.2.surjective
    _).choose_spec).trans (hij.trans (hfac _ j (κ.2.surjective _).choose_spec).symm))), fun hx i j
    hij ↦ hx i j (hfac i j hij)⟩)
/-- Strictly positive signal separation `0 < mixtureSeparationMin Υ M₀ μ₀` when competing
partitions exist and `μ₀` is injective. -/
theorem pos_mixtureSeparationMin_of_injective {n τ₀ : ℕ} {Υ : Set (MixtureDiscreteParam n)} {M₀ :
    MA(n, τ₀)} {μ₀ : Fin τ₀ → ℝ} (hinj : Function.Injective μ₀) (hcomp : ({κ ∈ Υ | κ.1 ≤ τ₀ ∧
    κ.2.clusterSpan ≠ M₀.clusterSpan}).Nonempty) : 0 < mixtureSeparationMin Υ M₀ μ₀ := by
  let _ := finMDP n; let _ := hcomp.to_subtype; obtain ⟨κ₀, hmin⟩ := Finite.exists_min fun κ :
    {κ ∈ Υ | κ.1 ≤ τ₀ ∧ κ.2.clusterSpan ≠ M₀.clusterSpan} ↦ ‖κ.1.2.residProj (eCV M₀ μ₀)‖
  exact (norm_pos_iff.mpr (residProj_ne_zero_of_clusterSpan_ne hinj κ₀.2.2.1 κ₀.2.2.2)).trans_le
    (le_csInf (hcomp.image _) fun _ ⟨κ, hκ, h⟩ ↦ h ▸ hmin ⟨κ, hκ⟩)
/-! ### Gaussian linear projections, singleton-nullity, and spherical bounds -/
private lemma stdG_ne0 {n} (hn : 1 ≤ n) : ∀ᵐ u ∂stdG(n), u ≠ 0 := by
  have : Nontrivial Euc(n) := (Module.finrank_pos_iff (R := ℝ)).mp (by simp; omega)
  simp [ae_iff, stdGaussian_eq_withDensity_norm Euc(n)]
private lemma stdG_mapInner {n} {e : Euc(n)} (he : ‖e‖ = 1) : (stdG(n)).map (innerSL ℝ e) = gR1 :=
  have := (Measure.isProbabilityMeasure_map_iff (innerSL ℝ e).continuous.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure stdG(n))
  Measure.ext_of_charFun (E := ℝ) (funext fun t ↦ by
    rw [charFun_apply_real, integral_map (innerSL ℝ e).continuous.aemeasurable (by fun_prop), show
      (fun x : Euc(n) ↦ Complex.exp ((t : ℂ) * (innerSL ℝ e x : ℂ) * Complex.I)) = fun x ↦
      Complex.exp ((⟪x, t • e⟫ : ℂ) * Complex.I) from funext fun x ↦ by simp [rInR,
      real_inner_comm e x], ← charFun_apply, charFun_stdGaussian, charFun_gaussianReal, norm_smul,
      Real.norm_eq_abs, he, mul_one, ← Complex.ofReal_pow, sq_abs]; simp [neg_div])
private lemma gR_zero (c : ℝ) : gR1 {c} = 0 := by
  rw [gaussianReal_apply 0 one_ne_zero {c}, setLIntegral_measure_zero _ _ (measure_singleton c)]
private lemma gR_lin0 {a b : ℝ} (ha : a ≠ 0) : gR1 {z : ℝ | a * z + b = 0} = 0 := (show {z : ℝ |
  a * z + b = 0} = {-b / a} from Set.ext fun z ↦ ⟨fun (hz : a * z + b = 0) ↦ (eq_div_iff ha).mpr
  (by linarith), fun hz ↦ by simp [mem_singleton_iff.mp hz, mul_div_cancel₀ _ ha]⟩) ▸ gR_zero _
private lemma stdG_absIn_le {n} {e : Euc(n)} (he : ‖e‖ = 1) {a : ℝ} (ha : 0 ≤ a) :
    sR(n) {u | |⟪u, e⟫| ≤ a} ≤ a := by
  rw [show {u : Euc(n) | |⟪u, e⟫| ≤ a} = (innerSL ℝ e) ⁻¹' Icc (-a) a from Set.ext fun _ ↦ by
    simp [real_inner_comm, abs_le], ← map_measureReal_apply (innerSL ℝ e).continuous.measurable
    measurableSet_Icc, stdG_mapInner he, measureReal_def, gaussianReal_apply_eq_integral 0
    one_ne_zero, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ gaussianPDFReal_nonneg _ _ _)]
  exact (setIntegral_mono_on (g := fun _ ↦ (2 : ℝ)⁻¹) (integrable_gaussianPDFReal 0 1
    ).integrableOn continuousOn_const.integrableOn_Icc measurableSet_Icc fun x _ ↦ by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    exact (mul_le_of_le_one_right bp (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr bp) zero_le_two))).trans (inv_anti₀ zero_lt_two ((sqrt_sq
      zero_le_two).symm.trans_le <| sqrt_le_sqrt (by rw [pow_two]; linarith [pi_gt_three])))
    ).trans_eq (by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by
      linarith)]; ring)
private lemma gR_prod_ne0 {c₁ c₂ c₀ : ℝ} (hc₀ : c₀ ≠ 0) :
    ∀ᵐ p ∂((gR1).prod gR1), c₁ * p.1 + c₂ * p.2 + c₀ ≠ 0 := by
  let S : Set (ℝ × ℝ) := {p | c₁ * p.1 + c₂ * p.2 + c₀ = 0}
  have hm : MeasurableSet S := measurableSet_eq_fun (by fun_prop) mC
  rw [ae_iff, show {p : ℝ × ℝ | ¬ c₁ * p.1 + c₂ * p.2 + c₀ ≠ 0} = S from by ext; simp [S],
    Measure.prod_apply hm, lintegral_eq_zero_iff (measurable_measure_prodMk_left hm)]
  exact (eq_or_ne c₂ 0).elim (fun hc2 ↦ ((ae_iff.mpr (if hc1 : c₁ = 0 then by simp [hc1, hc₀]
    else by simpa [hc2] using gR_lin0 hc1)) : ∀ᵐ x ∂gR1, c₁ * x + c₀ ≠ 0).mono fun x hx ↦ by
    simp [S, hc2, hx]) fun hc2 ↦ .of_forall fun x ↦ by
    simpa [S, add_comm (c₁ * x), add_assoc] using gR_lin0 hc2
/-- Almost-sure positivity of `mixtureClusterRSS` on non-equivalent partitions with `3 ≤ card`. -/
theorem ae_pos_mixtureClusterRSS_of_minClusterCard_ge_three {n τ₀ τ : ℕ} (M₀ : MA(n, τ₀)) (M :
    MA(n, τ)) (μ₀ σ₀ : Fin τ₀ → ℝ) (hcard : ∀ k : Fin τ, 3 ≤ (M.clusterSet k).card) (hne :
    M.residProj (M₀.expandClusterVec μ₀) ≠ 0) : ∀ᵐ u ∂stdG(n), 0 < mixtureClusterRSS M
    (M₀.mixtureDataVec μ₀ σ₀ u) u := by
  have hnm := mt (fun hm ↦ starProjection_orthogonal_apply_eq_zero hm) hne
  rw [M.mem_clusterSpan_iff] at hnm; push Not at hnm; obtain ⟨i₁, i₂, hi12, hμ12⟩ := hnm
  set k := M.assign i₁; have hi_ne : i₁ ≠ i₂ := fun h ↦ hμ12 (h ▸ rfl)
  obtain ⟨i₃, hm3, hi31, hi32⟩ : ∃ i₃ ∈ M.clusterSet k, i₃ ≠ i₁ ∧ i₃ ≠ i₂ := by
    by_contra! h; have := hcard k; have := (Finset.card_le_card fun x hx ↦ mem_insert.mpr <|
      or_iff_not_imp_left.mpr fun h1 ↦ mem_singleton.mpr (h x hx h1)).trans card_le_two; omega
  let a₁ := M₀.assign i₁; let a₂ := M₀.assign i₂; let a₃ := M₀.assign i₃
  let A₀ (p : ℝ × ℝ) := (σ₀ a₁ - σ₀ a₃) * p.1 + (σ₀ a₃ - σ₀ a₂) * p.2 + (μ₀ a₁ - μ₀ a₂)
  let B₀ (p : ℝ × ℝ) := μ₀ a₃ * (p.2 - p.1) + p.1 * (μ₀ a₂ + σ₀ a₂ * p.2) - p.2 * (μ₀ a₁ + σ₀ a₁ *
    p.1)
  have hzero (u : Euc(n)) (hu : ¬ 0 < mRSS M (mDV M₀ μ₀ σ₀ u) u) : A₀ (u i₁, u i₂) * u i₃ + B₀ (u
      i₁, u i₂) = 0 := by
    have h0 := le_antisymm (not_lt.mp hu) (mNR _ _ _)
    rw [mixtureClusterRSS_eq_norm_sq_starProjection, sq_eq_zero_iff, norm_eq_zero, spOV,
      sub_eq_zero] at h0; obtain ⟨⟨μ, σ⟩, hμσ⟩ := spAM (clusterModelSpan M u) (mDV M₀ μ₀ σ₀ u)
    have hev i (hi : M.assign i = k) : μ k + σ k * u i = μ₀ (M₀.assign i) + σ₀ (M₀.assign i) *
      u i := by simpa [clusterDataLinearMap, hi] using congrArg (· i) (hμσ.trans h0.symm)
    linear_combination -((u i₂ - u i₁) * hev i₃ ((M.mem_clusterSet k i₃).mp hm3) - (u i₃ - u i₁)
      * hev i₂ hi12.symm + (u i₃ - u i₂) * hev i₁ rfl)
  have hind := iIndepFun_pi (μ := fun _ : Fin n ↦ gR1) fun _ ↦ aemeasurable_id
  have hm12 : Measurable (fun x : Fin n → ℝ ↦ (x i₁, x i₂)) := (mPA i₁).prodMk (mPA i₂)
  let Z : Set ((ℝ × ℝ) × ℝ) := {q | A₀ q.1 * q.2 + B₀ q.1 = 0}
  have hm : MeasurableSet Z := measurableSet_eq_fun (by fun_prop) mC; rw [ae_iff]
  refine measure_mono_null (t := (fun u : Euc(n) ↦ ((u i₁, u i₂), u i₃)) ⁻¹' Z) hzero ?_
  rw [← map_pi_eq_stdGaussian, Measure.map_apply (PiLp.continuous_toLp 2 _).measurable (hm.preimage
    (by fun_prop)), preimage_preimage, ← Measure.map_apply (hm12.prodMk (mPA i₃)) hm,
    ((indepFun_iff_hasLaw_prodMk_prod ⟨hm12.aemeasurable, rfl⟩ (measurePreserving_eval _ i₃).hasLaw
    ).mp ((hind.indepFun_finset {i₁, i₂} {i₃} (by simp [hi31, hi32]) fun _ ↦ mPA _).comp (φ :=
    fun a : ↥({i₁, i₂} : Finset (Fin n)) → ℝ ↦ (a ⟨i₁, by simp⟩, a ⟨i₂, by simp⟩)) (ψ := fun a :
    ↥({i₃} : Finset (Fin n)) → ℝ ↦ a ⟨i₃, by simp⟩) (by fun_prop) (by fun_prop))).map_eq,
    ((indepFun_iff_hasLaw_prodMk_prod (measurePreserving_eval _ i₁).hasLaw (measurePreserving_eval
    _ i₂).hasLaw).mp (hind.indepFun hi_ne)).map_eq, Measure.prod_apply hm, lintegral_eq_zero_iff
    (measurable_measure_prodMk_left hm)]
  exact (gR_prod_ne0 (sub_ne_zero.mpr hμ12)).mono fun p hp ↦ gR_lin0 (b := B₀ p) hp
/-! ### Counterexample to unguarded small-cluster partitions (`n = 8, τ₀ = 3`) -/
/-- Disproof of unguarded modified-BIC screening on `n = 8, τ₀ = 3`: a 2-cluster partition merges
two singleton clusters and strictly beats `(3, M₀)` on every draw `u_c` with `u_c 0 ≠ u_c 1`. -/
theorem theorem6_unguarded_singleton_counterexample : let M₀ : MA(8, 3) := ⟨fun i ↦ if i.1 = 0
    then 0 else if i.1 = 1 then 1 else 2, fun k ↦ by fin_cases k; exacts [⟨0, by decide⟩, ⟨1, by
      decide⟩, ⟨2, by decide⟩]⟩
    let M₂ : MA(8, 2) := ⟨fun i ↦ if i.1 < 2 then 0 else 1, fun k ↦ by fin_cases k; exacts [⟨0, by
      decide⟩, ⟨2, by decide⟩]⟩
    let μ₀ : Fin 3 → ℝ := ![-10, 10, 0]; let σ₀ : Fin 3 → ℝ := ![1, 1, 1]
    IsMinimalMixtureParam M₀ μ₀ σ₀ ∧ 0 < mixtureSeparationMin Set.univ M₀ μ₀ ∧ (∀ (y u_c : Euc(8)),
    u_c 0 ≠ u_c 1 → mixtureClusterRSS M₂ y u_c ≤ mixtureClusterRSS M₀ y u_c ∧ ∀ {lam : ℝ}, 0 < lam
    → modifiedBICObj lam M₂ y u_c < modifiedBICObj lam M₀ y u_c) ∧ ∀ {Υ : Set (MixtureDiscreteParam
    8)}, (⟨3, M₀⟩ : MixtureDiscreteParam 8) ∈ Υ → (⟨2, M₂⟩ : MixtureDiscreteParam 8) ∈ Υ → ∀ {lam :
    ℝ}, 0 < lam → ∀ N : ℕ, ((stdG(8)).prod (Measure.pi fun _ : Fin N ↦ stdG(8))).real {p | ⟨3,
    M₀⟩ ∈ mixtureCandidateSet Υ lam (M₀.mixtureDataVec μ₀ σ₀ p.1) N p.2} = 0 := by
  intro M₀ M₂ μ₀ σ₀; have hinj : Function.Injective μ₀ := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | norm_num [μ₀] at h
  have hmin := (isMinimalMixtureParam_iff_injective M₀ μ₀ σ₀).mpr ⟨fun k ↦ by
    fin_cases k <;> norm_num [σ₀], fun _ _ h ↦ hinj (congrArg (·.1) h)⟩
  have hC := pos_mixtureSeparationMin_of_injective hinj ⟨⟨2, M₂⟩, mem_univ _, by dsimp; omega,
    fun h ↦ by
      have hm := (h ▸ M₀.expandClusterVec_mem_clusterSpan μ₀) ⟨0, bo⟩ ⟨1, bo⟩ rfl
      norm_num [M₀, μ₀] at hm⟩
  have hdom (y u_c : Euc(8)) (hu : u_c 0 ≠ u_c 1) : mRSS M₂ y u_c ≤ mRSS M₀ y u_c ∧ ∀ {lam : ℝ},
      0 < lam → modifiedBICObj lam M₂ y u_c < modifiedBICObj lam M₀ y u_c := by
    have hrss : mRSS M₂ y u_c ≤ mRSS M₀ y u_c := le_ciInf fun μ' ↦ le_ciInf fun σ' ↦ by
      let s0 := (y 1 - y 0) / (u_c 1 - u_c 0); let μ'' : Fin 2 → ℝ := ![y 0 - s0 * u_c 0, μ' 2]
      refine (mRSS_le M₂ y u_c μ'' ![s0, σ' 2]).trans (by
        simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
        refine sum_le_sum fun j _ ↦ ?_; fin_cases j
        · exact (le_of_eq (show _ = (0 : ℝ) by simp [M₂, μ''])).trans bp
        · exact (le_of_eq (show _ = (0 : ℝ) by
            simp [M₂, μ'', s0]
            field_simp [sub_ne_zero.mpr hu.symm]; ring)).trans bp
        all_goals simp [M₂, M₀, μ''])
    refine ⟨hrss, fun {lam} hl ↦ ?_⟩
    have hlog : log ((mRSS M₂ y u_c + 1) / 8) ≤ log ((mRSS M₀ y u_c + 1) / 8) := log_le_log
      (div_pos (by linarith [mNR M₂ y u_c]) (by norm_num)) (div_le_div_of_nonneg_right (by linarith)
      (by norm_num))
    simp only [modifiedBICObj, Nat.cast_ofNat]
    nlinarith [mul_pos hl (log_pos (by norm_num : (1 : ℝ) < 8))]
  refine ⟨hmin, hC, hdom, fun {Υ} _ h2 {lam} hl N ↦ ?_⟩
  let e0 : Euc(8) := eS 0 1 - eS 1 1; let e := ‖e0‖⁻¹ • e0
  have he : ‖e‖ = 1 := norm_smul_inv_norm fun h0 ↦ by simpa [e0] using congrArg (· 0) h0
  have hnull1 : (stdG(8)) {u : Euc(8) | u 0 = u 1} = 0 := measure_mono_null (fun u (hu : u 0 =
    u 1) ↦ show ⟪e, u⟫ = 0 by dsimp [e, e0]; rw [rInL, inner_sub_left,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left, hu, sub_self, mul_zero])
    ((Measure.map_apply (innerSL ℝ e).continuous.measurable (measurableSet_singleton 0)).symm.trans
      (stdG_mapInner he ▸ gR_zero 0))
  rw [measureReal_def, measure_mono_null (t := Set.univ ×ˢ ⋃ j : Fin N, (fun v : Fin N → Euc(8) ↦
    v j) ⁻¹' {u | u 0 = u 1}) (fun p hp ↦ by
      by_contra hall; obtain ⟨_, j, hj⟩ := hp
      exact not_lt_of_ge (hj ⟨2, M₂⟩ h2) ((hdom _ _ fun h ↦ hall ⟨mem_univ _, mem_iUnion.mpr ⟨j,
        h⟩⟩).2 hl)) (by
      rw [Measure.prod_prod, measure_iUnion_null fun j ↦ (Measure.quasiMeasurePreserving_eval
        (fun _ : Fin N ↦ stdG(8)) j).preimage_null hnull1, mul_zero]), ENNReal.toReal_zero]
/-! ### Repaired Lemma 9, Lemma 10, and Theorem 6 for cluster sizes `≥ 3` -/
private lemma mSqCos {Ω E} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {f g : Ω → E} (hf : Measurable
    f) (hg : Measurable g) : Measurable (fun ω ↦ sqCos (f ω) (g ω)) := by
  simp only [sqCos_def]; fun_prop
private lemma prodRealInt {α β} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν :
    Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set (α × β)} (hs :
    MeasurableSet s) : Measurable (fun a ↦ ν.real (Prod.mk a ⁻¹' s)) ∧ Integrable (fun a ↦
    ν.real (Prod.mk a ⁻¹' s)) μ ∧ (μ.prod ν).real s = ∫ a, ν.real (Prod.mk a ⁻¹' s) ∂μ :=
  let hm := ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left (ν := ν) hs)
  ⟨hm, Integrable.of_mem_Icc 0 1 hm.aemeasurable (ae_of_all _ fun _ ↦ ⟨mRn, (pRm _ (subset_univ
    _)).trans_eq probReal_univ⟩), by
    rw [measureReal_def, Measure.prod_apply hs, ← integral_toReal (measurable_measure_prodMk_left
      hs).aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top ν _)]; rfl⟩
private lemma stdG_sqCos_law {n : ℕ} (hn : 2 ≤ n) {w : Euc(n)} (hw : w ≠ 0) :
    HasLaw (sqCos w) (betaMeasure (1 / 2) (((n : ℝ) - 1) / 2)) stdG(n) := by
  let ν := betaMeasure (1 / 2) (((n : ℝ) - 1) / 2)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : IsProbabilityMeasure ν := isProbabilityMeasureBeta (by norm_num) (by linarith)
  let v : Euc(n) := ‖w‖⁻¹ • w; have hv : ‖v‖ = 1 := norm_smul_inv_norm hw
  have hsq := ((stdGLaw n).sphereDirection_stdGaussian ⟨v, mem_sphere_zero_iff_norm.mpr
    hv⟩).sq_inner_uniformSphereMeasure (by rw [finrank_euclideanSpace_fin]; omega) v
  rw [finrank_euclideanSpace_fin] at hsq
  refine ⟨(mSqCos mC measurable_id).aemeasurable, (Measure.map_congr ((stdG_ne0 (by omega)).mono
    fun u' hu' ↦ by
      simp only [id_eq, coe_sphereDirection_of_ne_zero _ hu', NormedSpace.normalize, sqCos_def, v,
        rInL, rInR]; field_simp [norm_ne_zero_iff.mpr hw, norm_ne_zero_iff.mpr hu'])).symm.trans
    (hsq.map_eq.trans (by simp [hv]))⟩
private lemma beta_sqCos_Iic_le {n : ℕ} (hn : 3 ≤ n) {γ : ℝ} (hγ : γ ∈ Ioc 0 1) :
    (betaMeasure (1 / 2) (((n : ℝ) - 1) / 2)).real (Iic (1 - γ ^ 2)) ≤
      1 - γ ^ (n - 1) / ((n : ℝ) - 1) := by
  let ν := betaMeasure (1 / 2) (((n : ℝ) - 1) / 2); have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast bo
  have : IsProbabilityMeasure ν := isProbabilityMeasureBeta (by norm_num) (by linarith)
  have msq (z : Euc(n)) : Measurable (sqCos z) := mSqCos mC measurable_id
  have hgt := lemma7_sqCos_gt hn (M₀ := (⟨fun _ ↦ 0, fun k ↦ ⟨⟨0, bo⟩, Subsingleton.elim _ k⟩⟩ :
    MA(n, 1))) (fun _ ↦ one_pos) hγ; simp only [mixtureNoiseVec_const, one_smul] at hgt
  rw [(prodRealInt stdG(n) stdG(n) (measurableSet_lt mC (mSqCos measurable_fst
    measurable_snd))).2.2, integral_congr_ae ((stdG_ne0 bo).mono fun u hu ↦ by
    change sR(n) (sqCos u ⁻¹' Ioi (1 - γ ^ 2)) = _
    rw [← map_measureReal_apply (msq u) measurableSet_Ioi,
      (stdG_sqCos_law bo hu).map_eq]), integral_const, probReal_univ, one_smul] at hgt
  rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi]
  linarith [div_le_div_of_nonneg_right ((show n - 1 = n - 2 + 1 by omega) ▸ (pow_succ γ
    (n - 2)).symm ▸ mLeL ((sin_arcsin (by linarith [hγ.1]) hγ.2).symm.trans_le (sin_le
    (arcsin_nonneg.mpr hγ.1.le))) (pow_nonneg hγ.1.le _)) (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1)]
private lemma sqCos_le {n : ℕ} (hn : 3 ≤ n) {w : Euc(n)} (hw : w ≠ 0) {γ : ℝ} (hγ : γ ∈ Ioc 0 1) :
    sR(n) {u' | sqCos w u' ≤ 1 - γ ^ 2} ≤ 1 - γ ^ (n - 1) / ((n : ℝ) - 1) := by
  have msq : Measurable (sqCos w) := mSqCos mC measurable_id
  change sR(n) (sqCos w ⁻¹' Iic (1 - γ ^ 2)) ≤ _
  rw [← map_measureReal_apply msq measurableSet_Iic, (stdG_sqCos_law (by omega) hw).map_eq]
  exact beta_sqCos_Iic_le hn hγ
private lemma tailSq_le {n} {R : ℝ} (hR : 0 < R) : sR(n) {u : Euc(n) | R ^ 2 < ‖u‖ ^ 2} ≤ 2 ^
    ((n : ℝ) / 2) * (4 / R ^ 2) := by
  have hq := (stdGLaw n).measureReal_quad_proj_diff_add_inner_lt_le_stdGaussian (R := (⊥ :
    Submodule ℝ Euc(n))) (K := ⊤) (K₀ := ⊥) bot_le le_rfl (zero_mem _) one_pos (by norm_num :
    (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (R ^ 2)
  rw [Submodule.bot_orthogonal_eq_top, inf_top_eq, finrank_top, finrank_euclideanSpace_fin, show
    (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, inv_rpow zero_le_two, ← rpow_neg zero_le_two,
    neg_div, neg_neg, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add] at hq
  exact (pRm _ fun u hu ↦ by simpa [starProjection_eq_self_iff.mpr mem_top] using (hu : R ^ 2 <
    ‖u‖ ^ 2)).trans (hq.trans (mLeL (by
    rw [show -(1 / 2 / (2 * (1 : ℝ) ^ 2)) * R ^ 2 = -(R ^ 2 / 4) by ring, exp_neg]
    exact (inv_anti₀ bp (by linarith [add_one_le_exp (R ^ 2 / 4)])).trans_eq (inv_div _ _)) bp))
private lemma cRV_norm_le {n τ} (M : MA(n, τ)) (k : Fin τ) (x : Euc(n)) : ‖cRV M k x‖ ≤ ‖x‖ :=
  sqLe ((single_le_sum (f := fun m ↦ ‖cRV M m x‖ ^ 2) (fun _ _ ↦ bp) (Finset.mem_univ k)).trans
    (nSqRes M x ▸ pLeL bp (M.norm_residProj_le x) 2))
private lemma exOrthRes {n τ₀ τ} (M₀ : MA(n, τ₀)) (M : MA(n, τ)) (μ₀ : Fin τ₀ → ℝ) (hτ : τ ≤ τ₀)
    {C : ℝ} (hCp : 0 < C) (hCl : C ≤ ‖M.residProj (eCV M₀ μ₀)‖) (hcard : ∀ k : Fin τ, 3 ≤
    (M.clusterSet k).card) (hn : 1 ≤ n) : ∃ (k : Fin τ) (e : Euc(n)), ‖e‖ = 1 ∧ (∀ c : Euc(n),
    ⟪e, cRV M k c⟫ = ⟪e, c⟫) ∧ ⟪e, cRV M k (eCV M₀ μ₀)⟫ = 0 ∧ C / sqrt (τ₀ : ℝ) ≤ ‖cRV M k
    (eCV M₀ μ₀)‖ := by
  have hτp : 0 < τ := (M.assign ⟨0, hn⟩).pos; let v₀ := eCV M₀ μ₀
  obtain ⟨k, hk⟩ : ∃ k : Fin τ, C ^ 2 / (τ : ℝ) ≤ ‖cRV M k v₀‖ ^ 2 := by
    by_contra! hlt; have hs := sum_lt_sum_of_nonempty ⟨⟨0, hτp⟩, Finset.mem_univ _⟩ fun k _ ↦ hlt k
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _
      (Nat.cast_ne_zero.mpr hτp.ne'), ← nSqRes] at hs; linarith [pLeL hCp.le hCl 2]
  let r := cRV M k v₀; obtain ⟨i₁, i₂, i₃, hi1, hi2, hi3, h12, h13, h23⟩ :=
    (two_lt_card_iff (s := M.clusterSet k)).mp (by have := hcard k; omega)
  obtain ⟨c₁, c₂, c₃, hcz, hcs, hcd⟩ : ∃ c₁ c₂ c₃ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) ∧ c₁ + c₂ + c₃ =
      0 ∧ c₁ * r i₁ + c₂ * r i₂ + c₃ * r i₃ = 0 := if h : r i₁ = r i₂ then ⟨1, -1, 0, Or.inl
    one_ne_zero, by ring, by rw [h]; ring⟩ else ⟨r i₃ - r i₂, r i₁ - r i₃, r i₂ - r i₁, Or.inr
    (Or.inr (sub_ne_zero.mpr (Ne.symm h))), by ring, by ring⟩
  let x : Euc(n) := c₁ • eS i₁ 1 + c₂ • eS i₂ 1 + c₃ • eS i₃ 1
  have hxv (v : Euc(n)) : ⟪x, v⟫ = c₁ * v i₁ + c₂ * v i₂ + c₃ * v i₃ := by
    simp [x, inner_add_left, rInL, EuclideanSpace.inner_single_left]
  refine ⟨k, ‖x‖⁻¹ • x, norm_smul_inv_norm fun h0 ↦ hcz.elim (fun h ↦ h <| by
    simpa [x, h12.symm, h13.symm] using congrArg (· i₁) h0) (Or.elim · (fun h ↦ h <| by
    simpa [x, h12, h23.symm] using congrArg (· i₂) h0) fun h ↦ h <| by
    simpa [x, h13, h23] using congrArg (· i₃) h0), fun c ↦ ?_, by rw [rInL, hxv, hcd, mul_zero],
    sqLe <| by rw [div_pow, sq_sqrt bp]; exact (div_le_div_of_nonneg_left bp bp
      (Nat.cast_le.mpr hτ)).trans hk⟩
  simp only [rInL, hxv, clusterResidVec_apply, (M.mem_clusterSet k i₁).mp hi1, (M.mem_clusterSet k
    i₂).mp hi2, (M.mem_clusterSet k i₃).mp hi3, ↓reduceIte]
  congr 1; linear_combination -(mixtureA M c k * hcs)
private lemma mBIC_lt {n τ₀ τ} (hn : 0 < n) (lam : ℝ) (M₀ : MA(n, τ₀)) (M : MA(n, τ)) (y u_s :
    Euc(n)) : modifiedBICObj lam M₀ y u_s < modifiedBICObj lam M y u_s ↔ (mRSS M₀ y u_s + 1) *
    exp (2 * lam * ((τ₀ : ℝ) - τ) * log n / n) < mRSS M y u_s + 1 := by
  have hhn : (0 : ℝ) < n := bp; have hr0 := add_pos_of_nonneg_of_pos (mNR M₀ y u_s) one_pos
  have hr1 := add_pos_of_nonneg_of_pos (mNR M y u_s) one_pos
  rw [← log_lt_log_iff (mul_pos hr0 (exp_pos _)) hr1, log_mul hr0.ne' (exp_pos _).ne', log_exp]
  have hd : modifiedBICObj lam M₀ y u_s - modifiedBICObj lam M y u_s = (n : ℝ) * (log (mRSS M₀ y
      u_s + 1) + 2 * lam * ((τ₀ : ℝ) - τ) * log n / n - log (mRSS M y u_s + 1)) := by
    simp only [modifiedBICObj, log_div hr0.ne' hhn.ne', log_div hr1.ne' hhn.ne']; field_simp; ring
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
private lemma lem9Explicit {n τ₀} (hnt₀ : 4 < n - τ₀) (M₀ : MA(n, τ₀)) (μ₀ σ₀ : Fin τ₀ → ℝ)
    {Cm sm sM t : ℝ} (hCp : 0 < Cm) (hsp : 0 < sm) (hσ : ∀ k, sm ≤ σ₀ k ∧ σ₀ k ≤ sM)
    (ht : 0 < t) (ht1 : t < 1)
    (ht_c₀ : (0.5 * Cm ^ 2 * sM / sm) * t ^ 8 < 1)
    (ht_4τ : 4 * (τ₀ : ℝ) * t ^ 4 < 0.5 * Cm ^ 2 * sM / sm)
    (ht_sM : sM ^ 2 * t < 2)
    (ht_sm : 2 * sM * t ^ 5 < sm)
    (ht_c₁ : sM * t ^ 4 < sm / (8 * sM) * (Cm / sqrt τ₀))
    (ht_c₁sq : (2 * sM ^ 2 + 0.5 * Cm ^ 2 * sM / sm) * t ^ 2 <
      (sm / (8 * sM) * (Cm / sqrt τ₀)) ^ 2)
    {Υ : Set MDP(n)} (hM₀ : (⟨τ₀, M₀⟩ : MDP(n)) ∈ Υ)
    (hcard : ∀ κ ∈ Υ, ∀ k : Fin κ.1, 3 ≤ (κ.2.clusterSet k).card)
    (hCl : ∀ κ ∈ Υ, κ.1 ≤ τ₀ → κ.2.clusterSpan ≠ M₀.clusterSpan →
      Cm ≤ ‖κ.2.residProj (eCV M₀ μ₀)‖) :
    ((t ^ 8) ^ (3 / 2 : ℝ) / (log n / n) <
      log (0.5 * Cm ^ 2 * sM * (t ^ 8) / sm + 1) / (2 * τ₀ * log n / n)) ∧
    ∃ BadU : Set Euc(n),
      sR(n) BadU ≤ (4 * 2 ^ ((n : ℝ) / 2) + ∑ τ ∈ Finset.Icc 1 τ₀, (τ : ℝ) ^ n) * t ^ 2 ∧
      ∀ lam ∈ mixturePenaltyInterval n τ₀ Cm sm sM (t ^ 8), ∀ N u (v : Fin N → Euc(n)),
        u ∉ BadU → (∃ j, 1 - (t ^ 8) ^ 2 < sqCos (mNV M₀ σ₀ u) (v j)) →
        (⟨τ₀, M₀⟩ : MDP(n)) ∈ mixtureCandidateSet Υ lam (mDV M₀ μ₀ σ₀ u) N v := by classical
  have hn1 : 1 ≤ n := bo; have hp : 0 < τ₀ := (M₀.assign ⟨0, hn1⟩).pos
  have hsM := hsp.trans_le ((hσ ⟨0, hp⟩).1.trans (hσ ⟨0, hp⟩).2); have _ := finMDP n
  have hFin := Set.toFinite {κ : MDP(n) | κ ∈ Υ ∧ κ.1 ≤ τ₀ ∧ κ.2.clusterSpan ≠ M₀.clusterSpan}
  let F := hFin.toFinset; choose kF eF he_spec using fun x : F ↦ (fun hx ↦ exOrthRes M₀ x.1.2 μ₀
    hx.2.1 hCp (hCl x.1 hx.1 hx.2.1 hx.2.2) (hcard x.1 hx.1) hn1) (hFin.mem_toFinset.mp x.2)
  have hF_card : (F.card : ℝ) ≤ ∑ τ ∈ Finset.Icc 1 τ₀, (τ : ℝ) ^ n := by
    let f : F → Σ τ : Finset.Icc 1 τ₀, MA(n, τ.1) := fun x ↦
      ⟨⟨x.1.1, Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (x.1.2.assign ⟨0, hn1⟩).pos,
        (hFin.mem_toFinset.mp x.2).2.1⟩⟩, x.1.2⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨⟨τ₁, M₁⟩, _⟩ ⟨⟨τ₂, M₂⟩, _⟩ h
      have hτ : τ₁ = τ₂ := congrArg (·.1.1) h
      subst hτ; have hM : M₁ = M₂ := eq_of_heq (Sigma.ext_iff.mp h).2; subst hM; rfl
    have hle := Fintype.card_le_of_injective f hf_inj
    rw [Fintype.card_coe, Fintype.card_sigma, Finset.sum_coe_sort (Finset.Icc 1 τ₀)
      (fun τ ↦ Fintype.card MA(n, τ))] at hle
    exact_mod_cast hle.trans (Finset.sum_le_sum fun τ _ ↦ MembershipAssignment.card_le_pow n τ)
  have hnb := M₀.norm_mixtureNoiseVec_bounds σ₀ hsp.le (fun m ↦ (hσ m).1) fun m ↦ (hσ m).2
  let eHat (x : F) := ‖mNV M₀ σ₀ (eF x)‖⁻¹ • mNV M₀ σ₀ (eF x)
  have heHat (x : F) : ‖eHat x‖ = 1 := norm_smul_inv_norm fun h0 ↦ by
    have := (hnb (eF x)).1; rw [h0, (he_spec x).1, mul_one, norm_zero] at this; linarith
  let c₀ := 0.5 * Cm ^ 2 * sM / sm; let c₁ := sm / (8 * sM) * (Cm / sqrt τ₀)
  have hc₀_lt : c₀ * t ^ 8 < 1 := ht_c₀; have h4τ_lt : 4 * (τ₀ : ℝ) * t ^ 4 < c₀ := ht_4τ
  let KuF := 4 * 2 ^ ((n : ℝ) / 2) + (F.card : ℝ); let γ_δ := t ^ 8
  have hγI : γ_δ ∈ Ioo (0 : ℝ) 1 := ⟨pow_pos ht 8, pow_lt_one₀ ht.le ht1 (by norm_num)⟩
  have hlogn : 0 < log n := log_pos (by exact_mod_cast bo)
  have hγe : γ_δ ^ (3 / 2 : ℝ) = t ^ 12 := by
    dsimp [γ_δ]; rw [← rpow_natCast t 8, ← rpow_mul ht.le]; norm_num
  have hc₀ : 0.5 * Cm ^ 2 * sM * γ_δ / sm = c₀ * t ^ 8 := by dsimp [c₀, γ_δ]; ring
  let BadU : Set Euc(n) := {u | (t⁻¹) ^ 2 < ‖u‖ ^ 2} ∪ ⋃ x : F, {u | |⟪u, eHat x⟫| ≤ t ^ 2}
  refine ⟨?_, BadU, ((mRU _ _).trans (add_le_add (tailSq_le bp)
    ((measureReal_iUnion_fintype_le _).trans (sum_le_sum fun x _ ↦ stdG_absIn_le (heHat x)
    bp)))).trans (((by simp [KuF]; ring : 2 ^ ((n : ℝ) / 2) * (4 / (t⁻¹) ^ 2) + ∑ _ : F, t ^ 2 =
    KuF * t ^ 2) ▸ mLeR (add_le_add le_rfl hF_card) bp)),
    fun lam hlam N u v hu ⟨j, hjc⟩ ↦ ⟨hM₀, j, fun κ' hκ' ↦ ?_⟩⟩
  · let x := c₀ * t ^ 8; have hx : 0 < x + 1 := bp; rw [hγe, hc₀, show (2 : ℝ) * τ₀ * log n / n =
      2 * τ₀ * (log n / n) by ring, ← div_div]
    have hle : x / 2 ≤ log (x + 1) := ((div_le_div_of_nonneg_left bp hx (by
      linarith [hc₀_lt])).trans_eq (by field_simp [hx.ne']; ring)).trans
      (one_sub_inv_le_log_of_pos hx)
    exact div_lt_div_of_pos_right ((lt_div_iff₀ (bp : 0 < 2 * (τ₀ : ℝ))).mpr (by
      nlinarith [h4τ_lt, pow_pos ht 8, show t ^ 12 = t ^ 4 * t ^ 8 by ring])) bp
  by_cases hsp' : κ'.2.clusterSpan = M₀.clusterSpan
  · exact (modifiedBICObj_eq_of_clusterSpan_eq lam M₀ κ'.2 hsp'.symm _ _).le
  let y := mDV M₀ μ₀ σ₀ u; let W := mNV M₀ σ₀ u; let η := sm / (2 * sM) * t ^ 3
  let r0 := mRSS M₀ y (v j); have hlo : t ^ 12 / (log n / n) ≤ lam := hγe ▸ hlam.1
  have hWl : ‖W‖ ≤ sM * t⁻¹ := (hnb u).2.trans (mLeL (sqLe (not_lt.mp fun h ↦ hu (Or.inl h)))
    hsM.le); have hlp : 0 ≤ lam := le_trans bp hlo
  have hr0 : r0 ≤ sM ^ 2 * t ^ 14 := ((mRSS_le M₀ y (v j) μ₀ (fun _ ↦ ⟪v j, W⟫ / ‖v j‖ ^
    2)).trans_eq (congrArg (‖·‖ ^ 2) (by rw [spOV, spSpan]; ext; simp [y, W]))).trans
    ((nSqOrth_le hγI.1.le hγI.2.le hjc).trans ((mLeL (pLeL bp hWl 2) bp).trans_eq (by
    dsimp [γ_δ]; field_simp [ht.ne'])))
  refine le_of_lt ((mBIC_lt hn1 lam M₀ κ'.2 _ _).mpr ?_); rcases lt_or_ge τ₀ κ'.1 with hgt | hle
  · have h4 : r0 < 2 * t ^ 12 := (hr0.trans (mLeL (pow_le_pow_of_le_one ht.le ht1.le (by
      norm_num : 13 ≤ 14)) bp)).trans_lt ((mul_lt_mul_of_pos_right ht_sM
      (pow_pos ht 12)).trans_eq' (by ring))
    have hgt1 : (1 : ℝ) ≤ (κ'.1 : ℝ) - τ₀ := by
      have : (τ₀ : ℝ) + 1 ≤ κ'.1 := by exact_mod_cast hgt
      linarith
    have hneg : 2 * lam * ((τ₀ : ℝ) - κ'.1) * log n / n ≤ -(2 * t ^ 12) := by
      have hm := mul_le_mul hgt1 ((div_le_iff₀ (div_pos hlogn bp)).mp hlo) (pow_pos ht 12).le (by
        linarith)
      rw [show 2 * lam * ((τ₀ : ℝ) - κ'.1) * log n / n = -2 * (((κ'.1 : ℝ) - τ₀) * (lam * (log n /
        n))) by ring]; linarith
    exact (((mLeR (add_one_le_exp r0) (exp_pos _).le).trans_eq (exp_add _ _).symm).trans_lt
      (exp_lt_one_iff.mpr (by linarith))).trans_le (le_add_of_nonneg_left (mNR κ'.2 y (v j)))
  · let x : F := ⟨κ', hFin.mem_toFinset.mpr ⟨hκ', hle, hsp'⟩⟩; let rx := cRV x.1.2 (kF x)
    obtain ⟨he, hep, heo, hrk⟩ := he_spec x; have hwe := hnb (eF x); rw [he, mul_one] at hwe
    have hew : ⟪eF x, W⟫ = ⟪u, mNV M₀ σ₀ (eF x)⟫ := by
      simp only [PiLp.inner_apply, W, mixtureNoiseVec_apply, RCLike.inner_apply, conj_trivial]
      exact sum_congr rfl fun _ _ ↦ by ring
    have h2η : 2 * η * (sM * t⁻¹) = sm * t ^ 2 := by dsimp [η]; field_simp [ht.ne', hsM.ne']
    have h1 : 2 * η * ‖W‖ ≤ |⟪eF x, W⟫| := by
      rw [hew, show ⟪u, mNV M₀ σ₀ (eF x)⟫ = ‖mNV M₀ σ₀ (eF x)‖ * ⟪u, eHat x⟫ by
        dsimp [eHat]; rw [rInR, mul_inv_cancel_left₀ (hsp.trans_le hwe.1).ne'], abs_mul,
        abs_of_pos (hsp.trans_le hwe.1)]
      exact (mLeL hWl bp).trans (h2η ▸ mul_le_mul hwe.1 (not_le.mp fun h ↦ hu (Or.inr
        (mem_iUnion.mpr ⟨x, h⟩))).le bp bp)
    have hη1 : η ≤ 1 := (mul_le_of_le_one_left bp ((div_le_one bp).mpr (by linarith))).trans
      (pow_le_one₀ ht.le ht1.le); obtain ⟨hW0, hv0⟩ := sqCos_pos_norm (by nlinarith only [hγI.1,
      hγI.2, hjc] : 0 < sqCos W (v j))
    let Wp := sP (ℝ ∙ v j)ᗮ W; have hWdec : W = (⟪v j, W⟫ / ‖v j‖ ^ 2) • v j + Wp :=
      (spSpan (v j) W ▸ (ℝ ∙ v j).starProjection_add_starProjection_orthogonal W).symm
    have hWp : ‖Wp‖ ≤ t ^ 8 * ‖W‖ := sqLe (by rw [mul_pow]; exact nSqOrth_le hγI.1.le hγI.2.le hjc)
    have he_us : η * ‖v j‖ ≤ |⟪eF x, v j⟫| := by
      have htri : |⟪eF x, W⟫| ≤ ‖W‖ / ‖v j‖ * |⟪eF x, v j⟫| + ‖Wp‖ := by
        nth_rw 1 [hWdec]; rw [inner_add_right, rInR]
        exact (abs_add_le _ _).trans (add_le_add ((abs_mul _ _).trans_le <| mLeR (by
          rw [abs_div, abs_sq, div_le_div_iff₀ bp hv0]
          nlinarith [abs_real_inner_le_norm (v j) W, norm_nonneg (v j)]) (abs_nonneg _))
          ((abs_real_inner_le_norm _ _).trans_eq (by rw [he, one_mul])))
      have ht8 : t ^ 8 ≤ η := by
        have h1 : t ^ 5 ≤ sm / (2 * sM) := (le_div_iff₀ (bp : 0 < 2 * sM)).mpr (by linarith [ht_sm])
        exact (by ring : t ^ 8 = t ^ 5 * t ^ 3).trans_le
          ((mLeR h1 (pow_pos ht 3).le).trans_eq rfl)
      have hdiv : η * ‖W‖ ≤ ‖W‖ / ‖v j‖ * |⟪eF x, v j⟫| := by
        linarith only [htri, h1, mLeR ht8 (norm_nonneg W), hWp]
      exact le_of_mul_le_mul_left (((mLeR hdiv hv0.le).trans_eq (by
        field_simp [hv0.ne'])).trans_eq' (by ring)) hW0
    let rk := rx (eCV M₀ μ₀); let ru := rx (v j)
    have ht4 : t ^ 8 * (sM * t⁻¹) = sM * t ^ 4 * t ^ 3 := by field_simp [ht.ne']
    have hPW : ‖rx Wp‖ ≤ c₁ * t ^ 3 := (cRV_norm_le _ _ _).trans (hWp.trans ((mLeL hWl bp).trans
      (ht4 ▸ mLeR ht_c₁.le bp)))
    have hrM : (c₁ * t ^ 3) ^ 2 ≤ mRSS κ'.2 y (v j) := le_ciInf fun μ ↦ le_ciInf fun σ ↦ by
      let s := ⟪v j, W⟫ / ‖v j‖ ^ 2 - σ (kF x); let d₀ := rk + s • ru
      have hrx : rx (y - mDV κ'.2 μ σ (v j)) = d₀ + rx Wp := by
        dsimp only [y, rx, d₀, s, rk, ru]; rw [cRV_sub, M₀.mixtureDataVec_eq_add μ₀ σ₀ u, show mNV
          M₀ σ₀ u = _ from hWdec, cRV_add, cRV_add, cRV_smul, clusterResidVec_mixtureDataVec,
          sub_smul]; abel
      have hb1 : η * (|s| * ‖ru‖) ≤ ‖d₀‖ := (mul_left_comm η |s| ‖ru‖).symm ▸ ((mLeL ((mLeL
        (cRV_norm_le _ _ _) bp).trans he_us) (abs_nonneg s)).trans_eq (show |s| * |⟪eF x, v j⟫| =
        |⟪eF x, d₀⟫| by
        rw [← abs_mul, ← hep (v j), ← rInR, ← zero_add ⟪eF x, s • rx (v j)⟫, ← heo,
          ← inner_add_right])).trans ((abs_real_inner_le_norm _ _).trans_eq (he ▸ one_mul _))
      have htr := norm_sub_norm_le rk (-(s • ru))
      rw [norm_neg, norm_smul, Real.norm_eq_abs, sub_neg_eq_add] at htr
      have hd₀ : η / 2 * ‖rk‖ ≤ ‖d₀‖ := if hs : |s| * ‖ru‖ ≤ ‖rk‖ / 2 then ((mLeR hη1 (bp : 0 ≤
        ‖rk‖ / 2)).trans ((one_mul _).trans_le (by linarith only [htr, hs]))).trans_eq' (by ring)
        else ((mLeL (not_le.mp hs).le bp).trans hb1).trans_eq' (by ring)
      have hsub := norm_sub_norm_le d₀ (-rx Wp); rw [norm_neg, sub_neg_eq_add, ← hrx] at hsub
      have heta : η / 2 * (Cm / sqrt τ₀) = 2 * (c₁ * t ^ 3) := by dsimp [η, c₁]; ring
      have hrm : η / 2 * (Cm / sqrt τ₀) ≤ η / 2 * ‖rk‖ := mLeL hrk (by positivity)
      have hcr : ‖rx (y - mDV κ'.2 μ σ (v j))‖ ≤ ‖y - mDV κ'.2 μ σ (v j)‖ := cRV_norm_le _ _ _
      have hnorm : c₁ * t ^ 3 ≤ ‖y - mDV κ'.2 μ σ (v j)‖ := by
        linarith only [hd₀, hrm, hPW, hsub, hcr, heta]
      exact pLeL (by positivity : 0 ≤ c₁ * t ^ 3) hnorm 2
    have hef : exp (2 * lam * ((τ₀ : ℝ) - κ'.1) * log n / n) ≤ c₀ * t ^ 8 + 1 := (exp_le_exp.mpr
      ((sub_le_self (lam * (2 * (τ₀ : ℝ) * log n / n)) (bp : 0 ≤ 2 * lam * (κ'.1 : ℝ) * log n /
      n)).trans_eq' (by ring) |>.trans ((le_div_iff₀ (bp : 0 < 2 * (τ₀ : ℝ) * log n / n)).mp (hc₀ ▸
      hlam.2)))).trans_eq (exp_log bp)
    have h2 : r0 * exp (2 * lam * ((τ₀ : ℝ) - κ'.1) * log n / n) ≤ 2 * sM ^ 2 * t ^ 8 :=
      (mul_le_mul hr0 (hef.trans (by linarith [hc₀_lt])) bp bp).trans ((mLeR (mLeL
        (pow_le_pow_of_le_one ht.le ht1.le (by norm_num : 8 ≤ 14)) bp) zero_le_two).trans_eq (by
        ring))
    have h3 : (2 * sM ^ 2 + c₀) * t ^ 8 < (c₁ * t ^ 3) ^ 2 := ((mul_lt_mul_of_pos_right ht_c₁sq
      (pow_pos ht 6)).trans_eq' (by ring)).trans_eq (by ring)
    rw [add_mul, one_mul]; linarith [h2, hef, h3, hrM]
private lemma lem9Core {n τ₀} (hnt₀ : 4 < n - τ₀) (M₀ : MA(n, τ₀)) (μ₀ σ₀ : Fin τ₀ → ℝ) {Cm sm
    sM : ℝ} (hCp : 0 < Cm) (hsp : 0 < sm) (hσ : ∀ k, sm ≤ σ₀ k ∧ σ₀ k ≤ sM) {Υ : Set MDP(n)}
    (hM₀ : (⟨τ₀, M₀⟩ : MDP(n)) ∈ Υ) (hcard : ∀ κ ∈ Υ, ∀ k : Fin κ.1, 3 ≤ (κ.2.clusterSet k).card)
    (hCl : ∀ κ ∈ Υ, κ.1 ≤ τ₀ → κ.2.clusterSpan ≠ M₀.clusterSpan → Cm ≤ ‖κ.2.residProj (eCV M₀
    μ₀)‖) {δ : ℝ} (hδ : 0 < δ) : ∃ γ_δ ∈ Ioo (0 : ℝ) 1, (γ_δ ^ (3 / 2 : ℝ) / (log n / n) < log
    (0.5 * Cm ^ 2 * sM * γ_δ / sm + 1) / (2 * τ₀ * log n / n)) ∧ ∃ BadU : Set Euc(n), sR(n) BadU
    ≤ δ ∧ ∀ lam ∈ mixturePenaltyInterval n τ₀ Cm sm sM γ_δ, ∀ N u (v : Fin N → Euc(n)), u ∉ BadU
    → (∃ j, 1 - γ_δ ^ 2 < sqCos (mNV M₀ σ₀ u) (v j)) → (⟨τ₀, M₀⟩ : MDP(n)) ∈ mixtureCandidateSet
    Υ lam (mDV M₀ μ₀ σ₀ u) N v := by
  have hn1 : 1 ≤ n := bo; have hp : 0 < τ₀ := (M₀.assign ⟨0, hn1⟩).pos
  have hsM := hsp.trans_le ((hσ ⟨0, hp⟩).1.trans (hσ ⟨0, hp⟩).2)
  let c₀ := 0.5 * Cm ^ 2 * sM / sm; let c₁ := sm / (8 * sM) * (Cm / sqrt τ₀)
  let Ku := 4 * 2 ^ ((n : ℝ) / 2) + ∑ τ ∈ Finset.Icc 1 τ₀, (τ : ℝ) ^ n
  let B := max 2 (max c₀ (max (4 * (τ₀ : ℝ) / c₀) (max (sM ^ 2 / 2) (max (2 * sM / sm)
    (max (sM / c₁) (max ((2 * sM ^ 2 + c₀) / c₁ ^ 2) (Ku / δ)))))))
  have hB2 : 2 ≤ B := le_max_left _ _; let t := (B + 1)⁻¹
  have ht : 0 < t := bp; have ht1 : t < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  let γ := t ^ 8
  have hγI : γ ∈ Ioo (0 : ℝ) 1 := ⟨pow_pos ht 8, pow_lt_one₀ ht.le ht1 (by norm_num)⟩
  have hbt (m : ℕ) (a b : ℝ) (hm : 1 ≤ m := by omega) (ha : 0 ≤ a := by positivity)
      (hb : 0 < b := by positivity) (h : a / b ≤ B := by simp [B, le_max_iff]) :
      a * t ^ m < b :=
    (mLeL ((pow_le_pow_of_le_one ht.le ht1.le hm).trans_eq (pow_one t)) ha).trans_lt
      ((mul_inv_lt_iff₀ bp).mpr (((div_lt_iff₀ hb).mp (h.trans_lt (lt_add_one B))).trans_eq
        (mul_comm (B + 1) b)))
  obtain ⟨hint, BadU, hBadU, hgood⟩ := lem9Explicit hnt₀ M₀ μ₀ σ₀ hCp hsp hσ ht ht1
    (hbt 8 c₀ 1) (hbt 4 (4 * τ₀) c₀) (pow_one t ▸ hbt 1 (sM ^ 2) 2) (hbt 5 (2 * sM) sm)
    (hbt 4 sM c₁) (hbt 2 (2 * sM ^ 2 + c₀) (c₁ ^ 2)) hM₀ hcard hCl
  exact ⟨γ, hγI, hint, BadU, hBadU.trans (hbt 2 Ku δ).le, hgood⟩
private def cMiss {n τ₀} (M₀ : MA(n, τ₀)) (σ₀ : Fin τ₀ → ℝ) (γ : ℝ) (N : ℕ) (v : Fin N → Euc(n)) :
    ℝ := sR(n) {u | ∀ j, sqCos (mNV M₀ σ₀ u) (v j) ≤ 1 - γ ^ 2}
private lemma cMiss_prop {n τ₀} (hn3 : 3 ≤ n) (M₀ : MA(n, τ₀)) {σ₀ : Fin τ₀ → ℝ} (hσ₀ : ∀ k, 0 <
    σ₀ k) {γ : ℝ} (hγ : γ ∈ Ioo 0 1) (N : ℕ) : Measurable (cMiss M₀ σ₀ γ N) ∧ Integrable
    (cMiss M₀ σ₀ γ N) mcG(n, N) ∧ ((stdG(n)).prod mcG(n, N)).real {p | ∀ j : Fin N, sqCos (mNV M₀
    σ₀ p.1) (p.2 j) ≤ 1 - γ ^ 2} ≤ (1 - γ ^ (n - 1) / ((n : ℝ) - 1)) ^ N ∧ ∫ v, cMiss M₀ σ₀ γ N v
    ∂mcG(n, N) ≤ (1 - γ ^ (n - 1) / ((n : ℝ) - 1)) ^ N := by
  let M_N := {p : Euc(n) × (Fin N → Euc(n)) | ∀ j, sqCos (mNV M₀ σ₀ p.1) (p.2 j) ≤ 1 - γ ^ 2}
  have hM_N : MeasurableSet M_N := (show M_N = ⋂ j, {p | sqCos (mNV M₀ σ₀ p.1) (p.2 j) ≤ 1 - γ ^
    2} from ofPred_forall _) ▸ MeasurableSet.iInter fun j ↦ measurableSet_le (mSqCos
    ((M₀.continuous_mixtureNoiseVec σ₀).measurable.comp measurable_fst) ((mPA j).comp
    measurable_snd)) mC
  obtain ⟨hm, hi, heq_sw⟩ := prodRealInt mcG(n, N) stdG(n) (measurable_swap hM_N)
  obtain ⟨_, hi_u, heq_u⟩ := prodRealInt stdG(n) mcG(n, N) hM_N
  have hle : ((stdG(n)).prod mcG(n, N)).real M_N ≤ (1 - γ ^ (n - 1) / ((n : ℝ) - 1)) ^ N :=
    heq_u.symm ▸ (integral_mono_ae hi_u (integrable_const _) ((stdG_ne0 bo).mono fun u hu ↦ by
      dsimp only; rw [show Prod.mk u ⁻¹' M_N = univ.pi (fun _ : Fin N ↦ {u' | sqCos (mNV M₀ σ₀ u)
        u' ≤ 1 - γ ^ 2}) from by ext; simp [M_N], measureReal_def, Measure.pi_pi, prod_const,
        card_univ, Fintype.card_fin, ENNReal.toReal_pow]
      exact pLeL mRn (sqCos_le hn3 (M₀.mixtureNoiseVec_ne_zero hσ₀ hu) ⟨hγ.1, hγ.2.le⟩)
        N)).trans_eq (by simp)
  exact ⟨hm, hi, hle, (heq_sw.symm.trans (by
    rw [← Measure.prod_swap, map_measureReal_apply measurable_swap (measurable_swap hM_N),
      preimage_preimage]; rfl)).trans_le hle⟩
/-- Explicit finite-`γ` heteroscedastic candidate-miss bound for cluster sizes `≥ 3`. -/
theorem lemma9_mixture_candidate_miss_bound {n τ₀ : ℕ} (hnt₀ : 4 < n - τ₀) (M₀ : MA(n, τ₀))
    (μ₀ σ₀ : Fin τ₀ → ℝ) {C_min σ_min σ_max γ : ℝ} (hC_pos : 0 < C_min) (hσmin : 0 < σ_min)
    (hσ₀ : ∀ k, σ_min ≤ σ₀ k ∧ σ₀ k ≤ σ_max) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (ht_half : 2 * γ ^ (1 / 8 : ℝ) ≤ 1)
    (ht_c₀ : (0.5 * C_min ^ 2 * σ_max / σ_min) * γ < 1)
    (ht_4τ : 4 * (τ₀ : ℝ) * γ ^ (1 / 2 : ℝ) < 0.5 * C_min ^ 2 * σ_max / σ_min)
    (ht_sM : σ_max ^ 2 * γ ^ (1 / 8 : ℝ) < 2)
    (ht_sm : 2 * σ_max * γ ^ (5 / 8 : ℝ) < σ_min)
    (ht_c₁ : σ_max * γ ^ (1 / 2 : ℝ) < σ_min / (8 * σ_max) * (C_min / sqrt τ₀))
    (ht_c₁sq : (2 * σ_max ^ 2 + 0.5 * C_min ^ 2 * σ_max / σ_min) * γ ^ (1 / 4 : ℝ) <
      (σ_min / (8 * σ_max) * (C_min / sqrt τ₀)) ^ 2)
    {Υ : Set (MixtureDiscreteParam n)} (hM₀ : (⟨τ₀, M₀⟩ : MixtureDiscreteParam n) ∈ Υ)
    (hcard : ∀ κ ∈ Υ, ∀ k : Fin κ.1, 3 ≤ (κ.2.clusterSet k).card)
    (hC_le : ∀ κ ∈ Υ, κ.1 ≤ τ₀ → κ.2.clusterSpan ≠ M₀.clusterSpan →
      C_min ≤ ‖κ.2.residProj (M₀.expandClusterVec μ₀)‖) :
    (γ ^ (3 / 2 : ℝ) / (log n / n) <
      log (0.5 * C_min ^ 2 * σ_max * γ / σ_min + 1) / (2 * τ₀ * log n / n)) ∧
    ∀ lam ∈ mixturePenaltyInterval n τ₀ C_min σ_min σ_max γ, ∀ N : ℕ,
      ((stdG(n)).prod (Measure.pi fun _ : Fin N ↦ stdG(n))).real
        {p | ⟨τ₀, M₀⟩ ∉ mixtureCandidateSet Υ lam (M₀.mixtureDataVec μ₀ σ₀ p.1) N p.2} ≤
      (4 * 2 ^ ((n : ℝ) / 2) + ∑ τ ∈ Finset.Icc 1 τ₀, (τ : ℝ) ^ n) * γ ^ (1 / 4 : ℝ) +
      (1 - γ ^ (n - 1) / ((n : ℝ) - 1)) ^ N := by
  let t := γ ^ (1 / 8 : ℝ)
  have ht : 0 < t := rpow_pos_of_pos hγ.1 _
  have ht1 : t < 1 := by linarith
  have ht8 : t ^ 8 = γ := by dsimp [t]; rw [← rpow_natCast, ← rpow_mul hγ.1.le]; norm_num
  have ht4 : t ^ 4 = γ ^ (1 / 2 : ℝ) := by
    dsimp [t]; rw [← rpow_natCast, ← rpow_mul hγ.1.le]; norm_num
  have ht2 : t ^ 2 = γ ^ (1 / 4 : ℝ) := by
    dsimp [t]; rw [← rpow_natCast, ← rpow_mul hγ.1.le]; norm_num
  have ht5 : t ^ 5 = γ ^ (5 / 8 : ℝ) := by
    dsimp [t]; rw [← rpow_natCast, ← rpow_mul hγ.1.le]; norm_num
  obtain ⟨hint, BadU, hBadU, hgood⟩ := lem9Explicit hnt₀ M₀ μ₀ σ₀ hC_pos hσmin hσ₀ ht ht1
    (ht8.symm ▸ ht_c₀) (ht4.symm ▸ ht_4τ) ht_sM (ht5.symm ▸ ht_sm) (ht4.symm ▸ ht_c₁)
    (ht2.symm ▸ ht_c₁sq) hM₀ hcard hC_le
  rw [ht8] at hint hgood; rw [ht2] at hBadU
  refine ⟨hint, fun lam hlam N ↦ ((pRm ((BadU ×ˢ univ) ∪ {p : Euc(n) × (Fin N → Euc(n)) | ∀
    j, sqCos (mNV M₀ σ₀ p.1) (p.2 j) ≤ 1 - γ ^ 2}) fun p hp ↦ (em (p.1 ∈ BadU)).elim (fun h1 ↦
    Or.inl ⟨h1, mem_univ _⟩) fun h1 ↦ Or.inr fun j ↦ not_lt.mp fun hj ↦ absurd (hgood lam hlam N
    p.1 p.2 h1 ⟨j, hj⟩) hp).trans (mRU _ _)).trans ((add_le_add hBadU (cMiss_prop bo M₀ (fun k ↦
    hσmin.trans_le (hσ₀ k).1) hγ N).2.2.1).trans_eq' (by
    rw [measureReal_prod_prod, probReal_univ, mul_one]))⟩
/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` showing the printed unnormalized distance
`‖(I - H_{U*}) U‖ / ‖U*‖` can be arbitrarily small even when `U ⟂ U*` and the normalized
distance `‖(I - H_{U*}) U‖ / ‖U‖ = 1`. -/
theorem lemma10_printed_rho_counterexample : ∀ γ : ℝ, 0 < γ →
    ∃ u us : Euc(2), u ≠ 0 ∧ us ≠ 0 ∧ ⟪u, us⟫ = 0 ∧ sqCos u us = 0 ∧
      ‖(ℝ ∙ us)ᗮ.starProjection u‖ / ‖u‖ = 1 ∧
      ‖(ℝ ∙ us)ᗮ.starProjection u‖ / ‖us‖ < γ := by
  intro γ hγ
  let u : Euc(2) := WithLp.toLp 2 ![1, 0]; let us : Euc(2) := WithLp.toLp 2 ![0, 2 / γ]
  have hu : u ≠ 0 := fun h ↦ by simpa [u] using congrArg (· 0) h
  have hus : us ≠ 0 := fun h ↦ by
    have h1 : γ = 0 := by simpa [us] using congrArg (· 1) h
    exact hγ.ne' h1
  have hinner : ⟪u, us⟫ = 0 := by simp [PiLp.inner_apply, Fin.sum_univ_two, u, us]
  have hproj : (ℝ ∙ us)ᗮ.starProjection u = u := Submodule.starProjection_eq_self_iff.mpr <|
    (Submodule.mem_orthogonal (ℝ ∙ us) u).mpr fun z hz ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      rw [rInL, real_inner_comm, hinner, mul_zero]
  have hnu : ‖u‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, u]
  have hnus : ‖us‖ = 2 / γ := (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp <| by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, us]
  refine ⟨u, us, hu, hus, hinner, by simp [sqCos_def, hinner],
    by rw [hproj, hnu, div_one], by rw [hproj, hnu, hnus, one_div_div]; linarith⟩
/-- Repaired joint candidate-miss probability bound (`3 ≤ card` on all clusters in `Υ`),
retaining the intermediate normalized-cone form and the polynomial lower bound. -/
theorem lemma10_mixture_candidate_miss_bound {n τ₀ : ℕ} (hnt₀ : 4 < n - τ₀) (M₀ : MA(n, τ₀))
    (μ₀ σ₀ : Fin τ₀ → ℝ) {C_min σ_min σ_max : ℝ} (hC_pos : 0 < C_min) (hσmin : 0 < σ_min)
    (hσ₀ : ∀ k, σ_min ≤ σ₀ k ∧ σ₀ k ≤ σ_max) {Υ : Set (MixtureDiscreteParam n)}
    (hM₀ : (⟨τ₀, M₀⟩ : MixtureDiscreteParam n) ∈ Υ)
    (hcard : ∀ κ ∈ Υ, ∀ k : Fin κ.1, 3 ≤ (κ.2.clusterSet k).card)
    (hC_le : ∀ κ ∈ Υ, κ.1 ≤ τ₀ → κ.2.clusterSpan ≠ M₀.clusterSpan →
      C_min ≤ ‖κ.2.residProj (M₀.expandClusterVec μ₀)‖) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ_δ : ℝ, γ_δ ∈ Ioo (0 : ℝ) 1 ∧
      (γ_δ ^ (3 / 2 : ℝ) / (log n / n) <
        log (0.5 * C_min ^ 2 * σ_max * γ_δ / σ_min + 1) / (2 * τ₀ * log n / n)) ∧
      ∀ lam ∈ mixturePenaltyInterval n τ₀ C_min σ_min σ_max γ_δ, ∀ N : ℕ,
        let p_miss := ((stdG(n)).prod (Measure.pi fun _ : Fin N ↦ stdG(n))).real
          {p | ⟨τ₀, M₀⟩ ∉ mixtureCandidateSet Υ lam (M₀.mixtureDataVec μ₀ σ₀ p.1) N p.2}
        let p_cone := ((stdG(n)).prod stdG(n)).real
          {q : Euc(n) × Euc(n) | ‖(ℝ ∙ q.2)ᗮ.starProjection q.1‖ / ‖q.1‖ ≤ γ_δ}
        p_miss ≤ δ + (1 - p_cone) ^ N ∧
          δ + (1 - p_cone) ^ N ≤ δ + (1 - γ_δ ^ (n - 1) / ((n : ℝ) - 1)) ^ N := by
  obtain ⟨γ_δ, hγ, hint, BadU, hBadU, hgood⟩ := lem9Core hnt₀ M₀ μ₀ σ₀ hC_pos hσmin hσ₀ hM₀ hcard
    hC_le hδ
  have hσ k := hσmin.trans_le (hσ₀ k).1
  let ν := betaMeasure (1 / 2) (((n : ℝ) - 1) / 2); have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast bo
  have : IsProbabilityMeasure ν := isProbabilityMeasureBeta (by norm_num) (by linarith)
  have msq (z : Euc(n)) : Measurable (sqCos z) := mSqCos mC measurable_id
  let S_cone : Set (Euc(n) × Euc(n)) := {q | ‖sP (ℝ ∙ q.2)ᗮ q.1‖ / ‖q.1‖ ≤ γ_δ}
  have hm_proj : Measurable (fun q : Euc(n) × Euc(n) ↦ ‖sP (ℝ ∙ q.2)ᗮ q.1‖) := by
    have hsqrt (q : Euc(n) × Euc(n)) :
        ‖sP (ℝ ∙ q.2)ᗮ q.1‖ = Real.sqrt (‖q.1‖ ^ 2 - ⟪q.2, q.1⟫ ^ 2 / ‖q.2‖ ^ 2) := by
      rw [← nSqOrth, Real.sqrt_sq (norm_nonneg _)]
    simp_rw [hsqrt]
    exact ((continuous_norm.measurable.comp measurable_fst).pow_const 2 |>.sub
      (((continuous_inner.measurable.comp (measurable_snd.prodMk measurable_fst)).pow_const 2).div
      ((continuous_norm.measurable.comp measurable_snd).pow_const 2))).sqrt
  have hS_meas : MeasurableSet S_cone :=
    measurableSet_le (hm_proj.div (continuous_norm.measurable.comp measurable_fst)) mC
  have horth_eq (q : Euc(n) × Euc(n)) :
      ‖sP (ℝ ∙ q.2)ᗮ q.1‖ ^ 2 = (1 - sqCos q.1 q.2) * ‖q.1‖ ^ 2 := by
    rw [nSqOrth]
    rcases eq_or_ne q.1 0 with h1 | h1; · simp [h1]
    rcases eq_or_ne q.2 0 with h2 | h2; · simp [h2, sqCos_def]
    rw [sqCos_def, real_inner_comm q.2 q.1]
    field_simp [norm_ne_zero_iff.mpr h1, norm_ne_zero_iff.mpr h2]
  have hiff {q : Euc(n) × Euc(n)} (hq1 : q.1 ≠ 0) :
      ‖sP (ℝ ∙ q.2)ᗮ q.1‖ / ‖q.1‖ ≤ γ_δ ↔ 1 - γ_δ ^ 2 ≤ sqCos q.1 q.2 := by
    have hpos : 0 < ‖q.1‖ := norm_pos_iff.mpr hq1
    rw [← sq_le_sq₀ (by positivity) hγ.1.le, div_pow, div_le_iff₀ (sq_pos_of_pos hpos),
      horth_eq, mul_le_mul_iff_left₀ (sq_pos_of_pos hpos)]
    constructor <;> intro <;> linarith
  have hcone_lt :
      1 - ((stdG(n)).prod stdG(n)).real S_cone = ν.real (Iio (1 - γ_δ ^ 2)) := by
    have hae_eq : S_coneᶜ =ᵐ[(stdG(n)).prod stdG(n)]
        {q : Euc(n) × Euc(n) | sqCos q.1 q.2 < 1 - γ_δ ^ 2} :=
      (Measure.quasiMeasurePreserving_fst.ae (stdG_ne0 bo)).mono fun q hq1 ↦
        (not_congr (hiff hq1)).trans not_le
    rw [← probReal_compl_eq_one_sub hS_meas, measureReal_congr hae_eq,
      (prodRealInt stdG(n) stdG(n)
        (measurableSet_lt (mSqCos measurable_fst measurable_snd) mC)).2.2,
      integral_congr_ae ((stdG_ne0 bo).mono fun u hu ↦ by
        change sR(n) (sqCos u ⁻¹' Iio (1 - γ_δ ^ 2)) = _
        rw [← map_measureReal_apply (msq u) measurableSet_Iio, (stdG_sqCos_law bo hu).map_eq]),
      integral_const, probReal_univ, one_smul]
  have hsing : ν {1 - γ_δ ^ 2} = 0 := by
    change (betaMeasure (1 / 2) (((n : ℝ) - 1) / 2)) {1 - γ_δ ^ 2} = 0
    rw [betaMeasure_eq_withDensity_ofReal, withDensity_apply _ (measurableSet_singleton _),
      Measure.restrict_eq_zero.mpr (measure_singleton _), lintegral_zero_measure]
  have hsub_iic : Set.Iic (1 - γ_δ ^ 2) ⊆ Iio (1 - γ_δ ^ 2) ∪ {1 - γ_δ ^ 2} :=
    fun _ hx ↦ (lt_or_eq_of_le hx).imp_right mem_singleton_iff.mpr
  have hIio_eq_Iic : ν.real (Iio (1 - γ_δ ^ 2)) = ν.real (Iic (1 - γ_δ ^ 2)) :=
    le_antisymm (measureReal_mono Iio_subset_Iic_self)
      ((measureReal_mono hsub_iic).trans ((mRU _ _).trans (by simp [measureReal_def, hsing])))
  have hcone_eq : 1 - ((stdG(n)).prod stdG(n)).real S_cone = ν.real (Iic (1 - γ_δ ^ 2)) :=
    hcone_lt.trans hIio_eq_Iic
  refine ⟨γ_δ, hγ, hint, fun lam hlam N ↦ ?_⟩
  let M_N : Set (Euc(n) × (Fin N → Euc(n))) :=
    {p | ∀ j, sqCos (mNV M₀ σ₀ p.1) (p.2 j) ≤ 1 - γ_δ ^ 2}
  have hM_N : MeasurableSet M_N := (show M_N = ⋂ j, {p | sqCos (mNV M₀ σ₀ p.1) (p.2 j) ≤ 1 -
    γ_δ ^ 2} from ofPred_forall _) ▸ MeasurableSet.iInter fun j ↦ measurableSet_le (mSqCos
    ((M₀.continuous_mixtureNoiseVec σ₀).measurable.comp measurable_fst) ((mPA j).comp
    measurable_snd)) mC
  have hM_eq : ((stdG(n)).prod mcG(n, N)).real M_N = (ν.real (Iic (1 - γ_δ ^ 2))) ^ N := by
    rw [(prodRealInt stdG(n) mcG(n, N) hM_N).2.2,
      integral_congr_ae (g := fun _ : Euc(n) ↦ (ν.real (Iic (1 - γ_δ ^ 2))) ^ N)
        ((stdG_ne0 bo).mono fun u hu ↦ by
          dsimp only
          rw [show Prod.mk u ⁻¹' M_N = Set.univ.pi (fun _ : Fin N ↦ sqCos (mNV M₀ σ₀ u) ⁻¹' Iic
              (1 - γ_δ ^ 2)) from by ext; simp [M_N],
            measureReal_def, Measure.pi_pi, prod_const, card_univ, Fintype.card_fin,
            ENNReal.toReal_pow, ← measureReal_def,
            ← map_measureReal_apply (msq (mNV M₀ σ₀ u)) measurableSet_Iic,
            (stdG_sqCos_law bo (M₀.mixtureNoiseVec_ne_zero hσ hu)).map_eq]),
      integral_const, probReal_univ, one_smul]
  change ((stdG(n)).prod mcG(n, N)).real _ ≤ δ + (1 - ((stdG(n)).prod stdG(n)).real S_cone) ^ N ∧
    δ + (1 - ((stdG(n)).prod stdG(n)).real S_cone) ^ N ≤
      δ + (1 - γ_δ ^ (n - 1) / ((n : ℝ) - 1)) ^ N
  rw [hcone_eq]
  refine ⟨((pRm ((BadU ×ˢ Set.univ) ∪ M_N) fun p hp ↦ (em (p.1 ∈ BadU)).elim (fun h1 ↦
    Or.inl ⟨h1, mem_univ _⟩) fun h1 ↦ Or.inr fun j ↦ not_lt.mp fun hj ↦ absurd (hgood lam hlam N
    p.1 p.2 h1 ⟨j, hj⟩) hp).trans (mRU (BadU ×ˢ Set.univ) M_N)).trans ((add_le_add hBadU
    hM_eq.le).trans_eq' (by rw [measureReal_prod_prod, probReal_univ, mul_one])), ?_⟩
  exact add_le_add le_rfl (pLeL mRn (beta_sqCos_Iic_le (n := n) bo ⟨hγ.1, hγ.2.le⟩) N)
/-- Conditional Monte-Carlo hit probability `P_{U | 𝒱_c}{(τ₀, M₀) ∈ Υ̂_{𝒱_c}(Y)}`. -/
def condMixCandProb {n τ₀ : ℕ} (Υ : Set (MixtureDiscreteParam n)) (M₀ : MA(n, τ₀)) (μ₀ σ₀ : Fin τ₀
    → ℝ) (lam : ℝ) (N : ℕ) (v : Fin N → Euc(n)) : ℝ :=
  (stdG(n)).real {u | ⟨τ₀, M₀⟩ ∈ mixtureCandidateSet Υ lam (mDV M₀ μ₀ σ₀ u) N v}
/-- Conditional Monte-Carlo screened coverage `P_{U | 𝒱_c}{τ₀ ∈ Ξ'_α(Y)}`. -/
def condMixScreenedCov {n τ₀ : ℕ} (Υ : Set (MixtureDiscreteParam n)) (M₀ : MA(n, τ₀)) (μ₀ σ₀ : Fin
    τ₀ → ℝ) (τ_hat : Euc(n) → ℕ) (lam α : ℝ) (N : ℕ) (v : Fin N → Euc(n)) : ℝ :=
  (stdG(n)).real {u | τ₀ ∈ mixtureScreenedConfidenceSet Υ τ_hat lam α N v (mDV M₀ μ₀ σ₀ u)}
private lemma thm6Dom {n τ₀ : ℕ} (hn3 : 3 ≤ n) (M₀ : MA(n, τ₀)) {σ₀ : Fin τ₀ → ℝ} (hσ : ∀ k, 0 <
    σ₀ k) {γ : ℝ} (hγ : γ ∈ Ioo 0 1) : ∃ c : ℝ, 0 < c ∧ ∀ X : (N : ℕ) → (Fin N → Euc(n)) → ℝ,
    (∀ N v, 0 ≤ X N v ∧ X N v ≤ cMiss M₀ σ₀ γ N v) → IsLittleOInProbability atTop (fun N ↦
    mcG(n, N)) X (fun N ↦ exp (-c * (N : ℝ))) := by
  have hn2 : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn3; let r := 1 - γ ^ (n - 1) / ((n : ℝ) - 1)
  let q : ℝ := max (1 / 2) r; let c : ℝ := -log q / 2; have hq0 : 0 < q := lt_max_of_lt_left bp
  have hc : 0 < c := div_pos (neg_pos.mpr (log_neg hq0 (max_lt (by norm_num) (sub_lt_self _
    (div_pos (pow_pos hγ.1 _) (by linarith)))))) two_pos; let eN (N : ℕ) := exp (-c * (N : ℝ))
  refine ⟨c, hc, fun X hXR ε hε ↦ squeeze_zero (fun _ ↦ mRn) (fun N ↦ ?_) (by
    simpa [eN, ← exp_nat_mul, mul_comm (-c)] using Tendsto.const_mul ε⁻¹
      (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-c)).le (exp_lt_one_iff.mpr (by linarith))))⟩
  obtain ⟨_, hR_int, _, hint_le⟩ := cMiss_prop hn3 M₀ hσ hγ N
  have hpow : r ^ N ≤ eN N * eN N := (pLeL (sub_nonneg.mpr (div_le_one_of_le₀ ((pow_le_one₀
    hγ.1.le hγ.2.le).trans (by linarith)) (by linarith))) ((le_max_right (1 / 2 : ℝ) r).trans_eq
    (show q = exp (-2 * c) by rw [show -2 * c = log q by dsimp [c]; ring, exp_log hq0]))
    N).trans_eq (by rw [← exp_nat_mul]; dsimp [eN]; rw [← exp_add]; congr 1; ring)
  exact ((pRm _ fun v hv ↦ ((abs_of_nonneg (hXR N v).1 ▸ abs_of_pos (exp_pos _) ▸
    mem_ofPred_eq.mp hv).trans (hXR N v).2)).trans (((le_div_iff₀' (mul_pos hε (exp_pos _))).mpr
    ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ mRn) hR_int _).trans
    (hint_le.trans hpow))).trans_eq (by
    simp only [eN, neg_mul]; field_simp [(exp_pos _).ne', hε.ne'])))
/-- Repaired exponential `o_p(e^{-c N})` conditional candidate-hit and screened coverage bounds. -/
theorem theorem6_mixture_screened_coverage_inProbability {n τ₀ : ℕ} (hnt₀ : 4 < n - τ₀) (M₀ : MA(n,
    τ₀)) (μ₀ σ₀ : Fin τ₀ → ℝ) {C_min σ_min σ_max : ℝ} (hC_pos : 0 < C_min) (hσmin : 0 < σ_min)
    (hσ₀ : ∀ k, σ_min ≤ σ₀ k ∧ σ₀ k ≤ σ_max) {Υ : Set (MixtureDiscreteParam n)} (hM₀ : (⟨τ₀, M₀⟩ :
    MixtureDiscreteParam n) ∈ Υ) (hcard : ∀ κ ∈ Υ, ∀ k : Fin κ.1, 3 ≤ (κ.2.clusterSet k).card)
    (hC_le : ∀ κ ∈ Υ, κ.1 ≤ τ₀ → κ.2.clusterSpan ≠ M₀.clusterSpan → C_min ≤ ‖κ.2.residProj
    (M₀.expandClusterVec μ₀)‖) {δ : ℝ} (hδ : 0 < δ) :
    let μ_MC : (N : ℕ) → Measure (Fin N → Euc(n)) := fun N ↦ Measure.pi fun _ : Fin N ↦ stdG(n)
    ∃ γ_δ : ℝ, ∃ c : ℝ, 0 < γ_δ ∧ γ_δ < 1 ∧ 0 < c ∧ (γ_δ ^ (3 / 2 : ℝ) / (log n / n) < log (0.5 *
    C_min ^ 2 * σ_max * γ_δ / σ_min + 1) / (2 * τ₀ * log n / n)) ∧ ∀ lam ∈ mixturePenaltyInterval n
    τ₀ C_min σ_min σ_max γ_δ, ∃ R₁ : (N : ℕ) → (Fin N → Euc(n)) → ℝ, (∀ N, Measurable (R₁ N)) ∧
    (∀ N v, 0 ≤ R₁ N v) ∧ IsLittleOInProbability atTop μ_MC R₁ (fun N ↦ exp (-c * (N : ℝ))) ∧
    (∀ N v, 1 - δ - R₁ N v ≤ condMixCandProb Υ M₀ μ₀ σ₀ lam N v) ∧ IsLittleOInProbability atTop μ_MC
    (fun N v ↦ max 0 (1 - δ - condMixCandProb Υ M₀ μ₀ σ₀ lam N v)) (fun N ↦ exp (-c * (N : ℝ))) ∧
    ∀ (τ_hat : Euc(n) → ℕ), Measurable τ_hat → ∀ α ∈ Icc (0 : ℝ) 1, (∀ N v, α - δ - R₁ N v ≤
    condMixScreenedCov Υ M₀ μ₀ σ₀ τ_hat lam α N v) ∧ IsLittleOInProbability atTop μ_MC (fun N v ↦
    max 0 (α - δ - condMixScreenedCov Υ M₀ μ₀ σ₀ τ_hat lam α N v)) (fun N ↦ exp (-c * (N : ℝ)))
    := by
  intro μ_MC; dsimp only [μ_MC]; obtain ⟨γ_δ, hγ, hint, BadU, hBadU, hgood⟩ := lem9Core hnt₀ M₀ μ₀
    σ₀ hC_pos hσmin hσ₀ hM₀ hcard hC_le hδ; have hσ k := hσmin.trans_le (hσ₀ k).1
  obtain ⟨c, hc, hdom⟩ := thm6Dom bo M₀ hσ hγ; let d := mDV M₀ μ₀ σ₀; let cM := cMiss M₀ σ₀ γ_δ
  refine ⟨γ_δ, c, hγ.1, hγ.2, hc, hint, fun lam hlam ↦ ?_⟩
  let C (N) (v : Fin N → Euc(n)) := {u | ⟨τ₀, M₀⟩ ∈ mixtureCandidateSet Υ lam (d u) N v}
  have hCc N v : sR(n) (C N v)ᶜ ≤ δ + cM N v := ((pRm (BadU ∪ _) fun u hu ↦ (em (u ∈ BadU)).elim
    Or.inl fun h1 ↦ Or.inr fun j ↦ not_lt.mp fun hj ↦ absurd (hgood lam hlam N u v h1 ⟨j, hj⟩)
    hu).trans (mRU _ _)).trans (add_le_add hBadU le_rfl)
  have hca N v : 1 - δ - cM N v ≤ condMixCandProb Υ M₀ μ₀ σ₀ lam N v := by
    change 1 - δ - cM N v ≤ sR(n) (C N v); linarith only [hCc N v, ((probReal_univ (μ :=
      stdG(n))).symm.trans_le (pRm (C N v ∪ (C N v)ᶜ) fun _ _ ↦ em _)).trans (mRU _ _)]
  have hcb (τ_hat : Euc(n) → ℕ) (hτ : Measurable τ_hat) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) N v :
      α - δ - cM N v ≤ condMixScreenedCov Υ M₀ μ₀ σ₀ τ_hat lam α N v := by
    have hcov := theorem_T_a_mixture_ge M₀ hτ (μ := μ₀) hσ (stdGLaw n) hα
    simp only [id_eq] at hcov; let S := {u | τ₀ ∈ mixtureScreenedConfidenceSet Υ τ_hat lam α N v
      (d u)}; change α - δ - cM N v ≤ sR(n) S
    linarith only [hcov, hCc N v, ((pRm (S ∪ (C N v)ᶜ) fun u hu ↦ (em (u ∈ C N v)).elim (fun hC ↦
      Or.inl ⟨M₀, hC, by simpa [mixtureBorelSet_def, d] using hu⟩) Or.inr).trans (mRU _ _) :
      sR(n) {u | (mixtureA M₀ (d u), mixtureB M₀ (d u), mixtureC M₀ (d u)) ∈ mixtureBorelSet M₀
      τ_hat α} ≤ sR(n) S + sR(n) (C N v)ᶜ)]
  exact ⟨cM, fun N ↦ (cMiss_prop bo M₀ hσ hγ N).1, fun _ _ ↦ mRn, hdom _ fun _ _ ↦ ⟨mRn, le_rfl⟩,
    hca, hdom _ fun N v ↦ ⟨le_max_left _ _, max_le mRn (sub_le_comm.mp (hca N v))⟩, fun τ_hat hτ
    α hα ↦ ⟨hcb τ_hat hτ α hα, hdom _ fun N v ↦ ⟨le_max_left _ _, max_le mRn (sub_le_comm.mp
    (hcb τ_hat hτ α hα N v))⟩⟩⟩
/-- Ambient i.i.d. Monte-Carlo concentration of screened mixture coverage via
`ProbabilityTheory.TendstoRelInProbability`. -/
theorem theorem6_mixture_screened_coverage_tendstoRelInProbability {n τ₀ : ℕ} (hnt₀ : 4 < n - τ₀)
    (M₀ : MA(n, τ₀)) (μ₀ σ₀ : Fin τ₀ → ℝ) {C_min σ_min σ_max : ℝ} (hC_pos : 0 < C_min) (hσmin : 0
    < σ_min) (hσ₀ : ∀ k, σ_min ≤ σ₀ k ∧ σ₀ k ≤ σ_max) {Υ : Set (MixtureDiscreteParam n)} (hM₀ :
    (⟨τ₀, M₀⟩ : MixtureDiscreteParam n) ∈ Υ) (hcard : ∀ κ ∈ Υ, ∀ k : Fin κ.1, 3 ≤ (κ.2.clusterSet
    k).card) (hC_le : ∀ κ ∈ Υ, κ.1 ≤ τ₀ → κ.2.clusterSpan ≠ M₀.clusterSpan → C_min ≤ ‖κ.2.residProj
    (M₀.expandClusterVec μ₀)‖) {Ω_MC : Type*} [MeasurableSpace Ω_MC] (P_MC : Measure Ω_MC)
    [IsProbabilityMeasure P_MC] {V_mc : ℕ → Ω_MC → Euc(n)} (hindep : iIndepFun V_mc P_MC) (hlaw :
    ∀ k, HasLaw (V_mc k) stdG(n) P_MC) {δ : ℝ} (hδ : 0 < δ) : ∃ γ_δ : ℝ, ∃ c : ℝ, 0 < γ_δ ∧ γ_δ < 1
    ∧ 0 < c ∧ (γ_δ ^ (3 / 2 : ℝ) / (log n / n) < log (0.5 * C_min ^ 2 * σ_max * γ_δ / σ_min + 1) /
    (2 * τ₀ * log n / n)) ∧ ∀ lam ∈ mixturePenaltyInterval n τ₀ C_min σ_min σ_max γ_δ,
    ProbabilityTheory.TendstoRelInProbability atTop (fun _ ↦ P_MC) (fun N ω ↦ max 0 (1 - δ -
    condMixCandProb Υ M₀ μ₀ σ₀ lam N (fun j ↦ V_mc j ω)) + exp (-c * (N : ℝ))) (fun N _ ↦ exp (-c *
    (N : ℝ))) ∧ ∀ (τ_hat : Euc(n) → ℕ), Measurable τ_hat → ∀ α ∈ Icc (0 : ℝ) 1,
    ProbabilityTheory.TendstoRelInProbability atTop (fun _ ↦ P_MC) (fun N ω ↦ max 0 (α - δ -
    condMixScreenedCov Υ M₀ μ₀ σ₀ τ_hat lam α N (fun j ↦ V_mc j ω)) + exp (-c * (N : ℝ))) (fun N _
    ↦ exp (-c * (N : ℝ))) := by
  obtain ⟨γ_δ, c, hγ0, hγ1, hc, hint, hmain⟩ := theorem6_mixture_screened_coverage_inProbability
    hnt₀ M₀ μ₀ σ₀ hC_pos hσmin hσ₀ hM₀ hcard hC_le hδ
  refine ⟨γ_δ, c, hγ0, hγ1, hc, hint, fun lam hlam ↦ ?_⟩
  obtain ⟨R₁, hR_m, hR_nn, hR_lo, hca, _, hcb⟩ := hmain lam hlam
  let eN (N : ℕ) := exp (-c * (N : ℝ)); have hpi N : HasLaw (fun ω (j : Fin N) ↦ V_mc j ω)
    mcG(n, N) P_MC := iIndepFun.hasLaw_pi (fun j ↦ hlaw j) (hindep.precomp Fin.val_injective)
  have htr (X : (N : ℕ) → (Fin N → Euc(n)) → ℝ) (hXR : ∀ N v, 0 ≤ X N v ∧ X N v ≤ R₁ N v) :
      TendstoRelInProbability atTop (fun _ ↦ P_MC) (fun N ω ↦ X N (fun j ↦ V_mc j ω) + eN N)
      (fun N _ ↦ eN N) := (isLittleOInProbability_iff_tendstoRelInProbability atTop (fun _ ↦ P_MC)
    (fun N ω ↦ X N fun j ↦ V_mc j ω) eN).mp fun ε hε ↦ squeeze_zero (fun _ ↦ mRn) (fun N ↦ (pRm _
    fun ω hω ↦ ((abs_of_nonneg (hXR N _).1 ▸ mem_ofPred_eq.mp hω).trans (hXR N _).2).trans_eq
    (abs_of_nonneg (hR_nn N _)).symm).trans_eq ((hpi N).measureReal_eq (measurableSet_le mC
    (continuous_abs.measurable.comp (hR_m N))))) (hR_lo ε hε)
  exact ⟨htr (fun N v ↦ max 0 (1 - δ - condMixCandProb Υ M₀ μ₀ σ₀ lam N v)) fun N v ↦ ⟨le_max_left
    _ _, max_le (hR_nn N v) (sub_le_comm.mp (hca N v))⟩, fun τ_hat hτ α hα ↦ htr (fun N v ↦ max 0
    (α - δ - condMixScreenedCov Υ M₀ μ₀ σ₀ τ_hat lam α N v)) fun N v ↦ ⟨le_max_left _ _, max_le
    (hR_nn N v) (sub_le_comm.mp ((hcb τ_hat hτ α hα).1 N v))⟩⟩
/-! ### Joint intended-domain witness (`n = 9, τ₀ = 2`) -/
/-- Joint non-vacuity witness on a heteroscedastic `n = 9`, `τ₀ = 2` normal mixture
(`μ₀ = ![-5, 5]`, `σ₀ = ![1, 2]`), verifying all hypotheses and instantiating `α = 95 / 100`,
`δ = 1 / 100` over the pool `Υ` of all partitions with cluster sizes `≥ 3`. -/
theorem mixture_intended_domain_witness : let M₀ : MA(9, 2) := ⟨fun i ↦ if i.1 < 4 then 0 else 1,
    fun k ↦ by fin_cases k; exacts [⟨⟨0, by omega⟩, by simp⟩, ⟨⟨4, by omega⟩, by simp⟩]⟩
    let M₁ : MA(9, 1) := ⟨fun _ ↦ 0, fun k ↦ ⟨⟨0, by omega⟩, Subsingleton.elim _ k⟩⟩
    let M₂ : MA(9, 2) := ⟨fun i ↦ if i.1 < 3 then 0 else 1, fun k ↦ by fin_cases k; exacts [⟨⟨0,
      by omega⟩, by simp⟩, ⟨⟨3, by omega⟩, by simp⟩]⟩
    let M₃ : MA(9, 3) := ⟨fun i ↦ if i.1 < 3 then 0 else if i.1 < 6 then 1 else 2, fun k ↦ by
      fin_cases k; exacts [⟨⟨0, by omega⟩, by simp⟩, ⟨⟨3, by omega⟩, by simp⟩, ⟨⟨6, by omega⟩, by
      simp⟩]⟩
    let μ₀ : Fin 2 → ℝ := ![-5, 5]; let σ₀ : Fin 2 → ℝ := ![1, 2]
    let Υ : Set (MixtureDiscreteParam 9) := {κ | ∀ k : Fin κ.1, 3 ≤ (κ.2.clusterSet k).card}
    let C_min := mixtureSeparationMin Υ M₀ μ₀
    4 < 9 - 2 ∧ IsMinimalMixtureParam M₀ μ₀ σ₀ ∧ (⟨1, M₁⟩ : MixtureDiscreteParam 9) ∈ Υ ∧ (⟨2, M₀⟩
    : MixtureDiscreteParam 9) ∈ Υ ∧ (⟨2, M₂⟩ : MixtureDiscreteParam 9) ∈ Υ ∧ (⟨3, M₃⟩ :
    MixtureDiscreteParam 9) ∈ Υ ∧ 0 < C_min ∧ (∀ k, (1 : ℝ) ≤ σ₀ k ∧ σ₀ k ≤ 2) ∧ ∃ γ_δ : ℝ, ∃ c :
    ℝ, 0 < γ_δ ∧ γ_δ < 1 ∧ 0 < c ∧ (γ_δ ^ (3 / 2 : ℝ) / (log 9 / 9) < log (0.5 * C_min ^ 2 * 2 *
    γ_δ / 1 + 1) / (2 * 2 * log 9 / 9)) ∧ ∀ lam ∈ mixturePenaltyInterval 9 2 C_min 1 2 γ_δ, ∃ R₁ :
    (N : ℕ) → (Fin N → Euc(9)) → ℝ, (∀ N v, 0 ≤ R₁ N v) ∧ IsLittleOInProbability atTop (fun N ↦
    Measure.pi fun _ : Fin N ↦ stdG(9)) R₁ (fun N ↦ exp (-c * (N : ℝ))) ∧ (∀ N v, 1 - (1 / 100 :
    ℝ) - R₁ N v ≤ condMixCandProb Υ M₀ μ₀ σ₀ lam N v) ∧ (∀ N v, (95 / 100 : ℝ) - (1 / 100 : ℝ) - R₁
    N v ≤ condMixScreenedCov Υ M₀ μ₀ σ₀ (fun _ ↦ 2) lam (95 / 100) N v) := by
  intro M₀ M₁ M₂ M₃ μ₀ σ₀ Υ C_min; have h0 : (⟨2, M₀⟩ : MDP(9)) ∈ Υ := by decide
  have hσ₀ k : (1 : ℝ) ≤ σ₀ k ∧ σ₀ k ≤ 2 := by fin_cases k <;> norm_num [σ₀]
  have hinj : Function.Injective μ₀ := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> first | rfl | norm_num [μ₀] at h
  have hC_pos : 0 < C_min := pos_mixtureSeparationMin_of_injective (Υ := Υ) (M₀ := M₀) hinj
    ⟨⟨1, M₁⟩, by decide, by dsimp; omega, fun hsp ↦ by
      have heq := (hsp ▸ M₀.expandClusterVec_mem_clusterSpan μ₀) ⟨0, bo⟩ ⟨4, bo⟩ rfl
      norm_num [M₀, μ₀] at heq⟩
  obtain ⟨γ_δ, c, hγ0, hγ1, hc, hint, hcov⟩ := theorem6_mixture_screened_coverage_inProbability bo
    M₀ μ₀ σ₀ hC_pos one_pos hσ₀ h0 (fun _ ↦ id) (fun _ ↦ mixtureSeparationMin_le) (bp : (0 : ℝ) <
    1 / 100)
  exact ⟨bo, (isMinimalMixtureParam_iff_injective M₀ μ₀ σ₀).mpr ⟨fun k ↦ by linarith [(hσ₀ k).1],
    fun _ _ h ↦ hinj (congrArg (·.1) h)⟩, by decide, h0, by decide, by decide, hC_pos, hσ₀, γ_δ,
    c, hγ0, hγ1, hc, hint, fun lam hl ↦ let ⟨R₁, _, hRnn, hRlo, hc1, _, hb⟩ := hcov lam hl
    ⟨R₁, hRnn, hRlo, hc1, (hb (fun _ ↦ 2) mC (95 / 100) (by norm_num)).1⟩⟩
end Papers.arxiv_2206_06421
end
