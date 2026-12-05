module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ibrahim Ekren, Xin Zhang,
   "A smooth variational principle on Wasserstein space", arXiv:2209.15028,
   https://arxiv.org/abs/2209.15028, DOI: https://doi.org/10.1090/proc/16466. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15028.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic

/-!
# Metric Borwein–Preiss Variational Principle and Second-Moment Transfer

This module establishes the metric Borwein–Preiss variational principle with squared-distance
gauge weights on a complete metric space, the second-moment transfer inequality controlled by the
sliced 2-Wasserstein distance, and the exact second-moment identity under isotropic Gaussian
convolution on $\mathcal{P}_2(\mathbb{R}^k)$.

## Main declarations

- `Papers.arxiv_2209_15028.exists_borwein_preiss_metric_sq`: metric Borwein–Preiss variational
  principle with geometrically weighted squared-distance perturbation on a complete metric space.
- `Papers.arxiv_2209_15028.sphereConstant_mul_integral_norm_sq_le`: second-moment transfer bound
  $\kappa \int \|y\|^2 \, d\nu(y) \le 2 \int \|x\|^2 \, d\mu(x) + 4 SW_2(\mu, \nu)^2$.
- `Papers.arxiv_2209_15028.integral_norm_sq_gaussianConv`: Gaussian convolution second-moment
  identity $\int \|x\|^2 \, d\mu^\sigma(x) = \int \|x\|^2 \, d\mu(x) + k \sigma^2$ for $\sigma > 0$.

## Source correspondence

- `main.tex` (`arXiv:2209.15028`, Section 1 & Section 2):
  - Metric Borwein–Preiss variational principle (`[Borwein–Zhu 2005, Theorem 2.5.2]`):
    `exists_borwein_preiss_metric_sq`.
  - Second-moment transfer inequality along spherical projections:
    `sphereConstant_mul_integral_norm_sq_le`.
  - Gaussian convolution second-moment identity: `integral_norm_sq_gaussianConv`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2209_15028

/-! ### Metric Borwein–Preiss variational principle -/

private def bpSum {X : Type*} [PseudoMetricSpace X] (δ : ℝ) (xSeq : ℕ → X) (k : ℕ) (x : X) : ℝ :=
  ∑ j ∈ Finset.range k, (δ ^ 2 / 2 ^ j) * dist x (xSeq j) ^ 2

private lemma bpSum_nonneg {X : Type*} [PseudoMetricSpace X] (δ : ℝ) (xSeq : ℕ → X) (k : ℕ)
    (x : X) : 0 ≤ bpSum δ xSeq k x :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma continuous_bpSum {X : Type*} [PseudoMetricSpace X] (δ : ℝ) (xSeq : ℕ → X) (k : ℕ) :
    Continuous (bpSum δ xSeq k) := by
  unfold bpSum
  fun_prop

private lemma bpSum_mono {X : Type*} [PseudoMetricSpace X] (δ : ℝ) (xSeq : ℕ → X) {k m : ℕ}
    (hkm : k ≤ m) (x : X) : bpSum δ xSeq k x ≤ bpSum δ xSeq m x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkm) fun _ _ _ ↦ by positivity

private lemma bpSum_add_term_le {X : Type*} [PseudoMetricSpace X] (δ : ℝ) (xSeq : ℕ → X) {k m : ℕ}
    (hkm : k < m) (x : X) :
    bpSum δ xSeq k x + (δ ^ 2 / 2 ^ k) * dist x (xSeq k) ^ 2 ≤ bpSum δ xSeq m x := by
  have hsub : insert k (Finset.range k) ⊆ Finset.range m := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact Finset.mem_range.mpr hkm
    · exact Finset.range_mono hkm.le hj'
  have hnot : k ∉ Finset.range k := Finset.notMem_range_self
  calc
    bpSum δ xSeq k x + (δ ^ 2 / 2 ^ k) * dist x (xSeq k) ^ 2
      = ∑ j ∈ insert k (Finset.range k), (δ ^ 2 / 2 ^ j) * dist x (xSeq j) ^ 2 := by
        dsimp [bpSum]
        rw [Finset.sum_insert hnot, add_comm]
    _ ≤ bpSum δ xSeq m x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity

private structure BPState {X : Type*} [PseudoMetricSpace X] (f : X → ℝ) (δ lam : ℝ) (x₀ : X)
    (k : ℕ) where
  pts : Fin (k + 1) → X
  hzero : pts 0 = x₀
  hle0 : f (pts (Fin.last k)) +
    ∑ j : Fin k, (δ ^ 2 / 2 ^ (j : ℕ)) * dist (pts (Fin.last k)) (pts j.castSucc) ^ 2 ≤ f x₀
  hmin : ∀ y : X, f (pts (Fin.last k)) +
    ∑ j : Fin k, (δ ^ 2 / 2 ^ (j : ℕ)) * dist (pts (Fin.last k)) (pts j.castSucc) ^ 2 ≤
    f y + ∑ j : Fin k, (δ ^ 2 / 2 ^ (j : ℕ)) * dist y (pts j.castSucc) ^ 2 + lam / 4 ^ k

private lemma exists_bpStep {X : Type*} [PseudoMetricSpace X] {f : X → ℝ}
    (hf : LowerSemicontinuous f) (hbdd : BddBelow (range f)) {δ lam : ℝ} (hlam : 0 < lam)
    (x₀ : X) (k : ℕ) (s : BPState f δ lam x₀ k) :
    ∃ s' : BPState f δ lam x₀ (k + 1),
      (∀ j : Fin (k + 1), s'.pts j.castSucc = s.pts j) ∧
      f (s'.pts (Fin.last (k + 1))) +
        ∑ j : Fin (k + 1), (δ ^ 2 / 2 ^ (j : ℕ)) *
          dist (s'.pts (Fin.last (k + 1))) (s'.pts j.castSucc) ^ 2 ≤
      f (s.pts (Fin.last k)) +
        ∑ j : Fin k, (δ ^ 2 / 2 ^ (j : ℕ)) *
          dist (s.pts (Fin.last k)) (s.pts j.castSucc) ^ 2 := by
  have hneX : Nonempty X := ⟨x₀⟩
  let xk : X := s.pts (Fin.last k)
  let H : X → ℝ := fun y ↦
    f y + ∑ j : Fin k, (δ ^ 2 / 2 ^ (j : ℕ)) * dist y (s.pts j.castSucc) ^ 2 +
      (δ ^ 2 / 2 ^ k) * dist y xk ^ 2
  have hH_lsc : LowerSemicontinuous H := by
    have hsum_cont : Continuous fun y : X ↦
        ∑ j : Fin k, (δ ^ 2 / 2 ^ (j : ℕ)) * dist y (s.pts j.castSucc) ^ 2 +
          (δ ^ 2 / 2 ^ k) * dist y xk ^ 2 := by fun_prop
    simpa [H, add_assoc] using hf.add hsum_cont.lowerSemicontinuous
  obtain ⟨B, hB⟩ := hbdd
  have hH_bdd : BddBelow (range H) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hfy : B ≤ f y := hB ⟨y, rfl⟩
    have h1 : 0 ≤ ∑ j : Fin k, (δ ^ 2 / 2 ^ (j : ℕ)) * dist y (s.pts j.castSucc) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have h2 : 0 ≤ (δ ^ 2 / 2 ^ k) * dist y xk ^ 2 := by positivity
    linarith
  have hHxk :
      H xk = f xk + ∑ j : Fin k, (δ ^ 2 / 2 ^ (j : ℕ)) * dist xk (s.pts j.castSucc) ^ 2 := by
    simp [H, xk]
  let m : ℝ := sInf (range H)
  have hm_le : m ≤ H xk := csInf_le hH_bdd ⟨xk, rfl⟩
  have hstep_ex : ∃ xNext : X, H xNext ≤ H xk ∧ ∀ y : X, H xNext ≤ H y + lam / 4 ^ (k + 1) := by
    by_cases heq : m = H xk
    · refine ⟨xk, le_rfl, fun y ↦ ?_⟩
      have hmy : m ≤ H y := csInf_le hH_bdd ⟨y, rfl⟩
      have hpos : 0 ≤ lam / 4 ^ (k + 1) := by positivity
      linarith
    · have hlt : m < H xk := lt_of_le_of_ne hm_le heq
      let η : ℝ := min (lam / 4 ^ (k + 1)) (H xk - m)
      have hη_pos : 0 < η := lt_min (by positivity) (sub_pos.mpr hlt)
      obtain ⟨_, ⟨xNext, rfl⟩, hxNext⟩ :=
        exists_lt_of_csInf_lt (range_nonempty H) (lt_add_of_pos_right m hη_pos)
      refine ⟨xNext, ?_, fun y ↦ ?_⟩
      · have hη1 : η ≤ H xk - m := min_le_right _ _
        linarith
      · have hη2 : η ≤ lam / 4 ^ (k + 1) := min_le_left _ _
        have hmy : m ≤ H y := csInf_le hH_bdd ⟨y, rfl⟩
        linarith
  obtain ⟨xNext, hxNext_le, hxNext_min⟩ := hstep_ex
  let pts' : Fin (k + 2) → X := Fin.snoc (α := fun _ ↦ X) s.pts xNext
  have hpts'_cast (j : Fin (k + 1)) : pts' j.castSucc = s.pts j := by
    dsimp [pts']
    simp
  have hpts'_last : pts' (Fin.last (k + 1)) = xNext := by
    dsimp [pts']
    simp
  have hsum_snoc (y : X) :
      ∑ j : Fin (k + 1), (δ ^ 2 / 2 ^ (j : ℕ)) * dist y (pts' j.castSucc) ^ 2 =
      ∑ j : Fin k, (δ ^ 2 / 2 ^ (j : ℕ)) * dist y (s.pts j.castSucc) ^ 2 +
        (δ ^ 2 / 2 ^ k) * dist y xk ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hpts'_cast, Fin.val_castSucc]
    · simp [xk, hpts'_cast]
  have hstep_ineq :
      f xNext + ∑ j : Fin (k + 1), (δ ^ 2 / 2 ^ (j : ℕ)) * dist xNext (pts' j.castSucc) ^ 2 ≤
      f xk + ∑ j : Fin k, (δ ^ 2 / 2 ^ (j : ℕ)) * dist xk (s.pts j.castSucc) ^ 2 := by
    rw [hsum_snoc xNext]
    calc
      f xNext + (∑ j : Fin k, (δ ^ 2 / 2 ^ (j : ℕ)) * dist xNext (s.pts j.castSucc) ^ 2 +
          (δ ^ 2 / 2 ^ k) * dist xNext xk ^ 2)
        = H xNext := by simp [H, add_assoc]
      _ ≤ H xk := hxNext_le
      _ = f xk + ∑ j : Fin k, (δ ^ 2 / 2 ^ (j : ℕ)) * dist xk (s.pts j.castSucc) ^ 2 := hHxk
  refine ⟨
    { pts := pts'
      hzero := by
        rw [← Fin.castSucc_zero, hpts'_cast]
        exact s.hzero
      hle0 := by
        rw [hpts'_last]
        exact hstep_ineq.trans s.hle0
      hmin := fun y ↦ by
        rw [hpts'_last, hsum_snoc xNext, hsum_snoc y]
        simpa [H, add_assoc] using hxNext_min y },
    hpts'_cast,
    by
      dsimp only
      rw [hpts'_last]
      exact hstep_ineq⟩

/-- **Metric Borwein–Preiss variational principle** for squared-distance gauge weights: given a
bounded-above upper semicontinuous function $G$ on a complete metric space $X$, $\delta > 0$,
$\lambda > 0$, and a $\lambda$-approximate maximizer $x_0$, there exist a point $\bar{x} \in X$
and a sequence $(x_n)_{n \ge 0}$ with $x_0$ as initial term such that $\bar{x}$ is the strict
global maximizer of $x \mapsto G(x) - \delta^2 \sum_{n=0}^\infty 2^{-n} d(x, x_n)^2$ with
$G(x_0) \le G(\bar{x}) - \delta^2 \phi(\bar{x})$ and
$d(\bar{x}, x_n)^2 \le \lambda / (2^n \delta^2)$. -/
theorem exists_borwein_preiss_metric_sq {X : Type*} [MetricSpace X] [CompleteSpace X]
    {G : X → ℝ} (hG : UpperSemicontinuous G) (hbdd : BddAbove (range G))
    {δ lam : ℝ} (hδ : 0 < δ) (hlam : 0 < lam)
    {x₀ : X} (hx₀ : (⨆ x, G x) - lam ≤ G x₀) :
    ∃ (xBar : X) (xSeq : ℕ → X),
      xSeq 0 = x₀ ∧
      (∀ x : X, Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * dist x (xSeq n) ^ 2)) ∧
      (∀ x : X, 0 ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n * dist x (xSeq n) ^ 2) ∧
      (∀ n : ℕ, dist xBar (xSeq n) ^ 2 ≤ lam / (2 ^ n * δ ^ 2)) ∧
      G x₀ ≤ G xBar - δ ^ 2 * ∑' n : ℕ, (1 / 2 : ℝ) ^ n * dist xBar (xSeq n) ^ 2 ∧
      ∀ x : X, x ≠ xBar →
        G x - δ ^ 2 * ∑' n : ℕ, (1 / 2 : ℝ) ^ n * dist x (xSeq n) ^ 2 <
          G xBar - δ ^ 2 * ∑' n : ℕ, (1 / 2 : ℝ) ^ n * dist xBar (xSeq n) ^ 2 := by
  let f : X → ℝ := fun x ↦ -G x
  have hf_lsc : LowerSemicontinuous f := hG.neg
  have hf_bdd : BddBelow (range f) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨-M, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact neg_le_neg (hM ⟨x, rfl⟩)
  have hf_x₀ : ∀ y : X, f x₀ ≤ f y + lam := fun y ↦ by
    have hle : G y ≤ ⨆ x, G x := le_ciSup hbdd y
    dsimp [f]
    linarith
  let s₀ : BPState f δ lam x₀ 0 :=
    { pts := fun _ ↦ x₀
      hzero := rfl
      hle0 := by simp
      hmin := fun y ↦ by simpa using hf_x₀ y }
  let state : (k : ℕ) → BPState f δ lam x₀ k :=
    Nat.rec s₀ (fun k s ↦ Classical.choose (exists_bpStep hf_lsc hf_bdd hlam x₀ k s))
  have hstate_succ (k : ℕ) :
      state (k + 1) = Classical.choose (exists_bpStep hf_lsc hf_bdd hlam x₀ k (state k)) := rfl
  let xSeq : ℕ → X := fun k ↦ (state k).pts (Fin.last k)
  have hxSeq_zero : xSeq 0 = x₀ := (state 0).hzero
  have hpts_eq : ∀ (k : ℕ) (j : Fin (k + 1)), (state k).pts j = xSeq j := by
    intro k
    induction k with
    | zero =>
      intro j
      fin_cases j
      rfl
    | succ k ih =>
      intro j
      refine Fin.lastCases ?_ ?_ j
      · rfl
      · intro i
        have hcast := (Classical.choose_spec
          (exists_bpStep hf_lsc hf_bdd hlam x₀ k (state k))).1 i
        rw [← hstate_succ k] at hcast
        exact hcast.trans (ih i)
  let F : ℕ → X → ℝ := fun k y ↦ f y + bpSum δ xSeq k y
  have hF_sum (k : ℕ) (y : X) :
      f y + ∑ j : Fin k, (δ ^ 2 / 2 ^ (j : ℕ)) * dist y ((state k).pts j.castSucc) ^ 2 = F k y := by
    dsimp [F, bpSum]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hpts_eq k j.castSucc]
    rfl
  have hI1 (k : ℕ) : F k (xSeq k) ≤ f x₀ := by
    rw [← hF_sum k (xSeq k)]
    exact (state k).hle0
  have hI2 (k : ℕ) (y : X) : F k (xSeq k) ≤ F k y + lam / 4 ^ k := by
    rw [← hF_sum k (xSeq k), ← hF_sum k y]
    exact (state k).hmin y
  have hF_step (k : ℕ) : F (k + 1) (xSeq (k + 1)) ≤ F k (xSeq k) := by
    rw [← hF_sum (k + 1) (xSeq (k + 1)), ← hF_sum k (xSeq k)]
    have hspec := (Classical.choose_spec
      (exists_bpStep hf_lsc hf_bdd hlam x₀ k (state k))).2
    rw [← hstate_succ k] at hspec
    exact hspec
  have hF_anti : Antitone fun k ↦ F k (xSeq k) := antitone_nat_of_succ_le hF_step
  have hdist_sq_le {k m : ℕ} (hkm : k ≤ m) :
      dist (xSeq m) (xSeq k) ^ 2 ≤ lam / (2 ^ k * δ ^ 2) := by
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · have h1 : F k (xSeq m) + (δ ^ 2 / 2 ^ k) * dist (xSeq m) (xSeq k) ^ 2 ≤ F m (xSeq m) := by
        dsimp [F]
        linarith [bpSum_add_term_le δ xSeq hlt (xSeq m)]
      have h2 : F m (xSeq m) ≤ F k (xSeq k) := hF_anti hkm
      have h3 : F k (xSeq k) ≤ F k (xSeq m) + lam / 4 ^ k := hI2 k (xSeq m)
      have hmul : (δ ^ 2 / 2 ^ k) * dist (xSeq m) (xSeq k) ^ 2 ≤ lam / 4 ^ k := by linarith
      have hpos : 0 < δ ^ 2 / 2 ^ k := by positivity
      rw [← le_div_iff₀' hpos] at hmul
      have hdiv : (lam / 4 ^ k) / (δ ^ 2 / 2 ^ k) = lam / (2 ^ k * δ ^ 2) := by
        have h4 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
        rw [h4]
        field_simp
      rwa [hdiv] at hmul
  have hdist_le {k m : ℕ} (hkm : k ≤ m) :
      dist (xSeq k) (xSeq m) ≤ Real.sqrt (lam / (2 ^ k * δ ^ 2)) := by
    rw [dist_comm]
    exact Real.le_sqrt_of_sq_le (hdist_sq_le hkm)
  have hbound_tendsto : Tendsto (fun k : ℕ ↦ Real.sqrt (lam / (2 ^ k * δ ^ 2))) atTop (𝓝 0) := by
    rw [← Real.sqrt_zero]
    refine Real.continuous_sqrt.continuousAt.tendsto.comp ?_
    have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have hmul : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k * δ ^ 2) atTop atTop :=
      hpow.atTop_mul_const (sq_pos_of_pos hδ)
    exact tendsto_const_nhds.div_atTop hmul
  obtain ⟨xBar, hxBar⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_tendsto_0' _ (fun _ _ h ↦ hdist_le h) hbound_tendsto)
  have hxBar_dist_sq (k : ℕ) : dist xBar (xSeq k) ^ 2 ≤ lam / (2 ^ k * δ ^ 2) :=
    le_of_tendsto ((hxBar.dist tendsto_const_nhds).pow 2)
      (eventually_atTop.mpr ⟨k, fun _ hkm ↦ hdist_sq_le hkm⟩)
  have hsummable (x : X) : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * dist x (xSeq n) ^ 2) := by
    let M : ℝ := (dist x xBar + Real.sqrt (lam / δ ^ 2)) ^ 2
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left M)
    have hdn : dist x (xSeq n) ≤ dist x xBar + Real.sqrt (lam / δ ^ 2) := by
      have h1 : dist x (xSeq n) ≤ dist x xBar + dist xBar (xSeq n) := dist_triangle _ _ _
      have h2 : dist xBar (xSeq n) ≤ Real.sqrt (lam / δ ^ 2) := by
        refine Real.le_sqrt_of_sq_le ((hxBar_dist_sq n).trans ?_)
        have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
        gcongr
        nlinarith [sq_pos_of_pos hδ]
      linarith
    have hsq : dist x (xSeq n) ^ 2 ≤ M := by
      dsimp [M]
      gcongr
    calc
      (1 / 2 : ℝ) ^ n * dist x (xSeq n) ^ 2 ≤ (1 / 2 : ℝ) ^ n * M := by gcongr
      _ = M * (1 / 2 : ℝ) ^ n := mul_comm _ _
  have hphi_nonneg (x : X) : 0 ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n * dist x (xSeq n) ^ 2 :=
    tsum_nonneg fun _ ↦ by positivity
  have hδphi_eq (x : X) :
      δ ^ 2 * (∑' n : ℕ, (1 / 2 : ℝ) ^ n * dist x (xSeq n) ^ 2) =
        ∑' n : ℕ, (δ ^ 2 / 2 ^ n) * dist x (xSeq n) ^ 2 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [one_div, inv_pow, div_eq_mul_inv]
    ring
  have hsummable_δ (x : X) : Summable (fun n : ℕ ↦ (δ ^ 2 / 2 ^ n) * dist x (xSeq n) ^ 2) := by
    have h := (hsummable x).mul_left (δ ^ 2)
    refine h.congr fun n ↦ ?_
    rw [one_div, inv_pow, div_eq_mul_inv]
    ring
  have hlim_lower (N : ℕ) :
      f xBar + δ ^ 2 * (∑' n : ℕ, (1 / 2 : ℝ) ^ n * dist xBar (xSeq n) ^ 2) ≤ F N (xSeq N) := by
    have hpartial (m : ℕ) : f xBar + bpSum δ xSeq m xBar ≤ F N (xSeq N) := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hev1 : ∀ᶠ k in atTop, f xBar - ε / 2 < f (xSeq k) :=
        hxBar.eventually (hf_lsc.lowerSemicontinuousAt xBar (f xBar - ε / 2) (by linarith))
      have hev2 : ∀ᶠ k in atTop, bpSum δ xSeq m xBar - ε / 2 < bpSum δ xSeq m (xSeq k) :=
        (((continuous_bpSum δ xSeq m).tendsto xBar).comp hxBar).eventually
          (eventually_gt_nhds (by linarith))
      have hev3 : ∀ᶠ k in atTop, max m N ≤ k := eventually_ge_atTop (max m N)
      obtain ⟨k, hk1, hk2, hk3⟩ := (hev1.and (hev2.and hev3)).exists
      have hmk : m ≤ k := (le_max_left m N).trans hk3
      have hNk : N ≤ k := (le_max_right m N).trans hk3
      have hsum_le : f (xSeq k) + bpSum δ xSeq m (xSeq k) ≤ F N (xSeq N) :=
        (add_le_add_right (bpSum_mono δ xSeq hmk (xSeq k)) _).trans (hF_anti hNk)
      linarith
    rw [hδphi_eq xBar]
    exact le_of_tendsto (tendsto_const_nhds.add (hsummable_δ xBar).tendsto_sum_tsum_nat)
      (eventually_atTop.mpr ⟨0, fun m _ ↦ hpartial m⟩)
  have hc_ineq : G x₀ ≤ G xBar - δ ^ 2 * ∑' n : ℕ, (1 / 2 : ℝ) ^ n * dist xBar (xSeq n) ^ 2 := by
    have h0 := (hlim_lower 0).trans (hI1 0)
    linarith
  refine ⟨xBar, xSeq, hxSeq_zero, hsummable, hphi_nonneg, hxBar_dist_sq, hc_ineq, fun x hx ↦ ?_⟩
  by_contra! hle
  have hfx : f x + δ ^ 2 * ∑' n : ℕ, (1 / 2 : ℝ) ^ n * dist x (xSeq n) ^ 2 ≤
      f xBar + δ ^ 2 * ∑' n : ℕ, (1 / 2 : ℝ) ^ n * dist xBar (xSeq n) ^ 2 := by
    dsimp [f]
    linarith
  have hx_dist (n : ℕ) : dist x (xSeq n) ^ 2 ≤ lam / (2 ^ n * δ ^ 2) := by
    have hterm_le :
        F n x + (δ ^ 2 / 2 ^ n) * dist x (xSeq n) ^ 2 ≤
          f x + δ ^ 2 * ∑' j : ℕ, (1 / 2 : ℝ) ^ j * dist x (xSeq j) ^ 2 := by
      rw [hδphi_eq x]
      dsimp [F, bpSum]
      rw [add_assoc]
      refine add_le_add_right ?_ (f x)
      rw [← Finset.sum_range_succ]
      exact (hsummable_δ x).sum_le_tsum (Finset.range (n + 1)) fun _ _ ↦ by positivity
    have hchain : F n x + (δ ^ 2 / 2 ^ n) * dist x (xSeq n) ^ 2 ≤ F n x + lam / 4 ^ n :=
      hterm_le.trans (hfx.trans ((hlim_lower n).trans (hI2 n x)))
    have hmul : (δ ^ 2 / 2 ^ n) * dist x (xSeq n) ^ 2 ≤ lam / 4 ^ n := by linarith
    have hpos : 0 < δ ^ 2 / 2 ^ n := by positivity
    rw [← le_div_iff₀' hpos] at hmul
    have hdiv : (lam / 4 ^ n) / (δ ^ 2 / 2 ^ n) = lam / (2 ^ n * δ ^ 2) := by
      have h4 : (4 : ℝ) ^ n = (2 ^ n) ^ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
      rw [h4]
      field_simp
    rwa [hdiv] at hmul
  have hx_eq : dist x xBar ^ 2 ≤ 0 := by
    have ht1 : Tendsto (fun n : ℕ ↦ dist x (xSeq n) ^ 2) atTop (𝓝 (dist x xBar ^ 2)) :=
      (tendsto_const_nhds.dist hxBar).pow 2
    have ht2 : Tendsto (fun n : ℕ ↦ lam / (2 ^ n * δ ^ 2)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt one_lt_two
      exact tendsto_const_nhds.div_atTop (hpow.atTop_mul_const (sq_pos_of_pos hδ))
    exact le_of_tendsto_of_tendsto ht1 ht2 (eventually_atTop.mpr ⟨0, fun n _ ↦ hx_dist n⟩)
  exact hx (dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hx_eq (sq_nonneg _))))

/-! ### Second-moment transfer inequality for sliced Wasserstein distance -/

private lemma integrable_sq_wassersteinReal (α : TauCeti.WassersteinSpace 2 ℝ) :
    Integrable (fun z : ℝ ↦ z ^ 2) ((α : ProbabilityMeasure ℝ) : Measure ℝ) := by
  have hfin := α.hasFiniteMoment
  rw [TauCeti.hasFiniteMoment_def] at hfin
  obtain ⟨z₀, hz₀⟩ := hfin
  have h0 : MemLp (fun z : ℝ ↦ z - z₀) 2 ((α : ProbabilityMeasure ℝ) : Measure ℝ) := by
    refine (memLp_congr_eNorm (continuous_id.sub continuous_const).aestronglyMeasurable
      (measurable_edist_right.comp_aemeasurable measurable_id.aemeasurable).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)).2 hz₀
    dsimp only [Pi.sub_apply, Function.comp_apply, id_eq]
    rw [edist_dist, Real.dist_eq, abs_sub_comm, Real.eNorm_eq_ofReal_abs, eNorm_eq_self]
  have hsum : MemLp (fun z : ℝ ↦ (z - z₀) + z₀) 2 ((α : ProbabilityMeasure ℝ) : Measure ℝ) :=
    h0.add (memLp_const z₀)
  have hid : MemLp (fun z : ℝ ↦ z) 2 ((α : ProbabilityMeasure ℝ) : Measure ℝ) := by
    simpa only [sub_add_cancel] using hsum
  simpa using hid.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top

private lemma integrable_projMap_sq_prod {k : ℕ} (μ : P2 k) :
    Integrable
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 × EuclideanSpace ℝ (Fin k) ↦
        projMap (p.1 : EuclideanSpace ℝ (Fin k)) p.2 ^ 2)
      ((sphereMeasure k).prod (toMeasure μ)) := by
  simp_rw [projMap_def]
  refine ((integrable_norm_sq_toMeasure μ).comp_snd (sphereMeasure k)).mono'
    (by fun_prop) (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hθ : ‖(p.1 : EuclideanSpace ℝ (Fin k))‖ = 1 := norm_eq_of_mem_sphere p.1
  have habs : |⟪p.2, (p.1 : EuclideanSpace ℝ (Fin k))⟫| ≤ ‖p.2‖ := by
    simpa [hθ] using abs_real_inner_le_norm p.2 (p.1 : EuclideanSpace ℝ (Fin k))
  nlinarith [abs_nonneg ⟪p.2, (p.1 : EuclideanSpace ℝ (Fin k))⟫, norm_nonneg p.2,
    sq_abs ⟪p.2, (p.1 : EuclideanSpace ℝ (Fin k))⟫]

private lemma integral_sphere_integral_projMeasure_sq {k : ℕ} (μ : P2 k) :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      (∫ z : ℝ, z ^ 2 ∂((projMeasure (θ : EuclideanSpace ℝ (Fin k)) μ : ProbabilityMeasure ℝ) :
        Measure ℝ)) ∂sphereMeasure k =
      sphereConstant k * ∫ x, ‖x‖ ^ 2 ∂toMeasure μ := by
  have hinner (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
      ∫ z : ℝ, z ^ 2 ∂((projMeasure (θ : EuclideanSpace ℝ (Fin k)) μ : ProbabilityMeasure ℝ) :
        Measure ℝ) =
      ∫ x, projMap (θ : EuclideanSpace ℝ (Fin k)) x ^ 2 ∂toMeasure μ := by
    rw [toMeasure_projMeasure,
      integral_map (measurable_projMap _).aemeasurable
        (Measurable.aestronglyMeasurable (by fun_prop))]
  simp_rw [hinner]
  rw [integral_integral_swap (integrable_projMap_sq_prod μ)]
  simp_rw [integral_inner_sq_sphereMeasure]
  exact integral_const_mul _ _

private lemma integral_projMeasure_sq_le {k : ℕ}
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ ν : P2 k) :
    ∫ z : ℝ, z ^ 2 ∂((projMeasure (θ : EuclideanSpace ℝ (Fin k)) ν : ProbabilityMeasure ℝ) :
      Measure ℝ) ≤
      2 * ∫ x, projMap (θ : EuclideanSpace ℝ (Fin k)) x ^ 2 ∂toMeasure μ +
        4 * ((1 / 2 : ℝ) *
          dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) μ)
            (projMeasure (θ : EuclideanSpace ℝ (Fin k)) ν) ^ 2) := by
  let μθ := projMeasure (θ : EuclideanSpace ℝ (Fin k)) μ
  let νθ := projMeasure (θ : EuclideanSpace ℝ (Fin k)) ν
  let mμθ : Measure ℝ := ((μθ : ProbabilityMeasure ℝ) : Measure ℝ)
  let mνθ : Measure ℝ := ((νθ : ProbabilityMeasure ℝ) : Measure ℝ)
  obtain ⟨π, hπopt⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow mμθ mνθ 2
  have hπ : TauCeti.IsCoupling π mμθ mνθ := hπopt.1
  have hπ_prob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hp1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) π := by
    have h1 : Integrable (fun z : ℝ ↦ z ^ 2) mμθ := integrable_sq_wassersteinReal μθ
    rw [← hπ.fst_eq] at h1
    exact (integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
      measurable_fst.aemeasurable).mp h1
  have hp2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) π := by
    have h2 : Integrable (fun z : ℝ ↦ z ^ 2) mνθ := integrable_sq_wassersteinReal νθ
    rw [← hπ.snd_eq] at h2
    exact (integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
      measurable_snd.aemeasurable).mp h2
  have hp12 : Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) π := by
    refine ((hp1.const_mul 2).add (hp2.const_mul 2)).mono' (by fun_prop) (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    nlinarith [sq_nonneg (p.1 + p.2)]
  have h_lhs : ∫ z : ℝ, z ^ 2 ∂mνθ = ∫ p : ℝ × ℝ, p.2 ^ 2 ∂π := by
    rw [← hπ.snd_eq, Measure.snd,
      integral_map measurable_snd.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  have h_rhs1 : ∫ x, projMap (θ : EuclideanSpace ℝ (Fin k)) x ^ 2 ∂toMeasure μ =
      ∫ p : ℝ × ℝ, p.1 ^ 2 ∂π := by
    rw [← integral_map (f := fun z : ℝ ↦ z ^ 2) (measurable_projMap _).aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop)), ← toMeasure_projMeasure]
    change ∫ z : ℝ, z ^ 2 ∂mμθ = _
    rw [← hπ.fst_eq, Measure.fst,
      integral_map measurable_fst.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  have h_dist : dist μθ νθ ^ 2 = ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂π := by
    have hopt' : TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) π mμθ mνθ := by
      simpa using hπopt
    simpa [Real.norm_eq_abs, sq_abs] using TauCeti.WassersteinSpace.dist_sq_eq_integral hopt'
  have h_int : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂π ≤
      ∫ p : ℝ × ℝ, (2 * p.1 ^ 2 + 2 * (p.1 - p.2) ^ 2) ∂π := by
    refine integral_mono hp2 ((hp1.const_mul 2).add (hp12.const_mul 2)) fun p ↦ ?_
    nlinarith [sq_nonneg (2 * p.1 - p.2)]
  rw [integral_add (hp1.const_mul 2) (hp12.const_mul 2), integral_const_mul,
    integral_const_mul] at h_int
  change ∫ z : ℝ, z ^ 2 ∂mνθ ≤ _
  rw [h_lhs, h_rhs1]
  dsimp [μθ, νθ] at h_dist
  linarith

private lemma projMeasure_zero_eq {k : ℕ} (μ ν : P2 k) :
    projMeasure (0 : EuclideanSpace ℝ (Fin k)) μ = projMeasure 0 ν := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_projMeasure, toMeasure_projMeasure]
  have hmap0 (α : P2 k) :
      (toMeasure α).map (projMap (0 : EuclideanSpace ℝ (Fin k))) = Measure.dirac 0 := by
    have hfun : projMap (0 : EuclideanSpace ℝ (Fin k)) = fun _ ↦ (0 : ℝ) := by
      ext x
      simp [projMap_def]
    rw [hfun, Measure.map_const, measure_univ, one_smul]
  rw [hmap0 μ, hmap0 ν]

private lemma dist_projMeasure_zero_sq_le {k : ℕ}
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (α : P2 k) :
    dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) α) (projMeasure 0 α) ^ 2 ≤
      ∫ x, ‖x‖ ^ 2 ∂toMeasure α := by
  let π₀ : Measure (ℝ × ℝ) :=
    (toMeasure α).map fun x ↦ (projMap (θ : EuclideanSpace ℝ (Fin k)) x, 0)
  have hcoup : TauCeti.IsCoupling π₀
      ((projMeasure (θ : EuclideanSpace ℝ (Fin k)) α : ProbabilityMeasure ℝ) : Measure ℝ)
      ((projMeasure (0 : EuclideanSpace ℝ (Fin k)) α : ProbabilityMeasure ℝ) : Measure ℝ) := by
    refine ⟨?_, ?_⟩
    · rw [toMeasure_projMeasure, Measure.fst,
        Measure.map_map measurable_fst ((measurable_projMap _).prodMk measurable_const)]
      rfl
    · rw [toMeasure_projMeasure, Measure.snd,
        Measure.map_map measurable_snd ((measurable_projMap _).prodMk measurable_const)]
      congr 1
      ext x
      simp [projMap_def]
  have h1 : dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) α) (projMeasure 0 α) ^ 2 ≤
      ∫ p : ℝ × ℝ, ‖p.1 - p.2‖ ^ 2 ∂π₀ :=
    TauCeti.WassersteinSpace.dist_sq_le_integral hcoup
  have h2 : ∫ p : ℝ × ℝ, ‖p.1 - p.2‖ ^ 2 ∂π₀ =
      ∫ x, projMap (θ : EuclideanSpace ℝ (Fin k)) x ^ 2 ∂toMeasure α := by
    have hm_sub : Measurable fun p : ℝ × ℝ ↦ ‖p.1 - p.2‖ ^ 2 :=
      ((continuous_norm.comp (continuous_fst.sub continuous_snd)).pow 2).measurable
    rw [integral_map ((measurable_projMap _).prodMk measurable_const).aemeasurable
      hm_sub.aestronglyMeasurable]
    simp
  have hm_proj : Measurable fun x ↦ projMap (θ : EuclideanSpace ℝ (Fin k)) x ^ 2 :=
    (measurable_projMap _).pow_const 2
  have hint_proj :
      Integrable (fun x ↦ projMap (θ : EuclideanSpace ℝ (Fin k)) x ^ 2) (toMeasure α) := by
    refine (integrable_norm_sq_toMeasure α).mono' hm_proj.aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), projMap_def]
    have hθ : ‖(θ : EuclideanSpace ℝ (Fin k))‖ = 1 := norm_eq_of_mem_sphere θ
    have habs : |⟪x, (θ : EuclideanSpace ℝ (Fin k))⟫| ≤ ‖x‖ := by
      simpa [hθ] using abs_real_inner_le_norm x (θ : EuclideanSpace ℝ (Fin k))
    nlinarith [abs_nonneg ⟪x, (θ : EuclideanSpace ℝ (Fin k))⟫, norm_nonneg x,
      sq_abs ⟪x, (θ : EuclideanSpace ℝ (Fin k))⟫]
  have h3 : ∫ x, projMap (θ : EuclideanSpace ℝ (Fin k)) x ^ 2 ∂toMeasure α ≤
      ∫ x, ‖x‖ ^ 2 ∂toMeasure α := by
    refine integral_mono hint_proj (integrable_norm_sq_toMeasure α) fun x ↦ ?_
    rw [projMap_def]
    have hθ : ‖(θ : EuclideanSpace ℝ (Fin k))‖ = 1 := norm_eq_of_mem_sphere θ
    have habs : |⟪x, (θ : EuclideanSpace ℝ (Fin k))⟫| ≤ ‖x‖ := by
      simpa [hθ] using abs_real_inner_le_norm x (θ : EuclideanSpace ℝ (Fin k))
    nlinarith [abs_nonneg ⟪x, (θ : EuclideanSpace ℝ (Fin k))⟫, norm_nonneg x,
      sq_abs ⟪x, (θ : EuclideanSpace ℝ (Fin k))⟫]
  linarith

/-- **Second-moment transfer inequality** controlled by the sliced 2-Wasserstein distance:
for all $\mu, \nu \in \mathcal{P}_2(\mathbb{R}^k)$,
$\kappa \int \|y\|^2 \, d\nu(y) \le 2 \int \|x\|^2 \, d\mu(x) + 4 SW_2(\mu, \nu)^2$. -/
theorem sphereConstant_mul_integral_norm_sq_le {k : ℕ} (μ ν : P2 k) :
    sphereConstant k * ∫ y, ‖y‖ ^ 2 ∂toMeasure ν ≤
      2 * ∫ x, ‖x‖ ^ 2 ∂toMeasure μ + 4 * slicedWassersteinSq μ ν := by
  have hint_lhs : Integrable
      (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
        ∫ z : ℝ, z ^ 2 ∂((projMeasure (θ : EuclideanSpace ℝ (Fin k)) ν : ProbabilityMeasure ℝ) :
          Measure ℝ)) (sphereMeasure k) := by
    have h1 := (integrable_projMap_sq_prod ν).integral_prod_left
    refine h1.congr (.of_forall fun θ ↦ ?_)
    dsimp only
    rw [toMeasure_projMeasure,
      integral_map (measurable_projMap _).aemeasurable
        (Measurable.aestronglyMeasurable (by fun_prop))]
  have hint_proj_μ : Integrable
      (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
        ∫ x, projMap (θ : EuclideanSpace ℝ (Fin k)) x ^ 2 ∂toMeasure μ) (sphereMeasure k) :=
    (integrable_projMap_sq_prod μ).integral_prod_left
  have hint_sw : Integrable
      (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
        (1 / 2 : ℝ) * dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) μ)
          (projMeasure (θ : EuclideanSpace ℝ (Fin k)) ν) ^ 2) (sphereMeasure k) := by
    have hmeas_uncurry : Measurable
        (Function.uncurry fun (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1)
          (x : EuclideanSpace ℝ (Fin k)) ↦ ⟪(θ : EuclideanSpace ℝ (Fin k)), x⟫) :=
      (continuous_inner.comp (continuous_subtype_val.prodMap continuous_id)).measurable
    have hmeas_edist : Measurable fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
        projectedWassersteinEDist 2 (fun x ↦ ⟪(θ : EuclideanSpace ℝ (Fin k)), x⟫)
          (toMeasure μ) (toMeasure ν) :=
      measurable_projectedWassersteinEDist hmeas_uncurry 2 (toMeasure μ) (toMeasure ν)
    have hmeas_dist : Measurable fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
        dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) μ)
          (projMeasure (θ : EuclideanSpace ℝ (Fin k)) ν) := by
      have heq : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
          dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) μ)
            (projMeasure (θ : EuclideanSpace ℝ (Fin k)) ν)) =
          fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
            (projectedWassersteinEDist 2 (fun x ↦ ⟪(θ : EuclideanSpace ℝ (Fin k)), x⟫)
              (toMeasure μ) (toMeasure ν)).toReal := by
        ext θ
        have hproj_eq : projMap (θ : EuclideanSpace ℝ (Fin k)) =
            fun x ↦ ⟪(θ : EuclideanSpace ℝ (Fin k)), x⟫ := by
          ext x
          rw [projMap_def, real_inner_comm]
        rw [TauCeti.WassersteinSpace.dist_def, toMeasure_projMeasure, toMeasure_projMeasure,
          projectedWassersteinEDist_def, hproj_eq]
      rw [heq]
      exact hmeas_edist.ennreal_toReal
    have hm_integrand : Measurable fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
        (1 / 2 : ℝ) * dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) μ)
          (projMeasure (θ : EuclideanSpace ℝ (Fin k)) ν) ^ 2 :=
      measurable_const.mul (hmeas_dist.pow_const 2)
    let C : ℝ := ∫ x, ‖x‖ ^ 2 ∂toMeasure μ + ∫ y, ‖y‖ ^ 2 ∂toMeasure ν
    refine (integrable_const C).mono' hm_integrand.aestronglyMeasurable (.of_forall fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have htri : dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) μ)
        (projMeasure (θ : EuclideanSpace ℝ (Fin k)) ν) ≤
        dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) μ) (projMeasure 0 μ) +
          dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) ν) (projMeasure 0 ν) := by
      calc
        dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) μ)
            (projMeasure (θ : EuclideanSpace ℝ (Fin k)) ν)
          ≤ dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) μ) (projMeasure 0 μ) +
              dist (projMeasure 0 μ) (projMeasure (θ : EuclideanSpace ℝ (Fin k)) ν) :=
            dist_triangle _ _ _
        _ = dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) μ) (projMeasure 0 μ) +
              dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) ν) (projMeasure 0 ν) := by
            rw [projMeasure_zero_eq μ ν, dist_comm (projMeasure (0 : EuclideanSpace ℝ (Fin k)) ν)]
    have h1 := dist_projMeasure_zero_sq_le θ μ
    have h2 := dist_projMeasure_zero_sq_le θ ν
    have ha : 0 ≤ dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) μ) (projMeasure 0 μ) :=
      dist_nonneg
    have hb : 0 ≤ dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) ν) (projMeasure 0 ν) :=
      dist_nonneg
    have htri_sq : dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) μ)
        (projMeasure (θ : EuclideanSpace ℝ (Fin k)) ν) ^ 2 ≤
        (dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) μ) (projMeasure 0 μ) +
          dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) ν) (projMeasure 0 ν)) ^ 2 := by
      gcongr
    dsimp [C]
    nlinarith [sq_nonneg (dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) μ) (projMeasure 0 μ) -
      dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) ν) (projMeasure 0 ν))]
  have hint_all :
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
        (∫ z : ℝ, z ^ 2 ∂((projMeasure (θ : EuclideanSpace ℝ (Fin k)) ν : ProbabilityMeasure ℝ) :
          Measure ℝ)) ∂sphereMeasure k ≤
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
        (2 * ∫ x, projMap (θ : EuclideanSpace ℝ (Fin k)) x ^ 2 ∂toMeasure μ +
          4 * ((1 / 2 : ℝ) *
            dist (projMeasure (θ : EuclideanSpace ℝ (Fin k)) μ)
              (projMeasure (θ : EuclideanSpace ℝ (Fin k)) ν) ^ 2)) ∂sphereMeasure k :=
    integral_mono hint_lhs ((hint_proj_μ.const_mul 2).add (hint_sw.const_mul 4))
      fun θ ↦ integral_projMeasure_sq_le θ μ ν
  rw [integral_add (hint_proj_μ.const_mul 2) (hint_sw.const_mul 4), integral_const_mul,
    integral_const_mul, integral_sphere_integral_projMeasure_sq ν,
    integral_integral_swap (integrable_projMap_sq_prod μ), ← slicedWassersteinSq_def]
    at hint_all
  simp_rw [integral_inner_sq_sphereMeasure] at hint_all
  rw [integral_const_mul] at hint_all
  have hκ_le : sphereConstant k * ∫ x, ‖x‖ ^ 2 ∂toMeasure μ ≤ ∫ x, ‖x‖ ^ 2 ∂toMeasure μ :=
    mul_le_of_le_one_left (integral_nonneg fun _ ↦ sq_nonneg _) (sphereConstant_le_one k)
  linarith

/-! ### Gaussian convolution second-moment identity -/

private lemma integral_sq_gaussianReal_zero (v : ℝ≥0) :
    ∫ t : ℝ, t ^ 2 ∂ProbabilityTheory.gaussianReal 0 v = (v : ℝ) := by
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simpa using hvar

private lemma integral_norm_sq_gaussianLaw {k : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    ∫ y, ‖y‖ ^ 2 ∂toMeasure (gaussianLaw k σ) = (k : ℝ) * σ ^ 2 := by
  rw [toMeasure_gaussianLaw_of_pos hσ]
  let S : Matrix (Fin k) (Fin k) ℝ := (σ ^ 2) • 1
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hint_coord (i : Fin k) :
      Integrable (fun y : EuclideanSpace ℝ (Fin k) ↦ y i ^ 2)
        (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) S) := by
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin k))) hS (i := i)
    have hreal : Integrable (fun t : ℝ ↦ t ^ 2)
        (ProbabilityTheory.gaussianReal ((0 : EuclideanSpace ℝ (Fin k)) i) (S i i).toNNReal) := by
      simpa using (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable_norm_rpow
        two_ne_zero ENNReal.ofNat_ne_top
    rw [← hmp.map_eq] at hreal
    exact (integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
      (by fun_prop)).mp hreal
  have hint_sum : ∀ s : Finset (Fin k),
      Integrable (fun y : EuclideanSpace ℝ (Fin k) ↦ ∑ i ∈ s, y i ^ 2)
        (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) S) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hint_coord a).add ih
  have heval (i : Fin k) :
      ∫ y : EuclideanSpace ℝ (Fin k), y i ^ 2
        ∂ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) S = σ ^ 2 := by
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin k))) hS (i := i)
    have hmap :
        (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) S).map
          (fun x : EuclideanSpace ℝ (Fin k) ↦ x.ofLp i) =
        ProbabilityTheory.gaussianReal
          (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin k)) i) (S i i).toNNReal :=
      hmp.map_eq
    rw [← integral_map (f := fun t : ℝ ↦ t ^ 2) (by fun_prop)
      (Measurable.aestronglyMeasurable (by fun_prop)), hmap]
    simp only [Pi.zero_apply, WithLp.ofLp_zero]
    rw [integral_sq_gaussianReal_zero, Real.coe_toNNReal _ (by
      dsimp [S]
      simp only [Matrix.one_apply_eq, mul_one]
      positivity)]
    simp [S]
  have hsum : ∀ s : Finset (Fin k),
      ∫ y : EuclideanSpace ℝ (Fin k), ∑ i ∈ s, y i ^ 2
        ∂ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) S =
      ∑ i ∈ s, σ ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hint_coord a) (hint_sum s), heval a, ih]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  change ∫ y : EuclideanSpace ℝ (Fin k), ∑ i : Fin k, y i ^ 2
    ∂ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) S = (k : ℝ) * σ ^ 2
  rw [hsum Finset.univ]
  simp

/-- **Gaussian convolution second-moment identity**: for $\sigma > 0$ and
$\mu \in \mathcal{P}_2(\mathbb{R}^k)$,
$\int \|x\|^2 \, d\mu^\sigma(x) = \int \|x\|^2 \, d\mu(x) + k \sigma^2$. -/
theorem integral_norm_sq_gaussianConv {k : ℕ} {σ : ℝ} (hσ : 0 < σ) (μ : P2 k) :
    ∫ x, ‖x‖ ^ 2 ∂toMeasure (gaussianConv σ μ) =
      ∫ x, ‖x‖ ^ 2 ∂toMeasure μ + (k : ℝ) * σ ^ 2 := by
  let γ := toMeasure (gaussianLaw k σ)
  have h_conv : ∫ x, ‖x‖ ^ 2 ∂toMeasure (gaussianConv σ μ) =
      ∫ z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k), ‖z.1 + z.2‖ ^ 2
        ∂((toMeasure μ).prod γ) := by
    rw [toMeasure_gaussianConv, Measure.conv,
      integral_map measurable_add.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  have hint1 : Integrable
      (fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦ ‖z.1‖ ^ 2)
      ((toMeasure μ).prod γ) :=
    (integrable_norm_sq_toMeasure μ).comp_fst γ
  have hint2 : Integrable
      (fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦ ‖z.2‖ ^ 2)
      ((toMeasure μ).prod γ) :=
    (integrable_norm_sq_toMeasure (gaussianLaw k σ)).comp_snd (toMeasure μ)
  have hint_cross : Integrable
      (fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦ 2 * ⟪z.1, z.2⟫)
      ((toMeasure μ).prod γ) := by
    refine (hint1.add hint2).mono' (by fun_prop) (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two, Pi.add_apply]
    have habs : |⟪z.1, z.2⟫| ≤ ‖z.1‖ * ‖z.2‖ := abs_real_inner_le_norm z.1 z.2
    nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖), norm_nonneg z.1, norm_nonneg z.2]
  have hint1_cross : Integrable
      (fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦ ‖z.1‖ ^ 2 + 2 * ⟪z.1, z.2⟫)
      ((toMeasure μ).prod γ) :=
    hint1.add hint_cross
  have h_expand :
      ∫ z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k), ‖z.1 + z.2‖ ^ 2
        ∂((toMeasure μ).prod γ) =
      ∫ z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k), ‖z.1‖ ^ 2
        ∂((toMeasure μ).prod γ) +
      ∫ z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k), 2 * ⟪z.1, z.2⟫
        ∂((toMeasure μ).prod γ) +
      ∫ z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k), ‖z.2‖ ^ 2
        ∂((toMeasure μ).prod γ) := by
    simp_rw [norm_add_sq_real]
    rw [integral_add hint1_cross hint2, integral_add hint1 hint_cross]
  have h_term1 :
      ∫ z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k), ‖z.1‖ ^ 2
        ∂((toMeasure μ).prod γ) = ∫ x, ‖x‖ ^ 2 ∂toMeasure μ := by
    rw [integral_prod _ hint1]
    simp [integral_const, probReal_univ]
  have h_term2 :
      ∫ z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k), ‖z.2‖ ^ 2
        ∂((toMeasure μ).prod γ) = (k : ℝ) * σ ^ 2 := by
    rw [integral_prod _ hint2]
    dsimp [γ]
    simp [integral_const, probReal_univ, integral_norm_sq_gaussianLaw hσ]
  have h_term_cross :
      ∫ z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k), 2 * ⟪z.1, z.2⟫
        ∂((toMeasure μ).prod γ) = 0 := by
    rw [integral_prod _ hint_cross]
    have hinner_zero (x : EuclideanSpace ℝ (Fin k)) : ∫ y, 2 * ⟪x, y⟫ ∂γ = 0 := by
      rw [integral_const_mul]
      dsimp [γ]
      rw [toMeasure_gaussianLaw_of_pos hσ]
      let νG := ProbabilityTheory.multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin k)) ((σ ^ 2) • 1)
      have hlin : ∫ y, ⟪x, y⟫ ∂νG = ⟪x, ∫ y, y ∂νG⟫ := by
        simpa [innerSL_apply_apply] using
          (innerSL ℝ x).integral_comp_comm (IsGaussian.integrable_fun_id (μ := νG))
      rw [hlin, integral_id_multivariateGaussian, inner_zero_right, mul_zero]
    simp_rw [hinner_zero, integral_zero]
  rw [h_conv, h_expand, h_term1, h_term2, h_term_cross, add_zero]

end Papers.arxiv_2209_15028
