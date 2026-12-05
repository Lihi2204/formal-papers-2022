module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikshapathi Gouda, Italo Atzeni, Antti
   Tölli, "Pilot-Aided Distributed Multi-Group Multicast Precoding Design for Cell-Free Massive
   MIMO", arXiv:2211.07172 (v1), https://arxiv.org/abs/2211.07172. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2211_07172.Defs
public import Papers.arxiv_2211_07172.RealCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Problem Formulation, MMSE Combiners, KKT Precoders, and Dual Subgradient Updates

Formalizes the downlink received signal and probabilistic MSE derivation, the epigraph reformulation
of sum-group MSE minimization, separate convexity and joint non-convexity, closed-form MMSE
combiners and the MMSE-SINR identity, KKT-optimal multicast precoders, and dual subgradient updates.

## Source correspondence
Section II (`eq:y_k`), Section III-A (`eq:probForHi`–`eq:bsbf`), Section III-B
(`eq:EqvprobForHi`–`eq:bsbf_mse`, `L436`), and Appendix A (`eq:nuCon`–`eq:lambdab`).

## Formalization Notes
None in this module; see `README.md#formalization-notes` for downstream sections.
-/

public section

namespace Papers.arxiv_2211_07172

open MeasureTheory
open scoped BigOperators ComplexOrder InnerProductSpace Matrix

private lemma toEuclideanLin_ofLp_pf {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) : (A.toEuclideanLin x).ofLp = A *ᵥ x.ofLp := rfl
private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℂ ι) : (1 : Matrix ι ι ℂ).toEuclideanLin x = x := by
  ext i; rw [congrFun (toEuclideanLin_ofLp_pf (1 : Matrix ι ι ℂ) x) i, Matrix.one_mulVec]
private lemma toEuclideanLin_mul_apply {l m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix l m ℂ) (B : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    A.toEuclideanLin (B.toEuclideanLin x) = (A * B).toEuclideanLin x := by
  ext i; have hB : B.toEuclideanLin x = WithLp.toLp 2 (B *ᵥ x.ofLp) := rfl
  rw [congrFun (toEuclideanLin_ofLp_pf A _) i, hB,
    congrFun (toEuclideanLin_ofLp_pf (A * B) x) i, Matrix.mulVec_mulVec]
private lemma toEuclideanLin_smul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (A : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    (c • A).toEuclideanLin x = c • A.toEuclideanLin x := by
  ext i; simp only [PiLp.smul_apply]; rw [congrFun (toEuclideanLin_ofLp_pf (c • A) x) i,
    Matrix.smul_mulVec, Pi.smul_apply, congrFun (toEuclideanLin_ofLp_pf A x) i]
private lemma toEuclideanLin_inv_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Q.PosDef) (a : EuclideanSpace ℂ ι) :
    Q.toEuclideanLin (Q⁻¹.toEuclideanLin a) = a := by
  rw [toEuclideanLin_mul_apply,
    Matrix.mul_nonsing_inv Q (hQ.posSemidef.posDef_iff_det_ne_zero.mp hQ).isUnit,
    toEuclideanLin_one_apply]
private lemma posSemidef_sum {ι κ : Type*} (s : Finset κ) (M : κ → Matrix ι ι ℂ)
    (hM : ∀ i ∈ s, (M i).PosSemidef) : (∑ i ∈ s, M i).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hM a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hM i (Finset.mem_insert_of_mem hi))
private lemma posSemidef_real_smul {ι : Type*} [Finite ι] {r : ℝ} (hr : 0 ≤ r)
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) : ((r : ℂ) • M).PosSemidef := by
  cases nonempty_fintype ι; rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨by ext i j; simp [Matrix.conjTranspose_apply, hM.1.apply], fun x ↦ ?_⟩
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg (Complex.zero_le_real.mpr hr) (hM.2 x)
private lemma isHermitian_sum {ι κ : Type*} (s : Finset κ) (M : κ → Matrix ι ι ℂ)
    (hM : ∀ i ∈ s, (M i).IsHermitian) : (∑ i ∈ s, M i).IsHermitian := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.isHermitian_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hM a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hM i (Finset.mem_insert_of_mem hi))
private lemma isHermitian_real_smul {ι : Type*} (r : ℝ) {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) : ((r : ℂ) • M).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, hM.apply]
private lemma strictGlobalMin_of_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℂ ι → ℝ} {Q : Matrix ι ι ℂ} (hQ : Q.PosDef)
    {a u₀ : EuclideanSpace ℂ ι} {c : ℝ} (hstat : Q.toEuclideanLin u₀ = a)
    (hf : ∀ u, f u = (⟪u, Q.toEuclideanLin u⟫_ℂ).re - 2 * (⟪a, u⟫_ℂ).re + c) :
    HasRealGrad f 0 u₀ ∧ (∀ u, f u₀ ≤ f u) ∧ ∀ u, u ≠ u₀ → f u₀ < f u := by
  have hg := (hasRealGrad_hermitianQuadratic hQ.isHermitian a c u₀).congr hf
  rw [hstat, sub_self, smul_zero] at hg
  have hlt : ∀ u, u ≠ u₀ → f u₀ < f u := fun u hu ↦ by
    rw [hf u₀, hf u]; exact isStrictGlobalMin_hermitianQuadratic hQ a u₀ c hstat u hu
  exact ⟨hg, fun u ↦ if hu : u = u₀ then hu ▸ le_rfl else (hlt u hu).le, hlt⟩
private lemma norm_sq_convex_comb {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (x y : F) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le (a • x) (b • y)).trans_eq
    (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])) 2
  have hd : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 = a * b * (‖x‖ - ‖y‖) ^ 2 := by
    linear_combination (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) * hab.symm
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
private lemma sum_norm_sq_convex_comb {κ : Type*} [Fintype κ] (x y : κ → ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∑ g, ‖a • x g + b • y g‖ ^ 2 ≤ a * (∑ g, ‖x g‖ ^ 2) + b * ∑ g, ‖y g‖ ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun g _ ↦ norm_sq_convex_comb _ _ ha hb hab
private lemma sum_update_sub {κ α : Type*} [DecidableEq κ] [Fintype κ] (f : κ → α → ℝ)
    (W : κ → α) (g : κ) (u z : α) :
    (∑ g', f g' (Function.update W g u g')) - ∑ g', f g' (Function.update W g z g') =
      f g u - f g z := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single g (fun g' _ hg' ↦ by
    simp [Function.update_of_ne hg']) (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp
private lemma norm_eq_re_of_im_zero {z : ℂ} (him : z.im = 0) (hre : 0 ≤ z.re) : ‖z‖ = z.re := by
  have hz := Complex.ext (Complex.ofReal_re z.re).symm (him.trans (Complex.ofReal_im _).symm)
  rw [congrArg norm hz, Complex.norm_real, Real.norm_of_nonneg hre]
private lemma integrable_sum_pf {Ω κ : Type*} [MeasureSpace Ω] (s : Finset κ)
    (f : κ → Ω → ℂ) (hf : ∀ i ∈ s, Integrable (f i)) : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω by
      ext ω; simp [Finset.sum_insert ha]]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma integral_sum_pf {Ω κ : Type*} [MeasureSpace Ω] (s : Finset κ)
    (f : κ → Ω → ℂ) (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ ω, ∑ i ∈ s, f i ω) = ∑ i ∈ s, ∫ ω, f i ω := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω from
      funext fun _ ↦ Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_pf s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
private lemma integral_bilinear_sum {Ω κ : Type*} [MeasureSpace Ω] [Fintype κ]
    (a : κ → ℂ) (X : κ → Ω → ℂ) (hXX : ∀ i j, Integrable (fun ω ↦ star (X i ω) * X j ω)) :
    Integrable (fun ω ↦ star (∑ i, a i * X i ω) * ∑ j, a j * X j ω) ∧
      (∫ ω, star (∑ i, a i * X i ω) * ∑ j, a j * X j ω) =
        ∑ i, ∑ j, (star (a i) * a j) * ∫ ω, star (X i ω) * X j ω := by
  have heq : (fun ω ↦ star (∑ i, a i * X i ω) * ∑ j, a j * X j ω) =
      fun ω ↦ ∑ i, ∑ j, (star (a i) * a j) * (star (X i ω) * X j ω) := by
    funext ω; simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint : ∀ i, Integrable (fun ω ↦ ∑ j, (star (a i) * a j) * (star (X i ω) * X j ω)) :=
    fun i ↦ integrable_sum_pf _ _ fun j _ ↦ (hXX i j).const_mul _
  rw [heq]; refine ⟨integrable_sum_pf _ _ fun i _ ↦ hint i, ?_⟩
  rw [integral_sum_pf _ _ fun i _ ↦ hint i]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_sum_pf _ _ fun j _ ↦ (hXX i j).const_mul _]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

section ProbabilisticMse
variable {B K G M N : ℕ} (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
/-- Downlink signal received at UE `k`, summing precoded multicast streams and receiver noise. -/
noncomputable def receivedSignal (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (d : Fin G → ℂ)
    (z : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) : EuclideanSpace ℂ (Fin N) :=
  (∑ g : Fin G, d g • effDownlinkChannel H w k g) + z k
/-- Definitional unfolding of `receivedSignal`. -/
theorem receivedSignal_def (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (d : Fin G → ℂ)
    (z : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    receivedSignal H w d z k = (∑ g : Fin G, d g • effDownlinkChannel H w k g) + z k := by rfl
end ProbabilisticMse

/-- Probabilistic derivation of `mse`: under orthogonal unit-energy symbols `d`, uncorrelated
noise `z`, and AWGN covariance `σSq • I_N`, `𝔼[|⟪v_k, y_k⟫ - d_{g_k}|²] = mse`. -/
theorem integral_norm_sq_combiner_sub_symbol_eq_mse {B K G M N : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ) (groupOf : Fin K → Fin G) (σSq : ℝ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (k : Fin K) (d : Fin G → Ω → ℂ) (z : Ω → Fin K → EuclideanSpace ℂ (Fin N))
    (hd_int : ∀ g₁ g₂, Integrable (fun ω ↦ star (d g₁ ω) * d g₂ ω))
    (hdz_int : ∀ g n, Integrable (fun ω ↦ star (d g ω) * z ω k n))
    (hzz_int : ∀ n₁ n₂, Integrable (fun ω ↦ star (z ω k n₁) * z ω k n₂))
    (hd_cov : ∀ g₁ g₂, ∫ ω, star (d g₁ ω) * d g₂ ω = if g₁ = g₂ then 1 else 0)
    (hdz_cov : ∀ g n, ∫ ω, star (d g ω) * z ω k n = 0)
    (hzz_cov : ∀ n₁ n₂, ∫ ω, star (z ω k n₁) * z ω k n₂ = if n₁ = n₂ then (σSq : ℂ) else 0) :
    ∫ ω, ‖⟪v k, receivedSignal H w (fun g ↦ d g ω) (z ω) k⟫_ℂ - d (groupOf k) ω‖ ^ 2 =
      mse H groupOf σSq w v k := by
  let c : Fin G → ℂ := fun g ↦ ⟪v k, effDownlinkChannel H w k g⟫_ℂ
  let α : Fin G → ℂ := fun g ↦ c g - if g = groupOf k then 1 else 0
  let γ : Fin G ⊕ Fin N → ℂ := Sum.elim α (fun n ↦ star (v k n))
  let X : Fin G ⊕ Fin N → Ω → ℂ := Sum.elim d (fun n ω ↦ z ω k n)
  have hzd : ∀ n g, (fun ω ↦ star (z ω k n) * d g ω) =
      fun ω ↦ Complex.conjCLE (star (d g ω) * z ω k n) := fun n g ↦ funext fun ω ↦ by
    change star (z ω k n) * d g ω = star (star (d g ω) * z ω k n); rw [star_mul, star_star]
  have hXX_int : ∀ i j, Integrable (fun ω ↦ star (X i ω) * X j ω) := by
    rintro (g₁ | n₁) (g₂ | n₂); exacts [hd_int g₁ g₂, hdz_int g₁ n₂,
      by change Integrable (fun ω ↦ star (z ω k n₁) * d g₂ ω); rw [hzd n₁ g₂]
         exact Complex.conjCLE.toContinuousLinearMap.integrable_comp (hdz_int g₂ n₁),
      hzz_int n₁ n₂]
  have hzd_cov : ∀ n g, ∫ ω, star (z ω k n) * d g ω = 0 := fun n g ↦ by
    rw [hzd n g, Complex.conjCLE.integral_comp_comm _, hdz_cov g n, map_zero]
  have hnorm_sq : ∀ z₀ : ℂ, ‖z₀‖ ^ 2 = (star z₀ * z₀).re := fun z₀ ↦ by
    have h := Complex.mul_conj z₀; rw [mul_comm, Complex.normSq_eq_norm_sq] at h
    exact (congrArg Complex.re h).symm.trans (Complex.ofReal_re _)
  have herr : ∀ ω, ⟪v k, receivedSignal H w (fun g ↦ d g ω) (z ω) k⟫_ℂ - d (groupOf k) ω =
      ∑ i : Fin G ⊕ Fin N, γ i * X i ω := fun ω ↦ by
    rw [receivedSignal_def, inner_add_right, inner_sum, Fintype.sum_sum_type]
    have hsum : (∑ g : Fin G, ⟪v k, d g ω • effDownlinkChannel H w k g⟫_ℂ) - d (groupOf k) ω =
        ∑ g : Fin G, α g * d g ω := by
      simp only [inner_smul_right, α, c, sub_mul, Finset.sum_sub_distrib]; congr 1
      · exact Finset.sum_congr rfl fun g _ ↦ mul_comm _ _
      · rw [Finset.sum_eq_single (groupOf k) (fun g _ hg ↦ by simp [hg])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    have hz : ⟪v k, z ω k⟫_ℂ = ∑ n : Fin N, star (v k n) * z ω k n := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, mul_comm]
    change _ = (∑ g : Fin G, α g * d g ω) + ∑ n : Fin N, star (v k n) * z ω k n
    rw [hz]; linear_combination hsum
  obtain ⟨hInt, hEval⟩ := integral_bilinear_sum γ X hXX_int
  rw [show (fun ω ↦ ‖⟪v k, receivedSignal H w (fun g ↦ d g ω) (z ω) k⟫_ℂ -
      d (groupOf k) ω‖ ^ 2) = fun ω ↦
      Complex.reCLM (star (∑ i, γ i * X i ω) * ∑ j, γ j * X j ω) from
    funext fun ω ↦ by rw [herr ω, hnorm_sq]; rfl, Complex.reCLM.integral_comp_comm hInt, hEval]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, γ, X, hd_cov, hdz_cov, hzd_cov,
    hzz_cov, star_star, mul_ite, mul_one, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, map_add, map_sum Complex.reCLM]
  have hα_re : (∑ g : Fin G, Complex.reCLM (star (α g) * α g)) =
      (∑ g : Fin G, ‖c g‖ ^ 2) - 2 * (c (groupOf k)).re + 1 := by
    simp only [Complex.reCLM_apply, fun g ↦ (hnorm_sq (α g)).symm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (groupOf k))]
    have hgk : ‖α (groupOf k)‖ ^ 2 = ‖c (groupOf k)‖ ^ 2 - 2 * (c (groupOf k)).re + 1 := by
      rw [show α (groupOf k) = c (groupOf k) - 1 by simp [α], hnorm_sq, hnorm_sq]
      simp [Complex.sub_re, sub_mul, mul_sub]; ring
    have herase : ∑ g ∈ Finset.univ.erase (groupOf k), ‖α g‖ ^ 2 =
        ∑ g ∈ Finset.univ.erase (groupOf k), ‖c g‖ ^ 2 :=
      Finset.sum_congr rfl fun g hg ↦ by simp [α, Finset.ne_of_mem_erase hg]
    linarith [(Finset.add_sum_erase Finset.univ (fun g ↦ ‖c g‖ ^ 2)
      (Finset.mem_univ (groupOf k))).symm]
  have hv_re : (∑ n : Fin N, Complex.reCLM ((v k n * star (v k n)) * (σSq : ℂ))) =
      σSq * ‖v k‖ ^ 2 := by
    have ht : ∀ n, Complex.reCLM ((v k n * star (v k n)) * (σSq : ℂ)) = σSq * ‖v k n‖ ^ 2 :=
      fun n ↦ by change ((v k n * star (v k n)) * (σSq : ℂ)).re = _; rw [mul_comm (v k n),
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← hnorm_sq,
        mul_comm]
    simp only [ht, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
  rw [hα_re, hv_re, mse_def]; dsimp [c]; ring

section Epigraph
variable {B K G M N : ℕ} (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ) (groupOf : Fin K → Fin G)
/-- Epigraph bound: if every UE's MSE is at most `t (groupOf k)`, `sumGroupMse ≤ ∑ g, t g`. -/
theorem sumGroupMse_le_sum_epigraph (σSq : ℝ) (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (hG : ∀ g : Fin G, (groupMembers groupOf g).Nonempty)
    (t : Fin G → ℝ) (ht : ∀ k : Fin K, mse H groupOf σSq w v k ≤ t (groupOf k)) :
    sumGroupMse H groupOf σSq w v ≤ ∑ g : Fin G, t g := by
  rw [sumGroupMse_of_nonempty H groupOf σSq w v hG]
  exact Finset.sum_le_sum fun g _ ↦ Finset.sup'_le (hG g) _ fun k hk ↦
    (mem_groupMembers groupOf g k).mp hk ▸ ht k
/-- Exact epigraph attainment: `t* g = max_{k ∈ K_g} MSE_k` achieves `∑ g, t* g = sumGroupMse`. -/
theorem sumGroupMse_eq_sum_epigraph_opt (σSq : ℝ) (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (hG : ∀ g : Fin G, (groupMembers groupOf g).Nonempty) :
    let tStar : Fin G → ℝ := fun g ↦ (groupMembers groupOf g).sup' (hG g) (mse H groupOf σSq w v)
    (∀ k : Fin K, mse H groupOf σSq w v k ≤ tStar (groupOf k)) ∧
      ∑ g : Fin G, tStar g = sumGroupMse H groupOf σSq w v :=
  ⟨fun k ↦ Finset.le_sup' (f := mse H groupOf σSq w v)
    ((mem_groupMembers groupOf (groupOf k) k).mpr rfl),
    (sumGroupMse_of_nonempty H groupOf σSq w v hG).symm⟩
/-- For fixed precoders `w` and `0 ≤ σSq`, `mse` is convex in UE `k`'s combiner `u`. -/
theorem convexOn_mse_combiner {σSq : ℝ} (hσ : 0 ≤ σSq)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (k : Fin K) :
    ConvexOn ℝ Set.univ (fun u ↦ mse H groupOf σSq w (Function.update v k u) k) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [mse_def, Function.update_self, smul_eq_mul, inner_add_left, inner_smul_left_eq_smul]
  have h1 := sum_norm_sq_convex_comb (fun g ↦ ⟪x, effDownlinkChannel H w k g⟫_ℂ)
    (fun g ↦ ⟪y, effDownlinkChannel H w k g⟫_ℂ) ha hb hab
  have h2 : (a • ⟪x, effDownlinkChannel H w k (groupOf k)⟫_ℂ +
      b • ⟪y, effDownlinkChannel H w k (groupOf k)⟫_ℂ).re =
      a * (⟪x, effDownlinkChannel H w k (groupOf k)⟫_ℂ).re +
        b * (⟪y, effDownlinkChannel H w k (groupOf k)⟫_ℂ).re := by
    simp [Complex.real_smul, Complex.mul_re]
  linarith [mul_le_mul_of_nonneg_left (norm_sq_convex_comb x y ha hb hab) hσ]
/-- For fixed combiners `v`, `mse` is convex in the aggregated precoders `W`. -/
theorem convexOn_mse_precoder (σSq : ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    ConvexOn ℝ Set.univ (fun W : Fin G → EuclideanSpace ℂ (Fin M × Fin B) ↦
      mse H groupOf σSq (splitPrecoder W) v k) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
  simp only [mse_eq_agg_precoder, aggPrecoder_splitPrecoder, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, inner_add_right, inner_smul_right_eq_smul]
  have h1 := sum_norm_sq_convex_comb (fun g ↦ ⟪aggEffUplinkChannel H v k, X g⟫_ℂ)
    (fun g ↦ ⟪aggEffUplinkChannel H v k, Y g⟫_ℂ) ha hb hab
  have h2 : (a • ⟪aggEffUplinkChannel H v k, X (groupOf k)⟫_ℂ +
      b • ⟪aggEffUplinkChannel H v k, Y (groupOf k)⟫_ℂ).re =
      a * (⟪aggEffUplinkChannel H v k, X (groupOf k)⟫_ℂ).re +
        b * (⟪aggEffUplinkChannel H v k, Y (groupOf k)⟫_ℂ).re := by
    simp [Complex.real_smul, Complex.mul_re]
  have hconst : (a + b) * (σSq * ‖v k‖ ^ 2 + 1) = σSq * ‖v k‖ ^ 2 + 1 := by rw [hab, one_mul]
  linarith
/-- For fixed precoders `w` and `0 ≤ σSq`, `sumGroupMse` is convex in the combiners `v`. -/
theorem convexOn_sumGroupMse_combiner {σSq : ℝ} (hσ : 0 ≤ σSq)
    (hG : ∀ g : Fin G, (groupMembers groupOf g).Nonempty)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) :
    ConvexOn ℝ Set.univ (fun v : Fin K → EuclideanSpace ℂ (Fin N) ↦
      sumGroupMse H groupOf σSq w v) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [sumGroupMse_of_nonempty H groupOf σSq w _ hG, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ ↦ Finset.sup'_le (hG g) _ fun k hk ↦ ?_
  have hc := (convexOn_mse_combiner H groupOf hσ w x k).2 (Set.mem_univ (x k))
    (Set.mem_univ (y k)) ha hb hab
  have h1 : mse H groupOf σSq w (a • x + b • y) k ≤
      a * mse H groupOf σSq w x k + b * mse H groupOf σSq w y k := by
    simpa only [mse_def, Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hc
  exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left (Finset.le_sup' _ hk) ha)
    (mul_le_mul_of_nonneg_left (Finset.le_sup' _ hk) hb))
/-- For fixed combiners `v`, `sumGroupMse` is convex in the aggregated precoders `W`. -/
theorem convexOn_sumGroupMse_precoder (σSq : ℝ)
    (hG : ∀ g : Fin G, (groupMembers groupOf g).Nonempty)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) :
    ConvexOn ℝ Set.univ (fun W : Fin G → EuclideanSpace ℂ (Fin M × Fin B) ↦
      sumGroupMse H groupOf σSq (splitPrecoder W) v) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
  simp only [sumGroupMse_of_nonempty H groupOf σSq _ v hG, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ ↦ Finset.sup'_le (hG g) _ fun k hk ↦
    ((convexOn_mse_precoder H groupOf σSq v k).2 (Set.mem_univ X) (Set.mem_univ Y)
      ha hb hab).trans (add_le_add (mul_le_mul_of_nonneg_left (Finset.le_sup' _ hk) ha)
        (mul_le_mul_of_nonneg_left (Finset.le_sup' _ hk) hb))
/-- For `0 ≤ σSq` and `0 ≤ ω`, `weightedSumMse` is convex in the combiners `v`. -/
theorem convexOn_weightedSumMse_combiner {σSq : ℝ} (hσ : 0 ≤ σSq) {ω : Fin K → ℝ}
    (hω : ∀ k, 0 ≤ ω k) (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) :
    ConvexOn ℝ Set.univ (fun v : Fin K → EuclideanSpace ℂ (Fin N) ↦
      weightedSumMse H groupOf σSq ω w v) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [weightedSumMse_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hc := (convexOn_mse_combiner H groupOf hσ w x k).2 (Set.mem_univ (x k))
    (Set.mem_univ (y k)) ha hb hab
  have h1 : mse H groupOf σSq w (a • x + b • y) k ≤
      a * mse H groupOf σSq w x k + b * mse H groupOf σSq w y k := by
    simpa only [mse_def, Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hc
  exact (mul_le_mul_of_nonneg_left h1 (hω k)).trans_eq (by ring)
/-- For `0 ≤ ω`, `weightedSumMse` is convex in the aggregated precoders `W`. -/
theorem convexOn_weightedSumMse_precoder (σSq : ℝ) {ω : Fin K → ℝ} (hω : ∀ k, 0 ≤ ω k)
    (v : Fin K → EuclideanSpace ℂ (Fin N)) :
    ConvexOn ℝ Set.univ (fun W : Fin G → EuclideanSpace ℂ (Fin M × Fin B) ↦
      weightedSumMse H groupOf σSq ω (splitPrecoder W) v) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
  simp only [weightedSumMse_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hc := (convexOn_mse_precoder H groupOf σSq v k).2 (Set.mem_univ X) (Set.mem_univ Y)
    ha hb hab
  exact (mul_le_mul_of_nonneg_left hc (hω k)).trans_eq (by ring)
end Epigraph

/-- Concrete witness (`B = K = G = M = N = 1`) showing `mse` is not jointly convex in `(w, v)`. -/
theorem not_convexOn_mse_joint :
    ¬ ConvexOn ℝ Set.univ (fun p : EuclideanSpace ℂ (Fin 1) × EuclideanSpace ℂ (Fin 1) ↦
      mse (fun _ _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ : Fin 1 ↦ (0 : Fin 1)) 0
        (fun _ _ : Fin 1 ↦ p.1) (fun _ : Fin 1 ↦ p.2) (0 : Fin 1)) := by
  intro hconv; let H₁ : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ _ ↦ 1
  let grp₁ : Fin 1 → Fin 1 := fun _ ↦ 0
  let e : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
  have hmid := hconv.2 (Set.mem_univ (e, e)) (Set.mem_univ (-e, -e))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hp : (1 / 2 : ℝ) • (e, e) + (1 / 2 : ℝ) • (-e, -e) = (0, 0) := by ext i <;> simp
  have heff : ∀ x : EuclideanSpace ℂ (Fin 1),
      effDownlinkChannel H₁ (fun _ _ : Fin 1 ↦ x) 0 (0 : Fin 1) = x := fun x ↦ by
    rw [effDownlinkChannel_eq_sum, Fin.sum_univ_one]; dsimp [H₁]
    rw [Matrix.conjTranspose_one, toEuclideanLin_one_apply]
  have hn : ‖e‖ = 1 := by
    nlinarith [norm_nonneg e, show ‖e‖ ^ 2 = 1 by simp [e, EuclideanSpace.norm_sq_eq]]
  have hpm : ∀ s : EuclideanSpace ℂ (Fin 1), ‖s‖ = 1 →
      mse H₁ grp₁ 0 (fun _ _ ↦ s) (fun _ ↦ s) 0 = 0 := fun s hs ↦ by
    rw [mse_def, Fin.sum_univ_one]; simp [grp₁, heff, hs]; norm_num
  have h0 : mse H₁ grp₁ 0 (fun _ _ ↦ 0) (fun _ ↦ 0) 0 = 1 := by
    rw [mse_def, Fin.sum_univ_one]; simp [grp₁, heff]
  rw [hp] at hmid; dsimp only at hmid; change mse H₁ grp₁ 0 _ _ 0 ≤ _ at hmid
  rw [h0, hpm e hn, hpm (-e) (by rw [norm_neg, hn])] at hmid; norm_num at hmid

section CombinerCov
variable {B K G M N : ℕ} (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
  (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
/-- Downlink received covariance matrix `(∑_{g ∈ G} H_kᴴ w_g w_gᴴ H_k) + σSq I_N` at UE `k`. -/
noncomputable def combinerCovMatrix (σSq : ℝ) (k : Fin K) : Matrix (Fin N) (Fin N) ℂ :=
  (∑ g : Fin G, outerProd (effDownlinkChannel H w k g)) + (σSq : ℂ) • 1
/-- Definitional unfolding of `combinerCovMatrix`. -/
theorem combinerCovMatrix_def (σSq : ℝ) (k : Fin K) : combinerCovMatrix H w σSq k =
    (∑ g : Fin G, outerProd (effDownlinkChannel H w k g)) + (σSq : ℂ) • 1 := by rfl
/-- The combiner covariance matrix is Hermitian for every real `σSq`. -/
theorem combinerCovMatrix_isHermitian (σSq : ℝ) (k : Fin K) :
    (combinerCovMatrix H w σSq k).IsHermitian := by
  rw [combinerCovMatrix_def]; exact (isHermitian_sum Finset.univ _ fun g _ ↦
    outerProd_isHermitian _).add (isHermitian_real_smul σSq Matrix.isHermitian_one)
/-- For `0 < σSq`, `combinerCovMatrix H w σSq k` is strictly positive definite. -/
theorem combinerCovMatrix_posDef {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) :
    (combinerCovMatrix H w σSq k).PosDef := by
  rw [combinerCovMatrix_def, show ((σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) =
    Matrix.diagonal fun _ ↦ (σSq : ℂ) by ext i j; by_cases h : i = j <;> simp [h]]
  exact (Matrix.PosDef.diagonal fun _ ↦ Complex.zero_lt_real.mpr hσ).posSemidef_add
    (posSemidef_sum Finset.univ _ fun _ _ ↦ outerProd_posSemidef _)
private lemma inner_combinerCovMatrix_eq (σSq : ℝ) (k : Fin K) (u : EuclideanSpace ℂ (Fin N)) :
    ⟪u, (combinerCovMatrix H w σSq k).toEuclideanLin u⟫_ℂ =
      (((∑ g : Fin G, ‖⟪u, effDownlinkChannel H w k g⟫_ℂ‖ ^ 2) + σSq * ‖u‖ ^ 2 : ℝ) : ℂ) := by
  rw [combinerCovMatrix_def, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply,
    inner_add_right, inner_sum, toEuclideanLin_smul_apply, toEuclideanLin_one_apply,
    inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp only [inner_outerProd_toEuclideanLin, norm_inner_symm]; push_cast; rfl
end CombinerCov

section MmseCombiner
variable {B K G M N : ℕ} (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ) (groupOf : Fin K → Fin G)
/-- Closed-form optimal MMSE combiner `v_k = (∑_g H_kᴴ w_g w_gᴴ H_k + σSq I_N)⁻¹ H_kᴴ w_{g_k}`. -/
noncomputable def mmseCombiner (σSq : ℝ) (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (k : Fin K) : EuclideanSpace ℂ (Fin N) :=
  (combinerCovMatrix H w σSq k)⁻¹.toEuclideanLin (effDownlinkChannel H w k (groupOf k))
/-- Definitional unfolding of `mmseCombiner`. -/
theorem mmseCombiner_def (σSq : ℝ) (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (k : Fin K) :
    mmseCombiner H groupOf σSq w k = (combinerCovMatrix H w σSq k)⁻¹.toEuclideanLin
      (effDownlinkChannel H w k (groupOf k)) := by rfl
private lemma combinerCovMatrix_mmseCombiner {σSq : ℝ} (hσ : 0 < σSq)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (k : Fin K) :
    (combinerCovMatrix H w σSq k).toEuclideanLin (mmseCombiner H groupOf σSq w k) =
      effDownlinkChannel H w k (groupOf k) := by
  rw [mmseCombiner_def]; exact toEuclideanLin_inv_cancel (combinerCovMatrix_posDef H w hσ k) _
/-- Hermitian quadratic-form representation of `mse` with respect to the combiner `v k`. -/
theorem mse_eq_combiner_quadForm (σSq : ℝ) (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) : mse H groupOf σSq w v k =
      (⟪v k, (combinerCovMatrix H w σSq k).toEuclideanLin (v k)⟫_ℂ).re -
        2 * (⟪effDownlinkChannel H w k (groupOf k), v k⟫_ℂ).re + 1 := by
  rw [mse_def, inner_combinerCovMatrix_eq, Complex.ofReal_re, ← inner_conj_symm (v k),
    Complex.conj_re]; ring
/-- Exact real Euclidean gradient of `mse` with respect to UE `k`'s combiner `u`. -/
theorem hasRealGrad_mse_combiner (σSq : ℝ) (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) (u : EuclideanSpace ℂ (Fin N)) :
    HasRealGrad (fun y ↦ mse H groupOf σSq w (Function.update v k y) k)
      ((2 : ℝ) • ((combinerCovMatrix H w σSq k).toEuclideanLin u -
        effDownlinkChannel H w k (groupOf k))) u :=
  (hasRealGrad_hermitianQuadratic (combinerCovMatrix_isHermitian H w σSq k)
    (effDownlinkChannel H w k (groupOf k)) 1 u).congr fun y ↦ by
    simpa using mse_eq_combiner_quadForm H groupOf σSq w (Function.update v k y) k
/-- Exact real Euclidean gradient of `combinerLagrangian` in UE `k`'s combiner `u`. -/
theorem hasRealGrad_combinerLagrangian (σSq : ℝ) (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (t : Fin G → ℝ) (μ : Fin K → ℝ) (k : Fin K)
    (u : EuclideanSpace ℂ (Fin N)) :
    HasRealGrad (fun y ↦ combinerLagrangian H groupOf σSq w (Function.update v k y) t μ)
      ((2 * μ k : ℝ) • ((combinerCovMatrix H w σSq k).toEuclideanLin u -
        effDownlinkChannel H w k (groupOf k))) u := by
  let f := fun y ↦ combinerLagrangian H groupOf σSq w (Function.update v k y) t μ
  have h1 := ((hasRealGrad_mse_combiner H groupOf σSq w v k u).const_smul (μ k)).add
    (hasRealGrad_const (f 0 - μ k * mse H groupOf σSq w (Function.update v k 0) k) u)
  rw [smul_smul, mul_comm (μ k) 2, add_zero] at h1; refine h1.congr fun y ↦ sub_eq_iff_eq_add.mp ?_
  dsimp only [f]; rw [combinerLagrangian_def, combinerLagrangian_def]
  have hmse : ∀ z j, mse H groupOf σSq w (Function.update v k z) j =
      mse H groupOf σSq w (Function.update v j (Function.update v k z j)) j := fun _ _ ↦ by
    rw [mse_def, mse_def, Function.update_self]
  have hsub := sum_update_sub
    (fun j x ↦ μ j * (mse H groupOf σSq w (Function.update v j x) j - t (groupOf j))) v k y 0
  simp only [← hmse] at hsub; linarith
/-- Stationarity of `mmseCombiner` for `mse`, `combinerLagrangian`, and `weightedSumMse`. -/
theorem mmseCombiner_grad_eq_zero {σSq : ℝ} (hσ : 0 < σSq)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (t : Fin G → ℝ) (μ ω : Fin K → ℝ) (k : Fin K) : let u₀ := mmseCombiner H groupOf σSq w k
    HasRealGrad (fun y ↦ mse H groupOf σSq w (Function.update v k y) k) 0 u₀ ∧
      HasRealGrad (fun y ↦ combinerLagrangian H groupOf σSq w (Function.update v k y) t μ) 0 u₀ ∧
      HasRealGrad (fun y ↦ weightedSumMse H groupOf σSq ω w (Function.update v k y)) 0 u₀ := by
  let u₀ := mmseCombiner H groupOf σSq w k
  have h1 := hasRealGrad_mse_combiner H groupOf σSq w v k u₀
  have h2 := hasRealGrad_combinerLagrangian H groupOf σSq w v t μ k u₀
  rw [combinerCovMatrix_mmseCombiner H groupOf hσ w k, sub_self, smul_zero] at h1 h2
  have h3 := (h1.const_smul (ω k)).add
    (hasRealGrad_const (∑ j ∈ Finset.univ.erase k, ω j * mse H groupOf σSq w v j) u₀)
  rw [smul_zero, add_zero] at h3; refine ⟨h1, h2, h3.congr fun y ↦ ?_⟩
  rw [weightedSumMse_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [mse_def, mse_def, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
/-- For `0 < σSq`, `mmseCombiner` is the unique strict global minimizer of `mse` in `v_k`. -/
theorem mmseCombiner_isStrictGlobalMin_mse {σSq : ℝ} (hσ : 0 < σSq)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (k : Fin K) : let u₀ := mmseCombiner H groupOf σSq w k
    let f := fun u ↦ mse H groupOf σSq w (Function.update v k u) k
    (∀ u, f u₀ ≤ f u) ∧ ∀ u, u ≠ u₀ → f u₀ < f u :=
  (strictGlobalMin_of_quadForm (combinerCovMatrix_posDef H w hσ k)
    (combinerCovMatrix_mmseCombiner H groupOf hσ w k) fun u ↦ by
      simpa using mse_eq_combiner_quadForm H groupOf σSq w (Function.update v k u) k).2
private lemma mmseCombiner_decomp {σSq : ℝ} (hσ : 0 < σSq)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (k : Fin K) :
    let v₀ := mmseCombiner H groupOf σSq w k
    let z := ⟪v₀, effDownlinkChannel H w k (groupOf k)⟫_ℂ
    z.im = 0 ∧ 0 ≤ z.re ∧ (v₀ ≠ 0 → 0 < z.re) ∧
      (∑ g ∈ Finset.univ.erase (groupOf k), ‖⟪v₀, effDownlinkChannel H w k g⟫_ℂ‖ ^ 2) +
        σSq * ‖v₀‖ ^ 2 = z.re * (1 - z.re) := by
  let v₀ := mmseCombiner H groupOf σSq w k
  let ch := effDownlinkChannel H w k; let a := ch (groupOf k)
  have hinner : ⟪v₀, a⟫_ℂ = (((∑ g : Fin G, ‖⟪v₀, ch g⟫_ℂ‖ ^ 2) + σSq * ‖v₀‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [a, ch]
    rw [← combinerCovMatrix_mmseCombiner H groupOf hσ w k, inner_combinerCovMatrix_eq]
  have him : (⟪v₀, a⟫_ℂ).im = 0 := by rw [hinner, Complex.ofReal_im]
  have hre : (⟪v₀, a⟫_ℂ).re = (∑ g : Fin G, ‖⟪v₀, ch g⟫_ℂ‖ ^ 2) + σSq * ‖v₀‖ ^ 2 := by
    rw [hinner, Complex.ofReal_re]
  have hsum_nn : 0 ≤ ∑ g : Fin G, ‖⟪v₀, ch g⟫_ℂ‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnn : 0 ≤ (⟪v₀, a⟫_ℂ).re := hre ▸ add_nonneg hsum_nn (mul_nonneg hσ.le (sq_nonneg _))
  have hpos : v₀ ≠ 0 → 0 < (⟪v₀, a⟫_ℂ).re := fun hv₀ ↦
    hre ▸ add_pos_of_nonneg_of_pos hsum_nn (mul_pos hσ (sq_pos_of_pos (norm_pos_iff.mpr hv₀)))
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun g ↦ ‖⟪v₀, ch g⟫_ℂ‖ ^ 2) (Finset.mem_univ (groupOf k))).symm
  have ha_sq : ‖⟪v₀, a⟫_ℂ‖ ^ 2 = (⟪v₀, a⟫_ℂ).re ^ 2 := by rw [norm_eq_re_of_im_zero him hnn]
  exact ⟨him, hnn, hpos, by linear_combination -hre - hsplit - ha_sq⟩
/-- For `0 < σSq`, `⟪mmseCombiner, effDownlinkChannel (groupOf k)⟫` is real and in `[0, 1)`. -/
theorem inner_mmseCombiner_effChannel_nonneg_real {σSq : ℝ} (hσ : 0 < σSq)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (k : Fin K) :
    let z := ⟪mmseCombiner H groupOf σSq w k, effDownlinkChannel H w k (groupOf k)⟫_ℂ
    z.im = 0 ∧ 0 ≤ z.re ∧ z.re < 1 := by
  obtain ⟨him, hnn, hpos, hD⟩ := mmseCombiner_decomp H groupOf hσ w k
  let v₀ := mmseCombiner H groupOf σSq w k
  refine ⟨him, hnn, ?_⟩; by_cases hv₀ : v₀ = 0
  · simp [v₀, hv₀]
  · have hrest : 0 ≤ ∑ g ∈ Finset.univ.erase (groupOf k),
        ‖⟪v₀, effDownlinkChannel H w k g⟫_ℂ‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hv_pos : 0 < σSq * ‖v₀‖ ^ 2 := mul_pos hσ (sq_pos_of_pos (norm_pos_iff.mpr hv₀))
    nlinarith [hpos hv₀]
/-- For `0 < σSq` and `mmseCombiner ≠ 0`, `⟪mmseCombiner, effDownlinkChannel⟫` has positive `re`. -/
theorem inner_mmseCombiner_effChannel_pos {σSq : ℝ} (hσ : 0 < σSq)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (k : Fin K)
    (hv : mmseCombiner H groupOf σSq w k ≠ 0) :
    0 < (⟪mmseCombiner H groupOf σSq w k, effDownlinkChannel H w k (groupOf k)⟫_ℂ).re :=
  (mmseCombiner_decomp H groupOf hσ w k).2.2.1 hv
/-- Fundamental MMSE-SINR identity: for `0 < σSq`, `mmseCombiner` gives `mse = 1 / (1 + sinr)`. -/
theorem mse_mmseCombiner_eq_inv_one_add_sinr {σSq : ℝ} (hσ : 0 < σSq)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (k : Fin K) :
    mse H groupOf σSq w (mmseCombiner H groupOf σSq w) k =
      1 / (1 + sinr H groupOf σSq w (mmseCombiner H groupOf σSq w) k) := by
  obtain ⟨_, _, hs_lt_one⟩ := inner_mmseCombiner_effChannel_nonneg_real H groupOf hσ w k
  obtain ⟨him, hs_nn, _, hD_eq⟩ := mmseCombiner_decomp H groupOf hσ w k
  let s := (⟪mmseCombiner H groupOf σSq w k, effDownlinkChannel H w k (groupOf k)⟫_ℂ).re
  have hmse : mse H groupOf σSq w (mmseCombiner H groupOf σSq w) k = 1 - s := by
    rw [mse_eq_combiner_quadForm, combinerCovMatrix_mmseCombiner H groupOf hσ w k,
      ← inner_conj_symm (effDownlinkChannel H w k (groupOf k)), Complex.conj_re]; ring
  rw [hmse, sinr_def, hD_eq, norm_eq_re_of_im_zero him hs_nn]
  change 1 - s = 1 / (1 + s ^ 2 / (s * (1 - s))); by_cases hs0 : s = 0
  · rw [hs0]; norm_num
  · field_simp [ne_of_gt (lt_of_le_of_ne hs_nn (Ne.symm hs0)), ne_of_gt (by linarith : 0 < 1 - s)]
    ring
end MmseCombiner

section PrecoderCov
variable {B K M N : ℕ} (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
  (v : Fin K → EuclideanSpace ℂ (Fin N))
/-- Aggregated precoder KKT covariance matrix `(∑_k w_k H_k v_k v_kᴴ H_kᴴ) + ∑_b λ_b E_bᴴ E_b`. -/
noncomputable def precoderCovMatrix (weights : Fin K → ℝ) (lam : Fin B → ℝ) :
    Matrix (Fin M × Fin B) (Fin M × Fin B) ℂ :=
  (∑ k : Fin K, (weights k : ℂ) • outerProd (aggEffUplinkChannel H v k)) +
    ∑ b : Fin B, (lam b : ℂ) • ((selectionMatrix B M b)ᴴ * selectionMatrix B M b)
/-- Definitional unfolding of `precoderCovMatrix`. -/
theorem precoderCovMatrix_def (weights : Fin K → ℝ) (lam : Fin B → ℝ) :
    precoderCovMatrix H v weights lam =
      (∑ k : Fin K, (weights k : ℂ) • outerProd (aggEffUplinkChannel H v k)) +
        ∑ b : Fin B, (lam b : ℂ) • ((selectionMatrix B M b)ᴴ * selectionMatrix B M b) := by rfl
/-- The precoder KKT covariance matrix is Hermitian for all real weights and multipliers. -/
theorem precoderCovMatrix_isHermitian (weights : Fin K → ℝ) (lam : Fin B → ℝ) :
    (precoderCovMatrix H v weights lam).IsHermitian := by
  rw [precoderCovMatrix_def]; refine (isHermitian_sum Finset.univ _ fun k _ ↦
    isHermitian_real_smul (weights k) (outerProd_isHermitian _)).add
    (isHermitian_sum Finset.univ _ fun b _ ↦ isHermitian_real_smul (lam b) ?_)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
/-- For `∀ k, 0 ≤ weights k` and `∀ b, 0 < lam b`, `precoderCovMatrix` is positive definite. -/
theorem precoderCovMatrix_posDef {weights : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ weights k)
    {lam : Fin B → ℝ} (hlam : ∀ b : Fin B, 0 < lam b) :
    (precoderCovMatrix H v weights lam).PosDef := by
  rw [precoderCovMatrix_def, sum_smul_conjTranspose_selectionMatrix_mul, show
    Matrix.blockDiagonal (fun b ↦ (lam b : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) =
      Matrix.diagonal fun p : Fin M × Fin B ↦ (lam p.2 : ℂ) by
    ext ⟨m₁, b₁⟩ ⟨m₂, b₂⟩; by_cases hb : b₁ = b₂ <;> by_cases hm : m₁ = m₂ <;>
      simp [Matrix.blockDiagonal_apply, Prod.ext_iff, hb, hm]]
  exact (Matrix.PosDef.diagonal fun p : Fin M × Fin B ↦
    Complex.zero_lt_real.mpr (hlam p.2)).posSemidef_add
    (posSemidef_sum Finset.univ _ fun k _ ↦ posSemidef_real_smul (hw k) (outerProd_posSemidef _))
end PrecoderCov

section OptPrecoder
variable {B K G M N : ℕ} (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ) (groupOf : Fin K → Fin G)
/-- Closed-form KKT optimal aggregated precoder for group `g` (coinciding for `ω = μ`). -/
noncomputable def optPrecoder (v : Fin K → EuclideanSpace ℂ (Fin N)) (weights : Fin K → ℝ)
    (lam : Fin B → ℝ) (g : Fin G) : EuclideanSpace ℂ (Fin M × Fin B) :=
  (precoderCovMatrix H v weights lam)⁻¹.toEuclideanLin
    (∑ k ∈ groupMembers groupOf g, (weights k : ℂ) • aggEffUplinkChannel H v k)
/-- Definitional unfolding of `optPrecoder`. -/
theorem optPrecoder_def (v : Fin K → EuclideanSpace ℂ (Fin N)) (weights : Fin K → ℝ)
    (lam : Fin B → ℝ) (g : Fin G) : optPrecoder H groupOf v weights lam g =
      (precoderCovMatrix H v weights lam)⁻¹.toEuclideanLin
        (∑ k ∈ groupMembers groupOf g, (weights k : ℂ) • aggEffUplinkChannel H v k) := by rfl
private lemma precoderCovMatrix_optPrecoder (v : Fin K → EuclideanSpace ℂ (Fin N))
    {weights : Fin K → ℝ} (hw : ∀ k : Fin K, 0 ≤ weights k)
    {lam : Fin B → ℝ} (hlam : ∀ b : Fin B, 0 < lam b) (g : Fin G) :
    (precoderCovMatrix H v weights lam).toEuclideanLin (optPrecoder H groupOf v weights lam g) =
      ∑ k ∈ groupMembers groupOf g, (weights k : ℂ) • aggEffUplinkChannel H v k := by
  rw [optPrecoder_def]; exact toEuclideanLin_inv_cancel (precoderCovMatrix_posDef H v hw hlam) _
end OptPrecoder

section OptPrecoderLagrangian
variable {B K G M N : ℕ} (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ) (groupOf : Fin K → Fin G)
  (σSq ρBs : ℝ)
private lemma sumGroupLagrangian_eq_weightedSum_add (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (v : Fin K → EuclideanSpace ℂ (Fin N)) (t : Fin G → ℝ) (μ : Fin K → ℝ) (lam : Fin B → ℝ) :
    sumGroupPrecoderLagrangian H groupOf σSq ρBs w v t μ lam =
      weightedSumMseLagrangian H groupOf σSq ρBs μ w v lam +
        ((∑ g : Fin G, t g) - ∑ k : Fin K, μ k * t (groupOf k)) := by
  rw [sumGroupPrecoderLagrangian_def, weightedSumMseLagrangian_def, weightedSumMse_def]
  simp only [mul_sub, Finset.sum_sub_distrib]; ring
private lemma weightedSumMseLagrangian_agg_quadForm (ω : Fin K → ℝ)
    (W : Fin G → EuclideanSpace ℂ (Fin M × Fin B)) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (lam : Fin B → ℝ) (g : Fin G) : ∃ c : ℝ, ∀ u : EuclideanSpace ℂ (Fin M × Fin B),
      weightedSumMseLagrangian H groupOf σSq ρBs ω (splitPrecoder (Function.update W g u)) v lam =
        (⟪u, (precoderCovMatrix H v ω lam).toEuclideanLin u⟫_ℂ).re -
          2 * (⟪∑ k ∈ groupMembers groupOf g, (ω k : ℂ) • aggEffUplinkChannel H v k, u⟫_ℂ).re +
            c := by
  let wUpd := fun z ↦ splitPrecoder (Function.update W g z)
  let L := fun u ↦ weightedSumMseLagrangian H groupOf σSq ρBs ω (wUpd u) v lam
  refine ⟨L 0, fun u ↦ sub_eq_iff_eq_add.mp ?_⟩
  have hquad : (⟪u, (precoderCovMatrix H v ω lam).toEuclideanLin u⟫_ℂ).re =
      (∑ k : Fin K, ω k * ‖⟪aggEffUplinkChannel H v k, u⟫_ℂ‖ ^ 2) +
        ∑ b : Fin B, lam b * ‖wUpd u b g‖ ^ 2 := by
    rw [precoderCovMatrix_def, map_add, LinearMap.add_apply, map_sum, map_sum,
      LinearMap.sum_apply, LinearMap.sum_apply, inner_add_right, inner_sum, inner_sum,
      ← Complex.reCLM_apply, map_add, map_sum Complex.reCLM, map_sum Complex.reCLM]; congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Complex.reCLM_apply, toEuclideanLin_smul_apply, inner_smul_right,
          inner_outerProd_toEuclideanLin, ← Complex.ofReal_mul, Complex.ofReal_re]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hsel : (selectionMatrix B M b).toEuclideanLin u = wUpd u b g := by
        ext m; rw [selectionMatrix_toEuclideanLin_apply, splitPrecoder_apply, Function.update_self]
      rw [Complex.reCLM_apply, toEuclideanLin_smul_apply, ← toEuclideanLin_mul_apply,
        inner_smul_right, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.adjoint_inner_right, hsel, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]; exact congrArg (lam b * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) _)
  have hlin : (⟪∑ k ∈ groupMembers groupOf g, (ω k : ℂ) • aggEffUplinkChannel H v k, u⟫_ℂ).re =
      ∑ k ∈ groupMembers groupOf g, ω k * (⟪aggEffUplinkChannel H v k, u⟫_ℂ).re := by
    rw [sum_inner, ← Complex.reCLM_apply, map_sum Complex.reCLM]; exact Finset.sum_congr rfl
      fun k _ ↦ by rw [Complex.reCLM_apply, inner_smul_left]; simp [Complex.mul_re]
  have hmse_diff : weightedSumMse H groupOf σSq ω (wUpd u) v -
      weightedSumMse H groupOf σSq ω (wUpd 0) v =
      (∑ k : Fin K, ω k * ‖⟪aggEffUplinkChannel H v k, u⟫_ℂ‖ ^ 2) -
        2 * ∑ k ∈ groupMembers groupOf g, ω k * (⟪aggEffUplinkChannel H v k, u⟫_ℂ).re := by
    rw [weightedSumMse_def, weightedSumMse_def, ← Finset.sum_sub_distrib]
    have hk : ∀ k : Fin K, ω k * mse H groupOf σSq (wUpd u) v k -
        ω k * mse H groupOf σSq (wUpd 0) v k = ω k * ‖⟪aggEffUplinkChannel H v k, u⟫_ℂ‖ ^ 2 -
          if groupOf k = g then 2 * (ω k * (⟪aggEffUplinkChannel H v k, u⟫_ℂ).re) else 0 := by
      intro k; dsimp only [wUpd]; rw [mse_eq_agg_precoder, mse_eq_agg_precoder]
      simp only [aggPrecoder_splitPrecoder]
      have hg := sum_update_sub (fun _ x ↦ ‖⟪aggEffUplinkChannel H v k, x⟫_ℂ‖ ^ 2) W g u 0
      simp only [inner_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sub_zero] at hg; by_cases hgk : groupOf k = g
      · simp only [hgk, ↓reduceIte, Function.update_self, inner_zero_right, Complex.zero_re]
        linear_combination ω k * hg
      · simp only [hgk, ↓reduceIte, Function.update_of_ne hgk]; linear_combination ω k * hg
    simp only [hk, Finset.sum_sub_distrib]
    rw [← Finset.sum_filter, ← groupMembers_def groupOf g, ← Finset.mul_sum]
  have hpow_diff : (∑ b : Fin B, lam b * ((∑ g' : Fin G, ‖wUpd u b g'‖ ^ 2) - ρBs)) -
      ∑ b : Fin B, lam b * ((∑ g' : Fin G, ‖wUpd 0 b g'‖ ^ 2) - ρBs) =
      ∑ b : Fin B, lam b * ‖wUpd u b g‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hsp : ∀ z g', wUpd z b g' = unstackBsVec (Function.update W g z g') b := fun _ _ ↦ by
      dsimp only [wUpd]; rw [splitPrecoder_def]
    have hb := sum_update_sub (fun _ x ↦ ‖unstackBsVec x b‖ ^ 2) W g u 0
    have h0 : unstackBsVec (0 : EuclideanSpace ℂ (Fin M × Fin B)) b = 0 := by ext m; simp
    simp only [← hsp, h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero] at hb; rw [hsp u g, Function.update_self]; linear_combination lam b * hb
  dsimp only [L]; rw [weightedSumMseLagrangian_def, weightedSumMseLagrangian_def, hquad, hlin]
  linarith [hmse_diff, hpow_diff]
/-- Exact real Euclidean gradient of `weightedSumMseLagrangian` in `w_g`. -/
theorem hasRealGrad_weightedSumMseLagrangian_agg (ω : Fin K → ℝ)
    (W : Fin G → EuclideanSpace ℂ (Fin M × Fin B)) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (lam : Fin B → ℝ) (g : Fin G) (u : EuclideanSpace ℂ (Fin M × Fin B)) :
    HasRealGrad (fun y ↦ weightedSumMseLagrangian H groupOf σSq ρBs ω
        (splitPrecoder (Function.update W g y)) v lam)
      ((2 : ℝ) • ((precoderCovMatrix H v ω lam).toEuclideanLin u -
        ∑ k ∈ groupMembers groupOf g, (ω k : ℂ) • aggEffUplinkChannel H v k)) u := by
  obtain ⟨c, hc⟩ := weightedSumMseLagrangian_agg_quadForm H groupOf σSq ρBs ω W v lam g
  exact (hasRealGrad_hermitianQuadratic (precoderCovMatrix_isHermitian H v ω lam)
    (∑ k ∈ groupMembers groupOf g, (ω k : ℂ) • aggEffUplinkChannel H v k) c u).congr hc
/-- Exact real Euclidean gradient of `sumGroupPrecoderLagrangian` in `w_g`. -/
theorem hasRealGrad_sumGroupPrecoderLagrangian_agg
    (W : Fin G → EuclideanSpace ℂ (Fin M × Fin B)) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (t : Fin G → ℝ) (μ : Fin K → ℝ) (lam : Fin B → ℝ) (g : Fin G)
    (u : EuclideanSpace ℂ (Fin M × Fin B)) :
    HasRealGrad (fun y ↦ sumGroupPrecoderLagrangian H groupOf σSq ρBs
        (splitPrecoder (Function.update W g y)) v t μ lam)
      ((2 : ℝ) • ((precoderCovMatrix H v μ lam).toEuclideanLin u -
        ∑ k ∈ groupMembers groupOf g, (μ k : ℂ) • aggEffUplinkChannel H v k)) u := by
  have h1 := (hasRealGrad_weightedSumMseLagrangian_agg H groupOf σSq ρBs μ W v lam g u).add
    (hasRealGrad_const ((∑ g' : Fin G, t g') - ∑ k : Fin K, μ k * t (groupOf k)) u)
  rw [add_zero] at h1; exact h1.congr fun y ↦ sumGroupLagrangian_eq_weightedSum_add
    H groupOf σSq ρBs (splitPrecoder (Function.update W g y)) v t μ lam
/-- Unique strict global optimality (and stationarity) of `optPrecoder` for `weightedSumMse`. -/
theorem optPrecoder_isStrictGlobalMin_weightedSumLagrangian
    {ω : Fin K → ℝ} (hω : ∀ k : Fin K, 0 ≤ ω k) (W : Fin G → EuclideanSpace ℂ (Fin M × Fin B))
    (v : Fin K → EuclideanSpace ℂ (Fin N)) {lam : Fin B → ℝ} (hlam : ∀ b : Fin B, 0 < lam b)
    (g : Fin G) : let w₀ := optPrecoder H groupOf v ω lam g
    let L := fun u ↦ weightedSumMseLagrangian H groupOf σSq ρBs ω
      (splitPrecoder (Function.update W g u)) v lam
    HasRealGrad L 0 w₀ ∧ (∀ u, L w₀ ≤ L u) ∧ ∀ u, u ≠ w₀ → L w₀ < L u := by
  obtain ⟨c, hc⟩ := weightedSumMseLagrangian_agg_quadForm H groupOf σSq ρBs ω W v lam g
  exact strictGlobalMin_of_quadForm (precoderCovMatrix_posDef H v hω hlam)
    (precoderCovMatrix_optPrecoder H groupOf v hω hlam g) hc
/-- Unique strict global optimality (and stationarity) of `optPrecoder` for `sumGroupMse`. -/
theorem optPrecoder_isStrictGlobalMin_sumGroupLagrangian
    (W : Fin G → EuclideanSpace ℂ (Fin M × Fin B)) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (t : Fin G → ℝ) {μ : Fin K → ℝ} (hμ : ∀ k : Fin K, 0 ≤ μ k)
    {lam : Fin B → ℝ} (hlam : ∀ b : Fin B, 0 < lam b) (g : Fin G) :
    let w₀ := optPrecoder H groupOf v μ lam g
    let L := fun u ↦ sumGroupPrecoderLagrangian H groupOf σSq ρBs
      (splitPrecoder (Function.update W g u)) v t μ lam
    HasRealGrad L 0 w₀ ∧ (∀ u, L w₀ ≤ L u) ∧ ∀ u, u ≠ w₀ → L w₀ < L u := by
  obtain ⟨c, hc⟩ := weightedSumMseLagrangian_agg_quadForm H groupOf σSq ρBs μ W v lam g
  exact strictGlobalMin_of_quadForm (precoderCovMatrix_posDef H v hμ hlam)
    (precoderCovMatrix_optPrecoder H groupOf v hμ hlam g)
    (c := c + ((∑ g' : Fin G, t g') - ∑ k : Fin K, μ k * t (groupOf k))) fun u ↦ by
      rw [sumGroupLagrangian_eq_weightedSum_add, hc u, add_assoc]
end OptPrecoderLagrangian

private lemma hasDerivAt_of_sub_zero {f : ℝ → ℝ} (a x₀ : ℝ) (hf : ∀ x, f x - f 0 = a * x) :
    HasDerivAt f a x₀ := by
  have hd := ((hasDerivAt_id x₀).const_mul a).add_const (f 0); rw [mul_one] at hd
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ sub_eq_iff_eq_add.mp (hf x))

section AppendixADeriv
variable {B K G M N : ℕ} (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ) (groupOf : Fin K → Fin G)
  (σSq ρBs : ℝ) (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
  (v : Fin K → EuclideanSpace ℂ (Fin N)) (t : Fin G → ℝ) (μ : Fin K → ℝ) (lam : Fin B → ℝ)
/-- Partial derivative of `sumGroupPrecoderLagrangian` in `t g` equals `1 - ∑_{k ∈ K_g} μ_k`. -/
theorem hasDerivAt_sumGroupPrecoderLagrangian_epigraph (g : Fin G) :
    HasDerivAt (fun x ↦ sumGroupPrecoderLagrangian H groupOf σSq ρBs w v (Function.update t g x) μ
      lam) (1 - ∑ k ∈ groupMembers groupOf g, μ k) (t g) := by
  refine hasDerivAt_of_sub_zero _ (t g) fun x ↦ ?_
  rw [sumGroupPrecoderLagrangian_def, sumGroupPrecoderLagrangian_def]
  have ht := sum_update_sub (fun _ y ↦ y) t g x 0
  have hμ : (∑ k : Fin K, μ k * (mse H groupOf σSq w v k - Function.update t g x (groupOf k))) -
      ∑ k : Fin K, μ k * (mse H groupOf σSq w v k - Function.update t g 0 (groupOf k)) =
      -(∑ k ∈ groupMembers groupOf g, μ k) * x := by
    rw [← Finset.sum_sub_distrib, ← sum_groupMembers groupOf, Finset.sum_eq_single g]
    · rw [neg_mul, ← neg_eq_iff_eq_neg, ← Finset.sum_neg_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [(mem_groupMembers groupOf g k).mp hk]; simp; ring
    · exact fun g' _ hg' ↦ Finset.sum_eq_zero fun k hk ↦ by
        simp [(mem_groupMembers groupOf g' k).mp hk, Function.update_of_ne hg']
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  linarith
/-- Stationarity of `sumGroupPrecoderLagrangian` in `t g` holds iff `∑_{k ∈ K_g} μ_k = 1`. -/
theorem epigraph_stationarity_iff_sum_mu_eq_one (g : Fin G) :
    deriv (fun x ↦ sumGroupPrecoderLagrangian H groupOf σSq ρBs w v (Function.update t g x) μ
      lam) (t g) = 0 ↔ ∑ k ∈ groupMembers groupOf g, μ k = 1 := by
  rw [(hasDerivAt_sumGroupPrecoderLagrangian_epigraph H groupOf σSq ρBs w v t μ lam g).deriv]
  constructor <;> intro h <;> linarith
/-- Partial derivative of `sumGroupPrecoderLagrangian` in `μ k` equals `MSE_k - t_{g_k}`. -/
theorem hasDerivAt_sumGroupPrecoderLagrangian_mu (k : Fin K) :
    HasDerivAt (fun x ↦ sumGroupPrecoderLagrangian H groupOf σSq ρBs w v t (Function.update μ k x)
      lam) (mse H groupOf σSq w v k - t (groupOf k)) (μ k) := by
  refine hasDerivAt_of_sub_zero _ (μ k) fun x ↦ ?_
  rw [sumGroupPrecoderLagrangian_def, sumGroupPrecoderLagrangian_def]
  have hsub := sum_update_sub (fun j y ↦ y * (mse H groupOf σSq w v j - t (groupOf j))) μ k x 0
  simp only [zero_mul, sub_zero] at hsub; linear_combination hsub
/-- Partial derivative of `sumGroupPrecoderLagrangian` in `lam b` is `(∑_g ‖w_{b,g}‖²) - ρBs`. -/
theorem hasDerivAt_sumGroupPrecoderLagrangian_lambda (b : Fin B) :
    HasDerivAt (fun x ↦ sumGroupPrecoderLagrangian H groupOf σSq ρBs w v t μ
      (Function.update lam b x)) ((∑ g : Fin G, ‖w b g‖ ^ 2) - ρBs) (lam b) := by
  refine hasDerivAt_of_sub_zero _ (lam b) fun x ↦ ?_
  rw [sumGroupPrecoderLagrangian_def, sumGroupPrecoderLagrangian_def]
  have hsub := sum_update_sub (fun b' y ↦ y * ((∑ g : Fin G, ‖w b' g‖ ^ 2) - ρBs)) lam b x 0
  simp only [zero_mul, sub_zero] at hsub; linear_combination hsub
end AppendixADeriv

/-- Under `∑_{k ∈ K_g} μ_k = 1` and complementary slackness, `t_g = ∑_{k ∈ K_g} μ_k MSE_k`. -/
theorem epigraph_eq_weighted_mse_of_complementary_slackness {B K G M N : ℕ}
    (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ) (groupOf : Fin K → Fin G) (σSq : ℝ)
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (t : Fin G → ℝ) (μ : Fin K → ℝ) (g : Fin G) (hsum : ∑ k ∈ groupMembers groupOf g, μ k = 1)
    (hcs : ∀ k ∈ groupMembers groupOf g, μ k * (mse H groupOf σSq w v k - t g) = 0) :
    t g = ∑ k ∈ groupMembers groupOf g, μ k * mse H groupOf σSq w v k := by
  have hzero := Finset.sum_eq_zero hcs
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul] at hzero; linarith

section SubgradMu
variable {B K G M N : ℕ} (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ) (groupOf : Fin K → Fin G)
  (σSq ζ : ℝ) (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
  (v : Fin K → EuclideanSpace ℂ (Fin N)) (t : Fin G → ℝ) (μ : Fin K → ℝ)
/-- Unnormalized projected subgradient update `max(0, μ_k + ζ (MSE_k - t_{g_k}))` for `μ`. -/
noncomputable def subgradUpdateMu (k : Fin K) : ℝ :=
  max 0 (μ k + ζ * (mse H groupOf σSq w v k - t (groupOf k)))
/-- Evaluation of `subgradUpdateMu` at UE `k`. -/
@[simp] theorem subgradUpdateMu_apply (k : Fin K) : subgradUpdateMu H groupOf σSq ζ w v t μ k =
    max 0 (μ k + ζ * (mse H groupOf σSq w v k - t (groupOf k))) := by rfl
/-- Nonnegativity of `subgradUpdateMu`. -/
theorem subgradUpdateMu_nonneg (k : Fin K) : 0 ≤ subgradUpdateMu H groupOf σSq ζ w v t μ k := by
  rw [subgradUpdateMu_apply]; exact le_max_left 0 _
/-- Group-normalized projected subgradient update for `μ`. -/
noncomputable def normalizedSubgradUpdateMu (k : Fin K) : ℝ :=
  subgradUpdateMu H groupOf σSq ζ w v t μ k /
    ∑ j ∈ groupMembers groupOf (groupOf k), subgradUpdateMu H groupOf σSq ζ w v t μ j
/-- Evaluation of `normalizedSubgradUpdateMu` at UE `k`. -/
@[simp] theorem normalizedSubgradUpdateMu_apply (k : Fin K) :
    normalizedSubgradUpdateMu H groupOf σSq ζ w v t μ k =
      subgradUpdateMu H groupOf σSq ζ w v t μ k /
        ∑ j ∈ groupMembers groupOf (groupOf k), subgradUpdateMu H groupOf σSq ζ w v t μ j := by rfl
/-- Nonnegativity of `normalizedSubgradUpdateMu`. -/
theorem normalizedSubgradUpdateMu_nonneg (k : Fin K) :
    0 ≤ normalizedSubgradUpdateMu H groupOf σSq ζ w v t μ k := by
  have hu := subgradUpdateMu_nonneg H groupOf σSq ζ w v t μ
  rw [normalizedSubgradUpdateMu_apply]; exact div_nonneg (hu k) (Finset.sum_nonneg fun j _ ↦ hu j)
/-- When the unnormalized group sum is positive, `normalizedSubgradUpdateMu` sums to `1`. -/
theorem sum_normalizedSubgradUpdateMu_eq_one (g : Fin G)
    (hpos : 0 < ∑ j ∈ groupMembers groupOf g, subgradUpdateMu H groupOf σSq ζ w v t μ j) :
    ∑ k ∈ groupMembers groupOf g, normalizedSubgradUpdateMu H groupOf σSq ζ w v t μ k = 1 := by
  let u := subgradUpdateMu H groupOf σSq ζ w v t μ
  rw [Finset.sum_congr rfl fun k hk ↦ show normalizedSubgradUpdateMu H groupOf σSq ζ w v t μ k =
    u k / ∑ j ∈ groupMembers groupOf g, u j by
      rw [normalizedSubgradUpdateMu_apply, (mem_groupMembers groupOf g k).mp hk],
    ← Finset.sum_div, div_self (ne_of_gt hpos)]
end SubgradMu

section SubgradLambda
variable {B G M : ℕ} (ρBs η : ℝ) (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (lam : Fin B → ℝ)
  (b : Fin B)
/-- Projected subgradient update `max(0, lam_b + η ((∑_{g ∈ G} ‖w_{b,g}‖²) - ρBs))` for `lam`. -/
noncomputable def subgradUpdateLambda : ℝ :=
  max 0 (lam b + η * ((∑ g : Fin G, ‖w b g‖ ^ 2) - ρBs))
/-- Evaluation of `subgradUpdateLambda` at BS `b`. -/
@[simp] theorem subgradUpdateLambda_apply : subgradUpdateLambda ρBs η w lam b =
    max 0 (lam b + η * ((∑ g : Fin G, ‖w b g‖ ^ 2) - ρBs)) := by rfl
/-- Nonnegativity of `subgradUpdateLambda`. -/
theorem subgradUpdateLambda_nonneg : 0 ≤ subgradUpdateLambda ρBs η w lam b := by
  rw [subgradUpdateLambda_apply]; exact le_max_left 0 _
end SubgradLambda

end Papers.arxiv_2211_07172

end
