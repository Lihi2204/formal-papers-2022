module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihang Lu, Fan Liu, Lajos Hanzo, "The
   Degrees-of-Freedom in Monostatic ISAC Channels: NLoS Exploitation vs. Reduction",
   arXiv:2205.04010 (v1), https://arxiv.org/abs/2205.04010, DOI:
   https://doi.org/10.1109/TVT.2022.3210307. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04010.SingleNLoS
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Matrix.Order
import PaperLib.Analysis.Matrix.Loewner.Basic

/-!
# Multiple NLoS Links and Successive Convex Approximation (SCA) Power Allocation

This module formalizes Section III-C and Algorithm 1 of Shihang Lu, Fan Liu, and Lajos Hanzo,
*The Degrees-of-Freedom in Monostatic ISAC Channels: NLoS Exploitation vs. Reduction*
(`arXiv:2205.04010v1`):
1. The inverse-covariance quadratic form
   $g(\mathbf{p}_c) = \mathrm{re}(\mathbf{b}^H(\theta_0)
   [\boldsymbol{\Sigma}_{\mathrm{est}}(\mathbf{p}_c) + \mathbf{I}_{N_R}]^{-1}\mathbf{b}(\theta_0))$
   as a function of the NLoS power vector $\mathbf{p}_c = [p_1, \dots, p_{K-1}]^T$;
2. Convexity of $g(\mathbf{p}_c)$ on the nonnegative orthant $\mathbb{R}_{\ge 0}^{K-1}$ via
   Loewner convexity of positive-definite matrix inversion;
3. Exact gradient $[\nabla g(\mathbf{p}_c^r)]_i = -\gamma_{i+1}\mathrm{re}(
   \mathbf{b}^H(\theta_0)\mathbf{M}_r^{-1}\mathbf{b}(\theta_{i+1})\mathbf{b}^H(\theta_{i+1})
   \mathbf{M}_r^{-1}\mathbf{b}(\theta_0))$, first-order Taylor lower bound
   $g_{lb}(\mathbf{p}_c)$, and global lower-bound inequality
   $g(\mathbf{p}_c) \ge g_{lb}(\mathbf{p}_c)$ with exact positive-semidefinite remainder;
4. Convexity, inner-approximation feasibility preservation, self-feasibility at the linearization
   point, and monotone objective improvement of the SCA subproblem `(P4)` in Algorithm 1;
5. Non-degenerate multi-link intended-domain feasibility witness and source-errata counterexamples.

## Main declarations
- `assemblePowerVec`, `nlosPowerSubvec`: decomposition $\mathbf{p} = (p_0, \mathbf{p}_c)$.
- `nlosClutterCov`, `nlosInvQuadForm`: NLoS clutter covariance and $g(\mathbf{p}_c)$.
- `convexOn_nlosInvQuadForm`: convexity of $g(\mathbf{p}_c)$ on $\mathbb{R}_{\ge 0}^{K-1}$.
- `nlosInvQuadFormGrad`, `nlosInvQuadFormLowerBound`: exact gradient and Taylor lower bound.
- `nlosInvQuadFormLowerBound_le`: global minorization $g_{lb}(\mathbf{p}_c) \le g(\mathbf{p}_c)$.
- `IsFeasibleP4`, `IsFeasibleP4.toP3`, `convex_isFeasibleP4`, `IsFeasibleP3.self_isFeasibleP4`:
  convexity, inner feasibility, and self-feasibility of SCA subproblem `(P4)`.
- `sca_step_monotone`: monotone objective improvement and upper boundedness of Algorithm 1.
- `exists_nondegenerate_isac_instance`: joint non-vacuity witness on a multi-link ULA channel.
- `errata_unscaled_gradient_counterexample`, `errata_phase_compensation_counterexample`:
  verified counterexamples to typographical slips in Eqs. (27) and (17).

## Source correspondence
- `arXiv:2205.04010v1`, Section III-C (`\label{SCA Phi}`, Algorithm `\label{alg1}`)
  and Section II-B / III-A.

## Formalization Notes
- Eq. (27) (lines 505–508): omits the factor $\gamma_k$ in $[\nabla g(\mathbf{p}_c^r)]_k$;
  corrected in `nlosInvQuadFormGrad` and refuted without $\gamma_k$ in
  `errata_unscaled_gradient_counterexample`.
- Eq. (17) (line 398): writes $g_k = \angle(\alpha_k s_k)$ instead of
  $g_k = \angle(\overline{\alpha_k} s_k)$; formalized in `SignalModel.lean` and illustrated in
  `errata_phase_compensation_counterexample`.
-/

public section

namespace Papers.arxiv_2205_04010

open scoped Matrix ComplexOrder MatrixOrder

/-! ### 1. Power Vector Decomposition and the NLoS Inverse-Covariance Function $g(\mathbf{p}_c)$ -/

/-- Assemble a full $K$-path power vector $\mathbf{p} = [p_0, p_{c,1}, \dots, p_{c,K-1}]^T$
from the LoS power $p_0$ and the $(K-1)$-dimensional NLoS power vector $\mathbf{p}_c$. -/
noncomputable def assemblePowerVec {K : ℕ} (p₀ : ℝ) (p_c : Fin (K - 1) → ℝ) :
    Fin K → ℝ :=
  fun k ↦ if h : k.val = 0 then p₀ else p_c ⟨k.val - 1, by omega⟩

/-- Extract the $(K-1)$-dimensional NLoS power subvector $\mathbf{p}_c = [p_1, \dots, p_{K-1}]^T$
from a full $K$-path power allocation $\mathbf{p}$. -/
noncomputable def nlosPowerSubvec {K : ℕ} (p : Fin K → ℝ) : Fin (K - 1) → ℝ :=
  fun i ↦ p ⟨i.val + 1, by omega⟩

@[simp]
lemma assemblePowerVec_zero {K : ℕ} [NeZero K] (p₀ : ℝ) (p_c : Fin (K - 1) → ℝ) :
    assemblePowerVec p₀ p_c 0 = p₀ := by
  unfold assemblePowerVec
  simp

@[simp]
lemma assemblePowerVec_succ {K : ℕ} (p₀ : ℝ) (p_c : Fin (K - 1) → ℝ)
    (i : Fin (K - 1)) :
    assemblePowerVec p₀ p_c ⟨i.val + 1, by omega⟩ = p_c i := by
  unfold assemblePowerVec
  simp

@[simp]
lemma nlosPowerSubvec_assemblePowerVec {K : ℕ} (p₀ : ℝ) (p_c : Fin (K - 1) → ℝ) :
    nlosPowerSubvec (assemblePowerVec p₀ p_c) = p_c := by
  ext i
  unfold nlosPowerSubvec
  exact assemblePowerVec_succ p₀ p_c i

@[simp]
lemma assemblePowerVec_nlosPowerSubvec {K : ℕ} [NeZero K] (p : Fin K → ℝ) :
    assemblePowerVec (p 0) (nlosPowerSubvec p) = p := by
  ext k
  have hk_lt := k.isLt
  unfold assemblePowerVec nlosPowerSubvec
  split_ifs with hk
  · congr 1
    exact Fin.ext hk.symm
  · congr 1
    exact Fin.ext (by dsimp only; omega)

lemma assemblePowerVec_nonneg_iff {K : ℕ} [NeZero K] {p₀ : ℝ} {p_c : Fin (K - 1) → ℝ} :
    (∀ k : Fin K, 0 ≤ assemblePowerVec p₀ p_c k) ↔ (0 ≤ p₀ ∧ ∀ i, 0 ≤ p_c i) := by
  refine ⟨fun h ↦ ⟨by simpa using h 0, fun i ↦ ?_⟩, fun ⟨hp0, hpc⟩ k ↦ ?_⟩
  · simpa using h ⟨i.val + 1, by omega⟩
  · unfold assemblePowerVec
    split_ifs
    · exact hp0
    · exact hpc _

lemma sum_assemblePowerVec {K : ℕ} [NeZero K] (p₀ : ℝ) (p_c : Fin (K - 1) → ℝ) :
    ∑ k : Fin K, assemblePowerVec p₀ p_c k = p₀ + ∑ i : Fin (K - 1), p_c i := by
  have hK : K = (K - 1) + 1 := by
    have := NeZero.pos K
    omega
  rw [← Fin.sum_congr' (assemblePowerVec p₀ p_c) hK.symm]
  simp only [Fin.sum_univ_succ, Fin.cast_zero, assemblePowerVec_zero]
  congr 1

/-- Estimated clutter covariance matrix $\boldsymbol{\Sigma}_{\mathrm{est}}(\mathbf{p}_c) =
\sum_{k=1}^{K-1} p_{c,k} \gamma_k \mathbf{b}(\theta_k)\mathbf{b}^H(\theta_k)$ viewed as a
function of the NLoS power vector $\mathbf{p}_c \in \mathbb{R}^{K-1}$. -/
noncomputable def nlosClutterCov (N_R K : ℕ) [NeZero K] (p_c : Fin (K - 1) → ℝ)
    (γ θ : Fin K → ℝ) : Matrix (Fin N_R) (Fin N_R) ℂ :=
  estClutterCov N_R (assemblePowerVec 0 p_c) γ θ

/-- Unfolding lemma for `nlosClutterCov`. -/
lemma nlosClutterCov_def (N_R K : ℕ) [NeZero K] (p_c : Fin (K - 1) → ℝ) (γ θ : Fin K → ℝ) :
    nlosClutterCov N_R K p_c γ θ = estClutterCov N_R (assemblePowerVec 0 p_c) γ θ := by
  unfold nlosClutterCov
  rfl

lemma estClutterCov_assemblePowerVec (N_R K : ℕ) [NeZero K] (p₀ : ℝ)
    (p_c : Fin (K - 1) → ℝ) (γ θ : Fin K → ℝ) :
    estClutterCov N_R (assemblePowerVec p₀ p_c) γ θ = nlosClutterCov N_R K p_c γ θ := by
  rw [nlosClutterCov_def, estClutterCov_def, estClutterCov_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : k.val ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hk (Fin.ext h)
  unfold assemblePowerVec
  simp [hk0]

lemma nlosClutterCov_eq_univ_sum (N_R K : ℕ) [NeZero K] (p_c : Fin (K - 1) → ℝ)
    (γ θ : Fin K → ℝ) :
    nlosClutterCov N_R K p_c γ θ =
      ∑ i : Fin (K - 1),
        ((p_c i * γ ⟨i.val + 1, by omega⟩ : ℝ) : ℂ) •
          Matrix.vecMulVec (rxSteeringVec N_R (θ ⟨i.val + 1, by omega⟩))
            (star (rxSteeringVec N_R (θ ⟨i.val + 1, by omega⟩))) := by
  rw [nlosClutterCov_def, estClutterCov_def]
  refine Finset.sum_bij
    (fun k (hk : k ∈ Finset.univ.erase (0 : Fin K)) ↦
      (⟨k.val - 1, by
        have hk_lt := k.isLt
        have hk0 : k.val ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hk (Fin.ext h)
        omega⟩ : Fin (K - 1)))
    ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a ha b hb hab
    have ha_lt := a.isLt
    have hb_lt := b.isLt
    have ha0 : a.val ≠ 0 := fun h ↦ Finset.ne_of_mem_erase ha (Fin.ext h)
    have hb0 : b.val ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hb (Fin.ext h)
    have hval : a.val - 1 = b.val - 1 := congrArg Fin.val hab
    exact Fin.ext (by omega)
  · intro i _
    refine ⟨⟨i.val + 1, by omega⟩, ?_, ?_⟩
    · exact Finset.mem_erase.mpr ⟨fun h ↦ by simp [Fin.ext_iff] at h, Finset.mem_univ _⟩
    · exact Fin.ext (by simp)
  · intro k hk
    have hk_lt := k.isLt
    have hk0 : k.val ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hk (Fin.ext h)
    have hk_eq : (⟨k.val - 1 + 1, by omega⟩ : Fin K) = k := Fin.ext (by dsimp only; omega)
    have hp_eq : assemblePowerVec 0 p_c k = p_c ⟨k.val - 1, by omega⟩ := by
      unfold assemblePowerVec
      simp [hk0]
    simp only [hp_eq, hk_eq]

lemma nlosClutterCov_smul_add_smul (N_R K : ℕ) [NeZero K] (a b : ℝ)
    (p₁ p₂ : Fin (K - 1) → ℝ) (γ θ : Fin K → ℝ) :
    nlosClutterCov N_R K (a • p₁ + b • p₂) γ θ =
      (a : ℂ) • nlosClutterCov N_R K p₁ γ θ + (b : ℂ) • nlosClutterCov N_R K p₂ γ θ := by
  simp only [nlosClutterCov_eq_univ_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_assoc, ← smul_assoc, ← add_smul]
  congr 1
  push_cast
  ring

lemma nlosClutterCov_sub (N_R K : ℕ) [NeZero K] (p₁ p₂ : Fin (K - 1) → ℝ)
    (γ θ : Fin K → ℝ) :
    nlosClutterCov N_R K p₁ γ θ - nlosClutterCov N_R K p₂ γ θ =
      ∑ i : Fin (K - 1),
        (((p₁ i - p₂ i) * γ ⟨i.val + 1, by omega⟩ : ℝ) : ℂ) •
          Matrix.vecMulVec (rxSteeringVec N_R (θ ⟨i.val + 1, by omega⟩))
            (star (rxSteeringVec N_R (θ ⟨i.val + 1, by omega⟩))) := by
  simp only [nlosClutterCov_eq_univ_sum, ← Finset.sum_sub_distrib, ← sub_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  push_cast
  ring

lemma nlosClutterCov_add_one_posDef (N_R K : ℕ) [NeZero K] {p_c : Fin (K - 1) → ℝ}
    (hpc : ∀ i, 0 ≤ p_c i) {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) (θ : Fin K → ℝ) :
    (nlosClutterCov N_R K p_c γ θ + 1).PosDef := by
  rw [nlosClutterCov_def]
  exact estClutterCov_add_one_posDef N_R
    (assemblePowerVec_nonneg_iff.mpr ⟨le_rfl, hpc⟩) hγ θ

/-- The NLoS inverse-covariance quadratic form
$g(\mathbf{p}_c) = \mathrm{re}(\mathbf{b}^H(\theta_0)
[\boldsymbol{\Sigma}_{\mathrm{est}}(\mathbf{p}_c) + \mathbf{I}_{N_R}]^{-1}\mathbf{b}(\theta_0))$
from Section III-C. -/
noncomputable def nlosInvQuadForm (N_R K : ℕ) [NeZero K] (p_c : Fin (K - 1) → ℝ)
    (γ θ : Fin K → ℝ) : ℝ :=
  (star (rxSteeringVec N_R (θ 0)) ⬝ᵥ
    ((nlosClutterCov N_R K p_c γ θ + 1)⁻¹ *ᵥ rxSteeringVec N_R (θ 0))).re

/-- Unfolding lemma for `nlosInvQuadForm`. -/
lemma nlosInvQuadForm_def (N_R K : ℕ) [NeZero K] (p_c : Fin (K - 1) → ℝ) (γ θ : Fin K → ℝ) :
    nlosInvQuadForm N_R K p_c γ θ =
      (star (rxSteeringVec N_R (θ 0)) ⬝ᵥ
        ((nlosClutterCov N_R K p_c γ θ + 1)⁻¹ *ᵥ rxSteeringVec N_R (θ 0))).re := by
  unfold nlosInvQuadForm
  rfl

lemma estimatedScnr_assemblePowerVec (N_R K : ℕ) [NeZero K] (p₀ : ℝ)
    (p_c : Fin (K - 1) → ℝ) (γ θ : Fin K → ℝ) :
    estimatedScnr N_R (assemblePowerVec p₀ p_c) γ θ =
      p₀ * γ 0 * nlosInvQuadForm N_R K p_c γ θ := by
  rw [estimatedScnr_def, assemblePowerVec_zero, estClutterCov_assemblePowerVec,
    nlosInvQuadForm_def]

/-! ### 2. Convexity of $g(\mathbf{p}_c)$ on $\mathbb{R}_{\ge 0}^{K-1}$ -/

private lemma re_quadForm_mono_of_le {N_R : ℕ} {A B : Matrix (Fin N_R) (Fin N_R) ℂ}
    (hab : A ≤ B) (v : Fin N_R → ℂ) :
    (star v ⬝ᵥ (A *ᵥ v)).re ≤ (star v ⬝ᵥ (B *ᵥ v)).re := by
  have hpsd : (B - A).PosSemidef := Matrix.le_iff.mp hab
  have hnonneg : 0 ≤ (star v ⬝ᵥ ((B - A) *ᵥ v)).re :=
    (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v)).1
  have hsub : (star v ⬝ᵥ ((B - A) *ᵥ v)).re =
      (star v ⬝ᵥ (B *ᵥ v)).re - (star v ⬝ᵥ (A *ᵥ v)).re := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  linarith

/-- Convexity of $g(\mathbf{p}_c) = \mathrm{re}(\mathbf{b}^H(\theta_0)
[\boldsymbol{\Sigma}_{\mathrm{est}}(\mathbf{p}_c) + \mathbf{I}_{N_R}]^{-1}\mathbf{b}(\theta_0))$
with respect to $\mathbf{p}_c \in \mathbb{R}_{\ge 0}^{K-1}$ (Section III-C, line 492). -/
theorem convexOn_nlosInvQuadForm (N_R K : ℕ) [NeZero K] {γ : Fin K → ℝ}
    (hγ : ∀ k, 0 ≤ γ k) (θ : Fin K → ℝ) :
    ConvexOn ℝ {p_c : Fin (K - 1) → ℝ | ∀ i, 0 ≤ p_c i}
      (fun p_c ↦ nlosInvQuadForm N_R K p_c γ θ) := by
  refine ⟨fun f hf g hg a b ha hb _ i ↦
    add_nonneg (mul_nonneg ha (hf i)) (mul_nonneg hb (hg i)), ?_⟩
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  have ha1 : a = 1 - b := by linarith
  subst ha1
  have hM₁ : (nlosClutterCov N_R K p₁ γ θ + 1).PosDef :=
    nlosClutterCov_add_one_posDef N_R K hp₁ hγ θ
  have hM₂ : (nlosClutterCov N_R K p₂ γ θ + 1).PosDef :=
    nlosClutterCov_add_one_posDef N_R K hp₂ hγ θ
  have hlin : nlosClutterCov N_R K ((1 - b) • p₁ + b • p₂) γ θ + 1 =
      (1 - b) • (nlosClutterCov N_R K p₁ γ θ + 1) +
        b • (nlosClutterCov N_R K p₂ γ θ + 1) := by
    rw [nlosClutterCov_smul_add_smul, smul_add, smul_add]
    have hA : (1 - b) • nlosClutterCov N_R K p₁ γ θ =
        ((1 - b : ℝ) : ℂ) • nlosClutterCov N_R K p₁ γ θ :=
      (IsScalarTower.algebraMap_smul ℂ (1 - b) _).symm
    have hB : b • nlosClutterCov N_R K p₂ γ θ =
        (b : ℂ) • nlosClutterCov N_R K p₂ γ θ :=
      (IsScalarTower.algebraMap_smul ℂ b _).symm
    have h1 : (1 - b) • (1 : Matrix (Fin N_R) (Fin N_R) ℂ) +
        b • (1 : Matrix (Fin N_R) (Fin N_R) ℂ) = 1 := by
      rw [← add_smul, sub_add_cancel, one_smul]
    rw [hA, hB]
    calc
      ((1 - b : ℝ) : ℂ) • nlosClutterCov N_R K p₁ γ θ +
          (b : ℂ) • nlosClutterCov N_R K p₂ γ θ + 1
        = ((1 - b : ℝ) : ℂ) • nlosClutterCov N_R K p₁ γ θ +
            (b : ℂ) • nlosClutterCov N_R K p₂ γ θ + ((1 - b) • 1 + b • 1) := by rw [h1]
      _ = ((1 - b : ℝ) : ℂ) • nlosClutterCov N_R K p₁ γ θ + (1 - b) • 1 +
            ((b : ℂ) • nlosClutterCov N_R K p₂ γ θ + b • 1) := by abel
  have hloewner := hM₁.inv_one_sub_smul_add_smul_le hM₂ ⟨hb, by linarith⟩
  rw [← hlin] at hloewner
  have hquad := re_quadForm_mono_of_le hloewner (rxSteeringVec N_R (θ 0))
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, Complex.add_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hquad
  dsimp only
  rw [nlosInvQuadForm_def, nlosInvQuadForm_def, nlosInvQuadForm_def]
  exact hquad

/-! ### 3. Gradient $\nabla g(\mathbf{p}_c^r)$ and First-Order Taylor Lower Bound $g_{lb}$ -/

/-- The $i$-th component ($i \in \{0, \dots, K-2\}$, corresponding to NLoS link $k = i + 1$)
of the gradient $\nabla g(\mathbf{p}_c^r)$:
$$[\nabla g(\mathbf{p}_c^r)]_i = -\gamma_{i+1}\,\mathrm{re}\!\left(\mathbf{b}^H(\theta_0)
[\boldsymbol{\Sigma}_{\mathrm{est}}^r + \mathbf{I}_{N_R}]^{-1}
\mathbf{b}(\theta_{i+1})\mathbf{b}^H(\theta_{i+1})
[\boldsymbol{\Sigma}_{\mathrm{est}}^r + \mathbf{I}_{N_R}]^{-1}
\mathbf{b}(\theta_0)\right).$$
Note that the factor $\gamma_{i+1}$ is required by the chain rule
$\partial \boldsymbol{\Sigma}_{\mathrm{est}} / \partial p_{i+1} =
\gamma_{i+1} \mathbf{b}(\theta_{i+1})\mathbf{b}^H(\theta_{i+1})$. -/
noncomputable def nlosInvQuadFormGrad (N_R K : ℕ) [NeZero K] (p_c_r : Fin (K - 1) → ℝ)
    (γ θ : Fin K → ℝ) : Fin (K - 1) → ℝ :=
  fun i ↦
    let M_inv := (nlosClutterCov N_R K p_c_r γ θ + 1)⁻¹
    let B_k := Matrix.vecMulVec (rxSteeringVec N_R (θ ⟨i.val + 1, by omega⟩))
      (star (rxSteeringVec N_R (θ ⟨i.val + 1, by omega⟩)))
    let b₀ := rxSteeringVec N_R (θ 0)
    (-(γ ⟨i.val + 1, by omega⟩ * (star b₀ ⬝ᵥ ((M_inv * B_k * M_inv) *ᵥ b₀)).re))

private lemma posSemidef_vecMulVec_self {n : Type*} [Finite n] (v : n → ℂ) :
    (Matrix.vecMulVec v (star v)).PosSemidef := by
  cases nonempty_fintype n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_vecMulVec, star_star]
  · have hmul : Matrix.vecMulVec v (star v) *ᵥ x = (star v ⬝ᵥ x) • v := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hconj : star x ⬝ᵥ v = starRingEnd ℂ (star v ⬝ᵥ x) := by
      simp [dotProduct, Pi.star_apply, mul_comm]
    rw [hmul, dotProduct_smul, smul_eq_mul, hconj, Complex.mul_conj]
    exact RCLike.ofReal_nonneg.mpr (Complex.normSq_nonneg _)

/-- Every component of $\nabla g(\mathbf{p}_c^r)$ is nonpositive when $\mathbf{p}_c^r \ge 0$
and $\gamma \ge 0$. -/
lemma nlosInvQuadFormGrad_nonpos (N_R K : ℕ) [NeZero K] {p_c_r : Fin (K - 1) → ℝ}
    (hp : ∀ i, 0 ≤ p_c_r i) {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k) (θ : Fin K → ℝ)
    (i : Fin (K - 1)) :
    nlosInvQuadFormGrad N_R K p_c_r γ θ i ≤ 0 := by
  unfold nlosInvQuadFormGrad
  dsimp only
  set M := nlosClutterCov N_R K p_c_r γ θ + 1
  have hM : M.PosDef := nlosClutterCov_add_one_posDef N_R K hp hγ θ
  have hMinv_herm : M⁻¹.IsHermitian := hM.inv.isHermitian
  set b_k := rxSteeringVec N_R (θ ⟨i.val + 1, by omega⟩)
  set b₀ := rxSteeringVec N_R (θ 0)
  have hB_psd : (Matrix.vecMulVec b_k (star b_k)).PosSemidef := posSemidef_vecMulVec_self b_k
  have hconj_psd : (M⁻¹ * Matrix.vecMulVec b_k (star b_k) * M⁻¹).PosSemidef := by
    have h := hB_psd.conjTranspose_mul_mul_same M⁻¹
    rwa [hMinv_herm.eq] at h
  have hre_nonneg :
      0 ≤ (star b₀ ⬝ᵥ ((M⁻¹ * Matrix.vecMulVec b_k (star b_k) * M⁻¹) *ᵥ b₀)).re :=
    (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hconj_psd).2 b₀)).1
  exact neg_nonpos.mpr (mul_nonneg (hγ _) hre_nonneg)

/-- First-order Taylor lower bound $g_{lb}(\mathbf{p}_c) =
g(\mathbf{p}_c^r) + \nabla g(\mathbf{p}_c^r)^T (\mathbf{p}_c - \mathbf{p}_c^r)$
from Eq. (26). -/
noncomputable def nlosInvQuadFormLowerBound (N_R K : ℕ) [NeZero K]
    (p_c_r : Fin (K - 1) → ℝ) (γ θ : Fin K → ℝ) (p_c : Fin (K - 1) → ℝ) : ℝ :=
  nlosInvQuadForm N_R K p_c_r γ θ +
    ∑ i : Fin (K - 1), nlosInvQuadFormGrad N_R K p_c_r γ θ i * (p_c i - p_c_r i)

/-- Exactness of $g_{lb}$ at the expansion point: $g_{lb}(\mathbf{p}_c^r) = g(\mathbf{p}_c^r)$. -/
@[simp]
lemma nlosInvQuadFormLowerBound_self (N_R K : ℕ) [NeZero K] (p_c_r : Fin (K - 1) → ℝ)
    (γ θ : Fin K → ℝ) :
    nlosInvQuadFormLowerBound N_R K p_c_r γ θ p_c_r = nlosInvQuadForm N_R K p_c_r γ θ := by
  unfold nlosInvQuadFormLowerBound
  simp

private lemma inv_sub_inv_add_first_order {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {M M_r : Matrix n n R} (hM : IsUnit M) (hMr : IsUnit M_r) :
    M⁻¹ - M_r⁻¹ + M_r⁻¹ * (M - M_r) * M_r⁻¹ =
      M_r⁻¹ * (M - M_r) * M⁻¹ * (M - M_r) * M_r⁻¹ := by
  have hM_mul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have hMr_mul : M_r⁻¹ * M_r = 1 :=
    Matrix.nonsing_inv_mul M_r ((Matrix.isUnit_iff_isUnit_det M_r).mp hMr)
  symm
  calc
    M_r⁻¹ * (M - M_r) * M⁻¹ * (M - M_r) * M_r⁻¹
      = (M_r⁻¹ * (M * M⁻¹) - (M_r⁻¹ * M_r) * M⁻¹) * (M * M_r⁻¹ - M_r * M_r⁻¹) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = (M_r⁻¹ - M⁻¹) * (M * M_r⁻¹ - 1) := by
        rw [hM_mul, hMr_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.mul_nonsing_inv M_r ((Matrix.isUnit_iff_isUnit_det M_r).mp hMr)]
    _ = (M_r⁻¹ * M) * M_r⁻¹ - M_r⁻¹ - (M⁻¹ * M) * M_r⁻¹ + M⁻¹ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
        abel
    _ = M⁻¹ - M_r⁻¹ + M_r⁻¹ * (M - M_r) * M_r⁻¹ := by
        rw [Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM), Matrix.one_mul]
        simp only [Matrix.mul_sub, Matrix.sub_mul, hMr_mul, Matrix.one_mul, Matrix.mul_assoc]
        abel

/-- **Global first-order lower bound (Eq. (26))**: for every $\mathbf{p}_c, \mathbf{p}_c^r \in
\mathbb{R}_{\ge 0}^{K-1}$ and $\gamma \ge 0$, $g_{lb}(\mathbf{p}_c) \le g(\mathbf{p}_c)$. -/
theorem nlosInvQuadFormLowerBound_le (N_R K : ℕ) [NeZero K] {p_c_r p_c : Fin (K - 1) → ℝ}
    (hpr : ∀ i, 0 ≤ p_c_r i) (hp : ∀ i, 0 ≤ p_c i) {γ : Fin K → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    (θ : Fin K → ℝ) :
    nlosInvQuadFormLowerBound N_R K p_c_r γ θ p_c ≤ nlosInvQuadForm N_R K p_c γ θ := by
  set M := nlosClutterCov N_R K p_c γ θ + 1
  set M_r := nlosClutterCov N_R K p_c_r γ θ + 1
  set b₀ := rxSteeringVec N_R (θ 0)
  have hM : M.PosDef := nlosClutterCov_add_one_posDef N_R K hp hγ θ
  have hMr : M_r.PosDef := nlosClutterCov_add_one_posDef N_R K hpr hγ θ
  have hMr_herm : M_r.IsHermitian := hMr.isHermitian
  have hdiff_M : M - M_r = nlosClutterCov N_R K p_c γ θ - nlosClutterCov N_R K p_c_r γ θ := by
    simp [M, M_r]
  set X : Matrix (Fin N_R) (Fin N_R) ℂ := (M - M_r) * M_r⁻¹
  have hX_conj : Xᴴ = M_r⁻¹ * (M - M_r) := by
    simp only [X, Matrix.conjTranspose_mul, hMr.inv.isHermitian.eq, Matrix.conjTranspose_sub,
      hM.isHermitian.eq, hMr_herm.eq]
  have hrem_psd : (M_r⁻¹ * (M - M_r) * M⁻¹ * (M - M_r) * M_r⁻¹).PosSemidef := by
    have h := hM.inv.posSemidef.conjTranspose_mul_mul_same X
    rw [hX_conj] at h
    simpa [X, Matrix.mul_assoc] using h
  have hrem_nonneg :
      0 ≤ (star b₀ ⬝ᵥ ((M⁻¹ - M_r⁻¹ + M_r⁻¹ * (M - M_r) * M_r⁻¹) *ᵥ b₀)).re := by
    rw [inv_sub_inv_add_first_order hM.isUnit hMr.isUnit]
    exact (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hrem_psd).2 b₀)).1
  have hfirst_order :
      (star b₀ ⬝ᵥ ((M_r⁻¹ * (M - M_r) * M_r⁻¹) *ᵥ b₀)).re =
        -∑ i : Fin (K - 1), nlosInvQuadFormGrad N_R K p_c_r γ θ i * (p_c i - p_c_r i) := by
    rw [hdiff_M, nlosClutterCov_sub]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mulVec, dotProduct_sum,
      Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold nlosInvQuadFormGrad
    dsimp only
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hexpand :
      (star b₀ ⬝ᵥ ((M⁻¹ - M_r⁻¹ + M_r⁻¹ * (M - M_r) * M_r⁻¹) *ᵥ b₀)).re =
        nlosInvQuadForm N_R K p_c γ θ - nlosInvQuadFormLowerBound N_R K p_c_r γ θ p_c := by
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub,
      Complex.add_re, Complex.sub_re, hfirst_order, nlosInvQuadForm_def,
      nlosInvQuadFormLowerBound]
    ring
  linarith

/-! ### 4. Convexity, Feasibility, and Monotonicity of SCA Subproblem `(P4)` -/

/-- Feasibility predicate for the SCA convex subproblem `(P4)` (Eq. (28)) linearized around
$\mathbf{p}_c^r$:
$\mathbf{p} \ge 0$, $p_0 > 0$, $\sum_{k=0}^{K-1} p_k = P_T$, and
$g_{lb}(\mathbf{p}_c) - \frac{\Gamma}{\gamma_0 p_0} \ge 0$. -/
def IsFeasibleP4 (N_R K : ℕ) [NeZero K] (p_c_r : Fin (K - 1) → ℝ) (γ θ : Fin K → ℝ)
    (P_T Γ : ℝ) (p : Fin K → ℝ) : Prop :=
  (∀ k : Fin K, 0 ≤ p k) ∧
    0 < p 0 ∧
    (∑ k : Fin K, p k = P_T) ∧
    0 ≤ nlosInvQuadFormLowerBound N_R K p_c_r γ θ (nlosPowerSubvec p) - Γ / (γ 0 * p 0)

/-- Equivalent SCNR-product characterization of `(P4)` feasibility when $\gamma_0 > 0$:
$\Gamma \le p_0 \gamma_0 g_{lb}(\mathbf{p}_c)$. -/
theorem isFeasibleP4_iff_mul (N_R K : ℕ) [NeZero K] (p_c_r : Fin (K - 1) → ℝ)
    {γ : Fin K → ℝ} (hγ0 : 0 < γ 0) (θ : Fin K → ℝ) (P_T Γ : ℝ) (p : Fin K → ℝ) :
    IsFeasibleP4 N_R K p_c_r γ θ P_T Γ p ↔
      (∀ k : Fin K, 0 ≤ p k) ∧
        0 < p 0 ∧
        (∑ k : Fin K, p k = P_T) ∧
        Γ ≤ p 0 * γ 0 * nlosInvQuadFormLowerBound N_R K p_c_r γ θ (nlosPowerSubvec p) := by
  unfold IsFeasibleP4
  refine and_congr_right fun _ ↦ and_congr_right fun hp0 ↦ and_congr_right fun _ ↦ ?_
  have hden : 0 < γ 0 * p 0 := mul_pos hγ0 hp0
  rw [sub_nonneg, div_le_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- **Inner-approximation property**: every feasible solution $\mathbf{p}$ of the SCA subproblem
`(P4)` around $\mathbf{p}_c^r \ge 0$ is feasible for the original non-convex problem `(P3)`
(and hence also `(P1)`). -/
theorem IsFeasibleP4.toP3 {N_R K : ℕ} [NeZero K] {p_c_r : Fin (K - 1) → ℝ}
    (hpr : ∀ i, 0 ≤ p_c_r i) {γ : Fin K → ℝ} (hγ0 : 0 < γ 0) (hγ : ∀ k, 0 ≤ γ k)
    {θ : Fin K → ℝ} {P_T Γ : ℝ} {p : Fin K → ℝ}
    (hp4 : IsFeasibleP4 N_R K p_c_r γ θ P_T Γ p) :
    IsFeasibleP3 N_R γ θ P_T Γ p := by
  rw [isFeasibleP4_iff_mul N_R K p_c_r hγ0 θ P_T Γ p] at hp4
  rcases hp4 with ⟨hp_nonneg, _, hp_sum, hglb⟩
  rw [isFeasibleP3_iff]
  refine ⟨hp_nonneg, hp_sum, ?_⟩
  have hpc_nonneg : ∀ i : Fin (K - 1), 0 ≤ nlosPowerSubvec p i := fun i ↦ hp_nonneg _
  have hlb := nlosInvQuadFormLowerBound_le N_R K hpr hpc_nonneg hγ θ
  have hasm : p = assemblePowerVec (p 0) (nlosPowerSubvec p) :=
    (assemblePowerVec_nlosPowerSubvec p).symm
  rw [hasm, estimatedScnr_assemblePowerVec]
  exact hglb.trans (mul_le_mul_of_nonneg_left hlb (mul_nonneg (hp_nonneg 0) hγ0.le))

private lemma inv_convex_ineq {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 / ((1 - t) * a + t * b) ≤ (1 - t) * (1 / a) + t * (1 / b) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hden : 0 < (1 - t) * a + t * b := by
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · simpa using ha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h1t ha.le) (mul_pos ht0' hb)
  rw [div_le_iff₀ hden]
  have hid :
      ((1 - t) * (1 / a) + t * (1 / b)) * ((1 - t) * a + t * b) - 1 =
        t * (1 - t) * (a - b) ^ 2 / (a * b) := by
    field_simp [ha.ne', hb.ne']
    ring
  have hsq_nonneg : 0 ≤ t * (1 - t) * (a - b) ^ 2 / (a * b) :=
    div_nonneg (mul_nonneg (mul_nonneg ht0 h1t) (sq_nonneg _)) (mul_pos ha hb).le
  linarith

/-- **Convexity of `(P4)` feasible set (Section III-C, line 521)**: for $\gamma_0 > 0$ and
$\Gamma \ge 0$, the feasible set of `(P4)` is convex. -/
theorem convex_isFeasibleP4 (N_R K : ℕ) [NeZero K] (p_c_r : Fin (K - 1) → ℝ)
    {γ : Fin K → ℝ} (hγ0 : 0 < γ 0) (θ : Fin K → ℝ) (P_T : ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    Convex ℝ {p : Fin K → ℝ | IsFeasibleP4 N_R K p_c_r γ θ P_T Γ p} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  have ha1 : a = 1 - b := by linarith
  subst ha1
  rcases hp₁ with ⟨hp₁_nonneg, hp₁_0, hp₁_sum, hp₁_scnr⟩
  rcases hp₂ with ⟨hp₂_nonneg, hp₂_0, hp₂_sum, hp₂_scnr⟩
  have h1b : 0 ≤ 1 - b := sub_nonneg.mpr (by linarith)
  refine ⟨fun k ↦ add_nonneg (mul_nonneg h1b (hp₁_nonneg k)) (mul_nonneg hb (hp₂_nonneg k)),
    ?_, ?_, ?_⟩
  · dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le hb with rfl | hb0
    · simpa using hp₁_0
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h1b hp₁_0.le) (mul_pos hb0 hp₂_0)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp₁_sum, hp₂_sum]
    ring
  · have hglb_aff :
        nlosInvQuadFormLowerBound N_R K p_c_r γ θ (nlosPowerSubvec ((1 - b) • p₁ + b • p₂)) =
          (1 - b) * nlosInvQuadFormLowerBound N_R K p_c_r γ θ (nlosPowerSubvec p₁) +
            b * nlosInvQuadFormLowerBound N_R K p_c_r γ θ (nlosPowerSubvec p₂) := by
      unfold nlosInvQuadFormLowerBound nlosPowerSubvec
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hsplit : ∀ i : Fin (K - 1),
          nlosInvQuadFormGrad N_R K p_c_r γ θ i *
              (((1 - b) * p₁ ⟨i.val + 1, by omega⟩ + b * p₂ ⟨i.val + 1, by omega⟩) - p_c_r i) =
            (1 - b) * (nlosInvQuadFormGrad N_R K p_c_r γ θ i *
                (p₁ ⟨i.val + 1, by omega⟩ - p_c_r i)) +
              b * (nlosInvQuadFormGrad N_R K p_c_r γ θ i *
                (p₂ ⟨i.val + 1, by omega⟩ - p_c_r i)) := by
        intro i; ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hinv_conv := inv_convex_ineq hp₁_0 hp₂_0 hb (by linarith)
    have hp0_lin : ((1 - b) • p₁ + b • p₂) 0 = (1 - b) * p₁ 0 + b * p₂ 0 := rfl
    have hden_pos : 0 < (1 - b) * p₁ 0 + b * p₂ 0 := by
      rcases eq_or_lt_of_le hb with rfl | hb0
      · simpa using hp₁_0
      · exact add_pos_of_nonneg_of_pos (mul_nonneg h1b hp₁_0.le) (mul_pos hb0 hp₂_0)
    rw [sub_nonneg] at hp₁_scnr hp₂_scnr ⊢
    rw [hglb_aff, hp0_lin]
    have hdiv_le :
        Γ / (γ 0 * ((1 - b) * p₁ 0 + b * p₂ 0)) ≤
          (1 - b) * (Γ / (γ 0 * p₁ 0)) + b * (Γ / (γ 0 * p₂ 0)) := by
      have hrewrite :
          Γ / (γ 0 * ((1 - b) * p₁ 0 + b * p₂ 0)) =
            (Γ / γ 0) * (1 / ((1 - b) * p₁ 0 + b * p₂ 0)) := by
        field_simp [hγ0.ne', hden_pos.ne']
      rw [hrewrite]
      calc
        (Γ / γ 0) * (1 / ((1 - b) * p₁ 0 + b * p₂ 0))
          ≤ (Γ / γ 0) * ((1 - b) * (1 / p₁ 0) + b * (1 / p₂ 0)) :=
            mul_le_mul_of_nonneg_left hinv_conv (div_nonneg hΓ hγ0.le)
        _ = (1 - b) * (Γ / (γ 0 * p₁ 0)) + b * (Γ / (γ 0 * p₂ 0)) := by
            field_simp [hγ0.ne', hp₁_0.ne', hp₂_0.ne']
    nlinarith

/-- Concavity of the communication amplitude objective
$f(\mathbf{p}) = \sum_{k=0}^{K-1} \sqrt{p_k} x_k$ on $\mathbb{R}_{\ge 0}^K$ for $x_k \ge 0$. -/
theorem concaveOn_commAmplitudeObj {K : ℕ} {x : Fin K → ℝ} (hx : ∀ k, 0 ≤ x k) :
    ConcaveOn ℝ {p : Fin K → ℝ | ∀ k, 0 ≤ p k} (commAmplitudeObj x) := by
  refine ⟨fun f hf g hg a b ha hb _ k ↦
    add_nonneg (mul_nonneg ha (hf k)) (mul_nonneg hb (hg k)), ?_⟩
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [commAmplitudeObj_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hsqrt := Real.strictConcaveOn_sqrt.concaveOn.2 (hp₁ k) (hp₂ k) ha hb hab
  simp only [smul_eq_mul] at hsqrt
  nlinarith [hx k]

/-- **Self-feasibility of Algorithm 1**: any `(P3)`-feasible power allocation $\mathbf{p}^r$
with $\Gamma > 0$ and $\gamma_0 > 0$ is feasible for its own linearized SCA subproblem `(P4)`. -/
theorem IsFeasibleP3.self_isFeasibleP4 {N_R K : ℕ} [NeZero K] {γ : Fin K → ℝ} (hγ0 : 0 < γ 0)
    {θ : Fin K → ℝ} {P_T Γ : ℝ} (hΓ : 0 < Γ) {p_r : Fin K → ℝ}
    (hp3 : IsFeasibleP3 N_R γ θ P_T Γ p_r) :
    IsFeasibleP4 N_R K (nlosPowerSubvec p_r) γ θ P_T Γ p_r := by
  rw [isFeasibleP3_iff] at hp3
  rcases hp3 with ⟨hp_nonneg, hp_sum, hp_scnr⟩
  have hp0_pos : 0 < p_r 0 := by
    by_contra hle
    push Not at hle
    have hp0_zero : p_r 0 = 0 := le_antisymm hle (hp_nonneg 0)
    rw [estimatedScnr_def, hp0_zero] at hp_scnr
    simp at hp_scnr
    linarith
  rw [isFeasibleP4_iff_mul N_R K (nlosPowerSubvec p_r) hγ0 θ P_T Γ p_r]
  refine ⟨hp_nonneg, hp0_pos, hp_sum, ?_⟩
  rw [nlosInvQuadFormLowerBound_self]
  have hasm : p_r = assemblePowerVec (p_r 0) (nlosPowerSubvec p_r) :=
    (assemblePowerVec_nlosPowerSubvec p_r).symm
  rw [hasm, estimatedScnr_assemblePowerVec] at hp_scnr
  exact hp_scnr

/-- **Monotone improvement and upper boundedness of Algorithm 1 (Lines 532–536)**:
if $\mathbf{p}^{r+1}$ is feasible for and maximizes the communication objective over the `(P4)`
subproblem linearized at a `(P3)`-feasible iterate $\mathbf{p}^r$, then $\mathbf{p}^{r+1}$
remains `(P3)`-feasible and satisfies
$f(\mathbf{p}^r) \le f(\mathbf{p}^{r+1}) \le \sqrt{P_T \sum_{k=0}^{K-1} x_k^2}$ as well as
$R(\mathbf{p}^r) \le R(\mathbf{p}^{r+1})$. -/
theorem sca_step_monotone {N_R K : ℕ} [NeZero K] {γ : Fin K → ℝ} (hγ0 : 0 < γ 0)
    (hγ : ∀ k, 0 ≤ γ k) {θ x : Fin K → ℝ} (hx : ∀ k, 0 ≤ x k) {σ_c_sq P_T Γ : ℝ}
    (hσc : 0 < σ_c_sq) (hΓ : 0 < Γ) {p_r p_next : Fin K → ℝ}
    (hp_r : IsFeasibleP3 N_R γ θ P_T Γ p_r)
    (hp_next : IsFeasibleP4 N_R K (nlosPowerSubvec p_r) γ θ P_T Γ p_next)
    (hopt : IsMaxOn (commAmplitudeObj x)
      {p : Fin K → ℝ | IsFeasibleP4 N_R K (nlosPowerSubvec p_r) γ θ P_T Γ p} p_next) :
    IsFeasibleP3 N_R γ θ P_T Γ p_next ∧
      commAmplitudeObj x p_r ≤ commAmplitudeObj x p_next ∧
      commAmplitudeObj x p_next ≤ Real.sqrt (P_T * ∑ k : Fin K, x k ^ 2) ∧
      commRateObj σ_c_sq x p_r ≤ commRateObj σ_c_sq x p_next := by
  have hp_r_p1 := (isFeasibleP1_iff N_R γ θ P_T Γ p_r).mp hp_r.toP1
  have hpr_nonneg : ∀ i : Fin (K - 1), 0 ≤ nlosPowerSubvec p_r i := fun i ↦ hp_r_p1.1 _
  have hnext_p3 : IsFeasibleP3 N_R γ θ P_T Γ p_next := hp_next.toP3 hpr_nonneg hγ0 hγ
  have hself : p_r ∈ {p : Fin K → ℝ | IsFeasibleP4 N_R K (nlosPowerSubvec p_r) γ θ P_T Γ p} :=
    hp_r.self_isFeasibleP4 hγ0 hΓ
  have hamp_mono : commAmplitudeObj x p_r ≤ commAmplitudeObj x p_next := hopt hself
  have hamp_nonneg : 0 ≤ commAmplitudeObj x p_next := by
    rw [commAmplitudeObj_def]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.sqrt_nonneg _) (hx k)
  have hnext_p1 := (isFeasibleP1_iff N_R γ θ P_T Γ p_next).mp hnext_p3.toP1
  have hsq_bound := commAmplitudeObj_sq_le_ccBound (x := x) hnext_p1.1 hnext_p1.2.1
  have hamp_upper : commAmplitudeObj x p_next ≤ Real.sqrt (P_T * ∑ k : Fin K, x k ^ 2) := by
    calc
      commAmplitudeObj x p_next = Real.sqrt ((commAmplitudeObj x p_next) ^ 2) :=
        (Real.sqrt_sq hamp_nonneg).symm
      _ ≤ Real.sqrt (P_T * ∑ k : Fin K, x k ^ 2) := Real.sqrt_le_sqrt hsq_bound
  have hrate_mono : commRateObj σ_c_sq x p_r ≤ commRateObj σ_c_sq x p_next :=
    (commRateObj_le_iff hσc hx).mpr hamp_mono
  exact ⟨hnext_p3, hamp_mono, hamp_upper, hrate_mono⟩

/-! ### 5. Non-Degenerate Intended-Domain Witness & Source-Errata Counterexamples -/

/-- **Non-vacuity intended-domain witness**: for a $N_R = 2$ ULA receiver and $K = 3$ links
(one LoS target at $\theta_0 = 0$ and two distinct NLoS paths at $\theta_1 = \pi / 6$,
$\theta_2 = -\pi / 6$), positive gains $\gamma_k = 1$, positive communication weights
$x = [1, 2, 2]$, total power $P_T = 10$, and SCNR threshold $\Gamma = 2$, the `(P3)` and `(P4)`
feasible sets are nonempty and the Communication-Centric allocation strictly improves the
communication objective over the Sensing-Centric allocation. -/
theorem exists_nondegenerate_isac_instance :
    ∃ (γ θ x : Fin 3 → ℝ) (p_sc p_cc : Fin 3 → ℝ),
      (∀ k, 0 < γ k) ∧
      (∀ k, 0 < x k) ∧
      IsFeasibleP3 2 γ θ 10 2 p_sc ∧
      IsFeasibleP4 2 3 (nlosPowerSubvec p_sc) γ θ 10 2 p_sc ∧
      IsFeasibleP1 2 γ θ 10 0 p_cc ∧
      commAmplitudeObj x p_sc < commAmplitudeObj x p_cc := by
  let γ : Fin 3 → ℝ := ![1, 1, 1]
  let θ : Fin 3 → ℝ := ![0, Real.pi / 6, -(Real.pi / 6)]
  let x : Fin 3 → ℝ := ![1, 2, 2]
  let p_sc : Fin 3 → ℝ := scAllocation 3 10
  let p_cc : Fin 3 → ℝ := ccAllocation x 10
  have hp_sc_p3 : IsFeasibleP3 2 γ θ 10 2 p_sc := by
    rw [isFeasibleP3_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro k
      fin_cases k
      · simp [p_sc]
      · simp [p_sc]
      · simp [p_sc]
    · simp [Fin.sum_univ_three, p_sc]
    · dsimp only [p_sc]
      rw [estimatedScnr_scAllocation (by norm_num) γ θ 10]
      norm_num [γ]
  refine ⟨γ, θ, x, p_sc, p_cc, ?_, ?_, hp_sc_p3, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> norm_num [γ]
  · intro k; fin_cases k <;> norm_num [x]
  · exact hp_sc_p3.self_isFeasibleP4 (by norm_num [γ]) (by norm_num)
  · have hcc_p3 : IsFeasibleP3 2 γ θ 10 0 p_cc := by
      have hsum_x : ∑ k : Fin 3, x k ^ 2 = 9 := by
        simp [Fin.sum_univ_three, x]
        norm_num
      have hcc_nonneg : ∀ k : Fin 3, 0 ≤ p_cc k := by
        intro k
        dsimp only [p_cc]
        rw [ccAllocation_apply, hsum_x]
        fin_cases k <;> norm_num [x]
      have hcc_sum : ∑ k : Fin 3, p_cc k = 10 := by
        simp only [Fin.sum_univ_three, p_cc, ccAllocation_apply, hsum_x]
        norm_num [x]
      have hcc_scnr : 0 ≤ estimatedScnr 2 p_cc γ θ := by
        rw [estimatedScnr_def]
        exact mul_nonneg (mul_nonneg (hcc_nonneg 0) (by norm_num [γ]))
          (quadForm_inv_estClutterCov_pos (by norm_num) hcc_nonneg
            (fun k ↦ by fin_cases k <;> norm_num [γ]) θ).le
      exact (isFeasibleP3_iff 2 γ θ 10 0 p_cc).mpr ⟨hcc_nonneg, hcc_sum, hcc_scnr⟩
    exact hcc_p3.toP1
  · have hsc_val : commAmplitudeObj x p_sc = Real.sqrt 10 := by
      simp [commAmplitudeObj_def, Fin.sum_univ_three, p_sc, x]
    have hcc_val : commAmplitudeObj x p_cc = Real.sqrt 90 := by
      have hsum_x : ∑ k : Fin 3, x k ^ 2 = 9 := by
        simp [Fin.sum_univ_three, x]
        norm_num
      have hx_nonneg : ∀ k : Fin 3, 0 ≤ x k := by
        intro k; fin_cases k <;> norm_num [x]
      have hcc_props :=
        commAmplitudeObj_ccAllocation hx_nonneg (by linarith) (P_T := 10) (by norm_num)
      dsimp only [p_cc]
      rw [hcc_props.2.2, hsum_x]
      norm_num
    rw [hsc_val, hcc_val]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **Erratum 1 counterexample (Eq. (27), lines 505–508)**:
In `arXiv:2205.04010v1`, the $k$-th entry of $\nabla g(\mathbf{p}_c^r)$ is printed without the
factor $\gamma_k$. For $N_R = 1$, $K = 2$, $\gamma = [1, 1/2]$, $\theta = [0, 0]$, $p_c^r = [2]$,
and $p_c = [1]$, we have $g(p_c) = 2/3$, whereas the unscaled Taylor surrogate gives
$g_{lb}^{\mathrm{paper}}(p_c) = 3/4 > 2/3 = g(p_c)$, violating the global lower bound
$g(\mathbf{p}_c) \ge g_{lb}(\mathbf{p}_c)$ in Eq. (26). -/
theorem errata_unscaled_gradient_counterexample :
    let γ : Fin 2 → ℝ := ![1, 1 / 2]
    let θ : Fin 2 → ℝ := ![0, 0]
    let p_c_r : Fin 1 → ℝ := ![2]
    let p_c : Fin 1 → ℝ := ![1]
    let M_r_inv := (nlosClutterCov 1 2 p_c_r γ θ + 1)⁻¹
    let B₁ := Matrix.vecMulVec (rxSteeringVec 1 (θ 1)) (star (rxSteeringVec 1 (θ 1)))
    let b₀ := rxSteeringVec 1 (θ 0)
    let unscaled_grad : ℝ := -(star b₀ ⬝ᵥ ((M_r_inv * B₁ * M_r_inv) *ᵥ b₀)).re
    let paper_glb : ℝ := nlosInvQuadForm 1 2 p_c_r γ θ + unscaled_grad * (p_c 0 - p_c_r 0)
    nlosInvQuadForm 1 2 p_c γ θ < paper_glb := by
  intro γ θ p_c_r p_c M_r_inv B₁ b₀ unscaled_grad paper_glb
  have hb₀ : b₀ = fun _ : Fin 1 ↦ (1 : ℂ) := by
    ext i
    fin_cases i
    simp [b₀, rxSteeringVec_apply, θ]
  have hB₁ : B₁ = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [B₁, rxSteeringVec_apply, θ, Matrix.vecMulVec_apply]
  have hcov_r : nlosClutterCov 1 2 p_c_r γ θ + 1 = (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [nlosClutterCov_eq_univ_sum]
    ext i j
    fin_cases i; fin_cases j
    simp [p_c_r, γ, θ, rxSteeringVec_apply, Matrix.vecMulVec_apply]
    norm_num
  have hcov : nlosClutterCov 1 2 p_c γ θ + 1 =
      ((3 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [nlosClutterCov_eq_univ_sum]
    ext i j
    fin_cases i; fin_cases j
    simp [p_c, γ, θ, rxSteeringVec_apply, Matrix.vecMulVec_apply]
    norm_num
  have hMr_inv : M_r_inv = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    have hmul : (nlosClutterCov 1 2 p_c_r γ θ + 1) *
        (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 1 := by
      rw [hcov_r]
      ext i j; fin_cases i; fin_cases j
      simp
    exact Matrix.inv_eq_right_inv hmul
  have hM_inv : (nlosClutterCov 1 2 p_c γ θ + 1)⁻¹ =
      ((2 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    have hmul : (nlosClutterCov 1 2 p_c γ θ + 1) *
        (((2 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 1 := by
      rw [hcov]
      ext i j; fin_cases i; fin_cases j
      simp
    exact Matrix.inv_eq_right_inv hmul
  have hg_r : nlosInvQuadForm 1 2 p_c_r γ θ = 1 / 2 := by
    rw [nlosInvQuadForm_def]
    change (star b₀ ⬝ᵥ (M_r_inv *ᵥ b₀)).re = 1 / 2
    rw [hb₀, hMr_inv]
    simp [dotProduct, Matrix.mulVec]
  have hg : nlosInvQuadForm 1 2 p_c γ θ = 2 / 3 := by
    rw [nlosInvQuadForm_def, hM_inv]
    change (star b₀ ⬝ᵥ ((((2 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ b₀)).re = 2 / 3
    rw [hb₀]
    simp [dotProduct, Matrix.mulVec]
  have hunscaled : unscaled_grad = -(1 / 4) := by
    dsimp only [unscaled_grad]
    rw [hb₀, hMr_inv, hB₁]
    simp [dotProduct, Matrix.mulVec]
    norm_num
  have hpaper : paper_glb = 3 / 4 := by
    dsimp only [paper_glb]
    rw [hg_r, hunscaled]
    simp [p_c, p_c_r]
    norm_num
  linarith

/-- **Erratum 2 counterexample (Eqs. (15) & (17), lines 394–398)**:
In `arXiv:2205.04010v1`, Eq. (15) multiplies column $k$ of the precoder by $e^{-j g_k}$ with
$g_k = \angle(\alpha_k s_k)$ (line 398) instead of $g_k = \angle(\overline{\alpha_k} s_k)$, i.e.,
$e^{-j\angle(\alpha_k s_k)} = \overline{\alpha_k s_k} / |\alpha_k s_k| =
\mathrm{unitPhaseAlign}(\alpha_k s_k)$. In the coherent combining term
$\overline{\alpha_k} e^{-j g_k} s_k$ of $\mathbf{h}^H \mathbf{F}\mathbf{s}$, taking $\alpha_k = i$
and $s_k = 1$ gives $e^{-j\angle(\alpha_k s_k)} = -i$ and
$\overline{\alpha_k} e^{-j g_k} s_k = (-i)(-i)(1) = -1$ (destructive cancellation), whereas
`unitPhaseAlign (starRingEnd ℂ α_k * s_k) = i` achieves coherent positive amplitude
$|\alpha_k||s_k| = 1$. -/
theorem errata_phase_compensation_counterexample :
    let α : ℂ := Complex.I
    let s : ℂ := 1
    let paper_phasor : ℂ := unitPhaseAlign (α * s)
    (starRingEnd ℂ α * paper_phasor * s).re <
      (starRingEnd ℂ α * unitPhaseAlign (starRingEnd ℂ α * s) * s).re := by
  intro α s paper_phasor
  have hpaper : (starRingEnd ℂ α * paper_phasor * s).re = -1 := by
    have hmul := unitPhaseAlign_mul (α * s)
    have hprod : paper_phasor * Complex.I = 1 := by
      dsimp only [paper_phasor, α, s] at hmul ⊢
      rw [mul_one, Complex.norm_I, Complex.ofReal_one] at hmul
      rw [mul_one]
      exact hmul
    have hphasor : paper_phasor = -Complex.I := by
      calc
        paper_phasor = (paper_phasor * Complex.I) * (-Complex.I) := by
          simp [mul_assoc, Complex.I_mul_I]
        _ = 1 * (-Complex.I) := by rw [hprod]
        _ = -Complex.I := one_mul _
    rw [hphasor]
    simp [α, s, Complex.I_mul_I]
  have htrue : (starRingEnd ℂ α * unitPhaseAlign (starRingEnd ℂ α * s) * s).re = 1 := by
    have hmul := unitPhaseAlign_mul (starRingEnd ℂ α * s)
    have hcomm : starRingEnd ℂ α * unitPhaseAlign (starRingEnd ℂ α * s) * s =
        unitPhaseAlign (starRingEnd ℂ α * s) * (starRingEnd ℂ α * s) := by ring
    rw [hcomm, hmul]
    simp [α, s]
  linarith

end Papers.arxiv_2205_04010
