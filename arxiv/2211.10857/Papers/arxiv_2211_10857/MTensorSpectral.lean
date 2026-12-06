module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongdong Liu, Ting Hu, and Xifu Liu,
   "Restarted Nonnegativity Preserving Tensor Splitting Methods via Relaxed Anderson
   Acceleration for Solving Multi-linear Systems", arXiv:2211.10857v2,
   https://arxiv.org/abs/2211.10857v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.NonnegativeTensor.PerronFrobenius
public import PaperLib.Optimization.Conic.SimplexLinearProgramming
public import Papers.arxiv_2211_10857.TensorSplitting

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Spectral Properties of Strong $\mathcal{M}$-Tensors and Positive Solvability

Unconditional proofs of the $\mathcal{M}$-tensor spectral and multilinear solvability results
cited in Section 2 of *Restarted Nonnegativity Preserving Tensor Splitting Methods via Relaxed
Anderson Acceleration for Solving Multilinear Systems* (`arXiv:2211.10857`):

- Weighted tensor Gershgorin / spectral radius upper bound
  (`spectralRadius_lt_of_contract_lt_powVec`).
- Perron–Frobenius positive perturbation theorem via Brouwer's fixed-point theorem on the
  standard simplex, characterizing strong $\mathcal{M}$-tensors by existence of a strictly
  positive vector $\mathbf{u} \in \mathbb{R}_{++}^n$ with $\mathcal{A}\mathbf{u}^{l-1}$
  strictly positive (`IsStrongMTensor.exists_contract_posOrthant`).
- Equivalent characterizations of strong $\mathcal{M}$-tensors among $\mathcal{Z}$-tensors:
  convergence of all weak regular splittings and positivity of real parts of all eigenvalues and
  $H$-eigenvalues (`IsStrongMTensor.isConvergentSplitting_of_isWeakRegularSplitting`,
  `IsStrongMTensor.re_pos_of_isEigenvalue`, `IsStrongMTensor.pos_of_isRealEigenvalue`).
- Existence and uniqueness of a positive solution $\mathbf{x}^* \in \mathbb{R}_{++}^n$ to
  $\mathcal{A}\mathbf{x}^{l-1} = \mathbf{b}$ (`existsUnique_pos_solution_of_isStrongMTensor`,
  Lemma 2.3) and existence of a strictly positive subsolution
  $0 < \mathcal{A}\mathbf{x}_0^{l-1} \le \mathbf{b}$
  (`exists_pos_subsolution_of_isStrongMTensor`, Lemma 2.4).

## Source correspondence

- Remark 2.2 (`anderson.tex`, Section 2, lines 213–224):
  `IsStrongMTensor.exists_contract_posOrthant`,
  `IsStrongMTensor.isConvergentSplitting_of_isWeakRegularSplitting`,
  `IsStrongMTensor.re_pos_of_isEigenvalue`, `IsStrongMTensor.pos_of_isRealEigenvalue`.
- Lemma 2.3 (`anderson.tex`, Section 2, lines 226–228):
  `existsUnique_pos_solution_of_isStrongMTensor`.
- Lemma 2.4 (`anderson.tex`, Section 2, lines 229–231):
  `exists_pos_subsolution_of_isStrongMTensor`.
-/

public section

namespace Papers.arxiv_2211_10857

open scoped BigOperators Matrix
open Filter Topology Hypermatrix Optimization

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have ha_le : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul ha_le
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      hs_nn (le_trans ha_nn ha_le)

/-! ### 1. Weighted tensor Gershgorin bound -/

section TensorGershgorin

/-- If $B \ge 0$ is an order-$(m + 2)$ hypermatrix on $\mathrm{Fin}\,n$ (`[NeZero n]`) and
$\mathbf{u} \in \mathbb{R}_{++}^n$ satisfies $(B\mathbf{u}^{m+1})_i < \eta u_i^{m+1}$ for all $i$,
then $\rho(B) < \eta$. -/
theorem spectralRadius_lt_of_contract_lt_powVec {m n : ℕ} [NeZero n]
    {B : Hypermatrix (m + 2) (Fin n) ℝ} (hB : B.IsNonneg)
    {u : Fin n → ℝ} (hu : u ∈ posOrthant (Fin n)) {η : ℝ}
    (hlt : ∀ i : Fin n, contract B u i < η * u i ^ (m + 1)) :
    B.spectralRadius < η := by
  let q : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin n ↦ contract B u i / u i ^ (m + 1))
  have hq_nonneg : 0 ≤ q := by
    obtain ⟨i₀⟩ := (inferInstance : Nonempty (Fin n))
    refine le_trans ?_ (Finset.le_sup' (f := fun i : Fin n ↦ contract B u i / u i ^ (m + 1))
      (Finset.mem_univ i₀))
    exact div_nonneg (contract_nonneg hB (fun j ↦ (hu j).le) i₀) (pow_nonneg (hu i₀).le _)
  have hq_lt : q < η := by
    rw [Finset.sup'_lt_iff]
    intro i _
    exact (div_lt_iff₀ (pow_pos (hu i) _)).mpr (hlt i)
  have hspec_le : B.spectralRadius ≤ q := by
    rw [spectralRadius_def]
    refine Real.sSup_le ?_ hq_nonneg
    rintro _ ⟨μ, ⟨z, hz_ne, hz_eig⟩, rfl⟩
    have hex : ∃ i : Fin n, z i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hz_ne (funext hall)
    obtain ⟨i₁, hi₁⟩ := hex
    obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun j : Fin n ↦ ‖z j‖ / u j) ⟨i₁, Finset.mem_univ i₁⟩
    set t : ℝ := ‖z i₀‖ / u i₀
    have ht_pos : 0 < t := lt_of_lt_of_le
      (div_pos (norm_pos_iff.mpr hi₁) (hu i₁)) (hmax i₁ (Finset.mem_univ i₁))
    have hz_le : ∀ j : Fin n, ‖z j‖ ≤ t * u j := fun j ↦
      (div_le_iff₀ (hu j)).mp (hmax j (Finset.mem_univ j))
    have hm21 : m + 2 - 1 = m + 1 := by omega
    have heq := congrFun hz_eig i₀
    simp only [contract_apply_succ, toComplex_apply, Pi.smul_apply, smul_eq_mul,
      powVec_apply, hm21] at heq
    have hmul : ‖μ‖ * (t * u i₀) ^ (m + 1) ≤ q * (t * u i₀) ^ (m + 1) := by
      have hzi₀ : ‖z i₀‖ = t * u i₀ := (div_mul_cancel₀ _ (hu i₀).ne').symm
      calc ‖μ‖ * (t * u i₀) ^ (m + 1)
          = ‖μ * z i₀ ^ (m + 1)‖ := by rw [norm_mul, norm_pow, hzi₀]
        _ = ‖∑ idx : Fin (m + 1) → Fin n,
              (B (Fin.cons i₀ idx) : ℂ) * ∏ s : Fin (m + 1), z (idx s)‖ := by rw [heq]
        _ ≤ ∑ idx : Fin (m + 1) → Fin n,
              ‖(B (Fin.cons i₀ idx) : ℂ) * ∏ s : Fin (m + 1), z (idx s)‖ := norm_sum_le _ _
        _ ≤ ∑ idx : Fin (m + 1) → Fin n,
              B (Fin.cons i₀ idx) * ∏ s : Fin (m + 1), (t * u (idx s)) := by
            refine Finset.sum_le_sum fun idx _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hB _), norm_prod]
            refine mul_le_mul_of_nonneg_left ?_ (hB _)
            exact prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ norm_nonneg _)
              (fun s _ ↦ hz_le (idx s))
        _ = t ^ (m + 1) * contract B u i₀ := by
            simp only [contract_apply_succ, Finset.prod_mul_distrib, Finset.prod_const,
              Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
            refine Finset.sum_congr rfl fun idx _ ↦ by ring
        _ ≤ t ^ (m + 1) * (q * u i₀ ^ (m + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht_pos.le _)
            have hle_q : contract B u i₀ / u i₀ ^ (m + 1) ≤ q :=
              Finset.le_sup' (f := fun i : Fin n ↦ contract B u i / u i ^ (m + 1))
                (Finset.mem_univ i₀)
            exact (div_le_iff₀ (pow_pos (hu i₀) _)).mp hle_q
        _ = q * (t * u i₀) ^ (m + 1) := by ring
    exact le_of_mul_le_mul_right hmul (pow_pos (mul_pos ht_pos (hu i₀)) _)
  exact lt_of_le_of_lt hspec_le hq_lt

end TensorGershgorin

/-! ### 2. Positive Perron–Frobenius perturbation and strong M-tensor characterization -/

section PerronPerturbation

private lemma continuous_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∏ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {c : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_prod {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {c : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun a ↦ ∏ i ∈ s, f i a) l (𝓝 (∏ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [heq, Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contract_perturbAllOnes_ge_of_mem_probSimplex {m n : ℕ}
    {B : Hypermatrix (m + 2) (Fin n) ℝ} (hB : B.IsNonneg) {ε : ℝ}
    {x : Fin n → ℝ} (hx : x ∈ probSimplex n) (i : Fin n) :
    ε ≤ contract (perturbAllOnes B ε) x i := by
  have hsum_pow :
      (∑ idx : Fin (m + 1) → Fin n, ∏ s : Fin (m + 1), x (idx s)) = 1 := by
    have hprod := (Fintype.prod_sum fun (_ : Fin (m + 1)) (j : Fin n) ↦ x j).symm
    simpa [Fintype.piFinset_univ, hx.2] using hprod
  calc ε = ε * 1 := (mul_one ε).symm
    _ = ∑ idx : Fin (m + 1) → Fin n, ε * ∏ s : Fin (m + 1), x (idx s) := by
        rw [← Finset.mul_sum, hsum_pow]
    _ ≤ ∑ idx : Fin (m + 1) → Fin n,
          (B (Fin.cons i idx) + ε) * ∏ s : Fin (m + 1), x (idx s) := by
        refine Finset.sum_le_sum fun idx _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (by linarith [hB (Fin.cons i idx)])
          (Finset.prod_nonneg fun s _ ↦ hx.1 (idx s))
    _ = contract (perturbAllOnes B ε) x i := by
        simp [contract_apply_succ, perturbAllOnes_apply]

/-- For every nonnegative tensor $B \ge 0$ of order $m + 2$ on $\mathrm{Fin}\,n$ (`[NeZero n]`) and
every $\varepsilon > 0$, the strictly positive perturbation $B + \varepsilon \mathcal{J}_{m+2}$
admits a strictly positive $H$-eigenpair $(\lambda_\varepsilon, \mathbf{u}_\varepsilon)$ with
$\mathbf{u}_\varepsilon \in \Delta_{n-1}$. -/
theorem exists_pos_isEigenvector_perturbAllOnes {m n : ℕ} [NeZero n]
    {B : Hypermatrix (m + 2) (Fin n) ℝ} (hB : B.IsNonneg) {ε : ℝ} (hε : 0 < ε) :
    ∃ (lam : ℝ) (u : Fin n → ℝ),
      u ∈ probSimplex n ∧ u ∈ posOrthant (Fin n) ∧
        (perturbAllOnes B ε).IsEigenvector lam u := by
  let p : ℝ := (1 : ℝ) / ((m + 1 : ℕ) : ℝ)
  have hp_pos : 0 < p := by positivity
  let num : (Fin n → ℝ) → Fin n → ℝ := fun x i ↦ max ε (contract (perturbAllOnes B ε) x i) ^ p
  let den : (Fin n → ℝ) → ℝ := fun x ↦ ∑ j : Fin n, num x j
  have hnum_pos : ∀ x i, 0 < num x i := fun x i ↦
    Real.rpow_pos_of_pos (lt_of_lt_of_le hε (le_max_left _ _)) p
  have hden_pos : ∀ x, 0 < den x := fun x ↦
    Finset.sum_pos (fun j _ ↦ hnum_pos x j) Finset.univ_nonempty
  have hcontract_cont : Continuous (fun x : Fin n → ℝ ↦ contract (perturbAllOnes B ε) x) := by
    rw [continuous_pi_iff]
    intro i
    simp only [contract_apply_succ]
    refine continuous_sum _ fun idx _ ↦ Continuous.mul continuous_const ?_
    exact continuous_prod _ fun s _ ↦ continuous_apply (idx s)
  have hnum_cont : Continuous num := by
    rw [continuous_pi_iff]
    intro i
    exact (continuous_const.max ((continuous_apply i).comp hcontract_cont)).rpow_const
      fun _ ↦ Or.inl (lt_of_lt_of_le hε (le_max_left _ _)).ne'
  have hden_cont : Continuous den :=
    continuous_sum _ fun j _ ↦ (continuous_apply j).comp hnum_cont
  let T : (Fin n → ℝ) → Fin n → ℝ := fun x i ↦ num x i / den x
  have hT_cont : Continuous T := by
    rw [continuous_pi_iff]
    intro i
    exact ((continuous_apply i).comp hnum_cont).div hden_cont (fun x ↦ (hden_pos x).ne')
  have hT_maps : Set.MapsTo T (probSimplex n) (probSimplex n) := by
    intro x hx
    refine ⟨fun i ↦ div_nonneg (hnum_pos x i).le (hden_pos x).le, ?_⟩
    simp only [T, ← Finset.sum_div, den]
    exact div_self (hden_pos x).ne'
  obtain ⟨u, hu_mem, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (isCompact_probSimplex n) (convex_probSimplex n) (probSimplex_nonempty (NeZero.pos n))
    hT_cont.continuousOn hT_maps
  have hu_pos : u ∈ posOrthant (Fin n) := fun i ↦ by
    rw [← congrFun hfix i]
    exact div_pos (hnum_pos u i) (hden_pos u)
  have hmax_eq : ∀ i, max ε (contract (perturbAllOnes B ε) u i) =
      contract (perturbAllOnes B ε) u i := fun i ↦
    max_eq_right (contract_perturbAllOnes_ge_of_mem_probSimplex hB (ε := ε) hu_mem i)
  let lam : ℝ := (den u) ^ (m + 1)
  have hlam_pos : 0 < lam := pow_pos (hden_pos u) _
  have hm21 : m + 2 - 1 = m + 1 := by omega
  refine ⟨lam, u, hu_mem, hu_pos, fun h0 ↦ (hu_pos 0).ne' (congrFun h0 0), ?_⟩
  ext i
  have hui : num u i = u i * den u := by
    have h1 : num u i / den u = u i := congrFun hfix i
    exact (div_eq_iff (hden_pos u).ne').mp h1
  have hpow_i : (num u i) ^ (m + 1) = contract (perturbAllOnes B ε) u i := by
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hge := contract_perturbAllOnes_ge_of_mem_probSimplex hB (ε := ε) hu_mem i
    have hnn : 0 ≤ contract (perturbAllOnes B ε) u i := le_trans hε.le hge
    simp only [num, hmax_eq i, p, ← Real.rpow_natCast, ← Real.rpow_mul hnn,
      one_div_mul_cancel hm1_ne, Real.rpow_one]
  simp only [Pi.smul_apply, smul_eq_mul, powVec_apply, lam, hm21]
  rw [← hpow_i, hui, mul_pow, mul_comm]

/-- **Characterization of strong $\mathcal{M}$-tensors**: every strong $\mathcal{M}$-tensor
$\mathcal{A}$ of order $m + 2$ on $\mathrm{Fin}\,n$ (`[NeZero n]`) admits a strictly positive
vector $\mathbf{u} \in \mathbb{R}_{++}^n$ such that $\mathcal{A}\mathbf{u}^{m+1} \in
\mathbb{R}_{++}^n$. -/
theorem IsStrongMTensor.exists_contract_posOrthant {m n : ℕ} [NeZero n]
    {A : Hypermatrix (m + 2) (Fin n) ℝ} (hA : IsStrongMTensor A) :
    ∃ u : Fin n → ℝ, u ∈ posOrthant (Fin n) ∧ contract A u ∈ posOrthant (Fin n) := by
  rcases hA with ⟨_, B, η, hB, hη_pos, hρ_lt, rfl⟩
  have h_exists_small : ∃ k : ℕ,
      ∃ (lam : ℝ) (u : Fin n → ℝ),
        u ∈ posOrthant (Fin n) ∧
          (perturbAllOnes B (1 / ((k + 1 : ℕ) : ℝ))).IsEigenvector lam u ∧ lam < η := by
    by_contra hall
    push Not at hall
    let eps : ℕ → ℝ := fun k ↦ 1 / ((k + 1 : ℕ) : ℝ)
    have heps_pos : ∀ k, 0 < eps k := fun k ↦ by positivity
    have hpair : ∀ k : ℕ, ∃ p : ℝ × (Fin n → ℝ),
        p.2 ∈ probSimplex n ∧ p.2 ∈ posOrthant (Fin n) ∧
          (perturbAllOnes B (eps k)).IsEigenvector p.1 p.2 ∧ η ≤ p.1 := by
      intro k
      obtain ⟨lam, u, hu_simp, hu_pos, heig⟩ :=
        exists_pos_isEigenvector_perturbAllOnes hB (heps_pos k)
      exact ⟨(lam, u), hu_simp, hu_pos, heig, hall k lam u hu_pos heig⟩
    choose seq hseq_simp hseq_pos hseq_eig hseq_ge using hpair
    let M : ℝ := ∑ idx : Fin (m + 2) → Fin n, (B idx + 1)
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun idx _ ↦ by linarith [hB idx]
    have hseq_mem : ∀ k : ℕ, seq k ∈ Set.Icc η M ×ˢ probSimplex n := by
      intro k
      refine ⟨⟨hseq_ge k, ?_⟩, hseq_simp k⟩
      have hnorm := norm_le_sum_abs_of_isEigenvector_toComplex (Nat.succ_pos _)
        (hseq_eig k).toComplex
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hη_pos.le.trans (hseq_ge k))]
        at hnorm
      refine hnorm.trans (Finset.sum_le_sum fun idx _ ↦ ?_)
      have heps_le1 : eps k ≤ 1 := by
        dsimp only [eps]
        rw [div_le_one (by positivity)]
        exact_mod_cast Nat.succ_pos k
      have hnn : 0 ≤ perturbAllOnes B (eps k) idx := by
        rw [perturbAllOnes_apply]; linarith [hB idx, heps_pos k]
      rw [abs_of_nonneg hnn, perturbAllOnes_apply]
      linarith
    obtain ⟨⟨lamStar, uStar⟩, ⟨hlam_icc, huStar_simp⟩, φ, hφ_mono, hφ_lim⟩ :=
      ((isCompact_Icc.prod (isCompact_probSimplex n)).tendsto_subseq hseq_mem)
    have hlim_lam : Tendsto (fun k ↦ (seq (φ k)).1) atTop (𝓝 lamStar) :=
      (continuous_fst.tendsto _).comp hφ_lim
    have hlim_u : Tendsto (fun k ↦ (seq (φ k)).2) atTop (𝓝 uStar) :=
      (continuous_snd.tendsto _).comp hφ_lim
    have heps_tendsto : Tendsto (fun k ↦ eps (φ k)) atTop (𝓝 0) := by
      have h0 : Tendsto eps atTop (𝓝 0) := by
        simpa [eps] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact h0.comp hφ_mono.tendsto_atTop
    have huStar_ne : uStar ≠ 0 := by
      intro h0
      have hsum := huStar_simp.2
      simp [h0] at hsum
    have heig_star : B.IsEigenvector lamStar uStar := by
      refine ⟨huStar_ne, ?_⟩
      ext i
      have h1 : Tendsto (fun k ↦ contract (perturbAllOnes B (eps (φ k))) (seq (φ k)).2 i)
          atTop (𝓝 (contract B uStar i)) := by
        simp only [contract_apply_succ, perturbAllOnes_apply]
        refine tendsto_sum _ fun idx _ ↦ Tendsto.mul ?_ ?_
        · simpa using tendsto_const_nhds.add heps_tendsto
        · exact tendsto_prod _ fun s _ ↦ (continuous_apply (idx s)).continuousAt.tendsto.comp hlim_u
      have h2 : Tendsto (fun k ↦ ((seq (φ k)).1 • powVec (m + 1) (seq (φ k)).2) i)
          atTop (𝓝 ((lamStar • powVec (m + 1) uStar) i)) := by
        simp only [Pi.smul_apply, smul_eq_mul, powVec_apply]
        exact hlim_lam.mul (((continuous_apply i).continuousAt.tendsto.comp hlim_u).pow _)
      have heq_k : (fun k ↦ contract (perturbAllOnes B (eps (φ k))) (seq (φ k)).2 i) =
          (fun k ↦ ((seq (φ k)).1 • powVec (m + 1) (seq (φ k)).2) i) := funext fun k ↦
        congrFun (hseq_eig (φ k)).2 i
      rw [heq_k] at h1
      exact tendsto_nhds_unique h1 h2
    have hlam_le_ρ : lamStar ≤ B.spectralRadius := by
      have hnorm := norm_le_spectralRadius (Nat.succ_pos _) heig_star.isEigenvalue.toComplex
      simpa [abs_of_nonneg (hη_pos.le.trans hlam_icc.1)] using hnorm
    linarith [hlam_icc.1]
  obtain ⟨k, lam, u, hu_pos, heig, hlam_lt⟩ := h_exists_small
  refine ⟨u, hu_pos, fun i ↦ ?_⟩
  rw [contract_sub, contract_smul_left, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hunit_i : contract (unitTensor (m + 2) (Fin n)) u i = u i ^ (m + 1) := by
    have h1 := congrFun
      (contract_mode1Mul_unitTensor (k := m + 1) (1 : Matrix (Fin n) (Fin n) ℝ) u) i
    rw [one_mode1Mul, Matrix.one_mulVec, powVec_apply] at h1
    exact h1
  rw [hunit_i]
  have hBu_le : contract B u i ≤ contract (perturbAllOnes B (1 / ((k + 1 : ℕ) : ℝ))) u i := by
    refine contract_mono (fun idx ↦ ?_) (fun j ↦ (hu_pos j).le) i
    rw [perturbAllOnes_apply]
    linarith [show (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) by positivity]
  have heig_i : contract (perturbAllOnes B (1 / ((k + 1 : ℕ) : ℝ))) u i = lam * u i ^ (m + 1) := by
    simpa [Pi.smul_apply, smul_eq_mul, powVec_apply] using congrFun heig.2 i
  have hupow : 0 < u i ^ (m + 1) := pow_pos (hu_pos i) _
  nlinarith

end PerronPerturbation

/-! ### 3. Remark (Section 2): Splitting convergence and eigenvalue positivity -/

section RemarkEquivalences

/-- **Remark (Section 2)**: Every weak regular splitting $\mathcal{A} = \mathcal{E} - \mathcal{F}$
of a strong $\mathcal{M}$-tensor $\mathcal{A}$ is convergent ($\rho(M(\mathcal{E})^{-1}\mathcal{F})
< 1$). -/
theorem IsStrongMTensor.isConvergentSplitting_of_isWeakRegularSplitting {m n : ℕ} [NeZero n]
    {A E F : Hypermatrix (m + 2) (Fin n) ℝ} (hA : IsStrongMTensor A)
    (hsplit : IsWeakRegularSplitting A E F) :
    IsConvergentSplitting A E F := by
  refine ⟨hsplit.1, ?_⟩
  obtain ⟨u, hu_pos, hAu_pos⟩ := hA.exists_contract_posOrthant
  have hinv_unit : IsUnit (majorizationMatrix E)⁻¹ :=
    (Matrix.isUnit_nonsing_inv_iff).mpr hsplit.1.2.2
  have hMAu_pos : (majorizationMatrix E)⁻¹ *ᵥ contract A u ∈ posOrthant (Fin n) :=
    mulVec_mem_posOrthant_of_isUnit_of_nonneg hinv_unit hsplit.2.1 hAu_pos
  refine spectralRadius_lt_of_contract_lt_powVec hsplit.2.2 hu_pos fun i ↦ ?_
  have hAEF : A = E - F := hsplit.1.1
  have hEu : contract E u = majorizationMatrix E *ᵥ powVec (m + 1) u := by
    conv_lhs => rw [hsplit.1.2.1]
    exact contract_mode1Mul_unitTensor _ _
  have hFu : contract F u = majorizationMatrix E *ᵥ powVec (m + 1) u - contract A u := by
    rw [hAEF, contract_sub, hEu, sub_sub_cancel]
  have hmul : contract (mode1Mul (majorizationMatrix E)⁻¹ F) u =
      powVec (m + 1) u - (majorizationMatrix E)⁻¹ *ᵥ contract A u := by
    rw [contract_mode1Mul, hFu, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hsplit.1.2.2),
      Matrix.one_mulVec]
  have hi := congrFun hmul i
  simp only [Pi.sub_apply, powVec_apply, one_mul] at hi ⊢
  linarith [hMAu_pos i]

/-- **Remark (Section 2)**: Every complex eigenvalue $\mu$ of a strong $\mathcal{M}$-tensor
$\mathcal{A}$ has strictly positive real part $\mathrm{Re}(\mu) > 0$. -/
theorem IsStrongMTensor.re_pos_of_isEigenvalue {m n : ℕ} [NeZero n]
    {A : Hypermatrix (m + 2) (Fin n) ℝ} (hA : IsStrongMTensor A)
    {μ : ℂ} (hμ : IsEigenvalue (R := ℂ) (toComplex A) μ) :
    0 < μ.re := by
  obtain ⟨u, hu_pos, hAu_pos⟩ := hA.exists_contract_posOrthant
  obtain ⟨z, hz_ne, hz_eig⟩ := hμ
  have hex : ∃ i : Fin n, z i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hz_ne (funext hall)
  obtain ⟨i₁, hi₁⟩ := hex
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin n ↦ ‖z j‖ / u j) ⟨i₁, Finset.mem_univ i₁⟩
  set t : ℝ := ‖z i₀‖ / u i₀
  have ht_pos : 0 < t := lt_of_lt_of_le
    (div_pos (norm_pos_iff.mpr hi₁) (hu_pos i₁)) (hmax i₁ (Finset.mem_univ i₁))
  have hz_le : ∀ j : Fin n, ‖z j‖ ≤ t * u j := fun j ↦
    (div_le_iff₀ (hu_pos j)).mp (hmax j (Finset.mem_univ j))
  have hzi₀ : ‖z i₀‖ = t * u i₀ := (div_mul_cancel₀ _ (hu_pos i₀).ne').symm
  have hm21 : m + 2 - 1 = m + 1 := by omega
  have hdiag_eq : (A (fun _ : Fin (m + 2) ↦ i₀) : ℂ) * z i₀ ^ (m + 1) - μ * z i₀ ^ (m + 1) =
      -∑ idx ∈ Finset.univ.erase (fun _ : Fin (m + 1) ↦ i₀),
        (A (Fin.cons i₀ idx) : ℂ) * ∏ s : Fin (m + 1), z (idx s) := by
    have heq := congrFun hz_eig i₀
    simp only [contract_apply_succ, toComplex_apply, Pi.smul_apply, smul_eq_mul,
      powVec_apply, hm21] at heq
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin (m + 1) ↦ i₀))] at heq
    have hconst : (Fin.cons i₀ (fun _ : Fin (m + 1) ↦ i₀) : Fin (m + 2) → Fin n) =
        fun _ ↦ i₀ := funext fun s ↦ Fin.cases rfl (fun _ ↦ rfl) s
    rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at heq
    calc (A (fun _ : Fin (m + 2) ↦ i₀) : ℂ) * z i₀ ^ (m + 1) - μ * z i₀ ^ (m + 1)
        = ((A (fun _ : Fin (m + 2) ↦ i₀) : ℂ) * z i₀ ^ (m + 1) +
            ∑ idx ∈ Finset.univ.erase (fun _ : Fin (m + 1) ↦ i₀),
              (A (Fin.cons i₀ idx) : ℂ) * ∏ s : Fin (m + 1), z (idx s)) -
            μ * z i₀ ^ (m + 1) -
            ∑ idx ∈ Finset.univ.erase (fun _ : Fin (m + 1) ↦ i₀),
              (A (Fin.cons i₀ idx) : ℂ) * ∏ s : Fin (m + 1), z (idx s) := by ring
      _ = -∑ idx ∈ Finset.univ.erase (fun _ : Fin (m + 1) ↦ i₀),
            (A (Fin.cons i₀ idx) : ℂ) * ∏ s : Fin (m + 1), z (idx s) := by rw [heq]; ring
  have hoff_norm :
      ‖(A (fun _ : Fin (m + 2) ↦ i₀) : ℂ) * z i₀ ^ (m + 1) - μ * z i₀ ^ (m + 1)‖ ≤
        ∑ idx ∈ Finset.univ.erase (fun _ : Fin (m + 1) ↦ i₀),
          (-A (Fin.cons i₀ idx)) * (t ^ (m + 1) * ∏ s : Fin (m + 1), u (idx s)) := by
    rw [hdiag_eq, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun idx hidx ↦ ?_)
    have hne_const : ∃ s : Fin (m + 1), idx s ≠ i₀ := by
      by_contra hall
      push Not at hall
      exact (Finset.mem_erase.mp hidx).1 (funext hall)
    obtain ⟨s₀, hs₀⟩ := hne_const
    have hA_nonpos : A (Fin.cons i₀ idx) ≤ 0 :=
      hA.1 (Fin.cons i₀ idx) ⟨0, s₀.succ, by simpa using hs₀.symm⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hA_nonpos, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (neg_nonneg.mpr hA_nonpos)
    calc (∏ s : Fin (m + 1), ‖z (idx s)‖)
        ≤ ∏ s : Fin (m + 1), (t * u (idx s)) :=
          prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ norm_nonneg _)
            (fun s _ ↦ hz_le (idx s))
      _ = t ^ (m + 1) * ∏ s : Fin (m + 1), u (idx s) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum_Au :
      A (fun _ : Fin (m + 2) ↦ i₀) * u i₀ ^ (m + 1) -
        (∑ idx ∈ Finset.univ.erase (fun _ : Fin (m + 1) ↦ i₀),
          (-A (Fin.cons i₀ idx)) * ∏ s : Fin (m + 1), u (idx s)) =
      contract A u i₀ := by
    rw [contract_apply_succ,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin (m + 1) ↦ i₀))]
    have hconst : (Fin.cons i₀ (fun _ : Fin (m + 1) ↦ i₀) : Fin (m + 2) → Fin n) =
        fun _ ↦ i₀ := funext fun s ↦ Fin.cases rfl (fun _ ↦ rfl) s
    rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring
  have hznorm_pow : ‖z i₀ ^ (m + 1)‖ = t ^ (m + 1) * u i₀ ^ (m + 1) := by
    rw [norm_pow, hzi₀, mul_pow]
  have hpos_prod : 0 < t ^ (m + 1) * u i₀ ^ (m + 1) :=
    mul_pos (pow_pos ht_pos _) (pow_pos (hu_pos i₀) _)
  have hre_le_norm :
      (A (fun _ : Fin (m + 2) ↦ i₀) - μ.re) * (t ^ (m + 1) * u i₀ ^ (m + 1)) ≤
        ‖(A (fun _ : Fin (m + 2) ↦ i₀) : ℂ) * z i₀ ^ (m + 1) - μ * z i₀ ^ (m + 1)‖ := by
    rw [← sub_mul, norm_mul, hznorm_pow]
    refine mul_le_mul_of_nonneg_right ?_ hpos_prod.le
    have hre : ((A (fun _ : Fin (m + 2) ↦ i₀) : ℂ) - μ).re =
        A (fun _ : Fin (m + 2) ↦ i₀) - μ.re := by simp
    rw [← hre]
    exact Complex.re_le_norm _
  rw [sub_mul] at hre_le_norm
  have hsum_factor :
      (∑ idx ∈ Finset.univ.erase (fun _ : Fin (m + 1) ↦ i₀),
        (-A (Fin.cons i₀ idx)) * (t ^ (m + 1) * ∏ s : Fin (m + 1), u (idx s))) =
      t ^ (m + 1) * ∑ idx ∈ Finset.univ.erase (fun _ : Fin (m + 1) ↦ i₀),
        (-A (Fin.cons i₀ idx)) * ∏ s : Fin (m + 1), u (idx s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ by ring
  have hfinal : μ.re * (t ^ (m + 1) * u i₀ ^ (m + 1)) ≥ t ^ (m + 1) * contract A u i₀ := by
    have h2 : t ^ (m + 1) * contract A u i₀ =
        A (fun _ : Fin (m + 2) ↦ i₀) * (t ^ (m + 1) * u i₀ ^ (m + 1)) -
          t ^ (m + 1) * ∑ idx ∈ Finset.univ.erase (fun _ : Fin (m + 1) ↦ i₀),
            (-A (Fin.cons i₀ idx)) * ∏ s : Fin (m + 1), u (idx s) := by
      rw [← hsum_Au]; ring
    linarith [hre_le_norm, hoff_norm, hsum_factor]
  exact pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos (pow_pos ht_pos _) (hAu_pos i₀)) hfinal)
    hpos_prod.le

/-- **Remark (Section 2)**: Every $H$-eigenvalue (real eigenvalue) of a strong
$\mathcal{M}$-tensor is strictly positive. -/
theorem IsStrongMTensor.pos_of_isRealEigenvalue {m n : ℕ} [NeZero n]
    {A : Hypermatrix (m + 2) (Fin n) ℝ} (hA : IsStrongMTensor A)
    {μ : ℝ} (hμ : A.IsEigenvalue μ) : 0 < μ := by
  have h := hA.re_pos_of_isEigenvalue hμ.toComplex
  simpa using h

end RemarkEquivalences

/-! ### 4. Lemma 2.3 and Lemma 2.4: Positive solvability -/

section PositiveSolvability

private lemma le_of_isZTensor_of_contract_eq {m n : ℕ} [NeZero n]
    {A : Hypermatrix (m + 2) (Fin n) ℝ} (hZ : IsZTensor A)
    {b x y : Fin n → ℝ} (hb : b ∈ posOrthant (Fin n))
    (hx_pos : x ∈ posOrthant (Fin n)) (hy_pos : y ∈ posOrthant (Fin n))
    (hx_sol : contract A x = b) (hy_sol : contract A y = b) :
    ∀ i : Fin n, x i ≤ y i := by
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin n ↦ x i / y i) Finset.univ_nonempty
  set t : ℝ := x i₀ / y i₀
  have ht_pos : 0 < t := div_pos (hx_pos i₀) (hy_pos i₀)
  have hx_le : ∀ j : Fin n, x j ≤ t * y j := fun j ↦
    (div_le_iff₀ (hy_pos j)).mp (hmax j (Finset.mem_univ j))
  have hxi₀ : x i₀ = t * y i₀ := (div_mul_cancel₀ _ (hy_pos i₀).ne').symm
  by_cases ht1 : t ≤ 1
  · exact fun i ↦ (hx_le i).trans (mul_le_of_le_one_left (hy_pos i).le ht1)
  · push Not at ht1
    exfalso
    have hcomp : contract A x i₀ ≥ t ^ (m + 1) * contract A y i₀ := by
      simp only [contract_apply_succ,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin (m + 1) ↦ i₀))]
      have hconst : (Fin.cons i₀ (fun _ : Fin (m + 1) ↦ i₀) : Fin (m + 2) → Fin n) =
          fun _ ↦ i₀ := funext fun s ↦ Fin.cases rfl (fun _ ↦ rfl) s
      rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hxi₀, mul_pow, mul_add,
        Finset.mul_sum]
      have hdiag_eq : A (fun _ : Fin (m + 2) ↦ i₀) * (t ^ (m + 1) * y i₀ ^ (m + 1)) =
          t ^ (m + 1) * (A (fun _ : Fin (m + 2) ↦ i₀) * y i₀ ^ (m + 1)) := by ring
      rw [hdiag_eq]
      refine add_le_add ?_ (Finset.sum_le_sum fun idx hidx ↦ ?_)
      · simp
      have hne_const : ∃ s : Fin (m + 1), idx s ≠ i₀ := by
        by_contra hall
        push Not at hall
        exact (Finset.mem_erase.mp hidx).1 (funext hall)
      obtain ⟨s₀, hs₀⟩ := hne_const
      have hA_nonpos : A (Fin.cons i₀ idx) ≤ 0 :=
        hZ (Fin.cons i₀ idx) ⟨0, s₀.succ, by simpa using hs₀.symm⟩
      have hprod_le : (∏ s : Fin (m + 1), x (idx s)) ≤
          t ^ (m + 1) * ∏ s : Fin (m + 1), y (idx s) := by
        calc (∏ s : Fin (m + 1), x (idx s))
            ≤ ∏ s : Fin (m + 1), (t * y (idx s)) :=
              prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ (hx_pos _).le)
                (fun s _ ↦ hx_le (idx s))
          _ = t ^ (m + 1) * ∏ s : Fin (m + 1), y (idx s) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hmul_eq : t ^ (m + 1) * (A (Fin.cons i₀ idx) * ∏ s : Fin (m + 1), y (idx s)) =
          A (Fin.cons i₀ idx) * (t ^ (m + 1) * ∏ s : Fin (m + 1), y (idx s)) := by ring
      rw [hmul_eq]
      exact mul_le_mul_of_nonpos_left hprod_le hA_nonpos
    rw [congrFun hx_sol i₀, congrFun hy_sol i₀] at hcomp
    have ht_pow : 1 < t ^ (m + 1) := one_lt_pow₀ ht1 (by omega)
    nlinarith [hb i₀]

/-- Diagonal matrix of an order-$(m + 2)$ tensor $\mathcal{A}$, defined by
$D_{ii} = a_{i \cdots i}$ and $D_{ij} = 0$ for $i \ne j$. -/
@[nolint defsWithUnderscore]
def diagPart {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ A (fun _ : Fin (m + 2) ↦ i)

/-- Definitional unfolding of `diagPart`. -/
lemma diagPart_def {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) :
    diagPart A = Matrix.diagonal fun i : Fin n ↦ A (fun _ : Fin (m + 2) ↦ i) := by
  rfl

/-- Entrywise evaluation of `diagPart`. -/
@[simp, grind =]
lemma diagPart_apply {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) (i j : Fin n) :
    diagPart A i j = if i = j then A (fun _ : Fin (m + 2) ↦ i) else 0 :=
  Matrix.diagonal_apply (fun i : Fin n ↦ A (fun _ : Fin (m + 2) ↦ i)) i j

/-- Diagonal tensor $\mathcal{D} = D \mathcal{I}_{m+2}$ of an order-$(m + 2)$ tensor. -/
@[nolint defsWithUnderscore]
def diagTensorPart {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) :
    Hypermatrix (m + 2) (Fin n) ℝ :=
  mode1Mul (diagPart A) (unitTensor (m + 2) (Fin n))

/-- Definitional unfolding of `diagTensorPart`. -/
lemma diagTensorPart_def {m n : ℕ} (A : Hypermatrix (m + 2) (Fin n) ℝ) :
    diagTensorPart A = mode1Mul (diagPart A) (unitTensor (m + 2) (Fin n)) := by
  rfl

/-- Every strong $\mathcal{M}$-tensor admits the regular Jacobi splitting
$\mathcal{A} = \mathcal{D} - (\mathcal{D} - \mathcal{A})$. -/
theorem IsStrongMTensor.isRegularSplitting_jacobi {m n : ℕ} [NeZero n]
    {A : Hypermatrix (m + 2) (Fin n) ℝ} (hA : IsStrongMTensor A) :
    IsRegularSplitting A (diagTensorPart A) (diagTensorPart A - A) := by
  obtain ⟨u, hu_pos, hAu_pos⟩ := hA.exists_contract_posOrthant
  have hdiag_pos : ∀ i : Fin n, 0 < A (fun _ : Fin (m + 2) ↦ i) := by
    intro i
    have hAu := hAu_pos i
    rw [contract_apply_succ,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin (m + 1) ↦ i))] at hAu
    have hconst : (Fin.cons i (fun _ : Fin (m + 1) ↦ i) : Fin (m + 2) → Fin n) =
        fun _ ↦ i := funext fun s ↦ Fin.cases rfl (fun _ ↦ rfl) s
    rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hAu
    have hoff_nonpos : ∑ idx ∈ Finset.univ.erase (fun _ : Fin (m + 1) ↦ i),
        A (Fin.cons i idx) * ∏ s : Fin (m + 1), u (idx s) ≤ 0 := by
      refine Finset.sum_nonpos fun idx hidx ↦ ?_
      have hne_const : ∃ s : Fin (m + 1), idx s ≠ i := by
        by_contra hall
        push Not at hall
        exact (Finset.mem_erase.mp hidx).1 (funext hall)
      obtain ⟨s₀, hs₀⟩ := hne_const
      exact mul_nonpos_of_nonpos_of_nonneg (hA.1 (Fin.cons i idx)
        ⟨0, s₀.succ, by simpa using hs₀.symm⟩)
        (Finset.prod_nonneg fun s _ ↦ (hu_pos (idx s)).le)
    have hmul_pos : 0 < A (fun _ : Fin (m + 2) ↦ i) * u i ^ (m + 1) := by linarith
    exact pos_of_mul_pos_left hmul_pos (pow_nonneg (hu_pos i).le _)
  have hD_unit : IsUnit (diagPart A) := by
    rw [Matrix.isUnit_iff_isUnit_det, diagPart, Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hdiag_pos i).ne')
  have hMD : majorizationMatrix (diagTensorPart A) = diagPart A :=
    majorizationMatrix_mode1Mul_unitTensor _
  refine ⟨⟨(sub_sub_self _ _).symm, ?_⟩, ?_, ?_⟩
  · rw [isLeftNonsingular_iff, hMD]
    exact ⟨rfl, hD_unit⟩
  · rw [hMD]
    have hD_inv : (diagPart A)⁻¹ = Matrix.diagonal fun i : Fin n ↦ (A (fun _ ↦ i))⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.mul_diagonal, mul_inv_cancel₀ (hdiag_pos i).ne']
      · simp [Matrix.mul_diagonal, hij]
    rw [hD_inv]
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [inv_nonneg.mpr (hdiag_pos i).le]
    · simp [hij]
  · intro idx
    rw [Pi.sub_apply, sub_nonneg, ← Fin.cons_self_tail idx, diagTensorPart, mode1Mul_apply_cons,
      diagPart]
    by_cases hall : ∀ s : Fin (m + 2), idx s = idx 0
    · have hidx_eq : Fin.cons (idx 0) (Fin.tail idx) = fun _ ↦ idx 0 := by
        rw [Fin.cons_self_tail]; exact funext hall
      rw [Finset.sum_eq_single (idx 0)]
      · simp [Matrix.diagonal_apply_eq, hidx_eq]
      · intro j _ hji
        simp [Matrix.diagonal_apply_ne _ hji.symm]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · push Not at hall
      obtain ⟨s₀, hs₀⟩ := hall
      have hsum0 : (∑ j : Fin n,
          Matrix.diagonal (fun i ↦ A (fun _ ↦ i)) (idx 0) j *
            unitTensor (m + 2) (Fin n) (Fin.cons j (Fin.tail idx))) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hj : j = idx 0
        · subst hj
          rw [Fin.cons_self_tail, unitTensor_apply_of_pos (Nat.succ_pos _), ite_eq_right_iff.mpr]
          · simp
          · intro h; exact absurd (h s₀) hs₀
        · rw [Matrix.diagonal_apply_ne _ (Ne.symm hj), zero_mul]
      rw [hsum0, Fin.cons_self_tail]
      exact hA.1 idx ⟨s₀, 0, hs₀⟩

/-- **Lemma 2.3** (`\cite{wei2}`): For a strong $\mathcal{M}$-tensor $\mathcal{A}$ of
order $m + 2$ on $\mathrm{Fin}\,n$ (`[NeZero n]`) and $\mathbf{b} \in \mathbb{R}_{++}^n$, the
multilinear system $\mathcal{A}\mathbf{x}^{m+1} = \mathbf{b}$ has a unique positive solution
$\mathbf{x}^* \in \mathbb{R}_{++}^n$. -/
theorem existsUnique_pos_solution_of_isStrongMTensor {m n : ℕ} [NeZero n]
    {A : Hypermatrix (m + 2) (Fin n) ℝ} (hA : IsStrongMTensor A)
    {b : Fin n → ℝ} (hb : b ∈ posOrthant (Fin n)) :
    ∃! x : Fin n → ℝ, x ∈ posOrthant (Fin n) ∧ contract A x = b := by
  obtain ⟨u, hu_pos, hAu_pos⟩ := hA.exists_contract_posOrthant
  have hjac := hA.isRegularSplitting_jacobi.isWeakRegularSplitting
  set E := diagTensorPart A
  set F := diagTensorPart A - A
  set g := tsmStep E F b
  let r_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n ↦ b i / contract A u i)
  let r_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ b i / contract A u i)
  have hr_min_pos : 0 < r_min := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact div_pos (hb i) (hAu_pos i)
  have hr_le : r_min ≤ r_max :=
    le_trans (Finset.inf'_le (f := fun i : Fin n ↦ b i / contract A u i) (Finset.mem_univ 0))
      (Finset.le_sup' (f := fun i : Fin n ↦ b i / contract A u i) (Finset.mem_univ 0))
  have hr_max_pos : 0 < r_max := lt_of_lt_of_le hr_min_pos hr_le
  let c₁ : ℝ := r_min ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))
  let c₂ : ℝ := r_max ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))
  have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos hr_min_pos _
  have hc₁_le_c₂ : c₁ ≤ c₂ := Real.rpow_le_rpow hr_min_pos.le hr_le (by positivity)
  let x₀ : Fin n → ℝ := c₁ • u
  let y₀ : Fin n → ℝ := c₂ • u
  have hx₀_pos : x₀ ∈ posOrthant (Fin n) := fun i ↦ mul_pos hc₁_pos (hu_pos i)
  have hx₀_le_y₀ : ∀ i, x₀ i ≤ y₀ i := fun i ↦
    mul_le_mul_of_nonneg_right hc₁_le_c₂ (hu_pos i).le
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm21 : m + 2 - 1 = m + 1 := by omega
  have hx₀_sub : ∀ i, contract A x₀ i ≤ b i := by
    intro i
    have hhom := congrFun (contract_smul_right (Nat.succ_pos _) A c₁ u) i
    simp only [Pi.smul_apply, smul_eq_mul, hm21] at hhom
    have hc1_pow : c₁ ^ (m + 1) = r_min := by
      simp only [c₁, ← Real.rpow_natCast, ← Real.rpow_mul hr_min_pos.le,
        one_div_mul_cancel hm1_ne, Real.rpow_one]
    rw [hhom, hc1_pow]
    have hle : r_min ≤ b i / contract A u i :=
      Finset.inf'_le (f := fun j : Fin n ↦ b j / contract A u j) (Finset.mem_univ i)
    exact (le_div_iff₀ (hAu_pos i)).mp hle
  have hy₀_sup : ∀ i, b i ≤ contract A y₀ i := by
    intro i
    have hhom := congrFun (contract_smul_right (Nat.succ_pos _) A c₂ u) i
    simp only [Pi.smul_apply, smul_eq_mul, hm21] at hhom
    have hc2_pow : c₂ ^ (m + 1) = r_max := by
      simp only [c₂, ← Real.rpow_natCast, ← Real.rpow_mul hr_max_pos.le,
        one_div_mul_cancel hm1_ne, Real.rpow_one]
    rw [hhom, hc2_pow]
    have hle : b i / contract A u i ≤ r_max :=
      Finset.le_sup' (f := fun j : Fin n ↦ b j / contract A u j) (Finset.mem_univ i)
    exact (div_le_iff₀ (hAu_pos i)).mp hle
  have hx₀_le_gx₀ : ∀ i, x₀ i ≤ g x₀ i := by
    have hME_inv_nn := hjac.2.1
    have hEx₀ : contract E x₀ = majorizationMatrix E *ᵥ powVec (m + 1) x₀ := by
      conv_lhs => rw [hjac.1.2.1]
      exact contract_mode1Mul_unitTensor (k := m + 1) _ _
    have hFx₀_ge : ∀ l, (majorizationMatrix E *ᵥ powVec (m + 1) x₀) l ≤ contract F x₀ l + b l := by
      intro l
      have hEx₀_l := congrFun hEx₀ l
      have hsub_l := hx₀_sub l
      have hAsub : contract A x₀ l = contract E x₀ l - contract F x₀ l := by
        rw [hjac.1.1, contract_sub, Pi.sub_apply]
      rw [hAsub, hEx₀_l] at hsub_l
      linarith
    have hinner : powVec (m + 1) x₀ ≤ (majorizationMatrix E)⁻¹ *ᵥ (contract F x₀ + b) := by
      intro j
      calc powVec (m + 1) x₀ j
          = ((majorizationMatrix E)⁻¹ *ᵥ (majorizationMatrix E *ᵥ powVec (m + 1) x₀)) j := by
            rw [Matrix.mulVec_mulVec,
              Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hjac.1.2.2),
              Matrix.one_mulVec]
        _ ≤ ((majorizationMatrix E)⁻¹ *ᵥ (contract F x₀ + b)) j := by
            simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
            exact Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hFx₀_ge l) (hME_inv_nn j l)
    have hw_eq : contract (mode1Mul (majorizationMatrix E)⁻¹ F) x₀ + (majorizationMatrix E)⁻¹ *ᵥ b =
        (majorizationMatrix E)⁻¹ *ᵥ (contract F x₀ + b) := by
      rw [contract_mode1Mul, Matrix.mulVec_add]
    intro i
    have hinner_i : powVec (m + 1) x₀ i ≤
        (contract (mode1Mul (majorizationMatrix E)⁻¹ F) x₀ + (majorizationMatrix E)⁻¹ *ᵥ b) i := by
      rw [hw_eq]; exact hinner i
    have h1 := Real.rpow_le_rpow (pow_nonneg (hx₀_pos i).le _)
      hinner_i (by positivity : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ))
    have h2 : rpowVec ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) (powVec (m + 1) x₀) i = x₀ i :=
      congrFun (rpowVec_inv_powVec (Nat.succ_pos m) fun j ↦ (hx₀_pos j).le) i
    dsimp only [g]
    rw [tsmStep_def, rpowVec_apply]
    exact le_trans (le_of_eq h2.symm) h1
  have hgy₀_le_y₀ : ∀ i, g y₀ i ≤ y₀ i := by
    have hy₀_pos : y₀ ∈ posOrthant (Fin n) := fun j ↦
      mul_pos (lt_of_lt_of_le hc₁_pos hc₁_le_c₂) (hu_pos j)
    have hME_inv_nn := hjac.2.1
    have hEy₀ : contract E y₀ = majorizationMatrix E *ᵥ powVec (m + 1) y₀ := by
      conv_lhs => rw [hjac.1.2.1]
      exact contract_mode1Mul_unitTensor (k := m + 1) _ _
    have hFy₀_le : ∀ l, contract F y₀ l + b l ≤ (majorizationMatrix E *ᵥ powVec (m + 1) y₀) l := by
      intro l
      have hEy₀_l := congrFun hEy₀ l
      have hsup_l := hy₀_sup l
      have hAsub : contract A y₀ l = contract E y₀ l - contract F y₀ l := by
        rw [hjac.1.1, contract_sub, Pi.sub_apply]
      rw [hAsub, hEy₀_l] at hsup_l
      linarith
    have hinner : (majorizationMatrix E)⁻¹ *ᵥ (contract F y₀ + b) ≤ powVec (m + 1) y₀ := by
      intro j
      calc ((majorizationMatrix E)⁻¹ *ᵥ (contract F y₀ + b)) j
          ≤ ((majorizationMatrix E)⁻¹ *ᵥ (majorizationMatrix E *ᵥ powVec (m + 1) y₀)) j := by
            simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
            exact Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hFy₀_le l) (hME_inv_nn j l)
        _ = powVec (m + 1) y₀ j := by
            rw [Matrix.mulVec_mulVec,
              Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hjac.1.2.2),
              Matrix.one_mulVec]
    have hw_eq : contract (mode1Mul (majorizationMatrix E)⁻¹ F) y₀ + (majorizationMatrix E)⁻¹ *ᵥ b =
        (majorizationMatrix E)⁻¹ *ᵥ (contract F y₀ + b) := by
      rw [contract_mode1Mul, Matrix.mulVec_add]
    intro i
    have hinner_i : (contract (mode1Mul (majorizationMatrix E)⁻¹ F) y₀ +
        (majorizationMatrix E)⁻¹ *ᵥ b) i ≤ powVec (m + 1) y₀ i := by
      rw [hw_eq]; exact hinner i
    have h1 := Real.rpow_le_rpow
      (tsmStep_inner_nonneg hjac (fun j ↦ (hb j).le) (fun j ↦ (hy₀_pos j).le) i)
      hinner_i (by positivity : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ))
    have h2 : rpowVec ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) (powVec (m + 1) y₀) i = y₀ i :=
      congrFun (rpowVec_inv_powVec (Nat.succ_pos m) fun j ↦ (hy₀_pos j).le) i
    dsimp only [g]
    rw [tsmStep_def, rpowVec_apply]
    exact le_trans h1 (le_of_eq h2)
  let seq : ℕ → Fin n → ℝ := fun k ↦ g^[k] x₀
  have hseq_pair : ∀ k : ℕ,
      (∀ i : Fin n, seq k i ≤ seq (k + 1) i) ∧ (∀ i : Fin n, x₀ i ≤ seq k i) := by
    intro k
    induction k with
    | zero => exact ⟨hx₀_le_gx₀, fun _ ↦ le_rfl⟩
    | succ k ih =>
      refine ⟨fun i ↦ ?_, fun i ↦ le_trans (ih.2 i) (ih.1 i)⟩
      have h1 : seq (k + 1) = g (seq k) := Function.iterate_succ_apply' g k x₀
      have h2 : seq (k + 1 + 1) = g (seq (k + 1)) := Function.iterate_succ_apply' g (k + 1) x₀
      rw [h1, h2]
      have hnn : seq k ∈ nonnegOrthant (Fin n) := fun j ↦ le_trans (hx₀_pos j).le (ih.2 j)
      exact tsmStep_monotoneOn_nonnegOrthant hjac hb hnn ih.1 i
  have hseq_mono : ∀ k : ℕ, ∀ i : Fin n, seq k i ≤ seq (k + 1) i := fun k ↦ (hseq_pair k).1
  have hseq_lower : ∀ k : ℕ, ∀ i : Fin n, x₀ i ≤ seq k i := fun k ↦ (hseq_pair k).2
  have hseq_bdd : ∀ k : ℕ, ∀ i : Fin n, seq k i ≤ y₀ i := by
    intro k
    induction k with
    | zero => exact hx₀_le_y₀
    | succ k ih =>
      intro i
      simp only [seq, Function.iterate_succ_apply']
      have hnn : seq k ∈ nonnegOrthant (Fin n) := fun j ↦
        le_trans (hx₀_pos j).le (hseq_lower k j)
      exact le_trans (tsmStep_monotoneOn_nonnegOrthant hjac hb hnn ih i) (hgy₀_le_y₀ i)
  let xStar : Fin n → ℝ := fun i ↦ ⨆ k : ℕ, seq k i
  have hconv_i : ∀ i : Fin n, Tendsto (fun k ↦ seq k i) atTop (𝓝 (xStar i)) := fun i ↦
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k ↦ hseq_mono k i) ⟨y₀ i, by
      rintro _ ⟨k, rfl⟩; exact hseq_bdd k i⟩
  have hconv : Tendsto seq atTop (𝓝 xStar) := tendsto_pi_nhds.mpr hconv_i
  have hxStar_pos : xStar ∈ posOrthant (Fin n) := fun i ↦
    lt_of_lt_of_le (hx₀_pos i) (le_ciSup ⟨y₀ i, by rintro _ ⟨k, rfl⟩; exact hseq_bdd k i⟩ 0)
  have hg_cont : ContinuousOn g (nonnegOrthant (Fin n)) := by
    rw [continuousOn_pi]
    intro i
    have hinner_cont : Continuous (fun x : Fin n → ℝ ↦
        (contract (mode1Mul (majorizationMatrix E)⁻¹ F) x + (majorizationMatrix E)⁻¹ *ᵥ b) i) := by
      simp only [Pi.add_apply, contract_apply_succ, Matrix.mulVec, dotProduct]
      refine Continuous.add ?_ continuous_const
      refine continuous_sum _ fun idx _ ↦ Continuous.mul continuous_const ?_
      exact continuous_prod _ fun s _ ↦ continuous_apply (idx s)
    refine ContinuousOn.rpow_const hinner_cont.continuousOn ?_
    intro x hx
    left
    have hpos := tsmStep_mem_posOrthant hjac hb hx i
    rw [tsmStep_def, rpowVec_apply] at hpos
    intro h0
    rw [h0, Real.zero_rpow (by positivity)] at hpos
    exact lt_irrefl 0 hpos
  have hseq_nn : ∀ k : ℕ, seq k ∈ nonnegOrthant (Fin n) := fun k i ↦
    le_trans (hx₀_pos i).le (hseq_lower k i)
  have hxStar_nn : xStar ∈ nonnegOrthant (Fin n) := fun i ↦ (hxStar_pos i).le
  have hg_lim : Tendsto (fun k ↦ g (seq k)) atTop (𝓝 (g xStar)) :=
    (hg_cont xStar hxStar_nn).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ hconv (Eventually.of_forall hseq_nn))
  have hg_shift : Tendsto (fun k ↦ g (seq k)) atTop (𝓝 xStar) := by
    have heq : (fun k ↦ g (seq k)) = (fun k ↦ seq (k + 1)) := funext fun k ↦ by
      simp [seq, Function.iterate_succ_apply']
    rw [heq]
    exact hconv.comp (tendsto_add_atTop_nat 1)
  have hfix : g xStar = xStar := tendsto_nhds_unique hg_lim hg_shift
  have hsol : contract A xStar = b :=
    (tsmStep_eq_self_iff_contract_eq hjac (fun i ↦ (hb i).le) hxStar_nn).mp hfix
  refine ⟨xStar, ⟨hxStar_pos, hsol⟩, ?_⟩
  rintro y ⟨hy_pos, hy_sol⟩
  ext i
  exact le_antisymm (le_of_isZTensor_of_contract_eq hA.1 hb hy_pos hxStar_pos hy_sol hsol i)
    (le_of_isZTensor_of_contract_eq hA.1 hb hxStar_pos hy_pos hsol hy_sol i)

/-- **Lemma 2.4** (`\cite{llh}`): For a strong $\mathcal{M}$-tensor $\mathcal{A}$ of
order $m + 2$ on $\mathrm{Fin}\,n$ (`[NeZero n]`) and $\mathbf{b} \in \mathbb{R}_{++}^n$, there
exists $\mathbf{x}_0 \in \mathbb{R}_{++}^n$ such that
$\mathbf{0} < \mathcal{A}\mathbf{x}_0^{m+1} \le \mathbf{b}$ componentwise. -/
theorem exists_pos_subsolution_of_isStrongMTensor {m n : ℕ} [NeZero n]
    {A : Hypermatrix (m + 2) (Fin n) ℝ} (hA : IsStrongMTensor A)
    {b : Fin n → ℝ} (hb : b ∈ posOrthant (Fin n)) :
    ∃ x₀ : Fin n → ℝ,
      x₀ ∈ posOrthant (Fin n) ∧
        (∀ i : Fin n, 0 < contract A x₀ i ∧ contract A x₀ i ≤ b i) := by
  obtain ⟨xStar, ⟨hxStar_pos, hsol⟩, -⟩ := existsUnique_pos_solution_of_isStrongMTensor hA hb
  have hm21 : m + 2 - 1 = m + 1 := by omega
  refine ⟨((1 / 2 : ℝ) • xStar), fun i ↦ mul_pos (by norm_num) (hxStar_pos i), fun i ↦ ?_⟩
  have hhom := congrFun (contract_smul_right (Nat.succ_pos _) A (1 / 2 : ℝ) xStar) i
  simp only [Pi.smul_apply, smul_eq_mul, congrFun hsol i, hm21] at hhom
  rw [hhom]
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
  have hpow_le : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact ⟨mul_pos hpow_pos (hb i), mul_le_of_le_one_left (hb i).le hpow_le⟩

end PositiveSolvability

end Papers.arxiv_2211_10857
