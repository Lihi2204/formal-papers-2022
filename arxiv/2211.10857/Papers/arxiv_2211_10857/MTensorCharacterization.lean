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

public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import Papers.arxiv_2211_10857.MTensorSpectral

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Full Equivalence Characterizations of Strong $\mathcal{M}$-Tensors

Formalization of the Section 2 majorization $\mathcal{M}$-matrix property (`anderson.tex`,
line 202) and full Remark equivalences for $\mathcal{Z}$-tensors (`anderson.tex`,
lines 213–224) from *Restarted Nonnegativity Preserving Tensor Splitting Methods via Relaxed
Anderson Acceleration for Solving Multilinear Systems* (`arXiv:2211.10857`):

- `IsStrongMTensor.isNonsingularMMatrix_majorizationMatrix`: if $\mathcal{A}$ is a strong
  $\mathcal{M}$-tensor, then $M(\mathcal{A})$ is a nonsingular $\mathcal{M}$-matrix.
- `exists_nonneg_isEigenvector_spectralRadius`, `isEigenvalue_spectralRadius_of_isNonneg`:
  weak Perron–Frobenius theorem establishing that every nonnegative hypermatrix $B \ge 0$
  admits a nonnegative $H$-eigenvector for $\rho(B)$.
- `IsZTensor.tfae_isStrongMTensor`: complete equivalence among:
  (1) $\mathcal{A}$ is a strong $\mathcal{M}$-tensor;
  (2) $\mathcal{A}$ admits a convergent regular splitting;
  (3) $\mathcal{A}$ admits a convergent weak regular splitting;
  (4) every regular splitting of $\mathcal{A}$ is convergent;
  (5) every weak regular splitting of $\mathcal{A}$ is convergent;
  (6) every $H$-eigenvalue of $\mathcal{A}$ is strictly positive;
  (7) every complex eigenvalue of $\mathcal{A}$ has strictly positive real part.

## Source correspondence

- Section 2 majorization property (`anderson.tex`, line 202):
  `IsStrongMTensor.isNonsingularMMatrix_majorizationMatrix`.
- Section 2 Remark (`anderson.tex`, lines 213–224):
  `IsZTensor.tfae_isStrongMTensor`, `IsZTensor.isStrongMTensor_iff_forall_isEigenvalue_pos`,
  `IsZTensor.isStrongMTensor_iff_exists_isConvergentSplitting`.
-/

@[expose] public section

namespace Papers.arxiv_2211_10857

open scoped BigOperators Matrix
open Filter Topology Hypermatrix Optimization

private lemma prod_le_prod_of_nonneg' {ι : Type*} (s : Finset ι)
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

private lemma continuous_sum' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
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

private lemma continuous_prod' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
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

private lemma tendsto_sum' {α ι : Type*} {l : Filter α} (s : Finset ι)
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

private lemma tendsto_prod' {α ι : Type*} {l : Filter α} (s : Finset ι)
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

/-! ### 1. Majorization matrix of a strong M-tensor -/

section MajorizationMMatrix

/-- **Section 2 (line 202)**: If $\mathcal{A}$ is a strong $\mathcal{M}$-tensor of order
$m + 2$ on $\mathrm{Fin}\,n$ (`[NeZero n]`), then its majorization matrix $M(\mathcal{A})$ is
a nonsingular $\mathcal{M}$-matrix. -/
theorem IsStrongMTensor.isNonsingularMMatrix_majorizationMatrix {m n : ℕ} [NeZero n]
    {A : Hypermatrix (m + 2) (Fin n) ℝ} (hA : IsStrongMTensor A) :
    (majorizationMatrix A).IsNonsingularMMatrix := by
  obtain ⟨u, hu_pos, hAu_pos⟩ := hA.exists_contract_posOrthant
  let M : Matrix (Fin n) (Fin n) ℝ := majorizationMatrix A
  have hMZ : M.IsZMatrix := hA.1.isZMatrix_majorizationMatrix
  let v : Fin n → ℝ := powVec (m + 1) u
  have hv_pos : ∀ i : Fin n, 0 < v i := fun i ↦ pow_pos (hu_pos i) _
  have hMv_pos : ∀ i : Fin n, 0 < (M *ᵥ v) i := by
    intro i
    let emb : Fin n ↪ (Fin (m + 1) → Fin n) :=
      ⟨fun j _ ↦ j, fun j₁ j₂ h ↦ congrFun h 0⟩
    let s : Finset (Fin (m + 1) → Fin n) := Finset.univ.map emb
    have hemb : ∀ j : Fin n, emb j = fun _ ↦ j := fun _ ↦ rfl
    have hsum_s :
        ∑ t ∈ s, A (Fin.cons i t) * ∏ r : Fin (m + 1), u (t r) = (M *ᵥ v) i := by
      rw [Finset.sum_map]
      simp only [Matrix.mulVec, dotProduct, M, majorizationMatrix_succ_apply, v, powVec_apply, hemb]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsum_sdiff :
        ∑ t ∈ Finset.univ \ s, A (Fin.cons i t) * ∏ r : Fin (m + 1), u (t r) ≤ 0 := by
      refine Finset.sum_nonpos fun t ht ↦ ?_
      have ht_not_s : t ∉ s := (Finset.mem_sdiff.mp ht).2
      have hne_i : ∃ r : Fin (m + 1), t r ≠ i := by
        by_contra hall
        push Not at hall
        exact ht_not_s (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, (funext hall).symm⟩)
      obtain ⟨r₀, hr₀⟩ := hne_i
      have hA_le : A (Fin.cons i t) ≤ 0 :=
        hA.1 (Fin.cons i t) ⟨0, r₀.succ, by simpa using hr₀.symm⟩
      exact mul_nonpos_of_nonpos_of_nonneg hA_le
        (Finset.prod_nonneg fun r _ ↦ (hu_pos (t r)).le)
    have hsplit_sum :
        contract A u i =
          (∑ t ∈ s, A (Fin.cons i t) * ∏ r : Fin (m + 1), u (t r)) +
            ∑ t ∈ Finset.univ \ s, A (Fin.cons i t) * ∏ r : Fin (m + 1), u (t r) := by
      rw [contract_apply_succ, ← Finset.sum_sdiff (Finset.subset_univ s), add_comm]
    linarith [hAu_pos i]
  let M' : Matrix (Fin n) (Fin n) ℝ := M * Matrix.diagonal v
  have hM'_off : ∀ i j : Fin n, i ≠ j → M' i j ≤ 0 := by
    intro i j hij
    simp only [M', Matrix.mul_diagonal]
    exact mul_nonpos_of_nonpos_of_nonneg (hMZ.offDiag_nonpos hij) (hv_pos j).le
  have hM'_diag : ∀ i : Fin n, 0 < M' i i := by
    intro i
    have hsum_row : M' i i + ∑ j ∈ Finset.univ.erase i, M' i j = (M *ᵥ v) i := by
      rw [Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [M', Matrix.mul_diagonal, Matrix.mulVec, dotProduct]
    have hrest : ∑ j ∈ Finset.univ.erase i, M' i j ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ hM'_off i j (Finset.mem_erase.mp hj).1.symm
    linarith [hMv_pos i]
  have hM'_dom : M'.IsStrictlyRowDiagDominant := by
    intro i
    rw [Matrix.offDiagRowSum_def, Real.norm_eq_abs, abs_of_pos (hM'_diag i)]
    have hsum_row : M' i i + ∑ j ∈ Finset.univ.erase i, M' i j = (M *ᵥ v) i := by
      rw [Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [M', Matrix.mul_diagonal, Matrix.mulVec, dotProduct]
    have hoff_eq :
        (∑ j ∈ Finset.univ.erase i, ‖M' i j‖) = -∑ j ∈ Finset.univ.erase i, M' i j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonpos (hM'_off i j (Finset.mem_erase.mp hj).1.symm)]
    linarith [hMv_pos i]
  have hM'_P : M'.IsPMatrix :=
    Matrix.isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos hM'_dom hM'_diag
  have hM_P : M.IsPMatrix := (Matrix.isPMatrix_mul_diagonal_iff hv_pos).mp hM'_P
  exact Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hMZ, hM_P⟩

end MajorizationMMatrix

/-! ### 2. Weak Perron-Frobenius existence and splitting solvability -/

section WeakPerronAndSplitting

/-- For any nonnegative order-$(m + 2)$ tensor $B \ge 0$ and any positive
$\mathbf{u} \in \mathbb{R}_{++}^n$ satisfying $B\mathbf{u}^{m+1} \le \lambda \mathbf{u}^{[m+1]}$,
every complex eigenvalue $\mu$ of $B$ satisfies $\|\mu\| \le \lambda$, and hence
$\rho(B) \le \lambda$. -/
private lemma spectralRadius_le_of_contract_le_powVec {m n : ℕ}
    {B : Hypermatrix (m + 2) (Fin n) ℝ} (hB : B.IsNonneg)
    {u : Fin n → ℝ} (hu : u ∈ posOrthant (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam)
    (hle : ∀ i : Fin n, contract B u i ≤ lam * u i ^ (m + 1)) :
    B.spectralRadius ≤ lam := by
  rw [spectralRadius_def]
  refine Real.sSup_le ?_ hlam
  rintro _ ⟨μ, ⟨z, hz_ne, hz_eig⟩, rfl⟩
  have hex : ∃ i : Fin n, z i ≠ 0 := by
    by_contra hall; push Not at hall; exact hz_ne (funext hall)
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
  have hzi₀ : ‖z i₀‖ = t * u i₀ := (div_mul_cancel₀ _ (hu i₀).ne').symm
  have hmul : ‖μ‖ * (t * u i₀) ^ (m + 1) ≤ lam * (t * u i₀) ^ (m + 1) := by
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
          exact prod_le_prod_of_nonneg' Finset.univ (fun _ _ ↦ norm_nonneg _)
            (fun s _ ↦ hz_le (idx s))
      _ = t ^ (m + 1) * contract B u i₀ := by
          simp only [contract_apply_succ, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
          refine Finset.sum_congr rfl fun idx _ ↦ by ring
      _ ≤ t ^ (m + 1) * (lam * u i₀ ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left (hle i₀) (pow_nonneg ht_pos.le _)
      _ = lam * (t * u i₀) ^ (m + 1) := by ring
  exact le_of_mul_le_mul_right hmul (pow_pos (mul_pos ht_pos (hu i₀)) _)

/-- **Weak Perron-Frobenius theorem for arbitrary nonnegative tensors**: every nonnegative
order-$(m + 2)$ tensor $B \ge 0$ on $\mathrm{Fin}\,n$ (`[NeZero n]`) admits a nonnegative
$H$-eigenvector $\mathbf{u} \in \Delta_{n-1}$ corresponding to $\rho(B)$. -/
theorem exists_nonneg_isEigenvector_spectralRadius {m n : ℕ} [NeZero n]
    {B : Hypermatrix (m + 2) (Fin n) ℝ} (hB : B.IsNonneg) :
    ∃ u : Fin n → ℝ, u ∈ probSimplex n ∧ B.IsEigenvector B.spectralRadius u := by
  let eps : ℕ → ℝ := fun k ↦ 1 / ((k + 1 : ℕ) : ℝ)
  have heps_pos : ∀ k, 0 < eps k := fun k ↦ by positivity
  have hpair : ∀ k : ℕ, ∃ p : ℝ × (Fin n → ℝ),
      p.2 ∈ probSimplex n ∧ p.2 ∈ posOrthant (Fin n) ∧
        (perturbAllOnes B (eps k)).IsEigenvector p.1 p.2 ∧ B.spectralRadius ≤ p.1 := by
    intro k
    obtain ⟨lam, u, hu_simp, hu_pos, heig⟩ :=
      exists_pos_isEigenvector_perturbAllOnes hB (heps_pos k)
    have hle : ∀ i : Fin n, contract B u i ≤ lam * u i ^ (m + 1) := fun i ↦ by
      have h1 : contract B u i ≤ contract (perturbAllOnes B (eps k)) u i :=
        contract_mono (fun idx ↦ by rw [perturbAllOnes_apply]; linarith [heps_pos k])
          (fun j ↦ (hu_pos j).le) i
      have h2 : contract (perturbAllOnes B (eps k)) u i = lam * u i ^ (m + 1) := by
        simpa [Pi.smul_apply, smul_eq_mul, powVec_apply] using congrFun heig.2 i
      linarith
    have hlam_nn : 0 ≤ lam := by
      have h0 : 0 ≤ contract B u 0 := contract_nonneg hB (fun j ↦ (hu_pos j).le) 0
      have hmul := h0.trans (hle 0)
      exact nonneg_of_mul_nonneg_left hmul (pow_pos (hu_pos 0) _)
    exact ⟨(lam, u), hu_simp, hu_pos, heig,
      spectralRadius_le_of_contract_le_powVec hB hu_pos hlam_nn hle⟩
  choose seq hseq_simp _ hseq_eig hseq_ge using hpair
  let M : ℝ := ∑ idx : Fin (m + 2) → Fin n, (B idx + 1)
  have hseq_mem : ∀ k : ℕ, seq k ∈ Set.Icc B.spectralRadius M ×ˢ probSimplex n := by
    intro k
    refine ⟨⟨hseq_ge k, ?_⟩, hseq_simp k⟩
    have hnorm := norm_le_sum_abs_of_isEigenvector_toComplex (Nat.succ_pos _)
      (hseq_eig k).toComplex
    have hlam_nn : 0 ≤ (seq k).1 := (spectralRadius_nonneg B).trans (hseq_ge k)
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlam_nn] at hnorm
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
    (isCompact_Icc.prod (isCompact_probSimplex n)).tendsto_subseq hseq_mem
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
      refine tendsto_sum' _ fun idx _ ↦ Tendsto.mul ?_ ?_
      · simpa using tendsto_const_nhds.add heps_tendsto
      · exact tendsto_prod' _ fun s _ ↦ (continuous_apply (idx s)).continuousAt.tendsto.comp hlim_u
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
    have hlam_nn : 0 ≤ lamStar := (spectralRadius_nonneg B).trans hlam_icc.1
    simpa [abs_of_nonneg hlam_nn] using hnorm
  have hlam_eq : lamStar = B.spectralRadius := le_antisymm hlam_le_ρ hlam_icc.1
  exact ⟨uStar, huStar_simp, hlam_eq ▸ heig_star⟩

/-- Every nonnegative order-$(m + 2)$ tensor $B \ge 0$ (`[NeZero n]`) has $\rho(B)$ as a
real $H$-eigenvalue. -/
theorem isEigenvalue_spectralRadius_of_isNonneg {m n : ℕ} [NeZero n]
    {B : Hypermatrix (m + 2) (Fin n) ℝ} (hB : B.IsNonneg) :
    B.IsEigenvalue B.spectralRadius :=
  let ⟨_, _, hu⟩ := exists_nonneg_isEigenvector_spectralRadius hB
  hu.isEigenvalue

private lemma exists_pos_contract_lt_powVec_of_spectralRadius_lt {m n : ℕ} [NeZero n]
    {B : Hypermatrix (m + 2) (Fin n) ℝ} (hB : B.IsNonneg)
    {η : ℝ} (hη_pos : 0 < η) (hρ : B.spectralRadius < η) :
    ∃ u : Fin n → ℝ, u ∈ posOrthant (Fin n) ∧
      ∀ i : Fin n, contract B u i < η * u i ^ (m + 1) := by
  let A_aux : Hypermatrix (m + 2) (Fin n) ℝ := η • unitTensor (m + 2) (Fin n) - B
  have hA_aux_Z : IsZTensor A_aux := by
    intro idx ⟨j, k, hjk⟩
    change η * unitTensor (m + 2) (Fin n) idx - B idx ≤ 0
    have hunit0 : (unitTensor (m + 2) (Fin n) : Hypermatrix (m + 2) (Fin n) ℝ) idx = 0 := by
      rw [unitTensor_apply_of_pos (Nat.succ_pos _), ite_eq_right_iff]
      intro hall
      exact absurd ((hall j).trans (hall k).symm) hjk
    rw [hunit0, mul_zero, zero_sub, neg_nonpos]
    exact hB idx
  have hA_aux_strong : IsStrongMTensor A_aux := ⟨hA_aux_Z, B, η, hB, hη_pos, hρ, rfl⟩
  obtain ⟨u, hu_pos, hAu_pos⟩ := hA_aux_strong.exists_contract_posOrthant
  refine ⟨u, hu_pos, fun i ↦ ?_⟩
  have h1 := hAu_pos i
  rw [contract_sub, contract_smul_left, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
  have hunit_i : contract (unitTensor (m + 2) (Fin n)) u i = u i ^ (m + 1) := by
    have h2 := congrFun
      (contract_mode1Mul_unitTensor (k := m + 1) (1 : Matrix (Fin n) (Fin n) ℝ) u) i
    rw [one_mode1Mul, Matrix.one_mulVec, powVec_apply] at h2
    exact h2
  rw [hunit_i] at h1
  linarith

private lemma exists_pos_solution_of_isConvergent_isWeakRegularSplitting {m n : ℕ} [NeZero n]
    {A E F : Hypermatrix (m + 2) (Fin n) ℝ} (hsplit : IsWeakRegularSplitting A E F)
    (hconv : IsConvergentSplitting A E F) {b : Fin n → ℝ} (hb : b ∈ posOrthant (Fin n)) :
    ∃ x : Fin n → ℝ, x ∈ posOrthant (Fin n) ∧ contract A x = b := by
  let B : Hypermatrix (m + 2) (Fin n) ℝ := mode1Mul (majorizationMatrix E)⁻¹ F
  obtain ⟨u, hu_pos, hBu_lt⟩ :=
    exists_pos_contract_lt_powVec_of_spectralRadius_lt hsplit.2.2 zero_lt_one hconv.2
  have hw_pos : ∀ i : Fin n, 0 < u i ^ (m + 1) - contract B u i := fun i ↦ by
    have hi := hBu_lt i
    rw [one_mul] at hi
    linarith
  have hinv_unit : IsUnit (majorizationMatrix E)⁻¹ :=
    (Matrix.isUnit_nonsing_inv_iff).mpr hsplit.1.2.2
  have hc_pos : (majorizationMatrix E)⁻¹ *ᵥ b ∈ posOrthant (Fin n) :=
    mulVec_mem_posOrthant_of_isUnit_of_nonneg hinv_unit hsplit.2.1 hb
  let ratio : Fin n → ℝ := fun i ↦
    ((majorizationMatrix E)⁻¹ *ᵥ b) i / (u i ^ (m + 1) - contract B u i)
  let r_min : ℝ := Finset.univ.inf' Finset.univ_nonempty ratio
  let r_max : ℝ := Finset.univ.sup' Finset.univ_nonempty ratio
  have hr_min_pos : 0 < r_min := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact div_pos (hc_pos i) (hw_pos i)
  have hr_le : r_min ≤ r_max :=
    le_trans (Finset.inf'_le (f := ratio) (Finset.mem_univ 0))
      (Finset.le_sup' (f := ratio) (Finset.mem_univ 0))
  have hr_max_pos : 0 < r_max := lt_of_lt_of_le hr_min_pos hr_le
  let p : ℝ := (1 : ℝ) / ((m + 1 : ℕ) : ℝ)
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm21 : m + 2 - 1 = m + 1 := by omega
  let c₁ : ℝ := r_min ^ p
  let c₂ : ℝ := r_max ^ p
  have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos hr_min_pos _
  have hc₁_le_c₂ : c₁ ≤ c₂ := Real.rpow_le_rpow hr_min_pos.le hr_le (by positivity)
  let x₀ : Fin n → ℝ := c₁ • u
  let y₀ : Fin n → ℝ := c₂ • u
  have hx₀_pos : x₀ ∈ posOrthant (Fin n) := fun i ↦ mul_pos hc₁_pos (hu_pos i)
  have hy₀_pos : y₀ ∈ posOrthant (Fin n) :=
    fun i ↦ mul_pos (lt_of_lt_of_le hc₁_pos hc₁_le_c₂) (hu_pos i)
  have hx₀_le_y₀ : ∀ i, x₀ i ≤ y₀ i := fun i ↦
    mul_le_mul_of_nonneg_right hc₁_le_c₂ (hu_pos i).le
  set g := tsmStep E F b
  have hx₀_le_gx₀ : ∀ i, x₀ i ≤ g x₀ i := by
    intro i
    have hc1_pow : c₁ ^ (m + 1) = r_min := by
      simp only [c₁, p, ← Real.rpow_natCast, ← Real.rpow_mul hr_min_pos.le,
        one_div_mul_cancel hm1_ne, Real.rpow_one]
    have hBx₀ : contract B x₀ i = r_min * contract B u i := by
      have hhom := congrFun (contract_smul_right (Nat.succ_pos _) B c₁ u) i
      simpa only [Pi.smul_apply, smul_eq_mul, hm21, hc1_pow] using hhom
    have hr_le_ratio : r_min ≤ ratio i := Finset.inf'_le (f := ratio) (Finset.mem_univ i)
    have hdiff_le : r_min * (u i ^ (m + 1) - contract B u i) ≤ ((majorizationMatrix E)⁻¹ *ᵥ b) i :=
      (le_div_iff₀ (hw_pos i)).mp hr_le_ratio
    have hinner : powVec (m + 1) x₀ i ≤ (contract B x₀ + (majorizationMatrix E)⁻¹ *ᵥ b) i := by
      simp only [Pi.add_apply, powVec_apply, x₀, Pi.smul_apply, smul_eq_mul, mul_pow, hc1_pow]
      linarith
    have h1 := Real.rpow_le_rpow (pow_nonneg (hx₀_pos i).le _) hinner (by positivity : (0 : ℝ) ≤ p)
    have h2 : rpowVec p (powVec (m + 1) x₀) i = x₀ i :=
      congrFun (rpowVec_inv_powVec (Nat.succ_pos m) fun j ↦ (hx₀_pos j).le) i
    dsimp only [g]
    rw [tsmStep_def, rpowVec_apply]
    exact le_trans (le_of_eq h2.symm) h1
  have hgy₀_le_y₀ : ∀ i, g y₀ i ≤ y₀ i := by
    intro i
    have hc2_pow : c₂ ^ (m + 1) = r_max := by
      simp only [c₂, p, ← Real.rpow_natCast, ← Real.rpow_mul hr_max_pos.le,
        one_div_mul_cancel hm1_ne, Real.rpow_one]
    have hBy₀ : contract B y₀ i = r_max * contract B u i := by
      have hhom := congrFun (contract_smul_right (Nat.succ_pos _) B c₂ u) i
      simpa only [Pi.smul_apply, smul_eq_mul, hm21, hc2_pow] using hhom
    have hratio_le : ratio i ≤ r_max := Finset.le_sup' (f := ratio) (Finset.mem_univ i)
    have hle_diff : ((majorizationMatrix E)⁻¹ *ᵥ b) i ≤ r_max * (u i ^ (m + 1) - contract B u i) :=
      (div_le_iff₀ (hw_pos i)).mp hratio_le
    have hinner : (contract B y₀ + (majorizationMatrix E)⁻¹ *ᵥ b) i ≤ powVec (m + 1) y₀ i := by
      simp only [Pi.add_apply, powVec_apply, y₀, Pi.smul_apply, smul_eq_mul, mul_pow, hc2_pow]
      linarith
    have h1 := Real.rpow_le_rpow
      (tsmStep_inner_nonneg hsplit (fun j ↦ (hb j).le) (fun j ↦ (hy₀_pos j).le) i)
      hinner (by positivity : (0 : ℝ) ≤ p)
    have h2 : rpowVec p (powVec (m + 1) y₀) i = y₀ i :=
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
      exact tsmStep_monotoneOn_nonnegOrthant hsplit hb hnn ih.1 i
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
      exact le_trans (tsmStep_monotoneOn_nonnegOrthant hsplit hb hnn ih i) (hgy₀_le_y₀ i)
  let xStar : Fin n → ℝ := fun i ↦ ⨆ k : ℕ, seq k i
  have hconv_i : ∀ i : Fin n, Tendsto (fun k ↦ seq k i) atTop (𝓝 (xStar i)) := fun i ↦
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k ↦ hseq_mono k i) ⟨y₀ i, by
      rintro _ ⟨k, rfl⟩; exact hseq_bdd k i⟩
  have hconv_seq : Tendsto seq atTop (𝓝 xStar) := tendsto_pi_nhds.mpr hconv_i
  have hxStar_pos : xStar ∈ posOrthant (Fin n) := fun i ↦
    lt_of_lt_of_le (hx₀_pos i) (le_ciSup ⟨y₀ i, by rintro _ ⟨k, rfl⟩; exact hseq_bdd k i⟩ 0)
  have hg_cont : ContinuousOn g (nonnegOrthant (Fin n)) := by
    rw [continuousOn_pi]
    intro i
    have hinner_cont : Continuous (fun x : Fin n → ℝ ↦
        (contract B x + (majorizationMatrix E)⁻¹ *ᵥ b) i) := by
      simp only [Pi.add_apply, contract_apply_succ, Matrix.mulVec, dotProduct]
      refine Continuous.add ?_ continuous_const
      refine continuous_sum' _ fun idx _ ↦ Continuous.mul continuous_const ?_
      exact continuous_prod' _ fun s _ ↦ continuous_apply (idx s)
    refine ContinuousOn.rpow_const hinner_cont.continuousOn ?_
    intro x hx
    left
    have hpos := tsmStep_mem_posOrthant hsplit hb hx i
    rw [tsmStep_def, rpowVec_apply] at hpos
    intro h0
    rw [h0, Real.zero_rpow (by positivity)] at hpos
    exact lt_irrefl 0 hpos
  have hseq_nn : ∀ k : ℕ, seq k ∈ nonnegOrthant (Fin n) := fun k i ↦
    le_trans (hx₀_pos i).le (hseq_lower k i)
  have hxStar_nn : xStar ∈ nonnegOrthant (Fin n) := fun i ↦ (hxStar_pos i).le
  have hg_lim : Tendsto (fun k ↦ g (seq k)) atTop (𝓝 (g xStar)) :=
    (hg_cont xStar hxStar_nn).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hconv_seq
        (Eventually.of_forall hseq_nn))
  have hg_shift : Tendsto (fun k ↦ g (seq k)) atTop (𝓝 xStar) := by
    have heq : (fun k ↦ g (seq k)) = (fun k ↦ seq (k + 1)) := funext fun k ↦ by
      simp [seq, Function.iterate_succ_apply']
    rw [heq]
    exact hconv_seq.comp (tendsto_add_atTop_nat 1)
  have hfix : g xStar = xStar := tendsto_nhds_unique hg_lim hg_shift
  exact ⟨xStar, hxStar_pos,
    (tsmStep_eq_self_iff_contract_eq hsplit (fun i ↦ (hb i).le) hxStar_nn).mp hfix⟩

private lemma isNonneg_shift_sub_of_isZTensor {m n : ℕ}
    {A : Hypermatrix (m + 2) (Fin n) ℝ} (hZ : IsZTensor A) :
    let η : ℝ := 1 + ∑ i : Fin n, max (A (fun _ ↦ i)) 0
    0 < η ∧ (η • unitTensor (m + 2) (Fin n) - A).IsNonneg := by
  let η : ℝ := 1 + ∑ i : Fin n, max (A (fun _ ↦ i)) 0
  have hη_pos : 0 < η := by
    have hsum : 0 ≤ ∑ i : Fin n, max (A (fun _ ↦ i)) 0 :=
      Finset.sum_nonneg fun i _ ↦ le_max_right (A (fun _ ↦ i)) 0
    linarith
  have hdiag_lt : ∀ i : Fin n, A (fun _ ↦ i) < η := fun i ↦ by
    have hle : A (fun _ ↦ i) ≤ ∑ j : Fin n, max (A (fun _ ↦ j)) 0 :=
      (le_max_left (A (fun _ ↦ i)) 0).trans
        (Finset.single_le_sum (fun j _ ↦ le_max_right (A (fun _ ↦ j)) 0) (Finset.mem_univ i))
    linarith
  refine ⟨hη_pos, fun idx ↦ ?_⟩
  change 0 ≤ η * (unitTensor (m + 2) (Fin n) : Hypermatrix _ _ ℝ) idx - A idx
  by_cases hall : ∀ r : Fin (m + 2), idx r = idx 0
  · have hidx_eq : idx = fun _ ↦ idx 0 := funext hall
    rw [hidx_eq, unitTensor_apply_of_pos (Nat.succ_pos _),
      ite_eq_left (fun _ : Fin (m + 2) ↦ rfl), mul_one]
    exact (sub_pos.mpr (hdiag_lt (idx 0))).le
  · push Not at hall
    obtain ⟨r₀, hr₀⟩ := hall
    have hunit0 : (unitTensor (m + 2) (Fin n) : Hypermatrix _ _ ℝ) idx = 0 := by
      rw [unitTensor_apply_of_pos (Nat.succ_pos _), ite_eq_right_iff]
      intro h; exact absurd (h r₀) hr₀
    rw [hunit0, mul_zero, zero_sub, neg_nonneg]
    exact hZ idx ⟨r₀, 0, hr₀⟩

private lemma isStrongMTensor_of_isZTensor_of_exists_contract_posOrthant {m n : ℕ} [NeZero n]
    {A : Hypermatrix (m + 2) (Fin n) ℝ} (hZ : IsZTensor A)
    {u : Fin n → ℝ} (hu : u ∈ posOrthant (Fin n)) (hAu : contract A u ∈ posOrthant (Fin n)) :
    IsStrongMTensor A := by
  obtain ⟨hη_pos, hC_nn⟩ := isNonneg_shift_sub_of_isZTensor hZ
  let η : ℝ := 1 + ∑ i : Fin n, max (A (fun _ ↦ i)) 0
  let C : Hypermatrix (m + 2) (Fin n) ℝ := η • unitTensor (m + 2) (Fin n) - A
  have hC_lt : ∀ i : Fin n, contract C u i < η * u i ^ (m + 1) := by
    intro i
    have hunit_i : contract (unitTensor (m + 2) (Fin n)) u i = u i ^ (m + 1) := by
      have h1 := congrFun
        (contract_mode1Mul_unitTensor (k := m + 1) (1 : Matrix (Fin n) (Fin n) ℝ) u) i
      rw [one_mode1Mul, Matrix.one_mulVec, powVec_apply] at h1
      exact h1
    rw [contract_sub, contract_smul_left, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hunit_i]
    linarith [hAu i]
  have hC_ρ : C.spectralRadius < η := spectralRadius_lt_of_contract_lt_powVec hC_nn hu hC_lt
  exact ⟨hZ, C, η, hC_nn, hη_pos, hC_ρ, (sub_sub_self (η • unitTensor (m + 2) (Fin n)) A).symm⟩

end WeakPerronAndSplitting

/-! ### 3. Full Remark equivalences for Z-tensors (Section 2, lines 213-224) -/

section ZTensorTFAE

/-- **Remark (Section 2, lines 213–224)**: For any $\mathcal{Z}$-tensor $\mathcal{A}$ of order
$m + 2$ on $\mathrm{Fin}\,n$ (`[NeZero n]`), the following seven conditions are equivalent:
1. $\mathcal{A}$ is a strong $\mathcal{M}$-tensor;
2. $\mathcal{A}$ admits a convergent regular splitting;
3. $\mathcal{A}$ admits a convergent weak regular splitting;
4. every regular splitting of $\mathcal{A}$ is convergent;
5. every weak regular splitting of $\mathcal{A}$ is convergent;
6. every $H$-eigenvalue of $\mathcal{A}$ is strictly positive;
7. every complex eigenvalue of $\mathcal{A}$ has strictly positive real part. -/
theorem IsZTensor.tfae_isStrongMTensor {m n : ℕ} [NeZero n]
    {A : Hypermatrix (m + 2) (Fin n) ℝ} (hZ : IsZTensor A) :
    List.TFAE
      [ IsStrongMTensor A,
        ∃ E F, IsRegularSplitting A E F ∧ IsConvergentSplitting A E F,
        ∃ E F, IsWeakRegularSplitting A E F ∧ IsConvergentSplitting A E F,
        ∀ E F, IsRegularSplitting A E F → IsConvergentSplitting A E F,
        ∀ E F, IsWeakRegularSplitting A E F → IsConvergentSplitting A E F,
        ∀ μ : ℝ, A.IsEigenvalue μ → 0 < μ,
        ∀ μ : ℂ, IsEigenvalue (R := ℂ) (toComplex A) μ → 0 < μ.re ] := by
  have h15 : IsStrongMTensor A → ∀ E F, IsWeakRegularSplitting A E F →
      IsConvergentSplitting A E F :=
    fun hA _ _ hsplit ↦ hA.isConvergentSplitting_of_isWeakRegularSplitting hsplit
  have h54 : (∀ E F, IsWeakRegularSplitting A E F → IsConvergentSplitting A E F) →
      (∀ E F, IsRegularSplitting A E F → IsConvergentSplitting A E F) :=
    fun h E F hreg ↦ h E F hreg.isWeakRegularSplitting
  have h42 : (∀ E F, IsRegularSplitting A E F → IsConvergentSplitting A E F) →
      (∃ E F, IsRegularSplitting A E F ∧ IsConvergentSplitting A E F) := by
    intro h4
    obtain ⟨hη_pos, hshift_nn⟩ := isNonneg_shift_sub_of_isZTensor hZ
    let η : ℝ := 1 + ∑ i : Fin n, max (A (fun _ ↦ i)) 0
    let E : Hypermatrix (m + 2) (Fin n) ℝ :=
      mode1Mul (η • (1 : Matrix (Fin n) (Fin n) ℝ)) (unitTensor (m + 2) (Fin n))
    let F : Hypermatrix (m + 2) (Fin n) ℝ := E - A
    have hME : majorizationMatrix E = η • (1 : Matrix (Fin n) (Fin n) ℝ) :=
      majorizationMatrix_mode1Mul_unitTensor _
    have hE_unit : IsUnit (η • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr <| by
        rw [Matrix.det_smul, Matrix.det_one, mul_one]
        exact (pow_ne_zero _ hη_pos.ne').isUnit
    have hE_inv : (η • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
        η⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        mul_inv_cancel₀ hη_pos.ne', one_smul]
    have hE_eq : E = η • unitTensor (m + 2) (Fin n) := by
      ext idx'
      rw [← Fin.cons_self_tail idx']
      change mode1Mul (η • (1 : Matrix (Fin n) (Fin n) ℝ)) (unitTensor (m + 2) (Fin n))
        (Fin.cons (idx' 0) (Fin.tail idx')) = _
      rw [mode1Mul_apply_cons]
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fin.cons_self_tail]
      rfl
    have hF_nn : F.IsNonneg := by
      simpa only [F, hE_eq] using hshift_nn
    have hreg : IsRegularSplitting A E F := by
      refine ⟨⟨(sub_sub_self E A).symm, ⟨?_, ?_⟩⟩, ?_, hF_nn⟩
      · rw [hME]
      · rw [hME]; exact hE_unit
      · rw [hME, hE_inv]
        intro i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
          exact inv_nonneg.mpr hη_pos.le
        · simp [hij]
    exact ⟨E, F, hreg, h4 E F hreg⟩
  have h23 : (∃ E F, IsRegularSplitting A E F ∧ IsConvergentSplitting A E F) →
      (∃ E F, IsWeakRegularSplitting A E F ∧ IsConvergentSplitting A E F) :=
    fun ⟨E, F, hr, hc⟩ ↦ ⟨E, F, hr.isWeakRegularSplitting, hc⟩
  have h31 : (∃ E F, IsWeakRegularSplitting A E F ∧ IsConvergentSplitting A E F) →
      IsStrongMTensor A := by
    rintro ⟨E, F, hsplit, hconv⟩
    obtain ⟨v, hv_pos, hv_sol⟩ :=
      exists_pos_solution_of_isConvergent_isWeakRegularSplitting hsplit hconv
        (b := fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    refine isStrongMTensor_of_isZTensor_of_exists_contract_posOrthant hZ hv_pos ?_
    rw [hv_sol]
    exact fun _ ↦ zero_lt_one
  have h17 : IsStrongMTensor A → ∀ μ : ℂ, IsEigenvalue (R := ℂ) (toComplex A) μ → 0 < μ.re :=
    fun hA _ hμ ↦ hA.re_pos_of_isEigenvalue hμ
  have h76 : (∀ μ : ℂ, IsEigenvalue (R := ℂ) (toComplex A) μ → 0 < μ.re) →
      (∀ μ : ℝ, A.IsEigenvalue μ → 0 < μ) :=
    fun h μ hμ ↦ by simpa using h (μ : ℂ) hμ.toComplex
  have h61 : (∀ μ : ℝ, A.IsEigenvalue μ → 0 < μ) → IsStrongMTensor A := by
    intro h6
    obtain ⟨hη_pos, hC_nn⟩ := isNonneg_shift_sub_of_isZTensor hZ
    let η : ℝ := 1 + ∑ i : Fin n, max (A (fun _ ↦ i)) 0
    let C : Hypermatrix (m + 2) (Fin n) ℝ := η • unitTensor (m + 2) (Fin n) - A
    obtain ⟨u, _, hu_eig⟩ := exists_nonneg_isEigenvector_spectralRadius hC_nn
    have hm21 : m + 2 - 1 = m + 1 := by omega
    have hA_eig : A.IsEigenvector (η - C.spectralRadius) u := by
      refine ⟨hu_eig.1, ?_⟩
      ext i
      have hunit_i : contract (unitTensor (m + 2) (Fin n)) u i = u i ^ (m + 1) := by
        have h1 := congrFun
          (contract_mode1Mul_unitTensor (k := m + 1) (1 : Matrix (Fin n) (Fin n) ℝ) u) i
        rw [one_mode1Mul, Matrix.one_mulVec, powVec_apply] at h1
        exact h1
      have hC_i : contract C u i = C.spectralRadius * u i ^ (m + 1) := by
        simpa only [Pi.smul_apply, smul_eq_mul, powVec_apply, hm21] using congrFun hu_eig.2 i
      have hA_eq : A = η • unitTensor (m + 2) (Fin n) - C :=
        (sub_sub_self (η • unitTensor (m + 2) (Fin n)) A).symm
      conv_lhs => rw [hA_eq]
      rw [contract_sub, contract_smul_left, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hunit_i,
        hC_i]
      simp only [Pi.smul_apply, smul_eq_mul, powVec_apply, hm21]
      ring
    have hpos_eig : 0 < η - C.spectralRadius := h6 _ hA_eig.isEigenvalue
    exact ⟨hZ, C, η, hC_nn, hη_pos, by linarith,
      (sub_sub_self (η • unitTensor (m + 2) (Fin n)) A).symm⟩
  tfae_have 1 → 5 := h15
  tfae_have 5 → 4 := h54
  tfae_have 4 → 2 := h42
  tfae_have 2 → 3 := h23
  tfae_have 3 → 1 := h31
  tfae_have 1 → 7 := h17
  tfae_have 7 → 6 := h76
  tfae_have 6 → 1 := h61
  tfae_finish

/-- A $\mathcal{Z}$-tensor is a strong $\mathcal{M}$-tensor if and only if all of its
$H$-eigenvalues are strictly positive. -/
theorem IsZTensor.isStrongMTensor_iff_forall_isEigenvalue_pos {m n : ℕ} [NeZero n]
    {A : Hypermatrix (m + 2) (Fin n) ℝ} (hZ : IsZTensor A) :
    IsStrongMTensor A ↔ ∀ μ : ℝ, A.IsEigenvalue μ → 0 < μ :=
  hZ.tfae_isStrongMTensor.out 1 6

/-- A $\mathcal{Z}$-tensor is a strong $\mathcal{M}$-tensor if and only if it admits a
convergent weak regular splitting. -/
theorem IsZTensor.isStrongMTensor_iff_exists_isConvergentSplitting {m n : ℕ} [NeZero n]
    {A : Hypermatrix (m + 2) (Fin n) ℝ} (hZ : IsZTensor A) :
    IsStrongMTensor A ↔
      ∃ E F, IsWeakRegularSplitting A E F ∧ IsConvergentSplitting A E F :=
  hZ.tfae_isStrongMTensor.out 1 3

end ZTensorTFAE

end Papers.arxiv_2211_10857
