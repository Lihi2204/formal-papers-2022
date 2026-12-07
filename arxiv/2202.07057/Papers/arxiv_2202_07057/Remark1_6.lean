module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Casazza, "Bases equivalent to the
   unit vector basis of $c_0$ or $\ell_p$", arXiv:2202.07057v1, https://arxiv.org/abs/2202.07057.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07057.Defs

import Papers.arxiv_2202_07057.SubsymmetricBlocks
import Papers.arxiv_2202_07057.GarlingBasis
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing

/-!
# Remark 1.6: Symmetric vs. Subsymmetric Infinite Block Sequences

This module completes the formalization of Remark 1.6 of P. G. Casazza, *Bases equivalent to the
unit vector basis of $c_0$ or $\ell_p$* (`arXiv:2202.07057v1`, `main.tex:126-130`):
1. **Positive symmetric claim (`main.tex:126-128`)**: every symmetric unconditional Schauder basis
   `b` on `ℕ` is subsymmetric (`isSubsymmetric_of_isSymmetric`), and for arbitrary strictly
   increasing `nSeq : ℕ → ℕ` and arbitrary partitions `part : ℕ × ℕ ≃ ℕ`, each row of
   `infBlockBasis b coeff nSeq part` is summable, any two such block sequences are uniformly
   equivalent on finite linear combinations, and every permutation of such a block sequence is
   uniformly equivalent to it.
2. **Negative subsymmetric claim (`main.tex:129`)**: for subsymmetric bases (witnessed by
   `garlingBasis 𝕜` in Garling's space `GarlingSpace 𝕜`), neither mutual equivalence across
   different subsequences/partitions nor symmetry of the generated infinite block sequence need
   hold (`remark_1_6_subsymmetric_counterexample`).

## Main declarations

- `Papers.arxiv_2202_07057.isSubsymmetric_of_isSymmetric`
- `Papers.arxiv_2202_07057.summable_infBlockBasis_term_of_isSymmetric_subseq`
- `Papers.arxiv_2202_07057.infBlockBasis_subseq_isEquivalent_of_isSymmetric`
- `Papers.arxiv_2202_07057.infBlockBasis_subseq_permutation_bounds_of_isSymmetric`
- `Papers.arxiv_2202_07057.remark_1_6_subsymmetric_counterexample`

## Source correspondence

Corresponds to `main.tex:126-130` (Remark 1.6).
-/

namespace Papers.arxiv_2202_07057

public section

section InfiniteBlockSymmetric

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
private lemma gluedSwaps_equiv {m n : ℕ → ℕ}
    (hmn : ∀ k, m k < n k) (hnm : ∀ k, n k < m (k + 1)) :
    ∃ e : ℕ ≃ ℕ, ∀ k : ℕ, e (m k) = n k ∧ e (n k) = m k := by
  classical
  have hm : StrictMono m := strictMono_nat_of_lt_succ fun k ↦ lt_trans (hmn k) (hnm k)
  have hn : StrictMono n := strictMono_nat_of_lt_succ fun k ↦ lt_trans (hnm k) (hmn (k + 1))
  have hdisj : ∀ k j : ℕ, m k ≠ n j := by
    intro k j h
    rcases le_or_gt k j with hkj | hjk
    · have := lt_of_le_of_lt (hm.monotone hkj) (hmn j)
      omega
    · have := lt_of_lt_of_le (hnm j) (hm.monotone (Nat.succ_le_of_lt hjk))
      omega
  let f : ℕ → ℕ := fun x ↦
    if h : ∃ k, x = m k then n (Classical.choose h)
    else if h' : ∃ k, x = n k then m (Classical.choose h')
    else x
  have hf_m : ∀ k, f (m k) = n k := by
    intro k
    have hex : ∃ j, m k = m j := ⟨k, rfl⟩
    dsimp [f]
    simp only [hex, ↓reduceDIte]
    have hchoose : Classical.choose hex = k := hm.injective (Classical.choose_spec hex).symm
    rw [hchoose]
  have hf_n : ∀ k, f (n k) = m k := by
    intro k
    have hnot : ¬ ∃ j, n k = m j := fun ⟨j, hj⟩ ↦ hdisj j k hj.symm
    have hex : ∃ j, n k = n j := ⟨k, rfl⟩
    dsimp [f]
    simp only [hnot, hex, ↓reduceDIte]
    have hchoose : Classical.choose hex = k := hn.injective (Classical.choose_spec hex).symm
    rw [hchoose]
  have hinv : Function.Involutive f := by
    intro x
    by_cases hm_ex : ∃ k, x = m k
    · rcases hm_ex with ⟨k, rfl⟩
      rw [hf_m k, hf_n k]
    · by_cases hn_ex : ∃ k, x = n k
      · rcases hn_ex with ⟨k, rfl⟩
        rw [hf_n k, hf_m k]
      · dsimp [f]
        simp only [hm_ex, hn_ex, ↓reduceDIte]
  exact ⟨⟨f, f, hinv, hinv⟩, fun k ↦ ⟨hf_m k, hf_n k⟩⟩

private lemma isSeminormalized_of_isSymmetric
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) (hb : b.IsSymmetric) :
    b.IsSeminormalized := by
  classical
  have hupp : ∃ M : ℝ, ∀ i : ℕ, ‖b i‖ ≤ M := by
    by_contra hnot
    push Not at hnot
    have hstep : ∀ (N : ℕ) (C : ℝ), ∃ j > N, C < ‖b j‖ := by
      intro N C
      let M₀ : ℝ := max C ((Finset.range (N + 1)).sup'
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N)) (fun i ↦ ‖b i‖))
      obtain ⟨j, hj⟩ := hnot M₀
      have hC : C < ‖b j‖ := lt_of_le_of_lt (le_max_left _ _) hj
      have hjgt : N < j := by
        by_contra hle
        rw [not_lt] at hle
        have hmem : j ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
        have hle_sup : ‖b j‖ ≤ M₀ :=
          (Finset.le_sup' (fun i ↦ ‖b i‖) hmem).trans (le_max_right _ _)
        linarith
      exact ⟨j, hjgt, hC⟩
    let pair : ℕ → ℕ × ℕ := Nat.rec
      (let j := Classical.choose (hstep 0 (1 * ‖b 0‖)); (0, j))
      (fun k p ↦
        let m := p.2 + 1
        let j := Classical.choose (hstep m (((k : ℝ) + 2) * ‖b m‖))
        (m, j))
    have hm_lt : ∀ k : ℕ, (pair k).1 < (pair k).2 := by
      intro k
      induction k with
      | zero => exact (Classical.choose_spec (hstep 0 (1 * ‖b 0‖))).1
      | succ k _ =>
        exact (Classical.choose_spec
          (hstep ((pair k).2 + 1) (((k : ℝ) + 2) * ‖b ((pair k).2 + 1)‖))).1
    have hn_lt : ∀ k : ℕ, (pair k).2 < (pair (k + 1)).1 := fun k ↦ Nat.lt_succ_self _
    have hnorm_gt : ∀ k : ℕ, ((k : ℝ) + 1) * ‖b (pair k).1‖ < ‖b (pair k).2‖ := by
      intro k
      induction k with
      | zero =>
        simpa [pair] using (Classical.choose_spec (hstep 0 (1 * ‖b 0‖))).2
      | succ k _ =>
        have hspec := (Classical.choose_spec
          (hstep ((pair k).2 + 1) (((k : ℝ) + 2) * ‖b ((pair k).2 + 1)‖))).2
        have hadd : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
        rw [hadd]
        exact hspec
    obtain ⟨e, he⟩ := gluedSwaps_equiv hm_lt hn_lt
    obtain ⟨T, hT⟩ := (GeneralSchauderBasis.isEquivalent_def _ _).1
      ((b.isSymmetric_def).1 hb e.symm)
    obtain ⟨k, hk⟩ := exists_nat_gt ‖(T : X →L[𝕜] X)‖
    have hTk : T (b (pair k).1) = b (pair k).2 := by
      have h := hT (pair k).2
      simp only [UnconditionalSchauderBasis.coe_reindex, Function.comp_apply,
        Equiv.symm_symm, (he k).2] at h
      exact h
    have hbound : ‖b (pair k).2‖ ≤ ‖(T : X →L[𝕜] X)‖ * ‖b (pair k).1‖ := by
      rw [← hTk]
      exact (T : X →L[𝕜] X).le_opNorm _
    have hpos : 0 < ‖b (pair k).1‖ := b.norm_pos _
    have hgt : ((k : ℝ) + 1) * ‖b (pair k).1‖ < ‖(T : X →L[𝕜] X)‖ * ‖b (pair k).1‖ :=
      lt_of_lt_of_le (hnorm_gt k) hbound
    have hlt : (k : ℝ) + 1 < ‖(T : X →L[𝕜] X)‖ := lt_of_mul_lt_mul_right hgt hpos.le
    linarith
  have hlow : ∃ δ > 0, ∀ i : ℕ, δ ≤ ‖b i‖ := by
    by_contra hnot
    push Not at hnot
    have hstep : ∀ (N : ℕ) (δ : ℝ), 0 < δ → ∃ j > N, ‖b j‖ < δ := by
      intro N δ hδ
      let m₀ : ℝ := (Finset.range (N + 1)).inf'
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N)) (fun i ↦ ‖b i‖)
      have hm₀ : 0 < m₀ := by
        rw [Finset.lt_inf'_iff]
        intro i _
        exact b.norm_pos i
      obtain ⟨j, hj⟩ := hnot (min δ m₀) (lt_min hδ hm₀)
      have hj_lt : ‖b j‖ < δ := lt_of_lt_of_le hj (min_le_left _ _)
      have hjgt : N < j := by
        by_contra hle
        rw [not_lt] at hle
        have hmem : j ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
        have hge : min δ m₀ ≤ ‖b j‖ :=
          (min_le_right _ _).trans (Finset.inf'_le (fun i ↦ ‖b i‖) hmem)
        linarith
      exact ⟨j, hjgt, hj_lt⟩
    let pair : ℕ → ℕ × ℕ := Nat.rec
      (let j := Classical.choose (hstep 0 (‖b 0‖ / 1) (div_pos (b.norm_pos 0) one_pos)); (0, j))
      (fun k p ↦
        let m := p.2 + 1
        let j := Classical.choose (hstep m (‖b m‖ / ((k : ℝ) + 2))
          (div_pos (b.norm_pos m) (by positivity)))
        (m, j))
    have hm_lt : ∀ k : ℕ, (pair k).1 < (pair k).2 := by
      intro k
      induction k with
      | zero =>
        exact (Classical.choose_spec
          (hstep 0 (‖b 0‖ / 1) (div_pos (b.norm_pos 0) one_pos))).1
      | succ k _ =>
        exact (Classical.choose_spec (hstep ((pair k).2 + 1)
          (‖b ((pair k).2 + 1)‖ / ((k : ℝ) + 2))
          (div_pos (b.norm_pos _) (by positivity)))).1
    have hn_lt : ∀ k : ℕ, (pair k).2 < (pair (k + 1)).1 := fun k ↦ Nat.lt_succ_self _
    have hnorm_lt : ∀ k : ℕ, ‖b (pair k).2‖ < ‖b (pair k).1‖ / ((k : ℝ) + 1) := by
      intro k
      induction k with
      | zero =>
        simpa [pair] using (Classical.choose_spec
          (hstep 0 (‖b 0‖ / 1) (div_pos (b.norm_pos 0) one_pos))).2
      | succ k _ =>
        have hspec := (Classical.choose_spec (hstep ((pair k).2 + 1)
          (‖b ((pair k).2 + 1)‖ / ((k : ℝ) + 2))
          (div_pos (b.norm_pos _) (by positivity)))).2
        have hadd : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
        rw [hadd]
        exact hspec
    obtain ⟨e, he⟩ := gluedSwaps_equiv hm_lt hn_lt
    obtain ⟨T, hT⟩ := (GeneralSchauderBasis.isEquivalent_def _ _).1
      ((b.isSymmetric_def).1 hb e.symm)
    obtain ⟨k, hk⟩ := exists_nat_gt ‖(T : X →L[𝕜] X)‖
    have hTk : T (b (pair k).2) = b (pair k).1 := by
      have h := hT (pair k).1
      simp only [UnconditionalSchauderBasis.coe_reindex, Function.comp_apply,
        Equiv.symm_symm, (he k).1] at h
      exact h
    have hbound : ‖b (pair k).1‖ ≤ ‖(T : X →L[𝕜] X)‖ * ‖b (pair k).2‖ := by
      rw [← hTk]
      exact (T : X →L[𝕜] X).le_opNorm _
    have hmul : ((k : ℝ) + 1) * ‖b (pair k).2‖ < ‖b (pair k).1‖ := by
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [mul_comm]
      exact (lt_div_iff₀ hpos).mp (hnorm_lt k)
    have hpos2 : 0 < ‖b (pair k).2‖ := b.norm_pos _
    have hgt : ((k : ℝ) + 1) * ‖b (pair k).2‖ < ‖(T : X →L[𝕜] X)‖ * ‖b (pair k).2‖ :=
      lt_of_lt_of_le hmul hbound
    have hlt : (k : ℝ) + 1 < ‖(T : X →L[𝕜] X)‖ := lt_of_mul_lt_mul_right hgt hpos2.le
    linarith
  exact (b.isSeminormalized_iff).2 ⟨hlow, hupp⟩

private def TailPermBound (b : UnconditionalSchauderBasis ℕ 𝕜 X) (M : ℕ) (K : ℝ) : Prop :=
  ∀ (π : Equiv.Perm ℕ), (∀ n < M, π n = n) → (∃ N, ∀ n ≥ N, π n = n) →
    ∀ (A : Finset ℕ) (a : ℕ → 𝕜),
      ‖∑ i ∈ A, a i • b (π i)‖ ≤ K * ‖∑ i ∈ A, a i • b i‖

private lemma exists_tailPermBound [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) (hb : b.IsSymmetric) :
    ∃ (M : ℕ) (K : ℝ), 1 ≤ K ∧ TailPermBound b M K := by
  classical
  by_contra hnot
  push Not at hnot
  let C : ℝ := (b.nnNormProjBound : ℝ)
  have hC : 0 ≤ C := NNReal.coe_nonneg _
  have hstep : ∀ (M k : ℕ), ∃ (N : ℕ) (π : Equiv.Perm ℕ) (A : Finset ℕ) (a : ℕ → 𝕜),
      M < N ∧ (∀ n, n ∉ Finset.Ico M N → π n = n) ∧ A ⊆ Finset.Ico M N ∧
        ((k : ℝ) + 1) * ‖∑ i ∈ A, a i • b i‖ < ‖∑ i ∈ A, a i • b (π i)‖ := by
    intro M k
    let K : ℝ := (k : ℝ) * C + 2 * C + 1
    have hK1 : 1 ≤ K := by
      dsimp [K]
      nlinarith
    have hfail := hnot M K hK1
    dsimp [TailPermBound] at hfail
    push Not at hfail
    rcases hfail with ⟨π, hlt, ⟨N₀, hge⟩, A, a, hbig⟩
    let N : ℕ := max (M + 1) N₀
    have hMN : M < N := by omega
    have houtside : ∀ n, n ∉ Finset.Ico M N → π n = n := by
      intro n hn
      rw [Finset.mem_Ico, not_and, not_lt] at hn
      by_cases hnM : n < M
      · exact hlt n hnM
      · exact hge n (le_trans (le_max_right _ _) (hn (not_lt.mp hnM)))
    let I : Finset ℕ := Finset.Ico M N
    let A' : Finset ℕ := A ∩ I
    have hproj_I : ∑ i ∈ A', a i • b i = b.proj I (∑ i ∈ A, a i • b i) := by
      rw [map_sum, Finset.sum_congr rfl (fun i _ ↦ map_smul _ _ _)]
      simp only [b.proj_apply_basis_mem, smul_ite, smul_zero, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, A']
    have hproj_compl : ∑ i ∈ A \ I, a i • b i = b.proj (A \ I) (∑ i ∈ A, a i • b i) := by
      rw [map_sum, Finset.sum_congr rfl (fun i _ ↦ map_smul _ _ _)]
      simp only [b.proj_apply_basis_mem, smul_ite, smul_zero, ← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      tauto
    have hnorm_A' : ‖∑ i ∈ A', a i • b i‖ ≤ C * ‖∑ i ∈ A, a i • b i‖ := by
      rw [hproj_I]
      exact (b.proj I).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_right (b.norm_proj_le_nnNormProjBound I) (norm_nonneg _))
    have hnorm_compl : ‖∑ i ∈ A \ I, a i • b i‖ ≤ C * ‖∑ i ∈ A, a i • b i‖ := by
      rw [hproj_compl]
      exact (b.proj (A \ I)).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_right (b.norm_proj_le_nnNormProjBound (A \ I)) (norm_nonneg _))
    have hsplit_perm :
        ∑ i ∈ A, a i • b (π i) =
          (∑ i ∈ A', a i • b (π i)) + (∑ i ∈ A \ I, a i • b i) := by
      have h1 : ∑ i ∈ A, a i • b (π i) =
          (∑ i ∈ A', a i • b (π i)) + (∑ i ∈ A \ I, a i • b (π i)) := by
        rw [← Finset.sum_inter_add_sum_sdiff A I (fun i ↦ a i • b (π i))]
      rw [h1]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have hni : i ∉ I := (Finset.mem_sdiff.mp hi).2
      rw [houtside i hni]
    have htri :
        ‖∑ i ∈ A, a i • b (π i)‖ ≤
          ‖∑ i ∈ A', a i • b (π i)‖ + ‖∑ i ∈ A \ I, a i • b i‖ := by
      rw [hsplit_perm]
      exact norm_add_le _ _
    have hbig' : ((k : ℝ) + 1) * ‖∑ i ∈ A', a i • b i‖ < ‖∑ i ∈ A', a i • b (π i)‖ := by
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      calc ((k : ℝ) + 1) * ‖∑ i ∈ A', a i • b i‖
          ≤ ((k : ℝ) + 1) * (C * ‖∑ i ∈ A, a i • b i‖) :=
            mul_le_mul_of_nonneg_left hnorm_A' hk_pos.le
        _ = ((k : ℝ) * C + C) * ‖∑ i ∈ A, a i • b i‖ := by ring
        _ ≤ ((k : ℝ) * C + C + 1) * ‖∑ i ∈ A, a i • b i‖ := by
            nlinarith [norm_nonneg (∑ i ∈ A, a i • b i)]
        _ = (K - C) * ‖∑ i ∈ A, a i • b i‖ := by dsimp [K]; ring
        _ < ‖∑ i ∈ A, a i • b (π i)‖ - C * ‖∑ i ∈ A, a i • b i‖ := by linarith
        _ ≤ ‖∑ i ∈ A, a i • b (π i)‖ - ‖∑ i ∈ A \ I, a i • b i‖ := by linarith
        _ ≤ ‖∑ i ∈ A', a i • b (π i)‖ := by linarith
    exact ⟨N, π, A', a, hMN, houtside, Finset.inter_subset_right, hbig'⟩
  let M : ℕ → ℕ := Nat.rec 0 (fun k Mk ↦ Classical.choose (hstep Mk k))
  let π : ℕ → Equiv.Perm ℕ := fun k ↦ Classical.choose (Classical.choose_spec (hstep (M k) k))
  let A : ℕ → Finset ℕ := fun k ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hstep (M k) k)))
  let a : ℕ → ℕ → 𝕜 := fun k ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hstep (M k) k))))
  have hM_lt : ∀ k : ℕ, M k < M (k + 1) := fun k ↦
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hstep (M k) k))))).1
  have hπ_out : ∀ k n, n ∉ Finset.Ico (M k) (M (k + 1)) → π k n = n := fun k ↦
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hstep (M k) k))))).2.1
  have hA_sub : ∀ k : ℕ, A k ⊆ Finset.Ico (M k) (M (k + 1)) := fun k ↦
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hstep (M k) k))))).2.2.1
  have hbig : ∀ k : ℕ,
      ((k : ℝ) + 1) * ‖∑ i ∈ A k, a k i • b i‖ < ‖∑ i ∈ A k, a k i • b (π k i)‖ := fun k ↦
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hstep (M k) k))))).2.2.2
  have hM_strict : StrictMono M := strictMono_nat_of_lt_succ hM_lt
  have hmem_Ico : ∀ n : ℕ, ∃ k : ℕ, n < M (k + 1) := fun n ↦
    ⟨n, lt_of_le_of_lt (hM_strict.id_le n) (hM_lt n)⟩
  let idx : ℕ → ℕ := fun n ↦ Nat.find (hmem_Ico n)
  have hidx_mem : ∀ n : ℕ, n ∈ Finset.Ico (M (idx n)) (M (idx n + 1)) := by
    intro n
    rw [Finset.mem_Ico]
    refine ⟨?_, Nat.find_spec (hmem_Ico n)⟩
    rcases hk : idx n with _ | k
    · change M 0 ≤ n
      exact Nat.zero_le n
    · have hk_lt : k < idx n := by omega
      exact not_lt.mp (Nat.find_min (hmem_Ico n) hk_lt)
  have hidx_eq : ∀ n k, n ∈ Finset.Ico (M k) (M (k + 1)) → idx n = k := by
    intro n k hn
    rw [Finset.mem_Ico] at hn
    apply le_antisymm
    · exact Nat.find_min' (hmem_Ico n) hn.2
    · by_contra hlt
      rw [not_le] at hlt
      have h1 : M (idx n + 1) ≤ M k := hM_strict.monotone (Nat.succ_le_of_lt hlt)
      have h2 : n < M (idx n + 1) := (Finset.mem_Ico.mp (hidx_mem n)).2
      omega
  have hπ_in : ∀ k n, n ∈ Finset.Ico (M k) (M (k + 1)) →
      π k n ∈ Finset.Ico (M k) (M (k + 1)) := by
    intro k n hn
    by_contra hnout
    have hfix := hπ_out k (π k n) hnout
    have hinj : π k n = n := (π k).injective hfix
    rw [hinj] at hnout
    exact hnout hn
  have hπ_symm_in : ∀ k n, n ∈ Finset.Ico (M k) (M (k + 1)) →
      (π k).symm n ∈ Finset.Ico (M k) (M (k + 1)) := by
    intro k n hn
    by_contra hnout
    have hfix := hπ_out k ((π k).symm n) hnout
    rw [(π k).apply_symm_apply] at hfix
    exact hnout (hfix ▸ hn)
  let e : ℕ ≃ ℕ :=
    { toFun := fun n ↦ π (idx n) n
      invFun := fun n ↦ (π (idx n)).symm n
      left_inv := fun n ↦ by
        have hin : π (idx n) n ∈ Finset.Ico (M (idx n)) (M (idx n + 1)) :=
          hπ_in (idx n) n (hidx_mem n)
        change (π (idx (π (idx n) n))).symm (π (idx n) n) = n
        rw [hidx_eq _ _ hin, (π (idx n)).symm_apply_apply]
      right_inv := fun n ↦ by
        have hin : (π (idx n)).symm n ∈ Finset.Ico (M (idx n)) (M (idx n + 1)) :=
          hπ_symm_in (idx n) n (hidx_mem n)
        change π (idx ((π (idx n)).symm n)) ((π (idx n)).symm n) = n
        rw [hidx_eq _ _ hin, (π (idx n)).apply_symm_apply] }
  obtain ⟨T, hT⟩ := (GeneralSchauderBasis.isEquivalent_def _ _).1 ((b.isSymmetric_def).1 hb e.symm)
  obtain ⟨k, hk⟩ := exists_nat_gt ‖(T.symm : X →L[𝕜] X)‖
  have hTe : ∀ i ∈ A k, T.symm (b i) = b (π k i) := by
    intro i hi
    have hmem : i ∈ Finset.Ico (M k) (M (k + 1)) := hA_sub k hi
    have he_i : e i = π k i := by
      change π (idx i) i = π k i
      rw [hidx_eq i k hmem]
    have h := hT i
    simp only [UnconditionalSchauderBasis.coe_reindex, Function.comp_apply,
      Equiv.symm_symm, he_i] at h
    calc T.symm (b i) = T.symm (T (b (π k i))) := congrArg T.symm h.symm
      _ = b (π k i) := T.symm_apply_apply _
  have hmap : T.symm (∑ i ∈ A k, a k i • b i) = ∑ i ∈ A k, a k i • b (π k i) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul, hTe i hi]
  have hnorm_le :
      ‖∑ i ∈ A k, a k i • b (π k i)‖ ≤ ‖(T.symm : X →L[𝕜] X)‖ * ‖∑ i ∈ A k, a k i • b i‖ := by
    rw [← hmap]
    exact (T.symm : X →L[𝕜] X).le_opNorm _
  have hnorm_pos : 0 < ‖∑ i ∈ A k, a k i • b i‖ := by
    by_contra hle
    have h0 : ‖∑ i ∈ A k, a k i • b i‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    have hbigk := hbig k
    rw [h0, mul_zero] at hbigk
    have hsum0 : ∑ i ∈ A k, a k i • b i = 0 := norm_eq_zero.mp h0
    have ha0 : ∀ i ∈ A k, a k i = 0 := by
      intro i hi
      have hc := congrArg (b.coord i) hsum0
      rw [b.coord_sum _ hi, map_zero] at hc
      exact hc
    have hperm0 : ∑ i ∈ A k, a k i • b (π k i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [ha0 i hi]
    rw [hperm0, norm_zero] at hbigk
    exact lt_irrefl _ hbigk
  have hlt_op : (k : ℝ) + 1 < ‖(T.symm : X →L[𝕜] X)‖ :=
    lt_of_mul_lt_mul_right (lt_of_lt_of_le (hbig k) hnorm_le) hnorm_pos.le
  linarith

private lemma exists_perm_eq_on_of_strictMono (M₀ : ℕ) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (A₁ : Finset ℕ) (hA₁ : ∀ i ∈ A₁, M₀ ≤ i) :
    ∃ π : Equiv.Perm ℕ, (∀ n < M₀, π n = n) ∧ (∃ N, ∀ n ≥ N, π n = n) ∧
      ∀ i ∈ A₁, π i = φ i := by
  classical
  let S : Finset ℕ := A₁ ∪ A₁.image φ
  have hS_ge : ∀ n ∈ S, M₀ ≤ n := by
    intro n hn
    rcases Finset.mem_union.mp hn with h1 | h2
    · exact hA₁ n h1
    · rcases Finset.mem_image.mp h2 with ⟨i, hi, rfl⟩
      exact le_trans (hA₁ i hi) (hφ.id_le i)
  let B₁ : Finset ↥S := Finset.univ.filter (fun x : ↥S ↦ (x : ℕ) ∈ A₁)
  let B₂ : Finset ↥S := Finset.univ.filter (fun x : ↥S ↦ (x : ℕ) ∈ A₁.image φ)
  have hcardB : B₁.card = B₂.card := by
    have h1 : B₁.card = A₁.card := by
      refine Finset.card_bij (s := B₁) (t := A₁) (fun x _ ↦ (x : ℕ)) ?_ ?_ ?_
      · intro x hx; exact (Finset.mem_filter.mp hx).2
      · intro x _ y _ h; exact Subtype.ext h
      · intro i hi
        exact ⟨⟨i, Finset.mem_union_left _ hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
    have h2 : B₂.card = (A₁.image φ).card := by
      refine Finset.card_bij (s := B₂) (t := A₁.image φ) (fun x _ ↦ (x : ℕ)) ?_ ?_ ?_
      · intro x hx; exact (Finset.mem_filter.mp hx).2
      · intro x _ y _ h; exact Subtype.ext h
      · intro i hi
        exact ⟨⟨i, Finset.mem_union_right _ hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
    rw [h1, h2, Finset.card_image_of_injective _ hφ.injective]
  have hcardC : (Finset.univ \ B₁).card = (Finset.univ \ B₂).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), hcardB]
  let eC : ↥(Finset.univ \ B₁) ≃ ↥(Finset.univ \ B₂) := Finset.equivOfCardEq hcardC
  let eC' : {x : ↥S // ¬ x ∈ B₁} ≃ {x : ↥S // ¬ x ∈ B₂} :=
    (Equiv.subtypeEquivRight (by simp)).trans
      (eC.trans (Equiv.subtypeEquivRight (by simp)))
  let eB : ↥B₁ ≃ ↥B₂ :=
    { toFun := fun x ↦
        ⟨⟨φ x.1.1, Finset.mem_union_right _
          (Finset.mem_image_of_mem φ (Finset.mem_filter.mp x.2).2)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_image_of_mem φ (Finset.mem_filter.mp x.2).2⟩⟩
      invFun := fun y ↦
        let i := Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp y.2).2)
        have hi : i ∈ A₁ ∧ φ i = y.1.1 :=
          Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp y.2).2)
        ⟨⟨i, Finset.mem_union_left _ hi.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1⟩⟩
      left_inv := fun x ↦ by
        ext
        have hx : (x.1 : ℕ) ∈ A₁ := (Finset.mem_filter.mp x.2).2
        have hi := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem φ hx))
        exact hφ.injective hi.2
      right_inv := fun y ↦ by
        ext
        have hy : (y.1 : ℕ) ∈ A₁.image φ := (Finset.mem_filter.mp y.2).2
        exact (Classical.choose_spec (Finset.mem_image.mp hy)).2 }
  let eS : Equiv.Perm ↥S :=
    (Equiv.sumCompl (· ∈ B₁)).symm.trans ((Equiv.sumCongr eB eC').trans (Equiv.sumCompl (· ∈ B₂)))
  let π : Equiv.Perm ℕ := Equiv.Perm.ofSubtype eS
  refine ⟨π, ?_, ⟨S.sup id + 1, ?_⟩, ?_⟩
  · intro n hn
    have hnotin : n ∉ S := fun h ↦ absurd (hS_ge n h) (not_le.mpr hn)
    exact Equiv.Perm.ofSubtype_apply_of_not_mem eS hnotin
  · intro n hn
    have hnotin : n ∉ S := fun h ↦ by
      have hle : n ≤ S.sup id := Finset.le_sup (f := id) h
      omega
    exact Equiv.Perm.ofSubtype_apply_of_not_mem eS hnotin
  · intro i hi
    have hiS : i ∈ S := Finset.mem_union_left _ hi
    have hiB₁ : (⟨i, hiS⟩ : ↥S) ∈ B₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    change (Equiv.Perm.ofSubtype eS) i = φ i
    rw [Equiv.Perm.ofSubtype_apply_of_mem eS hiS]
    have hsum : (Equiv.sumCompl (· ∈ B₁)).symm ⟨i, hiS⟩ = Sum.inl ⟨⟨i, hiS⟩, hiB₁⟩ := by
      rw [Equiv.symm_apply_eq]
      rfl
    simp only [eS, Equiv.trans_apply, hsum, Equiv.sumCongr_apply, Sum.map_inl]
    rfl

/-- Every symmetric unconditional Schauder basis on `ℕ` is subsymmetric. -/
theorem isSubsymmetric_of_isSymmetric [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) (hb : b.IsSymmetric) : b.IsSubsymmetric := by
  classical
  obtain ⟨⟨δ, hδ, hb_low⟩, ⟨M_norm, hb_upp⟩⟩ :=
    (b.isSeminormalized_iff).1 (isSeminormalized_of_isSymmetric b hb)
  obtain ⟨M₀, K₀, hK₀, htail⟩ := exists_tailPermBound b hb
  let C : ℝ := (b.nnNormProjBound : ℝ)
  have hC : 0 ≤ C := NNReal.coe_nonneg _
  have hM_norm0 : 0 ≤ M_norm := le_trans (norm_nonneg (b 0)) (hb_upp 0)
  let K : ℝ := max 1 (M₀ * (C * M_norm / δ) + K₀ * C)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hK_ge : M₀ * (C * M_norm / δ) + K₀ * C ≤ K := le_max_right _ _
  rw [b.isSubsymmetric_def]
  refine ⟨K, hK1, fun φ hφ ↦ ?_⟩
  rw [b.isKEquivalentToSeq_def]
  refine ⟨hK1, fun A a ↦ ?_⟩
  let A₀ : Finset ℕ := A ∩ Finset.range M₀
  let A₁ : Finset ℕ := A \ Finset.range M₀
  have hA₁_ge : ∀ i ∈ A₁, M₀ ≤ i := by
    intro i hi
    have hnot : i ∉ Finset.range M₀ := (Finset.mem_sdiff.mp hi).2
    exact not_lt.mp (Finset.mem_range.not.mp hnot)
  obtain ⟨π, hπ_lt, ⟨N, hπ_ge⟩, hπ_on⟩ := exists_perm_eq_on_of_strictMono M₀ hφ A₁ hA₁_ge
  have hπ_symm_lt : ∀ n < M₀, π.symm n = n := fun n hn ↦
    π.symm_apply_eq.mpr (hπ_lt n hn).symm
  have hπ_symm_ge : ∀ n ≥ N, π.symm n = n := fun n hn ↦
    π.symm_apply_eq.mpr (hπ_ge n hn).symm
  have hA₀_card : (A₀.card : ℝ) ≤ M₀ := by
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_range M₀)
  have ha_le_orig : ∀ i ∈ A, ‖a i‖ ≤ (C / δ) * ‖∑ j ∈ A, a j • b j‖ := by
    intro i hi
    have hproj : b.proj {i} (∑ j ∈ A, a j • b j) = a i • b i := by
      rw [b.proj_apply, Finset.sum_singleton, b.coord_sum _ hi]
    have hle : ‖a i‖ * δ ≤ C * ‖∑ j ∈ A, a j • b j‖ := by
      calc ‖a i‖ * δ ≤ ‖a i‖ * ‖b i‖ := mul_le_mul_of_nonneg_left (hb_low i) (norm_nonneg _)
        _ = ‖a i • b i‖ := (norm_smul _ _).symm
        _ = ‖b.proj {i} (∑ j ∈ A, a j • b j)‖ := by rw [hproj]
        _ ≤ C * ‖∑ j ∈ A, a j • b j‖ :=
            (b.proj {i}).le_opNorm _ |>.trans
              (mul_le_mul_of_nonneg_right (b.norm_proj_le_nnNormProjBound {i}) (norm_nonneg _))
    calc ‖a i‖ = (‖a i‖ * δ) / δ := (mul_div_cancel_right₀ _ hδ.ne').symm
      _ ≤ (C * ‖∑ j ∈ A, a j • b j‖) / δ := div_le_div_of_nonneg_right hle hδ.le
      _ = (C / δ) * ‖∑ j ∈ A, a j • b j‖ := by ring
  have ha_le_sub : ∀ i ∈ A, ‖a i‖ ≤ (C / δ) * ‖∑ j ∈ A, a j • b (φ j)‖ := by
    intro i hi
    have hcoord : b.coord (φ i) (∑ j ∈ A, a j • b (φ j)) = a i := by
      rw [map_sum, Finset.sum_eq_single i]
      · simp [b.ortho]
      · intro j _ hji
        simp [map_smul, b.ortho, hφ.injective.ne hji]
      · intro hi'
        exact absurd hi hi'
    have hproj : b.proj {φ i} (∑ j ∈ A, a j • b (φ j)) = a i • b (φ i) := by
      rw [b.proj_apply, Finset.sum_singleton, hcoord]
    have hle : ‖a i‖ * δ ≤ C * ‖∑ j ∈ A, a j • b (φ j)‖ := by
      calc ‖a i‖ * δ ≤ ‖a i‖ * ‖b (φ i)‖ :=
            mul_le_mul_of_nonneg_left (hb_low (φ i)) (norm_nonneg _)
        _ = ‖a i • b (φ i)‖ := (norm_smul _ _).symm
        _ = ‖b.proj {φ i} (∑ j ∈ A, a j • b (φ j))‖ := by rw [hproj]
        _ ≤ C * ‖∑ j ∈ A, a j • b (φ j)‖ :=
            (b.proj {φ i}).le_opNorm _ |>.trans
              (mul_le_mul_of_nonneg_right
                (b.norm_proj_le_nnNormProjBound {φ i}) (norm_nonneg _))
    calc ‖a i‖ = (‖a i‖ * δ) / δ := (mul_div_cancel_right₀ _ hδ.ne').symm
      _ ≤ (C * ‖∑ j ∈ A, a j • b (φ j)‖) / δ := div_le_div_of_nonneg_right hle hδ.le
      _ = (C / δ) * ‖∑ j ∈ A, a j • b (φ j)‖ := by ring
  have hA₀_sub : ‖∑ i ∈ A₀, a i • b (φ i)‖ ≤
      (M₀ * (C * M_norm / δ)) * ‖∑ j ∈ A, a j • b j‖ := by
    calc ‖∑ i ∈ A₀, a i • b (φ i)‖
        ≤ ∑ i ∈ A₀, ‖a i • b (φ i)‖ := norm_sum_le _ _
      _ = ∑ i ∈ A₀, ‖a i‖ * ‖b (φ i)‖ := by simp [norm_smul]
      _ ≤ ∑ i ∈ A₀, ((C / δ) * ‖∑ j ∈ A, a j • b j‖) * M_norm := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul (ha_le_orig i (Finset.mem_inter.mp hi).1) (hb_upp (φ i))
            (norm_nonneg _) (by positivity)
      _ = (A₀.card : ℝ) * ((C * M_norm / δ) * ‖∑ j ∈ A, a j • b j‖) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ M₀ * ((C * M_norm / δ) * ‖∑ j ∈ A, a j • b j‖) := by
          exact mul_le_mul_of_nonneg_right hA₀_card (by positivity)
      _ = (M₀ * (C * M_norm / δ)) * ‖∑ j ∈ A, a j • b j‖ := by ring
  have hA₀_orig : ‖∑ i ∈ A₀, a i • b i‖ ≤
      (M₀ * (C * M_norm / δ)) * ‖∑ j ∈ A, a j • b (φ j)‖ := by
    calc ‖∑ i ∈ A₀, a i • b i‖
        ≤ ∑ i ∈ A₀, ‖a i • b i‖ := norm_sum_le _ _
      _ = ∑ i ∈ A₀, ‖a i‖ * ‖b i‖ := by simp [norm_smul]
      _ ≤ ∑ i ∈ A₀, ((C / δ) * ‖∑ j ∈ A, a j • b (φ j)‖) * M_norm := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul (ha_le_sub i (Finset.mem_inter.mp hi).1) (hb_upp i)
            (norm_nonneg _) (by positivity)
      _ = (A₀.card : ℝ) * ((C * M_norm / δ) * ‖∑ j ∈ A, a j • b (φ j)‖) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ M₀ * ((C * M_norm / δ) * ‖∑ j ∈ A, a j • b (φ j)‖) := by
          exact mul_le_mul_of_nonneg_right hA₀_card (by positivity)
      _ = (M₀ * (C * M_norm / δ)) * ‖∑ j ∈ A, a j • b (φ j)‖ := by ring
  have hproj_A₁_orig : ∑ i ∈ A₁, a i • b i = b.proj A₁ (∑ j ∈ A, a j • b j) := by
    rw [map_sum, Finset.sum_congr rfl (fun i _ ↦ map_smul _ _ _)]
    simp only [b.proj_apply_basis_mem, smul_ite, smul_zero, ← Finset.sum_filter]
    congr 1
    ext i
    simp [A₁, Finset.mem_sdiff, Finset.mem_filter]
  have hnorm_A₁_orig : ‖∑ i ∈ A₁, a i • b i‖ ≤ C * ‖∑ j ∈ A, a j • b j‖ := by
    rw [hproj_A₁_orig]
    exact (b.proj A₁).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right (b.norm_proj_le_nnNormProjBound A₁) (norm_nonneg _))
  have hproj_A₁_sub :
      ∑ i ∈ A₁, a i • b (φ i) = b.proj (A₁.image φ) (∑ j ∈ A, a j • b (φ j)) := by
    rw [map_sum, Finset.sum_congr rfl (fun i _ ↦ map_smul _ _ _)]
    simp only [b.proj_apply_basis_mem, smul_ite, smul_zero, ← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun hj ↦ ⟨(Finset.mem_sdiff.mp hj).1, j, hj, rfl⟩,
      fun ⟨_, a, ha, ha_eq⟩ ↦ hφ.injective ha_eq ▸ ha⟩
  have hnorm_A₁_sub : ‖∑ i ∈ A₁, a i • b (φ i)‖ ≤ C * ‖∑ j ∈ A, a j • b (φ j)‖ := by
    rw [hproj_A₁_sub]
    exact (b.proj (A₁.image φ)).le_opNorm _ |>.trans
      (mul_le_mul_of_nonneg_right (b.norm_proj_le_nnNormProjBound (A₁.image φ)) (norm_nonneg _))
  have hA₁_sub : ‖∑ i ∈ A₁, a i • b (φ i)‖ ≤ (K₀ * C) * ‖∑ j ∈ A, a j • b j‖ := by
    have h1 : ∑ i ∈ A₁, a i • b (φ i) = ∑ i ∈ A₁, a i • b (π i) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hπ_on i hi]
    calc ‖∑ i ∈ A₁, a i • b (φ i)‖ = ‖∑ i ∈ A₁, a i • b (π i)‖ := by rw [h1]
      _ ≤ K₀ * ‖∑ i ∈ A₁, a i • b i‖ := htail π hπ_lt ⟨N, hπ_ge⟩ A₁ a
      _ ≤ K₀ * (C * ‖∑ j ∈ A, a j • b j‖) := mul_le_mul_of_nonneg_left hnorm_A₁_orig (by linarith)
      _ = (K₀ * C) * ‖∑ j ∈ A, a j • b j‖ := by ring
  have hA₁_orig : ‖∑ i ∈ A₁, a i • b i‖ ≤ (K₀ * C) * ‖∑ j ∈ A, a j • b (φ j)‖ := by
    let B : Finset ℕ := A₁.image φ
    have hsum_B : ∑ j ∈ B, a (π.symm j) • b (π.symm j) = ∑ i ∈ A₁, a i • b i := by
      dsimp [B]
      rw [Finset.sum_image (fun x _ y _ h ↦ hφ.injective h)]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← hπ_on i hi, π.symm_apply_apply]
    have hsum_B' : ∑ j ∈ B, a (π.symm j) • b j = ∑ i ∈ A₁, a i • b (φ i) := by
      dsimp [B]
      rw [Finset.sum_image (fun x _ y _ h ↦ hφ.injective h)]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← hπ_on i hi, π.symm_apply_apply, hπ_on i hi]
    calc ‖∑ i ∈ A₁, a i • b i‖ = ‖∑ j ∈ B, a (π.symm j) • b (π.symm j)‖ := by rw [hsum_B]
      _ ≤ K₀ * ‖∑ j ∈ B, a (π.symm j) • b j‖ :=
          htail π.symm hπ_symm_lt ⟨N, hπ_symm_ge⟩ B (fun j ↦ a (π.symm j))
      _ = K₀ * ‖∑ i ∈ A₁, a i • b (φ i)‖ := by rw [hsum_B']
      _ ≤ K₀ * (C * ‖∑ j ∈ A, a j • b (φ j)‖) :=
          mul_le_mul_of_nonneg_left hnorm_A₁_sub (by linarith)
      _ = (K₀ * C) * ‖∑ j ∈ A, a j • b (φ j)‖ := by ring
  have hsplit_sub :
      ∑ i ∈ A, a i • b (φ i) = (∑ i ∈ A₀, a i • b (φ i)) + (∑ i ∈ A₁, a i • b (φ i)) :=
    (Finset.sum_inter_add_sum_sdiff A (Finset.range M₀) (fun i ↦ a i • b (φ i))).symm
  have hsplit_orig :
      ∑ i ∈ A, a i • b i = (∑ i ∈ A₀, a i • b i) + (∑ i ∈ A₁, a i • b i) :=
    (Finset.sum_inter_add_sum_sdiff A (Finset.range M₀) (fun i ↦ a i • b i)).symm
  have hupp_bound : ‖∑ i ∈ A, a i • b (φ i)‖ ≤ K * ‖∑ j ∈ A, a j • b j‖ := by
    calc ‖∑ i ∈ A, a i • b (φ i)‖
        ≤ ‖∑ i ∈ A₀, a i • b (φ i)‖ + ‖∑ i ∈ A₁, a i • b (φ i)‖ := by
          rw [hsplit_sub]; exact norm_add_le _ _
      _ ≤ (M₀ * (C * M_norm / δ) + K₀ * C) * ‖∑ j ∈ A, a j • b j‖ := by linarith
      _ ≤ K * ‖∑ j ∈ A, a j • b j‖ := mul_le_mul_of_nonneg_right hK_ge (norm_nonneg _)
  have hlow_bound : ‖∑ i ∈ A, a i • b i‖ ≤ K * ‖∑ j ∈ A, a j • b (φ j)‖ := by
    calc ‖∑ i ∈ A, a i • b i‖
        ≤ ‖∑ i ∈ A₀, a i • b i‖ + ‖∑ i ∈ A₁, a i • b i‖ := by
          rw [hsplit_orig]; exact norm_add_le _ _
      _ ≤ (M₀ * (C * M_norm / δ) + K₀ * C) * ‖∑ j ∈ A, a j • b (φ j)‖ := by linarith
      _ ≤ K * ‖∑ j ∈ A, a j • b (φ j)‖ := mul_le_mul_of_nonneg_right hK_ge (norm_nonneg _)
  refine ⟨?_, hlow_bound⟩
  rw [one_div, inv_mul_le_iff₀ hK0]
  exact hupp_bound

private lemma exists_subseq_embedding [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) (hb : b.IsSymmetric)
    {nSeq : ℕ → ℕ} (hn : StrictMono nSeq) :
    ∃ (K : ℝ) (S : X →L[𝕜] X), 1 ≤ K ∧ (∀ m : ℕ, S (b m) = b (nSeq m)) ∧
      ∀ x : X, (1 / K) * ‖x‖ ≤ ‖S x‖ ∧ ‖S x‖ ≤ K * ‖x‖ := by
  classical
  obtain ⟨K, hK, hsub⟩ := (b.isSubsymmetric_def).1 (isSubsymmetric_of_isSymmetric b hb)
  have hsub_n := (b.isKEquivalentToSeq_def _ _).1 (hsub nSeq hn)
  have hsumm_S : ∀ x : X, Summable (fun m : ℕ ↦ b.coord m x • b (nSeq m)) := by
    intro x
    rw [summable_iff_cauchySeq_finset, cauchySeq_finset_iff_vanishing_norm]
    intro ε hε
    have hvan := cauchySeq_finset_iff_vanishing_norm.mp
      (summable_iff_cauchySeq_finset.mp (b.expansion x).summable)
    have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
    obtain ⟨s, hs⟩ := hvan (ε / K) (div_pos hε hK0)
    refine ⟨s, fun t ht ↦ ?_⟩
    calc ‖∑ m ∈ t, b.coord m x • b (nSeq m)‖
        ≤ K * ‖∑ m ∈ t, b.coord m x • b m‖ := by
          have h := (hsub_n.2 t (fun m ↦ b.coord m x)).1
          rwa [one_div, inv_mul_le_iff₀ hK0] at h
      _ < K * (ε / K) := mul_lt_mul_of_pos_left (hs t ht) hK0
      _ = ε := mul_div_cancel₀ _ hK0.ne'
  let S : X →L[𝕜] X :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ ∑' m : ℕ, b.coord m x • b (nSeq m)
        map_add' := fun x y ↦ by
          simp only [map_add, add_smul]
          exact (hsumm_S x).tsum_add (hsumm_S y)
        map_smul' := fun c x ↦ by
          simp only [map_smul, RingHom.id_apply, smul_eq_mul, mul_smul]
          exact (hsumm_S x).tsum_const_smul c }
      K
      fun x ↦ by
        have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
        have h1 : Filter.Tendsto (fun A : Finset ℕ ↦ ‖∑ m ∈ A, b.coord m x • b (nSeq m)‖)
            Filter.atTop (nhds ‖∑' m : ℕ, b.coord m x • b (nSeq m)‖) :=
          (hsumm_S x).hasSum.norm
        have h2 : Filter.Tendsto (fun A : Finset ℕ ↦ K * ‖∑ m ∈ A, b.coord m x • b m‖)
            Filter.atTop (nhds (K * ‖x‖)) :=
          (b.expansion x).norm.const_mul K
        exact le_of_tendsto_of_tendsto h1 h2
          (Filter.Eventually.of_forall fun A ↦ by
            have h := (hsub_n.2 A (fun m ↦ b.coord m x)).1
            rwa [one_div, inv_mul_le_iff₀ hK0] at h)
  refine ⟨K, S, hK, fun m ↦ ?_, fun x ↦ ?_⟩
  · have hterm : (fun k : ℕ ↦ b.coord k (b m) • b (nSeq k)) =
        fun k ↦ if k = m then b (nSeq m) else 0 := by
      ext k
      simp only [b.ortho, Pi.single_apply]
      split_ifs with h
      · subst h; simp
      · simp
    change (∑' k : ℕ, b.coord k (b m) • b (nSeq k)) = b (nSeq m)
    rw [hterm, tsum_ite_eq]
  · have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
    have hlow : ‖x‖ ≤ K * ‖S x‖ := by
      have h1 : Filter.Tendsto (fun A : Finset ℕ ↦ ‖∑ m ∈ A, b.coord m x • b m‖)
          Filter.atTop (nhds ‖x‖) := (b.expansion x).norm
      have h2 : Filter.Tendsto (fun A : Finset ℕ ↦ K * ‖∑ m ∈ A, b.coord m x • b (nSeq m)‖)
          Filter.atTop (nhds (K * ‖S x‖)) :=
        ((hsumm_S x).hasSum.norm).const_mul K
      exact le_of_tendsto_of_tendsto h1 h2
        (Filter.Eventually.of_forall fun A ↦ (hsub_n.2 A (fun m ↦ b.coord m x)).2)
    refine ⟨?_, S.le_opNorm x |>.trans (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ (by linarith) _) (norm_nonneg _))⟩
    rw [one_div, inv_mul_le_iff₀ hK0]
    exact hlow

/-- **Remark 1.6 (`main.tex:126-128`, summability with subsequence)**: for a symmetric unconditional
Schauder basis `b` on `ℕ`, if `∑' j, coeff j • b j` converges, then
`∑' j, coeff j • b (nSeq (part (i, j)))` converges for every strictly increasing `nSeq : ℕ → ℕ`,
every partition `part : ℕ × ℕ ≃ ℕ`, and every `i : ℕ`. -/
theorem summable_infBlockBasis_term_of_isSymmetric_subseq [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) (hb : b.IsSymmetric)
    {coeff : ℕ → 𝕜} (hsumm : Summable (fun j ↦ coeff j • b j))
    {nSeq : ℕ → ℕ} (hn : StrictMono nSeq) (part : ℕ × ℕ ≃ ℕ) (i : ℕ) :
    Summable (fun j ↦ coeff j • b (nSeq (part (i, j)))) := by
  obtain ⟨_, S, _, hS_b, _⟩ := exists_subseq_embedding b hb hn
  have hrow := summable_infBlockBasis_term_of_isSymmetric b hb hsumm part i
  have hmap := hrow.map S S.continuous
  dsimp only [Function.comp_def] at hmap
  have heq :
      (fun j ↦ S (coeff j • b (part (i, j)))) =
        fun j ↦ coeff j • b (nSeq (part (i, j))) := by
    ext j
    simp [map_smul, hS_b]
  rwa [heq] at hmap

/-- **Remark 1.6 (`main.tex:126-128`, mutual equivalence for arbitrary subsequences and
partitions)**: for a symmetric unconditional Schauder basis `b` on `ℕ` and
`Summable (fun j ↦ coeff j • b j)`, any strictly increasing `nSeq₁ nSeq₂ : ℕ → ℕ` and any
partitions `part₁ part₂ : ℕ × ℕ ≃ ℕ` yield uniformly equivalent infinite block sequences
`infBlockBasis b coeff nSeq₁ part₁` and `infBlockBasis b coeff nSeq₂ part₂`. -/
theorem infBlockBasis_subseq_isEquivalent_of_isSymmetric [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) (hb : b.IsSymmetric)
    {coeff : ℕ → 𝕜} (hsumm : Summable (fun j ↦ coeff j • b j))
    {nSeq₁ nSeq₂ : ℕ → ℕ} (hn₁ : StrictMono nSeq₁) (hn₂ : StrictMono nSeq₂)
    (part₁ part₂ : ℕ × ℕ ≃ ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (A : Finset ℕ) (a : ℕ → 𝕜),
      (1 / K) * ‖∑ i ∈ A, a i • infBlockBasis b coeff nSeq₂ part₂ i‖ ≤
        ‖∑ i ∈ A, a i • infBlockBasis b coeff nSeq₁ part₁ i‖ ∧
      ‖∑ i ∈ A, a i • infBlockBasis b coeff nSeq₁ part₁ i‖ ≤
        K * ‖∑ i ∈ A, a i • infBlockBasis b coeff nSeq₂ part₂ i‖ := by
  obtain ⟨K₁, S₁, hK₁, hS₁_b, hS₁_bd⟩ := exists_subseq_embedding b hb hn₁
  obtain ⟨K₂, S₂, hK₂, hS₂_b, hS₂_bd⟩ := exists_subseq_embedding b hb hn₂
  obtain ⟨K₀, hK₀, hpart⟩ := infBlockBasis_isEquivalent_of_isSymmetric b hb hsumm part₁ part₂
  have hS₁_block : ∀ i : ℕ,
      S₁ (infBlockBasis b coeff id part₁ i) = infBlockBasis b coeff nSeq₁ part₁ i := by
    intro i
    rw [infBlockBasis_def, infBlockBasis_def]
    simp only [id_eq]
    have hrow := summable_infBlockBasis_term_of_isSymmetric b hb hsumm part₁ i
    rw [S₁.map_tsum hrow]
    congr 1
    ext j
    simp [map_smul, hS₁_b]
  have hS₂_block : ∀ i : ℕ,
      S₂ (infBlockBasis b coeff id part₂ i) = infBlockBasis b coeff nSeq₂ part₂ i := by
    intro i
    rw [infBlockBasis_def, infBlockBasis_def]
    simp only [id_eq]
    have hrow := summable_infBlockBasis_term_of_isSymmetric b hb hsumm part₂ i
    rw [S₂.map_tsum hrow]
    congr 1
    ext j
    simp [map_smul, hS₂_b]
  let K : ℝ := K₁ * K₀ * K₂
  have hK1 : 1 ≤ K := by
    dsimp [K]
    have h12 : 1 ≤ K₁ * K₀ := by nlinarith
    nlinarith
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hK₁0 : 0 < K₁ := lt_of_lt_of_le zero_lt_one hK₁
  have hK₂0 : 0 < K₂ := lt_of_lt_of_le zero_lt_one hK₂
  have hK₀0 : 0 < K₀ := lt_of_lt_of_le zero_lt_one hK₀
  refine ⟨K, hK1, fun A a ↦ ?_⟩
  have hsum₁ : ∑ i ∈ A, a i • infBlockBasis b coeff nSeq₁ part₁ i =
      S₁ (∑ i ∈ A, a i • infBlockBasis b coeff id part₁ i) := by
    simp [map_sum, map_smul, hS₁_block]
  have hsum₂ : ∑ i ∈ A, a i • infBlockBasis b coeff nSeq₂ part₂ i =
      S₂ (∑ i ∈ A, a i • infBlockBasis b coeff id part₂ i) := by
    simp [map_sum, map_smul, hS₂_block]
  obtain ⟨hlow₀, hupp₀⟩ := hpart A a
  have hlow₀' : ‖∑ i ∈ A, a i • infBlockBasis b coeff id part₂ i‖ ≤
      K₀ * ‖∑ i ∈ A, a i • infBlockBasis b coeff id part₁ i‖ := by
    rwa [one_div, inv_mul_le_iff₀ hK₀0] at hlow₀
  have h1 : ‖∑ i ∈ A, a i • infBlockBasis b coeff nSeq₂ part₂ i‖ ≤
      K * ‖∑ i ∈ A, a i • infBlockBasis b coeff nSeq₁ part₁ i‖ := by
    rw [hsum₂, hsum₁]
    have hS₂_le := (hS₂_bd (∑ i ∈ A, a i • infBlockBasis b coeff id part₂ i)).2
    have hS₁_ge := (hS₁_bd (∑ i ∈ A, a i • infBlockBasis b coeff id part₁ i)).1
    rw [one_div, inv_mul_le_iff₀ hK₁0] at hS₁_ge
    calc ‖S₂ (∑ i ∈ A, a i • infBlockBasis b coeff id part₂ i)‖
        ≤ K₂ * ‖∑ i ∈ A, a i • infBlockBasis b coeff id part₂ i‖ := hS₂_le
      _ ≤ K₂ * (K₀ * ‖∑ i ∈ A, a i • infBlockBasis b coeff id part₁ i‖) :=
          mul_le_mul_of_nonneg_left hlow₀' hK₂0.le
      _ ≤ K₂ * (K₀ * (K₁ * ‖S₁ (∑ i ∈ A, a i • infBlockBasis b coeff id part₁ i)‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS₁_ge hK₀0.le) hK₂0.le
      _ = K * ‖S₁ (∑ i ∈ A, a i • infBlockBasis b coeff id part₁ i)‖ := by dsimp [K]; ring
  have h2 : ‖∑ i ∈ A, a i • infBlockBasis b coeff nSeq₁ part₁ i‖ ≤
      K * ‖∑ i ∈ A, a i • infBlockBasis b coeff nSeq₂ part₂ i‖ := by
    rw [hsum₁, hsum₂]
    have hS₁_le := (hS₁_bd (∑ i ∈ A, a i • infBlockBasis b coeff id part₁ i)).2
    have hS₂_ge := (hS₂_bd (∑ i ∈ A, a i • infBlockBasis b coeff id part₂ i)).1
    rw [one_div, inv_mul_le_iff₀ hK₂0] at hS₂_ge
    calc ‖S₁ (∑ i ∈ A, a i • infBlockBasis b coeff id part₁ i)‖
        ≤ K₁ * ‖∑ i ∈ A, a i • infBlockBasis b coeff id part₁ i‖ := hS₁_le
      _ ≤ K₁ * (K₀ * ‖∑ i ∈ A, a i • infBlockBasis b coeff id part₂ i‖) :=
          mul_le_mul_of_nonneg_left hupp₀ hK₁0.le
      _ ≤ K₁ * (K₀ * (K₂ * ‖S₂ (∑ i ∈ A, a i • infBlockBasis b coeff id part₂ i)‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS₂_ge hK₀0.le) hK₁0.le
      _ = K * ‖S₂ (∑ i ∈ A, a i • infBlockBasis b coeff id part₂ i)‖ := by dsimp [K]; ring
  refine ⟨?_, h2⟩
  rw [one_div, inv_mul_le_iff₀ hK_pos]
  exact h1

/-- **Remark 1.6 (`main.tex:126-128`, symmetry of infinite blocks for arbitrary subsequences)**:
for a symmetric unconditional Schauder basis `b` on `ℕ` and `Summable (fun j ↦ coeff j • b j)`,
every permutation `σ : ℕ ≃ ℕ` of `infBlockBasis b coeff nSeq part` (for any strictly increasing
`nSeq : ℕ → ℕ` and any partition `part : ℕ × ℕ ≃ ℕ`) is uniformly equivalent to
`infBlockBasis b coeff nSeq part` on finite linear combinations. -/
theorem infBlockBasis_subseq_permutation_bounds_of_isSymmetric [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) (hb : b.IsSymmetric)
    {coeff : ℕ → 𝕜} (hsumm : Summable (fun j ↦ coeff j • b j))
    {nSeq : ℕ → ℕ} (hn : StrictMono nSeq) (part : ℕ × ℕ ≃ ℕ) (σ : ℕ ≃ ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (A : Finset ℕ) (a : ℕ → 𝕜),
      (1 / K) * ‖∑ i ∈ A, a i • infBlockBasis b coeff nSeq part (σ i)‖ ≤
        ‖∑ i ∈ A, a i • infBlockBasis b coeff nSeq part i‖ ∧
      ‖∑ i ∈ A, a i • infBlockBasis b coeff nSeq part i‖ ≤
        K * ‖∑ i ∈ A, a i • infBlockBasis b coeff nSeq part (σ i)‖ := by
  let part' : ℕ × ℕ ≃ ℕ := (Equiv.prodCongr σ (Equiv.refl ℕ)).trans part
  have hpart' :
      ∀ i : ℕ, infBlockBasis b coeff nSeq part' i = infBlockBasis b coeff nSeq part (σ i) := by
    intro i
    simp [infBlockBasis_def, part']
  obtain ⟨K, hK, hbounds⟩ :=
    infBlockBasis_subseq_isEquivalent_of_isSymmetric b hb hsumm hn hn part part'
  refine ⟨K, hK, fun A a ↦ ?_⟩
  simpa only [hpart'] using hbounds A a

end InfiniteBlockSymmetric

section Remark1_6Counterexample

private def dyadicRevFun (n : ℕ) : ℕ :=
  let m := Nat.log 2 (n + 1)
  (2 ^ m - 1) + ((2 ^ (m + 1) - 2) - n)

private lemma dyadicRevFun_bounds (n : ℕ) :
    let m := Nat.log 2 (n + 1)
    2 ^ m - 1 ≤ n ∧ n ≤ 2 ^ (m + 1) - 2 := by
  intro m
  have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hlo : 2 ^ m ≤ n + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  have hhi : n + 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 1)
  have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  omega

private lemma dyadicRevFun_log (n : ℕ) :
    Nat.log 2 (dyadicRevFun n + 1) = Nat.log 2 (n + 1) := by
  set m := Nat.log 2 (n + 1)
  obtain ⟨hlo, hhi⟩ := dyadicRevFun_bounds n
  change 2 ^ m - 1 ≤ n at hlo
  change n ≤ 2 ^ (m + 1) - 2 at hhi
  have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have hy_lo : 2 ^ m ≤ dyadicRevFun n + 1 := by
    change 2 ^ m ≤ (2 ^ m - 1) + ((2 ^ (m + 1) - 2) - n) + 1
    omega
  have hy_hi : dyadicRevFun n + 1 < 2 ^ (m + 1) := by
    change (2 ^ m - 1) + ((2 ^ (m + 1) - 2) - n) + 1 < 2 ^ (m + 1)
    omega
  exact (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr ⟨hy_lo, hy_hi⟩

private lemma dyadicRevFun_involutive : Function.Involutive dyadicRevFun := by
  intro n
  have hlog := dyadicRevFun_log n
  obtain ⟨hlo, hhi⟩ := dyadicRevFun_bounds n
  dsimp only [dyadicRevFun] at hlog ⊢
  rw [hlog]
  have hpow : 1 ≤ 2 ^ Nat.log 2 (n + 1) := Nat.one_le_two_pow
  have hpow2 : 2 ^ (Nat.log 2 (n + 1) + 1) = 2 * 2 ^ Nat.log 2 (n + 1) := by ring
  omega

private def dyadicRev : ℕ ≃ ℕ :=
  ⟨dyadicRevFun, dyadicRevFun, dyadicRevFun_involutive, dyadicRevFun_involutive⟩

private lemma dyadicRev_le_two_mul (n : ℕ) : dyadicRev n ≤ 2 * n := by
  change dyadicRevFun n ≤ 2 * n
  obtain ⟨hlo, hhi⟩ := dyadicRevFun_bounds n
  dsimp only [dyadicRevFun]
  have hpow : 1 ≤ 2 ^ Nat.log 2 (n + 1) := Nat.one_le_two_pow
  have hpow2 : 2 ^ (Nat.log 2 (n + 1) + 1) = 2 * 2 ^ Nat.log 2 (n + 1) := by ring
  omega

private lemma dyadicRev_Ico (m k : ℕ) (hk : k < 2 ^ m) :
    dyadicRev ((2 ^ m - 1) + k) = (2 ^ m - 1) + (2 ^ m - 1 - k) := by
  change dyadicRevFun ((2 ^ m - 1) + k) = _
  have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have hlog : Nat.log 2 ((2 ^ m - 1) + k + 1) = m := by
    refine (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr ⟨by omega, by omega⟩
  dsimp only [dyadicRevFun]
  rw [hlog]
  omega

private def partOfPerm (π : ℕ ≃ ℕ) : ℕ × ℕ ≃ ℕ where
  toFun p := match p with
    | (i, 0) => 2 * π i
    | (i, j + 1) => 2 * Nat.pair i j + 1
  invFun n :=
    if n % 2 = 0 then (π.symm (n / 2), 0)
    else let q := Nat.unpair ((n - 1) / 2); (q.1, q.2 + 1)
  left_inv p := by
    rcases p with ⟨i, _ | j⟩
    · simp
    · simp [Nat.add_mod]
  right_inv n := by
    by_cases h : n % 2 = 0
    · simp [h]
      omega
    · have hmod : n % 2 = 1 := by omega
      simp [hmod]
      omega

private lemma strictMono_partOfPerm {π : ℕ ≃ ℕ} (hπ : ∀ i : ℕ, π i ≤ Nat.pair i 0) (i : ℕ) :
    StrictMono (fun j ↦ partOfPerm π (i, j)) := by
  intro j₁ j₂ hj
  rcases j₁ with _ | j₁ <;> rcases j₂ with _ | j₂
  · omega
  · have hpair_mono : Nat.pair i 0 ≤ Nat.pair i j₂ := by
      rcases j₂ with _ | j₂
      · exact le_rfl
      · exact (Nat.pair_lt_pair_right i (Nat.succ_pos j₂)).le
    have hle : π i ≤ Nat.pair i j₂ := le_trans (hπ i) hpair_mono
    change 2 * π i < 2 * Nat.pair i j₂ + 1
    omega
  · omega
  · have hlt := Nat.pair_lt_pair_right i (Nat.lt_of_succ_lt_succ hj)
    change 2 * Nat.pair i j₁ + 1 < 2 * Nat.pair i j₂ + 1
    omega

private lemma le_pair_zero (i : ℕ) : i ≤ Nat.pair i 0 :=
  Nat.left_le_pair i 0

private lemma two_mul_le_pair_zero (i : ℕ) : 2 * i ≤ Nat.pair i 0 := by
  rcases i with _ | i
  · simp
  · simp only [Nat.pair]
    split_ifs with h
    · omega
    · nlinarith

/-- **Remark 1.6 (`main.tex:129`, negative subsymmetric claim)**: unlike symmetric bases, for a
subsymmetric unconditional Schauder basis `b` on `ℕ` (witnessed by `garlingBasis 𝕜` in Garling's
space `GarlingSpace 𝕜`), neither equivalence across different subsequences/partitions nor
symmetry of the generated infinite block sequence need hold. -/
theorem remark_1_6_subsymmetric_counterexample.{u} (𝕜 : Type u) [RCLike 𝕜] :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace 𝕜 X) (_ : CompleteSpace X)
      (b : UnconditionalSchauderBasis ℕ 𝕜 X),
      b.IsSubsymmetric ∧
      ∃ (coeff : ℕ → 𝕜),
        Summable (fun j ↦ coeff j • b j) ∧
        (∑' j : ℕ, coeff j • b j) ≠ 0 ∧
        ∃ (nSeq₁ nSeq₂ : ℕ → ℕ) (part₁ part₂ : ℕ × ℕ ≃ ℕ) (σ : ℕ ≃ ℕ),
          StrictMono nSeq₁ ∧ StrictMono nSeq₂ ∧
          (∀ i : ℕ, StrictMono (fun j ↦ part₁ (i, j))) ∧
          (∀ i : ℕ, StrictMono (fun j ↦ part₂ (i, j))) ∧
          (¬ ∃ K : ℝ, 1 ≤ K ∧ ∀ (A : Finset ℕ) (a : ℕ → 𝕜),
            (1 / K) * ‖∑ i ∈ A, a i • infBlockBasis b coeff nSeq₂ part₂ i‖ ≤
              ‖∑ i ∈ A, a i • infBlockBasis b coeff nSeq₁ part₁ i‖ ∧
            ‖∑ i ∈ A, a i • infBlockBasis b coeff nSeq₁ part₁ i‖ ≤
              K * ‖∑ i ∈ A, a i • infBlockBasis b coeff nSeq₂ part₂ i‖) ∧
          (¬ ∃ K : ℝ, 1 ≤ K ∧ ∀ (A : Finset ℕ) (a : ℕ → 𝕜),
            (1 / K) * ‖∑ i ∈ A, a i • infBlockBasis b coeff nSeq₁ part₁ (σ i)‖ ≤
              ‖∑ i ∈ A, a i • infBlockBasis b coeff nSeq₁ part₁ i‖ ∧
            ‖∑ i ∈ A, a i • infBlockBasis b coeff nSeq₁ part₁ i‖ ≤
              K * ‖∑ i ∈ A, a i • infBlockBasis b coeff nSeq₁ part₁ (σ i)‖) := by
  let b := garlingBasis 𝕜
  let coeff : ℕ → 𝕜 := fun j ↦ if j = 0 then 1 else 0
  let nSeq₁ : ℕ → ℕ := id
  let nSeq₂ : ℕ → ℕ := fun n ↦ 2 * n
  let part₁ : ℕ × ℕ ≃ ℕ := partOfPerm (Equiv.refl ℕ)
  let part₂ : ℕ × ℕ ≃ ℕ := partOfPerm dyadicRev
  have hsumm : Summable (fun j ↦ coeff j • b j) := by
    refine summable_of_ne_finset_zero (s := {0}) fun j hj ↦ ?_
    have hj0 : j ≠ 0 := Finset.mem_singleton.not.mp hj
    simp [coeff, hj0]
  have hne0 : (∑' j : ℕ, coeff j • b j) ≠ 0 := by
    have htsum : (∑' j : ℕ, coeff j • b j) = b 0 := by
      have hterm : (fun j : ℕ ↦ coeff j • b j) = fun j ↦ if j = 0 then b 0 else 0 := by
        ext j
        by_cases hj : j = 0 <;> simp [coeff, hj]
      rw [hterm, tsum_ite_eq]
    rw [htsum]
    exact b.ne_zero 0
  have hn₁ : StrictMono nSeq₁ := strictMono_id
  have hn₂ : StrictMono nSeq₂ := fun i j h ↦ by dsimp [nSeq₂]; omega
  have hp₁ : ∀ i : ℕ, StrictMono (fun j ↦ part₁ (i, j)) :=
    strictMono_partOfPerm (fun i ↦ le_pair_zero i)
  have hp₂ : ∀ i : ℕ, StrictMono (fun j ↦ part₂ (i, j)) :=
    strictMono_partOfPerm (fun i ↦ le_trans (dyadicRev_le_two_mul i) (two_mul_le_pair_zero i))
  have hblock₁ : ∀ i : ℕ, infBlockBasis b coeff nSeq₁ part₁ i = b (2 * i) := by
    intro i
    rw [infBlockBasis_def]
    have hterm : (fun j : ℕ ↦ coeff j • b (nSeq₁ (part₁ (i, j)))) =
        fun j ↦ if j = 0 then b (2 * i) else 0 := by
      ext j
      by_cases hj : j = 0
      · subst hj
        simp [coeff, nSeq₁, part₁, partOfPerm]
      · simp [coeff, hj]
    rw [hterm, tsum_ite_eq]
  have hblock₂ : ∀ i : ℕ, infBlockBasis b coeff nSeq₂ part₂ i = b (4 * dyadicRev i) := by
    intro i
    rw [infBlockBasis_def]
    have hterm : (fun j : ℕ ↦ coeff j • b (nSeq₂ (part₂ (i, j)))) =
        fun j ↦ if j = 0 then b (4 * dyadicRev i) else 0 := by
      ext j
      by_cases hj : j = 0
      · subst hj
        have hidx : nSeq₂ (part₂ (i, 0)) = 4 * dyadicRev i := by
          dsimp [nSeq₂, part₂, partOfPerm]
          ring
        simp [coeff, hidx]
      · simp [coeff, hj]
    rw [hterm, tsum_ite_eq]
  have hlow_norm : ∀ m : ℕ,
      (m : ℝ) / 2 ≤
        ‖∑ i ∈ Finset.Ico (2 ^ m - 1) (2 ^ (m + 1) - 1),
          ((garlingWeight (i - (2 ^ m - 1)) : ℝ) : 𝕜) • b (2 * i)‖ := by
    intro m
    let I := Finset.Ico (2 ^ m - 1) (2 ^ (m + 1) - 1)
    let a : ℕ → 𝕜 := fun i ↦ ((garlingWeight (i - (2 ^ m - 1)) : ℝ) : 𝕜)
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hreindex :
        ∑ i ∈ I, a i • b (2 * i) =
          ∑ k ∈ Finset.range (2 ^ m),
            ((garlingWeight k : ℝ) : 𝕜) • b (2 * ((2 ^ m - 1) + k)) := by
      symm
      apply Finset.sum_bij (fun k _ ↦ (2 ^ m - 1) + k)
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Ico]
        omega
      · intro k₁ _ k₂ _ h; omega
      · intro i hi
        rw [Finset.mem_Ico] at hi
        refine ⟨i - (2 ^ m - 1), Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _
        simp [a]
    have hsub : StrictMono (fun k : ℕ ↦ 2 * ((2 ^ m - 1) + k)) := fun k₁ k₂ h ↦ by
      dsimp only
      omega
    rw [hreindex, garlingBasis_subseq_norm_eq 𝕜 hsub]
    exact norm_decreasing_garling_ge 𝕜 m
  have hupp_norm : ∀ (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (m : ℕ),
      ‖∑ i ∈ Finset.Ico (2 ^ m - 1) (2 ^ (m + 1) - 1),
        ((garlingWeight (i - (2 ^ m - 1)) : ℝ) : 𝕜) • b (ψ (dyadicRev i))‖ ≤ 4 * Real.sqrt 2 := by
    intro ψ hψ m
    let I := Finset.Ico (2 ^ m - 1) (2 ^ (m + 1) - 1)
    let a : ℕ → 𝕜 := fun i ↦ ((garlingWeight (i - (2 ^ m - 1)) : ℝ) : 𝕜)
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hreindex :
        ∑ i ∈ I, a i • b (ψ (dyadicRev i)) =
          ∑ r ∈ Finset.range (2 ^ m),
            ((garlingWeight (2 ^ m - 1 - r) : ℝ) : 𝕜) • b (ψ ((2 ^ m - 1) + r)) := by
      symm
      apply Finset.sum_bij (fun r _ ↦ (2 ^ m - 1) + (2 ^ m - 1 - r))
      · intro r hr
        rw [Finset.mem_range] at hr
        rw [Finset.mem_Ico]
        omega
      · intro r₁ hr₁ r₂ hr₂ h
        rw [Finset.mem_range] at hr₁ hr₂
        omega
      · intro i hi
        rw [Finset.mem_Ico] at hi
        refine ⟨2 ^ m - 1 - (i - (2 ^ m - 1)), Finset.mem_range.mpr (by omega), by omega⟩
      · intro r hr
        rw [Finset.mem_range] at hr
        rw [dyadicRev_Ico m (2 ^ m - 1 - r) (by omega)]
        have h1 : 2 ^ m - 1 - (2 ^ m - 1 - r) = r := by omega
        have h2 : (2 ^ m - 1) + (2 ^ m - 1 - r) - (2 ^ m - 1) = 2 ^ m - 1 - r := by omega
        dsimp only [a]
        rw [h1, h2]
    have hsub : StrictMono (fun r : ℕ ↦ ψ ((2 ^ m - 1) + r)) :=
      fun r₁ r₂ hr ↦ hψ (by omega)
    rw [hreindex, garlingBasis_subseq_norm_eq 𝕜 hsub]
    exact norm_reversed_garling_le 𝕜 m
  refine ⟨GarlingSpace 𝕜, inferInstance, inferInstance, inferInstance, b,
    garlingBasis_isSubsymmetric 𝕜, coeff, hsumm, hne0,
    nSeq₁, nSeq₂, part₁, part₂, dyadicRev, hn₁, hn₂, hp₁, hp₂, ?_, ?_⟩
  · rintro ⟨K, hK1, hbd⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * (K * (4 * Real.sqrt 2)))
    let I := Finset.Ico (2 ^ m - 1) (2 ^ (m + 1) - 1)
    let a : ℕ → 𝕜 := fun i ↦ ((garlingWeight (i - (2 ^ m - 1)) : ℝ) : 𝕜)
    have hK_bound := (hbd I a).2
    simp_rw [hblock₁, hblock₂] at hK_bound
    have h1 := hlow_norm m
    have h2 := hupp_norm (fun n ↦ 4 * n) (fun x y h ↦ by dsimp only; omega) m
    have hK0 : 0 ≤ K := le_trans zero_le_one hK1
    have hmul : (m : ℝ) / 2 ≤ K * (4 * Real.sqrt 2) :=
      le_trans h1 (le_trans hK_bound (mul_le_mul_of_nonneg_left h2 hK0))
    linarith
  · rintro ⟨K, hK1, hbd⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * (K * (4 * Real.sqrt 2)))
    let I := Finset.Ico (2 ^ m - 1) (2 ^ (m + 1) - 1)
    let a : ℕ → 𝕜 := fun i ↦ ((garlingWeight (i - (2 ^ m - 1)) : ℝ) : 𝕜)
    have hK_bound := (hbd I a).2
    simp_rw [hblock₁] at hK_bound
    have h1 := hlow_norm m
    have h2 := hupp_norm (fun n ↦ 2 * n) (fun x y h ↦ by dsimp only; omega) m
    have hK0 : 0 ≤ K := le_trans zero_le_one hK1
    have hmul : (m : ℝ) / 2 ≤ K * (4 * Real.sqrt 2) :=
      le_trans h1 (le_trans hK_bound (mul_le_mul_of_nonneg_left h2 hK0))
    linarith

end Remark1_6Counterexample

end

end Papers.arxiv_2202_07057

