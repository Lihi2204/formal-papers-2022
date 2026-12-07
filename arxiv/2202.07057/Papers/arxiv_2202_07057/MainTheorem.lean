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

import Papers.arxiv_2202_07057.ClassicalDirection
import Papers.arxiv_2202_07057.EquivalenceToClassical
import Papers.arxiv_2202_07057.NormalizedCounterexample
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Algebra.Module.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.Analysis.Normed.Module.Bases.Basic

/-!
# Main Theorem: Uniform Block Complementation, Equivalence, and Classical Unit Bases

This module completes the formalization of Theorem 2.3 and the accompanying counterexamples from
P. G. Casazza, *Bases equivalent to the unit vector basis of $c_0$ or $\ell_p$*
(`arXiv:2202.07057v1`, `main.tex:195-277`), proved under standard Lean axioms:
1. **Complementation to equivalence (`main.tex:211-228`)**: `thm_2_3_three_imp_two` and
   `thm_2_3_three_imp_one` proving that uniform `K`-complementation of finitely supported
   unit-vector block bases for both `b` and `b.dualBasis` implies uniform block equivalence and
   hence equivalence to the canonical unit vector basis of `C₀(ℕ, 𝕜)` or `ℓ^p(ℕ, 𝕜)`.
2. **Full TFAE equivalence (`main.tex:195-205`)**: `main_theorem` and `main_theorem_iff`
   establishing `(1) ↔ (2) ↔ (3)` for every subsymmetric unconditional Schauder basis `b` on `ℕ`.
3. **Sharpness of subsymmetry**: `non_seminormalized_counterexample_three_imp_one`
   (non-seminormalized weighted Hilbert basis) and
   `normalized_counterexample_three_imp_two_and_one` (normalized 1-unconditional basis on
   `(∑_{k=0}^∞ ℓ_2^{k+1})_{ℓ¹}`), showing that `(3) ==> (2)` and `(3) ==> (1)` fail for
   arbitrary (even normalized) unconditional bases.

## Main declarations

- `Papers.arxiv_2202_07057.thm_2_3_three_imp_two`,
  `Papers.arxiv_2202_07057.thm_2_3_three_imp_one`
- `Papers.arxiv_2202_07057.main_theorem`, `Papers.arxiv_2202_07057.main_theorem_iff`
- `Papers.arxiv_2202_07057.non_seminormalized_counterexample_three_imp_one`,
  `Papers.arxiv_2202_07057.normalized_counterexample_three_imp_two_and_one`

## Source correspondence

Corresponds to `main.tex`:
- Theorem 2.3 `(3) ==> (2)` at `main.tex:211-228`: `thm_2_3_three_imp_two`.
- Theorem 2.3 full equivalence `(1) ↔ (2) ↔ (3)` at `main.tex:195-205`: `thm_2_3_three_imp_one`,
  `main_theorem`, `main_theorem_iff`.
-/

namespace Papers.arxiv_2202_07057

open scoped ZeroAtInfty lp ENNReal

public section

section ComplementationToEquivalence

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private noncomputable def projConst (b : UnconditionalSchauderBasis ℕ 𝕜 X) : ℝ :=
  max (b.nnNormProjBound : ℝ) 1

private lemma one_le_projConst (b : UnconditionalSchauderBasis ℕ 𝕜 X) :
    1 ≤ projConst b :=
  le_max_right _ _

private lemma pos_projConst (b : UnconditionalSchauderBasis ℕ 𝕜 X) :
    0 < projConst b :=
  lt_of_lt_of_le zero_lt_one (one_le_projConst b)

private lemma norm_proj_le_projConst [CompleteSpace X] (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    (S : Finset ℕ) :
    ‖b.proj S‖ ≤ projConst b :=
  le_trans (b.norm_proj_le_nnNormProjBound S) (le_max_left _ _)

private lemma proj_block_eq_of_mem_closure {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    {n : ℕ} {coeff : ℕ → 𝕜} {f : StrongDual 𝕜 X} (j : ℕ)
    (hf_j : f (finBlockBasis b n coeff j) = 1)
    (hf_other : ∀ k : ℕ, k ≠ j → f (finBlockBasis b n coeff k) = 0) {z : X}
    (hz : z ∈ (Submodule.span 𝕜 (Set.range (finBlockBasis b n coeff))).topologicalClosure) :
    b.proj (Finset.Ico (j * n) ((j + 1) * n)) z = (f z) • finBlockBasis b n coeff j := by
  let L₁ : X →L[𝕜] X := b.proj (Finset.Ico (j * n) ((j + 1) * n))
  let L₂ : X →L[𝕜] X := f.smulRight (finBlockBasis b n coeff j)
  have hagree : ∀ k : ℕ, L₁ (finBlockBasis b n coeff k) = L₂ (finBlockBasis b n coeff k) := by
    intro k
    by_cases hkj : k = j
    · subst hkj
      have hL₁ : L₁ (finBlockBasis b n coeff k) = finBlockBasis b n coeff k := by
        simp only [L₁, finBlockBasis_apply, map_sum, map_smul, b.proj_apply_basis_mem]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr_lt := Finset.mem_range.mp hr
        have hmem : k * n + r ∈ Finset.Ico (k * n) ((k + 1) * n) :=
          Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by nlinarith⟩
        simp [hmem]
      dsimp only [L₂]
      rw [ContinuousLinearMap.smulRight_apply, hL₁, hf_j, one_smul]
    · have hL₁ : L₁ (finBlockBasis b n coeff k) = 0 := by
        simp only [L₁, finBlockBasis_apply, map_sum, map_smul, b.proj_apply_basis_mem]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hr_lt := Finset.mem_range.mp hr
        have hnmem : k * n + r ∉ Finset.Ico (j * n) ((j + 1) * n) := by
          rw [Finset.mem_Ico, not_and_or, not_le, not_lt]
          rcases lt_or_gt_of_ne hkj with hlt | hgt
          · left; nlinarith
          · right; nlinarith
        simp [hnmem]
      dsimp only [L₂]
      rw [ContinuousLinearMap.smulRight_apply, hL₁, hf_other k hkj, zero_smul]
  let E : Submodule 𝕜 X := LinearMap.eqLocus L₁.toLinearMap L₂.toLinearMap
  have hE : IsClosed (E : Set X) := isClosed_eq L₁.continuous L₂.continuous
  have hle : (Submodule.span 𝕜 (Set.range (finBlockBasis b n coeff))).topologicalClosure ≤ E :=
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hagree k)) hE
  exact hle hz

private lemma norm_sum_blockDiag_le [CompleteSpace X] (b : UnconditionalSchauderBasis ℕ 𝕜 X)
    {I : ℕ → Finset ℕ} (hdisj : ∀ i j, i ≠ j → Disjoint (I i) (I j))
    (A : Finset ℕ) (Q : X →L[𝕜] X) (x : X) :
    ‖∑ i ∈ A, b.proj (I i) (Q (b.proj (I i) x))‖ ≤ (4 * projConst b) ^ 2 * ‖Q‖ * ‖x‖ := by
  classical
  have hCu : 0 ≤ projConst b := (pos_projConst b).le
  let sgn : (A → Bool) → A → 𝕜 := fun ε i ↦ if ε i then 1 else -1
  let S : (A → Bool) → X →L[𝕜] X := fun ε ↦ ∑ i ∈ A.attach, sgn ε i • b.proj (I i.1)
  have hS_norm : ∀ ε : A → Bool, ‖S ε‖ ≤ 4 * projConst b := by
    intro ε
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    let B : Finset ℕ := A.attach.biUnion fun i ↦ I i.1
    let w : ℕ → 𝕜 := fun m ↦ ∑ i ∈ A.attach, if m ∈ I i.1 then sgn ε i else 0
    have hw_le : ∀ m ∈ B, ‖w m‖ ≤ 1 := by
      intro m _
      by_cases hex : ∃ i ∈ A.attach, m ∈ I i.1
      · obtain ⟨i₀, hi₀, hm₀⟩ := hex
        have hw_eq : w m = sgn ε i₀ := by
          dsimp only [w]
          rw [Finset.sum_eq_single i₀]
          · simp [hm₀]
          · intro j _ hji
            have hnot : m ∉ I j.1 := fun hm ↦
              Finset.disjoint_left.mp (hdisj _ _ fun h ↦ hji (Subtype.ext h)) hm hm₀
            simp [hnot]
          · intro hi₀'; exact absurd hi₀ hi₀'
        rw [hw_eq]; dsimp only [sgn]; split_ifs <;> simp
      · push Not at hex
        have hw_zero : w m = 0 := Finset.sum_eq_zero fun i hi ↦ by simp [hex i hi]
        simp [hw_zero]
    have hSy : S ε y = ∑ m ∈ B, (w m * b.coord m y) • b m := by
      simp only [S, w, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
        b.proj_apply, Finset.smul_sum, smul_smul, Finset.sum_mul]
      symm
      rw [Finset.sum_biUnion fun i _ j _ hne ↦ hdisj i.1 j.1 (fun h ↦ hne (Subtype.ext h))]
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [hm]
      · intro j _ hji
        have hnot : m ∉ I j.1 := fun hm' ↦
          Finset.disjoint_left.mp (hdisj _ _ fun h ↦ hji (Subtype.ext h)) hm' hm
        simp [hnot]
      · intro hi'; exact absurd hi hi'
    rw [hSy]
    simp_rw [← smul_smul]
    simpa using b.norm_sum_smul_coord_smul_le (norm_proj_le_projConst b) B zero_le_one hw_le y
  have hsum_eps :
      ∑ ε : A → Bool, S ε (Q (S ε x)) =
        ((2 : 𝕜) ^ A.card) • ∑ i ∈ A, b.proj (I i) (Q (b.proj (I i) x)) := by
    have hexp : ∀ ε : A → Bool, S ε (Q (S ε x)) =
        ∑ i ∈ A.attach, ∑ j ∈ A.attach,
          (sgn ε i * sgn ε j) • b.proj (I i.1) (Q (b.proj (I j.1) x)) := by
      intro ε
      simp only [S, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
        map_sum, map_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
    simp_rw [hexp]; rw [Finset.sum_comm]
    have hinner : ∀ i ∈ A.attach,
        (∑ ε : A → Bool, ∑ j ∈ A.attach,
          (sgn ε i * sgn ε j) • b.proj (I i.1) (Q (b.proj (I j.1) x))) =
          ((2 : 𝕜) ^ A.card) • b.proj (I i.1) (Q (b.proj (I i.1) x)) := by
      intro i hi
      rw [Finset.sum_comm, Finset.sum_eq_single i]
      · rw [← Finset.sum_smul]
        have hdiag : ∑ _ε : A → Bool, sgn _ε i * sgn _ε i = (2 : 𝕜) ^ A.card := by
          have hone : ∀ ε : A → Bool, sgn ε i * sgn ε i = 1 := fun ε ↦ by
            dsimp only [sgn]; split_ifs <;> norm_num
          simp [hone]
        rw [hdiag]
      · intro j _ hji
        rw [← Finset.sum_smul]
        let flip : (A → Bool) ≃ (A → Bool) :=
          { toFun := fun ε k ↦ if k = j then !(ε j) else ε k
            invFun := fun ε k ↦ if k = j then !(ε j) else ε k
            left_inv := fun ε ↦ by ext k; dsimp only; by_cases h : k = j <;> simp [h]
            right_inv := fun ε ↦ by ext k; dsimp only; by_cases h : k = j <;> simp [h] }
        have hneg : ∑ ε : A → Bool, sgn ε i * sgn ε j = - ∑ ε : A → Bool, sgn ε i * sgn ε j := by
          conv_lhs => rw [← Equiv.sum_comp flip]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun ε _ ↦ ?_
          have hfi : sgn (flip ε) i = sgn ε i := by simp [flip, sgn, hji.symm]
          have hfj : sgn (flip ε) j = - sgn ε j := by
            dsimp only [flip, sgn]; simp only [Equiv.coe_fn_mk, ↓reduceIte]
            cases ε j <;> norm_num
          rw [hfi, hfj]; ring
        have hzero : ∑ ε : A → Bool, sgn ε i * sgn ε j = 0 := by
          have : (2 : 𝕜) * ∑ ε : A → Bool, sgn ε i * sgn ε j = 0 := by
            calc (2 : 𝕜) * ∑ ε : A → Bool, sgn ε i * sgn ε j
                = (∑ ε : A → Bool, sgn ε i * sgn ε j) +
                    (∑ ε : A → Bool, sgn ε i * sgn ε j) := two_mul _
              _ = 0 := add_eq_zero_iff_eq_neg.mpr hneg
          exact (mul_eq_zero.mp this).resolve_left two_ne_zero
        rw [hzero, zero_smul]
      · intro hi'; exact absurd hi hi'
    rw [Finset.sum_congr rfl hinner, ← Finset.smul_sum]
    congr 1
    exact A.sum_attach fun i ↦ b.proj (I i) (Q (b.proj (I i) x))
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ A.card := pow_pos zero_lt_two _
  have hnorm_lhs :
      ‖((2 : 𝕜) ^ A.card) • ∑ i ∈ A, b.proj (I i) (Q (b.proj (I i) x))‖ =
        (2 : ℝ) ^ A.card * ‖∑ i ∈ A, b.proj (I i) (Q (b.proj (I i) x))‖ := by
    rw [norm_smul, norm_pow, RCLike.norm_ofNat]
  apply le_of_mul_le_mul_left _ hpow_pos
  calc (2 : ℝ) ^ A.card * ‖∑ i ∈ A, b.proj (I i) (Q (b.proj (I i) x))‖
      = ‖∑ ε : A → Bool, S ε (Q (S ε x))‖ := by rw [← hnorm_lhs, hsum_eps]
    _ ≤ ∑ _ε : A → Bool, (4 * projConst b) ^ 2 * ‖Q‖ * ‖x‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ε _ ↦ ?_)
        have hSx_le : ‖S ε x‖ ≤ 4 * projConst b * ‖x‖ :=
          ((S ε).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hS_norm ε) (norm_nonneg x))
        calc ‖S ε (Q (S ε x))‖ ≤ ‖S ε‖ * ‖Q (S ε x)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (4 * projConst b) * (‖Q‖ * (4 * projConst b * ‖x‖)) :=
              mul_le_mul (hS_norm ε) ((Q.le_opNorm _).trans
                (mul_le_mul_of_nonneg_left hSx_le (norm_nonneg _)))
                (norm_nonneg _) (by positivity)
          _ = (4 * projConst b) ^ 2 * ‖Q‖ * ‖x‖ := by ring
    _ = (2 : ℝ) ^ A.card * ((4 * projConst b) ^ 2 * ‖Q‖ * ‖x‖) := by simp

private lemma complemented_pair_bound [CompleteSpace X] {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (h3 : HasUniformFinBlockComplemented b) {n : ℕ} (hn : 1 ≤ n)
    {cp cq : ℕ → 𝕜} {f : ℕ → StrongDual 𝕜 X}
    (hf_p : ∀ i, f i (finBlockBasis b n cp i) = 1)
    (hf_q : ∀ i, f i (finBlockBasis b n cq i) = 0)
    (hf_other : ∀ i k, k ≠ i →
      f i (finBlockBasis b n cp k) = 0 ∧ f i (finBlockBasis b n cq k) = 0)
    {Cf Cq : ℝ} (hCf : 0 < Cf) (hCq : 0 < Cq)
    (hf_norm : ∀ i, ‖f i‖ ≤ Cf) (hq_norm : ∀ i, ‖finBlockBasis b n cq i‖ ≤ Cq) :
    let K_c : ℝ := Classical.choose ((hasUniformFinBlockComplemented_def b).1 h3)
    let C_u : ℝ := projConst b
    let t : ℝ := (2 * (Cf * K_c * Cq) + 1)⁻¹
    ∀ (A : Finset ℕ) (a : ℕ → 𝕜),
      ‖∑ i ∈ A, a i • finBlockBasis b n cq i‖ ≤
        t⁻¹ * ((4 * C_u) ^ 2 * K_c * (8 * C_u) + 1) * ‖∑ i ∈ A, a i • finBlockBasis b n cp i‖ := by
  intro K_c C_u t A a
  obtain ⟨hKc1, hcomp⟩ := Classical.choose_spec ((hasUniformFinBlockComplemented_def b).1 h3)
  have hKc0 : 0 < K_c := lt_of_lt_of_le zero_lt_one hKc1
  have hCu0 : 0 < C_u := pos_projConst b
  have ht_pos : 0 < t := inv_pos.mpr (by positivity)
  let p : ℕ → X := finBlockBasis b n cp
  let q : ℕ → X := finBlockBasis b n cq
  let γ₀ : X := p 0 + (RCLike.ofReal (K := 𝕜) t) • q 0
  set s : ℝ := ‖γ₀‖
  have hs_pos : 0 < s := by
    have hfγ : f 0 γ₀ = 1 := by
      dsimp only [γ₀, p, q]; rw [map_add, map_smul, hf_p 0, hf_q 0, smul_zero, add_zero]
    have hle : (1 : ℝ) ≤ Cf * s := by
      calc (1 : ℝ) = ‖f 0 γ₀‖ := by rw [hfγ, norm_one]
        _ ≤ ‖f 0‖ * ‖γ₀‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Cf * s := mul_le_mul_of_nonneg_right (hf_norm 0) (norm_nonneg _)
    nlinarith
  have hs_ne : (RCLike.ofReal (K := 𝕜) s) ≠ 0 := by
    rw [ne_eq, RCLike.ofReal_eq_zero]; exact hs_pos.ne'
  let coeff' : ℕ → 𝕜 := fun r ↦
    (RCLike.ofReal (K := 𝕜) s)⁻¹ * (cp r + (RCLike.ofReal (K := 𝕜) t) * cq r)
  have hu_eq : ∀ i : ℕ, finBlockBasis b n coeff' i =
      (RCLike.ofReal (K := 𝕜) s)⁻¹ • (p i + (RCLike.ofReal (K := 𝕜) t) • q i) := fun i ↦ by
    simp only [finBlockBasis_apply, p, q, Finset.smul_sum, smul_add, smul_smul, coeff', mul_add,
      add_smul, Finset.sum_add_distrib]
  have hunit : ‖finBlockBasis b n coeff' 0‖ = 1 := by
    rw [hu_eq 0, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm]
    exact inv_mul_cancel₀ hs_pos.ne'
  simp only [Submodule.isKComplemented_def] at hcomp
  obtain ⟨Q, hQ_range, hQ_proj, hQ_norm⟩ := hcomp n coeff' hn hunit
  have hQ_norm' : ‖Q‖ ≤ K_c := by convert hQ_norm; simp only [Submodule.isKComplemented_def]
  let M := (Submodule.span 𝕜 (Set.range (finBlockBasis b n coeff'))).topologicalClosure
  have hQ_fix : ∀ y ∈ M, Q y = y := fun y hy ↦ by
    have hy' : y ∈ LinearMap.range Q.toLinearMap := hQ_range.symm ▸ hy
    obtain ⟨z, rfl⟩ := hy'
    exact ContinuousLinearMap.ext_iff.mp hQ_proj z
  have hQ_fix_u : ∀ i : ℕ, Q (p i) + (RCLike.ofReal (K := 𝕜) t) • Q (q i) =
      p i + (RCLike.ofReal (K := 𝕜) t) • q i := by
    intro i
    have hfix := hQ_fix _
      (Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i)))
    rw [hu_eq i, map_smul, map_add, map_smul] at hfix
    exact smul_right_injective X (inv_ne_zero hs_ne) hfix
  let β : ℕ → 𝕜 := fun i ↦ f i (Q (p i))
  let γ : ℕ → 𝕜 := fun i ↦ f i (Q (q i))
  have hβ_low : ∀ i : ℕ, 1 / 2 ≤ ‖β i‖ := by
    intro i
    have hβγ : β i + (RCLike.ofReal (K := 𝕜) t) * γ i = 1 := by
      have h := congrArg (f i) (hQ_fix_u i)
      rw [map_add, map_smul, map_add, map_smul, hf_p i, hf_q i, smul_zero, add_zero] at h
      simpa [β, γ, smul_eq_mul] using h
    have hγ_le : ‖γ i‖ ≤ Cf * K_c * Cq := by
      calc ‖γ i‖ ≤ ‖f i‖ * ‖Q (q i)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Cf * (K_c * Cq) := mul_le_mul (hf_norm i)
            ((Q.le_opNorm _).trans (mul_le_mul hQ_norm' (hq_norm i) (norm_nonneg _) hKc0.le))
            (norm_nonneg _) hCf.le
        _ = Cf * K_c * Cq := by ring
    have htγ : t * ‖γ i‖ ≤ 1 / 2 := by
      rw [inv_mul_le_iff₀ (by positivity)]
      nlinarith
    have h1 : (1 : ℝ) ≤ ‖β i‖ + t * ‖γ i‖ := by
      calc (1 : ℝ) = ‖β i + (RCLike.ofReal (K := 𝕜) t) * γ i‖ := by rw [hβγ, norm_one]
        _ ≤ ‖β i‖ + ‖(RCLike.ofReal (K := 𝕜) t) * γ i‖ := norm_add_le _ _
        _ = ‖β i‖ + t * ‖γ i‖ := by rw [norm_mul, RCLike.norm_ofReal, abs_of_pos ht_pos]
    linarith
  have hβ_ne : ∀ i : ℕ, β i ≠ 0 := fun i h0 ↦ by
    have := hβ_low i; rw [h0, norm_zero] at this; linarith
  let I : ℕ → Finset ℕ := fun i ↦ Finset.Ico (i * n) ((i + 1) * n)
  have hdisj : ∀ i j, i ≠ j → Disjoint (I i) (I j) := fun i j hij ↦ by
    rw [Finset.disjoint_left]; intro m hmi hmj
    rw [Finset.mem_Ico] at hmi hmj
    rcases lt_or_gt_of_ne hij with hlt | hgt <;> nlinarith
  have hproj_blk : ∀ (c : ℕ → 𝕜) (i j : ℕ),
      b.proj (I i) (finBlockBasis b n c j) = if j = i then finBlockBasis b n c i else 0 := by
    intro c i j
    by_cases hji : j = i
    · subst hji
      simp only [I, finBlockBasis_apply, map_sum, map_smul, b.proj_apply_basis_mem, ↓reduceIte]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_lt := Finset.mem_range.mp hr
      have hmem : j * n + r ∈ Finset.Ico (j * n) ((j + 1) * n) :=
        Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by nlinarith⟩
      simp [hmem]
    · simp only [I, finBlockBasis_apply, map_sum, map_smul, b.proj_apply_basis_mem,
        ite_eq_right_iff.mpr fun h ↦ absurd h hji]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_lt := Finset.mem_range.mp hr
      have hnmem : j * n + r ∉ Finset.Ico (i * n) ((i + 1) * n) := by
        rw [Finset.mem_Ico, not_and_or, not_le, not_lt]
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · left; nlinarith
        · right; nlinarith
      simp [hnmem]
  let x : X := ∑ k ∈ A, (a k * (β k)⁻¹) • p k
  have hdiag_term : ∀ i ∈ A,
      b.proj (I i) (Q (b.proj (I i) x)) = a i • (p i + (RCLike.ofReal (K := 𝕜) t) • q i) := by
    intro i hi
    have hpx : b.proj (I i) x = (a i * (β i)⁻¹) • p i := by
      simp only [x, p, map_sum, map_smul, hproj_blk]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro hiA; exact absurd hi hiA
    have hQpi : b.proj (I i) (Q (p i)) = β i • (p i + (RCLike.ofReal (K := 𝕜) t) • q i) := by
      have hmem :
          Q (p i) ∈
            (Submodule.span 𝕜 (Set.range (finBlockBasis b n coeff'))).topologicalClosure := by
        have h1 : Q (p i) ∈ LinearMap.range Q.toLinearMap := ⟨p i, rfl⟩
        exact hQ_range ▸ h1
      have h1 := proj_block_eq_of_mem_closure (f := (RCLike.ofReal (K := 𝕜) s) • f i) i
        (by
          rw [hu_eq i, smul_apply, map_smul, map_add, map_smul,
            hf_p i, hf_q i, smul_zero, add_zero, smul_eq_mul, smul_eq_mul, mul_one,
            mul_inv_cancel₀ hs_ne])
        (fun k hki ↦ by
          rw [hu_eq k, smul_apply, map_smul, map_add, map_smul,
            (hf_other i k hki).1, (hf_other i k hki).2, smul_zero, add_zero, smul_zero,
            smul_zero]) hmem
      rw [h1, hu_eq i, smul_apply, smul_eq_mul, smul_smul,
        mul_comm (RCLike.ofReal (K := 𝕜) s), mul_assoc, mul_inv_cancel₀ hs_ne, mul_one]
    rw [hpx, map_smul, map_smul, hQpi, smul_smul, mul_assoc, inv_mul_cancel₀ (hβ_ne i), mul_one]
  have hx_norm : ‖x‖ ≤ 8 * C_u * ‖∑ k ∈ A, a k • p k‖ := by
    let B : Finset ℕ := A.biUnion I
    let w : ℕ → 𝕜 := fun m ↦ ∑ k ∈ A, if m ∈ I k then (β k)⁻¹ else 0
    have hw_le : ∀ m ∈ B, ‖w m‖ ≤ 2 := by
      intro m _
      by_cases hex : ∃ k ∈ A, m ∈ I k
      · obtain ⟨k₀, hk₀, hm₀⟩ := hex
        have hw_eq : w m = (β k₀)⁻¹ := by
          dsimp only [w]; rw [Finset.sum_eq_single k₀]
          · simp [hm₀]
          · intro k _ hkk₀
            have hnot : m ∉ I k := fun hm ↦
              Finset.disjoint_left.mp (hdisj _ _ hkk₀) hm hm₀
            simp [hnot]
          · intro hk₀'; exact absurd hk₀ hk₀'
        rw [hw_eq, norm_inv]
        exact inv_le_of_inv_le₀ (by norm_num) (by linarith [hβ_low k₀])
      · push Not at hex
        have hw_zero : w m = 0 := Finset.sum_eq_zero fun k hk ↦ by simp [hex k hk]
        simp [hw_zero]
    have hx_eq : x = ∑ m ∈ B, (w m * b.coord m (∑ k ∈ A, a k • p k)) • b m := by
      have h_rhs : ∑ m ∈ B, (w m * b.coord m (∑ k ∈ A, a k • p k)) • b m =
          ∑ k ∈ A, ∑ m ∈ I k, (w m * b.coord m (∑ j ∈ A, a j • p j)) • b m :=
        Finset.sum_biUnion fun i _ j _ hne ↦ hdisj i j hne
      rw [h_rhs]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hw_on_Ik : ∀ m ∈ I k, w m = (β k)⁻¹ := fun m hm ↦ by
        dsimp only [w]; rw [Finset.sum_eq_single k]
        · simp [hm]
        · intro j _ hjk
          have hnot : m ∉ I j := fun hm' ↦ Finset.disjoint_left.mp (hdisj _ _ hjk) hm' hm
          simp [hnot]
        · intro hkA; exact absurd hk hkA
      have hcoord_on_Ik : ∀ m ∈ I k, b.coord m (∑ j ∈ A, a j • p j) = a k * b.coord m (p k) := by
        intro m hm
        simp only [map_sum, map_smul, smul_eq_mul]
        rw [Finset.sum_eq_single k]
        · intro j _ hjk
          have hzero : b.coord m (p j) = 0 := by
            simp only [p, finBlockBasis_apply, map_sum, map_smul, smul_eq_mul]
            refine Finset.sum_eq_zero fun r hr ↦ ?_
            have hr_lt := Finset.mem_range.mp hr
            rw [Finset.mem_Ico] at hm
            have hne : m ≠ j * n + r := by
              rcases lt_or_gt_of_ne hjk with hlt | hgt <;> nlinarith
            simp [b.ortho, hne]
          simp [hzero]
        · intro hkA; exact absurd hk hkA
      have hsum_Ik : ∑ m ∈ I k, (w m * b.coord m (∑ j ∈ A, a j • p j)) • b m =
          (a k * (β k)⁻¹) • b.proj (I k) (p k) := by
        rw [b.proj_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [hw_on_Ik m hm, hcoord_on_Ik m hm, smul_smul]
        ring_nf
      have hproj_k : b.proj (I k) (p k) = p k := by
        simpa [p] using hproj_blk cp k k
      rw [hsum_Ik, hproj_k]
    rw [hx_eq]
    simp_rw [← smul_smul]
    calc ‖∑ m ∈ B, w m • b.coord m (∑ k ∈ A, a k • p k) • b m‖
        ≤ 4 * 2 * C_u * ‖∑ k ∈ A, a k • p k‖ :=
          b.norm_sum_smul_coord_smul_le (norm_proj_le_projConst b) B zero_le_two hw_le _
      _ = 8 * C_u * ‖∑ k ∈ A, a k • p k‖ := by ring
  have hsum_diag : ∑ i ∈ A, b.proj (I i) (Q (b.proj (I i) x)) =
      (∑ i ∈ A, a i • p i) + (RCLike.ofReal (K := 𝕜) t) • (∑ i ∈ A, a i • q i) := by
    rw [Finset.sum_congr rfl hdiag_term]
    simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, mul_comm]
  have hq_step : t * ‖∑ i ∈ A, a i • q i‖ ≤
      ((4 * C_u) ^ 2 * K_c * (8 * C_u) + 1) * ‖∑ i ∈ A, a i • p i‖ := by
    have htri : t * ‖∑ i ∈ A, a i • q i‖ ≤
        ‖∑ i ∈ A, b.proj (I i) (Q (b.proj (I i) x))‖ + ‖∑ i ∈ A, a i • p i‖ := by
      have heq : (RCLike.ofReal (K := 𝕜) t) • (∑ i ∈ A, a i • q i) =
          (∑ i ∈ A, b.proj (I i) (Q (b.proj (I i) x))) - ∑ i ∈ A, a i • p i := by
        rw [hsum_diag, add_sub_cancel_left]
      calc t * ‖∑ i ∈ A, a i • q i‖
          = ‖(RCLike.ofReal (K := 𝕜) t) • (∑ i ∈ A, a i • q i)‖ := by
            rw [norm_smul, RCLike.norm_ofReal, abs_of_pos ht_pos]
        _ ≤ ‖∑ i ∈ A, b.proj (I i) (Q (b.proj (I i) x))‖ + ‖∑ i ∈ A, a i • p i‖ := by
            rw [heq]; exact norm_sub_le _ _
    have h4Cu : 0 ≤ (4 * C_u) ^ 2 := sq_nonneg _
    calc t * ‖∑ i ∈ A, a i • q i‖
        ≤ ‖∑ i ∈ A, b.proj (I i) (Q (b.proj (I i) x))‖ + ‖∑ i ∈ A, a i • p i‖ := htri
      _ ≤ (4 * C_u) ^ 2 * ‖Q‖ * ‖x‖ + ‖∑ i ∈ A, a i • p i‖ :=
          add_le_add_left (norm_sum_blockDiag_le b hdisj A Q x) _
      _ ≤ (4 * C_u) ^ 2 * K_c * (8 * C_u * ‖∑ i ∈ A, a i • p i‖) + ‖∑ i ∈ A, a i • p i‖ :=
          add_le_add_left (mul_le_mul
            (mul_le_mul_of_nonneg_left hQ_norm' h4Cu) hx_norm (norm_nonneg _)
            (mul_nonneg h4Cu hKc0.le)) _
      _ = ((4 * C_u) ^ 2 * K_c * (8 * C_u) + 1) * ‖∑ i ∈ A, a i • p i‖ := by ring
  dsimp only [p, q] at hq_step
  rw [mul_assoc, le_inv_mul_iff₀ ht_pos]
  exact hq_step

private lemma uniformFinBlockEquiv_of_complemented [CompleteSpace X]
    {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (hb : b.IsSubsymmetric) (h3 : HasUniformFinBlockComplemented b) :
    HasUniformFinBlockEquiv b := by
  obtain ⟨K_s, hKs1, hsub⟩ := (b.isSubsymmetric_def).1 hb
  set K_c : ℝ := Classical.choose ((hasUniformFinBlockComplemented_def b).1 h3)
  have hKc1 : 1 ≤ K_c := (Classical.choose_spec ((hasUniformFinBlockComplemented_def b).1 h3)).1
  have hKs0 : 0 < K_s := lt_of_lt_of_le zero_lt_one hKs1
  have hKc0 : 0 < K_c := lt_of_lt_of_le zero_lt_one hKc1
  set C_u : ℝ := projConst b
  have hCu0 : 0 < C_u := pos_projConst b
  have hb0 : 0 < ‖b 0‖ := norm_pos_iff.mpr fun h0 ↦ by
    have h1 := b.ortho 0 0
    simp only [h0, map_zero, Pi.single_apply, ↓reduceIte] at h1
    exact zero_ne_one h1
  have hb_low : ∀ m : ℕ, ‖b 0‖ ≤ K_s * ‖b m‖ := fun m ↦ by
    have h := ((hsub (fun k ↦ m + k) (fun _ _ hac ↦ Nat.add_lt_add_left hac m)).norm_basis_sum_le
      {0} (fun _ ↦ 1))
    simpa using h
  have hb_upp : ∀ m : ℕ, ‖b m‖ ≤ K_s * ‖b 0‖ := fun m ↦ by
    have h := ((hsub (fun k ↦ m + k) (fun _ _ hac ↦ Nat.add_lt_add_left hac m)).norm_seq_sum_le
      {0} (fun _ ↦ 1))
    simpa using h
  have hcoord_le : ∀ m : ℕ, ‖b.coord m‖ ≤ C_u * K_s / ‖b 0‖ := fun m ↦ by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    have hbm : 0 < ‖b m‖ := lt_of_lt_of_le (div_pos hb0 hKs0) ((div_le_iff₀' hKs0).mpr (hb_low m))
    have hproj : ‖b.coord m y‖ * ‖b m‖ ≤ C_u * ‖y‖ := by
      have hp : b.proj {m} y = b.coord m y • b m := by rw [b.proj_apply, Finset.sum_singleton]
      rw [← norm_smul, ← hp]
      exact (b.proj {m}).le_of_opNorm_le (norm_proj_le_projConst b _) y
    rw [div_mul_eq_mul_div, le_div_iff₀ hb0]
    nlinarith [hb_low m, norm_nonneg (b.coord m y)]
  let C_f1 : ℝ := C_u * K_s / ‖b 0‖
  let C_q1 : ℝ := K_s ^ 2
  let C_f2 : ℝ := K_s * C_u
  let C_q2 : ℝ := K_s * ‖b 0‖
  let M₁ : ℝ := (2 * (C_f1 * K_c * C_q1) + 1) * ((4 * C_u) ^ 2 * K_c * (8 * C_u) + 1)
  let M₂ : ℝ := (2 * (C_f2 * K_c * C_q2) + 1) * ((4 * C_u) ^ 2 * K_c * (8 * C_u) + 1)
  let K : ℝ := max 1 (max (K_s ^ 2 * M₁) (K_s ^ 2 * M₂))
  rw [hasUniformFinBlockEquiv_def]
  refine ⟨K, le_max_left _ _, fun m coeff hm hunit ↦ ?_⟩
  rw [b.isKEquivalentToSeq_def]
  refine ⟨le_max_left _ _, fun A a ↦ ?_⟩
  let n : ℕ := m + 1
  have hn : 1 ≤ n := by omega
  let cp_v : ℕ → 𝕜 := fun r ↦ if r = 0 then 1 else 0
  let cq_w : ℕ → 𝕜 := fun r ↦ if r = 0 then 0 else if r < n then coeff (r - 1) else 0
  have hv_eq : ∀ i : ℕ, finBlockBasis b n cp_v i = b (i * n) := fun i ↦ by
    rw [finBlockBasis_apply, Finset.sum_eq_single 0]
    · simp [cp_v]
    · intro r _ hr0; simp [cp_v, hr0]
    · intro h0; exact absurd (Finset.mem_range.mpr hn) h0
  have hw_eq : ∀ i : ℕ, finBlockBasis b n cq_w i =
      ∑ r ∈ Finset.range m, coeff r • b (i * n + 1 + r) := fun i ↦ by
    rw [finBlockBasis_apply, Finset.sum_range_succ']
    simp only [cq_w, ↓reduceIte, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_lt := Finset.mem_range.mp hr
    simp only [n, show r + 1 ≠ 0 by omega, ↓reduceIte, show r + 1 < m + 1 by omega,
      Nat.add_sub_cancel]
    ring_nf
  have hv_equiv : b.IsKEquivalentToSeq K_s (finBlockBasis b n cp_v) := by
    have h := hsub (fun i ↦ i * n) (fun _ _ hac ↦ Nat.mul_lt_mul_of_pos_right hac hn)
    convert h using 1
    ext i
    exact hv_eq i
  let ψ : ℕ → ℕ := fun k ↦ (k / m) * n + 1 + (k % m)
  have hψ_mono : StrictMono ψ := fun k₁ k₂ hk12 ↦ by
    dsimp only [ψ, n]
    have hm_pos : 0 < m := by omega
    have hmod₁ : k₁ % m < m := Nat.mod_lt k₁ hm_pos
    have hmod₂ : k₂ % m < m := Nat.mod_lt k₂ hm_pos
    rcases lt_or_eq_of_le (Nat.div_le_div_right hk12.le) with hdiv | hdiv
    · have hmul : (k₁ / m + 1) * (m + 1) ≤ (k₂ / m) * (m + 1) :=
        Nat.mul_le_mul_right (m + 1) hdiv
      have hmul' : (k₁ / m) * (m + 1) + m + 1 ≤ (k₂ / m) * (m + 1) := by linarith
      omega
    · have h1 := Nat.div_add_mod k₁ m
      have h2 := Nat.div_add_mod k₂ m
      nlinarith
  have hu_equiv_w : ∀ (B : Finset ℕ) (c : ℕ → 𝕜),
      ‖∑ i ∈ B, c i • finBlockBasis b m coeff i‖ ≤
        K_s * ‖∑ i ∈ B, c i • finBlockBasis b n cq_w i‖ ∧
      ‖∑ i ∈ B, c i • finBlockBasis b n cq_w i‖ ≤
        K_s * ‖∑ i ∈ B, c i • finBlockBasis b m coeff i‖ := by
    intro B c
    let S : Finset ℕ := B.biUnion fun i ↦ (Finset.range m).image (fun r ↦ i * m + r)
    let coeffS : ℕ → 𝕜 := fun k ↦ c (k / m) * coeff (k % m)
    have hdisjS : ∀ i ∈ B, ∀ j ∈ B, i ≠ j →
        Disjoint ((Finset.range m).image (fun r ↦ i * m + r))
          ((Finset.range m).image (fun r ↦ j * m + r)) := by
      intro i _ j _ hij
      rw [Finset.disjoint_left]; intro k hki hkj
      obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp hki
      obtain ⟨r₂, hr₂, heq⟩ := Finset.mem_image.mp hkj
      have := Finset.mem_range.mp hr₁; have := Finset.mem_range.mp hr₂
      rcases lt_or_gt_of_ne hij with hlt | hgt <;> nlinarith
    have hdivmod : ∀ i r, r < m → (i * m + r) / m = i ∧ (i * m + r) % m = r := fun i r hr ↦ by
      rw [Nat.mul_comm i m]
      exact ⟨by rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero],
        by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
    have hsum_u : ∑ i ∈ B, c i • finBlockBasis b m coeff i = ∑ k ∈ S, coeffS k • b k := by
      simp only [S, finBlockBasis_apply, Finset.smul_sum, smul_smul]
      rw [Finset.sum_biUnion hdisjS]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ by omega)]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_lt := Finset.mem_range.mp hr
      simp [coeffS, (hdivmod i r hr_lt).1, (hdivmod i r hr_lt).2]
    have hsum_w : ∑ i ∈ B, c i • finBlockBasis b n cq_w i = ∑ k ∈ S, coeffS k • b (ψ k) := by
      simp only [S, hw_eq, Finset.smul_sum, smul_smul]
      rw [Finset.sum_biUnion hdisjS]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ by omega)]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_lt := Finset.mem_range.mp hr
      simp [coeffS, ψ, (hdivmod i r hr_lt).1, (hdivmod i r hr_lt).2]
    rw [hsum_u, hsum_w]
    exact ⟨(hsub ψ hψ_mono).norm_basis_sum_le S coeffS,
      (hsub ψ hψ_mono).norm_seq_sum_le S coeffS⟩
  have h1_bound : ‖∑ i ∈ A, a i • finBlockBasis b m coeff i‖ ≤ K * ‖∑ i ∈ A, a i • b i‖ := by
    let f₁ : ℕ → StrongDual 𝕜 X := fun i ↦ b.coord (i * n)
    have hq₁_le : ∀ i, ‖finBlockBasis b n cq_w i‖ ≤ C_q1 := fun i ↦ by
      have h := (hu_equiv_w {i} (fun _ ↦ 1)).2
      simp only [Finset.sum_singleton, one_smul] at h
      have hi_norm : ‖finBlockBasis b m coeff i‖ ≤ K_s := by
        have hsub_i := (hsub (fun r ↦ i * m + r)
          (fun _ _ hac ↦ Nat.add_lt_add_left hac _)).norm_seq_sum_le (Finset.range m) coeff
        rw [← finBlockBasis_apply, ← finBlockBasis_zero_eq, hunit, mul_one] at hsub_i
        exact hsub_i
      calc ‖finBlockBasis b n cq_w i‖
          ≤ K_s * ‖finBlockBasis b m coeff i‖ := h
        _ ≤ K_s * K_s := mul_le_mul_of_nonneg_left hi_norm hKs0.le
        _ = C_q1 := by dsimp [C_q1]; ring
    have hcomp1 := complemented_pair_bound h3 hn (cp := cp_v) (cq := cq_w) (f := f₁)
      (fun i ↦ by rw [hv_eq]; simp [f₁, b.ortho])
      (fun i ↦ by
        rw [hw_eq]
        simp only [f₁, map_sum, map_smul]
        exact Finset.sum_eq_zero fun r _ ↦ by
          simp [b.ortho, show i * n ≠ i * n + 1 + r by omega])
      (fun i k hki ↦ ⟨by
        rw [hv_eq]
        have hne : k * n ≠ i * n := by
          dsimp only [n] at *
          rcases lt_or_gt_of_ne hki with hlt | hgt <;> nlinarith
        simp [f₁, b.ortho, hne],
        by rw [hw_eq]; simp only [f₁, map_sum, map_smul]
           exact Finset.sum_eq_zero fun r hr ↦ by
             have hr_lt := Finset.mem_range.mp hr
             have hne : i * n ≠ k * n + 1 + r := by
               dsimp only [n] at *
               rcases lt_or_gt_of_ne hki with hlt | hgt <;> nlinarith
             simp [b.ortho, hne]⟩)
      (Cf := C_f1) (Cq := C_q1) (by positivity) (by positivity)
      (fun i ↦ hcoord_le (i * n)) hq₁_le A a
    have hstep1 : ‖∑ i ∈ A, a i • finBlockBasis b m coeff i‖ ≤
        K_s ^ 2 * M₁ * ‖∑ i ∈ A, a i • b i‖ := by
      calc ‖∑ i ∈ A, a i • finBlockBasis b m coeff i‖
          ≤ K_s * ‖∑ i ∈ A, a i • finBlockBasis b n cq_w i‖ := (hu_equiv_w A a).1
        _ ≤ K_s * (M₁ * ‖∑ i ∈ A, a i • finBlockBasis b n cp_v i‖) := by
            simpa [M₁, C_f1, C_q1, C_u, K_c, inv_inv] using
              mul_le_mul_of_nonneg_left hcomp1 hKs0.le
        _ ≤ K_s * (M₁ * (K_s * ‖∑ i ∈ A, a i • b i‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hv_equiv.norm_seq_sum_le A a) (by positivity)) hKs0.le
        _ = K_s ^ 2 * M₁ * ‖∑ i ∈ A, a i • b i‖ := by ring
    exact hstep1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
  have h2_bound : ‖∑ i ∈ A, a i • b i‖ ≤ K * ‖∑ i ∈ A, a i • finBlockBasis b m coeff i‖ := by
    obtain ⟨f₀, hf₀_norm, hf₀_apply⟩ := exists_dual_vector 𝕜 (finBlockBasis b m coeff 0)
      (by rw [hunit]; exact one_ne_zero)
    rw [hunit, RCLike.ofReal_one] at hf₀_apply
    let f₂ : ℕ → StrongDual 𝕜 X := fun i ↦
      ∑ r ∈ Finset.range m, f₀ (b r) • b.coord (i * n + 1 + r)
    have hf₂_norm : ∀ i, ‖f₂ i‖ ≤ C_f2 := fun i ↦ by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro y
      have heval : f₂ i y = f₀ (∑ r ∈ Finset.range m, b.coord (i * n + 1 + r) y • b r) := by
        simp [f₂, map_sum, map_smul, mul_comm]
      have hproj_eq :
          ∑ r ∈ Finset.range m, b.coord (i * n + 1 + r) y • b (i * n + 1 + r) =
            b.proj ((Finset.range m).image (fun r ↦ i * n + 1 + r)) y := by
        rw [b.proj_apply, Finset.sum_image (fun r₁ _ r₂ _ h ↦ by omega)]
      rw [heval]
      calc ‖f₀ (∑ r ∈ Finset.range m, b.coord (i * n + 1 + r) y • b r)‖
          ≤ ‖f₀‖ * ‖∑ r ∈ Finset.range m, b.coord (i * n + 1 + r) y • b r‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ K_s * ‖∑ r ∈ Finset.range m, b.coord (i * n + 1 + r) y • b (i * n + 1 + r)‖ := by
            rw [hf₀_norm, one_mul]
            exact (hsub (fun r ↦ i * n + 1 + r)
              (fun _ _ hac ↦ Nat.add_lt_add_left hac _)).norm_basis_sum_le _ _
        _ ≤ K_s * (C_u * ‖y‖) := by
            rw [hproj_eq]
            exact mul_le_mul_of_nonneg_left
              ((b.proj _).le_of_opNorm_le (norm_proj_le_projConst b _) y) hKs0.le
        _ = C_f2 * ‖y‖ := by dsimp [C_f2]; ring
    have hcomp2 := complemented_pair_bound h3 hn (cp := cq_w) (cq := cp_v) (f := f₂)
      (fun i ↦ by
        rw [hw_eq]
        simp only [f₂, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, map_sum, map_smul]
        have hsum_eq : ∑ r ∈ Finset.range m, coeff r * f₀ (b r) = 1 := by
          simpa [finBlockBasis_zero_eq, map_sum, map_smul] using hf₀_apply
        rw [← hsum_eq]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.sum_eq_single r]
        · simp [b.ortho, mul_comm]
        · intro s _ hsr
          have hne : i * n + 1 + s ≠ i * n + 1 + r := by omega
          simp only [b.ortho, Pi.single_apply, hne, ↓reduceIte, mul_zero]
        · intro hr'; exact absurd hr hr')
      (fun i ↦ by
        rw [hv_eq]
        simp only [f₂, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        exact Finset.sum_eq_zero fun r _ ↦ by
          have hne : i * n + 1 + r ≠ i * n := by omega
          simp [b.ortho, hne])
      (fun i k hki ↦ ⟨by
        rw [hw_eq]
        simp only [f₂, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, map_sum, map_smul]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        rw [mul_eq_zero]
        right
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hr_lt := Finset.mem_range.mp hr; have hs_lt := Finset.mem_range.mp hs
        have hne : i * n + 1 + s ≠ k * n + 1 + r := by
          dsimp only [n] at *
          rcases lt_or_gt_of_ne hki with hlt | hgt <;> nlinarith
        simp [b.ortho, hne],
        by
        rw [hv_eq]
        simp only [f₂, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        exact Finset.sum_eq_zero fun r hr ↦ by
          have hr_lt := Finset.mem_range.mp hr
          have hne : i * n + 1 + r ≠ k * n := by
            dsimp only [n] at *
            rcases lt_or_gt_of_ne hki with hlt | hgt <;> nlinarith
          simp [b.ortho, hne]⟩)
      (Cf := C_f2) (Cq := C_q2) (by positivity) (by positivity) hf₂_norm
      (fun i ↦ by rw [hv_eq]; exact hb_upp (i * n)) A a
    have hstep2 :
        ‖∑ i ∈ A, a i • b i‖ ≤ K_s ^ 2 * M₂ * ‖∑ i ∈ A, a i • finBlockBasis b m coeff i‖ := by
      calc ‖∑ i ∈ A, a i • b i‖
          ≤ K_s * ‖∑ i ∈ A, a i • finBlockBasis b n cp_v i‖ := hv_equiv.norm_basis_sum_le A a
        _ ≤ K_s * (M₂ * ‖∑ i ∈ A, a i • finBlockBasis b n cq_w i‖) := by
            simpa [M₂, C_f2, C_q2, C_u, K_c, inv_inv] using
              mul_le_mul_of_nonneg_left hcomp2 hKs0.le
        _ ≤ K_s * (M₂ * (K_s * ‖∑ i ∈ A, a i • finBlockBasis b m coeff i‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hu_equiv_w A a).2 (by positivity)) hKs0.le
        _ = K_s ^ 2 * M₂ * ‖∑ i ∈ A, a i • finBlockBasis b m coeff i‖ := by ring
    exact hstep2.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))
  rw [one_div, inv_mul_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact ⟨h1_bound, h2_bound⟩

end ComplementationToEquivalence

section MainEquivalence

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- **Theorem 2.3 `(3) ==> (2)` (`main.tex:211-228`)**: if a subsymmetric unconditional Schauder
basis `b` on `ℕ` satisfies `HasDualUniformFinBlockComplemented b`, then both `b` and `b.dualBasis`
have uniformly equivalent finitely supported unit-vector block bases. -/
theorem thm_2_3_three_imp_two {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (hb : b.IsSubsymmetric) (h3 : HasDualUniformFinBlockComplemented b) :
    HasDualUniformFinBlockEquiv b := by
  have h3_pair := (hasDualUniformFinBlockComplemented_def b).1 h3
  rw [hasDualUniformFinBlockEquiv_def]
  exact ⟨uniformFinBlockEquiv_of_complemented hb h3_pair.1,
    uniformFinBlockEquiv_of_complemented (isSubsymmetric_dualBasis hb) h3_pair.2⟩

/-- **Theorem 2.3 `(3) ==> (1)` (`main.tex:195-205`)**: if a subsymmetric unconditional Schauder
basis `b` on `ℕ` satisfies `HasDualUniformFinBlockComplemented b`, then `b` is equivalent to the
canonical unit vector basis of `C₀(ℕ, 𝕜)` or `ℓ^p(ℕ, 𝕜)` for some `1 ≤ p < ∞`. -/
theorem thm_2_3_three_imp_one {b : UnconditionalSchauderBasis ℕ 𝕜 X}
    (hb : b.IsSubsymmetric) (h3 : HasDualUniformFinBlockComplemented b) :
    IsEquivalentToClassicalUnitBasis b :=
  thm_2_3_two_imp_one hb (thm_2_3_three_imp_two hb h3)

/-- **Theorem 2.3 (`main.tex:195-205`, full equivalence)**: for a subsymmetric unconditional
Schauder basis `b` on `ℕ` in a Banach space, equivalence to the unit vector basis of `C₀(ℕ, 𝕜)` or
`ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`), uniform equivalence of finitely supported unit-vector block bases of
`b` and `b*`, and uniform complementation of their closed spans are mutually equivalent. -/
theorem main_theorem {b : UnconditionalSchauderBasis ℕ 𝕜 X} (hb : b.IsSubsymmetric) :
    List.TFAE [
      IsEquivalentToClassicalUnitBasis b,
      HasDualUniformFinBlockEquiv b,
      HasDualUniformFinBlockComplemented b
    ] := by
  tfae_have 1 → 2 := fun h1 ↦ (thm_2_3_one_imp_two_and_three h1).1
  tfae_have 2 → 1 := thm_2_3_two_imp_one hb
  tfae_have 1 → 3 := fun h1 ↦ (thm_2_3_one_imp_two_and_three h1).2
  tfae_have 3 → 2 := thm_2_3_three_imp_two hb
  tfae_finish

/-- Pairwise biconditional formulation of Theorem 2.3 (`main.tex:195-205`). -/
theorem main_theorem_iff {b : UnconditionalSchauderBasis ℕ 𝕜 X} (hb : b.IsSubsymmetric) :
    (IsEquivalentToClassicalUnitBasis b ↔ HasDualUniformFinBlockEquiv b) ∧
      (HasDualUniformFinBlockEquiv b ↔ HasDualUniformFinBlockComplemented b) :=
  ⟨(main_theorem hb).out 1 2, (main_theorem hb).out 2 3⟩

end MainEquivalence

section SharpnessCounterexample

private lemma closedEmbedding_dual_isKComplemented.{u} {𝕜 H E : Type u} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (j : E →L[𝕜] StrongDual 𝕜 H) (hj_emb : Topology.IsClosedEmbedding j)
    (hj_norm : ∀ y : E, ‖j y‖ = ‖y‖)
    (N : Submodule 𝕜 E) (hN_sub_closed : IsClosed (N : Set E)) :
    N.IsKComplemented 1 := by
  rw [Submodule.isKComplemented_def]
  let N_dual : Submodule 𝕜 (StrongDual 𝕜 H) := N.map j.toLinearMap
  have hN_closed : IsClosed (N_dual : Set (StrongDual 𝕜 H)) :=
    hj_emb.isClosedMap _ hN_sub_closed
  let Φ : H ≃ₗᵢ⋆[𝕜] StrongDual 𝕜 H := InnerProductSpace.toDual 𝕜 H
  let N_H : Submodule 𝕜 H :=
    { carrier := Φ ⁻¹' (N_dual : Set (StrongDual 𝕜 H))
      add_mem' := fun hx hy ↦ by
        rw [Set.mem_preimage, map_add]; exact N_dual.add_mem hx hy
      zero_mem' := by rw [Set.mem_preimage, map_zero]; exact N_dual.zero_mem
      smul_mem' := fun c x hx ↦ by
        rw [Set.mem_preimage, map_smulₛₗ]; exact N_dual.smul_mem (star c) hx }
  have hNH_closed : IsClosed (N_H : Set H) := hN_closed.preimage Φ.continuous
  have : CompleteSpace N_H := hNH_closed.completeSpace_coe
  have : N_H.HasOrthogonalProjection :=
    N_H.hasOrthogonalProjection_iff_completeSpace.mpr inferInstance
  let P : H →L[𝕜] H := N_H.starProjection
  have hP_mem : ∀ x : H, Φ (P x) ∈ N_dual := fun x ↦ N_H.starProjection_apply_mem x
  let q_fun : E → E := fun y ↦ Classical.choose (hP_mem (Φ.symm (j y)))
  have hq_mem : ∀ y : E, q_fun y ∈ N := fun y ↦
    (Classical.choose_spec (hP_mem (Φ.symm (j y)))).1
  have hq_eq : ∀ y : E, j (q_fun y) = Φ (P (Φ.symm (j y))) := fun y ↦
    (Classical.choose_spec (hP_mem (Φ.symm (j y)))).2
  let Q_lin : E →ₗ[𝕜] E :=
    { toFun := q_fun
      map_add' := fun y₁ y₂ ↦ hj_emb.injective (by
        rw [map_add, hq_eq, hq_eq, hq_eq, map_add, map_add, map_add, map_add])
      map_smul' := fun c y ↦ hj_emb.injective (by
        simp only [RingHom.id_apply]
        rw [map_smul, hq_eq, hq_eq, map_smul, map_smulₛₗ, map_smulₛₗ, map_smulₛₗ]
        simp) }
  have hQ_cont : Continuous Q_lin := by
    rw [hj_emb.continuous_iff]
    have heq : (j ∘ Q_lin) = fun y ↦ Φ (P (Φ.symm (j y))) := funext hq_eq
    rw [heq]
    exact Φ.continuous.comp (P.continuous.comp (Φ.symm.continuous.comp j.continuous))
  let Q : E →L[𝕜] E := ⟨Q_lin, hQ_cont⟩
  have hQ_bound : ∀ y : E, ‖Q y‖ ≤ 1 * ‖y‖ := fun y ↦ by
    rw [one_mul, ← hj_norm (Q y), ← hj_norm y]
    change ‖j (q_fun y)‖ ≤ ‖j y‖
    rw [hq_eq, Φ.norm_map]
    have hP : ‖P (Φ.symm (j y))‖ ≤ ‖Φ.symm (j y)‖ := by
      simpa using P.le_of_opNorm_le N_H.starProjection_norm_le (Φ.symm (j y))
    exact hP.trans (by rw [Φ.symm.norm_map])
  have hQ_fix : ∀ y ∈ N, Q y = y := fun y hyN ↦ hj_emb.injective (by
    change j (q_fun y) = j y
    have hy_H : Φ.symm (j y) ∈ N_H := by
      change Φ (Φ.symm (j y)) ∈ N_dual
      rw [Φ.apply_symm_apply]
      exact ⟨y, hyN, rfl⟩
    have hfix : P (Φ.symm (j y)) = Φ.symm (j y) :=
      N_H.starProjection_mem_subspace_eq_self ⟨_, hy_H⟩
    rw [hq_eq, hfix, Φ.apply_symm_apply])
  have hQ_range : LinearMap.range Q.toLinearMap = N := by
    ext y
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ hq_mem x, fun hy ↦ ⟨y, hQ_fix y hy⟩⟩
  have hQ_proj : Q.comp Q = Q :=
    ContinuousLinearMap.ext fun y ↦ hQ_fix (Q y) (hq_mem y)
  have hQ_norm : ‖Q‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound Q zero_le_one hQ_bound
  exact ⟨Q, hQ_range, hQ_proj, hQ_norm⟩

private lemma hilbert_hasDualUniformFinBlockComplemented.{u} {𝕜 H : Type u} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (b : UnconditionalSchauderBasis ℕ 𝕜 H) :
    HasDualUniformFinBlockComplemented b := by
  rw [hasDualUniformFinBlockComplemented_def]
  refine ⟨?_, ?_⟩
  · rw [hasUniformFinBlockComplemented_def]
    refine ⟨1, le_rfl, fun m coeff _ _ ↦ ?_⟩
    rw [Submodule.isKComplemented_def]
    let M : Submodule 𝕜 H :=
      (Submodule.span 𝕜 (Set.range (finBlockBasis b m coeff))).topologicalClosure
    have hM_closed : IsClosed (M : Set H) := Submodule.isClosed_topologicalClosure _
    have : CompleteSpace M := hM_closed.completeSpace_coe
    have : M.HasOrthogonalProjection :=
      M.hasOrthogonalProjection_iff_completeSpace.mpr inferInstance
    refine ⟨M.starProjection, ?_, ?_, M.starProjection_norm_le⟩
    · ext x
      simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
      exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ M.starProjection_apply_mem y,
        fun hx ↦ ⟨x, M.starProjection_mem_subspace_eq_self ⟨x, hx⟩⟩⟩
    · exact ContinuousLinearMap.ext fun x ↦
        M.starProjection_mem_subspace_eq_self
          ⟨M.starProjection x, M.starProjection_apply_mem x⟩
  · rw [hasUniformFinBlockComplemented_def]
    have hD_closed :
        IsClosed ((Submodule.span 𝕜 (Set.range b.coord)).topologicalClosure :
          Set (StrongDual 𝕜 H)) :=
      Submodule.isClosed_topologicalClosure _
    let _ : ContinuousAdd (Submodule.span 𝕜 (Set.range b.coord)).topologicalClosure :=
      ⟨continuous_induced_rng.mpr
        (continuous_add.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)))⟩
    exact ⟨1, le_rfl, fun m coeff _ _ ↦
      closedEmbedding_dual_isKComplemented
        (Submodule.subtypeL (Submodule.span 𝕜 (Set.range b.coord)).topologicalClosure)
        hD_closed.isClosedEmbedding_subtypeVal
        (fun y ↦ Submodule.norm_coe y)
        _
        (Submodule.isClosed_topologicalClosure _)⟩

/-- **Sharpness of seminormalization (`main.tex:204-205`)**: on the Hilbert space `ℓ^2(ℕ, 𝕜)`, the
non-seminormalized unconditional basis `b_n = 2⁻¹ ^ n • e_n` has `1`-complemented closed spans for
every block basic sequence of `b` and `b*`, yet `b` is not equivalent to the unit vector basis of
`C₀(ℕ, 𝕜)` or `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`). -/
theorem non_seminormalized_counterexample_three_imp_one.{u} (𝕜 : Type u) [RCLike 𝕜] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : NormedSpace 𝕜 H) (_ : CompleteSpace H)
      (b : UnconditionalSchauderBasis ℕ 𝕜 H),
      HasDualUniformFinBlockComplemented b ∧ ¬ IsEquivalentToClassicalUnitBasis b := by
  let H := ↥(lp (fun _ : ℕ ↦ 𝕜) 2)
  let e : UnconditionalSchauderBasis ℕ 𝕜 H :=
    lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) (p := 2) ENNReal.ofNat_ne_top
  let b : UnconditionalSchauderBasis ℕ 𝕜 H := e.scale (c := fun n : ℕ ↦ (2 : 𝕜)⁻¹ ^ n)
    (fun n ↦ pow_ne_zero n (inv_ne_zero two_ne_zero))
  refine ⟨H, inferInstance, inferInstance, inferInstance, b,
    hilbert_hasDualUniformFinBlockComplemented b, ?_⟩
  · intro h1
    rw [isEquivalentToClassicalUnitBasis_def] at h1
    have hcontra : ∀ {Y : Type u} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
        (e' : UnconditionalSchauderBasis ℕ 𝕜 Y),
        e'.IsNormalized → ¬ b.IsEquivalent e' := by
      intro Y _ _ _ e' he' heq
      rw [UnconditionalSchauderBasis.isEquivalent_iff_exists_norm_sum_bounds b e'] at heq
      obtain ⟨_, _, w, hw, hbounds⟩ := heq
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hw) (by norm_num : (2⁻¹ : ℝ) < 1)
      have hN_bound := (hbounds {N} (fun _ ↦ 1)).2
      have he'_norm : ‖e' N‖ = 1 := e'.isNormalized_iff.mp he' N
      have he_norm : ‖e N‖ = 1 :=
        GeneralSchauderBasis.isNormalized_iff.mp
          (lp.isNormalized_unconditionalBasis (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top) N
      simp only [Finset.sum_singleton, one_smul, he'_norm, b,
        GeneralSchauderBasis.scale_apply, norm_smul, norm_pow, norm_inv,
        RCLike.norm_ofNat, he_norm] at hN_bound
      have hmul : w * ((2 : ℝ)⁻¹ ^ N) < w * w⁻¹ := mul_lt_mul_of_pos_left hN hw
      rw [mul_inv_cancel₀ hw.ne'] at hmul
      linarith
    rcases h1 with hc0 | ⟨p, hp1, hfact⟩
    · exact hcontra (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜))
        ZeroAtInftyContinuousMap.isNormalized_unconditionalBasis hc0
    · have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
      exact hcontra (lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)
        (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top)
        (lp.isNormalized_unconditionalBasis ENNReal.ofReal_ne_top) hfact

/-- **Sharpness of subsymmetry even for normalized bases (`main.tex:195-205`)**: on the `ℓ¹`-sum
of finite-dimensional Euclidean spaces `(∑_{k=0}^∞ ℓ_2^{k+1})_{ℓ¹}`, the canonical normalized
`1`-unconditional basis `ell2SumBasis 𝕜` satisfies `HasDualUniformFinBlockComplemented` (with
constant `3`), yet fails both `HasDualUniformFinBlockEquiv` and `IsEquivalentToClassicalUnitBasis`.
Thus Theorem 2.3 `(3) ==> (2)` and `(3) ==> (1)` fail without subsymmetry even for normalized
unconditional bases. -/
theorem normalized_counterexample_three_imp_two_and_one.{u} (𝕜 : Type u) [RCLike 𝕜] :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace 𝕜 X) (_ : CompleteSpace X)
      (b : UnconditionalSchauderBasis ℕ 𝕜 X),
      b.IsNormalized ∧
      HasDualUniformFinBlockComplemented b ∧
      ¬ HasDualUniformFinBlockEquiv b ∧
      ¬ IsEquivalentToClassicalUnitBasis b :=
  ⟨ell2SumSpace 𝕜, inferInstance, inferInstance, inferInstance, ell2SumBasis 𝕜,
    ell2SumBasis_isNormalized 𝕜,
    ell2SumBasis_hasDualUniformFinBlockComplemented 𝕜,
    ell2SumBasis_not_hasDualUniformFinBlockEquiv 𝕜,
    ell2SumBasis_not_isEquivalentToClassicalUnitBasis 𝕜⟩

end SharpnessCounterexample

end

end Papers.arxiv_2202_07057
