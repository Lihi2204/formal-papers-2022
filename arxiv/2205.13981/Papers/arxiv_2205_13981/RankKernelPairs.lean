module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minjia Shi, Shukai Wang, Xiaoxiao Li,
   "$\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear codes: rank and kernel", arXiv:2205.13981 (v1),
   https://arxiv.org/abs/2205.13981. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_13981.KernelBounds
public import Papers.arxiv_2205_13981.RankConstruction

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases

/-!
# Rank–Kernel Pairs for $\mathbb{Z}_3\mathbb{Z}_9$-Linear Codes (Section 5)

Formalizes Section 5 (lines 839–1081) of Minjia Shi, Shukai Wang, and Xiaoxiao Li,
*$\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear codes: rank and kernel* (`arXiv:2205.13981v1`):

1. **Lemma 15**: exact rank bounds for fixed kernel dimension
   $\ker(C) = \gamma + 2\delta - \overline{k}$ (`IsType.codeRank_eq_of_codeKernelDim_eq`,
   `IsType.codeRank_sub_bounds_of_codeKernelDim_eq`,
   `IsType.codeRank_bounds_of_codeKernelDim_eq`).
2. **Erratum 1b (display line 900)**: non-vacuity and disproof of the literal upper bound
   $\beta + \gamma + \kappa$ at $(1, 4; 1, 3; 1)$ with $\overline{k} = 1$
   (`sec5_rank_upper_nonvacuity`, `sec5_rank_upper_literal_counterexample`,
   `sec5_rank_upper_literal_disproof`).
3. **Theorem 16**: construction `th16Mat`, kernel/rank realization
   (`standardCode_th16_codeKernelDim_eq`, `standardCode_th16_codeRank_eq`), and full equivalence
   `exists_codeRank_and_codeKernelDim_eq_iff`.
4. **Example and Table 1**: spectrum for type $(\alpha, \beta; 2, 6; 1)$ and
   $\beta = 14$ (`tab1_rank_kernel_iff`, `tab1_table_entries`), plus explicit matrices
   `tab1S15_10`–`tab1S21_10` (`tab1_explicit_matrices`).

## Source correspondence & errata

* `main.tex` (`arXiv:2205.13981v1`, lines 839–1081):
  Lemma 15 (`\label{l:15}`, 844–900), Erratum 1b (line 900: $\beta + \gamma + \kappa$ typo for
  $\beta + \delta + \kappa$), Theorem 16 (`\label{th:16}`, 902–948), Example and Table 1
  (`\label{tab:1}`, 950–1011).
-/

public section

namespace Papers.arxiv_2205_13981

open Finset

/-! ### 1. Lemma 15: Rank bounds for fixed kernel dimension -/

section LemmaFifteen

private lemma zmod9_three_mul_cube (a : ZMod 9) :
    (3 : ZMod 9) * (a * (a * a)) = (3 : ZMod 9) * a := by fin_cases a <;> decide

private lemma three_nsmul_wordMul_cube {α β : ℕ} (w : ZpZp2Word 3 α β) :
    3 • wordMul w (wordMul w w) = 3 • w := by
  rw [three_nsmul_wordMul]; ext i
  · change (0 : ZMod 3) = (3 • w.1) i
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · change (3 : ZMod 9) * (w.2 i * (wordMul w w).2 i) = (3 • w.2) i
    rw [wordMul_snd, Pi.mul_apply, nsmul_eq_mul, Nat.cast_ofNat]
    exact zmod9_three_mul_cube (w.2 i)

private lemma natCard_zpZp2LinearCode {p α β γ δ κ : ℕ} [Fact p.Prime]
    {C : ZpZp2AdditiveCode p α β} (hC : IsType C γ δ κ) :
    Nat.card (zpZp2LinearCode C) = p ^ (γ + 2 * δ) := by
  let _ : Finite (ZpZp2Word p α β) := inferInstance
  let _ : Finite (ZpZp2Image p α β) := inferInstance
  have heq : (zpZp2LinearCode C).ncard = (C : Set (ZpZp2Word p α β)).ncard := by
    rw [zpZp2LinearCode_def]
    exact Set.ncard_image_of_injective (C : Set (ZpZp2Word p α β)) extGrayMap_injective
  rw [Nat.card_coe_set_eq, heq, ← Nat.card_coe_set_eq]; exact hC.natCard_eq

private lemma natCard_submodule_eq_pow {p : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι]
    (W : Submodule (ZMod p) (ι → ZMod p)) :
    Nat.card W = p ^ Module.finrank (ZMod p) W := by
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
  let _ : Fintype W := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card p]

private lemma choose_pairs_triples_eq (k : ℕ) :
    k + 3 * Nat.choose k 2 + Nat.choose k 3 = Nat.choose k 2 + Nat.choose (k + 2) 3 := by
  have h1 := rank_upper_binomial_eq 0 k
  have h2 : Nat.choose (k + 1) 2 = k + Nat.choose k 2 := by
    simpa [Nat.choose_one_right] using Nat.choose_succ_succ k 1
  omega

private lemma evalGen_elim0_eq {α β k : ℕ} (v₀ : Fin k → ZpZp2Word 3 α β)
    (c : (Fin 0 → ZMod 3) × (Fin k → ZMod 9)) :
    evalGen (Fin.elim0 : Fin 0 → ZpZp2Word 3 α β) v₀ c = ∑ j : Fin k, (c.2 j).val • v₀ j := by
  rw [evalGen_def, Finset.sum_eq_zero (fun i _ ↦ Fin.elim0 i), zero_add]

private lemma isGeneratorBasis_coset_subcode {α β γ δ kbar : ℕ}
    {C : ZpZp2AdditiveCode 3 α β} {u : Fin γ → ZpZp2Word 3 α β} {v : Fin δ → ZpZp2Word 3 α β}
    (hb : IsGeneratorBasis C u v) (idx : Fin kbar ↪ Fin δ) :
    IsGeneratorBasis (AddSubgroup.closure (Set.range (fun i ↦ v (idx i))))
      (Fin.elim0 : Fin 0 → ZpZp2Word 3 α β) (fun i ↦ v (idx i)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let C₀ : ZpZp2AdditiveCode 3 α β := AddSubgroup.closure (Set.range (fun i ↦ v (idx i)))
  have hb' := (isGeneratorBasis_def C u v).mp hb
  have hu₀ : ∀ i : Fin 0, 3 • (Fin.elim0 i : ZpZp2Word 3 α β) = 0 := fun i ↦ Fin.elim0 i
  have hv₀ : ∀ j : Fin kbar, 3 ^ 2 • v (idx j) = 0 := fun j ↦ pow_sq_nsmul_zpZp2Word _
  rw [isGeneratorBasis_def]
  refine ⟨fun i ↦ Fin.elim0 i, fun j ↦ hb'.2.1 (idx j), ?_, ?_⟩
  · ext w; simp only [Set.mem_range, SetLike.mem_coe]; constructor
    · rintro ⟨c, rfl⟩; rw [evalGen_elim0_eq]
      exact C₀.sum_mem fun j _ ↦ C₀.nsmul_mem (AddSubgroup.subset_closure ⟨j, rfl⟩) _
    · intro hw; change w ∈ C₀ at hw
      induction hw using AddSubgroup.closure_induction with
      | mem _ hx =>
        obtain ⟨j, rfl⟩ := hx; refine ⟨(0, Pi.single j 1), ?_⟩
        rw [evalGen_elim0_eq, Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]
        simp [show (1 : ZMod 9).val = 1 from rfl]
      | zero => exact ⟨0, by simp [evalGen_def]⟩
      | add _ _ _ _ ihx ihy =>
        obtain ⟨cx, rfl⟩ := ihx; obtain ⟨cy, rfl⟩ := ihy
        exact ⟨cx + cy, evalGen_add_of_order hu₀ hv₀ cx cy⟩
      | neg _ _ ihx =>
        obtain ⟨cx, rfl⟩ := ihx; refine ⟨-cx, eq_neg_of_add_eq_zero_left ?_⟩
        rw [← evalGen_add_of_order hu₀ hv₀, neg_add_cancel]; simp [evalGen_def]
  · intro c₁ c₂ h
    let lift : (Fin kbar → ZMod 9) → Fin δ → ZMod 9 := fun d j ↦
      ∑ i : Fin kbar, if idx i = j then d i else 0
    have hlift_idx (d : Fin kbar → ZMod 9) (i : Fin kbar) : lift d (idx i) = d i := by
      dsimp only [lift]
      rw [Finset.sum_eq_single i
        (fun i' _ hi' ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (idx.injective heq) hi') (by simp)]
      simp only [↓reduceIte]
    have hlift_not (d : Fin kbar → ZMod 9) (j : Fin δ) (hj : j ∉ Set.range idx) : lift d j = 0 :=
      Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd ⟨i, heq⟩ hj
    have heval_lift (d : Fin kbar → ZMod 9) :
        evalGen u v (0, lift d) = ∑ j : Fin kbar, (d j).val • v (idx j) := by
      rw [evalGen_def, Finset.sum_eq_zero (fun _ _ ↦ by simp), zero_add]
      have hsplit : ∑ j : Fin δ, (lift d j).val • v j =
          ∑ j ∈ Finset.univ.image idx, (lift d j).val • v j := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        rw [hlift_not d j (fun ⟨i, hi⟩ ↦ hj (hi ▸ mem_image_of_mem idx (mem_univ i))),
          ZMod.val_zero, zero_smul]
      rw [hsplit, Finset.sum_image (fun i₁ _ i₂ _ hi ↦ idx.injective hi)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hlift_idx d i]
    have heq_eval : evalGen u v (0, lift c₁.2) = evalGen u v (0, lift c₂.2) := by
      rw [heval_lift c₁.2, heval_lift c₂.2, ← evalGen_elim0_eq _ c₁, ← evalGen_elim0_eq _ c₂, h]
    have hcd := hb'.2.2.2 heq_eval
    refine Prod.ext (funext fun i ↦ Fin.elim0 i) (funext fun i ↦ ?_)
    have hi := congrFun (congrArg Prod.snd hcd) (idx i)
    change lift c₁.2 (idx i) = lift c₂.2 (idx i) at hi; rwa [hlift_idx, hlift_idx] at hi

/-- **Lemma 15 (`\label{l:15}`, $\overline{k} = 0$ case)**: if $\mathcal{C}$ is a
$\mathbb{Z}_3\mathbb{Z}_9$-additive code of type $(\alpha, \beta; \gamma, \delta; \kappa)$ and
$\ker(\Phi(\mathcal{C})) = \gamma + 2\delta$, then $\mathrm{rank}(\Phi(\mathcal{C})) =
\gamma + 2\delta$. -/
theorem IsType.codeRank_eq_of_codeKernelDim_eq {α β γ δ κ : ℕ}
    {C : ZpZp2AdditiveCode 3 α β} (hC : IsType C γ δ κ)
    (hker : codeKernelDim (zpZp2LinearCode C) = γ + 2 * δ) :
    codeRank (zpZp2LinearCode C) = γ + 2 * δ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : Finite (ZpZp2Image 3 α β) := inferInstance
  have hsub := codeKernel_subset_of_zero_mem (zero_mem_zpZp2LinearCode C)
  have hle : (zpZp2LinearCode C).ncard ≤
      (codeKernel (zpZp2LinearCode C) : Set (ZpZp2Image 3 α β)).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    change Nat.card (zpZp2LinearCode C) ≤ Nat.card (codeKernel (zpZp2LinearCode C))
    rw [natCard_zpZp2LinearCode hC, natCard_submodule_eq_pow, ← codeKernelDim_def, hker]
  have hker_eq := Set.eq_of_subset_of_ncard_le hsub hle (Set.toFinite _)
  have hspan_eq : (codeSpan (zpZp2LinearCode C) : Set (ZpZp2Image 3 α β)) = zpZp2LinearCode C :=
    (isLinearCodeSet_iff_eq_codeSpan _).mp
      ((codeKernel_eq_iff_isLinearCodeSet (zero_mem_zpZp2LinearCode C)).mp hker_eq)
  rw [codeRank_def, SetLike.coe_injective (hspan_eq.trans hker_eq.symm),
    ← codeKernelDim_def, hker]

/-- **Lemma 15 (`\label{l:15}`, $1 \le \overline{k} \le \delta$ case)**: if $\mathcal{C}$ is a
$\mathbb{Z}_3\mathbb{Z}_9$-additive code of type $(\alpha, \beta; \gamma, \delta; \kappa)$ and
$\ker(\Phi(\mathcal{C})) = \gamma + 2\delta - \overline{k}$ with $1 \le \overline{k} \le \delta$,
then $1 \le \mathrm{rank}(\Phi(\mathcal{C})) - (\gamma + 2\delta) \le
\binom{\overline{k}}{2} + \binom{\overline{k}+2}{3}$. -/
theorem IsType.codeRank_sub_bounds_of_codeKernelDim_eq {α β γ δ κ kbar : ℕ}
    {C : ZpZp2AdditiveCode 3 α β} (hC : IsType C γ δ κ) (hk1 : 1 ≤ kbar) (hkδ : kbar ≤ δ)
    (hker : codeKernelDim (zpZp2LinearCode C) = γ + 2 * δ - kbar) :
    1 ≤ codeRank (zpZp2LinearCode C) - (γ + 2 * δ) ∧
      codeRank (zpZp2LinearCode C) - (γ + 2 * δ) ≤
        Nat.choose kbar 2 + Nat.choose (kbar + 2) 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : Finite (ZpZp2Image 3 α β) := inferInstance
  have hge := hC.codeRank_ge
  have hlo : 1 ≤ codeRank (zpZp2LinearCode C) - (γ + 2 * δ) := by
    by_contra hnot; have hrk : codeRank (zpZp2LinearCode C) = γ + 2 * δ := by omega
    have hsub : zpZp2LinearCode C ⊆ (codeSpan (zpZp2LinearCode C) : Set (ZpZp2Image 3 α β)) :=
      codeSpan_def (zpZp2LinearCode C) ▸ Submodule.subset_span
    have hle : (codeSpan (zpZp2LinearCode C) : Set (ZpZp2Image 3 α β)).ncard ≤
        (zpZp2LinearCode C).ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      change Nat.card (codeSpan (zpZp2LinearCode C)) ≤ Nat.card (zpZp2LinearCode C)
      rw [natCard_submodule_eq_pow, ← codeRank_def, natCard_zpZp2LinearCode hC, hrk]
    have hker_eq := hC.codeKernelDim_eq_of_isLinearCodeSet
      ((isLinearCodeSet_iff_eq_codeSpan _).mpr
        (Set.eq_of_subset_of_ncard_le hsub hle (Set.toFinite _)).symm)
    omega
  refine ⟨hlo, ?_⟩
  obtain ⟨u, v, hb⟩ := hC.exists_isGeneratorBasis
  obtain ⟨idx, _, _, hunion, _, _, _⟩ := hC.exists_coset_basis_of_codeKernelDim hb hker hkδ
  let v₀ : Fin kbar → ZpZp2Word 3 α β := fun i ↦ v (idx i)
  let C₀ : ZpZp2AdditiveCode 3 α β := AddSubgroup.closure (Set.range v₀)
  have hb₀ := isGeneratorBasis_coset_subcode hb idx
  have hv_mem (j : Fin δ) : v j ∈ C := by
    rw [← SetLike.mem_coe, ← ((isGeneratorBasis_def C u v).mp hb).2.2.1]
    refine ⟨(0, Pi.single j 1), ?_⟩
    rw [evalGen_def, Finset.sum_eq_zero (fun _ _ ↦ by simp), zero_add,
      Finset.sum_eq_single j (fun _ _ hk ↦ by simp [hk]) (by simp)]
    simp [show (1 : ZMod 9).val = 1 from rfl]
  let K : Submodule (ZMod 3) (ZpZp2Image 3 α β) := codeKernel (zpZp2LinearCode C)
  let Idx := Fin kbar ⊕ Fin kbar ⊕ P2Strict kbar ⊕ P2Strict kbar ⊕ P2Strict kbar ⊕ P3Strict kbar
  let gen : Idx → ZpZp2Image 3 α β
    | Sum.inl i => extGrayMap 3 α β (v₀ i)
    | Sum.inr (Sum.inl j) => extGrayMap 3 α β (3 • wordMul (v₀ j) (v₀ j))
    | Sum.inr (Sum.inr (Sum.inl kl)) => extGrayMap 3 α β (3 • wordMul (v₀ kl.1.1) (v₀ kl.1.2))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl kl))) =>
      extGrayMap 3 α β (3 • wordMul (v₀ kl.1.1) (wordMul (v₀ kl.1.1) (v₀ kl.1.2)))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl kl)))) =>
      extGrayMap 3 α β (3 • wordMul (v₀ kl.1.1) (wordMul (v₀ kl.1.2) (v₀ kl.1.2)))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr xyz)))) =>
      extGrayMap 3 α β (3 • wordMul (v₀ xyz.1.1) (wordMul (v₀ xyz.1.2.1) (v₀ xyz.1.2.2)))
  let S₀ : Submodule (ZMod 3) (ZpZp2Image 3 α β) := Submodule.span (ZMod 3) (Set.range gen)
  have h3v_ker (j : Fin kbar) : extGrayMap 3 α β (3 • v₀ j) ∈ K :=
    extGrayMap_mem_codeKernel_of_nsmul_eq_zero (C.nsmul_mem (hv_mem (idx j)) 3)
      (by rw [← mul_nsmul', show 3 * 3 = 3 ^ 2 from rfl]; exact pow_sq_nsmul_zpZp2Word _)
  have hC₀_le : codeSpan (zpZp2LinearCode C₀) ≤ K ⊔ S₀ := by
    rw [codeSpan_zpZp2LinearCode_eq_span_three hb₀, Submodule.span_le]
    rintro w (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, l, hlk, rfl⟩) | ⟨x, y, z', hxy, hyz, rfl⟩)
    · exact Fin.elim0 i
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨Sum.inl j, rfl⟩)
    · rcases eq_or_lt_of_le hlk with rfl | hlt
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨Sum.inr (Sum.inl l), rfl⟩)
      · rw [wordMul_comm]; exact Submodule.mem_sup_right
          (Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inl ⟨(l, k), hlt⟩)), rfl⟩)
    · rcases eq_or_lt_of_le hxy with rfl | hxy' <;> rcases eq_or_lt_of_le hyz with rfl | hyz'
      · rw [three_nsmul_wordMul_cube]; exact Submodule.mem_sup_left (h3v_ker x)
      · exact Submodule.mem_sup_right (Submodule.subset_span
          ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(x, z'), hyz'⟩))), rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span
          ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(x, y), hxy'⟩)))), rfl⟩)
      · exact Submodule.mem_sup_right (Submodule.subset_span
          ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(x, y, z'), hxy', hyz'⟩)))), rfl⟩)
  have hC_le : codeSpan (zpZp2LinearCode C) ≤ K ⊔ S₀ := by
    rw [codeSpan_def, Submodule.span_le]; intro y hy; rw [hunion] at hy
    simp only [Set.mem_iUnion, Set.mem_image, SetLike.mem_coe] at hy
    obtain ⟨a, xK, hxK, rfl⟩ := hy
    let c₂ : Fin kbar → ZMod 9 := fun i ↦ ((a i).val : ZMod 9)
    have hsum_eq : ∑ i : Fin kbar, (a i).val • v (idx i) =
        evalGen (Fin.elim0 : Fin 0 → ZpZp2Word 3 α β) v₀ (0, c₂) := by
      rw [evalGen_elim0_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ZMod.val_natCast_of_lt (lt_trans (ZMod.val_lt (a i)) (by decide))]
    refine Submodule.add_mem _ (Submodule.mem_sup_left hxK) (hC₀_le ?_)
    rw [codeSpan_def]; apply Submodule.subset_span; rw [mem_zpZp2LinearCode_iff]
    refine ⟨_, ?_, rfl⟩
    rw [hsum_eq, ← SetLike.mem_coe, ← ((isGeneratorBasis_def C₀ _ _).mp hb₀).2.2.1]
    exact ⟨(0, c₂), rfl⟩
  have hS₀_le : Module.finrank (ZMod 3) S₀ ≤ Fintype.card Idx := by
    rw [show S₀ = Submodule.span (ZMod 3) (Set.range gen) from rfl,
      ← Fintype.range_linearCombination (R := ZMod 3) gen]
    exact le_trans (LinearMap.finrank_range_le _) (by rw [Module.finrank_fintype_fun_eq_card])
  have hIdx_card : Fintype.card Idx =
      kbar + (kbar + 3 * Nat.choose kbar 2 + Nat.choose kbar 3) := by
    simp only [Idx, Fintype.card_sum, Fintype.card_fin, card_p2Strict_eq, card_p3Strict_eq]; omega
  have hle_sup := le_trans (Submodule.finrank_mono hC_le)
    (le_trans ((Nat.le_add_right _ _).trans_eq (Submodule.finrank_sup_add_finrank_inf_eq K S₀))
      (Nat.add_le_add_left hS₀_le _))
  rw [← codeRank_def, ← codeKernelDim_def, hker, hIdx_card] at hle_sup
  have := choose_pairs_triples_eq kbar; omega

/-- **Lemma 15 (`\label{l:15}`, repaired combined bound, lines 898–900)**: for any
$\mathbb{Z}_3\mathbb{Z}_9$-additive code $\mathcal{C}$ of type
$(\alpha, \beta; \gamma, \delta; \kappa)$ with $\ker(\Phi(\mathcal{C})) = \gamma + 2\delta -
\overline{k}$ ($\overline{k} \le \delta$),
$\gamma + 2\delta \le \mathrm{rank}(\Phi(\mathcal{C})) \le \min\bigl(\beta + \delta + \kappa,\;
\gamma + 2\delta + \binom{\overline{k}}{2} + \binom{\overline{k}+2}{3}\bigr)$. -/
theorem IsType.codeRank_bounds_of_codeKernelDim_eq {α β γ δ κ kbar : ℕ}
    {C : ZpZp2AdditiveCode 3 α β} (hC : IsType C γ δ κ) (hkδ : kbar ≤ δ)
    (hker : codeKernelDim (zpZp2LinearCode C) = γ + 2 * δ - kbar) :
    γ + 2 * δ ≤ codeRank (zpZp2LinearCode C) ∧
      codeRank (zpZp2LinearCode C) ≤
        min (β + δ + κ) (γ + 2 * δ + Nat.choose kbar 2 + Nat.choose (kbar + 2) 3) := by
  refine ⟨hC.codeRank_ge, le_min hC.codeRank_le_beta_add_delta_add_kappa ?_⟩
  by_cases hk0 : kbar = 0
  · subst hk0; rw [hC.codeRank_eq_of_codeKernelDim_eq (by simpa using hker)]; omega
  · have := (hC.codeRank_sub_bounds_of_codeKernelDim_eq
      (Nat.pos_of_ne_zero hk0) hkδ hker).2; omega

end LemmaFifteen

/-! ### 2. Erratum 1b: Disproof of the literal upper bound in line 900 -/

section ErratumOneB

/-- Non-vacuity witness for type $(1, 4; 1, 3; 1)$ with $\overline{k} = 1$ ($\ker(C) = 6$)
in `sec5_rank_upper_literal_disproof`. -/
theorem sec5_rank_upper_nonvacuity :
    ∃ (C : ZpZp2AdditiveCode 3 1 4),
      0 < 1 ∧ 0 < 4 ∧ 0 < 1 ∧ 0 < 3 ∧ 0 < 1 ∧
      SatisfiesTypeCond 1 4 1 3 1 ∧ IsType C 1 3 1 ∧ 1 ≤ 3 ∧
      codeKernelDim (zpZp2LinearCode C) = 1 + 2 * 3 - 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcond : SatisfiesTypeCond 1 4 1 3 1 := by rw [satisfiesTypeCond_iff]; decide
  obtain ⟨C, hC, hker⟩ := IsType.exists_codeKernelDim_eq (p := 3) (by decide) hcond
    (by decide : 1 ≤ 3) (fun _ ↦ by decide)
  exact ⟨C, by decide, by decide, by decide, by decide, by decide, hcond, hC, by decide, hker⟩

/-- **Erratum 1b counterexample**: at $(\alpha, \beta; \gamma, \delta; \kappa) = (1, 4; 1, 3; 1)$
with $\overline{k} = 1$, a code $C$ with $\ker(C) = 6$ exists (since $\delta + \gamma = 4 < 5 =
\beta + \kappa$), yet $\mathrm{rank}(C) \ge 8 > 6 = \min(4 + 1 + 1, 7 + \binom{1}{2} +
\binom{3}{3})$. -/
theorem sec5_rank_upper_literal_counterexample :
    ∃ (C : ZpZp2AdditiveCode 3 1 4),
      0 < 1 ∧ 0 < 4 ∧ 0 < 1 ∧ 0 < 3 ∧ 0 < 1 ∧
      SatisfiesTypeCond 1 4 1 3 1 ∧ IsType C 1 3 1 ∧ 1 ≤ 3 ∧
      codeKernelDim (zpZp2LinearCode C) = 1 + 2 * 3 - 1 ∧
      ¬ (codeRank (zpZp2LinearCode C) ≤
        min (4 + 1 + 1) (1 + 2 * 3 + Nat.choose 1 2 + Nat.choose (1 + 2) 3)) := by
  obtain ⟨C, h1, h2, h3, h4, h5, hcond, hC, hkδ, hker⟩ := sec5_rank_upper_nonvacuity
  have hge := hC.codeRank_ge
  have hsub := (hC.codeRank_sub_bounds_of_codeKernelDim_eq (le_refl 1) hkδ hker).1
  have hmin : min (4 + 1 + 1) (1 + 2 * 3 + Nat.choose 1 2 + Nat.choose (1 + 2) 3) = 6 := by decide
  exact ⟨C, h1, h2, h3, h4, h5, hcond, hC, hkδ, hker, by omega⟩

/-- **Erratum 1b (disproof of literal display line 900)**: the upper bound $\min(\beta + \gamma +
\kappa, \gamma + 2\delta + \binom{\overline{k}}{2} + \binom{\overline{k}+2}{3})$ in
`main.tex` (line 900) is false even under $0 < \alpha, \beta,
\gamma, \delta, \kappa$, condition `(1)`, $\overline{k} \le \delta$, and $\ker(C) =
\gamma + 2\delta - \overline{k}$. -/
theorem sec5_rank_upper_literal_disproof :
    ¬ ∀ α β γ δ κ kbar (C : ZpZp2AdditiveCode 3 α β),
      0 < α → 0 < β → 0 < γ → 0 < δ → 0 < κ →
      SatisfiesTypeCond α β γ δ κ → IsType C γ δ κ → kbar ≤ δ →
      codeKernelDim (zpZp2LinearCode C) = γ + 2 * δ - kbar →
      codeRank (zpZp2LinearCode C) ≤
        min (β + γ + κ) (γ + 2 * δ + Nat.choose kbar 2 + Nat.choose (kbar + 2) 3) := by
  intro h; obtain ⟨C, h1, h2, h3, h4, h5, hcond, hC, hkδ, hker, hnot⟩ :=
    sec5_rank_upper_literal_counterexample
  exact hnot (h 1 4 1 3 1 1 C h1 h2 h3 h4 h5 hcond hC hkδ hker)

end ErratumOneB

/-! ### 3. Theorem 16: Construction and characterization of `(r, k)` pairs -/

section TheoremSixteen

/-- The $\delta \times s$ block matrix $S_{r,k}$ of Theorem 16: on rows
$j < \overline{k}$, column $0$ is $(2, \dots, 2)^T$, columns $1, \dots, \overline{r} - 1$ come
from `matM kbar` via `f`, and remaining columns vanish; rows $j \ge \overline{k}$ are zero. -/
def th16Mat (δ kbar rbar s : ℕ) (f : Fin (rbar - 1) ↪ MColIdx kbar) :
    Matrix (Fin δ) (Fin s) (ZMod 9) := Matrix.of fun j y₁ ↦
  if hj : j.1 < kbar then if hy : y₁.1 < rbar then
    if hy0 : y₁.1 = 0 then 2 else matM kbar ⟨j.1, hj⟩ (f ⟨y₁.1 - 1, by omega⟩) else 0 else 0

theorem th16Mat_def (δ kbar rbar s : ℕ) (f : Fin (rbar - 1) ↪ MColIdx kbar) :
    th16Mat δ kbar rbar s f = Matrix.of fun j y₁ ↦
      if hj : j.1 < kbar then if hy : y₁.1 < rbar then
        if hy0 : y₁.1 = 0 then 2 else matM kbar ⟨j.1, hj⟩ (f ⟨y₁.1 - 1, by omega⟩)
      else 0 else 0 := (rfl)

theorem th16Mat_apply (δ kbar rbar s : ℕ) (f : Fin (rbar - 1) ↪ MColIdx kbar)
    (j : Fin δ) (y₁ : Fin s) :
    th16Mat δ kbar rbar s f j y₁ =
      if hj : j.1 < kbar then if hy : y₁.1 < rbar then
        if hy0 : y₁.1 = 0 then 2 else matM kbar ⟨j.1, hj⟩ (f ⟨y₁.1 - 1, by omega⟩)
      else 0 else 0 := (rfl)

private def liftP2 {kbar δ : ℕ} (hkδ : kbar ≤ δ) : P2Strict kbar ↪ P2Strict δ where
  toFun kl := ⟨(Fin.castLEEmb hkδ kl.1.1, Fin.castLEEmb hkδ kl.1.2), kl.2⟩
  inj' _ _ h := Subtype.ext (Prod.ext (Fin.ext (congrArg (fun x ↦ x.1.1.1) h))
    (Fin.ext (congrArg (fun x ↦ x.1.2.1) h)))

private def liftP3 {kbar δ : ℕ} (hkδ : kbar ≤ δ) : P3Strict kbar ↪ P3Strict δ where
  toFun xyz := ⟨(Fin.castLEEmb hkδ xyz.1.1, Fin.castLEEmb hkδ xyz.1.2.1,
    Fin.castLEEmb hkδ xyz.1.2.2), xyz.2.1, xyz.2.2⟩
  inj' _ _ h := Subtype.ext (Prod.ext (Fin.ext (congrArg (fun x ↦ x.1.1.1) h))
    (Prod.ext (Fin.ext (congrArg (fun x ↦ x.1.2.1.1) h))
      (Fin.ext (congrArg (fun x ↦ x.1.2.2.1) h))))

private def liftMColIdx {kbar δ : ℕ} (hkδ : kbar ≤ δ) : MColIdx kbar ↪ MColIdx δ where
  toFun
    | Sum.inl j => Sum.inl (Fin.castLEEmb hkδ j)
    | Sum.inr (Sum.inl kl) => Sum.inr (Sum.inl (liftP2 hkδ kl))
    | Sum.inr (Sum.inr (Sum.inl kl)) => Sum.inr (Sum.inr (Sum.inl (liftP2 hkδ kl)))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl kl))) =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inl (liftP2 hkδ kl))))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr xyz))) =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (liftP3 hkδ xyz))))
  inj' a b h := by
    rcases a with j | kl | kl | kl | xyz <;> rcases b with j' | kl' | kl' | kl' | xyz' <;>
      simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · exact congrArg Sum.inl ((Fin.castLEEmb hkδ).injective h)
    · exact congrArg (fun x ↦ Sum.inr (Sum.inl x)) ((liftP2 hkδ).injective h)
    · exact congrArg (fun x ↦ Sum.inr (Sum.inr (Sum.inl x))) ((liftP2 hkδ).injective h)
    · exact congrArg (fun x ↦ Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))) ((liftP2 hkδ).injective h)
    · exact congrArg (fun x ↦ Sum.inr (Sum.inr (Sum.inr (Sum.inr x)))) ((liftP3 hkδ).injective h)

private lemma evalCarryMono_liftMColIdx {kbar δ : ℕ} (hkδ : kbar ≤ δ) (mono : MColIdx kbar)
    (v : Fin kbar → ZMod 3) :
    evalCarryMono (liftMColIdx hkδ mono)
        (fun j : Fin δ ↦ if hj : j.1 < kbar then v ⟨j.1, hj⟩ else 0) =
      evalCarryMono mono v := by
  rcases mono with j | kl | kl | kl | xyz <;> simp [liftMColIdx, liftP2, liftP3, Fin.is_lt]

private lemma evalCarryMono_not_mem_range_liftMColIdx {kbar δ : ℕ} (hkδ : kbar ≤ δ)
    {mono : MColIdx δ} (hnot : mono ∉ Set.range (liftMColIdx hkδ)) (v : Fin kbar → ZMod 3) :
    evalCarryMono mono (fun j : Fin δ ↦ if hj : j.1 < kbar then v ⟨j.1, hj⟩ else 0) = 0 := by
  rcases mono with j | ⟨⟨k, l⟩, hkl⟩ | ⟨⟨k, l⟩, hkl⟩ | ⟨⟨k, l⟩, hkl⟩ | ⟨⟨x, y, z⟩, hxy, hyz⟩
  · have : ¬ j.1 < kbar := fun hk ↦ hnot ⟨Sum.inl ⟨j.1, hk⟩, congrArg Sum.inl (Fin.ext rfl)⟩
    simp [this]
  · by_cases hk : k.1 < kbar <;> by_cases hl : l.1 < kbar
    · exact absurd ⟨Sum.inr (Sum.inl ⟨(⟨k.1, hk⟩, ⟨l.1, hl⟩), hkl⟩), rfl⟩ hnot
    all_goals simp [hk, hl]
  · by_cases hk : k.1 < kbar <;> by_cases hl : l.1 < kbar
    · exact absurd ⟨Sum.inr (Sum.inr (Sum.inl ⟨(⟨k.1, hk⟩, ⟨l.1, hl⟩), hkl⟩)), rfl⟩ hnot
    all_goals simp [hk, hl]
  · by_cases hk : k.1 < kbar <;> by_cases hl : l.1 < kbar
    · exact absurd ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(⟨k.1, hk⟩, ⟨l.1, hl⟩), hkl⟩))), rfl⟩
        hnot
    all_goals simp [hk, hl]
  · by_cases hx : x.1 < kbar <;> by_cases hy : y.1 < kbar <;> by_cases hz : z.1 < kbar
    · exact absurd ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr
        ⟨(⟨x.1, hx⟩, ⟨y.1, hy⟩, ⟨z.1, hz⟩), hxy, hyz⟩))), rfl⟩ hnot
    all_goals simp [hx, hy, hz]

private lemma functional_vanish_matM_ne_colC01 {kbar : ℕ} (hk2 : 2 ≤ kbar) :
    let i0 : Fin kbar := ⟨0, by omega⟩; let i1 : Fin kbar := ⟨1, hk2⟩
    let kl0 : P2Strict kbar := ⟨(i0, i1), Nat.zero_lt_one⟩
    let cast3 := ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)
    (evalCarryMono (Sum.inr (Sum.inr (Sum.inl kl0))) (fun _ ↦ (2 : ZMod 3)) -
      evalCarryMono (Sum.inr (Sum.inl kl0)) (fun _ ↦ (2 : ZMod 3)) = 1) ∧
    ∀ col : MColIdx kbar, col ≠ Sum.inr (Sum.inr (Sum.inl kl0)) →
      evalCarryMono (Sum.inr (Sum.inr (Sum.inl kl0))) (fun j ↦ cast3 (matM kbar j col)) -
        evalCarryMono (Sum.inr (Sum.inl kl0)) (fun j ↦ cast3 (matM kbar j col)) = 0 := by
  intro i0 i1 kl0 cast3; refine ⟨?_, fun col hcol ↦ ?_⟩
  · simp only [evalCarryMono_inr_inr_inl, evalCarryMono_inr_inl]; decide
  dsimp only [kl0]; simp only [evalCarryMono_inr_inr_inl, evalCarryMono_inr_inl]
  have hne01 : i0 ≠ i1 := Fin.ne_of_lt Nat.zero_lt_one
  have hzero1 : ∀ (a b : ZMod 3), (a = 0 ∨ a = 1) → a ^ 2 * b - a * b = 0 := by
    rintro a b (rfl | rfl) <;> simp
  rcases col with j | kl | kl | kl | xyz
  · simp only [matM_apply_inl, matAbar_apply]; split_ifs with h0 h1
    · exact absurd (h0.trans h1.symm) hne01
    all_goals simp
  · refine hzero1 _ _ ?_; simp only [matM_apply_inr_inl, matBbar_apply]
    split_ifs with h0 h1
    · exact absurd (h0.symm.trans h1) (Fin.ne_of_lt kl.2)
    all_goals simp
  · have hkl : kl ≠ kl0 := fun h ↦ hcol (congrArg (fun x ↦ Sum.inr (Sum.inr (Sum.inl x))) h)
    have hor : (i0 ≠ kl.1.1 ∧ i0 ≠ kl.1.2) ∨ (i1 ≠ kl.1.1 ∧ i1 ≠ kl.1.2) := by
      by_contra hnot; push Not at hnot
      have hk : kl.1.1 = i0 := by
        by_cases ha : i0 = kl.1.1; · exact ha.symm
        · exact False.elim
            (Nat.not_lt_zero _ (lt_of_lt_of_eq kl.2 (congrArg Fin.val (hnot.1 ha).symm)))
      have hl : kl.1.2 = i1 := by
        by_cases ha : i1 = kl.1.1
        · exact absurd (hk.symm.trans ha.symm) hne01
        · exact (hnot.2 ha).symm
      exact hkl (Subtype.ext (Prod.ext hk hl))
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  · refine hzero1 _ _ ?_
    have h02 : i0 ≠ kl.1.2 := fun h ↦
      Nat.not_lt_zero _ (lt_of_lt_of_eq kl.2 (congrArg Fin.val h.symm))
    simp only [matM_apply_inr_inr_inr_inl, matDbar_apply, h02, ↓reduceIte, add_zero]
    split_ifs <;> simp
  · refine hzero1 _ _ ?_
    have h02 : i0 ≠ xyz.1.2.1 := fun h ↦
      Nat.not_lt_zero _ (lt_of_lt_of_eq xyz.2.1 (congrArg Fin.val h.symm))
    have h03 : i0 ≠ xyz.1.2.2 := fun h ↦
      Nat.not_lt_zero _ (lt_of_lt_of_eq (xyz.2.1.trans xyz.2.2) (congrArg Fin.val h.symm))
    simp only [matM_apply_inr_inr_inr_inr, matEbar_apply, h02, h03, ↓reduceIte, add_zero]
    split_ifs <;> simp

private lemma linearIndependent_evalCarryMono_th16 {kbar : ℕ} (hk2 : 2 ≤ kbar) :
    let kl0 : P2Strict kbar := ⟨(⟨0, by omega⟩, ⟨1, hk2⟩), Nat.zero_lt_one⟩
    let cols := Option {col : MColIdx kbar // col ≠ Sum.inr (Sum.inr (Sum.inl kl0))}
    LinearIndependent (ZMod 3) (fun c : cols ↦ fun mono : MColIdx kbar ↦
      match c with
      | none => evalCarryMono mono (fun _ ↦ (2 : ZMod 3))
      | some col => evalCarryMono mono
          (fun j ↦ ZMod.castHom (by decide) (ZMod 3) (matM kbar j col.1))) := by
  classical
  intro kl0 cols; obtain ⟨hone, hvan⟩ := functional_vanish_matM_ne_colC01 hk2
  let P : cols → MColIdx kbar → ZMod 3 := fun c mono ↦ match c with
    | none => evalCarryMono mono (fun _ ↦ (2 : ZMod 3))
    | some col => evalCarryMono mono
        (fun j ↦ ZMod.castHom (by decide) (ZMod 3) (matM kbar j col.1))
  let Sub := {col : MColIdx kbar // col ≠ Sum.inr (Sum.inr (Sum.inl kl0))}
  have hvan' (col : Sub) : P (some col) (Sum.inr (Sum.inr (Sum.inl kl0))) -
      P (some col) (Sum.inr (Sum.inl kl0)) = 0 := hvan col.1 col.2
  rw [Fintype.linearIndependent_iff]; intro lam hsum
  have hsum' : ∑ c : cols, lam c • P c = 0 := hsum
  have hc0 : lam none = 0 := by
    have hdiff := congrArg (fun f : MColIdx kbar → ZMod 3 ↦
      f (Sum.inr (Sum.inr (Sum.inl kl0))) - f (Sum.inr (Sum.inl kl0))) hsum'
    have hval : (∑ c : cols, lam c • P c) (Sum.inr (Sum.inr (Sum.inl kl0))) -
        (∑ c : cols, lam c • P c) (Sum.inr (Sum.inl kl0)) = lam none := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        ← Finset.sum_sub_distrib, ← mul_sub]
      rw [Fintype.sum_option, Finset.sum_eq_zero (fun col _ ↦ by rw [hvan' col, mul_zero]),
        add_zero]
      change lam none * (evalCarryMono (Sum.inr (Sum.inr (Sum.inl kl0))) (fun _ ↦ (2 : ZMod 3)) -
        evalCarryMono (Sum.inr (Sum.inl kl0)) (fun _ ↦ (2 : ZMod 3))) = lam none
      rw [hone, mul_one]
    simp only [Pi.zero_apply, sub_zero] at hdiff; exact hval.symm.trans hdiff
  have hsum_some : ∑ col : Sub, lam (some col) • P (some col) = 0 := by
    rw [Fintype.sum_option, hc0, zero_smul, zero_add] at hsum'; exact hsum'
  have hli_sub := (linearIndependent_evalCarryMono_matM kbar).comp
    (Subtype.val : Sub → MColIdx kbar) Subtype.val_injective
  have hsome := (Fintype.linearIndependent_iff.mp hli_sub) (fun col ↦ lam (some col)) hsum_some
  rintro (_ | col)
  · exact hc0
  · exact hsome col

/-- **Theorem 16 (`\label{th:16}`, kernel dimension of `th16Mat` code)**: for
$\overline{k} \le \delta$, $1 \le \overline{r} \le \beta - (\gamma - \kappa) - \delta$, and any
column selection `f : Fin (rbar - 1) ↪ MColIdx kbar`, the standard-form code with `th16Mat` has
$\ker(\Phi(\mathcal{C})) = \gamma + 2\delta - \overline{k}$. -/
theorem standardCode_th16_codeKernelDim_eq {α β γ δ κ kbar rbar : ℕ}
    (hkδ : kbar ≤ δ) (hκα : κ ≤ α) (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ)
    (hr1 : 1 ≤ rbar) (hrbar : rbar ≤ β - (γ - κ) - δ)
    (f : Fin (rbar - 1) ↪ MColIdx kbar) :
    codeKernelDim (zpZp2LinearCode (standardCode (p := 3) hκα hκγ hβ 0 0 0 0
      (th16Mat δ kbar rbar (β - (γ - κ) - δ) f) 0)) = γ + 2 * δ - kbar := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact standardCode_rem15_codeKernelDim_eq (p := 3) (by decide) hkδ hκα hκγ hβ
    (lt_of_lt_of_le hr1 hrbar) 0 0 (th16Mat δ kbar rbar (β - (γ - κ) - δ) f)
    (fun j hj ↦ by simp [th16Mat_apply, hj, show 0 < rbar from hr1])
    (fun j _ hj ↦ by simp [th16Mat_apply, Nat.not_lt_of_ge hj])

/-- **Theorem 16 (`\label{th:16}`, exact rank of `th16Mat` code)**: when $1 \le \overline{k} \le
\delta$, $1 \le \overline{r} \le \beta - (\gamma - \kappa) - \delta$, $\overline{k} = 1 \implies
\overline{r} = 1$, and `f` avoids $\overline{C}'_1 = \mathrm{colC}(0, 1)$ when $2 \le
\overline{k}$, the standard-form code with `th16Mat` has $\mathrm{rank}(\Phi(\mathcal{C})) =
\gamma + 2\delta + \overline{r}$. -/
theorem standardCode_th16_codeRank_eq {α β γ δ κ kbar rbar : ℕ}
    (hk1 : 1 ≤ kbar) (hkδ : kbar ≤ δ) (hκα : κ ≤ α) (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ)
    (hr1 : 1 ≤ rbar) (hrbar : rbar ≤ β - (γ - κ) - δ)
    (f : Fin (rbar - 1) ↪ MColIdx kbar)
    (hk1r : kbar = 1 → rbar = 1)
    (hf : ∀ (hk2 : 2 ≤ kbar) (t : Fin (rbar - 1)),
      f t ≠ Sum.inr (Sum.inr (Sum.inl ⟨(⟨0, by omega⟩, ⟨1, hk2⟩), Nat.zero_lt_one⟩))) :
    codeRank (zpZp2LinearCode (standardCode (p := 3) hκα hκγ hβ 0 0 0 0
      (th16Mat δ kbar rbar (β - (γ - κ) - δ) f) 0)) = γ + 2 * δ + rbar := by
  let s : ℕ := β - (γ - κ) - δ; let S := th16Mat δ kbar rbar s f
  rw [standardCode_zero_codeRank_eq hκα hκγ hβ S]; congr 1
  let cast3 : ZMod 9 →+* ZMod 3 := ZMod.castHom (by decide) (ZMod 3)
  let padZero : (Fin rbar → ZMod 3) →ₗ[ZMod 3] (Fin s → ZMod 3) :=
    { toFun := fun g y₁ ↦ if h : y₁.1 < rbar then g ⟨y₁.1, h⟩ else 0
      map_add' := fun _ _ ↦ funext fun y₁ ↦ by by_cases h : y₁.1 < rbar <;> simp [h]
      map_smul' := fun _ _ ↦ funext fun y₁ ↦ by by_cases h : y₁.1 < rbar <;> simp [h] }
  have hpad_inj : Function.Injective padZero := fun _ _ hg ↦ funext fun t ↦ by
    simpa [padZero, t.2] using congrFun hg ⟨t.1, lt_of_lt_of_le t.2 hrbar⟩
  have heval_zero : ∀ mono : MColIdx δ, evalCarryMono mono 0 = 0 := by
    rintro (j | kl | kl | kl | xyz) <;> simp
  let vCol : Fin rbar → Fin kbar → ZMod 3 := fun t j ↦
    if ht0 : t.1 = 0 then 2 else cast3 (matM kbar j (f ⟨t.1 - 1, by omega⟩))
  have hS_cast (t : Fin rbar) (j : Fin δ) :
      cast3 (S j ⟨t.1, lt_of_lt_of_le t.2 hrbar⟩) =
        if hj : j.1 < kbar then vCol t ⟨j.1, hj⟩ else 0 := by
    dsimp only [S, th16Mat, Matrix.of_apply, vCol]
    by_cases hj : j.1 < kbar
    · by_cases ht0 : t.1 = 0
      · have h0r : 0 < rbar := lt_of_eq_of_lt ht0.symm t.2
        dsimp only [cast3]; simp only [hj, h0r, ht0, ↓reduceDIte]; decide
      · simp [hj, t.2, ht0]
    · simp [hj]
  have hrange_pad : (fun mono : MColIdx δ ↦ fun y₁ : Fin s ↦
        evalCarryMono mono (fun j ↦ cast3 (S j y₁))) =
      padZero ∘ fun mono t ↦
        evalCarryMono mono (fun j : Fin δ ↦ if hj : j.1 < kbar then vCol t ⟨j.1, hj⟩ else 0) := by
    ext mono y₁; dsimp only [Function.comp_apply, padZero, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hy : y₁.1 < rbar
    · simp only [hy, ↓reduceDIte]; congr 1; funext j; exact hS_cast ⟨y₁.1, hy⟩ j
    · simp only [hy, ↓reduceDIte]; rw [← heval_zero mono]; congr 1; funext j
      simp [S, th16Mat_apply, hy]
  rw [hrange_pad, Set.range_comp, ← Submodule.map_span,
    ← (Submodule.equivMapOfInjective padZero hpad_inj _).finrank_eq]
  have hspan_eq : Submodule.span (ZMod 3) (Set.range (fun mono : MColIdx δ ↦ fun t : Fin rbar ↦
        evalCarryMono mono (fun j : Fin δ ↦ if hj : j.1 < kbar then vCol t ⟨j.1, hj⟩ else 0))) =
      Submodule.span (ZMod 3) (Set.range (fun mono' : MColIdx kbar ↦ fun t : Fin rbar ↦
        evalCarryMono mono' (vCol t))) := by
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨mono, rfl⟩
    · by_cases hmem : mono ∈ Set.range (liftMColIdx hkδ)
      · obtain ⟨mono', rfl⟩ := hmem; dsimp only
        rw [funext fun t ↦ evalCarryMono_liftMColIdx hkδ mono' (vCol t)]
        exact Submodule.subset_span ⟨mono', rfl⟩
      · dsimp only
        rw [funext fun t ↦ evalCarryMono_not_mem_range_liftMColIdx hkδ hmem (vCol t)]
        exact Submodule.zero_mem _
    · dsimp only
      rw [funext fun t ↦ (evalCarryMono_liftMColIdx hkδ mono (vCol t)).symm]
      exact Submodule.subset_span ⟨liftMColIdx hkδ mono, rfl⟩
  rw [hspan_eq]; rcases eq_or_lt_of_le hk1 with hkeq | hk2
  · have hr1' := hk1r hkeq.symm; subst hkeq; subst hr1'
    let g1 : Fin 1 ↪ MColIdx 1 := ⟨fun _ ↦ Sum.inl 0, fun a b _ ↦ Subsingleton.elim a b⟩
    rw [show (fun mono' : MColIdx 1 ↦ fun t : Fin 1 ↦ evalCarryMono mono' (vCol t)) =
        fun mono' t ↦ evalCarryMono mono' (fun j ↦ cast3 (matM 1 j (g1 t))) by
      ext mono' t; congr 1; ext j; fin_cases t; fin_cases j
      change (2 : ZMod 3) = cast3 (matM 1 0 (Sum.inl 0))
      rw [matM_apply_inl, matAbar_apply]; simp only [↓reduceIte]; decide]
    exact finrank_span_eval_of_linearIndependent
      (fun mono col ↦ evalCarryMono mono (fun j ↦ cast3 (matM 1 j col)))
      (linearIndependent_evalCarryMono_matM 1) g1
  · let kl0 : P2Strict kbar := ⟨(⟨0, by omega⟩, ⟨1, hk2⟩), Nat.zero_lt_one⟩
    let cols := Option {col : MColIdx kbar // col ≠ Sum.inr (Sum.inr (Sum.inl kl0))}
    let P : MColIdx kbar → cols → ZMod 3 := fun mono c ↦ match c with
      | none => evalCarryMono mono (fun _ ↦ (2 : ZMod 3))
      | some col => evalCarryMono mono (fun j ↦ cast3 (matM kbar j col.1))
    let g : Fin rbar ↪ cols :=
      { toFun := fun t ↦ if ht : t.1 = 0 then none
          else some ⟨f ⟨t.1 - 1, by omega⟩, hf hk2 ⟨t.1 - 1, by omega⟩⟩
        inj' := fun a b hab ↦ by
          by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
          · exact Fin.ext (ha.trans hb.symm)
          · simp [ha, hb] at hab
          · simp [ha, hb] at hab
          · simp only [ha, hb, ↓reduceDIte] at hab
            have := congrArg Fin.val (f.injective (Subtype.mk.inj (Option.some.inj hab)))
            exact Fin.ext (by dsimp only at this; omega) }
    rw [show (fun mono' : MColIdx kbar ↦ fun t : Fin rbar ↦ evalCarryMono mono' (vCol t)) =
        fun mono' t ↦ P mono' (g t) by
      ext mono' t; dsimp only [P, g, vCol]; by_cases ht : t.1 = 0 <;> simp [ht]]
    exact finrank_span_eval_of_linearIndependent P (linearIndependent_evalCarryMono_th16 hk2) g

/-- **Theorem 16**: under parameter condition `(1)`, there exists a
$\mathbb{Z}_3\mathbb{Z}_9$-additive code of type $(\alpha, \beta; \gamma, \delta; \kappa)$
with $\ker(\Phi(\mathcal{C})) = \gamma + 2\delta - \overline{k}$ and
$\mathrm{rank}(\Phi(\mathcal{C})) = \gamma + 2\delta + \overline{r}$ if and only if
$\overline{k} = \overline{r} = 0$, or $1 \le \overline{k} \le \delta$ and
$1 \le \overline{r} \le \min\bigl(\beta - (\gamma - \kappa) - \delta,\;
\binom{\overline{k}}{2} + \binom{\overline{k}+2}{3}\bigr)$. -/
theorem exists_codeRank_and_codeKernelDim_eq_iff {α β γ δ κ kbar rbar : ℕ}
    (hcond : SatisfiesTypeCond α β γ δ κ) :
    (∃ C : ZpZp2AdditiveCode 3 α β, IsType C γ δ κ ∧
      codeKernelDim (zpZp2LinearCode C) = γ + 2 * δ - kbar ∧
      codeRank (zpZp2LinearCode C) = γ + 2 * δ + rbar) ↔
      (kbar = 0 ∧ rbar = 0) ∨
        (1 ≤ kbar ∧ kbar ≤ δ ∧ 1 ≤ rbar ∧
          rbar ≤ min (β - (γ - κ) - δ)
            (Nat.choose kbar 2 + Nat.choose (kbar + 2) 3)) := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [satisfiesTypeCond_iff] at hcond; obtain ⟨_, hγδ, hβ, hmin⟩ := hcond
  have hκα : κ ≤ α := le_trans hmin (min_le_left α γ)
  have hκγ : κ ≤ γ := le_trans hmin (min_le_right α γ)
  constructor
  · rintro ⟨C, hC, hker, hrank⟩
    obtain ⟨hklo, _⟩ := hC.codeKernelDim_bounds; have hkδ : kbar ≤ δ := by omega
    by_cases hk0 : kbar = 0
    · subst hk0; have := hC.codeRank_eq_of_codeKernelDim_eq (by simpa using hker)
      exact Or.inl ⟨rfl, by omega⟩
    · have hk1 : 1 ≤ kbar := Nat.pos_of_ne_zero hk0
      have := hC.codeRank_sub_bounds_of_codeKernelDim_eq hk1 hkδ hker
      have := hC.codeRank_le_beta_add_delta_add_kappa
      exact Or.inr ⟨hk1, hkδ, by omega, le_min (by omega) (by omega)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hk1, hkδ, hr1, hrle⟩)
    · have hker0 : codeKernelDim (zpZp2LinearCode
          (standardCode (p := 3) hκα hκγ hβ 0 0 0 0 0 0)) = γ + 2 * δ := by
        simpa using standardCode_zero_S_codeKernelDim_eq hκα hκγ hβ 0 0
      exact ⟨_, standardCode_isType (p := 3) hκα hκγ hβ 0 0 0 0 0 0, hker0,
        (standardCode_isType (p := 3) hκα hκγ hβ 0 0 0 0 0 0).codeRank_eq_of_codeKernelDim_eq
          hker0⟩
    · rw [le_min_iff] at hrle; obtain ⟨hr_s, hr_bin⟩ := hrle
      by_cases hk1_eq : kbar = 1
      · have hr1_eq : rbar = 1 := by
          have : Nat.choose 1 2 + Nat.choose (1 + 2) 3 = 1 := by decide
          rw [hk1_eq, this] at hr_bin; omega
        let f : Fin (rbar - 1) ↪ MColIdx kbar :=
          ⟨fun t ↦ Fin.elim0 (Fin.cast (by omega : rbar - 1 = 0) t),
            fun a _ _ ↦ Fin.elim0 (Fin.cast (by omega : rbar - 1 = 0) a)⟩
        exact ⟨_, standardCode_isType (p := 3) hκα hκγ hβ 0 0 0 0 _ 0,
          standardCode_th16_codeKernelDim_eq hkδ hκα hκγ hβ hr1 hr_s f,
          standardCode_th16_codeRank_eq hk1 hkδ hκα hκγ hβ hr1 hr_s f
            (fun _ ↦ hr1_eq) (fun hk2 _ ↦ absurd hk2 (by omega))⟩
      · have hk2 : 2 ≤ kbar := by omega
        let c0 : MColIdx kbar := Sum.inr (Sum.inr (Sum.inl ⟨(⟨0, by omega⟩, ⟨1, hk2⟩),
          Nat.zero_lt_one⟩))
        let SubCols := {col : MColIdx kbar // col ≠ c0}
        have hsub_card : Fintype.card SubCols =
            Nat.choose kbar 2 + Nat.choose (kbar + 2) 3 - 1 := by
          have hc := Fintype.card_subtype_compl (fun col : MColIdx kbar ↦ col = c0)
          have h1 : Fintype.card {col : MColIdx kbar // col = c0} = 1 := by
            rw [Fintype.card_eq_one_iff]; exact ⟨⟨c0, rfl⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩
          change Fintype.card {col : MColIdx kbar // ¬ col = c0} = _ at hc
          rwa [h1, card_mColIdx_eq, choose_pairs_triples_eq] at hc
        let emb : Fin (rbar - 1) ↪ SubCols := (Fin.castLEEmb (by rw [hsub_card]; omega)).trans
          (Fintype.equivFinOfCardEq rfl).symm.toEmbedding
        let f : Fin (rbar - 1) ↪ MColIdx kbar := emb.trans (Function.Embedding.subtype _)
        refine ⟨_, standardCode_isType (p := 3) hκα hκγ hβ 0 0 0 0 _ 0,
          standardCode_th16_codeKernelDim_eq hkδ hκα hκγ hβ hr1 hr_s f,
          standardCode_th16_codeRank_eq hk1 hkδ hκα hκγ hβ hr1 hr_s f
            (fun h ↦ absurd h hk1_eq) (fun _ t heq ↦ (emb t).2 ?_)⟩
        exact heq.trans (congrArg (fun x ↦ Sum.inr (Sum.inr (Sum.inl x)))
          (Subtype.ext (Prod.ext rfl rfl)))

end TheoremSixteen

/-! ### 4. Example `(α, β; 2, 6; 1)` and Table 1 -/

section TableOneExample

/-- Rank–kernel spectrum for type $(\alpha, \beta; 2, 6; 1)$ ($1 \le \alpha$, $7 \le \beta$). -/
theorem tab1_rank_kernel_iff {α β rbar kbar : ℕ} (hα : 1 ≤ α) (hβ : 7 ≤ β) :
    (∃ C : ZpZp2AdditiveCode 3 α β, IsType C 2 6 1 ∧
      codeKernelDim (zpZp2LinearCode C) = 14 - kbar ∧
      codeRank (zpZp2LinearCode C) = 14 + rbar) ↔
      (kbar = 0 ∧ rbar = 0) ∨
        (1 ≤ kbar ∧ kbar ≤ 6 ∧ 1 ≤ rbar ∧
          rbar ≤ min (β - 7) (Nat.choose kbar 2 + Nat.choose (kbar + 2) 3)) := by
  have hcond : SatisfiesTypeCond α β 2 6 1 := by rw [satisfiesTypeCond_iff]; omega
  simpa [show (2 : ℕ) + 2 * 6 = 14 from rfl, show (2 - 1 : ℕ) = 1 from rfl,
    Nat.sub_sub] using exists_codeRank_and_codeKernelDim_eq_iff hcond

/-- Exact entries of **Table 1** for type $(\alpha, 14; 2, 6; 1)$:
$k = 14 \implies r = 14$, $k = 13 \implies r = 15$, $k = 12 \implies 15 \le r \le 19$, and
$8 \le k \le 11 \implies 15 \le r \le 21$. -/
theorem tab1_table_entries {α r k : ℕ} (hα : 1 ≤ α) :
    (∃ C : ZpZp2AdditiveCode 3 α 14, IsType C 2 6 1 ∧
      codeKernelDim (zpZp2LinearCode C) = k ∧ codeRank (zpZp2LinearCode C) = r) ↔
      (k = 14 ∧ r = 14) ∨ (k = 13 ∧ r = 15) ∨ (k = 12 ∧ 15 ≤ r ∧ r ≤ 19) ∨
      (8 ≤ k ∧ k ≤ 11 ∧ 15 ≤ r ∧ r ≤ 21) := by
  constructor
  · rintro ⟨C, hC, rfl, rfl⟩
    obtain ⟨hk_lo, hk_hi⟩ := hC.codeKernelDim_bounds; have hr_ge := hC.codeRank_ge
    let kbar := 14 - codeKernelDim (zpZp2LinearCode C)
    let rbar := codeRank (zpZp2LinearCode C) - 14
    have hker : codeKernelDim (zpZp2LinearCode C) = 14 - kbar := by omega
    have hrank : codeRank (zpZp2LinearCode C) = 14 + rbar := by omega
    rcases (tab1_rank_kernel_iff hα (by decide : 7 ≤ 14) (kbar := kbar) (rbar := rbar)).mp
        ⟨C, hC, hker, hrank⟩ with ⟨hk0, hr0⟩ | ⟨hk1, hk6, hr1, hrle⟩
    · left; omega
    · rw [le_min_iff] at hrle; interval_cases kbar
      · simp at hrle; right; left; omega
      · simp at hrle; right; right; left; omega
      all_goals right; right; right; omega
  · intro hcases
    let kbar := 14 - k; let rbar := r - 14
    have hpair : (kbar = 0 ∧ rbar = 0) ∨ (1 ≤ kbar ∧ kbar ≤ 6 ∧ 1 ≤ rbar ∧
        rbar ≤ min (14 - 7) (Nat.choose kbar 2 + Nat.choose (kbar + 2) 3)) := by
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hrlo, hrhi⟩ | ⟨hklo, hkhi, hrlo, hrhi⟩
      · left; exact ⟨rfl, rfl⟩
      · right; decide
      · right; refine ⟨by decide, by decide, by omega, le_min (by omega) ?_⟩
        rw [show kbar = 2 from rfl]; simp; omega
      · right; refine ⟨by omega, by omega, by omega, le_min (by omega) ?_⟩
        have : 3 ≤ kbar ∧ kbar ≤ 6 := by omega
        have : 7 ≤ Nat.choose kbar 2 + Nat.choose (kbar + 2) 3 := by
          rcases this with ⟨_, _⟩; interval_cases kbar <;> decide
        omega
    obtain ⟨C, hC, hker, hrank⟩ := (tab1_rank_kernel_iff hα (by decide : 7 ≤ 14)).mpr hpair
    exact ⟨C, hC, by omega, by omega⟩

/-- Explicit matrix $S_{15,10}$ for $(\alpha, 14; 2, 6; 1)$ ($\overline{k} = 4, k = 10$). -/
def tab1S15_10 : Matrix (Fin 6) (Fin 7) (ZMod 9) := Matrix.of fun i j ↦ match i.1, j.1 with
  | 0, 0 | 1, 0 | 2, 0 | 3, 0 => 2 | _, _ => 0

theorem tab1S15_10_def : tab1S15_10 = Matrix.of fun i j ↦ match i.1, j.1 with
  | 0, 0 | 1, 0 | 2, 0 | 3, 0 => 2 | _, _ => 0 := (rfl)

/-- Explicit matrix $S_{16,10}$ for $(\alpha, 14; 2, 6; 1)$ ($\overline{k} = 4, k = 10$). -/
def tab1S16_10 : Matrix (Fin 6) (Fin 7) (ZMod 9) := Matrix.of fun i j ↦ match i.1, j.1 with
  | 0, 0 | 0, 1 | 1, 0 | 2, 0 | 3, 0 => 2 | _, _ => 0

theorem tab1S16_10_def : tab1S16_10 = Matrix.of fun i j ↦ match i.1, j.1 with
  | 0, 0 | 0, 1 | 1, 0 | 2, 0 | 3, 0 => 2 | _, _ => 0 := (rfl)

/-- Explicit matrix $S_{17,10}$ for $(\alpha, 14; 2, 6; 1)$ ($\overline{k} = 4, k = 10$). -/
def tab1S17_10 : Matrix (Fin 6) (Fin 7) (ZMod 9) := Matrix.of fun i j ↦ match i.1, j.1 with
  | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 0 | 3, 0 => 2 | _, _ => 0

theorem tab1S17_10_def : tab1S17_10 = Matrix.of fun i j ↦ match i.1, j.1 with
  | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 0 | 3, 0 => 2 | _, _ => 0 := (rfl)

/-- Explicit matrix $S_{18,10}$ for $(\alpha, 14; 2, 6; 1)$ ($\overline{k} = 4, k = 10$). -/
def tab1S18_10 : Matrix (Fin 6) (Fin 7) (ZMod 9) := Matrix.of fun i j ↦ match i.1, j.1 with
  | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 0 | 2, 3 | 3, 0 => 2 | _, _ => 0

theorem tab1S18_10_def : tab1S18_10 = Matrix.of fun i j ↦ match i.1, j.1 with
  | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 0 | 2, 3 | 3, 0 => 2 | _, _ => 0 := (rfl)

/-- Explicit matrix $S_{19,10}$ for $(\alpha, 14; 2, 6; 1)$ ($\overline{k} = 4, k = 10$). -/
def tab1S19_10 : Matrix (Fin 6) (Fin 7) (ZMod 9) := Matrix.of fun i j ↦ match i.1, j.1 with
  | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 0 | 2, 3 | 3, 0 | 3, 4 => 2 | _, _ => 0

theorem tab1S19_10_def : tab1S19_10 = Matrix.of fun i j ↦ match i.1, j.1 with
  | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 0 | 2, 3 | 3, 0 | 3, 4 => 2 | _, _ => 0 := (rfl)

/-- Explicit matrix $S_{20,10}$ for $(\alpha, 14; 2, 6; 1)$ ($\overline{k} = 4, k = 10$). -/
def tab1S20_10 : Matrix (Fin 6) (Fin 7) (ZMod 9) := Matrix.of fun i j ↦ match i.1, j.1 with
  | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 0 | 2, 3 | 3, 0 | 3, 4 => 2
  | 0, 5 | 1, 5 => 1 | _, _ => 0

theorem tab1S20_10_def : tab1S20_10 = Matrix.of fun i j ↦ match i.1, j.1 with
  | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 0 | 2, 3 | 3, 0 | 3, 4 => 2
  | 0, 5 | 1, 5 => 1 | _, _ => 0 := (rfl)

/-- Explicit matrix $S_{21,10}$ for $(\alpha, 14; 2, 6; 1)$ ($\overline{k} = 4, k = 10$). -/
def tab1S21_10 : Matrix (Fin 6) (Fin 7) (ZMod 9) := Matrix.of fun i j ↦ match i.1, j.1 with
  | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 0 | 2, 3 | 3, 0 | 3, 4 => 2
  | 0, 5 | 0, 6 | 1, 5 | 2, 6 => 1 | _, _ => 0

theorem tab1S21_10_def : tab1S21_10 = Matrix.of fun i j ↦ match i.1, j.1 with
  | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 0 | 2, 3 | 3, 0 | 3, 4 => 2
  | 0, 5 | 0, 6 | 1, 5 | 2, 6 => 1 | _, _ => 0 := (rfl)

private def tab1ColFun (x : Fin 6) : MColIdx 4 :=
  if x.1 = 0 then Sum.inl 0 else if x.1 = 1 then Sum.inl 1 else if x.1 = 2 then Sum.inl 2
  else if x.1 = 3 then Sum.inl 3 else if x.1 = 4 then Sum.inr (Sum.inl ⟨(0, 1), by decide⟩)
  else Sum.inr (Sum.inl ⟨(0, 2), by decide⟩)

private def tab1ColEmb (rbar : ℕ) (hr : rbar - 1 ≤ 6) : Fin (rbar - 1) ↪ MColIdx 4 where
  toFun t := tab1ColFun ⟨t.1, lt_of_lt_of_le t.2 hr⟩
  inj' a b h := by
    have hinj : Function.Injective tab1ColFun := fun x y hxy ↦ by
      fin_cases x <;> fin_cases y <;> simp_all [tab1ColFun]
    simpa [Fin.ext_iff] using hinj h

private lemma fin4_val_eq_iff (i : Fin 6) (hi : i.1 < 4) :
    ((⟨i.1, hi⟩ : Fin 4) = 0 ↔ i.1 = 0) ∧ ((⟨i.1, hi⟩ : Fin 4) = 1 ↔ i.1 = 1) ∧
    ((⟨i.1, hi⟩ : Fin 4) = 2 ↔ i.1 = 2) ∧ ((⟨i.1, hi⟩ : Fin 4) = 3 ↔ i.1 = 3) := by
  revert hi; fin_cases i <;> decide

private lemma th16Mat_tab1_apply (rbar : ℕ) (hr : rbar - 1 ≤ 6) (i : Fin 6) (j : Fin 7) :
    th16Mat 6 4 rbar 7 (tab1ColEmb rbar hr) i j =
      if i.1 < 4 ∧ j.1 < rbar then match j.1 with
        | 0 => 2 | 1 => if i.1 = 0 then 2 else 0 | 2 => if i.1 = 1 then 2 else 0
        | 3 => if i.1 = 2 then 2 else 0 | 4 => if i.1 = 3 then 2 else 0
        | 5 => (if i.1 = 0 then 1 else 0) + (if i.1 = 1 then 1 else 0)
        | _ => (if i.1 = 0 then 1 else 0) + (if i.1 = 2 then 1 else 0)
      else 0 := by
  by_cases hi : i.1 < 4 <;> by_cases hrj : j.1 < rbar
  · fin_cases j
    · simp [th16Mat_apply, hi, hrj]
    all_goals simp [th16Mat_apply, hi, hrj, tab1ColEmb, tab1ColFun, fin4_val_eq_iff i hi]
  · simp [th16Mat_apply, hi, hrj]
  all_goals simp [th16Mat_apply, hi]

private theorem tab1_mat_realize {α : ℕ} (hα : 1 ≤ α) (rbar : ℕ) (hr1 : 1 ≤ rbar)
    (hr7 : rbar ≤ 7) (S : Matrix (Fin 6) (Fin 7) (ZMod 9))
    (hS : S = th16Mat 6 4 rbar 7 (tab1ColEmb rbar (by omega))) :
    let C := standardCode (p := 3) (α := α) (β := 14) (γ := 2) (δ := 6) (κ := 1)
      hα (by decide) (by decide) 0 0 0 0 S 0
    IsType C 2 6 1 ∧ codeKernelDim (zpZp2LinearCode C) = 10 ∧
      codeRank (zpZp2LinearCode C) = 14 + rbar := by
  subst hS
  refine ⟨standardCode_isType (p := 3) hα (by decide) (by decide) 0 0 0 0 _ 0, ?_, ?_⟩
  · simpa using standardCode_th16_codeKernelDim_eq (α := α) (β := 14) (γ := 2) (δ := 6) (κ := 1)
      (by decide) hα (by decide) (by decide) hr1 hr7 (tab1ColEmb rbar (by omega))
  · refine standardCode_th16_codeRank_eq (α := α) (β := 14) (γ := 2) (δ := 6) (κ := 1)
      (by decide) (by decide) hα (by decide) (by decide) hr1 hr7 (tab1ColEmb rbar (by omega))
      (fun h ↦ absurd h (by decide)) (fun _ t heq ↦ ?_)
    have : ∀ x : Fin 6, tab1ColFun x ≠ Sum.inr (Sum.inr (Sum.inl
        ⟨(⟨0, by omega⟩, ⟨1, by decide⟩), Nat.zero_lt_one⟩)) := fun x h ↦ by
      fin_cases x <;> simp [tab1ColFun] at h
    exact this _ heq

/-- Verification of the seven explicit matrices $S_{15,10}$–$S_{21,10}$ ($\overline{k} = 4$,
$k = 10$) for type $(\alpha, 14; 2, 6; 1)$. -/
theorem tab1_explicit_matrices {α : ℕ} (hα : 1 ≤ α) :
    let codeOf (S : Matrix (Fin 6) (Fin 7) (ZMod 9)) :=
      standardCode (p := 3) (α := α) (β := 14) (γ := 2) (δ := 6) (κ := 1)
        hα (by decide) (by decide) 0 0 0 0 S 0
    (IsType (codeOf tab1S15_10) 2 6 1 ∧ codeKernelDim (zpZp2LinearCode (codeOf tab1S15_10)) = 10 ∧
      codeRank (zpZp2LinearCode (codeOf tab1S15_10)) = 15) ∧
    (IsType (codeOf tab1S16_10) 2 6 1 ∧ codeKernelDim (zpZp2LinearCode (codeOf tab1S16_10)) = 10 ∧
      codeRank (zpZp2LinearCode (codeOf tab1S16_10)) = 16) ∧
    (IsType (codeOf tab1S17_10) 2 6 1 ∧ codeKernelDim (zpZp2LinearCode (codeOf tab1S17_10)) = 10 ∧
      codeRank (zpZp2LinearCode (codeOf tab1S17_10)) = 17) ∧
    (IsType (codeOf tab1S18_10) 2 6 1 ∧ codeKernelDim (zpZp2LinearCode (codeOf tab1S18_10)) = 10 ∧
      codeRank (zpZp2LinearCode (codeOf tab1S18_10)) = 18) ∧
    (IsType (codeOf tab1S19_10) 2 6 1 ∧ codeKernelDim (zpZp2LinearCode (codeOf tab1S19_10)) = 10 ∧
      codeRank (zpZp2LinearCode (codeOf tab1S19_10)) = 19) ∧
    (IsType (codeOf tab1S20_10) 2 6 1 ∧ codeKernelDim (zpZp2LinearCode (codeOf tab1S20_10)) = 10 ∧
      codeRank (zpZp2LinearCode (codeOf tab1S20_10)) = 20) ∧
    (IsType (codeOf tab1S21_10) 2 6 1 ∧ codeKernelDim (zpZp2LinearCode (codeOf tab1S21_10)) = 10 ∧
      codeRank (zpZp2LinearCode (codeOf tab1S21_10)) = 21) := by
  refine ⟨tab1_mat_realize hα 1 (by decide) (by decide) _ ?_,
    tab1_mat_realize hα 2 (by decide) (by decide) _ ?_,
    tab1_mat_realize hα 3 (by decide) (by decide) _ ?_,
    tab1_mat_realize hα 4 (by decide) (by decide) _ ?_,
    tab1_mat_realize hα 5 (by decide) (by decide) _ ?_,
    tab1_mat_realize hα 6 (by decide) (by decide) _ ?_,
    tab1_mat_realize hα 7 (by decide) (by decide) _ ?_⟩ <;>
    · ext i j; rw [th16Mat_tab1_apply]
      simp only [tab1S15_10, tab1S16_10, tab1S17_10, tab1S18_10, tab1S19_10, tab1S20_10,
        tab1S21_10, Matrix.of_apply]
      revert i j; decide

end TableOneExample

end Papers.arxiv_2205_13981
