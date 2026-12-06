module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-Jing Ma, Feng Wang, Xian-Yuan Wu,
   Kai-Yuan Cai, "Minimal Joint Entropy and Order-Preserving Couplings", arXiv:2206.03676 (v1),
   https://arxiv.org/abs/2206.03676. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03676.StrassenAndMeet
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Convex.Majorization

/-!
# Cicalese–Gargano–Vaccaro Upper Bound via the Meet Distribution

Formalization of Remark 1.2 and the upper bounds in Eq. `(1.7)` of
Ya-Jing Ma, Feng Wang, Xian-Yuan Wu, and Kai-Yuan Cai,
*Minimal Joint Entropy and Order-Preserving Couplings* (`arXiv:2206.03676v1`):
$$H(\mathbf{p} \wedge \mathbf{q}) \le \inf_{P \in \mathcal{C}_e(\mathbf{p}, \mathbf{q})} H(P)
  \le H(\mathbf{p} \wedge \mathbf{q}) + \log 2 \le H(\mathbf{p} \wedge \mathbf{q}) + 1.$$

## Main declarations

- `exists_mem_couplingSet_entropy_le_meetDist_add_log_two`,
  `exists_mem_isoentropyCouplingSet_entropy_le_meetDist_add_log_two`,
  `sInf_entropy_isoentropyCouplingSet_le_meetDist_add_log_two`,
  `sInf_entropy_isoentropyCouplingSet_le_meetDist_add_one`,
  `entropy_meetDist_bounds`,
  `exists_isMinOn_isoentropyCouplingSet_entropy_meetDist_bounds` (Remark 1.2, Eq. `(1.7)` in
  `main.tex`).

## Formalization Notes

None.
-/

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

public section

namespace Papers.arxiv_2206_03676

section PrefixSumHelpers

private def posCount {n : ℕ} (u : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ 0 < u i).card

private lemma eq_zero_of_posCount_eq_zero {n : ℕ} {u : Fin n → ℝ}
    (hu0 : ∀ i, 0 ≤ u i) (hc : posCount u = 0) (i : Fin n) : u i = 0 := by
  have hemp := Finset.card_eq_zero.1 hc
  refine le_antisymm (not_lt.1 fun hpos ↦ ?_) (hu0 i)
  have hmem : i ∈ Finset.univ.filter fun j : Fin n ↦ 0 < u j :=
    Finset.mem_filter.2 ⟨Finset.mem_univ i, hpos⟩
  rw [hemp] at hmem
  exact Finset.notMem_empty i hmem

private def shiftLeftOne {m : ℕ} (u : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  if h : i.val + 1 < m + 1 then u ⟨i.val + 1, h⟩ else 0

private lemma shiftLeftOne_nonneg {m : ℕ} {u : Fin (m + 1) → ℝ}
    (hu0 : ∀ i, 0 ≤ u i) (i : Fin (m + 1)) : 0 ≤ shiftLeftOne u i := by
  dsimp only [shiftLeftOne]; split_ifs with h
  · exact hu0 _
  · exact le_rfl

private lemma antitone_shiftLeftOne {m : ℕ} {u : Fin (m + 1) → ℝ}
    (hu : Antitone u) (hu0 : ∀ i, 0 ≤ u i) : Antitone (shiftLeftOne u) := fun i j hij ↦ by
  have hij' : i.val ≤ j.val := hij
  dsimp only [shiftLeftOne]; split_ifs with hj hi
  · exact hu (Fin.le_def.2 (Nat.add_le_add_right hij' 1))
  · exfalso; omega
  · exact hu0 _
  · exact le_rfl

private def shiftCycle (m : ℕ) : Equiv.Perm (Fin (m + 1)) where
  toFun i := if h : i.val + 1 < m + 1 then ⟨i.val + 1, h⟩ else 0
  invFun j := if j.val = 0 then Fin.last m else ⟨j.val - 1, by omega⟩
  left_inv i := by
    dsimp only
    by_cases h1 : i.val + 1 < m + 1
    · simp only [h1, ↓reduceDIte, Nat.succ_ne_zero, ↓reduceIte]
      ext; dsimp
    · simp only [h1, ↓reduceDIte, Fin.val_zero, ↓reduceIte]
      ext; dsimp [Fin.last]; omega
  right_inv j := by
    dsimp only
    by_cases h1 : j.val = 0
    · have hlt : ¬ (Fin.last m).val + 1 < m + 1 := by dsimp [Fin.last]; omega
      simp only [h1, ↓reduceIte, hlt, ↓reduceDIte]
      ext; exact h1.symm
    · have hlt : (⟨j.val - 1, by omega⟩ : Fin (m + 1)).val + 1 < m + 1 := by
        dsimp; have := j.isLt; omega
      simp only [h1, ↓reduceIte, hlt, ↓reduceDIte]
      ext; dsimp; omega

private lemma shiftLeftOne_eq_update_comp_shiftCycle {m : ℕ} (u : Fin (m + 1) → ℝ) :
    shiftLeftOne u = Function.update u 0 0 ∘ shiftCycle m := by
  ext i
  dsimp only [shiftLeftOne, shiftCycle, Equiv.coe_fn_mk, Function.comp_apply]
  split_ifs with h1
  · exact (Function.update_of_ne (Fin.ext_iff.not.2 (Nat.succ_ne_zero i.val)) 0 u).symm
  · exact (Function.update_self 0 0 u).symm

private lemma prefixSum_succ_shiftLeftOne {m : ℕ} (a : ℕ) (u : Fin (m + 1) → ℝ) :
    TauCeti.prefixSum (a + 1) u = u 0 + TauCeti.prefixSum a (shiftLeftOne u) := by
  induction a with
  | zero =>
    rw [TauCeti.prefixSum_succ (Nat.succ_pos m), TauCeti.prefixSum_zero, TauCeti.prefixSum_zero]
    change 0 + u 0 = u 0 + 0; ring
  | succ a ih =>
    by_cases ha : a + 1 < m + 1
    · rw [TauCeti.prefixSum_succ (k := a + 1) ha u,
        TauCeti.prefixSum_succ (k := a) (Nat.lt_of_succ_lt ha) (shiftLeftOne u), ih]
      simp only [shiftLeftOne, ha, ↓reduceDIte]; ring
    · rcases eq_or_lt_of_le (Nat.not_lt.1 ha) with heq | hlt
      · obtain rfl : a = m := by omega
        rw [TauCeti.prefixSum_of_le (k := a + 2) (by omega) u,
          ← TauCeti.prefixSum_of_le (k := a + 1) le_rfl u,
          TauCeti.prefixSum_succ (k := a) (Nat.lt_succ_self a) (shiftLeftOne u), ih]
        simp only [shiftLeftOne, Nat.lt_irrefl, ↓reduceDIte]; ring
      · rw [TauCeti.prefixSum_of_le (k := a + 2) (by omega) u,
          TauCeti.prefixSum_of_le (k := a + 1) (by omega) (shiftLeftOne u)]
        rwa [TauCeti.prefixSum_of_le (k := a + 1) (by omega) u,
          TauCeti.prefixSum_of_le (k := a) (by omega) (shiftLeftOne u)] at ih

private lemma sum_shiftLeftOne {m : ℕ} (u : Fin (m + 1) → ℝ) :
    ∑ i : Fin (m + 1), shiftLeftOne u i + u 0 = ∑ i : Fin (m + 1), u i := by
  have h := prefixSum_succ_shiftLeftOne (m + 1) u
  rw [TauCeti.prefixSum_of_le (k := m + 1 + 1) (Nat.le_succ _) u,
    TauCeti.prefixSum_of_le (k := m + 1) le_rfl (shiftLeftOne u)] at h
  linarith

private lemma posCount_shiftLeftOne_le {m : ℕ} {u : Fin (m + 1) → ℝ} (hu0 : 0 < u 0) :
    posCount (shiftLeftOne u) + 1 ≤ posCount u := by
  let S₁ := Finset.univ.filter fun i : Fin (m + 1) ↦ 0 < shiftLeftOne u i
  let S₂ := (Finset.univ.filter fun j : Fin (m + 1) ↦ 0 < u j).erase 0
  have h0 : (0 : Fin (m + 1)) ∈ Finset.univ.filter fun j : Fin (m + 1) ↦ 0 < u j := by
    simp [hu0]
  have hcard2 : S₂.card + 1 = posCount u := by
    simp only [S₂, posCount, Finset.card_erase_of_mem h0]
    exact Nat.sub_add_cancel (Finset.card_pos.2 ⟨0, h0⟩)
  change S₁.card + 1 ≤ posCount u
  suffices hle : S₁.card ≤ S₂.card by omega
  refine Finset.card_le_card_of_injOn (shiftCycle m) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ (shiftCycle m).injective h)
  rw [Finset.mem_coe, Finset.mem_filter] at hi
  have hi' : 0 < Function.update u 0 0 (shiftCycle m i) := by
    simpa only [shiftLeftOne_eq_update_comp_shiftCycle, Function.comp_apply] using hi.2
  have hne : shiftCycle m i ≠ 0 := fun h ↦ by simp [h] at hi'
  rw [Function.update_of_ne hne] at hi'
  exact Finset.mem_erase.2 ⟨hne, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩⟩

private lemma posCount_comp_perm {n : ℕ} (w : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) :
    posCount (w ∘ τ) = posCount w := by
  simp only [posCount]
  refine Finset.card_bij (fun (i : Fin n) _ ↦ τ i) ?_ (fun _ _ _ _ h ↦ τ.injective h) ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢; exact hi
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨τ.symm j, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hj⟩,
      τ.apply_symm_apply j⟩

private lemma posCount_le_of_le {n : ℕ} {w v : Fin n → ℝ} (hwv : ∀ j, w j ≤ v j) :
    posCount w ≤ posCount v :=
  Finset.card_le_card fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact lt_of_lt_of_le hj (hwv j)

private lemma sum_eq_inter_add_sdiff {α : Type*} [DecidableEq α]
    (A B : Finset α) (f : α → ℝ) :
    ∑ x ∈ A, f x = ∑ x ∈ A ∩ B, f x + ∑ x ∈ A \ B, f x := by
  rw [← Finset.sum_filter_add_sum_filter_not A (fun x ↦ x ∈ B) f]
  have hf1 : A.filter (fun x ↦ x ∈ B) = A ∩ B := by ext x; simp
  have hf2 : A.filter (fun x ↦ ¬ x ∈ B) = A \ B := by ext x; simp
  rw [hf1, hf2]

private lemma prefixSum_le_prefixSum_sortDesc {n : ℕ} (b : ℕ) (w : Fin n → ℝ) :
    TauCeti.prefixSum b w ≤ TauCeti.prefixSum b (w ∘ Tuple.sortDesc w) := by
  rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
  let T : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < b
  let σ : Equiv.Perm (Fin n) := Tuple.sortDesc w
  let S : Finset (Fin n) := T.image σ
  have hScard : S.card = T.card := Finset.card_image_of_injective T σ.injective
  change ∑ j ∈ T, w j ≤ ∑ j ∈ T, w (σ j)
  rw [← Finset.sum_image fun _ _ _ _ h ↦ σ.injective h]
  change ∑ j ∈ T, w j ≤ ∑ k ∈ S, w k
  rcases (S \ T).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · rw [Finset.eq_of_subset_of_card_le
      (Finset.sdiff_eq_empty_iff_subset.1 hemp) (le_of_eq hScard.symm)]
  · obtain ⟨j₀, hj₀T, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hx₀).1
    have hb_pos : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_filter.1 hj₀T).2
    have hb_le : b ≤ n := by
      by_contra hlt
      have hT : T = Finset.univ :=
        Finset.filter_true_of_mem fun j _ ↦ by have := j.isLt; omega
      have hS : S = Finset.univ := Finset.eq_univ_of_card S
        (by rw [hScard, hT, Finset.card_univ, Fintype.card_fin])
      simp [hS, hT] at hx₀
    let k₀ : Fin n := ⟨b - 1, (Nat.sub_lt hb_pos Nat.zero_lt_one).trans_le hb_le⟩
    let c : ℝ := w (σ k₀)
    have hdiff_card : (T \ S).card = (S \ T).card := by
      have h1 := Finset.card_sdiff_add_card_inter T S
      have h2 := Finset.card_sdiff_add_card_inter S T
      rw [Finset.inter_comm S T] at h2; omega
    have h1 : ∑ y ∈ T \ S, w y ≤ ((T \ S).card : ℝ) * c := by
      refine (Finset.sum_le_card_nsmul (T \ S) w c fun y hy ↦ ?_).trans_eq (nsmul_eq_mul _ _)
      have hsymm_not : σ.symm y ∉ T := fun hmem ↦
        (Finset.mem_sdiff.1 hy).2 (Finset.mem_image.2 ⟨σ.symm y, hmem, σ.apply_symm_apply y⟩)
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hsymm_not
      have hk₀_le : k₀ ≤ σ.symm y := Fin.le_def.2 (by dsimp [k₀]; omega)
      simpa [σ, c] using Tuple.antitone_sortDesc w hk₀_le
    have h2 : ((S \ T).card : ℝ) * c ≤ ∑ x ∈ S \ T, w x := by
      refine (nsmul_eq_mul _ _).symm.trans_le
        (Finset.card_nsmul_le_sum (S \ T) w c fun x hx ↦ ?_)
      obtain ⟨j, hjT, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hx).1
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hjT
      have hj_le : j ≤ k₀ := Fin.le_def.2 (by dsimp [k₀]; omega)
      exact Tuple.antitone_sortDesc w hj_le
    rw [sum_eq_inter_add_sdiff T S w, sum_eq_inter_add_sdiff S T w, Finset.inter_comm S T]
    rw [hdiff_card] at h1
    linarith

private lemma prefixSum_succ_cons {t : ℕ} (c : ℝ) (x : Fin t → ℝ) {s : ℕ} (hs : s ≤ t) :
    TauCeti.prefixSum (s + 1) (Fin.cons c x) = c + TauCeti.prefixSum s x := by
  rw [TauCeti.prefixSum_eq_sum_castLE (Nat.succ_le_succ hs),
    TauCeti.prefixSum_eq_sum_castLE hs, Fin.sum_univ_succ]
  rfl

end PrefixSumHelpers

section GreedyCoupling

private structure GreedyCoupling (n t : ℕ) (u v : Fin n → ℝ) where
  mat : Matrix (Fin n) (Fin n) ℝ
  vec : Fin t → ℝ
  mat_nonneg : ∀ i j, 0 ≤ mat i j
  row_sum : ∀ i, ∑ j, mat i j = u i
  col_sum : ∀ j, ∑ i, mat i j = v j
  vec_nonneg : ∀ r, 0 ≤ vec r
  vec_anti : Antitone vec
  vec_le_head : ∀ (hn : 0 < n) (r : Fin t), vec r ≤ min (u ⟨0, hn⟩) (v ⟨0, hn⟩)
  sum_vec : ∑ r, vec r = ∑ i, u i
  entropy_eq : ∑ r, Real.negMulLog (vec r) = ∑ i, ∑ j, Real.negMulLog (mat i j)
  prefix_bound : ∀ s ≤ t, TauCeti.prefixSum s vec = ∑ i, u i ∨
    ∃ a b : ℕ, a + b = s ∧
      TauCeti.prefixSum a u ≤ TauCeti.prefixSum s vec ∧
      TauCeti.prefixSum b v ≤ TauCeti.prefixSum s vec

private def greedyCouplingSymm {n t : ℕ} {u v : Fin n → ℝ}
    (g : GreedyCoupling n t v u) (hsum : ∑ i, u i = ∑ j, v j) :
    GreedyCoupling n t u v where
  mat := Matrix.transpose g.mat
  vec := g.vec
  mat_nonneg i j := g.mat_nonneg j i
  row_sum i := g.col_sum i
  col_sum j := g.row_sum j
  vec_nonneg := g.vec_nonneg
  vec_anti := g.vec_anti
  vec_le_head hn r := by rw [min_comm]; exact g.vec_le_head hn r
  sum_vec := g.sum_vec.trans hsum.symm
  entropy_eq := g.entropy_eq.trans Finset.sum_comm
  prefix_bound s hs := by
    rcases g.prefix_bound s hs with hfull | ⟨a, b, hab, ha, hb⟩
    · exact Or.inl (hfull.trans hsum.symm)
    · exact Or.inr ⟨b, a, by omega, hb, ha⟩

private lemma prefixSum_le_add_update_head {m : ℕ} (v : Fin (m + 1) → ℝ)
    {c : ℝ} (hc0 : 0 ≤ c) (b' : ℕ) :
    TauCeti.prefixSum b' v ≤ c + TauCeti.prefixSum b' (Function.update v 0 (v 0 - c)) := by
  rcases Nat.eq_zero_or_pos b' with rfl | hbpos
  · simp [TauCeti.prefixSum_zero, hc0]
  · rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
    let T : Finset (Fin (m + 1)) := Finset.univ.filter fun j ↦ j.val < b'
    have h0T : (0 : Fin (m + 1)) ∈ T := by simp [T, hbpos]
    rw [← Finset.add_sum_erase T v h0T,
      ← Finset.add_sum_erase T (Function.update v 0 (v 0 - c)) h0T]
    have hrest : ∑ j ∈ T.erase 0, v j =
        ∑ j ∈ T.erase 0, Function.update v 0 (v 0 - c) j :=
      Finset.sum_congr rfl fun j hj ↦ by
        simp [(Finset.mem_erase.1 hj).1]
    simp only [Function.update_self]
    linarith

private def greedyCouplingLeftStep {m t' : ℕ} {u v : Fin (m + 1) → ℝ}
    (hu_anti : Antitone u) (hu_pos : 0 < u 0) (huv : u 0 ≤ v 0)
    (g' : GreedyCoupling (m + 1) t' (shiftLeftOne u)
      (Function.update v 0 (v 0 - u 0) ∘ Tuple.sortDesc (Function.update v 0 (v 0 - u 0)))) :
    GreedyCoupling (m + 1) (t' + 1) u v :=
  let u' := shiftLeftOne u
  let w := Function.update v 0 (v 0 - u 0)
  let τ := Tuple.sortDesc w
  let B₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun i j ↦ g'.mat ((shiftCycle m).symm i) (τ.symm j)
  have hB₀_nonneg : ∀ i j, 0 ≤ B₀ i j := fun i j ↦ g'.mat_nonneg _ _
  have hB₀_row : ∀ i, ∑ j, B₀ i j = Function.update u 0 0 i := fun i ↦ by
    dsimp only [B₀]
    rw [Equiv.sum_comp τ.symm fun j ↦ g'.mat ((shiftCycle m).symm i) j, g'.row_sum]
    simpa [u'] using congrFun (shiftLeftOne_eq_update_comp_shiftCycle u) ((shiftCycle m).symm i)
  have hB₀_col : ∀ j, ∑ i, B₀ i j = w j := fun j ↦ by
    dsimp only [B₀]
    rw [Equiv.sum_comp (shiftCycle m).symm fun i ↦ g'.mat i (τ.symm j), g'.col_sum]
    change w (τ (τ.symm j)) = w j; rw [τ.apply_symm_apply]
  have hB₀_zero : ∀ j, B₀ 0 j = 0 := fun j ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hB₀_nonneg 0 k).1
      (by rw [hB₀_row 0, Function.update_self]) j (Finset.mem_univ j)
  have hu'0 : u' ⟨0, Nat.succ_pos m⟩ ≤ u 0 := by
    dsimp only [u', shiftLeftOne]; split_ifs
    · exact hu_anti (Fin.zero_le _)
    · exact hu_pos.le
  { mat := fun i j ↦ (if i = 0 ∧ j = 0 then u 0 else 0) + B₀ i j
    vec := Fin.cons (u 0) g'.vec
    mat_nonneg := fun i j ↦ by
      split_ifs
      · exact add_nonneg hu_pos.le (hB₀_nonneg i j)
      · rw [zero_add]; exact hB₀_nonneg i j
    row_sum := fun i ↦ by
      rw [Finset.sum_add_distrib, hB₀_row i]; rcases eq_or_ne i 0 with rfl | hi <;> simp [*]
    col_sum := fun j ↦ by
      rw [Finset.sum_add_distrib, hB₀_col j]; rcases eq_or_ne j 0 with rfl | hj <;> simp [w, *]
    vec_nonneg := fun r ↦ Fin.cases hu_pos.le (fun r' ↦ g'.vec_nonneg r') r
    vec_anti := fun r₁ r₂ hr ↦ by
      induction r₁ using Fin.cases with
      | zero =>
        induction r₂ using Fin.cases with
        | zero => exact le_rfl
        | succ r₂' =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact ((g'.vec_le_head (Nat.succ_pos m) r₂').trans (min_le_left _ _)).trans hu'0
      | succ r₁' =>
        induction r₂ using Fin.cases with
        | zero =>
          have hval : r₁'.succ.val ≤ 0 := hr; dsimp at hval; omega
        | succ r₂' =>
          simp only [Fin.cons_succ]; exact g'.vec_anti (Fin.succ_le_succ_iff.1 hr)
    vec_le_head := fun hn r ↦ by
      have hu0_eq : u ⟨0, hn⟩ = u 0 := rfl
      have hv0_eq : v ⟨0, hn⟩ = v 0 := rfl
      rw [hu0_eq, hv0_eq, min_eq_left huv]
      refine Fin.cases le_rfl (fun r' ↦ ?_) r
      exact ((g'.vec_le_head (Nat.succ_pos m) r').trans (min_le_left _ _)).trans hu'0
    sum_vec := by
      rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
      rw [g'.sum_vec]; linarith [sum_shiftLeftOne u]
    entropy_eq := by
      rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]
      rw [g'.entropy_eq]
      have hB' : ∑ i, ∑ j, Real.negMulLog (g'.mat i j) = ∑ i, ∑ j, Real.negMulLog (B₀ i j) := by
        dsimp only [B₀]
        refine (Fintype.sum_equiv (shiftCycle m).symm _ _ fun i ↦ ?_).symm
        exact Fintype.sum_equiv τ.symm
          (fun j ↦ Real.negMulLog (g'.mat ((shiftCycle m).symm i) (τ.symm j)))
          (fun j ↦ Real.negMulLog (g'.mat ((shiftCycle m).symm i) j)) fun _ ↦ rfl
      have hcell : ∀ i j,
          Real.negMulLog ((if i = 0 ∧ j = 0 then u 0 else 0) + B₀ i j) =
            (if i = 0 ∧ j = 0 then Real.negMulLog (u 0) else 0) + Real.negMulLog (B₀ i j) := by
        intro i j; split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; simp [hB₀_zero 0, Real.negMulLog]
        · simp [Real.negMulLog]
      simp_rw [hB', hcell, Finset.sum_add_distrib]
      have hcorner :
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            if i = 0 ∧ j = 0 then Real.negMulLog (u 0) else 0) = Real.negMulLog (u 0) := by
        rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [hi])
          (fun h ↦ (h (Finset.mem_univ 0)).elim)]
        simp
      rw [hcorner]
    prefix_bound := fun s hs ↦ by
      rcases Nat.eq_zero_or_pos s with rfl | hspos
      · refine Or.inr ⟨0, 0, rfl, ?_, ?_⟩ <;> simp [TauCeti.prefixSum_zero]
      · obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hspos.ne'
        have hs' : s' ≤ t' := Nat.le_of_succ_le_succ hs
        rw [prefixSum_succ_cons (u 0) g'.vec hs']
        rcases g'.prefix_bound s' hs' with hfull | ⟨a', b', hab', ha', hb'⟩
        · exact Or.inl (by rw [hfull]; linarith [sum_shiftLeftOne u])
        · refine Or.inr ⟨a' + 1, b', by omega, ?_, ?_⟩
          · rw [prefixSum_succ_shiftLeftOne a' u]; linarith
          · exact (prefixSum_le_add_update_head v hu_pos.le b').trans
              (add_le_add_right ((prefixSum_le_prefixSum_sortDesc b' w).trans hb') (u 0)) }

private lemma update_head_sub_props {m t' : ℕ} {u v : Fin (m + 1) → ℝ}
    (hv0 : ∀ j, 0 ≤ v j) (hu_pos : 0 < u 0) (huv : u 0 ≤ v 0)
    (hsum : ∑ i, u i = ∑ j, v j) (hpos : posCount u + posCount v ≤ t' + 1) :
    let u' := shiftLeftOne u
    let w := Function.update v 0 (v 0 - u 0)
    let v' := w ∘ Tuple.sortDesc w
    (∀ j, 0 ≤ v' j) ∧ Antitone v' ∧ ∑ i, u' i = ∑ j, v' j ∧
      posCount u' + posCount v' ≤ t' := by
  intro u' w v'
  have hw0 : ∀ j, 0 ≤ w j := fun j ↦ by
    by_cases h : j = 0
    · subst h; simp [w, huv]
    · simp [w, h, hv0 j]
  have hw_le : ∀ j, w j ≤ v j := fun j ↦ by
    by_cases h : j = 0
    · subst h; simp [w, hu_pos.le]
    · simp [w, h]
  have hw_sum : ∑ j, w j + u 0 = ∑ j, v j := by simp [w, Finset.sum_update_of_mem]
  have h1 := sum_shiftLeftOne u
  have h2 : ∑ j, v' j = ∑ j, w j := Equiv.sum_comp (Tuple.sortDesc w) w
  have hc1 := posCount_shiftLeftOne_le hu_pos
  have hc2 : posCount v' ≤ posCount v :=
    (posCount_comp_perm w _).trans_le (posCount_le_of_le hw_le)
  refine ⟨fun j ↦ hw0 _, Tuple.antitone_sortDesc w, by linarith, ?_⟩
  dsimp only [u', v'] at hc1 hc2 ⊢; omega

private def zeroGreedyCoupling {n t : ℕ} {u v : Fin n → ℝ}
    (hu : ∀ i, u i = 0) (hv : ∀ j, v j = 0) : GreedyCoupling n t u v where
  mat := 0; vec := 0; mat_nonneg _ _ := le_rfl; vec_nonneg _ := le_rfl; vec_anti := antitone_const
  row_sum i := by simp [hu i]
  col_sum j := by simp [hv j]
  vec_le_head hn _ := by simp [hu ⟨0, hn⟩, hv ⟨0, hn⟩]
  sum_vec := by simp [hu]
  entropy_eq := by simp
  prefix_bound _ _ := Or.inl (by simp [TauCeti.prefixSum_def, hu])

private def buildGreedyCoupling : ∀ (t : ℕ) {n : ℕ} (u v : Fin n → ℝ),
    (∀ i, 0 ≤ u i) → (∀ j, 0 ≤ v j) → Antitone u → Antitone v →
    ∑ i, u i = ∑ j, v j → posCount u + posCount v ≤ t →
    GreedyCoupling n t u v
  | 0, _, _, _, hu0, hv0, _, _, _, hpos =>
    zeroGreedyCoupling (eq_zero_of_posCount_eq_zero hu0 (by omega))
      (eq_zero_of_posCount_eq_zero hv0 (by omega))
  | _ + 1, 0, _, _, _, _, _, _, _, _ =>
    zeroGreedyCoupling (fun i ↦ i.elim0) (fun j ↦ j.elim0)
  | t' + 1, m + 1, u, v, hu0, hv0, hu_anti, hv_anti, hsum, hpos =>
    if hu_zero : u 0 = 0 then
      have hu_all : ∀ i, u i = 0 := fun i ↦
        le_antisymm (hu_zero ▸ hu_anti (Fin.zero_le i)) (hu0 i)
      have hv_sum : ∑ j, v j = 0 := by simp [← hsum, hu_all]
      zeroGreedyCoupling hu_all fun j ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hv0 k).1 hv_sum j (Finset.mem_univ j)
    else
      have hu_pos : 0 < u 0 := lt_of_le_of_ne (hu0 0) (Ne.symm hu_zero)
      if huv : u 0 ≤ v 0 then
        have hstep := update_head_sub_props hv0 hu_pos huv hsum hpos
        greedyCouplingLeftStep hu_anti hu_pos huv
          (buildGreedyCoupling t' _ _ (shiftLeftOne_nonneg hu0)
            hstep.1 (antitone_shiftLeftOne hu_anti hu0)
            hstep.2.1 hstep.2.2.1 hstep.2.2.2)
      else
        have hvu : v 0 ≤ u 0 := le_of_not_ge huv
        have hv_pos : 0 < v 0 := by
          by_contra hvz
          have hv0_eq : v 0 = 0 := le_antisymm (not_lt.1 hvz) (hv0 0)
          have hv_all : ∀ j, v j = 0 := fun j ↦
            le_antisymm (hv0_eq ▸ hv_anti (Fin.zero_le j)) (hv0 j)
          exact hu_zero ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hu0 k).1
            (by simp [hsum, hv_all]) 0 (Finset.mem_univ 0))
        have hpos' : posCount v + posCount u ≤ t' + 1 := by omega
        have hstep := update_head_sub_props hu0 hv_pos hvu hsum.symm hpos'
        greedyCouplingSymm
          (greedyCouplingLeftStep hv_anti hv_pos hvu
            (buildGreedyCoupling t' _ _ (shiftLeftOne_nonneg hv0)
              hstep.1 (antitone_shiftLeftOne hv_anti hv0)
              hstep.2.1 hstep.2.2.1 hstep.2.2.2))
          hsum

private lemma greedyCoupling_prefix_min {n : ℕ} {u v : Fin n → ℝ}
    (hu0 : ∀ i, 0 ≤ u i) (hv0 : ∀ j, 0 ≤ v j)
    (g : GreedyCoupling n (2 * n) u v) (k : Fin n) :
    min (TauCeti.prefixSum (k.val + 1) u) (TauCeti.prefixSum (k.val + 1) v) ≤
      TauCeti.prefixSum (2 * (k.val + 1)) g.vec := by
  rcases g.prefix_bound (2 * (k.val + 1)) (by omega) with hfull | ⟨a, b, hab, ha, hb⟩
  · rw [hfull, TauCeti.prefixSum_def]
    exact (min_le_left _ _).trans (Finset.sum_le_univ_sum_of_nonneg hu0)
  · rcases (by omega : k.val + 1 ≤ a ∨ k.val + 1 ≤ b) with hka | hkb
    · exact (min_le_left _ _).trans
        ((TauCeti.monotone_prefixSum (Pi.le_def.2 hu0) hka).trans ha)
    · exact (min_le_right _ _).trans
        ((TauCeti.monotone_prefixSum (Pi.le_def.2 hv0) hkb).trans hb)

end GreedyCoupling

section HalfSplitMajorization

private def halfSplit {n : ℕ} (w : Fin n → ℝ) (r : Fin (2 * n)) : ℝ :=
  w ⟨r.val / 2, Nat.div_lt_of_lt_mul r.isLt⟩ / 2

private lemma halfSplit_two_mul {n : ℕ} (w : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    halfSplit w ⟨2 * k, by omega⟩ = w ⟨k, hk⟩ / 2 := by
  dsimp only [halfSplit]; congr 2; ext; dsimp; omega

private lemma halfSplit_two_mul_add_one {n : ℕ} (w : Fin n → ℝ) {k : ℕ} (hk : k < n) :
    halfSplit w ⟨2 * k + 1, by omega⟩ = w ⟨k, hk⟩ / 2 := by
  dsimp only [halfSplit]; congr 2; ext; dsimp; omega

private lemma antitone_halfSplit {n : ℕ} {w : Fin n → ℝ} (hw : Antitone w) :
    Antitone (halfSplit w) := fun _ _ hr ↦
  div_le_div_of_nonneg_right (hw (Fin.le_def.2 (Nat.div_le_div_right hr))) zero_le_two

private lemma prefixSum_two_mul_halfSplit_map {n : ℕ} (w : Fin n → ℝ) (f : ℝ → ℝ) :
    ∀ {k : ℕ}, k ≤ n →
      TauCeti.prefixSum (2 * k) (fun r ↦ f (halfSplit w r)) =
        TauCeti.prefixSum k (fun j ↦ f (w j / 2) + f (w j / 2))
  | 0, _ => by simp [TauCeti.prefixSum_zero]
  | k + 1, hk => by
    have hk' : k < n := Nat.lt_of_succ_le hk
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      TauCeti.prefixSum_succ (by omega), TauCeti.prefixSum_succ (by omega),
      TauCeti.prefixSum_succ hk', prefixSum_two_mul_halfSplit_map w f hk'.le,
      halfSplit_two_mul w hk', halfSplit_two_mul_add_one w hk']
    ring

private lemma prefixSum_two_mul_halfSplit {n : ℕ} (w : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) :
    TauCeti.prefixSum (2 * k) (halfSplit w) = TauCeti.prefixSum k w := by
  simpa [add_halves] using prefixSum_two_mul_halfSplit_map w id hk

private lemma sum_halfSplit {n : ℕ} (w : Fin n → ℝ) :
    ∑ r : Fin (2 * n), halfSplit w r = ∑ k : Fin n, w k := by
  have h := prefixSum_two_mul_halfSplit w le_rfl
  rwa [TauCeti.prefixSum_of_le le_rfl, TauCeti.prefixSum_of_le le_rfl] at h

private lemma two_mul_negMulLog_half {t : ℝ} (ht : 0 ≤ t) :
    2 * Real.negMulLog (t / 2) = Real.negMulLog t + t * Real.log 2 := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [Real.negMulLog]
  · simp only [Real.negMulLog]; rw [Real.log_div hpos.ne' two_ne_zero]; ring

private lemma sum_negMulLog_halfSplit {n : ℕ} {w : Fin n → ℝ} (hw0 : ∀ k, 0 ≤ w k) :
    ∑ r : Fin (2 * n), Real.negMulLog (halfSplit w r) =
      ∑ k : Fin n, Real.negMulLog (w k) + (∑ k : Fin n, w k) * Real.log 2 := by
  have h := prefixSum_two_mul_halfSplit_map w Real.negMulLog le_rfl
  rw [TauCeti.prefixSum_of_le le_rfl, TauCeti.prefixSum_of_le le_rfl] at h
  rw [h]
  simp_rw [← two_mul, two_mul_negMulLog_half (hw0 _), Finset.sum_add_distrib, Finset.sum_mul]

private lemma prefixSum_halfSplit_le_of_even_le {n : ℕ} {w : Fin n → ℝ}
    {x : Fin (2 * n) → ℝ} (hx : Antitone x)
    (hsum : ∑ r, x r = ∑ r, halfSplit w r)
    (heven : ∀ k : Fin n,
      TauCeti.prefixSum (k.val + 1) w ≤ TauCeti.prefixSum (2 * (k.val + 1)) x)
    (m : ℕ) :
    TauCeti.prefixSum m (halfSplit w) ≤ TauCeti.prefixSum m x := by
  rcases le_or_gt (2 * n) m with hm | hm
  · rw [TauCeti.prefixSum_of_le hm, TauCeti.prefixSum_of_le hm, hsum]
  · have heven_nat : ∀ k : ℕ, k ≤ n →
        TauCeti.prefixSum (2 * k) (halfSplit w) ≤ TauCeti.prefixSum (2 * k) x := fun k hk ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp [TauCeti.prefixSum_zero]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
        rw [prefixSum_two_mul_halfSplit w hk]; exact heven ⟨j, hk⟩
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul]; exact heven_nat k (by omega)
    · have hk_lt : k < n := by omega
      have h1 : 2 * k < 2 * n := by omega
      have hle_left := heven_nat k hk_lt.le
      have hle_right := heven_nat (k + 1) hk_lt
      have hx1 := TauCeti.prefixSum_succ h1 x
      have hx2 : TauCeti.prefixSum (2 * (k + 1)) x =
          TauCeti.prefixSum (2 * k + 1) x + x ⟨2 * k + 1, hm⟩ := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]; exact TauCeti.prefixSum_succ hm x
      have hx_step : x ⟨2 * k + 1, hm⟩ ≤ x ⟨2 * k, h1⟩ :=
        hx (Fin.le_def.2 (Nat.le_succ (2 * k)))
      have hy0 := prefixSum_two_mul_halfSplit w hk_lt.le
      have hy1 := TauCeti.prefixSum_succ h1 (halfSplit w)
      have hy2 : TauCeti.prefixSum (2 * (k + 1)) (halfSplit w) =
          TauCeti.prefixSum k w + w ⟨k, hk_lt⟩ := by
        rw [prefixSum_two_mul_halfSplit w hk_lt, TauCeti.prefixSum_succ hk_lt]
      have hhalf := halfSplit_two_mul w hk_lt
      linarith

private lemma sum_negMulLog_le_of_prefixSum_le {N : ℕ} {x y : Fin N → ℝ}
    (hx0 : ∀ r, 0 ≤ x r) (hy : Antitone y)
    (hle : ∀ m, TauCeti.prefixSum m y ≤ TauCeti.prefixSum m x)
    (hsum : ∑ r, x r = ∑ r, y r) :
    ∑ r, Real.negMulLog (x r) ≤ ∑ r, Real.negMulLog (y r) := by
  let C : ℝ := ∑ r, x r * Real.log (x r)
  let K : Set (Fin N → ℝ) := {z | (∀ r, 0 ≤ z r) ∧ ∑ r, z r * Real.log (z r) ≤ C}
  have hK_conv : Convex ℝ K := fun z₁ ⟨hz₁0, hz₁s⟩ z₂ ⟨hz₂0, hz₂s⟩ a b ha hb hab ↦
    ⟨fun r ↦ add_nonneg (mul_nonneg ha (hz₁0 r)) (mul_nonneg hb (hz₂0 r)),
     calc ∑ r, (a • z₁ + b • z₂) r * Real.log ((a • z₁ + b • z₂) r)
         ≤ ∑ r, (a * (z₁ r * Real.log (z₁ r)) + b * (z₂ r * Real.log (z₂ r))) :=
           Finset.sum_le_sum fun r _ ↦ by
             simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
               Real.convexOn_mul_log.2 (hz₁0 r) (hz₂0 r) ha hb hab
       _ = a * (∑ r, z₁ r * Real.log (z₁ r)) + b * (∑ r, z₂ r * Real.log (z₂ r)) := by
           simp only [Finset.sum_add_distrib, Finset.mul_sum]
       _ ≤ a * C + b * C :=
           add_le_add (mul_le_mul_of_nonneg_left hz₁s ha) (mul_le_mul_of_nonneg_left hz₂s hb)
       _ = C := by rw [← add_mul, hab, one_mul]⟩
  have hK_rh : ∀ z ∈ K, ∀ (i j : Fin N) (δ : ℝ),
      0 ≤ δ → δ ≤ z i - z j → TauCeti.robinHood z i j δ ∈ K := fun z hz i j δ hδ hδ' ↦ by
    refine hK_conv.robinHood_mem hz ⟨fun r ↦ hz.1 (Equiv.swap i j r), ?_⟩ hδ hδ'
    dsimp only [Function.comp_apply]
    rw [Equiv.sum_comp (Equiv.swap i j) fun r ↦ z r * Real.log (z r)]; exact hz.2
  have hyK : y ∈ K :=
    TauCeti.mem_of_prefixSum_le_of_sum_eq hK_rh ⟨hx0, le_rfl⟩ hy hle hsum.symm
  simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]
  exact neg_le_neg hyK.2

end HalfSplitMajorization

section UpperBound

/-- Existence of a coupling $P \in \mathcal{C}(\mathbf{p}, \mathbf{q})$ with
$H(P) \le H(\mathbf{p} \wedge \mathbf{q}) + \log 2$ for $\mathbf{p}, \mathbf{q} \in
\bar{\mathcal{P}}_n$. -/
theorem exists_mem_couplingSet_entropy_le_meetDist_add_log_two
    {n : ℕ} {p q : PMF (Fin n)} (hp : IsIsoentropy p) (hq : IsIsoentropy q) :
    ∃ P ∈ CouplingSet p q,
      InformationTheory.pmfShannonEntropyReal P ≤
        InformationTheory.pmfShannonEntropyReal (meetDist p q hp hq) + Real.log 2 := by
  let u : Fin n → ℝ := fun i ↦ (p i).toReal
  let v : Fin n → ℝ := fun j ↦ (q j).toReal
  have hu0 : ∀ i, 0 ≤ u i := fun _ ↦ ENNReal.toReal_nonneg
  have hv0 : ∀ j, 0 ≤ v j := fun _ ↦ ENNReal.toReal_nonneg
  have hle_n : ∀ f : Fin n → ℝ, posCount f ≤ n :=
    fun _ ↦ (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
  let g := buildGreedyCoupling (2 * n) u v hu0 hv0
    ((isIsoentropy_iff_toReal p).1 hp) ((isIsoentropy_iff_toReal q).1 hq)
    (by simp only [u, v, p.sum_toReal_eq_one, q.sum_toReal_eq_one]) (by linarith [hle_n u, hle_n v])
  have hf : (fun z : Fin n × Fin n ↦ g.mat z.1 z.2) ∈ TauCeti.RealPlans p q :=
    ⟨fun z ↦ g.mat_nonneg z.1 z.2, g.row_sum, g.col_sum⟩
  let P_sub := (couplingSetEquivTransportMatrix p q).symm (TauCeti.TransportMatrix.ofRealFun hf)
  refine ⟨P_sub.1, P_sub.2, ?_⟩
  have hmat_eq : toRealMatrix P_sub.1 = g.mat := Matrix.ext fun i j ↦ by
    rw [toRealMatrix_apply, couplingSetEquivTransportMatrix_symm_apply,
      TauCeti.TransportMatrix.ofRealFun_apply, ENNReal.toReal_ofReal (g.mat_nonneg i j)]
  have hHP : InformationTheory.pmfShannonEntropyReal P_sub.1 =
      ∑ r : Fin (2 * n), Real.negMulLog (g.vec r) := by
    rw [← matrixEntropy_toRealMatrix P_sub.1, hmat_eq, matrixEntropy_eq_sum_negMulLog, g.entropy_eq]
  let w : Fin n → ℝ := meetMass p q
  have hw_anti : Antitone w := by
    have h := (isIsoentropy_iff_toReal (meetDist p q hp hq)).1 (isIsoentropy_meetDist p q hp hq)
    simpa only [toReal_meetDist_apply] using h
  have hsum_xy : ∑ r, g.vec r = ∑ r, halfSplit w r := by
    rw [g.sum_vec, sum_halfSplit, sum_meetMass_eq_one]; exact p.sum_toReal_eq_one
  have hprefix_eq : ∀ (f : Fin n → ℝ) (k : Fin n),
      TauCeti.prefixSum (k.val + 1) f = ∑ i : Fin n with i ≤ k, f i := fun f k ↦ by
    rw [TauCeti.prefixSum_def]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
  have heven : ∀ k : Fin n,
      TauCeti.prefixSum (k.val + 1) w ≤ TauCeti.prefixSum (2 * (k.val + 1)) g.vec := fun k ↦ by
    rw [(hprefix_eq w k).trans (sum_filter_le_meetMass p q k),
      ← (hprefix_eq u k).trans (cumDist_def p k).symm,
      ← (hprefix_eq v k).trans (cumDist_def q k).symm]
    exact greedyCoupling_prefix_min hu0 hv0 g k
  have hmaj := sum_negMulLog_le_of_prefixSum_le g.vec_nonneg (antitone_halfSplit hw_anti)
    (prefixSum_halfSplit_le_of_even_le g.vec_anti hsum_xy heven) hsum_xy
  have hHy : ∑ r : Fin (2 * n), Real.negMulLog (halfSplit w r) =
      InformationTheory.pmfShannonEntropyReal (meetDist p q hp hq) + Real.log 2 := by
    rw [sum_negMulLog_halfSplit (meetMass_nonneg p q), sum_meetMass_eq_one, one_mul,
      InformationTheory.pmfShannonEntropyReal_def]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦
      congrArg Real.negMulLog (toReal_meetDist_apply p q hp hq k).symm
  rw [hHP, ← hHy]; exact hmaj

/-- Existence of an isoentropy coupling $P \in \mathcal{C}_e(\mathbf{p}, \mathbf{q})$ with
$H(P) \le H(\mathbf{p} \wedge \mathbf{q}) + \log 2$ for $\mathbf{p}, \mathbf{q} \in
\bar{\mathcal{P}}_n$. -/
theorem exists_mem_isoentropyCouplingSet_entropy_le_meetDist_add_log_two
    {n : ℕ} {p q : PMF (Fin n)} (hp : IsIsoentropy p) (hq : IsIsoentropy q) :
    ∃ P ∈ IsoentropyCouplingSet p q,
      InformationTheory.pmfShannonEntropyReal P ≤
        InformationTheory.pmfShannonEntropyReal (meetDist p q hp hq) + Real.log 2 := by
  obtain ⟨P, hP, hle⟩ := exists_mem_couplingSet_entropy_le_meetDist_add_log_two hp hq
  exact ⟨P, couplingSet_subset_isoentropyCouplingSet p q hP, hle⟩

/-- Upper bound $\inf_{P \in \mathcal{C}_e(\mathbf{p}, \mathbf{q})} H(P) \le
H(\mathbf{p} \wedge \mathbf{q}) + \log 2$ (Remark 1.2, Eq. `(1.7)`). -/
theorem sInf_entropy_isoentropyCouplingSet_le_meetDist_add_log_two
    {n : ℕ} {p q : PMF (Fin n)} (hp : IsIsoentropy p) (hq : IsIsoentropy q) :
    sInf (InformationTheory.pmfShannonEntropyReal '' IsoentropyCouplingSet p q) ≤
      InformationTheory.pmfShannonEntropyReal (meetDist p q hp hq) + Real.log 2 := by
  obtain ⟨P, hP, hle⟩ := exists_mem_isoentropyCouplingSet_entropy_le_meetDist_add_log_two hp hq
  have hb : BddBelow (InformationTheory.pmfShannonEntropyReal '' IsoentropyCouplingSet p q) :=
    ⟨0, fun _ ⟨Q, _, hQ⟩ ↦ hQ ▸ InformationTheory.pmfShannonEntropyReal_nonneg Q⟩
  exact (csInf_le hb ⟨P, hP, rfl⟩).trans hle

/-- Upper bound $\inf_{P \in \mathcal{C}_e(\mathbf{p}, \mathbf{q})} H(P) \le
H(\mathbf{p} \wedge \mathbf{q}) + 1$ (Remark 1.2, Eq. `(1.7)`). -/
theorem sInf_entropy_isoentropyCouplingSet_le_meetDist_add_one
    {n : ℕ} {p q : PMF (Fin n)} (hp : IsIsoentropy p) (hq : IsIsoentropy q) :
    sInf (InformationTheory.pmfShannonEntropyReal '' IsoentropyCouplingSet p q) ≤
      InformationTheory.pmfShannonEntropyReal (meetDist p q hp hq) + 1 :=
  (sInf_entropy_isoentropyCouplingSet_le_meetDist_add_log_two hp hq).trans
    (by linarith [Real.log_le_sub_one_of_pos zero_lt_two])

/-- Cicalese–Gargano–Vaccaro bounds (Remark 1.2, Eq. `(1.7)`). -/
theorem entropy_meetDist_bounds
    {n : ℕ} {p q : PMF (Fin n)} (hp : IsIsoentropy p) (hq : IsIsoentropy q) :
    InformationTheory.pmfShannonEntropyReal (meetDist p q hp hq) ≤
      sInf (InformationTheory.pmfShannonEntropyReal '' IsoentropyCouplingSet p q) ∧
    sInf (InformationTheory.pmfShannonEntropyReal '' IsoentropyCouplingSet p q) ≤
      InformationTheory.pmfShannonEntropyReal (meetDist p q hp hq) + 1 :=
  ⟨entropy_meetDist_le_sInf hp hq, sInf_entropy_isoentropyCouplingSet_le_meetDist_add_one hp hq⟩

/-- Attained-minimizer form of the Cicalese–Gargano–Vaccaro bounds (Remark 1.2, Eq. `(1.7)`):
there exists a minimizer $\hat{P} \in \mathcal{C}_e(\mathbf{p}, \mathbf{q})$ with
$H(\mathbf{p} \wedge \mathbf{q}) \le H(\hat{P}) =
\inf_{P \in \mathcal{C}_e(\mathbf{p}, \mathbf{q})} H(P) \le H(\mathbf{p} \wedge \mathbf{q}) + 1$. -/
theorem exists_isMinOn_isoentropyCouplingSet_entropy_meetDist_bounds
    {n : ℕ} {p q : PMF (Fin n)} (hp : IsIsoentropy p) (hq : IsIsoentropy q) :
    ∃ Phat ∈ IsoentropyCouplingSet p q,
      (∀ P ∈ IsoentropyCouplingSet p q,
        InformationTheory.pmfShannonEntropyReal Phat ≤
          InformationTheory.pmfShannonEntropyReal P) ∧
      InformationTheory.pmfShannonEntropyReal (meetDist p q hp hq) ≤
        InformationTheory.pmfShannonEntropyReal Phat ∧
      InformationTheory.pmfShannonEntropyReal Phat =
        sInf (InformationTheory.pmfShannonEntropyReal '' IsoentropyCouplingSet p q) ∧
      InformationTheory.pmfShannonEntropyReal Phat ≤
        InformationTheory.pmfShannonEntropyReal (meetDist p q hp hq) + 1 := by
  obtain ⟨Phat, hPhat, hmin⟩ := exists_isMinOn_isoentropyCouplingSet p q
  have heq := (isMinOn_isoentropyCouplingSet_iff_eq_sInf hPhat).1 hmin
  obtain ⟨hlo, hhi⟩ := entropy_meetDist_bounds hp hq
  exact ⟨Phat, hPhat, hmin, hlo.trans_eq heq.symm, heq, heq.trans_le hhi⟩

end UpperBound

end Papers.arxiv_2206_03676

end
