module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludwig Frank,
   "Moment Generating Stirling Numbers and Applications", arXiv:2206.08837,
   https://arxiv.org/abs/2206.08837. Original paper copyright (c) 2022 Ludwig Frank,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2206_08837.MarkovChainPassage

/-!
# Discrete-Time Markov Chains: Multi-Step Renewal Convolutions

Discrete-time renewal convolution laws for the $k$-th recurrence time $\mathcal{R}_k$ and $k$-th
first-passage time $\mathcal{N}_k$ in a block-partitioned discrete-time Markov chain
(Ludwig Frank, *Moment Generating Stirling Numbers and Applications*, `arXiv:2206.08837`,
Section 3, line 629).

## Main declarations

- `recurrenceLeftProb_add_one`: $P(\mathcal{R}_{k+1} = n) = \sum_{s=0}^{n}
  P(\mathcal{R}_k = s) \cdot P(\mathcal{R}_1 = n - s)$ for $k \ge 1$.
- `passageRightProb_add_one`: $P(\mathcal{N}_{k+1} = n) = \sum_{s=0}^{n}
  P(\mathcal{N}_1 = s) \cdot P(\overline{\mathcal{R}}_k = n - s)$ for $k \ge 1$.

## Source correspondence

Source file: `main.tex`, Section 3 (line 629:
$\mathcal{R}_k = \mathcal{R}_{k-1} + \mathcal{R}_1$ and
$\mathcal{N}_k = \mathcal{N}_1 + \overline{\mathcal{R}}_{k-1}$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_08837

open scoped Finset
open MeasureTheory ProbabilityTheory Matrix

section RenewalConvolution

variable {M M' : Type*} [Fintype M] [Fintype M'] [DecidableEq M] [DecidableEq M']

private def finPrefixCount (p : M ⊕ M' → Bool) {m : ℕ}
    (w : Fin (m + 1) → M ⊕ M') (a : ℕ) : ℕ :=
  #{u ∈ Finset.Icc 1 a | if hu : u ≤ m then p (w ⟨u, Nat.lt_succ_of_le hu⟩) else false}

omit [Fintype M] [Fintype M'] [DecidableEq M] [DecidableEq M'] in
private lemma finPrefixCount_eq_card_Icc (p : M ⊕ M' → Bool) {m : ℕ}
    (w : Fin (m + 1) → M ⊕ M') (ω : ℕ → M ⊕ M')
    (hω : ∀ u (hu : u ≤ m), ω u = w ⟨u, Nat.lt_succ_of_le hu⟩) {a : ℕ} (ha : a ≤ m) :
    finPrefixCount p w a = #{u ∈ Finset.Icc 1 a | p (ω u)} := by
  simp only [finPrefixCount]
  congr 1; ext u
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine and_congr_right fun hu ↦ ?_
  have hum : u ≤ m := hu.2.trans ha
  rw [dite_eq_left_of_eq_true (eq_true hum), hω u hum]

private lemma visitCountLeft_eq_add_shift {M M' : Type*} (ω : ℕ → M ⊕ M') (s u : ℕ) :
    visitCountLeft ω (s + u) = visitCountLeft ω s + visitCountLeft (fun t ↦ ω (s + t)) u := by
  induction u with
  | zero => simp [visitCountLeft_def]
  | succ u ih =>
    have h1 : Finset.Icc 1 (s + (u + 1)) = insert (s + u + 1) (Finset.Icc 1 (s + u)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc 1 (u + 1) = insert (u + 1) (Finset.Icc 1 u) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : s + u + 1 ∉ {t ∈ Finset.Icc 1 (s + u) | (ω t).isLeft = true} := by simp
    have hnot2 : u + 1 ∉ {x ∈ Finset.Icc 1 u | (ω (s + x)).isLeft = true} := by simp
    simp only [visitCountLeft_def] at ih ⊢
    rw [h1, h2, Finset.filter_insert, Finset.filter_insert]
    by_cases hp : (ω (s + (u + 1))).isLeft = true
    · have hp' : (ω (s + u + 1)).isLeft = true := by rwa [show s + u + 1 = s + (u + 1) by omega]
      simp only [hp', hp, ↓reduceIte, Finset.card_insert_of_notMem hnot1,
        Finset.card_insert_of_notMem hnot2, ih]
      omega
    · have hp' : ¬(ω (s + u + 1)).isLeft = true := by
        rwa [show s + u + 1 = s + (u + 1) by omega]
      simp only [hp', hp, Bool.false_eq_true, ↓reduceIte, ih]

private lemma visitCountLeft_succ_le {M M' : Type*} (ω : ℕ → M ⊕ M') (t : ℕ) :
    visitCountLeft ω (t + 1) ≤ visitCountLeft ω t + 1 := by
  have h := visitCountLeft_eq_add_shift ω t 1
  have h1 : visitCountLeft (fun r ↦ ω (t + r)) 1 ≤ 1 := by
    simp only [visitCountLeft_def, Finset.Icc_self]
    exact (Finset.card_filter_le _ _).trans (by simp)
  omega

private lemma exists_first_visitCountLeft {M M' : Type*} (ω : ℕ → M ⊕ M') {n k : ℕ}
    (hk : 1 ≤ k) (hge : k ≤ visitCountLeft ω n) :
    ∃ s ≤ n, visitCountLeft ω s = k ∧ ∀ t < s, visitCountLeft ω t < k := by
  classical
  have hex : ∃ s ≤ n, k ≤ visitCountLeft ω s := ⟨n, le_rfl, hge⟩
  let s := Nat.find hex
  have hs_spec : s ≤ n ∧ k ≤ visitCountLeft ω s := Nat.find_spec hex
  have hs_min : ∀ t < s, ¬(t ≤ n ∧ k ≤ visitCountLeft ω t) := fun t ht ↦ Nat.find_min hex ht
  have hs_pos : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    have hv0 : visitCountLeft ω 0 = 0 := by simp [visitCountLeft_def]
    have h2 : k ≤ visitCountLeft ω s := hs_spec.2
    rw [hs0, hv0] at h2
    omega
  have hlt_prev : visitCountLeft ω (s - 1) < k := by
    by_contra hge_prev
    exact hs_min (s - 1) (by omega) ⟨by omega, by omega⟩
  have hstep := visitCountLeft_succ_le ω (s - 1)
  rw [show s - 1 + 1 = s by omega] at hstep
  refine ⟨s, hs_spec.1, by omega, fun t ht ↦ ?_⟩
  by_contra hge_t
  exact hs_min t ht ⟨by omega, by omega⟩

private lemma prod_fin_split {α : Type*} [CommMonoid α] {s m : ℕ} (f : ℕ → α) :
    (∏ t : Fin (s + m), f t.1) =
      (∏ t : Fin s, f t.1) * ∏ t : Fin m, f (s + t.1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    conv_lhs => rw [← add_assoc, Fin.prod_univ_castSucc]
    conv_rhs => rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, mul_assoc]

private lemma cylinder_split_real (P : Matrix (M ⊕ M') (M ⊕ M') ℝ)
    (hP : IsStochasticMatrix P) (x₀ z y : M ⊕ M') (s m : ℕ)
    (S₁ : Finset (Fin (s + 1) → M ⊕ M')) (S₂ : Finset (Fin (m + 1) → M ⊕ M'))
    (hS₁ : ∀ w₁ ∈ S₁, w₁ 0 = x₀ ∧ w₁ (Fin.last s) = z)
    (hS₂ : ∀ w₂ ∈ S₂, w₂ 0 = z ∧ w₂ (Fin.last m) = y)
    (S : Finset (Fin (s + m + 1) → M ⊕ M'))
    (hS : ∀ w : Fin (s + m + 1) → M ⊕ M',
      w ∈ S ↔ (fun t : Fin (s + 1) ↦ w ⟨t.1, by omega⟩) ∈ S₁ ∧
        (fun t : Fin (m + 1) ↦ w ⟨s + t.1, by omega⟩) ∈ S₂) :
    (∑ w ∈ S, (if w 0 = x₀ then (1 : ℝ) else 0) *
        ∏ t : Fin (s + m), P (w t.castSucc) (w t.succ)) =
      (∑ w₁ ∈ S₁, (if w₁ 0 = x₀ then (1 : ℝ) else 0) *
          ∏ t : Fin s, P (w₁ t.castSucc) (w₁ t.succ)) *
        (∑ w₂ ∈ S₂, (if w₂ 0 = z then (1 : ℝ) else 0) *
          ∏ t : Fin m, P (w₂ t.castSucc) (w₂ t.succ)) := by
  classical
  have _ := hP
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  let glue : (Fin (s + 1) → M ⊕ M') × (Fin (m + 1) → M ⊕ M') →
      (Fin (s + m + 1) → M ⊕ M') := fun p t ↦
    if h : t.1 ≤ s then p.1 ⟨t.1, Nat.lt_succ_of_le h⟩
    else p.2 ⟨t.1 - s, by omega⟩
  symm
  refine Finset.sum_nbij' glue
    (fun w ↦ (fun t : Fin (s + 1) ↦ w ⟨t.1, by omega⟩,
      fun t : Fin (m + 1) ↦ w ⟨s + t.1, by omega⟩))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨w₁, w₂⟩ hp
    have hp' := Finset.mem_product.mp hp
    rcases hp' with ⟨hw₁, hw₂⟩
    have h1 := hS₁ w₁ hw₁
    have h2 := hS₂ w₂ hw₂
    rw [hS]
    refine ⟨?_, ?_⟩
    · convert hw₁ using 1; ext t; dsimp only [glue]
      rw [dite_eq_left_of_eq_true (eq_true (Nat.lt_succ_iff.mp t.2))]
    · convert hw₂ using 1; ext t
      dsimp only [glue]
      rcases Nat.eq_zero_or_pos t.1 with ht0 | htpos
      · have hle : s + t.1 ≤ s := by omega
        rw [dite_eq_left_of_eq_true (eq_true hle)]
        have hlast : (⟨s + t.1, Nat.lt_succ_of_le hle⟩ : Fin (s + 1)) = Fin.last s := by
          ext; simp [ht0]
        have hzero : t = 0 := by ext; simp [ht0]
        rw [hlast, h1.2, hzero, h2.1]
      · rw [dite_eq_right_of_eq_false (eq_false (by omega))]; congr 1; ext; dsimp; omega
  · intro w hw; exact Finset.mem_product.mpr ((hS w).mp hw)
  · rintro ⟨w₁, w₂⟩ hp
    have hp' := Finset.mem_product.mp hp
    rcases hp' with ⟨hw₁, hw₂⟩
    have h1 := hS₁ w₁ hw₁
    have h2 := hS₂ w₂ hw₂
    refine Prod.ext (funext fun t ↦ ?_) (funext fun t ↦ ?_)
    · dsimp only [glue]; rw [dite_eq_left_of_eq_true (eq_true (Nat.lt_succ_iff.mp t.2))]
    · dsimp only [glue]
      rcases Nat.eq_zero_or_pos t.1 with ht0 | htpos
      · have hle : s + t.1 ≤ s := by omega
        rw [dite_eq_left_of_eq_true (eq_true hle)]
        have hlast : (⟨s + t.1, Nat.lt_succ_of_le hle⟩ : Fin (s + 1)) = Fin.last s := by
          ext; simp [ht0]
        have hzero : t = 0 := by ext; simp [ht0]
        rw [hlast, h1.2, hzero, h2.1]
      · rw [dite_eq_right_of_eq_false (eq_false (by omega))]; congr 1; ext; dsimp; omega
  · intro w _
    ext t
    dsimp only [glue]
    by_cases hle : t.1 ≤ s
    · rw [dite_eq_left_of_eq_true (eq_true hle)]
    · rw [dite_eq_right_of_eq_false (eq_false hle)]; congr 1; ext; dsimp; omega
  · rintro ⟨w₁, w₂⟩ hp
    have hp' := Finset.mem_product.mp hp
    rcases hp' with ⟨hw₁, hw₂⟩
    have h1 := hS₁ w₁ hw₁
    have h2 := hS₂ w₂ hw₂
    have hg0 : glue (w₁, w₂) 0 = x₀ := by
      have hle0 : (0 : Fin (s + m + 1)).1 ≤ s := Nat.zero_le s
      dsimp only [glue]; rw [dite_eq_left_of_eq_true (eq_true hle0)]; exact h1.1
    simp only [hg0, h1.1, h2.1, ↓reduceIte, one_mul]
    have hLHS : (∏ t : Fin (s + m), P (glue (w₁, w₂) t.castSucc) (glue (w₁, w₂) t.succ)) =
        ∏ t : Fin (s + m), if h : t.1 < s + m then
          P (glue (w₁, w₂) ⟨t.1, by omega⟩) (glue (w₁, w₂) ⟨t.1 + 1, by omega⟩) else 1 :=
      Finset.prod_congr rfl fun t _ ↦ by
        rw [dite_eq_left_of_eq_true (eq_true t.2)]; rfl
    rw [hLHS, prod_fin_split
      (fun t ↦ if h : t < s + m then
        P (glue (w₁, w₂) ⟨t, by omega⟩) (glue (w₁, w₂) ⟨t + 1, by omega⟩) else 1)]
    congr 1
    · refine Finset.prod_congr rfl fun t _ ↦ ?_
      have hlt : t.1 < s + m := by omega
      rw [dite_eq_left_of_eq_true (eq_true hlt)]
      have ha : glue (w₁, w₂) ⟨t.1, by omega⟩ = w₁ t.castSucc := by
        dsimp only [glue]
        rw [dite_eq_left_of_eq_true (eq_true (Nat.le_of_lt t.2))]; rfl
      have hb : glue (w₁, w₂) ⟨t.1 + 1, by omega⟩ = w₁ t.succ := by
        dsimp only [glue]; rw [dite_eq_left_of_eq_true (eq_true (Nat.succ_le_of_lt t.2))]; rfl
      rw [ha, hb]
    · refine Finset.prod_congr rfl fun t _ ↦ ?_
      have hlt : s + t.1 < s + m := by omega
      rw [dite_eq_left_of_eq_true (eq_true hlt)]
      have ha : glue (w₁, w₂) ⟨s + t.1, by omega⟩ = w₂ t.castSucc := by
        dsimp only [glue]
        rcases Nat.eq_zero_or_pos t.1 with ht0 | htpos
        · have hle : s + t.1 ≤ s := by omega
          rw [dite_eq_left_of_eq_true (eq_true hle)]
          have hlast : (⟨s + t.1, Nat.lt_succ_of_le hle⟩ : Fin (s + 1)) = Fin.last s := by
            ext; simp [ht0]
          have hzero : t.castSucc = 0 := by ext; simp [ht0]
          rw [hlast, h1.2, hzero, h2.1]
        · rw [dite_eq_right_of_eq_false (eq_false (by omega))]; congr 1; ext; dsimp; omega
      have hb : glue (w₁, w₂) ⟨s + t.1 + 1, by omega⟩ = w₂ t.succ := by
        dsimp only [glue]
        rw [dite_eq_right_of_eq_false (eq_false (by omega))]; congr 1; ext; dsimp; omega
      rw [ha, hb]

omit [DecidableEq M] [DecidableEq M'] in
/-- Discrete-time renewal convolution for the $k$-th recurrence time: for $k \ge 1$ and $n \ge 0$,
$P(\mathcal{R}_{k+1} = n) = \sum_{s=0}^{n} P(\mathcal{R}_k = s) \cdot P(\mathcal{R}_1 = n - s)$. -/
theorem recurrenceLeftProb_add_one (P : Matrix (M ⊕ M') (M ⊕ M') ℝ)
    (hP : IsStochasticMatrix P) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    recurrenceLeftProb P hP (k + 1) n =
      ∑ s ∈ Finset.range (n + 1),
        recurrenceLeftProb P hP k s * recurrenceLeftProb P hP 1 (n - s) := by
  classical
  let : MeasurableSpace (M ⊕ M') := ⊤
  have hsing : MeasurableSingletonClass (M ⊕ M') := ⟨fun _ ↦ trivial⟩
  have hmk : IsMarkovKernel (blockMarkovKernel P) := isMarkovKernel_blockMarkovKernel hP
  ext i j
  simp only [recurrenceLeftProb_apply, Matrix.sum_apply, Matrix.mul_apply]
  let S (r m : ℕ) (x y : M) : Finset (Fin (m + 1) → M ⊕ M') :=
    Finset.univ.filter fun w ↦
      w 0 = Sum.inl x ∧ 1 ≤ m ∧
        finPrefixCount Sum.isLeft w m = r ∧
        (∀ t ∈ Finset.Ico 1 m, finPrefixCount Sum.isLeft w t < r) ∧
        w ⟨m, Nat.lt_succ_self m⟩ = Sum.inl y
  have hprob (r m : ℕ) (x y : M) :
      (TauCeti.Probability.markovChainLaw (Measure.dirac (Sum.inl x))
        (blockMarkovKernel P)).real (recurrenceLeftEvent r m y) =
      ∑ w ∈ S r m x y, (if w 0 = Sum.inl x then (1 : ℝ) else 0) *
        ∏ t : Fin m, P (w t.castSucc) (w t.succ) := by
    have hev : recurrenceLeftEvent (M := M) (M' := M') r m y ∩ {ω | ω 0 = Sum.inl x} =
        {ω | (fun t : Fin (m + 1) ↦ ω t.1) ∈ S r m x y} := by
      ext ω
      have hcnt_m : finPrefixCount Sum.isLeft (fun t : Fin (m + 1) ↦ ω t.1) m =
          visitCountLeft ω m :=
        finPrefixCount_eq_card_Icc Sum.isLeft _ ω (fun _ _ ↦ rfl) le_rfl
      have hcnt_t : ∀ t ∈ Finset.Ico 1 m,
          finPrefixCount Sum.isLeft (fun s : Fin (m + 1) ↦ ω s.1) t = visitCountLeft ω t :=
        fun t ht ↦ finPrefixCount_eq_card_Icc Sum.isLeft _ ω (fun _ _ ↦ rfl)
          (by have := (Finset.mem_Ico.mp ht).2; omega)
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, recurrenceLeftEvent_def,
        S, Finset.mem_filter, Finset.mem_univ, true_and, hcnt_m]
      refine ⟨fun ⟨⟨hm1, hc, hlt, hlast⟩, h0⟩ ↦ ⟨h0, hm1, hc, fun t ht ↦ ?_, hlast⟩,
        fun ⟨h0, hm1, hc, hlt, hlast⟩ ↦ ⟨⟨hm1, hc, fun t ht ↦ ?_, hlast⟩, h0⟩⟩
      · rw [hcnt_t t ht]; exact hlt t ht
      · rw [← hcnt_t t ht]; exact hlt t ht
    rw [markovChainLaw_real_inter_start P (Sum.inl x), hev,
      markovChainLaw_cylinder_real P hP (Sum.inl x) m (S r m x y)]
  rw [hprob (k + 1) n i j]
  simp_rw [hprob k _ i _, hprob 1 _ _ j]
  rw [Finset.sum_comm]
  let isSplitL (s : ℕ) (l : M) (w : Fin (n + 1) → M ⊕ M') : Prop :=
    if hsn : s ≤ n then
      (fun t : Fin (s + 1) ↦
        w ⟨t.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp t.2) hsn)⟩) ∈ S k s i l ∧
      (fun t : Fin (n - s + 1) ↦
        w ⟨s + t.1, by have := Nat.lt_succ_iff.mp t.2; omega⟩) ∈ S 1 (n - s) l j
    else False
  have hdisj : (S (k + 1) n i j : Set (Fin (n + 1) → M ⊕ M')) =
      ⋃ s ∈ Finset.range (n + 1), ⋃ l : M, {w | isSplitL s l w} := by
    ext w
    simp only [Finset.mem_coe, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_range]
    constructor
    · intro hw
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases hw with ⟨hw0, hn1, hcnt, hlt, hwlast⟩
      let ω : ℕ → M ⊕ M' := fun t ↦
        if ht : t ≤ n then w ⟨t, Nat.lt_succ_of_le ht⟩ else Sum.inl j
      have hvc : ∀ m ≤ n, visitCountLeft ω m = finPrefixCount Sum.isLeft w m := fun m hm ↦
        (finPrefixCount_eq_card_Icc Sum.isLeft w ω
          (fun u hu ↦ dite_eq_left_of_eq_true (eq_true hu)) hm).symm
      have hge : k ≤ visitCountLeft ω n := by rw [hvc n le_rfl]; omega
      obtain ⟨s, hsn, hvs, hlt_s⟩ := exists_first_visitCountLeft ω hk hge
      have hs1 : 1 ≤ s := by
        by_contra h0; have : s = 0 := by omega
        subst this; simp [visitCountLeft_def] at hvs; omega
      have hsn_lt : s < n := by
        by_contra hge_n; have hsn_eq : s = n := by omega
        rw [hsn_eq, hvc n le_rfl] at hvs; omega
      have hleft_s : (w ⟨s, by omega⟩).isLeft = true := by
        have hprev := hlt_s (s - 1) (by omega)
        have hIcc : Finset.Icc 1 s = insert s (Finset.Icc 1 (s - 1)) := by
          ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        simp only [visitCountLeft_def] at hvs hprev
        rw [hIcc, Finset.filter_insert] at hvs
        split_ifs at hvs with hst
        · simpa [ω, dite_eq_left_of_eq_true (eq_true hsn)] using hst
        · omega
      cases hws : w ⟨s, by omega⟩ with
      | inr y => simp [hws] at hleft_s
      | inl l =>
        refine ⟨s, by omega, l, ?_⟩
        simp only [isSplitL, dite_eq_left_of_eq_true (eq_true hsn), S, Finset.mem_filter,
          Finset.mem_univ, true_and]
        have hpre_vc : ∀ u ≤ s,
            finPrefixCount Sum.isLeft
              (fun t : Fin (s + 1) ↦
                w ⟨t.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp t.2) hsn)⟩) u =
              visitCountLeft ω u := fun u hu ↦
          finPrefixCount_eq_card_Icc Sum.isLeft _ ω
            (fun r hr ↦ dite_eq_left_of_eq_true (eq_true (hr.trans hsn))) hu
        have hshift_vc : ∀ u ≤ n - s,
            finPrefixCount Sum.isLeft
              (fun t : Fin (n - s + 1) ↦
                w ⟨s + t.1, by have := Nat.lt_succ_iff.mp t.2; omega⟩) u =
              visitCountLeft ω (s + u) - visitCountLeft ω s := by
          intro u hu
          rw [visitCountLeft_eq_add_shift ω s u, Nat.add_sub_cancel_left]
          exact finPrefixCount_eq_card_Icc Sum.isLeft _ (fun r ↦ ω (s + r))
            (fun r hr ↦ dite_eq_left_of_eq_true (eq_true (by omega : s + r ≤ n))) hu
        refine ⟨⟨hw0, hs1, ?_, fun t ht ↦ ?_, hws⟩, ⟨hws, by omega, ?_, fun u hu ↦ ?_, ?_⟩⟩
        · rw [hpre_vc s le_rfl]; exact hvs
        · have ht_lt : t < s := (Finset.mem_Ico.mp ht).2
          rw [hpre_vc t (by omega)]; exact hlt_s t ht_lt
        · rw [hshift_vc (n - s) le_rfl, show s + (n - s) = n by omega, hvc n le_rfl, hvs]
          omega
        · have hu_lt : u < n - s := (Finset.mem_Ico.mp hu).2
          rw [hshift_vc u (by omega), hvs]
          have hsu := hlt (s + u) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          rw [← hvc (s + u) (by omega)] at hsu
          omega
        · convert hwlast using 2; ext; dsimp; omega
    · rintro ⟨s, hs_rng, l, hsp⟩
      have hsn : s ≤ n := Nat.lt_succ_iff.mp hs_rng
      simp only [isSplitL, dite_eq_left_of_eq_true (eq_true hsn), S, Finset.mem_filter,
        Finset.mem_univ, true_and] at hsp ⊢
      rcases hsp with ⟨⟨hw0, hs1, hcnt1, hlt1, hws⟩, ⟨_, hns1, hcnt2, hlt2, hwlast⟩⟩
      let ω : ℕ → M ⊕ M' := fun t ↦
        if ht : t ≤ n then w ⟨t, Nat.lt_succ_of_le ht⟩ else Sum.inl j
      have hvc : ∀ m ≤ n, finPrefixCount Sum.isLeft w m = visitCountLeft ω m := fun m hm ↦
        finPrefixCount_eq_card_Icc Sum.isLeft w ω
          (fun r hr ↦ dite_eq_left_of_eq_true (eq_true hr)) hm
      have hvc_pre : ∀ u ≤ s,
          finPrefixCount Sum.isLeft
            (fun r : Fin (s + 1) ↦
              w ⟨r.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp r.2) hsn)⟩) u =
            visitCountLeft ω u := fun u hu ↦
        finPrefixCount_eq_card_Icc Sum.isLeft _ ω
          (fun r hr ↦ dite_eq_left_of_eq_true (eq_true (hr.trans hsn))) hu
      have hvc2 : ∀ u ≤ n - s,
          finPrefixCount Sum.isLeft
            (fun t : Fin (n - s + 1) ↦
              w ⟨s + t.1, by have := Nat.lt_succ_iff.mp t.2; omega⟩) u =
            visitCountLeft ω (s + u) - visitCountLeft ω s := by
        intro u hu
        rw [visitCountLeft_eq_add_shift ω s u, Nat.add_sub_cancel_left]
        exact finPrefixCount_eq_card_Icc Sum.isLeft _ (fun r ↦ ω (s + r))
          (fun r hr ↦ dite_eq_left_of_eq_true (eq_true (by omega : s + r ≤ n))) hu
      have hvs_eq : visitCountLeft ω s = k := by rw [← hvc_pre s le_rfl]; exact hcnt1
      refine ⟨hw0, by omega, ?_, fun t ht ↦ ?_, ?_⟩
      · rw [hvc n le_rfl]
        have h := hvc2 (n - s) le_rfl
        rw [show s + (n - s) = n by omega] at h
        omega
      · rcases Finset.mem_Ico.mp ht with ⟨ht1, htn⟩
        rw [hvc t (by omega)]
        by_cases hts : t < s
        · have hlt_t := hlt1 t (Finset.mem_Ico.mpr ⟨ht1, hts⟩)
          rw [hvc_pre t (by omega)] at hlt_t
          omega
        · by_cases heq : t = s
          · subst heq; omega
          · have hu : t - s ∈ Finset.Ico 1 (n - s) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            have h := hvc2 (t - s) (by omega)
            rw [show s + (t - s) = t by omega] at h
            have hlt_u := hlt2 (t - s) hu
            omega
      · convert hwlast using 2; ext; dsimp; omega
  let part : Finset (Fin (n + 1) → M ⊕ M') :=
    (Finset.range (n + 1)).biUnion fun s ↦ Finset.univ.biUnion fun l : M ↦
      Finset.univ.filter fun w ↦ isSplitL s l w
  have hSpart : S (k + 1) n i j = part := by
    ext w
    have hmem := Set.ext_iff.mp hdisj w
    simpa [part] using hmem
  rw [hSpart, Finset.sum_biUnion]
  · conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr (M := ℝ) rfl fun s hs ↦ ?_
    have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr (M := ℝ) rfl fun l _ ↦ ?_
      let m := n - s
      have hn_eq : s + m = n := Nat.add_sub_of_le hsn
      let S' : Finset (Fin (s + m + 1) → M ⊕ M') :=
        Finset.univ.filter fun w' ↦
          (fun t : Fin (s + 1) ↦ w' ⟨t.1, by omega⟩) ∈ S k s i l ∧
          (fun t : Fin (m + 1) ↦ w' ⟨s + t.1, by omega⟩) ∈ S 1 m l j
      have hreindex :
          (∑ w ∈ Finset.univ.filter (fun w ↦ isSplitL s l w),
              (if w 0 = Sum.inl i then (1 : ℝ) else 0) *
                ∏ t : Fin n, P (w t.castSucc) (w t.succ)) =
            ∑ w' ∈ S',
              (if w' 0 = Sum.inl i then (1 : ℝ) else 0) *
                ∏ t : Fin (s + m), P (w' t.castSucc) (w' t.succ) := by
        refine Finset.sum_nbij'
          (fun w (t : Fin (s + m + 1)) ↦ w ⟨t.1, by omega⟩)
          (fun w' (t : Fin (n + 1)) ↦ w' ⟨t.1, by omega⟩)
          ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun w _ ↦ ?_)
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, isSplitL,
            dite_eq_left_of_eq_true (eq_true hsn)] at hw
          simpa [S', m] using hw
        · intro w' hw'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, isSplitL,
            dite_eq_left_of_eq_true (eq_true hsn), S', m] at hw' ⊢
          exact hw'
        · congr 1
          refine Finset.prod_nbij'
            (fun t : Fin n ↦ (⟨t.1, by omega⟩ : Fin (s + m)))
            (fun t : Fin (s + m) ↦ (⟨t.1, by omega⟩ : Fin n))
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      rw [hreindex]
      exact cylinder_split_real P hP (Sum.inl i) (Sum.inl l) (Sum.inl j) s m
        (S k s i l) (S 1 m l j)
        (fun w₁ hw₁ ↦ by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁
          exact ⟨hw₁.1, hw₁.2.2.2.2⟩)
        (fun w₂ hw₂ ↦ by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw₂
          exact ⟨hw₂.1, hw₂.2.2.2.2⟩)
        S' (fun w' ↦ by simp [S'])
    · intro l₁ _ l₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isSplitL,
        dite_eq_left_of_eq_true (eq_true hsn), S] at hw₁ hw₂
      exact hne (Sum.inl.inj (hw₁.1.2.2.2.2.symm.trans hw₂.1.2.2.2.2))
  · intro s₁ hs₁ s₂ hs₂ hne
    have hs₁_le : s₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₁)
    have hs₂_le : s₂ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₂)
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, isSplitL,
      dite_eq_left_of_eq_true (eq_true hs₁_le), dite_eq_left_of_eq_true (eq_true hs₂_le),
      S] at hw₁ hw₂
    rcases hw₁ with ⟨l₁, ⟨_, hs₁_pos, hcnt₁, hlt₁, _⟩, _⟩
    rcases hw₂ with ⟨l₂, ⟨_, hs₂_pos, hcnt₂, hlt₂, _⟩, _⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsame : finPrefixCount Sum.isLeft
            (fun t : Fin (s₁ + 1) ↦ w ⟨t.1, by omega⟩) s₁ =
          finPrefixCount Sum.isLeft
            (fun t : Fin (s₂ + 1) ↦ w ⟨t.1, by omega⟩) s₁ := by
        rw [finPrefixCount_eq_card_Icc Sum.isLeft _
            (fun u ↦ if hu : u ≤ n then w ⟨u, by omega⟩ else Sum.inl i)
            (fun u hu ↦ by simp [(by omega : u ≤ n)]) le_rfl,
          finPrefixCount_eq_card_Icc Sum.isLeft _
            (fun u ↦ if hu : u ≤ n then w ⟨u, by omega⟩ else Sum.inl i)
            (fun u hu ↦ by simp [(by omega : u ≤ n)]) (by omega)]
      have h := hlt₂ s₁ (Finset.mem_Ico.mpr ⟨hs₁_pos, hlt⟩)
      rw [hsame] at hcnt₁; omega
    · have hsame2 : finPrefixCount Sum.isLeft
            (fun t : Fin (s₂ + 1) ↦ w ⟨t.1, by omega⟩) s₂ =
          finPrefixCount Sum.isLeft
            (fun t : Fin (s₁ + 1) ↦ w ⟨t.1, by omega⟩) s₂ := by
        rw [finPrefixCount_eq_card_Icc Sum.isLeft _
            (fun u ↦ if hu : u ≤ n then w ⟨u, by omega⟩ else Sum.inl i)
            (fun u hu ↦ by simp [(by omega : u ≤ n)]) le_rfl,
          finPrefixCount_eq_card_Icc Sum.isLeft _
            (fun u ↦ if hu : u ≤ n then w ⟨u, by omega⟩ else Sum.inl i)
            (fun u hu ↦ by simp [(by omega : u ≤ n)]) (by omega)]
      have h := hlt₁ s₂ (Finset.mem_Ico.mpr ⟨hs₂_pos, hgt⟩)
      rw [hsame2] at hcnt₂; omega

omit [DecidableEq M] [DecidableEq M'] in
/-- Discrete-time renewal convolution for the $k$-th first passage time: for $k \ge 1$ and
$n \ge 0$, $P(\mathcal{N}_{k+1} = n) = \sum_{s=0}^{n} P(\mathcal{N}_1 = s) \cdot
P(\overline{\mathcal{R}}_k = n - s)$. -/
theorem passageRightProb_add_one
    (P : Matrix (M ⊕ M') (M ⊕ M') ℝ)
    (hP : IsStochasticMatrix P) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    passageRightProb P hP (k + 1) n =
      ∑ s ∈ Finset.range (n + 1),
        passageRightProb P hP 1 s * recurrenceRightProb P hP k (n - s) := by
  classical
  let : MeasurableSpace (M ⊕ M') := ⊤
  have hsing : MeasurableSingletonClass (M ⊕ M') := ⟨fun _ ↦ trivial⟩
  have hmk : IsMarkovKernel (blockMarkovKernel P) := isMarkovKernel_blockMarkovKernel hP
  ext i j
  simp only [passageRightProb_apply, Matrix.sum_apply, Matrix.mul_apply]
  let SN (r m : ℕ) (x : M) (y : M') : Finset (Fin (m + 1) → M ⊕ M') :=
    Finset.univ.filter fun w ↦
      w 0 = Sum.inl x ∧ 1 ≤ m ∧
        finPrefixCount Sum.isRight w m = r ∧
        (∀ t ∈ Finset.Ico 1 m, finPrefixCount Sum.isRight w t < r) ∧
        w ⟨m, Nat.lt_succ_self m⟩ = Sum.inr y
  let SR (r m : ℕ) (y₁ y₂ : M') : Finset (Fin (m + 1) → M ⊕ M') :=
    Finset.univ.filter fun w ↦
      w 0 = Sum.inr y₁ ∧ 1 ≤ m ∧
        finPrefixCount Sum.isRight w m = r ∧
        (∀ t ∈ Finset.Ico 1 m, finPrefixCount Sum.isRight w t < r) ∧
        w ⟨m, Nat.lt_succ_self m⟩ = Sum.inr y₂
  have hprobN (r m : ℕ) (x : M) (y : M') :
      (TauCeti.Probability.markovChainLaw (Measure.dirac (Sum.inl x))
        (blockMarkovKernel P)).real (passageRightEvent r m y) =
      ∑ w ∈ SN r m x y, (if w 0 = Sum.inl x then (1 : ℝ) else 0) *
        ∏ t : Fin m, P (w t.castSucc) (w t.succ) := by
    have hev : passageRightEvent (M := M) (M' := M') r m y ∩ {ω | ω 0 = Sum.inl x} =
        {ω | (fun t : Fin (m + 1) ↦ ω t.1) ∈ SN r m x y} := by
      ext ω
      have hcnt_m : finPrefixCount Sum.isRight (fun t : Fin (m + 1) ↦ ω t.1) m =
          visitCountRight ω m :=
        finPrefixCount_eq_card_Icc Sum.isRight _ ω (fun _ _ ↦ rfl) le_rfl
      have hcnt_t : ∀ t ∈ Finset.Ico 1 m,
          finPrefixCount Sum.isRight (fun s : Fin (m + 1) ↦ ω s.1) t = visitCountRight ω t :=
        fun t ht ↦ finPrefixCount_eq_card_Icc Sum.isRight _ ω (fun _ _ ↦ rfl)
          (by have := (Finset.mem_Ico.mp ht).2; omega)
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, passageRightEvent_def,
        SN, Finset.mem_filter, Finset.mem_univ, true_and, hcnt_m]
      refine ⟨fun ⟨⟨hm1, hc, hlt, hlast⟩, h0⟩ ↦ ⟨h0, hm1, hc, fun t ht ↦ ?_, hlast⟩,
        fun ⟨h0, hm1, hc, hlt, hlast⟩ ↦ ⟨⟨hm1, hc, fun t ht ↦ ?_, hlast⟩, h0⟩⟩
      · rw [hcnt_t t ht]; exact hlt t ht
      · rw [← hcnt_t t ht]; exact hlt t ht
    rw [markovChainLaw_real_inter_start P (Sum.inl x), hev,
      markovChainLaw_cylinder_real P hP (Sum.inl x) m (SN r m x y)]
  have hprobR (r m : ℕ) (y₁ y₂ : M') :
      recurrenceRightProb P hP r m y₁ y₂ =
      ∑ w ∈ SR r m y₁ y₂, (if w 0 = Sum.inr y₁ then (1 : ℝ) else 0) *
        ∏ t : Fin m, P (w t.castSucc) (w t.succ) := by
    let P' := P.submatrix Sum.swap Sum.swap
    have hswap_stoch : IsStochasticMatrix P' :=
      ⟨fun x y ↦ hP.nonneg _ _, fun x ↦ by
        simpa [P', Matrix.submatrix_apply, Fintype.sum_sum_type, add_comm] using
          hP.row_sum (Sum.swap x)⟩
    change recurrenceLeftProb P' hswap_stoch r m y₁ y₂ = _
    simp only [recurrenceLeftProb_apply]
    have hev : recurrenceLeftEvent (M := M') (M' := M) r m y₂ ∩ {ω | ω 0 = Sum.inl y₁} =
        {ω | (fun t : Fin (m + 1) ↦ ω t.1) ∈
          Finset.univ.filter fun w : Fin (m + 1) → M' ⊕ M ↦
            (fun t ↦ Sum.swap (w t)) ∈ SR r m y₁ y₂} := by
      ext ω
      have hcnt_m : finPrefixCount Sum.isRight
          (fun t : Fin (m + 1) ↦ Sum.swap (ω t.1)) m = visitCountLeft ω m := by
        rw [finPrefixCount_eq_card_Icc Sum.isRight _ (fun t ↦ Sum.swap (ω t)) (fun _ _ ↦ rfl)
          le_rfl]
        simp only [visitCountLeft_def]
        congr 1; ext u; simp only [Finset.mem_filter]; cases ω u <;> simp
      have hcnt_t : ∀ t ∈ Finset.Ico 1 m,
          finPrefixCount Sum.isRight (fun s : Fin (m + 1) ↦ Sum.swap (ω s.1)) t =
            visitCountLeft ω t := by
        intro t ht
        rw [finPrefixCount_eq_card_Icc Sum.isRight _ (fun s ↦ Sum.swap (ω s)) (fun _ _ ↦ rfl)
          (by have := (Finset.mem_Ico.mp ht).2; omega)]
        simp only [visitCountLeft_def]
        congr 1; ext u; simp only [Finset.mem_filter]; cases ω u <;> simp
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, recurrenceLeftEvent_def,
        SR, Finset.mem_filter, Finset.mem_univ, true_and, hcnt_m]
      refine ⟨fun ⟨⟨hm1, hc, hlt, hlast⟩, h0⟩ ↦ ⟨by simp [h0], hm1, hc, fun t ht ↦ ?_,
          by simp [hlast]⟩,
        fun ⟨h0, hm1, hc, hlt, hlast⟩ ↦ ⟨⟨hm1, hc, fun t ht ↦ ?_, ?_⟩, ?_⟩⟩
      · rw [hcnt_t t ht]; exact hlt t ht
      · rw [← hcnt_t t ht]; exact hlt t ht
      · cases hωm : ω m with
        | inl val =>
          simp only [hωm, Sum.swap_inl, Sum.inr.injEq] at hlast
          exact congrArg Sum.inl hlast
        | inr y => simp [hωm] at hlast
      · cases hω0 : ω 0 with
        | inl x => simp [hω0] at h0; simp [h0]
        | inr _ => simp [hω0] at h0
    let : MeasurableSpace (M' ⊕ M) := ⊤
    have hsing' : MeasurableSingletonClass (M' ⊕ M) := ⟨fun _ ↦ trivial⟩
    have hmk' : IsMarkovKernel (blockMarkovKernel P') :=
      isMarkovKernel_blockMarkovKernel hswap_stoch
    rw [markovChainLaw_real_inter_start P' (Sum.inl y₁), hev,
      markovChainLaw_cylinder_real P' hswap_stoch (Sum.inl y₁) m _]
    refine Finset.sum_nbij' (fun w t ↦ Sum.swap (w t)) (fun w t ↦ Sum.swap (w t))
      (fun w hw ↦ by simpa using hw) (fun w hw ↦ by simp [hw])
      (fun w _ ↦ funext fun t ↦ Sum.swap_swap _) (fun w _ ↦ funext fun t ↦ Sum.swap_swap _)
      (fun w _ ↦ ?_)
    cases hw0 : w 0 <;> simp [hw0, P', Matrix.submatrix_apply]
  rw [hprobN (k + 1) n i j]
  simp_rw [hprobN 1 _ i _, hprobR k _ _ j]
  rw [Finset.sum_comm]
  let isSplit (s : ℕ) (y : M') (w : Fin (n + 1) → M ⊕ M') : Prop :=
    if hsn : s ≤ n then
      (fun t : Fin (s + 1) ↦
        w ⟨t.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp t.2) hsn)⟩) ∈ SN 1 s i y ∧
      (fun t : Fin (n - s + 1) ↦ w ⟨s + t.1, by omega⟩) ∈ SR k (n - s) y j
    else False
  have hdisj : (SN (k + 1) n i j : Set (Fin (n + 1) → M ⊕ M')) =
      ⋃ s ∈ Finset.range (n + 1), ⋃ y : M', {w | isSplit s y w} := by
    ext w
    simp only [Finset.mem_coe, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_range]
    constructor
    · intro hw
      simp only [SN, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases hw with ⟨hw0, hn1, hcnt, hlt, hwlast⟩
      let ω' : ℕ → M' ⊕ M := fun t ↦
        if ht : t ≤ n then Sum.swap (w ⟨t, Nat.lt_succ_of_le ht⟩) else Sum.inl j
      have hvc : ∀ m ≤ n, visitCountLeft ω' m = finPrefixCount Sum.isRight w m := by
        intro m hm
        rw [finPrefixCount_eq_card_Icc Sum.isRight w (fun t ↦ Sum.swap (ω' t))
          (fun u hu ↦ by simp [ω', hu]) hm]
        simp only [visitCountLeft_def]
        congr 1; ext u; simp only [Finset.mem_filter]; cases ω' u <;> simp
      have hge : 1 ≤ visitCountLeft ω' n := by rw [hvc n le_rfl]; omega
      obtain ⟨s, hsn, hvs, hlt_s⟩ := exists_first_visitCountLeft ω' le_rfl hge
      have hs1 : 1 ≤ s := by
        by_contra h0; have : s = 0 := by omega
        subst this; simp [visitCountLeft_def] at hvs
      have hsn_lt : s < n := by
        by_contra hge_n; have hsn_eq : s = n := by omega
        rw [hsn_eq, hvc n le_rfl] at hvs; omega
      have hright_s : (w ⟨s, by omega⟩).isRight = true := by
        have hprev := hlt_s (s - 1) (by omega)
        have hIcc : Finset.Icc 1 s = insert s (Finset.Icc 1 (s - 1)) := by
          ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        simp only [visitCountLeft_def] at hvs hprev
        rw [hIcc, Finset.filter_insert] at hvs
        split_ifs at hvs with hst
        · simp only [ω', dite_eq_left_of_eq_true (eq_true hsn)] at hst
          cases hws' : w ⟨s, by omega⟩ <;> simp [hws'] at hst ⊢
        · omega
      cases hws : w ⟨s, by omega⟩ with
      | inl x => simp [hws] at hright_s
      | inr y =>
        refine ⟨s, by omega, y, ?_⟩
        simp only [isSplit, dite_eq_left_of_eq_true (eq_true hsn), SN, SR, Finset.mem_filter,
          Finset.mem_univ, true_and]
        have hpre_vc : ∀ u ≤ s,
            finPrefixCount Sum.isRight
              (fun t : Fin (s + 1) ↦
                w ⟨t.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp t.2) hsn)⟩) u =
              visitCountLeft ω' u := by
          intro u hu
          rw [finPrefixCount_eq_card_Icc Sum.isRight _ (fun t ↦ Sum.swap (ω' t))
            (fun r hr ↦ by simp [ω', hr.trans hsn]) hu]
          simp only [visitCountLeft_def]
          congr 1; ext r; simp only [Finset.mem_filter]; cases ω' r <;> simp
        have hshift_vc : ∀ u ≤ n - s,
            finPrefixCount Sum.isRight
              (fun t : Fin (n - s + 1) ↦ w ⟨s + t.1, by omega⟩) u =
              visitCountLeft ω' (s + u) - visitCountLeft ω' s := by
          intro u hu
          rw [visitCountLeft_eq_add_shift ω' s u, Nat.add_sub_cancel_left,
            finPrefixCount_eq_card_Icc Sum.isRight _ (fun r ↦ Sum.swap (ω' (s + r)))
              (fun r hr ↦ by simp [ω', (by omega : s + r ≤ n)]) hu]
          simp only [visitCountLeft_def]
          congr 1; ext r; simp only [Finset.mem_filter]; cases ω' (s + r) <;> simp
        refine ⟨⟨hw0, hs1, ?_, fun t ht ↦ ?_, hws⟩, ⟨hws, by omega, ?_, fun u hu ↦ ?_, ?_⟩⟩
        · rw [hpre_vc s le_rfl]; exact hvs
        · have ht_lt : t < s := (Finset.mem_Ico.mp ht).2
          rw [hpre_vc t (by omega)]; exact hlt_s t ht_lt
        · rw [hshift_vc (n - s) le_rfl, show s + (n - s) = n by omega, hvc n le_rfl, hvs]; omega
        · have hu_lt : u < n - s := (Finset.mem_Ico.mp hu).2
          rw [hshift_vc u (by omega), hvs]
          have hsu := hlt (s + u) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          rw [← hvc (s + u) (by omega)] at hsu
          omega
        · convert hwlast using 2; ext; dsimp; omega
    · rintro ⟨s, hs_rng, y, hsp⟩
      have hsn : s ≤ n := Nat.lt_succ_iff.mp hs_rng
      simp only [isSplit, dite_eq_left_of_eq_true (eq_true hsn), SN, SR, Finset.mem_filter,
        Finset.mem_univ, true_and] at hsp ⊢
      rcases hsp with ⟨⟨hw0, hs1, hcnt1, hlt1, hws⟩, ⟨_, hns1, hcnt2, hlt2, hwlast⟩⟩
      let ω' : ℕ → M' ⊕ M := fun t ↦
        if ht : t ≤ n then Sum.swap (w ⟨t, Nat.lt_succ_of_le ht⟩) else Sum.inl j
      have hvc_le (m : ℕ) : visitCountLeft ω' m ≤ m :=
        (Finset.card_filter_le _ _).trans (by simp)
      have hvc : ∀ m ≤ n, finPrefixCount Sum.isRight w m = visitCountLeft ω' m := by
        intro m hm
        rw [finPrefixCount_eq_card_Icc Sum.isRight w (fun t ↦ Sum.swap (ω' t))
          (fun u hu ↦ by simp [ω', hu]) hm]
        simp only [visitCountLeft_def]
        congr 1; ext u; simp only [Finset.mem_filter]; cases ω' u <;> simp
      have hvc_pre : ∀ u ≤ s,
          finPrefixCount Sum.isRight
            (fun r : Fin (s + 1) ↦
              w ⟨r.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp r.2) hsn)⟩) u =
            visitCountLeft ω' u := by
        intro u hu
        rw [finPrefixCount_eq_card_Icc Sum.isRight _ (fun r ↦ Sum.swap (ω' r))
          (fun r hr ↦ by simp [ω', hr.trans hsn]) hu]
        simp only [visitCountLeft_def]
        congr 1; ext r; simp only [Finset.mem_filter]; cases ω' r <;> simp
      have hvc2 : ∀ u ≤ n - s,
          finPrefixCount Sum.isRight (fun t : Fin (n - s + 1) ↦ w ⟨s + t.1, by omega⟩) u =
            visitCountLeft ω' (s + u) - visitCountLeft ω' s := by
        intro u hu
        rw [visitCountLeft_eq_add_shift ω' s u, Nat.add_sub_cancel_left,
          finPrefixCount_eq_card_Icc Sum.isRight _ (fun r ↦ Sum.swap (ω' (s + r)))
            (fun r hr ↦ by simp [ω', (by omega : s + r ≤ n)]) hu]
        simp only [visitCountLeft_def]
        congr 1; ext r; simp only [Finset.mem_filter]; cases ω' (s + r) <;> simp
      have hvs1 : visitCountLeft ω' s = 1 := by rw [← hvc_pre s le_rfl]; exact hcnt1
      have hvn : visitCountLeft ω' n = k + 1 := by
        have h := hvc2 (n - s) le_rfl
        rw [show s + (n - s) = n by omega] at h
        have hle_s := hvc_le s
        omega
      refine ⟨hw0, by omega, ?_, fun t ht ↦ ?_, ?_⟩
      · rw [hvc n le_rfl]; exact hvn
      · rcases Finset.mem_Ico.mp ht with ⟨ht1, htn⟩
        rw [hvc t (by omega)]
        by_cases hts : t < s
        · have hlt_t := hlt1 t (Finset.mem_Ico.mpr ⟨ht1, hts⟩)
          rw [hvc_pre t (by omega)] at hlt_t
          exact hlt_t.trans_le (by omega)
        · by_cases heq : t = s
          · subst heq; omega
          · have hu : t - s ∈ Finset.Ico 1 (n - s) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            have h := hvc2 (t - s) (by omega)
            rw [show s + (t - s) = t by omega] at h
            have hlt_u := hlt2 (t - s) hu
            have hle_s := hvc_le s
            omega
      · convert hwlast using 2; ext; dsimp; omega
  let part : Finset (Fin (n + 1) → M ⊕ M') :=
    (Finset.range (n + 1)).biUnion fun s ↦ Finset.univ.biUnion fun y : M' ↦
      Finset.univ.filter fun w ↦ isSplit s y w
  have hSpart : SN (k + 1) n i j = part := by
    ext w
    have hmem := Set.ext_iff.mp hdisj w
    simpa [part] using hmem
  rw [hSpart, Finset.sum_biUnion]
  · conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr (M := ℝ) rfl fun s hs ↦ ?_
    have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr (M := ℝ) rfl fun y _ ↦ ?_
      let m := n - s
      have hn_eq : s + m = n := Nat.add_sub_of_le hsn
      let S' : Finset (Fin (s + m + 1) → M ⊕ M') :=
        Finset.univ.filter fun w' ↦
          (fun t : Fin (s + 1) ↦ w' ⟨t.1, by omega⟩) ∈ SN 1 s i y ∧
          (fun t : Fin (m + 1) ↦ w' ⟨s + t.1, by omega⟩) ∈ SR k m y j
      have hreindex :
          (∑ w ∈ Finset.univ.filter (fun w ↦ isSplit s y w),
              (if w 0 = Sum.inl i then (1 : ℝ) else 0) *
                ∏ t : Fin n, P (w t.castSucc) (w t.succ)) =
            ∑ w' ∈ S',
              (if w' 0 = Sum.inl i then (1 : ℝ) else 0) *
                ∏ t : Fin (s + m), P (w' t.castSucc) (w' t.succ) := by
        refine Finset.sum_nbij'
          (fun w (t : Fin (s + m + 1)) ↦ w ⟨t.1, by omega⟩)
          (fun w' (t : Fin (n + 1)) ↦ w' ⟨t.1, by omega⟩)
          ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun w _ ↦ ?_)
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, isSplit,
            dite_eq_left_of_eq_true (eq_true hsn)] at hw
          simpa [S', m] using hw
        · intro w' hw'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, isSplit,
            dite_eq_left_of_eq_true (eq_true hsn), S', m] at hw' ⊢
          exact hw'
        · congr 1
          refine Finset.prod_nbij'
            (fun t : Fin n ↦ (⟨t.1, by omega⟩ : Fin (s + m)))
            (fun t : Fin (s + m) ↦ (⟨t.1, by omega⟩ : Fin n))
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      rw [hreindex]
      exact cylinder_split_real P hP (Sum.inl i) (Sum.inr y) (Sum.inr j) s m
        (SN 1 s i y) (SR k m y j)
        (fun w₁ hw₁ ↦ by
          simp only [SN, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁
          exact ⟨hw₁.1, hw₁.2.2.2.2⟩)
        (fun w₂ hw₂ ↦ by
          simp only [SR, Finset.mem_filter, Finset.mem_univ, true_and] at hw₂
          exact ⟨hw₂.1, hw₂.2.2.2.2⟩)
        S' (fun w' ↦ by simp [S'])
    · intro y₁ _ y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isSplit,
        dite_eq_left_of_eq_true (eq_true hsn), SN] at hw₁ hw₂
      exact hne (Sum.inr.inj (hw₁.1.2.2.2.2.symm.trans hw₂.1.2.2.2.2))
  · intro s₁ hs₁ s₂ hs₂ hne
    have hs₁_le : s₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₁)
    have hs₂_le : s₂ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₂)
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, isSplit,
      dite_eq_left_of_eq_true (eq_true hs₁_le), dite_eq_left_of_eq_true (eq_true hs₂_le),
      SN] at hw₁ hw₂
    rcases hw₁ with ⟨y₁, ⟨_, hs₁_pos, hcnt₁, hlt₁, _⟩, _⟩
    rcases hw₂ with ⟨y₂, ⟨_, hs₂_pos, hcnt₂, hlt₂, _⟩, _⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsame : finPrefixCount Sum.isRight
            (fun t : Fin (s₁ + 1) ↦ w ⟨t.1, by omega⟩) s₁ =
          finPrefixCount Sum.isRight
            (fun t : Fin (s₂ + 1) ↦ w ⟨t.1, by omega⟩) s₁ := by
        rw [finPrefixCount_eq_card_Icc Sum.isRight _
            (fun u ↦ if hu : u ≤ n then w ⟨u, by omega⟩ else Sum.inl i)
            (fun u hu ↦ by simp [(by omega : u ≤ n)]) le_rfl,
          finPrefixCount_eq_card_Icc Sum.isRight _
            (fun u ↦ if hu : u ≤ n then w ⟨u, by omega⟩ else Sum.inl i)
            (fun u hu ↦ by simp [(by omega : u ≤ n)]) (by omega)]
      have h := hlt₂ s₁ (Finset.mem_Ico.mpr ⟨hs₁_pos, hlt⟩)
      rw [hsame] at hcnt₁; omega
    · have hsame2 : finPrefixCount Sum.isRight
            (fun t : Fin (s₂ + 1) ↦ w ⟨t.1, by omega⟩) s₂ =
          finPrefixCount Sum.isRight
            (fun t : Fin (s₁ + 1) ↦ w ⟨t.1, by omega⟩) s₂ := by
        rw [finPrefixCount_eq_card_Icc Sum.isRight _
            (fun u ↦ if hu : u ≤ n then w ⟨u, by omega⟩ else Sum.inl i)
            (fun u hu ↦ by simp [(by omega : u ≤ n)]) le_rfl,
          finPrefixCount_eq_card_Icc Sum.isRight _
            (fun u ↦ if hu : u ≤ n then w ⟨u, by omega⟩ else Sum.inl i)
            (fun u hu ↦ by simp [(by omega : u ≤ n)]) (by omega)]
      have h := hlt₁ s₂ (Finset.mem_Ico.mpr ⟨hs₂_pos, hgt⟩)
      rw [hsame2] at hcnt₂; omega

end RenewalConvolution

end Papers.arxiv_2206_08837
