module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Pic, Marc Antonini, "A constrained
   Shannon-Fano entropy coder for image storage in synthetic DNA", arXiv:2203.09988 (v1),
   https://arxiv.org/abs/2203.09988. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09988.ConstrainedSfc
public import PaperLib.InformationTheory.Entropy.SourceCoding

/-!
# Entropy and Expected Codeword Length Bounds for Huffman, Goldman, and Constrained SFC Coders

This module formalizes the information-theoretic bounds comparing $b$-ary Huffman codes, the
rotating ternary-to-quaternary Goldman DNA coder, and the depth-constrained Shannon-Fano DNA
coder (`sfcCoder`) under standard Lean axioms:

- **Base monotonicity of Shannon entropy**: $H_{b_2}(p) \le H_{b_1}(p)$ for $2 \le b_1 \le b_2$,
  and in particular $H_4(p) \le H_3(p)$ (`pmfEntropyBase_anti`, `entropy_base4_le_base3`).
- **Existence and Shannon bounds for optimal prefix-free (Huffman) codes**: existence of a
  prefix-free code minimizing expected codeword length over any finite alphabet of size
  $|A| \ge 2$ (`exists_isOptimalPrefixFreeCode`), Shannon's source coding inequalities
  $H_{|A|}(p) \le L(C_b) < H_{|A|}(p) + 1$ (`isOptimalPrefixFreeCode_shannon_bounds`), and the
  quaternary Huffman optimality lower bound $H_4(p) \le L(C_{H4}) \le L(C)$
  (`quaternary_huffman_lower_bound`).
- **Goldman DNA coder properties and bounds**: prefix-freeness (`goldmanCoder_isPrefixFreeCode`),
  absence of adjacent identical nucleotides in codewords and encoded streams
  (`goldmanCoder_no_homopolymer`, `goldmanStreamEncode_no_homopolymer`), and the expected length
  chain $H_4(p) \le H_3(p) \le L(C_G)$ (`goldmanCoder_entropy_bounds`).
- **Lower bound for the constrained Shannon-Fano DNA coder**:
  $H_4(p) \le L(C_{H4}) \le L(C_{\mathrm{SFC}})$ (`sfcCoder_lower_bound`).
-/

public section

namespace Papers.arxiv_2203_09988

/-! ### Base Monotonicity of Discrete Shannon Entropy -/

private theorem negMulLog_sum_nonneg {X : Type*} [Fintype X] (p : PMF X) :
    0 ≤ ∑ x : X, Real.negMulLog (p x).toReal :=
  Finset.sum_nonneg fun x _ ↦
    Real.negMulLog_nonneg ENNReal.toReal_nonneg
      (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x))

/-- Base-$b$ discrete Shannon entropy is antitone in the logarithm base $b \ge 2$:
$H_{b_2}(p) \le H_{b_1}(p)$ whenever $2 \le b_1 \le b_2$. -/
theorem pmfEntropyBase_anti {X : Type*} [Fintype X] {b₁ b₂ : ℕ}
    (hb₁ : 2 ≤ b₁) (hb : b₁ ≤ b₂) (p : PMF X) :
    InformationTheory.pmfEntropyBase b₂ p ≤ InformationTheory.pmfEntropyBase b₁ p := by
  rw [InformationTheory.pmfEntropyBase_def, InformationTheory.pmfEntropyBase_def]
  have hb₁_pos : (0 : ℝ) < b₁ := by exact_mod_cast (by omega : 0 < b₁)
  have hlog₁_pos : 0 < Real.log b₁ := Real.log_pos (by exact_mod_cast (by omega : 1 < b₁))
  have hb_le : (b₁ : ℝ) ≤ (b₂ : ℝ) := by exact_mod_cast hb
  exact div_le_div_of_nonneg_left (negMulLog_sum_nonneg p) hlog₁_pos
    (Real.log_le_log hb₁_pos hb_le)

/-- Base-$b$ discrete Shannon entropy is strictly antitone in $b \ge 2$ whenever $H_{b_1}(p) > 0$.
-/
theorem pmfEntropyBase_strictAnti_of_pos {X : Type*} [Fintype X] {b₁ b₂ : ℕ}
    (hb₁ : 2 ≤ b₁) (hb : b₁ < b₂) {p : PMF X}
    (hp : 0 < InformationTheory.pmfEntropyBase b₁ p) :
    InformationTheory.pmfEntropyBase b₂ p < InformationTheory.pmfEntropyBase b₁ p := by
  rw [InformationTheory.pmfEntropyBase_def] at hp ⊢
  have hb₁_pos : (0 : ℝ) < b₁ := by exact_mod_cast (by omega : 0 < b₁)
  have hlog₁_pos : 0 < Real.log b₁ := Real.log_pos (by exact_mod_cast (by omega : 1 < b₁))
  have hsum_pos : 0 < ∑ x : X, Real.negMulLog (p x).toReal :=
    (div_pos_iff_of_pos_right hlog₁_pos).mp hp
  have hb_lt : (b₁ : ℝ) < (b₂ : ℝ) := by exact_mod_cast hb
  exact div_lt_div_of_pos_left hsum_pos hlog₁_pos (Real.log_lt_log hb₁_pos hb_lt)

/-- Quaternary Shannon entropy is at most ternary Shannon entropy: $H_4(p) \le H_3(p)$. -/
theorem entropy_base4_le_base3 {X : Type*} [Fintype X] (p : PMF X) :
    InformationTheory.pmfEntropyBase 4 p ≤ InformationTheory.pmfEntropyBase 3 p :=
  pmfEntropyBase_anti (by omega) (by omega) p

/-- Quaternary Shannon entropy is strictly smaller than ternary Shannon entropy whenever
$H_3(p) > 0$. -/
theorem entropy_base4_lt_base3 {X : Type*} [Fintype X] {p : PMF X}
    (hp : 0 < InformationTheory.pmfEntropyBase 3 p) :
    InformationTheory.pmfEntropyBase 4 p < InformationTheory.pmfEntropyBase 3 p :=
  pmfEntropyBase_strictAnti_of_pos (by omega) (by omega) hp

/-! ### Optimal Prefix-Free (Huffman) Codes and Shannon Source Coding Bounds -/

/-- A prefix-free source code `c : X → List A` is optimal for `p : PMF X` if no prefix-free code
over `A` has strictly smaller expected codeword length. -/
@[expose] def isOptimalPrefixFreeCode {X A : Type*} [Fintype X]
    (p : PMF X) (c : X → List A) : Prop :=
  InformationTheory.IsPrefixFreeCode c ∧
    ∀ c' : X → List A, InformationTheory.IsPrefixFreeCode c' →
      InformationTheory.expectedCodeLength p (fun x ↦ (c x).length) ≤
        InformationTheory.expectedCodeLength p (fun x ↦ (c' x).length)

/-- Definitional unfolding of `isOptimalPrefixFreeCode`. -/
theorem isOptimalPrefixFreeCode_def {X A : Type*} [Fintype X]
    (p : PMF X) (c : X → List A) :
    isOptimalPrefixFreeCode p c =
      (InformationTheory.IsPrefixFreeCode c ∧
        ∀ c' : X → List A, InformationTheory.IsPrefixFreeCode c' →
          InformationTheory.expectedCodeLength p (fun x ↦ (c x).length) ≤
            InformationTheory.expectedCodeLength p (fun x ↦ (c' x).length)) := rfl

/-- Equivalence characterization of `isOptimalPrefixFreeCode`. -/
@[simp, grind =] theorem isOptimalPrefixFreeCode_iff {X A : Type*} [Fintype X]
    (p : PMF X) (c : X → List A) :
    isOptimalPrefixFreeCode p c ↔
      InformationTheory.IsPrefixFreeCode c ∧
        ∀ c' : X → List A, InformationTheory.IsPrefixFreeCode c' →
          InformationTheory.expectedCodeLength p (fun x ↦ (c x).length) ≤
            InformationTheory.expectedCodeLength p (fun x ↦ (c' x).length) := Iff.rfl

/-- Every optimal prefix-free code is prefix-free. -/
theorem isOptimalPrefixFreeCode.isPrefixFreeCode {X A : Type*} [Fintype X]
    {p : PMF X} {c : X → List A} (hc : isOptimalPrefixFreeCode p c) :
    InformationTheory.IsPrefixFreeCode c := hc.1

/-- An optimal prefix-free code achieves expected codeword length at most that of any
prefix-free code over the same alphabet. -/
theorem isOptimalPrefixFreeCode.expectedCodeLength_le {X A : Type*} [Fintype X]
    {p : PMF X} {c : X → List A} (hc : isOptimalPrefixFreeCode p c)
    {c' : X → List A} (hc' : InformationTheory.IsPrefixFreeCode c') :
    InformationTheory.expectedCodeLength p (fun x ↦ (c x).length) ≤
      InformationTheory.expectedCodeLength p (fun x ↦ (c' x).length) := hc.2 c' hc'

private theorem card_mul_one_div_pow_le_one {D : ℕ} (hD : 2 ≤ D) (n : ℕ) :
    (n : ℝ) * (1 / (D : ℝ)) ^ n ≤ 1 := by
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hbase_le : 1 / (D : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hD)
  have hpow_le : (1 / (D : ℝ)) ^ n ≤ (1 / 2 : ℝ) ^ n :=
    pow_le_pow_left₀ (one_div_nonneg.mpr hD_pos.le) hbase_le n
  have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  calc
    (n : ℝ) * (1 / (D : ℝ)) ^ n ≤ (n : ℝ) * (1 / 2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg n)
    _ ≤ (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right hn_le (pow_nonneg (by norm_num) n)
    _ = 1 := by
      rw [← mul_pow]
      norm_num

private theorem kraft_partial_sum_le {X : Type*} {D : ℕ} (hD : 2 ≤ D)
    {ℓ : X → ℕ} :
    ∀ (k : ℕ) (s : Finset X), s.card = k → (∀ x ∈ s, 1 ≤ ℓ x) →
      ∑ x ∈ s, (1 / (D : ℝ)) ^ ℓ x < 1 →
      ∑ x ∈ s, (1 / (D : ℝ)) ^ ℓ x ≤ 1 - (1 / (D : ℝ)) ^ k
  | 0, s, hcard, _, _ => by
    rw [Finset.card_eq_zero] at hcard
    subst hcard
    simp
  | k + 1, s, hcard, hpos, hlt => by
    classical
    have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
    have hnonneg : 0 ≤ 1 / (D : ℝ) := one_div_nonneg.mpr hD_pos.le
    have hle1 : 1 / (D : ℝ) ≤ 1 := by
      rw [div_le_one hD_pos]
      exact_mod_cast (by omega : 1 ≤ D)
    have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨xmax, hxmax_mem, hxmax⟩ := Finset.exists_max_image s ℓ hs_ne
    by_cases hbound : ℓ xmax ≤ k + 1
    · have hmul_lt : (D : ℝ) ^ (k + 1) * ∑ x ∈ s, (1 / (D : ℝ)) ^ ℓ x < (D : ℝ) ^ (k + 1) := by
        simpa using mul_lt_mul_of_pos_left hlt (pow_pos hD_pos (k + 1))
      rw [Finset.mul_sum] at hmul_lt
      have hterm : ∀ x ∈ s,
          (D : ℝ) ^ (k + 1) * (1 / (D : ℝ)) ^ ℓ x = ((D ^ (k + 1 - ℓ x) : ℕ) : ℝ) := by
        intro x hx
        have hle_k : ℓ x ≤ k + 1 := (hxmax x hx).trans hbound
        rw [Nat.cast_pow,
          show k + 1 = (k + 1 - ℓ x) + ℓ x from (Nat.sub_add_cancel hle_k).symm,
          pow_add, mul_assoc, ← mul_pow, mul_one_div_cancel hD_pos.ne', one_pow, mul_one,
          Nat.add_sub_cancel]
      rw [Finset.sum_congr rfl hterm] at hmul_lt
      have hnat_lt : ∑ x ∈ s, D ^ (k + 1 - ℓ x) < D ^ (k + 1) := by exact_mod_cast hmul_lt
      have hnat_le : ∑ x ∈ s, D ^ (k + 1 - ℓ x) + 1 ≤ D ^ (k + 1) := Nat.succ_le_of_lt hnat_lt
      have hreal_le : (D : ℝ) ^ (k + 1) * ∑ x ∈ s, (1 / (D : ℝ)) ^ ℓ x + 1 ≤
          (D : ℝ) ^ (k + 1) := by
        rw [Finset.mul_sum, Finset.sum_congr rfl hterm]
        exact_mod_cast hnat_le
      have hpow_pos : (0 : ℝ) < (D : ℝ) ^ (k + 1) := pow_pos hD_pos (k + 1)
      have hdiv := (le_div_iff₀' hpow_pos).mpr (by linarith :
        (D : ℝ) ^ (k + 1) * ∑ x ∈ s, (1 / (D : ℝ)) ^ ℓ x ≤ (D : ℝ) ^ (k + 1) - 1)
      rw [sub_div, div_self hpow_pos.ne'] at hdiv
      simpa [one_div] using hdiv
    · have hk2 : k + 2 ≤ ℓ xmax := by omega
      have hlt_erase : ∑ x ∈ s.erase xmax, (1 / (D : ℝ)) ^ ℓ x < 1 := by
        have hterm_pos : 0 < (1 / (D : ℝ)) ^ ℓ xmax := pow_pos (one_div_pos.mpr hD_pos) _
        have hsplit := Finset.add_sum_erase s (fun x ↦ (1 / (D : ℝ)) ^ ℓ x) hxmax_mem
        linarith
      have hih := kraft_partial_sum_le hD k (s.erase xmax)
        (by rw [Finset.card_erase_of_mem hxmax_mem, hcard]; exact Nat.add_sub_cancel k 1)
        (fun x hx ↦ hpos x (Finset.mem_of_mem_erase hx)) hlt_erase
      have hmax_term : (1 / (D : ℝ)) ^ ℓ xmax ≤ (1 / (D : ℝ)) ^ (k + 2) :=
        pow_le_pow_of_le_one hnonneg hle1 hk2
      have hsplit := Finset.add_sum_erase s (fun x ↦ (1 / (D : ℝ)) ^ ℓ x) hxmax_mem
      have hbase_le : 1 / (D : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hD)
      have hstep : (1 / (D : ℝ)) ^ (k + 2) ≤ (1 / (D : ℝ)) ^ k - (1 / (D : ℝ)) ^ (k + 1) := by
        have h1 : (1 / (D : ℝ)) ^ (k + 2) =
            (1 / (D : ℝ)) ^ k * ((1 / (D : ℝ)) * (1 / (D : ℝ))) := by
          ring
        have h2 : (1 / (D : ℝ)) ^ k - (1 / (D : ℝ)) ^ (k + 1) =
            (1 / (D : ℝ)) ^ k * (1 - 1 / (D : ℝ)) := by ring
        rw [h1, h2]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hnonneg k)
        nlinarith
      linarith

private theorem kraft_truncate_le_one {X A : Type*} [Fintype X] [Fintype A]
    (hA : 2 ≤ Fintype.card A) {c : X → List A} (hc : InformationTheory.IsPrefixFreeCode c) :
    ∑ x : X, (1 / (Fintype.card A : ℝ)) ^ min (c x).length (Fintype.card X) ≤ 1 := by
  classical
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  set n := Fintype.card X
  set D := Fintype.card A
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hnonneg : 0 ≤ 1 / (D : ℝ) := one_div_nonneg.mpr hD_pos.le
  let S_lt : Finset X := Finset.univ.filter fun x ↦ (c x).length < n
  let S_ge : Finset X := Finset.univ.filter fun x ↦ ¬ (c x).length < n
  have hunion : S_lt ∪ S_ge = Finset.univ := by
    ext x
    simp only [S_lt, S_ge, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ em _⟩
  have hdisj : Disjoint S_lt S_ge :=
    Finset.disjoint_filter.mpr fun x _ h1 h2 ↦ h2 h1
  have hsum_split : ∑ x : X, (1 / (D : ℝ)) ^ min (c x).length n =
      (∑ x ∈ S_lt, (1 / (D : ℝ)) ^ min (c x).length n) +
        (∑ x ∈ S_ge, (1 / (D : ℝ)) ^ min (c x).length n) := by
    rw [← hunion, Finset.sum_union hdisj]
  by_cases hS_lt_empty : S_lt = ∅
  · have hS_ge_univ : S_ge = Finset.univ := by
      rw [← hunion, hS_lt_empty, Finset.empty_union]
    rw [hsum_split, hS_lt_empty, hS_ge_univ, Finset.sum_empty, zero_add]
    have hcongr : ∀ x ∈ (Finset.univ : Finset X),
        (1 / (D : ℝ)) ^ min (c x).length n = (1 / (D : ℝ)) ^ n := fun x _ ↦ by
      have hx : n ≤ (c x).length := by
        have hx' : x ∈ S_ge := hS_ge_univ ▸ Finset.mem_univ x
        simp only [S_ge, Finset.mem_filter, not_lt] at hx'
        exact hx'.2
      rw [Nat.min_eq_right hx]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact card_mul_one_div_pow_le_one hA n
  · have hS_lt_ne : S_lt.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_lt_empty
    rcases hS_lt_ne with ⟨x₀, hx₀⟩
    have hx₀_lt : (c x₀).length < n := (Finset.mem_filter.mp hx₀).2
    have hn_pos : 1 ≤ n := by omega
    have hcard_add : S_lt.card + S_ge.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    set k := S_lt.card
    have hk_pos : 1 ≤ k := Finset.card_pos.mpr ⟨x₀, hx₀⟩
    by_cases hkn : k = n
    · have hS_ge_empty : S_ge = ∅ := Finset.card_eq_zero.mp (by omega)
      have hS_lt_univ : S_lt = Finset.univ := by
        rw [← hunion, hS_ge_empty, Finset.union_empty]
      rw [hsum_split, hS_ge_empty, hS_lt_univ, Finset.sum_empty, add_zero]
      have hcongr : ∀ x ∈ (Finset.univ : Finset X),
          (1 / (D : ℝ)) ^ min (c x).length n = (1 / (D : ℝ)) ^ (c x).length := fun x _ ↦ by
        have hx : (c x).length < n := by
          have hx' : x ∈ S_lt := hS_lt_univ ▸ Finset.mem_univ x
          exact (Finset.mem_filter.mp hx').2
        rw [Nat.min_eq_left hx.le]
      rw [Finset.sum_congr rfl hcongr]
      exact hc.sum_one_div_card_pow_length_le_one
    · have hk_lt : k < n := by omega
      have hn2 : 2 ≤ n := by omega
      have hnt : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hS_ge_ne : S_ge.Nonempty := Finset.card_pos.mp (by omega)
      rcases hS_ge_ne with ⟨x₁, hx₁⟩
      have hKraft_split :
          (∑ x ∈ S_lt, (1 / (D : ℝ)) ^ (c x).length) +
            (∑ x ∈ S_ge, (1 / (D : ℝ)) ^ (c x).length) ≤ 1 := by
        rw [← Finset.sum_union hdisj, hunion]
        exact hc.sum_one_div_card_pow_length_le_one
      have hS_ge_pos : 0 < ∑ x ∈ S_ge, (1 / (D : ℝ)) ^ (c x).length := by
        refine lt_of_lt_of_le (pow_pos (one_div_pos.mpr hD_pos) (c x₁).length) ?_
        exact Finset.single_le_sum (f := fun x ↦ (1 / (D : ℝ)) ^ (c x).length)
          (fun x _ ↦ pow_nonneg hnonneg _) hx₁
      have hS_lt_lt : ∑ x ∈ S_lt, (1 / (D : ℝ)) ^ (c x).length < 1 := by linarith
      have hS_lt_bound : ∑ x ∈ S_lt, (1 / (D : ℝ)) ^ min (c x).length n ≤
          1 - (1 / (D : ℝ)) ^ k := by
        have hcongr : ∀ x ∈ S_lt,
            (1 / (D : ℝ)) ^ min (c x).length n = (1 / (D : ℝ)) ^ (c x).length := fun x hx ↦ by
          rw [Nat.min_eq_left (Finset.mem_filter.mp hx).2.le]
        rw [Finset.sum_congr rfl hcongr]
        exact kraft_partial_sum_le hA k S_lt rfl
          (fun x _ ↦ List.length_pos_of_ne_nil (hc.ne_nil x)) hS_lt_lt
      have hS_ge_bound : ∑ x ∈ S_ge, (1 / (D : ℝ)) ^ min (c x).length n ≤
          (1 / (D : ℝ)) ^ k := by
        have hcongr : ∀ x ∈ S_ge,
            (1 / (D : ℝ)) ^ min (c x).length n = (1 / (D : ℝ)) ^ n := fun x hx ↦ by
          have hx' : n ≤ (c x).length := by
            simp only [S_ge, Finset.mem_filter, not_lt] at hx
            exact hx.2
          rw [Nat.min_eq_right hx']
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
          show S_ge.card = n - k by omega]
        have hpow_split : (1 / (D : ℝ)) ^ n = (1 / (D : ℝ)) ^ (n - k) * (1 / (D : ℝ)) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hk_lt.le]
        rw [hpow_split, ← mul_assoc]
        calc
          ((n - k : ℕ) : ℝ) * (1 / (D : ℝ)) ^ (n - k) * (1 / (D : ℝ)) ^ k
            ≤ 1 * (1 / (D : ℝ)) ^ k :=
              mul_le_mul_of_nonneg_right (card_mul_one_div_pow_le_one hA (n - k))
                (pow_nonneg hnonneg k)
          _ = (1 / (D : ℝ)) ^ k := one_mul _
      linarith

/-- **Existence of an optimal prefix-free (Huffman) code**: for any finite source alphabet `X`,
finite code alphabet `A` with `2 ≤ Fintype.card A`, and probability mass function `p : PMF X`,
there exists a prefix-free code `c : X → List A` minimizing expected codeword length. -/
theorem exists_isOptimalPrefixFreeCode {X A : Type*} [Fintype X] [Fintype A]
    (hA : 2 ≤ Fintype.card A) (p : PMF X) :
    ∃ c : X → List A, isOptimalPrefixFreeCode p c := by
  classical
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  set n := Fintype.card X
  set D := Fintype.card A
  let S : Finset (X → Fin (n + 1)) :=
    Finset.univ.filter fun ℓ ↦ ∑ x : X, (1 / (D : ℝ)) ^ (ℓ x : ℕ) ≤ 1
  have hS_ne : S.Nonempty := by
    refine ⟨fun _ ↦ ⟨n, Nat.lt_succ_self n⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      card_mul_one_div_pow_le_one hA n
  let obj : (X → Fin (n + 1)) → ℝ := fun ℓ ↦
    InformationTheory.expectedCodeLength p (fun x ↦ (ℓ x : ℕ))
  obtain ⟨ℓ_min, hℓ_mem, hℓ_min⟩ := Finset.exists_min_image S obj hS_ne
  have hKraft_min : ∑ x : X, (1 / (D : ℝ)) ^ (ℓ_min x : ℕ) ≤ 1 :=
    (Finset.mem_filter.mp hℓ_mem).2
  obtain ⟨c_min, hpf_min, hlen_min⟩ :=
    InformationTheory.exists_isPrefixFreeCode_of_sum_le_one (fun x ↦ (ℓ_min x : ℕ)) hKraft_min
  refine ⟨c_min, hpf_min, fun c' hc' ↦ ?_⟩
  let ℓ' : X → Fin (n + 1) := fun x ↦
    ⟨min (c' x).length n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hℓ'_mem : ℓ' ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [ℓ'] using kraft_truncate_le_one hA hc'
  have hobj_min : obj ℓ_min ≤ obj ℓ' := hℓ_min ℓ' hℓ'_mem
  have heq_min :
      InformationTheory.expectedCodeLength p (fun x ↦ (c_min x).length) = obj ℓ_min := by
    simp only [obj, InformationTheory.expectedCodeLength_def, hlen_min]
  have hle_c' :
      obj ℓ' ≤ InformationTheory.expectedCodeLength p (fun x ↦ (c' x).length) := by
    simp only [obj, InformationTheory.expectedCodeLength_def]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    exact Nat.cast_le.mpr (Nat.min_le_left _ _)
  linarith

/-- **Shannon source coding bounds for an optimal $b$-ary prefix-free (Huffman) code**:
when $b = |A| \ge 2$ and $p(x) > 0$ for all $x \in X$, any optimal prefix-free code $c_b$
satisfies $H_{|A|}(p) \le L(c_b) < H_{|A|}(p) + 1$. -/
theorem isOptimalPrefixFreeCode_shannon_bounds {X A : Type*} [Fintype X] [Fintype A]
    (hA : 2 ≤ Fintype.card A) {p : PMF X} (hp : ∀ x : X, p x ≠ 0)
    {c_b : X → List A} (hc_b : isOptimalPrefixFreeCode p c_b) :
    InformationTheory.pmfEntropyBase (Fintype.card A) p ≤
        InformationTheory.expectedCodeLength p (fun x ↦ (c_b x).length) ∧
      InformationTheory.expectedCodeLength p (fun x ↦ (c_b x).length) <
        InformationTheory.pmfEntropyBase (Fintype.card A) p + 1 := by
  obtain ⟨c_sh, hpf_sh, _, _, hlt_sh⟩ :=
    InformationTheory.exists_isPrefixFreeCode_shannon_bounds hA hp
  exact ⟨hc_b.isPrefixFreeCode.pmfEntropyBase_le_expectedCodeLength hA p,
    (hc_b.expectedCodeLength_le hpf_sh).trans_lt hlt_sh⟩

/-- **Optimality lower bound of the quaternary Huffman code**: for any optimal quaternary
prefix-free code $c_{H4} : X \to \mathrm{List}(\mathrm{Nucleotide})$ and any quaternary
prefix-free code $c : X \to \mathrm{List}(\mathrm{Nucleotide})$,
$H_4(p) \le L(c_{H4}) \le L(c)$. -/
theorem quaternary_huffman_lower_bound {X : Type*} [Fintype X] (p : PMF X)
    {c_H4 : X → List Nucleotide} (hc_H4 : isOptimalPrefixFreeCode p c_H4)
    {c : X → List Nucleotide} (hc : InformationTheory.IsPrefixFreeCode c) :
    InformationTheory.pmfEntropyBase 4 p ≤
        InformationTheory.expectedCodeLength p (fun x ↦ (c_H4 x).length) ∧
      InformationTheory.expectedCodeLength p (fun x ↦ (c_H4 x).length) ≤
        InformationTheory.expectedCodeLength p (fun x ↦ (c x).length) := by
  have hlo := hc_H4.isPrefixFreeCode.pmfEntropyBase_le_expectedCodeLength (by simp) p
  rw [nucleotide_card] at hlo
  exact ⟨hlo, hc_H4.expectedCodeLength_le hc⟩

/-! ### Goldman DNA Coder Properties and Expected Length Bounds -/

/-- Goldman DNA coder combining a ternary code `c3 : X → List (Fin 3)` with the rotating
nucleotide transcoder starting from initial state `init`. -/
@[expose] def goldmanCoder {X : Type*} (init : Nucleotide) (c3 : X → List (Fin 3)) (x : X) :
    List Nucleotide :=
  goldmanTranscode init (c3 x)

/-- Definitional unfolding of `goldmanCoder`. -/
theorem goldmanCoder_def {X : Type*} (init : Nucleotide) (c3 : X → List (Fin 3)) :
    goldmanCoder init c3 = fun x ↦ goldmanTranscode init (c3 x) := rfl

/-- Pointwise evaluation of `goldmanCoder`. -/
@[simp, grind =] theorem goldmanCoder_apply {X : Type*} (init : Nucleotide)
    (c3 : X → List (Fin 3)) (x : X) :
    goldmanCoder init c3 x = goldmanTranscode init (c3 x) := rfl

/-- `goldmanCoder` preserves codeword length. -/
theorem goldmanCoder_length {X : Type*} (init : Nucleotide)
    (c3 : X → List (Fin 3)) (x : X) :
    (goldmanCoder init c3 x).length = (c3 x).length :=
  goldmanTranscode_length init (c3 x)

/-- Transcoding a prefix-free ternary code with `goldmanCoder` produces a prefix-free
nucleotide code. -/
theorem goldmanCoder_isPrefixFreeCode {X : Type*} (init : Nucleotide)
    {c3 : X → List (Fin 3)} (hc3 : InformationTheory.IsPrefixFreeCode c3) :
    InformationTheory.IsPrefixFreeCode (goldmanCoder init c3) :=
  goldmanTranscode_isPrefixFreeCode init hc3

/-- No two adjacent nucleotides in `goldmanTranscode init ts` are identical. -/
theorem goldmanTranscode_no_homopolymer (init : Nucleotide) (ts : List (Fin 3))
    {i : ℕ} (hi : i + 1 < (goldmanTranscode init ts).length) :
    (goldmanTranscode init ts)[i + 1] ≠ (goldmanTranscode init ts)[i] := by
  induction ts generalizing init i with
  | nil => simp at hi
  | cons t₁ ts ih =>
    cases ts with
    | nil => simp at hi
    | cons t₂ ts =>
      cases i with
      | zero =>
        simp only [goldmanTranscode_cons, List.getElem_cons_succ, List.getElem_cons_zero]
        exact goldmanStep_ne _ t₂
      | succ i =>
        simp only [goldmanTranscode_cons, List.getElem_cons_succ]
        exact ih (goldmanStep init t₁) (by simp at hi ⊢; omega)

/-- Every codeword produced by `goldmanCoder init c3` is homopolymer-free: no two adjacent
nucleotides are equal. -/
theorem goldmanCoder_no_homopolymer {X : Type*} (init : Nucleotide)
    (c3 : X → List (Fin 3)) (x : X) {i : ℕ}
    (hi : i + 1 < (goldmanCoder init c3 x).length) :
    (goldmanCoder init c3 x)[i + 1] ≠ (goldmanCoder init c3 x)[i] :=
  goldmanTranscode_no_homopolymer init (c3 x) hi

/-- Stateful Goldman DNA encoding of a stream `xs : List X` of source symbols starting from
initial nucleotide `init`. -/
@[expose] def goldmanStreamEncode {X : Type*} (init : Nucleotide) (c3 : X → List (Fin 3))
    (xs : List X) : List Nucleotide :=
  goldmanTranscode init (xs.map c3).flatten

/-- Definitional unfolding of `goldmanStreamEncode`. -/
theorem goldmanStreamEncode_def {X : Type*} (init : Nucleotide) (c3 : X → List (Fin 3)) :
    goldmanStreamEncode init c3 = fun xs ↦ goldmanTranscode init (xs.map c3).flatten := rfl

/-- Pointwise evaluation of `goldmanStreamEncode`. -/
@[simp, grind =] theorem goldmanStreamEncode_apply {X : Type*} (init : Nucleotide)
    (c3 : X → List (Fin 3)) (xs : List X) :
    goldmanStreamEncode init c3 xs = goldmanTranscode init (xs.map c3).flatten := rfl

/-- Stateful Goldman encoding of any stream of source symbols produces a homopolymer-free
nucleotide sequence. -/
theorem goldmanStreamEncode_no_homopolymer {X : Type*} (init : Nucleotide)
    (c3 : X → List (Fin 3)) (xs : List X) {i : ℕ}
    (hi : i + 1 < (goldmanStreamEncode init c3 xs).length) :
    (goldmanStreamEncode init c3 xs)[i + 1] ≠ (goldmanStreamEncode init c3 xs)[i] :=
  goldmanTranscode_no_homopolymer init (xs.map c3).flatten hi

/-- **Goldman coder entropy bounds**: for any prefix-free ternary code `c3 : X → List (Fin 3)`,
the expected nucleotide length of `goldmanCoder init c3` satisfies
$H_4(p) \le H_3(p) \le L(C_G)$. -/
theorem goldmanCoder_entropy_bounds {X : Type*} [Fintype X] (p : PMF X)
    (init : Nucleotide) {c3 : X → List (Fin 3)}
    (hc3 : InformationTheory.IsPrefixFreeCode c3) :
    InformationTheory.pmfEntropyBase 4 p ≤ InformationTheory.pmfEntropyBase 3 p ∧
      InformationTheory.pmfEntropyBase 3 p ≤
        InformationTheory.expectedCodeLength p (fun x ↦ (goldmanCoder init c3 x).length) := by
  refine ⟨entropy_base4_le_base3 p, ?_⟩
  have h3 := hc3.pmfEntropyBase_le_expectedCodeLength (by simp) p
  simpa using h3

/-! ### Comparison with the Constrained Shannon-Fano DNA Coder -/

/-- **Lower bound for the constrained Shannon-Fano DNA coder**: for any optimal quaternary
prefix-free code $c_{H4}$ and any valid constrained Shannon-Fano coder `sfcCoder items maxHl init`,
$H_4(p) \le L(C_{H4}) \le L(C_{\mathrm{SFC}})$. -/
theorem sfcCoder_lower_bound {X : Type*} [Fintype X] [DecidableEq X] (p : PMF X)
    {c_H4 : X → List Nucleotide} (hc_H4 : isOptimalPrefixFreeCode p c_H4)
    (items : List (X × ℝ)) (maxHl : ℕ) (init : Nucleotide)
    (hnodup : (items.map Prod.fst).Nodup)
    (hcover : ∀ x : X, ∃ w, (x, w) ∈ items) :
    InformationTheory.pmfEntropyBase 4 p ≤
        InformationTheory.expectedCodeLength p (fun x ↦ (c_H4 x).length) ∧
      InformationTheory.expectedCodeLength p (fun x ↦ (c_H4 x).length) ≤
        InformationTheory.expectedCodeLength p
          (fun x ↦ (sfcCoder items maxHl init x).length) :=
  quaternary_huffman_lower_bound p hc_H4
    (sfcCoder_isPrefixFreeCode items maxHl init hnodup hcover)

/-- Whenever `sfcCoder items maxHl init` achieves expected codeword length at most $H_3(p)$,
its expected length lies in $[L(C_{H4}), H_3(p)]$ and is at most that of every Goldman coder. -/
theorem sfcCoder_le_goldmanCoder_of_le_entropy3 {X : Type*} [Fintype X] [DecidableEq X]
    (p : PMF X) {c_H4 : X → List Nucleotide} (hc_H4 : isOptimalPrefixFreeCode p c_H4)
    (items : List (X × ℝ)) (maxHl : ℕ) (init : Nucleotide)
    (hnodup : (items.map Prod.fst).Nodup)
    (hcover : ∀ x : X, ∃ w, (x, w) ∈ items)
    (hobj : InformationTheory.expectedCodeLength p
        (fun x ↦ (sfcCoder items maxHl init x).length) ≤
      InformationTheory.pmfEntropyBase 3 p)
    (init' : Nucleotide) {c3 : X → List (Fin 3)}
    (hc3 : InformationTheory.IsPrefixFreeCode c3) :
    InformationTheory.pmfEntropyBase 4 p ≤
        InformationTheory.expectedCodeLength p (fun x ↦ (c_H4 x).length) ∧
      InformationTheory.expectedCodeLength p (fun x ↦ (c_H4 x).length) ≤
        InformationTheory.expectedCodeLength p
          (fun x ↦ (sfcCoder items maxHl init x).length) ∧
      InformationTheory.expectedCodeLength p
          (fun x ↦ (sfcCoder items maxHl init x).length) ≤
        InformationTheory.expectedCodeLength p
          (fun x ↦ (goldmanCoder init' c3 x).length) := by
  obtain ⟨h1, h2⟩ := sfcCoder_lower_bound p hc_H4 items maxHl init hnodup hcover
  exact ⟨h1, h2, hobj.trans (goldmanCoder_entropy_bounds p init' hc3).2⟩

end Papers.arxiv_2203_09988
