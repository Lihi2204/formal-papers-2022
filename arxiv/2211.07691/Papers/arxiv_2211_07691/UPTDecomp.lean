module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashanth Amireddy, Ankit Garg, Neeraj
   Kayal, Chandan Saha, Bhargav Thankey, "Low-depth arithmetic circuit lower bounds via shifted
   partials", arXiv:2211.07691, https://arxiv.org/abs/2211.07691. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07691.Prelims
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# UPT Formula Log-Product Decomposition and High Residue

Formalization of Sections 5.1–5.2 (`sec_upt_lb.tex:4-188`) and Appendix D (`app_upt_lb.tex:1-61`)
of `arXiv:2211.07691`:

- Algorithm 1 (`rightSplitPos`, `degseq`) and **Lemma 5.1** (`lem:deg-seq`, `degseq_spec`):
  degree sequence `(d₁, …, dₜ)` of a right-heavy (in particular canonical) binary tree `T`, with
  `e_i ∈ (e_{i-1}/3, 2 e_{i-1}/3]`, `d_t = 1`, `e_t = 0`, and `log_3 d + 1 ≤ t ≤ log_{3/2} d + 1`.
- **Lemma 5.2** (`lem:log-pdt`, `upt_log_product_decomp`): every UPT formula `C` with canonical
  parse tree `T` decomposes as `C.polynomial = ∑_{i : Fin s} ∏_{j : Fin t} Q i j` with
  `s ≤ C.nodeCount` and every `Q i j` homogeneous of degree `(degseq T)[j]`.
- Algorithm 2 (`uptM`, `uptE`, `uptJ`, `uptBit`, `uptAlpha`, `uptK`), **Claim 5.4** (`claim:J`,
  `uptJ_spec`), **Claim 5.5** (`fact:1`, `fract_close_or_mem`), **Lemma 5.3** (`lem:uptResLB`,
  `upt_residue_lb`: `residue_k(degseq T) ≥ (log_3 d - 10) / 216`), and `uptK_bounds`
  (`d / 30 ≤ uptK (degseq T) ≤ d / 26` for `d ≥ 3^4`).
-/

public section

namespace Papers.arxiv_2211_07691

open MvPolynomial Cslib.Circuits.Arithmetic

variable {K : Type*} [Field K]

/-! ### Algorithm 1 and Lemma 5.1: Degree sequence of a right-heavy binary tree -/

section DegreeSequence

/-- Rightmost-path node `v` from Algorithm 1 (`sec_upt_lb.tex:23-26`): the deepest node on the
rightmost path of `T` whose subtree has strictly more than `d / 3` leaves
(i.e. `d < 3 * leaves`). -/
@[expose]
def rightSplitPos (d : ℕ) : BinTree → List Bool
  | .leaf => []
  | .node _ r => if d < 3 * r.leaves then true :: rightSplitPos d r else []

theorem validPos_rightSplitPos (d : ℕ) (T : BinTree) : T.ValidPos (rightSplitPos d T) := by
  induction T with
  | leaf => trivial
  | node l r _ ihr =>
    dsimp only [rightSplitPos]
    split_ifs
    · exact ihr
    · trivial

theorem rightSplitPos_spec {d : ℕ} {T : BinTree} (hrh : T.IsRightHeavy)
    (hd : 2 ≤ d) (hgt : d < 3 * T.leaves) :
    d < 3 * (T.subtree (rightSplitPos d T)).leaves ∧
    3 * (T.subtree (rightSplitPos d T)).leaves ≤ 2 * d := by
  induction T with
  | leaf =>
    simp only [BinTree.leaves_leaf] at hgt
    simp only [rightSplitPos, BinTree.subtree_nil, BinTree.leaves_leaf]
    omega
  | node l r _ ihr =>
    simp only [BinTree.leaves_node] at hgt
    dsimp only [rightSplitPos]
    split_ifs with h
    · exact ihr hrh.2.2 h
    · simp only [BinTree.subtree_nil, BinTree.leaves_node]
      have hlr : l.leaves ≤ r.leaves := hrh.1
      omega

theorem leaves_subtree_rightSplitPos_lt {T : BinTree} (hrh : T.IsRightHeavy) (h2 : 2 ≤ T.leaves) :
    (T.subtree (rightSplitPos T.leaves T)).leaves < T.leaves := by
  have h := (rightSplitPos_spec hrh h2 (by omega)).2
  omega

theorem isRightHeavy_subtree {T : BinTree} (hrh : T.IsRightHeavy) {p : List Bool}
    (hp : T.ValidPos p) : (T.subtree p).IsRightHeavy := by
  induction p generalizing T with
  | nil => simpa [BinTree.subtree_nil] using hrh
  | cons b p ih =>
    cases T with
    | leaf => exact hp.elim
    | node l r =>
      cases b
      · exact ih hrh.2.1 hp
      · exact ih hrh.2.2 hp

theorem leaves_subtree_le {T : BinTree} {p : List Bool} (hp : T.ValidPos p) :
    (T.subtree p).leaves ≤ T.leaves := by
  induction p generalizing T with
  | nil => simp [BinTree.subtree_nil]
  | cons b p ih =>
    cases T with
    | leaf => exact hp.elim
    | node l r =>
      cases b
      · exact (ih hp).trans (by rw [BinTree.leaves_node]; omega)
      · exact (ih hp).trans (by rw [BinTree.leaves_node]; omega)

/-- **Algorithm 1 (`degseq`)** (`sec_upt_lb.tex:8-33`): degree sequence `(d₁, …, dₜ)` of a
right-heavy binary tree `T`. -/
@[expose]
def degseq (T : BinTree) : List ℕ :=
  match T with
  | .leaf => [1]
  | .node l r =>
    let d := l.leaves + r.leaves
    let Tv := (BinTree.node l r).subtree (rightSplitPos d (.node l r))
    if _h : Tv.leaves < d then
      (d - Tv.leaves) :: degseq Tv
    else [d]
termination_by T.leaves

theorem degseq_leaf : degseq .leaf = [1] := by
  rw [degseq]

theorem degseq_node_of_isRightHeavy {l r : BinTree} (hrh : (BinTree.node l r).IsRightHeavy) :
    degseq (.node l r) =
      ((l.leaves + r.leaves) -
          ((BinTree.node l r).subtree (rightSplitPos (l.leaves + r.leaves) (.node l r))).leaves) ::
        degseq ((BinTree.node l r).subtree (rightSplitPos (l.leaves + r.leaves) (.node l r))) := by
  have h2 : 2 ≤ (BinTree.node l r).leaves := by
    have := l.leaves_pos; have := r.leaves_pos; simp; omega
  have hlt := leaves_subtree_rightSplitPos_lt hrh h2
  rw [degseq]
  simp only [BinTree.leaves_node] at hlt
  simp [hlt]

/-- Remaining leaf count `e_i = d - ∑_{j < i} d_j` (`sec_upt_lb.tex:39`). -/
@[expose]
def uptE (L : List ℕ) (i : ℕ) : ℕ := L.sum - (L.take i).sum

/-- Core arithmetic properties of `degseq T` for a right-heavy binary tree `T`. -/
theorem degseq_nat_props {T : BinTree} (hrh : T.IsRightHeavy) :
    let L := degseq T
    L.sum = T.leaves ∧
    (∀ x ∈ L, 1 ≤ x) ∧
    1 ≤ L.length ∧
    L[L.length - 1]? = some 1 ∧
    ∀ i, 1 ≤ i → i < L.length →
      uptE L (i - 1) < 3 * uptE L i ∧ 3 * uptE L i ≤ 2 * uptE L (i - 1) := by
  suffices h : ∀ (d : ℕ) (T : BinTree), T.leaves = d → T.IsRightHeavy →
      let L := degseq T
      L.sum = T.leaves ∧
      (∀ x ∈ L, 1 ≤ x) ∧
      1 ≤ L.length ∧
      L[L.length - 1]? = some 1 ∧
      ∀ i, 1 ≤ i → i < L.length →
        uptE L (i - 1) < 3 * uptE L i ∧ 3 * uptE L i ≤ 2 * uptE L (i - 1) from
    h T.leaves T rfl hrh
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro T hd hrh
    cases T with
    | leaf =>
      rw [degseq_leaf]
      refine ⟨rfl, fun x hx => by simp at hx; omega, by simp, by simp,
        fun i hi hlt => by simp at hlt; omega⟩
    | node l r =>
      have hd2 : 2 ≤ d := by
        have := l.leaves_pos; have := r.leaves_pos; simp at hd; omega
      set p := rightSplitPos d (.node l r)
      set Tv := (BinTree.node l r).subtree p
      have hp_valid : (BinTree.node l r).ValidPos p := validPos_rightSplitPos d (.node l r)
      have hTv_rh : Tv.IsRightHeavy := isRightHeavy_subtree hrh hp_valid
      have hTv_spec : d < 3 * Tv.leaves ∧ 3 * Tv.leaves ≤ 2 * d :=
        rightSplitPos_spec hrh hd2 (by omega)
      have hTv_lt : Tv.leaves < d := by omega
      have hdeg_eq : degseq (.node l r) = (d - Tv.leaves) :: degseq Tv := by
        have h := degseq_node_of_isRightHeavy hrh
        rw [BinTree.leaves_node] at hd
        simpa only [hd, p, Tv] using h
      obtain ⟨hsum', hpos', hlen', hlast', he'⟩ := ih Tv.leaves hTv_lt Tv rfl hTv_rh
      dsimp only
      rw [hdeg_eq]
      have hsum : ((d - Tv.leaves) :: degseq Tv).sum = d := by
        simp [List.sum_cons, hsum']; omega
      refine ⟨by rw [hsum, hd], fun x hx => ?_, by simp, ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact hpos' x hx'
      · simp only [List.length_cons, Nat.add_sub_cancel]
        rcases hlen_cases : (degseq Tv).length with _ | m
        · omega
        · simp only [List.getElem?_cons_succ]
          simpa [hlen_cases] using hlast'
      · intro i hi hlt
        simp only [List.length_cons] at hlt
        cases i with
        | zero => omega
        | succ i' =>
          cases i' with
          | zero =>
            simp only [Nat.sub_self, uptE, hsum, List.take_zero, List.sum_nil, Nat.sub_zero,
              List.take_succ_cons, List.sum_cons]
            omega
          | succ i'' =>
            have h1 : uptE ((d - Tv.leaves) :: degseq Tv) (i'' + 1) = uptE (degseq Tv) i'' := by
              simp only [uptE, hsum, hsum', List.take_succ_cons, List.sum_cons]
              omega
            have h2 : uptE ((d - Tv.leaves) :: degseq Tv) (i'' + 1 + 1) =
                uptE (degseq Tv) (i'' + 1) := by
              simp only [uptE, hsum, hsum', List.take_succ_cons, List.sum_cons]
              omega
            have hsub : i'' + 1 + 1 - 1 = i'' + 1 := by omega
            rw [hsub, h1, h2]
            exact he' (i'' + 1) (by omega) (by omega)

/-- **Lemma 5.1 (`lem:deg-seq`)** (`sec_upt_lb.tex:37-40`, `app_upt_lb.tex:2-6`):
for any canonical (or right-heavy) binary tree `T` with `d = T.leaves ≥ 1` and
`L = degseq T`, letting `t = L.length`, we have `L.sum = d`, `d_t = 1`, `e_t = 0`,
`e_i ∈ (e_{i-1}/3, 2 e_{i-1}/3]` for `1 ≤ i ≤ t - 1`, and
`log_3 d + 1 ≤ t ≤ log_{3/2} d + 1`. -/
theorem degseq_spec {T : BinTree} (hrh : T.IsRightHeavy) :
    let L := degseq T
    let d := T.leaves
    let t := L.length
    L.sum = d ∧
    (∀ x ∈ L, 1 ≤ x) ∧
    1 ≤ t ∧
    L[t - 1]? = some 1 ∧
    uptE L t = 0 ∧
    uptE L (t - 1) = 1 ∧
    (∀ i, 1 ≤ i → i ≤ t - 1 →
      (uptE L (i - 1) : ℝ) / 3 < (uptE L i : ℝ) ∧
      (uptE L i : ℝ) ≤ 2 * (uptE L (i - 1) : ℝ) / 3) ∧
    Real.logb 3 (d : ℝ) + 1 ≤ (t : ℝ) ∧
    (t : ℝ) ≤ Real.logb (3 / 2 : ℝ) (d : ℝ) + 1 := by
  obtain ⟨hsum, hpos, hlen, hlast, he⟩ := degseq_nat_props hrh
  set L := degseq T
  set d := T.leaves
  set t := L.length
  have hd_pos : 0 < d := T.leaves_pos
  have het : uptE L t = 0 := by simp [uptE, t]
  have het1 : uptE L (t - 1) = 1 := by
    have hsplit : L = L.take (t - 1) ++ [1] := by
      have hdrop : L.drop (t - 1) = [1] := by
        have hlt : t - 1 < L.length := by omega
        have hget : L[t - 1] = 1 := by
          have := List.getElem?_eq_getElem hlt
          rw [hlast] at this
          exact Option.some.inj this.symm
        rw [List.drop_eq_getElem_cons hlt, hget]
        have hdrop_nil : L.drop (t - 1 + 1) = [] := by
          rw [List.drop_eq_nil_iff]; omega
        rw [hdrop_nil]
      conv_lhs => rw [← List.take_append_drop (t - 1) L, hdrop]
    have hsum_split : L.sum = (L.take (t - 1)).sum + 1 := by
      conv_lhs => rw [hsplit]
      simp
    simp only [uptE, hsum_split]; omega
  -- By induction on `i ≤ t - 1`, `d < 3^i * e_i` (when `i ≥ 1`, or `d ≤ 3^i * e_i`) and `3^i * e_i
  -- ≤ 2^i * d`.
  have hgeom : ∀ i, i ≤ t - 1 →
      d ≤ 3 ^ i * uptE L i ∧ 3 ^ i * uptE L i ≤ 2 ^ i * d := by
    intro i hi
    induction i with
    | zero =>
      simp [uptE, hsum]
    | succ i ih =>
      obtain ⟨hlo, hhi⟩ := ih (by omega)
      obtain ⟨hlt, hle⟩ := he (i + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hlt hle
      constructor
      · calc d ≤ 3 ^ i * uptE L i := hlo
          _ ≤ 3 ^ i * (3 * uptE L (i + 1)) := Nat.mul_le_mul_left _ hlt.le
          _ = 3 ^ (i + 1) * uptE L (i + 1) := by rw [pow_succ]; ring
      · calc 3 ^ (i + 1) * uptE L (i + 1) = 3 ^ i * (3 * uptE L (i + 1)) := by rw [pow_succ]; ring
          _ ≤ 3 ^ i * (2 * uptE L i) := Nat.mul_le_mul_left _ hle
          _ = 2 * (3 ^ i * uptE L i) := by ring
          _ ≤ 2 * (2 ^ i * d) := Nat.mul_le_mul_left 2 hhi
          _ = 2 ^ (i + 1) * d := by rw [pow_succ]; ring
  obtain ⟨hd_le3, h3_le2d⟩ := hgeom (t - 1) le_rfl
  rw [het1, mul_one] at hd_le3 h3_le2d
  have hlog3 : Real.logb 3 (d : ℝ) + 1 ≤ (t : ℝ) := by
    have hR : (d : ℝ) ≤ (3 : ℝ) ^ (t - 1) := by exact_mod_cast hd_le3
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 3) (by positivity) hR
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    have ht1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (R := ℝ) hlen
    linarith
  have hlog32 : (t : ℝ) ≤ Real.logb (3 / 2 : ℝ) (d : ℝ) + 1 := by
    have hR : (3 / 2 : ℝ) ^ (t - 1) ≤ (d : ℝ) := by
      have h32 : (3 : ℝ) ^ (t - 1) ≤ (2 : ℝ) ^ (t - 1) * (d : ℝ) := by exact_mod_cast h3_le2d
      rw [div_pow, div_le_iff₀ (by positivity)]
      linarith
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 3 / 2) (by positivity) hR
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    have ht1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (R := ℝ) hlen
    linarith
  refine ⟨hsum, hpos, hlen, hlast, het, het1, fun i hi1 hit => ?_, hlog3, hlog32⟩
  obtain ⟨hlt, hle⟩ := he i hi1 (by omega)
  have hltR : (uptE L (i - 1) : ℝ) < 3 * (uptE L i : ℝ) := by exact_mod_cast hlt
  have hleR : 3 * (uptE L i : ℝ) ≤ 2 * (uptE L (i - 1) : ℝ) := by exact_mod_cast hle
  exact ⟨by linarith, by linarith⟩

end DegreeSequence

/-! ### Lemma 5.2: Log-product decomposition of UPT formulas -/

section LogProductDecomp

/-- If a binary-multiplication formula has no parse trees, it computes the zero polynomial. -/
theorem polynomial_eq_zero_of_parseTrees_empty {n : ℕ} {C : SPFormula K n}
    (hbin : IsBinaryMulFormula C) (hempty : parseTrees C = ∅) :
    C.polynomial = 0 := by
  induction C with
  | input i =>
    simp [parseTrees_input] at hempty
  | gate op args ih =>
    cases op with
    | const a => exact hbin.elim
    | add m c =>
      rw [SPFormula.polynomial_add]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : parseTrees (args j) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem] at hempty ⊢
        intro T hT
        apply hempty T
        simp only [parseTrees_add_gate, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨j, hT⟩
      rw [ih j (hbin j) hj, mul_zero]
    | mul m =>
      obtain ⟨rfl, hargs⟩ := hbin
      simp only [parseTrees_mul_two_gate, Finset.image_eq_empty, Finset.product_eq_empty] at hempty
      rw [SPFormula.polynomial_mul, Fin.prod_univ_two]
      rcases hempty with h0 | h1
      · rw [ih 0 (hargs 0) h0, zero_mul]
      · rw [ih 1 (hargs 1) h1, mul_zero]

/-- Every UPT formula with canonical parse tree `T` computes a homogeneous polynomial of degree
`T.leaves`. -/
theorem isHomogeneous_of_isUPTFormula {n : ℕ} {C : SPFormula K n} {T : BinTree}
    (hupt : IsUPTFormula C T) : C.polynomial.IsHomogeneous T.leaves := by
  induction C generalizing T with
  | input i =>
    have hleaf : BinTree.leaf.canon = T := hupt.2.2 .leaf (by simp [parseTrees_input])
    rw [← hleaf, BinTree.canon_leaf, BinTree.leaves_leaf, SPFormula.polynomial_input]
    exact isHomogeneous_X K i
  | gate op args ih =>
    cases op with
    | const a => exact hupt.1.elim
    | add m c =>
      rw [SPFormula.polynomial_add]
      refine IsHomogeneous.sum _ _ _ fun j _ => ?_
      have hj_upt : IsUPTFormula (args j) T :=
        ⟨hupt.1 j, hupt.2.1, fun P hP => hupt.2.2 P (by
          simp only [parseTrees_add_gate, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨j, hP⟩)⟩
      exact (ih j hj_upt).C_mul (c j)
    | mul m =>
      obtain ⟨rfl, hargs⟩ := hupt.1
      by_cases h0 : parseTrees (args 0) = ∅
      · rw [SPFormula.polynomial_mul, Fin.prod_univ_two,
          polynomial_eq_zero_of_parseTrees_empty (hargs 0) h0, zero_mul]
        exact isHomogeneous_zero _ _ _
      · by_cases h1 : parseTrees (args 1) = ∅
        · rw [SPFormula.polynomial_mul, Fin.prod_univ_two,
            polynomial_eq_zero_of_parseTrees_empty (hargs 1) h1, mul_zero]
          exact isHomogeneous_zero _ _ _
        · obtain ⟨P₀, hP₀⟩ := Finset.nonempty_iff_ne_empty.mpr h0
          obtain ⟨P₁, hP₁⟩ := Finset.nonempty_iff_ne_empty.mpr h1
          have hmem : ∀ Q₀ ∈ parseTrees (args 0), ∀ Q₁ ∈ parseTrees (args 1),
              (BinTree.node Q₀ Q₁).canon = T := fun Q₀ hQ₀ Q₁ hQ₁ =>
            hupt.2.2 (.node Q₀ Q₁) (by
              simp only [parseTrees_mul_two_gate, Finset.mem_image, Finset.mem_product]
              exact ⟨⟨Q₀, Q₁⟩, ⟨hQ₀, hQ₁⟩, rfl⟩)
          have hT_eq : (BinTree.node P₀ P₁).canon = T := hmem P₀ hP₀ P₁ hP₁
          -- Both children are themselves UPT with canonical trees `P₀.canon` and `P₁.canon`!
          have hpair : ∀ Q₀ Q₁ : BinTree, (BinTree.node Q₀ Q₁).canon = (BinTree.node P₀ P₁).canon →
              (Q₀.canon = P₀.canon ∧ Q₁.canon = P₁.canon) ∨
              (Q₀.canon = P₁.canon ∧ Q₁.canon = P₀.canon) := by
            intro Q₀ Q₁ heq
            rw [BinTree.canon_node, BinTree.canon_node] at heq
            split_ifs at heq <;> injection heq with hA hB
            · exact Or.inl ⟨hB, hA⟩
            · exact Or.inr ⟨hB, hA⟩
            · exact Or.inr ⟨hA, hB⟩
            · exact Or.inl ⟨hA, hB⟩
          have hQ₀_const : ∀ Q₀ ∈ parseTrees (args 0), Q₀.canon = P₀.canon := by
            intro Q₀ hQ₀
            rcases hpair Q₀ P₁ ((hmem Q₀ hQ₀ P₁ hP₁).trans hT_eq.symm) with ⟨hA, _⟩ | ⟨hA, hB⟩
            · exact hA
            · exact hA.trans hB
          have hQ₁_const : ∀ Q₁ ∈ parseTrees (args 1), Q₁.canon = P₁.canon := by
            intro Q₁ hQ₁
            rcases hpair P₀ Q₁ ((hmem P₀ hP₀ Q₁ hQ₁).trans hT_eq.symm) with ⟨_, hB⟩ | ⟨hA, hB⟩
            · exact hB
            · exact hB.trans hA
          have hupt0 : IsUPTFormula (args 0) P₀.canon :=
            ⟨hargs 0, (BinTree.canon_canon P₀).symm, hQ₀_const⟩
          have hupt1 : IsUPTFormula (args 1) P₁.canon :=
            ⟨hargs 1, (BinTree.canon_canon P₁).symm, hQ₁_const⟩
          have hdeg_sum : P₀.canon.leaves + P₁.canon.leaves = T.leaves := by
            rw [← hT_eq, BinTree.leaves_canon, BinTree.leaves_canon, BinTree.leaves_canon,
              BinTree.leaves_node]
          rw [SPFormula.polynomial_mul, Fin.prod_univ_two, ← hdeg_sum]
          exact (ih 0 hupt0).mul (ih 1 hupt1)

/-- Helper: splitting a UPT formula `C` with canonical parse tree `T` at any valid node position
`p` in `T` yields `s` homogeneous context polynomials `A i` (of degree
`T.leaves - (T.subtree p).leaves`) and UPT subformulas `G i` with canonical tree `T.subtree p`
satisfying `C.polynomial = ∑ i, A i * (G i).polynomial` and `∑ i, (G i).nodeCount ≤ C.nodeCount`. -/
private theorem split_upt_at_pos {n : ℕ} (C : SPFormula K n) :
    ∀ (T : BinTree) (p : List Bool),
      IsUPTFormula C T → T.ValidPos p →
      ∃ (s : ℕ) (A : Fin s → MvPolynomial (Fin n) K) (G : Fin s → SPFormula K n),
        (∀ i, (A i).IsHomogeneous (T.leaves - (T.subtree p).leaves)) ∧
        (∀ i, IsUPTFormula (G i) (T.subtree p)) ∧
        C.polynomial = ∑ i : Fin s, A i * (G i).polynomial ∧
        (∑ i : Fin s, (G i).nodeCount) ≤ C.nodeCount := by
  classical
  induction C with
  | input v =>
    intro T p hupt hp
    have hT_leaf : T = .leaf := (hupt.2.2 .leaf (by simp [parseTrees_input])).symm
    subst hT_leaf
    cases p with
    | nil =>
      refine ⟨1, fun _ => 1, fun _ => .input v, ?_, ?_, ?_, ?_⟩
      · intro _; simp only [BinTree.subtree_nil, Nat.sub_self]; exact isHomogeneous_one (Fin n) K
      · intro _; exact hupt
      · simp
      · simp
    | cons _ _ => exact hp.elim
  | gate op args ih =>
    intro T p hupt hp
    cases p with
    | nil =>
      refine ⟨1, fun _ => 1, fun _ => .gate op args, ?_, ?_, ?_, ?_⟩
      · intro _; simp only [BinTree.subtree_nil, Nat.sub_self]; exact isHomogeneous_one (Fin n) K
      · intro _; simpa [BinTree.subtree_nil] using hupt
      · simp
      · simp
    | cons b p' =>
      cases T with
      | leaf => exact hp.elim
      | node Tl Tr =>
        have hTl_canon : Tl = Tl.canon := by
          simpa [BinTree.subtree_node_false, BinTree.subtree_nil] using
            (BinTree.canon_subtree_of_canon hupt.2.1 (p := [false])
              (by simp [BinTree.validPos_node_false, BinTree.validPos_nil])).symm
        have hTr_canon : Tr = Tr.canon := by
          simpa [BinTree.subtree_node_true, BinTree.subtree_nil] using
            (BinTree.canon_subtree_of_canon hupt.2.1 (p := [true])
              (by simp [BinTree.validPos_node_true, BinTree.validPos_nil])).symm
        cases op with
        | const a => exact hupt.1.elim
        | add m c =>
          have hchild : ∀ j : Fin m,
              ∃ (sj : ℕ) (Aj : Fin sj → MvPolynomial (Fin n) K) (Gj : Fin sj → SPFormula K n),
                (∀ i, (Aj i).IsHomogeneous
                  ((BinTree.node Tl Tr).leaves - ((BinTree.node Tl Tr).subtree (b :: p')).leaves)) ∧
                (∀ i, IsUPTFormula (Gj i) ((BinTree.node Tl Tr).subtree (b :: p'))) ∧
                SPFormula.polynomial (args j) = ∑ i : Fin sj, Aj i * (Gj i).polynomial ∧
                (∑ i : Fin sj, (Gj i).nodeCount) ≤ (args j).nodeCount := fun j =>
            ih j (.node Tl Tr) (b :: p')
              ⟨hupt.1 j, hupt.2.1, fun P hP => hupt.2.2 P (by
                simp only [parseTrees_add_gate, Finset.mem_biUnion, Finset.mem_univ, true_and]
                exact ⟨j, hP⟩)⟩
              hp
          choose sF AF GF hAF_hom hGF_upt hpoly_j hnc_j using hchild
          let SType := Σ j : Fin m, Fin (sF j)
          let eqS : SType ≃ Fin (Fintype.card SType) := Fintype.equivFin SType
          refine ⟨Fintype.card SType,
            fun u => C (c (eqS.symm u).1) * AF (eqS.symm u).1 (eqS.symm u).2,
            fun u => GF (eqS.symm u).1 (eqS.symm u).2,
            fun u => (hAF_hom _ _).C_mul _,
            fun u => hGF_upt _ _, ?_, ?_⟩
          · change (SPFormula.add c args).polynomial = _
            rw [SPFormula.polynomial_add]
            have hrew : ∑ u : Fin (Fintype.card SType),
                C (c (eqS.symm u).1) * AF (eqS.symm u).1 (eqS.symm u).2 *
                  (GF (eqS.symm u).1 (eqS.symm u).2).polynomial =
                ∑ x : SType, C (c x.1) * AF x.1 x.2 * (GF x.1 x.2).polynomial :=
              Equiv.sum_comp eqS.symm fun x : SType =>
                C (c x.1) * AF x.1 x.2 * (GF x.1 x.2).polynomial
            rw [hrew, Fintype.sum_sigma]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hpoly_j j, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
          · have hrew : ∑ u : Fin (Fintype.card SType),
                (GF (eqS.symm u).1 (eqS.symm u).2).nodeCount =
                ∑ x : SType, (GF x.1 x.2).nodeCount :=
              Equiv.sum_comp eqS.symm fun x : SType => (GF x.1 x.2).nodeCount
            rw [hrew, Fintype.sum_sigma, Cslib.Circuits.Formula.nodeCount_gate]
            calc ∑ j : Fin m, ∑ i : Fin (sF j), (GF j i).nodeCount
                ≤ ∑ j : Fin m, (args j).nodeCount := Finset.sum_le_sum fun j _ => hnc_j j
              _ ≤ (∑ j : Fin m, (args j).nodeCount) + 1 := Nat.le_succ _
        | mul m =>
          obtain ⟨rfl, hargs⟩ := hupt.1
          by_cases h0 : parseTrees (args 0) = ∅
          · refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_, by simp⟩
            change (SPFormula.mul args).polynomial = _
            rw [SPFormula.polynomial_mul, Fin.prod_univ_two,
              polynomial_eq_zero_of_parseTrees_empty (hargs 0) h0, zero_mul]
            simp
          · by_cases h1 : parseTrees (args 1) = ∅
            · refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, ?_, by simp⟩
              change (SPFormula.mul args).polynomial = _
              rw [SPFormula.polynomial_mul, Fin.prod_univ_two,
                polynomial_eq_zero_of_parseTrees_empty (hargs 1) h1, mul_zero]
              simp
            · obtain ⟨P₀, hP₀⟩ := Finset.nonempty_iff_ne_empty.mpr h0
              obtain ⟨P₁, hP₁⟩ := Finset.nonempty_iff_ne_empty.mpr h1
              have hmem : ∀ Q₀ ∈ parseTrees (args 0), ∀ Q₁ ∈ parseTrees (args 1),
                  (BinTree.node Q₀ Q₁).canon = .node Tl Tr := fun Q₀ hQ₀ Q₁ hQ₁ =>
                hupt.2.2 (.node Q₀ Q₁) (by
                  simp only [parseTrees_mul_two_gate, Finset.mem_image, Finset.mem_product]
                  exact ⟨⟨Q₀, Q₁⟩, ⟨hQ₀, hQ₁⟩, rfl⟩)
              have hpair : ∀ Q₀ Q₁ : BinTree, (BinTree.node Q₀ Q₁).canon = .node Tl Tr →
                  (Q₀.canon = Tl ∧ Q₁.canon = Tr) ∨ (Q₀.canon = Tr ∧ Q₁.canon = Tl) := by
                intro Q₀ Q₁ heq
                rw [BinTree.canon_node] at heq
                split_ifs at heq <;> injection heq with hA hB
                · exact Or.inr ⟨hB, hA⟩
                · exact Or.inl ⟨hA, hB⟩
              have hsplit_upt :
                  (IsUPTFormula (args 0) Tl ∧ IsUPTFormula (args 1) Tr) ∨
                  (IsUPTFormula (args 0) Tr ∧ IsUPTFormula (args 1) Tl) := by
                rcases hpair P₀ P₁ (hmem P₀ hP₀ P₁ hP₁) with ⟨h0l, h1r⟩ | ⟨h0r, h1l⟩
                · left
                  refine ⟨⟨hargs 0, hTl_canon, fun Q₀ hQ₀ => ?_⟩,
                    ⟨hargs 1, hTr_canon, fun Q₁ hQ₁ => ?_⟩⟩
                  · rcases hpair Q₀ P₁ (hmem Q₀ hQ₀ P₁ hP₁) with ⟨hA, _⟩ | ⟨hA, hB⟩
                    · exact hA
                    · exact hA.trans (hB.symm.trans h1r).symm
                  · rcases hpair P₀ Q₁ (hmem P₀ hP₀ Q₁ hQ₁) with ⟨_, hB⟩ | ⟨hA, hB⟩
                    · exact hB
                    · exact hB.trans (h0l.symm.trans hA)
                · right
                  refine ⟨⟨hargs 0, hTr_canon, fun Q₀ hQ₀ => ?_⟩,
                    ⟨hargs 1, hTl_canon, fun Q₁ hQ₁ => ?_⟩⟩
                  · rcases hpair Q₀ P₁ (hmem Q₀ hQ₀ P₁ hP₁) with ⟨hA, hB⟩ | ⟨hA, _⟩
                    · exact hA.trans (h1l.symm.trans hB)
                    · exact hA
                  · rcases hpair P₀ Q₁ (hmem P₀ hP₀ Q₁ hQ₁) with ⟨hA, hB⟩ | ⟨_, hB⟩
                    · exact hB.trans (hA.symm.trans h0r).symm
                    · exact hB
              -- Helper for selecting child `u` (matching target subtree `Tu`) and other child `v`
              -- (`Tv`).
              have hstep : ∀ (u v : Fin 2) (huv : u ≠ v) (Tu Tv : BinTree),
                  IsUPTFormula (args u) Tu → IsUPTFormula (args v) Tv →
                  Tu.ValidPos p' →
                  (BinTree.node Tl Tr).subtree (b :: p') = Tu.subtree p' →
                  (BinTree.node Tl Tr).leaves = Tu.leaves + Tv.leaves →
                  ∃ (s : ℕ) (A : Fin s → MvPolynomial (Fin n) K) (G : Fin s → SPFormula K n),
                    (∀ i, (A i).IsHomogeneous
                      ((BinTree.node Tl Tr).leaves -
                        ((BinTree.node Tl Tr).subtree (b :: p')).leaves)) ∧
                    (∀ i, IsUPTFormula (G i) ((BinTree.node Tl Tr).subtree (b :: p'))) ∧
                    (SPFormula.mul args).polynomial = ∑ i : Fin s, A i * (G i).polynomial ∧
                    (∑ i : Fin s, (G i).nodeCount) ≤ (SPFormula.mul args).nodeCount := by
                intro u v huv Tu Tv hu hv hTu_vp hsub_eq hleaves_eq
                obtain ⟨s, A', G, hA'_hom, hG_upt, hpoly_u, hnc_u⟩ := ih u Tu p' hu hTu_vp
                have hv_hom : (SPFormula.polynomial (args v)).IsHomogeneous Tv.leaves :=
                  isHomogeneous_of_isUPTFormula hv
                have hle_sub : (Tu.subtree p').leaves ≤ Tu.leaves := leaves_subtree_le hTu_vp
                have hdeg_eq : Tv.leaves + (Tu.leaves - (Tu.subtree p').leaves) =
                    (BinTree.node Tl Tr).leaves -
                      ((BinTree.node Tl Tr).subtree (b :: p')).leaves := by
                  rw [hsub_eq, hleaves_eq]; omega
                refine ⟨s, fun i => SPFormula.polynomial (args v) * A' i, G, ?_, ?_, ?_, ?_⟩
                · intro i
                  rw [← hdeg_eq]
                  exact hv_hom.mul (hA'_hom i)
                · intro i
                  rw [hsub_eq]
                  exact hG_upt i
                · rw [SPFormula.polynomial_mul, Fin.prod_univ_two]
                  have hprod_uv : SPFormula.polynomial (args 0) * SPFormula.polynomial (args 1) =
                      SPFormula.polynomial (args v) * SPFormula.polynomial (args u) := by
                    fin_cases u <;> fin_cases v
                    · exact absurd rfl huv
                    · exact mul_comm _ _
                    · rfl
                    · exact absurd rfl huv
                  rw [hprod_uv, hpoly_u, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => by ring
                · rw [Cslib.Circuits.Formula.nodeCount_gate, Fin.sum_univ_two]
                  have hle_u : (args u).nodeCount ≤ (args 0).nodeCount + (args 1).nodeCount := by
                    fin_cases u
                    · exact Nat.le_add_right _ _
                    · exact Nat.le_add_left _ _
                  omega
              cases b with
              | false =>
                rcases hsplit_upt with ⟨h0l, h1r⟩ | ⟨h0r, h1l⟩
                · exact hstep 0 1 (by decide) Tl Tr h0l h1r hp rfl rfl
                · exact hstep 1 0 (by decide) Tl Tr h1l h0r hp rfl rfl
              | true =>
                rcases hsplit_upt with ⟨h0l, h1r⟩ | ⟨h0r, h1l⟩
                · exact hstep 1 0 (by decide) Tr Tl h1r h0l hp rfl (by simp [add_comm])
                · exact hstep 0 1 (by decide) Tr Tl h0r h1l hp rfl (by simp [add_comm])

/-- **Lemma 5.2 (Log-product decomposition of UPT formulas)** (`lem:log-pdt`,
`sec_upt_lb.tex:44-48`, `app_upt_lb.tex:8-52`):
for any UPT formula `C : SPFormula K n` with canonical parse tree `T`, letting `L := degseq T`,
there exist `s ≤ C.nodeCount` and homogeneous polynomials `Q i j` of degree `L.get j` such that
`C.polynomial = ∑_{i : Fin s} ∏_{j : Fin L.length} Q i j`. -/
theorem upt_log_product_decomp {n : ℕ} {C : SPFormula K n} {T : BinTree}
    (hupt : IsUPTFormula C T) :
    let L := degseq T
    ∃ (s : ℕ) (Q : Fin s → Fin L.length → MvPolynomial (Fin n) K),
      s ≤ C.nodeCount ∧
      (∀ i j, (Q i j).IsHomogeneous (L.get j)) ∧
      C.polynomial = ∑ i : Fin s, ∏ j : Fin L.length, Q i j := by
  classical
  suffices h : ∀ (d : ℕ) (T : BinTree), T.leaves = d →
      ∀ (C : SPFormula K n), IsUPTFormula C T →
        ∃ (s : ℕ) (Q : Fin s → Fin (degseq T).length → MvPolynomial (Fin n) K),
          s ≤ C.nodeCount ∧
          (∀ i j, (Q i j).IsHomogeneous ((degseq T).get j)) ∧
          C.polynomial = ∑ i : Fin s, ∏ j : Fin (degseq T).length, Q i j from
    h T.leaves T rfl C hupt
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro T hd C hupt
    have hrh : T.IsRightHeavy := by rw [hupt.2.1]; exact BinTree.canon_isRightHeavy T
    cases T with
    | leaf =>
      have hL : degseq .leaf = [1] := degseq_leaf
      have hhom : C.polynomial.IsHomogeneous 1 := isHomogeneous_of_isUPTFormula hupt
      have hnc : 1 ≤ C.nodeCount := by
        cases C with
        | input _ => simp [Cslib.Circuits.Formula.nodeCount_input]
        | gate _ _ => rw [Cslib.Circuits.Formula.nodeCount_gate]; omega
      refine ⟨1, fun _ _ => C.polynomial, hnc, ?_, ?_⟩
      · intro _ j
        have h1 : (degseq .leaf).get j = 1 := by
          have hmem : (degseq .leaf).get j ∈ [1] := hL ▸ List.get_mem (degseq .leaf) j
          exact List.mem_singleton.mp hmem
        rw [h1]; exact hhom
      · have hlen : (degseq .leaf).length = 1 := by simp [hL]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hlen, pow_one]
    | node l r =>
      have hd2 : 2 ≤ d := by
        have := l.leaves_pos; have := r.leaves_pos; simp at hd; omega
      set p := rightSplitPos d (.node l r)
      set Tv := (BinTree.node l r).subtree p
      have hp_valid : (BinTree.node l r).ValidPos p := validPos_rightSplitPos d (.node l r)
      have hTv_lt : Tv.leaves < d := by
        have := leaves_subtree_rightSplitPos_lt hrh (by omega)
        simpa [hd, p, Tv] using this
      have hdeg_eq : degseq (.node l r) = (d - Tv.leaves) :: degseq Tv := by
        have h := degseq_node_of_isRightHeavy hrh
        rw [BinTree.leaves_node] at hd
        simpa only [hd, p, Tv] using h
      obtain ⟨s₁, A, G, hA_hom, hG_upt, hC_split, hG_nc⟩ :=
        split_upt_at_pos C (.node l r) p hupt hp_valid
      have hsub_ih : ∀ i : Fin s₁,
          ∃ (mi : ℕ) (Qi : Fin mi → Fin (degseq Tv).length → MvPolynomial (Fin n) K),
            mi ≤ (G i).nodeCount ∧
            (∀ u j, (Qi u j).IsHomogeneous ((degseq Tv).get j)) ∧
            (G i).polynomial = ∑ u : Fin mi, ∏ j : Fin (degseq Tv).length, Qi u j :=
        fun i => ih Tv.leaves hTv_lt Tv rfl (G i) (hG_upt i)
      choose mF QF hmF_le hQF_hom hG_poly using hsub_ih
      let SType := Σ i : Fin s₁, Fin (mF i)
      let eqS : SType ≃ Fin (Fintype.card SType) := Fintype.equivFin SType
      have hlen_eq : (degseq (.node l r)).length = (degseq Tv).length + 1 := by
        rw [hdeg_eq, List.length_cons]
      let eqLen : Fin ((degseq Tv).length + 1) ≃ Fin (degseq (.node l r)).length :=
        finCongr hlen_eq.symm
      let Qall : Fin (Fintype.card SType) → Fin (degseq (.node l r)).length →
          MvPolynomial (Fin n) K := fun idx j =>
        Fin.cases (A (eqS.symm idx).1)
          (fun j' => QF (eqS.symm idx).1 (eqS.symm idx).2 j') (eqLen.symm j)
      refine ⟨Fintype.card SType, Qall, ?_, ?_, ?_⟩
      · calc Fintype.card SType = ∑ i : Fin s₁, mF i := by simp [SType]
          _ ≤ ∑ i : Fin s₁, (G i).nodeCount := Finset.sum_le_sum fun i _ => hmF_le i
          _ ≤ C.nodeCount := hG_nc
      · intro idx j
        dsimp only [Qall]
        rcases Fin.eq_zero_or_eq_succ (eqLen.symm j) with hj0 | ⟨j', hj'⟩
        · rw [hj0, Fin.cases_zero]
          have hval0 : j.1 = 0 := by
            have := congrArg Fin.val (eqLen.apply_symm_apply j)
            rw [hj0] at this; simpa [eqLen] using this.symm
          have hget0 : (degseq (.node l r)).get j = d - Tv.leaves := by
            rw [List.get_eq_getElem]
            simp only [hdeg_eq, hval0, List.getElem_cons_zero]
          rw [hget0]
          simpa [hd] using hA_hom (eqS.symm idx).1
        · rw [hj', Fin.cases_succ]
          have hjeq : j.1 = j'.1 + 1 := by
            have := congrArg Fin.val (eqLen.apply_symm_apply j)
            rw [hj'] at this; simpa [eqLen] using this.symm
          have hgetS : (degseq (.node l r)).get j = (degseq Tv).get j' := by
            rw [List.get_eq_getElem, List.get_eq_getElem]
            simp only [hdeg_eq, hjeq, List.getElem_cons_succ]
          rw [hgetS]
          exact hQF_hom (eqS.symm idx).1 (eqS.symm idx).2 j'
      · rw [hC_split]
        have hrew2 : ∑ idx : Fin (Fintype.card SType), ∏ j : Fin (degseq (.node l r)).length,
            Qall idx j = ∑ x : SType,
              ∏ j : Fin (degseq (.node l r)).length,
                Fin.cases (A x.1) (fun j' => QF x.1 x.2 j') (eqLen.symm j) :=
          Fintype.sum_equiv eqS.symm _ _ fun _ => rfl
        rw [hrew2, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hG_poly i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Equiv.prod_comp eqLen, Fin.prod_univ_succ]
        simp

end LogProductDecomp

/-! ### Algorithm 2, Claims 5.4–5.5, and Lemma 5.3: High residue for `degseq T` -/

section UPTResidue

/-- Parameter `m = ⌊(log_3 d - 1) / 3⌋` from Algorithm 2 (`sec_upt_lb.tex:81`). -/
noncomputable def uptM (d : ℕ) : ℕ := ⌊(Real.logb 3 (d : ℝ) - 1) / 3⌋.toNat

/-- Function `J(i) = min { j ∈ [0..t] | e_j ≤ 3^i }` from Algorithm 2 (`sec_upt_lb.tex:84`). -/
noncomputable def uptJ (L : List ℕ) (i : ℕ) : ℕ :=
  let S := (Finset.range (L.length + 1)).filter fun j => uptE L j ≤ 3 ^ i
  if h : S.Nonempty then S.min' h else 0

/-- Partial prefix sum `∑_{p = 1}^r a_p / 3^{3p}` constructed iteratively by Algorithm 2
(`sec_upt_lb.tex:87-98`). -/
noncomputable def uptPrefixSum (L : List ℕ) : ℕ → ℝ
  | 0 => 0
  | r + 1 =>
    let s := uptPrefixSum L r
    let j := uptJ L (3 * (r + 1))
    let b0 := s * (L.getD j 0 : ℝ)
    let a : ℝ := if (1 / 18 : ℝ) ≤ Int.fract b0 ∧ Int.fract b0 ≤ (17 / 18 : ℝ) then 0 else 1
    s + a / (3 : ℝ) ^ (3 * (r + 1))

/-- The `(r + 1)`-th bit `a_{r+1} ∈ {0, 1}` chosen by Algorithm 2 (`sec_upt_lb.tex:92-95`). -/
noncomputable def uptBit (L : List ℕ) (r : ℕ) : ℝ :=
  let b0 := uptPrefixSum L r * (L.getD (uptJ L (3 * (r + 1))) 0 : ℝ)
  if (1 / 18 : ℝ) ≤ Int.fract b0 ∧ Int.fract b0 ≤ (17 / 18 : ℝ) then 0 else 1

theorem uptPrefixSum_succ (L : List ℕ) (r : ℕ) :
    uptPrefixSum L (r + 1) = uptPrefixSum L r + uptBit L r / (3 : ℝ) ^ (3 * (r + 1)) := by
  rfl

theorem uptBit_zero_or_one (L : List ℕ) (r : ℕ) : uptBit L r = 0 ∨ uptBit L r = 1 := by
  unfold uptBit; dsimp only; split_ifs <;> simp

theorem uptBit_zero_eq_one (L : List ℕ) : uptBit L 0 = 1 := by
  unfold uptBit uptPrefixSum
  norm_num

/-- Parameter `α = ∑_{p = 1}^m a_p / 3^{3p}` from Algorithm 2 (`sec_upt_lb.tex:98`). -/
noncomputable def uptAlpha (L : List ℕ) : ℝ := uptPrefixSum L (uptM L.sum)

/-- Derivative order `k = ⌊α * d⌋` returned by Algorithm 2 (`sec_upt_lb.tex:99`). -/
noncomputable def uptK (L : List ℕ) : ℕ := ⌊uptAlpha L * (L.sum : ℝ)⌋.toNat

/-- Helper: `uptPrefixSum L n - uptPrefixSum L r ≤ (27 / 26) / 3^{3 (r + 1)}` for `r ≤ n`. -/
theorem uptPrefixSum_tail_le (L : List ℕ) {r n : ℕ} (hrn : r ≤ n) :
    0 ≤ uptPrefixSum L n - uptPrefixSum L r ∧
    uptPrefixSum L n - uptPrefixSum L r ≤ (27 / 26 : ℝ) / (3 : ℝ) ^ (3 * (r + 1)) := by
  induction n, hrn using Nat.le_induction with
  | base =>
    simp only [sub_self, le_refl, true_and]
    positivity
  | succ m hm ih =>
    have hbit : 0 ≤ uptBit L m ∧ uptBit L m ≤ 1 := by
      rcases uptBit_zero_or_one L m with h | h <;> rw [h] <;> norm_num
    rw [uptPrefixSum_succ]
    have hdiff : uptPrefixSum L m + uptBit L m / (3 : ℝ) ^ (3 * (m + 1)) - uptPrefixSum L r =
        (uptPrefixSum L m - uptPrefixSum L r) + uptBit L m / (3 : ℝ) ^ (3 * (m + 1)) := by ring
    rw [hdiff]
    refine ⟨by linarith [ih.1, div_nonneg hbit.1 (by positivity : (0 : ℝ) ≤
      (3 : ℝ) ^ (3 * (m + 1)))], ?_⟩
    have hsharp : ∀ k : ℕ, uptPrefixSum L (r + k) - uptPrefixSum L r ≤
        (27 / 26 : ℝ) * (1 / (3 : ℝ) ^ (3 * (r + 1)) - 1 / (3 : ℝ) ^ (3 * (r + k + 1))) := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        have hbm : uptBit L (r + k) ≤ 1 := by
          rcases uptBit_zero_or_one L (r + k) with h | h
          · rw [h]; norm_num
          · rw [h]
        rw [show r + (k + 1) = (r + k) + 1 by omega, uptPrefixSum_succ]
        have hstep : (1 : ℝ) / (3 : ℝ) ^ (3 * (r + k + 1)) =
            (27 / 26 : ℝ) * (1 / (3 : ℝ) ^ (3 * (r + k + 1)) -
              1 / (3 : ℝ) ^ (3 * (r + k + 1 + 1))) := by
          have hpow : (3 : ℝ) ^ (3 * (r + k + 1 + 1)) = 27 * (3 : ℝ) ^ (3 * (r + k + 1)) := by
            rw [show 3 * (r + k + 1 + 1) = 3 * (r + k + 1) + 3 by omega, pow_add]; norm_num; ring
          rw [hpow]
          have hne : (3 : ℝ) ^ (3 * (r + k + 1)) ≠ 0 := by positivity
          field_simp [hne]; ring
        have hle_bit : uptBit L (r + k) / (3 : ℝ) ^ (3 * (r + k + 1)) ≤
            1 / (3 : ℝ) ^ (3 * (r + k + 1)) :=
          div_le_div_of_nonneg_right hbm (by positivity)
        linarith
    have hinst := hsharp (m + 1 - r)
    rw [Nat.add_sub_of_le (by omega : r ≤ m + 1), uptPrefixSum_succ, mul_sub, mul_one_div] at hinst
    have hnonneg : (0 : ℝ) ≤ (27 / 26 : ℝ) * (1 / (3 : ℝ) ^ (3 * (m + 1 + 1))) := by positivity
    have heq : (uptPrefixSum L m - uptPrefixSum L r) + uptBit L m / (3 : ℝ) ^ (3 * (m + 1)) =
        uptPrefixSum L m + uptBit L m / (3 : ℝ) ^ (3 * (m + 1)) - uptPrefixSum L r := by ring
    rw [heq]
    linarith

private theorem one_le_uptM {d : ℕ} (hd : 3 ^ 4 ≤ d) : 1 ≤ uptM d := by
  have hR : (3 : ℝ) ^ (4 : ℕ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 3) (by positivity) hR
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  push_cast at hlog
  have hdiv : (1 : ℝ) ≤ (Real.logb 3 (d : ℝ) - 1) / 3 := by linarith
  have hm_cast : (uptM d : ℝ) = (⌊(Real.logb 3 (d : ℝ) - 1) / 3⌋ : ℝ) := by
    dsimp only [uptM]; exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by linarith))
  have : (1 : ℝ) ≤ (uptM d : ℝ) := by
    rw [hm_cast]; exact_mod_cast (Int.le_floor.mpr (by exact_mod_cast hdiv))
  exact_mod_cast this

/-- **Claim 5.4 (`claim:J`)** (`sec_upt_lb.tex:65-68`, `app_upt_lb.tex:54-58`):
for a right-heavy binary tree `T` with `L := degseq T`, `t := L.length`, `d := T.leaves > 3^4`,
`m := uptM d`, and every `i ∈ [1..3m]`:
`1 ≤ uptJ L i`, `uptJ L i ≤ t - 2`, `3 ^ (i - 1) < uptE L (uptJ L i) ≤ 3 ^ i`, and `uptJ L` is
injective on `Finset.Icc 1 (3 * m)`. -/
theorem uptJ_spec {T : BinTree} (hrh : T.IsRightHeavy) (hd : 3 ^ 4 < T.leaves) :
    let L := degseq T
    let t := L.length
    let m := uptM T.leaves
    (∀ i, 1 ≤ i → i ≤ 3 * m →
      1 ≤ uptJ L i ∧ uptJ L i ≤ t - 2 ∧
      3 ^ (i - 1) < uptE L (uptJ L i) ∧ uptE L (uptJ L i) ≤ 3 ^ i) ∧
    Set.InjOn (uptJ L) (Finset.Icc 1 (3 * m) : Set ℕ) := by
  obtain ⟨hsum, _, hlen, _, het, het1, _, _, _⟩ := degseq_spec hrh
  obtain ⟨_, _, _, _, he_nat⟩ := degseq_nat_props hrh
  set L := degseq T
  set d := T.leaves
  set t := L.length
  set m := uptM d
  have hm_ge1 : 1 ≤ m := one_le_uptM hd.le
  have h3m_lt : 3 ^ (3 * m) < d := by
    have hlog_ge : (4 : ℝ) ≤ Real.logb 3 (d : ℝ) := by
      have hR : (3 : ℝ) ^ (4 : ℕ) ≤ (d : ℝ) := by exact_mod_cast hd.le
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 3) (by positivity) hR
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
    have hm_le : (m : ℝ) ≤ (Real.logb 3 (d : ℝ) - 1) / 3 := by
      have hm_cast : (m : ℝ) = (⌊(Real.logb 3 (d : ℝ) - 1) / 3⌋ : ℝ) := by
        dsimp only [m,
          uptM]; exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by linarith))
      rw [hm_cast]; exact Int.floor_le _
    have h3m_le : ((3 * m : ℕ) : ℝ) < Real.logb 3 (d : ℝ) := by push_cast; linarith
    have hR : (3 : ℝ) ^ (3 * m) < (d : ℝ) := by
      calc (3 : ℝ) ^ (3 * m) = (3 : ℝ) ^ ((3 * m : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ < (3 : ℝ) ^ (Real.logb 3 (d : ℝ)) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h3m_le
        _ = (d : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast T.leaves_pos)
    exact_mod_cast hR
  have ht_ge5 : 5 ≤ t := by
    have hR : (4 : ℝ) < Real.logb 3 (d : ℝ) := by
      have hdR : (3 : ℝ) ^ (4 : ℕ) < (d : ℝ) := by exact_mod_cast hd
      have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 3) (by positivity) hdR
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
      push_cast at this
      exact this
    have ht_lb := (degseq_spec hrh).2.2.2.2.2.2.2.1
    have : (5 : ℝ) < (t : ℝ) := by linarith
    exact_mod_cast (by linarith : (5 : ℝ) ≤ (t : ℝ))
  have hmain : ∀ i, 1 ≤ i → i ≤ 3 * m →
      1 ≤ uptJ L i ∧ uptJ L i ≤ t - 2 ∧
      3 ^ (i - 1) < uptE L (uptJ L i) ∧ uptE L (uptJ L i) ≤ 3 ^ i := by
    intro i hi1 hi3m
    set S := (Finset.range (t + 1)).filter fun j => uptE L j ≤ 3 ^ i
    have ht2_mem : t - 2 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have h1 := (he_nat (t - 1) (by omega) (by omega)).1
      rw [show t - 1 - 1 = t - 2 by omega, het1] at h1
      have h3i : 3 ≤ 3 ^ i := by
        calc 3 = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ i := Nat.pow_le_pow_right (by omega) hi1
      omega
    have hS_ne : S.Nonempty := ⟨t - 2, ht2_mem⟩
    have hj_def : uptJ L i = S.min' hS_ne := by
      simp only [uptJ, show (Finset.range (L.length + 1)).filter (fun j => uptE L j ≤ 3 ^ i) =
        S from rfl,
        hS_ne, ↓reduceDIte]
    have hj_mem : uptJ L i ∈ S := hj_def ▸ Finset.min'_mem S hS_ne
    have hj_le_t2 : uptJ L i ≤ t - 2 := hj_def ▸ Finset.min'_le S (t - 2) ht2_mem
    have hj_ub : uptE L (uptJ L i) ≤ 3 ^ i := (Finset.mem_filter.mp hj_mem).2
    have hj_ge1 : 1 ≤ uptJ L i := by
      by_contra h0
      have hj0 : uptJ L i = 0 := by omega
      rw [hj0] at hj_ub
      have he0 : uptE L 0 = d := by simp [uptE, hsum]
      have h3le : 3 ^ i ≤ 3 ^ (3 * m) := Nat.pow_le_pow_right (by omega) hi3m
      omega
    have hj_lb : 3 ^ (i - 1) < uptE L (uptJ L i) := by
      by_contra hle
      push Not at hle
      have hprev_gt : 3 ^ i < uptE L (uptJ L i - 1) := by
        by_contra hprev_le
        push Not at hprev_le
        have hprev_mem : uptJ L i - 1 ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hprev_le⟩
        have hmin_le : uptJ L i ≤ uptJ L i - 1 := by
          calc uptJ L i = S.min' hS_ne := hj_def
            _ ≤ uptJ L i - 1 := Finset.min'_le S _ hprev_mem
        omega
      have hstep := (he_nat (uptJ L i) hj_ge1 (by omega)).1
      have h3eq : 3 * 3 ^ (i - 1) = 3 ^ i := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hi1]
      omega
    exact ⟨hj_ge1, hj_le_t2, hj_lb, hj_ub⟩
  refine ⟨hmain, ?_⟩
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
  obtain ⟨_, _, ha_lo, ha_hi⟩ := hmain a ha.1 ha.2
  obtain ⟨_, _, hb_lo, hb_hi⟩ := hmain b hb.1 hb.2
  rw [hab] at ha_lo ha_hi
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : 3 ^ a ≤ 3 ^ (b - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · have : 3 ^ b ≤ 3 ^ (a - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- **Claim 5.5 (`fact:1`)** (`sec_upt_lb.tex:136-139`, `app_upt_lb.tex:60-61`):
for any `b₀, b₁ : ℝ` with `1 / 9 ≤ |b₁ - b₀| ≤ 8 / 9`, at least one of `Int.fract b₀` or
`Int.fract b₁` lies in `[1 / 18, 17 / 18]`. -/
theorem fract_close_or_mem {b₀ b₁ : ℝ} (hlo : (1 / 9 : ℝ) ≤ |b₁ - b₀|)
    (hhi : |b₁ - b₀| ≤ (8 / 9 : ℝ)) :
    ((1 / 18 : ℝ) ≤ Int.fract b₀ ∧ Int.fract b₀ ≤ (17 / 18 : ℝ)) ∨
    ((1 / 18 : ℝ) ≤ Int.fract b₁ ∧ Int.fract b₁ ≤ (17 / 18 : ℝ)) := by
  by_contra h
  push Not at h
  have h0_nn : 0 ≤ Int.fract b₀ := Int.fract_nonneg b₀
  have h0_lt : Int.fract b₀ < 1 := Int.fract_lt_one b₀
  have h1_nn : 0 ≤ Int.fract b₁ := Int.fract_nonneg b₁
  have h1_lt : Int.fract b₁ < 1 := Int.fract_lt_one b₁
  have h0_out : Int.fract b₀ < 1 / 18 ∨ 17 / 18 < Int.fract b₀ := by
    by_cases hlt : Int.fract b₀ < 1 / 18
    · exact Or.inl hlt
    · exact Or.inr (h.1 (not_lt.mp hlt))
  have h1_out : Int.fract b₁ < 1 / 18 ∨ 17 / 18 < Int.fract b₁ := by
    by_cases hlt : Int.fract b₁ < 1 / 18
    · exact Or.inl hlt
    · exact Or.inr (h.2 (not_lt.mp hlt))
  set k : ℤ := ⌊b₁⌋ - ⌊b₀⌋
  have hdiff : b₁ - b₀ = (k : ℝ) + (Int.fract b₁ - Int.fract b₀) := by
    dsimp only [k, Int.fract]; push_cast; ring
  have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by
    have habs_lt : |Int.fract b₁ - Int.fract b₀| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have htri := abs_sub_abs_le_abs_sub (b₁ - b₀) (Int.fract b₁ - Int.fract b₀)
    have hsub : (b₁ - b₀) - (Int.fract b₁ - Int.fract b₀) = (k : ℝ) := by linarith
    rw [hsub] at htri
    have hk_lt : |(k : ℝ)| < 2 := by
      have hle := abs_add_le (b₁ - b₀) (-(Int.fract b₁ - Int.fract b₀))
      rw [abs_neg] at hle
      have hadd : (b₁ - b₀) + -(Int.fract b₁ - Int.fract b₀) = (k : ℝ) := by linarith
      rw [hadd] at hle
      linarith
    have hk_Z : |k| < 2 := by exact_mod_cast hk_lt
    have hk_bds := abs_lt.mp hk_Z
    omega
  rw [hdiff] at hlo hhi
  rcases hk_cases with hk | hk | hk
  · -- `k = -1`
    rw [hk] at hlo hhi
    rcases h0_out with h0 | h0 <;> rcases h1_out with h1 | h1
    · rw [Int.cast_neg, Int.cast_one, abs_of_nonpos (by linarith)] at hhi; linarith
    · rw [Int.cast_neg, Int.cast_one, abs_of_nonpos (by linarith)] at hlo; linarith
    · rw [Int.cast_neg, Int.cast_one, abs_of_nonpos (by linarith)] at hhi; linarith
    · rw [Int.cast_neg, Int.cast_one, abs_of_nonpos (by linarith)] at hhi; linarith
  · -- `k = 0`
    rw [hk] at hlo hhi
    simp only [Int.cast_zero, zero_add] at hlo hhi
    rcases h0_out with h0 | h0 <;> rcases h1_out with h1 | h1
    · rw [abs_le] at hhi; rcases le_or_gt (Int.fract b₁) (Int.fract b₀) with hle | hgt
      · rw [abs_of_nonpos (by linarith)] at hlo; linarith
      · rw [abs_of_nonneg (by linarith)] at hlo; linarith
    · rw [abs_of_nonneg (by linarith)] at hhi; linarith
    · rw [abs_of_nonpos (by linarith)] at hhi; linarith
    · rcases le_or_gt (Int.fract b₁) (Int.fract b₀) with hle | hgt
      · rw [abs_of_nonpos (by linarith)] at hlo; linarith
      · rw [abs_of_nonneg (by linarith)] at hlo; linarith
  · -- `k = 1`
    rw [hk] at hlo hhi
    rcases h0_out with h0 | h0 <;> rcases h1_out with h1 | h1
    · rw [Int.cast_one, abs_of_nonneg (by linarith)] at hhi; linarith
    · rw [Int.cast_one, abs_of_nonneg (by linarith)] at hhi; linarith
    · rw [Int.cast_one, abs_of_nonneg (by linarith)] at hlo; linarith
    · rw [Int.cast_one, abs_of_nonneg (by linarith)] at hhi; linarith

/-- Range bounds for `uptK (degseq T)`: when `270 ≤ T.leaves` (so `m ≥ 1`),
`T.leaves ≤ 30 * uptK (degseq T)` and `26 * uptK (degseq T) ≤ T.leaves`. -/
theorem uptK_mul_thirty_ge {T : BinTree} (hrh : T.IsRightHeavy) (hd : 270 ≤ T.leaves) :
    T.leaves ≤ 30 * uptK (degseq T) := by
  have hsum : (degseq T).sum = T.leaves := (degseq_nat_props hrh).1
  set L := degseq T
  set d := T.leaves
  set m := uptM d
  have hm_ge1 : 1 ≤ m := one_le_uptM (by omega)
  have hα_lo : (1 / 27 : ℝ) ≤ uptAlpha L := by
    have htail := (uptPrefixSum_tail_le L hm_ge1).1
    have h1 : uptPrefixSum L 1 = 1 / 27 := by
      rw [uptPrefixSum_succ, uptPrefixSum, uptBit_zero_eq_one]; norm_num
    dsimp only [uptAlpha]
    rw [hsum]
    linarith
  have hk_cast : (uptK L : ℝ) = (⌊uptAlpha L * (d : ℝ)⌋ : ℝ) := by
    dsimp only [uptK]; rw [hsum]
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))
  have hlt := Int.sub_one_lt_floor (uptAlpha L * (d : ℝ))
  have hdR : (270 : ℝ) ≤ d := by exact_mod_cast hd
  have hmul : (1 / 27 : ℝ) * (d : ℝ) ≤ uptAlpha L * (d : ℝ) :=
    mul_le_mul_of_nonneg_right hα_lo (Nat.cast_nonneg d)
  have h30 : (d : ℝ) ≤ 30 * (uptK L : ℝ) := by rw [hk_cast]; linarith
  exact_mod_cast h30

/-- Range bounds for `uptK (degseq T)`: when `270 ≤ T.leaves` (so `m ≥ 1`),
`T.leaves / 30 ≤ uptK (degseq T)` and `26 * uptK (degseq T) ≤ T.leaves`. -/
theorem uptK_bounds {T : BinTree} (hrh : T.IsRightHeavy) (hd : 270 ≤ T.leaves) :
    T.leaves / 30 ≤ uptK (degseq T) ∧ 26 * uptK (degseq T) ≤ T.leaves := by
  have hsum : (degseq T).sum = T.leaves := (degseq_nat_props hrh).1
  set L := degseq T
  set d := T.leaves
  set m := uptM d
  have hm_ge1 : 1 ≤ m := one_le_uptM (by omega)
  have hα_lo : (1 / 27 : ℝ) ≤ uptAlpha L := by
    have htail := (uptPrefixSum_tail_le L hm_ge1).1
    have h1 : uptPrefixSum L 1 = 1 / 27 := by
      rw [uptPrefixSum_succ, uptPrefixSum, uptBit_zero_eq_one]; norm_num
    dsimp only [uptAlpha]
    rw [hsum]
    linarith
  have hα_hi : uptAlpha L ≤ (1 / 26 : ℝ) := by
    have htail := (uptPrefixSum_tail_le L (Nat.zero_le m)).2
    have h0 : uptPrefixSum L 0 = 0 := rfl
    dsimp only [uptAlpha]
    rw [hsum]
    have hconst : (27 / 26 : ℝ) / (3 : ℝ) ^ (3 * (0 + 1)) = 1 / 26 := by norm_num
    linarith
  have hk_cast : (uptK L : ℝ) = (⌊uptAlpha L * (d : ℝ)⌋ : ℝ) := by
    dsimp only [uptK]; rw [hsum]
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))
  constructor
  · have hlt := Int.sub_one_lt_floor (uptAlpha L * (d : ℝ))
    have hdR : (270 : ℝ) ≤ d := by exact_mod_cast hd
    have h1 : (d : ℝ) / 30 ≤ (uptK L : ℝ) := by
      rw [hk_cast]
      have hmul : (1 / 27 : ℝ) * (d : ℝ) ≤ uptAlpha L * (d : ℝ) :=
        mul_le_mul_of_nonneg_right hα_lo (Nat.cast_nonneg d)
      linarith
    have hnat : d / 30 ≤ uptK L := by
      have hdiv : ((d / 30 : ℕ) : ℝ) ≤ (d : ℝ) / 30 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 30)]
        exact_mod_cast Nat.div_mul_le_self d 30
      exact_mod_cast hdiv.trans h1
    exact hnat
  · have hle := Int.floor_le (uptAlpha L * (d : ℝ))
    have h1 : 26 * (uptK L : ℝ) ≤ (d : ℝ) := by
      rw [hk_cast]
      have hmul : uptAlpha L * (d : ℝ) ≤ (1 / 26 : ℝ) * (d : ℝ) :=
        mul_le_mul_of_nonneg_right hα_hi (Nat.cast_nonneg d)
      linarith
    exact_mod_cast h1

/-- **Lemma 5.3 (`lem:uptResLB`)** (`sec_upt_lb.tex:53-188`):
for any canonical (or right-heavy) binary tree `T` with `d = T.leaves ≥ 1`, letting
`L := degseq T` and `k := uptK L`, we have
`(Real.logb 3 d - 10) / 216 ≤ residue k (fun j : Fin L.length => L.get j)`. -/
theorem upt_residue_lb {T : BinTree} (hrh : T.IsRightHeavy) :
    let L := degseq T
    (Real.logb 3 (T.leaves : ℝ) - 10) / 216 ≤
      residue (uptK L) (fun j : Fin L.length => L.get j) := by
  classical
  dsimp only
  set L := degseq T
  set d := T.leaves
  set t := L.length
  set ds : Fin t → ℕ := fun j => L.get j
  set k := uptK L
  by_cases hd10 : d ≤ 3 ^ 10
  · have hlog : Real.logb 3 (d : ℝ) ≤ 10 := by
      have hR : (d : ℝ) ≤ (3 : ℝ) ^ (10 : ℕ) := by exact_mod_cast hd10
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 3)
        (by exact_mod_cast T.leaves_pos) hR
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
    exact (show (Real.logb 3 (d : ℝ) - 10) / 216 ≤ 0 by linarith).trans (residue_nonneg k ds)
  · push Not at hd10
    have hsum_L : L.sum = d := (degseq_nat_props hrh).1
    have hsum_ds : ∑ j : Fin t, ds j = d := by
      rw [← hsum_L, ← List.sum_ofFn]
      congr 1
      exact List.ext_get (by simp [t]) fun i _ _ => by simp [ds]
    have hd4 : 3 ^ 4 < d := lt_of_le_of_lt (by decide : 3 ^ 4 ≤ 3 ^ 10) hd10
    obtain ⟨hJ_prop, hJ_inj⟩ := uptJ_spec hrh hd4
    obtain ⟨_, _, _, _, he_nat⟩ := degseq_nat_props hrh
    set m := uptM d
    have hd_num : 59049 < d := by
      have : 3 ^ 10 = 59049 := by decide
      omega
    have hlog10 : (10 : ℝ) ≤ Real.logb 3 (d : ℝ) := by
      have hR : (3 : ℝ) ^ (10 : ℕ) ≤ (d : ℝ) := by exact_mod_cast hd10.le
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 3) (by positivity) hR
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
      push_cast at hlog
      exact hlog
    have ht_ge5 : 5 ≤ t := by
      have ht_lb := (degseq_spec hrh).2.2.2.2.2.2.2.1
      have : (5 : ℝ) ≤ (t : ℝ) := by linarith
      exact_mod_cast this
    have hm_ge3 : 3 ≤ m := by
      have hdiv : (3 : ℝ) ≤ (Real.logb 3 (d : ℝ) - 1) / 3 := by linarith
      have hm_cast : (m : ℝ) = (⌊(Real.logb 3 (d : ℝ) - 1) / 3⌋ : ℝ) := by
        dsimp only [m,
          uptM]; exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by linarith))
      have : (3 : ℝ) ≤ (m : ℝ) := by
        rw [hm_cast]; exact_mod_cast (Int.le_floor.mpr (by exact_mod_cast hdiv))
      exact_mod_cast this
    -- Step 1: For every `i ∈ [1..m]`, letting `j = uptJ L (3 * i)`, we have `j < t` and
    -- `L[j] = e_j - e_{j+1} ∈ (3^{3i - 2}, 2 * 3^{3i - 1})`.
    have hdj_bounds : ∀ i, 1 ≤ i → i ≤ m →
        let j := uptJ L (3 * i)
        j < t ∧ (3 : ℝ) ^ (3 * i - 2) < (L.getD j 0 : ℝ) ∧
        (L.getD j 0 : ℝ) < 2 * (3 : ℝ) ^ (3 * i - 1) := by
      intro i hi1 him
      obtain ⟨hj1, hjt2, he_lo, he_hi⟩ := hJ_prop (3 * i) (by omega) (by omega)
      set j := uptJ L (3 * i)
      have hj_lt : j < t := by change j < (degseq T).length; omega
      have hLj_eq : L.getD j 0 = uptE L j - uptE L (j + 1) := by
        have hget : L.getD j 0 = L[j] := by
          simp only [List.getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
        have htake : (L.take (j + 1)).sum = (L.take j).sum + L[j] := by
          rw [List.take_succ_eq_append_getElem hj_lt, List.sum_append, List.sum_singleton]
        have hle_sum : (L.take (j + 1)).sum ≤ L.sum := by
          have hsplit : L = L.take (j + 1) ++ L.drop (j + 1) :=
            (List.take_append_drop (j + 1) L).symm
          conv_rhs => rw [hsplit]
          rw [List.sum_append]; omega
        simp only [uptE, htake] at hle_sum ⊢
        omega
      obtain ⟨hstep_lo, hstep_hi⟩ := he_nat (j + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hstep_lo hstep_hi
      change 3 ^ (3 * i - 1) < uptE L j at he_lo
      change uptE L j ≤ 3 ^ (3 * i) at he_hi
      change uptE L j < 3 * uptE L (j + 1) at hstep_lo
      change 3 * uptE L (j + 1) ≤ 2 * uptE L j at hstep_hi
      have hnat_lo : 3 ^ (3 * i - 2) < L.getD j 0 := by
        have h3eq : 3 * 3 ^ (3 * i - 2) = 3 ^ (3 * i - 1) := by
          rw [mul_comm, ← pow_succ, show 3 * i - 2 + 1 = 3 * i - 1 by omega]
        have hdiff_ge : uptE L j ≤ 3 * (uptE L j - uptE L (j + 1)) := by omega
        omega
      have hnat_hi : L.getD j 0 < 2 * 3 ^ (3 * i - 1) := by
        have h3eq : 3 * 3 ^ (3 * i - 1) = 3 ^ (3 * i) := by
          rw [mul_comm, ← pow_succ, show 3 * i - 1 + 1 = 3 * i by omega]
        have hdiff_lt : 3 * (uptE L j - uptE L (j + 1)) < 2 * uptE L j := by omega
        omega
      exact ⟨hj_lt, by exact_mod_cast hnat_lo, by exact_mod_cast hnat_hi⟩
    -- Step 2: For every `i ∈ [1..m]`, `distToInt (uptAlpha L * L.getD (uptJ L (3 * i)) 0) ≥ 7 /
    -- 234`.
    have hdist_alpha : ∀ i, 1 ≤ i → i ≤ m →
        (7 / 234 : ℝ) ≤ distToInt (uptAlpha L * (L.getD (uptJ L (3 * i)) 0 : ℝ)) := by
      intro i hi1 him
      set j := uptJ L (3 * i)
      obtain ⟨_, hdj_lo, hdj_hi⟩ := hdj_bounds i hi1 him
      set dj : ℝ := (L.getD j 0 : ℝ)
      have hα_split : uptAlpha L * dj =
          (uptPrefixSum L (i - 1) * dj + uptBit L (i - 1) / (3 : ℝ) ^ (3 * i) * dj) +
          (uptPrefixSum L m - uptPrefixSum L i) * dj := by
        dsimp only [uptAlpha]; rw [hsum_L]
        have hi_eq : uptPrefixSum L i =
            uptPrefixSum L (i - 1) + uptBit L (i - 1) / (3 : ℝ) ^ (3 * i) := by
          have := uptPrefixSum_succ L (i - 1)
          rwa [Nat.sub_add_cancel hi1] at this
        rw [hi_eq]; ring
      set s3 := (uptPrefixSum L m - uptPrefixSum L i) * dj
      have hs3_nn : 0 ≤ s3 :=
        mul_nonneg (uptPrefixSum_tail_le L him).1 (Nat.cast_nonneg _)
      have hs3_ub : s3 ≤ 1 / 39 := by
        have htail := (uptPrefixSum_tail_le L him).2
        have hpow : (3 : ℝ) ^ (3 * (i + 1)) = 81 * (3 : ℝ) ^ (3 * i - 1) := by
          have hexp : 3 * (i + 1) = (3 * i - 1) + 4 := by omega
          rw [hexp, pow_add]; norm_num; ring
        calc s3 ≤ ((27 / 26 : ℝ) / (3 : ℝ) ^ (3 * (i + 1))) * (2 * (3 : ℝ) ^ (3 * i - 1)) :=
              mul_le_mul htail hdj_hi.le (Nat.cast_nonneg _) (by positivity)
          _ = 1 / 39 := by
              rw [hpow]; have hne : (3 : ℝ) ^ (3 * i - 1) ≠ 0 := by positivity
              field_simp [hne]; ring
      set b0 := uptPrefixSum L (i - 1) * dj
      set b1 := b0 + dj / (3 : ℝ) ^ (3 * i)
      have hchosen : (1 / 18 : ℝ) ≤ Int.fract (uptPrefixSum L (i - 1) * dj +
          uptBit L (i - 1) / (3 : ℝ) ^ (3 * i) * dj) ∧
          Int.fract (uptPrefixSum L (i - 1) * dj +
            uptBit L (i - 1) / (3 : ℝ) ^ (3 * i) * dj) ≤ 17 / 18 := by
        have hbit_def : uptBit L (i - 1) =
            if (1 / 18 : ℝ) ≤ Int.fract b0 ∧ Int.fract b0 ≤ (17 / 18 : ℝ) then 0 else 1 := by
          unfold uptBit; rw [Nat.sub_add_cancel hi1]
        by_cases hcond : (1 / 18 : ℝ) ≤ Int.fract b0 ∧ Int.fract b0 ≤ (17 / 18 : ℝ)
        · have hb : uptBit L (i - 1) = 0 := by rw [hbit_def]; split_ifs; rfl
          rw [hb, zero_div, zero_mul, add_zero]
          exact hcond
        · have hb : uptBit L (i - 1) = 1 := by rw [hbit_def]; split_ifs; rfl
          rw [hb]
          have hrew : uptPrefixSum L (i - 1) * dj + 1 / (3 : ℝ) ^ (3 * i) * dj = b1 := by
            dsimp only [b1, b0]; ring
          rw [hrew]
          have hdiff_eq : b1 - b0 = dj / (3 : ℝ) ^ (3 * i) := by dsimp only [b1]; ring
          have hlo : (1 / 9 : ℝ) ≤ |b1 - b0| := by
            rw [hdiff_eq, abs_of_nonneg (by positivity),
              div_le_div_iff₀ (by norm_num) (by positivity)]
            have hpow : (3 : ℝ) ^ (3 * i) = 9 * (3 : ℝ) ^ (3 * i - 2) := by
              have hexp : 3 * i = (3 * i - 2) + 2 := by omega
              rw [hexp, pow_add]; norm_num; ring
            rw [hpow]; linarith
          have hhi : |b1 - b0| ≤ 8 / 9 := by
            rw [hdiff_eq, abs_of_nonneg (by positivity),
              div_le_div_iff₀ (by positivity) (by norm_num)]
            have hpow : (3 : ℝ) ^ (3 * i) = 3 * (3 : ℝ) ^ (3 * i - 1) := by
              have hexp : 3 * i = (3 * i - 1) + 1 := by omega
              rw [hexp, pow_add]; norm_num; ring
            rw [hpow]
            linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (3 * i - 1)]
          exact (fract_close_or_mem hlo hhi).resolve_left hcond
      set B := uptPrefixSum L (i - 1) * dj + uptBit L (i - 1) / (3 : ℝ) ^ (3 * i) * dj
      have hfl : ⌊B + s3⌋ = ⌊B⌋ := by
        rw [Int.floor_eq_iff]
        have hB_eq : B = (⌊B⌋ : ℝ) + Int.fract B := by dsimp only [Int.fract]; ring
        constructor <;> linarith [hchosen.1, hchosen.2]
      have hfract_add : Int.fract (B + s3) = Int.fract B + s3 := by
        simp only [Int.fract, hfl]; ring
      rw [hα_split]
      obtain ⟨z, hz⟩ := distToInt_eq_abs_sub_round (B + s3)
      rw [hz]
      have hfx : (B + s3) - (⌊B + s3⌋ : ℝ) = Int.fract (B + s3) := rfl
      rcases le_or_gt z ⌊B + s3⌋ with hzle | hzgt
      · have hzR : (z : ℝ) ≤ (⌊B + s3⌋ : ℝ) := by exact_mod_cast hzle
        have hdiff : (7 / 234 : ℝ) ≤ (B + s3) - (z : ℝ) := by
          linarith [hchosen.1, hfract_add, hfx]
        exact hdiff.trans (by rw [abs_sub_comm]; exact le_abs_self _)
      · have hzR : (⌊B + s3⌋ : ℝ) + 1 ≤ (z : ℝ) := by
          exact_mod_cast Int.add_one_le_iff.mpr hzgt
        have hdiff : (7 / 234 : ℝ) ≤ (z : ℝ) - (B + s3) := by
          linarith [hchosen.2, hfract_add, hfx]
        exact hdiff.trans (le_abs_self _)
    -- Step 3: Restrict `residue` sum to `X = { ⟨uptJ L (3 * i), _⟩ | i ∈ [1..m - 2] }`.
    have hk_le_d : k ≤ d := by
      have h26 := (uptK_bounds hrh (by omega : 270 ≤ d)).2
      change 26 * k ≤ d at h26
      omega
    obtain ⟨ks, _, hks_eq⟩ := exists_residue_minimizer (k := k) (ds :=
      ds) (by rw [hsum_ds]; exact hk_le_d)
    rw [hks_eq, hsum_ds]
    let fIdx : ℕ → Fin t := fun i =>
      if h : uptJ L (3 * i) < t then ⟨uptJ L (3 * i), h⟩ else ⟨0, by omega⟩
    let Xset : Finset (Fin t) := (Finset.Icc 1 (m - 2)).image fIdx
    have hX_card : Xset.card = m - 2 := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        have ha_lt := (hdj_bounds a ha.1 (by omega)).1
        have hb_lt := (hdj_bounds b hb.1 (by omega)).1
        have hval : uptJ L (3 * a) = uptJ L (3 * b) := by
          have := congrArg Fin.val hab
          simpa [fIdx, ha_lt, hb_lt] using this
        have h3eq := hJ_inj (by simp; omega) (by simp; omega) hval
        omega
    have hX_term : ∀ p ∈ Xset, (1 / 36 : ℝ) ≤ |(ks p : ℝ) - (k : ℝ) / (d : ℝ) * (ds p : ℝ)| := by
      intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      rw [Finset.mem_Icc] at hi
      obtain ⟨hj_lt, _, hdj_hi⟩ := hdj_bounds i hi.1 (by omega)
      have hds_eq : (ds (fIdx i) : ℝ) = (L.getD (uptJ L (3 * i)) 0 : ℝ) := by
        simp only [ds, fIdx, hj_lt, ↓reduceDIte, List.get_eq_getElem, List.getD,
          List.getElem?_eq_getElem hj_lt, Option.getD_some]
      have hα_dist := hdist_alpha i hi.1 (by omega)
      have hα_abs : (7 / 234 : ℝ) ≤ |(ks (fIdx i) : ℝ) - uptAlpha L * (ds (fIdx i) : ℝ)| := by
        rw [hds_eq]
        exact hα_dist.trans (distToInt_le_abs_sub_int _ (ks (fIdx i) : ℤ))
      -- Bound `|(k / d - uptAlpha L) * ds p| ≤ ds p / d ≤ 1 / 729`.
      have hk_diff : |(k : ℝ) - uptAlpha L * (d : ℝ)| ≤ 1 := by
        have hα_nn : 0 ≤ uptAlpha L := by
          dsimp only [uptAlpha]; rw [hsum_L]
          simpa [uptPrefixSum] using (uptPrefixSum_tail_le L (Nat.zero_le m)).1
        have hk_cast : (k : ℝ) = (⌊uptAlpha L * (d : ℝ)⌋ : ℝ) := by
          dsimp only [k, uptK]; rw [hsum_L]
          exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))
        rw [hk_cast, abs_le]
        exact ⟨by linarith [Int.sub_one_lt_floor (uptAlpha L * (d : ℝ))],
          by linarith [Int.floor_le (uptAlpha L * (d : ℝ))]⟩
      have hd_posR : (0 : ℝ) < d := by exact_mod_cast T.leaves_pos
      have hdp_small : (ds (fIdx i) : ℝ) / (d : ℝ) ≤ 1 / 729 := by
        rw [hds_eq, div_le_div_iff₀ hd_posR (by norm_num)]
        have hm_le : (m : ℝ) ≤ (Real.logb 3 (d : ℝ) - 1) / 3 := by
          have hm_cast : (m : ℝ) = (⌊(Real.logb 3 (d : ℝ) - 1) / 3⌋ : ℝ) := by
            dsimp only [m, uptM]
            exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by linarith))
          rw [hm_cast]; exact Int.floor_le _
        have hexp_le : ((3 * i + 6 : ℕ) : ℝ) ≤ Real.logb 3 (d : ℝ) := by
          have h1 : 3 * i + 6 ≤ 3 * m := by omega
          have hR : ((3 * i + 6 : ℕ) : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast h1
          linarith
        have h3pow : (3 : ℝ) ^ (3 * i + 6) ≤ (d : ℝ) := by
          calc (3 : ℝ) ^ (3 * i + 6) = (3 : ℝ) ^ ((3 * i + 6 : ℕ) : ℝ) :=
                (Real.rpow_natCast _ _).symm
            _ ≤ (3 : ℝ) ^ (Real.logb 3 (d : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
            _ = (d : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hd_posR
        have h729 : 729 * (2 * (3 : ℝ) ^ (3 * i - 1)) ≤ (3 : ℝ) ^ (3 * i + 6) := by
          have hexp : 3 * i + 6 = (3 * i - 1) + 7 := by omega
          rw [hexp, pow_add]
          have hpos : (0 : ℝ) ≤ (3 : ℝ) ^ (3 * i - 1) := by positivity
          norm_num
          linarith
        linarith
      have hpert : |((k : ℝ) / (d : ℝ) - uptAlpha L) * (ds (fIdx i) : ℝ)| ≤ 1 / 729 := by
        rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (ds (fIdx i) : ℝ) by positivity)]
        have hrew : (k : ℝ) / (d : ℝ) - uptAlpha L =
          ((k : ℝ) - uptAlpha L * (d : ℝ)) / (d : ℝ) := by
          field_simp [hd_posR.ne']
        rw [hrew, abs_div, abs_of_pos hd_posR]
        calc |(k : ℝ) - uptAlpha L * (d : ℝ)| / (d : ℝ) * (ds (fIdx i) : ℝ)
            ≤ 1 / (d : ℝ) * (ds (fIdx i) : ℝ) := by gcongr
          _ = (ds (fIdx i) : ℝ) / (d : ℝ) := by ring
          _ ≤ 1 / 729 := hdp_small
      have htri := abs_sub_abs_le_abs_sub
        ((ks (fIdx i) : ℝ) - uptAlpha L * (ds (fIdx i) : ℝ))
        (((k : ℝ) / (d : ℝ) - uptAlpha L) * (ds (fIdx i) : ℝ))
      have heq : ((ks (fIdx i) : ℝ) - uptAlpha L * (ds (fIdx i) : ℝ)) -
          (((k : ℝ) / (d : ℝ) - uptAlpha L) * (ds (fIdx i) : ℝ)) =
          (ks (fIdx i) : ℝ) - (k : ℝ) / (d : ℝ) * (ds (fIdx i) : ℝ) := by ring
      rw [heq] at htri
      linarith
    have hsum_ge : ((m - 2 : ℕ) : ℝ) / 36 ≤
        ∑ p : Fin t, |(ks p : ℝ) - (k : ℝ) / (d : ℝ) * (ds p : ℝ)| := by
      calc ((m - 2 : ℕ) : ℝ) / 36 = (Xset.card : ℝ) * (1 / 36 : ℝ) := by rw [hX_card]; ring
        _ = ∑ _p ∈ Xset, (1 / 36 : ℝ) := by simp
        _ ≤ ∑ p ∈ Xset, |(ks p : ℝ) - (k : ℝ) / (d : ℝ) * (ds p : ℝ)| :=
            Finset.sum_le_sum hX_term
        _ ≤ ∑ p : Fin t, |(ks p : ℝ) - (k : ℝ) / (d : ℝ) * (ds p : ℝ)| :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
    have hm_gt : (Real.logb 3 (d : ℝ) - 1) / 3 - 1 < (m : ℝ) := by
      have hm_cast : (m : ℝ) = (⌊(Real.logb 3 (d : ℝ) - 1) / 3⌋ : ℝ) := by
        dsimp only [m, uptM]
        exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by linarith))
      rw [hm_cast]; exact Int.sub_one_lt_floor _
    have hm2_cast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
      exact_mod_cast Nat.cast_sub (R := ℝ) (show 2 ≤ m by omega)
    rw [hm2_cast] at hsum_ge
    linarith

end UPTResidue

end Papers.arxiv_2211_07691
