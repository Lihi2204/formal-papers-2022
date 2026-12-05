module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramis Movassagh, Mario Szegedy, Guanyang
   Wang, "Repeated averages on graphs", arXiv:2205.04535, https://arxiv.org/abs/2205.04535, DOI:
   https://doi.org/10.1214/24-aap2050. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04535.SpectralBounds
public import PaperLib.Combinatorics.SpectralGraph.BalancedTree
import Mathlib.Algebra.Order.Chebyshev

/-!
# Repeated Averages on Graphs: Balanced Full Binary Tree Example

Formalization of the balanced full binary tree `B_n` (`n = 2^{h+1} - 1`) results from
Movassagh–Szegedy–Wang (`arXiv:2205.04535`), Section 3.1 / Table 2 (`eg: binary tree, L2`)
and Section 3.3 / Table 3 (`eg: binary tree, t12`), including:

- Cardinalities, tree structure, and connectivity of `binTree h` (`n = 2^{h+1} - 1` vertices,
  `n - 1 = 2^{h+1} - 2` edges).
- Guattery–Miller spectral gap bounds `1 / n < λ₂(B_n) < 2 / n` for all heights `h ≥ 2` (`n ≥ 7`).
- Exact `L²` convergence rate and mixing time bounds
  `(n² - n - 1) log(ε⁻¹) < t_{ε, 2}(B_n) ≤ ⌈4 (n² - n) log(ε⁻¹)⌉₊` for `h ≥ 2`, `0 < ε < 1`.
- Antisymmetric level-monotonicity and left-subtree mass lower bound (`eq: binary tree, left sum`)
  yielding `(((n - 1)² - 1) / 2) log(((n - 1) / 4) ε⁻²) ≤ t_{ε, 2 → 1}(B_n)` for all `h ≥ 1`.
-/

namespace Papers.arxiv_2205_04535

open scoped BigOperators Matrix

public section

/-! ### Balanced full binary tree `B_n` (`n = 2^{h+1} - 1`) -/

/-- Constant binary branching vector `(2, …, 2)` of length `h`. -/
def binBranch (h : ℕ) : Fin h → ℕ+ := fun _ ↦ ⟨2, by omega⟩

lemma binBranch_def (h : ℕ) : binBranch h = fun _ ↦ ⟨2, by omega⟩ := by rfl

/-- Vertex type of the balanced full binary tree of height `h` (`n = 2^{h+1} - 1` vertices). -/
abbrev BinTreeVertex (h : ℕ) := SimpleGraph.BalancedTreeVertex h (binBranch h)

/-- Balanced full binary tree `B_n` of height `h` on `n = 2^{h+1} - 1` vertices. -/
def binTree (h : ℕ) : SimpleGraph (BinTreeVertex h) :=
  SimpleGraph.balancedTree h (binBranch h)

lemma binTree_def (h : ℕ) : binTree h = SimpleGraph.balancedTree h (binBranch h) := by rfl

/-- Decidable adjacency relation for `binTree h`. -/
instance instDecidableRelBinTreeAdj (h : ℕ) : DecidableRel (binTree h).Adj :=
  fun u v ↦ decidable_of_iff ((SimpleGraph.balancedTree h (binBranch h)).Adj u v)
    (by rw [binTree_def])

/-- Root vertex of `binTree h`. -/
def binTreeRoot (h : ℕ) : BinTreeVertex h := SimpleGraph.balancedTreeRoot h (binBranch h)

lemma binTreeRoot_def (h : ℕ) : binTreeRoot h = SimpleGraph.balancedTreeRoot h (binBranch h) := by
  rfl

/-- Number of vertices at depth `k ≤ h` in `binTree h` equals `2 ^ k`. -/
theorem levelCard_binBranch (h k : ℕ) (hk : k ≤ h) :
    SimpleGraph.levelCard h (binBranch h) k = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [SimpleGraph.levelCard_succ_of_lt (by omega), ih (by omega), binBranch, pow_succ]; rfl

private lemma sum_range_two_pow (m : ℕ) : ∑ k ∈ Finset.range m, 2 ^ k = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]; have := @Nat.one_le_two_pow m; rw [pow_succ]; omega

private lemma two_le_two_pow_succ (h : ℕ) : 2 ≤ 2 ^ (h + 1) := by
  have := @Nat.one_le_two_pow h; rw [pow_succ]; omega

private lemma sum_two_pow_succ_real (h : ℕ) :
    ∑ k ∈ Finset.range h, (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (h + 1) - 2 := by
  have hnat : ∑ k ∈ Finset.range h, 2 ^ (k + 1) = 2 ^ (h + 1) - 2 := by
    have h1 := sum_range_two_pow (h + 1); rw [Finset.sum_range_succ', pow_zero] at h1; omega
  have hcast : ((∑ k ∈ Finset.range h, 2 ^ (k + 1) : ℕ) : ℝ) = ((2 ^ (h + 1) - 2 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_sub (two_le_two_pow_succ h)] at hcast; simpa using hcast

private lemma sum_half_pow_real (m : ℕ) :
    ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private lemma two_le_two_pow_succ_sub_two {h : ℕ} (hh : 1 ≤ h) :
    (2 : ℝ) ≤ (2 : ℝ) ^ (h + 1) - 2 := by
  have : 4 ≤ 2 ^ (h + 1) :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : (4 : ℝ) ≤ (2 : ℝ) ^ (h + 1) := by exact_mod_cast this
  linarith

private lemma sum_Icc_one_eq_sum_range (h : ℕ) (f : ℕ → ℝ) :
    ∑ d ∈ Finset.Icc 1 h, f d = ∑ k ∈ Finset.range h, f (k + 1) := by
  refine Finset.sum_bij (fun d _ ↦ d - 1) (fun d hd ↦ ?_) (fun d₁ hd₁ d₂ hd₂ heq ↦ ?_)
    (fun k hk ↦ ?_) (fun d hd ↦ ?_)
  · simp only [Finset.mem_Icc] at hd; exact Finset.mem_range.mpr (by omega)
  · simp only [Finset.mem_Icc] at hd₁ hd₂; omega
  · simp only [Finset.mem_range] at hk
    exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
  · simp only [Finset.mem_Icc] at hd; rw [show d - 1 + 1 = d by omega]

/-- Vertex count of `binTree h`: `n = 2^{h+1} - 1`. -/
theorem card_binTreeVertex (h : ℕ) : Fintype.card (BinTreeVertex h) = 2 ^ (h + 1) - 1 := by
  rw [SimpleGraph.card_balancedTreeVertex_eq_sum_range]
  have hcongr : ∑ k ∈ Finset.range (h + 1), SimpleGraph.levelCard h (binBranch h) k =
      ∑ k ∈ Finset.range (h + 1), 2 ^ k :=
    Finset.sum_congr rfl fun k hk ↦
      levelCard_binBranch h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  rw [hcongr, sum_range_two_pow]

/-- `binTree h` is a tree. -/
theorem binTree_isTree (h : ℕ) : (binTree h).IsTree :=
  SimpleGraph.balancedTree_isTree h (binBranch h)

/-- `binTree h` is connected. -/
theorem binTree_connected (h : ℕ) : (binTree h).Connected :=
  (binTree_isTree h).connected

/-- Edge count of `binTree h`: `|E(B_n)| = n - 1 = 2^{h+1} - 2`. -/
theorem card_edgeFinset_binTree (h : ℕ) [DecidableRel (binTree h).Adj] :
    (binTree h).edgeFinset.card = 2 ^ (h + 1) - 2 := by
  have hcard := (binTree_isTree h).card_edgeFinset
  have h2 := two_le_two_pow_succ h
  rw [card_binTreeVertex] at hcard; omega

/-- For `h ≥ 1`, `BinTreeVertex h` is nontrivial (`n ≥ 3`). -/
theorem binTree_nontrivial {h : ℕ} (hh : 1 ≤ h) : Nontrivial (BinTreeVertex h) := by
  refine Fintype.one_lt_card_iff_nontrivial.mp ?_
  rw [card_binTreeVertex]
  have hpow : 4 ≤ 2 ^ (h + 1) :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-! ### Level-summation and parent/ancestor helpers -/

private def binTreeMk {h : ℕ} (d : ℕ) (hd : d ≤ h) (i : ℕ) (hi : i < 2 ^ d) :
    BinTreeVertex h :=
  ⟨⟨d, Nat.lt_succ_of_le hd⟩, ⟨i, by rw [levelCard_binBranch h d hd]; exact hi⟩⟩

private noncomputable def binTreeEval {h : ℕ} (f : BinTreeVertex h → ℝ) (d i : ℕ) : ℝ :=
  if hd : d ≤ h then if hi : i < 2 ^ d then f (binTreeMk d hd i hi) else 0 else 0

private lemma binTreeEval_of_lt {h d i : ℕ} (hd : d ≤ h) (hi : i < 2 ^ d)
    (f : BinTreeVertex h → ℝ) :
    binTreeEval f d i = f (binTreeMk d hd i hi) := by
  simp [binTreeEval, hd, hi]

private lemma sum_binTreeVertex (h : ℕ) (f : BinTreeVertex h → ℝ) :
    (∑ v : BinTreeVertex h, f v) =
      ∑ d ∈ Finset.range (h + 1), ∑ i ∈ Finset.range (2 ^ d), binTreeEval f d i := by
  have hsigma : (∑ v : BinTreeVertex h, f v) =
      ∑ p : Σ d : Fin (h + 1), Fin (SimpleGraph.levelCard h (binBranch h) d.val),
        f ⟨p.1, p.2⟩ :=
    Fintype.sum_equiv (SimpleGraph.balancedTreeVertexEquivSigma h (binBranch h)) _ _ fun _ ↦ rfl
  rw [hsigma, Fintype.sum_sigma]
  dsimp only
  rw [Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_lt : d < h + 1 := Finset.mem_range.mp hd
  have hd' : d ≤ h := Nat.lt_succ_iff.mp hd_lt
  simp only [hd_lt, ↓reduceDIte]
  rw [Finset.sum_fin_eq_sum_range]
  have hlc := levelCard_binBranch h d hd'
  have hrange : Finset.range (SimpleGraph.levelCard h (binBranch h) d) = Finset.range (2 ^ d) := by
    rw [hlc]
  rw [hrange]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.mp hi
  have hi_lc : i < SimpleGraph.levelCard h (binBranch h) d := by rw [hlc]; exact hi'
  simp [hi_lc, binTreeEval, hd', hi', binTreeMk]

/-- Parent of a non-root vertex `w` (`1 ≤ w.level.val`) in `binTree h`. -/
def binTreeParent {h : ℕ} (w : BinTreeVertex h) (hw : 1 ≤ w.level.val) : BinTreeVertex h where
  level := ⟨w.level.val - 1, by have := w.level.isLt; omega⟩
  idx := ⟨w.idx.val / 2, by
    have hlt : w.idx.val < 2 ^ w.level.val :=
      lt_of_lt_of_eq w.idx.isLt (levelCard_binBranch h w.level.val (by have := w.level.isLt; omega))
    rw [levelCard_binBranch h (w.level.val - 1) (by have := w.level.isLt; omega)]
    have hpow : 2 ^ w.level.val = 2 ^ (w.level.val - 1) * 2 := by
      conv_lhs => rw [show w.level.val = (w.level.val - 1) + 1 by omega, pow_succ]
    rw [hpow] at hlt
    exact Nat.div_lt_of_lt_mul (by linarith)⟩

private lemma binTree_adj_iff {h : ℕ} (x y : BinTreeVertex h) :
    (binTree h).Adj x y ↔
      (∃ hy : 1 ≤ y.level.val, binTreeParent y hy = x) ∨
      (∃ hx : 1 ≤ x.level.val, binTreeParent x hx = y) := by
  rw [binTree_def, SimpleGraph.balancedTree_adj_iff]
  constructor
  · rintro (⟨hl, hdiv⟩ | ⟨hl, hdiv⟩)
    · left
      refine ⟨by omega, SimpleGraph.BalancedTreeVertex.ext_iff_val.mpr
        ⟨Fin.ext (by simp [binTreeParent]; omega), ?_⟩⟩
      simpa [binTreeParent, binBranch] using hdiv
    · right
      refine ⟨by omega, SimpleGraph.BalancedTreeVertex.ext_iff_val.mpr
        ⟨Fin.ext (by simp [binTreeParent]; omega), ?_⟩⟩
      simpa [binTreeParent, binBranch] using hdiv
  · rintro (⟨hy, rfl⟩ | ⟨hx, rfl⟩)
    · left
      refine ⟨by simp [binTreeParent]; omega, ?_⟩
      simp [binTreeParent, binBranch]
    · right
      refine ⟨by simp [binTreeParent]; omega, ?_⟩
      simp [binTreeParent, binBranch]

private lemma dotProduct_lapMatrix_binTree (h : ℕ) [DecidableRel (binTree h).Adj]
    (u : BinTreeVertex h → ℝ) :
    u ⬝ᵥ ((binTree h).lapMatrix ℝ *ᵥ u) =
      ∑ w : BinTreeVertex h,
        if hw : 1 ≤ w.level.val then (u w - u (binTreeParent w hw)) ^ 2 else 0 := by
  rw [← Matrix.toLinearMap₂'_apply', (binTree h).lapMatrix_toLinearMap₂' ℝ u]
  have hterm : ∀ x y : BinTreeVertex h,
      (if (binTree h).Adj x y then (u x - u y) ^ 2 else 0) =
        (if ∃ hy : 1 ≤ y.level.val, binTreeParent y hy = x then (u y - u x) ^ 2 else 0) +
        (if ∃ hx : 1 ≤ x.level.val, binTreeParent x hx = y then (u x - u y) ^ 2 else 0) := by
    intro x y
    by_cases hadj : (binTree h).Adj x y
    · simp only [hadj, ↓reduceIte]
      rw [binTree_adj_iff] at hadj
      rcases hadj with h1 | h2
      · have h2 : ¬ ∃ hx : 1 ≤ x.level.val, binTreeParent x hx = y := by
          rintro ⟨_, rfl⟩; obtain ⟨_, hpx⟩ := h1
          have hl := congrArg (fun v : BinTreeVertex h ↦ v.level.val) hpx
          simp [binTreeParent] at hl; omega
        simp only [h1, ↓reduceIte, h2, add_zero]; ring
      · have h1 : ¬ ∃ hy : 1 ≤ y.level.val, binTreeParent y hy = x := by
          rintro ⟨_, rfl⟩; obtain ⟨_, hpy⟩ := h2
          have hl := congrArg (fun v : BinTreeVertex h ↦ v.level.val) hpy
          simp [binTreeParent] at hl; omega
        simp only [h1, h2, ↓reduceIte, zero_add]
    · simp only [hadj, ↓reduceIte]; rw [binTree_adj_iff, not_or] at hadj; simp [hadj.1, hadj.2]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hs1 : (∑ x : BinTreeVertex h, ∑ y : BinTreeVertex h,
      if ∃ hy : 1 ≤ y.level.val, binTreeParent y hy = x then (u y - u x) ^ 2 else 0) =
      ∑ w : BinTreeVertex h,
        if hw : 1 ≤ w.level.val then (u w - u (binTreeParent w hw)) ^ 2 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : 1 ≤ w.level.val
    · simp only [hw, ↓reduceDIte, exists_true_left]
      have huniq : ∀ x : BinTreeVertex h,
          (if binTreeParent w hw = x then (u w - u x) ^ 2 else 0) =
            if x = binTreeParent w hw then (u w - u (binTreeParent w hw)) ^ 2 else 0 := by
        intro x; by_cases hx : x = binTreeParent w hw
        · subst hx; simp
        · simp [hx, Ne.symm hx]
      rw [Finset.sum_congr rfl fun x _ ↦ huniq x]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp only [hw, ↓reduceDIte, IsEmpty.exists_iff, ↓reduceIte, Finset.sum_const_zero]
  have hs2 : (∑ x : BinTreeVertex h, ∑ y : BinTreeVertex h,
      if ∃ hx : 1 ≤ x.level.val, binTreeParent x hx = y then (u x - u y) ^ 2 else 0) =
      ∑ w : BinTreeVertex h,
        if hw : 1 ≤ w.level.val then (u w - u (binTreeParent w hw)) ^ 2 else 0 := by
    rw [← hs1, Finset.sum_comm]
  rw [hs1, hs2]; ring

/-- Ancestor of `x : BinTreeVertex h` at depth `k ≤ x.level.val`. -/
def binTreeAnc {h : ℕ} (x : BinTreeVertex h) (k : ℕ) (hk : k ≤ x.level.val) : BinTreeVertex h where
  level := ⟨k, by have := x.level.isLt; omega⟩
  idx := ⟨x.idx.val / 2 ^ (x.level.val - k), by
    have hlt : x.idx.val < 2 ^ x.level.val :=
      lt_of_lt_of_eq x.idx.isLt (levelCard_binBranch h x.level.val (by have := x.level.isLt; omega))
    rw [levelCard_binBranch h k (by have := x.level.isLt; omega)]
    have hpow : 2 ^ x.level.val = 2 ^ k * 2 ^ (x.level.val - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    rw [hpow] at hlt
    exact Nat.div_lt_of_lt_mul (by linarith)⟩

private lemma binTreeAnc_zero {h : ℕ} (x : BinTreeVertex h) :
    binTreeAnc x 0 (Nat.zero_le _) = binTreeRoot h := by
  refine SimpleGraph.BalancedTreeVertex.ext_iff_val.mpr ⟨rfl, ?_⟩
  have hlt : x.idx.val < 2 ^ x.level.val :=
    lt_of_lt_of_eq x.idx.isLt (levelCard_binBranch h x.level.val (by have := x.level.isLt; omega))
  simp [binTreeAnc, binTreeRoot, Nat.div_eq_of_lt hlt]

private lemma binTreeAnc_self {h : ℕ} (x : BinTreeVertex h) :
    binTreeAnc x x.level.val le_rfl = x := by
  refine SimpleGraph.BalancedTreeVertex.ext_iff_val.mpr ⟨rfl, ?_⟩
  simp [binTreeAnc]

private lemma binTreeParent_binTreeAnc {h : ℕ} (x : BinTreeVertex h) {k : ℕ}
    (hk : k < x.level.val) :
    binTreeParent (binTreeAnc x (k + 1) (by omega)) (by dsimp [binTreeAnc]; omega) =
      binTreeAnc x k (by omega) := by
  refine SimpleGraph.BalancedTreeVertex.ext_iff_val.mpr ⟨rfl, ?_⟩
  simp only [binTreeParent, binTreeAnc, Nat.div_div_eq_div_mul]
  congr 1
  have hpow : 2 ^ (x.level.val - (k + 1)) * 2 = 2 ^ (x.level.val - k) := by
    conv_rhs =>
      rw [show x.level.val - k = (x.level.val - (k + 1)) + 1 by omega, pow_succ]
  rw [hpow]

/-! ### Guattery–Miller spectral gap bounds (`1 / n < λ₂(B_n) < 2 / n`) -/

private lemma sq_sub_root_le_path_sum {h : ℕ} (u : BinTreeVertex h → ℝ) (x : BinTreeVertex h) :
    (u x - u (binTreeRoot h)) ^ 2 ≤
      ∑ j ∈ Finset.range x.level.val,
        if hj : j < x.level.val then
          (2 : ℝ) ^ (j + 1) *
            (u (binTreeAnc x (j + 1) (by omega)) - u (binTreeAnc x j (by omega))) ^ 2
        else 0 := by
  let Δ : ℕ → ℝ := fun j ↦
    if hj : j < x.level.val then
      u (binTreeAnc x (j + 1) (by omega)) - u (binTreeAnc x j (by omega))
    else 0
  have htel : u x - u (binTreeRoot h) = ∑ j ∈ Finset.range x.level.val, Δ j := by
    suffices ∀ m (hm : m ≤ x.level.val),
        ∑ j ∈ Finset.range m, Δ j = u (binTreeAnc x m hm) - u (binTreeRoot h) by
      have h := this x.level.val le_rfl
      rw [binTreeAnc_self] at h
      exact h.symm
    intro m
    induction m with
    | zero => intro _; simp [binTreeAnc_zero]
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega)]
      simp only [Δ, show m < x.level.val by omega, ↓reduceDIte]
      ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range x.level.val)
    (fun j ↦ Real.sqrt ((1 / 2 : ℝ) ^ (j + 1)))
    (fun j ↦ Real.sqrt ((2 : ℝ) ^ (j + 1)) * Δ j)
  have hprod : ∀ j ∈ Finset.range x.level.val,
      Real.sqrt ((1 / 2 : ℝ) ^ (j + 1)) * (Real.sqrt ((2 : ℝ) ^ (j + 1)) * Δ j) = Δ j := by
    intro j _
    rw [← mul_assoc, ← Real.sqrt_mul (by positivity), ← mul_pow]
    norm_num
  rw [Finset.sum_congr rfl hprod, ← htel] at hcs
  have hsq1 : ∑ j ∈ Finset.range x.level.val, Real.sqrt ((1 / 2 : ℝ) ^ (j + 1)) ^ 2 =
      ∑ j ∈ Finset.range x.level.val, ((1 / 2 : ℝ) ^ (j + 1)) :=
    Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (by positivity)
  have hsq2 : ∑ j ∈ Finset.range x.level.val, (Real.sqrt ((2 : ℝ) ^ (j + 1)) * Δ j) ^ 2 =
      ∑ j ∈ Finset.range x.level.val, (2 : ℝ) ^ (j + 1) * Δ j ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [hsq1, hsq2] at hcs
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range x.level.val, (2 : ℝ) ^ (j + 1) * Δ j ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  have hhalf_le1 : ∑ j ∈ Finset.range x.level.val, ((1 / 2 : ℝ) ^ (j + 1)) ≤ 1 := by
    rw [sum_half_pow_real]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ x.level.val := by positivity
    linarith
  have hle1 : (∑ j ∈ Finset.range x.level.val, ((1 / 2 : ℝ) ^ (j + 1))) *
      (∑ j ∈ Finset.range x.level.val, (2 : ℝ) ^ (j + 1) * Δ j ^ 2) ≤
      1 * (∑ j ∈ Finset.range x.level.val, (2 : ℝ) ^ (j + 1) * Δ j ^ 2) :=
    mul_le_mul_of_nonneg_right hhalf_le1 hsum_nn
  rw [one_mul] at hle1
  have hfinal := hcs.trans hle1
  have hcongr2 : ∑ j ∈ Finset.range x.level.val, (2 : ℝ) ^ (j + 1) * Δ j ^ 2 =
      ∑ j ∈ Finset.range x.level.val,
        if hj : j < x.level.val then
          (2 : ℝ) ^ (j + 1) *
            (u (binTreeAnc x (j + 1) (by omega)) - u (binTreeAnc x j (by omega))) ^ 2
        else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [Δ, Finset.mem_range.mp hj]
  rwa [hcongr2] at hfinal

private lemma card_descendants_binTree {h : ℕ} (w : BinTreeVertex h) :
    (Finset.univ.filter fun x : BinTreeVertex h ↦
      ∃ hle : w.level.val ≤ x.level.val, binTreeAnc x w.level.val hle = w).card =
      2 ^ (h - w.level.val + 1) - 1 := by
  let S := Finset.univ.filter fun x : BinTreeVertex h ↦
    ∃ hle : w.level.val ≤ x.level.val, binTreeAnc x w.level.val hle = w
  let T := (Finset.range (h - w.level.val + 1)).sigma fun r ↦ Finset.range (2 ^ r)
  have hbij : S.card = T.card := by
    refine Finset.card_bij
      (fun x _ ↦ ⟨x.level.val - w.level.val, x.idx.val % 2 ^ (x.level.val - w.level.val)⟩)
      (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun p hp ↦ ?_)
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨hle, _⟩ := hx
      have hxlt := x.level.isLt
      simp only [T, Finset.mem_sigma, Finset.mem_range]
      exact ⟨by omega, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      obtain ⟨hle₁, hanc₁⟩ := hx₁
      obtain ⟨hle₂, hanc₂⟩ := hx₂
      have hr : x₁.level.val - w.level.val = x₂.level.val - w.level.val :=
        congrArg Sigma.fst heq
      have hmod : x₁.idx.val % 2 ^ (x₁.level.val - w.level.val) =
          x₂.idx.val % 2 ^ (x₂.level.val - w.level.val) :=
        congrArg (fun q : Σ r : ℕ, ℕ ↦ q.2) heq
      have hdiv₁ : x₁.idx.val / 2 ^ (x₁.level.val - w.level.val) = w.idx.val :=
        congrArg (fun v : BinTreeVertex h ↦ v.idx.val) hanc₁
      have hdiv₂ : x₂.idx.val / 2 ^ (x₂.level.val - w.level.val) = w.idx.val :=
        congrArg (fun v : BinTreeVertex h ↦ v.idx.val) hanc₂
      have hidx : x₁.idx.val = x₂.idx.val := by
        have h1 := Nat.div_add_mod x₁.idx.val (2 ^ (x₁.level.val - w.level.val))
        have h2 := Nat.div_add_mod x₂.idx.val (2 ^ (x₂.level.val - w.level.val))
        rw [hdiv₁, hmod, hr] at h1; rw [hdiv₂] at h2; omega
      exact SimpleGraph.BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext (by omega), hidx⟩
    · simp only [T, Finset.mem_sigma, Finset.mem_range] at hp
      obtain ⟨hr, hq⟩ := hp
      have hwlt : w.idx.val < 2 ^ w.level.val :=
        lt_of_lt_of_eq w.idx.isLt
          (levelCard_binBranch h w.level.val (by have := w.level.isLt; omega))
      let x : BinTreeVertex h := binTreeMk (w.level.val + p.1) (by omega)
        (w.idx.val * 2 ^ p.1 + p.2) (by
          rw [pow_add]
          have : (w.idx.val + 1) * 2 ^ p.1 ≤ 2 ^ w.level.val * 2 ^ p.1 :=
            Nat.mul_le_mul_right _ hwlt
          nlinarith)
      refine ⟨x, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by simp [x, binTreeMk], SimpleGraph.BalancedTreeVertex.ext_iff_val.mpr ⟨rfl, ?_⟩⟩
        simp only [binTreeAnc, x, binTreeMk, show w.level.val + p.1 - w.level.val = p.1 by omega]
        rw [mul_comm w.idx.val (2 ^ p.1), Nat.mul_add_div (Nat.two_pow_pos _),
          Nat.div_eq_of_lt hq, add_zero]
      · ext
        · simp [x, binTreeMk]
        · simp only [x, binTreeMk, show w.level.val + p.1 - w.level.val = p.1 by omega,
            Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq]
          rfl
  rw [hbij]
  simp only [T, Finset.card_sigma, Finset.card_range, sum_range_two_pow]

/-- Guattery–Miller lower bound (`lem 3.8`): `1 / (n - 1) ≤ λ₂(B_n)` for all `h ≥ 1`. -/
theorem inv_card_sub_one_le_algebraicConnectivity_binTree {h : ℕ} (hh : 1 ≤ h) :
    1 / ((Fintype.card (BinTreeVertex h) : ℝ) - 1) ≤ (binTree h).algebraicConnectivity := by
  classical
  have _ : Nontrivial (BinTreeVertex h) := binTree_nontrivial hh
  set n : ℕ := Fintype.card (BinTreeVertex h)
  have hn_eq : n = 2 ^ (h + 1) - 1 := card_binTreeVertex h
  have hn3 : 3 ≤ n := by
    have : 4 ≤ 2 ^ (h + 1) :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  rw [SimpleGraph.algebraicConnectivity_eq_sInf_lapMatrix]
  obtain ⟨u₀, hu₀_sq, hu₀_sum, hu₀_eig⟩ :=
    SimpleGraph.exists_unit_eigenvector_algebraicConnectivity (binTree h)
  refine le_csInf ⟨(binTree h).algebraicConnectivity, u₀, hu₀_sq, hu₀_sum, ?_⟩ ?_
  · rw [hu₀_eig, dotProduct_smul, smul_eq_mul]
    have hdot : u₀ ⬝ᵥ u₀ = 1 := by simpa [dotProduct, sq] using hu₀_sq
    rw [hdot, mul_one]
  · rintro r ⟨u, hu_sq, hu_sum, rfl⟩
    rw [div_le_iff₀ hnm1_pos]
    have hroot_ge : 1 ≤ ∑ x : BinTreeVertex h, (u x - u (binTreeRoot h)) ^ 2 := by
      have hexp : ∑ x : BinTreeVertex h, (u x - u (binTreeRoot h)) ^ 2 =
          (∑ x : BinTreeVertex h, u x ^ 2) - 2 * u (binTreeRoot h) * (∑ x : BinTreeVertex h, u x) +
            (n : ℝ) * u (binTreeRoot h) ^ 2 := by
        have hterm : ∀ x : BinTreeVertex h,
            (u x - u (binTreeRoot h)) ^ 2 =
              u x ^ 2 - 2 * u (binTreeRoot h) * u x + u (binTreeRoot h) ^ 2 := fun x ↦ by ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      rw [hexp, hu_sq, hu_sum]
      have hnn : 0 ≤ (n : ℝ) * u (binTreeRoot h) ^ 2 := by positivity
      linarith
    have hpath_sum :
        (∑ x : BinTreeVertex h, (u x - u (binTreeRoot h)) ^ 2) ≤
          ((n : ℝ) - 1) * (u ⬝ᵥ ((binTree h).lapMatrix ℝ *ᵥ u)) := by
      rw [dotProduct_lapMatrix_binTree, Finset.mul_sum]
      have hrewrite : ∀ x : BinTreeVertex h,
          (∑ j ∈ Finset.range x.level.val,
            if hj : j < x.level.val then
              (2 : ℝ) ^ (j + 1) *
                (u (binTreeAnc x (j + 1) (by omega)) - u (binTreeAnc x j (by omega))) ^ 2
            else 0) =
          ∑ w : BinTreeVertex h,
            if hw : 1 ≤ w.level.val then
              if hle : w.level.val ≤ x.level.val then
                if binTreeAnc x w.level.val hle = w then
                  (2 : ℝ) ^ w.level.val * (u w - u (binTreeParent w hw)) ^ 2
                else 0
              else 0
            else 0 := by
        intro x
        have hxlt := x.level.isLt
        let P : BinTreeVertex h → Prop := fun w ↦
          1 ≤ w.level.val ∧ ∃ hle : w.level.val ≤ x.level.val, w = binTreeAnc x w.level.val hle
        have hw_match : ∀ w : BinTreeVertex h,
            (if hw : 1 ≤ w.level.val then
              if hle : w.level.val ≤ x.level.val then
                if binTreeAnc x w.level.val hle = w then
                  (2 : ℝ) ^ w.level.val * (u w - u (binTreeParent w hw)) ^ 2
                else 0
              else 0
            else 0) =
            if hw : P w then
              (2 : ℝ) ^ w.level.val * (u w - u (binTreeParent w hw.1)) ^ 2
            else 0 := by
          intro w
          by_cases hw1 : 1 ≤ w.level.val
          · by_cases hle : w.level.val ≤ x.level.val
            · by_cases hanc : binTreeAnc x w.level.val hle = w
              · have hc : P w := ⟨hw1, hle, hanc.symm⟩
                simp only [hw1, hle, hanc, hc, ↓reduceDIte, ↓reduceIte]
              · have hc : ¬ P w := fun ⟨_, _, h⟩ ↦ hanc h.symm
                simp only [hw1, hle, hanc, hc, ↓reduceDIte, ↓reduceIte]
            · have hc : ¬ P w := fun ⟨_, h, _⟩ ↦ hle h
              simp only [hw1, hle, hc, ↓reduceDIte]
          · have hc : ¬ P w := fun ⟨h, _⟩ ↦ hw1 h
            simp only [hw1, hc, ↓reduceDIte]
        simp_rw [hw_match]
        have hfil_sum : (∑ w : BinTreeVertex h,
            if hw : P w then (2 : ℝ) ^ w.level.val * (u w - u (binTreeParent w hw.1)) ^ 2 else 0) =
            ∑ w ∈ Finset.univ.filter P,
              if hw : P w then
                (2 : ℝ) ^ w.level.val * (u w - u (binTreeParent w hw.1)) ^ 2
              else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          split_ifs <;> rfl
        rw [hfil_sum]
        refine Finset.sum_bij (fun j hj ↦ binTreeAnc x (j + 1) (by
            have := Finset.mem_range.mp hj; omega))
          (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_) (fun w hw ↦ ?_) (fun j hj ↦ ?_)
        · have hj' := Finset.mem_range.mp hj
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, by dsimp [binTreeAnc]; omega,
            by dsimp [binTreeAnc]; omega, rfl⟩
        · have h := congrArg (fun v : BinTreeVertex h ↦ v.level.val) heq
          simp [binTreeAnc] at h; omega
        · rw [Finset.mem_filter] at hw
          obtain ⟨_, hw1, hle, hw_eq⟩ := hw
          refine ⟨w.level.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
          conv_rhs => rw [hw_eq]
          refine SimpleGraph.BalancedTreeVertex.ext_iff_val.mpr
            ⟨Fin.ext (by simp [binTreeAnc]; omega), ?_⟩
          simp [binTreeAnc, show w.level.val - 1 + 1 = w.level.val by omega]
        · have hj' := Finset.mem_range.mp hj
          have hp_mem : P (binTreeAnc x (j + 1) (by omega)) :=
            ⟨by dsimp [binTreeAnc]; omega, by dsimp [binTreeAnc]; omega, rfl⟩
          simp only [hj', hp_mem, ↓reduceDIte]
          have hlev : (binTreeAnc x (j + 1) (by omega)).level.val = j + 1 := rfl
          simp only [hlev, binTreeParent_binTreeAnc x hj']
      calc (∑ x : BinTreeVertex h, (u x - u (binTreeRoot h)) ^ 2)
          ≤ ∑ x : BinTreeVertex h, ∑ w : BinTreeVertex h,
              if hw : 1 ≤ w.level.val then
                if hle : w.level.val ≤ x.level.val then
                  if binTreeAnc x w.level.val hle = w then
                    (2 : ℝ) ^ w.level.val * (u w - u (binTreeParent w hw)) ^ 2
                  else 0
                else 0
              else 0 :=
            Finset.sum_le_sum fun x _ ↦ (sq_sub_root_le_path_sum u x).trans_eq (hrewrite x)
        _ = ∑ w : BinTreeVertex h, ∑ x : BinTreeVertex h,
              if hw : 1 ≤ w.level.val then
                if hle : w.level.val ≤ x.level.val then
                  if binTreeAnc x w.level.val hle = w then
                    (2 : ℝ) ^ w.level.val * (u w - u (binTreeParent w hw)) ^ 2
                  else 0
                else 0
              else 0 := Finset.sum_comm
        _ ≤ ∑ w : BinTreeVertex h,
              ((n : ℝ) - 1) *
                if hw : 1 ≤ w.level.val then (u w - u (binTreeParent w hw)) ^ 2 else 0 := by
            refine Finset.sum_le_sum fun w _ ↦ ?_
            by_cases hw : 1 ≤ w.level.val
            · simp only [hw, ↓reduceDIte]
              have hinner :
                  (∑ x : BinTreeVertex h,
                    if hle : w.level.val ≤ x.level.val then
                      if binTreeAnc x w.level.val hle = w then
                        (2 : ℝ) ^ w.level.val * (u w - u (binTreeParent w hw)) ^ 2
                      else 0
                    else 0) =
                  ((Finset.univ.filter fun x : BinTreeVertex h ↦
                    ∃ hle : w.level.val ≤ x.level.val, binTreeAnc x w.level.val hle = w).card : ℝ) *
                    ((2 : ℝ) ^ w.level.val * (u w - u (binTreeParent w hw)) ^ 2) := by
                have hite : ∀ x : BinTreeVertex h,
                    (if hle : w.level.val ≤ x.level.val then
                      if binTreeAnc x w.level.val hle = w then
                        (2 : ℝ) ^ w.level.val * (u w - u (binTreeParent w hw)) ^ 2
                      else 0
                    else 0) =
                    if ∃ hle : w.level.val ≤ x.level.val, binTreeAnc x w.level.val hle = w then
                      (2 : ℝ) ^ w.level.val * (u w - u (binTreeParent w hw)) ^ 2
                    else 0 := by
                  intro x; by_cases hle : w.level.val ≤ x.level.val <;> simp [hle]
                simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              rw [hinner, card_descendants_binTree w, ← mul_assoc]
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              have hwm_le : w.level.val ≤ h := by have := w.level.isLt; omega
              have hpow_le : 1 ≤ 2 ^ (h - w.level.val + 1) := Nat.one_le_two_pow
              have hnat_prod :
                  (2 ^ (h - w.level.val + 1) - 1) * 2 ^ w.level.val =
                    2 ^ (h + 1) - 2 ^ w.level.val := by
                rw [Nat.sub_mul, one_mul, ← pow_add,
                  show h - w.level.val + 1 + w.level.val = h + 1 by omega]
              have h2m : 2 ≤ 2 ^ w.level.val :=
                calc 2 = 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ w.level.val := Nat.pow_le_pow_right (by norm_num) hw
              have hnat_le : (2 ^ (h - w.level.val + 1) - 1) * 2 ^ w.level.val ≤ n - 1 := by
                rw [hnat_prod, hn_eq]; omega
              have hcast_le : (((2 ^ (h - w.level.val + 1) - 1) * 2 ^ w.level.val : ℕ) : ℝ) ≤
                  ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat_le
              rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ n),
                Nat.cast_one] at hcast_le
              exact hcast_le
            · simp [hw]
    linarith

/-- Guattery–Miller strict lower bound: `1 / n < λ₂(B_n)` for all `h ≥ 1`. -/
theorem inv_card_lt_algebraicConnectivity_binTree {h : ℕ} (hh : 1 ≤ h) :
    1 / (Fintype.card (BinTreeVertex h) : ℝ) < (binTree h).algebraicConnectivity := by
  have hn_eq := card_binTreeVertex h
  have h3 : (3 : ℝ) ≤ (Fintype.card (BinTreeVertex h) : ℝ) := by
    have : 4 ≤ 2 ^ (h + 1) :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 3 ≤ Fintype.card (BinTreeVertex h) := by omega
    exact_mod_cast this
  have hlt : 1 / (Fintype.card (BinTreeVertex h) : ℝ) <
      1 / ((Fintype.card (BinTreeVertex h) : ℝ) - 1) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; linarith
  exact hlt.trans_le (inv_card_sub_one_le_algebraicConnectivity_binTree hh)

/-- Antisymmetric Guattery–Miller Rayleigh test vector on `binTree h`: `0` at the root and
`±(2 - 2^{1 - d})` on the left/right subtrees at depth `d ≥ 1`. -/
noncomputable def binTreeTestVec (h : ℕ) (v : BinTreeVertex h) : ℝ :=
  if v.level.val = 0 then 0
  else if v.idx.val < 2 ^ (v.level.val - 1) then 2 - (1 / 2 : ℝ) ^ (v.level.val - 1)
  else -(2 - (1 / 2 : ℝ) ^ (v.level.val - 1))

private lemma sum_binTree_antisym {h : ℕ} (f : BinTreeVertex h → ℝ)
    (h0 : ∀ (hd : 0 ≤ h) (hi : 0 < 2 ^ 0), f (binTreeMk 0 hd 0 hi) = 0)
    (hsym : ∀ k (hk : k < h) i (hi : i < 2 ^ k),
      f (binTreeMk (k + 1) (by omega) i (by rw [pow_succ]; omega)) +
      f (binTreeMk (k + 1) (by omega) (2 ^ k + i) (by rw [pow_succ]; omega)) = 0) :
    ∑ v : BinTreeVertex h, f v = 0 := by
  rw [sum_binTreeVertex, Finset.sum_range_succ']
  have hroot : ∑ i ∈ Finset.range (2 ^ 0), binTreeEval f 0 i = 0 := by
    simp [binTreeEval_of_lt (Nat.zero_le h) zero_lt_one f, h0]
  rw [hroot, add_zero]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk' := Finset.mem_range.mp hk
  set half : ℕ := 2 ^ k
  have hsplit : Finset.range (2 ^ (k + 1)) = Finset.Ico 0 half ∪ Finset.Ico half (2 * half) := by
    have h2 : 2 ^ (k + 1) = 2 * half := by rw [pow_succ, mul_comm]
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 half (2 * half))]
  have s2 : ∑ i ∈ Finset.Ico half (2 * half), binTreeEval f (k + 1) i =
      ∑ i ∈ Finset.Ico 0 half, binTreeEval f (k + 1) (half + i) := by
    refine Finset.sum_bij (fun i _ ↦ i - half) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
      (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    · simp only [Finset.mem_Ico] at hi ⊢; omega
    · simp only [Finset.mem_Ico] at hi₁ hi₂; omega
    · simp only [Finset.mem_Ico] at hi
      exact ⟨half + i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by simp⟩
    · simp only [Finset.mem_Ico] at hi; congr 1; omega
  rw [s2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi' : i < half := (Finset.mem_Ico.mp hi).2
  have hi_lt : i < 2 ^ (k + 1) := by rw [pow_succ]; omega
  have hhi_lt : half + i < 2 ^ (k + 1) := by rw [pow_succ]; omega
  rw [binTreeEval_of_lt (by omega) hi_lt, binTreeEval_of_lt (by omega) hhi_lt]
  exact hsym k hk' i hi'

private lemma binTreeTestVec_props {h : ℕ} [DecidableRel (binTree h).Adj] (_hh : 2 ≤ h) :
    (∑ v : BinTreeVertex h, binTreeTestVec h v = 0) ∧
    (∑ v : BinTreeVertex h, binTreeTestVec h v ^ 2 =
      4 * ((Fintype.card (BinTreeVertex h) : ℝ) - 2 * (h : ℝ) - (1 / 2 : ℝ) ^ h)) ∧
    (binTreeTestVec h ⬝ᵥ ((binTree h).lapMatrix ℝ *ᵥ binTreeTestVec h) =
      4 * (1 - (1 / 2 : ℝ) ^ h)) := by
  have hsum0 : ∑ v : BinTreeVertex h, binTreeTestVec h v = 0 := by
    refine sum_binTree_antisym (binTreeTestVec h) (fun _ _ ↦ by simp [binTreeTestVec, binTreeMk])
      (fun k _ i hi ↦ ?_)
    simp only [binTreeTestVec, binTreeMk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, hi, show ¬ (2 ^ k + i < 2 ^ k) by omega]
    ring
  have hsq_sum : ∑ v : BinTreeVertex h, binTreeTestVec h v ^ 2 =
      4 * ((Fintype.card (BinTreeVertex h) : ℝ) - 2 * (h : ℝ) - (1 / 2 : ℝ) ^ h) := by
    rw [sum_binTreeVertex, Finset.sum_range_succ']
    have hroot :
        ∑ i ∈ Finset.range (2 ^ 0), binTreeEval (fun v ↦ binTreeTestVec h v ^ 2) 0 i = 0 := by
      simp [binTreeEval_of_lt (Nat.zero_le h) zero_lt_one, binTreeTestVec, binTreeMk]
    rw [hroot, add_zero]
    have hlevel : ∀ k ∈ Finset.range h,
        (∑ i ∈ Finset.range (2 ^ (k + 1)), binTreeEval (fun v ↦ binTreeTestVec h v ^ 2) (k + 1) i) =
        4 * (2 : ℝ) ^ (k + 1) - 8 + 2 * (1 / 2 : ℝ) ^ k := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have ht : ∀ i ∈ Finset.range (2 ^ (k + 1)),
          binTreeEval (fun v ↦ binTreeTestVec h v ^ 2) (k + 1) i = (2 - (1 / 2 : ℝ) ^ k) ^ 2 := by
        intro i hi
        rw [binTreeEval_of_lt (by omega) (Finset.mem_range.mp hi)]
        simp only [binTreeTestVec, binTreeMk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, Nat.add_sub_cancel]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      have hpow_one : (2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ k = 2 := by
        rw [pow_succ]
        calc (2 : ℝ) ^ k * 2 * (1 / 2 : ℝ) ^ k = 2 * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) := by ring
          _ = 2 * (2 * (1 / 2 : ℝ)) ^ k := by rw [← mul_pow]
          _ = 2 := by norm_num
      have hpow_cancel : (2 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) ^ k) ^ 2 = 2 * (1 / 2 : ℝ) ^ k := by
        rw [sq, ← mul_assoc, hpow_one]
      calc (2 : ℝ) ^ (k + 1) * (2 - (1 / 2 : ℝ) ^ k) ^ 2
          = 4 * (2 : ℝ) ^ (k + 1) - 4 * ((2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ k) +
              (2 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) ^ k) ^ 2 := by ring
        _ = 4 * (2 : ℝ) ^ (k + 1) - 8 + 2 * (1 / 2 : ℝ) ^ k := by rw [hpow_one, hpow_cancel]; ring
    rw [Finset.sum_congr rfl hlevel]
    have hsplit_sum :
        ∑ k ∈ Finset.range h, (4 * (2 : ℝ) ^ (k + 1) - 8 + 2 * (1 / 2 : ℝ) ^ k) =
          4 * (∑ k ∈ Finset.range h, (2 : ℝ) ^ (k + 1)) -
            (∑ _ ∈ Finset.range h, (8 : ℝ)) +
            4 * (∑ k ∈ Finset.range h, (1 / 2 : ℝ) ^ (k + 1)) := by
      have hhalf_eq : 4 * (∑ k ∈ Finset.range h, (1 / 2 : ℝ) ^ (k + 1)) =
          ∑ k ∈ Finset.range h, 2 * (1 / 2 : ℝ) ^ k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [pow_succ]; ring
      rw [hhalf_eq]; simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsplit_sum, sum_two_pow_succ_real, sum_half_pow_real, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, card_binTreeVertex]
    have hcard_cast : ((2 ^ (h + 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (h + 1) - 1 := by
      rw [Nat.cast_sub (two_le_two_pow_succ h |>.trans' (by norm_num)), Nat.cast_pow,
        Nat.cast_ofNat, Nat.cast_one]
    rw [hcard_cast]; ring
  have hquad : binTreeTestVec h ⬝ᵥ ((binTree h).lapMatrix ℝ *ᵥ binTreeTestVec h) =
      4 * (1 - (1 / 2 : ℝ) ^ h) := by
    rw [dotProduct_lapMatrix_binTree, sum_binTreeVertex, Finset.sum_range_succ']
    have hroot : ∑ i ∈ Finset.range (2 ^ 0),
        binTreeEval (fun w ↦ if hw : 1 ≤ w.level.val then
          (binTreeTestVec h w - binTreeTestVec h (binTreeParent w hw)) ^ 2 else 0) 0 i = 0 := by
      simp [binTreeEval_of_lt (Nat.zero_le h) zero_lt_one, binTreeMk]
    rw [hroot, add_zero]
    have hlevel : ∀ k ∈ Finset.range h,
        (∑ i ∈ Finset.range (2 ^ (k + 1)),
          binTreeEval (fun w ↦ if hw : 1 ≤ w.level.val then
            (binTreeTestVec h w - binTreeTestVec h (binTreeParent w hw)) ^ 2 else 0) (k + 1) i) =
        2 * (1 / 2 : ℝ) ^ k := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have ht : ∀ i ∈ Finset.range (2 ^ (k + 1)),
          binTreeEval (fun w ↦ if hw : 1 ≤ w.level.val then
            (binTreeTestVec h w - binTreeTestVec h (binTreeParent w hw)) ^ 2 else 0) (k + 1) i =
          ((1 / 2 : ℝ) ^ k) ^ 2 := by
        intro i hi
        rw [binTreeEval_of_lt (by omega) (Finset.mem_range.mp hi)]
        simp only [binTreeMk, le_add_iff_nonneg_left, zero_le, ↓reduceDIte]
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simp [binTreeTestVec, binTreeParent]; split_ifs <;> norm_num
        · have hhalf : i / 2 < 2 ^ (k - 1) ↔ i < 2 ^ k := by
            have hpow : 2 ^ k = 2 ^ (k - 1) * 2 := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
            rw [hpow, Nat.div_lt_iff_lt_mul (by norm_num)]
          simp only [binTreeTestVec, binTreeParent, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceIte, Nat.add_sub_cancel, show k ≠ 0 by omega, hhalf]
          have hpow_step : (1 / 2 : ℝ) ^ (k - 1) = 2 * (1 / 2 : ℝ) ^ k := by
            conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
            ring
          split_ifs <;> rw [hpow_step] <;> ring
      rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, pow_succ]
      calc (2 : ℝ) ^ k * 2 * ((1 / 2 : ℝ) ^ k) ^ 2
          = 2 * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ k := by ring
        _ = 2 * (2 * (1 / 2 : ℝ)) ^ k * (1 / 2 : ℝ) ^ k := by rw [← mul_pow]
        _ = 2 * (1 / 2 : ℝ) ^ k := by norm_num
    rw [Finset.sum_congr rfl hlevel]
    have hpull : ∑ k ∈ Finset.range h, 2 * (1 / 2 : ℝ) ^ k =
        4 * ∑ k ∈ Finset.range h, (1 / 2 : ℝ) ^ (k + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [pow_succ]; ring
    rw [hpull, sum_half_pow_real]
  exact ⟨hsum0, hsq_sum, hquad⟩

/-- Guattery–Miller upper bound (`lem 3.8`): `λ₂(B_n) < 2 / n` for all heights `h ≥ 2` (`n ≥ 7`). -/
theorem algebraicConnectivity_binTree_lt_two_div_card {h : ℕ} (hh : 2 ≤ h) :
    (binTree h).algebraicConnectivity < 2 / (Fintype.card (BinTreeVertex h) : ℝ) := by
  classical
  set n : ℕ := Fintype.card (BinTreeVertex h)
  have hn_eq : n = 2 ^ (h + 1) - 1 := card_binTreeVertex h
  have hn7 : 7 ≤ n := by
    have : 8 ≤ 2 ^ (h + 1) :=
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [show (7 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn7]
  obtain ⟨hsum0, hsq_sum, hquad⟩ := binTreeTestVec_props hh
  have hray := SimpleGraph.algebraicConnectivity_mul_sum_sq_le_lapMatrix (binTree h) hsum0
  rw [hsq_sum, hquad] at hray
  have hhalf_le : (1 / 2 : ℝ) ^ h ≤ 1 / 4 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hh).trans (by norm_num)
  have hgap : 4 * (h : ℝ) + 3 * (1 / 2 : ℝ) ^ h < (2 : ℝ) ^ (h + 1) + 1 := by
    have hlin : ∀ m : ℕ, 2 ≤ m → 4 * (m : ℝ) + 1 ≤ (2 : ℝ) ^ (m + 1) + 1 := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        rw [Nat.cast_add, Nat.cast_one, pow_succ]
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hpow_ge : (8 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
          have : 8 ≤ 2 ^ (m + 1) :=
            calc 8 = 2 ^ 3 := by norm_num
              _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast this
        linarith
    linarith [hlin h hh]
  have hcard_cast : (n : ℝ) = (2 : ℝ) ^ (h + 1) - 1 := by
    rw [hn_eq, Nat.cast_sub (two_le_two_pow_succ h |>.trans' (by norm_num)), Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one]
  have hmul_half : (n : ℝ) * (1 / 2 : ℝ) ^ h = 2 - (1 / 2 : ℝ) ^ h := by
    rw [hcard_cast, pow_succ]
    calc ((2 : ℝ) ^ h * 2 - 1) * (1 / 2 : ℝ) ^ h
        = 2 * ((2 : ℝ) ^ h * (1 / 2 : ℝ) ^ h) - (1 / 2 : ℝ) ^ h := by ring
      _ = 2 * (2 * (1 / 2 : ℝ)) ^ h - (1 / 2 : ℝ) ^ h := by rw [← mul_pow]
      _ = 2 - (1 / 2 : ℝ) ^ h := by norm_num
  have hstrict_num :
      4 * (1 - (1 / 2 : ℝ) ^ h) * (n : ℝ) <
        2 * (4 * ((n : ℝ) - 2 * (h : ℝ) - (1 / 2 : ℝ) ^ h)) := by linarith
  have hsq_pos : 0 < 4 * ((n : ℝ) - 2 * (h : ℝ) - (1 / 2 : ℝ) ^ h) := by
    have : 0 < 4 * (1 - (1 / 2 : ℝ) ^ h) * (n : ℝ) := by nlinarith
    linarith
  rw [lt_div_iff₀ hn_pos]; nlinarith

/-- Spectral parameter sandwich for `binTree h` (`h ≥ 2`, `n = 2^{h+1} - 1`):
`n(n - 1) / 2 < γ(B_n) < n(n - 1)`. -/
theorem gammaParam_binTree_bounds {h : ℕ} [DecidableRel (binTree h).Adj] (hh : 2 ≤ h) :
    ((Fintype.card (BinTreeVertex h) : ℝ) * ((Fintype.card (BinTreeVertex h) : ℝ) - 1)) / 2 <
        gammaParam (binTree h) ∧
      gammaParam (binTree h) <
        (Fintype.card (BinTreeVertex h) : ℝ) * ((Fintype.card (BinTreeVertex h) : ℝ) - 1) := by
  have _ : Nontrivial (BinTreeVertex h) := binTree_nontrivial (by omega)
  set n : ℕ := Fintype.card (BinTreeVertex h)
  have hlam_pos : 0 < (binTree h).algebraicConnectivity :=
    (SimpleGraph.algebraicConnectivity_pos_iff_connected (binTree h)).mpr (binTree_connected h)
  have hlam_lo : 1 / (n : ℝ) < (binTree h).algebraicConnectivity :=
    inv_card_lt_algebraicConnectivity_binTree (by omega : 1 ≤ h)
  have hlam_hi : (binTree h).algebraicConnectivity < 2 / (n : ℝ) :=
    algebraicConnectivity_binTree_lt_two_div_card hh
  have h2 := two_le_two_pow_succ h
  have he_eq : ((binTree h).edgeFinset.card : ℝ) = (n : ℝ) - 1 := by
    rw [card_edgeFinset_binTree, show n = 2 ^ (h + 1) - 1 from card_binTreeVertex h,
      Nat.cast_sub h2, Nat.cast_sub (by omega)]; push_cast; ring
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have h4 : 4 ≤ 2 ^ (h + 1) :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ≤ n := by rw [show n = 2 ^ (h + 1) - 1 from card_binTreeVertex h]; omega
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  rw [gammaParam_def, he_eq]
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num) hlam_pos]; rw [lt_div_iff₀ hn_pos] at hlam_hi; nlinarith
  · rw [div_lt_iff₀ hlam_pos]; rw [div_lt_iff₀ hn_pos] at hlam_lo; nlinarith

/-- Example `eg: binary tree, L2` / Table 2: `L²` mixing time bounds
`(n² - n - 1) log(ε⁻¹) < t_{ε, 2}(B_n) ≤ ⌈4 (n² - n) log(ε⁻¹)⌉₊` for `h ≥ 2` and `0 < ε < 1`. -/
theorem binTree_L2_mixing {h : ℕ} [DecidableRel (binTree h).Adj] (hh : 2 ≤ h)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    let _ : Nontrivial (BinTreeVertex h) := binTree_nontrivial (by omega)
    let hE := edgeFinset_nonempty_of_connected (binTree_connected h)
    let n : ℝ := (Fintype.card (BinTreeVertex h) : ℝ)
    (n ^ 2 - n - 1) * Real.log ε⁻¹ < (mixingTimeL2 (binTree h) hE ε : ℝ) ∧
      mixingTimeL2 (binTree h) hE ε ≤ ⌈4 * (n ^ 2 - n) * Real.log ε⁻¹⌉₊ := by
  intro _ hE n
  obtain ⟨hl, hu⟩ := mixingTimeL2_bounds (binTree_connected h) hE hε
  obtain ⟨hgl, hgu⟩ := gammaParam_binTree_bounds hh
  have hlog_pos : 0 < Real.log ε⁻¹ := Real.log_pos (one_lt_inv₀ hε |>.mpr hε1)
  exact ⟨(mul_lt_mul_of_pos_right (by nlinarith) hlog_pos).trans_le hl,
    hu.trans (Nat.ceil_mono (mul_le_mul_of_nonneg_right (by nlinarith) hlog_pos.le))⟩
/-! ### `L² → L¹` mixing lower bound on `binTree h` (`eg: binary tree, t12`, `h ≥ 1`) -/

/-- Antisymmetric unit vector on `binTree h`: `0` at the root, `+1 / √(n - 1)` on the left subtree,
and `-1 / √(n - 1)` on the right subtree. -/
noncomputable def binTreeAntiVec (h : ℕ) (v : BinTreeVertex h) : ℝ :=
  if v.level.val = 0 then 0
  else if v.idx.val < 2 ^ (v.level.val - 1) then 1 / Real.sqrt (2 ^ (h + 1) - 2 : ℝ)
  else -(1 / Real.sqrt (2 ^ (h + 1) - 2 : ℝ))

/-- One-step recursion for the left-subtree level profile `a d` (`1 ≤ d ≤ h`) under `avgMatrix`. -/
noncomputable def binTreeLevelStep (h : ℕ) (a : ℕ → ℝ) (d : ℕ) : ℝ :=
  let m : ℝ := (2 ^ (h + 1) - 2 : ℝ)
  if d = 0 then 0
  else if d < h then
    a d - (2 * m)⁻¹ * (3 * a d - (if d = 1 then 0 else a (d - 1)) - 2 * a (d + 1))
  else if d = h then
    a h - (2 * m)⁻¹ * (a h - (if h = 1 then 0 else a (h - 1)))
  else 0

/-- Exact `t`-step left-subtree level profile `l^t_d` (`0 ≤ d ≤ h`) of `(avgMatrix B_h)^t v₀`. -/
noncomputable def binTreeLevelProfile (h : ℕ) : ℕ → ℕ → ℝ
  | 0, d => if 1 ≤ d ∧ d ≤ h then 1 / Real.sqrt (2 ^ (h + 1) - 2 : ℝ) else 0
  | t + 1, d => binTreeLevelStep h (binTreeLevelProfile h t) d

private lemma binTreeLevelProfile_mono {h : ℕ} (hh : 1 ≤ h) (t : ℕ) :
    0 ≤ binTreeLevelProfile h t 1 ∧
      ∀ d, 1 ≤ d → d < h → binTreeLevelProfile h t d ≤ binTreeLevelProfile h t (d + 1) := by
  induction t with
  | zero =>
    refine ⟨by simp [binTreeLevelProfile, hh], fun d hd1 hdh ↦ ?_⟩
    simp [binTreeLevelProfile, hd1, show d ≤ h by omega, show 1 ≤ d + 1 by omega,
      show d + 1 ≤ h by omega]
  | succ t ih =>
    obtain ⟨h1_nn, hmono⟩ := ih
    set m : ℝ := (2 ^ (h + 1) - 2 : ℝ)
    have hm_ge : (2 : ℝ) ≤ m := two_le_two_pow_succ_sub_two hh
    have hm_pos : 0 < m := by linarith
    have h2m_pos : 0 < 2 * m := by linarith
    rcases Nat.eq_or_lt_of_le hh with rfl | hh2
    · refine ⟨?_, fun d _ hdh ↦ by omega⟩
      simp only [binTreeLevelProfile, binTreeLevelStep, one_ne_zero, ↓reduceIte, lt_self_iff_false]
      have h1_eq : binTreeLevelProfile 1 t 1 - (2 * m)⁻¹ * (binTreeLevelProfile 1 t 1 - 0) =
          (1 - (2 * m)⁻¹) * binTreeLevelProfile 1 t 1 := by ring
      rw [h1_eq]
      have hcoef : 0 ≤ 1 - (2 * m)⁻¹ := by
        have : (2 * m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith); linarith
      exact mul_nonneg hcoef h1_nn
    · have h2_nn : 0 ≤ binTreeLevelProfile h t 2 := h1_nn.trans (hmono 1 le_rfl (by omega))
      refine ⟨?_, fun d hd1 hdh ↦ ?_⟩
      · simp only [binTreeLevelProfile, binTreeLevelStep, one_ne_zero, ↓reduceIte,
          show 1 < h by omega]
        have h1_eq :
            binTreeLevelProfile h t 1 -
              (2 * m)⁻¹ * (3 * binTreeLevelProfile h t 1 - 0 - 2 * binTreeLevelProfile h t 2) =
            (1 - 3 * (2 * m)⁻¹) * binTreeLevelProfile h t 1 +
              2 * (2 * m)⁻¹ * binTreeLevelProfile h t 2 := by ring
        rw [h1_eq]
        have hc1 : 0 ≤ 1 - 3 * (2 * m)⁻¹ := by
          rw [sub_nonneg, ← div_eq_mul_inv, div_le_one h2m_pos]; linarith
        have hc2 : 0 ≤ 2 * (2 * m)⁻¹ := by positivity
        linarith [mul_nonneg hc1 h1_nn, mul_nonneg hc2 h2_nn]
      · have hprev_nn : 0 ≤ binTreeLevelProfile h t d -
            (if d = 1 then 0 else binTreeLevelProfile h t (d - 1)) := by
          by_cases hd_eq1 : d = 1
          · subst hd_eq1; simpa using h1_nn
          · simp only [hd_eq1, ↓reduceIte, sub_nonneg]
            have hstep := hmono (d - 1) (by omega) (by omega)
            rwa [show d - 1 + 1 = d by omega] at hstep
        have hcurr_nn : 0 ≤ binTreeLevelProfile h t (d + 1) - binTreeLevelProfile h t d :=
          sub_nonneg.mpr (hmono d hd1 hdh)
        by_cases hd_last : d + 1 < h
        · have hnext_nn : 0 ≤ binTreeLevelProfile h t (d + 2) - binTreeLevelProfile h t (d + 1) :=
            sub_nonneg.mpr (hmono (d + 1) (by omega) hd_last)
          simp only [binTreeLevelProfile, binTreeLevelStep, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, ↓reduceIte, show d ≠ 0 by omega, show d < h by omega, hd_last,
            show d + 1 ≠ 1 by omega, Nat.add_sub_cancel, show d + 1 + 1 = d + 2 by omega]
          have hdiff :
              (binTreeLevelProfile h t (d + 1) -
                (2 * m)⁻¹ * (3 * binTreeLevelProfile h t (d + 1) - binTreeLevelProfile h t d -
                  2 * binTreeLevelProfile h t (d + 2))) -
              (binTreeLevelProfile h t d -
                (2 * m)⁻¹ * (3 * binTreeLevelProfile h t d -
                  (if d = 1 then 0 else binTreeLevelProfile h t (d - 1)) -
                  2 * binTreeLevelProfile h t (d + 1))) =
              (1 - 3 * (2 * m)⁻¹) * (binTreeLevelProfile h t (d + 1) - binTreeLevelProfile h t d) +
                (2 * m)⁻¹ * (binTreeLevelProfile h t d -
                  (if d = 1 then 0 else binTreeLevelProfile h t (d - 1))) +
                2 * (2 * m)⁻¹ *
                  (binTreeLevelProfile h t (d + 2) - binTreeLevelProfile h t (d + 1)) := by ring
          rw [← sub_nonneg, hdiff]
          have hc1 : 0 ≤ 1 - 3 * (2 * m)⁻¹ := by
            rw [sub_nonneg, ← div_eq_mul_inv, div_le_one h2m_pos]; linarith
          have hc2 : 0 ≤ (2 * m)⁻¹ := by positivity
          have hc3 : 0 ≤ 2 * (2 * m)⁻¹ := by positivity
          linarith [mul_nonneg hc1 hcurr_nn, mul_nonneg hc2 hprev_nn, mul_nonneg hc3 hnext_nn]
        · have hdh_eq : d + 1 = h := by omega
          simp only [binTreeLevelProfile, binTreeLevelStep, ↓reduceIte, show d ≠ 0 by omega,
            show d < h by omega, hdh_eq, show h ≠ 0 by omega, lt_self_iff_false,
            show h ≠ 1 by omega, show h - 1 = d by omega]
          have hdiff :
              (binTreeLevelProfile h t h -
                (2 * m)⁻¹ * (binTreeLevelProfile h t h - binTreeLevelProfile h t d)) -
              (binTreeLevelProfile h t d -
                (2 * m)⁻¹ * (3 * binTreeLevelProfile h t d -
                  (if d = 1 then 0 else binTreeLevelProfile h t (d - 1)) -
                  2 * binTreeLevelProfile h t h)) =
              (1 - 3 * (2 * m)⁻¹) * (binTreeLevelProfile h t h - binTreeLevelProfile h t d) +
                (2 * m)⁻¹ * (binTreeLevelProfile h t d -
                  (if d = 1 then 0 else binTreeLevelProfile h t (d - 1))) := by ring
          rw [← sub_nonneg, hdiff]
          have hc1 : 0 ≤ 1 - 3 * (2 * m)⁻¹ := by
            rw [sub_nonneg, ← div_eq_mul_inv, div_le_one h2m_pos]; linarith
          have hc2 : 0 ≤ (2 * m)⁻¹ := by positivity
          have hcurr_nn' : 0 ≤ binTreeLevelProfile h t h - binTreeLevelProfile h t d := by
            simpa [hdh_eq] using hcurr_nn
          linarith [mul_nonneg hc1 hcurr_nn', mul_nonneg hc2 hprev_nn]

private lemma binTree_avgMatrix_pow_mulVec {h : ℕ} [DecidableRel (binTree h).Adj]
    (hh : 1 ≤ h) (t : ℕ) (v : BinTreeVertex h) :
    ((avgMatrix (binTree h) ^ t) *ᵥ binTreeAntiVec h) v =
      if v.level.val = 0 then 0
      else if v.idx.val < 2 ^ (v.level.val - 1) then binTreeLevelProfile h t v.level.val
      else -binTreeLevelProfile h t v.level.val := by
  have he_eq : ((binTree h).edgeFinset.card : ℝ) = (2 ^ (h + 1) - 2 : ℝ) := by
    rw [card_edgeFinset_binTree, Nat.cast_sub (two_le_two_pow_succ h)]; push_cast; rfl
  induction t generalizing v with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec]
    have hvle : v.level.val ≤ h := by have := v.level.isLt; omega
    simp only [binTreeAntiVec, binTreeLevelProfile]
    by_cases hv0 : v.level.val = 0
    · simp [hv0]
    · simp [hv0, hvle, show 1 ≤ v.level.val by omega]
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    set f : BinTreeVertex h → ℝ := (avgMatrix (binTree h) ^ t) *ᵥ binTreeAntiVec h
    have hf : ∀ w : BinTreeVertex h, f w =
        if w.level.val = 0 then 0
        else if w.idx.val < 2 ^ (w.level.val - 1) then binTreeLevelProfile h t w.level.val
        else -binTreeLevelProfile h t w.level.val := ih
    rw [avgMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, he_eq, SimpleGraph.lapMatrix_mulVec_apply]
    by_cases hv0 : v.level.val = 0
    · have hv_root : v = binTreeRoot h := by
        refine SimpleGraph.BalancedTreeVertex.ext_iff_val.mpr ⟨Fin.ext hv0, ?_⟩
        have hlt : v.idx.val < 2 ^ 0 :=
          lt_of_lt_of_eq v.idx.isLt (by rw [hv0]; exact levelCard_binBranch h 0 (Nat.zero_le h))
        simp [binTreeRoot]; omega
      let c0 : BinTreeVertex h := binTreeMk 1 hh 0 (by norm_num)
      let c1 : BinTreeVertex h := binTreeMk 1 hh 1 (by norm_num)
      have hnb_pair : (binTree h).neighborFinset (binTreeRoot h) = {c0, c1} := by
        ext w
        rw [SimpleGraph.mem_neighborFinset, binTree_adj_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton,
          SimpleGraph.BalancedTreeVertex.ext_iff_val, Fin.ext_iff, c0, c1, binTreeMk,
          binTreeRoot, SimpleGraph.balancedTreeRoot_level, SimpleGraph.balancedTreeRoot_idx_val]
        constructor
        · rintro (⟨hw1, hl, hi⟩ | ⟨hr1, _⟩)
          · have hwlt : w.idx.val < 2 ^ w.level.val :=
              lt_of_lt_of_eq w.idx.isLt
                (levelCard_binBranch h w.level.val (by have := w.level.isLt; omega))
            simp [binTreeParent] at hl hi; omega
          · simp at hr1
        · rintro (⟨hl, hi⟩ | ⟨hl, hi⟩) <;> left <;>
            refine ⟨by omega, ?_, by simp [binTreeParent]; omega⟩ <;>
            · simp [binTreeParent]; omega
      have hc_ne : c0 ≠ c1 := by
        intro heq; have h := congrArg (fun u : BinTreeVertex h ↦ u.idx.val) heq
        simp [c0, c1, binTreeMk] at h
      have hdeg : ((binTree h).degree v : ℝ) = 2 := by
        rw [hv_root, ← SimpleGraph.card_neighborFinset_eq_degree, hnb_pair,
          Finset.card_pair hc_ne]
        norm_num
      have hnb_sum : ∑ w ∈ (binTree h).neighborFinset v, f w = 0 := by
        rw [hv_root, hnb_pair, Finset.sum_pair hc_ne, hf c0, hf c1]
        simp [c0, c1, binTreeMk]
      rw [hdeg, hnb_sum, hf v]; simp [hv0]
    · have hv_pos : 1 ≤ v.level.val := by omega
      have hv_le_h : v.level.val ≤ h := by have := v.level.isLt; omega
      let p : BinTreeVertex h := binTreeParent v hv_pos
      have hfp : f p =
          if v.idx.val < 2 ^ (v.level.val - 1) then
            (if v.level.val = 1 then 0 else binTreeLevelProfile h t (v.level.val - 1))
          else
            -(if v.level.val = 1 then 0 else binTreeLevelProfile h t (v.level.val - 1)) := by
        rw [hf p]
        by_cases hp0 : p.level.val = 0
        · have hv1 : v.level.val = 1 := by simp [p, binTreeParent] at hp0; omega
          simp [hp0, hv1]
        · have hv_ne1 : v.level.val ≠ 1 := by simp [p, binTreeParent] at hp0; omega
          have hpm1_ne : v.level.val - 1 ≠ 0 := by omega
          simp only [↓reduceIte, p, binTreeParent, hv_ne1, hpm1_ne]
          have hdiv_lt : v.idx.val / 2 < 2 ^ (v.level.val - 1 - 1) ↔
              v.idx.val < 2 ^ (v.level.val - 1) := by
            have hpow : 2 ^ (v.level.val - 1) = 2 ^ (v.level.val - 1 - 1) * 2 := by
              conv_lhs => rw [show v.level.val - 1 = (v.level.val - 1 - 1) + 1 by omega, pow_succ]
            rw [hpow, Nat.div_lt_iff_lt_mul (by norm_num)]
          simp [hdiv_lt]
      by_cases hvh : v.level.val < h
      · have hv_idx_lt : v.idx.val < 2 ^ v.level.val :=
          lt_of_lt_of_eq v.idx.isLt (levelCard_binBranch h v.level.val hv_le_h)
        let c0 : BinTreeVertex h :=
          binTreeMk (v.level.val + 1) (by omega) (2 * v.idx.val) (by rw [pow_succ]; omega)
        let c1 : BinTreeVertex h :=
          binTreeMk (v.level.val + 1) (by omega) (2 * v.idx.val + 1) (by rw [pow_succ]; omega)
        have hnb : (binTree h).neighborFinset v = {p, c0, c1} := by
          ext w
          rw [SimpleGraph.mem_neighborFinset, binTree_adj_iff]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (⟨hw1, rfl⟩ | ⟨_, rfl⟩)
            · have hmod : w.idx.val = 2 * (w.idx.val / 2) ∨
                  w.idx.val = 2 * (w.idx.val / 2) + 1 := by omega
              rcases hmod with hm0 | hm1
              · right; left
                exact SimpleGraph.BalancedTreeVertex.ext_iff_val.mpr
                  ⟨Fin.ext (by simp [binTreeParent, c0, binTreeMk]; omega),
                   by simp [binTreeParent, c0, binTreeMk]; omega⟩
              · right; right
                exact SimpleGraph.BalancedTreeVertex.ext_iff_val.mpr
                  ⟨Fin.ext (by simp [binTreeParent, c1, binTreeMk]; omega),
                   by simp [binTreeParent, c1, binTreeMk]; omega⟩
            · left; rfl
          · rintro (rfl | rfl | rfl)
            · right; exact ⟨hv_pos, rfl⟩
            · left; refine ⟨by simp [c0, binTreeMk], SimpleGraph.BalancedTreeVertex.ext_iff_val.mpr
                ⟨Fin.ext (by simp [binTreeParent, c0, binTreeMk]),
                 by simp [binTreeParent, c0, binTreeMk]⟩⟩
            · left; refine ⟨by simp [c1, binTreeMk], SimpleGraph.BalancedTreeVertex.ext_iff_val.mpr
                ⟨Fin.ext (by simp [binTreeParent, c1, binTreeMk]),
                 by simp [binTreeParent, c1, binTreeMk]; omega⟩⟩
        have hpc0 : p ≠ c0 := fun heq ↦ by
          have hl := congrArg (fun u : BinTreeVertex h ↦ u.level.val) heq
          simp [p, binTreeParent, c0, binTreeMk] at hl
        have hpc1 : p ≠ c1 := fun heq ↦ by
          have hl := congrArg (fun u : BinTreeVertex h ↦ u.level.val) heq
          simp [p, binTreeParent, c1, binTreeMk] at hl
        have hc01 : c0 ≠ c1 := fun heq ↦ by
          have hi := congrArg (fun u : BinTreeVertex h ↦ u.idx.val) heq
          simp [c0, c1, binTreeMk] at hi
        have hdeg : ((binTree h).degree v : ℝ) = 3 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_insert_of_notMem,
            Finset.card_pair hc01]
          · norm_num
          · simp [hpc0, hpc1]
        have hsum_nb : ∑ w ∈ (binTree h).neighborFinset v, f w = f p + f c0 + f c1 := by
          rw [hnb, Finset.sum_insert (by simp [hpc0, hpc1]), Finset.sum_insert (by simp [hc01]),
            Finset.sum_singleton]
          ring
        have hc0_half : (2 * v.idx.val < 2 ^ (v.level.val + 1 - 1)) ↔
            v.idx.val < 2 ^ (v.level.val - 1) := by
          simp only [Nat.add_sub_cancel]
          have hpow : 2 ^ v.level.val = 2 * 2 ^ (v.level.val - 1) := by
            conv_lhs => rw [show v.level.val = (v.level.val - 1) + 1 by omega, pow_succ, mul_comm]
          omega
        have hc1_half : (2 * v.idx.val + 1 < 2 ^ (v.level.val + 1 - 1)) ↔
            v.idx.val < 2 ^ (v.level.val - 1) := by
          simp only [Nat.add_sub_cancel]
          have hpow : 2 ^ v.level.val = 2 * 2 ^ (v.level.val - 1) := by
            conv_lhs => rw [show v.level.val = (v.level.val - 1) + 1 by omega, pow_succ, mul_comm]
          omega
        rw [hdeg, hsum_nb, hf v, hfp, hf c0, hf c1]
        simp only [hv0, ↓reduceIte, binTreeLevelProfile, binTreeLevelStep, hvh,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, c0, c1, binTreeMk, hc0_half, hc1_half]
        split_ifs <;> ring
      · have hveq : v.level.val = h := by omega
        have hnb : (binTree h).neighborFinset v = {p} := by
          ext w
          rw [SimpleGraph.mem_neighborFinset, binTree_adj_iff]
          simp only [Finset.mem_singleton]
          constructor
          · rintro (⟨_, rfl⟩ | ⟨_, rfl⟩)
            · have := w.level.isLt; simp [binTreeParent] at hveq; omega
            · rfl
          · rintro rfl; right; exact ⟨hv_pos, rfl⟩
        have hdeg : ((binTree h).degree v : ℝ) = 1 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton, Nat.cast_one]
        rw [hdeg, hnb, Finset.sum_singleton, hf v, hfp]
        simp only [↓reduceIte, binTreeLevelProfile, binTreeLevelStep, hveq,
          show h ≠ 0 by omega, lt_self_iff_false]
        split_ifs <;> ring

private lemma binTree_telescoping_sum (a : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    (∑ d ∈ Finset.Icc 1 k, (2 : ℝ) ^ (d - 1) *
      (if d < k then -(3 * a d - (if d = 1 then 0 else a (d - 1)) - 2 * a (d + 1))
       else -(a k - a (k - 1)))) = -a 1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    simp; ring
  | succ k hk ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hk_split : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hrest :
        ∑ d ∈ Finset.Icc 1 k, (2 : ℝ) ^ (d - 1) *
          (if d < k + 1 then -(3 * a d - (if d = 1 then 0 else a (d - 1)) - 2 * a (d + 1))
           else -(a (k + 1) - a (k + 1 - 1))) =
        (∑ d ∈ Finset.Icc 1 k, (2 : ℝ) ^ (d - 1) *
          (if d < k then -(3 * a d - (if d = 1 then 0 else a (d - 1)) - 2 * a (d + 1))
           else -(a k - a (k - 1)))) +
          (2 : ℝ) ^ (k - 1) * (-(2 * a k - 2 * a (k + 1))) := by
      have hk_notMem : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
      rw [hk_split, Finset.sum_insert hk_notMem, Finset.sum_insert hk_notMem]
      have hsame : ∑ d ∈ Finset.Icc 1 (k - 1), (2 : ℝ) ^ (d - 1) *
          (if d < k + 1 then -(3 * a d - (if d = 1 then 0 else a (d - 1)) - 2 * a (d + 1))
           else -(a (k + 1) - a (k + 1 - 1))) =
          ∑ d ∈ Finset.Icc 1 (k - 1), (2 : ℝ) ^ (d - 1) *
          (if d < k then -(3 * a d - (if d = 1 then 0 else a (d - 1)) - 2 * a (d + 1))
           else -(a k - a (k - 1))) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        simp only [Finset.mem_Icc] at hd
        simp [show d < k + 1 by omega, show d < k by omega]
      rw [hsame]
      simp only [lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, lt_self_iff_false,
        show k ≠ 1 by omega]
      ring
    rw [hrest, ih]
    simp only [lt_self_iff_false, ↓reduceIte, Nat.add_sub_cancel]
    have hpow_k : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [hpow_k]; ring

private lemma binTree_leftMass_lower_bound {h : ℕ} (hh : 1 ≤ h) (t : ℕ) :
    let m : ℝ := (2 ^ (h + 1) - 2 : ℝ)
    (Real.sqrt m / 2) * (1 - (m ^ 2)⁻¹) ^ t ≤
      ∑ d ∈ Finset.Icc 1 h, (2 : ℝ) ^ (d - 1) * binTreeLevelProfile h t d := by
  intro m
  set M : ℕ → ℝ := fun s ↦ ∑ d ∈ Finset.Icc 1 h, (2 : ℝ) ^ (d - 1) * binTreeLevelProfile h s d
  have hm_ge2 : (2 : ℝ) ≤ m := two_le_two_pow_succ_sub_two hh
  have hm_pos : 0 < m := by linarith
  have hsum_pow : ∑ d ∈ Finset.Icc 1 h, (2 : ℝ) ^ (d - 1) = m / 2 := by
    rw [sum_Icc_one_eq_sum_range]
    have h2 : ∑ k ∈ Finset.range h, (2 : ℝ) ^ (k + 1 - 1) =
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range h, (2 : ℝ) ^ (k + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.add_sub_cancel, pow_succ]; ring
    rw [h2, sum_two_pow_succ_real]; dsimp only [m]; ring
  have hM0 : M 0 = Real.sqrt m / 2 := by
    dsimp only [M]
    have ht : ∀ d ∈ Finset.Icc 1 h,
        (2 : ℝ) ^ (d - 1) * binTreeLevelProfile h 0 d = (2 : ℝ) ^ (d - 1) * (1 / Real.sqrt m) := by
      intro d hd; simp only [Finset.mem_Icc] at hd; simp [binTreeLevelProfile, hd.1, hd.2, m]
    rw [Finset.sum_congr rfl ht, ← Finset.sum_mul, hsum_pow]
    have hsqrt_ne : Real.sqrt m ≠ 0 := by positivity
    calc (m / 2) * (1 / Real.sqrt m)
        = (Real.sqrt m ^ 2 / 2) * (1 / Real.sqrt m) := by rw [Real.sq_sqrt hm_pos.le]
      _ = Real.sqrt m / 2 := by field_simp [hsqrt_ne]
  have hM_step : ∀ s : ℕ, M (s + 1) = M s - binTreeLevelProfile h s 1 / (2 * m) := by
    intro s
    have h2m_ne : 2 * m ≠ 0 := by positivity
    suffices hmul : 2 * m * (M (s + 1) - M s) = -binTreeLevelProfile h s 1 by
      have hdiv : M (s + 1) - M s = -(binTreeLevelProfile h s 1 / (2 * m)) := by
        calc M (s + 1) - M s = (2 * m * (M (s + 1) - M s)) / (2 * m) := by field_simp [h2m_ne]
          _ = -binTreeLevelProfile h s 1 / (2 * m) := by rw [hmul]
          _ = -(binTreeLevelProfile h s 1 / (2 * m)) := by ring
      linarith
    dsimp only [M]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    rcases Nat.eq_or_lt_of_le hh with rfl | hh2
    · simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul,
        binTreeLevelProfile, binTreeLevelStep, one_ne_zero, ↓reduceIte, lt_self_iff_false]
      have h1 : (2 : ℝ) ^ (1 + 1) - 2 = m := rfl
      rw [h1]; field_simp [h2m_ne]; ring
    · have hterm : ∀ d ∈ Finset.Icc 1 h,
          2 * m * ((2 : ℝ) ^ (d - 1) * binTreeLevelProfile h (s + 1) d -
            (2 : ℝ) ^ (d - 1) * binTreeLevelProfile h s d) =
            (2 : ℝ) ^ (d - 1) *
              (if d < h then
                -(3 * binTreeLevelProfile h s d -
                  (if d = 1 then 0 else binTreeLevelProfile h s (d - 1)) -
                  2 * binTreeLevelProfile h s (d + 1))
              else -(binTreeLevelProfile h s h - binTreeLevelProfile h s (h - 1))) := by
        intro d hd
        simp only [Finset.mem_Icc] at hd
        have hd_ne0 : d ≠ 0 := by omega
        simp only [binTreeLevelProfile, binTreeLevelStep, hd_ne0, ↓reduceIte]
        have hm_eq : (2 : ℝ) ^ (h + 1) - 2 = m := rfl
        rw [hm_eq]
        by_cases hdh : d < h
        · simp only [hdh, ↓reduceIte]; field_simp [h2m_ne]; ring
        · have hdeq : d = h := by omega
          simp only [↓reduceIte, hdeq, lt_self_iff_false, show h ≠ 1 by omega]
          field_simp [h2m_ne]; ring
      exact (Finset.sum_congr rfl hterm).trans
        (binTree_telescoping_sum (binTreeLevelProfile h s) hh2)
  have hrate_nn : 0 ≤ 1 - (m ^ 2)⁻¹ := by
    have : (m ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith); linarith
  induction t with
  | zero => rw [pow_zero, mul_one]; exact hM0.ge
  | succ t ih =>
    have h1_le_M : (m / 2) * binTreeLevelProfile h t 1 ≤ M t := by
      rw [← hsum_pow, Finset.sum_mul]
      refine Finset.sum_le_sum fun d hd ↦ ?_
      simp only [Finset.mem_Icc] at hd
      have hle : binTreeLevelProfile h t 1 ≤ binTreeLevelProfile h t d := by
        obtain ⟨_, hmono⟩ := binTreeLevelProfile_mono hh t
        obtain ⟨r, rfl⟩ : ∃ r, d = 1 + r := ⟨d - 1, by omega⟩
        induction r with
        | zero => simp
        | succ r ihr =>
          have h1 := ihr (by omega)
          have h2 := hmono (1 + r) (by omega) (by omega)
          rw [show 1 + (r + 1) = (1 + r) + 1 by omega]
          exact h1.trans h2
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    have hstep_ge : (1 - (m ^ 2)⁻¹) * M t ≤ M (t + 1) := by
      rw [hM_step t]
      have hl1_le : binTreeLevelProfile h t 1 ≤ (2 / m) * M t := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]; linarith
      have hdiv_le : binTreeLevelProfile h t 1 / (2 * m) ≤ (m ^ 2)⁻¹ * M t := by
        rw [div_le_iff₀ (by positivity)]
        calc binTreeLevelProfile h t 1
            ≤ (2 / m) * M t := hl1_le
          _ = (m ^ 2)⁻¹ * M t * (2 * m) := by field_simp [hm_pos.ne']
      linarith
    calc (Real.sqrt m / 2) * (1 - (m ^ 2)⁻¹) ^ (t + 1)
        = (1 - (m ^ 2)⁻¹) * ((Real.sqrt m / 2) * (1 - (m ^ 2)⁻¹) ^ t) := by ring
      _ ≤ (1 - (m ^ 2)⁻¹) * M t := mul_le_mul_of_nonneg_left ih hrate_nn
      _ ≤ M (t + 1) := hstep_ge

private lemma binTree_mixing_lower_of_pow_le {m c ε : ℝ} (hm : 2 ≤ m) (hc : 0 < c) (hε : 0 < ε)
    (t : ℕ) (hpow : c * (1 - (m ^ 2)⁻¹) ^ t ≤ ε) :
    (m ^ 2 - 1) * Real.log (c * ε⁻¹) ≤ (t : ℝ) := by
  by_cases hlog : Real.log (c * ε⁻¹) ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by nlinarith) hlog).trans (Nat.cast_nonneg t)
  · push Not at hlog
    set x : ℝ := (m ^ 2)⁻¹
    have hx0 : 0 < x := by positivity
    have hx1 : x < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
    have h1mx : 0 < 1 - x := sub_pos.mpr hx1
    have hlog_lb : -(x / (1 - x)) ≤ Real.log (1 - x) := by
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mx)
      rw [Real.log_inv] at hinv
      have hsub : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [h1mx.ne']; ring
      rw [hsub] at hinv; linarith
    have hlog_le := Real.log_le_log (mul_pos hc (pow_pos h1mx t)) hpow
    rw [Real.log_mul hc.ne' (pow_pos h1mx t).ne', Real.log_pow] at hlog_le
    have hlog_ce : Real.log (c * ε⁻¹) = Real.log c - Real.log ε := by
      rw [Real.log_mul hc.ne' (inv_ne_zero hε.ne'), Real.log_inv]; ring
    have hineq : Real.log (c * ε⁻¹) ≤ (t : ℝ) * (x / (1 - x)) := by
      have h2 := mul_le_mul_of_nonneg_left (show -Real.log (1 - x) ≤ x / (1 - x) by linarith)
        (Nat.cast_nonneg t)
      linarith
    have hm_ne : m ≠ 0 := by linarith
    have hratio : (1 - x) / x = m ^ 2 - 1 := by dsimp only [x]; field_simp [hm_ne]
    calc (m ^ 2 - 1) * Real.log (c * ε⁻¹)
        = ((1 - x) / x) * Real.log (c * ε⁻¹) := by rw [hratio]
      _ ≤ ((1 - x) / x) * ((t : ℝ) * (x / (1 - x))) :=
          mul_le_mul_of_nonneg_left hineq (div_nonneg h1mx.le hx0.le)
      _ = (t : ℝ) := by field_simp [hx0.ne', h1mx.ne']

private lemma binTree_l21_ceil_mem {h : ℕ} [DecidableRel (binTree h).Adj] (hh : 1 ≤ h)
    {ε : ℝ} (hε : 0 < ε) :
    let _ : Nontrivial (BinTreeVertex h) := binTree_nontrivial hh
    let hE := edgeFinset_nonempty_of_connected (binTree_connected h)
    let T : ℕ := ⌈4 * gammaParam (binTree h) *
      Real.log (Real.sqrt (Fintype.card (BinTreeVertex h) : ℝ) * ε⁻¹)⌉₊
    ∀ v₀ : BinTreeVertex h → ℝ, l2Norm v₀ = 1 →
      avgExpect (binTree h) hE (fun ω ↦ l1Norm (avgWalk (binTree h) v₀ T ω - vecMean v₀)) ≤ ε := by
  intro _ hE T v₀ hv₀
  set g : ℝ := gammaParam (binTree h)
  set N : ℝ := (Fintype.card (BinTreeVertex h) : ℝ)
  have hg_pos : 0 < g := gammaParam_pos (binTree_connected h)
  have hrate1 : 1 - (2 * g)⁻¹ ≤ 1 := by linarith [show 0 < (2 * g)⁻¹ by positivity]
  have hrate0 : 0 ≤ 1 - (2 * g)⁻¹ := by
    linarith [inv_le_one_of_one_le₀ (one_le_two_mul_gammaParam (binTree_connected h))]
  have h1 : 1 - (2 * g)⁻¹ ≤ Real.exp (-(2 * g)⁻¹) := by linarith [Real.add_one_le_exp (-(2 * g)⁻¹)]
  have hexp : (1 - (2 * g)⁻¹) ^ ((T : ℝ) / 2) ≤ Real.exp (-(T : ℝ) / (4 * g)) :=
    (Real.rpow_le_rpow hrate0 h1 (by positivity)).trans_eq (by
      rw [← Real.exp_mul]; congr 1; field_simp [hg_pos.ne']; ring)
  have hT_ge : 4 * g * Real.log (Real.sqrt N * ε⁻¹) ≤ (T : ℝ) := Nat.le_ceil _
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have harg : -(T : ℝ) / (4 * g) ≤ Real.log (ε / Real.sqrt N) := by
    rw [div_le_iff₀ (by positivity)]
    have hlog_inv : Real.log (Real.sqrt N * ε⁻¹) = -Real.log (ε / Real.sqrt N) := by
      rw [← Real.log_inv]; congr 1; field_simp [hε.ne', hsqrt_pos.ne']
    rw [hlog_inv] at hT_ge; nlinarith
  have hexp_le : Real.exp (-(T : ℝ) / (4 * g)) * Real.sqrt N ≤ ε := by
    calc Real.exp (-(T : ℝ) / (4 * g)) * Real.sqrt N
        ≤ Real.exp (Real.log (ε / Real.sqrt N)) * Real.sqrt N := by gcongr
      _ = ε := by rw [Real.exp_log (div_pos hε hsqrt_pos)]; field_simp [hsqrt_pos.ne']
  have hw_le : l2Norm (v₀ - vecMean v₀) ≤ 1 := by rw [← hv₀]; exact l2Norm_sub_vecMean_le v₀
  have hw_nn : 0 ≤ l2Norm (v₀ - vecMean v₀) := l2Norm_nonneg _
  calc avgExpect (binTree h) hE (fun ω ↦ l1Norm (avgWalk (binTree h) v₀ T ω - vecMean v₀))
      ≤ (1 - (2 * g)⁻¹) ^ ((T : ℝ) / 2) * Real.sqrt N * l2Norm (v₀ - vecMean v₀) :=
        l21_convergence_upper (binTree_connected h) hE v₀ T
    _ ≤ (Real.exp (-(T : ℝ) / (4 * g)) * Real.sqrt N) * 1 := by gcongr
    _ ≤ ε := by linarith

/-- Example `eg: binary tree, t12` / Table 3: for all heights `h ≥ 1` (`n = 2^{h+1} - 1 ≥ 3`) and
`ε > 0`,
`(((n - 1)² - 1) / 2) log(((n - 1) / 4) ε⁻²) ≤ t_{ε, 2 → 1}(B_n) ≤ ⌈2 n (n - 1) log(n ε⁻²)⌉₊`. -/
theorem binTree_L21_mixing {h : ℕ} [DecidableRel (binTree h).Adj] (hh : 1 ≤ h)
    {ε : ℝ} (hε : 0 < ε) :
    let _ : Nontrivial (BinTreeVertex h) := binTree_nontrivial hh
    let hE := edgeFinset_nonempty_of_connected (binTree_connected h)
    let n : ℝ := (Fintype.card (BinTreeVertex h) : ℝ)
    (((n - 1) ^ 2 - 1) / 2) * Real.log (((n - 1) / 4) * ε⁻¹ ^ 2) ≤
        (mixingTimeL21 (binTree h) hE ε : ℝ) ∧
      mixingTimeL21 (binTree h) hE ε ≤
        ⌈2 * n * (n - 1) * Real.log (n * ε⁻¹ ^ 2)⌉₊ := by
  intro _ hE n
  set m : ℝ := (2 ^ (h + 1) - 2 : ℝ)
  have hm_ge2 : (2 : ℝ) ≤ m := two_le_two_pow_succ_sub_two hh
  have hm_pos : 0 < m := by linarith
  have hn_eq_m1 : n = m + 1 := by
    dsimp only [n, m]
    rw [card_binTreeVertex, Nat.cast_sub (two_le_two_pow_succ h |>.trans' (by norm_num)),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; ring
  have hnm1 : n - 1 = m := by linarith
  have hn_pos : 0 < n := by linarith
  have hlog_sq : ∀ {a : ℝ}, 0 < a →
      Real.log (a * ε⁻¹) = (1 / 2 : ℝ) * Real.log (a ^ 2 * ε⁻¹ ^ 2) := by
    intro a ha
    rw [show a * ε⁻¹ = Real.sqrt (a ^ 2 * ε⁻¹ ^ 2) by
      rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le, Real.sqrt_sq (inv_nonneg.mpr hε.le)],
      Real.log_sqrt (by positivity)]; ring
  have hupper : mixingTimeL21 (binTree h) hE ε ≤ ⌈2 * n * (n - 1) * Real.log (n * ε⁻¹ ^ 2)⌉₊ := by
    have hu := (mixingTimeL21_bounds (binTree_connected h) hE hε).2
    have hlam_lo := inv_card_lt_algebraicConnectivity_binTree hh
    have hlam_pos : 0 < (binTree h).algebraicConnectivity :=
      (SimpleGraph.algebraicConnectivity_pos_iff_connected (binTree h)).mpr (binTree_connected h)
    have hgam_le : gammaParam (binTree h) ≤ n * (n - 1) := by
      rw [gammaParam_def, show ((binTree h).edgeFinset.card : ℝ) = n - 1 by
        rw [card_edgeFinset_binTree, Nat.cast_sub (two_le_two_pow_succ h)]; push_cast; linarith,
        div_le_iff₀ hlam_pos]
      rw [div_lt_iff₀ hn_pos] at hlam_lo; nlinarith
    have hlog := hlog_sq (Real.sqrt_pos.mpr hn_pos); rw [Real.sq_sqrt hn_pos.le] at hlog
    by_cases hlog_nn : Real.log (n * ε⁻¹ ^ 2) ≤ 0
    · have hlog_le0 : 4 * gammaParam (binTree h) * Real.log (Real.sqrt n * ε⁻¹) ≤ 0 := by
        rw [hlog]; nlinarith [(gammaParam_pos (binTree_connected h)).le]
      rw [Nat.ceil_eq_zero.mpr hlog_le0] at hu; exact hu.trans (Nat.zero_le _)
    · push Not at hlog_nn; refine hu.trans (Nat.ceil_mono ?_); rw [hlog]; nlinarith
  have hv0_props :
      (∑ v : BinTreeVertex h, binTreeAntiVec h v = 0) ∧ l2Norm (binTreeAntiVec h) = 1 := by
    refine ⟨sum_binTree_antisym (binTreeAntiVec h)
      (fun _ _ ↦ by simp [binTreeAntiVec, binTreeMk]) (fun k _ i hi ↦ ?_), ?_⟩
    · simp only [binTreeAntiVec, binTreeMk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, hi, show ¬ (2 ^ k + i < 2 ^ k) by omega]; ring
    · rw [l2Norm_def, l2NormSq_def, sum_binTreeVertex, Finset.sum_range_succ']
      have hroot :
          ∑ i ∈ Finset.range (2 ^ 0), binTreeEval (fun v ↦ binTreeAntiVec h v ^ 2) 0 i = 0 := by
        simp [binTreeEval_of_lt (Nat.zero_le h) zero_lt_one, binTreeAntiVec, binTreeMk]
      have hlev : ∀ k ∈ Finset.range h,
          (∑ i ∈ Finset.range (2 ^ (k + 1)),
            binTreeEval (fun v ↦ binTreeAntiVec h v ^ 2) (k + 1) i) = (2 : ℝ) ^ (k + 1) * m⁻¹ := by
        intro k hk; have hk' := Finset.mem_range.mp hk
        have ht : ∀ i ∈ Finset.range (2 ^ (k + 1)),
            binTreeEval (fun v ↦ binTreeAntiVec h v ^ 2) (k + 1) i = m⁻¹ := by
          intro i hi; rw [binTreeEval_of_lt (by omega) (Finset.mem_range.mp hi)]
          simp only [binTreeAntiVec, binTreeMk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceIte, Nat.add_sub_cancel]
          split_ifs
          · rw [one_div, inv_pow, Real.sq_sqrt hm_pos.le]
          · rw [neg_sq, one_div, inv_pow, Real.sq_sqrt hm_pos.le]
        rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat]
      rw [hroot, add_zero, Finset.sum_congr rfl hlev, ← Finset.sum_mul, sum_two_pow_succ_real,
        mul_inv_cancel₀ hm_pos.ne', Real.sqrt_one]
  have hmem : ∀ v₀ : BinTreeVertex h → ℝ, l2Norm v₀ = 1 →
      avgExpect (binTree h) hE (fun ω ↦ l1Norm
        (avgWalk (binTree h) v₀ (mixingTimeL21 (binTree h) hE ε) ω - vecMean v₀)) ≤ ε := by
    have hceil : ∀ v₀ : BinTreeVertex h → ℝ, l2Norm v₀ = 1 →
        avgExpect (binTree h) hE (fun ω ↦ l1Norm
          (avgWalk (binTree h) v₀ ⌈4 * gammaParam (binTree h) *
            Real.log (Real.sqrt (Fintype.card (BinTreeVertex h) : ℝ) * ε⁻¹)⌉₊ ω -
            vecMean v₀)) ≤ ε := binTree_l21_ceil_mem hh hε
    have hne : {t : ℕ | ∀ v₀ : BinTreeVertex h → ℝ, l2Norm v₀ = 1 →
        avgExpect (binTree h) hE (fun ω ↦ l1Norm
          (avgWalk (binTree h) v₀ t ω - vecMean v₀)) ≤ ε}.Nonempty := ⟨_, hceil⟩
    rw [mixingTimeL21_def]; exact Nat.sInf_mem hne
  set t₀ : ℕ := mixingTimeL21 (binTree h) hE ε
  have hmean0 : vecMean (binTreeAntiVec h) = 0 := by funext k; simp [vecMean_apply, hv0_props.1]
  have hjensen := l1Norm_expect_le_expect_l1Norm (binTree h) hE (binTreeAntiVec h) t₀
  rw [show (fun v : BinTreeVertex h ↦
      avgExpect (binTree h) hE (fun ω ↦ avgWalk (binTree h) (binTreeAntiVec h) t₀ ω v)) =
      (avgMatrix (binTree h) ^ t₀) *ᵥ binTreeAntiVec h by
    funext v; exact expect_avgWalk_eq_pow_mulVec (binTree h) hE (binTreeAntiVec h) t₀ v] at hjensen
  have hprof_nn : ∀ d, 1 ≤ d → d ≤ h → 0 ≤ binTreeLevelProfile h t₀ d := by
    intro d hd1 hdh; obtain ⟨h1_nn, hmono⟩ := binTreeLevelProfile_mono hh t₀
    induction d, hd1 using Nat.le_induction with
    | base => exact h1_nn
    | succ d hd1 ih => exact (ih (by omega)).trans (hmono d hd1 (by omega))
  have hl1_et : 2 * (∑ d ∈ Finset.Icc 1 h, (2 : ℝ) ^ (d - 1) * binTreeLevelProfile h t₀ d) =
      l1Norm ((avgMatrix (binTree h) ^ t₀) *ᵥ binTreeAntiVec h) := by
    rw [l1Norm_def, sum_binTreeVertex, Finset.sum_range_succ']
    have hroot : ∑ i ∈ Finset.range (2 ^ 0),
        binTreeEval (fun v ↦ |((avgMatrix (binTree h) ^ t₀) *ᵥ binTreeAntiVec h) v|) 0 i = 0 := by
      simp [binTreeEval_of_lt (Nat.zero_le h) zero_lt_one, binTreeMk,
        binTree_avgMatrix_pow_mulVec hh t₀]
    rw [hroot, add_zero, sum_Icc_one_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk; rw [show k + 1 - 1 = k by omega]
    have ht : ∀ i ∈ Finset.range (2 ^ (k + 1)),
        binTreeEval (fun v ↦ |((avgMatrix (binTree h) ^ t₀) *ᵥ binTreeAntiVec h) v|) (k + 1) i =
        binTreeLevelProfile h t₀ (k + 1) := by
      intro i hi; rw [binTreeEval_of_lt (by omega) (Finset.mem_range.mp hi)]
      simp only [binTree_avgMatrix_pow_mulVec hh t₀, binTreeMk, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte, Nat.add_sub_cancel]
      split_ifs <;> simp [abs_of_nonneg (hprof_nn (k + 1) (by omega) (by omega))]
    rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, pow_succ]; ring
  have hmass_le : (Real.sqrt m / 2) * (1 - (m ^ 2)⁻¹) ^ t₀ ≤ ε := by
    have h1 := binTree_leftMass_lower_bound hh t₀
    have hnn : 0 ≤ ∑ d ∈ Finset.Icc 1 h, (2 : ℝ) ^ (d - 1) * binTreeLevelProfile h t₀ d :=
      (mul_nonneg (by positivity) (pow_nonneg (by
        linarith [inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ m ^ 2 by nlinarith)]) t₀)).trans h1
    have h3 := hmem (binTreeAntiVec h) hv0_props.2
    rw [hmean0] at h3; simp only [sub_zero] at h3
    exact h1.trans ((show ∑ d ∈ Finset.Icc 1 h, (2 : ℝ) ^ (d - 1) * binTreeLevelProfile h t₀ d ≤
      l1Norm ((avgMatrix (binTree h) ^ t₀) *ᵥ binTreeAntiVec h) by linarith [hl1_et]).trans
      (hjensen.trans h3))
  have hlb := binTree_mixing_lower_of_pow_le hm_ge2 (by positivity) hε t₀ hmass_le
  have hlog_eq := hlog_sq (show 0 < Real.sqrt m / 2 by positivity)
  rw [show (Real.sqrt m / 2) ^ 2 = m / 4 by rw [div_pow, Real.sq_sqrt hm_pos.le]; norm_num]
    at hlog_eq
  rw [hlog_eq, ← hnm1] at hlb
  refine ⟨by linarith [show (((n - 1) ^ 2 - 1) / 2) * Real.log (((n - 1) / 4) * ε⁻¹ ^ 2) =
    ((n - 1) ^ 2 - 1) * ((1 / 2 : ℝ) * Real.log (((n - 1) / 4) * ε⁻¹ ^ 2)) by ring], hupper⟩
end
end Papers.arxiv_2205_04535
