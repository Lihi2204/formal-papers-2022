module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerry Lacmou Zeutouo, Vianney Kengne
   Tchendji, Jean Frederic Myoupo, "Four-splitting based coarse-grained multicomputer parallel
   algorithm for the optimal binary search tree problem", arXiv:2207.06083,
   https://arxiv.org/abs/2207.06083, DOI: https://doi.org/10.1080/17445760.2022.2102168.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06083.OBST
public import Papers.arxiv_2207_06083.Partition
import Mathlib.Tactic.Linarith

/-!
# Four-splitting CGM parallel algorithm (Algorithm 3) and functional correctness

Formalizes Algorithm 3 of Zeutouo, Kengne Tchendji, and Myoupo (`arXiv:2207.06083`, Section 4.4,
`main.tex:406–418`) and proves its end-to-end functional correctness:

* Each diagonal `d = 0, …, totalDiagonals p k - 1` evaluates all blocks `b ∈ blocksOnDiag p k d`
  using Knuth's window update (`Cslib.Algorithms.Lean.OptimalBST.Window.knuth`).
* Every block at fragmentation level `l < k` is evaluated via the four-splitting schedule
  `LL → LU → RL → RU` (`main.tex:363–370, 410–415`), while level-`k` blocks are evaluated whole.
* Whenever the interval weight `w` satisfies the quadrangle inequality and interval monotonicity
  (in particular, for `obstWeight pW qW` with nonnegative probabilities `pW, qW`), Algorithm 3
  computes the exact optimal DP table `(optCost w i j, optRoot w i j)` for all `0 ≤ i ≤ j ≤ n`
  and returns an optimal binary search tree (`isOptimal_fourSplittingCGM`).

## Main definitions

* `Papers.«arxiv-2207.06083».evalRect`: diagonal-ordered Knuth evaluation of a rectangular
  subblock `[r0, r1) × [c0, c1)`.
* `Papers.«arxiv-2207.06083».evalBlock`: four-splitting evaluation of a partition block
  (`LL → LU → RL → RU` when `level < k`, whole block when `level = k`).
* `Papers.«arxiv-2207.06083».evalDiag`: evaluation of all blocks on diagonal `d`.
* `Papers.«arxiv-2207.06083».fourSplittingCGMTable`,
  `Papers.«arxiv-2207.06083».fourSplittingCGM`: Algorithm 3's final DP table and optimal BST.

## Main results

* `Papers.«arxiv-2207.06083».agrees_fourSplittingCGMTable`: every upper-triangular cell `(i, j)`
  of `fourSplittingCGMTable` equals `⟨optCost w i j, optRoot w i j⟩`.
* `Papers.«arxiv-2207.06083».fourSplittingCGM_eq_opt`: Algorithm 3 returns
  `⟨optCost w 0 n, optTree w 0 n⟩`.
* `Papers.«arxiv-2207.06083».isOptimal_fourSplittingCGM`: optimality of Algorithm 3 for any
  nonnegative OBST access and failure weights.
-/

public section

namespace Papers.arxiv_2207_06083

open Finset
open Cslib.Algorithms.Lean.OptimalBST

section Algorithm3

variable {β : Type*} [AddCommMonoid β] [LinearOrder β]

/-- Predicate that table `T` holds `(optCost w a b, optRoot w a b)` on all diagonal entries
`a = b` and on every strict interval `(a, b)` (`a < b ≤ n`) satisfying `S a b`. -/
def AgreesOn (w : ℕ → ℕ → β) (n : ℕ) (S : ℕ → ℕ → Prop) (T : Table β) : Prop :=
  ∀ a b, a ≤ b → b ≤ n → (a = b ∨ S a b) → T a b = ⟨optCost w a b, optRoot w a b⟩

/-- Predicate that a cell set `S` is downward-closed under strict subintervals inside `[0, n]`. -/
def DownwardClosed (n : ℕ) (S : ℕ → ℕ → Prop) : Prop :=
  ∀ i i' j' j, i ≤ i' → i' < j' → j' ≤ j → j ≤ n → S i j → S i' j'

/-- Diagonal-ordered Knuth evaluation of all upper-triangular cells `(i, j)` (`i < j ≤ n`) in
rectangle `[r0, r1) × [c0, c1)`. -/
def evalRect (w : ℕ → ℕ → β) (n r0 r1 c0 c1 : ℕ) (T : Table β) : Table β :=
  (List.range n).foldl (fun U d0 ↦
    let d := d0 + 1
    ((List.range (n + 1 - d)).filter fun i ↦
      r0 ≤ i ∧ i < r1 ∧ c0 ≤ i + d ∧ i + d < c1).foldl
      (fun V i ↦
        setCell d V i (cell w V i (i + d)
          (Window.knuth.lo V i (i + d)) (Window.knuth.hi V i (i + d)))) U) T

/-- Four-splitting evaluation of a single block `b` (`main.tex:363–370, 410–415`):
when `b.level < k`, evaluates `LL`, then `LU`, then `RL`, then `RU`; when `b.level = k`,
evaluates the entire block as one subblock. -/
def evalBlock (w : ℕ → ℕ → β) (n p k : ℕ) (b : PartBlock) (T : Table β) : Table β :=
  if b.level = k then
    evalRect w n (b.rowStart n p) (b.rowEnd n p) (b.colStart n p) (b.colEnd n p) T
  else
    let r0 := b.rowStart n p
    let r1 := b.rowEnd n p
    let c0 := b.colStart n p
    let c1 := b.colEnd n p
    let rMid := gridPt n p (b.level + 1) (2 * b.row + 1)
    let cMid := gridPt n p (b.level + 1) (2 * b.col + 1)
    let T₁ := evalRect w n rMid r1 c0 cMid T     -- Step 1: LL
    let T₂ := evalRect w n r0 rMid c0 cMid T₁    -- Step 2: LU
    let T₃ := evalRect w n rMid r1 cMid c1 T₂    -- Step 3: RL
    evalRect w n r0 rMid cMid c1 T₃              -- Step 4: RU

/-- Evaluation of all blocks belonging to diagonal `d` (`main.tex:409–416`). -/
def evalDiag (w : ℕ → ℕ → β) (n p k d : ℕ) (T : Table β) : Table β :=
  (blocksOnDiag p k d).foldl (fun U b ↦ evalBlock w n p k b U) T

/-- Dynamic-programming table produced by Algorithm 3 (`main.tex:406–418`) after iterating over all
`totalDiagonals p k` diagonals starting from the zero-initialized table. -/
def fourSplittingCGMTable (w : ℕ → ℕ → β) (n p k : ℕ) : Table β :=
  (List.range (totalDiagonals p k)).foldl (fun U d ↦ evalDiag w n p k d U) (fun _ _ ↦ ⟨0, 0⟩)

/-- **Algorithm 3 (`alg:obst_cgm_algorithm_4s_technique`, `main.tex:406–418`)**: CGM four-splitting
parallel OBST solver returning the optimal cost and reconstructed binary search tree. -/
def fourSplittingCGM (w : ℕ → ℕ → β) (n p k : ℕ) : Solution β :=
  let T := fourSplittingCGMTable w n p k
  ⟨(T 0 n).cost, buildTree (fun i j ↦ (T i j).root) n 0 n⟩

/-! ### Local Knuth cell correctness and `evalRect` invariant -/

section Correctness

variable [IsOrderedCancelAddMonoid β]

private theorem cell_eq_opt_local {w : ℕ → ℕ → β} (hqi : QuadrangleIneq w)
    (hmono : MonotoneOnIntervals w) {T : Table β} {i j : ℕ} (hij : i < j)
    (hsub : ∀ a b, i ≤ a → a ≤ b → b ≤ j → b - a < j - i →
      T a b = ⟨optCost w a b, optRoot w a b⟩) :
    cell w T i j (Window.knuth.lo T i j) (Window.knuth.hi T i j) =
      ⟨optCost w i j, optRoot w i j⟩ := by
  have hwin : i < Window.knuth.lo T i j ∧ Window.knuth.lo T i j ≤ optRoot w i j ∧
      optRoot w i j ≤ Window.knuth.hi T i j ∧ Window.knuth.hi T i j ≤ j := by
    by_cases h1 : i + 1 < j
    · have hmon := optRoot_mono hqi hmono h1
      have hm1 := mem_Ioc.1 (optRoot_mem w (show i < j - 1 by omega))
      have hm2 := mem_Ioc.1 (optRoot_mem w (show i + 1 < j by omega))
      simp only [Window.knuth, h1, ↓reduceIte]
      rw [hsub i (j - 1) le_rfl (by omega) (by omega) (by omega),
        hsub (i + 1) j (by omega) (by omega) le_rfl (by omega)]
      exact ⟨hm1.1, hmon.1, hmon.2, hm2.2⟩
    · have hopt := mem_Ioc.1 (optRoot_mem w hij)
      simp only [Window.knuth, h1, ↓reduceIte]
      omega
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hwin
  have hscan := scanInv_scan (T.candidate i j) (h₂.trans h₃)
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := hscan
  have hc (k : ℕ) (hk₁ : i < k) (hk₂ : k ≤ j) :
      T.candidate i j k = splitCost w i j k := by
    rw [Table.candidate, splitCost,
      hsub i (k - 1) le_rfl (by omega) (by omega) (by omega),
      hsub k j (by omega) hk₂ le_rfl (by omega)]
  have hopt := mem_Ioc.1 (optRoot_mem w hij)
  set e := scan (T.candidate i j) (Window.knuth.lo T i j) (Window.knuth.hi T i j)
  have her : e.root ∈ Ioc i j := mem_Ioc.2 ⟨h₁.trans_le e₁, e₂.trans h₄⟩
  have hecost : e.cost = splitCost w i j e.root :=
    e₃.trans (hc _ (h₁.trans_le e₁) (e₂.trans h₄))
  have hmin : ∀ k ∈ Ioc i j, splitCost w i j e.root ≤ splitCost w i j k := fun k hk ↦
    calc splitCost w i j e.root = e.cost := hecost.symm
      _ ≤ T.candidate i j (optRoot w i j) := e₄ _ h₂ h₃
      _ = splitCost w i j (optRoot w i j) := hc _ hopt.1 hopt.2
      _ ≤ splitCost w i j k := splitCost_optRoot_le w hk
  have heq : e.root = optRoot w i j := le_antisymm (le_optRoot w her hmin)
    (not_lt.1 fun hlt ↦ (hc _ hopt.1 hopt.2 ▸ hecost ▸ e₅ _ hlt h₃).not_ge
      (splitCost_optRoot_le w her))
  unfold cell
  dsimp only
  ext
  · rw [optCost_eq_optRoot w hij, ← heq, hecost]
  · exact heq

private theorem agreesOn_foldl_span {w : ℕ → ℕ → β} (hqi : QuadrangleIneq w)
    (hmono : MonotoneOnIntervals w) {n d : ℕ} (hd : 1 ≤ d)
    {S : ℕ → ℕ → Prop} (hS : DownwardClosed n S) :
    ∀ (l : List ℕ) (U : Table β),
      (∀ i ∈ l, i + d ≤ n ∧
        ∀ a b, i ≤ a → a < b → b ≤ i + d → b - a < d → S a b) →
      AgreesOn w n S U →
      AgreesOn w n (fun a b ↦ S a b ∨ (a ∈ l ∧ b = a + d))
        (l.foldl (fun V i ↦
          setCell d V i (cell w V i (i + d)
            (Window.knuth.lo V i (i + d)) (Window.knuth.hi V i (i + d)))) U)
  | [], U, _, hU => fun a b hab hbn h ↦
      hU a b hab hbn (h.elim Or.inl fun h' ↦ Or.inr (h'.elim id fun ⟨hm, _⟩ ↦ nomatch hm))
  | x :: l, U, hl, hU => by
    have hx := hl x (List.mem_cons_self ..)
    have hcell : cell w U x (x + d) (Window.knuth.lo U x (x + d)) (Window.knuth.hi U x (x + d)) =
        ⟨optCost w x (x + d), optRoot w x (x + d)⟩ := by
      refine cell_eq_opt_local hqi hmono (by omega) fun a b h1 h2 h3 h4 ↦ ?_
      rcases h2.eq_or_lt with rfl | hlt
      · exact hU a a le_rfl (by omega) (Or.inl rfl)
      · exact hU a b hlt.le (by omega) (Or.inr (hx.2 a b h1 hlt h3 (by omega)))
    have hS' : DownwardClosed n (fun a b ↦ S a b ∨ (a = x ∧ b = x + d)) := by
      intro i i' j' j h1 h2 h3 h4 hs
      rcases hs with hs | ⟨rfl, rfl⟩
      · exact Or.inl (hS i i' j' j h1 h2 h3 h4 hs)
      · by_cases heq : j' - i' < d
        · exact Or.inl (hx.2 i' j' h1 h2 h3 heq)
        · exact Or.inr ⟨by omega, by omega⟩
    have hU' : AgreesOn w n (fun a b ↦ S a b ∨ (a = x ∧ b = x + d))
        (setCell d U x (cell w U x (x + d)
          (Window.knuth.lo U x (x + d)) (Window.knuth.hi U x (x + d)))) := by
      intro a b hab hbn h
      unfold setCell
      split_ifs with hax
      · obtain ⟨rfl, rfl⟩ := hax
        exact hcell
      · rcases h with rfl | (hs | ⟨rfl, rfl⟩)
        · exact hU a a le_rfl hbn (Or.inl rfl)
        · exact hU a b hab hbn (Or.inr hs)
        · exact absurd ⟨rfl, rfl⟩ hax
    have hrec := agreesOn_foldl_span hqi hmono hd hS' l
      (setCell d U x (cell w U x (x + d)
        (Window.knuth.lo U x (x + d)) (Window.knuth.hi U x (x + d))))
      (fun i hi ↦ ⟨(hl i (List.mem_cons_of_mem x hi)).1, fun a b h1 h2 h3 h4 ↦
        Or.inl ((hl i (List.mem_cons_of_mem x hi)).2 a b h1 h2 h3 h4)⟩)
      hU'
    intro a b hab hbn h
    refine hrec a b hab hbn ?_
    rcases h with rfl | (hs | ⟨hm, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Or.inl hs))
    · rcases List.mem_cons.1 hm with rfl | hml
      · exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr ⟨hml, rfl⟩)

private theorem agreesOn_evalRect {w : ℕ → ℕ → β} (hqi : QuadrangleIneq w)
    (hmono : MonotoneOnIntervals w) {n r0 r1 c0 c1 : ℕ}
    {S : ℕ → ℕ → Prop} (hS : DownwardClosed n S)
    (hSR : DownwardClosed n (fun a b ↦ S a b ∨ (r0 ≤ a ∧ a < r1 ∧ c0 ≤ b ∧ b < c1)))
    {T : Table β} (hT : AgreesOn w n S T) :
    AgreesOn w n (fun a b ↦ S a b ∨ (r0 ≤ a ∧ a < r1 ∧ c0 ≤ b ∧ b < c1))
      (evalRect w n r0 r1 c0 c1 T) := by
  let R : ℕ → ℕ → Prop := fun a b ↦ r0 ≤ a ∧ a < r1 ∧ c0 ≤ b ∧ b < c1
  let step : Table β → ℕ → Table β := fun U d0 ↦
    let d := d0 + 1
    ((List.range (n + 1 - d)).filter fun i ↦
      r0 ≤ i ∧ i < r1 ∧ c0 ≤ i + d ∧ i + d < c1).foldl
      (fun V i ↦
        setCell d V i (cell w V i (i + d)
          (Window.knuth.lo V i (i + d)) (Window.knuth.hi V i (i + d)))) U
  have hinv : ∀ m ≤ n,
      AgreesOn w n (fun a b ↦ S a b ∨ (R a b ∧ b - a ≤ m))
        ((List.range m).foldl step T) := by
    intro m hm
    induction m with
    | zero =>
      intro a b hab hbn h
      rcases h with rfl | (hs | ⟨_, hle⟩)
      · exact hT a a le_rfl hbn (Or.inl rfl)
      · exact hT a b hab hbn (Or.inr hs)
      · exact hT a b hab hbn (Or.inl (by omega))
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (Nat.le_of_succ_le hm)
      have hSm : DownwardClosed n (fun a b ↦ S a b ∨ (R a b ∧ b - a ≤ m)) := by
        intro i i' j' j h1 h2 h3 h4 hs
        rcases hs with hs | ⟨hR, hle⟩
        · exact Or.inl (hS i i' j' j h1 h2 h3 h4 hs)
        · rcases hSR i i' j' j h1 h2 h3 h4 (Or.inr hR) with hs' | hR'
          · exact Or.inl hs'
          · exact Or.inr ⟨hR', by omega⟩
      have hstep := agreesOn_foldl_span hqi hmono (d := m + 1) (Nat.succ_pos m) hSm
        ((List.range (n + 1 - (m + 1))).filter fun i ↦
          r0 ≤ i ∧ i < r1 ∧ c0 ≤ i + (m + 1) ∧ i + (m + 1) < c1)
        ((List.range m).foldl step T)
        (fun i hi ↦ by
          rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
          refine ⟨by omega, fun a b h1 h2 h3 h4 ↦ ?_⟩
          rcases hSR i a b (i + (m + 1)) h1 h2 h3 (by omega) (Or.inr hi.2) with hs | hR'
          · exact Or.inl hs
          · exact Or.inr ⟨hR', by omega⟩)
        hprev
      intro a b hab hbn h
      refine hstep a b hab hbn ?_
      rcases h with rfl | (hs | ⟨hR, hle⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl hs))
      · by_cases hlt : b - a ≤ m
        · exact Or.inr (Or.inl (Or.inr ⟨hR, hlt⟩))
        · have heq : b = a + (m + 1) := by omega
          refine Or.inr (Or.inr ⟨?_, heq⟩)
          rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
          exact ⟨by omega, by simpa only [← heq] using hR⟩
  have hfinal := hinv n le_rfl
  intro a b hab hbn h
  refine hfinal a b hab hbn ?_
  rcases h with rfl | (hs | hR)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hs)
  · exact Or.inr (Or.inr ⟨hR, by omega⟩)

private theorem agreesOn_evalBlock {w : ℕ → ℕ → β} (hqi : QuadrangleIneq w)
    (hmono : MonotoneOnIntervals w) {n p k : ℕ} (hp : 1 ≤ p)
    {b : PartBlock} (hb : b.IsValid p k) {S : ℕ → ℕ → Prop} (hS : DownwardClosed n S)
    (hprev : ∀ a c, a < c → c ≤ n → (ownerBlock n p k a c).diag p k < b.diag p k → S a c)
    {T : Table β} (hT : AgreesOn w n S T) :
    AgreesOn w n (fun a c ↦ S a c ∨ b.ContainsCell n p a c) (evalBlock w n p k b T) := by
  have hdc_step : ∀ (Q : ℕ → ℕ → Prop),
      (∀ a c, Q a c → b.ContainsCell n p a c) →
      (∀ i i' j' j, i ≤ i' → i' < j' → j' ≤ j → j ≤ n → Q i j →
        b.ContainsCell n p i' j' → Q i' j') →
      DownwardClosed n (fun a c ↦ S a c ∨ Q a c) := by
    intro Q hQb hQdc i i' j' j h1 h2 h3 h4 hs
    rcases hs with hs | hQ
    · exact Or.inl (hS i i' j' j h1 h2 h3 h4 hs)
    · have hbi : ownerBlock n p k i j = b :=
        ownerBlock_eq_of_containsCell n hp hb (h1.trans (h2.le.trans h3)) h4 (hQb i j hQ)
      have hdep := ownerBlock_diag_le_of_subinterval n (k := k) hp h1 h2.le h3 h4
      by_cases heq : ownerBlock n p k i' j' = b
      · have hbc' : b.ContainsCell n p i' j' :=
          heq ▸ ownerBlock_containsCell n hp h2.le (h3.trans h4)
        exact Or.inr (hQdc i i' j' j h1 h2 h3 h4 hQ hbc')
      · exact Or.inl (hprev i' j' h2 (h3.trans h4) (hbi ▸ hdep.2 (hbi.symm ▸ heq)))
  unfold evalBlock
  by_cases hlk : b.level = k
  · simp only [hlk, ↓reduceIte]
    have hSR : DownwardClosed n (fun a c ↦ S a c ∨
        (b.rowStart n p ≤ a ∧ a < b.rowEnd n p ∧ b.colStart n p ≤ c ∧ c < b.colEnd n p)) := by
      have h0 := hdc_step (b.ContainsCell n p) (fun _ _ h ↦ h) (fun _ _ _ _ _ _ _ _ _ h ↦ h)
      simpa only [PartBlock.containsCell_iff] using h0
    have hres := agreesOn_evalRect hqi hmono hS hSR hT
    simpa only [← PartBlock.containsCell_iff] using hres
  · simp only [hlk, ↓reduceIte]
    set r0 := b.rowStart n p
    set r1 := b.rowEnd n p
    set c0 := b.colStart n p
    set c1 := b.colEnd n p
    set rMid := gridPt n p (b.level + 1) (2 * b.row + 1)
    set cMid := gridPt n p (b.level + 1) (2 * b.col + 1)
    have hr0_le : r0 ≤ rMid := b.rowStart_le_mid n p
    have hrMid_le : rMid ≤ r1 := b.mid_le_rowEnd n p
    have hc0_le : c0 ≤ cMid := b.colStart_le_mid n p
    have hcMid_le : cMid ≤ c1 := b.mid_le_colEnd n p
    -- Step 1: LL
    let S₁ : ℕ → ℕ → Prop := fun a c ↦ S a c ∨ (rMid ≤ a ∧ a < r1 ∧ c0 ≤ c ∧ c < cMid)
    have hDC₁ : DownwardClosed n S₁ := hdc_step _
      (fun a c h ↦ PartBlock.containsCell_iff.2 ⟨hr0_le.trans h.1, h.2.1,
        h.2.2.1, lt_of_lt_of_le h.2.2.2 hcMid_le⟩)
      fun _ _ _ _ h1 _ h3 _ hQ hbc ↦ by
        obtain ⟨_, hr1', hc0', _⟩ := PartBlock.containsCell_iff.1 hbc
        exact ⟨hQ.1.trans h1, hr1', hc0', lt_of_le_of_lt h3 hQ.2.2.2⟩
    have hT₁ : AgreesOn w n S₁ (evalRect w n rMid r1 c0 cMid T) :=
      agreesOn_evalRect hqi hmono hS hDC₁ hT
    -- Step 2: LU (S₁ ∪ LU = S ∪ {r0 ≤ a < r1, c0 ≤ c < cMid})
    let S₂ : ℕ → ℕ → Prop := fun a c ↦ S₁ a c ∨ (r0 ≤ a ∧ a < rMid ∧ c0 ≤ c ∧ c < cMid)
    have hDC₂ : DownwardClosed n S₂ := by
      have heq : ∀ a c, S₂ a c ↔ S a c ∨ (r0 ≤ a ∧ a < r1 ∧ c0 ≤ c ∧ c < cMid) := fun a c ↦ by
        simp only [S₂, S₁]
        constructor
        · rintro ((hs | hll) | hlu)
          · exact Or.inl hs
          · exact Or.inr ⟨hr0_le.trans hll.1, hll.2.1, hll.2.2.1, hll.2.2.2⟩
          · exact Or.inr ⟨hlu.1, lt_of_lt_of_le hlu.2.1 hrMid_le, hlu.2.2.1, hlu.2.2.2⟩
        · rintro (hs | hbox)
          · exact Or.inl (Or.inl hs)
          · by_cases hm : a < rMid
            · exact Or.inr ⟨hbox.1, hm, hbox.2.2.1, hbox.2.2.2⟩
            · exact Or.inl (Or.inr ⟨by omega, hbox.2.1, hbox.2.2.1, hbox.2.2.2⟩)
      have hdc := hdc_step (fun a c ↦ r0 ≤ a ∧ a < r1 ∧ c0 ≤ c ∧ c < cMid)
        (fun a c h ↦ PartBlock.containsCell_iff.2 ⟨h.1, h.2.1, h.2.2.1,
          lt_of_lt_of_le h.2.2.2 hcMid_le⟩)
        (fun _ _ _ _ _ _ h3 _ hQ hbc ↦ by
          obtain ⟨hr0', hr1', hc0', _⟩ := PartBlock.containsCell_iff.1 hbc
          exact ⟨hr0', hr1', hc0', lt_of_le_of_lt h3 hQ.2.2.2⟩)
      intro i i' j' j h1 h2 h3 h4 hs
      exact (heq i' j').2 (hdc i i' j' j h1 h2 h3 h4 ((heq i j).1 hs))
    have hT₂ : AgreesOn w n S₂ (evalRect w n r0 rMid c0 cMid (evalRect w n rMid r1 c0 cMid T)) :=
      agreesOn_evalRect hqi hmono hDC₁ hDC₂ hT₁
    -- Step 3: RL (S₂ ∪ RL = S ∪ ({c < cMid} ∪ {rMid ≤ a}))
    let S₃ : ℕ → ℕ → Prop := fun a c ↦ S₂ a c ∨ (rMid ≤ a ∧ a < r1 ∧ cMid ≤ c ∧ c < c1)
    have hDC₃ : DownwardClosed n S₃ := by
      have heq : ∀ a c, S₃ a c ↔ S a c ∨
          (b.ContainsCell n p a c ∧ (c < cMid ∨ rMid ≤ a)) := fun a c ↦ by
        simp only [S₃, S₂, S₁, PartBlock.containsCell_iff]
        constructor
        · rintro (((hs | hll) | hlu) | hrl)
          · exact Or.inl hs
          · exact Or.inr ⟨⟨hr0_le.trans hll.1, hll.2.1, hll.2.2.1,
              lt_of_lt_of_le hll.2.2.2 hcMid_le⟩, Or.inl hll.2.2.2⟩
          · exact Or.inr ⟨⟨hlu.1, lt_of_lt_of_le hlu.2.1 hrMid_le, hlu.2.2.1,
              lt_of_lt_of_le hlu.2.2.2 hcMid_le⟩, Or.inl hlu.2.2.2⟩
          · exact Or.inr ⟨⟨hr0_le.trans hrl.1, hrl.2.1, hc0_le.trans hrl.2.2.1, hrl.2.2.2⟩,
              Or.inr hrl.1⟩
        · rintro (hs | ⟨hbc, hdisj⟩)
          · exact Or.inl (Or.inl (Or.inl hs))
          · by_cases hcm : c < cMid
            · by_cases hrm : a < rMid
              · exact Or.inl (Or.inr ⟨hbc.1, hrm, hbc.2.2.1, hcm⟩)
              · exact Or.inl (Or.inl (Or.inr ⟨by omega, hbc.2.1, hbc.2.2.1, hcm⟩))
            · exact Or.inr ⟨hdisj.resolve_left hcm, hbc.2.1, by omega, hbc.2.2.2⟩
      have hdc := hdc_step (fun a c ↦ b.ContainsCell n p a c ∧ (c < cMid ∨ rMid ≤ a))
        (fun _ _ h ↦ h.1)
        (fun _ _ _ _ h1 _ h3 _ hQ hbc ↦ ⟨hbc, hQ.2.elim
          (fun hcm ↦ Or.inl (lt_of_le_of_lt h3 hcm))
          (fun hrm ↦ Or.inr (hrm.trans h1))⟩)
      intro i i' j' j h1 h2 h3 h4 hs
      exact (heq i' j').2 (hdc i i' j' j h1 h2 h3 h4 ((heq i j).1 hs))
    have hT₃ : AgreesOn w n S₃
        (evalRect w n rMid r1 cMid c1
          (evalRect w n r0 rMid c0 cMid (evalRect w n rMid r1 c0 cMid T))) :=
      agreesOn_evalRect hqi hmono hDC₂ hDC₃ hT₂
    -- Step 4: RU (S₃ ∪ RU = S ∪ b)
    let S₄ : ℕ → ℕ → Prop := fun a c ↦ S₃ a c ∨ (r0 ≤ a ∧ a < rMid ∧ cMid ≤ c ∧ c < c1)
    have hS₄_eq : ∀ a c, S₄ a c ↔ S a c ∨ b.ContainsCell n p a c := fun a c ↦ by
      simp only [S₄, S₃, S₂, S₁, PartBlock.containsCell_iff]
      constructor
      · rintro ((((hs | hll) | hlu) | hrl) | hru)
        · exact Or.inl hs
        · exact Or.inr ⟨hr0_le.trans hll.1, hll.2.1, hll.2.2.1, lt_of_lt_of_le hll.2.2.2 hcMid_le⟩
        · exact Or.inr ⟨hlu.1, lt_of_lt_of_le hlu.2.1 hrMid_le, hlu.2.2.1,
            lt_of_lt_of_le hlu.2.2.2 hcMid_le⟩
        · exact Or.inr ⟨hr0_le.trans hrl.1, hrl.2.1, hc0_le.trans hrl.2.2.1, hrl.2.2.2⟩
        · exact Or.inr ⟨hru.1, lt_of_lt_of_le hru.2.1 hrMid_le, hc0_le.trans hru.2.2.1, hru.2.2.2⟩
      · rintro (hs | hbc)
        · exact Or.inl (Or.inl (Or.inl (Or.inl hs)))
        · by_cases hrm : a < rMid
          · by_cases hcm : c < cMid
            · exact Or.inl (Or.inl (Or.inr ⟨hbc.1, hrm, hbc.2.2.1, hcm⟩))
            · exact Or.inr ⟨hbc.1, hrm, by omega, hbc.2.2.2⟩
          · by_cases hcm : c < cMid
            · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨by omega, hbc.2.1, hbc.2.2.1, hcm⟩)))
            · exact Or.inl (Or.inr ⟨by omega, hbc.2.1, by omega, hbc.2.2.2⟩)
    have hDC₄ : DownwardClosed n S₄ := by
      have hdc := hdc_step (b.ContainsCell n p) (fun _ _ h ↦ h) (fun _ _ _ _ _ _ _ _ _ h ↦ h)
      intro i i' j' j h1 h2 h3 h4 hs
      exact (hS₄_eq i' j').2 (hdc i i' j' j h1 h2 h3 h4 ((hS₄_eq i j).1 hs))
    have hT₄ := agreesOn_evalRect hqi hmono hDC₃ hDC₄ hT₃
    intro a c hac hcn h
    exact hT₄ a c hac hcn (h.elim Or.inl fun h' ↦ Or.inr ((hS₄_eq a c).2 h'))

private theorem agreesOn_evalDiag_aux {w : ℕ → ℕ → β} (hqi : QuadrangleIneq w)
    (hmono : MonotoneOnIntervals w) {n p k d : ℕ} (hp : 1 ≤ p) :
    ∀ (l : List PartBlock) (S : ℕ → ℕ → Prop),
      (∀ b ∈ l, b.IsValid p k ∧ b.diag p k = d) →
      DownwardClosed n S →
      (∀ a c, a < c → c ≤ n → (ownerBlock n p k a c).diag p k < d → S a c) →
      ∀ (T : Table β), AgreesOn w n S T →
        AgreesOn w n (fun a c ↦ S a c ∨ ∃ b ∈ l, b.ContainsCell n p a c)
          (l.foldl (fun U b ↦ evalBlock w n p k b U) T)
  | [], S, _, _, _, T, hT => fun a c hac hcn h ↦
      hT a c hac hcn (h.elim Or.inl fun h' ↦ h'.elim Or.inr fun ⟨_, hm, _⟩ ↦ nomatch hm)
  | b :: l, S, hl, hS, hprev, T, hT => by
    have hb := hl b (List.mem_cons_self ..)
    have hTb := agreesOn_evalBlock hqi hmono hp hb.1 hS (by simpa only [hb.2] using hprev) hT
    have hSb : DownwardClosed n (fun a c ↦ S a c ∨ b.ContainsCell n p a c) := by
      intro i i' j' j h1 h2 h3 h4 hs
      rcases hs with hs | hbc
      · exact Or.inl (hS i i' j' j h1 h2 h3 h4 hs)
      · have hbi := ownerBlock_eq_of_containsCell n hp hb.1 (h1.trans (h2.le.trans h3)) h4 hbc
        have hdep := ownerBlock_diag_le_of_subinterval n (k := k) hp h1 h2.le h3 h4
        by_cases heq : ownerBlock n p k i' j' = b
        · exact Or.inr (heq ▸ ownerBlock_containsCell n hp h2.le (h3.trans h4))
        · exact Or.inl (hprev i' j' h2 (h3.trans h4) (hb.2 ▸ hbi ▸ hdep.2 (hbi.symm ▸ heq)))
    have hrec := agreesOn_evalDiag_aux hqi hmono hp l (fun a c ↦ S a c ∨ b.ContainsCell n p a c)
      (fun b' hb' ↦ hl b' (List.mem_cons_of_mem b hb')) hSb
      (fun a c hac hcn hlt ↦ Or.inl (hprev a c hac hcn hlt)) _ hTb
    intro a c hac hcn h
    refine hrec a c hac hcn ?_
    rcases h with rfl | (hs | ⟨b', hb', hbc'⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Or.inl hs))
    · rcases List.mem_cons.1 hb' with rfl | hbl
      · exact Or.inr (Or.inl (Or.inr hbc'))
      · exact Or.inr (Or.inr ⟨b', hbl, hbc'⟩)

/-- **Table correctness of Algorithm 3 (`main.tex:406–418`)**: for any interval weight `w`
satisfying the quadrangle inequality and interval monotonicity, and any `n`, `p ≥ 1`, `k`, every
entry `(i, j)` (`0 ≤ i ≤ j ≤ n`) of `fourSplittingCGMTable w n p k` equals
`⟨optCost w i j, optRoot w i j⟩`. -/
theorem agrees_fourSplittingCGMTable {w : ℕ → ℕ → β} (hqi : QuadrangleIneq w)
    (hmono : MonotoneOnIntervals w) (n : ℕ) {p k : ℕ} (hp : 1 ≤ p) :
    ∀ a b, a ≤ b → b ≤ n →
      fourSplittingCGMTable w n p k a b = ⟨optCost w a b, optRoot w a b⟩ := by
  have hinv : ∀ m ≤ totalDiagonals p k,
      AgreesOn w n (fun a c ↦ (ownerBlock n p k a c).diag p k < m)
        ((List.range m).foldl (fun U d ↦ evalDiag w n p k d U) (fun _ _ ↦ ⟨0, 0⟩)) := by
    intro m hm
    induction m with
    | zero =>
      intro a b hab _ h
      rcases h with rfl | hlt
      · simp [optCost_of_le, optRoot_of_le]
      · omega
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih (Nat.le_of_succ_le hm)
      have hSm : DownwardClosed n (fun a c ↦ (ownerBlock n p k a c).diag p k < m) :=
        fun i i' j' j h1 h2 h3 h4 hlt ↦
          lt_of_le_of_lt (ownerBlock_diag_le_of_subinterval n hp h1 h2.le h3 h4).1 hlt
      have hdiag := agreesOn_evalDiag_aux hqi hmono hp (blocksOnDiag p k m)
        (fun a c ↦ (ownerBlock n p k a c).diag p k < m)
        (fun b hb ↦ (mem_blocksOnDiag_iff hp (by omega) b).1 hb)
        hSm (fun _ _ _ _ h ↦ h) _ hprev
      intro a b hab hbn h
      refine hdiag a b hab hbn ?_
      rcases h with rfl | hlt
      · exact Or.inl rfl
      · by_cases hlt' : (ownerBlock n p k a b).diag p k < m
        · exact Or.inr (Or.inl hlt')
        · have heq : (ownerBlock n p k a b).diag p k = m := by omega
          refine Or.inr (Or.inr ⟨ownerBlock n p k a b, ?_, ownerBlock_containsCell n hp hab hbn⟩)
          exact (mem_blocksOnDiag_iff hp (by omega) _).2
            ⟨ownerBlock_isValid n hp hab hbn, heq⟩
  intro a b hab hbn
  exact hinv (totalDiagonals p k) le_rfl a b hab hbn
    (Or.inr (PartBlock.diag_lt_totalDiagonals hp (ownerBlock_isValid n hp hab hbn)))

/-- **Output equality of Algorithm 3**: `fourSplittingCGM w n p k` returns the exact optimal cost
`optCost w 0 n` and optimal binary search tree `optTree w 0 n`. -/
theorem fourSplittingCGM_eq_opt {w : ℕ → ℕ → β} (hqi : QuadrangleIneq w)
    (hmono : MonotoneOnIntervals w) (n : ℕ) {p k : ℕ} (hp : 1 ≤ p) :
    fourSplittingCGM w n p k = ⟨optCost w 0 n, optTree w 0 n⟩ := by
  have hT := agrees_fourSplittingCGMTable hqi hmono n (k := k) hp
  have hR : ∀ a b, 0 ≤ a → a < b → b ≤ n →
      (fourSplittingCGMTable w n p k a b).root = optRoot w a b :=
    fun a b _ hab hbn ↦ congrArg Entry.root (hT a b hab.le hbn)
  unfold fourSplittingCGM
  dsimp only
  rw [hT 0 n (Nat.zero_le n) le_rfl, optTree, Nat.sub_zero,
    buildTree_congr hR fun a b ha hab hb ↦ hR a b ha hab hb ▸ optRoot_mem w hab]

/-- **Optimality of Algorithm 3 for OBST weights**: for any nonnegative access and failure weights
`pW, qW`, Algorithm 3 computes an optimal binary search tree on `n` keys. -/
theorem isOptimal_fourSplittingCGM {pW qW : ℕ → β} (hpW : ∀ i, 0 ≤ pW i) (hqW : ∀ g, 0 ≤ qW g)
    (n : ℕ) {p k : ℕ} (hp : 1 ≤ p) :
    (fourSplittingCGM (obstWeight pW qW) n p k).IsOptimal (obstWeight pW qW) n := by
  rw [fourSplittingCGM_eq_opt (quadrangleIneq_knuthWeight pW qW)
    (monotoneOnIntervals_knuthWeight hpW hqW) n hp]
  exact isOptimal_optTree (obstWeight pW qW) n

/-- Equation (2) recovery from Algorithm 3: adding `∑ g ∈ Icc 0 n, qW g` to Algorithm 3's cost
recovers `obstDP pW qW 0 n` (`Tree[0, n]`). -/
theorem fourSplittingCGM_obstDP_eq {pW qW : ℕ → β} (hpW : ∀ i, 0 ≤ pW i) (hqW : ∀ g, 0 ≤ qW g)
    (n : ℕ) {p k : ℕ} (hp : 1 ≤ p) :
    (fourSplittingCGM (obstWeight pW qW) n p k).cost + ∑ g ∈ Icc 0 n, qW g =
      obstDP pW qW 0 n := by
  rw [fourSplittingCGM_eq_opt (quadrangleIneq_knuthWeight pW qW)
    (monotoneOnIntervals_knuthWeight hpW hqW) n hp, obstDP_eq_optCost_add pW qW (Nat.zero_le n)]

end Correctness

end Algorithm3

end Papers.arxiv_2207_06083
