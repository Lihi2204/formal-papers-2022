module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziana Calamoneri, Angelo Monti, Fabrizio
   Petroni, "All Graphs with at most 8 nodes are 2-interval-PCGs", arXiv:2202.13844 (v4),
   https://arxiv.org/abs/2202.13844, DOI: https://doi.org/10.46298/fi.12237. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13844.Defs
public import Papers.arxiv_2202_13844.CaterpillarWitnesses
public import Papers.arxiv_2202_13844.CompleteBinaryWitnesses
import Papers.arxiv_2202_13844.IntegerWeights
import Papers.arxiv_2202_13844.FullBinaryTrees
import Mathlib.Tactic.Linarith

/-!
# Appendix Integer Linear Programming (ILP) Feasibility Model

This module formalizes the Appendix integer linear programming (ILP) feasibility model
(`13664-ARX.tex:376-498`) of `arXiv:2202.13844v4` under standard Lean axioms:

1. **Constraints (1)–(6) (`ILPSolution`, `ILPSolution.IsFeasible`, `ILPFeasible`)** and the
   exact equivalence `ilpFeasible_iff_exists_int_twoIntervalPCG` between ILP feasibility and
   integer 2-interval-PCG representations on a fixed tree `(T, hT)`.
2. **Section 3 bridge (`isMultiIntervalPCG_two_iff_exists_fullBinaryTree_ilpFeasible`)**: combining
   Lemma 1, Lemma 2, and the Appendix ILP
   characterization (`13664-ARX.tex:255-258`).
3. **Concrete ILP instantiations on all seven 8-node non-PCG graphs**
   (`ilpFeasible_completeBinaryTree8_nonPCGGraph`, `ilpFeasible_catProfile8_nonPCGGraph`,
   `g1CatILPSolution`, `g1CatILPSolution_isFeasible`).
4. **Appendix Equation (6) discrepancy (`13664-ARX.tex:488`)**: formalization of the literal
   transposed constraint `ILPSolution.IsFeasibleLiteralEq6`, proof that it forces `yPm = 0` and
   collapses 2-interval ILP feasibility to 1-interval PCGs (`isPCGOf_of_isFeasibleLiteralEq6`,
   `isPCG_of_ilpLiteralEq6`), and refutation on `g1CatILPSolution`
   (`not_isFeasibleLiteralEq6_g1CatILPSolution`).

## Main declarations

- `Papers.arxiv_2202_13844.intTreeDist`
- `Papers.arxiv_2202_13844.ILPSolution`,
  `Papers.arxiv_2202_13844.ILPSolution.IsFeasible`,
  `Papers.arxiv_2202_13844.ILPFeasible`
- `Papers.arxiv_2202_13844.ilpFeasible_iff_exists_int_twoIntervalPCG`,
  `Papers.arxiv_2202_13844.isMultiIntervalPCG_two_iff_exists_fullBinaryTree_ilpFeasible`
- `Papers.arxiv_2202_13844.ilpFeasible_completeBinaryTree8_nonPCGGraph`,
  `Papers.arxiv_2202_13844.ilpFeasible_catProfile8_nonPCGGraph`,
  `Papers.arxiv_2202_13844.g1CatILPSolution`,
  `Papers.arxiv_2202_13844.g1CatILPSolution_isFeasible`
- `Papers.arxiv_2202_13844.ILPSolution.IsFeasibleLiteralEq6`,
  `Papers.arxiv_2202_13844.ILPSolution.yPm_eq_zero_of_isFeasibleLiteralEq6`,
  `Papers.arxiv_2202_13844.isPCGOf_of_isFeasibleLiteralEq6`,
  `Papers.arxiv_2202_13844.isPCG_of_ilpLiteralEq6`,
  `Papers.arxiv_2202_13844.not_isFeasibleLiteralEq6_g1CatILPSolution`
-/

public section

namespace Papers.arxiv_2202_13844

open SimpleGraph

section AppendixILP

/-- Integer sum of edge weights $\sum_{a \in A(u, v)} w(a)$ along the unique path between `u` and
`v` in a tree `T` (`13664-ARX.tex:388, 432`). -/
noncomputable def intTreeDist {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    (w : Sym2 W → ℤ) (u v : W) : ℤ :=
  ((hT.uniquePath u v).edges.map w).sum

private lemma cast_sum_map_edges {W : Type*} {T : SimpleGraph W} (w : Sym2 W → ℤ)
    {u v : W} (p : T.Walk u v) :
    (((p.edges.map w).sum : ℤ) : ℝ) = walkWeight (fun e ↦ (w e : ℝ)) p := by
  induction p with
  | nil => simp
  | cons h p ih => simp [walkWeight_cons, ← ih]

@[simp]
lemma cast_intTreeDist {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    (w : Sym2 W → ℤ) (u v : W) :
    (intTreeDist hT w u v : ℝ) = treeDist hT (fun e ↦ (w e : ℝ)) u v := by
  rw [intTreeDist, treeDist_def, cast_sum_map_edges]

/-- Candidate assignment of integer and binary variables for the Appendix ILP feasibility model on a
graph `G` over `V` and a tree `T` over `W` (`13664-ARX.tex:381-493`). -/
structure ILPSolution (V : Type*) {W : Type*} (T : SimpleGraph W) where
  /-- Integer edge weights $w(a)$ for $a \in A$ (`13664-ARX.tex:384`). -/
  w : Sym2 W → ℤ
  /-- Lower endpoint $m_1$ of interval $I_1 = [m_1, M_1]$ (`13664-ARX.tex:385`). -/
  m₁ : ℤ
  /-- Upper endpoint $M_1$ of interval $I_1 = [m_1, M_1]$ (`13664-ARX.tex:385`). -/
  M₁ : ℤ
  /-- Lower endpoint $m_2$ of interval $I_2 = [m_2, M_2]$ (`13664-ARX.tex:385`). -/
  m₂ : ℤ
  /-- Upper endpoint $M_2$ of interval $I_2 = [m_2, M_2]$ (`13664-ARX.tex:385`). -/
  M₂ : ℤ
  /-- Binary assignment variables $x_{iu} \in \{0, 1\}$ (`13664-ARX.tex:391-396`). -/
  x : V → T.leafSet → ℤ
  /-- Binary indicator variables $y^{(1)}_{uv} \in \{0, 1\}$ (`13664-ARX.tex:406-411`). -/
  y₁ : T.leafSet → T.leafSet → ℤ
  /-- Binary indicator variables $y^{(2)}_{uv} \in \{0, 1\}$ (`13664-ARX.tex:414-419`). -/
  y₂ : T.leafSet → T.leafSet → ℤ
  /-- Binary indicator variables $y^{+}_{uv} \in \{0, 1\}$ (`13664-ARX.tex:451-456`). -/
  yPlus : T.leafSet → T.leafSet → ℤ
  /-- Binary indicator variables $y^{\pm}_{uv} \in \{0, 1\}$ (`13664-ARX.tex:459-464`). -/
  yPm : T.leafSet → T.leafSet → ℤ
  /-- Binary indicator variables $y^{-}_{uv} \in \{0, 1\}$ (`13664-ARX.tex:468-473`). -/
  yMinus : T.leafSet → T.leafSet → ℤ

/-- Feasibility of an `ILPSolution` under Constraints (1)–(6) of the Appendix
(`13664-ARX.tex:398-493`, using the gap condition $M_1 + 1 \le d \le m_2 - 1$ defined in
`13664-ARX.tex:462`). Following the paper's intended unordered-pair formulation without requiring
a fixed leaf ordering (so arbitrary bijections `σ` are admitted) and allowing singleton intervals as
in Figure 2 ($G_5$: $[14, 14]$) and Figure 3 ($G_6$: $[13, 13]$), the interval bounds read
$0 \le m_1 \le M_1 < m_2 \le M_2$ and Constraints (2)–(6) apply to all distinct pairs `i ≠ j`
and `u ≠ v`. -/
def ILPSolution.IsFeasible {V W : Type*} [Fintype V] [Finite W] {T : SimpleGraph W}
    (G : SimpleGraph V) (hT : T.IsTree) (S : ILPSolution V T) : Prop :=
  let _ : Fintype T.leafSet := Fintype.ofFinite T.leafSet
  (∀ e : Sym2 W, 0 ≤ S.w e) ∧
  (0 ≤ S.m₁ ∧ S.m₁ ≤ S.M₁ ∧ S.M₁ < S.m₂ ∧ S.m₂ ≤ S.M₂) ∧
  (∀ i : V, ∀ u : T.leafSet, S.x i u = 0 ∨ S.x i u = 1) ∧
  (∀ u v : T.leafSet, u ≠ v →
    (S.y₁ u v = 0 ∨ S.y₁ u v = 1) ∧
    (S.y₂ u v = 0 ∨ S.y₂ u v = 1) ∧
    (S.yPlus u v = 0 ∨ S.yPlus u v = 1) ∧
    (S.yPm u v = 0 ∨ S.yPm u v = 1) ∧
    (S.yMinus u v = 0 ∨ S.yMinus u v = 1)) ∧
  (∀ u : T.leafSet, ∑ i : V, S.x i u = 1) ∧
  (∀ i : V, ∑ u : T.leafSet, S.x i u = 1) ∧
  (∀ i j : V, i ≠ j → ∀ u v : T.leafSet, u ≠ v →
    (G.Adj i j → S.x i u + S.x j v - 1 ≤ S.y₁ u v + S.y₂ u v) ∧
    (¬ G.Adj i j → S.y₁ u v + S.y₂ u v ≤ 2 - S.x i u - S.x j v)) ∧
  (∀ u v : T.leafSet, u ≠ v → S.y₁ u v = 1 →
    intTreeDist hT S.w u.1 v.1 ≤ S.M₁ ∧ S.m₁ ≤ intTreeDist hT S.w u.1 v.1) ∧
  (∀ u v : T.leafSet, u ≠ v → S.y₂ u v = 1 →
    intTreeDist hT S.w u.1 v.1 ≤ S.M₂ ∧ S.m₂ ≤ intTreeDist hT S.w u.1 v.1) ∧
  (∀ u v : T.leafSet, u ≠ v →
    1 - S.y₁ u v - S.y₂ u v = S.yPlus u v + S.yPm u v + S.yMinus u v) ∧
  (∀ u v : T.leafSet, u ≠ v →
    (S.yPlus u v = 1 → S.M₂ + 1 ≤ intTreeDist hT S.w u.1 v.1) ∧
    (S.yPm u v = 1 →
      S.M₁ + 1 ≤ intTreeDist hT S.w u.1 v.1 ∧ intTreeDist hT S.w u.1 v.1 ≤ S.m₂ - 1) ∧
    (S.yMinus u v = 1 → intTreeDist hT S.w u.1 v.1 ≤ S.m₁ - 1))

/-- Existence of a feasible integer solution to the Appendix ILP system for graph `G` and tree
`(T, hT)` (`13664-ARX.tex:376-498`). -/
def ILPFeasible {V W : Type*} [Fintype V] [Finite W] {T : SimpleGraph W}
    (G : SimpleGraph V) (hT : T.IsTree) : Prop :=
  ∃ S : ILPSolution V T, S.IsFeasible G hT

private lemma pairwise_disjoint_two_intervals_ilp {a₁ b₁ a₂ b₂ : ℝ} (hlt : b₁ < a₂) :
    Pairwise (fun i j : Fin 2 ↦
      Disjoint (Set.Icc (![a₁, a₂] i) (![b₁, b₂] i))
        (Set.Icc (![a₁, a₂] j) (![b₁, b₂] j))) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · rw [Set.disjoint_iff]; rintro x ⟨⟨_, hx1⟩, ⟨hx2, _⟩⟩; simp at hx1 hx2; linarith
  · rw [Set.disjoint_iff]; rintro x ⟨⟨hx2, _⟩, ⟨_, hx1⟩⟩; simp at hx1 hx2; linarith
  · exact (hij rfl).elim

private lemma existsUnique_eq_one_of_binary_sum {α : Type*} [Fintype α] {f : α → ℤ}
    (hf : ∀ a : α, f a = 0 ∨ f a = 1) (hsum : ∑ a : α, f a = 1) :
    ∃! a : α, f a = 1 := by
  classical
  have hnonneg : ∀ a : α, 0 ≤ f a := fun a ↦ by rcases hf a with h | h <;> omega
  have hex : ∃ a : α, f a = 1 := by
    by_contra! hne
    have hzero : ∀ a : α, f a = 0 := fun a ↦ (hf a).resolve_right (hne a)
    have : ∑ a : α, f a = 0 := Finset.sum_eq_zero fun a _ ↦ hzero a
    omega
  rcases hex with ⟨a, ha⟩
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  by_contra hba
  have hsplit : f a + ∑ c ∈ Finset.univ.erase a, f c = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
  have hble : f b ≤ ∑ c ∈ Finset.univ.erase a, f c :=
    Finset.single_le_sum (fun c _ ↦ hnonneg c) (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)
  omega

/-- **Equivalence between the Appendix ILP Feasibility System and Integer 2-Interval-PCG
Representations (`13664-ARX.tex:265, 376-498`)**: the Appendix ILP system `ILPFeasible G hT` is
feasible if and only if `G` admits an integer-weighted 2-interval-PCG representation on `(T, hT)`
with integer intervals `[m₁, M₁]` and `[m₂, M₂]` satisfying `0 ≤ m₁ ≤ M₁ < m₂ ≤ M₂`. -/
theorem ilpFeasible_iff_exists_int_twoIntervalPCG
    {V W : Type*} [Fintype V] [Finite W] {T : SimpleGraph W}
    [Nontrivial W] (G : SimpleGraph V) (hT : T.IsTree) :
    ILPFeasible G hT ↔
      ∃ (w : Sym2 W → ℤ) (m₁ M₁ m₂ M₂ : ℤ) (σ : V ≃ T.leafSet),
        (∀ e : Sym2 W, 0 ≤ w e) ∧
        0 ≤ m₁ ∧ m₁ ≤ M₁ ∧ M₁ < m₂ ∧ m₂ ≤ M₂ ∧
        IsMultiIntervalPCGOf 2 G hT (fun e ↦ (w e : ℝ))
          ![(m₁ : ℝ), (m₂ : ℝ)] ![(M₁ : ℝ), (M₂ : ℝ)] σ := by
  let _ : Fintype T.leafSet := Fintype.ofFinite T.leafSet
  classical
  constructor
  · rintro ⟨S, hw, ⟨hm1, hM1, hm2, hM2⟩, hxbin, hybin, hcol, hrow, hadjC, hy1C, hy2C, hlink, hgap⟩
    have hRowU : ∀ i : V, ∃! u : T.leafSet, S.x i u = 1 :=
      fun i ↦ existsUnique_eq_one_of_binary_sum (hxbin i) (hrow i)
    have hColU : ∀ u : T.leafSet, ∃! i : V, S.x i u = 1 :=
      fun u ↦ existsUnique_eq_one_of_binary_sum (fun i ↦ hxbin i u) (hcol u)
    let σ : V ≃ T.leafSet :=
      { toFun := fun i ↦ (hRowU i).choose
        invFun := fun u ↦ (hColU u).choose
        left_inv := fun i ↦
          (hColU (hRowU i).choose).unique
            (hColU (hRowU i).choose).choose_spec.1 (hRowU i).choose_spec.1
        right_inv := fun u ↦
          (hRowU (hColU u).choose).unique
            (hRowU (hColU u).choose).choose_spec.1 (hColU u).choose_spec.1 }
    have hxσ : ∀ i : V, S.x i (σ i) = 1 := fun i ↦ (hRowU i).choose_spec.1
    refine ⟨S.w, S.m₁, S.M₁, S.m₂, S.M₂, σ, hw, hm1, hM1, hm2, hM2, ?_⟩
    rw [isMultiIntervalPCGOf_iff]
    refine ⟨inferInstance, fun e ↦ by exact_mod_cast hw e,
      fun k ↦ by fin_cases k <;> simp [hm1, hM1, hM2, le_trans hm1 (le_trans hM1 (le_of_lt hm2))],
      pairwise_disjoint_two_intervals_ilp (Int.cast_lt.mpr hm2), fun i j hij ↦ ?_⟩
    have huv : σ i ≠ σ j := σ.injective.ne hij
    obtain ⟨hy1b, hy2b, hyPb, hyPmb, hyMb⟩ := hybin (σ i) (σ j) huv
    have hC2 := hadjC i j hij (σ i) (σ j) huv
    have hC5 := hlink (σ i) (σ j) huv
    have hC6 := hgap (σ i) (σ j) huv
    rw [Fin.exists_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Set.mem_Icc, ← cast_intTreeDist, Int.cast_le]
    constructor
    · intro hadj
      have hsum1 : 1 ≤ S.y₁ (σ i) (σ j) + S.y₂ (σ i) (σ j) := by
        have := hC2.1 hadj; have := hxσ i; have := hxσ j; omega
      rcases hy1b with hy10 | hy11
      · have h4 := hy2C (σ i) (σ j) huv (by omega)
        exact Or.inr ⟨h4.2, h4.1⟩
      · have h3 := hy1C (σ i) (σ j) huv hy11
        exact Or.inl ⟨h3.2, h3.1⟩
    · intro hmem
      by_contra hnad
      have hsum0 : S.y₁ (σ i) (σ j) + S.y₂ (σ i) (σ j) ≤ 0 := by
        have := hC2.2 hnad; have := hxσ i; have := hxσ j; omega
      have hg1 : S.yPlus (σ i) (σ j) = 1 ∨ S.yPm (σ i) (σ j) = 1 ∨
          S.yMinus (σ i) (σ j) = 1 := by
        rcases hy1b with _ | _ <;> rcases hy2b with _ | _ <;>
          rcases hyPb with _ | _ <;> rcases hyPmb with _ | _ <;>
          rcases hyMb with _ | _ <;> omega
      rcases hmem with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩ <;>
        rcases hg1 with hP | hPm | hM
      · have := hC6.1 hP; omega
      · have := hC6.2.1 hPm; omega
      · have := hC6.2.2 hM; omega
      · have := hC6.1 hP; omega
      · have := hC6.2.1 hPm; omega
      · have := hC6.2.2 hM; omega
  · rintro ⟨w, m₁, M₁, m₂, M₂, σ, hw, hm1, hM1, hm2, hM2, hpcg⟩
    rw [isMultiIntervalPCGOf_iff] at hpcg
    rcases hpcg with ⟨_, _, _, _, hadj⟩
    let d : T.leafSet → T.leafSet → ℤ := fun u v ↦ intTreeDist hT w u.1 v.1
    let S : ILPSolution V T :=
      { w := w, m₁ := m₁, M₁ := M₁, m₂ := m₂, M₂ := M₂
        x := fun i u ↦ if σ i = u then 1 else 0
        y₁ := fun u v ↦ if m₁ ≤ d u v ∧ d u v ≤ M₁ then 1 else 0
        y₂ := fun u v ↦ if m₂ ≤ d u v ∧ d u v ≤ M₂ then 1 else 0
        yPlus := fun u v ↦ if M₂ + 1 ≤ d u v then 1 else 0
        yPm := fun u v ↦ if M₁ + 1 ≤ d u v ∧ d u v ≤ m₂ - 1 then 1 else 0
        yMinus := fun u v ↦ if d u v ≤ m₁ - 1 then 1 else 0 }
    refine ⟨S, hw, ⟨hm1, hM1, hm2, hM2⟩,
      fun i u ↦ by dsimp [S]; split_ifs <;> omega,
      fun u v _ ↦ by
        dsimp [S]
        refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega,
          by split_ifs <;> omega, by split_ifs <;> omega⟩,
      fun u ↦ ?_, fun i ↦ by dsimp [S]; simp, fun i j hij u v _ ↦ ?_,
      fun u v _ hy1 ↦ by
        dsimp [S, d] at hy1 ⊢
        split_ifs at hy1 with h <;> [exact ⟨h.2, h.1⟩; omega],
      fun u v _ hy2 ↦ by
        dsimp [S, d] at hy2 ⊢
        split_ifs at hy2 with h <;> [exact ⟨h.2, h.1⟩; omega],
      fun u v _ ↦ by dsimp [S]; split_ifs <;> omega,
      fun u v _ ↦ by
        dsimp [S, d]
        refine ⟨fun h ↦ by split_ifs at h <;> omega,
          fun h ↦ by split_ifs at h <;> omega,
          fun h ↦ by split_ifs at h <;> omega⟩⟩
    · dsimp [S]
      rw [Fintype.sum_eq_single (σ.symm u)]
      · simp
      · intro i hi
        simp [show σ i ≠ u from fun h ↦ hi (by rw [← h, σ.symm_apply_apply])]
    · have hadj' : G.Adj i j ↔
          (m₁ ≤ d (σ i) (σ j) ∧ d (σ i) (σ j) ≤ M₁) ∨
          (m₂ ≤ d (σ i) (σ j) ∧ d (σ i) (σ j) ≤ M₂) := by
        rw [hadj hij, Fin.exists_fin_two]
        simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Set.mem_Icc, ← cast_intTreeDist, Int.cast_le]
      constructor <;> intro hG <;> dsimp [S] <;> by_cases hiu : σ i = u <;>
        by_cases hjv : σ j = v
      · subst hiu; subst hjv; have := hadj'.mp hG; split_ifs <;> omega
      · split_ifs <;> omega
      · split_ifs <;> omega
      · split_ifs <;> omega
      · subst hiu; subst hjv; have := mt hadj'.mpr hG; split_ifs <;> omega
      · split_ifs <;> omega
      · split_ifs <;> omega
      · split_ifs <;> omega

private lemma lt_or_lt_of_disjoint_int_Icc {a₁ b₁ a₂ b₂ : ℤ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    (hdisj : Disjoint (Set.Icc (a₁ : ℝ) (b₁ : ℝ)) (Set.Icc (a₂ : ℝ) (b₂ : ℝ))) :
    b₁ < a₂ ∨ b₂ < a₁ := by
  by_contra! h
  have hmem : max (a₁ : ℝ) (a₂ : ℝ) ∈
      Set.Icc (a₁ : ℝ) (b₁ : ℝ) ∩ Set.Icc (a₂ : ℝ) (b₂ : ℝ) := by
    have h12 : (a₂ : ℝ) ≤ (b₁ : ℝ) := Int.cast_le.mpr h.1
    have h21 : (a₁ : ℝ) ≤ (b₂ : ℝ) := Int.cast_le.mpr h.2
    exact ⟨⟨le_max_left _ _, max_le (Int.cast_le.mpr h₁) h12⟩,
      ⟨le_max_right _ _, max_le h21 (Int.cast_le.mpr h₂)⟩⟩
  exact Set.disjoint_iff.mp hdisj hmem

private lemma ilpFeasible_of_isMultiIntervalPCGOf_two
    {V W : Type*} [Fintype V] [Finite W] {G : SimpleGraph V}
    {T : SimpleGraph W} {hT : T.IsTree}
    {w : Sym2 W → ℝ} {a b : Fin 2 → ℝ} {σ : V ≃ T.leafSet}
    (h : IsMultiIntervalPCGOf 2 G hT w a b σ) :
    ILPFeasible G hT := by
  rcases le_int_sameTree h with ⟨w_int, a_int, b_int, hw, hab, hint⟩
  rcases isMultiIntervalPCGOf_iff.mp hint with ⟨hnt, _, _, hdisj, hadj⟩
  have hlt := lt_or_lt_of_disjoint_int_Icc (hab 0).2 (hab 1).2 (hdisj (by decide : (0 : Fin 2) ≠ 1))
  rw [ilpFeasible_iff_exists_int_twoIntervalPCG]
  rcases hlt with h01 | h10
  · refine ⟨w_int, a_int 0, b_int 0, a_int 1, b_int 1, σ, hw, (hab 0).1, (hab 0).2, h01,
      (hab 1).2, ?_⟩
    have ha_eq : ![(a_int 0 : ℝ), (a_int 1 : ℝ)] = fun i ↦ (a_int i : ℝ) := by
      funext i; fin_cases i <;> rfl
    have hb_eq : ![(b_int 0 : ℝ), (b_int 1 : ℝ)] = fun i ↦ (b_int i : ℝ) := by
      funext i; fin_cases i <;> rfl
    simpa [ha_eq, hb_eq] using hint
  · refine ⟨w_int, a_int 1, b_int 1, a_int 0, b_int 0, σ, hw, (hab 1).1, (hab 1).2, h10,
      (hab 0).2, ?_⟩
    rw [isMultiIntervalPCGOf_iff]
    refine ⟨hnt, fun e ↦ by exact_mod_cast hw e, fun i ↦ by
        fin_cases i <;> simp [(hab 1).1, (hab 1).2, (hab 0).1, (hab 0).2],
      pairwise_disjoint_two_intervals_ilp (Int.cast_lt.mpr h10), fun u v huv ↦ ?_⟩
    rw [hadj huv, Fin.exists_fin_two, Fin.exists_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact or_comm

/-- **Section 3 Combined Characterization (`13664-ARX.tex:255-258`)**: a finite graph `G` is a
2-interval-PCG if and only if there exists a full binary tree `T` for which the Appendix ILP
system `ILPFeasible G hT` is feasible. -/
theorem isMultiIntervalPCG_two_iff_exists_fullBinaryTree_ilpFeasible
    {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsMultiIntervalPCG 2 G ↔
      ∃ (W : Type) (_ : Fintype W) (T : SimpleGraph W) (hT : T.IsTree),
        Nontrivial W ∧ IsFullBinaryTree T ∧ ILPFeasible G hT := by
  classical
  constructor
  · intro hG
    rcases le_full_binary G hG with ⟨W, hFW, T, hT, w, a, b, σ, hfull, hpcg⟩
    have hnt := (isMultiIntervalPCGOf_iff.mp hpcg).1
    exact ⟨W, hFW, T, hT, hnt, hfull, ilpFeasible_of_isMultiIntervalPCGOf_two hpcg⟩
  · rintro ⟨W, hFW, T, hT, hnt, _, hILP⟩
    rw [ilpFeasible_iff_exists_int_twoIntervalPCG] at hILP
    rcases hILP with ⟨w, m₁, M₁, m₂, M₂, σ, _, _, _, _, _, hpcg⟩
    exact isMultiIntervalPCG_iff.mpr ⟨W, hFW, T, hT, _, _, _, σ, hpcg⟩

/-- Concrete instantiation of Appendix ILP feasibility on `completeBinaryTree8` for every 8-node
non-PCG graph `nonPCGGraph i` (`i : Fin 7`). -/
theorem ilpFeasible_completeBinaryTree8_nonPCGGraph (i : Fin 7) :
    ILPFeasible (nonPCGGraph i) isTree_completeBinaryTree8 := by
  rcases exists_completeBinaryTree8_isMultiIntervalPCGOf_two i with ⟨w, a, b, σ, hpcg⟩
  exact ilpFeasible_of_isMultiIntervalPCGOf_two hpcg

/-- Concrete instantiation of Appendix ILP feasibility on `caterpillarGraph catProfile8` for every
8-node non-PCG graph `nonPCGGraph i` (`i : Fin 7`). -/
theorem ilpFeasible_catProfile8_nonPCGGraph (i : Fin 7) :
    ILPFeasible (nonPCGGraph i) (isTree_caterpillarGraph catProfile8 (by decide)) := by
  rcases exists_catProfile8_isMultiIntervalPCGOf_two i with ⟨w, a, b, σ, hpcg⟩
  exact ilpFeasible_of_isMultiIntervalPCGOf_two hpcg

end AppendixILP

/-! ### 2. Explicit `ILPSolution` Instantiation and Appendix Equation (6) Discrepancy -/

section AppendixEq6Errata

/-- Equivalence mapping `Fin 8` to the 8 leaves of `caterpillarGraph catProfile8`. -/
def cat8Equiv : Fin 8 ≃ (caterpillarGraph catProfile8).leafSet :=
  catProfile8LeafEquiv.trans (caterpillarLeafEquiv catProfile8 (by decide) (by decide) (by decide))

private lemma cat8Equiv_coe (i : Fin 8) :
    (cat8Equiv i).1 = .inr (catProfile8LeafEquiv i) := by
  dsimp [cat8Equiv]
  simp

private def g1CatEdgeWeight : Sym2 (Fin 6 ⊕ (Σ i : Fin 6, Fin (catProfile8 i))) → ℤ :=
  Sym2.lift ⟨fun u v ↦ (caterpillarEdgeWeightNat ([1, 1, 1, 1, 1].getD · 0)
    ((![2, 3, 1, 3, 1, 3, 1, 4] : Fin 8 → ℕ) ∘ catProfile8LeafEquiv.symm) u v : ℤ),
    fun u v ↦ by
      have hc : caterpillarEdgeWeightNat ([1, 1, 1, 1, 1].getD · 0)
          ((![2, 3, 1, 3, 1, 3, 1, 4] : Fin 8 → ℕ) ∘ catProfile8LeafEquiv.symm) u v =
          caterpillarEdgeWeightNat ([1, 1, 1, 1, 1].getD · 0)
          ((![2, 3, 1, 3, 1, 3, 1, 4] : Fin 8 → ℕ) ∘ catProfile8LeafEquiv.symm) v u := by
        rcases u with a | x <;> rcases v with b | y
        · exact congrArg ([1, 1, 1, 1, 1].getD · 0) (Nat.min_comm a.val b.val)
        · rfl
        · rfl
        · rfl
      exact congrArg Nat.cast hc⟩

private noncomputable def g1CatDist (u v : (caterpillarGraph catProfile8).leafSet) : ℤ :=
  intTreeDist (isTree_caterpillarGraph catProfile8 (by decide)) g1CatEdgeWeight u.1 v.1

/-- Explicit `ILPSolution` instance witnessing $G_1$ on `caterpillarGraph catProfile8` with
intervals $I_1 = [5, 7]$ and $I_2 = [9, 11]$ (Figure 3, `13664-ARX.tex:282-290, 381-493`). -/
noncomputable def g1CatILPSolution : ILPSolution (Fin 8) (caterpillarGraph catProfile8) where
  w := g1CatEdgeWeight
  m₁ := 5
  M₁ := 7
  m₂ := 9
  M₂ := 11
  x i u := if cat8Equiv i = u then 1 else 0
  y₁ u v := if 5 ≤ g1CatDist u v ∧ g1CatDist u v ≤ 7 then 1 else 0
  y₂ u v := if 9 ≤ g1CatDist u v ∧ g1CatDist u v ≤ 11 then 1 else 0
  yPlus u v := if 12 ≤ g1CatDist u v then 1 else 0
  yPm u v := if 8 ≤ g1CatDist u v ∧ g1CatDist u v ≤ 8 then 1 else 0
  yMinus u v := if g1CatDist u v ≤ 4 then 1 else 0

private lemma g1CatILPSolution_treeDist_eq (u v : Fin 8) (huv : u ≠ v) :
    g1CatDist (cat8Equiv u) (cat8Equiv v) =
      (caterpillarLeafDistNat ([1, 1, 1, 1, 1].getD · 0)
        ((![2, 3, 1, 3, 1, 3, 1, 4] : Fin 8 → ℕ) ∘ catProfile8LeafEquiv.symm)
        (catProfile8LeafEquiv u) (catProfile8LeafEquiv v) : ℤ) := by
  have hreal : (g1CatDist (cat8Equiv u) (cat8Equiv v) : ℝ) =
      ((caterpillarLeafDistNat ([1, 1, 1, 1, 1].getD · 0)
        ((![2, 3, 1, 3, 1, 3, 1, 4] : Fin 8 → ℕ) ∘ catProfile8LeafEquiv.symm)
        (catProfile8LeafEquiv u) (catProfile8LeafEquiv v) : ℕ) : ℝ) := by
    have hw_eq : (fun e ↦ (g1CatEdgeWeight e : ℝ)) =
        caterpillarWeight ([1, 1, 1, 1, 1].getD · 0)
          ((![2, 3, 1, 3, 1, 3, 1, 4] : Fin 8 → ℕ) ∘ catProfile8LeafEquiv.symm) := by
      funext e
      induction e using Sym2.ind
      dsimp [g1CatEdgeWeight]
      rw [caterpillarWeight_mk]
      exact Int.cast_natCast _
    rw [g1CatDist, cast_intTreeDist, hw_eq, cat8Equiv_coe u, cat8Equiv_coe v]
    exact treeDist_caterpillarGraph_inr (p := catProfile8) (by decide)
      ([1, 1, 1, 1, 1].getD · 0)
      ((![2, 3, 1, 3, 1, 3, 1, 4] : Fin 8 → ℕ) ∘ catProfile8LeafEquiv.symm)
      (catProfile8LeafEquiv.injective.ne huv)
  exact_mod_cast hreal

/-- `g1CatILPSolution` satisfies all repaired Appendix ILP constraints
(`ILPSolution.IsFeasible`) for $G_1$ on `caterpillarGraph catProfile8`. -/
theorem g1CatILPSolution_isFeasible :
    g1CatILPSolution.IsFeasible G1 (isTree_caterpillarGraph catProfile8 (by decide)) := by
  have hpcg := isMultiIntervalPCGOf_two_of_caterpillarGraph G1 catProfile8 (by decide) (by decide)
    (by decide) ([1, 1, 1, 1, 1].getD · 0)
    ((![2, 3, 1, 3, 1, 3, 1, 4] : Fin 8 → ℕ) ∘ catProfile8LeafEquiv.symm)
    5 7 9 11 (by decide) (by decide) (by decide) catProfile8LeafEquiv (by decide)
  have hadj := (isMultiIntervalPCGOf_iff.mp hpcg).2.2.2.2
  have hw_nonneg : ∀ e, 0 ≤ g1CatEdgeWeight e := by
    intro e; induction e using Sym2.ind; exact Nat.cast_nonneg _
  refine ⟨hw_nonneg, ⟨by decide, by decide, by decide, by decide⟩,
    fun i u ↦ by dsimp [g1CatILPSolution]; split_ifs <;> omega,
    fun u v _ ↦ by
      dsimp [g1CatILPSolution]
      exact ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega,
        by split_ifs <;> omega, by split_ifs <;> omega⟩,
    fun u ↦ ?_, fun i ↦ ?_, fun i j hij u v _ ↦ ?_,
    fun u v _ hy1 ↦ by
      dsimp [g1CatILPSolution, g1CatDist] at hy1 ⊢
      split_ifs at hy1 with h <;> [exact ⟨h.2, h.1⟩; omega],
    fun u v _ hy2 ↦ by
      dsimp [g1CatILPSolution, g1CatDist] at hy2 ⊢
      split_ifs at hy2 with h <;> [exact ⟨h.2, h.1⟩; omega],
    fun u v _ ↦ by dsimp [g1CatILPSolution]; split_ifs <;> omega,
    fun u v _ ↦ by
      dsimp [g1CatILPSolution, g1CatDist]
      exact ⟨fun h ↦ by split_ifs at h <;> omega,
        fun h ↦ by split_ifs at h <;> omega,
        fun h ↦ by split_ifs at h <;> omega⟩⟩
  · dsimp [g1CatILPSolution]
    rw [Fintype.sum_eq_single (cat8Equiv.symm u)]
    · exact ite_eq_left (cat8Equiv.apply_symm_apply u)
    · intro i hi
      exact ite_eq_right fun h ↦ hi (by rw [← h, cat8Equiv.symm_apply_apply])
  · let _ : Fintype (caterpillarGraph catProfile8).leafSet := Fintype.ofFinite _
    dsimp [g1CatILPSolution]
    rw [Fintype.sum_eq_single (cat8Equiv i), ite_eq_left rfl]
    intro u hu
    exact ite_eq_right hu.symm
  · have hadj' : G1.Adj i j ↔
        (5 ≤ g1CatDist (cat8Equiv i) (cat8Equiv j) ∧
          g1CatDist (cat8Equiv i) (cat8Equiv j) ≤ 7) ∨
        (9 ≤ g1CatDist (cat8Equiv i) (cat8Equiv j) ∧
          g1CatDist (cat8Equiv i) (cat8Equiv j) ≤ 11) := by
      rw [hadj hij, Fin.exists_fin_two, g1CatILPSolution_treeDist_eq i j hij]
      simp only [Equiv.trans_apply, caterpillarLeafEquiv_coe_apply,
        treeDist_caterpillarGraph_inr (p := catProfile8) (by decide) _ _
          (catProfile8LeafEquiv.injective.ne hij),
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_Icc]
      exact_mod_cast Iff.rfl
    constructor <;> intro hG <;> dsimp [g1CatILPSolution] <;>
      by_cases hiu : cat8Equiv i = u <;> by_cases hjv : cat8Equiv j = v
    · subst hiu; subst hjv; have := hadj'.mp hG; split_ifs <;> omega
    · split_ifs <;> omega
    · split_ifs <;> omega
    · split_ifs <;> omega
    · subst hiu; subst hjv; have := mt hadj'.mpr hG; split_ifs <;> omega
    · split_ifs <;> omega
    · split_ifs <;> omega
    · split_ifs <;> omega

/-- Literal Appendix ILP feasibility using the verbatim transposed Equation (6) indicator
constraint $y_{uv}^{\pm} = 1 \to M_2 + 1 \le d \le m_1 - 1$ printed in `13664-ARX.tex:488`. -/
def ILPSolution.IsFeasibleLiteralEq6 {V W : Type*} [Fintype V] [Finite W] {T : SimpleGraph W}
    (G : SimpleGraph V) (hT : T.IsTree) (S : ILPSolution V T) : Prop :=
  let _ : Fintype T.leafSet := Fintype.ofFinite T.leafSet
  (∀ e : Sym2 W, 0 ≤ S.w e) ∧
  (0 ≤ S.m₁ ∧ S.m₁ ≤ S.M₁ ∧ S.M₁ < S.m₂ ∧ S.m₂ ≤ S.M₂) ∧
  (∀ i : V, ∀ u : T.leafSet, S.x i u = 0 ∨ S.x i u = 1) ∧
  (∀ u v : T.leafSet, u ≠ v →
    (S.y₁ u v = 0 ∨ S.y₁ u v = 1) ∧
    (S.y₂ u v = 0 ∨ S.y₂ u v = 1) ∧
    (S.yPlus u v = 0 ∨ S.yPlus u v = 1) ∧
    (S.yPm u v = 0 ∨ S.yPm u v = 1) ∧
    (S.yMinus u v = 0 ∨ S.yMinus u v = 1)) ∧
  (∀ u : T.leafSet, ∑ i : V, S.x i u = 1) ∧
  (∀ i : V, ∑ u : T.leafSet, S.x i u = 1) ∧
  (∀ i j : V, i ≠ j → ∀ u v : T.leafSet, u ≠ v →
    (G.Adj i j → S.x i u + S.x j v - 1 ≤ S.y₁ u v + S.y₂ u v) ∧
    (¬ G.Adj i j → S.y₁ u v + S.y₂ u v ≤ 2 - S.x i u - S.x j v)) ∧
  (∀ u v : T.leafSet, u ≠ v → S.y₁ u v = 1 →
    intTreeDist hT S.w u.1 v.1 ≤ S.M₁ ∧ S.m₁ ≤ intTreeDist hT S.w u.1 v.1) ∧
  (∀ u v : T.leafSet, u ≠ v → S.y₂ u v = 1 →
    intTreeDist hT S.w u.1 v.1 ≤ S.M₂ ∧ S.m₂ ≤ intTreeDist hT S.w u.1 v.1) ∧
  (∀ u v : T.leafSet, u ≠ v →
    1 - S.y₁ u v - S.y₂ u v = S.yPlus u v + S.yPm u v + S.yMinus u v) ∧
  (∀ u v : T.leafSet, u ≠ v →
    (S.yPlus u v = 1 → S.M₂ + 1 ≤ intTreeDist hT S.w u.1 v.1) ∧
    (S.yPm u v = 1 →
      S.M₂ + 1 ≤ intTreeDist hT S.w u.1 v.1 ∧ intTreeDist hT S.w u.1 v.1 ≤ S.m₁ - 1) ∧
    (S.yMinus u v = 1 → intTreeDist hT S.w u.1 v.1 ≤ S.m₁ - 1))

/-- Under the literal transposed constraint of Equation (6) (`13664-ARX.tex:488`), the standing
interval ordering `m₁ ≤ M₁ < m₂ ≤ M₂` forces `S.yPm u v = 0` for every pair of distinct leaves
`u ≠ v`. -/
theorem ILPSolution.yPm_eq_zero_of_isFeasibleLiteralEq6
    {V W : Type*} [Fintype V] [Finite W] {T : SimpleGraph W}
    {G : SimpleGraph V} {hT : T.IsTree}
    {S : ILPSolution V T} (hS : S.IsFeasibleLiteralEq6 G hT)
    {u v : T.leafSet} (huv : u ≠ v) : S.yPm u v = 0 := by
  rcases hS with ⟨_, ⟨_, hM1, hm2, hM2⟩, _, hybin, _, _, _, _, _, _, hgap⟩
  rcases (hybin u v huv).2.2.2.1 with hy0 | hy1
  · exact hy0
  · have hbot := (hgap u v huv).2.1 hy1
    omega

/-- Any solution `S` satisfying the literal Equation (6) system (`13664-ARX.tex:488`) collapses to
a 1-interval PCG representation `IsPCGOf G hT _ S.m₁ S.M₂ σ` (eliminating any middle gap between
$I_1$ and $I_2$). -/
theorem isPCGOf_of_isFeasibleLiteralEq6
    {V W : Type*} [Fintype V] [Finite W] [Nontrivial W]
    {G : SimpleGraph V} {T : SimpleGraph W} {hT : T.IsTree}
    {S : ILPSolution V T} (hS : S.IsFeasibleLiteralEq6 G hT) :
    ∃ σ : V ≃ T.leafSet,
      IsPCGOf G hT (fun e ↦ (S.w e : ℝ)) (S.m₁ : ℝ) (S.M₂ : ℝ) σ := by
  let _ : Fintype T.leafSet := Fintype.ofFinite T.leafSet
  classical
  have hyPm0 : ∀ u v : T.leafSet, u ≠ v → S.yPm u v = 0 :=
    fun _ _ huv ↦ S.yPm_eq_zero_of_isFeasibleLiteralEq6 hS huv
  rcases hS with
    ⟨hw, ⟨hm1, hM1, hm2, hM2⟩, hxbin, hybin, hcol, hrow, hadjC, hy1C, hy2C, hlink, hgap⟩
  have hRowU : ∀ i : V, ∃! u : T.leafSet, S.x i u = 1 :=
    fun i ↦ existsUnique_eq_one_of_binary_sum (hxbin i) (hrow i)
  have hColU : ∀ u : T.leafSet, ∃! i : V, S.x i u = 1 :=
    fun u ↦ existsUnique_eq_one_of_binary_sum (fun i ↦ hxbin i u) (hcol u)
  let σ : V ≃ T.leafSet :=
    { toFun := fun i ↦ (hRowU i).choose
      invFun := fun u ↦ (hColU u).choose
      left_inv := fun i ↦
        (hColU (hRowU i).choose).unique
          (hColU (hRowU i).choose).choose_spec.1 (hRowU i).choose_spec.1
      right_inv := fun u ↦
        (hRowU (hColU u).choose).unique
          (hRowU (hColU u).choose).choose_spec.1 (hColU u).choose_spec.1 }
  have hxσ : ∀ i : V, S.x i (σ i) = 1 := fun i ↦ (hRowU i).choose_spec.1
  refine ⟨σ, ?_⟩
  rw [isPCGOf_iff]
  refine ⟨inferInstance, fun e ↦ by exact_mod_cast hw e,
    by exact_mod_cast hm1, by exact_mod_cast show S.m₁ ≤ S.M₂ by omega, fun i j hij ↦ ?_⟩
  have huv : σ i ≠ σ j := σ.injective.ne hij
  obtain ⟨hy1b, hy2b, hyPb, _, hyMb⟩ := hybin (σ i) (σ j) huv
  have hC2 := hadjC i j hij (σ i) (σ j) huv
  have hC5 := hlink (σ i) (σ j) huv
  have hC6 := hgap (σ i) (σ j) huv
  have hy0 := hyPm0 (σ i) (σ j) huv
  simp only [Set.mem_Icc, ← cast_intTreeDist, Int.cast_le]
  constructor
  · intro hadj
    have hsum1 : 1 ≤ S.y₁ (σ i) (σ j) + S.y₂ (σ i) (σ j) := by
      have := hC2.1 hadj; have := hxσ i; have := hxσ j; omega
    rcases hy1b with hy10 | hy11
    · have h4 := hy2C (σ i) (σ j) huv (by omega)
      exact ⟨by omega, h4.1⟩
    · have h3 := hy1C (σ i) (σ j) huv hy11
      exact ⟨h3.2, by omega⟩
  · rintro ⟨hd1, hd2⟩
    by_contra hnad
    have hsum0 : S.y₁ (σ i) (σ j) + S.y₂ (σ i) (σ j) ≤ 0 := by
      have := hC2.2 hnad; have := hxσ i; have := hxσ j; omega
    have hPM : S.yPlus (σ i) (σ j) = 1 ∨ S.yMinus (σ i) (σ j) = 1 := by
      rcases hy1b with _ | _ <;> rcases hy2b with _ | _ <;>
        rcases hyPb with _ | _ <;> rcases hyMb with _ | _ <;> omega
    rcases hPM with hP | hM
    · have := hC6.1 hP; omega
    · have := hC6.2.2 hM; omega

/-- Every finite graph admitting a solution to the literal Equation (6) system is necessarily a
1-interval PCG (`IsPCG G`). -/
theorem isPCG_of_ilpLiteralEq6
    {V W : Type*} [Fintype V] [Finite W] [Nontrivial W]
    {G : SimpleGraph V} {T : SimpleGraph W} {hT : T.IsTree}
    {S : ILPSolution V T} (hS : S.IsFeasibleLiteralEq6 G hT) :
    IsPCG G := by
  classical
  cases nonempty_fintype W
  rcases isPCGOf_of_isFeasibleLiteralEq6 hS with ⟨σ, hpcg⟩
  let e : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
  let T' : SimpleGraph (Fin (Fintype.card W)) := T.comap e
  let φ : T' ≃g T := Iso.comap e T
  have hT' : T'.IsTree := φ.isTree_iff.mpr hT
  let w' : Sym2 (Fin (Fintype.card W)) → ℝ := fun s ↦ (S.w (Sym2.map e s) : ℝ)
  have hleaf : ∀ x : Fin (Fintype.card W), T'.IsLeaf x ↔ T.IsLeaf (e x) := by
    intro x
    constructor
    · rintro ⟨y, hy, huniq⟩
      exact ⟨e y, hy, fun z hz ↦ by
        have := huniq (e.symm z) (by simpa [T'] using hz)
        rw [← this, e.apply_symm_apply]⟩
    · rintro ⟨y, hy, huniq⟩
      exact ⟨e.symm y, by simpa [T'] using hy,
        fun z hz ↦ e.eq_symm_apply.mpr (huniq (e z) hz)⟩
  let leafEquiv : T.leafSet ≃ T'.leafSet :=
    { toFun := fun u ↦ ⟨e.symm u.1, mem_leafSet_iff.mpr ((hleaf (e.symm u.1)).mpr (by
        simpa using mem_leafSet_iff.mp u.2))⟩
      invFun := fun v ↦ ⟨e v.1, mem_leafSet_iff.mpr ((hleaf v.1).mp (mem_leafSet_iff.mp v.2))⟩
      left_inv := fun u ↦ Subtype.ext (e.apply_symm_apply u.1)
      right_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1) }
  have hdist : ∀ x y : Fin (Fintype.card W),
      treeDist hT' w' x y = treeDist hT (fun s ↦ (S.w s : ℝ)) (e x) (e y) := by
    intro x y
    have hwalk : ∀ {a b : Fin (Fintype.card W)} (p : T'.Walk a b),
        walkWeight w' p = walkWeight (fun s ↦ (S.w s : ℝ)) (p.map φ.toHom) := by
      intro a b p
      induction p with
      | nil => simp
      | cons h p ih => rw [Walk.map_cons, walkWeight_cons, walkWeight_cons, ih]; rfl
    have hp : ((hT'.uniquePath x y).map φ.toHom).IsPath :=
      (hT'.uniquePath_isPath x y).map e.injective
    rw [treeDist_def, hwalk (hT'.uniquePath x y),
      ← treeDist_eq_walkWeight_of_isPath hT _ hp]
    rfl
  rcases isPCGOf_iff.mp hpcg with ⟨hnt, hw, hm1, hm2, hadj⟩
  obtain ⟨w₀, w₁, hwne⟩ := hnt
  have hnt' : Nontrivial (Fin (Fintype.card W)) :=
    ⟨e.symm w₀, e.symm w₁, e.symm.injective.ne hwne⟩
  refine isPCG_iff.mpr ⟨Fin (Fintype.card W), inferInstance, T', hT', w',
    (S.m₁ : ℝ), (S.M₂ : ℝ), σ.trans leafEquiv, ?_⟩
  rw [isPCGOf_iff]
  refine ⟨hnt', fun s ↦ hw (Sym2.map e s), hm1, hm2, fun u v huv ↦ ?_⟩
  rw [hadj huv]
  change (treeDist hT (fun s ↦ (S.w s : ℝ)) (σ u).1 (σ v).1 ∈ Set.Icc (S.m₁ : ℝ) (S.M₂ : ℝ)) ↔
    treeDist hT' w' (leafEquiv (σ u)).1 (leafEquiv (σ v)).1 ∈ Set.Icc (S.m₁ : ℝ) (S.M₂ : ℝ)
  rw [hdist, show e (leafEquiv (σ u)).1 = (σ u).1 from e.apply_symm_apply _,
    show e (leafEquiv (σ v)).1 = (σ v).1 from e.apply_symm_apply _]

/-- Concrete refutation of the literal transposed Equation (6) condition (`13664-ARX.tex:488`):
the feasible witness `g1CatILPSolution` for $G_1$ has `yPm (cat8Equiv 0) (cat8Equiv 6) = 1`
(since nodes `1` and `7` are non-adjacent in $G_1$ at distance `8 ∈ [M₁ + 1, m₂ - 1]`), so
`g1CatILPSolution` is feasible under the repaired Appendix system yet infeasible under literal
Equation (6). -/
theorem not_isFeasibleLiteralEq6_g1CatILPSolution :
    g1CatILPSolution.IsFeasible G1 (isTree_caterpillarGraph catProfile8 (by decide)) ∧
    g1CatILPSolution.yPm (cat8Equiv 0) (cat8Equiv 6) = 1 ∧
    ¬ g1CatILPSolution.IsFeasibleLiteralEq6 G1
        (isTree_caterpillarGraph catProfile8 (by decide)) := by
  have hd : g1CatDist (cat8Equiv 0) (cat8Equiv 6) = 8 := by
    rw [g1CatILPSolution_treeDist_eq 0 6 (by decide)]
    decide
  have hy1 : g1CatILPSolution.yPm (cat8Equiv 0) (cat8Equiv 6) = 1 := by
    dsimp [g1CatILPSolution]
    rw [hd]
    decide
  have hnot : ¬ g1CatILPSolution.IsFeasibleLiteralEq6 G1
      (isTree_caterpillarGraph catProfile8 (by decide)) := by
    intro hlit
    have hy0 := g1CatILPSolution.yPm_eq_zero_of_isFeasibleLiteralEq6 hlit
      (cat8Equiv.injective.ne (by decide : (0 : Fin 8) ≠ 6))
    omega
  exact ⟨g1CatILPSolution_isFeasible, hy1, hnot⟩

end AppendixEq6Errata

end Papers.arxiv_2202_13844
