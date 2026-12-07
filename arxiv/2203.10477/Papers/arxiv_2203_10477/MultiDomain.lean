module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Wei, Anna Zhao, "A Non-iterative
   Overlapping Schwarz Waveform Relaxation Algorithm for Wave Equation", arXiv:2203.10477v2,
   https://arxiv.org/abs/2203.10477. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Prod
public import PaperLib.Analysis.PDE.Wave1D.Reflection
public import Papers.arxiv_2203_10477.PredictionSelection
import PaperLib.Analysis.PDE.Wave1D.Cone

/-!
# Multi-Subdomain ($N > 2$) RSWR Extension (`arXiv:2203.10477v2`)

This module formalizes Section 3 (*Algorithm Extended for $N > 2$*) of Fei Wei and Anna Zhao,
*A Non-iterative Overlapping Schwarz Waveform Relaxation Algorithm for Wave Equation*,
`arXiv:2203.10477v2`, including the extended global maximum waveform time span in `WithTop ℝ`,
the exact characteristic safety clearance distinguishing exterior Dirichlet endpoints from strictly
interior artificial Neumann endpoints, the disjoint-non-adjacent specialization recovering the
minimum adjacent overlap transit time, exact $N$-subdomain output-waveform validation and glued
update, concrete $N = 3$ non-vacuity witnesses, and counterexamples to unguarded literal readings.

All results live in `namespace Papers.arxiv_2203_10477` and are proved under standard Lean
axioms using `Wave1D.IsWave1DSolOn`, characteristic-cone uniqueness from
`PaperLib.Analysis.PDE.Wave1D.Cone`, and causal wave builders from
`PaperLib.Analysis.PDE.Wave1D.Reflection`.

## Main declarations

* `Papers.arxiv_2203_10477.OverlapChain.pairwiseTimeSpan`,
  `Papers.arxiv_2203_10477.OverlapChain.globalMaxTimeSpan`,
  `Papers.arxiv_2203_10477.OverlapChain.literalPairwiseOverlapSpan`,
  `Papers.arxiv_2203_10477.OverlapChain.literalGlobalMaxTimeSpan`,
  `Papers.arxiv_2203_10477.OverlapChain.globalMaxTimeSpan_pos_and_lt_top`:
  extended pairwise and global maximum waveform time spans in `WithTop ℝ` (taking `⊤` on empty
  intersections), their literal `maxPointTimeSpan` instantiation, and positivity/finiteness for
  $N \ge 2$ (`main.tex:582-600`, Definition 3.1).
* `Papers.arxiv_2203_10477.OverlapChain.leftInterfaceClearance`,
  `Papers.arxiv_2203_10477.OverlapChain.rightInterfaceClearance`,
  `Papers.arxiv_2203_10477.OverlapChain.interfaceSafeWidth`,
  `Papers.arxiv_2203_10477.OverlapChain.chainSafeTimeSpan`,
  `Papers.arxiv_2203_10477.OverlapChain.ofPartition2_chainSafeTimeSpan_eq_minTransitTime`,
  `Papers.arxiv_2203_10477.OverlapChain.chainSafeTimeSpan_eq_inf_adjOverlapWidth_of_disjoint`:
  exact characteristic clearance to artificial interior Neumann boundaries, proving that
  `chainSafeTimeSpan` recovers `P.minTransitTime a` for $N = 2$ and equals
  $\min_i |O_{i,i+1}| / a$ identically whenever non-adjacent subdomains are disjoint.
* `Papers.arxiv_2203_10477.OverlapChain.global_max_time_span_theorem_repaired`,
  `Papers.arxiv_2203_10477.OverlapChain.global_max_time_span_theorem_of_disjoint_nonadjacent`,
  `Papers.arxiv_2203_10477.OverlapChain.IsChainUpdatedSol`,
  `Papers.arxiv_2203_10477.OverlapChain.chain_rswr_update_exact`,
  `Papers.arxiv_2203_10477.OverlapChain.chain_rswr_update_exact_of_disjoint_nonadjacent`:
  repaired $N$-subdomain output-boundary value/flux exactness and glued update exactness
  (`main.tex:606-628`, , Eq. (3.3)).
* `Papers.arxiv_2203_10477.OverlapChain.chain_rswr_update_nonvacuous_witness`,
  `Papers.arxiv_2203_10477.OverlapChain.chain_three_domain_separation_counterexample`,
  `Papers.arxiv_2203_10477.OverlapChain.chain_disjoint_literal_span_witness`:
  concrete $N = 3$ witnesses with strictly nonzero output flux at $T_{\mathrm{start}} = 0$, empty
  non-adjacent intersection ($\Omega_0 \cap \Omega_2 = \emptyset \implies +\infty$), and a
  counterexample refuting literal Theorem 3.2 on triple-overlapping chains.

## Source correspondence

* `main.tex:582-600` (Definition 3.1, Eqs. (3.1)--(3.2)): `OverlapChain.pairwiseTimeSpan`,
  `OverlapChain.globalMaxTimeSpan`, `OverlapChain.literalPairwiseOverlapSpan`,
  `OverlapChain.literalGlobalMaxTimeSpan`, `OverlapChain.globalMaxTimeSpan_pos_and_lt_top`.
* `main.tex:602-628` (, Theorem 3.2, Eq. (3.3)):
  `OverlapChain.interfaceSafeWidth`, `OverlapChain.chainSafeTimeSpan`,
  `OverlapChain.ofPartition2_chainSafeTimeSpan_eq_minTransitTime`,
  `OverlapChain.chainSafeTimeSpan_eq_inf_adjOverlapWidth_of_disjoint`,
  `OverlapChain.global_max_time_span_theorem_repaired`,
  `OverlapChain.global_max_time_span_theorem_of_disjoint_nonadjacent`,
  `OverlapChain.IsChainUpdatedSol`, `OverlapChain.chain_rswr_update_exact`,
  `OverlapChain.chain_rswr_update_exact_of_disjoint_nonadjacent`,
  `OverlapChain.chain_rswr_update_nonvacuous_witness`,
  `OverlapChain.chain_three_domain_separation_counterexample`,
  `OverlapChain.chain_disjoint_literal_span_witness`.

## Formalization Notes

* In Section 3 (`main.tex:606-627`, ), for $N \ge 3$ a
  strictly interior subdomain $\Omega_i$ ($0 < i < n$) carries artificial homogeneous Neumann
  conditions at both $X_{iA}$ and $X_{iB}$, whereas the outermost subdomains carry exact physical
  Dirichlet data at $X_{0A}$ and $X_{nB}$. When non-adjacent subdomains are disjoint
  ($X_{iB} \le X_{jA}$ for $i + 2 \le j$), the interior endpoint separations automatically exceed
  the adjacent overlap widths (`chainSafeTimeSpan_eq_inf_adjOverlapWidth_of_disjoint`); when
  triple overlaps occur, interior endpoint separations can be strictly smaller than every pairwise
  overlap width and literal `literalGlobalMaxTimeSpan` fails
  (`chain_three_domain_separation_counterexample`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_10477

open Filter Function Set Wave1D

namespace OverlapChain

variable {n : ℕ} (C : OverlapChain n)

/-! ### 1. Extended Pairwise and Global Maximum Waveform Time Spans -/

/-- Extended pairwise maximum waveform time span $\Delta T_{\max}^k(i, j) \in \mathbb{R} \cup
\{+\infty\}$, equal to `(pairSpan i j : WithTop ℝ)` if $\Omega_i \cap \Omega_j \ne \emptyset$ and
`⊤` ($+\infty$) if $\Omega_i \cap \Omega_j = \emptyset$. -/
def pairwiseTimeSpan (pairSpan : Fin (n + 1) → Fin (n + 1) → ℝ)
    (i j : Fin (n + 1)) : WithTop ℝ := by
  classical
  exact if (C.subdomain i ∩ C.subdomain j).Nonempty then (pairSpan i j : WithTop ℝ) else ⊤

/-- Value of `pairwiseTimeSpan` when $\Omega_i \cap \Omega_j \ne \emptyset$. -/
theorem pairwiseTimeSpan_of_nonempty (pairSpan : Fin (n + 1) → Fin (n + 1) → ℝ)
    {i j : Fin (n + 1)} (hne : (C.subdomain i ∩ C.subdomain j).Nonempty) :
    C.pairwiseTimeSpan pairSpan i j = (pairSpan i j : WithTop ℝ) := by
  classical
  change (if (C.subdomain i ∩ C.subdomain j).Nonempty then (pairSpan i j : WithTop ℝ) else ⊤) = _
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hne).elim

/-- Value of `pairwiseTimeSpan` when $\Omega_i \cap \Omega_j = \emptyset$. -/
theorem pairwiseTimeSpan_of_not_nonempty (pairSpan : Fin (n + 1) → Fin (n + 1) → ℝ)
    {i j : Fin (n + 1)} (hemp : ¬ (C.subdomain i ∩ C.subdomain j).Nonempty) :
    C.pairwiseTimeSpan pairSpan i j = ⊤ := by
  classical
  change (if (C.subdomain i ∩ C.subdomain j).Nonempty then (pairSpan i j : WithTop ℝ) else ⊤) = ⊤
  exact ite_eq_right_iff.mpr fun hne ↦ (hemp hne).elim

/-- Global maximum waveform time span $\Delta T_{\max, \mathrm{global}}^k =
\min_{i \ne j} \Delta T_{\max}^k(i, j)$ in `WithTop ℝ`. -/
def globalMaxTimeSpan (pairSpan : Fin (n + 1) → Fin (n + 1) → ℝ) : WithTop ℝ :=
  Finset.univ.inf fun p : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≠ p.2} ↦
    C.pairwiseTimeSpan pairSpan p.1.1 p.1.2

/-- Definitional unfolding of `globalMaxTimeSpan`. -/
theorem globalMaxTimeSpan_def :
    C.globalMaxTimeSpan = fun pairSpan ↦
      Finset.univ.inf fun p : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≠ p.2} ↦
        C.pairwiseTimeSpan pairSpan p.1.1 p.1.2 := by
  rfl

@[simp, grind =]
theorem globalMaxTimeSpan_apply (pairSpan : Fin (n + 1) → Fin (n + 1) → ℝ) :
    C.globalMaxTimeSpan pairSpan =
      Finset.univ.inf fun p : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≠ p.2} ↦
        C.pairwiseTimeSpan pairSpan p.1.1 p.1.2 := by
  rfl

/-- Every distinct pair $(i, j)$ with $i \ne j$ upper-bounds `globalMaxTimeSpan`. -/
theorem globalMaxTimeSpan_le_pairwiseTimeSpan
    (pairSpan : Fin (n + 1) → Fin (n + 1) → ℝ) {i j : Fin (n + 1)} (hij : i ≠ j) :
    C.globalMaxTimeSpan pairSpan ≤ C.pairwiseTimeSpan pairSpan i j := by
  rw [globalMaxTimeSpan_apply]
  exact Finset.inf_le
    (Finset.mem_univ (⟨(i, j), hij⟩ : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≠ p.2}))

/-- Universal lower-bound characterization of `globalMaxTimeSpan`. -/
theorem le_globalMaxTimeSpan_iff {pairSpan : Fin (n + 1) → Fin (n + 1) → ℝ} {x : WithTop ℝ} :
    x ≤ C.globalMaxTimeSpan pairSpan ↔
      ∀ i j : Fin (n + 1), i ≠ j → x ≤ C.pairwiseTimeSpan pairSpan i j := by
  rw [globalMaxTimeSpan_apply, Finset.le_inf_iff]
  constructor
  · intro h i j hij
    exact h ⟨(i, j), hij⟩ (Finset.mem_univ _)
  · rintro h ⟨⟨i, j⟩, hij⟩ _
    exact h i j hij

/-- When $n \ge 1$ ($N = n + 1 \ge 2$ subdomains) and every overlapping distinct pair has positive
span `0 < pairSpan i j`, `globalMaxTimeSpan` is strictly positive and finite (`< ⊤`). -/
theorem globalMaxTimeSpan_pos_and_lt_top {pairSpan : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hn : 1 ≤ n)
    (hpos : ∀ i j : Fin (n + 1), i ≠ j → (C.subdomain i ∩ C.subdomain j).Nonempty →
      0 < pairSpan i j) :
    ((0 : ℝ) : WithTop ℝ) < C.globalMaxTimeSpan pairSpan ∧
      C.globalMaxTimeSpan pairSpan < ⊤ := by
  constructor
  · rw [globalMaxTimeSpan_apply]
    refine Finset.induction_on Finset.univ (WithTop.coe_lt_top 0) ?_
    rintro ⟨⟨i, j⟩, hij⟩ s _ ih
    rw [Finset.inf_insert, lt_inf_iff]
    refine ⟨?_, ih⟩
    by_cases hne : (C.subdomain i ∩ C.subdomain j).Nonempty
    · rw [C.pairwiseTimeSpan_of_nonempty pairSpan hne]
      exact WithTop.coe_lt_coe.mpr (hpos i j hij hne)
    · rw [C.pairwiseTimeSpan_of_not_nonempty pairSpan hne]
      exact WithTop.coe_lt_top 0
  · let i0 : Fin n := ⟨0, hn⟩
    have hij : i0.castSucc ≠ i0.succ := by
      intro heq
      have hval := congrArg Fin.val heq
      simp [i0] at hval
    have hle := C.globalMaxTimeSpan_le_pairwiseTimeSpan pairSpan hij
    have hne := C.subdomain_inter_succ_nonempty i0
    rw [C.pairwiseTimeSpan_of_nonempty pairSpan hne] at hle
    exact hle.trans_lt (WithTop.coe_lt_top _)

/-- Literal pairwise overlap agreement span $\sup_{x \in \Omega_i \cap \Omega_j}
\Delta T_{\max}^k(x)$ for a predictive solution family `pHat` on
$[T_{\mathrm{start}}, T_{\mathrm{start}} + \Delta T_{\mathrm{pred}}]$. -/
def literalPairwiseOverlapSpan (T_start ΔT_pred : ℝ)
    (pHat : Fin (n + 1) → ℝ → ℝ → ℝ) (i j : Fin (n + 1)) : ℝ :=
  sSup (maxPointTimeSpan T_start ΔT_pred (pHat i) (pHat j) '' (C.subdomain i ∩ C.subdomain j))

/-- Definitional unfolding of `literalPairwiseOverlapSpan`. -/
theorem literalPairwiseOverlapSpan_def (T_start ΔT_pred : ℝ)
    (pHat : Fin (n + 1) → ℝ → ℝ → ℝ) (i j : Fin (n + 1)) :
    C.literalPairwiseOverlapSpan T_start ΔT_pred pHat i j =
      sSup (maxPointTimeSpan T_start ΔT_pred (pHat i) (pHat j) ''
        (C.subdomain i ∩ C.subdomain j)) := by
  rfl

/-- Literal global maximum waveform time span formed by taking the `WithTop ℝ` minimum of
`literalPairwiseOverlapSpan` over all distinct subdomain pairs (assigning `⊤` when
$\Omega_i \cap \Omega_j = \emptyset$). -/
def literalGlobalMaxTimeSpan (T_start ΔT_pred : ℝ)
    (pHat : Fin (n + 1) → ℝ → ℝ → ℝ) : WithTop ℝ :=
  C.globalMaxTimeSpan (C.literalPairwiseOverlapSpan T_start ΔT_pred pHat)

/-- Definitional unfolding of `literalGlobalMaxTimeSpan`. -/
theorem literalGlobalMaxTimeSpan_def (T_start ΔT_pred : ℝ)
    (pHat : Fin (n + 1) → ℝ → ℝ → ℝ) :
    C.literalGlobalMaxTimeSpan T_start ΔT_pred pHat =
      C.globalMaxTimeSpan (C.literalPairwiseOverlapSpan T_start ΔT_pred pHat) := by
  rfl

/-! ### 2. Exact Characteristic Clearance and Disjoint-Non-Adjacent Reduction -/

/-- Left characteristic clearance for the $i$-th adjacent interface $(i, i + 1)$: equals the
adjacent overlap width $X_{0B} - X_{1A}$ on the leftmost subdomain $i = 0$ (which carries the
exact exterior Dirichlet condition at $X_{0A}$), and
$\min(X_{(i+1)A} - X_{iA}, X_{iB} - X_{(i+1)A})$ on strictly interior subdomains $0 < i$
(where $X_{iA}$ carries an artificial homogeneous Neumann predictive condition). -/
def leftInterfaceClearance (i : Fin n) : ℝ :=
  if (i : ℕ) = 0 then C.adjOverlapWidth i
  else min (C.XA i.succ - C.XA i.castSucc) (C.adjOverlapWidth i)

/-- Definitional unfolding of `leftInterfaceClearance`. -/
theorem leftInterfaceClearance_def :
    C.leftInterfaceClearance = fun i : Fin n ↦
      if (i : ℕ) = 0 then C.adjOverlapWidth i
      else min (C.XA i.succ - C.XA i.castSucc) (C.adjOverlapWidth i) := by
  rfl

@[simp, grind =]
theorem leftInterfaceClearance_apply (i : Fin n) :
    C.leftInterfaceClearance i =
      if (i : ℕ) = 0 then C.adjOverlapWidth i
      else min (C.XA i.succ - C.XA i.castSucc) (C.adjOverlapWidth i) := by
  rfl

/-- Right characteristic clearance for the $i$-th adjacent interface $(i, i + 1)$: equals the
adjacent overlap width $X_{(n-1)B} - X_{nA}$ on the rightmost subdomain $i + 1 = n$ (which carries
the exact exterior Dirichlet condition at $X_{nB}$), and
$\min(X_{iB} - X_{(i+1)A}, X_{(i+1)B} - X_{iB})$ on strictly interior subdomains $i + 1 < n$
(where $X_{(i+1)B}$ carries an artificial homogeneous Neumann predictive condition). -/
def rightInterfaceClearance (i : Fin n) : ℝ :=
  if (i : ℕ) + 1 = n then C.adjOverlapWidth i
  else min (C.adjOverlapWidth i) (C.XB i.succ - C.XB i.castSucc)

/-- Definitional unfolding of `rightInterfaceClearance`. -/
theorem rightInterfaceClearance_def :
    C.rightInterfaceClearance = fun i : Fin n ↦
      if (i : ℕ) + 1 = n then C.adjOverlapWidth i
      else min (C.adjOverlapWidth i) (C.XB i.succ - C.XB i.castSucc) := by
  rfl

@[simp, grind =]
theorem rightInterfaceClearance_apply (i : Fin n) :
    C.rightInterfaceClearance i =
      if (i : ℕ) + 1 = n then C.adjOverlapWidth i
      else min (C.adjOverlapWidth i) (C.XB i.succ - C.XB i.castSucc) := by
  rfl

/-- Minimum characteristic clearance across the $i$-th adjacent interface $(i, i + 1)$ to all
artificial interior Neumann boundaries affecting the output boundaries $X_{(i+1)A} \in \Omega_i$
and $X_{iB} \in \Omega_{i+1}$. -/
def interfaceSafeWidth (i : Fin n) : ℝ :=
  min (C.leftInterfaceClearance i) (C.rightInterfaceClearance i)

/-- Definitional unfolding of `interfaceSafeWidth`. -/
theorem interfaceSafeWidth_def :
    C.interfaceSafeWidth = fun i ↦
      min (C.leftInterfaceClearance i) (C.rightInterfaceClearance i) := by
  rfl

@[simp, grind =]
theorem interfaceSafeWidth_apply (i : Fin n) :
    C.interfaceSafeWidth i = min (C.leftInterfaceClearance i) (C.rightInterfaceClearance i) := by
  rfl

/-- Strict positivity of `interfaceSafeWidth i` for every interface `i : Fin n`. -/
theorem interfaceSafeWidth_pos (i : Fin n) : 0 < C.interfaceSafeWidth i := by
  have h := C.adj_overlap i
  rw [interfaceSafeWidth_apply, leftInterfaceClearance_apply, rightInterfaceClearance_apply,
    lt_min_iff]
  constructor
  · split_ifs
    · exact C.adjOverlapWidth_pos i
    · exact lt_min (sub_pos.mpr h.1) (C.adjOverlapWidth_pos i)
  · split_ifs
    · exact C.adjOverlapWidth_pos i
    · exact lt_min (C.adjOverlapWidth_pos i) (sub_pos.mpr h.2.2)

/-- Every interface clearance is bounded above by the adjacent overlap width. -/
theorem interfaceSafeWidth_le_adjOverlapWidth (i : Fin n) :
    C.interfaceSafeWidth i ≤ C.adjOverlapWidth i := by
  rw [interfaceSafeWidth_apply]
  refine (min_le_left _ _).trans ?_
  rw [leftInterfaceClearance_apply]
  split_ifs
  · exact le_rfl
  · exact min_le_right _ _

/-- On strictly interior left-side interfaces (`0 < i.val`), `interfaceSafeWidth i` bounds the
left-endpoint separation $X_{(i+1)A} - X_{iA}$. -/
theorem interfaceSafeWidth_le_left_stagger {i : Fin n} (hi : 0 < (i : ℕ)) :
    C.interfaceSafeWidth i ≤ C.XA i.succ - C.XA i.castSucc := by
  rw [interfaceSafeWidth_apply]
  refine (min_le_left _ _).trans ?_
  rw [leftInterfaceClearance_apply, ite_eq_right_iff.mpr fun h ↦ (hi.ne' h).elim]
  exact min_le_left _ _

/-- On strictly interior right-side interfaces (`i.val + 1 < n`), `interfaceSafeWidth i` bounds the
right-endpoint separation $X_{(i+1)B} - X_{iB}$. -/
theorem interfaceSafeWidth_le_right_stagger {i : Fin n} (hi : (i : ℕ) + 1 < n) :
    C.interfaceSafeWidth i ≤ C.XB i.succ - C.XB i.castSucc := by
  rw [interfaceSafeWidth_apply]
  refine (min_le_right _ _).trans ?_
  rw [rightInterfaceClearance_apply, ite_eq_right_iff.mpr fun h ↦ (hi.ne h).elim]
  exact min_le_right _ _

/-- Global characteristic safety horizon for an $N$-subdomain chain with wave velocity `a`: for
$n \ge 1$ it is the minimum of `interfaceSafeWidth i / a` over `i : Fin n`, and for $n = 0$ it is
`(XB 0 - XA 0) / a`. -/
def chainSafeTimeSpan : ∀ {m : ℕ}, OverlapChain m → ℝ → ℝ
  | 0, D, a => (D.XB 0 - D.XA 0) / a
  | _ + 1, D, a => (Finset.univ.inf' Finset.univ_nonempty D.interfaceSafeWidth) / a

@[simp, grind =]
theorem chainSafeTimeSpan_zero (D : OverlapChain 0) (a : ℝ) :
    D.chainSafeTimeSpan a = (D.XB 0 - D.XA 0) / a := by
  rfl

@[simp, grind =]
theorem chainSafeTimeSpan_succ {m : ℕ} (D : OverlapChain (m + 1)) (a : ℝ) :
    D.chainSafeTimeSpan a = (Finset.univ.inf' Finset.univ_nonempty D.interfaceSafeWidth) / a := by
  rfl

/-- Strict positivity of `chainSafeTimeSpan a` for every `OverlapChain n` and wave speed `a > 0`.
-/
theorem chainSafeTimeSpan_pos {a : ℝ} (ha : 0 < a) : 0 < C.chainSafeTimeSpan a := by
  cases n with
  | zero =>
      rw [chainSafeTimeSpan_zero]
      exact div_pos (sub_pos.mpr (C.lt_sub 0)) ha
  | succ m =>
      rw [chainSafeTimeSpan_succ]
      refine div_pos ?_ ha
      rw [Finset.lt_inf'_iff]
      intro i _
      exact C.interfaceSafeWidth_pos i

/-- Exact $N = 2$ specialization: for any two-subdomain partition `P`, the chain safety horizon of
`OverlapChain.ofPartition2 P` equals `P.minTransitTime a = (X₁B - X₂A) / a`. -/
theorem ofPartition2_chainSafeTimeSpan_eq_minTransitTime (P : OverlapPartition2) (a : ℝ) :
    (OverlapChain.ofPartition2 P).chainSafeTimeSpan a = P.minTransitTime a := by
  rw [chainSafeTimeSpan_succ]
  have hinf :
      Finset.univ.inf' Finset.univ_nonempty (OverlapChain.ofPartition2 P).interfaceSafeWidth =
        (OverlapChain.ofPartition2 P).interfaceSafeWidth 0 := by
    refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0)) ?_
    rw [Finset.le_inf'_iff]
    intro i _
    fin_cases i
    exact le_rfl
  rw [hinf, interfaceSafeWidth_apply, leftInterfaceClearance_apply, rightInterfaceClearance_apply]
  simp only [Fin.val_zero, ↓reduceIte, Nat.zero_add, min_self]
  change ((ofPartition2 P).XB 0 - (ofPartition2 P).XA 1) / a = (P.X₁B - P.X₂A) / a
  simp

/-- On any chain whose non-adjacent subdomains have disjoint interiors
($X_{iB} \le X_{jA}$ whenever $i + 2 \le j$), every strictly interior endpoint separation is at
least the adjacent overlap width, so `chainSafeTimeSpan a` equals
$\min_i |O_{i,i+1}| / a$ identically. -/
theorem chainSafeTimeSpan_eq_inf_adjOverlapWidth_of_disjoint {m : ℕ}
    (D : OverlapChain (m + 1)) (a : ℝ)
    (hdisj : ∀ i j : Fin (m + 2), (i : ℕ) + 2 ≤ (j : ℕ) → D.XB i ≤ D.XA j) :
    D.chainSafeTimeSpan a = (Finset.univ.inf' Finset.univ_nonempty D.adjOverlapWidth) / a := by
  rw [chainSafeTimeSpan_succ]
  congr 1
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    intro i _
    exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (D.interfaceSafeWidth_le_adjOverlapWidth i)
  · rw [Finset.le_inf'_iff]
    intro i _
    rw [interfaceSafeWidth_apply, le_min_iff]
    constructor
    · rw [leftInterfaceClearance_apply]
      split_ifs with hi0
      · exact Finset.inf'_le _ (Finset.mem_univ i)
      · rw [le_min_iff]
        refine ⟨?_, Finset.inf'_le _ (Finset.mem_univ i)⟩
        let k : Fin (m + 1) := ⟨(i : ℕ) - 1, by omega⟩
        have hk_succ : k.succ = i.castSucc := by
          ext
          change ((i : ℕ) - 1) + 1 = (i : ℕ)
          omega
        have hk_le : D.XB k.castSucc ≤ D.XA i.succ := hdisj k.castSucc i.succ (by
          change ((i : ℕ) - 1) + 2 ≤ (i : ℕ) + 1
          omega)
        have hwidth : D.adjOverlapWidth k ≤ D.XA i.succ - D.XA i.castSucc := by
          change D.XB k.castSucc - D.XA k.succ ≤ D.XA i.succ - D.XA i.castSucc
          rw [hk_succ]
          linarith
        exact (Finset.inf'_le _ (Finset.mem_univ k)).trans hwidth
    · rw [rightInterfaceClearance_apply]
      split_ifs with hin
      · exact Finset.inf'_le _ (Finset.mem_univ i)
      · rw [le_min_iff]
        refine ⟨Finset.inf'_le _ (Finset.mem_univ i), ?_⟩
        let k : Fin (m + 1) := ⟨(i : ℕ) + 1, by omega⟩
        have hk_cast : k.castSucc = i.succ := by
          ext
          rfl
        have hk_le : D.XB i.castSucc ≤ D.XA k.succ := hdisj i.castSucc k.succ (by
          change (i : ℕ) + 2 ≤ ((i : ℕ) + 1) + 1
          omega)
        have hwidth : D.adjOverlapWidth k ≤ D.XB i.succ - D.XB i.castSucc := by
          change D.XB k.castSucc - D.XA k.succ ≤ D.XB i.succ - D.XB i.castSucc
          rw [hk_cast]
          linarith
        exact (Finset.inf'_le _ (Finset.mem_univ k)).trans hwidth

private lemma mul_le_interfaceSafeWidth_of_le_chainSafeTimeSpan {a ΔT : ℝ} (ha : 0 < a)
    (hΔT : ΔT ≤ C.chainSafeTimeSpan a) (i : Fin n) :
    a * ΔT ≤ C.interfaceSafeWidth i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
      rw [chainSafeTimeSpan_succ] at hΔT
      have hmul := mul_le_mul_of_nonneg_left hΔT ha.le
      rw [mul_div_cancel₀ _ ha.ne'] at hmul
      exact hmul.trans (Finset.inf'_le _ (Finset.mem_univ i))

/-! ### 3. Repaired Global Maximum Time-Span Theorem and Exact $N$-Subdomain Update -/

/-- Repaired global maximum waveform time-span theorem for an $N$-subdomain chain: whenever
$0 \le \Delta T \le \Delta T_{\mathrm{pred}}$ and $\Delta T \le \mathrm{chainSafeTimeSpan}(a)$,
and `u` matches the outer Dirichlet boundary data `f_A` at $X_{0A}$ and `f_B` at $X_{nB}$, every
predictive subdomain solution $\hat p_i$ agrees in value and spatial derivative with `u` along
every right-facing output boundary $X_{(i+1)A} \in \Omega_i$ and every left-facing output boundary
$X_{iB} \in \Omega_{i+1}$ throughout $[T_{\mathrm{start}}, T_{\mathrm{start}} + \Delta T]$. -/
theorem global_max_time_span_theorem_repaired {a T_start ΔT ΔT_pred : ℝ} {I_u : Set ℝ}
    {f_A f_B : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {pHat : Fin (n + 1) → ℝ → ℝ → ℝ}
    (ha : 0 < a) (hΔT_nonneg : 0 ≤ ΔT) (hΔT_pred : ΔT ≤ ΔT_pred)
    (hΔT_safe : ΔT ≤ C.chainSafeTimeSpan a)
    (hsubI : Icc T_start (T_start + ΔT_pred) ⊆ I_u) (hUI : UniqueDiffOn ℝ I_u)
    (hu : IsWave1DSolOn a I_u C.domain u)
    (huA : ∀ t ∈ Icc T_start (T_start + ΔT_pred), u t (C.XA 0) = f_A t)
    (huB : ∀ t ∈ Icc T_start (T_start + ΔT_pred), u t (C.XB (Fin.last n)) = f_B t)
    (hpHat : C.IsChainPredictiveSol a T_start ΔT_pred I_u f_A f_B u pHat) :
    ∀ i : Fin n, ∀ t ∈ Icc T_start (T_start + ΔT),
      pHat i.castSucc t (C.XA i.succ) = u t (C.XA i.succ) ∧
        spaceDerivWithin (C.subdomain i.castSucc) (pHat i.castSucc) t (C.XA i.succ) =
          spaceDerivWithin C.domain u t (C.XA i.succ) ∧
        pHat i.succ t (C.XB i.castSucc) = u t (C.XB i.castSucc) ∧
        spaceDerivWithin (C.subdomain i.succ) (pHat i.succ) t (C.XB i.castSucc) =
          spaceDerivWithin C.domain u t (C.XB i.castSucc) := by
  rw [isChainPredictiveSol_iff] at hpHat
  intro i t ht
  have hw := C.mul_le_interfaceSafeWidth_of_le_chainSafeTimeSpan ha hΔT_safe i
  have hw_ov : a * ΔT ≤ C.XB i.castSucc - C.XA i.succ :=
    hw.trans (C.interfaceSafeWidth_le_adjOverlapWidth i)
  have h_step_pred : Icc T_start (T_start + ΔT) ⊆ Icc T_start (T_start + ΔT_pred) :=
    Icc_subset_Icc_right (by linarith)
  have h_step_u : Icc T_start (T_start + ΔT) ⊆ I_u := h_step_pred.trans hsubI
  have hU_dom : UniqueDiffOn ℝ C.domain := uniqueDiffOn_Icc C.lt_dom
  have hU_subL : UniqueDiffOn ℝ (C.subdomain i.castSucc) :=
    uniqueDiffOn_Icc (C.lt_sub i.castSucc)
  have hU_subR : UniqueDiffOn ℝ (C.subdomain i.succ) :=
    uniqueDiffOn_Icc (C.lt_sub i.succ)
  have hxR_mem : C.XA i.succ ∈ C.subdomain i.castSucc := C.rightOutputBoundary_mem_subdomain i
  have hxL_mem : C.XB i.castSucc ∈ C.subdomain i.succ := C.leftOutputBoundary_mem_subdomain i
  rcases eq_or_lt_of_le hΔT_nonneg with rfl | hΔT_pos
  · have ht_eq : t = T_start := le_antisymm (by linarith [ht.2]) ht.1
    rw [ht_eq]
    have ht0_u : T_start ∈ I_u := h_step_u ⟨le_rfl, by linarith⟩
    refine ⟨hpHat.2.1 i.castSucc (C.XA i.succ) hxR_mem, ?_,
      hpHat.2.1 i.succ (C.XB i.castSucc) hxL_mem, ?_⟩
    · rw [spaceDerivWithin_congrOn hxR_mem (hpHat.2.1 i.castSucc),
        spaceDerivWithin_mono hu.contDiffOn hU_subL hU_dom
          (C.subdomain_subset_domain i.castSucc) ht0_u hxR_mem]
    · rw [spaceDerivWithin_congrOn hxL_mem (hpHat.2.1 i.succ),
        spaceDerivWithin_mono hu.contDiffOn hU_subR hU_dom
          (C.subdomain_subset_domain i.succ) ht0_u hxL_mem]
  · have hΔT_pred_pos : 0 < ΔT_pred := hΔT_pos.trans_le hΔT_pred
    have hU_step : UniqueDiffOn ℝ (Icc T_start (T_start + ΔT)) :=
      uniqueDiffOn_Icc (by linarith)
    have hU_pred : UniqueDiffOn ℝ (Icc T_start (T_start + ΔT_pred)) :=
      uniqueDiffOn_Icc (by linarith)
    have ht0_step : T_start ∈ Icc T_start (T_start + ΔT) := ⟨le_rfl, by linarith⟩
    have ht_mul : a * (t - T_start) ≤ a * ΔT :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2]) ha.le
    have hpHatL_step :
        IsWave1DSolOn a (Icc T_start (T_start + ΔT)) (C.subdomain i.castSucc)
          (pHat i.castSucc) :=
      (hpHat.1 i.castSucc).mono hU_step hU_pred hU_subL hU_subL h_step_pred Subset.rfl
    have huL_step :
        IsWave1DSolOn a (Icc T_start (T_start + ΔT)) (C.subdomain i.castSucc) u :=
      hu.mono hU_step hUI hU_subL hU_dom h_step_u (C.subdomain_subset_domain i.castSucc)
    have hdtL : ∀ y ∈ C.subdomain i.castSucc,
        timeDerivWithin (Icc T_start (T_start + ΔT)) (pHat i.castSucc) T_start y =
          timeDerivWithin (Icc T_start (T_start + ΔT)) u T_start y := fun y hy ↦ by
      rw [timeDerivWithin_mono (hpHat.1 i.castSucc).contDiffOn hU_step hU_pred h_step_pred
          ht0_step hy,
        hpHat.2.2.1 i.castSucc y hy,
        timeDerivWithin_mono hu.contDiffOn hU_step hUI h_step_u ht0_step
          (C.subdomain_subset_domain i.castSucc hy)]
    have hpHatR_step :
        IsWave1DSolOn a (Icc T_start (T_start + ΔT)) (C.subdomain i.succ) (pHat i.succ) :=
      (hpHat.1 i.succ).mono hU_step hU_pred hU_subR hU_subR h_step_pred Subset.rfl
    have huR_step :
        IsWave1DSolOn a (Icc T_start (T_start + ΔT)) (C.subdomain i.succ) u :=
      hu.mono hU_step hUI hU_subR hU_dom h_step_u (C.subdomain_subset_domain i.succ)
    have hdtR : ∀ y ∈ C.subdomain i.succ,
        timeDerivWithin (Icc T_start (T_start + ΔT)) (pHat i.succ) T_start y =
          timeDerivWithin (Icc T_start (T_start + ΔT)) u T_start y := fun y hy ↦ by
      rw [timeDerivWithin_mono (hpHat.1 i.succ).contDiffOn hU_step hU_pred h_step_pred
          ht0_step hy,
        hpHat.2.2.1 i.succ y hy,
        timeDerivWithin_mono hu.contDiffOn hU_step hUI h_step_u ht0_step
          (C.subdomain_subset_domain i.succ hy)]
    have hleft_pair :
        pHat i.castSucc t (C.XA i.succ) = u t (C.XA i.succ) ∧
          spaceDerivWithin (C.subdomain i.castSucc) (pHat i.castSucc) t (C.XA i.succ) =
            spaceDerivWithin C.domain u t (C.XA i.succ) := by
      by_cases hi0 : (i : ℕ) = 0
      · have hcast0 : i.castSucc = 0 := Fin.ext hi0
        have hbcL : ∀ τ ∈ Icc T_start (T_start + ΔT),
            pHat i.castSucc τ (C.XA i.castSucc) = u τ (C.XA i.castSucc) := by
          intro τ hτ
          rw [hcast0]
          exact (hpHat.2.2.2.1 τ (h_step_pred hτ)).trans (huA τ (h_step_pred hτ)).symm
        exact ⟨eqOn_leftCone_of_isWave1DSolOn ha.le (by linarith) (C.lt_sub i.castSucc)
            hpHatL_step huL_step (hpHat.2.1 i.castSucc) hdtL (Or.inl hbcL) ht hxR_mem
            (by linarith),
          (spaceDerivWithin_eqOn_leftCone_of_isWave1DSolOn ha.le (by linarith)
            (C.lt_sub i.castSucc) hpHatL_step huL_step (hpHat.2.1 i.castSucc) hdtL (Or.inl hbcL)
            ht hxR_mem (by linarith)).trans
            (spaceDerivWithin_mono hu.contDiffOn hU_subL hU_dom
              (C.subdomain_subset_domain i.castSucc) (h_step_u ht) hxR_mem)⟩
      · have hw_left : a * ΔT ≤ C.XA i.succ - C.XA i.castSucc :=
          hw.trans (C.interfaceSafeWidth_le_left_stagger (Nat.pos_of_ne_zero hi0))
        exact ⟨eqOn_interiorCone_of_isWave1DSolOn ha.le (by linarith) (C.lt_sub i.castSucc)
            hpHatL_step huL_step (hpHat.2.1 i.castSucc) hdtL ht hxR_mem
            (by linarith) (by linarith),
          (spaceDerivWithin_eqOn_interiorCone_of_isWave1DSolOn ha.le (by linarith)
            (C.lt_sub i.castSucc) hpHatL_step huL_step (hpHat.2.1 i.castSucc) hdtL ht hxR_mem
            (by linarith) (by linarith)).trans
            (spaceDerivWithin_mono hu.contDiffOn hU_subL hU_dom
              (C.subdomain_subset_domain i.castSucc) (h_step_u ht) hxR_mem)⟩
    have hright_pair :
        pHat i.succ t (C.XB i.castSucc) = u t (C.XB i.castSucc) ∧
          spaceDerivWithin (C.subdomain i.succ) (pHat i.succ) t (C.XB i.castSucc) =
            spaceDerivWithin C.domain u t (C.XB i.castSucc) := by
      by_cases hin : (i : ℕ) + 1 = n
      · have hsucc_last : i.succ = Fin.last n := Fin.ext hin
        have hbcR : ∀ τ ∈ Icc T_start (T_start + ΔT),
            pHat i.succ τ (C.XB i.succ) = u τ (C.XB i.succ) := by
          intro τ hτ
          rw [hsucc_last]
          exact (hpHat.2.2.2.2.1 τ (h_step_pred hτ)).trans (huB τ (h_step_pred hτ)).symm
        exact ⟨eqOn_rightCone_of_isWave1DSolOn ha.le (by linarith) (C.lt_sub i.succ)
            hpHatR_step huR_step (hpHat.2.1 i.succ) hdtR (Or.inl hbcR) ht hxL_mem
            (by linarith),
          (spaceDerivWithin_eqOn_rightCone_of_isWave1DSolOn ha.le (by linarith)
            (C.lt_sub i.succ) hpHatR_step huR_step (hpHat.2.1 i.succ) hdtR (Or.inl hbcR)
            ht hxL_mem (by linarith)).trans
            (spaceDerivWithin_mono hu.contDiffOn hU_subR hU_dom
              (C.subdomain_subset_domain i.succ) (h_step_u ht) hxL_mem)⟩
      · have hw_right : a * ΔT ≤ C.XB i.succ - C.XB i.castSucc :=
          hw.trans (C.interfaceSafeWidth_le_right_stagger (by omega))
        exact ⟨eqOn_interiorCone_of_isWave1DSolOn ha.le (by linarith) (C.lt_sub i.succ)
            hpHatR_step huR_step (hpHat.2.1 i.succ) hdtR ht hxL_mem
            (by linarith) (by linarith),
          (spaceDerivWithin_eqOn_interiorCone_of_isWave1DSolOn ha.le (by linarith)
            (C.lt_sub i.succ) hpHatR_step huR_step (hpHat.2.1 i.succ) hdtR ht hxL_mem
            (by linarith) (by linarith)).trans
            (spaceDerivWithin_mono hu.contDiffOn hU_subR hU_dom
              (C.subdomain_subset_domain i.succ) (h_step_u ht) hxL_mem)⟩
    exact ⟨hleft_pair.1, hleft_pair.2, hright_pair.1, hright_pair.2⟩

/-- Specialization of `global_max_time_span_theorem_repaired` to standard 1D chains where
non-adjacent subdomains have disjoint interiors: bounding $\Delta T$ solely by the minimum
adjacent overlap transit time $\min_i |O_{i,i+1}| / a$ (in particular $\Delta T <
\min_i |O_{i,i+1}| / (2a)$) guarantees exactness of every predictive output boundary value and
flux waveform. -/
theorem global_max_time_span_theorem_of_disjoint_nonadjacent {m : ℕ}
    (D : OverlapChain (m + 1)) {a T_start ΔT ΔT_pred : ℝ} {I_u : Set ℝ}
    {f_A f_B : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {pHat : Fin (m + 2) → ℝ → ℝ → ℝ}
    (hdisj : ∀ i j : Fin (m + 2), (i : ℕ) + 2 ≤ (j : ℕ) → D.XB i ≤ D.XA j)
    (ha : 0 < a) (hΔT_nonneg : 0 ≤ ΔT) (hΔT_pred : ΔT ≤ ΔT_pred)
    (hΔT_ov : ΔT ≤ (Finset.univ.inf' Finset.univ_nonempty D.adjOverlapWidth) / a)
    (hsubI : Icc T_start (T_start + ΔT_pred) ⊆ I_u) (hUI : UniqueDiffOn ℝ I_u)
    (hu : IsWave1DSolOn a I_u D.domain u)
    (huA : ∀ t ∈ Icc T_start (T_start + ΔT_pred), u t (D.XA 0) = f_A t)
    (huB : ∀ t ∈ Icc T_start (T_start + ΔT_pred), u t (D.XB (Fin.last (m + 1))) = f_B t)
    (hpHat : D.IsChainPredictiveSol a T_start ΔT_pred I_u f_A f_B u pHat) :
    ∀ i : Fin (m + 1), ∀ t ∈ Icc T_start (T_start + ΔT),
      pHat i.castSucc t (D.XA i.succ) = u t (D.XA i.succ) ∧
        spaceDerivWithin (D.subdomain i.castSucc) (pHat i.castSucc) t (D.XA i.succ) =
          spaceDerivWithin D.domain u t (D.XA i.succ) ∧
        pHat i.succ t (D.XB i.castSucc) = u t (D.XB i.castSucc) ∧
        spaceDerivWithin (D.subdomain i.succ) (pHat i.succ) t (D.XB i.castSucc) =
          spaceDerivWithin D.domain u t (D.XB i.castSucc) :=
  D.global_max_time_span_theorem_repaired ha hΔT_nonneg hΔT_pred
    (by rwa [D.chainSafeTimeSpan_eq_inf_adjOverlapWidth_of_disjoint a hdisj])
    hsubI hUI hu huA huB hpHat

/-- Updated $N$-subdomain family $p_i$ on `[T_start, T_start + ΔT]`: each $p_i$ solves the wave
equation on $\Omega_i$, matches the Cauchy data of `u` at `T_start`, satisfies `f_A` at `XA 0`
(for $i = 0$) and `f_B` at `XB (last n)` (for $i = n$), and takes its interior Neumann fluxes
from the adjacent predictive output waveforms $\hat p_{i+1}$ at $X_{iB}$ and $\hat p_{i-1}$ at
$X_{iA}$. -/
def IsChainUpdatedSol (a T_start ΔT : ℝ) (I_u : Set ℝ) (f_A f_B : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (pHat p : Fin (n + 1) → ℝ → ℝ → ℝ) : Prop :=
  let I_step := Icc T_start (T_start + ΔT)
  (∀ i : Fin (n + 1), IsWave1DSolOn a I_step (C.subdomain i) (p i)) ∧
    (∀ i : Fin (n + 1), ∀ x ∈ C.subdomain i, p i T_start x = u T_start x) ∧
    (∀ i : Fin (n + 1), ∀ x ∈ C.subdomain i,
      timeDerivWithin I_step (p i) T_start x = timeDerivWithin I_u u T_start x) ∧
    (∀ t ∈ I_step, p 0 t (C.XA 0) = f_A t) ∧
    (∀ t ∈ I_step, p (Fin.last n) t (C.XB (Fin.last n)) = f_B t) ∧
    (∀ i : Fin n, ∀ t ∈ I_step,
      spaceDerivWithin (C.subdomain i.castSucc) (p i.castSucc) t (C.XB i.castSucc) =
        spaceDerivWithin (C.subdomain i.succ) (pHat i.succ) t (C.XB i.castSucc)) ∧
    (∀ i : Fin n, ∀ t ∈ I_step,
      spaceDerivWithin (C.subdomain i.succ) (p i.succ) t (C.XA i.succ) =
        spaceDerivWithin (C.subdomain i.castSucc) (pHat i.castSucc) t (C.XA i.succ))

/-- Definitional unfolding of `IsChainUpdatedSol`. -/
theorem isChainUpdatedSol_def (a T_start ΔT : ℝ) (I_u : Set ℝ) (f_A f_B : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (pHat p : Fin (n + 1) → ℝ → ℝ → ℝ) :
    C.IsChainUpdatedSol a T_start ΔT I_u f_A f_B u pHat p =
      (let I_step := Icc T_start (T_start + ΔT)
       (∀ i : Fin (n + 1), IsWave1DSolOn a I_step (C.subdomain i) (p i)) ∧
         (∀ i : Fin (n + 1), ∀ x ∈ C.subdomain i, p i T_start x = u T_start x) ∧
         (∀ i : Fin (n + 1), ∀ x ∈ C.subdomain i,
           timeDerivWithin I_step (p i) T_start x = timeDerivWithin I_u u T_start x) ∧
         (∀ t ∈ I_step, p 0 t (C.XA 0) = f_A t) ∧
         (∀ t ∈ I_step, p (Fin.last n) t (C.XB (Fin.last n)) = f_B t) ∧
         (∀ i : Fin n, ∀ t ∈ I_step,
           spaceDerivWithin (C.subdomain i.castSucc) (p i.castSucc) t (C.XB i.castSucc) =
             spaceDerivWithin (C.subdomain i.succ) (pHat i.succ) t (C.XB i.castSucc)) ∧
         (∀ i : Fin n, ∀ t ∈ I_step,
           spaceDerivWithin (C.subdomain i.succ) (p i.succ) t (C.XA i.succ) =
             spaceDerivWithin (C.subdomain i.castSucc) (pHat i.castSucc) t (C.XA i.succ))) := by
  rfl

@[simp, grind =]
theorem isChainUpdatedSol_iff {a T_start ΔT : ℝ} {I_u : Set ℝ} {f_A f_B : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {pHat p : Fin (n + 1) → ℝ → ℝ → ℝ} :
    C.IsChainUpdatedSol a T_start ΔT I_u f_A f_B u pHat p ↔
      (∀ i : Fin (n + 1),
        IsWave1DSolOn a (Icc T_start (T_start + ΔT)) (C.subdomain i) (p i)) ∧
        (∀ i : Fin (n + 1), ∀ x ∈ C.subdomain i, p i T_start x = u T_start x) ∧
        (∀ i : Fin (n + 1), ∀ x ∈ C.subdomain i,
          timeDerivWithin (Icc T_start (T_start + ΔT)) (p i) T_start x =
            timeDerivWithin I_u u T_start x) ∧
        (∀ t ∈ Icc T_start (T_start + ΔT), p 0 t (C.XA 0) = f_A t) ∧
        (∀ t ∈ Icc T_start (T_start + ΔT),
          p (Fin.last n) t (C.XB (Fin.last n)) = f_B t) ∧
        (∀ i : Fin n, ∀ t ∈ Icc T_start (T_start + ΔT),
          spaceDerivWithin (C.subdomain i.castSucc) (p i.castSucc) t (C.XB i.castSucc) =
            spaceDerivWithin (C.subdomain i.succ) (pHat i.succ) t (C.XB i.castSucc)) ∧
        (∀ i : Fin n, ∀ t ∈ Icc T_start (T_start + ΔT),
          spaceDerivWithin (C.subdomain i.succ) (p i.succ) t (C.XA i.succ) =
            spaceDerivWithin (C.subdomain i.castSucc) (pHat i.castSucc) t (C.XA i.succ)) :=
  Iff.rfl

private lemma fin_eq_last_or_eq_castSucc (i : Fin (n + 1)) :
    i = Fin.last n ∨ ∃ j : Fin n, i = j.castSucc := by
  rcases eq_or_lt_of_le (Fin.le_last i) with h | hlt
  · exact Or.inl h
  · exact Or.inr ⟨⟨i.val, hlt⟩, Fin.ext rfl⟩

private lemma exists_mem_subdomain_of_mem_domain :
    ∀ {m : ℕ} (D : OverlapChain m) {x : ℝ}, x ∈ D.domain → ∃ i : Fin (m + 1), x ∈ D.subdomain i
  | 0, _, _, hx => ⟨0, hx⟩
  | m + 1, D, x, hx => by
      by_cases hle : x ≤ D.XB 0
      · exact ⟨0, hx.1, hle⟩
      · let D_tail : OverlapChain m :=
          { XA := fun i ↦ D.XA i.succ
            XB := fun i ↦ D.XB i.succ
            lt_sub := fun i ↦ D.lt_sub i.succ
            adj_overlap := fun i ↦ D.adj_overlap i.succ }
        have hx_tail : x ∈ D_tail.domain :=
          ⟨(D.adj_overlap 0).2.1.le.trans (le_of_not_ge hle), hx.2⟩
        obtain ⟨j, hj⟩ := exists_mem_subdomain_of_mem_domain D_tail hx_tail
        exact ⟨j.succ, hj⟩

/-- Exactness of the $N$-subdomain RSWR predict-select-update step: whenever
$0 \le \Delta T \le \Delta T_{\mathrm{pred}}$ and $\Delta T \le \mathrm{chainSafeTimeSpan}(a)$,
every updated subdomain solution $p_i$ equals $u$ on $\Omega_i$, its output fluxes match both
$\hat p_i$ and $u$, and the glued chain function `glueChainFun n C.XB p` reconstructs $u$ across
the entire spatial domain $\Omega$. -/
theorem chain_rswr_update_exact {a T_start ΔT ΔT_pred : ℝ} {I_u : Set ℝ}
    {f_A f_B : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {pHat p : Fin (n + 1) → ℝ → ℝ → ℝ}
    (ha : 0 < a) (hΔT_nonneg : 0 ≤ ΔT) (hΔT_pred : ΔT ≤ ΔT_pred)
    (hΔT_safe : ΔT ≤ C.chainSafeTimeSpan a)
    (hsubI : Icc T_start (T_start + ΔT_pred) ⊆ I_u) (hUI : UniqueDiffOn ℝ I_u)
    (hu : IsWave1DSolOn a I_u C.domain u)
    (huA : ∀ t ∈ Icc T_start (T_start + ΔT_pred), u t (C.XA 0) = f_A t)
    (huB : ∀ t ∈ Icc T_start (T_start + ΔT_pred), u t (C.XB (Fin.last n)) = f_B t)
    (hpHat : C.IsChainPredictiveSol a T_start ΔT_pred I_u f_A f_B u pHat)
    (hp : C.IsChainUpdatedSol a T_start ΔT I_u f_A f_B u pHat p) :
    (∀ i : Fin (n + 1), ∀ t ∈ Icc T_start (T_start + ΔT), ∀ x ∈ C.subdomain i,
        p i t x = u t x) ∧
      (∀ t ∈ Icc T_start (T_start + ΔT), ∀ x ∈ C.domain,
        glueChainFun n C.XB p t x = u t x) ∧
      (∀ i : Fin n, ∀ t ∈ Icc T_start (T_start + ΔT),
        spaceDerivWithin (C.subdomain i.castSucc) (p i.castSucc) t (C.XA i.succ) =
          spaceDerivWithin (C.subdomain i.castSucc) (pHat i.castSucc) t (C.XA i.succ) ∧
        spaceDerivWithin (C.subdomain i.succ) (p i.succ) t (C.XB i.castSucc) =
          spaceDerivWithin (C.subdomain i.succ) (pHat i.succ) t (C.XB i.castSucc)) := by
  have hpred_out := C.global_max_time_span_theorem_repaired ha hΔT_nonneg hΔT_pred hΔT_safe
    hsubI hUI hu huA huB hpHat
  rw [isChainUpdatedSol_iff] at hp
  have hsub_all : ∀ i : Fin (n + 1), ∀ t ∈ Icc T_start (T_start + ΔT),
      ∀ x ∈ C.subdomain i, p i t x = u t x := by
    intro i
    rcases eq_or_lt_of_le hΔT_nonneg with rfl | hΔT_pos
    · intro t ht x hx
      have ht_eq : t = T_start := le_antisymm (by linarith [ht.2]) ht.1
      subst ht_eq
      exact hp.2.1 i x hx
    · have hU_step : UniqueDiffOn ℝ (Icc T_start (T_start + ΔT)) :=
        uniqueDiffOn_Icc (by linarith)
      have hU_dom : UniqueDiffOn ℝ C.domain := uniqueDiffOn_Icc C.lt_dom
      have hU_sub : UniqueDiffOn ℝ (C.subdomain i) := uniqueDiffOn_Icc (C.lt_sub i)
      have h_step_pred : Icc T_start (T_start + ΔT) ⊆ Icc T_start (T_start + ΔT_pred) :=
        Icc_subset_Icc_right (by linarith)
      have h_step_u : Icc T_start (T_start + ΔT) ⊆ I_u := h_step_pred.trans hsubI
      have ht0_step : T_start ∈ Icc T_start (T_start + ΔT) := ⟨le_rfl, by linarith⟩
      have hu_step : IsWave1DSolOn a (Icc T_start (T_start + ΔT)) (C.subdomain i) u :=
        hu.mono hU_step hUI hU_sub hU_dom h_step_u (C.subdomain_subset_domain i)
      have hbc_left :
          (∀ t ∈ Icc T_start (T_start + ΔT), p i t (C.XA i) = u t (C.XA i)) ∨
            (∀ t ∈ Icc T_start (T_start + ΔT),
              spaceDerivWithin (C.subdomain i) (p i) t (C.XA i) =
                spaceDerivWithin (C.subdomain i) u t (C.XA i)) := by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact Or.inl fun τ hτ ↦ (hp.2.2.2.1 τ hτ).trans (huA τ (h_step_pred hτ)).symm
        · refine Or.inr fun τ hτ ↦ ?_
          rw [hp.2.2.2.2.2.2 j τ hτ, (hpred_out j τ hτ).2.1,
            spaceDerivWithin_mono hu.contDiffOn hU_sub hU_dom
              (C.subdomain_subset_domain j.succ) (h_step_u hτ) ⟨le_rfl, (C.lt_sub j.succ).le⟩]
      have hbc_right :
          (∀ t ∈ Icc T_start (T_start + ΔT), p i t (C.XB i) = u t (C.XB i)) ∨
            (∀ t ∈ Icc T_start (T_start + ΔT),
              spaceDerivWithin (C.subdomain i) (p i) t (C.XB i) =
                spaceDerivWithin (C.subdomain i) u t (C.XB i)) := by
        rcases fin_eq_last_or_eq_castSucc i with rfl | ⟨j, rfl⟩
        · exact Or.inl fun τ hτ ↦ (hp.2.2.2.2.1 τ hτ).trans (huB τ (h_step_pred hτ)).symm
        · refine Or.inr fun τ hτ ↦ ?_
          rw [hp.2.2.2.2.2.1 j τ hτ, (hpred_out j τ hτ).2.2.2,
            spaceDerivWithin_mono hu.contDiffOn hU_sub hU_dom
              (C.subdomain_subset_domain j.castSucc) (h_step_u hτ)
              ⟨(C.lt_sub j.castSucc).le, le_rfl⟩]
      intro t ht x hx
      exact eqOn_of_isWave1DSolOn_eq_bc (by linarith) (C.lt_sub i) (hp.1 i) hu_step
        (hp.2.1 i)
        (fun y hy ↦ by
          rw [hp.2.2.1 i y hy,
            timeDerivWithin_mono hu.contDiffOn hU_step hUI h_step_u ht0_step
              (C.subdomain_subset_domain i hy)])
        hbc_left hbc_right ht hx
  refine ⟨hsub_all, fun t ht x hx ↦ ?_, fun i t ht ↦ ?_⟩
  · obtain ⟨i, hxi⟩ := exists_mem_subdomain_of_mem_domain C hx
    have hov : ∀ j : Fin n, ∀ τ ∈ Icc T_start (T_start + ΔT),
        ∀ y ∈ Icc (C.XA j.succ) (C.XB j.castSucc),
          p j.castSucc τ y = p j.succ τ y := by
      intro j τ hτ y hy
      have hyL : y ∈ C.subdomain j.castSucc :=
        ⟨(C.adj_overlap j).1.le.trans hy.1, hy.2⟩
      have hyR : y ∈ C.subdomain j.succ :=
        ⟨hy.1, hy.2.trans (C.adj_overlap j).2.2.le⟩
      exact (hsub_all j.castSucc τ hτ y hyL).trans (hsub_all j.succ τ hτ y hyR).symm
    rw [glueChainFun_eq_of_mem n C.adj_overlap hov ht hxi]
    exact hsub_all i t ht x hxi
  · have h_step_u : Icc T_start (T_start + ΔT) ⊆ I_u :=
      (Icc_subset_Icc_right (by linarith)).trans hsubI
    have hU_dom : UniqueDiffOn ℝ C.domain := uniqueDiffOn_Icc C.lt_dom
    have hU_subL : UniqueDiffOn ℝ (C.subdomain i.castSucc) :=
      uniqueDiffOn_Icc (C.lt_sub i.castSucc)
    have hU_subR : UniqueDiffOn ℝ (C.subdomain i.succ) :=
      uniqueDiffOn_Icc (C.lt_sub i.succ)
    have hxR_mem : C.XA i.succ ∈ C.subdomain i.castSucc := C.rightOutputBoundary_mem_subdomain i
    have hxL_mem : C.XB i.castSucc ∈ C.subdomain i.succ := C.leftOutputBoundary_mem_subdomain i
    refine ⟨?_, ?_⟩
    · rw [spaceDerivWithin_congrOn hxR_mem (hsub_all i.castSucc t ht),
        spaceDerivWithin_mono hu.contDiffOn hU_subL hU_dom
          (C.subdomain_subset_domain i.castSucc) (h_step_u ht) hxR_mem,
        (hpred_out i t ht).2.1]
    · rw [spaceDerivWithin_congrOn hxL_mem (hsub_all i.succ t ht),
        spaceDerivWithin_mono hu.contDiffOn hU_subR hU_dom
          (C.subdomain_subset_domain i.succ) (h_step_u ht) hxL_mem,
        (hpred_out i t ht).2.2.2]

/-- Specialization of `chain_rswr_update_exact` to disjoint-non-adjacent chains: bounding
$\Delta T \le \min_i |O_{i,i+1}| / a$ (and in particular $\Delta T < \min_i |O_{i,i+1}| / (2a)$)
guarantees exactness of the $N$-subdomain updated solutions and their glued reconstruction. -/
theorem chain_rswr_update_exact_of_disjoint_nonadjacent {m : ℕ}
    (D : OverlapChain (m + 1)) {a T_start ΔT ΔT_pred : ℝ} {I_u : Set ℝ}
    {f_A f_B : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {pHat p : Fin (m + 2) → ℝ → ℝ → ℝ}
    (hdisj : ∀ i j : Fin (m + 2), (i : ℕ) + 2 ≤ (j : ℕ) → D.XB i ≤ D.XA j)
    (ha : 0 < a) (hΔT_nonneg : 0 ≤ ΔT) (hΔT_pred : ΔT ≤ ΔT_pred)
    (hΔT_ov : ΔT ≤ (Finset.univ.inf' Finset.univ_nonempty D.adjOverlapWidth) / a)
    (hsubI : Icc T_start (T_start + ΔT_pred) ⊆ I_u) (hUI : UniqueDiffOn ℝ I_u)
    (hu : IsWave1DSolOn a I_u D.domain u)
    (huA : ∀ t ∈ Icc T_start (T_start + ΔT_pred), u t (D.XA 0) = f_A t)
    (huB : ∀ t ∈ Icc T_start (T_start + ΔT_pred), u t (D.XB (Fin.last (m + 1))) = f_B t)
    (hpHat : D.IsChainPredictiveSol a T_start ΔT_pred I_u f_A f_B u pHat)
    (hp : D.IsChainUpdatedSol a T_start ΔT I_u f_A f_B u pHat p) :
    (∀ i : Fin (m + 2), ∀ t ∈ Icc T_start (T_start + ΔT), ∀ x ∈ D.subdomain i,
        p i t x = u t x) ∧
      (∀ t ∈ Icc T_start (T_start + ΔT), ∀ x ∈ D.domain,
        glueChainFun (m + 1) D.XB p t x = u t x) ∧
      (∀ i : Fin (m + 1), ∀ t ∈ Icc T_start (T_start + ΔT),
        spaceDerivWithin (D.subdomain i.castSucc) (p i.castSucc) t (D.XA i.succ) =
          spaceDerivWithin (D.subdomain i.castSucc) (pHat i.castSucc) t (D.XA i.succ) ∧
        spaceDerivWithin (D.subdomain i.succ) (p i.succ) t (D.XB i.castSucc) =
          spaceDerivWithin (D.subdomain i.succ) (pHat i.succ) t (D.XB i.castSucc)) :=
  D.chain_rswr_update_exact ha hΔT_nonneg hΔT_pred
    (by rwa [D.chainSafeTimeSpan_eq_inf_adjOverlapWidth_of_disjoint a hdisj])
    hsubI hUI hu huA huB hpHat hp

/-! ### 4. Concrete $N = 3$ Non-Vacuity Witnesses and Counterexamples -/

private lemma differentiable_posCube : Differentiable ℝ posCube :=
  fun s ↦ (hasDerivAt_posCube s).differentiableAt

/-- Concrete three-subdomain (`n = 2`) non-vacuity witness at `T_start = 0` on the
disjoint-non-adjacent chain $\Omega_0 = [0, 2]$, $\Omega_1 = [1/2, 4]$, $\Omega_2 = [3, 6]$ with
wave speed $a = 1$, step horizon $\Delta T = 1 = \mathrm{chainSafeTimeSpan}(1)$, and causal wave
$u(t, x) = \mathrm{posCube}(t - x)$: instantiates `IsChainPredictiveSol`, `IsChainUpdatedSol`,
`chain_rswr_update_exact`, and the empty non-adjacent intersection branch (`pairwiseTimeSpan = ⊤`)
with strictly nonzero output value `1 / 8`, strictly nonzero output flux `-3 / 4`, and strictly
nonzero updated middle-subdomain value `p 1 1 (1 / 2) = 1 / 8 ≠ 0 = pHat 1 1 (1 / 2)`. -/
theorem chain_rswr_update_nonvacuous_witness :
    ∃ (C : OverlapChain 2) (u : ℝ → ℝ → ℝ) (pHat p : Fin 3 → ℝ → ℝ → ℝ),
      C.XA = ![0, 1 / 2, 3] ∧ C.XB = ![2, 4, 6] ∧
      C.chainSafeTimeSpan 1 = 1 ∧
      C.pairwiseTimeSpan (C.literalPairwiseOverlapSpan 0 1 pHat) 0 2 = ⊤ ∧
      IsTrueSolutionOn 1 (C.XA 0) (C.XB (Fin.last 2)) (Icc 0 1) posCube 0 u ∧
      C.IsChainPredictiveSol 1 0 1 (Icc 0 1) posCube 0 u pHat ∧
      C.IsChainUpdatedSol 1 0 1 (Icc 0 1) posCube 0 u pHat p ∧
      (∀ i : Fin 3, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ C.subdomain i, p i t x = u t x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ C.domain, glueChainFun 2 C.XB p t x = u t x) ∧
      pHat 0 1 (C.XA 1) = 1 / 8 ∧
      spaceDerivWithin (C.subdomain 0) (pHat 0) 1 (C.XA 1) = -3 / 4 ∧
      p 1 1 (C.XA 1) = 1 / 8 ∧ pHat 1 1 (C.XA 1) = 0 := by
  let C : OverlapChain 2 :=
    { XA := ![0, 1 / 2, 3]
      XB := ![2, 4, 6]
      lt_sub := fun i ↦ by fin_cases i <;> norm_num
      adj_overlap := fun i ↦ by fin_cases i <;> norm_num }
  let u : ℝ → ℝ → ℝ := rightCausalWave 1 0 posCube
  let pHat : Fin 3 → ℝ → ℝ → ℝ := ![u, 0, 0]
  let p : Fin 3 → ℝ → ℝ → ℝ := ![u, u, u]
  have hUI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hUdom : UniqueDiffOn ℝ C.domain := uniqueDiffOn_Icc C.lt_dom
  have hUsub0 : UniqueDiffOn ℝ (C.subdomain 0) := uniqueDiffOn_Icc (C.lt_sub 0)
  have hUsub1 : UniqueDiffOn ℝ (C.subdomain 1) := uniqueDiffOn_Icc (C.lt_sub 1)
  have hUsub2 : UniqueDiffOn ℝ (C.subdomain 2) := uniqueDiffOn_Icc (C.lt_sub 2)
  have hpos_zero : ∀ s ≤ 0, posCube s = 0 := fun _ hs ↦ posCube_of_nonpos hs
  have hIeq : Icc (0 : ℝ) (0 + 1) = Icc 0 1 := by rw [zero_add]
  have hu_sol : IsWave1DSolOn 1 (Icc 0 1) C.domain u :=
    isWave1DSolOn_rightCausalWave contDiff_posCube hUI hUdom
  have hu_true : IsTrueSolutionOn 1 (C.XA 0) (C.XB (Fin.last 2)) (Icc 0 1) posCube 0 u := by
    rw [isTrueSolutionOn_iff]
    refine ⟨hu_sol,
      fun x hx ↦ rightCausalWave_zero_time hpos_zero 1 (by simpa [C] using hx.1),
      fun x hx ↦ timeDerivWithin_rightCausalWave_zero_time hpos_zero differentiable_posCube
        hUI ⟨le_rfl, zero_le_one⟩ (by simpa [C] using hx.1),
      fun t _ ↦ by
        change rightCausalWave 1 0 posCube t 0 = posCube t
        rw [rightCausalWave_self, one_mul],
      fun t ht ↦ by
        change rightCausalWave 1 0 posCube t 6 = 0
        exact rightCausalWave_eq_zero_of_le hpos_zero (by linarith [ht.2])⟩
  have hdisj : ∀ i j : Fin 3, (i : ℕ) + 2 ≤ (j : ℕ) → C.XB i ≤ C.XA j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [C] at hij ⊢; norm_num
  have hsafe : C.chainSafeTimeSpan 1 = 1 := by
    rw [C.chainSafeTimeSpan_eq_inf_adjOverlapWidth_of_disjoint 1 hdisj, div_one]
    refine le_antisymm ?_ ?_
    · exact (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans (by
        change (4 - 3 : ℝ) ≤ 1
        norm_num)
    · rw [Finset.le_inf'_iff]
      intro i _
      change (1 : ℝ) ≤ C.XB i.castSucc - C.XA i.succ
      fin_cases i <;> simp [C] <;> norm_num
  have hdisj02 : ¬ (C.subdomain 0 ∩ C.subdomain 2).Nonempty := by
    rintro ⟨x, hx0, hx2⟩
    have h1 : x ≤ 2 := hx0.2
    have h2 : 3 ≤ x := hx2.1
    linarith
  have htop02 : C.pairwiseTimeSpan (C.literalPairwiseOverlapSpan 0 1 pHat) 0 2 = ⊤ :=
    C.pairwiseTimeSpan_of_not_nonempty _ hdisj02
  have hpHat_sol : C.IsChainPredictiveSol 1 0 1 (Icc 0 1) posCube 0 u pHat := by
    rw [isChainPredictiveSol_iff, hIeq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact isWave1DSolOn_rightCausalWave contDiff_posCube hUI hUsub0
      · exact IsWave1DSolOn.zero 1 _ _
      · exact IsWave1DSolOn.zero 1 _ _
    · intro i x hx
      fin_cases i
      · rfl
      · exact ((isTrueSolutionOn_iff.mp hu_true).2.1 x (C.subdomain_subset_domain 1 hx)).symm
      · exact ((isTrueSolutionOn_iff.mp hu_true).2.1 x (C.subdomain_subset_domain 2 hx)).symm
    · intro i x hx
      fin_cases i
      · rfl
      · change timeDerivWithin (Icc 0 1) 0 0 x = timeDerivWithin (Icc 0 1) u 0 x
        rw [timeDerivWithin_zero,
          (isTrueSolutionOn_iff.mp hu_true).2.2.1 x (C.subdomain_subset_domain 1 hx)]
      · change timeDerivWithin (Icc 0 1) 0 0 x = timeDerivWithin (Icc 0 1) u 0 x
        rw [timeDerivWithin_zero,
          (isTrueSolutionOn_iff.mp hu_true).2.2.1 x (C.subdomain_subset_domain 2 hx)]
    · intro t _
      change rightCausalWave 1 0 posCube t 0 = posCube t
      rw [rightCausalWave_self, one_mul]
    · intro _ _
      rfl
    · intro i t ht
      fin_cases i
      · change spaceDerivWithin (C.subdomain 0) (rightCausalWave 1 0 posCube) t 2 = 0
        have hmem2 : (2 : ℝ) ∈ C.subdomain 0 := by
          change (2 : ℝ) ∈ Icc (0 : ℝ) 2
          norm_num
        rw [spaceDerivWithin_rightCausalWave differentiable_posCube hUsub0 t hmem2,
          deriv_posCube, max_eq_right (by linarith [ht.2])]
        norm_num
      · exact spaceDerivWithin_zero _ _ _
    · intro i t _
      fin_cases i <;> exact spaceDerivWithin_zero _ _ _
  have hp_sol : C.IsChainUpdatedSol 1 0 1 (Icc 0 1) posCube 0 u pHat p := by
    rw [isChainUpdatedSol_iff, hIeq]
    refine ⟨?_, fun i _ _ ↦ by fin_cases i <;> rfl, fun i _ _ ↦ by fin_cases i <;> rfl,
      fun t ht ↦ (isTrueSolutionOn_iff.mp hu_true).2.2.2.1 t ht,
      fun t ht ↦ (isTrueSolutionOn_iff.mp hu_true).2.2.2.2 t ht, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact isWave1DSolOn_rightCausalWave contDiff_posCube hUI hUsub0
      · exact isWave1DSolOn_rightCausalWave contDiff_posCube hUI hUsub1
      · exact isWave1DSolOn_rightCausalWave contDiff_posCube hUI hUsub2
    · intro i t ht
      fin_cases i
      · change spaceDerivWithin (C.subdomain 0) (rightCausalWave 1 0 posCube) t 2 =
          spaceDerivWithin (C.subdomain 1) 0 t 2
        have hmem2 : (2 : ℝ) ∈ C.subdomain 0 := by
          change (2 : ℝ) ∈ Icc (0 : ℝ) 2
          norm_num
        rw [spaceDerivWithin_zero,
          spaceDerivWithin_rightCausalWave differentiable_posCube hUsub0 t hmem2,
          deriv_posCube, max_eq_right (by linarith [ht.2])]
        norm_num
      · change spaceDerivWithin (C.subdomain 1) (rightCausalWave 1 0 posCube) t 4 =
          spaceDerivWithin (C.subdomain 2) 0 t 4
        have hmem4 : (4 : ℝ) ∈ C.subdomain 1 := by
          change (4 : ℝ) ∈ Icc (1 / 2 : ℝ) 4
          norm_num
        rw [spaceDerivWithin_zero,
          spaceDerivWithin_rightCausalWave differentiable_posCube hUsub1 t hmem4,
          deriv_posCube, max_eq_right (by linarith [ht.2])]
        norm_num
    · intro i t ht
      fin_cases i
      · change spaceDerivWithin (C.subdomain 1) u t (C.XA 1) =
          spaceDerivWithin (C.subdomain 0) u t (C.XA 1)
        have hmem1 : C.XA 1 ∈ C.subdomain 0 := C.rightOutputBoundary_mem_subdomain 0
        rw [spaceDerivWithin_mono hu_sol.contDiffOn hUsub1 hUdom (C.subdomain_subset_domain 1) ht
            ⟨le_rfl, (C.lt_sub 1).le⟩,
          spaceDerivWithin_mono hu_sol.contDiffOn hUsub0 hUdom (C.subdomain_subset_domain 0) ht
            hmem1]
      · change spaceDerivWithin (C.subdomain 2) (rightCausalWave 1 0 posCube) t 3 =
          spaceDerivWithin (C.subdomain 1) 0 t 3
        have hmem3 : (3 : ℝ) ∈ C.subdomain 2 := by
          change (3 : ℝ) ∈ Icc (3 : ℝ) 6
          norm_num
        rw [spaceDerivWithin_zero,
          spaceDerivWithin_rightCausalWave differentiable_posCube hUsub2 t hmem3,
          deriv_posCube, max_eq_right (by linarith [ht.2])]
        norm_num
  have hsubI : Icc (0 : ℝ) (0 + 1) ⊆ Icc 0 1 := by rw [hIeq]
  have hexact := C.chain_rswr_update_exact zero_lt_one zero_le_one le_rfl (by linarith)
    hsubI hUI hu_sol
    (fun t ht ↦ (isTrueSolutionOn_iff.mp hu_true).2.2.2.1 t (hsubI ht))
    (fun t ht ↦ (isTrueSolutionOn_iff.mp hu_true).2.2.2.2 t (hsubI ht))
    hpHat_sol hp_sol
  have hval : pHat 0 1 (C.XA 1) = 1 / 8 := by
    change rightCausalWave 1 0 posCube 1 (1 / 2) = 1 / 8
    rw [rightCausalWave_apply, posCube_of_nonneg (by norm_num)]
    norm_num
  have hflux : spaceDerivWithin (C.subdomain 0) (pHat 0) 1 (C.XA 1) = -3 / 4 := by
    change spaceDerivWithin (C.subdomain 0) (rightCausalWave 1 0 posCube) 1 (1 / 2) = -3 / 4
    have hmem_half : (1 / 2 : ℝ) ∈ C.subdomain 0 := by
      change (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 2
      norm_num
    rw [spaceDerivWithin_rightCausalWave differentiable_posCube hUsub0 1 hmem_half,
      deriv_posCube, max_eq_left (by norm_num)]
    norm_num
  refine ⟨C, u, pHat, p, rfl, rfl, hsafe, htop02, hu_true, hpHat_sol, hp_sol,
    fun i t ht x hx ↦ hexact.1 i t (hIeq.symm ▸ ht) x hx,
    fun t ht x hx ↦ hexact.2.1 t (hIeq.symm ▸ ht) x hx, hval, hflux, hval, rfl⟩

/-- Three-subdomain counterexample (`XA = ![0, 1, 6 / 5]`, `XB = ![5, 6, 7]`, $a = 1$,
$T_{\mathrm{start}} = 1$, $\Delta T_{\mathrm{pred}} = 1$) refuting the unguarded multi-subdomain
global maximum time-span claim: both the literal `literalGlobalMaxTimeSpan` (`= 1`) and the
half-overlap bound (`≥ 19 / 10`) strictly exceed $\Delta T = 1 / 2$, yet at
$t = 1 + 1 / 2 \in [1, 1 + 1]$ the predictive solution on the strictly interior middle subdomain
$\Omega_1 = [1, 6]$ disagrees with the true wave $u(t, x) = \mathrm{posCube}(t - x)$ in both value
and spatial derivative at its right-facing output boundary $X_{2A} = 6 / 5$ because the interior
left-endpoint separation $X_{2A} - X_{1A} = 1 / 5$ is smaller than $a \Delta T = 1 / 2$. -/
theorem chain_three_domain_separation_counterexample :
    ∃ (C : OverlapChain 2) (u : ℝ → ℝ → ℝ) (pHat : Fin 3 → ℝ → ℝ → ℝ),
      C.XA = ![0, 1, 6 / 5] ∧ C.XB = ![5, 6, 7] ∧
      ((1 / 2 : ℝ) : WithTop ℝ) <
        C.globalMaxTimeSpan (fun i j ↦ (min (C.XB i) (C.XB j) - max (C.XA i) (C.XA j)) / 2) ∧
      C.literalGlobalMaxTimeSpan 1 1 pHat = ((1 : ℝ) : WithTop ℝ) ∧
      ((1 / 2 : ℝ) : WithTop ℝ) < C.literalGlobalMaxTimeSpan 1 1 pHat ∧
      IsTrueSolutionOn 1 (C.XA 0) (C.XB (Fin.last 2)) (Icc 0 2) posCube 0 u ∧
      C.IsChainPredictiveSol 1 1 1 (Icc 0 2) posCube 0 u pHat ∧
      pHat 1 (1 + 1 / 2) (C.XA 2) ≠ u (1 + 1 / 2) (C.XA 2) ∧
      spaceDerivWithin (C.subdomain 1) (pHat 1) (1 + 1 / 2) (C.XA 2) ≠
        spaceDerivWithin C.domain u (1 + 1 / 2) (C.XA 2) := by
  let C : OverlapChain 2 :=
    { XA := ![0, 1, 6 / 5]
      XB := ![5, 6, 7]
      lt_sub := fun i ↦ by fin_cases i <;> norm_num
      adj_overlap := fun i ↦ by fin_cases i <;> norm_num }
  let u : ℝ → ℝ → ℝ := rightCausalWave 1 0 posCube
  let pHat : Fin 3 → ℝ → ℝ → ℝ := ![u, 0, 0]
  have hUI : UniqueDiffOn ℝ (Icc (0 : ℝ) 2) := uniqueDiffOn_Icc (by norm_num)
  have hU_pred : UniqueDiffOn ℝ (Icc (1 : ℝ) (1 + 1)) := uniqueDiffOn_Icc (by norm_num)
  have hU_dom : UniqueDiffOn ℝ C.domain := uniqueDiffOn_Icc C.lt_dom
  have hU_sub0 : UniqueDiffOn ℝ (C.subdomain 0) := uniqueDiffOn_Icc (C.lt_sub 0)
  have hpos_zero : ∀ s ≤ 0, posCube s = 0 := fun _ hs ↦ posCube_of_nonpos hs
  have hu_sol : IsWave1DSolOn 1 (Icc 0 2) C.domain u :=
    isWave1DSolOn_rightCausalWave contDiff_posCube hUI hU_dom
  have hu_true : IsTrueSolutionOn 1 (C.XA 0) (C.XB (Fin.last 2)) (Icc 0 2) posCube 0 u := by
    rw [isTrueSolutionOn_iff]
    refine ⟨hu_sol,
      fun x hx ↦ rightCausalWave_zero_time hpos_zero 1 (by simpa [C] using hx.1),
      fun x hx ↦ timeDerivWithin_rightCausalWave_zero_time hpos_zero differentiable_posCube
        hUI ⟨le_rfl, by norm_num⟩ (by simpa [C] using hx.1),
      fun t _ ↦ ?_, fun t ht ↦ ?_⟩
    · change rightCausalWave 1 0 posCube t 0 = posCube t
      rw [rightCausalWave_self, one_mul]
    · change rightCausalWave 1 0 posCube t 7 = 0
      exact rightCausalWave_eq_zero_of_le hpos_zero (by linarith [ht.2])
  have hsub_pred : Icc (1 : ℝ) (1 + 1) ⊆ Icc (0 : ℝ) 2 := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpHat_sol : C.IsChainPredictiveSol 1 1 1 (Icc 0 2) posCube 0 u pHat := by
    rw [isChainPredictiveSol_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact isWave1DSolOn_rightCausalWave contDiff_posCube hU_pred hU_sub0
      · exact IsWave1DSolOn.zero 1 _ _
      · exact IsWave1DSolOn.zero 1 _ _
    · intro i x hx
      fin_cases i
      · rfl
      · symm
        have hx' : x ∈ Icc (1 : ℝ) 6 := hx
        exact rightCausalWave_eq_zero_of_le hpos_zero (by linarith [hx'.1])
      · symm
        have hx' : x ∈ Icc (6 / 5 : ℝ) 7 := hx
        exact rightCausalWave_eq_zero_of_le hpos_zero (by linarith [hx'.1])
    · intro i x hx
      fin_cases i
      · exact timeDerivWithin_mono hu_sol.contDiffOn hU_pred hUI hsub_pred
          ⟨le_rfl, by norm_num⟩ (C.subdomain_subset_domain 0 hx)
      · change timeDerivWithin (Icc 1 (1 + 1)) 0 1 x = timeDerivWithin (Icc 0 2) u 1 x
        rw [timeDerivWithin_zero]
        symm
        have hx' : x ∈ Icc (1 : ℝ) 6 := hx
        rw [timeDerivWithin_rightCausalWave differentiable_posCube hUI ⟨by norm_num, by norm_num⟩
            x, deriv_posCube, max_eq_right (by linarith [hx'.1])]
        norm_num
      · change timeDerivWithin (Icc 1 (1 + 1)) 0 1 x = timeDerivWithin (Icc 0 2) u 1 x
        rw [timeDerivWithin_zero]
        symm
        have hx' : x ∈ Icc (6 / 5 : ℝ) 7 := hx
        rw [timeDerivWithin_rightCausalWave differentiable_posCube hUI ⟨by norm_num, by norm_num⟩
            x, deriv_posCube, max_eq_right (by linarith [hx'.1])]
        norm_num
    · intro t _
      change rightCausalWave 1 0 posCube t 0 = posCube t
      rw [rightCausalWave_self, one_mul]
    · intro _ _
      rfl
    · intro i t ht
      fin_cases i
      · change spaceDerivWithin (C.subdomain 0) (rightCausalWave 1 0 posCube) t 5 = 0
        have hmem5 : (5 : ℝ) ∈ C.subdomain 0 := by
          change (5 : ℝ) ∈ Icc (0 : ℝ) 5
          norm_num
        rw [spaceDerivWithin_rightCausalWave differentiable_posCube hU_sub0 t hmem5,
          deriv_posCube, max_eq_right (by linarith [ht.2])]
        norm_num
      · exact spaceDerivWithin_zero _ _ _
    · intro i t _
      fin_cases i <;> exact spaceDerivWithin_zero _ _ _
  have hspan :
      ((1 / 2 : ℝ) : WithTop ℝ) <
        C.globalMaxTimeSpan (fun i j ↦ (min (C.XB i) (C.XB j) - max (C.XA i) (C.XA j)) / 2) := by
    have hle : ((19 / 10 : ℝ) : WithTop ℝ) ≤
        C.globalMaxTimeSpan (fun i j ↦ (min (C.XB i) (C.XB j) - max (C.XA i) (C.XA j)) / 2) := by
      rw [le_globalMaxTimeSpan_iff]
      intro i j _
      by_cases hne : (C.subdomain i ∩ C.subdomain j).Nonempty
      · rw [C.pairwiseTimeSpan_of_nonempty _ hne]
        refine WithTop.coe_le_coe.mpr ?_
        fin_cases i <;> fin_cases j <;> simp [C] <;> norm_num
      · rw [C.pairwiseTimeSpan_of_not_nonempty _ hne]
        exact le_top
    exact (WithTop.coe_lt_coe.mpr (by norm_num : (1 / 2 : ℝ) < 19 / 10)).trans_le hle
  have h5_zero : ∀ i : Fin 3, ∀ t ∈ Icc (1 : ℝ) (1 + 1), pHat i t 5 = 0 := by
    intro i t ht
    fin_cases i
    · exact rightCausalWave_eq_zero_of_le hpos_zero (by linarith [ht.2])
    · rfl
    · rfl
  have h5_mem : ∀ i : Fin 3, (5 : ℝ) ∈ C.subdomain i := by
    intro i
    change (5 : ℝ) ∈ Icc (C.XA i) (C.XB i)
    fin_cases i <;> simp [C] <;> norm_num
  have hpHat_init : ∀ i : Fin 3, ∀ x ∈ C.subdomain i, pHat i 1 x = u 1 x :=
    (C.isChainPredictiveSol_iff.mp hpHat_sol).2.1
  have hpair_eq_one : ∀ i j : Fin 3, C.literalPairwiseOverlapSpan 1 1 pHat i j = 1 := by
    intro i j
    rw [literalPairwiseOverlapSpan_def]
    have hne :
        (maxPointTimeSpan 1 1 (pHat i) (pHat j) '' (C.subdomain i ∩ C.subdomain j)).Nonempty :=
      ⟨_, 5, ⟨h5_mem i, h5_mem j⟩, rfl⟩
    have hbdd : BddAbove
        (maxPointTimeSpan 1 1 (pHat i) (pHat j) '' (C.subdomain i ∩ C.subdomain j)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hx0 : pHat i 1 x = pHat j 1 x := by
        rw [hpHat_init i x hx.1, hpHat_init j x hx.2]
      exact maxPointTimeSpan_le_pred zero_le_one hx0
    refine le_antisymm (csSup_le hne fun _ hy ↦ ?_) ?_
    · rcases hy with ⟨x, hx, rfl⟩
      have hx0 : pHat i 1 x = pHat j 1 x := by
        rw [hpHat_init i x hx.1, hpHat_init j x hx.2]
      exact maxPointTimeSpan_le_pred zero_le_one hx0
    · have h1_mem : (1 : ℝ) ∈ pointAgreementSpans 1 1 (pHat i) (pHat j) 5 :=
        mem_pointAgreementSpans_iff.mpr ⟨⟨zero_le_one, le_rfl⟩,
          fun t ht ↦ by rw [h5_zero i t ht, h5_zero j t ht]⟩
      exact (le_maxPointTimeSpan h1_mem).trans (le_csSup hbdd ⟨5, ⟨h5_mem i, h5_mem j⟩, rfl⟩)
  have hlit_eq : C.literalGlobalMaxTimeSpan 1 1 pHat = ((1 : ℝ) : WithTop ℝ) := by
    rw [literalGlobalMaxTimeSpan_def]
    refine le_antisymm ?_ ?_
    · have h01 : (0 : Fin 3) ≠ 1 := by decide
      have hle := C.globalMaxTimeSpan_le_pairwiseTimeSpan
        (C.literalPairwiseOverlapSpan 1 1 pHat) h01
      rw [C.pairwiseTimeSpan_of_nonempty _ ⟨5, h5_mem 0, h5_mem 1⟩, hpair_eq_one 0 1] at hle
      exact hle
    · rw [le_globalMaxTimeSpan_iff]
      intro i j _
      rw [C.pairwiseTimeSpan_of_nonempty _ ⟨5, h5_mem i, h5_mem j⟩, hpair_eq_one i j]
  have hlit_gt : ((1 / 2 : ℝ) : WithTop ℝ) < C.literalGlobalMaxTimeSpan 1 1 pHat := by
    rw [hlit_eq]
    exact WithTop.coe_lt_coe.mpr (by norm_num)
  refine ⟨C, u, pHat, rfl, rfl, hspan, hlit_eq, hlit_gt, hu_true, hpHat_sol, ?_, ?_⟩
  · change (0 : ℝ) ≠ rightCausalWave 1 0 posCube (1 + 1 / 2) (6 / 5)
    rw [rightCausalWave_apply, posCube_of_nonneg (by norm_num)]
    norm_num
  · change spaceDerivWithin (C.subdomain 1) 0 (1 + 1 / 2) (6 / 5) ≠
      spaceDerivWithin C.domain (rightCausalWave 1 0 posCube) (1 + 1 / 2) (6 / 5)
    have hmem_dom : (6 / 5 : ℝ) ∈ C.domain := by
      change (6 / 5 : ℝ) ∈ Icc (0 : ℝ) 7
      norm_num
    rw [spaceDerivWithin_zero,
      spaceDerivWithin_rightCausalWave differentiable_posCube hU_dom (1 + 1 / 2) hmem_dom,
      deriv_posCube, max_eq_left (by norm_num)]
    norm_num

/-- Concrete disjoint-non-adjacent three-subdomain (`n = 2`) witness (`XA = ![0, 3, 5]`,
`XB = ![4, 6, 9]`, $\Omega_0 \cap \Omega_2 = \emptyset$) exercising the `= ⊤` branch of
`pairwiseTimeSpan` and showing that `literalGlobalMaxTimeSpan` (`= 4`) can strictly exceed both
the exact safety bound `chainSafeTimeSpan 1 = 1` and the half-overlap transit time `1 / 2` even
under nonzero $C^2$ boundary forcing `posCube`. -/
theorem chain_disjoint_literal_span_witness :
    ∃ (C : OverlapChain 2) (u : ℝ → ℝ → ℝ) (pHat : Fin 3 → ℝ → ℝ → ℝ),
      C.XA = ![0, 3, 5] ∧ C.XB = ![4, 6, 9] ∧
      C.chainSafeTimeSpan 1 = 1 ∧
      C.pairwiseTimeSpan (C.literalPairwiseOverlapSpan 0 4 pHat) 0 2 = ⊤ ∧
      IsTrueSolutionOn 1 (C.XA 0) (C.XB (Fin.last 2)) (Icc 0 4) posCube 0 u ∧
      C.IsChainPredictiveSol 1 0 4 (Icc 0 4) posCube 0 u pHat ∧
      C.literalGlobalMaxTimeSpan 0 4 pHat = ((4 : ℝ) : WithTop ℝ) ∧
      ((C.chainSafeTimeSpan 1 : ℝ) : WithTop ℝ) < C.literalGlobalMaxTimeSpan 0 4 pHat := by
  let C : OverlapChain 2 :=
    { XA := ![0, 3, 5]
      XB := ![4, 6, 9]
      lt_sub := fun i ↦ by fin_cases i <;> norm_num
      adj_overlap := fun i ↦ by fin_cases i <;> norm_num }
  let u : ℝ → ℝ → ℝ := rightCausalWave 1 0 posCube
  let pHat : Fin 3 → ℝ → ℝ → ℝ := ![u, 0, 0]
  have hUI : UniqueDiffOn ℝ (Icc (0 : ℝ) 4) := uniqueDiffOn_Icc (by norm_num)
  have hUdom : UniqueDiffOn ℝ C.domain := uniqueDiffOn_Icc C.lt_dom
  have hUsub0 : UniqueDiffOn ℝ (C.subdomain 0) := uniqueDiffOn_Icc (C.lt_sub 0)
  have hpos_zero : ∀ s ≤ 0, posCube s = 0 := fun _ hs ↦ posCube_of_nonpos hs
  have hIeq : Icc (0 : ℝ) (0 + 4) = Icc 0 4 := by rw [zero_add]
  have hu_sol : IsWave1DSolOn 1 (Icc 0 4) C.domain u :=
    isWave1DSolOn_rightCausalWave contDiff_posCube hUI hUdom
  have hu_true : IsTrueSolutionOn 1 (C.XA 0) (C.XB (Fin.last 2)) (Icc 0 4) posCube 0 u := by
    rw [isTrueSolutionOn_iff]
    refine ⟨hu_sol,
      fun x hx ↦ rightCausalWave_zero_time hpos_zero 1 (by simpa [C] using hx.1),
      fun x hx ↦ timeDerivWithin_rightCausalWave_zero_time hpos_zero differentiable_posCube
        hUI ⟨le_rfl, by norm_num⟩ (by simpa [C] using hx.1),
      fun t _ ↦ by
        change rightCausalWave 1 0 posCube t 0 = posCube t
        rw [rightCausalWave_self, one_mul],
      fun t ht ↦ by
        change rightCausalWave 1 0 posCube t 9 = 0
        exact rightCausalWave_eq_zero_of_le hpos_zero (by linarith [ht.2])⟩
  have hdisj : ∀ i j : Fin 3, (i : ℕ) + 2 ≤ (j : ℕ) → C.XB i ≤ C.XA j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [C] at hij ⊢; norm_num
  have hsafe : C.chainSafeTimeSpan 1 = 1 := by
    rw [C.chainSafeTimeSpan_eq_inf_adjOverlapWidth_of_disjoint 1 hdisj, div_one]
    refine le_antisymm ?_ ?_
    · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans (by
        change (4 - 3 : ℝ) ≤ 1
        norm_num)
    · rw [Finset.le_inf'_iff]
      intro i _
      change (1 : ℝ) ≤ C.XB i.castSucc - C.XA i.succ
      fin_cases i <;> simp [C] <;> norm_num
  have hdisj02 : ¬ (C.subdomain 0 ∩ C.subdomain 2).Nonempty := by
    rintro ⟨x, hx0, hx2⟩
    have h1 : x ≤ 4 := hx0.2
    have h2 : 5 ≤ x := hx2.1
    linarith
  have htop02 : C.pairwiseTimeSpan (C.literalPairwiseOverlapSpan 0 4 pHat) 0 2 = ⊤ :=
    C.pairwiseTimeSpan_of_not_nonempty _ hdisj02
  have hpHat_sol : C.IsChainPredictiveSol 1 0 4 (Icc 0 4) posCube 0 u pHat := by
    rw [isChainPredictiveSol_iff, hIeq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact isWave1DSolOn_rightCausalWave contDiff_posCube hUI hUsub0
      · exact IsWave1DSolOn.zero 1 _ _
      · exact IsWave1DSolOn.zero 1 _ _
    · intro i x hx
      fin_cases i
      · rfl
      · exact ((isTrueSolutionOn_iff.mp hu_true).2.1 x (C.subdomain_subset_domain 1 hx)).symm
      · exact ((isTrueSolutionOn_iff.mp hu_true).2.1 x (C.subdomain_subset_domain 2 hx)).symm
    · intro i x hx
      fin_cases i
      · rfl
      · change timeDerivWithin (Icc 0 4) 0 0 x = timeDerivWithin (Icc 0 4) u 0 x
        rw [timeDerivWithin_zero,
          (isTrueSolutionOn_iff.mp hu_true).2.2.1 x (C.subdomain_subset_domain 1 hx)]
      · change timeDerivWithin (Icc 0 4) 0 0 x = timeDerivWithin (Icc 0 4) u 0 x
        rw [timeDerivWithin_zero,
          (isTrueSolutionOn_iff.mp hu_true).2.2.1 x (C.subdomain_subset_domain 2 hx)]
    · intro t _
      change rightCausalWave 1 0 posCube t 0 = posCube t
      rw [rightCausalWave_self, one_mul]
    · intro _ _
      rfl
    · intro i t ht
      fin_cases i
      · change spaceDerivWithin (C.subdomain 0) (rightCausalWave 1 0 posCube) t 4 = 0
        have hmem4 : (4 : ℝ) ∈ C.subdomain 0 := by
          change (4 : ℝ) ∈ Icc (0 : ℝ) 4
          norm_num
        rw [spaceDerivWithin_rightCausalWave differentiable_posCube hUsub0 t hmem4,
          deriv_posCube, max_eq_right (by linarith [ht.2])]
        norm_num
      · exact spaceDerivWithin_zero _ _ _
    · intro i t _
      fin_cases i <;> exact spaceDerivWithin_zero _ _ _
  have hpHat_init : ∀ i : Fin 3, ∀ x ∈ C.subdomain i, pHat i 0 x = u 0 x :=
    (C.isChainPredictiveSol_iff.mp hpHat_sol).2.1
  have h4_mem0 : (4 : ℝ) ∈ C.subdomain 0 := by
    change (4 : ℝ) ∈ Icc (0 : ℝ) 4
    norm_num
  have h4_mem1 : (4 : ℝ) ∈ C.subdomain 1 := by
    change (4 : ℝ) ∈ Icc (3 : ℝ) 6
    norm_num
  have h5_mem1 : (5 : ℝ) ∈ C.subdomain 1 := by
    change (5 : ℝ) ∈ Icc (3 : ℝ) 6
    norm_num
  have h5_mem2 : (5 : ℝ) ∈ C.subdomain 2 := by
    change (5 : ℝ) ∈ Icc (5 : ℝ) 9
    norm_num
  have hpair_ge_four : ∀ i j : Fin 3, (C.subdomain i ∩ C.subdomain j).Nonempty →
      C.literalPairwiseOverlapSpan 0 4 pHat i j = 4 := by
    intro i j hne
    rw [literalPairwiseOverlapSpan_def]
    have hbdd : BddAbove
        (maxPointTimeSpan 0 4 (pHat i) (pHat j) '' (C.subdomain i ∩ C.subdomain j)) := by
      refine ⟨4, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hx0 : pHat i 0 x = pHat j 0 x := by
        rw [hpHat_init i x hx.1, hpHat_init j x hx.2]
      exact maxPointTimeSpan_le_pred (by norm_num) hx0
    refine le_antisymm (csSup_le (hne.image _) fun _ hy ↦ ?_) ?_
    · rcases hy with ⟨x, hx, rfl⟩
      have hx0 : pHat i 0 x = pHat j 0 x := by
        rw [hpHat_init i x hx.1, hpHat_init j x hx.2]
      exact maxPointTimeSpan_le_pred (by norm_num) hx0
    · obtain ⟨x₀, hx₀, hagree⟩ : ∃ x₀ ∈ C.subdomain i ∩ C.subdomain j,
          ∀ t ∈ Icc (0 : ℝ) (0 + 4), pHat i t x₀ = pHat j t x₀ := by
        fin_cases i <;> fin_cases j
        · exact ⟨4, ⟨h4_mem0, h4_mem0⟩, fun _ _ ↦ rfl⟩
        · refine ⟨4, ⟨h4_mem0, h4_mem1⟩, fun t ht ↦ ?_⟩
          exact rightCausalWave_eq_zero_of_le hpos_zero (by linarith [ht.2])
        · exact (hdisj02 hne).elim
        · refine ⟨4, ⟨h4_mem1, h4_mem0⟩, fun t ht ↦ ?_⟩
          exact (rightCausalWave_eq_zero_of_le hpos_zero (by linarith [ht.2])).symm
        · exact ⟨5, ⟨h5_mem1, h5_mem1⟩, fun _ _ ↦ rfl⟩
        · exact ⟨5, ⟨h5_mem1, h5_mem2⟩, fun _ _ ↦ rfl⟩
        · exact (hdisj02 (by rwa [inter_comm])).elim
        · exact ⟨5, ⟨h5_mem2, h5_mem1⟩, fun _ _ ↦ rfl⟩
        · exact ⟨5, ⟨h5_mem2, h5_mem2⟩, fun _ _ ↦ rfl⟩
      have h4_mem : (4 : ℝ) ∈ pointAgreementSpans 0 4 (pHat i) (pHat j) x₀ :=
        mem_pointAgreementSpans_iff.mpr ⟨⟨by norm_num, le_rfl⟩, hagree⟩
      exact (le_maxPointTimeSpan h4_mem).trans (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
  have hlit_eq : C.literalGlobalMaxTimeSpan 0 4 pHat = ((4 : ℝ) : WithTop ℝ) := by
    rw [literalGlobalMaxTimeSpan_def]
    refine le_antisymm ?_ ?_
    · have h01 : (0 : Fin 3) ≠ 1 := by decide
      have hne01 : (C.subdomain 0 ∩ C.subdomain 1).Nonempty := ⟨4, h4_mem0, h4_mem1⟩
      have hle := C.globalMaxTimeSpan_le_pairwiseTimeSpan
        (C.literalPairwiseOverlapSpan 0 4 pHat) h01
      rw [C.pairwiseTimeSpan_of_nonempty _ hne01, hpair_ge_four 0 1 hne01] at hle
      exact hle
    · rw [le_globalMaxTimeSpan_iff]
      intro i j _
      by_cases hne : (C.subdomain i ∩ C.subdomain j).Nonempty
      · rw [C.pairwiseTimeSpan_of_nonempty _ hne, hpair_ge_four i j hne]
      · rw [C.pairwiseTimeSpan_of_not_nonempty _ hne]
        exact le_top
  refine ⟨C, u, pHat, rfl, rfl, hsafe, htop02, hu_true, hpHat_sol, hlit_eq, ?_⟩
  rw [hsafe, hlit_eq]
  exact WithTop.coe_lt_coe.mpr (by norm_num)

end OverlapChain

end Papers.arxiv_2203_10477
