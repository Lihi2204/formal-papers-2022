module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eve Vidalis, "A Combinatorial Proof of
   Buryak-Feigin-Nakajima", arXiv:2208.09310v2, https://arxiv.org/abs/2208.09310, DOI:
   https://doi.org/10.37236/11489. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Discrete
public import Papers.arxiv_2208_09310.AbacusCore

import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.Tactic.IntervalCases

/-!
# Part Multiplicities, Multiplicity-Restricted Shapes, and the Walsh–Warnaar Map $G_c$

Formalizes the combinatorial bijections of §2.3 ("The map $G_c$") of Eve Vidalis, *A Combinatorial
Proof of Buryak-Feigin-Nakajima* (`arXiv:2208.09310v2`): part multiplicities $m_d(\lambda)$, the
multiplicity-quotient statistic $\lambda^{c*}_\square$, the class $K_c$ of $c$-regular shapes, and
the Walsh–Warnaar bijection $G_c : \mathrm{Par} \xrightarrow{\sim} \mathrm{Par} \times K_c$ together
with its $c$-core-preserving restriction to $\mathrm{Par}^c_\mu$.

## Main declarations

- `partMult`, `partMult_eq_card_filter_rowLen`, `partMult_eq_colLen_sub`,
  `eq_of_forall_partMult_eq`: part multiplicities $m_d(\lambda)$, row/column characterizations, and
  multiplicity extensionality.
- `divCParts`, `summable_partMult_div`, `tsum_partMult_div_eq_divCParts`, `divCParts_one`,
  `divCParts_eq_card_cells_armLength_zero_dvd_legLength_succ`, `divCParts_example_three`:
  the statistic $\lambda^{c*}_\square = \sum_{d \ge 1} \lfloor m_d(\lambda) / c \rfloor$, its
  infinite-series and boundary-cell characterizations, and the worked $c = 3$ example.
- `IsCRestricted`, `instDecidableIsCRestricted`, `isCRestricted_iff_forall_partMult_lt`,
  `isCRestricted_ofPartition_iff`: the class $K_c = \{\lambda \in \mathrm{Par} :
  \lambda^{c*}_\square = 0\}$.
- `glaisherMapGc`, `partMult_glaisherMapGc_fst`, `partMult_glaisherMapGc_snd`,
  `partMult_glaisherMapGc_symm`, `card_eq_mul_card_glaisherMapGc_fst_add_snd`,
  `divCParts_eq_colLen_glaisherMapGc_fst`, `glaisherMapGc_example_three`: the bijection $G_c$,
  weight decomposition, and $c = 3$ example.
- `cCore_glaisherMapGc_snd`, `isCCoreOf_glaisherMapGc_snd_iff`, `isCCoreOf_of_glaisherMapGc_eq`,
  `glaisherMapGcCore`, `isCore_hookThree_and_divCParts_witness`: $c$-core preservation under $G_c$
  and restricted bijection on $\mathrm{Par}^c_\mu$.

## Source correspondence (`A_Combinatorial_Proof_of_Buryak-Feigin-Nakajima.tex`, §2.3)

- Statistic $\lambda^{c*}_\square$ & Example (921–930): `partMult`, `divCParts`,
  `summable_partMult_div`, `tsum_partMult_div_eq_divCParts`,
  `divCParts_eq_card_cells_armLength_zero_dvd_legLength_succ`, `divCParts_example_three`,
  `IsCRestricted`, `isCRestricted_iff_forall_partMult_lt`.
- Def "The map $G_c$" (932–940) & Example / Figure `G3 figure` (944–1003): `glaisherMapGc`,
  `partMult_glaisherMapGc_fst`, `partMult_glaisherMapGc_snd`,
  `partMult_glaisherMapGc_snd_eq_sub`, `partMult_glaisherMapGc_symm`, `glaisherMapGc_example_three`.
- Prop `Glaisherrefinestocores` (1008–1016): `cCore_glaisherMapGc_snd`,
  `isCCoreOf_glaisherMapGc_snd_iff`, `isCCoreOf_of_glaisherMapGc_eq`, `glaisherMapGcCore`,
  `isCore_hookThree_and_divCParts_witness`.

-/

public section
open scoped BigOperators Finset

namespace Papers.arxiv_2208_09310
open YoungDiagram

/-! ### Part multiplicities $m_d(\lambda)$, statistic $\lambda^{c*}_\square$, and $K_c$ -/

/-- Multiplicity $m_d(\lambda)$ of parts of size `d` in the Young diagram `lam` (`0` at `d = 0`). -/
def partMult (d : ℕ) (lam : YoungDiagram) : ℕ :=
  if d = 0 then 0 else (TauCeti.shapePartition lam).parts.count d

theorem partMult_def (d : ℕ) (lam : YoungDiagram) :
    partMult d lam = if d = 0 then 0 else (TauCeti.shapePartition lam).parts.count d := by rfl

@[simp, grind =] theorem partMult_zero (lam : YoungDiagram) : partMult 0 lam = 0 := by rfl

/-- For `0 < d`, `lam.partMult d` counts occurrences of `d` in
`(TauCeti.shapePartition lam).parts`. -/
theorem partMult_of_pos {d : ℕ} (hd : 0 < d) (lam : YoungDiagram) :
    partMult d lam = (TauCeti.shapePartition lam).parts.count d :=
  ite_eq_right hd.ne'

@[simp, grind =] theorem partMult_bot (d : ℕ) : partMult d (⊥ : YoungDiagram) = 0 := by
  rw [partMult_def]
  split_ifs
  · rfl
  · have hnil : (⊥ : YoungDiagram).rowLens = [] :=
      List.eq_nil_of_length_eq_zero (by rw [length_rowLens, colLen_bot])
    rw [TauCeti.shapePartition_parts, hnil]; rfl

@[simp, grind =] theorem partMult_ofPartition {n : ℕ} (p : n.Partition) (d : ℕ) :
    partMult d (ofPartition p) = p.parts.count d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact (Multiset.count_eq_zero.mpr fun h0 ↦ (p.parts_pos h0).ne' rfl).symm
  · rw [partMult_of_pos hd, TauCeti.shapePartition_parts, rowLens_ofPartition_eq_sort_parts,
      Multiset.sort_eq]

private theorem partMult_ofRowLens {w : List ℕ} {hw : w.SortedGE} (hpos : ∀ x ∈ w, 0 < x)
    (d : ℕ) : partMult d (ofRowLens w hw) = w.count d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact (List.count_eq_zero.mpr fun h0 ↦ (hpos 0 h0).ne' rfl).symm
  · rw [partMult_of_pos hd, TauCeti.shapePartition_parts, rowLens_ofRowLens_eq_self hpos,
      Multiset.coe_count]

private theorem rowLen_ofRowLens_getD {w : List ℕ} {hw : w.SortedGE} (hpos : ∀ x ∈ w, 0 < x)
    (i : ℕ) : (ofRowLens w hw).rowLen i = w.getD i 0 := by
  rw [← getD_rowLens, rowLens_ofRowLens_eq_self hpos]

/-- For `0 < d`, the rows of `lam` of length `d` form the contiguous interval
`Finset.Ico (lam.colLen d) (lam.colLen (d - 1))`. -/
theorem filter_rowLen_eq_Ico_colLen {d : ℕ} (hd : 0 < d) (lam : YoungDiagram) :
    {i ∈ Finset.range (lam.colLen 0) | lam.rowLen i = d} =
      Finset.Ico (lam.colLen d) (lam.colLen (d - 1)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  refine ⟨fun ⟨_, hi⟩ ↦ ⟨not_lt.mp fun hlt ↦ ?_,
      mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega))⟩, fun ⟨hge, hlt⟩ ↦ ?_⟩
  · have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hlt); omega
  · have hrow_ge : d - 1 < lam.rowLen i := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hlt)
    have hrow_le : ¬ d < lam.rowLen i :=
      fun hr ↦ (not_lt.mpr hge) (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hr))
    exact ⟨hlt.trans_le (lam.colLen_anti 0 (d - 1) (Nat.zero_le _)), by omega⟩

/-- For `0 < d`, `lam.partMult d` equals the number of rows `i < lam.colLen 0` with
`lam.rowLen i = d`. -/
theorem partMult_eq_card_filter_rowLen {d : ℕ} (hd : 0 < d) (lam : YoungDiagram) :
    partMult d lam = #{i ∈ Finset.range (lam.colLen 0) | lam.rowLen i = d} := by
  rw [partMult_of_pos hd, TauCeti.shapePartition_parts, Multiset.count_eq_card_filter_eq,
    lam.card_filter_coe_rowLens]
  exact congrArg Finset.card (Finset.filter_congr fun _ _ ↦ eq_comm)

/-- For `0 < d`, `lam.partMult d` equals the column-length difference
`lam.colLen (d - 1) - lam.colLen d`. -/
theorem partMult_eq_colLen_sub {d : ℕ} (hd : 0 < d) (lam : YoungDiagram) :
    partMult d lam = lam.colLen (d - 1) - lam.colLen d := by
  rw [partMult_eq_card_filter_rowLen hd, filter_rowLen_eq_Ico_colLen hd, Nat.card_Ico]

/-- Parts strictly larger than the top row length `lam.rowLen 0` have multiplicity `0`. -/
theorem partMult_eq_zero_of_rowLen_zero_lt {lam : YoungDiagram} {d : ℕ} (hd : lam.rowLen 0 < d) :
    partMult d lam = 0 := by
  have hd_pos : 0 < d := (Nat.zero_le _).trans_lt hd
  rw [partMult_eq_colLen_sub hd_pos]
  have hc1 : lam.colLen (d - 1) = 0 := Nat.eq_zero_of_not_pos fun hpos ↦ by
    have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hpos); omega
  have hc2 : lam.colLen d = 0 :=
    Nat.eq_zero_of_le_zero ((lam.colLen_anti (d - 1) d (by omega)).trans_eq hc1)
  omega

/-- Two Young diagrams with equal part multiplicities on all positive part sizes coincide. -/
theorem eq_of_forall_partMult_eq {lam μ : YoungDiagram}
    (h : ∀ d ≥ 1, partMult d lam = partMult d μ) : lam = μ := by
  have hparts : (TauCeti.shapePartition lam).parts = (TauCeti.shapePartition μ).parts := by
    ext d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [Multiset.count_eq_zero.mpr fun h0 ↦ ((TauCeti.shapePartition lam).parts_pos h0).ne' rfl,
        Multiset.count_eq_zero.mpr fun h0 ↦ ((TauCeti.shapePartition μ).parts_pos h0).ne' rfl]
    · rw [← partMult_of_pos hd, ← partMult_of_pos hd, h d hd]
  have hrl : lam.rowLens = μ.rowLens := by
    rw [← TauCeti.shapePartition_parts_sort lam, ← TauCeti.shapePartition_parts_sort μ, hparts]
  exact rowLen_injective (funext fun i ↦ by rw [← getD_rowLens, ← getD_rowLens, hrl])

/-- Summing `lam.partMult d` over `1 ≤ d ≤ N` for `lam.rowLen 0 ≤ N` yields `lam.colLen 0`. -/
theorem colLen_zero_eq_sum_partMult {lam : YoungDiagram} {N : ℕ} (hN : lam.rowLen 0 ≤ N) :
    lam.colLen 0 = ∑ d ∈ Finset.Icc 1 N, partMult d lam := by
  have hmaps : ∀ i ∈ Finset.range (lam.colLen 0), lam.rowLen i ∈ Finset.Icc 1 N := fun i hi ↦ by
    have hpos : 0 < lam.rowLen i := (Nat.zero_le _).trans_lt
      (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Finset.mem_range.mp hi)))
    exact Finset.mem_Icc.mpr ⟨hpos, (lam.rowLen_anti 0 i (Nat.zero_le _)).trans hN⟩
  rw [← Finset.card_range (lam.colLen 0), Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl fun d hd ↦
    (partMult_eq_card_filter_rowLen (Finset.mem_Icc.mp hd).1 _).symm

/-- Summing `d * lam.partMult d` over `1 ≤ d ≤ N` for `lam.rowLen 0 ≤ N` yields `lam.card`. -/
theorem card_eq_sum_mul_partMult {lam : YoungDiagram} {N : ℕ} (hN : lam.rowLen 0 ≤ N) :
    lam.card = ∑ d ∈ Finset.Icc 1 N, d * partMult d lam := by
  have hmaps : ∀ i ∈ Finset.range (lam.colLen 0), lam.rowLen i ∈ Finset.Icc 1 N := fun i hi ↦ by
    have hpos : 0 < lam.rowLen i := (Nat.zero_le _).trans_lt
      (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Finset.mem_range.mp hi)))
    exact Finset.mem_Icc.mpr ⟨hpos, (lam.rowLen_anti 0 i (Nat.zero_le _)).trans hN⟩
  rw [lam.card_eq_sum_range_rowLen le_rfl, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [partMult_eq_card_filter_rowLen (Finset.mem_Icc.mp hd).1, mul_comm, ← smul_eq_mul,
    ← Finset.sum_const]
  exact Finset.sum_congr rfl fun _ hi ↦ (Finset.mem_filter.mp hi).2

/-- Multiplicity-quotient statistic $\lambda^{c*}_\square = \sum_{d = 1}^{\lambda_1}
\lfloor m_d(\lambda) / c \rfloor$ (`0` at `c = 0` by `ℕ` division). -/
def divCParts (c : ℕ) (lam : YoungDiagram) : ℕ :=
  ∑ d ∈ Finset.Icc 1 (lam.rowLen 0), partMult d lam / c

theorem divCParts_def (c : ℕ) (lam : YoungDiagram) :
    divCParts c lam = ∑ d ∈ Finset.Icc 1 (lam.rowLen 0), partMult d lam / c := by rfl

@[simp, grind =] theorem divCParts_zero (lam : YoungDiagram) : divCParts 0 lam = 0 := by
  simp [divCParts_def]

@[simp, grind =] theorem divCParts_bot (c : ℕ) : divCParts c (⊥ : YoungDiagram) = 0 := by
  simp [divCParts_def]

/-- At `c = 1`, `lam.divCParts 1` equals the number of parts `lam.colLen 0`. -/
@[simp, grind =] theorem divCParts_one (lam : YoungDiagram) : divCParts 1 lam = lam.colLen 0 := by
  rw [divCParts_def, colLen_zero_eq_sum_partMult le_rfl]
  exact Finset.sum_congr rfl fun _ _ ↦ Nat.div_one _

/-- Cutoff invariance of `divCParts` for `lam.rowLen 0 ≤ N`. -/
theorem divCParts_eq_sum_Icc (c : ℕ) {lam : YoungDiagram} {N : ℕ} (hN : lam.rowLen 0 ≤ N) :
    divCParts c lam = ∑ d ∈ Finset.Icc 1 N, partMult d lam / c := by
  rw [divCParts_def]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hN) fun d hd hnot ↦ ?_
  rw [Finset.mem_Icc] at hd hnot
  rw [partMult_eq_zero_of_rowLen_zero_lt (by omega), Nat.zero_div]

private theorem divCParts_ofRowLens (c : ℕ) {w : List ℕ} {hw : w.SortedGE}
    (hpos : ∀ x ∈ w, 0 < x) :
    divCParts c (ofRowLens w hw) = ∑ d ∈ Finset.Icc 1 (w.getD 0 0), w.count d / c := by
  rw [divCParts_def, rowLen_ofRowLens_getD hpos]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [partMult_ofRowLens hpos]

/-- For every `c : ℕ` and `lam : YoungDiagram`, `d ↦ lam.partMult (d + 1) / c` has finite support
and is summable in `ℕ`. -/
theorem summable_partMult_div (c : ℕ) (lam : YoungDiagram) :
    Summable (fun d : ℕ ↦ partMult (d + 1) lam / c) :=
  summable_of_ne_finset_zero (s := Finset.range (lam.rowLen 0)) fun d hd ↦ by
    rw [Finset.mem_range, not_lt] at hd
    rw [partMult_eq_zero_of_rowLen_zero_lt (Nat.lt_succ_of_le hd), Nat.zero_div]

/-- Infinite-series representation $\sum_{d = 0}^\infty \lfloor m_{d + 1}(\lambda) / c \rfloor =
\lambda^{c*}_\square$. -/
theorem tsum_partMult_div_eq_divCParts (c : ℕ) (lam : YoungDiagram) :
    (∑' d : ℕ, partMult (d + 1) lam / c) = divCParts c lam := by
  rw [tsum_eq_sum (s := Finset.range (lam.rowLen 0)) fun d hd ↦ by
      rw [Finset.mem_range, not_lt] at hd
      rw [partMult_eq_zero_of_rowLen_zero_lt (Nat.lt_succ_of_le hd), Nat.zero_div],
    divCParts_def]
  exact Finset.sum_bij (fun d _ ↦ d + 1)
    (fun d hd ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos d, Finset.mem_range.mp hd⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun d hd ↦ ⟨d - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hd; omega),
      by rw [Finset.mem_Icc] at hd; omega⟩)
    (fun _ _ ↦ rfl)

private lemma card_Icc_dvd_eq_div (m c : ℕ) :
    #{k ∈ Finset.Icc 1 m | c ∣ k} = m / c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [Nat.div_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k hk; rw [Finset.mem_Icc] at hk; rw [zero_dvd_iff]; omega
  · rw [← Finset.card_range (m / c)]
    refine Finset.card_bij (fun k _ ↦ k / c - 1) ?_ ?_ ?_
    · intro k hk
      obtain ⟨hkIcc, q, rfl⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_Icc] at hkIcc
      have hq_pos : 0 < q := by nlinarith
      have hqm : q ≤ m / c := (Nat.le_div_iff_mul_le hc).mpr (by linarith)
      rw [Nat.mul_div_cancel_left _ hc, Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      obtain ⟨hk₁Icc, q₁, rfl⟩ := Finset.mem_filter.mp hk₁
      obtain ⟨hk₂Icc, q₂, rfl⟩ := Finset.mem_filter.mp hk₂
      rw [Finset.mem_Icc] at hk₁Icc hk₂Icc
      have hq₁ : 0 < q₁ := by nlinarith
      have hq₂ : 0 < q₂ := by nlinarith
      rw [Nat.mul_div_cancel_left _ hc, Nat.mul_div_cancel_left _ hc] at heq
      obtain rfl : q₁ = q₂ := by omega
      rfl
    · intro j hj
      rw [Finset.mem_range] at hj
      have hj_le : (j + 1) * c ≤ m := (Nat.le_div_iff_mul_le hc).mp (by omega)
      refine ⟨c * (j + 1), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, by linarith⟩,
        dvd_mul_right c (j + 1)⟩, ?_⟩
      rw [Nat.mul_div_cancel_left _ hc, Nat.add_sub_cancel]

/-- Geometric boundary-cell characterization of `divCParts`: `lam.divCParts c` counts
rightmost row boxes `x ∈ lam` (`lam.armLength x = 0`) satisfying `c ∣ lam.legLength x + 1`. -/
theorem divCParts_eq_card_cells_armLength_zero_dvd_legLength_succ (c : ℕ) (lam : YoungDiagram) :
    divCParts c lam = #{x ∈ lam.cells | lam.armLength x = 0 ∧ c ∣ lam.legLength x + 1} := by
  have hmaps : ∀ x ∈ ({x ∈ lam.cells | lam.armLength x = 0 ∧ c ∣ lam.legLength x + 1} :
      Finset (ℕ × ℕ)), lam.rowLen x.1 ∈ Finset.Icc 1 (lam.rowLen 0) := fun x hx ↦ by
    have hx_mem : x ∈ lam := (mem_cells _).mp (Finset.mem_filter.mp hx).1
    exact Finset.mem_Icc.mpr
      ⟨x.2.zero_le.trans_lt (mem_iff_lt_rowLen.mp hx_mem), lam.rowLen_anti 0 x.1 (Nat.zero_le _)⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, divCParts_def]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
  rw [← card_Icc_dvd_eq_div (partMult d lam) c]
  symm
  refine Finset.card_bij (fun x _ ↦ lam.colLen (d - 1) - x.1) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx_flt, hrow⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx_cells, harm, hdvd⟩ := Finset.mem_filter.mp hx_flt
    have hx_mem : x ∈ lam := (mem_cells _).mp hx_cells
    have hx2 : x.2 = d - 1 := by
      have := mem_iff_lt_rowLen.mp hx_mem; rw [armLength_def, hrow] at harm; omega
    have hi_mem : x.1 ∈ Finset.Ico (lam.colLen d) (lam.colLen (d - 1)) := by
      rw [← filter_rowLen_eq_Ico_colLen hd_pos]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_colLen_zero_of_mem hx_mem), hrow⟩
    rw [Finset.mem_Ico] at hi_mem
    have hleg : lam.legLength x + 1 = lam.colLen (d - 1) - x.1 := by
      rw [legLength_def, hx2]; omega
    rw [Finset.mem_filter, Finset.mem_Icc, partMult_eq_colLen_sub hd_pos, ← hleg]
    exact ⟨⟨by omega, by omega⟩, hdvd⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨hx₁_flt, hrow₁⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨hx₂_flt, hrow₂⟩ := Finset.mem_filter.mp hx₂
    obtain ⟨hx₁_c, harm₁, -⟩ := Finset.mem_filter.mp hx₁_flt
    obtain ⟨hx₂_c, harm₂, -⟩ := Finset.mem_filter.mp hx₂_flt
    have hm₁ : x₁ ∈ lam := (mem_cells _).mp hx₁_c
    have hm₂ : x₂ ∈ lam := (mem_cells _).mp hx₂_c
    have hc₁ : x₁.2 = d - 1 := by
      have := mem_iff_lt_rowLen.mp hm₁; rw [armLength_def, hrow₁] at harm₁; omega
    have hc₂ : x₂.2 = d - 1 := by
      have := mem_iff_lt_rowLen.mp hm₂; rw [armLength_def, hrow₂] at harm₂; omega
    have hl₁ : x₁.1 < lam.colLen (d - 1) := mem_iff_lt_colLen.mp (hc₁ ▸ hm₁)
    have hl₂ : x₂.1 < lam.colLen (d - 1) := mem_iff_lt_colLen.mp (hc₂ ▸ hm₂)
    exact Prod.ext (by omega) (hc₁.trans hc₂.symm)
  · intro k hk
    obtain ⟨hkIcc, hkdvd⟩ := Finset.mem_filter.mp hk
    rw [Finset.mem_Icc, partMult_eq_colLen_sub hd_pos] at hkIcc
    let i := lam.colLen (d - 1) - k
    have hi_Ico : i ∈ Finset.Ico (lam.colLen d) (lam.colLen (d - 1)) :=
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rw [← filter_rowLen_eq_Ico_colLen hd_pos, Finset.mem_filter] at hi_Ico
    have hi_mem : (i, d - 1) ∈ lam := mem_iff_lt_rowLen.mpr (by omega)
    refine ⟨(i, d - 1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨(mem_cells _).mpr hi_mem, ?_, ?_⟩, hi_Ico.2⟩, by omega⟩
    · rw [armLength_def]; dsimp only; rw [hi_Ico.2]; omega
    · rw [legLength_def]; dsimp only
      rwa [show lam.colLen (d - 1) - i - 1 + 1 = k by omega]

/-- Worked example at `c = 3`: the partition `(7, 7, 4, 4, 4, 4, 4, 4, 4, 3, 2, 2, 2, 1)` has
`divCParts 3 = 3`. -/
theorem divCParts_example_three :
    divCParts 3 (ofRowLens [7, 7, 4, 4, 4, 4, 4, 4, 4, 3, 2, 2, 2, 1] (by decide)) = 3 := by
  rw [divCParts_ofRowLens 3 (by decide)]
  decide

/-- Membership predicate for $K_c = \{\lambda \in \mathrm{Par} : \lambda^{c*}_\square = 0\}$:
`lam.IsCRestricted c` holds when `lam.divCParts c = 0`. -/
def IsCRestricted (c : ℕ) (lam : YoungDiagram) : Prop :=
  divCParts c lam = 0

theorem isCRestricted_def (c : ℕ) (lam : YoungDiagram) :
    IsCRestricted c lam ↔ divCParts c lam = 0 := Iff.rfl

/-- Constructive decidability of `IsCRestricted c lam`. -/
instance instDecidableIsCRestricted (c : ℕ) (lam : YoungDiagram) :
    Decidable (IsCRestricted c lam) :=
  inferInstanceAs (Decidable (divCParts c lam = 0))

@[simp] theorem isCRestricted_bot (c : ℕ) : IsCRestricted c (⊥ : YoungDiagram) :=
  divCParts_bot c

/-- For `0 < c`, `lam.IsCRestricted c` holds if and only if no positive part size is repeated `c`
or more times (`∀ d ≥ 1, lam.partMult d < c`). -/
@[grind =] theorem isCRestricted_iff_forall_partMult_lt {c : ℕ} (hc : 0 < c) {lam : YoungDiagram} :
    IsCRestricted c lam ↔ ∀ d ≥ 1, partMult d lam < c := by
  rw [isCRestricted_def, divCParts_def, Finset.sum_eq_zero_iff]
  refine ⟨fun h d hd ↦ ?_, fun h d hd ↦ Nat.div_eq_of_lt (h d (Finset.mem_Icc.mp hd).1)⟩
  rcases le_or_gt d (lam.rowLen 0) with hle | hgt
  · exact Nat.lt_of_div_eq_zero hc (h d (Finset.mem_Icc.mpr ⟨hd, hle⟩))
  · rw [partMult_eq_zero_of_rowLen_zero_lt hgt]; exact hc

@[simp, grind =] theorem isCRestricted_one_iff {lam : YoungDiagram} :
    IsCRestricted 1 lam ↔ lam = ⊥ := by
  rw [isCRestricted_iff_forall_partMult_lt Nat.zero_lt_one]
  refine ⟨fun h ↦ eq_of_forall_partMult_eq fun d hd ↦ ?_, fun h ↦ by subst h; simp⟩
  have hlt := h d hd; rw [partMult_bot]; omega

/-- Bridge to `Nat.Partition.countRestricted`: for `0 < c`, `(ofPartition p).IsCRestricted c` holds
iff `p ∈ Nat.Partition.countRestricted n c`. -/
theorem isCRestricted_ofPartition_iff {n c : ℕ} (hc : 0 < c) (p : n.Partition) :
    IsCRestricted c (ofPartition p) ↔ p ∈ Nat.Partition.countRestricted n c := by
  rw [isCRestricted_iff_forall_partMult_lt hc, Nat.Partition.countRestricted, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, partMult_ofPartition]
  refine ⟨fun h i hi ↦ h i (p.parts_pos hi), fun h d _ ↦ ?_⟩
  by_cases hd : d ∈ p.parts
  · exact h d hd
  · rw [Multiset.count_eq_zero.mpr hd]; exact hc

/-! ### The Walsh–Warnaar bijection $G_c$ and $c$-core preservation -/

private def boundedMultiset (N : ℕ) (f : ℕ → ℕ) : Multiset ℕ :=
  (Finset.Icc 1 N).val.bind fun d ↦ Multiset.replicate (f d) d

private theorem pos_of_mem_boundedMultiset {N : ℕ} {f : ℕ → ℕ} {x : ℕ}
    (hx : x ∈ boundedMultiset N f) : 0 < x := by
  rw [boundedMultiset, Multiset.mem_bind] at hx
  obtain ⟨d, hd, hx_rep⟩ := hx
  rw [Multiset.mem_replicate] at hx_rep
  have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  omega

private theorem count_boundedMultiset (N : ℕ) (f : ℕ → ℕ) (d : ℕ) :
    (boundedMultiset N f).count d = if 1 ≤ d ∧ d ≤ N then f d else 0 := by
  rw [boundedMultiset, Multiset.count_bind]
  have hmap : ((Finset.Icc 1 N).val.map fun x ↦ Multiset.count d (Multiset.replicate (f x) x)).sum =
      ∑ x ∈ Finset.Icc 1 N, if x = d then f x else 0 := by
    rw [Finset.sum_eq_multiset_sum]
    exact congrArg Multiset.sum
      (Multiset.map_congr rfl fun x _ ↦ Multiset.count_replicate d x (f x))
  rw [hmap]
  by_cases hd : 1 ≤ d ∧ d ≤ N
  · rw [ite_eq_left hd, Finset.sum_eq_single d]
    · simp
    · intro x _ hne; exact ite_eq_right hne
    · intro hnot; exact absurd (Finset.mem_Icc.mpr hd) hnot
  · rw [ite_eq_right hd]
    refine Finset.sum_eq_zero fun x hx ↦ ite_eq_right ?_
    rintro rfl
    exact hd (Finset.mem_Icc.mp hx)

private def ofBoundedMult (N : ℕ) (f : ℕ → ℕ) : YoungDiagram :=
  ofPartition (⟨boundedMultiset N f, fun hx ↦ pos_of_mem_boundedMultiset hx, rfl⟩ :
    (boundedMultiset N f).sum.Partition)

private theorem partMult_ofBoundedMult (N : ℕ) (f : ℕ → ℕ) (d : ℕ) :
    partMult d (ofBoundedMult N f) = if 1 ≤ d ∧ d ≤ N then f d else 0 := by
  rw [ofBoundedMult, partMult_ofPartition]
  exact count_boundedMultiset N f d

private theorem partMult_ofBoundedMult_of_zero_gt (N : ℕ) (f : ℕ → ℕ)
    (hf0 : f 0 = 0) (hfN : ∀ d, N < d → f d = 0) (d : ℕ) :
    partMult d (ofBoundedMult N f) = f d := by
  rw [partMult_ofBoundedMult]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [hf0]
  · rcases le_or_gt d N with hle | hgt
    · exact ite_eq_left ⟨hd, hle⟩
    · rw [ite_eq_right (by omega), hfN d hgt]

/-- The **Walsh–Warnaar bijection** $G_c : \mathrm{Par} \xrightarrow{\sim} \mathrm{Par} \times K_c$
for `0 < c`, decomposing the part multiplicities $m_d(\lambda)$ into quotients
$\lfloor m_d(\lambda) / c \rfloor$ and remainders $m_d(\lambda) \bmod c$. -/
def glaisherMapGc (c : ℕ) (hc : 0 < c) :
    YoungDiagram ≃ YoungDiagram × {ν : YoungDiagram // IsCRestricted c ν} where
  toFun lam :=
    (ofBoundedMult (lam.rowLen 0) (fun d ↦ partMult d lam / c),
     ⟨ofBoundedMult (lam.rowLen 0) (fun d ↦ partMult d lam % c), by
       rw [isCRestricted_iff_forall_partMult_lt hc]
       intro d _; rw [partMult_ofBoundedMult]; split_ifs
       · exact Nat.mod_lt _ hc
       · exact hc⟩)
  invFun p :=
    ofBoundedMult (max (p.1.rowLen 0) (p.2.1.rowLen 0))
      (fun d ↦ partMult d p.1 * c + partMult d p.2.1)
  left_inv lam := by
    have hq := partMult_ofBoundedMult_of_zero_gt (lam.rowLen 0) (fun k ↦ partMult k lam / c)
      (by simp) (fun k hk ↦ by rw [partMult_eq_zero_of_rowLen_zero_lt hk, Nat.zero_div])
    have hr := partMult_ofBoundedMult_of_zero_gt (lam.rowLen 0) (fun k ↦ partMult k lam % c)
      (by simp) (fun k hk ↦ by rw [partMult_eq_zero_of_rowLen_zero_lt hk, Nat.zero_mod])
    refine eq_of_forall_partMult_eq fun d _ ↦ ?_
    dsimp only
    rw [partMult_ofBoundedMult_of_zero_gt _ _ (by simp) (fun k hk ↦ by
      rw [max_lt_iff] at hk
      rw [partMult_eq_zero_of_rowLen_zero_lt hk.1, partMult_eq_zero_of_rowLen_zero_lt hk.2,
        zero_mul, zero_add]), hq d, hr d, mul_comm, Nat.div_add_mod]
  right_inv := fun ⟨ξ, ν, hν⟩ ↦ by
    have hcomb := partMult_ofBoundedMult_of_zero_gt (max (ξ.rowLen 0) (ν.rowLen 0))
      (fun k ↦ partMult k ξ * c + partMult k ν) (by simp) fun k hk ↦ by
        rw [max_lt_iff] at hk
        rw [partMult_eq_zero_of_rowLen_zero_lt hk.1, partMult_eq_zero_of_rowLen_zero_lt hk.2,
          zero_mul, zero_add]
    have hlt : ∀ d ≥ 1, partMult d ν < c := (isCRestricted_iff_forall_partMult_lt hc).mp hν
    refine Prod.ext (eq_of_forall_partMult_eq fun d hd ↦ ?_)
      (Subtype.ext (eq_of_forall_partMult_eq fun d hd ↦ ?_)) <;> dsimp only
    · rw [partMult_ofBoundedMult_of_zero_gt _ _ (by simp) (fun k hk ↦ by
        rw [partMult_eq_zero_of_rowLen_zero_lt hk, Nat.zero_div]), hcomb d, mul_comm _ c,
        Nat.mul_add_div hc, Nat.div_eq_of_lt (hlt d hd), add_zero]
    · rw [partMult_ofBoundedMult_of_zero_gt _ _ (by simp) (fun k hk ↦ by
        rw [partMult_eq_zero_of_rowLen_zero_lt hk, Nat.zero_mod]), hcomb d, mul_comm _ c,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (hlt d hd)]

@[simp, grind =]
theorem partMult_glaisherMapGc_fst (c : ℕ) (hc : 0 < c) (lam : YoungDiagram) (d : ℕ) :
    partMult d ((glaisherMapGc c hc lam).1) = partMult d lam / c :=
  partMult_ofBoundedMult_of_zero_gt (lam.rowLen 0) (fun k ↦ partMult k lam / c)
    (by simp) (fun k hk ↦ by rw [partMult_eq_zero_of_rowLen_zero_lt hk, Nat.zero_div]) d

@[simp, grind =]
theorem partMult_glaisherMapGc_snd (c : ℕ) (hc : 0 < c) (lam : YoungDiagram) (d : ℕ) :
    partMult d ((glaisherMapGc c hc lam).2.1) = partMult d lam % c :=
  partMult_ofBoundedMult_of_zero_gt (lam.rowLen 0) (fun k ↦ partMult k lam % c)
    (by simp) (fun k hk ↦ by rw [partMult_eq_zero_of_rowLen_zero_lt hk, Nat.zero_mod]) d

/-- Subtraction form $m_d(\nu) = m_d(\lambda) - c \lfloor m_d(\lambda) / c \rfloor$ of the second
component of `YoungDiagram.glaisherMapGc`. -/
theorem partMult_glaisherMapGc_snd_eq_sub (c : ℕ) (hc : 0 < c) (lam : YoungDiagram) (d : ℕ) :
    partMult d ((glaisherMapGc c hc lam).2.1) = partMult d lam - c * (partMult d lam / c) := by
  rw [partMult_glaisherMapGc_snd, Nat.mod_def]

@[simp, grind =]
theorem partMult_glaisherMapGc_symm (c : ℕ) (hc : 0 < c)
    (p : YoungDiagram × {ν : YoungDiagram // IsCRestricted c ν}) (d : ℕ) :
    partMult d ((glaisherMapGc c hc).symm p) = partMult d p.1 * c + partMult d p.2.1 :=
  partMult_ofBoundedMult_of_zero_gt (max (p.1.rowLen 0) (p.2.1.rowLen 0))
    (fun k ↦ partMult k p.1 * c + partMult k p.2.1) (by simp)
    (fun k hk ↦ by
      rw [max_lt_iff] at hk
      rw [partMult_eq_zero_of_rowLen_zero_lt hk.1, partMult_eq_zero_of_rowLen_zero_lt hk.2,
        zero_mul, zero_add]) d

@[simp, grind =]
theorem glaisherMapGc_bot (c : ℕ) (hc : 0 < c) :
    glaisherMapGc c hc ⊥ = (⊥, ⟨⊥, isCRestricted_bot c⟩) :=
  Prod.ext (eq_of_forall_partMult_eq fun _ _ ↦ by simp)
    (Subtype.ext (eq_of_forall_partMult_eq fun _ _ ↦ by simp))

/-- On a `c`-restricted diagram `lam ∈ K_c`, `glaisherMapGc c hc lam = (⊥, ⟨lam, h⟩)`. -/
theorem glaisherMapGc_of_isCRestricted {c : ℕ} (hc : 0 < c) {lam : YoungDiagram}
    (h : IsCRestricted c lam) : glaisherMapGc c hc lam = (⊥, ⟨lam, h⟩) := by
  have hlt := (isCRestricted_iff_forall_partMult_lt hc).mp h
  refine Prod.ext (eq_of_forall_partMult_eq fun d hd ↦ ?_)
    (Subtype.ext (eq_of_forall_partMult_eq fun d hd ↦ ?_))
  · rw [partMult_glaisherMapGc_fst, partMult_bot, Nat.div_eq_of_lt (hlt d hd)]
  · rw [partMult_glaisherMapGc_snd, Nat.mod_eq_of_lt (hlt d hd)]

@[simp, grind =]
theorem card_glaisherMapGc_symm (c : ℕ) (hc : 0 < c)
    (p : YoungDiagram × {ν : YoungDiagram // IsCRestricted c ν}) :
    ((glaisherMapGc c hc).symm p).card = c * p.1.card + p.2.1.card := by
  set lam := (glaisherMapGc c hc).symm p
  let N := max (lam.rowLen 0) (max (p.1.rowLen 0) (p.2.1.rowLen 0))
  rw [card_eq_sum_mul_partMult (le_max_left _ _ : lam.rowLen 0 ≤ N),
    card_eq_sum_mul_partMult ((le_max_left _ _).trans (le_max_right _ _) : p.1.rowLen 0 ≤ N),
    card_eq_sum_mul_partMult ((le_max_right _ _).trans (le_max_right _ _) : p.2.1.rowLen 0 ≤ N),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [partMult_glaisherMapGc_symm]; ring

/-- Weight decomposition $|\lambda| = c |\xi| + |\nu|$ under `glaisherMapGc c hc lam = (ξ, ν)`. -/
theorem card_eq_mul_card_glaisherMapGc_fst_add_snd {c : ℕ} (hc : 0 < c) (lam : YoungDiagram) :
    lam.card = c * ((glaisherMapGc c hc lam).1).card + ((glaisherMapGc c hc lam).2.1).card := by
  conv_lhs => rw [← (glaisherMapGc c hc).symm_apply_apply lam]
  exact card_glaisherMapGc_symm c hc _

@[simp, grind =]
theorem divCParts_glaisherMapGc_symm (c : ℕ) (hc : 0 < c)
    (p : YoungDiagram × {ν : YoungDiagram // IsCRestricted c ν}) :
    divCParts c ((glaisherMapGc c hc).symm p) = p.1.colLen 0 := by
  have hp := (glaisherMapGc c hc).apply_symm_apply p
  set lam := (glaisherMapGc c hc).symm p
  let N := max (lam.rowLen 0) (p.1.rowLen 0)
  rw [divCParts_eq_sum_Icc c (le_max_left _ _ : lam.rowLen 0 ≤ N),
    colLen_zero_eq_sum_partMult (le_max_right _ _ : p.1.rowLen 0 ≤ N)]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [← partMult_glaisherMapGc_fst c hc lam d, hp]

/-- Statistic identity $\lambda^{c*}_\square = \ell(\xi)$ under `glaisherMapGc c hc lam = (ξ, ν)`.
-/
theorem divCParts_eq_colLen_glaisherMapGc_fst {c : ℕ} (hc : 0 < c) (lam : YoungDiagram) :
    divCParts c lam = ((glaisherMapGc c hc lam).1).colLen 0 := by
  conv_lhs => rw [← (glaisherMapGc c hc).symm_apply_apply lam]
  exact divCParts_glaisherMapGc_symm c hc _

/-- Worked example at `c = 3`: `G_3(7, 7, 4^7, 3, 2^3, 1) = ((4, 4, 2), (7, 7, 4, 3, 1))`. -/
theorem glaisherMapGc_example_three :
    let lam := ofRowLens [7, 7, 4, 4, 4, 4, 4, 4, 4, 3, 2, 2, 2, 1] (by decide)
    (glaisherMapGc 3 (by decide) lam).1 = ofRowLens [4, 4, 2] (by decide) ∧
      (glaisherMapGc 3 (by decide) lam).2.1 = ofRowLens [7, 7, 4, 3, 1] (by decide) := by
  dsimp only
  refine ⟨eq_of_forall_partMult_eq fun d hd ↦ ?_, eq_of_forall_partMult_eq fun d hd ↦ ?_⟩
  · rw [partMult_glaisherMapGc_fst, partMult_ofRowLens (by decide), partMult_ofRowLens (by decide)]
    rcases le_or_gt d 7 with hle | hgt
    · interval_cases d <;> decide
    · rw [List.count_eq_zero.mpr (by intro h; simp at h; omega),
        List.count_eq_zero.mpr (by intro h; simp at h; omega)]
  · rw [partMult_glaisherMapGc_snd, partMult_ofRowLens (by decide), partMult_ofRowLens (by decide)]
    rcases le_or_gt d 7 with hle | hgt
    · interval_cases d <;> decide
    · rw [List.count_eq_zero.mpr (by intro h; simp at h; omega),
        List.count_eq_zero.mpr (by intro h; simp at h; omega)]

private theorem colLen_removeRimHook_block {c d : ℕ} (hc : 0 < c) (hd : 0 < d) {lam : YoungDiagram}
    (hmult : c ≤ partMult d lam) (j : ℕ) :
    (lam.removeRimHook (lam.colLen (d - 1) - c, d - 1)).colLen j =
      if j = d - 1 then lam.colLen (d - 1) - c else lam.colLen j := by
  have hmult' : c ≤ lam.colLen (d - 1) - lam.colLen d :=
    (partMult_eq_colLen_sub hd lam).symm ▸ hmult
  set r := lam.colLen (d - 1) - c
  have hr_lt : r < lam.colLen (d - 1) := by omega
  have hr_ge : lam.colLen d ≤ r := by omega
  have hx : (r, d - 1) ∈ lam := mem_iff_lt_colLen.mpr hr_lt
  have hrow_eq : ∀ k, r ≤ k → k < lam.colLen (d - 1) → lam.rowLen k = d := fun k hkr hklt ↦ by
    have hmem : k ∈ Finset.Ico (lam.colLen d) (lam.colLen (d - 1)) :=
      Finset.mem_Ico.mpr ⟨hr_ge.trans hkr, hklt⟩
    rw [← filter_rowLen_eq_Ico_colLen hd] at hmem
    exact (Finset.mem_filter.mp hmem).2
  have hrem_row : ∀ i, (lam.removeRimHook (r, d - 1)).rowLen i =
      if r ≤ i ∧ i < lam.colLen (d - 1) then d - 1 else lam.rowLen i := fun i ↦ by
    rw [rowLen_removeRimHook hx, removeRimHookRowLen_def]; dsimp only
    rcases lt_or_ge i r with hir | hri
    · rw [ite_eq_left hir, ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega)]
      rcases lt_trichotomy (i + 1) (lam.colLen (d - 1)) with hlt | heq | hgt
      · rw [ite_eq_left hlt, ite_eq_left ⟨hri, by omega⟩, hrow_eq (i + 1) (by omega) hlt]
      · rw [ite_eq_right (by omega), ite_eq_left heq, ite_eq_left ⟨hri, by omega⟩]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  set lam' := lam.removeRimHook (r, d - 1)
  suffices hiff : ∀ i, i < lam'.colLen j ↔ i < (if j = d - 1 then r else lam.colLen j) by
    exact le_antisymm (not_lt.mp fun hlt ↦ ((hiff _).mp hlt).false)
      (not_lt.mp fun hlt ↦ ((hiff _).mpr hlt).false)
  intro i
  rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen, hrem_row i]
  split_ifs with hmid hj hj
  · omega
  · rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen, hrow_eq i hmid.1 hmid.2]; omega
  · subst hj
    rcases lt_or_ge i r with hir | hri
    · have hgt : d - 1 < lam.rowLen i :=
        mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (hir.trans hr_lt))
      exact ⟨fun _ ↦ hir, fun _ ↦ hgt⟩
    · have hige : lam.colLen (d - 1) ≤ i := by omega
      have hle : ¬ d - 1 < lam.rowLen i :=
        fun hgt ↦ (not_lt.mpr hige) (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hgt))
      exact ⟨fun h ↦ absurd h hle, fun h ↦ absurd h (not_lt.mpr hri)⟩
  · rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen]

/-- **Core preservation under $G_c$**: for `0 < c`, the second component of
`glaisherMapGc c hc lam` has the same $c$-core as `lam`. -/
@[simp, grind =]
theorem cCore_glaisherMapGc_snd {c : ℕ} (hc : 0 < c) (lam : YoungDiagram) :
    cCore c ((glaisherMapGc c hc lam).2.1) = cCore c lam := by
  suffices ∀ n : ℕ, ∀ μ : YoungDiagram, μ.card = n →
      cCore c ((glaisherMapGc c hc μ).2.1) = cCore c μ from this lam.card lam rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro μ hcard
    by_cases hrest : IsCRestricted c μ
    · rw [glaisherMapGc_of_isCRestricted hc hrest]
    · rw [isCRestricted_iff_forall_partMult_lt hc] at hrest
      push Not at hrest
      obtain ⟨d, hd, hmult⟩ := hrest
      have hmult' : c ≤ μ.colLen (d - 1) - μ.colLen d :=
        (partMult_eq_colLen_sub hd μ).symm ▸ hmult
      set r := μ.colLen (d - 1) - c
      have hr_lt : r < μ.colLen (d - 1) := by omega
      have hr_ge : μ.colLen d ≤ r := by omega
      have hx : (r, d - 1) ∈ μ := mem_iff_lt_colLen.mpr hr_lt
      have hrow_r : μ.rowLen r = d := by
        have hmem : r ∈ Finset.Ico (μ.colLen d) (μ.colLen (d - 1)) :=
          Finset.mem_Ico.mpr ⟨hr_ge, hr_lt⟩
        rw [← filter_rowLen_eq_Ico_colLen hd] at hmem
        exact (Finset.mem_filter.mp hmem).2
      have hhook : μ.hookLength (r, d - 1) = c := by
        rw [hookLength_def, armLength_def, legLength_def]; dsimp only; rw [hrow_r]; omega
      set μ' := μ.removeRimHook (r, d - 1)
      have hcard' : μ'.card + c = μ.card := by
        have := card_removeRimHook_add_hookLength hx; rwa [hhook] at this
      have hcore_eq : cCore c μ = cCore c μ' :=
        (sameAbacusCharge_iff_cCore_eq hc).mp
          (sameAbacusCharge_of_isRimHook (isRimHook_removeRimHook hx) (by omega))
      have hsnd_eq : (glaisherMapGc c hc μ').2.1 = (glaisherMapGc c hc μ).2.1 := by
        refine eq_of_forall_partMult_eq fun k hk ↦ ?_
        rw [partMult_glaisherMapGc_snd, partMult_glaisherMapGc_snd,
          partMult_eq_colLen_sub hk μ', partMult_eq_colLen_sub hk μ,
          colLen_removeRimHook_block hc hd hmult (k - 1),
          colLen_removeRimHook_block hc hd hmult k]
        by_cases hkd : k = d
        · subst k
          rw [ite_eq_left rfl, ite_eq_right (by omega),
            show μ.colLen (d - 1) - c - μ.colLen d = (μ.colLen (d - 1) - μ.colLen d) - c by omega]
          have hadd : μ.colLen (d - 1) - μ.colLen d =
              ((μ.colLen (d - 1) - μ.colLen d) - c) + c := by omega
          conv_rhs => rw [hadd, Nat.add_mod_right]
        · by_cases hkd1 : k = d - 1
          · subst k
            rw [ite_eq_right (by omega), ite_eq_left rfl]
            have hanti : μ.colLen (d - 1) ≤ μ.colLen (d - 1 - 1) :=
              μ.colLen_anti (d - 1 - 1) (d - 1) (by omega)
            rw [show μ.colLen (d - 1 - 1) - (μ.colLen (d - 1) - c) =
              (μ.colLen (d - 1 - 1) - μ.colLen (d - 1)) + c by omega, Nat.add_mod_right]
          · rw [ite_eq_right (by omega), ite_eq_right hkd1]
      rw [← hsnd_eq, ih μ'.card (by omega) μ' rfl, hcore_eq]

/-- For `0 < c`, the second component of `glaisherMapGc c hc lam` has $c$-core `μ` iff `lam` has
$c$-core `μ`. -/
theorem isCCoreOf_glaisherMapGc_snd_iff {c : ℕ} (hc : 0 < c) {lam μ : YoungDiagram} :
    IsCCoreOf c ((glaisherMapGc c hc lam).2.1) μ ↔ IsCCoreOf c lam μ := by
  rw [isCCoreOf_iff_eq_cCore, isCCoreOf_iff_eq_cCore, cCore_glaisherMapGc_snd hc]

/-- If `lam` has $c$-core `μ` and `glaisherMapGc c hc lam = (ξ, ν)`, then `ν` has $c$-core `μ`. -/
theorem isCCoreOf_of_glaisherMapGc_eq {c : ℕ} (hc : 0 < c) {lam μ ξ : YoungDiagram}
    {ν : {ν : YoungDiagram // IsCRestricted c ν}} (hlam : IsCCoreOf c lam μ)
    (hG : glaisherMapGc c hc lam = (ξ, ν)) : IsCCoreOf c ν.1 μ := by
  have h := (isCCoreOf_glaisherMapGc_snd_iff hc (lam := lam) (μ := μ)).mpr hlam
  rwa [hG] at h

/-- Restriction of the Walsh–Warnaar bijection $G_c$ to $\mathrm{Par}^c_\mu$, giving an equivalence
$\mathrm{Par}^c_\mu \xrightarrow{\sim} \mathrm{Par} \times (K_c \cap \mathrm{Par}^c_\mu)$ for
`0 < c`. -/
def glaisherMapGcCore {c : ℕ} (hc : 0 < c) (μ : YoungDiagram) :
    {lam : YoungDiagram // IsCCoreOf c lam μ} ≃
      YoungDiagram × {ν : YoungDiagram // IsCRestricted c ν ∧ IsCCoreOf c ν μ} where
  toFun lam :=
    let p := glaisherMapGc c hc lam.1
    (p.1, ⟨p.2.1, p.2.2, (isCCoreOf_glaisherMapGc_snd_iff hc).mpr lam.2⟩)
  invFun q :=
    ⟨(glaisherMapGc c hc).symm (q.1, ⟨q.2.1, q.2.2.1⟩), by
      rw [← isCCoreOf_glaisherMapGc_snd_iff hc, (glaisherMapGc c hc).apply_symm_apply]
      exact q.2.2.2⟩
  left_inv lam := Subtype.ext ((glaisherMapGc c hc).symm_apply_apply lam.1)
  right_inv := fun ⟨ξ, ν, hrest, _⟩ ↦ by
    have h := (glaisherMapGc c hc).apply_symm_apply (ξ, ⟨ν, hrest⟩)
    have h1 := congrArg (fun x ↦ x.1) h
    have h2 := congrArg (fun x ↦ x.2.1) h
    exact Prod.ext h1 (Subtype.ext h2)

@[simp, grind =] theorem glaisherMapGcCore_apply_fst {c : ℕ} (hc : 0 < c) (μ : YoungDiagram)
    (lam : {lam : YoungDiagram // IsCCoreOf c lam μ}) :
    (glaisherMapGcCore hc μ lam).1 = (glaisherMapGc c hc lam.1).1 := by rfl

@[simp, grind =] theorem glaisherMapGcCore_apply_snd_coe {c : ℕ} (hc : 0 < c) (μ : YoungDiagram)
    (lam : {lam : YoungDiagram // IsCCoreOf c lam μ}) :
    ((glaisherMapGcCore hc μ lam).2 : YoungDiagram) = (glaisherMapGc c hc lam.1).2.1 := by rfl

@[simp, grind =] theorem glaisherMapGcCore_symm_apply_coe {c : ℕ} (hc : 0 < c) (μ : YoungDiagram)
    (p : YoungDiagram × {ν : YoungDiagram // IsCRestricted c ν ∧ IsCCoreOf c ν μ}) :
    ((glaisherMapGcCore hc μ).symm p : YoungDiagram) =
      (glaisherMapGc c hc).symm (p.1, ⟨p.2.1, p.2.2.1⟩) := by rfl


/-- Joint non-vacuity witness on a non-empty $3$-core $\mu = (3, 1)$ (`μ.IsCore 3`, `μ.card = 4`)
and a partition $\lambda = (3, 2, 2, 2, 1) \in \mathrm{Par}^3_\mu$ with strictly positive
multiplicity statistic $\lambda^{3*}_\square = 1$. -/
theorem isCore_hookThree_and_divCParts_witness :
    let μ := ofRowLens [3, 1] (by decide)
    let lam := ofRowLens [3, 2, 2, 2, 1] (by decide)
    0 < 3 ∧ μ.IsCore 3 ∧ μ ≠ ⊥ ∧ IsCCoreOf 3 lam μ ∧ divCParts 3 lam = 1 := by
  dsimp only
  set μ := ofRowLens [3, 1] (by decide)
  set lam := ofRowLens [3, 2, 2, 2, 1] (by decide)
  have hμ_row0 : μ.rowLen 0 = 3 := rowLen_ofRowLens_getD (by decide) 0
  have hμ_row1 : μ.rowLen 1 = 1 := rowLen_ofRowLens_getD (by decide) 1
  have hμ_row_ge : ∀ i ≥ 2, μ.rowLen i = 0 := fun i hi ↦ by
    rw [rowLen_ofRowLens_getD (by decide), List.getD_eq_default _ _ hi]
  have hcol : ∀ j, μ.colLen j = if j = 0 then 2 else if j < 3 then 1 else 0 := fun j ↦ by
    suffices ∀ i, i < μ.colLen j ↔ i < (if j = 0 then 2 else if j < 3 then 1 else 0) from
      le_antisymm (not_lt.mp fun h ↦ ((this _).mp h).false)
        (not_lt.mp fun h ↦ ((this _).mpr h).false)
    intro i; rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen]
    rcases i with _ | _ | i
    · rw [hμ_row0]; split_ifs <;> omega
    · rw [hμ_row1]; split_ifs <;> omega
    · rw [hμ_row_ge (i + 2) (by omega)]; split_ifs <;> omega
  have hμ_core : μ.IsCore 3 := by
    rw [← not_exists_isRimHook_iff_isCore μ 3, not_exists_isRimHook_iff_forall_hookLength_ne μ 3]
    rintro ⟨i, j⟩ hx
    rw [mem_iff_lt_rowLen] at hx
    rw [hookLength_def, armLength_def, legLength_def]; dsimp only; rw [hcol j]
    rcases i with _ | _ | i
    · rw [hμ_row0] at hx ⊢; split_ifs <;> omega
    · rw [hμ_row1] at hx ⊢; split_ifs <;> omega
    · rw [hμ_row_ge (i + 2) (by omega)] at hx; omega
  have hμ_ne : μ ≠ ⊥ := fun h ↦ by rw [h, rowLen_bot] at hμ_row0; omega
  have hsnd : (glaisherMapGc 3 (by decide) lam).2.1 = μ := by
    refine eq_of_forall_partMult_eq fun d _ ↦ ?_
    rw [partMult_glaisherMapGc_snd, partMult_ofRowLens (by decide), partMult_ofRowLens (by decide)]
    rcases le_or_gt d 3 with hle | hgt
    · interval_cases d <;> decide
    · rw [List.count_eq_zero.mpr (by intro h; simp at h; omega),
        List.count_eq_zero.mpr (by intro h; simp at h; omega)]
  have hlam_core : IsCCoreOf 3 lam μ := by
    rw [← isCCoreOf_glaisherMapGc_snd_iff (by decide), hsnd, isCCoreOf_iff_eq_cCore,
      cCore_eq_self_of_isCore hμ_core]
  have hdiv : divCParts 3 lam = 1 := by
    rw [divCParts_ofRowLens 3 (by decide)]; decide
  exact ⟨by decide, hμ_core, hμ_ne, hlam_core, hdiv⟩

end Papers.arxiv_2208_09310
end
