module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Henrique Inacio de Souza, Jose Carlos
   Marinello, Abolfazl Amiri, Taufik Abrao, "QoS-Aware User Scheduling in Crowded XL-MIMO
   Systems Under Non-Stationary Multi-State LoS/NLoS Channels", arXiv:2205.06861 (v1),
   https://arxiv.org/abs/2205.06861. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2205_06861.PowerAllocationAndInfeasibility

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clique-Based User Scheduling, User Removal, and Channel Power-Based Scheduling

Formalizes Section IV of `arXiv:2205.06861v1` under
standard Lean axioms:
1. **UWG Model** (Sec. IV-A, eqs. 26-28, Def. 2, Fig. 3): `channelNorm`, `channelCorr`,
   `orthogonalityGraph`, `isClique_scheduledSubchannelMatrix_injective`, `vertexWeight`,
   `cliqueWeightSum`, and Figure 3 benchmark (`fig3AdjacencyMatrix`, `fig3Graph`,
   `fig3Graph_cliqueNum_eq`).
2. **Problem `P_3` and Algorithm 1 (CBS)** (Sec. IV-B, eq. 29):
   `IsP3FeasibleClique`, `IsP3OptimalClique`, `exists_isP3OptimalClique`, `cbsAlgo`, invariants,
   `cbsAlgo_isP3Feasible`, `cbsAlgo_eq_singleton_of_lt_min`, and `cbsAlgo_fig3Graph_eq`.
3. **Algorithm 2 (User Removal)** (Sec. IV-C):
   `scheduledChannelMatrix_sub_injective`, `p2TotalMinPower`, `IsP2FeasibleByPower`, and
   `userRemovalAlgo` guarantees.
4. **Algorithm 3 (CPBS)** (Sec. IV-D, eqs. 30-32): `cpbsAlgo` subset,
   nonemptiness, full-pool, and overshoot-removal weight bounds.

## Source correspondence

Anchored to `paper.tex`:
- Subsection IV-A, Definition 2, Figure 3:
  `orthogonalityGraph`, `isClique_scheduledSubchannelMatrix_injective`, `fig3Graph_cliqueNum_eq`.
- Problem `P_3` (eq. (29)), Algorithm 1:
  `IsP3OptimalClique`, `cbsAlgo`, `cbsAlgo_weight_lt`, `cbsAlgo_isP3Feasible`,
  `cbsAlgo_fig3Graph_eq`.
- Algorithm 2: `userRemovalAlgo`, `userRemovalAlgo_p2_feasible`.
- Algorithm 3: `cpbsAlgo`, `cpbsAlgo_weight_erase_lt`.

## Formalization Notes

Algorithm 1, Algorithm 2, and
Algorithm 3 pseudocode/exit notes are documented in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2205_06861

open scoped BigOperators Matrix _root_.ComplexOrder

/-! ### Undirected Vertex-Weighted Graph (UWG) Model -/

section UWGModel
variable {M : ℕ} {κ : Type*}

/-- Euclidean norm `‖a_k‖₂ = √(‖a_k‖₂²)`. -/
@[nolint defsWithUnderscore]
noncomputable def channelNorm (v : Fin M → ℂ) : ℝ := Real.sqrt (channelPower v)
lemma channelNorm_def (v : Fin M → ℂ) : channelNorm v = Real.sqrt (channelPower v) := by
  unfold channelNorm; rfl
theorem channelNorm_nonneg (v : Fin M → ℂ) : 0 ≤ channelNorm v :=
  channelNorm_def v ▸ Real.sqrt_nonneg _
@[simp] theorem channelNorm_sq (v : Fin M → ℂ) : channelNorm v ^ 2 = channelPower v :=
  channelNorm_def v ▸ Real.sq_sqrt (channelPower_nonneg v)
theorem channelNorm_pos_iff (v : Fin M → ℂ) : 0 < channelNorm v ↔ v ≠ 0 := by
  rw [channelNorm_def, Real.sqrt_pos, channelPower_pos_iff]

/-- Normalized channel correlation `|uᴴ v| / (‖u‖₂ ‖v‖₂)`. -/
@[nolint defsWithUnderscore]
noncomputable def channelCorr (u v : Fin M → ℂ) : ℝ :=
  ‖star u ⬝ᵥ v‖ / (channelNorm u * channelNorm v)
lemma channelCorr_def (u v : Fin M → ℂ) :
    channelCorr u v = ‖star u ⬝ᵥ v‖ / (channelNorm u * channelNorm v) := by
  unfold channelCorr; rfl
theorem channelCorr_symm (u v : Fin M → ℂ) : channelCorr u v = channelCorr v u := by
  have hdot : star v ⬝ᵥ u = star (star u ⬝ᵥ v) := by simp [dotProduct, star_sum, mul_comm]
  rw [channelCorr_def, channelCorr_def, hdot, norm_star, mul_comm (channelNorm u)]
theorem channelCorr_nonneg (u v : Fin M → ℂ) : 0 ≤ channelCorr u v := channelCorr_def u v ▸
  div_nonneg (norm_nonneg _) (mul_nonneg (channelNorm_nonneg u) (channelNorm_nonneg v))

/-- Cauchy-Schwarz inequality for complex channel vectors: `|uᴴ v| ≤ ‖u‖₂ ‖v‖₂`. -/
theorem norm_dotProduct_le_mul_channelNorm (u v : Fin M → ℂ) :
    ‖star u ⬝ᵥ v‖ ≤ channelNorm u * channelNorm v := by
  have h1 : ‖star u ⬝ᵥ v‖ ≤ ∑ m : Fin M, ‖u m‖ * ‖v m‖ := (norm_sum_le _ _).trans_eq <|
    Finset.sum_congr rfl fun m _ ↦ by rw [norm_mul, Pi.star_apply, norm_star]
  have hcs : (∑ m : Fin M, ‖u m‖ * ‖v m‖) ^ 2 ≤ channelPower u * channelPower v := by
    simpa [channelPower_def] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun m ↦ ‖u m‖) (fun m ↦ ‖v m‖)
  refine h1.trans ?_
  rw [channelNorm_def, channelNorm_def, ← Real.sqrt_mul (channelPower_nonneg u)]
  exact Real.le_sqrt_of_sq_le hcs
theorem channelCorr_le_one (u v : Fin M → ℂ) : channelCorr u v ≤ 1 :=
  channelCorr_def u v ▸ div_le_one_of_le₀ (norm_dotProduct_le_mul_channelNorm u v)
    (mul_nonneg (channelNorm_nonneg u) (channelNorm_nonneg v))

/-- Undirected `ε`-orthogonality graph: distinct
nonzero channel vectors `i ≠ j` are adjacent iff `channelCorr (a i) (a j) < ε`. -/
@[nolint defsWithUnderscore]
def orthogonalityGraph (a : κ → Fin M → ℂ) (ε : ℝ) : SimpleGraph κ where
  Adj i j := i ≠ j ∧ a i ≠ 0 ∧ a j ≠ 0 ∧ channelCorr (a i) (a j) < ε
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2.1, h.2.1, channelCorr_symm _ _ ▸ h.2.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
@[simp] theorem orthogonalityGraph_adj_iff (a : κ → Fin M → ℂ) (ε : ℝ) (i j : κ) :
    (orthogonalityGraph a ε).Adj i j ↔
      i ≠ j ∧ a i ≠ 0 ∧ a j ≠ 0 ∧ channelCorr (a i) (a j) < ε := Iff.rfl
theorem orthogonalityGraph_adj_iff_of_ne_zero {a : κ → Fin M → ℂ} {i j : κ}
    (hi : a i ≠ 0) (hj : a j ≠ 0) (ε : ℝ) :
    (orthogonalityGraph a ε).Adj i j ↔ i ≠ j ∧ channelCorr (a i) (a j) < ε := by simp [hi, hj]
/-- Adjacency matrix `[E]_{i,j}` of `orthogonalityGraph` matches eqs. (26)-(27). -/
theorem orthogonalityGraph_adjMatrix_apply (a : κ → Fin M → ℂ) (ε : ℝ)
    [DecidableRel (orthogonalityGraph a ε).Adj] (ha : ∀ k, a k ≠ 0)
    [DecidableEq κ] [DecidableRel fun i j ↦ channelCorr (a i) (a j) < ε] (i j : κ) :
    (orthogonalityGraph a ε).adjMatrix ℝ i j =
      if i = j then 0 else if channelCorr (a i) (a j) < ε then 1 else 0 := by
  rw [SimpleGraph.adjMatrix_apply]; by_cases hij : i = j <;> simp [hij, ha i, ha j]
theorem orthogonalityGraph_mono (a : κ → Fin M → ℂ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    orthogonalityGraph a ε₁ ≤ orthogonalityGraph a ε₂ :=
  fun _ _ h ↦ ⟨h.1, h.2.1, h.2.2.1, lt_of_lt_of_le h.2.2.2 hε⟩
theorem orthogonalityGraph_eq_bot_of_le_zero (a : κ → Fin M → ℂ) {ε : ℝ} (hε : ε ≤ 0) :
    orthogonalityGraph a ε = ⊥ := by
  ext i j; simp only [orthogonalityGraph_adj_iff, SimpleGraph.bot_adj, iff_false, not_and, not_lt]
  exact fun _ _ _ ↦ le_trans hε (channelCorr_nonneg (a i) (a j))
theorem orthogonalityGraph_eq_top_of_one_lt {a : κ → Fin M → ℂ} (ha : ∀ k, a k ≠ 0)
    {ε : ℝ} (hε : 1 < ε) : orthogonalityGraph a ε = ⊤ := by
  ext i j; simp only [orthogonalityGraph_adj_iff, ha, ne_eq, not_false_eq_true, true_and,
    SimpleGraph.top_adj]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, lt_of_le_of_lt (channelCorr_le_one (a i) (a j)) hε⟩⟩
/-- Characterization of cliques in `orthogonalityGraph` (Definition 2). -/
theorem isClique_orthogonalityGraph_iff (a : κ → Fin M → ℂ) (ε : ℝ) (s : Set κ) :
    (orthogonalityGraph a ε).IsClique s ↔
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i ≠ 0 ∧ a j ≠ 0 ∧ channelCorr (a i) (a j) < ε := by
  rw [SimpleGraph.isClique_iff]
  exact ⟨fun h i hi j hj hij ↦ (h hi hj hij).2, fun h i hi j hj hij ↦ ⟨hij, h i hi j hj hij⟩⟩
/-- Induced subgraph on a vertex subset is complete iff it is a clique (Definition 2). -/
theorem orthogonalityGraph_induce_eq_top (a : κ → Fin M → ℂ) (ε : ℝ) (s : Set κ) :
    (orthogonalityGraph a ε).induce s = ⊤ ↔ (orthogonalityGraph a ε).IsClique s :=
  SimpleGraph.induce_eq_top

/-- Any clique `s` of nonzero channel vectors in `orthogonalityGraph a ε` satisfying
`((s.card - 1 : ℕ) : ℝ) * ε < 1` has linearly independent columns (full column rank). -/
theorem isClique_scheduledSubchannelMatrix_injective
    {a : κ → Fin M → ℂ} {ε : ℝ} {s : Finset κ}
    (hclique : (orthogonalityGraph a ε).IsClique (s : Set κ))
    (ha : ∀ k ∈ s, a k ≠ 0) (hε : ((s.card - 1 : ℕ) : ℝ) * ε < 1) :
    Function.Injective (scheduledSubchannelMatrix a s).mulVec := by
  classical
  change Function.Injective (scheduledSubchannelMatrix a s).mulVecLin
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  by_contra hx0
  have hs_ne : (Finset.univ : Finset s).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hx0; ext j
    exact absurd (hempty ▸ Finset.mem_univ j) (Finset.notMem_empty j)
  let scale : s → ℝ := fun j ↦ ‖x j‖ * channelNorm (a j.1)
  obtain ⟨k, _, hkmax⟩ := Finset.exists_max_image (Finset.univ : Finset s) scale hs_ne
  have hxk_ne : x k ≠ 0 := by
    intro hzero
    apply hx0; ext j
    have hle : ‖x j‖ * channelNorm (a j.1) ≤ 0 := by
      have := hkmax j (Finset.mem_univ j)
      simpa [scale, hzero] using this
    have hnorm_pos : 0 < channelNorm (a j.1) :=
      (channelNorm_pos_iff (a j.1)).mpr (ha j.1 j.2)
    have hxj0 : ‖x j‖ ≤ 0 := nonpos_of_mul_nonpos_left hle hnorm_pos
    exact norm_le_zero_iff.mp hxj0
  have hnk_pos : 0 < channelNorm (a k.1) := (channelNorm_pos_iff (a k.1)).mpr (ha k.1 k.2)
  have hscale_k_pos : 0 < scale k := mul_pos (norm_pos_iff.mpr hxk_ne) hnk_pos
  have hlin : ∑ j : s, x j • a j.1 = 0 := by
    ext m
    have hm := congrFun hx m
    simpa [Matrix.mulVec, dotProduct, scheduledSubchannelMatrix_apply, mul_comm] using hm
  have hdot_zero : star (a k.1) ⬝ᵥ (∑ j : s, x j • a j.1) = 0 := by
    rw [hlin, dotProduct_zero]
  have hsum_expand : star (a k.1) ⬝ᵥ (∑ j : s, x j • a j.1) =
      ∑ j : s, x j * (star (a k.1) ⬝ᵥ a j.1) := by
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hsum_expand, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hdot_zero
  have hdiag : star (a k.1) ⬝ᵥ a k.1 = ((channelNorm (a k.1) ^ 2 : ℝ) : ℂ) := by
    rw [channelNorm_sq, channelPower_def, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have heq_diag : x k * (star (a k.1) ⬝ᵥ a k.1) =
      - ∑ j ∈ Finset.univ.erase k, x j * (star (a k.1) ⬝ᵥ a j.1) :=
    eq_neg_of_add_eq_zero_left hdot_zero
  have hnorm_lhs : ‖x k * (star (a k.1) ⬝ᵥ a k.1)‖ = scale k * channelNorm (a k.1) := by
    rw [norm_mul, hdiag, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), sq, ← mul_assoc]
  have hnorm_rhs : ‖- ∑ j ∈ Finset.univ.erase k, x j * (star (a k.1) ⬝ᵥ a j.1)‖ ≤
      ((s.card - 1 : ℕ) : ℝ) * ε * (scale k * channelNorm (a k.1)) := by
    rw [norm_neg]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j ∈ Finset.univ.erase k,
        ‖x j * (star (a k.1) ⬝ᵥ a j.1)‖ ≤ ε * (scale k * channelNorm (a k.1)) := by
      intro j hj
      have hjk : k.1 ≠ j.1 := fun h ↦ (Finset.ne_of_mem_erase hj) (Subtype.ext h.symm)
      have hadj := (isClique_orthogonalityGraph_iff a ε (s : Set κ)).mp hclique
        k.1 k.2 j.1 j.2 hjk
      have hnj_pos : 0 < channelNorm (a j.1) := (channelNorm_pos_iff (a j.1)).mpr (ha j.1 j.2)
      have hcorr : ‖star (a k.1) ⬝ᵥ a j.1‖ ≤ ε * channelNorm (a k.1) * channelNorm (a j.1) := by
        have := (div_lt_iff₀ (mul_pos hnk_pos hnj_pos)).mp hadj.2.2
        linarith
      have hε_nonneg : 0 ≤ ε :=
        le_trans (channelCorr_nonneg (a k.1) (a j.1)) hadj.2.2.le
      calc ‖x j * (star (a k.1) ⬝ᵥ a j.1)‖
          = ‖x j‖ * ‖star (a k.1) ⬝ᵥ a j.1‖ := norm_mul _ _
        _ ≤ ‖x j‖ * (ε * channelNorm (a k.1) * channelNorm (a j.1)) :=
            mul_le_mul_of_nonneg_left hcorr (norm_nonneg _)
        _ = ε * (scale j * channelNorm (a k.1)) := by
            simp only [scale]; ring
        _ ≤ ε * (scale k * channelNorm (a k.1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hkmax j (Finset.mem_univ j)) hnk_pos.le) hε_nonneg
    calc ∑ j ∈ Finset.univ.erase k, ‖x j * (star (a k.1) ⬝ᵥ a j.1)‖
        ≤ ∑ _j ∈ Finset.univ.erase k, (ε * (scale k * channelNorm (a k.1))) :=
          Finset.sum_le_sum hterm
      _ = (((Finset.univ.erase k).card : ℕ) : ℝ) * (ε * (scale k * channelNorm (a k.1))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((s.card - 1 : ℕ) : ℝ) * ε * (scale k * channelNorm (a k.1)) := by
          simp [Finset.card_erase_of_mem, mul_assoc]
  have h1 : scale k * channelNorm (a k.1) ≤
      ((s.card - 1 : ℕ) : ℝ) * ε * (scale k * channelNorm (a k.1)) :=
    calc scale k * channelNorm (a k.1)
        = ‖x k * (star (a k.1) ⬝ᵥ a k.1)‖ := hnorm_lhs.symm
      _ = ‖- ∑ j ∈ Finset.univ.erase k, x j * (star (a k.1) ⬝ᵥ a j.1)‖ := by rw [heq_diag]
      _ ≤ ((s.card - 1 : ℕ) : ℝ) * ε * (scale k * channelNorm (a k.1)) := hnorm_rhs
  have hprod_pos : 0 < scale k * channelNorm (a k.1) := mul_pos hscale_k_pos hnk_pos
  have hge1 : 1 ≤ ((s.card - 1 : ℕ) : ℝ) * ε := by
    nlinarith
  linarith

/-- Vertex weight `ω(v_k) = \overline{p}_k^{SU}` on the UWG (eq. 28). -/
@[nolint defsWithUnderscore]
noncomputable def vertexWeight (σSq : ℝ) (a : κ → Fin M → ℂ) (Rmin : κ → ℝ) (k : κ) : ℝ :=
  singleUserMinPower a σSq Rmin k
lemma vertexWeight_def (σSq : ℝ) (a : κ → Fin M → ℂ) (Rmin : κ → ℝ) : vertexWeight σSq a Rmin =
    fun k ↦ singleUserMinPower a σSq Rmin k := by unfold vertexWeight; rfl
@[simp] lemma vertexWeight_apply (σSq : ℝ) (a : κ → Fin M → ℂ) (Rmin : κ → ℝ) (k : κ) :
    vertexWeight σSq a Rmin k = singleUserMinPower a σSq Rmin k := by
  unfold vertexWeight; rfl
theorem vertexWeight_nonneg {σSq : ℝ} (hσ : 0 ≤ σSq) (a : κ → Fin M → ℂ)
    {Rmin : κ → ℝ} (hR : ∀ k, 0 ≤ Rmin k) (k : κ) : 0 ≤ vertexWeight σSq a Rmin k :=
  singleUserMinPower_nonneg hσ (hR k)

/-- Sum of vertex weights `∑_{k ∈ s} ω(v_k)` over a finite vertex set `s`. -/
@[nolint defsWithUnderscore]
def cliqueWeightSum (ω : κ → ℝ) (s : Finset κ) : ℝ := ∑ k ∈ s, ω k
lemma cliqueWeightSum_def (ω : κ → ℝ) (s : Finset κ) :
    cliqueWeightSum ω s = ∑ k ∈ s, ω k := by unfold cliqueWeightSum; rfl
@[simp] lemma cliqueWeightSum_empty (ω : κ → ℝ) : cliqueWeightSum ω ∅ = 0 := by
  rw [cliqueWeightSum_def, Finset.sum_empty]
@[simp] lemma cliqueWeightSum_singleton (ω : κ → ℝ) (k : κ) : cliqueWeightSum ω {k} = ω k := by
  rw [cliqueWeightSum_def, Finset.sum_singleton]
lemma cliqueWeightSum_insert [DecidableEq κ] (ω : κ → ℝ) {k : κ} {s : Finset κ} (hk : k ∉ s) :
    cliqueWeightSum ω (insert k s) = cliqueWeightSum ω s + ω k := by
  rw [cliqueWeightSum_def, cliqueWeightSum_def, Finset.sum_insert hk, add_comm]
theorem cliqueWeightSum_mono {ω : κ → ℝ} {s t : Finset κ} (hst : s ⊆ t)
    (hω : ∀ k ∈ t, 0 ≤ ω k) : cliqueWeightSum ω s ≤ cliqueWeightSum ω t :=
  cliqueWeightSum_def ω s ▸ cliqueWeightSum_def ω t ▸
    Finset.sum_le_sum_of_subset_of_nonneg hst fun k hk _ ↦ hω k hk

end UWGModel

/-! ### Figure 3 Seven-Vertex UWG Benchmark -/
section Fig3Benchmark

/-- Adjacency matrix `E ∈ {0, 1}^{7 × 7}` of the 7-vertex graph in Figure 3. -/
@[nolint defsWithUnderscore]
def fig3AdjacencyMatrix : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of ![![0, 1, 0, 0, 0, 0, 0], ![1, 0, 1, 1, 0, 0, 0], ![0, 1, 0, 1, 1, 0, 0],
    ![0, 1, 1, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0]]
lemma fig3AdjacencyMatrix_def : fig3AdjacencyMatrix = Matrix.of
    ![![0, 1, 0, 0, 0, 0, 0], ![1, 0, 1, 1, 0, 0, 0], ![0, 1, 0, 1, 1, 0, 0],
      ![0, 1, 1, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0]] := by unfold fig3AdjacencyMatrix; rfl

/-- Simple graph on `Fin 7` (vertices `v_1 .. v_7` as `0 .. 6`) from Figure 3. -/
@[nolint defsWithUnderscore]
def fig3Graph : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨
    (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 5)
lemma fig3Graph_adj_iff (i j : Fin 7) :
    fig3Graph.Adj i j ↔ i ≠ j ∧
      (((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨
        (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 5)) ∨
       ((j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 2) ∨ (j = 1 ∧ i = 3) ∨
        (j = 2 ∧ i = 3) ∨ (j = 2 ∧ i = 4) ∨ (j = 3 ∧ i = 5))) := by
  unfold fig3Graph; exact SimpleGraph.fromRel_adj _ i j
@[nolint defsWithUnderscore]
instance instDecidableRelFig3GraphAdj : DecidableRel fig3Graph.Adj :=
  fun i j ↦ decidable_of_iff' _ (fig3Graph_adj_iff i j)
theorem fig3AdjacencyMatrix_isAdjMatrix : fig3AdjacencyMatrix.IsAdjMatrix where
  zero_or_one i j := by rw [fig3AdjacencyMatrix_def]; fin_cases i <;> fin_cases j <;> simp
  symm := by ext i j; rw [fig3AdjacencyMatrix_def]; fin_cases i <;> fin_cases j <;> simp
  apply_diag i := by rw [fig3AdjacencyMatrix_def]; fin_cases i <;> simp
theorem fig3Graph_adjMatrix_eq : fig3Graph.adjMatrix ℝ = fig3AdjacencyMatrix := by
  ext i j; rw [SimpleGraph.adjMatrix_apply, fig3AdjacencyMatrix_def]
  fin_cases i <;> fin_cases j <;> simp [fig3Graph_adj_iff]
theorem fig3Graph_isNClique_123 : fig3Graph.IsNClique 3 ({1, 2, 3} : Finset (Fin 7)) := by
  rw [SimpleGraph.is3Clique_triple_iff]; refine ⟨?_, ?_, ?_⟩ <;> simp [fig3Graph_adj_iff]
theorem fig3Graph_isIsolated_6 : fig3Graph.IsIsolated 6 := fun w ↦ by
  fin_cases w <;> simp [fig3Graph_adj_iff]
/-- `{1, 2, 3}` (`{v_2, v_3, v_4}`) is a maximum clique in `fig3Graph`. -/
theorem fig3Graph_isMaximumClique_123 :
    fig3Graph.IsMaximumClique ({1, 2, 3} : Finset (Fin 7)) := by
  refine ⟨fig3Graph_isNClique_123.isClique, fun t ht ↦ ?_⟩
  have hc : ({1, 2, 3} : Finset (Fin 7)).card = 3 := by decide
  rw [hc]
  have bound {u : Fin 7} {s : Finset (Fin 7)} (hu : u ∈ s) (hs : s.card ≤ 3)
      (h : ∀ x ∈ t, x ≠ u → x ∈ s) : t.card ≤ 3 :=
    (Finset.card_le_card fun x hx ↦ (eq_or_ne x u).elim (· ▸ hu) (h x hx)).trans hs
  by_cases h0 : (0 : Fin 7) ∈ t
  · exact bound (by decide : (0 : Fin 7) ∈ ({0, 1} : Finset _)) (by decide) fun x hx hn ↦ by
      have := ht hx h0 hn; fin_cases x <;> simp_all [fig3Graph_adj_iff]
  · by_cases h4 : (4 : Fin 7) ∈ t
    · exact bound (by decide : (4 : Fin 7) ∈ ({2, 4} : Finset _)) (by decide) fun x hx hn ↦ by
        have := ht hx h4 hn; fin_cases x <;> simp_all [fig3Graph_adj_iff]
    · by_cases h5 : (5 : Fin 7) ∈ t
      · exact bound (by decide : (5 : Fin 7) ∈ ({3, 5} : Finset _)) (by decide) fun x hx hn ↦ by
          have := ht hx h5 hn; fin_cases x <;> simp_all [fig3Graph_adj_iff]
      · by_cases h6 : (6 : Fin 7) ∈ t
        · exact bound (by decide : (6 : Fin 7) ∈ ({6} : Finset _)) (by decide) fun x hx hn ↦
            absurd (ht h6 hx hn.symm) (fig3Graph_isIsolated_6 x)
        · exact (Finset.card_le_card fun x hx ↦ by fin_cases x <;> simp_all).trans hc.le
theorem fig3Graph_cliqueNum_eq : fig3Graph.cliqueNum = 3 :=
  (SimpleGraph.maximumClique_card_eq_cliqueNum ({1, 2, 3} : Finset (Fin 7))
    fig3Graph_isMaximumClique_123).symm ▸ by decide

end Fig3Benchmark

/-! ### Clique Search Problem P_3 and Algorithm 1 (CBS) -/

section CliqueSearchAndCBS
variable {κ : Type*}

/-- Feasibility predicate for problem `P_3` (eq. 29). -/
@[nolint defsWithUnderscore]
def IsP3FeasibleClique (G : SimpleGraph κ) (ω : κ → ℝ) (Pmax : ℝ) (s : Finset κ) : Prop :=
  G.IsClique (s : Set κ) ∧ cliqueWeightSum ω s ≤ Pmax
lemma isP3FeasibleClique_def (G : SimpleGraph κ) (ω : κ → ℝ) (Pmax : ℝ) (s : Finset κ) :
    IsP3FeasibleClique G ω Pmax s = (G.IsClique (s : Set κ) ∧ cliqueWeightSum ω s ≤ Pmax) := by
  unfold IsP3FeasibleClique; rfl
@[simp] theorem isP3FeasibleClique_iff (G : SimpleGraph κ) (ω : κ → ℝ) (Pmax : ℝ) (s : Finset κ) :
    IsP3FeasibleClique G ω Pmax s ↔ G.IsClique (s : Set κ) ∧ cliqueWeightSum ω s ≤ Pmax := by
  rw [isP3FeasibleClique_def]
theorem isP3FeasibleClique_empty (G : SimpleGraph κ) (ω : κ → ℝ) {Pmax : ℝ} (hP : 0 ≤ Pmax) :
    IsP3FeasibleClique G ω Pmax ∅ := by simp [hP]

/-- Optimality predicate for problem `P_3` (eq. 29). -/
@[nolint defsWithUnderscore]
def IsP3OptimalClique (G : SimpleGraph κ) (ω : κ → ℝ) (Pmax : ℝ) (s : Finset κ) : Prop :=
  IsP3FeasibleClique G ω Pmax s ∧ ∀ t : Finset κ, IsP3FeasibleClique G ω Pmax t → t.card ≤ s.card
lemma isP3OptimalClique_def (G : SimpleGraph κ) (ω : κ → ℝ) (Pmax : ℝ) (s : Finset κ) :
    IsP3OptimalClique G ω Pmax s = (IsP3FeasibleClique G ω Pmax s ∧
      ∀ t : Finset κ, IsP3FeasibleClique G ω Pmax t → t.card ≤ s.card) := by
  unfold IsP3OptimalClique; rfl
@[simp] theorem isP3OptimalClique_iff (G : SimpleGraph κ) (ω : κ → ℝ) (Pmax : ℝ) (s : Finset κ) :
    IsP3OptimalClique G ω Pmax s ↔ IsP3FeasibleClique G ω Pmax s ∧
      ∀ t : Finset κ, IsP3FeasibleClique G ω Pmax t → t.card ≤ s.card := by
  rw [isP3OptimalClique_def]
theorem exists_isP3OptimalClique [Finite κ] (G : SimpleGraph κ) (ω : κ → ℝ) {Pmax : ℝ}
    (hP : 0 ≤ Pmax) : ∃ s : Finset κ, IsP3OptimalClique G ω Pmax s := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun s : Finset κ ↦ IsP3FeasibleClique G ω Pmax s) Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isP3FeasibleClique_empty G ω hP⟩⟩
  exact ⟨s, (Finset.mem_filter.mp hs).2,
    fun t ht ↦ hmax t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)⟩

/-- Selection of a minimizer of `f : κ → ℝ` over a nonempty finite set `s`. -/
@[nolint defsWithUnderscore]
noncomputable def argminFinset (s : Finset κ) (hs : s.Nonempty) (f : κ → ℝ) : κ :=
  (Finset.exists_min_image s f hs).choose
lemma argminFinset_def (s : Finset κ) (hs : s.Nonempty) (f : κ → ℝ) :
    argminFinset s hs f = (Finset.exists_min_image s f hs).choose := by unfold argminFinset; rfl
theorem argminFinset_mem (s : Finset κ) (hs : s.Nonempty) (f : κ → ℝ) : argminFinset s hs f ∈ s :=
  argminFinset_def s hs f ▸ (Finset.exists_min_image s f hs).choose_spec.1
theorem argminFinset_le (s : Finset κ) (hs : s.Nonempty) (f : κ → ℝ) {y : κ} (hy : y ∈ s) :
    f (argminFinset s hs f) ≤ f y :=
  argminFinset_def s hs f ▸ (Finset.exists_min_image s f hs).choose_spec.2 y hy
theorem argminFinset_eq_of_lt {s : Finset κ} (hs : s.Nonempty) {f : κ → ℝ} {x : κ}
    (hx : x ∈ s) (hlt : ∀ y ∈ s, y ≠ x → f x < f y) : argminFinset s hs f = x := by
  by_contra hne
  exact absurd (argminFinset_le s hs f hx) (not_le.mpr (hlt _ (argminFinset_mem s hs f) hne))

/-- Selection of a maximizer of `f : κ → ℝ` over a nonempty finite set `s`. -/
@[nolint defsWithUnderscore]
noncomputable def argmaxFinset (s : Finset κ) (hs : s.Nonempty) (f : κ → ℝ) : κ :=
  (Finset.exists_max_image s f hs).choose
lemma argmaxFinset_def (s : Finset κ) (hs : s.Nonempty) (f : κ → ℝ) :
    argmaxFinset s hs f = (Finset.exists_max_image s f hs).choose := by unfold argmaxFinset; rfl
theorem argmaxFinset_mem (s : Finset κ) (hs : s.Nonempty) (f : κ → ℝ) : argmaxFinset s hs f ∈ s :=
  argmaxFinset_def s hs f ▸ (Finset.exists_max_image s f hs).choose_spec.1
theorem le_argmaxFinset (s : Finset κ) (hs : s.Nonempty) (f : κ → ℝ) {y : κ} (hy : y ∈ s) :
    f y ≤ f (argmaxFinset s hs f) :=
  argmaxFinset_def s hs f ▸ (Finset.exists_max_image s f hs).choose_spec.2 y hy

private lemma card_filter_adj_lt (G : SimpleGraph κ) [DecidableRel G.Adj] {nbrs : Finset κ}
    {v : κ} (hv : v ∈ nbrs) : (nbrs.filter (G.Adj v)).card < nbrs.card :=
  Finset.card_lt_card <| (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
    ⟨v, hv, by simp⟩

/-- Greedy loop of Algorithm 1 (CBS): inserts the minimum-weight
candidate neighbor `v` and exits before incrementing `n` (returning `clique`) once
`Pmax ≤ cliqueWeightSum ω clique'` or `nbrs` becomes empty. -/
@[nolint defsWithUnderscore]
noncomputable def cbsLoop [DecidableEq κ] (G : SimpleGraph κ) [DecidableRel G.Adj]
    (ω : κ → ℝ) (Pmax : ℝ) (clique nbrs : Finset κ) : Finset κ :=
  if hN : nbrs.Nonempty then
    let v := argminFinset nbrs hN ω
    let clique' := insert v clique
    if Pmax ≤ cliqueWeightSum ω clique' then clique
    else cbsLoop G ω Pmax clique' (nbrs.filter (G.Adj v))
  else clique
termination_by nbrs.card
decreasing_by exact card_filter_adj_lt G (argminFinset_mem nbrs hN ω)
lemma cbsLoop_def [DecidableEq κ] (G : SimpleGraph κ) [DecidableRel G.Adj] (ω : κ → ℝ)
    (Pmax : ℝ) (clique nbrs : Finset κ) : cbsLoop G ω Pmax clique nbrs =
      if hN : nbrs.Nonempty then
        let v := argminFinset nbrs hN ω
        let clique' := insert v clique
        if Pmax ≤ cliqueWeightSum ω clique' then clique
        else cbsLoop G ω Pmax clique' (nbrs.filter (G.Adj v))
      else clique := by rw [cbsLoop]

/-- Clique Search-Based Scheduling (CBS, Algorithm 1). -/
@[nolint defsWithUnderscore]
noncomputable def cbsAlgo [DecidableEq κ] (G : SimpleGraph κ) [DecidableRel G.Adj] (ω : κ → ℝ)
    (Pmax : ℝ) (V : Finset κ) : Finset κ :=
  if hV : V.Nonempty then
    let v0 := argminFinset V hV ω; cbsLoop G ω Pmax {v0} (V.filter (G.Adj v0))
  else ∅
lemma cbsAlgo_def [DecidableEq κ] (G : SimpleGraph κ) [DecidableRel G.Adj] (ω : κ → ℝ) (Pmax : ℝ)
    (V : Finset κ) : cbsAlgo G ω Pmax V = if hV : V.Nonempty then
      let v0 := argminFinset V hV ω; cbsLoop G ω Pmax {v0} (V.filter (G.Adj v0)) else ∅ := by
  unfold cbsAlgo; rfl

private theorem cbsLoop_invariant [DecidableEq κ] (G : SimpleGraph κ) [DecidableRel G.Adj]
    (ω : κ → ℝ) (Pmax : ℝ) (V clique nbrs : Finset κ) (hsub : clique ⊆ V) (hnbr : nbrs ⊆ V)
    (hclique : G.IsClique (clique : Set κ)) (hadj : ∀ u ∈ nbrs, ∀ w ∈ clique, G.Adj w u) :
    cbsLoop G ω Pmax clique nbrs ⊆ V ∧
      G.IsClique ((cbsLoop G ω Pmax clique nbrs : Finset κ) : Set κ) ∧
      (cliqueWeightSum ω clique < Pmax →
        cliqueWeightSum ω (cbsLoop G ω Pmax clique nbrs) < Pmax) ∧
      (cliqueWeightSum ω clique ≤ Pmax →
        cliqueWeightSum ω (cbsLoop G ω Pmax clique nbrs) ≤ Pmax) ∧
      (clique.Nonempty → (cbsLoop G ω Pmax clique nbrs).Nonempty) := by
  rw [cbsLoop_def]; split_ifs with hN
  · dsimp only; split_ifs with hge
    · exact ⟨hsub, hclique, id, id, id⟩
    · set v := argminFinset nbrs hN ω
      have hv := argminFinset_mem nbrs hN ω
      have ih := cbsLoop_invariant G ω Pmax V (insert v clique) (nbrs.filter (G.Adj v))
        (Finset.insert_subset (hnbr hv) hsub) ((Finset.filter_subset _ _).trans hnbr)
        (by rw [Finset.coe_insert, SimpleGraph.isClique_insert]
            exact ⟨hclique, fun w hw _ ↦ (hadj v hv w hw).symm⟩)
        (fun u hu w hw ↦ (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ (Finset.mem_filter.mp hu).2)
          (hadj u (Finset.mem_filter.mp hu).1 w))
      exact ⟨ih.1, ih.2.1, fun _ ↦ ih.2.2.1 (lt_of_not_ge hge),
        fun _ ↦ ih.2.2.2.1 (lt_of_not_ge hge).le, fun _ ↦ ih.2.2.2.2 (Finset.insert_nonempty _ _)⟩
  · exact ⟨hsub, hclique, id, id, id⟩
termination_by nbrs.card
decreasing_by exact card_filter_adj_lt G (argminFinset_mem nbrs hN ω)

private theorem cbsAlgo_invariant [DecidableEq κ] (G : SimpleGraph κ) [DecidableRel G.Adj]
    (ω : κ → ℝ) (Pmax : ℝ) {V : Finset κ} (hV : V.Nonempty) :
    let v0 := argminFinset V hV ω
    cbsAlgo G ω Pmax V ⊆ V ∧ G.IsClique ((cbsAlgo G ω Pmax V : Finset κ) : Set κ) ∧
      (ω v0 < Pmax → cliqueWeightSum ω (cbsAlgo G ω Pmax V) < Pmax) ∧
      (ω v0 ≤ Pmax → cliqueWeightSum ω (cbsAlgo G ω Pmax V) ≤ Pmax) ∧
      (cbsAlgo G ω Pmax V).Nonempty := by
  rw [cbsAlgo_def]; split_ifs; set v0 := argminFinset V hV ω
  have hinv := cbsLoop_invariant G ω Pmax V {v0} (V.filter (G.Adj v0))
    (Finset.singleton_subset_iff.mpr (argminFinset_mem V hV ω)) (Finset.filter_subset _ _)
    (by simp) fun u hu w hw ↦ (Finset.mem_singleton.mp hw) ▸ (Finset.mem_filter.mp hu).2
  exact ⟨hinv.1, hinv.2.1,
    fun h ↦ hinv.2.2.1 (by simpa [cliqueWeightSum_singleton] using h),
    fun h ↦ hinv.2.2.2.1 (by simpa [cliqueWeightSum_singleton] using h),
    hinv.2.2.2.2 (Finset.singleton_nonempty _)⟩

theorem cbsAlgo_subset [DecidableEq κ] (G : SimpleGraph κ) [DecidableRel G.Adj] (ω : κ → ℝ)
    (Pmax : ℝ) (V : Finset κ) : cbsAlgo G ω Pmax V ⊆ V := by
  by_cases hV : V.Nonempty
  · exact (cbsAlgo_invariant G ω Pmax hV).1
  · rw [cbsAlgo_def]; split_ifs; exact Finset.empty_subset V
theorem cbsAlgo_isClique [DecidableEq κ] (G : SimpleGraph κ) [DecidableRel G.Adj] (ω : κ → ℝ)
    (Pmax : ℝ) (V : Finset κ) : G.IsClique ((cbsAlgo G ω Pmax V : Finset κ) : Set κ) := by
  by_cases hV : V.Nonempty
  · exact (cbsAlgo_invariant G ω Pmax hV).2.1
  · rw [cbsAlgo_def]; split_ifs; simp
theorem cbsAlgo_nonempty [DecidableEq κ] (G : SimpleGraph κ) [DecidableRel G.Adj] (ω : κ → ℝ)
    (Pmax : ℝ) {V : Finset κ} (hV : V.Nonempty) : (cbsAlgo G ω Pmax V).Nonempty :=
  (cbsAlgo_invariant G ω Pmax hV).2.2.2.2
/-- Whenever `ω v0 < Pmax`, `cbsAlgo` preserves strict weight feasibility `Ω < Pmax`
because Algorithm 1 exits before incrementing `n` when `Ω^{(n+1)} ≥ Pmax`. -/
theorem cbsAlgo_weight_lt [DecidableEq κ] (G : SimpleGraph κ) [DecidableRel G.Adj] (ω : κ → ℝ)
    (Pmax : ℝ) {V : Finset κ} (hV : V.Nonempty) (h0 : ω (argminFinset V hV ω) < Pmax) :
    cliqueWeightSum ω (cbsAlgo G ω Pmax V) < Pmax :=
  (cbsAlgo_invariant G ω Pmax hV).2.2.1 h0
/-- Whenever `ω v0 ≤ Pmax` on a nonempty pool `V`, `cbsAlgo` returns a `P_3`-feasible clique. -/
theorem cbsAlgo_isP3Feasible [DecidableEq κ] (G : SimpleGraph κ) [DecidableRel G.Adj]
    (ω : κ → ℝ) (Pmax : ℝ) {V : Finset κ} (hV : V.Nonempty)
    (h0 : ω (argminFinset V hV ω) ≤ Pmax) :
    IsP3FeasibleClique G ω Pmax (cbsAlgo G ω Pmax V) :=
  ⟨cbsAlgo_isClique G ω Pmax V, (cbsAlgo_invariant G ω Pmax hV).2.2.2.1 h0⟩
/-- Guarded CBS cleanly returns `{v0}` when `v0` is isolated (`N^{(0)} = ∅`). -/
theorem cbsAlgo_eq_singleton_of_isIsolated [DecidableEq κ] (G : SimpleGraph κ)
    [DecidableRel G.Adj] (ω : κ → ℝ) (Pmax : ℝ) {V : Finset κ} (hV : V.Nonempty)
    (hiso : G.IsIsolated (argminFinset V hV ω)) : cbsAlgo G ω Pmax V = {argminFinset V hV ω} := by
  rw [cbsAlgo_def]; split_ifs; dsimp only; rw [cbsLoop_def]
  rw [Finset.filter_eq_empty_iff.mpr fun x _ ↦ hiso x]
  split_ifs with hN <;> first | exact absurd hN Finset.not_nonempty_empty | rfl

/-- When `Pmax ≤ 2 * ω v0` at the minimum-weight vertex `v0`, `cbsAlgo` returns `{v0}`. -/
theorem cbsAlgo_eq_singleton_of_le_two_mul_min [DecidableEq κ] (G : SimpleGraph κ)
    [DecidableRel G.Adj] (ω : κ → ℝ) (Pmax : ℝ) {V : Finset κ} (hV : V.Nonempty)
    (hmin : Pmax ≤ 2 * ω (argminFinset V hV ω)) :
    cbsAlgo G ω Pmax V = {argminFinset V hV ω} := by
  rw [cbsAlgo_def]; split_ifs; dsimp only; rw [cbsLoop_def]; split_ifs with hN
  · set v0 := argminFinset V hV ω
    set v := argminFinset (V.filter (G.Adj v0)) hN ω
    have hv : v ∈ V.filter (G.Adj v0) := argminFinset_mem (V.filter (G.Adj v0)) hN ω
    have hvV : v ∈ V := (Finset.mem_filter.mp hv).1
    have hvne : v ≠ v0 := fun h ↦ G.loopless.irrefl v0 (h ▸ (Finset.mem_filter.mp hv).2)
    have hsum : Pmax ≤ cliqueWeightSum ω (insert v {v0}) := by
      rw [cliqueWeightSum_insert ω (Finset.notMem_singleton.mpr hvne), cliqueWeightSum_singleton]
      linarith [argminFinset_le V hV ω hvV]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hsum h
  · rfl

/-- Even when `Pmax < ω v0` on nonnegative weights (so no nonempty clique is `P_3`-feasible),
`cbsAlgo` exits on the first iteration returning `{v0}`. -/
theorem cbsAlgo_eq_singleton_of_lt_min [DecidableEq κ] (G : SimpleGraph κ)
    [DecidableRel G.Adj] (ω : κ → ℝ) (Pmax : ℝ) {V : Finset κ} (hV : V.Nonempty)
    (hω : ∀ v ∈ V, 0 ≤ ω v) (hlt : Pmax < ω (argminFinset V hV ω)) :
    cbsAlgo G ω Pmax V = {argminFinset V hV ω} :=
  cbsAlgo_eq_singleton_of_le_two_mul_min G ω Pmax hV <| by
    linarith [hω _ (argminFinset_mem V hV ω)]

/-- On Figure 3, when `1, 2, 3` (`v_2, v_3, v_4`) have strictly smallest weights with
`ω 1 + ω 2 < Pmax` and `ω 1 + ω 2 + ω 3 < Pmax`, `cbsAlgo` recovers `{1, 2, 3}`. -/
theorem cbsAlgo_fig3Graph_eq (ω : Fin 7 → ℝ) (Pmax : ℝ) (h12 : ω 1 < ω 2) (h23 : ω 2 < ω 3)
    (h30 : ω 3 < ω 0) (h34 : ω 3 < ω 4) (h35 : ω 3 < ω 5) (h36 : ω 3 < ω 6)
    (hsum12 : ω 1 + ω 2 < Pmax) (hsum123 : ω 1 + ω 2 + ω 3 < Pmax) :
    cbsAlgo fig3Graph ω Pmax Finset.univ = ({1, 2, 3} : Finset (Fin 7)) := by
  have hv0 (h) : argminFinset Finset.univ h ω = 1 := argminFinset_eq_of_lt h
    (Finset.mem_univ _) fun y _ hy ↦ by fin_cases y <;> simp_all <;> linarith
  have hv1 (h) : argminFinset ({0, 2, 3} : Finset (Fin 7)) h ω = 2 := argminFinset_eq_of_lt h
    (by decide : (2 : Fin 7) ∈ _) fun y hy hne ↦ by fin_cases y <;> simp_all; linarith
  have hv2 (h) : argminFinset ({3} : Finset (Fin 7)) h ω = 3 :=
    Finset.mem_singleton.mp (argminFinset_mem _ h ω)
  have h0 : (Finset.univ.filter (fig3Graph.Adj 1) : Finset (Fin 7)) = {0, 2, 3} := by
    ext x; fin_cases x <;> simp [fig3Graph_adj_iff]
  have h1 : (({0, 2, 3} : Finset (Fin 7)).filter (fig3Graph.Adj 2)) = {3} := by
    ext x; fin_cases x <;> simp [fig3Graph_adj_iff]
  have h2 : (({3} : Finset (Fin 7)).filter (fig3Graph.Adj 3)) = ∅ := by
    ext x; fin_cases x <;> simp [fig3Graph_adj_iff]
  have hset : ({3, 2, 1} : Finset (Fin 7)) = {1, 2, 3} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [cbsAlgo_def]; split_ifs with hV
  · dsimp only; rw [hv0, h0, cbsLoop_def]; split_ifs with hN1
    · dsimp only; split_ifs with h1'
      · exact absurd (by rwa [hv1, cliqueWeightSum_insert ω (by decide),
          cliqueWeightSum_singleton] at h1') (not_le.mpr hsum12)
      · rw [hv1, h1, cbsLoop_def]; split_ifs with hN2
        · dsimp only; split_ifs with h2'
          · exact absurd (by rwa [hv2, cliqueWeightSum_insert ω (by decide),
              cliqueWeightSum_insert ω (by decide), cliqueWeightSum_singleton] at h2')
              (not_le.mpr hsum123)
          · rw [hv2, h2, cbsLoop_def]; split_ifs with hN3
            · exact absurd hN3 Finset.not_nonempty_empty
            · exact hset
        · exact absurd (by decide) hN2
    · exact absurd (by decide) hN1
  · exact absurd Finset.univ_nonempty hV

end CliqueSearchAndCBS

/-! ### Submatrix Channel Rank Preservation and Algorithm 2 (User Removal) -/
section UserRemoval
variable {M : ℕ} {κ : Type*}

/-- Scheduled channel matrix `A_s ∈ ℂ^{M × |s|}` restricted to `s : Finset κ`. -/
@[nolint defsWithUnderscore]
def subChannelMatrix (a : κ → Fin M → ℂ) (s : Finset κ) : Matrix (Fin M) s ℂ :=
  scheduledChannelMatrix (fun k : s ↦ a k.1)
lemma subChannelMatrix_def (a : κ → Fin M → ℂ) (s : Finset κ) :
    subChannelMatrix a s = scheduledChannelMatrix (fun k : s ↦ a k.1) := by
  unfold subChannelMatrix; rfl
@[simp] lemma subChannelMatrix_apply (a : κ → Fin M → ℂ) (s : Finset κ) (m : Fin M) (k : s) :
    subChannelMatrix a s m k = a k.1 m := by
  rw [subChannelMatrix_def, scheduledChannelMatrix_apply]

/-- Full column rank of `subChannelMatrix a s` passes to every subset `s' ⊆ s`. -/
theorem scheduledChannelMatrix_sub_injective {a : κ → Fin M → ℂ} {s' s : Finset κ}
    (hsub : s' ⊆ s) (hA : Function.Injective (subChannelMatrix a s).mulVec) :
    Function.Injective (subChannelMatrix a s').mulVec := by
  classical
  intro u v huv
  let pad (w : s' → ℂ) : s → ℂ := fun k ↦ if hk : k.1 ∈ s' then w ⟨k.1, hk⟩ else 0
  have hext (w : s' → ℂ) : (subChannelMatrix a s).mulVec (pad w) =
      (subChannelMatrix a s').mulVec w := by
    ext m; let g : κ → ℂ := fun k ↦ if hk : k ∈ s' then a k m * w ⟨k, hk⟩ else 0
    have h1 : (subChannelMatrix a s).mulVec (pad w) m =
        ∑ k : s, (fun x ↦ if x ∈ s' then g x else 0) k.1 := by
      simp only [Matrix.mulVec, dotProduct, subChannelMatrix_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; by_cases hk : k.1 ∈ s' <;> simp [pad, g, hk]
    have h2 : (subChannelMatrix a s').mulVec w m = ∑ k : s', g k.1 := by
      simp only [Matrix.mulVec, dotProduct, subChannelMatrix_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [g, k.2]
    rw [h1, h2, Finset.sum_coe_sort s (fun x ↦ if x ∈ s' then g x else 0),
      Finset.sum_coe_sort s' g, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hsub]
  have huv' := hA ((hext u).trans (huv.trans (hext v).symm))
  ext ⟨k, hk⟩; simpa [pad, hk] using congrFun huv' ⟨k, hsub hk⟩

theorem scheduledChannelMatrix_subset_injective [Fintype κ] {a : κ → Fin M → ℂ}
    (hA : Function.Injective (scheduledChannelMatrix a).mulVec) (s : Finset κ) :
    Function.Injective (subChannelMatrix a s).mulVec := by
  refine scheduledChannelMatrix_sub_injective (Finset.subset_univ s) fun u v huv ↦ ?_
  have hext (w : ↥(Finset.univ : Finset κ) → ℂ) :
      (scheduledChannelMatrix a).mulVec (fun k ↦ w ⟨k, Finset.mem_univ k⟩) =
        (subChannelMatrix a Finset.univ).mulVec w := by
    ext m
    simp only [Matrix.mulVec, dotProduct, scheduledChannelMatrix_apply, subChannelMatrix_apply]
    exact (Finset.sum_coe_sort Finset.univ (fun k ↦ a k m * w ⟨k, Finset.mem_univ k⟩)).symm
  have huv' := hA ((hext u).trans (huv.trans (hext v).symm))
  ext k; exact congrFun huv' k.1

theorem gramMatrix_subChannelMatrix_posDef {a : κ → Fin M → ℂ} {s' s : Finset κ}
    (hsub : s' ⊆ s) (hA : Function.Injective (subChannelMatrix a s).mulVec) :
    (gramMatrix (subChannelMatrix a s')).PosDef :=
  gramMatrix_posDef (scheduledChannelMatrix_sub_injective hsub hA)

/-- Minimum allocated power `\overline{p}_k` for `k ∈ s` under ZF precoding (Remark 1, eq. 18). -/
@[nolint defsWithUnderscore]
noncomputable def p2MinRequiredPower [DecidableEq κ] (a : κ → Fin M → ℂ) (Rmin : κ → ℝ)
    (σSq : ℝ) (s : Finset κ) (k : s) : ℝ :=
  σSq * ((2 : ℝ) ^ Rmin k.1 - 1) * ((gramMatrix (subChannelMatrix a s))⁻¹ k k).re
lemma p2MinRequiredPower_def [DecidableEq κ] (a : κ → Fin M → ℂ) (Rmin : κ → ℝ) (σSq : ℝ)
    (s : Finset κ) (k : s) : p2MinRequiredPower a Rmin σSq s k =
      σSq * ((2 : ℝ) ^ Rmin k.1 - 1) * ((gramMatrix (subChannelMatrix a s))⁻¹ k k).re := by
  unfold p2MinRequiredPower; rfl
theorem p2MinRequiredPower_nonneg [DecidableEq κ] {a : κ → Fin M → ℂ} {Rmin : κ → ℝ} {σSq : ℝ}
    (hσ : 0 ≤ σSq) {s : Finset κ} (hR : ∀ k ∈ s, 0 ≤ Rmin k)
    (hA : Function.Injective (subChannelMatrix a s).mulVec) (k : s) :
    0 ≤ p2MinRequiredPower a Rmin σSq s k :=
  p2MinRequiredPower_def a Rmin σSq s k ▸ mul_nonneg (mul_nonneg hσ (sub_nonneg.mpr
    (Real.one_le_rpow (by norm_num) (hR k.1 k.2)))) (gramMatrix_inv_diag_pos hA k).1.le

/-- Sum of minimum required powers `∑_{k ∈ s} \overline{p}_k` for `P_2` feasibility (eq. 18). -/
@[nolint defsWithUnderscore]
noncomputable def p2TotalMinPower [DecidableEq κ] (a : κ → Fin M → ℂ) (Rmin : κ → ℝ) (σSq : ℝ)
    (s : Finset κ) : ℝ := ∑ k : s, p2MinRequiredPower a Rmin σSq s k
lemma p2TotalMinPower_def [DecidableEq κ] (a : κ → Fin M → ℂ) (Rmin : κ → ℝ) (σSq : ℝ)
    (s : Finset κ) : p2TotalMinPower a Rmin σSq s =
      ∑ k : s, p2MinRequiredPower a Rmin σSq s k := by unfold p2TotalMinPower; rfl
@[simp] theorem p2TotalMinPower_empty [DecidableEq κ] (a : κ → Fin M → ℂ) (Rmin : κ → ℝ)
    (σSq : ℝ) : p2TotalMinPower a Rmin σSq ∅ = 0 := by rw [p2TotalMinPower_def]; simp
theorem p2TotalMinPower_nonneg [DecidableEq κ] {a : κ → Fin M → ℂ} {Rmin : κ → ℝ} {σSq : ℝ}
    (hσ : 0 ≤ σSq) {s : Finset κ} (hR : ∀ k ∈ s, 0 ≤ Rmin k)
    (hA : Function.Injective (subChannelMatrix a s).mulVec) :
    0 ≤ p2TotalMinPower a Rmin σSq s :=
  p2TotalMinPower_def a Rmin σSq s ▸
    Finset.sum_nonneg fun k _ ↦ p2MinRequiredPower_nonneg hσ hR hA k

/-- `P_2` power-budget feasibility criterion (Remark 1, eq. 18). -/
@[nolint defsWithUnderscore]
def IsP2FeasibleByPower [DecidableEq κ] (a : κ → Fin M → ℂ) (Rmin : κ → ℝ) (σSq Pmax : ℝ)
    (s : Finset κ) : Prop := p2TotalMinPower a Rmin σSq s ≤ Pmax
lemma isP2FeasibleByPower_def [DecidableEq κ] (a : κ → Fin M → ℂ) (Rmin : κ → ℝ) (σSq Pmax : ℝ)
    (s : Finset κ) :
    IsP2FeasibleByPower a Rmin σSq Pmax s = (p2TotalMinPower a Rmin σSq s ≤ Pmax) := by
  unfold IsP2FeasibleByPower; rfl
@[simp] theorem isP2FeasibleByPower_iff [DecidableEq κ] (a : κ → Fin M → ℂ) (Rmin : κ → ℝ)
    (σSq Pmax : ℝ) (s : Finset κ) :
    IsP2FeasibleByPower a Rmin σSq Pmax s ↔ p2TotalMinPower a Rmin σSq s ≤ Pmax := by
  rw [isP2FeasibleByPower_def]
theorem isP2FeasibleByPower_empty [DecidableEq κ] (a : κ → Fin M → ℂ) (Rmin : κ → ℝ) (σSq : ℝ)
    {Pmax : ℝ} (hP : 0 ≤ Pmax) : IsP2FeasibleByPower a Rmin σSq Pmax ∅ := by simpa using hP

/-- User Removal procedure (Algorithm 2): repeatedly removes the
user with minimum channel power `‖a_k‖₂²` while `s` is nonempty and `¬ feasible s`. -/
@[nolint defsWithUnderscore]
noncomputable def userRemovalAlgo [DecidableEq κ] (a : κ → Fin M → ℂ)
    (feasible : Finset κ → Prop) [DecidablePred feasible] (s : Finset κ) : Finset κ :=
  if hs : s.Nonempty then
    if feasible s then s
    else userRemovalAlgo a feasible (s.erase (argminFinset s hs (fun k ↦ channelPower (a k))))
  else ∅
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem (argminFinset_mem s hs _)
lemma userRemovalAlgo_def [DecidableEq κ] (a : κ → Fin M → ℂ) (feasible : Finset κ → Prop)
    [DecidablePred feasible] (s : Finset κ) : userRemovalAlgo a feasible s =
      if hs : s.Nonempty then if feasible s then s else userRemovalAlgo a feasible
        (s.erase (argminFinset s hs (fun k ↦ channelPower (a k)))) else ∅ := by
  rw [userRemovalAlgo]
theorem userRemovalAlgo_subset [DecidableEq κ] (a : κ → Fin M → ℂ) (feasible : Finset κ → Prop)
    [DecidablePred feasible] (s : Finset κ) : userRemovalAlgo a feasible s ⊆ s := by
  rw [userRemovalAlgo_def]; split_ifs with hs hf
  · exact Finset.Subset.rfl
  · exact (userRemovalAlgo_subset a feasible _).trans (Finset.erase_subset _ _)
  · exact Finset.empty_subset s
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem (argminFinset_mem s hs _)
theorem userRemovalAlgo_of_feasible [DecidableEq κ] (a : κ → Fin M → ℂ)
    (feasible : Finset κ → Prop) [DecidablePred feasible] {s : Finset κ} (hf : feasible s) :
    userRemovalAlgo a feasible s = s := by
  rw [userRemovalAlgo_def]; split_ifs with hs
  · rfl
  · exact (Finset.not_nonempty_iff_eq_empty.mp hs).symm
theorem userRemovalAlgo_feasible [DecidableEq κ] (a : κ → Fin M → ℂ) (feasible : Finset κ → Prop)
    [DecidablePred feasible] (h0 : feasible ∅) (s : Finset κ) :
    feasible (userRemovalAlgo a feasible s) := by
  rw [userRemovalAlgo_def]; split_ifs with hs hf
  · exact hf
  · exact userRemovalAlgo_feasible a feasible h0 _
  · exact h0
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem (argminFinset_mem s hs _)
theorem userRemovalAlgo_sub_injective [DecidableEq κ] {a : κ → Fin M → ℂ}
    (feasible : Finset κ → Prop) [DecidablePred feasible] {s : Finset κ}
    (hA : Function.Injective (subChannelMatrix a s).mulVec) :
    Function.Injective (subChannelMatrix a (userRemovalAlgo a feasible s)).mulVec :=
  scheduledChannelMatrix_sub_injective (userRemovalAlgo_subset a feasible s) hA
theorem userRemovalAlgo_p2_feasible [DecidableEq κ] (a : κ → Fin M → ℂ) (Rmin : κ → ℝ) (σSq : ℝ)
    {Pmax : ℝ} (hP : 0 ≤ Pmax) [DecidablePred (IsP2FeasibleByPower a Rmin σSq Pmax)]
    (s : Finset κ) : IsP2FeasibleByPower a Rmin σSq Pmax
      (userRemovalAlgo a (IsP2FeasibleByPower a Rmin σSq Pmax) s) :=
  userRemovalAlgo_feasible a _ (isP2FeasibleByPower_empty a Rmin σSq hP) s

end UserRemoval

/-! ### Algorithm 3: Channel Power-Based Scheduling (CPBS) -/
section CPBS
variable {M : ℕ} {κ : Type*}

private lemma card_sdiff_insert_lt [DecidableEq κ] {V sched : Finset κ} {k : κ}
    (hk : k ∈ V \ sched) : (V \ insert k sched).card < (V \ sched).card := by
  rw [show V \ insert k sched = (V \ sched).erase k by ext x; simp [Finset.mem_erase]; tauto]
  exact Finset.card_erase_lt_of_mem hk

/-- Greedy loop of Algorithm 3 (CPBS): inserts the unscheduled user `k` with
largest channel power `P_k = ‖a_k‖₂²` and stops once `Pmax ≤ Ω^{(n+1)}` or `V \ sched = ∅`. -/
@[nolint defsWithUnderscore]
noncomputable def cpbsLoop [DecidableEq κ] (V : Finset κ) (a : κ → Fin M → ℂ) (ω : κ → ℝ)
    (Pmax : ℝ) (sched : Finset κ) : Finset κ :=
  if hrem : (V \ sched).Nonempty then
    let k := argmaxFinset (V \ sched) hrem (fun i ↦ channelPower (a i))
    let sched' := insert k sched
    if Pmax ≤ cliqueWeightSum ω sched' then sched'
    else cpbsLoop V a ω Pmax sched'
  else sched
termination_by (V \ sched).card
decreasing_by exact card_sdiff_insert_lt (argmaxFinset_mem (V \ sched) hrem _)
lemma cpbsLoop_def [DecidableEq κ] (V : Finset κ) (a : κ → Fin M → ℂ) (ω : κ → ℝ) (Pmax : ℝ)
    (sched : Finset κ) : cpbsLoop V a ω Pmax sched =
      if hrem : (V \ sched).Nonempty then
        let k := argmaxFinset (V \ sched) hrem (fun i ↦ channelPower (a i))
        let sched' := insert k sched
        if Pmax ≤ cliqueWeightSum ω sched' then sched'
        else cpbsLoop V a ω Pmax sched'
      else sched := by rw [cpbsLoop]

/-- Channel Power-Based Scheduling (CPBS, Algorithm 3), greedily adding
users in decreasing order of channel power `P_k = ‖a_k‖₂²` and accumulating single-user minimum
powers `\overline{p}_k^{SU}` (`vertexWeight σSq a Rmin`) until `Ω ≥ Pmax` or `|K| = |V|`. -/
@[nolint defsWithUnderscore]
noncomputable def cpbsAlgo [DecidableEq κ] (V : Finset κ) (a : κ → Fin M → ℂ)
    (Rmin : κ → ℝ) (σSq Pmax : ℝ) : Finset κ :=
  cpbsLoop V a (vertexWeight σSq a Rmin) Pmax ∅
lemma cpbsAlgo_def [DecidableEq κ] (V : Finset κ) (a : κ → Fin M → ℂ)
    (Rmin : κ → ℝ) (σSq Pmax : ℝ) :
    cpbsAlgo V a Rmin σSq Pmax = cpbsLoop V a (vertexWeight σSq a Rmin) Pmax ∅ := by
  unfold cpbsAlgo; rfl

private theorem cpbsLoop_invariant [DecidableEq κ] (V : Finset κ) (a : κ → Fin M → ℂ)
    (ω : κ → ℝ) (Pmax : ℝ) (sched : Finset κ) (hsub : sched ⊆ V) :
    sched ⊆ cpbsLoop V a ω Pmax sched ∧ cpbsLoop V a ω Pmax sched ⊆ V ∧
      (cliqueWeightSum ω sched < Pmax →
        cpbsLoop V a ω Pmax sched = sched ∨
          ∃ k ∈ cpbsLoop V a ω Pmax sched,
            cliqueWeightSum ω ((cpbsLoop V a ω Pmax sched).erase k) < Pmax) := by
  rw [cpbsLoop_def]; split_ifs with hrem
  · dsimp only; split_ifs with hge
    · set k := argmaxFinset (V \ sched) hrem (fun i ↦ channelPower (a i))
      have hk := Finset.mem_sdiff.mp
        (argmaxFinset_mem (V \ sched) hrem (fun i ↦ channelPower (a i)))
      refine ⟨Finset.subset_insert k sched, Finset.insert_subset hk.1 hsub,
        fun hlt ↦ Or.inr ⟨k, Finset.mem_insert_self k sched,
          by rwa [Finset.erase_insert hk.2]⟩⟩
    · set k := argmaxFinset (V \ sched) hrem (fun i ↦ channelPower (a i))
      have hk := Finset.mem_sdiff.mp
        (argmaxFinset_mem (V \ sched) hrem (fun i ↦ channelPower (a i)))
      have ih := cpbsLoop_invariant V a ω Pmax (insert k sched) (Finset.insert_subset hk.1 hsub)
      refine ⟨(Finset.subset_insert k sched).trans ih.1, ih.2.1, fun _ ↦ Or.inr ?_⟩
      rcases ih.2.2 (lt_of_not_ge hge) with heq | hex
      · exact ⟨k, heq.symm ▸ Finset.mem_insert_self k sched,
          by rwa [heq, Finset.erase_insert hk.2]⟩
      · exact hex
  · exact ⟨Finset.Subset.rfl, hsub, fun _ ↦ Or.inl rfl⟩
termination_by (V \ sched).card
decreasing_by exact card_sdiff_insert_lt (argmaxFinset_mem (V \ sched) hrem _)

theorem subset_cpbsLoop [DecidableEq κ] (V : Finset κ) (a : κ → Fin M → ℂ) (ω : κ → ℝ)
    (Pmax : ℝ) {sched : Finset κ} (hsub : sched ⊆ V) : sched ⊆ cpbsLoop V a ω Pmax sched :=
  (cpbsLoop_invariant V a ω Pmax sched hsub).1
theorem cpbsAlgo_subset [DecidableEq κ] (V : Finset κ) (a : κ → Fin M → ℂ)
    (Rmin : κ → ℝ) (σSq Pmax : ℝ) : cpbsAlgo V a Rmin σSq Pmax ⊆ V :=
  cpbsAlgo_def V a Rmin σSq Pmax ▸
    (cpbsLoop_invariant V a (vertexWeight σSq a Rmin) Pmax ∅ (Finset.empty_subset V)).2.1
/-- For any nonempty candidate pool `V`, Algorithm 3 (`cpbsAlgo`) schedules at least the
highest-channel-power user (even when `Pmax ≤ 0`, matching its post-test `repeat` loop). -/
theorem cpbsAlgo_nonempty [DecidableEq κ] {V : Finset κ} (a : κ → Fin M → ℂ)
    (Rmin : κ → ℝ) (σSq Pmax : ℝ) (hV : V.Nonempty) :
    (cpbsAlgo V a Rmin σSq Pmax).Nonempty := by
  have hrem : (V \ ∅).Nonempty := by simpa using hV
  rw [cpbsAlgo_def, cpbsLoop_def]; split_ifs
  dsimp only; split_ifs with hge
  · exact Finset.insert_nonempty _ _
  · exact ⟨_, subset_cpbsLoop V a (vertexWeight σSq a Rmin) Pmax (Finset.insert_subset
      (Finset.mem_sdiff.mp (argmaxFinset_mem (V \ ∅) hrem (fun i ↦ channelPower (a i)))).1
      (Finset.empty_subset V)) (Finset.mem_insert_self _ _)⟩
private theorem cpbsLoop_eq_of_sum_lt [DecidableEq κ] (V : Finset κ) (a : κ → Fin M → ℂ)
    (ω : κ → ℝ) (Pmax : ℝ) (hω : ∀ k ∈ V, 0 ≤ ω k) (hsum : cliqueWeightSum ω V < Pmax)
    (sched : Finset κ) (hsub : sched ⊆ V) : cpbsLoop V a ω Pmax sched = V := by
  rw [cpbsLoop_def]; split_ifs with hrem
  · dsimp only; split_ifs with hge
    · set k := argmaxFinset (V \ sched) hrem (fun i ↦ channelPower (a i))
      have hk := Finset.mem_sdiff.mp
        (argmaxFinset_mem (V \ sched) hrem (fun i ↦ channelPower (a i)))
      exact absurd (lt_of_le_of_lt (cliqueWeightSum_mono (Finset.insert_subset hk.1 hsub) hω) hsum)
        (not_lt.mpr hge)
    · set k := argmaxFinset (V \ sched) hrem (fun i ↦ channelPower (a i))
      have hk := Finset.mem_sdiff.mp
        (argmaxFinset_mem (V \ sched) hrem (fun i ↦ channelPower (a i)))
      exact cpbsLoop_eq_of_sum_lt V a ω Pmax hω hsum (insert k sched)
        (Finset.insert_subset hk.1 hsub)
  · exact Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.not_nonempty_iff_eq_empty.mp hrem))
termination_by (V \ sched).card
decreasing_by exact card_sdiff_insert_lt (argmaxFinset_mem (V \ sched) hrem _)
theorem cpbsAlgo_eq_of_sum_lt [DecidableEq κ] (V : Finset κ) (a : κ → Fin M → ℂ)
    (Rmin : κ → ℝ) {σSq : ℝ} (hσ : 0 ≤ σSq) (hR : ∀ k ∈ V, 0 ≤ Rmin k) (Pmax : ℝ)
    (hsum : cliqueWeightSum (vertexWeight σSq a Rmin) V < Pmax) :
    cpbsAlgo V a Rmin σSq Pmax = V := by
  rw [cpbsAlgo_def]
  refine cpbsLoop_eq_of_sum_lt V a (vertexWeight σSq a Rmin) Pmax
    (fun k hk ↦ singleUserMinPower_nonneg hσ (hR k hk)) hsum ∅ (Finset.empty_subset V)

/-- Whenever `0 < Pmax` and `cpbsAlgo` schedules at least one user, removing its last-added
user yields single-user power sum strictly below `Pmax`. -/
theorem cpbsAlgo_weight_erase_lt [DecidableEq κ] (V : Finset κ) (a : κ → Fin M → ℂ)
    (Rmin : κ → ℝ) (σSq : ℝ) {Pmax : ℝ} (hP : 0 < Pmax)
    (hne : (cpbsAlgo V a Rmin σSq Pmax).Nonempty) :
    ∃ k ∈ cpbsAlgo V a Rmin σSq Pmax,
      cliqueWeightSum (vertexWeight σSq a Rmin) ((cpbsAlgo V a Rmin σSq Pmax).erase k) < Pmax := by
  rw [cpbsAlgo_def] at hne ⊢
  rcases (cpbsLoop_invariant V a (vertexWeight σSq a Rmin) Pmax ∅ (Finset.empty_subset V)).2.2
      (by simpa [cliqueWeightSum_empty] using hP) with heq | hex
  · exact absurd (heq ▸ hne) Finset.not_nonempty_empty
  · exact hex
theorem cpbsAlgo_weight_lt_add [DecidableEq κ] (V : Finset κ) (a : κ → Fin M → ℂ)
    (Rmin : κ → ℝ) (σSq : ℝ) {Pmax : ℝ} (hP : 0 < Pmax)
    (hne : (cpbsAlgo V a Rmin σSq Pmax).Nonempty) :
    ∃ k ∈ cpbsAlgo V a Rmin σSq Pmax,
      cliqueWeightSum (vertexWeight σSq a Rmin) (cpbsAlgo V a Rmin σSq Pmax) <
        Pmax + singleUserMinPower a σSq Rmin k := by
  obtain ⟨k, hk, hlt⟩ := cpbsAlgo_weight_erase_lt V a Rmin σSq hP hne
  have hsp : cliqueWeightSum (vertexWeight σSq a Rmin) ((cpbsAlgo V a Rmin σSq Pmax).erase k) +
      singleUserMinPower a σSq Rmin k =
      cliqueWeightSum (vertexWeight σSq a Rmin) (cpbsAlgo V a Rmin σSq Pmax) := by
    rw [cliqueWeightSum_def, cliqueWeightSum_def, ← vertexWeight_apply σSq a Rmin k,
      Finset.sum_erase_add _ _ hk]
  exact ⟨k, hk, by linarith⟩

end CPBS

end Papers.arxiv_2205_06861
