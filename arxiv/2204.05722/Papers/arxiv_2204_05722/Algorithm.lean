module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José M. Amigó, Angel Giménez, "A simplified
   algorithm for the topological entropy of multimodal maps", arXiv:2204.05722 (v1),
   https://arxiv.org/abs/2204.05722, DOI: https://doi.org/10.3390/e16020627. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05722.AlgorithmBase
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Simplified Topological Entropy Algorithm and Exit-Loop Comparison

Re-exports `Papers.arxiv_2204_05722.AlgorithmBase` (Errata Counterexample 2, Sharp Theorem 4,
and Remark R2) and formalizes Section 5 (the simplified algorithm `(A1)-(A5)` and the bit-vs-nat
exit-loop comparison) of Amigó and Giménez, *"A simplified algorithm for the topological
entropy of multimodal maps"*, `arXiv:2204.05722v1`:

- Section 5 algorithm `(A1)-(A5)` (`AlgoLoopState`, `algoInit`, `algoStep`, `algoState`,
  `algoState_correct`, `algoState_correct_of_isMultimodal`, `algoEstimate`, `algoRun`,
  `algoRun_eq_some_iff`, `algoRun_eq_none_iff`, `algoRun_correct`,
  `algoRun_correct_of_isMultimodal`, `algoEstimate_tendsto_coverEntropy`,
  `algoEstimate_tendsto_coverEntropy_logb`, `algoEstimate_ge_coverEntropy`,
  `refute_literal_halt_eq`).
- Exit-loop comparison (`haltCriteriaNat`, `haltCriteriaBit`, `haltCriteriaNatScaled`,
  `haltCriteriaBitScaled`, `haltCriteriaBit_imp_haltCriteriaNat`,
  `haltCriteriaBitScaled_imp_haltCriteriaNatScaled`, `exit_loop_bit_ge_nat_raw`,
  `exit_loop_bit_ge_nat`, `algoRun_exit_bit_ge_nat`,
  `algoRun_exit_bit_ge_nat_of_isMultimodal`, `algoRun_exit_bit_ge_nat_of_isBoundaryAnchored`).

## Source correspondence

- `SIMPLIFIEDALGOarXiv2022.tex:585-592, 727-733`: re-exported from `AlgorithmBase`.
- `SIMPLIFIEDALGOarXiv2022.tex:601-668` (`(A1)-(A5)`, `(loop)`, `(halt)`, `(approx)`):
  `AlgoLoopState`, `algoInit`, `algoStep`, `algoState`, `algoState_correct`,
  `algoState_correct_of_isMultimodal`, `algoEstimate`, `algoRun`, `algoRun_eq_some_iff`,
  `algoRun_eq_none_iff`, `algoRun_correct`, `algoRun_correct_of_isMultimodal`,
  `algoEstimate_tendsto_coverEntropy`, `algoEstimate_tendsto_coverEntropy_logb`,
  `algoEstimate_ge_coverEntropy`, `refute_literal_halt_eq`.
- `SIMPLIFIEDALGOarXiv2022.tex:681-712`: `haltCriteriaNat`, `haltCriteriaBit`,
  `haltCriteriaNatScaled`, `haltCriteriaBitScaled`, `haltCriteriaBit_imp_haltCriteriaNat`,
  `haltCriteriaBitScaled_imp_haltCriteriaNatScaled`, `exit_loop_bit_ge_nat_raw`,
  `exit_loop_bit_ge_nat`, `algoRun_exit_bit_ge_nat`,
  `algoRun_exit_bit_ge_nat_of_isMultimodal`, `algoRun_exit_bit_ge_nat_of_isBoundaryAnchored`.

## Formalization Notes

- `SIMPLIFIEDALGOarXiv2022.tex:587` (Theorem 4): see `AlgorithmBase` (`ce2Map`,
  `refute_unanchored_theorem4`).
- `SIMPLIFIEDALGOarXiv2022.tex:659` (`(halt)`, Eq. `(21)`): The second logarithm reads
  $(s_\nu + S_\nu)/l$ instead of $(s_{\nu-1} + S_{\nu-1})/l$, while lines `L687` and `L700` omit
  the $1/\nu$ and $1/(\nu-1)$ factors; `algoRun` implements the intended `(A4)` comparison
  (`L612-614`), `refute_literal_halt_eq` refutes the literal Eq. `(21)` expression on the full
  tent map, and the exit-loop comparison covers both raw (`L687`/`L700`) and scaled (`(halt)`)
  forms.
-/

public section

namespace Papers.arxiv_2204_05722

open Set Filter Topology

/-! ### Section 5 Algorithm `(A1)-(A5)` (`SIMPLIFIEDALGOarXiv2022.tex:624-668`) -/

section AlgorithmDef

/-- State carried across iterations `ν ≥ 1` of the simplified topological entropy algorithm
`(A1)-(A5)` (`SIMPLIFIEDALGOarXiv2022.tex:624-668`). -/
@[ext]
structure AlgoLoopState (l : ℕ) : Type where
  /-- Current min-max symbols `ω_ν^k` for `k : Fin l`. -/
  ω : Fin l → MinMaxSym l
  /-- Cumulative bad-symbol index sets `K_ν^i` for `i : Fin l`. -/
  K : Fin l → Finset (Fin l × ℕ)
  /-- History of transversal intersection counts `s_μ^i` for `0 ≤ μ ≤ ν` and `i : Fin l`. -/
  sHist : ℕ → Fin l → ℕ
  /-- Current bad-symbol contributions `S_ν^i` for `i : Fin l`. -/
  S : Fin l → ℕ

/-- Initialization and first iteration (`ν = 1`) of the simplified algorithm `(A2)-(A3)`,
constructing `ω₁`, `K₁`, `S₁`, and `sHist` with `sHist 0 _ = 1` and
`sHist 1 i = (1 + l) - S₁^i`. -/
def algoInit (posShape : Bool) {l : ℕ} (γ : Fin l → ℕ → ItinerarySym l) : AlgoLoopState l :=
  let ω₁ : Fin l → MinMaxSym l := fun k ↦ ⟨minMaxInitBase posShape k, γ k 1⟩
  let K₁ : Fin l → Finset (Fin l × ℕ) := fun i ↦
    (Finset.univ.filter fun k : Fin l ↦ ω₁ k ∈ badSyms i).image (fun k ↦ (k, 1))
  let S₁ : Fin l → ℕ := fun i ↦ 2 * ∑ _p ∈ K₁ i, (1 : ℕ)
  let sHist₁ : ℕ → Fin l → ℕ := fun μ i ↦
    if μ = 0 then 1 else if μ = 1 then (1 + l) - S₁ i else 0
  { ω := ω₁, K := K₁, sHist := sHist₁, S := S₁ }

/-- Definitional expansion of `algoInit`. -/
theorem algoInit_def (posShape : Bool) {l : ℕ} (γ : Fin l → ℕ → ItinerarySym l) :
    algoInit posShape γ =
      let ω₁ : Fin l → MinMaxSym l := fun k ↦ ⟨minMaxInitBase posShape k, γ k 1⟩
      let K₁ : Fin l → Finset (Fin l × ℕ) := fun i ↦
        (Finset.univ.filter fun k : Fin l ↦ ω₁ k ∈ badSyms i).image (fun k ↦ (k, 1))
      let S₁ : Fin l → ℕ := fun i ↦ 2 * ∑ _p ∈ K₁ i, (1 : ℕ)
      let sHist₁ : ℕ → Fin l → ℕ := fun μ i ↦
        if μ = 0 then 1 else if μ = 1 then (1 + l) - S₁ i else 0
      { ω := ω₁, K := K₁, sHist := sHist₁, S := S₁ } := by
  unfold algoInit; rfl

@[simp]
theorem algoInit_ω (posShape : Bool) {l : ℕ} (γ : Fin l → ℕ → ItinerarySym l) (k : Fin l) :
    (algoInit posShape γ).ω k = ⟨minMaxInitBase posShape k, γ k 1⟩ := by
  unfold algoInit; rfl

theorem algoInit_K (posShape : Bool) {l : ℕ} (γ : Fin l → ℕ → ItinerarySym l) (i : Fin l) :
    (algoInit posShape γ).K i =
      (Finset.univ.filter fun k : Fin l ↦
        (⟨minMaxInitBase posShape k, γ k 1⟩ : MinMaxSym l) ∈ badSyms i).image
        (fun k ↦ (k, 1)) := by
  unfold algoInit; rfl

theorem algoInit_S (posShape : Bool) {l : ℕ} (γ : Fin l → ℕ → ItinerarySym l) (i : Fin l) :
    (algoInit posShape γ).S i = 2 * ∑ _p ∈ (algoInit posShape γ).K i, (1 : ℕ) := by
  unfold algoInit; rfl

@[simp]
theorem algoInit_sHist_zero (posShape : Bool) {l : ℕ} (γ : Fin l → ℕ → ItinerarySym l)
    (i : Fin l) :
    (algoInit posShape γ).sHist 0 i = 1 := by
  unfold algoInit; rfl

theorem algoInit_sHist_one (posShape : Bool) {l : ℕ} (γ : Fin l → ℕ → ItinerarySym l)
    (i : Fin l) :
    (algoInit posShape γ).sHist 1 i = (1 + l) - (algoInit posShape γ).S i := by
  unfold algoInit; rfl

theorem algoInit_sHist (posShape : Bool) {l : ℕ} (γ : Fin l → ℕ → ItinerarySym l)
    (μ : ℕ) (i : Fin l) :
    (algoInit posShape γ).sHist μ i =
      if μ = 0 then 1 else if μ = 1 then (1 + l) - (algoInit posShape γ).S i else 0 := by
  unfold algoInit; rfl

/-- One-step update of the simplified algorithm `(A4)`, advancing state `st` from iteration `n`
to `n + 1` via `minMaxTransitionBase`, `(Kni2)`, `(notation0)`, and `(sinu)`. -/
def algoStep (posShape : Bool) {l : ℕ} (γ : Fin l → ℕ → ItinerarySym l) (n : ℕ)
    (st : AlgoLoopState l) : AlgoLoopState l :=
  let ω' : Fin l → MinMaxSym l := fun k ↦ ⟨minMaxTransitionBase posShape (st.ω k), γ k (n + 1)⟩
  let K' : Fin l → Finset (Fin l × ℕ) := fun i ↦
    st.K i ∪ (Finset.univ.filter fun k : Fin l ↦ ω' k ∈ badSyms i).image (fun k ↦ (k, n + 1))
  let S' : Fin l → ℕ := fun i ↦ 2 * ∑ p ∈ K' i, st.sHist ((n + 1) - p.2) p.1
  let prevSum : ℕ := ∑ μ ∈ Finset.range (n + 1), ∑ j : Fin l, st.sHist μ j
  let sHist' : ℕ → Fin l → ℕ := fun μ i ↦
    if μ = n + 1 then (1 + prevSum) - S' i else st.sHist μ i
  { ω := ω', K := K', sHist := sHist', S := S' }

/-- Definitional expansion of `algoStep`. -/
theorem algoStep_def (posShape : Bool) {l : ℕ} (γ : Fin l → ℕ → ItinerarySym l) (n : ℕ)
    (st : AlgoLoopState l) :
    algoStep posShape γ n st =
      let ω' : Fin l → MinMaxSym l :=
        fun k ↦ ⟨minMaxTransitionBase posShape (st.ω k), γ k (n + 1)⟩
      let K' : Fin l → Finset (Fin l × ℕ) := fun i ↦
        st.K i ∪ (Finset.univ.filter fun k : Fin l ↦ ω' k ∈ badSyms i).image (fun k ↦ (k, n + 1))
      let S' : Fin l → ℕ := fun i ↦ 2 * ∑ p ∈ K' i, st.sHist ((n + 1) - p.2) p.1
      let prevSum : ℕ := ∑ μ ∈ Finset.range (n + 1), ∑ j : Fin l, st.sHist μ j
      let sHist' : ℕ → Fin l → ℕ := fun μ i ↦
        if μ = n + 1 then (1 + prevSum) - S' i else st.sHist μ i
      { ω := ω', K := K', sHist := sHist', S := S' } := by
  unfold algoStep; rfl

@[simp]
theorem algoStep_ω (posShape : Bool) {l : ℕ} (γ : Fin l → ℕ → ItinerarySym l) (n : ℕ)
    (st : AlgoLoopState l) (k : Fin l) :
    (algoStep posShape γ n st).ω k = ⟨minMaxTransitionBase posShape (st.ω k), γ k (n + 1)⟩ := by
  unfold algoStep; rfl

theorem algoStep_K (posShape : Bool) {l : ℕ} (γ : Fin l → ℕ → ItinerarySym l) (n : ℕ)
    (st : AlgoLoopState l) (i : Fin l) :
    (algoStep posShape γ n st).K i =
      st.K i ∪ (Finset.univ.filter fun k : Fin l ↦
        (algoStep posShape γ n st).ω k ∈ badSyms i).image (fun k ↦ (k, n + 1)) := by
  unfold algoStep; rfl

theorem algoStep_S (posShape : Bool) {l : ℕ} (γ : Fin l → ℕ → ItinerarySym l) (n : ℕ)
    (st : AlgoLoopState l) (i : Fin l) :
    (algoStep posShape γ n st).S i =
      2 * ∑ p ∈ (algoStep posShape γ n st).K i, st.sHist ((n + 1) - p.2) p.1 := by
  unfold algoStep; rfl

theorem algoStep_sHist (posShape : Bool) {l : ℕ} (γ : Fin l → ℕ → ItinerarySym l) (n : ℕ)
    (st : AlgoLoopState l) (μ : ℕ) (i : Fin l) :
    (algoStep posShape γ n st).sHist μ i =
      if μ = n + 1 then
        (1 + ∑ μ' ∈ Finset.range (n + 1), ∑ j : Fin l, st.sHist μ' j) -
          (algoStep posShape γ n st).S i
      else st.sHist μ i := by
  unfold algoStep; rfl

/-- Iterated state of the simplified algorithm `(A2)-(A4)` at step `ν` (mapping `0` and `1` to
`algoInit`, and `n + 2` to `algoStep ... (n + 1)`). -/
def algoState (posShape : Bool) {l : ℕ} (γ : Fin l → ℕ → ItinerarySym l) :
    ℕ → AlgoLoopState l
  | 0 => algoInit posShape γ
  | 1 => algoInit posShape γ
  | n + 2 => algoStep posShape γ (n + 1) (algoState posShape γ (n + 1))

@[simp]
theorem algoState_zero (posShape : Bool) {l : ℕ} (γ : Fin l → ℕ → ItinerarySym l) :
    algoState posShape γ 0 = algoInit posShape γ := by
  unfold algoState; rfl

@[simp]
theorem algoState_one (posShape : Bool) {l : ℕ} (γ : Fin l → ℕ → ItinerarySym l) :
    algoState posShape γ 1 = algoInit posShape γ := by
  unfold algoState; rfl

@[simp]
theorem algoState_add_two (posShape : Bool) {l : ℕ} (γ : Fin l → ℕ → ItinerarySym l) (n : ℕ) :
    algoState posShape γ (n + 2) =
      algoStep posShape γ (n + 1) (algoState posShape γ (n + 1)) := by
  conv_lhs => unfold algoState

theorem algoState_succ_of_one_le (posShape : Bool) {l : ℕ} (γ : Fin l → ℕ → ItinerarySym l)
    {n : ℕ} (hn : 1 ≤ n) :
    algoState posShape γ (n + 1) = algoStep posShape γ n (algoState posShape γ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact algoState_add_two posShape γ m

/-- Definitional expansion of `algoState`. -/
theorem algoState_def (posShape : Bool) {l : ℕ} (γ : Fin l → ℕ → ItinerarySym l) (ν : ℕ) :
    algoState posShape γ ν =
      match ν with
      | 0 => algoInit posShape γ
      | 1 => algoInit posShape γ
      | n + 2 => algoStep posShape γ (n + 1) (algoState posShape γ (n + 1)) := by
  cases ν with
  | zero => exact algoState_zero posShape γ
  | succ n =>
    cases n with
    | zero => exact algoState_one posShape γ
    | succ m => exact algoState_add_two posShape γ m

/-- **Correctness of algorithm state `(A2)-(A4)`**: for every boundary-anchored $l$-modal map $f$
and every `ν ≥ 1`, `algoState posShape (kneadingSeq f a b c) ν` computes the exact min-max symbols
`ω_ν^k`, bad index sets `K_ν^i`, bad contributions `S_ν^i`, transversal counts `s_μ^i` (`μ ≤ ν`),
and satisfies `(account3)` $\ell_\nu \cdot l = s_\nu + S_\nu$. -/
theorem algoState_correct {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}
    (hf : IsMultimodal f a b l c posShape) (hba : IsBoundaryAnchored f a b)
    {ν : ℕ} (hν : 1 ≤ ν) :
    let st := algoState posShape (kneadingSeq f a b c) ν
    (∀ k : Fin l, st.ω k = minMaxSeq f a b c k ν) ∧
      (∀ i : Fin l, st.K i = badIndexSet f a b c i ν) ∧
      (∀ i : Fin l, st.S i = badContribution f a b c i ν) ∧
      (∀ μ ≤ ν, ∀ i : Fin l, st.sHist μ i = transversalCount f a b c i μ) ∧
      ((∑ i : Fin l, st.sHist ν i) = sumTransversal f a b c ν ∧
        (∑ i : Fin l, st.S i) = sumBadContribution f a b c ν) ∧
      Dynamics.lapNumber (f^[ν]) a b * l =
        (∑ i : Fin l, st.sHist ν i) + (∑ i : Fin l, st.S i) := by
  have hcore : ∀ ν : ℕ, 1 ≤ ν →
      let st := algoState posShape (kneadingSeq f a b c) ν
      (∀ k : Fin l, st.ω k = minMaxSeq f a b c k ν) ∧
        (∀ i : Fin l, st.K i = badIndexSet f a b c i ν) ∧
        (∀ i : Fin l, st.S i = badContribution f a b c i ν) ∧
        (∀ μ ≤ ν, ∀ i : Fin l, st.sHist μ i = transversalCount f a b c i μ) := by
    intro ν₀ hν₀
    induction ν₀, hν₀ using Nat.le_induction with
    | base =>
      dsimp only
      rw [algoState_one]
      have hω : ∀ k : Fin l,
          (algoInit posShape (kneadingSeq f a b c)).ω k = minMaxSeq f a b c k 1 := by
        intro k
        rw [algoInit_ω]
        ext
        · exact (minMaxSeq_one_base hf k).symm
        · exact (minMaxSeq_exp f a b c k 1).symm
      have hK : ∀ i : Fin l,
          (algoInit posShape (kneadingSeq f a b c)).K i = badIndexSet f a b c i 1 := by
        intro i
        have hsdiff := badIndexSet_sdiff f a b c i (le_refl 1)
        rw [badIndexSet_zero, Finset.sdiff_empty] at hsdiff
        rw [algoInit_K, hsdiff]
        congr 1
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← algoInit_ω posShape (kneadingSeq f a b c) k, hω k]
      have hS : ∀ i : Fin l,
          (algoInit posShape (kneadingSeq f a b c)).S i = badContribution f a b c i 1 := by
        intro i
        rw [algoInit_S, badContribution_def, hK i]
        congr 1
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [mem_badIndexSet_iff] at hp
        have hp2 : 1 - p.2 = 0 := by omega
        rw [hp2, transversalCount_zero hf]
      have hsHist : ∀ μ ≤ 1, ∀ i : Fin l,
          (algoInit posShape (kneadingSeq f a b c)).sHist μ i = transversalCount f a b c i μ := by
        intro μ hμ i
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hμ with rfl | rfl
        · rw [algoInit_sHist_zero, transversalCount_zero hf]
        · rw [algoInit_sHist_one, hS i, theorem2_sinu_sub hf hba i 1,
            Finset.sum_range_one, sumTransversal_zero hf]
      exact ⟨hω, hK, hS, hsHist⟩
    | succ n hn ih =>
      obtain ⟨ihω, ihK, ihS, ihHist⟩ := ih
      dsimp only
      rw [algoState_succ_of_one_le posShape (kneadingSeq f a b c) hn]
      have hω : ∀ k : Fin l,
          (algoStep posShape (kneadingSeq f a b c) n
            (algoState posShape (kneadingSeq f a b c) n)).ω k =
            minMaxSeq f a b c k (n + 1) := by
        intro k
        rw [algoStep_ω, ihω k]
        ext
        · exact (minMaxSeq_succ_base hf k hn).symm
        · exact (minMaxSeq_exp f a b c k (n + 1)).symm
      have hK : ∀ i : Fin l,
          (algoStep posShape (kneadingSeq f a b c) n
            (algoState posShape (kneadingSeq f a b c) n)).K i =
            badIndexSet f a b c i (n + 1) := by
        intro i
        have hsub : badIndexSet f a b c i n ⊆ badIndexSet f a b c i (n + 1) :=
          badIndexSet_mono f a b c i (Nat.le_succ n)
        have hsdiff := badIndexSet_sdiff f a b c i (show 1 ≤ n + 1 by omega)
        rw [Nat.add_sub_cancel] at hsdiff
        have himg : (Finset.univ.filter fun k : Fin l ↦
            (algoStep posShape (kneadingSeq f a b c) n
              (algoState posShape (kneadingSeq f a b c) n)).ω k ∈ badSyms i).image
              (fun k ↦ (k, n + 1)) =
            (Finset.univ.filter fun k : Fin l ↦
              minMaxSeq f a b c k (n + 1) ∈ badSyms i).image (fun k ↦ (k, n + 1)) := by
          simp only [hω]
        rw [algoStep_K, ihK i, himg, ← hsdiff, Finset.union_sdiff_of_subset hsub]
      have hS : ∀ i : Fin l,
          (algoStep posShape (kneadingSeq f a b c) n
            (algoState posShape (kneadingSeq f a b c) n)).S i =
            badContribution f a b c i (n + 1) := by
        intro i
        rw [algoStep_S, badContribution_def, hK i]
        congr 1
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [mem_badIndexSet_iff] at hp
        exact ihHist ((n + 1) - p.2) (by omega) p.1
      have hsHist : ∀ μ ≤ n + 1, ∀ i : Fin l,
          (algoStep posShape (kneadingSeq f a b c) n
            (algoState posShape (kneadingSeq f a b c) n)).sHist μ i =
            transversalCount f a b c i μ := by
        intro μ hμ i
        rw [algoStep_sHist]
        split_ifs with hEq
        · subst hEq
          rw [hS i, theorem2_sinu_sub hf hba i (n + 1)]
          congr 2
          refine Finset.sum_congr rfl fun μ' hμ' ↦ ?_
          rw [Finset.mem_range] at hμ'
          rw [sumTransversal_def]
          exact Finset.sum_congr rfl fun j _ ↦ ihHist μ' (by omega) j
        · exact ihHist μ (by omega) i
      exact ⟨hω, hK, hS, hsHist⟩
  obtain ⟨hω, hK, hS, hsHist⟩ := hcore ν hν
  have hsum_s : (∑ i : Fin l, (algoState posShape (kneadingSeq f a b c) ν).sHist ν i) =
      sumTransversal f a b c ν := by
    rw [sumTransversal_def]
    exact Finset.sum_congr rfl fun i _ ↦ hsHist ν le_rfl i
  have hsum_S : (∑ i : Fin l, (algoState posShape (kneadingSeq f a b c) ν).S i) =
      sumBadContribution f a b c ν := by
    rw [sumBadContribution_def]
    exact Finset.sum_congr rfl fun i _ ↦ hS i
  have hlap : Dynamics.lapNumber (f^[ν]) a b * l =
      (∑ i : Fin l, (algoState posShape (kneadingSeq f a b c) ν).sHist ν i) +
        (∑ i : Fin l, (algoState posShape (kneadingSeq f a b c) ν).S i) := by
    rw [hsum_s, hsum_S]
    exact lapNumber_mul_eq_of_isBoundaryAnchored hf hba ν
  exact ⟨hω, hK, hS, hsHist, ⟨hsum_s, hsum_S⟩, hlap⟩

/-- **Correctness of algorithm state `(A2)-(A4)` for general (possibly unanchored) $l$-modal
maps**: by `kneadingSeq_extMap_eq`, running `algoState` on `kneadingSeq f a b c` agrees verbatim
with running it on `F = extMap f a b l posShape`, so for every `ν ≥ 1` it computes the exact
min-max symbols, bad index sets, bad contributions, transversal counts, and lap number `ℓ_ν(F)`
of `F`, with strictly positive sum `0 < s_ν(F) + S_ν(F)`. -/
theorem algoState_correct_of_isMultimodal {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ}
    {posShape : Bool} (hf : IsMultimodal f a b l c posShape) {ν : ℕ} (hν : 1 ≤ ν) :
    let F := extMap f a b l posShape
    let st := algoState posShape (kneadingSeq f a b c) ν
    (∀ k : Fin l, st.ω k = minMaxSeq F (a - 1) (b + 1) c k ν) ∧
      (∀ i : Fin l, st.K i = badIndexSet F (a - 1) (b + 1) c i ν) ∧
      (∀ i : Fin l, st.S i = badContribution F (a - 1) (b + 1) c i ν) ∧
      (∀ μ ≤ ν, ∀ i : Fin l, st.sHist μ i = transversalCount F (a - 1) (b + 1) c i μ) ∧
      ((∑ i : Fin l, st.sHist ν i) = sumTransversal F (a - 1) (b + 1) c ν ∧
        (∑ i : Fin l, st.S i) = sumBadContribution F (a - 1) (b + 1) c ν) ∧
      Dynamics.lapNumber (F^[ν]) (a - 1) (b + 1) * l =
        (∑ i : Fin l, st.sHist ν i) + (∑ i : Fin l, st.S i) ∧
      0 < (∑ i : Fin l, st.sHist ν i) + (∑ i : Fin l, st.S i) := by
  intro F st
  have hF := extMap_isMultimodal hf
  have hFba := extMap_isBoundaryAnchored hf
  have hknead : kneadingSeq F (a - 1) (b + 1) c = kneadingSeq f a b c :=
    kneadingSeq_extMap_eq hf
  have hc := algoState_correct hF hFba hν
  rw [hknead] at hc
  have hL_pos : 0 < Dynamics.lapNumber (F^[ν]) (a - 1) (b + 1) :=
    (hF.isPiecewiseMonotoneOnIcc.iterate hF.hf_cont hF.hf_maps hν).one_le_lapNumber
  have hpos : 0 < (∑ i : Fin l, st.sHist ν i) + (∑ i : Fin l, st.S i) := by
    rw [← hc.2.2.2.2.2]
    exact Nat.mul_pos hL_pos hf.hl_pos
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2, hpos⟩

/-- Single-step topological entropy estimate `h_ν = (1 / ν) * logFn ((s_ν + S_ν) / l)`
computed from state `st` at step `ν`. -/
noncomputable def algoEstimate {l : ℕ} (logFn : ℝ → ℝ) (ν : ℕ) (st : AlgoLoopState l) : ℝ :=
  (1 / (ν : ℝ)) *
    logFn ((((∑ i : Fin l, st.sHist ν i) + (∑ i : Fin l, st.S i) : ℕ) : ℝ) / (l : ℝ))

/-- Definitional expansion of `algoEstimate`. -/
theorem algoEstimate_def {l : ℕ} (logFn : ℝ → ℝ) (ν : ℕ) (st : AlgoLoopState l) :
    algoEstimate logFn ν st =
      (1 / (ν : ℝ)) *
        logFn ((((∑ i : Fin l, st.sHist ν i) + (∑ i : Fin l, st.S i) : ℕ) : ℝ) /
          (l : ℝ)) := by rfl

/-- Applied expansion of `algoEstimate`. -/
@[simp]
theorem algoEstimate_apply {l : ℕ} (logFn : ℝ → ℝ) (ν : ℕ) (st : AlgoLoopState l) :
    algoEstimate logFn ν st =
      (1 / (ν : ℝ)) *
        logFn ((((∑ i : Fin l, st.sHist ν i) + (∑ i : Fin l, st.S i) : ℕ) : ℝ) /
          (l : ℝ)) := by rfl

private noncomputable def algoLoop (posShape : Bool) {l : ℕ}
    (γ : Fin l → ℕ → ItinerarySym l) (logFn : ℝ → ℝ) (ε : ℝ) (nMax : ℕ) :
    ℕ → AlgoLoopState l → ℝ → Option ℝ
  | ν, st, hPrev => by
    classical
    exact
      if hle : ν ≤ nMax then
        let stNext := algoStep posShape γ (ν - 1) st
        let hCurr := algoEstimate logFn ν stNext
        if |hCurr - hPrev| ≤ ε then some hCurr
        else algoLoop posShape γ logFn ε nMax (ν + 1) stNext hCurr
      else none
termination_by ν _ _ => nMax + 1 - ν

/-- Step-by-step execution of the simplified topological entropy algorithm `(A1)-(A5)`
(`SIMPLIFIEDALGOarXiv2022.tex:624-668`, intended halt comparison `L612-614`), updating state
iteratively from `ν = 1` up to `nMax`. Returns `some h_ν` at the first `2 ≤ ν ≤ nMax` with
`|h_ν - h_{ν-1}| ≤ ε`, or `none` when `nMax < 2` or the tolerance is never met through `nMax`. -/
noncomputable def algoRun (posShape : Bool) {l : ℕ} (γ : Fin l → ℕ → ItinerarySym l)
    (logFn : ℝ → ℝ) (ε : ℝ) (nMax : ℕ) : Option ℝ :=
  let st₁ := algoInit posShape γ
  let h₁ := algoEstimate logFn 1 st₁
  algoLoop posShape γ logFn ε nMax 2 st₁ h₁

private lemma algoLoop_eq_some_iff (posShape : Bool) {l : ℕ}
    (γ : Fin l → ℕ → ItinerarySym l) (logFn : ℝ → ℝ) (ε : ℝ) (nMax : ℕ) :
    ∀ k ν : ℕ, k = nMax + 1 - ν → 2 ≤ ν → ∀ r : ℝ,
      algoLoop posShape γ logFn ε nMax ν (algoState posShape γ (ν - 1))
          (algoEstimate logFn (ν - 1) (algoState posShape γ (ν - 1))) = some r ↔
        ∃ m : ℕ, ν ≤ m ∧ m ≤ nMax ∧
          |algoEstimate logFn m (algoState posShape γ m) -
            algoEstimate logFn (m - 1) (algoState posShape γ (m - 1))| ≤ ε ∧
          (∀ μ : ℕ, ν ≤ μ → μ < m →
            ε < |algoEstimate logFn μ (algoState posShape γ μ) -
              algoEstimate logFn (μ - 1) (algoState posShape γ (μ - 1))|) ∧
          r = algoEstimate logFn m (algoState posShape γ m) := by
  intro k
  induction k with
  | zero =>
    intro ν hk hν r
    have hnot : ¬ ν ≤ nMax := by omega
    rw [algoLoop]
    simp only [hnot, ↓reduceDIte, reduceCtorEq, false_iff]
    rintro ⟨m, hνm, hmmax, -⟩
    omega
  | succ k ih =>
    intro ν hk hν r
    by_cases hle : ν ≤ nMax
    · have hstep_eq : algoStep posShape γ (ν - 1) (algoState posShape γ (ν - 1)) =
          algoState posShape γ ν := by
        obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hν
        have h1 : ν - 1 = j + 1 := by omega
        have h2 : ν = j + 2 := by omega
        rw [h1, h2, algoState_add_two]
      rw [algoLoop]
      simp only [hle, ↓reduceDIte, hstep_eq]
      by_cases hcrit :
          |algoEstimate logFn ν (algoState posShape γ ν) -
            algoEstimate logFn (ν - 1) (algoState posShape γ (ν - 1))| ≤ ε
      · simp only [hcrit, ↓reduceIte, Option.some.injEq]
        constructor
        · intro hr
          exact ⟨ν, le_rfl, hle, hcrit, fun μ h1 h2 ↦ by omega, hr.symm⟩
        · rintro ⟨m, hνm, _hmmax, _hmcrit, hmin, hr⟩
          have hm_eq : m = ν := by
            by_contra hne
            exact not_le_of_gt (hmin ν le_rfl (by omega)) hcrit
          subst hm_eq
          exact hr.symm
      · simp only [hcrit, ↓reduceIte]
        have hk' : k = nMax + 1 - (ν + 1) := by omega
        have hih := ih (ν + 1) hk' (by omega) r
        simp only [Nat.add_sub_cancel] at hih
        rw [hih]
        constructor
        · rintro ⟨m, h1m, hmmax, hmcrit, hmin, hr⟩
          refine ⟨m, by omega, hmmax, hmcrit, fun μ hνμ hμm ↦ ?_, hr⟩
          rcases eq_or_lt_of_le hνμ with rfl | hlt
          · exact lt_of_not_ge hcrit
          · exact hmin μ hlt hμm
        · rintro ⟨m, hνm, hmmax, hmcrit, hmin, hr⟩
          have hm_gt : ν < m := by
            by_contra! hle'
            have heq : m = ν := le_antisymm hle' hνm
            subst heq
            exact hcrit hmcrit
          exact ⟨m, hm_gt, hmmax, hmcrit, fun μ h1 h2 ↦ hmin μ (by omega) h2, hr⟩
    · rw [algoLoop]
      simp only [hle, ↓reduceDIte, reduceCtorEq, false_iff]
      rintro ⟨m, hνm, hmmax, -⟩
      omega

/-- Exact specification of `algoRun`: `algoRun posShape γ logFn ε nMax = some r` holds if and
only if there is a minimal `ν` with `2 ≤ ν ≤ nMax` where the consecutive estimates `h_ν` and
`h_{ν-1}` differ by at most `ε`, in which case `r = h_ν`. -/
theorem algoRun_eq_some_iff (posShape : Bool) {l : ℕ} (γ : Fin l → ℕ → ItinerarySym l)
    (logFn : ℝ → ℝ) (ε : ℝ) (nMax : ℕ) (r : ℝ) :
    algoRun posShape γ logFn ε nMax = some r ↔
      ∃ ν : ℕ, 2 ≤ ν ∧ ν ≤ nMax ∧
        |algoEstimate logFn ν (algoState posShape γ ν) -
          algoEstimate logFn (ν - 1) (algoState posShape γ (ν - 1))| ≤ ε ∧
        (∀ μ : ℕ, 2 ≤ μ → μ < ν →
          ε < |algoEstimate logFn μ (algoState posShape γ μ) -
            algoEstimate logFn (μ - 1) (algoState posShape γ (μ - 1))|) ∧
        r = algoEstimate logFn ν (algoState posShape γ ν) := by
  unfold algoRun
  have h1 : algoInit posShape γ = algoState posShape γ (2 - 1) :=
    (algoState_one posShape γ).symm
  rw [h1]
  exact algoLoop_eq_some_iff posShape γ logFn ε nMax (nMax + 1 - 2) 2 rfl (le_refl 2) r

/-- Failure specification of `algoRun`: `algoRun posShape γ logFn ε nMax = none` holds if and
only if no step `ν` with `2 ≤ ν ≤ nMax` satisfies the consecutive-difference tolerance `ε`. -/
theorem algoRun_eq_none_iff (posShape : Bool) {l : ℕ} (γ : Fin l → ℕ → ItinerarySym l)
    (logFn : ℝ → ℝ) (ε : ℝ) (nMax : ℕ) :
    algoRun posShape γ logFn ε nMax = none ↔
      ∀ ν : ℕ, 2 ≤ ν → ν ≤ nMax →
        ε < |algoEstimate logFn ν (algoState posShape γ ν) -
          algoEstimate logFn (ν - 1) (algoState posShape γ (ν - 1))| := by
  classical
  constructor
  · intro hnone ν hν2 hνmax
    by_contra! hle
    let S : Finset ℕ := (Finset.Icc 2 nMax).filter fun μ ↦
      |algoEstimate logFn μ (algoState posShape γ μ) -
        algoEstimate logFn (μ - 1) (algoState posShape γ (μ - 1))| ≤ ε
    have hS : S.Nonempty := ⟨ν, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hν2, hνmax⟩, hle⟩⟩
    let m := S.min' hS
    have hm_mem := Finset.mem_filter.mp (S.min'_mem hS)
    have hm_Icc := Finset.mem_Icc.mp hm_mem.1
    have hsome : algoRun posShape γ logFn ε nMax =
        some (algoEstimate logFn m (algoState posShape γ m)) := by
      rw [algoRun_eq_some_iff]
      refine ⟨m, hm_Icc.1, hm_Icc.2, hm_mem.2, fun μ hμ2 hμm ↦ ?_, rfl⟩
      by_contra! hμle
      have hμ_mem : μ ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hμ2, by omega⟩, hμle⟩
      exact (not_le_of_gt hμm) (S.min'_le μ hμ_mem)
    rw [hnone] at hsome
    cases hsome
  · intro hfail
    rw [Option.eq_none_iff_forall_ne_some]
    intro r hr
    rw [algoRun_eq_some_iff] at hr
    obtain ⟨ν, hν2, hνmax, hcrit, -⟩ := hr
    exact (not_le_of_gt (hfail ν hν2 hνmax)) hcrit

/-- **Correctness of `algoRun`**: for any boundary-anchored $l$-modal map $f$, every step estimate
of `algoRun` on `kneadingSeq f a b c` equals `(1 / ν) * logFn ℓ_ν`, and `algoRun ... = some r`
holds if and only if `r` is the first such estimate with `2 ≤ ν ≤ nMax` meeting tolerance `ε`. -/
theorem algoRun_correct {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}
    (hf : IsMultimodal f a b l c posShape) (hba : IsBoundaryAnchored f a b)
    (logFn : ℝ → ℝ) (ε : ℝ) (nMax : ℕ) :
    (∀ {ν : ℕ}, 1 ≤ ν →
      algoEstimate logFn ν (algoState posShape (kneadingSeq f a b c) ν) =
        (1 / (ν : ℝ)) * logFn (Dynamics.lapNumber (f^[ν]) a b : ℝ)) ∧
      (∀ r : ℝ,
        algoRun posShape (kneadingSeq f a b c) logFn ε nMax = some r ↔
          ∃ ν : ℕ, 2 ≤ ν ∧ ν ≤ nMax ∧
            |(1 / (ν : ℝ)) * logFn (Dynamics.lapNumber (f^[ν]) a b : ℝ) -
              (1 / ((ν - 1 : ℕ) : ℝ)) * logFn (Dynamics.lapNumber (f^[ν - 1]) a b : ℝ)| ≤ ε ∧
            (∀ μ : ℕ, 2 ≤ μ → μ < ν →
              ε < |(1 / (μ : ℝ)) * logFn (Dynamics.lapNumber (f^[μ]) a b : ℝ) -
                (1 / ((μ - 1 : ℕ) : ℝ)) * logFn (Dynamics.lapNumber (f^[μ - 1]) a b : ℝ)|) ∧
            r = (1 / (ν : ℝ)) * logFn (Dynamics.lapNumber (f^[ν]) a b : ℝ)) := by
  have hest : ∀ {ν : ℕ}, 1 ≤ ν →
      algoEstimate logFn ν (algoState posShape (kneadingSeq f a b c) ν) =
        (1 / (ν : ℝ)) * logFn (Dynamics.lapNumber (f^[ν]) a b : ℝ) := by
    intro ν hν
    have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hf.hl_pos.ne'
    have hlap := (algoState_correct hf hba hν).2.2.2.2.2
    rw [algoEstimate_apply, ← hlap, Nat.cast_mul, mul_div_cancel_right₀ _ hl_ne]
  refine ⟨fun hν ↦ hest hν, fun r ↦ ?_⟩
  rw [algoRun_eq_some_iff]
  constructor
  · rintro ⟨ν, hν2, hνmax, hcrit, hmin, hr⟩
    refine ⟨ν, hν2, hνmax, ?_, fun μ hμ2 hμν ↦ ?_, ?_⟩
    · rwa [hest (by omega), hest (by omega)] at hcrit
    · have h := hmin μ hμ2 hμν
      rwa [hest (by omega), hest (by omega)] at h
    · rwa [hest (by omega)] at hr
  · rintro ⟨ν, hν2, hνmax, hcrit, hmin, hr⟩
    refine ⟨ν, hν2, hνmax, ?_, fun μ hμ2 hμν ↦ ?_, ?_⟩
    · rwa [hest (by omega), hest (by omega)]
    · have h := hmin μ hμ2 hμν
      rwa [hest (by omega), hest (by omega)]
    · rwa [hest (by omega)]

/-- **Correctness of `algoRun` for general (possibly unanchored) $l$-modal maps**: for every
`hf : IsMultimodal f a b l c posShape`, every step estimate of `algoRun` on `kneadingSeq f a b c`
equals `(1 / ν) * logFn (lapNumber ((extMap f)^[ν]) (a - 1) (b + 1))`, and
`algoRun ... = some r` holds if and only if `r` is the first such estimate with `2 ≤ ν ≤ nMax`
meeting tolerance `ε`. -/
theorem algoRun_correct_of_isMultimodal {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ}
    {posShape : Bool} (hf : IsMultimodal f a b l c posShape) (logFn : ℝ → ℝ)
    (ε : ℝ) (nMax : ℕ) :
    let F := extMap f a b l posShape
    (∀ {ν : ℕ}, 1 ≤ ν →
      algoEstimate logFn ν (algoState posShape (kneadingSeq f a b c) ν) =
        (1 / (ν : ℝ)) * logFn (Dynamics.lapNumber (F^[ν]) (a - 1) (b + 1) : ℝ)) ∧
      (∀ r : ℝ,
        algoRun posShape (kneadingSeq f a b c) logFn ε nMax = some r ↔
          ∃ ν : ℕ, 2 ≤ ν ∧ ν ≤ nMax ∧
            |(1 / (ν : ℝ)) * logFn (Dynamics.lapNumber (F^[ν]) (a - 1) (b + 1) : ℝ) -
              (1 / ((ν - 1 : ℕ) : ℝ)) *
                logFn (Dynamics.lapNumber (F^[ν - 1]) (a - 1) (b + 1) : ℝ)| ≤ ε ∧
            (∀ μ : ℕ, 2 ≤ μ → μ < ν →
              ε < |(1 / (μ : ℝ)) * logFn (Dynamics.lapNumber (F^[μ]) (a - 1) (b + 1) : ℝ) -
                (1 / ((μ - 1 : ℕ) : ℝ)) *
                  logFn (Dynamics.lapNumber (F^[μ - 1]) (a - 1) (b + 1) : ℝ)|) ∧
            r = (1 / (ν : ℝ)) *
              logFn (Dynamics.lapNumber (F^[ν]) (a - 1) (b + 1) : ℝ)) := by
  intro F
  have hc := algoRun_correct (extMap_isMultimodal hf) (extMap_isBoundaryAnchored hf) logFn ε nMax
  rwa [kneadingSeq_extMap_eq hf] at hc

/-- **Convergence of `(A4)-(A5)` estimates for general (possibly unanchored) $l$-modal maps**:
for every `hf : IsMultimodal f a b l c posShape`, the natural-logarithm step estimates
`algoEstimate Real.log ν (algoState posShape (kneadingSeq f a b c) ν)` converge to
`(Dynamics.coverEntropy f (Icc a b)).toReal` as `ν → ∞`. -/
theorem algoEstimate_tendsto_coverEntropy {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ}
    {posShape : Bool} (hf : IsMultimodal f a b l c posShape) :
    Filter.Tendsto
      (fun ν : ℕ ↦ algoEstimate Real.log ν (algoState posShape (kneadingSeq f a b c) ν))
      Filter.atTop (𝓝 (Dynamics.coverEntropy f (Icc a b)).toReal) := by
  have hF := extMap_isMultimodal hf
  have hFba := extMap_isBoundaryAnchored hf
  have ht := (theorem4_of_isBoundaryAnchored hF hFba).2
  rw [coverEntropy_extMap_eq hf] at ht
  refine ht.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with ν hν
  have hst := (algoState_correct_of_isMultimodal hf hν).2.2.2.2.1
  rw [algoEstimate_apply, hst.1, hst.2]
  ring

/-- **Convergence of `(A4)-(A5)` estimates in arbitrary logarithm base**: for any base `base`
(in particular `base = 2` for bits) and any `hf : IsMultimodal f a b l c posShape`,
`algoEstimate (Real.logb base) ν (algoState posShape (kneadingSeq f a b c) ν)` converges to
`(Dynamics.coverEntropy f (Icc a b)).toReal / Real.log base`. -/
theorem algoEstimate_tendsto_coverEntropy_logb {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ}
    {posShape : Bool} (hf : IsMultimodal f a b l c posShape) (base : ℝ) :
    Filter.Tendsto
      (fun ν : ℕ ↦
        algoEstimate (Real.logb base) ν (algoState posShape (kneadingSeq f a b c) ν))
      Filter.atTop (𝓝 ((Dynamics.coverEntropy f (Icc a b)).toReal / Real.log base)) := by
  have hdiv :
      (fun ν : ℕ ↦
        algoEstimate (Real.logb base) ν (algoState posShape (kneadingSeq f a b c) ν)) =
      fun ν : ℕ ↦
        algoEstimate Real.log ν (algoState posShape (kneadingSeq f a b c) ν) / Real.log base := by
    funext ν
    simp only [algoEstimate_apply, Real.logb]
    ring
  rw [hdiv]
  exact (algoEstimate_tendsto_coverEntropy hf).div_const (Real.log base)

/-- **Remark R2 upper bound on algorithm estimates (general unanchored maps)**: for every
`hf : IsMultimodal f a b l c posShape` and `ν ≥ 1`, the true topological entropy is bounded above
by `algoEstimate Real.log ν (algoState posShape (kneadingSeq f a b c) ν)`. -/
theorem algoEstimate_ge_coverEntropy {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ}
    {posShape : Bool} (hf : IsMultimodal f a b l c posShape) {ν : ℕ} (hν : 1 ≤ ν) :
    (Dynamics.coverEntropy f (Icc a b)).toReal ≤
      algoEstimate Real.log ν (algoState posShape (kneadingSeq f a b c) ν) := by
  have hF := extMap_isMultimodal hf
  have hR2 := remark_R2_lapNumber_upper hF hν
  rw [coverEntropy_extMap_eq hf] at hR2
  have hest := (algoRun_correct_of_isMultimodal hf Real.log 0 0).1 hν
  rw [hest]
  have hmul :
      (1 / (ν : ℝ)) *
          Real.log (Dynamics.lapNumber ((extMap f a b l posShape)^[ν]) (a - 1) (b + 1) : ℝ) =
        Real.log (Dynamics.lapNumber ((extMap f a b l posShape)^[ν]) (a - 1) (b + 1) : ℝ) /
          (ν : ℝ) := by
    ring
  linarith

end AlgorithmDef

/-! ### Exit-Loop Comparison: Bits vs. Nats (`SIMPLIFIEDALGOarXiv2022.tex:681-712`) -/

section ExitLoopComparison

/-- Raw natural-logarithm halt criterion (`SIMPLIFIEDALGOarXiv2022.tex:687`):
$|\ln x_2 - \ln x_1| \le \varepsilon$. -/
def haltCriteriaNat (x₁ x₂ ε : ℝ) : Prop :=
  |Real.log x₂ - Real.log x₁| ≤ ε

/-- Definitional expansion of `haltCriteriaNat`. -/
theorem haltCriteriaNat_def (x₁ x₂ ε : ℝ) :
    haltCriteriaNat x₁ x₂ ε = (|Real.log x₂ - Real.log x₁| ≤ ε) := by
  unfold haltCriteriaNat; rfl

/-- Characterization of `haltCriteriaNat`. -/
@[simp]
theorem haltCriteriaNat_iff (x₁ x₂ ε : ℝ) :
    haltCriteriaNat x₁ x₂ ε ↔ |Real.log x₂ - Real.log x₁| ≤ ε := by
  rw [haltCriteriaNat_def]

/-- Raw base-2 logarithm halt criterion (`SIMPLIFIEDALGOarXiv2022.tex:700`):
$|\log_2 x_2 - \log_2 x_1| \le \varepsilon$. -/
def haltCriteriaBit (x₁ x₂ ε : ℝ) : Prop :=
  |Real.logb 2 x₂ - Real.logb 2 x₁| ≤ ε

/-- Definitional expansion of `haltCriteriaBit`. -/
theorem haltCriteriaBit_def (x₁ x₂ ε : ℝ) :
    haltCriteriaBit x₁ x₂ ε = (|Real.logb 2 x₂ - Real.logb 2 x₁| ≤ ε) := by
  unfold haltCriteriaBit; rfl

/-- Characterization of `haltCriteriaBit`. -/
@[simp]
theorem haltCriteriaBit_iff (x₁ x₂ ε : ℝ) :
    haltCriteriaBit x₁ x₂ ε ↔ |Real.logb 2 x₂ - Real.logb 2 x₁| ≤ ε := by
  rw [haltCriteriaBit_def]

/-- Scaled natural-logarithm `(A4)` halt criterion (`SIMPLIFIEDALGOarXiv2022.tex:659`):
$\left|\frac{1}{\nu} \ln x_2 - \frac{1}{\nu - 1} \ln x_1\right| \le \varepsilon$. -/
def haltCriteriaNatScaled (ν : ℕ) (x₁ x₂ ε : ℝ) : Prop :=
  |(1 / (ν : ℝ)) * Real.log x₂ - (1 / ((ν - 1 : ℕ) : ℝ)) * Real.log x₁| ≤ ε

/-- Definitional expansion of `haltCriteriaNatScaled`. -/
theorem haltCriteriaNatScaled_def (ν : ℕ) (x₁ x₂ ε : ℝ) :
    haltCriteriaNatScaled ν x₁ x₂ ε =
      (|(1 / (ν : ℝ)) * Real.log x₂ - (1 / ((ν - 1 : ℕ) : ℝ)) * Real.log x₁| ≤ ε) := by
  unfold haltCriteriaNatScaled; rfl

/-- Characterization of `haltCriteriaNatScaled`. -/
@[simp]
theorem haltCriteriaNatScaled_iff (ν : ℕ) (x₁ x₂ ε : ℝ) :
    haltCriteriaNatScaled ν x₁ x₂ ε ↔
      |(1 / (ν : ℝ)) * Real.log x₂ - (1 / ((ν - 1 : ℕ) : ℝ)) * Real.log x₁| ≤ ε := by
  rw [haltCriteriaNatScaled_def]

/-- Scaled base-2 logarithm `(A4)` halt criterion:
$\left|\frac{1}{\nu} \log_2 x_2 - \frac{1}{\nu - 1} \log_2 x_1\right| \le \varepsilon$. -/
def haltCriteriaBitScaled (ν : ℕ) (x₁ x₂ ε : ℝ) : Prop :=
  |(1 / (ν : ℝ)) * Real.logb 2 x₂ - (1 / ((ν - 1 : ℕ) : ℝ)) * Real.logb 2 x₁| ≤ ε

/-- Definitional expansion of `haltCriteriaBitScaled`. -/
theorem haltCriteriaBitScaled_def (ν : ℕ) (x₁ x₂ ε : ℝ) :
    haltCriteriaBitScaled ν x₁ x₂ ε =
      (|(1 / (ν : ℝ)) * Real.logb 2 x₂ - (1 / ((ν - 1 : ℕ) : ℝ)) * Real.logb 2 x₁| ≤ ε) := by
  unfold haltCriteriaBitScaled; rfl

/-- Characterization of `haltCriteriaBitScaled`. -/
@[simp]
theorem haltCriteriaBitScaled_iff (ν : ℕ) (x₁ x₂ ε : ℝ) :
    haltCriteriaBitScaled ν x₁ x₂ ε ↔
      |(1 / (ν : ℝ)) * Real.logb 2 x₂ - (1 / ((ν - 1 : ℕ) : ℝ)) * Real.logb 2 x₁| ≤ ε := by
  rw [haltCriteriaBitScaled_def]

private lemma abs_div_log_two_le_imp {a ε : ℝ} (hε : 0 < ε) (h : |a / Real.log 2| ≤ ε) :
    |a| ≤ ε := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt_one : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  rw [abs_div, abs_of_pos hlog2_pos] at h
  have ha_le : |a| ≤ ε * Real.log 2 := (div_le_iff₀ hlog2_pos).mp h
  exact ha_le.trans (mul_le_of_le_one_right hε.le hlog2_lt_one.le)

/-- Base-2 raw halt criterion implies the natural-logarithm raw halt criterion
(`SIMPLIFIEDALGOarXiv2022.tex:691-709`), since $0 < \ln 2 < 1$. -/
theorem haltCriteriaBit_imp_haltCriteriaNat {x₁ x₂ ε : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hε : 0 < ε) (hbit : haltCriteriaBit x₁ x₂ ε) : haltCriteriaNat x₁ x₂ ε := by
  rw [haltCriteriaBit_iff, Real.logb, Real.logb, ← sub_div,
    ← Real.log_div hx₂.ne' hx₁.ne'] at hbit
  rw [haltCriteriaNat_iff, ← Real.log_div hx₂.ne' hx₁.ne']
  exact abs_div_log_two_le_imp hε hbit

/-- Base-2 scaled `(A4)` halt criterion implies the natural-logarithm scaled halt criterion,
since $0 < \ln 2 < 1$. -/
theorem haltCriteriaBitScaled_imp_haltCriteriaNatScaled {ν : ℕ} {x₁ x₂ ε : ℝ} (hν : 2 ≤ ν)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hε : 0 < ε) (hbit : haltCriteriaBitScaled ν x₁ x₂ ε) :
    haltCriteriaNatScaled ν x₁ x₂ ε := by
  have hν_sub : ((ν - 1 : ℕ) : ℝ) = (ν : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ ν by omega), Nat.cast_one]
  have heq :
      (1 / (ν : ℝ)) * Real.logb 2 x₂ - (1 / ((ν - 1 : ℕ) : ℝ)) * Real.logb 2 x₁ =
        Real.log (x₂ ^ (1 / (ν : ℝ)) / x₁ ^ (1 / ((ν : ℝ) - 1))) / Real.log 2 := by
    rw [Real.logb, Real.logb, hν_sub, mul_div_assoc', mul_div_assoc',
      ← Real.log_rpow hx₂, ← Real.log_rpow hx₁, ← sub_div,
      ← Real.log_div (Real.rpow_pos_of_pos hx₂ _).ne' (Real.rpow_pos_of_pos hx₁ _).ne']
  rw [haltCriteriaBitScaled_iff, heq] at hbit
  rw [haltCriteriaNatScaled_iff, hν_sub, ← Real.log_rpow hx₂, ← Real.log_rpow hx₁,
    ← Real.log_div (Real.rpow_pos_of_pos hx₂ _).ne' (Real.rpow_pos_of_pos hx₁ _).ne']
  exact abs_div_log_two_le_imp hε hbit

/-- Exit-loop comparison (`SIMPLIFIEDALGOarXiv2022.tex:710-712`, raw criterion `L687`/`L700`):
if `x` is everywhere positive, `0 < ε`, `n_nat` is minimal in
`{ν | 2 ≤ ν ∧ haltCriteriaNat (x (ν - 1)) (x ν) ε}`, and `n_bit` satisfies `2 ≤ n_bit` and
`haltCriteriaBit (x (n_bit - 1)) (x n_bit) ε`, then `n_nat ≤ n_bit`. -/
theorem exit_loop_bit_ge_nat_raw {x : ℕ → ℝ} {ε : ℝ} {n_nat n_bit : ℕ}
    (hx : ∀ ν : ℕ, 0 < x ν) (hε : 0 < ε)
    (h_nat_least : IsLeast {ν : ℕ | 2 ≤ ν ∧ haltCriteriaNat (x (ν - 1)) (x ν) ε} n_nat)
    (h_bit_ge : 2 ≤ n_bit) (h_bit_crit : haltCriteriaBit (x (n_bit - 1)) (x n_bit) ε) :
    n_nat ≤ n_bit :=
  h_nat_least.2 ⟨h_bit_ge, haltCriteriaBit_imp_haltCriteriaNat
    (hx (n_bit - 1)) (hx n_bit) hε h_bit_crit⟩

/-- Exit-loop comparison (`SIMPLIFIEDALGOarXiv2022.tex:710-712`, scaled `(A4)` criterion):
if `x` is everywhere positive, `0 < ε`, `n_nat` is minimal in
`{ν | 2 ≤ ν ∧ haltCriteriaNatScaled ν (x (ν - 1)) (x ν) ε}`, and `n_bit` satisfies `2 ≤ n_bit`
and `haltCriteriaBitScaled n_bit (x (n_bit - 1)) (x n_bit) ε`, then `n_nat ≤ n_bit`. -/
theorem exit_loop_bit_ge_nat {x : ℕ → ℝ} {ε : ℝ} {n_nat n_bit : ℕ}
    (hx : ∀ ν : ℕ, 0 < x ν) (hε : 0 < ε)
    (h_nat_least :
      IsLeast {ν : ℕ | 2 ≤ ν ∧ haltCriteriaNatScaled ν (x (ν - 1)) (x ν) ε} n_nat)
    (h_bit_ge : 2 ≤ n_bit)
    (h_bit_crit : haltCriteriaBitScaled n_bit (x (n_bit - 1)) (x n_bit) ε) :
    n_nat ≤ n_bit :=
  h_nat_least.2 ⟨h_bit_ge, haltCriteriaBitScaled_imp_haltCriteriaNatScaled
    h_bit_ge (hx (n_bit - 1)) (hx n_bit) hε h_bit_crit⟩

/-- Exit-loop comparison specialized to `algoRun`: whenever `0 < l`, `0 < ε`, every step sum
`s_ν + S_ν` up to `nMax` is positive, and `algoRun` in base `2` terminates at step `n_bit`,
running `algoRun` in base `e` terminates at a minimal step `n_nat` with `n_nat ≤ n_bit`. -/
theorem algoRun_exit_bit_ge_nat (posShape : Bool) {l : ℕ} (hl : 0 < l)
    (γ : Fin l → ℕ → ItinerarySym l) {ε : ℝ} (hε : 0 < ε) (nMax : ℕ)
    (hpos : ∀ ν : ℕ, 1 ≤ ν → ν ≤ nMax →
      0 < (∑ i : Fin l, (algoState posShape γ ν).sHist ν i) +
        (∑ i : Fin l, (algoState posShape γ ν).S i))
    {r_bit : ℝ} (h_bit : algoRun posShape γ (Real.logb 2) ε nMax = some r_bit) :
    ∃ (r_nat : ℝ) (n_nat n_bit : ℕ),
      algoRun posShape γ Real.log ε nMax = some r_nat ∧
        n_nat ≤ n_bit ∧
        IsLeast {ν : ℕ | 2 ≤ ν ∧ ν ≤ nMax ∧
          |algoEstimate Real.log ν (algoState posShape γ ν) -
            algoEstimate Real.log (ν - 1) (algoState posShape γ (ν - 1))| ≤ ε} n_nat ∧
        IsLeast {ν : ℕ | 2 ≤ ν ∧ ν ≤ nMax ∧
          |algoEstimate (Real.logb 2) ν (algoState posShape γ ν) -
            algoEstimate (Real.logb 2) (ν - 1) (algoState posShape γ (ν - 1))| ≤ ε} n_bit ∧
        r_nat = algoEstimate Real.log n_nat (algoState posShape γ n_nat) ∧
        r_bit = algoEstimate (Real.logb 2) n_bit (algoState posShape γ n_bit) := by
  classical
  rw [algoRun_eq_some_iff] at h_bit
  obtain ⟨n_bit, hbit_ge, hbit_max, hbit_crit, hbit_min, hr_bit⟩ := h_bit
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
  have hx1_pos :
      (0 : ℝ) <
        ((((∑ i : Fin l, (algoState posShape γ (n_bit - 1)).sHist (n_bit - 1) i) +
          (∑ i : Fin l, (algoState posShape γ (n_bit - 1)).S i) : ℕ) : ℝ) / (l : ℝ)) :=
    div_pos (Nat.cast_pos.mpr (hpos (n_bit - 1) (by omega) (by omega))) hl_pos
  have hx2_pos :
      (0 : ℝ) <
        ((((∑ i : Fin l, (algoState posShape γ n_bit).sHist n_bit i) +
          (∑ i : Fin l, (algoState posShape γ n_bit).S i) : ℕ) : ℝ) / (l : ℝ)) :=
    div_pos (Nat.cast_pos.mpr (hpos n_bit (by omega) hbit_max)) hl_pos
  have hbit_nat :
      |algoEstimate Real.log n_bit (algoState posShape γ n_bit) -
        algoEstimate Real.log (n_bit - 1) (algoState posShape γ (n_bit - 1))| ≤ ε := by
    simp only [algoEstimate_apply] at hbit_crit ⊢
    exact haltCriteriaBitScaled_imp_haltCriteriaNatScaled hbit_ge hx1_pos hx2_pos hε
      ((haltCriteriaBitScaled_iff _ _ _ _).mpr hbit_crit)
  let S : Finset ℕ := (Finset.Icc 2 nMax).filter fun ν ↦
    |algoEstimate Real.log ν (algoState posShape γ ν) -
      algoEstimate Real.log (ν - 1) (algoState posShape γ (ν - 1))| ≤ ε
  have hS : S.Nonempty :=
    ⟨n_bit, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hbit_ge, hbit_max⟩, hbit_nat⟩⟩
  let n_nat := S.min' hS
  have hnat_mem := Finset.mem_filter.mp (S.min'_mem hS)
  have hnat_Icc := Finset.mem_Icc.mp hnat_mem.1
  have hnat_min : ∀ μ : ℕ, 2 ≤ μ → μ < n_nat →
      ε < |algoEstimate Real.log μ (algoState posShape γ μ) -
        algoEstimate Real.log (μ - 1) (algoState posShape γ (μ - 1))| := by
    intro μ hμ2 hμlt
    by_contra! hμle
    exact (not_le_of_gt hμlt) (S.min'_le μ
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hμ2, by omega⟩, hμle⟩))
  refine ⟨algoEstimate Real.log n_nat (algoState posShape γ n_nat), n_nat, n_bit, ?_,
    S.min'_le n_bit (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hbit_ge, hbit_max⟩, hbit_nat⟩),
    ⟨⟨hnat_Icc.1, hnat_Icc.2, hnat_mem.2⟩, fun μ hμ ↦ ?_⟩,
    ⟨⟨hbit_ge, hbit_max, hbit_crit⟩, fun μ hμ ↦ ?_⟩, rfl, hr_bit⟩
  · rw [algoRun_eq_some_iff]
    exact ⟨n_nat, hnat_Icc.1, hnat_Icc.2, hnat_mem.2, hnat_min, rfl⟩
  · by_contra! hμlt
    exact (not_le_of_gt (hnat_min μ hμ.1 hμlt)) hμ.2.2
  · by_contra! hμlt
    exact (not_le_of_gt (hbit_min μ hμ.1 hμlt)) hμ.2.2

/-- Exit-loop comparison on `algoRun` for any (possibly unanchored) $l$-modal map `f` and
`ε > 0`: by `kneadingSeq_extMap_eq`, positivity of `s_ν(extMap f) + S_ν(extMap f)` holds for
every `ν ≥ 1`, so termination of `algoRun` in base `2` at minimal step `n_bit` implies
termination in base `e` at a minimal step `n_nat ≤ n_bit`. -/
theorem algoRun_exit_bit_ge_nat_of_isMultimodal {f : ℝ → ℝ} {a b : ℝ} {l : ℕ}
    {c : Fin l → ℝ} {posShape : Bool} (hf : IsMultimodal f a b l c posShape)
    {ε : ℝ} (hε : 0 < ε) (nMax : ℕ) {r_bit : ℝ}
    (h_bit : algoRun posShape (kneadingSeq f a b c) (Real.logb 2) ε nMax = some r_bit) :
    ∃ (r_nat : ℝ) (n_nat n_bit : ℕ),
      algoRun posShape (kneadingSeq f a b c) Real.log ε nMax = some r_nat ∧
        n_nat ≤ n_bit ∧
        IsLeast {ν : ℕ | 2 ≤ ν ∧ ν ≤ nMax ∧
          |algoEstimate Real.log ν (algoState posShape (kneadingSeq f a b c) ν) -
            algoEstimate Real.log (ν - 1)
              (algoState posShape (kneadingSeq f a b c) (ν - 1))| ≤ ε} n_nat ∧
        IsLeast {ν : ℕ | 2 ≤ ν ∧ ν ≤ nMax ∧
          |algoEstimate (Real.logb 2) ν (algoState posShape (kneadingSeq f a b c) ν) -
            algoEstimate (Real.logb 2) (ν - 1)
              (algoState posShape (kneadingSeq f a b c) (ν - 1))| ≤ ε} n_bit ∧
        r_nat = algoEstimate Real.log n_nat (algoState posShape (kneadingSeq f a b c) n_nat) ∧
        r_bit =
          algoEstimate (Real.logb 2) n_bit (algoState posShape (kneadingSeq f a b c) n_bit) := by
  have hpos : ∀ ν : ℕ, 1 ≤ ν → ν ≤ nMax →
      0 < (∑ i : Fin l, (algoState posShape (kneadingSeq f a b c) ν).sHist ν i) +
        (∑ i : Fin l, (algoState posShape (kneadingSeq f a b c) ν).S i) :=
    fun ν hν _ ↦ (algoState_correct_of_isMultimodal hf hν).2.2.2.2.2.2
  exact algoRun_exit_bit_ge_nat posShape hf.hl_pos (kneadingSeq f a b c) hε nMax hpos h_bit

/-- Exit-loop comparison on `algoRun` for any boundary-anchored multimodal map `f` and `ε > 0`,
where positivity of `s_ν + S_ν` at every step `ν ≥ 1` holds automatically from `(account3)`. -/
theorem algoRun_exit_bit_ge_nat_of_isBoundaryAnchored {f : ℝ → ℝ} {a b : ℝ} {l : ℕ}
    {c : Fin l → ℝ} {posShape : Bool} (hf : IsMultimodal f a b l c posShape)
    (_hba : IsBoundaryAnchored f a b) {ε : ℝ} (hε : 0 < ε) (nMax : ℕ) {r_bit : ℝ}
    (h_bit : algoRun posShape (kneadingSeq f a b c) (Real.logb 2) ε nMax = some r_bit) :
    ∃ (r_nat : ℝ) (n_nat n_bit : ℕ),
      algoRun posShape (kneadingSeq f a b c) Real.log ε nMax = some r_nat ∧
        n_nat ≤ n_bit ∧
        IsLeast {ν : ℕ | 2 ≤ ν ∧ ν ≤ nMax ∧
          |algoEstimate Real.log ν (algoState posShape (kneadingSeq f a b c) ν) -
            algoEstimate Real.log (ν - 1)
              (algoState posShape (kneadingSeq f a b c) (ν - 1))| ≤ ε} n_nat ∧
        IsLeast {ν : ℕ | 2 ≤ ν ∧ ν ≤ nMax ∧
          |algoEstimate (Real.logb 2) ν (algoState posShape (kneadingSeq f a b c) ν) -
            algoEstimate (Real.logb 2) (ν - 1)
              (algoState posShape (kneadingSeq f a b c) (ν - 1))| ≤ ε} n_bit ∧
        r_nat = algoEstimate Real.log n_nat (algoState posShape (kneadingSeq f a b c) n_nat) ∧
        r_bit =
          algoEstimate (Real.logb 2) n_bit (algoState posShape (kneadingSeq f a b c) n_bit) :=
  algoRun_exit_bit_ge_nat_of_isMultimodal hf hε nMax h_bit

/-- **Counterexample to literal `(halt)` Eq. `(21)` (`SIMPLIFIEDALGOarXiv2022.tex:659`)**:
Eq. `(21)` prints $(s_\nu + S_\nu)/l$ in both logarithms instead of $(s_{\nu-1} + S_{\nu-1})/l$
in the second logarithm. On the full tent map `f x = 1 - |2 * x - 1|` on `[0, 1]` (`l = 1`,
`c _ = 1/2`, boundary-anchored positive shape), we have `s₁ + S₁ = 2` and `s₂ + S₂ = 4`, so at
`ν = 2` with `ε = 1/10`, `algoRun` halts at `ν = 2` with consecutive difference `0 ≤ 1/10` and
estimate `Real.log 2`, whereas the literal Eq. `(21)` expression exceeds `1/10` (equaling
`Real.log 2`). -/
theorem refute_literal_halt_eq :
    let f : ℝ → ℝ := fun x ↦ 1 - |2 * x - 1|
    let c : Fin 1 → ℝ := fun _ ↦ 1 / 2
    IsMultimodal f 0 1 1 c true ∧ IsBoundaryAnchored f 0 1 ∧
      sumTransversal f 0 1 c 1 + sumBadContribution f 0 1 c 1 = 2 ∧
      sumTransversal f 0 1 c 2 + sumBadContribution f 0 1 c 2 = 4 ∧
      algoRun true (kneadingSeq f 0 1 c) Real.log (1 / 10) 2 = some (Real.log 2) ∧
      (1 / 10 : ℝ) <
        |(1 / (2 : ℝ)) *
            Real.log (((sumTransversal f 0 1 c 2 + sumBadContribution f 0 1 c 2 : ℕ) : ℝ) /
              (1 : ℝ)) -
          (1 / ((2 - 1 : ℕ) : ℝ)) *
            Real.log (((sumTransversal f 0 1 c 2 + sumBadContribution f 0 1 c 2 : ℕ) : ℝ) /
              (1 : ℝ))| := by
  let f : ℝ → ℝ := fun x ↦ 1 - |2 * x - 1|
  let c : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have hbp0 : bp (0 : ℝ) 1 c 0 = 0 := bp_zero 0 1 c
  have hbp1 : bp (0 : ℝ) 1 c 1 = 1 / 2 := bp_succ_eq_c 0 1 c (j := 0) Nat.one_pos
  have hbp2 : bp (0 : ℝ) 1 c 2 = 1 := bp_last 0 1 c
  have hf : IsMultimodal f 0 1 1 c true := by
    refine ⟨Nat.one_pos, zero_lt_one, fun i j _ ↦ by omega,
      fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_, ?_, fun j ↦ ?_⟩
    · exact continuousOn_const.sub
        ((continuousOn_const.mul continuousOn_id).sub continuousOn_const).abs
    · intro x hx
      have h_abs : |2 * x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact ⟨by linarith, sub_le_self 1 (abs_nonneg _)⟩
    · fin_cases j
      · split_ifs with hcond
        · change StrictMonoOn f (Set.Icc (bp 0 1 c 0) (bp 0 1 c 1))
          rw [hbp0, hbp1]
          intro x hx y hy hxy
          have hx' : |2 * x - 1| = -(2 * x - 1) := abs_of_nonpos (by linarith [hx.2])
          have hy' : |2 * y - 1| = -(2 * y - 1) := abs_of_nonpos (by linarith [hy.2])
          dsimp only [f]; rw [hx', hy']; linarith
        · exfalso; revert hcond; decide
      · split_ifs with hcond
        · exfalso; revert hcond; decide
        · change StrictAntiOn f (Set.Icc (bp 0 1 c 1) (bp 0 1 c 2))
          rw [hbp1, hbp2]
          intro x hx y hy hxy
          have hx' : |2 * x - 1| = 2 * x - 1 := abs_of_nonneg (by linarith [hx.1])
          have hy' : |2 * y - 1| = 2 * y - 1 := abs_of_nonneg (by linarith [hy.1])
          dsimp only [f]; rw [hx', hy']; linarith
  have hba : IsBoundaryAnchored f 0 1 :=
    (isBoundaryAnchored_def f 0 1).mpr
      ⟨Or.inl (by dsimp [f]; norm_num), Or.inl (by dsimp [f]; norm_num)⟩
  have hγ1 : kneadingSeq f 0 1 c 0 1 = .interval 1 := by
    rw [kneadingSeq_def, itinerary_eq_interval_iff hf (Set.Ioo_subset_Icc_self (hf.hc_mem 0)) 1 1]
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, lapInterval_last 0 1 Nat.one_pos c]
    have hbp : bp (0 : ℝ) 1 c (Fin.last 1).castSucc = 1 / 2 := hbp1
    rw [hbp]
    have hf1 : f^[1] (c 0) = 1 := by dsimp [f, c]; norm_num
    rw [hf1]
    exact ⟨by norm_num, le_rfl⟩
  have hγ2 : kneadingSeq f 0 1 c 0 2 = .interval 0 := by
    rw [kneadingSeq_def, itinerary_eq_interval_iff hf (Set.Ioo_subset_Icc_self (hf.hc_mem 0)) 2 0]
    rw [lapInterval_zero, show ((0 : Fin 2).succ : Fin 3) = 1 from rfl, hbp1]
    have hf2 : f^[2] (c 0) = 0 := by
      change f (f (1 / 2)) = 0
      dsimp [f]; norm_num
    rw [hf2]
    exact ⟨le_rfl, by norm_num⟩
  have hω1 : (algoState true (kneadingSeq f 0 1 c) 1).ω 0 = ⟨.max, .interval 1⟩ := by
    rw [algoState_one, algoInit_ω, hγ1]
    simp
  have hK1 : (algoState true (kneadingSeq f 0 1 c) 1).K 0 = ∅ := by
    rw [algoState_one, algoInit_K, Finset.image_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro k hk
    obtain rfl : k = 0 := Subsingleton.elim k 0
    rw [Finset.mem_filter] at hk
    have hk' := hk.2
    rw [← algoInit_ω true (kneadingSeq f 0 1 c) 0, ← algoState_one true (kneadingSeq f 0 1 c),
      hω1] at hk'
    exact (by simp [mem_badSyms_iff] :
      ¬ (⟨.max, .interval 1⟩ : MinMaxSym 1) ∈ badSyms (0 : Fin 1)) hk'
  have hst1_S : (algoState true (kneadingSeq f 0 1 c) 1).S 0 = 0 := by
    rw [algoState_one, algoInit_S, ← algoState_one true (kneadingSeq f 0 1 c), hK1]
    simp
  have hst1_s : (algoState true (kneadingSeq f 0 1 c) 1).sHist 1 0 = 2 := by
    rw [algoState_one, algoInit_sHist_one, ← algoState_one true (kneadingSeq f 0 1 c), hst1_S]
  have hω2 : (algoState true (kneadingSeq f 0 1 c) 2).ω 0 = ⟨.min, .interval 0⟩ := by
    rw [algoState_add_two, algoStep_ω, hω1, hγ2]
    simp
  have hK2 : (algoState true (kneadingSeq f 0 1 c) 2).K 0 = ∅ := by
    rw [algoState_add_two, algoStep_K, hK1, Finset.empty_union, Finset.image_eq_empty,
      Finset.eq_empty_iff_forall_notMem]
    intro k hk
    obtain rfl : k = 0 := Subsingleton.elim k 0
    rw [Finset.mem_filter] at hk
    have hk' := hk.2
    change (algoState true (kneadingSeq f 0 1 c) 2).ω 0 ∈ badSyms (0 : Fin 1) at hk'
    rw [hω2] at hk'
    exact (by simp [mem_badSyms_iff] :
      ¬ (⟨.min, .interval 0⟩ : MinMaxSym 1) ∈ badSyms (0 : Fin 1)) hk'
  have hst2_S : (algoState true (kneadingSeq f 0 1 c) 2).S 0 = 0 := by
    rw [algoState_add_two, algoStep_S, ← algoState_add_two true (kneadingSeq f 0 1 c) 0, hK2]
    simp
  have hst2_s : (algoState true (kneadingSeq f 0 1 c) 2).sHist 2 0 = 4 := by
    rw [algoState_add_two, algoStep_sHist]
    simp only [show (2 : ℕ) = 0 + 1 + 1 from rfl, ↓reduceIte,
      ← algoState_add_two true (kneadingSeq f 0 1 c) 0, hst2_S, Nat.sub_zero,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Fin.sum_univ_one]
    have h0 : (algoState true (kneadingSeq f 0 1 c) 1).sHist 0 0 = 1 := by
      rw [algoState_one, algoInit_sHist_zero]
    rw [h0, hst1_s]
    norm_num
  have hsum1 : sumTransversal f 0 1 c 1 + sumBadContribution f 0 1 c 1 = 2 := by
    have hc1 := (algoState_correct hf hba (le_refl 1)).2.2.2.2.1
    rw [← hc1.1, ← hc1.2, Fin.sum_univ_one, Fin.sum_univ_one, hst1_s, hst1_S]
  have hsum2 : sumTransversal f 0 1 c 2 + sumBadContribution f 0 1 c 2 = 4 := by
    have hc2 := (algoState_correct hf hba (by norm_num : 1 ≤ 2)).2.2.2.2.1
    rw [← hc2.1, ← hc2.2, Fin.sum_univ_one, Fin.sum_univ_one, hst2_s, hst2_S]
  have hest1 : algoEstimate Real.log 1 (algoState true (kneadingSeq f 0 1 c) 1) = Real.log 2 := by
    rw [algoEstimate_apply, Fin.sum_univ_one, Fin.sum_univ_one, hst1_s, hst1_S]
    norm_num
  have hest2 : algoEstimate Real.log 2 (algoState true (kneadingSeq f 0 1 c) 2) = Real.log 2 := by
    rw [algoEstimate_apply, Fin.sum_univ_one, Fin.sum_univ_one, hst2_s, hst2_S]
    simp only [add_zero, Nat.cast_ofNat, Nat.cast_one, div_one]
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  have hrun : algoRun true (kneadingSeq f 0 1 c) Real.log (1 / 10) 2 = some (Real.log 2) := by
    rw [algoRun_eq_some_iff]
    refine ⟨2, le_rfl, le_rfl, ?_, fun μ hμ2 hμlt ↦ by omega, hest2.symm⟩
    rw [hest2, hest1, sub_self, abs_zero]
    norm_num
  have hlit :
      (1 / 10 : ℝ) <
        |(1 / (2 : ℝ)) *
            Real.log (((sumTransversal f 0 1 c 2 + sumBadContribution f 0 1 c 2 : ℕ) : ℝ) /
              (1 : ℝ)) -
          (1 / ((2 - 1 : ℕ) : ℝ)) *
            Real.log (((sumTransversal f 0 1 c 2 + sumBadContribution f 0 1 c 2 : ℕ) : ℝ) /
              (1 : ℝ))| := by
    rw [hsum2]
    simp only [Nat.cast_ofNat, div_one, Nat.add_one_sub_one, Nat.cast_one]
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    have hlog2 : (1 / 10 : ℝ) < Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have heq : |(1 / (2 : ℝ)) * ((2 : ℕ) * Real.log 2) - 1 / 1 * ((2 : ℕ) * Real.log 2)| =
        Real.log 2 := by
      have hsub : (1 / (2 : ℝ)) * ((2 : ℕ) * Real.log 2) - 1 / 1 * ((2 : ℕ) * Real.log 2) =
          -Real.log 2 := by
        norm_num; ring
      rw [hsub, abs_neg, abs_of_pos (by linarith)]
    linarith
  exact ⟨hf, hba, hsum1, hsum2, hrun, hlit⟩

end ExitLoopComparison

end Papers.arxiv_2204_05722
