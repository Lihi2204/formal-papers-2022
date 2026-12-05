module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Yiasemides, "The Variance of the
   Sum of Two Squares over Intervals in $\mathbb{F}_q [T]$: I", arXiv:2204.04459 (v1),
   https://arxiv.org/abs/2204.04459. Original paper copyright (c) 2022 Michael Yiasemides,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2204_04459.HankelPartitions

import Mathlib.Tactic.Ring

/-!
# Finite-Field Enumeration of Reduced Hankel Matrices and Reduction Fibers (Section 3.2)

Formalization under standard Lean axioms of Section 3.2 of Yiasemides (`arXiv:2204.04459v1`),
evaluating the cardinalities of `S_Red(P)` (Lemma 2, including the repaired `p₁' = 0` formula),
`S_Hank(M)` (Lemma 3), and `S_Hank(P)`:

* `Papers.arxiv_2204_04459.reducedMatricesFinset`,
  `Papers.arxiv_2204_04459.card_reducedMatricesFinset`,
  `Papers.arxiv_2204_04459.card_reducedMatricesFinset_piOne_add_zero`.
* `Papers.arxiv_2204_04459.hankelFiberFinset`,
  `Papers.arxiv_2204_04459.card_hankelFiberFinset`,
  `Papers.arxiv_2204_04459.hankelRed_surjective_on_reduced`.
* `Papers.arxiv_2204_04459.hankelPartitionFinset`,
  `Papers.arxiv_2204_04459.card_hankelPartitionFinset`.

## Source correspondence

* `Sums_of_Squares_p1_v1.tex`:
  * Section 3.2, lines 692–709 (`Definition 1`): `reducedMatricesFinset`, `hankelFiberFinset`,
    `hankelPartitionFinset`.
  * Section 3.2, Lemma 2, lines 715–740
    (`\label{lemma, number of reduced matrices with given partition}`):
    `card_reducedMatricesFinset`, `card_reducedMatricesFinset_piOne_add_zero`.
  * Section 3.2, Lemma 3, lines 744–758
    (`\label{lemma, number of Hankel matrices with given reduced matrix}`):
    `card_hankelFiberFinset`, `hankelRed_surjective_on_reduced`, `card_hankelPartitionFinset`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2204_04459

section FiniteFieldEnum

variable {F : Type*} [Field F]

/-- Finite set `S_Red(P)` of all `n × n` reduced matrices over `F` with partition `P`. -/
noncomputable def reducedMatricesFinset [Fintype F] {n : ℕ} (P : HankelPartition n) :
    Finset (Matrix (Fin n) (Fin n) F) :=
  let _ := Classical.decPred fun M : Matrix (Fin n) (Fin n) F ↦ HasHankelPartition M P
  Finset.univ.filter fun M ↦ HasHankelPartition M P

@[simp]
theorem mem_reducedMatricesFinset [Fintype F] {n : ℕ} {P : HankelPartition n}
    {M : Matrix (Fin n) (Fin n) F} :
    M ∈ reducedMatricesFinset (F := F) P ↔ HasHankelPartition M P := by
  classical
  simp [reducedMatricesFinset]

/-- Exact cardinality `|S_Red(P)|` over a finite field of order `q`:
* `(q - 1)^t * q^(r - t)` when `1 ≤ P.piParam`;
* `(q - 1)^(t - 1) * q^(r - (t - 1))` when `P.piParam = 0`. -/
theorem card_reducedMatricesFinset [Fintype F] :
    ∀ {n : ℕ} (P : HankelPartition n),
      (reducedMatricesFinset (F := F) P).card =
        if 1 ≤ P.piParam then
          (Fintype.card F - 1) ^ P.blockCount * Fintype.card F ^ (P.rankParam - P.blockCount)
        else
          (Fintype.card F - 1) ^ (P.blockCount - 1) *
            Fintype.card F ^ (P.rankParam - (P.blockCount - 1))
  | n, P => by
    classical
    let q := Fintype.card F
    by_cases hnil : P.tailBlocks = []
    · have hbc : P.blockCount = 1 := by simp [HankelPartition.blockCount_def, hnil]
      have hrk : P.rankParam = P.piParam := by simp [HankelPartition.rankParam_def, hnil]
      by_cases hpi : 1 ≤ P.piParam
      · rw [ite_eq_left hpi, hbc, hrk, pow_one]
        have hsum0 : P.zeroPad + P.piParam = n := by
          have := P.sum_eq; rw [hnil, List.sum_nil] at this; omega
        let S : Finset (Matrix (Fin P.piParam) (Fin P.piParam) F) :=
          Finset.univ.filter fun H1' ↦ IsLowerSkewTriangularHankel H1'
        let f : {H1' : Matrix (Fin P.piParam) (Fin P.piParam) F // H1' ∈ S} →
            {M : Matrix (Fin n) (Fin n) F // M ∈ reducedMatricesFinset (F := F) P} :=
          fun H1' ↦ ⟨finBlockDiag2 hsum0 0 H1'.1, by
            rw [mem_reducedMatricesFinset, hasHankelPartition_nil_iff hnil]
            exact ⟨H1'.1, Or.inr (Finset.mem_filter.mp H1'.2).2, rfl⟩⟩
        have hf_bij : Function.Bijective f := by
          refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
          · have h1 := congrArg Subtype.val hab
            ext i j
            have hij := congrFun (congrFun h1 ⟨P.zeroPad + i.1, by omega⟩)
              ⟨P.zeroPad + j.1, by omega⟩
            simpa [f, finBlockDiag2_apply, i.2, j.2] using hij
          · have hy := mem_reducedMatricesFinset.mp y.2
            rw [hasHankelPartition_nil_iff hnil] at hy
            obtain ⟨H1', hH1', heq⟩ := hy
            refine ⟨⟨H1', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH1'.resolve_left (by omega)⟩⟩,
              Subtype.ext ?_⟩
            simpa [f] using heq.symm
        have hcard : (reducedMatricesFinset (F := F) P).card = S.card := by
          have h := Fintype.card_of_bijective hf_bij
          simpa only [Fintype.card_coe] using h.symm
        rw [hcard]
        exact card_filter_isLowerSkewTriangularHankel hpi
      · have hpi0 : P.piParam = 0 := by omega
        rw [ite_eq_right hpi, hbc, hrk, hpi0]
        simp only [Nat.sub_self, pow_zero, mul_one]
        have hsingleton : reducedMatricesFinset (F := F) P = {0} := by
          ext M
          rw [mem_reducedMatricesFinset, hasHankelPartition_nil_iff hnil, Finset.mem_singleton]
          constructor
          · rintro ⟨H1', _, rfl⟩
            exact finBlockDiag2_zero_piZero _ hpi0 H1'
          · rintro rfl
            refine ⟨0, Or.inl hpi0, ?_⟩
            exact (finBlockDiag2_zero_piZero _ hpi0 0).symm
        rw [hsingleton, Finset.card_singleton]
    · have ih := card_reducedMatricesFinset (P.peelTail hnil)
      have hpeel_pi : 1 ≤ (P.peelTail hnil).piParam := P.peelTail_piParam_pos hnil
      rw [ite_eq_left hpeel_pi] at ih
      have hbc_rel : (P.peelTail hnil).blockCount + 1 = P.blockCount := P.peelTail_blockCount hnil
      have hrk_rel : (P.peelTail hnil).rankParam + P.piParam = P.rankParam := by
        rw [HankelPartition.rankParam_def, HankelPartition.rankParam_def,
          HankelPartition.peelTail_piParam, HankelPartition.peelTail_tailBlocks]
        have hsplit := List.dropLast_append_getLast hnil
        have hsum : P.tailBlocks.sum = P.tailBlocks.dropLast.sum + P.tailBlocks.getLast hnil := by
          conv_lhs => rw [← hsplit, List.sum_append, List.sum_singleton]
        omega
      have hbc_le : (P.peelTail hnil).blockCount ≤ (P.peelTail hnil).rankParam :=
        (P.peelTail hnil).blockCount_le_rankParam_of_pi_pos hpeel_pi
      have hsum_full : P.rhoParam + (P.zeroPad + P.piParam) = n := by
        have := P.sum_eq; rw [HankelPartition.rhoParam_def]; omega
      by_cases hpi : 1 ≤ P.piParam
      · rw [ite_eq_left hpi]
        let S1 : Finset (Matrix (Fin P.piParam) (Fin P.piParam) F) :=
          Finset.univ.filter fun H1' ↦ IsLowerSkewTriangularHankel H1'
        let f : {Mtop : Matrix (Fin P.rhoParam) (Fin P.rhoParam) F //
              Mtop ∈ reducedMatricesFinset (F := F) (P.peelTail hnil)} ×
            {H1' : Matrix (Fin P.piParam) (Fin P.piParam) F // H1' ∈ S1} →
            {M : Matrix (Fin n) (Fin n) F // M ∈ reducedMatricesFinset (F := F) P} :=
          fun ⟨Mtop, H1'⟩ ↦ ⟨finBlockDiag2 hsum_full Mtop.1 (finBlockDiag2 rfl 0 H1'.1), by
            rw [mem_reducedMatricesFinset, hasHankelPartition_cons_iff hnil]
            exact ⟨Mtop.1, H1'.1, mem_reducedMatricesFinset.mp Mtop.2,
              Or.inr (Finset.mem_filter.mp H1'.2).2, rfl⟩⟩
        have hf_bij : Function.Bijective f := by
          refine ⟨fun ⟨a1, a2⟩ ⟨b1, b2⟩ hab ↦ ?_, fun y ↦ ?_⟩
          · have h1 := congrArg Subtype.val hab
            have ha : a1 = b1 := Subtype.ext <| by
              ext i j
              have hij := congrFun (congrFun h1 ⟨i.1, by have := P.rhoParam_lt; omega⟩)
                ⟨j.1, by have := P.rhoParam_lt; omega⟩
              simpa [f, finBlockDiag2_apply, i.2, j.2] using hij
            have hb : a2 = b2 := Subtype.ext <| by
              ext i j
              have hij := congrFun (congrFun h1 ⟨P.rhoParam + (P.zeroPad + i.1), by omega⟩)
                ⟨P.rhoParam + (P.zeroPad + j.1), by omega⟩
              have hni : ¬ P.rhoParam + (P.zeroPad + i.1) < P.rhoParam := by omega
              have hnj : ¬ P.rhoParam + (P.zeroPad + j.1) < P.rhoParam := by omega
              have hzi : ¬ (P.rhoParam + (P.zeroPad + i.1) - P.rhoParam) < P.zeroPad := by omega
              have hzj : ¬ (P.rhoParam + (P.zeroPad + j.1) - P.rhoParam) < P.zeroPad := by omega
              simp only [f, finBlockDiag2_apply, hni, hnj, hzi, hzj, ↓reduceDIte] at hij
              convert hij using 2 <;> ext <;> simp
            exact Prod.ext ha hb
          · have hy := mem_reducedMatricesFinset.mp y.2
            rw [hasHankelPartition_cons_iff hnil] at hy
            obtain ⟨Mtop, H1', htop, hH1', heq⟩ := hy
            refine ⟨(⟨Mtop, mem_reducedMatricesFinset.mpr htop⟩,
              ⟨H1', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH1'.resolve_left (by omega)⟩⟩),
              Subtype.ext ?_⟩
            simpa [f] using heq.symm
        have hcard : (reducedMatricesFinset (F := F) P).card =
            (reducedMatricesFinset (F := F) (P.peelTail hnil)).card * S1.card := by
          have h := Fintype.card_of_bijective hf_bij
          simpa only [Fintype.card_prod, Fintype.card_coe] using h.symm
        rw [hcard, ih, card_filter_isLowerSkewTriangularHankel hpi, ← hbc_rel]
        have hexp :
            ((P.peelTail hnil).rankParam - (P.peelTail hnil).blockCount) + (P.piParam - 1) =
            P.rankParam - ((P.peelTail hnil).blockCount + 1) := by omega
        calc
          (q - 1) ^ (P.peelTail hnil).blockCount *
              q ^ ((P.peelTail hnil).rankParam - (P.peelTail hnil).blockCount) *
              ((q - 1) * q ^ (P.piParam - 1))
              = ((q - 1) ^ (P.peelTail hnil).blockCount * (q - 1)) *
                  (q ^ ((P.peelTail hnil).rankParam - (P.peelTail hnil).blockCount) *
                    q ^ (P.piParam - 1)) := by ring
          _ = (q - 1) ^ ((P.peelTail hnil).blockCount + 1) *
                q ^ (((P.peelTail hnil).rankParam - (P.peelTail hnil).blockCount) +
                  (P.piParam - 1)) := by rw [← pow_succ, ← pow_add]
          _ = _ := by rw [hexp]
      · have hpi0 : P.piParam = 0 := by omega
        rw [ite_eq_right hpi]
        let f : {Mtop : Matrix (Fin P.rhoParam) (Fin P.rhoParam) F //
              Mtop ∈ reducedMatricesFinset (F := F) (P.peelTail hnil)} →
            {M : Matrix (Fin n) (Fin n) F // M ∈ reducedMatricesFinset (F := F) P} :=
          fun Mtop ↦ ⟨finBlockDiag2 hsum_full Mtop.1 (finBlockDiag2 rfl 0 0), by
            rw [mem_reducedMatricesFinset, hasHankelPartition_cons_iff hnil]
            exact ⟨Mtop.1, 0, mem_reducedMatricesFinset.mp Mtop.2, Or.inl hpi0, rfl⟩⟩
        have hf_bij : Function.Bijective f := by
          refine ⟨fun a b hab ↦ Subtype.ext ?_, fun y ↦ ?_⟩
          · have h1 := congrArg Subtype.val hab
            ext i j
            have hij := congrFun (congrFun h1 ⟨i.1, by have := P.rhoParam_lt; omega⟩)
              ⟨j.1, by have := P.rhoParam_lt; omega⟩
            simpa [f, finBlockDiag2_apply, i.2, j.2] using hij
          · have hy := mem_reducedMatricesFinset.mp y.2
            rw [hasHankelPartition_cons_iff hnil] at hy
            obtain ⟨Mtop, H1', htop, _, heq⟩ := hy
            refine ⟨⟨Mtop, mem_reducedMatricesFinset.mpr htop⟩, Subtype.ext ?_⟩
            have hH0 : H1' = 0 := by ext i; exact Fin.elim0 (Fin.cast hpi0 i)
            rw [hH0] at heq
            exact heq.symm
        have hcard : (reducedMatricesFinset (F := F) P).card =
            (reducedMatricesFinset (F := F) (P.peelTail hnil)).card := by
          have h := Fintype.card_of_bijective hf_bij
          simpa only [Fintype.card_coe] using h.symm
        rw [hcard, ih]
        have hbc1 : P.blockCount - 1 = (P.peelTail hnil).blockCount := by omega
        have hrk1 : P.rankParam = (P.peelTail hnil).rankParam := by omega
        rw [hbc1, hrk1]
termination_by n _ => n
decreasing_by
  exact P.rhoParam_lt

/-- Combined cardinality for fixed `tailBlocks = [p_t, …, p₂]` summing `p₁' = 0` (`p₁'' = n - ρ₁`)
and `p₁' = 1` (`p₁'' = n - ρ₁ - 1`):
`|S_Red(0, ...)| + |S_Red(1, ...)| = (q - 1)^{t-1} * q^{ρ₁ - (t-1) + 1}`. -/
theorem card_reducedMatricesFinset_piOne_add_zero [Fintype F] {n ρ₁ : ℕ} (hρn : ρ₁ + 2 ≤ n)
    (tailBlocks : List ℕ) (htail_pos : ∀ p ∈ tailBlocks, 1 ≤ p) (htail_sum : tailBlocks.sum = ρ₁) :
    let P0 : HankelPartition n := ⟨0, n - ρ₁, tailBlocks, htail_pos, by omega, by omega⟩
    let P1 : HankelPartition n := ⟨1, n - ρ₁ - 1, tailBlocks, htail_pos, by omega, by omega⟩
    (reducedMatricesFinset (F := F) P0).card + (reducedMatricesFinset (F := F) P1).card =
      (Fintype.card F - 1) ^ tailBlocks.length *
        Fintype.card F ^ (ρ₁ - tailBlocks.length + 1) := by
  intro P0 P1
  rw [card_reducedMatricesFinset P0, card_reducedMatricesFinset P1]
  have h0 : ¬ 1 ≤ P0.piParam := by simp [P0]
  have h1 : 1 ≤ P1.piParam := by simp [P1]
  rw [ite_eq_right h0, ite_eq_left h1]
  have hbc0 : P0.blockCount - 1 = tailBlocks.length := by simp [P0, HankelPartition.blockCount_def]
  have hbc1 : P1.blockCount = 1 + tailBlocks.length := rfl
  have hrk0 : P0.rankParam = ρ₁ := by simp [P0, HankelPartition.rankParam_def, htail_sum]
  have hrk1 : P1.rankParam = 1 + ρ₁ := by simp [P1, HankelPartition.rankParam_def, htail_sum]
  have hlen : tailBlocks.length ≤ ρ₁ := by
    have := P0.tailBlocks_length_le_rhoParam
    rw [HankelPartition.rhoParam_def] at this; dsimp [P0] at this; omega
  rw [hbc0, hbc1, hrk0, hrk1]
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hexp : 1 + ρ₁ - (1 + tailBlocks.length) = ρ₁ - tailBlocks.length := by omega
  rw [hexp, pow_add _ 1 tailBlocks.length, pow_one]
  calc
    (Fintype.card F - 1) ^ tailBlocks.length * Fintype.card F ^ (ρ₁ - tailBlocks.length) +
        (Fintype.card F - 1) * (Fintype.card F - 1) ^ tailBlocks.length *
          Fintype.card F ^ (ρ₁ - tailBlocks.length)
        = (1 + (Fintype.card F - 1)) * (Fintype.card F - 1) ^ tailBlocks.length *
            Fintype.card F ^ (ρ₁ - tailBlocks.length) := by ring
    _ = Fintype.card F * (Fintype.card F - 1) ^ tailBlocks.length *
          Fintype.card F ^ (ρ₁ - tailBlocks.length) := by
        rw [Nat.add_sub_cancel' hq]
    _ = (Fintype.card F - 1) ^ tailBlocks.length *
          Fintype.card F ^ (ρ₁ - tailBlocks.length + 1) := by
        rw [pow_succ]; ring

/-- Finite set `S_Hank(M)` of all `n × n` Hankel matrices reducing to `M`. -/
noncomputable def hankelFiberFinset [Fintype F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    Finset (Matrix (Fin n) (Fin n) F) :=
  let _ := Classical.decPred fun H : Matrix (Fin n) (Fin n) F ↦ H.IsHankelMatrix ∧ hankelRed H = M
  Finset.univ.filter fun H ↦ H.IsHankelMatrix ∧ hankelRed H = M

@[simp]
theorem mem_hankelFiberFinset [Fintype F] {n : ℕ} {M H : Matrix (Fin n) (Fin n) F} :
    H ∈ hankelFiberFinset (F := F) M ↔ H.IsHankelMatrix ∧ hankelRed H = M := by
  classical
  simp [hankelFiberFinset]

/-- Finite set `S_Hank(P)` of all `n × n` Hankel matrices with `(ρ, π)`-partition `P`. -/
noncomputable def hankelPartitionFinset [Fintype F] {n : ℕ} (P : HankelPartition n) :
    Finset (Matrix (Fin n) (Fin n) F) :=
  let _ := Classical.decPred fun H : Matrix (Fin n) (Fin n) F ↦
    H.IsHankelMatrix ∧ HasHankelPartition (hankelRed H) P
  Finset.univ.filter fun H ↦ H.IsHankelMatrix ∧ HasHankelPartition (hankelRed H) P

@[simp]
theorem mem_hankelPartitionFinset [Fintype F] {n : ℕ} {P : HankelPartition n}
    {H : Matrix (Fin n) (Fin n) F} :
    H ∈ hankelPartitionFinset (F := F) P ↔
      H.IsHankelMatrix ∧ HasHankelPartition (hankelRed H) P := by
  classical
  simp [hankelPartitionFinset]

/-- Helper sequence for `buildHankelExtension`: reconstructs `α` from `A` (`0 ≤ k < 2ρ₁ - 1`),
`ω` (`k = 2ρ₁ - 1`), and the Stage-1 convolution residual `γ` (`k ≥ 2ρ₁`). -/
private noncomputable def buildHankelSeq {n ρ₁ : ℕ} (hρ1 : 1 ≤ ρ₁)
    (A : Matrix (Fin ρ₁) (Fin ρ₁) F) (ω : F)
    (H₁ : Matrix (Fin (n - ρ₁)) (Fin (n - ρ₁)) F) : ℕ → F
  | k =>
    if hk1 : k < 2 * ρ₁ - 1 then hankelSeq A k
    else if hk2 : k = 2 * ρ₁ - 1 then ω
    else
      let x : Fin ρ₁ → F :=
        A⁻¹ *ᵥ fun j : Fin ρ₁ ↦ if _ : j.1 + 1 < ρ₁ then hankelSeq A (ρ₁ + j.1) else ω
      let c : Fin (ρ₁ + 1) → F := fun u ↦ if hu : u.1 < ρ₁ then -x ⟨u.1, hu⟩ else 1
      let w := k - 2 * ρ₁
      hankelSeq H₁ w - ∑ u : Fin (ρ₁ + 1), ∑ v : Fin (ρ₁ + 1),
        if h : u.1 = ρ₁ ∧ v.1 = ρ₁ then 0
        else
          have hu_le : u.1 ≤ ρ₁ := Nat.lt_succ_iff.mp u.2
          have hv_le : v.1 ≤ ρ₁ := Nat.lt_succ_iff.mp v.2
          have hlt : w + u.1 + v.1 < k := by
            have hk_ge : 2 * ρ₁ ≤ k := by omega
            by_cases hu : u.1 = ρ₁
            · have hv : v.1 < ρ₁ := by
                rcases not_and_or.mp h with h1 | h2
                · exact absurd hu h1
                · exact lt_of_le_of_ne hv_le h2
              omega
            · have hu' : u.1 < ρ₁ := lt_of_le_of_ne hu_le hu
              omega
          c u * c v * buildHankelSeq hρ1 A ω H₁ (w + u.1 + v.1)

private theorem buildHankelSeq_def {n ρ₁ : ℕ} (hρ1 : 1 ≤ ρ₁)
    (A : Matrix (Fin ρ₁) (Fin ρ₁) F) (ω : F)
    (H₁ : Matrix (Fin (n - ρ₁)) (Fin (n - ρ₁)) F) (k : ℕ) :
    buildHankelSeq hρ1 A ω H₁ k =
      if k < 2 * ρ₁ - 1 then hankelSeq A k
      else if k = 2 * ρ₁ - 1 then ω
      else
        let x : Fin ρ₁ → F :=
          A⁻¹ *ᵥ fun j : Fin ρ₁ ↦ if _ : j.1 + 1 < ρ₁ then hankelSeq A (ρ₁ + j.1) else ω
        let c : Fin (ρ₁ + 1) → F := fun u ↦ if hu : u.1 < ρ₁ then -x ⟨u.1, hu⟩ else 1
        let w := k - 2 * ρ₁
        hankelSeq H₁ w - ∑ u : Fin (ρ₁ + 1), ∑ v : Fin (ρ₁ + 1),
          if u.1 = ρ₁ ∧ v.1 = ρ₁ then 0
          else c u * c v * buildHankelSeq hρ1 A ω H₁ (w + u.1 + v.1) := by
  conv_lhs => rw [buildHankelSeq]
  rfl

private noncomputable def buildHankelExtension {n ρ₁ : ℕ} (hρ1 : 1 ≤ ρ₁)
    (A : Matrix (Fin ρ₁) (Fin ρ₁) F) (ω : F)
    (H₁ : Matrix (Fin (n - ρ₁)) (Fin (n - ρ₁)) F) : Matrix (Fin n) (Fin n) F :=
  Matrix.hankelOfSeq n n (buildHankelSeq hρ1 A ω H₁)

private theorem buildHankelExtension_isHankel {n ρ₁ : ℕ} (hρ1 : 1 ≤ ρ₁)
    (A : Matrix (Fin ρ₁) (Fin ρ₁) F) (ω : F)
    (H₁ : Matrix (Fin (n - ρ₁)) (Fin (n - ρ₁)) F) :
    (buildHankelExtension hρ1 A ω H₁).IsHankelMatrix :=
  Matrix.isHankelMatrix_hankelOfSeq n n _

/-- Helper: `buildHankelExtension` achieves `hankelRed H = diag(hankelRed A, H₁)` and recovers
`(A, ω)` uniquely. -/
private theorem buildHankelExtension_spec {n ρ₁ : ℕ} (hρ1 : 1 ≤ ρ₁) (hρn : ρ₁ < n)
    {A : Matrix (Fin ρ₁) (Fin ρ₁) F} (hA : A.IsHankelMatrix) (hA_unit : IsUnit A) (ω : F)
    {H₁ : Matrix (Fin (n - ρ₁)) (Fin (n - ρ₁)) F} (hH₁ : H₁.IsHankelMatrix)
    (hH₁_rho : strictHankelRho H₁ = 0) :
    let H := buildHankelExtension hρ1 A ω H₁
    strictHankelRho H = ρ₁ ∧
      H.leadingPrincipalSubmatrix hρn.le = A ∧
      hankelSeq H (2 * ρ₁ - 1) = ω ∧
      hankelRed H = finBlockDiag2 (Nat.add_sub_of_le hρn.le) (hankelRed A) H₁ := by
  classical
  set H := buildHankelExtension hρ1 A ω H₁
  let α_A := hankelSeq A
  let x : Fin ρ₁ → F :=
    A⁻¹ *ᵥ fun j : Fin ρ₁ ↦ if h : j.1 + 1 < ρ₁ then α_A (ρ₁ + j.1) else ω
  let c : Fin (ρ₁ + 1) → F := fun u ↦ if hu : u.1 < ρ₁ then -x ⟨u.1, hu⟩ else 1
  let γ := hankelSeq H₁
  let extSeq := buildHankelSeq hρ1 A ω H₁
  have hext_eq : H = Matrix.hankelOfSeq n n extSeq := rfl
  have hext_lt : ∀ k < 2 * ρ₁ - 1, extSeq k = α_A k := fun k hk ↦ by
    dsimp [extSeq]; rw [buildHankelSeq_def, ite_eq_left hk]
  have hext_eq_mid : extSeq (2 * ρ₁ - 1) = ω := by
    dsimp [extSeq]; rw [buildHankelSeq_def, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  have hext_ge : ∀ w : ℕ,
      extSeq (2 * ρ₁ + w) =
        γ w - ∑ u : Fin (ρ₁ + 1), ∑ v : Fin (ρ₁ + 1),
          if u.1 = ρ₁ ∧ v.1 = ρ₁ then 0 else c u * c v * extSeq (w + u.1 + v.1) := by
    intro w
    conv_lhs => dsimp [extSeq]; rw [buildHankelSeq_def]
    have h1 : ¬ (2 * ρ₁ + w < 2 * ρ₁ - 1) := by omega
    have h2 : ¬ (2 * ρ₁ + w = 2 * ρ₁ - 1) := by omega
    rw [ite_eq_right h1, ite_eq_right h2]
    have hsub : 2 * ρ₁ + w - 2 * ρ₁ = w := by omega
    simp [hsub, c, x, α_A, γ, extSeq]
  have hA_eq := isHankelMatrix_eq_hankelOfSeq_hankelSeq hA
  have hH_lead : H.leadingPrincipalSubmatrix hρn.le = A := by
    ext i j
    have hij : i.1 + j.1 < 2 * ρ₁ - 1 := by omega
    rw [Matrix.leadingPrincipalSubmatrix_apply, hext_eq, Matrix.hankelOfSeq_apply]
    change extSeq (i.1 + j.1) = A i j
    rw [hext_lt _ hij]
    have := congrFun (congrFun hA_eq i) j
    simpa [Matrix.hankelOfSeq_apply] using this.symm
  have hH_mid : hankelSeq H (2 * ρ₁ - 1) = ω := by
    have hn_pos : 0 < n := by omega
    have hlt2n : 2 * ρ₁ - 1 < n + n - 1 := by omega
    simp only [hankelSeq_def, hn_pos, hlt2n, ↓reduceDIte]
    by_cases hlt : 2 * ρ₁ - 1 < n
    · rw [dite_eq_left hlt, hext_eq, Matrix.hankelOfSeq_apply, zero_add, hext_eq_mid]
    · rw [dite_eq_right hlt, hext_eq, Matrix.hankelOfSeq_apply]
      have hidx : (2 * ρ₁ - 1 - (n - 1)) + (n - 1) = 2 * ρ₁ - 1 := by omega
      rw [hidx, hext_eq_mid]
  have hH_seq_all : ∀ k < 2 * n - 1, hankelSeq H k = extSeq k := by
    intro k hk
    have hn_pos : 0 < n := by omega
    simp only [hankelSeq_def, hn_pos, ↓reduceDIte]
    rw [dite_eq_left (by omega : k < n + n - 1)]
    by_cases hlt : k < n
    · rw [dite_eq_left hlt, hext_eq, Matrix.hankelOfSeq_apply, zero_add]
    · rw [dite_eq_right hlt, hext_eq, Matrix.hankelOfSeq_apply]
      have hidx : (k - (n - 1)) + (n - 1) = k := by omega
      rw [hidx]
  have hH₁_eq : H₁ = Matrix.hankelOfSeq (n - ρ₁) (n - ρ₁) γ :=
    isHankelMatrix_eq_hankelOfSeq_hankelSeq hH₁
  have hγ_init : ∀ w < n - ρ₁ - 1, γ w = 0 := by
    intro w hw
    have hn1 : 0 < n - ρ₁ := by omega
    by_cases hpi0 : strictHankelPi H₁ = 0
    · have hH₁0 : H₁ = 0 := (strictHankelPi_eq_zero_iff_of_strictHankelRho_eq_zero hH₁_rho).mp hpi0
      simp only [γ, hankelSeq_def, hn1, show w < (n - ρ₁) + (n - ρ₁) - 1 by omega, ↓reduceDIte]
      split_ifs <;> simp [hH₁0]
    · have hstruct := structure_of_strictHankelRho_eq_zero hn1 hH₁ hH₁_rho (by omega)
      have hlt_pi : w < 2 * (n - ρ₁) - 1 - strictHankelPi H₁ := by
        have := (strictHankelPi_le H₁); omega
      have hzero_diags := hstruct.1
      by_cases hlt : w < n - ρ₁
      · have h0 := hzero_diags ⟨0, hn1⟩ ⟨w, hlt⟩ (by simpa using hlt_pi)
        have he := congrFun (congrFun hH₁_eq ⟨0, hn1⟩) ⟨w, hlt⟩
        rw [Matrix.hankelOfSeq_apply, zero_add] at he
        exact he.symm.trans h0
      · have h0 := hzero_diags ⟨w - (n - ρ₁ - 1), by omega⟩ ⟨n - ρ₁ - 1, by omega⟩
          (by simp; omega)
        have he := congrFun (congrFun hH₁_eq ⟨w - (n - ρ₁ - 1), by omega⟩)
          ⟨n - ρ₁ - 1, by omega⟩
        have hidx : w - (n - ρ₁ - 1) + (n - ρ₁ - 1) = w := by omega
        rw [Matrix.hankelOfSeq_apply, hidx] at he
        exact he.symm.trans h0
  let β : ℕ → F := fun s ↦ ∑ u : Fin (ρ₁ + 1), c u * extSeq (s + u.1)
  have hβ_init : ∀ j < ρ₁, β j = 0 := by
    intro j hj
    have hmulVec :
        A *ᵥ x = fun i : Fin ρ₁ ↦ if h : i.1 + 1 < ρ₁ then α_A (ρ₁ + i.1) else ω := by
      have _ : Invertible A :=
        Matrix.invertibleOfIsUnitDet _ ((Matrix.isUnit_iff_isUnit_det _).mp hA_unit)
      change A *ᵥ (A⁻¹ *ᵥ _) = _
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA_unit),
        Matrix.one_mulVec]
    have hj_eq := congrFun hmulVec ⟨j, hj⟩
    change (∑ u : Fin ρ₁, A ⟨j, hj⟩ u * x u) = _ at hj_eq
    have hsum_split : β j = (∑ u : Fin ρ₁, -x u * extSeq (j + u.1)) + extSeq (j + ρ₁) := by
      simp only [β, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      congr 1
      · refine Finset.sum_congr rfl fun u _ ↦ ?_; simp [c, u.2]
      · simp [c]
    rw [hsum_split]
    have hdot : ∑ u : Fin ρ₁, x u * extSeq (j + u.1) = extSeq (j + ρ₁) := by
      have h1 : ∀ u : Fin ρ₁, extSeq (j + u.1) = A ⟨j, hj⟩ u := fun u ↦ by
        rw [hext_lt _ (by omega)]
        have := congrFun (congrFun hA_eq ⟨j, hj⟩) u
        simpa [Matrix.hankelOfSeq_apply] using this.symm
      have h2 : (∑ u : Fin ρ₁, x u * extSeq (j + u.1)) = ∑ u : Fin ρ₁, A ⟨j, hj⟩ u * x u := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [h1 u, mul_comm]
      rw [h2, hj_eq]
      dsimp only
      split_ifs with hlt
      · have hlt' : ρ₁ + j < 2 * ρ₁ - 1 := by omega
        rw [Nat.add_comm j ρ₁, hext_lt _ hlt']
      · have hjeq : j + ρ₁ = 2 * ρ₁ - 1 := by omega
        rw [hjeq, hext_eq_mid]
    calc
      (∑ u : Fin ρ₁, -x u * extSeq (j + u.1)) + extSeq (j + ρ₁)
          = -(∑ u : Fin ρ₁, x u * extSeq (j + u.1)) + extSeq (j + ρ₁) := by
        simp [neg_mul, Finset.sum_neg_distrib]
      _ = -extSeq (j + ρ₁) + extSeq (j + ρ₁) := by rw [hdot]
      _ = 0 := neg_add_cancel _
  have hconv_γ : ∀ w : ℕ,
      ∑ u : Fin (ρ₁ + 1), ∑ v : Fin (ρ₁ + 1), c u * c v * extSeq (w + u.1 + v.1) = γ w := by
    intro w
    have hsingle : ∑ u : Fin (ρ₁ + 1), ∑ v : Fin (ρ₁ + 1),
        (if u.1 = ρ₁ ∧ v.1 = ρ₁ then extSeq (2 * ρ₁ + w) else 0) = extSeq (2 * ρ₁ + w) := by
      rw [Finset.sum_eq_single (Fin.last ρ₁)]
      · rw [Finset.sum_eq_single (Fin.last ρ₁)]
        · simp
        · intro v _ hv; simp [Fin.ext_iff] at hv; simp [hv]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · intro u _ hu
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        have hu' : u.1 ≠ ρ₁ := fun h ↦ hu (Fin.ext h)
        simp [hu']
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hsplit : (∑ u : Fin (ρ₁ + 1), ∑ v : Fin (ρ₁ + 1), c u * c v * extSeq (w + u.1 + v.1)) =
        (∑ u : Fin (ρ₁ + 1), ∑ v : Fin (ρ₁ + 1),
          if u.1 = ρ₁ ∧ v.1 = ρ₁ then 0 else c u * c v * extSeq (w + u.1 + v.1)) +
        extSeq (2 * ρ₁ + w) := by
      rw [← hsingle, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases h : u.1 = ρ₁ ∧ v.1 = ρ₁
      · have hu : u.1 = ρ₁ := h.1
        have hv : v.1 = ρ₁ := h.2
        have hc1 : c u = 1 := by simp [c, hu]
        have hc2 : c v = 1 := by simp [c, hv]
        simp only [h, and_self, ↓reduceIte, zero_add, hc1, hc2, one_mul]
        congr 1; omega
      · simp [h]
    rw [hsplit, hext_ge w]
    ring
  have hconv_β : ∀ w : ℕ, ∑ v : Fin (ρ₁ + 1), c v * β (w + v.1) = γ w := by
    intro w
    rw [← hconv_γ w]
    simp only [β, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    ring_nf
  have hβ_van : ∀ s < n - 1, β s = 0 := by
    intro s hs
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      rcases lt_or_ge s ρ₁ with hs_lt | hs_ge
      · exact hβ_init s hs_lt
      · let w := s - ρ₁
        have hw : w < n - ρ₁ - 1 := by omega
        have hsum_eq := hconv_β w
        rw [hγ_init w hw] at hsum_eq
        rw [Fin.sum_univ_castSucc, Fin.val_last] at hsum_eq
        have hprev : ∑ v : Fin ρ₁, c v.castSucc * β (w + (v.castSucc).1) = 0 := by
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          have hidx : w + (v.castSucc).1 < s := by simp; omega
          rw [ih _ hidx (lt_trans hidx hs), mul_zero]
        rw [hprev, zero_add] at hsum_eq
        have hc_last : c (Fin.last ρ₁) = 1 := by simp [c]
        have hidx : w + ρ₁ = s := by omega
        rwa [hc_last, one_mul, hidx] at hsum_eq
  let E₁ : Matrix (Fin n) (Fin n) F := Matrix.of fun (i k : Fin n) ↦
    if i = k then 1
    else if _ : ρ₁ ≤ i.1 ∧ i.1 - ρ₁ ≤ k.1 ∧ k.1 < i.1 then -x ⟨k.1 - (i.1 - ρ₁), by omega⟩
    else 0
  have hE₁_lut : E₁ᵀ.IsUpperUnitriangular := by
    rw [isUpperUnitriangular_transpose_iff]
    refine ⟨fun i ↦ by simp [E₁], fun i k hik ↦ ?_⟩
    simp only [E₁, Matrix.of_apply]
    split_ifs with heq hband
    · exact absurd heq hik.ne
    · exfalso; have : i.1 < k.1 := hik; omega
    · rfl
  have hE₁_top : ∀ (i : Fin n), i.1 < ρ₁ → ∀ (k : Fin n), E₁ i k = if i = k then 1 else 0 := by
    intro i hi k; simp only [E₁, Matrix.of_apply]; split_ifs <;> first | rfl | omega
  have hE₁_bot : ∀ (r : Fin (n - ρ₁)) (k : Fin n),
      E₁ ⟨ρ₁ + r.1, by omega⟩ k =
        if _ : r.1 ≤ k.1 ∧ k.1 ≤ ρ₁ + r.1 then
          if hlt : k.1 - r.1 < ρ₁ then -x ⟨k.1 - r.1, hlt⟩ else 1
        else 0 := by
    intro r k
    simp only [E₁, Matrix.of_apply]
    by_cases h1 : (⟨ρ₁ + r.1, by omega⟩ : Fin n) = k
    · have hk : k.1 = ρ₁ + r.1 := (congrArg Fin.val h1).symm
      have hr : r.1 ≤ k.1 ∧ k.1 ≤ ρ₁ + r.1 := by omega
      have hlt : ¬ k.1 - r.1 < ρ₁ := by omega
      rw [ite_eq_left h1, dite_eq_left hr, dite_eq_right hlt]
    · have hk : k.1 ≠ ρ₁ + r.1 := fun heq ↦ h1 (Fin.ext heq.symm)
      rw [ite_eq_right h1]
      by_cases h2 : ρ₁ ≤ (⟨ρ₁ + r.1, by omega⟩ : Fin n).1 ∧
          (⟨ρ₁ + r.1, by omega⟩ : Fin n).1 - ρ₁ ≤ k.1 ∧ k.1 < (⟨ρ₁ + r.1, by omega⟩ : Fin n).1
      · have hr : r.1 ≤ k.1 ∧ k.1 ≤ ρ₁ + r.1 := by simp at h2; omega
        have hlt : k.1 - r.1 < ρ₁ := by simp at h2; omega
        rw [dite_eq_left h2, dite_eq_left hr, dite_eq_left hlt]
        congr 2; ext; simp
      · have hr : ¬ (r.1 ≤ k.1 ∧ k.1 ≤ ρ₁ + r.1) := by simp at h2; omega
        rw [dite_eq_right h2, dite_eq_right hr]
  have hE₁_H_bot : ∀ (r : Fin (n - ρ₁)) (j : Fin n),
      (E₁ * H) ⟨ρ₁ + r.1, by omega⟩ j = β (r.1 + j.1) := by
    intro r j
    rw [Matrix.mul_apply]
    let f : Fin (ρ₁ + 1) → Fin n := fun u ↦ ⟨r.1 + u.1, by omega⟩
    have hf_inj : Function.Injective f := fun u₁ u₂ h ↦ by
      ext; have := congrArg Fin.val h; dsimp [f] at this; omega
    have hout : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        k ∉ Finset.univ.image f → E₁ ⟨ρ₁ + r.1, by omega⟩ k * H k j = 0 := by
      intro k _ hk; rw [hE₁_bot]
      have hnot : ¬ (r.1 ≤ k.1 ∧ k.1 ≤ ρ₁ + r.1) := by
        intro ⟨h1, h2⟩
        exact hk (Finset.mem_image.mpr ⟨⟨k.1 - r.1, by omega⟩, Finset.mem_univ _,
          by ext; dsimp [f]; omega⟩)
      simp [hnot]
    rw [← Finset.sum_subset (Finset.subset_univ _) hout,
      Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hE_u : E₁ ⟨ρ₁ + r.1, by omega⟩ (f u) = c u := by
      rw [hE₁_bot]
      have h1 : r.1 ≤ (f u).1 := by dsimp [f]; omega
      have h2 : (f u).1 ≤ ρ₁ + r.1 := by dsimp [f]; omega
      simp only [h1, h2, and_self, ↓reduceDIte]
      by_cases hu : u.1 < ρ₁
      · have hu' : (f u).1 - r.1 < ρ₁ := by dsimp [f]; omega
        simp only [hu', c, hu, ↓reduceDIte]; congr 2; ext; dsimp [f]; omega
      · have hu' : ¬ (f u).1 - r.1 < ρ₁ := by dsimp [f]; omega
        simp [c, hu, hu']
    rw [hE_u, hext_eq, Matrix.hankelOfSeq_apply]; simp only [f]; ring_nf
  have hcong : E₁ * H * E₁ᵀ = finBlockDiag2 (Nat.add_sub_of_le hρn.le) A H₁ := by
    have hR₁_symm : (E₁ * H * E₁ᵀ).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        (show Hᵀ = H from (Matrix.isSymm_hankelOfSeq n extSeq).eq), Matrix.mul_assoc]
    have hR₁_tl : (E₁ * H * E₁ᵀ).leadingPrincipalSubmatrix hρn.le = A := by
      rw [leadingPrincipalSubmatrix_mul_mul_transpose hρn.le hE₁_lut, hH_lead]
      have hE_lead : E₁.leadingPrincipalSubmatrix hρn.le = 1 := by
        ext i j; rw [Matrix.leadingPrincipalSubmatrix_apply, hE₁_top _ i.2]
        simp [Matrix.one_apply, Fin.ext_iff]
      rw [hE_lead, Matrix.transpose_one, one_mul, mul_one]
    have hR₁_bl : ∀ (r : Fin (n - ρ₁)) (j : Fin ρ₁),
        (E₁ * H * E₁ᵀ) ⟨ρ₁ + r.1, by omega⟩ ⟨j.1, by omega⟩ = 0 := by
      intro r j
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j.1, by omega⟩]
      · simp only [Matrix.transpose_apply, hE₁_top ⟨j.1, by omega⟩ j.2 ⟨j.1, by omega⟩,
          ↓reduceIte, mul_one, hE₁_H_bot]
        exact hβ_van (r.1 + j.1) (by omega)
      · intro k _ hkj
        have hne : (⟨j.1, by omega⟩ : Fin n) ≠ k :=
          fun h ↦ hkj (by ext; exact (congrArg Fin.val h).symm)
        simp [Matrix.transpose_apply, hE₁_top ⟨j.1, by omega⟩ j.2 k, hne]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hR₁_tr : ∀ (i : Fin ρ₁) (s : Fin (n - ρ₁)),
        (E₁ * H * E₁ᵀ) ⟨i.1, by omega⟩ ⟨ρ₁ + s.1, by omega⟩ = 0 := by
      intro i s
      have h := congrFun (congrFun hR₁_symm ⟨ρ₁ + s.1, by omega⟩) ⟨i.1, by omega⟩
      rw [Matrix.transpose_apply] at h
      exact h.trans (hR₁_bl s i)
    have hR₁_br : ∀ r s : Fin (n - ρ₁),
        (E₁ * H * E₁ᵀ) ⟨ρ₁ + r.1, by omega⟩ ⟨ρ₁ + s.1, by omega⟩ = H₁ r s := by
      intro r s
      rw [Matrix.mul_apply]
      let g : Fin (ρ₁ + 1) → Fin n := fun v ↦ ⟨s.1 + v.1, by omega⟩
      have hg_inj : Function.Injective g := fun v₁ v₂ h ↦ by
        ext; have := congrArg Fin.val h; dsimp [g] at this; omega
      have hout : ∀ k ∈ (Finset.univ : Finset (Fin n)),
          k ∉ Finset.univ.image g →
          (E₁ * H) ⟨ρ₁ + r.1, by omega⟩ k * E₁ᵀ k ⟨ρ₁ + s.1, by omega⟩ = 0 := by
        intro k _ hk; rw [Matrix.transpose_apply, hE₁_bot]
        have hnot : ¬ (s.1 ≤ k.1 ∧ k.1 ≤ ρ₁ + s.1) := by
          intro ⟨h1, h2⟩
          exact hk (Finset.mem_image.mpr ⟨⟨k.1 - s.1, by omega⟩, Finset.mem_univ _,
            by ext; dsimp [g]; omega⟩)
        simp [hnot]
      rw [← Finset.sum_subset (Finset.subset_univ _) hout,
        Finset.sum_image (fun _ _ _ _ h ↦ hg_inj h)]
      have hsum_v : ∑ v : Fin (ρ₁ + 1),
          (E₁ * H) ⟨ρ₁ + r.1, by omega⟩ (g v) * E₁ᵀ (g v) ⟨ρ₁ + s.1, by omega⟩ =
          ∑ v : Fin (ρ₁ + 1), β (r.1 + (s.1 + v.1)) * c v := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [hE₁_H_bot r (g v), Matrix.transpose_apply, hE₁_bot]
        have h1 : s.1 ≤ (g v).1 := by dsimp [g]; omega
        have h2 : (g v).1 ≤ ρ₁ + s.1 := by dsimp [g]; omega
        simp only [h1, h2, and_self, ↓reduceDIte]
        by_cases hv : v.1 < ρ₁
        · have hv' : (g v).1 - s.1 < ρ₁ := by dsimp [g]; omega
          simp only [hv', c, hv, ↓reduceDIte]; congr 3; ext; dsimp [g]; omega
        · have hv' : ¬ (g v).1 - s.1 < ρ₁ := by dsimp [g]; omega
          simp only [hv', c, hv, ↓reduceDIte, mul_one]
          rfl
      rw [hsum_v]
      simp_rw [β, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hsum_uv : ∑ u : Fin (ρ₁ + 1), ∑ v : Fin (ρ₁ + 1),
          c u * extSeq (r.1 + (s.1 + v.1) + u.1) * c v =
          ∑ u : Fin (ρ₁ + 1), ∑ v : Fin (ρ₁ + 1),
            c u * c v * extSeq (r.1 + s.1 + u.1 + v.1) := by
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        ring_nf
      rw [hsum_uv, hconv_γ (r.1 + s.1), hH₁_eq, Matrix.hankelOfSeq_apply]
    ext i j
    rw [finBlockDiag2_apply]
    by_cases hi : i.1 < ρ₁ <;> by_cases hj : j.1 < ρ₁
    · rw [dite_eq_left hi, dite_eq_left hj]
      have := congrFun (congrFun hR₁_tl ⟨i.1, hi⟩) ⟨j.1, hj⟩
      simpa [Matrix.leadingPrincipalSubmatrix_apply] using this
    · rw [dite_eq_left hi, dite_eq_right hj]
      have h := hR₁_tr ⟨i.1, hi⟩ ⟨j.1 - ρ₁, by omega⟩
      have ei : (⟨i.1, by omega⟩ : Fin n) = i := Fin.ext rfl
      have ej : (⟨ρ₁ + (j.1 - ρ₁), by omega⟩ : Fin n) = j := Fin.ext (by simp; omega)
      rwa [ei, ej] at h
    · rw [dite_eq_right hi, dite_eq_left hj]
      have h := hR₁_bl ⟨i.1 - ρ₁, by omega⟩ ⟨j.1, hj⟩
      have ei : (⟨ρ₁ + (i.1 - ρ₁), by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
      have ej : (⟨j.1, by omega⟩ : Fin n) = j := Fin.ext rfl
      rwa [ei, ej] at h
    · rw [dite_eq_right hi, dite_eq_right hj]
      have h := hR₁_br ⟨i.1 - ρ₁, by omega⟩ ⟨j.1 - ρ₁, by omega⟩
      have ei : (⟨ρ₁ + (i.1 - ρ₁), by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
      have ej : (⟨ρ₁ + (j.1 - ρ₁), by omega⟩ : Fin n) = j := Fin.ext (by simp; omega)
      rwa [ei, ej] at h
  have hH_rho : strictHankelRho H = ρ₁ := by
    rw [strictHankelRho_eq_iff hρ1 hρn]
    refine ⟨hH_lead ▸ hA_unit, fun k hkn hgt ↦ ?_⟩
    rw [← isUnit_leadingPrincipalSubmatrix_mul_mul_transpose hkn.le hE₁_lut H, hcong,
      leadingPrincipalSubmatrix_finBlockDiag2_of_ge (Nat.add_sub_of_le hρn.le) hgt.le hkn.le,
      Matrix.isUnit_iff_isUnit_det, det_finBlockDiag2, IsUnit.mul_iff]
    rintro ⟨_, hsub⟩
    exact strictHankelRho_eq_zero_iff.mp hH₁_rho (k - ρ₁) (by omega) (by omega)
      ((Matrix.isUnit_iff_isUnit_det _).mpr hsub)
  have hH_E₁ : hankelElim1 H = E₁ := by
    rw [hankelElim1_def, dite_eq_right (fun h ↦ by omega)]
    ext i k
    rw [Matrix.of_apply]
    simp only [E₁, Matrix.of_apply]
    by_cases hik : i = k
    · simp [hik]
    · simp only [hik, ↓reduceIte]
      by_cases hb1 : strictHankelRho H ≤ i.1 ∧ i.1 - strictHankelRho H ≤ k.1 ∧ k.1 < i.1
      · have hb2 : ρ₁ ≤ i.1 ∧ i.1 - ρ₁ ≤ k.1 ∧ k.1 < i.1 := hH_rho ▸ hb1
        rw [dite_eq_left hb1, dite_eq_left hb2]
        congr 1
        have hvec_eq : ∀ u : Fin ρ₁, hankelElimVec H (Fin.cast hH_rho.symm u) = x u := by
          have hlhs : (fun v : Fin ρ₁ ↦ hankelElimVec H (Fin.cast hH_rho.symm v)) =
              (H.leadingPrincipalSubmatrix hρn.le)⁻¹ *ᵥ
                fun j : Fin ρ₁ ↦ hankelSeq H (ρ₁ + j.1) := by
            have aux : ∀ (M : Matrix (Fin n) (Fin n) F) (hM : strictHankelRho M = ρ₁),
                (fun v : Fin ρ₁ ↦ hankelElimVec M (Fin.cast hM.symm v)) =
                (M.leadingPrincipalSubmatrix hρn.le)⁻¹ *ᵥ
                  fun j : Fin ρ₁ ↦ hankelSeq M (ρ₁ + j.1) := by
              intro M hM; subst hM; rfl
            exact aux H hH_rho
          have hseq_match : (fun j : Fin ρ₁ ↦ hankelSeq H (ρ₁ + j.1)) =
              fun j : Fin ρ₁ ↦ if h : j.1 + 1 < ρ₁ then α_A (ρ₁ + j.1) else ω := by
            ext j
            rw [hH_seq_all _ (by omega)]
            split_ifs with hj
            · exact hext_lt _ (by omega)
            · have hjeq : ρ₁ + j.1 = 2 * ρ₁ - 1 := by omega
              rw [hjeq, hext_eq_mid]
          have hfun : (fun v : Fin ρ₁ ↦ hankelElimVec H (Fin.cast hH_rho.symm v)) = x := by
            rw [hlhs, hH_lead, hseq_match]
          exact fun u ↦ congrFun hfun u
        have hcast : (⟨k.1 - (i.1 - strictHankelRho H), by omega⟩ : Fin (strictHankelRho H)) =
            Fin.cast hH_rho.symm ⟨k.1 - (i.1 - ρ₁), by omega⟩ := by
          ext; simp [hH_rho]
        rw [hcast, hvec_eq]
      · have hb2 : ¬ (ρ₁ ≤ i.1 ∧ i.1 - ρ₁ ≤ k.1 ∧ k.1 < i.1) := hH_rho ▸ hb1
        rw [dite_eq_right hb1, dite_eq_right hb2]
  have hRed1_H : hankelRed1 H = finBlockDiag2 (Nat.add_sub_of_le hρn.le) A H₁ := by
    rw [hankelRed1_def, hH_E₁, hcong]
  have hH_red := hankelRed_eq_finBlockDiag2 (Matrix.isHankelMatrix_hankelOfSeq n n extSeq)
    (hH_rho ▸ hρ1)
  have haux : ∀ {r : ℕ} (hr : r ≤ n) (heq : r = ρ₁),
      finBlockDiag2 (Nat.add_sub_of_le hr) (hankelRed (H.leadingPrincipalSubmatrix hr))
        (bottomRightSubmatrix (n - r) (Nat.sub_le _ _) (hankelRed1 H)) =
      finBlockDiag2 (Nat.add_sub_of_le hρn.le) (hankelRed A) H₁ := by
    intro r hr heq; subst heq
    rw [hH_lead, hRed1_H, bottomRightSubmatrix_finBlockDiag2]
  exact ⟨hH_rho, hH_lead, hH_mid, hH_red.trans (haux (strictHankelRho_le H) hH_rho)⟩

/-- **Exact Hankel fiber cardinality**: for every reduced matrix `M` over a finite field `F` of
order `q` with partition `P` having `t = P.blockCount` blocks, `|S_Hank(M)| = q ^ (t - 1)`. -/
theorem card_hankelFiberFinset [Fintype F] :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {M : Matrix (Fin n) (Fin n) F} {P : HankelPartition n},
      HasHankelPartition M P →
      (hankelFiberFinset (F := F) M).card = Fintype.card F ^ (P.blockCount - 1)
  | n, hn, M, P, hM => by
    classical
    by_cases hnil : P.tailBlocks = []
    · have hbc : P.blockCount = 1 := by simp [HankelPartition.blockCount_def, hnil]
      rw [hbc, Nat.sub_self, pow_zero]
      have hrho0 : strictHankelRho M = 0 := by
        have := hM.invariants.1
        rw [HankelPartition.rhoParam_def] at this; rwa [hnil, List.sum_nil] at this
      have hM_hankel : M.IsHankelMatrix := by
        rw [hasHankelPartition_nil_iff hnil] at hM
        obtain ⟨H1', hH1', rfl⟩ := hM
        rcases eq_or_ne P.piParam 0 with hpi0 | hpi_ne
        · rw [finBlockDiag2_zero_piZero _ hpi0]; exact Matrix.isHankelMatrix_zero
        · exact isHankelMatrix_finBlockDiag2_zero_of_isLowerSkewTriangularHankel _
            (hH1'.resolve_left hpi_ne)
      have hsingleton : hankelFiberFinset (F := F) M = {M} := by
        ext H
        rw [mem_hankelFiberFinset, Finset.mem_singleton]
        refine ⟨fun ⟨_, hred⟩ ↦ ?_, fun heq ↦ ?_⟩
        · have hcongr :=
            strictHankelRho_mul_mul_transpose (isUpperUnitriangular_transpose_hankelElim H) H
          rw [← hankelRed_def, hred, hrho0] at hcongr
          rw [← hred, hankelRed_of_strictHankelRho_eq_zero hcongr.symm]
        · subst heq; exact ⟨hM_hankel, hM.hankelRed_eq_self⟩
      rw [hsingleton, Finset.card_singleton]
    · have hM_orig := hM
      rw [hasHankelPartition_cons_iff hnil] at hM
      obtain ⟨Mtop, H1', htop, hH1', hM_eq⟩ := hM
      have hrho_pos : 0 < P.rhoParam := by
        have h1 : 1 ≤ P.tailBlocks.getLast hnil := P.tail_pos _ (List.getLast_mem hnil)
        have hsplit := List.dropLast_append_getLast hnil
        have hsum : P.tailBlocks.sum = P.tailBlocks.dropLast.sum + P.tailBlocks.getLast hnil := by
          conv_lhs => rw [← hsplit, List.sum_append, List.sum_singleton]
        rw [HankelPartition.rhoParam_def]; omega
      have hrho_lt : P.rhoParam < n := P.rhoParam_lt
      have ih := card_hankelFiberFinset hrho_pos htop
      have hbc_rel : (P.peelTail hnil).blockCount + 1 = P.blockCount := P.peelTail_blockCount hnil
      let H₁ := finBlockDiag2 (rfl : P.zeroPad + P.piParam = P.zeroPad + P.piParam)
        (0 : Matrix (Fin P.zeroPad) (Fin P.zeroPad) F) H1'
      have hH₁_h : H₁.IsHankelMatrix := by
        rcases eq_or_ne P.piParam 0 with hpi0 | hpi_ne
        · have h0 := finBlockDiag2_zero_piZero (rfl : P.zeroPad + P.piParam = P.zeroPad + P.piParam)
            hpi0 H1'
          dsimp [H₁]; rw [h0]; exact Matrix.isHankelMatrix_zero
        · exact isHankelMatrix_finBlockDiag2_zero_of_isLowerSkewTriangularHankel _
            (hH1'.resolve_left hpi_ne)
      have hH₁_rho : strictHankelRho H₁ = 0 := by
        rcases eq_or_ne P.piParam 0 with hpi0 | hpi_ne
        · have h0 := finBlockDiag2_zero_piZero (rfl : P.zeroPad + P.piParam = P.zeroPad + P.piParam)
            hpi0 H1'
          dsimp [H₁]; rw [h0, strictHankelRho_zero]
        · exact strictHankelRho_finBlockDiag2_zero_of_isLowerSkewTriangularHankel _
            (hH1'.resolve_left hpi_ne)
      have hMtop_unit : IsUnit Mtop :=
        isUnit_finBlockDiag2_of_hasHankelPartition_zeroPad_zero htop (P.peelTail_zeroPad hnil)
      have hunit_of_red : ∀ (X : Matrix (Fin P.rhoParam) (Fin P.rhoParam) F),
          hankelRed X = Mtop → IsUnit X := by
        intro X hX
        have hU1 : IsUnit (hankelRed X) := hX ▸ hMtop_unit
        rw [hankelRed_def] at hU1
        have hE : IsUnit (hankelElim X) := isUnit_hankelElim X
        have hEt : IsUnit (hankelElim X)ᵀ := by
          rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
          exact hE
        exact hE.mul_left_iff.mp (hEt.mul_right_iff.mp hU1)
      have hinv := hM_orig.invariants
      have hM_rho : strictHankelRho M = P.rhoParam := hinv.1
      have hsum_eq : P.rhoParam + (P.zeroPad + P.piParam) = n := by
        have := P.sum_eq; rw [HankelPartition.rhoParam_def]; omega
      let H₁_sub : Matrix (Fin (n - P.rhoParam)) (Fin (n - P.rhoParam)) F :=
        H₁.reindex (finCongr (by omega)) (finCongr (by omega))
      have hH₁_sub_h : H₁_sub.IsHankelMatrix := by
        have hcast : ∀ {a b : ℕ} (hab : a = b) (X : Matrix (Fin a) (Fin a) F),
            X.IsHankelMatrix → (X.reindex (finCongr hab) (finCongr hab)).IsHankelMatrix := by
          intro a b hab X hX; subst hab; simpa using hX
        exact hcast _ H₁ hH₁_h
      have hH₁_sub_rho : strictHankelRho H₁_sub = 0 := by
        have hcast : ∀ {a b : ℕ} (hab : a = b) (X : Matrix (Fin a) (Fin a) F),
            strictHankelRho X = 0 →
            strictHankelRho (X.reindex (finCongr hab) (finCongr hab)) = 0 := by
          intro a b hab X hX; subst hab; simpa using hX
        exact hcast _ H₁ hH₁_rho
      let g : {A : Matrix (Fin P.rhoParam) (Fin P.rhoParam) F //
            A ∈ hankelFiberFinset (F := F) Mtop} × F →
          {H : Matrix (Fin n) (Fin n) F // H ∈ hankelFiberFinset (F := F) M} :=
        fun ⟨A, ω⟩ ↦
          ⟨buildHankelExtension hrho_pos A.1 ω H₁_sub, by
            have hA_mem := mem_hankelFiberFinset.mp A.2
            have hA_unit : IsUnit A.1 := hunit_of_red A.1 hA_mem.2
            have hspec := buildHankelExtension_spec hrho_pos hrho_lt hA_mem.1 hA_unit ω hH₁_sub_h
              hH₁_sub_rho
            rw [mem_hankelFiberFinset]
            refine ⟨buildHankelExtension_isHankel hrho_pos A.1 ω H₁_sub, ?_⟩
            rw [hspec.2.2.2, hA_mem.2, hM_eq]
            ext i j; rw [finBlockDiag2_apply, finBlockDiag2_apply]
            by_cases hi : i.1 < P.rhoParam <;> by_cases hj : j.1 < P.rhoParam
            · rw [dite_eq_left hi, dite_eq_left hj, dite_eq_left hi, dite_eq_left hj]
            · rw [dite_eq_left hi, dite_eq_right hj, dite_eq_left hi, dite_eq_right hj]
            · rw [dite_eq_right hi, dite_eq_left hj, dite_eq_right hi, dite_eq_left hj]
            · rw [dite_eq_right hi, dite_eq_right hj, dite_eq_right hi, dite_eq_right hj]
              dsimp [H₁_sub, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr]
              congr 1⟩
      have hg_bij : Function.Bijective g := by
        refine ⟨fun ⟨A₁, ω₁⟩ ⟨A₂, ω₂⟩ heq ↦ ?_, fun y ↦ ?_⟩
        · have hy := congrArg Subtype.val heq
          have hA1_mem := mem_hankelFiberFinset.mp A₁.2
          have hA2_mem := mem_hankelFiberFinset.mp A₂.2
          have hA1_unit : IsUnit A₁.1 := hunit_of_red A₁.1 hA1_mem.2
          have hA2_unit : IsUnit A₂.1 := hunit_of_red A₂.1 hA2_mem.2
          have hs1 := buildHankelExtension_spec hrho_pos hrho_lt hA1_mem.1 hA1_unit ω₁ hH₁_sub_h
            hH₁_sub_rho
          have hs2 := buildHankelExtension_spec hrho_pos hrho_lt hA2_mem.1 hA2_unit ω₂ hH₁_sub_h
            hH₁_sub_rho
          have hA_eq : A₁ = A₂ := Subtype.ext <| by
            rw [← hs1.2.1, ← hs2.2.1]
            exact congrArg (fun X ↦ X.leadingPrincipalSubmatrix hrho_lt.le) hy
          have hω_eq : ω₁ = ω₂ := by
            rw [← hs1.2.2.1, ← hs2.2.2.1]
            exact congrArg (fun X ↦ hankelSeq X (2 * P.rhoParam - 1)) hy
          exact Prod.ext hA_eq hω_eq
        · have hy_mem := mem_hankelFiberFinset.mp y.2
          have hH_rho : strictHankelRho y.1 = P.rhoParam := by
            have hcongr :=
              strictHankelRho_mul_mul_transpose (isUpperUnitriangular_transpose_hankelElim y.1)
              y.1
            rw [← hankelRed_def, hy_mem.2, hM_rho] at hcongr
            exact hcongr.symm
          let A := y.1.leadingPrincipalSubmatrix hrho_lt.le
          have hA_h : A.IsHankelMatrix :=
            isHankelMatrix_leadingPrincipalSubmatrix hrho_lt.le hy_mem.1
          have hA_red : hankelRed A = Mtop := by
            have hcompat := hankelRed_leadingPrincipalSubmatrix hrho_lt.le hy_mem.1
            dsimp [A]; rw [hcompat, hy_mem.2, hM_eq]
            ext i j; simp [Matrix.leadingPrincipalSubmatrix_apply, finBlockDiag2_apply, i.2, j.2]
          let ω := hankelSeq y.1 (2 * P.rhoParam - 1)
          have hA_unit : IsUnit A := hunit_of_red A hA_red
          have hspec :=
            buildHankelExtension_spec hrho_pos hrho_lt hA_h hA_unit ω hH₁_sub_h hH₁_sub_rho
          refine ⟨(⟨A, mem_hankelFiberFinset.mpr ⟨hA_h, hA_red⟩⟩, ω), Subtype.ext ?_⟩
          let H_cand := buildHankelExtension hrho_pos A ω H₁_sub
          have hcand_h : H_cand.IsHankelMatrix :=
            buildHankelExtension_isHankel hrho_pos A ω H₁_sub
          have hy_r1 := hankelRed1_structure hy_mem.1 (hH_rho ▸ hrho_pos)
          have hcand_r1 := hankelRed1_structure hcand_h (hspec.1 ▸ hrho_pos)
          have hH_cand_rho : strictHankelRho H_cand = P.rhoParam := hspec.1
          have hH₁_match_entry : ∀ r s : Fin (n - P.rhoParam),
              bottomRightSubmatrix (n - strictHankelRho y.1) (Nat.sub_le _ _) (hankelRed1 y.1)
                ⟨r.1, by omega⟩ ⟨s.1, by omega⟩ =
              bottomRightSubmatrix (n - strictHankelRho H_cand)
                (Nat.sub_le _ _) (hankelRed1 H_cand) ⟨r.1, by omega⟩ ⟨s.1, by omega⟩ := by
            intro r s
            have h1 := hankelRed_eq_finBlockDiag2 hy_mem.1 (hH_rho ▸ hrho_pos)
            have h2 := hankelRed_eq_finBlockDiag2 hcand_h (hH_cand_rho ▸ hrho_pos)
            have hM_sub : M = finBlockDiag2 (Nat.add_sub_of_le hrho_lt.le) Mtop H₁_sub := by
              rw [hM_eq]
              ext i j; rw [finBlockDiag2_apply, finBlockDiag2_apply]
              by_cases hi : i.1 < P.rhoParam <;> by_cases hj : j.1 < P.rhoParam
              · rw [dite_eq_left hi, dite_eq_left hj, dite_eq_left hi, dite_eq_left hj]
              · rw [dite_eq_left hi, dite_eq_right hj, dite_eq_left hi, dite_eq_right hj]
              · rw [dite_eq_right hi, dite_eq_left hj, dite_eq_right hi, dite_eq_left hj]
              · rw [dite_eq_right hi, dite_eq_right hj, dite_eq_right hi, dite_eq_right hj]
                dsimp [H₁_sub, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr]
                congr 1
            have h_eq : hankelRed y.1 = hankelRed H_cand := hy_mem.2.trans (by
              rw [hspec.2.2.2, hA_red, ← hM_sub])
            have he := congrFun (congrFun (h1.symm.trans (h_eq.trans h2))
              ⟨P.rhoParam + r.1, by omega⟩) ⟨P.rhoParam + s.1, by omega⟩
            have hna : ¬ P.rhoParam + r.1 < strictHankelRho y.1 := by omega
            have hnb : ¬ P.rhoParam + s.1 < strictHankelRho y.1 := by omega
            have hna' : ¬ P.rhoParam + r.1 < strictHankelRho H_cand := by omega
            have hnb' : ¬ P.rhoParam + s.1 < strictHankelRho H_cand := by omega
            rw [finBlockDiag2_apply, finBlockDiag2_apply, dite_eq_right hna, dite_eq_right hnb,
              dite_eq_right hna', dite_eq_right hnb'] at he
            convert he using 2 <;> ext <;> simp [hH_rho, hH_cand_rho]
          have hc_match : ∀ u : Fin (P.rhoParam + 1),
              (if hu : u.1 < strictHankelRho y.1 then
                  -(hankelElimVec y.1 ⟨u.1, hu⟩) else (1 : F)) =
              (if hu : u.1 < strictHankelRho H_cand then
                  -(hankelElimVec H_cand ⟨u.1, hu⟩) else (1 : F)) := by
            intro u
            by_cases hu : u.1 < P.rhoParam
            · have huy : u.1 < strictHankelRho y.1 := by omega
              have huc : u.1 < strictHankelRho H_cand := by omega
              rw [dite_eq_left huy, dite_eq_left huc, neg_inj]
              have hcast_vec : ∀ (M' : Matrix (Fin n) (Fin n) F)
                  (heq : strictHankelRho M' = P.rhoParam),
                  (fun v : Fin P.rhoParam ↦
                    hankelElimVec M' (Fin.cast heq.symm v)) =
                  (M'.leadingPrincipalSubmatrix hrho_lt.le)⁻¹ *ᵥ
                    fun j : Fin P.rhoParam ↦ hankelSeq M' (P.rhoParam + j.1) := by
                intro M' heq
                have haux : ∀ {r : ℕ} (hr : r ≤ n) (hre : r = P.rhoParam)
                    (f : Fin r → F) (B : Matrix (Fin r) (Fin r) F),
                    (∀ v : Fin P.rhoParam, f (Fin.cast hre.symm v) =
                      (B⁻¹ *ᵥ fun j : Fin r ↦ hankelSeq M' (r + j.1)) (Fin.cast hre.symm v)) →
                    B = (M'.leadingPrincipalSubmatrix hr) →
                    (fun v : Fin P.rhoParam ↦ f (Fin.cast hre.symm v)) =
                    (M'.leadingPrincipalSubmatrix hrho_lt.le)⁻¹ *ᵥ
                      fun j : Fin P.rhoParam ↦ hankelSeq M' (P.rhoParam + j.1) := by
                  intro r hr hre f B hf hB; subst hre; subst hB; ext v; exact hf v
                exact haux (strictHankelRho_le M') heq (hankelElimVec M') _
                  (fun _ ↦ rfl) rfl
              have h1 := hcast_vec y.1 hH_rho
              have h2 := hcast_vec H_cand hH_cand_rho
              rw [hspec.2.1] at h2
              have hlead_seq : ∀ k < 2 * P.rhoParam - 1,
                  hankelSeq y.1 k = hankelSeq H_cand k := by
                intro k hk
                have hy_eq := isHankelMatrix_eq_hankelOfSeq_hankelSeq hy_mem.1
                have hc_eq := isHankelMatrix_eq_hankelOfSeq_hankelSeq hcand_h
                by_cases hk1 : k < P.rhoParam
                · have e1 := congrFun (congrFun hy_eq ⟨0, by omega⟩) ⟨k, by omega⟩
                  have e2 := congrFun (congrFun hc_eq ⟨0, by omega⟩) ⟨k, by omega⟩
                  simp only [Matrix.hankelOfSeq_apply, zero_add] at e1 e2
                  rw [← e1, ← e2]
                  exact (congrFun (congrFun hspec.2.1 ⟨0, hrho_pos⟩) ⟨k, hk1⟩).symm
                · have e1 := congrFun (congrFun hy_eq ⟨k - (P.rhoParam - 1), by omega⟩)
                    ⟨P.rhoParam - 1, by omega⟩
                  have e2 := congrFun (congrFun hc_eq ⟨k - (P.rhoParam - 1), by omega⟩)
                    ⟨P.rhoParam - 1, by omega⟩
                  have hidx : k - (P.rhoParam - 1) + (P.rhoParam - 1) = k := by omega
                  simp only [Matrix.hankelOfSeq_apply, hidx] at e1 e2
                  rw [← e1, ← e2]
                  exact (congrFun (congrFun hspec.2.1 ⟨k - (P.rhoParam - 1), by omega⟩)
                    ⟨P.rhoParam - 1, by omega⟩).symm
              have hseq_init : (fun j : Fin P.rhoParam ↦ hankelSeq y.1 (P.rhoParam + j.1)) =
                  fun j : Fin P.rhoParam ↦ hankelSeq H_cand (P.rhoParam + j.1) := by
                ext j
                by_cases hj : P.rhoParam + j.1 < 2 * P.rhoParam - 1
                · exact hlead_seq _ hj
                · have hjeq : P.rhoParam + j.1 = 2 * P.rhoParam - 1 := by omega
                  rw [hjeq, hspec.2.2.1]
              have hfun : (fun v : Fin P.rhoParam ↦ hankelElimVec y.1 (Fin.cast hH_rho.symm v)) =
                  fun v : Fin P.rhoParam ↦ hankelElimVec H_cand (Fin.cast hH_cand_rho.symm v) := by
                rw [h1, h2, hseq_init]
              have := congrFun hfun ⟨u.1, hu⟩
              simpa [Fin.cast] using this
            · have huy : ¬ u.1 < strictHankelRho y.1 := by omega
              have huc : ¬ u.1 < strictHankelRho H_cand := by omega
              rw [dite_eq_right huy, dite_eq_right huc]
          have hseq_match : ∀ k < 2 * n - 1, hankelSeq H_cand k = hankelSeq y.1 k := by
            intro k hk
            induction k using Nat.strong_induction_on with
            | ind k ihk =>
              rcases lt_or_ge k (2 * P.rhoParam - 1) with hk_lt | hk_ge
              · have hy_eq := isHankelMatrix_eq_hankelOfSeq_hankelSeq hy_mem.1
                have hc_eq := isHankelMatrix_eq_hankelOfSeq_hankelSeq hcand_h
                by_cases hk1 : k < P.rhoParam
                · have e1 := congrFun (congrFun hy_eq ⟨0, by omega⟩) ⟨k, by omega⟩
                  have e2 := congrFun (congrFun hc_eq ⟨0, by omega⟩) ⟨k, by omega⟩
                  simp only [Matrix.hankelOfSeq_apply, zero_add] at e1 e2
                  rw [← e1, ← e2]
                  exact congrFun (congrFun hspec.2.1 ⟨0, hrho_pos⟩) ⟨k, hk1⟩
                · have e1 := congrFun (congrFun hy_eq ⟨k - (P.rhoParam - 1), by omega⟩)
                    ⟨P.rhoParam - 1, by omega⟩
                  have e2 := congrFun (congrFun hc_eq ⟨k - (P.rhoParam - 1), by omega⟩)
                    ⟨P.rhoParam - 1, by omega⟩
                  have hidx : k - (P.rhoParam - 1) + (P.rhoParam - 1) = k := by omega
                  simp only [Matrix.hankelOfSeq_apply, hidx] at e1 e2
                  rw [← e1, ← e2]
                  exact congrFun (congrFun hspec.2.1 ⟨k - (P.rhoParam - 1), by omega⟩)
                    ⟨P.rhoParam - 1, by omega⟩
              · rcases eq_or_ne k (2 * P.rhoParam - 1) with rfl | hk_gt
                · exact hspec.2.2.1
                · let w := k - 2 * P.rhoParam
                  have hw : w < 2 * (n - P.rhoParam) - 1 := by omega
                  have hsplit_w : ∃ r s : Fin (n - P.rhoParam), r.1 + s.1 = w := by
                    by_cases hw1 : w < n - P.rhoParam
                    · exact ⟨⟨0, by omega⟩, ⟨w, hw1⟩, by simp⟩
                    · exact ⟨⟨w - (n - P.rhoParam - 1), by omega⟩,
                        ⟨n - P.rhoParam - 1, by omega⟩, by simp; omega⟩
                  obtain ⟨r, s, hrs⟩ := hsplit_w
                  have hc_conv := hcand_r1.2.2.1 ⟨r.1, by rw [hH_cand_rho]; exact r.2⟩
                    ⟨s.1, by rw [hH_cand_rho]; exact s.2⟩
                  have hy_conv := hy_r1.2.2.1 ⟨r.1, by rw [hH_rho]; exact r.2⟩
                    ⟨s.1, by rw [hH_rho]; exact s.2⟩
                  have hmatch := hH₁_match_entry r s
                  rw [hy_conv, hc_conv] at hmatch
                  have hsum_eq_y : (∑ u : Fin (strictHankelRho y.1 + 1),
                      ∑ v : Fin (strictHankelRho y.1 + 1),
                        (if hu : u.1 < strictHankelRho y.1 then
                            -(hankelElimVec y.1 ⟨u.1, hu⟩) else 1) *
                        (if hv : v.1 < strictHankelRho y.1 then
                            -(hankelElimVec y.1 ⟨v.1, hv⟩) else 1) *
                        hankelSeq y.1 (r.1 + s.1 + u.1 + v.1)) =
                      ∑ u : Fin (P.rhoParam + 1), ∑ v : Fin (P.rhoParam + 1),
                        (if hu : u.1 < P.rhoParam then
                            -(hankelElimVec H_cand ⟨u.1, hspec.1.symm ▸ hu⟩) else 1) *
                        (if hv : v.1 < P.rhoParam then
                            -(hankelElimVec H_cand ⟨v.1, hspec.1.symm ▸ hv⟩) else 1) *
                        hankelSeq y.1 (w + u.1 + v.1) := by
                    have haux_y : (∑ u : Fin (strictHankelRho y.1 + 1),
                        ∑ v : Fin (strictHankelRho y.1 + 1),
                          ((if hu : u.1 < strictHankelRho y.1 then
                              -(hankelElimVec y.1 ⟨u.1, hu⟩) else 1) *
                          (if hv : v.1 < strictHankelRho y.1 then
                              -(hankelElimVec y.1 ⟨v.1, hv⟩) else 1)) *
                          hankelSeq y.1 (r.1 + s.1 + u.1 + v.1)) =
                        ∑ u : Fin (P.rhoParam + 1), ∑ v : Fin (P.rhoParam + 1),
                          ((if hu : u.1 < strictHankelRho y.1 then
                              -(hankelElimVec y.1 ⟨u.1, hu⟩) else 1) *
                          (if hv : v.1 < strictHankelRho y.1 then
                              -(hankelElimVec y.1 ⟨v.1, hv⟩) else 1)) *
                          hankelSeq y.1 (r.1 + s.1 + u.1 + v.1) := by
                      let e : Fin (P.rhoParam + 1) ≃ Fin (strictHankelRho y.1 + 1) :=
                        finCongr (by rw [hH_rho])
                      refine (Fintype.sum_equiv e _ _ fun u ↦ ?_).symm
                      refine Fintype.sum_equiv e _ _ fun v ↦ ?_
                      simp [e]
                    rw [haux_y]
                    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
                    have hcu := hc_match u
                    have hcv := hc_match v
                    have hcu' : (if hu : u.1 < strictHankelRho y.1 then
                          -(hankelElimVec y.1 ⟨u.1, hu⟩) else (1 : F)) =
                        (if hu : u.1 < P.rhoParam then
                          -(hankelElimVec H_cand ⟨u.1, hspec.1.symm ▸ hu⟩) else (1 : F)) := by
                      rw [hcu]
                      by_cases hu : u.1 < P.rhoParam
                      · have huc : u.1 < strictHankelRho H_cand := by rw [hspec.1]; exact hu
                        rw [dite_eq_left huc, dite_eq_left hu]
                      · have huc : ¬ u.1 < strictHankelRho H_cand := by rw [hspec.1]; exact hu
                        rw [dite_eq_right huc, dite_eq_right hu]
                    have hcv' : (if hv : v.1 < strictHankelRho y.1 then
                          -(hankelElimVec y.1 ⟨v.1, hv⟩) else (1 : F)) =
                        (if hv : v.1 < P.rhoParam then
                          -(hankelElimVec H_cand ⟨v.1, hspec.1.symm ▸ hv⟩) else (1 : F)) := by
                      rw [hcv]
                      by_cases hv : v.1 < P.rhoParam
                      · have hvc : v.1 < strictHankelRho H_cand := by rw [hspec.1]; exact hv
                        rw [dite_eq_left hvc, dite_eq_left hv]
                      · have hvc : ¬ v.1 < strictHankelRho H_cand := by rw [hspec.1]; exact hv
                        rw [dite_eq_right hvc, dite_eq_right hv]
                    rw [hcu', hcv', hrs]
                  have hsum_eq_c : (∑ u : Fin (strictHankelRho H_cand + 1),
                      ∑ v : Fin (strictHankelRho H_cand + 1),
                        (if hu : u.1 < strictHankelRho H_cand then
                            -(hankelElimVec H_cand ⟨u.1, hu⟩) else 1) *
                        (if hv : v.1 < strictHankelRho H_cand then
                            -(hankelElimVec H_cand ⟨v.1, hv⟩) else 1) *
                        hankelSeq H_cand (r.1 + s.1 + u.1 + v.1)) =
                      ∑ u : Fin (P.rhoParam + 1), ∑ v : Fin (P.rhoParam + 1),
                        (if hu : u.1 < P.rhoParam then
                            -(hankelElimVec H_cand ⟨u.1, hspec.1.symm ▸ hu⟩) else 1) *
                        (if hv : v.1 < P.rhoParam then
                            -(hankelElimVec H_cand ⟨v.1, hspec.1.symm ▸ hv⟩) else 1) *
                        hankelSeq H_cand (w + u.1 + v.1) := by
                    have haux_c : (∑ u : Fin (strictHankelRho H_cand + 1),
                        ∑ v : Fin (strictHankelRho H_cand + 1),
                          ((if hu : u.1 < strictHankelRho H_cand then
                              -(hankelElimVec H_cand ⟨u.1, hu⟩) else 1) *
                          (if hv : v.1 < strictHankelRho H_cand then
                              -(hankelElimVec H_cand ⟨v.1, hv⟩) else 1)) *
                          hankelSeq H_cand (r.1 + s.1 + u.1 + v.1)) =
                        ∑ u : Fin (P.rhoParam + 1), ∑ v : Fin (P.rhoParam + 1),
                          ((if hu : u.1 < strictHankelRho H_cand then
                              -(hankelElimVec H_cand ⟨u.1, hu⟩) else 1) *
                          (if hv : v.1 < strictHankelRho H_cand then
                              -(hankelElimVec H_cand ⟨v.1, hv⟩) else 1)) *
                          hankelSeq H_cand (r.1 + s.1 + u.1 + v.1) := by
                      let e : Fin (P.rhoParam + 1) ≃ Fin (strictHankelRho H_cand + 1) :=
                        finCongr (by rw [hspec.1])
                      refine (Fintype.sum_equiv e _ _ fun u ↦ ?_).symm
                      refine Fintype.sum_equiv e _ _ fun v ↦ ?_
                      simp [e]
                    rw [haux_c]
                    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
                    by_cases hu : u.1 < P.rhoParam <;> by_cases hv : v.1 < P.rhoParam
                    · have huc : u.1 < strictHankelRho H_cand := by rw [hspec.1]; exact hu
                      have hvc : v.1 < strictHankelRho H_cand := by rw [hspec.1]; exact hv
                      rw [dite_eq_left huc, dite_eq_left hvc, dite_eq_left hu, dite_eq_left hv, hrs]
                    · have huc : u.1 < strictHankelRho H_cand := by rw [hspec.1]; exact hu
                      have hvc : ¬ v.1 < strictHankelRho H_cand := by rw [hspec.1]; exact hv
                      rw [dite_eq_left huc, dite_eq_right hvc, dite_eq_left hu, dite_eq_right hv,
                        hrs]
                    · have huc : ¬ u.1 < strictHankelRho H_cand := by rw [hspec.1]; exact hu
                      have hvc : v.1 < strictHankelRho H_cand := by rw [hspec.1]; exact hv
                      rw [dite_eq_right huc, dite_eq_left hvc, dite_eq_right hu, dite_eq_left hv,
                        hrs]
                    · have huc : ¬ u.1 < strictHankelRho H_cand := by rw [hspec.1]; exact hu
                      have hvc : ¬ v.1 < strictHankelRho H_cand := by rw [hspec.1]; exact hv
                      rw [dite_eq_right huc, dite_eq_right hvc, dite_eq_right hu, dite_eq_right hv,
                        hrs]
                  rw [hsum_eq_y, hsum_eq_c] at hmatch
                  let c_fn : Fin (P.rhoParam + 1) → F := fun u ↦
                    if hu : u.1 < P.rhoParam then -(hankelElimVec H_cand ⟨u.1, hspec.1.symm ▸ hu⟩)
                    else 1
                  have hsplit_sum : ∀ seq : ℕ → F,
                      (∑ u : Fin (P.rhoParam + 1), ∑ v : Fin (P.rhoParam + 1),
                        c_fn u * c_fn v * seq (w + u.1 + v.1)) =
                      (∑ u : Fin (P.rhoParam + 1), ∑ v : Fin (P.rhoParam + 1),
                        if u = Fin.last P.rhoParam ∧ v = Fin.last P.rhoParam then 0
                        else c_fn u * c_fn v * seq (w + u.1 + v.1)) + seq k := by
                    intro seq
                    have hsingle : (∑ u : Fin (P.rhoParam + 1), ∑ v : Fin (P.rhoParam + 1),
                        if u = Fin.last P.rhoParam ∧ v = Fin.last P.rhoParam then seq k else 0) =
                        seq k := by
                      rw [Finset.sum_eq_single (Fin.last P.rhoParam)]
                      · rw [Finset.sum_eq_single (Fin.last P.rhoParam)]
                        · simp
                        · intro v _ hv; simp [hv]
                        · exact fun h ↦ absurd (Finset.mem_univ _) h
                      · intro u _ hu
                        refine Finset.sum_eq_zero fun v _ ↦ ?_
                        simp [hu]
                      · exact fun h ↦ absurd (Finset.mem_univ _) h
                    rw [← hsingle, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun u _ ↦ ?_
                    rw [← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun v _ ↦ ?_
                    by_cases huv : u = Fin.last P.rhoParam ∧ v = Fin.last P.rhoParam
                    · have hu : u = Fin.last P.rhoParam := huv.1
                      have hv : v = Fin.last P.rhoParam := huv.2
                      have hcf : c_fn (Fin.last P.rhoParam) = 1 := by simp [c_fn]
                      have hidx : w + P.rhoParam + P.rhoParam = k := by omega
                      rw [ite_eq_left huv, ite_eq_left huv, zero_add, hu, hv, hcf,
                        one_mul, one_mul, Fin.val_last, hidx]
                    · simp [huv]
                  have hy_split := hsplit_sum (hankelSeq y.1)
                  have hc_split := hsplit_sum (hankelSeq H_cand)
                  have hrest_eq : (∑ u : Fin (P.rhoParam + 1), ∑ v : Fin (P.rhoParam + 1),
                      if u = Fin.last P.rhoParam ∧ v = Fin.last P.rhoParam then 0
                      else c_fn u * c_fn v * hankelSeq y.1 (w + u.1 + v.1)) =
                      (∑ u : Fin (P.rhoParam + 1), ∑ v : Fin (P.rhoParam + 1),
                        if u = Fin.last P.rhoParam ∧ v = Fin.last P.rhoParam then 0
                        else c_fn u * c_fn v * hankelSeq H_cand (w + u.1 + v.1)) := by
                    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
                    split_ifs with huv
                    · rfl
                    · have hlt_k : w + u.1 + v.1 < k := by
                        rcases not_and_or.mp huv with hu | hv
                        · have hu' : u.1 < P.rhoParam :=
                            lt_of_le_of_ne (Nat.lt_succ_iff.mp u.2)
                              (fun h ↦ hu (Fin.ext h))
                          omega
                        · have hv' : v.1 < P.rhoParam :=
                            lt_of_le_of_ne (Nat.lt_succ_iff.mp v.2)
                              (fun h ↦ hv (Fin.ext h))
                          omega
                      rw [ihk _ hlt_k (lt_trans hlt_k hk)]
                  change (∑ u : Fin (P.rhoParam + 1), ∑ v : Fin (P.rhoParam + 1),
                      c_fn u * c_fn v * hankelSeq y.1 (w + u.1 + v.1)) =
                    (∑ u : Fin (P.rhoParam + 1), ∑ v : Fin (P.rhoParam + 1),
                      c_fn u * c_fn v * hankelSeq H_cand (w + u.1 + v.1)) at hmatch
                  rw [hy_split, hc_split, hrest_eq] at hmatch
                  exact add_left_cancel hmatch.symm
          have h1 := isHankelMatrix_eq_hankelOfSeq_hankelSeq hcand_h
          have h2 := isHankelMatrix_eq_hankelOfSeq_hankelSeq hy_mem.1
          change H_cand = y.1
          rw [h1, h2]
          exact hankelOfSeq_congr fun k hk ↦ hseq_match k (by omega)
      have hcard : (hankelFiberFinset (F := F) M).card =
          (hankelFiberFinset (F := F) Mtop).card * Fintype.card F := by
        have h := Fintype.card_of_bijective hg_bij
        simpa only [Fintype.card_prod, Fintype.card_coe] using h.symm
      rw [hcard, ih, ← hbc_rel]
      have hbc_pos : 1 ≤ (P.peelTail hnil).blockCount :=
        (P.peelTail hnil).one_le_blockCount
      have hexp : (P.peelTail hnil).blockCount - 1 + 1 =
          (P.peelTail hnil).blockCount + 1 - 1 := by omega
      rw [← pow_succ, hexp]
termination_by n _ _ _ _ => n
decreasing_by
  exact P.rhoParam_lt

private theorem exists_hankel_hankelRed_eq_of_hasHankelPartition :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {M : Matrix (Fin n) (Fin n) F} {P : HankelPartition n},
      HasHankelPartition M P → ∃ H : Matrix (Fin n) (Fin n) F, H.IsHankelMatrix ∧ hankelRed H = M
  | n, hn, M, P, hM => by
    by_cases hnil : P.tailBlocks = []
    · have hM_hankel : M.IsHankelMatrix := by
        rw [hasHankelPartition_nil_iff hnil] at hM
        obtain ⟨H1', hH1', rfl⟩ := hM
        rcases eq_or_ne P.piParam 0 with hpi0 | hpi_ne
        · rw [finBlockDiag2_zero_piZero _ hpi0]; exact Matrix.isHankelMatrix_zero
        · exact isHankelMatrix_finBlockDiag2_zero_of_isLowerSkewTriangularHankel _
            (hH1'.resolve_left hpi_ne)
      exact ⟨M, hM_hankel, hM.hankelRed_eq_self⟩
    · rw [hasHankelPartition_cons_iff hnil] at hM
      obtain ⟨Mtop, H1', htop, hH1', hM_eq⟩ := hM
      have hrho_pos : 0 < P.rhoParam := by
        have h1 : 1 ≤ P.tailBlocks.getLast hnil := P.tail_pos _ (List.getLast_mem hnil)
        have hsplit := List.dropLast_append_getLast hnil
        have hsum : P.tailBlocks.sum = P.tailBlocks.dropLast.sum + P.tailBlocks.getLast hnil := by
          conv_lhs => rw [← hsplit, List.sum_append, List.sum_singleton]
        rw [HankelPartition.rhoParam_def]; omega
      have hrho_lt : P.rhoParam < n := P.rhoParam_lt
      obtain ⟨A, hA_h, hA_red⟩ := exists_hankel_hankelRed_eq_of_hasHankelPartition hrho_pos htop
      have hMtop_unit : IsUnit Mtop :=
        isUnit_finBlockDiag2_of_hasHankelPartition_zeroPad_zero htop (P.peelTail_zeroPad hnil)
      have hA_unit : IsUnit A := by
        have hU1 : IsUnit (hankelRed A) := hA_red ▸ hMtop_unit
        rw [hankelRed_def] at hU1
        have hE : IsUnit (hankelElim A) :=
          isUnit_hankelElim A
        have hEt : IsUnit (hankelElim A)ᵀ := by
          rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
          exact hE
        exact (hE.mul_left_iff.mp (hEt.mul_right_iff.mp hU1))
      let H₁ := finBlockDiag2 (rfl : P.zeroPad + P.piParam = P.zeroPad + P.piParam)
        (0 : Matrix (Fin P.zeroPad) (Fin P.zeroPad) F) H1'
      have hH₁_h : H₁.IsHankelMatrix := by
        rcases eq_or_ne P.piParam 0 with hpi0 | hpi_ne
        · have h0 := finBlockDiag2_zero_piZero (rfl : P.zeroPad + P.piParam = P.zeroPad + P.piParam)
            hpi0 H1'
          dsimp [H₁]; rw [h0]; exact Matrix.isHankelMatrix_zero
        · exact isHankelMatrix_finBlockDiag2_zero_of_isLowerSkewTriangularHankel _
            (hH1'.resolve_left hpi_ne)
      have hH₁_rho : strictHankelRho H₁ = 0 := by
        rcases eq_or_ne P.piParam 0 with hpi0 | hpi_ne
        · have h0 := finBlockDiag2_zero_piZero (rfl : P.zeroPad + P.piParam = P.zeroPad + P.piParam)
            hpi0 H1'
          dsimp [H₁]; rw [h0, strictHankelRho_zero]
        · exact strictHankelRho_finBlockDiag2_zero_of_isLowerSkewTriangularHankel _
            (hH1'.resolve_left hpi_ne)
      have hsum_eq : P.rhoParam + (P.zeroPad + P.piParam) = n := by
        have := P.sum_eq; rw [HankelPartition.rhoParam_def]; omega
      let H₁_sub : Matrix (Fin (n - P.rhoParam)) (Fin (n - P.rhoParam)) F :=
        H₁.reindex (finCongr (by omega)) (finCongr (by omega))
      have hH₁_sub_h : H₁_sub.IsHankelMatrix := by
        have hcast : ∀ {a b : ℕ} (hab : a = b) (X : Matrix (Fin a) (Fin a) F),
            X.IsHankelMatrix → (X.reindex (finCongr hab) (finCongr hab)).IsHankelMatrix := by
          intro a b hab X hX; subst hab; simpa using hX
        exact hcast _ H₁ hH₁_h
      have hH₁_sub_rho : strictHankelRho H₁_sub = 0 := by
        have hcast : ∀ {a b : ℕ} (hab : a = b) (X : Matrix (Fin a) (Fin a) F),
            strictHankelRho X = 0 →
            strictHankelRho (X.reindex (finCongr hab) (finCongr hab)) = 0 := by
          intro a b hab X hX; subst hab; simpa using hX
        exact hcast _ H₁ hH₁_rho
      have hspec := buildHankelExtension_spec hrho_pos hrho_lt hA_h hA_unit 0 hH₁_sub_h hH₁_sub_rho
      refine ⟨buildHankelExtension hrho_pos A 0 H₁_sub,
        buildHankelExtension_isHankel hrho_pos A 0 H₁_sub, ?_⟩
      rw [hspec.2.2.2, hA_red, hM_eq]
      ext i j; rw [finBlockDiag2_apply, finBlockDiag2_apply]
      by_cases hi : i.1 < P.rhoParam <;> by_cases hj : j.1 < P.rhoParam
      · rw [dite_eq_left hi, dite_eq_left hj, dite_eq_left hi, dite_eq_left hj]
      · rw [dite_eq_left hi, dite_eq_right hj, dite_eq_left hi, dite_eq_right hj]
      · rw [dite_eq_right hi, dite_eq_left hj, dite_eq_right hi, dite_eq_left hj]
      · rw [dite_eq_right hi, dite_eq_right hj, dite_eq_right hi, dite_eq_right hj]
        dsimp [H₁_sub, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr]
        congr 1
termination_by n _ _ _ _ => n
decreasing_by
  exact P.rhoParam_lt

theorem hankelRed_surjective_on_reduced {n : ℕ} (hn : 1 ≤ n)
    {M : Matrix (Fin n) (Fin n) F} (hM : IsReducedHankel M) :
    ∃ H : Matrix (Fin n) (Fin n) F, H.IsHankelMatrix ∧ hankelRed H = M := by
  obtain ⟨P, hP⟩ := hM
  exact exists_hankel_hankelRed_eq_of_hasHankelPartition hn hP

theorem card_hankelPartitionFinset [Fintype F] {n : ℕ} (hn : 1 ≤ n) (P : HankelPartition n) :
    (hankelPartitionFinset (F := F) P).card =
      if 1 ≤ P.piParam then
        (Fintype.card F - 1) ^ P.blockCount * Fintype.card F ^ (P.rankParam - 1)
      else
        (Fintype.card F - 1) ^ (P.blockCount - 1) * Fintype.card F ^ P.rankParam := by
  classical
  have hdisj : (hankelPartitionFinset (F := F) P) =
      (reducedMatricesFinset (F := F) P).biUnion (hankelFiberFinset (F := F)) := by
    ext H
    simp only [mem_hankelPartitionFinset, Finset.mem_biUnion, mem_reducedMatricesFinset,
      mem_hankelFiberFinset]
    exact ⟨fun ⟨hH, hP⟩ ↦ ⟨hankelRed H, hP, hH, rfl⟩, fun ⟨_, hP, hH, hred⟩ ↦ ⟨hH, hred ▸ hP⟩⟩
  have hpair : Set.PairwiseDisjoint
      (reducedMatricesFinset (F := F) P : Set (Matrix (Fin n) (Fin n) F))
      (hankelFiberFinset (F := F)) := by
    intro M₁ _ M₂ _ hne
    change Disjoint (hankelFiberFinset (F := F) M₁) (hankelFiberFinset (F := F) M₂)
    rw [Finset.disjoint_left]
    intro H h1 h2
    exact hne ((mem_hankelFiberFinset.mp h1).2.symm.trans (mem_hankelFiberFinset.mp h2).2)
  rw [hdisj, Finset.card_biUnion hpair]
  have hfiber : ∀ M ∈ reducedMatricesFinset (F := F) P,
      (hankelFiberFinset (F := F) M).card = Fintype.card F ^ (P.blockCount - 1) :=
    fun M hM ↦ card_hankelFiberFinset hn (mem_reducedMatricesFinset.mp hM)
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, card_reducedMatricesFinset P]
  by_cases hpi : 1 ≤ P.piParam
  · rw [ite_eq_left hpi, ite_eq_left hpi]
    have hbc_le := P.blockCount_le_rankParam_of_pi_pos hpi
    have h1 := P.one_le_blockCount
    have hexp : P.rankParam - P.blockCount + (P.blockCount - 1) = P.rankParam - 1 := by omega
    rw [mul_assoc, ← pow_add, hexp]
  · rw [ite_eq_right hpi, ite_eq_right hpi]
    have hbc_le := P.blockCount_sub_one_le_rankParam
    have hexp : P.rankParam - (P.blockCount - 1) + (P.blockCount - 1) = P.rankParam := by omega
    rw [mul_assoc, ← pow_add, hexp]

end FiniteFieldEnum

end Papers.arxiv_2204_04459
