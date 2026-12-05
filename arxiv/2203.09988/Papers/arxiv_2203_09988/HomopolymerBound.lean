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

/-!
# Homopolymer Run-Length Bound and Boundary Erratum Counterexample

This module formalizes homopolymer subsections in DNA codewords (`IsHomopolymerSubword` and
`IsMaximalHomopolymerSubword`), proves the repaired interval localization theorem for homopolymer
subwords in constrained Shannon-Fano DNA codewords (`sfc_homopolymer_interval` and
`sfcCoder_homopolymer_interval`), deduces the maximum homopolymer run-length bound
`dⱼ - dᵢ ≤ maxHl` (`sfcTranscode_homopolymer_length_le` and `sfcCoder_homopolymer_length_le`),
and exhibits a concrete counterexample (`proposition1_strict_left_counterexample`) showing that
the strict left inequality `k * maxHl < dᵢ` in Proposition 1 of Pic and Antonini
(`arXiv:2203.09988v1`, Section 3.4) fails when a maximal homopolymer of length `maxHl` starts
at a constrained depth `dᵢ = k * maxHl`, all under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2203_09988

/-! ### Homopolymer Subsections in Coding Trees -/

/-- A homopolymer subsection of a nucleotide word `w` spanning 1-based coding-tree node depths
`dᵢ` to `dⱼ` (`1 ≤ dᵢ < dⱼ ≤ w.length + 1`, length `dⱼ - dᵢ`): every nucleotide edge at 0-based
index `idx` with `dᵢ - 1 ≤ idx < dⱼ - 1` equals a common nucleotide `b`. -/
def IsHomopolymerSubword (w : List Nucleotide) (dᵢ dⱼ : ℕ) : Prop :=
  1 ≤ dᵢ ∧ dᵢ < dⱼ ∧ dⱼ ≤ w.length + 1 ∧
    ∃ b : Nucleotide, ∀ (idx : ℕ) (hidx : idx < w.length),
      dᵢ - 1 ≤ idx → idx < dⱼ - 1 → w[idx] = b

/-- Definitional unfolding of `IsHomopolymerSubword`. -/
theorem isHomopolymerSubword_def (w : List Nucleotide) (dᵢ dⱼ : ℕ) :
    IsHomopolymerSubword w dᵢ dⱼ ↔
      1 ≤ dᵢ ∧ dᵢ < dⱼ ∧ dⱼ ≤ w.length + 1 ∧
        ∃ b : Nucleotide, ∀ (idx : ℕ) (hidx : idx < w.length),
          dᵢ - 1 ≤ idx → idx < dⱼ - 1 → w[idx] = b :=
  Iff.rfl

/-- A maximal homopolymer subsection of `w` spanning node depths `dᵢ` to `dⱼ`: a homopolymer
subsection that cannot be extended to the left (`dᵢ = 1` or `w[dᵢ - 2] ≠ w[dᵢ - 1]`) or to the
right (`dⱼ = w.length + 1` or `w[dⱼ - 2] ≠ w[dⱼ - 1]`). -/
def IsMaximalHomopolymerSubword (w : List Nucleotide) (dᵢ dⱼ : ℕ) : Prop :=
  IsHomopolymerSubword w dᵢ dⱼ ∧
    (dᵢ = 1 ∨ ∀ (h1 : dᵢ - 2 < w.length) (h2 : dᵢ - 1 < w.length), w[dᵢ - 2] ≠ w[dᵢ - 1]) ∧
    (dⱼ = w.length + 1 ∨ ∀ (h1 : dⱼ - 2 < w.length) (h2 : dⱼ - 1 < w.length), w[dⱼ - 2] ≠ w[dⱼ - 1])

/-- Definitional unfolding of `IsMaximalHomopolymerSubword`. -/
theorem isMaximalHomopolymerSubword_def (w : List Nucleotide) (dᵢ dⱼ : ℕ) :
    IsMaximalHomopolymerSubword w dᵢ dⱼ ↔
      IsHomopolymerSubword w dᵢ dⱼ ∧
        (dᵢ = 1 ∨ ∀ (h1 : dᵢ - 2 < w.length) (h2 : dᵢ - 1 < w.length), w[dᵢ - 2] ≠ w[dᵢ - 1]) ∧
        (dⱼ = w.length + 1 ∨
          ∀ (h1 : dⱼ - 2 < w.length) (h2 : dⱼ - 1 < w.length), w[dⱼ - 2] ≠ w[dⱼ - 1]) :=
  Iff.rfl

/-- Every homopolymer subsection has positive length `1 ≤ dⱼ - dᵢ`. -/
theorem IsHomopolymerSubword.length_pos {w : List Nucleotide} {dᵢ dⱼ : ℕ}
    (h : IsHomopolymerSubword w dᵢ dⱼ) : 1 ≤ dⱼ - dᵢ := by
  rcases (isHomopolymerSubword_def w dᵢ dⱼ).mp h with ⟨_, hdij, _, _⟩
  omega

/-- Any two positions inside a homopolymer subsection carry the same nucleotide. -/
theorem IsHomopolymerSubword.getElem_eq {w : List Nucleotide} {dᵢ dⱼ : ℕ}
    (h : IsHomopolymerSubword w dᵢ dⱼ) {idx₁ idx₂ : ℕ}
    (h₁ : idx₁ < w.length) (h₂ : idx₂ < w.length)
    (hlo₁ : dᵢ - 1 ≤ idx₁) (hhi₁ : idx₁ < dⱼ - 1)
    (hlo₂ : dᵢ - 1 ≤ idx₂) (hhi₂ : idx₂ < dⱼ - 1) :
    w[idx₁] = w[idx₂] := by
  rcases (isHomopolymerSubword_def w dᵢ dⱼ).mp h with ⟨_, _, _, b, hb⟩
  exact (hb idx₁ h₁ hlo₁ hhi₁).trans (hb idx₂ h₂ hlo₂ hhi₂).symm

/-- Any nonempty subinterval `[dᵢ', dⱼ'] ⊆ [dᵢ, dⱼ]` of a homopolymer subsection is again a
homopolymer subsection. -/
theorem IsHomopolymerSubword.subinterval {w : List Nucleotide} {dᵢ dⱼ dᵢ' dⱼ' : ℕ}
    (h : IsHomopolymerSubword w dᵢ dⱼ)
    (hlo : dᵢ ≤ dᵢ') (hlt : dᵢ' < dⱼ') (hhi : dⱼ' ≤ dⱼ) :
    IsHomopolymerSubword w dᵢ' dⱼ' := by
  rcases (isHomopolymerSubword_def w dᵢ dⱼ).mp h with ⟨hdᵢ1, _, hdj_len, b, hb⟩
  refine (isHomopolymerSubword_def w dᵢ' dⱼ').mpr ⟨by omega, hlt, by omega, b, ?_⟩
  intro idx hidx hidx_lo hidx_hi
  exact hb idx hidx (by omega) (by omega)

/-- A maximal homopolymer subsection is in particular a homopolymer subsection. -/
theorem IsMaximalHomopolymerSubword.isHomopolymerSubword {w : List Nucleotide} {dᵢ dⱼ : ℕ}
    (h : IsMaximalHomopolymerSubword w dᵢ dⱼ) :
    IsHomopolymerSubword w dᵢ dⱼ :=
  ((isMaximalHomopolymerSubword_def w dᵢ dⱼ).mp h).1

/-! ### Repaired Proposition 1 and Maximum Homopolymer Length Bound -/

/-- Repaired Proposition 1 (`arXiv:2203.09988v1`, Section 3.4) for `sfcTranscode`:
every homopolymer subsection `(dᵢ, dⱼ)` of `sfcTranscode maxHl init digits` (`1 ≤ maxHl`) lies in
a unique block `[k * maxHl, (k + 1) * maxHl]` satisfying `k * maxHl ≤ dᵢ < (k + 1) * maxHl` and
`k * maxHl < dⱼ ≤ (k + 1) * maxHl`. -/
theorem sfc_homopolymer_interval {maxHl : ℕ} (hmax : 1 ≤ maxHl) (init : Nucleotide)
    (digits : List ℕ) {dᵢ dⱼ : ℕ}
    (hhomo : IsHomopolymerSubword (sfcTranscode maxHl init digits) dᵢ dⱼ) :
    ∃! k : ℕ, k * maxHl ≤ dᵢ ∧ dᵢ < (k + 1) * maxHl ∧
      k * maxHl < dⱼ ∧ dⱼ ≤ (k + 1) * maxHl := by
  rcases (isHomopolymerSubword_def _ _ _).mp hhomo with ⟨hdᵢ1, hdij, hdj_len, b, hb⟩
  have hdj_digits : dⱼ ≤ digits.length + 1 := by
    simpa using hdj_len
  set k := dᵢ / maxHl
  have hk_le : k * maxHl ≤ dᵢ := Nat.div_mul_le_self dᵢ maxHl
  have hk_lt : dᵢ < (k + 1) * maxHl := by
    have hmul : dᵢ < maxHl * (k + 1) := Nat.lt_mul_div_succ dᵢ (by omega)
    simpa [Nat.mul_comm] using hmul
  have hk_lt_dj : k * maxHl < dⱼ := by omega
  have hdj_le : dⱼ ≤ (k + 1) * maxHl := by
    by_contra hnot
    have hgt : (k + 1) * maxHl < dⱼ := by omega
    set m := (k + 1) * maxHl
    have hm2 : 2 ≤ m := by omega
    set idx := m - 1
    have hidx1 : 1 ≤ idx := by omega
    have hidx_len : idx < digits.length := by omega
    have hdvd : maxHl ∣ (idx + 1) := by
      refine ⟨k + 1, ?_⟩
      have hm_eq : idx + 1 = (k + 1) * maxHl := by omega
      rw [hm_eq, Nat.mul_comm]
    have hne :
        (sfcTranscode maxHl init digits)[idx]'(by simp; omega) ≠
          (sfcTranscode maxHl init digits)[idx - 1]'(by simp; omega) :=
      sfcTranscode_getElem_ne_prev_of_dvd hidx1 hidx_len hdvd
    have hprev_eq :
        (sfcTranscode maxHl init digits)[idx - 1]'(by simp; omega) = b :=
      hb (idx - 1) (by simp; omega) (by omega) (by omega)
    have hcur_eq :
        (sfcTranscode maxHl init digits)[idx]'(by simp; omega) = b :=
      hb idx (by simp; omega) (by omega) (by omega)
    exact hne (hcur_eq.trans hprev_eq.symm)
  refine ⟨k, ⟨hk_le, hk_lt, hk_lt_dj, hdj_le⟩, ?_⟩
  rintro k' ⟨hk'_le, hk'_lt, _, _⟩
  by_contra hne_k
  rcases lt_or_gt_of_ne hne_k with hlt | hgt
  · have hmul : (k' + 1) * maxHl ≤ k * maxHl := Nat.mul_le_mul_right maxHl (by omega)
    omega
  · have hmul : (k + 1) * maxHl ≤ k' * maxHl := Nat.mul_le_mul_right maxHl (by omega)
    omega

/-- Repaired Proposition 1 (`arXiv:2203.09988v1`, Section 3.4) for any codeword produced by `sfc`:
if `1 ≤ maxHl` and `IsHomopolymerSubword (sfcCoder items maxHl init x) dᵢ dⱼ`, there exists a
unique `k : ℕ` with `k * maxHl ≤ dᵢ < (k + 1) * maxHl` and `k * maxHl < dⱼ ≤ (k + 1) * maxHl`. -/
theorem sfcCoder_homopolymer_interval {α : Type*} [DecidableEq α]
    (items : List (α × ℝ)) {maxHl : ℕ} (hmax : 1 ≤ maxHl) (init : Nucleotide) (x : α)
    {dᵢ dⱼ : ℕ} (hhomo : IsHomopolymerSubword (sfcCoder items maxHl init x) dᵢ dⱼ) :
    ∃! k : ℕ, k * maxHl ≤ dᵢ ∧ dᵢ < (k + 1) * maxHl ∧
      k * maxHl < dⱼ ∧ dⱼ ≤ (k + 1) * maxHl := by
  rw [sfcCoder_def] at hhomo
  exact sfc_homopolymer_interval hmax init (sfcRawCodeword items maxHl x) hhomo

/-- Corollary of Proposition 1 (`arXiv:2203.09988v1`, Section 3.4): every homopolymer subsection
`(dᵢ, dⱼ)` in `sfcTranscode maxHl init digits` (`1 ≤ maxHl`) has length `dⱼ - dᵢ ≤ maxHl`. -/
theorem sfcTranscode_homopolymer_length_le {maxHl : ℕ} (hmax : 1 ≤ maxHl) (init : Nucleotide)
    (digits : List ℕ) {dᵢ dⱼ : ℕ}
    (hhomo : IsHomopolymerSubword (sfcTranscode maxHl init digits) dᵢ dⱼ) :
    dⱼ - dᵢ ≤ maxHl := by
  rcases sfc_homopolymer_interval hmax init digits hhomo with ⟨k, ⟨hk_le, _, _, hdj_le⟩, _⟩
  have hmul : (k + 1) * maxHl = k * maxHl + maxHl := Nat.succ_mul k maxHl
  omega

/-- Corollary of Proposition 1 (`arXiv:2203.09988v1`, Section 3.4): every homopolymer subsection
`(dᵢ, dⱼ)` in a codeword produced by `sfcCoder` (`1 ≤ maxHl`) has length `dⱼ - dᵢ ≤ maxHl`. -/
theorem sfcCoder_homopolymer_length_le {α : Type*} [DecidableEq α]
    (items : List (α × ℝ)) {maxHl : ℕ} (hmax : 1 ≤ maxHl) (init : Nucleotide) (x : α)
    {dᵢ dⱼ : ℕ} (hhomo : IsHomopolymerSubword (sfcCoder items maxHl init x) dᵢ dⱼ) :
    dⱼ - dᵢ ≤ maxHl := by
  rw [sfcCoder_def] at hhomo
  exact sfcTranscode_homopolymer_length_le hmax init (sfcRawCodeword items maxHl x) hhomo

/-! ### Boundary Erratum Counterexample for Proposition 1 -/

/-- Valid branch-index sequence `[0, 0, 0, 1, 1, 0]` for `maxHl = 3` (`digit < 3` at depths `3`
and `6`, and `digit < 4` at depths `1, 2, 4, 5`). -/
@[expose] def counterexampleDigits : List ℕ :=
  [0, 0, 0, 1, 1, 0]

/-- Definitional unfolding of `counterexampleDigits`. -/
theorem counterexampleDigits_def :
    counterexampleDigits = [0, 0, 0, 1, 1, 0] := rfl

/-- `counterexampleDigits` satisfies `ValidSfcDigits 3`. -/
theorem counterexampleDigits_valid : ValidSfcDigits 3 counterexampleDigits := by
  simp [counterexampleDigits]

/-- At `maxHl = 3` and `init = Nucleotide.A`, `counterexampleDigits` transcodes to
`[.A, .A, .T, .T, .T, .A]`. -/
theorem counterexampleTranscode_eq :
    sfcTranscode 3 .A counterexampleDigits = [.A, .A, .T, .T, .T, .A] := by
  decide

/-- The transcoded word `[.A, .A, .T, .T, .T, .A]` has a maximal homopolymer subsection
`[.T, .T, .T]` of length `3 = maxHl` spanning node depths `dᵢ = 3` to `dⱼ = 6`. -/
theorem counterexample_isMaximalHomopolymerSubword :
    IsMaximalHomopolymerSubword (sfcTranscode 3 .A counterexampleDigits) 3 6 := by
  rw [counterexampleTranscode_eq, isMaximalHomopolymerSubword_def, isHomopolymerSubword_def]
  refine ⟨⟨by omega, by omega, by simp, .T, ?_⟩, Or.inr ?_, Or.inr ?_⟩
  · intro idx hidx hlo hhi
    interval_cases idx <;> simp
  · intro h1 h2
    simp
  · intro h1 h2
    simp

/-- Erratum counterexample to the strict left inequality `k * maxHl < dᵢ` in Proposition 1 of
Pic and Antonini (`arXiv:2203.09988v1`, Section 3.4): at `maxHl = 3` and `init = Nucleotide.A`,
the valid branch-index path `counterexampleDigits = [0, 0, 0, 1, 1, 0]` transcodes to
`[.A, .A, .T, .T, .T, .A]`, which contains the maximal homopolymer subsection `[.T, .T, .T]`
of length `3 = maxHl` spanning depths `dᵢ = 3` to `dⱼ = 6`. While the repaired interval
condition holds uniquely at `k = 1` (`1 * 3 ≤ 3 < 2 * 3` and `1 * 3 < 6 ≤ 2 * 3`), no
`k : ℕ` satisfies the paper's strict left bound `k * 3 < 3 ∧ 3 < (k + 1) * 3`. -/
theorem proposition1_strict_left_counterexample :
    ValidSfcDigits 3 counterexampleDigits ∧
    sfcTranscode 3 .A counterexampleDigits = [.A, .A, .T, .T, .T, .A] ∧
    IsMaximalHomopolymerSubword (sfcTranscode 3 .A counterexampleDigits) 3 6 ∧
    (6 - 3 = 3) ∧
    (∃! k : ℕ, k * 3 ≤ 3 ∧ 3 < (k + 1) * 3 ∧ k * 3 < 6 ∧ 6 ≤ (k + 1) * 3) ∧
    ¬ ∃ k : ℕ, k * 3 < 3 ∧ 3 < (k + 1) * 3 ∧ k * 3 < 6 ∧ 6 ≤ (k + 1) * 3 := by
  refine ⟨counterexampleDigits_valid, counterexampleTranscode_eq,
    counterexample_isMaximalHomopolymerSubword, rfl, ?_, ?_⟩
  · exact sfc_homopolymer_interval (by omega) .A counterexampleDigits
      counterexample_isMaximalHomopolymerSubword.isHomopolymerSubword
  · rintro ⟨k, hk1, hk2, _, _⟩
    omega

/-- Concrete 14-symbol strictly decreasing frequency list demonstrating that Algorithm 1 (`sfc`)
with `maxHl = 3` and initial nucleotide `Nucleotide.A` produces a codeword `[.G, .G, .C, .C, .C]`
whose maximal homopolymer `[.C, .C, .C]` of length `3` starts at depth `dᵢ = 3 = 1 * maxHl` and
ends at depth `dⱼ = 6 = 2 * maxHl`. -/
@[expose] noncomputable def counterexampleItems : List (Fin 17 × ℝ) :=
  [(0, 10000000000), (1, 1000000000), (2, 100000000), (3, 10000000), (4, 1000000),
    (5, 100000), (6, 10000), (7, 2000), (8, 1000), (9, 600), (10, 100), (11, 99),
    (12, 60), (13, 59), (14, 58), (15, 57), (16, 25)]

/-- Definitional unfolding of `counterexampleItems`. -/
theorem counterexampleItems_def :
    counterexampleItems =
      [(0, 10000000000), (1, 1000000000), (2, 100000000), (3, 10000000), (4, 1000000),
        (5, 100000), (6, 10000), (7, 2000), (8, 1000), (9, 600), (10, 100), (11, 99),
        (12, 60), (13, 59), (14, 58), (15, 57), (16, 25)] :=
  rfl

/-- `counterexampleItems` has distinct symbol keys and strictly decreasing frequencies. -/
theorem counterexampleItems_nodup_and_sorted :
    (counterexampleItems.map Prod.fst).Nodup ∧
      (counterexampleItems.map Prod.snd).Pairwise (· > ·) := by
  refine ⟨by decide, ?_⟩
  simp only [counterexampleItems, List.map_cons, List.map_nil, List.pairwise_cons,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil,
    and_true]
  norm_num

/-- Evaluating `sfc` on `counterexampleItems` at `maxHl = 3` and `init = Nucleotide.A` assigns
symbol `12 : Fin 17` the codeword `[.G, .G, .C, .C, .C]`. -/
theorem counterexampleItems_sfcCoder_12 :
    sfcCoder counterexampleItems 3 .A 12 = [.G, .G, .C, .C, .C] := by
  have hpart1 :
      balancedPartition counterexampleItems 4 =
        [[(0, 10000000000)], [(1, 1000000000)], [(2, 100000000)],
          [(3, 10000000), (4, 1000000), (5, 100000), (6, 10000), (7, 2000), (8, 1000),
            (9, 600), (10, 100), (11, 99), (12, 60), (13, 59), (14, 58), (15, 57),
            (16, 25)]] := by
    dsimp only [counterexampleItems]
    rw [balancedPartition_head_singleton_of_lt 2 _ _ _ (by simp; norm_num)]
    rw [balancedPartition_head_singleton_of_lt 1 _ _ _ (by simp; norm_num)]
    rw [balancedPartition_head_singleton_of_lt 0 _ _ _ (by simp; norm_num)]
    simp
  have hpart2 :
      balancedPartition
        [((3 : Fin 17), 10000000), (4, 1000000), (5, 100000), (6, 10000), (7, 2000), (8, 1000),
          (9, 600), (10, 100), (11, 99), (12, 60), (13, 59), (14, 58), (15, 57),
          (16, 25)] 4 =
        [[(3, 10000000)], [(4, 1000000)], [(5, 100000)],
          [(6, 10000), (7, 2000), (8, 1000), (9, 600), (10, 100), (11, 99), (12, 60),
            (13, 59), (14, 58), (15, 57), (16, 25)]] := by
    rw [balancedPartition_head_singleton_of_lt 2 _ _ _ (by simp; norm_num)]
    rw [balancedPartition_head_singleton_of_lt 1 _ _ _ (by simp; norm_num)]
    rw [balancedPartition_head_singleton_of_lt 0 _ _ _ (by simp; norm_num)]
    simp
  have hpart3 :
      balancedPartition
        [((6 : Fin 17), 10000), (7, 2000), (8, 1000), (9, 600), (10, 100), (11, 99), (12, 60),
          (13, 59), (14, 58), (15, 57), (16, 25)] 3 =
        [[(6, 10000)], [(7, 2000)],
          [(8, 1000), (9, 600), (10, 100), (11, 99), (12, 60), (13, 59), (14, 58),
            (15, 57), (16, 25)]] := by
    rw [balancedPartition_head_singleton_of_lt 1 _ _ _ (by simp; norm_num)]
    rw [balancedPartition_head_singleton_of_lt 0 _ _ _ (by simp; norm_num)]
    simp
  have hpart4 :
      balancedPartition
        [((8 : Fin 17), 1000), (9, 600), (10, 100), (11, 99), (12, 60), (13, 59), (14, 58),
          (15, 57), (16, 25)] 4 =
        [[(8, 1000)], [(9, 600)], [(10, 100), (11, 99), (12, 60)],
          [(13, 59), (14, 58), (15, 57), (16, 25)]] := by
    rw [balancedPartition_head_singleton_of_lt 2 _ _ _ (by simp; norm_num)]
    rw [balancedPartition_head_singleton_of_lt 1 _ _ _ (by simp; norm_num)]
    rw [balancedPartition_two_three_prefix _ _ _ _ _
      (by simp only [listWeight_cons, listWeight_nil, add_zero]; norm_num)
      (by simp only [listWeight_cons, listWeight_nil, add_zero]; norm_num)
      (by simp only [listWeight_cons, listWeight_nil, add_zero]; norm_num)]
  have hpart5 :
      balancedPartition [((10 : Fin 17), 100), (11, 99), (12, 60)] 4 =
        [[(10, 100)], [(11, 99)], [(12, 60)], []] := by
    rw [balancedPartition_head_singleton_of_lt 2 _ _ _ (by simp; norm_num)]
    rw [balancedPartition_head_singleton_of_lt 1 _ _ _ (by simp; norm_num)]
    simp
  have hstep5 :
      sfcAux [((10 : Fin 17), 100), (11, 99), (12, 60)] 3 5 =
        SfcTree.node [.leaf 10, .leaf 11, .leaf 12, .empty] := by
    rw [sfcAux_cons_cons]
    simp only [show ¬ (3 ∣ 5) by decide, ↓reduceIte]
    exact (congrArg (fun ps ↦ SfcTree.node (ps.map (fun (s : List (Fin 17 × ℝ)) ↦ sfcAux s 3 6)))
      hpart5).trans
      (by simp only [List.map_cons, List.map_nil, sfcAux_singleton, sfcAux_nil]; rfl)
  have hstep4 :
      sfcAux [((8 : Fin 17), 1000), (9, 600), (10, 100), (11, 99), (12, 60), (13, 59), (14, 58),
        (15, 57), (16, 25)] 3 4 =
        SfcTree.node [.leaf 8, .leaf 9,
          SfcTree.node [.leaf 10, .leaf 11, .leaf 12, .empty],
          sfcAux [(13, 59), (14, 58), (15, 57), (16, 25)] 3 5] := by
    rw [sfcAux_cons_cons]
    simp only [show ¬ (3 ∣ 4) by decide, ↓reduceIte]
    exact (congrArg (fun ps ↦ SfcTree.node (ps.map (fun (s : List (Fin 17 × ℝ)) ↦ sfcAux s 3 5)))
      hpart4).trans
      (by simp only [List.map_cons, List.map_nil, sfcAux_singleton, hstep5]; rfl)
  have hstep3 :
      sfcAux [((6 : Fin 17), 10000), (7, 2000), (8, 1000), (9, 600), (10, 100), (11, 99), (12, 60),
        (13, 59), (14, 58), (15, 57), (16, 25)] 3 3 =
        SfcTree.node [.leaf 6, .leaf 7,
          SfcTree.node [.leaf 8, .leaf 9,
            SfcTree.node [.leaf 10, .leaf 11, .leaf 12, .empty],
            sfcAux [(13, 59), (14, 58), (15, 57), (16, 25)] 3 5]] := by
    rw [sfcAux_cons_cons]
    simp only [show (3 ∣ 3) by decide, ↓reduceIte]
    exact (congrArg (fun ps ↦ SfcTree.node (ps.map (fun (s : List (Fin 17 × ℝ)) ↦ sfcAux s 3 4)))
      hpart3).trans
      (by simp only [List.map_cons, List.map_nil, sfcAux_singleton, hstep4]; rfl)
  have hstep2 :
      sfcAux [((3 : Fin 17), 10000000), (4, 1000000), (5, 100000), (6, 10000), (7, 2000), (8, 1000),
        (9, 600), (10, 100), (11, 99), (12, 60), (13, 59), (14, 58), (15, 57),
        (16, 25)] 3 2 =
        SfcTree.node [.leaf 3, .leaf 4, .leaf 5,
          SfcTree.node [.leaf 6, .leaf 7,
            SfcTree.node [.leaf 8, .leaf 9,
              SfcTree.node [.leaf 10, .leaf 11, .leaf 12, .empty],
              sfcAux [(13, 59), (14, 58), (15, 57), (16, 25)] 3 5]]] := by
    rw [sfcAux_cons_cons]
    simp only [show ¬ (3 ∣ 2) by decide, ↓reduceIte]
    exact (congrArg (fun ps ↦ SfcTree.node (ps.map (fun (s : List (Fin 17 × ℝ)) ↦ sfcAux s 3 3)))
      hpart2).trans
      (by simp only [List.map_cons, List.map_nil, sfcAux_singleton, hstep3]; rfl)
  have htree :
      sfc counterexampleItems 3 =
        SfcTree.node [.leaf 0, .leaf 1, .leaf 2,
          SfcTree.node [.leaf 3, .leaf 4, .leaf 5,
            SfcTree.node [.leaf 6, .leaf 7,
              SfcTree.node [.leaf 8, .leaf 9,
                SfcTree.node [.leaf 10, .leaf 11, .leaf 12, .empty],
                sfcAux [(13, 59), (14, 58), (15, 57), (16, 25)] 3 5]]]] := by
    rw [sfc_def]
    have hstep1 :
        sfcAux counterexampleItems 3 1 =
          SfcTree.node ((balancedPartition counterexampleItems 4).map
            (fun s ↦ sfcAux s 3 2)) := by
      dsimp only [counterexampleItems]
      rw [sfcAux_cons_cons]
      simp [show ¬ (3 ∣ 1) by decide]
    rw [hstep1, hpart1]
    simp only [List.map_cons, List.map_nil, sfcAux_singleton]
    exact congrArg (fun t ↦ SfcTree.node [.leaf 0, .leaf 1, .leaf 2, t]) hstep2
  have hcw : (sfc counterexampleItems 3).codeword? 12 = some [3, 3, 2, 2, 2] := by
    rw [htree]
    simp only [SfcTree.codeword?_node_eq_some_iff, List.length_cons, List.length_nil]
    refine ⟨3, by decide, [3, 2, 2, 2], rfl, ?_, ?_⟩
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero, SfcTree.codeword?_node_eq_some_iff,
        List.length_cons, List.length_nil]
      refine ⟨3, by decide, [2, 2, 2], rfl, ?_, ?_⟩
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero,
          SfcTree.codeword?_node_eq_some_iff, List.length_cons, List.length_nil]
        refine ⟨2, by decide, [2, 2], rfl, ?_, ?_⟩
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero,
            SfcTree.codeword?_node_eq_some_iff, List.length_cons, List.length_nil]
          refine ⟨2, by decide, [2], rfl, ?_, ?_⟩
          · simp only [List.getElem_cons_succ, List.getElem_cons_zero,
              SfcTree.codeword?_node_eq_some_iff, List.length_cons, List.length_nil]
            refine ⟨2, by decide, [], rfl, ?_, ?_⟩
            · simp
            · intro j hj; interval_cases j <;> simp
          · intro j hj; interval_cases j <;> simp
        · intro j hj; interval_cases j <;> simp
      · intro j hj; interval_cases j <;> simp
    · intro j hj; interval_cases j <;> simp
  rw [sfcCoder_def, sfcRawCodeword_def, hcw]
  decide

/-- Full Algorithm 1 (`sfc`) erratum witness: on the strictly decreasing 17-symbol frequency
table `counterexampleItems` with `maxHl = 3` and `init = Nucleotide.A`, `sfcCoder` assigns
symbol `12` the codeword `[.G, .G, .C, .C, .C]`, which contains the maximal homopolymer
`[.C, .C, .C]` of length `3 = maxHl` spanning depths `dᵢ = 3` to `dⱼ = 6` — refuting the strict
left bound `k * 3 < 3` while satisfying the repaired bound `k * 3 ≤ 3 < (k + 1) * 3` at `k = 1`. -/
theorem sfcCoder_proposition1_strict_left_counterexample :
    (counterexampleItems.map Prod.fst).Nodup ∧
    (counterexampleItems.map Prod.snd).Pairwise (· > ·) ∧
    sfcCoder counterexampleItems 3 .A 12 = [.G, .G, .C, .C, .C] ∧
    IsMaximalHomopolymerSubword (sfcCoder counterexampleItems 3 .A 12) 3 6 ∧
    (6 - 3 = 3) ∧
    (∃! k : ℕ, k * 3 ≤ 3 ∧ 3 < (k + 1) * 3 ∧ k * 3 < 6 ∧ 6 ≤ (k + 1) * 3) ∧
    ¬ ∃ k : ℕ, k * 3 < 3 ∧ 3 < (k + 1) * 3 ∧ k * 3 < 6 ∧ 6 ≤ (k + 1) * 3 := by
  refine ⟨counterexampleItems_nodup_and_sorted.1, counterexampleItems_nodup_and_sorted.2,
    counterexampleItems_sfcCoder_12, ?_, rfl, ?_, ?_⟩
  · rw [counterexampleItems_sfcCoder_12, isMaximalHomopolymerSubword_def, isHomopolymerSubword_def]
    refine ⟨⟨by omega, by omega, by simp, .C, ?_⟩, Or.inr ?_, Or.inl rfl⟩
    · intro idx hidx hlo hhi
      interval_cases idx <;> simp
    · intro h1 h2
      simp
  · exact sfcCoder_homopolymer_interval counterexampleItems (by omega) .A 12
      (by
        rw [counterexampleItems_sfcCoder_12, isHomopolymerSubword_def]
        refine ⟨by omega, by omega, by simp, .C, ?_⟩
        intro idx hidx hlo hhi
        interval_cases idx <;> simp)
  · rintro ⟨k, hk1, hk2, _, _⟩
    omega

end Papers.arxiv_2203_09988
