module

public import Papers.arxiv_2203_08714.TreeAdjCert

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Dołęga, Jonathan Novak, "Procesi's
   Conjecture on the Formanek-Weingarten Function is False", arXiv:2203.08714,
   https://arxiv.org/abs/2203.08714, DOI: https://doi.org/10.5802/crmath.391. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Join--Cut Certificates for `d = 1` through `d = 10`

Kernel-verified join--cut evaluation of $M_\\alpha(1/d)$ and strict dictionary
monotonicity for all degrees $1 \le d \le 10$ (including Procesi's $d \le 8$ table).

## Main declarations

- `Papers.arxiv_2203_08714.procesiMonotoneAt_1`
- `Papers.arxiv_2203_08714.procesiMonotoneAt_2`
- `Papers.arxiv_2203_08714.procesiMonotoneAt_3`
- `Papers.arxiv_2203_08714.procesiMonotoneAt_4`
- `Papers.arxiv_2203_08714.procesiMonotoneAt_5`
- `Papers.arxiv_2203_08714.procesiMonotoneAt_6`
- `Papers.arxiv_2203_08714.procesiMonotoneAt_7`
- `Papers.arxiv_2203_08714.procesiMonotoneAt_8`
- `Papers.arxiv_2203_08714.procesiMonotoneAt_9`
- `Papers.arxiv_2203_08714.procesiMonotoneAt_10`

## Source correspondence

`main.tex` (`arXiv:2203.08714`):
- Section 1, Section 2 (`d = 6`), and Section 3 (`d ≤ 12`, lines 193--230 and 305--314):
  exact join--cut verification of Procesi's monotonicity inequality.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_08714

/-- Cleared common denominator for `M_α(1/1)` over `α : 1.Partition`. -/
@[expose] def certDenom_1 : ℕ := 1

/-- Integer prefix trie of scaled numerators `certDenom_1 * M_α(1/1)` on `1.Partition`. -/
@[expose] def certTrie_1 : PartTrie :=
    .node 0 [(1,.leaf 1)]

private def chain_1 : List (ℕ × PartTrie) :=
  [
    (1, certTrie_1)
  ]

private lemma joinCutChainOk_1 : joinCutChainOk 1 0 1 (.leaf 1) chain_1 = true := by rfl

/-- Positivity of `certDenom_1`. -/
theorem certDenom_1_pos : 0 < certDenom_1 := by decide

/-- Exact join--cut certification of `M_α(1/1)` for every `α : 1.Partition`. -/
theorem certTrie_1_sound : ∀ α : (1 : ℕ).Partition,
    ((certTrie_1.getInt (ascParts α) : ℚ) / (certDenom_1 : ℚ) : ℝ) =
      α.monotoneWalkSeries (1 / (1 : ℝ)) := by
  simpa using (joinCutTower_sound (d := 1) (D_out := certDenom_1) (t_out := certTrie_1)
    (by decide) chain_1 rfl rfl joinCutChainOk_1).2

/-- Procesi monotonicity holds at `d = 1`. -/
theorem procesiMonotoneAt_1 :
    ∀ α β : (1 : ℕ).Partition, ProcesiGT α β →
      β.monotoneWalkSeries (1 / (1 : ℝ)) < α.monotoneWalkSeries (1 / (1 : ℝ)) :=
  fun α β h ↦ absurd (Subsingleton.elim α β ▸ (procesiGT_def α β).mp h) (dictLT_irrefl _)
private def trie_2_1 : PartTrie :=
    .node 0 [(1,.leaf 1)]
/-- Cleared common denominator for `M_α(1/2)` over `α : 2.Partition`. -/
@[expose] def certDenom_2 : ℕ := 3

/-- Integer prefix trie of scaled numerators `certDenom_2 * M_α(1/2)` on `2.Partition`. -/
@[expose] def certTrie_2 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.leaf 4)]),(2,.leaf 2)]

private def chain_2 : List (ℕ × PartTrie) :=
  [
    (1, trie_2_1), (3, certTrie_2)
  ]

private lemma joinCutChainOk_2 : joinCutChainOk 2 0 1 (.leaf 1) chain_2 = true := by rfl

/-- Positivity of `certDenom_2`. -/
theorem certDenom_2_pos : 0 < certDenom_2 := by decide

/-- Exact join--cut certification of `M_α(1/2)` for every `α : 2.Partition`. -/
theorem certTrie_2_sound : ∀ α : (2 : ℕ).Partition,
    ((certTrie_2.getInt (ascParts α) : ℚ) / (certDenom_2 : ℚ) : ℝ) =
      α.monotoneWalkSeries (1 / (2 : ℝ)) :=
  (joinCutTower_sound (d := 2) (D_out := certDenom_2) (t_out := certTrie_2) (by decide)
    chain_2 rfl rfl joinCutChainOk_2).2

/-- Procesi monotonicity holds at `d = 2`. -/
theorem procesiMonotoneAt_2 :
    ∀ α β : (2 : ℕ).Partition, ProcesiGT α β →
      β.monotoneWalkSeries (1 / (2 : ℝ)) < α.monotoneWalkSeries (1 / (2 : ℝ)) :=
  procesi_lt_of_treeAdjAll certDenom_2_pos certTrie_2 certTrie_2_sound
    (by exact (rfl : (ascPartsTree 2).adjAll
      (fun a b ↦ decide (certTrie_2.getInt b < certTrie_2.getInt a)) = true))
private def trie_3_1 : PartTrie :=
    .node 0 [(1,.leaf 1)]
private def trie_3_2 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.leaf 9)]),(2,.leaf 3)]
/-- Cleared common denominator for `M_α(1/3)` over `α : 3.Partition`. -/
@[expose] def certDenom_3 : ℕ := 40

/-- Integer prefix trie of scaled numerators `certDenom_3 * M_α(1/3)` on `3.Partition`. -/
@[expose] def certTrie_3 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 63)]),(2,.leaf 27)]),(3,.leaf 18)]

private def chain_3 : List (ℕ × PartTrie) :=
  [
    (1, trie_3_1), (8, trie_3_2), (40, certTrie_3)
  ]

private lemma joinCutChainOk_3 : joinCutChainOk 3 0 1 (.leaf 1) chain_3 = true := by rfl

/-- Positivity of `certDenom_3`. -/
theorem certDenom_3_pos : 0 < certDenom_3 := by decide

/-- Exact join--cut certification of `M_α(1/3)` for every `α : 3.Partition`. -/
theorem certTrie_3_sound : ∀ α : (3 : ℕ).Partition,
    ((certTrie_3.getInt (ascParts α) : ℚ) / (certDenom_3 : ℚ) : ℝ) =
      α.monotoneWalkSeries (1 / (3 : ℝ)) :=
  (joinCutTower_sound (d := 3) (D_out := certDenom_3) (t_out := certTrie_3) (by decide)
    chain_3 rfl rfl joinCutChainOk_3).2

/-- Procesi monotonicity holds at `d = 3`. -/
theorem procesiMonotoneAt_3 :
    ∀ α β : (3 : ℕ).Partition, ProcesiGT α β →
      β.monotoneWalkSeries (1 / (3 : ℝ)) < α.monotoneWalkSeries (1 / (3 : ℝ)) :=
  procesi_lt_of_treeAdjAll certDenom_3_pos certTrie_3 certTrie_3_sound
    (by exact (rfl : (ascPartsTree 3).adjAll
      (fun a b ↦ decide (certTrie_3.getInt b < certTrie_3.getInt a)) = true))
private def trie_4_1 : PartTrie :=
    .node 0 [(1,.leaf 1)]
private def trie_4_2 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.leaf 16)]),(2,.leaf 4)]
private def trie_4_3 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 56)]),(2,.leaf 16)]),(3,.leaf 8)]
/-- Cleared common denominator for `M_α(1/4)` over `α : 4.Partition`. -/
@[expose] def certDenom_4 : ℕ := 315

/-- Integer prefix trie of scaled numerators `certDenom_4 * M_α(1/4)` on `4.Partition`. -/
@[expose] def certTrie_4 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 536)]),(2,.leaf 192)]),(3,
    .leaf 116)]),(2,.node 0 [(2,.leaf 88)]),(4,.leaf 80)]

private def chain_4 : List (ℕ × PartTrie) :=
  [
    (1, trie_4_1), (15, trie_4_2), (45, trie_4_3), (315, certTrie_4)
  ]

private lemma joinCutChainOk_4 : joinCutChainOk 4 0 1 (.leaf 1) chain_4 = true := by rfl

/-- Positivity of `certDenom_4`. -/
theorem certDenom_4_pos : 0 < certDenom_4 := by decide

/-- Exact join--cut certification of `M_α(1/4)` for every `α : 4.Partition`. -/
theorem certTrie_4_sound : ∀ α : (4 : ℕ).Partition,
    ((certTrie_4.getInt (ascParts α) : ℚ) / (certDenom_4 : ℚ) : ℝ) =
      α.monotoneWalkSeries (1 / (4 : ℝ)) :=
  (joinCutTower_sound (d := 4) (D_out := certDenom_4) (t_out := certTrie_4) (by decide)
    chain_4 rfl rfl joinCutChainOk_4).2

/-- Procesi monotonicity holds at `d = 4`. -/
theorem procesiMonotoneAt_4 :
    ∀ α β : (4 : ℕ).Partition, ProcesiGT α β →
      β.monotoneWalkSeries (1 / (4 : ℝ)) < α.monotoneWalkSeries (1 / (4 : ℝ)) :=
  procesi_lt_of_treeAdjAll certDenom_4_pos certTrie_4 certTrie_4_sound
    (by exact (rfl : (ascPartsTree 4).adjAll
      (fun a b ↦ decide (certTrie_4.getInt b < certTrie_4.getInt a)) = true))
private def trie_5_1 : PartTrie :=
    .node 0 [(1,.leaf 1)]
private def trie_5_2 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.leaf 25)]),(2,.leaf 5)]
private def trie_5_3 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 575)]),(2,.leaf 125)]),(3,.leaf 50)]
private def trie_5_4 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 10775)]),(2,.leaf 2625)]),(3,
    .leaf 1175)]),(2,.node 0 [(2,.leaf 775)]),(4,.leaf 625)]
/-- Cleared common denominator for `M_α(1/5)` over `α : 5.Partition`. -/
@[expose] def certDenom_5 : ℕ := 72576

/-- Integer prefix trie of scaled numerators `certDenom_5 * M_α(1/5)` on `5.Partition`. -/
@[expose] def certTrie_5 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 126875)]),(2,
    .leaf 37375)]),(3,.leaf 20000)]),(2,.node 0 [(2,.leaf 14375)]),(4,.leaf 12625)]),(2,
    .node 0 [(3,.leaf 9250)]),(5,.leaf 8750)]

private def chain_5 : List (ℕ × PartTrie) :=
  [
    (1, trie_5_1), (24, trie_5_2), (504, trie_5_3), (8064, trie_5_4), (72576, certTrie_5)
  ]

private lemma joinCutChainOk_5 : joinCutChainOk 5 0 1 (.leaf 1) chain_5 = true := by rfl

/-- Positivity of `certDenom_5`. -/
theorem certDenom_5_pos : 0 < certDenom_5 := by decide

/-- Exact join--cut certification of `M_α(1/5)` for every `α : 5.Partition`. -/
theorem certTrie_5_sound : ∀ α : (5 : ℕ).Partition,
    ((certTrie_5.getInt (ascParts α) : ℚ) / (certDenom_5 : ℚ) : ℝ) =
      α.monotoneWalkSeries (1 / (5 : ℝ)) :=
  (joinCutTower_sound (d := 5) (D_out := certDenom_5) (t_out := certTrie_5) (by decide)
    chain_5 rfl rfl joinCutChainOk_5).2

/-- Procesi monotonicity holds at `d = 5`. -/
theorem procesiMonotoneAt_5 :
    ∀ α β : (5 : ℕ).Partition, ProcesiGT α β →
      β.monotoneWalkSeries (1 / (5 : ℝ)) < α.monotoneWalkSeries (1 / (5 : ℝ)) :=
  procesi_lt_of_treeAdjAll certDenom_5_pos certTrie_5 certTrie_5_sound
    (by exact (rfl : (ascPartsTree 5).adjAll
      (fun a b ↦ decide (certTrie_5.getInt b < certTrie_5.getInt a)) = true))
private def trie_6_1 : PartTrie :=
    .node 0 [(1,.leaf 1)]
private def trie_6_2 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.leaf 36)]),(2,.leaf 6)]
private def trie_6_3 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 153)]),(2,.leaf 27)]),(3,.leaf 9)]
private def trie_6_4 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 338)]),(2,.leaf 64)]),(3,.leaf 23)]),
    (2,.node 0 [(2,.leaf 14)]),(4,.leaf 10)]
private def trie_6_5 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 981)]),(2,.leaf 204)]),(3,
    .leaf 81)]),(2,.node 0 [(2,.leaf 51)]),(4,.leaf 39)]),(2,.node 0 [(3,.leaf 24)]),(5,
    .leaf 21)]
/-- Cleared common denominator for `M_α(1/6)` over `α : 6.Partition`. -/
@[expose] def certDenom_6 : ℕ := 53900

/-- Integer prefix trie of scaled numerators `certDenom_6 * M_α(1/6)` on `6.Partition`. -/
@[expose] def certTrie_6 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 94572)]),(2,
    .leaf 22842)]),(3,.leaf 10620)]),(2,.node 0 [(2,.leaf 7188)]),(4,.leaf 6012)]),(2,
    .node 0 [(3,.leaf 4131)]),(5,.leaf 3822)]),(2,.node 0 [(2,.node 0 [(2,.leaf 3042)]),(4,
    .leaf 2766)]),(3,.node 0 [(3,.leaf 2700)]),(6,.leaf 2646)]

private def chain_6 : List (ℕ × PartTrie) :=
  [
    (1, trie_6_1), (35, trie_6_2), (140, trie_6_3), (280, trie_6_4), (700, trie_6_5), (53900,
     certTrie_6)
  ]

private lemma joinCutChainOk_6 : joinCutChainOk 6 0 1 (.leaf 1) chain_6 = true := by rfl

/-- Positivity of `certDenom_6`. -/
theorem certDenom_6_pos : 0 < certDenom_6 := by decide

/-- Exact join--cut certification of `M_α(1/6)` for every `α : 6.Partition`. -/
theorem certTrie_6_sound : ∀ α : (6 : ℕ).Partition,
    ((certTrie_6.getInt (ascParts α) : ℚ) / (certDenom_6 : ℚ) : ℝ) =
      α.monotoneWalkSeries (1 / (6 : ℝ)) :=
  (joinCutTower_sound (d := 6) (D_out := certDenom_6) (t_out := certTrie_6) (by decide)
    chain_6 rfl rfl joinCutChainOk_6).2

/-- Procesi monotonicity holds at `d = 6`. -/
theorem procesiMonotoneAt_6 :
    ∀ α β : (6 : ℕ).Partition, ProcesiGT α β →
      β.monotoneWalkSeries (1 / (6 : ℝ)) < α.monotoneWalkSeries (1 / (6 : ℝ)) :=
  procesi_lt_of_treeAdjAll certDenom_6_pos certTrie_6 certTrie_6_sound
    (by exact (rfl : (ascPartsTree 6).adjAll
      (fun a b ↦ decide (certTrie_6.getInt b < certTrie_6.getInt a)) = true))
private def trie_7_1 : PartTrie :=
    .node 0 [(1,.leaf 1)]
private def trie_7_2 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.leaf 49)]),(2,.leaf 7)]
private def trie_7_3 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 2303)]),(2,.leaf 343)]),(3,.leaf 98)]
private def trie_7_4 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 19747)]),(2,.leaf 3087)]),(3,
    .leaf 931)]),(2,.node 0 [(2,.leaf 539)]),(4,.leaf 343)]
private def trie_7_5 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 3599099)]),(2,
    .leaf 596477)]),(3,.leaf 192080)]),(2,.node 0 [(2,.leaf 112847)]),(4,.leaf 75803)]),(2,
    .node 0 [(3,.leaf 41846)]),(5,.leaf 33614)]
private def trie_7_6 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 198027277)]),
    (2,.leaf 35378735)]),(3,.leaf 12405967)]),(2,.node 0 [(2,.leaf 7474313)]),(4,
    .leaf 5361433)]),(2,.node 0 [(3,.leaf 3109295)]),(5,.leaf 2621892)]),(2,.node 0 [(2,
    .node 0 [(2,.leaf 1966419)]),(4,.leaf 1572655)]),(3,.node 0 [(3,.leaf 1493422)]),(6,
    .leaf 1411788)]
/-- Cleared common denominator for `M_α(1/7)` over `α : 7.Partition`. -/
@[expose] def certDenom_7 : ℕ := 1779148800

/-- Integer prefix trie of scaled numerators `certDenom_7 * M_α(1/7)` on `7.Partition`. -/
@[expose] def certTrie_7 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .leaf 3106757143)]),(2,.leaf 621136299)]),(3,.leaf 248239390)]),(2,.node 0 [(2,
    .leaf 158002607)]),(4,.leaf 123850783)]),(2,.node 0 [(3,.leaf 79060128)]),(5,
    .leaf 70824698)]),(2,.node 0 [(2,.node 0 [(2,.leaf 54807627)]),(4,.leaf 47883143)]),(3,
    .node 0 [(3,.leaf 46353706)]),(6,.leaf 44975532)]),(2,.node 0 [(2,.node 0 [(3,
    .leaf 34118210)]),(5,.leaf 32303054)]),(3,.node 0 [(4,.leaf 31429090)]),(7,.leaf 31059336)]

private def chain_7 : List (ℕ × PartTrie) :=
  [
    (1, trie_7_1), (48, trie_7_2), (2160, trie_7_3), (17280, trie_7_4), (2851200, trie_7_5),
     (136857600, trie_7_6), (1779148800, certTrie_7)
  ]

private lemma joinCutChainOk_7 : joinCutChainOk 7 0 1 (.leaf 1) chain_7 = true := by rfl

/-- Positivity of `certDenom_7`. -/
theorem certDenom_7_pos : 0 < certDenom_7 := by decide

/-- Exact join--cut certification of `M_α(1/7)` for every `α : 7.Partition`. -/
theorem certTrie_7_sound : ∀ α : (7 : ℕ).Partition,
    ((certTrie_7.getInt (ascParts α) : ℚ) / (certDenom_7 : ℚ) : ℝ) =
      α.monotoneWalkSeries (1 / (7 : ℝ)) :=
  (joinCutTower_sound (d := 7) (D_out := certDenom_7) (t_out := certTrie_7) (by decide)
    chain_7 rfl rfl joinCutChainOk_7).2

/-- Procesi monotonicity holds at `d = 7`. -/
theorem procesiMonotoneAt_7 :
    ∀ α β : (7 : ℕ).Partition, ProcesiGT α β →
      β.monotoneWalkSeries (1 / (7 : ℝ)) < α.monotoneWalkSeries (1 / (7 : ℝ)) :=
  procesi_lt_of_treeAdjAll certDenom_7_pos certTrie_7 certTrie_7_sound
    (by exact (rfl : (ascPartsTree 7).adjAll
      (fun a b ↦ decide (certTrie_7.getInt b < certTrie_7.getInt a)) = true))
private def trie_8_1 : PartTrie :=
    .node 0 [(1,.leaf 1)]
private def trie_8_2 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.leaf 64)]),(2,.leaf 8)]
private def trie_8_3 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 992)]),(2,.leaf 128)]),(3,.leaf 32)]
private def trie_8_4 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 11488)]),(2,.leaf 1536)]),(3,
    .leaf 400)]),(2,.node 0 [(2,.leaf 224)]),(4,.leaf 128)]
private def trie_8_5 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 185216)]),(2,
    .leaf 25792)]),(3,.leaf 7040)]),(2,.node 0 [(2,.leaf 3968)]),(4,.leaf 2368)]),(2,
    .node 0 [(3,.leaf 1216)]),(5,.leaf 896)]
private def trie_8_6 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 166933504)]),
    (2,.leaf 24386560)]),(3,.leaf 7039744)]),(2,.node 0 [(2,.leaf 4007936)]),(4,
    .leaf 2514944)]),(2,.node 0 [(3,.leaf 1323520)]),(5,.leaf 1016064)]),(2,.node 0 [(2,
    .node 0 [(2,.leaf 771072)]),(4,.leaf 540160)]),(3,.node 0 [(3,.leaf 500224)]),(6,
    .leaf 451584)]
private def trie_8_7 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .leaf 188895232)]),(2,.leaf 29282304)]),(3,.leaf 9072640)]),(2,.node 0 [(2,.leaf 5255168)]),
    (4,.leaf 3504128)]),(2,.node 0 [(3,.leaf 1916928)]),(5,.leaf 1544192)]),(2,.node 0 [(2,
    .node 0 [(2,.leaf 1155072)]),(4,.leaf 868352)]),(3,.node 0 [(3,.leaf 815104)]),(6,
    .leaf 755712)]),(2,.node 0 [(2,.node 0 [(3,.leaf 512000)]),(5,.leaf 446464)]),(3,
    .node 0 [(4,.leaf 419840)]),(7,.leaf 405504)]
/-- Cleared common denominator for `M_α(1/8)` over `α : 8.Partition`. -/
@[expose] def certDenom_8 : ℕ := 1915538625

/-- Integer prefix trie of scaled numerators `certDenom_8 * M_α(1/8)` on `8.Partition`. -/
@[expose] def certTrie_8 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .node 0 [(1,.leaf 3322974208)]),(2,.leaf 559480832)]),(3,.leaf 192145408)]),(2,.node 0 [(2,
    .leaf 115535872)]),(4,.leaf 83640320)]),(2,.node 0 [(3,.leaf 49381376)]),(5,
    .leaf 42323968)]),(2,.node 0 [(2,.node 0 [(2,.leaf 32047104)]),(4,.leaf 26443776)]),(3,
    .node 0 [(3,.leaf 25311232)]),(6,.leaf 24182784)]),(2,.node 0 [(2,.node 0 [(3,
    .leaf 17532928)]),(5,.leaf 16187392)]),(3,.node 0 [(4,.leaf 15589376)]),(7,
    .leaf 15307776)]),(2,.node 0 [(2,.node 0 [(2,.node 0 [(2,.leaf 12570624)]),(4,
    .leaf 11419648)]),(3,.node 0 [(3,.leaf 11141120)]),(6,.leaf 10930176)]),(3,.node 0 [(5,
    .leaf 10636288)]),(4,.node 0 [(4,.leaf 10596352)]),(8,.leaf 10543104)]

private def chain_8 : List (ℕ × PartTrie) :=
  [
    (1, trie_8_1), (63, trie_8_2), (945, trie_8_3), (10395, trie_8_4), (155925, trie_8_5),
     (127702575, trie_8_6), (127702575, trie_8_7), (1915538625, certTrie_8)
  ]

private lemma joinCutChainOk_8 : joinCutChainOk 8 0 1 (.leaf 1) chain_8 = true := by rfl

/-- Positivity of `certDenom_8`. -/
theorem certDenom_8_pos : 0 < certDenom_8 := by decide

/-- Exact join--cut certification of `M_α(1/8)` for every `α : 8.Partition`. -/
theorem certTrie_8_sound : ∀ α : (8 : ℕ).Partition,
    ((certTrie_8.getInt (ascParts α) : ℚ) / (certDenom_8 : ℚ) : ℝ) =
      α.monotoneWalkSeries (1 / (8 : ℝ)) :=
  (joinCutTower_sound (d := 8) (D_out := certDenom_8) (t_out := certTrie_8) (by decide)
    chain_8 rfl rfl joinCutChainOk_8).2

/-- Procesi monotonicity holds at `d = 8`. -/
theorem procesiMonotoneAt_8 :
    ∀ α β : (8 : ℕ).Partition, ProcesiGT α β →
      β.monotoneWalkSeries (1 / (8 : ℝ)) < α.monotoneWalkSeries (1 / (8 : ℝ)) :=
  procesi_lt_of_treeAdjAll certDenom_8_pos certTrie_8 certTrie_8_sound
    (by exact (rfl : (ascPartsTree 8).adjAll
      (fun a b ↦ decide (certTrie_8.getInt b < certTrie_8.getInt a)) = true))
private def trie_9_1 : PartTrie :=
    .node 0 [(1,.leaf 1)]
private def trie_9_2 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.leaf 81)]),(2,.leaf 9)]
private def trie_9_3 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 6399)]),(2,.leaf 729)]),(3,.leaf 162)]
private def trie_9_4 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 53271)]),(2,.leaf 6237)]),(3,
    .leaf 1431)]),(2,.node 0 [(2,.leaf 783)]),(4,.leaf 405)]
private def trie_9_5 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 3658851)]),(2,
    .leaf 441531)]),(3,.leaf 104976)]),(2,.node 0 [(2,.leaf 57591)]),(4,.leaf 30861)]),(2,
    .node 0 [(3,.leaf 15066)]),(5,.leaf 10206)]
private def trie_9_6 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 62904681)]),
    (2,.leaf 7853517)]),(3,.leaf 1944243)]),(2,.node 0 [(2,.leaf 1070901)]),(4,.leaf 597051)]),
    (2,.node 0 [(3,.leaf 295245)]),(5,.leaf 207036)]),(2,.node 0 [(2,.node 0 [(2,
    .leaf 164025)]),(4,.leaf 101331)]),(3,.node 0 [(3,.leaf 91854)]),(6,.leaf 78732)]
private def trie_9_7 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .leaf 2410281765)]),(2,.leaf 312926895)]),(3,.leaf 81212058)]),(2,.node 0 [(2,
    .leaf 45015021)]),(4,.leaf 26263683)]),(2,.node 0 [(3,.leaf 13226976)]),(5,.leaf 9644670)]),
    (2,.node 0 [(2,.node 0 [(2,.leaf 7446735)]),(4,.leaf 4861701)]),(3,.node 0 [(3,
    .leaf 4448358)]),(6,.leaf 3910356)]),(2,.node 0 [(2,.node 0 [(3,.leaf 2558790)]),(5,
    .leaf 2033910)]),(3,.node 0 [(4,.leaf 1850202)]),(7,.leaf 1732104)]
private def trie_9_8 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .node 0 [(1,.leaf 474409409085)]),(2,.leaf 64542623715)]),(3,.leaf 17745700725)]),(2,
    .node 0 [(2,.leaf 9943202061)]),(4,.leaf 6125211819)]),(2,.node 0 [(3,.leaf 3173942799)]),
    (5,.leaf 2423075715)]),(2,.node 0 [(2,.node 0 [(2,.leaf 1829751363)]),(4,
    .leaf 1277643213)]),(3,.node 0 [(3,.leaf 1183519107)]),(6,.leaf 1069790733)]),(2,
    .node 0 [(2,.node 0 [(3,.leaf 706993677)]),(5,.leaf 590785245)]),(3,.node 0 [(4,
    .leaf 547207083)]),(7,.leaf 521579817)]),(2,.node 0 [(2,.node 0 [(2,.node 0 [(2,
    .leaf 430171965)]),(4,.leaf 340299387)]),(3,.node 0 [(3,.leaf 322230393)]),(6,
    .leaf 304633791)]),(3,.node 0 [(5,.leaf 286092405)]),(4,.node 0 [(4,.leaf 283258053)]),(8,
    .leaf 278652231)]
/-- Cleared common denominator for `M_α(1/9)` over `α : 9.Partition`. -/
@[expose] def certDenom_9 : ℕ := 5367025664000

/-- Integer prefix trie of scaled numerators `certDenom_9 * M_α(1/9)` on `9.Partition`. -/
@[expose] def certTrie_9 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .node 0 [(1,.node 0 [(1,.leaf 9254058010965)]),(2,.leaf 1337735313585)]),(3,
    .leaf 397937115900)]),(2,.node 0 [(2,.leaf 228120360345)]),(4,.leaf 150993902655)]),(2,
    .node 0 [(3,.leaf 82672024842)]),(5,.leaf 66990106350)]),(2,.node 0 [(2,.node 0 [(2,
    .leaf 50271307101)]),(4,.leaf 38456822547)]),(3,.node 0 [(3,.leaf 36285197157)]),(6,
    .leaf 33894775539)]),(2,.node 0 [(2,.node 0 [(3,.leaf 23498037792)]),(5,
    .leaf 20902165020)]),(3,.node 0 [(4,.leaf 19846132704)]),(7,.leaf 19291308300)]),(2,
    .node 0 [(2,.node 0 [(2,.node 0 [(2,.leaf 15750789309)]),(4,.leaf 13665532923)]),(3,
    .node 0 [(3,.leaf 13205777409)]),(6,.leaf 12813573951)]),(3,.node 0 [(5,
    .leaf 12336418665)]),(4,.node 0 [(4,.leaf 12268158021)]),(8,.leaf 12167814087)]),(2,
    .node 0 [(2,.node 0 [(2,.node 0 [(3,.leaf 9492599142)]),(5,.leaf 8988635610)]),(3,
    .node 0 [(4,.leaf 8742361914)]),(7,.leaf 8645364090)]),(3,.node 0 [(3,.node 0 [(3,
    .leaf 8548287534)]),(6,.leaf 8420505498)]),(4,.node 0 [(5,.leaf 8384367510)]),(9,
    .leaf 8359566930)]

private def chain_9 : List (ℕ × PartTrie) :=
  [
    (1, trie_9_1), (80, trie_9_2), (6160, trie_9_3), (49280, trie_9_4), (3203200, trie_9_5),
     (51251200, trie_9_6), (1793792000, trie_9_7), (315707392000, trie_9_8), (5367025664000,
     certTrie_9)
  ]

private lemma joinCutChainOk_9 : joinCutChainOk 9 0 1 (.leaf 1) chain_9 = true := by rfl

/-- Positivity of `certDenom_9`. -/
theorem certDenom_9_pos : 0 < certDenom_9 := by decide

/-- Exact join--cut certification of `M_α(1/9)` for every `α : 9.Partition`. -/
theorem certTrie_9_sound : ∀ α : (9 : ℕ).Partition,
    ((certTrie_9.getInt (ascParts α) : ℚ) / (certDenom_9 : ℚ) : ℝ) =
      α.monotoneWalkSeries (1 / (9 : ℝ)) :=
  (joinCutTower_sound (d := 9) (D_out := certDenom_9) (t_out := certTrie_9) (by decide)
    chain_9 rfl rfl joinCutChainOk_9).2

/-- Procesi monotonicity holds at `d = 9`. -/
theorem procesiMonotoneAt_9 :
    ∀ α β : (9 : ℕ).Partition, ProcesiGT α β →
      β.monotoneWalkSeries (1 / (9 : ℝ)) < α.monotoneWalkSeries (1 / (9 : ℝ)) :=
  procesi_lt_of_treeAdjAll certDenom_9_pos certTrie_9 certTrie_9_sound
    (by exact (rfl : (ascPartsTree 9).adjAll
      (fun a b ↦ decide (certTrie_9.getInt b < certTrie_9.getInt a)) = true))
private def trie_10_1 : PartTrie :=
    .node 0 [(1,.leaf 1)]
private def trie_10_2 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.leaf 100)]),(2,.leaf 10)]
private def trie_10_3 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 1225)]),(2,.leaf 125)]),(3,.leaf 25)]
private def trie_10_4 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 230150)]),(2,.leaf 24000)]),(3,
    .leaf 4925)]),(2,.node 0 [(2,.leaf 2650)]),(4,.leaf 1250)]
private def trie_10_5 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 360625)]),(2,
    .leaf 38500)]),(3,.leaf 8125)]),(2,.node 0 [(2,.leaf 4375)]),(4,.leaf 2125)]),(2,
    .node 0 [(3,.leaf 1000)]),(5,.leaf 625)]
private def trie_10_6 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 37770500)]),
    (2,.leaf 4137250)]),(3,.leaf 900500)]),(2,.node 0 [(2,.leaf 485500)]),(4,.leaf 243500)]),(2,
    .node 0 [(3,.leaf 115375)]),(5,.leaf 74250)]),(2,.node 0 [(2,.node 0 [(2,.leaf 62250)]),(4,
    .leaf 34250)]),(3,.node 0 [(3,.leaf 30500)]),(6,.leaf 24750)]
private def trie_10_7 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .leaf 2268540625)]),(2,.leaf 255654375)]),(3,.leaf 57600625)]),(2,.node 0 [(2,
    .leaf 31120625)]),(4,.leaf 16174375)]),(2,.node 0 [(3,.leaf 7734375)]),(5,.leaf 5140625)]),
    (2,.node 0 [(2,.node 0 [(2,.leaf 4194375)]),(4,.leaf 2410625)]),(3,.node 0 [(3,
    .leaf 2160625)]),(6,.leaf 1794375)]),(2,.node 0 [(2,.node 0 [(3,.leaf 1180625)]),(5,
    .leaf 854375)]),(3,.node 0 [(4,.leaf 754375)]),(7,.leaf 680625)]
private def trie_10_8 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .node 0 [(1,.leaf 503821056250)]),(2,.leaf 58626812500)]),(3,.leaf 13741178125)]),(2,
    .node 0 [(2,.leaf 7450168750)]),(4,.leaf 4031631250)]),(2,.node 0 [(3,.leaf 1952903125)]),
    (5,.leaf 1345946875)]),(2,.node 0 [(2,.node 0 [(2,.leaf 1068000000)]),(4,.leaf 645600000)]),
    (3,.node 0 [(3,.leaf 583337500)]),(6,.leaf 496800000)]),(2,.node 0 [(2,.node 0 [(3,
    .leaf 323715625)]),(5,.leaf 244296875)]),(3,.node 0 [(4,.leaf 218584375)]),(7,
    .leaf 200784375)]),(2,.node 0 [(2,.node 0 [(2,.node 0 [(2,.leaf 181181250)]),(4,
    .leaf 123968750)]),(3,.node 0 [(3,.leaf 114193750)]),(6,.leaf 102768750)]),(3,.node 0 [(5,
    .leaf 93100000)]),(4,.node 0 [(4,.leaf 91506250)]),(8,.leaf 88481250)]
private def trie_10_9 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .node 0 [(1,.node 0 [(1,.leaf 836550884375)]),(2,.leaf 101024125000)]),(3,
    .leaf 24812909375)]),(2,.node 0 [(2,.leaf 13535540625)]),(4,.leaf 7680140625)]),(2,
    .node 0 [(3,.leaf 3794200000)]),(5,.leaf 2728009375)]),(2,.node 0 [(2,.node 0 [(2,
    .leaf 2106518750)]),(4,.leaf 1353725000)]),(3,.node 0 [(3,.leaf 1236265625)]),(6,
    .leaf 1082853125)]),(2,.node 0 [(2,.node 0 [(3,.leaf 704915625)]),(5,.leaf 558875000)]),(3,
    .node 0 [(4,.leaf 508565625)]),(7,.leaf 476265625)]),(2,.node 0 [(2,.node 0 [(2,.node 0 [(2,
    .leaf 407846875)]),(4,.leaf 300309375)]),(3,.node 0 [(3,.leaf 280600000)]),(6,
    .leaf 259468750)]),(3,.node 0 [(5,.leaf 239706250)]),(4,.node 0 [(4,.leaf 236571875)]),(8,
    .leaf 231034375)]),(2,.node 0 [(2,.node 0 [(2,.node 0 [(3,.leaf 170093750)]),(5,
    .leaf 147540625)]),(3,.node 0 [(4,.leaf 138350000)]),(7,.leaf 133650000)]),(3,.node 0 [(3,
    .node 0 [(3,.leaf 131496875)]),(6,.leaf 125628125)]),(4,.node 0 [(5,.leaf 124140625)]),(9,
    .leaf 122890625)]
/-- Cleared common denominator for `M_α(1/10)` over `α : 10.Partition`. -/
@[expose] def certDenom_10 : ℕ := 135900385612992

/-- Integer prefix trie of scaled numerators `certDenom_10 * M_α(1/10)` on `10.Partition`. -/
@[expose] def certTrie_10 : PartTrie :=
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,.node 0 [(1,
    .node 0 [(1,.node 0 [(1,.node 0 [(1,.leaf 233142054687500)]),(2,.leaf 29459984718750)]),(3,
    .leaf 7682224062500)]),(2,.node 0 [(2,.leaf 4243687187500)]),(4,.leaf 2557467312500)]),(2,
    .node 0 [(3,.leaf 1310325421875)]),(5,.leaf 994422968750)]),(2,.node 0 [(2,.node 0 [(2,
    .leaf 752556968750)]),(4,.leaf 525406781250)]),(3,.node 0 [(3,.leaf 487552250000)]),(6,
    .leaf 441728843750)]),(2,.node 0 [(2,.node 0 [(3,.leaf 295063843750)]),(5,
    .leaf 249350578125)]),(3,.node 0 [(4,.leaf 232421281250)]),(7,.leaf 222519171875)]),(2,
    .node 0 [(2,.node 0 [(2,.node 0 [(2,.leaf 184028437500)]),(4,.leaf 149374062500)]),(3,
    .node 0 [(3,.leaf 142472906250)]),(6,.leaf 135842062500)]),(3,.node 0 [(5,
    .leaf 128828984375)]),(4,.node 0 [(4,.leaf 127774187500)]),(8,.leaf 126063437500)]),(2,
    .node 0 [(2,.node 0 [(2,.node 0 [(3,.leaf 95741515625)]),(5,.leaf 88108125000)]),(3,
    .node 0 [(4,.leaf 84708609375)]),(7,.leaf 83185781250)]),(3,.node 0 [(3,.node 0 [(3,
    .leaf 82101453125)]),(6,.leaf 80155578125)]),(4,.node 0 [(5,.leaf 79635750000)]),(9,
    .leaf 79239875000)]),(2,.node 0 [(2,.node 0 [(2,.node 0 [(2,.node 0 [(2,
    .leaf 66970468750)]),(4,.leaf 60709531250)]),(3,.node 0 [(3,.leaf 59192500000)]),(6,
    .leaf 58106968750)]),(3,.node 0 [(5,.leaf 56530265625)]),(4,.node 0 [(4,
    .leaf 56323343750)]),(8,.leaf 56060468750)]),(3,.node 0 [(3,.node 0 [(4,
    .leaf 55135250000)]),(7,.leaf 54659515625)]),(4,.node 0 [(6,.leaf 54432406250)]),(5,
    .node 0 [(5,.leaf 54392031250)]),(10,.leaf 54317656250)]

private def chain_10 : List (ℕ × PartTrie) :=
  [
    (1, trie_10_1), (99, trie_10_2), (1188, trie_10_3), (216216, trie_10_4), (324324,
     trie_10_5), (32108076, trie_10_6), (1798052256, trie_10_7), (366802660224, trie_10_8),
     (550203990336, trie_10_9), (135900385612992, certTrie_10)
  ]

private lemma joinCutChainOk_10 : joinCutChainOk 10 0 1 (.leaf 1) chain_10 = true := by rfl

/-- Positivity of `certDenom_10`. -/
theorem certDenom_10_pos : 0 < certDenom_10 := by decide

/-- Exact join--cut certification of `M_α(1/10)` for every `α : 10.Partition`. -/
theorem certTrie_10_sound : ∀ α : (10 : ℕ).Partition,
    ((certTrie_10.getInt (ascParts α) : ℚ) / (certDenom_10 : ℚ) : ℝ) =
      α.monotoneWalkSeries (1 / (10 : ℝ)) :=
  (joinCutTower_sound (d := 10) (D_out := certDenom_10) (t_out := certTrie_10) (by decide)
    chain_10 rfl rfl joinCutChainOk_10).2

/-- Procesi monotonicity holds at `d = 10`. -/
theorem procesiMonotoneAt_10 :
    ∀ α β : (10 : ℕ).Partition, ProcesiGT α β →
      β.monotoneWalkSeries (1 / (10 : ℝ)) < α.monotoneWalkSeries (1 / (10 : ℝ)) :=
  procesi_lt_of_treeAdjAll certDenom_10_pos certTrie_10 certTrie_10_sound
    (by exact (rfl : (ascPartsTree 10).adjAll
      (fun a b ↦ decide (certTrie_10.getInt b < certTrie_10.getInt a)) = true))

end Papers.arxiv_2203_08714
