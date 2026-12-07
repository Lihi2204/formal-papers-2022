module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Xu, Zixiang Xu, Gennian Ge, Min-Qian
   Liu, "A generic framework for coded caching and distributed computation schemes",
   arXiv:2209.04647 (v1), https://arxiv.org/abs/2209.04647. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04647.RainbowCaching

/-!
# Application of the Generalized Rainbow Framework to MapReduce Distributed Computing

This module formalizes Section VI of Min Xu, Zixiang Xu, Gennian Ge, and
Min-Qian Liu, *"A generic framework for coded caching and distributed computation schemes"*
(`arXiv:2209.04647v1`), under standard Lean axioms:

1. **Generalized rainbow MapReduce distributed computing framework**
   (Section VI, Definition VI.1, lines 640--654):
   - Map phase: work node $a \in \mathcal{A}$ stores files
     $\{W_b : a \biguplus b \notin \hat{\mathcal{C}}\}$ (`G.cachedPackets a`) and computes the
     intermediate values on those files;
   - Shuffle phase (`SingleNodeShuffleDecomposition G P σ`): the rainbow MDS broadcast vector
     $P \cdot V = P \cdot (v_{c_1}, \dots, v_{c_{|\Phi|}})^T$ (`G.mdsBroadcast P id v`) is
     decomposed as a linear combination of $m' = |\sigma|$ messages $v_1, \dots, v_{m'}$
     (`shuffleMsg`), where each message $v_s$ is supported exclusively on files stored by a single
     work node `sender s` (`shuffleMsg_congr_of_cached`);
   - Reduce phase (`eq_intermediateValue_of_shuffleMsg_eq`): from the $m'$ single-node shuffle
     messages and work node $a$'s locally mapped files, work node $a$ uniquely recovers all
     intermediate values $v_{a, b}$ for every $b \in \mathcal{B}$.
2. **Illustrative $(K = N = Q = 4, r = 2)$ distributed computing scheme**
   (Section VI, Example VI.1, lines 603--623, and Remarks VI.1--VI.2,
   lines 625--637):
   - Verification of the map storage (`example61_map_storage`), the 4 color groups of line 613
     (`example61_color_groups`), the 4 single-node shuffle messages of lines 617--620, and the
     partition of the 3 coded-caching broadcasts of Remark VI.2 (lines 632--634) into single-node
     pieces (`example61Decomposition`);
   - Verification of full intermediate-value recovery (`example61_recover_intermediateValue`) and
     optimal communication load $L = 4 / 16 = 1 / 4 = L^*(4, 2) < 1 / 2$ with
     $N = 4 < \binom{4}{2} = 6$ (`example61_loads_and_optimality`).
3. **General $n \ge 5$ cyclic-interval distributed computing family**
   (Section VI, Example VI.2, lines 658--675, and Remark VI.3, lines 677--679):
   - Cyclic interval files $[i : i + n - 3] \bmod n$ (`cyclicIntervalPacket`), colored
     $(n - 1)$-intervals $[c : c + n - 2] \bmod n$ (`cyclicColoredInterval`), explicit element
     coloring (`example62ElementColor`), and general rainbow scheme `example62Scheme n` on
     $\mathrm{Fin}\ n$;
   - The $(n - 1) \times n$ bidiagonal matrix $P$ (`example62BidiagonalMatrix`) and the proof that
     every subset of at most $n - 1$ columns of $P$ is linearly independent for all $n \ge 1$ over
     any commutative ring (`isMDSDeliveryMatrix_example62BidiagonalMatrix`);
   - Proof for all $n \ge 5$ that `example62Scheme n` is a rainbow coloring
     (`example62_isRainbowColoring`) with $|\Phi| = n$ active colors
     (`example62_activeColors_card`), local color count $m(a, b) = 3$ for every uncached pair
     (`example62_localColorCount_eq_three`), delivery count $m = n - 1$
     (`example62_deliveryCount_eq`), and computation load $r = n - 2$
     (`example62_computationLoad`);
   - Proof for all $n \ge 5$ that work node $i + 2 \pmod n$ stores all three files
     $B_i, B_{i+1}, B_{i+2}$ supporting color classes $[i : i + n - 2]$ and
     $[i + 1 : i + n - 1]$ (`example62_relayNode_stores_row_files`), yielding the general
     single-node shuffle decomposition `example62Decomposition n hn` with $m' = n - 1 < n = |\Phi|$
     transmissions, full reduce-phase recovery (`example62_recover_intermediateValue`), and
     communication load $L = (n - 1) / n^2$ (`example62_loads`);
   - Counterexample (`example62_node_succ_not_mem_packet`) showing that work node $i + 1 \pmod n$
     does not store file $B_{i + 2 \bmod n}$ for any $n \ge 5$ and $i : \mathrm{Fin}\ (n - 1)$
     (resolving the one-character typo "$i + 1$" for "$i + 2$" on line 672);
   - Concrete $n = 5$ verification of $m(a, b) = 3$, $m = 4$, and full single-node shuffle
     decomposition (`example62Scheme5`, `example62_n5_localColorCount_eq_three`,
     `example62Decomposition5`).

## Main declarations

- `Papers.«arxiv-2209.04647».SingleNodeShuffleDecomposition`,
  `Papers.«arxiv-2209.04647».SingleNodeShuffleDecomposition.shuffleMsg`,
  `Papers.«arxiv-2209.04647».SingleNodeShuffleDecomposition.shuffleMsg_congr_of_cached`,
  `Papers.«arxiv-2209.04647».SingleNodeShuffleDecomposition.recon_shuffleMsg_eq_mdsBroadcast`,
  `Papers.«arxiv-2209.04647».SingleNodeShuffleDecomposition.eq_intermediateValue_of_shuffleMsg_eq`,
  `Papers.«arxiv-2209.04647».dvd_of_balancedOwner`,
  `Papers.«arxiv-2209.04647».batchedShuffleMsg`,
  `Papers.«arxiv-2209.04647».batchedShuffleMsg_congr_of_cached`,
  `Papers.«arxiv-2209.04647».eq_intermediateValue_of_batchedShuffleMsg_eq`,
  `Papers.«arxiv-2209.04647».evalFunction_eq_of_batchedShuffleMsg_eq`,
  `Papers.«arxiv-2209.04647».batchedCommunicationLoad_eq`
- `Papers.«arxiv-2209.04647».example61_map_storage`,
  `Papers.«arxiv-2209.04647».example61_color_groups`,
  `Papers.«arxiv-2209.04647».example61Decomposition`,
  `Papers.«arxiv-2209.04647».example61_recover_intermediateValue`,
  `Papers.«arxiv-2209.04647».example61_loads_and_optimality`
- `Papers.«arxiv-2209.04647».cyclicIntervalPacket`,
  `Papers.«arxiv-2209.04647».cyclicColoredInterval`,
  `Papers.«arxiv-2209.04647».example62BidiagonalMatrix`,
  `Papers.«arxiv-2209.04647».isMDSDeliveryMatrix_example62BidiagonalMatrix`,
  `Papers.«arxiv-2209.04647».example62_relayNode_stores_row_files`,
  `Papers.«arxiv-2209.04647».example62_loads`,
  `Papers.«arxiv-2209.04647».example62ColoredSet`,
  `Papers.«arxiv-2209.04647».example62ElementColor`,
  `Papers.«arxiv-2209.04647».example62Scheme`,
  `Papers.«arxiv-2209.04647».example62_isRainbowColoring`,
  `Papers.«arxiv-2209.04647».example62_activeColors_card`,
  `Papers.«arxiv-2209.04647».example62_localColorCount_eq_three`,
  `Papers.«arxiv-2209.04647».example62_deliveryCount_eq`,
  `Papers.«arxiv-2209.04647».example62_computationLoad`,
  `Papers.«arxiv-2209.04647».example62Decomposition`,
  `Papers.«arxiv-2209.04647».example62_recover_intermediateValue`,
  `Papers.«arxiv-2209.04647».example62_node_succ_not_mem_packet`,
  `Papers.«arxiv-2209.04647».example62Scheme5`,
  `Papers.«arxiv-2209.04647».example62_n5_localColorCount_eq_three`,
  `Papers.«arxiv-2209.04647».example62_n5_localChromaticNumber_lt_deliveryCount`,
  `Papers.«arxiv-2209.04647».example62Decomposition5`

## Source correspondence

- `main.tex` (`arXiv:2209.04647v1`):
  - Definition VI.1 (lines 640--654):
    `SingleNodeShuffleDecomposition`, `SingleNodeShuffleDecomposition.shuffleMsg`,
    `SingleNodeShuffleDecomposition.shuffleMsg_congr_of_cached`,
    `SingleNodeShuffleDecomposition.eq_intermediateValue_of_shuffleMsg_eq`,
    `dvd_of_balancedOwner`, `batchedShuffleMsg`, `batchedShuffleMsg_congr_of_cached`,
    `eq_intermediateValue_of_batchedShuffleMsg_eq`, `evalFunction_eq_of_batchedShuffleMsg_eq`,
    `batchedCommunicationLoad_eq`.
  - Example VI.1 (lines 603--623) & Remarks VI.1--VI.2 (lines 625--637):
    `example61_map_storage`, `example61_color_groups`, `example61Decomposition`,
    `example61_recover_intermediateValue`, `example61_loads_and_optimality`.
  - Example VI.2 (lines 658--675) & Remark VI.3 (lines 677--679):
    `cyclicIntervalPacket`, `cyclicColoredInterval`, `example62BidiagonalMatrix`,
    `isMDSDeliveryMatrix_example62BidiagonalMatrix`, `example62_relayNode_stores_row_files`,
    `example62_loads`, `example62ColoredSet`, `example62ElementColor`, `example62Scheme`,
    `example62_isRainbowColoring`, `example62_activeColors_card`,
    `example62_localColorCount_eq_three`, `example62_deliveryCount_eq`,
    `example62_computationLoad`, `example62Decomposition`,
    `example62_recover_intermediateValue`, `example62_node_succ_not_mem_packet`,
    `example62Scheme5`, `example62_n5_localColorCount_eq_three`,
    `example62_n5_localChromaticNumber_lt_deliveryCount`, `example62Decomposition5`.
-/

public section

namespace Papers.arxiv_2209_04647

open Finset Matrix

/-! ### 1. Generalized Rainbow MapReduce Distributed Computing Framework (Definition VI.1) -/

section MapReduceFramework

variable {𝒜 ℬ 𝒰 κ ρ F : Type*} [DecidableEq 𝒰]
  [Fintype 𝒜] [Fintype ℬ] [Fintype κ] [DecidableEq κ]

/-- **Definition VI.1 (lines 640--654)**:
A **single-node shuffle decomposition** of the rainbow MDS broadcast vector
`P · V = G.mdsBroadcast P id v` into `m' = Fintype.card σ` shuffle messages `v₁, ..., v_{m'}`
over an arbitrary semiring `F` (which directly lifts to any `K ∣ Q` balanced assignment `𝒬_a` of
size `Q / K` via `batchedShuffleMsg` / `evalFunction_eq_of_batchedShuffleMsg_eq`, or by taking `F`
to be a product ring `Fin (Q / K) → F₀`):
- each shuffle message `s : σ` is transmitted by a single work node `sender s : 𝒜`
  (line 651: "each `v_i` can be contained in one work node `i`");
- `coeff s a b` gives the linear-combination weight of intermediate value `v_{a, b}` in message
  `v_s`, supported exclusively on files `b ∈ G.cachedPackets (sender s)` stored by `sender s` in the
  map phase (line 644);
- `recon r s` gives the linear combination reconstructing row `r` of `P · V` from the `m'`
  transmitted messages `v₁, ..., v_{m'}` (lines 648--651). -/
structure SingleNodeShuffleDecomposition [Semiring F]
    (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) (P : Matrix ρ κ F) (σ : Type*) [Fintype σ] where
  /-- The work node transmitting shuffle message `s : σ`. -/
  sender : σ → 𝒜
  /-- Coefficient of intermediate value `v_{a, b}` in shuffle message `s : σ`. -/
  coeff : σ → 𝒜 → ℬ → F
  /-- Linear reconstruction weights recovering each row `r : ρ` of `P · V` from the shuffle
  messages. -/
  recon : ρ → σ → F
  /-- Every nonzero term in shuffle message `s` references a file `b` stored by `sender s` in the
  map phase (`G.op (sender s) b ∉ G.coloredSet`). -/
  supp_subset_cached :
    ∀ (s : σ) (a : 𝒜) (b : ℬ), coeff s a b ≠ 0 → b ∈ G.cachedPackets (sender s)
  /-- Row `r` of the rainbow MDS delivery `P · V` is reconstructed as the `recon r`-linear
  combination of the `m'` single-node shuffle messages. -/
  recon_eq_mdsBroadcast :
    ∀ (v : 𝒜 → ℬ → F) (r : ρ),
      ∑ s : σ, recon r s * (∑ a : 𝒜, ∑ b : ℬ, coeff s a b * v a b) =
        G.mdsBroadcast P id v r

namespace SingleNodeShuffleDecomposition

variable {σ : Type*} [Fintype σ]

/-- The `s`-th single-node shuffle message `v_s = ∑_{a, b} coeff s a b * v a b` transmitted by
work node `D.sender s` during the shuffle phase (Definition VI.1(2), line 651). -/
@[expose] def shuffleMsg [Semiring F] {G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ} {P : Matrix ρ κ F}
    (D : SingleNodeShuffleDecomposition G P σ) (v : 𝒜 → ℬ → F) (s : σ) : F :=
  ∑ a : 𝒜, ∑ b : ℬ, D.coeff s a b * v a b

lemma shuffleMsg_def [Semiring F] {G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ} {P : Matrix ρ κ F}
    (D : SingleNodeShuffleDecomposition G P σ) (v : 𝒜 → ℬ → F) (s : σ) :
    D.shuffleMsg v s = ∑ a : 𝒜, ∑ b : ℬ, D.coeff s a b * v a b := rfl

/-- **Map-phase locality of each shuffle message (Definition VI.1(1)--(2), lines 644--651)**:
Message `D.shuffleMsg v s` depends only on intermediate values computed from files
`b ∈ G.cachedPackets (D.sender s)` stored at work node `D.sender s`. -/
theorem shuffleMsg_congr_of_cached [Semiring F] {G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ}
    {P : Matrix ρ κ F} (D : SingleNodeShuffleDecomposition G P σ)
    {v₁ v₂ : 𝒜 → ℬ → F} (s : σ)
    (hlocal : ∀ (a : 𝒜) (b : ℬ), b ∈ G.cachedPackets (D.sender s) → v₁ a b = v₂ a b) :
    D.shuffleMsg v₁ s = D.shuffleMsg v₂ s := by
  simp only [shuffleMsg_def]
  refine sum_congr rfl (fun a _ ↦ sum_congr rfl (fun b _ ↦ ?_))
  by_cases hne : D.coeff s a b = 0
  · simp [hne]
  · rw [hlocal a b (D.supp_subset_cached s a b hne)]

/-- Reconstructing `P · V` from `D.shuffleMsg v` via `D.recon` recovers `G.mdsBroadcast P id v`. -/
@[simp]
theorem recon_shuffleMsg_eq_mdsBroadcast [Semiring F] {G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ}
    {P : Matrix ρ κ F} (D : SingleNodeShuffleDecomposition G P σ) (v : 𝒜 → ℬ → F) (r : ρ) :
    ∑ s : σ, D.recon r s * D.shuffleMsg v s = G.mdsBroadcast P id v r :=
  D.recon_eq_mdsBroadcast v r

/-- **Reduce-phase solvability (Definition VI.1(3), lines 652--653)**:
Under `G.IsRainbowColoring` and an MDS delivery matrix `P` of height `m` with
`(G.localColors a).card ≤ m`, the `m'` single-node shuffle messages `D.shuffleMsg v` together with
work node `a`'s locally mapped files `G.cachedPackets a` uniquely determine every intermediate
value `v a b` needed by work node `a`. -/
theorem eq_intermediateValue_of_shuffleMsg_eq [DecidableEq 𝒜] [CommRing F]
    {G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ} (hG : G.IsRainbowColoring)
    {m : ℕ} {P : Matrix ρ κ F} (hP : IsMDSDeliveryMatrix m P)
    (D : SingleNodeShuffleDecomposition G P σ)
    {v₁ v₂ : 𝒜 → ℬ → F} {a : 𝒜} (hloc : (G.localColors a).card ≤ m)
    (hcache : ∀ (a' : 𝒜) (b : ℬ), b ∈ G.cachedPackets a → v₁ a' b = v₂ a' b)
    (hmsg : D.shuffleMsg v₁ = D.shuffleMsg v₂) (b : ℬ) :
    v₁ a b = v₂ a b := by
  have hbroad : G.mdsBroadcast P id v₁ = G.mdsBroadcast P id v₂ := by
    funext r
    rw [← D.recon_shuffleMsg_eq_mdsBroadcast v₁ r,
      ← D.recon_shuffleMsg_eq_mdsBroadcast v₂ r, hmsg]
  exact G.eq_demanded_packet_of_mdsBroadcast_eq hG hP id hloc hcache hbroad b

omit [Fintype κ] in
/-- Helper rewriting `G.colorPacket id v c` as a double sum over `𝒜` and `ℬ` with indicator
weights `(if (a, b) ∈ G.colorClass c then 1 else 0)`. -/
lemma colorPacket_id_eq_sum_ite [DecidableEq 𝒜] [DecidableEq ℬ] [Semiring F]
    (G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ) (v : 𝒜 → ℬ → F) (c : κ) :
    G.colorPacket id v c =
      ∑ a : 𝒜, ∑ b : ℬ, (if (a, b) ∈ G.colorClass c then (1 : F) else 0) * v a b := by
  simp only [G.colorPacket_def, id_eq, ite_mul, one_mul, zero_mul]
  rw [← sum_product', ← sum_filter]
  congr 1
  ext p
  simp only [mem_filter, mem_product, mem_univ, true_and]

end SingleNodeShuffleDecomposition

section BatchedMapReduce

/-- **Definition VI.1 divisibility (`K ∣ Q`, line 641)**: if a function assignment
`owner : Fin Q → 𝒜` partitions `Fin Q` into `K = Fintype.card 𝒜` subsets `𝒬_a = {q | owner q = a}`
of uniform cardinality `qPerNode`, then `Fintype.card 𝒜 ∣ Q`. -/
theorem dvd_of_balancedOwner [DecidableEq 𝒜] {Q qPerNode : ℕ} (owner : Fin Q → 𝒜)
    (hbal : ∀ a : 𝒜, (Finset.univ.filter (fun q : Fin Q ↦ owner q = a)).card = qPerNode) :
    Fintype.card 𝒜 ∣ Q := by
  have hpart :
      Q = ∑ a : 𝒜, (Finset.univ.filter (fun q : Fin Q ↦ owner q = a)).card := by
    calc Q = (Finset.univ : Finset (Fin Q)).card := (card_fin Q).symm
      _ = ∑ a : 𝒜, (Finset.univ.filter (fun q : Fin Q ↦ owner q = a)).card :=
        card_eq_sum_card_fiberwise (fun _ _ ↦ mem_univ _)
  rw [hpart]
  simp_rw [hbal, sum_const, card_univ, smul_eq_mul]
  exact dvd_mul_right _ _

/-- The `t`-th target function (`t : Fin (Q / K)`) assigned to work node `a : 𝒜` under a
balanced assignment `owner : Fin Q → 𝒜` (`#𝒬_a = Q / K`, Definition VI.1(2), line 645). -/
noncomputable def taskAt [DecidableEq 𝒜] {Q : ℕ} (owner : Fin Q → 𝒜)
    (hbal : ∀ a : 𝒜,
      (Finset.univ.filter (fun q : Fin Q ↦ owner q = a)).card = Q / Fintype.card 𝒜)
    (a : 𝒜) (t : Fin (Q / Fintype.card 𝒜)) : Fin Q :=
  ((Finset.univ.filter (fun q : Fin Q ↦ owner q = a)).equivFin.symm
    (Fin.cast (hbal a).symm t)).1

lemma owner_taskAt [DecidableEq 𝒜] {Q : ℕ} (owner : Fin Q → 𝒜)
    (hbal : ∀ a : 𝒜,
      (Finset.univ.filter (fun q : Fin Q ↦ owner q = a)).card = Q / Fintype.card 𝒜)
    (a : 𝒜) (t : Fin (Q / Fintype.card 𝒜)) :
    owner (taskAt owner hbal a t) = a := by
  have hmem := ((Finset.univ.filter (fun q : Fin Q ↦ owner q = a)).equivFin.symm
    (Fin.cast (hbal a).symm t)).2
  exact (mem_filter.mp hmem).2

lemma exists_taskAt_eq [DecidableEq 𝒜] {Q : ℕ} (owner : Fin Q → 𝒜)
    (hbal : ∀ a : 𝒜,
      (Finset.univ.filter (fun q : Fin Q ↦ owner q = a)).card = Q / Fintype.card 𝒜)
    {q : Fin Q} {a : 𝒜} (hq : owner q = a) :
    ∃ t : Fin (Q / Fintype.card 𝒜), taskAt owner hbal a t = q := by
  let S := Finset.univ.filter (fun q' : Fin Q ↦ owner q' = a)
  have hmem : q ∈ S := mem_filter.mpr ⟨mem_univ q, hq⟩
  refine ⟨Fin.cast (hbal a) (S.equivFin ⟨q, hmem⟩), ?_⟩
  simp [taskAt, S]

/-- **Batched single-node shuffle messages for general `K ∣ Q` (Definition VI.1(2),
lines 645--651)**: for each shuffle index `s : σ` and each local task batch index
`t : Fin (Q / K)`, work node `D.sender s` transmits the scalar message
`D.shuffleMsg (fun a b ↦ v (taskAt owner hbal a t) b) s` (equivalently, `m' = Fintype.card σ`
vector messages of length `Q / K`). -/
noncomputable def batchedShuffleMsg [DecidableEq 𝒜] [Semiring F]
    {G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ} {P : Matrix ρ κ F} {σ : Type*} [Fintype σ]
    (D : SingleNodeShuffleDecomposition G P σ) {Q : ℕ} (owner : Fin Q → 𝒜)
    (hbal : ∀ a : 𝒜,
      (Finset.univ.filter (fun q : Fin Q ↦ owner q = a)).card = Q / Fintype.card 𝒜)
    (v : Fin Q → ℬ → F) (s : σ) (t : Fin (Q / Fintype.card 𝒜)) : F :=
  D.shuffleMsg (fun a b ↦ v (taskAt owner hbal a t) b) s

/-- **Map-phase locality for general `K ∣ Q` (Definition VI.1(1)--(2), lines 644--651)**:
each batched shuffle message `(s, t)` depends only on intermediate values computed from files
`b ∈ G.cachedPackets (D.sender s)` stored at work node `D.sender s`. -/
theorem batchedShuffleMsg_congr_of_cached [DecidableEq 𝒜] [Semiring F]
    {G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ} {P : Matrix ρ κ F} {σ : Type*} [Fintype σ]
    (D : SingleNodeShuffleDecomposition G P σ) {Q : ℕ} (owner : Fin Q → 𝒜)
    (hbal : ∀ a : 𝒜,
      (Finset.univ.filter (fun q : Fin Q ↦ owner q = a)).card = Q / Fintype.card 𝒜)
    {v₁ v₂ : Fin Q → ℬ → F} (s : σ) (t : Fin (Q / Fintype.card 𝒜))
    (hlocal : ∀ (q : Fin Q) (b : ℬ),
      b ∈ G.cachedPackets (D.sender s) → v₁ q b = v₂ q b) :
    batchedShuffleMsg D owner hbal v₁ s t = batchedShuffleMsg D owner hbal v₂ s t :=
  D.shuffleMsg_congr_of_cached s (fun a b hb ↦ hlocal (taskAt owner hbal a t) b hb)

/-- **Reduce-phase intermediate-value recovery for general `K ∣ Q` (Definition VI.1(3),
lines 652--653)**:
for any balanced assignment `owner : Fin Q → 𝒜` of the `Q` target functions (`#𝒬_a = Q / K`)
and any work node `a : 𝒜` with `(G.localColors a).card ≤ m`, node `a`'s locally mapped
intermediate values and the batched shuffle messages `batchedShuffleMsg D owner hbal v` uniquely
determine `v q b` for every assigned function `q ∈ 𝒬_a` and every file `b ∈ ℬ`. -/
theorem eq_intermediateValue_of_batchedShuffleMsg_eq [DecidableEq 𝒜] [CommRing F]
    {G : GeneralizedRainbowScheme 𝒜 ℬ 𝒰 κ} (hG : G.IsRainbowColoring)
    {m : ℕ} {P : Matrix ρ κ F} (hP : IsMDSDeliveryMatrix m P)
    {σ : Type*} [Fintype σ] (D : SingleNodeShuffleDecomposition G P σ)
    {Q : ℕ} (owner : Fin Q → 𝒜)
    (hbal : ∀ a : 𝒜,
      (Finset.univ.filter (fun q : Fin Q ↦ owner q = a)).card = Q / Fintype.card 𝒜)
    {v₁ v₂ : Fin Q → ℬ → F} {a : 𝒜} (hloc : (G.localColors a).card ≤ m)
    (hcache : ∀ (q : Fin Q) (b : ℬ), b ∈ G.cachedPackets a → v₁ q b = v₂ q b)
    (hmsg : batchedShuffleMsg D owner hbal v₁ = batchedShuffleMsg D owner hbal v₂)
    {q : Fin Q} (hq : owner q = a) (b : ℬ) :
    v₁ q b = v₂ q b := by
  rcases exists_taskAt_eq owner hbal hq with ⟨t, rfl⟩
  have hmsg_t : D.shuffleMsg (fun a' b' ↦ v₁ (taskAt owner hbal a' t) b') =
      D.shuffleMsg (fun a' b' ↦ v₂ (taskAt owner hbal a' t) b') := by
    funext s
    exact congrFun (congrFun hmsg s) t
  exact D.eq_intermediateValue_of_shuffleMsg_eq hG hP hloc
    (fun a' b' hb' ↦ hcache (taskAt owner hbal a' t) b' hb') hmsg_t b

/-- **Reduce-phase target-function recovery on `MapReduceDecomposition` (Definition VI.1(3),
lines 652--653)**:
for any `MR : MapReduceDecomposition Q N 𝒲 F 𝒴` with `ℬ = Fin N`, any balanced assignment
`owner : Fin Q → 𝒜` (`#𝒬_a = Q / K`), and any work node `a : 𝒜` with `(G.localColors a).card ≤ m`,
work node `a` uniquely determines every assigned target function `MR.evalFunction q W` from its
locally computed intermediate values and `batchedShuffleMsg`. -/
theorem evalFunction_eq_of_batchedShuffleMsg_eq [DecidableEq 𝒜] [CommRing F]
    {N Q m : ℕ} {𝒲 𝒴 : Type*}
    {G : GeneralizedRainbowScheme 𝒜 (Fin N) 𝒰 κ} (hG : G.IsRainbowColoring)
    {P : Matrix ρ κ F} (hP : IsMDSDeliveryMatrix m P)
    {σ : Type*} [Fintype σ] (D : SingleNodeShuffleDecomposition G P σ)
    (MR : MapReduceDecomposition Q N 𝒲 F 𝒴) (owner : Fin Q → 𝒜)
    (hbal : ∀ a : 𝒜,
      (Finset.univ.filter (fun q : Fin Q ↦ owner q = a)).card = Q / Fintype.card 𝒜)
    {W₁ W₂ : Fin N → 𝒲} {a : 𝒜} (hloc : (G.localColors a).card ≤ m)
    (hcache : ∀ (q : Fin Q) (b : Fin N), b ∈ G.cachedPackets a →
      MR.intermediateValue W₁ q b = MR.intermediateValue W₂ q b)
    (hmsg : batchedShuffleMsg D owner hbal (MR.intermediateValue W₁) =
      batchedShuffleMsg D owner hbal (MR.intermediateValue W₂))
    {q : Fin Q} (hq : owner q = a) :
    MR.evalFunction q W₁ = MR.evalFunction q W₂ := by
  simp only [MR.evalFunction_def]
  congr 1
  funext b
  exact eq_intermediateValue_of_batchedShuffleMsg_eq hG hP D owner hbal hloc hcache hmsg hq b

end BatchedMapReduce

end MapReduceFramework

/-- **Communication load invariance under `K ∣ Q` (Section II.B & Definition VI.1, lines 139,
640--654)**:
sending `Fintype.card σ * (Q / K)` scalar intermediate-value blocks of `T` bits each (i.e.
`m' = Fintype.card σ` vector transmissions of `(Q / K) * T` bits) achieves communication load
`L = m' / (K * N)` whenever `K ∣ Q`, `0 < K`, `0 < Q`, and `0 < T`. -/
theorem batchedCommunicationLoad_eq
    {𝒜 σ : Type*} [Fintype 𝒜] [Fintype σ] {Q N T : ℕ}
    (hK : 0 < Fintype.card 𝒜) (hQ : 0 < Q) (hKQ : Fintype.card 𝒜 ∣ Q) (hT : 0 < T) :
    communicationLoad (𝒜 := σ × Fin (Q / Fintype.card 𝒜)) Q N T (fun _ ↦ T) =
      (Fintype.card σ : ℝ) / ((Fintype.card 𝒜 : ℝ) * (N : ℝ)) := by
  rw [communicationLoad_def]
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul]
  have hQ_eq : (Fintype.card 𝒜 : ℝ) * ((Q / Fintype.card 𝒜 : ℕ) : ℝ) = (Q : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hKQ
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hQ_ne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK_ne : (Fintype.card 𝒜 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hN : N = 0
  · subst hN
    simp
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    field_simp
    nlinarith [hQ_eq]

/-! ### 2. Illustrative $(K = N = Q = 4, r = 2)$ Distributed Computing Scheme (Example VI.1) -/

/-- **Example VI.1 (lines 603--610)**:
In `example31Scheme` (`𝒜 = Fin 4`, `ℬ = Fin 4` representing `{12, 23, 34, 41}`), work node `K_a`
stores file `W_B` iff `a ∈ B`, so:
- `K₁` (`0`) stores `{12, 41}` (`{0, 3}`) and needs `{23, 34}` (`{1, 2}`);
- `K₂` (`1`) stores `{12, 23}` (`{0, 1}`) and needs `{34, 41}` (`{2, 3}`);
- `K₃` (`2`) stores `{23, 34}` (`{1, 2}`) and needs `{12, 41}` (`{0, 3}`);
- `K₄` (`3`) stores `{34, 41}` (`{2, 3}`) and needs `{12, 23}` (`{0, 1}`). -/
theorem example61_map_storage :
    example31Scheme.cachedPackets 0 = {0, 3} ∧
      example31Scheme.uncachedPackets 0 = {1, 2} ∧
      example31Scheme.cachedPackets 1 = {0, 1} ∧
      example31Scheme.uncachedPackets 1 = {2, 3} ∧
      example31Scheme.cachedPackets 2 = {1, 2} ∧
      example31Scheme.uncachedPackets 2 = {0, 3} ∧
      example31Scheme.cachedPackets 3 = {2, 3} ∧
      example31Scheme.uncachedPackets 3 = {0, 1} := by
  decide

/-- **Example VI.1 (lines 611--614)**:
The 4 color groups of uncached `(work node, file)` pairs in `example31Scheme` are:
- color `0` (`123`): `{(0, 1), (2, 0)}` (`{v_{1, 23}, v_{3, 12}}`),
- color `1` (`124`): `{(1, 3), (3, 0)}` (`{v_{2, 41}, v_{4, 12}}`),
- color `2` (`134`): `{(0, 2), (2, 3)}` (`{v_{1, 34}, v_{3, 41}}`),
- color `3` (`234`): `{(1, 2), (3, 1)}` (`{v_{2, 34}, v_{4, 23}}`). -/
theorem example61_color_groups :
    example31Scheme.colorClass 0 = {(0, 1), (2, 0)} ∧
      example31Scheme.colorClass 1 = {(1, 3), (3, 0)} ∧
      example31Scheme.colorClass 2 = {(0, 2), (2, 3)} ∧
      example31Scheme.colorClass 3 = {(1, 2), (3, 1)} := by
  decide

/-- The color index sent by work node `s : Fin 4` in the shuffle phase of Example VI.1
(lines 616--620):
- `K₁` (`0`) sends color `1` (`v_{2, 41} ⊕ v_{4, 12}`),
- `K₂` (`1`) sends color `0` (`v_{1, 23} ⊕ v_{3, 12}`),
- `K₃` (`2`) sends color `3` (`v_{2, 34} ⊕ v_{4, 23}`),
- `K₄` (`3`) sends color `2` (`v_{1, 34} ⊕ v_{3, 41}`). -/
def example61SentColor : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

/-- **Example VI.1 (lines 616--621) and Remark VI.2 (lines 630--637)**:
The 3 coded-caching broadcasts of `example31Scheme` with `example31Matrix` (lines 632--634)
partition into the 4 single-node shuffle transmissions of lines 617--620 (`example61SentColor`),
forming a valid `SingleNodeShuffleDecomposition example31Scheme example31Matrix (Fin 4)`. -/
def example61Decomposition :
    SingleNodeShuffleDecomposition example31Scheme example31Matrix (Fin 4) where
  sender s := s
  coeff s a b :=
    if (a, b) ∈ example31Scheme.colorClass (example61SentColor s) then 1 else 0
  recon r s := example31Matrix r (example61SentColor s)
  supp_subset_cached := by
    have h : ∀ (s a b : Fin 4),
        (if (a, b) ∈ example31Scheme.colorClass (example61SentColor s)
          then (1 : ZMod 2) else 0) ≠ 0 →
          b ∈ example31Scheme.cachedPackets s := by
      decide
    exact h
  recon_eq_mdsBroadcast v r := by
    have hbij : ∀ r' : Fin 3,
        ∑ s : Fin 4, example31Matrix r' (example61SentColor s) *
            example31Scheme.colorPacket id v (example61SentColor s) =
          ∑ c : Fin 4, example31Matrix r' c * example31Scheme.colorPacket id v c := by
      intro r'
      fin_cases r' <;>
      · simp only [Fin.sum_univ_four, example61SentColor]
        ring
    calc ∑ s : Fin 4, example31Matrix r (example61SentColor s) *
          (∑ a : Fin 4, ∑ b : Fin 4,
            (if (a, b) ∈ example31Scheme.colorClass (example61SentColor s)
              then (1 : ZMod 2) else 0) * v a b)
        = ∑ s : Fin 4, example31Matrix r (example61SentColor s) *
            example31Scheme.colorPacket id v (example61SentColor s) := by
          refine sum_congr rfl (fun s _ ↦ ?_)
          rw [← SingleNodeShuffleDecomposition.colorPacket_id_eq_sum_ite]
      _ = ∑ c : Fin 4, example31Matrix r c * example31Scheme.colorPacket id v c := hbij r
      _ = example31Scheme.mdsBroadcast example31Matrix id v r := rfl

/-- Explicit verification of the 4 single-node shuffle messages transmitted by `K₁, K₂, K₃, K₄`
in Example VI.1 (lines 617--620). -/
theorem example61_shuffleMsg_formulas (v : Fin 4 → Fin 4 → ZMod 2) :
    example61Decomposition.shuffleMsg v 0 = v 1 3 + v 3 0 ∧
      example61Decomposition.shuffleMsg v 1 = v 0 1 + v 2 0 ∧
      example61Decomposition.shuffleMsg v 2 = v 1 2 + v 3 1 ∧
      example61Decomposition.shuffleMsg v 3 = v 0 2 + v 2 3 := by
  have heq : ∀ s : Fin 4,
      example61Decomposition.shuffleMsg v s =
        example31Scheme.colorPacket id v (example61SentColor s) := by
    intro s
    rw [SingleNodeShuffleDecomposition.shuffleMsg_def]
    dsimp [example61Decomposition]
    rw [← SingleNodeShuffleDecomposition.colorPacket_id_eq_sum_ite]
  rcases example61_color_groups with ⟨hc0, hc1, hc2, hc3⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heq 0, example61SentColor, GeneralizedRainbowScheme.colorPacket_def, hc1]
    simp
  · rw [heq 1, example61SentColor, GeneralizedRainbowScheme.colorPacket_def, hc0]
    simp
  · rw [heq 2, example61SentColor, GeneralizedRainbowScheme.colorPacket_def, hc3]
    simp
  · rw [heq 3, example61SentColor, GeneralizedRainbowScheme.colorPacket_def, hc2]
    simp

/-- In Example VI.1, every work node `a : Fin 4` uniquely recovers all intermediate values `v a b`
from its 2 locally mapped files and the 4 single-node shuffle messages (line 622). -/
theorem example61_recover_intermediateValue {v₁ v₂ : Fin 4 → Fin 4 → ZMod 2} {a : Fin 4}
    (hcache : ∀ (a' b : Fin 4), b ∈ example31Scheme.cachedPackets a → v₁ a' b = v₂ a' b)
    (hmsg : example61Decomposition.shuffleMsg v₁ = example61Decomposition.shuffleMsg v₂)
    (b : Fin 4) :
    v₁ a b = v₂ a b := by
  have hloc_all : ∀ a' : Fin 4, (example31Scheme.localColors a').card ≤ 3 := by decide
  exact example61Decomposition.eq_intermediateValue_of_shuffleMsg_eq
    isRainbowColoring_example31Scheme isMDSDeliveryMatrix_example31Matrix (hloc_all a)
    hcache hmsg b

/-- **Example VI.1 (lines 622--623) and Remark VI.1 (lines 625--627)**:
In Example VI.1 (`K = N = Q = 4`), each of the `4` work nodes stores `r = 2` files, so the
computation load is `r = 2`; the shuffle phase uses `4` transmissions of size equal to `1`
intermediate value out of `Q * N = 16`, so the communication load is `L = 4 / 16 = 1 / 4`, which
matches the optimal lower bound `L*(4, 2) = 1 / 4` and is strictly smaller than the `1 / 2` load of
PDA and resolvable-design schemes, while using `N = 4 < Nat.choose 4 2 = 6` files. -/
theorem example61_loads_and_optimality :
    computationLoad example31Scheme.cachedPackets = 2 ∧
      communicationLoad 4 4 1 (fun _ : Fin 4 ↦ 1) = 1 / 4 ∧
      communicationLoad 4 4 1 (fun _ : Fin 4 ↦ 1) = optimalCommunicationLoad 4 2 ∧
      communicationLoad 4 4 1 (fun _ : Fin 4 ↦ 1) < 1 / 2 ∧
      (4 : ℕ) < Nat.choose 4 2 := by
  have hcard : ∀ a : Fin 4, (example31Scheme.cachedPackets a).card = 2 := by
    decide
  have hcomp : computationLoad example31Scheme.cachedPackets = (2 : ℝ) := by
    rw [computationLoad_of_const_card example31Scheme.cachedPackets hcard]
    norm_num
  refine ⟨hcomp, ?_, ?_, ?_, by decide⟩
  · rw [communicationLoad_def]; norm_num
  · rw [communicationLoad_def, optimalCommunicationLoad_four_two]; norm_num
  · rw [communicationLoad_def]; norm_num

/-! ### 3. General $n \ge 5$ Cyclic-Interval Scheme (Example VI.2 & Remark VI.3) -/

section CyclicFamily

/-- The cyclic offset `(a - i) mod n` from `i : Fin n` to `a : Fin n` in `{0, ..., n - 1}`. -/
def cyclicOffset {n : ℕ} (i a : Fin n) : ℕ :=
  (a.1 + n - i.1) % n

lemma cyclicOffset_lt {n : ℕ} (i a : Fin n) :
    cyclicOffset i a < n := by
  have hn : 0 < n := i.2.trans_le' (Nat.zero_le _)
  exact Nat.mod_lt _ hn

/-- **Example VI.2 (line 659)**:
The `i`-th cyclic interval file `B_i = [i : i + n - 3] mod n` in `Fin n`, consisting of all
elements `a : Fin n` at cyclic offset `0, 1, ..., n - 3` from `i` (cardinality `n - 2`). -/
def cyclicIntervalPacket {n : ℕ} (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun a : Fin n ↦ cyclicOffset i a + 2 < n)

@[simp, grind =]
lemma mem_cyclicIntervalPacket_iff {n : ℕ} (i a : Fin n) :
    a ∈ cyclicIntervalPacket i ↔ cyclicOffset i a + 2 < n := by
  simp [cyclicIntervalPacket]

/-- **Example VI.2 (lines 659, 672)**:
The `c`-th colored `(n - 1)`-element cyclic interval `C_c = [c : c + n - 2] mod n` in `Fin n`,
consisting of all elements `a : Fin n` at cyclic offset `0, 1, ..., n - 2` from `c`. -/
def cyclicColoredInterval {n : ℕ} (c : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun a : Fin n ↦ cyclicOffset c a + 1 < n)

@[simp, grind =]
lemma mem_cyclicColoredInterval_iff {n : ℕ} (c a : Fin n) :
    a ∈ cyclicColoredInterval c ↔ cyclicOffset c a + 1 < n := by
  simp [cyclicColoredInterval]

/-- **Example VI.2 (line 672)**:
For every `n ≥ 5`, every row index `i : Fin (n - 1)`, and every file index `j : Fin n` at cyclic
offset `0, 1, 2` from `i` (which includes the files `B_i, B_{i+1}, B_{i+2}` forming the two color
classes `[i : i + n - 2]` and `[i + 1 : i + n - 1]`), work node `w = (i + 2) mod n` belongs to
`cyclicIntervalPacket j` (and therefore stores file `B_j` and computes all its intermediate values
in the map phase). -/
theorem example62_relayNode_stores_row_files {n : ℕ} (hn : 5 ≤ n) (i : Fin (n - 1))
    (j : Fin n) (hj : cyclicOffset ⟨i.1, by omega⟩ j ≤ 2) :
    let w : Fin n := ⟨(i.1 + 2) % n, Nat.mod_lt _ (by omega)⟩
    w ∈ cyclicIntervalPacket j := by
  dsimp
  rw [mem_cyclicIntervalPacket_iff]
  unfold cyclicOffset at hj ⊢
  dsimp at hj ⊢
  have hi : i.1 < n - 1 := i.2
  have hj_lt : j.1 < n := j.2
  by_cases hij : i.1 ≤ j.1
  · have h1 : (j.1 + n - i.1) % n = j.1 - i.1 := by
      have : j.1 + n - i.1 = (j.1 - i.1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1] at hj
    by_cases hlt : i.1 + 2 < n
    · rw [Nat.mod_eq_of_lt hlt]
      have h2 : (i.1 + 2 + n - j.1) % n = i.1 + 2 - j.1 := by
        have : i.1 + 2 + n - j.1 = (i.1 + 2 - j.1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hEq : i.1 + 2 = n := by omega
      rw [hEq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  · have h1 : (j.1 + n - i.1) % n = j.1 + n - i.1 :=
      Nat.mod_eq_of_lt (by omega)
    rw [h1] at hj
    have hEq : i.1 + 2 = n := by omega
    have hj0 : j.1 = 0 := by omega
    rw [hEq, hj0, Nat.mod_self, Nat.zero_add, Nat.sub_zero, Nat.mod_self]
    omega

/-- **Example VI.2 (lines 663--671)**:
The `(n - 1) × n` bidiagonal matrix `P` with `1`s on the main diagonal (`c = r`) and first
superdiagonal (`c = r + 1`) and `0`s elsewhere. -/
@[expose] def example62BidiagonalMatrix (n : ℕ) (F : Type*) [Zero F] [One F] :
    Matrix (Fin (n - 1)) (Fin n) F :=
  Matrix.of fun r c ↦ if c.1 = r.1 ∨ c.1 = r.1 + 1 then 1 else 0

@[simp]
lemma example62BidiagonalMatrix_apply (n : ℕ) (F : Type*) [Zero F] [One F]
    (r : Fin (n - 1)) (c : Fin n) :
    example62BidiagonalMatrix n F r c = if c.1 = r.1 ∨ c.1 = r.1 + 1 then 1 else 0 := rfl

/-- In `example62BidiagonalMatrix n F`, for any vector `g : Fin n → F` and row `r : Fin (n - 1)`,
the row dot product `∑ c : Fin n, g c * P r c` equals `g r + g (r + 1)`. -/
lemma sum_mul_example62BidiagonalMatrix {n : ℕ} {F : Type*} [CommRing F]
    (g : Fin n → F) (r : Fin (n - 1)) :
    ∑ c : Fin n, g c * example62BidiagonalMatrix n F r c =
      g ⟨r.1, by omega⟩ + g ⟨r.1 + 1, by omega⟩ := by
  let c₀ : Fin n := ⟨r.1, by omega⟩
  let c₁ : Fin n := ⟨r.1 + 1, by omega⟩
  have hne : c₀ ≠ c₁ := by
    intro h
    have : c₀.1 = c₁.1 := congrArg Fin.val h
    dsimp [c₀, c₁] at this
    omega
  have hsub : ({c₀, c₁} : Finset (Fin n)) ⊆ Finset.univ := subset_univ _
  rw [← sum_subset hsub]
  · rw [sum_pair hne]
    simp [c₀, c₁]
  · intro c _ hc
    rw [mem_insert, mem_singleton, not_or] at hc
    have h0 : c.1 ≠ r.1 := fun h ↦ hc.1 (Fin.ext h)
    have h1 : c.1 ≠ r.1 + 1 := fun h ↦ hc.2 (Fin.ext h)
    simp [h0, h1]

/-- **MDS Property of the $(n - 1) \times n$ Bidiagonal Matrix (Example VI.2, line 663)**:
For every `n : ℕ` and every commutative ring `F`, every subset `S ⊆ Fin n` of at most `n - 1`
columns of `example62BidiagonalMatrix n F` is linearly independent over `F`. -/
theorem isMDSDeliveryMatrix_example62BidiagonalMatrix (n : ℕ) (F : Type*) [CommRing F] :
    IsMDSDeliveryMatrix (n - 1) (example62BidiagonalMatrix n F) := by
  intro S hS
  rw [linearIndepOn_finset_iff]
  intro f hf
  by_cases hn : n = 0
  · subst hn
    intro c
    exact Fin.elim0 c
  let g : Fin n → F := fun c ↦ if c ∈ S then f c else 0
  have hrow : ∀ (r : ℕ) (hr : r < n - 1),
      g ⟨r + 1, by omega⟩ = - g ⟨r, by omega⟩ := by
    intro r hr
    let r' : Fin (n - 1) := ⟨r, hr⟩
    have hfr := congrFun hf r'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hfr
    have hrestrict : ∑ c ∈ S, f c * example62BidiagonalMatrix n F r' c =
        ∑ c : Fin n, g c * example62BidiagonalMatrix n F r' c := by
      rw [← sum_subset (subset_univ S)]
      · refine sum_congr rfl (fun c hc ↦ ?_)
        simp [g, hc]
      · intro c _ hc
        simp [g, hc]
    rw [hrestrict, sum_mul_example62BidiagonalMatrix] at hfr
    exact eq_neg_of_add_eq_zero_right hfr
  have hpow : ∀ (k : ℕ) (hk : k < n),
      g ⟨k, hk⟩ = (-1 : F) ^ k * g ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp
    | succ k ih =>
      intro hk
      rw [hrow k (by omega), ih (by omega), pow_succ']
      ring
  have hlt_univ : S.card < (Finset.univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin]
    omega
  rcases exists_mem_notMem_of_card_lt_card hlt_univ with ⟨c₀, _, hc₀_not⟩
  have hgc₀ : g c₀ = 0 := by simp [g, hc₀_not]
  have hpow_c₀ := hpow c₀.1 c₀.2
  have hfc₀ : (-1 : F) ^ c₀.1 * g ⟨0, by omega⟩ = 0 := by
    rw [← hpow_c₀]
    exact hgc₀
  have hg0 : g ⟨0, by omega⟩ = 0 := by
    calc g ⟨0, by omega⟩
        = ((-1 : F) ^ c₀.1 * (-1 : F) ^ c₀.1) * g ⟨0, by omega⟩ := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      _ = (-1 : F) ^ c₀.1 * ((-1 : F) ^ c₀.1 * g ⟨0, by omega⟩) := by ring
      _ = 0 := by rw [hfc₀, mul_zero]
  intro c hc
  have hgc : g c = f c := by simp [g, hc]
  rw [← hgc, hpow c.1 c.2, hg0, mul_zero]

/-- **Example VI.2 (line 674) and Remark VI.3 (lines 677--679)**:
For any `n ≥ 5`, the cyclic-interval distributed computing scheme on `K = N = Q = n` has
`m' = n - 1 < n = |Φ|` single-node shuffle transmissions, each of size equal to `1` intermediate
value out of `Q * N = n^2`, achieving communication load `L = (n - 1) / n^2`. -/
theorem example62_loads {n : ℕ} (hn : 5 ≤ n) :
    n - 1 < n ∧
      communicationLoad n n 1 (fun _ : Fin (n - 1) ↦ 1) =
        ((n - 1 : ℕ) : ℝ) / ((n : ℝ) ^ 2) := by
  refine ⟨by omega, ?_⟩
  rw [communicationLoad_def]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, mul_one]
  ring

/-- Counterexample to the typo "work node `i + 1` sends the `i`th row" in `main.tex:672`
(immediately following the correct statement that work node `i + 2` stores all relevant files):
for every `n ≥ 5` and every row `i : Fin (n - 1)`, work node `(i + 1) mod n` does NOT belong to
`cyclicIntervalPacket ⟨(i.1 + 2) % n, _⟩` (one of the files in color class `i + 1`), so it cannot
compute or transmit the `i`-th row of `P · V`. -/
theorem example62_node_succ_not_mem_packet {n : ℕ} (hn : 5 ≤ n) (i : Fin (n - 1)) :
    (⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ∉
      cyclicIntervalPacket ⟨(i.1 + 2) % n, Nat.mod_lt _ (by omega)⟩ := by
  rw [mem_cyclicIntervalPacket_iff]
  unfold cyclicOffset
  dsimp
  have hi : i.1 < n - 1 := i.2
  by_cases hlt : i.1 + 2 < n
  · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < n), Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · have hEq : i.1 + 2 = n := by omega
    rw [hEq, Nat.mod_self, Nat.mod_eq_of_lt (by omega : i.1 + 1 < n), Nat.sub_zero,
      show i.1 + 1 + n = (n - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Cyclic shift `(x + k) mod n` inside `Fin n`. -/
private def cyclicShift {n : ℕ} [NeZero n] (x : Fin n) (k : ℕ) : Fin n :=
  ⟨(x.1 + k) % n, Nat.mod_lt _ (NeZero.pos n)⟩

private lemma cyclicShift_add {n : ℕ} [NeZero n] (x : Fin n) (k₁ k₂ : ℕ) :
    cyclicShift (cyclicShift x k₁) k₂ = cyclicShift x (k₁ + k₂) :=
  Fin.ext (by simp [cyclicShift, Nat.add_assoc])

private lemma cyclicShift_zero {n : ℕ} [NeZero n] (x : Fin n) : cyclicShift x 0 = x :=
  Fin.ext (by simp [cyclicShift, Nat.mod_eq_of_lt x.2])

private lemma cyclicShift_self {n : ℕ} [NeZero n] (x : Fin n) : cyclicShift x n = x :=
  Fin.ext (by simp [cyclicShift, Nat.mod_eq_of_lt x.2])

private lemma cyclicOffset_eq_iff {n : ℕ} [NeZero n] (i a : Fin n) {k : ℕ} (hk : k < n) :
    cyclicOffset i a = k ↔ a = cyclicShift i k := by
  have hi := i.2
  have ha := a.2
  have hmod_ik : (i.1 + k) % n = if i.1 + k < n then i.1 + k else i.1 + k - n := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold cyclicOffset
  rw [Fin.ext_iff]
  dsimp [cyclicShift]
  rw [hmod_ik]
  by_cases hia : i.1 ≤ a.1
  · have hmod : (a.1 + n - i.1) % n = a.1 - i.1 := by
      rw [show a.1 + n - i.1 = (a.1 - i.1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    split_ifs <;> omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> omega

private lemma cyclicOffset_cyclicShift {n : ℕ} [NeZero n] (i : Fin n) {k : ℕ} (hk : k < n) :
    cyclicOffset i (cyclicShift i k) = k :=
  (cyclicOffset_eq_iff i (cyclicShift i k) hk).mpr rfl

private lemma cyclicShift_eq_iff {n : ℕ} [NeZero n] {k : ℕ} (hk : k < n) (x y : Fin n) :
    cyclicShift x k = y ↔ x = cyclicShift y (n - k) := by
  constructor <;> rintro rfl
  · rw [cyclicShift_add, Nat.add_sub_of_le (le_of_lt hk), cyclicShift_self]
  · rw [cyclicShift_add, Nat.sub_add_cancel (le_of_lt hk), cyclicShift_self]

private lemma cyclicShift_inj {n : ℕ} [NeZero n] {k : ℕ} (hk : k < n) {x y : Fin n}
    (h : cyclicShift x k = cyclicShift y k) : x = y := by
  rw [cyclicShift_eq_iff hk] at h
  rw [h, cyclicShift_add, Nat.add_sub_of_le (le_of_lt hk), cyclicShift_self]

private lemma cyclicShift_ne_of_lt {n : ℕ} [NeZero n] (x : Fin n) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < n) (hk₂ : k₂ < n) (hne : k₁ ≠ k₂) :
    cyclicShift x k₁ ≠ cyclicShift x k₂ := fun h ↦
  hne ((cyclicOffset_cyclicShift x hk₁).symm.trans (h ▸ cyclicOffset_cyclicShift x hk₂))

private lemma univ_sdiff_cyclicColoredInterval {n : ℕ} [NeZero n] (c : Fin n) :
    Finset.univ \ cyclicColoredInterval c = {cyclicShift c (n - 1)} := by
  have hn : 0 < n := NeZero.pos n
  ext a
  simp only [mem_sdiff, mem_univ, true_and, mem_cyclicColoredInterval_iff, mem_singleton, not_lt]
  have hlt := cyclicOffset_lt c a
  rw [show n ≤ cyclicOffset c a + 1 ↔ cyclicOffset c a = n - 1 by omega]
  exact cyclicOffset_eq_iff c a (by omega)

private lemma univ_sdiff_cyclicIntervalPacket {n : ℕ} [NeZero n] (hn : 2 ≤ n) (j : Fin n) :
    Finset.univ \ cyclicIntervalPacket j = {cyclicShift j (n - 2), cyclicShift j (n - 1)} := by
  ext a
  simp only [mem_sdiff, mem_univ, true_and, mem_cyclicIntervalPacket_iff, mem_insert,
    mem_singleton, not_lt]
  have hlt := cyclicOffset_lt j a
  rw [show n ≤ cyclicOffset j a + 2 ↔ cyclicOffset j a = n - 2 ∨ cyclicOffset j a = n - 1 by
    omega, cyclicOffset_eq_iff j a (by omega), cyclicOffset_eq_iff j a (by omega)]

/-- **Example VI.2 (line 659)**:
The colored set `Ĉ = binom(Fin n, n - 1)` of all `(n - 1)`-element cyclic intervals in `Fin n`. -/
def example62ColoredSet (n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).image cyclicColoredInterval

/-- **Example VI.2 (lines 659, 672)**:
Explicit constructive color assignment `φ : Finset (Fin n) → Fin n` recovering the starting index
`c : Fin n` of every `(n - 1)`-element cyclic interval `C = cyclicColoredInterval c` via the unique
missing element `m = (c + n - 1) mod n` (`(m + 1) mod n = c`). -/
def example62ElementColor (n : ℕ) [NeZero n] (S : Finset (Fin n)) : Fin n :=
  ⟨((∑ x ∈ Finset.univ \ S, x.1) + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- On every `(n - 1)`-element cyclic interval `cyclicColoredInterval c`,
`example62ElementColor n` returns the exact starting index `c`. -/
@[simp]
theorem example62ElementColor_cyclicColoredInterval {n : ℕ} [NeZero n] (c : Fin n) :
    example62ElementColor n (cyclicColoredInterval c) = c := by
  have hn : 0 < n := NeZero.pos n
  apply Fin.ext
  dsimp [example62ElementColor]
  rw [univ_sdiff_cyclicColoredInterval, sum_singleton]
  dsimp [cyclicShift]
  rw [Nat.mod_add_mod, show c.1 + (n - 1) + 1 = c.1 + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt c.2]

/-- **Example VI.2 (lines 658--674)**:
The generalized rainbow scheme on `𝒜 = Fin n` (work nodes), `ℬ = Fin n` (cyclic interval files
`B_j = cyclicIntervalPacket j`), combination operation `insert a (cyclicIntervalPacket j)`,
colored set `example62ColoredSet n`, and `|Φ| = n` colors via `example62ElementColor n`. -/
def example62Scheme (n : ℕ) [NeZero n] :
    GeneralizedRainbowScheme (Fin n) (Fin n) (Finset (Fin n)) (Fin n) :=
  GeneralizedRainbowScheme.ofElementColoring
    (fun a j ↦ insert a (cyclicIntervalPacket j)) (example62ColoredSet n) (example62ElementColor n)

private lemma insert_cyclicIntervalPacket_eq_cyclicColoredInterval_iff {n : ℕ} [NeZero n]
    (hn : 2 ≤ n) (a j c : Fin n) :
    insert a (cyclicIntervalPacket j) = cyclicColoredInterval c ↔
      (a = cyclicShift c (n - 2) ∧ j = c) ∨ (a = c ∧ j = cyclicShift c 1) := by
  have hsdiff_iff : ∀ S T : Finset (Fin n), S = T ↔ Finset.univ \ S = Finset.univ \ T := fun S T ↦
    ⟨fun h ↦ h ▸ rfl, fun h ↦ by
      ext x; have hx :=
        Finset.ext_iff.mp h x; simp only [mem_sdiff, mem_univ, true_and] at hx; tauto⟩
  rw [hsdiff_iff, sdiff_insert, univ_sdiff_cyclicIntervalPacket hn j,
    univ_sdiff_cyclicColoredInterval c]
  have hne : cyclicShift j (n - 2) ≠ cyclicShift j (n - 1) :=
    cyclicShift_ne_of_lt j (by omega) (by omega) (by omega)
  have hshift_m1 : cyclicShift (cyclicShift j (n - 1)) (n - 1) = cyclicShift j (n - 2) := by
    rw [cyclicShift_add]; exact Fin.ext (by
      dsimp [cyclicShift]; rw [show j.1 + (n - 1 + (n - 1)) =
        j.1 + (n - 2) + n by omega, Nat.add_mod_right])
  constructor
  · intro h
    by_cases ha1 : a = cyclicShift j (n - 2)
    · rw [ha1, erase_insert (by simp [hne])] at h
      have hjc : j = c := cyclicShift_inj (by omega) (singleton_injective h)
      exact Or.inl ⟨by rw [ha1, hjc], hjc⟩
    · by_cases ha2 : a = cyclicShift j (n - 1)
      · rw [ha2, pair_comm, erase_insert (by simp [hne.symm])] at h
        have hsing := singleton_injective h
        rw [← hshift_m1] at hsing
        have hc : cyclicShift j (n - 1) = c := cyclicShift_inj (by omega) hsing
        have hj : j = cyclicShift c 1 := by
          simpa [show n - (n - 1) = 1 by omega] using
            (cyclicShift_eq_iff (k := n - 1) (by omega) j c).mp hc
        exact Or.inr ⟨by rw [ha2, hc], hj⟩
      · rw [erase_eq_of_notMem (by simp [ha1, ha2])] at h
        have hcard := congrArg Finset.card h
        rw [card_pair hne, card_singleton] at hcard; omega
  · rintro (⟨ha, hj⟩ | ⟨ha, hj⟩)
    · subst hj; rw [ha, erase_insert (by simp [hne])]
    · rw [ha, hj]
      have h1 : cyclicShift (cyclicShift c 1) (n - 1) = c := by
        rw [cyclicShift_add, show 1 + (n - 1) = n by omega, cyclicShift_self]
      have h2 : cyclicShift (cyclicShift c 1) (n - 2) = cyclicShift c (n - 1) := by
        rw [cyclicShift_add, show 1 + (n - 2) = n - 1 by omega]
      rw [h1, h2, pair_comm, erase_insert]
      intro hc
      have hne0 : cyclicShift c 0 ≠ cyclicShift c (n - 1) :=
        cyclicShift_ne_of_lt c (by omega) (by omega) (by omega)
      rw [cyclicShift_zero] at hne0
      exact hne0 (mem_singleton.mp hc)

/-- For `n ≥ 2`, `(a, j)` lies in `colorClass c` of `example62Scheme n` iff `(a, j)` is either
`((c + n - 2) mod n, c)` or `(c, (c + 1) mod n)`. -/
theorem mem_colorClass_example62Scheme_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n) (c a j : Fin n) :
    (a, j) ∈ (example62Scheme n).colorClass c ↔
      (a = ⟨(c.1 + (n - 2)) % n, Nat.mod_lt _ (NeZero.pos n)⟩ ∧ j = c) ∨
        (a = c ∧ j = ⟨(c.1 + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩) := by
  rw [GeneralizedRainbowScheme.mem_colorClass_iff]
  change insert a (cyclicIntervalPacket j) ∈ Finset.univ.image cyclicColoredInterval ∧
    example62ElementColor n (insert a (cyclicIntervalPacket j)) = c ↔ _
  rw [mem_image]
  constructor
  · rintro ⟨⟨c', _, hc'⟩, hcol⟩
    have hc_eq : c' = c := by
      rw [← hc', example62ElementColor_cyclicColoredInterval] at hcol; exact hcol
    subst hc_eq
    exact (insert_cyclicIntervalPacket_eq_cyclicColoredInterval_iff hn a j c').mp hc'.symm
  · intro h
    have heq := (insert_cyclicIntervalPacket_eq_cyclicColoredInterval_iff hn a j c).mpr h
    exact ⟨⟨c, mem_univ c, heq.symm⟩, by rw [heq, example62ElementColor_cyclicColoredInterval]⟩

/-- For `n ≥ 2`, work node `a` caches file `j` in `example62Scheme n` iff
`a ∈ cyclicIntervalPacket j`. -/
theorem mem_cachedPackets_example62Scheme_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a j : Fin n) :
    j ∈ (example62Scheme n).cachedPackets a ↔ a ∈ cyclicIntervalPacket j := by
  rw [GeneralizedRainbowScheme.mem_cachedPackets_iff]
  change insert a (cyclicIntervalPacket j) ∉ Finset.univ.image cyclicColoredInterval ↔ _
  rw [mem_image]
  constructor
  · intro hnot
    by_contra ha
    have hmem : a ∈ Finset.univ \ cyclicIntervalPacket j := mem_sdiff.mpr ⟨mem_univ a, ha⟩
    rw [univ_sdiff_cyclicIntervalPacket hn j, mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact hnot ⟨j, mem_univ j,
        ((insert_cyclicIntervalPacket_eq_cyclicColoredInterval_iff hn _ j j).mpr
          (Or.inl ⟨rfl, rfl⟩)).symm⟩
    · have hj : j = cyclicShift (cyclicShift j (n - 1)) 1 := by
        rw [cyclicShift_add, show n - 1 + 1 = n by omega, cyclicShift_self]
      exact hnot ⟨cyclicShift j (n - 1), mem_univ _,
        ((insert_cyclicIntervalPacket_eq_cyclicColoredInterval_iff hn _ j _).mpr
          (Or.inr ⟨rfl, hj⟩)).symm⟩
  · intro ha ⟨c, _, hc⟩
    rw [insert_eq_of_mem ha] at hc
    have hsdiff := congrArg (fun S : Finset (Fin n) ↦ (Finset.univ \ S).card) hc
    rw [univ_sdiff_cyclicColoredInterval c, univ_sdiff_cyclicIntervalPacket hn j,
      card_singleton, card_pair (cyclicShift_ne_of_lt j (by omega) (by omega) (by omega))] at hsdiff
    omega

private lemma example62_op_mem_coloredSet_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a j : Fin n) :
    (example62Scheme n).op a j ∈ (example62Scheme n).coloredSet ↔
      j = cyclicShift a 1 ∨ j = cyclicShift a 2 := by
  have hiff := mem_cachedPackets_example62Scheme_iff hn a j
  rw [GeneralizedRainbowScheme.mem_cachedPackets_iff] at hiff
  rw [← not_iff_not, hiff]
  have hnot : a ∉ cyclicIntervalPacket j ↔ a ∈ Finset.univ \ cyclicIntervalPacket j := by simp
  rw [← not_iff_not, hnot, univ_sdiff_cyclicIntervalPacket hn j, mem_insert, mem_singleton]
  have h1 : a = cyclicShift j (n - 2) ↔ j = cyclicShift a 2 := by
    rw [eq_comm, cyclicShift_eq_iff (by omega), show n - (n - 2) = 2 by omega]
  have h2 : a = cyclicShift j (n - 1) ↔ j = cyclicShift a 1 := by
    rw [eq_comm, cyclicShift_eq_iff (by omega), show n - (n - 1) = 1 by omega]
  rw [h1, h2, or_comm, not_not]

/-- **Example VI.2 (lines 659--660)**:
For every `n ≥ 5`, `example62Scheme n` satisfies the rainbow decodability condition
`IsRainbowColoring`. -/
theorem example62_isRainbowColoring {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    (example62Scheme n).IsRainbowColoring := by
  intro p₁ p₂ hp₁ hp₂ hcol hne
  set c := (example62Scheme n).pairColor p₁
  have h1 := (mem_colorClass_example62Scheme_iff (by omega) c p₁.1 p₁.2).mp
    (((example62Scheme n).mem_colorClass_iff c p₁).mpr ⟨hp₁, rfl⟩)
  have h2 := (mem_colorClass_example62Scheme_iff (by omega) c p₂.1 p₂.2).mp
    (((example62Scheme n).mem_colorClass_iff c p₂).mpr ⟨hp₂, hcol.symm⟩)
  have hcached_iff := mem_cachedPackets_example62Scheme_iff (by omega : 2 ≤ n) p₁.1 p₂.2
  rw [GeneralizedRainbowScheme.mem_cachedPackets_iff] at hcached_iff
  rw [hcached_iff, mem_cyclicIntervalPacket_iff]
  rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
  · exact False.elim (hne (Prod.ext (ha1.trans ha2.symm) (hb1.trans hb2.symm)))
  · rw [ha1, hb2]
    have hshift : cyclicShift (cyclicShift c 1) (n - 3) = cyclicShift c (n - 2) := by
      rw [cyclicShift_add, show 1 + (n - 3) = n - 2 by omega]
    change cyclicOffset (cyclicShift c 1) (cyclicShift c (n - 2)) + 2 < n
    rw [← hshift, cyclicOffset_cyclicShift (cyclicShift c 1) (by omega)]; omega
  · rw [ha1, hb2]
    have h0 : cyclicOffset c c = 0 := by
      simpa [cyclicShift_zero] using cyclicOffset_cyclicShift c (by omega : 0 < n)
    rw [h0]; omega
  · exact False.elim (hne (Prod.ext (ha1.trans ha2.symm) (hb1.trans hb2.symm)))

/-- **Example VI.2 (line 659)**:
For every `n ≥ 5`, all `n` colors in `Fin n` are active in `example62Scheme n`, so `|Φ| = n`. -/
theorem example62_activeColors_card {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    (example62Scheme n).activeColors.card = n := by
  have huniv : (example62Scheme n).activeColors = Finset.univ := by
    ext c; simp only [mem_univ, iff_true]
    have hmem := (mem_colorClass_example62Scheme_iff (by omega) c c (cyclicShift c 1)).mpr
      (Or.inr ⟨rfl, rfl⟩)
    rcases ((example62Scheme n).mem_colorClass_iff c _).mp hmem with ⟨hunc, hcol⟩
    rw [GeneralizedRainbowScheme.activeColors_def, mem_image]
    exact ⟨(c, cyclicShift c 1), ((example62Scheme n).mem_uncachedPairs_iff _).mpr hunc, hcol⟩
  rw [huniv, card_univ, Fintype.card_fin]

private lemma example62_localColors_eq {n : ℕ} [NeZero n] (hn : 5 ≤ n) (a : Fin n) :
    (example62Scheme n).localColors a = {a, cyclicShift a 1, cyclicShift a 2} := by
  ext c
  rw [GeneralizedRainbowScheme.mem_localColors_iff_uncached, mem_insert, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨a', j⟩, hp, ha, hcol⟩
    have hcc := (mem_colorClass_example62Scheme_iff (by omega) c a' j).mp
      (((example62Scheme n).mem_colorClass_iff c (a', j)).mpr ⟨hp, hcol⟩)
    rw [example62_op_mem_coloredSet_iff (by omega) a j] at ha
    rcases hcc with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rcases ha with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rcases ha with hj | hj
      · exact Or.inl (cyclicShift_inj (k := 1) (by omega) hj)
      · exact Or.inr (Or.inl (cyclicShift_inj (k := 1) (by omega) (by
          rw [cyclicShift_add]; exact hj)))
  · rintro (rfl | rfl | rfl)
    · rcases ((example62Scheme n).mem_colorClass_iff c _).mp
        ((mem_colorClass_example62Scheme_iff (by omega) c c (cyclicShift c 1)).mpr
          (Or.inr ⟨rfl, rfl⟩)) with ⟨hp, hcol⟩
      exact ⟨(c, cyclicShift c 1), hp,
        (example62_op_mem_coloredSet_iff (by omega) c _).mpr (Or.inl rfl), hcol⟩
    · rcases ((example62Scheme n).mem_colorClass_iff _ _).mp
        ((mem_colorClass_example62Scheme_iff (by omega) (cyclicShift a 1)
          (cyclicShift (cyclicShift a 1) (n - 2)) (cyclicShift a 1)).mpr
            (Or.inl ⟨rfl, rfl⟩)) with ⟨hp, hcol⟩
      exact ⟨_, hp, (example62_op_mem_coloredSet_iff (by omega) a _).mpr (Or.inl rfl), hcol⟩
    · rcases ((example62Scheme n).mem_colorClass_iff _ _).mp
        ((mem_colorClass_example62Scheme_iff (by omega) (cyclicShift a 2)
          (cyclicShift (cyclicShift a 2) (n - 2)) (cyclicShift a 2)).mpr
            (Or.inl ⟨rfl, rfl⟩)) with ⟨hp, hcol⟩
      exact ⟨_, hp, (example62_op_mem_coloredSet_iff (by omega) a _).mpr (Or.inr rfl), hcol⟩

private lemma example62_card_localColors {n : ℕ} [NeZero n] (hn : 5 ≤ n) (a : Fin n) :
    ((example62Scheme n).localColors a).card = 3 := by
  rw [example62_localColors_eq hn a]
  have h01 : a ≠ cyclicShift a 1 := by
    simpa [cyclicShift_zero] using cyclicShift_ne_of_lt a (by omega) (by omega) (by omega : 0 ≠ 1)
  have h02 : a ≠ cyclicShift a 2 := by
    simpa [cyclicShift_zero] using cyclicShift_ne_of_lt a (by omega) (by omega) (by omega : 0 ≠ 2)
  have h12 : cyclicShift a 1 ≠ cyclicShift a 2 :=
    cyclicShift_ne_of_lt a (by omega) (by omega) (by omega)
  rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12]

/-- **Example VI.2 (line 661)**:
For every `n ≥ 5` and every uncached pair `(a, b)` in `example62Scheme n`, the local color count
satisfies `m(a, b) = localColorCount a b = 3`. -/
theorem example62_localColorCount_eq_three {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    ∀ p ∈ (example62Scheme n).uncachedPairs, (example62Scheme n).localColorCount p.1 p.2 = 3 :=
  fun p _ ↦ example62_card_localColors hn p.1

/-- **Example VI.2 (line 663)**:
For every `n ≥ 5`, the delivery transmission count of `example62Scheme n` is
`m = max 3 (n - 1) = n - 1 = |Φ| - 1`. -/
theorem example62_deliveryCount_eq {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    (example62Scheme n).deliveryCount = n - 1 := by
  rw [GeneralizedRainbowScheme.deliveryCount_def, example62_activeColors_card hn]
  have hne : (example62Scheme n).uncachedPairs.Nonempty := by
    let c0 : Fin n := ⟨0, by omega⟩
    rcases ((example62Scheme n).mem_colorClass_iff c0 _).mp
      ((mem_colorClass_example62Scheme_iff (by omega) c0 c0 (cyclicShift c0 1)).mpr
        (Or.inr ⟨rfl, rfl⟩)) with ⟨hunc, _⟩
    exact ⟨(c0, cyclicShift c0 1), ((example62Scheme n).mem_uncachedPairs_iff _).mpr hunc⟩
  have hmax : (example62Scheme n).maxLocalColorCount = 3 := by
    rw [GeneralizedRainbowScheme.maxLocalColorCount_def]; split_ifs
    refine le_antisymm
      (Finset.sup'_le hne _ (fun p hp ↦ (example62_localColorCount_eq_three hn p hp).le)) ?_
    rcases hne with ⟨p, hp⟩
    exact (example62_localColorCount_eq_three hn p hp).symm.trans_le
      (Finset.le_sup' (fun q : Fin n × Fin n ↦ (example62Scheme n).localColorCount q.1 q.2) hp)
  rw [hmax]; omega

/-- **Remark VI.3 (line 678)**:
For every `n ≥ 5`, each work node `a : Fin n` in `example62Scheme n` caches `n - 2` files. -/
theorem example62_card_cachedPackets {n : ℕ} [NeZero n] (hn : 5 ≤ n) (a : Fin n) :
    ((example62Scheme n).cachedPackets a).card = n - 2 := by
  have hunc : (example62Scheme n).uncachedPackets a = {cyclicShift a 1, cyclicShift a 2} := by
    ext j; rw [GeneralizedRainbowScheme.mem_uncachedPackets_iff, mem_insert, mem_singleton]
    exact example62_op_mem_coloredSet_iff (by omega) a j
  have hcard_unc : ((example62Scheme n).uncachedPackets a).card = 2 := by
    rw [hunc, card_pair (cyclicShift_ne_of_lt a (by omega) (by omega) (by omega))]
  have hsum := (example62Scheme n).card_cachedPackets_add_card_uncachedPackets a
  rw [Fintype.card_fin, hcard_unc] at hsum; omega

/-- **Remark VI.3 (line 678)**:
For every `n ≥ 5`, the computation load of `example62Scheme n` is `r = n - 2`. -/
theorem example62_computationLoad {n : ℕ} [NeZero n] (hn : 5 ≤ n) :
    computationLoad (example62Scheme n).cachedPackets = ((n - 2 : ℕ) : ℝ) := by
  rw [computationLoad_of_const_card (example62Scheme n).cachedPackets
    (example62_card_cachedPackets hn)]
  simp only [Fintype.card_fin]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp [hn0]

/-- **Example VI.2 (lines 672--674) for all $n \ge 5$**:
Single-node shuffle decomposition of `example62Scheme n` with the `(n - 1) × n` bidiagonal MDS
matrix `example62BidiagonalMatrix n (ZMod 2)`, where work node `(r + 2) mod n` sends row `r`
(`r : Fin (n - 1)`) directly as a single transmission (`m' = n - 1 < n = |Φ|`). -/
def example62Decomposition (n : ℕ) [NeZero n] (hn : 5 ≤ n) :
    SingleNodeShuffleDecomposition
      (example62Scheme n) (example62BidiagonalMatrix n (ZMod 2)) (Fin (n - 1)) where
  sender r := ⟨(r.1 + 2) % n, Nat.mod_lt _ (by omega)⟩
  coeff r a b :=
    (if (a, b) ∈ (example62Scheme n).colorClass ⟨r.1, by omega⟩ then 1 else 0) +
      (if (a, b) ∈ (example62Scheme n).colorClass ⟨r.1 + 1, by omega⟩ then 1 else 0)
  recon r s := if r = s then 1 else 0
  supp_subset_cached r a b hne := by
    rw [mem_cachedPackets_example62Scheme_iff (by omega)]
    have hmem : (a, b) ∈ (example62Scheme n).colorClass ⟨r.1, by omega⟩ ∨
        (a, b) ∈ (example62Scheme n).colorClass ⟨r.1 + 1, by omega⟩ := by
      by_contra hnor; push Not at hnor; simp [hnor.1, hnor.2] at hne
    have hoff : cyclicOffset ⟨r.1, by omega⟩ b ≤ 2 := by
      let c0 : Fin n := ⟨r.1, by omega⟩
      let c1 : Fin n := ⟨r.1 + 1, by omega⟩
      have hc1 : c1 = cyclicShift c0 1 := Fin.ext (by
        dsimp [c0, c1, cyclicShift]; rw [Nat.mod_eq_of_lt (by omega)])
      rcases hmem with h0 | h1
      · rw [mem_colorClass_example62Scheme_iff (by omega) c0 a b] at h0
        rcases h0 with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · have h00 : cyclicOffset c0 c0 = 0 := by
            simpa [cyclicShift_zero] using cyclicOffset_cyclicShift c0 (by omega : 0 < n)
          change cyclicOffset c0 c0 ≤ 2; omega
        · change cyclicOffset c0 (cyclicShift c0 1) ≤ 2
          rw [cyclicOffset_cyclicShift c0 (by omega)]; omega
      · rw [mem_colorClass_example62Scheme_iff (by omega) c1 a b] at h1
        rcases h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · change cyclicOffset c0 c1 ≤ 2
          rw [hc1, cyclicOffset_cyclicShift c0 (by omega)]; omega
        · change cyclicOffset c0 (cyclicShift c1 1) ≤ 2
          rw [hc1, cyclicShift_add, cyclicOffset_cyclicShift c0 (by omega)]
    exact example62_relayNode_stores_row_files hn r b hoff
  recon_eq_mdsBroadcast v r := by
    rw [sum_eq_single r (fun s _ hsr ↦ by simp [hsr.symm])
      (fun hnot ↦ False.elim (hnot (mem_univ r)))]
    simp only [↓reduceIte, one_mul]
    calc (∑ a : Fin n, ∑ b : Fin n,
          ((if (a, b) ∈ (example62Scheme n).colorClass ⟨r.1, by omega⟩ then (1 : ZMod 2) else 0) +
            (if (a, b) ∈ (example62Scheme n).colorClass ⟨r.1 + 1, by omega⟩ then 1 else 0)) *
              v a b)
        = (example62Scheme n).colorPacket id v ⟨r.1, by omega⟩ +
            (example62Scheme n).colorPacket id v ⟨r.1 + 1, by omega⟩ := by
          rw [SingleNodeShuffleDecomposition.colorPacket_id_eq_sum_ite,
            SingleNodeShuffleDecomposition.colorPacket_id_eq_sum_ite, ← sum_add_distrib]
          exact sum_congr rfl (fun a _ ↦ by
            rw [← sum_add_distrib]; exact sum_congr rfl (fun b _ ↦ by ring))
      _ = ∑ c : Fin n, (example62Scheme n).colorPacket id v c *
            example62BidiagonalMatrix n (ZMod 2) r c :=
          (sum_mul_example62BidiagonalMatrix ((example62Scheme n).colorPacket id v) r).symm
      _ = (example62Scheme n).mdsBroadcast (example62BidiagonalMatrix n (ZMod 2)) id v r := by
          simp [GeneralizedRainbowScheme.mdsBroadcast_def, mulVec, dotProduct, mul_comm]

/-- **Reduce-phase recovery for Example VI.2 ($n \ge 5$)**:
For every `n ≥ 5`, every work node `a : Fin n` uniquely recovers all intermediate values `v a b`
from its `n - 2` locally mapped files and the `n - 1` single-node shuffle messages of
`example62Decomposition n hn`. -/
theorem example62_recover_intermediateValue {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    {v₁ v₂ : Fin n → Fin n → ZMod 2} {a : Fin n}
    (hcache : ∀ (a' b : Fin n), b ∈ (example62Scheme n).cachedPackets a → v₁ a' b = v₂ a' b)
    (hmsg : (example62Decomposition n hn).shuffleMsg v₁ =
      (example62Decomposition n hn).shuffleMsg v₂)
    (b : Fin n) :
    v₁ a b = v₂ a b := by
  have hloc : ((example62Scheme n).localColors a).card ≤ n - 1 := by
    rw [example62_card_localColors hn a]
    omega
  exact (example62Decomposition n hn).eq_intermediateValue_of_shuffleMsg_eq
    (example62_isRainbowColoring hn) (isMDSDeliveryMatrix_example62BidiagonalMatrix n (ZMod 2))
    hloc hcache hmsg b

/-! ### 4. Concrete $n = 5$ Instance of Example VI.2 ($m(a, b) = 3, m = 4, L = 4 / 25$) -/

/-- The colored set `Ĉ = binom(Fin 5, 4)` of all `4`-element cyclic intervals in `Fin 5` for the
`n = 5` instance of Example VI.2 (line 659). -/
def example62ColoredSet5 : Finset (Finset (Fin 5)) :=
  (Finset.univ : Finset (Fin 5)).image cyclicColoredInterval

/-- The color assignment `φ : Finset (Fin 5) → Fin 5` mapping each `4`-element cyclic interval
`[c : c + 3] mod 5 = Fin 5 \ {c + 4}` to its starting index `c : Fin 5` (Example VI.2, line 672). -/
def example62ElementColor5 (C : Finset (Fin 5)) : Fin 5 :=
  if C = cyclicColoredInterval 0 then 0
  else if C = cyclicColoredInterval 1 then 1
  else if C = cyclicColoredInterval 2 then 2
  else if C = cyclicColoredInterval 3 then 3
  else 4

/-- The generalized rainbow scheme of Example VI.2 at `n = 5` with `𝒜 = Fin 5`, `ℬ = Fin 5` (via
`cyclicIntervalPacket`), union operation `insert a (cyclicIntervalPacket j)`, and `|Φ| = 5`
colors. -/
def example62Scheme5 :
    GeneralizedRainbowScheme (Fin 5) (Fin 5) (Finset (Fin 5)) (Fin 5) :=
  GeneralizedRainbowScheme.ofElementColoring
    (fun a j ↦ insert a (cyclicIntervalPacket j)) example62ColoredSet5 example62ElementColor5

/-- **Example VI.2 (lines 660--663) at $n = 5$**:
`example62Scheme5` satisfies `IsRainbowColoring`, has `|Φ| = 5` active colors, every uncached pair
`(a, b)` has `m(a, b) = localColorCount a b = 3` (Equation on line 661), and therefore
`m = deliveryCount = |Φ| - 1 = 4` (line 663). -/
theorem example62_n5_localColorCount_eq_three :
    example62Scheme5.IsRainbowColoring ∧
      example62Scheme5.activeColors.card = 5 ∧
      (∀ p ∈ example62Scheme5.uncachedPairs, example62Scheme5.localColorCount p.1 p.2 = 3) ∧
      example62Scheme5.deliveryCount = 4 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro p₁ p₂ hp₁ hp₂ hcol hne
  revert p₁ p₂ hp₁ hp₂ hcol hne
  decide

/-- **Example VI.2 (lines 672--674) at $n = 5$**:
Single-node shuffle decomposition of `example62Scheme5` with the `4 × 5` bidiagonal MDS matrix
`example62BidiagonalMatrix 5 (ZMod 2)`, where work node `r + 2 mod 5` sends row `r` (`r : Fin 4`)
directly as a single transmission (`m' = 4 < 5 = |Φ|`). -/
def example62Decomposition5 :
    SingleNodeShuffleDecomposition
      example62Scheme5 (example62BidiagonalMatrix 5 (ZMod 2)) (Fin 4) where
  sender r := ⟨(r.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩
  coeff r a b :=
    (if (a, b) ∈ example62Scheme5.colorClass ⟨r.1, by omega⟩ then 1 else 0) +
      (if (a, b) ∈ example62Scheme5.colorClass ⟨r.1 + 1, by omega⟩ then 1 else 0)
  recon r s := if r = s then 1 else 0
  supp_subset_cached := by
    have h : ∀ (r : Fin 4) (a b : Fin 5),
        ((if (a, b) ∈ example62Scheme5.colorClass ⟨r.1, by omega⟩ then (1 : ZMod 2) else 0) +
          (if (a, b) ∈ example62Scheme5.colorClass ⟨r.1 + 1, by omega⟩ then 1 else 0)) ≠ 0 →
          b ∈ example62Scheme5.cachedPackets ⟨(r.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩ := by
      decide
    exact h
  recon_eq_mdsBroadcast v r := by
    have hr : r ∈ (Finset.univ : Finset (Fin 4)) := mem_univ r
    rw [sum_eq_single r (fun s _ hsr ↦ by simp [hsr.symm]) (fun hnot ↦ False.elim (hnot hr))]
    simp only [↓reduceIte, one_mul]
    have hsplit :
        (∑ a : Fin 5, ∑ b : Fin 5,
          ((if (a, b) ∈ example62Scheme5.colorClass ⟨r.1, by omega⟩ then (1 : ZMod 2) else 0) +
            (if (a, b) ∈ example62Scheme5.colorClass ⟨r.1 + 1, by omega⟩ then 1 else 0)) * v a b) =
          example62Scheme5.colorPacket id v ⟨r.1, by omega⟩ +
            example62Scheme5.colorPacket id v ⟨r.1 + 1, by omega⟩ := by
      rw [SingleNodeShuffleDecomposition.colorPacket_id_eq_sum_ite,
        SingleNodeShuffleDecomposition.colorPacket_id_eq_sum_ite, ← sum_add_distrib]
      refine sum_congr rfl (fun a _ ↦ ?_)
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun b _ ↦ ?_)
      ring
    rw [hsplit]
    have hmds : example62Scheme5.mdsBroadcast (example62BidiagonalMatrix 5 (ZMod 2)) id v r =
        example62Scheme5.colorPacket id v ⟨r.1, by omega⟩ +
          example62Scheme5.colorPacket id v ⟨r.1 + 1, by omega⟩ := by
      calc example62Scheme5.mdsBroadcast (example62BidiagonalMatrix 5 (ZMod 2)) id v r
          = ∑ c : Fin 5, example62Scheme5.colorPacket id v c *
              example62BidiagonalMatrix 5 (ZMod 2) r c := by
            simp [GeneralizedRainbowScheme.mdsBroadcast_def, mulVec, dotProduct, mul_comm]
        _ = example62Scheme5.colorPacket id v ⟨r.1, by omega⟩ +
              example62Scheme5.colorPacket id v ⟨r.1 + 1, by omega⟩ :=
            sum_mul_example62BidiagonalMatrix (example62Scheme5.colorPacket id v) r
    exact hmds.symm

section Remark33Witness

open scoped GeneralizedRainbowScheme

/-- **Remark III.3 strict-inequality witness (`main.tex:247--249`)**:
On `example62Scheme5`, `localChromaticNumber example62Scheme5.compIndexDigraph ≤ 3 < 4 =
example62Scheme5.deliveryCount`, showing that the delivery constant `m` can strictly exceed the
local chromatic number `χ_l(Ḡ_d)` when `|Φ| - 1 > maxLocalColorCount`. -/
theorem example62_n5_localChromaticNumber_lt_deliveryCount :
    localChromaticNumber example62Scheme5.compIndexDigraph ≤ 3 ∧
      3 < example62Scheme5.deliveryCount ∧
      localChromaticNumber example62Scheme5.compIndexDigraph < example62Scheme5.deliveryCount := by
  have hle : localChromaticNumber example62Scheme5.compIndexDigraph ≤
      example62Scheme5.maxLocalColorCount :=
    (example62Scheme5.localChromaticNumber_compIndexDigraph_le
      example62_n5_localColorCount_eq_three.1).1
  have hmax : example62Scheme5.maxLocalColorCount = 3 := by decide
  have hdel : example62Scheme5.deliveryCount = 4 :=
    example62_n5_localColorCount_eq_three.2.2.2
  rw [hmax] at hle
  rw [hdel]
  exact ⟨hle, by omega, by omega⟩

end Remark33Witness

end CyclicFamily

end Papers.arxiv_2209_04647
