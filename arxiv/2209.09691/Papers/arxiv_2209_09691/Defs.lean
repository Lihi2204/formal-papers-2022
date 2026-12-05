module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Shi, Zhengyi Jiang, Zhongyi Huang, Bo
   Bai, Hanxu Hou, "Two Piggybacking Codes with Flexible Sub-Packetization to Achieve Lower
   Repair Bandwidth", arXiv:2209.09691 (v1), https://arxiv.org/abs/2209.09691. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ArrayCode
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Combinatorial Partitions, Systematic MDS Encoders, and Index Bijections

This module provides foundational definitions and lemmas shared across the formalization of
Shi, Jiang, Huang, Bai, and Hou (`arXiv:2209.09691v1`):

* Balanced consecutive partitions `phiSize`, `phiOffset`, and `phiSet` of `Fin N` into `L`
  disjoint subsets of sizes `⌈N / L⌉` and `⌊N / L⌋`, together with their cardinality sum
  identity, membership classification `phiPartOf`, and divisibility specialization.
* Systematic `(n, k)` MDS encoding `encodeMDS`, parity extraction `paritySym`, and linear
  `k`-subset recovery `mdsRecoverLinear` for any `(n, k)` MDS code `C₀ : LinearCode F (Fin n)`
  over an arbitrary field `F`.
* Row-major bijection `offDiagIdx` / `offDiagInv` between off-diagonal pairs `(x, i)` in
  `Fin r × Fin r` (`x ≠ i`) and `Fin (r * (r - 1))`, including the modular non-collision property
  `(offDiagIdx r x i hxi).1 % r ≠ i.1`.
* Concrete prime-field Reed–Solomon base codes `rsBaseCode` over `ZMod p`.

## Main declarations

* `Papers.arxiv_2209_09691.phiSize`, `Papers.arxiv_2209_09691.phiOffset`,
  `Papers.arxiv_2209_09691.phiSet`, `Papers.arxiv_2209_09691.phiPartOf`:
  balanced consecutive partition of `Fin N` into `L` parts.
* `Papers.arxiv_2209_09691.phiSize_sum_identity`:
  the partition size sum identity `⌈N/L⌉ (N - ⌊N/L⌋ L) + ⌊N/L⌋ ((⌊N/L⌋ + 1) L - N) = N`.
* `Papers.arxiv_2209_09691.encodeMDS`, `Papers.arxiv_2209_09691.paritySym`,
  `Papers.arxiv_2209_09691.mdsRecoverLinear`:
  systematic encoding, parity extraction, and `k`-coordinate recovery for `(n, k)` MDS codes.
* `Papers.arxiv_2209_09691.offDiagIdx`, `Papers.arxiv_2209_09691.offDiagInv`,
  `Papers.arxiv_2209_09691.offDiagIdx_mod_ne`:
  bijection from off-diagonal pairs `(x, i)` (`x ≠ i`) to `Fin (r * (r - 1))`.
* `Papers.arxiv_2209_09691.rsBaseCode`:
  concrete prime-field Reed–Solomon base `(n, k)` MDS code.

## Source correspondence

* `piggyback-v9.tex`:
  * Section II (, lines 206–216): balanced partition `\Phi_1, \dots, \Phi_L`
    of `n` nodes and size identity.
  * Section IV (, lines 527–533): balanced partition `\Phi_1, \dots, \Phi_L`
    of `k` data nodes and off-diagonal piggyback indexing.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_09691

open TauCeti

/-! ### Balanced consecutive partitions -/

section BalancedPartition

/-- Size `|\Phi_b|` of the `b`-th part (`0`-indexed) when partitioning `N` items into `L`
balanced subsets: the first `N % L` parts have size `⌈N / L⌉ = N / L + 1` and the remaining
parts have size `⌊N / L⌋ = N / L`. -/
def phiSize (N L : ℕ) (b : Fin L) : ℕ :=
  if b.1 < N % L then N / L + 1 else N / L

/-- Defining equation for `phiSize`. -/
theorem phiSize_def (N L : ℕ) (b : Fin L) :
    phiSize N L b = if b.1 < N % L then N / L + 1 else N / L := rfl

/-- When `L` divides `N`, every part `phiSize N L b` has size `N / L`. -/
@[simp]
theorem phiSize_eq_of_dvd {N L : ℕ} (hdvd : L ∣ N) (b : Fin L) :
    phiSize N L b = N / L := by
  simp [phiSize_def, Nat.mod_eq_zero_of_dvd hdvd]

/-- When `1 ≤ L`, the last part `b = ⟨L - 1, _⟩` has size `N / L`. -/
@[simp]
theorem phiSize_last (N : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    phiSize N L ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ = N / L := by
  have hmod : N % L < L := Nat.mod_lt N hL
  have hnot : ¬ (L - 1 < N % L) := by omega
  simp [phiSize_def, hnot]

/-- Ceiling-floor sum identity `⌈N/L⌉ (N - ⌊N/L⌋ L) + ⌊N/L⌋ ((⌊N/L⌋ + 1) L - N) = N` for `1 ≤ L`,
using `⌈N / L⌉ = (N + L - 1) / L`. -/
theorem phiSize_sum_identity (N : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    ((N + L - 1) / L) * (N - (N / L) * L) +
      (N / L) * (((N / L) + 1) * L - N) = N := by
  have hdiv : L * (N / L) + N % L = N := Nat.div_add_mod N L
  have hcomm : (N / L) * L = L * (N / L) := mul_comm _ _
  have hmod : N % L < L := Nat.mod_lt N hL
  by_cases hrem : N % L = 0
  · have h1 : N - (N / L) * L = 0 := by omega
    have h2 : ((N / L) + 1) * L - N = L := by
      have : ((N / L) + 1) * L = L * (N / L) + L := by ring
      omega
    rw [h1, h2, mul_zero, zero_add, hcomm]
    omega
  · have hceil : (N + L - 1) / L = N / L + 1 := by
      have heq : N + L - 1 = (N / L + 1) * L + (N % L - 1) := by
        have : (N / L + 1) * L = L * (N / L) + L := by ring
        omega
      rw [heq, mul_comm (N / L + 1) L, Nat.mul_add_div (by omega : 0 < L),
        Nat.div_eq_of_lt (by omega : N % L - 1 < L), add_zero]
    have h1 : N - (N / L) * L = N % L := by omega
    have h2 : ((N / L) + 1) * L - N = L - N % L := by
      have : ((N / L) + 1) * L = L * (N / L) + L := by ring
      omega
    rw [hceil, h1, h2]
    have hmul : (N / L + 1) * (N % L) + (N / L) * (L - N % L) = L * (N / L) + N % L := by
      have hle : N % L ≤ L := le_of_lt hmod
      zify [hle]
      ring
    omega

/-- Cumulative offset `∑_{a < j} phiSize N L a` for `0 ≤ j ≤ L`. -/
def phiOffset (N L j : ℕ) : ℕ :=
  if j ≤ N % L then j * (N / L + 1) else j * (N / L) + N % L

/-- Defining equation for `phiOffset`. -/
theorem phiOffset_def (N L j : ℕ) :
    phiOffset N L j = if j ≤ N % L then j * (N / L + 1) else j * (N / L) + N % L := rfl

@[simp]
theorem phiOffset_zero (N L : ℕ) : phiOffset N L 0 = 0 := by
  simp [phiOffset_def]

/-- Recurrence `phiOffset N L (b.1 + 1) = phiOffset N L b.1 + phiSize N L b` for `b : Fin L`. -/
theorem phiOffset_succ (N L : ℕ) (b : Fin L) :
    phiOffset N L (b.1 + 1) = phiOffset N L b.1 + phiSize N L b := by
  simp only [phiOffset_def, phiSize_def]
  by_cases hlt : b.1 < N % L
  · have h1 : b.1 + 1 ≤ N % L := hlt
    have h2 : b.1 ≤ N % L := le_of_lt hlt
    simp only [h1, h2, hlt, ite_true]
    ring
  · have h1 : ¬ (b.1 + 1 ≤ N % L) := by omega
    simp only [h1, hlt, ite_false]
    by_cases heq : b.1 = N % L
    · rw [heq]
      simp only [le_refl, ite_true]
      ring
    · have h2 : ¬ (b.1 ≤ N % L) := by omega
      simp only [h2, ite_false]
      ring

/-- At `j = L` (with `1 ≤ L`), `phiOffset N L L = N`. -/
@[simp]
theorem phiOffset_last (N : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    phiOffset N L L = N := by
  have hmod : N % L < L := Nat.mod_lt N hL
  have hnot : ¬ (L ≤ N % L) := by omega
  have hdiv : L * (N / L) + N % L = N := Nat.div_add_mod N L
  simp only [phiOffset_def, hnot, ite_false]
  exact hdiv

/-- Monotonicity of `phiOffset N L`. -/
theorem phiOffset_mono (N L : ℕ) {i j : ℕ} (hij : i ≤ j) :
    phiOffset N L i ≤ phiOffset N L j := by
  simp only [phiOffset_def]
  split_ifs with h1 h2 h2
  · exact Nat.mul_le_mul_right _ hij
  · have hlt : N % L < j := by omega
    have hmul : i * (N / L) ≤ j * (N / L) := Nat.mul_le_mul_right _ hij
    have : i * (N / L + 1) = i * (N / L) + i := by ring
    omega
  · omega
  · have hmul : i * (N / L) ≤ j * (N / L) := Nat.mul_le_mul_right _ hij
    omega

/-- Strict monotonicity of `phiOffset N L` when `1 ≤ N / L` (i.e. `L ≤ N`). -/
theorem phiOffset_strictMono {N L : ℕ} (hL : 1 ≤ L) (hNL : L ≤ N) {i j : ℕ} (hij : i < j) :
    phiOffset N L i < phiOffset N L j := by
  have hpos : 1 ≤ N / L := Nat.div_pos hNL (by omega)
  simp only [phiOffset_def]
  split_ifs with h1 h2 h2
  · exact Nat.mul_lt_mul_of_pos_right hij (by omega)
  · have hlt : N % L < j := by omega
    have hmul : i * (N / L) + N / L ≤ j * (N / L) := by
      have hsucc : (i + 1) * (N / L) ≤ j * (N / L) := Nat.mul_le_mul_right _ hij
      have hring : (i + 1) * (N / L) = i * (N / L) + N / L := by ring
      omega
    have : i * (N / L + 1) = i * (N / L) + i := by ring
    omega
  · omega
  · have hmul : i * (N / L) + N / L ≤ j * (N / L) := by
      have hsucc : (i + 1) * (N / L) ≤ j * (N / L) := Nat.mul_le_mul_right _ hij
      have hring : (i + 1) * (N / L) = i * (N / L) + N / L := by ring
      omega
    omega

/-- Upper bound `phiOffset N L j ≤ N` for `j ≤ L` and `1 ≤ L`. -/
theorem phiOffset_le_self (N : ℕ) {L : ℕ} (hL : 1 ≤ L) {j : ℕ} (hj : j ≤ L) :
    phiOffset N L j ≤ N :=
  (phiOffset_mono N L hj).trans_eq (phiOffset_last N hL)

/-- The `b`-th subset `\Phi_b` (`0`-indexed) of `Fin N` in the balanced partition into `L` parts. -/
def phiSet (N L : ℕ) (b : Fin L) : Set (Fin N) :=
  { t : Fin N | phiOffset N L b.1 ≤ t.1 ∧ t.1 < phiOffset N L (b.1 + 1) }

/-- Defining predicate for `phiSet`. -/
theorem phiSet_def (N L : ℕ) (b : Fin L) :
    phiSet N L b = { t : Fin N | phiOffset N L b.1 ≤ t.1 ∧ t.1 < phiOffset N L (b.1 + 1) } := rfl

/-- Membership characterization for `phiSet`. -/
@[simp, grind =]
theorem mem_phiSet_iff {N L : ℕ} {b : Fin L} {t : Fin N} :
    t ∈ phiSet N L b ↔ phiOffset N L b.1 ≤ t.1 ∧ t.1 < phiOffset N L (b.1 + 1) := Iff.rfl

/-- Distinct parts `phiSet N L b₁` and `phiSet N L b₂` are disjoint. -/
theorem phiSet_disjoint (N L : ℕ) {b₁ b₂ : Fin L} (hne : b₁ ≠ b₂) :
    Disjoint (phiSet N L b₁) (phiSet N L b₂) := by
  rw [Set.disjoint_left]
  intro t ht1 ht2
  rw [mem_phiSet_iff] at ht1 ht2
  rcases lt_trichotomy b₁.1 b₂.1 with hlt | heq | hgt
  · have hle : phiOffset N L (b₁.1 + 1) ≤ phiOffset N L b₂.1 :=
      phiOffset_mono N L (Nat.succ_le_of_lt hlt)
    omega
  · exact hne (Fin.ext heq)
  · have hle : phiOffset N L (b₂.1 + 1) ≤ phiOffset N L b₁.1 :=
      phiOffset_mono N L (Nat.succ_le_of_lt hgt)
    omega

/-- Every `t : Fin N` belongs to `phiSet N L b` for a unique `b : Fin L` when `1 ≤ L`. -/
theorem existsUnique_mem_phiSet {N L : ℕ} (hL : 1 ≤ L) (t : Fin N) :
    ∃! b : Fin L, t ∈ phiSet N L b := by
  have hex : ∀ m : ℕ, 1 ≤ m → m ≤ L → t.1 < phiOffset N L m →
      ∃ b : Fin L, b.1 < m ∧ t ∈ phiSet N L b := by
    intro m hm1 hmL hlt
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨⟨0, hmL⟩, Nat.zero_lt_one, ?_⟩
        rw [mem_phiSet_iff, phiOffset_zero]
        exact ⟨Nat.zero_le _, hlt⟩
      · by_cases hmid : t.1 < phiOffset N L m
        · obtain ⟨b, hbm, hmem⟩ := ih (by omega) (by omega) hmid
          exact ⟨b, by omega, hmem⟩
        · refine ⟨⟨m, hmL⟩, Nat.lt_succ_self m, ?_⟩
          rw [mem_phiSet_iff]
          dsimp
          exact ⟨by omega, hlt⟩
  have htL : t.1 < phiOffset N L L := by
    rw [phiOffset_last N hL]
    exact t.2
  obtain ⟨b, _, hb⟩ := hex L hL le_rfl htL
  refine ⟨b, hb, fun b' hb' ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (phiSet_disjoint N L hne) hb' hb

/-- The unique part index `b : Fin L` containing `t : Fin N` when `1 ≤ L`. -/
noncomputable def phiPartOf {N L : ℕ} (hL : 1 ≤ L) (t : Fin N) : Fin L :=
  (existsUnique_mem_phiSet hL t).choose

/-- `t` belongs to `phiSet N L (phiPartOf hL t)`. -/
theorem mem_phiSet_phiPartOf {N L : ℕ} (hL : 1 ≤ L) (t : Fin N) :
    t ∈ phiSet N L (phiPartOf hL t) :=
  (existsUnique_mem_phiSet hL t).choose_spec.1

/-- Uniqueness characterization of `phiPartOf`. -/
theorem phiPartOf_eq_of_mem {N L : ℕ} (hL : 1 ≤ L) {t : Fin N} {b : Fin L}
    (ht : t ∈ phiSet N L b) :
    phiPartOf hL t = b :=
  ((existsUnique_mem_phiSet hL t).choose_spec.2 b ht).symm

/-- Exact cardinality `(phiSet N L b).ncard = phiSize N L b` when `1 ≤ L`. -/
theorem ncard_phiSet {N L : ℕ} (hL : 1 ≤ L) (b : Fin L) :
    (phiSet N L b).ncard = phiSize N L b := by
  let f : Fin (phiSize N L b) → Fin N := fun ℓ ↦
    ⟨phiOffset N L b.1 + ℓ.1, by
      have h1 : phiOffset N L b.1 + ℓ.1 < phiOffset N L (b.1 + 1) := by
        rw [phiOffset_succ]
        omega
      exact h1.trans_le (phiOffset_le_self N hL b.2)⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    have hv := congrArg Fin.val hxy
    dsimp [f] at hv
    exact Fin.ext (by omega)
  have hrange : Set.range f = phiSet N L b := by
    ext t
    simp only [Set.mem_range, mem_phiSet_iff, phiOffset_succ]
    constructor
    · rintro ⟨ℓ, rfl⟩
      dsimp [f]
      exact ⟨Nat.le_add_right _ _, by omega⟩
    · rintro ⟨hlo, hhi⟩
      refine ⟨⟨t.1 - phiOffset N L b.1, by omega⟩, ?_⟩
      ext
      dsimp [f]
      omega
  rw [← hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- When `1 ≤ L` and `r ≤ N / L`, every node `t : Fin N` with `N - r ≤ t.1` (the `r` parity
nodes) belongs to the last subset `phiSet N L ⟨L - 1, _⟩`. -/
theorem mem_phiSet_last_of_ge {N L r : ℕ} (hL : 1 ≤ L) (hr : r ≤ N / L)
    (t : Fin N) (ht : N - r ≤ t.1) :
    t ∈ phiSet N L ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ := by
  have hlast : phiOffset N L (L - 1 + 1) = N := by
    rw [Nat.sub_add_cancel hL]
    exact phiOffset_last N hL
  have hprev : phiOffset N L (L - 1) = N - N / L := by
    have hsucc := phiOffset_succ N L ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
    dsimp at hsucc
    rw [hlast, phiSize_last N hL] at hsucc
    omega
  rw [mem_phiSet_iff]
  dsimp
  rw [hlast, hprev]
  exact ⟨by omega, t.2⟩

/-- When `1 ≤ L`, `r ≤ N / L`, and `b.1 < L - 1`, every node `t ∈ phiSet N L b` satisfies
`t.1 < N - r` (i.e., `phiSet N L b` contains only data nodes). -/
theorem lt_of_mem_phiSet_of_lt_last {N L r : ℕ} (hL : 1 ≤ L) (hr : r ≤ N / L)
    {b : Fin L} (hb : b.1 < L - 1) {t : Fin N} (ht : t ∈ phiSet N L b) :
    t.1 < N - r := by
  have hlast : phiOffset N L (L - 1 + 1) = N := by
    rw [Nat.sub_add_cancel hL]
    exact phiOffset_last N hL
  have hprev : phiOffset N L (L - 1) = N - N / L := by
    have hsucc := phiOffset_succ N L ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
    dsimp at hsucc
    rw [hlast, phiSize_last N hL] at hsucc
    omega
  have hle : phiOffset N L (b.1 + 1) ≤ phiOffset N L (L - 1) :=
    phiOffset_mono N L (by omega)
  rw [mem_phiSet_iff] at ht
  omega

/-- Local position `0 ≤ ℓ < phiSize N L b` of a node `t ∈ phiSet N L b`. -/
def localIndexOf {N L : ℕ} {b : Fin L} {t : Fin N} (ht : t ∈ phiSet N L b) :
    Fin (phiSize N L b) :=
  ⟨t.1 - phiOffset N L b.1, by
    rw [mem_phiSet_iff, phiOffset_succ] at ht
    omega⟩

@[simp]
theorem localIndexOf_val {N L : ℕ} {b : Fin L} {t : Fin N} (ht : t ∈ phiSet N L b) :
    (localIndexOf ht).1 = t.1 - phiOffset N L b.1 := rfl

theorem offset_add_localIndexOf {N L : ℕ} {b : Fin L} {t : Fin N} (ht : t ∈ phiSet N L b) :
    phiOffset N L b.1 + (localIndexOf ht).1 = t.1 := by
  rw [mem_phiSet_iff] at ht
  dsimp [localIndexOf]
  omega

end BalancedPartition

/-! ### Systematic `(n, k)` MDS encoding and `k`-subset recovery -/

section SystematicMDS

variable {F : Type*} [Field F] [DecidableEq F] {n k : ℕ}

/-- The set `{i : Fin n | i.1 < k}` of the first `k` coordinates. -/
def dataCoordSet (n k : ℕ) : Set (Fin n) :=
  { i : Fin n | i.1 < k }

/-- Defining equation for `dataCoordSet`. -/
theorem dataCoordSet_def (n k : ℕ) :
    dataCoordSet n k = { i : Fin n | i.1 < k } := rfl

@[simp, grind =]
theorem mem_dataCoordSet_iff {i : Fin n} :
    i ∈ dataCoordSet n k ↔ i.1 < k := Iff.rfl

/-- Cardinality of `dataCoordSet n k` when `k ≤ n`. -/
theorem ncard_dataCoordSet (hk : k ≤ n) :
    (dataCoordSet n k).ncard = k := by
  let f : Fin k → Fin n := fun j ↦ ⟨j.1, j.2.trans_le hk⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    have hv := congrArg Fin.val hxy
    dsimp [f] at hv
    exact Fin.ext hv
  have hrange : Set.range f = dataCoordSet n k := by
    ext i
    simp only [Set.mem_range, mem_dataCoordSet_iff]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.2, fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩⟩
  rw [← hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Canonical equivalence `Fin k ≃ dataCoordSet n k` when `k ≤ n`. -/
def dataCoordEquiv (hk : k ≤ n) : Fin k ≃ dataCoordSet n k where
  toFun j := ⟨⟨j.1, j.2.trans_le hk⟩, j.2⟩
  invFun i := ⟨i.1.1, i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- For any `(n, k)` MDS linear code `C₀ : LinearCode F (Fin n)` (`IsMDS C₀` and
`Module.finrank F C₀ = k`), the first `k` coordinates form an information set. -/
theorem isInformationSet_dataCoordSet {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k) :
    TauCeti.IsInformationSet C₀ (dataCoordSet n k) := by
  have hk : k ≤ n := by
    simpa [hdim, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C₀
  exact (TauCeti.isMDS_iff_forall_isInformationSet hMDS.ne_bot).mp hMDS
    (dataCoordSet n k) (hdim.symm ▸ ncard_dataCoordSet hk)

/-- Systematic `F`-linear encoder `(Fin k → F) →ₗ[F] (Fin n → F)` sending a `k`-symbol message
`a` to the unique codeword in `C₀` whose first `k` coordinates equal `a`. -/
noncomputable def encodeMDS {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k) :
    (Fin k → F) →ₗ[F] (Fin n → F) :=
  have hk : k ≤ n := by
    simpa [hdim, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C₀
  C₀.subtype.comp
    ((isInformationSet_dataCoordSet hMDS hdim).equiv.symm.toLinearMap.comp
      (LinearEquiv.funCongrLeft F F (dataCoordEquiv hk).symm).toLinearMap)

/-- Every codeword produced by `encodeMDS hMDS hdim` lies in `C₀`. -/
theorem encodeMDS_mem {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k) (a : Fin k → F) :
    encodeMDS hMDS hdim a ∈ C₀ :=
  ((isInformationSet_dataCoordSet hMDS hdim).equiv.symm _).2

/-- On the first `k` coordinates (`i.1 < k`), `encodeMDS hMDS hdim a i` equals `a ⟨i.1, hi⟩`. -/
@[simp]
theorem encodeMDS_data {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (a : Fin k → F) (i : Fin n) (hi : i.1 < k) :
    encodeMDS hMDS hdim a i = a ⟨i.1, hi⟩ := by
  have hk : k ≤ n := by
    simpa [hdim, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C₀
  have h1 := (isInformationSet_dataCoordSet hMDS hdim).equiv_symm_apply
    ((LinearEquiv.funCongrLeft F F (dataCoordEquiv hk).symm) a) ⟨i, hi⟩
  simpa [encodeMDS, dataCoordEquiv] using h1

/-- Uniqueness of systematic encoding: any codeword `c ∈ C₀` agreeing with `a` on the first `k`
coordinates equals `encodeMDS hMDS hdim a`. -/
theorem encodeMDS_eq_of_mem_of_eq_on_data {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    {c : Fin n → F} (hc : c ∈ C₀) (a : Fin k → F)
    (ha : ∀ j : Fin k, c ⟨j.1, j.2.trans_le (by
      simpa [hdim, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C₀)⟩ = a j) :
    c = encodeMDS hMDS hdim a := by
  have hinfo := isInformationSet_dataCoordSet hMDS hdim
  have heq : (⟨c, hc⟩ : C₀) =
      ⟨encodeMDS hMDS hdim a, encodeMDS_mem hMDS hdim a⟩ := by
    apply hinfo.ext
    rintro ⟨i, hi⟩
    change c i = encodeMDS hMDS hdim a i
    rw [encodeMDS_data hMDS hdim a i hi]
    exact ha ⟨i.1, hi⟩
  exact congrArg Subtype.val heq

/-- The `j`-th parity symbol `f_{j+1}(a)` (`j : Fin (n - k)`) of `encodeMDS hMDS hdim a` at
coordinate `k + j.1`. -/
noncomputable def paritySym {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (j : Fin (n - k)) : (Fin k → F) →ₗ[F] F where
  toFun a :=
    have hk : k ≤ n := by
      simpa [hdim, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C₀
    encodeMDS hMDS hdim a ⟨k + j.1, by omega⟩
  map_add' a b := by simp
  map_smul' r a := by simp

/-- On the last `n - k` coordinates (`k ≤ i.1`), `encodeMDS hMDS hdim a i` equals
`paritySym hMDS hdim ⟨i.1 - k, _⟩ a`. -/
@[simp]
theorem encodeMDS_parity {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    (a : Fin k → F) (i : Fin n) (hi : k ≤ i.1) :
    encodeMDS hMDS hdim a i = paritySym hMDS hdim ⟨i.1 - k, by omega⟩ a :=
  congrArg (encodeMDS hMDS hdim a) (Fin.ext (by dsimp; omega))

/-- Linear `k`-subset recovery map `(S → F) →ₗ[F] (Fin k → F)` for any `k`-element coordinate
subset `S : Set (Fin n)` of an `(n, k)` MDS code `C₀`. -/
noncomputable def mdsRecoverLinear {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    {S : Set (Fin n)} (hS : S.ncard = k) : (S → F) →ₗ[F] (Fin k → F) :=
  have hk : k ≤ n := by
    simpa [hdim, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C₀
  have hinfoS : TauCeti.IsInformationSet C₀ S :=
    (TauCeti.isMDS_iff_forall_isInformationSet hMDS.ne_bot).mp hMDS S (hdim.symm ▸ hS)
  (LinearEquiv.funCongrLeft F F (dataCoordEquiv hk)).toLinearMap.comp
    ((isInformationSet_dataCoordSet hMDS hdim).equiv.toLinearMap.comp
      hinfoS.equiv.symm.toLinearMap)

/-- Evaluating `mdsRecoverLinear` on the restriction of `encodeMDS hMDS hdim a` to any
`k`-element subset `S` recovers the message `a`. -/
@[simp]
theorem mdsRecoverLinear_apply {C₀ : LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C₀) (hdim : Module.finrank F C₀ = k)
    {S : Set (Fin n)} (hS : S.ncard = k) (a : Fin k → F) :
    mdsRecoverLinear hMDS hdim hS (fun i : S ↦ encodeMDS hMDS hdim a i.1) = a := by
  have hk : k ≤ n := by
    simpa [hdim, Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C₀
  have hinfoS : TauCeti.IsInformationSet C₀ S :=
    (TauCeti.isMDS_iff_forall_isInformationSet hMDS.ne_bot).mp hMDS S (hdim.symm ▸ hS)
  have hcode : hinfoS.equiv.symm (fun i : S ↦ encodeMDS hMDS hdim a i.1) =
      ⟨encodeMDS hMDS hdim a, encodeMDS_mem hMDS hdim a⟩ := by
    apply hinfoS.ext
    intro i
    exact hinfoS.equiv_symm_apply _ i
  ext j
  dsimp [mdsRecoverLinear]
  change ((isInformationSet_dataCoordSet hMDS hdim).equiv
    (hinfoS.equiv.symm (fun i : S ↦ encodeMDS hMDS hdim a i.1))) (dataCoordEquiv hk j) = a j
  rw [hcode, (isInformationSet_dataCoordSet hMDS hdim).equiv_apply]
  exact encodeMDS_data hMDS hdim a ⟨j.1, j.2.trans_le hk⟩ j.2

end SystematicMDS

/-! ### Off-diagonal pair bijection -/

section OffDiagBijection

/-- Row-major index in `Fin (r * (r - 1))` assigned to an off-diagonal pair `(x, i)` in
`Fin r × Fin r` with `x ≠ i`. -/
def offDiagIdx (r : ℕ) (x i : Fin r) (hxi : x ≠ i) : Fin (r * (r - 1)) :=
  ⟨x.1 * (r - 1) + if i.1 < x.1 then i.1 else i.1 - 1, by
    have hr : 2 ≤ r := by
      have : x.1 ≠ i.1 := Fin.val_ne_of_ne hxi
      omega
    have hrem : (if i.1 < x.1 then i.1 else i.1 - 1) < r - 1 := by
      split_ifs with hlt
      · omega
      · have : x.1 ≠ i.1 := Fin.val_ne_of_ne hxi
        omega
    calc
      x.1 * (r - 1) + (if i.1 < x.1 then i.1 else i.1 - 1)
          < x.1 * (r - 1) + (r - 1) := Nat.add_lt_add_left hrem _
      _ = (x.1 + 1) * (r - 1) := by ring
      _ ≤ r * (r - 1) := Nat.mul_le_mul_right _ x.2⟩

/-- Inverse map sending `j : Fin (r * (r - 1))` to its off-diagonal pair `(x, i)` in
`Fin r × Fin r`. -/
def offDiagInv (r : ℕ) (j : Fin (r * (r - 1))) : Fin r × Fin r :=
  have hr : 2 ≤ r := by
    by_contra hlt
    have hj := j.2
    have h0 : r * (r - 1) = 0 := by
      have hcases : r = 0 ∨ r = 1 := by omega
      rcases hcases with h | h <;> simp [h]
    omega
  let x := j.1 / (r - 1)
  let rem := j.1 % (r - 1)
  have hx : x < r := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    exact j.2
  have hrem : rem < r - 1 := Nat.mod_lt j.1 (by omega)
  (⟨x, hx⟩, ⟨if rem < x then rem else rem + 1, by split_ifs <;> omega⟩)

/-- Every pair produced by `offDiagInv` has distinct components. -/
theorem offDiagInv_ne (r : ℕ) (j : Fin (r * (r - 1))) :
    (offDiagInv r j).1 ≠ (offDiagInv r j).2 := by
  dsimp [offDiagInv]
  intro heq
  have hv := congrArg Fin.val heq
  dsimp at hv
  split_ifs at hv <;> omega

/-- Left inverse `offDiagIdx r (offDiagInv r j).1 (offDiagInv r j).2 _ = j`. -/
@[simp]
theorem offDiagIdx_offDiagInv (r : ℕ) (j : Fin (r * (r - 1))) :
    offDiagIdx r (offDiagInv r j).1 (offDiagInv r j).2 (offDiagInv_ne r j) = j := by
  ext
  dsimp [offDiagIdx, offDiagInv]
  by_cases hlt : j.1 % (r - 1) < j.1 / (r - 1)
  · simp only [hlt, ite_true]
    rw [mul_comm]
    exact Nat.div_add_mod j.1 (r - 1)
  · have hnot : ¬ (j.1 % (r - 1) + 1 < j.1 / (r - 1)) := by omega
    simp only [hlt, hnot, ite_false, Nat.add_sub_cancel]
    rw [mul_comm]
    exact Nat.div_add_mod j.1 (r - 1)

/-- Right inverse `offDiagInv r (offDiagIdx r x i hxi) = (x, i)`. -/
@[simp]
theorem offDiagInv_offDiagIdx (r : ℕ) (x i : Fin r) (hxi : x ≠ i) :
    offDiagInv r (offDiagIdx r x i hxi) = (x, i) := by
  have hr : 2 ≤ r := by
    have : x.1 ≠ i.1 := Fin.val_ne_of_ne hxi
    omega
  have hrem : (if i.1 < x.1 then i.1 else i.1 - 1) < r - 1 := by
    split_ifs with hlt
    · omega
    · have : x.1 ≠ i.1 := Fin.val_ne_of_ne hxi
      omega
  have hdiv : (offDiagIdx r x i hxi).1 / (r - 1) = x.1 := by
    dsimp [offDiagIdx]
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem, add_zero]
  have hmod : (offDiagIdx r x i hxi).1 % (r - 1) = if i.1 < x.1 then i.1 else i.1 - 1 := by
    dsimp [offDiagIdx]
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
  ext
  · dsimp [offDiagInv]
    exact hdiv
  · dsimp [offDiagInv]
    rw [hdiv, hmod]
    by_cases hlt : i.1 < x.1
    · simp [hlt]
    · have hne : x.1 ≠ i.1 := Fin.val_ne_of_ne hxi
      have hnot : ¬ (i.1 - 1 < x.1) := by omega
      simp [hlt, hnot]
      omega

/-- Key modular non-collision property for parity repair: `(offDiagIdx r x i hxi).1 % r ≠ i.1`. -/
theorem offDiagIdx_mod_ne (r : ℕ) (x i : Fin r) (hxi : x ≠ i) :
    (offDiagIdx r x i hxi).1 % r ≠ i.1 := by
  have hne : x.1 ≠ i.1 := Fin.val_ne_of_ne hxi
  have hr : 1 ≤ r := by omega
  dsimp [offDiagIdx]
  split_ifs with hlt
  · have h1 : 1 ≤ x.1 := by omega
    have h2 : x.1 - i.1 < r := by omega
    have heq : x.1 * (r - 1) + i.1 = (x.1 - 1) * r + (r - (x.1 - i.1)) := by
      zify [hr, h1, le_of_lt hlt, le_of_lt h2]
      ring
    rw [heq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r - (x.1 - i.1) < r)]
    omega
  · have h1 : 1 ≤ i.1 - x.1 := by omega
    have h2 : i.1 - x.1 - 1 < r := by omega
    have h3 : 1 ≤ i.1 := by omega
    have h4 : x.1 ≤ i.1 := by omega
    have heq : x.1 * (r - 1) + (i.1 - 1) = x.1 * r + (i.1 - x.1 - 1) := by
      zify [hr, h1, h3, h4]
      ring
    rw [heq, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
    omega

end OffDiagBijection

/-! ### Prime-field Reed–Solomon base codes -/

section ConcreteRS

/-- Standard `(n, k)` Reed–Solomon evaluation code over `ZMod p` using evaluation points
`0, 1, ..., n - 1` when `n ≤ p`. -/
noncomputable def rsBaseCode (p n k : ℕ) [Fact (Nat.Prime p)] :
    TauCeti.LinearCode (ZMod p) (Fin n) :=
  TauCeti.reedSolomonCode (fun i : Fin n ↦ (i.1 : ZMod p)) k

/-- Injectivity of `i ↦ (i.1 : ZMod p)` on `Fin n` when `n ≤ p`. -/
theorem injective_fin_natCast_zmod {p n : ℕ} [Fact (Nat.Prime p)] (hnp : n ≤ p) :
    Function.Injective (fun i : Fin n ↦ (i.1 : ZMod p)) := by
  intro i j hij
  have h1 : (i.1 : ZMod p).val = (j.1 : ZMod p).val := congrArg ZMod.val hij
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (i.2.trans_le hnp),
    Nat.mod_eq_of_lt (j.2.trans_le hnp)] at h1
  exact Fin.ext h1

/-- `rsBaseCode p n k` is an `(n, k)` MDS linear code when `1 ≤ k ≤ n ≤ p`. -/
theorem isMDS_rsBaseCode {p n k : ℕ} [Fact (Nat.Prime p)]
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hnp : n ≤ p) :
    TauCeti.IsMDS (rsBaseCode p n k) :=
  TauCeti.isMDS_reedSolomonCode (injective_fin_natCast_zmod hnp) hk1 (by simpa using hkn)

/-- `rsBaseCode p n k` has dimension `k` over `ZMod p` when `k ≤ n ≤ p`. -/
theorem finrank_rsBaseCode {p n k : ℕ} [Fact (Nat.Prime p)]
    (hkn : k ≤ n) (hnp : n ≤ p) :
    Module.finrank (ZMod p) (rsBaseCode p n k) = k :=
  TauCeti.finrank_reedSolomonCode (injective_fin_natCast_zmod hnp) (by simpa using hkn)

end ConcreteRS

end Papers.arxiv_2209_09691
