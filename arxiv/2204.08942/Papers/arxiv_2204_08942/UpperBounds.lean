/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishay Haviv, Michal Parnas, "The Binary
   Rank of Circulant Block Matrices", arXiv:2204.08942 (v2), https://arxiv.org/abs/2204.08942v2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08942.CirculantBlocks
public import Papers.arxiv_2204_08942.GeneralUpperBound

/-!
# Binary Rank Upper Bounds for Complements of Circulant Block Diagonal Matrices

Membership of the circulant `{0, 1}`-matrices `D_{n, k}`
(`Papers.arxiv_2204_08942.circulantZeros`) in the special rectangle-partition families
`\mathcal{M}_{t, r}` (`Papers.arxiv_2204_08942.MemSpecialRectFamily`), the resulting upper bound
on the binary rank of the all-ones complement of any `(k₁, ..., kₘ ; n₁, ..., nₘ)` circulant block
diagonal matrix in terms of its linear rank and greatest common divisors `gcd(nᵢ, kᵢ)`, and the
construction of `k`-regular `{0, 1}`-matrices of prescribed binary rank `r` whose complements have
strictly smaller binary rank.

## Main declarations

- `Papers.arxiv_2204_08942.memSpecialRectFamily_circulantZeros_zero`,
  `Papers.arxiv_2204_08942.memSpecialRectFamily_circulantZeros_self`,
  `Papers.arxiv_2204_08942.memSpecialRectFamily_circulantZeros_zero_and_self`: membership of
  `D_{n, 0}` and `D_{n, n}` in `\mathcal{M}_{1, 0}` for `0 < n`.
- `Papers.arxiv_2204_08942.memSpecialRectFamily_circulantZeros`: membership of `D_{n, k}` in
  `\mathcal{M}_{n, \gcd(n, k) - 1}` for `0 < k < n`.
- `Papers.arxiv_2204_08942.binaryRank_zoComplement_circulantBlockDiag_le`: upper bound on the
  binary rank of the all-ones complement of `circulantBlockDiag K k n` over a characteristic-zero
  field `K`.
- `Papers.arxiv_2204_08942.exists_isZeroOneRegular_binaryRank_and_zoComplement_le`,
  `Papers.arxiv_2204_08942.exists_isZeroOneRegular_two_binaryRank_and_zoComplement_le`: for all
  `2 ≤ k` and `2 * k ≤ r` (and in particular `k = 2`, `4 ≤ r`), existence of a square `k`-regular
  `{0, 1}`-matrix `M` with `M.binaryRank = r` and
  `M.zoComplement.binaryRank ≤ ⌈((k + 1 : ℝ) / (2 * k : ℝ)) * r⌉₊ + (2 * k - 3)`
  (respectively `⌈(3 * (r : ℝ)) / 4⌉₊ + 1`).
- `Papers.arxiv_2204_08942.zoComplement_circulantBlockDiag_rat_witness`: concrete non-vacuity
  and separation witness over `ℚ`.

## Source correspondence

- `circulant_block.tex` (`arXiv:2204.08942v2`):
  - Lemma 3.3 (`circulant_block.tex:539-564`):
    `Papers.arxiv_2204_08942.memSpecialRectFamily_circulantZeros_zero`,
    `Papers.arxiv_2204_08942.memSpecialRectFamily_circulantZeros_self`,
    `Papers.arxiv_2204_08942.memSpecialRectFamily_circulantZeros_zero_and_self`,
    `Papers.arxiv_2204_08942.memSpecialRectFamily_circulantZeros`.
  - Theorem 1.2 (`circulant_block.tex:234-239, 569-574`):
    `Papers.arxiv_2204_08942.binaryRank_zoComplement_circulantBlockDiag_le`.
  - Theorem 1.3 (`circulant_block.tex:242-247, 595-608`):
    `Papers.arxiv_2204_08942.exists_isZeroOneRegular_binaryRank_and_zoComplement_le`,
    `Papers.arxiv_2204_08942.exists_isZeroOneRegular_two_binaryRank_and_zoComplement_le`.
  - Figure 1 (`circulant_block.tex:499-533`):
    `Papers.arxiv_2204_08942.zoComplement_circulantBlockDiag_rat_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_08942

open Matrix
open scoped BigOperators

/-! ### Circulant `{0, 1}`-matrices in `\mathcal{M}_{t, r}` -/

section CirculantSpecialRectFamily

/-- For `0 < n`, the all-ones circulant matrix `circulantZeros R n 0` belongs to
`\mathcal{M}_{1, 0}`. -/
theorem memSpecialRectFamily_circulantZeros_zero
    {R : Type*} [Zero R] [One R] {n : ℕ} (hn : 0 < n) :
    MemSpecialRectFamily (circulantZeros R n 0) 1 0 := by
  rw [memSpecialRectFamily_def]
  refine ⟨Nat.zero_lt_one, hn, isZeroOne_circulantZeros R n 0,
    fun _ ↦ Set.univ, fun _ ↦ Set.univ, ?_,
    fun _ hl ↦ (Nat.not_lt_zero _ hl).elim,
    ⟨{0}, fun _ _ ↦ Nat.zero_le _, fun _ _ ↦ ⟨⟨0, hn⟩, Set.mem_univ _⟩,
      Set.pairwiseDisjoint_singleton 0 _, by simp⟩,
    fun _ hs ↦ (Nat.not_lt_zero _ hs).elim⟩
  rw [isOnesRectPartition_def]
  exact ⟨fun _ _ _ _ _ ↦ by simp,
    fun l₁ l₂ _ _ _ _ _ _ ↦ Subsingleton.elim l₁ l₂,
    fun i j _ ↦ ⟨0, Set.mem_univ i, Set.mem_univ j⟩⟩

/-- When `1 ≠ 0` in `R` and `0 < n`, the all-zeros circulant matrix `circulantZeros R n n` belongs
to `\mathcal{M}_{1, 0}`. -/
theorem memSpecialRectFamily_circulantZeros_self
    {R : Type*} [Zero R] [One R] [NeZero (1 : R)] {n : ℕ} (hn : 0 < n) :
    MemSpecialRectFamily (circulantZeros R n n) 1 0 := by
  rw [memSpecialRectFamily_def]
  refine ⟨Nat.zero_lt_one, hn, isZeroOne_circulantZeros R n n,
    fun _ ↦ ∅, fun _ ↦ Set.univ, ?_,
    fun _ hl ↦ (Nat.not_lt_zero _ hl).elim,
    ⟨{0}, fun _ _ ↦ Nat.zero_le _, fun _ _ ↦ ⟨⟨0, hn⟩, Set.mem_univ _⟩,
      Set.pairwiseDisjoint_singleton 0 _, by simp⟩,
    fun _ hs ↦ (Nat.not_lt_zero _ hs).elim⟩
  rw [isOnesRectPartition_def]
  exact ⟨fun _ _ _ hi _ ↦ False.elim hi,
    fun l₁ l₂ _ _ _ _ _ _ ↦ Subsingleton.elim l₁ l₂,
    fun _ _ hij ↦ by simp at hij⟩

/-- When `1 ≠ 0` in `R` and `0 < n`, both `circulantZeros R n 0` and `circulantZeros R n n` belong
to `\mathcal{M}_{1, 0}`. -/
theorem memSpecialRectFamily_circulantZeros_zero_and_self
    {R : Type*} [Zero R] [One R] [NeZero (1 : R)] {n : ℕ} (hn : 0 < n) :
    MemSpecialRectFamily (circulantZeros R n 0) 1 0 ∧
      MemSpecialRectFamily (circulantZeros R n n) 1 0 :=
  ⟨memSpecialRectFamily_circulantZeros_zero hn, memSpecialRectFamily_circulantZeros_self hn⟩

private lemma mod_eq_ite_of_add_lt {d x y : ℕ} (hx : x < d) (hy : y < d) :
    (x + y) % d = if x + y < d then x + y else x + y - d := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have hlt' : x + y - d < d := by omega
    conv_lhs => rw [show x + y = (x + y - d) + d by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt hlt'

private lemma add_mod_inj_right_of_lt {d a b c : ℕ} (ha : a < d) (hb : b < d) (hc : c < d)
    (h : (a + c) % d = (b + c) % d) : a = b := by
  rw [mod_eq_ite_of_add_lt ha hc, mod_eq_ite_of_add_lt hb hc] at h
  split_ifs at h <;> omega

private lemma fin_val_add_mod_of_dvd {n d : ℕ} (hd : d ∣ n) (x y : Fin n) :
    ((x + y : Fin n) : ℕ) % d = ((x : ℕ) + (y : ℕ)) % d := by
  rw [Fin.val_add, Nat.mod_mod_of_dvd _ hd]

private lemma residue_col_partition {n d r₀ : ℕ} [NeZero n]
    (hd_pos : 0 < d) (hd_le : d ≤ n) (hd_dvd : d ∣ n) (hr₀ : r₀ < d) :
    let B : Fin n → Set (Fin n) := fun l ↦ {j : Fin n | ((j - l : Fin n) : ℕ) < d}
    let C : Set (Fin n) := {l : Fin n | (l : ℕ) % d = r₀}
    (∀ l ∈ C, (B l).Nonempty) ∧ C.PairwiseDisjoint B ∧ (⋃ l ∈ C, B l) = Set.univ := by
  intro B C
  refine ⟨fun l _ ↦ ⟨l, by simp [B, hd_pos]⟩, fun l₁ hl₁ l₂ hl₂ hne ↦ ?_, ?_⟩
  · change Disjoint (B l₁) (B l₂)
    rw [Set.disjoint_left]
    intro j hj₁ hj₂
    dsimp only [B, C, Set.mem_ofPred_eq] at hl₁ hl₂ hj₁ hj₂
    set v₁ : Fin n := j - l₁
    set v₂ : Fin n := j - l₂
    have hj_eq₁ : l₁ + v₁ = j := by dsimp [v₁]; abel
    have hj_eq₂ : l₂ + v₂ = j := by dsimp [v₂]; abel
    have hmod_step : ∀ (l v : Fin n), (l : ℕ) % d = r₀ → (v : ℕ) < d → l + v = j →
        (r₀ + (v : ℕ)) % d = (j : ℕ) % d := fun l v hl hv hlv ↦ by
      calc (r₀ + (v : ℕ)) % d
          = ((l : ℕ) % d + (v : ℕ) % d) % d := by rw [hl, Nat.mod_eq_of_lt hv]
        _ = ((l : ℕ) + (v : ℕ)) % d := (Nat.add_mod (l : ℕ) (v : ℕ) d).symm
        _ = ((l + v : Fin n) : ℕ) % d := (fin_val_add_mod_of_dvd hd_dvd l v).symm
        _ = (j : ℕ) % d := by rw [hlv]
    have hmod₁ := hmod_step l₁ v₁ hl₁ hj₁ hj_eq₁
    have hmod₂ := hmod_step l₂ v₂ hl₂ hj₂ hj_eq₂
    have hv_val : (v₁ : ℕ) = (v₂ : ℕ) :=
      add_mod_inj_right_of_lt hj₁ hj₂ hr₀ (by rw [add_comm, hmod₁, add_comm (v₂ : ℕ), hmod₂])
    have hv_eq : v₁ = v₂ := Fin.ext hv_val
    have hl_eq : l₁ = l₂ := by
      calc l₁ = j - v₁ := by dsimp [v₁]; abel
        _ = j - v₂ := by rw [hv_eq]
        _ = l₂ := by dsimp [v₂]; abel
    exact hne hl_eq
  · ext j
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    set rem : ℕ := (j : ℕ) % d
    have hrem_lt : rem < d := Nat.mod_lt (j : ℕ) hd_pos
    let v_nat : ℕ := if r₀ ≤ rem then rem - r₀ else rem + d - r₀
    have hv_lt : v_nat < d := by dsimp [v_nat]; split_ifs <;> omega
    let v : Fin n := ⟨v_nat, hv_lt.trans_le hd_le⟩
    let l : Fin n := j - v
    have hjl : j - l = v := by dsimp [l]; abel
    have hlv : l + v = j := by dsimp [l]; abel
    refine ⟨l, ?_, by simpa [B, hjl] using hv_lt⟩
    dsimp only [C, Set.mem_ofPred_eq]
    have hmod_l : ((l : ℕ) % d + v_nat) % d = rem := by
      have h1 : ((l : ℕ) + v_nat) % d = rem := by
        simpa [v] using (fin_val_add_mod_of_dvd hd_dvd l v).symm.trans (congrArg (· % d)
          (congrArg Fin.val hlv))
      rwa [Nat.add_mod, Nat.mod_eq_of_lt hv_lt] at h1
    have hmod_r : (r₀ + v_nat) % d = rem := by
      dsimp only [v_nat]
      split_ifs with hle
      · rw [show r₀ + (rem - r₀) = rem by omega, Nat.mod_eq_of_lt hrem_lt]
      · rw [show r₀ + (rem + d - r₀) = rem + d by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hrem_lt]
    exact add_mod_inj_right_of_lt (Nat.mod_lt _ hd_pos) hr₀ hv_lt (hmod_l.trans hmod_r.symm)

private lemma mul_dvd_lt_add_le {d u m : ℕ} (hd_dvd_u : d ∣ u) (hd_dvd_m : d ∣ m) (hu : u < m) :
    u + d ≤ m := by
  obtain ⟨q, rfl⟩ := hd_dvd_u
  obtain ⟨c, rfl⟩ := hd_dvd_m
  have hd_pos : 0 < d := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hu
  have hqc : q < c := (Nat.mul_lt_mul_left hd_pos).mp hu
  calc d * q + d = d * (q + 1) := by ring
    _ ≤ d * c := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hqc)

/-- When `1 ≠ 0` in `R` and `0 < k < n`, the circulant `{0, 1}`-matrix `circulantZeros R n k`
belongs to `\mathcal{M}_{n, \gcd(n, k) - 1}`. -/
theorem memSpecialRectFamily_circulantZeros
    {R : Type*} [Zero R] [One R] [NeZero (1 : R)] {n k : ℕ}
    (hk0 : 0 < k) (hkn : k < n) :
    MemSpecialRectFamily (circulantZeros R n k) n (Nat.gcd n k - 1) := by
  set d := Nat.gcd n k
  have hn : 0 < n := hk0.trans hkn
  have : NeZero n := ⟨hn.ne'⟩
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right n hk0
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_left n k
  have hd_dvd_k : d ∣ k := Nat.gcd_dvd_right n k
  have hd_dvd_sub : d ∣ n - k := Nat.dvd_sub hd_dvd_n hd_dvd_k
  have hd_lt_n : d < n := (Nat.le_of_dvd hk0 hd_dvd_k).trans_lt hkn
  let A : Fin n → Set (Fin n) :=
    fun l ↦ {i : Fin n | ((l - i : Fin n) : ℕ) < n - k ∧ d ∣ ((l - i : Fin n) : ℕ)}
  let B : Fin n → Set (Fin n) := fun l ↦ {j : Fin n | ((j - l : Fin n) : ℕ) < d}
  have hsum_val : ∀ {l i j : Fin n}, i ∈ A l → j ∈ B l →
      ((j - i : Fin n) : ℕ) = ((l - i : Fin n) : ℕ) + ((j - l : Fin n) : ℕ) ∧
        ((j - i : Fin n) : ℕ) < n - k := by
    intro l i j ⟨hu_lt, hu_dvd⟩ hv_lt
    dsimp only [B, Set.mem_ofPred_eq] at hv_lt
    have hbound : ((l - i : Fin n) : ℕ) + d ≤ n - k := mul_dvd_lt_add_le hu_dvd hd_dvd_sub hu_lt
    have hadd_lt_nk : ((l - i : Fin n) : ℕ) + ((j - l : Fin n) : ℕ) < n - k := by omega
    have hji : j - i = (l - i) + (j - l) := by abel
    have hval : ((j - i : Fin n) : ℕ) = ((l - i : Fin n) : ℕ) + ((j - l : Fin n) : ℕ) := by
      rw [hji, Fin.val_add, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hval, hval ▸ hadd_lt_nk⟩
  rw [memSpecialRectFamily_def]
  refine ⟨by omega, hn, isZeroOne_circulantZeros R n k, A, B, ?_, ?_, ?_, ?_⟩
  · rw [isOnesRectPartition_def]
    refine ⟨fun l i j hi hj ↦ ?_, fun l₁ l₂ i j hi₁ hj₁ hi₂ hj₂ ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [circulantZeros_apply, ite_eq_left (hsum_val hi hj).2]
    · have ⟨hval₁, _⟩ := hsum_val hi₁ hj₁
      have ⟨hval₂, _⟩ := hsum_val hi₂ hj₂
      obtain ⟨q₁, hq₁⟩ := hi₁.2
      obtain ⟨q₂, hq₂⟩ := hi₂.2
      have hmod₁ : ((j - i : Fin n) : ℕ) % d = ((j - l₁ : Fin n) : ℕ) := by
        rw [hval₁, hq₁, mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj₁]
      have hmod₂ : ((j - i : Fin n) : ℕ) % d = ((j - l₂ : Fin n) : ℕ) := by
        rw [hval₂, hq₂, mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj₂]
      have hv_eq : j - l₁ = j - l₂ := Fin.ext (hmod₁.symm.trans hmod₂)
      calc l₁ = j - (j - l₁) := by abel
        _ = j - (j - l₂) := by rw [hv_eq]
        _ = l₂ := by abel
    · rw [circulantZeros_apply] at hij
      have hlt : ((j - i : Fin n) : ℕ) < n - k := by
        by_contra hge; rw [ite_eq_right hge] at hij; exact zero_ne_one hij
      set w := ((j - i : Fin n) : ℕ)
      let u_nat := d * (w / d)
      let v_nat := w % d
      have hw_eq : u_nat + v_nat = w := Nat.div_add_mod w d
      have hv_lt : v_nat < d := Nat.mod_lt w hd_pos
      let u : Fin n := ⟨u_nat, by omega⟩
      let v : Fin n := ⟨v_nat, by omega⟩
      have huv : u + v = j - i := by
        ext
        simp only [u, v, Fin.val_add, hw_eq]
        exact Nat.mod_eq_of_lt (j - i).isLt
      let l : Fin n := i + u
      have hli : l - i = u := by dsimp [l]; abel
      have hjl : j - l = v := by
        calc j - l = i + (j - i) - (i + u) := by dsimp [l]; abel
          _ = i + (u + v) - (i + u) := by rw [huv]
          _ = v := by abel
      exact ⟨l, ⟨by simpa [hli, u] using (show u_nat < n - k by omega),
        by rw [hli]; exact dvd_mul_right d (w / d)⟩, by simpa [B, hjl, v] using hv_lt⟩
  · intro l₁ hl₁ l₂ hl₂ hne
    change Disjoint (A l₁) (A l₂)
    rw [Set.disjoint_left]
    intro i hi₁ hi₂
    have hmod : ∀ l : Fin n, i ∈ A l → (l : ℕ) % d = (i : ℕ) % d := fun l hl ↦ by
      have hli : i + (l - i) = l := by abel
      obtain ⟨q, hq⟩ := hl.2
      calc (l : ℕ) % d = ((i + (l - i) : Fin n) : ℕ) % d := by rw [hli]
        _ = ((i : ℕ) + ((l - i : Fin n) : ℕ)) % d := fin_val_add_mod_of_dvd hd_dvd_n i (l - i)
        _ = ((i : ℕ) + q * d) % d := by rw [hq, mul_comm]
        _ = (i : ℕ) % d := Nat.add_mul_mod_self_right (i : ℕ) q d
    dsimp only [Set.mem_ofPred_eq] at hl₁ hl₂
    have heq_mod := (hmod l₁ hi₁).trans (hmod l₂ hi₂).symm
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq_mod
    exact hne (Fin.ext heq_mod)
  · obtain ⟨hL_ne, hL_disj, hL_univ⟩ :=
      residue_col_partition (n := n) hd_pos hd_lt_n.le hd_dvd_n (show d - 1 < d by omega)
    refine ⟨{l : Fin n | (l : ℕ) % d = d - 1}, fun l hl ↦ ?_, hL_ne, hL_disj, hL_univ⟩
    dsimp only [Set.mem_ofPred_eq] at hl ⊢
    exact hl ▸ Nat.mod_le (l : ℕ) d
  · intro s hs
    have hs_lt_d : (s : ℕ) < d := by omega
    obtain ⟨hC_ne, hC_disj, hC_univ⟩ :=
      residue_col_partition (n := n) hd_pos hd_lt_n.le hd_dvd_n hs_lt_d
    let C : Set (Fin n) := {l : Fin n | (l : ℕ) % d = (s : ℕ)}
    have hs_mem : s ∈ C := Nat.mod_eq_of_lt hs_lt_d
    refine ⟨C \ {s}, fun l ⟨hl_mod, hl_ne⟩ ↦ ?_,
      fun l hl ↦ hC_ne l hl.1, hC_disj.subset Set.sdiff_subset, ?_⟩
    · dsimp only [C, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hl_mod hl_ne ⊢
      by_contra hlt_l
      have hl_lt_d : (l : ℕ) < d := by omega
      rw [Nat.mod_eq_of_lt hl_lt_d] at hl_mod
      exact hl_ne (Fin.ext hl_mod)
    · ext j
      simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_compl_iff]
      constructor
      · rintro ⟨l, ⟨hlC, hls⟩, hjl⟩ hjs
        exact Set.disjoint_left.mp (hC_disj hlC hs_mem hls) hjl hjs
      · intro hjs
        have hj_univ : j ∈ ⋃ l ∈ C, B l := hC_univ.symm ▸ Set.mem_univ j
        obtain ⟨l, hlC, hjl⟩ := Set.mem_iUnion₂.mp hj_univ
        exact ⟨l, ⟨hlC, fun hls ↦ hjs (hls ▸ hjl)⟩, hjl⟩

end CirculantSpecialRectFamily

/-! ### Binary rank upper bound for complements of circulant block diagonal matrices -/

section ComplementBlockDiagUpperBound

/-- Over any field `K` of characteristic zero, for `0 < m` and `0 < k i ≤ n i` (`i : Fin m`), the
binary rank of `(circulantBlockDiag K k n).zoComplement` exceeds its linear rank by at most
`(max_i d_i) - 1`, where `d_i = gcd(n_i, k_i)` when `k_i < n_i` and `d_i = 1` when `k_i = n_i`. -/
theorem binaryRank_zoComplement_circulantBlockDiag_le
    {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 0 < m) {k n : Fin m → ℕ}
    (hk0 : ∀ i, 0 < k i) (hkn : ∀ i, k i ≤ n i) :
    (circulantBlockDiag K k n).zoComplement.binaryRank ≤
      (circulantBlockDiag K k n).zoComplement.rank +
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
          (fun i ↦ if k i < n i then Nat.gcd (n i) (k i) else 1) - 1 := by
  by_cases hones : circulantBlockDiag K k n = Matrix.of fun _ _ ↦ 1
  · have hzero : (circulantBlockDiag K k n).zoComplement = 0 := by
      ext x y; simp [hones]
    rw [hzero, binaryRank_zero]
    exact Nat.zero_le _
  · set hne_univ : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
    set d : Fin m → ℕ := fun i ↦ if k i < n i then Nat.gcd (n i) (k i) else 1
    let t : Fin m → ℕ := fun i ↦ if k i < n i then n i else 1
    let r : Fin m → ℕ := fun i ↦ d i - 1
    have hd_pos : ∀ i : Fin m, 1 ≤ d i := fun i ↦ by
      dsimp only [d]; split_ifs with hlt
      · exact Nat.gcd_pos_of_pos_right (n i) (hk0 i)
      · exact le_rfl
    have hB : ∀ i : Fin m,
        MemSpecialRectFamily (circulantZeros K (n i) (n i - k i)).zoComplement (t i) (r i) := by
      intro i
      dsimp only [t, r, d]
      split_ifs with hlt
      · have hmem := memSpecialRectFamily_circulantZeros (R := K) (hk0 i) hlt
        rw [← zoComplement_circulantZeros_sub_submatrix (R := K) hlt,
          memSpecialRectFamily_submatrix_equiv] at hmem
        exact hmem
      · have hk_eq : k i = n i := le_antisymm (hkn i) (not_lt.mp hlt)
        have hn_pos : 0 < n i := (hk0 i).trans_le (hkn i)
        have hcomp_eq : (circulantZeros K (n i) (n i - k i)).zoComplement =
            circulantZeros K (n i) (n i) := by
          rw [hk_eq, Nat.sub_self, circulantZeros_zero, circulantZeros_self]
          ext u v; simp
        rw [hcomp_eq]
        exact memSpecialRectFamily_circulantZeros_self hn_pos
    have hub : (circulantBlockDiag K k n).zoComplement.binaryRank ≤
        (∑ i : Fin m, (t i - r i)) + Finset.univ.sup' hne_univ r := by
      rw [circulantBlockDiag_def, zoComplement_blockDiagonal']
      exact binaryRank_blockOffDiagOnes_le hm hB
    have hterm : ∀ i : Fin m, t i - r i = n i - Nat.gcd (n i) (k i) + 1 := fun i ↦ by
      dsimp only [t, r, d]
      split_ifs with hlt
      · have hgcd_pos : 1 ≤ Nat.gcd (n i) (k i) := Nat.gcd_pos_of_pos_right (n i) (hk0 i)
        have hgcd_lt : Nat.gcd (n i) (k i) < n i :=
          (Nat.le_of_dvd (hk0 i) (Nat.gcd_dvd_right (n i) (k i))).trans_lt hlt
        omega
      · have hk_eq : k i = n i := le_antisymm (hkn i) (not_lt.mp hlt)
        rw [hk_eq, Nat.gcd_self]
        omega
    have hsum_eq : (∑ i : Fin m, (t i - r i)) = (circulantBlockDiag K k n).zoComplement.rank := by
      rw [rank_zoComplement_circulantBlockDiag hk0 hkn hones]
      exact Finset.sum_congr rfl fun i _ ↦ hterm i
    have hsup_r : Finset.univ.sup' hne_univ r ≤ Finset.univ.sup' hne_univ d - 1 :=
      Finset.sup'_le hne_univ r fun i hi ↦ Nat.sub_le_sub_right (Finset.le_sup' d hi) 1
    have hsup_d_pos : 1 ≤ Finset.univ.sup' hne_univ d :=
      (hd_pos ⟨0, hm⟩).trans (Finset.le_sup' d (Finset.mem_univ ⟨0, hm⟩))
    rw [hsum_eq] at hub
    omega

end ComplementBlockDiagUpperBound

/-! ### Regular `{0, 1}`-matrices separating binary rank from complement binary rank -/

section RegularSeparation

private lemma binaryRank_le_of_eq_one_iff {α β R₁ R₂ : Type*}
    [Fintype α] [Fintype β] [One R₁] [One R₂]
    {M₁ : Matrix α β R₁} {M₂ : Matrix α β R₂}
    (h : ∀ i j, M₁ i j = 1 ↔ M₂ i j = 1) :
    M₁.binaryRank ≤ M₂.binaryRank := by
  obtain ⟨A, B, hP⟩ := exists_isOnesRectPartition_binaryRank M₂
  rw [isOnesRectPartition_def] at hP
  have hP₁ : M₁.IsOnesRectPartition M₂.binaryRank A B := by
    rw [isOnesRectPartition_def]
    exact ⟨fun l i j hi hj ↦ (h i j).mpr (hP.1 l i j hi hj), hP.2.1,
      fun i j hij ↦ hP.2.2 i j ((h i j).mp hij)⟩
  exact hP₁.binaryRank_le

private lemma binaryRank_eq_of_eq_one_iff {α β R₁ R₂ : Type*}
    [Fintype α] [Fintype β] [One R₁] [One R₂]
    {M₁ : Matrix α β R₁} {M₂ : Matrix α β R₂}
    (h : ∀ i j, M₁ i j = 1 ↔ M₂ i j = 1) :
    M₁.binaryRank = M₂.binaryRank :=
  le_antisymm (binaryRank_le_of_eq_one_iff h) (binaryRank_le_of_eq_one_iff fun i j ↦ (h i j).symm)

private lemma binaryRank_zoComplement_circulantBlockDiag_eq_rat
    {R : Type*} [AddCommGroupWithOne R] [NeZero (1 : R)] {m : ℕ} (k n : Fin m → ℕ) :
    (circulantBlockDiag R k n).zoComplement.binaryRank =
      (circulantBlockDiag ℚ k n).zoComplement.binaryRank := by
  refine binaryRank_eq_of_eq_one_iff fun ⟨i, u⟩ ⟨j, v⟩ ↦ ?_
  rw [(isZeroOne_circulantBlockDiag R k n).zoComplement_eq_one_iff,
    (isZeroOne_circulantBlockDiag ℚ k n).zoComplement_eq_one_iff]
  by_cases hij : i = j
  · subst hij
    simp only [circulantBlockDiag_apply_eq, circulantZeros_apply]
    split_ifs <;> simp [one_ne_zero]
  · simp [circulantBlockDiag_apply_ne u v hij]

private lemma sum_fin_add_ite {ℓ t a b : ℕ} :
    (∑ i : Fin (ℓ + t), if (i : ℕ) < ℓ then a else b) = a * ℓ + b * t := by
  rw [Fin.sum_univ_add]
  have h₁ : (∑ i : Fin ℓ, if ((Fin.castAdd t i : Fin (ℓ + t)) : ℕ) < ℓ then a else b) =
      a * ℓ := by
    rw [Finset.sum_congr rfl fun i _ ↦ ite_eq_left (by simp [i.isLt])]
    simp [Nat.mul_comm]
  have h₂ : (∑ i : Fin t, if ((Fin.natAdd ℓ i : Fin (ℓ + t)) : ℕ) < ℓ then a else b) =
      b * t := by
    rw [Finset.sum_congr rfl fun i _ ↦ ite_eq_right (by simp)]
    simp [Nat.mul_comm]
  rw [h₁, h₂]

private lemma ceil_gap_bound {k ℓ t r : ℕ} (hk : 2 ≤ k) (ht : t < 2 * k)
    (hr_eq : 2 * k * ℓ + t = r) :
    (k + 1) * ℓ + t + (k - 1) ≤ ⌈((k + 1 : ℝ) / (2 * k : ℝ)) * r⌉₊ + (2 * k - 3) := by
  set A : ℕ := (k + 1) * ℓ + t + (k - 1)
  set B : ℕ := 2 * k - 3
  set C : ℕ := ⌈((k + 1 : ℝ) / (2 * k : ℝ)) * r⌉₊
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have ht_real : (t : ℝ) + 1 ≤ 2 * (k : ℝ) := by
    have ht1 : t + 1 ≤ 2 * k := ht
    exact_mod_cast ht1
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by linarith
  have hk1_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hB_cast : (B : ℝ) = 2 * (k : ℝ) - 3 := by
    dsimp only [B]
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hA_cast : (A : ℝ) = ((k : ℝ) + 1) * (ℓ : ℝ) + (t : ℝ) + ((k : ℝ) - 1) := by
    dsimp only [A]
    push_cast
    rw [hk1_sub]
  have hr_cast : (r : ℝ) = 2 * (k : ℝ) * (ℓ : ℝ) + (t : ℝ) := by
    rw [← hr_eq]
    push_cast
    ring
  have hprod_lt : (2 * (k : ℝ)) * ((A : ℝ) - (B : ℝ) - 1) < ((k : ℝ) + 1) * (r : ℝ) := by
    rw [hA_cast, hB_cast, hr_cast]
    nlinarith
  have hlt_real : (A : ℝ) - (B : ℝ) - 1 < ((k + 1 : ℝ) / (2 * k : ℝ)) * (r : ℝ) := by
    have hmul_rhs : (2 * (k : ℝ)) * (((k + 1 : ℝ) / (2 * k : ℝ)) * (r : ℝ)) =
        ((k : ℝ) + 1) * (r : ℝ) := by
      field_simp [h2k_pos.ne']
    exact lt_of_mul_lt_mul_left (hprod_lt.trans_eq hmul_rhs.symm) h2k_pos.le
  have hceil_ge : ((k + 1 : ℝ) / (2 * k : ℝ)) * (r : ℝ) ≤ (C : ℝ) := Nat.le_ceil _
  have hcast_lt : (A : ℝ) < ((C + B + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hnat_lt : A < C + B + 1 := Nat.cast_lt.mp hcast_lt
  omega

/-- For all integers `2 ≤ k` and `2 * k ≤ r`, over any additive commutative group with `1 ≠ 0`,
there exists a square `k`-regular `{0, 1}`-matrix `M` of binary rank `r` whose all-ones complement
has binary rank at most `⌈((k + 1 : ℝ) / (2 * k : ℝ)) * r⌉₊ + (2 * k - 3)`. -/
theorem exists_isZeroOneRegular_binaryRank_and_zoComplement_le
    (R : Type*) [AddCommGroupWithOne R] [NeZero (1 : R)] {k r : ℕ}
    (hk : 2 ≤ k) (hr : 2 * k ≤ r) :
    ∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) R),
      M.IsZeroOneRegular k ∧ M.binaryRank = r ∧
        M.zoComplement.binaryRank ≤ ⌈((k + 1 : ℝ) / (2 * k : ℝ)) * r⌉₊ + (2 * k - 3) := by
  have hk0 : 0 < k := by omega
  have h2k_pos : 0 < 2 * k := by omega
  let ℓ : ℕ := r / (2 * k)
  let t : ℕ := r % (2 * k)
  have hℓ_pos : 0 < ℓ := Nat.div_pos hr h2k_pos
  have ht_lt : t < 2 * k := Nat.mod_lt r h2k_pos
  have hr_eq : 2 * k * ℓ + t = r := Nat.div_add_mod r (2 * k)
  let m : ℕ := ℓ + t
  have hm : 0 < m := by omega
  let sz : Fin m → ℕ := fun i ↦ if (i : ℕ) < ℓ then 2 * k else k
  have hkn : ∀ i : Fin m, k ≤ sz i := fun i ↦ by dsimp only [sz]; split_ifs <;> omega
  let n : ℕ := ∑ i : Fin m, sz i
  let e : (Σ i : Fin m, Fin (sz i)) ≃ Fin n := Fintype.equivFinOfCardEq (by simp [n])
  let M₀ : Matrix (Σ i : Fin m, Fin (sz i)) (Σ i : Fin m, Fin (sz i)) R :=
    circulantBlockDiag R (fun _ ↦ k) sz
  let M : Matrix (Fin n) (Fin n) R := M₀.submatrix e.symm e.symm
  refine ⟨n, M, ?_, ?_, ?_⟩
  · rw [isZeroOneRegular_submatrix_equiv]
    exact isZeroOneRegular_circulantBlockDiag_const hkn
  · rw [binaryRank_submatrix_equiv]
    dsimp only [M₀]
    rw [circulantBlockDiag_def, binaryRank_blockDiagonal' (R := R)]
    have hblock_bin : ∀ i : Fin m,
        (circulantZeros R (sz i) (sz i - k)).binaryRank =
          if (i : ℕ) < ℓ then 2 * k else 1 := by
      intro i
      generalize hsz : sz i = s
      by_cases hi : (i : ℕ) < ℓ
      · obtain rfl : s = 2 * k := hsz.symm.trans (ite_eq_left hi)
        rw [ite_eq_left hi]
        have hceil : k ≤ ⌈((2 * k : ℕ) : ℝ) / 2⌉₊ := by
          have hdiv : ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) := by push_cast; ring
          rw [hdiv, Nat.ceil_natCast]
        exact binaryRank_circulantZeros_sub hk0 hceil
      · have hs : s = k := hsz.symm.trans (ite_eq_right hi)
        have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
        rw [ite_eq_right hi, show s - k = 0 by omega, circulantZeros_zero]
        exact binaryRank_allOnes
    rw [Finset.sum_congr rfl fun i _ ↦ hblock_bin i, sum_fin_add_ite, one_mul, hr_eq]
  · rw [zoComplement_submatrix, binaryRank_submatrix_equiv]
    dsimp only [M₀]
    rw [binaryRank_zoComplement_circulantBlockDiag_eq_rat]
    have hne_ones : circulantBlockDiag ℚ (fun _ ↦ k) sz ≠ Matrix.of fun _ _ ↦ 1 := by
      intro hones
      let i₀ : Fin m := ⟨0, hm⟩
      have hsz₀ : sz i₀ = 2 * k := ite_eq_left hℓ_pos
      let u : Fin (sz i₀) := ⟨0, by omega⟩
      let v : Fin (sz i₀) := ⟨k, by omega⟩
      have hentry := congrFun (congrFun hones ⟨i₀, u⟩) ⟨i₀, v⟩
      rw [circulantBlockDiag_apply_eq, of_apply, circulantZeros_sub_apply ℚ (hkn i₀)] at hentry
      have : NeZero (sz i₀) := ⟨by omega⟩
      have hv_sub : v - u = v := sub_zero v
      have hnot_lt : ¬ (((v - u : Fin (sz i₀)) : ℕ) < k) := by
        rw [hv_sub]; exact Nat.lt_irrefl k
      rw [ite_eq_right hnot_lt] at hentry
      exact zero_ne_one hentry
    have hub := binaryRank_zoComplement_circulantBlockDiag_le (K := ℚ) hm (fun _ ↦ hk0) hkn
    have hrank : (circulantBlockDiag ℚ (fun _ ↦ k) sz).zoComplement.rank =
        (k + 1) * ℓ + t := by
      rw [rank_zoComplement_circulantBlockDiag (fun _ ↦ hk0) hkn hne_ones]
      have hterm : ∀ i : Fin m, sz i - Nat.gcd (sz i) k + 1 =
          if (i : ℕ) < ℓ then k + 1 else 1 := by
        intro i
        dsimp only [sz]
        split_ifs with hi
        · rw [Nat.gcd_eq_right (dvd_mul_left k 2)]
          omega
        · rw [Nat.gcd_self, Nat.sub_self]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, sum_fin_add_ite, one_mul]
    let hne_univ : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
    let d_fn : Fin m → ℕ := fun i ↦ if k < sz i then Nat.gcd (sz i) k else 1
    have hsup : Finset.univ.sup' hne_univ d_fn = k := by
      apply le_antisymm
      · refine Finset.sup'_le hne_univ d_fn fun i _ ↦ ?_
        by_cases hi : (i : ℕ) < ℓ
        · have hsz : sz i = 2 * k := ite_eq_left hi
          dsimp only [d_fn]
          rw [hsz, ite_eq_left (by omega), Nat.gcd_eq_right (dvd_mul_left k 2)]
        · have hsz : sz i = k := ite_eq_right hi
          dsimp only [d_fn]
          rw [hsz, ite_eq_right (Nat.lt_irrefl k)]
          omega
      · have hsz₀ : sz ⟨0, hm⟩ = 2 * k := ite_eq_left hℓ_pos
        have hd₀ : d_fn ⟨0, hm⟩ = k := by
          dsimp only [d_fn]
          rw [hsz₀, ite_eq_left (by omega), Nat.gcd_eq_right (dvd_mul_left k 2)]
        exact hd₀ ▸ Finset.le_sup' d_fn (Finset.mem_univ ⟨0, hm⟩)
    have hle_mid : (circulantBlockDiag ℚ (fun _ ↦ k) sz).zoComplement.binaryRank ≤
        (k + 1) * ℓ + t + (k - 1) := by
      rw [hrank, show Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
        (fun i ↦ if k < sz i then Nat.gcd (sz i) k else 1) = k from hsup] at hub
      omega
    exact hle_mid.trans (ceil_gap_bound hk ht_lt hr_eq)

/-- Specialization of `exists_isZeroOneRegular_binaryRank_and_zoComplement_le` to `k = 2`: for every
`4 ≤ r`, over any additive commutative group with `1 ≠ 0`, there exists a square `2`-regular
`{0, 1}`-matrix `M` with `M.binaryRank = r` and
`M.zoComplement.binaryRank ≤ ⌈(3 * (r : ℝ)) / 4⌉₊ + 1`. -/
theorem exists_isZeroOneRegular_two_binaryRank_and_zoComplement_le
    (R : Type*) [AddCommGroupWithOne R] [NeZero (1 : R)] {r : ℕ} (hr : 4 ≤ r) :
    ∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) R),
      M.IsZeroOneRegular 2 ∧ M.binaryRank = r ∧
        M.zoComplement.binaryRank ≤ ⌈(3 * (r : ℝ)) / 4⌉₊ + 1 := by
  obtain ⟨n, M, hreg, hbin, hle⟩ :=
    exists_isZeroOneRegular_binaryRank_and_zoComplement_le R (k := 2) (r := r) (by decide)
      (by omega : 2 * 2 ≤ r)
  have harg : (((2 : ℕ) : ℝ) + 1) / (2 * ((2 : ℕ) : ℝ)) * (r : ℝ) = (3 * (r : ℝ)) / 4 := by
    push_cast
    ring
  rw [harg] at hle
  exact ⟨n, M, hreg, hbin, by simpa using hle⟩

end RegularSeparation

/-! ### Joint non-vacuity and separation verification -/

section NonVacuity

/-- Concrete non-vacuity witness over `ℚ`:
1. `circulantZeros ℚ 9 3` belongs to `\mathcal{M}_{9, 2}` and the `18 × 18` two-block matrix with
   diagonal blocks `circulantZeros ℚ 9 3` and off-diagonal ones has binary rank at most `16`;
2. the complement of the `(6, 6 ; 9, 9)` circulant block diagonal matrix over `ℚ` has linear rank
   `14` and binary rank at most `16`;
3. at `k = 2, r = 4`, there exists a `2`-regular `{0, 1}`-matrix `M` over `ℚ` with
   `M.binaryRank = 4` and `M.zoComplement.binaryRank ≤ 4`, and at `k = 2, r = 8` there exists a
   `2`-regular `{0, 1}`-matrix `M'` with `M'.binaryRank = 8` and
   `M'.zoComplement.binaryRank ≤ 7 < M'.binaryRank`. -/
theorem zoComplement_circulantBlockDiag_rat_witness :
    let N := circulantBlockDiag ℚ (fun _ : Fin 2 ↦ 6) (fun _ : Fin 2 ↦ 9)
    MemSpecialRectFamily (circulantZeros ℚ 9 3) 9 2 ∧
      (blockOffDiagOnes fun _ : Fin 2 ↦ circulantZeros ℚ 9 3).binaryRank ≤ 16 ∧
      N.zoComplement.rank = 14 ∧
      N.zoComplement.binaryRank ≤ 16 ∧
      (∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ),
        M.IsZeroOneRegular 2 ∧ M.binaryRank = 4 ∧ M.zoComplement.binaryRank ≤ 4) ∧
      (∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ),
        M.IsZeroOneRegular 2 ∧ M.binaryRank = 8 ∧ M.zoComplement.binaryRank < M.binaryRank) := by
  intro N
  have h93 : MemSpecialRectFamily (circulantZeros ℚ 9 3) 9 2 := by
    simpa using memSpecialRectFamily_circulantZeros (R := ℚ) (n := 9) (k := 3)
      (by decide) (by decide)
  have hoff93 : (blockOffDiagOnes fun _ : Fin 2 ↦ circulantZeros ℚ 9 3).binaryRank ≤ 16 := by
    have hle := binaryRank_blockOffDiagOnes_le (m := 2) (by decide) (fun _ ↦ h93)
    have hrhs : (∑ _ : Fin 2, (9 - 2)) +
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by decide⟩⟩) (fun _ : Fin 2 ↦ 2) =
        16 := by decide
    exact hle.trans_eq hrhs
  have hN_ne : N ≠ Matrix.of fun _ _ ↦ 1 := by
    intro hones
    have h0 : N ⟨0, 0⟩ ⟨1, 0⟩ = 0 :=
      circulantBlockDiag_apply_ne (k := fun _ ↦ 6) (n := fun _ ↦ 9) 0 0 (by decide)
    have h1 : N ⟨0, 0⟩ ⟨1, 0⟩ = 1 := by rw [hones]; rfl
    exact zero_ne_one (h0.symm.trans h1)
  have hN_rank : N.zoComplement.rank = 14 := by
    have hr := rank_zoComplement_circulantBlockDiag (K := ℚ) (m := 2)
      (k := fun _ ↦ 6) (n := fun _ ↦ 9) (fun _ ↦ by decide) (fun _ ↦ by decide) hN_ne
    exact hr.trans (by decide)
  have hN_bin : N.zoComplement.binaryRank ≤ 16 := by
    have hub := binaryRank_zoComplement_circulantBlockDiag_le (K := ℚ) (m := 2) (by decide)
      (k := fun _ ↦ 6) (n := fun _ ↦ 9) (fun _ ↦ by decide) (fun _ ↦ by decide)
    rw [hN_rank] at hub
    have hsup : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by decide⟩⟩)
        (fun _ : Fin 2 ↦ if (6 : ℕ) < 9 then Nat.gcd 9 6 else 1) = 3 := by decide
    rw [hsup] at hub
    omega
  obtain ⟨n₄, M₄, hreg₄, hbin₄, hcomp₄⟩ :=
    exists_isZeroOneRegular_binaryRank_and_zoComplement_le ℚ (k := 2) (r := 4)
      (by decide) (by decide)
  have h4 : M₄.zoComplement.binaryRank ≤ 4 := hcomp₄.trans_eq (by norm_num)
  obtain ⟨n₈, M₈, hreg₈, hbin₈, hcomp₈⟩ :=
    exists_isZeroOneRegular_binaryRank_and_zoComplement_le ℚ (k := 2) (r := 8)
      (by decide) (by decide)
  have h7 : M₈.zoComplement.binaryRank ≤ 7 := hcomp₈.trans_eq (by norm_num)
  exact ⟨h93, hoff93, hN_rank, hN_bin,
    ⟨n₄, M₄, hreg₄, hbin₄, h4⟩,
    ⟨n₈, M₈, hreg₈, hbin₈, by omega⟩⟩

end NonVacuity

end Papers.arxiv_2204_08942
