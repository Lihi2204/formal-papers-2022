module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Panja, Sachchidanand Prasad, "The
   image of polynomials and Waring type problems on upper triangular matrix algebras",
   arXiv:2206.08827, https://arxiv.org/abs/2206.08827, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.04.027. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08827.MultiIndex

/-!
# Waring Sumset Definitions, Index-Count Invariant, and Chain-Rank Combinatorics

Shared definitions and combinatorial foundations for the Waring-type sumset decompositions on
$T_m(K)$ in `Papers/arxiv-2206.08827` (*The image of polynomials and Waring type problems on upper
triangular matrix algebras*, Saikat Panja and Sachchidanand Prasad, `arXiv:2206.08827`), proved
under standard Lean axioms and scoped strictly inside `namespace Papers.arxiv_2206_08827`:

1. **Sumsets (`KFoldSum`)**:
   - `kFoldSum`: the $d$-fold sumset of a subset of an additive commutative monoid, with basic
     membership, small-$d$, ideal/submonoid containment, and monotonicity API.
2. **Minimum distinct index count (`MinDistinctIndexCount`)**:
   - `minDistinctIndexCount`: the invariant
     $I_p = \min\{|\{i_1, \ldots, i_t\}| : p_{i_1 \cdots i_t} \neq 0\}$ and its characterizations at
     $I_p = 1$ and $I_p = t$.
3. **Chain-rank combinatorics (`ChainRank`)**:
   - The canonical chain `etaStar`, lexicographic `(gap, row)` rank bounds on strict chains, and
     shared rank-congruence theorems `lift_entry_congr_of_le_rank` and
     `lift_entry_add_etaStar_eq_of_lt_rank`.

## Main declarations

- `Papers.arxiv_2206_08827.kFoldSum`
- `Papers.arxiv_2206_08827.minDistinctIndexCount`
- `Papers.arxiv_2206_08827.etaStar`
- `Papers.arxiv_2206_08827.lift_entry_congr_of_le_rank`
- `Papers.arxiv_2206_08827.lift_entry_add_etaStar_eq_of_lt_rank`

## Source correspondence

- `sec_waring.tex` (lines 7–15): `kFoldSum`, `minDistinctIndexCount`.
-/

public section

namespace Papers.arxiv_2206_08827

open FreeAlgebra

/-! ### 1. Sumsets -/

section KFoldSum

variable {M : Type*} [AddCommMonoid M]

/-- The `d`-fold sumset `{x | ∃ f : Fin d → M, (∀ i, f i ∈ S) ∧ ∑ i, f i = x}` of a subset
`S : Set M` of an additive commutative monoid. -/
def kFoldSum (S : Set M) (d : ℕ) : Set M :=
  {x | ∃ f : Fin d → M, (∀ i, f i ∈ S) ∧ ∑ i, f i = x}

/-- Definitional expansion of `kFoldSum`. -/
theorem kFoldSum_def (S : Set M) (d : ℕ) :
    kFoldSum S d = {x | ∃ f : Fin d → M, (∀ i, f i ∈ S) ∧ ∑ i, f i = x} := by
  rfl

/-- Membership characterization for `kFoldSum`. -/
@[simp, grind =]
theorem mem_kFoldSum_iff {S : Set M} {d : ℕ} {x : M} :
    x ∈ kFoldSum S d ↔ ∃ f : Fin d → M, (∀ i, f i ∈ S) ∧ ∑ i, f i = x := by
  rfl

/-- The `0`-fold sumset of any set is `{0}`. -/
@[simp]
theorem kFoldSum_zero (S : Set M) : kFoldSum S 0 = {0} := by
  ext x
  simp only [mem_kFoldSum_iff, Finset.univ_eq_empty, Finset.sum_empty, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, hx⟩ ↦ hx.symm, fun hx ↦ ⟨Fin.elim0, fun i ↦ Fin.elim0 i, hx.symm⟩⟩

/-- The `1`-fold sumset of any set `S` is `S` itself. -/
@[simp]
theorem kFoldSum_one (S : Set M) : kFoldSum S 1 = S := by
  ext x
  simp only [mem_kFoldSum_iff, Fin.sum_univ_one]
  exact ⟨fun ⟨f, hf, hfx⟩ ↦ hfx ▸ hf 0, fun hx ↦ ⟨fun _ ↦ x, fun _ ↦ hx, rfl⟩⟩

/-- The `2`-fold sumset of `S` equals `Set.image2 (· + ·) S S`. -/
theorem kFoldSum_two (S : Set M) : kFoldSum S 2 = Set.image2 (· + ·) S S := by
  ext x
  simp only [mem_kFoldSum_iff, Set.mem_image2]
  constructor
  · rintro ⟨f, hf, hfx⟩
    exact ⟨f 0, hf 0, f 1, hf 1, by simpa [Fin.sum_univ_two] using hfx⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    refine ⟨![a, b], fun i ↦ ?_, by simpa [Fin.sum_univ_two] using hab⟩
    fin_cases i
    · exact ha
    · exact hb

/-- If `S` is contained in an additive submonoid `H`, then `kFoldSum S d ⊆ H`. -/
theorem kFoldSum_subset_of_addSubmonoid {S : Set M} {H : AddSubmonoid M} (hSH : S ⊆ (H : Set M))
    (d : ℕ) : kFoldSum S d ⊆ (H : Set M) := by
  rintro x ⟨f, hf, rfl⟩
  exact sum_mem fun i _ ↦ hSH (hf i)

/-- If `S` is contained in a two-sided ideal `I` of a ring `A`, then `kFoldSum S d ⊆ I`. -/
theorem kFoldSum_subset_of_twoSidedIdeal {A : Type*} [NonUnitalNonAssocRing A] {S : Set A}
    {I : TwoSidedIdeal A} (hSI : S ⊆ (I : Set A)) (d : ℕ) :
    kFoldSum S d ⊆ (I : Set A) := by
  rintro x ⟨f, hf, rfl⟩
  exact Finset.sum_induction f (· ∈ I) (fun _ _ ha hb ↦ I.add_mem ha hb) I.zero_mem
    fun i _ ↦ hSI (hf i)

/-- If `0 ∈ S` and `d₁ ≤ d₂`, then `kFoldSum S d₁ ⊆ kFoldSum S d₂`. -/
theorem kFoldSum_mono_right {S : Set M} (h0 : (0 : M) ∈ S) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    kFoldSum S d₁ ⊆ kFoldSum S d₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  rintro x ⟨f, hf, rfl⟩
  refine ⟨fun j ↦ if h : (j : ℕ) < d₁ then f ⟨j, h⟩ else 0, fun j ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact hf ⟨j, h⟩
    · exact h0
  · rw [Fin.sum_univ_add]
    have h1 : ∑ i : Fin d₁, (if h : ((Fin.castAdd k i : Fin (d₁ + k)) : ℕ) < d₁ then
        f ⟨(Fin.castAdd k i : Fin (d₁ + k)), h⟩ else 0) = ∑ i : Fin d₁, f i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Fin.is_lt]
    have h2 : ∑ j : Fin k, (if h : ((Fin.natAdd d₁ j : Fin (d₁ + k)) : ℕ) < d₁ then
        f ⟨(Fin.natAdd d₁ j : Fin (d₁ + k)), h⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp
    rw [h1, h2, add_zero]

/-- If `p` has zero constant term, then `0 ∈ polyImage m p`. -/
theorem zero_mem_polyImage_of_hasZeroConstTerm {R : Type*} [CommSemiring R] {n m : ℕ}
    {p : FreeAlgebra R (Fin n)} (hp : HasZeroConstTerm p) :
    (0 : UpperTriangularAlg R m) ∈ polyImage m p :=
  ⟨0, lift_zero_of_hasZeroConstTerm hp⟩

end KFoldSum

/-! ### 2. Minimum distinct index count -/

section MinDistinctIndexCount

/-- The minimum number `I_p` of distinct variable indices occurring in a weight-`t` tuple
`idx : Fin t → Fin n` with `mipPoly p idx ≠ 0`. -/
noncomputable def minDistinctIndexCount (K : Type*) [Field K] {n : ℕ}
    (p : FreeAlgebra K (Fin n)) (t : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ idx : Fin t → Fin n, mipPoly p idx ≠ 0 ∧ (Finset.univ.image idx).card = k}

/-- Definitional expansion of `minDistinctIndexCount`. -/
theorem minDistinctIndexCount_def (K : Type*) [Field K] {n : ℕ}
    (p : FreeAlgebra K (Fin n)) (t : ℕ) :
    minDistinctIndexCount K p t =
      sInf {k : ℕ |
        ∃ idx : Fin t → Fin n, mipPoly p idx ≠ 0 ∧ (Finset.univ.image idx).card = k} := by
  rfl

variable {K : Type*} [Field K] {n t : ℕ}

/-- Any tuple `idx : Fin t → Fin n` with `mipPoly p idx ≠ 0` upper-bounds
`minDistinctIndexCount K p t`. -/
theorem minDistinctIndexCount_le {p : FreeAlgebra K (Fin n)} {idx : Fin t → Fin n}
    (hidx : mipPoly p idx ≠ 0) :
    minDistinctIndexCount K p t ≤ (Finset.univ.image idx).card :=
  Nat.sInf_le ⟨idx, hidx, rfl⟩

/-- Whenever some weight-`t` multi-index polynomial of `p` is nonzero, there exists a tuple `idx`
achieving `minDistinctIndexCount K p t`. -/
theorem exists_mipPoly_ne_zero_card_eq_minDistinctIndexCount {p : FreeAlgebra K (Fin n)}
    (hex : ∃ idx : Fin t → Fin n, mipPoly p idx ≠ 0) :
    ∃ idx : Fin t → Fin n,
      mipPoly p idx ≠ 0 ∧ (Finset.univ.image idx).card = minDistinctIndexCount K p t := by
  obtain ⟨idx, hidx⟩ := hex
  exact Nat.sInf_mem (s := {k : ℕ | ∃ idx : Fin t → Fin n,
    mipPoly p idx ≠ 0 ∧ (Finset.univ.image idx).card = k}) ⟨_, idx, hidx, rfl⟩

/-- For `1 ≤ t`, `minDistinctIndexCount K p t = 1` if and only if some constant tuple `fun _ ↦ i₀`
has nonzero `mipPoly p`. -/
theorem minDistinctIndexCount_eq_one_iff {p : FreeAlgebra K (Fin n)} (ht : 1 ≤ t) :
    minDistinctIndexCount K p t = 1 ↔ ∃ i₀ : Fin n, mipPoly p (fun _ : Fin t ↦ i₀) ≠ 0 := by
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  set S : Set ℕ := {k : ℕ | ∃ idx : Fin t → Fin n,
    mipPoly p idx ≠ 0 ∧ (Finset.univ.image idx).card = k}
  constructor
  · intro h1
    change sInf S = 1 at h1
    have hne : S.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Nat.sInf_empty] at h1
      omega
    obtain ⟨idx, hidx, hcard⟩ := Nat.sInf_mem hne
    rw [h1, Finset.card_eq_one] at hcard
    obtain ⟨i₀, hi₀⟩ := hcard
    refine ⟨i₀, ?_⟩
    have heq : idx = fun _ ↦ i₀ := funext fun s ↦ by
      have hmem : idx s ∈ Finset.univ.image idx := Finset.mem_image_of_mem idx (Finset.mem_univ s)
      rw [hi₀, Finset.mem_singleton] at hmem
      exact hmem
    rwa [← heq]
  · rintro ⟨i₀, hi₀⟩
    have hcard : (Finset.univ.image (fun _ : Fin t ↦ i₀)).card = 1 := by
      rw [Finset.image_const Finset.univ_nonempty, Finset.card_singleton]
    have hle : minDistinctIndexCount K p t ≤ 1 := hcard ▸ minDistinctIndexCount_le hi₀
    obtain ⟨idx, _, hcard'⟩ :=
      exists_mipPoly_ne_zero_card_eq_minDistinctIndexCount ⟨fun _ ↦ i₀, hi₀⟩
    have hpos : 1 ≤ minDistinctIndexCount K p t := by
      rw [← hcard']
      exact Finset.card_pos.mpr ((Finset.univ_nonempty (α := Fin t)).image idx)
    omega

/-- `minDistinctIndexCount K p t` never exceeds `t`. -/
theorem minDistinctIndexCount_le_self (p : FreeAlgebra K (Fin n)) (t : ℕ) :
    minDistinctIndexCount K p t ≤ t := by
  by_cases hex : ∃ idx : Fin t → Fin n, mipPoly p idx ≠ 0
  · obtain ⟨idx, hidx⟩ := hex
    exact (minDistinctIndexCount_le hidx).trans
      (Finset.card_image_le.trans (by simp))
  · have hempty : {k : ℕ | ∃ idx : Fin t → Fin n,
        mipPoly p idx ≠ 0 ∧ (Finset.univ.image idx).card = k} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨idx, hidx, _⟩
      exact hex ⟨idx, hidx⟩
    rw [minDistinctIndexCount_def, hempty, Nat.sInf_empty]
    exact Nat.zero_le t

/-- If `minDistinctIndexCount K p t = t` and `mipPoly p idx ≠ 0`, then `idx` is injective. -/
theorem injective_of_minDistinctIndexCount_eq_self {p : FreeAlgebra K (Fin n)} {idx : Fin t → Fin n}
    (hI : minDistinctIndexCount K p t = t) (hidx : mipPoly p idx ≠ 0) :
    Function.Injective idx := by
  have hle : t ≤ (Finset.univ.image idx).card :=
    calc t = minDistinctIndexCount K p t := hI.symm
      _ ≤ (Finset.univ.image idx).card := minDistinctIndexCount_le hidx
  have hge : (Finset.univ.image idx).card ≤ Finset.univ.card := Finset.card_image_le
  have hcard : (Finset.univ.image idx).card = (Finset.univ : Finset (Fin t)).card := by
    have ht : (Finset.univ : Finset (Fin t)).card = t := by simp
    omega
  intro a b hab
  exact Finset.injOn_of_card_image_eq hcard (Finset.mem_univ a) (Finset.mem_univ b) hab

end MinDistinctIndexCount

/-! ### 3. Shared chain-rank combinatorics -/

section ChainRank

/-- A strictly monotone map `η : Fin (r + 1) → Fin m` increases by at least `b - a` between
indices `a ≤ b`. -/
theorem strictMono_fin_diff_le {m r : ℕ} {η : Fin (r + 1) → Fin m} (hη : StrictMono η)
    {a b : Fin (r + 1)} (hab : a ≤ b) :
    (η a : ℕ) + ((b : ℕ) - (a : ℕ)) ≤ (η b : ℕ) := by
  suffices h : ∀ d : ℕ, ∀ x y : Fin (r + 1), (x : ℕ) + d = (y : ℕ) →
      (η x : ℕ) + d ≤ (η y : ℕ) by
    exact h ((b : ℕ) - (a : ℕ)) a b (by have : (a : ℕ) ≤ (b : ℕ) := hab; omega)
  intro d
  induction d with
  | zero =>
    intro x y hxy
    have : x = y := Fin.ext (by omega)
    subst this
    simp
  | succ d ih =>
    intro x y hxy
    let x' : Fin (r + 1) := ⟨(x : ℕ) + 1, by omega⟩
    have hlt : (η x : ℕ) < (η x' : ℕ) := hη (Fin.mk_lt_mk.mpr (by omega))
    have hstep := ih x' y (by dsimp [x']; omega)
    omega

/-- The canonical chain `η* : Fin (t + 1) → Fin m` stepping consecutively by `1` from
`γ = k₀ - (t - 1)` to `k₀` and then jumping directly to `β`. -/
def etaStar {m t : ℕ} (_ht : 1 ≤ t) {k₀ β : Fin m}
    (hk₀ : t - 1 ≤ k₀.val) (_hkβ : k₀ < β) : Fin (t + 1) → Fin m :=
  fun s ↦ if h : s.val < t then ⟨k₀.val - (t - 1) + s.val, by omega⟩ else β

/-- Definitional expansion of `etaStar`. -/
theorem etaStar_def {m t : ℕ} (ht : 1 ≤ t) {k₀ β : Fin m}
    (hk₀ : t - 1 ≤ k₀.val) (hkβ : k₀ < β) :
    etaStar ht hk₀ hkβ =
      fun s ↦ if h : s.val < t then ⟨k₀.val - (t - 1) + s.val, by omega⟩ else β := by
  rfl

/-- Value of `etaStar` at `0`. -/
theorem etaStar_zero {m t : ℕ} (ht : 1 ≤ t) {k₀ β : Fin m}
    (hk₀ : t - 1 ≤ k₀.val) (hkβ : k₀ < β) :
    etaStar ht hk₀ hkβ 0 = ⟨k₀.val - (t - 1), by omega⟩ := by
  apply Fin.ext
  have h0 : 0 < t := by omega
  rw [etaStar_def]
  simp only [Fin.val_zero, h0, ↓reduceDIte, add_zero]

/-- Value of `etaStar` at `Fin.last t`. -/
theorem etaStar_last {m t : ℕ} (ht : 1 ≤ t) {k₀ β : Fin m}
    (hk₀ : t - 1 ≤ k₀.val) (hkβ : k₀ < β) :
    etaStar ht hk₀ hkβ (Fin.last t) = β := by
  rw [etaStar_def]
  simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]

/-- Value of `etaStar` at `j.castSucc` for `j : Fin t`. -/
theorem etaStar_castSucc {m t : ℕ} (ht : 1 ≤ t) {k₀ β : Fin m}
    (hk₀ : t - 1 ≤ k₀.val) (hkβ : k₀ < β) (j : Fin t) :
    etaStar ht hk₀ hkβ j.castSucc = ⟨k₀.val - (t - 1) + j.val, by omega⟩ := by
  apply Fin.ext
  rw [etaStar_def]
  simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte]

/-- Value of `etaStar` at `j.succ` when `j.val < t - 1`. -/
theorem etaStar_succ_of_lt {m t : ℕ} (ht : 1 ≤ t) {k₀ β : Fin m}
    (hk₀ : t - 1 ≤ k₀.val) (hkβ : k₀ < β) {j : Fin t} (hj : j.val < t - 1) :
    etaStar ht hk₀ hkβ j.succ = ⟨k₀.val - (t - 1) + j.val + 1, by omega⟩ := by
  apply Fin.ext
  have hj' : j.val + 1 < t := by omega
  rw [etaStar_def]
  simp only [Fin.val_succ, hj', ↓reduceDIte]
  omega

/-- The final step of `etaStar` jumps from `k₀` to `β`. -/
theorem etaStar_last_step {m t : ℕ} (ht : 1 ≤ t) {k₀ β : Fin m}
    (hk₀ : t - 1 ≤ k₀.val) (hkβ : k₀ < β) :
    etaStar ht hk₀ hkβ (⟨t - 1, by omega⟩ : Fin t).castSucc = k₀ ∧
      etaStar ht hk₀ hkβ (⟨t - 1, by omega⟩ : Fin t).succ = β := by
  constructor
  · rw [etaStar_castSucc]
    exact Fin.ext (by dsimp only; omega)
  · have hnot : ¬ ((⟨t - 1, by omega⟩ : Fin t).succ : Fin (t + 1)).val < t := by
      simp only [Fin.val_succ]; omega
    rw [etaStar_def]
    simp only [hnot, ↓reduceDIte]

/-- The canonical chain `etaStar` is strictly monotone. -/
theorem strictMono_etaStar {m t : ℕ} (ht : 1 ≤ t) {k₀ β : Fin m}
    (hk₀ : t - 1 ≤ k₀.val) (hkβ : k₀ < β) :
    StrictMono (etaStar ht hk₀ hkβ) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro j
  rw [etaStar_castSucc]
  by_cases hj : j.val < t - 1
  · rw [etaStar_succ_of_lt ht hk₀ hkβ hj]
    exact Fin.mk_lt_mk.mpr (by omega)
  · have hnot : ¬ (j.succ : Fin (t + 1)).val < t := by simp only [Fin.val_succ]; omega
    rw [etaStar_def]
    simp only [hnot, ↓reduceDIte]
    exact Fin.mk_lt_mk.mpr (by have : k₀.val < β.val := hkβ; omega)

/-- `etaStar` belongs to `strictChains m ⟨k₀.val - (t - 1), _⟩ β t`. -/
theorem etaStar_mem_strictChains {m t : ℕ} (ht : 1 ≤ t) {k₀ β : Fin m}
    (hk₀ : t - 1 ≤ k₀.val) (hkβ : k₀ < β) :
    etaStar ht hk₀ hkβ ∈ strictChains m ⟨k₀.val - (t - 1), by omega⟩ β t :=
  mem_strictChains_iff.mpr
    ⟨strictMono_etaStar ht hk₀ hkβ, etaStar_zero ht hk₀ hkβ, etaStar_last ht hk₀ hkβ⟩

/-- Every step of a strict chain of length `r ≥ t` from `k₀ - (t - 1)` to `β` has lexicographic
rank at most `m * (β - k₀) + k₀`. -/
theorem strictChains_step_rank_le {m t r : ℕ} (ht : 1 ≤ t) {k₀ β : Fin m}
    (hk₀ : t - 1 ≤ k₀.val) (hkβ : k₀ < β) (hr : t ≤ r)
    {η : Fin (r + 1) → Fin m} (hη : η ∈ strictChains m ⟨k₀.val - (t - 1), by omega⟩ β r)
    (j : Fin r) :
    m * ((η j.succ).val - (η j.castSucc).val) + (η j.castSucc).val ≤
      m * (β.val - k₀.val) + k₀.val := by
  rw [mem_strictChains_iff] at hη
  have hlo := strictMono_fin_diff_le hη.1 (Fin.zero_le j.castSucc)
  have hhi := strictMono_fin_diff_le hη.1 (Fin.le_last j.succ)
  rw [hη.2.1] at hlo
  rw [hη.2.2] at hhi
  simp only [Fin.val_zero, Nat.sub_zero, Fin.val_castSucc, Fin.val_last, Fin.val_succ] at hlo hhi
  have hstep : (η j.castSucc).val < (η j.succ).val := hη.1 Fin.castSucc_lt_succ
  have hgap_le : (η j.succ).val - (η j.castSucc).val ≤ β.val - k₀.val := by
    have : k₀.val < β.val := hkβ
    omega
  rcases lt_or_eq_of_le hgap_le with hgap_lt | hgap_eq
  · have hmul : m * ((η j.succ).val - (η j.castSucc).val + 1) ≤ m * (β.val - k₀.val) :=
      Nat.mul_le_mul_left m hgap_lt
    have hltm : (η j.castSucc).val < m := (η j.castSucc).isLt
    rw [Nat.mul_add, mul_one] at hmul
    omega
  · have ha_le : (η j.castSucc).val ≤ k₀.val := by
      have : k₀.val < β.val := hkβ
      have : j.val < r := j.isLt
      omega
    rw [hgap_eq]
    omega

/-- Equality in `strictChains_step_rank_le` forces `r = t`, `j = t - 1`, `η j.castSucc = k₀`, and
`η j.succ = β`. -/
theorem strictChains_step_rank_eq_forces {m t r : ℕ} (ht : 1 ≤ t) {k₀ β : Fin m}
    (hk₀ : t - 1 ≤ k₀.val) (hkβ : k₀ < β) (hr : t ≤ r)
    {η : Fin (r + 1) → Fin m} (hη : η ∈ strictChains m ⟨k₀.val - (t - 1), by omega⟩ β r)
    (j : Fin r)
    (heq : m * ((η j.succ).val - (η j.castSucc).val) + (η j.castSucc).val =
      m * (β.val - k₀.val) + k₀.val) :
    r = t ∧ j.val = t - 1 ∧ η j.castSucc = k₀ ∧ η j.succ = β := by
  rw [mem_strictChains_iff] at hη
  have hlo := strictMono_fin_diff_le hη.1 (Fin.zero_le j.castSucc)
  have hhi := strictMono_fin_diff_le hη.1 (Fin.le_last j.succ)
  rw [hη.2.1] at hlo
  rw [hη.2.2] at hhi
  simp only [Fin.val_zero, Nat.sub_zero, Fin.val_castSucc, Fin.val_last, Fin.val_succ] at hlo hhi
  have hstep : (η j.castSucc).val < (η j.succ).val := hη.1 Fin.castSucc_lt_succ
  have hgap_le : (η j.succ).val - (η j.castSucc).val ≤ β.val - k₀.val := by
    have : k₀.val < β.val := hkβ
    omega
  have hgap_eq : (η j.succ).val - (η j.castSucc).val = β.val - k₀.val := by
    by_contra hne
    have hlt : (η j.succ).val - (η j.castSucc).val < β.val - k₀.val := lt_of_le_of_ne hgap_le hne
    have hmul : m * ((η j.succ).val - (η j.castSucc).val + 1) ≤ m * (β.val - k₀.val) :=
      Nat.mul_le_mul_left m hlt
    have hltm : (η j.castSucc).val < m := (η j.castSucc).isLt
    rw [Nat.mul_add, mul_one] at hmul
    omega
  have hrow_eq : (η j.castSucc).val = k₀.val := by
    rw [hgap_eq] at heq
    omega
  have hkβ' : k₀.val < β.val := hkβ
  have hjlt : j.val < r := j.isLt
  refine ⟨by omega, by omega, Fin.ext hrow_eq, Fin.ext (by omega)⟩

/-- Any length-`t` strict chain from `k₀ - (t - 1)` to `β` attaining the maximum step rank must be
`etaStar`. -/
theorem strictChains_eq_etaStar_of_rank_eq {m t : ℕ} (ht : 1 ≤ t) {k₀ β : Fin m}
    (hk₀ : t - 1 ≤ k₀.val) (hkβ : k₀ < β)
    {η : Fin (t + 1) → Fin m} (hη : η ∈ strictChains m ⟨k₀.val - (t - 1), by omega⟩ β t)
    (j : Fin t)
    (heq : m * ((η j.succ).val - (η j.castSucc).val) + (η j.castSucc).val =
      m * (β.val - k₀.val) + k₀.val) :
    η = etaStar ht hk₀ hkβ := by
  obtain ⟨_, hjval, hjcast, _⟩ := strictChains_step_rank_eq_forces ht hk₀ hkβ le_rfl hη j heq
  rw [mem_strictChains_iff] at hη
  funext s
  by_cases hs : s.val < t
  · have hsle : s ≤ j.castSucc := Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega)
    have hlo := strictMono_fin_diff_le hη.1 (Fin.zero_le s)
    have hhi := strictMono_fin_diff_le hη.1 hsle
    rw [hη.2.1] at hlo
    rw [hjcast] at hhi
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_castSucc] at hlo hhi
    apply Fin.ext
    rw [etaStar_def]
    simp only [hs, ↓reduceDIte]
    omega
  · have hslast : s = Fin.last t := Fin.ext (by have := s.isLt; simp only [Fin.val_last]; omega)
    rw [hslast, hη.2.2, etaStar_last]

/-- If two matrix tuples `u₁, u₂ : Fin n → UpperTriangularAlg K m` share the same diagonals and
agree on every strictly upper-triangular entry `(α, β)` of lexicographic rank at most
`m * (β₀ - k₀) + k₀`, then evaluating `p` yields the same `(k₀ - (t - 1), β₀)` entry. -/
theorem lift_entry_congr_of_le_rank {K : Type*} [Field K] {n m t : ℕ}
    {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p) (ht : 1 ≤ t)
    (hsat : Algebra.SatisfiesPoly K (UpperTriangularAlg K t) p)
    {u₁ u₂ : Fin n → UpperTriangularAlg K m}
    {k₀ β₀ : Fin m} (hk₀ : t - 1 ≤ k₀.val) (hkβ : k₀ < β₀)
    (hdiag : ∀ (i : Fin n) (α : Fin m),
      (u₁ i : Matrix (Fin m) (Fin m) K) α α = (u₂ i : Matrix (Fin m) (Fin m) K) α α)
    (hupper : ∀ (i : Fin n) {α β : Fin m}, α < β →
      m * (β.val - α.val) + α.val ≤ m * (β₀.val - k₀.val) + k₀.val →
      (u₁ i : Matrix (Fin m) (Fin m) K) α β = (u₂ i : Matrix (Fin m) (Fin m) K) α β) :
    let γ : Fin m := ⟨k₀.val - (t - 1), by omega⟩
    (FreeAlgebra.lift K u₁ p : Matrix (Fin m) (Fin m) K) γ β₀ =
      (FreeAlgebra.lift K u₂ p : Matrix (Fin m) (Fin m) K) γ β₀ := by
  intro γ
  have hγβ : γ < β₀ := Fin.mk_lt_mk.mpr (by have : k₀.val < β₀.val := hkβ; omega)
  rw [lift_apply_eq_sum_polyWeightEntry_of_satisfiesPoly hp ht hsat _ hγβ,
    lift_apply_eq_sum_polyWeightEntry_of_satisfiesPoly hp ht hsat _ hγβ]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [polyWeightEntry_def, polyWeightEntry_def]
  refine Finset.sum_congr rfl fun η hη ↦ Finset.sum_congr rfl fun idx' _ ↦ ?_
  congr 1
  · exact congrArg (fun f ↦ MvPolynomial.eval f (mipPoly p idx'))
      (funext fun ⟨a, i⟩ ↦ hdiag i (η a))
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hlt : η j.castSucc < η j.succ := (mem_strictChains_iff.mp hη).1 Fin.castSucc_lt_succ
    have hrank := strictChains_step_rank_le ht hk₀ hkβ (Finset.mem_Icc.mp hr).1 hη j
    exact hupper (idx' j) hlt hrank

/-- If two matrix tuples `u₁, u₂ : Fin n → UpperTriangularAlg K m` share the same diagonals and
agree on every strictly upper-triangular entry `(α, β)` of lexicographic rank strictly less than
`m * (β₀ - k₀) + k₀`, then the `(k₀ - (t - 1), β₀)` entries of `FreeAlgebra.lift K u₁ p` and
`FreeAlgebra.lift K u₂ p` differ only in the single `etaStar` weight-`t` chain term. -/
theorem lift_entry_add_etaStar_eq_of_lt_rank {K : Type*} [Field K] {n m t : ℕ}
    {p : FreeAlgebra K (Fin n)} (hp : HasZeroConstTerm p) (ht : 1 ≤ t)
    (hsat : Algebra.SatisfiesPoly K (UpperTriangularAlg K t) p)
    {u₁ u₂ : Fin n → UpperTriangularAlg K m}
    {k₀ β₀ : Fin m} (hk₀ : t - 1 ≤ k₀.val) (hkβ : k₀ < β₀)
    (hdiag : ∀ (i : Fin n) (α : Fin m),
      (u₁ i : Matrix (Fin m) (Fin m) K) α α = (u₂ i : Matrix (Fin m) (Fin m) K) α α)
    (hupper : ∀ (i : Fin n) {α β : Fin m}, α < β →
      m * (β.val - α.val) + α.val < m * (β₀.val - k₀.val) + k₀.val →
      (u₁ i : Matrix (Fin m) (Fin m) K) α β = (u₂ i : Matrix (Fin m) (Fin m) K) α β) :
    let γ : Fin m := ⟨k₀.val - (t - 1), by omega⟩
    let η := etaStar ht hk₀ hkβ
    (FreeAlgebra.lift K u₁ p : Matrix (Fin m) (Fin m) K) γ β₀ +
      ∑ idx' : Fin t → Fin n,
        MvPolynomial.eval
          (fun q : Fin (t + 1) × Fin n ↦
            (u₂ q.2 : Matrix (Fin m) (Fin m) K) (η q.1) (η q.1))
          (mipPoly p idx') *
        ∏ s : Fin t, (u₂ (idx' s) : Matrix (Fin m) (Fin m) K) (η s.castSucc) (η s.succ) =
    (∑ idx' : Fin t → Fin n,
        MvPolynomial.eval
          (fun q : Fin (t + 1) × Fin n ↦
            (u₁ q.2 : Matrix (Fin m) (Fin m) K) (η q.1) (η q.1))
          (mipPoly p idx') *
        ∏ s : Fin t, (u₁ (idx' s) : Matrix (Fin m) (Fin m) K) (η s.castSucc) (η s.succ)) +
      (FreeAlgebra.lift K u₂ p : Matrix (Fin m) (Fin m) K) γ β₀ := by
  intro γ η
  have hγβ : γ < β₀ := Fin.mk_lt_mk.mpr (by have : k₀.val < β₀.val := hkβ; omega)
  have ht_mem : t ∈ Finset.Icc t (β₀.val - γ.val) := by
    rw [Finset.mem_Icc]
    have : k₀.val < β₀.val := hkβ
    dsimp [γ]
    omega
  rw [lift_apply_eq_sum_polyWeightEntry_of_satisfiesPoly hp ht hsat _ hγβ,
    lift_apply_eq_sum_polyWeightEntry_of_satisfiesPoly hp ht hsat _ hγβ,
    ← Finset.add_sum_erase _ _ ht_mem, ← Finset.add_sum_erase _ _ ht_mem]
  have hr_erase : ∑ r ∈ (Finset.Icc t (β₀.val - γ.val)).erase t,
      polyWeightEntry u₁ p γ β₀ r =
      ∑ r ∈ (Finset.Icc t (β₀.val - γ.val)).erase t,
        polyWeightEntry u₂ p γ β₀ r := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrne : r ≠ t := (Finset.mem_erase.mp hr).1
    have hrge : t ≤ r := (Finset.mem_Icc.mp (Finset.mem_erase.mp hr).2).1
    rw [polyWeightEntry_def, polyWeightEntry_def]
    refine Finset.sum_congr rfl fun θ hθ ↦ Finset.sum_congr rfl fun idx' _ ↦ ?_
    congr 1
    · exact congrArg (fun f ↦ MvPolynomial.eval f (mipPoly p idx'))
        (funext fun ⟨a, i⟩ ↦ hdiag i (θ a))
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hlt : θ j.castSucc < θ j.succ := (mem_strictChains_iff.mp hθ).1 Fin.castSucc_lt_succ
      have hle := strictChains_step_rank_le ht hk₀ hkβ hrge hθ j
      have hlt_rank : m * ((θ j.succ).val - (θ j.castSucc).val) + (θ j.castSucc).val <
          m * (β₀.val - k₀.val) + k₀.val :=
        lt_of_le_of_ne hle fun heq ↦
          hrne (strictChains_step_rank_eq_forces ht hk₀ hkβ hrge hθ j heq).1
      exact hupper (idx' j) hlt hlt_rank
  rw [hr_erase]
  rw [polyWeightEntry_def, polyWeightEntry_def]
  have hη_mem : η ∈ strictChains m γ β₀ t := etaStar_mem_strictChains ht hk₀ hkβ
  rw [← Finset.add_sum_erase _ _ hη_mem, ← Finset.add_sum_erase _ _ hη_mem]
  have hη_erase :
      ∑ θ ∈ (strictChains m γ β₀ t).erase η,
        ∑ idx' : Fin t → Fin n,
          MvPolynomial.eval
            (fun q : Fin (t + 1) × Fin n ↦
              (u₁ q.2 : Matrix (Fin m) (Fin m) K) (θ q.1) (θ q.1))
            (mipPoly p idx') *
          ∏ s : Fin t, (u₁ (idx' s) : Matrix (Fin m) (Fin m) K) (θ s.castSucc) (θ s.succ) =
      ∑ θ ∈ (strictChains m γ β₀ t).erase η,
        ∑ idx' : Fin t → Fin n,
          MvPolynomial.eval
            (fun q : Fin (t + 1) × Fin n ↦
              (u₂ q.2 : Matrix (Fin m) (Fin m) K) (θ q.1) (θ q.1))
            (mipPoly p idx') *
          ∏ s : Fin t, (u₂ (idx' s) : Matrix (Fin m) (Fin m) K) (θ s.castSucc) (θ s.succ) := by
    refine Finset.sum_congr rfl fun θ hθ ↦ Finset.sum_congr rfl fun idx' _ ↦ ?_
    have hθne : θ ≠ η := (Finset.mem_erase.mp hθ).1
    have hθin : θ ∈ strictChains m γ β₀ t := (Finset.mem_erase.mp hθ).2
    congr 1
    · exact congrArg (fun f ↦ MvPolynomial.eval f (mipPoly p idx'))
        (funext fun ⟨a, i⟩ ↦ hdiag i (θ a))
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hlt : θ j.castSucc < θ j.succ := (mem_strictChains_iff.mp hθin).1 Fin.castSucc_lt_succ
      have hle := strictChains_step_rank_le ht hk₀ hkβ le_rfl hθin j
      have hlt_rank : m * ((θ j.succ).val - (θ j.castSucc).val) + (θ j.castSucc).val <
          m * (β₀.val - k₀.val) + k₀.val :=
        lt_of_le_of_ne hle fun heq ↦
          hθne (strictChains_eq_etaStar_of_rank_eq ht hk₀ hkβ hθin j heq)
      exact hupper (idx' j) hlt hlt_rank
  rw [hη_erase]
  ring

end ChainRank

end Papers.arxiv_2206_08827
