module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengyu Liu and Jingzhou Na,
   "A Generalized Hamming Distance of Sequence Patterns", arXiv:2204.01808 (v2),
   https://arxiv.org/abs/2204.01808. Original paper copyright (c) 2022 Pengyu Liu and
   Jingzhou Na, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01808.CrossSections

import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Combinatorics.Pigeonhole

/-!
# Maximal Generalized Hamming Distance of Sequence Patterns

Formalizes the second half of Section 3.3 (lines 404–462) of Pengyu Liu and Jingzhou Na, *"A
Generalized Hamming Distance of Sequence Patterns"*, `arXiv:2204.01808v2`: complete and
semi-complete sequence tuples, vertical concatenation and replication, the lexicographic extremal
sequence tuple $M$ (`\eqref{mm}`) and its prefixes $M_r$, completeness of $M$ and
semi-completeness of $M_r$ (Lemma ), and the exact formula for the maximal
generalized Hamming distance $D_{n,\ell,k} = n - \lceil n / \ell^{k-1} \rceil$ (Theorem
, Formula `\eqref{mdk}`).

## Main declarations

- `Papers.arxiv_2204_01808.IsCompleteSeqTuple`,
  `Papers.arxiv_2204_01808.IsSemiCompleteSeqTuple`,
  `Papers.arxiv_2204_01808.isSemiCompleteSeqTuple_of_isCompleteSeqTuple`,
  `Papers.arxiv_2204_01808.isSemiCompleteSeqTuple_iff_seqPatternTupleDist_eq_sub_one`,
  `Papers.arxiv_2204_01808.isSemiCompleteSeqTuple_iff_no_connected`: completeness and
  semi-completeness of `k`-tuples of sequences and characterizations at distance `n - 1`.
- `Papers.arxiv_2204_01808.seqTupleAppend`,
  `Papers.arxiv_2204_01808.constCrossSectionCount_seqTupleAppend`,
  `Papers.arxiv_2204_01808.seqTupleReplicate`,
  `Papers.arxiv_2204_01808.constCrossSectionCount_seqTupleReplicate`:
  vertical concatenation and block replication of sequence tuples with exact constant cross-section
  counts.
- `Papers.arxiv_2204_01808.lexTail`, `Papers.arxiv_2204_01808.lexFinEquivFun`,
  `Papers.arxiv_2204_01808.lexTail_bijective`, `Papers.arxiv_2204_01808.lexTail_val`,
  `Papers.arxiv_2204_01808.strictMono_lexTail`, `Papers.arxiv_2204_01808.lexMaxSeqTuple`,
  `Papers.arxiv_2204_01808.strictMono_toLex_crossSection_lexMaxSeqTuple`,
  `Papers.arxiv_2204_01808.lexMaxPrefixSeqTuple`: lexicographic enumeration of
  `crossSectionsWithHead`, extremal tuple $M$ (`\eqref{mm}`), and prefix $M_r$.
- `Papers.arxiv_2204_01808.isSemiCompleteSeqTuple_lexMaxPrefixSeqTuple`,
  `Papers.arxiv_2204_01808.isCompleteSeqTuple_lexMaxSeqTuple`: Lemma , showing
  `M_r` is semi-complete and `M` is complete for all `1 ≤ k` and `1 ≤ ℓ`.
- `Papers.arxiv_2204_01808.extremalSeqTuple`,
  `Papers.arxiv_2204_01808.constCrossSectionCount_smul_extremalSeqTuple_le`,
  `Papers.arxiv_2204_01808.seqPatternTupleDist_extremalSeqTuple`,
  `Papers.arxiv_2204_01808.exists_permTuple_smul_ceil_div_le_constCrossSectionCount`,
  `Papers.arxiv_2204_01808.maxSeqPatternTupleDist_eq_sub_ceil_rat`,
  `Papers.arxiv_2204_01808.maxSeqPatternTupleDist_eq_sub_ceil_real`,
  `Papers.arxiv_2204_01808.maxSeqPatternTupleDist_eq_sub_div_ceil_nat`:
  Theorem  / Formula `\eqref{mdk}` via pigeonhole on cyclic links and block
  concatenation of $M$ and $M_r$, proved for all `n : ℕ`, `1 ≤ ℓ`, and `1 ≤ k` (covering `2 ≤ k`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2204.01808v2`):

- Section 3.3, completeness, semi-completeness, and Formula `\eqref{mm}` (lines 404–422):
  `Papers.arxiv_2204_01808.IsCompleteSeqTuple`,
  `Papers.arxiv_2204_01808.IsSemiCompleteSeqTuple`,
  `Papers.arxiv_2204_01808.lexTail`, `Papers.arxiv_2204_01808.lexFinEquivFun`,
  `Papers.arxiv_2204_01808.lexMaxSeqTuple`,
  `Papers.arxiv_2204_01808.lexMaxPrefixSeqTuple`.
- Section 3.3, Lemma  (lines 426–440):
  `Papers.arxiv_2204_01808.isSemiCompleteSeqTuple_lexMaxPrefixSeqTuple`,
  `Papers.arxiv_2204_01808.isCompleteSeqTuple_lexMaxSeqTuple`.
- Section 3.3, Theorem  and Formula `\eqref{mdk}` (lines 443–462):
  `Papers.arxiv_2204_01808.extremalSeqTuple`,
  `Papers.arxiv_2204_01808.constCrossSectionCount_smul_extremalSeqTuple_le`,
  `Papers.arxiv_2204_01808.seqPatternTupleDist_extremalSeqTuple`,
  `Papers.arxiv_2204_01808.exists_permTuple_smul_ceil_div_le_constCrossSectionCount`,
  `Papers.arxiv_2204_01808.maxSeqPatternTupleDist_eq_sub_ceil_rat`,
  `Papers.arxiv_2204_01808.maxSeqPatternTupleDist_eq_sub_ceil_real`,
  `Papers.arxiv_2204_01808.maxSeqPatternTupleDist_eq_sub_div_ceil_nat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_01808

open scoped Finset Papers.arxiv_2204_01808

/-! ### Complete and semi-complete sequence tuples -/

/-- A `k`-tuple of length-`n` level-`ℓ` sequences `Q` is complete if for every permutation tuple
`Φ : Fin k → Equiv.Perm (Fin ℓ)`, `Φ • Q` has exactly one constant cross section. -/
def IsCompleteSeqTuple {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) : Prop :=
  ∀ Φ : Fin k → Equiv.Perm (Fin ℓ), constCrossSectionCount (Φ • Q) = 1

/-- Unfolding characterization of `IsCompleteSeqTuple`. -/
theorem isCompleteSeqTuple_def {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) :
    IsCompleteSeqTuple Q ↔
      ∀ Φ : Fin k → Equiv.Perm (Fin ℓ), constCrossSectionCount (Φ • Q) = 1 :=
  Iff.rfl

/-- Simplification characterization of `IsCompleteSeqTuple`. -/
@[simp, grind =]
theorem isCompleteSeqTuple_iff {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) :
    IsCompleteSeqTuple Q ↔
      ∀ Φ : Fin k → Equiv.Perm (Fin ℓ), constCrossSectionCount (Φ • Q) = 1 :=
  Iff.rfl

/-- Decidability of `IsCompleteSeqTuple`. -/
instance instDecidablePredIsCompleteSeqTuple (k n ℓ : ℕ) :
    DecidablePred (@IsCompleteSeqTuple k n ℓ) :=
  fun Q ↦ decidable_of_iff
    (∀ Φ : Fin k → Equiv.Perm (Fin ℓ), constCrossSectionCount (Φ • Q) = 1)
    (isCompleteSeqTuple_iff Q).symm

/-- A `k`-tuple of length-`n` level-`ℓ` sequences `Q` is semi-complete if for every permutation
tuple `Φ : Fin k → Equiv.Perm (Fin ℓ)`, `Φ • Q` has at most one constant cross section. -/
def IsSemiCompleteSeqTuple {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) : Prop :=
  ∀ Φ : Fin k → Equiv.Perm (Fin ℓ), constCrossSectionCount (Φ • Q) ≤ 1

/-- Unfolding characterization of `IsSemiCompleteSeqTuple`. -/
theorem isSemiCompleteSeqTuple_def {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) :
    IsSemiCompleteSeqTuple Q ↔
      ∀ Φ : Fin k → Equiv.Perm (Fin ℓ), constCrossSectionCount (Φ • Q) ≤ 1 :=
  Iff.rfl

/-- Simplification characterization of `IsSemiCompleteSeqTuple`. -/
@[simp, grind =]
theorem isSemiCompleteSeqTuple_iff {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) :
    IsSemiCompleteSeqTuple Q ↔
      ∀ Φ : Fin k → Equiv.Perm (Fin ℓ), constCrossSectionCount (Φ • Q) ≤ 1 :=
  Iff.rfl

/-- Decidability of `IsSemiCompleteSeqTuple`. -/
instance instDecidablePredIsSemiCompleteSeqTuple (k n ℓ : ℕ) :
    DecidablePred (@IsSemiCompleteSeqTuple k n ℓ) :=
  fun Q ↦ decidable_of_iff
    (∀ Φ : Fin k → Equiv.Perm (Fin ℓ), constCrossSectionCount (Φ • Q) ≤ 1)
    (isSemiCompleteSeqTuple_iff Q).symm

/-- Every complete sequence tuple is semi-complete. -/
theorem isSemiCompleteSeqTuple_of_isCompleteSeqTuple {k n ℓ : ℕ}
    {Q : Fin k → Fin n → Fin ℓ} (hQ : IsCompleteSeqTuple Q) :
    IsSemiCompleteSeqTuple Q :=
  fun Φ ↦ (hQ Φ).le

/-- For `1 ≤ n`, a `k`-tuple of sequences `Q` is semi-complete if and only if the generalized
Hamming distance of the pattern tuple it generates equals `n - 1`. -/
theorem isSemiCompleteSeqTuple_iff_seqPatternTupleDist_eq_sub_one {k n ℓ : ℕ} (hn : 1 ≤ n)
    (Q : Fin k → Fin n → Fin ℓ) :
    IsSemiCompleteSeqTuple Q ↔ seqPatternTupleDist (fun j ↦ toSeqPattern (Q j)) = n - 1 := by
  constructor
  · intro hQ
    obtain ⟨Φ, -, hdist⟩ := exists_permTuple_smul_eq_max_constCrossSectionCount Q
    have hle1 : constCrossSectionCount (Φ • Q) ≤ 1 := hQ Φ
    have hge : n - 1 ≤ seqPatternTupleDist (fun j ↦ toSeqPattern (Q j)) := by
      rw [hdist]
      exact Nat.sub_le_sub_left hle1 n
    exact le_antisymm (seqPatternTupleDist_le_sub_one hn _) hge
  · intro hdist Φ
    have hle_smul : seqPatternTupleDist (fun j ↦ toSeqPattern (Q j)) ≤ seqTupleDist (Φ • Q) :=
      seqPatternTupleDist_le_seqTupleDist_smul Φ Q
    rw [hdist, seqTupleDist_eq_sub] at hle_smul
    have hle_n : constCrossSectionCount (Φ • Q) ≤ n := constCrossSectionCount_le (Φ • Q)
    omega

/-- For `1 ≤ n`, a `k`-tuple of sequences `Q` is semi-complete if and only if `Q` has no pair of
connected cross sections at distinct indices. -/
theorem isSemiCompleteSeqTuple_iff_no_connected {k n ℓ : ℕ} (hn : 1 ≤ n)
    (Q : Fin k → Fin n → Fin ℓ) :
    IsSemiCompleteSeqTuple Q ↔
      ¬ ∃ i₁ i₂ : Fin n,
        i₁ ≠ i₂ ∧ CrossSectionConnected (crossSection Q i₁) (crossSection Q i₂) :=
  (isSemiCompleteSeqTuple_iff_seqPatternTupleDist_eq_sub_one hn Q).trans
    (seqPatternTupleDist_eq_sub_one_iff_no_connected hn Q)

/-! ### Vertical concatenation and block replication -/

/-- Vertical concatenation of two `k`-tuples of length-`n₁` and length-`n₂` level-`ℓ` sequences.
-/
def seqTupleAppend {k n₁ n₂ ℓ : ℕ} (Q₁ : Fin k → Fin n₁ → Fin ℓ)
    (Q₂ : Fin k → Fin n₂ → Fin ℓ) : Fin k → Fin (n₁ + n₂) → Fin ℓ :=
  fun j ↦ Fin.append (Q₁ j) (Q₂ j)

/-- Unfolding characterization of `seqTupleAppend`. -/
theorem seqTupleAppend_def {k n₁ n₂ ℓ : ℕ} (Q₁ : Fin k → Fin n₁ → Fin ℓ)
    (Q₂ : Fin k → Fin n₂ → Fin ℓ) :
    seqTupleAppend Q₁ Q₂ = fun j ↦ Fin.append (Q₁ j) (Q₂ j) :=
  rfl

/-- Cross sections of a vertical concatenation `seqTupleAppend Q₁ Q₂`. -/
@[simp, grind =]
theorem crossSection_seqTupleAppend {k n₁ n₂ ℓ : ℕ} (Q₁ : Fin k → Fin n₁ → Fin ℓ)
    (Q₂ : Fin k → Fin n₂ → Fin ℓ) (i : Fin (n₁ + n₂)) :
    crossSection (seqTupleAppend Q₁ Q₂) i =
      Fin.addCases (m := n₁) (n := n₂) (crossSection Q₁) (crossSection Q₂) i := by
  induction i using Fin.addCases with
  | left i₁ =>
    ext j
    simp [seqTupleAppend_def]
  | right i₂ =>
    ext j
    simp [seqTupleAppend_def]

/-- Left-block cross section of `seqTupleAppend Q₁ Q₂`. -/
theorem crossSection_seqTupleAppend_castAdd {k n₁ n₂ ℓ : ℕ} (Q₁ : Fin k → Fin n₁ → Fin ℓ)
    (Q₂ : Fin k → Fin n₂ → Fin ℓ) (i : Fin n₁) :
    crossSection (seqTupleAppend Q₁ Q₂) (Fin.castAdd n₂ i) = crossSection Q₁ i := by
  simp

/-- Right-block cross section of `seqTupleAppend Q₁ Q₂`. -/
theorem crossSection_seqTupleAppend_natAdd {k n₁ n₂ ℓ : ℕ} (Q₁ : Fin k → Fin n₁ → Fin ℓ)
    (Q₂ : Fin k → Fin n₂ → Fin ℓ) (i : Fin n₂) :
    crossSection (seqTupleAppend Q₁ Q₂) (Fin.natAdd n₁ i) = crossSection Q₂ i := by
  simp

/-- Symbol relabeling distributes over vertical concatenation. -/
@[simp]
theorem smul_seqTupleAppend {k n₁ n₂ ℓ : ℕ} (Φ : Fin k → Equiv.Perm (Fin ℓ))
    (Q₁ : Fin k → Fin n₁ → Fin ℓ) (Q₂ : Fin k → Fin n₂ → Fin ℓ) :
    Φ • seqTupleAppend Q₁ Q₂ = seqTupleAppend (Φ • Q₁) (Φ • Q₂) := by
  ext j i
  induction i using Fin.addCases <;> simp [seqTupleAppend_def, Equiv.Perm.smul_def]

/-- Vertical concatenation adds constant cross-section counts. -/
theorem constCrossSectionCount_seqTupleAppend {k n₁ n₂ ℓ : ℕ} (Q₁ : Fin k → Fin n₁ → Fin ℓ)
    (Q₂ : Fin k → Fin n₂ → Fin ℓ) :
    constCrossSectionCount (seqTupleAppend Q₁ Q₂) =
      constCrossSectionCount Q₁ + constCrossSectionCount Q₂ := by
  rw [constCrossSectionCount_def, constCrossSectionCount_def, constCrossSectionCount_def]
  simp_rw [Finset.card_filter]
  rw [Fin.sum_univ_add]
  simp

/-- Vertical concatenation of `m` copies of a `k`-tuple of sequences `Q`. -/
def seqTupleReplicate (m : ℕ) {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) :
    Fin k → Fin (m * n) → Fin ℓ :=
  fun j i ↦ Q j (finProdFinEquiv.symm i).2

/-- Unfolding characterization of `seqTupleReplicate`. -/
theorem seqTupleReplicate_def (m : ℕ) {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ) :
    seqTupleReplicate m Q = fun j i ↦ Q j (finProdFinEquiv.symm i).2 :=
  rfl

/-- Cross sections of a replicated sequence tuple `seqTupleReplicate m Q`. -/
@[simp, grind =]
theorem crossSection_seqTupleReplicate (m : ℕ) {k n ℓ : ℕ} (Q : Fin k → Fin n → Fin ℓ)
    (i : Fin (m * n)) :
    crossSection (seqTupleReplicate m Q) i = crossSection Q (finProdFinEquiv.symm i).2 :=
  rfl

/-- Symbol relabeling commutes with block replication. -/
@[simp]
theorem smul_seqTupleReplicate (m : ℕ) {k n ℓ : ℕ} (Φ : Fin k → Equiv.Perm (Fin ℓ))
    (Q : Fin k → Fin n → Fin ℓ) :
    Φ • seqTupleReplicate m Q = seqTupleReplicate m (Φ • Q) :=
  rfl

/-- Replicating a sequence tuple `m` times multiplies its constant cross-section count by `m`. -/
theorem constCrossSectionCount_seqTupleReplicate (m : ℕ) {k n ℓ : ℕ}
    (Q : Fin k → Fin n → Fin ℓ) :
    constCrossSectionCount (seqTupleReplicate m Q) = m * constCrossSectionCount Q := by
  rw [constCrossSectionCount_def, constCrossSectionCount_def]
  have hbij :
      #{i : Fin (m * n) | IsConstSeq (crossSection (seqTupleReplicate m Q) i)} =
        #((Finset.univ : Finset (Fin m)) ×ˢ
          Finset.univ.filter (fun i' : Fin n ↦ IsConstSeq (crossSection Q i'))) := by
    refine Finset.card_bij (fun i _ ↦ finProdFinEquiv.symm i) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and]
      simpa [crossSection_seqTupleReplicate] using hi.2
    · intro i₁ _ i₂ _ h
      exact finProdFinEquiv.symm.injective h
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hab
      refine ⟨finProdFinEquiv (a, b), ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [crossSection_seqTupleReplicate] using hab
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin]

private lemma smul_comp_cast {k n₁ n₂ ℓ : ℕ} (h : n₁ = n₂) (Φ : Fin k → Equiv.Perm (Fin ℓ))
    (Q : Fin k → Fin n₁ → Fin ℓ) :
    (Φ • fun j ↦ Q j ∘ Fin.cast h.symm) = fun j ↦ (Φ • Q) j ∘ Fin.cast h.symm :=
  rfl

private lemma constCrossSectionCount_comp_cast {k n₁ n₂ ℓ : ℕ} (h : n₁ = n₂)
    (Q : Fin k → Fin n₁ → Fin ℓ) :
    constCrossSectionCount (fun j ↦ Q j ∘ Fin.cast h.symm) = constCrossSectionCount Q := by
  subst h
  rfl

/-! ### Lexicographic extremal tuple `M` and prefix `M_r` -/

/-- The `i`-th tuple of `Fin m → Fin ℓ` in lexicographic order (most significant digit at `0`),
defined by base-`ℓ` digits. -/
def lexTail (ℓ m : ℕ) (hℓ : 1 ≤ ℓ) (i : Fin (ℓ ^ m)) (p : Fin m) : Fin ℓ :=
  ⟨(i.1 / ℓ ^ (m - 1 - p.1)) % ℓ, Nat.mod_lt _ hℓ⟩

/-- Unfolding characterization of `lexTail`. -/
theorem lexTail_def (ℓ m : ℕ) (hℓ : 1 ≤ ℓ) (i : Fin (ℓ ^ m)) (p : Fin m) :
    lexTail ℓ m hℓ i p = ⟨(i.1 / ℓ ^ (m - 1 - p.1)) % ℓ, Nat.mod_lt _ hℓ⟩ :=
  rfl

/-- Coordinate value of `lexTail ℓ m hℓ i p`. -/
theorem lexTail_val (ℓ m : ℕ) (hℓ : 1 ≤ ℓ) (i : Fin (ℓ ^ m)) (p : Fin m) :
    (lexTail ℓ m hℓ i p).1 = (i.1 / ℓ ^ (m - 1 - p.1)) % ℓ :=
  rfl

private lemma mod_mul_div_mod_eq_div_mod {x A B ℓ : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hdvd : ℓ ∣ A) :
    ((x % (A * B)) / B) % ℓ = (x / B) % ℓ := by
  have hx : x % (A * B) = B * ((x / B) % A) + x % B := by
    have h1 : x = (A * B) * ((x / B) / A) + (B * ((x / B) % A) + x % B) := by
      have hBdiv := Nat.div_add_mod x B
      have hAdiv := Nat.div_add_mod (x / B) A
      calc
        x = B * (A * ((x / B) / A) + (x / B) % A) + x % B := by rw [hAdiv, hBdiv]
        _ = (A * B) * ((x / B) / A) + (B * ((x / B) % A) + x % B) := by ring
    have hlt : B * ((x / B) % A) + x % B < A * B := by
      have hmodA : (x / B) % A < A := Nat.mod_lt _ hA
      have hmodB : x % B < B := Nat.mod_lt _ hB
      nlinarith
    conv_lhs => rw [h1, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hdiv : (x % (A * B)) / B = (x / B) % A := by
    rw [hx, Nat.mul_add_div hB, Nat.div_eq_of_lt (Nat.mod_lt _ hB), add_zero]
  rw [hdiv, Nat.mod_mod_of_dvd _ hdvd]

private lemma lexTail_succ_zero (ℓ m : ℕ) (hℓ : 1 ≤ ℓ) (i : Fin (ℓ ^ (m + 1))) :
    (lexTail ℓ (m + 1) hℓ i 0).1 = i.1 / ℓ ^ m := by
  have hlt : i.1 / ℓ ^ m < ℓ := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hℓ)]
    simpa [Nat.pow_succ'] using i.2
  rw [lexTail_val]
  simp [Nat.mod_eq_of_lt hlt]

private lemma lexTail_succ_succ (ℓ m : ℕ) (hℓ : 1 ≤ ℓ) (i : Fin (ℓ ^ (m + 1))) (q : Fin m) :
    lexTail ℓ (m + 1) hℓ i q.succ =
      lexTail ℓ m hℓ ⟨i.1 % ℓ ^ m, Nat.mod_lt _ (Nat.pow_pos hℓ)⟩ q := by
  rw [Fin.ext_iff, lexTail_val, lexTail_val]
  have hsub : m + 1 - 1 - (q.1 + 1) = m - 1 - q.1 := by omega
  rw [Fin.val_succ, hsub]
  set e := m - 1 - q.1
  have hem : e < m := by omega
  have hpow : ℓ ^ m = ℓ ^ (m - e) * ℓ ^ e := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hem.le]
  have hdvd : ℓ ∣ ℓ ^ (m - e) := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m - e by omega)
    rw [ht, Nat.pow_succ]
    exact dvd_mul_left _ _
  change (i.1 / ℓ ^ e) % ℓ = ((i.1 % ℓ ^ m) / ℓ ^ e) % ℓ
  rw [hpow]
  exact (mod_mul_div_mod_eq_div_mod (Nat.pow_pos hℓ) (Nat.pow_pos hℓ) hdvd).symm

/-- Base-`ℓ` inverse map sending a tuple `f : Fin m → Fin ℓ` to its lexicographic index in
`Fin (ℓ ^ m)`. -/
def lexTailInv (ℓ m : ℕ) (hℓ : 1 ≤ ℓ) (f : Fin m → Fin ℓ) : Fin (ℓ ^ m) :=
  match m with
  | 0 => ⟨0, by simp⟩
  | m + 1 =>
    ⟨(lexTailInv ℓ m hℓ (Fin.tail f)).1 + ℓ ^ m * (f 0).1, by
      have hj := (lexTailInv ℓ m hℓ (Fin.tail f)).2
      have hf0 := (f 0).2
      rw [Nat.pow_succ']
      nlinarith⟩

/-- Applying `lexTailInv` to `lexTail` recovers the original index. -/
@[simp]
theorem lexTailInv_left (ℓ m : ℕ) (hℓ : 1 ≤ ℓ) (i : Fin (ℓ ^ m)) :
    lexTailInv ℓ m hℓ (lexTail ℓ m hℓ i) = i := by
  induction m with
  | zero =>
    apply Fin.ext
    have hi : i.1 < 1 := by simpa only [Nat.pow_zero] using i.2
    change 0 = i.1
    omega
  | succ m ih =>
    apply Fin.ext
    have htail : Fin.tail (lexTail ℓ (m + 1) hℓ i) =
        lexTail ℓ m hℓ ⟨i.1 % ℓ ^ m, Nat.mod_lt _ (Nat.pow_pos hℓ)⟩ :=
      funext fun q ↦ lexTail_succ_succ ℓ m hℓ i q
    have hinv :
        lexTailInv ℓ m hℓ (Fin.tail (lexTail ℓ (m + 1) hℓ i)) =
          ⟨i.1 % ℓ ^ m, Nat.mod_lt _ (Nat.pow_pos hℓ)⟩ := by
      rw [htail]
      exact ih _
    change (lexTailInv ℓ m hℓ (Fin.tail (lexTail ℓ (m + 1) hℓ i))).1 +
        ℓ ^ m * (lexTail ℓ (m + 1) hℓ i 0).1 = i.1
    rw [hinv, lexTail_succ_zero]
    exact Nat.mod_add_div i.1 (ℓ ^ m)

/-- Applying `lexTail` to `lexTailInv` recovers the original tuple. -/
@[simp]
theorem lexTailInv_right (ℓ m : ℕ) (hℓ : 1 ≤ ℓ) (f : Fin m → Fin ℓ) :
    lexTail ℓ m hℓ (lexTailInv ℓ m hℓ f) = f := by
  induction m with
  | zero =>
    funext p
    exact Fin.elim0 p
  | succ m ih =>
    funext p
    set j := lexTailInv ℓ m hℓ (Fin.tail f)
    have hj_lt : j.1 < ℓ ^ m := j.2
    refine Fin.cases ?_ (fun q ↦ ?_) p
    · rw [Fin.ext_iff, lexTail_succ_zero]
      change (j.1 + ℓ ^ m * (f 0).1) / ℓ ^ m = (f 0).1
      rw [Nat.add_mul_div_left _ _ (Nat.pow_pos hℓ), Nat.div_eq_of_lt hj_lt, zero_add]
    · rw [lexTail_succ_succ]
      have hmod : (⟨(j.1 + ℓ ^ m * (f 0).1) % ℓ ^ m,
          Nat.mod_lt _ (Nat.pow_pos hℓ)⟩ : Fin (ℓ ^ m)) = j := by
        apply Fin.ext
        change (j.1 + ℓ ^ m * (f 0).1) % ℓ ^ m = j.1
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj_lt]
      change lexTail ℓ m hℓ
        ⟨(j.1 + ℓ ^ m * (f 0).1) % ℓ ^ m, Nat.mod_lt _ (Nat.pow_pos hℓ)⟩ q = f q.succ
      rw [hmod]
      exact congrFun (ih (Fin.tail f)) q

/-- Explicit equivalence between `Fin (ℓ ^ m)` and `Fin m → Fin ℓ` whose forward map is
`lexTail ℓ m hℓ`. -/
def lexFinEquivFun (ℓ m : ℕ) (hℓ : 1 ≤ ℓ) : Fin (ℓ ^ m) ≃ (Fin m → Fin ℓ) where
  toFun := lexTail ℓ m hℓ
  invFun := lexTailInv ℓ m hℓ
  left_inv := lexTailInv_left ℓ m hℓ
  right_inv := lexTailInv_right ℓ m hℓ

/-- Forward evaluation of `lexFinEquivFun`. -/
@[simp]
theorem lexFinEquivFun_apply (ℓ m : ℕ) (hℓ : 1 ≤ ℓ) (i : Fin (ℓ ^ m)) :
    lexFinEquivFun ℓ m hℓ i = lexTail ℓ m hℓ i :=
  rfl

/-- Inverse evaluation of `lexFinEquivFun`. -/
@[simp]
theorem lexFinEquivFun_symm_apply (ℓ m : ℕ) (hℓ : 1 ≤ ℓ) (f : Fin m → Fin ℓ) :
    (lexFinEquivFun ℓ m hℓ).symm f = lexTailInv ℓ m hℓ f :=
  rfl

/-- `lexTail ℓ m hℓ` is a bijection onto `Fin m → Fin ℓ`. -/
theorem lexTail_bijective (ℓ m : ℕ) (hℓ : 1 ≤ ℓ) : Function.Bijective (lexTail ℓ m hℓ) :=
  (lexFinEquivFun ℓ m hℓ).bijective

/-- `lexTail ℓ m hℓ` is injective. -/
theorem lexTail_injective (ℓ m : ℕ) (hℓ : 1 ≤ ℓ) : Function.Injective (lexTail ℓ m hℓ) :=
  (lexFinEquivFun ℓ m hℓ).injective

/-- `lexTail ℓ m hℓ` is surjective. -/
theorem lexTail_surjective (ℓ m : ℕ) (hℓ : 1 ≤ ℓ) : Function.Surjective (lexTail ℓ m hℓ) :=
  (lexFinEquivFun ℓ m hℓ).surjective

/-- `lexTail ℓ m hℓ` maps `Fin (ℓ ^ m)` strictly monotonically onto `Lex (Fin m → Fin ℓ)`. -/
theorem strictMono_lexTail (ℓ m : ℕ) (hℓ : 1 ≤ ℓ) :
    StrictMono fun i : Fin (ℓ ^ m) ↦ toLex (lexTail ℓ m hℓ i) := by
  induction m with
  | zero =>
    intro i₁ i₂ hlt
    have h1 : i₁.1 < 1 := by simpa only [Nat.pow_zero] using i₁.2
    have h2 : i₂.1 < 1 := by simpa only [Nat.pow_zero] using i₂.2
    omega
  | succ m ih =>
    intro i₁ i₂ hlt
    have hform : ∀ i : Fin (ℓ ^ (m + 1)),
        lexTail ℓ (m + 1) hℓ i =
          Fin.cons ⟨i.1 / ℓ ^ m, by
              rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hℓ)]
              simpa [Nat.pow_succ'] using i.2⟩
            (lexTail ℓ m hℓ ⟨i.1 % ℓ ^ m, Nat.mod_lt _ (Nat.pow_pos hℓ)⟩) := by
      intro i
      funext p
      refine Fin.cases ?_ (fun q ↦ ?_) p
      · exact Fin.ext (lexTail_succ_zero ℓ m hℓ i)
      · exact lexTail_succ_succ ℓ m hℓ i q
    change Pi.Lex (· < ·) (· < ·) (lexTail ℓ (m + 1) hℓ i₁) (lexTail ℓ (m + 1) hℓ i₂)
    rw [hform i₁, hform i₂, Fin.pi_lex_lt_cons_cons]
    have hdiv_le : i₁.1 / ℓ ^ m ≤ i₂.1 / ℓ ^ m := Nat.div_le_div_right hlt.le
    rcases lt_or_eq_of_le hdiv_le with hdiv_lt | hdiv_eq
    · exact Or.inl hdiv_lt
    · right
      refine ⟨Fin.ext hdiv_eq, ?_⟩
      have hmod_lt : (⟨i₁.1 % ℓ ^ m, Nat.mod_lt _ (Nat.pow_pos hℓ)⟩ : Fin (ℓ ^ m)) <
          ⟨i₂.1 % ℓ ^ m, Nat.mod_lt _ (Nat.pow_pos hℓ)⟩ := by
        have h1 := Nat.div_add_mod i₁.1 (ℓ ^ m)
        have h2 := Nat.div_add_mod i₂.1 (ℓ ^ m)
        rw [hdiv_eq] at h1
        change i₁.1 % ℓ ^ m < i₂.1 % ℓ ^ m
        omega
      exact ih hmod_lt

/-- The extremal complete `k`-tuple of sequences `M` (`\eqref{mm}`) of length `ℓ ^ (k - 1)` and
level `ℓ`, whose cross sections enumerate `crossSectionsWithHead hk ⟨0, hℓ⟩` in lexicographic
order. -/
def lexMaxSeqTuple {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    Fin k → Fin (ℓ ^ (k - 1)) → Fin ℓ :=
  fun j i ↦
    if hj : j.1 = 0 then ⟨0, hℓ⟩
    else lexTail ℓ (k - 1) hℓ i ⟨j.1 - 1, by omega⟩

/-- Unfolding characterization of `lexMaxSeqTuple`. -/
theorem lexMaxSeqTuple_def {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    lexMaxSeqTuple hk hℓ = fun j i ↦
      if hj : j.1 = 0 then ⟨0, hℓ⟩
      else lexTail ℓ (k - 1) hℓ i ⟨j.1 - 1, by omega⟩ :=
  rfl

/-- The first sequence of `lexMaxSeqTuple hk hℓ` is identically `⟨0, hℓ⟩`. -/
@[simp]
theorem lexMaxSeqTuple_apply_zero {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (i : Fin (ℓ ^ (k - 1))) :
    lexMaxSeqTuple hk hℓ ⟨0, hk⟩ i = ⟨0, hℓ⟩ := by
  simp [lexMaxSeqTuple_def]

/-- Higher coordinates of `lexMaxSeqTuple hk hℓ` recover `lexTail`. -/
@[simp]
theorem lexMaxSeqTuple_apply_succ {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (p : Fin (k - 1))
    (i : Fin (ℓ ^ (k - 1))) :
    lexMaxSeqTuple hk hℓ ⟨p.1 + 1, by omega⟩ i = lexTail ℓ (k - 1) hℓ i p := by
  simp [lexMaxSeqTuple_def]

/-- Every cross section of `lexMaxSeqTuple hk hℓ` belongs to `crossSectionsWithHead hk ⟨0, hℓ⟩`.
-/
theorem crossSection_lexMaxSeqTuple_mem_crossSectionsWithHead {k ℓ : ℕ} (hk : 1 ≤ k)
    (hℓ : 1 ≤ ℓ) (i : Fin (ℓ ^ (k - 1))) :
    crossSection (lexMaxSeqTuple hk hℓ) i ∈ crossSectionsWithHead hk ⟨0, hℓ⟩ := by
  rw [mem_crossSectionsWithHead, crossSection_apply, lexMaxSeqTuple_apply_zero]

/-- Distinct indices in `lexMaxSeqTuple hk hℓ` produce distinct cross sections. -/
theorem crossSection_lexMaxSeqTuple_injective {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    Function.Injective (crossSection (lexMaxSeqTuple hk hℓ)) := by
  intro i₁ i₂ heq
  apply lexTail_injective ℓ (k - 1) hℓ
  funext p
  have h := congrFun heq ⟨p.1 + 1, by omega⟩
  simpa [crossSection_apply] using h

/-- Every cross section in `crossSectionsWithHead hk ⟨0, hℓ⟩` appears uniquely as a cross section
of `lexMaxSeqTuple hk hℓ`. -/
theorem existsUnique_crossSection_lexMaxSeqTuple_eq {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {c : CrossSection k ℓ} (hc : c ∈ crossSectionsWithHead hk ⟨0, hℓ⟩) :
    ∃! i : Fin (ℓ ^ (k - 1)), crossSection (lexMaxSeqTuple hk hℓ) i = c := by
  let f : Fin (k - 1) → Fin ℓ := fun p ↦ c ⟨p.1 + 1, by omega⟩
  obtain ⟨i, hi⟩ := lexTail_surjective ℓ (k - 1) hℓ f
  have hcs : crossSection (lexMaxSeqTuple hk hℓ) i = c := by
    funext j
    by_cases hj : j.1 = 0
    · have hj0 : j = ⟨0, hk⟩ := Fin.ext hj
      rw [hj0, crossSection_apply, lexMaxSeqTuple_apply_zero,
        (mem_crossSectionsWithHead hk ⟨0, hℓ⟩ c).1 hc]
    · let p : Fin (k - 1) := ⟨j.1 - 1, by omega⟩
      have hj1 : j = ⟨p.1 + 1, by omega⟩ := Fin.ext (by simp [p]; omega)
      rw [hj1, crossSection_apply, lexMaxSeqTuple_apply_succ]
      simpa [f, p] using congrFun hi p
  refine ⟨i, hcs, fun i' hi' ↦ ?_⟩
  exact crossSection_lexMaxSeqTuple_injective hk hℓ (hi'.trans hcs.symm)

/-- The cross sections of `lexMaxSeqTuple hk hℓ` are strictly increasing in lexicographic order.
-/
theorem strictMono_toLex_crossSection_lexMaxSeqTuple {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    StrictMono fun i : Fin (ℓ ^ (k - 1)) ↦ toLex (crossSection (lexMaxSeqTuple hk hℓ) i) := by
  intro i₁ i₂ hlt
  obtain ⟨p, hp_eq, hp_lt⟩ := strictMono_lexTail ℓ (k - 1) hℓ hlt
  change Pi.Lex (· < ·) (· < ·)
    (crossSection (lexMaxSeqTuple hk hℓ) i₁) (crossSection (lexMaxSeqTuple hk hℓ) i₂)
  refine ⟨⟨p.1 + 1, by omega⟩, fun t ht ↦ ?_, ?_⟩
  · by_cases ht0 : t.1 = 0
    · have ht' : t = ⟨0, hk⟩ := Fin.ext ht0
      rw [ht', crossSection_apply, crossSection_apply,
        lexMaxSeqTuple_apply_zero, lexMaxSeqTuple_apply_zero]
    · let q : Fin (k - 1) := ⟨t.1 - 1, by omega⟩
      have ht' : t = ⟨q.1 + 1, by omega⟩ := Fin.ext (by simp [q]; omega)
      have hqt : q < p := by
        change q.1 < p.1
        have htlt : t.1 < p.1 + 1 := ht
        simp only [q]
        omega
      rw [ht', crossSection_apply, crossSection_apply,
        lexMaxSeqTuple_apply_succ, lexMaxSeqTuple_apply_succ]
      exact hp_eq q hqt
  · simpa [crossSection_apply] using hp_lt

/-- Elementary coordinatewise strict lexicographic ordering of the cross sections of
`lexMaxSeqTuple hk hℓ`. -/
theorem lex_crossSection_lexMaxSeqTuple_of_lt {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {i₁ i₂ : Fin (ℓ ^ (k - 1))} (hlt : i₁ < i₂) :
    ∃ j : Fin k,
      (∀ t : Fin k, t < j →
        crossSection (lexMaxSeqTuple hk hℓ) i₁ t = crossSection (lexMaxSeqTuple hk hℓ) i₂ t) ∧
      crossSection (lexMaxSeqTuple hk hℓ) i₁ j < crossSection (lexMaxSeqTuple hk hℓ) i₂ j :=
  strictMono_toLex_crossSection_lexMaxSeqTuple hk hℓ hlt

/-- The prefix `M_r` of the extremal sequence tuple `M`, consisting of the first `r` cross
sections of `lexMaxSeqTuple hk hℓ` (for `r ≤ ℓ ^ (k - 1)`). -/
def lexMaxPrefixSeqTuple {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (r : ℕ)
    (hr : r ≤ ℓ ^ (k - 1)) : Fin k → Fin r → Fin ℓ :=
  fun j i ↦ lexMaxSeqTuple hk hℓ j (Fin.castLE hr i)

/-- Unfolding characterization of `lexMaxPrefixSeqTuple`. -/
theorem lexMaxPrefixSeqTuple_def {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (r : ℕ)
    (hr : r ≤ ℓ ^ (k - 1)) :
    lexMaxPrefixSeqTuple hk hℓ r hr =
      fun j i ↦ lexMaxSeqTuple hk hℓ j (Fin.castLE hr i) :=
  rfl

/-- Cross sections of `lexMaxPrefixSeqTuple` restrict those of `lexMaxSeqTuple`. -/
@[simp, grind =]
theorem crossSection_lexMaxPrefixSeqTuple {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (r : ℕ)
    (hr : r ≤ ℓ ^ (k - 1)) (i : Fin r) :
    crossSection (lexMaxPrefixSeqTuple hk hℓ r hr) i =
      crossSection (lexMaxSeqTuple hk hℓ) (Fin.castLE hr i) :=
  rfl

/-- Every cross section of `lexMaxPrefixSeqTuple hk hℓ r hr` belongs to
`crossSectionsWithHead hk ⟨0, hℓ⟩`. -/
theorem crossSection_lexMaxPrefixSeqTuple_mem_crossSectionsWithHead {k ℓ : ℕ} (hk : 1 ≤ k)
    (hℓ : 1 ≤ ℓ) (r : ℕ) (hr : r ≤ ℓ ^ (k - 1)) (i : Fin r) :
    crossSection (lexMaxPrefixSeqTuple hk hℓ r hr) i ∈ crossSectionsWithHead hk ⟨0, hℓ⟩ :=
  crossSection_lexMaxSeqTuple_mem_crossSectionsWithHead hk hℓ (Fin.castLE hr i)

/-- Distinct indices in `lexMaxPrefixSeqTuple hk hℓ r hr` produce distinct cross sections. -/
theorem crossSection_lexMaxPrefixSeqTuple_injective {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (r : ℕ) (hr : r ≤ ℓ ^ (k - 1)) :
    Function.Injective (crossSection (lexMaxPrefixSeqTuple hk hℓ r hr)) :=
  fun _ _ heq ↦
    Fin.castLE_injective hr (crossSection_lexMaxSeqTuple_injective hk hℓ heq)

/-! ### Completeness of `M` and semi-completeness of `M_r` (Lemma ) -/

/-- Lemma  (prefix part): for `1 ≤ k`, `1 ≤ ℓ`, and `r ≤ ℓ ^ (k - 1)`,
`lexMaxPrefixSeqTuple hk hℓ r hr` is semi-complete. -/
theorem isSemiCompleteSeqTuple_lexMaxPrefixSeqTuple {k ℓ r : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (hr : r ≤ ℓ ^ (k - 1)) :
    IsSemiCompleteSeqTuple (lexMaxPrefixSeqTuple hk hℓ r hr) := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · intro Φ
    rw [constCrossSectionCount_def]
    simp
  · rw [isSemiCompleteSeqTuple_iff_no_connected hrpos]
    rintro ⟨i₁, i₂, hne, hconn⟩
    rcases (crossSectionConnected_iff _ _).1 hconn with heq | hinc
    · exact hne (crossSection_lexMaxPrefixSeqTuple_injective hk hℓ r hr heq)
    · have h0 := hinc ⟨0, hk⟩
      have hc₁ := (mem_crossSectionsWithHead hk ⟨0, hℓ⟩ _).1
        (crossSection_lexMaxPrefixSeqTuple_mem_crossSectionsWithHead hk hℓ r hr i₁)
      have hc₂ := (mem_crossSectionsWithHead hk ⟨0, hℓ⟩ _).1
        (crossSection_lexMaxPrefixSeqTuple_mem_crossSectionsWithHead hk hℓ r hr i₂)
      exact h0 (hc₁.trans hc₂.symm)

/-- Lemma : for `1 ≤ k` and `1 ≤ ℓ`, `lexMaxSeqTuple hk hℓ` is complete. -/
theorem isCompleteSeqTuple_lexMaxSeqTuple {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    IsCompleteSeqTuple (lexMaxSeqTuple hk hℓ) := by
  have hsemi : IsSemiCompleteSeqTuple (lexMaxSeqTuple hk hℓ) := by
    have hpos : 1 ≤ ℓ ^ (k - 1) := Nat.one_le_pow _ _ hℓ
    rw [isSemiCompleteSeqTuple_iff_no_connected hpos]
    rintro ⟨i₁, i₂, hne, hconn⟩
    rcases (crossSectionConnected_iff _ _).1 hconn with heq | hinc
    · exact hne (crossSection_lexMaxSeqTuple_injective hk hℓ heq)
    · have h0 := hinc ⟨0, hk⟩
      have hc₁ := (mem_crossSectionsWithHead hk ⟨0, hℓ⟩ _).1
        (crossSection_lexMaxSeqTuple_mem_crossSectionsWithHead hk hℓ i₁)
      have hc₂ := (mem_crossSectionsWithHead hk ⟨0, hℓ⟩ _).1
        (crossSection_lexMaxSeqTuple_mem_crossSectionsWithHead hk hℓ i₂)
      exact h0 (hc₁.trans hc₂.symm)
  intro Φ
  apply le_antisymm (hsemi Φ)
  let a : Fin ℓ := Φ ⟨0, hk⟩ ⟨0, hℓ⟩
  let c : CrossSection k ℓ := fun j ↦
    if hj : j.1 = 0 then ⟨0, hℓ⟩ else (Φ j)⁻¹ a
  have hc_mem : c ∈ crossSectionsWithHead hk ⟨0, hℓ⟩ := by
    rw [mem_crossSectionsWithHead]
    simp [c]
  obtain ⟨i, hi, -⟩ := existsUnique_crossSection_lexMaxSeqTuple_eq hk hℓ hc_mem
  have hconst : IsConstSeq (crossSection (Φ • lexMaxSeqTuple hk hℓ) i) := by
    rw [isConstSeq_iff]
    intro j₁ j₂
    have hval : ∀ j : Fin k, crossSection (Φ • lexMaxSeqTuple hk hℓ) i j = a := by
      intro j
      rw [crossSection_smul]
      change Φ j (crossSection (lexMaxSeqTuple hk hℓ) i j) = a
      rw [hi]
      by_cases hj : j.1 = 0
      · have hj0 : j = ⟨0, hk⟩ := Fin.ext hj
        subst hj0
        simp [c, a]
      · simp [c, hj]
    exact (hval j₁).trans (hval j₂).symm
  rw [constCrossSectionCount_def]
  exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hconst⟩⟩

/-! ### Extremal construction `M_n`, pigeonhole bound, and Theorem  -/

/-- The extremal `k`-tuple of length-`n` level-`ℓ` sequences `M_n`, constructed by vertically
concatenating `n / ℓ ^ (k - 1)` copies of `lexMaxSeqTuple hk hℓ` and one prefix
`lexMaxPrefixSeqTuple` of length `n % ℓ ^ (k - 1)`. -/
def extremalSeqTuple (n ℓ k : ℕ) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    Fin k → Fin n → Fin ℓ :=
  let d := ℓ ^ (k - 1)
  let m := n / d
  let r := n % d
  let hd : 0 < d := Nat.pow_pos hℓ
  let hr : r ≤ d := (Nat.mod_lt n hd).le
  let Q₀ := seqTupleAppend (seqTupleReplicate m (lexMaxSeqTuple hk hℓ))
    (lexMaxPrefixSeqTuple hk hℓ r hr)
  fun j ↦ Q₀ j ∘ Fin.cast (Nat.div_add_mod' n d).symm

/-- Unfolding characterization of `extremalSeqTuple`. -/
theorem extremalSeqTuple_def (n ℓ k : ℕ) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    extremalSeqTuple n ℓ k hk hℓ =
      let d := ℓ ^ (k - 1)
      let m := n / d
      let r := n % d
      let hd : 0 < d := Nat.pow_pos hℓ
      let hr : r ≤ d := (Nat.mod_lt n hd).le
      let Q₀ := seqTupleAppend (seqTupleReplicate m (lexMaxSeqTuple hk hℓ))
        (lexMaxPrefixSeqTuple hk hℓ r hr)
      fun j ↦ Q₀ j ∘ Fin.cast (Nat.div_add_mod' n d).symm :=
  rfl

/-- For every permutation tuple `Φ`, `Φ • extremalSeqTuple n ℓ k hk hℓ` has at most
`Nat.ceil ((n : ℚ) / (ℓ ^ (k - 1) : ℚ))` constant cross sections. -/
theorem constCrossSectionCount_smul_extremalSeqTuple_le (n ℓ k : ℕ) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    (Φ : Fin k → Equiv.Perm (Fin ℓ)) :
    constCrossSectionCount (Φ • extremalSeqTuple n ℓ k hk hℓ) ≤
      Nat.ceil ((n : ℚ) / (ℓ ^ (k - 1) : ℚ)) := by
  let d := ℓ ^ (k - 1)
  let m := n / d
  let r := n % d
  have hd : 0 < d := Nat.pow_pos hℓ
  have hr : r ≤ d := (Nat.mod_lt n hd).le
  have hcount :
      constCrossSectionCount (Φ • extremalSeqTuple n ℓ k hk hℓ) =
        m + constCrossSectionCount (Φ • lexMaxPrefixSeqTuple hk hℓ r hr) := by
    rw [extremalSeqTuple_def]
    dsimp only
    rw [smul_comp_cast (Nat.div_add_mod' n (ℓ ^ (k - 1))),
      constCrossSectionCount_comp_cast (Nat.div_add_mod' n (ℓ ^ (k - 1))),
      smul_seqTupleAppend, constCrossSectionCount_seqTupleAppend, smul_seqTupleReplicate,
      constCrossSectionCount_seqTupleReplicate,
      isCompleteSeqTuple_lexMaxSeqTuple hk hℓ Φ, mul_one]
  rw [hcount]
  have hdQ : (0 : ℚ) < (ℓ ^ (k - 1) : ℚ) := by positivity
  have hdiv : m * d + r = n := Nat.div_add_mod' n d
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · have hprefix0 : constCrossSectionCount (Φ • lexMaxPrefixSeqTuple hk hℓ r hr) = 0 := by
      rw [constCrossSectionCount_def, Finset.card_eq_zero]
      exact Finset.eq_empty_of_forall_notMem fun i _ ↦ absurd i.2 (by omega)
    rw [hprefix0, add_zero]
    have hn_eq : m * d = n := by omega
    have hle_ceil : (m : ℚ) ≤ (n : ℚ) / (ℓ ^ (k - 1) : ℚ) := by
      rw [le_div_iff₀ hdQ]
      exact_mod_cast hn_eq.le
    exact Nat.cast_le.1 (hle_ceil.trans (Nat.le_ceil _))
  · have hsemi : constCrossSectionCount (Φ • lexMaxPrefixSeqTuple hk hℓ r hr) ≤ 1 :=
      isSemiCompleteSeqTuple_lexMaxPrefixSeqTuple hk hℓ hr Φ
    have hm_lt : m < Nat.ceil ((n : ℚ) / (ℓ ^ (k - 1) : ℚ)) := by
      rw [Nat.lt_ceil, lt_div_iff₀ hdQ]
      have hlt_nat : m * d < n := by omega
      exact_mod_cast hlt_nat
    omega

/-- The pattern tuple generated by `extremalSeqTuple n ℓ k hk hℓ` achieves generalized Hamming
distance at least `n - Nat.ceil ((n : ℚ) / (ℓ ^ (k - 1) : ℚ))`. -/
theorem sub_ceil_le_seqPatternTupleDist_extremalSeqTuple (n ℓ k : ℕ) (hk : 1 ≤ k)
    (hℓ : 1 ≤ ℓ) :
    n - Nat.ceil ((n : ℚ) / (ℓ ^ (k - 1) : ℚ)) ≤
      seqPatternTupleDist (fun j ↦ toSeqPattern (extremalSeqTuple n ℓ k hk hℓ j)) := by
  obtain ⟨Φ, -, hdist⟩ :=
    exists_permTuple_smul_eq_max_constCrossSectionCount (extremalSeqTuple n ℓ k hk hℓ)
  rw [hdist]
  exact Nat.sub_le_sub_left (constCrossSectionCount_smul_extremalSeqTuple_le n ℓ k hk hℓ Φ) n

/-- Pigeonhole lower bound on constant cross sections: for any `k`-tuple of sequences `Q` with
`1 ≤ k` and `1 ≤ ℓ`, some permutation tuple `Φ` produces at least
`Nat.ceil ((n : ℚ) / (ℓ ^ (k - 1) : ℚ))` constant cross sections. -/
theorem exists_permTuple_smul_ceil_div_le_constCrossSectionCount {k n ℓ : ℕ}
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (Q : Fin k → Fin n → Fin ℓ) :
    ∃ Φ : Fin k → Equiv.Perm (Fin ℓ),
      Nat.ceil ((n : ℚ) / (ℓ ^ (k - 1) : ℚ)) ≤ constCrossSectionCount (Φ • Q) := by
  set c := Nat.ceil ((n : ℚ) / (ℓ ^ (k - 1) : ℚ))
  rcases Nat.eq_zero_or_pos c with hc0 | hcpos
  · refine ⟨1, ?_⟩
    rw [hc0]
    exact Nat.zero_le _
  · have hdQ : (0 : ℚ) < (ℓ ^ (k - 1) : ℚ) := by positivity
    have hlt_ceil : ((c - 1 : ℕ) : ℚ) < (n : ℚ) / (ℓ ^ (k - 1) : ℚ) :=
      Nat.lt_ceil.1 (Nat.sub_lt hcpos Nat.one_pos)
    rw [lt_div_iff₀ hdQ] at hlt_ceil
    have hlt_nat : ℓ ^ (k - 1) * (c - 1) < n := by
      have hlt_nat' : (c - 1) * ℓ ^ (k - 1) < n := by exact_mod_cast hlt_ceil
      simpa [mul_comm] using hlt_nat'
    let f : Fin n → CrossSection k ℓ := fun i ↦ linkRep hk hℓ (crossSection Q i)
    have hf : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        f i ∈ crossSectionsWithHead (k := k) hk ⟨0, hℓ⟩ :=
      fun i _ ↦ linkRep_mem_crossSectionsWithHead hk hℓ (crossSection Q i)
    have hmul_lt :
        #(crossSectionsWithHead (k := k) hk ⟨0, hℓ⟩) * (c - 1) <
          #(Finset.univ : Finset (Fin n)) := by
      rw [card_crossSectionsWithHead, Finset.card_univ, Fintype.card_fin]
      exact hlt_nat
    obtain ⟨y, hy_mem, hy_card⟩ :=
      Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf hmul_lt
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ f i = y
    have hS_pair : (S : Set (Fin n)).Pairwise fun i₁ i₂ ↦
        CrossSectionConnected (crossSection Q i₁) (crossSection Q i₂) := by
      intro i₁ hi₁ i₂ hi₂ _
      have hi₁_eq : linkRep hk hℓ (crossSection Q i₁) = y := (Finset.mem_filter.1 hi₁).2
      have hi₂_eq : linkRep hk hℓ (crossSection Q i₂) = y := (Finset.mem_filter.1 hi₂).2
      have hy_rep : linkRep hk hℓ y = y :=
        linkRep_eq_self_of_mem_crossSectionsWithHead hk hℓ hy_mem
      have hc₁_mem : crossSection Q i₁ ∈ crossSectionLink y :=
        (mem_crossSectionLink_iff_linkRep_eq hk hℓ y (crossSection Q i₁)).2
          (hi₁_eq.trans hy_rep.symm)
      have hc₂_mem : crossSection Q i₂ ∈ crossSectionLink y :=
        (mem_crossSectionLink_iff_linkRep_eq hk hℓ y (crossSection Q i₂)).2
          (hi₂_eq.trans hy_rep.symm)
      by_cases hsame : crossSection Q i₁ = crossSection Q i₂
      · rw [hsame]
      · exact pairwise_crossSectionConnected_crossSectionLink y hc₁_mem hc₂_mem hsame
    obtain ⟨Φ, hΦ⟩ := exists_permTuple_smul_le_constCrossSectionCount_of_pairwise Q S hS_pair
    refine ⟨Φ, ?_⟩
    change c - 1 < S.card at hy_card
    have hc_le : c ≤ S.card := by omega
    exact hc_le.trans hΦ

/-- The pattern tuple generated by `extremalSeqTuple n ℓ k hk hℓ` achieves generalized Hamming
distance exactly `n - Nat.ceil ((n : ℚ) / (ℓ ^ (k - 1) : ℚ))`. -/
theorem seqPatternTupleDist_extremalSeqTuple (n ℓ k : ℕ) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    seqPatternTupleDist (fun j ↦ toSeqPattern (extremalSeqTuple n ℓ k hk hℓ j)) =
      n - Nat.ceil ((n : ℚ) / (ℓ ^ (k - 1) : ℚ)) := by
  apply le_antisymm _ (sub_ceil_le_seqPatternTupleDist_extremalSeqTuple n ℓ k hk hℓ)
  obtain ⟨Φ, hΦ⟩ :=
    exists_permTuple_smul_ceil_div_le_constCrossSectionCount hk hℓ (extremalSeqTuple n ℓ k hk hℓ)
  calc
    seqPatternTupleDist (fun j ↦ toSeqPattern (extremalSeqTuple n ℓ k hk hℓ j)) ≤
        seqTupleDist (Φ • extremalSeqTuple n ℓ k hk hℓ) :=
      seqPatternTupleDist_le_seqTupleDist_smul Φ (extremalSeqTuple n ℓ k hk hℓ)
    _ = n - constCrossSectionCount (Φ • extremalSeqTuple n ℓ k hk hℓ) := seqTupleDist_eq_sub _
    _ ≤ n - Nat.ceil ((n : ℚ) / (ℓ ^ (k - 1) : ℚ)) := Nat.sub_le_sub_left hΦ n

private lemma ceil_natCast_div_pow_eq_add_sub_one_div (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [FloorSemiring K] (n ℓ m : ℕ) (hℓ : 1 ≤ ℓ) :
    Nat.ceil ((n : K) / ((ℓ : K) ^ m)) = (n + ℓ ^ m - 1) / ℓ ^ m := by
  have hd : 0 < ℓ ^ m := Nat.pow_pos hℓ
  have hdK : (0 : K) < ((ℓ ^ m : ℕ) : K) := by exact_mod_cast hd
  have hpow : ((ℓ : K) ^ m) = ((ℓ ^ m : ℕ) : K) := by push_cast; rfl
  rw [hpow]
  refine le_antisymm ?_ ?_
  · rw [Nat.ceil_le, div_le_iff₀ hdK]
    have hmul : n ≤ ℓ ^ m * ((n + ℓ ^ m - 1) / ℓ ^ m) := by
      simpa [Nat.ceilDiv_eq_add_pred_div] using le_smul_ceilDiv (α := ℕ) (β := ℕ) hd (b := n)
    have hmul' : n ≤ ((n + ℓ ^ m - 1) / ℓ ^ m) * ℓ ^ m := by simpa [mul_comm] using hmul
    exact_mod_cast hmul'
  · rw [← Nat.ceilDiv_eq_add_pred_div, ceilDiv_le_iff_le_mul hd]
    have hle : (n : K) / ((ℓ ^ m : ℕ) : K) ≤ (Nat.ceil ((n : K) / ((ℓ ^ m : ℕ) : K)) : K) :=
      Nat.le_ceil _
    rw [div_le_iff₀ hdK] at hle
    have hle' : (n : K) ≤ ((ℓ ^ m * Nat.ceil ((n : K) / ((ℓ ^ m : ℕ) : K)) : ℕ) : K) := by
      simpa [Nat.cast_mul, mul_comm] using hle
    exact_mod_cast hle'

/-- Theorem  / Formula `\eqref{mdk}` (over `ℚ`): for `1 ≤ ℓ` and `1 ≤ k` (including
`2 ≤ k`) and any length `n`, $D_{n,\ell,k} = n - \lceil n / \ell^{k - 1} \rceil$. -/
theorem maxSeqPatternTupleDist_eq_sub_ceil_rat {n ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k) :
    maxSeqPatternTupleDist n ℓ k = n - Nat.ceil ((n : ℚ) / (ℓ ^ (k - 1) : ℚ)) := by
  apply le_antisymm
  · rw [maxSeqPatternTupleDist_le_iff]
    intro T
    obtain ⟨Q, hQ⟩ := repTuples_nonempty T
    rw [mem_repTuples] at hQ
    have hTeq : T = fun j ↦ toSeqPattern (Q j) := funext fun j ↦ (hQ j).symm
    obtain ⟨Φ, hΦ⟩ := exists_permTuple_smul_ceil_div_le_constCrossSectionCount hk hℓ Q
    calc
      seqPatternTupleDist T = seqPatternTupleDist (fun j ↦ toSeqPattern (Q j)) := by rw [hTeq]
      _ ≤ seqTupleDist (Φ • Q) := seqPatternTupleDist_le_seqTupleDist_smul Φ Q
      _ = n - constCrossSectionCount (Φ • Q) := seqTupleDist_eq_sub (Φ • Q)
      _ ≤ n - Nat.ceil ((n : ℚ) / (ℓ ^ (k - 1) : ℚ)) := Nat.sub_le_sub_left hΦ n
  · calc
      n - Nat.ceil ((n : ℚ) / (ℓ ^ (k - 1) : ℚ)) =
          seqPatternTupleDist (fun j ↦ toSeqPattern (extremalSeqTuple n ℓ k hk hℓ j)) :=
        (seqPatternTupleDist_extremalSeqTuple n ℓ k hk hℓ).symm
      _ ≤ maxSeqPatternTupleDist n ℓ k := seqPatternTupleDist_le_maxSeqPatternTupleDist _

/-- Theorem  / Formula `\eqref{mdk}` (over `ℝ`): for `1 ≤ ℓ` and `1 ≤ k` (including
`2 ≤ k`) and any length `n`, $D_{n,\ell,k} = n - \lceil n / \ell^{k - 1} \rceil$. -/
theorem maxSeqPatternTupleDist_eq_sub_ceil_real {n ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k) :
    maxSeqPatternTupleDist n ℓ k = n - Nat.ceil ((n : ℝ) / (ℓ ^ (k - 1) : ℝ)) := by
  rw [maxSeqPatternTupleDist_eq_sub_ceil_rat hℓ hk,
    ceil_natCast_div_pow_eq_add_sub_one_div ℚ n ℓ (k - 1) hℓ,
    ceil_natCast_div_pow_eq_add_sub_one_div ℝ n ℓ (k - 1) hℓ]

/-- Theorem  / Formula `\eqref{mdk}` (natural-number ceiling division): for `1 ≤ ℓ`
and `1 ≤ k` (including `2 ≤ k`) and any length `n`,
$D_{n,\ell,k} = n - \lfloor (n + \ell^{k - 1} - 1) / \ell^{k - 1} \rfloor$. -/
theorem maxSeqPatternTupleDist_eq_sub_div_ceil_nat {n ℓ k : ℕ} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k) :
    maxSeqPatternTupleDist n ℓ k = n - (n + ℓ ^ (k - 1) - 1) / ℓ ^ (k - 1) := by
  rw [maxSeqPatternTupleDist_eq_sub_ceil_rat hℓ hk,
    ceil_natCast_div_pow_eq_add_sub_one_div ℚ n ℓ (k - 1) hℓ]

/-! ### Concrete non-vacuity and sanity checks -/

/-- Concrete verification of Theorem : $D_{5,3,2} = 3$. -/
theorem maxSeqPatternTupleDist_five_three_two : maxSeqPatternTupleDist 5 3 2 = 3 := by
  rw [maxSeqPatternTupleDist_eq_sub_div_ceil_nat (by decide) (by decide)]
  decide

/-- Concrete verification of Theorem : $D_{4,2,2} = 2$. -/
theorem maxSeqPatternTupleDist_four_two_two : maxSeqPatternTupleDist 4 2 2 = 2 := by
  rw [maxSeqPatternTupleDist_eq_sub_div_ceil_nat (by decide) (by decide)]
  decide

/-- Concrete verification of Lemma : `lexMaxSeqTuple` for `k = 3, ℓ = 2` is
complete. -/
theorem isCompleteSeqTuple_lexMaxSeqTuple_three_two :
    IsCompleteSeqTuple (lexMaxSeqTuple (k := 3) (ℓ := 2) (by decide) (by decide)) :=
  isCompleteSeqTuple_lexMaxSeqTuple (by decide) (by decide)

/-- Concrete verification that the 4 cross sections of `lexMaxSeqTuple` for `k = 3, ℓ = 2` list
`crossSectionsWithHead _ 0` in lexicographic order. -/
theorem crossSection_lexMaxSeqTuple_three_two :
    crossSection (lexMaxSeqTuple (k := 3) (ℓ := 2) (by decide) (by decide)) 0 = ![0, 0, 0] ∧
      crossSection (lexMaxSeqTuple (k := 3) (ℓ := 2) (by decide) (by decide)) 1 = ![0, 0, 1] ∧
      crossSection (lexMaxSeqTuple (k := 3) (ℓ := 2) (by decide) (by decide)) 2 = ![0, 1, 0] ∧
      crossSection (lexMaxSeqTuple (k := 3) (ℓ := 2) (by decide) (by decide)) 3 = ![0, 1, 1] := by
  decide

/-- Concrete verification of Lemma : `lexMaxPrefixSeqTuple` for `k = 3, ℓ = 2, r = 3`
is semi-complete. -/
theorem isSemiCompleteSeqTuple_lexMaxPrefixSeqTuple_three_two_three :
    IsSemiCompleteSeqTuple
      (lexMaxPrefixSeqTuple (k := 3) (ℓ := 2) (by decide) (by decide) 3 (by decide)) :=
  isSemiCompleteSeqTuple_lexMaxPrefixSeqTuple (by decide) (by decide) (by decide)

/-- Concrete verification that `extremalSeqTuple 5 3 2` achieves the maximal distance `3`. -/
theorem seqPatternTupleDist_extremalSeqTuple_five_three_two :
    seqPatternTupleDist
        (fun j ↦ toSeqPattern (extremalSeqTuple 5 3 2 (by decide) (by decide) j)) = 3 := by
  rw [seqPatternTupleDist_extremalSeqTuple,
    ceil_natCast_div_pow_eq_add_sub_one_div ℚ 5 3 (2 - 1) (by decide)]
  decide

end Papers.arxiv_2204_01808
