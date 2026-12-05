module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis,
   "Constructive Combinatorics of Dickson's Lemma", arXiv:2204.11298 (v1),
   https://arxiv.org/abs/2204.11298v1. Original paper copyright (c) 2022 Iosif Petrakis,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
public import PaperLib.Order.WellQuasiOrder.Basic

import Mathlib.Data.Finset.Sort

/-!
# Definitions for Constructive Combinatorics of Dickson's Lemma

This module formalizes the foundational definitions, constructive witness types, and elementary
counterexamples from Iosif Petrakis, *Constructive Combinatorics of Dickson's Lemma*
(`arXiv:2204.11298v1`):

1. **Good pairs, good index sets, good chains, and unbounded subsets**:
   `Papers.arxiv_2204_11298.IsGoodPair`, `Papers.arxiv_2204_11298.IsGoodOn`,
   `Papers.arxiv_2204_11298.IsGoodChain`, `Papers.arxiv_2204_11298.IsUnboundedNatSet`, and
   `Papers.arxiv_2204_11298.IsGoodOnSubdomain`, together with heredity under subset inclusion,
   equivalence with consecutive-index monotonicity, and the bridge to `Order.IsGoodSeq`.
2. **Finite, infinite, and unbounded formulations of Dickson's lemma**:
   `Papers.arxiv_2204_11298.DicksonFinite` (`\mathrm{DL}(k, l)`),
   `Papers.arxiv_2204_11298.DicksonInfinite` (`\mathrm{DL}(k, \infty)`), and
   `Papers.arxiv_2204_11298.DicksonUnbounded` (`\mathrm{DL}(k, U)`), along with finite-set and
   whole-domain equivalences.
3. **Failure of `\mathrm{DL}(\infty, 2)`**: the explicit sequence family
   `Papers.arxiv_2204_11298.dlInfCounterexample` and constructive refutation of simultaneous good
   pairs for countably many sequences (`Papers.arxiv_2204_11298.not_dicksonInfiniteCount_two`).
4. **Colorings, monochromatic sets, pigeonhole principles, peaks, and `\mathrm{LPO}`**:
   `Papers.arxiv_2204_11298.IsMonochromaticPair`, `Papers.arxiv_2204_11298.IsMonochromaticSet`,
   `Papers.arxiv_2204_11298.PigeonholeFiniteOnSeq`,
   `Papers.arxiv_2204_11298.PigeonholeInfSeqFinite`,
   `Papers.arxiv_2204_11298.PigeonholeNatFinite`,
   `Papers.arxiv_2204_11298.PigeonholeInfSeqInf`, `Papers.arxiv_2204_11298.PigeonholeNatInf`,
   `Papers.arxiv_2204_11298.IsPeak`, and
   `Papers.arxiv_2204_11298.LimitedPrincipleOfOmniscience`.
5. **Constructive `Type`-valued witnesses and finite-prefix search trees**:
   `Papers.arxiv_2204_11298.StrongDicksonWitness`, `Papers.arxiv_2204_11298.PrefixSearch`,
   `Papers.arxiv_2204_11298.IsSoundPrefixSearch`,
   `Papers.arxiv_2204_11298.InfiniteGoodSubseq`, and
   `Papers.arxiv_2204_11298.OmniscienceDecider`.

## Main declarations

- `Papers.arxiv_2204_11298.IsGoodPair`, `Papers.arxiv_2204_11298.IsGoodOn`,
  `Papers.arxiv_2204_11298.IsGoodChain`,
  `Papers.arxiv_2204_11298.exists_isGoodPair_iff_isGoodSeq`:
  good index pairs, good index sets, strictly monotone good chains, and bridge to
  `Order.IsGoodSeq`.
- `Papers.arxiv_2204_11298.IsUnboundedNatSet`, `Papers.arxiv_2204_11298.IsGoodOnSubdomain`:
  unbounded subsets of `ℕ` and goodness of sequence families defined on subsets of `ℕ`.
- `Papers.arxiv_2204_11298.DicksonFinite`, `Papers.arxiv_2204_11298.dicksonFinite_iff_finset`,
  `Papers.arxiv_2204_11298.DicksonInfinite`, `Papers.arxiv_2204_11298.DicksonUnbounded`,
  `Papers.arxiv_2204_11298.dicksonUnbounded_iff_nat`: finite, infinite, and unbounded cases of
  Dickson's lemma.
- `Papers.arxiv_2204_11298.dlInfCounterexample`,
  `Papers.arxiv_2204_11298.not_exists_goodPair_dlInfCounterexample`,
  `Papers.arxiv_2204_11298.not_dicksonInfiniteCount_two`: explicit counterexample refuting
  `\mathrm{DL}(\infty, 2)`.
- `Papers.arxiv_2204_11298.IsMonochromaticPair`, `Papers.arxiv_2204_11298.IsMonochromaticSet`,
  `Papers.arxiv_2204_11298.PigeonholeFiniteOnSeq`,
  `Papers.arxiv_2204_11298.PigeonholeInfSeqFinite`,
  `Papers.arxiv_2204_11298.PigeonholeNatFinite`,
  `Papers.arxiv_2204_11298.PigeonholeInfSeqInf`, `Papers.arxiv_2204_11298.PigeonholeNatInf`:
  finite-colorings, monochromatic subsets, and finite and infinite pigeonhole principles on
  sequences.
- `Papers.arxiv_2204_11298.IsPeak`, `Papers.arxiv_2204_11298.LimitedPrincipleOfOmniscience`:
  peaks of sequences in `ℕ → ℕ` and the limited principle of omniscience (`\mathrm{LPO}`).
- `Papers.arxiv_2204_11298.IsBoundedGoodChain`, `Papers.arxiv_2204_11298.StrongDicksonWitness`,
  `Papers.arxiv_2204_11298.PrefixSearch`, `Papers.arxiv_2204_11298.IsSoundPrefixSearch`,
  `Papers.arxiv_2204_11298.InfiniteGoodSubseq`, `Papers.arxiv_2204_11298.OmniscienceDecider`:
  constructive witnesses and finite-prefix query trees.

## Source correspondence

- `\label{def: good}` (`main.tex`, lines 457–470):
  `Papers.arxiv_2204_11298.IsGoodPair`, `Papers.arxiv_2204_11298.IsGoodOn`,
  `Papers.arxiv_2204_11298.IsGoodChain`,
  `Papers.arxiv_2204_11298.exists_isGoodPair_iff_isGoodSeq`.
- `\label{subsec: versions}` (`main.tex`, lines 476–510):
  `Papers.arxiv_2204_11298.IsUnboundedNatSet`, `Papers.arxiv_2204_11298.IsGoodOnSubdomain`,
  `Papers.arxiv_2204_11298.DicksonFinite`, `Papers.arxiv_2204_11298.dicksonFinite_iff_finset`,
  `Papers.arxiv_2204_11298.DicksonInfinite`, `Papers.arxiv_2204_11298.DicksonUnbounded`,
  `Papers.arxiv_2204_11298.dlInfCounterexample`,
  `Papers.arxiv_2204_11298.not_exists_goodPair_dlInfCounterexample`,
  `Papers.arxiv_2204_11298.not_dicksonInfiniteCount_two`.
- `\label{sec: strong}` (`main.tex`, lines 548–554, 601–631):
  `Papers.arxiv_2204_11298.IsBoundedGoodChain`, `Papers.arxiv_2204_11298.StrongDicksonWitness`,
  `Papers.arxiv_2204_11298.PrefixSearch`, `Papers.arxiv_2204_11298.IsSoundPrefixSearch`.
- `\label{def: mono}` (`main.tex`, lines 756–775, 1448–1454):
  `Papers.arxiv_2204_11298.IsMonochromaticPair`, `Papers.arxiv_2204_11298.IsMonochromaticSet`,
  `Papers.arxiv_2204_11298.PigeonholeFiniteOnSeq`,
  `Papers.arxiv_2204_11298.PigeonholeInfSeqFinite`,
  `Papers.arxiv_2204_11298.PigeonholeNatFinite`,
  `Papers.arxiv_2204_11298.PigeonholeInfSeqInf`, `Papers.arxiv_2204_11298.PigeonholeNatInf`.
- `\label{sec: inf}` (`main.tex`, lines 1313–1380):
  `Papers.arxiv_2204_11298.IsPeak`, `Papers.arxiv_2204_11298.LimitedPrincipleOfOmniscience`,
  `Papers.arxiv_2204_11298.InfiniteGoodSubseq`, `Papers.arxiv_2204_11298.OmniscienceDecider`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_11298

section GoodPairsAndSets

/-- For a family `α : Fin k → ℕ → ℕ` of `k` sequences of natural numbers, `(i, j)` is a *good
pair* of indices if `i < j` and `α m i ≤ α m j` for every coordinate `m : Fin k`. -/
def IsGoodPair {k : ℕ} (α : Fin k → ℕ → ℕ) (i j : ℕ) : Prop :=
  i < j ∧ ∀ m : Fin k, α m i ≤ α m j

/-- Definitional unfolding of `Papers.arxiv_2204_11298.IsGoodPair`. -/
theorem isGoodPair_def {k : ℕ} (α : Fin k → ℕ → ℕ) (i j : ℕ) :
    IsGoodPair α i j = (i < j ∧ ∀ m : Fin k, α m i ≤ α m j) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2204_11298.IsGoodPair`. -/
@[simp, grind =]
theorem isGoodPair_iff {k : ℕ} {α : Fin k → ℕ → ℕ} {i j : ℕ} :
    IsGoodPair α i j ↔ i < j ∧ ∀ m : Fin k, α m i ≤ α m j :=
  Iff.rfl

/-- Strict index inequality from `Papers.arxiv_2204_11298.IsGoodPair`. -/
theorem IsGoodPair.lt {k : ℕ} {α : Fin k → ℕ → ℕ} {i j : ℕ} (h : IsGoodPair α i j) : i < j :=
  h.1

/-- Coordinatewise monotonicity from `Papers.arxiv_2204_11298.IsGoodPair`. -/
theorem IsGoodPair.le {k : ℕ} {α : Fin k → ℕ → ℕ} {i j : ℕ}
    (h : IsGoodPair α i j) (m : Fin k) : α m i ≤ α m j :=
  h.2 m

/-- Transitivity of `Papers.arxiv_2204_11298.IsGoodPair`. -/
theorem IsGoodPair.trans {k : ℕ} {α : Fin k → ℕ → ℕ} {i j r : ℕ}
    (hij : IsGoodPair α i j) (hjr : IsGoodPair α j r) : IsGoodPair α i r :=
  ⟨Nat.lt_trans hij.1 hjr.1, fun m ↦ Nat.le_trans (hij.2 m) (hjr.2 m)⟩

/-- Shifting all sequences in `α` by `d` preserves and reflects good pairs up to index shift. -/
theorem isGoodPair_shift_iff {k : ℕ} {α : Fin k → ℕ → ℕ} {d i j : ℕ} :
    IsGoodPair (fun m n ↦ α m (d + n)) i j ↔ IsGoodPair α (d + i) (d + j) := by
  simp only [isGoodPair_iff, Nat.add_lt_add_iff_left]

/-- Transporting a good pair on a `d`-shifted tail back to the original sequence family. -/
theorem IsGoodPair.shift {k : ℕ} {α : Fin k → ℕ → ℕ} {d i j : ℕ}
    (h : IsGoodPair (fun m n ↦ α m (d + n)) i j) : IsGoodPair α (d + i) (d + j) :=
  isGoodPair_shift_iff.mp h

/-- Existence of a good index pair for `α : Fin k → ℕ → ℕ` is equivalent to `Order.IsGoodSeq` for
the pointwise product sequence `n ↦ (m ↦ α m n)` in `Fin k → ℕ`. -/
theorem exists_isGoodPair_iff_isGoodSeq {k : ℕ} (α : Fin k → ℕ → ℕ) :
    (∃ i j : ℕ, IsGoodPair α i j) ↔ Order.IsGoodSeq (fun n : ℕ ↦ fun m : Fin k ↦ α m n) := by
  rw [Order.isGoodSeq_iff]
  rfl

/-- A family `α : Fin k → ℕ → ℕ` of `k` sequences is *good on* an index subset `I : Set ℕ` if
`(i, j)` is good for `α` whenever `i ∈ I`, `j ∈ I`, and `i < j`. -/
def IsGoodOn {k : ℕ} (α : Fin k → ℕ → ℕ) (I : Set ℕ) : Prop :=
  ∀ ⦃i : ℕ⦄, i ∈ I → ∀ ⦃j : ℕ⦄, j ∈ I → i < j → ∀ m : Fin k, α m i ≤ α m j

/-- Definitional unfolding of `Papers.arxiv_2204_11298.IsGoodOn`. -/
theorem isGoodOn_def {k : ℕ} (α : Fin k → ℕ → ℕ) (I : Set ℕ) :
    IsGoodOn α I = (∀ ⦃i : ℕ⦄, i ∈ I → ∀ ⦃j : ℕ⦄, j ∈ I → i < j → ∀ m : Fin k, α m i ≤ α m j) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2204_11298.IsGoodOn`. -/
@[simp, grind =]
theorem isGoodOn_iff {k : ℕ} {α : Fin k → ℕ → ℕ} {I : Set ℕ} :
    IsGoodOn α I ↔ ∀ ⦃i : ℕ⦄, i ∈ I → ∀ ⦃j : ℕ⦄, j ∈ I → i < j → ∀ m : Fin k, α m i ≤ α m j :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2204_11298.IsGoodOn` in terms of
`Papers.arxiv_2204_11298.IsGoodPair` on all strictly ordered pairs from `I`. -/
theorem isGoodOn_iff_isGoodPair {k : ℕ} {α : Fin k → ℕ → ℕ} {I : Set ℕ} :
    IsGoodOn α I ↔ ∀ ⦃i : ℕ⦄, i ∈ I → ∀ ⦃j : ℕ⦄, j ∈ I → i < j → IsGoodPair α i j := by
  simp only [isGoodOn_iff, isGoodPair_iff]
  exact ⟨fun h i hi j hj hij ↦ ⟨hij, h hi hj hij⟩, fun h i hi j hj hij ↦ (h hi hj hij).2⟩

/-- Subset heredity: if `α` is good on `I` and `J ⊆ I`, then `α` is good on `J`. -/
theorem IsGoodOn.mono {k : ℕ} {α : Fin k → ℕ → ℕ} {I J : Set ℕ}
    (hJI : J ⊆ I) (hI : IsGoodOn α I) : IsGoodOn α J :=
  fun _ hi _ hj hij m ↦ hI (hJI hi) (hJI hj) hij m

/-- Every sequence family is vacuously good on the empty index set. -/
theorem isGoodOn_empty {k : ℕ} (α : Fin k → ℕ → ℕ) : IsGoodOn α (∅ : Set ℕ) :=
  fun _ hi ↦ False.elim hi

/-- Every sequence family is vacuously good on any singleton index set. -/
theorem isGoodOn_singleton {k : ℕ} (α : Fin k → ℕ → ℕ) (n : ℕ) : IsGoodOn α ({n} : Set ℕ) := by
  intro i hi j hj hij
  rw [Set.mem_singleton_iff] at hi hj
  omega

/-- For `i < j`, `α` is good on `{i, j}` if and only if `(i, j)` is a good pair for `α`. -/
theorem isGoodOn_pair_iff {k : ℕ} {α : Fin k → ℕ → ℕ} {i j : ℕ} (hij : i < j) :
    IsGoodOn α ({i, j} : Set ℕ) ↔ IsGoodPair α i j := by
  rw [isGoodOn_iff, isGoodPair_iff]
  constructor
  · intro h
    exact ⟨hij, h (Set.mem_insert i {j}) (Set.mem_insert_of_mem i rfl) hij⟩
  · rintro ⟨_, hle⟩ a ha b hb hab m
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (Nat.lt_irrefl _ hab)
    · exact hle m
    · exact False.elim (Nat.lt_asymm hij hab)
    · exact False.elim (Nat.lt_irrefl _ hab)

/-- A finite index map `idx : Fin l → ℕ` is a *good chain* of length `l` for `α : Fin k → ℕ → ℕ`
if `idx` is strictly monotone and every coordinate sequence `r ↦ α m (idx r)` is monotone. -/
def IsGoodChain {k l : ℕ} (α : Fin k → ℕ → ℕ) (idx : Fin l → ℕ) : Prop :=
  StrictMono idx ∧ ∀ r s : Fin l, r ≤ s → ∀ m : Fin k, α m (idx r) ≤ α m (idx s)

/-- Definitional unfolding of `Papers.arxiv_2204_11298.IsGoodChain`. -/
theorem isGoodChain_def {k l : ℕ} (α : Fin k → ℕ → ℕ) (idx : Fin l → ℕ) :
    IsGoodChain α idx =
      (StrictMono idx ∧ ∀ r s : Fin l, r ≤ s → ∀ m : Fin k, α m (idx r) ≤ α m (idx s)) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2204_11298.IsGoodChain`. -/
@[simp, grind =]
theorem isGoodChain_iff {k l : ℕ} {α : Fin k → ℕ → ℕ} {idx : Fin l → ℕ} :
    IsGoodChain α idx ↔
      StrictMono idx ∧ ∀ r s : Fin l, r ≤ s → ∀ m : Fin k, α m (idx r) ≤ α m (idx s) :=
  Iff.rfl

/-- Strict monotonicity of the index map of a good chain. -/
theorem IsGoodChain.strictMono {k l : ℕ} {α : Fin k → ℕ → ℕ} {idx : Fin l → ℕ}
    (h : IsGoodChain α idx) : StrictMono idx :=
  h.1

/-- Coordinatewise monotonicity along a good chain. -/
theorem IsGoodChain.le {k l : ℕ} {α : Fin k → ℕ → ℕ} {idx : Fin l → ℕ}
    (h : IsGoodChain α idx) {r s : Fin l} (hrs : r ≤ s) (m : Fin k) :
    α m (idx r) ≤ α m (idx s) :=
  h.2 r s hrs m

/-- Each coordinate `r ↦ α m (idx r)` is monotone when `idx` is a good chain for `α`. -/
theorem IsGoodChain.monotone_comp {k l : ℕ} {α : Fin k → ℕ → ℕ} {idx : Fin l → ℕ}
    (h : IsGoodChain α idx) (m : Fin k) : Monotone (fun r : Fin l ↦ α m (idx r)) :=
  fun r s hrs ↦ h.2 r s hrs m

/-- A map `idx : Fin l → ℕ` is a good chain for `α` if and only if `idx` is strictly monotone and
`α` is good on `Set.range idx`. -/
theorem isGoodChain_iff_isGoodOn_range {k l : ℕ} {α : Fin k → ℕ → ℕ} {idx : Fin l → ℕ} :
    IsGoodChain α idx ↔ StrictMono idx ∧ IsGoodOn α (Set.range idx) := by
  rw [isGoodChain_iff, isGoodOn_iff]
  constructor
  · rintro ⟨hmono, hle⟩
    refine ⟨hmono, ?_⟩
    rintro _ ⟨r, rfl⟩ _ ⟨s, rfl⟩ hij m
    exact hle r s (Nat.le_of_lt (hmono.lt_iff_lt.mp hij)) m
  · rintro ⟨hmono, hgood⟩
    refine ⟨hmono, fun r s hrs m ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le hrs with heq | hlt
    · have hrs_eq : r = s := Fin.ext heq
      rw [hrs_eq]
    · exact hgood ⟨r, rfl⟩ ⟨s, rfl⟩ (hmono hlt) m

/-- A map `idx : Fin l → ℕ` is a good chain for `α` if and only if `idx` is strictly monotone and
every consecutive step `r` to `r + 1` in `Fin l` weakly increases every coordinate of `α`. -/
theorem isGoodChain_iff_succ {k l : ℕ} {α : Fin k → ℕ → ℕ} {idx : Fin l → ℕ} :
    IsGoodChain α idx ↔
      StrictMono idx ∧
        ∀ (r : Fin l) (hr : r.1 + 1 < l) (m : Fin k), α m (idx r) ≤ α m (idx ⟨r.1 + 1, hr⟩) := by
  rw [isGoodChain_iff]
  constructor
  · rintro ⟨hmono, hle⟩
    refine ⟨hmono, fun r hr m ↦ hle r ⟨r.1 + 1, hr⟩ (Nat.le_succ r.1) m⟩
  · rintro ⟨hmono, hstep⟩
    refine ⟨hmono, fun r s hrs m ↦ ?_⟩
    suffices haux : ∀ (d a : ℕ) (had : a + d < l),
        α m (idx ⟨a, by omega⟩) ≤ α m (idx ⟨a + d, had⟩) by
      have hr_add : r.1 + (s.1 - r.1) = s.1 := Nat.add_sub_of_le hrs
      have hs_lt : r.1 + (s.1 - r.1) < l := by omega
      have hfin_r : (⟨r.1, by omega⟩ : Fin l) = r := Fin.ext rfl
      have hfin_s : (⟨r.1 + (s.1 - r.1), hs_lt⟩ : Fin l) = s := Fin.ext hr_add
      simpa only [hfin_r, hfin_s] using haux (s.1 - r.1) r.1 hs_lt
    intro d
    induction d with
    | zero =>
      intro a had
      exact le_rfl
    | succ d ih =>
      intro a had
      have had' : a + d < l := by omega
      exact Nat.le_trans (ih a had') (hstep ⟨a + d, had'⟩ had m)

/-- Shifting a good chain from a `d`-shifted tail back to the original sequence family. -/
theorem IsGoodChain.shift {k l : ℕ} {α : Fin k → ℕ → ℕ} {d : ℕ} {idx : Fin l → ℕ}
    (h : IsGoodChain (fun m n ↦ α m (d + n)) idx) : IsGoodChain α (fun r ↦ d + idx r) :=
  ⟨fun _ _ hab ↦ Nat.add_lt_add_left (h.1 hab) d, fun r s hrs m ↦ h.2 r s hrs m⟩

end GoodPairsAndSets

section UnboundedSetsAndSubdomains

/-- A subset `U : Set ℕ` is *unbounded* if for every `n : ℕ` there exists `m ∈ U` with `n < m`. -/
def IsUnboundedNatSet (U : Set ℕ) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, n < m ∧ m ∈ U

/-- Definitional unfolding of `Papers.arxiv_2204_11298.IsUnboundedNatSet`. -/
theorem isUnboundedNatSet_def (U : Set ℕ) :
    IsUnboundedNatSet U = (∀ n : ℕ, ∃ m : ℕ, n < m ∧ m ∈ U) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2204_11298.IsUnboundedNatSet`. -/
@[simp, grind =]
theorem isUnboundedNatSet_iff {U : Set ℕ} :
    IsUnboundedNatSet U ↔ ∀ n : ℕ, ∃ m : ℕ, n < m ∧ m ∈ U :=
  Iff.rfl

/-- The full set `Set.univ : Set ℕ` is unbounded. -/
theorem isUnboundedNatSet_univ : IsUnboundedNatSet (Set.univ : Set ℕ) :=
  fun n ↦ ⟨n + 1, Nat.lt_succ_self n, trivial⟩

/-- Every unbounded subset of `ℕ` is nonempty. -/
theorem IsUnboundedNatSet.nonempty {U : Set ℕ} (hU : IsUnboundedNatSet U) : U.Nonempty :=
  let ⟨m, _, hm⟩ := hU 0
  ⟨m, hm⟩

/-- Enlarging an unbounded subset of `ℕ` preserves unboundedness. -/
theorem IsUnboundedNatSet.mono {U V : Set ℕ} (hUV : U ⊆ V) (hU : IsUnboundedNatSet U) :
    IsUnboundedNatSet V :=
  fun n ↦ let ⟨m, hnm, hm⟩ := hU n; ⟨m, hnm, hUV hm⟩

/-- The range of any strictly monotone sequence `s : ℕ → ℕ` is an unbounded subset of `ℕ`. -/
theorem strictMono_isUnboundedNatSet_range {s : ℕ → ℕ} (hs : StrictMono s) :
    IsUnboundedNatSet (Set.range s) :=
  fun n ↦ ⟨s (n + 1), Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hs.id_le (n + 1)), n + 1, rfl⟩

/-- Classical equivalence: a subset `U : Set ℕ` is unbounded if and only if `U` is infinite. -/
theorem isUnboundedNatSet_iff_infinite {U : Set ℕ} :
    IsUnboundedNatSet U ↔ U.Infinite := by
  rw [isUnboundedNatSet_iff, Set.infinite_iff_exists_gt]
  exact forall_congr' fun n ↦ ⟨fun ⟨m, hnm, hm⟩ ↦ ⟨m, hm, hnm⟩, fun ⟨m, hm, hnm⟩ ↦ ⟨m, hnm, hm⟩⟩

/-- A family `α : Fin k → U → ℕ` defined on `U : Set ℕ` is *good on* `I : Set ℕ` if `I ⊆ U` and
`α m ⟨i, _⟩ ≤ α m ⟨j, _⟩` for all `i, j ∈ I` with `i < j` and all `m : Fin k`. -/
def IsGoodOnSubdomain {k : ℕ} {U : Set ℕ} (α : Fin k → U → ℕ) (I : Set ℕ) : Prop :=
  ∃ hIU : I ⊆ U,
    ∀ (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I),
      i < j → ∀ m : Fin k, α m ⟨i, hIU hi⟩ ≤ α m ⟨j, hIU hj⟩

/-- Definitional unfolding of `Papers.arxiv_2204_11298.IsGoodOnSubdomain`. -/
theorem isGoodOnSubdomain_def {k : ℕ} {U : Set ℕ} (α : Fin k → U → ℕ) (I : Set ℕ) :
    IsGoodOnSubdomain α I =
      (∃ hIU : I ⊆ U,
        ∀ (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I),
          i < j → ∀ m : Fin k, α m ⟨i, hIU hi⟩ ≤ α m ⟨j, hIU hj⟩) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2204_11298.IsGoodOnSubdomain`. -/
@[simp, grind =]
theorem isGoodOnSubdomain_iff {k : ℕ} {U : Set ℕ} {α : Fin k → U → ℕ} {I : Set ℕ} :
    IsGoodOnSubdomain α I ↔
      ∃ hIU : I ⊆ U,
        ∀ (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I),
          i < j → ∀ m : Fin k, α m ⟨i, hIU hi⟩ ≤ α m ⟨j, hIU hj⟩ :=
  Iff.rfl

/-- Inclusion `I ⊆ U` extracted from `Papers.arxiv_2204_11298.IsGoodOnSubdomain`. -/
theorem IsGoodOnSubdomain.subset {k : ℕ} {U : Set ℕ} {α : Fin k → U → ℕ} {I : Set ℕ}
    (h : IsGoodOnSubdomain α I) : I ⊆ U :=
  h.1

/-- Coordinatewise inequality along `I` extracted from
`Papers.arxiv_2204_11298.IsGoodOnSubdomain`. -/
theorem IsGoodOnSubdomain.le {k : ℕ} {U : Set ℕ} {α : Fin k → U → ℕ} {I : Set ℕ}
    (h : IsGoodOnSubdomain α I) {i : ℕ} (hi : i ∈ I) {j : ℕ} (hj : j ∈ I) (hij : i < j)
    (m : Fin k) (hiU : i ∈ U := h.1 hi) (hjU : j ∈ U := h.1 hj) :
    α m ⟨i, hiU⟩ ≤ α m ⟨j, hjU⟩ :=
  h.2 i hi j hj hij m

/-- Subset heredity for `Papers.arxiv_2204_11298.IsGoodOnSubdomain`. -/
theorem IsGoodOnSubdomain.mono {k : ℕ} {U : Set ℕ} {α : Fin k → U → ℕ} {I J : Set ℕ}
    (hJI : J ⊆ I) (hI : IsGoodOnSubdomain α I) : IsGoodOnSubdomain α J :=
  ⟨Set.Subset.trans hJI hI.1, fun i hi j hj hij m ↦ hI.2 i (hJI hi) j (hJI hj) hij m⟩

/-- Restricting a family `α : Fin k → ℕ → ℕ` to `U : Set ℕ` is good on `I` if and only if
`I ⊆ U` and `α` is good on `I`. -/
theorem isGoodOnSubdomain_restrict_iff {k : ℕ} {U : Set ℕ} {α : Fin k → ℕ → ℕ} {I : Set ℕ} :
    IsGoodOnSubdomain (fun m (u : U) ↦ α m u.1) I ↔ I ⊆ U ∧ IsGoodOn α I := by
  rw [isGoodOnSubdomain_iff, isGoodOn_iff]
  exact ⟨fun ⟨hIU, h⟩ ↦ ⟨hIU, fun i hi j hj hij m ↦ h i hi j hj hij m⟩,
    fun ⟨hIU, h⟩ ↦ ⟨hIU, fun i hi j hj hij m ↦ h hi hj hij m⟩⟩

end UnboundedSetsAndSubdomains

section DicksonStatements

/-- Finite Dickson's lemma `\mathrm{DL}(k, l)`: for every family `α : Fin k → ℕ → ℕ` of `k`
sequences of natural numbers, there exists a strictly monotone chain `idx : Fin l → ℕ` of length
`l` such that `α` is good on `Set.range idx`. -/
def DicksonFinite (k l : ℕ) : Prop :=
  ∀ α : Fin k → ℕ → ℕ, ∃ idx : Fin l → ℕ, StrictMono idx ∧ IsGoodOn α (Set.range idx)

/-- Definitional unfolding of `Papers.arxiv_2204_11298.DicksonFinite`. -/
theorem dicksonFinite_def (k l : ℕ) :
    DicksonFinite k l =
      (∀ α : Fin k → ℕ → ℕ, ∃ idx : Fin l → ℕ, StrictMono idx ∧ IsGoodOn α (Set.range idx)) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2204_11298.DicksonFinite`. -/
@[simp, grind =]
theorem dicksonFinite_iff {k l : ℕ} :
    DicksonFinite k l ↔
      ∀ α : Fin k → ℕ → ℕ, ∃ idx : Fin l → ℕ, StrictMono idx ∧ IsGoodOn α (Set.range idx) :=
  Iff.rfl

/-- Equivalence of `Papers.arxiv_2204_11298.DicksonFinite` with existence of a good chain
`idx : Fin l → ℕ`. -/
theorem dicksonFinite_iff_isGoodChain {k l : ℕ} :
    DicksonFinite k l ↔ ∀ α : Fin k → ℕ → ℕ, ∃ idx : Fin l → ℕ, IsGoodChain α idx := by
  simp only [dicksonFinite_iff, isGoodChain_iff_isGoodOn_range]

/-- Equivalence of `Papers.arxiv_2204_11298.DicksonFinite` with existence of a finite subset
`I : Finset ℕ` of cardinality `l` on which `α` is good. -/
theorem dicksonFinite_iff_finset {k l : ℕ} :
    DicksonFinite k l ↔
      ∀ α : Fin k → ℕ → ℕ, ∃ I : Finset ℕ, I.card = l ∧ IsGoodOn α (I : Set ℕ) := by
  rw [dicksonFinite_iff]
  refine forall_congr' fun α ↦ ⟨?_, ?_⟩
  · rintro ⟨idx, hmono, hgood⟩
    refine ⟨Finset.univ.map ⟨idx, hmono.injective⟩, ?_, ?_⟩
    · simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    · simpa only [Finset.coe_map, Finset.coe_univ, Set.image_univ,
        Function.Embedding.coeFn_mk] using hgood
  · rintro ⟨I, hcard, hgood⟩
    refine ⟨I.orderEmbOfFin hcard, (I.orderEmbOfFin hcard).strictMono, ?_⟩
    rwa [Finset.range_orderEmbOfFin I hcard]

/-- Infinite Dickson's lemma `\mathrm{DL}(k, \infty)`: for every family `α : Fin k → ℕ → ℕ` of `k`
sequences of natural numbers, there exists a strictly monotone sequence `idx : ℕ → ℕ` such that
`α` is good on `Set.range idx`. -/
def DicksonInfinite (k : ℕ) : Prop :=
  ∀ α : Fin k → ℕ → ℕ, ∃ idx : ℕ → ℕ, StrictMono idx ∧ IsGoodOn α (Set.range idx)

/-- Definitional unfolding of `Papers.arxiv_2204_11298.DicksonInfinite`. -/
theorem dicksonInfinite_def (k : ℕ) :
    DicksonInfinite k =
      (∀ α : Fin k → ℕ → ℕ, ∃ idx : ℕ → ℕ, StrictMono idx ∧ IsGoodOn α (Set.range idx)) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2204_11298.DicksonInfinite`. -/
@[simp, grind =]
theorem dicksonInfinite_iff {k : ℕ} :
    DicksonInfinite k ↔
      ∀ α : Fin k → ℕ → ℕ, ∃ idx : ℕ → ℕ, StrictMono idx ∧ IsGoodOn α (Set.range idx) :=
  Iff.rfl

/-- Along a strictly monotone sequence `idx : ℕ → ℕ`, goodness of `α` on `Set.range idx` is
equivalent to coordinatewise monotonicity `r ≤ s → α m (idx r) ≤ α m (idx s)`. -/
theorem isGoodOn_range_nat_iff {k : ℕ} {α : Fin k → ℕ → ℕ} {idx : ℕ → ℕ} (hmono : StrictMono idx) :
    IsGoodOn α (Set.range idx) ↔ ∀ r s : ℕ, r ≤ s → ∀ m : Fin k, α m (idx r) ≤ α m (idx s) := by
  rw [isGoodOn_iff]
  constructor
  · intro hgood r s hrs m
    rcases Nat.eq_or_lt_of_le hrs with rfl | hlt
    · exact le_rfl
    · exact hgood ⟨r, rfl⟩ ⟨s, rfl⟩ (hmono hlt) m
  · rintro hle _ ⟨r, rfl⟩ _ ⟨s, rfl⟩ hij m
    exact hle r s (Nat.le_of_lt (hmono.lt_iff_lt.mp hij)) m

/-- Equivalence of `Papers.arxiv_2204_11298.DicksonInfinite` with coordinatewise monotonicity
along an infinite strictly monotone index sequence. -/
theorem dicksonInfinite_iff_forall_le {k : ℕ} :
    DicksonInfinite k ↔
      ∀ α : Fin k → ℕ → ℕ, ∃ idx : ℕ → ℕ,
        StrictMono idx ∧ ∀ r s : ℕ, r ≤ s → ∀ m : Fin k, α m (idx r) ≤ α m (idx s) := by
  rw [dicksonInfinite_iff]
  refine forall_congr' fun α ↦ exists_congr fun idx ↦ ?_
  exact and_congr_right fun hmono ↦ isGoodOn_range_nat_iff hmono

/-- Unbounded Dickson's lemma `\mathrm{DL}(k, U)`: for every unbounded subset `U : Set ℕ` and every
family `α : Fin k → U → ℕ`, there exists an unbounded subset `I ⊆ U` on which `α` is good. -/
def DicksonUnbounded (k : ℕ) : Prop :=
  ∀ (U : Set ℕ), IsUnboundedNatSet U → ∀ (α : Fin k → U → ℕ),
    ∃ I : Set ℕ, ∃ hIU : I ⊆ U, IsUnboundedNatSet I ∧
      ∀ (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I),
        i < j → ∀ m : Fin k, α m ⟨i, hIU hi⟩ ≤ α m ⟨j, hIU hj⟩

/-- Definitional unfolding of `Papers.arxiv_2204_11298.DicksonUnbounded`. -/
theorem dicksonUnbounded_def (k : ℕ) :
    DicksonUnbounded k =
      (∀ (U : Set ℕ), IsUnboundedNatSet U → ∀ (α : Fin k → U → ℕ),
        ∃ I : Set ℕ, ∃ hIU : I ⊆ U, IsUnboundedNatSet I ∧
          ∀ (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I),
            i < j → ∀ m : Fin k, α m ⟨i, hIU hi⟩ ≤ α m ⟨j, hIU hj⟩) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2204_11298.DicksonUnbounded`. -/
@[simp, grind =]
theorem dicksonUnbounded_iff {k : ℕ} :
    DicksonUnbounded k ↔
      ∀ (U : Set ℕ), IsUnboundedNatSet U → ∀ (α : Fin k → U → ℕ),
        ∃ I : Set ℕ, ∃ hIU : I ⊆ U, IsUnboundedNatSet I ∧
          ∀ (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I),
            i < j → ∀ m : Fin k, α m ⟨i, hIU hi⟩ ≤ α m ⟨j, hIU hj⟩ :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2204_11298.DicksonUnbounded` using
`Papers.arxiv_2204_11298.IsGoodOnSubdomain`. -/
theorem dicksonUnbounded_iff_isGoodOnSubdomain {k : ℕ} :
    DicksonUnbounded k ↔
      ∀ (U : Set ℕ), IsUnboundedNatSet U → ∀ (α : Fin k → U → ℕ),
        ∃ I : Set ℕ, IsUnboundedNatSet I ∧ IsGoodOnSubdomain α I := by
  rw [dicksonUnbounded_iff]
  refine forall_congr' fun U ↦ imp_congr_right fun _ ↦ forall_congr' fun α ↦
    exists_congr fun I ↦ ?_
  rw [isGoodOnSubdomain_iff]
  exact ⟨fun ⟨hIU, hI, hgood⟩ ↦ ⟨hI, hIU, hgood⟩, fun ⟨hI, hIU, hgood⟩ ↦ ⟨hIU, hI, hgood⟩⟩

/-- Equivalence between `Papers.arxiv_2204_11298.DicksonUnbounded` on subdomain functions
`Fin k → U → ℕ` and its formulation for total sequences `Fin k → ℕ → ℕ`. -/
theorem dicksonUnbounded_iff_nat {k : ℕ} :
    DicksonUnbounded k ↔
      ∀ (U : Set ℕ), IsUnboundedNatSet U → ∀ (α : Fin k → ℕ → ℕ),
        ∃ I : Set ℕ, I ⊆ U ∧ IsUnboundedNatSet I ∧ IsGoodOn α I := by
  rw [dicksonUnbounded_iff]
  constructor
  · intro h U hU α
    obtain ⟨I, hIU, hIunb, hgood⟩ := h U hU (fun m (u : U) ↦ α m u.1)
    exact ⟨I, hIU, hIunb, fun i hi j hj hij m ↦ hgood i hi j hj hij m⟩
  · intro h U hU α
    classical
    let α' : Fin k → ℕ → ℕ := fun m n ↦ if hn : n ∈ U then α m ⟨n, hn⟩ else 0
    obtain ⟨I, hIU, hIunb, hgood⟩ := h U hU α'
    refine ⟨I, hIU, hIunb, fun i hi j hj hij m ↦ ?_⟩
    have hle := hgood hi hj hij m
    simpa only [α', dite_eq_left (hIU hi), dite_eq_left (hIU hj)] using hle

end DicksonStatements

section FailureOfInfiniteCountDickson

/-- Explicit countable family of sequences `dlInfCounterexample : ℕ → ℕ → ℕ` witnessing the
failure of `\mathrm{DL}(\infty, 2)`: the `n`-th sequence represents
`(n + 1, n, …, 1, n + 2, n + 3, …)`. -/
def dlInfCounterexample (n i : ℕ) : ℕ :=
  if i ≤ n then n + 1 - i else i + 1

/-- Definitional unfolding of `Papers.arxiv_2204_11298.dlInfCounterexample`. -/
theorem dlInfCounterexample_def (n i : ℕ) :
    dlInfCounterexample n i = if i ≤ n then n + 1 - i else i + 1 :=
  rfl

/-- Evaluation of `Papers.arxiv_2204_11298.dlInfCounterexample` on the descending initial segment
`i ≤ n`. -/
@[simp, grind =]
theorem dlInfCounterexample_of_le {n i : ℕ} (h : i ≤ n) :
    dlInfCounterexample n i = n + 1 - i :=
  ite_eq_left h

/-- Evaluation of `Papers.arxiv_2204_11298.dlInfCounterexample` on the ascending tail `n < i`. -/
@[simp, grind =]
theorem dlInfCounterexample_of_lt {n i : ℕ} (h : n < i) :
    dlInfCounterexample n i = i + 1 :=
  ite_eq_right (Nat.not_le.mpr h)

/-- At index `0`, the `n`-th counterexample sequence takes value `n + 1`. -/
theorem dlInfCounterexample_zero (n : ℕ) : dlInfCounterexample n 0 = n + 1 := by
  rw [dlInfCounterexample_of_le (Nat.zero_le n), Nat.sub_zero]

/-- At index `n`, the `n`-th counterexample sequence reaches its minimum value `1`. -/
theorem dlInfCounterexample_self (n : ℕ) : dlInfCounterexample n n = 1 := by
  rw [dlInfCounterexample_of_le (Nat.le_refl n), Nat.add_sub_cancel_left]

/-- Whenever `i < j`, the `j`-th counterexample sequence satisfies
`1 < dlInfCounterexample j i`. -/
theorem one_lt_dlInfCounterexample_of_lt {i j : ℕ} (hij : i < j) :
    1 < dlInfCounterexample j i := by
  rw [dlInfCounterexample_of_le (Nat.le_of_lt hij)]
  omega

/-- No pair of indices `i < j` is simultaneously good for every sequence
`dlInfCounterexample n`. -/
theorem not_exists_goodPair_dlInfCounterexample :
    ¬ ∃ i j : ℕ, i < j ∧ ∀ n : ℕ, dlInfCounterexample n i ≤ dlInfCounterexample n j := by
  rintro ⟨i, j, hij, hle⟩
  have hgt : 1 < dlInfCounterexample j i := one_lt_dlInfCounterexample_of_lt hij
  have hj : dlInfCounterexample j i ≤ 1 := by
    have hj_step := hle j
    rwa [dlInfCounterexample_self] at hj_step
  exact Nat.not_lt.mpr hj hgt

/-- Failure of `\mathrm{DL}(\infty, 2)`: it is false that every countable family `α : ℕ → ℕ → ℕ`
of natural-number sequences admits a common good pair `i < j`. -/
theorem not_dicksonInfiniteCount_two :
    ¬ ∀ α : ℕ → ℕ → ℕ, ∃ i j : ℕ, i < j ∧ ∀ n : ℕ, α n i ≤ α n j :=
  fun h ↦ not_exists_goodPair_dlInfCounterexample (h dlInfCounterexample)

end FailureOfInfiniteCountDickson

section ColoringsAndPigeonhole

/-- Elements `a₁, a₂ : A` form a *monochromatic pair* under a coloring `χ : A → C` if
`χ a₁ = χ a₂`. -/
def IsMonochromaticPair {A C : Type*} (χ : A → C) (a₁ a₂ : A) : Prop :=
  χ a₁ = χ a₂

/-- Definitional unfolding of `Papers.arxiv_2204_11298.IsMonochromaticPair`. -/
theorem isMonochromaticPair_def {A C : Type*} (χ : A → C) (a₁ a₂ : A) :
    IsMonochromaticPair χ a₁ a₂ = (χ a₁ = χ a₂) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2204_11298.IsMonochromaticPair`. -/
@[simp, grind =]
theorem isMonochromaticPair_iff {A C : Type*} {χ : A → C} {a₁ a₂ : A} :
    IsMonochromaticPair χ a₁ a₂ ↔ χ a₁ = χ a₂ :=
  Iff.rfl

/-- Reflexivity of `Papers.arxiv_2204_11298.IsMonochromaticPair`. -/
theorem IsMonochromaticPair.refl {A C : Type*} (χ : A → C) (a : A) :
    IsMonochromaticPair χ a a :=
  rfl

/-- Symmetry of `Papers.arxiv_2204_11298.IsMonochromaticPair`. -/
theorem IsMonochromaticPair.symm {A C : Type*} {χ : A → C} {a₁ a₂ : A}
    (h : IsMonochromaticPair χ a₁ a₂) : IsMonochromaticPair χ a₂ a₁ :=
  Eq.symm h

/-- Transitivity of `Papers.arxiv_2204_11298.IsMonochromaticPair`. -/
theorem IsMonochromaticPair.trans {A C : Type*} {χ : A → C} {a₁ a₂ a₃ : A}
    (h₁₂ : IsMonochromaticPair χ a₁ a₂) (h₂₃ : IsMonochromaticPair χ a₂ a₃) :
    IsMonochromaticPair χ a₁ a₃ :=
  Eq.trans h₁₂ h₂₃

/-- A subset `B : Set A` is *monochromatic* under `χ : A → C` if every two elements of `B` have
the same color under `χ`. -/
def IsMonochromaticSet {A C : Type*} (χ : A → C) (B : Set A) : Prop :=
  ∀ ⦃a₁ : A⦄, a₁ ∈ B → ∀ ⦃a₂ : A⦄, a₂ ∈ B → χ a₁ = χ a₂

/-- Definitional unfolding of `Papers.arxiv_2204_11298.IsMonochromaticSet`. -/
theorem isMonochromaticSet_def {A C : Type*} (χ : A → C) (B : Set A) :
    IsMonochromaticSet χ B = (∀ ⦃a₁ : A⦄, a₁ ∈ B → ∀ ⦃a₂ : A⦄, a₂ ∈ B → χ a₁ = χ a₂) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2204_11298.IsMonochromaticSet`. -/
@[simp, grind =]
theorem isMonochromaticSet_iff {A C : Type*} {χ : A → C} {B : Set A} :
    IsMonochromaticSet χ B ↔ ∀ ⦃a₁ : A⦄, a₁ ∈ B → ∀ ⦃a₂ : A⦄, a₂ ∈ B → χ a₁ = χ a₂ :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2204_11298.IsMonochromaticSet` in terms of
`Papers.arxiv_2204_11298.IsMonochromaticPair`. -/
theorem isMonochromaticSet_iff_pair {A C : Type*} {χ : A → C} {B : Set A} :
    IsMonochromaticSet χ B ↔
      ∀ ⦃a₁ : A⦄, a₁ ∈ B → ∀ ⦃a₂ : A⦄, a₂ ∈ B → IsMonochromaticPair χ a₁ a₂ :=
  Iff.rfl

/-- Subset heredity of `Papers.arxiv_2204_11298.IsMonochromaticSet`. -/
theorem IsMonochromaticSet.mono {A C : Type*} {χ : A → C} {B₁ B₂ : Set A}
    (hB : B₂ ⊆ B₁) (h : IsMonochromaticSet χ B₁) : IsMonochromaticSet χ B₂ :=
  fun _ ha₁ _ ha₂ ↦ h (hB ha₁) (hB ha₂)

/-- The empty set is monochromatic under every coloring. -/
theorem isMonochromaticSet_empty {A C : Type*} (χ : A → C) :
    IsMonochromaticSet χ (∅ : Set A) :=
  fun _ ha ↦ False.elim ha

/-- Every singleton subset is monochromatic under every coloring. -/
theorem isMonochromaticSet_singleton {A C : Type*} (χ : A → C) (a : A) :
    IsMonochromaticSet χ ({a} : Set A) := by
  intro a₁ ha₁ a₂ ha₂
  rw [Set.mem_singleton_iff] at ha₁ ha₂
  rw [ha₁, ha₂]

/-- The range of `f : I → A` is monochromatic under `χ` if and only if `χ (f r) = χ (f s)` for all
`r, s : I`. -/
theorem isMonochromaticSet_range_iff {I A C : Type*} {χ : A → C} {f : I → A} :
    IsMonochromaticSet χ (Set.range f) ↔ ∀ r s : I, χ (f r) = χ (f s) := by
  rw [isMonochromaticSet_iff]
  refine ⟨fun h r s ↦ h ⟨r, rfl⟩ ⟨s, rfl⟩, ?_⟩
  rintro h _ ⟨r, rfl⟩ _ ⟨s, rfl⟩
  exact h r s

/-- Finite pigeonhole principle `\mathrm{PH}(c, m, l)` on finite sequences in `A`: every
`c`-coloring of a length-`m` sequence `α : Fin m → A` admits a strictly monotone monochromatic
subsequence of length `l`. -/
def PigeonholeFiniteOnSeq (A : Type*) (c m l : ℕ) : Prop :=
  ∀ (α : Fin m → A) (χ : A → Fin c),
    ∃ idx : Fin l → Fin m, StrictMono idx ∧ ∀ r s : Fin l, χ (α (idx r)) = χ (α (idx s))

/-- Definitional unfolding of `Papers.arxiv_2204_11298.PigeonholeFiniteOnSeq`. -/
theorem pigeonholeFiniteOnSeq_def (A : Type*) (c m l : ℕ) :
    PigeonholeFiniteOnSeq A c m l =
      (∀ (α : Fin m → A) (χ : A → Fin c),
        ∃ idx : Fin l → Fin m, StrictMono idx ∧ ∀ r s : Fin l, χ (α (idx r)) = χ (α (idx s))) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2204_11298.PigeonholeFiniteOnSeq`. -/
@[simp, grind =]
theorem pigeonholeFiniteOnSeq_iff {A : Type*} {c m l : ℕ} :
    PigeonholeFiniteOnSeq A c m l ↔
      ∀ (α : Fin m → A) (χ : A → Fin c),
        ∃ idx : Fin l → Fin m, StrictMono idx ∧ ∀ r s : Fin l, χ (α (idx r)) = χ (α (idx s)) :=
  Iff.rfl

/-- Reformulation of `Papers.arxiv_2204_11298.PigeonholeFiniteOnSeq` via
`Papers.arxiv_2204_11298.IsMonochromaticSet` on `Set.range (α ∘ idx)`. -/
theorem pigeonholeFiniteOnSeq_iff_monochromaticSet {A : Type*} {c m l : ℕ} :
    PigeonholeFiniteOnSeq A c m l ↔
      ∀ (α : Fin m → A) (χ : A → Fin c),
        ∃ idx : Fin l → Fin m, StrictMono idx ∧ IsMonochromaticSet χ (Set.range (α ∘ idx)) := by
  simp only [pigeonholeFiniteOnSeq_iff, isMonochromaticSet_range_iff, Function.comp_apply]

/-- Pigeonhole principle `\mathrm{PH}(c, \mathbb{N}, l)` on infinite sequences in `A`: every
`c`-coloring of `α : ℕ → A` admits a strictly monotone monochromatic subsequence of finite length
`l`. -/
def PigeonholeInfSeqFinite (A : Type*) (c l : ℕ) : Prop :=
  ∀ (α : ℕ → A) (χ : A → Fin c),
    ∃ idx : Fin l → ℕ, StrictMono idx ∧ ∀ r s : Fin l, χ (α (idx r)) = χ (α (idx s))

/-- Definitional unfolding of `Papers.arxiv_2204_11298.PigeonholeInfSeqFinite`. -/
theorem pigeonholeInfSeqFinite_def (A : Type*) (c l : ℕ) :
    PigeonholeInfSeqFinite A c l =
      (∀ (α : ℕ → A) (χ : A → Fin c),
        ∃ idx : Fin l → ℕ, StrictMono idx ∧ ∀ r s : Fin l, χ (α (idx r)) = χ (α (idx s))) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2204_11298.PigeonholeInfSeqFinite`. -/
@[simp, grind =]
theorem pigeonholeInfSeqFinite_iff {A : Type*} {c l : ℕ} :
    PigeonholeInfSeqFinite A c l ↔
      ∀ (α : ℕ → A) (χ : A → Fin c),
        ∃ idx : Fin l → ℕ, StrictMono idx ∧ ∀ r s : Fin l, χ (α (idx r)) = χ (α (idx s)) :=
  Iff.rfl

/-- Reformulation of `Papers.arxiv_2204_11298.PigeonholeInfSeqFinite` via
`Papers.arxiv_2204_11298.IsMonochromaticSet` on `Set.range (α ∘ idx)`. -/
theorem pigeonholeInfSeqFinite_iff_monochromaticSet {A : Type*} {c l : ℕ} :
    PigeonholeInfSeqFinite A c l ↔
      ∀ (α : ℕ → A) (χ : A → Fin c),
        ∃ idx : Fin l → ℕ, StrictMono idx ∧ IsMonochromaticSet χ (Set.range (α ∘ idx)) := by
  simp only [pigeonholeInfSeqFinite_iff, isMonochromaticSet_range_iff, Function.comp_apply]

/-- Specialization of `\mathrm{PH}(c, \mathbb{N}, l)` to sequences `α : ℕ → ℕ`. -/
abbrev PigeonholeNatFinite (c l : ℕ) : Prop :=
  PigeonholeInfSeqFinite ℕ c l

/-- Definitional unfolding of `Papers.arxiv_2204_11298.PigeonholeNatFinite`. -/
theorem pigeonholeNatFinite_def (c l : ℕ) :
    PigeonholeNatFinite c l = PigeonholeInfSeqFinite ℕ c l :=
  rfl

/-- Explicit quantifier expansion of `Papers.arxiv_2204_11298.PigeonholeNatFinite`. -/
theorem pigeonholeNatFinite_iff {c l : ℕ} :
    PigeonholeNatFinite c l ↔
      ∀ (α : ℕ → ℕ) (χ : ℕ → Fin c),
        ∃ idx : Fin l → ℕ, StrictMono idx ∧ ∀ r s : Fin l, χ (α (idx r)) = χ (α (idx s)) :=
  Iff.rfl

/-- Infinite pigeonhole principle `\mathrm{PH}(c, \mathbb{N}, \mathbb{N})` on infinite sequences
in `A` (Stolzenberg's principle for `c = 2`): every `c`-coloring of `α : ℕ → A` admits an infinite
strictly monotone monochromatic subsequence. -/
def PigeonholeInfSeqInf (A : Type*) (c : ℕ) : Prop :=
  ∀ (α : ℕ → A) (χ : A → Fin c),
    ∃ idx : ℕ → ℕ, StrictMono idx ∧ ∀ r s : ℕ, χ (α (idx r)) = χ (α (idx s))

/-- Definitional unfolding of `Papers.arxiv_2204_11298.PigeonholeInfSeqInf`. -/
theorem pigeonholeInfSeqInf_def (A : Type*) (c : ℕ) :
    PigeonholeInfSeqInf A c =
      (∀ (α : ℕ → A) (χ : A → Fin c),
        ∃ idx : ℕ → ℕ, StrictMono idx ∧ ∀ r s : ℕ, χ (α (idx r)) = χ (α (idx s))) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2204_11298.PigeonholeInfSeqInf`. -/
@[simp, grind =]
theorem pigeonholeInfSeqInf_iff {A : Type*} {c : ℕ} :
    PigeonholeInfSeqInf A c ↔
      ∀ (α : ℕ → A) (χ : A → Fin c),
        ∃ idx : ℕ → ℕ, StrictMono idx ∧ ∀ r s : ℕ, χ (α (idx r)) = χ (α (idx s)) :=
  Iff.rfl

/-- Reformulation of `Papers.arxiv_2204_11298.PigeonholeInfSeqInf` via
`Papers.arxiv_2204_11298.IsMonochromaticSet` on `Set.range (α ∘ idx)`. -/
theorem pigeonholeInfSeqInf_iff_monochromaticSet {A : Type*} {c : ℕ} :
    PigeonholeInfSeqInf A c ↔
      ∀ (α : ℕ → A) (χ : A → Fin c),
        ∃ idx : ℕ → ℕ, StrictMono idx ∧ IsMonochromaticSet χ (Set.range (α ∘ idx)) := by
  simp only [pigeonholeInfSeqInf_iff, isMonochromaticSet_range_iff, Function.comp_apply]

/-- Specialization of `\mathrm{PH}(c, \mathbb{N}, \mathbb{N})` to sequences `α : ℕ → ℕ`. -/
abbrev PigeonholeNatInf (c : ℕ) : Prop :=
  PigeonholeInfSeqInf ℕ c

/-- Definitional unfolding of `Papers.arxiv_2204_11298.PigeonholeNatInf`. -/
theorem pigeonholeNatInf_def (c : ℕ) :
    PigeonholeNatInf c = PigeonholeInfSeqInf ℕ c :=
  rfl

/-- Explicit quantifier expansion of `Papers.arxiv_2204_11298.PigeonholeNatInf`. -/
theorem pigeonholeNatInf_iff {c : ℕ} :
    PigeonholeNatInf c ↔
      ∀ (α : ℕ → ℕ) (χ : ℕ → Fin c),
        ∃ idx : ℕ → ℕ, StrictMono idx ∧ ∀ r s : ℕ, χ (α (idx r)) = χ (α (idx s)) :=
  Iff.rfl

end ColoringsAndPigeonhole

section PeaksAndOmniscience

/-- An index `i : ℕ` is a *peak* for a sequence `α : ℕ → ℕ` (`\mathrm{Peak}_\alpha(i)`) if
`α n < α i` for every index `n > i`. -/
def IsPeak (α : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ n : ℕ, i < n → α n < α i

/-- Definitional unfolding of `Papers.arxiv_2204_11298.IsPeak`. -/
theorem isPeak_def (α : ℕ → ℕ) (i : ℕ) :
    IsPeak α i = (∀ n : ℕ, i < n → α n < α i) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2204_11298.IsPeak`. -/
@[simp, grind =]
theorem isPeak_iff {α : ℕ → ℕ} {i : ℕ} :
    IsPeak α i ↔ ∀ n : ℕ, i < n → α n < α i :=
  Iff.rfl

/-- An index `i` is a peak of the `d`-shifted tail `n ↦ α (d + n)` if and only if `d + i` is a
peak of `α`. -/
theorem isPeak_shift_iff {α : ℕ → ℕ} {d i : ℕ} :
    IsPeak (fun n ↦ α (d + n)) i ↔ IsPeak α (d + i) := by
  rw [isPeak_iff, isPeak_iff]
  constructor
  · intro h m hm
    have hm_eq : d + (m - d) = m := Nat.add_sub_of_le (by omega)
    have hlt : i < m - d := by omega
    simpa only [hm_eq] using h (m - d) hlt
  · exact fun h n hn ↦ h (d + n) (Nat.add_lt_add_left hn d)

/-- No index `i` with `α i = 0` can be a peak for `α : ℕ → ℕ`. -/
theorem not_isPeak_of_eq_zero {α : ℕ → ℕ} {i : ℕ} (h0 : α i = 0) : ¬ IsPeak α i := by
  intro h
  have hlt := h (i + 1) (Nat.lt_succ_self i)
  omega

/-- Concrete negative benchmark: no index is a peak for the identity sequence `id : ℕ → ℕ`. -/
theorem not_isPeak_id (i : ℕ) : ¬ IsPeak (id : ℕ → ℕ) i := by
  intro h
  exact Nat.lt_asymm (Nat.lt_succ_self i) (h (i + 1) (Nat.lt_succ_self i))

/-- Concrete positive benchmark: a spike sequence taking value `c > 0` at `i` and `0` elsewhere has
a peak at `i`. -/
theorem isPeak_singleSpike {c : ℕ} (hc : 0 < c) (i : ℕ) :
    IsPeak (fun n : ℕ ↦ if n = i then c else 0) i := by
  intro n hin
  have hne : n ≠ i := Nat.ne_of_gt hin
  dsimp only
  rw [ite_eq_right hne, ite_eq_left rfl]
  exact hc

/-- Concrete sharpness benchmark: for `j < i` and `c > 0`, the spike sequence at `i` does not have
a peak at `j`. -/
theorem not_isPeak_singleSpike_of_lt {c j i : ℕ} (hji : j < i) :
    ¬ IsPeak (fun n : ℕ ↦ if n = i then c else 0) j :=
  not_isPeak_of_eq_zero (ite_eq_right (Nat.ne_of_lt hji))

/-- The *limited principle of omniscience* (`\mathrm{LPO}`): for every binary sequence
`α : ℕ → Fin 2`, either there exists `n : ℕ` with `α n = 1` or `α n = 0` for all `n : ℕ`. -/
def LimitedPrincipleOfOmniscience : Prop :=
  ∀ α : ℕ → Fin 2, (∃ n : ℕ, α n = 1) ∨ (∀ n : ℕ, α n = 0)

/-- Definitional unfolding of `Papers.arxiv_2204_11298.LimitedPrincipleOfOmniscience`. -/
theorem limitedPrincipleOfOmniscience_def :
    LimitedPrincipleOfOmniscience =
      (∀ α : ℕ → Fin 2, (∃ n : ℕ, α n = 1) ∨ (∀ n : ℕ, α n = 0)) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2204_11298.LimitedPrincipleOfOmniscience`. -/
@[simp, grind =]
theorem limitedPrincipleOfOmniscience_iff :
    LimitedPrincipleOfOmniscience ↔
      ∀ α : ℕ → Fin 2, (∃ n : ℕ, α n = 1) ∨ (∀ n : ℕ, α n = 0) :=
  Iff.rfl

/-- Constructive equivalence of `\mathrm{LPO}` with the dual `0`/`1`-swapped formulation
`∀ α : ℕ → Fin 2, (∃ n, α n = 0) ∨ (∀ n, α n = 1)`. -/
theorem limitedPrincipleOfOmniscience_iff_exists_eq_zero :
    LimitedPrincipleOfOmniscience ↔
      ∀ α : ℕ → Fin 2, (∃ n : ℕ, α n = 0) ∨ (∀ n : ℕ, α n = 1) := by
  rw [limitedPrincipleOfOmniscience_iff]
  let flip : Fin 2 → Fin 2 := fun x ↦ if x = 0 then 1 else 0
  have hflip_zero : ∀ x : Fin 2, flip x = 1 ↔ x = 0 := by decide
  have hflip_one : ∀ x : Fin 2, flip x = 0 ↔ x = 1 := by decide
  constructor
  · intro h α
    rcases h (fun n ↦ flip (α n)) with ⟨n, hn⟩ | hall
    · exact Or.inl ⟨n, (hflip_zero (α n)).mp hn⟩
    · exact Or.inr fun n ↦ (hflip_one (α n)).mp (hall n)
  · intro h α
    rcases h (fun n ↦ flip (α n)) with ⟨n, hn⟩ | hall
    · exact Or.inl ⟨n, (hflip_one (α n)).mp hn⟩
    · exact Or.inr fun n ↦ (hflip_zero (α n)).mp (hall n)

end PeaksAndOmniscience

section ConstructiveWitnesses

/-- A chain `idx : Fin l → ℕ` is a *bounded good chain* with bound `bound : ℕ` for
`α : Fin k → ℕ → ℕ` if `idx` is a good chain for `α` and every selected index satisfies
`idx r ≤ bound`. -/
def IsBoundedGoodChain {k l : ℕ} (α : Fin k → ℕ → ℕ) (bound : ℕ) (idx : Fin l → ℕ) : Prop :=
  IsGoodChain α idx ∧ ∀ r : Fin l, idx r ≤ bound

/-- Definitional unfolding of `Papers.arxiv_2204_11298.IsBoundedGoodChain`. -/
theorem isBoundedGoodChain_def {k l : ℕ} (α : Fin k → ℕ → ℕ) (bound : ℕ) (idx : Fin l → ℕ) :
    IsBoundedGoodChain α bound idx = (IsGoodChain α idx ∧ ∀ r : Fin l, idx r ≤ bound) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2204_11298.IsBoundedGoodChain`. -/
@[simp, grind =]
theorem isBoundedGoodChain_iff {k l : ℕ} {α : Fin k → ℕ → ℕ} {bound : ℕ} {idx : Fin l → ℕ} :
    IsBoundedGoodChain α bound idx ↔ IsGoodChain α idx ∧ ∀ r : Fin l, idx r ≤ bound :=
  Iff.rfl

/-- Underlying good chain of a bounded good chain. -/
theorem IsBoundedGoodChain.isGoodChain {k l : ℕ} {α : Fin k → ℕ → ℕ} {bound : ℕ}
    {idx : Fin l → ℕ} (h : IsBoundedGoodChain α bound idx) : IsGoodChain α idx :=
  h.1

/-- Upper bound on each index in a bounded good chain. -/
theorem IsBoundedGoodChain.idx_le {k l : ℕ} {α : Fin k → ℕ → ℕ} {bound : ℕ}
    {idx : Fin l → ℕ} (h : IsBoundedGoodChain α bound idx) (r : Fin l) : idx r ≤ bound :=
  h.2 r

/-- Weakening the upper bound preserves `Papers.arxiv_2204_11298.IsBoundedGoodChain`. -/
theorem IsBoundedGoodChain.mono_bound {k l : ℕ} {α : Fin k → ℕ → ℕ} {b₁ b₂ : ℕ}
    {idx : Fin l → ℕ} (hb : b₁ ≤ b₂) (h : IsBoundedGoodChain α b₁ idx) :
    IsBoundedGoodChain α b₂ idx :=
  ⟨h.1, fun r ↦ Nat.le_trans (h.2 r) hb⟩

/-- Constructive `Type`-valued witness for the strong finite case `\mathrm{DL}^*(k, l)` of
Dickson's lemma on `α : Fin k → ℕ → ℕ`, pairing an explicit upper bound `bound : ℕ` and an index
chain `idx : Fin l → ℕ` with the proof that `idx` is a `bound`-bounded good chain for `α`. -/
def StrongDicksonWitness {k l : ℕ} (α : Fin k → ℕ → ℕ) : Type :=
  { w : ℕ × (Fin l → ℕ) // IsBoundedGoodChain α w.1 w.2 }

/-- Definitional unfolding of `Papers.arxiv_2204_11298.StrongDicksonWitness`. -/
theorem strongDicksonWitness_def {k l : ℕ} (α : Fin k → ℕ → ℕ) :
    StrongDicksonWitness (l := l) α = { w : ℕ × (Fin l → ℕ) // IsBoundedGoodChain α w.1 w.2 } :=
  rfl

/-- Extracted upper bound `M` from a `StrongDicksonWitness`. -/
def StrongDicksonWitness.bound {k l : ℕ} {α : Fin k → ℕ → ℕ}
    (w : StrongDicksonWitness (l := l) α) : ℕ :=
  w.1.1

/-- Definitional unfolding of `Papers.arxiv_2204_11298.StrongDicksonWitness.bound`. -/
theorem StrongDicksonWitness.bound_def {k l : ℕ} {α : Fin k → ℕ → ℕ}
    (w : StrongDicksonWitness (l := l) α) : w.bound = w.1.1 :=
  rfl

/-- Extracted index chain `idx : Fin l → ℕ` from a `StrongDicksonWitness`. -/
def StrongDicksonWitness.idx {k l : ℕ} {α : Fin k → ℕ → ℕ}
    (w : StrongDicksonWitness (l := l) α) : Fin l → ℕ :=
  w.1.2

/-- Definitional unfolding of `Papers.arxiv_2204_11298.StrongDicksonWitness.idx`. -/
theorem StrongDicksonWitness.idx_def {k l : ℕ} {α : Fin k → ℕ → ℕ}
    (w : StrongDicksonWitness (l := l) α) : w.idx = w.1.2 :=
  rfl

/-- Constructor building a `StrongDicksonWitness` from `bound`, `idx`, `IsGoodChain α idx`, and
`∀ r, idx r ≤ bound`. -/
def StrongDicksonWitness.mk' {k l : ℕ} {α : Fin k → ℕ → ℕ} (bound : ℕ) (idx : Fin l → ℕ)
    (hgood : IsGoodChain α idx) (hle : ∀ r : Fin l, idx r ≤ bound) :
    StrongDicksonWitness (l := l) α :=
  ⟨(bound, idx), hgood, hle⟩

/-- Definitional unfolding of `Papers.arxiv_2204_11298.StrongDicksonWitness.mk'`. -/
theorem StrongDicksonWitness.mk'_def {k l : ℕ} {α : Fin k → ℕ → ℕ} (bound : ℕ) (idx : Fin l → ℕ)
    (hgood : IsGoodChain α idx) (hle : ∀ r : Fin l, idx r ≤ bound) :
    StrongDicksonWitness.mk' bound idx hgood hle = ⟨(bound, idx), hgood, hle⟩ :=
  rfl

/-- Projected bound of `StrongDicksonWitness.mk'`. -/
@[simp, grind =]
theorem StrongDicksonWitness.bound_mk' {k l : ℕ} {α : Fin k → ℕ → ℕ} (bound : ℕ)
    (idx : Fin l → ℕ) (hgood : IsGoodChain α idx) (hle : ∀ r : Fin l, idx r ≤ bound) :
    (StrongDicksonWitness.mk' bound idx hgood hle).bound = bound :=
  rfl

/-- Projected chain of `StrongDicksonWitness.mk'`. -/
@[simp, grind =]
theorem StrongDicksonWitness.idx_mk' {k l : ℕ} {α : Fin k → ℕ → ℕ} (bound : ℕ)
    (idx : Fin l → ℕ) (hgood : IsGoodChain α idx) (hle : ∀ r : Fin l, idx r ≤ bound) :
    (StrongDicksonWitness.mk' bound idx hgood hle).idx = idx :=
  rfl

/-- Bounded good chain certificate carried by a `StrongDicksonWitness`. -/
theorem StrongDicksonWitness.isBoundedGoodChain {k l : ℕ} {α : Fin k → ℕ → ℕ}
    (w : StrongDicksonWitness (l := l) α) : IsBoundedGoodChain α w.bound w.idx :=
  w.2

/-- Good chain certificate carried by a `StrongDicksonWitness`. -/
theorem StrongDicksonWitness.isGoodChain {k l : ℕ} {α : Fin k → ℕ → ℕ}
    (w : StrongDicksonWitness (l := l) α) : IsGoodChain α w.idx :=
  w.2.1

/-- Strict monotonicity of `w.idx` for `w : StrongDicksonWitness α`. -/
theorem StrongDicksonWitness.strictMono_idx {k l : ℕ} {α : Fin k → ℕ → ℕ}
    (w : StrongDicksonWitness (l := l) α) : StrictMono w.idx :=
  w.2.1.1

/-- Index upper bound `w.idx r ≤ w.bound` for `w : StrongDicksonWitness α`. -/
theorem StrongDicksonWitness.idx_le_bound {k l : ℕ} {α : Fin k → ℕ → ℕ}
    (w : StrongDicksonWitness (l := l) α) (r : Fin l) : w.idx r ≤ w.bound :=
  w.2.2 r

/-- Coordinatewise monotonicity `α m (w.idx r) ≤ α m (w.idx s)` for `r ≤ s`. -/
theorem StrongDicksonWitness.good_idx {k l : ℕ} {α : Fin k → ℕ → ℕ}
    (w : StrongDicksonWitness (l := l) α) {r s : Fin l} (hrs : r ≤ s) (m : Fin k) :
    α m (w.idx r) ≤ α m (w.idx s) :=
  w.2.1.2 r s hrs m

/-- Goodness of `α` on `Set.range w.idx` for `w : StrongDicksonWitness α`. -/
theorem StrongDicksonWitness.isGoodOn_range {k l : ℕ} {α : Fin k → ℕ → ℕ}
    (w : StrongDicksonWitness (l := l) α) : IsGoodOn α (Set.range w.idx) :=
  (isGoodChain_iff_isGoodOn_range.mp w.isGoodChain).2

/-- Constructive witness-erasure bridge: a family of `StrongDicksonWitness` values for all
`α : Fin k → ℕ → ℕ` yields `DicksonFinite k l` without `Classical.choice`. -/
theorem DicksonFinite.of_strong {k l : ℕ}
    (F : ∀ α : Fin k → ℕ → ℕ, StrongDicksonWitness (l := l) α) : DicksonFinite k l :=
  fun α ↦ ⟨(F α).idx, (F α).strictMono_idx, (F α).isGoodOn_range⟩

/-- Concrete computable length-`2` `StrongDicksonWitness` on coordinatewise monotone sequences
`(fun _ n ↦ n)` with optimal bound `1`. -/
def StrongDicksonWitness.idTwo (k : ℕ) :
    StrongDicksonWitness (k := k) (l := 2) (fun _ n ↦ n) :=
  StrongDicksonWitness.mk' 1 Fin.val ⟨fun _ _ hab ↦ hab, fun _ _ hrs _ ↦ hrs⟩
    (fun r ↦ Nat.le_of_lt_succ r.2)

/-- Evaluation of the bound of `StrongDicksonWitness.idTwo`. -/
@[simp]
theorem StrongDicksonWitness.bound_idTwo (k : ℕ) :
    (StrongDicksonWitness.idTwo k).bound = 1 :=
  rfl

/-- Finite-depth adaptive prefix query tree reading values of an infinite sequence `ℕ → X` at
explicitly specified indices and terminating with an upper bound `bound : ℕ` and output
`out : Y`. -/
inductive PrefixSearch (X Y : Type) : Type
  | done (bound : ℕ) (out : Y) : PrefixSearch X Y
  | query (pos : ℕ) (next : X → PrefixSearch X Y) : PrefixSearch X Y

/-- Evaluates a `PrefixSearch X Y` decision tree on an input sequence `f : ℕ → X`, returning the
reported prefix bound and output pair `ℕ × Y`. -/
def PrefixSearch.eval {X Y : Type} : PrefixSearch X Y → (ℕ → X) → ℕ × Y
  | .done bound out, _ => (bound, out)
  | .query pos next, f => (next (f pos)).eval f

/-- Evaluation of a terminal `PrefixSearch.done` node. -/
@[simp, grind =]
theorem PrefixSearch.eval_done {X Y : Type} (bound : ℕ) (out : Y) (f : ℕ → X) :
    (PrefixSearch.done bound out).eval f = (bound, out) :=
  rfl

/-- Evaluation of a `PrefixSearch.query` node at position `pos`. -/
@[simp, grind =]
theorem PrefixSearch.eval_query {X Y : Type} (pos : ℕ) (next : X → PrefixSearch X Y) (f : ℕ → X) :
    (PrefixSearch.query pos next).eval f = (next (f pos)).eval f :=
  rfl

/-- Soundness and prefix-boundedness predicate for `PrefixSearch X Y` with respect to a target
relation `P : (ℕ → X) → ℕ → Y → Prop`: every leaf satisfies `P` and every queried index `pos` is
at most the eventually reported bound. -/
def IsSoundPrefixSearch {X Y : Type} (P : (ℕ → X) → ℕ → Y → Prop) : PrefixSearch X Y → Prop
  | .done bound out => ∀ f : ℕ → X, P f bound out
  | .query pos next =>
      (∀ x : X, IsSoundPrefixSearch P (next x)) ∧
        ∀ f : ℕ → X, pos ≤ ((next (f pos)).eval f).1

/-- Soundness characterization for `PrefixSearch.done`. -/
@[simp, grind =]
theorem isSoundPrefixSearch_done {X Y : Type} {P : (ℕ → X) → ℕ → Y → Prop}
    {bound : ℕ} {out : Y} :
    IsSoundPrefixSearch P (.done bound out) ↔ ∀ f : ℕ → X, P f bound out :=
  Iff.rfl

/-- Soundness characterization for `PrefixSearch.query`. -/
@[simp, grind =]
theorem isSoundPrefixSearch_query {X Y : Type} {P : (ℕ → X) → ℕ → Y → Prop}
    {pos : ℕ} {next : X → PrefixSearch X Y} :
    IsSoundPrefixSearch P (.query pos next) ↔
      (∀ x : X, IsSoundPrefixSearch P (next x)) ∧
        ∀ f : ℕ → X, pos ≤ ((next (f pos)).eval f).1 :=
  Iff.rfl

/-- Evaluating a sound `PrefixSearch` tree on any sequence `f` produces a pair `(bound, out)`
satisfying `P f bound out`. -/
theorem IsSoundPrefixSearch.eval_spec {X Y : Type} {P : (ℕ → X) → ℕ → Y → Prop}
    {t : PrefixSearch X Y} (ht : IsSoundPrefixSearch P t) (f : ℕ → X) :
    P f (t.eval f).1 (t.eval f).2 := by
  induction t with
  | done bound out => exact ht f
  | query pos next ih => exact ih (f pos) (ht.1 (f pos))

/-- Modulus-of-continuity / initial-segment determination: if `t : PrefixSearch X Y` is sound and
`f, g : ℕ → X` agree on all indices `i ≤ (t.eval f).1`, then `t.eval f = t.eval g`. -/
theorem IsSoundPrefixSearch.eval_eq_of_eq_on_prefix {X Y : Type} {P : (ℕ → X) → ℕ → Y → Prop}
    {t : PrefixSearch X Y} (ht : IsSoundPrefixSearch P t) {f g : ℕ → X}
    (hfg : ∀ i : ℕ, i ≤ (t.eval f).1 → f i = g i) :
    t.eval f = t.eval g := by
  induction t with
  | done bound out => rfl
  | query pos next ih =>
    have hpos : pos ≤ ((next (f pos)).eval f).1 := ht.2 f
    have heq_pos : f pos = g pos := hfg pos hpos
    simp only [PrefixSearch.eval_query, ← heq_pos]
    exact ih (f pos) (ht.1 (f pos)) hfg

/-- Constructive `Type`-valued infinite good subsequence witness for `α : Fin k → ℕ → ℕ`. -/
def InfiniteGoodSubseq {k : ℕ} (α : Fin k → ℕ → ℕ) : Type :=
  { idx : ℕ → ℕ // StrictMono idx ∧ IsGoodOn α (Set.range idx) }

/-- Definitional unfolding of `Papers.arxiv_2204_11298.InfiniteGoodSubseq`. -/
theorem infiniteGoodSubseq_def {k : ℕ} (α : Fin k → ℕ → ℕ) :
    InfiniteGoodSubseq α = { idx : ℕ → ℕ // StrictMono idx ∧ IsGoodOn α (Set.range idx) } :=
  rfl

/-- Underlying index map `idx : ℕ → ℕ` of an `InfiniteGoodSubseq`. -/
def InfiniteGoodSubseq.idx {k : ℕ} {α : Fin k → ℕ → ℕ} (w : InfiniteGoodSubseq α) : ℕ → ℕ :=
  w.1

/-- Definitional unfolding of `Papers.arxiv_2204_11298.InfiniteGoodSubseq.idx`. -/
theorem InfiniteGoodSubseq.idx_def {k : ℕ} {α : Fin k → ℕ → ℕ} (w : InfiniteGoodSubseq α) :
    w.idx = w.1 :=
  rfl

/-- Constructor for `Papers.arxiv_2204_11298.InfiniteGoodSubseq`. -/
def InfiniteGoodSubseq.mk' {k : ℕ} {α : Fin k → ℕ → ℕ} (idx : ℕ → ℕ) (hmono : StrictMono idx)
    (hgood : IsGoodOn α (Set.range idx)) : InfiniteGoodSubseq α :=
  ⟨idx, hmono, hgood⟩

/-- Definitional unfolding of `Papers.arxiv_2204_11298.InfiniteGoodSubseq.mk'`. -/
theorem InfiniteGoodSubseq.mk'_def {k : ℕ} {α : Fin k → ℕ → ℕ} (idx : ℕ → ℕ)
    (hmono : StrictMono idx) (hgood : IsGoodOn α (Set.range idx)) :
    InfiniteGoodSubseq.mk' idx hmono hgood = ⟨idx, hmono, hgood⟩ :=
  rfl

/-- Projected sequence of `InfiniteGoodSubseq.mk'`. -/
@[simp, grind =]
theorem InfiniteGoodSubseq.idx_mk' {k : ℕ} {α : Fin k → ℕ → ℕ} (idx : ℕ → ℕ)
    (hmono : StrictMono idx) (hgood : IsGoodOn α (Set.range idx)) :
    (InfiniteGoodSubseq.mk' idx hmono hgood).idx = idx :=
  rfl

/-- Strict monotonicity of `w.idx` for `w : InfiniteGoodSubseq α`. -/
theorem InfiniteGoodSubseq.strictMono_idx {k : ℕ} {α : Fin k → ℕ → ℕ}
    (w : InfiniteGoodSubseq α) : StrictMono w.idx :=
  w.2.1

/-- Goodness of `α` on `Set.range w.idx` for `w : InfiniteGoodSubseq α`. -/
theorem InfiniteGoodSubseq.isGoodOn_range {k : ℕ} {α : Fin k → ℕ → ℕ}
    (w : InfiniteGoodSubseq α) : IsGoodOn α (Set.range w.idx) :=
  w.2.2

/-- Coordinatewise monotonicity `α m (w.idx r) ≤ α m (w.idx s)` for `r ≤ s`. -/
theorem InfiniteGoodSubseq.le {k : ℕ} {α : Fin k → ℕ → ℕ} (w : InfiniteGoodSubseq α)
    {r s : ℕ} (hrs : r ≤ s) (m : Fin k) : α m (w.idx r) ≤ α m (w.idx s) :=
  (isGoodOn_range_nat_iff w.strictMono_idx).mp w.isGoodOn_range r s hrs m

/-- Constructive witness-erasure bridge from `InfiniteGoodSubseq` to `DicksonInfinite`. -/
theorem DicksonInfinite.of_constructive {k : ℕ}
    (F : ∀ α : Fin k → ℕ → ℕ, InfiniteGoodSubseq α) : DicksonInfinite k :=
  fun α ↦ ⟨(F α).idx, (F α).strictMono_idx, (F α).isGoodOn_range⟩

/-- Concrete computable `InfiniteGoodSubseq` on `(fun _ n ↦ n)`. -/
def InfiniteGoodSubseq.idSeq (k : ℕ) : InfiniteGoodSubseq (k := k) (fun _ n ↦ n) :=
  InfiniteGoodSubseq.mk' id strictMono_id fun _ _ _ _ hij _ ↦ Nat.le_of_lt hij

/-- Evaluation of the underlying sequence of `InfiniteGoodSubseq.idSeq`. -/
@[simp]
theorem InfiniteGoodSubseq.idx_idSeq (k : ℕ) :
    (InfiniteGoodSubseq.idSeq k).idx = id :=
  rfl

/-- Constructive `Type`-valued omniscience functional deciding for every binary sequence
`α : ℕ → Fin 2` either an explicit index `n : ℕ` with `α n = 1` or a proof that `α n = 0` for all
`n : ℕ`. -/
def OmniscienceDecider : Type :=
  ∀ α : ℕ → Fin 2, { n : ℕ // α n = 1 } ⊕ PLift (∀ n : ℕ, α n = 0)

/-- Definitional unfolding of `Papers.arxiv_2204_11298.OmniscienceDecider`. -/
theorem omniscienceDecider_def :
    OmniscienceDecider = (∀ α : ℕ → Fin 2, { n : ℕ // α n = 1 } ⊕ PLift (∀ n : ℕ, α n = 0)) :=
  rfl

/-- Constructive witness-erasure bridge: any `OmniscienceDecider` yields
`LimitedPrincipleOfOmniscience` without `Classical.choice`. -/
theorem OmniscienceDecider.limitedPrincipleOfOmniscience (dec : OmniscienceDecider) :
    LimitedPrincipleOfOmniscience :=
  fun α ↦ match dec α with
    | .inl ⟨n, hn⟩ => Or.inl ⟨n, hn⟩
    | .inr ⟨h0⟩ => Or.inr h0

end ConstructiveWitnesses

end Papers.arxiv_2204_11298
