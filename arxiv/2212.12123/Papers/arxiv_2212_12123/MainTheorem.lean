module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manik Dhar, Sivakanth Gopi, "A construction
   of Maximally Recoverable LRCs for small number of local groups", arXiv:2212.12123 (v2),
   https://arxiv.org/abs/2212.12123. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12123.BlockElimination
public import Papers.arxiv_2212_12123.Defs

import Mathlib.FieldTheory.Finiteness
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dhar–Gopi Maximally Recoverable LRC Construction: Main Field-Size Theorem

This module proves that the Dhar–Gopi parity-check matrix `dgParityCheckMatrix` and linear code
`dgCode` form a Maximally Recoverable Locally Repairable Code (MR-LRC) for all parameter tuples
$(n, r, h, a, g)$ with $n = g r$ and $g \ge 1$, and establishes the explicit finite-field size
upper bound $|L| \le (2n)^{h + (g - 1)a - \lceil h / g \rceil}$ whenever the extension degree
$m = h + (g - 1)a - \lceil h / g \rceil$ satisfies $m \ge 1$ (as well as the unconditional bound
$|L| \le (2n)^{\max(1, m)}$ for all valid LRC parameters).

The proof combines:
1. Local Vandermonde MDS invertibility (`isUnit_dgLocalMatrixExt_submatrix`) and global Schur–Moore
   column independence (`linearIndependent_col_dgParityCheckMatrix`) via `prop_parity` to prove
   `CodingTheory.IsBlockMRLRC` and coordinate-reindexed `TauCeti.LinearCode.IsMRLRC` on `Fin n`.
2. Bertrand's postulate (`Nat.bertrand`) to choose a prime $p$ with $n < p \le 2n$, embedding
   $\mathrm{Fin}\,g \times \mathrm{Fin}\,r \hookrightarrow \mathbb{F}_p$, and finite-field
   extension existence (`FiniteField.exists_finiteField_extension`) of degree
   $m' = \max(1, m)$ to obtain $L / \mathbb{F}_p$ of cardinality $p^{m'} \le (2n)^{m'}$.
3. Structural MR-LRC corollaries for all-symbol $(r - a, a + 1)_a$ locality, code dimension
   $g r - (g a + h)$, and minimum Hamming distance, together with concrete intended-domain
   non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2212_12123.isBlockMRLRC_dgCode`: block-structured MR-LRC property of
  `(dgLocalMatrixExt K L x, dgGlobalMatrix K L x b)` for every injective evaluation tuple `x` and
  basis `b`.
- `Papers.arxiv_2212_12123.isMRLRC_dgCode`,
  `Papers.arxiv_2212_12123.isMRLRC_dgCode_fin`: coordinate-invariant MR-LRC property of `dgCode`
  on `Fin g × Fin r` and reindexed onto `Fin n`.
- `Papers.arxiv_2212_12123.exists_dgCode_field_bound`: existence of a prime base field
  `K = ZMod p` ($n < p \le 2n$), degree-$m'$ extension `L`, evaluation embedding `x`, and basis
  `b` yielding an MR-LRC with $|L| \le (2n)^{\max(1, m)}$.
- `Papers.arxiv_2212_12123.thm_mrsk`: main existential MR-LRC field-size theorem under the
  non-degeneracy hypothesis $1 \le h + (g - 1)a - \lceil h / g \rceil$.
- `Papers.arxiv_2212_12123.thm_mrsk_unconditional`: unconditional existential MR-LRC field-size
  theorem for all valid parameter tuples $(n, r, h, a, g)$ with exponent
  $\max(1, h + (g - 1)a - \lceil h / g \rceil)$.
- `Papers.arxiv_2212_12123.cor_dgCode_locality_and_distance`: all-symbol $(r - a, a + 1)_a$
  locality, dimension $g r - (g a + h)$, and minimum Hamming distance $a + h + 1$ of `dgCode`
  when $2 \le g$, $1 \le a < r$, and $h < r - a$.
- `Papers.arxiv_2212_12123.thm_mrsk_nonvacuity_witness`,
  `Papers.arxiv_2212_12123.cor_dgCode_locality_and_distance_witness`: concrete non-vacuity
  witnesses on $(6, 3, 2, 1, 2)$ over a quadratic extension of $\mathbb{F}_7$ and on
  $(8, 4, 2, 1, 2)$ over a quadratic extension of $\mathbb{F}_{11}$.

## Source correspondence

- `MAIN.tex` (`arXiv:2212.12123v2`):
  - Section 1: `isBlockMRLRC_dgCode`, `isMRLRC_dgCode`,
    `isMRLRC_dgCode_fin`.
  - Section 1 (`\label{thm-mrsk}`, lines 283–285) and Section 2 (field-size bound and proof of
    `\label{thm-mrsk}`, lines 407–498): `exists_dgCode_field_bound`, `thm_mrsk`,
    `thm_mrsk_unconditional`.
  - Section 1 (MR-LRC locality, dimension, and minimum-distance properties):
    `cor_dgCode_locality_and_distance`, `thm_mrsk_nonvacuity_witness`,
    `cor_dgCode_locality_and_distance_witness`.

## Formalization Notes

- In `MAIN.tex` (`arXiv:2212.12123v2`), `\label{thm-mrsk}` (lines
  283–285) and the field-extension step $\mathbb{F}_{q^m}$ in Section 2 (line 408) omit the
  non-degeneracy hypothesis $1 \le m = h + (g - 1)a - \lceil h / g \rceil$. When $m = 0$ (such as
  $g = 1$, or $a = 0$ with $h \le 1$), $q^0 = 1$ whereas every field has cardinality at least $2$;
  see `README.md#formalization-notes` and `Papers/arxiv_2212_12123/Errata.lean`. Here `thm_mrsk`
  includes $1 \le h + (g - 1)a - \lceil h / g \rceil$, while `thm_mrsk_unconditional` covers all
  valid LRC parameter tuples with exponent $\max(1, h + (g - 1)a - \lceil h / g \rceil)$.
-/

public section

open scoped Matrix
open PaperLib.InformationTheory.Coding (wordSupport mem_wordSupport card_wordSupport)

namespace Papers.arxiv_2212_12123

/-! ### 1. MR-LRC Property of the Dhar–Gopi Construction -/

section MRLRCProperty

/-- The local and global parity-check matrices `(dgLocalMatrixExt K L x, dgGlobalMatrix K L x b)`
of the Dhar–Gopi construction form a block-structured MR-LRC whenever `1 ≤ g`. -/
theorem isBlockMRLRC_dgCode
    {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    {g r a h : ℕ} (hg : 1 ≤ g)
    (x : Fin g × Fin r ↪ K)
    (b : Module.Basis (Fin (dgEffectiveDeg h a g)) K L) :
    CodingTheory.IsBlockMRLRC
      (dgLocalMatrixExt (a := a) K L x) (dgGlobalMatrix (h := h) K L x b) := by
  rw [prop_parity]
  refine ⟨fun i S hS ↦ ?_, fun E hE ↦ linearIndependent_col_dgParityCheckMatrix hg x b hE⟩
  have hcard : Fintype.card (Fin a) = Fintype.card S := by simp [hS]
  let eS : Fin a ≃ S := Fintype.equivOfCardEq hcard
  have hunit : IsUnit ((dgLocalMatrixExt (a := a) K L x i).submatrix id (fun l ↦ (eS l).1)) :=
    isUnit_dgLocalMatrixExt_submatrix x i eS
  exact (linearIndependent_equiv eS).mp (Matrix.linearIndependent_col_iff_isUnit.mpr hunit)

/-- The Dhar–Gopi code `dgCode K L x b` on `Fin g × Fin r` is an MR-LRC with parameters
`(g, r, a, h)` whenever `1 ≤ g`. -/
theorem isMRLRC_dgCode
    {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    {g r a h : ℕ} (hg : 1 ≤ g)
    (x : Fin g × Fin r ↪ K)
    (b : Module.Basis (Fin (dgEffectiveDeg h a g)) K L) :
    TauCeti.LinearCode.IsMRLRC (dgCode (a := a) (h := h) K L x b) g r a h :=
  (isBlockMRLRC_dgCode hg x b).isMRLRC

/-- Reindexing `dgCode K L x b` along `(finProdFinEquiv.trans (finCongr hn.symm)).symm` produces
an MR-LRC of length `n` on `Fin n` whenever `n = g * r` and `1 ≤ g`. -/
theorem isMRLRC_dgCode_fin
    {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    {n g r a h : ℕ} (hn : n = g * r) (hg : 1 ≤ g)
    (x : Fin g × Fin r ↪ K)
    (b : Module.Basis (Fin (dgEffectiveDeg h a g)) K L) :
    TauCeti.LinearCode.IsMRLRC
      (TauCeti.reindex (dgCode (a := a) (h := h) K L x b)
        (finProdFinEquiv.trans (finCongr hn.symm)).symm)
      g r a h :=
  (isMRLRC_dgCode hg x b).reindex (finProdFinEquiv.trans (finCongr hn.symm)).symm

end MRLRCProperty

/-! ### 2. Explicit Field-Size Bound and Main Existential Theorems -/

section MainTheorems

/-- For every `n = g * r` with `1 ≤ g` and `1 ≤ r`, there exist a prime base field `K = ZMod p`
($n < p \le 2n$), a finite extension `L / K` of degree `dgEffectiveDeg h a g`, an injective
evaluation map `x : Fin g × Fin r ↪ K`, and a `K`-basis `b` of `L` realizing an `(n, r, h, a, g)`
MR-LRC over `L` with `Fintype.card L ≤ (2 * n) ^ dgEffectiveDeg h a g`. -/
theorem exists_dgCode_field_bound (n r h a g : ℕ)
    (hn : n = g * r) (hg : 1 ≤ g) (hr : 1 ≤ r) :
    ∃ (K L : Type) (_ : Field K) (_ : Fintype K) (_ : Field L) (_ : Fintype L)
      (_ : Algebra K L) (x : Fin g × Fin r ↪ K)
      (b : Module.Basis (Fin (dgEffectiveDeg h a g)) K L),
      CodingTheory.IsBlockMRLRC (dgLocalMatrixExt (a := a) K L x)
        (dgGlobalMatrix (h := h) K L x b) ∧
      TauCeti.LinearCode.IsMRLRC
        (TauCeti.reindex (dgCode (a := a) (h := h) K L x b)
          (finProdFinEquiv.trans (finCongr hn.symm)).symm)
        g r a h ∧
      Fintype.card L ≤ (2 * n) ^ dgEffectiveDeg h a g := by
  have hn_pos : 1 ≤ n := by
    rw [hn]
    exact Nat.mul_pos hg hr
  obtain ⟨p, hp, hnp, hp2n⟩ := Nat.bertrand n (by omega)
  have hp_fact : Fact p.Prime := ⟨hp⟩
  let e : Fin g × Fin r ≃ Fin n := finProdFinEquiv.trans (finCongr hn.symm)
  let f : Fin g × Fin r → ZMod p := fun q ↦ ((e q : ℕ) : ZMod p)
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ hEq
    have hval : ((e q₁ : ℕ) : ZMod p).val = ((e q₂ : ℕ) : ZMod p).val :=
      congrArg ZMod.val hEq
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt ((e q₁).isLt.trans hnp),
      Nat.mod_eq_of_lt ((e q₂).isLt.trans hnp)] at hval
    exact e.injective (Fin.ext hval)
  let x : Fin g × Fin r ↪ ZMod p := ⟨f, hf_inj⟩
  obtain ⟨L, instFL, instFTL, instAL, hdeg⟩ :=
    FiniteField.exists_finiteField_extension (ZMod p) (one_le_dgEffectiveDeg h a g)
  let b : Module.Basis (Fin (dgEffectiveDeg h a g)) (ZMod p) L :=
    Module.finBasisOfFinrankEq (ZMod p) L hdeg
  have hcardL : Fintype.card L ≤ (2 * n) ^ dgEffectiveDeg h a g := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := L), ZMod.card, hdeg]
    exact Nat.pow_le_pow_left hp2n (dgEffectiveDeg h a g)
  exact ⟨ZMod p, L, inferInstance, inferInstance, instFL, instFTL, instAL, x, b,
    isBlockMRLRC_dgCode hg x b, isMRLRC_dgCode_fin hn hg x b, hcardL⟩

/-- Main existential MR-LRC field-size theorem: for valid LRC parameters `(n, r, h, a, g)`
satisfying `n = g * r`, `1 ≤ g`, `a ≤ r`, `g * a + h ≤ n`, and
`1 ≤ h + (g - 1) * a - ⌈h / g⌉₊`, there exists an explicit `(n, r, h, a, g)`-MR-LRC over a
finite field `F` of cardinality at most `(2 * n) ^ (h + (g - 1) * a - ⌈h / g⌉₊)`. -/
theorem thm_mrsk (n r h a g : ℕ)
    (hn : n = g * r) (hg : 1 ≤ g) (har : a ≤ r) (hgh : g * a + h ≤ n)
    (hm : 1 ≤ h + (g - 1) * a - ⌈(h : ℚ) / (g : ℚ)⌉₊) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (C : TauCeti.LinearCode F (Fin n)),
      TauCeti.LinearCode.IsMRLRC C g r a h ∧
        Fintype.card F ≤ (2 * n) ^ (h + (g - 1) * a - ⌈(h : ℚ) / (g : ℚ)⌉₊) := by
  have hr : 1 ≤ r := by
    by_contra! hr0
    have hr_eq : r = 0 := by omega
    subst hr_eq
    have ha0 : a = 0 := by omega
    have hn0 : n = 0 := by omega
    have hh0 : h = 0 := by omega
    subst ha0 hh0
    simp at hm
  have hm_ext : 1 ≤ dgExtDeg h a g := by
    rw [dgExtDeg_eq hg]
    exact hm
  have heff : dgEffectiveDeg h a g = h + (g - 1) * a - ⌈(h : ℚ) / (g : ℚ)⌉₊ :=
    (dgEffectiveDeg_eq_of_one_le hm_ext).trans (dgExtDeg_eq hg)
  obtain ⟨_, L, _, _, instFL, instFTL, _, x, b, _, hMR, hcard⟩ :=
    exists_dgCode_field_bound n r h a g hn hg hr
  rw [heff] at hcard
  exact ⟨L, instFL, instFTL, _, hMR, hcard⟩

/-- Unconditional existential MR-LRC field-size theorem covering all valid LRC parameter tuples
`(n, r, h, a, g)` (including degenerate cases where `h + (g - 1) * a - ⌈h / g⌉₊ = 0`), with
field cardinality at most `(2 * n) ^ max 1 (h + (g - 1) * a - ⌈h / g⌉₊)`. -/
theorem thm_mrsk_unconditional (n r h a g : ℕ)
    (hn : n = g * r) (hg : 1 ≤ g) (hr : 1 ≤ r) (har : a ≤ r) (hgh : g * a + h ≤ n) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (C : TauCeti.LinearCode F (Fin n)),
      TauCeti.LinearCode.IsMRLRC C g r a h ∧
        Fintype.card F ≤ (2 * n) ^ max 1 (h + (g - 1) * a - ⌈(h : ℚ) / (g : ℚ)⌉₊) := by
  by_cases hm : 1 ≤ h + (g - 1) * a - ⌈(h : ℚ) / (g : ℚ)⌉₊
  · obtain ⟨F, instFF, instFTF, C, hMR, hcard⟩ := thm_mrsk n r h a g hn hg har hgh hm
    rw [Nat.max_eq_right hm]
    exact ⟨F, instFF, instFTF, C, hMR, hcard⟩
  · have hm0 : h + (g - 1) * a - ⌈(h : ℚ) / (g : ℚ)⌉₊ = 0 := by omega
    rw [hm0, Nat.max_eq_left (by omega)]
    obtain ⟨_, L, _, _, instFL, instFTL, _, x, b, _, hMR, hcard⟩ :=
      exists_dgCode_field_bound n r h a g hn hg hr
    have heff : dgEffectiveDeg h a g = 1 := by
      rw [dgEffectiveDeg_def, dgExtDeg_eq hg, hm0]
      rfl
    rw [heff] at hcard
    exact ⟨L, instFL, instFTL, _, hMR, hcard⟩

end MainTheorems

/-! ### 3. Locality, Dimension, Minimum Distance, and Non-Vacuity Witnesses -/

section LocalityAndWitnesses

/-- Structural MR-LRC properties of `dgCode K L x b`: when `2 ≤ g`, `1 ≤ a`, `a < r`, and
`h < r - a`, the Dhar–Gopi code enjoys all-symbol `(r - a, a + 1)_a` locality, dimension
`g * r - (g * a + h)`, and minimum Hamming distance `a + h + 1`. -/
theorem cor_dgCode_locality_and_distance
    {K L : Type*} [Field K] [Fintype K] [Field L] [DecidableEq L] [Algebra K L]
    {g r a h : ℕ} (hg2 : 2 ≤ g) (ha1 : 1 ≤ a) (har : a < r) (hh : h < r - a)
    (x : Fin g × Fin r ↪ K)
    (b : Module.Basis (Fin (dgEffectiveDeg h a g)) K L) :
    TauCeti.HasAllSymbolLocality (dgCode (a := a) (h := h) K L x b) (r - a) (a + 1) ∧
      Module.finrank L (dgCode (a := a) (h := h) K L x b) = g * r - (g * a + h) ∧
      ((dgCode (a := a) (h := h) K L x b) : Set (Fin g × Fin r → L)).hammingMinDist =
        a + h + 1 := by
  have hg1 : 1 ≤ g := by omega
  have hMR : CodingTheory.IsBlockMRLRC (dgLocalMatrixExt (a := a) K L x)
      (dgGlobalMatrix (h := h) K L x b) :=
    isBlockMRLRC_dgCode hg1 x b
  have hh_le : h ≤ (g - 1) * (r - a) := by
    have hg_sub : 1 ≤ g - 1 := by omega
    calc
      h ≤ r - a := hh.le
      _ = 1 * (r - a) := (one_mul _).symm
      _ ≤ (g - 1) * (r - a) := Nat.mul_le_mul_right (r - a) hg_sub
  have hgh : g * a + h ≤ g * r := by
    have hmul : g * r = g * a + g * (r - a) := by
      calc
        g * r = g * (a + (r - a)) := by rw [Nat.add_sub_of_le har.le]
        _ = g * a + g * (r - a) := by ring
    have hg_ra : r - a ≤ g * (r - a) := by
      calc
        r - a = 1 * (r - a) := (one_mul _).symm
        _ ≤ g * (r - a) := Nat.mul_le_mul_right (r - a) hg1
    omega
  exact ⟨CodingTheory.hasAllSymbolLocality_lrcCode_of_isBlockMRLRC ha1 har hh_le hMR,
    CodingTheory.finrank_lrcCode_of_isBlockMRLRC har.le hgh hMR,
    CodingTheory.hammingMinDist_lrcCode_eq_of_isBlockMRLRC_of_lt hg2 ha1 har hh hMR⟩

private lemma two_ne_zero_of_sum_three_zero {L : Type*} [AddCommGroup L] (v : Fin 3 → L)
    (hsum : v 0 + v 1 + v 2 = 0) {k₀ : Fin 3} (hk₀ : v k₀ ≠ 0) :
    ∃ k₁ : Fin 3, k₁ ≠ k₀ ∧ v k₁ ≠ 0 := by
  by_contra! hall
  apply hk₀
  fin_cases k₀
  · have h1 := hall 1 (by decide)
    have h2 := hall 2 (by decide)
    rw [h1, h2, add_zero, add_zero] at hsum
    exact hsum
  · have h0 := hall 0 (by decide)
    have h2 := hall 2 (by decide)
    rw [h0, h2, zero_add, add_zero] at hsum
    exact hsum
  · have h0 := hall 0 (by decide)
    have h1 := hall 1 (by decide)
    rw [h0, h1, zero_add, zero_add] at hsum
    exact hsum

private lemma witness6_not_two_two
    {K L : Type*} [Field K] [Fintype K] [Field L] [Algebra K L]
    (x : Fin 2 × Fin 3 ↪ K)
    (b : Module.Basis (Fin (dgEffectiveDeg 2 1 2)) K L)
    {c : Fin 2 × Fin 3 → L} (hc : c ∈ dgCode (a := 1) (h := 2) K L x b)
    {j₁ j₂ k₁ k₂ : Fin 3} (hj_ne : j₁ ≠ j₂) (hk_ne : k₁ ≠ k₂)
    (hc0_ne : c (0, j₁) ≠ 0)
    (hc0_other : ∀ j : Fin 3, j ≠ j₁ → j ≠ j₂ → c (0, j) = 0)
    (hc1_other : ∀ k : Fin 3, k ≠ k₁ → k ≠ k₂ → c (1, k) = 0) : False := by
  have ht_val : dgThreshold 2 1 2 = 2 := by
    rw [dgThreshold_eq_add_div (by omega)]
  have hm_eq : dgExtDeg 2 1 2 = 2 := by
    rw [dgExtDeg_def, ht_val]
  have hm_eff : dgEffectiveDeg 2 1 2 = 2 := by
    rw [dgEffectiveDeg_def, hm_eq]
    norm_num
  have hmem := (mem_dgCode_iff K L).mp hc
  have hsum_grp0 : ∀ f : Fin 3 → L,
      f 0 * c (0, 0) + f 1 * c (0, 1) + f 2 * c (0, 2) =
        f j₁ * c (0, j₁) + f j₂ * c (0, j₂) := by
    intro f
    rw [← Fin.sum_univ_three (fun j ↦ f j * c (0, j)),
      ← Finset.sum_subset (Finset.subset_univ ({j₁, j₂} : Finset (Fin 3))),
      Finset.sum_pair hj_ne]
    intro j _ hj_not
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj_not
    rw [hc0_other j hj_not.1 hj_not.2, mul_zero]
  have hsum_grp1 : ∀ f : Fin 3 → L,
      f 0 * c (1, 0) + f 1 * c (1, 1) + f 2 * c (1, 2) =
        f k₁ * c (1, k₁) + f k₂ * c (1, k₂) := by
    intro f
    rw [← Fin.sum_univ_three (fun k ↦ f k * c (1, k)),
      ← Finset.sum_subset (Finset.subset_univ ({k₁, k₂} : Finset (Fin 3))),
      Finset.sum_pair hk_ne]
    intro k _ hk_not
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
    rw [hc1_other k hk_not.1 hk_not.2, mul_zero]
  have hloc0 : c (0, j₁) + c (0, j₂) = 0 := by
    have h0 := congrFun (hmem.1 0) 0
    simp only [Matrix.mulVec, dotProduct, dgLocalMatrixExt_apply, Fin.val_zero, pow_zero,
      Fin.sum_univ_three, Pi.zero_apply] at h0
    rw [hsum_grp0 (fun _ ↦ 1), one_mul, one_mul] at h0
    exact h0
  have hloc1 : c (1, k₁) + c (1, k₂) = 0 := by
    have h1 := congrFun (hmem.1 1) 0
    simp only [Matrix.mulVec, dotProduct, dgLocalMatrixExt_apply, Fin.val_zero, pow_zero,
      Fin.sum_univ_three, Pi.zero_apply] at h1
    rw [hsum_grp1 (fun _ ↦ 1), one_mul, one_mul] at h1
    exact h1
  have hc02 : c (0, j₂) = -c (0, j₁) := eq_neg_of_add_eq_zero_right hloc0
  have hc12 : c (1, k₂) = -c (1, k₁) := eq_neg_of_add_eq_zero_right hloc1
  let r₀ : Fin 2 := dgGlobalRowEquiv 2 1 2 (Sum.inl ⟨0, by rw [ht_val]; omega⟩)
  let r₁ : Fin 2 := dgGlobalRowEquiv 2 1 2 (Sum.inr ⟨0, by rw [ht_val]; omega⟩)
  let φ : K →+* L := algebraMap K L
  let a₀ : K := x (0, j₁)
  let b₀ : K := x (0, j₂)
  let a₁ : K := x (1, k₁)
  let b₁ : K := x (1, k₂)
  have hv_eq : c (0, j₁) * φ (a₀ - b₀) + c (1, k₁) * φ (a₁ - b₁) = 0 := by
    have hglob0 := congrFun hmem.2 r₀
    simp only [Finset.sum_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, r₀, dgGlobalMatrix_apply_inl, dgVandermondeBlock_apply,
      add_zero, pow_one, Pi.zero_apply] at hglob0
    rw [hsum_grp0 (fun j ↦ φ (x (0, j))), hsum_grp1 (fun k ↦ φ (x (1, k))),
      hc02, hc12] at hglob0
    have halg : φ (x (0, j₁)) * c (0, j₁) + φ (x (0, j₂)) * -c (0, j₁) +
        (φ (x (1, k₁)) * c (1, k₁) + φ (x (1, k₂)) * -c (1, k₁)) =
        c (0, j₁) * φ (a₀ - b₀) + c (1, k₁) * φ (a₁ - b₁) := by
      simp only [a₀, b₀, a₁, b₁, map_sub]
      ring
    rwa [halg] at hglob0
  let β₀₁ : L := dgBeta K L x b 0 j₁
  let β₀₂ : L := dgBeta K L x b 0 j₂
  let β₁₁ : L := dgBeta K L x b 1 k₁
  let β₁₂ : L := dgBeta K L x b 1 k₂
  have hg_eq : c (0, j₁) * (β₀₁ - β₀₂) + c (1, k₁) * (β₁₁ - β₁₂) = 0 := by
    have hglob1 := congrFun hmem.2 r₁
    simp only [Finset.sum_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, r₁, dgGlobalMatrix_apply_inr, dgGabidulinBlock_apply,
      pow_zero, pow_one, Pi.zero_apply] at hglob1
    rw [hsum_grp0 (fun j ↦ dgBeta K L x b 0 j),
      hsum_grp1 (fun k ↦ dgBeta K L x b 1 k), hc02, hc12] at hglob1
    have halg : dgBeta K L x b 0 j₁ * c (0, j₁) + dgBeta K L x b 0 j₂ * -c (0, j₁) +
        (dgBeta K L x b 1 k₁ * c (1, k₁) + dgBeta K L x b 1 k₂ * -c (1, k₁)) =
        c (0, j₁) * (β₀₁ - β₀₂) + c (1, k₁) * (β₁₁ - β₁₂) := by
      dsimp [β₀₁, β₀₂, β₁₁, β₁₂]
      ring
    rwa [halg] at hglob1
  have ha₀b₀ : a₀ - b₀ ≠ 0 := sub_ne_zero.mpr fun hEq ↦
    hj_ne (Prod.mk.inj (x.injective hEq)).2
  have ha₁b₁ : a₁ - b₁ ≠ 0 := sub_ne_zero.mpr fun hEq ↦
    hk_ne (Prod.mk.inj (x.injective hEq)).2
  have hc1_ne : c (1, k₁) ≠ 0 := by
    intro hc1_zero
    rw [hc1_zero, zero_mul, add_zero, mul_eq_zero] at hv_eq
    rcases hv_eq with h0 | hφ
    · exact hc0_ne h0
    · exact ha₀b₀ ((map_eq_zero φ).mp hφ)
  have hdet0 : c (1, k₁) * (φ (a₀ - b₀) * (β₁₁ - β₁₂) - φ (a₁ - b₁) * (β₀₁ - β₀₂)) = 0 := by
    calc
      c (1, k₁) * (φ (a₀ - b₀) * (β₁₁ - β₁₂) - φ (a₁ - b₁) * (β₀₁ - β₀₂))
          = φ (a₀ - b₀) * (c (0, j₁) * (β₀₁ - β₀₂) + c (1, k₁) * (β₁₁ - β₁₂)) -
              (β₀₁ - β₀₂) * (c (0, j₁) * φ (a₀ - b₀) + c (1, k₁) * φ (a₁ - b₁)) := by ring
      _ = 0 := by rw [hg_eq, hv_eq]; ring
  have hcross : φ (a₀ - b₀) * (β₁₁ - β₁₂) = φ (a₁ - b₁) * (β₀₁ - β₀₂) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdet0).resolve_left hc1_ne)
  let u₀ : Fin (dgExtDeg 2 1 2) := ⟨0, by omega⟩
  let u₁ : Fin (dgExtDeg 2 1 2) := ⟨1, by omega⟩
  have hrepr_beta : ∀ (i_grp : Fin 2) (j_col : Fin 3),
      b.repr (dgBeta K L x b i_grp j_col)
          (Fin.castLE (dgExtDeg_le_dgEffectiveDeg 2 1 2) u₀) = x (i_grp, j_col) ^ 2 ∧
        b.repr (dgBeta K L x b i_grp j_col)
          (Fin.castLE (dgExtDeg_le_dgEffectiveDeg 2 1 2) u₁) = x (i_grp, j_col) ^ 3 := by
    intro i_grp j_col
    refine ⟨?_, ?_⟩
    · rw [dgBeta_repr]
      simp [u₀, ht_val]
    · rw [dgBeta_repr]
      simp [u₁, ht_val]
  have hrepr_smul : ∀ (k : K) (y : L) (idx : Fin (dgEffectiveDeg 2 1 2)),
      b.repr (φ k * y) idx = k * b.repr y idx := by
    intro k y idx
    rw [← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hcoord0 : (a₀ - b₀) * (a₁ ^ 2 - b₁ ^ 2) = (a₁ - b₁) * (a₀ ^ 2 - b₀ ^ 2) := by
    have h0 := congrArg (fun z : L ↦
      b.repr z (Fin.castLE (dgExtDeg_le_dgEffectiveDeg 2 1 2) u₀)) hcross
    rw [hrepr_smul, hrepr_smul, map_sub, map_sub] at h0
    dsimp [β₀₁, β₀₂, β₁₁, β₁₂] at h0
    rw [(hrepr_beta 0 j₁).1, (hrepr_beta 0 j₂).1,
      (hrepr_beta 1 k₁).1, (hrepr_beta 1 k₂).1] at h0
    exact h0
  have hcoord1 : (a₀ - b₀) * (a₁ ^ 3 - b₁ ^ 3) = (a₁ - b₁) * (a₀ ^ 3 - b₀ ^ 3) := by
    have h1 := congrArg (fun z : L ↦
      b.repr z (Fin.castLE (dgExtDeg_le_dgEffectiveDeg 2 1 2) u₁)) hcross
    rw [hrepr_smul, hrepr_smul, map_sub, map_sub] at h1
    dsimp [β₀₁, β₀₂, β₁₁, β₁₂] at h1
    rw [(hrepr_beta 0 j₁).2, (hrepr_beta 0 j₂).2,
      (hrepr_beta 1 k₁).2, (hrepr_beta 1 k₂).2] at h1
    exact h1
  have hsum_eq : a₀ + b₀ = a₁ + b₁ := by
    have hfac : (a₀ - b₀) * (a₁ - b₁) * (a₁ + b₁ - (a₀ + b₀)) = 0 := by
      linear_combination hcoord0
    have hsub0 : a₁ + b₁ - (a₀ + b₀) = 0 :=
      ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero ha₀b₀ ha₁b₁))
    exact (sub_eq_zero.mp hsub0).symm
  have hquad_eq : a₀ ^ 2 + a₀ * b₀ + b₀ ^ 2 = a₁ ^ 2 + a₁ * b₁ + b₁ ^ 2 := by
    have hfac : (a₀ - b₀) * (a₁ - b₁) *
        (a₁ ^ 2 + a₁ * b₁ + b₁ ^ 2 - (a₀ ^ 2 + a₀ * b₀ + b₀ ^ 2)) = 0 := by
      linear_combination hcoord1
    have hsub0 : a₁ ^ 2 + a₁ * b₁ + b₁ ^ 2 - (a₀ ^ 2 + a₀ * b₀ + b₀ ^ 2) = 0 :=
      ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero ha₀b₀ ha₁b₁))
    exact (sub_eq_zero.mp hsub0).symm
  have hprod_eq : a₀ * b₀ = a₁ * b₁ := by
    linear_combination (a₀ + b₀ + a₁ + b₁) * hsum_eq - hquad_eq
  have hroots : (a₀ - a₁) * (a₀ - b₁) = 0 := by
    linear_combination a₀ * hsum_eq - hprod_eq
  rcases mul_eq_zero.mp hroots with hEq1 | hEq2
  · exact absurd (Prod.mk.inj (x.injective (sub_eq_zero.mp hEq1))).1 (by decide)
  · exact absurd (Prod.mk.inj (x.injective (sub_eq_zero.mp hEq2))).1 (by decide)

/-- Intended-domain non-vacuity witness on `(n = 6, r = 3, h = 2, a = 1, g = 2)` over `ZMod 7`
and its quadratic extension `L`: all hypotheses of `thm_mrsk` hold jointly with field-size
exponent `2 ≥ 1`, `Fintype.card L = 49 ≤ 12 ^ 2`, `IsMRLRC`, all-symbol `(2, 2)_1` locality,
dimension `2`, minimum distance lower bound `4`, and exact minimum distance `5`. -/
theorem thm_mrsk_nonvacuity_witness :
    6 = 2 * 3 ∧ 1 ≤ 2 ∧ 1 ≤ 3 ∧ 2 * 1 + 2 ≤ 6 ∧
      2 + (2 - 1) * 1 - ⌈(2 : ℚ) / (2 : ℚ)⌉₊ = 2 ∧
      1 ≤ 2 + (2 - 1) * 1 - ⌈(2 : ℚ) / (2 : ℚ)⌉₊ ∧
      ∃ (K L : Type) (_ : Field K) (_ : Fintype K) (_ : Field L) (_ : Fintype L)
        (_ : DecidableEq L) (_ : Algebra K L) (x : Fin 2 × Fin 3 ↪ K)
        (b : Module.Basis (Fin (dgEffectiveDeg 2 1 2)) K L),
        Fintype.card K = 7 ∧
          Fintype.card L = 49 ∧
          Fintype.card L ≤ (2 * 6) ^ (2 + (2 - 1) * 1 - ⌈(2 : ℚ) / (2 : ℚ)⌉₊) ∧
          CodingTheory.IsBlockMRLRC (dgLocalMatrixExt (a := 1) K L x)
            (dgGlobalMatrix (h := 2) K L x b) ∧
          TauCeti.LinearCode.IsMRLRC
            (TauCeti.reindex (dgCode (a := 1) (h := 2) K L x b)
              (finProdFinEquiv.trans (finCongr (rfl : 6 = 2 * 3))).symm)
            2 3 1 2 ∧
          TauCeti.HasAllSymbolLocality (dgCode (a := 1) (h := 2) K L x b) 2 2 ∧
          Module.finrank L (dgCode (a := 1) (h := 2) K L x b) = 2 ∧
          4 ≤ ((dgCode (a := 1) (h := 2) K L x b) : Set (Fin 2 × Fin 3 → L)).hammingMinDist ∧
          ((dgCode (a := 1) (h := 2) K L x b) : Set (Fin 2 × Fin 3 → L)).hammingMinDist = 5 := by
  classical
  have hp_fact : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hm_val : 2 + (2 - 1) * 1 - ⌈(2 : ℚ) / (2 : ℚ)⌉₊ = 2 := by
    rw [div_self (by norm_num)]
    norm_num
  have hm_eff : dgEffectiveDeg 2 1 2 = 2 := by
    rw [dgEffectiveDeg_def, dgExtDeg_eq (by omega)]
    simp
  obtain ⟨L, instFL, instFTL, instAL, hdeg⟩ :=
    FiniteField.exists_finiteField_extension (ZMod 7) (one_le_dgEffectiveDeg 2 1 2)
  let b : Module.Basis (Fin (dgEffectiveDeg 2 1 2)) (ZMod 7) L :=
    Module.finBasisOfFinrankEq (ZMod 7) L hdeg
  let f : Fin 2 × Fin 3 → ZMod 7 := fun p ↦ ((3 * (p.1 : ℕ) + (p.2 : ℕ) : ℕ) : ZMod 7)
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ hEq
    have hz : ((3 * (p₁.1 : ℕ) + (p₁.2 : ℕ) : ℕ) : ZMod 7).val =
        ((3 * (p₂.1 : ℕ) + (p₂.2 : ℕ) : ℕ) : ZMod 7).val :=
      congrArg ZMod.val hEq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hz
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  let x : Fin 2 × Fin 3 ↪ ZMod 7 := ⟨f, hf_inj⟩
  have hcardL : Fintype.card L = 49 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 7) (V := L), ZMod.card, hdeg, hm_eff]
    norm_num
  have hcard_le : Fintype.card L ≤ (2 * 6) ^ (2 + (2 - 1) * 1 - ⌈(2 : ℚ) / (2 : ℚ)⌉₊) := by
    rw [hcardL, hm_val]
    norm_num
  let C := dgCode (a := 1) (h := 2) (ZMod 7) L x b
  have hMR : CodingTheory.IsBlockMRLRC (dgLocalMatrixExt (a := 1) (ZMod 7) L x)
      (dgGlobalMatrix (h := 2) (ZMod 7) L x b) :=
    isBlockMRLRC_dgCode (by omega) x b
  have hMR_fin : TauCeti.LinearCode.IsMRLRC
      (TauCeti.reindex C (finProdFinEquiv.trans (finCongr (rfl : 6 = 2 * 3))).symm) 2 3 1 2 :=
    isMRLRC_dgCode_fin (rfl : 6 = 2 * 3) (by omega) x b
  have hloc : TauCeti.HasAllSymbolLocality C 2 2 :=
    CodingTheory.hasAllSymbolLocality_lrcCode_of_isBlockMRLRC (by omega) (by omega) (by omega) hMR
  have hdim : Module.finrank L C = 2 :=
    CodingTheory.finrank_lrcCode_of_isBlockMRLRC (by omega) (by omega) hMR
  have hdist_ge4 : 4 ≤ (C : Set (Fin 2 × Fin 3 → L)).hammingMinDist :=
    CodingTheory.le_hammingMinDist_lrcCode_of_isBlockMRLRC
      (by omega) (by omega) (by omega) (by omega) hMR
  have hdist_eq5 : (C : Set (Fin 2 × Fin 3 → L)).hammingMinDist = 5 := by
    have hC_ne : C ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hdim
      omega
    have hsing := TauCeti.finrank_add_hammingMinDist_le_card_add_one hC_ne
    rw [hdim, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hsing
    have hge5 : 5 ≤ (C : Set (Fin 2 × Fin 3 → L)).hammingMinDist := by
      have hC_ne_add : C.toAddSubgroup ≠ ⊥ :=
        fun hbot ↦ hC_ne (Submodule.toAddSubgroup_injective (by simpa using hbot))
      change 5 ≤ (C.toAddSubgroup : Set (Fin 2 × Fin 3 → L)).hammingMinDist
      rw [Set.le_hammingMinDist_iff_hammingNorm hC_ne_add]
      intro c hc hc0
      by_contra hlt
      have hwt : hammingNorm c ≤ 4 := by omega
      have hsupp_card : (wordSupport c).card ≤ 4 := by
        simpa [card_wordSupport] using hwt
      have hmem := (mem_dgCode_iff (ZMod 7) L).mp hc
      have hloc0 : c (0, 0) + c (0, 1) + c (0, 2) = 0 := by
        have h0 := congrFun (hmem.1 0) 0
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h0
      have hloc1 : c (1, 0) + c (1, 1) + c (1, 2) = 0 := by
        have h1 := congrFun (hmem.1 1) 0
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h1
      have hne0 : ∃ j : Fin 3, c (0, j) ≠ 0 := by
        by_contra! hall0
        let E₁ : Finset (Fin 2 × Fin 3) := {(0, 0), (1, 0), (1, 1), (1, 2)}
        have hE₁ : CodingTheory.IsLocalErasureFinset 2 3 1 2 E₁ := by
          refine ⟨by decide, fun i ↦ ?_⟩
          fin_cases i <;> decide
        apply hc0
        refine hMR.2 (E₁ : Set (Fin 2 × Fin 3))
          ((CodingTheory.isLocalErasurePattern_coe_iff 2 3 1 2 E₁).mpr hE₁) c hc ?_
        rintro ⟨i, j⟩ hp
        fin_cases i
        · exact hall0 j
        · exfalso
          fin_cases j <;> simp [E₁] at hp
      have hne1 : ∃ k : Fin 3, c (1, k) ≠ 0 := by
        by_contra! hall1
        let E₀ : Finset (Fin 2 × Fin 3) := {(0, 0), (0, 1), (0, 2), (1, 0)}
        have hE₀ : CodingTheory.IsLocalErasureFinset 2 3 1 2 E₀ := by
          refine ⟨by decide, fun i ↦ ?_⟩
          fin_cases i <;> decide
        apply hc0
        refine hMR.2 (E₀ : Set (Fin 2 × Fin 3))
          ((CodingTheory.isLocalErasurePattern_coe_iff 2 3 1 2 E₀).mpr hE₀) c hc ?_
        rintro ⟨i, j⟩ hp
        fin_cases i
        · exfalso
          fin_cases j <;> simp [E₀] at hp
        · exact hall1 j
      rcases hne0 with ⟨j₁, hj₁⟩
      obtain ⟨j₂, hj₂_ne, hj₂⟩ :=
        two_ne_zero_of_sum_three_zero (fun j ↦ c (0, j)) hloc0 hj₁
      rcases hne1 with ⟨k₁, hk₁⟩
      obtain ⟨k₂, hk₂_ne, hk₂⟩ :=
        two_ne_zero_of_sum_three_zero (fun k ↦ c (1, k)) hloc1 hk₁
      let S₄ : Finset (Fin 2 × Fin 3) := {(0, j₁), (0, j₂), (1, k₁), (1, k₂)}
      have hsub : S₄ ⊆ wordSupport c := by
        intro p hp
        rw [mem_wordSupport]
        simp only [S₄, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact hj₁
        · exact hj₂
        · exact hk₁
        · exact hk₂
      have hS₄_card : S₄.card = 4 := by
        have h1 : (0, j₁) ∉ ({(0, j₂), (1, k₁), (1, k₂)} : Finset (Fin 2 × Fin 3)) := by
          simp [hj₂_ne.symm]
        have h2 : (0, j₂) ∉ ({(1, k₁), (1, k₂)} : Finset (Fin 2 × Fin 3)) := by simp
        have h3 : (1, k₁) ∉ ({(1, k₂)} : Finset (Fin 2 × Fin 3)) := by simp [hk₂_ne.symm]
        rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
          Finset.card_insert_of_notMem h3, Finset.card_singleton]
      have hsupp_eq : S₄ = wordSupport c :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hS₄_card]; exact hsupp_card)
      have hc0_other : ∀ j : Fin 3, j ≠ j₁ → j ≠ j₂ → c (0, j) = 0 := by
        intro j hne_j1 hne_j2
        by_contra hcj
        have hmem_s : (0, j) ∈ S₄ := hsupp_eq ▸ mem_wordSupport.mpr hcj
        simp [S₄, hne_j1, hne_j2] at hmem_s
      have hc1_other : ∀ k : Fin 3, k ≠ k₁ → k ≠ k₂ → c (1, k) = 0 := by
        intro k hne_k1 hne_k2
        by_contra hck
        have hmem_s : (1, k) ∈ S₄ := hsupp_eq ▸ mem_wordSupport.mpr hck
        simp [S₄, hne_k1, hne_k2] at hmem_s
      exact witness6_not_two_two x b hc hj₂_ne.symm hk₂_ne.symm hj₁ hc0_other hc1_other
    omega
  exact ⟨rfl, by omega, by omega, by omega, hm_val, by rw [hm_val]; omega,
    ZMod 7, L, inferInstance, inferInstance, instFL, instFTL, Classical.decEq L, instAL, x, b,
    ZMod.card 7, hcardL, hcard_le, hMR, hMR_fin, hloc, hdim, hdist_ge4, hdist_eq5⟩

/-- Concrete intended-domain witness in the strict-inequality regime `h < r - a` on
`(n = 8, r = 4, h = 2, a = 1, g = 2)` over `ZMod 11` and its quadratic extension `L`, where
`cor_dgCode_locality_and_distance` directly yields all-symbol `(3, 2)_1` locality, dimension `4`,
and exact minimum Hamming distance `4`. -/
theorem cor_dgCode_locality_and_distance_witness :
    8 = 2 * 4 ∧ 2 ≤ 2 ∧ 1 ≤ 1 ∧ 1 < 4 ∧ 2 < 4 - 1 ∧
      2 + (2 - 1) * 1 - ⌈(2 : ℚ) / (2 : ℚ)⌉₊ = 2 ∧
      ∃ (K L : Type) (_ : Field K) (_ : Fintype K) (_ : Field L) (_ : Fintype L)
        (_ : DecidableEq L) (_ : Algebra K L) (x : Fin 2 × Fin 4 ↪ K)
        (b : Module.Basis (Fin (dgEffectiveDeg 2 1 2)) K L),
        Fintype.card K = 11 ∧
          Fintype.card L = 121 ∧
          Fintype.card L ≤ (2 * 8) ^ (2 + (2 - 1) * 1 - ⌈(2 : ℚ) / (2 : ℚ)⌉₊) ∧
          CodingTheory.IsBlockMRLRC (dgLocalMatrixExt (a := 1) K L x)
            (dgGlobalMatrix (h := 2) K L x b) ∧
          TauCeti.LinearCode.IsMRLRC
            (TauCeti.reindex (dgCode (a := 1) (h := 2) K L x b)
              (finProdFinEquiv.trans (finCongr (rfl : 8 = 2 * 4))).symm)
            2 4 1 2 ∧
          TauCeti.HasAllSymbolLocality (dgCode (a := 1) (h := 2) K L x b) 3 2 ∧
          Module.finrank L (dgCode (a := 1) (h := 2) K L x b) = 4 ∧
          ((dgCode (a := 1) (h := 2) K L x b) : Set (Fin 2 × Fin 4 → L)).hammingMinDist = 4 := by
  classical
  have hp_fact : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hm_val : 2 + (2 - 1) * 1 - ⌈(2 : ℚ) / (2 : ℚ)⌉₊ = 2 := by
    rw [div_self (by norm_num)]
    norm_num
  have hm_eff : dgEffectiveDeg 2 1 2 = 2 := by
    rw [dgEffectiveDeg_def, dgExtDeg_eq (by omega)]
    simp
  obtain ⟨L, instFL, instFTL, instAL, hdeg⟩ :=
    FiniteField.exists_finiteField_extension (ZMod 11) (one_le_dgEffectiveDeg 2 1 2)
  let b : Module.Basis (Fin (dgEffectiveDeg 2 1 2)) (ZMod 11) L :=
    Module.finBasisOfFinrankEq (ZMod 11) L hdeg
  let f : Fin 2 × Fin 4 → ZMod 11 := fun p ↦ ((4 * (p.1 : ℕ) + (p.2 : ℕ) : ℕ) : ZMod 11)
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ hEq
    have hz : ((4 * (p₁.1 : ℕ) + (p₁.2 : ℕ) : ℕ) : ZMod 11).val =
        ((4 * (p₂.1 : ℕ) + (p₂.2 : ℕ) : ℕ) : ZMod 11).val :=
      congrArg ZMod.val hEq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hz
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  let x : Fin 2 × Fin 4 ↪ ZMod 11 := ⟨f, hf_inj⟩
  have hcardL : Fintype.card L = 121 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 11) (V := L), ZMod.card, hdeg, hm_eff]
    norm_num
  have hcard_le : Fintype.card L ≤ (2 * 8) ^ (2 + (2 - 1) * 1 - ⌈(2 : ℚ) / (2 : ℚ)⌉₊) := by
    rw [hcardL, hm_val]
    norm_num
  obtain ⟨hloc, hdim, hdist⟩ :=
    cor_dgCode_locality_and_distance (K := ZMod 11) (L := L)
      (by omega) (by omega) (by omega) (by omega) x b
  exact ⟨rfl, by omega, by omega, by omega, by omega, hm_val,
    ZMod 11, L, inferInstance, inferInstance, instFL, instFTL, Classical.decEq L, instAL, x, b,
    ZMod.card 11, hcardL, hcard_le, isBlockMRLRC_dgCode (by omega) x b,
    isMRLRC_dgCode_fin (rfl : 8 = 2 * 4) (by omega) x b, hloc, hdim, hdist⟩

end LocalityAndWitnesses

end Papers.arxiv_2212_12123
