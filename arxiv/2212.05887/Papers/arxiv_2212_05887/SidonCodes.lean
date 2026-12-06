module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Péter Nagy, "Thin Sidon sets and the
   nonlinearity of vectorial Boolean functions", arXiv:2212.05887v1,
   https://arxiv.org/abs/2212.05887. Copyright © 2022 Gábor Péter Nagy, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2212_05887.SidonNonlinearity

import PaperLib.InformationTheory.Coding.SingletonBound
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Sidon Sets and Double-Error Correcting Binary Linear Codes

Formalizes Section 3 (`sec:sidon-codes`) of `arXiv:2212.05887v1`, linking Sidon sets in
$\mathbb{F}_2^n$ (containing $0$) with binary linear codes of minimum Hamming distance at least $5$
via parity-check matrices whose columns are the nonzero elements of the Sidon set, together with
permutation-equivalence invariance across column orderings, spanning/dimension formulas, and the
binary Goppa conic observation (`rem:goppa`), all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_05887.sidonParityCheckMatrix`: parity-check matrix `H_T` whose columns are
  the coordinate vectors of the elements of `T : Set V` relative to an $\mathbb{F}_2$-basis `b`
  and enumeration `e : ι ≃ T`.
* `Papers.arxiv_2212_05887.sidonCode`: the binary linear code `C_T = H_T.checkedBy`, and
  `Papers.arxiv_2212_05887.isPermutationEquivalent_sidonCode`: permutation equivalence across any
  two column orderings and bases.
* `Papers.arxiv_2212_05887.five_le_hammingMinDist_sidonCode`,
  `Papers.arxiv_2212_05887.finrank_sidonCode`,
  `Papers.arxiv_2212_05887.finrank_sidonCode_eq_of_span_eq_top`,
  `Papers.arxiv_2212_05887.finrank_sidonCode_ge`,
  `Papers.arxiv_2212_05887.sidonCode_params_of_isSidonSet`: parameters of `C_{S \ {0}}` for a
  Sidon set `S` containing `0` (length `|S| - 1`, dimension `|S| - 1 - finrank (span T)` equaling
  `|S| - 1 - n` when `T` spans, and minimum distance at least `5`).
* `Papers.arxiv_2212_05887.isSidonSet_insert_zero_of_isParityCheckMatrix`,
  `Papers.arxiv_2212_05887.rank_eq_card_sub_finrank_of_isParityCheckMatrix`,
  `Papers.arxiv_2212_05887.exists_isSidonSet_of_five_le_hammingMinDist`: converse direction
  recovering a Sidon set `T ∪ {0}` of size `|ι| + 1` in `Fintype.card ι - finrank (ZMod 2) C`
  dimensions from any binary linear code `C` of minimum distance at least `5`.
* `Papers.arxiv_2212_05887.goppaPoint`, `Papers.arxiv_2212_05887.goppaPoint_mem_conic`,
  `Papers.arxiv_2212_05887.goppaPoint_mem_conic_char_two`,
  `Papers.arxiv_2212_05887.ncard_goppaPointSet`: Remark `rem:goppa` showing that
  `(1 / g t, t / g t)` lies on `x ^ 2 * g (y / x) + x = 0` for every root-free polynomial
  `g(X) ∈ F_q[X]`.
* `Papers.arxiv_2212_05887.sidonFin4Witness`,
  `Papers.arxiv_2212_05887.sidonFin4Witness_code_params`,
  `Papers.arxiv_2212_05887.sidonFin4Witness_code_nontrivial_and_minDist`,
  `Papers.arxiv_2212_05887.exists_sidonFin4Witness_code_witness`,
  `Papers.arxiv_2212_05887.exists_isSidonSet_of_five_le_hammingMinDist_witness`:
  concrete spanning Sidon set of size `6` in `Fin 4 → ZMod 2` containing `0`, its closed
  `[5, 1, 5]_2` code witness, and the converse `4 × 5` parity-check matrix / Sidon column witness.

## Source correspondence

Formalizes Section 3 (`apn_sidon_dist5.tex`, lines 220–285):
* Parity-check matrix `H_T`, code `C_T`, and permutation-equivalence independence of column
  ordering (lines 222–228): `sidonParityCheckMatrix`, `sidonCode`,
  `isPermutationEquivalent_sidonCode`.
* Lemma `lm:sidon_dist5` (lines 238–243): `five_le_hammingNorm_of_mem_sidonCode`,
  `five_le_hammingMinDist_sidonCode`, `finrank_sidonCode`, `finrank_sidonCode_ge`,
  `finrank_sidonCode_eq_of_span_eq_top`, `sidonCode_params_of_isSidonSet`,
  `isSidonSet_insert_zero_of_isParityCheckMatrix`,
  `rank_eq_card_sub_finrank_of_isParityCheckMatrix`,
  `exists_isSidonSet_of_five_le_hammingMinDist`.
* Remark `rem:goppa` (lines 280–284): `goppaPoint`, `goppaPoint_mem_conic`,
  `goppaPoint_mem_conic_char_two`, `ncard_goppaPointSet`.
* Non-vacuity witnesses for both directions of Lemma `lm:sidon_dist5`
  (Table `tab:smalln`, `n = 4`): `sidonFin4Witness`, `sidonFin4Witness_code_params`,
  `sidonFin4Witness_code_nontrivial_and_minDist`, `exists_sidonFin4Witness_code_witness`,
  `exists_isSidonSet_of_five_le_hammingMinDist_witness`.

## Formalization Notes

* Lemma `lm:sidon_dist5` (`apn_sidon_dist5.tex`, lines 236–240):
  `sidonCode_params_of_isSidonSet` explicitly records the standing spanning reduction
  `Submodule.span (ZMod 2) S = ⊤` from `apn_sidon_dist5.tex:236` (needed for exact equality
  `finrank (sidonCode b e) = S.ncard - 1 - finrank V`; without it, `finrank_sidonCode` gives
  `|ι| - finrank (span T)`) and the nontriviality guard `sidonCode b e ≠ ⊥` (needed because
  `Set.hammingMinDist ⊥ = 0` by totalization when `|S| = n + 1`, witnessed by
  `exists_spanning_sidonSet_code_eq_bot`; unconditionally, `five_le_hammingNorm_of_mem_sidonCode`
  proves every nonzero codeword has weight `≥ 5`).
-/

public section

namespace Papers.arxiv_2212_05887

open Finset Function Matrix

section ParityCheckSidon

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

private lemma zmod2_eq_of_add_eq_zero {α : Type*} [AddCommGroup α] [Module (ZMod 2) α]
    {x y : α} (h : x + y = 0) : x = y := by
  calc x = x + (y + y) := by rw [ZModModule.add_self, add_zero]
    _ = (x + y) + y := (add_assoc x y y).symm
    _ = y := by rw [h, zero_add]

private lemma zmod2_sum_ne_zero_of_linearIndepOn {ι ρ : Type*} {M : Matrix ρ ι (ZMod 2)}
    {t : Finset ι} (ht : t.Nonempty) (hli : LinearIndepOn (ZMod 2) M.col (t : Set ι)) :
    ∑ i ∈ t, M.col i ≠ 0 := by
  intro hsum
  obtain ⟨i₀, hi₀⟩ := ht
  have hc : (1 : ZMod 2) = 0 := by
    simpa using (linearIndepOn_iff'.mp hli) t (fun _ ↦ 1) (Set.Subset.rfl)
      (by simpa using hsum) i₀ hi₀
  exact one_ne_zero hc

private lemma zmod2_linearIndepOn_of_subset_sum_ne_zero {ι ρ : Type*} {M : Matrix ρ ι (ZMod 2)}
    {s : Set ι}
    (hsum : ∀ t : Finset ι, (t : Set ι) ⊆ s → t.Nonempty → ∑ i ∈ t, M.col i ≠ 0) :
    LinearIndepOn (ZMod 2) M.col s := by
  rw [linearIndepOn_iff']
  intro t g hts hgsum k hkt
  by_contra hgk
  let t₁ : Finset ι := t.filter fun i ↦ g i = 1
  have ht₁_sub : t₁ ⊆ t := Finset.filter_subset _ _
  have hk_mem : k ∈ t₁ := by
    refine Finset.mem_filter.mpr ⟨hkt, ?_⟩
    rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) (g k) with h0 | h1
    · exact (hgk h0).elim
    · exact h1
  have ht₁_ne : t₁.Nonempty := ⟨k, hk_mem⟩
  have hsum_eq : ∑ i ∈ t₁, M.col i = ∑ i ∈ t, g i • M.col i := by
    have hsplit : ∑ i ∈ t, g i • M.col i =
        ∑ i ∈ t, if g i = 1 then M.col i else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) (g i) with h | h <;>
        simp [h]
    rw [hsplit, ← Finset.sum_filter]
  exact hsum t₁ (fun x hx ↦ hts (ht₁_sub hx)) ht₁_ne (hsum_eq.trans hgsum)

/-- The parity-check matrix `H_T` associated to an enumeration `e : ι ≃ T` of a subset `T ⊆ V`
and an $\mathbb{F}_2$-basis `b : Module.Basis ρ (ZMod 2) V` (columns are the coordinate vectors of
`e i` with respect to `b`). -/
noncomputable def sidonParityCheckMatrix {ρ ι : Type*}
    (b : Module.Basis ρ (ZMod 2) V) {T : Set V} (e : ι ≃ T) : Matrix ρ ι (ZMod 2) :=
  Matrix.of fun r i ↦ b.repr (e i).1 r

/-- Definitional unfolding of `sidonParityCheckMatrix`. -/
theorem sidonParityCheckMatrix_def {ρ ι : Type*}
    (b : Module.Basis ρ (ZMod 2) V) {T : Set V} (e : ι ≃ T) :
    sidonParityCheckMatrix b e = Matrix.of fun r i ↦ b.repr (e i).1 r := by rfl

/-- Column evaluation of `sidonParityCheckMatrix`: column `i` equals `b.repr (e i).1`. -/
@[simp, grind =]
theorem sidonParityCheckMatrix_col {ρ ι : Type*}
    (b : Module.Basis ρ (ZMod 2) V) {T : Set V} (e : ι ≃ T) (i : ι) :
    (sidonParityCheckMatrix b e).col i = ⇑(b.repr (e i).1) := by rfl

/-- The binary linear code `C_T` checked by `sidonParityCheckMatrix b e`. -/
noncomputable def sidonCode {ρ ι : Type*} [Fintype ι]
    (b : Module.Basis ρ (ZMod 2) V) {T : Set V} (e : ι ≃ T) :
    TauCeti.LinearCode (ZMod 2) ι :=
  (sidonParityCheckMatrix b e).checkedBy

/-- Definitional unfolding of `sidonCode`. -/
theorem sidonCode_def {ρ ι : Type*} [Fintype ι]
    (b : Module.Basis ρ (ZMod 2) V) {T : Set V} (e : ι ≃ T) :
    sidonCode b e = (sidonParityCheckMatrix b e).checkedBy := by rfl

/-- `sidonParityCheckMatrix b e` is a parity-check matrix for `sidonCode b e`. -/
theorem isParityCheckMatrix_sidonCode {ρ ι : Type*} [Fintype ι]
    (b : Module.Basis ρ (ZMod 2) V) {T : Set V} (e : ι ≃ T) :
    (sidonCode b e).IsParityCheckMatrix (sidonParityCheckMatrix b e) := by
  rw [TauCeti.LinearCode.isParityCheckMatrix_def, sidonCode_def]

/-- Membership characterization for `sidonCode b e`: `x ∈ sidonCode b e` iff
`∑ i, x i • (e i).1 = 0` in `V`. -/
@[simp]
theorem mem_sidonCode_iff {ρ ι : Type*} [Fintype ι]
    (b : Module.Basis ρ (ZMod 2) V) {T : Set V} (e : ι ≃ T) (x : ι → ZMod 2) :
    x ∈ sidonCode b e ↔ ∑ i : ι, x i • (e i).1 = 0 := by
  rw [sidonCode_def, Matrix.mem_checkedBy_iff]
  have hmul : (sidonParityCheckMatrix b e) *ᵥ x =
      ⇑(b.repr (∑ i : ι, x i • (e i).1)) := by
    ext r
    simp [Matrix.mulVec_apply, dotProduct, sidonParityCheckMatrix_def, map_sum, map_smul,
      mul_comm]
  rw [hmul]
  constructor
  · intro h
    apply b.repr.injective
    ext r
    have h0 := congrFun h r
    simpa using h0
  · intro h
    rw [h, map_zero]
    rfl

/-- Changing the column ordering `e : ι ≃ T` or basis `b` yields a permutation-equivalent code, so
`C_T` has well-defined length, dimension, and minimum distance independent of ordering. -/
theorem isPermutationEquivalent_sidonCode {ρ ρ' ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (b : Module.Basis ρ (ZMod 2) V) (b' : Module.Basis ρ' (ZMod 2) V)
    {T : Set V} (e : ι ≃ T) (e' : κ ≃ T) :
    TauCeti.IsPermutationEquivalent (sidonCode b e) (sidonCode b' e') := by
  rw [TauCeti.isPermutationEquivalent_iff]
  refine ⟨e.trans e'.symm, ?_⟩
  ext x
  rw [← TauCeti.reindex_def (sidonCode b e) (e.trans e'.symm).symm, TauCeti.mem_reindex]
  constructor
  · rintro ⟨y, hy, hyx⟩
    rw [mem_sidonCode_iff] at hy ⊢
    have hsum : ∑ i : κ, x i • (e' i).1 = ∑ j : ι, y j • (e j).1 := by
      refine Fintype.sum_equiv (e'.trans e.symm) _ _ fun i ↦ ?_
      rw [← hyx i]
      simp
    exact hsum.trans hy
  · intro hx
    refine ⟨fun j ↦ x ((e.trans e'.symm) j), ?_, fun i ↦ by simp⟩
    rw [mem_sidonCode_iff] at hx ⊢
    have hsum : ∑ j : ι, x ((e.trans e'.symm) j) • (e j).1 = ∑ i : κ, x i • (e' i).1 := by
      refine Fintype.sum_equiv (e.trans e'.symm) _ _ fun j ↦ ?_
      simp
    exact hsum.trans hx

/-- Rank of `sidonParityCheckMatrix b e` equals the $\mathbb{F}_2$-dimension of
`span (ZMod 2) T`. -/
theorem rank_sidonParityCheckMatrix {ρ ι : Type*} [Fintype ι]
    (b : Module.Basis ρ (ZMod 2) V) {T : Set V} (e : ι ≃ T) :
    (sidonParityCheckMatrix b e).rank = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) T) := by
  let reprFun : V ≃ₗ[ZMod 2] (ρ →₀ ZMod 2) := b.repr
  let coeFun : (ρ →₀ ZMod 2) →ₗ[ZMod 2] (ρ → ZMod 2) := Finsupp.lcoeFun
  let φ : V →ₗ[ZMod 2] (ρ → ZMod 2) := coeFun.comp reprFun.toLinearMap
  have hφ_inj : Function.Injective φ :=
    DFunLike.coe_injective.comp reprFun.injective
  have hcol_span : Submodule.span (ZMod 2) (Set.range (sidonParityCheckMatrix b e).col) =
      (Submodule.span (ZMod 2) T).map φ := by
    rw [Submodule.map_span]
    congr 1
    ext v
    simp only [Set.mem_range, Set.mem_image, sidonParityCheckMatrix_col]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨(e i).1, (e i).2, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨e.symm ⟨u, hu⟩, by simp [φ, reprFun, coeFun]⟩
  rw [Matrix.rank_eq_finrank_span_cols, hcol_span]
  exact (Submodule.equivMapOfInjective φ hφ_inj (Submodule.span (ZMod 2) T)).finrank_eq.symm

/-- Dimension formula for `sidonCode b e`: `finrank C_T = |ι| - finrank (span T)`. -/
theorem finrank_sidonCode {ρ ι : Type*} [Fintype ι]
    (b : Module.Basis ρ (ZMod 2) V) {T : Set V} (e : ι ≃ T) :
    Module.finrank (ZMod 2) (sidonCode b e) =
      Fintype.card ι - Module.finrank (ZMod 2) (Submodule.span (ZMod 2) T) := by
  rw [sidonCode_def, Matrix.finrank_checkedBy, rank_sidonParityCheckMatrix]

/-- When `T` spans `V` (for instance when `S = T ∪ {0}` is a complete Sidon set in `V`),
`finrank (sidonCode b e) = Fintype.card ι - Module.finrank (ZMod 2) V`. -/
theorem finrank_sidonCode_eq_of_span_eq_top {ρ ι : Type*} [Fintype ι]
    (b : Module.Basis ρ (ZMod 2) V) {T : Set V} (e : ι ≃ T)
    (hspan : Submodule.span (ZMod 2) T = ⊤) :
    Module.finrank (ZMod 2) (sidonCode b e) = Fintype.card ι - Module.finrank (ZMod 2) V := by
  rw [finrank_sidonCode, hspan, finrank_top]

/-- In general, `Fintype.card ι - Module.finrank (ZMod 2) V ≤ finrank (sidonCode b e)`. -/
theorem finrank_sidonCode_ge {ρ ι : Type*} [Module.Finite (ZMod 2) V] [Fintype ι]
    (b : Module.Basis ρ (ZMod 2) V) {T : Set V} (e : ι ≃ T) :
    Fintype.card ι - Module.finrank (ZMod 2) V ≤ Module.finrank (ZMod 2) (sidonCode b e) := by
  rw [finrank_sidonCode]
  have hle := Submodule.finrank_le (Submodule.span (ZMod 2) T)
  omega

/-- If `S ⊆ V` is a Sidon set containing `0` and `T = S \ {0}`, then every nonempty subset of
`T` of size at most `4` has nonzero sum, equivalently `sidonCode b e` has minimum distance
`≥ 5` (provided `sidonCode b e ≠ ⊥`; in fact every nonzero codeword has weight `≥ 5`). -/
theorem five_le_hammingNorm_of_mem_sidonCode {ρ ι : Type*} [Fintype ι]
    (b : Module.Basis ρ (ZMod 2) V) {S : Set V} (hS : IsSidonSet S) (h0 : (0 : V) ∈ S)
    (e : ι ≃ ↑(S \ {0})) {x : ι → ZMod 2} (hx : x ∈ sidonCode b e) (hx0 : x ≠ 0) :
    5 ≤ hammingNorm x := by
  classical
  have hmem := (mem_sidonCode_iff b e x).mp hx
  set supp : Finset ι := Finset.univ.filter fun i ↦ x i ≠ 0
  have hcard : #supp = hammingNorm x := rfl
  have hsupp_sum : ∑ i ∈ supp, (e i).1 = 0 := by
    have h1 : ∑ i ∈ supp, (e i).1 = ∑ i : ι, x i • (e i).1 := by
      calc ∑ i ∈ supp, (e i).1 = ∑ i ∈ supp, x i • (e i).1 := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hne : x i ≠ 0 := (Finset.mem_filter.mp hi).2
            rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) (x i) with hr0 | hr1
            · exact (hne hr0).elim
            · simp [hr1]
        _ = ∑ i : ι, x i • (e i).1 := by
            refine Finset.sum_subset (Finset.subset_univ supp) fun i _ hi ↦ ?_
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
            simp [hi]
    exact h1.trans hmem
  have hsupp_ne : supp.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have h1 : #supp ≠ 1 := by
    intro hc1
    obtain ⟨i, hsi⟩ := Finset.card_eq_one.mp hc1
    rw [hsi, Finset.sum_singleton] at hsupp_sum
    exact (e i).2.2 hsupp_sum
  have h2 : #supp ≠ 2 := by
    intro hc2
    obtain ⟨i, j, hij, hsij⟩ := Finset.card_eq_two.mp hc2
    rw [hsij, Finset.sum_pair hij] at hsupp_sum
    have heq : (e i).1 = (e j).1 := zmod2_eq_of_add_eq_zero hsupp_sum
    exact hij (e.injective (Subtype.ext heq))
  have h3 : #supp ≠ 3 := by
    intro hc3
    obtain ⟨i, s2, his2, hs3, hc2⟩ := Finset.card_eq_succ.mp hc3
    obtain ⟨j, k, hjk, hs2⟩ := Finset.card_eq_two.mp hc2
    have his2' : i ∉ ({j, k} : Finset ι) := hs2 ▸ his2
    have hij : i ≠ j := fun h ↦ his2' (by simp [h])
    have hik : i ≠ k := fun h ↦ his2' (by simp [h])
    rw [← hs3, Finset.sum_insert his2, hs2, Finset.sum_pair hjk] at hsupp_sum
    have hsum' : (e i).1 + (e j).1 = (e k).1 + (0 : V) := by
      rw [add_zero]
      exact zmod2_eq_of_add_eq_zero (by rw [add_assoc]; exact hsupp_sum)
    rcases isSidonSet_iff.mp hS (e i).2.1 (e j).2.1 (e k).2.1 h0 hsum' with
      ⟨hik', _⟩ | ⟨hi0, _⟩ | ⟨hij', hk0⟩
    · exact hik (e.injective (Subtype.ext hik'))
    · exact (e i).2.2 hi0
    · exact (e k).2.2 hk0
  have h4 : #supp ≠ 4 := by
    intro hc4
    obtain ⟨i, s3, his3, hs4, hc3⟩ := Finset.card_eq_succ.mp hc4
    obtain ⟨j, s2, hjs2, hs3, hc2⟩ := Finset.card_eq_succ.mp hc3
    obtain ⟨k, l, hkl, hs2⟩ := Finset.card_eq_two.mp hc2
    have hjs2' : j ∉ ({k, l} : Finset ι) := hs2 ▸ hjs2
    have his3' : i ∉ insert j ({k, l} : Finset ι) := by rwa [← hs2, hs3]
    have hij : i ≠ j := fun h ↦ his3' (by simp [h])
    have hik : i ≠ k := fun h ↦ his3' (by simp [h])
    have hil : i ≠ l := fun h ↦ his3' (by simp [h])
    rw [← hs4, Finset.sum_insert his3, ← hs3, Finset.sum_insert hjs2, hs2,
      Finset.sum_pair hkl] at hsupp_sum
    have hsum' : (e i).1 + (e j).1 = (e k).1 + (e l).1 := by
      exact zmod2_eq_of_add_eq_zero (by
        calc ((e i).1 + (e j).1) + ((e k).1 + (e l).1) =
              (e i).1 + ((e j).1 + ((e k).1 + (e l).1)) := by abel
          _ = 0 := hsupp_sum)
    rcases isSidonSet_iff.mp hS (e i).2.1 (e j).2.1 (e k).2.1 (e l).2.1 hsum' with
      ⟨hik', _⟩ | ⟨hil', _⟩ | ⟨hij', _⟩
    · exact hik (e.injective (Subtype.ext hik'))
    · exact hil (e.injective (Subtype.ext hil'))
    · exact hij (e.injective (Subtype.ext hij'))
  have hpos : 0 < #supp := hsupp_ne.card_pos
  rw [← hcard]
  omega

/-- Forward direction of Lemma `lm:sidon_dist5`: if `S ⊆ V` is a Sidon set containing `0` and
`T = S \ {0}` indexes a nontrivial code `sidonCode b e ≠ ⊥`, then
`5 ≤ hammingMinDist (sidonCode b e)`. -/
theorem five_le_hammingMinDist_sidonCode {ρ ι : Type*} [Fintype ι]
    (b : Module.Basis ρ (ZMod 2) V) {S : Set V} (hS : IsSidonSet S) (h0 : (0 : V) ∈ S)
    (e : ι ≃ ↑(S \ {0})) (hne : sidonCode b e ≠ ⊥) :
    5 ≤ (sidonCode b e : Set (ι → ZMod 2)).hammingMinDist := by
  have hne' : (sidonCode b e).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hne (Submodule.toAddSubgroup_injective h)
  rw [show (sidonCode b e : Set (ι → ZMod 2)) = ((sidonCode b e).toAddSubgroup : Set _) from rfl,
    Set.le_hammingMinDist_iff_hammingNorm hne']
  intro x hx hx0
  exact five_le_hammingNorm_of_mem_sidonCode b hS h0 e hx hx0

/-- Bundled forward direction of Lemma `lm:sidon_dist5`: if `S ⊆ V` is a Sidon set containing `0`
and spanning `V`, with `e : ι ≃ ↑(S \ {0})` and nontrivial `sidonCode b e ≠ ⊥`, then `S` is
finite of cardinality `Fintype.card ι + 1`, `finrank (ZMod 2) (sidonCode b e) = S.ncard - 1 -
Module.finrank (ZMod 2) V`, and `5 ≤ (sidonCode b e : Set (ι → ZMod 2)).hammingMinDist`. -/
theorem sidonCode_params_of_isSidonSet {ρ ι : Type*} [Fintype ι]
    (b : Module.Basis ρ (ZMod 2) V) {S : Set V} (hS : IsSidonSet S) (h0 : (0 : V) ∈ S)
    (hspan : Submodule.span (ZMod 2) S = ⊤) (e : ι ≃ ↑(S \ {0})) (hne : sidonCode b e ≠ ⊥) :
    Fintype.card ι = S.ncard - 1 ∧
      Module.finrank (ZMod 2) (sidonCode b e) = S.ncard - 1 - Module.finrank (ZMod 2) V ∧
      5 ≤ (sidonCode b e : Set (ι → ZMod 2)).hammingMinDist := by
  have hfin_diff : (S \ {0}).Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv ι e)
  have hS_eq : insert (0 : V) (S \ {0}) = S := by
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem h0]
  have hncard_diff : (S \ {0}).ncard = Fintype.card ι := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_eq_fintype_card]
  have h0_not : (0 : V) ∉ S \ {0} := fun h ↦ h.2 rfl
  have hncard_S : S.ncard = Fintype.card ι + 1 := by
    rw [← hS_eq, Set.ncard_insert_of_notMem h0_not hfin_diff, hncard_diff]
  have hcard : Fintype.card ι = S.ncard - 1 := by omega
  have hspan_diff : Submodule.span (ZMod 2) (S \ {0}) = ⊤ := by
    calc Submodule.span (ZMod 2) (S \ {0})
        = Submodule.span (ZMod 2) (insert (0 : V) (S \ {0})) :=
          (Submodule.span_insert_zero).symm
      _ = Submodule.span (ZMod 2) S := by rw [hS_eq]
      _ = ⊤ := hspan
  have hdim : Module.finrank (ZMod 2) (sidonCode b e) =
      S.ncard - 1 - Module.finrank (ZMod 2) V := by
    rw [finrank_sidonCode_eq_of_span_eq_top b e hspan_diff, hcard]
  exact ⟨hcard, hdim, five_le_hammingMinDist_sidonCode b hS h0 e hne⟩

/-- Converse direction of Lemma `lm:sidon_dist5`: if `C ≤ ι → ZMod 2` is a binary linear code of
minimum distance `≥ 5` with parity-check matrix `H : Matrix ρ ι (ZMod 2)`, then the column set
`T = Set.range H.col` together with `0` is a Sidon set in `ρ → ZMod 2` of cardinality
`Fintype.card ι + 1`. Moreover, when `H` has linearly independent rows (`rank = Fintype.card ρ`),
the ambient dimension is `Fintype.card ι - Module.finrank (ZMod 2) C`. -/
theorem isSidonSet_insert_zero_of_isParityCheckMatrix {ρ ι : Type*} [Fintype ι]
    {C : TauCeti.LinearCode (ZMod 2) ι} {H : Matrix ρ ι (ZMod 2)}
    (hH : C.IsParityCheckMatrix H)
    (hd : 5 ≤ (C : Set (ι → ZMod 2)).hammingMinDist) :
    IsSidonSet (insert (0 : ρ → ZMod 2) (Set.range H.col)) ∧
      Function.Injective H.col ∧
      (0 : ρ → ZMod 2) ∉ Set.range H.col ∧
      (insert (0 : ρ → ZMod 2) (Set.range H.col)).ncard = Fintype.card ι + 1 := by
  classical
  have hC : C ≠ ⊥ := by
    intro hbot
    have hsub : (C : Set (ι → ZMod 2)).Subsingleton := by
      rw [hbot]; exact Set.subsingleton_singleton
    have h0 : (C : Set (ι → ZMod 2)).hammingMinDist = 0 :=
      Set.hammingMinDist_eq_zero_of_subsingleton hsub
    omega
  have hli : ∀ s : Set ι, s.ncard < 5 → LinearIndepOn (ZMod 2) H.col s :=
    (TauCeti.LinearCode.le_hammingMinDist_iff_linearIndepOn_col hC hH (by decide)).mp hd
  have hcol_ne : ∀ i : ι, H.col i ≠ 0 := fun i ↦ by
    have hli1 : LinearIndepOn (ZMod 2) H.col (({i} : Finset ι) : Set ι) := by
      simpa using hli {i} (by simp)
    have h := zmod2_sum_ne_zero_of_linearIndepOn (Finset.singleton_nonempty i) hli1
    simpa using h
  have hcol_inj : Function.Injective H.col := by
    intro i j hij
    by_contra hne
    have hli2 : LinearIndepOn (ZMod 2) H.col (({i, j} : Finset ι) : Set ι) := by
      simpa using hli {i, j} (by
        have := Set.ncard_insert_le i {j}
        rw [Set.ncard_singleton] at this; omega)
    have hsum := zmod2_sum_ne_zero_of_linearIndepOn ⟨i, Finset.mem_insert_self i {j}⟩ hli2
    rw [Finset.sum_pair hne, hij, ZModModule.add_self] at hsum
    exact hsum rfl
  have h0_not : (0 : ρ → ZMod 2) ∉ Set.range H.col := by
    rintro ⟨i, hi⟩; exact hcol_ne i hi
  have h4_ne : ∀ a b c d : ι, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      H.col a + H.col b ≠ H.col c + H.col d := by
    intro a b c d hab hac had hbc hbd hcd habcd
    have ht_card : ({a, b, c, d} : Finset ι).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
    have ht_ncard : (({a, b, c, d} : Finset ι) : Set ι).ncard < 5 := by
      rw [Set.ncard_coe_finset, ht_card]; decide
    have hsum_t : ∑ i ∈ ({a, b, c, d} : Finset ι), H.col i = 0 := by
      rw [Finset.sum_insert (by simp [hab, hac, had]),
        Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_pair hcd]
      have h1 : H.col a + H.col b + (H.col c + H.col d) = 0 := by
        rw [habcd, ZModModule.add_self]
      calc H.col a + (H.col b + (H.col c + H.col d)) =
            H.col a + H.col b + (H.col c + H.col d) := by abel
        _ = 0 := h1
    exact zmod2_sum_ne_zero_of_linearIndepOn ⟨a, Finset.mem_insert_self a _⟩ (hli _ ht_ncard)
      hsum_t
  have h3_ne : ∀ a b c : ι, a ≠ b → a ≠ c → b ≠ c → H.col a + H.col b ≠ H.col c := by
    intro a b c hab hac hbc habc
    have ht_card : ({a, b, c} : Finset ι).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    have ht_ncard : (({a, b, c} : Finset ι) : Set ι).ncard < 5 := by
      rw [Set.ncard_coe_finset, ht_card]; decide
    have hsum_t : ∑ i ∈ ({a, b, c} : Finset ι), H.col i = 0 := by
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, ← add_assoc,
        habc, ZModModule.add_self]
    exact zmod2_sum_ne_zero_of_linearIndepOn ⟨a, Finset.mem_insert_self a _⟩ (hli _ ht_ncard)
      hsum_t
  have hsidon : IsSidonSet (insert (0 : ρ → ZMod 2) (Set.range H.col)) := by
    rw [isSidonSet_iff]
    intro x hx y hy z hz w hw hsum
    have h3 : ∀ a b c : ι, H.col a + H.col b ≠ H.col c := fun a b c habc ↦ by
      by_cases hab : a = b
      · subst hab; rw [ZModModule.add_self] at habc; exact hcol_ne c habc.symm
      · by_cases hac : a = c
        · subst hac
          exact hcol_ne b (by
            have h := congrArg (H.col a + ·) habc
            simpa [← add_assoc, ZModModule.add_self] using h)
        · by_cases hbc : b = c
          · subst hbc
            exact hcol_ne a (by simpa [add_assoc, ZModModule.add_self] using habc)
          · exact h3_ne a b c hab hac hbc habc
    have h4 : ∀ a b c d : ι, H.col a + H.col b = H.col c + H.col d →
        (H.col a = H.col c ∧ H.col b = H.col d) ∨
        (H.col a = H.col d ∧ H.col b = H.col c) ∨
        (H.col a = H.col b ∧ H.col c = H.col d) := fun a b c d habcd ↦ by
      by_cases hab : a = b
      · subst hab; rw [ZModModule.add_self] at habcd
        exact Or.inr (Or.inr ⟨rfl, zmod2_eq_of_add_eq_zero habcd.symm⟩)
      · by_cases hac : a = c
        · subst hac; exact Or.inl ⟨rfl, congrArg H.col (hcol_inj (add_left_cancel habcd))⟩
        · by_cases had : a = d
          · subst had; exact Or.inr (Or.inl ⟨rfl, congrArg H.col (hcol_inj (by
              rw [add_comm (H.col c) (H.col a)] at habcd; exact add_left_cancel habcd))⟩)
          · by_cases hbc : b = c
            · subst hbc; exact Or.inr (Or.inl ⟨congrArg H.col (hcol_inj (by
                rw [add_comm (H.col a) (H.col b)] at habcd
                exact (add_left_cancel habcd.symm).symm)), rfl⟩)
            · by_cases hbd : b = d
              · subst hbd; exact Or.inl ⟨congrArg H.col (hcol_inj (add_right_cancel habcd)), rfl⟩
              · by_cases hcd : c = d
                · subst hcd; rw [ZModModule.add_self] at habcd
                  exact (hab (hcol_inj (zmod2_eq_of_add_eq_zero habcd))).elim
                · exact (h4_ne a b c d hab hac had hbc hbd hcd habcd).elim
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨a, rfl⟩ <;>
      rcases Set.mem_insert_iff.mp hy with rfl | ⟨b, rfl⟩ <;>
      rcases Set.mem_insert_iff.mp hz with rfl | ⟨c, rfl⟩ <;>
      rcases Set.mem_insert_iff.mp hw with rfl | ⟨d, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · rw [zero_add, zero_add] at hsum; exact (hcol_ne d hsum.symm).elim
    · rw [zero_add, add_zero] at hsum; exact (hcol_ne c hsum.symm).elim
    · rw [zero_add] at hsum
      exact Or.inr (Or.inr ⟨rfl, zmod2_eq_of_add_eq_zero hsum.symm⟩)
    · rw [zero_add, zero_add] at hsum; exact (hcol_ne b hsum).elim
    · rw [zero_add, zero_add] at hsum; exact Or.inl ⟨rfl, hsum⟩
    · rw [zero_add, add_zero] at hsum; exact Or.inr (Or.inl ⟨rfl, hsum⟩)
    · rw [zero_add] at hsum; exact (h3 c d b hsum.symm).elim
    · rw [add_zero, zero_add] at hsum; exact (hcol_ne a hsum).elim
    · rw [add_zero, zero_add] at hsum; exact Or.inr (Or.inl ⟨hsum, rfl⟩)
    · rw [add_zero, add_zero] at hsum; exact Or.inl ⟨hsum, rfl⟩
    · rw [add_zero] at hsum; exact (h3 c d a hsum.symm).elim
    · rw [add_zero] at hsum; exact Or.inr (Or.inr ⟨zmod2_eq_of_add_eq_zero hsum, rfl⟩)
    · rw [zero_add] at hsum; exact (h3 a b d hsum).elim
    · rw [add_zero] at hsum; exact (h3 a b c hsum).elim
    · exact h4 a b c d hsum
  have hncard : (insert (0 : ρ → ZMod 2) (Set.range H.col)).ncard = Fintype.card ι + 1 := by
    rw [Set.ncard_insert_of_notMem h0_not, Set.ncard_range_of_injective hcol_inj,
      Nat.card_eq_fintype_card]
  exact ⟨hsidon, hcol_inj, h0_not, hncard⟩

/-- Dimension relation for a full-row-rank parity-check matrix `H : Matrix (Fin r) ι (ZMod 2)`:
if `H` has linearly independent rows, then `r = Fintype.card ι - Module.finrank (ZMod 2) C`. -/
theorem rank_eq_card_sub_finrank_of_isParityCheckMatrix {r : ℕ} {ι : Type*} [Fintype ι]
    {C : TauCeti.LinearCode (ZMod 2) ι} {H : Matrix (Fin r) ι (ZMod 2)}
    (hH : C.IsParityCheckMatrix H) (hrows : LinearIndependent (ZMod 2) H.row) :
    r = Fintype.card ι - Module.finrank (ZMod 2) C := by
  have hrank : H.rank = r := by
    rw [Matrix.rank_eq_finrank_span_row]
    let b := Module.Basis.span hrows
    simpa [Fintype.card_fin] using Module.finrank_eq_card_basis b
  have hdim : Module.finrank (ZMod 2) C = Fintype.card ι - H.rank := by
    rw [← (TauCeti.LinearCode.isParityCheckMatrix_def C H).mp hH, Matrix.finrank_checkedBy]
  have hle : H.rank ≤ Fintype.card ι := H.rank_le_card_width
  omega

/-- Bundled converse direction of Lemma `lm:sidon_dist5`: every binary linear code `C` of minimum
distance at least `5` admits a full-row-rank parity-check matrix `H` with `|ι| - finrank C` rows
whose columns together with `0` form a Sidon set of size `|ι| + 1`. -/
theorem exists_isSidonSet_of_five_le_hammingMinDist {ι : Type*} [Fintype ι]
    {C : TauCeti.LinearCode (ZMod 2) ι}
    (hd : 5 ≤ (C : Set (ι → ZMod 2)).hammingMinDist) :
    ∃ H : Matrix (Fin (Fintype.card ι - Module.finrank (ZMod 2) C)) ι (ZMod 2),
      C.IsParityCheckMatrix H ∧ LinearIndependent (ZMod 2) H.row ∧
      IsSidonSet (insert (0 : Fin (Fintype.card ι - Module.finrank (ZMod 2) C) → ZMod 2)
        (Set.range H.col)) ∧
      Function.Injective H.col ∧
      (0 : Fin (Fintype.card ι - Module.finrank (ZMod 2) C) → ZMod 2) ∉ Set.range H.col ∧
      (insert (0 : Fin (Fintype.card ι - Module.finrank (ZMod 2) C) → ZMod 2)
        (Set.range H.col)).ncard = Fintype.card ι + 1 := by
  obtain ⟨H, hH, hrows⟩ := TauCeti.LinearCode.exists_isParityCheckMatrix C
  obtain ⟨hsidon, hinj, h0not, hncard⟩ := isSidonSet_insert_zero_of_isParityCheckMatrix hH hd
  exact ⟨H, hH, hrows, hsidon, hinj, h0not, hncard⟩

end ParityCheckSidon

section GoppaConic

open Polynomial

/-- Point `(1 / g(t), t / g(t))` in `F × F` arising from columns `(1/g(t), t/g(t))` of the binary
Goppa code `Γ(L, g)` parity-check matrix (Remark `rem:goppa`). -/
noncomputable def goppaPoint {F : Type*} [Field F] (g : Polynomial F) (t : F) : F × F :=
  (1 / g.eval t, t / g.eval t)

/-- Definitional unfolding of `goppaPoint`. -/
theorem goppaPoint_def {F : Type*} [Field F] (g : Polynomial F) (t : F) :
    goppaPoint g t = (1 / g.eval t, t / g.eval t) := by rfl

/-- For any polynomial `g(X) ∈ F[X]` with `g(t) ≠ 0`, the Goppa point
`(x, y) = (1 / g(t), t / g(t))` satisfies `x^2 * g(y / x) - x = 0` (matching Remark `rem:goppa`
when `g` is quadratic). -/
theorem goppaPoint_mem_conic {F : Type*} [Field F] (g : Polynomial F)
    {t : F} (hgt : g.eval t ≠ 0) :
    let p := goppaPoint g t
    p.1 ≠ 0 ∧ p.1 ^ 2 * g.eval (p.2 / p.1) - p.1 = 0 := by
  dsimp only [goppaPoint]
  have h1 : (1 / g.eval t : F) ≠ 0 := one_div_ne_zero hgt
  refine ⟨h1, ?_⟩
  have hdiv : (t / g.eval t) / (1 / g.eval t) = t := by field_simp [hgt]
  rw [hdiv]
  have hsq : (1 / g.eval t) ^ 2 * g.eval t = 1 / g.eval t := by field_simp [hgt]
  rw [hsq, sub_self]

/-- Characteristic-2 sign form of `goppaPoint_mem_conic`: `x ^ 2 * g.eval (y / x) + x = 0`. -/
theorem goppaPoint_mem_conic_char_two {F : Type*} [Field F] [CharP F 2]
    (g : Polynomial F) {t : F} (hgt : g.eval t ≠ 0) :
    let p := goppaPoint g t
    p.1 ^ 2 * g.eval (p.2 / p.1) + p.1 = 0 := by
  have h := goppaPoint_mem_conic g hgt
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  dsimp only at h ⊢
  linear_combination h.2 + (goppaPoint g t).1 * h2

/-- The full binary Goppa point set `{(0, 0)} ∪ {goppaPoint g t | t ∈ F}` has cardinality
`Fintype.card F + 1` whenever `g` is quadratic and irreducible over `F` (so `g.eval t ≠ 0`
for all `t ∈ F` and `t ↦ (1 / g(t), t / g(t))` is injective). -/
theorem ncard_goppaPointSet {F : Type*} [Field F] [Fintype F]
    {g : Polynomial F} (hirr : Irreducible g) (hdeg : g.natDegree = 2) :
    let S : Set (F × F) := insert (0, 0) (Set.range (goppaPoint g))
    S.ncard = Fintype.card F + 1 := by
  dsimp only
  have hroot : ∀ t : F, g.eval t ≠ 0 := fun t ht ↦ by
    have hdeg1 :=
      Polynomial.degree_eq_one_of_irreducible_of_root hirr (Polynomial.IsRoot.def.mpr ht)
    rw [Polynomial.degree_eq_natDegree hirr.ne_zero, hdeg] at hdeg1
    norm_num at hdeg1
  have hinj : Function.Injective (goppaPoint g) := by
    intro t₁ t₂ heq
    have h1 : 1 / g.eval t₁ = 1 / g.eval t₂ := congrArg Prod.fst heq
    have h2 : t₁ / g.eval t₁ = t₂ / g.eval t₂ := congrArg Prod.snd heq
    have hge : g.eval t₁ = g.eval t₂ := by
      have := congrArg Inv.inv h1
      simpa using this
    rw [hge] at h2
    exact mul_right_cancel₀ (inv_ne_zero (hroot t₂)) (by simpa [div_eq_mul_inv] using h2)
  have h0_not : (0, 0) ∉ Set.range (goppaPoint g) := by
    rintro ⟨t, ht⟩
    have h1 := congrArg Prod.fst ht
    simp [goppaPoint, hroot t] at h1
  rw [Set.ncard_insert_of_notMem h0_not, Set.ncard_range_of_injective hinj,
    Nat.card_eq_fintype_card]

end GoppaConic

section SmallSidonWitness

/-- Concrete complete Sidon set of size `6` in `Fin 4 → ZMod 2` spanning the space, yielding a
`[5, 1, 5]` binary repetition parity-check code via `sidonCode`. -/
def sidonFin4Witness : Set (Fin 4 → ZMod 2) :=
  {![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 1, 1, 1]}

/-- `sidonFin4Witness` is a Sidon set containing `0` and spanning `Fin 4 → ZMod 2`, satisfying all
hypotheses of `finrank_sidonCode_eq_of_span_eq_top` and `five_le_hammingMinDist_sidonCode`. -/
theorem sidonFin4Witness_code_params :
    IsSidonSet sidonFin4Witness ∧
    (0 : Fin 4 → ZMod 2) ∈ sidonFin4Witness ∧
    Submodule.span (ZMod 2) (sidonFin4Witness \ {0}) = ⊤ := by
  refine ⟨?_, ?_, ?_⟩
  · have hS : IsSidonSet (({![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0],
        ![0, 0, 0, 1], ![1, 1, 1, 1]} : Finset (Fin 4 → ZMod 2)) : Set (Fin 4 → ZMod 2)) := by
      decide
    simpa only [sidonFin4Witness, Finset.coe_insert, Finset.coe_singleton] using hS
  · exact Or.inl (by decide)
  · rw [eq_top_iff]
    intro v _
    have hv : v = v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0] +
        v 2 • ![0, 0, 1, 0] + v 3 • ![0, 0, 0, 1] := by
      ext i; fin_cases i <;> simp
    have hmem : ∀ u : Fin 4 → ZMod 2, u ∈ ({![1, 0, 0, 0], ![0, 1, 0, 0],
        ![0, 0, 1, 0], ![0, 0, 0, 1]} : Set (Fin 4 → ZMod 2)) →
        u ∈ sidonFin4Witness \ {0} := by
      intro u hu
      refine ⟨?_, ?_⟩
      · rcases hu with rfl | rfl | rfl | rfl <;> simp [sidonFin4Witness]
      · rcases hu with rfl | rfl | rfl | rfl <;> decide
    rw [hv]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (hmem _ (by simp)))

/-- Non-vacuity witness for `sidonCode_params_of_isSidonSet`, `finrank_sidonCode_eq_of_span_eq_top`,
and `five_le_hammingMinDist_sidonCode`: `sidonFin4Witness` induces a nontrivial `[5, 1, 5]_2` code
via `sidonCode`. -/
theorem sidonFin4Witness_code_nontrivial_and_minDist {ι : Type*} [Fintype ι]
    (e : ι ≃ ↑(sidonFin4Witness \ {0})) :
    let b := Pi.basisFun (ZMod 2) (Fin 4)
    Fintype.card ι = 5 ∧
      sidonCode b e ≠ ⊥ ∧
      Module.finrank (ZMod 2) (sidonCode b e) = 1 ∧
      5 ≤ (sidonCode b e : Set (ι → ZMod 2)).hammingMinDist := by
  let b := Pi.basisFun (ZMod 2) (Fin 4)
  let s5 : Finset (Fin 4 → ZMod 2) :=
    {![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 1, 1, 1]}
  have hs5_eq : (s5 : Set (Fin 4 → ZMod 2)) = sidonFin4Witness \ {0} := by
    ext v
    simp only [s5, sidonFin4Witness, Finset.coe_insert, Finset.coe_singleton, Set.mem_sdiff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by decide, by decide⟩
    · rintro ⟨(rfl | rfl | rfl | rfl | rfl | rfl), hv0⟩
      · exact (hv0 (by decide)).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hcard : Fintype.card ι = 5 := by
    have hs5_card : s5.card = 5 := by decide
    rw [← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_coe_set_eq, ← hs5_eq,
      Set.ncard_coe_finset, hs5_card]
  obtain ⟨hS, h0, hspan⟩ := sidonFin4Witness_code_params
  have hdim : Module.finrank (ZMod 2) (sidonCode b e) = 1 := by
    rw [finrank_sidonCode_eq_of_span_eq_top b e hspan, hcard, Module.finrank_fin_fun]
  have hne : sidonCode b e ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  have hd : 5 ≤ (sidonCode b e : Set (ι → ZMod 2)).hammingMinDist :=
    five_le_hammingMinDist_sidonCode b hS h0 e hne
  exact ⟨hcard, hne, hdim, hd⟩

/-- Closed non-vacuity witness for the forward direction of Lemma `lm:sidon_dist5`:
`sidonFin4Witness` has cardinality `6` and yields a concrete `[5, 1, 5]_2` binary linear code
over `Fin 5` via `sidonCode` and `sidonCode_params_of_isSidonSet`. -/
theorem exists_sidonFin4Witness_code_witness :
    sidonFin4Witness.ncard = 6 ∧
      ∃ e : Fin 5 ≃ ↑(sidonFin4Witness \ {0}),
        let C := sidonCode (Pi.basisFun (ZMod 2) (Fin 4)) e
        Fintype.card (Fin 5) = sidonFin4Witness.ncard - 1 ∧
          C ≠ ⊥ ∧
          Module.finrank (ZMod 2) C = 1 ∧
          5 ≤ (C : Set (Fin 5 → ZMod 2)).hammingMinDist := by
  let s6 : Finset (Fin 4 → ZMod 2) :=
    {![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 1, 1, 1]}
  have hs6_eq : (s6 : Set (Fin 4 → ZMod 2)) = sidonFin4Witness := by
    simp only [s6, sidonFin4Witness, Finset.coe_insert, Finset.coe_singleton]
  have hncard6 : sidonFin4Witness.ncard = 6 := by
    rw [← hs6_eq, Set.ncard_coe_finset]
    decide
  let s5 : Finset (Fin 4 → ZMod 2) :=
    {![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 1, 1, 1]}
  have hs5_eq : (s5 : Set (Fin 4 → ZMod 2)) = sidonFin4Witness \ {0} := by
    ext v
    simp only [s5, sidonFin4Witness, Finset.coe_insert, Finset.coe_singleton, Set.mem_sdiff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by decide, by decide⟩
    · rintro ⟨(rfl | rfl | rfl | rfl | rfl | rfl), hv0⟩
      · exact (hv0 (by decide)).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  let e : Fin 5 ≃ ↑(sidonFin4Witness \ {0}) :=
    (s5.equivFinOfCardEq (by decide)).symm.trans
      (Equiv.subtypeEquivRight fun x ↦ by rw [← Finset.mem_coe, hs5_eq])
  obtain ⟨_, hne, hdim, hd⟩ := sidonFin4Witness_code_nontrivial_and_minDist e
  obtain ⟨hS, h0, hspan_diff⟩ := sidonFin4Witness_code_params
  have hspan : Submodule.span (ZMod 2) sidonFin4Witness = ⊤ :=
    eq_top_iff.mpr (hspan_diff ▸ Submodule.span_mono Set.sdiff_subset)
  obtain ⟨hcard, _, _⟩ :=
    sidonCode_params_of_isSidonSet (Pi.basisFun (ZMod 2) (Fin 4)) hS h0 hspan e hne
  exact ⟨hncard6, e, hcard, hne, hdim, hd⟩

/-- Closed non-vacuity witness for the converse direction of Lemma `lm:sidon_dist5`:
applying `exists_isSidonSet_of_five_le_hammingMinDist` to the concrete `[5, 1, 5]_2` code `C`
produces a full-row-rank `4 × 5` binary parity-check matrix `H` whose columns together with `0`
form a Sidon set of cardinality `6` in `Fin 4 → ZMod 2`. -/
theorem exists_isSidonSet_of_five_le_hammingMinDist_witness :
    ∃ (C : TauCeti.LinearCode (ZMod 2) (Fin 5)) (H : Matrix (Fin 4) (Fin 5) (ZMod 2)),
      (∃ e : Fin 5 ≃ ↑(sidonFin4Witness \ {0}),
        C = sidonCode (Pi.basisFun (ZMod 2) (Fin 4)) e) ∧
      C ≠ ⊥ ∧
      Module.finrank (ZMod 2) C = 1 ∧
      5 ≤ (C : Set (Fin 5 → ZMod 2)).hammingMinDist ∧
      C.IsParityCheckMatrix H ∧
      LinearIndependent (ZMod 2) H.row ∧
      IsSidonSet (insert (0 : Fin 4 → ZMod 2) (Set.range H.col)) ∧
      Function.Injective H.col ∧
      (0 : Fin 4 → ZMod 2) ∉ Set.range H.col ∧
      (insert (0 : Fin 4 → ZMod 2) (Set.range H.col)).ncard = 6 := by
  obtain ⟨_, e, _, hne, hdim, hd⟩ := exists_sidonFin4Witness_code_witness
  let C : TauCeti.LinearCode (ZMod 2) (Fin 5) :=
    sidonCode (Pi.basisFun (ZMod 2) (Fin 4)) e
  have hr : Fintype.card (Fin 5) - Module.finrank (ZMod 2) C = 4 := by
    rw [Fintype.card_fin, hdim]
  have h5 : Fintype.card (Fin 5) + 1 = 6 := by rw [Fintype.card_fin]
  have hraw := exists_isSidonSet_of_five_le_hammingMinDist hd
  rw [h5] at hraw
  have hconv : ∃ H : Matrix (Fin 4) (Fin 5) (ZMod 2),
      C.IsParityCheckMatrix H ∧ LinearIndependent (ZMod 2) H.row ∧
      IsSidonSet (insert (0 : Fin 4 → ZMod 2) (Set.range H.col)) ∧
      Function.Injective H.col ∧
      (0 : Fin 4 → ZMod 2) ∉ Set.range H.col ∧
      (insert (0 : Fin 4 → ZMod 2) (Set.range H.col)).ncard = 6 := by
    generalize Fintype.card (Fin 5) - Module.finrank (ZMod 2) C = r at hraw hr
    subst hr
    exact hraw
  obtain ⟨H, hH, hrows, hsidon, hinj, h0not, hncard⟩ := hconv
  exact ⟨C, H, ⟨e, rfl⟩, hne, hdim, hd, hH, hrows, hsidon, hinj, h0not, hncard⟩

/-- Guard illustration for `sidonCode_params_of_isSidonSet`: when `|S| = n + 1` (here
`S = {0, ![1, 0], ![0, 1]} ⊆ Fin 2 → ZMod 2`), `S` is a spanning Sidon set containing `0`, yet
`sidonCode b e = ⊥` and its totalized `hammingMinDist` equals `0 < 5`. -/
theorem exists_spanning_sidonSet_code_eq_bot :
    let S : Set (Fin 2 → ZMod 2) := {0, ![1, 0], ![0, 1]}
    IsSidonSet S ∧ (0 : Fin 2 → ZMod 2) ∈ S ∧ Submodule.span (ZMod 2) S = ⊤ ∧
      ∃ e : Fin 2 ≃ ↑(S \ {0}),
        let C := sidonCode (Pi.basisFun (ZMod 2) (Fin 2)) e
        C = ⊥ ∧ (C : Set (Fin 2 → ZMod 2)).hammingMinDist = 0 := by
  let Sfin : Finset (Fin 2 → ZMod 2) := {0, ![1, 0], ![0, 1]}
  have hSfin : (Sfin : Set (Fin 2 → ZMod 2)) = {0, ![1, 0], ![0, 1]} := by simp [Sfin]
  have hS : IsSidonSet ({0, ![1, 0], ![0, 1]} : Set (Fin 2 → ZMod 2)) := by
    rw [← hSfin]; decide
  have h0 : (0 : Fin 2 → ZMod 2) ∈ ({0, ![1, 0], ![0, 1]} : Set (Fin 2 → ZMod 2)) := by simp
  have h10_mem : (![1, 0] : Fin 2 → ZMod 2) ∈ ({0, ![1, 0], ![0, 1]} : Set _) \ {0} := by
    refine ⟨by simp, ?_⟩
    intro h; exact one_ne_zero (congrFun h 0)
  have h01_mem : (![0, 1] : Fin 2 → ZMod 2) ∈ ({0, ![1, 0], ![0, 1]} : Set _) \ {0} := by
    refine ⟨by simp, ?_⟩
    intro h; exact one_ne_zero (congrFun h 1)
  have h10_ne_01 : (![1, 0] : Fin 2 → ZMod 2) ≠ ![0, 1] := by
    intro h; exact one_ne_zero (congrFun h 0)
  have hspan : Submodule.span (ZMod 2) ({0, ![1, 0], ![0, 1]} : Set (Fin 2 → ZMod 2)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
      ext i; fin_cases i <;> simp
    rw [hv]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  let e : Fin 2 ≃ ↑(({0, ![1, 0], ![0, 1]} : Set (Fin 2 → ZMod 2)) \ {0}) :=
    { toFun := fun i ↦ if i = 0 then ⟨![1, 0], h10_mem⟩ else ⟨![0, 1], h01_mem⟩
      invFun := fun p ↦ if p.1 = ![1, 0] then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [h10_ne_01.symm]
      right_inv := fun p ↦ by
        rcases p with ⟨v, hv_mem, hv0⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_mem
        rcases hv_mem with rfl | rfl | rfl
        · exact (hv0 rfl).elim
        · simp
        · simp [h10_ne_01.symm] }
  have hbot : sidonCode (Pi.basisFun (ZMod 2) (Fin 2)) e = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    rw [mem_sidonCode_iff] at hx
    have hx' : x 0 • (![1, 0] : Fin 2 → ZMod 2) + x 1 • ![0, 1] = 0 := by
      simpa [Fin.sum_univ_two, e] using hx
    ext i
    fin_cases i
    · simpa using congrFun hx' 0
    · simpa using congrFun hx' 1
  have hmd : (sidonCode (Pi.basisFun (ZMod 2) (Fin 2)) e :
      Set (Fin 2 → ZMod 2)).hammingMinDist = 0 := by
    rw [hbot]
    exact Set.hammingMinDist_eq_zero_of_subsingleton Set.subsingleton_singleton
  exact ⟨hS, h0, hspan, e, hbot, hmd⟩

end SmallSidonWitness

end Papers.arxiv_2212_05887
