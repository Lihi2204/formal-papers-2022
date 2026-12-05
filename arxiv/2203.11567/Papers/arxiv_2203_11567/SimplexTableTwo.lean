module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwei Zhu, Minjia Shi, "The b-symbol
   weight distribution of irreducible cyclic codes and related consequences", arXiv:2203.11567
   (v1), https://arxiv.org/abs/2203.11567. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.InformationTheory.Coding.PlotkinGriesmer
public import PaperLib.InformationTheory.Coding.ProjectiveHamming
public import Papers.arxiv_2203_11567.CyclicBSymbol
public import Papers.arxiv_2203_11567.Defs
public import TauCeti.InformationTheory.Coding.Reindex

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.FinCases
import Papers.arxiv_2203_11567.ShortenedCodes
import Papers.arxiv_2203_11567.WeightEnumerator

/-!
# Example 34 / Table 2 Shortened Griesmer and Ternary Simplex Code Examples

Formalization of the general Table 2 formula (`shortened_cyclic_simplex_table_entry`), existence
of finite-field extensions with primitive elements (`exists_finiteField_extension_and_primitive`),
and all 15 instantiated rows of Example 34 / Table 2 (`L1152-1188`) from `arXiv:2203.11567v1` (13
irreducible cyclic rows and 2 shortened ternary Simplex code rows on `S(4, 3)`).

## Main declarations

* `Papers.arxiv_2203_11567.shortened_cyclic_simplex_table_entry`: general cyclic Table 2 entry
  with parameters `[(q^b - 1) * q^(m - b) / (q - 1), b, q^(m - 1)]_q` when `gcd(m, q - 1) = 1`.
* `Papers.arxiv_2203_11567.exists_finiteField_extension_and_primitive`: existence of finite-field
  extensions `Fq ⊆ FQ` of prime-power cardinality `p ^ s` and degree `m ≥ 1` with a primitive
  element and nonzero trace codeword.
* `Papers.arxiv_2203_11567.table2_m4_q2_b3`, `Papers.arxiv_2203_11567.table2_m4_q2_b2`,
  `Papers.arxiv_2203_11567.table2_m5_q2_b4`, `Papers.arxiv_2203_11567.table2_m5_q2_b3`,
  `Papers.arxiv_2203_11567.table2_m5_q2_b2`, `Papers.arxiv_2203_11567.table2_m5_q3_b4`,
  `Papers.arxiv_2203_11567.table2_m5_q3_b3`, `Papers.arxiv_2203_11567.table2_m5_q3_b2`,
  `Papers.arxiv_2203_11567.table2_m4_q4_b3`, `Papers.arxiv_2203_11567.table2_m4_q4_b2`,
  `Papers.arxiv_2203_11567.table2_m5_q4_b4`, `Papers.arxiv_2203_11567.table2_m5_q4_b3`,
  `Papers.arxiv_2203_11567.table2_m5_q4_b2`: the 13 cyclic rows of Table 2.
* `Papers.arxiv_2203_11567.table2_m4_q3_b3`, `Papers.arxiv_2203_11567.table2_m4_q3_b2`:
  the two `[39, 3, 27]_3` and `[36, 2, 27]_3` rows realized uniformly over all nonzero codewords
  of a negacyclic reindexing of `TauCeti.simplexCode (ZMod 3) (Fin 4 → ZMod 3)`.

## Source correspondence

* `main.tex` (`arXiv:2203.11567v1`):
  * Section 5, Example 34 & Table 2 (L1152–1188): `shortened_cyclic_simplex_table_entry`,
    `exists_finiteField_extension_and_primitive`, and the 15 `table2_*` theorems.

## Formalization Notes

* Because `C(81, 2)` is a two-weight `[40, 4, 24]_3` code rather than `S(4, 3)` (see
  `Papers.arxiv_2203_11567.remark_simplex_counterexample` in `ShortenedCodes.lean`), the two
  `[39, 3, 27]_3` and `[36, 2, 27]_3` rows of Table 2 are realized directly by shortening a
  negacyclic reindexing of `TauCeti.simplexCode (ZMod 3) (Fin 4 → ZMod 3)` (`table2_m4_q3_b3`,
  `table2_m4_q3_b2`).
-/

public section

namespace Papers.arxiv_2203_11567

private lemma cyclicShiftPerm_symm_pow_apply_val_of_le_n {n : ℕ} [NeZero n] {k : ℕ}
    (hk : k ≤ n) (i : Fin n) :
    (((TauCeti.cyclicShiftPerm n).symm ^ k) i : ℕ) = (i.1 + (n - k)) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_symm_apply_val,
      ih (Nat.le_of_succ_le hk), Nat.mod_add_mod]
    rw [show i.1 + (n - k) + (n - 1) = i.1 + (n - (k + 1)) + n by omega, Nat.add_mod_right]

private lemma hammingNorm_eq_hammingNorm_of_shorten {Fq ι : Type*} [Field Fq] [DecidableEq Fq]
    [Fintype ι] {C : TauCeti.LinearCode Fq ι} {S : Set ι} [Fintype S] {y : ↥S → Fq}
    (hy : y ∈ TauCeti.shorten C S) (hy0 : y ≠ 0) :
    ∃ x ∈ C, x ≠ 0 ∧ hammingNorm y = hammingNorm x := by
  obtain ⟨x, hxC, hx0, hxy⟩ := TauCeti.mem_shorten.mp hy
  have hx_ne : x ≠ 0 := fun h0 ↦ hy0 (funext fun j ↦ by rw [← hxy j, h0]; rfl)
  have hsupp_eq : Function.support x = Subtype.val '' Function.support y := by
    ext i; simp only [Function.mem_support, Set.mem_image, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun hxi ↦ have hiS : i ∈ S := by by_contra hnot; exact hxi (hx0 i hnot)
      ⟨hiS, by simpa only [hxy ⟨i, hiS⟩] using hxi⟩,
      fun ⟨hiS, hyi⟩ ↦ by simpa only [hxy ⟨i, hiS⟩] using hyi⟩
  refine ⟨x, hxC, hx_ne, ?_⟩
  rw [TauCeti.hammingNorm_eq_ncard_support, TauCeti.hammingNorm_eq_ncard_support, hsupp_eq,
    Set.ncard_image_of_injective _ Subtype.val_injective]

/-! ### General Table 2 theorem, finite-field realizations, and all 15 Table 2 rows -/

section TableTwo

/-- **General cyclic Table 2 theorem (`main.tex:1152-1188`)**: when `gcd(m, q - 1) = 1` and
`1 ≤ b ≤ m`, shortening `irrCyclicCode Fq FQ (q - 1) α` to `bSymbolSupport b c` (`c ≠ 0`) produces
a Griesmer code with parameters `[(q^b - 1) * q^(m - b) / (q - 1), b, q^(m - 1)]_q`. -/
theorem shortened_cyclic_simplex_table_entry {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Field FQ] [Fintype FQ] [Algebra Fq FQ] {b : ℕ}
    (hb1 : 1 ≤ b) (hbm : b ≤ Module.finrank Fq FQ)
    (hcop : Nat.gcd (Module.finrank Fq FQ) (Fintype.card Fq - 1) = 1) {α : FQˣ}
    (hα : IsPrimitiveElem α)
    {c : Fin ((Fintype.card FQ - 1) / (Fintype.card Fq - 1)) → Fq}
    (hc : c ∈ irrCyclicCode Fq FQ (Fintype.card Fq - 1) α) (hc0 : c ≠ 0) :
    let q := Fintype.card Fq
    let m := Module.finrank Fq FQ
    let S := (bSymbolSupport b c : Set (Fin ((Fintype.card FQ - 1) / (q - 1))))
    let C' := TauCeti.shorten (irrCyclicCode Fq FQ (q - 1) α) S
    Fintype.card ↥S = (q ^ b - 1) * q ^ (m - b) / (q - 1) ∧
      Module.finrank Fq C' = b ∧
      (C' : Set (↥S → Fq)).hammingMinDist = q ^ (m - 1) ∧
      TauCeti.griesmerBound q (Module.finrank Fq C')
        (C' : Set (↥S → Fq)).hammingMinDist = Fintype.card ↥S := by
  intro q m S C'
  obtain ⟨hcard, _⟩ := card_eq_pow_finrank Fq FQ
  have hq : 1 < q := Fintype.one_lt_card
  have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq
  have hN : q - 1 ∣ Fintype.card FQ - 1 := by
    rw [hcard]; simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 m
  have hN1 : n1Param Fq FQ (q - 1) = 1 :=
    (n1Param_eq_gcd_finrank_of_eq_card_sub_one Fq FQ).trans hcop
  rcases short1 hN hN1 hb1 hbm hα hc hc0 with ⟨_, _, _, hlen, hdim, _, hdist, hgb⟩
  have hlen_simp : (q ^ b - 1) * Fintype.card FQ / (q ^ b * (q - 1)) =
      (q ^ b - 1) * q ^ (m - b) / (q - 1) := by
    have hQ : Fintype.card FQ = q ^ b * q ^ (m - b) := by
      rw [hcard, ← pow_add, Nat.add_sub_of_le hbm]
    rw [hQ, show (q ^ b - 1) * (q ^ b * q ^ (m - b)) = ((q ^ b - 1) * q ^ (m - b)) * q ^ b by ring,
      mul_comm (q ^ b) (q - 1), Nat.mul_div_mul_right _ _ (pow_pos Fintype.card_pos b)]
  have hdist_simp : (q - 1) * Fintype.card FQ / (q * (q - 1)) = q ^ (m - 1) := by
    have hQ : Fintype.card FQ = q * q ^ (m - 1) := by
      change Fintype.card FQ = q ^ m at hcard
      rw [hcard]; conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    rw [hQ, show (q - 1) * (q * q ^ (m - 1)) = (q * (q - 1)) * q ^ (m - 1) by ring,
      Nat.mul_div_cancel_left _ (Nat.mul_pos Fintype.card_pos hq1_pos)]
  rw [hlen_simp] at hlen; rw [hdist_simp] at hdist
  exact ⟨hlen, hdim, hdist, hlen ▸ hgb⟩

private lemma shortened_cyclic_simplex_table_entry_of_eq {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Field FQ] [Fintype FQ] [Algebra Fq FQ] {N b : ℕ}
    (hN_eq : N = Fintype.card Fq - 1) (hb1 : 1 ≤ b) (hbm : b ≤ Module.finrank Fq FQ)
    (hcop : Nat.gcd (Module.finrank Fq FQ) N = 1) {α : FQˣ} (hα : IsPrimitiveElem α)
    {c : Fin ((Fintype.card FQ - 1) / N) → Fq} (hc : c ∈ irrCyclicCode Fq FQ N α) (hc0 : c ≠ 0) :
    let q := Fintype.card Fq
    let m := Module.finrank Fq FQ
    let S := (bSymbolSupport b c : Set (Fin ((Fintype.card FQ - 1) / N)))
    let C' := TauCeti.shorten (irrCyclicCode Fq FQ N α) S
    Fintype.card ↥S = (q ^ b - 1) * q ^ (m - b) / N ∧
      Module.finrank Fq C' = b ∧
      (C' : Set (↥S → Fq)).hammingMinDist = q ^ (m - 1) ∧
      TauCeti.griesmerBound q (Module.finrank Fq C')
        (C' : Set (↥S → Fq)).hammingMinDist = Fintype.card ↥S := by
  subst hN_eq; exact shortened_cyclic_simplex_table_entry hb1 hbm hcop hα hc hc0

/-- Existence of a finite-field extension `Fq ⊆ FQ` of any prime-power base size `p ^ s` and
extension degree `m ≥ 1`, together with a primitive element `α : FQˣ` and a nonzero codeword in
`irrCyclicCode Fq FQ (p ^ s - 1) α`. -/
theorem exists_finiteField_extension_and_primitive {p : ℕ} [Fact p.Prime] {s m : ℕ}
    (hs : 1 ≤ s) (hm : 1 ≤ m) :
    ∃ (Fq FQ : Type) (_ : Field Fq) (_ : Fintype Fq) (_ : DecidableEq Fq)
      (_ : Field FQ) (_ : Fintype FQ) (_ : DecidableEq FQ) (_ : Algebra Fq FQ),
      Fintype.card Fq = p ^ s ∧ Module.finrank Fq FQ = m ∧
        ∃ α : FQˣ, IsPrimitiveElem α ∧
          ∃ c ∈ irrCyclicCode Fq FQ (p ^ s - 1) α, c ≠ 0 := by
  classical
  let FQ := GaloisField p (s * m)
  let _ : Fintype FQ := Fintype.ofFinite FQ
  let FqSub : IntermediateField (ZMod p) FQ := IntermediateField.frobeniusPow (ZMod p) FQ s
  let _ : Fintype FqSub := Fintype.ofFinite _
  have hfin_FQ : Module.finrank (ZMod p) FQ = s * m :=
    GaloisField.finrank p (Nat.mul_ne_zero (by omega) (by omega))
  have hdvd : s ∣ Module.finrank (ZMod p) FQ := by rw [hfin_FQ]; exact dvd_mul_right s m
  have hcard_Fq : Fintype.card FqSub = p ^ s := by
    rw [← Nat.card_eq_fintype_card, IntermediateField.natCard_frobeniusPow_of_dvd hdvd,
      Nat.card_zmod]
  have hfin_ext : Module.finrank FqSub FQ = m := by
    have hmul := Module.finrank_mul_finrank (ZMod p) FqSub FQ
    rw [IntermediateField.finrank_frobeniusPow_of_dvd hdvd, hfin_FQ] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := FQˣ)
  have hα : IsPrimitiveElem α := (isPrimitiveElem_iff α).mpr ((Subgroup.eq_top_iff' _).mpr hα_gen)
  have _ : FiniteDimensional FqSub FQ := Module.Finite.of_finite
  obtain ⟨hQ, _⟩ := card_eq_pow_finrank FqSub FQ
  have hN : p ^ s - 1 ∣ Fintype.card FQ - 1 := by
    rw [hQ, hcard_Fq, hfin_ext]; simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (p ^ s) 1 m
  have hdim_pos : 0 < Module.finrank FqSub (irrCyclicCode FqSub FQ (p ^ s - 1) α) := by
    rw [finrank_irrCyclicCode hα hN]; exact qOrderMod_pos FqSub FQ hN
  have hne_bot : irrCyclicCode FqSub FQ (p ^ s - 1) α ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hdim_pos; omega
  obtain ⟨c, hc⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  exact ⟨FqSub, FQ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hcard_Fq, hfin_ext, α, hα, c, hc.1, hc.2⟩

private lemma galoisField_cyclic_row (p m b n_res d_res : ℕ) [Fact p.Prime] (hm : 1 ≤ m)
    (hb1 : 1 ≤ b) (hbm : b ≤ m) (hcop : Nat.gcd m (p - 1) = 1)
    (hn : (p ^ b - 1) * p ^ (m - b) / (p - 1) = n_res) (hd : p ^ (m - 1) = d_res) :
    let _ := Fintype.ofFinite (GaloisField p m)
    ∀ {α : (GaloisField p m)ˣ}, IsPrimitiveElem α →
      ∀ {c : Fin ((Fintype.card (GaloisField p m) - 1) / (p - 1)) → ZMod p},
        c ∈ irrCyclicCode (ZMod p) (GaloisField p m) (p - 1) α → c ≠ 0 →
        let S := (bSymbolSupport b c :
          Set (Fin ((Fintype.card (GaloisField p m) - 1) / (p - 1))))
        let C' := TauCeti.shorten (irrCyclicCode (ZMod p) (GaloisField p m) (p - 1) α) S
        Fintype.card ↥S = n_res ∧ Module.finrank (ZMod p) C' = b ∧
          (C' : Set (↥S → ZMod p)).hammingMinDist = d_res ∧
          TauCeti.griesmerBound (Fintype.card (ZMod p)) (Module.finrank (ZMod p) C')
            (C' : Set (↥S → ZMod p)).hammingMinDist = Fintype.card ↥S := by
  intro _ α hα c hc hc0
  have hq : Fintype.card (ZMod p) = p := ZMod.card p
  have hm_eq : Module.finrank (ZMod p) (GaloisField p m) = m := GaloisField.finrank p (by omega)
  have hres := shortened_cyclic_simplex_table_entry_of_eq (Fq := ZMod p) (FQ := GaloisField p m)
    (congrArg (· - 1) hq.symm) hb1 (by rwa [hm_eq]) (by rwa [hm_eq]) hα hc hc0
  simpa only [hq, hm_eq, hn, hd] using hres

/-- **Table 2, row 1 (`[14, 3, 8]_2`)**: shortened code from `S(4, 2)` at `b = 3`. -/
theorem table2_m4_q2_b3 :
    let _ := Fintype.ofFinite (GaloisField 2 4)
    ∀ {α : (GaloisField 2 4)ˣ}, IsPrimitiveElem α →
      ∀ {c : Fin ((Fintype.card (GaloisField 2 4) - 1) / 1) → ZMod 2},
        c ∈ irrCyclicCode (ZMod 2) (GaloisField 2 4) 1 α → c ≠ 0 →
        let S := (bSymbolSupport 3 c : Set (Fin ((Fintype.card (GaloisField 2 4) - 1) / 1)))
        let C' := TauCeti.shorten (irrCyclicCode (ZMod 2) (GaloisField 2 4) 1 α) S
        Fintype.card ↥S = 14 ∧ Module.finrank (ZMod 2) C' = 3 ∧
          (C' : Set (↥S → ZMod 2)).hammingMinDist = 8 ∧
          TauCeti.griesmerBound (Fintype.card (ZMod 2)) (Module.finrank (ZMod 2) C')
            (C' : Set (↥S → ZMod 2)).hammingMinDist = Fintype.card ↥S := by
  intro _ α hα c hc hc0
  exact galoisField_cyclic_row 2 4 3 14 8 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num) (by norm_num) hα hc hc0

/-- **Table 2, row 2 (`[12, 2, 8]_2`)**: shortened code from `S(4, 2)` at `b = 2`. -/
theorem table2_m4_q2_b2 :
    let _ := Fintype.ofFinite (GaloisField 2 4)
    ∀ {α : (GaloisField 2 4)ˣ}, IsPrimitiveElem α →
      ∀ {c : Fin ((Fintype.card (GaloisField 2 4) - 1) / 1) → ZMod 2},
        c ∈ irrCyclicCode (ZMod 2) (GaloisField 2 4) 1 α → c ≠ 0 →
        let S := (bSymbolSupport 2 c : Set (Fin ((Fintype.card (GaloisField 2 4) - 1) / 1)))
        let C' := TauCeti.shorten (irrCyclicCode (ZMod 2) (GaloisField 2 4) 1 α) S
        Fintype.card ↥S = 12 ∧ Module.finrank (ZMod 2) C' = 2 ∧
          (C' : Set (↥S → ZMod 2)).hammingMinDist = 8 ∧
          TauCeti.griesmerBound (Fintype.card (ZMod 2)) (Module.finrank (ZMod 2) C')
            (C' : Set (↥S → ZMod 2)).hammingMinDist = Fintype.card ↥S := by
  intro _ α hα c hc hc0
  exact galoisField_cyclic_row 2 4 2 12 8 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num) (by norm_num) hα hc hc0

/-- **Table 2, row 3 (`[30, 4, 16]_2`)**: shortened code from `S(5, 2)` at `b = 4`. -/
theorem table2_m5_q2_b4 :
    let _ := Fintype.ofFinite (GaloisField 2 5)
    ∀ {α : (GaloisField 2 5)ˣ}, IsPrimitiveElem α →
      ∀ {c : Fin ((Fintype.card (GaloisField 2 5) - 1) / 1) → ZMod 2},
        c ∈ irrCyclicCode (ZMod 2) (GaloisField 2 5) 1 α → c ≠ 0 →
        let S := (bSymbolSupport 4 c : Set (Fin ((Fintype.card (GaloisField 2 5) - 1) / 1)))
        let C' := TauCeti.shorten (irrCyclicCode (ZMod 2) (GaloisField 2 5) 1 α) S
        Fintype.card ↥S = 30 ∧ Module.finrank (ZMod 2) C' = 4 ∧
          (C' : Set (↥S → ZMod 2)).hammingMinDist = 16 ∧
          TauCeti.griesmerBound (Fintype.card (ZMod 2)) (Module.finrank (ZMod 2) C')
            (C' : Set (↥S → ZMod 2)).hammingMinDist = Fintype.card ↥S := by
  intro _ α hα c hc hc0
  exact galoisField_cyclic_row 2 5 4 30 16 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num) (by norm_num) hα hc hc0

/-- **Table 2, row 4 (`[28, 3, 16]_2`)**: shortened code from `S(5, 2)` at `b = 3`. -/
theorem table2_m5_q2_b3 :
    let _ := Fintype.ofFinite (GaloisField 2 5)
    ∀ {α : (GaloisField 2 5)ˣ}, IsPrimitiveElem α →
      ∀ {c : Fin ((Fintype.card (GaloisField 2 5) - 1) / 1) → ZMod 2},
        c ∈ irrCyclicCode (ZMod 2) (GaloisField 2 5) 1 α → c ≠ 0 →
        let S := (bSymbolSupport 3 c : Set (Fin ((Fintype.card (GaloisField 2 5) - 1) / 1)))
        let C' := TauCeti.shorten (irrCyclicCode (ZMod 2) (GaloisField 2 5) 1 α) S
        Fintype.card ↥S = 28 ∧ Module.finrank (ZMod 2) C' = 3 ∧
          (C' : Set (↥S → ZMod 2)).hammingMinDist = 16 ∧
          TauCeti.griesmerBound (Fintype.card (ZMod 2)) (Module.finrank (ZMod 2) C')
            (C' : Set (↥S → ZMod 2)).hammingMinDist = Fintype.card ↥S := by
  intro _ α hα c hc hc0
  exact galoisField_cyclic_row 2 5 3 28 16 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num) (by norm_num) hα hc hc0

/-- **Table 2, row 5 (`[24, 2, 16]_2`)**: shortened code from `S(5, 2)` at `b = 2`. -/
theorem table2_m5_q2_b2 :
    let _ := Fintype.ofFinite (GaloisField 2 5)
    ∀ {α : (GaloisField 2 5)ˣ}, IsPrimitiveElem α →
      ∀ {c : Fin ((Fintype.card (GaloisField 2 5) - 1) / 1) → ZMod 2},
        c ∈ irrCyclicCode (ZMod 2) (GaloisField 2 5) 1 α → c ≠ 0 →
        let S := (bSymbolSupport 2 c : Set (Fin ((Fintype.card (GaloisField 2 5) - 1) / 1)))
        let C' := TauCeti.shorten (irrCyclicCode (ZMod 2) (GaloisField 2 5) 1 α) S
        Fintype.card ↥S = 24 ∧ Module.finrank (ZMod 2) C' = 2 ∧
          (C' : Set (↥S → ZMod 2)).hammingMinDist = 16 ∧
          TauCeti.griesmerBound (Fintype.card (ZMod 2)) (Module.finrank (ZMod 2) C')
            (C' : Set (↥S → ZMod 2)).hammingMinDist = Fintype.card ↥S := by
  intro _ α hα c hc hc0
  exact galoisField_cyclic_row 2 5 2 24 16 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num) (by norm_num) hα hc hc0

/-- **Table 2, row 8 (`[120, 4, 81]_3`)**: shortened code from `S(5, 3)` at `b = 4`. -/
theorem table2_m5_q3_b4 :
    let _ := Fintype.ofFinite (GaloisField 3 5)
    ∀ {α : (GaloisField 3 5)ˣ}, IsPrimitiveElem α →
      ∀ {c : Fin ((Fintype.card (GaloisField 3 5) - 1) / 2) → ZMod 3},
        c ∈ irrCyclicCode (ZMod 3) (GaloisField 3 5) 2 α → c ≠ 0 →
        let S := (bSymbolSupport 4 c : Set (Fin ((Fintype.card (GaloisField 3 5) - 1) / 2)))
        let C' := TauCeti.shorten (irrCyclicCode (ZMod 3) (GaloisField 3 5) 2 α) S
        Fintype.card ↥S = 120 ∧ Module.finrank (ZMod 3) C' = 4 ∧
          (C' : Set (↥S → ZMod 3)).hammingMinDist = 81 ∧
          TauCeti.griesmerBound (Fintype.card (ZMod 3)) (Module.finrank (ZMod 3) C')
            (C' : Set (↥S → ZMod 3)).hammingMinDist = Fintype.card ↥S := by
  intro _ α hα c hc hc0
  exact galoisField_cyclic_row 3 5 4 120 81 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num) (by norm_num) hα hc hc0

/-- **Table 2, row 9 (`[117, 3, 81]_3`)**: shortened code from `S(5, 3)` at `b = 3`. -/
theorem table2_m5_q3_b3 :
    let _ := Fintype.ofFinite (GaloisField 3 5)
    ∀ {α : (GaloisField 3 5)ˣ}, IsPrimitiveElem α →
      ∀ {c : Fin ((Fintype.card (GaloisField 3 5) - 1) / 2) → ZMod 3},
        c ∈ irrCyclicCode (ZMod 3) (GaloisField 3 5) 2 α → c ≠ 0 →
        let S := (bSymbolSupport 3 c : Set (Fin ((Fintype.card (GaloisField 3 5) - 1) / 2)))
        let C' := TauCeti.shorten (irrCyclicCode (ZMod 3) (GaloisField 3 5) 2 α) S
        Fintype.card ↥S = 117 ∧ Module.finrank (ZMod 3) C' = 3 ∧
          (C' : Set (↥S → ZMod 3)).hammingMinDist = 81 ∧
          TauCeti.griesmerBound (Fintype.card (ZMod 3)) (Module.finrank (ZMod 3) C')
            (C' : Set (↥S → ZMod 3)).hammingMinDist = Fintype.card ↥S := by
  intro _ α hα c hc hc0
  exact galoisField_cyclic_row 3 5 3 117 81 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num) (by norm_num) hα hc hc0

/-- **Table 2, row 10 (`[108, 2, 81]_3`)**: shortened code from `S(5, 3)` at `b = 2`. -/
theorem table2_m5_q3_b2 :
    let _ := Fintype.ofFinite (GaloisField 3 5)
    ∀ {α : (GaloisField 3 5)ˣ}, IsPrimitiveElem α →
      ∀ {c : Fin ((Fintype.card (GaloisField 3 5) - 1) / 2) → ZMod 3},
        c ∈ irrCyclicCode (ZMod 3) (GaloisField 3 5) 2 α → c ≠ 0 →
        let S := (bSymbolSupport 2 c : Set (Fin ((Fintype.card (GaloisField 3 5) - 1) / 2)))
        let C' := TauCeti.shorten (irrCyclicCode (ZMod 3) (GaloisField 3 5) 2 α) S
        Fintype.card ↥S = 108 ∧ Module.finrank (ZMod 3) C' = 2 ∧
          (C' : Set (↥S → ZMod 3)).hammingMinDist = 81 ∧
          TauCeti.griesmerBound (Fintype.card (ZMod 3)) (Module.finrank (ZMod 3) C')
            (C' : Set (↥S → ZMod 3)).hammingMinDist = Fintype.card ↥S := by
  intro _ α hα c hc hc0
  exact galoisField_cyclic_row 3 5 2 108 81 (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num) (by norm_num) hα hc hc0

private lemma q4_cyclic_row {Fq FQ : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field FQ] [Fintype FQ] [Algebra Fq FQ] {m : ℕ} (b n_res d_res : ℕ)
    (hq : Fintype.card Fq = 4) (hm : Module.finrank Fq FQ = m) (hb1 : 1 ≤ b) (hbm : b ≤ m)
    (hcop : Nat.gcd m 3 = 1) (hn : (4 ^ b - 1) * 4 ^ (m - b) / 3 = n_res)
    (hd : 4 ^ (m - 1) = d_res) {α : FQˣ} (hα : IsPrimitiveElem α)
    {c : Fin ((Fintype.card FQ - 1) / 3) → Fq}
    (hc : c ∈ irrCyclicCode Fq FQ 3 α) (hc0 : c ≠ 0) :
    let S := (bSymbolSupport b c : Set (Fin ((Fintype.card FQ - 1) / 3)))
    let C' := TauCeti.shorten (irrCyclicCode Fq FQ 3 α) S
    Fintype.card ↥S = n_res ∧ Module.finrank Fq C' = b ∧
      (C' : Set (↥S → Fq)).hammingMinDist = d_res ∧
      TauCeti.griesmerBound (Fintype.card Fq) (Module.finrank Fq C')
        (C' : Set (↥S → Fq)).hammingMinDist = Fintype.card ↥S := by
  have hres := shortened_cyclic_simplex_table_entry_of_eq (Fq := Fq) (FQ := FQ)
    (by rw [hq]) hb1 (by rwa [hm]) (by rwa [hm]) hα hc hc0
  simpa only [hq, hm, hn, hd] using hres

/-- **Table 2, row 11 (`[84, 3, 64]_4`)**: shortened code from `S(4, 4)` at `b = 3`. -/
theorem table2_m4_q4_b3 {Fq FQ : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field FQ] [Fintype FQ] [Algebra Fq FQ]
    (hq : Fintype.card Fq = 4) (hm : Module.finrank Fq FQ = 4) {α : FQˣ}
    (hα : IsPrimitiveElem α) {c : Fin ((Fintype.card FQ - 1) / 3) → Fq}
    (hc : c ∈ irrCyclicCode Fq FQ 3 α) (hc0 : c ≠ 0) :
    let S := (bSymbolSupport 3 c : Set (Fin ((Fintype.card FQ - 1) / 3)))
    let C' := TauCeti.shorten (irrCyclicCode Fq FQ 3 α) S
    Fintype.card ↥S = 84 ∧ Module.finrank Fq C' = 3 ∧
      (C' : Set (↥S → Fq)).hammingMinDist = 64 ∧
      TauCeti.griesmerBound (Fintype.card Fq) (Module.finrank Fq C')
        (C' : Set (↥S → Fq)).hammingMinDist = Fintype.card ↥S :=
  q4_cyclic_row 3 84 64 hq hm (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
    hα hc hc0

/-- **Table 2, row 12 (`[80, 2, 64]_4`)**: shortened code from `S(4, 4)` at `b = 2`. -/
theorem table2_m4_q4_b2 {Fq FQ : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field FQ] [Fintype FQ] [Algebra Fq FQ]
    (hq : Fintype.card Fq = 4) (hm : Module.finrank Fq FQ = 4) {α : FQˣ}
    (hα : IsPrimitiveElem α) {c : Fin ((Fintype.card FQ - 1) / 3) → Fq}
    (hc : c ∈ irrCyclicCode Fq FQ 3 α) (hc0 : c ≠ 0) :
    let S := (bSymbolSupport 2 c : Set (Fin ((Fintype.card FQ - 1) / 3)))
    let C' := TauCeti.shorten (irrCyclicCode Fq FQ 3 α) S
    Fintype.card ↥S = 80 ∧ Module.finrank Fq C' = 2 ∧
      (C' : Set (↥S → Fq)).hammingMinDist = 64 ∧
      TauCeti.griesmerBound (Fintype.card Fq) (Module.finrank Fq C')
        (C' : Set (↥S → Fq)).hammingMinDist = Fintype.card ↥S :=
  q4_cyclic_row 2 80 64 hq hm (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
    hα hc hc0

/-- **Table 2, row 13 (`[340, 4, 256]_4`)**: shortened code from `S(5, 4)` at `b = 4`. -/
theorem table2_m5_q4_b4 {Fq FQ : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field FQ] [Fintype FQ] [Algebra Fq FQ]
    (hq : Fintype.card Fq = 4) (hm : Module.finrank Fq FQ = 5) {α : FQˣ}
    (hα : IsPrimitiveElem α) {c : Fin ((Fintype.card FQ - 1) / 3) → Fq}
    (hc : c ∈ irrCyclicCode Fq FQ 3 α) (hc0 : c ≠ 0) :
    let S := (bSymbolSupport 4 c : Set (Fin ((Fintype.card FQ - 1) / 3)))
    let C' := TauCeti.shorten (irrCyclicCode Fq FQ 3 α) S
    Fintype.card ↥S = 340 ∧ Module.finrank Fq C' = 4 ∧
      (C' : Set (↥S → Fq)).hammingMinDist = 256 ∧
      TauCeti.griesmerBound (Fintype.card Fq) (Module.finrank Fq C')
        (C' : Set (↥S → Fq)).hammingMinDist = Fintype.card ↥S :=
  q4_cyclic_row 4 340 256 hq hm (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) hα hc hc0

/-- **Table 2, row 14 (`[336, 3, 256]_4`)**: shortened code from `S(5, 4)` at `b = 3`. -/
theorem table2_m5_q4_b3 {Fq FQ : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field FQ] [Fintype FQ] [Algebra Fq FQ]
    (hq : Fintype.card Fq = 4) (hm : Module.finrank Fq FQ = 5) {α : FQˣ}
    (hα : IsPrimitiveElem α) {c : Fin ((Fintype.card FQ - 1) / 3) → Fq}
    (hc : c ∈ irrCyclicCode Fq FQ 3 α) (hc0 : c ≠ 0) :
    let S := (bSymbolSupport 3 c : Set (Fin ((Fintype.card FQ - 1) / 3)))
    let C' := TauCeti.shorten (irrCyclicCode Fq FQ 3 α) S
    Fintype.card ↥S = 336 ∧ Module.finrank Fq C' = 3 ∧
      (C' : Set (↥S → Fq)).hammingMinDist = 256 ∧
      TauCeti.griesmerBound (Fintype.card Fq) (Module.finrank Fq C')
        (C' : Set (↥S → Fq)).hammingMinDist = Fintype.card ↥S :=
  q4_cyclic_row 3 336 256 hq hm (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) hα hc hc0

/-- **Table 2, row 15 (`[320, 2, 256]_4`)**: shortened code from `S(5, 4)` at `b = 2`. -/
theorem table2_m5_q4_b2 {Fq FQ : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field FQ] [Fintype FQ] [Algebra Fq FQ]
    (hq : Fintype.card Fq = 4) (hm : Module.finrank Fq FQ = 5) {α : FQˣ}
    (hα : IsPrimitiveElem α) {c : Fin ((Fintype.card FQ - 1) / 3) → Fq}
    (hc : c ∈ irrCyclicCode Fq FQ 3 α) (hc0 : c ≠ 0) :
    let S := (bSymbolSupport 2 c : Set (Fin ((Fintype.card FQ - 1) / 3)))
    let C' := TauCeti.shorten (irrCyclicCode Fq FQ 3 α) S
    Fintype.card ↥S = 320 ∧ Module.finrank Fq C' = 2 ∧
      (C' : Set (↥S → Fq)).hammingMinDist = 256 ∧
      TauCeti.griesmerBound (Fintype.card Fq) (Module.finrank Fq C')
        (C' : Set (↥S → Fq)).hammingMinDist = Fintype.card ↥S :=
  q4_cyclic_row 2 320 256 hq hm (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by norm_num) hα hc hc0

section TernarySimplexRows

private lemma simplex_reindex_hammingMinDist
    {e : Fin 40 ≃ Projectivization (ZMod 3) (Fin 4 → ZMod 3)} {S : Set (Fin 40)} [Fintype S]
    (hne :
      TauCeti.shorten (TauCeti.reindex (TauCeti.simplexCode (ZMod 3) (Fin 4 → ZMod 3)) e) S ≠ ⊥) :
    (TauCeti.shorten (TauCeti.reindex (TauCeti.simplexCode (ZMod 3) (Fin 4 → ZMod 3)) e) S :
        Set (↥S → ZMod 3)).hammingMinDist = 27 := by
  let _ : Fintype (Projectivization (ZMod 3) (Fin 4 → ZMod 3)) := Fintype.ofFinite _
  let C := TauCeti.reindex (TauCeti.simplexCode (ZMod 3) (Fin 4 → ZMod 3)) e
  let C' := TauCeti.shorten C S
  have hwt : ∀ y ∈ C', y ≠ 0 → hammingNorm y = 27 := fun y hy hy0 ↦ by
    obtain ⟨x, hxC, hx_ne, hnorm⟩ := hammingNorm_eq_hammingNorm_of_shorten hy hy0
    obtain ⟨w, hwS, hwe⟩ := TauCeti.mem_reindex.mp hxC
    have hw_eq : x = w ∘ e := _root_.funext fun j ↦ (hwe j).symm
    have hw0 : w ≠ 0 := fun h0 ↦ hx_ne (by rw [hw_eq, h0]; rfl)
    have hnorm_w := TauCeti.hammingNorm_eq_of_mem_simplexCode hwS hw0
    rw [ZMod.card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hnorm_w
    rw [hnorm, hw_eq, Equiv.hammingNorm_comp e w]; simpa using hnorm_w
  have hadd : C'.toAddSubgroup ≠ ⊥ := fun h ↦
    hne (Submodule.toAddSubgroup_injective (h.trans Submodule.bot_toAddSubgroup.symm))
  obtain ⟨y, hy, hy0, hmin⟩ := Set.exists_hammingNorm_eq_hammingMinDist hadd
  rw [Submodule.coe_toAddSubgroup] at hmin; exact hmin.symm.trans (hwt y hy hy0)

private lemma eval_dual_mem_simplex_reindex
    (e : Fin 40 ≃ Projectivization (ZMod 3) (Fin 4 → ZMod 3))
    (φ : Module.Dual (ZMod 3) (Fin 4 → ZMod 3)) :
    (fun i : Fin 40 ↦ φ (e i).rep) ∈
      TauCeti.reindex (TauCeti.simplexCode (ZMod 3) (Fin 4 → ZMod 3)) e :=
  TauCeti.mem_reindex.mpr ⟨TauCeti.projectiveEvalLinearMap _ _ φ,
    (TauCeti.mem_simplexCode (ZMod 3) (Fin 4 → ZMod 3)).mpr ⟨φ, rfl⟩,
    fun i ↦ TauCeti.projectiveEvalLinearMap_apply _ _ φ (e i)⟩

private lemma ternary_simplex_four_universal (b n_res : ℕ) (hb1 : 1 ≤ b) (hb4 : b ≤ 4)
    (hn : n_res = 40 - (3 ^ (4 - b) - 1) / 2) (hg : TauCeti.griesmerBound 3 b 27 = n_res) :
    ∃ (e : Fin 40 ≃ Projectivization (ZMod 3) (Fin 4 → ZMod 3)),
      ∀ (c : Fin 40 → ZMod 3),
        c ∈ TauCeti.reindex (TauCeti.simplexCode (ZMod 3) (Fin 4 → ZMod 3)) e →
        c ≠ 0 →
        let S := (bSymbolSupport b c : Set (Fin 40))
        let C' := TauCeti.shorten
          (TauCeti.reindex (TauCeti.simplexCode (ZMod 3) (Fin 4 → ZMod 3)) e) S
        Fintype.card ↥S = n_res ∧ Module.finrank (ZMod 3) C' = b ∧
          (C' : Set (↥S → ZMod 3)).hammingMinDist = 27 ∧
          TauCeti.griesmerBound (Fintype.card (ZMod 3)) (Module.finrank (ZMod 3) C')
            (C' : Set (↥S → ZMod 3)).hammingMinDist = Fintype.card ↥S := by
  classical
  let FQ := GaloisField 3 4
  let _ : Fintype FQ := Fintype.ofFinite FQ
  let _ := Fintype.ofFinite (Projectivization (ZMod 3) FQ)
  let _ := Fintype.ofFinite (Projectivization (ZMod 3) (Fin 4 → ZMod 3))
  have hfin_FQ : Module.finrank (ZMod 3) FQ = 4 := GaloisField.finrank 3 (by norm_num)
  have hcard_FQ : Fintype.card FQ = 81 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 4 (by norm_num)]
    norm_num
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := FQˣ)
  have hα : IsPrimitiveElem α := (isPrimitiveElem_iff α).mpr ((Subgroup.eq_top_iff' _).mpr hα_gen)
  have hord_α : orderOf α = 80 := by rw [hα.orderOf_eq, hcard_FQ]
  have hα40 : (α : FQ) ^ 40 = -1 := by
    have h80 : (α ^ 40) ^ 2 = 1 := by
      rw [← pow_mul, show 40 * 2 = 80 by norm_num, ← hord_α, pow_orderOf_eq_one]
    have h40_ne : α ^ 40 ≠ 1 := fun h1 ↦ by
      have hdvd := orderOf_dvd_of_pow_eq_one h1
      rw [hord_α] at hdvd
      omega
    have hsq : ((α : FQ) ^ 40 - 1) * ((α : FQ) ^ 40 + 1) = 0 := by
      calc ((α : FQ) ^ 40 - 1) * ((α : FQ) ^ 40 + 1) = ((α ^ 40 : FQˣ) : FQ) ^ 2 - 1 := by
            push_cast; ring
        _ = 0 := by rw [← Units.val_pow_eq_pow_val, h80]; simp
    have hne : (α : FQ) ^ 40 - 1 ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ h40_ne (Units.ext (by simpa using h))
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hsq).resolve_left hne)
  have hfin_fun : Module.finrank (ZMod 3) (Fin 4 → ZMod 3) = 4 := by simp
  let L : FQ ≃ₗ[ZMod 3] (Fin 4 → ZMod 3) :=
    LinearEquiv.ofFinrankEq FQ (Fin 4 → ZMod 3) (hfin_FQ.trans hfin_fun.symm)
  let f₀ : Fin 40 → Projectivization (ZMod 3) FQ :=
    fun i ↦ Projectivization.mk (ZMod 3) ((α : FQ) ^ i.1) (pow_ne_zero _ α.ne_zero)
  have hf₀_inj : Function.Injective f₀ := by
    intro i j hij
    wlog hij_le : j.1 ≤ i.1 generalizing i j
    · exact (this (i := j) (j := i) hij.symm (Nat.le_of_not_ge hij_le)).symm
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' (ZMod 3) _ _ _ _).mp hij
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at ha
      exact pow_ne_zero i.1 α.ne_zero ha.symm
    have ha_sq : a * a = 1 := by
      fin_cases a
      · exact absurd rfl ha0
      · decide
      · decide
    have hsq : ((α : FQ) ^ j.1) ^ 2 = ((α : FQ) ^ i.1) ^ 2 := by
      calc ((α : FQ) ^ j.1) ^ 2
          = (1 : ZMod 3) • (((α : FQ) ^ j.1) * ((α : FQ) ^ j.1)) := by simp [sq]
        _ = (a * a) • (((α : FQ) ^ j.1) * ((α : FQ) ^ j.1)) := by rw [ha_sq]
        _ = (a • ((α : FQ) ^ j.1)) * (a • ((α : FQ) ^ j.1)) := (smul_mul_smul_comm _ _ _ _).symm
        _ = ((α : FQ) ^ i.1) ^ 2 := by rw [ha, sq]
    have hpow_eq : α ^ (2 * j.1) = α ^ (2 * i.1) := Units.ext (by
      push_cast
      rw [mul_comm 2 j.1, mul_comm 2 i.1, pow_mul, pow_mul, hsq])
    have hpow1 : α ^ (2 * (i.1 - j.1)) = 1 := by
      apply mul_left_cancel (a := α ^ (2 * j.1))
      rw [mul_one, ← pow_add, show 2 * j.1 + 2 * (i.1 - j.1) = 2 * i.1 by omega, hpow_eq]
    have hdvd : 80 ∣ 2 * (i.1 - j.1) := by
      rw [← hord_α]
      exact orderOf_dvd_of_pow_eq_one hpow1
    have hdvd40 : 40 ∣ i.1 - j.1 := by omega
    exact Fin.ext (by
      rcases Nat.eq_zero_or_pos (i.1 - j.1) with h0 | hpos
      · omega
      · have hle := Nat.le_of_dvd hpos hdvd40; omega)
  have hcard_PFQ : Fintype.card (Projectivization (ZMod 3) FQ) = 40 := by
    rw [Fintype.card_eq_nat_card, Projectivization.card_of_finrank (ZMod 3) FQ hfin_FQ,
      Nat.card_eq_fintype_card, ZMod.card]
    decide
  let e₀ : Fin 40 ≃ Projectivization (ZMod 3) FQ :=
    Equiv.ofBijective f₀ ((Fintype.bijective_iff_injective_and_card f₀).mpr
      ⟨hf₀_inj, by rw [Fintype.card_fin, hcard_PFQ]⟩)
  let pMap : Projectivization (ZMod 3) FQ ≃ Projectivization (ZMod 3) (Fin 4 → ZMod 3) :=
    { toFun := Projectivization.map L.toLinearMap L.injective
      invFun := Projectivization.map L.symm.toLinearMap L.symm.injective
      left_inv := fun p ↦ by
        induction p using Projectivization.ind with | h v hv => simp [Projectivization.map_mk]
      right_inv := fun p ↦ by
        induction p using Projectivization.ind with | h v hv => simp [Projectivization.map_mk] }
  let e : Fin 40 ≃ Projectivization (ZMod 3) (Fin 4 → ZMod 3) := e₀.trans pMap
  have hrep_dual : ∀ (φ' : Module.Dual (ZMod 3) (Fin 4 → ZMod 3)) (i : Fin 40),
      φ' (e i).rep = 0 ↔ φ' (L ((α : FQ) ^ i.1)) = 0 := fun φ' i ↦ by
    have hne : L ((α : FQ) ^ i.1) ≠ 0 := L.map_ne_zero_iff.mpr (pow_ne_zero _ α.ne_zero)
    have hei : e i = Projectivization.mk (ZMod 3) (L ((α : FQ) ^ i.1)) hne := by
      simp [e, e₀, pMap, f₀, Projectivization.map_mk]
    obtain ⟨r, hr⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 3) (L ((α : FQ) ^ i.1)) hne
    rw [hei, ← hr, Units.smul_def, map_smul, smul_eq_mul, mul_eq_zero]
    exact or_iff_right r.ne_zero
  refine ⟨e, fun c hc hc0 ↦ ?_⟩
  let C := TauCeti.reindex (TauCeti.simplexCode (ZMod 3) (Fin 4 → ZMod 3)) e
  let S := (bSymbolSupport b c : Set (Fin 40))
  let C' := TauCeti.shorten C S
  obtain ⟨w, hwS, hwe⟩ := TauCeti.mem_reindex.mp hc
  obtain ⟨φ, rfl⟩ := (TauCeti.mem_simplexCode (ZMod 3) (Fin 4 → ZMod 3)).mp hwS
  have hc_eval : ∀ i : Fin 40, c i = φ (e i).rep := fun i ↦
    (hwe i).symm.trans (TauCeti.projectiveEvalLinearMap_apply _ _ φ (e i))
  have hφ0 : φ ≠ 0 := fun h0 ↦ hc0 (_root_.funext fun i ↦ by simp [hc_eval i, h0])
  let ψ : Module.Dual (ZMod 3) FQ := φ.comp L.toLinearMap
  have hψ0 : ψ ≠ 0 := fun h0 ↦ hφ0 (LinearMap.ext fun v ↦ by
    have h := LinearMap.congr_fun h0 (L.symm v)
    simpa [ψ] using h)
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : FQ, ψ z₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hψ0 (LinearMap.ext h)
  let T : FQ →ₗ[ZMod 3] (Fin b → ZMod 3) :=
    { toFun := fun x j ↦ ψ (x * ((α⁻¹ : FQˣ) : FQ) ^ j.1)
      map_add' := fun x y ↦ _root_.funext fun j ↦ by simp [add_mul]
      map_smul' := fun r x ↦ _root_.funext fun j ↦ by
        have hsm : r • (x * ((α⁻¹ : FQˣ) : FQ) ^ j.1) = (r • x) * ((α⁻¹ : FQˣ) : FQ) ^ j.1 :=
          (smul_mul_assoc r x _).symm
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ← hsm, map_smul] }
  have hshift : ∀ (i : Fin 40) (j : Fin b),
      c (((TauCeti.cyclicShiftPerm 40).symm ^ j.1) i) = 0 ↔ T ((α : FQ) ^ i.1) j = 0 := by
    intro i j
    set k := ((TauCeti.cyclicShiftPerm 40).symm ^ j.1) i
    rw [hc_eval k, hrep_dual φ k]
    change ψ ((α : FQ) ^ k.1) = 0 ↔ ψ ((α : FQ) ^ i.1 * ((α⁻¹ : FQˣ) : FQ) ^ j.1) = 0
    have hk_val : k.1 = (i.1 + (40 - j.1)) % 40 :=
      cyclicShiftPerm_symm_pow_apply_val_of_le_n (by omega) i
    set qd := (i.1 + (40 - j.1)) / 40
    have hdiv : i.1 + (40 - j.1) = 40 * qd + k.1 := by rw [hk_val, Nat.div_add_mod]
    have hpow_lhs : (α : FQ) ^ (i.1 + (40 - j.1)) = (-1 : FQ) ^ qd * (α : FQ) ^ k.1 := by
      rw [hdiv, pow_add, pow_mul, hα40]
    have hpow_40j : (α : FQ) ^ (40 - j.1) = (α : FQ) ^ 40 * ((α⁻¹ : FQˣ) : FQ) ^ j.1 := by
      apply mul_right_cancel₀ (pow_ne_zero j.1 (α.ne_zero : (α : FQ) ≠ 0))
      rw [← pow_add, Nat.sub_add_cancel (by omega), mul_assoc, ← mul_pow,
        α.inv_mul, one_pow, mul_one]
    have hpow_rhs : (α : FQ) ^ (i.1 + (40 - j.1)) =
        - ((α : FQ) ^ i.1 * ((α⁻¹ : FQˣ) : FQ) ^ j.1) := by
      rw [pow_add, hpow_40j, hα40]
      ring
    rcases Nat.even_or_odd qd with he | ho
    · have heq : (α : FQ) ^ k.1 = - ((α : FQ) ^ i.1 * ((α⁻¹ : FQˣ) : FQ) ^ j.1) := by
        have h := hpow_lhs.symm.trans hpow_rhs
        rwa [he.neg_one_pow, one_mul] at h
      rw [heq, map_neg, neg_eq_zero]
    · have heq : (α : FQ) ^ k.1 = (α : FQ) ^ i.1 * ((α⁻¹ : FQˣ) : FQ) ^ j.1 := by
        have h := hpow_lhs.symm.trans hpow_rhs
        rw [ho.neg_one_pow] at h
        exact neg_inj.mp (by simpa using h)
      rw [heq]
  have hnotS_iff : ∀ i : Fin 40, i ∉ S ↔ (α : FQ) ^ i.1 ∈ LinearMap.ker T := fun i ↦ by
    simp only [S, Finset.mem_coe, mem_bSymbolSupport, not_exists, not_not, LinearMap.mem_ker,
      funext_iff, Pi.zero_apply]
    exact forall_congr' fun j ↦ hshift i j
  have hN1_dvd : 1 ∣ Fintype.card FQ - 1 := one_dvd _
  have hk0 : qOrderMod (Fintype.card (ZMod 3)) ((Fintype.card FQ - 1) / 1) = 4 := by
    have hn1 : n1Param (ZMod 3) FQ 1 ≤ 2 := by rw [n1Param_def, Nat.gcd_one_right]; norm_num
    rw [qOrderMod_eq_finrank_of_n1Param_le_two (ZMod 3) FQ hN1_dvd hn1, hfin_FQ]
  have hT_dual : ∀ f : Module.Dual (ZMod 3) (Fin b → ZMod 3), f.comp T = 0 → f = 0 := by
    intro f hf
    let a : Fin b → ZMod 3 := fun j ↦ f (Pi.single j 1)
    let w_el : FQ := ∑ j : Fin b, algebraMap (ZMod 3) FQ (a j) * ((α⁻¹ : FQˣ) : FQ) ^ j.1
    have hf_T : ∀ x : FQ, ψ (x * w_el) = 0 := fun x ↦ by
      have h0 : f (T x) = 0 := LinearMap.congr_fun hf x
      have htx : T x = ∑ j : Fin b, T x j • Pi.single j (1 : ZMod 3) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      have hf_eq : f (T x) = ∑ j : Fin b, a j * T x j := by
        conv_lhs => rw [htx, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      have hpull : ∑ j : Fin b, a j * ψ (x * ((α⁻¹ : FQˣ) : FQ) ^ j.1) = ψ (x * w_el) := by
        simp only [w_el, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← smul_eq_mul, ← map_smul, Algebra.smul_def, mul_left_comm]
      calc ψ (x * w_el) = ∑ j : Fin b, a j * ψ (x * ((α⁻¹ : FQˣ) : FQ) ^ j.1) := hpull.symm
        _ = ∑ j : Fin b, a j * T x j := rfl
        _ = f (T x) := hf_eq.symm
        _ = 0 := h0
    have hw0 : w_el = 0 := by
      by_contra hne
      have h := hf_T (z₀ * w_el⁻¹)
      rw [mul_assoc, inv_mul_cancel₀ hne, mul_one] at h
      exact hz₀ h
    have hmul : (α : FQ) ^ (b - 1) * w_el = 0 := by rw [hw0, mul_zero]
    rw [Finset.mul_sum] at hmul
    have hrew : ∀ j : Fin b,
        (α : FQ) ^ (b - 1) * (algebraMap (ZMod 3) FQ (a j) * ((α⁻¹ : FQˣ) : FQ) ^ j.1) =
          algebraMap (ZMod 3) FQ (a j) * ((α : FQ) ^ 1) ^ (b - 1 - j.1) := fun j ↦ by
      have hj_le : j.1 ≤ b - 1 := by omega
      have hpow : (α : FQ) ^ (b - 1) * ((α⁻¹ : FQˣ) : FQ) ^ j.1 =
          ((α : FQ) ^ 1) ^ (b - 1 - j.1) := by
        rw [pow_one]
        calc (α : FQ) ^ (b - 1) * ((α⁻¹ : FQˣ) : FQ) ^ j.1
            = (α : FQ) ^ (b - 1 - j.1) * (α : FQ) ^ j.1 * ((α⁻¹ : FQˣ) : FQ) ^ j.1 := by
              rw [← pow_add, Nat.sub_add_cancel hj_le]
          _ = (α : FQ) ^ (b - 1 - j.1) * ((α : FQ) * ((α⁻¹ : FQˣ) : FQ)) ^ j.1 := by
              rw [mul_assoc, mul_pow]
          _ = (α : FQ) ^ (b - 1 - j.1) := by
              rw [α.mul_inv, one_pow, mul_one]
      rw [← mul_assoc, mul_comm ((α : FQ) ^ (b - 1)) _, mul_assoc, hpow]
    simp_rw [hrew] at hmul
    let v : Fin b → ZMod 3 := fun r ↦ a ⟨b - 1 - r.1, by omega⟩
    have hv_sum : ∑ r : Fin b, algebraMap (ZMod 3) FQ (v r) * ((α : FQ) ^ 1) ^ r.1 = 0 := by
      rw [← hmul]
      refine Finset.sum_bij (fun j _ ↦ ⟨b - 1 - j.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (by
          have hv := congrArg (Fin.val (n := b)) h
          dsimp only at hv; omega))
        (fun r _ ↦ ⟨⟨b - 1 - r.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun j _ ↦ by dsimp only [v]; congr 2; omega)
    have hv0 : v = 0 :=
      (sum_algebraMap_mul_pow_eq_zero_iff hN1_dvd hα (by rw [hk0]; exact hb4) v).mp hv_sum
    have ha0 : ∀ j : Fin b, a j = 0 := fun j ↦ by
      have h := congrFun hv0 ⟨b - 1 - j.1, by omega⟩
      simpa only [v, Pi.zero_apply, show b - 1 - (b - 1 - j.1) = j.1 by omega] using h
    refine LinearMap.ext fun u ↦ ?_
    have hu : u = ∑ j : Fin b, u j • Pi.single j (1 : ZMod 3) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu, map_sum]
    simp [smul_eq_mul, show ∀ j : Fin b, f (Pi.single j 1) = 0 from ha0]
  have hT_range : LinearMap.range T = ⊤ := by
    by_contra hne_top
    obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl (LinearMap.range T)
    have hW_ne : W ≠ ⊥ := fun hbot ↦ by
      have htop := hcompl.sup_eq_top
      rw [hbot, sup_bot_eq] at htop
      exact hne_top htop
    obtain ⟨w₀, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    let B := Module.Basis.ofVectorSpace (ZMod 3) W
    have hrepr : B.repr ⟨w₀, hw₀.1⟩ ≠ 0 := fun h0 ↦ hw₀.2 (by
      have h := congrArg B.repr.symm h0
      simp only [LinearEquiv.symm_apply_apply, map_zero, Submodule.mk_eq_zero] at h
      exact h)
    obtain ⟨idx, hidx⟩ := DFunLike.ne_iff.mp hrepr
    let f : Module.Dual (ZMod 3) (Fin b → ZMod 3) :=
      (B.coord idx).comp (Submodule.projectionOnto W (LinearMap.range T) hcompl.symm)
    have hf_comp : f.comp T = 0 := LinearMap.ext fun x ↦ by
      change (B.coord idx) (Submodule.projectionOnto W (LinearMap.range T) hcompl.symm (T x)) = 0
      rw [Submodule.projectionOnto_apply_of_mem_right hcompl.symm (LinearMap.mem_range_self T x),
        map_zero]
    have hf0 := hT_dual f hf_comp
    have hw_eval := LinearMap.congr_fun hf0 w₀
    change (B.coord idx)
      (Submodule.projectionOnto W (LinearMap.range T) hcompl.symm (⟨w₀, hw₀.1⟩ : W)) = 0 at hw_eval
    rw [Submodule.projectionOnto_apply_left hcompl.symm (⟨w₀, hw₀.1⟩ : W)] at hw_eval
    exact hidx (by simpa [Module.Basis.coord_apply] using hw_eval)
  have hT_surj : Function.Surjective T := LinearMap.range_eq_top.mp hT_range
  have hker_dim : Module.finrank (ZMod 3) (LinearMap.ker T) = 4 - b := by
    have hrn := T.finrank_range_add_finrank_ker
    rw [hT_range, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      hfin_FQ] at hrn
    omega
  let ιK := Projectivization.map (LinearMap.ker T).subtype (Submodule.injective_subtype _)
  have hιK_inj : Function.Injective ιK :=
    Projectivization.map_injective _ (Submodule.injective_subtype _)
  have _ : Finite (Projectivization (ZMod 3) (LinearMap.ker T)) :=
    Finite.of_injective ιK hιK_inj
  let _ : Fintype (Projectivization (ZMod 3) (LinearMap.ker T)) := Fintype.ofFinite _
  have himg_compl : Finset.univ.image (fun p ↦ e₀.symm (ιK p)) = (bSymbolSupport b c)ᶜ := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_compl]
    change (∃ a, e₀.symm (ιK a) = i) ↔ i ∉ S
    rw [hnotS_iff i]
    constructor
    · rintro ⟨p, hp⟩
      induction p using Projectivization.ind with | h w hw =>
      dsimp [ιK] at hp
      rw [Projectivization.map_mk] at hp
      have he0 : Projectivization.mk (ZMod 3) ((α : FQ) ^ i.1) (pow_ne_zero i.1 α.ne_zero) =
          Projectivization.mk (ZMod 3) w.1 (by simpa using hw) := by
        change e₀ i = Projectivization.mk (ZMod 3) w.1 _
        rw [← hp]
        exact e₀.apply_symm_apply _
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' (ZMod 3) _ _ _ _).mp he0
      have ha' : a • w.1 = (α : FQ) ^ i.1 := ha
      rw [← ha']
      exact (LinearMap.ker T).smul_mem a w.2
    · intro hi_ker
      refine ⟨Projectivization.mk (ZMod 3) ⟨(α : FQ) ^ i.1, hi_ker⟩
        (by simp [pow_ne_zero i.1 α.ne_zero]), ?_⟩
      dsimp [ιK]
      rw [Projectivization.map_mk]
      exact e₀.symm_apply_apply i
  have hcompl_card : ((bSymbolSupport b c)ᶜ).card = (3 ^ (4 - b) - 1) / 2 := by
    have hinj : Function.Injective (fun p ↦ e₀.symm (ιK p)) := e₀.symm.injective.comp hιK_inj
    rw [← himg_compl, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_eq_nat_card, Projectivization.card_of_finrank (ZMod 3) (LinearMap.ker T)
        hker_dim, Nat.card_eq_fintype_card, ZMod.card]
    have h4b : 4 - b = 0 ∨ 4 - b = 1 ∨ 4 - b = 2 ∨ 4 - b = 3 := by omega
    rcases h4b with h | h | h | h <;> rw [h] <;> decide
  have hS_card : Fintype.card ↥S = n_res := by
    have hpart := Finset.card_add_card_compl (bSymbolSupport b c)
    rw [Fintype.card_fin, hcompl_card] at hpart
    rw [← Set.toFinset_card, Finset.toFinset_coe]
    omega
  have hS_mem : ∀ i : Fin 40, i ∉ S → (α : FQ) ^ i.1 ∈ LinearMap.ker T :=
    fun i hiS ↦ (hnotS_iff i).mp hiS
  have heq_dual : Module.Dual (ZMod 3) (Fin b → ZMod 3) ≃ₗ[ZMod 3] C' := by
    let toShorten : Module.Dual (ZMod 3) (Fin b → ZMod 3) →ₗ[ZMod 3] C' :=
      { toFun := fun f ↦
          let φ' : Module.Dual (ZMod 3) (Fin 4 → ZMod 3) := (f.comp T).comp L.symm.toLinearMap
          ⟨fun i : ↥S ↦ φ' (e i.1).rep, TauCeti.mem_shorten.mpr
            ⟨fun i ↦ φ' (e i).rep, eval_dual_mem_simplex_reindex e φ', fun i hiS ↦ by
              rw [hrep_dual φ' i]
              have hval : φ' (L ((α : FQ) ^ i.1)) = f (T ((α : FQ) ^ i.1)) := by
                simp [φ']
              rw [hval, LinearMap.mem_ker.mp (hS_mem i hiS), map_zero], fun _ ↦ rfl⟩⟩
        map_add' := fun f g ↦ Subtype.ext (_root_.funext fun i ↦ by dsimp)
        map_smul' := fun r f ↦ Subtype.ext (_root_.funext fun i ↦ by dsimp) }
    have hinj : Function.Injective toShorten :=
      (injective_iff_map_eq_zero toShorten).mpr fun f hf ↦ by
        let φ' : Module.Dual (ZMod 3) (Fin 4 → ZMod 3) := (f.comp T).comp L.symm.toLinearMap
        have hall : ∀ i : Fin 40, φ' (e i).rep = 0 := fun i ↦ by
          by_cases hiS : i ∈ S
          · exact congrFun (congrArg Subtype.val hf) ⟨i, hiS⟩
          · rw [hrep_dual φ' i]
            have hval : φ' (L ((α : FQ) ^ i.1)) = f (T ((α : FQ) ^ i.1)) := by simp [φ']
            rw [hval, LinearMap.mem_ker.mp (hS_mem i hiS), map_zero]
        have hφ0 : φ' = 0 := TauCeti.projectiveEvalLinearMap_injective
          (_root_.funext fun p ↦ by
            simpa [TauCeti.projectiveEvalLinearMap_apply] using hall (e.symm p))
        have hcomp0 : f.comp T = 0 := LinearMap.ext fun x ↦ by
          have h := LinearMap.congr_fun hφ0 (L x)
          simpa [φ'] using h
        exact LinearMap.ext fun v ↦ by
          obtain ⟨x, rfl⟩ := hT_surj v
          exact LinearMap.congr_fun hcomp0 x
    have hsurj : Function.Surjective toShorten := fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, hxC, hx0, hxy⟩ := TauCeti.mem_shorten.mp hy
      obtain ⟨w', hw'S, hw'e⟩ := TauCeti.mem_reindex.mp hxC
      obtain ⟨φ', rfl⟩ := (TauCeti.mem_simplexCode (ZMod 3) (Fin 4 → ZMod 3)).mp hw'S
      let ψ' : Module.Dual (ZMod 3) FQ := φ'.comp L.toLinearMap
      have hker_le : LinearMap.ker T ≤ LinearMap.ker ψ' := fun v hv ↦ by
        rw [LinearMap.mem_ker] at hv ⊢
        rcases eq_or_ne v 0 with rfl | hv0
        · exact map_zero ψ'
        · let i := e₀.symm (Projectivization.mk (ZMod 3) v hv0)
          have he0 : Projectivization.mk (ZMod 3) ((α : FQ) ^ i.1)
              (pow_ne_zero i.1 α.ne_zero) = Projectivization.mk (ZMod 3) v hv0 :=
            e₀.apply_symm_apply _
          obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' (ZMod 3) _ _ _ _).mp he0
          have ha_ne : a ≠ 0 := by
            intro ha0
            rw [ha0, zero_smul] at ha
            exact pow_ne_zero i.1 α.ne_zero ha.symm
          have hi_ker : (α : FQ) ^ i.1 ∈ LinearMap.ker T := by
            rw [← ha]
            exact (LinearMap.ker T).smul_mem a (LinearMap.mem_ker.mpr hv)
          have hi_notS : i ∉ S := (hnotS_iff i).mpr hi_ker
          have hci0 : φ' (e i).rep = 0 := by
            rw [← TauCeti.projectiveEvalLinearMap_apply, hw'e i]
            exact hx0 i hi_notS
          have hψi0 : ψ' ((α : FQ) ^ i.1) = 0 := (hrep_dual φ' i).mp hci0
          rw [← ha, map_smul, smul_eq_mul, mul_eq_zero] at hψi0
          exact hψi0.resolve_left ha_ne
      let f : Module.Dual (ZMod 3) (Fin b → ZMod 3) :=
        ((LinearMap.ker T).liftQ ψ' hker_le).comp
          (T.quotKerEquivOfSurjective hT_surj).symm.toLinearMap
      have hfT : f.comp T = ψ' := LinearMap.ext fun z ↦ by
        dsimp [f]
        have hq : (T.quotKerEquivOfSurjective hT_surj).symm (T z) =
            Submodule.Quotient.mk z := by
          apply (T.quotKerEquivOfSurjective hT_surj).injective
          rw [LinearEquiv.apply_symm_apply]
          rfl
        rw [hq, Submodule.liftQ_apply]
      refine ⟨f, Subtype.ext (_root_.funext fun j ↦ ?_)⟩
      dsimp [toShorten]
      have hφ_eq : (f.comp T).comp L.symm.toLinearMap = φ' := by
        rw [hfT]
        ext u
        simp [ψ']
      change ((f.comp T).comp L.symm.toLinearMap) (e j.1).rep = y j
      rw [hφ_eq, ← hxy j, ← hw'e j.1, TauCeti.projectiveEvalLinearMap_apply]
    exact LinearEquiv.ofBijective toShorten ⟨hinj, hsurj⟩
  have hdim_C' : Module.finrank (ZMod 3) C' = b := by
    rw [← heq_dual.finrank_eq, Subspace.dual_finrank_eq, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  have hC'_ne : C' ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim_C'; omega
  have hdist := simplex_reindex_hammingMinDist hC'_ne
  have hgb : TauCeti.griesmerBound (Fintype.card (ZMod 3)) (Module.finrank (ZMod 3) C')
      (C' : Set (↥S → ZMod 3)).hammingMinDist = Fintype.card ↥S := by
    rw [hdim_C', hdist, hS_card, ZMod.card, hg]
  exact ⟨hS_card, hdim_C', hdist, hgb⟩

/-- **Table 2, row 6 (`[39, 3, 27]_3`)**: shortened code from `S(4, 3)` at `b = 3`. -/
theorem table2_m4_q3_b3 :
    ∃ (e : Fin 40 ≃ Projectivization (ZMod 3) (Fin 4 → ZMod 3)),
      ∀ (c : Fin 40 → ZMod 3),
        c ∈ TauCeti.reindex (TauCeti.simplexCode (ZMod 3) (Fin 4 → ZMod 3)) e →
        c ≠ 0 →
        let S := (bSymbolSupport 3 c : Set (Fin 40))
        let C' := TauCeti.shorten
          (TauCeti.reindex (TauCeti.simplexCode (ZMod 3) (Fin 4 → ZMod 3)) e) S
        Fintype.card ↥S = 39 ∧ Module.finrank (ZMod 3) C' = 3 ∧
          (C' : Set (↥S → ZMod 3)).hammingMinDist = 27 ∧
          TauCeti.griesmerBound (Fintype.card (ZMod 3)) (Module.finrank (ZMod 3) C')
            (C' : Set (↥S → ZMod 3)).hammingMinDist = Fintype.card ↥S :=
  ternary_simplex_four_universal 3 39 (by norm_num) (by norm_num) (by norm_num) (by
    rw [TauCeti.griesmerBound_def]; decide)

/-- **Table 2, row 7 (`[36, 2, 27]_3`)**: shortened code from `S(4, 3)` at `b = 2`. -/
theorem table2_m4_q3_b2 :
    ∃ (e : Fin 40 ≃ Projectivization (ZMod 3) (Fin 4 → ZMod 3)),
      ∀ (c : Fin 40 → ZMod 3),
        c ∈ TauCeti.reindex (TauCeti.simplexCode (ZMod 3) (Fin 4 → ZMod 3)) e →
        c ≠ 0 →
        let S := (bSymbolSupport 2 c : Set (Fin 40))
        let C' := TauCeti.shorten
          (TauCeti.reindex (TauCeti.simplexCode (ZMod 3) (Fin 4 → ZMod 3)) e) S
        Fintype.card ↥S = 36 ∧ Module.finrank (ZMod 3) C' = 2 ∧
          (C' : Set (↥S → ZMod 3)).hammingMinDist = 27 ∧
          TauCeti.griesmerBound (Fintype.card (ZMod 3)) (Module.finrank (ZMod 3) C')
            (C' : Set (↥S → ZMod 3)).hammingMinDist = Fintype.card ↥S :=
  ternary_simplex_four_universal 2 36 (by norm_num) (by norm_num) (by norm_num) (by
    rw [TauCeti.griesmerBound_def]; decide)

end TernarySimplexRows

end TableTwo

end Papers.arxiv_2203_11567
