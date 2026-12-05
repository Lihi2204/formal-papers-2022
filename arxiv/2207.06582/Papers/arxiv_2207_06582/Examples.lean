module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Oyem, Temitope Gbolahan Jaiyeola,
   "Parastrophes and Cosets of Soft Quasigroups", arXiv:2207.06582,
   https://arxiv.org/abs/2207.06582. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06582.ExampleCarriers
public import Papers.arxiv_2207_06582.CosetsAndMeans

/-!
# Concrete Quasigroup Examples and Non-Vacuity Witnesses

Formalization of all concrete finite quasigroup and soft quasigroup examples in Oyem and Jaiyéọlá
(`arXiv:2207.06582`), together with intended-domain non-vacuity checks:
- **Example 2.1** (`\label{Exam0}`, Table 2.2): verification that subtables 2 (`ParastropheOp Q6`),
  3 (`ParastropheRdiv Q6`), and 4 (`ParastropheLdiv Q6`) match the printed Table 2.2
  (`table2_2_first_four_match`), proof that the printed 5th subtable (`//`) violates the Latin
  square property (`rawTable2_2_opRdiv_not_quasigroup`) and differs from `ParastropheOpRdiv Q6`
  (`rawTable2_2_opRdiv_ne_parastropheOpRdiv`), and proof that the printed 6th subtable (`\\`)
  equals `ParastropheOpRdiv Q6` (`rawTable2_2_opLdiv_eq_parastropheOpRdiv`) rather than
  `ParastropheOpLdiv Q6` (`rawTable2_2_opLdiv_ne_parastropheOpLdiv`).
- **Remark 3.1, Table 3.1, Example 3.1, and Example 3.2**:
  counterexample over `Multiplicative ℤ` showing that a soft groupoid over a quasigroup need not
  be a soft quasigroup (`rem3_1_softGroupoid_not_necessarily_softQuasigroup`), refutation of the raw
  printed Table 3.1 (`rawTable3_1_not_quasigroup`), verification of the soft quasigroup `(F, A)` in
  Example 3.1 (`exam3_1_isSoftQuasigroup`), and verification of the proper soft subquasigroup
  inclusion `(F, A) ≤ (G, B)` in Example 3.2 both for `G(γ₄) = {1}`
  (`exam3_2_proper_softSubquasigroup`) and for an arbitrary subquasigroup `G(γ₄) = H ≤ Q8`
  (`exam3_2_proper_softSubquasigroup_any`).
- **Example 3.3 (`\label{Exam3}`, Remark 3.2, Table 3.3)**: verification that `(F, A)` over `Q6` and
  all five parastrophes are soft quasigroups (`exam3_3_parastrophes`), verification of the `3 × 3`
  Cayley tables on `{1, 3, 4}` across all six operations (`exam3_3_tables_match`), verification of
  the printed `3 × 3` subtables for `//` (`rawTable3_3_opRdiv_not_latin`) and `\\`
  (`rawTable3_3_opLdiv_eq_ldiv`), and witness to Remark 3.2 showing equal parameter sets with
  distinct operations (`exam3_3_parastrophes_not_equal`).
- **Intended-domain non-vacuity witnesses**: witnesses for distributive soft quasigroups
  (`witness_midpointZMod3_distributiveSoftQuasigroup`), normal distributive soft quasigroups
  (`witness_affineGF4_normalDistributiveSoftQuasigroup`), soft groups (`witness_zmod4_softGroup`),
  non-associative soft loops (`witness_commLoop6_softLoop`), and order/mean invariants
  (`witness_exam3_1_orderAndMeans`).

## Main declarations

- `Papers.arxiv_2207_06582.table2_2_first_four_match`: verification of subtables 2–4 of Table 2.2.
- `Papers.arxiv_2207_06582.rawTable2_2_opRdiv_not_quasigroup`,
  `Papers.arxiv_2207_06582.rawTable2_2_opRdiv_ne_parastropheOpRdiv`,
  `Papers.arxiv_2207_06582.rawTable2_2_opLdiv_eq_parastropheOpRdiv`,
  `Papers.arxiv_2207_06582.rawTable2_2_opLdiv_ne_parastropheOpLdiv`:
  verification of printed subtables 5 and 6 of Table 2.2.
- `Papers.arxiv_2207_06582.rem3_1_softGroupoid_not_necessarily_softQuasigroup`:
  counterexample for Remark 3.1 showing a soft groupoid over a quasigroup need not be a soft
  quasigroup.
- `Papers.arxiv_2207_06582.rawTable3_1_not_quasigroup`: refutation of the raw printed Table 3.1.
- `Papers.arxiv_2207_06582.exam3_1_isSoftQuasigroup`: verification of Example 3.1.
- `Papers.arxiv_2207_06582.exam3_2_proper_softSubquasigroup`,
  `Papers.arxiv_2207_06582.exam3_2_proper_softSubquasigroup_any`:
  verification of Example 3.2.
- `Papers.arxiv_2207_06582.exam3_3_parastrophes`,
  `Papers.arxiv_2207_06582.exam3_3_tables_match`,
  `Papers.arxiv_2207_06582.rawTable3_3_opRdiv_not_latin`,
  `Papers.arxiv_2207_06582.rawTable3_3_opLdiv_eq_ldiv`,
  `Papers.arxiv_2207_06582.exam3_3_parastrophes_not_equal`:
  verification of Example 3.3, Table 3.3, and Remark 3.2.
- `Papers.arxiv_2207_06582.witness_midpointZMod3_distributiveSoftQuasigroup`,
  `Papers.arxiv_2207_06582.witness_affineGF4_normalDistributiveSoftQuasigroup`,
  `Papers.arxiv_2207_06582.witness_zmod4_softGroup`,
  `Papers.arxiv_2207_06582.witness_commLoop6_softLoop`,
  `Papers.arxiv_2207_06582.witness_exam3_1_orderAndMeans`:
  joint intended-domain non-vacuity witnesses.

## Source correspondence

`main.tex` (`arXiv:2207.06582`, submitted 2022-07-13):
- Section 2.1, Example `\label{Exam0}` & Table 2.2 (lines 202–283): `table2_2_first_four_match`,
  `rawTable2_2_opRdiv_not_quasigroup`, `rawTable2_2_opRdiv_ne_parastropheOpRdiv`,
  `rawTable2_2_opLdiv_eq_parastropheOpRdiv`, `rawTable2_2_opLdiv_ne_parastropheOpLdiv`.
- Section 3.1, Remark 3.1, Table 3.1 & Examples `\label{Exam1}`, `\label{Exam2}` (lines 421–498):
  `rem3_1_softGroupoid_not_necessarily_softQuasigroup`, `rawTable3_1_not_quasigroup`,
  `exam3_1_isSoftQuasigroup`, `exam3_2_proper_softSubquasigroup`,
  `exam3_2_proper_softSubquasigroup_any`.
- Section 3.2, Remark 3.2, Example `\label{Exam3}` & Table 3.3 (lines 534–715):
  `exam3_3_parastrophes`, `exam3_3_tables_match`, `rawTable3_3_opRdiv_not_latin`,
  `rawTable3_3_opLdiv_eq_ldiv`, `exam3_3_parastrophes_not_equal`.

## Formalization Notes

1. Table 2.2 (lines 258–281): the printed 5th subtable (`//`) is not a Latin square
   (`rawTable2_2_opRdiv_not_quasigroup`) and differs from `ParastropheOpRdiv Q6`
   (`rawTable2_2_opRdiv_ne_parastropheOpRdiv`), while the printed 6th subtable (`\\`) equals
   `ParastropheOpRdiv Q6` (`rawTable2_2_opLdiv_eq_parastropheOpRdiv`) rather than
   `ParastropheOpLdiv Q6` (`rawTable2_2_opLdiv_ne_parastropheOpLdiv`).
2. Table 3.1 (line 440): Row 6 is printed as `5 6 7 8 4 2 3 l` instead of `5 6 7 8 1 2 3 4`
   (`rawTable3_1_not_quasigroup`).
3. Table 3.3 (lines 680–685 and 708–710): the printed `3 × 3` subtables for `//` and `\\`
   repeat the `/` and `\` rows instead of their transposes (`rawTable3_3_opRdiv_not_latin`,
   `rawTable3_3_opLdiv_eq_ldiv`); see `exam3_3_tables_match` and
   `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2207_06582

/-! ### Example 2.1: Table 2.2 Parastrophes of `Q6` -/

section Example2_1

/-- Printed 2nd subtable (`\star`) of Table 2.2 (0-based indices for `1..6`). -/
@[expose] def printedTable2_2OpMul (a b : Fin 6) : Fin 6 :=
  match a, b with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 4 | 0, 5 => 5
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 4 | 1, 3 => 5 | 1, 4 => 3 | 1, 5 => 2
  | 2, 0 => 2 | 2, 1 => 4 | 2, 2 => 3 | 2, 3 => 0 | 2, 4 => 5 | 2, 5 => 1
  | 3, 0 => 3 | 3, 1 => 5 | 3, 2 => 0 | 3, 3 => 2 | 3, 4 => 1 | 3, 5 => 4
  | 4, 0 => 5 | 4, 1 => 2 | 4, 2 => 1 | 4, 3 => 4 | 4, 4 => 0 | 4, 5 => 3
  | 5, 0 => 4 | 5, 1 => 3 | 5, 2 => 5 | 5, 3 => 1 | 5, 4 => 2 | 5, 5 => 0

/-- Printed 3rd subtable (`/`) of Table 2.2 (0-based indices for `1..6`). -/
@[expose] def printedTable2_2RdivMul (a b : Fin 6) : Fin 6 :=
  match a, b with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 3 | 0, 3 => 2 | 0, 4 => 4 | 0, 5 => 5
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 5 | 1, 3 => 4 | 1, 4 => 2 | 1, 5 => 3
  | 2, 0 => 2 | 2, 1 => 5 | 2, 2 => 0 | 2, 3 => 3 | 2, 4 => 1 | 2, 5 => 4
  | 3, 0 => 3 | 3, 1 => 4 | 3, 2 => 2 | 3, 3 => 0 | 3, 4 => 5 | 3, 5 => 1
  | 4, 0 => 4 | 4, 1 => 2 | 4, 2 => 1 | 4, 3 => 5 | 4, 4 => 3 | 4, 5 => 0
  | 5, 0 => 5 | 5, 1 => 3 | 5, 2 => 4 | 5, 3 => 1 | 5, 4 => 0 | 5, 5 => 2

/-- Printed 4th subtable (`\`) of Table 2.2 (0-based indices for `1..6`). -/
@[expose] def printedTable2_2LdivMul (a b : Fin 6) : Fin 6 :=
  match a, b with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 5 | 0, 5 => 4
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 4 | 1, 3 => 5 | 1, 4 => 2 | 1, 5 => 3
  | 2, 0 => 3 | 2, 1 => 4 | 2, 2 => 0 | 2, 3 => 2 | 2, 4 => 1 | 2, 5 => 5
  | 3, 0 => 2 | 3, 1 => 5 | 3, 2 => 3 | 3, 3 => 0 | 3, 4 => 4 | 3, 5 => 1
  | 4, 0 => 4 | 4, 1 => 3 | 4, 2 => 5 | 4, 3 => 1 | 4, 4 => 0 | 4, 5 => 2
  | 5, 0 => 5 | 5, 1 => 2 | 5, 2 => 1 | 5, 3 => 4 | 5, 4 => 3 | 5, 5 => 0

/-- Subtables 2 (`ParastropheOp Q6`), 3 (`ParastropheRdiv Q6`), and 4 (`ParastropheLdiv Q6`) of
Table 2.2 match the printed tables on all 36 pairs `(a, b) : Fin 6 × Fin 6`. -/
theorem table2_2_first_four_match :
    (∀ a b : Fin 6,
      ((⟨⟨a⟩⟩ : Quasigroup.ParastropheOp Q6) * ⟨⟨b⟩⟩).val.val = printedTable2_2OpMul a b) ∧
    (∀ a b : Fin 6,
      ((⟨⟨a⟩⟩ : Quasigroup.ParastropheRdiv Q6) * ⟨⟨b⟩⟩).val.val =
        printedTable2_2RdivMul a b) ∧
    (∀ a b : Fin 6,
      ((⟨⟨a⟩⟩ : Quasigroup.ParastropheLdiv Q6) * ⟨⟨b⟩⟩).val.val =
        printedTable2_2LdivMul a b) := by
  decide

/-- **Refutation of printed 5th subtable (`//`) of Table 2.2**: `rawTable2_2OpRdivMul` is not a
quasigroup table because `rawTable2_2OpRdivMul 0 2 = 2 = rawTable2_2OpRdivMul 3 2`. -/
theorem rawTable2_2_opRdiv_not_quasigroup :
    ¬ ∀ a b : Fin 6, ∃! y : Fin 6, rawTable2_2OpRdivMul y a = b := by
  intro h
  obtain ⟨_, _, huniq⟩ := h 2 2
  have h0 : rawTable2_2OpRdivMul 0 2 = 2 := rfl
  have h3 : rawTable2_2OpRdivMul 3 2 = 2 := rfl
  exact absurd ((huniq 0 h0).trans (huniq 3 h3).symm) (by decide)

/-- The printed 5th subtable (`//`) of Table 2.2 differs from `ParastropheOpRdiv Q6`. -/
theorem rawTable2_2_opRdiv_ne_parastropheOpRdiv :
    rawTable2_2OpRdivMul ≠
      fun a b : Fin 6 ↦ ((⟨⟨a⟩⟩ : Quasigroup.ParastropheOpRdiv Q6) * ⟨⟨b⟩⟩).val.val := by
  intro h
  have h20 := congrFun (congrFun h 2) 0
  revert h20
  decide

/-- The printed 6th subtable (`\\`) of Table 2.2 coincides entrywise with `ParastropheOpRdiv Q6`. -/
theorem rawTable2_2_opLdiv_eq_parastropheOpRdiv :
    ∀ a b : Fin 6,
      rawTable2_2OpLdivMul a b =
        ((⟨⟨a⟩⟩ : Quasigroup.ParastropheOpRdiv Q6) * ⟨⟨b⟩⟩).val.val := by
  decide

/-- The printed 6th subtable (`\\`) of Table 2.2 differs from `ParastropheOpLdiv Q6`. -/
theorem rawTable2_2_opLdiv_ne_parastropheOpLdiv :
    rawTable2_2OpLdivMul ≠
      fun a b : Fin 6 ↦ ((⟨⟨a⟩⟩ : Quasigroup.ParastropheOpLdiv Q6) * ⟨⟨b⟩⟩).val.val := by
  intro h
  have h02 := congrFun (congrFun h 0) 2
  revert h02
  decide

end Example2_1

/-! ### Remark 3.1: Soft Groupoids Need Not Be Soft Quasigroups -/

section Remark3_1

/-- **Remark 3.1** (`main.tex` lines 421–423): every soft quasigroup is a soft groupoid, but the
converse does not necessarily hold. Over the infinite quasigroup `Multiplicative ℤ`, the constant
soft set `F(()) = {Multiplicative.ofAdd n | (0 : ℤ) ≤ n}` on `A = Set.univ` is a soft groupoid
that is not a soft quasigroup (since `ofAdd 1, ofAdd 0 ∈ F(())` while
`Quasigroup.ldiv (ofAdd 1) (ofAdd 0) = ofAdd (-1) ∉ F(())`). -/
theorem rem3_1_softGroupoid_not_necessarily_softQuasigroup :
    ∃ (F : ParamSoftSet (Multiplicative ℤ) PUnit.{1}),
      IsSoftGroupoid (Multiplicative ℤ) F ∧
      ¬ IsSoftQuasigroup (Multiplicative ℤ) F := by
  let S : Set (Multiplicative ℤ) := {x | ∃ n : ℤ, 0 ≤ n ∧ Multiplicative.ofAdd n = x}
  let F : ParamSoftSet (Multiplicative ℤ) PUnit.{1} := ⟨⟨fun _ ↦ S⟩, Set.univ⟩
  refine ⟨F, fun _ _ ↦ ⟨⟨Multiplicative.ofAdd 0, ⟨0, le_rfl, rfl⟩⟩, ?_⟩, fun hSq ↦ ?_⟩
  · rintro _ _ ⟨m, hm, rfl⟩ ⟨n, hn, rfl⟩
    exact ⟨m + n, add_nonneg hm hn, (ofAdd_add m n).symm⟩
  · have hSub : Quasigroup.IsSubquasigroup (Multiplicative ℤ) S := hSq () trivial
    have hMem0 : Multiplicative.ofAdd (0 : ℤ) ∈ S := ⟨0, le_rfl, rfl⟩
    have hMem1 : Multiplicative.ofAdd (1 : ℤ) ∈ S := ⟨1, zero_le_one, rfl⟩
    have hLdiv :
        Quasigroup.ldiv (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (0 : ℤ)) ∈ S :=
      hSub.2.2.1 hMem1 hMem0
    rw [Loop.group_ldiv, ← ofAdd_neg, ← ofAdd_add] at hLdiv
    rcases hLdiv with ⟨n, hn, hEq⟩
    have hEq' : n = (-1 : ℤ) + 0 := Multiplicative.ofAdd.injective hEq
    omega

end Remark3_1

/-! ### Table 3.1, Example 3.1, and Example 3.2: 8-Element Quasigroup `Q8` -/

section Examples3_1_and_3_2

/-- **Refutation of raw Table 3.1**: the raw printed table in Table 3.1 is *not* a quasigroup,
because `rawTable3_1Mul 5 4 = 3 = rawTable3_1Mul 7 4` (column 5 repeats `4` and omits `1`) and
`rawTable3_1Mul 5 7 = 0 = rawTable3_1Mul 7 7` (column 8 repeats `1` and omits `4`). -/
theorem rawTable3_1_not_quasigroup :
    ¬ ∀ a b : Fin 8, ∃! y : Fin 8, rawTable3_1Mul y a = b := by
  intro h
  obtain ⟨_, _, huniq⟩ := h 4 3
  have h5 : rawTable3_1Mul 5 4 = 3 := rfl
  have h7 : rawTable3_1Mul 7 4 = 3 := rfl
  have heq : (5 : Fin 8) = 7 := (huniq 5 h5).trans (huniq 7 h7).symm
  exact absurd heq (by decide)

/-- Soft set `(F, A)` of Example 3.1 over `Q8` with `A = {γ₁, γ₂, γ₃}` and
`F(γ₁) = {1, 2}`, `F(γ₂) = {1, 2, 3, 4}`, `F(γ₃) = {1, 2, 7, 8}`. -/
def exam3_1_softSet : ParamSoftSet Q8 Param6 where
  toSoftSet := ⟨fun
    | 0 => {⟨0⟩, ⟨1⟩}
    | 1 => {⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩}
    | 2 => {⟨0⟩, ⟨1⟩, ⟨6⟩, ⟨7⟩}
    | _ => {⟨0⟩}⟩
  params := {0, 1, 2}

@[simp]
theorem exam3_1_softSet_params : exam3_1_softSet.params = {0, 1, 2} := by rfl

@[simp]
theorem exam3_1_softSet_apply (a : Param6) :
    exam3_1_softSet a =
      match a with
      | 0 => {⟨0⟩, ⟨1⟩}
      | 1 => {⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩}
      | 2 => {⟨0⟩, ⟨1⟩, ⟨6⟩, ⟨7⟩}
      | _ => {⟨0⟩} := by rfl

/-- **Example 3.1**: `(F, A)` is a soft quasigroup over `Q8`. -/
theorem exam3_1_isSoftQuasigroup : IsSoftQuasigroup Q8 exam3_1_softSet := by
  intro a ha
  simp only [exam3_1_softSet_params, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl
  · refine ⟨⟨⟨0⟩, by simp⟩, ?_, ?_, ?_⟩ <;>
      intro x y hx hy <;> simp only [exam3_1_softSet_apply,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢ <;>
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  · refine ⟨⟨⟨0⟩, by simp⟩, ?_, ?_, ?_⟩ <;>
      intro x y hx hy <;> simp only [exam3_1_softSet_apply,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢ <;>
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> decide
  · refine ⟨⟨⟨0⟩, by simp⟩, ?_, ?_, ?_⟩ <;>
      intro x y hx hy <;> simp only [exam3_1_softSet_apply,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢ <;>
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> decide

/-- Soft set `(F, A)` of Example 3.2 over `Q8` with `A = {γ₁, γ₂, γ₃}` and
`F(γ₁) = {1}`, `F(γ₂) = {1, 2}`, `F(γ₃) = {1, 2, 7, 8}`. -/
def exam3_2_sub : ParamSoftSet Q8 Param6 where
  toSoftSet := ⟨fun
    | 0 => {⟨0⟩}
    | 1 => {⟨0⟩, ⟨1⟩}
    | 2 => {⟨0⟩, ⟨1⟩, ⟨6⟩, ⟨7⟩}
    | _ => {⟨0⟩}⟩
  params := {0, 1, 2}

@[simp]
theorem exam3_2_sub_params : exam3_2_sub.params = {0, 1, 2} := by rfl

@[simp]
theorem exam3_2_sub_apply (a : Param6) :
    exam3_2_sub a =
      match a with
      | 0 => {⟨0⟩}
      | 1 => {⟨0⟩, ⟨1⟩}
      | 2 => {⟨0⟩, ⟨1⟩, ⟨6⟩, ⟨7⟩}
      | _ => {⟨0⟩} := by rfl

/-- Soft set `(G, B)` of Example 3.2 over `Q8` with `B = {γ₁, γ₂, γ₃, γ₄}` and
`G(γ₁) = {1, 2}`, `G(γ₂) = {1, 2, 3, 4}`, `G(γ₃) = Q8`, `G(γ₄) = {1}`. -/
def exam3_2_sup : ParamSoftSet Q8 Param6 where
  toSoftSet := ⟨fun
    | 0 => {⟨0⟩, ⟨1⟩}
    | 1 => {⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩}
    | 2 => Set.univ
    | _ => {⟨0⟩}⟩
  params := {0, 1, 2, 3}

@[simp]
theorem exam3_2_sup_params : exam3_2_sup.params = {0, 1, 2, 3} := by rfl

@[simp]
theorem exam3_2_sup_apply (a : Param6) :
    exam3_2_sup a =
      match a with
      | 0 => {⟨0⟩, ⟨1⟩}
      | 1 => {⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩}
      | 2 => Set.univ
      | _ => {⟨0⟩} := by rfl

/-- **Example 3.2 (general `G(γ₄) = H ≤ Q8`)**: for any subquasigroup `H ≤ Q8`
assigned to `G(γ₄)`, `(F, A)` is a proper soft subquasigroup of `(G, B)`. -/
theorem exam3_2_proper_softSubquasigroup_any (H : Set Q8)
    (hH : Quasigroup.IsSubquasigroup Q8 H) :
    let G : ParamSoftSet Q8 Param6 :=
      ⟨⟨fun
        | 0 => {⟨0⟩, ⟨1⟩}
        | 1 => {⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩}
        | 2 => Set.univ
        | _ => H⟩, {0, 1, 2, 3}⟩
    IsSoftSubquasigroup exam3_2_sub G ∧
    ¬ IsSoftSubquasigroup G exam3_2_sub ∧
    ¬ exam3_2_sub.IsSoftEqual G := by
  intro G
  have hF : IsSoftQuasigroup Q8 exam3_2_sub := by
    intro a ha
    simp only [exam3_2_sub_params, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · refine ⟨⟨⟨0⟩, by simp⟩, ?_, ?_, ?_⟩ <;>
        intro x y hx hy <;> simp only [exam3_2_sub_apply, Set.mem_singleton_iff] at hx hy ⊢ <;>
        rcases hx with rfl <;> rcases hy with rfl <;> decide
    · exact exam3_1_isSoftQuasigroup 0 (by simp)
    · exact exam3_1_isSoftQuasigroup 2 (by simp)
  have hG : IsSoftQuasigroup Q8 G := by
    intro a ha
    simp only [G, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact exam3_1_isSoftQuasigroup 0 (by simp)
    · exact exam3_1_isSoftQuasigroup 1 (by simp)
    · exact ⟨⟨⟨0⟩, trivial⟩, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial,
        fun _ _ _ _ ↦ trivial⟩
    · exact hH
  have hSub : exam3_2_sub.IsSoftSubset G := by
    refine ⟨?_, ?_⟩
    · intro a ha
      simp only [exam3_2_sub_params, G, Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
      rcases ha with rfl | rfl | rfl <;> simp
    · intro a ha x hx
      simp only [exam3_2_sub_params, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl
      · simp only [exam3_2_sub_apply, G,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        exact Or.inl hx
      · simp only [exam3_2_sub_apply, G,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl <;> simp
      · trivial
  have hNotSup : ¬ G.IsSoftSubset exam3_2_sub := by
    rintro ⟨hpar, _⟩
    have h3 : (3 : Param6) ∈ exam3_2_sub.params := hpar (by simp [G])
    simp only [exam3_2_sub_params, Set.mem_insert_iff, Set.mem_singleton_iff] at h3
    revert h3
    decide
  exact ⟨⟨hF, hG, hSub⟩, fun h ↦ hNotSup h.2.2, fun h ↦ hNotSup h.2⟩

/-- **Example 3.2**: `(F, A)` is a proper soft subquasigroup of `(G, B)`
(`(F, A) ≤ (G, B)`, `(G, B) ≰ (F, A)`, and `(F, A) ≠ (G, B)`). -/
theorem exam3_2_proper_softSubquasigroup :
    IsSoftSubquasigroup exam3_2_sub exam3_2_sup ∧
    ¬ IsSoftSubquasigroup exam3_2_sup exam3_2_sub ∧
    ¬ exam3_2_sub.IsSoftEqual exam3_2_sup := by
  have hSingleton : Quasigroup.IsSubquasigroup Q8 ({⟨0⟩} : Set Q8) := by
    refine ⟨⟨⟨0⟩, rfl⟩, ?_, ?_, ?_⟩ <;>
      intro x y hx hy <;> simp only [Set.mem_singleton_iff] at hx hy ⊢ <;>
      rcases hx with rfl <;> rcases hy with rfl <;> decide
  exact exam3_2_proper_softSubquasigroup_any {⟨0⟩} hSingleton

end Examples3_1_and_3_2

/-! ### Example 3.3: Soft Quasigroup over `Q6` and Its Five Parastrophes -/

section Example3_3

/-- Soft set `(F, A)` of Example 3.3 over `Q6` with `A = {γ₁, γ₂, γ₃}` and
`F(γ₁) = {1}`, `F(γ₂) = {1, 2}`, `F(γ₃) = {1, 3, 4}`. -/
def exam3_3_softSet : ParamSoftSet Q6 Param6 where
  toSoftSet := ⟨fun
    | 0 => {⟨0⟩}
    | 1 => {⟨0⟩, ⟨1⟩}
    | 2 => {⟨0⟩, ⟨2⟩, ⟨3⟩}
    | _ => {⟨0⟩}⟩
  params := {0, 1, 2}

@[simp]
theorem exam3_3_softSet_params : exam3_3_softSet.params = {0, 1, 2} := by rfl

@[simp]
theorem exam3_3_softSet_apply (a : Param6) :
    exam3_3_softSet a =
      match a with
      | 0 => {⟨0⟩}
      | 1 => {⟨0⟩, ⟨1⟩}
      | 2 => {⟨0⟩, ⟨2⟩, ⟨3⟩}
      | _ => {⟨0⟩} := by rfl

/-- **Example 3.3**: `(F, A)_{(Q6, ·)}` and all five of its parastrophes are
soft quasigroups over `Q6` and its parastrophes. -/
theorem exam3_3_parastrophes :
    IsSoftQuasigroup Q6 exam3_3_softSet ∧
    IsSoftQuasigroup (Quasigroup.ParastropheOp Q6) (parastropheOp exam3_3_softSet) ∧
    IsSoftQuasigroup (Quasigroup.ParastropheLdiv Q6) (parastropheLdiv exam3_3_softSet) ∧
    IsSoftQuasigroup (Quasigroup.ParastropheRdiv Q6) (parastropheRdiv exam3_3_softSet) ∧
    IsSoftQuasigroup (Quasigroup.ParastropheOpLdiv Q6) (parastropheOpLdiv exam3_3_softSet) ∧
    IsSoftQuasigroup (Quasigroup.ParastropheOpRdiv Q6) (parastropheOpRdiv exam3_3_softSet) := by
  have hF : IsSoftQuasigroup Q6 exam3_3_softSet := by
    intro a ha
    simp only [exam3_3_softSet_params, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · refine ⟨⟨⟨0⟩, by simp⟩, ?_, ?_, ?_⟩ <;>
        intro x y hx hy <;> simp only [exam3_3_softSet_apply, Set.mem_singleton_iff] at hx hy ⊢ <;>
        rcases hx with rfl <;> rcases hy with rfl <;> decide
    · refine ⟨⟨⟨0⟩, by simp⟩, ?_, ?_, ?_⟩ <;>
        intro x y hx hy <;> simp only [exam3_3_softSet_apply,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢ <;>
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
    · refine ⟨⟨⟨0⟩, by simp⟩, ?_, ?_, ?_⟩ <;>
        intro x y hx hy <;> simp only [exam3_3_softSet_apply,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢ <;>
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide
  exact ⟨hF,
    isSoftQuasigroup_parastropheOp_iff.mpr hF,
    isSoftQuasigroup_parastropheLdiv_iff.mpr hF,
    isSoftQuasigroup_parastropheRdiv_iff.mpr hF,
    isSoftQuasigroup_parastropheOpLdiv_iff.mpr hF,
    isSoftQuasigroup_parastropheOpRdiv_iff.mpr hF⟩

/-- Concrete `3 × 3` Cayley tables on `{1, 3, 4}` (`⟨0⟩, ⟨2⟩, ⟨3⟩` in `Q6`) across `·`, `⊛`, `/`,
`\`, `//`, and `\\` in Table 3.3. -/
theorem exam3_3_tables_match :
    (∀ a ∈ ({0, 2, 3} : Finset (Fin 6)), ∀ b ∈ ({0, 2, 3} : Finset (Fin 6)),
      ((⟨a⟩ : Q6) * ⟨b⟩).val =
        match a, b with
        | 0, 0 => 0 | 0, 2 => 2 | 0, 3 => 3
        | 2, 0 => 2 | 2, 2 => 3 | 2, 3 => 0
        | 3, 0 => 3 | 3, 2 => 0 | _, _ => 2) ∧
    (∀ a ∈ ({0, 2, 3} : Finset (Fin 6)), ∀ b ∈ ({0, 2, 3} : Finset (Fin 6)),
      ((⟨⟨a⟩⟩ : Quasigroup.ParastropheOp Q6) * ⟨⟨b⟩⟩).val.val =
        match a, b with
        | 0, 0 => 0 | 0, 2 => 2 | 0, 3 => 3
        | 2, 0 => 2 | 2, 2 => 3 | 2, 3 => 0
        | 3, 0 => 3 | 3, 2 => 0 | _, _ => 2) ∧
    (∀ a ∈ ({0, 2, 3} : Finset (Fin 6)), ∀ b ∈ ({0, 2, 3} : Finset (Fin 6)),
      ((⟨⟨a⟩⟩ : Quasigroup.ParastropheRdiv Q6) * ⟨⟨b⟩⟩).val.val =
        match a, b with
        | 0, 0 => 0 | 0, 2 => 3 | 0, 3 => 2
        | 2, 0 => 2 | 2, 2 => 0 | 2, 3 => 3
        | 3, 0 => 3 | 3, 2 => 2 | _, _ => 0) ∧
    (∀ a ∈ ({0, 2, 3} : Finset (Fin 6)), ∀ b ∈ ({0, 2, 3} : Finset (Fin 6)),
      ((⟨⟨a⟩⟩ : Quasigroup.ParastropheLdiv Q6) * ⟨⟨b⟩⟩).val.val =
        match a, b with
        | 0, 0 => 0 | 0, 2 => 2 | 0, 3 => 3
        | 2, 0 => 3 | 2, 2 => 0 | 2, 3 => 2
        | 3, 0 => 2 | 3, 2 => 3 | _, _ => 0) ∧
    (∀ a ∈ ({0, 2, 3} : Finset (Fin 6)), ∀ b ∈ ({0, 2, 3} : Finset (Fin 6)),
      ((⟨⟨a⟩⟩ : Quasigroup.ParastropheOpRdiv Q6) * ⟨⟨b⟩⟩).val.val =
        match a, b with
        | 0, 0 => 0 | 0, 2 => 2 | 0, 3 => 3
        | 2, 0 => 3 | 2, 2 => 0 | 2, 3 => 2
        | 3, 0 => 2 | 3, 2 => 3 | _, _ => 0) ∧
    (∀ a ∈ ({0, 2, 3} : Finset (Fin 6)), ∀ b ∈ ({0, 2, 3} : Finset (Fin 6)),
      ((⟨⟨a⟩⟩ : Quasigroup.ParastropheOpLdiv Q6) * ⟨⟨b⟩⟩).val.val =
        match a, b with
        | 0, 0 => 0 | 0, 2 => 3 | 0, 3 => 2
        | 2, 0 => 2 | 2, 2 => 0 | 2, 3 => 3
        | 3, 0 => 3 | 3, 2 => 2 | _, _ => 0) := by
  decide

/-- Printed `3 × 3` subtable for `//` on `{1, 3, 4}` (`{0, 2, 3}` in 0-based `Fin 6`) in Table 3.3
(`main.tex` lines 680–685: rows `1 3 4 / 3 1 4 / 4 3 1`). -/
@[expose] def rawTable3_3OpRdivMul (a b : Fin 6) : Fin 6 :=
  match a, b with
  | 0, 0 => 0 | 0, 2 => 2 | 0, 3 => 3
  | 2, 0 => 2 | 2, 2 => 0 | 2, 3 => 3
  | 3, 0 => 3 | 3, 2 => 2 | _, _ => 0

/-- Printed `3 × 3` subtable for `\\` on `{1, 3, 4}` (`{0, 2, 3}` in 0-based `Fin 6`) in Table 3.3
(`main.tex` lines 708–710: rows `1 3 4 / 4 1 3 / 3 4 1`). -/
@[expose] def rawTable3_3OpLdivMul (a b : Fin 6) : Fin 6 :=
  match a, b with
  | 0, 0 => 0 | 0, 2 => 2 | 0, 3 => 3
  | 2, 0 => 3 | 2, 2 => 0 | 2, 3 => 2
  | 3, 0 => 2 | 3, 2 => 3 | _, _ => 0

/-- **Refutation of printed `3 × 3` subtable (`//`) of Table 3.3** (`main.tex` lines 680–685):
`rawTable3_3OpRdivMul` is not a Latin square on `{0, 2, 3}` because column `3` (`4` in 1-based
indexing) repeats `3` (`4` in 1-based indexing) at rows `0` and `2` (`1` and `3` in 1-based
indexing), failing unique left solvability. -/
theorem rawTable3_3_opRdiv_not_latin :
    ¬ ∀ a ∈ ({0, 2, 3} : Finset (Fin 6)), ∀ b ∈ ({0, 2, 3} : Finset (Fin 6)),
      ∃! y ∈ ({0, 2, 3} : Finset (Fin 6)), rawTable3_3OpRdivMul y a = b := by
  intro h
  obtain ⟨_, _, huniq⟩ := h 3 (by decide) 3 (by decide)
  have h0 : rawTable3_3OpRdivMul 0 3 = 3 := rfl
  have h2 : rawTable3_3OpRdivMul 2 3 = 3 := rfl
  exact absurd ((huniq 0 ⟨by decide, h0⟩).trans (huniq 2 ⟨by decide, h2⟩).symm) (by decide)

/-- The printed `3 × 3` subtable (`\\`) of Table 3.3 (`main.tex` lines 708–710) coincides on
`{0, 2, 3}` with the `\` (`ParastropheLdiv Q6`) subtable rather than `\\`
(`ParastropheOpLdiv Q6`), differing from `ParastropheOpLdiv Q6` at `(0, 2)`. -/
theorem rawTable3_3_opLdiv_eq_ldiv :
    (∀ a ∈ ({0, 2, 3} : Finset (Fin 6)), ∀ b ∈ ({0, 2, 3} : Finset (Fin 6)),
      rawTable3_3OpLdivMul a b =
        ((⟨⟨a⟩⟩ : Quasigroup.ParastropheLdiv Q6) * ⟨⟨b⟩⟩).val.val) ∧
    rawTable3_3OpLdivMul 0 2 ≠
      ((⟨⟨0⟩⟩ : Quasigroup.ParastropheOpLdiv Q6) * ⟨⟨2⟩⟩).val.val := by
  decide

/-- **Remark 3.2** (`main.tex` line 535): a soft quasigroup and its parastrophes share the same
active parameter set, while the underlying quasigroup operations need not agree. -/
theorem exam3_3_parastrophes_not_equal :
    (parastropheRdiv exam3_3_softSet).params = exam3_3_softSet.params ∧
    (⟨2⟩ : Q6) * (⟨3⟩ : Q6) ≠ ((⟨⟨2⟩⟩ : Quasigroup.ParastropheRdiv Q6) * ⟨⟨3⟩⟩).val :=
  ⟨rfl, by decide⟩

end Example3_3

/-! ### Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete nontrivial distributive soft quasigroup over `Quasigroup.MidpointZMod3` (`|Q| = 3 > 1`)
witnessing joint non-vacuity of the hypotheses of `thm3_3_distributive_parastrophes`,
`lem3_2_distributive_not_nuclear`, `lem3_2_cosetFamily_distributive`, and
`thm3_4_cosetFamily_iso_and_normal`. -/
theorem witness_midpointZMod3_distributiveSoftQuasigroup :
    ∃ (F : ParamSoftSet Quasigroup.MidpointZMod3 Bool),
      IsDistributiveSoftQuasigroup Quasigroup.MidpointZMod3 F ∧
      (F.params).Nonempty := by
  let F : ParamSoftSet Quasigroup.MidpointZMod3 Bool :=
    ⟨⟨fun b ↦ if b then {⟨0⟩} else Set.univ⟩, Set.univ⟩
  refine ⟨F, ⟨Quasigroup.MidpointZMod3.isDistributive, fun b _ ↦ ?_⟩, ⟨true, trivial⟩⟩
  cases b
  · exact ⟨⟨⟨0⟩, trivial⟩, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩
  · refine ⟨⟨⟨0⟩, by simp [F]⟩, ?_, ?_, ?_⟩ <;>
      intro x y hx hy <;> simp only [F, ite_true,
        Set.mem_singleton_iff] at hx hy ⊢ <;> rcases hx with rfl <;> rcases hy with rfl <;> decide

/-- Concrete nontrivial normal distributive soft quasigroup over `Quasigroup.AffineGF4`
(`|Q| = 4 > 1`) witnessing joint non-vacuity of `thm3_4_cosetFamily_iso_and_normal` (part 2)
and `thm3_5_normal_distributive_quotient`. -/
theorem witness_affineGF4_normalDistributiveSoftQuasigroup :
    ∃ (F : ParamSoftSet Quasigroup.AffineGF4 PUnit.{1}),
      IsDistributiveSoftQuasigroup Quasigroup.AffineGF4 F ∧
      IsNormalSoftQuasigroup Quasigroup.AffineGF4 F ∧
      (F.params).Nonempty := by
  obtain ⟨F, hDist, hNorm, a, _⟩ := thm3_5_not_necessarily_commutative
  exact ⟨F, hDist, hNorm, ⟨a.1, a.2⟩⟩

/-- Concrete nontrivial soft group over `Multiplicative (ZMod 4)` witnessing joint non-vacuity of
`thm3_1_softGroup_tfae`. -/
theorem witness_zmod4_softGroup :
    ∃ (F : ParamSoftSet (Multiplicative (ZMod 4)) Bool),
      F.IsNonNull ∧ IsSoftGroup (Multiplicative (ZMod 4)) F ∧ F.params.Nonempty := by
  let K : Subgroup (Multiplicative (ZMod 4)) :=
    { carrier := {1, Multiplicative.ofAdd 2}
      one_mem' := Or.inl rfl
      mul_mem' := by
        intro a b ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
      inv_mem' := by
        intro a ha
        rcases ha with rfl | rfl <;> decide }
  let F : ParamSoftSet (Multiplicative (ZMod 4)) Bool :=
    ⟨⟨fun b ↦ if b then (K : Set (Multiplicative (ZMod 4))) else Set.univ⟩, Set.univ⟩
  refine ⟨F, fun b _ ↦ ?_, fun b _ ↦ ?_, ⟨true, trivial⟩⟩
  · cases b
    · exact ⟨1, trivial⟩
    · exact ⟨1, Or.inl rfl⟩
  · cases b
    · exact ⟨⊤, rfl⟩
    · exact ⟨K, rfl⟩

/-- Concrete soft loop over the genuine non-associative 6-element loop `Loop.CommLoop6`
witnessing joint non-vacuity of `thm3_2_softLoop_iff_softGroupoids`. -/
theorem witness_commLoop6_softLoop :
    ∃ (F : ParamSoftSet Loop.CommLoop6 PUnit.{1}),
      IsSoftLoop Loop.CommLoop6 F ∧ F.params.Nonempty := by
  let F : ParamSoftSet Loop.CommLoop6 PUnit.{1} := ⟨⟨fun _ ↦ Set.univ⟩, Set.univ⟩
  exact ⟨F, fun _ _ ↦ Loop.isSubloop_univ, ⟨(), trivial⟩⟩

/-- Concrete witness on `exam3_1_softSet` with `A = {0, 1, 2}` evaluating `softOrder`,
`softDistinctOrder`, `softProperDistinctOrder`, `softArithmeticMean`, and `softGeometricMean`. -/
theorem witness_exam3_1_orderAndMeans :
    let A : Finset Param6 := {0, 1, 2}
    IsSoftQuasigroup Q8 exam3_1_softSet ∧
    (A : Set Param6) = exam3_1_softSet.params ∧
    softOrder exam3_1_softSet A = 10 ∧
    (let _ := Classical.propDecidable
     softDistinctOrder exam3_1_softSet A = 10) ∧
    (let _ := Classical.propDecidable
     softProperDistinctOrder exam3_1_softSet A = 10) ∧
    softArithmeticMean exam3_1_softSet A = 10 / 3 ∧
    0 < softGeometricMean exam3_1_softSet A := by
  intro A
  have hCard0 : Nat.card (exam3_1_softSet 0) = 2 := by
    rw [← Nat.card_fin 2]
    refine Nat.card_congr ⟨fun x ↦ if x.1 = ⟨0⟩ then 0 else 1,
      fun i ↦ ⟨if i = 0 then ⟨0⟩ else ⟨1⟩, by fin_cases i <;> simp⟩,
      ?_, fun i ↦ by fin_cases i <;> rfl⟩
    rintro ⟨x, hx⟩
    simp only [exam3_1_softSet_apply, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> rfl
  have hCard1 : Nat.card (exam3_1_softSet 1) = 4 := by
    rw [← Nat.card_fin 4]
    refine Nat.card_congr
      ⟨fun x ↦ if x.1 = ⟨0⟩ then 0 else if x.1 = ⟨1⟩ then 1 else if x.1 = ⟨2⟩ then 2 else 3,
       fun i ↦ ⟨match i with | 0 => ⟨0⟩ | 1 => ⟨1⟩ | 2 => ⟨2⟩ | 3 => ⟨3⟩,
         by fin_cases i <;> simp⟩,
       ?_, fun i ↦ by fin_cases i <;> rfl⟩
    rintro ⟨x, hx⟩
    simp only [exam3_1_softSet_apply, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  have hCard2 : Nat.card (exam3_1_softSet 2) = 4 := by
    rw [← Nat.card_fin 4]
    refine Nat.card_congr
      ⟨fun x ↦ if x.1 = ⟨0⟩ then 0 else if x.1 = ⟨1⟩ then 1 else if x.1 = ⟨6⟩ then 2 else 3,
       fun i ↦ ⟨match i with | 0 => ⟨0⟩ | 1 => ⟨1⟩ | 2 => ⟨6⟩ | 3 => ⟨7⟩,
         by fin_cases i <;> simp⟩,
       ?_, fun i ↦ by fin_cases i <;> rfl⟩
    rintro ⟨x, hx⟩
    simp only [exam3_1_softSet_apply, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> rfl
  have hOrd : softOrder exam3_1_softSet A = 10 := by
    rw [softOrder_def]
    simp only [A, Finset.mem_insert, Finset.mem_singleton, zero_ne_one,
      Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
      hCard0, hCard1, hCard2]
    norm_num
  have h01 : exam3_1_softSet 0 ≠ exam3_1_softSet 1 := by
    intro h
    have hx : (⟨2⟩ : Q8) ∈ exam3_1_softSet 0 := h ▸ (by simp)
    simp only [exam3_1_softSet_apply, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    revert hx
    decide
  have h02 : exam3_1_softSet 0 ≠ exam3_1_softSet 2 := by
    intro h
    have hx : (⟨6⟩ : Q8) ∈ exam3_1_softSet 0 := h ▸ (by simp)
    simp only [exam3_1_softSet_apply, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    revert hx
    decide
  have h12 : exam3_1_softSet 1 ≠ exam3_1_softSet 2 := by
    intro h
    have hx : (⟨2⟩ : Q8) ∈ exam3_1_softSet 2 := h ▸ (by simp)
    simp only [exam3_1_softSet_apply, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    revert hx
    decide
  have hNeUniv0 : exam3_1_softSet 0 ≠ Set.univ := by
    intro h
    have hx : (⟨4⟩ : Q8) ∈ exam3_1_softSet 0 := h.symm ▸ trivial
    simp only [exam3_1_softSet_apply, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    revert hx
    decide
  have hNeUniv1 : exam3_1_softSet 1 ≠ Set.univ := by
    intro h
    have hx : (⟨4⟩ : Q8) ∈ exam3_1_softSet 1 := h.symm ▸ trivial
    simp only [exam3_1_softSet_apply, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    revert hx
    decide
  have hNeUniv2 : exam3_1_softSet 2 ≠ Set.univ := by
    intro h
    have hx : (⟨4⟩ : Q8) ∈ exam3_1_softSet 2 := h.symm ▸ trivial
    simp only [exam3_1_softSet_apply, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    revert hx
    decide
  have hDistinct :
      (let _ := Classical.propDecidable
       softDistinctOrder exam3_1_softSet A = 10) := by
    dsimp only
    rw [@softDistinctOrder_def Q8 Param6 (Classical.decEq (Set Q8))]
    simp only [A, Finset.image_insert, Finset.image_singleton,
      Finset.mem_insert, Finset.mem_singleton, h01, h02, h12, or_self, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton, hCard0, hCard1, hCard2]
    norm_num
  have hProperDistinct :
      (let _ := Classical.propDecidable
       softProperDistinctOrder exam3_1_softSet A = 10) := by
    dsimp only
    rw [@softProperDistinctOrder_def Q8 Param6 (Classical.decEq (Set Q8)), Finset.sum_filter,
      Finset.sum_congr rfl fun H hH ↦ ?_]
    · rw [← @softDistinctOrder_def Q8 Param6 (Classical.decEq (Set Q8))]
      exact hDistinct
    · simp only [A, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hH
      rcases hH with ⟨a, rfl | rfl | rfl, rfl⟩
      · exact ite_eq_left_iff.mpr (fun h ↦ absurd hNeUniv0 h)
      · exact ite_eq_left_iff.mpr (fun h ↦ absurd hNeUniv1 h)
      · exact ite_eq_left_iff.mpr (fun h ↦ absurd hNeUniv2 h)
  refine ⟨exam3_1_isSoftQuasigroup, ?_, hOrd, hDistinct, hProperDistinct, ?_, ?_⟩
  · ext x
    simp [A]
  · rw [softArithmeticMean_def]
    simp only [A, hOrd, Finset.mem_insert, Finset.mem_singleton, zero_ne_one,
      Fin.reduceEq, or_self, not_false_eq_true, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    norm_num
  · rw [softGeometricMean_def]
    simp only [A, Finset.mem_insert, Finset.mem_singleton, zero_ne_one,
      Fin.reduceEq, or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton,
      hCard0, hCard1, hCard2]
    positivity

end NonVacuity

end Papers.arxiv_2207_06582
