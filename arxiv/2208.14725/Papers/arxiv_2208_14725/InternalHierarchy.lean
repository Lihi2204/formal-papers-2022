module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Dassow, Bianca Truthe, "On the
   Generative Capacity of Contextual Grammars with Strictly Locally Testable Selection
   Languages", arXiv:2208.14725, https://arxiv.org/abs/2208.14725, DOI:
   https://doi.org/10.4204/EPTCS.367.5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14725.Defs
public import Papers.arxiv_2208_14725.InternalLemma41
public import Papers.arxiv_2208_14725.InternalLemma44
public import Papers.arxiv_2208_14725.InternalOrdWitness

import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Embedding.Basic
import Papers.arxiv_2208_14725.ExternalHierarchy
import Papers.arxiv_2208_14725.ExternalInclusions
import Papers.arxiv_2208_14725.InternalLemma42
import Papers.arxiv_2208_14725.InternalLemma43
import Papers.arxiv_2208_14725.InternalLemmaKk
import Papers.arxiv_2208_14725.InternalSLTDisproof
import Papers.arxiv_2208_14725.InternalSeparationsA
import Papers.arxiv_2208_14725.InternalSeparationsB
import Papers.arxiv_2208_14725.InternalSeparationsC
import Papers.arxiv_2208_14725.InternalSeparationsD
import Papers.arxiv_2208_14725.InternalSeparationsE
import Papers.arxiv_2208_14725.InternalSeparationsF
import Papers.arxiv_2208_14725.InternalSeparationsG
import Papers.arxiv_2208_14725.OrderedAutomata
import Papers.arxiv_2208_14725.SubregularHierarchy
import Papers.arxiv_2208_14725.SubregularInclusions
import Papers.arxiv_2208_14725.SubregularWitnesses

/-!
# Internal Contextual Grammars: Complete Hierarchy (Section 4, Theorem `th-ic-struct-hier`)

This module completes Section 4 of Dassow and Truthe (`arXiv:2208.14725`, `main.tex:1004-1180`):

- `theorem_ic_slt_chain_repaired` (repaired `l-ic-th1`, `main.tex:1004-1019`): strict inclusions
  `IC COMB ⊂ IC (SLT 1)`, `IC (SLT k) ⊂ IC (SLT k')` for `1 ≤ k`, `k + 2 ≤ k'`,
  `IC (SLT k) ⊂ IC SLTAll ⊂ IC NC`, `IC DEF ⊂ IC SLTAll`, together with the incomparability
  `Incomparable (IC (SLT k)) (IC (SLT (k + 1)))` repairing the refuted step `SLT k ⊆ SLT (k + 1)`.
- `lemma_ic_slt1_ord` (`l-ic-slt1-ord`, `main.tex:1022-1028`): `IC (SLT 1) ⊂ IC ORD`.
- `lemma_ic_incomp_sltk_suf` (`l-ic-incomp+sltk-suf`, `main.tex:1082-1084`):
  `∀ k ≥ 1, Incomparable (IC (SLT k)) (IC SUF)`.
- `lemma_ic_incomp_sltk_fin_nil_def` (`l-ic-incomp+sltk-fin+nil+def`, `main.tex:1095-1107`):
  `∀ k ≥ 1`, `IC (SLT k)` is incomparable to `IC FIN`, `IC NIL`, and `IC DEF`.
- `theorem_ic_hierarchy` (`th-ic-struct-hier`, `main.tex:1170-1180`, repaired Figure 3): complete
  hierarchy of internal contextual grammar families over all 15 subregular selection classes over
  any infinite alphabet, including `IC REG = IC UF`, all solid proper inclusions (with the repaired
  `k + 2 ≤ k'` step on `SLT`), the dashed inclusion `IC ORD ⊆ IC NC`, every pairwise
  incomparability (including `IC (SLT k)` vs. `IC (SLT (k + 1))`), and all five exceptional
  non-inclusions (`IC ORD`, `IC NC`, `IC SLTAll` not contained in `IC SUF`, and `IC ORD` not
  contained in `IC (SLT k)` for `k ≥ 2` or `IC SLTAll`).
- `standing_hypotheses_nonvacuous`: concrete unconditional instantiation on `α = ℕ` certifying
  joint non-vacuity of all headline hierarchy, disproof, and repair theorems.
-/

public section

namespace Papers.arxiv_2208_14725

variable {α : Type*}

/-- Extract six pairwise distinct letters from any infinite alphabet. -/
private theorem exists_distinct_six [Infinite α] :
    ∃ a b c d e f : α,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧
      b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧
      c ≠ d ∧ c ≠ e ∧ c ≠ f ∧
      d ≠ e ∧ d ≠ f ∧
      e ≠ f := by
  let g : ℕ ↪ α := Infinite.natEmbedding α
  refine ⟨g 0, g 1, g 2, g 3, g 4, g 5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;> exact g.injective.ne (by decide)

/-! ## Theorem `l-ic-th1` (repaired), Lemma `l-ic-slt1-ord`, and Incomparability Lemmas -/

/-- **Theorem (`l-ic-th1`, `main.tex:1004-1019`, repaired for `SLT_k`)**:
Over any infinite alphabet, `IC COMB ⊂ IC (SLT 1)`, `IC (SLT k) ⊂ IC (SLT k')` for all
`1 ≤ k` and `k + 2 ≤ k'`, `IC (SLT k) ⊂ IC SLTAll ⊂ IC NC`, `IC DEF ⊂ IC SLTAll`, and
`Incomparable (IC (SLT k)) (IC (SLT (k + 1)))` for all `k ≥ 1`.

As proved in `ic_slt_not_subset_succ`, the adjacent inclusion `IC (SLT k) ⊆ IC (SLT (k + 1))`
claimed in `main.tex:1006` fails for every `k ≥ 1` under the paper's exact `SLT_k` definition;
replacing `k + 1` by `k' ≥ k + 2` restores the exact strict hierarchy, while Lemma 4.3
(`lemma_ic_34`) provides an unconditional proof of `IC COMB ⊂ IC (SLT 1)` avoiding the refuted
witness of Lemma 4.1 (`lemma_ic_32_disproof`), and `ic_ord_not_slt_witness` provides a genuine
witness for `IC SLTAll ⊂ IC NC` avoiding the refuted witness of Lemma 4.4 (`lemma_ic_35_disproof`).
-/
theorem theorem_ic_slt_chain_repaired [Infinite α] :
    (IC (COMB (α := α)) ⊂ IC (SLT 1)) ∧
    (∀ k ≥ 1, ∀ k' ≥ k + 2, IC (SLT (α := α) k) ⊂ IC (SLT k')) ∧
    (∀ k ≥ 1, IC (SLT (α := α) k) ⊂ IC SLTAll) ∧
    (IC (SLTAll (α := α)) ⊂ IC NC) ∧
    (IC (DEF (α := α)) ⊂ IC SLTAll) ∧
    (∀ k ≥ 1, Incomparable (IC (SLT (α := α) k)) (IC (SLT (k + 1)))) := by
  obtain ⟨a, b, c, d, e, f, hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf,
    hde, hdf, hef⟩ := exists_distinct_six (α := α)
  have h34 := lemma_ic_34 hab hac had hbc hbd hcd
  have hOrdNotSlt := ic_ord_not_slt_witness hab
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ic_mono comb_subset_slt1, fun h ↦
      h34.2 (ic_mono comb_subset_def (h ▸ h34.1))⟩
  · intro k hk k' hkk'
    refine ssubset_iff_subset_ne.mpr ⟨ic_mono (slt_subset_slt_of_add_two_le hk hkk'), fun h ↦ ?_⟩
    have hstep := lemma_ic_33 hab hac hbc (n := k') (by omega)
    exact lemma_ic_33_not_mem_slt_lt hab hac hbc hk (by omega) (h ▸ hstep.1)
  · intro k hk
    refine ssubset_iff_subset_ne.mpr ⟨ic_mono (slt_subset_sltAll hk), fun h ↦ ?_⟩
    have hstep := lemma_ic_33 hab hac hbc (n := k + 1) (by omega)
    have hnot := hstep.2.2
    simp only [Nat.add_sub_cancel] at hnot
    exact hnot (h ▸ ic_mono (slt_subset_sltAll (by omega : 1 ≤ k + 1)) hstep.1)
  · exact ssubset_iff_subset_ne.mpr ⟨ic_mono sltAll_subset_nc, fun h ↦
      hOrdNotSlt.2 (h ▸ ic_mono ord_subset_nc hOrdNotSlt.1)⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ic_mono def_subset_sltAll, fun h ↦
      h34.2 (h ▸ ic_mono (slt_subset_sltAll (le_refl 1)) h34.1)⟩
  · intro k hk
    rw [incomparable_iff]
    refine ⟨?_, ?_⟩
    · intro hsub
      obtain ⟨L, hLk, hLnot⟩ :=
        ic_slt_not_subset_succ hac had hae haf hcd hce hcf hde hdf hef k hk
      exact hLnot (hsub hLk)
    · intro hsub
      have hstep := lemma_ic_33 hab hac hbc (n := k + 1) (by omega)
      have hnot := hstep.2.2
      simp only [Nat.add_sub_cancel] at hnot
      exact hnot (hsub hstep.1)

/-- **Lemma (`l-ic-slt1-ord`, `main.tex:1022-1028`)**:
Over any infinite alphabet, `IC (SLT 1) ⊂ IC ORD`. -/
theorem lemma_ic_slt1_ord [Infinite α] :
    IC (SLT (α := α) 1) ⊂ IC ORD := by
  obtain ⟨a, b, _, _, _, _, hab, _⟩ := exists_distinct_six (α := α)
  have hOrdNotSlt := ic_ord_not_slt_witness hab
  exact ssubset_iff_subset_ne.mpr ⟨ic_mono slt1_subset_ord, fun h ↦
    hOrdNotSlt.2 (ic_mono (slt_subset_sltAll (le_refl 1)) (h ▸ hOrdNotSlt.1))⟩

/-- **Lemma (`l-ic-incomp+sltk-suf`, `main.tex:1082-1084`)**:
For every `k ≥ 1`, `IC (SLT k)` is incomparable to `IC SUF`. -/
theorem lemma_ic_incomp_sltk_suf [Infinite α] :
    ∀ k ≥ 1, Incomparable (IC (SLT (α := α) k)) (IC SUF) := by
  obtain ⟨a, b, c, d, _, _, hab, hac, had, _, _, hbc, hbd, _, _, hcd, _⟩ :=
    exists_distinct_six (α := α)
  obtain ⟨Lcomb, _, hLcomb_comb, _, hLcomb_not_suf⟩ := ic_fin_comb_not_mon_not_suf hab hac hbc
  intro k hk
  rw [incomparable_iff]
  refine ⟨fun hsub ↦ hLcomb_not_suf (hsub (ic_mono (comb_subset_slt hk) hLcomb_comb)),
    fun hsub ↦ (lemma_ic_Kk hab hac had hbc hbd hcd hk).2
      (hsub (lemma_ic_Kk hab hac had hbc hbd hcd hk).1)⟩

/-- **Lemma (`l-ic-incomp+sltk-fin+nil+def`, `main.tex:1095-1107`)**:
For every `k ≥ 1`, `IC (SLT k)` is incomparable to `IC FIN`, `IC NIL`, and `IC DEF`. -/
theorem lemma_ic_incomp_sltk_fin_nil_def [Infinite α] :
    ∀ k ≥ 1,
      Incomparable (IC (SLT (α := α) k)) (IC FIN) ∧
      Incomparable (IC (SLT (α := α) k)) (IC NIL) ∧
      Incomparable (IC (SLT (α := α) k)) (IC DEF) := by
  obtain ⟨a, b, c, d, _, _, hab, hac, had, _, _, hbc, hbd, _, _, hcd, _⟩ :=
    exists_distinct_six (α := α)
  have h34_not_def : langIC34 a b c d ∉ IC DEF := (lemma_ic_34 hab hac had hbc hbd hcd).2
  intro k hk
  have h34_sltk : langIC34 a b c d ∈ IC (SLT k) :=
    langIC34_mem_ic_slt_k hab hac had hbc hbd hcd hk
  have hstep := lemma_ic_33 hab hac hbc (n := k + 1) (by omega)
  have hfin_not_sltk : langECSLTStep a b c (k + 1) ∉ IC (SLT k) := by
    simpa only [Nat.add_sub_cancel] using hstep.2.2
  have hfin_in_fin : langECSLTStep a b c (k + 1) ∈ IC FIN := hstep.2.1
  have hfin_in_nil : langECSLTStep a b c (k + 1) ∈ IC NIL := ic_mono fin_subset_nil hfin_in_fin
  have hfin_in_def : langECSLTStep a b c (k + 1) ∈ IC DEF := ic_mono nil_subset_def hfin_in_nil
  refine ⟨incomparable_iff.mpr ⟨fun hsub ↦
      h34_not_def (ic_mono (fin_subset_nil.trans nil_subset_def) (hsub h34_sltk)),
      fun hsub ↦ hfin_not_sltk (hsub hfin_in_fin)⟩,
    incomparable_iff.mpr ⟨fun hsub ↦ h34_not_def (ic_mono nil_subset_def (hsub h34_sltk)),
      fun hsub ↦ hfin_not_sltk (hsub hfin_in_nil)⟩,
    incomparable_iff.mpr ⟨fun hsub ↦ h34_not_def (hsub h34_sltk),
      fun hsub ↦ hfin_not_sltk (hsub hfin_in_def)⟩⟩

/-! ## Theorem `th-ic-struct-hier` (`main.tex:1170-1180`, repaired Figure 3) -/

/-- **Theorem (`th-ic-struct-hier`, `main.tex:1170-1180`, repaired Figure 3)**:
Complete hierarchy of internal contextual grammar language families over all 15 subregular
selection classes over any infinite alphabet:

- `IC REG = IC UF`.
- Every solid proper inclusion of Figure 3, with the refuted adjacent step
  `IC (SLT k) ⊂ IC (SLT (k + 1))` replaced by the repaired `IC (SLT k) ⊂ IC (SLT k')`
  (`k' ≥ k + 2`) and `Incomparable (IC (SLT k)) (IC (SLT (k + 1)))`.
- The dashed inclusion `IC ORD ⊆ IC NC`.
- Every minimal non-inclusion implying pairwise incomparability of all non-path pairs outside
  the open pairs `(IC SUF, {IC ORD, IC NC, IC SLTAll})` and
  `(IC ORD, {IC SLTAll} ∪ {IC (SLT k) | k ≥ 2})`.
- All five exceptional non-inclusions explicitly stated in Theorem `th-ic-struct-hier`:
  `IC ORD ⊈ IC SUF`, `IC NC ⊈ IC SUF`, `IC SLTAll ⊈ IC SUF`, `IC ORD ⊈ IC SLTAll`, and
  `IC ORD ⊈ IC (SLT k)` for all `k ≥ 2`. -/
theorem theorem_ic_hierarchy [Infinite α] :
    (IC (REG (α := α)) = IC UF) ∧
    (IC (FIN (α := α)) ⊂ IC NIL) ∧
    (IC (MON (α := α)) ⊂ IC COMB) ∧
    (IC (MON (α := α)) ⊂ IC NIL) ∧
    (IC (MON (α := α)) ⊂ IC SUF) ∧
    (IC (MON (α := α)) ⊂ IC COMM) ∧
    (IC (NIL (α := α)) ⊂ IC DEF) ∧
    (IC (COMB (α := α)) ⊂ IC DEF) ∧
    (∀ k ≥ 1, IC (COMB (α := α)) ⊂ IC (SLT k)) ∧
    (IC (DEF (α := α)) ⊂ IC ORD) ∧
    (IC (DEF (α := α)) ⊂ IC SLTAll) ∧
    (IC (SLT (α := α) 1) ⊂ IC ORD) ∧
    (∀ k ≥ 1, ∀ k' ≥ k + 2, IC (SLT (α := α) k) ⊂ IC (SLT k')) ∧
    (∀ k ≥ 1, IC (SLT (α := α) k) ⊂ IC SLTAll) ∧
    (IC (SLTAll (α := α)) ⊂ IC NC) ∧
    (IC (ORD (α := α)) ⊆ IC NC) ∧
    (IC (NC (α := α)) ⊂ IC PS) ∧
    (IC (SUF (α := α)) ⊂ IC PS) ∧
    (IC (PS (α := α)) ⊂ IC REG) ∧
    (IC (COMM (α := α)) ⊂ IC CIRC) ∧
    (IC (CIRC (α := α)) ⊂ IC REG) ∧
    (∀ k ≥ 1, Incomparable (IC (SLT (α := α) k)) (IC (SLT (k + 1)))) ∧
    (¬ (IC (MON (α := α)) ⊆ IC FIN)) ∧
    (¬ (IC (FIN (α := α)) ⊆ IC MON) ∧ ¬ (IC (FIN (α := α)) ⊆ IC COMB) ∧
      ¬ (IC (FIN (α := α)) ⊆ IC SUF) ∧ ¬ (IC (FIN (α := α)) ⊆ IC CIRC) ∧
      ∀ k ≥ 1, ¬ (IC (FIN (α := α)) ⊆ IC (SLT k))) ∧
    (¬ (IC (COMB (α := α)) ⊆ IC NIL) ∧ ¬ (IC (COMB (α := α)) ⊆ IC SUF) ∧
      ¬ (IC (COMB (α := α)) ⊆ IC CIRC)) ∧
    (∀ k ≥ 1, ¬ (IC (SLT (α := α) k) ⊆ IC DEF)) ∧
    (¬ (IC (ORD (α := α)) ⊆ IC SLTAll) ∧ ∀ k ≥ 2, ¬ (IC (ORD (α := α)) ⊆ IC (SLT k))) ∧
    (¬ (IC (ORD (α := α)) ⊆ IC SUF) ∧ ¬ (IC (NC (α := α)) ⊆ IC SUF) ∧
      ¬ (IC (SLTAll (α := α)) ⊆ IC SUF)) ∧
    (¬ (IC (SUF (α := α)) ⊆ IC DEF) ∧ ¬ (IC (SUF (α := α)) ⊆ IC CIRC) ∧
      ∀ k ≥ 1, ¬ (IC (SUF (α := α)) ⊆ IC (SLT k))) ∧
    (¬ (IC (COMM (α := α)) ⊆ IC PS)) ∧
    (¬ (IC (CIRC (α := α)) ⊆ IC COMM)) := by
  obtain ⟨a, b, c, d, e, f, hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf,
    hde, hdf, hef⟩ := exists_distinct_six (α := α)
  obtain ⟨_, hSltStep, hSltAll, hSltAllNc, hDefSltAll, hSltIncomp⟩ :=
    theorem_ic_slt_chain_repaired (α := α)
  obtain ⟨Lmnf, hLmnf_mon, hLmnf_not_fin⟩ := ic_mon_not_fin hab hac had hbc hbd hcd
  obtain ⟨Lfcm, hLfcm_fin, hLfcm_comb, hLfcm_not_mon, hLfcm_not_suf⟩ :=
    ic_fin_comb_not_mon_not_suf hab hac hbc
  obtain ⟨Lfnc, hLfnc_fin, hLfnc_not_circ⟩ := ic_fin_not_circ hab
  obtain ⟨Lcn, hLcn_comb, hLcn_not_nil⟩ :=
    ic_comb_not_nil hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef
  obtain ⟨Lcc, hLcc_comb, hLcc_not_circ⟩ := ic_comb_not_circ hab hac hbc
  obtain ⟨Lsnc, hLsnc_suf, hLsnc_not_circ⟩ := ic_suf_not_circ hab hac had hbc hbd hcd
  obtain ⟨Lsnd, hLsnd_suf, hLsnd_not_def⟩ := ic_suf_not_def hab hac had hbc hbd hcd
  obtain ⟨Lpnn, hLpnn_ps, hLpnn_not_nc⟩ := ic_ps_not_nc hab hac had hbc hbd hcd
  obtain ⟨Lcmnp, hLcmnp_comm, hLcmnp_not_ps⟩ :=
    ic_comm_not_ps hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef
  obtain ⟨Lcrnc, hLcrnc_circ, hLcrnc_not_comm⟩ :=
    ic_circ_not_comm hab hac had hae hbc hbd hbe hcd hce hde
  have h34 := lemma_ic_34 hab hac had hbc hbd hcd
  have hOrdNotSlt := ic_ord_not_slt_witness hab
  have hMonNotFin : ¬ (IC (MON (α := α)) ⊆ IC FIN) := fun h ↦ hLmnf_not_fin (h hLmnf_mon)
  have hFinNotMon : ¬ (IC (FIN (α := α)) ⊆ IC MON) := fun h ↦ hLfcm_not_mon (h hLfcm_fin)
  have hFinNotSlt : ∀ k ≥ 1, ¬ (IC (FIN (α := α)) ⊆ IC (SLT k)) := fun k hk hsub ↦
    (incomparable_iff.mp (lemma_ic_incomp_sltk_fin_nil_def (α := α) k hk).1).2 hsub
  have hFinNotComb : ¬ (IC (FIN (α := α)) ⊆ IC COMB) := fun h ↦
    hFinNotSlt 1 (le_refl 1) (h.trans (ic_mono comb_subset_slt1))
  have hFinNotSuf : ¬ (IC (FIN (α := α)) ⊆ IC SUF) := fun h ↦ hLfcm_not_suf (h hLfcm_fin)
  have hFinNotCirc : ¬ (IC (FIN (α := α)) ⊆ IC CIRC) := fun h ↦ hLfnc_not_circ (h hLfnc_fin)
  have hCombNotNil : ¬ (IC (COMB (α := α)) ⊆ IC NIL) := fun h ↦ hLcn_not_nil (h hLcn_comb)
  have hCombNotSuf : ¬ (IC (COMB (α := α)) ⊆ IC SUF) := fun h ↦ hLfcm_not_suf (h hLfcm_comb)
  have hCombNotCirc : ¬ (IC (COMB (α := α)) ⊆ IC CIRC) := fun h ↦ hLcc_not_circ (h hLcc_comb)
  have hSltkNotDef : ∀ k ≥ 1, ¬ (IC (SLT (α := α) k) ⊆ IC DEF) := fun k hk hsub ↦
    h34.2 (hsub (langIC34_mem_ic_slt_k hab hac had hbc hbd hcd hk))
  have hOrdNotSltAll : ¬ (IC (ORD (α := α)) ⊆ IC SLTAll) := fun h ↦
    hOrdNotSlt.2 (h hOrdNotSlt.1)
  have hOrdNotSltk : ∀ k ≥ 2, ¬ (IC (ORD (α := α)) ⊆ IC (SLT k)) := fun k hk hsub ↦
    hOrdNotSltAll (hsub.trans (ic_mono (slt_subset_sltAll (by omega))))
  have hOrdNotSuf : ¬ (IC (ORD (α := α)) ⊆ IC SUF) := fun h ↦
    hFinNotSuf ((ic_mono (fin_subset_nil.trans (nil_subset_def.trans def_subset_ord))).trans h)
  have hNcNotSuf : ¬ (IC (NC (α := α)) ⊆ IC SUF) := fun h ↦
    hOrdNotSuf ((ic_mono ord_subset_nc).trans h)
  have hSltAllNotSuf : ¬ (IC (SLTAll (α := α)) ⊆ IC SUF) := fun h ↦
    hCombNotSuf ((ic_mono (comb_subset_slt1.trans (slt_subset_sltAll (le_refl 1)))).trans h)
  have hSufNotDef : ¬ (IC (SUF (α := α)) ⊆ IC DEF) := fun h ↦ hLsnd_not_def (h hLsnd_suf)
  have hSufNotCirc : ¬ (IC (SUF (α := α)) ⊆ IC CIRC) := fun h ↦ hLsnc_not_circ (h hLsnc_suf)
  have hSufNotSltk : ∀ k ≥ 1, ¬ (IC (SUF (α := α)) ⊆ IC (SLT k)) := fun k hk hsub ↦
    (incomparable_iff.mp (lemma_ic_incomp_sltk_suf (α := α) k hk)).2 hsub
  have hCommNotPs : ¬ (IC (COMM (α := α)) ⊆ IC PS) := fun h ↦ hLcmnp_not_ps (h hLcmnp_comm)
  have hCircNotComm : ¬ (IC (CIRC (α := α)) ⊆ IC COMM) := fun h ↦ hLcrnc_not_comm (h hLcrnc_circ)
  refine ⟨ic_reg_eq_ic_uf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hDefSltAll, lemma_ic_slt1_ord,
    hSltStep, hSltAll, hSltAllNc, ic_mono ord_subset_nc, ?_, ?_, ?_, ?_, ?_, hSltIncomp,
    hMonNotFin, ⟨hFinNotMon, hFinNotComb, hFinNotSuf, hFinNotCirc, hFinNotSlt⟩,
    ⟨hCombNotNil, hCombNotSuf, hCombNotCirc⟩, hSltkNotDef,
    ⟨hOrdNotSltAll, hOrdNotSltk⟩, ⟨hOrdNotSuf, hNcNotSuf, hSltAllNotSuf⟩,
    ⟨hSufNotDef, hSufNotCirc, hSufNotSltk⟩, hCommNotPs, hCircNotComm⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ic_mono fin_subset_nil, fun h ↦
      hMonNotFin ((ic_mono mon_subset_nil).trans h.symm.subset)⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ic_mon_subset_ic_comb, fun h ↦
      hLfcm_not_mon (h ▸ hLfcm_comb)⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ic_mono mon_subset_nil, fun h ↦
      hFinNotMon ((ic_mono fin_subset_nil).trans h.symm.subset)⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ic_mono mon_subset_suf, fun h ↦
      hSufNotDef (h.symm.subset.trans (ic_mono (mon_subset_nil.trans nil_subset_def)))⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ic_mono mon_subset_comm, fun h ↦
      hCommNotPs (h.symm.subset.trans (ic_mono (mon_subset_suf.trans suf_subset_ps)))⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ic_mono nil_subset_def, fun h ↦
      hCombNotNil ((ic_mono comb_subset_def).trans h.symm.subset)⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ic_mono comb_subset_def, fun h ↦
      hFinNotComb ((ic_mono (fin_subset_nil.trans nil_subset_def)).trans h.symm.subset)⟩
  · intro k hk
    exact ssubset_iff_subset_ne.mpr ⟨ic_mono (comb_subset_slt hk), fun h ↦
      hSltkNotDef k hk (h.symm.subset.trans (ic_mono comb_subset_def))⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ic_mono def_subset_ord, fun h ↦
      hSltkNotDef 1 (le_refl 1) ((ic_mono slt1_subset_ord).trans h.symm.subset)⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ic_mono nc_subset_ps, fun h ↦ hLpnn_not_nc (h ▸ hLpnn_ps)⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ic_mono suf_subset_ps, fun h ↦
      hFinNotSuf ((ic_mono (fin_subset_nil.trans (nil_subset_def.trans
        (def_subset_ord.trans (ord_subset_nc.trans nc_subset_ps))))).trans h.symm.subset)⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ic_mono ps_subset_reg, fun h ↦
      hCommNotPs ((ic_mono (comm_subset_circ.trans circ_subset_reg)).trans h.symm.subset)⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ic_mono comm_subset_circ, fun h ↦ hCircNotComm h.symm.subset⟩
  · exact ssubset_iff_subset_ne.mpr ⟨ic_mono circ_subset_reg, fun h ↦
      hFinNotCirc ((ic_mono (fin_subset_nil.trans (nil_subset_def.trans
        (def_subset_ord.trans (ord_subset_nc.trans
          (nc_subset_ps.trans ps_subset_reg)))))).trans h.symm.subset)⟩

/-! ## Joint Non-Vacuity Witness on `α = ℕ` -/

/-- Unconditional concrete non-vacuity witness on `α = ℕ`, instantiating all three main hierarchy
theorems (Figures 1, 2, 3) and all disproof and repair theorems on concrete distinct symbols. -/
theorem standing_hypotheses_nonvacuous :
    (FIN (α := ℕ) ⊂ NIL) ∧
    (EC (REG (α := ℕ)) = EC UF) ∧
    (IC (REG (α := ℕ)) = IC UF) ∧
    (∃ L : Language ℕ, L ∈ SLT 1 ∧ L ∉ SLT 2) ∧
    (∃ L : Language ℕ, L ∈ IC (SLT 1) ∧ L ∉ IC (SLT 2)) ∧
    (langIC32 (0 : ℕ) 1 2 3 ∈ IC COMB ∧
      langIC32 (0 : ℕ) 1 2 3 ∉ ICFull IsCombinationalOn) ∧
    (langIC35 (0 : ℕ) 1 ∈ IC (SLT 2) ∧
      langICOrdNotSLT (0 : ℕ) 1 ∈ IC ORD ∧ langICOrdNotSLT (0 : ℕ) 1 ∉ IC SLTAll) := by
  refine ⟨(theorem_subregular_hierarchy (α := ℕ)).1,
    (theorem_ec_hierarchy (α := ℕ)).1,
    (theorem_ic_hierarchy (α := ℕ)).1,
    ⟨langPowPair (0 : ℕ) 1, langPowPair_mem_slt (0 : ℕ) (le_refl 1),
      langPowPair_not_mem_slt_succ (0 : ℕ) (le_refl 1)⟩,
    ic_slt_not_subset_succ (a := (0 : ℕ)) (c := 1) (d := 2) (e := 3) (f := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) 1 (le_refl 1),
    ⟨lemma_ic_32_disproof (a := (0 : ℕ)) (b := 1) (c := 2) (d := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide),
      lemma_ic_32_full_alphabet_repair (a := (0 : ℕ)) (b := 1) (c := 2) (d := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨(lemma_ic_35_disproof (by decide : (0 : ℕ) ≠ 1)).1,
      (ic_ord_not_slt_witness (by decide : (0 : ℕ) ≠ 1)).1,
      (ic_ord_not_slt_witness (by decide : (0 : ℕ) ≠ 1)).2⟩⟩

end Papers.arxiv_2208_14725
