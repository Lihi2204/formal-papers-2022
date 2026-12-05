module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seamus P. Albion, "Universal characters
   twisted by roots of unity", arXiv:2212.07343, https://arxiv.org/abs/2212.07343, DOI:
   https://doi.org/10.5802/alco.320. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07343.CoreLemmas

import TauCeti.GroupTheory.Perm.Inversion

/-!
# Sign Lemmas and Worked Examples for `arXiv:2212.07343v3`

This module formalizes the Section 2 worked example and the ribbon-sign, runner-sorting-sign,
and $n$-invariance sign lemmas (Lemmas 4.5–4.8) from Seamus P. Albion, *Universal characters
twisted by roots of unity*, `arXiv:2212.07343v3` (Algebr. Comb. 6 (2023), no. 6, 1653–1676),
including the TikZ bead-configuration witness for Lemma 4.7 and the Case-1 counterexamples and
core-conditioned repairs for Lemma 4.8, all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2212_07343.card_inversions_runnerSortPerm_eq`:
  beta-set inversion-count characterization of `YoungDiagram.runnerSortPerm`.
- `Papers.arxiv_2212_07343.workedExample_sec2_betaSet`,
  `Papers.arxiv_2212_07343.workedExample_sec2_tCore`,
  `Papers.arxiv_2212_07343.workedExample_sec2_macdonaldQuot`,
  `Papers.arxiv_2212_07343.workedExample_sec2_sign_runnerSortPerm`:
  Section 2 worked example for $\lambda = (4, 4, 3, 2, 1)$, $t = 3$, $n = 6$.
- `Papers.arxiv_2212_07343.ribbonSign_eq_runnerSortPerm_mul`: Lemma 4.5.
- `Papers.arxiv_2212_07343.ribbonSign_mul_ribbonSign_transpose`: Lemma 4.6.
- `Papers.arxiv_2212_07343.sign_runnerSortPerm_mul_transpose_of_isOrthogonal_or_isSymplectic`,
  `Papers.arxiv_2212_07343.workedExample_lem_signs2_tikz`:
  Lemma 4.7 and its $t = 6, n = 2$ TikZ witness.
- `Papers.arxiv_2212_07343.sign_runnerSortPerm_succ_mul`,
  `Papers.arxiv_2212_07343.sign_epsOrthogonal_mul_runnerSortPerm_eq`,
  `Papers.arxiv_2212_07343.sign_epsSymplectic_mul_runnerSortPerm_eq`,
  `Papers.arxiv_2212_07343.sign_epsOddOrthogonal_mul_runnerSortPerm_eq`,
  `Papers.arxiv_2212_07343.counterexample_lem_sign_invariance_orthogonal`,
  `Papers.arxiv_2212_07343.counterexample_lem_sign_invariance_symplectic`,
  `Papers.arxiv_2212_07343.counterexample_lem_sign_invariance_oddOrthogonal`:
  Lemma 4.8 step formula, core-conditioned invariance repairs,
  and explicit Case-1 counterexamples showing necessity of the $t$-core symmetry hypotheses.

## Source correspondence

Source file: `main.tex` (`arXiv:2212.07343v3`)

- Section 2 worked example (`main.tex:337–407`).
- Lemma 4.5 `\label{Lem_signs0}` (`main.tex:920–941`).
- Lemma 4.6 `\label{Lem_signs1}` (`main.tex:944–967`).
- Lemma 4.7 `\label{Lem_signs2}` and TikZ example (`main.tex:970–1029`).
- Lemma 4.8 `\label{Lem_sign-invariance}` (`main.tex:1033–1079`).

See `Papers/arxiv_2212_07343/README.md` (`## Formalization Notes`, Note 1) for Lemma 4.8
(`main.tex:1033–1036`), whose statement omits the $t$-core symmetry hypotheses
(`(lam.macdonaldCore t).IsOrthogonalDiagram`, `(lam.macdonaldCore t).IsSymplecticDiagram`,
`(lam.macdonaldCore t).transpose = lam.macdonaldCore t`) invoked in the proof (`1051`, `1077`).
-/

public section

namespace Papers.arxiv_2212_07343

open scoped BigOperators Finset
open YoungDiagram

/-! ### 1. Beta-Set Inversion Count Characterization -/

private lemma betaNumber_lt_iff {μ : YoungDiagram} {N i j : ℕ} (hi : i < N) (hj : j < N) :
    μ.betaNumber N j < μ.betaNumber N i ↔ i < j := by
  constructor
  · intro hlt
    by_contra hge
    rcases eq_or_lt_of_le (Nat.not_lt.mp hge) with rfl | hji
    · exact lt_irrefl _ hlt
    · exact lt_asymm hlt (μ.betaNumber_lt_betaNumber hji hi)
  · intro hij
    exact μ.betaNumber_lt_betaNumber hij hj

private lemma betaNumber_injOn (μ : YoungDiagram) (N : ℕ) :
    Set.InjOn (μ.betaNumber N) (Finset.range N : Set ℕ) := by
  intro i hi j hj heq
  have hi' : i < N := Finset.mem_range.mp hi
  have hj' : j < N := Finset.mem_range.mp hj
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact absurd heq (ne_of_gt (μ.betaNumber_lt_betaNumber hij hj'))
  · rfl
  · exact absurd heq (ne_of_lt (μ.betaNumber_lt_betaNumber hji hi'))

/-- Inversion count of `μ.runnerSortPerm t N` equals the number of beta-set pairs `(b₁, b₂)`
with `b₂ < b₁` and `b₂ % t < b₁ % t` (corresponding to `b₁` lying weakly below and strictly to
the right of `b₂` in the abacus diagram). -/
theorem card_inversions_runnerSortPerm_eq (t : ℕ) (μ : YoungDiagram) (N : ℕ) :
    ((Finset.univ : Finset (Fin N)).inversions (μ.runnerSortPerm t N)).card =
      ((((Finset.range N).image (μ.betaNumber N)) ×ˢ
          ((Finset.range N).image (μ.betaNumber N))).filter
        fun p ↦ p.2 < p.1 ∧ p.2 % t < p.1 % t).card := by
  let w := μ.runnerSortPerm t N
  have hmono := strictMono_runnerKey_comp_runnerSortPerm t μ N
  refine Finset.card_bij
    (fun p _ ↦ (μ.betaNumber N (w p.2), μ.betaNumber N (w p.1)))
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun q hq ↦ ?_)
  · rw [Finset.mem_inversions] at hp
    rcases hp with ⟨_, _, h12, hw21⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_range]
    refine ⟨⟨⟨w p.2, (w p.2).isLt, rfl⟩, ⟨w p.1, (w p.1).isLt, rfl⟩⟩,
      μ.betaNumber_lt_betaNumber hw21 (w p.1).isLt, ?_⟩
    have hkey := hmono h12
    simp only [Function.comp_apply, Prod.Lex.toLex_lt_toLex] at hkey
    rcases hkey with hmod | ⟨_, hw12⟩
    · exact hmod
    · exact absurd hw21 (not_lt.mpr (le_of_lt hw12))
  · have hpair := Prod.mk.inj heq
    have h2 : (w p₁.2 : ℕ) = (w p₂.2 : ℕ) :=
      betaNumber_injOn μ N (Finset.mem_range.mpr (w p₁.2).isLt)
        (Finset.mem_range.mpr (w p₂.2).isLt) hpair.1
    have h1 : (w p₁.1 : ℕ) = (w p₂.1 : ℕ) :=
      betaNumber_injOn μ N (Finset.mem_range.mpr (w p₁.1).isLt)
        (Finset.mem_range.mpr (w p₂.1).isLt) hpair.2
    exact Prod.ext (w.injective (Fin.ext h1)) (w.injective (Fin.ext h2))
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_range] at hq
    obtain ⟨⟨⟨a₁, ha₁, hq1⟩, ⟨a₂, ha₂, hq2⟩⟩, hblt, hmlt⟩ := hq
    rw [← hq1, ← hq2] at hblt
    have hwa₁ : μ.runnerSortPerm t N (w.symm ⟨a₁, ha₁⟩) = ⟨a₁, ha₁⟩ := w.apply_symm_apply _
    have hwa₂ : μ.runnerSortPerm t N (w.symm ⟨a₂, ha₂⟩) = ⟨a₂, ha₂⟩ := w.apply_symm_apply _
    refine ⟨(w.symm ⟨a₂, ha₂⟩, w.symm ⟨a₁, ha₁⟩), ?_, ?_⟩
    · rw [Finset.mem_inversions]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_, ?_⟩
      · refine hmono.lt_iff_lt.mp ?_
        simp only [Function.comp_apply, Prod.Lex.toLex_lt_toLex, hwa₁, hwa₂]
        rw [← hq1, ← hq2] at hmlt
        exact Or.inl hmlt
      · rw [hwa₁, hwa₂]
        exact (betaNumber_lt_iff ha₁ ha₂).mp hblt
    · change (μ.betaNumber N (μ.runnerSortPerm t N (w.symm ⟨a₁, ha₁⟩)),
        μ.betaNumber N (μ.runnerSortPerm t N (w.symm ⟨a₂, ha₂⟩))) = q
      rw [hwa₁, hwa₂, hq1, hq2]

private lemma neg_one_pow_eq_of_even_add {a b : ℕ} (h : Even (a + b)) :
    (-1 : ℤˣ) ^ a = (-1 : ℤˣ) ^ b := by
  obtain ⟨k, hk⟩ := h
  have h1 : (-1 : ℤˣ) ^ (a + b) = 1 := by rw [hk, ← two_mul, pow_mul]; simp
  calc (-1 : ℤˣ) ^ a = (-1 : ℤˣ) ^ a * ((-1 : ℤˣ) ^ b * (-1 : ℤˣ) ^ b) := by
        rw [Int.units_mul_self, mul_one]
    _ = (-1 : ℤˣ) ^ (a + b) * (-1 : ℤˣ) ^ b := by rw [← mul_assoc, ← pow_add]
    _ = (-1 : ℤˣ) ^ b := by rw [h1, one_mul]

private lemma runnerCount_eq_card_filter_image (t : ℕ) (lam : YoungDiagram) (N r : ℕ) :
    lam.runnerCount t N r =
      (((Finset.range N).image (lam.betaNumber N)).filter fun b ↦ b % t = r).card := by
  rw [runnerCount_def]
  refine Finset.card_bij (fun i _ ↦ lam.betaNumber N i) (fun i hi ↦ ?_)
    (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun b hb ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hi ⊢
    exact ⟨⟨i, hi.1, rfl⟩, hi.2⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
    exact betaNumber_injOn lam N (Finset.mem_range.mpr hi₁.1) (Finset.mem_range.mpr hi₂.1) heq
  · simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hb
    obtain ⟨⟨i, hi, rfl⟩, hm⟩ := hb
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hm⟩, rfl⟩

private lemma mem_image_beta_iff_of_isCore {t : ℕ} (ht : 1 ≤ t) {c : YoungDiagram}
    (hc : c.IsCore t) {n : ℕ} (hN : c.colLen 0 ≤ n * t) (x : ℕ) :
    x ∈ (Finset.range (n * t)).image (c.betaNumber (n * t)) ↔
      x / t < c.runnerCount t (n * t) (x % t) := by
  have hr : x % t < t := Nat.mod_lt x ht
  have hquot : c.macdonaldQuot t (x % t) = ⊥ := macdonaldQuot_of_isCore hc (x % t)
  set m := c.runnerCount t (n * t) (x % t)
  constructor
  · intro hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_image.mp hx
    have hi_mem : i ∈ c.runnerIndexSet t (n * t) (x % t) :=
      mem_runnerIndexSet_iff.mpr ⟨Finset.mem_range.mp hi, by rw [hxi]⟩
    have hran := Finset.range_orderEmbOfFin (c.runnerIndexSet t (n * t) (x % t))
      (card_runnerIndexSet t c (n * t) (x % t))
    have hi_ran : i ∈ Set.range ⇑((c.runnerIndexSet t (n * t) (x % t)).orderEmbOfFin
        (card_runnerIndexSet t c (n * t) (x % t))) := by rw [hran]; exact hi_mem
    obtain ⟨⟨k, hk⟩, hki⟩ := hi_ran
    have hrun := runner_betaNumber_eq ht hN hr hk
    rw [hki] at hrun
    change c.betaNumber (n * t) i =
      t * (c.macdonaldQuot t (x % t)).betaNumber m k + x % t at hrun
    rw [hxi, hquot, betaNumber_def, rowLen_bot, Nat.zero_add] at hrun
    have hdm := Nat.div_add_mod x t
    have hdiv := Nat.eq_of_mul_eq_mul_left ht (by omega : t * (x / t) = t * (m - 1 - k))
    have hk' : k < m := hk; omega
  · intro hlt
    set q := x / t
    let k := m - 1 - q
    have hk : k < m :=
      (Nat.sub_le (m - 1) q).trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt hlt) zero_lt_one)
    let i := (c.runnerIndexSet t (n * t) (x % t)).orderEmbOfFin
      (card_runnerIndexSet t c (n * t) (x % t)) ⟨k, hk⟩
    have hi_mem : i ∈ c.runnerIndexSet t (n * t) (x % t) := Finset.orderEmbOfFin_mem _ _ _
    have hrun := runner_betaNumber_eq ht hN hr hk
    change c.betaNumber (n * t) i =
      t * (c.macdonaldQuot t (x % t)).betaNumber m k + x % t at hrun
    rw [hquot, betaNumber_def, betaNumber_def, rowLen_bot, Nat.zero_add,
      show m - 1 - k = q by omega] at hrun
    have hdm : t * q + x % t = x := Nat.div_add_mod x t
    exact Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr (mem_runnerIndexSet_iff.mp hi_mem).1, by
        rw [betaNumber_def]; omega⟩

private lemma image_betaNumber_macdonaldQuot {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram) {n : ℕ}
    (hN : μ.colLen 0 ≤ n * t) {r : ℕ} (hr : r < t) :
    (Finset.range (μ.runnerCount t (n * t) r)).image
        ((μ.macdonaldQuot t r).betaNumber (μ.runnerCount t (n * t) r)) =
      (((Finset.range (n * t)).image (μ.betaNumber (n * t))).filter
        fun b ↦ b % t = r).image (· / t) := by
  set m := μ.runnerCount t (n * t) r
  set e := (μ.runnerIndexSet t (n * t) r).orderEmbOfFin (card_runnerIndexSet t μ (n * t) r)
  ext a
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hrun := runner_betaNumber_eq ht hN hr hk
    have he : e ⟨k, hk⟩ ∈ μ.runnerIndexSet t (n * t) r := Finset.orderEmbOfFin_mem _ _ _
    obtain ⟨hi, hmod⟩ := mem_runnerIndexSet_iff.mp he
    refine ⟨μ.betaNumber (n * t) (e ⟨k, hk⟩), ⟨⟨e ⟨k, hk⟩, hi, rfl⟩, hmod⟩, ?_⟩
    change μ.betaNumber (n * t) (e ⟨k, hk⟩) =
      t * (μ.macdonaldQuot t r).betaNumber m k + r at hrun
    rw [hrun, add_comm, Nat.add_mul_div_left r _ ht, Nat.div_eq_of_lt hr, zero_add]
  · rintro ⟨b, ⟨⟨i, hi, rfl⟩, hmod⟩, rfl⟩
    have him : i ∈ μ.runnerIndexSet t (n * t) r := mem_runnerIndexSet_iff.mpr ⟨hi, hmod⟩
    have hran := Finset.range_orderEmbOfFin (μ.runnerIndexSet t (n * t) r)
      (card_runnerIndexSet t μ (n * t) r)
    have hmem : i ∈ Set.range ⇑e := by rw [hran]; exact him
    obtain ⟨⟨k, hk⟩, hki⟩ := hmem
    have hrun := runner_betaNumber_eq ht hN hr hk
    change μ.betaNumber (n * t) (e ⟨k, hk⟩) =
      t * (μ.macdonaldQuot t r).betaNumber m k + r at hrun
    rw [hki] at hrun
    refine ⟨k, hk, ?_⟩
    rw [hrun, add_comm, Nat.add_mul_div_left r _ ht, Nat.div_eq_of_lt hr, zero_add]

private lemma eq_of_rowLens_small {μ ν : YoungDiagram} {m : ℕ}
    (hμ : μ.colLen 0 ≤ m) (hν : ν.colLen 0 ≤ m) (h : ∀ k < m, μ.rowLen k = ν.rowLen k) :
    μ = ν := by
  ext ⟨i, j⟩
  change (i, j) ∈ μ ↔ (i, j) ∈ ν
  rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen]
  by_cases hi : i < m
  · rw [h i hi]
  · have h0 (σ : YoungDiagram) (hσ : σ.colLen 0 ≤ m) : σ.rowLen i = 0 := by
      by_contra hne
      exact hi ((lt_colLen_zero_of_mem (mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne))).trans_le
        hσ)
    rw [h0 μ hμ, h0 ν hν]

private lemma eq_of_image_betaNumber_eq {μ ν : YoungDiagram} {N : ℕ}
    (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N)
    (heq : (Finset.range N).image (μ.betaNumber N) = (Finset.range N).image (ν.betaNumber N)) :
    μ = ν := by
  have hcard (σ : YoungDiagram) {i : ℕ} (hi : i < N) :
      (((Finset.range N).image (σ.betaNumber N)).filter
        (fun b ↦ σ.betaNumber N i < b)).card = i := by
    have hlt : ((Finset.range N).image (σ.betaNumber N)).filter
        (fun b ↦ σ.betaNumber N i < b) = (Finset.range i).image (σ.betaNumber N) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨⟨j, hj, hjb⟩, hlt⟩ ↦ ⟨j, (betaNumber_lt_iff hj hi).mp (hjb ▸ hlt), hjb⟩,
        fun ⟨j, hj, hjb⟩ ↦ ⟨⟨j, hj.trans hi, hjb⟩, hjb ▸ σ.betaNumber_lt_betaNumber hj hi⟩⟩
    rw [hlt, Finset.card_image_of_injOn ((betaNumber_injOn σ N).mono fun j hj ↦
      Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans hi)), Finset.card_range]
  have hnlt (σ τ : YoungDiagram)
      (hst : (Finset.range N).image (σ.betaNumber N) = (Finset.range N).image (τ.betaNumber N))
      {i : ℕ} (hi : i < N) : ¬ σ.betaNumber N i < τ.betaNumber N i := by
    intro hlt
    have hsub :
        ((Finset.range N).image (σ.betaNumber N)).filter (fun b ↦ τ.betaNumber N i < b) ⊂
          ((Finset.range N).image (σ.betaNumber N)).filter (fun b ↦ σ.betaNumber N i < b) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun b hb ↦ ?_, fun hfeq ↦ ?_⟩
      · simp only [Finset.mem_filter] at hb ⊢; exact ⟨hb.1, hlt.trans hb.2⟩
      · have hmem : τ.betaNumber N i ∈
            ((Finset.range N).image (σ.betaNumber N)).filter (fun b ↦ σ.betaNumber N i < b) := by
          rw [Finset.mem_filter, hst]
          exact ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi), hlt⟩
        rw [← hfeq, Finset.mem_filter] at hmem; exact lt_irrefl _ hmem.2
    have hcl := Finset.card_lt_card hsub
    rw [hcard σ hi] at hcl
    rw [hst, hcard τ hi] at hcl
    exact lt_irrefl _ hcl
  refine eq_of_rowLens_small hμ hν fun i hi ↦ ?_
  have h1 := hnlt μ ν heq hi
  have h2 := hnlt ν μ heq.symm hi
  have hb : μ.betaNumber N i = ν.betaNumber N i := by omega
  rw [betaNumber_def, betaNumber_def] at hb
  omega

private lemma hookLength_of_mem {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    μ.hookLength c = μ.rowLen c.1 + μ.colLen c.2 - c.1 - c.2 - 1 := by
  have h1 : c.2 < μ.rowLen c.1 := mem_iff_lt_rowLen.mp hc
  have h2 : c.1 < μ.colLen c.2 := mem_iff_lt_colLen.mp hc
  rw [hookLength_def, armLength_def, legLength_def]
  omega

/-! ### 2. Section 2 Worked Example (`main.tex:337–407`) -/

private def sec2F : Fin 5 → ℕ := ![4, 4, 3, 2, 1]
private lemma sec2F_anti : Antitone sec2F := Fin.antitone_iff_succ_le.mpr (by decide)
private def sec2Example : YoungDiagram := YoungDiagram.ofRowLensFin sec2F sec2F_anti

private def sec2CoreF : Fin 2 → ℕ := ![1, 1]
private lemma sec2CoreF_anti : Antitone sec2CoreF := Fin.antitone_iff_succ_le.mpr (by decide)
private def sec2Core : YoungDiagram := YoungDiagram.ofRowLensFin sec2CoreF sec2CoreF_anti

private def sec2OneF : Fin 1 → ℕ := ![1]
private lemma sec2OneF_anti : Antitone sec2OneF := Fin.antitone_iff_succ_le.mpr (by decide)
private def sec2One : YoungDiagram := YoungDiagram.ofRowLensFin sec2OneF sec2OneF_anti

private lemma rowLen_ofRowLensFin_nat {k : ℕ} (f : Fin k → ℕ) (hf : Antitone f) {i : ℕ}
    (hi : i < k) : (ofRowLensFin f hf).rowLen i = f ⟨i, hi⟩ :=
  rowLen_ofRowLensFin f hf ⟨i, hi⟩

private lemma sec2Example_beta_val (i : ℕ) :
    sec2Example.betaNumber 6 i =
      (if i = 0 then 4 else if i = 1 then 4 else if i = 2 then 3 else
        if i = 3 then 2 else if i = 4 then 1 else 0) + (6 - 1 - i) := by
  rw [betaNumber_def, sec2Example]
  rcases i with _ | _ | _ | _ | _ | i
  · rw [rowLen_ofRowLensFin_nat _ _ (by omega)]; rfl
  · rw [rowLen_ofRowLensFin_nat _ _ (by omega)]; rfl
  · rw [rowLen_ofRowLensFin_nat _ _ (by omega)]; rfl
  · rw [rowLen_ofRowLensFin_nat _ _ (by omega)]; rfl
  · rw [rowLen_ofRowLensFin_nat _ _ (by omega)]; rfl
  · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]; rfl

private lemma sec2Core_beta (N i : ℕ) :
    sec2Core.betaNumber N i = (if i = 0 then 1 else if i = 1 then 1 else 0) + (N - 1 - i) := by
  rw [betaNumber_def, sec2Core]
  rcases i with _ | _ | i
  · rw [rowLen_ofRowLensFin_nat _ _ (by omega)]; rfl
  · rw [rowLen_ofRowLensFin_nat _ _ (by omega)]; rfl
  · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]; rfl

private lemma sec2One_beta (N i : ℕ) :
    sec2One.betaNumber N i = (if i = 0 then 1 else 0) + (N - 1 - i) := by
  rw [betaNumber_def, sec2One]
  rcases i with _ | i
  · rw [rowLen_ofRowLensFin_nat _ _ (by omega)]; rfl
  · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]; rfl

private lemma sec2Example_betaSet :
    (Finset.range 6).image (sec2Example.betaNumber 6) = {9, 8, 6, 4, 2, 0} := by
  rw [show sec2Example.betaNumber 6 = fun i ↦
      (if i = 0 then 4 else if i = 1 then 4 else if i = 2 then 3 else
        if i = 3 then 2 else if i = 4 then 1 else 0) + (6 - 1 - i)
    from funext sec2Example_beta_val]
  decide

/-- Section 2 worked example (`main.tex:337–338`): for $\lambda = (4, 4, 3, 2, 1)$,
$\beta(\lambda; 6) = \{9, 8, 6, 4, 2, 0\}$. -/
theorem workedExample_sec2_betaSet :
    let lam := YoungDiagram.ofRowLensFin ![4, 4, 3, 2, 1]
      (Fin.antitone_iff_succ_le.mpr (by decide))
    (Finset.range 6).image (lam.betaNumber 6) = {9, 8, 6, 4, 2, 0} :=
  sec2Example_betaSet

private lemma sec2Example_runnerCount :
    sec2Example.runnerCount 3 6 0 = 3 ∧
      sec2Example.runnerCount 3 6 1 = 1 ∧
      sec2Example.runnerCount 3 6 2 = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [runnerCount_eq_card_filter_image, sec2Example_betaSet]; decide

/-- Section 2 worked example (`main.tex:374–375`): for $\lambda = (4, 4, 3, 2, 1)$,
$\mathrm{core}_3(\lambda) = (1, 1)$. -/
theorem workedExample_sec2_tCore :
    let lam := YoungDiagram.ofRowLensFin ![4, 4, 3, 2, 1]
      (Fin.antitone_iff_succ_le.mpr (by decide))
    lam.macdonaldCore 3 =
      YoungDiagram.ofRowLensFin ![1, 1] (Fin.antitone_iff_succ_le.mpr (by decide)) := by
  change sec2Example.macdonaldCore 3 = sec2Core
  have hc₀_core : sec2Core.IsCore 3 := by
    rw [isCore_iff]; rintro ⟨i, j⟩ hij
    have hhook := hookLength_of_mem hij
    rw [sec2Core, mem_ofRowLensFin_iff] at hij; obtain ⟨hi, hj⟩ := hij
    dsimp only [sec2Core] at hhook ⊢
    rw [hhook, rowLen_ofRowLensFin_nat _ _ hi, colLen_ofRowLensFin]
    interval_cases i
    · have h0 : (⟨0, hi⟩ : Fin 2) = 0 := rfl
      rw [h0] at hj ⊢; have : j = 0 := Nat.lt_one_iff.mp hj; subst this; decide
    · have h1 : (⟨1, hi⟩ : Fin 2) = 1 := rfl
      rw [h1] at hj ⊢; have : j = 0 := Nat.lt_one_iff.mp hj; subst this; decide
  have hcol_lam : sec2Example.colLen 0 ≤ 2 * 3 := (colLen_ofRowLensFin_le _ _ 0).trans (by omega)
  have hcol_c₀ : sec2Core.colLen 0 ≤ 2 * 3 := (colLen_ofRowLensFin_le _ _ 0).trans (by omega)
  have hcol_tcore : (sec2Example.macdonaldCore 3).colLen 0 ≤ 2 * 3 :=
    colLen_macdonaldCore_le_of_colLen_le (by omega) hcol_lam
  have hc₀_img : (Finset.range 6).image (sec2Core.betaNumber 6) = {6, 5, 3, 2, 1, 0} := by
    rw [show sec2Core.betaNumber 6 = _ from funext (sec2Core_beta 6)]; decide
  have hc₀_rc0 : sec2Core.runnerCount 3 6 0 = 3 := by
    rw [runnerCount_eq_card_filter_image, hc₀_img]; decide
  have hc₀_rc1 : sec2Core.runnerCount 3 6 1 = 1 := by
    rw [runnerCount_eq_card_filter_image, hc₀_img]; decide
  have hc₀_rc2 : sec2Core.runnerCount 3 6 2 = 2 := by
    rw [runnerCount_eq_card_filter_image, hc₀_img]; decide
  obtain ⟨hl0, hl1, hl2⟩ := sec2Example_runnerCount
  refine eq_of_image_betaNumber_eq hcol_tcore hcol_c₀ ?_
  ext x
  rw [mem_image_beta_iff_of_isCore (by omega : 1 ≤ 3)
      (isCore_macdonaldCore (by omega) _) hcol_tcore,
    mem_image_beta_iff_of_isCore (by omega : 1 ≤ 3) hc₀_core hcol_c₀,
    runnerCount_macdonaldCore (by omega : 1 ≤ 3) hcol_lam (Nat.mod_lt x (by omega))]
  have hmod : x % 3 < 3 := Nat.mod_lt x (by omega)
  change x / 3 < sec2Example.runnerCount 3 6 (x % 3) ↔
    x / 3 < sec2Core.runnerCount 3 6 (x % 3)
  interval_cases x % 3 <;> simp [hl0, hl1, hl2, hc₀_rc0, hc₀_rc1, hc₀_rc2]

private lemma sec2_quot_eq {r m : ℕ} (hr : r < 3) (hm : sec2Example.runnerCount 3 6 r = m)
    {Q : YoungDiagram} (hQcol : Q.colLen 0 ≤ m)
    (hQimg : (Finset.range m).image (Q.betaNumber m) =
      (({9, 8, 6, 4, 2, 0} : Finset ℕ).filter fun b ↦ b % 3 = r).image (· / 3)) :
    sec2Example.macdonaldQuot 3 r = Q := by
  have hcol : sec2Example.colLen 0 ≤ 2 * 3 := (colLen_ofRowLensFin_le _ _ 0).trans (by omega)
  have hqcol : (sec2Example.macdonaldQuot 3 r).colLen 0 ≤ m := by
    have := colLen_macdonaldQuot_le_runnerCount (by omega : 1 ≤ 3) hcol hr
    rwa [show 2 * 3 = 6 by rfl, hm] at this
  have him := image_betaNumber_macdonaldQuot (by omega : 1 ≤ 3) sec2Example hcol hr
  rw [show 2 * 3 = 6 by rfl, hm, sec2Example_betaSet] at him
  exact eq_of_image_betaNumber_eq hqcol hQcol (him.trans hQimg.symm)

/-- Section 2 worked example (`main.tex:375–376`): for $\lambda = (4, 4, 3, 2, 1)$, the
$3$-quotient is $((1, 1), (1), (1))$. -/
theorem workedExample_sec2_macdonaldQuot :
    let lam := YoungDiagram.ofRowLensFin ![4, 4, 3, 2, 1]
      (Fin.antitone_iff_succ_le.mpr (by decide))
    lam.macdonaldQuot 3 0 =
        YoungDiagram.ofRowLensFin ![1, 1] (Fin.antitone_iff_succ_le.mpr (by decide)) ∧
      lam.macdonaldQuot 3 1 =
        YoungDiagram.ofRowLensFin ![1] (Fin.antitone_iff_succ_le.mpr (by decide)) ∧
      lam.macdonaldQuot 3 2 =
        YoungDiagram.ofRowLensFin ![1] (Fin.antitone_iff_succ_le.mpr (by decide)) := by
  change sec2Example.macdonaldQuot 3 0 = sec2Core ∧
    sec2Example.macdonaldQuot 3 1 = sec2One ∧ sec2Example.macdonaldQuot 3 2 = sec2One
  obtain ⟨hc0, hc1, hc2⟩ := sec2Example_runnerCount
  refine ⟨sec2_quot_eq (by omega) hc0 ((colLen_ofRowLensFin_le _ _ 0).trans (by omega)) ?_,
      sec2_quot_eq (by omega) hc1 (colLen_ofRowLensFin_le _ _ 0) ?_,
      sec2_quot_eq (by omega) hc2 ((colLen_ofRowLensFin_le _ _ 0).trans (by omega)) ?_⟩
  · rw [show sec2Core.betaNumber 3 = _ from funext (sec2Core_beta 3)]; decide
  · rw [show sec2One.betaNumber 1 = _ from funext (sec2One_beta 1)]; decide
  · rw [show sec2One.betaNumber 2 = _ from funext (sec2One_beta 2)]; decide

/-- Section 2 worked example (`main.tex:405–407`): for $\lambda = (4, 4, 3, 2, 1)$, $t = 3$,
$n = 6$, the permutation $w_3(\lambda; 6)$ has $5$ inversions and hence sign $-1$. -/
theorem workedExample_sec2_sign_runnerSortPerm :
    let lam := YoungDiagram.ofRowLensFin ![4, 4, 3, 2, 1]
      (Fin.antitone_iff_succ_le.mpr (by decide))
    ((Finset.univ : Finset (Fin 6)).inversions (lam.runnerSortPerm 3 6)).card = 5 ∧
      Equiv.Perm.sign (lam.runnerSortPerm 3 6) = -1 := by
  change ((Finset.univ : Finset (Fin 6)).inversions (sec2Example.runnerSortPerm 3 6)).card = 5 ∧
    Equiv.Perm.sign (sec2Example.runnerSortPerm 3 6) = -1
  have hinv :
      ((Finset.univ : Finset (Fin 6)).inversions (sec2Example.runnerSortPerm 3 6)).card = 5 := by
    rw [card_inversions_runnerSortPerm_eq, sec2Example_betaSet]
    decide
  refine ⟨hinv, ?_⟩
  rw [TauCeti.sign_eq_neg_one_pow_card_inversion, hinv]
  decide

/-! ### 3. Lemmas 4.5 and 4.6: Ribbon Sign Identities -/

/-- **Lemma 4.5**: for `1 ≤ t`, `lam / mu` $t$-ribbon tileable, and
`lam.colLen 0 ≤ N`, `lam.ribbonSign t mu = sign (w_t(lam; N)) * sign (w_t(mu; N))`. -/
theorem ribbonSign_eq_runnerSortPerm_mul {t : ℕ} (ht : 1 ≤ t) {lam mu : YoungDiagram}
    (h : lam.IsRibbonTileable t mu) {N : ℕ} (hN : lam.colLen 0 ≤ N) :
    lam.ribbonSign t mu =
      Equiv.Perm.sign (lam.runnerSortPerm t N) * Equiv.Perm.sign (mu.runnerSortPerm t N) :=
  YoungDiagram.ribbonSign_eq_sign_mul_sign ht h hN

/-- **Lemma 4.6**: for `1 ≤ t` and `lam / mu` $t$-ribbon tileable,
`lam.ribbonSign t mu * lam.transpose.ribbonSign t mu.transpose = (-1) ^ ((t - 1) * ∑ r < t,
(|lam^(r)| - |mu^(r)|))`. -/
theorem ribbonSign_mul_ribbonSign_transpose {t : ℕ} (ht : 1 ≤ t) {lam mu : YoungDiagram}
    (h : lam.IsRibbonTileable t mu) :
    lam.ribbonSign t mu * lam.transpose.ribbonSign t mu.transpose =
      (-1 : ℤˣ) ^ ((t - 1) * ∑ r ∈ Finset.range t,
        ((lam.macdonaldQuot t r).card - (mu.macdonaldQuot t r).card)) := by
  rw [YoungDiagram.ribbonSign_mul_transpose ht h]
  obtain ⟨hcore, hquot⟩ := (isRibbonTileable_iff ht).mp h
  have hcard_lam := card_eq_card_macdonaldCore_add_mul_sum_macdonaldQuot ht lam
  have hcard_mu := card_eq_card_macdonaldCore_add_mul_sum_macdonaldQuot ht mu
  have hle : ∀ r ∈ Finset.range t, (mu.macdonaldQuot t r).card ≤ (lam.macdonaldQuot t r).card :=
    fun r hr ↦ Finset.card_le_card (hquot r (Finset.mem_range.mp hr))
  have hsum_sub :
      (∑ r ∈ Finset.range t, (lam.macdonaldQuot t r).card) -
          (∑ r ∈ Finset.range t, (mu.macdonaldQuot t r).card) =
        ∑ r ∈ Finset.range t, ((lam.macdonaldQuot t r).card - (mu.macdonaldQuot t r).card) := by
    have hadd :
        (∑ r ∈ Finset.range t, ((lam.macdonaldQuot t r).card - (mu.macdonaldQuot t r).card)) +
            ∑ r ∈ Finset.range t, (mu.macdonaldQuot t r).card =
          ∑ r ∈ Finset.range t, (lam.macdonaldQuot t r).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r hr ↦ Nat.sub_add_cancel (hle r hr)
    omega
  have hdiv : (lam.card - mu.card) / t =
      ∑ r ∈ Finset.range t, ((lam.macdonaldQuot t r).card - (mu.macdonaldQuot t r).card) := by
    rw [hcard_lam, hcard_mu, hcore, Nat.add_sub_add_left, ← Nat.mul_sub,
      Nat.mul_div_right _ ht, hsum_sub]
  rw [hdiv]

/-! ### 4. Lemma 4.7: Conjugate Sign Relation for Orthogonal and Symplectic $t$-Cores -/

private lemma card_filter_le_add_ge (n k : ℕ) :
    ((Finset.range n ×ˢ Finset.range k).filter fun p ↦ p.1 ≤ p.2).card +
        ((Finset.range n ×ˢ Finset.range k).filter fun p ↦ p.2 ≤ p.1).card =
      n * k + min n k := by
  let P := Finset.range n ×ˢ Finset.range k
  let A := P.filter fun p ↦ p.1 ≤ p.2
  let B := P.filter fun p ↦ p.2 ≤ p.1
  have hunion : A ∪ B = P := by
    ext p; simp only [A, B, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hp ↦ (le_total p.1 p.2).imp (⟨hp, ·⟩) (⟨hp, ·⟩)⟩
  have hinter : A ∩ B = (Finset.range (min n k)).image fun i ↦ (i, i) := by
    ext ⟨u, v⟩
    simp only [A, B, P, Finset.mem_inter, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hu, hv⟩, huv⟩, ⟨_, hvu⟩⟩
      exact ⟨u, lt_min hu (by omega), rfl, le_antisymm huv hvu⟩
    · rintro ⟨i, hi, rfl, rfl⟩
      exact ⟨⟨⟨lt_of_lt_of_le hi (min_le_left _ _), lt_of_lt_of_le hi (min_le_right _ _)⟩,
        le_rfl⟩, ⟨⟨lt_of_lt_of_le hi (min_le_left _ _), lt_of_lt_of_le hi (min_le_right _ _)⟩,
        le_rfl⟩⟩
  have hcard := Finset.card_union_add_card_inter A B
  rw [hunion, hinter, Finset.card_product, Finset.card_range, Finset.card_range,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_range] at hcard
  exact hcard.symm

private lemma nat_div_add {a b t : ℕ} (ht : 1 ≤ t) (ha : a < t) : (b * t + a) / t = b := by
  rw [add_comm, mul_comm, Nat.add_mul_div_left a b ht, Nat.div_eq_of_lt ha, zero_add]

private lemma nat_mod_add {a b t : ℕ} (ha : a < t) : (b * t + a) % t = a := by
  rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

private theorem sign_runnerSortPerm_mul_transpose_of_isOrthogonal {t : ℕ} (ht : 1 ≤ t)
    {c : YoungDiagram} (hc : c.IsCore t) (horth : c.IsOrthogonalDiagram) {n : ℕ}
    (hcol : c.colLen 0 ≤ n * t) (hrow : c.rowLen 0 ≤ n * t) :
    Equiv.Perm.sign (c.runnerSortPerm t (n * t)) *
        Equiv.Perm.sign (c.transpose.runnerSortPerm t (n * t)) =
      (-1 : ℤˣ) ^ c.durfee := by
  by_cases hbot : c = ⊥
  · subst hbot
    have htb : (⊥ : YoungDiagram).transpose = ⊥ := by ext x; simp
    rw [htb, durfee_bot, pow_zero]
    exact Int.units_mul_self _
  have ht2 : 2 ≤ t := by
    by_contra hlt; have ht1 : t = 1 := by omega
    subst ht1; exact hbot (isCore_one_iff.mp hc)
  have hn1 : 1 ≤ n := by
    by_contra hlt; have hn0 : n = 0 := by omega
    subst hn0; have h0 : c.colLen 0 = 0 := by simpa using hcol
    exact hbot (by
      ext ⟨i, j⟩
      change (i, j) ∈ c ↔ (i, j) ∈ (⊥ : YoungDiagram)
      simp only [YoungDiagram.notMem_bot, iff_false]
      intro hij; have := lt_colLen_zero_of_mem hij; omega)
  let c' := c.transpose
  have hc' : c'.IsCore t := isCore_transpose_iff.mpr hc
  have hcol' : c'.colLen 0 ≤ n * t := by simpa [c', colLen_transpose] using hrow
  let m := c.runnerCount t (n * t)
  let m' := c'.runnerCount t (n * t)
  have horth_rc := (isOrthogonalDiagram_tCore_iff_runnerCount ht c hcol).mp
    (by rwa [macdonaldCore_of_isCore hc])
  have hm0 : m 0 = n := horth_rc.1
  have hm_pair : ∀ r, 1 ≤ r → r < t → m r + m (t - r) = 2 * n := horth_rc.2
  have htr : ∀ r < t, m r + m' (t - 1 - r) = 2 * n := fun r hr ↦ by
    simpa [m, m', c', two_mul] using runnerCount_add_runnerCount_transpose ht c hcol hrow hr
  have hm'_top : m' (t - 1) = n := by
    have h0 := htr 0 ht; rw [Nat.sub_zero] at h0; omega
  have hm'_shift : ∀ s, 1 ≤ s → s < t → m' (s - 1) = m s := fun s hs1 hst ↦ by
    have hp := hm_pair (t - s) (by omega) (by omega)
    have h2 := htr (t - s) (by omega)
    rw [show t - (t - s) = s by omega] at hp
    rw [show t - 1 - (t - s) = s - 1 by omega] at h2
    omega
  let B := (Finset.range (n * t)).image (c.betaNumber (n * t))
  let B' := (Finset.range (n * t)).image (c'.betaNumber (n * t))
  have hB (x : ℕ) : x ∈ B ↔ x / t < m (x % t) := mem_image_beta_iff_of_isCore ht hc hcol x
  have hB' (x : ℕ) : x ∈ B' ↔ x / t < m' (x % t) := mem_image_beta_iff_of_isCore ht hc' hcol' x
  let I := (B ×ˢ B).filter fun p ↦ p.2 < p.1 ∧ p.2 % t < p.1 % t
  let I' := (B' ×ˢ B').filter fun p ↦ p.2 < p.1 ∧ p.2 % t < p.1 % t
  have hsign : Equiv.Perm.sign (c.runnerSortPerm t (n * t)) *
      Equiv.Perm.sign (c'.runnerSortPerm t (n * t)) = (-1 : ℤˣ) ^ (I.card + I'.card) := by
    rw [TauCeti.sign_eq_neg_one_pow_card_inversion, TauCeti.sign_eq_neg_one_pow_card_inversion,
      card_inversions_runnerSortPerm_eq, card_inversions_runnerSortPerm_eq, pow_add]
  rw [hsign]
  let I_pos := I.filter fun p ↦ p.2 % t ≠ 0
  let I_zero := I.filter fun p ↦ p.2 % t = 0
  let I'_lt := I'.filter fun p ↦ p.1 % t ≠ t - 1
  let I'_top := I'.filter fun p ↦ p.1 % t = t - 1
  have hI_split : I_pos.card + I_zero.card = I.card := by
    simpa [I_pos, I_zero] using Finset.card_filter_add_card_filter_not (s := I)
      (fun p ↦ p.2 % t ≠ 0)
  have hI'_split : I'_lt.card + I'_top.card = I'.card := by
    simpa [I'_lt, I'_top] using Finset.card_filter_add_card_filter_not (s := I')
      (fun p ↦ p.1 % t ≠ t - 1)
  have hpos_eq : I_pos.card = I'_lt.card := by
    refine Finset.card_bij (fun p _ ↦ (p.1 - 1, p.2 - 1)) (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun q hq ↦ ?_)
    · simp only [I_pos, I, I'_lt, I', Finset.mem_filter, Finset.mem_product, hB, hB'] at hp ⊢
      rcases hp with ⟨⟨⟨hx, hy⟩, hlt, hmlt⟩, hy0⟩
      have hxm : p.1 % t < t := Nat.mod_lt p.1 ht
      have hym : p.2 % t < t := Nat.mod_lt p.2 ht
      have hx1 : 1 ≤ p.1 % t := by omega
      have hy1 : 1 ≤ p.2 % t := Nat.pos_of_ne_zero hy0
      have hxdm : (p.1 / t) * t + p.1 % t = p.1 := by rw [mul_comm]; exact Nat.div_add_mod p.1 t
      have hydm : (p.2 / t) * t + p.2 % t = p.2 := by rw [mul_comm]; exact Nat.div_add_mod p.2 t
      have hxdm' : p.1 - 1 = (p.1 / t) * t + (p.1 % t - 1) := by omega
      have hydm' : p.2 - 1 = (p.2 / t) * t + (p.2 % t - 1) := by omega
      have hxd : (p.1 - 1) / t = p.1 / t := by rw [hxdm', nat_div_add ht (by omega)]
      have hxm' : (p.1 - 1) % t = p.1 % t - 1 := by rw [hxdm', nat_mod_add (by omega)]
      have hyd : (p.2 - 1) / t = p.2 / t := by rw [hydm', nat_div_add ht (by omega)]
      have hym' : (p.2 - 1) % t = p.2 % t - 1 := by rw [hydm', nat_mod_add (by omega)]
      rw [hxd, hxm', hyd, hym', hm'_shift (p.1 % t) hx1 hxm, hm'_shift (p.2 % t) hy1 hym]
      exact ⟨⟨⟨hx, hy⟩, by omega, by omega⟩, by omega⟩
    · simp only [I_pos, I, Finset.mem_filter] at hp₁ hp₂
      have h1 := Prod.mk.inj heq
      have hy1 : 1 ≤ p₁.2 := by have := Nat.mod_le p₁.2 t; omega
      have hy2 : 1 ≤ p₂.2 := by have := Nat.mod_le p₂.2 t; omega
      exact Prod.ext (by omega) (by omega)
    · simp only [I'_lt, I', Finset.mem_filter, Finset.mem_product, hB'] at hq
      rcases hq with ⟨⟨⟨hx, hy⟩, hlt, hmlt⟩, hxt⟩
      have hxm : q.1 % t < t := Nat.mod_lt q.1 ht
      have hym : q.2 % t < t := Nat.mod_lt q.2 ht
      have hxdm : (q.1 / t) * t + q.1 % t = q.1 := by rw [mul_comm]; exact Nat.div_add_mod q.1 t
      have hydm : (q.2 / t) * t + q.2 % t = q.2 := by rw [mul_comm]; exact Nat.div_add_mod q.2 t
      have hxdm' : q.1 + 1 = (q.1 / t) * t + (q.1 % t + 1) := by omega
      have hydm' : q.2 + 1 = (q.2 / t) * t + (q.2 % t + 1) := by omega
      have hxd : (q.1 + 1) / t = q.1 / t := by rw [hxdm', nat_div_add ht (by omega)]
      have hxm' : (q.1 + 1) % t = q.1 % t + 1 := by rw [hxdm', nat_mod_add (by omega)]
      have hyd : (q.2 + 1) / t = q.2 / t := by rw [hydm', nat_div_add ht (by omega)]
      have hym' : (q.2 + 1) % t = q.2 % t + 1 := by rw [hydm', nat_mod_add (by omega)]
      refine ⟨(q.1 + 1, q.2 + 1), ?_, by simp⟩
      simp only [I_pos, I, Finset.mem_filter, Finset.mem_product, hB]
      rw [hxd, hxm', hyd, hym']
      have hs1 := hm'_shift (q.1 % t + 1) (by omega) (by omega)
      have hs2 := hm'_shift (q.2 % t + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hs1 hs2
      rw [← hs1, ← hs2]
      exact ⟨⟨⟨hx, hy⟩, by omega, by omega⟩, by omega⟩
  have hzero_eq : I_zero.card =
      ∑ s ∈ Finset.Ico 1 t, ((Finset.range n ×ˢ Finset.range (m s)).filter
        fun p ↦ p.1 ≤ p.2).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij
      (fun p _ ↦ (⟨p.1 % t, (p.2 / t, p.1 / t)⟩ : Σ _ : ℕ, ℕ × ℕ))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun q hq ↦ ?_)
    · simp only [I_zero, I, Finset.mem_filter, Finset.mem_product, hB] at hp
      rcases hp with ⟨⟨⟨hx, hy⟩, hlt, hmlt⟩, hy0⟩
      rw [hy0, hm0] at hy
      simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range]
      have hxm : p.1 % t < t := Nat.mod_lt p.1 ht
      have hxdm := Nat.div_add_mod p.1 t
      have hydm := Nat.div_add_mod p.2 t
      rw [hy0, add_zero] at hydm
      refine ⟨⟨by omega, hxm⟩, ⟨hy, hx⟩, ?_⟩
      by_contra hgt
      have hm : t * (p.1 / t + 1) ≤ t * (p.2 / t) := Nat.mul_le_mul_left t (by omega)
      rw [Nat.mul_add, mul_one] at hm
      omega
    · simp only [I_zero, I, Finset.mem_filter] at hp₁ hp₂
      have hs : p₁.1 % t = p₂.1 % t := congrArg Sigma.fst heq
      have hq' := Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)
      have hm1 : t * (p₁.1 / t) = t * (p₂.1 / t) := congrArg (t * ·) hq'.2
      have hm2 : t * (p₁.2 / t) = t * (p₂.2 / t) := congrArg (t * ·) hq'.1
      have h1 := Nat.div_add_mod p₁.1 t; have h2 := Nat.div_add_mod p₂.1 t
      have h3 := Nat.div_add_mod p₁.2 t; have h4 := Nat.div_add_mod p₂.2 t
      exact Prod.ext (by omega) (by omega)
    · rcases q with ⟨s, u, v⟩
      simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at hq
      rcases hq with ⟨⟨hs1, hst⟩, ⟨hu, hv⟩, huv⟩
      refine ⟨(v * t + s, u * t), ?_, ?_⟩
      · simp only [I_zero, I, Finset.mem_filter, Finset.mem_product, hB]
        rw [nat_div_add ht hst, nat_mod_add hst, Nat.mul_div_cancel u ht, Nat.mul_mod_left, hm0]
        exact ⟨⟨⟨hv, hu⟩, by nlinarith, by omega⟩, rfl⟩
      · exact Sigma.ext (nat_mod_add hst) (heq_of_eq (Prod.ext (Nat.mul_div_cancel u ht)
          (nat_div_add ht hst)))
  have htop_eq : I'_top.card =
      ∑ s ∈ Finset.Ico 1 t, ((Finset.range n ×ˢ Finset.range (m s)).filter
        fun p ↦ p.2 ≤ p.1).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij
      (fun p _ ↦ (⟨p.2 % t + 1, (p.1 / t, p.2 / t)⟩ : Σ _ : ℕ, ℕ × ℕ))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun q hq ↦ ?_)
    · simp only [I'_top, I', Finset.mem_filter, Finset.mem_product, hB'] at hp
      rcases hp with ⟨⟨⟨hx, hy⟩, hlt, hmlt⟩, hxt⟩
      rw [hxt, hm'_top] at hx
      simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range]
      have hxdm := Nat.div_add_mod p.1 t
      have hydm := Nat.div_add_mod p.2 t
      have hs : m' (p.2 % t) = m (p.2 % t + 1) := by
        simpa using hm'_shift (p.2 % t + 1) (by omega) (by omega)
      rw [hs] at hy
      refine ⟨⟨by omega, by omega⟩, ⟨hx, hy⟩, ?_⟩
      by_contra hgt
      have hm : t * (p.1 / t + 1) ≤ t * (p.2 / t) := Nat.mul_le_mul_left t (by omega)
      rw [Nat.mul_add, mul_one] at hm
      omega
    · simp only [I'_top, I', Finset.mem_filter] at hp₁ hp₂
      have hs : p₁.2 % t + 1 = p₂.2 % t + 1 := congrArg Sigma.fst heq
      have hq' := Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)
      have hm1 : t * (p₁.1 / t) = t * (p₂.1 / t) := congrArg (t * ·) hq'.1
      have hm2 : t * (p₁.2 / t) = t * (p₂.2 / t) := congrArg (t * ·) hq'.2
      have h1 := Nat.div_add_mod p₁.1 t; have h2 := Nat.div_add_mod p₂.1 t
      have h3 := Nat.div_add_mod p₁.2 t; have h4 := Nat.div_add_mod p₂.2 t
      exact Prod.ext (by omega) (by omega)
    · rcases q with ⟨s, u, v⟩
      simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at hq
      rcases hq with ⟨⟨hs1, hst⟩, ⟨hu, hv⟩, hvu⟩
      refine ⟨(u * t + (t - 1), v * t + (s - 1)), ?_, ?_⟩
      · simp only [I'_top, I', Finset.mem_filter, Finset.mem_product, hB']
        rw [nat_div_add ht (by omega), nat_mod_add (by omega),
          nat_div_add ht (by omega), nat_mod_add (by omega), hm'_top, hm'_shift s hs1 hst]
        refine ⟨⟨⟨hu, hv⟩, ?_, by omega⟩, rfl⟩
        have hmul : v * t ≤ u * t := Nat.mul_le_mul_right t hvu
        omega
      · exact Sigma.ext (by dsimp only; rw [nat_mod_add (by omega)]; omega)
          (heq_of_eq (Prod.ext (nat_div_add ht (by omega)) (nat_div_add ht (by omega))))
  have hsum_m : ∑ s ∈ Finset.Ico 1 t, m s = n * (t - 1) := by
    have hall := sum_runnerCount ht c (n * t)
    change ∑ s ∈ Finset.range t, m s = n * t at hall
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot ht, hm0] at hall
    have hmul : n + n * (t - 1) = n * t := by
      calc n + n * (t - 1) = n * (1 + (t - 1)) := by ring
        _ = n * t := by rw [Nat.add_sub_of_le ht]
    rw [← hmul] at hall
    exact Nat.add_left_cancel hall
  have hdur : c.durfee = ∑ s ∈ Finset.Ico 1 t, (m s - n) := by
    have hd := durfee_tCore_eq_sum_runnerCount_sub ht c hcol
    rw [macdonaldCore_of_isCore hc, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot ht] at hd
    change c.durfee = (m 0 - n) + ∑ s ∈ Finset.Ico 1 t, (m s - n) at hd
    rw [hm0, Nat.sub_self, zero_add] at hd
    exact hd
  have hsum_add : I_zero.card + I'_top.card + c.durfee = n * (n + 1) * (t - 1) := by
    rw [hzero_eq, htop_eq, ← Finset.sum_add_distrib]
    have h1 : ∑ s ∈ Finset.Ico 1 t,
        (((Finset.range n ×ˢ Finset.range (m s)).filter fun p ↦ p.1 ≤ p.2).card +
          ((Finset.range n ×ˢ Finset.range (m s)).filter fun p ↦ p.2 ≤ p.1).card) =
        ∑ s ∈ Finset.Ico 1 t, (n * m s + min n (m s)) :=
      Finset.sum_congr rfl fun s _ ↦ card_filter_le_add_ge n (m s)
    rw [h1, hdur, ← Finset.sum_add_distrib]
    have h2 : ∑ s ∈ Finset.Ico 1 t, (n * m s + min n (m s) + (m s - n)) =
        ∑ s ∈ Finset.Ico 1 t, ((n + 1) * m s) :=
      Finset.sum_congr rfl fun s _ ↦ by
        have hmin : min n (m s) + (m s - n) = m s := by omega
        linarith
    rw [h2, ← Finset.mul_sum, hsum_m]; ring
  refine neg_one_pow_eq_of_even_add ?_
  have hev : Even (n * (n + 1) * (t - 1)) := (Nat.even_mul_succ_self n).mul_right (t - 1)
  have htot : I.card + I'.card + c.durfee = 2 * I_pos.card + n * (n + 1) * (t - 1) := by omega
  rw [htot]
  exact (even_two_mul I_pos.card).add hev

/-- **Lemma 4.7**: if `c` is an orthogonal or symplectic $t$-core
(`1 ≤ t`) contained in an `(n * t) × (n * t)` square, then
`sign (w_t(c; nt)) * sign (w_t(c'; nt)) = (-1) ^ c.durfee`. -/
theorem sign_runnerSortPerm_mul_transpose_of_isOrthogonal_or_isSymplectic {t : ℕ} (ht : 1 ≤ t)
    {c : YoungDiagram} (hc : c.IsCore t)
    (hkind : c.IsOrthogonalDiagram ∨ c.IsSymplecticDiagram) {n : ℕ}
    (hcol : c.colLen 0 ≤ n * t) (hrow : c.rowLen 0 ≤ n * t) :
    Equiv.Perm.sign (c.runnerSortPerm t (n * t)) *
        Equiv.Perm.sign (c.transpose.runnerSortPerm t (n * t)) =
      (-1 : ℤˣ) ^ c.durfee := by
  rcases hkind with horth | hsymp
  · exact sign_runnerSortPerm_mul_transpose_of_isOrthogonal ht hc horth hcol hrow
  · have hc' : c.transpose.IsCore t := isCore_transpose_iff.mpr hc
    have horth' : c.transpose.IsOrthogonalDiagram :=
      (YoungDiagram.isOrthogonalDiagram_transpose_iff c).mpr hsymp
    have hcol' : c.transpose.colLen 0 ≤ n * t := by simpa [colLen_transpose] using hrow
    have hrow' : c.transpose.rowLen 0 ≤ n * t := by simpa [rowLen_transpose] using hcol
    have h := sign_runnerSortPerm_mul_transpose_of_isOrthogonal ht hc' horth' hcol' hrow'
    rwa [transpose_transpose, durfee_transpose, mul_comm] at h

private def tikzF : Fin 11 → ℕ := ![12, 7, 5, 3, 2, 2, 1, 1, 1, 1, 1]
private lemma tikzF_anti : Antitone tikzF := Fin.antitone_iff_succ_le.mpr (by decide)

private lemma tikz_orth_check : ∀ a : Fin 3,
    ((tikzF (Fin.castLE (by omega) a) - 1 - a.1 : ℕ) : ℤ) + -1 =
      (((if a.1 = 0 then 11 else if a.1 = 1 then 6 else 4) - 1 - a.1 : ℕ) : ℤ) := by
  decide

/-- Concrete TikZ witness for Lemma 4.7 (`main.tex:983–1011`): for `t = 6`, `n = 2`,
`c = (12, 7, 5, 3, 2, 2, 1, 1, 1, 1, 1)` is an orthogonal $6$-core with Durfee rank `3`, and
`sign (w_6(c; 12)) * sign (w_6(c'; 12)) = -1`. -/
theorem workedExample_lem_signs2_tikz :
    let c := YoungDiagram.ofRowLensFin ![12, 7, 5, 3, 2, 2, 1, 1, 1, 1, 1]
      (Fin.antitone_iff_succ_le.mpr (by decide))
    c.IsOrthogonalDiagram ∧ c.durfee = 3 ∧ c.IsCore 6 ∧
      Equiv.Perm.sign (c.runnerSortPerm 6 12) *
        Equiv.Perm.sign (c.transpose.runnerSortPerm 6 12) = -1 := by
  change (YoungDiagram.ofRowLensFin tikzF tikzF_anti).IsOrthogonalDiagram ∧
    (YoungDiagram.ofRowLensFin tikzF tikzF_anti).durfee = 3 ∧
    (YoungDiagram.ofRowLensFin tikzF tikzF_anti).IsCore 6 ∧
    Equiv.Perm.sign ((YoungDiagram.ofRowLensFin tikzF tikzF_anti).runnerSortPerm 6 12) *
      Equiv.Perm.sign
        ((YoungDiagram.ofRowLensFin tikzF tikzF_anti).transpose.runnerSortPerm 6 12) = -1
  set c := YoungDiagram.ofRowLensFin tikzF tikzF_anti
  have hdur : c.durfee = 3 := by
    apply le_antisymm
    · by_contra hgt
      have h3 : (3, 3) ∈ c := lt_durfee_iff.mp (by omega)
      rw [mem_ofRowLensFin_iff] at h3; obtain ⟨_, hlt⟩ := h3
      have : tikzF ⟨3, by omega⟩ = 3 := rfl; omega
    · exact Nat.le_of_not_lt fun hlt ↦ by
        have h2 : (2, 2) ∈ c := (mem_ofRowLensFin_iff tikzF tikzF_anti).mpr
          ⟨by omega, by decide⟩
        have := lt_durfee_iff.mpr h2; omega
  have hcol_val : ∀ j < 3, c.colLen j = if j = 0 then 11 else if j = 1 then 6 else 4 := by
    intro j hj; rw [colLen_ofRowLensFin]; interval_cases j <;> decide
  have horth : c.IsOrthogonalDiagram := by
    rw [isOrthogonalDiagram_def, isFrobeniusAsymmetric_def, hdur]
    intro i hi
    rw [frobeniusArm_eq_rowLen_sub, frobeniusLeg_eq_colLen_sub,
      rowLen_ofRowLensFin tikzF tikzF_anti ⟨i, by omega⟩, hcol_val i hi]
    exact tikz_orth_check ⟨i, hi⟩
  have hc_core : c.IsCore 6 := by
    rw [isCore_iff]; rintro ⟨i, j⟩ hij
    have hhook := hookLength_of_mem hij
    rw [mem_ofRowLensFin_iff] at hij; obtain ⟨hi, hj⟩ := hij
    rw [hhook, rowLen_ofRowLensFin tikzF tikzF_anti ⟨i, hi⟩, colLen_ofRowLensFin tikzF tikzF_anti]
    have hcheck : ∀ (a : Fin 11) (b : Fin 12), b.1 < tikzF a →
        ¬ (6 ∣ tikzF a + (Finset.univ.filter fun r : Fin 11 ↦ b.1 < tikzF r).card -
          a.1 - b.1 - 1) := by decide
    have hfa : tikzF ⟨i, hi⟩ ≤ 12 := tikzF_anti (Fin.zero_le ⟨i, hi⟩)
    exact hcheck ⟨i, hi⟩ ⟨j, hj.trans_le hfa⟩ hj
  have hcol : c.colLen 0 ≤ 2 * 6 := (colLen_ofRowLensFin_le tikzF tikzF_anti 0).trans (by omega)
  have hrow : c.rowLen 0 ≤ 2 * 6 := by
    rw [rowLen_ofRowLensFin tikzF tikzF_anti ⟨0, by omega⟩]
    exact tikzF_anti (Fin.zero_le 0)
  have hsign := sign_runnerSortPerm_mul_transpose_of_isOrthogonal_or_isSymplectic
    (by omega : 1 ≤ 6) hc_core (Or.inl horth) hcol hrow
  rw [hdur, show (-1 : ℤˣ) ^ 3 = -1 by decide] at hsign
  exact ⟨horth, hdur, hc_core, by simpa using hsign⟩

/-! ### 5. Lemma 4.8: Step Formula, Core-Conditioned Invariance, and Note 1 -/

private lemma even_sum_of_forall_even {s : Finset ℕ} {f : ℕ → ℕ}
    (h : ∀ r ∈ s, Even (f r)) : Even (∑ r ∈ s, f r) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun r hr ↦ h r (Finset.mem_insert_of_mem hr))

private lemma even_sum_mul_add_odd (f : ℕ → ℕ) (t : ℕ) :
    Even ((∑ r ∈ Finset.range t, r * f r) + ∑ k ∈ Finset.range (t / 2), f (2 * k + 1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.even_or_odd t with ⟨q, hq⟩ | ⟨q, hq⟩
    · subst hq
      rw [show q + q = 2 * q by ring] at ih ⊢
      rw [show (2 * q) / 2 = q by omega] at ih
      rw [show (2 * q + 1) / 2 = q by omega]
      rw [show (∑ r ∈ Finset.range (2 * q), r * f r) + 2 * q * f (2 * q) +
          ∑ k ∈ Finset.range q, f (2 * k + 1) =
          ((∑ r ∈ Finset.range (2 * q), r * f r) + ∑ k ∈ Finset.range q, f (2 * k + 1)) +
            2 * (q * f (2 * q)) by ring]
      exact ih.add (even_two_mul _)
    · subst hq
      rw [show (2 * q + 1 + 1) / 2 = q + 1 by omega, Finset.sum_range_succ (n := q)]
      rw [show (2 * q + 1) / 2 = q by omega] at ih
      rw [show (∑ r ∈ Finset.range (2 * q + 1), r * f r) + (2 * q + 1) * f (2 * q + 1) +
          ((∑ k ∈ Finset.range q, f (2 * k + 1)) + f (2 * q + 1)) =
          ((∑ r ∈ Finset.range (2 * q + 1), r * f r) + ∑ k ∈ Finset.range q, f (2 * k + 1)) +
            2 * ((q + 1) * f (2 * q + 1)) by ring]
      exact ih.add (even_two_mul _)

/-- **Lemma 4.8, step identity** (`main.tex:1048–1049`): incrementing `n` to `n + 1` (for
`lam.colLen 0 ≤ n * t` and `1 ≤ t`) changes `sign (w_t(lam; nt))` by
`(-1) ^ (∑ k < t / 2, (m_{2k+1}(lam; nt) + 1))`. -/
theorem sign_runnerSortPerm_succ_mul {t : ℕ} (ht : 1 ≤ t) (lam : YoungDiagram) {n : ℕ}
    (hn : lam.colLen 0 ≤ n * t) :
    Equiv.Perm.sign (lam.runnerSortPerm t ((n + 1) * t)) =
      Equiv.Perm.sign (lam.runnerSortPerm t (n * t)) *
        (-1 : ℤˣ) ^ (∑ k ∈ Finset.range (t / 2), (lam.runnerCount t (n * t) (2 * k + 1) + 1)) := by
  let B := (Finset.range (n * t)).image (lam.betaNumber (n * t))
  let B' := (Finset.range ((n + 1) * t)).image (lam.betaNumber ((n + 1) * t))
  have hB'_eq : B' = Finset.range t ∪ B.image (· + t) := by
    have hnt : (n + 1) * t = n * t + t := Nat.succ_mul n t
    ext x
    simp only [B', B, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases hil : i < n * t
      · right
        refine ⟨lam.betaNumber (n * t) i, ⟨i, hil, rfl⟩, ?_⟩
        rw [betaNumber_def, betaNumber_def]; omega
      · left
        have hrow0 : lam.rowLen i = 0 := by
          by_contra hne
          exact hil ((lt_colLen_zero_of_mem (mem_iff_lt_rowLen.mpr
            (Nat.pos_of_ne_zero hne))).trans_le hn)
        rw [betaNumber_def, hrow0]; omega
    · rintro (hx | ⟨a, ⟨i, hi, rfl⟩, rfl⟩)
      · refine ⟨(n + 1) * t - 1 - x, by omega, ?_⟩
        have hrow0 : lam.rowLen ((n + 1) * t - 1 - x) = 0 := by
          by_contra hne
          have := (lt_colLen_zero_of_mem (mem_iff_lt_rowLen.mpr
            (Nat.pos_of_ne_zero hne))).trans_le hn
          omega
        rw [betaNumber_def, hrow0]; omega
      · refine ⟨i, by nlinarith, ?_⟩
        rw [betaNumber_def, betaNumber_def]; omega
  let I := (B ×ˢ B).filter fun p ↦ p.2 < p.1 ∧ p.2 % t < p.1 % t
  let I' := (B' ×ˢ B').filter fun p ↦ p.2 < p.1 ∧ p.2 % t < p.1 % t
  let I'_ge := I'.filter fun p ↦ t ≤ p.2
  let I'_lt := I'.filter fun p ↦ p.2 < t
  have hsplit : I'_ge.card + I'_lt.card = I'.card := by
    simpa [I'_ge, I'_lt, not_le] using Finset.card_filter_add_card_filter_not (s := I')
      (fun p ↦ t ≤ p.2)
  have hge_eq : I'_ge.card = I.card := by
    refine Finset.card_bij (fun p _ ↦ (p.1 - t, p.2 - t)) (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun q hq ↦ ?_)
    · simp only [I'_ge, I', I, Finset.mem_filter, Finset.mem_product] at hp ⊢
      rcases hp with ⟨⟨⟨hx, hy⟩, hlt, hmlt⟩, hty⟩
      rw [hB'_eq, Finset.mem_union, Finset.mem_range, Finset.mem_image] at hx hy
      obtain ⟨a, ha, ha_eq⟩ := hx.resolve_left (by omega)
      obtain ⟨b, hb, hb_eq⟩ := hy.resolve_left (by omega)
      rw [← ha_eq, ← hb_eq, Nat.add_mod_right, Nat.add_mod_right] at hmlt
      rw [← ha_eq, ← hb_eq, Nat.add_sub_cancel, Nat.add_sub_cancel]
      exact ⟨⟨ha, hb⟩, by omega, hmlt⟩
    · simp only [I'_ge, I', Finset.mem_filter] at hp₁ hp₂
      have h := Prod.mk.inj heq
      exact Prod.ext (by omega) (by omega)
    · simp only [I, Finset.mem_filter, Finset.mem_product] at hq
      rcases hq with ⟨⟨ha, hb⟩, hlt, hmlt⟩
      refine ⟨(q.1 + t, q.2 + t), ?_, by simp⟩
      simp only [I'_ge, I', Finset.mem_filter, Finset.mem_product, hB'_eq, Finset.mem_union,
        Finset.mem_image, Nat.add_mod_right]
      exact ⟨⟨⟨Or.inr ⟨q.1, ha, rfl⟩, Or.inr ⟨q.2, hb, rfl⟩⟩, by omega, hmlt⟩, by omega⟩
  have hcard_mod (r : ℕ) (hr : r < t) :
      (B'.filter fun x ↦ x % t = r).card = lam.runnerCount t (n * t) r + 1 := by
    rw [← runnerCount_succ_mul ht hn hr, runnerCount_eq_card_filter_image]
  have hlt_eq : I'_lt.card =
      ∑ r ∈ Finset.range t, r * (lam.runnerCount t (n * t) r + 1) := by
    have hbij : I'_lt.card =
        ((Finset.range t).sigma fun r ↦ B'.filter fun x ↦ r < x % t).card := by
      refine Finset.card_bij (fun p _ ↦ (⟨p.2, p.1⟩ : Σ _ : ℕ, ℕ))
        (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun q hq ↦ ?_)
      · simp only [I'_lt, I', Finset.mem_filter, Finset.mem_product, Finset.mem_sigma,
          Finset.mem_range] at hp ⊢
        rcases hp with ⟨⟨⟨hx, _⟩, _, hmlt⟩, hyt⟩
        rw [Nat.mod_eq_of_lt hyt] at hmlt
        exact ⟨hyt, hx, hmlt⟩
      · exact Prod.ext (eq_of_heq (Sigma.mk.inj heq).2) (congrArg Sigma.fst heq)
      · rcases q with ⟨r, x⟩
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hq
        rcases hq with ⟨hr, hx, hrlt⟩
        have hrB : r ∈ B' := by rw [hB'_eq, Finset.mem_union, Finset.mem_range]; exact Or.inl hr
        refine ⟨(x, r), ?_, rfl⟩
        simp only [I'_lt, I', Finset.mem_filter, Finset.mem_product, Nat.mod_eq_of_lt hr]
        exact ⟨⟨⟨hx, hrB⟩, lt_of_lt_of_le hrlt (Nat.mod_le x t), hrlt⟩, hr⟩
    rw [hbij, Finset.card_sigma]
    have hfib_sum : ∀ r ∈ Finset.range t,
        (B'.filter fun x ↦ r < x % t).card =
          ∑ s ∈ Finset.range t, if r < s then lam.runnerCount t (n * t) s + 1 else 0 := by
      intro r _
      have hfib : B'.filter (fun x ↦ r < x % t) =
          ((Finset.range t).filter fun s ↦ r < s).biUnion fun s ↦ B'.filter fun x ↦ x % t = s := by
        ext x; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
        exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨x % t, ⟨Nat.mod_lt x ht, hlt⟩, hx, rfl⟩,
          fun ⟨_, ⟨_, hrs⟩, hx, hmod⟩ ↦ ⟨hx, hmod ▸ hrs⟩⟩
      rw [hfib, Finset.card_biUnion]
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        split_ifs with hlt
        · exact hcard_mod s (Finset.mem_range.mp hs)
        · rfl
      · intro s₁ _ s₂ _ hne
        exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
          hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    rw [Finset.sum_congr rfl hfib_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs' : s < t := Finset.mem_range.mp hs
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hflt : (Finset.range t).filter (fun r ↦ r < s) = Finset.range s := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨And.right, fun h ↦ ⟨h.trans hs', h⟩⟩
    rw [hflt, Finset.card_range]
  have hsign_eq :
      Equiv.Perm.sign (lam.runnerSortPerm t ((n + 1) * t)) =
        Equiv.Perm.sign (lam.runnerSortPerm t (n * t)) * (-1 : ℤˣ) ^ I'_lt.card := by
    rw [TauCeti.sign_eq_neg_one_pow_card_inversion, TauCeti.sign_eq_neg_one_pow_card_inversion,
      card_inversions_runnerSortPerm_eq, card_inversions_runnerSortPerm_eq]
    change (-1 : ℤˣ) ^ I'.card = (-1 : ℤˣ) ^ I.card * (-1 : ℤˣ) ^ I'_lt.card
    rw [← hsplit, hge_eq, pow_add]
  rw [hsign_eq, hlt_eq]
  congr 1
  exact neg_one_pow_eq_of_even_add
    (even_sum_mul_add_odd (fun r ↦ lam.runnerCount t (n * t) r + 1) t)

private lemma choose_succ_add_one (m : ℕ) : (m + 2).choose 2 = (m + 1).choose 2 + m + 1 := by
  have h := Nat.choose_succ_succ (m + 1) 1
  change (m + 2).choose 2 = (m + 1).choose 1 + (m + 1).choose 2 at h
  rw [Nat.choose_one_right] at h
  omega

private lemma sum_Ico_mod_two_eq_range_odd (m : ℕ → ℕ) (lo k : ℕ) (hlo : lo ≤ 1) :
    ∑ r ∈ Finset.Ico lo (lo + 2 * k), (r % 2) * (m r + 1) =
      ∑ j ∈ Finset.range k, (m (2 * j + 1) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show lo + 2 * (k + 1) = (lo + 2 * k) + 2 by ring,
      ← Finset.sum_Ico_consecutive (fun r ↦ (r % 2) * (m r + 1))
        (by omega : lo ≤ lo + 2 * k) (by omega : lo + 2 * k ≤ lo + 2 * k + 2),
      ih, Finset.sum_range_succ,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : lo + 2 * k < lo + 2 * k + 2),
      Nat.Ico_succ_singleton, Finset.sum_singleton]
    rcases (by omega : lo = 0 ∨ lo = 1) with rfl | rfl
    · simp only [zero_add, add_right_inj]
      rw [show (2 * k) % 2 = 0 by omega, show (2 * k + 1) % 2 = 1 by omega]
      ring
    · rw [show (1 + 2 * k) % 2 = 1 by omega, show (1 + 2 * k + 1) % 2 = 0 by omega,
        Nat.add_comm 1 (2 * k)]
      ring

private lemma even_sum_flip_Ico_add_range (m : ℕ → ℕ) (lo k n : ℕ) (hlo : lo ≤ 1)
    (hpair : ∀ r ∈ Finset.Ico (lo + k) (lo + 2 * k), m r + m (2 * lo + 2 * k - 1 - r) = 2 * n) :
    Even ((∑ j ∈ Finset.range k, (m (2 * j + 1) + 1)) +
      ∑ r ∈ Finset.Ico (lo + k) (lo + 2 * k), (m r + 1)) := by
  rw [← sum_Ico_mod_two_eq_range_odd m lo k hlo,
    ← Finset.sum_Ico_consecutive _ (by omega : lo ≤ lo + k) (by omega : lo + k ≤ lo + 2 * k)]
  have hrefl :
      ∑ r ∈ Finset.Ico lo (lo + k), (r % 2) * (m r + 1) =
        ∑ r ∈ Finset.Ico (lo + k) (lo + 2 * k),
          ((2 * lo + 2 * k - 1 - r) % 2) * (m (2 * lo + 2 * k - 1 - r) + 1) := by
    refine Finset.sum_bij (fun r _ ↦ 2 * lo + 2 * k - 1 - r)
      (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_) (fun s hs ↦ ?_) (fun r hr ↦ ?_)
    · rw [Finset.mem_Ico] at hr ⊢; omega
    · rw [Finset.mem_Ico] at hr₁ hr₂; omega
    · rw [Finset.mem_Ico] at hs
      exact ⟨2 * lo + 2 * k - 1 - s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Ico] at hr
      rw [show 2 * lo + 2 * k - 1 - (2 * lo + 2 * k - 1 - r) = r by omega]
  rw [hrefl, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine even_sum_of_forall_even fun r hr ↦ ?_
  have hp := hpair r hr
  rw [Finset.mem_Ico] at hr
  rcases Nat.mod_two_eq_zero_or_one r with hmod | hmod
  · rw [hmod, show (2 * lo + 2 * k - 1 - r) % 2 = 1 by omega]
    rw [show 1 * (m (2 * lo + 2 * k - 1 - r) + 1) + (0 * (m r + 1) + (m r + 1)) =
      2 * (n + 1) by omega]
    exact even_two_mul _
  · rw [hmod, show (2 * lo + 2 * k - 1 - r) % 2 = 0 by omega]
    rw [show 0 * (m (2 * lo + 2 * k - 1 - r) + 1) + (1 * (m r + 1) + (m r + 1)) =
      2 * (m r + 1) by omega]
    exact even_two_mul _

private lemma even_sum_range_odd_mul_pair (m : ℕ → ℕ) (L n : ℕ)
    (hpair : ∀ j < L, m (2 * j + 1) + m (2 * (L - 1 - j) + 1) = 2 * n) :
    Even ((∑ j ∈ Finset.range L, (m (2 * j + 1) + 1)) + (n + 1) * L) := by
  have hrefl : (∑ j ∈ Finset.range L, m (2 * j + 1)) +
      ∑ j ∈ Finset.range L, m (2 * (L - 1 - j) + 1) = L * (2 * n) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ j ∈ Finset.range L, (m (2 * j + 1) + m (2 * (L - 1 - j) + 1))
        = ∑ _ ∈ Finset.range L, (2 * n) :=
          Finset.sum_congr rfl fun j hj ↦ hpair j (Finset.mem_range.mp hj)
      _ = L * (2 * n) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hsame : ∑ j ∈ Finset.range L, m (2 * (L - 1 - j) + 1) =
      ∑ j ∈ Finset.range L, m (2 * j + 1) :=
    Finset.sum_range_reflect (fun j ↦ m (2 * j + 1)) L
  rw [hsame, ← two_mul, mul_left_comm L 2 n] at hrefl
  have hval : ∑ j ∈ Finset.range L, m (2 * j + 1) = L * n := Nat.mul_left_cancel two_pos hrefl
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, hval,
    show L * n + L + (n + 1) * L = 2 * ((n + 1) * L) by ring]
  exact even_two_mul _

private lemma even_sum_Ico_add_durfee (m : ℕ → ℕ) {a b n d : ℕ}
    (hdur : d = ∑ r ∈ Finset.Ico a b, ((m r : ℤ) - n).natAbs) :
    Even ((∑ r ∈ Finset.Ico a b, (m r + 1)) + d + (b - a) * (n + 1)) := by
  rw [hdur, show (b - a) * (n + 1) = ∑ _ ∈ Finset.Ico a b, (n + 1) by
    rw [Finset.sum_const, smul_eq_mul, Nat.card_Ico]]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine even_sum_of_forall_even fun r _ ↦ ?_
  rcases le_or_gt n (m r) with hle | hlt
  · rw [show ((m r : ℤ) - n).natAbs = m r - n by omega,
      show m r + 1 + (m r - n) + (n + 1) = 2 * (m r + 1) by omega]
    exact even_two_mul _
  · rw [show ((m r : ℤ) - n).natAbs = n - m r by omega,
      show m r + 1 + (n - m r) + (n + 1) = 2 * (n + 1) by omega]
    exact even_two_mul _

private lemma ite_true_eq {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : P) :
    (if P then a else b) = a := by split_ifs; rfl

private lemma ite_false_eq {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : ¬P) :
    (if P then a else b) = b := by split_ifs; rfl

private lemma even_sum_Ico_add_durfee_succ (m : ℕ → ℕ) {a b k n d : ℕ}
    (hk : b - a + 1 = k) (hdur : d = ∑ r ∈ Finset.Ico a b, ((m r : ℤ) - n).natAbs) :
    Even ((∑ r ∈ Finset.Ico a b, (m r + 1)) + (n + 1 + d) + (n + 1) * k) := by
  have h := even_sum_Ico_add_durfee m hdur
  have hmul : (n + 1) * k = (b - a) * (n + 1) + (n + 1) := by
    rw [← hk, mul_add, mul_one, mul_comm]
  rw [show (∑ r ∈ Finset.Ico a b, (m r + 1)) + (n + 1 + d) + (n + 1) * k =
      ((∑ r ∈ Finset.Ico a b, (m r + 1)) + d + (b - a) * (n + 1)) + 2 * (n + 1) by
    rw [hmul]; ring]
  exact h.add (even_two_mul _)

private lemma even_add_of_add_twice {a b c : ℕ}
    (ha : Even (a + c)) (hb : Even (b + c)) : Even (a + b) := by
  have h := ha.add hb
  rw [show a + c + (b + c) = (a + b) + 2 * c by ring] at h
  exact (Nat.even_add.mp h).mpr (even_two_mul c)

private lemma sum_runnerCount_odd_parity_orth {t : ℕ} (ht : 1 ≤ t) (lam : YoungDiagram) {n : ℕ}
    (hn : lam.colLen 0 ≤ n * t) (horth : (lam.macdonaldCore t).IsOrthogonalDiagram) :
    Even ((∑ k ∈ Finset.range (t / 2), (lam.runnerCount t (n * t) (2 * k + 1) + 1)) +
      ((∑ r ∈ Finset.Ico ((t + 2) / 2) t, (lam.runnerCount t (n * t) r + 1)) +
        if 2 ∣ t then (n + 1) + (lam.macdonaldCore t).durfee else 0)) := by
  let m := lam.runnerCount t (n * t)
  obtain ⟨_, hpair⟩ := (isOrthogonalDiagram_tCore_iff_runnerCount ht lam hn).mp horth
  obtain ⟨_, hdur_hi⟩ := durfee_tCore_eq_sum_orthogonal ht lam hn horth
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [ite_true_eq ⟨k, by ring⟩,
      show (k + k) / 2 = k by omega, show (k + k + 2) / 2 = k + 1 by omega]
    have h1 := even_sum_range_odd_mul_pair m k n fun j hj ↦ by
      have hp := hpair (2 * j + 1) (by omega) (by omega)
      rwa [show k + k - (2 * j + 1) = 2 * (k - 1 - j) + 1 by omega] at hp
    have h2 := even_sum_Ico_add_durfee_succ m (a := k + 1) (b := k + k) (k := k) (n := n)
      (by omega) (by simpa [m, show (k + k + 2) / 2 = k + 1 by omega] using hdur_hi)
    exact even_add_of_add_twice h1 h2
  · rw [ite_false_eq (by omega), add_zero,
      show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 2) / 2 = k + 1 by omega]
    have h := even_sum_flip_Ico_add_range m 1 k n (by omega) fun r hr ↦ by
      rw [Finset.mem_Ico] at hr
      have hp := hpair r (by omega) (by omega : r < 2 * k + 1)
      rwa [show 2 * 1 + 2 * k - 1 - r = 2 * k + 1 - r by omega]
    simpa only [Nat.add_comm 1 k, Nat.add_comm 1 (2 * k)] using h

private lemma sum_runnerCount_odd_parity_symp {t : ℕ} (ht : 2 ≤ t) (lam : YoungDiagram) {n : ℕ}
    (hn : lam.colLen 0 ≤ n * t) (hsymp : (lam.macdonaldCore t).IsSymplecticDiagram) :
    Even ((∑ k ∈ Finset.range (t / 2), (lam.runnerCount t (n * t) (2 * k + 1) + 1)) +
      ((∑ r ∈ Finset.Ico (t / 2) (t - 1), (lam.runnerCount t (n * t) r + 1)) +
        if 2 ∣ t then (n + 1) + (lam.macdonaldCore t).durfee else 0)) := by
  let m := lam.runnerCount t (n * t)
  obtain ⟨hlast, hpair⟩ := (isSymplecticDiagram_tCore_iff_runnerCount ht lam hn).mp hsymp
  obtain ⟨_, hdur_hi⟩ := durfee_tCore_eq_sum_symplectic ht lam hn hsymp
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [ite_true_eq ⟨k, by ring⟩, show (k + k) / 2 = k by omega]
    have h1 := even_sum_range_odd_mul_pair m (k - 1) n fun j hj ↦ by
      have hp := hpair (2 * j + 1) (by omega)
      rwa [show k + k - 2 - (2 * j + 1) = 2 * (k - 1 - 1 - j) + 1 by omega] at hp
    have h1' : Even ((∑ j ∈ Finset.range k, (m (2 * j + 1) + 1)) + (n + 1) * k) := by
      have hsplit : ∑ j ∈ Finset.range k, (m (2 * j + 1) + 1) =
          (∑ j ∈ Finset.range (k - 1), (m (2 * j + 1) + 1)) + (m (2 * k - 1) + 1) := by
        nth_rw 1 [show k = (k - 1) + 1 by omega]
        rw [Finset.sum_range_succ, show 2 * (k - 1) + 1 = 2 * k - 1 by omega]
      have hmlast : m (2 * k - 1) = n := by simpa [show k + k - 1 = 2 * k - 1 by omega] using hlast
      have hksub : (n + 1) * k = (n + 1) * (k - 1) + (n + 1) := by
        nth_rw 1 [show k = (k - 1) + 1 by omega]; ring
      rw [hsplit, hmlast, hksub,
        show (∑ j ∈ Finset.range (k - 1), (m (2 * j + 1) + 1)) + (n + 1) +
            ((n + 1) * (k - 1) + (n + 1)) =
          ((∑ j ∈ Finset.range (k - 1), (m (2 * j + 1) + 1)) + (n + 1) * (k - 1)) +
            2 * (n + 1) by ring]
      exact h1.add (even_two_mul _)
    have h2 := even_sum_Ico_add_durfee_succ m (a := k) (b := k + k - 1) (k := k) (n := n)
      (by omega) (by simpa [m, show (k + k) / 2 = k by omega] using hdur_hi)
    exact even_add_of_add_twice h1' h2
  · rw [ite_false_eq (by omega), add_zero,
      show (2 * k + 1) / 2 = k by omega, show 2 * k + 1 - 1 = 2 * k by omega]
    have h := even_sum_flip_Ico_add_range m 0 k n (by omega) fun r hr ↦ by
      rw [Finset.mem_Ico] at hr
      have hp := hpair r (by omega)
      rwa [show 2 * 0 + 2 * k - 1 - r = 2 * k + 1 - 2 - r by omega]
    simpa only [zero_add] using h

private lemma sum_runnerCount_odd_parity_selfConj {t : ℕ} (ht : 1 ≤ t) (lam : YoungDiagram) {n : ℕ}
    (hn : lam.colLen 0 ≤ n * t) (hself : (lam.macdonaldCore t).transpose = lam.macdonaldCore t) :
    Even ((∑ k ∈ Finset.range (t / 2), (lam.runnerCount t (n * t) (2 * k + 1) + 1)) +
      ((∑ r ∈ Finset.Ico ((t + 1) / 2) t, (lam.runnerCount t (n * t) r + 1)) +
        if 2 ∣ t then 0 else (lam.macdonaldCore t).durfee)) := by
  let m := lam.runnerCount t (n * t)
  have hpair := (transpose_tCore_eq_self_iff_runnerCount ht lam hn).mp hself
  obtain ⟨_, hdur_hi⟩ := durfee_tCore_eq_sum_selfConjugate ht lam hn hself
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [ite_true_eq ⟨k, by ring⟩, add_zero,
      show (k + k) / 2 = k by omega, show (k + k + 1) / 2 = k by omega]
    have h := even_sum_flip_Ico_add_range m 0 k n (by omega) fun r hr ↦ by
      rw [Finset.mem_Ico] at hr
      have hp := hpair r (by omega)
      rwa [show 2 * 0 + 2 * k - 1 - r = k + k - 1 - r by omega]
    simpa only [zero_add, two_mul] using h
  · rw [ite_false_eq (by omega),
      show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
    have h1 := even_sum_range_odd_mul_pair m k n fun j hj ↦ by
      have hp := hpair (2 * j + 1) (by omega)
      rwa [show 2 * k + 1 - 1 - (2 * j + 1) = 2 * (k - 1 - j) + 1 by omega] at hp
    have h2 := even_sum_Ico_add_durfee m (a := k + 1) (b := 2 * k + 1) (n := n)
      (by simpa [m, show (2 * k + 1 + 1) / 2 = k + 1 by omega] using hdur_hi)
    rw [show 2 * k + 1 - (k + 1) = k by omega, mul_comm k (n + 1)] at h2
    exact even_add_of_add_twice h1 h2

private lemma sum_Ico_runnerCount_succ_choose {t : ℕ} (ht : 1 ≤ t) (lam : YoungDiagram)
    {n a b : ℕ} (hn : lam.colLen 0 ≤ n * t) (hb : b ≤ t) :
    ∑ r ∈ Finset.Ico a b, (lam.runnerCount t ((n + 1) * t) r + 1).choose 2 =
      (∑ r ∈ Finset.Ico a b, (lam.runnerCount t (n * t) r + 1).choose 2) +
        ∑ r ∈ Finset.Ico a b, (lam.runnerCount t (n * t) r + 1) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [runnerCount_succ_mul ht hn ((Finset.mem_Ico.mp hr).2.trans_le hb),
    choose_succ_add_one, add_assoc]

private lemma epsOrthogonal_succ {t : ℕ} (ht : 1 ≤ t) (lam : YoungDiagram) {n : ℕ}
    (hn : lam.colLen 0 ≤ n * t) :
    epsOrthogonal t lam (n + 1) =
      epsOrthogonal t lam n +
        ((∑ r ∈ Finset.Ico ((t + 2) / 2) t, (lam.runnerCount t (n * t) r + 1)) +
          if 2 ∣ t then (n + 1) + (lam.macdonaldCore t).durfee else 0) := by
  rw [epsOrthogonal_def, epsOrthogonal_def, sum_Ico_runnerCount_succ_choose ht lam hn le_rfl]
  split_ifs with h2
  · rw [show n + 1 + 1 = n + 2 by ring, choose_succ_add_one n,
      show (n + 1) * (lam.macdonaldCore t).durfee =
        n * (lam.macdonaldCore t).durfee + (lam.macdonaldCore t).durfee by ring]
    omega
  · omega

private lemma epsSymplectic_succ {t : ℕ} (ht : 2 ≤ t) (lam : YoungDiagram) {n : ℕ}
    (hn : lam.colLen 0 ≤ n * t) :
    epsSymplectic t lam (n + 1) =
      epsSymplectic t lam n +
        ((∑ r ∈ Finset.Ico (t / 2) (t - 1), (lam.runnerCount t (n * t) r + 1)) +
          if 2 ∣ t then (n + 1) + (lam.macdonaldCore t).durfee else 0) := by
  rw [epsSymplectic_def, epsSymplectic_def,
    sum_Ico_runnerCount_succ_choose (by omega : 1 ≤ t) lam hn (Nat.sub_le t 1)]
  split_ifs with h2
  · rw [show n + 1 + 1 = n + 2 by ring, choose_succ_add_one n,
      show (n + 1) * (lam.macdonaldCore t).durfee =
        n * (lam.macdonaldCore t).durfee + (lam.macdonaldCore t).durfee by ring]
    omega
  · omega

private lemma epsOddOrthogonal_succ {t : ℕ} (ht : 1 ≤ t) (lam : YoungDiagram) {n : ℕ}
    (hn : lam.colLen 0 ≤ n * t) :
    epsOddOrthogonal t lam (n + 1) =
      epsOddOrthogonal t lam n +
        ((∑ r ∈ Finset.Ico ((t + 1) / 2) t, (lam.runnerCount t (n * t) r + 1)) +
          if 2 ∣ t then 0 else (lam.macdonaldCore t).durfee) := by
  rw [epsOddOrthogonal_def, epsOddOrthogonal_def, sum_Ico_runnerCount_succ_choose ht lam hn le_rfl]
  split_ifs with h2
  · omega
  · rw [show (n + 1) * (lam.macdonaldCore t).durfee =
        n * (lam.macdonaldCore t).durfee + (lam.macdonaldCore t).durfee by ring]
    omega

private lemma sign_invariance_of_step (f : ℕ → ℤˣ) (lam : YoungDiagram) (t : ℕ)
    (hstep : ∀ n, lam.colLen 0 ≤ n * t → f (n + 1) = f n)
    {n₁ n₂ : ℕ} (h1 : lam.colLen 0 ≤ n₁ * t) (h2 : lam.colLen 0 ≤ n₂ * t) :
    f n₁ = f n₂ := by
  have hup : ∀ m k, lam.colLen 0 ≤ m * t → f (m + k) = f m := fun m k hm ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hmk : lam.colLen 0 ≤ (m + k) * t :=
        hm.trans (Nat.mul_le_mul_right t (Nat.le_add_right m k))
      rw [← add_assoc, hstep (m + k) hmk, ih]
  rcases le_total n₁ n₂ with hle | hle
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle; exact (hup n₁ k h1).symm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle; exact hup n₂ k h2

private lemma unit_mul_cancel_eq (a u b v : ℤˣ) (h : u = v) : (a * u) * (b * v) = a * b := by
  rw [h]
  calc (a * v) * (b * v) = a * (v * (b * v)) := mul_assoc _ _ _
    _ = a * ((b * v) * v) := by rw [mul_comm v (b * v)]
    _ = a * (b * (v * v)) := by rw [mul_assoc]
    _ = a * b := by rw [Int.units_mul_self, mul_one]

/-- **Repaired Lemma 4.8, orthogonal case**: when
`(lam.macdonaldCore t).IsOrthogonalDiagram` and `1 ≤ t`, the combined sign
`(-1) ^ epsOrthogonal t lam n * sign (w_t(lam; nt))` is independent of `n` for all
`n` with `lam.colLen 0 ≤ n * t`. -/
theorem sign_epsOrthogonal_mul_runnerSortPerm_eq {t : ℕ} (ht : 1 ≤ t) (lam : YoungDiagram)
    (horth : (lam.macdonaldCore t).IsOrthogonalDiagram) {n₁ n₂ : ℕ}
    (h1 : lam.colLen 0 ≤ n₁ * t) (h2 : lam.colLen 0 ≤ n₂ * t) :
    (-1 : ℤˣ) ^ epsOrthogonal t lam n₁ * Equiv.Perm.sign (lam.runnerSortPerm t (n₁ * t)) =
      (-1 : ℤˣ) ^ epsOrthogonal t lam n₂ * Equiv.Perm.sign (lam.runnerSortPerm t (n₂ * t)) := by
  refine sign_invariance_of_step
    (fun n ↦ (-1 : ℤˣ) ^ epsOrthogonal t lam n * Equiv.Perm.sign (lam.runnerSortPerm t (n * t)))
    lam t (fun n hn ↦ ?_) h1 h2
  rw [epsOrthogonal_succ ht lam hn, pow_add, sign_runnerSortPerm_succ_mul ht lam hn]
  exact unit_mul_cancel_eq _ _ _ _
    (neg_one_pow_eq_of_even_add (sum_runnerCount_odd_parity_orth ht lam hn horth)).symm

/-- **Repaired Lemma 4.8, symplectic case**: when
`(lam.macdonaldCore t).IsSymplecticDiagram` and `2 ≤ t`, the combined sign
`(-1) ^ epsSymplectic t lam n * sign (w_t(lam; nt))` is independent of `n` for all
`n` with `lam.colLen 0 ≤ n * t`. -/
theorem sign_epsSymplectic_mul_runnerSortPerm_eq {t : ℕ} (ht : 2 ≤ t) (lam : YoungDiagram)
    (hsymp : (lam.macdonaldCore t).IsSymplecticDiagram) {n₁ n₂ : ℕ}
    (h1 : lam.colLen 0 ≤ n₁ * t) (h2 : lam.colLen 0 ≤ n₂ * t) :
    (-1 : ℤˣ) ^ epsSymplectic t lam n₁ * Equiv.Perm.sign (lam.runnerSortPerm t (n₁ * t)) =
      (-1 : ℤˣ) ^ epsSymplectic t lam n₂ * Equiv.Perm.sign (lam.runnerSortPerm t (n₂ * t)) := by
  refine sign_invariance_of_step
    (fun n ↦ (-1 : ℤˣ) ^ epsSymplectic t lam n * Equiv.Perm.sign (lam.runnerSortPerm t (n * t)))
    lam t (fun n hn ↦ ?_) h1 h2
  rw [epsSymplectic_succ ht lam hn, pow_add,
    sign_runnerSortPerm_succ_mul (by omega : 1 ≤ t) lam hn]
  exact unit_mul_cancel_eq _ _ _ _
    (neg_one_pow_eq_of_even_add (sum_runnerCount_odd_parity_symp ht lam hn hsymp)).symm

/-- **Repaired Lemma 4.8, odd-orthogonal case**: when
`(lam.macdonaldCore t).transpose = lam.macdonaldCore t` and `1 ≤ t`, the combined sign
`(-1) ^ epsOddOrthogonal t lam n * sign (w_t(lam; nt))` is independent of `n` for all
`n` with `lam.colLen 0 ≤ n * t`. -/
theorem sign_epsOddOrthogonal_mul_runnerSortPerm_eq {t : ℕ} (ht : 1 ≤ t) (lam : YoungDiagram)
    (hself : (lam.macdonaldCore t).transpose = lam.macdonaldCore t) {n₁ n₂ : ℕ}
    (h1 : lam.colLen 0 ≤ n₁ * t) (h2 : lam.colLen 0 ≤ n₂ * t) :
    (-1 : ℤˣ) ^ epsOddOrthogonal t lam n₁ * Equiv.Perm.sign (lam.runnerSortPerm t (n₁ * t)) =
      (-1 : ℤˣ) ^ epsOddOrthogonal t lam n₂ * Equiv.Perm.sign (lam.runnerSortPerm t (n₂ * t)) := by
  refine sign_invariance_of_step
    (fun n ↦ (-1 : ℤˣ) ^ epsOddOrthogonal t lam n * Equiv.Perm.sign (lam.runnerSortPerm t (n * t)))
    lam t (fun n hn ↦ ?_) h1 h2
  rw [epsOddOrthogonal_succ ht lam hn, pow_add, sign_runnerSortPerm_succ_mul ht lam hn]
  exact unit_mul_cancel_eq _ _ _ _
    (neg_one_pow_eq_of_even_add (sum_runnerCount_odd_parity_selfConj ht lam hn hself)).symm

private lemma durfee_horizontal_pos {k : ℕ} (hk : 1 ≤ k) :
    (YoungDiagram.horizontal k).durfee = 1 := by
  apply le_antisymm
  · by_contra hgt
    have h1 : (1, 1) ∈ YoungDiagram.horizontal k := lt_durfee_iff.mp (by omega)
    rw [mem_horizontal] at h1; omega
  · exact lt_durfee_iff.mpr (mem_horizontal.mpr ⟨rfl, by omega⟩)

private lemma betaNumber_horizontal_zero (k N : ℕ) :
    (YoungDiagram.horizontal k).betaNumber N 0 = k + (N - 1) := by
  rw [betaNumber_def, rowLen_horizontal_zero]; omega

private lemma betaNumber_horizontal_succ (k N j : ℕ) :
    (YoungDiagram.horizontal k).betaNumber N (j + 1) = N - 1 - (j + 1) := by
  rw [betaNumber_def, rowLen_horizontal_succ]; omega

private lemma image_betaNumber_horizontal (k t : ℕ) (ht : 1 ≤ t) :
    (Finset.range t).image ((YoungDiagram.horizontal k).betaNumber t) =
      insert (k + t - 1) (Finset.range (t - 1)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases i with _ | i
    · left; rw [betaNumber_horizontal_zero]; omega
    · right; rw [betaNumber_horizontal_succ]; omega
  · rintro (rfl | hx)
    · exact ⟨0, ht, by rw [betaNumber_horizontal_zero]; omega⟩
    · refine ⟨t - 1 - x, by omega, ?_⟩
      rw [show t - 1 - x = (t - 2 - x) + 1 by omega, betaNumber_horizontal_succ]
      omega

/-- **Lemma 4.8 Case-1 counterexample (orthogonal case, Note 1)**: at `t = 3`, `lam = (1)`,
`n₁ = 1`, `n₂ = 2`, the unconditioned Lemma 4.8 equality fails because `lam.macdonaldCore 3 = (1)`
is not orthogonal. -/
theorem counterexample_lem_sign_invariance_orthogonal :
    let t : ℕ := 3
    let lam := YoungDiagram.horizontal 1
    let n₁ : ℕ := 1
    let n₂ : ℕ := 2
    lam.colLen 0 ≤ n₁ * t ∧ lam.colLen 0 ≤ n₂ * t ∧
      (-1 : ℤˣ) ^ epsOrthogonal t lam n₁ * Equiv.Perm.sign (lam.runnerSortPerm t (n₁ * t)) ≠
        (-1 : ℤˣ) ^ epsOrthogonal t lam n₂ * Equiv.Perm.sign (lam.runnerSortPerm t (n₂ * t)) := by
  let lam := YoungDiagram.horizontal 1
  have hcol1 : lam.colLen 0 ≤ 1 * 3 := by rw [colLen_horizontal]; norm_num
  have hcol2 : lam.colLen 0 ≤ 2 * 3 := by rw [colLen_horizontal]; norm_num
  have hcore : lam.macdonaldCore 3 = lam := macdonaldCore_of_isCore (isCore_horizontal (by omega))
  have hdur : lam.durfee = 1 := durfee_horizontal_pos (by omega)
  have hbeta1 : (Finset.range 3).image (lam.betaNumber 3) = {3, 1, 0} := by
    rw [image_betaNumber_horizontal 1 3 (by omega)]; decide
  have hinv1 : ((Finset.univ : Finset (Fin 3)).inversions (lam.runnerSortPerm 3 3)).card = 1 := by
    rw [card_inversions_runnerSortPerm_eq, hbeta1]; decide
  have hsign1 : Equiv.Perm.sign (lam.runnerSortPerm 3 (1 * 3)) = -1 := by
    rw [one_mul, TauCeti.sign_eq_neg_one_pow_card_inversion, hinv1]; decide
  have hrc1 : lam.runnerCount 3 (1 * 3) 1 = 1 := by
    rw [one_mul, runnerCount_eq_card_filter_image, hbeta1]; decide
  have hrc2 : lam.runnerCount 3 (1 * 3) 2 = 0 := by
    rw [one_mul, runnerCount_eq_card_filter_image, hbeta1]; decide
  have hsign2 : Equiv.Perm.sign (lam.runnerSortPerm 3 (2 * 3)) = -1 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, sign_runnerSortPerm_succ_mul (by omega : 1 ≤ 3) lam hcol1,
      hsign1, show (3 / 2 : ℕ) = 1 by decide, Finset.sum_range_one, hrc1]; decide
  have hrc2_2 : lam.runnerCount 3 (2 * 3) 2 = 1 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, runnerCount_succ_mul (by omega : 1 ≤ 3) hcol1 (by omega), hrc2]
  have heps1 : epsOrthogonal 3 lam 1 = 1 := by
    rw [epsOrthogonal_def, hcore, hdur, show (3 + 2) / 2 = 2 by decide, Nat.Ico_succ_singleton,
      Finset.sum_singleton, hrc2]; decide
  have heps2 : epsOrthogonal 3 lam 2 = 2 := by
    rw [epsOrthogonal_def, hcore, hdur, show (3 + 2) / 2 = 2 by decide, Nat.Ico_succ_singleton,
      Finset.sum_singleton, hrc2_2]; decide
  exact ⟨hcol1, hcol2, by rw [heps1, heps2, hsign1, hsign2]; decide⟩

/-- **Lemma 4.8 Case-1 counterexample (symplectic case, Note 1)**: at `t = 4`, `lam = (2)`,
`n₁ = 1`, `n₂ = 2`, the unconditioned Lemma 4.8 equality fails because `lam.macdonaldCore 4 = (2)`
is not symplectic (indeed for `t = 2, 3`, `(-1)^epsSymplectic * sign (w_t)` is invariant for all
partitions). -/
theorem counterexample_lem_sign_invariance_symplectic :
    let t : ℕ := 4
    let lam := YoungDiagram.horizontal 2
    let n₁ : ℕ := 1
    let n₂ : ℕ := 2
    lam.colLen 0 ≤ n₁ * t ∧ lam.colLen 0 ≤ n₂ * t ∧
      (-1 : ℤˣ) ^ epsSymplectic t lam n₁ * Equiv.Perm.sign (lam.runnerSortPerm t (n₁ * t)) ≠
        (-1 : ℤˣ) ^ epsSymplectic t lam n₂ * Equiv.Perm.sign (lam.runnerSortPerm t (n₂ * t)) := by
  let lam := YoungDiagram.horizontal 2
  have hcol1 : lam.colLen 0 ≤ 1 * 4 := by rw [colLen_horizontal]; norm_num
  have hcol2 : lam.colLen 0 ≤ 2 * 4 := by rw [colLen_horizontal]; norm_num
  have hcore : lam.macdonaldCore 4 = lam := macdonaldCore_of_isCore (isCore_horizontal (by omega))
  have hdur : lam.durfee = 1 := durfee_horizontal_pos (by omega)
  have hbeta1 : (Finset.range 4).image (lam.betaNumber 4) = {5, 2, 1, 0} := by
    rw [image_betaNumber_horizontal 2 4 (by omega)]; decide
  have hinv1 : ((Finset.univ : Finset (Fin 4)).inversions (lam.runnerSortPerm 4 4)).card = 4 := by
    rw [card_inversions_runnerSortPerm_eq, hbeta1]; decide
  have hsign1 : Equiv.Perm.sign (lam.runnerSortPerm 4 (1 * 4)) = 1 := by
    rw [one_mul, TauCeti.sign_eq_neg_one_pow_card_inversion, hinv1]; decide
  have hrc1 : lam.runnerCount 4 (1 * 4) 1 = 2 := by
    rw [one_mul, runnerCount_eq_card_filter_image, hbeta1]; decide
  have hrc2 : lam.runnerCount 4 (1 * 4) 2 = 1 := by
    rw [one_mul, runnerCount_eq_card_filter_image, hbeta1]; decide
  have hrc3 : lam.runnerCount 4 (1 * 4) 3 = 0 := by
    rw [one_mul, runnerCount_eq_card_filter_image, hbeta1]; decide
  have hsign2 : Equiv.Perm.sign (lam.runnerSortPerm 4 (2 * 4)) = 1 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, sign_runnerSortPerm_succ_mul (by omega : 1 ≤ 4) lam hcol1,
      hsign1, show (4 / 2 : ℕ) = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one,
      hrc1, hrc3]; decide
  have hrc2_2 : lam.runnerCount 4 (2 * 4) 2 = 2 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, runnerCount_succ_mul (by omega : 1 ≤ 4) hcol1 (by omega), hrc2]
  have heps1 : epsSymplectic 4 lam 1 = 3 := by
    rw [epsSymplectic_def, hcore, hdur, show (4 / 2 : ℕ) = 2 by decide,
      show 4 - 1 = 3 by decide, Nat.Ico_succ_singleton, Finset.sum_singleton, hrc2]; decide
  have heps2 : epsSymplectic 4 lam 2 = 8 := by
    rw [epsSymplectic_def, hcore, hdur, show (4 / 2 : ℕ) = 2 by decide,
      show 4 - 1 = 3 by decide, Nat.Ico_succ_singleton, Finset.sum_singleton, hrc2_2]; decide
  exact ⟨hcol1, hcol2, by rw [heps1, heps2, hsign1, hsign2]; decide⟩

/-- **Lemma 4.8 Case-1 counterexample (odd-orthogonal case, Note 1)**: at `t = 3`, `lam = (2)`,
`n₁ = 1`, `n₂ = 2`, the unconditioned Lemma 4.8 equality fails because `lam.macdonaldCore 3 = (2)`
is not self-conjugate. -/
theorem counterexample_lem_sign_invariance_oddOrthogonal :
    let t : ℕ := 3
    let lam := YoungDiagram.horizontal 2
    let n₁ : ℕ := 1
    let n₂ : ℕ := 2
    lam.colLen 0 ≤ n₁ * t ∧ lam.colLen 0 ≤ n₂ * t ∧
      (-1 : ℤˣ) ^ epsOddOrthogonal t lam n₁ * Equiv.Perm.sign (lam.runnerSortPerm t (n₁ * t)) ≠
        (-1 : ℤˣ) ^ epsOddOrthogonal t lam n₂ *
          Equiv.Perm.sign (lam.runnerSortPerm t (n₂ * t)) := by
  let lam := YoungDiagram.horizontal 2
  have hcol1 : lam.colLen 0 ≤ 1 * 3 := by rw [colLen_horizontal]; norm_num
  have hcol2 : lam.colLen 0 ≤ 2 * 3 := by rw [colLen_horizontal]; norm_num
  have hcore : lam.macdonaldCore 3 = lam := macdonaldCore_of_isCore (isCore_horizontal (by omega))
  have hdur : lam.durfee = 1 := durfee_horizontal_pos (by omega)
  have hbeta1 : (Finset.range 3).image (lam.betaNumber 3) = {4, 1, 0} := by
    rw [image_betaNumber_horizontal 2 3 (by omega)]; decide
  have hinv1 : ((Finset.univ : Finset (Fin 3)).inversions (lam.runnerSortPerm 3 3)).card = 2 := by
    rw [card_inversions_runnerSortPerm_eq, hbeta1]; decide
  have hsign1 : Equiv.Perm.sign (lam.runnerSortPerm 3 (1 * 3)) = 1 := by
    rw [one_mul, TauCeti.sign_eq_neg_one_pow_card_inversion, hinv1]; decide
  have hrc1 : lam.runnerCount 3 (1 * 3) 1 = 2 := by
    rw [one_mul, runnerCount_eq_card_filter_image, hbeta1]; decide
  have hrc2 : lam.runnerCount 3 (1 * 3) 2 = 0 := by
    rw [one_mul, runnerCount_eq_card_filter_image, hbeta1]; decide
  have hsign2 : Equiv.Perm.sign (lam.runnerSortPerm 3 (2 * 3)) = -1 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, sign_runnerSortPerm_succ_mul (by omega : 1 ≤ 3) lam hcol1,
      hsign1, one_mul, show (3 / 2 : ℕ) = 1 by decide, Finset.sum_range_one, hrc1]; decide
  have hrc2_2 : lam.runnerCount 3 (2 * 3) 2 = 1 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, runnerCount_succ_mul (by omega : 1 ≤ 3) hcol1 (by omega), hrc2]
  have heps1 : epsOddOrthogonal 3 lam 1 = 1 := by
    rw [epsOddOrthogonal_def, hcore, hdur, show (3 + 1) / 2 = 2 by decide, Nat.Ico_succ_singleton,
      Finset.sum_singleton, hrc2]; decide
  have heps2 : epsOddOrthogonal 3 lam 2 = 3 := by
    rw [epsOddOrthogonal_def, hcore, hdur, show (3 + 1) / 2 = 2 by decide, Nat.Ico_succ_singleton,
      Finset.sum_singleton, hrc2_2]; decide
  exact ⟨hcol1, hcol2, by rw [heps1, heps2, hsign1, hsign2]; decide⟩

end Papers.arxiv_2212_07343
