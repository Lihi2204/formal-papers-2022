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

public import Papers.arxiv_2212_07343.Defs

/-!
# Core, Quotient, and Beta-Set Lemmas for `arXiv:2212.07343v3`

This module formalizes the core–quotient, beta-set, and Frobenius asymmetry lemmas from
Sections 2 and 4 of Seamus P. Albion, *Universal characters twisted by roots of unity*,
`arXiv:2212.07343v3` (Algebr. Comb. 6 (2023), no. 6, 1653–1676), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2212_07343.isRibbonTileable_iff_tCore_and_quotient`,
  `Papers.arxiv_2212_07343.isRibbonTileable_bot_iff_tCore_eq_bot`,
  `Papers.arxiv_2212_07343.runnerCount_eq_of_isRibbonTileable`:
  characterization of $t$-ribbon tileable skew shapes via $t$-cores, $t$-quotient containment,
  and runner-count equality for arbitrary $N \ge \max(\ell(\lambda), \ell(\mu))$ (Lemma 2.1).
- `Papers.arxiv_2212_07343.betaSet_complement_reversal`,
  `Papers.arxiv_2212_07343.runnerCount_add_runnerCount_transpose`,
  `Papers.arxiv_2212_07343.tCore_transpose_and_macdonaldQuot_transpose`:
  complement-reversal of bounded beta sets and conjugate duality for $t$-cores, $t$-quotients,
  and runner counts (Lemma 4.1 and Corollary 4.2).
- `Papers.arxiv_2212_07343.isFrobeniusAsymmetric_tCore_iff_runnerCount`,
  `Papers.arxiv_2212_07343.isOrthogonalDiagram_tCore_iff_runnerCount`,
  `Papers.arxiv_2212_07343.isSymplecticDiagram_tCore_iff_runnerCount`,
  `Papers.arxiv_2212_07343.transpose_tCore_eq_self_iff_runnerCount`:
  Ayyer–Kumari characterization of $z$-asymmetric, orthogonal, symplectic, and self-conjugate
  $t$-cores via runner counts (Lemma 4.3).
- `Papers.arxiv_2212_07343.durfee_tCore_eq_sum_runnerCount_sub`,
  `Papers.arxiv_2212_07343.durfee_tCore_eq_sum_orthogonal`,
  `Papers.arxiv_2212_07343.durfee_tCore_eq_sum_symplectic`,
  `Papers.arxiv_2212_07343.durfee_tCore_eq_sum_selfConjugate`:
  Durfee rank formulas for orthogonal, symplectic, and self-conjugate $t$-cores (Lemma 4.4).
- `Papers.arxiv_2212_07343.quotient_diff_index_eq`,
  `Papers.arxiv_2212_07343.quotient_diff_index_exists`,
  `Papers.arxiv_2212_07343.quotient_sum_index_eq`,
  `Papers.arxiv_2212_07343.quotient_sum_index_exists`,
  `Papers.arxiv_2212_07343.counterexample_lem_phi_sum_printed_bot`,
  `Papers.arxiv_2212_07343.counterexample_lem_phi_sum_printed_nonempty`:
  Jacobi–Trudi index-to-quotient identities (Lemma 4.9) and explicit counterexamples to the
  spurious $+1$ summand in the printed sum identity.

## Source correspondence

Source file: `main.tex` (`arXiv:2212.07343v3`)

- Lemma 2.1 `\label{Lem_tilable}` (`main.tex:416–439`).
- Lemma 4.1 `\label{Lem_reverse}` (`main.tex:863–877`).
- Corollary 4.2 `\label{Cor_reverse}` (`main.tex:880–883`).
- Lemma 4.3 `\label{Lem_AK_orth}`, `\label{Eq_m_conditions}` (`main.tex:888–898`).
- Lemma 4.4 `\label{Eq_o-rk}`, `\label{Eq_so-rk}` (`main.tex:901–916`).
- Lemma 4.9 `\label{Lem_phi}` (`main.tex:1083–1112`).

See `Papers/arxiv_2212_07343/README.md` (`## Formalization Notes`, Note 2) for Lemma 4.9
(`main.tex:1097`), where the printed term `- 2n + 1` includes a spurious `+ 1` summand.
-/

public section

namespace Papers.arxiv_2212_07343

open scoped BigOperators Finset
open YoungDiagram

/-! ### 1. Lemma 2.1: Ribbon Tileability and Runner-Count Invariance -/

/-- **Lemma 2.1**: for `1 ≤ t`, a skew shape `lam / mu` is $t$-ribbon
tileable if and only if `lam` and `mu` have the same $t$-core and `mu.macdonaldQuot t r ≤
lam.macdonaldQuot t r` for every `r < t`. -/
theorem isRibbonTileable_iff_tCore_and_quotient {t : ℕ} (ht : 1 ≤ t) (lam mu : YoungDiagram) :
    lam.IsRibbonTileable t mu ↔
      lam.macdonaldCore t = mu.macdonaldCore t ∧
        ∀ r < t, mu.macdonaldQuot t r ≤ lam.macdonaldQuot t r :=
  isRibbonTileable_iff ht

/-- Straight-shape specialization of Lemma 2.1: `lam` is $t$-ribbon
tileable (`lam.IsRibbonTileable t ⊥`) if and only if `lam` has empty $t$-core. -/
theorem isRibbonTileable_bot_iff_tCore_eq_bot {t : ℕ} (ht : 1 ≤ t) (lam : YoungDiagram) :
    lam.IsRibbonTileable t ⊥ ↔ lam.macdonaldCore t = ⊥ := by
  rw [isRibbonTileable_iff_tCore_and_quotient ht, macdonaldCore_bot]
  simp [macdonaldQuot_bot, bot_le]

private theorem runnerCount_eq_of_isRimHook {t : ℕ} {mu nu : YoungDiagram}
    (h : IsRimHook mu nu) (hcard : mu.card = nu.card + t) {N : ℕ} (hN : mu.colLen 0 ≤ N)
    (r : ℕ) : mu.runnerCount t N r = nu.runnerCount t N r := by
  obtain ⟨a, b, _, hab⟩ := h.exists_rimHookRows_eq_Icc
  have hbr : b < N := (h.lt_colLen_of_rimHookRows_eq_Icc hab).trans_le hN
  have hcyc := h.update_betaNumber_eq_comp_cycleIcc hab hbr (r := N)
  have hsub : mu.card - nu.card = t := by omega
  rw [hsub] at hcyc
  have : NeZero N := ⟨by omega⟩
  let τ : Equiv.Perm (Fin N) :=
    Fin.cycleIcc ⟨a, (h.le_of_rimHookRows_eq_Icc hab).trans_lt hbr⟩ ⟨b, hbr⟩
  have hmod (i : Fin N) : mu.betaNumber N (τ i) % t = nu.betaNumber N i % t := by
    have hi := congrFun hcyc i
    dsimp only [Function.comp_apply] at hi
    by_cases hib : i = ⟨b, hbr⟩
    · subst hib; rw [Function.update_self] at hi; rw [← hi, Nat.add_mod_right]
    · rw [Function.update_of_ne hib] at hi; rw [← hi]
  rw [runnerCount_def, runnerCount_def]
  refine Finset.card_bij
    (fun i hi ↦ (τ.symm ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩ : ℕ))
    (fun i hi ↦ ?_) (fun _ _ _ _ heq ↦ congrArg Fin.val (τ.symm.injective (Fin.ext heq)))
    (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    have hm := hmod (τ.symm ⟨i, hi.1⟩)
    rw [show (τ (τ.symm ⟨i, hi.1⟩) : ℕ) = i from congrArg Fin.val (τ.apply_symm_apply _)] at hm
    exact ⟨Fin.isLt _, hm.symm.trans hi.2⟩
  · have hj' := Finset.mem_filter.mp hj
    have hjN : j < N := Finset.mem_range.mp hj'.1
    exact ⟨(τ ⟨j, hjN⟩ : ℕ), Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Fin.isLt _), (hmod ⟨j, hjN⟩).trans hj'.2⟩,
      congrArg Fin.val (Equiv.symm_apply_apply τ ⟨j, hjN⟩)⟩

/-- Remark after Lemma 2.1 (`main.tex:438–439`): for any `t : ℕ` and any `N` (of arbitrary
residue modulo `t`) satisfying `lam.colLen 0 ≤ N`, if `lam / mu` is $t$-ribbon tileable then
`lam` and `mu` have identical runner counts `runnerCount t N r` for every `r`. -/
theorem runnerCount_eq_of_isRibbonTileable {t : ℕ} {lam mu : YoungDiagram}
    (h : lam.IsRibbonTileable t mu) {N : ℕ} (hN : lam.colLen 0 ≤ N) (r : ℕ) :
    lam.runnerCount t N r = mu.runnerCount t N r := by
  obtain ⟨D⟩ := h
  have hseq : ∀ k : ℕ, (hk : k ≤ D.length) →
      (D.seq ⟨k, Nat.lt_succ_of_le hk⟩).runnerCount t N r = mu.runnerCount t N r := by
    intro k; induction k with
    | zero =>
      intro _
      have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le D.length)⟩ : Fin (D.length + 1)) = 0 := rfl
      rw [h0, D.seq_zero]
    | succ k ih =>
      intro hk; let kf : Fin D.length := ⟨k, hk⟩
      have hcol : (D.seq kf.succ).colLen 0 ≤ N :=
        (colLen_le_of_le (D.le_seq_and_seq_le kf.succ).2 0).trans hN
      exact (runnerCount_eq_of_isRimHook (D.step_isRimHook kf) (D.step_card kf) hcol r).trans
        (ih (by omega))
  have hlast := hseq D.length le_rfl
  change (D.seq (Fin.last D.length)).runnerCount t N r = mu.runnerCount t N r at hlast
  rwa [D.seq_last] at hlast

/-! ### 2. Lemma 4.1 and Corollary 4.2: Conjugate Duality -/

/-- **Lemma 4.1** (`\label{Lem_reverse}`, complement-reversal part): for `lam.colLen 0 ≤ n * t`
and `lam.rowLen 0 ≤ m * t`, the beta-set of `lam` with `n * t` beads and the $180^\circ$-rotated
complement of the beta-set of `lam.transpose` with `m * t` beads are disjoint and partition
`Finset.range ((n + m) * t)`. -/
theorem betaSet_complement_reversal (lam : YoungDiagram) {t n m : ℕ}
    (hn : lam.colLen 0 ≤ n * t) (hm : lam.rowLen 0 ≤ m * t) :
    Disjoint ((Finset.range (n * t)).image (lam.betaNumber (n * t)))
        ((Finset.range (m * t)).image fun j ↦
          (n + m) * t - 1 - lam.transpose.betaNumber (m * t) j) ∧
      (Finset.range (n * t)).image (lam.betaNumber (n * t)) ∪
          ((Finset.range (m * t)).image fun j ↦
            (n + m) * t - 1 - lam.transpose.betaNumber (m * t) j) =
        Finset.range ((n + m) * t) := by
  rw [show (n + m) * t = n * t + m * t by ring]
  exact ⟨disjoint_image_betaNumber_image_sub_transpose hn,
    image_betaNumber_union_image_sub_transpose hn hm⟩

/-- **Lemma 4.1** (`\label{Lem_reverse}`, runner-count identity): for `1 ≤ t`,
`lam.colLen 0 ≤ n * t`, `lam.rowLen 0 ≤ m * t`, and `r < t`,
`lam.runnerCount t (n * t) r + lam.transpose.runnerCount t (m * t) (t - 1 - r) = n + m`. -/
theorem runnerCount_add_runnerCount_transpose {t : ℕ} (ht : 1 ≤ t) (lam : YoungDiagram) {n m : ℕ}
    (hn : lam.colLen 0 ≤ n * t) (hm : lam.rowLen 0 ≤ m * t) {r : ℕ} (hr : r < t) :
    lam.runnerCount t (n * t) r + lam.transpose.runnerCount t (m * t) (t - 1 - r) = n + m :=
  runnerCount_add_transpose ht hn hm hr

/-- **Corollary 4.2**: for `1 ≤ t`, `lam.transpose.macdonaldCore t =
(lam.macdonaldCore t).transpose` and `lam.transpose.macdonaldQuot t r =
(lam.macdonaldQuot t (t - 1 - r)).transpose` for every `r < t`. -/
theorem tCore_transpose_and_macdonaldQuot_transpose {t : ℕ} (ht : 1 ≤ t) (lam : YoungDiagram) :
    lam.transpose.macdonaldCore t = (lam.macdonaldCore t).transpose ∧
      ∀ r < t, lam.transpose.macdonaldQuot t r = (lam.macdonaldQuot t (t - 1 - r)).transpose :=
  ⟨macdonaldCore_transpose t lam, fun _ hr ↦ macdonaldQuot_transpose ht lam hr⟩

/-! ### 3. Frobenius Top/Bottom Characterization of $t$-Cores and Lemma 4.3 -/

private lemma nat_div_add {a b t : ℕ} (ht : 1 ≤ t) (ha : a < t) : (b * t + a) / t = b := by
  rw [add_comm, mul_comm, Nat.add_mul_div_left a b ht, Nat.div_eq_of_lt ha, zero_add]

private lemma nat_mod_add {a b t : ℕ} (ha : a < t) : (b * t + a) % t = a := by
  rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

private lemma int_emod_natCast {a t : ℕ} (ha : a < t) : ((a : ℤ)).emod (t : ℤ) = (a : ℤ) :=
  Int.emod_eq_of_lt (Int.natCast_nonneg a) (by omega)

private theorem mem_image_beta_iff_of_isCore {t : ℕ} (ht : 1 ≤ t) {c : YoungDiagram}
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
    have hk : k < m := (Nat.sub_le (m - 1) q).trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt hlt)
      zero_lt_one)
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

private theorem mem_frobeniusTop_iff_lt_rc {t : ℕ} (ht : 1 ≤ t) {c : YoungDiagram}
    (hc : c.IsCore t) {n : ℕ} (hN : c.colLen 0 ≤ n * t) (a : ℕ) :
    a ∈ c.frobeniusTop ↔ n + a / t < c.runnerCount t (n * t) (a % t) := by
  have hadd : a ∈ c.frobeniusTop ↔
      n * t + a ∈ (Finset.range (n * t)).image (c.betaNumber (n * t)) := by
    constructor
    · intro ha; obtain ⟨i, hi, rfl⟩ := mem_frobeniusTop_iff.mp ha
      have hmem : (i, i) ∈ c := lt_durfee_iff.mp hi
      have hiN : i < n * t := (lt_colLen_zero_of_mem hmem).trans_le hN
      have hi_row : i + 1 ≤ c.rowLen i := mem_iff_lt_rowLen.mp hmem
      refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hiN, ?_⟩
      rw [betaNumber_def, frobeniusArm_eq_rowLen_sub]; omega
    · intro hmem; obtain ⟨i, hi, hbi⟩ := Finset.mem_image.mp hmem
      have hiN : i < n * t := Finset.mem_range.mp hi; rw [betaNumber_def] at hbi
      have hdur : i < c.durfee := lt_durfee_iff.mpr (mem_iff_lt_rowLen.mpr (by omega))
      refine mem_frobeniusTop_iff.mpr ⟨i, hdur, ?_⟩
      rw [frobeniusArm_eq_rowLen_sub]; omega
  have h1 : (n * t + a) / t = n + a / t := by
    rw [add_comm, mul_comm, Nat.add_mul_div_left a n ht, add_comm]
  have h2 : (n * t + a) % t = a % t := by rw [add_comm, mul_comm, Nat.add_mul_mod_self_left]
  rw [hadd, mem_image_beta_iff_of_isCore ht hc hN, h1, h2]

private theorem frobeniusLeg_lt_of_colLen_le {c : YoungDiagram} {N b : ℕ}
    (hN : c.colLen 0 ≤ N) (hb : b ∈ c.frobeniusBot) : b < N := by
  obtain ⟨i, hi, rfl⟩ := mem_frobeniusBot_iff.mp hb
  have hmem : (i, i) ∈ c := lt_durfee_iff.mp hi
  have hcol0 : i < c.colLen 0 := lt_colLen_zero_of_mem hmem
  have hcol : c.colLen i ≤ c.colLen 0 := c.colLen_anti 0 i i.zero_le
  rw [frobeniusLeg_eq_colLen_sub]; omega

private theorem mem_frobeniusBot_iff_rc_le {t : ℕ} (ht : 1 ≤ t) {c : YoungDiagram}
    (hc : c.IsCore t) {n : ℕ} (hN : c.colLen 0 ≤ n * t) (b : ℕ) :
    b ∈ c.frobeniusBot ↔ b < n * t ∧ c.runnerCount t (n * t) (t - 1 - b % t) ≤ n - 1 - b / t := by
  let M := max (c.rowLen 0) 1
  have hM : c.rowLen 0 ≤ M := le_max_left _ _
  have hunion := image_betaNumber_union_image_sub_transpose hN hM
  have hdisj := disjoint_image_betaNumber_image_sub_transpose (M := M) hN
  have hbot : b ∈ c.frobeniusBot ↔
      b < n * t ∧ n * t - 1 - b ∉ (Finset.range (n * t)).image (c.betaNumber (n * t)) := by
    constructor
    · intro hb; refine ⟨frobeniusLeg_lt_of_colLen_le hN hb, ?_⟩
      obtain ⟨j, hj, rfl⟩ := mem_frobeniusBot_iff.mp hb
      have hmem : (j, j) ∈ c := lt_durfee_iff.mp hj
      have hcol : j + 1 ≤ c.colLen j := mem_iff_lt_colLen.mp hmem
      have hj_row : j < c.rowLen 0 :=
        (Nat.lt_of_lt_of_le (mem_iff_lt_rowLen.mp hmem) (c.rowLen_anti 0 j j.zero_le))
      have hjM : j < M := hj_row.trans_le hM
      have hcol0 : c.colLen j ≤ c.colLen 0 := c.colLen_anti 0 j j.zero_le
      have hval : n * t - 1 - c.frobeniusLeg j =
          n * t + M - 1 - c.transpose.betaNumber M j := by
        rw [frobeniusLeg_eq_colLen_sub, betaNumber_def, rowLen_transpose]; omega
      rw [hval]
      exact fun hm ↦ Finset.disjoint_left.mp hdisj hm
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hjM))
    · rintro ⟨hbN, hnot⟩
      have hmem : n * t - 1 - b ∈ Finset.range (n * t + M) := Finset.mem_range.mpr (by omega)
      rw [← hunion, Finset.mem_union] at hmem
      obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp (hmem.resolve_left hnot)
      have hjM : j < M := Finset.mem_range.mp hj
      rw [betaNumber_def, rowLen_transpose] at hj_eq
      have hcol0 : c.colLen j ≤ c.colLen 0 := c.colLen_anti 0 j j.zero_le
      refine mem_frobeniusBot_iff.mpr
        ⟨j, lt_durfee_iff.mpr (mem_iff_lt_colLen.mpr (by omega)), ?_⟩
      rw [frobeniusLeg_eq_colLen_sub]; omega
  rw [hbot, mem_image_beta_iff_of_isCore ht hc hN, not_lt]
  refine and_congr_right fun hb ↦ ?_
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun hn0 ↦ by subst hn0; simp at hb
  have hbm : b % t < t := Nat.mod_lt b ht
  have hbq : b / t < n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hb)
  have hdm : t * (b / t) + b % t = b := Nat.div_add_mod b t
  have hnt : n * t - 1 - b = (n - 1 - b / t) * t + (t - 1 - b % t) := by
    have hm1 : (n - 1 - b / t) * t + (b / t) * t = (n - 1) * t := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hm2 : (n - 1) * t + t = n * t := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn1]
    calc n * t - 1 - b
        = (n - 1) * t + t - 1 - (t * (b / t) + b % t) := by rw [hm2, hdm]
      _ = (n - 1 - b / t) * t + (b / t) * t + t - 1 - (t * (b / t) + b % t) := by rw [hm1]
      _ = (n - 1 - b / t) * t + (t - 1 - b % t) := by rw [mul_comm t (b / t)]; omega
  rw [hnt, nat_div_add ht (by omega), nat_mod_add (by omega)]

private theorem isFrobeniusAsymmetric_iff_top_bot {z : ℤ} {c : YoungDiagram} :
    c.IsFrobeniusAsymmetric z ↔
      (∀ a ∈ c.frobeniusTop, 0 ≤ (a : ℤ) + z ∧ ((a : ℤ) + z).toNat ∈ c.frobeniusBot) ∧
      (∀ b ∈ c.frobeniusBot, z ≤ (b : ℤ) ∧ ((b : ℤ) - z).toNat ∈ c.frobeniusTop) := by
  constructor
  · intro h; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨i, hi, rfl⟩ := mem_frobeniusTop_iff.mp ha
      have _ := h i hi; exact ⟨by omega, mem_frobeniusBot_iff.mpr ⟨i, hi, by omega⟩⟩
    · obtain ⟨i, hi, rfl⟩ := mem_frobeniusBot_iff.mp hb
      have _ := h i hi; exact ⟨by omega, mem_frobeniusTop_iff.mpr ⟨i, hi, by omega⟩⟩
  · rintro ⟨hf, hb⟩; rw [isFrobeniusAsymmetric_def]
    let d := c.durfee; let f : ℕ → ℕ := fun i ↦ ((c.frobeniusArm i : ℤ) + z).toNat
    have hnn : ∀ i < d, 0 ≤ (c.frobeniusArm i : ℤ) + z := fun i hi ↦
      (hf _ (mem_frobeniusTop_iff.mpr ⟨i, hi, rfl⟩)).1
    have hstep : ∀ i < d, f i = c.frobeniusLeg i := by
      intro i; induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hid
        obtain ⟨j, hj, hj_eq⟩ := mem_frobeniusBot_iff.mp
          (hf _ (mem_frobeniusTop_iff.mpr ⟨i, hid, rfl⟩)).2
        have hge : i ≤ j := by
          by_contra hlt; have hji : j < i := Nat.not_le.mp hlt
          have hfj := ih j hji (hji.trans hid)
          have _ := frobeniusArm_lt_frobeniusArm hji hid
          have _ := hnn i hid; have _ := hnn j (hji.trans hid); dsimp [f] at hfj ⊢; omega
        have hle : j ≤ i := by
          by_contra hlt; have hij : i < j := Nat.not_le.mp hlt
          have hbi := hb _ (mem_frobeniusBot_iff.mpr ⟨i, hid, rfl⟩)
          obtain ⟨k, hk, hk_eq⟩ := mem_frobeniusTop_iff.mp hbi.2; have _ := hbi.1
          have hki : i ≤ k := Nat.not_lt.mp fun hki ↦ by
            have hfk := ih k hki (hki.trans hid); have _ := frobeniusLeg_lt_frobeniusLeg hki hid
            dsimp [f] at hfk; omega
          have _ := frobeniusLeg_lt_frobeniusLeg hij hj
          rcases eq_or_lt_of_le hki with rfl | hik
          · dsimp [f] at *; omega
          · have _ := frobeniusArm_lt_frobeniusArm hik hk
            have _ := hnn k hk; have _ := hnn i hid; dsimp [f] at *; omega
        obtain rfl : i = j := le_antisymm hge hle; exact hj_eq.symm
    intro i hi; have _ := hstep i hi; have _ := hnn i hi; dsimp [f] at *; omega

private lemma mod_negOne_eq {t r : ℕ} (hr1 : 1 ≤ r) (hrt : r < t) :
    ((t : ℤ) - (r : ℤ) - (-1 : ℤ) - 1).emod (t : ℤ) = ((t - r : ℕ) : ℤ) := by
  rw [show (t : ℤ) - (r : ℤ) - (-1 : ℤ) - 1 = ((t - r : ℕ) : ℤ) by omega]
  exact int_emod_natCast (by omega)

private lemma mod_nonneg_eq {t r : ℕ} {z : ℤ} (hz0 : 0 ≤ z) (hrz : (r : ℤ) + z ≤ (t : ℤ) - 1) :
    ((t : ℤ) - (r : ℤ) - z - 1).emod (t : ℤ) = ((t - 1 - r - z.toNat : ℕ) : ℤ) := by
  rw [show (t : ℤ) - (r : ℤ) - z - 1 = ((t - 1 - r - z.toNat : ℕ) : ℤ) by omega]
  exact int_emod_natCast (by omega)

private lemma mod_zero_negOne (t : ℕ) :
    ((t : ℤ) - ((0 : ℕ) : ℤ) - (-1 : ℤ) - 1).emod (t : ℤ) = 0 := by
  rw [show (t : ℤ) - ((0 : ℕ) : ℤ) - (-1 : ℤ) - 1 = (t : ℤ) by simp]; exact Int.emod_self

private lemma mod_self_negOne (t : ℕ) :
    ((t : ℤ) - (t : ℤ) - (-1 : ℤ) - 1).emod (t : ℤ) = 0 := by
  rw [show (t : ℤ) - (t : ℤ) - (-1 : ℤ) - 1 = 0 by ring]; exact Int.zero_emod (t : ℤ)

private theorem isFrobeniusAsymmetric_of_rc {t : ℕ} (ht : 1 ≤ t) {c : YoungDiagram}
    (hc : c.IsCore t) {n : ℕ} (hN : c.colLen 0 ≤ n * t) {z : ℤ}
    (hz1 : -1 ≤ z) (hzt : z ≤ (t : ℤ) - 1)
    (h1 : ∀ r : ℕ, (r : ℤ) ≤ (t : ℤ) - z - 1 →
      c.runnerCount t (n * t) (r % t) +
        c.runnerCount t (n * t) (((t : ℤ) - (r : ℤ) - z - 1).emod (t : ℤ)).toNat = 2 * n)
    (h2 : ∀ r : ℕ, (t : ℤ) - z ≤ (r : ℤ) → r < t → c.runnerCount t (n * t) r = n) :
    c.IsFrobeniusAsymmetric z := by
  have hz_case : z = -1 ∨ 0 ≤ z := by omega
  have hm0_neg1 : z = -1 → c.runnerCount t (n * t) 0 = n := fun h ↦ by
    subst h; have h0 := h1 0 (by omega)
    rw [Nat.zero_mod, mod_zero_negOne, Int.toNat_zero] at h0; omega
  rw [isFrobeniusAsymmetric_iff_top_bot]
  constructor
  · intro a ha; rw [mem_frobeniusTop_iff_lt_rc ht hc hN] at ha
    set r := a % t; set u := a / t
    have ha_dm := Nat.div_add_mod a t; have hr_lt : r < t := Nat.mod_lt a ht
    have ha_cast : (a : ℤ) = (u : ℤ) * (t : ℤ) + (r : ℤ) := by
      have : u * t + r = a := by rw [mul_comm]; exact ha_dm
      exact_mod_cast this.symm
    have hmr_gt : n < c.runnerCount t (n * t) r :=
      Nat.lt_of_le_of_lt (Nat.le_add_right n u) ha
    have hr_bd : (r : ℤ) ≤ (t : ℤ) - z - 1 := by
      by_contra hgt; have := h2 r (by omega) hr_lt; omega
    have hnn : 0 ≤ (a : ℤ) + z := by
      rcases hz_case with rfl | hz0
      · by_cases ha0 : a = 0
        · exfalso; have := hm0_neg1 rfl
          have hr0 : r = 0 := by simp [r, ha0]
          rw [hr0] at hmr_gt; omega
        · omega
      · omega
    refine ⟨hnn, ?_⟩; rw [mem_frobeniusBot_iff_rc_le ht hc hN]
    have hpair := h1 r hr_bd; rw [Nat.mod_eq_of_lt hr_lt] at hpair
    have hu_lt : u < n := by
      have hsub : n + u ≤ 2 * n - 1 := by
        have hm_le := Nat.le_trans (Nat.le_add_right (c.runnerCount t (n * t) r) _) hpair.le
        omega
      omega
    rcases hz_case with rfl | hz0
    · by_cases hr0 : r = 0
      · exfalso; have := hm0_neg1 rfl; rw [hr0] at hmr_gt; omega
      · rw [mod_negOne_eq (Nat.pos_of_ne_zero hr0) hr_lt, Int.toNat_natCast] at hpair
        have hb_val : ((a : ℤ) + -1).toNat = u * t + (r - 1) := by omega
        have hb_lt : ((a : ℤ) + -1).toNat < n * t := by
          calc ((a : ℤ) + -1).toNat = u * t + (r - 1) := hb_val
            _ < u * t + t := by omega
            _ = (u + 1) * t := by ring
            _ ≤ n * t := Nat.mul_le_mul_right t hu_lt
        rw [hb_val, nat_div_add ht (by omega), nat_mod_add (by omega)]
        have htr : t - 1 - (r - 1) = t - r := by omega
        rw [htr]; exact ⟨hb_val ▸ hb_lt, by omega⟩
    · have hrz : r + z.toNat < t := by omega
      rw [mod_nonneg_eq hz0 (by omega), Int.toNat_natCast] at hpair
      have hb_val : ((a : ℤ) + z).toNat = u * t + (r + z.toNat) := by omega
      have hb_lt : ((a : ℤ) + z).toNat < n * t := by
        calc ((a : ℤ) + z).toNat = u * t + (r + z.toNat) := hb_val
          _ < u * t + t := by omega
          _ = (u + 1) * t := by ring
          _ ≤ n * t := Nat.mul_le_mul_right t hu_lt
      rw [hb_val, nat_div_add ht hrz, nat_mod_add hrz]
      have htr : t - 1 - (r + z.toNat) = t - 1 - r - z.toNat := by omega
      rw [htr]; exact ⟨hb_val ▸ hb_lt, by omega⟩
  · intro b hb; rw [mem_frobeniusBot_iff_rc_le ht hc hN] at hb
    rcases hb with ⟨hb_lt, hle_m⟩
    set s := b % t; set u := b / t
    have hs_lt : s < t := Nat.mod_lt b ht; have hdm := Nat.div_add_mod b t
    have hu_lt : u < n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hb_lt)
    have hb_cast : (b : ℤ) = (u : ℤ) * (t : ℤ) + (s : ℤ) := by
      have : u * t + s = b := by rw [mul_comm]; exact hdm
      exact_mod_cast this.symm
    have hms_lt : c.runnerCount t (n * t) (t - 1 - s) < n :=
      (hle_m.trans (Nat.sub_le (n - 1) u)).trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt hu_lt)
        zero_lt_one)
    have hcomp_bd : (t - 1 - s : ℤ) ≤ (t : ℤ) - z - 1 := by
      by_contra hgt; have := h2 (t - 1 - s) (by omega) (by omega); omega
    have hz_le : z ≤ (b : ℤ) := by
      rcases hz_case with rfl | hz0
      · omega
      · have hs_ge : z.toNat ≤ s := by omega
        omega
    refine ⟨hz_le, ?_⟩; rw [mem_frobeniusTop_iff_lt_rc ht hc hN]
    rcases hz_case with rfl | hz0
    · by_cases hs1 : s = t - 1
      · exfalso; have := hm0_neg1 rfl
        have hts0 : t - 1 - s = 0 := by omega
        rw [hts0] at hms_lt; omega
      · let r := s + 1; have hr_lt : r < t := by omega
        have hpair := h1 r (by omega)
        rw [Nat.mod_eq_of_lt hr_lt, mod_negOne_eq (by omega) hr_lt,
          show t - r = t - 1 - s by omega, Int.toNat_natCast] at hpair
        have ha_val : ((b : ℤ) - (-1 : ℤ)).toNat = u * t + r := by omega
        rw [ha_val, nat_div_add ht hr_lt, nat_mod_add hr_lt]; omega
    · let r := s - z.toNat
      have hz_s : z.toNat ≤ s := by omega
      have hr_lt : r < t := by omega
      have hpair := h1 r (by omega)
      rw [Nat.mod_eq_of_lt hr_lt, mod_nonneg_eq hz0 (by omega),
        show t - 1 - r - z.toNat = t - 1 - s by omega, Int.toNat_natCast] at hpair
      have ha_val : ((b : ℤ) - z).toNat = u * t + r := by omega
      rw [ha_val, nat_div_add ht hr_lt, nat_mod_add hr_lt]; omega

private theorem rc_of_isFrobeniusAsymmetric {t : ℕ} (ht : 1 ≤ t) {c : YoungDiagram}
    (hc : c.IsCore t) {n : ℕ} (hN : c.colLen 0 ≤ n * t) {z : ℤ}
    (hz1 : -1 ≤ z) (hzt : z ≤ (t : ℤ) - 1) (hasym : c.IsFrobeniusAsymmetric z) :
    (∀ r : ℕ, (r : ℤ) ≤ (t : ℤ) - z - 1 →
      c.runnerCount t (n * t) (r % t) +
        c.runnerCount t (n * t) (((t : ℤ) - (r : ℤ) - z - 1).emod (t : ℤ)).toNat = 2 * n) ∧
    (∀ r : ℕ, (t : ℤ) - z ≤ (r : ℤ) → r < t → c.runnerCount t (n * t) r = n) := by
  have hz_case : z = -1 ∨ 0 ≤ z := by omega
  have hiff := isFrobeniusAsymmetric_iff_top_bot.mp hasym
  let m : ℕ → ℕ := fun r ↦ c.runnerCount t (n * t) r
  have hm_top (r : ℕ) (hr : r < t) (u : ℕ) : u * t + r ∈ c.frobeniusTop ↔ n + u < m r := by
    rw [mem_frobeniusTop_iff_lt_rc ht hc hN, nat_div_add ht hr, nat_mod_add hr]
  have hm_bot (s : ℕ) (hs : s < t) {u : ℕ} (hu : u < n) :
      u * t + s ∈ c.frobeniusBot ↔ m (t - 1 - s) ≤ n - 1 - u := by
    rw [mem_frobeniusBot_iff_rc_le ht hc hN, nat_div_add ht hs, nat_mod_add hs]
    exact and_iff_right (by calc u * t + s < (u + 1) * t := by nlinarith
      _ ≤ n * t := Nat.mul_le_mul_right t hu)
  have htail : ∀ s : ℕ, (t : ℤ) - z ≤ (s : ℤ) → s < t → n ≤ m s := fun s hs_ge hs_lt ↦ by
    by_contra hlt; have hms_lt : m s < n := Nat.not_le.mp hlt
    have hmem_bot : 0 * t + (t - 1 - s) ∈ c.frobeniusBot := by
      rw [hm_bot (t - 1 - s) (by omega) (by omega), show t - 1 - (t - 1 - s) = s by omega]; omega
    have := (hiff.2 _ hmem_bot).1; omega
  have hm0_eq : z = -1 → m 0 = n := by
    rintro rfl
    have hm0_le : m 0 ≤ n := by
      by_contra hgt; have := (hiff.1 _ ((hm_top 0 ht 0).mpr (by omega))).1; omega
    have hm0_ge : n ≤ m 0 := by
      by_contra hlt; have hm0_lt : m 0 < n := Nat.not_le.mp hlt
      have hmem_bot : 0 * t + (t - 1) ∈ c.frobeniusBot := by
        rw [hm_bot (t - 1) (by omega) (by omega), show t - 1 - (t - 1) = 0 by omega]; omega
      have htop_mem := (hiff.2 _ hmem_bot).2
      rw [show ((0 * t + (t - 1) : ℕ) : ℤ) - (-1 : ℤ) = ((1 * t + 0 : ℕ) : ℤ) by omega,
        Int.toNat_natCast, hm_top 0 ht 1] at htop_mem; omega
    omega
  have hpair_le : ∀ r s : ℕ, r < t → (r : ℤ) + z ≥ 0 → (r : ℤ) + z < t →
      s = t - 1 - (r + z).toNat → m r > n → m r + m s ≤ 2 * n := by
    intro r s hr_lt hz0 hzt' hs hmr
    have hbot_0 : 0 * t + (r + z).toNat ∈ c.frobeniusBot := by
      have hb := (hiff.1 _ ((hm_top r hr_lt 0).mpr (by omega))).2
      rwa [show ((0 * t + r : ℕ) : ℤ) + z = ((0 * t + (r + z).toNat : ℕ) : ℤ) by omega,
        Int.toNat_natCast] at hb
    have hb_lt0 := frobeniusLeg_lt_of_colLen_le hN hbot_0
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun hn0 ↦ by subst hn0; simp at hb_lt0
    have hstep : ∀ u < m r - n, u < n ∧ m s ≤ n - 1 - u := by
      intro u hu; have hb := (hiff.1 _ ((hm_top r hr_lt u).mpr (by omega))).2
      have hmem_b : u * t + (r + z).toNat ∈ c.frobeniusBot := by
        rwa [show ((u * t + r : ℕ) : ℤ) + z = ((u * t + (r + z).toNat : ℕ) : ℤ) by omega,
          Int.toNat_natCast] at hb
      have hb_lt := frobeniusLeg_lt_of_colLen_le hN hmem_b
      have hdiv_lt : u < n := Nat.lt_of_mul_lt_mul_right (by omega : u * t < n * t)
      rw [hm_bot (r + z).toNat (by omega) hdiv_lt, ← hs] at hmem_b
      exact ⟨hdiv_lt, hmem_b⟩
    have hres := hstep (m r - n - 1) (by omega)
    omega
  have hpair_ge : ∀ r s : ℕ, r < t → (r : ℤ) + z ≥ 0 → (r : ℤ) + z < t →
      s = t - 1 - (r + z).toNat → m s < n → 2 * n ≤ m r + m s := by
    intro r s hr_lt hz0 hzt' hs hms
    have hstep : ∀ u < n - m s, n + u < m r := by
      intro u hu
      have hmem_b : u * t + (r + z).toNat ∈ c.frobeniusBot := by
        rw [hm_bot (r + z).toNat (by omega) (by omega), ← hs]; omega
      have ht_u := (hiff.2 _ hmem_b).2
      rw [show ((u * t + (r + z).toNat : ℕ) : ℤ) - z = ((u * t + r : ℕ) : ℤ) by omega,
        Int.toNat_natCast, hm_top r hr_lt u] at ht_u; exact ht_u
    have hres := hstep (n - m s - 1) (by omega); omega
  have hpair_eq : ∀ r s : ℕ, r < t → s < t → (r : ℤ) + z ≥ 0 → (r : ℤ) + z < t →
      s = t - 1 - (r + z).toNat → m r + m s = 2 * n := by
    intro r s hr_lt hs_lt hz0 hzt' hs
    have hsz0 : (s : ℤ) + z ≥ 0 := by omega
    have hszt' : (s : ℤ) + z < t := by omega
    have hr_symm : r = t - 1 - (s + z).toNat := by omega
    rcases lt_trichotomy (m r) n with hlt | heq | hgt
    · have := hpair_ge s r hs_lt hsz0 hszt' hr_symm hlt
      have := hpair_le s r hs_lt hsz0 hszt' hr_symm (by omega); omega
    · have hle : m s ≤ n := by
        by_contra hlt'; have := hpair_le s r hs_lt hsz0 hszt' hr_symm (Nat.not_le.mp hlt'); omega
      have hge : n ≤ m s := by
        by_contra hlt'; have := hpair_ge r s hr_lt hz0 hzt' hs (Nat.not_le.mp hlt'); omega
      omega
    · have := hpair_le r s hr_lt hz0 hzt' hs hgt
      have := hpair_ge r s hr_lt hz0 hzt' hs (by omega); omega
  have hfirst : ∀ r : ℕ, (r : ℤ) ≤ (t : ℤ) - z - 1 →
      m (r % t) + m (((t : ℤ) - (r : ℤ) - z - 1).emod (t : ℤ)).toNat = 2 * n := by
    intro r hr_bd
    rcases hz_case with rfl | hz0
    · by_cases hr0 : r = 0
      · subst hr0; have hm0 := hm0_eq rfl
        rw [Nat.zero_mod, mod_zero_negOne, Int.toNat_zero]; omega
      · by_cases hrt : r = t
        · subst hrt; have hm0 := hm0_eq rfl
          rw [Nat.mod_self, mod_self_negOne, Int.toNat_zero]; omega
        · have hr_lt : r < t := by omega
          rw [Nat.mod_eq_of_lt hr_lt, mod_negOne_eq (Nat.pos_of_ne_zero hr0) hr_lt,
            Int.toNat_natCast]
          exact hpair_eq r (t - r) hr_lt (by omega) (by omega) (by omega) (by omega)
    · have hr_lt : r < t := by omega
      rw [Nat.mod_eq_of_lt hr_lt, mod_nonneg_eq hz0 (by omega), Int.toNat_natCast]
      exact hpair_eq r (t - 1 - r - z.toNat) hr_lt (by omega) (by omega) (by omega) (by omega)
  refine ⟨hfirst, fun r hr_ge hr_lt ↦ ?_⟩
  rcases hz_case with rfl | hz0
  · exfalso; omega
  · have hsum_all := sum_runnerCount ht c (n * t)
    let k := t - z.toNat; have hk_le : k ≤ t := by omega
    have hsplit := (Finset.sum_range_add_sum_Ico m hk_le).symm
    have hsum_k : ∑ s ∈ Finset.range k, m s = k * n := by
      have hdbl : 2 * ∑ s ∈ Finset.range k, m s = 2 * (k * n) := by
        calc 2 * ∑ s ∈ Finset.range k, m s
            = (∑ s ∈ Finset.range k, m s) + ∑ s ∈ Finset.range k, m (k - 1 - s) := by
              rw [Finset.sum_range_reflect, two_mul]
          _ = ∑ s ∈ Finset.range k, (m s + m (k - 1 - s)) := by rw [Finset.sum_add_distrib]
          _ = ∑ _ ∈ Finset.range k, (2 * n) := Finset.sum_congr rfl fun s hs ↦ by
              have hs_lt : s < k := Finset.mem_range.mp hs
              have h1 := hfirst s (by omega)
              have hmod : ((t : ℤ) - (s : ℤ) - z - 1).emod (t : ℤ) = ((k - 1 - s : ℕ) : ℤ) := by
                rw [mod_nonneg_eq hz0 (by omega), show t - 1 - s - z.toNat = k - 1 - s by omega]
              rwa [Nat.mod_eq_of_lt (by omega), hmod, Int.toNat_natCast] at h1
          _ = k * (2 * n) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
          _ = 2 * (k * n) := by ring
      omega
    have htail_sum : ∑ s ∈ Finset.Ico k t, m s = (t - k) * n := by
      change ∑ s ∈ Finset.range t, m s = n * t at hsum_all
      rw [hsum_all, hsum_k] at hsplit
      have hmul : k * n + (t - k) * n = n * t := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hk_le, mul_comm]
      omega
    have hge_ico : ∀ s ∈ Finset.Ico k t, n ≤ m s := fun s hs ↦
      htail s (by rw [Finset.mem_Ico] at hs; omega) (Finset.mem_Ico.mp hs).2
    have hzero : ∑ s ∈ Finset.Ico k t, (m s - n) = 0 := by
      have hcongr := Finset.sum_congr rfl fun s hs ↦ Nat.sub_add_cancel (hge_ico s hs)
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
        smul_eq_mul, htail_sum] at hcongr
      omega
    rw [Finset.sum_eq_zero_iff] at hzero
    exact le_antisymm (Nat.sub_eq_zero_iff_le.mp (hzero r (Finset.mem_Ico.mpr ⟨by omega, hr_lt⟩)))
      (htail r hr_ge hr_lt)

/-- **Lemma 4.3**: for `1 ≤ t`, `lam.colLen 0 ≤
n * t`, and `-1 ≤ z ≤ t - 1`, `(lam.macdonaldCore t).IsFrobeniusAsymmetric z` if and only if
`m_r(lam; nt) + m_{t - r - z - 1}(lam; nt) = 2n` (indices mod `t`) for `0 ≤ r ≤ t - z - 1` and
`m_r(lam; nt) = n` for `t - z ≤ r < t`. -/
theorem isFrobeniusAsymmetric_tCore_iff_runnerCount {t : ℕ} (ht : 1 ≤ t) (lam : YoungDiagram)
    {n : ℕ} (hN : lam.colLen 0 ≤ n * t) {z : ℤ} (hz1 : -1 ≤ z) (hzt : z ≤ (t : ℤ) - 1) :
    (lam.macdonaldCore t).IsFrobeniusAsymmetric z ↔
      (∀ r : ℕ, (r : ℤ) ≤ (t : ℤ) - z - 1 →
        lam.runnerCount t (n * t) (r % t) +
          lam.runnerCount t (n * t) (((t : ℤ) - (r : ℤ) - z - 1).emod (t : ℤ)).toNat = 2 * n) ∧
      (∀ r : ℕ, (t : ℤ) - z ≤ (r : ℤ) → r < t → lam.runnerCount t (n * t) r = n) := by
  have hcore := isCore_macdonaldCore ht lam
  have hcol := colLen_macdonaldCore_le_of_colLen_le ht hN
  have hrc (r : ℕ) (hr : r < t) :
      (lam.macdonaldCore t).runnerCount t (n * t) r = lam.runnerCount t (n * t) r :=
    runnerCount_macdonaldCore ht hN hr
  have hcongr :
      ((∀ r : ℕ, (r : ℤ) ≤ (t : ℤ) - z - 1 →
        (lam.macdonaldCore t).runnerCount t (n * t) (r % t) +
          (lam.macdonaldCore t).runnerCount t (n * t)
            (((t : ℤ) - (r : ℤ) - z - 1).emod (t : ℤ)).toNat = 2 * n) ∧
      (∀ r : ℕ, (t : ℤ) - z ≤ (r : ℤ) → r < t →
        (lam.macdonaldCore t).runnerCount t (n * t) r = n)) ↔
      ((∀ r : ℕ, (r : ℤ) ≤ (t : ℤ) - z - 1 →
        lam.runnerCount t (n * t) (r % t) +
          lam.runnerCount t (n * t) (((t : ℤ) - (r : ℤ) - z - 1).emod (t : ℤ)).toNat = 2 * n) ∧
      (∀ r : ℕ, (t : ℤ) - z ≤ (r : ℤ) → r < t → lam.runnerCount t (n * t) r = n)) := by
    refine and_congr (forall₂_congr fun r _ ↦ ?_) (forall₃_congr fun r _ hr ↦ by rw [hrc r hr])
    have hlt_em : ((t : ℤ) - (r : ℤ) - z - 1) % (t : ℤ) < (t : ℤ) :=
      Int.emod_lt_of_pos _ (by omega)
    have hnn_em : 0 ≤ ((t : ℤ) - (r : ℤ) - z - 1) % (t : ℤ) :=
      Int.emod_nonneg _ (by omega)
    have hr2 : (((t : ℤ) - (r : ℤ) - z - 1).emod (t : ℤ)).toNat < t := by
      change (((t : ℤ) - (r : ℤ) - z - 1) % (t : ℤ)).toNat < t
      omega
    rw [hrc _ (Nat.mod_lt r ht), hrc _ hr2]
  rw [← hcongr]
  exact ⟨fun h ↦ rc_of_isFrobeniusAsymmetric ht hcore hcol hz1 hzt h,
    fun h ↦ isFrobeniusAsymmetric_of_rc ht hcore hcol hz1 hzt h.1 h.2⟩

/-- Specialized Lemma 4.3 for orthogonal $t$-cores (`z = -1`, `1 ≤ t`). -/
theorem isOrthogonalDiagram_tCore_iff_runnerCount {t : ℕ} (ht : 1 ≤ t) (lam : YoungDiagram)
    {n : ℕ} (hN : lam.colLen 0 ≤ n * t) :
    (lam.macdonaldCore t).IsOrthogonalDiagram ↔
      lam.runnerCount t (n * t) 0 = n ∧
        ∀ r : ℕ, 1 ≤ r → r < t →
          lam.runnerCount t (n * t) r + lam.runnerCount t (n * t) (t - r) = 2 * n := by
  rw [isOrthogonalDiagram_def,
    isFrobeniusAsymmetric_tCore_iff_runnerCount ht lam hN (by omega) (by omega)]
  constructor
  · rintro ⟨h1, _⟩; have h0 := h1 0 (by omega)
    rw [Nat.zero_mod, mod_zero_negOne, Int.toNat_zero] at h0
    refine ⟨by omega, fun r hr1 hrt ↦ ?_⟩
    have hp := h1 r (by omega)
    rwa [Nat.mod_eq_of_lt hrt, mod_negOne_eq hr1 hrt, Int.toNat_natCast] at hp
  · rintro ⟨hm0, hr_pair⟩; refine ⟨fun r hr ↦ ?_, fun r hr1 hr2 ↦ by omega⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · rw [Nat.zero_mod, mod_zero_negOne, Int.toNat_zero, hm0]; omega
    · by_cases hrt : r = t
      · subst hrt; rw [Nat.mod_self, mod_self_negOne, Int.toNat_zero, hm0]; omega
      · have hrt_lt : r < t := by omega
        rw [Nat.mod_eq_of_lt hrt_lt, mod_negOne_eq hr_pos hrt_lt, Int.toNat_natCast]
        exact hr_pair r hr_pos hrt_lt

/-- Specialized Lemma 4.3 for symplectic $t$-cores (`z = 1`, `2 ≤ t`). -/
theorem isSymplecticDiagram_tCore_iff_runnerCount {t : ℕ} (ht : 2 ≤ t) (lam : YoungDiagram)
    {n : ℕ} (hN : lam.colLen 0 ≤ n * t) :
    (lam.macdonaldCore t).IsSymplecticDiagram ↔
      lam.runnerCount t (n * t) (t - 1) = n ∧
        ∀ r < t - 1,
          lam.runnerCount t (n * t) r + lam.runnerCount t (n * t) (t - 2 - r) = 2 * n := by
  rw [isSymplecticDiagram_def,
    isFrobeniusAsymmetric_tCore_iff_runnerCount (by omega : 1 ≤ t) lam hN (by omega) (by omega)]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨h2 (t - 1) (by omega) (by omega), fun r hr ↦ ?_⟩
    have hp := h1 r (by omega)
    have hmod : ((t : ℤ) - (r : ℤ) - 1 - 1).emod (t : ℤ) = ((t - 2 - r : ℕ) : ℤ) := by
      rw [mod_nonneg_eq (by omega) (by omega), show t - 1 - r - (1 : ℤ).toNat = t - 2 - r by omega]
    rwa [Nat.mod_eq_of_lt (by omega), hmod, Int.toNat_natCast] at hp
  · rintro ⟨hlast, hr_pair⟩
    refine ⟨fun r hr ↦ ?_, fun r hr1 hr2 ↦ by rw [show r = t - 1 by omega]; exact hlast⟩
    have hmod : ((t : ℤ) - (r : ℤ) - 1 - 1).emod (t : ℤ) = ((t - 2 - r : ℕ) : ℤ) := by
      rw [mod_nonneg_eq (by omega) (by omega), show t - 1 - r - (1 : ℤ).toNat = t - 2 - r by omega]
    rw [Nat.mod_eq_of_lt (by omega), hmod, Int.toNat_natCast]
    exact hr_pair r (by omega)

/-- Specialized Lemma 4.3 for self-conjugate $t$-cores (`z = 0`, `1 ≤ t`). -/
theorem transpose_tCore_eq_self_iff_runnerCount {t : ℕ} (ht : 1 ≤ t) (lam : YoungDiagram)
    {n : ℕ} (hN : lam.colLen 0 ≤ n * t) :
    (lam.macdonaldCore t).transpose = lam.macdonaldCore t ↔
      ∀ r < t, lam.runnerCount t (n * t) r + lam.runnerCount t (n * t) (t - 1 - r) = 2 * n := by
  rw [← isFrobeniusAsymmetric_zero_iff,
    isFrobeniusAsymmetric_tCore_iff_runnerCount ht lam hN (by omega) (by omega)]
  constructor
  · rintro ⟨h1, _⟩ r hr; have hp := h1 r (by omega)
    have hmod : ((t : ℤ) - (r : ℤ) - 0 - 1).emod (t : ℤ) = ((t - 1 - r : ℕ) : ℤ) := by
      rw [mod_nonneg_eq (by omega) (by omega), show t - 1 - r - (0 : ℤ).toNat = t - 1 - r by omega]
    rwa [Nat.mod_eq_of_lt hr, hmod, Int.toNat_natCast] at hp
  · intro hr_pair; refine ⟨fun r hr ↦ ?_, fun r hr1 hr2 ↦ by omega⟩
    have hmod : ((t : ℤ) - (r : ℤ) - 0 - 1).emod (t : ℤ) = ((t - 1 - r : ℕ) : ℤ) := by
      rw [mod_nonneg_eq (by omega) (by omega), show t - 1 - r - (0 : ℤ).toNat = t - 1 - r by omega]
    rw [Nat.mod_eq_of_lt (by omega), hmod, Int.toNat_natCast]
    exact hr_pair r (by omega)

/-! ### 4. Lemma 4.4: Durfee Rank Formulas for Symmetric and Asymmetric $t$-Cores -/

/-- General $t$-core Durfee rank formula: for `1 ≤ t` and `lam.colLen 0 ≤ n * t`,
`(lam.macdonaldCore t).durfee = ∑ r ∈ Finset.range t, (lam.runnerCount t (n * t) r - n)`. -/
theorem durfee_tCore_eq_sum_runnerCount_sub {t : ℕ} (ht : 1 ≤ t) (lam : YoungDiagram)
    {n : ℕ} (hN : lam.colLen 0 ≤ n * t) :
    (lam.macdonaldCore t).durfee = ∑ r ∈ Finset.range t, (lam.runnerCount t (n * t) r - n) := by
  let c := lam.macdonaldCore t; have hc : c.IsCore t := isCore_macdonaldCore ht lam
  have hcol : c.colLen 0 ≤ n * t := colLen_macdonaldCore_le_of_colLen_le ht hN
  let S : Finset ℕ := (Finset.range t).biUnion fun r ↦
    (Finset.range (c.runnerCount t (n * t) r - n)).image fun u ↦ u * t + r
  have htop_eq : c.frobeniusTop = S := by
    ext a; simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    rw [mem_frobeniusTop_iff_lt_rc ht hc hcol]
    constructor
    · intro ha; exact ⟨a % t, Nat.mod_lt a ht, a / t, by omega, by linarith [Nat.div_add_mod a t]⟩
    · rintro ⟨r, hr, u, hu, rfl⟩; rw [nat_div_add ht hr, nat_mod_add hr]; omega
  have hcard_S : S.card = ∑ r ∈ Finset.range t, (c.runnerCount t (n * t) r - n) := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.card_image_of_injOn, Finset.card_range]
      exact fun u₁ _ u₂ _ heq ↦ mul_right_cancel₀ (by omega : t ≠ 0) (by omega : u₁ * t = u₂ * t)
    · intro r₁ hr₁ r₂ hr₂ hne
      change Disjoint ((Finset.range (c.runnerCount t (n * t) r₁ - n)).image fun u ↦ u * t + r₁)
        ((Finset.range (c.runnerCount t (n * t) r₂ - n)).image fun u ↦ u * t + r₂)
      rw [Finset.disjoint_left]; rintro x hx₁ hx₂
      obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨u₂, _, heq⟩ := Finset.mem_image.mp hx₂
      have hm1 := nat_mod_add (Finset.mem_range.mp hr₁) (b := u₁)
      have hm2 := nat_mod_add (Finset.mem_range.mp hr₂) (b := u₂)
      rw [heq] at hm2; exact hne (hm1.symm.trans hm2)
  rw [← card_frobeniusTop c, htop_eq, hcard_S]
  exact Finset.sum_congr rfl fun r hr ↦ by
    rw [runnerCount_macdonaldCore ht hN (Finset.mem_range.mp hr)]

private lemma paired_Ico_sum_eq {a b c d : ℕ} (f : ℕ → ℕ) (n S : ℕ)
    (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) (hsum : a + d = S + 1) (hbc : b + c = S + 1)
    (hpair : ∀ r ∈ Finset.Ico a b, f r + f (S - r) = 2 * n)
    (hmid : ∑ r ∈ Finset.Ico b c, (f r - n) = 0) :
    (∑ r ∈ Finset.Ico a d, (f r - n)) =
        ∑ r ∈ Finset.Ico a b, ((f r : ℤ) - n).natAbs ∧
      (∑ r ∈ Finset.Ico a b, ((f r : ℤ) - n).natAbs) =
        ∑ r ∈ Finset.Ico c d, ((f r : ℤ) - n).natAbs := by
  let g : ℕ → ℕ := fun r ↦ f r - n
  have hsplit : ∑ r ∈ Finset.Ico a d, g r =
      (∑ r ∈ Finset.Ico a b, g r) + (∑ r ∈ Finset.Ico b c, g r) + ∑ r ∈ Finset.Ico c d, g r := by
    rw [← Finset.sum_Ico_consecutive g (h1.trans h2) h3, ← Finset.sum_Ico_consecutive g h1 h2]
  have hbij : ∑ r ∈ Finset.Ico c d, g r = ∑ r ∈ Finset.Ico a b, g (S - r) := by
    refine Finset.sum_bij (fun r _ ↦ S - r) (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ h ↦ ?_)
      (fun s hs ↦ ?_) (fun r hr ↦ ?_)
    · rw [Finset.mem_Ico] at hr ⊢; omega
    · rw [Finset.mem_Ico] at hr₁ hr₂; omega
    · rw [Finset.mem_Ico] at hs; exact ⟨S - s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Ico] at hr; rw [show S - (S - r) = r by omega]
  have hsum1 : ∑ r ∈ Finset.Ico a d, g r = ∑ r ∈ Finset.Ico a b, ((f r : ℤ) - n).natAbs := by
    rw [hsplit, hmid, add_zero, hbij, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r hr ↦ by
      have hp := hpair r hr; dsimp [g]; omega
  have hsum2 : ∑ r ∈ Finset.Ico a b, ((f r : ℤ) - n).natAbs =
      ∑ r ∈ Finset.Ico c d, ((f r : ℤ) - n).natAbs := by
    refine Finset.sum_bij (fun r _ ↦ S - r) (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ h ↦ ?_)
      (fun s hs ↦ ?_) (fun r hr ↦ ?_)
    · rw [Finset.mem_Ico] at hr ⊢; omega
    · rw [Finset.mem_Ico] at hr₁ hr₂; omega
    · rw [Finset.mem_Ico] at hs; exact ⟨S - s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · have hp := hpair r hr; rw [Finset.mem_Ico] at hr; omega
  exact ⟨hsum1, hsum2⟩

/-- **Lemma 4.4**: for `1 ≤ t`, `lam.colLen 0 ≤ n * t`, and
`(lam.macdonaldCore t)` orthogonal, `(lam.macdonaldCore t).durfee` equals both sums over
`Finset.Ico 1 ((t + 1) / 2)` and
`Finset.Ico ((t + 2) / 2) t`. -/
theorem durfee_tCore_eq_sum_orthogonal {t : ℕ} (ht : 1 ≤ t) (lam : YoungDiagram) {n : ℕ}
    (hN : lam.colLen 0 ≤ n * t) (horth : (lam.macdonaldCore t).IsOrthogonalDiagram) :
    (lam.macdonaldCore t).durfee =
        ∑ r ∈ Finset.Ico 1 ((t + 1) / 2), ((lam.runnerCount t (n * t) r : ℤ) - n).natAbs ∧
      (lam.macdonaldCore t).durfee =
        ∑ r ∈ Finset.Ico ((t + 2) / 2) t, ((lam.runnerCount t (n * t) r : ℤ) - n).natAbs := by
  obtain ⟨hm0, hpair⟩ := (isOrthogonalDiagram_tCore_iff_runnerCount ht lam hN).mp horth
  let m := lam.runnerCount t (n * t)
  have hd : (lam.macdonaldCore t).durfee = ∑ r ∈ Finset.Ico 1 t, (m r - n) := by
    rw [durfee_tCore_eq_sum_runnerCount_sub ht lam hN, Finset.range_eq_Ico]
    change ∑ r ∈ Finset.Ico 0 t, (m r - n) = ∑ r ∈ Finset.Ico 1 t, (m r - n)
    rw [Finset.sum_eq_sum_Ico_succ_bot ht, show m 0 - n = 0 by dsimp [m]; omega, zero_add]
  have hmid : ∑ r ∈ Finset.Ico ((t + 1) / 2) ((t + 2) / 2), (m r - n) = 0 := by
    by_cases he : 2 ∣ t
    · obtain ⟨k, rfl⟩ := he
      have hico : Finset.Ico ((2 * k + 1) / 2) ((2 * k + 2) / 2) = {k} := by
        rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 2) / 2 = k + 1 by omega]
        exact Nat.Ico_succ_singleton k
      rw [hico, Finset.sum_singleton]
      have hk1 : 1 ≤ k := by omega
      have hp := hpair k hk1 (by omega)
      rw [show 2 * k - k = k by omega] at hp
      dsimp [m]; omega
    · rw [show (t + 1) / 2 = (t + 2) / 2 by omega, Finset.Ico_self, Finset.sum_empty]
  have h12 : (t + 1) / 2 ≤ (t + 2) / 2 := by omega
  have h2t : (t + 2) / 2 ≤ t := by omega
  have hbc : (t + 1) / 2 + (t + 2) / 2 = t + 1 := by omega
  obtain ⟨h1, h2⟩ := paired_Ico_sum_eq m n t (by omega) h12 h2t (by omega) hbc
    (fun r hr ↦ hpair r (Finset.mem_Ico.mp hr).1 (by rw [Finset.mem_Ico] at hr; omega)) hmid
  exact ⟨hd.trans h1, (hd.trans h1).trans h2⟩

/-- **Lemma 4.4**: for `2 ≤ t`, `lam.colLen 0 ≤ n * t`, and
`(lam.macdonaldCore t)` symplectic, `(lam.macdonaldCore t).durfee` equals both sums over
`Finset.range ((t - 1) / 2)` and
`Finset.Ico (t / 2) (t - 1)`. -/
theorem durfee_tCore_eq_sum_symplectic {t : ℕ} (ht : 2 ≤ t) (lam : YoungDiagram) {n : ℕ}
    (hN : lam.colLen 0 ≤ n * t) (hsymp : (lam.macdonaldCore t).IsSymplecticDiagram) :
    (lam.macdonaldCore t).durfee =
        ∑ r ∈ Finset.range ((t - 1) / 2), ((lam.runnerCount t (n * t) r : ℤ) - n).natAbs ∧
      (lam.macdonaldCore t).durfee =
        ∑ r ∈ Finset.Ico (t / 2) (t - 1), ((lam.runnerCount t (n * t) r : ℤ) - n).natAbs := by
  obtain ⟨hlast, hpair⟩ := (isSymplecticDiagram_tCore_iff_runnerCount ht lam hN).mp hsymp
  let m := lam.runnerCount t (n * t)
  have hd : (lam.macdonaldCore t).durfee = ∑ r ∈ Finset.Ico 0 (t - 1), (m r - n) := by
    rw [durfee_tCore_eq_sum_runnerCount_sub (by omega : 1 ≤ t) lam hN]
    have hts : t = (t - 1) + 1 := by omega
    rw [congrArg Finset.range hts, Finset.sum_range_succ, Finset.range_eq_Ico]
    change ∑ x ∈ Finset.Ico 0 (t - 1), (m x - n) + (m (t - 1) - n) =
      ∑ r ∈ Finset.Ico 0 (t - 1), (m r - n)
    rw [show m (t - 1) - n = 0 by dsimp [m]; omega, add_zero]
  have hmid : ∑ r ∈ Finset.Ico ((t - 1) / 2) (t / 2), (m r - n) = 0 := by
    by_cases he : 2 ∣ t
    · obtain ⟨k, rfl⟩ := he
      have hk1 : 1 ≤ k := by omega
      have hico : Finset.Ico ((2 * k - 1) / 2) (2 * k / 2) = {k - 1} := by
        rw [show (2 * k - 1) / 2 = k - 1 by omega, show 2 * k / 2 = k by omega,
          show k = (k - 1) + 1 by omega]
        exact Nat.Ico_succ_singleton (k - 1)
      rw [hico, Finset.sum_singleton]
      have hp := hpair (k - 1) (by omega)
      rw [show 2 * k - 2 - (k - 1) = k - 1 by omega] at hp
      dsimp [m]; omega
    · rw [show (t - 1) / 2 = t / 2 by omega, Finset.Ico_self, Finset.sum_empty]
  have h12 : (t - 1) / 2 ≤ t / 2 := by omega
  have h2t : t / 2 ≤ t - 1 := by omega
  have hbc : (t - 1) / 2 + t / 2 = t - 2 + 1 := by omega
  obtain ⟨h1, h2⟩ := paired_Ico_sum_eq m n (t - 2) (Nat.zero_le _) h12 h2t
    (by omega) hbc (fun r hr ↦ hpair r (by rw [Finset.mem_Ico] at hr; omega)) hmid
  refine ⟨?_, (hd.trans h1).trans h2⟩
  rw [Finset.range_eq_Ico]
  exact hd.trans h1

/-- **Lemma 4.4**: for `1 ≤ t`, `lam.colLen 0 ≤ n * t`, and
`(lam.macdonaldCore t)` self-conjugate, `(lam.macdonaldCore t).durfee` equals both sums over
`Finset.range (t / 2)` and
`Finset.Ico ((t + 1) / 2) t`. -/
theorem durfee_tCore_eq_sum_selfConjugate {t : ℕ} (ht : 1 ≤ t) (lam : YoungDiagram) {n : ℕ}
    (hN : lam.colLen 0 ≤ n * t) (hself : (lam.macdonaldCore t).transpose = lam.macdonaldCore t) :
    (lam.macdonaldCore t).durfee =
        ∑ r ∈ Finset.range (t / 2), ((lam.runnerCount t (n * t) r : ℤ) - n).natAbs ∧
      (lam.macdonaldCore t).durfee =
        ∑ r ∈ Finset.Ico ((t + 1) / 2) t, ((lam.runnerCount t (n * t) r : ℤ) - n).natAbs := by
  have hpair := (transpose_tCore_eq_self_iff_runnerCount ht lam hN).mp hself
  let m := lam.runnerCount t (n * t)
  have hd : (lam.macdonaldCore t).durfee = ∑ r ∈ Finset.Ico 0 t, (m r - n) := by
    rw [durfee_tCore_eq_sum_runnerCount_sub ht lam hN, Finset.range_eq_Ico]
  have hmid : ∑ r ∈ Finset.Ico (t / 2) ((t + 1) / 2), (m r - n) = 0 := by
    by_cases he : 2 ∣ t
    · rw [show t / 2 = (t + 1) / 2 by omega, Finset.Ico_self, Finset.sum_empty]
    · obtain ⟨k, rfl⟩ : ∃ k, t = 2 * k + 1 := ⟨t / 2, by omega⟩
      have hico : Finset.Ico ((2 * k + 1) / 2) ((2 * k + 1 + 1) / 2) = {k} := by
        rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
        exact Nat.Ico_succ_singleton k
      rw [hico, Finset.sum_singleton]
      have hp := hpair k (by omega)
      rw [show 2 * k + 1 - 1 - k = k by omega] at hp
      dsimp [m]; omega
  have h12 : t / 2 ≤ (t + 1) / 2 := by omega
  have h2t : (t + 1) / 2 ≤ t := by omega
  have hbc : t / 2 + (t + 1) / 2 = t - 1 + 1 := by omega
  obtain ⟨h1, h2⟩ := paired_Ico_sum_eq m n (t - 1) (Nat.zero_le _) h12 h2t
    (by omega) hbc (fun r hr ↦ hpair r (by rw [Finset.mem_Ico] at hr; omega)) hmid
  refine ⟨?_, (hd.trans h1).trans h2⟩
  rw [Finset.range_eq_Ico]
  exact hd.trans h1

/-! ### 5. Lemma 4.9: Jacobi–Trudi Index-to-Quotient Identities and Note 2 -/

private theorem runner_rowLen_formula {t : ℕ} (ht : 1 ≤ t) {lam : YoungDiagram} {n : ℕ}
    (hN : lam.colLen 0 ≤ n * t) {r i : ℕ} (hi : i < n * t) (hr : r < t)
    (hmod : ((lam.rowLen i : ℤ) - (i : ℤ) - 1) % (t : ℤ) = (r : ℤ)) :
    ∃ k : ℕ, ∃ hk : k < lam.runnerCount t (n * t) r,
      (lam.runnerIndexSet t (n * t) r).orderEmbOfFin (card_runnerIndexSet t lam (n * t) r)
          ⟨k, hk⟩ = i ∧
        (lam.rowLen i : ℤ) - (i : ℤ) - 1 =
          (t : ℤ) * (((lam.macdonaldQuot t r).rowLen k : ℤ) - (k : ℤ) - 1 +
            (lam.runnerCount t (n * t) r : ℤ) - (n : ℤ)) + (r : ℤ) := by
  have hi_mod : lam.betaNumber (n * t) i % t = r := by
    have hb : (lam.betaNumber (n * t) i : ℤ) = (lam.rowLen i : ℤ) + (n * t : ℤ) - 1 - (i : ℤ) := by
      rw [betaNumber_def]; omega
    have hzm : ((lam.betaNumber (n * t) i : ℤ)) % (t : ℤ) = (r : ℤ) := by
      rw [hb, show (lam.rowLen i : ℤ) + (n * t : ℤ) - 1 - (i : ℤ) =
        ((lam.rowLen i : ℤ) - (i : ℤ) - 1) + (n : ℤ) * (t : ℤ) by ring,
        Int.add_mul_emod_self_right, hmod]
    have hcast : ((lam.betaNumber (n * t) i % t : ℕ) : ℤ) = (r : ℤ) := by
      rw [Int.natCast_emod, hzm]
    exact Int.ofNat.inj hcast
  have hi_mem : i ∈ lam.runnerIndexSet t (n * t) r := mem_runnerIndexSet_iff.mpr ⟨hi, hi_mod⟩
  have hran := Finset.range_orderEmbOfFin (lam.runnerIndexSet t (n * t) r)
    (card_runnerIndexSet t lam (n * t) r)
  have hi_ran : i ∈ Set.range ⇑((lam.runnerIndexSet t (n * t) r).orderEmbOfFin
      (card_runnerIndexSet t lam (n * t) r)) := by rw [hran]; exact hi_mem
  obtain ⟨⟨k, hk⟩, hki⟩ := hi_ran
  have hrun := runner_betaNumber_eq ht hN hr hk
  rw [hki] at hrun
  change lam.betaNumber (n * t) i =
    t * (lam.macdonaldQuot t r).betaNumber (lam.runnerCount t (n * t) r) k + r at hrun
  refine ⟨k, hk, hki, ?_⟩
  have hcast : (lam.betaNumber (n * t) i : ℤ) =
      (t : ℤ) * ((lam.macdonaldQuot t r).betaNumber
        (lam.runnerCount t (n * t) r) k : ℤ) + (r : ℤ) := by exact_mod_cast hrun
  rw [lam.betaNumber_eq_intBetaNumber_add hi,
    (lam.macdonaldQuot t r).betaNumber_eq_intBetaNumber_add hk,
    intBetaNumber_apply, intBetaNumber_apply,
    show ((n * t : ℕ) : ℤ) = (n : ℤ) * (t : ℤ) by push_cast; ring] at hcast
  linarith

private lemma orderEmb_index_eq {t : ℕ} {lam : YoungDiagram} {n r k k' : ℕ}
    {hk : k < lam.runnerCount t (n * t) r} {hk' : k' < lam.runnerCount t (n * t) r} {i : ℕ}
    (hik : (lam.runnerIndexSet t (n * t) r).orderEmbOfFin
      (card_runnerIndexSet t lam (n * t) r) ⟨k, hk⟩ = i)
    (hik' : (lam.runnerIndexSet t (n * t) r).orderEmbOfFin
      (card_runnerIndexSet t lam (n * t) r) ⟨k', hk'⟩ = i) : k' = k :=
  Fin.mk.inj (((lam.runnerIndexSet t (n * t) r).orderEmbOfFin
    (card_runnerIndexSet t lam (n * t) r)).injective (hik'.trans hik.symm))

/-- **Lemma 4.9, Part 1** (`\label{Lem_phi}`, explicit block-index form). -/
theorem quotient_diff_index_eq {t : ℕ} (ht : 1 ≤ t) {lam mu : YoungDiagram} {n : ℕ}
    (hlam : lam.colLen 0 ≤ n * t) (hmu : mu.colLen 0 ≤ n * t) {r s i j : ℕ}
    (hr : r < t) (hs : s < t) (hi : i < n * t) (hj : j < n * t)
    (hri : ((lam.rowLen i : ℤ) - (i : ℤ) - 1) % (t : ℤ) = (r : ℤ))
    (hsj : ((mu.rowLen j : ℤ) - (j : ℤ) - 1) % (t : ℤ) = (s : ℤ))
    {z : ℤ} (hdvd : (t : ℤ) ∣ (r : ℤ) - (s : ℤ) + z)
    {k : ℕ} (hk : k < lam.runnerCount t (n * t) r)
    (hik : (lam.runnerIndexSet t (n * t) r).orderEmbOfFin
      (card_runnerIndexSet t lam (n * t) r) ⟨k, hk⟩ = i)
    {ℓ : ℕ} (hℓ : ℓ < mu.runnerCount t (n * t) s)
    (hjℓ : (mu.runnerIndexSet t (n * t) s).orderEmbOfFin
      (card_runnerIndexSet t mu (n * t) s) ⟨ℓ, hℓ⟩ = j) :
    ((lam.rowLen i : ℤ) - (mu.rowLen j : ℤ) + (j : ℤ) - (i : ℤ) + z) / (t : ℤ) =
      ((lam.macdonaldQuot t r).rowLen k : ℤ) - ((mu.macdonaldQuot t s).rowLen ℓ : ℤ) -
        (k : ℤ) + (ℓ : ℤ) + (lam.runnerCount t (n * t) r : ℤ) -
        (mu.runnerCount t (n * t) s : ℤ) + ((r : ℤ) - (s : ℤ) + z) / (t : ℤ) := by
  obtain ⟨k', hk', hik', hlam_eq⟩ := runner_rowLen_formula ht hlam hi hr hri
  obtain ⟨ℓ', hℓ', hjℓ', hmu_eq⟩ := runner_rowLen_formula ht hmu hj hs hsj
  have hkk : k' = k := orderEmb_index_eq hik hik'
  have hll : ℓ' = ℓ := orderEmb_index_eq hjℓ hjℓ'
  rw [← hkk, ← hll]
  obtain ⟨q, hq⟩ := hdvd
  have hmul : (lam.rowLen i : ℤ) - (mu.rowLen j : ℤ) + (j : ℤ) - (i : ℤ) + z =
      (t : ℤ) * (((lam.macdonaldQuot t r).rowLen k' : ℤ) -
        ((mu.macdonaldQuot t s).rowLen ℓ' : ℤ) - (k' : ℤ) + (ℓ' : ℤ) +
        (lam.runnerCount t (n * t) r : ℤ) - (mu.runnerCount t (n * t) s : ℤ) + q) := by
    calc (lam.rowLen i : ℤ) - (mu.rowLen j : ℤ) + (j : ℤ) - (i : ℤ) + z
        = ((lam.rowLen i : ℤ) - (i : ℤ) - 1) - ((mu.rowLen j : ℤ) - (j : ℤ) - 1) + z := by ring
      _ = (t : ℤ) * (((lam.macdonaldQuot t r).rowLen k' : ℤ) -
            ((mu.macdonaldQuot t s).rowLen ℓ' : ℤ) - (k' : ℤ) + (ℓ' : ℤ) +
            (lam.runnerCount t (n * t) r : ℤ) - (mu.runnerCount t (n * t) s : ℤ)) +
          ((r : ℤ) - (s : ℤ) + z) := by rw [hlam_eq, hmu_eq]; ring
      _ = _ := by rw [hq]; ring
  have ht0 : (t : ℤ) ≠ 0 := by omega
  rw [hmul, hq, Int.mul_ediv_cancel_left _ ht0, Int.mul_ediv_cancel_left _ ht0]

/-- **Lemma 4.9, Part 1** (`\label{Lem_phi}`, existential form matching `main.tex:1087–1093`). -/
theorem quotient_diff_index_exists {t : ℕ} (ht : 1 ≤ t) {lam mu : YoungDiagram} {n : ℕ}
    (hlam : lam.colLen 0 ≤ n * t) (hmu : mu.colLen 0 ≤ n * t) {r s i j : ℕ}
    (hr : r < t) (hs : s < t) (hi : i < n * t) (hj : j < n * t)
    (hri : ((lam.rowLen i : ℤ) - (i : ℤ) - 1) % (t : ℤ) = (r : ℤ))
    (hsj : ((mu.rowLen j : ℤ) - (j : ℤ) - 1) % (t : ℤ) = (s : ℤ))
    {z : ℤ} (hdvd : (t : ℤ) ∣ (r : ℤ) - (s : ℤ) + z) :
    ∃ k < lam.runnerCount t (n * t) r, ∃ ℓ < mu.runnerCount t (n * t) s,
      ((lam.rowLen i : ℤ) - (mu.rowLen j : ℤ) + (j : ℤ) - (i : ℤ) + z) / (t : ℤ) =
        ((lam.macdonaldQuot t r).rowLen k : ℤ) - ((mu.macdonaldQuot t s).rowLen ℓ : ℤ) -
          (k : ℤ) + (ℓ : ℤ) + (lam.runnerCount t (n * t) r : ℤ) -
          (mu.runnerCount t (n * t) s : ℤ) + ((r : ℤ) - (s : ℤ) + z) / (t : ℤ) := by
  obtain ⟨k, hk, hik, _⟩ := runner_rowLen_formula ht hlam hi hr hri
  obtain ⟨ℓ, hℓ, hjℓ, _⟩ := runner_rowLen_formula ht hmu hj hs hsj
  exact ⟨k, hk, ℓ, hℓ, quotient_diff_index_eq ht hlam hmu hr hs hi hj hri hsj hdvd hk hik hℓ hjℓ⟩

/-- **Lemma 4.9, Part 2 (repaired)** (`\label{Lem_phi}`, explicit block-index form): without
the spurious `+ 1` printed in `main.tex:1097`. -/
theorem quotient_sum_index_eq {t : ℕ} (ht : 1 ≤ t) {lam mu : YoungDiagram} {n : ℕ}
    (hlam : lam.colLen 0 ≤ n * t) (hmu : mu.colLen 0 ≤ n * t) {r s i j : ℕ}
    (hr : r < t) (hs : s < t) (hi : i < n * t) (hj : j < n * t)
    (hri : ((lam.rowLen i : ℤ) - (i : ℤ) - 1) % (t : ℤ) = (r : ℤ))
    (hsj : ((mu.rowLen j : ℤ) - (j : ℤ) - 1) % (t : ℤ) = (s : ℤ))
    {z : ℤ} (hdvd : (t : ℤ) ∣ (r : ℤ) + (s : ℤ) + z)
    {k : ℕ} (hk : k < lam.runnerCount t (n * t) r)
    (hik : (lam.runnerIndexSet t (n * t) r).orderEmbOfFin
      (card_runnerIndexSet t lam (n * t) r) ⟨k, hk⟩ = i)
    {ℓ : ℕ} (hℓ : ℓ < mu.runnerCount t (n * t) s)
    (hjℓ : (mu.runnerIndexSet t (n * t) s).orderEmbOfFin
      (card_runnerIndexSet t mu (n * t) s) ⟨ℓ, hℓ⟩ = j) :
    ((lam.rowLen i : ℤ) + (mu.rowLen j : ℤ) - ((i : ℤ) + 1) - ((j : ℤ) + 1) + z) / (t : ℤ) =
      ((lam.macdonaldQuot t r).rowLen k : ℤ) + ((mu.macdonaldQuot t s).rowLen ℓ : ℤ) -
        ((k : ℤ) + 1) - ((ℓ : ℤ) + 1) - 2 * (n : ℤ) +
        (lam.runnerCount t (n * t) r : ℤ) + (mu.runnerCount t (n * t) s : ℤ) +
        ((r : ℤ) + (s : ℤ) + z) / (t : ℤ) := by
  obtain ⟨k', hk', hik', hlam_eq⟩ := runner_rowLen_formula ht hlam hi hr hri
  obtain ⟨ℓ', hℓ', hjℓ', hmu_eq⟩ := runner_rowLen_formula ht hmu hj hs hsj
  have hkk : k' = k := orderEmb_index_eq hik hik'
  have hll : ℓ' = ℓ := orderEmb_index_eq hjℓ hjℓ'
  rw [← hkk, ← hll]
  obtain ⟨q, hq⟩ := hdvd
  have hmul : (lam.rowLen i : ℤ) + (mu.rowLen j : ℤ) - ((i : ℤ) + 1) - ((j : ℤ) + 1) + z =
      (t : ℤ) * (((lam.macdonaldQuot t r).rowLen k' : ℤ) +
        ((mu.macdonaldQuot t s).rowLen ℓ' : ℤ) - ((k' : ℤ) + 1) - ((ℓ' : ℤ) + 1) -
        2 * (n : ℤ) + (lam.runnerCount t (n * t) r : ℤ) +
        (mu.runnerCount t (n * t) s : ℤ) + q) := by
    calc (lam.rowLen i : ℤ) + (mu.rowLen j : ℤ) - ((i : ℤ) + 1) - ((j : ℤ) + 1) + z
        = ((lam.rowLen i : ℤ) - (i : ℤ) - 1) + ((mu.rowLen j : ℤ) - (j : ℤ) - 1) + z := by ring
      _ = (t : ℤ) * (((lam.macdonaldQuot t r).rowLen k' : ℤ) +
            ((mu.macdonaldQuot t s).rowLen ℓ' : ℤ) - ((k' : ℤ) + 1) - ((ℓ' : ℤ) + 1) -
            2 * (n : ℤ) + (lam.runnerCount t (n * t) r : ℤ) +
            (mu.runnerCount t (n * t) s : ℤ)) + ((r : ℤ) + (s : ℤ) + z) := by
          rw [hlam_eq, hmu_eq]; ring
      _ = _ := by rw [hq]; ring
  have ht0 : (t : ℤ) ≠ 0 := by omega
  rw [hmul, hq, Int.mul_ediv_cancel_left _ ht0, Int.mul_ediv_cancel_left _ ht0]

/-- **Lemma 4.9, Part 2 (repaired)** (`\label{Lem_phi}`, existential form). -/
theorem quotient_sum_index_exists {t : ℕ} (ht : 1 ≤ t) {lam mu : YoungDiagram} {n : ℕ}
    (hlam : lam.colLen 0 ≤ n * t) (hmu : mu.colLen 0 ≤ n * t) {r s i j : ℕ}
    (hr : r < t) (hs : s < t) (hi : i < n * t) (hj : j < n * t)
    (hri : ((lam.rowLen i : ℤ) - (i : ℤ) - 1) % (t : ℤ) = (r : ℤ))
    (hsj : ((mu.rowLen j : ℤ) - (j : ℤ) - 1) % (t : ℤ) = (s : ℤ))
    {z : ℤ} (hdvd : (t : ℤ) ∣ (r : ℤ) + (s : ℤ) + z) :
    ∃ k < lam.runnerCount t (n * t) r, ∃ ℓ < mu.runnerCount t (n * t) s,
      ((lam.rowLen i : ℤ) + (mu.rowLen j : ℤ) - ((i : ℤ) + 1) - ((j : ℤ) + 1) + z) / (t : ℤ) =
        ((lam.macdonaldQuot t r).rowLen k : ℤ) + ((mu.macdonaldQuot t s).rowLen ℓ : ℤ) -
          ((k : ℤ) + 1) - ((ℓ : ℤ) + 1) - 2 * (n : ℤ) +
          (lam.runnerCount t (n * t) r : ℤ) + (mu.runnerCount t (n * t) s : ℤ) +
          ((r : ℤ) + (s : ℤ) + z) / (t : ℤ) := by
  obtain ⟨k, hk, hik, _⟩ := runner_rowLen_formula ht hlam hi hr hri
  obtain ⟨ℓ, hℓ, hjℓ, _⟩ := runner_rowLen_formula ht hmu hj hs hsj
  exact ⟨k, hk, ℓ, hℓ, quotient_sum_index_eq ht hlam hmu hr hs hi hj hri hsj hdvd hk hik hℓ hjℓ⟩

/-- **Lemma 4.9 Case-1 counterexample (empty partitions, Note 2)**: at `t = 2`, `n = 1`, `lam = ⊥`,
`mu = ⊥`, `i = 0`, `j = 0`, `r = 1`, `s = 1`, `z = 0`, **no** `k < m_1(⊥; 2)` and `ℓ < m_1(⊥; 2)`
satisfy the printed `+ 1` identity of Lemma 4.9 (`main.tex:1097`). -/
theorem counterexample_lem_phi_sum_printed_bot :
    let lam : YoungDiagram := ⊥
    let mu : YoungDiagram := ⊥
    let t : ℕ := 2
    let n : ℕ := 1
    let r : ℕ := 1
    let s : ℕ := 1
    let z : ℤ := 0
    lam.colLen 0 ≤ n * t ∧ mu.colLen 0 ≤ n * t ∧
      ((lam.rowLen 0 : ℤ) - (0 : ℤ) - 1) % (t : ℤ) = (r : ℤ) ∧
      ((mu.rowLen 0 : ℤ) - (0 : ℤ) - 1) % (t : ℤ) = (s : ℤ) ∧
      (t : ℤ) ∣ (r : ℤ) + (s : ℤ) + z ∧
      ¬ ∃ k < lam.runnerCount t (n * t) r, ∃ ℓ < mu.runnerCount t (n * t) s,
        ((lam.rowLen 0 : ℤ) + (mu.rowLen 0 : ℤ) - ((0 : ℤ) + 1) - ((0 : ℤ) + 1) + z) / (t : ℤ) =
          ((lam.macdonaldQuot t r).rowLen k : ℤ) + ((mu.macdonaldQuot t s).rowLen ℓ : ℤ) -
            ((k : ℤ) + 1) - ((ℓ : ℤ) + 1) - 2 * (n : ℤ) + 1 +
            (lam.runnerCount t (n * t) r : ℤ) + (mu.runnerCount t (n * t) s : ℤ) +
            ((r : ℤ) + (s : ℤ) + z) / (t : ℤ) := by
  refine ⟨by simp, by simp, by simp, by simp, ⟨1, by norm_num⟩, ?_⟩
  rintro ⟨k, hk, ℓ, hℓ, heq⟩
  have hm := runnerCount_bot_mul (by omega : 1 ≤ 2) 1 (by omega : 1 < 2)
  rw [hm] at hk hℓ
  obtain rfl : k = 0 := by omega
  obtain rfl : ℓ = 0 := by omega
  simp only [macdonaldQuot_bot, rowLen_bot, hm] at heq
  norm_num at heq

/-- **Lemma 4.9 Case-1 counterexample (non-empty partitions, Note 2)**: at `t = 2`, `n = 1`,
`lam = (2)`, `mu = (2)`, `i = 0`, `j = 0`, `r = 1`, `s = 1`, `z = 0`, **no** `k < m_1(lam; 2)` and
`ℓ < m_1(mu; 2)` satisfy the printed `+ 1` identity of Lemma 4.9 (`main.tex:1097`). -/
theorem counterexample_lem_phi_sum_printed_nonempty :
    let lam := horizontal 2
    let mu := horizontal 2
    let t : ℕ := 2
    let n : ℕ := 1
    let r : ℕ := 1
    let s : ℕ := 1
    let z : ℤ := 0
    lam ≠ ⊥ ∧ mu ≠ ⊥ ∧
      lam.colLen 0 ≤ n * t ∧ mu.colLen 0 ≤ n * t ∧
      ((lam.rowLen 0 : ℤ) - (0 : ℤ) - 1) % (t : ℤ) = (r : ℤ) ∧
      ((mu.rowLen 0 : ℤ) - (0 : ℤ) - 1) % (t : ℤ) = (s : ℤ) ∧
      (t : ℤ) ∣ (r : ℤ) + (s : ℤ) + z ∧
      ¬ ∃ k < lam.runnerCount t (n * t) r, ∃ ℓ < mu.runnerCount t (n * t) s,
        ((lam.rowLen 0 : ℤ) + (mu.rowLen 0 : ℤ) - ((0 : ℤ) + 1) - ((0 : ℤ) + 1) + z) / (t : ℤ) =
          ((lam.macdonaldQuot t r).rowLen k : ℤ) + ((mu.macdonaldQuot t s).rowLen ℓ : ℤ) -
            ((k : ℤ) + 1) - ((ℓ : ℤ) + 1) - 2 * (n : ℤ) + 1 +
            (lam.runnerCount t (n * t) r : ℤ) + (mu.runnerCount t (n * t) s : ℤ) +
            ((r : ℤ) + (s : ℤ) + z) / (t : ℤ) := by
  refine ⟨horizontal_ne_bot (by omega), horizontal_ne_bot (by omega),
    by rw [colLen_horizontal]; norm_num, by rw [colLen_horizontal]; norm_num,
    by rw [rowLen_horizontal_zero]; norm_num, by rw [rowLen_horizontal_zero]; norm_num,
    ⟨1, by norm_num⟩, ?_⟩
  rintro ⟨k, hk, ℓ, hℓ, heq⟩
  have hm_lam : (horizontal 2).runnerCount 2 (1 * 2) 1 = 1 := by
    rw [runnerCount_def]
    have hs : (Finset.range (1 * 2)).filter
        (fun i ↦ (horizontal 2).betaNumber (1 * 2) i % 2 = 1) = {0} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      refine ⟨fun ⟨hi, hm⟩ ↦ ?_,
        fun h ↦ h ▸ ⟨by omega, by rw [betaNumber_def, rowLen_horizontal_zero]⟩⟩
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · rfl
      · exfalso; rw [betaNumber_def, rowLen_horizontal_succ] at hm; norm_num at hm
    rw [hs, Finset.card_singleton]
  have hcol_lam : (horizontal 2).colLen 0 ≤ 1 * 2 := by rw [colLen_horizontal]; norm_num
  have hq_row0 : ((horizontal 2).macdonaldQuot 2 1).rowLen 0 = 1 := by
    have hrk := runner_betaNumber_eq (by omega : 1 ≤ 2) hcol_lam (by omega : 1 < 2)
      (by rw [hm_lam]; exact Nat.zero_lt_one)
    have hmem := ((horizontal 2).runnerIndexSet 2 (1 * 2) 1).orderEmbOfFin_mem
      (card_runnerIndexSet 2 (horizontal 2) (1 * 2) 1) ⟨0, by rw [hm_lam]; exact Nat.zero_lt_one⟩
    rw [mem_runnerIndexSet_iff] at hmem
    set idx := (((horizontal 2).runnerIndexSet 2 (1 * 2) 1).orderEmbOfFin
      (card_runnerIndexSet 2 (horizontal 2) (1 * 2) 1)
      ⟨0, by rw [hm_lam]; exact Nat.zero_lt_one⟩ : ℕ)
    have h0_lt : idx < 2 := by simpa [idx] using hmem.1
    have h0idx : idx = 0 := by
      rcases (by omega : idx = 0 ∨ idx = 1) with h0 | h1
      · exact h0
      · exfalso; have hm2 := hmem.2
        change (horizontal 2).betaNumber (1 * 2) idx % 2 = 1 at hm2
        rw [h1, betaNumber_def, rowLen_horizontal_succ] at hm2
        norm_num at hm2
    change (horizontal 2).betaNumber (1 * 2) idx =
      2 * ((horizontal 2).macdonaldQuot 2 1).betaNumber
        ((horizontal 2).runnerCount 2 (1 * 2) 1) 0 + 1 at hrk
    rw [h0idx, betaNumber_def, rowLen_horizontal_zero, hm_lam, betaNumber_def] at hrk
    omega
  rw [hm_lam] at hk hℓ
  obtain rfl : k = 0 := by omega
  obtain rfl : ℓ = 0 := by omega
  rw [rowLen_horizontal_zero, hq_row0, hm_lam] at heq
  norm_num at heq

end Papers.arxiv_2212_07343
