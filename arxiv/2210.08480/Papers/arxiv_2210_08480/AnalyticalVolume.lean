module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingwang Zhao, "Analytical Volume Analysis
   for the Finite-time Controllable Region of the Linear Discrete-time Systems",
   arXiv:2210.08480 (v1), https://arxiv.org/abs/2210.08480v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08480.Defs
public import Papers.arxiv_2210_08480.ZonotopeVolume
public import Papers.arxiv_2210_08480.RecursiveVolume
public import Papers.arxiv_2210_08480.PhiIdentities
public import Papers.arxiv_2210_08480.AnalyticalBaseCase

/-!
# Analytical Controllable Region Volume (Theorem 4)

This module formalizes Section 4 (`\label{th:t22020104}`, `\label{eq:e220242}`–`\label{eq:e220276}`)
of `arXiv:2210.08480v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Inductive step `N ≥ n`** (`volumeFactorSum_eq_analyticalVolumeSum`,
  `\label{eq:e220265}`–`\label{eq:e220274}`): proves
  `volumeFactorSum N lam = analyticalVolumeSum N lam`
  for all `N ≥ n` using `analyticalVolumeSum_self`, `volumeFactorSum_first_col_rec`, and
  `one_sub_upsilonProd_mul_phiFactor`.
- **Equivalent subset-sum forms and cross-factor erratum**
  (`analyticalVolumeSum_eq_sum_powersetCard`, `analyticalVolumeSum_eq_phiFull_add_sum`,
  `signCoeff_compl`, `analyticalVolumeSum_compl`,
  `phiFactor_mul_compl_eq_signed_crossFactor_mul_phiFull`,
  `errata_eq45_crossFactor_sign_counterexample`, `\label{eq:e220243}`–`\label{eq:e220245}`).
- **Main Theorem 4 and `n = 2, 3` formulas**
  (`volumeReal_singleInputReachableRegion_diagonal_eq_analyticalVolumeSum`,
  `volumeReal_singleInputReachableRegion_eq_analyticalVolumeSum`, `thm4_nondiagonal_fin3_witness`,
  `analyticalVolumeSum_fin_two`, `analyticalVolumeSum_fin_two_self`,
  `analyticalVolumeSum_fin_three`,
  `\label{eq:e220250}`–`\label{eq:e220252}`, `\label{eq:e220275}`–`\label{eq:e220276}`).

## Main declarations

- `Papers.arxiv_2210_08480.volumeFactorSum_eq_analyticalVolumeSum`: inductive equivalence for
  `N ≥ n`.
- `Papers.arxiv_2210_08480.analyticalVolumeSum_eq_sum_powersetCard`,
  `Papers.arxiv_2210_08480.analyticalVolumeSum_eq_phiFull_add_sum`,
  `Papers.arxiv_2210_08480.analyticalVolumeSum_compl`,
  `Papers.arxiv_2210_08480.phiFactor_mul_compl_eq_signed_crossFactor_mul_phiFull`,
  `Papers.arxiv_2210_08480.errata_eq45_crossFactor_sign_counterexample`: equivalent forms and
  `\label{eq:e220245}` sign repair (`\label{eq:e220243}`–`\label{eq:e220245}`).
- `Papers.arxiv_2210_08480.volumeReal_singleInputReachableRegion_diagonal_eq_analyticalVolumeSum`,
  `Papers.arxiv_2210_08480.volumeReal_singleInputReachableRegion_eq_analyticalVolumeSum`,
  `Papers.arxiv_2210_08480.thm4_nondiagonal_fin3_witness`,
  `Papers.arxiv_2210_08480.analyticalVolumeSum_fin_two`,
  `Papers.arxiv_2210_08480.analyticalVolumeSum_fin_two_self`,
  `Papers.arxiv_2210_08480.analyticalVolumeSum_fin_three`: Theorem 4 and `n = 2, 3` formulas.

## Source correspondence

Source file: `paper13_2.tex` (`arXiv:2210.08480v1`).

- `\label{th:t22020104}`, `\label{eq:e220242}`–`\label{eq:e220245}`:
  `Papers.arxiv_2210_08480.volumeReal_singleInputReachableRegion_diagonal_eq_analyticalVolumeSum`,
  `Papers.arxiv_2210_08480.volumeReal_singleInputReachableRegion_eq_analyticalVolumeSum`,
  `Papers.arxiv_2210_08480.thm4_nondiagonal_fin3_witness`,
  `Papers.arxiv_2210_08480.volumeFactorSum_eq_analyticalVolumeSum`,
  `Papers.arxiv_2210_08480.analyticalVolumeSum_eq_sum_powersetCard`,
  `Papers.arxiv_2210_08480.analyticalVolumeSum_eq_phiFull_add_sum`,
  `Papers.arxiv_2210_08480.analyticalVolumeSum_compl`,
  `Papers.arxiv_2210_08480.phiFactor_mul_compl_eq_signed_crossFactor_mul_phiFull`.
- `\label{eq:e220250}`–`\label{eq:e220252}`, `\label{eq:e220265}`–`\label{eq:e220276}`:
  `Papers.arxiv_2210_08480.analyticalVolumeSum_fin_two`,
  `Papers.arxiv_2210_08480.analyticalVolumeSum_fin_two_self`,
  `Papers.arxiv_2210_08480.analyticalVolumeSum_fin_three`.

## Formalization Notes

- In `\label{eq:e220245}`, `Φ_J Φ_{Jᶜ}` is written as `F_J^{Jᶜ} Φ_{1 ⋯ n}`, omitting the inversion
  sign `(-1)^{|(J ×ˢ Jᶜ).filter (p.2 < p.1)|}` arising from pairs `(i, k) ∈ J ×ˢ Jᶜ` with `k < i`.
  `phiFactor_mul_compl_eq_signed_crossFactor_mul_phiFull` proves the signed identity and
  `errata_eq45_crossFactor_sign_counterexample` refutes the unsigned display at `n = 2, N = 2`,
  `λ = (1/3, 1/2)` (satisfying all Theorem 4 hypotheses: `analyticalVolumeSum = 1/6` vs `5/3`).
-/

public section

namespace Papers.arxiv_2210_08480

open Set Finset Matrix MeasureTheory Filter Topology

/-! ### 1. Inductive step `N ≥ n` (`\label{eq:e220243}`, `\label{eq:e220265}`–`74`) -/

private def succAboveEmb {m : ℕ} (q : Fin (m + 1)) : Fin m ↪o Fin (m + 1) :=
  OrderEmbedding.ofStrictMono q.succAbove (fun _ _ hij ↦ Fin.succAbove_lt_succAbove_iff.mpr hij)

@[simp]
private lemma succAboveEmb_apply {m : ℕ} (q : Fin (m + 1)) (r : Fin m) :
    (succAboveEmb q).toEmbedding r = q.succAbove r := rfl

private lemma compl_map_succAbove {m : ℕ} (q : Fin (m + 1)) (S : Finset (Fin m)) :
    (S.map (succAboveEmb q).toEmbedding)ᶜ =
      insert q (Sᶜ.map (succAboveEmb q).toEmbedding) := by
  ext x
  by_cases hxq : x = q
  · subst hxq; simp [Fin.succAbove_ne]
  · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hxq
    simp [Fin.succAbove_ne, Fin.succAbove_right_injective.eq_iff]

private lemma signCoeff_succAbove_rel {m : ℕ} (q : Fin (m + 1)) (S : Finset (Fin m)) :
    (-1 : ℝ) ^ ((q : ℕ) + 2) * signCoeff m S =
      signCoeff (m + 1) (S.map (succAboveEmb q).toEmbedding) *
        (-1 : ℝ) ^ (((S.map (succAboveEmb q).toEmbedding)ᶜ).filter (fun i ↦ i < q)).card := by
  let J := S.map (succAboveEmb q).toEmbedding
  have hJ_card : J.card = S.card := Finset.card_map _
  have hsum_J : ∑ i ∈ J, ((i : ℕ) + 1) =
      (∑ r ∈ S, ((r : ℕ) + 1)) + (J.filter (fun i ↦ q < i)).card := by
    have hgt_eq : J.filter (fun i ↦ q < i) =
        (S.filter (fun r : Fin m ↦ (q : ℕ) ≤ (r : ℕ))).map (succAboveEmb q).toEmbedding := by
      ext x; simp only [J, Finset.mem_filter, Finset.mem_map, succAboveEmb_apply]
      constructor
      · rintro ⟨⟨r, hrS, rfl⟩, hlt⟩
        refine ⟨r, ⟨hrS, ?_⟩, rfl⟩
        by_contra hnot; push Not at hnot
        have h1 := congrArg Fin.val (Fin.succAbove_of_castSucc_lt q r hnot)
        have h2 : (q : ℕ) < (q.succAbove r : ℕ) := hlt
        simp at h1; omega
      · rintro ⟨r, ⟨hrS, hle⟩, rfl⟩
        have h1 := congrArg Fin.val (Fin.succAbove_of_le_castSucc q r hle)
        simp at h1; exact ⟨⟨r, hrS, rfl⟩, by change (q : ℕ) < (q.succAbove r : ℕ); omega⟩
    rw [hgt_eq, Finset.card_map, Finset.sum_map, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [succAboveEmb_apply]
    split_ifs with hqr
    · have h1 := congrArg Fin.val (Fin.succAbove_of_le_castSucc q r hqr); simp at h1; omega
    · push Not at hqr
      have h1 := congrArg Fin.val (Fin.succAbove_of_castSucc_lt q r hqr); simp at h1; omega
  have hJc_lt : (Jᶜ.filter (fun i ↦ i < q)).card + S.card =
      (q : ℕ) + (J.filter (fun i ↦ q < i)).card := by
    have hunion : J.filter (fun i ↦ i < q) ∪ Jᶜ.filter (fun i ↦ i < q) =
        Finset.univ.filter (fun i : Fin (m + 1) ↦ i < q) := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ,
        true_and]; tauto
    have hdisj : Disjoint (J.filter (fun i ↦ i < q)) (Jᶜ.filter (fun i ↦ i < q)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_compl.mp (Finset.mem_filter.mp h2).1) (Finset.mem_filter.mp h1).1
    have hq_card : (Finset.univ.filter (fun i : Fin (m + 1) ↦ i < q)).card = (q : ℕ) := by
      rw [← Fin.card_Iio q]; congr 1; ext i; simp
    have hJ_split : (J.filter (fun i ↦ i < q)).card + (J.filter (fun i ↦ q < i)).card = S.card := by
      have hu : J.filter (fun i ↦ i < q) ∪ J.filter (fun i ↦ q < i) = J := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter]
        refine ⟨fun h ↦ h.elim And.left And.left, fun hiJ ↦ ?_⟩
        have hne : i ≠ q := by
          obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hiJ; exact Fin.succAbove_ne q r
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hiJ, hlt⟩
        · exact Or.inr ⟨hiJ, hgt⟩
      have hcard := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_gt h1 h2), hJ_card] at hcard
      exact hcard
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, hq_card] at htot; omega
  simp only [signCoeff_def, ← pow_add, J, hJ_card, hsum_J]
  have hle1 := sum_index_le_mul_card S
  have hmul : (m + 1 + 1) * S.card = (m + 1) * S.card + S.card := by ring
  have hflt : (J.filter (fun i ↦ q < i)).card ≤ S.card := by
    rw [← hJ_card]; exact Finset.card_filter_le _ _
  rw [hmul]
  set A := (m + 1) * S.card; set B := ∑ r ∈ S, ((r : ℕ) + 1); set C := S.card
  set D' := (J.filter (fun i ↦ q < i)).card; set E := (Jᶜ.filter (fun i ↦ i < q)).card
  set Q := (q : ℕ)
  rw [show Q + 2 + (A - B) = (A + C - (B + D') + E) + 2 by omega, pow_add, neg_one_sq, mul_one]

/-- **Theorem 4 (`\label{eq:e220243}`, `\label{eq:e220265}`–`\label{eq:e220274}`)**: for all
`N ≥ n` and any eigenvalue tuple `lam : Fin n → ℝ` with `λ_i ≠ 1` and `λ_i ≠ λ_j`, `λ_i λ_j ≠ 1`
for `i < j`, the quasi-Vandermonde determinant sum `volumeFactorSum N lam` equals the analytical
subset sum `analyticalVolumeSum N lam`. -/
theorem volumeFactorSum_eq_analyticalVolumeSum :
    ∀ {n N : ℕ} (lam : Fin n → ℝ),
      (∀ i, lam i ≠ 1) → (∀ i j, i < j → lam i ≠ lam j ∧ lam i * lam j ≠ 1) →
      n ≤ N → volumeFactorSum N lam = analyticalVolumeSum N lam
  | 0, N, lam, _, _, _ => by
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide
    rw [volumeFactorSum_fin_zero, analyticalVolumeSum_def, huniv, Finset.sum_singleton]; simp
  | m + 1, 0, lam, _, _, hN => by omega
  | m + 1, k + 1, lam, h1, h2, hN => by
    by_cases hkn : k = m
    · subst hkn
      rw [volumeFactorSum_self, analyticalVolumeSum_self lam h1 (fun i j hij ↦ (h2 i j hij).2)]
    · have hkm1 : m + 1 ≤ k := by omega
      have hkm : m ≤ k := by omega
      rw [volumeFactorSum_first_col_rec k lam,
        volumeFactorSum_eq_analyticalVolumeSum lam h1 h2 hkm1]
      have hih_sub : ∀ q : Fin (m + 1),
          volumeFactorSum k (lam ∘ q.succAbove) = analyticalVolumeSum k (lam ∘ q.succAbove) :=
        fun q ↦ volumeFactorSum_eq_analyticalVolumeSum (lam ∘ q.succAbove)
          (fun r ↦ h1 (q.succAbove r))
          (fun r s hrs ↦ h2 (q.succAbove r) (q.succAbove s)
            (Fin.succAbove_lt_succAbove_iff.mpr hrs)) hkm
      simp_rw [hih_sub]
      have hfirst : upsilonProd lam Finset.univ * analyticalVolumeSum k lam =
          ∑ J : Finset (Fin (m + 1)),
            signCoeff (m + 1) J * upsilonPow lam J (k + 1) * phiFactor lam J *
              (upsilonProd lam Jᶜ * phiFactor lam Jᶜ) := by
        rw [analyticalVolumeSum_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        have hups : upsilonProd lam Finset.univ = upsilonProd lam J * upsilonProd lam Jᶜ := by
          rw [upsilonProd_def, upsilonProd_def, upsilonProd_def, Finset.prod_mul_prod_compl]
        have hpow : upsilonProd lam J * upsilonPow lam J k = upsilonPow lam J (k + 1) := by
          simp [upsilonProd_def, upsilonPow_def, pow_succ', ← Finset.prod_mul_distrib]
        linear_combination
          (signCoeff (m + 1) J * upsilonPow lam J k * phiFactor lam J * phiFactor lam Jᶜ) * hups +
          (signCoeff (m + 1) J * phiFactor lam J * upsilonProd lam Jᶜ * phiFactor lam Jᶜ) * hpow
      have hsecond : (∑ q : Fin (m + 1), (-1 : ℝ) ^ ((q : ℕ) + 2) *
            upsilonProd lam (Finset.univ.erase q) * analyticalVolumeSum k (lam ∘ q.succAbove)) =
          ∑ J : Finset (Fin (m + 1)),
            signCoeff (m + 1) J * upsilonPow lam J (k + 1) * phiFactor lam J *
              ((1 - upsilonProd lam Jᶜ) * phiFactor lam Jᶜ) := by
        let Sig := (Finset.univ : Finset (Finset (Fin (m + 1)))).sigma (fun J ↦ Jᶜ)
        have hpair : (∑ q : Fin (m + 1), (-1 : ℝ) ^ ((q : ℕ) + 2) *
              upsilonProd lam (Finset.univ.erase q) * analyticalVolumeSum k (lam ∘ q.succAbove)) =
            ∑ p ∈ Sig,
              signCoeff (m + 1) p.1 * upsilonPow lam p.1 (k + 1) * phiFactor lam p.1 *
                ((-1 : ℝ) ^ (p.1ᶜ.filter (fun i ↦ i < p.2)).card *
                  upsilonProd lam (p.1ᶜ.erase p.2) * phiFactor lam (p.1ᶜ.erase p.2)) := by
          simp_rw [analyticalVolumeSum_def, Finset.mul_sum]
          rw [← Finset.sum_product']
          refine Finset.sum_bij
            (fun (x : Fin (m + 1) × Finset (Fin m)) _ ↦
              ⟨x.2.map (succAboveEmb x.1).toEmbedding, x.1⟩)
            (fun x _ ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _, by simp [Fin.succAbove_ne]⟩)
            (fun x₁ _ x₂ _ h ↦ ?_)
            (fun p hp ↦ ?_)
            (fun x _ ↦ ?_)
          · have hq : x₁.1 = x₂.1 := congrArg Sigma.snd h
            rcases x₁ with ⟨q₁, S₁⟩; rcases x₂ with ⟨q₂, S₂⟩
            dsimp at hq; subst hq
            have hJ : S₁.map (succAboveEmb q₁).toEmbedding = S₂.map (succAboveEmb q₁).toEmbedding :=
              congrArg Sigma.fst h
            exact Prod.ext rfl (Finset.map_injective (succAboveEmb q₁).toEmbedding hJ)
          · rcases p with ⟨J, q⟩
            have hqJ : q ∉ J := Finset.mem_compl.mp (Finset.mem_sigma.mp hp).2
            refine ⟨(q, J.preimage (succAboveEmb q).toEmbedding
              (fun a _ b _ h ↦ (succAboveEmb q).injective h)), Finset.mem_univ _, ?_⟩
            have hmap : (J.preimage (succAboveEmb q).toEmbedding
                (fun a _ b _ h ↦ (succAboveEmb q).injective h)).map (succAboveEmb q).toEmbedding =
                J := by
              ext y
              by_cases hyq : y = q
              · subst hyq; simp [Fin.succAbove_ne, hqJ]
              · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hyq
                rw [Finset.mem_map]
                constructor
                · rintro ⟨s, hs, hs_eq⟩
                  rw [succAboveEmb_apply] at hs_eq
                  rw [← hs_eq]; exact Finset.mem_preimage.mp hs
                · intro hmem
                  refine ⟨r, Finset.mem_preimage.mpr ?_, succAboveEmb_apply q r⟩
                  simpa [succAboveEmb_apply] using hmem
            exact Sigma.ext hmap (heq_of_eq rfl)
          · rcases x with ⟨q, S⟩
            let J := S.map (succAboveEmb q).toEmbedding
            have hq_not : q ∉ J := by simp [J, Fin.succAbove_ne]
            have hJc_erase : Jᶜ.erase q = Sᶜ.map (succAboveEmb q).toEmbedding := by
              rw [compl_map_succAbove q S, Finset.erase_insert (by simp [Fin.succAbove_ne])]
            have hups_erase : upsilonProd lam (Finset.univ.erase q) =
                upsilonProd lam J * upsilonProd lam (Jᶜ.erase q) := by
              have hu : Finset.univ.erase q = J ∪ Jᶜ.erase q := by
                ext y; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
                  Finset.mem_compl]
                refine ⟨fun hyq ↦ ?_, fun h ↦ h.elim (fun hyJ hyq ↦ hq_not (hyq ▸ hyJ)) And.left⟩
                by_cases hyJ : y ∈ J
                · exact Or.inl hyJ
                · exact Or.inr ⟨hyq, hyJ⟩
              rw [upsilonProd_def, hu, Finset.prod_union (Finset.disjoint_left.mpr
                fun y hyJ hyJc ↦ (Finset.mem_compl.mp (Finset.mem_erase.mp hyJc).2) hyJ)]
              simp only [upsilonProd_def]
            have hups_k : upsilonPow (lam ∘ q.succAbove) S k = upsilonPow lam J k := by
              simp [J, upsilonPow_def, Finset.prod_map]
            have hpow_k1 : upsilonProd lam J * upsilonPow lam J k = upsilonPow lam J (k + 1) := by
              simp [upsilonProd_def, upsilonPow_def, pow_succ', ← Finset.prod_mul_distrib]
            have hphi_S : phiFactor (lam ∘ q.succAbove) S = phiFactor lam J := by
              rw [← phiFactor_comp_orderEmbedding]; rfl
            have hphi_Sc : phiFactor (lam ∘ q.succAbove) Sᶜ = phiFactor lam (Jᶜ.erase q) := by
              rw [hJc_erase, ← phiFactor_comp_orderEmbedding]; rfl
            have hsign := signCoeff_succAbove_rel q S
            rw [hups_erase, hups_k, hphi_S, hphi_Sc]
            calc (-1 : ℝ) ^ ((q : ℕ) + 2) * (upsilonProd lam J * upsilonProd lam (Jᶜ.erase q)) *
                  (signCoeff m S * upsilonPow lam J k * phiFactor lam J *
                    phiFactor lam (Jᶜ.erase q))
                = ((-1 : ℝ) ^ ((q : ℕ) + 2) * signCoeff m S) *
                    (upsilonProd lam J * upsilonPow lam J k) * phiFactor lam J *
                    upsilonProd lam (Jᶜ.erase q) * phiFactor lam (Jᶜ.erase q) := by ring
              _ = signCoeff (m + 1) J * upsilonPow lam J (k + 1) * phiFactor lam J *
                    ((-1 : ℝ) ^ (Jᶜ.filter (fun i ↦ i < q)).card *
                      upsilonProd lam (Jᶜ.erase q) * phiFactor lam (Jᶜ.erase q)) := by
                    rw [hsign, hpow_k1]; ring
        rw [hpair, Finset.sum_sigma]
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        have hfac : (∑ s ∈ Jᶜ, signCoeff (m + 1) J * upsilonPow lam J (k + 1) * phiFactor lam J *
              ((-1 : ℝ) ^ (Jᶜ.filter (fun i ↦ i < s)).card *
                upsilonProd lam (Jᶜ.erase s) * phiFactor lam (Jᶜ.erase s))) =
            (signCoeff (m + 1) J * upsilonPow lam J (k + 1) * phiFactor lam J) *
              ∑ s ∈ Jᶜ, (-1 : ℝ) ^ (Jᶜ.filter (fun i ↦ i < s)).card *
                upsilonProd lam (Jᶜ.erase s) * phiFactor lam (Jᶜ.erase s) :=
          (Finset.mul_sum _ _ _).symm
        rw [hfac,
          ← one_sub_upsilonProd_mul_phiFactor lam Jᶜ (fun i _ ↦ sub_ne_zero.mpr (h1 i).symm)
            (fun i _ j _ hij ↦ sub_ne_zero.mpr (h2 i j hij).2.symm)]
      rw [hfirst, hsecond, ← Finset.sum_add_distrib, analyticalVolumeSum_def]
      refine Finset.sum_congr rfl fun J _ ↦ by ring

/-! ### 2. Equivalent subset-sum forms and `\label{eq:e220245}` sign erratum -/

/-- **Cardinality-stratified form of `analyticalVolumeSum`**: partitions
the sum over `J ⊆ Fin n` by subset size `s ∈ {0, …, n}`. -/
theorem analyticalVolumeSum_eq_sum_powersetCard {n : ℕ} (N : ℕ) (lam : Fin n → ℝ) :
    analyticalVolumeSum N lam =
      ∑ s ∈ Finset.range (n + 1),
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          signCoeff n J * upsilonPow lam J N * phiFactor lam J * phiFactor lam Jᶜ := by
  rw [analyticalVolumeSum_def,
    ← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
      (fun J _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ J)))]
  simp only [Fintype.card_fin]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext J; simp [eq_comm]

/-- **`s = 0` separated form of `analyticalVolumeSum`**: separates out the
`∅` term `Φ_{λ_1 ⋯ λ_n}` from `∑_{s=1}^n ∑_{|J|=s} ...`. -/
theorem analyticalVolumeSum_eq_phiFull_add_sum {n : ℕ} (N : ℕ) (lam : Fin n → ℝ) :
    analyticalVolumeSum N lam =
      phiFull lam +
        ∑ s ∈ Finset.Icc 1 n,
          ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            signCoeff n J * upsilonPow lam J N * phiFactor lam J * phiFactor lam Jᶜ := by
  rw [analyticalVolumeSum_eq_sum_powersetCard, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
  simp only [Finset.powersetCard_zero, Finset.sum_singleton, signCoeff_empty, upsilonPow_empty,
    phiFactor_empty, Finset.compl_empty, one_mul, mul_one, phiFull_def]
  congr 1

/-- **Complement sign relation**:
`c_{Jᶜ}^{(n)} = (-1)^{n(n+1)/2} c_J^{(n)}`. -/
theorem signCoeff_compl (n : ℕ) (J : Finset (Fin n)) :
    signCoeff n Jᶜ = (-1 : ℝ) ^ (n * (n + 1) / 2) * signCoeff n J := by
  have htwo_sum : ∀ m : ℕ, 2 * (∑ i : Fin m, ((i : ℕ) + 1)) = m * (m + 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc, Fin.val_last]
      change 2 * ((∑ i : Fin k, ((i : ℕ) + 1)) + (k + 1)) = (k + 1) * (k + 1 + 1)
      rw [mul_add, ih]; ring
  have htwo := htwo_sum n
  have hdiv : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
  have hsum_split : (∑ i ∈ J, ((i : ℕ) + 1)) + (∑ i ∈ Jᶜ, ((i : ℕ) + 1)) = n * (n + 1) / 2 := by
    rw [Finset.sum_add_sum_compl]; omega
  have hcard_split : J.card + Jᶜ.card = n := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hle1 := sum_index_le_mul_card J
  have hle2 := sum_index_le_mul_card Jᶜ
  have hexp : ((n + 1) * J.card - ∑ i ∈ J, ((i : ℕ) + 1)) +
      ((n + 1) * Jᶜ.card - ∑ i ∈ Jᶜ, ((i : ℕ) + 1)) = n * (n + 1) / 2 := by
    have hmul : (n + 1) * J.card + (n + 1) * Jᶜ.card = n * (n + 1) := by
      rw [← mul_add, hcard_split]; ring
    omega
  have hprod : signCoeff n J * signCoeff n Jᶜ = (-1 : ℝ) ^ (n * (n + 1) / 2) := by
    simp only [signCoeff_def, ← pow_add, hexp]
  have hsq : signCoeff n J * signCoeff n J = 1 := by
    simp only [signCoeff_def, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  linear_combination signCoeff n J * hprod - signCoeff n Jᶜ * hsq

/-- **Complement-reindexed form of `analyticalVolumeSum`**:
`∑_{J ⊆ Fin n} c_{Jᶜ}^{(n)} Υ_{Jᶜ}^N Φ_J Φ_{Jᶜ}`. -/
theorem analyticalVolumeSum_compl {n : ℕ} (N : ℕ) (lam : Fin n → ℝ) :
    analyticalVolumeSum N lam =
      ∑ J : Finset (Fin n),
        signCoeff n Jᶜ * upsilonPow lam Jᶜ N * phiFactor lam J * phiFactor lam Jᶜ := by
  rw [analyticalVolumeSum_def]
  refine (Finset.sum_bij (fun (J : Finset (Fin n)) _ ↦ Jᶜ)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ compl_injective h)
    (fun J _ ↦ ⟨Jᶜ, Finset.mem_univ _, compl_compl J⟩) (fun _ _ ↦ rfl)).symm.trans ?_
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [compl_compl]; ring

/-- **Repaired cross-factor identity**:
`Φ_J Φ_{Jᶜ} = (-1)^{|(J ×ˢ Jᶜ).filter (p.2 < p.1)|} F_J^{Jᶜ} Φ_{1 ⋯ n}`. -/
theorem phiFactor_mul_compl_eq_signed_crossFactor_mul_phiFull {K : Type*} [Field K] {n : ℕ}
    (lam : Fin n → K) (J : Finset (Fin n))
    (hsep : ∀ i j : Fin n, i < j → lam j - lam i ≠ 0 ∧ 1 - lam i * lam j ≠ 0) :
    phiFactor lam J * phiFactor lam Jᶜ =
      (-1 : K) ^ ((J ×ˢ Jᶜ).filter (fun p : Fin n × Fin n ↦ p.2 < p.1)).card *
        crossFactor lam J Jᶜ * phiFull lam := by
  let f : Fin n → Fin n → K := fun i k ↦ (lam k - lam i) / (1 - lam i * lam k)
  let g : Fin n → Fin n → K := fun i k ↦ (1 - lam i * lam k) / (lam k - lam i)
  have h1 : (∏ i ∈ J, 1 / (1 - lam i)) * (∏ i ∈ Jᶜ, 1 / (1 - lam i)) =
      ∏ i : Fin n, 1 / (1 - lam i) := Finset.prod_mul_prod_compl J (fun i ↦ 1 / (1 - lam i))
  let P_all := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let P_JJ := (J ×ˢ J).filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let P_Cc := (Jᶜ ×ˢ Jᶜ).filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let P_JC := (J ×ˢ Jᶜ).filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let P_CJ := (Jᶜ ×ˢ J).filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  have hprod_pairs : ∀ S : Finset (Fin n),
      (∏ i ∈ S, ∏ k ∈ S.filter (fun k ↦ i < k), f i k) =
        ∏ p ∈ (S ×ˢ S).filter (fun p : Fin n × Fin n ↦ p.1 < p.2), f p.1 p.2 := fun S ↦ by
    rw [Finset.prod_filter, Finset.prod_product]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_filter]
  have hP_part : P_all = (P_JJ ∪ P_Cc) ∪ (P_JC ∪ P_CJ) := by
    ext ⟨i, k⟩
    simp only [P_all, P_JJ, P_Cc, P_JC, P_CJ, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, Finset.mem_compl, true_and]
    by_cases hi : i ∈ J <;> by_cases hk : k ∈ J <;> simp [hi, hk]
  have hdisj1 : Disjoint (P_JJ ∪ P_Cc) (P_JC ∪ P_CJ) := by
    rw [Finset.disjoint_left]
    rintro ⟨i, k⟩ h1' h2'
    simp only [P_JJ, P_Cc, P_JC, P_CJ, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_compl] at h1' h2'
    rcases h1' with ⟨⟨hi, hk⟩, _⟩ | ⟨⟨hi, hk⟩, _⟩ <;>
      rcases h2' with ⟨⟨hi', hk'⟩, _⟩ | ⟨⟨hi', hk'⟩, _⟩ <;> contradiction
  have hdisj2 : Disjoint P_JJ P_Cc := by
    rw [Finset.disjoint_left]
    rintro ⟨i, k⟩ h1' h2'
    simp only [P_JJ, P_Cc, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at h1' h2'
    exact h2'.1.1 h1'.1.1
  have hdisj3 : Disjoint P_JC P_CJ := by
    rw [Finset.disjoint_left]
    rintro ⟨i, k⟩ h1' h2'
    simp only [P_JC, P_CJ, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at h1' h2'
    exact h2'.1.1 h1'.1.1
  let swapEmb : (Fin n × Fin n) ↪ (Fin n × Fin n) :=
    { toFun := Prod.swap, inj' := Prod.swap_injective }
  have hcross_part : J ×ˢ Jᶜ = P_JC ∪ P_CJ.map swapEmb := by
    ext ⟨i, k⟩
    simp only [P_JC, P_CJ, swapEmb, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_compl, Finset.mem_map, Function.Embedding.coeFn_mk, Prod.exists, Prod.swap_prod_mk]
    constructor
    · rintro ⟨hi, hk⟩
      have hne : i ≠ k := fun h ↦ hk (h ▸ hi)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨⟨hi, hk⟩, hlt⟩
      · exact Or.inr ⟨k, i, ⟨⟨hk, hi⟩, hgt⟩, rfl⟩
    · rintro (⟨⟨hi, hk⟩, _⟩ | ⟨a, b, ⟨⟨hb, ha⟩, _⟩, hswap⟩)
      · exact ⟨hi, hk⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hswap; exact ⟨ha, hb⟩
  have hcross_disj : Disjoint P_JC (P_CJ.map swapEmb) := by
    rw [Finset.disjoint_left]
    rintro ⟨i, k⟩ h1' h2'
    simp only [P_JC, P_CJ, swapEmb, Finset.mem_filter, Finset.mem_product, Finset.mem_map,
      Function.Embedding.coeFn_mk, Prod.exists, Prod.swap_prod_mk] at h1' h2'
    rcases h2' with ⟨a, b, ⟨_, hba⟩, hswap⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hswap
    exact not_lt_of_gt h1'.2 hba
  have hinv_card : ((J ×ˢ Jᶜ).filter (fun p : Fin n × Fin n ↦ p.2 < p.1)).card = P_CJ.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap)
      (fun ⟨i, k⟩ hp ↦ by
        simp only [P_CJ, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun ⟨a, b⟩ hp ↦ by
        simp only [P_CJ, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨(b, a), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩)
  have hcancel_JC : (∏ p ∈ P_JC, g p.1 p.2) * (∏ p ∈ P_JC, f p.1 p.2) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p hp ↦ ?_
    obtain ⟨hsub, hden⟩ := hsep p.1 p.2 (Finset.mem_filter.mp hp).2
    dsimp [g, f]; rw [div_mul_div_cancel₀ hsub, div_self hden]
  have hcancel_CJ : (∏ p ∈ P_CJ, g p.2 p.1) * (∏ p ∈ P_CJ, f p.1 p.2) =
      (-1 : K) ^ P_CJ.card := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    obtain ⟨hsub, hden⟩ := hsep p.1 p.2 (Finset.mem_filter.mp hp).2
    dsimp [g, f]
    have h1'' : 1 - lam p.2 * lam p.1 = 1 - lam p.1 * lam p.2 := by ring
    have h2'' : lam p.1 - lam p.2 = -(lam p.2 - lam p.1) := by ring
    rw [h1'', h2'', div_neg, neg_mul, div_mul_div_cancel₀ hsub, div_self hden]
  have hcross_eq : crossFactor lam J Jᶜ =
      (∏ p ∈ P_JC, g p.1 p.2) * (∏ p ∈ P_CJ, g p.2 p.1) := by
    rw [crossFactor_def, ← Finset.prod_product', hcross_part,
      Finset.prod_union hcross_disj, Finset.prod_map]; rfl
  have hfull_eq : phiFull lam =
      ((∏ p ∈ P_JJ, f p.1 p.2) * (∏ p ∈ P_Cc, f p.1 p.2)) *
        ((∏ p ∈ P_JC, f p.1 p.2) * (∏ p ∈ P_CJ, f p.1 p.2)) *
        (∏ i : Fin n, 1 / (1 - lam i)) := by
    rw [phiFull_def, phiFactor_def, hprod_pairs Finset.univ]
    change (∏ p ∈ P_all, f p.1 p.2) * (∏ i : Fin n, 1 / (1 - lam i)) = _
    rw [hP_part, Finset.prod_union hdisj1, Finset.prod_union hdisj2, Finset.prod_union hdisj3]
  rw [phiFactor_def, phiFactor_def, hprod_pairs J, hprod_pairs Jᶜ, hcross_eq, hfull_eq, ← h1,
    hinv_card]
  have hsign_sq : (-1 : K) ^ P_CJ.card * (-1 : K) ^ P_CJ.card = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc ((∏ p ∈ P_JJ, f p.1 p.2) * ∏ i ∈ J, 1 / (1 - lam i)) *
        ((∏ p ∈ P_Cc, f p.1 p.2) * ∏ i ∈ Jᶜ, 1 / (1 - lam i))
      = (-1 : K) ^ P_CJ.card * (-1 : K) ^ P_CJ.card *
          (((∏ p ∈ P_JC, g p.1 p.2) * (∏ p ∈ P_JC, f p.1 p.2)) *
            ((∏ p ∈ P_JJ, f p.1 p.2) * (∏ p ∈ P_Cc, f p.1 p.2)) *
            ((∏ i ∈ J, 1 / (1 - lam i)) * (∏ i ∈ Jᶜ, 1 / (1 - lam i)))) := by
          rw [hsign_sq, hcancel_JC]; ring
    _ = (-1 : K) ^ P_CJ.card *
          ((∏ p ∈ P_JC, g p.1 p.2) * (∏ p ∈ P_CJ, g p.2 p.1)) *
          (((∏ p ∈ P_JJ, f p.1 p.2) * (∏ p ∈ P_Cc, f p.1 p.2)) *
            ((∏ p ∈ P_JC, f p.1 p.2) * (∏ p ∈ P_CJ, f p.1 p.2)) *
            ((∏ i ∈ J, 1 / (1 - lam i)) * (∏ i ∈ Jᶜ, 1 / (1 - lam i)))) := by
          rw [← hcancel_CJ]; ring

/-- **Counterexample to the unsigned cross-factor display in `\label{eq:e220245}`**: for
`n = 2, N = 2, λ = (1/3, 1/2)` (satisfying `0 < λ_0 < λ_1` and all Theorem 4 hypotheses),
`analyticalVolumeSum 2 (![1/3, 1/2]) = 1/6`, whereas the unsigned `\label{eq:e220245}` sum
evaluates to `5/3 ≠ 1/6`. -/
theorem errata_eq45_crossFactor_sign_counterexample :
    let lam : Fin 2 → ℝ := ![1 / 3, 1 / 2]
    (∀ i, 0 < lam i) ∧ StrictMono lam ∧
      analyticalVolumeSum 2 lam = 1 / 6 ∧
      (∑ J : Finset (Fin 2),
        signCoeff 2 J * upsilonPow lam J 2 * crossFactor lam J Jᶜ * phiFull lam) = 5 / 3 ∧
      analyticalVolumeSum 2 lam ≠
        ∑ J : Finset (Fin 2),
          signCoeff 2 J * upsilonPow lam J 2 * crossFactor lam J Jᶜ * phiFull lam := by
  dsimp only
  let lam : Fin 2 → ℝ := ![1 / 3, 1 / 2]
  have hpos : ∀ i, 0 < lam i := fun i ↦ by fin_cases i <;> simp [lam]
  have hmono : StrictMono lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> revert hij <;> simp [lam]; norm_num
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have h0c : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  have h1c : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
  have h01c : ({0, 1} : Finset (Fin 2))ᶜ = ∅ := by decide
  have hphi_full : phiFull lam = 3 / 5 := by
    rw [phiFull_def, phiFactor_def, Fin.prod_univ_two, Fin.prod_univ_two]
    have hf0 : (Finset.univ.filter (fun k : Fin 2 ↦ (0 : Fin 2) < k)) = {1} := by decide
    have hf1 : (Finset.univ.filter (fun k : Fin 2 ↦ (1 : Fin 2) < k)) = ∅ := by decide
    rw [hf0, hf1, Finset.prod_singleton, Finset.prod_empty]
    simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have h1 : analyticalVolumeSum 2 lam = 1 / 6 := by
    rw [analyticalVolumeSum_self lam
      (fun i ↦ by fin_cases i <;> simp [lam])
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> revert hij <;> simp [lam]; norm_num)]
    rw [Fin.prod_univ_two]
    have hf0 : (Finset.univ.filter (fun k : Fin 2 ↦ (0 : Fin 2) < k)) = {1} := by decide
    have hf1 : (Finset.univ.filter (fun k : Fin 2 ↦ (1 : Fin 2) < k)) = ∅ := by decide
    rw [hf0, hf1, Finset.prod_singleton, Finset.prod_empty]
    simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have h2 : (∑ J : Finset (Fin 2),
      signCoeff 2 J * upsilonPow lam J 2 * crossFactor lam J Jᶜ * phiFull lam) = 5 / 3 := by
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, Finset.compl_empty, h0c, h1c, h01c]
    simp only [signCoeff_def, upsilonPow_def, crossFactor_def, hphi_full]
    norm_num [lam]
  exact ⟨hpos, hmono, h1, h2, by rw [h1, h2]; norm_num⟩

/-! ### 3. Main Theorem 4 and `n = 2, 3` formulas -/

/-- **Theorem 4 (diagonal case)**: for strictly
increasing positive eigenvalues `0 < λ_1 < ⋯ < λ_n` (`λ_i ≠ 1`, `λ_i λ_j ≠ 1`) and `N ≥ n`, the
Lebesgue volume of the single-input reachable region equals
`2^n |∏_{i=1}^n β_i| V_N^{λ_1 ⋯ λ_n}` expressed via `analyticalVolumeSum N lam`. -/
theorem volumeReal_singleInputReachableRegion_diagonal_eq_analyticalVolumeSum
    {n N : ℕ} {lam : Fin n → ℝ} (beta : Fin n → ℝ)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_mono : StrictMono lam)
    (hlam_ne1 : ∀ i, lam i ≠ 1) (hlam_prod_ne1 : ∀ i j, i < j → lam i * lam j ≠ 1)
    (hN : n ≤ N) :
    volume.real (singleInputReachableRegion (Matrix.diagonal lam) beta N) =
      2 ^ n * |∏ i : Fin n, beta i| * analyticalVolumeSum N lam := by
  rw [volumeReal_singleInputReachableRegion_diagonal_of_pos beta N hlam_pos hlam_mono.injective,
    abs_of_nonneg (volumeFactorSum_nonneg_of_strictMono N hlam_pos hlam_mono),
    volumeFactorSum_eq_analyticalVolumeSum lam hlam_ne1
      (fun i j hij ↦ ⟨ne_of_lt (hlam_mono hij), hlam_prod_ne1 i j hij⟩) hN]

/-- **Theorem 4 (diagonalizable LDT system)**: when
`W * A * W⁻¹ = Matrix.diagonal lam` with `IsUnit W.det`, `0 < λ_1 < ⋯ < λ_n`, `λ_i ≠ 1`,
`λ_i λ_j ≠ 1`, and `N ≥ n`, the Lebesgue volume of `singleInputReachableRegion A b N` equals
`2^n |det(W⁻¹) ∏_{i=1}^n (W b)_i| V_N^{λ_1 ⋯ λ_n}`. -/
theorem volumeReal_singleInputReachableRegion_eq_analyticalVolumeSum
    {n N : ℕ} {W A : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ} (b : Fin n → ℝ)
    (hW : IsUnit W.det) (hdiag : W * A * W⁻¹ = Matrix.diagonal lam)
    (hlam_pos : ∀ i, 0 < lam i) (hlam_mono : StrictMono lam)
    (hlam_ne1 : ∀ i, lam i ≠ 1) (hlam_prod_ne1 : ∀ i j, i < j → lam i * lam j ≠ 1)
    (hN : n ≤ N) :
    volume.real (singleInputReachableRegion A b N) =
      2 ^ n * |(W⁻¹).det * ∏ i : Fin n, (W *ᵥ b) i| * analyticalVolumeSum N lam := by
  rw [volumeReal_singleInputReachableRegion_of_conj_diagonal_pos b N hW hdiag hlam_pos
      hlam_mono.injective,
    abs_of_nonneg (volumeFactorSum_nonneg_of_strictMono N hlam_pos hlam_mono),
    volumeFactorSum_eq_analyticalVolumeSum lam hlam_ne1
      (fun i j hij ↦ ⟨ne_of_lt (hlam_mono hij), hlam_prod_ne1 i j hij⟩) hN,
    abs_mul]
  ring

/-- **Joint satisfiability witness for Theorem 4 (`n = 3, N = 3`)**: exhibits a non-diagonal
`3 × 3` matrix `A`, invertible eigenvector matrix `W`, strictly increasing eigenvalues
`λ = (1/4, 1/2, 3/4)`, and input vector `b` satisfying all hypotheses of Theorem 4 together
with the volume identity `\label{eq:e220242}`. -/
theorem thm4_nondiagonal_fin3_witness :
    let lam : Fin 3 → ℝ := ![1 / 4, 1 / 2, 3 / 4]
    let W : Matrix (Fin 3) (Fin 3) ℝ := !![1, -1, 0; 0, 1, 0; 0, 0, 1]
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![1 / 4, 1 / 4, 0; 0, 1 / 2, 0; 0, 0, 3 / 4]
    let b : Fin 3 → ℝ := ![0, 1, 1]
    A ≠ Matrix.diagonal (fun i ↦ A i i) ∧
      IsUnit W.det ∧
      W * A * W⁻¹ = Matrix.diagonal lam ∧
      (∀ i, 0 < lam i) ∧
      StrictMono lam ∧
      (∀ i, lam i ≠ 1) ∧
      (∀ i j, i < j → lam i * lam j ≠ 1) ∧
      volume.real (singleInputReachableRegion A b 3) =
        2 ^ 3 * |(W⁻¹).det * ∏ i : Fin 3, (W *ᵥ b) i| * analyticalVolumeSum 3 lam := by
  intro lam W A b
  let Winv : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 0, 1, 0; 0, 0, 1]
  have hW_Winv : W * Winv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W, Winv, Matrix.mul_apply, Fin.sum_univ_three]
  have hWinv_eq : W⁻¹ = Winv := Matrix.inv_eq_right_inv hW_Winv
  have hW_det : IsUnit W.det := by
    have h1 := congrArg Matrix.det hW_Winv
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact isUnit_iff_exists_inv.mpr ⟨Winv.det, h1⟩
  have hdiag : W * A * W⁻¹ = Matrix.diagonal lam := by
    rw [hWinv_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W, A, Winv, lam, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hnon_diag : A ≠ Matrix.diagonal (fun i ↦ A i i) := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [A] at h01
  have hpos : ∀ i, 0 < lam i := fun i ↦ by fin_cases i <;> simp [lam]
  have hmono : StrictMono lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> revert hij <;> simp [lam] <;> norm_num
  have hne1 : ∀ i, lam i ≠ 1 := fun i ↦ by fin_cases i <;> simp [lam]; norm_num
  have hprod : ∀ i j, i < j → lam i * lam j ≠ 1 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> revert hij <;> simp [lam] <;> norm_num
  exact ⟨hnon_diag, hW_det, hdiag, hpos, hmono, hne1, hprod,
    volumeReal_singleInputReachableRegion_eq_analyticalVolumeSum b hW_det hdiag hpos hmono
      hne1 hprod (le_refl 3)⟩

/-- **Explicit two-dimensional analytical volume factor**: for `n = 2`,
`V_N^{λ_1 λ_2} = ((λ_2 - λ_1)(1 - λ_1^N λ_2^N)) / ((1 - λ_1)(1 - λ_2)(1 - λ_2 λ_1)) +
  (λ_1^N - λ_2^N) / ((1 - λ_1)(1 - λ_2))`. -/
theorem analyticalVolumeSum_fin_two (N : ℕ) (lam : Fin 2 → ℝ)
    (h0 : lam 0 ≠ 1) (h1 : lam 1 ≠ 1) (h01 : lam 0 * lam 1 ≠ 1) :
    analyticalVolumeSum N lam =
      ((lam 1 - lam 0) * (1 - lam 0 ^ N * lam 1 ^ N)) /
        ((1 - lam 0) * (1 - lam 1) * (1 - lam 1 * lam 0)) +
      (lam 0 ^ N - lam 1 ^ N) / ((1 - lam 0) * (1 - lam 1)) := by
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have hall : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
  have h0c : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  have h1c : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
  have h01c : ({0, 1} : Finset (Fin 2))ᶜ = ∅ := by decide
  have hphi01 : phiFactor lam ({0, 1} : Finset (Fin 2)) =
      ((lam 1 - lam 0) / (1 - lam 0 * lam 1)) * ((1 / (1 - lam 0)) * (1 / (1 - lam 1))) := by
    rw [phiFactor_def, hall, Fin.prod_univ_two, Fin.prod_univ_two]
    have hf0 : (Finset.univ.filter (fun k : Fin 2 ↦ (0 : Fin 2) < k)) = {1} := by decide
    have hf1 : (Finset.univ.filter (fun k : Fin 2 ↦ (1 : Fin 2) < k)) = ∅ := by decide
    rw [hf0, hf1, Finset.prod_singleton, Finset.prod_empty]; ring
  have hs0 : signCoeff 2 ({0} : Finset (Fin 2)) = 1 := by simp [signCoeff_def]
  have hs1 : signCoeff 2 ({1} : Finset (Fin 2)) = -1 := by simp [signCoeff_def]
  have hs01 : signCoeff 2 ({0, 1} : Finset (Fin 2)) = -1 := by simp [signCoeff_def]; norm_num
  have hu0 : upsilonPow lam ({0} : Finset (Fin 2)) N = lam 0 ^ N := by simp [upsilonPow_def]
  have hu1 : upsilonPow lam ({1} : Finset (Fin 2)) N = lam 1 ^ N := by simp [upsilonPow_def]
  have hu01 : upsilonPow lam ({0, 1} : Finset (Fin 2)) N = lam 0 ^ N * lam 1 ^ N := by
    rw [upsilonPow_def, Finset.prod_pair (by decide)]
  rw [analyticalVolumeSum_def, huniv, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.compl_empty, h0c, h1c, h01c, signCoeff_empty, upsilonPow_empty, phiFactor_empty,
    phiFactor_singleton, phiFactor_singleton, ← hall, hphi01, hs0, hs1, hs01, hu0, hu1, hu01]
  have d0 : 1 - lam 0 ≠ 0 := sub_ne_zero.mpr h0.symm
  have d1 : 1 - lam 1 ≠ 0 := sub_ne_zero.mpr h1.symm
  have d01 : 1 - lam 0 * lam 1 ≠ 0 := sub_ne_zero.mpr h01.symm
  have d10 : 1 - lam 1 * lam 0 ≠ 0 := by rw [mul_comm]; exact d01
  field_simp [d0, d1, d01, d10]; ring

/-- **Two-dimensional `N = n = 2` specialization**:
`V_2^{λ_1 λ_2} = λ_2 - λ_1`. -/
theorem analyticalVolumeSum_fin_two_self (lam : Fin 2 → ℝ)
    (h0 : lam 0 ≠ 1) (h1 : lam 1 ≠ 1) (h01 : lam 0 * lam 1 ≠ 1) :
    analyticalVolumeSum 2 lam = lam 1 - lam 0 := by
  rw [analyticalVolumeSum_fin_two 2 lam h0 h1 h01]
  have d0 : 1 - lam 0 ≠ 0 := sub_ne_zero.mpr h0.symm
  have d1 : 1 - lam 1 ≠ 0 := sub_ne_zero.mpr h1.symm
  have d01 : 1 - lam 0 * lam 1 ≠ 0 := sub_ne_zero.mpr h01.symm
  have d10 : 1 - lam 1 * lam 0 ≠ 0 := by rw [mul_comm]; exact d01
  field_simp [d0, d1, d01, d10]; ring

/-- **Explicit three-dimensional analytical volume factor**: for `n = 3`,
`V_N^{λ_1 λ_2 λ_3} = (1 + λ_1^N λ_2^N λ_3^N) Φ_{123} - (λ_1^N + λ_2^N λ_3^N) Φ_1 Φ_{23} +
  (λ_2^N + λ_1^N λ_3^N) Φ_2 Φ_{13} - (λ_3^N + λ_1^N λ_2^N) Φ_3 Φ_{12}`. -/
theorem analyticalVolumeSum_fin_three (N : ℕ) (lam : Fin 3 → ℝ) :
    analyticalVolumeSum N lam =
      (1 + lam 0 ^ N * lam 1 ^ N * lam 2 ^ N) * phiFactor lam {0, 1, 2} -
        (lam 0 ^ N + lam 1 ^ N * lam 2 ^ N) * (phiFactor lam {0} * phiFactor lam {1, 2}) +
        (lam 1 ^ N + lam 0 ^ N * lam 2 ^ N) * (phiFactor lam {1} * phiFactor lam {0, 2}) -
        (lam 2 ^ N + lam 0 ^ N * lam 1 ^ N) * (phiFactor lam {2} * phiFactor lam {0, 1}) := by
  have huniv : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  have hall : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
  have hc0 : ({0} : Finset (Fin 3))ᶜ = {1, 2} := by decide
  have hc1 : ({1} : Finset (Fin 3))ᶜ = {0, 2} := by decide
  have hc2 : ({2} : Finset (Fin 3))ᶜ = {0, 1} := by decide
  have hc01 : ({0, 1} : Finset (Fin 3))ᶜ = {2} := by decide
  have hc02 : ({0, 2} : Finset (Fin 3))ᶜ = {1} := by decide
  have hc12 : ({1, 2} : Finset (Fin 3))ᶜ = {0} := by decide
  have hc012 : ({0, 1, 2} : Finset (Fin 3))ᶜ = ∅ := by decide
  have hs0 : signCoeff 3 ({0} : Finset (Fin 3)) = -1 := by simp [signCoeff_def]; norm_num
  have hs1 : signCoeff 3 ({1} : Finset (Fin 3)) = 1 := by simp [signCoeff_def]
  have hs2 : signCoeff 3 ({2} : Finset (Fin 3)) = -1 := by simp [signCoeff_def]
  have hs01 : signCoeff 3 ({0, 1} : Finset (Fin 3)) = -1 := by simp [signCoeff_def]; norm_num
  have hs02 : signCoeff 3 ({0, 2} : Finset (Fin 3)) = 1 := by simp [signCoeff_def]; norm_num
  have hs12 : signCoeff 3 ({1, 2} : Finset (Fin 3)) = -1 := by simp [signCoeff_def]; norm_num
  have hs012 : signCoeff 3 ({0, 1, 2} : Finset (Fin 3)) = 1 := by simp [signCoeff_def]; norm_num
  have hu0 : upsilonPow lam ({0} : Finset (Fin 3)) N = lam 0 ^ N := by simp [upsilonPow_def]
  have hu1 : upsilonPow lam ({1} : Finset (Fin 3)) N = lam 1 ^ N := by simp [upsilonPow_def]
  have hu2 : upsilonPow lam ({2} : Finset (Fin 3)) N = lam 2 ^ N := by simp [upsilonPow_def]
  have hu01 : upsilonPow lam ({0, 1} : Finset (Fin 3)) N = lam 0 ^ N * lam 1 ^ N := by
    rw [upsilonPow_def, Finset.prod_pair (by decide)]
  have hu02 : upsilonPow lam ({0, 2} : Finset (Fin 3)) N = lam 0 ^ N * lam 2 ^ N := by
    rw [upsilonPow_def, Finset.prod_pair (by decide)]
  have hu12 : upsilonPow lam ({1, 2} : Finset (Fin 3)) N = lam 1 ^ N * lam 2 ^ N := by
    rw [upsilonPow_def, Finset.prod_pair (by decide)]
  have hu012 : upsilonPow lam ({0, 1, 2} : Finset (Fin 3)) N =
      lam 0 ^ N * lam 1 ^ N * lam 2 ^ N := by
    rw [upsilonPow_def, hall, Fin.prod_univ_three]
  rw [analyticalVolumeSum_def, huniv,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.compl_empty, hc0, hc1, hc2, hc01, hc02, hc12, hc012,
    signCoeff_empty, upsilonPow_empty, phiFactor_empty, ← hall,
    hs0, hs1, hs2, hs01, hs02, hs12, hs012,
    hu0, hu1, hu2, hu01, hu02, hu12, hu012]
  ring

end Papers.arxiv_2210_08480
