module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Spiro, Sam Adriaensen, Sam Mattheus,
   "Incidence-free sets and edge domination in incidence graphs", arXiv:2211.14339,
   https://arxiv.org/abs/2211.14339, DOI: https://doi.org/10.1002/jcd.21925. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14339.GeneralBounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge-Domination and Incidence-Free Bounds for Block Designs

Formalizes Section 3 (Proposition 3.4, Corollary 3.5, and Remark 3.6:
`PropUpperBoundIF`, `CrlDesignDomIneqs`, and `RmkBoundDomSIS`) of
*Incidence-free sets and edge domination in incidence graphs*
(`arXiv:2211.14339v1`, `main.tex`, lines 319–390) on canonical
`Configuration` block design carriers `(P, L)` with `[Membership P L]`.

## Main declarations

- **Incidence-free upper bounds in block designs**:
  `Papers.arxiv_2211_14339.card_le_of_isIncidenceFree_design`,
  `Papers.arxiv_2211_14339.card_eq_iff_of_isIncidenceFree_design`,
  `Papers.arxiv_2211_14339.card_le_of_isIncidenceFree_symmetric_design`,
  `Papers.arxiv_2211_14339.card_eq_iff_of_isIncidenceFree_symmetric_design`,
  `Papers.arxiv_2211_14339.card_le_k_rpow_three_halves_div_lam`.
- **Edge-domination lower bounds in block designs**:
  `Papers.arxiv_2211_14339.edgeDominationNumber_ge_of_design`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_eq_iff_of_design`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_ge_of_symmetric_design`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_eq_iff_of_symmetric_design`.
- **Symmetric-design and projective-plane restatements**:
  `Papers.arxiv_2211_14339.edgeDominationNumber_ge_sub_of_symmetric_design`,
  `Papers.arxiv_2211_14339.edgeDominationNumber_ge_of_projective_plane`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (lines 319–390):
- `\label{PropUpperBoundIF}` (Proposition 3.4, lines 319–349):
  `card_le_of_isIncidenceFree_design`, `card_eq_iff_of_isIncidenceFree_design`,
  `card_le_of_isIncidenceFree_symmetric_design`,
  `card_eq_iff_of_isIncidenceFree_symmetric_design`, `card_le_k_rpow_three_halves_div_lam`.
- `\label{CrlDesignDomIneqs}` (Corollary 3.5, lines 351–378):
  `edgeDominationNumber_ge_of_design`, `edgeDominationNumber_eq_iff_of_design`,
  `edgeDominationNumber_ge_of_symmetric_design`,
  `edgeDominationNumber_eq_iff_of_symmetric_design`.
- `\label{RmkBoundDomSIS}` (Remark 3.6, lines 381–386):
  `edgeDominationNumber_ge_sub_of_symmetric_design`,
  `edgeDominationNumber_ge_of_projective_plane`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_14339

open Configuration SimpleGraph

/-! ### Proposition 3.4: Upper Bounds for Incidence-Free Pairs in Block Designs -/

section IncidenceFreeDesignBounds

variable {P L : Type*} [Membership P L]

private lemma design_real_params [Fintype P] [Fintype L] {k lam : ℕ}
    [IsBlockDesign P L k lam] (hP : 2 ≤ Fintype.card P) (hk : k < Fintype.card P)
    (hlam : 1 ≤ lam) :
    let r := replicationNumber P k lam
    (0 : ℝ) < (lam : ℝ) ∧ (lam : ℝ) < (r : ℝ) ∧ (2 : ℝ) ≤ (k : ℝ) ∧
      ((Fintype.card P : ℝ) - 1) * (lam : ℝ) = (r : ℝ) * ((k : ℝ) - 1) ∧
      (Fintype.card P : ℝ) * (r : ℝ) = (Fintype.card L : ℝ) * (k : ℝ) := by
  have hk₂ : 2 ≤ k := IsBlockDesign.two_le_of_two_le_card (L := L)
    (by rwa [Nat.card_eq_fintype_card]) hlam
  have hmr : lam < replicationNumber P k lam :=
    IsBlockDesign.lt_replicationNumber_of_fintypeCard (L := L) hP hk hlam
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  have h1 := IsBlockDesign.replicationNumber_mul_pred_eq (P := P) (L := L) (k := k) (m := lam) hk₂
  rw [Nat.card_eq_fintype_card] at h1
  have h2 := IsBlockDesign.fintypeCard_points_mul_replicationNumber_eq (P := P) (L := L) (k := k)
    (m := lam) hk₂
  refine ⟨by exact_mod_cast hlam, by exact_mod_cast hmr, by exact_mod_cast hk₂, ?_, ?_⟩
  · have hcast : (((Fintype.card P - 1) * lam : ℕ) : ℝ) =
        ((replicationNumber P k lam * (k - 1) : ℕ) : ℝ) := by exact_mod_cast h1.symm
    push_cast [Nat.cast_sub (show 1 ≤ Fintype.card P by omega),
      Nat.cast_sub (show 1 ≤ k by omega)] at hcast
    exact hcast
  · exact_mod_cast h2

private lemma sqrt_symmetric_discriminant (k lam : ℝ) :
    Real.sqrt ((k - k) ^ 2 + 4 * (k - lam)) = 2 * Real.sqrt (k - lam) := by
  rw [sub_self, zero_pow (by decide), zero_add, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

private lemma design_quad_roots {r k lam v : ℝ} (hlam : 0 < lam) (hr : lam < r) (hk : 2 ≤ k)
    (hv : (v - 1) * lam = r * (k - 1)) :
    let Δ := (r - k) ^ 2 + 4 * (r - lam)
    let xPlus := r * ((k - r - 2 + Real.sqrt Δ) / (2 * lam)) + 1
    let xMinus := r * ((k - r - 2 - Real.sqrt Δ) / (2 * lam)) + 1
    0 < Δ ∧ xMinus < 0 ∧ 0 < xPlus ∧
      ∀ x : ℝ, r ^ 2 * x - (v - x) * (r + (x - 1) * lam) =
        lam * (x - xPlus) * (x - xMinus) := by
  intro Δ xPlus xMinus
  have hΔ : 0 < Δ := by dsimp only [Δ]; nlinarith [sq_nonneg (r - k)]
  have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ.le
  have hr_pos : 0 < r := by linarith
  have hsqrt_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ
  have hv_eq : v = r * (k - 1) / lam + 1 := by
    have : v - 1 = r * (k - 1) / lam := by rw [eq_div_iff hlam.ne']; exact hv
    linarith
  have hprod : xPlus * xMinus = -((r - lam) * (r * k - r + lam) / lam ^ 2) := by
    dsimp only [xPlus, xMinus]
    have h1 : (r * ((k - r - 2 + Real.sqrt Δ) / (2 * lam)) + 1) *
        (r * ((k - r - 2 - Real.sqrt Δ) / (2 * lam)) + 1) =
        (r ^ 2 * ((k - r - 2) ^ 2 - Real.sqrt Δ ^ 2) +
          4 * r * lam * (k - r - 2) + 4 * lam ^ 2) / (4 * lam ^ 2) := by
      field_simp [hlam.ne']; ring
    rw [h1, hsq]
    dsimp only [Δ]
    field_simp [hlam.ne']; ring
  have hprod_neg : xPlus * xMinus < 0 := by
    rw [hprod]
    have h1 : 0 < r - lam := by linarith
    have h2 : 0 < r * (k - 1) + lam := by nlinarith
    have hnum : 0 < (r - lam) * (r * k - r + lam) := by
      rw [show r * k - r + lam = r * (k - 1) + lam by ring]; exact mul_pos h1 h2
    linarith [div_pos hnum (sq_pos_of_pos hlam)]
  have hlt : xMinus < xPlus := by
    dsimp only [xPlus, xMinus]
    have hpos : 0 < r * (Real.sqrt Δ / lam) := mul_pos hr_pos (div_pos hsqrt_pos hlam)
    have hdiff : r * ((k - r - 2 + Real.sqrt Δ) / (2 * lam)) + 1 -
        (r * ((k - r - 2 - Real.sqrt Δ) / (2 * lam)) + 1) = r * (Real.sqrt Δ / lam) := by
      field_simp [hlam.ne']; ring
    linarith
  have hxMinus_neg : xMinus < 0 := by nlinarith
  have hxPlus_pos : 0 < xPlus := by nlinarith
  refine ⟨hΔ, hxMinus_neg, hxPlus_pos, fun x ↦ ?_⟩
  have hsum : xPlus + xMinus = r * (k - r - 2) / lam + 2 := by
    dsimp only [xPlus, xMinus]; field_simp [hlam.ne']; ring
  have hfactor : lam * (x - xPlus) * (x - xMinus) =
      lam * x ^ 2 - lam * (xPlus + xMinus) * x + lam * (xPlus * xMinus) := by ring
  rw [hfactor, hsum, hprod, hv_eq]
  field_simp [hlam.ne']
  ring

private lemma design_n_eq_mu {r k lam : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    let Δ := (r - k) ^ 2 + 4 * (r - lam)
    let xPlus := r * ((k - r - 2 + Real.sqrt Δ) / (2 * lam)) + 1
    1 + (xPlus - 1) / r * lam = (k - r + Real.sqrt Δ) / 2 := by
  intro Δ xPlus
  dsimp only [xPlus]
  field_simp [hlam.ne', hr.ne']
  ring

private lemma design_dualArc_card_eq [Fintype L] {X : Finset P} {Y : Finset L}
    (hXY : IsIncidenceFree P L (X : Set P) (Y : Set L)) :
    ((blocksIntersecting L X).card : ℝ) = (Fintype.card L : ℝ) - (Y.card : ℝ) ↔
      (Y : Set L) = dualArc P L (X : Set P) := by
  classical
  have hdisj : Disjoint (blocksIntersecting L X) Y :=
    (isIncidenceFree_iff_disjoint_blocksIntersecting.mp hXY).symm
  have hsub : Y ⊆ (blocksIntersecting L X)ᶜ :=
    Finset.subset_compl_iff_disjoint_left.mpr hdisj
  have hcompl_card : ((blocksIntersecting L X)ᶜ).card =
      Fintype.card L - (blocksIntersecting L X).card := Finset.card_compl _
  have hbi_le : (blocksIntersecting L X).card ≤ Fintype.card L := Finset.card_le_univ _
  constructor
  · intro heq
    have hnat : (blocksIntersecting L X).card + Y.card = Fintype.card L := by
      have hcast : ((blocksIntersecting L X).card : ℝ) + (Y.card : ℝ) = (Fintype.card L : ℝ) := by
        linarith
      exact_mod_cast hcast
    have hY_eq : Y = (blocksIntersecting L X)ᶜ :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    ext l
    rw [Finset.mem_coe, hY_eq, Finset.mem_compl, mem_dualArc_iff_notMem_blocksIntersecting]
  · intro hset
    have hY_eq : Y = (blocksIntersecting L X)ᶜ := by
      ext l
      rw [← Finset.mem_coe, hset, mem_dualArc_iff_notMem_blocksIntersecting, Finset.mem_compl]
    have hnat : (blocksIntersecting L X).card + Y.card = Fintype.card L := by
      rw [hY_eq, Finset.card_compl]; omega
    have hcast : ((blocksIntersecting L X).card : ℝ) + (Y.card : ℝ) = (Fintype.card L : ℝ) := by
      exact_mod_cast hnat
    linarith

/-- **Incidence-free upper bound in block designs**:
in a finite incomplete `(k, lam)`-block design (`2 ≤ |P|`, `k < |P|`, `1 ≤ lam`), every
incidence-free pair `(X, Y)` with `|P| - |X| = |L| - |Y|` satisfies
`|X| ≤ r * ((k - r - 2 + √((r - k)^2 + 4 * (r - lam))) / (2 * lam)) + 1`. -/
theorem card_le_of_isIncidenceFree_design [Fintype P] [Fintype L] {k lam : ℕ}
    [IsBlockDesign P L k lam] (hP : 2 ≤ Fintype.card P) (hk : k < Fintype.card P)
    (hlam : 1 ≤ lam) {X : Finset P} {Y : Finset L}
    (hXY : IsIncidenceFree P L (X : Set P) (Y : Set L))
    (hbal : Fintype.card P - X.card = Fintype.card L - Y.card) :
    let r := replicationNumber P k lam
    (X.card : ℝ) ≤ (r : ℝ) *
      (((k : ℝ) - (r : ℝ) - 2 +
        Real.sqrt (((r : ℝ) - (k : ℝ)) ^ 2 + 4 * ((r : ℝ) - (lam : ℝ)))) /
          (2 * (lam : ℝ))) + 1 := by
  have hinst : IsIncidenceType P L (Fintype.card P) (Fintype.card L) k
      (replicationNumber P k lam) lam := IsBlockDesign.isIncidenceType hP hlam
  obtain ⟨hlam_pos, hmr, hk₂, hv_eq, _⟩ := design_real_params (P := P) (L := L) hP hk hlam
  set r := replicationNumber P k lam
  obtain ⟨_, hxMinus_neg, _, hquad⟩ := design_quad_roots hlam_pos hmr hk₂ hv_eq
  set Δ : ℝ := ((r : ℝ) - (k : ℝ)) ^ 2 + 4 * ((r : ℝ) - (lam : ℝ))
  set xPlus : ℝ := (r : ℝ) * (((k : ℝ) - (r : ℝ) - 2 + Real.sqrt Δ) / (2 * (lam : ℝ))) + 1
  set xMinus : ℝ := (r : ℝ) * (((k : ℝ) - (r : ℝ) - 2 - Real.sqrt Δ) / (2 * (lam : ℝ))) + 1
  have hbi_le_nat : (blocksIntersecting L X).card ≤ Fintype.card P - X.card :=
    (card_blocksIntersecting_le_sub_of_isIncidenceFree hXY).trans_eq hbal.symm
  have hbi_le : ((blocksIntersecting L X).card : ℝ) ≤ (Fintype.card P : ℝ) - (X.card : ℝ) := by
    have hcast : ((blocksIntersecting L X).card : ℝ) ≤ ((Fintype.card P - X.card : ℕ) : ℝ) := by
      exact_mod_cast hbi_le_nat
    rwa [Nat.cast_sub (Finset.card_le_univ X)] at hcast
  have hmul := card_blocksIntersecting_mul_ge_of_isIncidenceType (P := P) (L := L)
    (v := Fintype.card P) (b := Fintype.card L) (k := k) (r := r) (lam := lam) X
  have hden_nonneg : 0 ≤ (r : ℝ) + ((X.card : ℝ) - 1) * (lam : ℝ) := by
    have hX0 : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hineq : (r : ℝ) ^ 2 * (X.card : ℝ) ≤
      ((Fintype.card P : ℝ) - (X.card : ℝ)) * ((r : ℝ) + ((X.card : ℝ) - 1) * (lam : ℝ)) :=
    hmul.trans (mul_le_mul_of_nonneg_right hbi_le hden_nonneg)
  have hprod_le : (lam : ℝ) * ((X.card : ℝ) - xPlus) * ((X.card : ℝ) - xMinus) ≤ 0 := by
    rw [← hquad (X.card : ℝ)]
    linarith
  have hfac_pos : 0 < (lam : ℝ) * ((X.card : ℝ) - xMinus) := by
    have hX0 : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
    exact mul_pos hlam_pos (by linarith)
  have hrew : (lam : ℝ) * ((X.card : ℝ) - xPlus) * ((X.card : ℝ) - xMinus) =
      ((lam : ℝ) * ((X.card : ℝ) - xMinus)) * ((X.card : ℝ) - xPlus) := by ring
  rw [hrew] at hprod_le
  have hnonpos : (X.card : ℝ) - xPlus ≤ 0 := nonpos_of_mul_nonpos_right hprod_le hfac_pos
  linarith

/-- **Incidence-free equality characterization in block designs**:
equality holds in `card_le_of_isIncidenceFree_design` if and only if `X` is a maximal `n`-arc of
order `n = (k - r + √((r - k)^2 + 4 * (r - lam))) / 2` and `Y` is its dual arc. -/
theorem card_eq_iff_of_isIncidenceFree_design [Fintype P] [Fintype L] {k lam : ℕ}
    [IsBlockDesign P L k lam] (hP : 2 ≤ Fintype.card P) (hk : k < Fintype.card P)
    (hlam : 1 ≤ lam) {X : Finset P} {Y : Finset L}
    (hXY : IsIncidenceFree P L (X : Set P) (Y : Set L))
    (hbal : Fintype.card P - X.card = Fintype.card L - Y.card) :
    let r := replicationNumber P k lam
    (X.card : ℝ) = (r : ℝ) *
        (((k : ℝ) - (r : ℝ) - 2 +
          Real.sqrt (((r : ℝ) - (k : ℝ)) ^ 2 + 4 * ((r : ℝ) - (lam : ℝ)))) / (2 * (lam : ℝ))) + 1 ↔
      ∃ n : ℕ,
        (n : ℝ) = ((k : ℝ) - (r : ℝ) +
          Real.sqrt (((r : ℝ) - (k : ℝ)) ^ 2 + 4 * ((r : ℝ) - (lam : ℝ)))) / 2 ∧
        IsMaximalArc P L (X : Set P) n ∧ (Y : Set L) = dualArc P L (X : Set P) := by
  have hinst : IsIncidenceType P L (Fintype.card P) (Fintype.card L) k
      (replicationNumber P k lam) lam := IsBlockDesign.isIncidenceType hP hlam
  obtain ⟨hlam_pos, hmr, hk₂, hv_eq, _⟩ := design_real_params (P := P) (L := L) hP hk hlam
  set r := replicationNumber P k lam
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  obtain ⟨_, _, hxPlus_pos, hquad⟩ := design_quad_roots hlam_pos hmr hk₂ hv_eq
  set Δ : ℝ := ((r : ℝ) - (k : ℝ)) ^ 2 + 4 * ((r : ℝ) - (lam : ℝ))
  set xPlus : ℝ := (r : ℝ) * (((k : ℝ) - (r : ℝ) - 2 + Real.sqrt Δ) / (2 * (lam : ℝ))) + 1
  have hbal_real : (Fintype.card P : ℝ) - (X.card : ℝ) = (Fintype.card L : ℝ) - (Y.card : ℝ) := by
    have hcast : ((Fintype.card P - X.card : ℕ) : ℝ) = ((Fintype.card L - Y.card : ℕ) : ℝ) := by
      exact_mod_cast hbal
    rwa [Nat.cast_sub (Finset.card_le_univ X), Nat.cast_sub (Finset.card_le_univ Y)] at hcast
  constructor
  · intro heq
    have hXpos : 0 < X.card := by
      have h0 : (0 : ℝ) < (X.card : ℝ) := heq.symm ▸ hxPlus_pos
      exact_mod_cast h0
    have hXne : X.Nonempty := Finset.card_pos.mp hXpos
    have hden_pos : 0 < (r : ℝ) + ((X.card : ℝ) - 1) * (lam : ℝ) := by
      have h1 : (1 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast Finset.one_le_card.mpr hXne
      nlinarith
    have hq0 : (r : ℝ) ^ 2 * (X.card : ℝ) =
        ((Fintype.card P : ℝ) - (X.card : ℝ)) * ((r : ℝ) + ((X.card : ℝ) - 1) * (lam : ℝ)) := by
      have h := hquad (X.card : ℝ)
      have hsub0 : (X.card : ℝ) - xPlus = 0 := sub_eq_zero.mpr heq
      rw [hsub0, mul_zero, zero_mul] at h
      linarith
    have hbi_ge := card_blocksIntersecting_ge_of_isIncidenceType (P := P) (L := L)
      (v := Fintype.card P) (b := Fintype.card L) (k := k) (r := r) (lam := lam) X
    have hbi_le_nat : (blocksIntersecting L X).card ≤ Fintype.card P - X.card :=
      (card_blocksIntersecting_le_sub_of_isIncidenceFree hXY).trans_eq hbal.symm
    have hbi_le : ((blocksIntersecting L X).card : ℝ) ≤ (Fintype.card P : ℝ) - (X.card : ℝ) := by
      have hcast : ((blocksIntersecting L X).card : ℝ) ≤ ((Fintype.card P - X.card : ℕ) : ℝ) := by
        exact_mod_cast hbi_le_nat
      rwa [Nat.cast_sub (Finset.card_le_univ X)] at hcast
    have hfrac_eq : (r : ℝ) ^ 2 * (X.card : ℝ) / ((r : ℝ) + ((X.card : ℝ) - 1) * (lam : ℝ)) =
        (Fintype.card P : ℝ) - (X.card : ℝ) := by
      rw [div_eq_iff hden_pos.ne']; exact hq0
    have hbi_eq_sub : ((blocksIntersecting L X).card : ℝ) = (Fintype.card P : ℝ) - (X.card : ℝ) :=
      le_antisymm hbi_le (hfrac_eq ▸ hbi_ge)
    have hbi_eq_frac : ((blocksIntersecting L X).card : ℝ) =
        (r : ℝ) ^ 2 * (X.card : ℝ) / ((r : ℝ) + ((X.card : ℝ) - 1) * (lam : ℝ)) :=
      hbi_eq_sub.trans hfrac_eq.symm
    obtain ⟨n, hn_eq, hma⟩ := (card_blocksIntersecting_eq_iff_isMaximalArc hP hlam hXne).mp
      hbi_eq_frac
    refine ⟨n, ?_, hma, (design_dualArc_card_eq hXY).mp (hbi_eq_sub.trans hbal_real)⟩
    rw [hn_eq, heq]
    exact design_n_eq_mu hlam_pos hr_pos
  · rintro ⟨n, hn_eq, hma, _⟩
    have hXne : X.Nonempty := Finset.coe_nonempty.mp hma.1
    have harc_nat := hma.card_sub_one_mul_eq (k := k) hlam
    have hX1 : 1 ≤ X.card := Finset.one_le_card.mpr hXne
    have hn_pos_real : (0 : ℝ) < (n : ℝ) := by
      rw [hn_eq]
      have hsq : ((r : ℝ) - (k : ℝ)) ^ 2 < Δ := by dsimp only [Δ]; linarith
      have hlt : |(r : ℝ) - (k : ℝ)| < Real.sqrt Δ := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      linarith [le_abs_self ((r : ℝ) - (k : ℝ))]
    have hn1 : 1 ≤ n := Nat.succ_le_of_lt (by exact_mod_cast hn_pos_real)
    have harc_real : ((X.card : ℝ) - 1) * (lam : ℝ) = (r : ℝ) * ((n : ℝ) - 1) := by
      have hcast : (((X.card - 1) * lam : ℕ) : ℝ) = ((r * (n - 1) : ℕ) : ℝ) := by
        exact_mod_cast harc_nat
      push_cast [Nat.cast_sub hX1, Nat.cast_sub hn1] at hcast
      exact hcast
    have hX_eq : (X.card : ℝ) = (r : ℝ) * (((n : ℝ) - 1) / (lam : ℝ)) + 1 := by
      have : (X.card : ℝ) - 1 = (r : ℝ) * ((n : ℝ) - 1) / (lam : ℝ) := by
        rw [eq_div_iff hlam_pos.ne']; exact harc_real
      linarith [show (r : ℝ) * ((n : ℝ) - 1) / (lam : ℝ) = (r : ℝ) * (((n : ℝ) - 1) / (lam : ℝ))
        by ring]
    rw [hX_eq, hn_eq]
    field_simp [hlam_pos.ne']
    ring

private lemma symmetric_xPlus_eq {k lam : ℝ} (hlam : lam ≠ 0) :
    k * ((k - k - 2 + Real.sqrt ((k - k) ^ 2 + 4 * (k - lam))) / (2 * lam)) + 1 =
      k * ((Real.sqrt (k - lam) - 1) / lam) + 1 := by
  rw [sqrt_symmetric_discriminant]
  field_simp [hlam]; ring

private lemma symmetric_n_eq (k lam : ℝ) :
    (k - k + Real.sqrt ((k - k) ^ 2 + 4 * (k - lam))) / 2 = Real.sqrt (k - lam) := by
  rw [sqrt_symmetric_discriminant]; ring

/-- **Incidence-free upper bound in symmetric block designs**:
in a finite incomplete symmetric `(k, lam)`-block design (`|P| = |L| ≥ 2`, `k < |P|`, `1 ≤ lam`),
every equinumerous incidence-free pair `(X, Y)` satisfies
`|X| ≤ k * ((√(k - lam) - 1) / lam) + 1`. -/
theorem card_le_of_isIncidenceFree_symmetric_design [Fintype P] [Fintype L] {k lam : ℕ}
    [IsBlockDesign P L k lam] (hcard : Fintype.card P = Fintype.card L)
    (hP : 2 ≤ Fintype.card P) (hk : k < Fintype.card P) (hlam : 1 ≤ lam)
    {X : Finset P} {Y : Finset L}
    (hXY : IsIncidenceFree P L (X : Set P) (Y : Set L)) (hXYcard : X.card = Y.card) :
    (X.card : ℝ) ≤ (k : ℝ) * ((Real.sqrt ((k : ℝ) - (lam : ℝ)) - 1) / (lam : ℝ)) + 1 := by
  have hrep : replicationNumber P k lam = k :=
    IsBlockDesign.replicationNumber_eq_of_card_eq (L := L)
      (by simpa only [Nat.card_eq_fintype_card] using hcard)
      (by rwa [Nat.card_eq_fintype_card]) hlam
  have h := card_le_of_isIncidenceFree_design hP hk hlam hXY (by rw [hcard, hXYcard])
  dsimp only at h
  rw [hrep, symmetric_xPlus_eq (Nat.cast_ne_zero.mpr (by omega))] at h
  exact h

/-- **Incidence-free equality characterization in symmetric block designs**:
equality holds in `card_le_of_isIncidenceFree_symmetric_design` if and only if `X` is a maximal
`n`-arc of order `n = √(k - lam)` and `Y` is its dual arc. -/
theorem card_eq_iff_of_isIncidenceFree_symmetric_design [Fintype P] [Fintype L] {k lam : ℕ}
    [IsBlockDesign P L k lam] (hcard : Fintype.card P = Fintype.card L)
    (hP : 2 ≤ Fintype.card P) (hk : k < Fintype.card P) (hlam : 1 ≤ lam)
    {X : Finset P} {Y : Finset L}
    (hXY : IsIncidenceFree P L (X : Set P) (Y : Set L)) (hXYcard : X.card = Y.card) :
    (X.card : ℝ) = (k : ℝ) * ((Real.sqrt ((k : ℝ) - (lam : ℝ)) - 1) / (lam : ℝ)) + 1 ↔
      ∃ n : ℕ, (n : ℝ) = Real.sqrt ((k : ℝ) - (lam : ℝ)) ∧
        IsMaximalArc P L (X : Set P) n ∧ (Y : Set L) = dualArc P L (X : Set P) := by
  have hrep : replicationNumber P k lam = k :=
    IsBlockDesign.replicationNumber_eq_of_card_eq (L := L)
      (by simpa only [Nat.card_eq_fintype_card] using hcard)
      (by rwa [Nat.card_eq_fintype_card]) hlam
  have h := card_eq_iff_of_isIncidenceFree_design hP hk hlam hXY (by rw [hcard, hXYcard])
  dsimp only at h
  rwa [hrep, symmetric_xPlus_eq (Nat.cast_ne_zero.mpr (by omega)), symmetric_n_eq] at h

/-- **Simplified symmetric-design incidence-free upper bound**: in a finite incomplete symmetric
`(k, lam)`-block design, every equinumerous incidence-free pair `(X, Y)` satisfies
`|X| ≤ k * √k / lam`. -/
theorem card_le_k_rpow_three_halves_div_lam [Fintype P] [Fintype L] {k lam : ℕ}
    [IsBlockDesign P L k lam] (hcard : Fintype.card P = Fintype.card L)
    (hP : 2 ≤ Fintype.card P) (hk : k < Fintype.card P) (hlam : 1 ≤ lam)
    {X : Finset P} {Y : Finset L}
    (hXY : IsIncidenceFree P L (X : Set P) (Y : Set L)) (hXYcard : X.card = Y.card) :
    (X.card : ℝ) ≤ (k : ℝ) * Real.sqrt (k : ℝ) / (lam : ℝ) := by
  have h := card_le_of_isIncidenceFree_symmetric_design hcard hP hk hlam hXY hXYcard
  have hrep : replicationNumber P k lam = k :=
    IsBlockDesign.replicationNumber_eq_of_card_eq (L := L)
      (by simpa only [Nat.card_eq_fintype_card] using hcard)
      (by rwa [Nat.card_eq_fintype_card]) hlam
  have hmk : lam < k := hrep ▸ IsBlockDesign.lt_replicationNumber_of_fintypeCard (L := L) hP hk hlam
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
  have hk_gt : (lam : ℝ) < (k : ℝ) := by exact_mod_cast hmk
  have hsqrt_le : Real.sqrt ((k : ℝ) - (lam : ℝ)) ≤ Real.sqrt (k : ℝ) :=
    Real.sqrt_le_sqrt (by linarith)
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hstep : (k : ℝ) * ((Real.sqrt ((k : ℝ) - (lam : ℝ)) - 1) / (lam : ℝ)) + 1 ≤
      (k : ℝ) * Real.sqrt (k : ℝ) / (lam : ℝ) := by
    rw [show (k : ℝ) * ((Real.sqrt ((k : ℝ) - (lam : ℝ)) - 1) / (lam : ℝ)) + 1 =
        ((k : ℝ) * Real.sqrt ((k : ℝ) - (lam : ℝ)) - ((k : ℝ) - (lam : ℝ))) / (lam : ℝ) by
      field_simp [hlam_pos.ne']; ring]
    exact div_le_div_of_nonneg_right (by nlinarith) hlam_pos.le
  exact h.trans hstep

end IncidenceFreeDesignBounds

/-! ### Corollary 3.5 & Remark 3.6: Edge-Domination Lower Bounds for Block Designs -/

section EdgeDominationDesignBounds

variable {P L : Type*} [Membership P L]

private lemma design_v_sub_xPlus_eq {r k lam v : ℝ} (hlam : 0 < lam)
    (hv : (v - 1) * lam = r * (k - 1)) :
    let Δ := (r - k) ^ 2 + 4 * (r - lam)
    v - (r * ((k - r - 2 + Real.sqrt Δ) / (2 * lam)) + 1) =
      r * ((r + k - Real.sqrt Δ) / (2 * lam)) := by
  intro Δ
  have hv_eq : v = r * (k - 1) / lam + 1 := by
    have : v - 1 = r * (k - 1) / lam := by rw [eq_div_iff hlam.ne']; exact hv
    linarith
  rw [hv_eq]
  field_simp [hlam.ne']
  ring

private lemma symmetric_dom_bound_eq {k lam : ℝ} (hlam : lam ≠ 0) :
    k * ((k + k - Real.sqrt ((k - k) ^ 2 + 4 * (k - lam))) / (2 * lam)) =
      k * ((k - Real.sqrt (k - lam)) / lam) := by
  rw [sqrt_symmetric_discriminant]
  field_simp [hlam]; ring

/-- **Edge-domination lower bound in block designs**:
in a finite incomplete `(k, lam)`-block design (`2 ≤ |P|`, `k < |P|`, `1 ≤ lam`),
`r * ((r + k - √((r - k)^2 + 4 * (r - lam))) / (2 * lam)) ≤ edgeDominationNumber P L`. -/
theorem edgeDominationNumber_ge_of_design [Fintype P] [Finite L] {k lam : ℕ}
    [IsBlockDesign P L k lam] (hP : 2 ≤ Fintype.card P) (hk : k < Fintype.card P)
    (hlam : 1 ≤ lam) :
    let r := replicationNumber P k lam
    (r : ℝ) *
      (((r : ℝ) + (k : ℝ) -
        Real.sqrt (((r : ℝ) - (k : ℝ)) ^ 2 + 4 * ((r : ℝ) - (lam : ℝ)))) / (2 * (lam : ℝ))) ≤
      (edgeDominationNumber P L : ℝ) := by
  cases nonempty_fintype L
  obtain ⟨hlam_pos, _, _, hv_eq, _⟩ := design_real_params (P := P) (L := L) hP hk hlam
  obtain ⟨X, Y, hXY, hXcard, hYcard⟩ := exists_isIncidenceFree_card_eq_sub (P := P) (L := L)
  have hγleP : edgeDominationNumber P L ≤ Fintype.card P := edgeDominationNumber_le_card_points
  have hP_le_L : Fintype.card P ≤ Fintype.card L :=
    IsBlockDesign.fintypeCard_points_le_fintypeCard_lines (k := k) (m := lam) hP hk hlam
  have hbal : Fintype.card P - X.card = Fintype.card L - Y.card := by omega
  have hXle := card_le_of_isIncidenceFree_design hP hk hlam hXY hbal
  have hXreal : (X.card : ℝ) = (Fintype.card P : ℝ) - (edgeDominationNumber P L : ℝ) := by
    rw [hXcard, Nat.cast_sub hγleP]
  have hsub := design_v_sub_xPlus_eq hlam_pos hv_eq
  dsimp only at hXle hsub ⊢
  linarith

private lemma edgeDominationNumber_le_of_maximalArc_optimal [Fintype P] [Finite L] {k lam : ℕ}
    [IsBlockDesign P L k lam] (hP : 2 ≤ Fintype.card P) (hk : k < Fintype.card P)
    (hlam : 1 ≤ lam) {S : Finset P} {n : ℕ}
    (hn_eq : (n : ℝ) = ((k : ℝ) - (replicationNumber P k lam : ℝ) +
      Real.sqrt (((replicationNumber P k lam : ℝ) - (k : ℝ)) ^ 2 +
        4 * ((replicationNumber P k lam : ℝ) - (lam : ℝ)))) / 2)
    (hma : IsMaximalArc P L (S : Set P) n) :
    let r := replicationNumber P k lam
    (edgeDominationNumber P L : ℝ) ≤ (r : ℝ) *
      (((r : ℝ) + (k : ℝ) -
        Real.sqrt (((r : ℝ) - (k : ℝ)) ^ 2 + 4 * ((r : ℝ) - (lam : ℝ)))) / (2 * (lam : ℝ))) := by
  classical
  cases nonempty_fintype L
  obtain ⟨hlam_pos, hmr, hk₂_real, hv_eq, _⟩ := design_real_params (P := P) (L := L) hP hk hlam
  set r := replicationNumber P k lam
  set Δ : ℝ := ((r : ℝ) - (k : ℝ)) ^ 2 + 4 * ((r : ℝ) - (lam : ℝ))
  have hsub := design_v_sub_xPlus_eq hlam_pos hv_eq
  dsimp only at hsub ⊢
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; nlinarith [sq_nonneg ((r : ℝ) - (k : ℝ))]
  have hsqΔ : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
  have hn_quad : (n : ℝ) ^ 2 + ((r : ℝ) - (k : ℝ)) * (n : ℝ) = (r : ℝ) - (lam : ℝ) := by
    rw [hn_eq]
    have h : (((k : ℝ) - (r : ℝ) + Real.sqrt Δ) / 2) ^ 2 +
        ((r : ℝ) - (k : ℝ)) * (((k : ℝ) - (r : ℝ) + Real.sqrt Δ) / 2) =
        (Real.sqrt Δ ^ 2 - ((r : ℝ) - (k : ℝ)) ^ 2) / 4 := by ring
    rw [h, hsqΔ]; dsimp only [Δ]; ring
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by
    rw [hn_eq]
    have hlt : |(r : ℝ) - (k : ℝ)| < Real.sqrt Δ := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by dsimp only [Δ]; linarith)
    linarith [le_abs_self ((r : ℝ) - (k : ℝ))]
  have hn_lt_k_real : (n : ℝ) < (k : ℝ) := by
    rw [hn_eq]
    have hsq_lt : Δ < ((r : ℝ) + (k : ℝ)) ^ 2 := by dsimp only [Δ]; nlinarith
    have hsqrt_lt : Real.sqrt Δ < (r : ℝ) + (k : ℝ) := by
      have h1 := Real.sqrt_lt_sqrt hΔ_pos.le hsq_lt
      rwa [Real.sqrt_sq (by linarith)] at h1
    linarith
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (by exact_mod_cast hn_pos_real)
  have hn_lt_k : n < k := by exact_mod_cast hn_lt_k_real
  have hS1 : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.coe_nonempty.mp hma.1)
  have harc_real : ((S.card : ℝ) - 1) * (lam : ℝ) = (r : ℝ) * ((n : ℝ) - 1) := by
    have hcast : (((S.card - 1) * lam : ℕ) : ℝ) = ((r * (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast hma.card_sub_one_mul_eq (k := k) hlam
    push_cast [Nat.cast_sub hS1, Nat.cast_sub hn1] at hcast
    exact hcast
  have hS_real : (S.card : ℝ) = (r : ℝ) * (((k : ℝ) - (r : ℝ) - 2 + Real.sqrt Δ) /
      (2 * (lam : ℝ))) + 1 := by
    have h1 : (S.card : ℝ) - 1 = (r : ℝ) * ((n : ℝ) - 1) / (lam : ℝ) := by
      rw [eq_div_iff hlam_pos.ne']; exact harc_real
    rw [hn_eq] at h1
    have h2 : (r : ℝ) * (((k : ℝ) - (r : ℝ) + Real.sqrt Δ) / 2 - 1) / (lam : ℝ) =
        (r : ℝ) * (((k : ℝ) - (r : ℝ) - 2 + Real.sqrt Δ) / (2 * (lam : ℝ))) := by
      field_simp [hlam_pos.ne']; ring
    linarith
  have hPS_real : ((Fintype.card P - S.card : ℕ) : ℝ) =
      (r : ℝ) * (((r : ℝ) + (k : ℝ) - Real.sqrt Δ) / (2 * (lam : ℝ))) := by
    rw [Nat.cast_sub (Finset.card_le_univ S), hS_real]; exact hsub
  let U : Finset P := Sᶜ
  let W : Finset L := blocksIntersecting L S
  have hdegU : ∀ p : U, (Finset.univ.filter fun l : W ↦ p.1 ∈ l.1).card = k - n := by
    intro p
    have hp_notS : p.1 ∉ S := Finset.mem_compl.mp p.2
    have he : {l : W // p.1 ∈ l.1} ≃ {l : L // l ∉ dualArc P L (S : Set P) ∧ p.1 ∈ l} :=
      { toFun := fun x ↦ ⟨x.1.1, by
          rw [mem_dualArc_iff_notMem_blocksIntersecting, not_not]; exact x.1.2, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, by
          have := y.2.1; rwa [mem_dualArc_iff_notMem_blocksIntersecting, not_not] at this⟩,
          y.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr he, ← Nat.card_eq_fintype_card]
    have hsec_real : (n : ℝ) *
        (Nat.card {l : L // l ∉ dualArc P L (S : Set P) ∧ p.1 ∈ l} : ℝ) =
        (S.card : ℝ) * (lam : ℝ) := by
      exact_mod_cast hma.secantLineCount_of_notMem (lam := lam) hp_notS
    have hSc_lam : (S.card : ℝ) * (lam : ℝ) = (n : ℝ) * ((k : ℝ) - (n : ℝ)) := by
      linarith [hn_quad]
    have hreal_eq : (Nat.card {l : L // l ∉ dualArc P L (S : Set P) ∧ p.1 ∈ l} : ℝ) =
        ((k - n : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn_lt_k.le]
      apply mul_left_cancel₀ hn_pos_real.ne'
      linarith
    exact_mod_cast hreal_eq
  have hdegW : ∀ l : W, (Finset.univ.filter fun p : U ↦ p.1 ∈ l.1).card = k - n := by
    intro l
    obtain ⟨p₀, hp₀S, hp₀l⟩ := mem_blocksIntersecting.mp l.2
    have hcard_l : (Finset.univ.filter (· ∈ l.1 : P → Prop)).card = k := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← pointCount]
      exact IsLineRegular.pointCount_eq (P := P) (k := k) l.1
    have hcard_inter : (S.filter (· ∈ l.1)).card = n := by
      have heS : {p : P // p ∈ S.filter (· ∈ l.1)} ≃ {p : P // p ∈ (S : Set P) ∧ p ∈ l.1} :=
        ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).1, (Finset.mem_filter.mp x.2).2⟩,
          fun y ↦ ⟨y.1, Finset.mem_filter.mpr ⟨y.2.1, y.2.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Fintype.card_coe, Fintype.card_congr heS, ← Nat.card_eq_fintype_card]
      exact hma.card_inter_eq_of_mem (Finset.mem_coe.mpr hp₀S) hp₀l
    have he : {p : U // p.1 ∈ l.1} ≃ {p : P // p ∈ (Finset.univ.filter (· ∈ l.1)) \ S} :=
      { toFun := fun x ↦ ⟨x.1.1, Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, Finset.mem_compl.mp x.1.2⟩⟩
        invFun := fun y ↦ ⟨⟨y.1, Finset.mem_compl.mpr (Finset.mem_sdiff.mp y.2).2⟩,
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp y.2).1).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hsub_sdiff : (Finset.univ.filter (· ∈ l.1 : P → Prop)) \ S ∪ (S.filter (· ∈ l.1)) =
        Finset.univ.filter (· ∈ l.1 : P → Prop) := by
      ext p; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
        true_and]
      tauto
    have hdisj_sdiff : Disjoint ((Finset.univ.filter (· ∈ l.1 : P → Prop)) \ S)
        (S.filter (· ∈ l.1)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_sdiff.mp hp1).2 (Finset.mem_filter.mp hp2).1
    have hadd := Finset.card_union_of_disjoint hdisj_sdiff
    rw [hsub_sdiff, hcard_l, hcard_inter] at hadd
    rw [← Fintype.card_subtype, Fintype.card_congr he, Fintype.card_coe]
    omega
  obtain ⟨e, he_adj⟩ := SimpleGraph.exists_equiv_of_regular_bipartite
    (adj := fun (p : U) (l : W) ↦ p.1 ∈ l.1) (d := k - n) (by omega) hdegU hdegW
  have hno : ∀ (p : P) (l : L), (leviGraph P L).Adj (Sum.inl p) (Sum.inr l) → p ∈ U ∨ l ∈ W := by
    intro p l hpl
    by_cases hp : p ∈ S
    · exact Or.inr (mem_blocksIntersecting.mpr ⟨p, hp, hpl⟩)
    · exact Or.inl (Finset.mem_compl.mpr hp)
  have hdom_le : edgeDominationNumber P L ≤ U.card :=
    SimpleGraph.edgeDominationNumber_le_of_bipartite_bijection
      (G := leviGraph P L) (fun _ _ h ↦ h) (fun _ _ h ↦ h) U W hno e (fun p ↦ he_adj p)
  have hcast_le : (edgeDominationNumber P L : ℝ) ≤ ((Fintype.card P - S.card : ℕ) : ℝ) := by
    exact_mod_cast (hdom_le.trans_eq (Finset.card_compl S))
  exact hcast_le.trans_eq hPS_real

/-- **Edge-domination equality characterization in block designs**:
equality holds in `edgeDominationNumber_ge_of_design` if and only if `(P, L)` contains a maximal
`n`-arc of order `n = (k - r + √((r - k)^2 + 4 * (r - lam))) / 2`. -/
theorem edgeDominationNumber_eq_iff_of_design [Fintype P] [Finite L] {k lam : ℕ}
    [IsBlockDesign P L k lam] (hP : 2 ≤ Fintype.card P) (hk : k < Fintype.card P)
    (hlam : 1 ≤ lam) :
    let r := replicationNumber P k lam
    (edgeDominationNumber P L : ℝ) = (r : ℝ) *
        (((r : ℝ) + (k : ℝ) -
          Real.sqrt (((r : ℝ) - (k : ℝ)) ^ 2 + 4 * ((r : ℝ) - (lam : ℝ)))) / (2 * (lam : ℝ))) ↔
      ∃ (S : Finset P) (n : ℕ),
        (n : ℝ) = ((k : ℝ) - (r : ℝ) +
          Real.sqrt (((r : ℝ) - (k : ℝ)) ^ 2 + 4 * ((r : ℝ) - (lam : ℝ)))) / 2 ∧
        IsMaximalArc P L (S : Set P) n := by
  cases nonempty_fintype L
  obtain ⟨hlam_pos, _, _, hv_eq, _⟩ := design_real_params (P := P) (L := L) hP hk hlam
  set r := replicationNumber P k lam
  have hγleP : edgeDominationNumber P L ≤ Fintype.card P := edgeDominationNumber_le_card_points
  have hP_le_L : Fintype.card P ≤ Fintype.card L :=
    IsBlockDesign.fintypeCard_points_le_fintypeCard_lines (k := k) (m := lam) hP hk hlam
  have hsub := design_v_sub_xPlus_eq hlam_pos hv_eq
  dsimp only at hsub
  constructor
  · intro heq
    obtain ⟨X, Y, hXY, hXcard, hYcard⟩ := exists_isIncidenceFree_card_eq_sub (P := P) (L := L)
    have hbal : Fintype.card P - X.card = Fintype.card L - Y.card := by omega
    have hXreal : (X.card : ℝ) = (Fintype.card P : ℝ) - (edgeDominationNumber P L : ℝ) := by
      rw [hXcard, Nat.cast_sub hγleP]
    have hXeq : (X.card : ℝ) = (r : ℝ) *
        (((k : ℝ) - (r : ℝ) - 2 +
          Real.sqrt (((r : ℝ) - (k : ℝ)) ^ 2 + 4 * ((r : ℝ) - (lam : ℝ)))) /
            (2 * (lam : ℝ))) + 1 := by linarith
    obtain ⟨n, hn_eq, hma, -⟩ :=
      (card_eq_iff_of_isIncidenceFree_design hP hk hlam hXY hbal).mp hXeq
    exact ⟨X, n, hn_eq, hma⟩
  · rintro ⟨S, n, hn_eq, hma⟩
    exact le_antisymm (edgeDominationNumber_le_of_maximalArc_optimal hP hk hlam hn_eq hma)
      (edgeDominationNumber_ge_of_design hP hk hlam)

/-- **Edge-domination lower bound in symmetric block designs**:
in a finite incomplete symmetric `(k, lam)`-block design (`|P| = |L| ≥ 2`, `k < |P|`, `1 ≤ lam`),
`k * ((k - √(k - lam)) / lam) ≤ edgeDominationNumber P L`. -/
theorem edgeDominationNumber_ge_of_symmetric_design [Fintype P] [Fintype L] {k lam : ℕ}
    [IsBlockDesign P L k lam] (hcard : Fintype.card P = Fintype.card L)
    (hP : 2 ≤ Fintype.card P) (hk : k < Fintype.card P) (hlam : 1 ≤ lam) :
    (k : ℝ) * (((k : ℝ) - Real.sqrt ((k : ℝ) - (lam : ℝ))) / (lam : ℝ)) ≤
      (edgeDominationNumber P L : ℝ) := by
  have hrep : replicationNumber P k lam = k :=
    IsBlockDesign.replicationNumber_eq_of_card_eq (L := L)
      (by simpa only [Nat.card_eq_fintype_card] using hcard)
      (by rwa [Nat.card_eq_fintype_card]) hlam
  have h := edgeDominationNumber_ge_of_design (P := P) (L := L) (k := k) (lam := lam) hP hk hlam
  dsimp only at h
  rwa [hrep, symmetric_dom_bound_eq (Nat.cast_ne_zero.mpr (by omega))] at h

/-- **Edge-domination equality characterization in symmetric block designs**:
equality holds in `edgeDominationNumber_ge_of_symmetric_design` if and only if `(P, L)` contains a
maximal `n`-arc of order `n = √(k - lam)`. -/
theorem edgeDominationNumber_eq_iff_of_symmetric_design [Fintype P] [Fintype L] {k lam : ℕ}
    [IsBlockDesign P L k lam] (hcard : Fintype.card P = Fintype.card L)
    (hP : 2 ≤ Fintype.card P) (hk : k < Fintype.card P) (hlam : 1 ≤ lam) :
    (edgeDominationNumber P L : ℝ) =
        (k : ℝ) * (((k : ℝ) - Real.sqrt ((k : ℝ) - (lam : ℝ))) / (lam : ℝ)) ↔
      ∃ (S : Finset P) (n : ℕ), (n : ℝ) = Real.sqrt ((k : ℝ) - (lam : ℝ)) ∧
        IsMaximalArc P L (S : Set P) n := by
  have hrep : replicationNumber P k lam = k :=
    IsBlockDesign.replicationNumber_eq_of_card_eq (L := L)
      (by simpa only [Nat.card_eq_fintype_card] using hcard)
      (by rwa [Nat.card_eq_fintype_card]) hlam
  have h := edgeDominationNumber_eq_iff_of_design (P := P) (L := L) (k := k) (lam := lam) hP hk hlam
  dsimp only at h
  rwa [hrep, symmetric_dom_bound_eq (Nat.cast_ne_zero.mpr (by omega)), symmetric_n_eq] at h

/-- **Symmetric-design edge-domination restatement**: in a finite incomplete symmetric
`(k, lam)`-block design,
`|P| - (k * √(k - lam) - k) / lam - 1 ≤ edgeDominationNumber P L`. -/
theorem edgeDominationNumber_ge_sub_of_symmetric_design [Fintype P] [Fintype L] {k lam : ℕ}
    [IsBlockDesign P L k lam] (hcard : Fintype.card P = Fintype.card L)
    (hP : 2 ≤ Fintype.card P) (hk : k < Fintype.card P) (hlam : 1 ≤ lam) :
    (Fintype.card P : ℝ) - ((k : ℝ) * Real.sqrt ((k : ℝ) - (lam : ℝ)) - (k : ℝ)) / (lam : ℝ) - 1 ≤
      (edgeDominationNumber P L : ℝ) := by
  have h := edgeDominationNumber_ge_of_symmetric_design (P := P) (L := L) (k := k) (lam := lam)
    hcard hP hk hlam
  have hrep : replicationNumber P k lam = k :=
    IsBlockDesign.replicationNumber_eq_of_card_eq (L := L)
      (by simpa only [Nat.card_eq_fintype_card] using hcard)
      (by rwa [Nat.card_eq_fintype_card]) hlam
  obtain ⟨hlam_pos, _, _, hv_eq, _⟩ := design_real_params (P := P) (L := L) hP hk hlam
  rw [hrep] at hv_eq
  have hv : (Fintype.card P : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / (lam : ℝ) + 1 := by
    have : (Fintype.card P : ℝ) - 1 = (k : ℝ) * ((k : ℝ) - 1) / (lam : ℝ) := by
      rw [eq_div_iff hlam_pos.ne']; exact hv_eq
    linarith
  have heq : (Fintype.card P : ℝ) -
      ((k : ℝ) * Real.sqrt ((k : ℝ) - (lam : ℝ)) - (k : ℝ)) / (lam : ℝ) - 1 =
      (k : ℝ) * (((k : ℝ) - Real.sqrt ((k : ℝ) - (lam : ℝ))) / (lam : ℝ)) := by
    rw [hv]; field_simp [hlam_pos.ne']; ring
  rwa [heq]

/-- **Projective-plane edge-domination lower bound**: in a symmetric
`(n^2 + n + 1, n + 1, 1)`-design with `1 ≤ n`,
`n^2 - n * √n + 2 * n - √n + 1 ≤ edgeDominationNumber P L`. -/
theorem edgeDominationNumber_ge_of_projective_plane [Fintype P] [Fintype L] {n : ℕ}
    [IsBlockDesign P L (n + 1) 1] (hP : Fintype.card P = n ^ 2 + n + 1)
    (hL : Fintype.card L = n ^ 2 + n + 1) (hn : 1 ≤ n) :
    (n : ℝ) ^ 2 - (n : ℝ) * Real.sqrt (n : ℝ) + 2 * (n : ℝ) - Real.sqrt (n : ℝ) + 1 ≤
      (edgeDominationNumber P L : ℝ) := by
  have hP2 : 2 ≤ Fintype.card P := by nlinarith
  have hk : n + 1 < Fintype.card P := by nlinarith
  have h := edgeDominationNumber_ge_of_symmetric_design (P := P) (L := L) (k := n + 1) (lam := 1)
    (hP.trans hL.symm) hP2 hk le_rfl
  push_cast at h
  have hsub : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
  rw [hsub] at h
  have heq : ((n : ℝ) + 1) * (((n : ℝ) + 1 - Real.sqrt (n : ℝ)) / 1) =
      (n : ℝ) ^ 2 - (n : ℝ) * Real.sqrt (n : ℝ) + 2 * (n : ℝ) - Real.sqrt (n : ℝ) + 1 := by ring
  rwa [heq] at h

end EdgeDominationDesignBounds

end Papers.arxiv_2211_14339

end
