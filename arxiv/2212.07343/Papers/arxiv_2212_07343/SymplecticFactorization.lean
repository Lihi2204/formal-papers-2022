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

public import Papers.arxiv_2212_07343.OrthogonalFactorization
public import Papers.arxiv_2212_07343.SignLemmas

import Mathlib.Algebra.Ring.NegOnePow

/-!
# Universal Symplectic Character Factorization (Theorem 3.3)

This module formalizes the degree-sign (`degreeSignAlgEquiv`) and antipode (`antipodeAlgEquiv`)
identities on universal characters, Theorem 3.3 factoring
$\varphi_t(\mathrm{sp}_\lambda)$ via conjugate duality from Section 5.4,
and a non-vanishing witness at $t = 4, n = 3$ from Seamus P. Albion, *Universal characters twisted
by roots of unity*, `arXiv:2212.07343v3` (Algebr. Comb. 6 (2023), no. 6, 1653–1676), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2212_07343.degreeSignAlgEquiv_univOrthogonal`,
  `Papers.arxiv_2212_07343.degreeSignAlgEquiv_univSymplectic`,
  `Papers.arxiv_2212_07343.degreeSignAlgEquiv_univRational`:
  action of the degree-sign involution $\epsilon$ on $\mathrm{o}_\lambda$,
  $\mathrm{sp}_\lambda$, and $\mathrm{rs}_{\lambda, \mu}$.
- `Papers.arxiv_2212_07343.antipodeAlgEquiv_univOrthogonal`,
  `Papers.arxiv_2212_07343.antipodeAlgEquiv_univSymplectic`,
  `Papers.arxiv_2212_07343.antipodeAlgEquiv_univOddOrthogonal`,
  `Papers.arxiv_2212_07343.antipodeAlgEquiv_univOddOrthogonalMinus`,
  `Papers.arxiv_2212_07343.antipodeAlgEquiv_univRational`:
  action of the antipode $\omega \circ \epsilon$ on universal characters.
- `Papers.arxiv_2212_07343.frobeniusSplit_univSymplectic`:
  Theorem 3.3, factoring $\varphi_t(\mathrm{sp}_\lambda)$ into
  $\mathrm{sp}_{\lambda^{(t-1)}}$, paired rational factors
  $\mathrm{rs}_{\lambda^{(r)}, \lambda^{(t-r-2)}}$, and $\mathrm{so}_{\lambda^{((t-2)/2)}}$
  (for even $t$).
- `Papers.arxiv_2212_07343.frobeniusSplit_univSymplectic_witness`:
  non-vanishing witness $\varphi_4(\mathrm{sp}_{\lambda'}) \neq 0$ over any nontrivial
  commutative ring, with $\lambda$ from Section 5.2.

## Source correspondence

Source file: `main.tex` (`arXiv:2212.07343v3`)

- Theorem 3.3 `\label{Thm_AK_sp}` (`main.tex:763–784`, Section 5.4 `\label{Sec_Proof3}` at
  `main.tex:1408–1455`).
-/

public section

namespace Papers.arxiv_2212_07343

open scoped BigOperators Finset
open TauCeti TauCeti.SymmetricFunction YoungDiagram

/-! ### 1. Degree-Sign and Antipode Actions on Universal Characters -/

section DegreeSignAndAntipode

private lemma det_negOnePow_row_col {A : Type*} [CommRing A] (lam : YoungDiagram) {m : ℕ}
    (hm : lam.colLen 0 ≤ m) (D : Matrix (Fin m) (Fin m) A) :
    (Matrix.of fun i j : Fin m ↦
      (((lam.rowLen i : ℤ) - i).negOnePow : A) *
        ((((j : ℕ) : ℤ).negOnePow : A) * D i j)).det =
      (-1 : A) ^ lam.card * D.det := by
  let C : Matrix (Fin m) (Fin m) A :=
    Matrix.of fun i j ↦ ((((j : ℕ) : ℤ).negOnePow : A)) * D i j
  change (Matrix.of fun i j : Fin m ↦
      (((lam.rowLen i : ℤ) - i).negOnePow : A) * C i j).det = _
  rw [Matrix.det_mul_column (fun i : Fin m ↦ (((lam.rowLen i : ℤ) - i).negOnePow : A)) C,
    show C.det = (∏ j : Fin m, ((((j : ℕ) : ℤ).negOnePow : A))) * D.det from
      Matrix.det_mul_row (fun j : Fin m ↦ ((((j : ℕ) : ℤ).negOnePow : A))) D,
    ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  have hprod :
      ∏ i : Fin m,
          ((((lam.rowLen i : ℤ) - i).negOnePow : A) * ((((i : ℕ) : ℤ).negOnePow : A))) =
        ∏ i : Fin m, (-1 : A) ^ lam.rowLen i := Finset.prod_congr rfl fun i _ ↦ by
    rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, sub_add_cancel, Int.coe_negOnePow,
      Int.natAbs_natCast]
  rw [hprod, Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i ↦ lam.rowLen i),
    ← YoungDiagram.card_eq_sum_range_rowLen lam hm]

private lemma negOnePow_sub_sub_two {A : Type*} [Ring A] (a b : ℤ) :
    ((a - b - 2).negOnePow : A) = (a.negOnePow : A) * (b.negOnePow : A) := by
  have h2 : (2 : ℤ).negOnePow = 1 := by decide
  rw [Int.negOnePow_sub, Int.negOnePow_sub, h2, mul_one, Units.val_mul, Int.cast_mul]

/-- Action of `degreeSignAlgEquiv` on `univOrthogonal`:
$\epsilon(\mathrm{o}_\lambda) = (-1)^{|\lambda|} \mathrm{o}_\lambda$. -/
theorem degreeSignAlgEquiv_univOrthogonal (R : Type*) [CommRing R] (lam : YoungDiagram) :
    degreeSignAlgEquiv R (univOrthogonal R lam) =
      (-1 : SymmetricFunction R) ^ lam.card * univOrthogonal R lam := by
  rw [univOrthogonal_def, ← AlgEquiv.coe_toAlgHom, AlgHom.map_det,
    ← det_negOnePow_row_col lam le_rfl (univOrthogonalMatrix R lam (lam.colLen 0))]
  congr 1; ext i j : 1
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, univOrthogonalMatrix_apply,
    AlgEquiv.coe_toAlgHom, map_sub, degreeSignAlgEquiv_hsymmZ, Matrix.of_apply,
    ← Int.coe_negOnePow, Int.negOnePow_add, negOnePow_sub_sub_two, Units.val_mul, Int.cast_mul]
  ring

/-- Action of `degreeSignAlgEquiv` on `univSymplectic`:
$\epsilon(\mathrm{sp}_\lambda) = (-1)^{|\lambda|} \mathrm{sp}_\lambda$. -/
theorem degreeSignAlgEquiv_univSymplectic (R : Type*) [CommRing R] (lam : YoungDiagram) :
    degreeSignAlgEquiv R (univSymplectic R lam) =
      (-1 : SymmetricFunction R) ^ lam.card * univSymplectic R lam := by
  rw [univSymplectic_def, ← AlgEquiv.coe_toAlgHom, AlgHom.map_det,
    ← det_negOnePow_row_col lam le_rfl (univSymplecticMatrix R lam (lam.colLen 0))]
  congr 1; ext i j : 1
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, univSymplecticMatrix_apply,
    AlgEquiv.coe_toAlgHom, Matrix.of_apply]
  split_ifs with hj
  · rw [hj, degreeSignAlgEquiv_hsymmZ, ← Int.coe_negOnePow]
    simp
  · rw [map_add, degreeSignAlgEquiv_hsymmZ, degreeSignAlgEquiv_hsymmZ, ← Int.coe_negOnePow,
      ← Int.coe_negOnePow]
    simp only [Int.negOnePow_add, Int.negOnePow_sub, Units.val_mul, Int.cast_mul]
    ring

/-- Action of `degreeSignAlgEquiv` on `univRational`:
$\epsilon(\mathrm{rs}_{\lambda,\mu}) = (-1)^{|\lambda| + |\mu|} \mathrm{rs}_{\lambda,\mu}$. -/
theorem degreeSignAlgEquiv_univRational (R : Type*) [CommRing R] (lam mu : YoungDiagram) :
    degreeSignAlgEquiv R (univRational R lam mu) =
      (-1 : SymmetricFunction R) ^ (lam.card + mu.card) * univRational R lam mu := by
  rw [univRational_eq_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  rw [Finset.mem_filter, YoungDiagram.mem_subdiagrams] at hν
  have h1 : ν.card ≤ lam.card := Finset.card_le_card hν.1
  have h2 : ν.transpose.card ≤ mu.card := Finset.card_le_card hν.2
  have htr : ν.transpose.card = ν.card := ν.card_transpose
  have hexp :
      (lam.card - ν.card) + (mu.card - ν.transpose.card) + 2 * ν.card =
        lam.card + mu.card := by omega
  rw [map_smul, map_mul, degreeSignAlgEquiv_of, degreeSignAlgEquiv_of]
  simp only [Algebra.smul_def, map_pow, map_neg, map_one]
  have hsq : (-1 : SymmetricFunction R) ^ (2 * ν.card) = 1 := by
    rw [pow_mul, neg_one_sq, one_pow]
  calc (-1 : SymmetricFunction R) ^ ν.card *
        (((-1 : SymmetricFunction R) ^ (lam.card - ν.card) *
            (DirectSum.of _ (lam.card - ν.card) (stableSkewSchur R ν lam) :
              SymmetricFunction R)) *
          ((-1 : SymmetricFunction R) ^ (mu.card - ν.transpose.card) *
            (DirectSum.of _ (mu.card - ν.transpose.card)
              (stableSkewSchur R ν.transpose mu) : SymmetricFunction R)))
      = ((-1 : SymmetricFunction R) ^ (lam.card - ν.card) *
          (-1 : SymmetricFunction R) ^ (mu.card - ν.transpose.card) *
          (-1 : SymmetricFunction R) ^ (2 * ν.card)) *
          ((-1 : SymmetricFunction R) ^ ν.card *
            ((DirectSum.of _ (lam.card - ν.card) (stableSkewSchur R ν lam) :
                SymmetricFunction R) *
              (DirectSum.of _ (mu.card - ν.transpose.card)
                (stableSkewSchur R ν.transpose mu) : SymmetricFunction R))) := by
        rw [hsq]; ring
    _ = (-1 : SymmetricFunction R) ^ (lam.card + mu.card) *
          ((-1 : SymmetricFunction R) ^ ν.card *
            ((DirectSum.of _ (lam.card - ν.card) (stableSkewSchur R ν lam) :
                SymmetricFunction R) *
              (DirectSum.of _ (mu.card - ν.transpose.card)
                (stableSkewSchur R ν.transpose mu) : SymmetricFunction R))) := by
        rw [← pow_add, ← pow_add, hexp]

/-- Action of `antipodeAlgEquiv` on `univOrthogonal`:
$(\omega \circ \epsilon)(\mathrm{o}_\lambda) = (-1)^{|\lambda|} \mathrm{sp}_{\lambda'}$. -/
theorem antipodeAlgEquiv_univOrthogonal (R : Type*) [CommRing R] (lam : YoungDiagram) :
    antipodeAlgEquiv R (univOrthogonal R lam) =
      (-1 : SymmetricFunction R) ^ lam.card * univSymplectic R lam.transpose := by
  rw [antipodeAlgEquiv_apply, omega_univOrthogonal, degreeSignAlgEquiv_univSymplectic,
    lam.card_transpose]

/-- Action of `antipodeAlgEquiv` on `univSymplectic`:
$(\omega \circ \epsilon)(\mathrm{sp}_\lambda) = (-1)^{|\lambda|} \mathrm{o}_{\lambda'}$. -/
theorem antipodeAlgEquiv_univSymplectic (R : Type*) [CommRing R] (lam : YoungDiagram) :
    antipodeAlgEquiv R (univSymplectic R lam) =
      (-1 : SymmetricFunction R) ^ lam.card * univOrthogonal R lam.transpose := by
  rw [antipodeAlgEquiv_apply, omega_univSymplectic, degreeSignAlgEquiv_univOrthogonal,
    lam.card_transpose]

/-- Action of `antipodeAlgEquiv` on `univOddOrthogonal`:
$(\omega \circ \epsilon)(\mathrm{so}_\lambda) = (-1)^{|\lambda|} \mathrm{so}^-_{\lambda'}$. -/
theorem antipodeAlgEquiv_univOddOrthogonal (R : Type*) [CommRing R] (lam : YoungDiagram) :
    antipodeAlgEquiv R (univOddOrthogonal R lam) =
      (-1 : SymmetricFunction R) ^ lam.card * univOddOrthogonalMinus R lam.transpose := by
  rw [antipodeAlgEquiv_apply, omega_univOddOrthogonal, degreeSignAlgEquiv_univOddOrthogonal,
    lam.card_transpose]

/-- Action of `antipodeAlgEquiv` on `univOddOrthogonalMinus`:
$(\omega \circ \epsilon)(\mathrm{so}^-_\lambda) = (-1)^{|\lambda|} \mathrm{so}_{\lambda'}$. -/
theorem antipodeAlgEquiv_univOddOrthogonalMinus (R : Type*) [CommRing R] (lam : YoungDiagram) :
    antipodeAlgEquiv R (univOddOrthogonalMinus R lam) =
      (-1 : SymmetricFunction R) ^ lam.card * univOddOrthogonal R lam.transpose := by
  rw [antipodeAlgEquiv_apply, omega_univOddOrthogonalMinus,
    degreeSignAlgEquiv_univOddOrthogonalMinus, lam.card_transpose]

/-- Action of `antipodeAlgEquiv` on `univRational`:
$(\omega \circ \epsilon)(\mathrm{rs}_{\lambda,\mu}) =
(-1)^{|\lambda|+|\mu|} \mathrm{rs}_{\lambda',\mu'}$. -/
theorem antipodeAlgEquiv_univRational (R : Type*) [CommRing R] (lam mu : YoungDiagram) :
    antipodeAlgEquiv R (univRational R lam mu) =
      (-1 : SymmetricFunction R) ^ (lam.card + mu.card) *
        univRational R lam.transpose mu.transpose := by
  rw [antipodeAlgEquiv_apply, omega_univRational, degreeSignAlgEquiv_univRational,
    lam.card_transpose, mu.card_transpose]

end DegreeSignAndAntipode

/-! ### 2. Theorem 3.3: Universal Symplectic Factorization ($\mathrm{sp}_\lambda$) -/

section SymplecticFactorization

private lemma runnerSortPerm_one (lam : YoungDiagram) (N : ℕ) :
    lam.runnerSortPerm 1 N = 1 := by
  symm
  rw [eq_runnerSortPerm_iff_mod_mono]
  refine ⟨fun _ _ _ ↦ by simp only [Nat.mod_one, le_refl], fun _ _ hj _ ↦ hj⟩

private lemma strictMono_fin_range_eq {m N : ℕ} (hm : m = N) (e : Fin m ↪o ℕ)
    (he : ∀ i : Fin m, e i < N) : ∀ i : Fin m, e i = i.1 := by
  have hge : ∀ k : ℕ, (hk : k < m) → k ≤ e ⟨k, hk⟩ := fun k ↦ by
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k < m := Nat.lt_of_succ_lt hk
      exact Nat.succ_le_of_lt ((ih hk').trans_lt (e.strictMono (Fin.mk_lt_mk.mpr k.lt_succ_self)))
  have hle_dist : ∀ d : ℕ, ∀ k : ℕ, (hk : k < m) → k + d = m → e ⟨k, hk⟩ + d ≤ N := fun d ↦ by
    induction d with
    | zero => intro k hk h0; omega
    | succ d ih =>
      intro k hk hsum
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · have hlt := he ⟨k, hk⟩; omega
      · have hk1 : k + 1 < m := by omega
        have h1 := ih (k + 1) hk1 (by omega)
        have hlt : e ⟨k, hk⟩ < e ⟨k + 1, hk1⟩ :=
          e.strictMono (Fin.mk_lt_mk.mpr k.lt_succ_self)
        omega
  intro i
  rcases i with ⟨i, hi⟩
  have h1 := hge i hi
  have h2 := hle_dist (m - i) i hi (Nat.add_sub_cancel' hi.le)
  dsimp only
  omega

private lemma macdonaldQuot_one (lam : YoungDiagram) : lam.macdonaldQuot 1 0 = lam := by
  set N := lam.colLen 0
  have hnN : lam.colLen 0 ≤ N * 1 := by simp [N]
  have hrc : lam.runnerCount 1 (N * 1) 0 = N := by
    have hsum := sum_runnerCount (le_refl 1) lam (N * 1)
    rw [Finset.sum_range_one] at hsum
    simpa [N] using hsum
  have hrc0 : lam.runnerCount 1 N 0 = N := by simpa using hrc
  have hcol_q : (lam.macdonaldQuot 1 0).colLen 0 ≤ N := by
    have h := colLen_macdonaldQuot_le_runnerCount (le_refl 1) hnN (by decide : 0 < 1)
    rwa [hrc] at h
  refine eq_of_betaNumber_eq hcol_q le_rfl fun k hk ↦ ?_
  have hk_rc : k < lam.runnerCount 1 (N * 1) 0 := by rwa [hrc]
  have hrun := runner_betaNumber_eq (le_refl 1) hnN (by decide : 0 < 1) hk_rc
  let e := (lam.runnerIndexSet 1 (N * 1) 0).orderEmbOfFin
    (card_runnerIndexSet 1 lam (N * 1) 0)
  have he_lt : ∀ i : Fin (lam.runnerCount 1 (N * 1) 0), e i < N := fun i ↦ by
    have hmem : e i ∈ lam.runnerIndexSet 1 (N * 1) 0 := Finset.orderEmbOfFin_mem _ _ i
    rw [mem_runnerIndexSet_iff] at hmem
    simpa using hmem.1
  have he_eq : e ⟨k, hk_rc⟩ = k := strictMono_fin_range_eq hrc e he_lt ⟨k, hk_rc⟩
  change lam.betaNumber (N * 1) (e ⟨k, hk_rc⟩) =
    1 * (lam.macdonaldQuot 1 0).betaNumber (lam.runnerCount 1 (N * 1) 0) k + 0 at hrun
  rw [he_eq, mul_one, one_mul, add_zero, hrc0] at hrun
  exact hrun.symm

private lemma sum_range_even_split {t : ℕ} (ht : 2 ≤ t) (h2 : 2 ∣ t) (f : ℕ → ℕ) :
    f (t - 1) + ((∑ j ∈ Finset.Ico 0 ((t - 1) / 2), (f j + f (t - j - 2))) +
        f ((t - 2) / 2)) =
      ∑ r ∈ Finset.range t, f r := by
  obtain ⟨k, rfl⟩ := h2
  have hk : 1 ≤ k := by omega
  have htop : ∑ r ∈ Finset.range (2 * k), f r =
      (∑ r ∈ Finset.Ico 0 (2 * k - 1), f r) + f (2 * k - 1) := by
    have h2k : 2 * k = (2 * k - 1) + 1 := by omega
    rw [h2k, Finset.sum_range_succ, Finset.range_eq_Ico]
    simp only [Nat.add_sub_cancel]
  have hsplit : ∑ r ∈ Finset.Ico 0 (2 * k - 1), f r =
      (∑ r ∈ Finset.Ico 0 (k - 1), f r) + f (k - 1) + ∑ r ∈ Finset.Ico k (2 * k - 1), f r := by
    rw [← Finset.sum_Ico_consecutive f (Nat.zero_le (k - 1)) (by omega : k - 1 ≤ 2 * k - 1),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : k - 1 < 2 * k - 1),
      show (k - 1) + 1 = k by omega]
    ring
  have hbij : ∑ r ∈ Finset.Ico k (2 * k - 1), f r =
      ∑ j ∈ Finset.Ico 0 (k - 1), f (2 * k - j - 2) := by
    refine Finset.sum_bij (fun r _ ↦ 2 * k - r - 2) (fun r hr ↦ ?_)
      (fun r₁ hr₁ r₂ hr₂ h ↦ ?_) (fun j hj ↦ ?_) (fun r hr ↦ ?_)
    · rw [Finset.mem_Ico] at hr ⊢; omega
    · rw [Finset.mem_Ico] at hr₁ hr₂; omega
    · rw [Finset.mem_Ico] at hj
      exact ⟨2 * k - j - 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Ico] at hr; rw [show 2 * k - (2 * k - r - 2) - 2 = r by omega]
  rw [htop, hsplit, hbij, Finset.sum_add_distrib,
    show (2 * k - 1) / 2 = k - 1 by omega, show (2 * k - 2) / 2 = k - 1 by omega]
  ring

private lemma runnerCount_transpose_shift {t : ℕ} (ht : 2 ≤ t) (lam : YoungDiagram) {m : ℕ}
    (hm_col : lam.colLen 0 ≤ m * t) (hm_row : lam.rowLen 0 ≤ m * t)
    (hsymp : (lam.macdonaldCore t).IsSymplecticDiagram) {r : ℕ} (hr1 : 1 ≤ r) (hrt : r < t) :
    lam.transpose.runnerCount t (m * t) r = lam.runnerCount t (m * t) (r - 1) := by
  have h1 := runnerCount_add_runnerCount_transpose (by omega : 1 ≤ t) lam hm_col hm_row
    (by omega : t - 1 - r < t)
  rw [show t - 1 - (t - 1 - r) = r by omega] at h1
  have h2 := ((isSymplecticDiagram_tCore_iff_runnerCount ht lam hm_col).mp hsymp).2
    (t - 1 - r) (by omega)
  rw [show t - 2 - (t - 1 - r) = r - 1 by omega] at h2
  omega

private lemma epsOrthogonal_transpose_eq {t : ℕ} (ht : 2 ≤ t) (lam : YoungDiagram) {m : ℕ}
    (hm_col : lam.colLen 0 ≤ m * t) (hm_row : lam.rowLen 0 ≤ m * t)
    (hsymp : (lam.macdonaldCore t).IsSymplecticDiagram) :
    epsOrthogonal t lam.transpose m = epsSymplectic t lam m + (lam.macdonaldCore t).durfee := by
  rw [epsOrthogonal_def, epsSymplectic_def, macdonaldCore_transpose, durfee_transpose]
  have hbij :
      ∑ r ∈ Finset.Ico ((t + 2) / 2) t, (lam.transpose.runnerCount t (m * t) r + 1).choose 2 =
        ∑ r ∈ Finset.Ico (t / 2) (t - 1), (lam.runnerCount t (m * t) r + 1).choose 2 := by
    refine Finset.sum_bij (fun r _ ↦ r - 1) (fun r hr ↦ ?_)
      (fun r₁ hr₁ r₂ hr₂ h ↦ ?_) (fun j hj ↦ ?_) (fun r hr ↦ ?_)
    · rw [Finset.mem_Ico] at hr ⊢; omega
    · rw [Finset.mem_Ico] at hr₁ hr₂; omega
    · rw [Finset.mem_Ico] at hj
      exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel j 1⟩
    · rw [Finset.mem_Ico] at hr
      rw [runnerCount_transpose_shift ht lam hm_col hm_row hsymp (by omega) hr.2]
  rw [hbij]
  omega

private lemma sign_runnerSortPerm_transpose_of_symp {t : ℕ} (ht : 2 ≤ t) (lam : YoungDiagram)
    {m : ℕ} (hm_col : lam.colLen 0 ≤ m * t) (hm_row : lam.rowLen 0 ≤ m * t)
    (hsymp : (lam.macdonaldCore t).IsSymplecticDiagram) :
    Equiv.Perm.sign (lam.transpose.runnerSortPerm t (m * t)) =
      (-1 : ℤˣ) ^ ((t - 1) * (∑ r ∈ Finset.range t, (lam.macdonaldQuot t r).card) +
          (lam.macdonaldCore t).durfee) *
        Equiv.Perm.sign (lam.runnerSortPerm t (m * t)) := by
  have ht1 : 1 ≤ t := by omega
  let c := lam.macdonaldCore t
  have hc : c.IsCore t := isCore_macdonaldCore ht1 lam
  have htile : lam.IsRibbonTileable t c :=
    (isRibbonTileable_iff_tCore_and_quotient ht1 lam c).mpr
      ⟨(macdonaldCore_macdonaldCore t lam).symm, fun r _ ↦ by
        rw [macdonaldQuot_of_isCore hc r]; exact bot_le⟩
  have htile' : lam.transpose.IsRibbonTileable t c.transpose :=
    isRibbonTileable_transpose_iff.mpr htile
  have hm'_col : lam.transpose.colLen 0 ≤ m * t := by simpa [colLen_transpose] using hm_row
  have hc_col : c.colLen 0 ≤ m * t := colLen_macdonaldCore_le_of_colLen_le ht1 hm_col
  have hc_row : c.rowLen 0 ≤ m * t := by
    rw [← colLen_transpose, ← macdonaldCore_transpose]
    exact colLen_macdonaldCore_le_of_colLen_le ht1 hm'_col
  have h45 := ribbonSign_eq_runnerSortPerm_mul ht1 htile hm_col
  have h45' := ribbonSign_eq_runnerSortPerm_mul ht1 htile' hm'_col
  have h46 := ribbonSign_mul_ribbonSign_transpose ht1 htile
  have h47 := sign_runnerSortPerm_mul_transpose_of_isOrthogonal_or_isSymplectic ht1 hc
    (Or.inr hsymp) hc_col hc_row
  have hquot_zero :
      (∑ r ∈ Finset.range t, ((lam.macdonaldQuot t r).card - (c.macdonaldQuot t r).card)) =
        ∑ r ∈ Finset.range t, (lam.macdonaldQuot t r).card := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [macdonaldQuot_of_isCore hc r, show (⊥ : YoungDiagram).card = 0 from rfl, Nat.sub_zero]
  rw [hquot_zero] at h46
  have hprod :
      (Equiv.Perm.sign (lam.runnerSortPerm t (m * t)) *
          Equiv.Perm.sign (lam.transpose.runnerSortPerm t (m * t))) *
        (Equiv.Perm.sign (c.runnerSortPerm t (m * t)) *
          Equiv.Perm.sign (c.transpose.runnerSortPerm t (m * t))) =
        (-1 : ℤˣ) ^ ((t - 1) * ∑ r ∈ Finset.range t, (lam.macdonaldQuot t r).card) := by
    have hmul := congrArg₂ (· * ·) h45 h45'
    rw [← h46]
    calc (Equiv.Perm.sign (lam.runnerSortPerm t (m * t)) *
            Equiv.Perm.sign (lam.transpose.runnerSortPerm t (m * t))) *
          (Equiv.Perm.sign (c.runnerSortPerm t (m * t)) *
            Equiv.Perm.sign (c.transpose.runnerSortPerm t (m * t)))
        = (Equiv.Perm.sign (lam.runnerSortPerm t (m * t)) *
            Equiv.Perm.sign (c.runnerSortPerm t (m * t))) *
          (Equiv.Perm.sign (lam.transpose.runnerSortPerm t (m * t)) *
            Equiv.Perm.sign (c.transpose.runnerSortPerm t (m * t))) := by ac_rfl
      _ = lam.ribbonSign t c * lam.transpose.ribbonSign t c.transpose := hmul.symm
  rw [h47] at hprod
  have hstep1 := congrArg (· * (-1 : ℤˣ) ^ c.durfee) hprod
  rw [mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one, ← pow_add] at hstep1
  have hstep2 := congrArg (Equiv.Perm.sign (lam.runnerSortPerm t (m * t)) * ·) hstep1
  rw [← mul_assoc, Int.units_mul_self, one_mul, mul_comm (Equiv.Perm.sign _)] at hstep2
  exact hstep2

private lemma units_neg_one_pow_cast {R : Type*} [CommRing R] (k : ℕ) :
    ((((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) : SymmetricFunction R) = (-1 : SymmetricFunction R) ^ k := by
  push_cast; rfl

private lemma even_parity_add_mul_quot {t : ℕ} (ht : 2 ≤ t) (Q e d : ℕ) :
    Even (((if 2 ∣ t then Q else 0) + (e + d) + ((t - 1) * Q + d)) + e) := by
  have hQ : Even ((if 2 ∣ t then Q else 0) + (t - 1) * Q) := by
    by_cases h2 : 2 ∣ t
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        show Q + (t - 1) * Q = t * Q by
          calc Q + (t - 1) * Q = 1 * Q + (t - 1) * Q := by rw [one_mul]
            _ = (1 + (t - 1)) * Q := (Nat.add_mul 1 (t - 1) Q).symm
            _ = t * Q := by congr 1; omega]
      exact (even_iff_two_dvd.mpr h2).mul_right Q
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2), zero_add]
      rcases Nat.even_or_odd t with he | ho
      · exact absurd (even_iff_two_dvd.mp he) h2
      · obtain ⟨k, rfl⟩ := ho
        rw [show 2 * k + 1 - 1 = 2 * k by omega, mul_assoc]
        exact even_two_mul _
  rw [show (if 2 ∣ t then Q else 0) + (e + d) + ((t - 1) * Q + d) + e =
      (2 * e + 2 * d) + ((if 2 ∣ t then Q else 0) + (t - 1) * Q) by ring]
  exact ((even_two_mul e).add (even_two_mul d)).add hQ

private lemma ite_classical_pos {P : Prop} {α : Type*} {a b : α} (h : P) :
    @ite _ P (Classical.propDecidable _) a b = a :=
  (@ite_eq_left_iff _ P (Classical.propDecidable _) a b).mpr fun hn ↦ absurd h hn

private lemma ite_classical_neg {P : Prop} {α : Type*} {a b : α} (h : ¬ P) :
    @ite _ P (Classical.propDecidable _) a b = b :=
  (@ite_eq_right_iff _ P (Classical.propDecidable _) a b).mpr fun hp ↦ absurd hp h

/-- **Theorem 3.3 (`\label{Thm_AK_sp}`, Universal symplectic factorization under $\varphi_t$)**:
for `1 ≤ t`, `n : ℕ`, and `lam.colLen 0 ≤ n * t`, $\varphi_t(\mathrm{sp}_\lambda) = 0$ unless
`lam.macdonaldCore t` is symplectic, in which case it factors as
$(-1)^{\varepsilon^{\mathrm{sp}}_{\lambda; nt}} \mathrm{sgn}(w_t(\lambda; nt))\,
\mathrm{sp}_{\lambda^{(t - 1)}} \prod_{r = 0}^{\lfloor (t - 3)/2 \rfloor}
\mathrm{rs}_{\lambda^{(r)}, \lambda^{(t - r - 2)}}$ times $\mathrm{so}_{\lambda^{((t - 2)/2)}}$
(for even $t$) or $1$ (for odd $t$). -/
theorem frobeniusSplit_univSymplectic {R : Type*} [CommRing R] {t : ℕ} (ht : 1 ≤ t)
    (lam : YoungDiagram) {n : ℕ} (hn : lam.colLen 0 ≤ n * t) :
    frobeniusSplit R t (univSymplectic R lam) =
      @ite _ (lam.macdonaldCore t).IsSymplecticDiagram (Classical.propDecidable _)
        (((((-1 : ℤˣ) ^ epsSymplectic t lam n *
            Equiv.Perm.sign (lam.runnerSortPerm t (n * t)) : ℤˣ) : ℤ) : SymmetricFunction R) *
          (univSymplectic R (lam.macdonaldQuot t (t - 1)) *
            (∏ r ∈ Finset.Ico 0 ((t - 1) / 2),
              univRational R (lam.macdonaldQuot t r) (lam.macdonaldQuot t (t - r - 2))) *
            if 2 ∣ t then univOddOrthogonal R (lam.macdonaldQuot t ((t - 2) / 2)) else 1))
        0 := by
  rcases Nat.eq_or_lt_of_le ht with rfl | ht2_lt
  · have hsymp : (lam.macdonaldCore 1).IsSymplecticDiagram := by
      rw [macdonaldCore_one, isSymplecticDiagram_def]; exact isFrobeniusAsymmetric_bot 1
    have heps : epsSymplectic 1 lam n = 0 := by
      rw [epsSymplectic_def, show 1 - 1 = 0 by rfl, show 0 / 2 = 0 by rfl, Finset.Ico_self,
        Finset.sum_empty, zero_add, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
    rw [frobeniusSplit_one, AlgHom.id_apply, ite_classical_pos hsymp, heps,
      runnerSortPerm_one, Equiv.Perm.sign_one, pow_zero, mul_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), show 1 - 1 = 0 by rfl,
      show 0 / 2 = 0 by rfl, Finset.Ico_self, Finset.prod_empty, macdonaldQuot_one]
    simp
  have ht2 : 2 ≤ t := ht2_lt
  set lam' := lam.transpose
  set m := n + lam.rowLen 0
  have hnm : n ≤ m := Nat.le_add_right n _
  have hm_col : lam.colLen 0 ≤ m * t := hn.trans (Nat.mul_le_mul_right t hnm)
  have hm_row : lam.rowLen 0 ≤ m * t := by
    calc lam.rowLen 0 = lam.rowLen 0 * 1 := (mul_one _).symm
      _ ≤ lam.rowLen 0 * t := Nat.mul_le_mul_left _ ht
      _ ≤ m * t := Nat.mul_le_mul_right t (Nat.le_add_left _ n)
  have hm'_col : lam'.colLen 0 ≤ m * t := by simpa [lam', colLen_transpose] using hm_row
  have hsym_eq : univSymplectic R lam = omega R (univOrthogonal R lam') := by
    rw [omega_univOrthogonal, lam.transpose_transpose]
  have horth_iff : (lam'.macdonaldCore t).IsOrthogonalDiagram ↔
      (lam.macdonaldCore t).IsSymplecticDiagram := by
    rw [macdonaldCore_transpose, isOrthogonalDiagram_transpose_iff]
  have hprod_reidx :
      ∏ r ∈ Finset.Ico 1 ((t + 1) / 2),
          univRational R (lam'.macdonaldQuot t r) (lam'.macdonaldQuot t (t - r)) =
        ∏ r ∈ Finset.Ico 0 ((t - 1) / 2),
          univRational R ((lam.macdonaldQuot t r).transpose)
            ((lam.macdonaldQuot t (t - r - 2)).transpose) := by
    refine Finset.prod_bij (fun r _ ↦ r - 1) (fun r hr ↦ ?_)
      (fun r₁ hr₁ r₂ hr₂ h ↦ ?_) (fun j hj ↦ ?_) (fun r hr ↦ ?_)
    · rw [Finset.mem_Ico] at hr ⊢; omega
    · rw [Finset.mem_Ico] at hr₁ hr₂; omega
    · rw [Finset.mem_Ico] at hj
      exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel j 1⟩
    · rw [Finset.mem_Ico] at hr
      rw [macdonaldQuot_transpose ht lam (by omega : r < t),
        macdonaldQuot_transpose ht lam (by omega : t - r < t),
        show t - 1 - (t - r) = r - 1 by omega, show t - 1 - r = t - (r - 1) - 2 by omega,
        univRational_comm]
  have hq0 : lam'.macdonaldQuot t 0 = (lam.macdonaldQuot t (t - 1)).transpose := by
    rw [macdonaldQuot_transpose ht lam ht, Nat.sub_zero]
  by_cases hsymp : (lam.macdonaldCore t).IsSymplecticDiagram
  · have horth : (lam'.macdonaldCore t).IsOrthogonalDiagram := horth_iff.mpr hsymp
    rw [ite_classical_pos hsymp]
    have hsplit_orth := frobeniusSplit_univOrthogonal (R := R) ht lam' hm'_col
    rw [ite_classical_pos horth] at hsplit_orth
    let Q := ∑ r ∈ Finset.range t, (lam.macdonaldQuot t r).card
    have hbody :
        frobeniusSplit R t (univSymplectic R lam) =
          (((((-1 : ℤˣ) ^ (if 2 ∣ t then Q else 0) *
              ((-1 : ℤˣ) ^ epsOrthogonal t lam' m *
                Equiv.Perm.sign (lam'.runnerSortPerm t (m * t)))) : ℤˣ) : ℤ) :
              SymmetricFunction R) *
            (univSymplectic R (lam.macdonaldQuot t (t - 1)) *
              (∏ r ∈ Finset.Ico 0 ((t - 1) / 2),
                univRational R (lam.macdonaldQuot t r) (lam.macdonaldQuot t (t - r - 2))) *
              if 2 ∣ t then univOddOrthogonal R (lam.macdonaldQuot t ((t - 2) / 2)) else 1) := by
      by_cases h2 : 2 ∣ t
      · have heven : Even t := even_iff_two_dvd.mpr h2
        have hcomp := AlgHom.congr_fun
          (frobeniusSplit_comp_omega_of_even (R := R) ht heven) (univOrthogonal R lam')
        change frobeniusSplit R t (omega R (univOrthogonal R lam')) =
          antipodeAlgEquiv R (frobeniusSplit R t (univOrthogonal R lam')) at hcomp
        rw [hsym_eq, hcomp, hsplit_orth, ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
          hq0, hprod_reidx, macdonaldQuot_transpose ht lam (by omega : t / 2 < t),
          show t - 1 - t / 2 = (t - 2) / 2 by omega]
        rw [map_mul, map_mul, map_mul, map_intCast, map_prod,
          antipodeAlgEquiv_univOrthogonal, transpose_transpose, card_transpose,
          antipodeAlgEquiv_univOddOrthogonalMinus, transpose_transpose, card_transpose]
        have hprod_anti :
            (∏ r ∈ Finset.Ico 0 ((t - 1) / 2),
                antipodeAlgEquiv R (univRational R ((lam.macdonaldQuot t r).transpose)
                  ((lam.macdonaldQuot t (t - r - 2)).transpose))) =
              (-1 : SymmetricFunction R) ^
                (∑ r ∈ Finset.Ico 0 ((t - 1) / 2),
                  ((lam.macdonaldQuot t r).card + (lam.macdonaldQuot t (t - r - 2)).card)) *
                ∏ r ∈ Finset.Ico 0 ((t - 1) / 2),
                  univRational R (lam.macdonaldQuot t r) (lam.macdonaldQuot t (t - r - 2)) := by
          have hcongr : ∀ r ∈ Finset.Ico 0 ((t - 1) / 2),
              antipodeAlgEquiv R (univRational R ((lam.macdonaldQuot t r).transpose)
                ((lam.macdonaldQuot t (t - r - 2)).transpose)) =
              (-1 : SymmetricFunction R) ^
                ((lam.macdonaldQuot t r).card + (lam.macdonaldQuot t (t - r - 2)).card) *
                univRational R (lam.macdonaldQuot t r) (lam.macdonaldQuot t (t - r - 2)) := by
            intro r _
            rw [antipodeAlgEquiv_univRational, transpose_transpose, transpose_transpose,
              card_transpose, card_transpose]
          rw [Finset.prod_congr rfl hcongr, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        rw [hprod_anti, ← units_neg_one_pow_cast (R := R), ← units_neg_one_pow_cast (R := R),
          ← units_neg_one_pow_cast (R := R)]
        have hQ_eq :
            (lam.macdonaldQuot t (t - 1)).card +
                ((∑ r ∈ Finset.Ico 0 ((t - 1) / 2),
                  ((lam.macdonaldQuot t r).card + (lam.macdonaldQuot t (t - r - 2)).card)) +
                  (lam.macdonaldQuot t ((t - 2) / 2)).card) = Q :=
          sum_range_even_split ht2 h2 (fun r ↦ (lam.macdonaldQuot t r).card)
        have hmul_pow :
            (-1 : ℤˣ) ^ (lam.macdonaldQuot t (t - 1)).card *
                ((-1 : ℤˣ) ^ ∑ r ∈ Finset.Ico 0 ((t - 1) / 2),
                  ((lam.macdonaldQuot t r).card + (lam.macdonaldQuot t (t - r - 2)).card)) *
                  (-1 : ℤˣ) ^ (lam.macdonaldQuot t ((t - 2) / 2)).card =
              (-1 : ℤˣ) ^ Q := by
          rw [mul_assoc, ← pow_add, ← pow_add, hQ_eq]
        have hre :
            ((((-1 : ℤˣ) ^ epsOrthogonal t lam' m *
                Equiv.Perm.sign (lam'.runnerSortPerm t (m * t)) : ℤˣ) : ℤ) :
                SymmetricFunction R) *
              ((((-1 : ℤˣ) ^ (lam.macdonaldQuot t (t - 1)).card : ℤˣ) : ℤ) *
                  univSymplectic R (lam.macdonaldQuot t (t - 1)) *
                (((((-1 : ℤˣ) ^ ∑ r ∈ Finset.Ico 0 ((t - 1) / 2),
                    ((lam.macdonaldQuot t r).card +
                      (lam.macdonaldQuot t (t - r - 2)).card) : ℤˣ) : ℤ) :
                    SymmetricFunction R) *
                  ∏ r ∈ Finset.Ico 0 ((t - 1) / 2),
                    univRational R (lam.macdonaldQuot t r) (lam.macdonaldQuot t (t - r - 2))) *
                ((((-1 : ℤˣ) ^ (lam.macdonaldQuot t ((t - 2) / 2)).card : ℤˣ) : ℤ) *
                  univOddOrthogonal R (lam.macdonaldQuot t ((t - 2) / 2)))) =
              (((((-1 : ℤˣ) ^ (lam.macdonaldQuot t (t - 1)).card *
                  ((-1 : ℤˣ) ^ ∑ r ∈ Finset.Ico 0 ((t - 1) / 2),
                    ((lam.macdonaldQuot t r).card + (lam.macdonaldQuot t (t - r - 2)).card)) *
                    (-1 : ℤˣ) ^ (lam.macdonaldQuot t ((t - 2) / 2)).card) *
                  ((-1 : ℤˣ) ^ epsOrthogonal t lam' m *
                    Equiv.Perm.sign (lam'.runnerSortPerm t (m * t))) : ℤˣ) : ℤ) :
                  SymmetricFunction R) *
                (univSymplectic R (lam.macdonaldQuot t (t - 1)) *
                  (∏ r ∈ Finset.Ico 0 ((t - 1) / 2),
                    univRational R (lam.macdonaldQuot t r) (lam.macdonaldQuot t (t - r - 2))) *
                  univOddOrthogonal R (lam.macdonaldQuot t ((t - 2) / 2))) := by
          push_cast; ring
        rw [hre, hmul_pow]
      · have hodd : Odd t := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp h2)
        rw [hsym_eq, ← omega_frobeniusSplit hodd, hsplit_orth,
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2), hq0, hprod_reidx]
        rw [map_mul, map_mul, map_mul, map_intCast, map_one, omega_univOrthogonal,
          transpose_transpose, map_prod]
        have hprod_om :
            (∏ r ∈ Finset.Ico 0 ((t - 1) / 2),
                omega R (univRational R ((lam.macdonaldQuot t r).transpose)
                  ((lam.macdonaldQuot t (t - r - 2)).transpose))) =
              ∏ r ∈ Finset.Ico 0 ((t - 1) / 2),
                univRational R (lam.macdonaldQuot t r) (lam.macdonaldQuot t (t - r - 2)) :=
          Finset.prod_congr rfl fun r _ ↦ by
            rw [omega_univRational, transpose_transpose, transpose_transpose]
        rw [hprod_om, pow_zero, one_mul]
    rw [hbody]
    congr 2
    have hsign_u :
        (-1 : ℤˣ) ^ (if 2 ∣ t then Q else 0) *
            ((-1 : ℤˣ) ^ epsOrthogonal t lam' m *
              Equiv.Perm.sign (lam'.runnerSortPerm t (m * t))) =
          (-1 : ℤˣ) ^ epsSymplectic t lam m * Equiv.Perm.sign (lam.runnerSortPerm t (m * t)) := by
      rw [epsOrthogonal_transpose_eq ht2 lam hm_col hm_row hsymp,
        sign_runnerSortPerm_transpose_of_symp ht2 lam hm_col hm_row hsymp]
      calc (-1 : ℤˣ) ^ (if 2 ∣ t then Q else 0) *
            ((-1 : ℤˣ) ^ (epsSymplectic t lam m + (lam.macdonaldCore t).durfee) *
              ((-1 : ℤˣ) ^ ((t - 1) * Q + (lam.macdonaldCore t).durfee) *
                Equiv.Perm.sign (lam.runnerSortPerm t (m * t))))
          = ((-1 : ℤˣ) ^ (if 2 ∣ t then Q else 0) *
              (-1 : ℤˣ) ^ (epsSymplectic t lam m + (lam.macdonaldCore t).durfee) *
              (-1 : ℤˣ) ^ ((t - 1) * Q + (lam.macdonaldCore t).durfee)) *
              Equiv.Perm.sign (lam.runnerSortPerm t (m * t)) := by ac_rfl
        _ = (-1 : ℤˣ) ^ ((if 2 ∣ t then Q else 0) +
                (epsSymplectic t lam m + (lam.macdonaldCore t).durfee) +
                ((t - 1) * Q + (lam.macdonaldCore t).durfee)) *
              Equiv.Perm.sign (lam.runnerSortPerm t (m * t)) := by
            rw [← pow_add, ← pow_add]
        _ = (-1 : ℤˣ) ^ epsSymplectic t lam m *
              Equiv.Perm.sign (lam.runnerSortPerm t (m * t)) := by
            congr 1
            exact neg_one_pow_eq_of_even_add
              (even_parity_add_mul_quot ht2 Q (epsSymplectic t lam m) (lam.macdonaldCore t).durfee)
    rw [hsign_u, sign_epsSymplectic_mul_runnerSortPerm_eq ht2 lam hsymp hm_col hn]
  · have hnot_orth : ¬ (lam'.macdonaldCore t).IsOrthogonalDiagram := mt horth_iff.mp hsymp
    rw [ite_classical_neg hsymp]
    have hsplit_orth := frobeniusSplit_univOrthogonal (R := R) ht lam' hm'_col
    rw [ite_classical_neg hnot_orth] at hsplit_orth
    by_cases h2 : 2 ∣ t
    · have heven : Even t := even_iff_two_dvd.mpr h2
      have hcomp := AlgHom.congr_fun
        (frobeniusSplit_comp_omega_of_even (R := R) ht heven) (univOrthogonal R lam')
      change frobeniusSplit R t (omega R (univOrthogonal R lam')) =
        antipodeAlgEquiv R (frobeniusSplit R t (univOrthogonal R lam')) at hcomp
      rw [hsym_eq, hcomp, hsplit_orth, map_zero]
    · have hodd : Odd t := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp h2)
      rw [hsym_eq, ← omega_frobeniusSplit hodd, hsplit_orth, map_zero]

end SymplecticFactorization

/-! ### 3. Non-Vanishing Witness from Section 5.2 -/

section Witness

private lemma example42_transpose_symp :
    (example42Diagram.transpose.macdonaldCore 4).IsSymplecticDiagram := by
  rw [macdonaldCore_transpose, isSymplecticDiagram_transpose_iff]
  exact example42Diagram_tCore.2

/-- Non-vanishing witness for Theorem 3.3: for $\lambda'$ the conjugate
of $\lambda = (12^3, 8^3, 7^2, 3^2, 2)$ from Section 5.2 and $t = 4$,
$\varphi_4(\mathrm{sp}_{\lambda'}) \neq 0$ over any nontrivial commutative ring `R`. -/
theorem frobeniusSplit_univSymplectic_witness {R : Type*} [CommRing R] [Nontrivial R] :
    frobeniusSplit R 4 (univSymplectic R example42Diagram.transpose) ≠ 0 := by
  let q0 := YoungDiagram.ofRowLensFin ![2, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
  let q1 := YoungDiagram.ofRowLensFin ![4, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  let q2 := YoungDiagram.ofRowLensFin ![3, 2, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  let q3 := YoungDiagram.ofRowLensFin ![2, 1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  have hcol0 : q0.transpose.colLen 0 ≤ 4 := by
    rw [colLen_transpose]; dsimp [q0]; rw [rowLen_ofRowLensFin_nat]; decide
  have hcol1 : q1.transpose.colLen 0 ≤ 4 := by
    rw [colLen_transpose]; dsimp [q1]; rw [rowLen_ofRowLensFin_nat]; decide
  have hcol2 : q2.transpose.colLen 0 ≤ 4 := by
    rw [colLen_transpose]; dsimp [q2]; rw [rowLen_ofRowLensFin_nat]; decide
  have hcol3 : q3.transpose.colLen 0 ≤ 4 := by
    rw [colLen_transpose]; dsimp [q3]; rw [rowLen_ofRowLensFin_nat]; decide
  have hne :
      univSymplectic R q0.transpose * univRational R q3.transpose q1.transpose *
        univOddOrthogonal R q2.transpose ≠ 0 := by
    have htop := isTopPoly_mul
      (isTopPoly_mul (isTopPoly_univSymplectic R 4 q0.transpose)
        (isTopPoly_univRational R 4 q3.transpose q1.transpose))
      (isTopPoly_univOddOrthogonal R 4 q2.transpose)
    have hdom := isRowDom_mul
      (isRowDom_mul (isRowDom_diagramSchurPoly (R := R) hcol0)
        (isRowDom_mul (isRowDom_diagramSchurPoly (R := R) hcol3)
          (isRowDom_diagramSchurPoly (R := R) hcol1)))
      (isRowDom_diagramSchurPoly (R := R) hcol2)
    exact ne_zero_of_isTopPoly_of_isRowDom htop hdom
  have hn : example42Diagram.transpose.colLen 0 ≤ example42Diagram.transpose.colLen 0 * 4 :=
    Nat.le_mul_of_pos_right _ (by decide)
  rw [frobeniusSplit_univSymplectic (by omega : 1 ≤ 4) example42Diagram.transpose hn,
    ite_classical_pos example42_transpose_symp,
    ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : 2 ∣ 4) h),
    show Finset.Ico 0 ((4 - 1) / 2) = {0} by decide, Finset.prod_singleton,
    macdonaldQuot_transpose (by omega) example42Diagram (by decide : 4 - 1 < 4),
    macdonaldQuot_transpose (by omega) example42Diagram (by decide : 0 < 4),
    macdonaldQuot_transpose (by omega) example42Diagram (by decide : 4 - 0 - 2 < 4),
    macdonaldQuot_transpose (by omega) example42Diagram (by decide : (4 - 2) / 2 < 4),
    show 4 - 1 - (4 - 1) = 0 by decide, show 4 - 1 - 0 = 3 by decide,
    show 4 - 1 - (4 - 0 - 2) = 1 by decide, show 4 - 1 - (4 - 2) / 2 = 2 by decide,
    example42Diagram_macdonaldQuot.1, example42Diagram_macdonaldQuot.2.1,
    example42Diagram_macdonaldQuot.2.2.1, example42Diagram_macdonaldQuot.2.2.2]
  change _ * (univSymplectic R q0.transpose * univRational R q3.transpose q1.transpose *
      univOddOrthogonal R q2.transpose) ≠ 0
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^
      epsSymplectic 4 example42Diagram.transpose (example42Diagram.transpose.colLen 0) *
      Equiv.Perm.sign (example42Diagram.transpose.runnerSortPerm 4
        (example42Diagram.transpose.colLen 0 * 4))) with hs | hs
  · rw [hs]; simpa using hne
  · rw [hs]; simpa [neg_ne_zero] using hne

end Witness

end Papers.arxiv_2212_07343
