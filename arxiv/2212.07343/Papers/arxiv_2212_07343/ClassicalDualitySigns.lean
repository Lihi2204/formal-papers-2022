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

public import Papers.arxiv_2212_07343.OddOrthogonalFactorization
public import Papers.arxiv_2212_07343.RationalFactorization
public import Papers.arxiv_2212_07343.SymplecticFactorization

/-!
# Classical Duality Signs, Even-$t$ Characterizations, and $\mathrm{BC}_n$ Specializations

Formalizes Proposition 3.5 (`\label{Prop_signs}`, `main.tex:840–852`, Section 5.6 `1528–1556`),
the remark after Proposition 3.5 (`main.tex:854–856`), and the $\mathrm{BC}_n$ reciprocal Laurent
specialization remark (`main.tex:828–834`) from Seamus P. Albion, *Universal characters twisted
by roots of unity*, `arXiv:2212.07343v3` (Algebr. Comb. 6 (2023), no. 6, 1653–1676), proved
under standard Lean axioms.

Proposition 3.5 (`\label{Prop_signs}`, `main.tex:840–852`) states the $\omega$/$\varphi_t$
commutation identity for $s_{\lambda/\mu}$ (formalized in `SkewAndLittlewood.lean`) and
$\mathrm{so}_\lambda$, while `main.tex:854–856` explicitly remarks that the second relation does
not hold with $\mathrm{so}_\lambda$ replaced by $\mathrm{sp}_\lambda$ or $\mathrm{o}_\lambda$.

## Main declarations

- `omega_frobeniusSplit_univOddOrthogonal`: Proposition 3.5 (`\label{Prop_signs}`,
  $\mathrm{so}_\lambda$ case, `main.tex:848–851`).
- `omega_frobeniusSplit_univOrthogonal_of_odd`,
  `omega_frobeniusSplit_univSymplectic_of_odd`: odd-$t$ commutation for $\mathrm{o}_\lambda$ and
  $\mathrm{sp}_\lambda$ (`main.tex:689`, `854–856`).
- `omega_frobeniusSplit_univOrthogonal_iff_of_even`,
  `omega_frobeniusSplit_univSymplectic_iff_of_even`:
  exact even-$t$ characterizations (`(2 : R) ≠ 0`) complementing `main.tex:854–856`.
- `remark_prop_signs_univOrthogonal_ne`, `remark_prop_signs_univSymplectic_ne`,
  `prop_signs_standing_nonvacuity`: $t = 2$ non-commutation witnesses confirming the author's
  remark (`main.tex:854–856`) and $\mathbb{Z}$-witnesses for Proposition 3.5 and the remark.
- `bcLaurentSpecialization_univRational_pair`,
  `bcLaurentSpecialization_frobeniusSplit_univOrthogonal`,
  `bcLaurentSpecialization_frobeniusSplit_univSymplectic`,
  `bcLaurentSpecialization_frobeniusSplit_univOddOrthogonal`: $\mathrm{BC}_n$ factor reductions.

## Source correspondence

`main.tex` (`arXiv:2212.07343v3`, lines `689`, `828–834`,
`840–856`, `1528–1556`).
-/

public section

namespace Papers.arxiv_2212_07343

open scoped BigOperators Finset
open TauCeti TauCeti.SymmetricFunction YoungDiagram

/-! ### 1. Sign, Quotient-Sum, and Non-Zero-Divisor Helpers -/

section Helpers

private lemma transpose_bot : (⊥ : YoungDiagram).transpose = ⊥ := by ext ⟨i, j⟩; simp

private lemma ite_classical_pos {P : Prop} {α : Type*} {a b : α} (h : P) :
    @ite _ P (Classical.propDecidable _) a b = a :=
  (@ite_eq_left_iff _ P (Classical.propDecidable _) a b).mpr fun hn ↦ absurd h hn

private lemma ite_classical_neg {P : Prop} {α : Type*} {a b : α} (h : ¬ P) :
    @ite _ P (Classical.propDecidable _) a b = b :=
  (@ite_eq_right_iff _ P (Classical.propDecidable _) a b).mpr fun hp ↦ absurd hp h

private lemma neg_one_pow_smul_eq_mul {R : Type*} [CommRing R] (k : ℕ)
    (x : SymmetricFunction R) : (-1 : R) ^ k • x = (-1 : SymmetricFunction R) ^ k * x := by
  rw [Algebra.smul_def, map_pow, map_neg, map_one]

private lemma neg_one_pow_add_mul_sub_one {R : Type*} [CommRing R] {t : ℕ} (ht : 1 ≤ t)
    (h2 : 2 ∣ t) (d : ℕ) : (-1 : R) ^ ((t - 1) * d + d) = 1 := by
  have hmul : (t - 1) * d + d = d * t := by zify [ht]; ring
  obtain ⟨k, rfl⟩ := h2; rw [hmul, mul_left_comm d 2 k, pow_mul, neg_one_sq, one_pow]

private lemma neg_one_pow_odd_sub_one {R : Type*} [CommRing R] {t : ℕ} (hodd : Odd t)
    (d : ℕ) : (-1 : R) ^ ((t - 1) * d) = 1 := by
  obtain ⟨k, rfl⟩ := hodd; rw [Nat.add_sub_cancel, mul_assoc, pow_mul, neg_one_sq, one_pow]

private lemma sum_Ico_sub_sub_one {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℕ) :
    ∑ r ∈ Finset.Ico a b, f (c - r - 1) = ∑ r ∈ Finset.Ico (c - b) (c - a), f r :=
  Finset.sum_bij (fun r _ ↦ c - r - 1)
    (fun r hr ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hr; omega))
    (fun r₁ hr₁ r₂ hr₂ h ↦ by rw [Finset.mem_Ico] at hr₁ hr₂; omega)
    (fun s hs ↦ ⟨c - s - 1, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hs; omega),
      by rw [Finset.mem_Ico] at hs; omega⟩) (fun _ _ ↦ rfl)

private lemma sum_range_even_oddOrth_split {t : ℕ} (h2 : 2 ∣ t) (f : ℕ → ℕ) :
    ∑ r ∈ Finset.Ico 0 (t / 2), (f r + f (t - r - 1)) = ∑ r ∈ Finset.range t, f r := by
  obtain ⟨k, rfl⟩ := h2
  rw [show 2 * k / 2 = k by omega, Finset.sum_add_distrib,
    sum_Ico_sub_sub_one (Nat.zero_le k) (by omega : k ≤ 2 * k),
    show 2 * k - k = k by omega, show 2 * k - 0 = 2 * k by omega,
    Finset.sum_Ico_consecutive f (Nat.zero_le k) (by omega : k ≤ 2 * k), Finset.range_eq_Ico]

private lemma sum_range_even_orth_split {t : ℕ} (ht : 2 ≤ t) (h2 : 2 ∣ t) (f : ℕ → ℕ) :
    f 0 + (∑ r ∈ Finset.Ico 1 ((t + 1) / 2), (f r + f (t - r))) + f (t / 2) =
      ∑ r ∈ Finset.range t, f r := by
  obtain ⟨k, rfl⟩ := h2; have hk : 1 ≤ k := by omega
  have hbij := sum_Ico_sub_sub_one hk (by omega : k ≤ 2 * k + 1) f
  simp only [show ∀ r, 2 * k + 1 - r - 1 = 2 * k - r from fun _ ↦ by omega,
    show 2 * k + 1 - k = k + 1 by omega, show 2 * k + 1 - 1 = 2 * k by omega] at hbij
  rw [show (2 * k + 1) / 2 = k by omega, show 2 * k / 2 = k by omega, Finset.sum_add_distrib,
    hbij, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive f (Nat.zero_le k) (by omega),
    Finset.sum_eq_sum_Ico_succ_bot hk f,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : k < 2 * k) f]
  ring

private lemma sum_range_even_symp_split {t : ℕ} (ht : 2 ≤ t) (h2 : 2 ∣ t) (f : ℕ → ℕ) :
    f (t - 1) + ((∑ r ∈ Finset.Ico 0 ((t - 1) / 2), (f r + f (t - r - 2))) +
        f ((t - 2) / 2)) = ∑ r ∈ Finset.range t, f r := by
  obtain ⟨k, rfl⟩ := h2
  have hbij := sum_Ico_sub_sub_one (Nat.zero_le (k - 1)) (by omega : k - 1 ≤ 2 * k - 1) f
  simp only [show ∀ r, 2 * k - 1 - r - 1 = 2 * k - r - 2 from fun _ ↦ by omega,
    show 2 * k - 1 - (k - 1) = k by omega, show 2 * k - 1 - 0 = 2 * k - 1 by omega] at hbij
  rw [show (2 * k - 1) / 2 = k - 1 by omega, show (2 * k - 2) / 2 = k - 1 by omega,
    Finset.sum_add_distrib, hbij, show 2 * k = (2 * k - 1) + 1 by omega, Finset.sum_range_succ,
    Finset.range_eq_Ico, Nat.add_sub_cancel,
    ← Finset.sum_Ico_consecutive f (Nat.zero_le (k - 1)) (by omega : k - 1 ≤ 2 * k - 1),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : k - 1 < 2 * k - 1) f, show (k - 1) + 1 = k by omega]
  ring

private noncomputable def domWeight (N : ℕ) (u : Fin N →₀ ℕ) : ℕ :=
  ∑ k ∈ Finset.range (N + 1), ∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val u i

private lemma domWeight_add (N : ℕ) (u₁ u₂ : Fin N →₀ ℕ) :
    domWeight N (u₁ + u₂) = domWeight N u₁ + domWeight N u₂ := by
  simp only [domWeight, Finsupp.mapDomain_add, Finsupp.add_apply, Finset.sum_add_distrib]

private lemma eq_of_prefix_le_domWeight_eq {N : ℕ} {u w : Fin N →₀ ℕ}
    (hle : ∀ k : ℕ, ∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val u i ≤
      ∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val w i)
    (heq : domWeight N u = domWeight N w) : u = w := by
  have hp := (Finset.sum_eq_sum_iff_of_le fun k (_ : k ∈ Finset.range (N + 1)) ↦ hle k).mp heq
  ext j
  have hs1 := hp ((j : ℕ) + 1) (Finset.mem_range.mpr (by omega))
  have hs0 := hp (j : ℕ) (Finset.mem_range.mpr (by omega))
  rw [Finset.sum_range_succ, Finset.sum_range_succ,
    Finsupp.mapDomain_apply_of_injective Fin.val_injective,
    Finsupp.mapDomain_apply_of_injective Fin.val_injective] at hs1; omega

private lemma mul_diagramSchurPoly_eq_zero_iff {R : Type*} [CommRing R] {N : ℕ}
    {ξ : YoungDiagram} (hξ : ξ.colLen 0 ≤ N) (Q : MvPolynomial (Fin N) R) :
    diagramSchurPoly N R ξ * Q = 0 ↔ Q = 0 := by
  classical
  refine ⟨fun hPQ ↦ ?_, by rintro rfl; simp⟩
  by_contra hQ0
  obtain ⟨v, hv_supp, hv_max⟩ :=
    Finset.exists_max_image Q.support (domWeight N) (MvPolynomial.support_nonempty.mpr hQ0)
  have hle : ∀ u : Fin N →₀ ℕ, (diagramSchurPoly N R ξ).coeff u ≠ 0 → ∀ k : ℕ,
      ∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val u i ≤
        ∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val (rowLenWeight N ξ) i := fun u hu k ↦ by
    have hnot : ¬ (ξ.rowLens.take k).sum < ∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val u i :=
      fun hlt ↦ hu (coeff_diagramSchurPoly_eq_zero_of_sum_lt hlt)
    rw [YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
      ← YoungDiagram.sum_range_rowLen_eq_card_filter_fst] at hnot
    have hmap : ∑ i ∈ Finset.range k, Finsupp.mapDomain Fin.val (rowLenWeight N ξ) i =
        ∑ i ∈ Finset.range k, ξ.rowLen i :=
      Finset.sum_congr rfl fun i _ ↦ congrFun (mapDomain_rowLenWeight hξ) i
    omega
  have h1 : (diagramSchurPoly N R ξ * Q).coeff (rowLenWeight N ξ + v) = Q.coeff v := by
    rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (rowLenWeight N ξ, v)]
    · rw [coeff_diagramSchurPoly_rowLenWeight hξ, one_mul]
    · rintro ⟨p, q⟩ hpq hne
      rw [Finset.mem_antidiagonal] at hpq
      by_contra hmul
      have hp_ne := left_ne_zero_of_mul hmul
      have hlp : domWeight N p ≤ domWeight N (rowLenWeight N ξ) :=
        Finset.sum_le_sum fun k _ ↦ hle p hp_ne k
      have hlq := hv_max q (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hmul))
      have hsum : domWeight N p + domWeight N q =
          domWeight N (rowLenWeight N ξ) + domWeight N v := by
        rw [← domWeight_add, hpq, domWeight_add]
      have hpw := eq_of_prefix_le_domWeight_eq (hle p hp_ne) (by omega)
      exact hne (Prod.ext hpw (add_left_cancel (hpw ▸ hpq)))
    · intro hn; rw [Finset.mem_antidiagonal] at hn; exact (hn rfl).elim
  have h0 : (diagramSchurPoly N R ξ * Q).coeff (rowLenWeight N ξ + v) = 0 := by
    rw [hPQ, ← MvPolynomial.lcoeff_apply, map_zero]
  exact (MvPolynomial.mem_support_iff.mp hv_supp) (h1.symm.trans h0)

private lemma mul_eq_zero_iff_right_of_top_nzd {R : Type*} [CommRing R] {F x : SymmetricFunction R}
    {d₁ N₁ : ℕ} {P₁ : (N : ℕ) → MvPolynomial (Fin N) R} (hgt : ∀ d, d₁ < d → F d = 0)
    (hproj : ∀ N, (stableSymmetricProj R d₁ N (F d₁) : MvPolynomial (Fin N) R) = P₁ N)
    (hhom : ∀ N, (P₁ N).IsHomogeneous d₁)
    (hnzd : ∀ N, N₁ ≤ N → ∀ Q : MvPolynomial (Fin N) R, P₁ N * Q = 0 → Q = 0) :
    F * x = 0 ↔ x = 0 := by
  classical
  refine ⟨fun hFx ↦ ?_, by rintro rfl; simp⟩
  by_contra hx
  have hsupp : x.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he ↦ hx <| DFinsupp.ext
    fun n ↦ by simpa using DFinsupp.notMem_support_iff.mp (by rw [he]; exact Finset.notMem_empty n)
  let d₂ : ℕ := x.support.max' hsupp
  have hx_d₂ : x d₂ ≠ 0 := DFinsupp.mem_support_iff.mp (Finset.max'_mem _ hsupp)
  have hx_gt : ∀ d, d₂ < d → x d = 0 := fun d hd ↦
    DFinsupp.notMem_support_iff.mp fun hmem ↦ (Finset.le_max' _ d hmem).not_gt hd
  let N : ℕ := max N₁ d₂
  let Q : MvPolynomial (Fin N) R := (stableSymmetricProj R d₂ N (x d₂) : MvPolynomial (Fin N) R)
  have hQ_hom : Q.IsHomogeneous d₂ :=
    (mem_symmetricHomogeneousSubmodule.mp (stableSymmetricProj R d₂ N (x d₂)).2).2
  have hvan {p q : ℕ} (h : p + q ≠ d₁ + d₂) :
      (DirectSum.of (fun i ↦ ↥(stableSymmetricSubmodule R i)) p (F p) *
        DirectSum.of (fun i ↦ ↥(stableSymmetricSubmodule R i)) q (x q) :
        SymmetricFunction R) (d₁ + d₂) = 0 := by
    rw [DirectSum.of_mul_of, DirectSum.of_eq_of_ne _ _ _ h.symm]
  have htop : (F * x) (d₁ + d₂) =
      (DirectSum.of (fun i ↦ ↥(stableSymmetricSubmodule R i)) d₁ (F d₁) *
        DirectSum.of (fun i ↦ ↥(stableSymmetricSubmodule R i)) d₂ (x d₂) :
        SymmetricFunction R) (d₁ + d₂) := by
    conv_lhs => rw [top_deg_eq_sum_of hgt, top_deg_eq_sum_of hx_gt]
    simp_rw [Finset.sum_mul, Finset.mul_sum, DirectSum.sum_apply]
    rw [Finset.sum_eq_single d₁ (fun p hp hp1 ↦ Finset.sum_eq_zero fun q hq ↦
        hvan (by have := Finset.mem_range.mp hp; have := Finset.mem_range.mp hq; omega))
        (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h)]
    exact Finset.sum_eq_single d₂ (fun q _ hq ↦ hvan (by omega))
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h)
  have hPQ : P₁ N * Q = 0 := by
    have h0 : (stableSymmetricProj R (d₁ + d₂) N ((F * x) (d₁ + d₂)) :
        MvPolynomial (Fin N) R) = 0 := by
      rw [hFx, DirectSum.zero_apply, map_zero, Submodule.coe_zero]
    rwa [htop, ← homogeneousComponent_specialization, map_mul, specialization_of, specialization_of,
      hproj N, MvPolynomial.homogeneousComponent_of_mem ((hhom N).mul hQ_hom),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h0
  exact hx_d₂ (stableSymmetricProj_injective_of_le (R := R) (le_max_right _ _)
    (Subtype.ext (by simpa [Q] using hnzd N (le_max_left _ _) Q hPQ)))

private lemma mul_eq_zero_iff_right_of_diag_prod_univRational {R : Type*} [CommRing R]
    {G : SymmetricFunction R} {qG : YoungDiagram} (hG_gt : ∀ d, qG.card < d → G d = 0)
    (hG_proj : ∀ N, (stableSymmetricProj R qG.card N (G qG.card) : MvPolynomial (Fin N) R) =
      diagramSchurPoly N R qG)
    (s : Finset ℕ) (a b : ℕ → YoungDiagram) (x : SymmetricFunction R) :
    (G * ∏ r ∈ s, univRational R (a r) (b r)) * x = 0 ↔ x = 0 := by
  classical
  have hG_nzd : ∀ y, G * y = 0 ↔ y = 0 := fun _ ↦
    mul_eq_zero_iff_right_of_top_nzd hG_gt hG_proj (fun _ ↦ isHomogeneous_diagramSchurPoly)
      fun _ hN Q hQ ↦ (mul_diagramSchurPoly_eq_zero_iff hN Q).mp hQ
  have hrat_nzd : ∀ r y, univRational R (a r) (b r) * y = 0 ↔ y = 0 := fun r _ ↦
    mul_eq_zero_iff_right_of_top_nzd (N₁ := max ((a r).colLen 0) ((b r).colLen 0))
      (fun _ hd ↦ univRational_apply_eq_zero_of_gt (a r) (b r) hd)
      (fun N ↦ by rw [univRational_apply_card_add_card, ← homogeneousComponent_specialization,
        map_mul, specialization_of, specialization_of, coe_stableSymmetricProj_stableSchur,
        coe_stableSymmetricProj_stableSchur, schurPoly_fin_shapePartition,
        schurPoly_fin_shapePartition, MvPolynomial.homogeneousComponent_of_mem
          (isHomogeneous_diagramSchurPoly.mul isHomogeneous_diagramSchurPoly),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h])
      (fun _ ↦ isHomogeneous_diagramSchurPoly.mul isHomogeneous_diagramSchurPoly)
      fun _ hN Q hQ ↦ by
        rwa [mul_assoc, mul_diagramSchurPoly_eq_zero_iff ((le_max_left _ _).trans hN),
          mul_diagramSchurPoly_eq_zero_iff ((le_max_right _ _).trans hN)] at hQ
  rw [mul_assoc, hG_nzd]
  induction s using Finset.induction_on with
  | empty => simp
  | insert r s hr ih => rw [Finset.prod_insert hr, mul_assoc, hrat_nzd r]; exact ih

end Helpers

/-! ### 2. Positive Cases of Proposition 3.5 and Odd-$t$ Remark -/

section PropSignsPositive

/-- **Proposition 3.5 (`\label{Prop_signs}`, odd-orthogonal case, `main.tex:848–851`)**:
for all $t \ge 1$, all Young diagrams $\lambda$, and any commutative ring `R`,
$\omega(\varphi_t(\mathrm{so}_\lambda)) =
(-1)^{(t - 1)\sum_{r=0}^{t-1}|\lambda^{(r)}|}\varphi_t(\omega(\mathrm{so}_\lambda))$. -/
theorem omega_frobeniusSplit_univOddOrthogonal {R : Type*} [CommRing R] {t : ℕ} (ht : 1 ≤ t)
    (lam : YoungDiagram) :
    omega R (frobeniusSplit R t (univOddOrthogonal R lam)) =
      (-1 : R) ^ ((t - 1) * ∑ r ∈ Finset.range t, (lam.macdonaldQuot t r).card) •
        frobeniusSplit R t (omega R (univOddOrthogonal R lam)) := by
  rcases Nat.even_or_odd t with hev | hodd
  · have h2d : 2 ∣ t := even_iff_two_dvd.mp hev
    have hcomp := AlgHom.congr_fun
      (frobeniusSplit_comp_omega_of_even (R := R) ht hev) (univOddOrthogonal R lam)
    change frobeniusSplit R t (omega R (univOddOrthogonal R lam)) =
      antipodeAlgEquiv R (frobeniusSplit R t (univOddOrthogonal R lam)) at hcomp
    rw [hcomp, frobeniusSplit_univOddOrthogonal (R := R) ht lam (Nat.le_mul_of_pos_right _ ht)]
    by_cases hself : (lam.macdonaldCore t).transpose = lam.macdonaldCore t
    · rw [ite_classical_pos hself, ite_eq_left_iff.mpr (fun h ↦ absurd h2d h), mul_one,
        map_mul, map_mul, map_intCast, map_intCast, map_prod, map_prod]
      set q := lam.macdonaldQuot t
      set d : ℕ := ∑ r ∈ Finset.range t, (q r).card
      have hprod_om : (∏ r ∈ Finset.Ico 0 (t / 2), omega R (univRational R (q r) (q (t - r - 1)))) =
          ∏ r ∈ Finset.Ico 0 (t / 2), univRational R (q r).transpose (q (t - r - 1)).transpose :=
        Finset.prod_congr rfl fun r _ ↦ omega_univRational _ _
      have hprod_anti : (∏ r ∈ Finset.Ico 0 (t / 2),
            antipodeAlgEquiv R (univRational R (q r) (q (t - r - 1)))) =
          (-1 : SymmetricFunction R) ^ d * ∏ r ∈ Finset.Ico 0 (t / 2),
            univRational R (q r).transpose (q (t - r - 1)).transpose := by
        rw [Finset.prod_congr rfl (fun r _ ↦ antipodeAlgEquiv_univRational R _ _),
          Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
          sum_range_even_oddOrth_split h2d fun r ↦ (q r).card]
      rw [hprod_om, hprod_anti, neg_one_pow_smul_eq_mul]
      have hcancel (U P : SymmetricFunction R) : U * P =
          (-1 : SymmetricFunction R) ^ ((t - 1) * d) *
            (U * ((-1 : SymmetricFunction R) ^ d * P)) := by
        calc U * P = (-1 : SymmetricFunction R) ^ ((t - 1) * d + d) * (U * P) := by
              rw [neg_one_pow_add_mul_sub_one ht h2d d, one_mul]
          _ = _ := by rw [pow_add]; ring
      exact hcancel _ _
    · rw [ite_classical_neg hself, map_zero, map_zero, smul_zero]
  · rw [omega_frobeniusSplit hodd, neg_one_pow_odd_sub_one hodd, one_smul]

/-- **Odd-$t$ commutation for $\mathrm{o}_\lambda$ (`main.tex:689`, `854–856`)**:
for odd $t \ge 1$ and all Young diagrams $\lambda$, $\omega$ commutes with $\varphi_t$ on
$\mathrm{o}_\lambda$. -/
theorem omega_frobeniusSplit_univOrthogonal_of_odd {R : Type*} [CommRing R] {t : ℕ}
    (hodd : Odd t) (lam : YoungDiagram) :
    omega R (frobeniusSplit R t (univOrthogonal R lam)) =
      (-1 : R) ^ ((t - 1) * ∑ r ∈ Finset.range t, (lam.macdonaldQuot t r).card) •
        frobeniusSplit R t (omega R (univOrthogonal R lam)) := by
  rw [omega_frobeniusSplit hodd, neg_one_pow_odd_sub_one hodd, one_smul]

/-- **Odd-$t$ commutation for $\mathrm{sp}_\lambda$ (`main.tex:689`, `854–856`)**:
for odd $t \ge 1$ and all Young diagrams $\lambda$, $\omega$ commutes with $\varphi_t$ on
$\mathrm{sp}_\lambda$. -/
theorem omega_frobeniusSplit_univSymplectic_of_odd {R : Type*} [CommRing R] {t : ℕ}
    (hodd : Odd t) (lam : YoungDiagram) :
    omega R (frobeniusSplit R t (univSymplectic R lam)) =
      (-1 : R) ^ ((t - 1) * ∑ r ∈ Finset.range t, (lam.macdonaldQuot t r).card) •
        frobeniusSplit R t (omega R (univSymplectic R lam)) := by
  rw [omega_frobeniusSplit hodd, neg_one_pow_odd_sub_one hodd, one_smul]

end PropSignsPositive

/-! ### 3. Exact Even-$t$ Characterizations for $\mathrm{o}_\lambda$ and $\mathrm{sp}_\lambda$ -/

section PropSignsEvenCharacterization

private lemma unit_cast_mul_eq_zero_iff {R : Type*} [CommRing R] (u : ℤˣ)
    (y : SymmetricFunction R) : (((u : ℤ) : SymmetricFunction R) * y = 0) ↔ y = 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma even_sign_assoc {R : Type*} [CommRing R] {t : ℕ} (ht : 1 ≤ t) (h2 : 2 ∣ t)
    {d c₁ c₂ c₃ : ℕ} (hsum : c₁ + c₂ + c₃ = d) (U A B C : SymmetricFunction R) :
    (-1 : R) ^ ((t - 1) * d) • (U * (((-1) ^ c₁ * A) * ((-1) ^ c₂ * B) * ((-1) ^ c₃ * C))) =
      U * ((A * B) * C) := by
  rw [neg_one_pow_smul_eq_mul]
  calc _ = (-1 : SymmetricFunction R) ^ ((t - 1) * d + (c₁ + c₂ + c₃)) *
        (U * ((A * B) * C)) := by simp only [pow_add]; ring
    _ = U * ((A * B) * C) := by rw [hsum, neg_one_pow_add_mul_sub_one ht h2 d, one_mul]

private lemma univOddOrthogonalMinus_transpose_eq_iff {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0)
    (q : YoungDiagram) :
    univOddOrthogonalMinus R q.transpose = univOddOrthogonal R q.transpose ↔ q = ⊥ :=
  ⟨fun heq ↦ by_contra fun hne ↦ univOddOrthogonalMinus_ne_univOddOrthogonal
      (fun htr ↦ hne (by rw [← q.transpose_transpose, htr, transpose_bot])) h2 heq,
   fun hq ↦ by rw [hq, transpose_bot, univOddOrthogonalMinus_bot, univOddOrthogonal_bot]⟩

/-- **Exact even-$t$ characterization complementing the remark after Proposition 3.5
(`main.tex:854–856`) for $\mathrm{o}_\lambda$**:
for even $t \ge 2$ over any commutative ring `R` with `(2 : R) ≠ 0`,
$\omega(\varphi_t(\mathrm{o}_\lambda)) =
(-1)^{(t - 1)\sum_{r=0}^{t-1}|\lambda^{(r)}|} \varphi_t(\omega(\mathrm{o}_\lambda))$
if and only if either `lam.macdonaldCore t` is not orthogonal or
`lam.macdonaldQuot t (t / 2) = ⊥`. -/
theorem omega_frobeniusSplit_univOrthogonal_iff_of_even {R : Type*} [CommRing R] {t : ℕ}
    (ht : 2 ≤ t) (hev : Even t) (h2 : (2 : R) ≠ 0) (lam : YoungDiagram) :
    omega R (frobeniusSplit R t (univOrthogonal R lam)) =
        (-1 : R) ^ ((t - 1) * ∑ r ∈ Finset.range t, (lam.macdonaldQuot t r).card) •
          frobeniusSplit R t (omega R (univOrthogonal R lam)) ↔
      ¬ (lam.macdonaldCore t).IsOrthogonalDiagram ∨ lam.macdonaldQuot t (t / 2) = ⊥ := by
  have ht1 : 1 ≤ t := by omega
  have h2d : 2 ∣ t := even_iff_two_dvd.mp hev
  have hcomp := AlgHom.congr_fun
    (frobeniusSplit_comp_omega_of_even (R := R) ht1 hev) (univOrthogonal R lam)
  change frobeniusSplit R t (omega R (univOrthogonal R lam)) =
    antipodeAlgEquiv R (frobeniusSplit R t (univOrthogonal R lam)) at hcomp
  rw [hcomp, frobeniusSplit_univOrthogonal (R := R) ht1 lam (Nat.le_mul_of_pos_right _ ht1)]
  by_cases horth : (lam.macdonaldCore t).IsOrthogonalDiagram
  · rw [ite_classical_pos horth, ite_eq_left_iff.mpr (fun h ↦ absurd h2d h)]
    set q := lam.macdonaldQuot t; set s := Finset.Ico 1 ((t + 1) / 2); set q_mid := q (t / 2)
    let u : ℤˣ := (-1 : ℤˣ) ^ epsOrthogonal t lam (lam.colLen 0) *
      Equiv.Perm.sign (lam.runnerSortPerm t (lam.colLen 0 * t))
    have hLHS : omega R (((u : ℤ) : SymmetricFunction R) * (univOrthogonal R (q 0) *
        (∏ r ∈ s, univRational R (q r) (q (t - r))) * univOddOrthogonalMinus R q_mid)) =
        ((u : ℤ) : SymmetricFunction R) * ((univSymplectic R (q 0).transpose *
          ∏ r ∈ s, univRational R (q r).transpose (q (t - r)).transpose) *
          univOddOrthogonalMinus R q_mid.transpose) := by
      rw [map_mul, map_mul, map_mul, map_intCast, map_prod, omega_univOrthogonal,
        omega_univOddOrthogonalMinus, Finset.prod_congr rfl fun r _ ↦ omega_univRational _ _,
        mul_assoc]
    have hRHS : (-1 : R) ^ ((t - 1) * ∑ r ∈ Finset.range t, (q r).card) •
        antipodeAlgEquiv R (((u : ℤ) : SymmetricFunction R) * (univOrthogonal R (q 0) *
          (∏ r ∈ s, univRational R (q r) (q (t - r))) * univOddOrthogonalMinus R q_mid)) =
        ((u : ℤ) : SymmetricFunction R) * ((univSymplectic R (q 0).transpose *
          ∏ r ∈ s, univRational R (q r).transpose (q (t - r)).transpose) *
          univOddOrthogonal R q_mid.transpose) := by
      rw [map_mul, map_mul, map_mul, map_intCast, map_prod, antipodeAlgEquiv_univOrthogonal,
        antipodeAlgEquiv_univOddOrthogonalMinus,
        Finset.prod_congr rfl (fun r _ ↦ antipodeAlgEquiv_univRational R _ _),
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      exact even_sign_assoc ht1 h2d (sum_range_even_orth_split ht h2d fun r ↦ (q r).card) _ _ _ _
    rw [hLHS, hRHS, ← sub_eq_zero, ← mul_sub, unit_cast_mul_eq_zero_iff u, ← mul_sub,
      mul_eq_zero_iff_right_of_diag_prod_univRational
        (fun _ hd ↦ univSymplectic_apply_eq_zero_of_gt _ hd)
        (fun N ↦ by rw [univSymplectic_apply_card, coe_stableSymmetricProj_stableSchur,
          schurPoly_fin_shapePartition]) s (fun r ↦ (q r).transpose)
        (fun r ↦ (q (t - r)).transpose) _, sub_eq_zero, or_iff_right (not_not.mpr horth)]
    exact univOddOrthogonalMinus_transpose_eq_iff h2 q_mid
  · rw [ite_classical_neg horth, map_zero, map_zero, smul_zero]; simp [horth]

/-- **Exact even-$t$ characterization complementing the remark after Proposition 3.5
(`main.tex:854–856`) for $\mathrm{sp}_\lambda$**:
for even $t \ge 2$ over any commutative ring `R` with `(2 : R) ≠ 0`,
$\omega(\varphi_t(\mathrm{sp}_\lambda)) =
(-1)^{(t - 1)\sum_{r=0}^{t-1}|\lambda^{(r)}|} \varphi_t(\omega(\mathrm{sp}_\lambda))$
if and only if either `lam.macdonaldCore t` is not symplectic or
`lam.macdonaldQuot t ((t - 2) / 2) = ⊥`. -/
theorem omega_frobeniusSplit_univSymplectic_iff_of_even {R : Type*} [CommRing R] {t : ℕ}
    (ht : 2 ≤ t) (hev : Even t) (h2 : (2 : R) ≠ 0) (lam : YoungDiagram) :
    omega R (frobeniusSplit R t (univSymplectic R lam)) =
        (-1 : R) ^ ((t - 1) * ∑ r ∈ Finset.range t, (lam.macdonaldQuot t r).card) •
          frobeniusSplit R t (omega R (univSymplectic R lam)) ↔
      ¬ (lam.macdonaldCore t).IsSymplecticDiagram ∨ lam.macdonaldQuot t ((t - 2) / 2) = ⊥ := by
  have ht1 : 1 ≤ t := by omega
  have h2d : 2 ∣ t := even_iff_two_dvd.mp hev
  have hcomp := AlgHom.congr_fun
    (frobeniusSplit_comp_omega_of_even (R := R) ht1 hev) (univSymplectic R lam)
  change frobeniusSplit R t (omega R (univSymplectic R lam)) =
    antipodeAlgEquiv R (frobeniusSplit R t (univSymplectic R lam)) at hcomp
  rw [hcomp, frobeniusSplit_univSymplectic (R := R) ht1 lam (Nat.le_mul_of_pos_right _ ht1)]
  by_cases hsymp : (lam.macdonaldCore t).IsSymplecticDiagram
  · rw [ite_classical_pos hsymp, ite_eq_left_iff.mpr (fun h ↦ absurd h2d h)]
    set q := lam.macdonaldQuot t; set s := Finset.Ico 0 ((t - 1) / 2)
    set q_mid := q ((t - 2) / 2)
    let u : ℤˣ := (-1 : ℤˣ) ^ epsSymplectic t lam (lam.colLen 0) *
      Equiv.Perm.sign (lam.runnerSortPerm t (lam.colLen 0 * t))
    have hLHS : omega R (((u : ℤ) : SymmetricFunction R) * (univSymplectic R (q (t - 1)) *
        (∏ r ∈ s, univRational R (q r) (q (t - r - 2))) * univOddOrthogonal R q_mid)) =
        ((u : ℤ) : SymmetricFunction R) * ((univOrthogonal R (q (t - 1)).transpose *
          ∏ r ∈ s, univRational R (q r).transpose (q (t - r - 2)).transpose) *
          univOddOrthogonal R q_mid.transpose) := by
      rw [map_mul, map_mul, map_mul, map_intCast, map_prod, omega_univSymplectic,
        omega_univOddOrthogonal, Finset.prod_congr rfl fun r _ ↦ omega_univRational _ _, mul_assoc]
    have hRHS : (-1 : R) ^ ((t - 1) * ∑ r ∈ Finset.range t, (q r).card) •
        antipodeAlgEquiv R (((u : ℤ) : SymmetricFunction R) * (univSymplectic R (q (t - 1)) *
          (∏ r ∈ s, univRational R (q r) (q (t - r - 2))) * univOddOrthogonal R q_mid)) =
        ((u : ℤ) : SymmetricFunction R) * ((univOrthogonal R (q (t - 1)).transpose *
          ∏ r ∈ s, univRational R (q r).transpose (q (t - r - 2)).transpose) *
          univOddOrthogonalMinus R q_mid.transpose) := by
      rw [map_mul, map_mul, map_mul, map_intCast, map_prod, antipodeAlgEquiv_univSymplectic,
        antipodeAlgEquiv_univOddOrthogonal,
        Finset.prod_congr rfl (fun r _ ↦ antipodeAlgEquiv_univRational R _ _),
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hsum_d := sum_range_even_symp_split ht h2d fun r ↦ (q r).card
      rw [← add_assoc] at hsum_d
      exact even_sign_assoc ht1 h2d hsum_d _ _ _ _
    rw [hLHS, hRHS, ← sub_eq_zero, ← mul_sub, unit_cast_mul_eq_zero_iff u, ← mul_sub,
      mul_eq_zero_iff_right_of_diag_prod_univRational
        (fun _ hd ↦ univOrthogonal_apply_eq_zero_of_gt _ hd)
        (fun N ↦ by rw [univOrthogonal_apply_card, coe_stableSymmetricProj_stableSchur,
          schurPoly_fin_shapePartition]) s (fun r ↦ (q r).transpose)
        (fun r ↦ (q (t - r - 2)).transpose) _, sub_eq_zero, eq_comm,
      or_iff_right (not_not.mpr hsymp)]
    exact univOddOrthogonalMinus_transpose_eq_iff h2 q_mid
  · rw [ite_classical_neg hsymp, map_zero, map_zero, smul_zero]; simp [hsymp]

end PropSignsEvenCharacterization

/-! ### 4. Witnesses for the Remark After Proposition 3.5 and Non-Vacuity -/

section RemarkAfterPropSigns

private lemma esymmZ_one_eq_hsymmZ_one (R : Type*) [CommRing R] :
    esymmZ R 1 = hsymmZ R 1 := by
  have hsum := sum_range_of_stableHsymm_mul_neg_one_pow_mul_of_stableEsymm (R := R) 1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
  simp only [Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, stableHsymm_zero,
    of_stableSymmetricOne, one_mul, ← hsymmZ_natCast, ← esymmZ_natCast,
    Nat.cast_zero, Nat.cast_one, esymmZ_zero, mul_one] at hsum
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))] at hsum
  linear_combination -hsum

private lemma sub_one_ne_add_one_of_two_ne_zero {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0)
    (f : SymmetricFunction R) : f - 1 ≠ f + 1 := fun heq ↦ by
  have hc := congrArg
    (fun g : SymmetricFunction R ↦ MvPolynomial.constantCoeff (specialization R 0 g)) heq
  simp only [map_sub, map_add, map_one] at hc
  exact h2 (by rw [← one_add_one_eq_two]; linear_combination -hc)

private lemma horizontal_two_props :
    let lam := YoungDiagram.horizontal 2
    lam ≠ ⊥ ∧ lam.colLen 0 ≤ 1 ∧ (lam.macdonaldCore 2).IsOrthogonalDiagram ∧
      ∑ r ∈ Finset.range 2, (lam.macdonaldQuot 2 r).card = 1 := by
  intro lam
  have hne : lam ≠ ⊥ := fun h ↦ by
    simpa [lam, rowLen_horizontal_zero] using congrArg (fun d : YoungDiagram ↦ d.rowLen 0) h
  have hcol1 : lam.colLen 0 ≤ 1 := by
    by_contra hlt; have := mem_horizontal.mp (mem_iff_lt_colLen.mpr (by omega : 1 < lam.colLen 0))
    omega
  have hrow1 : lam.rowLen 1 = 0 := by
    by_contra h0; have := mem_horizontal.mp (mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h0)); omega
  have hrc (r : ℕ) (hr : r < 2) : lam.runnerCount 2 (1 * 2) r = 1 := by
    rw [one_mul, runnerCount_def, Finset.card_filter, Finset.sum_range_succ,
      Finset.sum_range_one, betaNumber_def, betaNumber_def, rowLen_horizontal_zero, hrow1]
    rcases show r = 0 ∨ r = 1 by omega with rfl | rfl <;> decide
  have hcol2 : lam.colLen 0 ≤ 1 * 2 := hcol1.trans (by decide)
  have hcore : lam.macdonaldCore 2 = ⊥ := by
    rw [← macdonaldCore_bot 2]
    exact tCore_eq_of_runnerCount_eq (by omega) hcol2 (by simp) fun r hr ↦ by
      rw [hrc r hr, runnerCount_bot_mul (by omega : 1 ≤ 2) 1 hr]
  have horth := (isOrthogonalDiagram_tCore_iff_runnerCount (by omega : 1 ≤ 2) lam hcol2).mpr
    ⟨hrc 0 (by decide), fun r _ _ ↦ by rw [show r = 1 by omega, hrc 1 (by decide)]⟩
  have hsum : ∑ r ∈ Finset.range 2, (lam.macdonaldQuot 2 r).card = 1 := by
    have hc := card_eq_card_macdonaldCore_add_mul_sum_macdonaldQuot (by omega : 1 ≤ 2) lam
    rw [card_horizontal, hcore, show (⊥ : YoungDiagram).card = 0 from rfl, zero_add] at hc; omega
  exact ⟨hne, hcol1, horth, hsum⟩

private lemma univOrthogonal_horizontal_two (R : Type*) [CommRing R] :
    univOrthogonal R (YoungDiagram.horizontal 2) = hsymmZ R 2 - 1 := by
  rw [← univOrthogonal_eq_det (R := R) (YoungDiagram.horizontal 2) horizontal_two_props.2.1,
    Matrix.det_fin_one, univOrthogonalMatrix_apply, Fin.val_zero, rowLen_horizontal_zero]; simp

private lemma frobeniusSplit_two_univOrthogonal_horizontal_two (R : Type*) [CommRing R] :
    frobeniusSplit R 2 (univOrthogonal R (YoungDiagram.horizontal 2)) = hsymmZ R 1 - 1 := by
  rw [univOrthogonal_horizontal_two, map_sub, map_one,
    frobeniusSplit_hsymmZ (by omega : 1 ≤ 2) 2, ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h),
    show (2 : ℤ) / ((2 : ℕ) : ℤ) = 1 by decide]

private lemma frobeniusSplit_two_omega_univOrthogonal_horizontal_two (R : Type*) [CommRing R] :
    frobeniusSplit R 2 (omega R (univOrthogonal R (YoungDiagram.horizontal 2))) =
      -hsymmZ R 1 - 1 := by
  rw [univOrthogonal_horizontal_two, map_sub, map_one, omega_hsymmZ, map_sub, map_one,
    frobeniusSplit_esymmZ (by omega : 1 ≤ 2) 2, ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h),
    show ((2 : ℤ).toNat * (2 - 1) / 2 : ℕ) = 1 by decide,
    show (2 : ℤ) / ((2 : ℕ) : ℤ) = 1 by decide, pow_one, neg_one_smul, esymmZ_one_eq_hsymmZ_one]

/-- **Witness for the remark after Proposition 3.5 ($\mathrm{o}_\lambda$, `main.tex:854–856`)**:
at $t = 2$ and $\lambda = (2)$, all standing hypotheses hold when `(2 : R) ≠ 0`, confirming that
$\omega(\varphi_2(\mathrm{o}_{(2)})) = h_1 - 1 \neq h_1 + 1 =
(-1)^{(2-1)\cdot 1}\varphi_2(\omega(\mathrm{o}_{(2)}))$. -/
theorem remark_prop_signs_univOrthogonal_ne {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    let t : ℕ := 2
    let lam := YoungDiagram.horizontal 2
    1 ≤ t ∧ lam ≠ ⊥ ∧ (lam.macdonaldCore t).IsOrthogonalDiagram ∧ lam.macdonaldQuot t (t / 2) ≠ ⊥ ∧
      omega R (frobeniusSplit R t (univOrthogonal R lam)) = hsymmZ R 1 - 1 ∧
      (-1 : R) ^ ((t - 1) * ∑ r ∈ Finset.range t, (lam.macdonaldQuot t r).card) •
        frobeniusSplit R t (omega R (univOrthogonal R lam)) = hsymmZ R 1 + 1 ∧
      omega R (frobeniusSplit R t (univOrthogonal R lam)) ≠
        (-1 : R) ^ ((t - 1) * ∑ r ∈ Finset.range t, (lam.macdonaldQuot t r).card) •
          frobeniusSplit R t (omega R (univOrthogonal R lam)) := by
  intro t lam
  obtain ⟨hne, _, horth, hsum⟩ := horizontal_two_props
  have hL : omega R (frobeniusSplit R t (univOrthogonal R lam)) = hsymmZ R 1 - 1 := by
    dsimp only [t, lam]; rw [frobeniusSplit_two_univOrthogonal_horizontal_two, map_sub, map_one,
      omega_hsymmZ, esymmZ_one_eq_hsymmZ_one]
  have hR : (-1 : R) ^ ((t - 1) * ∑ r ∈ Finset.range t, (lam.macdonaldQuot t r).card) •
      frobeniusSplit R t (omega R (univOrthogonal R lam)) = hsymmZ R 1 + 1 := by
    dsimp only [t, lam]; rw [hsum, show (2 - 1) * 1 = 1 by decide, pow_one, neg_one_smul,
      frobeniusSplit_two_omega_univOrthogonal_horizontal_two]; ring
  have hneq : omega R (frobeniusSplit R t (univOrthogonal R lam)) ≠
      (-1 : R) ^ ((t - 1) * ∑ r ∈ Finset.range t, (lam.macdonaldQuot t r).card) •
        frobeniusSplit R t (omega R (univOrthogonal R lam)) := by
    rw [hL, hR]; exact sub_one_ne_add_one_of_two_ne_zero h2 _
  exact ⟨by decide, hne, horth, fun hbot ↦ hneq ((omega_frobeniusSplit_univOrthogonal_iff_of_even
    (by omega : 2 ≤ t) (by decide : Even t) h2 lam).mpr (Or.inr hbot)), hL, hR, hneq⟩

/-- **Witness for the remark after Proposition 3.5 ($\mathrm{sp}_\lambda$, `main.tex:854–856`)**:
at $t = 2$ and $\lambda = (1, 1) = (2)'$, all standing hypotheses hold when `(2 : R) ≠ 0`,
confirming that $\omega(\varphi_2(\mathrm{sp}_{(1,1)})) = -h_1 - 1 \neq -h_1 + 1 =
(-1)^{(2-1)\cdot 1}\varphi_2(\omega(\mathrm{sp}_{(1,1)}))$. -/
theorem remark_prop_signs_univSymplectic_ne {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    let t : ℕ := 2
    let lam := (YoungDiagram.horizontal 2).transpose
    1 ≤ t ∧ lam ≠ ⊥ ∧ (lam.macdonaldCore t).IsSymplecticDiagram ∧
      lam.macdonaldQuot t ((t - 2) / 2) ≠ ⊥ ∧
      omega R (frobeniusSplit R t (univSymplectic R lam)) = -hsymmZ R 1 - 1 ∧
      (-1 : R) ^ ((t - 1) * ∑ r ∈ Finset.range t, (lam.macdonaldQuot t r).card) •
        frobeniusSplit R t (omega R (univSymplectic R lam)) = -hsymmZ R 1 + 1 ∧
      omega R (frobeniusSplit R t (univSymplectic R lam)) ≠
        (-1 : R) ^ ((t - 1) * ∑ r ∈ Finset.range t, (lam.macdonaldQuot t r).card) •
          frobeniusSplit R t (omega R (univSymplectic R lam)) := by
  intro t lam
  obtain ⟨hne2, _, horth2, _⟩ := horizontal_two_props
  have hne : lam ≠ ⊥ := fun h ↦ hne2 (by
    have ht := congrArg YoungDiagram.transpose h; simpa [lam, transpose_bot] using ht)
  have hsymp : (lam.macdonaldCore t).IsSymplecticDiagram := by
    dsimp only [t, lam]; rwa [macdonaldCore_transpose, isSymplecticDiagram_transpose_iff]
  have hsum : ∑ r ∈ Finset.range t, (lam.macdonaldQuot t r).card = 1 := by
    have hcongr : ∑ r ∈ Finset.range 2, (lam.macdonaldQuot 2 r).card =
        ∑ r ∈ Finset.range 2, ((YoungDiagram.horizontal 2).macdonaldQuot 2 (2 - 1 - r)).card :=
      Finset.sum_congr rfl fun r hr ↦ by dsimp only [lam]; rw [macdonaldQuot_transpose
        (by omega : 1 ≤ 2) _ (Finset.mem_range.mp hr), card_transpose]
    dsimp only [t]; rwa [hcongr, Finset.sum_range_reflect
      (fun r ↦ ((YoungDiagram.horizontal 2).macdonaldQuot 2 r).card) 2]
  have huniv : univSymplectic R lam = omega R (univOrthogonal R (YoungDiagram.horizontal 2)) := by
    dsimp only [lam]; rw [omega_univOrthogonal]
  have hL : omega R (frobeniusSplit R t (univSymplectic R lam)) = -hsymmZ R 1 - 1 := by
    dsimp only [t]; rw [huniv, frobeniusSplit_two_omega_univOrthogonal_horizontal_two, map_sub,
      map_neg, map_one, omega_hsymmZ, esymmZ_one_eq_hsymmZ_one]
  have hR : (-1 : R) ^ ((t - 1) * ∑ r ∈ Finset.range t, (lam.macdonaldQuot t r).card) •
      frobeniusSplit R t (omega R (univSymplectic R lam)) = -hsymmZ R 1 + 1 := by
    dsimp only [t]; rw [hsum, show (2 - 1) * 1 = 1 by decide, pow_one, neg_one_smul, huniv,
      omega_omega, frobeniusSplit_two_univOrthogonal_horizontal_two]; ring
  have hneq : omega R (frobeniusSplit R t (univSymplectic R lam)) ≠
      (-1 : R) ^ ((t - 1) * ∑ r ∈ Finset.range t, (lam.macdonaldQuot t r).card) •
        frobeniusSplit R t (omega R (univSymplectic R lam)) := by
    rw [hL, hR]; exact sub_one_ne_add_one_of_two_ne_zero h2 _
  exact ⟨by decide, hne, hsymp, fun hbot ↦ hneq ((omega_frobeniusSplit_univSymplectic_iff_of_even
    (by omega : 2 ≤ t) (by decide : Even t) h2 lam).mpr (Or.inr hbot)), hL, hR, hneq⟩

/-- **Standing-hypothesis non-vacuity for Proposition 3.5 (`main.tex:840–852`) and the remark
after Proposition 3.5 (`main.tex:854–856`)**: over `ℤ`, exhibits a non-degenerate positive witness
`(t = 3, lam = (4, 3))` for $\mathrm{so}_\lambda$ and the non-commutation witness
`(t = 2, lam = (2))` for $\mathrm{o}_\lambda$. -/
theorem prop_signs_standing_nonvacuity :
    (let t : ℕ := 3
     let lam : YoungDiagram :=
       YoungDiagram.ofRowLensFin ![4, 3] (Fin.antitone_iff_succ_le.mpr (by decide))
     1 ≤ t ∧ lam ≠ ⊥ ∧ univOddOrthogonal ℤ lam ≠ 0 ∧
       frobeniusSplit ℤ t (univOddOrthogonal ℤ lam) ≠ 0 ∧
       omega ℤ (frobeniusSplit ℤ t (univOddOrthogonal ℤ lam)) =
         (-1 : ℤ) ^ ((t - 1) * ∑ r ∈ Finset.range t, (lam.macdonaldQuot t r).card) •
           frobeniusSplit ℤ t (omega ℤ (univOddOrthogonal ℤ lam))) ∧
    (let t : ℕ := 2
     let lam := YoungDiagram.horizontal 2
     1 ≤ t ∧ lam ≠ ⊥ ∧ (2 : ℤ) ≠ 0 ∧
       (lam.macdonaldCore t).IsOrthogonalDiagram ∧ lam.macdonaldQuot t (t / 2) ≠ ⊥ ∧
       omega ℤ (frobeniusSplit ℤ t (univOrthogonal ℤ lam)) ≠
         (-1 : ℤ) ^ ((t - 1) * ∑ r ∈ Finset.range t, (lam.macdonaldQuot t r).card) •
           frobeniusSplit ℤ t (omega ℤ (univOrthogonal ℤ lam))) := by
  refine ⟨?_, ?_⟩
  · intro t lam
    have hne : lam ≠ ⊥ := fun h ↦ by
      simpa [lam, rowLen_ofRowLensFin_nat] using congrArg (fun d : YoungDiagram ↦ d.rowLen 0) h
    exact ⟨by decide, hne, univOddOrthogonal_ne_zero lam,
      (frobeniusSplit_univOddOrthogonal_witness (R := ℤ)).2.2.2.2.2.2.2.2.2.2,
      omega_frobeniusSplit_univOddOrthogonal (by decide : 1 ≤ t) lam⟩
  · intro t lam
    obtain ⟨ht, hne, horth, hqmid, _, _, hfail⟩ :=
      remark_prop_signs_univOrthogonal_ne (R := ℤ) (by decide)
    exact ⟨ht, hne, by decide, horth, hqmid, hfail⟩

end RemarkAfterPropSigns

/-! ### 5. Ayyer–Kumari $\mathrm{BC}_n$ Reciprocal Laurent Specialization Remark -/

section BCLaurentRemark

/-- **Paired-runner $\mathrm{BC}_n$ specialization (`main.tex:828–834`)**: whenever
`q₁.colLen 0 ≤ m₁`, `q₂.colLen 0 ≤ m₂`, and `m₁ + m₂ = 2 * n`, evaluating `univRational R q₁ q₂`
at $(x_0^\pm, \dots, x_{n-1}^\pm)$ yields the $\mathrm{BC}_n$ collapsed `schurLaurent (n + n)`. -/
theorem bcLaurentSpecialization_univRational_pair {R : Type*} [CommRing R]
    {n m₁ m₂ : ℕ} {q₁ q₂ : YoungDiagram} (hq₁ : q₁.colLen 0 ≤ m₁) (hq₂ : q₂.colLen 0 ≤ m₂)
    (hm : m₁ + m₂ = 2 * n) :
    bcLaurentSpecialization R n (univRational R q₁ q₂) =
      bcCollapseLaurent R n (schurLaurent (n + n) R (rationalStaircase (n + n) q₁ q₂)) :=
  bcLaurentSpecialization_univRational n q₁ q₂ (by omega)

private lemma bcLaurentSpecialization_macdonaldQuot_pair {R : Type*} [CommRing R]
    {t n r₁ r₂ : ℕ} (ht : 1 ≤ t) {lam : YoungDiagram} (hn : lam.colLen 0 ≤ n * t)
    (hr₁ : r₁ < t) (hr₂ : r₂ < t)
    (hsum : lam.runnerCount t (n * t) r₁ + lam.runnerCount t (n * t) r₂ = 2 * n) :
    bcLaurentSpecialization R n
        (univRational R (lam.macdonaldQuot t r₁) (lam.macdonaldQuot t r₂)) =
      bcCollapseLaurent R n (schurLaurent (n + n) R
        (rationalStaircase (n + n) (lam.macdonaldQuot t r₁) (lam.macdonaldQuot t r₂))) :=
  bcLaurentSpecialization_univRational_pair (colLen_macdonaldQuot_le_runnerCount ht hn hr₁)
    (colLen_macdonaldQuot_le_runnerCount ht hn hr₂) hsum

/-- **$\mathrm{BC}_n$ specialization of Theorem 3.2 (`main.tex:828–834`)**: reduces each paired
rational factor in `bcLaurentSpecialization R n (frobeniusSplit R t (univOrthogonal R lam))`. -/
theorem bcLaurentSpecialization_frobeniusSplit_univOrthogonal {R : Type*} [CommRing R]
    {t n : ℕ} (ht : 1 ≤ t) (lam : YoungDiagram) (hn : lam.colLen 0 ≤ n * t)
    (horth : (lam.macdonaldCore t).IsOrthogonalDiagram) :
    bcLaurentSpecialization R n (frobeniusSplit R t (univOrthogonal R lam)) =
      ((((-1 : ℤˣ) ^ epsOrthogonal t lam n *
          Equiv.Perm.sign (lam.runnerSortPerm t (n * t)) : ℤˣ) : ℤ) :
          AddMonoidAlgebra R (Fin n →₀ ℤ)) *
        (bcLaurentSpecialization R n (univOrthogonal R (lam.macdonaldQuot t 0)) *
          (∏ r ∈ Finset.Ico 1 ((t + 1) / 2),
            bcCollapseLaurent R n (schurLaurent (n + n) R
              (rationalStaircase (n + n) (lam.macdonaldQuot t r)
                (lam.macdonaldQuot t (t - r))))) *
          if 2 ∣ t then
            bcLaurentSpecialization R n (univOddOrthogonalMinus R (lam.macdonaldQuot t (t / 2)))
          else 1) := by
  have hpair := ((isOrthogonalDiagram_tCore_iff_runnerCount ht lam hn).mp horth).2
  rw [frobeniusSplit_univOrthogonal (R := R) ht lam hn, ite_classical_pos horth, map_mul,
    map_mul, map_mul, map_intCast, map_prod, apply_ite (bcLaurentSpecialization R n), map_one]
  congr 2; refine congrArg (_ * ·) (Finset.prod_congr rfl fun r hr ↦ ?_)
  rw [Finset.mem_Ico] at hr
  exact bcLaurentSpecialization_macdonaldQuot_pair ht hn (by omega) (by omega)
    (hpair r hr.1 (by omega))

/-- **$\mathrm{BC}_n$ specialization of Theorem 3.3 (`main.tex:828–834`)**: reduces each paired
rational factor in `bcLaurentSpecialization R n (frobeniusSplit R t (univSymplectic R lam))`. -/
theorem bcLaurentSpecialization_frobeniusSplit_univSymplectic {R : Type*} [CommRing R]
    {t n : ℕ} (ht : 1 ≤ t) (lam : YoungDiagram) (hn : lam.colLen 0 ≤ n * t)
    (hsymp : (lam.macdonaldCore t).IsSymplecticDiagram) :
    bcLaurentSpecialization R n (frobeniusSplit R t (univSymplectic R lam)) =
      ((((-1 : ℤˣ) ^ epsSymplectic t lam n *
          Equiv.Perm.sign (lam.runnerSortPerm t (n * t)) : ℤˣ) : ℤ) :
          AddMonoidAlgebra R (Fin n →₀ ℤ)) *
        (bcLaurentSpecialization R n (univSymplectic R (lam.macdonaldQuot t (t - 1))) *
          (∏ r ∈ Finset.Ico 0 ((t - 1) / 2),
            bcCollapseLaurent R n (schurLaurent (n + n) R
              (rationalStaircase (n + n) (lam.macdonaldQuot t r)
                (lam.macdonaldQuot t (t - r - 2))))) *
          if 2 ∣ t then
            bcLaurentSpecialization R n
              (univOddOrthogonal R (lam.macdonaldQuot t ((t - 2) / 2)))
          else 1) := by
  rw [frobeniusSplit_univSymplectic (R := R) ht lam hn, ite_classical_pos hsymp, map_mul,
    map_mul, map_mul, map_intCast, map_prod, apply_ite (bcLaurentSpecialization R n), map_one]
  congr 2; refine congrArg (_ * ·) (Finset.prod_congr rfl fun r hr ↦ ?_)
  rw [Finset.mem_Ico] at hr; rw [show t - r - 2 = t - 2 - r by omega]
  exact bcLaurentSpecialization_macdonaldQuot_pair ht hn (by omega) (by omega)
    (((isSymplecticDiagram_tCore_iff_runnerCount (by omega) lam hn).mp hsymp).2 r (by omega))

/-- **$\mathrm{BC}_n$ specialization of Theorem 3.4 (`main.tex:828–834`)**: reduces each paired
rational factor in `bcLaurentSpecialization R n (frobeniusSplit R t (univOddOrthogonal R lam))`. -/
theorem bcLaurentSpecialization_frobeniusSplit_univOddOrthogonal {R : Type*} [CommRing R]
    {t n : ℕ} (ht : 1 ≤ t) (lam : YoungDiagram) (hn : lam.colLen 0 ≤ n * t)
    (hself : (lam.macdonaldCore t).transpose = lam.macdonaldCore t) :
    bcLaurentSpecialization R n (frobeniusSplit R t (univOddOrthogonal R lam)) =
      ((((-1 : ℤˣ) ^ epsOddOrthogonal t lam n *
          Equiv.Perm.sign (lam.runnerSortPerm t (n * t)) : ℤˣ) : ℤ) :
          AddMonoidAlgebra R (Fin n →₀ ℤ)) *
        ((∏ r ∈ Finset.Ico 0 (t / 2),
            bcCollapseLaurent R n (schurLaurent (n + n) R
              (rationalStaircase (n + n) (lam.macdonaldQuot t r)
                (lam.macdonaldQuot t (t - r - 1))))) *
          if 2 ∣ t then 1
          else bcLaurentSpecialization R n
            (univOddOrthogonal R (lam.macdonaldQuot t ((t - 1) / 2)))) := by
  have hpair := (transpose_tCore_eq_self_iff_runnerCount ht lam hn).mp hself
  rw [frobeniusSplit_univOddOrthogonal (R := R) ht lam hn, ite_classical_pos hself, map_mul,
    map_mul, map_intCast, map_prod, apply_ite (bcLaurentSpecialization R n), map_one]
  congr 2; refine Finset.prod_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_Ico] at hr; rw [show t - r - 1 = t - 1 - r by omega]
  exact bcLaurentSpecialization_macdonaldQuot_pair ht hn (by omega) (by omega) (hpair r (by omega))

end BCLaurentRemark

end Papers.arxiv_2212_07343
