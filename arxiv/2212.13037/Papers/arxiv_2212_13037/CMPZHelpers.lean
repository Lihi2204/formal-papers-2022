module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Tang, Yue Zhou, "Equivalence and
   automorphism groups of two families of maximum scattered linear sets", arXiv:2212.13037,
   https://arxiv.org/abs/2212.13037, DOI: https://doi.org/10.1360/SSM-2022-0073. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_13037.CMPZSubspaceEquiv
public import Papers.arxiv_2212_13037.CoeffTripleInvariant

import Mathlib.FieldTheory.Finite.Basic

/-!
# Section 4 CMPZ Auxiliary Lemmas (`D_6`, `D_8`, `d=0`, and $s = 1$ Reduction)

Auxiliary lemmas for Section 4 (`main.tex` lines 663--813) of Tang--Zhou (`arXiv:2212.13037`):
* `cmpz_glEquiv_one_of_eq_one_or_eq_sub_one`, `cmpz_galGammaEquiv_one_of_eq_one_or_eq_sub_one`,
  `cmpz_gammaEquiv_one_of_eq_one_or_eq_sub_one`, `cmpz_glEquiv_one_of_three_or_four`,
  `cmpz_galGammaEquiv_one_of_three_or_four`, `cmpz_gammaEquiv_one_of_three_or_four`: repaired
  L675--678 lemma (requiring $s \in \{1, m - 1\}$ and $b' \neq 0$, $N(b') \neq 1$ if $s = m - 1$).
* `cmpz_six_norm_coeff_eq_of_qLinearSet_eq` (`D_6`, L682--706) and
  `cmpz_eight_coeff_eq_of_qLinearSet_eq` (`D_8`, L708--748).
* `cmpz_pgl_inv_coeffs`, `cmpz_pgl_offdiag_zero_of_norm_ne_one`,
  `cmpz_pgl_offdiag_zero_of_norms_ne_one`, `cmpz_slopeSet_offdiag_zero_of_norm_ne_one`,
  `cmpz_slopeSet_offdiag_zero_of_norms_ne_one`: inverse-map analysis and repaired `d=0`
  (requiring $3 \le m$, $N(\delta) \neq 1 \lor N(\theta) \neq 1$, and nonzero denominators).
-/

public section

namespace Papers.arxiv_2212_13037

open scoped BigOperators

section SharedFrobHelpers

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

private lemma conjRingAut_one_eq (f : E →ₗ[F] E) : conjRingAut F (1 : RingAut E) f = f := by
  ext x; rfl

private lemma conjRingAut_cmpzMap {s m : ℕ} (hsm : s + m < Module.finrank F E) (δ : E)
    (τ : RingAut E) :
    conjRingAut F τ (cmpzMap F s m hsm δ) = cmpzMap F s m hsm (τ δ) := by
  have h1 := conjRingAut_qPolyEval F τ (qCoeffs F (cmpzMap F s m hsm δ))
  rw [qPolyEval_qCoeffs, qCoeffs_cmpzMap] at h1
  rw [h1, ← qPolyEval_qCoeffs F (cmpzMap F s m hsm (τ δ)), qCoeffs_cmpzMap]
  refine congrArg (qPolyEval F) (funext fun i ↦ ?_)
  dsimp only
  split_ifs <;> simp

private lemma qFrob_pow_add {t : ℕ} (x y : E) :
    (x + y) ^ (Nat.card F ^ t) = x ^ (Nat.card F ^ t) + y ^ (Nat.card F ^ t) := by
  rw [← Projectivization.qFrob_pow_apply F E t, map_add,
    Projectivization.qFrob_pow_apply, Projectivization.qFrob_pow_apply]

private lemma qFrob_sum_fin {ι : Type*} (s : Finset ι) (t : ℕ) (u : ι → E) :
    (∑ j ∈ s, u j) ^ (Nat.card F ^ t) = ∑ j ∈ s, u j ^ (Nat.card F ^ t) := by
  rw [← Projectivization.qFrob_pow_apply F E t, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Projectivization.qFrob_pow_apply F E t (u j)

end SharedFrobHelpers

section ReductionToOne

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite F] [Finite E]

/-- Repaired unlabelled lemma (`main.tex` lines 675--678): if `s = 1` or
`s = m - 1 ∧ b' ≠ 0 ∧ N_{q^{2m}/q^m}(b') ≠ 1`, then `U_{b', s}` is `GL(2, E)`-equivalent
to `U_{b, 1}` for some `b : E`. -/
theorem cmpz_glEquiv_one_of_eq_one_or_eq_sub_one {m s : ℕ}
    (hm : 0 < m) (hn : Module.finrank F E = 2 * m) (hs_pos : 1 ≤ s) (hs_lt : s < m) (b' : E)
    (h : s = 1 ∨ (s = m - 1 ∧ b' ≠ 0 ∧
      Algebra.norm (IntermediateField.frobeniusPow F E m) b' ≠ 1)) :
    let hsm : s + m < Module.finrank F E := by omega
    let h1m : 1 + m < Module.finrank F E := by omega
    ∃ (b : E) (M : GL (Fin 2) E),
      gammaLinearMapSubmoduleF F ⟨M, 1⟩ (graphSubmodule F (cmpzMap F s m hsm b')) =
        graphSubmodule F (cmpzMap F 1 m h1m b) := by
  intro hsm h1m; rcases h with rfl | ⟨hsm1, hb'0, hNb'⟩
  · exact ⟨b', 1, by
      rw [gammaLinearMapSubmoduleF_graphSubmodule_eq_iff, conjRingAut_one_eq]; intro y; simp⟩
  · set q := Nat.card F; let K := IntermediateField.frobeniusPow F E m
    let b : E := -((b' ^ (q ^ (m + 1)))⁻¹); let c : E := b' ^ q + b
    have hpow_m1 : b' ^ (q ^ (m + 1)) ≠ 0 := pow_ne_zero _ hb'0
    have hc0 : c ≠ 0 := fun hc ↦ by
      have hbc : b' ^ q = (b' ^ (q ^ (m + 1)))⁻¹ :=
        eq_of_sub_eq_zero (by simpa [c, b, sub_eq_add_neg] using hc)
      have hnormq : (algebraMap K E (Algebra.norm K b')) ^ q = 1 := by
        rw [algebraMap_norm_frobeniusPow_half hm hn b', ← pow_mul, add_mul, one_mul,
          mul_comm (q ^ m), ← pow_succ', pow_add, mul_comm (b' ^ (q ^ (m + 1))),
          hbc, inv_mul_cancel₀ hpow_m1]
      exact hNb' (K.subtype.injective <| ((Projectivization.qFrob F E).injective (by
        rw [Projectivization.qFrob_apply, Projectivization.qFrob_apply, one_pow]
        exact hnormq)).trans (map_one K.subtype).symm)
    refine ⟨b, gl2Of 0 1 c 0 (by simp [hc0]), ?_⟩
    rw [gammaLinearMapSubmoduleF_graphSubmodule_eq_iff, conjRingAut_one_eq]; intro y
    simp only [gl2Of_val_zero_zero, gl2Of_val_zero_one, gl2Of_val_one_zero, gl2Of_val_one_one,
      zero_mul, one_mul, add_zero, zero_add, cmpzMap_apply hm hsm, cmpzMap_apply hm h1m, pow_one]
    have hy1 : (y ^ (q ^ s) + b' * y ^ (q ^ (s + m))) ^ q = y ^ (q ^ m) + b' ^ q * y := by
      rw [← pow_one q, qFrob_pow_add, pow_one, mul_pow, ← pow_mul, ← pow_mul, ← pow_succ,
        ← pow_succ, show s + 1 = m by omega, show s + m + 1 = 2 * m by omega, ← hn,
        pow_natCard_pow_finrank]
    have hy2 : (y ^ (q ^ s) + b' * y ^ (q ^ (s + m))) ^ (q ^ (1 + m)) =
        y + b' ^ (q ^ (m + 1)) * y ^ (q ^ m) := by
      rw [show q ^ (1 + m) = q * q ^ m by rw [pow_add, pow_one], pow_mul, hy1, qFrob_pow_add,
        mul_pow, ← pow_mul, ← pow_add, ← pow_mul, ← pow_succ', show m + m = 2 * m by omega,
        ← hn, pow_natCard_pow_finrank]
    rw [hy1, hy2]
    change c * y = y ^ (q ^ m) + b' ^ q * y + b * (y + b' ^ (q ^ (m + 1)) * y ^ (q ^ m))
    simp only [c, b, add_mul, mul_add, neg_mul, ← mul_assoc, inv_mul_cancel₀ hpow_m1, one_mul]; ring

/-- `galGammaEquiv` version of `cmpz_glEquiv_one_of_eq_one_or_eq_sub_one`. -/
theorem cmpz_galGammaEquiv_one_of_eq_one_or_eq_sub_one {m s : ℕ}
    (hm : 0 < m) (hn : Module.finrank F E = 2 * m) (hs_pos : 1 ≤ s) (hs_lt : s < m) (b' : E)
    (h : s = 1 ∨ (s = m - 1 ∧ b' ≠ 0 ∧
      Algebra.norm (IntermediateField.frobeniusPow F E m) b' ≠ 1)) :
    let hsm : s + m < Module.finrank F E := by omega
    let h1m : 1 + m < Module.finrank F E := by omega
    ∃ b : E, galGammaEquiv F (graphSubmodule F (cmpzMap F s m hsm b'))
      (graphSubmodule F (cmpzMap F 1 m h1m b)) := by
  intro _ _; obtain ⟨b, M, hM⟩ := cmpz_glEquiv_one_of_eq_one_or_eq_sub_one hm hn hs_pos hs_lt b' h
  exact ⟨b, ⟨M, 1⟩, fun _ ↦ rfl, hM⟩

/-- `gammaEquiv` version of `cmpz_glEquiv_one_of_eq_one_or_eq_sub_one`. -/
theorem cmpz_gammaEquiv_one_of_eq_one_or_eq_sub_one {m s : ℕ}
    (hm : 0 < m) (hn : Module.finrank F E = 2 * m) (hs_pos : 1 ≤ s) (hs_lt : s < m) (b' : E)
    (h : s = 1 ∨ (s = m - 1 ∧ b' ≠ 0 ∧
      Algebra.norm (IntermediateField.frobeniusPow F E m) b' ≠ 1)) :
    let hsm : s + m < Module.finrank F E := by omega
    let h1m : 1 + m < Module.finrank F E := by omega
    ∃ b : E, gammaEquiv F (graphSubmodule F (cmpzMap F s m hsm b'))
      (graphSubmodule F (cmpzMap F 1 m h1m b)) := by
  intro _ _; obtain ⟨b, M, hM⟩ := cmpz_glEquiv_one_of_eq_one_or_eq_sub_one hm hn hs_pos hs_lt b' h
  exact ⟨b, ⟨M, 1⟩, hM⟩

/-- Repaired unlabelled lemma (`main.tex` L675--678) specialized to `m = 3 ∨ m = 4`,
`Nat.Coprime s m`, `b' ≠ 0`, and `N_{q^{2m}/q^m}(b') ≠ 1`. -/
theorem cmpz_glEquiv_one_of_three_or_four {m s : ℕ}
    (hm34 : m = 3 ∨ m = 4) (hn : Module.finrank F E = 2 * m) (hs_pos : 1 ≤ s) (hs_lt : s < m)
    (hcop : Nat.Coprime s m) (b' : E) (hb' : b' ≠ 0)
    (hNb' : Algebra.norm (IntermediateField.frobeniusPow F E m) b' ≠ 1) :
    let hsm : s + m < Module.finrank F E := by omega
    let h1m : 1 + m < Module.finrank F E := by omega
    ∃ (b : E) (M : GL (Fin 2) E),
      gammaLinearMapSubmoduleF F ⟨M, 1⟩ (graphSubmodule F (cmpzMap F s m hsm b')) =
        graphSubmodule F (cmpzMap F 1 m h1m b) := by
  refine cmpz_glEquiv_one_of_eq_one_or_eq_sub_one (by rcases hm34 with rfl | rfl <;> omega) hn
    hs_pos hs_lt b' ?_
  rcases hm34 with rfl | rfl
  · by_cases h1 : s = 1 <;> [exact .inl h1; exact .inr ⟨by omega, hb', hNb'⟩]
  · have : s ≠ 2 := fun hs ↦ by subst hs; norm_num at hcop
    by_cases h1 : s = 1 <;> [exact .inl h1; exact .inr ⟨by omega, hb', hNb'⟩]

/-- `galGammaEquiv` version of `cmpz_glEquiv_one_of_three_or_four`. -/
theorem cmpz_galGammaEquiv_one_of_three_or_four {m s : ℕ}
    (hm34 : m = 3 ∨ m = 4) (hn : Module.finrank F E = 2 * m) (hs_pos : 1 ≤ s) (hs_lt : s < m)
    (hcop : Nat.Coprime s m) (b' : E) (hb' : b' ≠ 0)
    (hNb' : Algebra.norm (IntermediateField.frobeniusPow F E m) b' ≠ 1) :
    let hsm : s + m < Module.finrank F E := by omega
    let h1m : 1 + m < Module.finrank F E := by omega
    ∃ b : E, galGammaEquiv F (graphSubmodule F (cmpzMap F s m hsm b'))
      (graphSubmodule F (cmpzMap F 1 m h1m b)) := by
  intro _ _
  obtain ⟨b, M, hM⟩ := cmpz_glEquiv_one_of_three_or_four hm34 hn hs_pos hs_lt hcop b' hb' hNb'
  exact ⟨b, ⟨M, 1⟩, fun _ ↦ rfl, hM⟩

/-- `gammaEquiv` version of `cmpz_glEquiv_one_of_three_or_four`. -/
theorem cmpz_gammaEquiv_one_of_three_or_four {m s : ℕ}
    (hm34 : m = 3 ∨ m = 4) (hn : Module.finrank F E = 2 * m) (hs_pos : 1 ≤ s) (hs_lt : s < m)
    (hcop : Nat.Coprime s m) (b' : E) (hb' : b' ≠ 0)
    (hNb' : Algebra.norm (IntermediateField.frobeniusPow F E m) b' ≠ 1) :
    let hsm : s + m < Module.finrank F E := by omega
    let h1m : 1 + m < Module.finrank F E := by omega
    ∃ b : E, gammaEquiv F (graphSubmodule F (cmpzMap F s m hsm b'))
      (graphSubmodule F (cmpzMap F 1 m h1m b)) := by
  intro _ _
  obtain ⟨b, M, hM⟩ := cmpz_glEquiv_one_of_three_or_four hm34 hn hs_pos hs_lt hcop b' hb' hNb'
  exact ⟨b, ⟨M, 1⟩, hM⟩

end ReductionToOne

section PowerSumLemmasD6AndD8

private lemma nat_eq_of_lt_of_dvd_sub {M X Y : ℕ} (hXM : X < M) (hYM : Y < M)
    (hdvd : (M : ℤ) ∣ (X : ℤ) - (Y : ℤ)) : X = Y := by
  rcases hdvd with ⟨k, hk⟩; rcases lt_trichotomy k 0 with h | rfl | h
  · have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (by omega : (0 : ℤ) ≤ M); omega
  · omega
  · have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ k by omega) (by omega : (0 : ℤ) ≤ M); omega

private lemma finset_pow_sum_lt {q n : ℕ} (hq : 1 < q) {S : Finset ℕ}
    (hS : ∀ x ∈ S, x < n) (hcard : S.card < n) : ∑ x ∈ S, q ^ x < q ^ n - 1 := by
  have hsub : S ⊆ Finset.range n := fun x hx ↦ Finset.mem_range.mpr (hS x hx)
  have hgeom : (∑ x ∈ Finset.range n, q ^ x) * (q - 1) = q ^ n - 1 := by
    zify [show 1 ≤ q by omega, Nat.one_le_pow n q (by omega)]
    simpa [Nat.cast_sum] using geom_sum_mul (q : ℤ) n
  have hsum_le := Finset.sum_le_sum_of_subset (f := fun x ↦ q ^ x) hsub
  rcases show q = 2 ∨ 3 ≤ q by omega with rfl | hq3
  · obtain ⟨k, hk_mem, hk_not⟩ := Finset.exists_of_ssubset <| Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun h ↦ by rw [h, Finset.card_range] at hcard; omega⟩
    have hle' := Finset.sum_le_sum_of_subset (f := fun x ↦ 2 ^ x)
      (Finset.insert_subset_iff.mpr ⟨hk_mem, hsub⟩)
    rw [Finset.sum_insert hk_not] at hle'; simp only [show 2 - 1 = 1 by omega, mul_one] at hgeom
    have := Nat.one_le_pow k 2 (by omega); omega
  · have hmul : (∑ x ∈ S, q ^ x) * 2 ≤ (∑ x ∈ Finset.range n, q ^ x) * (q - 1) :=
      (Nat.mul_le_mul_right 2 hsum_le).trans (Nat.mul_le_mul_left _ (by omega))
    have hqn : 3 ≤ q ^ n := (by simpa using hq3 : 3 ≤ q ^ 1).trans
      (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ n))
    rw [hgeom] at hmul; omega

private lemma finset_pow_sum_inj {q : ℕ} (hq : 1 < q) :
    ∀ {S T : Finset ℕ}, ∑ x ∈ S, q ^ x = ∑ y ∈ T, q ^ y → S = T := by
  intro S T; induction hN : S.card + T.card using Nat.strong_induction_on generalizing S T with
  | _ N ih =>
    intro heq; by_cases hS : S.Nonempty <;> by_cases hT : T.Nonempty
    · have aux : ∀ (A B : Finset ℕ) (hA : A.Nonempty) (hB : B.Nonempty),
          A.min' hA < B.min' hB → ∑ x ∈ A, q ^ x ≠ ∑ y ∈ B, q ^ y := fun A B hA hB hlt he ↦ by
        set m := A.min' hA
        have hd1 : q ^ (m + 1) ∣ ∑ x ∈ A.erase m, q ^ x := Finset.dvd_sum fun x hx ↦
          pow_dvd_pow q (lt_of_le_of_ne (Finset.min'_le A x (Finset.mem_of_mem_erase hx))
            (Finset.ne_of_mem_erase hx).symm)
        have hd2 : q ^ (m + 1) ∣ ∑ y ∈ B, q ^ y := Finset.dvd_sum fun y hy ↦
          pow_dvd_pow q (hlt.trans_le (Finset.min'_le B y hy))
        rw [← he, ← Finset.add_sum_erase A (fun x ↦ q ^ x) (Finset.min'_mem A hA)] at hd2
        exact (Nat.pow_lt_pow_right hq (Nat.lt_succ_self m)).not_ge
          (Nat.le_of_dvd (pow_pos (Nat.zero_lt_of_lt hq) m) ((Nat.dvd_add_left hd1).mp hd2))
      have hab : S.min' hS = T.min' hT := by
        rcases lt_trichotomy (S.min' hS) (T.min' hT) with h | h | h
        · exact (aux S T hS hT h heq).elim
        · exact h
        · exact (aux T S hT hS h heq.symm).elim
      let b := T.min' hT
      have ha : b ∈ S := by dsimp [b]; rw [← hab]; exact Finset.min'_mem S hS
      have hb : b ∈ T := Finset.min'_mem T hT
      rw [← Finset.add_sum_erase S (fun x ↦ q ^ x) ha,
        ← Finset.add_sum_erase T (fun y ↦ q ^ y) hb] at heq
      have hlt_c : (S.erase b).card + (T.erase b).card < N := by
        rw [Finset.card_erase_of_mem ha, Finset.card_erase_of_mem hb]
        have := hS.card_pos; have := hT.card_pos; omega
      rw [← Finset.insert_erase ha, ← Finset.insert_erase hb, ih _ hlt_c rfl (by omega)]
    · exact (Nat.ne_of_gt (Finset.sum_pos (fun _ _ ↦ pow_pos (Nat.zero_lt_of_lt hq) _) hS)
        (by simpa [Finset.not_nonempty_iff_eq_empty.mp hT] using heq)).elim
    · exact (Nat.ne_of_gt (Finset.sum_pos (fun _ _ ↦ pow_pos (Nat.zero_lt_of_lt hq) _) hT)
        (by simpa [Finset.not_nonempty_iff_eq_empty.mp hS] using heq.symm)).elim
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.not_nonempty_iff_eq_empty.mp hT]

private lemma prod_zpow_eq_zpow_sum {G ι : Type*} [CommGroup G] (a : G) (s : Finset ι)
    (f : ι → ℤ) : (∏ i ∈ s, a ^ f i) = a ^ (∑ i ∈ s, f i) := by
  classical
  exact Finset.induction_on s (by simp) fun i s hi ih ↦ by
    rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add, ih]

private lemma units_val_prod {R ι : Type*} [CommMonoid R] (s : Finset ι) (f : ι → Rˣ) :
    (((∏ i ∈ s, f i : Rˣ) : R)) = ∏ i ∈ s, (f i : R) := by
  classical
  exact Finset.induction_on s (by simp) fun i s hi ih ↦ by
    rw [Finset.prod_insert hi, Units.val_mul, Finset.prod_insert hi, ih]

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

private lemma twoCoeff_prod_eq_of_qLinearSet_eq {n s₁ s₂ k : ℕ} (hn : Module.finrank F E = n)
    (hs1 : s₁ < n) (hs2 : s₂ < n) (hne : s₁ ≠ s₂) (hkn : k < n)
    (d : Fin k → ℕ) (hd_lt : ∀ t : Fin k, d t < n) (hd_inj : Function.Injective d)
    (hdisj : ∀ (t₁ t₂ : Fin k) (j₁ j₂ : Fin 2), t₁ ≠ t₂ →
      ((if j₁.1 = 0 then s₁ else s₂) + d t₁) % n ≠
        ((if j₂.1 = 0 then s₁ else s₂) + d t₂) % n)
    (σ₀ : Fin k → Fin 2)
    (hmem : ∀ (t : Fin k) (j : Fin 2),
      ((if j.1 = 0 then s₁ else s₂) + d t) % n ∈ Finset.univ.image d ↔ j = σ₀ t)
    (him : Finset.univ.image (fun t ↦ ((if (σ₀ t).1 = 0 then s₁ else s₂) + d t) % n) =
      Finset.univ.image d)
    {a₁ a₂ b₁ b₂ : E}
    (hL : qLinearSet E (qPolyEval F (fun i ↦ if i.1 = s₁ then a₁ else if i.1 = s₂ then a₂ else 0)) =
      qLinearSet E (qPolyEval F (fun i ↦ if i.1 = s₁ then b₁ else if i.1 = s₂ then b₂ else 0))) :
    ∏ t : Fin k, (if (σ₀ t).1 = 0 then a₁ else a₂) ^ (Nat.card F ^ d t) =
      ∏ t : Fin k, (if (σ₀ t).1 = 0 then b₁ else b₂) ^ (Nat.card F ^ d t) := by
  classical
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let _ : Fintype E := Fintype.ofFinite E; let _ : Fintype Eˣ := Fintype.ofFinite Eˣ
  set q := Nat.card F; have hq : 1 < q := Finite.one_lt_card
  let idx : Fin 2 → ℕ := fun j ↦ if j.1 = 0 then s₁ else s₂
  let expDiff : Fin 2 → Fin k → ℤ := fun j t ↦
    ((q ^ ((idx j + d t) % n) : ℕ) : ℤ) - ((q ^ d t : ℕ) : ℤ)
  have hσ_inj : ∀ σ : Fin k → Fin 2, Function.Injective (fun t ↦ (idx (σ t) + d t) % n) :=
    fun σ x y hxy ↦ by_contra fun hne' ↦ hdisj x y (σ x) (σ y) hne' hxy
  have heval : ∀ c₁ c₂ : E,
      let P := qPolyEval F (fun i ↦ if i.1 = s₁ then c₁ else if i.1 = s₂ then c₂ else 0)
      ∑ x : Eˣ, (P x / (x : E)) ^ (∑ t : Fin k, q ^ d t) =
        -(∏ t : Fin k, (if (σ₀ t).1 = 0 then c₁ else c₂) ^ (q ^ d t)) := fun c₁ c₂ ↦ by
    intro P; let coeff : Fin 2 → E := fun j ↦ if j.1 = 0 then c₁ else c₂
    have hdiv : ∀ x : Eˣ, P x / (x : E) =
        ∑ j : Fin 2, coeff j * ((x : E) ^ (q ^ idx j) / (x : E)) := fun x ↦ by
      rw [qPolyEval_apply, Finset.sum_eq_add ⟨s₁, hn ▸ hs1⟩ ⟨s₂, hn ▸ hs2⟩
        (fun h ↦ hne (congrArg Fin.val h))]
      · simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, ite_true, ite_false,
          show (1 : ℕ) ≠ 0 by omega, hne.symm, add_div, mul_div_assoc, coeff, idx, q]
      · intro i _ ⟨h1, h2⟩; simp [mt Fin.ext h1, mt Fin.ext h2]
      all_goals exact fun h ↦ (h (Finset.mem_univ _)).elim
    have hterm : ∀ x : Eˣ, (P x / (x : E)) ^ (∑ t : Fin k, q ^ d t) =
        ∑ σ : Fin k → Fin 2, (∏ t : Fin k, coeff (σ t) ^ (q ^ d t)) *
          (((x ^ (∑ t : Fin k, expDiff (σ t) t) : Eˣ) : E)) := fun x ↦ by
      rw [← Finset.prod_pow_eq_pow_sum]
      have hfac : ∀ t : Fin k, (P x / (x : E)) ^ (q ^ d t) =
          ∑ j : Fin 2, coeff j ^ (q ^ d t) * (((x ^ expDiff j t : Eˣ) : E)) := fun t ↦ by
        rw [hdiv x, qFrob_sum_fin]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmod : x ^ (q ^ (idx j + d t)) = x ^ (q ^ ((idx j + d t) % n)) := Units.ext <| by
          rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← hn]
          exact pow_natCard_pow_mod (F := F) _ (x : E)
        rw [mul_pow, div_pow, div_eq_mul_inv, ← pow_mul, ← pow_add, ← Units.val_pow_eq_pow_val,
          hmod, ← Units.val_pow_eq_pow_val x, ← Units.val_inv_eq_inv_val, ← Units.val_mul,
          zpow_sub, zpow_natCast, zpow_natCast]
      simp_rw [hfac, Fintype.prod_sum]
      exact Finset.sum_congr rfl fun σ _ ↦ by
        rw [Finset.prod_mul_distrib, ← units_val_prod, prod_zpow_eq_zpow_sum]
    simp_rw [hterm]; rw [Finset.sum_comm]
    have hσ : ∀ σ : Fin k → Fin 2,
        ∑ x : Eˣ, (∏ t : Fin k, coeff (σ t) ^ (q ^ d t)) *
            (((x ^ (∑ t : Fin k, expDiff (σ t) t) : Eˣ) : E)) =
          if σ = σ₀ then -(∏ t : Fin k, coeff (σ t) ^ (q ^ d t)) else 0 := fun σ ↦ by
      rw [← Finset.mul_sum, sum_units_zpow_eq E,
        Module.natCard_eq_pow_finrank (K := F) (V := E), hn]
      simp only [expDiff, Finset.sum_sub_distrib]
      rw [← Finset.sum_image (f := fun y ↦ ((q ^ y : ℕ) : ℤ)) (fun a _ b _ hab ↦ hσ_inj σ hab),
        ← Finset.sum_image (f := fun y ↦ ((q ^ y : ℕ) : ℤ)) (fun a _ b _ hab ↦ hd_inj hab),
        ← Nat.cast_sum, ← Nat.cast_sum]
      have hdvd : ((q ^ n - 1 : ℕ) : ℤ) ∣
          ((∑ y ∈ Finset.univ.image (fun t : Fin k ↦ (idx (σ t) + d t) % n), q ^ y : ℕ) : ℤ) -
            ((∑ y ∈ Finset.univ.image d, q ^ y : ℕ) : ℤ) ↔ σ = σ₀ := by
        refine ⟨fun h ↦ funext fun t ↦ (hmem t (σ t)).mp ?_,
          fun h ↦ by rw [h, him, sub_self]; exact dvd_zero _⟩
        have hST := finset_pow_sum_inj hq <| nat_eq_of_lt_of_dvd_sub
          (finset_pow_sum_lt hq (fun y hy ↦ by
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy; exact Nat.mod_lt _ (by omega))
            (by rw [Finset.card_image_of_injective _ (hσ_inj σ), Finset.card_fin]; exact hkn))
          (finset_pow_sum_lt hq (fun y hy ↦ by
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy; exact hd_lt u)
            (by rw [Finset.card_image_of_injective _ hd_inj, Finset.card_fin]; exact hkn)) h
        rw [← hST]; exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
      by_cases hc : ((q ^ n - 1 : ℕ) : ℤ) ∣
          ((∑ y ∈ Finset.univ.image (fun t : Fin k ↦ (idx (σ t) + d t) % n), q ^ y : ℕ) : ℤ) -
            ((∑ y ∈ Finset.univ.image d, q ^ y : ℕ) : ℤ)
      · rw [ite_eq_left hc, ite_eq_left (hdvd.mp hc)]; ring
      · rw [ite_eq_right hc, ite_eq_right (mt hdvd.mpr hc)]; ring
    simp_rw [hσ]
    rw [Finset.sum_eq_single σ₀ (fun _ _ hne' ↦ ite_eq_right hne')
      (fun h ↦ (h (Finset.mem_univ _)).elim), ite_eq_left rfl]
  have hsum := sum_slope_pow_eq_of_qLinearSet_eq hL (∑ t : Fin k, q ^ d t)
  rw [heval b₁ b₂, heval a₁ a₂] at hsum; exact (neg_inj.mp hsum).symm

/-- Lemma `D_6` (`main.tex` lines 682--706, Equation `eq:(2,0)_1,1`). -/
theorem cmpz_six_norm_coeff_eq_of_qLinearSet_eq
    (hn : Module.finrank F E = 6) (a₁ a₄ b₁ b₄ : E)
    (hL : qLinearSet E
        (qPolyEval F (fun i ↦ if i.1 = 1 then a₁ else if i.1 = 4 then a₄ else 0)) =
      qLinearSet E
        (qPolyEval F (fun i ↦ if i.1 = 1 then b₁ else if i.1 = 4 then b₄ else 0))) :
    a₄ ^ (Nat.card F ^ 4 + Nat.card F ^ 2 + 1) =
      b₄ ^ (Nat.card F ^ 4 + Nat.card F ^ 2 + 1) := by
  have h := twoCoeff_prod_eq_of_qLinearSet_eq (F := F) (E := E) hn (by omega) (by omega)
    (by omega) (by omega) ![0, 2, 4] (by decide) (by decide) (by decide) ![1, 1, 1]
    (by decide) (by decide) hL
  rw [Fin.prod_univ_three, Fin.prod_univ_three] at h
  convert h using 1 <;> simp only [pow_add, pow_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.val_one, show (1 : ℕ) ≠ 0 by omega, ite_false, pow_zero] <;> ring

/-- Lemma `D_8` (`main.tex` lines 708--748, Equations `eq:(3,2,1,0)_1,1` and
`eq:(3,2,0)(3,2,1,0)_1,1`). -/
theorem cmpz_eight_coeff_eq_of_qLinearSet_eq
    (hn : Module.finrank F E = 8) (a₁ a₅ b₁ b₅ : E)
    (hL : qLinearSet E
        (qPolyEval F (fun i ↦ if i.1 = 1 then a₁ else if i.1 = 5 then a₅ else 0)) =
      qLinearSet E
        (qPolyEval F (fun i ↦ if i.1 = 1 then b₁ else if i.1 = 5 then b₅ else 0))) :
    a₁ ^ (Nat.card F ^ 2 + Nat.card F + 1) * a₅ ^ (Nat.card F ^ 3) =
        b₁ ^ (Nat.card F ^ 2 + Nat.card F + 1) * b₅ ^ (Nat.card F ^ 3) ∧
      a₁ * a₅ ^ (Nat.card F ^ 6 + Nat.card F ^ 3 + Nat.card F) =
        b₁ * b₅ ^ (Nat.card F ^ 6 + Nat.card F ^ 3 + Nat.card F) := by
  have h₁ := twoCoeff_prod_eq_of_qLinearSet_eq (F := F) (E := E) hn (by omega) (by omega)
    (by omega) (by omega) ![0, 1, 2, 3] (by decide) (by decide) (by decide) ![0, 0, 0, 1]
    (by decide) (by decide) hL
  have h₂ := twoCoeff_prod_eq_of_qLinearSet_eq (F := F) (E := E) hn (by omega) (by omega)
    (by omega) (by omega) ![0, 1, 3, 6] (by decide) (by decide) (by decide) ![0, 1, 1, 1]
    (by decide) (by decide) hL
  rw [Fin.prod_univ_four, Fin.prod_univ_four] at h₁ h₂
  refine ⟨?_, ?_⟩ <;> [convert h₁ using 1; convert h₂ using 1] <;>
    simp only [pow_add, pow_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.val_zero, Fin.val_one, show (1 : ℕ) ≠ 0 by omega, ite_true, ite_false, pow_zero] <;> ring

end PowerSumLemmasD6AndD8

section InverseCoeffsAndLemmaDZero

private lemma fin_nsmul_val {N : ℕ} [NeZero N] (k : ℕ) (x : Fin N) :
    (k • x).1 = (k * x.1) % N := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, Fin.val_add, ih, Nat.mod_add_mod, Nat.succ_mul]

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

private lemma sum_ite_zero_qpow (c x : E) :
    ∑ j : Fin (Module.finrank F E), (if j.1 = 0 then c else 0) * x ^ (Nat.card F ^ j.1) =
      c * x := by
  rw [Finset.sum_eq_single ⟨0, Module.finrank_pos⟩]
  · simp
  · intro j _ hj; simp [show j.1 ≠ 0 from fun h0 ↦ hj (Fin.ext h0)]
  · simp

private lemma qPolyEval_fin_frob_shift {m : ℕ} (hm : 0 < m) (hn : Module.finrank F E = 2 * m)
    (r : Fin (2 * m) → E) (t : ℕ) (y : E) :
    (∑ j : Fin (2 * m), r j * y ^ (Nat.card F ^ j.1)) ^ (Nat.card F ^ t) =
      ∑ i : Fin (2 * m), r (i - ⟨t % (2 * m), Nat.mod_lt _ (by omega)⟩) ^ (Nat.card F ^ t) *
        y ^ (Nat.card F ^ i.1) := by
  have _ : NeZero (2 * m) := ⟨by omega⟩
  let tF : Fin (2 * m) := ⟨t % (2 * m), Nat.mod_lt _ (by omega)⟩
  rw [qFrob_sum_fin]
  refine Finset.sum_equiv (Equiv.addRight tF) (fun _ ↦ by simp) fun j _ ↦ ?_
  simp only [Equiv.coe_addRight, mul_pow, ← pow_mul, ← pow_add]; rw [add_sub_cancel_right]
  refine congrArg (r j ^ (Nat.card F ^ t) * ·) (pow_natCard_pow_of_mod_eq (F := F) ?_ y)
  rw [hn, Fin.val_add, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega)),
    show tF.1 = t % (2 * m) from rfl, Nat.add_mod_mod]

/-- Reusable inverse-map coefficient analysis (`main.tex` lines 765--796):
extracts `r : Fin (2 * m) → E` with `r 0 = -d`, `r m = 0`, `r i * r (-i) ^ (q ^ i.1) = 0`,
the recurrence, and `L_{d·id + h} = L_{cmpzMap s₁ δ}`. -/
theorem cmpz_pgl_inv_coeffs {m s₁ s₂ : ℕ} (hm : 3 ≤ m)
    (hn : Module.finrank F E = 2 * m) (hs1_pos : 1 ≤ s₁) (hs1_lt : s₁ < m)
    (hcop1 : Nat.Coprime s₁ m) (hs2_lt : s₂ < m)
    (M : GL (Fin 2) E) (τ : RingAut E) {δ θ : E} (hb1 : M.val 0 1 = 1)
    (hEq : pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩) ''
        qLinearSet E (cmpzMap F s₂ m (by omega) θ) =
      qLinearSet E (cmpzMap F s₁ m (by omega) δ)) :
    let hsm1 : s₁ + m < Module.finrank F E := by omega
    ∃ r : Fin (2 * m) → E,
      r ⟨0, by omega⟩ = -(M.val 1 1) ∧ r ⟨m, by omega⟩ = 0 ∧
      (∀ i : Fin (2 * m), i.1 ≠ 0 → r i * r (-i) ^ (Nat.card F ^ i.1) = 0) ∧
      (∀ i : Fin (2 * m),
        M.val 0 0 * r i + r (i - ⟨s₂, by omega⟩) ^ (Nat.card F ^ s₂) +
            τ θ * r (i - ⟨s₂, by omega⟩ + ⟨m, by omega⟩) ^ (Nat.card F ^ (s₂ + m)) =
          if i.1 = 0 then M.val 1 0 - M.val 0 0 * M.val 1 1 else 0) ∧
      qLinearSet E (qPolyEval F (fun j ↦ if j.1 = 0 then 0 else r (Fin.cast hn j))) =
        qLinearSet E (cmpzMap F s₁ m hsm1 δ) := by
  intro hsm1
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : NeZero (2 * m) := ⟨by omega⟩
  have hm0 : 0 < m := by omega
  have hsm2 : s₂ + m < Module.finrank F E := by omega
  set q := Nat.card F; set a := M.val 0 0; set c := M.val 1 0; set d := M.val 1 1
  let f := cmpzMap F s₁ m hsm1 δ; let gτ := cmpzMap F s₂ m hsm2 (τ θ)
  rw [pglAct_qLinearSet_eq_iff, conjRingAut_cmpzMap] at hEq
  simp only [hb1, one_mul] at hEq; rcases hEq with ⟨hdenom, hslope⟩
  have hcad : c - a * d ≠ 0 := fun h0 ↦ gl2_det_ne_zero M (by
    change a * d - M.val 0 1 * c = 0
    rw [hb1, one_mul, show a * d - c = -(c - a * d) by ring, h0, neg_zero])
  let L : E →ₗ[F] E := (c - a * d)⁻¹ • (a • (LinearMap.id : E →ₗ[F] E) + gτ)
  have hL_apply : ∀ x, L x = (c - a * d)⁻¹ * (a * x + gτ x) := fun x ↦ by simp [L, mul_add]
  have hL_ne : ∀ x : E, x ≠ 0 → L x ≠ 0 := fun x hx0 ↦
    (hL_apply x).symm ▸ mul_ne_zero (inv_ne_zero hcad) (hdenom x hx0)
  let eL : E ≃ₗ[F] E := LinearEquiv.ofBijective L <| Finite.injective_iff_bijective.mp <|
    (injective_iff_map_eq_zero L).mpr fun x hx ↦ by_contra fun hx0 ↦ hL_ne x hx0 hx
  let h : E →ₗ[F] E := eL.symm.toLinearMap; have hLh : ∀ y : E, L (h y) = y := eL.apply_symm_apply
  have hfrac : ∀ x : E, x ≠ 0 → (c * x + d * gτ x) / (a * x + gτ x) = (d * L x + x) / L x :=
    fun x _ ↦ by
      have hL' : (c - a * d) * L x = a * x + gτ x := by rw [hL_apply, mul_inv_cancel_left₀ hcad]
      symm; rw [← mul_div_mul_left _ _ hcad, mul_add, mul_left_comm, hL']; congr 1; ring
  have hLf : qLinearSet E (d • (LinearMap.id : E →ₗ[F] E) + h) = qLinearSet E f := by
    refine (qLinearSet_eq_iff_slopeSet_eq _ _).mpr ?_; rw [← hslope]; ext z
    simp only [mem_slopeSet_iff, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      smul_eq_mul, Set.mem_ofPred_eq]
    exact ⟨fun ⟨y, hy0, he⟩ ↦ ⟨h y, fun hx0 ↦ hy0 (by rw [← hLh y, hx0, map_zero]), by
        rw [← he, hfrac (h y) (fun hx0 ↦ hy0 (by rw [← hLh y, hx0, map_zero])), hLh y]⟩,
      fun ⟨x, hx0, he⟩ ↦ ⟨L x, hL_ne x hx0, by
        rw [← he, show h (L x) = x from eL.symm_apply_apply x, hfrac x hx0]⟩⟩
  let r : Fin (2 * m) → E := fun i ↦ qCoeffs F h (i.cast hn.symm)
  have hdh_coeffs : qCoeffs F (d • (LinearMap.id : E →ₗ[F] E) + h) =
      fun j ↦ (if j.1 = 0 then d else 0) + r (Fin.cast hn j) := by
    apply qPolyEval_injective F; rw [qPolyEval_qCoeffs]; ext x
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, qPolyEval_apply]
    simp_rw [add_mul, Finset.sum_add_distrib, show ∀ j, r (Fin.cast hn j) = qCoeffs F h j from
      fun j ↦ congrArg (qCoeffs F h) (Fin.ext rfl)]
    have hfx := DFunLike.congr_fun (qPolyEval_qCoeffs F h) x; rw [qPolyEval_apply] at hfx
    rw [sum_ite_zero_qpow (F := F) d x, hfx]
  have hr0 : r ⟨0, by omega⟩ = -d := by
    have h0 := coeff_zero_eq_of_qLinearSet_eq hLf; rw [hdh_coeffs, qCoeffs_cmpzMap] at h0
    simp only [show (0 : ℕ) ≠ s₁ by omega, show (0 : ℕ) ≠ s₁ + m by omega, ite_false, ite_true,
      show Fin.cast hn ⟨0, Module.finrank_pos⟩ = ⟨0, by omega⟩ from rfl] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hprod : ∀ i : Fin (2 * m), i.1 ≠ 0 → r i * r (-i) ^ (q ^ i.1) = 0 := fun i hi0 ↦ by
    have h2 := coeff_mul_frobenius_eq_of_qLinearSet_eq hLf (Nat.pos_of_ne_zero hi0) (by omega)
    have hf_zero : qCoeffs F f ⟨i.1, by omega⟩ *
        qCoeffs F f ⟨Module.finrank F E - i.1, by omega⟩ ^ (q ^ i.1) = 0 := by
      by_contra hne
      have hm1 : i.1 = s₁ ∨ i.1 = s₁ + m := by
        have h1 := left_ne_zero_of_mul hne; simp only [f, qCoeffs_cmpzMap] at h1
        split_ifs at h1 <;> simp_all
      have hm2 : Module.finrank F E - i.1 = s₁ ∨ Module.finrank F E - i.1 = s₁ + m := by
        have h2' : qCoeffs F f ⟨Module.finrank F E - i.1, by omega⟩ ≠ 0 := fun hz ↦
          right_ne_zero_of_mul hne (by rw [hz, zero_pow (pow_ne_zero _ Finite.card_pos.ne')])
        simp only [f, qCoeffs_cmpzMap] at h2'; split_ifs at h2' <;> simp_all
      have h2sm : 2 * s₁ = m := by rcases hm1 with h1e | h1e <;> rcases hm2 with h2e | h2e <;> omega
      have : s₁ = 1 := Nat.dvd_one.mp (hcop1 ▸ Nat.dvd_gcd dvd_rfl ⟨2, by omega⟩); omega
    dsimp only at h2; rw [hdh_coeffs, hf_zero] at h2
    have hcast2 : Fin.cast hn ⟨Module.finrank F E - i.1, by omega⟩ = -i := by
      ext; simp [Fin.val_neg', hn, Nat.mod_eq_of_lt (by omega : 2 * m - i.1 < 2 * m)]
    simpa [hi0, show Module.finrank F E - i.1 ≠ 0 by omega,
      show Fin.cast hn ⟨i.1, by omega⟩ = i from Fin.ext rfl, hcast2] using h2
  have hrm : r ⟨m, by omega⟩ = 0 := by
    have hm_prod := hprod ⟨m, by omega⟩ (show (⟨m, by omega⟩ : Fin (2 * m)).1 ≠ 0 by simp; omega)
    rw [show -(⟨m, by omega⟩ : Fin (2 * m)) = ⟨m, by omega⟩ by
      ext; simp [Fin.val_neg', show 2 * m - m = m by omega,
        Nat.mod_eq_of_lt (by omega : m < 2 * m)]] at hm_prod
    by_contra hm_ne; exact mul_ne_zero hm_ne (pow_ne_zero _ hm_ne) hm_prod
  have hrec : ∀ i : Fin (2 * m),
      a * r i + r (i - ⟨s₂, by omega⟩) ^ (q ^ s₂) +
          τ θ * r (i - ⟨s₂, by omega⟩ + ⟨m, by omega⟩) ^ (Nat.card F ^ (s₂ + m)) =
        if i.1 = 0 then c - a * d else 0 := by
    let s₂F : Fin (2 * m) := ⟨s₂, by omega⟩; let mF : Fin (2 * m) := ⟨m, by omega⟩
    have hmF2 : mF + mF = 0 := by ext; simp [mF, Fin.val_add, show m + m = 2 * m by omega]
    have hpoly_eq :
        qPolyEval F (fun j ↦ let i := Fin.cast hn j
            a * r i + r (i - s₂F) ^ (q ^ s₂) + τ θ * r (i - s₂F + mF) ^ (q ^ (s₂ + m))) =
          qPolyEval F (fun j ↦ if j.1 = 0 then c - a * d else 0) := by
      ext y
      have heq_y : a * h y + gτ (h y) = (c - a * d) * y := by
        simpa [hL_apply, mul_add, ← mul_assoc, mul_inv_cancel₀ hcad] using
          congrArg ((c - a * d) * ·) (hLh y)
      have hy_h : h y = ∑ j : Fin (2 * m), r j * y ^ (q ^ j.1) :=
        (DFunLike.congr_fun (qPolyEval_qCoeffs F h) y).symm.trans <| by
          rw [qPolyEval_apply]; exact Finset.sum_equiv (finCongr hn) (fun _ ↦ by simp) fun _ _ ↦ rfl
      have h1 : a * h y = ∑ i : Fin (2 * m), (a * r i) * y ^ (q ^ i.1) := by
        rw [hy_h, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2 := qPolyEval_fin_frob_shift hm0 hn r s₂ y
      have h3 := congrArg (τ θ * ·) (qPolyEval_fin_frob_shift hm0 hn r (s₂ + m) y)
      rw [← hy_h, show ⟨s₂ % (2 * m), Nat.mod_lt _ (by omega)⟩ = s₂F from
        Fin.ext (Nat.mod_eq_of_lt (by omega))] at h2
      rw [← hy_h, Finset.mul_sum, show ⟨(s₂ + m) % (2 * m), Nat.mod_lt _ (by omega)⟩ = s₂F + mF
        from Fin.ext (by
          simp [s₂F, mF, Fin.val_add, Nat.mod_eq_of_lt (by omega : s₂ + m < 2 * m)])] at h3
      have hsub_eq : ∀ i : Fin (2 * m), i - (s₂F + mF) = i - s₂F + mF := fun i ↦ by
        rw [sub_add_eq_sub_sub, sub_eq_add_neg (i - s₂F) mF, (eq_neg_of_add_eq_zero_left hmF2).symm]
      simp_rw [hsub_eq] at h3; rw [cmpzMap_apply hm0 hsm2 (τ θ) (h y), h1, h2, h3] at heq_y
      rw [qPolyEval_apply, qPolyEval_apply, sum_ite_zero_qpow (F := F) (c - a * d) y, ← heq_y,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_equiv (finCongr hn) (fun _ ↦ by simp) fun j _ ↦ ?_
      simp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast]; ring
    intro i; simpa [s₂F, mF] using congrFun (qPolyEval_injective F hpoly_eq) (i.cast hn.symm)
  have hL_clean : qLinearSet E (qPolyEval F (fun j ↦ if j.1 = 0 then 0 else r (Fin.cast hn j))) =
      qLinearSet E f := by
    suffices qPolyEval F (fun j ↦ if j.1 = 0 then 0 else r (Fin.cast hn j)) =
        d • (LinearMap.id : E →ₗ[F] E) + h from this ▸ hLf
    rw [← qPolyEval_qCoeffs F (d • (LinearMap.id : E →ₗ[F] E) + h), hdh_coeffs]
    congr 1; ext j; split_ifs with hj0
    · rw [show Fin.cast hn j = ⟨0, by omega⟩ from Fin.ext hj0, hr0]; ring
    · rw [zero_add]
  exact ⟨r, hr0, hrm, hprod, hrec, hL_clean⟩

/-- Repaired Lemma `d=0` (`main.tex` lines 751--813) for `PΓL(2, E)` actions when `3 ≤ m` and
`N_{q^{2m}/q^m}(θ) ≠ 1`. -/
theorem cmpz_pgl_offdiag_zero_of_norm_ne_one [Finite F] {m s₁ s₂ : ℕ}
    (hm : 3 ≤ m) (hn : Module.finrank F E = 2 * m)
    (hs1_pos : 1 ≤ s₁) (hs1_lt : s₁ < m) (hcop1 : Nat.Coprime s₁ m)
    (hs2_pos : 1 ≤ s₂) (hs2_lt : s₂ < m) (hcop2 : Nat.Coprime s₂ m)
    (M : GL (Fin 2) E) (τ : RingAut E) {δ θ : E}
    (hNθ : Algebra.norm (IntermediateField.frobeniusPow F E m) θ ≠ 1) (hb1 : M.val 0 1 = 1)
    (hEq : pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩) ''
        qLinearSet E (cmpzMap F s₂ m (by omega) θ) =
      qLinearSet E (cmpzMap F s₁ m (by omega) δ)) :
    M.val 0 0 = 0 ∧ M.val 1 1 = 0 := by
  have _ : NeZero (2 * m) := ⟨by omega⟩; have hm0 : 0 < m := by omega
  set q := Nat.card F; set a := M.val 0 0; set c := M.val 1 0; set d := M.val 1 1
  let K := IntermediateField.frobeniusPow F E m
  have hNθ'_pow : (τ θ) ^ (q ^ m + 1) ≠ 1 := fun h1 ↦ hNθ <| by
    have hnorm1 := (norm_frobeniusPow_half_eq_one_iff hm0 hn (τ θ)).mpr h1
    apply (restrictFrobeniusPowRingAut (F := F) m τ).injective; apply K.subtype.injective
    change τ (algebraMap K E (Algebra.norm K θ)) = restrictFrobeniusPowRingAut (F := F) m τ 1
    rw [algebraMap_norm_frobeniusPow_half hm0 hn θ, map_pow,
      ← algebraMap_norm_frobeniusPow_half hm0 hn (τ θ), hnorm1, map_one, map_one, K.coe_one]
  obtain ⟨r, hr0, hrm, hprod, hrec, -⟩ :=
    cmpz_pgl_inv_coeffs hm hn hs1_pos hs1_lt hcop1 hs2_lt M τ hb1 hEq
  let s : Fin (2 * m) := ⟨s₂, by omega⟩; let mF : Fin (2 * m) := ⟨m, by omega⟩
  have hmF2 : mF + mF = 0 := by ext; simp [mF, Fin.val_add, show m + m = 2 * m by omega]
  have hs_ne0 : s.1 ≠ 0 := Nat.ne_of_gt hs2_pos; have hmF_ne0 : mF.1 ≠ 0 := hm0.ne'
  have hm_nsmul_s_ne : ∀ k : ℕ, 1 ≤ k → k < m → k • s ≠ 0 ∧ k • s + mF ≠ 0 := fun k hk1 hkm ↦ by
    have hnot : k • s ≠ 0 ∧ k • s ≠ mF := by
      have hd : (k • s).1 % m = 0 → False := fun h0 ↦ by
        rw [fin_nsmul_val, Nat.mod_mod_of_dvd _ ⟨2, by omega⟩] at h0
        have := Nat.le_of_dvd hk1 (hcop2.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h0))
        omega
      exact ⟨fun h ↦ hd (by rw [h]; simp), fun h ↦ hd (by rw [h]; simp [mF])⟩
    exact ⟨hnot.1, fun h0 ↦ hnot.2 (by rw [← add_zero (k • s), ← hmF2, ← add_assoc, h0, zero_add])⟩
  have hrec_step : ∀ j : Fin (2 * m), j + s ≠ 0 →
      a * r (j + s) + r j ^ (q ^ s₂) + τ θ * r (j + mF) ^ (q ^ (s₂ + m)) = 0 := fun j hjs ↦ by
    have h := hrec (j + s); rw [add_sub_cancel_right] at h
    simpa [a, show (j + s).1 ≠ 0 from fun h0 ↦ hjs (Fin.ext h0)] using h
  have hrec_step_m : ∀ j : Fin (2 * m), j + s + mF ≠ 0 →
      a * r (j + s + mF) + r (j + mF) ^ (q ^ s₂) + τ θ * r j ^ (q ^ (s₂ + m)) = 0 :=
    fun j hjsm ↦ by
      have h := hrec (j + s + mF)
      rw [show (j + s + mF) - s = j + mF by abel, show (j + mF) + mF = j by
        rw [add_assoc, hmF2, add_zero]] at h
      simpa [a, show (j + s + mF).1 ≠ 0 from fun h0 ↦ hjsm (Fin.ext h0)] using h
  let Z : Fin (2 * m) → Prop := fun j ↦ r j = 0 ∧ r (j + mF) = 0
  have hZ_mF : ∀ j : Fin (2 * m), Z (j + mF) ↔ Z j := fun j ↦ by
    dsimp [Z]; rw [add_assoc, hmF2, add_zero, and_comm]
  have hZ_sub_one : Z ((m - 1) • s) ↔ Z (-s) := by
    have hm_mul_s : m • s = 0 ∨ m • s = mF := by
      rcases Nat.even_or_odd s₂ with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · left; ext; rw [fin_nsmul_val, Fin.val_zero,
          show m * (k + k) = 2 * m * k by ring, Nat.mul_mod_right]
      · right; ext; rw [fin_nsmul_val, show m * (2 * k + 1) = m + 2 * m * k by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hadd : (m - 1) • s + s = m • s := by rw [← succ_nsmul, Nat.sub_add_cancel (by omega)]
    rcases hm_mul_s with h0 | hm_eq
    · rw [eq_neg_of_add_eq_zero_left (hadd.trans h0)]
    · rw [show (m - 1) • s = -s + mF from by
        rw [← add_sub_cancel_right ((m - 1) • s) s, hadd, hm_eq, sub_eq_neg_add], hZ_mF]
  have hq1 : q ^ s₂ ≠ 0 := pow_ne_zero _ Finite.card_pos.ne'
  have hq2 : q ^ (s₂ + m) ≠ 0 := pow_ne_zero _ Finite.card_pos.ne'
  have hback : ∀ j : Fin (2 * m), j + s ≠ 0 → j + s + mF ≠ 0 → Z (j + s) → Z j :=
    fun j hjs hjsm ⟨hZ1, hZ2⟩ ↦ by
      have heq1 : r j ^ (q ^ s₂) = -(τ θ * r (j + mF) ^ (q ^ (s₂ + m))) :=
        eq_neg_of_add_eq_zero_left (by simpa [hZ1] using hrec_step j hjs)
      have hpow := congrArg (· ^ (q ^ m)) (show r (j + mF) ^ (q ^ s₂) +
        τ θ * r j ^ (q ^ (s₂ + m)) = 0 by simpa [hZ2] using hrec_step_m j hjsm)
      have hexp2 : (r j ^ (q ^ (s₂ + m))) ^ (q ^ m) = r j ^ (q ^ s₂) := by
        rw [← pow_mul, ← pow_add, pow_natCard_pow_mod, hn,
          show s₂ + m + m = s₂ + 2 * m by omega, Nat.add_mod_right, ← hn, ← pow_natCard_pow_mod]
      rw [qFrob_pow_add, mul_pow, ← pow_mul, ← pow_add, hexp2,
        zero_pow (pow_ne_zero _ Finite.card_pos.ne'), heq1] at hpow
      have hr_jm : r (j + mF) = 0 := eq_zero_of_pow_eq_zero <| (mul_eq_zero.mp (by
        rw [← hpow, pow_add, pow_one]; ring :
          (1 - (τ θ) ^ (q ^ m + 1)) * r (j + mF) ^ (q ^ (s₂ + m)) = 0)).resolve_left
        (sub_ne_zero.mpr hNθ'_pow.symm)
      rw [hr_jm, zero_pow hq2, mul_zero, neg_zero] at heq1
      exact ⟨eq_zero_of_pow_eq_zero heq1, hr_jm⟩
  have hfwd : a ≠ 0 → ∀ j : Fin (2 * m), j + s ≠ 0 → j + s + mF ≠ 0 → Z j → Z (j + s) :=
    fun ha_ne j hjs hjsm ⟨hZ1, hZ2⟩ ↦ by
      have h1 := hrec_step j hjs; have h2 := hrec_step_m j hjsm
      rw [hZ1, hZ2, zero_pow hq1, zero_pow hq2, mul_zero, add_zero, add_zero] at h1 h2
      exact ⟨(mul_eq_zero.mp h1).resolve_left ha_ne, (mul_eq_zero.mp h2).resolve_left ha_ne⟩
  have hr0_zero : r 0 = 0 := by
    by_contra hr0_ne
    have hs_eq : a * r s + r 0 ^ (q ^ s₂) = 0 := by
      simpa [mF, hrm, zero_pow hq2] using hrec_step 0 (by simpa using Fin.ext_iff.not.mpr hs_ne0)
    have hrs_ne : r s ≠ 0 := fun hrs0 ↦ by
      rw [hrs0, mul_zero, zero_add] at hs_eq; exact pow_ne_zero _ hr0_ne hs_eq
    have hr_negs : r (-s) = 0 :=
      eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (hprod s hs_ne0)).resolve_left hrs_ne)
    have hr_negs_mF : r (-s + mF) = 0 := by
      have h := hrec mF; rw [sub_eq_neg_add mF s, show (-s + mF) + mF = -s by
        rw [add_assoc, hmF2, add_zero], hrm, hr_negs, zero_pow hq2] at h
      simp only [hmF_ne0, ite_false, mul_zero, add_zero, zero_add] at h
      exact eq_zero_of_pow_eq_zero h
    have hZ_desc : ∀ t : ℕ, t ≤ m - 2 → Z ((m - 1 - t) • s) := fun t ↦ by
      induction t with
      | zero => intro _; rw [Nat.sub_zero, hZ_sub_one]; exact ⟨hr_negs, hr_negs_mF⟩
      | succ t ih =>
        intro ht
        have h_step : (m - 1 - (t + 1)) • s + s = (m - 1 - t) • s := by
          rw [← succ_nsmul, show m - 1 - (t + 1) + 1 = m - 1 - t by omega]
        have hne := hm_nsmul_s_ne (m - 1 - t) (by omega) (by omega); rw [← h_step] at hne
        exact hback _ hne.1 hne.2 (h_step ▸ ih (by omega))
    have hZs := hZ_desc (m - 2) (le_refl _)
    rw [show m - 1 - (m - 2) = 1 by omega, one_nsmul] at hZs; exact hrs_ne hZs.1
  have hd0 : d = 0 := neg_eq_zero.mp (hr0_zero ▸ (hr0 : r 0 = -d)).symm
  have ha0 : a = 0 := by
    by_contra ha_ne
    have hZs : Z s := by
      have h1 := hrec_step 0 (by simpa using Fin.ext_iff.not.mpr hs_ne0)
      have h2 := hrec_step_m 0 (by
        simpa [one_nsmul] using (hm_nsmul_s_ne 1 (by omega) (by omega)).2)
      simp only [zero_add, show mF = ⟨m, by omega⟩ from rfl, hr0_zero, hrm, zero_pow hq1,
        zero_pow hq2, mul_zero, add_zero] at h1 h2
      exact ⟨(mul_eq_zero.mp h1).resolve_left ha_ne, (mul_eq_zero.mp h2).resolve_left ha_ne⟩
    have hZ_asc : ∀ k : ℕ, 1 ≤ k → k ≤ m - 1 → Z (k • s) := fun k hk1 ↦ by
      induction k with
      | zero => omega
      | succ k ih =>
        intro hkm; rcases eq_or_lt_of_le hk1 with hk0 | hkgt
        · rw [← hk0, one_nsmul]; exact hZs
        · have h_step : k • s + s = (k + 1) • s := (succ_nsmul s k).symm
          have hne := hm_nsmul_s_ne (k + 1) (by omega) (by omega); rw [← h_step] at hne
          exact h_step ▸ hfwd ha_ne (k • s) hne.1 hne.2 (ih (by omega) (by omega))
    have hZ_negs : Z (-s) := hZ_sub_one.mp (hZ_asc (m - 1) (by omega) (le_refl _))
    have h0 := hrec 0
    rw [zero_sub, hr0_zero, hZ_negs.1, hZ_negs.2, zero_pow hq1, zero_pow hq2] at h0
    simp only [Fin.val_zero, ite_true, mul_zero, add_zero] at h0
    exact gl2_det_ne_zero M (by
      change a * d - M.val 0 1 * c = 0
      rw [hb1, one_mul, show a * d - c = -(c - a * d) by ring, ← h0, neg_zero])
  exact ⟨ha0, hd0⟩

/-- Repaired Lemma `d=0` (`main.tex` lines 751--813) for `PΓL(2, E)` actions when `3 ≤ m` and
`N_{q^{2m}/q^m}(δ) ≠ 1 ∨ N_{q^{2m}/q^m}(θ) ≠ 1`. -/
theorem cmpz_pgl_offdiag_zero_of_norms_ne_one [Finite F] {m s₁ s₂ : ℕ}
    (hm : 3 ≤ m) (hn : Module.finrank F E = 2 * m)
    (hs1_pos : 1 ≤ s₁) (hs1_lt : s₁ < m) (hcop1 : Nat.Coprime s₁ m)
    (hs2_pos : 1 ≤ s₂) (hs2_lt : s₂ < m) (hcop2 : Nat.Coprime s₂ m)
    (M : GL (Fin 2) E) (τ : RingAut E) {δ θ : E}
    (hN : Algebra.norm (IntermediateField.frobeniusPow F E m) δ ≠ 1 ∨
      Algebra.norm (IntermediateField.frobeniusPow F E m) θ ≠ 1) (hb1 : M.val 0 1 = 1)
    (hEq : pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩) ''
        qLinearSet E (cmpzMap F s₂ m (by omega) θ) =
      qLinearSet E (cmpzMap F s₁ m (by omega) δ)) :
    M.val 0 0 = 0 ∧ M.val 1 1 = 0 := by
  rcases hN with hNδ | hNθ
  · set a := M.val 0 0; set c := M.val 1 0; set d := M.val 1 1
    have hdet : a * d - c ≠ 0 := by
      have h := gl2_det_ne_zero M; change a * d - M.val 0 1 * c ≠ 0 at h; rwa [hb1, one_mul] at h
    have hdet' : -(τ.symm d) * -(τ.symm a) - 1 * τ.symm c ≠ 0 := by
      rw [show -(τ.symm d) * -(τ.symm a) - 1 * τ.symm c = τ.symm (a * d - c) by
        rw [map_sub, map_mul]; ring]
      exact (map_ne_zero τ.symm).mpr hdet
    let M' : GL (Fin 2) E := gl2Of (-(τ.symm d)) 1 (τ.symm c) (-(τ.symm a)) hdet'
    have hinv_pgl : Matrix.mkProjectiveGammaLinear 2 E ⟨M', τ.symm⟩ =
        (Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩)⁻¹ := by
      refine eq_inv_of_mul_eq_one_right ?_
      rw [← map_mul]; refine (QuotientGroup.eq_one_iff _).mpr ⟨Units.mk0 (c - a * d) fun h0 ↦
        hdet (by rw [show a * d - c = -(c - a * d) by ring, h0, neg_zero]), ?_⟩
      symm; apply SemidirectProduct.ext
      · apply Units.ext; ext i j
        change (M.val * (Matrix.gammaLinearMulAut 2 E τ M').val) i j =
          Matrix.diagonal (fun _ : Fin 2 ↦ c - a * d) i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, M', hb1, a, c, d] <;> ring
      · ext x; simp
    have hEq_inv : pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨M', τ.symm⟩) ''
        qLinearSet E (cmpzMap F s₁ m (by omega) δ) =
        qLinearSet E (cmpzMap F s₂ m (by omega) θ) := by
      rw [hinv_pgl, ← hEq, ← Set.image_comp, ← Equiv.Perm.coe_mul, ← map_mul, inv_mul_cancel,
        map_one]; simp
    have hres := cmpz_pgl_offdiag_zero_of_norm_ne_one hm hn hs2_pos hs2_lt hcop2 hs1_pos hs1_lt
      hcop1 M' τ.symm hNδ rfl hEq_inv
    simp only [M', gl2Of_val_zero_zero, gl2Of_val_one_one, neg_eq_zero,
      map_eq_zero_iff τ.symm τ.symm.injective] at hres
    exact ⟨hres.2, hres.1⟩
  · exact cmpz_pgl_offdiag_zero_of_norm_ne_one hm hn hs1_pos hs1_lt hcop1 hs2_pos hs2_lt
      hcop2 M τ hNθ hb1 hEq

private lemma pglAct_one_eq_of_slopeSet {m s₁ s₂ : ℕ} (hn : Module.finrank F E = 2 * m)
    (hs1_lt : s₁ < m) (hs2_lt : s₂ < m) (M : GL (Fin 2) E) {δ θ : E} (hb1 : M.val 0 1 = 1)
    (hdenom : ∀ x : E, x ≠ 0 → M.val 0 0 * x + cmpzMap F s₂ m (by omega) θ x ≠ 0)
    (hslope : slopeSet (cmpzMap F s₁ m (by omega) δ) =
      {z : E | ∃ x : E, x ≠ 0 ∧
        (M.val 1 0 * x + M.val 1 1 * cmpzMap F s₂ m (by omega) θ x) /
          (M.val 0 0 * x + cmpzMap F s₂ m (by omega) θ x) = z}) :
    pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨M, 1⟩) ''
        qLinearSet E (cmpzMap F s₂ m (by omega) θ) =
      qLinearSet E (cmpzMap F s₁ m (by omega) δ) := by
  rw [pglAct_qLinearSet_eq_iff, conjRingAut_one_eq]
  exact ⟨fun y hy0 ↦ by simpa [hb1] using hdenom y hy0, by simpa [hb1] using hslope.symm⟩

/-- Slope-set equation version of `cmpz_pgl_offdiag_zero_of_norm_ne_one` (`main.tex` line 759,
Equation `eq:d=0`), with explicit denominator nonvanishing. -/
theorem cmpz_slopeSet_offdiag_zero_of_norm_ne_one [Finite F] {m s₁ s₂ : ℕ}
    (hm : 3 ≤ m) (hn : Module.finrank F E = 2 * m)
    (hs1_pos : 1 ≤ s₁) (hs1_lt : s₁ < m) (hcop1 : Nat.Coprime s₁ m)
    (hs2_pos : 1 ≤ s₂) (hs2_lt : s₂ < m) (hcop2 : Nat.Coprime s₂ m)
    (M : GL (Fin 2) E) {δ θ : E}
    (hNθ : Algebra.norm (IntermediateField.frobeniusPow F E m) θ ≠ 1) (hb1 : M.val 0 1 = 1)
    (hdenom : ∀ x : E, x ≠ 0 → M.val 0 0 * x + cmpzMap F s₂ m (by omega) θ x ≠ 0)
    (hslope : slopeSet (cmpzMap F s₁ m (by omega) δ) =
      {z : E | ∃ x : E, x ≠ 0 ∧
        (M.val 1 0 * x + M.val 1 1 * cmpzMap F s₂ m (by omega) θ x) /
          (M.val 0 0 * x + cmpzMap F s₂ m (by omega) θ x) = z}) :
    M.val 0 0 = 0 ∧ M.val 1 1 = 0 :=
  cmpz_pgl_offdiag_zero_of_norm_ne_one hm hn hs1_pos hs1_lt hcop1 hs2_pos hs2_lt hcop2
    M 1 hNθ hb1 (pglAct_one_eq_of_slopeSet hn hs1_lt hs2_lt M hb1 hdenom hslope)

/-- Slope-set equation version of `cmpz_pgl_offdiag_zero_of_norms_ne_one` (`main.tex` line 759,
Equation `eq:d=0`), with explicit denominator nonvanishing. -/
theorem cmpz_slopeSet_offdiag_zero_of_norms_ne_one [Finite F] {m s₁ s₂ : ℕ}
    (hm : 3 ≤ m) (hn : Module.finrank F E = 2 * m)
    (hs1_pos : 1 ≤ s₁) (hs1_lt : s₁ < m) (hcop1 : Nat.Coprime s₁ m)
    (hs2_pos : 1 ≤ s₂) (hs2_lt : s₂ < m) (hcop2 : Nat.Coprime s₂ m)
    (M : GL (Fin 2) E) {δ θ : E}
    (hN : Algebra.norm (IntermediateField.frobeniusPow F E m) δ ≠ 1 ∨
      Algebra.norm (IntermediateField.frobeniusPow F E m) θ ≠ 1) (hb1 : M.val 0 1 = 1)
    (hdenom : ∀ x : E, x ≠ 0 → M.val 0 0 * x + cmpzMap F s₂ m (by omega) θ x ≠ 0)
    (hslope : slopeSet (cmpzMap F s₁ m (by omega) δ) =
      {z : E | ∃ x : E, x ≠ 0 ∧
        (M.val 1 0 * x + M.val 1 1 * cmpzMap F s₂ m (by omega) θ x) /
          (M.val 0 0 * x + cmpzMap F s₂ m (by omega) θ x) = z}) :
    M.val 0 0 = 0 ∧ M.val 1 1 = 0 :=
  cmpz_pgl_offdiag_zero_of_norms_ne_one hm hn hs1_pos hs1_lt hcop1 hs2_pos hs2_lt hcop2
    M 1 hN hb1 (pglAct_one_eq_of_slopeSet hn hs1_lt hs2_lt M hb1 hdenom hslope)

end InverseCoeffsAndLemmaDZero

end Papers.arxiv_2212_13037
