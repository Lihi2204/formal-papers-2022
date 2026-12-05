module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, Hachem Hichri, "Periodic
   expansion of one by Salem numbers", arXiv:2206.06675, https://arxiv.org/abs/2206.06675, DOI:
   https://doi.org/10.1017/etds.2022.66. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_06675.Basic
public import Papers.arxiv_2206_06675.SalemTrace

import Mathlib.Topology.Order.IntermediateValue

/-!
# Well-Posed Sextic Salem Numbers and Explicit Periodic Expansions (Appendix 2)

This module formalizes Appendix 2 of Akiyama and Hichri, *Periodic expansion of one by Salem
numbers* (`arXiv:2206.06675`, lines 1268–1386) under standard Lean axioms:
1. The self-reciprocal sextic polynomial `sexticSalemPoly a b c` (`\ref{Salem of degree6}`), its
   cubic trace polynomial `sexticTracePoly a b c` (`\ref{trace6}`) via Joukowsky--Weil lift
   `Polynomial.weilLiftPoly 1 3`, and the well-posedness predicate `IsWellPosedSexticSalem`.
2. Lemma `\ref{Salem 6 of t3}` (`lemma_salem_6_of_t3`), characterizing well-posed sextic Salem
   numbers $\beta > 1$ via the three linear coefficient inequalities
   $2 - 2b < 2a + c$, $c < 2a$, and $|b + 2| < c - a$, together with minimal polynomial
   identification `minpoly_int_eq_sexticSalemPoly`.
3. Proposition `\ref{epnsion of reggular}` (`proposition_expansion_of_regular_case1`,
   `proposition_expansion_of_regular_case2`, and `proposition_expansion_of_regular`), proving that
   every well-posed sextic Salem number $\beta$ is a Parry number with explicit minimal
   $(1, 10)$-periodic expansion when $2 \le -b < c - a + 2$ and minimal $(1, 12)$-periodic
   expansion when $a - c + 2 < -b \le 1$, plus concrete witnesses in both regimes.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_06675

open Filter Polynomial Set
open scoped BigOperators Topology

section SexticTraceAndWellPosed

/-- The self-reciprocal sextic integer polynomial
$P(x) = x^6 - a x^5 - b x^4 - c x^3 - b x^2 - a x + 1$ (`\ref{Salem of degree6}`). -/
noncomputable def sexticSalemPoly (a b c : ℤ) : ℤ[X] :=
  X ^ 6 - C a * X ^ 5 - C b * X ^ 4 - C c * X ^ 3 - C b * X ^ 2 - C a * X + 1

/-- The cubic trace polynomial $Q(y) = y^3 - a y^2 - (b + 3) y - (c - 2a)$ (`\ref{trace6}`). -/
noncomputable def sexticTracePoly (a b c : ℤ) : ℤ[X] :=
  X ^ 3 - C a * X ^ 2 - C (b + 3) * X - C (c - 2 * a)

/-- `sexticTracePoly a b c` is monic. -/
theorem monic_sexticTracePoly (a b c : ℤ) : (sexticTracePoly a b c).Monic := by
  unfold sexticTracePoly; monicity!

/-- `sexticTracePoly a b c` has degree $3$. -/
theorem natDegree_sexticTracePoly (a b c : ℤ) : (sexticTracePoly a b c).natDegree = 3 := by
  unfold sexticTracePoly; compute_degree!

/-- Joukowsky--Weil lift `Polynomial.weilLiftPoly 1 3` maps `sexticTracePoly a b c` to
`sexticSalemPoly a b c`. -/
theorem weilLiftPoly_sexticTracePoly (a b c : ℤ) :
    Polynomial.weilLiftPoly 1 3 (sexticTracePoly a b c) = sexticSalemPoly a b c := by
  refine Polynomial.eq_of_forall_ne_zero_complex_aeval_eq fun z hz ↦ ?_
  rw [Polynomial.aeval_weilLiftPoly 1 3 (natDegree_sexticTracePoly a b c).le hz,
    Nat.cast_one, one_div]
  simp [sexticTracePoly, sexticSalemPoly, map_ofNat]
  field_simp [hz]; ring

/-- `sexticSalemPoly a b c` is monic. -/
theorem monic_sexticSalemPoly (a b c : ℤ) : (sexticSalemPoly a b c).Monic := by
  rw [← weilLiftPoly_sexticTracePoly]
  exact Polynomial.monic_weilLiftPoly 1 (monic_sexticTracePoly a b c)
    (natDegree_sexticTracePoly a b c)

/-- `sexticSalemPoly a b c` has degree $6$. -/
theorem natDegree_sexticSalemPoly (a b c : ℤ) : (sexticSalemPoly a b c).natDegree = 6 := by
  rw [← weilLiftPoly_sexticTracePoly]
  exact Polynomial.natDegree_weilLiftPoly 1 (monic_sexticTracePoly a b c)
    (natDegree_sexticTracePoly a b c)

/-- `sexticSalemPoly a b c` is a monic $1$-reciprocal polynomial of genus $3$. -/
theorem isQReciprocalPoly_sexticSalemPoly (a b c : ℤ) :
    (sexticSalemPoly a b c).IsQReciprocalPoly 1 3 := by
  rw [← weilLiftPoly_sexticTracePoly]
  exact Polynomial.isQReciprocalPoly_weilLiftPoly 1 (monic_sexticTracePoly a b c)
    (natDegree_sexticTracePoly a b c)

/-- Real-Weil descent $\Delta_{1, 3}$ recovers `sexticTracePoly a b c` from
`sexticSalemPoly a b c`. -/
theorem realWeilDescentPoly_sexticSalemPoly (a b c : ℤ) :
    Polynomial.realWeilDescentPoly 1 3 (sexticSalemPoly a b c) = sexticTracePoly a b c := by
  rw [← weilLiftPoly_sexticTracePoly]
  exact Polynomial.realWeilDescentPoly_weilLiftPoly 1 3 (natDegree_sexticTracePoly a b c).le

/-- Fundamental trace relation $P(x) = x^3 Q(x + x^{-1})$ for $x \neq 0$ in any field $K$. -/
theorem aeval_sexticSalemPoly_eq_mul {K : Type*} [Field K] (a b c : ℤ) {x : K} (hx : x ≠ 0) :
    aeval x (sexticSalemPoly a b c) = x ^ 3 * aeval (x + x⁻¹) (sexticTracePoly a b c) := by
  rw [← weilLiftPoly_sexticTracePoly,
    Polynomial.aeval_weilLiftPoly 1 3 (natDegree_sexticTracePoly a b c).le hx,
    Nat.cast_one, one_div]

/-- A real number $\beta$ is a *well-posed sextic Salem number* if $\beta$ is a Salem number of
degree $6$ whose trace polynomial splits over $\mathbb{R}$ as
$(y - \gamma)(y - \alpha_1)(y - \alpha_2)$ with $-1 < \alpha_1 < 0 < \alpha_2 < 1 < 2 < \gamma$. -/
def IsWellPosedSexticSalem (β : ℝ) : Prop :=
  β.IsSalem ∧ (minpoly ℤ β).natDegree = 6 ∧
    ∃ α₁ α₂ γ : ℝ, -1 < α₁ ∧ α₁ < 0 ∧ 0 < α₂ ∧ α₂ < 1 ∧ 2 < γ ∧
      (salemTracePoly β).map (algebraMap ℤ ℝ) = (X - C γ) * (X - C α₁) * (X - C α₂)

/-- Definitional unfolding of `IsWellPosedSexticSalem`. -/
theorem isWellPosedSexticSalem_def (β : ℝ) :
    IsWellPosedSexticSalem β ↔
      β.IsSalem ∧ (minpoly ℤ β).natDegree = 6 ∧
        ∃ α₁ α₂ γ : ℝ, -1 < α₁ ∧ α₁ < 0 ∧ 0 < α₂ ∧ α₂ < 1 ∧ 2 < γ ∧
          (salemTracePoly β).map (algebraMap ℤ ℝ) = (X - C γ) * (X - C α₁) * (X - C α₂) :=
  Iff.rfl

/-- Characterization of `IsWellPosedSexticSalem`. -/
@[simp, grind =]
theorem isWellPosedSexticSalem_iff {β : ℝ} :
    IsWellPosedSexticSalem β ↔
      β.IsSalem ∧ (minpoly ℤ β).natDegree = 6 ∧
        ∃ α₁ α₂ γ : ℝ, -1 < α₁ ∧ α₁ < 0 ∧ 0 < α₂ ∧ α₂ < 1 ∧ 2 < γ ∧
          (salemTracePoly β).map (algebraMap ℤ ℝ) = (X - C γ) * (X - C α₁) * (X - C α₂) :=
  Iff.rfl

end SexticTraceAndWellPosed

section LemmaSalem6OfT3

private lemma eval_sexticTracePoly_neg_one (a b c : ℤ) :
    (sexticTracePoly a b c).eval (-1) = 2 + a + b - c := by
  simp only [sexticTracePoly, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring

private lemma eval_sexticTracePoly_zero (a b c : ℤ) :
    (sexticTracePoly a b c).eval 0 = 2 * a - c := by
  simp only [sexticTracePoly, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring

private lemma eval_sexticTracePoly_one (a b c : ℤ) :
    (sexticTracePoly a b c).eval 1 = a - b - c - 2 := by
  simp only [sexticTracePoly, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring

private lemma eval_sexticTracePoly_two (a b c : ℤ) :
    (sexticTracePoly a b c).eval 2 = 2 - 2 * a - 2 * b - c := by
  simp only [sexticTracePoly, eval_sub, eval_mul, eval_pow, eval_X, eval_C]; ring

private lemma coeff_intCast_of_ne_zero (n : ℤ) {k : ℕ} (hk : k ≠ 0) :
    (n : ℤ[X]).coeff k = 0 := by
  rw [← C_eq_intCast, coeff_C]; exact ite_eq_right_iff.mpr fun h ↦ (hk h).elim

private lemma minpoly_eq_sexticSalemPoly_of_isSalem_deg6 {β : ℝ} (hβ : β.IsSalem)
    (hdeg6 : (minpoly ℤ β).natDegree = 6) :
    ∃ a b c : ℤ, minpoly ℤ β = sexticSalemPoly a b c := by
  set P := minpoly ℤ β
  have hmon : P.Monic := minpoly.monic hβ.isIntegral
  have hrev : P.reverse = P := minpoly_int_reverse_eq hβ
  refine ⟨-(P.coeff 5), -(P.coeff 4), -(P.coeff 3), ?_⟩
  ext i
  have hcoeff_rev : ∀ k ≤ 6, P.coeff (6 - k) = P.coeff k := fun k hk ↦ by
    have h := congrArg (fun f : ℤ[X] ↦ f.coeff k) hrev
    rwa [coeff_reverse, revAt_le (hdeg6 ▸ hk), hdeg6] at h
  have hc6 : P.coeff 6 = 1 := by rw [← hdeg6]; exact hmon.coeff_natDegree
  have hc0 : P.coeff 0 = 1 := by simpa using (hcoeff_rev 0 (by omega)).symm.trans hc6
  have hc1 : P.coeff 1 = P.coeff 5 := by simpa using (hcoeff_rev 1 (by omega)).symm
  have hc2 : P.coeff 2 = P.coeff 4 := by simpa using (hcoeff_rev 2 (by omega)).symm
  have hq_deg : (sexticSalemPoly (-(P.coeff 5)) (-(P.coeff 4)) (-(P.coeff 3))).natDegree = 6 :=
    natDegree_sexticSalemPoly _ _ _
  rcases Nat.lt_or_ge i 7 with hi | hi
  · interval_cases i <;>
      simp [sexticSalemPoly, coeff_X_pow, coeff_X, coeff_one, coeff_intCast_of_ne_zero,
        hc0, hc1, hc2, hc6]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),
      coeff_eq_zero_of_natDegree_lt (by omega :
        (sexticSalemPoly (-(P.coeff 5)) (-(P.coeff 4)) (-(P.coeff 3))).natDegree < i)]

private lemma sexticTracePoly_real_splits_of_ineq {a b c : ℤ}
    (h1 : 2 - 2 * b < 2 * a + c) (h2 : c < 2 * a) (h3 : |b + 2| < c - a) :
    ∃ α₁ α₂ γ : ℝ, -1 < α₁ ∧ α₁ < 0 ∧ 0 < α₂ ∧ α₂ < 1 ∧ 2 < γ ∧
      (sexticTracePoly a b c).map (algebraMap ℤ ℝ) = (X - C γ) * (X - C α₁) * (X - C α₂) := by
  set QR : ℝ[X] := (sexticTracePoly a b c).map (algebraMap ℤ ℝ)
  have hQR_mon : QR.Monic := (monic_sexticTracePoly a b c).map (algebraMap ℤ ℝ)
  have hQR_deg : QR.natDegree = 3 := by
    rw [(monic_sexticTracePoly a b c).natDegree_map, natDegree_sexticTracePoly]
  have habs := abs_lt.mp h3
  have hev_m1 : QR.eval (-1) < 0 := by
    have h : QR.eval (-1) = ((2 + a + b - c : ℤ) : ℝ) := by
      rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Polynomial.eval_intCast_map,
        Int.cast_neg, Int.cast_one, eval_sexticTracePoly_neg_one, eq_intCast]
    rw [h]; exact Int.cast_lt_zero.mpr (by omega)
  have hev_0 : 0 < QR.eval 0 := by
    have h : QR.eval 0 = ((2 * a - c : ℤ) : ℝ) := by
      rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num, Polynomial.eval_intCast_map,
        Int.cast_zero, eval_sexticTracePoly_zero, eq_intCast]
    rw [h]; exact Int.cast_pos.mpr (by omega)
  have hev_1 : QR.eval 1 < 0 := by
    have h : QR.eval 1 = ((a - b - c - 2 : ℤ) : ℝ) := by
      rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, Polynomial.eval_intCast_map,
        Int.cast_one, eval_sexticTracePoly_one, eq_intCast]
    rw [h]; exact Int.cast_lt_zero.mpr (by omega)
  have hev_2 : QR.eval 2 < 0 := by
    have h : QR.eval 2 = ((2 - 2 * a - 2 * b - c : ℤ) : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, Polynomial.eval_intCast_map,
        Int.cast_ofNat, eval_sexticTracePoly_two, eq_intCast]
    rw [h]; exact Int.cast_lt_zero.mpr (by omega)
  let Mz : ℤ := max 3 (|a| + |b + 3| + |c - 2 * a| + 3)
  let M : ℝ := (Mz : ℝ)
  have hMz3 : 3 ≤ Mz := le_max_left _ _
  have hMz_sum : |a| + |b + 3| + |c - 2 * a| + 3 ≤ Mz := le_max_right _ _
  have hM3 : 3 ≤ M := Int.cast_le.mpr hMz3
  have hev_M : 0 < QR.eval M := by
    have ha : (a : ℝ) ≤ M - 1 := by
      have ha_z : a ≤ Mz - 1 := by
        have := le_abs_self a; have := abs_nonneg (b + 3); have := abs_nonneg (c - 2 * a); omega
      have hcast : (a : ℝ) ≤ ((Mz - 1 : ℤ) : ℝ) := Int.cast_le.mpr ha_z
      push_cast at hcast; exact hcast
    have hb : ((b + 3 : ℤ) : ℝ) ≤ M - 2 := by
      have hb_z : b + 3 ≤ Mz - 2 := by
        have := le_abs_self (b + 3); have := abs_nonneg a; have := abs_nonneg (c - 2 * a); omega
      have hcast : ((b + 3 : ℤ) : ℝ) ≤ ((Mz - 2 : ℤ) : ℝ) := Int.cast_le.mpr hb_z
      rw [Int.cast_sub, Int.cast_ofNat] at hcast; exact hcast
    have hc : ((c - 2 * a : ℤ) : ℝ) ≤ M := by
      have hc_z : c - 2 * a ≤ Mz := by
        have := le_abs_self (c - 2 * a); have := abs_nonneg a; have := abs_nonneg (b + 3); omega
      exact Int.cast_le.mpr hc_z
    have hevM_eq : QR.eval M =
        M ^ 3 - (a : ℝ) * M ^ 2 - ((b + 3 : ℤ) : ℝ) * M - ((c - 2 * a : ℤ) : ℝ) := by
      rw [eval_map, ← aeval_def]
      simp [sexticTracePoly, map_ofNat]
    rw [hevM_eq]
    have hM_pos : 0 < M := by linarith
    have h1' : (a : ℝ) * M ^ 2 ≤ (M - 1) * M ^ 2 := by nlinarith [sq_pos_of_pos hM_pos]
    have h2' : ((b + 3 : ℤ) : ℝ) * M ≤ (M - 2) * M := by nlinarith
    have h3' : 2 * M ≤ M ^ 2 := by nlinarith
    linarith
  obtain ⟨α₁, hα₁_mem, hα₁_root⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0)
    QR.continuous.continuousOn ⟨hev_m1.le, hev_0.le⟩
  obtain ⟨α₂, hα₂_mem, hα₂_root⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    QR.continuous.continuousOn ⟨hev_1.le, hev_0.le⟩
  obtain ⟨γ, hγ_mem, hγ_root⟩ := intermediate_value_Icc (by linarith : (2 : ℝ) ≤ M)
    QR.continuous.continuousOn ⟨hev_2.le, hev_M.le⟩
  dsimp only at hα₁_root hα₂_root hγ_root
  have hα₁_gt : -1 < α₁ := lt_of_le_of_ne hα₁_mem.1 fun h ↦ by rw [h, hα₁_root] at hev_m1; linarith
  have hα₁_lt : α₁ < 0 := lt_of_le_of_ne hα₁_mem.2 fun h ↦ by rw [← h, hα₁_root] at hev_0; linarith
  have hα₂_gt : 0 < α₂ := lt_of_le_of_ne hα₂_mem.1 fun h ↦ by rw [h, hα₂_root] at hev_0; linarith
  have hα₂_lt : α₂ < 1 := lt_of_le_of_ne hα₂_mem.2 fun h ↦ by rw [← h, hα₂_root] at hev_1; linarith
  have hγ_gt : 2 < γ := lt_of_le_of_ne hγ_mem.1 fun h ↦ by rw [h, hγ_root] at hev_2; linarith
  obtain ⟨Q₁, hQ₁⟩ := dvd_iff_isRoot.mpr hα₁_root
  have hQ₁_mon : Q₁.Monic := (monic_X_sub_C α₁).of_mul_monic_left (hQ₁ ▸ hQR_mon)
  have hQ₁_deg : Q₁.natDegree = 2 := by
    have := congrArg natDegree hQ₁
    rw [hQR_deg, (monic_X_sub_C α₁).natDegree_mul' hQ₁_mon.ne_zero, natDegree_X_sub_C] at this
    omega
  have hQ₁_α₂ : Q₁.IsRoot α₂ := by
    have h := congrArg (eval α₂) hQ₁
    rw [hα₂_root, eval_mul, eval_sub, eval_X, eval_C] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr (by linarith))
  obtain ⟨Q₂, hQ₂⟩ := dvd_iff_isRoot.mpr hQ₁_α₂
  have hQ₂_mon : Q₂.Monic := (monic_X_sub_C α₂).of_mul_monic_left (hQ₂ ▸ hQ₁_mon)
  have hQ₂_deg : Q₂.natDegree = 1 := by
    have := congrArg natDegree hQ₂
    rw [hQ₁_deg, (monic_X_sub_C α₂).natDegree_mul' hQ₂_mon.ne_zero, natDegree_X_sub_C] at this
    omega
  have hQ₂_γ : Q₂.IsRoot γ := by
    have h := congrArg (eval γ) (hQ₁.trans (by rw [hQ₂]))
    simp only [hγ_root, eval_mul, eval_sub, eval_X, eval_C] at h
    have h1 := (mul_eq_zero.mp h.symm).resolve_left
      (sub_ne_zero.mpr (ne_of_gt (by linarith : α₁ < γ)))
    exact (mul_eq_zero.mp h1).resolve_left
      (sub_ne_zero.mpr (ne_of_gt (by linarith : α₂ < γ)))
  obtain ⟨Q₃, hQ₃⟩ := dvd_iff_isRoot.mpr hQ₂_γ
  have hQ₃_mon : Q₃.Monic := (monic_X_sub_C γ).of_mul_monic_left (hQ₃ ▸ hQ₂_mon)
  have hQ₃_deg : Q₃.natDegree = 0 := by
    have := congrArg natDegree hQ₃
    rw [hQ₂_deg, (monic_X_sub_C γ).natDegree_mul' hQ₃_mon.ne_zero, natDegree_X_sub_C] at this
    omega
  have hQ₃_one : Q₃ = 1 := by
    rw [eq_C_of_natDegree_eq_zero hQ₃_deg,
      show Q₃.coeff 0 = Q₃.leadingCoeff by rw [leadingCoeff, hQ₃_deg], hQ₃_mon, map_one]
  refine ⟨α₁, α₂, γ, hα₁_gt, hα₁_lt, hα₂_gt, hα₂_lt, hγ_gt, ?_⟩
  rw [hQ₁, hQ₂, hQ₃, hQ₃_one, mul_one]; ring

private lemma irreducible_sexticTracePoly_int {a b c : ℤ}
    (h1 : 2 - 2 * b < 2 * a + c) (h2 : c < 2 * a) (h3 : |b + 2| < c - a) :
    Irreducible (sexticTracePoly a b c) := by
  obtain ⟨α₁, α₂, γ, hα₁_gt, hα₁_lt, hα₂_gt, hα₂_lt, hγ_gt, hsplit⟩ :=
    sexticTracePoly_real_splits_of_ineq h1 h2 h3
  set Q := sexticTracePoly a b c
  have hQ_mon : Q.Monic := monic_sexticTracePoly a b c
  have hQ_deg : Q.natDegree = 3 := natDegree_sexticTracePoly a b c
  suffices hmon_fac : ∀ u v : ℤ[X], u.Monic → v.Monic → Q = u * v → u = 1 ∨ v = 1 by
    refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun u v huv ↦ ?_⟩
    have hlead : u.leadingCoeff * v.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← huv, hQ_mon.leadingCoeff]
    rcases Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr ⟨v.leadingCoeff, hlead.symm⟩) with h1u | hm1u
    · have hv1 : v.leadingCoeff = 1 := by rw [h1u, one_mul] at hlead; exact hlead
      rcases hmon_fac u v h1u hv1 huv with rfl | rfl
      · exact Or.inl isUnit_one
      · exact Or.inr isUnit_one
    · have hvm1 : v.leadingCoeff = -1 := by nlinarith
      have hmu : (-u).Monic := by rw [Monic, leadingCoeff_neg, hm1u, neg_neg]
      have hmv : (-v).Monic := by rw [Monic, leadingCoeff_neg, hvm1, neg_neg]
      rcases hmon_fac (-u) (-v) hmu hmv (by rw [neg_mul_neg]; exact huv) with h1' | h2'
      · left; have : u = -1 := neg_eq_iff_eq_neg.mp h1'; rw [this]; exact isUnit_neg_one
      · right; have : v = -1 := neg_eq_iff_eq_neg.mp h2'; rw [this]; exact isUnit_neg_one
  intro u v hu_mon hv_mon huv
  have hdeg_sum : u.natDegree + v.natDegree = 3 := by
    rw [← hQ_deg, huv, hu_mon.natDegree_mul hv_mon]
  rcases eq_or_ne u.natDegree 0 with hu0 | hu_ne0
  · exact Or.inl (by
      rw [eq_C_of_natDegree_eq_zero hu0, show u.coeff 0 = u.leadingCoeff by rw [leadingCoeff, hu0],
        hu_mon, map_one])
  rcases eq_or_ne v.natDegree 0 with hv0 | hv_ne0
  · exact Or.inr (by
      rw [eq_C_of_natDegree_eq_zero hv0, show v.coeff 0 = v.leadingCoeff by rw [leadingCoeff, hv0],
        hv_mon, map_one])
  exfalso
  have hlin_quad : ∀ f g : ℤ[X], f.Monic → g.Monic → f.natDegree = 1 → g.natDegree = 2 →
      Q = f * g → False := by
    intro f g hf_mon hg_mon hf_deg hg_deg hfg
    set n : ℤ := -(f.coeff 0)
    have hf_eq : f = X - C n := by
      ext i
      rcases Nat.lt_or_ge i 2 with hi | hi
      · interval_cases i
        · simp [n]
        · have hc1 : f.coeff 1 = 1 := by rw [← hf_deg]; exact hf_mon.coeff_natDegree
          simp only [coeff_sub, coeff_X, coeff_C, hc1]; norm_num
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i),
          coeff_eq_zero_of_natDegree_lt (by
            have : (X - C n : ℤ[X]).natDegree = 1 := natDegree_X_sub_C n; omega)]
    have hmap := congrArg (Polynomial.map (algebraMap ℤ ℝ)) hfg
    rw [Polynomial.map_mul, hsplit, hf_eq, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, eq_intCast] at hmap
    have hev_n : ((n : ℝ) - γ) * ((n : ℝ) - α₁) * ((n : ℝ) - α₂) = 0 := by
      have h0 := congrArg (eval (n : ℝ)) hmap
      simpa using h0
    have hn_ne_α₁ : (n : ℝ) ≠ α₁ := fun h ↦ by
      have : (-1 : ℤ) < n := Int.cast_lt.mp (by push_cast; exact h ▸ hα₁_gt)
      have : n < 0 := Int.cast_lt.mp (by push_cast; exact h ▸ hα₁_lt); omega
    have hn_ne_α₂ : (n : ℝ) ≠ α₂ := fun h ↦ by
      have : (0 : ℤ) < n := Int.cast_lt.mp (by push_cast; exact h ▸ hα₂_gt)
      have : n < 1 := Int.cast_lt.mp (by push_cast; exact h ▸ hα₂_lt); omega
    have hn_eq_γ : (n : ℝ) = γ := by
      rcases mul_eq_zero.mp hev_n with h12 | h3'
      · rcases mul_eq_zero.mp h12 with h1' | h2'
        · exact sub_eq_zero.mp h1'
        · exact (hn_ne_α₁ (sub_eq_zero.mp h2')).elim
      · exact (hn_ne_α₂ (sub_eq_zero.mp h3')).elim
    rw [hn_eq_γ, mul_assoc] at hmap
    have hg_map : g.map (algebraMap ℤ ℝ) = (X - C α₁) * (X - C α₂) :=
      mul_left_cancel₀ (X_sub_C_ne_zero γ) hmap.symm
    have hg0 := congrArg (eval 0) hg_map
    simp only [eval_map, eval₂_at_zero, eq_intCast, eval_mul, eval_sub, eval_X, eval_C,
      zero_sub, neg_mul_neg] at hg0
    have hprod_neg : α₁ * α₂ < 0 := mul_neg_of_neg_of_pos hα₁_lt hα₂_gt
    have hprod_gt : -1 < α₁ * α₂ := by nlinarith
    have : g.coeff 0 < 0 := Int.cast_lt_zero.mp (hg0 ▸ hprod_neg)
    have : (-1 : ℤ) < g.coeff 0 := Int.cast_lt.mp (by push_cast; exact hg0 ▸ hprod_gt)
    omega
  have hcases : (u.natDegree = 1 ∧ v.natDegree = 2) ∨ (u.natDegree = 2 ∧ v.natDegree = 1) := by
    omega
  rcases hcases with ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩
  · exact hlin_quad u v hu_mon hv_mon hu1 hv2 huv
  · exact hlin_quad v u hv_mon hu_mon hv1 hu2 (huv.trans (mul_comm u v))

private lemma eval_one_reverse_complex (p : ℂ[X]) : p.reverse.eval 1 = p.eval 1 := by
  have hrev_le : p.reverse.natDegree ≤ p.natDegree := by
    rw [reverse]; exact natDegree_reflect_le.trans (by simp)
  rw [eval_eq_sum_range, eval_eq_sum_range]
  have hsum_sub : ∑ i ∈ Finset.range (p.reverse.natDegree + 1), p.reverse.coeff i * (1 : ℂ) ^ i =
      ∑ i ∈ Finset.range (p.natDegree + 1), p.reverse.coeff i * (1 : ℂ) ^ i :=
    Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hrev_le 1)) fun _ _ hi ↦ by
      rw [coeff_eq_zero_of_natDegree_lt (not_lt.mp (Finset.mem_range.not.mp hi)), zero_mul]
  rw [hsum_sub]; simp only [one_pow, mul_one, coeff_reverse]
  have hcongr : ∑ x ∈ Finset.range (p.natDegree + 1), p.coeff (revAt p.natDegree x) =
      ∑ x ∈ Finset.range (p.natDegree + 1), p.coeff (p.natDegree + 1 - 1 - x) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [revAt_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; rfl
  rw [hcongr, Finset.sum_range_reflect]

private lemma norm_multiset_prod_complex (S : Multiset ℂ) : ‖S.prod‖ = (S.map norm).prod :=
  Multiset.induction_on S (by simp) fun a s ih ↦ by simp [ih]

private lemma roots_list_prod_X_sub_C_complex :
    ∀ L : List ℂ, (L.map fun r ↦ X - C r).prod.roots = ↑L
  | [] => by simp
  | r :: rs => by
    have hne : (rs.map fun a ↦ X - C a).prod ≠ 0 :=
      List.prod_ne_zero (by simp [X_sub_C_ne_zero])
    rw [List.map_cons, List.prod_cons, roots_mul (mul_ne_zero (X_sub_C_ne_zero r) hne),
      roots_X_sub_C, roots_list_prod_X_sub_C_complex rs]
    rfl

private lemma irreducible_sexticSalemPoly_int {a b c : ℤ}
    (h1 : 2 - 2 * b < 2 * a + c) (h2 : c < 2 * a) (h3 : |b + 2| < c - a) :
    Irreducible (sexticSalemPoly a b c) := by
  obtain ⟨α₁, α₂, γ, hα₁_gt, hα₁_lt, hα₂_gt, hα₂_lt, hγ_gt, hsplit⟩ :=
    sexticTracePoly_real_splits_of_ineq h1 h2 h3
  have hQ_irr : Irreducible (sexticTracePoly a b c) := irreducible_sexticTracePoly_int h1 h2 h3
  have habs := abs_lt.mp h3
  set P := sexticSalemPoly a b c
  have hP_mon : P.Monic := monic_sexticSalemPoly a b c
  have hP_deg : P.natDegree = 6 := natDegree_sexticSalemPoly a b c
  have hP0 : P.coeff 0 = 1 := by simp [P, sexticSalemPoly]
  have hdisc_pos : 0 < γ ^ 2 - 4 := by nlinarith
  let β₀ : ℝ := (γ + Real.sqrt (γ ^ 2 - 4)) / 2
  have hβ₀_gt1 : 1 < β₀ := by
    have : 0 < Real.sqrt (γ ^ 2 - 4) := Real.sqrt_pos.mpr hdisc_pos
    dsimp [β₀]; linarith
  have hβ₀_pos : 0 < β₀ := zero_lt_one.trans hβ₀_gt1
  have hβ₀_inv_lt1 : β₀⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ₀_gt1
  have hβ₀_sum : β₀ + β₀⁻¹ = γ := by
    have hsq : Real.sqrt (γ ^ 2 - 4) ^ 2 = γ ^ 2 - 4 := Real.sq_sqrt hdisc_pos.le
    have hquad : β₀ ^ 2 - γ * β₀ + 1 = 0 := by dsimp [β₀]; linear_combination hsq / 4
    field_simp [hβ₀_pos.ne']; linarith
  let s₁ : ℝ := Real.sqrt (1 - (α₁ / 2) ^ 2)
  let s₂ : ℝ := Real.sqrt (1 - (α₂ / 2) ^ 2)
  have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr (by nlinarith)
  have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr (by nlinarith)
  let ζ₁ : ℂ := ⟨α₁ / 2, s₁⟩
  let ζ₂ : ℂ := ⟨α₂ / 2, s₂⟩
  have hζ₁_normSq : Complex.normSq ζ₁ = 1 := by
    have hsq : s₁ ^ 2 = 1 - (α₁ / 2) ^ 2 := Real.sq_sqrt (by nlinarith)
    rw [Complex.normSq_apply]; dsimp [ζ₁]; linarith
  have hζ₂_normSq : Complex.normSq ζ₂ = 1 := by
    have hsq : s₂ ^ 2 = 1 - (α₂ / 2) ^ 2 := Real.sq_sqrt (by nlinarith)
    rw [Complex.normSq_apply]; dsimp [ζ₂]; linarith
  have hζ₁_norm : ‖ζ₁‖ = 1 := by
    have h := Complex.normSq_eq_norm_sq ζ₁; rw [hζ₁_normSq] at h; nlinarith [norm_nonneg ζ₁]
  have hζ₂_norm : ‖ζ₂‖ = 1 := by
    have h := Complex.normSq_eq_norm_sq ζ₂; rw [hζ₂_normSq] at h; nlinarith [norm_nonneg ζ₂]
  have hP_fac_C : P.map (algebraMap ℤ ℂ) =
      (X - C (β₀ : ℂ)) * (X - C ((β₀ : ℂ)⁻¹)) *
        ((X - C ζ₁) * (X - C (starRingEnd ℂ ζ₁))) *
        ((X - C ζ₂) * (X - C (starRingEnd ℂ ζ₂))) := by
    refine eq_of_infinite_eval_eq _ _
      ((Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono fun z hz ↦ ?_)
    simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hz
    rw [Set.mem_ofPred_eq]
    rw [eval_map, ← aeval_def, aeval_sexticSalemPoly_eq_mul a b c hz]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    have hQ_C : aeval (z + z⁻¹) (sexticTracePoly a b c) =
        (z + z⁻¹ - (γ : ℂ)) * (z + z⁻¹ - (α₁ : ℂ)) * (z + z⁻¹ - (α₂ : ℂ)) := by
      have h1 := congrArg (eval (z + z⁻¹))
        (congrArg (Polynomial.map (algebraMap ℝ ℂ)) hsplit)
      rw [eval_map, eval₂_map] at h1
      have hcomp : (algebraMap ℝ ℂ).comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ :=
        RingHom.ext fun n ↦ by simp
      rw [hcomp, ← aeval_def] at h1
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        eval_mul, eval_sub, eval_X, eval_C] at h1
      exact h1
    rw [hQ_C]
    have hqγ : z * (z + z⁻¹ - (γ : ℂ)) = (z - (β₀ : ℂ)) * (z - (β₀ : ℂ)⁻¹) := by
      have hsum_C : (β₀ : ℂ) + (β₀ : ℂ)⁻¹ = (γ : ℂ) := by exact_mod_cast hβ₀_sum
      have hprod_C : (β₀ : ℂ) * (β₀ : ℂ)⁻¹ = 1 := by exact_mod_cast mul_inv_cancel₀ hβ₀_pos.ne'
      rw [mul_sub, mul_add, mul_inv_cancel₀ hz]; linear_combination z * hsum_C - hprod_C
    have hqα₁ : z * (z + z⁻¹ - (α₁ : ℂ)) = (z - ζ₁) * (z - starRingEnd ℂ ζ₁) := by
      have hsum_C : ζ₁ + starRingEnd ℂ ζ₁ = (α₁ : ℂ) := by apply Complex.ext <;> simp [ζ₁]
      have hprod_C : ζ₁ * starRingEnd ℂ ζ₁ = 1 := by
        rw [Complex.mul_conj, hζ₁_normSq, Complex.ofReal_one]
      rw [mul_sub, mul_add, mul_inv_cancel₀ hz]; linear_combination z * hsum_C - hprod_C
    have hqα₂ : z * (z + z⁻¹ - (α₂ : ℂ)) = (z - ζ₂) * (z - starRingEnd ℂ ζ₂) := by
      have hsum_C : ζ₂ + starRingEnd ℂ ζ₂ = (α₂ : ℂ) := by apply Complex.ext <;> simp [ζ₂]
      have hprod_C : ζ₂ * starRingEnd ℂ ζ₂ = 1 := by
        rw [Complex.mul_conj, hζ₂_normSq, Complex.ofReal_one]
      rw [mul_sub, mul_add, mul_inv_cancel₀ hz]; linear_combination z * hsum_C - hprod_C
    calc z ^ 3 * ((z + z⁻¹ - (γ : ℂ)) * (z + z⁻¹ - (α₁ : ℂ)) * (z + z⁻¹ - (α₂ : ℂ)))
        = (z * (z + z⁻¹ - (γ : ℂ))) * (z * (z + z⁻¹ - (α₁ : ℂ))) *
            (z * (z + z⁻¹ - (α₂ : ℂ))) := by ring
      _ = (z - (β₀ : ℂ)) * (z - (β₀ : ℂ)⁻¹) *
            ((z - ζ₁) * (z - starRingEnd ℂ ζ₁)) *
            ((z - ζ₂) * (z - starRingEnd ℂ ζ₂)) := by rw [hqγ, hqα₁, hqα₂]
  let rootList : List ℂ :=
    [(β₀ : ℂ), (β₀ : ℂ)⁻¹, ζ₁, starRingEnd ℂ ζ₁, ζ₂, starRingEnd ℂ ζ₂]
  have hP_roots : (P.map (algebraMap ℤ ℂ)).roots = ↑rootList := by
    have hprod_eq : (rootList.map fun r ↦ X - C r).prod = P.map (algebraMap ℤ ℂ) := by
      simp only [rootList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        hP_fac_C]; ring
    rw [← hprod_eq, roots_list_prod_X_sub_C_complex]
  have hP_nodup : (P.map (algebraMap ℤ ℂ)).roots.Nodup := by
    rw [hP_roots, Multiset.coe_nodup]
    simp only [rootList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      intro h <;> have hre := congrArg Complex.re h <;> have him := congrArg Complex.im h <;>
      simp [ζ₁, ζ₂] at hre him <;> linarith
  suffices hmon_fac : ∀ F G : ℤ[X], F.Monic → G.Monic → P = F * G → F = 1 ∨ G = 1 by
    refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun F G hFG ↦ ?_⟩
    have hlead : F.leadingCoeff * G.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hFG, hP_mon.leadingCoeff]
    rcases Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr ⟨G.leadingCoeff, hlead.symm⟩) with h1F | hm1F
    · have hG1 : G.leadingCoeff = 1 := by rw [h1F, one_mul] at hlead; exact hlead
      rcases hmon_fac F G h1F hG1 hFG with rfl | rfl
      · exact Or.inl isUnit_one
      · exact Or.inr isUnit_one
    · have hGm1 : G.leadingCoeff = -1 := by nlinarith
      have hmF : (-F).Monic := by rw [Monic, leadingCoeff_neg, hm1F, neg_neg]
      have hmG : (-G).Monic := by rw [Monic, leadingCoeff_neg, hGm1, neg_neg]
      rcases hmon_fac (-F) (-G) hmF hmG (by rw [neg_mul_neg]; exact hFG) with h1' | h2'
      · left; have : F = -1 := neg_eq_iff_eq_neg.mp h1'; rw [this]; exact isUnit_neg_one
      · right; have : G = -1 := neg_eq_iff_eq_neg.mp h2'; rw [this]; exact isUnit_neg_one
  intro F G hF_mon hG_mon hFG
  rcases eq_or_ne F.natDegree 0 with hF0 | hF_ne0
  · exact Or.inl (by
      rw [eq_C_of_natDegree_eq_zero hF0, show F.coeff 0 = F.leadingCoeff by rw [leadingCoeff, hF0],
        hF_mon, map_one])
  rcases eq_or_ne G.natDegree 0 with hG0 | hG_ne0
  · exact Or.inr (by
      rw [eq_C_of_natDegree_eq_zero hG0, show G.coeff 0 = G.leadingCoeff by rw [leadingCoeff, hG0],
        hG_mon, map_one])
  exfalso
  have hdeg_sum : F.natDegree + G.natDegree = 6 := by
    rw [← hP_deg, hFG, hF_mon.natDegree_mul hG_mon]
  set FC := F.map (algebraMap ℤ ℂ)
  have hFC_mon : FC.Monic := hF_mon.map (algebraMap ℤ ℂ)
  have hFC_dvd : FC ∣ P.map (algebraMap ℤ ℂ) := by
    rw [hFG, Polynomial.map_mul]; exact dvd_mul_right _ _
  have hRF_le : FC.roots ≤ (P.map (algebraMap ℤ ℂ)).roots :=
    roots.le_of_dvd (hP_mon.map (algebraMap ℤ ℂ)).ne_zero hFC_dvd
  have hRF_nodup : FC.roots.Nodup := Multiset.nodup_of_le hRF_le hP_nodup
  have hRF_card : FC.roots.card = F.natDegree := by
    rw [← (IsAlgClosed.splits FC).natDegree_eq_card_roots, hF_mon.natDegree_map]
  have hRF_mem_P : ∀ z ∈ FC.roots, z ∈ rootList := fun z hz ↦ by
    have hmem := Multiset.mem_of_le hRF_le hz
    rwa [hP_roots, Multiset.mem_coe] at hmem
  have hF0_unit : F.coeff 0 * G.coeff 0 = 1 := by
    have h0 := congrArg (fun p : ℤ[X] ↦ p.coeff 0) hFG
    rw [Polynomial.mul_coeff_zero, hP0] at h0; exact h0.symm
  have hFC_prod : FC = (FC.roots.map fun z ↦ X - C z).prod :=
    (IsAlgClosed.splits FC).eq_prod_roots_of_monic hFC_mon
  have hnorm_prod : (FC.roots.map fun z ↦ ‖z‖).prod = 1 := by
    have hev0 := congrArg (eval 0) hFC_prod
    have hFC_eval0 : FC.eval 0 = ((F.coeff 0 : ℤ) : ℂ) := by
      rw [eval_map, eval₂_at_zero, eq_intCast]
    rw [hFC_eval0] at hev0
    simp only [eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub, eval_X,
      eval_C, zero_sub] at hev0
    have hnorm := congrArg (fun w : ℂ ↦ ‖w‖) hev0
    rw [norm_multiset_prod_complex, Multiset.map_map] at hnorm
    simp only [Function.comp_def, norm_neg, Complex.norm_intCast] at hnorm
    rcases Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr ⟨G.coeff 0, hF0_unit.symm⟩) with h1 | hm1
    · rw [h1, Int.cast_one, abs_one] at hnorm; exact hnorm.symm
    · rw [hm1, Int.cast_neg, Int.cast_one, abs_neg, abs_one] at hnorm; exact hnorm.symm
  have hnorm_unit_other : ∀ z ∈ rootList, z ≠ (β₀ : ℂ) → z ≠ (β₀ : ℂ)⁻¹ → ‖z‖ = 1 := by
    intro z hz hzb hzbi
    simp only [rootList, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hzb rfl).elim
    · exact (hzbi rfl).elim
    · exact hζ₁_norm
    · rw [RingHomIsometric.norm_map]; exact hζ₁_norm
    · exact hζ₂_norm
    · rw [RingHomIsometric.norm_map]; exact hζ₂_norm
  have hβ_iff : (β₀ : ℂ) ∈ FC.roots ↔ (β₀ : ℂ)⁻¹ ∈ FC.roots := by
    have herase_norm : ∀ S : Multiset ℂ, (∀ z ∈ S, z ≠ (β₀ : ℂ) → z ≠ (β₀ : ℂ)⁻¹ → ‖z‖ = 1) →
        (β₀ : ℂ) ∉ S → (β₀ : ℂ)⁻¹ ∉ S → (S.map fun z ↦ ‖z‖).prod = 1 := fun S hS hb hbi ↦
      Multiset.prod_eq_one fun r hr ↦ by
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr
        exact hS z hz (fun h ↦ hb (h ▸ hz)) (fun h ↦ hbi (h ▸ hz))
    constructor
    · intro hb; by_contra hbi
      have hcons := (Multiset.cons_erase hb).symm
      have hprod1 : ((FC.roots.erase (β₀ : ℂ)).map fun z ↦ ‖z‖).prod = 1 :=
        herase_norm _ (fun z hz ↦ hnorm_unit_other z (hRF_mem_P z (Multiset.mem_of_mem_erase hz)))
          (fun h ↦ (Multiset.nodup_cons.mp (hcons ▸ hRF_nodup)).1 h)
          (fun h ↦ hbi (Multiset.mem_of_mem_erase h))
      rw [hcons, Multiset.map_cons, Multiset.prod_cons, hprod1, mul_one,
        Complex.norm_of_nonneg hβ₀_pos.le] at hnorm_prod; linarith
    · intro hbi; by_contra hb
      have hcons := (Multiset.cons_erase hbi).symm
      have hprod1 : ((FC.roots.erase ((β₀ : ℂ)⁻¹)).map fun z ↦ ‖z‖).prod = 1 :=
        herase_norm _ (fun z hz ↦ hnorm_unit_other z (hRF_mem_P z (Multiset.mem_of_mem_erase hz)))
          (fun h ↦ hb (Multiset.mem_of_mem_erase h))
          (fun h ↦ (Multiset.nodup_cons.mp (hcons ▸ hRF_nodup)).1 h)
      rw [hcons, Multiset.map_cons, Multiset.prod_cons, hprod1, mul_one,
        norm_inv, Complex.norm_of_nonneg hβ₀_pos.le] at hnorm_prod; linarith
  have hinv_mem : ∀ z ∈ FC.roots, z⁻¹ ∈ FC.roots := by
    intro z hz
    by_cases hzb : z = (β₀ : ℂ)
    · rw [hzb]; exact hβ_iff.mp (hzb ▸ hz)
    · by_cases hzbi : z = (β₀ : ℂ)⁻¹
      · rw [hzbi, inv_inv]; exact hβ_iff.mpr (hzbi ▸ hz)
      · have hn1 := hnorm_unit_other z (hRF_mem_P z hz) hzb hzbi
        have hns1 : Complex.normSq z = 1 := by
          rw [Complex.normSq_eq_norm_sq, hn1, one_pow]
        have hinv_conj : z⁻¹ = starRingEnd ℂ z := by rw [Complex.inv_def, hns1]; simp
        rw [hinv_conj, mem_roots hFC_mon.ne_zero, IsRoot.def, eval_map, ← aeval_def]
        have hz_aeval : aeval z F = 0 := by
          have h := (mem_roots hFC_mon.ne_zero).mp hz
          rwa [IsRoot.def, eval_map, ← aeval_def] at h
        have hconj := congrArg (starRingEnd ℂ) hz_aeval
        rw [map_zero, aeval_def, eval₂_eq_sum_range, map_sum] at hconj
        simpa [aeval_def, eval₂_eq_sum_range] using hconj
  have hFC_rev_eq : FC.reverse = FC := by
    have hFC_natDeg : FC.natDegree = F.natDegree := hF_mon.natDegree_map (algebraMap ℤ ℂ)
    have hFC_coeff0 : FC.coeff 0 ≠ 0 := by
      have h0 : F.coeff 0 ≠ 0 := left_ne_zero_of_mul (hF0_unit.symm ▸ one_ne_zero)
      simpa [FC] using h0
    have hFC_rev_le : FC.reverse.natDegree ≤ FC.natDegree := by
      rw [reverse]; exact natDegree_reflect_le.trans (by simp)
    have hFC_rev_top : FC.reverse.coeff FC.natDegree = FC.coeff 0 := by
      rw [coeff_reverse, revAt_le le_rfl, Nat.sub_self]
    have hFC_rev_deg : FC.reverse.natDegree = F.natDegree := by
      rw [← hFC_natDeg]
      exact le_antisymm hFC_rev_le (le_natDegree_of_ne_zero (hFC_rev_top.symm ▸ hFC_coeff0))
    have hFC_rev_mon_base : FC.reverse.leadingCoeff = FC.coeff 0 := by
      rw [leadingCoeff, hFC_rev_deg, ← hFC_natDeg, hFC_rev_top]
    have hFC_rev_ne : FC.reverse ≠ 0 := mt reverse_eq_zero.mp hFC_mon.ne_zero
    have hFC_rev_splits : FC.reverse.Splits := IsAlgClosed.splits _
    have hFC_rev_roots : FC.roots.map (·⁻¹) = FC.reverse.roots := by
      refine Multiset.eq_of_le_of_card_le ?_ ?_
      · refine (Multiset.le_iff_subset (hRF_nodup.map inv_injective)).mpr fun w hw ↦ ?_
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
        have hz0 : z ≠ 0 := fun h ↦ by
          have h0 := (mem_roots hFC_mon.ne_zero).mp hz
          rw [IsRoot.def, h, eval, eval₂_at_zero] at h0; exact hFC_coeff0 h0
        rw [mem_roots hFC_rev_ne, IsRoot.def, reverse]
        have hz_root : FC.eval z = 0 := (mem_roots hFC_mon.ne_zero).mp hz
        let : Invertible z := invertibleOfNonzero hz0
        have hrefl := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) z FC.natDegree FC le_rfl
        rw [invOf_eq_inv, eval₂_id, eval₂_id, hz_root] at hrefl
        exact (mul_eq_zero.mp hrefl).resolve_right (pow_ne_zero _ hz0)
      · rw [← hFC_rev_splits.natDegree_eq_card_roots, hFC_rev_deg, Multiset.card_map, hRF_card]
    have hmap_inv : FC.roots.map (·⁻¹) = FC.roots := by
      refine Multiset.eq_of_le_of_card_le ?_ (by simp)
      refine (Multiset.le_iff_subset (hRF_nodup.map inv_injective)).mpr fun w hw ↦ ?_
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw; exact hinv_mem z hz
    have hFC_rev_eq_smul : FC.reverse = C (FC.coeff 0) * FC := by
      rw [hFC_rev_splits.eq_prod_roots, hFC_rev_mon_base, ← hFC_rev_roots, hmap_inv, ← hFC_prod]
    have heval1 := congrArg (eval 1) hFC_rev_eq_smul
    rw [eval_one_reverse_complex FC, eval_mul, eval_C] at heval1
    have h1_ne : FC.eval 1 ≠ 0 := by
      intro h1_0
      have hP1 : (P.map (algebraMap ℤ ℂ)).eval 1 = 0 := by
        rw [hFG, Polynomial.map_mul, eval_mul, h1_0, zero_mul]
      rw [hP_fac_C] at hP1
      simp only [eval_mul, eval_sub, eval_X, eval_C] at hP1
      rcases mul_eq_zero.mp hP1 with h12 | h34
      · rcases mul_eq_zero.mp h12 with h1' | h2'
        · rcases mul_eq_zero.mp h1' with hb | hbi
          · have : (1 : ℝ) = β₀ := Complex.ofReal_injective (sub_eq_zero.mp hb)
            linarith
          · have hbi' : (1 : ℂ) = (β₀ : ℂ)⁻¹ := sub_eq_zero.mp hbi
            have : (1 : ℝ) = β₀⁻¹ := Complex.ofReal_injective (by simpa using hbi')
            linarith
        · rcases mul_eq_zero.mp h2' with hz1 | hz1c
          · have him := congrArg Complex.im (sub_eq_zero.mp hz1); simp [ζ₁] at him; linarith
          · have him := congrArg Complex.im (sub_eq_zero.mp hz1c); simp [ζ₁] at him; linarith
      · rcases mul_eq_zero.mp h34 with hz2 | hz2c
        · have him := congrArg Complex.im (sub_eq_zero.mp hz2); simp [ζ₂] at him; linarith
        · have him := congrArg Complex.im (sub_eq_zero.mp hz2c); simp [ζ₂] at him; linarith
    have hc0_eq1 : FC.coeff 0 = 1 :=
      (mul_right_cancel₀ h1_ne ((one_mul (FC.eval 1)).trans heval1)).symm
    rw [hFC_rev_eq_smul, hc0_eq1, map_one, one_mul]
  have hF_rev_eq : F.reverse = F := by
    apply Polynomial.map_injective (algebraMap ℤ ℂ) (algebraMap ℤ ℂ).injective_int
    have hrev_map : (F.reverse).map (algebraMap ℤ ℂ) = FC.reverse := by
      ext i; rw [coeff_map, coeff_reverse, coeff_reverse, coeff_map, hF_mon.natDegree_map]
    rw [hrev_map, hFC_rev_eq]
  have hF_even : Even F.natDegree := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have hrev_le : F.reverse.natDegree ≤ F.natDegree := by
      rw [reverse]; exact natDegree_reflect_le.trans (by simp)
    have hneg1 : (F.reverse).eval (-1) = (-1 : ℤ) ^ F.natDegree * F.eval (-1) := by
      rw [eval_eq_sum_range, eval_eq_sum_range]
      have hsum_sub :
          ∑ i ∈ Finset.range (F.reverse.natDegree + 1), F.reverse.coeff i * (-1 : ℤ) ^ i =
            ∑ i ∈ Finset.range (F.natDegree + 1), F.reverse.coeff i * (-1 : ℤ) ^ i :=
        Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hrev_le 1)) fun _ _ hi ↦ by
          rw [coeff_eq_zero_of_natDegree_lt (not_lt.mp (Finset.mem_range.not.mp hi)), zero_mul]
      rw [hsum_sub, Finset.mul_sum]
      have hcongr : ∑ x ∈ Finset.range (F.natDegree + 1), F.reverse.coeff x * (-1 : ℤ) ^ x =
          ∑ x ∈ Finset.range (F.natDegree + 1),
            (-1 : ℤ) ^ F.natDegree *
              (F.coeff (F.natDegree + 1 - 1 - x) * (-1 : ℤ) ^ (F.natDegree + 1 - 1 - x)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ F.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [coeff_reverse, revAt_le hk_le, Nat.add_sub_add_right]
        have hpow : (-1 : ℤ) ^ F.natDegree * (-1 : ℤ) ^ (F.natDegree - k) = (-1 : ℤ) ^ k := by
          rw [← pow_add, show F.natDegree + (F.natDegree - k) = 2 * (F.natDegree - k) + k by omega,
            pow_add, pow_mul]; norm_num
        calc F.coeff (F.natDegree - k) * (-1 : ℤ) ^ k
            = F.coeff (F.natDegree - k) *
                ((-1 : ℤ) ^ F.natDegree * (-1 : ℤ) ^ (F.natDegree - k)) := by rw [hpow]
          _ = (-1 : ℤ) ^ F.natDegree *
                (F.coeff (F.natDegree - k) * (-1 : ℤ) ^ (F.natDegree - k)) := by ring
      rw [hcongr]
      exact Finset.sum_range_reflect
        (fun k ↦ (-1 : ℤ) ^ F.natDegree * (F.coeff k * (-1 : ℤ) ^ k)) (F.natDegree + 1)
    rw [hF_rev_eq, hodd.neg_one_pow] at hneg1
    have hFm1 : F.eval (-1) = 0 := by linarith
    have hPm1 : P.eval (-1) = 0 := by rw [hFG, eval_mul, hFm1, zero_mul]
    have hPm1_val : P.eval (-1) = 2 + 2 * a - 2 * b + c := by
      simp only [P, sexticSalemPoly, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C,
        eval_one]; ring
    omega
  obtain ⟨m, hm⟩ := hF_even
  have hm_eq : F.natDegree = 2 * m := by omega
  rw [hm_eq] at hdeg_sum
  have hF_rec : F.IsQReciprocalPoly 1 m := by
    rw [isQReciprocalPoly_iff_coeff]
    refine ⟨hF_mon, hm_eq, fun i hi ↦ ?_⟩
    simp only [one_pow, mul_one, one_mul]
    have hc := congrArg (fun p : ℤ[X] ↦ p.coeff i) hF_rev_eq
    rw [coeff_reverse, revAt_le (hm_eq ▸ hi), hm_eq] at hc; exact hc.symm
  set h₁ := Polynomial.realWeilDescentPoly 1 m F
  have hh₁_mon : h₁.Monic := Polynomial.monic_realWeilDescentPoly zero_lt_one hF_rec
  have hh₁_deg : h₁.natDegree = m := Polynomial.natDegree_realWeilDescentPoly zero_lt_one hF_rec
  have hh₁_dvd : h₁ ∣ sexticTracePoly a b c := by
    rw [Polynomial.dvd_iff_weilLiftPoly_dvd zero_lt_one hh₁_mon (monic_sexticTracePoly a b c)
      hh₁_deg (natDegree_sexticTracePoly a b c),
      Polynomial.weilLiftPoly_realWeilDescentPoly zero_lt_one hF_rec, weilLiftPoly_sexticTracePoly]
    exact ⟨G, hFG⟩
  rcases hQ_irr.dvd_iff.mp hh₁_dvd with hunit | ⟨u, hu⟩
  · have := natDegree_eq_zero_of_isUnit hunit; omega
  · have hdeg_u := congrArg natDegree hu
    rw [natDegree_mul (monic_sexticTracePoly a b c).ne_zero u.ne_zero,
      natDegree_sexticTracePoly, hh₁_deg] at hdeg_u
    omega

/-- When $\beta > 1$ is a root of `sexticSalemPoly a b c` with $2 - 2b < 2a + c$, $c < 2a$, and
$|b + 2| < c - a$, the integer minimal polynomial of $\beta$ is `sexticSalemPoly a b c`. -/
theorem minpoly_int_eq_sexticSalemPoly {β : ℝ} (_hβ1 : 1 < β) {a b c : ℤ}
    (hroot : (sexticSalemPoly a b c).aeval β = 0)
    (h1 : 2 - 2 * b < 2 * a + c) (h2 : c < 2 * a) (h3 : |b + 2| < c - a) :
    minpoly ℤ β = sexticSalemPoly a b c := by
  have hirr : Irreducible (sexticSalemPoly a b c) := irreducible_sexticSalemPoly_int h1 h2 h3
  have hmon : (sexticSalemPoly a b c).Monic := monic_sexticSalemPoly a b c
  exact minpoly_int_eq_of_irreducible_rat hmon
    (hmon.irreducible_iff_irreducible_map_fraction_map.mp hirr) hroot

/-- **Lemma `\ref{Salem 6 of t3}`**: a real number $\beta > 1$ is a well-posed sextic Salem number
if and only if $\beta$ is a root of `sexticSalemPoly a b c` for integers $a, b, c$ satisfying
$2 - 2b < 2a + c$, $c < 2a$, and $|b + 2| < c - a$. -/
theorem lemma_salem_6_of_t3 {β : ℝ} (hβ1 : 1 < β) :
    IsWellPosedSexticSalem β ↔
      ∃ a b c : ℤ, (sexticSalemPoly a b c).aeval β = 0 ∧
        2 - 2 * b < 2 * a + c ∧ c < 2 * a ∧ |b + 2| < c - a := by
  constructor
  · rintro ⟨hβ, hdeg6, α₁, α₂, γ, hα₁_gt, hα₁_lt, hα₂_gt, hα₂_lt, hγ_gt, hG⟩
    obtain ⟨a, b, c, hmin⟩ := minpoly_eq_sexticSalemPoly_of_isSalem_deg6 hβ hdeg6
    have hroot : (sexticSalemPoly a b c).aeval β = 0 := by rw [← hmin]; exact minpoly.aeval ℤ β
    have hQ_eq : salemTracePoly β = sexticTracePoly a b c := by
      have hQ_deg3 : (salemTracePoly β).natDegree = 3 := by
        rw [natDegree_salemTracePoly hβ, hdeg6]
      have hlift := weilLiftPoly_salemTracePoly_eq hβ
      rw [hdeg6, show (6 : ℕ) / 2 = 3 by decide, hmin, ← weilLiftPoly_sexticTracePoly] at hlift
      have hdesc := congrArg (Polynomial.realWeilDescentPoly 1 3) hlift
      rwa [Polynomial.realWeilDescentPoly_weilLiftPoly 1 3 hQ_deg3.le,
        Polynomial.realWeilDescentPoly_weilLiftPoly 1 3
          (natDegree_sexticTracePoly a b c).le] at hdesc
    rw [hQ_eq] at hG
    have hev_m1 : (2 + a + b - c : ℝ) < 0 := by
      have h1 := congrArg (eval (-1)) hG
      rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Polynomial.eval_intCast_map,
        Int.cast_neg, Int.cast_one, eval_sexticTracePoly_neg_one] at h1
      simp only [eq_intCast, Int.cast_sub, Int.cast_add, Int.cast_neg, Int.cast_one,
        Int.cast_ofNat, eval_mul, eval_sub, eval_X, eval_C] at h1
      have hprod : ((-1 : ℝ) - γ) * ((-1 : ℝ) - α₁) * ((-1 : ℝ) - α₂) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
      linarith
    have hev_0 : 0 < (2 * a - c : ℝ) := by
      have h1 := congrArg (eval 0) hG
      rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num, Polynomial.eval_intCast_map,
        Int.cast_zero, eval_sexticTracePoly_zero] at h1
      simp only [eq_intCast, Int.cast_sub, Int.cast_mul, Int.cast_zero, Int.cast_ofNat,
        eval_mul, eval_sub, eval_X, eval_C, zero_sub, neg_mul_neg] at h1
      have hprod : 0 < (-γ) * α₁ * α₂ :=
        mul_pos (mul_pos_of_neg_of_neg (by linarith) hα₁_lt) hα₂_gt
      linarith
    have hev_1 : (a - b - c - 2 : ℝ) < 0 := by
      have h1 := congrArg (eval 1) hG
      rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, Polynomial.eval_intCast_map,
        Int.cast_one, eval_sexticTracePoly_one] at h1
      simp only [eq_intCast, Int.cast_sub, Int.cast_one, Int.cast_ofNat, eval_mul, eval_sub,
        eval_X, eval_C] at h1
      have hprod : ((1 : ℝ) - γ) * ((1 : ℝ) - α₁) * ((1 : ℝ) - α₂) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by linarith)
      linarith
    have hev_2 : (2 - 2 * a - 2 * b - c : ℝ) < 0 := by
      have h1 := congrArg (eval 2) hG
      rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, Polynomial.eval_intCast_map,
        Int.cast_ofNat, eval_sexticTracePoly_two] at h1
      simp only [eq_intCast, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, eval_mul, eval_sub,
        eval_X, eval_C] at h1
      have hprod : ((2 : ℝ) - γ) * ((2 : ℝ) - α₁) * ((2 : ℝ) - α₂) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by linarith)
      linarith
    have h_m1 : 2 + a + b - c < 0 := by exact_mod_cast hev_m1
    have h_0 : 0 < 2 * a - c := by exact_mod_cast hev_0
    have h_1 : a - b - c - 2 < 0 := by exact_mod_cast hev_1
    have h_2 : 2 - 2 * a - 2 * b - c < 0 := by exact_mod_cast hev_2
    exact ⟨a, b, c, hroot, by omega, by omega, abs_lt.mpr ⟨by omega, by omega⟩⟩
  · rintro ⟨a, b, c, hroot, h1, h2, h3⟩
    have hmin : minpoly ℤ β = sexticSalemPoly a b c :=
      minpoly_int_eq_sexticSalemPoly hβ1 hroot h1 h2 h3
    have hint : IsIntegral ℤ β := ⟨sexticSalemPoly a b c, monic_sexticSalemPoly a b c, hroot⟩
    have hdeg6 : (minpoly ℤ β).natDegree = 6 := by rw [hmin, natDegree_sexticSalemPoly]
    obtain ⟨α₁, α₂, γ, hα₁_gt, hα₁_lt, hα₂_gt, hα₂_lt, hγ_gt, hsplit⟩ :=
      sexticTracePoly_real_splits_of_ineq h1 h2 h3
    have hβ_salem : β.IsSalem := by
      rw [Real.isSalem_iff]
      refine ⟨hβ1, ⟨hint, fun z hz hzne ↦ ?_⟩, ?_⟩
      · rw [hint.rootSet_minpoly_rat_eq, hmin, (monic_sexticSalemPoly a b c).mem_rootSet] at hz
        have hz0 : z ≠ 0 := by
          rintro rfl; rw [aeval_def, eval₂_at_zero] at hz; simp [sexticSalemPoly] at hz
        rw [aeval_sexticSalemPoly_eq_mul a b c hz0, mul_eq_zero] at hz
        have hQz := hz.resolve_left (pow_ne_zero 3 hz0)
        have hQz_R : aeval (z + z⁻¹) ((sexticTracePoly a b c).map (algebraMap ℤ ℝ)) = 0 := by
          rw [aeval_map_algebraMap]; exact hQz
        rw [hsplit] at hQz_R
        simp only [map_mul, map_sub, aeval_X, aeval_C] at hQz_R
        have hw_cases : z + z⁻¹ = (γ : ℂ) ∨ z + z⁻¹ = (α₁ : ℂ) ∨ z + z⁻¹ = (α₂ : ℂ) := by
          rcases mul_eq_zero.mp hQz_R with h12 | h3'
          · rcases mul_eq_zero.mp h12 with h1' | h2'
            · exact Or.inl (sub_eq_zero.mp h1')
            · exact Or.inr (Or.inl (sub_eq_zero.mp h2'))
          · exact Or.inr (Or.inr (sub_eq_zero.mp h3'))
        rcases hw_cases with hγz | hαz | hαz
        · have hβ_sum : (β : ℂ) + (β : ℂ)⁻¹ = (γ : ℂ) := by
            have hβ0 : β ≠ 0 := (zero_lt_one.trans hβ1).ne'
            have hr := hroot
            rw [aeval_sexticSalemPoly_eq_mul a b c hβ0, mul_eq_zero] at hr
            have hQβ := hr.resolve_left (pow_ne_zero 3 hβ0)
            have hQβ_R : ((sexticTracePoly a b c).map (algebraMap ℤ ℝ)).eval (β + β⁻¹) = 0 := by
              rw [eval_map, ← aeval_def]; exact hQβ
            rw [hsplit] at hQβ_R
            simp only [eval_mul, eval_sub, eval_X, eval_C] at hQβ_R
            have hsum_gt2 : 2 < β + β⁻¹ := by
              have hmul : 2 * β < β * β + 1 := by nlinarith
              have hdiv := (div_lt_div_iff_of_pos_right (zero_lt_one.trans hβ1)).mpr hmul
              rwa [mul_div_cancel_right₀ 2 hβ0, add_div, mul_div_cancel_right₀ β hβ0,
                one_div] at hdiv
            have hβ_eq_γ : β + β⁻¹ = γ := by
              rcases mul_eq_zero.mp hQβ_R with h12 | h3'
              · rcases mul_eq_zero.mp h12 with h1' | h2'
                · exact sub_eq_zero.mp h1'
                · exfalso; have := sub_eq_zero.mp h2'; linarith
              · exfalso; have := sub_eq_zero.mp h3'; linarith
            exact_mod_cast hβ_eq_γ
          have hfac : (z - (β : ℂ)) * (z - (β : ℂ)⁻¹) = 0 := by
            have hprod_C : (β : ℂ) * (β : ℂ)⁻¹ = 1 :=
              mul_inv_cancel₀ (by exact_mod_cast (zero_lt_one.trans hβ1).ne')
            have hz_quad : z ^ 2 - (γ : ℂ) * z + 1 = 0 := by
              have := congrArg (· * z) hγz
              rw [add_mul, inv_mul_cancel₀ hz0] at this; linear_combination this
            linear_combination hz_quad - z * hβ_sum + hprod_C
          have hz_eq_inv : z = (β : ℂ)⁻¹ :=
            (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hzne) |> sub_eq_zero.mp
          rw [hz_eq_inv, norm_inv, Complex.norm_of_nonneg (zero_lt_one.trans hβ1).le]
          exact (inv_lt_one_of_one_lt₀ hβ1).le
        · have him_eq : (z + z⁻¹).im = 0 := by rw [hαz, Complex.ofReal_im]
          rw [Complex.add_im, Complex.inv_im] at him_eq
          have hre_eq : (z + z⁻¹).re = α₁ := by rw [hαz, Complex.ofReal_re]
          rw [Complex.add_re, Complex.inv_re] at hre_eq
          have hns_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
          have him_ne : z.im ≠ 0 := by
            intro him0
            have hns : Complex.normSq z = z.re ^ 2 := by rw [Complex.normSq_apply, him0]; ring
            rw [hns] at hre_eq hns_pos
            have hre0 : z.re ≠ 0 := fun h ↦ by simp [h] at hns_pos
            have hquad : z.re ^ 2 - α₁ * z.re + 1 = 0 := by
              field_simp [pow_ne_zero 2 hre0] at hre_eq; linarith
            nlinarith [sq_nonneg (z.re - α₁ / 2)]
          have hns1 : Complex.normSq z = 1 := by
            have hmul : z.im * (1 - (Complex.normSq z)⁻¹) = 0 := by
              have hdiv : -z.im / Complex.normSq z = -(z.im * (Complex.normSq z)⁻¹) := by
                rw [neg_div, div_eq_mul_inv]
              linear_combination him_eq - hdiv
            have h1 : 1 - (Complex.normSq z)⁻¹ = 0 := (mul_eq_zero.mp hmul).resolve_left him_ne
            exact inv_eq_one.mp (by linarith)
          have hn := Complex.normSq_eq_norm_sq z; rw [hns1] at hn; nlinarith [norm_nonneg z]
        · have him_eq : (z + z⁻¹).im = 0 := by rw [hαz, Complex.ofReal_im]
          rw [Complex.add_im, Complex.inv_im] at him_eq
          have hre_eq : (z + z⁻¹).re = α₂ := by rw [hαz, Complex.ofReal_re]
          rw [Complex.add_re, Complex.inv_re] at hre_eq
          have hns_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
          have him_ne : z.im ≠ 0 := by
            intro him0
            have hns : Complex.normSq z = z.re ^ 2 := by rw [Complex.normSq_apply, him0]; ring
            rw [hns] at hre_eq hns_pos
            have hre0 : z.re ≠ 0 := fun h ↦ by simp [h] at hns_pos
            have hquad : z.re ^ 2 - α₂ * z.re + 1 = 0 := by
              field_simp [pow_ne_zero 2 hre0] at hre_eq; linarith
            nlinarith [sq_nonneg (z.re - α₂ / 2)]
          have hns1 : Complex.normSq z = 1 := by
            have hmul : z.im * (1 - (Complex.normSq z)⁻¹) = 0 := by
              have hdiv : -z.im / Complex.normSq z = -(z.im * (Complex.normSq z)⁻¹) := by
                rw [neg_div, div_eq_mul_inv]
              linear_combination him_eq - hdiv
            have h1 : 1 - (Complex.normSq z)⁻¹ = 0 := (mul_eq_zero.mp hmul).resolve_left him_ne
            exact inv_eq_one.mp (by linarith)
          have hn := Complex.normSq_eq_norm_sq z; rw [hns1] at hn; nlinarith [norm_nonneg z]
      · let s₁ : ℝ := Real.sqrt (1 - (α₁ / 2) ^ 2)
        let ζ₁ : ℂ := ⟨α₁ / 2, s₁⟩
        have hζ₁_ns : Complex.normSq ζ₁ = 1 := by
          have hsq : s₁ ^ 2 = 1 - (α₁ / 2) ^ 2 := Real.sq_sqrt (by nlinarith)
          rw [Complex.normSq_apply]; dsimp [ζ₁]; linarith
        have hζ₁_ne : ζ₁ ≠ 0 := Complex.normSq_pos.mp (hζ₁_ns ▸ zero_lt_one)
        have hζ₁_sum : ζ₁ + ζ₁⁻¹ = (α₁ : ℂ) := by
          have hinv : ζ₁⁻¹ = starRingEnd ℂ ζ₁ := by rw [Complex.inv_def, hζ₁_ns]; simp
          rw [hinv]; apply Complex.ext <;> simp [ζ₁]
        have hζ₁_norm : ‖ζ₁‖ = 1 := by
          have hn := Complex.normSq_eq_norm_sq ζ₁; rw [hζ₁_ns] at hn; nlinarith [norm_nonneg ζ₁]
        refine ⟨ζ₁, ?_, hζ₁_norm⟩
        rw [hint.rootSet_minpoly_rat_eq, hmin, (monic_sexticSalemPoly a b c).mem_rootSet,
          aeval_sexticSalemPoly_eq_mul a b c hζ₁_ne, hζ₁_sum]
        have hQα₁ : aeval (α₁ : ℂ) (sexticTracePoly a b c) = 0 := by
          have h1 := congrArg (eval (α₁ : ℂ))
            (congrArg (Polynomial.map (algebraMap ℝ ℂ)) hsplit)
          rw [eval_map, eval₂_map] at h1
          have hcomp : (algebraMap ℝ ℂ).comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ :=
            RingHom.ext fun n ↦ by simp
          rw [hcomp, ← aeval_def] at h1
          simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
            eval_mul, eval_sub, eval_X, eval_C] at h1
          rw [h1]
          change ((α₁ : ℂ) - (γ : ℂ)) * ((α₁ : ℂ) - (α₁ : ℂ)) * ((α₁ : ℂ) - (α₂ : ℂ)) = 0
          ring
        rw [hQα₁, mul_zero]
    have hQ_eq : salemTracePoly β = sexticTracePoly a b c := by
      have hQ_deg3 : (salemTracePoly β).natDegree = 3 := by
        rw [natDegree_salemTracePoly hβ_salem, hdeg6]
      have hlift := weilLiftPoly_salemTracePoly_eq hβ_salem
      rw [hdeg6, show (6 : ℕ) / 2 = 3 by decide, hmin, ← weilLiftPoly_sexticTracePoly] at hlift
      have hdesc := congrArg (Polynomial.realWeilDescentPoly 1 3) hlift
      rwa [Polynomial.realWeilDescentPoly_weilLiftPoly 1 3 hQ_deg3.le,
        Polynomial.realWeilDescentPoly_weilLiftPoly 1 3
          (natDegree_sexticTracePoly a b c).le] at hdesc
    exact ⟨hβ_salem, hdeg6, α₁, α₂, γ, hα₁_gt, hα₁_lt, hα₂_gt, hα₂_lt, hγ_gt, hQ_eq ▸ hsplit⟩

end LemmaSalem6OfT3

section ExpansionOfRegular

/-- Period block of length $10$ in Case 1 ($2 \le -b < c - a + 2$) of Proposition
`\ref{epnsion of reggular}`. -/
def wellPosedSexticBlock1 (a b c : ℤ) : Fin 10 → ℕ :=
  fun r ↦ (![a + b + 1, c - a + b + 1, c - a - 1, 2 * a - c - 1, 2 * a - c - 1,
    c - a - 1, c - a + b + 1, a + b + 1, a - 2, a - 2] r).toNat

/-- Candidate greedy expansion sequence $d_\beta(1)$ in Case 1 ($2 \le -b < c - a + 2$) of
Proposition `\ref{epnsion of reggular}`. -/
def wellPosedSexticWord1 (a b c : ℤ) : ℕ → ℕ
  | 0 => (a - 1).toNat
  | n + 1 => wellPosedSexticBlock1 a b c ⟨n % 10, Nat.mod_lt n (by decide)⟩

/-- Period block of length $12$ in Case 2 ($a - c + 2 < -b \le 1$) of Proposition
`\ref{epnsion of reggular}`. -/
def wellPosedSexticBlock2 (a b c : ℤ) : Fin 12 → ℕ :=
  fun r ↦ (![b + 1, c - a - 1, a - 1, 2 * a + b - c + 1, c - a - 1, c - a - 1,
    2 * a + b - c + 1, a - 1, c - a - 1, b + 1, a - 1, a - 1] r).toNat

/-- Candidate greedy expansion sequence $d_\beta(1)$ in Case 2 ($a - c + 2 < -b \le 1$) of
Proposition `\ref{epnsion of reggular}`. -/
def wellPosedSexticWord2 (a b c : ℤ) : ℕ → ℕ
  | 0 => a.toNat
  | n + 1 => wellPosedSexticBlock2 a b c ⟨n % 12, Nat.mod_lt n (by decide)⟩

private lemma tsum_periodic_one_eq_one {β : ℝ} (hβ : 1 < β) {P : ℕ} (hP : 1 ≤ P)
    {w : ℕ → ℕ} (hper : IsEventuallyPeriodicWith w 1 P)
    (hblock : (∑ j ∈ Finset.range P, (w (j + 1) : ℝ) / β ^ (j + 2)) =
      (1 - (w 0 : ℝ) / β) * (1 - (1 / β) ^ P)) :
    (∑' k : ℕ, (w k : ℝ) / β ^ (k + 1)) = 1 := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hP_ne : P ≠ 0 := by omega
  let B : ℝ := ∑ j ∈ Finset.range P, (w (j + 1) : ℝ) / β ^ (j + 2)
  have hmax : ∃ M : ℕ, ∀ k : ℕ, w k ≤ M := by
    refine ⟨w 0 + Finset.sup (Finset.range P) (fun j ↦ w (j + 1)), fun k ↦ ?_⟩
    cases k with
    | zero => omega
    | succ r =>
      have hdecomp : r + 1 = 1 + (r % P) + (r / P) * P := by
        have := Nat.div_add_mod r P; rw [Nat.mul_comm] at this; omega
      rw [hdecomp, hper.add_mul (r % P) (r / P)]
      have hle : w (r % P + 1) ≤ Finset.sup (Finset.range P) (fun j ↦ w (j + 1)) :=
        Finset.le_sup (f := fun j ↦ w (j + 1)) (Finset.mem_range.mpr (Nat.mod_lt r hP))
      have heq1 : 1 + r % P = r % P + 1 := by omega
      rw [heq1]; omega
  obtain ⟨M, hM⟩ := hmax
  have hsumm : Summable (fun k : ℕ ↦ (w k : ℝ) / β ^ (k + 1)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (((summable_geometric_of_lt_one (by positivity) ((div_lt_one hβ0).mpr hβ)).comp_injective
        (add_left_injective 1)).mul_left (M : ℝ))
    simp only [Function.comp_apply, one_div_pow]
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hM k)) (by positivity)
  rw [hsumm.tsum_eq_zero_add]
  have h0 : (w 0 : ℝ) / β ^ (0 + 1) = (w 0 : ℝ) / β := by simp
  rw [h0]
  have hblock_q : ∀ q : ℕ,
      (∑ j ∈ Finset.range P, (w (q * P + j + 1) : ℝ) / β ^ (q * P + j + 2)) =
        B * ((1 / β) ^ P) ^ q := fun q ↦ by
    dsimp only [B]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hshift : w (q * P + j + 1) = w (j + 1) := by
      have := hper.add_mul j q
      have heq1 : 1 + j + q * P = q * P + j + 1 := by omega
      have heq2 : 1 + j = j + 1 := by omega
      rwa [heq1, heq2] at this
    rw [hshift, one_div_pow, one_div_pow, ← pow_mul]
    have hexp : q * P + j + 2 = (j + 2) + P * q := by rw [Nat.mul_comm q P]; omega
    rw [hexp, pow_add]; field_simp [pow_ne_zero _ hβ0.ne']
  have hsum_QP : ∀ Q : ℕ,
      (∑ k ∈ Finset.range (Q * P), (w (k + 1) : ℝ) / β ^ (k + 2)) =
        ∑ q ∈ Finset.range Q, B * ((1 / β) ^ P) ^ q := by
    intro Q; induction Q with
    | zero => simp
    | succ Q ih =>
      have hq_sp : (Q + 1) * P = Q * P + P := Nat.succ_mul Q P
      rw [hq_sp, Finset.sum_range_add, ih, hblock_q Q, Finset.sum_range_succ]
  have hlim_geom : Tendsto (fun Q : ℕ ↦ ∑ q ∈ Finset.range Q, B * ((1 / β) ^ P) ^ q)
      atTop (nhds (1 - (w 0 : ℝ) / β)) := by
    have hlt1 : (1 / β) ^ P < 1 := pow_lt_one₀ (by positivity) ((div_lt_one hβ0).mpr hβ) hP_ne
    have hsum_g : HasSum (fun q : ℕ ↦ B * ((1 / β) ^ P) ^ q) (B * (1 - (1 / β) ^ P)⁻¹) :=
      (hasSum_geometric_of_lt_one (by positivity) hlt1).mul_left B
    have hval : B * (1 - (1 / β) ^ P)⁻¹ = 1 - (w 0 : ℝ) / β := by
      dsimp only [B]; rw [hblock, mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hlt1.ne'), mul_one]
    rw [← hval]; exact hsum_g.tendsto_sum_nat
  have htail_eq : (∑' k : ℕ, (w (k + 1) : ℝ) / β ^ (k + 2)) = 1 - (w 0 : ℝ) / β := by
    have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (w (k + 1) : ℝ) / β ^ (k + 2))
        atTop (nhds (∑' k : ℕ, (w (k + 1) : ℝ) / β ^ (k + 2))) :=
      ((summable_nat_add_iff 1).mpr hsumm).hasSum.tendsto_sum_nat
    have hsubseq := htend.comp (tendsto_atTop_atTop_of_monotone
      (fun _ _ hab ↦ Nat.mul_le_mul_right P hab) fun b ↦ ⟨b, Nat.le_mul_of_pos_right b hP⟩)
    have hfun : ((fun N : ℕ ↦ ∑ k ∈ Finset.range N, (w (k + 1) : ℝ) / β ^ (k + 2)) ∘
        fun b ↦ b * P) = (fun Q : ℕ ↦ ∑ q ∈ Finset.range Q, B * ((1 / β) ^ P) ^ q) :=
      funext hsum_QP
    rw [hfun] at hsubseq
    exact tendsto_nhds_unique hsubseq hlim_geom
  linarith

/-- **Proposition `\ref{epnsion of reggular}` (Case 1)**: if $\beta > 1$ is a root of
`sexticSalemPoly a b c` with $2 - 2b < 2a + c$, $c < 2a$, $|b + 2| < c - a$, and
$2 \le -b < c - a + 2$, then $\beta$ is a Parry number whose greedy expansion $d_\beta(1)$ is
minimal $(1, 10)$-periodic and equals `wellPosedSexticWord1 a b c`. -/
theorem proposition_expansion_of_regular_case1 {β : ℝ} (hβ1 : 1 < β) {a b c : ℤ}
    (hroot : (sexticSalemPoly a b c).aeval β = 0)
    (h1 : 2 - 2 * b < 2 * a + c) (h2 : c < 2 * a) (h3 : |b + 2| < c - a)
    (hcase1 : 2 ≤ -b ∧ -b < c - a + 2) :
    IsParryNumber β ∧
      IsMinimalPeriodic (betaExpansionOneDigit β) 1 10 ∧
      betaExpansionOneDigit β = wellPosedSexticWord1 a b c := by
  have hwp : IsWellPosedSexticSalem β :=
    (lemma_salem_6_of_t3 hβ1).mpr ⟨a, b, c, hroot, h1, h2, h3⟩
  have hβ_salem : β.IsSalem := hwp.1
  have habs := abs_lt.mp h3
  have ha2 : 2 ≤ a := by omega
  have hc3 : 3 ≤ c := by omega
  have hβ0 : 0 < β := zero_lt_one.trans hβ1
  set w := wellPosedSexticWord1 a b c
  have hw0_eq : (w 0 : ℤ) = a - 1 := by
    simp only [w, wellPosedSexticWord1, Int.toNat_of_nonneg (by omega : 0 ≤ a - 1)]
  have hw_block : ∀ r : Fin 10,
      (wellPosedSexticBlock1 a b c r : ℤ) =
        ![a + b + 1, c - a + b + 1, c - a - 1, 2 * a - c - 1, 2 * a - c - 1,
          c - a - 1, c - a + b + 1, a + b + 1, a - 2, a - 2] r := by
    intro r; fin_cases r <;> simp [wellPosedSexticBlock1] <;> omega
  have hw_le_d0 : ∀ r : Fin 10, wellPosedSexticBlock1 a b c r ≤ (a - 1).toNat := by
    intro r; have h1' : (wellPosedSexticBlock1 a b c r : ℤ) ≤ a - 1 := by
      rw [hw_block r]; fin_cases r <;> dsimp <;> omega
    omega
  have hper10 : IsEventuallyPeriodicWith w 1 10 := by
    refine ⟨by decide, fun k ↦ ?_⟩
    have h1' : 1 + k + 10 = (k + 10) + 1 := by omega
    have h2' : 1 + k = k + 1 := by omega
    rw [h1', h2']; simp [w, wellPosedSexticWord1, Nat.add_mod_right]
  have hbound : ∃ B : ℕ, ∀ k : ℕ, w k ≤ B := ⟨(a - 1).toNat, fun k ↦ by
    cases k with
    | zero => simp [w, wellPosedSexticWord1]
    | succ r => exact hw_le_d0 _⟩
  have hnz : ∀ m : ℕ, ∃ k : ℕ, w (m + k) ≠ 0 := by
    intro m; cases m with
    | zero => refine ⟨0, ?_⟩; simp only [Nat.add_zero, w, wellPosedSexticWord1]; omega
    | succ r =>
      let q := (10 - r % 10) % 10
      refine ⟨q, ?_⟩
      have hidx : r + 1 + q = (r + q) + 1 := by omega
      rw [hidx]; simp only [w, wellPosedSexticWord1]
      have hmod : (r + q) % 10 = 0 := by dsimp [q]; omega
      have h0 : wellPosedSexticBlock1 a b c ⟨(r + q) % 10, Nat.mod_lt _ (by decide)⟩ =
          wellPosedSexticBlock1 a b c ⟨0, by decide⟩ := by congr 1; ext; exact hmod
      rw [h0]
      have hpos : (1 : ℤ) ≤ wellPosedSexticBlock1 a b c ⟨0, by decide⟩ := by
        rw [hw_block ⟨0, by decide⟩]; dsimp; omega
      omega
  have hpoly_real : β ^ 6 - (a : ℝ) * β ^ 5 - (b : ℝ) * β ^ 4 - (c : ℝ) * β ^ 3 -
      (b : ℝ) * β ^ 2 - (a : ℝ) * β + 1 = 0 := by
    simpa [sexticSalemPoly] using hroot
  have hblock1 : (∑ j ∈ Finset.range 10, (w (j + 1) : ℝ) / β ^ (j + 2)) =
      (1 - (w 0 : ℝ) / β) * (1 - (1 / β) ^ 10) := by
    have hcast : ∀ r : Fin 10, (wellPosedSexticBlock1 a b c r : ℝ) =
        ((![a + b + 1, c - a + b + 1, c - a - 1, 2 * a - c - 1, 2 * a - c - 1,
          c - a - 1, c - a + b + 1, a + b + 1, a - 2, a - 2] r : ℤ) : ℝ) :=
      fun r ↦ by exact_mod_cast hw_block r
    have hw0_R : (w 0 : ℝ) = (a : ℝ) - 1 := by exact_mod_cast hw0_eq
    repeat rw [Finset.sum_range_succ]
    rw [Finset.sum_range_zero, zero_add]
    have hstep : ∀ k : ℕ, (w (k + 1) : ℝ) =
        ((![a + b + 1, c - a + b + 1, c - a - 1, 2 * a - c - 1, 2 * a - c - 1,
          c - a - 1, c - a + b + 1, a + b + 1, a - 2, a - 2]
          ⟨k % 10, Nat.mod_lt k (by decide)⟩ : ℤ) : ℝ) :=
      fun k ↦ hcast ⟨k % 10, Nat.mod_lt k (by decide)⟩
    simp only [hstep, hw0_R, one_div_pow]; dsimp; push_cast
    have hb11 : β ^ 11 ≠ 0 := pow_ne_zero 11 hβ0.ne'
    field_simp [hβ0.ne', hb11]
    linear_combination -(1 + β - β ^ 2 - β ^ 3 + β ^ 4 + β ^ 5) * hpoly_real
  have hsum : ∑' k : ℕ, (w k : ℝ) / β ^ (k + 1) = 1 :=
    tsum_periodic_one_eq_one hβ1 (by decide) hper10 hblock1
  have hlex : ∀ m : ℕ, 1 ≤ m → LexLt (fun k ↦ w (m + k)) w := by
    intro m hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    let r := m' % 10
    have hr_lt : r < 10 := Nat.mod_lt m' (by decide)
    have hm_val : w (m' + 1) = wellPosedSexticBlock1 a b c ⟨r, hr_lt⟩ := rfl
    have h_lt0_if : ∀ (idx : Fin 10), r = idx.1 →
        (![a + b + 1, c - a + b + 1, c - a - 1, 2 * a - c - 1, 2 * a - c - 1,
          c - a - 1, c - a + b + 1, a + b + 1, a - 2, a - 2] idx) < a - 1 →
        LexLt (fun k ↦ w (m' + 1 + k)) w := by
      intro idx hr_eq hlt
      refine ⟨0, fun _ h0 ↦ (Nat.not_lt_zero _ h0).elim, ?_⟩
      simp only [Nat.add_zero]
      have h1' : (wellPosedSexticBlock1 a b c idx : ℤ) < (w 0 : ℤ) := by
        rw [hw_block idx, hw0_eq]; exact hlt
      have hidx_eq : (⟨r, hr_lt⟩ : Fin 10) = idx := by ext; exact hr_eq
      rw [hm_val, hidx_eq]; exact Int.ofNat_lt.mp h1'
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
        r = 8 ∨ r = 9 := by omega
    rcases hr_cases with hr0 | hr1 | hr2 | hr3 | hr4 | hr5 | hr6 | hr7 | hr8 | hr9
    · by_cases hb_eq : b = -2
      · refine ⟨1, fun j hj ↦ ?_, ?_⟩
        · obtain rfl : j = 0 := by omega
          simp only [Nat.add_zero]
          have h1' : (w (m' + 1) : ℤ) = (w 0 : ℤ) := by
            have hidx : (⟨r, hr_lt⟩ : Fin 10) = ⟨0, by decide⟩ := by ext; exact hr0
            rw [hm_val, hidx, hw_block ⟨0, by decide⟩, hw0_eq]; dsimp; omega
          exact Int.ofNat_inj.mp h1'
        · have hmod1 : (m' + 1) % 10 = 1 := by dsimp [r] at hr0; omega
          have hidx1 : (⟨(m' + 1) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10) = ⟨1, by decide⟩ := by
            ext; exact hmod1
          have h1' : (w (m' + 1 + 1) : ℤ) < (w 1 : ℤ) := by
            change (wellPosedSexticBlock1 a b c ⟨(m' + 1) % 10, _⟩ : ℤ) <
              (wellPosedSexticBlock1 a b c ⟨0, by decide⟩ : ℤ)
            rw [hidx1, hw_block ⟨1, by decide⟩, hw_block ⟨0, by decide⟩]; dsimp; omega
          exact Int.ofNat_lt.mp h1'
      · exact h_lt0_if ⟨0, by decide⟩ hr0 (by dsimp; omega)
    · exact h_lt0_if ⟨1, by decide⟩ hr1 (by dsimp; omega)
    · exact h_lt0_if ⟨2, by decide⟩ hr2 (by dsimp; omega)
    · exact h_lt0_if ⟨3, by decide⟩ hr3 (by dsimp; omega)
    · exact h_lt0_if ⟨4, by decide⟩ hr4 (by dsimp; omega)
    · exact h_lt0_if ⟨5, by decide⟩ hr5 (by dsimp; omega)
    · exact h_lt0_if ⟨6, by decide⟩ hr6 (by dsimp; omega)
    · by_cases hb_eq : b = -2
      · refine ⟨1, fun j hj ↦ ?_, ?_⟩
        · obtain rfl : j = 0 := by omega
          simp only [Nat.add_zero]
          have h1' : (w (m' + 1) : ℤ) = (w 0 : ℤ) := by
            have hidx : (⟨r, hr_lt⟩ : Fin 10) = ⟨7, by decide⟩ := by ext; exact hr7
            rw [hm_val, hidx, hw_block ⟨7, by decide⟩, hw0_eq]; dsimp; omega
          exact Int.ofNat_inj.mp h1'
        · have hmod8 : (m' + 1) % 10 = 8 := by dsimp [r] at hr7; omega
          have hidx1 : (⟨(m' + 1) % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10) = ⟨8, by decide⟩ := by
            ext; exact hmod8
          have h1' : (w (m' + 1 + 1) : ℤ) < (w 1 : ℤ) := by
            change (wellPosedSexticBlock1 a b c ⟨(m' + 1) % 10, _⟩ : ℤ) <
              (wellPosedSexticBlock1 a b c ⟨0, by decide⟩ : ℤ)
            rw [hidx1, hw_block ⟨8, by decide⟩, hw_block ⟨0, by decide⟩]; dsimp; omega
          exact Int.ofNat_lt.mp h1'
      · exact h_lt0_if ⟨7, by decide⟩ hr7 (by dsimp; omega)
    · exact h_lt0_if ⟨8, by decide⟩ hr8 (by dsimp; omega)
    · exact h_lt0_if ⟨9, by decide⟩ hr9 (by dsimp; omega)
  have hword_eq : betaExpansionOneDigit β = w :=
    betaExpansionOneDigit_eq_of_selfLex hβ1 hbound hnz hsum hlex
  have hnot0 : ∀ q, ¬ IsEventuallyPeriodicWith (betaExpansionOneDigit β) 0 q := by
    intro q hq
    obtain ⟨⟨m', p'⟩, hmp', _⟩ := existsUnique_isMinimalPeriodic ⟨0, q, hq⟩
    have hm0 : m' = 0 := Nat.eq_zero_of_le_zero (hmp'.2.1 0 q hq)
    exact not_isSimpleParryNumber_of_isSalem hβ_salem ⟨hβ1, p', hm0 ▸ hmp'⟩
  obtain ⟨p, hp_dvd, hp_pos, hp_min⟩ :=
    isMinimalPeriodic_one_of_not_purely_periodic (hword_eq ▸ hper10) hnot0
  have hp_eq10 : p = 10 := by
    have hp_cases : p = 1 ∨ p = 2 ∨ p = 5 ∨ p = 10 := by
      rcases hp_dvd with ⟨k, hk⟩
      have hk_pos : 1 ≤ k := by nlinarith
      have hp_le : p ≤ 10 := by nlinarith
      interval_cases p <;> omega
    rw [hword_eq] at hp_min
    rcases hp_cases with rfl | rfl | rfl | rfl
    · exfalso
      have heq : (w (1 + 0 + 1) : ℤ) = (w (1 + 0) : ℤ) := congrArg Nat.cast (hp_min.1.2 0)
      change (wellPosedSexticBlock1 a b c ⟨1, by decide⟩ : ℤ) =
        (wellPosedSexticBlock1 a b c ⟨0, by decide⟩ : ℤ) at heq
      rw [hw_block ⟨1, by decide⟩, hw_block ⟨0, by decide⟩] at heq; dsimp at heq; omega
    · exfalso
      have heq8 : (w (1 + 6 + 2) : ℤ) = (w (1 + 6) : ℤ) := congrArg Nat.cast (hp_min.1.2 6)
      have heq9 : (w (1 + 7 + 2) : ℤ) = (w (1 + 7) : ℤ) := congrArg Nat.cast (hp_min.1.2 7)
      change (wellPosedSexticBlock1 a b c ⟨8, by decide⟩ : ℤ) =
        (wellPosedSexticBlock1 a b c ⟨6, by decide⟩ : ℤ) at heq8
      change (wellPosedSexticBlock1 a b c ⟨9, by decide⟩ : ℤ) =
        (wellPosedSexticBlock1 a b c ⟨7, by decide⟩ : ℤ) at heq9
      rw [hw_block ⟨8, by decide⟩, hw_block ⟨6, by decide⟩] at heq8
      rw [hw_block ⟨9, by decide⟩, hw_block ⟨7, by decide⟩] at heq9
      dsimp at heq8 heq9; omega
    · exfalso
      have heq5 : (w (1 + 0 + 5) : ℤ) = (w (1 + 0) : ℤ) := congrArg Nat.cast (hp_min.1.2 0)
      have heq8 : (w (1 + 3 + 5) : ℤ) = (w (1 + 3) : ℤ) := congrArg Nat.cast (hp_min.1.2 3)
      change (wellPosedSexticBlock1 a b c ⟨5, by decide⟩ : ℤ) =
        (wellPosedSexticBlock1 a b c ⟨0, by decide⟩ : ℤ) at heq5
      change (wellPosedSexticBlock1 a b c ⟨8, by decide⟩ : ℤ) =
        (wellPosedSexticBlock1 a b c ⟨3, by decide⟩ : ℤ) at heq8
      rw [hw_block ⟨5, by decide⟩, hw_block ⟨0, by decide⟩] at heq5
      rw [hw_block ⟨8, by decide⟩, hw_block ⟨3, by decide⟩] at heq8
      dsimp at heq5 heq8; omega
    · rfl
  rw [hp_eq10] at hp_min
  exact ⟨⟨hβ1, 1, 10, hp_min⟩, hp_min, hword_eq⟩

/-- **Proposition `\ref{epnsion of reggular}` (Case 2)**: if $\beta > 1$ is a root of
`sexticSalemPoly a b c` with $2 - 2b < 2a + c$, $c < 2a$, $|b + 2| < c - a$, and
$a - c + 2 < -b \le 1$, then $\beta$ is a Parry number whose greedy expansion $d_\beta(1)$ is
minimal $(1, 12)$-periodic and equals `wellPosedSexticWord2 a b c`. -/
theorem proposition_expansion_of_regular_case2 {β : ℝ} (hβ1 : 1 < β) {a b c : ℤ}
    (hroot : (sexticSalemPoly a b c).aeval β = 0)
    (h1 : 2 - 2 * b < 2 * a + c) (h2 : c < 2 * a) (h3 : |b + 2| < c - a)
    (hcase2 : a - c + 2 < -b ∧ -b ≤ 1) :
    IsParryNumber β ∧
      IsMinimalPeriodic (betaExpansionOneDigit β) 1 12 ∧
      betaExpansionOneDigit β = wellPosedSexticWord2 a b c := by
  have hwp : IsWellPosedSexticSalem β :=
    (lemma_salem_6_of_t3 hβ1).mpr ⟨a, b, c, hroot, h1, h2, h3⟩
  have hβ_salem : β.IsSalem := hwp.1
  have habs := abs_lt.mp h3
  have ha2 : 2 ≤ a := by omega
  have hc3 : 3 ≤ c := by omega
  have hβ0 : 0 < β := zero_lt_one.trans hβ1
  set w := wellPosedSexticWord2 a b c
  have hw0_eq : (w 0 : ℤ) = a := by
    simp only [w, wellPosedSexticWord2, Int.toNat_of_nonneg (by omega : 0 ≤ a)]
  have hw_block : ∀ r : Fin 12,
      (wellPosedSexticBlock2 a b c r : ℤ) =
        ![b + 1, c - a - 1, a - 1, 2 * a + b - c + 1, c - a - 1, c - a - 1,
          2 * a + b - c + 1, a - 1, c - a - 1, b + 1, a - 1, a - 1] r := by
    intro r; fin_cases r <;> simp [wellPosedSexticBlock2] <;> omega
  have hw_lt_d0 : ∀ r : Fin 12, (wellPosedSexticBlock2 a b c r : ℤ) < a := by
    intro r; rw [hw_block r]; fin_cases r <;> dsimp <;> omega
  have hper12 : IsEventuallyPeriodicWith w 1 12 := by
    refine ⟨by decide, fun k ↦ ?_⟩
    have h1' : 1 + k + 12 = (k + 12) + 1 := by omega
    have h2' : 1 + k = k + 1 := by omega
    rw [h1', h2']; simp [w, wellPosedSexticWord2, Nat.add_mod_right]
  have hbound : ∃ B : ℕ, ∀ k : ℕ, w k ≤ B := ⟨a.toNat, fun k ↦ by
    cases k with
    | zero => simp [w, wellPosedSexticWord2]
    | succ r =>
      have hlt := hw_lt_d0 ⟨r % 12, Nat.mod_lt r (by decide)⟩
      change wellPosedSexticBlock2 a b c ⟨r % 12, _⟩ ≤ a.toNat
      omega⟩
  have hnz : ∀ m : ℕ, ∃ k : ℕ, w (m + k) ≠ 0 := by
    intro m; cases m with
    | zero => refine ⟨0, ?_⟩; simp only [Nat.add_zero, w, wellPosedSexticWord2]; omega
    | succ r =>
      let q := (12 + 2 - r % 12) % 12
      refine ⟨q, ?_⟩
      have hidx : r + 1 + q = (r + q) + 1 := by omega
      rw [hidx]; simp only [w, wellPosedSexticWord2]
      have hmod : (r + q) % 12 = 2 := by dsimp [q]; omega
      have h2' : wellPosedSexticBlock2 a b c ⟨(r + q) % 12, Nat.mod_lt _ (by decide)⟩ =
          wellPosedSexticBlock2 a b c ⟨2, by decide⟩ := by congr 1; ext; exact hmod
      rw [h2']
      have hpos : (1 : ℤ) ≤ wellPosedSexticBlock2 a b c ⟨2, by decide⟩ := by
        rw [hw_block ⟨2, by decide⟩]; dsimp; omega
      omega
  have hpoly_real : β ^ 6 - (a : ℝ) * β ^ 5 - (b : ℝ) * β ^ 4 - (c : ℝ) * β ^ 3 -
      (b : ℝ) * β ^ 2 - (a : ℝ) * β + 1 = 0 := by
    simpa [sexticSalemPoly] using hroot
  have hblock2 : (∑ j ∈ Finset.range 12, (w (j + 1) : ℝ) / β ^ (j + 2)) =
      (1 - (w 0 : ℝ) / β) * (1 - (1 / β) ^ 12) := by
    have hcast : ∀ r : Fin 12, (wellPosedSexticBlock2 a b c r : ℝ) =
        ((![b + 1, c - a - 1, a - 1, 2 * a + b - c + 1, c - a - 1, c - a - 1,
          2 * a + b - c + 1, a - 1, c - a - 1, b + 1, a - 1, a - 1] r : ℤ) : ℝ) :=
      fun r ↦ by exact_mod_cast hw_block r
    have hw0_R : (w 0 : ℝ) = (a : ℝ) := by exact_mod_cast hw0_eq
    repeat rw [Finset.sum_range_succ]
    rw [Finset.sum_range_zero, zero_add]
    have hstep : ∀ k : ℕ, (w (k + 1) : ℝ) =
        ((![b + 1, c - a - 1, a - 1, 2 * a + b - c + 1, c - a - 1, c - a - 1,
          2 * a + b - c + 1, a - 1, c - a - 1, b + 1, a - 1, a - 1]
          ⟨k % 12, Nat.mod_lt k (by decide)⟩ : ℤ) : ℝ) :=
      fun k ↦ hcast ⟨k % 12, Nat.mod_lt k (by decide)⟩
    simp only [hstep, hw0_R, one_div_pow]; dsimp; push_cast
    have hb13 : β ^ 13 ≠ 0 := pow_ne_zero 13 hβ0.ne'
    field_simp [hβ0.ne', hb13]
    linear_combination -(1 - β ^ 2 + β ^ 3 + β ^ 4 - β ^ 5 + β ^ 7) * hpoly_real
  have hsum : ∑' k : ℕ, (w k : ℝ) / β ^ (k + 1) = 1 :=
    tsum_periodic_one_eq_one hβ1 (by decide) hper12 hblock2
  have hlex : ∀ m : ℕ, 1 ≤ m → LexLt (fun k ↦ w (m + k)) w := by
    intro m hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    refine ⟨0, fun _ h0 ↦ (Nat.not_lt_zero _ h0).elim, ?_⟩
    simp only [Nat.add_zero]
    have hlt := hw_lt_d0 ⟨m' % 12, Nat.mod_lt m' (by decide)⟩
    have h1' : (w (m' + 1) : ℤ) < (w 0 : ℤ) := by rw [hw0_eq]; exact hlt
    exact Int.ofNat_lt.mp h1'
  have hword_eq : betaExpansionOneDigit β = w :=
    betaExpansionOneDigit_eq_of_selfLex hβ1 hbound hnz hsum hlex
  have hnot0 : ∀ q, ¬ IsEventuallyPeriodicWith (betaExpansionOneDigit β) 0 q := by
    intro q hq
    obtain ⟨⟨m', p'⟩, hmp', _⟩ := existsUnique_isMinimalPeriodic ⟨0, q, hq⟩
    have hm0 : m' = 0 := Nat.eq_zero_of_le_zero (hmp'.2.1 0 q hq)
    exact not_isSimpleParryNumber_of_isSalem hβ_salem ⟨hβ1, p', hm0 ▸ hmp'⟩
  obtain ⟨p, hp_dvd, hp_pos, hp_min⟩ :=
    isMinimalPeriodic_one_of_not_purely_periodic (hword_eq ▸ hper12) hnot0
  have hp_eq12 : p = 12 := by
    have hp_cases : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 6 ∨ p = 12 := by
      rcases hp_dvd with ⟨k, hk⟩
      have hk_pos : 1 ≤ k := by nlinarith
      have hp_le : p ≤ 12 := by nlinarith
      interval_cases p <;> omega
    rw [hword_eq] at hp_min
    rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      have heq : (w (1 + 1 + 1) : ℤ) = (w (1 + 1) : ℤ) := congrArg Nat.cast (hp_min.1.2 1)
      change (wellPosedSexticBlock2 a b c ⟨2, by decide⟩ : ℤ) =
        (wellPosedSexticBlock2 a b c ⟨1, by decide⟩ : ℤ) at heq
      rw [hw_block ⟨2, by decide⟩, hw_block ⟨1, by decide⟩] at heq; dsimp at heq; omega
    · exfalso
      have heq : (w (1 + 0 + 2) : ℤ) = (w (1 + 0) : ℤ) := congrArg Nat.cast (hp_min.1.2 0)
      change (wellPosedSexticBlock2 a b c ⟨2, by decide⟩ : ℤ) =
        (wellPosedSexticBlock2 a b c ⟨0, by decide⟩ : ℤ) at heq
      rw [hw_block ⟨2, by decide⟩, hw_block ⟨0, by decide⟩] at heq; dsimp at heq; omega
    · exfalso
      have heq : (w (1 + 0 + 3) : ℤ) = (w (1 + 0) : ℤ) := congrArg Nat.cast (hp_min.1.2 0)
      change (wellPosedSexticBlock2 a b c ⟨3, by decide⟩ : ℤ) =
        (wellPosedSexticBlock2 a b c ⟨0, by decide⟩ : ℤ) at heq
      rw [hw_block ⟨3, by decide⟩, hw_block ⟨0, by decide⟩] at heq; dsimp at heq; omega
    · exfalso
      have heq : (w (1 + 2 + 4) : ℤ) = (w (1 + 2) : ℤ) := congrArg Nat.cast (hp_min.1.2 2)
      change (wellPosedSexticBlock2 a b c ⟨6, by decide⟩ : ℤ) =
        (wellPosedSexticBlock2 a b c ⟨2, by decide⟩ : ℤ) at heq
      rw [hw_block ⟨6, by decide⟩, hw_block ⟨2, by decide⟩] at heq; dsimp at heq; omega
    · exfalso
      have heq : (w (1 + 2 + 6) : ℤ) = (w (1 + 2) : ℤ) := congrArg Nat.cast (hp_min.1.2 2)
      change (wellPosedSexticBlock2 a b c ⟨8, by decide⟩ : ℤ) =
        (wellPosedSexticBlock2 a b c ⟨2, by decide⟩ : ℤ) at heq
      rw [hw_block ⟨8, by decide⟩, hw_block ⟨2, by decide⟩] at heq; dsimp at heq; omega
    · rfl
  rw [hp_eq12] at hp_min
  exact ⟨⟨hβ1, 1, 12, hp_min⟩, hp_min, hword_eq⟩

/-- **Proposition `\ref{epnsion of reggular}`**: every well-posed sextic Salem number $\beta > 1$
is a Parry number, falling into either Case 1 ($2 \le -b < c - a + 2$, minimal $(1, 10)$-periodic
$d_\beta(1)$) or Case 2 ($a - c + 2 < -b \le 1$, minimal $(1, 12)$-periodic $d_\beta(1)$). -/
theorem proposition_expansion_of_regular {β : ℝ} (hβ1 : 1 < β)
    (hwp : IsWellPosedSexticSalem β) :
    IsParryNumber β ∧
      ∃ a b c : ℤ, minpoly ℤ β = sexticSalemPoly a b c ∧
        ((2 ≤ -b ∧ -b < c - a + 2 ∧
            IsMinimalPeriodic (betaExpansionOneDigit β) 1 10 ∧
            betaExpansionOneDigit β = wellPosedSexticWord1 a b c) ∨
         (a - c + 2 < -b ∧ -b ≤ 1 ∧
            IsMinimalPeriodic (betaExpansionOneDigit β) 1 12 ∧
            betaExpansionOneDigit β = wellPosedSexticWord2 a b c)) := by
  obtain ⟨a, b, c, hroot, h1, h2, h3⟩ := (lemma_salem_6_of_t3 hβ1).mp hwp
  have hmin := minpoly_int_eq_sexticSalemPoly hβ1 hroot h1 h2 h3
  have habs := abs_lt.mp h3
  rcases le_or_gt 2 (-b) with hb2 | hb1
  · have hc1 : 2 ≤ -b ∧ -b < c - a + 2 := ⟨hb2, by omega⟩
    obtain ⟨hparry, hmin_per, hword⟩ :=
      proposition_expansion_of_regular_case1 hβ1 hroot h1 h2 h3 hc1
    exact ⟨hparry, a, b, c, hmin, Or.inl ⟨hc1.1, hc1.2, hmin_per, hword⟩⟩
  · have hc2 : a - c + 2 < -b ∧ -b ≤ 1 := ⟨by omega, by omega⟩
    obtain ⟨hparry, hmin_per, hword⟩ :=
      proposition_expansion_of_regular_case2 hβ1 hroot h1 h2 h3 hc2
    exact ⟨hparry, a, b, c, hmin, Or.inr ⟨hc2.1, hc2.2, hmin_per, hword⟩⟩

end ExpansionOfRegular

section ConcreteWitnesses

private lemma exists_root_gt_one_of_eval_one_four (P : ℤ[X])
    (hev1 : (P.map (algebraMap ℤ ℝ)).eval 1 < 0)
    (hev4 : 0 < (P.map (algebraMap ℤ ℝ)).eval 4) :
    ∃ β : ℝ, 1 < β ∧ P.aeval β = 0 := by
  set PR : ℝ[X] := P.map (algebraMap ℤ ℝ)
  obtain ⟨β, hβ_mem, hβ_root⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 4)
    PR.continuous.continuousOn ⟨hev1.le, hev4.le⟩
  refine ⟨β, lt_of_le_of_ne hβ_mem.1 fun h ↦ ?_, ?_⟩
  · rw [h] at hev1
    have h0 : PR.eval β = 0 := hβ_root
    linarith
  · rw [aeval_def, ← eval_map]; exact hβ_root

/-- Non-vacuity witness in Case 1 ($a = 3, b = -2, c = 5$): the dominant real root
$\beta \in (1, 4)$ of $x^6 - 3x^5 + 2x^4 - 5x^3 + 2x^2 - 3x + 1$ is a well-posed sextic Salem
number with minimal $(1, 10)$-periodic $d_\beta(1) = 2(2, 1, 1, 0, 0, 1, 1, 2, 1, 1)^\infty$. -/
theorem exists_wellPosedSexticSalem_case1 :
    ∃ β : ℝ, 1 < β ∧ IsWellPosedSexticSalem β ∧
      minpoly ℤ β = sexticSalemPoly 3 (-2) 5 ∧
      IsMinimalPeriodic (betaExpansionOneDigit β) 1 10 := by
  obtain ⟨β, hβ1, haeval⟩ := exists_root_gt_one_of_eval_one_four (sexticSalemPoly 3 (-2) 5)
    (by simp only [sexticSalemPoly, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one]; norm_num)
    (by simp only [sexticSalemPoly, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one]; norm_num)
  have h1 : 2 - 2 * (-2 : ℤ) < 2 * 3 + 5 := by decide
  have h2 : (5 : ℤ) < 2 * 3 := by decide
  have h3 : |(-2 : ℤ) + 2| < 5 - 3 := by decide
  have hc1 : 2 ≤ -(-2 : ℤ) ∧ -(-2 : ℤ) < 5 - 3 + 2 := by decide
  refine ⟨β, hβ1, (lemma_salem_6_of_t3 hβ1).mpr ⟨3, -2, 5, haeval, h1, h2, h3⟩,
    minpoly_int_eq_sexticSalemPoly hβ1 haeval h1 h2 h3,
    (proposition_expansion_of_regular_case1 hβ1 haeval h1 h2 h3 hc1).2.1⟩

/-- Non-vacuity witness in Case 2 ($a = 3, b = -1, c = 5$): the dominant real root
$\beta \in (1, 4)$ of $x^6 - 3x^5 + x^4 - 5x^3 + x^2 - 3x + 1$ is a well-posed sextic Salem
number with minimal $(1, 12)$-periodic
$d_\beta(1) = 3(0, 1, 2, 1, 1, 1, 1, 2, 1, 0, 2, 2)^\infty$. -/
theorem exists_wellPosedSexticSalem_case2 :
    ∃ β : ℝ, 1 < β ∧ IsWellPosedSexticSalem β ∧
      minpoly ℤ β = sexticSalemPoly 3 (-1) 5 ∧
      IsMinimalPeriodic (betaExpansionOneDigit β) 1 12 := by
  obtain ⟨β, hβ1, haeval⟩ := exists_root_gt_one_of_eval_one_four (sexticSalemPoly 3 (-1) 5)
    (by simp only [sexticSalemPoly, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one]; norm_num)
    (by simp only [sexticSalemPoly, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one]; norm_num)
  have h1 : 2 - 2 * (-1 : ℤ) < 2 * 3 + 5 := by decide
  have h2 : (5 : ℤ) < 2 * 3 := by decide
  have h3 : |(-1 : ℤ) + 2| < 5 - 3 := by decide
  have hc2 : 3 - 5 + 2 < -(-1 : ℤ) ∧ -(-1 : ℤ) ≤ 1 := by decide
  refine ⟨β, hβ1, (lemma_salem_6_of_t3 hβ1).mpr ⟨3, -1, 5, haeval, h1, h2, h3⟩,
    minpoly_int_eq_sexticSalemPoly hβ1 haeval h1 h2 h3,
    (proposition_expansion_of_regular_case2 hβ1 haeval h1 h2 h3 hc2).2.1⟩

end ConcreteWitnesses

end Papers.arxiv_2206_06675
